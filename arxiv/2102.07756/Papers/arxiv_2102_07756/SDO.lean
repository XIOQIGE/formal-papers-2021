module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Arafa, Richard D. Wesel, "Timely
   Transmissions Using Optimized Variable Length Coding", arXiv:2102.07756 (v1),
   https://arxiv.org/abs/2102.07756. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.Dinkelbach
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Papers.arxiv_2102_07756.EpochAoI

import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Sequential Differential Optimization (SDO) for Zero-Wait HARQ Age of Information

This module formalizes Section III ("The SDO Approach", `\label{sec_sdo}`) of Ahmed Arafa and
Richard D. Wesel, *"Timely Transmissions Using Optimized Variable Length Coding"*
(`arXiv:2102.07756v1`), analyzing the zero-wait ($\gamma = 0$) Age of Information (AoI)
blocklength optimization problem via an auxiliary parametrized objective and sequential
differential optimization (SDO).

## Main declarations

* `Papers.«arxiv-2102.07756».auxObjectiveFromMoments`,
  `Papers.«arxiv-2102.07756».harqAuxObjective`, `Papers.«arxiv-2102.07756».auxValueOn`,
  `Papers.«arxiv-2102.07756».harqAuxValueOn`, `Papers.«arxiv-2102.07756».optZeroWaitAoIOn`,
  `Papers.«arxiv-2102.07756».harqOptZeroWaitAoIOn`: auxiliary problem (eq. (13)) and zero-wait
  optimal value.
* `Papers.«arxiv-2102.07756».optZeroWaitAoIOn_le_auxValueOn_add`,
  `Papers.«arxiv-2102.07756».optZeroWaitAoIOn_eq_auxValueOn_add_of_common_minimizer`,
  `Papers.«arxiv-2102.07756».dinkelbachZeroWaitObjective`,
  `Papers.«arxiv-2102.07756».dinkelbachZeroWaitValueOn`,
  `Papers.«arxiv-2102.07756».dinkelbachZeroWaitValueOn_eq_dinkelbachVal`,
  `Papers.«arxiv-2102.07756».dinkelbachZeroWaitValueOn_eq_zero_iff`: repaired Lemma 1 and exact
  bridge to `Optimization.dinkelbachObj` and `Optimization.dinkelbachVal` (counterexamples live in
  `Papers.«arxiv-2102.07756».SDOCounterexamples`).
* `Papers.«arxiv-2102.07756».sum_mul_harqStageProb`,
  `Papers.«arxiv-2102.07756».hasDerivAt_harqAuxObjective_zero`,
  `Papers.«arxiv-2102.07756».hasDerivAt_harqAuxObjective_succ_castSucc`,
  `Papers.«arxiv-2102.07756».deriv_harqAuxObjective_zero`,
  `Papers.«arxiv-2102.07756».deriv_harqAuxObjective_succ_castSucc`: Abel summation and partial
  derivatives of the service-time moments and auxiliary objective.
* `Papers.«arxiv-2102.07756».sdoCoeffInitial`, `Papers.«arxiv-2102.07756».sdoDiscriminantInitial`,
  `Papers.«arxiv-2102.07756».sdoNextBlocklengthInitialPlus`,
  `Papers.«arxiv-2102.07756».sdoNextBlocklengthInitialMinus`,
  `Papers.«arxiv-2102.07756».sdoCoeffStep`, `Papers.«arxiv-2102.07756».sdoDiscriminantStep`,
  `Papers.«arxiv-2102.07756».sdoNextBlocklengthStepPlus`,
  `Papers.«arxiv-2102.07756».sdoNextBlocklengthStepMinus`,
  `Papers.«arxiv-2102.07756».sdoNextBlocklengthInitial_eq_of_isMinOn`,
  `Papers.«arxiv-2102.07756».sdoNextBlocklengthStep_eq_of_isMinOn`,
  `Papers.«arxiv-2102.07756».not_isMinOn_of_sdoDiscriminantInitial_neg`,
  `Papers.«arxiv-2102.07756».not_isMinOn_of_sdoDiscriminantStep_neg`: SDO stationarity quadratics,
  first-order necessary optimality conditions for `IsMinOn`, and sequence-rejection criteria.
* `Papers.«arxiv-2102.07756».sdoCoeffStepPrinted`,
  `Papers.«arxiv-2102.07756».sdoCoeffStepPrinted_sub_sdoCoeffStep`,
  `Papers.«arxiv-2102.07756».harqAuxObjective_deriv_succ_castSucc_ne_zero_of_printed_quad`: formal
  characterization of the exponent discrepancy in printed eq. (26).

## Source correspondence

* Section III (`\label{sec_sdo}`), eq. (13) (`\label{opt_aux}`): `auxObjectiveFromMoments`,
  `harqAuxObjective`, `auxValueOn`, `harqAuxValueOn`, `optZeroWaitAoIOn`, `harqOptZeroWaitAoIOn`.
* Section III, Lemma 1 (`\label{thm_lmda}`, lines 193–217, eq. (14)):
  `auxObjectiveFromMoments_eq_first_iff`,
  `zeroWaitAoIFromMoments_eq_add_of_auxObjectiveFromMoments_eq`, `strictAnti_auxValueOn`,
  `exists_nonneg_auxValueOn_lt_zero`, `optZeroWaitAoIOn_le_auxValueOn_add`,
  `optZeroWaitAoIOn_eq_auxValueOn_add_of_common_minimizer`,
  `dinkelbachZeroWaitValueOn_eq_dinkelbachVal`, `dinkelbachZeroWaitValueOn_eq_zero_iff`.
* Section III, eqs. (15)–(20) (lines 224–251): `sum_mul_harqStageProb`,
  `hasDerivAt_harqMeanService_zero`, `hasDerivAt_harqMeanService_succ_castSucc`,
  `hasDerivAt_harqSecondMomentService_zero`, `hasDerivAt_harqSecondMomentService_succ_castSucc`,
  `hasDerivAt_harqAuxObjective_zero`, `hasDerivAt_harqAuxObjective_succ_castSucc`,
  `deriv_harqAuxObjective_zero`, `deriv_harqAuxObjective_succ_castSucc`.
* Section III, eqs. (21)–(27) (`\label{eq_n2_n1_quad}`, `\label{eq_n2_n1}`,
  `\label{eq_nf+1_nf_nf-1}`, lines 255–291): `sdoCoeffInitial`, `sdoDiscriminantInitial`,
  `sdoNextBlocklengthInitialPlus`, `sdoNextBlocklengthInitialMinus`,
  `harqAuxObjective_deriv_zero_eq_zero_iff_quad`, `sdoInitialQuad_eq_zero_iff`, `sdoCoeffStep`,
  `sdoDiscriminantStep`, `sdoNextBlocklengthStepPlus`, `sdoNextBlocklengthStepMinus`,
  `harqAuxObjective_deriv_succ_castSucc_eq_zero_iff_quad`, `sdoStepQuad_eq_zero_iff`,
  `sdoNextBlocklengthInitial_eq_of_isMinOn`, `sdoNextBlocklengthStep_eq_of_isMinOn`,
  `not_isMinOn_of_sdoDiscriminantInitial_neg`, `not_isMinOn_of_sdoNextBlocklengthInitial_le`,
  `not_isMinOn_of_sdoDiscriminantStep_neg`, `not_isMinOn_of_sdoNextBlocklengthStep_le`.

## Formalization notes

1. **Section III, Lemma 1 (`AoI_harq_sdo_arXiv.tex:193-217`)**: Repaired in this module; concrete
   refuting instances for both fixed-$m$ and variable-$m$ HARQ schedules are formalized in
   `Papers/arxiv-2102.07756/SDOCounterexamples.lean`.
2. **Section III, Eq. (26) (`AoI_harq_sdo_arXiv.tex:279`)**: Printed $c(N_f, N_{f-1}, \lambda)$
   writes $(N_f + f\beta)^2 / 2$ instead of $(N_f + f\beta) / 2$ (`sdoCoeffStep`), shifting the
   coefficient by $(N_f + f\beta)^2 (N_f + f\beta - 1)$ (`sdoCoeffStepPrinted_sub_sdoCoeffStep`,
   `harqAuxObjective_deriv_succ_castSucc_ne_zero_of_printed_quad`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_07756

open scoped BigOperators
open Optimization

/-! ### 1. Auxiliary Dinkelbach-like problem and Dinkelbach fractional-programming bridge -/

/-- Auxiliary objective $(1 - \lambda) m_1 + \frac{1}{2} m_2$ from moments $m_1, m_2$. -/
def auxObjectiveFromMoments (m₁ m₂ lmda : ℝ) : ℝ := (1 - lmda) * m₁ + (1 / 2) * m₂

/-- Definitional expansion of `auxObjectiveFromMoments`. -/
theorem auxObjectiveFromMoments_def (m₁ m₂ lmda : ℝ) :
    auxObjectiveFromMoments m₁ m₂ lmda = (1 - lmda) * m₁ + (1 / 2) * m₂ := by rfl

@[simp, grind =]
theorem auxObjectiveFromMoments_zero (m₁ m₂ : ℝ) :
    auxObjectiveFromMoments m₁ m₂ 0 = m₁ + (1 / 2) * m₂ := by
  rw [auxObjectiveFromMoments_def, sub_zero, one_mul]

@[simp, grind =]
theorem auxObjectiveFromMoments_one (m₁ m₂ : ℝ) :
    auxObjectiveFromMoments m₁ m₂ 1 = (1 / 2) * m₂ := by
  rw [auxObjectiveFromMoments_def, sub_self, zero_mul, zero_add]

/-- Auxiliary HARQ objective $(1 - \lambda)\mathbb{E}[\tau] + \frac{1}{2}\mathbb{E}[\tau^2]$. -/
def harqAuxObjective {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β lmda : ℝ) : ℝ :=
  auxObjectiveFromMoments (harqMeanService P N β) (harqSecondMomentService P N β) lmda

/-- Definitional expansion of `harqAuxObjective`. -/
theorem harqAuxObjective_def {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β lmda : ℝ) :
    harqAuxObjective P N β lmda =
      auxObjectiveFromMoments (harqMeanService P N β) (harqSecondMomentService P N β) lmda := by
  rfl

@[simp, grind =]
theorem harqAuxObjective_zero {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ) :
    harqAuxObjective P N β 0 =
      harqMeanService P N β + (1 / 2) * harqSecondMomentService P N β := by
  rw [harqAuxObjective_def, auxObjectiveFromMoments_zero]

@[simp, grind =]
theorem harqAuxObjective_one {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 1) → ℝ) (β : ℝ) :
    harqAuxObjective P N β 1 = (1 / 2) * harqSecondMomentService P N β := by
  rw [harqAuxObjective_def, auxObjectiveFromMoments_one]

/-- Optimal auxiliary value $p(\lambda) = \min_{s \in S} ((1 - \lambda) m_1(s) + m_2(s)/2)$. -/
def auxValueOn {α : Type*} (S : Finset α) (hS : S.Nonempty) (m₁ m₂ : α → ℝ) (lmda : ℝ) : ℝ :=
  S.inf' hS (fun s ↦ auxObjectiveFromMoments (m₁ s) (m₂ s) lmda)

/-- Definitional expansion of `auxValueOn`. -/
theorem auxValueOn_def {α : Type*} (S : Finset α) (hS : S.Nonempty) (m₁ m₂ : α → ℝ) (lmda : ℝ) :
    auxValueOn S hS m₁ m₂ lmda =
      S.inf' hS (fun s ↦ auxObjectiveFromMoments (m₁ s) (m₂ s) lmda) := by rfl

/-- Optimal auxiliary value $p(\lambda)$ over a nonempty finite set of HARQ schedules $S$. -/
def harqAuxValueOn {m : ℕ} (P : ℝ → ℝ) (β : ℝ)
    (S : Finset (Fin (m + 1) → ℝ)) (hS : S.Nonempty) (lmda : ℝ) : ℝ :=
  auxValueOn S hS (fun N ↦ harqMeanService P N β) (fun N ↦ harqSecondMomentService P N β) lmda

/-- Definitional expansion of `harqAuxValueOn`. -/
theorem harqAuxValueOn_def {m : ℕ} (P : ℝ → ℝ) (β : ℝ)
    (S : Finset (Fin (m + 1) → ℝ)) (hS : S.Nonempty) (lmda : ℝ) :
    harqAuxValueOn P β S hS lmda = auxValueOn S hS (fun N ↦ harqMeanService P N β)
      (fun N ↦ harqSecondMomentService P N β) lmda := by rfl

/-- Minimum zero-wait Age of Information $\rho_0^* = \min_{s \in S} \rho_0(m_1(s), m_2(s))$. -/
def optZeroWaitAoIOn {α : Type*} (S : Finset α) (hS : S.Nonempty) (m₁ m₂ : α → ℝ) : ℝ :=
  S.inf' hS (fun s ↦ zeroWaitAoIFromMoments (m₁ s) (m₂ s))

/-- Definitional expansion of `optZeroWaitAoIOn`. -/
theorem optZeroWaitAoIOn_def {α : Type*} (S : Finset α) (hS : S.Nonempty) (m₁ m₂ : α → ℝ) :
    optZeroWaitAoIOn S hS m₁ m₂ = S.inf' hS (fun s ↦ zeroWaitAoIFromMoments (m₁ s) (m₂ s)) := by
  rfl

/-- Minimum zero-wait Age of Information $\rho_0^*$ over a finite set of HARQ schedules $S$. -/
def harqOptZeroWaitAoIOn {m : ℕ} (P : ℝ → ℝ) (β : ℝ)
    (S : Finset (Fin (m + 1) → ℝ)) (hS : S.Nonempty) : ℝ :=
  optZeroWaitAoIOn S hS (fun N ↦ harqMeanService P N β) (fun N ↦ harqSecondMomentService P N β)

/-- Definitional expansion of `harqOptZeroWaitAoIOn`. -/
theorem harqOptZeroWaitAoIOn_def {m : ℕ} (P : ℝ → ℝ) (β : ℝ)
    (S : Finset (Fin (m + 1) → ℝ)) (hS : S.Nonempty) :
    harqOptZeroWaitAoIOn P β S hS = optZeroWaitAoIOn S hS (fun N ↦ harqMeanService P N β)
      (fun N ↦ harqSecondMomentService P N β) := by rfl

/-- For $m_1 \ne 0$, $(1 - \lambda) m_1 + \frac{1}{2} m_2 = m_1 \iff \lambda = m_2 / (2 m_1)$. -/
theorem auxObjectiveFromMoments_eq_first_iff {m₁ m₂ lmda : ℝ} (hm₁ : m₁ ≠ 0) :
    auxObjectiveFromMoments m₁ m₂ lmda = m₁ ↔ lmda = m₂ / (2 * m₁) := by
  rw [auxObjectiveFromMoments_def, eq_div_iff (mul_ne_zero two_ne_zero hm₁)]
  constructor <;> intro h <;> linarith

/-- At $\lambda = m_2 / (2 m_1)$ (for $m_1 \ne 0$), the auxiliary objective equals $m_1$. -/
@[simp, grind =]
theorem auxObjectiveFromMoments_div_two_mul {m₁ : ℝ} (m₂ : ℝ) (hm₁ : m₁ ≠ 0) :
    auxObjectiveFromMoments m₁ m₂ (m₂ / (2 * m₁)) = m₁ :=
  (auxObjectiveFromMoments_eq_first_iff hm₁).mpr rfl

/-- At a fixed point of `auxObjectiveFromMoments` ($m_1 \ne 0$), $\rho_0 = m_1 + \lambda$. -/
theorem zeroWaitAoIFromMoments_eq_add_of_auxObjectiveFromMoments_eq {m₁ m₂ lmda : ℝ}
    (hm₁ : m₁ ≠ 0) (hfp : auxObjectiveFromMoments m₁ m₂ lmda = m₁) :
    zeroWaitAoIFromMoments m₁ m₂ = auxObjectiveFromMoments m₁ m₂ lmda + lmda := by
  rw [zeroWaitAoIFromMoments_def, hfp, ← (auxObjectiveFromMoments_eq_first_iff hm₁).mp hfp]

/-- For $\mathbb{E}[\tau] \ne 0$, `harqAuxObjective` equals $\mathbb{E}[\tau]$ at the fixed
point $\lambda = \mathbb{E}[\tau^2] / (2\mathbb{E}[\tau])$. -/
theorem harqAuxObjective_eq_harqMeanService_iff {m : ℕ} {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ}
    {β lmda : ℝ} (hmean : harqMeanService P N β ≠ 0) :
    harqAuxObjective P N β lmda = harqMeanService P N β ↔
      lmda = harqSecondMomentService P N β / (2 * harqMeanService P N β) := by
  rw [harqAuxObjective_def]
  exact auxObjectiveFromMoments_eq_first_iff hmean

/-- At a HARQ fixed point ($\mathbb{E}[\tau] \ne 0$), $\rho_0 = \text{aux} + \lambda$. -/
theorem harqZeroWaitAoI_eq_harqAuxObjective_add {m : ℕ} {P : ℝ → ℝ} {N : Fin (m + 1) → ℝ}
    {β lmda : ℝ} (hmean : harqMeanService P N β ≠ 0)
    (hfp : harqAuxObjective P N β lmda = harqMeanService P N β) :
    harqZeroWaitAoI P N β = harqAuxObjective P N β lmda + lmda := by
  rw [harqZeroWaitAoI_def, harqAuxObjective_def] at *
  exact zeroWaitAoIFromMoments_eq_add_of_auxObjectiveFromMoments_eq hmean hfp

/-- Every $s \in S$ has auxiliary objective at least `auxValueOn S hS m₁ m₂ lmda`. -/
theorem auxValueOn_le {α : Type*} {S : Finset α} (hS : S.Nonempty) (m₁ m₂ : α → ℝ) (lmda : ℝ)
    {s : α} (hs : s ∈ S) :
    auxValueOn S hS m₁ m₂ lmda ≤ auxObjectiveFromMoments (m₁ s) (m₂ s) lmda := by
  rw [auxValueOn_def]
  exact Finset.inf'_le _ hs

/-- For every $\lambda \in \mathbb{R}$, some $s \in S$ attains `auxValueOn S hS m₁ m₂ lmda`. -/
theorem exists_mem_auxValueOn_eq {α : Type*} {S : Finset α} (hS : S.Nonempty)
    (m₁ m₂ : α → ℝ) (lmda : ℝ) :
    ∃ s ∈ S, auxValueOn S hS m₁ m₂ lmda = auxObjectiveFromMoments (m₁ s) (m₂ s) lmda := by
  rw [auxValueOn_def]
  exact Finset.exists_mem_eq_inf' hS _

/-- If $m_1(s) > 0$ for all $s \in S$, then $\lambda \mapsto p(\lambda)$ is strictly decreasing. -/
theorem strictAnti_auxValueOn {α : Type*} {S : Finset α} (hS : S.Nonempty) {m₁ m₂ : α → ℝ}
    (hm₁ : ∀ s ∈ S, 0 < m₁ s) : StrictAnti (auxValueOn S hS m₁ m₂) := by
  intro lmda₁ lmda₂ hlmda
  rcases exists_mem_auxValueOn_eq hS m₁ m₂ lmda₁ with ⟨s₁, hs₁, hval₁⟩
  have hle₂ := auxValueOn_le hS m₁ m₂ lmda₂ hs₁
  have hpos : 0 < m₁ s₁ := hm₁ s₁ hs₁
  rw [auxObjectiveFromMoments_def] at hval₁ hle₂
  nlinarith

/-- If $m_1(s) > 0$ on $S$, there exists $\lambda_{\max} \ge 0$ with $p(\lambda_{\max}) < 0$. -/
theorem exists_nonneg_auxValueOn_lt_zero {α : Type*} {S : Finset α} (hS : S.Nonempty)
    {m₁ m₂ : α → ℝ} (hm₁ : ∀ s ∈ S, 0 < m₁ s) :
    ∃ lmda_max ≥ 0, auxValueOn S hS m₁ m₂ lmda_max < 0 := by
  rcases hS with ⟨s₀, hs₀⟩
  have hpos : 0 < m₁ s₀ := hm₁ s₀ hs₀
  let lmda_max : ℝ := max 0 (1 + (|m₂ s₀| + 2) / (2 * m₁ s₀))
  refine ⟨lmda_max, le_max_left _ _, ?_⟩
  have hle := auxValueOn_le ⟨s₀, hs₀⟩ m₁ m₂ lmda_max hs₀
  have hlmda : 1 + (|m₂ s₀| + 2) / (2 * m₁ s₀) ≤ lmda_max := le_max_right _ _
  have h2 : (lmda_max - 1) * m₁ s₀ ≥ ((|m₂ s₀| + 2) / (2 * m₁ s₀)) * m₁ s₀ :=
    mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hpos)
  have h3 : ((|m₂ s₀| + 2) / (2 * m₁ s₀)) * m₁ s₀ = |m₂ s₀| / 2 + 1 := by
    have hm1_ne : m₁ s₀ ≠ 0 := ne_of_gt hpos
    field_simp [hm1_ne]
  have hm₂ : m₂ s₀ ≤ |m₂ s₀| := le_abs_self (m₂ s₀)
  rw [auxObjectiveFromMoments_def] at hle
  linarith

/-- At any fixed point $p(\lambda) = m_1(s_\lambda) \ne 0$, $\rho_0^* \le p(\lambda) + \lambda$. -/
theorem optZeroWaitAoIOn_le_auxValueOn_add {α : Type*} {S : Finset α} (hS : S.Nonempty)
    {m₁ m₂ : α → ℝ} {lmda : ℝ} {s_lmda : α} (hs : s_lmda ∈ S)
    (hmin : auxValueOn S hS m₁ m₂ lmda = auxObjectiveFromMoments (m₁ s_lmda) (m₂ s_lmda) lmda)
    (hfp : auxValueOn S hS m₁ m₂ lmda = m₁ s_lmda) (hm₁ : m₁ s_lmda ≠ 0) :
    optZeroWaitAoIOn S hS m₁ m₂ ≤ auxValueOn S hS m₁ m₂ lmda + lmda := by
  have hle : optZeroWaitAoIOn S hS m₁ m₂ ≤ zeroWaitAoIFromMoments (m₁ s_lmda) (m₂ s_lmda) := by
    rw [optZeroWaitAoIOn_def]
    exact Finset.inf'_le _ hs
  rw [zeroWaitAoIFromMoments_eq_add_of_auxObjectiveFromMoments_eq hm₁ (hmin.symm.trans hfp),
    ← hmin] at hle
  exact hle

/-- Repaired Lemma 1: a shared minimizer $s^* \in S$ gives $\rho_0^* = p(\lambda^*) + \lambda^*$. -/
theorem optZeroWaitAoIOn_eq_auxValueOn_add_of_common_minimizer {α : Type*} {S : Finset α}
    (hS : S.Nonempty) {m₁ m₂ : α → ℝ} {s_star : α} (hs_star : s_star ∈ S) (hm₁_star : m₁ s_star ≠ 0)
    (hopt_rho : ∀ s ∈ S,
      zeroWaitAoIFromMoments (m₁ s_star) (m₂ s_star) ≤ zeroWaitAoIFromMoments (m₁ s) (m₂ s))
    (hopt_aux : ∀ s ∈ S,
      auxObjectiveFromMoments (m₁ s_star) (m₂ s_star) (m₂ s_star / (2 * m₁ s_star)) ≤
        auxObjectiveFromMoments (m₁ s) (m₂ s) (m₂ s_star / (2 * m₁ s_star))) :
    auxValueOn S hS m₁ m₂ (m₂ s_star / (2 * m₁ s_star)) = m₁ s_star ∧ optZeroWaitAoIOn S hS m₁ m₂ =
        auxValueOn S hS m₁ m₂ (m₂ s_star / (2 * m₁ s_star)) + m₂ s_star / (2 * m₁ s_star) := by
  let lmda_star : ℝ := m₂ s_star / (2 * m₁ s_star)
  have haux_eq : auxValueOn S hS m₁ m₂ lmda_star =
      auxObjectiveFromMoments (m₁ s_star) (m₂ s_star) lmda_star :=
    le_antisymm (auxValueOn_le hS m₁ m₂ lmda_star hs_star)
      (by rw [auxValueOn_def, Finset.le_inf'_iff]; exact hopt_aux)
  have hval_fp : auxValueOn S hS m₁ m₂ lmda_star = m₁ s_star :=
    haux_eq.trans (auxObjectiveFromMoments_div_two_mul (m₂ s_star) hm₁_star)
  have hrho_eq : optZeroWaitAoIOn S hS m₁ m₂ = zeroWaitAoIFromMoments (m₁ s_star) (m₂ s_star) :=
    le_antisymm (by rw [optZeroWaitAoIOn_def]; exact Finset.inf'_le _ hs_star)
      (by rw [optZeroWaitAoIOn_def, Finset.le_inf'_iff]; exact hopt_rho)
  exact ⟨hval_fp, by rw [hrho_eq, zeroWaitAoIFromMoments_def, hval_fp]⟩

/-- Exact Dinkelbach objective $m_1^2 + \frac{1}{2} m_2 - \eta m_1$ for zero-wait AoI. -/
def dinkelbachZeroWaitObjective (m₁ m₂ η : ℝ) : ℝ := m₁ ^ 2 + (1 / 2) * m₂ - η * m₁

/-- Definitional expansion of `dinkelbachZeroWaitObjective`. -/
theorem dinkelbachZeroWaitObjective_def (m₁ m₂ η : ℝ) :
    dinkelbachZeroWaitObjective m₁ m₂ η = m₁ ^ 2 + (1 / 2) * m₂ - η * m₁ := by rfl

/-- `dinkelbachZeroWaitObjective` is `Optimization.dinkelbachObj` for numerator
$m_1^2 + \frac{1}{2} m_2$ and denominator $m_1$. -/
theorem dinkelbachZeroWaitObjective_eq_dinkelbachObj {α : Type*} (m₁ m₂ : α → ℝ) (η : ℝ) (s : α) :
    dinkelbachZeroWaitObjective (m₁ s) (m₂ s) η =
      dinkelbachObj (fun x ↦ (m₁ x) ^ 2 + (1 / 2) * m₂ x) m₁ η s := by
  rw [dinkelbachZeroWaitObjective_def, dinkelbachObj_apply]

/-- For $m_1 \ne 0$, $m_1^2 + \frac{1}{2} m_2 - \eta m_1 = m_1 (\rho_0(m_1, m_2) - \eta)$. -/
theorem dinkelbachZeroWaitObjective_eq_mul_sub {m₁ : ℝ} (m₂ η : ℝ) (hm₁ : m₁ ≠ 0) :
    dinkelbachZeroWaitObjective m₁ m₂ η = m₁ * (zeroWaitAoIFromMoments m₁ m₂ - η) := by
  rw [dinkelbachZeroWaitObjective_def, zeroWaitAoIFromMoments_def]
  have h2m₁ : 2 * m₁ ≠ 0 := mul_ne_zero two_ne_zero hm₁
  field_simp [h2m₁]

/-- Minimum Dinkelbach objective $\min_{s \in S} (m_1(s)^2 + m_2(s)/2 - \eta m_1(s))$ over $S$. -/
def dinkelbachZeroWaitValueOn {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (m₁ m₂ : α → ℝ) (η : ℝ) : ℝ :=
  S.inf' hS (fun s ↦ dinkelbachZeroWaitObjective (m₁ s) (m₂ s) η)

/-- Definitional expansion of `dinkelbachZeroWaitValueOn`. -/
theorem dinkelbachZeroWaitValueOn_def {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (m₁ m₂ : α → ℝ) (η : ℝ) :
    dinkelbachZeroWaitValueOn S hS m₁ m₂ η =
      S.inf' hS (fun s ↦ dinkelbachZeroWaitObjective (m₁ s) (m₂ s) η) := by rfl

/-- `dinkelbachZeroWaitValueOn` coincides with `Optimization.dinkelbachVal` on `(S : Set α)`. -/
theorem dinkelbachZeroWaitValueOn_eq_dinkelbachVal {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (m₁ m₂ : α → ℝ) (η : ℝ) :
    dinkelbachZeroWaitValueOn S hS m₁ m₂ η =
      dinkelbachVal (fun x ↦ (m₁ x) ^ 2 + (1 / 2) * m₂ x) m₁ (S : Set α) η := by
  let f := fun x ↦ (m₁ x) ^ 2 + (1 / 2) * m₂ x
  have hmin_ex : ∃ s_min ∈ S, dinkelbachZeroWaitValueOn S hS m₁ m₂ η =
      dinkelbachZeroWaitObjective (m₁ s_min) (m₂ s_min) η := by
    rw [dinkelbachZeroWaitValueOn_def]
    exact Finset.exists_mem_eq_inf' hS _
  rcases hmin_ex with ⟨s_min, hs_min, hval_eq⟩
  have hIsMin : IsMinOn (dinkelbachObj f m₁ η) (S : Set α) s_min := by
    intro y hy
    change dinkelbachObj f m₁ η s_min ≤ dinkelbachObj f m₁ η y
    rw [← dinkelbachZeroWaitObjective_eq_dinkelbachObj,
      ← dinkelbachZeroWaitObjective_eq_dinkelbachObj, ← hval_eq, dinkelbachZeroWaitValueOn_def]
    exact Finset.inf'_le (fun z ↦ dinkelbachZeroWaitObjective (m₁ z) (m₂ z) η) hy
  rw [hval_eq, dinkelbachZeroWaitObjective_eq_dinkelbachObj]
  exact (IsMinOn.dinkelbachVal_eq hs_min hIsMin).symm

/-- Exact Dinkelbach theorem: for $m_1 > 0$ on $S$, the minimum Dinkelbach value is $0$ iff $\eta$
equals the optimal zero-wait AoI $\rho_0^*$ (bridged via `Optimization.dinkelbachVal`). -/
theorem dinkelbachZeroWaitValueOn_eq_zero_iff {α : Type*} {S : Finset α} (hS : S.Nonempty)
    {m₁ m₂ : α → ℝ} (hm₁ : ∀ s ∈ S, 0 < m₁ s) (η : ℝ) :
    dinkelbachZeroWaitValueOn S hS m₁ m₂ η = 0 ↔ η = optZeroWaitAoIOn S hS m₁ m₂ := by
  let f := fun x ↦ (m₁ x) ^ 2 + (1 / 2) * m₂ x
  have hratio : ∀ s ∈ S, f s / m₁ s = zeroWaitAoIFromMoments (m₁ s) (m₂ s) := fun s hs ↦ by
    have hs_ne : m₁ s ≠ 0 := (hm₁ s hs).ne'
    dsimp only [f]
    rw [zeroWaitAoIFromMoments_def, add_div, sq, mul_div_cancel_right₀ _ hs_ne]
    ring
  rw [dinkelbachZeroWaitValueOn_eq_dinkelbachVal]
  rcases Finset.exists_mem_eq_inf' hS (fun s ↦ zeroWaitAoIFromMoments (m₁ s) (m₂ s)) with
    ⟨s_opt, hs_opt, hopt_eq⟩
  have hopt_val : optZeroWaitAoIOn S hS m₁ m₂ = f s_opt / m₁ s_opt := by
    rw [optZeroWaitAoIOn_def, hopt_eq, hratio s_opt hs_opt]
  have hopt_min : IsMinOn (fun s ↦ f s / m₁ s) (S : Set α) s_opt := by
    intro s hs
    change f s_opt / m₁ s_opt ≤ f s / m₁ s
    rw [hratio s hs, hratio s_opt hs_opt, ← hopt_eq]
    exact Finset.inf'_le (fun z ↦ zeroWaitAoIFromMoments (m₁ z) (m₂ z)) hs
  have hopt_dink := (isMinOn_div_iff_isMinOn_dinkelbachObj hm₁ hs_opt).mp hopt_min
  constructor
  · intro hzero
    have hbdd : BddBelow (dinkelbachObj f m₁ η '' (S : Set α)) := by
      refine ⟨dinkelbachZeroWaitValueOn S hS m₁ m₂ η, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      rw [← dinkelbachZeroWaitObjective_eq_dinkelbachObj, dinkelbachZeroWaitValueOn_def]
      exact Finset.inf'_le _ hs
    have hle_sopt := dinkelbachVal_le_of_mem hbdd hs_opt
    rw [hzero, dinkelbachObj_eq_mul_div_sub f η (hm₁ s_opt hs_opt).ne'] at hle_sopt
    have hη_le : η ≤ f s_opt / m₁ s_opt := by
      have := mul_nonneg_iff.mp hle_sopt
      rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · exact False.elim (not_lt.mpr h1 (hm₁ s_opt hs_opt))
    have hex_dink : ∃ s_d ∈ S, dinkelbachVal f m₁ (S : Set α) η = dinkelbachObj f m₁ η s_d := by
      obtain ⟨s_d, hs_d, heq⟩ :=
        Finset.exists_mem_eq_inf' hS (fun s ↦ dinkelbachZeroWaitObjective (m₁ s) (m₂ s) η)
      rw [← dinkelbachZeroWaitValueOn_def, dinkelbachZeroWaitValueOn_eq_dinkelbachVal] at heq
      exact ⟨s_d, hs_d, heq.trans (dinkelbachZeroWaitObjective_eq_dinkelbachObj m₁ m₂ η s_d)⟩
    rcases hex_dink with ⟨s_d, hs_d, hval_d⟩
    rw [hzero, eq_comm, dinkelbachObj_eq_zero_iff (hm₁ s_d hs_d)] at hval_d
    have hle_opt : f s_opt / m₁ s_opt ≤ f s_d / m₁ s_d := hopt_min hs_d
    rw [hopt_val]
    linarith
  · intro hη
    rw [hη, hopt_val]
    exact IsMinOn.dinkelbachVal_eq hs_opt hopt_dink |>.trans
      (dinkelbachObj_div_self f (hm₁ s_opt hs_opt).ne')

/-! ### 2. Partial derivatives of service-time moments and auxiliary objective -/

/-- Abel summation: $\sum_f g(T_f) p_f = g(T_{m+1}) + \sum_j (g(T_j) - g(T_{j+1})) P(N_j)$. -/
theorem sum_mul_harqStageProb {m : ℕ} (P : ℝ → ℝ) (N : Fin (m + 2) → ℝ) (β : ℝ) (g : ℝ → ℝ) :
    (∑ f : Fin (m + 2), g (harqStageTime N β f) * harqStageProb P N f) =
      g (harqStageTime N β (Fin.last (m + 1))) + ∑ j : Fin (m + 1),
        (g (harqStageTime N β j.castSucc) - g (harqStageTime N β j.succ)) * P (N j.castSucc) := by
  have hprob_succ : ∀ j : Fin (m + 1),
      harqStageProb P N j.succ = harqCumAck P N j.succ - P (N j.castSucc) := fun j ↦ by
    rw [harqStageProb_def, Fin.cases_succ, harqCumAck_castSucc]
  have hsum1 : (∑ f : Fin (m + 2), g (harqStageTime N β f) * harqStageProb P N f) =
      (∑ f : Fin (m + 2), g (harqStageTime N β f) * harqCumAck P N f) -
        ∑ j : Fin (m + 1), g (harqStageTime N β j.succ) * P (N j.castSucc) := by
    conv_lhs => rw [Fin.sum_univ_succ]
    conv_rhs => rw [Fin.sum_univ_succ]
    have h0 : harqCumAck P N 0 = P (N 0) := harqCumAck_castSucc P N 0
    rw [harqStageProb_zero, h0]
    simp_rw [hprob_succ, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsum1, Fin.sum_univ_castSucc, harqCumAck_last, mul_one]
  simp_rw [harqCumAck_castSucc]
  rw [add_comm _ (g (harqStageTime N β (Fin.last (m + 1)))), add_sub_assoc,
    ← Finset.sum_sub_distrib]
  exact congrArg (g (harqStageTime N β (Fin.last (m + 1))) + ·)
    (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Updating $N$ at $f$ to $x$ sets `harqStageTime` at $f$ to $x + (f + 1)\beta$. -/
@[simp, grind =]
theorem harqStageTime_update_self {m : ℕ} (N : Fin (m + 1) → ℝ) (β : ℝ) (f : Fin (m + 1)) (x : ℝ) :
    harqStageTime (Function.update N f x) β f = x + ((f : ℕ) + 1 : ℝ) * β := by
  rw [harqStageTime_def, Function.update_self]

/-- Updating $N$ at $f$ leaves `harqStageTime` at $f' \ne f$ unchanged. -/
theorem harqStageTime_update_of_ne {m : ℕ} (N : Fin (m + 1) → ℝ) (β : ℝ)
    {f f' : Fin (m + 1)} (x : ℝ) (hne : f' ≠ f) :
    harqStageTime (Function.update N f x) β f' = harqStageTime N β f' := by
  rw [harqStageTime_def, harqStageTime_def, Function.update_of_ne hne]

private theorem hasDerivAt_sum_mul_harqStageProb_zero {m : ℕ} {P g : ℝ → ℝ} {P' g' : ℝ}
    (N : Fin (m + 2) → ℝ) (β : ℝ) (hP : HasDerivAt P P' (N 0))
    (hg : HasDerivAt g g' (harqStageTime N β 0)) :
    HasDerivAt (fun x ↦ ∑ f : Fin (m + 2), g (harqStageTime (Function.update N 0 x) β f) *
        harqStageProb P (Function.update N 0 x) f)
      (g' * P (N 0) + (g (harqStageTime N β 0) - g (harqStageTime N β (Fin.succ 0))) * P')
      (N 0) := by
  let term (N' : Fin (m + 2) → ℝ) (j : Fin (m + 1)) : ℝ :=
    (g (harqStageTime N' β j.castSucc) - g (harqStageTime N' β j.succ)) * P (N' j.castSucc)
  have hfun : (fun x ↦ ∑ f : Fin (m + 2), g (harqStageTime (Function.update N 0 x) β f) *
        harqStageProb P (Function.update N 0 x) f) =
      fun x ↦ (g (x + β) - g (harqStageTime N β (Fin.succ 0))) * P x +
        (g (harqStageTime N β (Fin.last (m + 1))) + ∑ k : Fin m, term N k.succ) := by
    ext x
    rw [sum_mul_harqStageProb, Fin.sum_univ_succ]
    have h0_cast : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    rw [harqStageTime_update_of_ne N β x Fin.last_pos.ne', h0_cast,
      harqStageTime_update_self N β 0 x, Fin.val_zero, Nat.cast_zero, zero_add, one_mul,
      harqStageTime_update_of_ne N β x (Fin.succ_ne_zero 0), Function.update_self]
    have hrest : (∑ k : Fin m, term (Function.update N 0 x) k.succ) =
        ∑ k : Fin m, term N k.succ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hne1 : k.succ.castSucc ≠ (0 : Fin (m + 2)) := by simp [Fin.ext_iff]
      have hne2 : k.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero k.succ
      dsimp only [term]
      rw [harqStageTime_update_of_ne N β x hne1, harqStageTime_update_of_ne N β x hne2,
        Function.update_of_ne hne1]
    change _ + (_ + ∑ k : Fin m, term (Function.update N 0 x) k.succ) = _
    rw [hrest]
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun x : ℝ ↦ x + β) 1 (N 0) := (hasDerivAt_id (N 0)).add_const β
  have hg_comp : HasDerivAt (fun x : ℝ ↦ g (x + β)) (g' * 1) (N 0) := by
    rw [harqStageTime_zero] at hg
    exact hg.comp (N 0) hlin
  rw [mul_one] at hg_comp
  have hprod := (hg_comp.sub_const (g (harqStageTime N β (Fin.succ 0)))).mul hP
  rw [← harqStageTime_zero N β] at hprod
  exact hprod.add_const _

private theorem hasDerivAt_sum_mul_harqStageProb_succ_castSucc {m : ℕ} {P g : ℝ → ℝ} {P' g' : ℝ}
    (N : Fin (m + 2) → ℝ) (β : ℝ) (i : Fin m) (hP : HasDerivAt P P' (N i.castSucc.succ))
    (hg : HasDerivAt g g' (harqStageTime N β i.castSucc.succ)) :
    HasDerivAt (fun x ↦ ∑ f : Fin (m + 2),
        g (harqStageTime (Function.update N i.castSucc.succ x) β f) *
          harqStageProb P (Function.update N i.castSucc.succ x) f)
      (g' * (P (N i.castSucc.succ) - P (N i.castSucc.castSucc)) +
        (g (harqStageTime N β i.castSucc.succ) - g (harqStageTime N β i.succ.succ)) * P')
      (N i.castSucc.succ) := by
  let idx : Fin (m + 2) := i.castSucc.succ
  let j₁ : Fin (m + 1) := i.castSucc
  let j₂ : Fin (m + 1) := i.succ
  let term (N' : Fin (m + 2) → ℝ) (j : Fin (m + 1)) : ℝ :=
    (g (harqStageTime N' β j.castSucc) - g (harqStageTime N' β j.succ)) * P (N' j.castSucc)
  have hj₁_ne_j₂ : j₁ ≠ j₂ := by simp [j₁, j₂, Fin.ext_iff]
  have hfun : (fun x ↦ ∑ f : Fin (m + 2), g (harqStageTime (Function.update N idx x) β f) *
        harqStageProb P (Function.update N idx x) f) =
      fun x ↦ ((g (harqStageTime N β i.castSucc.castSucc) -
            g (x + ((idx : ℕ) + 1 : ℝ) * β)) * P (N i.castSucc.castSucc) +
          (g (x + ((idx : ℕ) + 1 : ℝ) * β) - g (harqStageTime N β i.succ.succ)) * P x) +
        (g (harqStageTime N β (Fin.last (m + 1))) +
          ∑ j ∈ (Finset.univ.erase j₂).erase j₁, term N j) := by
    ext x
    rw [sum_mul_harqStageProb]
    have hlast_ne : Fin.last (m + 1) ≠ idx := (Fin.castSucc_ne_last i.succ).symm
    rw [harqStageTime_update_of_ne N β x hlast_ne]
    change g (harqStageTime N β (Fin.last (m + 1))) +
      ∑ j : Fin (m + 1), term (Function.update N idx x) j = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₂),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj₁_ne_j₂, Finset.mem_univ j₁⟩)]
    have hj₂_succ_ne : j₂.succ ≠ idx := by simp [j₂, idx, Fin.ext_iff]
    have hj₁_cast_ne : j₁.castSucc ≠ idx := by simp [j₁, idx, Fin.ext_iff]
    have hterm_j₂ : term (Function.update N idx x) j₂ =
        (g (x + ((idx : ℕ) + 1 : ℝ) * β) - g (harqStageTime N β i.succ.succ)) * P x := by
      dsimp only [term]
      change (g (harqStageTime (Function.update N idx x) β idx) -
        g (harqStageTime (Function.update N idx x) β j₂.succ)) * P (Function.update N idx x idx) = _
      rw [harqStageTime_update_self N β idx x, Function.update_self,
        harqStageTime_update_of_ne N β x hj₂_succ_ne]
    have hterm_j₁ : term (Function.update N idx x) j₁ =
        (g (harqStageTime N β i.castSucc.castSucc) - g (x + ((idx : ℕ) + 1 : ℝ) * β)) *
          P (N i.castSucc.castSucc) := by
      dsimp only [term]
      change (g (harqStageTime (Function.update N idx x) β j₁.castSucc) -
        g (harqStageTime (Function.update N idx x) β idx)) *
        P (Function.update N idx x j₁.castSucc) = _
      rw [harqStageTime_update_self N β idx x,
        harqStageTime_update_of_ne N β x hj₁_cast_ne, Function.update_of_ne hj₁_cast_ne]
    have hrest : (∑ j ∈ (Finset.univ.erase j₂).erase j₁, term (Function.update N idx x) j) =
        ∑ j ∈ (Finset.univ.erase j₂).erase j₁, term N j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ne_j₁ : j ≠ j₁ := (Finset.mem_erase.mp hj).1
      have hj_ne_j₂ : j ≠ j₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hne_cast : j.castSucc ≠ idx := fun h ↦ hj_ne_j₂ (Fin.castSucc_inj.mp h)
      have hne_succ : j.succ ≠ idx := fun h ↦ hj_ne_j₁ (Fin.succ_inj.mp h)
      dsimp only [term]
      rw [harqStageTime_update_of_ne N β x hne_cast, harqStageTime_update_of_ne N β x hne_succ,
        Function.update_of_ne hne_cast]
    rw [hterm_j₂, hterm_j₁, hrest]
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun x : ℝ ↦ x + ((idx : ℕ) + 1 : ℝ) * β) 1 (N idx) :=
    (hasDerivAt_id (N idx)).add_const _
  have hg_comp : HasDerivAt (fun x : ℝ ↦ g (x + ((idx : ℕ) + 1 : ℝ) * β)) (g' * 1) (N idx) := by
    rw [harqStageTime_def] at hg
    exact hg.comp (N idx) hlin
  rw [mul_one] at hg_comp
  have hterm1 := (((hasDerivAt_const (N idx)
    (g (harqStageTime N β i.castSucc.castSucc))).sub hg_comp).mul_const (P (N i.castSucc.castSucc)))
  have hterm2 := (hg_comp.sub_const (g (harqStageTime N β i.succ.succ))).mul hP
  rw [← harqStageTime_def N β idx] at hterm2
  have hsum := hterm1.add hterm2
  have hderiv_eq : (0 - g') * P (N i.castSucc.castSucc) +
        (g' * P (N idx) + (g (harqStageTime N β idx) - g (harqStageTime N β i.succ.succ)) * P') =
      g' * (P (N i.castSucc.succ) - P (N i.castSucc.castSucc)) +
        (g (harqStageTime N β i.castSucc.succ) - g (harqStageTime N β i.succ.succ)) * P' := by
    change (0 - g') * P (N i.castSucc.castSucc) + (g' * P (N i.castSucc.succ) +
        (g (harqStageTime N β i.castSucc.succ) - g (harqStageTime N β i.succ.succ)) * P') = _
    ring
  rw [hderiv_eq] at hsum
  exact hsum.add_const _

/-- Partial derivative of $\mathbb{E}[\tau]$ with respect to $N_0$: $P(N_0) + (T_0 - T_1) P'$. -/
theorem hasDerivAt_harqMeanService_zero {m : ℕ} {P : ℝ → ℝ} {P' : ℝ}
    (N : Fin (m + 2) → ℝ) (β : ℝ) (hP : HasDerivAt P P' (N 0)) :
    HasDerivAt (fun x ↦ harqMeanService P (Function.update N 0 x) β)
      (P (N 0) + (harqStageTime N β 0 - harqStageTime N β (Fin.succ 0)) * P') (N 0) := by
  have h := hasDerivAt_sum_mul_harqStageProb_zero N β hP (hasDerivAt_id (harqStageTime N β 0))
  simp only [id_eq, one_mul, ← harqMeanService_def] at h
  exact h

/-- Explicit blocklength form of $\partial \mathbb{E}[\tau] / \partial N_0$. -/
theorem hasDerivAt_harqMeanService_zero' {m : ℕ} {P : ℝ → ℝ} {P' : ℝ}
    (N : Fin (m + 2) → ℝ) (β : ℝ) (hP : HasDerivAt P P' (N 0)) :
    HasDerivAt (fun x ↦ harqMeanService P (Function.update N 0 x) β)
      (P (N 0) + (N 0 + β - (N (Fin.succ 0) + 2 * β)) * P') (N 0) := by
  have h := hasDerivAt_harqMeanService_zero N β hP
  rw [harqStageTime_zero, harqStageTime_succ, Fin.val_zero, Nat.cast_zero, zero_add] at h
  exact h

/-- Partial derivative of $\mathbb{E}[\tau]$ with respect to interior blocklength $N_f$. -/
theorem hasDerivAt_harqMeanService_succ_castSucc {m : ℕ} {P : ℝ → ℝ} {P' : ℝ}
    (N : Fin (m + 2) → ℝ) (β : ℝ) (i : Fin m) (hP : HasDerivAt P P' (N i.castSucc.succ)) :
    HasDerivAt (fun x ↦ harqMeanService P (Function.update N i.castSucc.succ x) β)
      (P (N i.castSucc.succ) - P (N i.castSucc.castSucc) +
        (harqStageTime N β i.castSucc.succ - harqStageTime N β i.succ.succ) * P')
      (N i.castSucc.succ) := by
  have h := hasDerivAt_sum_mul_harqStageProb_succ_castSucc N β i hP
    (hasDerivAt_id (harqStageTime N β i.castSucc.succ))
  simp only [id_eq, one_mul, ← harqMeanService_def] at h
  exact h

/-- Partial derivative of $\mathbb{E}[\tau^2]$ with respect to initial blocklength $N_0$. -/
theorem hasDerivAt_harqSecondMomentService_zero {m : ℕ} {P : ℝ → ℝ} {P' : ℝ}
    (N : Fin (m + 2) → ℝ) (β : ℝ) (hP : HasDerivAt P P' (N 0)) :
    HasDerivAt (fun x ↦ harqSecondMomentService P (Function.update N 0 x) β)
      (2 * harqStageTime N β 0 * P (N 0) +
        ((harqStageTime N β 0) ^ 2 - (harqStageTime N β (Fin.succ 0)) ^ 2) * P') (N 0) := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * harqStageTime N β 0) (harqStageTime N β 0) := by
    simpa using (hasDerivAt_pow 2 (harqStageTime N β 0))
  have h := hasDerivAt_sum_mul_harqStageProb_zero N β hP hsq
  simp_rw [← harqSecondMomentService_def] at h
  exact h

/-- Explicit blocklength form of $\partial \mathbb{E}[\tau^2] / \partial N_0$. -/
theorem hasDerivAt_harqSecondMomentService_zero' {m : ℕ} {P : ℝ → ℝ} {P' : ℝ}
    (N : Fin (m + 2) → ℝ) (β : ℝ) (hP : HasDerivAt P P' (N 0)) :
    HasDerivAt (fun x ↦ harqSecondMomentService P (Function.update N 0 x) β)
      (2 * (N 0 + β) * P (N 0) + ((N 0 + β) ^ 2 - (N (Fin.succ 0) + 2 * β) ^ 2) * P') (N 0) := by
  have h := hasDerivAt_harqSecondMomentService_zero N β hP
  rw [harqStageTime_zero, harqStageTime_succ, Fin.val_zero, Nat.cast_zero, zero_add] at h
  exact h

/-- Partial derivative of $\mathbb{E}[\tau^2]$ with respect to interior blocklength $N_f$. -/
theorem hasDerivAt_harqSecondMomentService_succ_castSucc {m : ℕ} {P : ℝ → ℝ} {P' : ℝ}
    (N : Fin (m + 2) → ℝ) (β : ℝ) (i : Fin m) (hP : HasDerivAt P P' (N i.castSucc.succ)) :
    HasDerivAt (fun x ↦ harqSecondMomentService P (Function.update N i.castSucc.succ x) β)
      (2 * harqStageTime N β i.castSucc.succ * (P (N i.castSucc.succ) - P (N i.castSucc.castSucc)) +
        ((harqStageTime N β i.castSucc.succ) ^ 2 -
          (harqStageTime N β i.succ.succ) ^ 2) * P') (N i.castSucc.succ) := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2)
      (2 * harqStageTime N β i.castSucc.succ) (harqStageTime N β i.castSucc.succ) := by
    simpa using (hasDerivAt_pow 2 (harqStageTime N β i.castSucc.succ))
  have h := hasDerivAt_sum_mul_harqStageProb_succ_castSucc N β i hP hsq
  simp_rw [← harqSecondMomentService_def] at h
  exact h

/-- Partial derivative of `harqAuxObjective` with respect to initial blocklength $N_0$. -/
theorem hasDerivAt_harqAuxObjective_zero {m : ℕ} {P : ℝ → ℝ} {P' : ℝ}
    (N : Fin (m + 2) → ℝ) (β lmda : ℝ) (hP : HasDerivAt P P' (N 0)) :
    HasDerivAt (fun x ↦ harqAuxObjective P (Function.update N 0 x) β lmda)
      ((1 - lmda) * (P (N 0) + (harqStageTime N β 0 - harqStageTime N β (Fin.succ 0)) * P') +
        (1 / 2) * (2 * harqStageTime N β 0 * P (N 0) +
          ((harqStageTime N β 0) ^ 2 - (harqStageTime N β (Fin.succ 0)) ^ 2) * P')) (N 0) := by
  simp_rw [harqAuxObjective_def, auxObjectiveFromMoments_def]
  exact ((hasDerivAt_harqMeanService_zero N β hP).const_mul (1 - lmda)).add
    ((hasDerivAt_harqSecondMomentService_zero N β hP).const_mul (1 / 2))

/-- Exact `deriv` formula for `harqAuxObjective` with respect to $N_0$. -/
theorem deriv_harqAuxObjective_zero {m : ℕ} {P : ℝ → ℝ} {P' : ℝ}
    (N : Fin (m + 2) → ℝ) (β lmda : ℝ) (hP : HasDerivAt P P' (N 0)) :
    deriv (fun x ↦ harqAuxObjective P (Function.update N 0 x) β lmda) (N 0) =
      (1 - lmda) * (P (N 0) + (harqStageTime N β 0 - harqStageTime N β (Fin.succ 0)) * P') +
        (1 / 2) * (2 * harqStageTime N β 0 * P (N 0) +
          ((harqStageTime N β 0) ^ 2 - (harqStageTime N β (Fin.succ 0)) ^ 2) * P') :=
  (hasDerivAt_harqAuxObjective_zero N β lmda hP).deriv

/-- Partial derivative of `harqAuxObjective` with respect to interior blocklength $N_{i+1}$. -/
theorem hasDerivAt_harqAuxObjective_succ_castSucc {m : ℕ} {P : ℝ → ℝ} {P' : ℝ}
    (N : Fin (m + 2) → ℝ) (β lmda : ℝ) (i : Fin m) (hP : HasDerivAt P P' (N i.castSucc.succ)) :
    HasDerivAt (fun x ↦ harqAuxObjective P (Function.update N i.castSucc.succ x) β lmda)
      ((1 - lmda) * (P (N i.castSucc.succ) - P (N i.castSucc.castSucc) +
          (harqStageTime N β i.castSucc.succ - harqStageTime N β i.succ.succ) * P') +
        (1 / 2) * (2 * harqStageTime N β i.castSucc.succ *
            (P (N i.castSucc.succ) - P (N i.castSucc.castSucc)) +
          ((harqStageTime N β i.castSucc.succ) ^ 2 -
            (harqStageTime N β i.succ.succ) ^ 2) * P')) (N i.castSucc.succ) := by
  simp_rw [harqAuxObjective_def, auxObjectiveFromMoments_def]
  exact ((hasDerivAt_harqMeanService_succ_castSucc N β i hP).const_mul (1 - lmda)).add
    ((hasDerivAt_harqSecondMomentService_succ_castSucc N β i hP).const_mul (1 / 2))

/-- Exact `deriv` formula for `harqAuxObjective` with respect to interior $N_{i+1}$. -/
theorem deriv_harqAuxObjective_succ_castSucc {m : ℕ} {P : ℝ → ℝ} {P' : ℝ}
    (N : Fin (m + 2) → ℝ) (β lmda : ℝ) (i : Fin m) (hP : HasDerivAt P P' (N i.castSucc.succ)) :
    deriv (fun x ↦ harqAuxObjective P (Function.update N i.castSucc.succ x) β lmda)
        (N i.castSucc.succ) =
      (1 - lmda) * (P (N i.castSucc.succ) - P (N i.castSucc.castSucc) +
          (harqStageTime N β i.castSucc.succ - harqStageTime N β i.succ.succ) * P') +
        (1 / 2) * (2 * harqStageTime N β i.castSucc.succ *
            (P (N i.castSucc.succ) - P (N i.castSucc.castSucc)) +
          ((harqStageTime N β i.castSucc.succ) ^ 2 -
            (harqStageTime N β i.succ.succ) ^ 2) * P') :=
  (hasDerivAt_harqAuxObjective_succ_castSucc N β lmda i hP).deriv

/-! ### 3. Sequential SDO stationarity quadratics, local-minima necessity, and rejection -/

/-- Initial SDO stationarity quadratic constant term $c(N_1, \lambda)$. -/
def sdoCoeffInitial (P P' : ℝ → ℝ) (β N₁ lmda : ℝ) : ℝ :=
  2 * (1 - lmda) * (P N₁ / P' N₁ + (N₁ + β)) + 2 * (N₁ + β) * (P N₁ / P' N₁ + (N₁ + β) / 2)

/-- Definitional expansion of `sdoCoeffInitial`. -/
theorem sdoCoeffInitial_def (P P' : ℝ → ℝ) (β N₁ lmda : ℝ) :
    sdoCoeffInitial P P' β N₁ lmda =
      2 * (1 - lmda) * (P N₁ / P' N₁ + (N₁ + β)) +
        2 * (N₁ + β) * (P N₁ / P' N₁ + (N₁ + β) / 2) := by rfl

/-- Reduced discriminant $(1 - \lambda)^2 + c(N_1, \lambda)$ of the initial SDO quadratic. -/
def sdoDiscriminantInitial (P P' : ℝ → ℝ) (β N₁ lmda : ℝ) : ℝ :=
  (1 - lmda) ^ 2 + sdoCoeffInitial P P' β N₁ lmda

/-- Definitional expansion of `sdoDiscriminantInitial`. -/
theorem sdoDiscriminantInitial_def (P P' : ℝ → ℝ) (β N₁ lmda : ℝ) :
    sdoDiscriminantInitial P P' β N₁ lmda = (1 - lmda) ^ 2 + sdoCoeffInitial P P' β N₁ lmda := by
  rfl

/-- Larger root $N_2 = -(1 - \lambda) + \sqrt{(1 - \lambda)^2 + c(N_1, \lambda)} - 2\beta$. -/
def sdoNextBlocklengthInitialPlus (P P' : ℝ → ℝ) (β N₁ lmda : ℝ) : ℝ :=
  -(1 - lmda) + √(sdoDiscriminantInitial P P' β N₁ lmda) - 2 * β

/-- Definitional expansion of `sdoNextBlocklengthInitialPlus`. -/
theorem sdoNextBlocklengthInitialPlus_def (P P' : ℝ → ℝ) (β N₁ lmda : ℝ) :
    sdoNextBlocklengthInitialPlus P P' β N₁ lmda =
      -(1 - lmda) + √(sdoDiscriminantInitial P P' β N₁ lmda) - 2 * β := by rfl

/-- Smaller root $N_2 = -(1 - \lambda) - \sqrt{(1 - \lambda)^2 + c(N_1, \lambda)} - 2\beta$. -/
def sdoNextBlocklengthInitialMinus (P P' : ℝ → ℝ) (β N₁ lmda : ℝ) : ℝ :=
  -(1 - lmda) - √(sdoDiscriminantInitial P P' β N₁ lmda) - 2 * β

/-- Definitional expansion of `sdoNextBlocklengthInitialMinus`. -/
theorem sdoNextBlocklengthInitialMinus_def (P P' : ℝ → ℝ) (β N₁ lmda : ℝ) :
    sdoNextBlocklengthInitialMinus P P' β N₁ lmda =
      -(1 - lmda) - √(sdoDiscriminantInitial P P' β N₁ lmda) - 2 * β := by rfl

/-- Factorization of $\partial J / \partial N_0$ via the initial SDO quadratic in $N_1 + 2\beta$. -/
theorem harqAuxObjective_deriv_zero_eq_neg_half_mul_quad {m : ℕ} (P P' : ℝ → ℝ)
    (N : Fin (m + 2) → ℝ) (β lmda : ℝ) (hP' : P' (N 0) ≠ 0) :
    (1 - lmda) * (P (N 0) + (harqStageTime N β 0 - harqStageTime N β (Fin.succ 0)) * P' (N 0)) +
      (1 / 2) * (2 * harqStageTime N β 0 * P (N 0) +
        ((harqStageTime N β 0) ^ 2 - (harqStageTime N β (Fin.succ 0)) ^ 2) * P' (N 0)) =
      -(1 / 2) * P' (N 0) *
        ((N (Fin.succ 0) + 2 * β) ^ 2 + 2 * (1 - lmda) * (N (Fin.succ 0) + 2 * β) -
          sdoCoeffInitial P P' β (N 0) lmda) := by
  rw [harqStageTime_zero, harqStageTime_succ, Fin.val_zero, Nat.cast_zero, zero_add,
    sdoCoeffInitial_def]
  field_simp [hP']
  ring

/-- For $P'(N_0) \ne 0$, $\partial J / \partial N_0 = 0$ iff $N_1$ solves the initial SDO
quadratic. -/
theorem harqAuxObjective_deriv_zero_eq_zero_iff_quad {m : ℕ} (P P' : ℝ → ℝ)
    (N : Fin (m + 2) → ℝ) (β lmda : ℝ) (hP' : P' (N 0) ≠ 0) :
    (1 - lmda) * (P (N 0) + (harqStageTime N β 0 - harqStageTime N β (Fin.succ 0)) * P' (N 0)) +
      (1 / 2) * (2 * harqStageTime N β 0 * P (N 0) +
        ((harqStageTime N β 0) ^ 2 - (harqStageTime N β (Fin.succ 0)) ^ 2) * P' (N 0)) = 0 ↔
      (N (Fin.succ 0) + 2 * β) ^ 2 + 2 * (1 - lmda) * (N (Fin.succ 0) + 2 * β) -
        sdoCoeffInitial P P' β (N 0) lmda = 0 := by
  rw [harqAuxObjective_deriv_zero_eq_neg_half_mul_quad P P' N β lmda hP']
  exact mul_eq_zero_iff_left (mul_ne_zero (by norm_num) hP')

private theorem sdoQuad_eq_zero_iff_sq_eq (N_next s lmda c : ℝ) :
    (N_next + s) ^ 2 + 2 * (1 - lmda) * (N_next + s) - c = 0 ↔
      (N_next + s + (1 - lmda)) ^ 2 = (1 - lmda) ^ 2 + c := by
  constructor <;> intro h <;> linarith

private theorem sdoQuad_eq_zero_iff_roots {N_next s lmda c : ℝ} (hdisc : 0 ≤ (1 - lmda) ^ 2 + c) :
    (N_next + s) ^ 2 + 2 * (1 - lmda) * (N_next + s) - c = 0 ↔
      N_next = -(1 - lmda) + √((1 - lmda) ^ 2 + c) - s ∨
        N_next = -(1 - lmda) - √((1 - lmda) ^ 2 + c) - s := by
  rw [sdoQuad_eq_zero_iff_sq_eq]
  conv_lhs => rw [← Real.sq_sqrt hdisc]
  rw [sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

/-- The initial SDO quadratic in $N_2$ has a real root iff `sdoDiscriminantInitial` $\ge 0$. -/
theorem exists_sdoInitialQuad_eq_zero_iff (P P' : ℝ → ℝ) (β N₁ lmda : ℝ) :
    (∃ N₂ : ℝ, (N₂ + 2 * β) ^ 2 + 2 * (1 - lmda) * (N₂ + 2 * β) -
      sdoCoeffInitial P P' β N₁ lmda = 0) ↔ 0 ≤ sdoDiscriminantInitial P P' β N₁ lmda := by
  rw [sdoDiscriminantInitial_def]
  constructor
  · rintro ⟨N₂, hN₂⟩
    rw [sdoQuad_eq_zero_iff_sq_eq] at hN₂
    rw [← hN₂]
    exact sq_nonneg _
  · intro hdisc
    refine ⟨sdoNextBlocklengthInitialPlus P P' β N₁ lmda, ?_⟩
    rw [sdoQuad_eq_zero_iff_roots hdisc, sdoNextBlocklengthInitialPlus_def,
      sdoDiscriminantInitial_def]
    exact Or.inl rfl

/-- Nonnegative-discriminant root characterization for the initial SDO quadratic. -/
theorem sdoInitialQuad_eq_zero_iff (P P' : ℝ → ℝ) (β N₁ N₂ lmda : ℝ)
    (hdisc : 0 ≤ sdoDiscriminantInitial P P' β N₁ lmda) :
    (N₂ + 2 * β) ^ 2 + 2 * (1 - lmda) * (N₂ + 2 * β) - sdoCoeffInitial P P' β N₁ lmda = 0 ↔
      N₂ = sdoNextBlocklengthInitialPlus P P' β N₁ lmda ∨
        N₂ = sdoNextBlocklengthInitialMinus P P' β N₁ lmda := by
  rw [sdoDiscriminantInitial_def] at hdisc
  rw [sdoQuad_eq_zero_iff_roots hdisc, sdoNextBlocklengthInitialPlus_def,
    sdoNextBlocklengthInitialMinus_def, sdoDiscriminantInitial_def]

/-- General-step SDO stationarity quadratic coefficient $c(N_f, N_{f-1}, \lambda)$. -/
def sdoCoeffStep (P P' : ℝ → ℝ) (β : ℝ) (f : ℕ) (N_f N_prev lmda : ℝ) : ℝ :=
  2 * (1 - lmda) * ((P N_f - P N_prev) / P' N_f + (N_f + (f : ℝ) * β)) +
    2 * (N_f + (f : ℝ) * β) * ((P N_f - P N_prev) / P' N_f + (N_f + (f : ℝ) * β) / 2)

/-- Definitional expansion of `sdoCoeffStep`. -/
theorem sdoCoeffStep_def (P P' : ℝ → ℝ) (β : ℝ) (f : ℕ) (N_f N_prev lmda : ℝ) :
    sdoCoeffStep P P' β f N_f N_prev lmda =
      2 * (1 - lmda) * ((P N_f - P N_prev) / P' N_f + (N_f + (f : ℝ) * β)) +
        2 * (N_f + (f : ℝ) * β) * ((P N_f - P N_prev) / P' N_f + (N_f + (f : ℝ) * β) / 2) := by
  rfl

/-- Reduced discriminant $(1 - \lambda)^2 + c(N_f, N_{f-1}, \lambda)$ of the step SDO quadratic. -/
def sdoDiscriminantStep (P P' : ℝ → ℝ) (β : ℝ) (f : ℕ) (N_f N_prev lmda : ℝ) : ℝ :=
  (1 - lmda) ^ 2 + sdoCoeffStep P P' β f N_f N_prev lmda

/-- Definitional expansion of `sdoDiscriminantStep`. -/
theorem sdoDiscriminantStep_def (P P' : ℝ → ℝ) (β : ℝ) (f : ℕ) (N_f N_prev lmda : ℝ) :
    sdoDiscriminantStep P P' β f N_f N_prev lmda =
      (1 - lmda) ^ 2 + sdoCoeffStep P P' β f N_f N_prev lmda := by rfl

/-- Larger root $N_{f+1}$ of the general-step SDO stationarity quadratic equation. -/
def sdoNextBlocklengthStepPlus (P P' : ℝ → ℝ) (β : ℝ) (f : ℕ) (N_f N_prev lmda : ℝ) : ℝ :=
  -(1 - lmda) + √(sdoDiscriminantStep P P' β f N_f N_prev lmda) - ((f : ℝ) + 1) * β

/-- Definitional expansion of `sdoNextBlocklengthStepPlus`. -/
theorem sdoNextBlocklengthStepPlus_def (P P' : ℝ → ℝ) (β : ℝ) (f : ℕ) (N_f N_prev lmda : ℝ) :
    sdoNextBlocklengthStepPlus P P' β f N_f N_prev lmda =
      -(1 - lmda) + √(sdoDiscriminantStep P P' β f N_f N_prev lmda) - ((f : ℝ) + 1) * β := by rfl

/-- Smaller root $N_{f+1}$ of the general-step SDO stationarity quadratic equation. -/
def sdoNextBlocklengthStepMinus (P P' : ℝ → ℝ) (β : ℝ) (f : ℕ) (N_f N_prev lmda : ℝ) : ℝ :=
  -(1 - lmda) - √(sdoDiscriminantStep P P' β f N_f N_prev lmda) - ((f : ℝ) + 1) * β

/-- Definitional expansion of `sdoNextBlocklengthStepMinus`. -/
theorem sdoNextBlocklengthStepMinus_def (P P' : ℝ → ℝ) (β : ℝ) (f : ℕ) (N_f N_prev lmda : ℝ) :
    sdoNextBlocklengthStepMinus P P' β f N_f N_prev lmda =
      -(1 - lmda) - √(sdoDiscriminantStep P P' β f N_f N_prev lmda) - ((f : ℝ) + 1) * β := by rfl

/-- Factorization of $\partial J / \partial N_{i+1}$ via the step SDO quadratic in $T_{i+2}$. -/
theorem harqAuxObjective_deriv_succ_castSucc_eq_neg_half_mul_quad {m : ℕ} (P P' : ℝ → ℝ)
    (N : Fin (m + 2) → ℝ) (β lmda : ℝ) (i : Fin m) (hP' : P' (N i.castSucc.succ) ≠ 0) :
    (1 - lmda) * (P (N i.castSucc.succ) - P (N i.castSucc.castSucc) +
        (harqStageTime N β i.castSucc.succ - harqStageTime N β i.succ.succ) *
          P' (N i.castSucc.succ)) +
      (1 / 2) * (2 * harqStageTime N β i.castSucc.succ *
          (P (N i.castSucc.succ) - P (N i.castSucc.castSucc)) +
        ((harqStageTime N β i.castSucc.succ) ^ 2 -
          (harqStageTime N β i.succ.succ) ^ 2) * P' (N i.castSucc.succ)) =
      -(1 / 2) * P' (N i.castSucc.succ) *
        ((harqStageTime N β i.succ.succ) ^ 2 + 2 * (1 - lmda) * harqStageTime N β i.succ.succ -
          sdoCoeffStep P P' β ((i : ℕ) + 2) (N i.castSucc.succ) (N i.castSucc.castSucc) lmda) := by
  have hT_curr : harqStageTime N β i.castSucc.succ =
      N i.castSucc.succ + (((i : ℕ) + 2 : ℕ) : ℝ) * β := by
    rw [harqStageTime_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_ofNat]
  rw [hT_curr, sdoCoeffStep_def]
  field_simp [hP']
  ring

/-- For $P'(N_{i+1}) \ne 0$, $\partial J / \partial N_{i+1} = 0$ iff $T_{i+2}$ solves the step
quadratic. -/
theorem harqAuxObjective_deriv_succ_castSucc_eq_zero_iff_quad {m : ℕ} (P P' : ℝ → ℝ)
    (N : Fin (m + 2) → ℝ) (β lmda : ℝ) (i : Fin m) (hP' : P' (N i.castSucc.succ) ≠ 0) :
    (1 - lmda) * (P (N i.castSucc.succ) - P (N i.castSucc.castSucc) +
        (harqStageTime N β i.castSucc.succ - harqStageTime N β i.succ.succ) *
          P' (N i.castSucc.succ)) +
      (1 / 2) * (2 * harqStageTime N β i.castSucc.succ *
          (P (N i.castSucc.succ) - P (N i.castSucc.castSucc)) +
        ((harqStageTime N β i.castSucc.succ) ^ 2 -
          (harqStageTime N β i.succ.succ) ^ 2) * P' (N i.castSucc.succ)) = 0 ↔
      (harqStageTime N β i.succ.succ) ^ 2 + 2 * (1 - lmda) * harqStageTime N β i.succ.succ -
        sdoCoeffStep P P' β ((i : ℕ) + 2) (N i.castSucc.succ) (N i.castSucc.castSucc) lmda = 0 := by
  rw [harqAuxObjective_deriv_succ_castSucc_eq_neg_half_mul_quad P P' N β lmda i hP']
  exact mul_eq_zero_iff_left (mul_ne_zero (by norm_num) hP')

/-- The general-step SDO quadratic has a real root iff `sdoDiscriminantStep` is nonnegative. -/
theorem exists_sdoStepQuad_eq_zero_iff (P P' : ℝ → ℝ) (β : ℝ) (f : ℕ) (N_f N_prev lmda : ℝ) :
    (∃ N_next : ℝ,
      (N_next + ((f : ℝ) + 1) * β) ^ 2 + 2 * (1 - lmda) * (N_next + ((f : ℝ) + 1) * β) -
        sdoCoeffStep P P' β f N_f N_prev lmda = 0) ↔
      0 ≤ sdoDiscriminantStep P P' β f N_f N_prev lmda := by
  rw [sdoDiscriminantStep_def]
  constructor
  · rintro ⟨N_next, hN⟩
    rw [sdoQuad_eq_zero_iff_sq_eq] at hN
    rw [← hN]
    exact sq_nonneg _
  · intro hdisc
    refine ⟨sdoNextBlocklengthStepPlus P P' β f N_f N_prev lmda, ?_⟩
    rw [sdoQuad_eq_zero_iff_roots hdisc, sdoNextBlocklengthStepPlus_def, sdoDiscriminantStep_def]
    exact Or.inl rfl

/-- Nonnegative-discriminant root characterization for the general-step SDO quadratic. -/
theorem sdoStepQuad_eq_zero_iff (P P' : ℝ → ℝ) (β : ℝ) (f : ℕ) (N_f N_prev N_next lmda : ℝ)
    (hdisc : 0 ≤ sdoDiscriminantStep P P' β f N_f N_prev lmda) :
    (N_next + ((f : ℝ) + 1) * β) ^ 2 + 2 * (1 - lmda) * (N_next + ((f : ℝ) + 1) * β) -
      sdoCoeffStep P P' β f N_f N_prev lmda = 0 ↔
      N_next = sdoNextBlocklengthStepPlus P P' β f N_f N_prev lmda ∨
        N_next = sdoNextBlocklengthStepMinus P P' β f N_f N_prev lmda := by
  rw [sdoDiscriminantStep_def] at hdisc
  rw [sdoQuad_eq_zero_iff_roots hdisc, sdoNextBlocklengthStepPlus_def,
    sdoNextBlocklengthStepMinus_def, sdoDiscriminantStep_def]

/-! #### First-order SDO necessary optimality conditions and sequence rejection -/

private lemma isFeasibleSchedule_update_zero {m : ℕ} {k N_max x : ℝ} {N : Fin (m + 2) → ℝ}
    (hN : IsFeasibleSchedule k N_max N) (hx : x ∈ Set.Ioo k (N (Fin.succ 0))) :
    IsFeasibleSchedule k N_max (Function.update N 0 x) := by
  rw [isFeasibleSchedule_iff] at hN ⊢
  refine ⟨by rw [Function.update_self]; exact hx.1, ?_, ?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro j
    rcases eq_or_ne j 0 with rfl | hj
    · rw [Fin.castSucc_zero, Function.update_self, Function.update_of_ne (Fin.succ_ne_zero 0)]
      exact hx.2
    · have hc_ne : j.castSucc ≠ (0 : Fin (m + 2)) := by simp [Fin.ext_iff, hj]
      have hs_ne : j.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero j
      rw [Function.update_of_ne hc_ne, Function.update_of_ne hs_ne]
      exact hN.2.1 (Fin.castSucc_lt_succ (i := j))
  · rw [Function.update_of_ne Fin.last_pos.ne']
    exact hN.2.2

private lemma isFeasibleSchedule_update_succ_castSucc {m : ℕ} {k N_max x : ℝ}
    {N : Fin (m + 2) → ℝ} (hN : IsFeasibleSchedule k N_max N) (i : Fin m)
    (hx : x ∈ Set.Ioo (N i.castSucc.castSucc) (N i.succ.succ)) :
    IsFeasibleSchedule k N_max (Function.update N i.castSucc.succ x) := by
  rw [isFeasibleSchedule_iff] at hN ⊢
  have h0_ne : (0 : Fin (m + 2)) ≠ i.castSucc.succ := (Fin.succ_ne_zero i.castSucc).symm
  have hlast_ne : Fin.last (m + 1) ≠ i.castSucc.succ := (Fin.castSucc_ne_last i.succ).symm
  refine ⟨by rw [Function.update_of_ne h0_ne]; exact hN.1, ?_, ?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro j
    by_cases hj1 : j = i.castSucc
    · subst hj1
      have hne1 : i.castSucc.castSucc ≠ i.castSucc.succ := (Fin.castSucc_lt_succ).ne
      rw [Function.update_of_ne hne1, Function.update_self]
      exact hx.1
    · by_cases hj2 : j = i.succ
      · subst hj2
        have hne2 : i.succ.succ ≠ i.castSucc.succ := by
          simp [Fin.ext_iff]
        rw [Fin.castSucc_succ, Function.update_self, Function.update_of_ne hne2]
        exact hx.2
      · have hc_ne : j.castSucc ≠ i.castSucc.succ :=
          fun heq ↦ hj2 (Fin.castSucc_inj.mp (heq.trans (Fin.castSucc_succ i).symm))
        have hs_ne : j.succ ≠ i.castSucc.succ := fun heq ↦ hj1 (Fin.succ_inj.mp heq)
        rw [Function.update_of_ne hc_ne, Function.update_of_ne hs_ne]
        exact hN.2.1 (Fin.castSucc_lt_succ (i := j))
  · rw [Function.update_of_ne hlast_ne]
    exact hN.2.2

/-- A feasible schedule minimizing `harqAuxObjective` satisfies $\partial J / \partial N_0 = 0$
whenever $P$ is differentiable at $N_0$. -/
theorem harqAuxObjective_deriv_zero_eq_zero_of_isMinOn {m : ℕ} {P : ℝ → ℝ} {P' k N_max β lmda : ℝ}
    {N : Fin (m + 2) → ℝ} (hN : IsFeasibleSchedule k N_max N)
    (hmin : IsMinOn (fun M ↦ harqAuxObjective P M β lmda)
      { M | IsFeasibleSchedule k N_max M } N)
    (hP : HasDerivAt P P' (N 0)) :
    (1 - lmda) * (P (N 0) + (harqStageTime N β 0 - harqStageTime N β (Fin.succ 0)) * P') +
      (1 / 2) * (2 * harqStageTime N β 0 * P (N 0) +
        ((harqStageTime N β 0) ^ 2 - (harqStageTime N β (Fin.succ 0)) ^ 2) * P') = 0 := by
  have hN' := isFeasibleSchedule_iff.mp hN
  have hmem : N 0 ∈ Set.Ioo k (N (Fin.succ 0)) := ⟨hN'.1, hN'.2.1 (Fin.succ_pos 0)⟩
  have hmin_coord : IsMinOn (fun x ↦ harqAuxObjective P (Function.update N 0 x) β lmda)
      (Set.Ioo k (N (Fin.succ 0))) (N 0) := fun x hx ↦ by
    simpa [Function.update_eq_self] using hmin (isFeasibleSchedule_update_zero hN hx)
  have hloc : IsLocalMin (fun x ↦ harqAuxObjective P (Function.update N 0 x) β lmda) (N 0) :=
    hmin_coord.isLocalMin (isOpen_Ioo.mem_nhds hmem)
  exact hloc.hasDerivAt_eq_zero (hasDerivAt_harqAuxObjective_zero N β lmda hP)

/-- Necessary SDO initial-step condition: if $N$ minimizes `harqAuxObjective` over feasible
schedules and $P'(N_0) \ne 0$, then `sdoDiscriminantInitial` $\ge 0$ and $N_1$ is one of the
initial SDO quadratic roots. -/
theorem sdoNextBlocklengthInitial_eq_of_isMinOn {m : ℕ} {P P' : ℝ → ℝ} {k N_max β lmda : ℝ}
    {N : Fin (m + 2) → ℝ} (hN : IsFeasibleSchedule k N_max N)
    (hmin : IsMinOn (fun M ↦ harqAuxObjective P M β lmda)
      { M | IsFeasibleSchedule k N_max M } N)
    (hP : HasDerivAt P (P' (N 0)) (N 0)) (hP' : P' (N 0) ≠ 0) :
    0 ≤ sdoDiscriminantInitial P P' β (N 0) lmda ∧
      (N (Fin.succ 0) = sdoNextBlocklengthInitialPlus P P' β (N 0) lmda ∨
        N (Fin.succ 0) = sdoNextBlocklengthInitialMinus P P' β (N 0) lmda) := by
  have hderiv := harqAuxObjective_deriv_zero_eq_zero_of_isMinOn hN hmin hP
  have hquad := (harqAuxObjective_deriv_zero_eq_zero_iff_quad P P' N β lmda hP').mp hderiv
  have hdisc : 0 ≤ sdoDiscriminantInitial P P' β (N 0) lmda :=
    (exists_sdoInitialQuad_eq_zero_iff P P' β (N 0) lmda).mp ⟨N (Fin.succ 0), hquad⟩
  exact ⟨hdisc, (sdoInitialQuad_eq_zero_iff P P' β (N 0) (N (Fin.succ 0)) lmda hdisc).mp hquad⟩

/-- SDO initial rejection criterion (negative discriminant): if `sdoDiscriminantInitial < 0`
at $N_0$, no feasible completion $N$ with differentiable nonstationary $P$ at $N_0$ can minimize
`harqAuxObjective`. -/
theorem not_isMinOn_of_sdoDiscriminantInitial_neg {m : ℕ} {P P' : ℝ → ℝ} {k N_max β lmda : ℝ}
    {N : Fin (m + 2) → ℝ} (hN : IsFeasibleSchedule k N_max N)
    (hP : HasDerivAt P (P' (N 0)) (N 0)) (hP' : P' (N 0) ≠ 0)
    (hdisc : sdoDiscriminantInitial P P' β (N 0) lmda < 0) :
    ¬ IsMinOn (fun M ↦ harqAuxObjective P M β lmda) { M | IsFeasibleSchedule k N_max M } N :=
  fun hmin ↦ not_le_of_gt hdisc (sdoNextBlocklengthInitial_eq_of_isMinOn hN hmin hP hP').1

/-- SDO initial rejection criterion (non-increasing root): if the larger initial SDO root fails
$N_0 < N_2^+$, no feasible completion $N$ can minimize `harqAuxObjective`. -/
theorem not_isMinOn_of_sdoNextBlocklengthInitial_le {m : ℕ} {P P' : ℝ → ℝ} {k N_max β lmda : ℝ}
    {N : Fin (m + 2) → ℝ} (hN : IsFeasibleSchedule k N_max N)
    (hP : HasDerivAt P (P' (N 0)) (N 0)) (hP' : P' (N 0) ≠ 0)
    (hle : sdoNextBlocklengthInitialPlus P P' β (N 0) lmda ≤ N 0) :
    ¬ IsMinOn (fun M ↦ harqAuxObjective P M β lmda) { M | IsFeasibleSchedule k N_max M } N := by
  intro hmin
  obtain ⟨_, hroot⟩ := sdoNextBlocklengthInitial_eq_of_isMinOn hN hmin hP hP'
  have hN' := isFeasibleSchedule_iff.mp hN
  have hlt : N 0 < N (Fin.succ 0) := hN'.2.1 (Fin.succ_pos 0)
  have hmlt : sdoNextBlocklengthInitialMinus P P' β (N 0) lmda ≤
      sdoNextBlocklengthInitialPlus P P' β (N 0) lmda := by
    rw [sdoNextBlocklengthInitialMinus_def, sdoNextBlocklengthInitialPlus_def]
    linarith [Real.sqrt_nonneg (sdoDiscriminantInitial P P' β (N 0) lmda)]
  rcases hroot with heq | heq <;> linarith

/-- A feasible schedule minimizing `harqAuxObjective` satisfies
$\partial J / \partial N_{i+1} = 0$ at every interior stage $i \in \mathrm{Fin}\,m$. -/
theorem harqAuxObjective_deriv_succ_castSucc_eq_zero_of_isMinOn {m : ℕ} {P : ℝ → ℝ}
    {P' k N_max β lmda : ℝ} {N : Fin (m + 2) → ℝ} (hN : IsFeasibleSchedule k N_max N) (i : Fin m)
    (hmin : IsMinOn (fun M ↦ harqAuxObjective P M β lmda)
      { M | IsFeasibleSchedule k N_max M } N)
    (hP : HasDerivAt P P' (N i.castSucc.succ)) :
    (1 - lmda) * (P (N i.castSucc.succ) - P (N i.castSucc.castSucc) +
        (harqStageTime N β i.castSucc.succ - harqStageTime N β i.succ.succ) * P') +
      (1 / 2) * (2 * harqStageTime N β i.castSucc.succ *
          (P (N i.castSucc.succ) - P (N i.castSucc.castSucc)) +
        ((harqStageTime N β i.castSucc.succ) ^ 2 -
          (harqStageTime N β i.succ.succ) ^ 2) * P') = 0 := by
  have hN' := isFeasibleSchedule_iff.mp hN
  have hmem : N i.castSucc.succ ∈ Set.Ioo (N i.castSucc.castSucc) (N i.succ.succ) :=
    ⟨hN'.2.1 (Fin.castSucc_lt_succ (i := i.castSucc)),
      hN'.2.1 (by rw [← Fin.castSucc_succ]; exact Fin.castSucc_lt_succ (i := i.succ))⟩
  have hmin_coord :
      IsMinOn (fun x ↦ harqAuxObjective P (Function.update N i.castSucc.succ x) β lmda)
        (Set.Ioo (N i.castSucc.castSucc) (N i.succ.succ)) (N i.castSucc.succ) := fun x hx ↦ by
    simpa [Function.update_eq_self] using
      hmin (isFeasibleSchedule_update_succ_castSucc hN i hx)
  have hloc :
      IsLocalMin (fun x ↦ harqAuxObjective P (Function.update N i.castSucc.succ x) β lmda)
        (N i.castSucc.succ) :=
    hmin_coord.isLocalMin (isOpen_Ioo.mem_nhds hmem)
  exact hloc.hasDerivAt_eq_zero (hasDerivAt_harqAuxObjective_succ_castSucc N β lmda i hP)

/-- Necessary SDO general-step condition: if $N$ minimizes `harqAuxObjective` over feasible
schedules and $P'(N_{i+1}) \ne 0$, then `sdoDiscriminantStep` $\ge 0$ and $N_{i+2}$ is one of
the step SDO quadratic roots. -/
theorem sdoNextBlocklengthStep_eq_of_isMinOn {m : ℕ} {P P' : ℝ → ℝ} {k N_max β lmda : ℝ}
    {N : Fin (m + 2) → ℝ} (hN : IsFeasibleSchedule k N_max N) (i : Fin m)
    (hmin : IsMinOn (fun M ↦ harqAuxObjective P M β lmda)
      { M | IsFeasibleSchedule k N_max M } N)
    (hP : HasDerivAt P (P' (N i.castSucc.succ)) (N i.castSucc.succ))
    (hP' : P' (N i.castSucc.succ) ≠ 0) :
    0 ≤ sdoDiscriminantStep P P' β ((i : ℕ) + 2) (N i.castSucc.succ)
        (N i.castSucc.castSucc) lmda ∧
      (N i.succ.succ = sdoNextBlocklengthStepPlus P P' β ((i : ℕ) + 2) (N i.castSucc.succ)
          (N i.castSucc.castSucc) lmda ∨
        N i.succ.succ = sdoNextBlocklengthStepMinus P P' β ((i : ℕ) + 2) (N i.castSucc.succ)
          (N i.castSucc.castSucc) lmda) := by
  have hderiv := harqAuxObjective_deriv_succ_castSucc_eq_zero_of_isMinOn hN i hmin hP
  have hquad :=
    (harqAuxObjective_deriv_succ_castSucc_eq_zero_iff_quad P P' N β lmda i hP').mp hderiv
  have hT_next : harqStageTime N β i.succ.succ =
      N i.succ.succ + ((((i : ℕ) + 2 : ℕ) : ℝ) + 1) * β := by
    rw [harqStageTime_succ, Fin.val_succ]
    push_cast
    ring
  rw [hT_next] at hquad
  have hdisc : 0 ≤ sdoDiscriminantStep P P' β ((i : ℕ) + 2) (N i.castSucc.succ)
      (N i.castSucc.castSucc) lmda :=
    (exists_sdoStepQuad_eq_zero_iff P P' β ((i : ℕ) + 2) (N i.castSucc.succ)
      (N i.castSucc.castSucc) lmda).mp ⟨N i.succ.succ, hquad⟩
  exact ⟨hdisc, (sdoStepQuad_eq_zero_iff P P' β ((i : ℕ) + 2) (N i.castSucc.succ)
    (N i.castSucc.castSucc) (N i.succ.succ) lmda hdisc).mp hquad⟩

/-- SDO general-step rejection criterion (negative discriminant). -/
theorem not_isMinOn_of_sdoDiscriminantStep_neg {m : ℕ} {P P' : ℝ → ℝ} {k N_max β lmda : ℝ}
    {N : Fin (m + 2) → ℝ} (hN : IsFeasibleSchedule k N_max N) (i : Fin m)
    (hP : HasDerivAt P (P' (N i.castSucc.succ)) (N i.castSucc.succ))
    (hP' : P' (N i.castSucc.succ) ≠ 0)
    (hdisc : sdoDiscriminantStep P P' β ((i : ℕ) + 2) (N i.castSucc.succ)
      (N i.castSucc.castSucc) lmda < 0) :
    ¬ IsMinOn (fun M ↦ harqAuxObjective P M β lmda) { M | IsFeasibleSchedule k N_max M } N :=
  fun hmin ↦ not_le_of_gt hdisc (sdoNextBlocklengthStep_eq_of_isMinOn hN i hmin hP hP').1

/-- SDO general-step rejection criterion (non-increasing root). -/
theorem not_isMinOn_of_sdoNextBlocklengthStep_le {m : ℕ} {P P' : ℝ → ℝ} {k N_max β lmda : ℝ}
    {N : Fin (m + 2) → ℝ} (hN : IsFeasibleSchedule k N_max N) (i : Fin m)
    (hP : HasDerivAt P (P' (N i.castSucc.succ)) (N i.castSucc.succ))
    (hP' : P' (N i.castSucc.succ) ≠ 0)
    (hle : sdoNextBlocklengthStepPlus P P' β ((i : ℕ) + 2) (N i.castSucc.succ)
      (N i.castSucc.castSucc) lmda ≤ N i.castSucc.succ) :
    ¬ IsMinOn (fun M ↦ harqAuxObjective P M β lmda) { M | IsFeasibleSchedule k N_max M } N := by
  intro hmin
  obtain ⟨_, hroot⟩ := sdoNextBlocklengthStep_eq_of_isMinOn hN i hmin hP hP'
  have hN' := isFeasibleSchedule_iff.mp hN
  have hlt : N i.castSucc.succ < N i.succ.succ := by
    rw [← Fin.castSucc_succ]
    exact hN'.2.1 (Fin.castSucc_lt_succ (i := i.succ))
  have hmlt : sdoNextBlocklengthStepMinus P P' β ((i : ℕ) + 2) (N i.castSucc.succ)
        (N i.castSucc.castSucc) lmda ≤
      sdoNextBlocklengthStepPlus P P' β ((i : ℕ) + 2) (N i.castSucc.succ)
        (N i.castSucc.castSucc) lmda := by
    rw [sdoNextBlocklengthStepMinus_def, sdoNextBlocklengthStepPlus_def]
    linarith [Real.sqrt_nonneg (sdoDiscriminantStep P P' β ((i : ℕ) + 2) (N i.castSucc.succ)
      (N i.castSucc.castSucc) lmda)]
  rcases hroot with heq | heq <;> linarith

/-! #### Formal characterization of the exponent discrepancy in printed eq. (26) -/

/-- Printed general-step SDO coefficient in eq. (26) with $(N_f + f\beta)^2 / 2$. -/
def sdoCoeffStepPrinted (P P' : ℝ → ℝ) (β : ℝ) (f : ℕ) (N_f N_prev lmda : ℝ) : ℝ :=
  2 * (1 - lmda) * ((P N_f - P N_prev) / P' N_f + (N_f + (f : ℝ) * β)) +
    2 * (N_f + (f : ℝ) * β) * ((P N_f - P N_prev) / P' N_f + (N_f + (f : ℝ) * β) ^ 2 / 2)

/-- Definitional expansion of `sdoCoeffStepPrinted`. -/
theorem sdoCoeffStepPrinted_def (P P' : ℝ → ℝ) (β : ℝ) (f : ℕ) (N_f N_prev lmda : ℝ) :
    sdoCoeffStepPrinted P P' β f N_f N_prev lmda =
      2 * (1 - lmda) * ((P N_f - P N_prev) / P' N_f + (N_f + (f : ℝ) * β)) +
        2 * (N_f + (f : ℝ) * β) *
          ((P N_f - P N_prev) / P' N_f + (N_f + (f : ℝ) * β) ^ 2 / 2) := by rfl

/-- Discrepancy `sdoCoeffStepPrinted - sdoCoeffStep = (N_f + f * β) ^ 2 * (N_f + f * β - 1)`. -/
theorem sdoCoeffStepPrinted_sub_sdoCoeffStep (P P' : ℝ → ℝ) (β : ℝ) (f : ℕ) (N_f N_prev lmda : ℝ) :
    sdoCoeffStepPrinted P P' β f N_f N_prev lmda - sdoCoeffStep P P' β f N_f N_prev lmda =
      (N_f + (f : ℝ) * β) ^ 2 * (N_f + (f : ℝ) * β - 1) := by
  rw [sdoCoeffStepPrinted_def, sdoCoeffStep_def]
  ring

/-- For $N_f + f\beta > 1$, `sdoCoeffStep` is strictly less than `sdoCoeffStepPrinted`. -/
theorem sdoCoeffStep_lt_sdoCoeffStepPrinted (P P' : ℝ → ℝ) (β : ℝ) (f : ℕ)
    (N_f N_prev lmda : ℝ) (hTf : 1 < N_f + (f : ℝ) * β) :
    sdoCoeffStep P P' β f N_f N_prev lmda < sdoCoeffStepPrinted P P' β f N_f N_prev lmda := by
  rw [← sub_pos, sdoCoeffStepPrinted_sub_sdoCoeffStep]
  exact mul_pos (sq_pos_of_pos (by linarith)) (by linarith)

/-- For $P'(N_{i+1}) \ne 0$ and $T_{i+1} > 1$, the printed step quadratic has nonzero derivative. -/
theorem harqAuxObjective_deriv_succ_castSucc_ne_zero_of_printed_quad {m : ℕ} (P P' : ℝ → ℝ)
    (N : Fin (m + 2) → ℝ) (β lmda : ℝ) (i : Fin m) (hP' : P' (N i.castSucc.succ) ≠ 0)
    (hTf : 1 < harqStageTime N β i.castSucc.succ) (hquad_printed :
      (harqStageTime N β i.succ.succ) ^ 2 + 2 * (1 - lmda) * harqStageTime N β i.succ.succ -
        sdoCoeffStepPrinted P P' β ((i : ℕ) + 2) (N i.castSucc.succ)
          (N i.castSucc.castSucc) lmda = 0) :
    (1 - lmda) * (P (N i.castSucc.succ) - P (N i.castSucc.castSucc) +
        (harqStageTime N β i.castSucc.succ - harqStageTime N β i.succ.succ) *
          P' (N i.castSucc.succ)) +
      (1 / 2) * (2 * harqStageTime N β i.castSucc.succ *
          (P (N i.castSucc.succ) - P (N i.castSucc.castSucc)) +
        ((harqStageTime N β i.castSucc.succ) ^ 2 -
          (harqStageTime N β i.succ.succ) ^ 2) * P' (N i.castSucc.succ)) ≠ 0 := by
  rw [harqAuxObjective_deriv_succ_castSucc_eq_neg_half_mul_quad P P' N β lmda i hP']
  have hT_curr : harqStageTime N β i.castSucc.succ =
      N i.castSucc.succ + (((i : ℕ) + 2 : ℕ) : ℝ) * β := by
    rw [harqStageTime_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_ofNat]
  have hdiff := sdoCoeffStepPrinted_sub_sdoCoeffStep P P' β ((i : ℕ) + 2)
    (N i.castSucc.succ) (N i.castSucc.castSucc) lmda
  rw [← hT_curr] at hdiff
  have hquad_val :
      (harqStageTime N β i.succ.succ) ^ 2 + 2 * (1 - lmda) * harqStageTime N β i.succ.succ -
        sdoCoeffStep P P' β ((i : ℕ) + 2) (N i.castSucc.succ) (N i.castSucc.castSucc) lmda =
      (harqStageTime N β i.castSucc.succ) ^ 2 * (harqStageTime N β i.castSucc.succ - 1) := by
    linarith
  rw [hquad_val]
  have hpos : 0 < (harqStageTime N β i.castSucc.succ) ^ 2 *
      (harqStageTime N β i.castSucc.succ - 1) :=
    mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  exact mul_ne_zero (mul_ne_zero (by norm_num) hP') (ne_of_gt hpos)

/-- Feasible schedules obeying the printed eq. (26) quadratic at stage $i + 1$ with
$T_{i+1} > 1$ fail the first-order optimality condition for `harqAuxObjective`. -/
theorem not_isMinOn_of_printed_step_quad {m : ℕ} {P P' : ℝ → ℝ} {k N_max β lmda : ℝ}
    {N : Fin (m + 2) → ℝ} (hN : IsFeasibleSchedule k N_max N) (i : Fin m)
    (hP : HasDerivAt P (P' (N i.castSucc.succ)) (N i.castSucc.succ))
    (hP' : P' (N i.castSucc.succ) ≠ 0) (hTf : 1 < harqStageTime N β i.castSucc.succ)
    (hquad_printed :
      (harqStageTime N β i.succ.succ) ^ 2 + 2 * (1 - lmda) * harqStageTime N β i.succ.succ -
        sdoCoeffStepPrinted P P' β ((i : ℕ) + 2) (N i.castSucc.succ)
          (N i.castSucc.castSucc) lmda = 0) :
    ¬ IsMinOn (fun M ↦ harqAuxObjective P M β lmda) { M | IsFeasibleSchedule k N_max M } N :=
  fun hmin ↦
    harqAuxObjective_deriv_succ_castSucc_ne_zero_of_printed_quad P P' N β lmda i hP' hTf
      hquad_printed (harqAuxObjective_deriv_succ_castSucc_eq_zero_of_isMinOn hN i hmin hP)

end Papers.arxiv_2102_07756

end

end
