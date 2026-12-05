/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengcheng Xu, Bruno Clerckx, Jianyun
   Zhang, "Multi-Antenna Joint Radar and Communications: Precoder Optimization and Weighted
   Sum-Rate vs Probing Power Tradeoff", arXiv:2101.11957 (v1), https://arxiv.org/abs/2101.11957,
   DOI: https://doi.org/10.1109/ACCESS.2020.3025156. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11957.Baselines
public import Papers.arxiv_2101_11957.SystemModel
public import Papers.arxiv_2101_11957.SeparatedWMMSE
public import Papers.arxiv_2101_11957.SharedWMMSE
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tradeoff Comparisons, Dominance Theorems, and Benchmark Witnesses

This module formalizes the separated-versus-FD, shared-versus-FD, and TD-versus-shared
dominance theorems, Pareto tradeoff monotonicity with respect to the regularization weight `ρ`,
single-user ULA WSR scaling bounds, time-averaged vs active radar-slot TD discrepancy witnesses,
and joint intended-domain simulation benchmark witnesses from Section V of Chengcheng Xu, Bruno
Clerckx, and Jianyun Zhang, *Multi-Antenna Joint Radar and Communications: Precoder Optimization
and Weighted Sum-Rate vs Probing Power Tradeoff* (`arXiv:2101.11957v1`), proved under standard
Lean axioms.

## Main declarations

* **Pareto tradeoff monotonicity**:
  `Papers.arxiv_2101_11957.sep_tradeoff_monotone`,
  `Papers.arxiv_2101_11957.shared_tradeoff_monotone`.
* **Dominance and single-user WSR scaling**:
  `Papers.arxiv_2101_11957.exists_fd_dominating_sepWSR`,
  `Papers.arxiv_2101_11957.exists_fd_strictly_dominating_sepWSR`,
  `Papers.arxiv_2101_11957.exists_fd_pareto_dominating_sep`,
  `Papers.arxiv_2101_11957.exists_shared_dominating_balanced_fdWSR`,
  `Papers.arxiv_2101_11957.ula_single_user_wsr_bounds`,
  `Papers.arxiv_2101_11957.exists_tdSlot_dominating_shared`,
  `Papers.arxiv_2101_11957.exists_tdSlot_strictly_dominating_shared`,
  `Papers.arxiv_2101_11957.exists_td_feasible_dominating_shared_witness`.
* **Time-averaged vs active radar-slot TD witnesses**:
  `Papers.arxiv_2101_11957.erratum_td_timeAvg_lt_fd`,
  `Papers.arxiv_2101_11957.erratum_td_timeAvg_benchmark_lt_fd`.
* **Joint Section V benchmark witnesses**:
  `Papers.arxiv_2101_11957.sectionV_benchmark_nonvacuity`,
  `Papers.arxiv_2101_11957.sectionV_optimization_nonvacuity`.

## Source correspondence

Anchored to `access.tex` (`arXiv:2101.11957v1`), Section V:

* Section V preamble & V.A (Fig. 2): `sep_tradeoff_monotone`,
  `shared_tradeoff_monotone`, `sectionV_benchmark_nonvacuity`, `sectionV_optimization_nonvacuity`.
* Section V.B (Fig. 4): `exists_fd_dominating_sepWSR`,
  `exists_fd_strictly_dominating_sepWSR`, `exists_fd_pareto_dominating_sep`,
  `exists_shared_dominating_balanced_fdWSR`, `ula_single_user_wsr_bounds`,
  `exists_tdSlot_dominating_shared`, `exists_tdSlot_strictly_dominating_shared`,
  `exists_td_feasible_dominating_shared_witness`, `erratum_td_timeAvg_lt_fd`,
  `erratum_td_timeAvg_benchmark_lt_fd`.

## Formalization notes

* **Time-division probing-power averaging convention** (`access.tex` `arXiv:2101.11957v1`,
  Section V.B, Fig. 4, and Section VI): Section V.B defines time division as spending a fraction
  `α` of time as an `N_t`-antenna BS and `1 - α` of time as an `N_t`-antenna MIMO radar with
  power budget `P_t`. In Fig. 4 at `α = 0.51`, the TD communication WSR is time-averaged
  (`tdWSR`, `α * sharedWSR`), whereas the plotted TD probing power at `32.04 dBm` (`1600 mW`) is
  the unaveraged active radar-slot probing power (`tdSlotProbingPower`, maximum
  `N_t * P_t = 1600 mW`) rather than the literal time-averaged probing power `tdProbingPower`
  (`(1 - α) * N_t * P_t = 784 mW ≈ 28.94 dBm`). As shown in `erratum_td_timeAvg_lt_fd` and
  `erratum_td_timeAvg_benchmark_lt_fd`, for any `1 / 2 < α ≤ 1`, literal time-averaged TD probing
  power lies strictly below both the FD maximum (`N_t * (P_t / 2) = 800 mW ≈ 29.03 dBm`) and the
  shared maximum (`N_t * P_t = 1600 mW`); accordingly, the claim that TD outperforms shared
  transmission for larger `α` requires the active radar-slot convention
  (`exists_tdSlot_dominating_shared`).
-/

public section

namespace Papers.arxiv_2101_11957

open Matrix PaperLib
open scoped ComplexConjugate ComplexOrder

/-! ### Pareto tradeoff monotonicity with respect to `ρ` (Section V) -/

section ParetoTradeoff

/-- Tradeoff monotonicity for the separated optimization problem (9): as the WSR regularization
weight increases (`0 ≤ ρ₁ < ρ₂`), any global maximizers `(P₁, Rx₁)` and `(P₂, Rx₂)` satisfy
`sepWSR(P₁, Rx₁) ≤ sepWSR(P₂, Rx₂)` and `sepProbingPower(Rx₂, P₂) ≤ sepProbingPower(Rx₁, P₁)`.
-/
theorem sep_tradeoff_monotone {Ntr Ntc K : ℕ} {Pr Pc ρ₁ ρ₂ : ℝ} {μ : Fin K → ℝ}
    {h : Fin K → Fin Ntc → ℂ} {f : Fin K → Fin Ntr → ℂ}
    {a₁ : Fin Ntr → ℂ} {a₂ : Fin Ntc → ℂ}
    {P₁ P₂ : Matrix (Fin Ntc) (Fin K) ℂ} {Rx₁ Rx₂ : Matrix (Fin Ntr) (Fin Ntr) ℂ}
    (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂)
    (hfeas₁ : IsSepFeasible Ntr Ntc K Pr Pc P₁ Rx₁)
    (hfeas₂ : IsSepFeasible Ntr Ntc K Pr Pc P₂ Rx₂)
    (hmax₁ : IsMaxOn (fun x ↦ sepObjective ρ₁ μ h f a₁ a₂ x.1 x.2)
      {x | IsSepFeasible Ntr Ntc K Pr Pc x.1 x.2} (P₁, Rx₁))
    (hmax₂ : IsMaxOn (fun x ↦ sepObjective ρ₂ μ h f a₁ a₂ x.1 x.2)
      {x | IsSepFeasible Ntr Ntc K Pr Pc x.1 x.2} (P₂, Rx₂)) :
    sepWSR μ h f P₁ Rx₁ ≤ sepWSR μ h f P₂ Rx₂ ∧
      sepProbingPower a₁ a₂ Rx₂ P₂ ≤ sepProbingPower a₁ a₂ Rx₁ P₁ := by
  have h1 := @hmax₁ (P₂, Rx₂) hfeas₂
  have h2 := @hmax₂ (P₁, Rx₁) hfeas₁
  change sepObjective ρ₁ μ h f a₁ a₂ P₂ Rx₂ ≤ sepObjective ρ₁ μ h f a₁ a₂ P₁ Rx₁ at h1
  change sepObjective ρ₂ μ h f a₁ a₂ P₁ Rx₁ ≤ sepObjective ρ₂ μ h f a₁ a₂ P₂ Rx₂ at h2
  rw [sepObjective_def, sepObjective_def] at h1 h2
  have hwsr : sepWSR μ h f P₁ Rx₁ ≤ sepWSR μ h f P₂ Rx₂ := by
    have hmul : 0 ≤ (ρ₂ - ρ₁) * (sepWSR μ h f P₂ Rx₂ - sepWSR μ h f P₁ Rx₁) := by linarith
    have hdiff : 0 ≤ sepWSR μ h f P₂ Rx₂ - sepWSR μ h f P₁ Rx₁ :=
      nonneg_of_mul_nonneg_right hmul (sub_pos.mpr hρ₁₂)
    linarith
  have hpow : sepProbingPower a₁ a₂ Rx₂ P₂ ≤ sepProbingPower a₁ a₂ Rx₁ P₁ := by
    have hprod : 0 ≤ ρ₁ * (sepWSR μ h f P₂ Rx₂ - sepWSR μ h f P₁ Rx₁) :=
      mul_nonneg hρ₁ (sub_nonneg.mpr hwsr)
    linarith
  exact ⟨hwsr, hpow⟩

/-- Tradeoff monotonicity for the shared optimization problem (10): as the WSR regularization
weight increases (`0 ≤ ρ₁ < ρ₂`), any global maximizers `P₁` and `P₂` satisfy
`sharedWSR(P₁) ≤ sharedWSR(P₂)` and `sharedProbingPower(P₂) ≤ sharedProbingPower(P₁)`. -/
theorem shared_tradeoff_monotone {Nt K : ℕ} {Pt ρ₁ ρ₂ : ℝ} {μ : Fin K → ℝ}
    {hcheck : Fin K → Fin Nt → ℂ} {a : Fin Nt → ℂ}
    {P₁ P₂ : Matrix (Fin Nt) (Fin K) ℂ}
    (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂)
    (hfeas₁ : IsSharedFeasible Nt K Pt P₁)
    (hfeas₂ : IsSharedFeasible Nt K Pt P₂)
    (hmax₁ : IsMaxOn (sharedObjective ρ₁ μ hcheck a)
      {P | IsSharedFeasible Nt K Pt P} P₁)
    (hmax₂ : IsMaxOn (sharedObjective ρ₂ μ hcheck a)
      {P | IsSharedFeasible Nt K Pt P} P₂) :
    sharedWSR μ hcheck P₁ ≤ sharedWSR μ hcheck P₂ ∧
      sharedProbingPower a P₂ ≤ sharedProbingPower a P₁ := by
  have h1 := hmax₁ hfeas₂
  have h2 := hmax₂ hfeas₁
  change sharedObjective ρ₁ μ hcheck a P₂ ≤ sharedObjective ρ₁ μ hcheck a P₁ at h1
  change sharedObjective ρ₂ μ hcheck a P₁ ≤ sharedObjective ρ₂ μ hcheck a P₂ at h2
  rw [sharedObjective_def, sharedObjective_def] at h1 h2
  have hwsr : sharedWSR μ hcheck P₁ ≤ sharedWSR μ hcheck P₂ := by
    have hmul : 0 ≤ (ρ₂ - ρ₁) * (sharedWSR μ hcheck P₂ - sharedWSR μ hcheck P₁) := by linarith
    have hdiff : 0 ≤ sharedWSR μ hcheck P₂ - sharedWSR μ hcheck P₁ :=
      nonneg_of_mul_nonneg_right hmul (sub_pos.mpr hρ₁₂)
    linarith
  have hpow : sharedProbingPower a P₂ ≤ sharedProbingPower a P₁ := by
    have hprod : 0 ≤ ρ₁ * (sharedWSR μ hcheck P₂ - sharedWSR μ hcheck P₁) :=
      mul_nonneg hρ₁ (sub_nonneg.mpr hwsr)
    linarith
  exact ⟨hwsr, hpow⟩

end ParetoTradeoff

/-! ### Separated vs FD and TD vs shared dominance (Section V.B) -/

section Dominance

private lemma sepRate_le_sharedRate_embed {Ntr Ntc K : ℕ}
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    (P : Matrix (Fin Ntc) (Fin K) ℂ) {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ}
    (hpsd : Rx.PosSemidef) (k : Fin K) :
    sepRate h f P Rx k ≤
      sharedRate (matchedChannel f h) (embedCommPrecoder (Ntr := Ntr) P) k := by
  let Pfd := embedCommPrecoder (Ntr := Ntr) P
  rw [sepRate_def, sharedRate_def]
  refine Real.logb_le_logb_of_le one_lt_two (by linarith [sepSINR_nonneg h f P hpsd k]) ?_
  have hdot_eq : ∀ j : Fin K,
      star (matchedChannel f h k) ⬝ᵥ (fun i ↦ Pfd i j) = star (h k) ⬝ᵥ (fun i ↦ P i j) :=
    fun j ↦ star_matchedChannel_dotProduct_embedCommPrecoder f h P k j
  have hden_le :
      sharedInterfNoise (matchedChannel f h) Pfd k ≤ sepInterfNoise h f P Rx k := by
    rw [sharedInterfNoise_def, sepInterfNoise_def]
    simp_rw [hdot_eq]
    linarith [hpsd.hermQuadForm_nonneg (f k)]
  have hsinr_le : sepSINR h f P Rx k ≤ sharedSINR (matchedChannel f h) Pfd k := by
    rw [sepSINR_def, sharedSINR_def, hdot_eq k]
    exact div_le_div_of_nonneg_left (sq_nonneg _)
      (sharedInterfNoise_pos (matchedChannel f h) Pfd k) hden_le
  linarith

/-- Embedding any separated communication precoder `P` with `tr(P Pᴴ) ≤ Pc ≤ Pt / 2` into the
trailing `Ntc` rows of `Pfd = embedCommPrecoder P` yields an FD-feasible precoder whose
interference-free FD WSR on `matchedChannel f h` dominates the separated WSR for all nonnegative
rate weights `μ`. -/
theorem exists_fd_dominating_sepWSR {Ntr Ntc K : ℕ} {Pr Pc Pt : ℝ} {μ : Fin K → ℝ}
    (hμ : ∀ k, 0 ≤ μ k) (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    {P : Matrix (Fin Ntc) (Fin K) ℂ} {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ}
    (hfeas : IsSepFeasible Ntr Ntc K Pr Pc P Rx) (hPc : Pc ≤ Pt / 2) :
    ∃ Pfd : Matrix (Fin (Ntr + Ntc)) (Fin K) ℂ,
      IsFDCommFeasible (Ntr + Ntc) K Pt Pfd ∧
        sepWSR μ h f P Rx ≤ fdWSR μ (matchedChannel f h) Pfd := by
  obtain ⟨_, htr, hpsd⟩ := isSepFeasible_iff.mp hfeas
  let Pfd := embedCommPrecoder (Ntr := Ntr) P
  refine ⟨Pfd, ?_, ?_⟩
  · rw [isFDCommFeasible_iff, re_trace_embedCommPrecoder]
    exact htr.trans hPc
  · rw [fdWSR_def, sepWSR_def, sharedWSR_def]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (sepRate_le_sharedRate_embed h f P hpsd k) (hμ k)

/-- Strict FD-over-separated WSR dominance when radar interference is strictly positive on an
active user: if user `k₀` has positive weight `0 < μ k₀`, nonzero intended signal
`star (h k₀) ⬝ᵥ (fun i ↦ P i k₀) ≠ 0`, and strictly positive radar interference
`0 < Matrix.hermQuadForm Rx (f k₀)`, then `embedCommPrecoder P` is FD-feasible and achieves
strictly higher WSR than `(P, Rx)`. -/
theorem exists_fd_strictly_dominating_sepWSR {Ntr Ntc K : ℕ} {Pr Pc Pt : ℝ} {μ : Fin K → ℝ}
    (hμ : ∀ k, 0 ≤ μ k) (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    {P : Matrix (Fin Ntc) (Fin K) ℂ} {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ}
    (hfeas : IsSepFeasible Ntr Ntc K Pr Pc P Rx) (hPc : Pc ≤ Pt / 2)
    (k₀ : Fin K) (hμ₀ : 0 < μ k₀) (hsig₀ : star (h k₀) ⬝ᵥ (fun i ↦ P i k₀) ≠ 0)
    (hint₀ : 0 < Matrix.hermQuadForm Rx (f k₀)) :
    ∃ Pfd : Matrix (Fin (Ntr + Ntc)) (Fin K) ℂ,
      IsFDCommFeasible (Ntr + Ntc) K Pt Pfd ∧
        sepWSR μ h f P Rx < fdWSR μ (matchedChannel f h) Pfd := by
  obtain ⟨_, htr, hpsd⟩ := isSepFeasible_iff.mp hfeas
  let Pfd := embedCommPrecoder (Ntr := Ntr) P
  have hdot_eq : ∀ j : Fin K,
      star (matchedChannel f h k₀) ⬝ᵥ (fun i ↦ Pfd i j) = star (h k₀) ⬝ᵥ (fun i ↦ P i j) :=
    fun j ↦ star_matchedChannel_dotProduct_embedCommPrecoder f h P k₀ j
  have hden_lt :
      sharedInterfNoise (matchedChannel f h) Pfd k₀ < sepInterfNoise h f P Rx k₀ := by
    rw [sharedInterfNoise_def, sepInterfNoise_def]
    simp_rw [hdot_eq]
    linarith
  have hsinr_lt : sepSINR h f P Rx k₀ < sharedSINR (matchedChannel f h) Pfd k₀ := by
    rw [sepSINR_def, sharedSINR_def, hdot_eq k₀]
    exact div_lt_div_of_pos_left (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hsig₀))
      (sharedInterfNoise_pos (matchedChannel f h) Pfd k₀) hden_lt
  have hrate_lt : sepRate h f P Rx k₀ < sharedRate (matchedChannel f h) Pfd k₀ := by
    rw [sepRate_def, sharedRate_def]
    exact Real.logb_lt_logb one_lt_two
      (by linarith [sepSINR_nonneg h f P hpsd k₀]) (by linarith)
  refine ⟨Pfd, ?_, ?_⟩
  · rw [isFDCommFeasible_iff, re_trace_embedCommPrecoder]
    exact htr.trans hPc
  · rw [fdWSR_def, sepWSR_def, sharedWSR_def]
    exact Finset.sum_lt_sum
      (fun k _ ↦ mul_le_mul_of_nonneg_left (sepRate_le_sharedRate_embed h f P hpsd k) (hμ k))
      ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left hrate_lt hμ₀⟩

/-- Joint Pareto dominance of frequency division (FD) over separated deployment: under fair
resource split (`Ntr = Ntc`, `Pr = Pc = Pt / 2`), every separated-feasible `(P, Rx)` is
simultaneously dominated in both WSR and ULA target probing power by an FD-feasible pair
`(Pfd, Rfd)`. -/
theorem exists_fd_pareto_dominating_sep {Ntr Ntc K : ℕ} {Pr Pc Pt : ℝ} {μ : Fin K → ℝ}
    (hNtr : 0 < Ntr) (hPt : 0 ≤ Pt) (hsplit : Ntr = Ntc) (hPr_eq : Pr = Pt / 2)
    (hPc_eq : Pc = Pt / 2) (hμ : ∀ k, 0 ≤ μ k)
    (h : Fin K → Fin Ntc → ℂ) (f : Fin K → Fin Ntr → ℂ)
    {P : Matrix (Fin Ntc) (Fin K) ℂ} {Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ}
    (hfeas : IsSepFeasible Ntr Ntc K Pr Pc P Rx) (δ θm : ℝ) :
    ∃ (Pfd : Matrix (Fin (Ntr + Ntc)) (Fin K) ℂ)
      (Rfd : Matrix (Fin (Ntr + Ntc)) (Fin (Ntr + Ntc)) ℂ),
      IsFDCommFeasible (Ntr + Ntc) K Pt Pfd ∧
      IsFDRadarFeasible (Ntr + Ntc) Pt Rfd ∧
      sepWSR μ h f P Rx ≤ fdWSR μ (matchedChannel f h) Pfd ∧
      sepProbingPower (ulaSteeringRadar Ntr δ θm) (ulaSteeringComm Ntr Ntc δ θm) Rx P ≤
        fdProbingPower (ulaSteeringVec (Ntr + Ntc) δ θm) Rfd := by
  obtain ⟨Pfd, hPfd, hwsr⟩ := exists_fd_dominating_sepWSR hμ h f hfeas hPc_eq.le
  obtain ⟨Rfd, hRfd, hpow⟩ :=
    exists_fdProbingPower_eq_ula (Nt := Ntr + Ntc) (by omega) hPt δ θm
  refine ⟨Pfd, Rfd, hPfd, hRfd, hwsr, ?_⟩
  have hle := sepProbingPower_le_ula hNtr δ θm hfeas
  have halg : (Ntr : ℝ) * Pr + (Ntc : ℝ) * Pc = ((Ntr + Ntc : ℕ) : ℝ) * (Pt / 2) := by
    rw [hsplit, hPr_eq, hPc_eq]; push_cast; ring
  linarith

/-- Shared-over-FD dominance for per-antenna-balanced FD precoders: if `Pfd` satisfies the FD
power budget with equal row norms `∑ k, ‖Pfd i k‖ ^ 2 = (Pt / 2) / Nt`, then scaling by
`√2` yields a shared-feasible precoder `Pshared = (Real.sqrt 2 : ℂ) • Pfd` with at least as
large WSR (and strictly larger WSR whenever some active user `k₀` has nonzero intended signal) and
double the probing power. -/
theorem exists_shared_dominating_balanced_fdWSR {Nt K : ℕ} {Pt : ℝ} {μ : Fin K → ℝ}
    (hμ : ∀ k, 0 ≤ μ k) (hcheck : Fin K → Fin Nt → ℂ)
    (a : Fin Nt → ℂ) {Pfd : Matrix (Fin Nt) (Fin K) ℂ}
    (hbal : ∀ i : Fin Nt, ∑ k : Fin K, ‖Pfd i k‖ ^ 2 = (Pt / 2) / (Nt : ℝ)) :
    ∃ Pshared : Matrix (Fin Nt) (Fin K) ℂ,
      IsSharedFeasible Nt K Pt Pshared ∧
      fdWSR μ hcheck Pfd ≤ sharedWSR μ hcheck Pshared ∧
      sharedProbingPower a Pshared = 2 * sharedProbingPower a Pfd ∧
      (∀ k₀ : Fin K, 0 < μ k₀ → star (hcheck k₀) ⬝ᵥ (fun i ↦ Pfd i k₀) ≠ 0 →
        fdWSR μ hcheck Pfd < sharedWSR μ hcheck Pshared) := by
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  let Pshared : Matrix (Fin Nt) (Fin K) ℂ := c • Pfd
  have hc2 : ‖c‖ ^ 2 = 2 := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (by norm_num)
  have hscale : ∀ (u : Fin Nt → ℂ) (j : Fin K),
      ‖star u ⬝ᵥ (fun i ↦ Pshared i j)‖ ^ 2 = 2 * ‖star u ⬝ᵥ (fun i ↦ Pfd i j)‖ ^ 2 := by
    intro u j
    have hdot : star u ⬝ᵥ (fun i ↦ Pshared i j) = c * (star u ⬝ᵥ (fun i ↦ Pfd i j)) := by
      have hvec : (fun i ↦ Pshared i j) = c • (fun i ↦ Pfd i j) := by
        ext i; simp [Pshared, smul_eq_mul]
      rw [hvec, dotProduct_smul, smul_eq_mul]
    rw [hdot, norm_mul, mul_pow, hc2]
  have hsinr_diff : ∀ k : Fin K,
      sharedSINR hcheck Pshared k - sharedSINR hcheck Pfd k =
        ‖star (hcheck k) ⬝ᵥ (fun i ↦ Pfd i k)‖ ^ 2 /
          (sharedInterfNoise hcheck Pshared k * sharedInterfNoise hcheck Pfd k) := by
    intro k
    have hd : sharedInterfNoise hcheck Pshared k =
        2 * (sharedInterfNoise hcheck Pfd k - 1) + 1 := by
      simp only [sharedInterfNoise_def, hscale, ← Finset.mul_sum]; ring
    have hp1 := sharedInterfNoise_pos hcheck Pfd k
    have hp2 : 2 * (sharedInterfNoise hcheck Pfd k - 1) + 1 ≠ 0 := by
      have h1 := one_le_sharedInterfNoise hcheck Pfd k; linarith
    rw [sharedSINR_def, sharedSINR_def, hscale, hd]
    field_simp [hp1.ne', hp2]
    ring
  have hrate_le : ∀ k : Fin K, sharedRate hcheck Pfd k ≤ sharedRate hcheck Pshared k := by
    intro k
    have hge : 0 ≤ sharedSINR hcheck Pshared k - sharedSINR hcheck Pfd k := by
      rw [hsinr_diff k]
      exact div_nonneg (sq_nonneg _)
        (mul_nonneg (sharedInterfNoise_pos _ _ _).le (sharedInterfNoise_pos _ _ _).le)
    rw [sharedRate_def, sharedRate_def]
    exact Real.logb_le_logb_of_le one_lt_two (by linarith [sharedSINR_nonneg hcheck Pfd k])
      (by linarith)
  refine ⟨Pshared, ?_, ?_, ?_, ?_⟩
  · refine isSharedFeasible_iff_rowSum.mpr fun i ↦ ?_
    have hrow : ∑ k : Fin K, ‖Pshared i k‖ ^ 2 = 2 * ∑ k : Fin K, ‖Pfd i k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ‖c * Pfd i k‖ ^ 2 = 2 * ‖Pfd i k‖ ^ 2
      rw [norm_mul, mul_pow, hc2]
    rw [hrow, hbal i]; ring
  · rw [fdWSR_def, sharedWSR_def, sharedWSR_def]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hrate_le k) (hμ k)
  · rw [sharedProbingPower_eq_sum_col, sharedProbingPower_eq_sum_col, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hscale a k
  · intro k₀ hμ₀ hsig₀
    have hsinr_lt : sharedSINR hcheck Pfd k₀ < sharedSINR hcheck Pshared k₀ := by
      have hpos : 0 < sharedSINR hcheck Pshared k₀ - sharedSINR hcheck Pfd k₀ := by
        rw [hsinr_diff k₀]
        exact div_pos (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hsig₀))
          (mul_pos (sharedInterfNoise_pos _ _ _) (sharedInterfNoise_pos _ _ _))
      linarith
    have hrate_lt : sharedRate hcheck Pfd k₀ < sharedRate hcheck Pshared k₀ := by
      rw [sharedRate_def, sharedRate_def]
      exact Real.logb_lt_logb one_lt_two
        (by linarith [sharedSINR_nonneg hcheck Pfd k₀]) (by linarith)
    rw [fdWSR_def, sharedWSR_def, sharedWSR_def]
    exact Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hrate_le k) (hμ k))
      ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left hrate_lt hμ₀⟩

/-- Exact single-user ULA WSR scaling (`1 : 2 : 4` SNR ratio) under fair resource split
(`Ntr = Ntc > 0`, `Nt = Ntr + Ntc`, `Pr = Pc = Pt / 2 > 0`, `K = 1`, `μ = 1`) for an aligned
ULA channel `a = ulaSteeringVec Nt δ θ₀`: separated WSR is bounded above by
`log₂(1 + Nt * Pt / 4)`, FD WSR attains maximum `log₂(1 + Nt * Pt / 2)`, shared WSR attains
maximum `log₂(1 + Nt * Pt)`, and the three bounds are strictly ordered. -/
theorem ula_single_user_wsr_bounds {Nt Ntr Ntc : ℕ} {Pt Pr Pc : ℝ}
    (hNtr : 0 < Ntr) (hPt : 0 < Pt) (hsplit : Ntr = Ntc) (hNt_eq : Nt = Ntr + Ntc)
    (hPr_eq : Pr = Pt / 2) (hPc_eq : Pc = Pt / 2) (δ θ₀ : ℝ) :
    let μ : Fin 1 → ℝ := fun _ ↦ 1
    let f : Fin 1 → Fin Ntr → ℂ := fun _ ↦ ulaSteeringRadar Ntr δ θ₀
    let h : Fin 1 → Fin Ntc → ℂ := fun _ ↦ ulaSteeringComm Ntr Ntc δ θ₀
    let a : Fin Nt → ℂ := ulaSteeringVec Nt δ θ₀
    let hcheck : Fin 1 → Fin Nt → ℂ := fun _ ↦ a
    (∀ (P : Matrix (Fin Ntc) (Fin 1) ℂ) (Rx : Matrix (Fin Ntr) (Fin Ntr) ℂ),
      IsSepFeasible Ntr Ntc 1 Pr Pc P Rx →
        sepWSR μ h f P Rx ≤ Real.logb 2 (1 + (Nt : ℝ) * Pt / 4)) ∧
    IsGreatest
      {r : ℝ | ∃ Pfd : Matrix (Fin Nt) (Fin 1) ℂ,
        IsFDCommFeasible Nt 1 Pt Pfd ∧ r = fdWSR μ hcheck Pfd}
      (Real.logb 2 (1 + (Nt : ℝ) * Pt / 2)) ∧
    IsGreatest
      {r : ℝ | ∃ Pshared : Matrix (Fin Nt) (Fin 1) ℂ,
        IsSharedFeasible Nt 1 Pt Pshared ∧ r = sharedWSR μ hcheck Pshared}
      (Real.logb 2 (1 + (Nt : ℝ) * Pt)) ∧
    Real.logb 2 (1 + (Nt : ℝ) * Pt / 4) < Real.logb 2 (1 + (Nt : ℝ) * Pt / 2) ∧
    Real.logb 2 (1 + (Nt : ℝ) * Pt / 2) < Real.logb 2 (1 + (Nt : ℝ) * Pt) := by
  intro μ f h a hcheck
  subst hPr_eq
  have hNt : 0 < Nt := by omega
  have hNtPt_pos : 0 < (Nt : ℝ) * Pt := mul_pos (Nat.cast_pos.mpr hNt) hPt
  have hshared_eq : ∀ P : Matrix (Fin Nt) (Fin 1) ℂ,
      sharedWSR μ hcheck P = Real.logb 2 (1 + sharedProbingPower a P) := by
    intro P
    have hpow : ‖star a ⬝ᵥ (fun i ↦ P i 0)‖ ^ 2 = sharedProbingPower a P := by
      rw [sharedProbingPower_eq_sum_col]; simp
    simp [sharedWSR_def, sharedRate_def, sharedSINR_def, sharedInterfNoise_def, μ, hcheck, hpow]
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro P Rx hfeas
    obtain ⟨_, htr, hpsd⟩ := isSepFeasible_iff.mp hfeas
    have hden : 1 ≤ sepInterfNoise h f P Rx 0 := by
      simp [sepInterfNoise_def, hpsd.hermQuadForm_nonneg (f 0)]
    have hsig_le : ‖star (h 0) ⬝ᵥ (fun i ↦ P i 0)‖ ^ 2 ≤ (Ntc : ℝ) * Pc := by
      have hpow : ‖star (h 0) ⬝ᵥ (fun i ↦ P i 0)‖ ^ 2 = Matrix.hermQuadForm (P * Pᴴ) (h 0) := by
        rw [← sharedProbingPower_def, sharedProbingPower_eq_sum_col]; simp
      rw [hpow]
      refine (hermQuadForm_posSemidef_le (posSemidef_self_mul_conjTranspose P) (h 0)).trans ?_
      rw [sum_normSq_ulaSteeringComm]
      exact mul_le_mul_of_nonneg_left htr (Nat.cast_nonneg Ntc)
    have halg : (Ntc : ℝ) * Pc = (Nt : ℝ) * Pt / 4 := by
      rw [hNt_eq, ← hsplit, hPc_eq]; push_cast; ring
    have hsinr : sepSINR h f P Rx 0 ≤ (Nt : ℝ) * Pt / 4 := by
      rw [sepSINR_def]
      exact (div_le_self (sq_nonneg _) hden).trans (halg ▸ hsig_le)
    simp only [sepWSR_def, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, μ, one_mul, sepRate_def]
    exact Real.logb_le_logb_of_le one_lt_two
      (by linarith [sepSINR_nonneg h f P hpsd 0]) (by linarith)
  · refine ⟨ulaRankOnePrecoder zero_lt_one (Pt / 2) a, ?_, ?_⟩
    · rw [isFDCommFeasible_iff]
      exact (re_trace_ulaRankOnePrecoder hNt zero_lt_one (by linarith)
        (norm_ulaSteeringVec_apply Nt δ θ₀)).le
    · rw [fdWSR_def, hshared_eq, sharedProbingPower_def,
        hermQuadForm_ulaRankOnePrecoder hNt zero_lt_one (by linarith)
          (norm_ulaSteeringVec_apply Nt δ θ₀)]
      ring_nf
  · rintro _ ⟨Pfd, hfeas, rfl⟩
    rw [fdWSR_def, hshared_eq]
    have hpow : sharedProbingPower a Pfd ≤ (Nt : ℝ) * Pt / 2 := by
      rw [sharedProbingPower_def]
      refine (hermQuadForm_posSemidef_le (posSemidef_self_mul_conjTranspose Pfd) a).trans ?_
      rw [sum_normSq_ulaSteeringVec]
      have htr := isFDCommFeasible_iff.mp hfeas
      nlinarith [Nat.cast_nonneg (α := ℝ) Nt]
    exact Real.logb_le_logb_of_le one_lt_two
      (by linarith [sharedProbingPower_nonneg a Pfd]) (by linarith)
  · obtain ⟨Pshared, hfeas, hpow⟩ := exists_sharedProbingPower_eq_ula hNt zero_lt_one hPt.le δ θ₀
    exact ⟨Pshared, hfeas, by rw [hshared_eq, hpow]⟩
  · rintro _ ⟨Pshared, hfeas, rfl⟩
    rw [hshared_eq]
    exact Real.logb_le_logb_of_le one_lt_two (by linarith [sharedProbingPower_nonneg a Pshared])
      (by linarith [sharedProbingPower_le_ula hNt δ θ₀ hfeas])
  · exact Real.logb_lt_logb one_lt_two (by linarith) (by linarith)
  · exact Real.logb_lt_logb one_lt_two (by linarith) (by linarith)

private lemma sharedWSR_lt_tdWSR_of_ratio_lt {Nt K : ℕ} {α : ℝ} {μ : Fin K → ℝ}
    {hcheck : Fin K → Fin Nt → ℂ} {Pshared Ptd : Matrix (Fin Nt) (Fin K) ℂ}
    (hμ : ∀ k, 0 ≤ μ k) (hwsr : sharedWSR μ hcheck Pshared < sharedWSR μ hcheck Ptd)
    (hα : sharedWSR μ hcheck Pshared / sharedWSR μ hcheck Ptd < α) :
    sharedWSR μ hcheck Pshared < tdWSR α μ hcheck Ptd := by
  have hwsr_nn : 0 ≤ sharedWSR μ hcheck Pshared := sharedWSR_nonneg hμ hcheck Pshared
  have htd_pos : 0 < sharedWSR μ hcheck Ptd := lt_of_le_of_lt hwsr_nn hwsr
  rw [tdWSR_def]
  calc
    sharedWSR μ hcheck Pshared
        = (sharedWSR μ hcheck Pshared / sharedWSR μ hcheck Ptd) * sharedWSR μ hcheck Ptd := by
          field_simp [htd_pos.ne']
    _ < α * sharedWSR μ hcheck Ptd := mul_lt_mul_of_pos_right hα htd_pos

/-- Whenever a comparison precoder `Ptd` achieves a strictly higher WSR than a shared-feasible
precoder `Pshared` under nonnegative rate weights `μ`, every time-division fraction `α` above
`sharedWSR Pshared / sharedWSR Ptd` admits a TD radar covariance `Rtd` achieving strictly higher
TD WSR and at least as much active radar-slot probing power as `Pshared`. In particular, this
applies to any TD-feasible `Ptd` and `α < 1`. -/
theorem exists_tdSlot_dominating_shared {Nt K : ℕ} {Pt α : ℝ} {μ : Fin K → ℝ}
    {hcheck : Fin K → Fin Nt → ℂ} {Pshared Ptd : Matrix (Fin Nt) (Fin K) ℂ}
    (hNt : 0 < Nt) (hPt : 0 ≤ Pt) (hμ : ∀ k, 0 ≤ μ k)
    (hshared : IsSharedFeasible Nt K Pt Pshared)
    (hwsr : sharedWSR μ hcheck Pshared < sharedWSR μ hcheck Ptd)
    (hα : sharedWSR μ hcheck Pshared / sharedWSR μ hcheck Ptd < α) (δ θm : ℝ) :
    ∃ Rtd : Matrix (Fin Nt) (Fin Nt) ℂ,
      IsTDRadarFeasible Nt Pt Rtd ∧
        sharedWSR μ hcheck Pshared < tdWSR α μ hcheck Ptd ∧
        sharedProbingPower (ulaSteeringVec Nt δ θm) Pshared ≤
          tdSlotProbingPower (ulaSteeringVec Nt δ θm) Rtd := by
  obtain ⟨Rtd, hfeas, hslot⟩ := exists_tdSlotProbingPower_eq_ula hNt hPt δ θm
  refine ⟨Rtd, hfeas, sharedWSR_lt_tdWSR_of_ratio_lt hμ hwsr hα, ?_⟩
  rw [hslot]
  exact sharedProbingPower_le_ula hNt δ θm hshared

/-- Strict probing-power corollary of `exists_tdSlot_dominating_shared`: whenever `Pshared` has
strictly sub-maximal ULA probing power (`< Nt * Pt`), TD achieves both strictly higher WSR and
strictly higher active radar-slot probing power. -/
theorem exists_tdSlot_strictly_dominating_shared {Nt K : ℕ} {Pt α : ℝ} {μ : Fin K → ℝ}
    {hcheck : Fin K → Fin Nt → ℂ} {Pshared Ptd : Matrix (Fin Nt) (Fin K) ℂ}
    (hNt : 0 < Nt) (hPt : 0 ≤ Pt) (hμ : ∀ k, 0 ≤ μ k)
    (hwsr : sharedWSR μ hcheck Pshared < sharedWSR μ hcheck Ptd)
    (hα : sharedWSR μ hcheck Pshared / sharedWSR μ hcheck Ptd < α) (δ θm : ℝ)
    (hpow_lt : sharedProbingPower (ulaSteeringVec Nt δ θm) Pshared < (Nt : ℝ) * Pt) :
    ∃ Rtd : Matrix (Fin Nt) (Fin Nt) ℂ,
      IsTDRadarFeasible Nt Pt Rtd ∧
        sharedWSR μ hcheck Pshared < tdWSR α μ hcheck Ptd ∧
        sharedProbingPower (ulaSteeringVec Nt δ θm) Pshared <
          tdSlotProbingPower (ulaSteeringVec Nt δ θm) Rtd := by
  obtain ⟨Rtd, hfeas, hslot⟩ := exists_tdSlotProbingPower_eq_ula hNt hPt δ θm
  refine ⟨Rtd, hfeas, sharedWSR_lt_tdWSR_of_ratio_lt hμ hwsr hα, ?_⟩
  rwa [hslot]

/-- Concrete feasible witness for TD-over-shared dominance under active radar-slot probing power:
for any `2 ≤ Nt`, `0 < Pt`, and single-user channel aligned with the first antenna, every
shared-feasible precoder `Pshared` is strictly dominated in WSR (and matched or beaten in active
radar-slot probing power) by a TD-feasible pair `(Ptd, Rtd)` at an explicit `α ∈ (0, 1)`. -/
theorem exists_td_feasible_dominating_shared_witness {Nt : ℕ} (hNt2 : 2 ≤ Nt) {Pt : ℝ}
    (hPt : 0 < Pt) (δ θm : ℝ) {Pshared : Matrix (Fin Nt) (Fin 1) ℂ}
    (hshared : IsSharedFeasible Nt 1 Pt Pshared) :
    let μ : Fin 1 → ℝ := fun _ ↦ 1
    let i₀ : Fin Nt := ⟨0, by omega⟩
    let hcheck : Fin 1 → Fin Nt → ℂ := fun _ i ↦ if i = i₀ then 1 else 0
    ∃ (α : ℝ) (Ptd : Matrix (Fin Nt) (Fin 1) ℂ) (Rtd : Matrix (Fin Nt) (Fin Nt) ℂ),
      0 < α ∧ α < 1 ∧
      IsTDCommFeasible Nt 1 Pt Ptd ∧
      IsTDRadarFeasible Nt Pt Rtd ∧
      sharedWSR μ hcheck Pshared < tdWSR α μ hcheck Ptd ∧
      sharedProbingPower (ulaSteeringVec Nt δ θm) Pshared ≤
        tdSlotProbingPower (ulaSteeringVec Nt δ θm) Rtd := by
  intro μ i₀ hcheck
  have hNt : 0 < Nt := by omega
  let Ptd : Matrix (Fin Nt) (Fin 1) ℂ :=
    Matrix.of fun i _ ↦ if i = i₀ then ((Real.sqrt Pt : ℝ) : ℂ) else 0
  have hPtd_feas : IsTDCommFeasible Nt 1 Pt Ptd := by
    rw [isTDCommFeasible_iff, re_trace_mul_conjTranspose_eq_sum_normSq]
    have hsum : ∑ i : Fin Nt, ∑ _k : Fin 1, ‖Ptd i 0‖ ^ 2 = Pt := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      rw [Finset.sum_eq_single i₀]
      · simp [Ptd, Real.sq_sqrt hPt.le]
      · intro i _ hi
        simp [Ptd, hi]
      · intro hmem
        exact absurd (Finset.mem_univ i₀) hmem
    exact hsum.le
  have hsig_shared : ‖star (hcheck 0) ⬝ᵥ (fun i ↦ Pshared i 0)‖ ^ 2 = Pt / (Nt : ℝ) := by
    have hdot : star (hcheck 0) ⬝ᵥ (fun i ↦ Pshared i 0) = Pshared i₀ 0 := by
      rw [dotProduct, Finset.sum_eq_single i₀]
      · simp [hcheck]
      · intro i _ hi
        simp [hcheck, hi]
      · intro hmem
        exact absurd (Finset.mem_univ i₀) hmem
    have hrow := isSharedFeasible_iff_rowSum.mp hshared i₀
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton] at hrow
    rwa [hdot]
  have hsig_td : ‖star (hcheck 0) ⬝ᵥ (fun i ↦ Ptd i 0)‖ ^ 2 = Pt := by
    have hdot : star (hcheck 0) ⬝ᵥ (fun i ↦ Ptd i 0) = ((Real.sqrt Pt : ℝ) : ℂ) := by
      rw [dotProduct, Finset.sum_eq_single i₀]
      · simp [hcheck, Ptd]
      · intro i _ hi
        simp [hcheck, hi]
      · intro hmem
        exact absurd (Finset.mem_univ i₀) hmem
    rw [hdot, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hPt.le]
  have hwsr_shared : sharedWSR μ hcheck Pshared = Real.logb 2 (1 + Pt / (Nt : ℝ)) := by
    rw [sharedWSR_def, Finset.sum_eq_single (0 : Fin 1)]
    · simp [μ, sharedRate_def, sharedSINR_def, sharedInterfNoise_def, hsig_shared]
    · intro k _ hk
      exact absurd (Fin.eq_zero k) hk
    · exact fun hmem ↦ absurd (Finset.mem_univ (0 : Fin 1)) hmem
  have hwsr_td : sharedWSR μ hcheck Ptd = Real.logb 2 (1 + Pt) := by
    rw [sharedWSR_def, Finset.sum_eq_single (0 : Fin 1)]
    · simp [μ, sharedRate_def, sharedSINR_def, sharedInterfNoise_def, hsig_td]
    · intro k _ hk
      exact absurd (Fin.eq_zero k) hk
    · exact fun hmem ↦ absurd (Finset.mem_univ (0 : Fin 1)) hmem
  have hNt_gt_one : (1 : ℝ) < (Nt : ℝ) := by
    exact_mod_cast (by omega : 1 < Nt)
  have hdiv_lt : Pt / (Nt : ℝ) < Pt := div_lt_self hPt hNt_gt_one
  have hwsr_lt : sharedWSR μ hcheck Pshared < sharedWSR μ hcheck Ptd := by
    rw [hwsr_shared, hwsr_td]
    refine Real.logb_lt_logb one_lt_two ?_ (by linarith)
    have : 0 ≤ Pt / (Nt : ℝ) := div_nonneg hPt.le (Nat.cast_nonneg Nt)
    linarith
  have hwsr_pos : 0 < sharedWSR μ hcheck Pshared := by
    rw [hwsr_shared]
    exact Real.logb_pos one_lt_two (by linarith [div_pos hPt (Nat.cast_pos.mpr hNt)])
  have htd_pos : 0 < sharedWSR μ hcheck Ptd := hwsr_pos.trans hwsr_lt
  have hratio_pos : 0 < sharedWSR μ hcheck Pshared / sharedWSR μ hcheck Ptd :=
    div_pos hwsr_pos htd_pos
  have hratio_lt : sharedWSR μ hcheck Pshared / sharedWSR μ hcheck Ptd < 1 :=
    (div_lt_one htd_pos).mpr hwsr_lt
  let α : ℝ := (sharedWSR μ hcheck Pshared / sharedWSR μ hcheck Ptd + 1) / 2
  have hα_gt : sharedWSR μ hcheck Pshared / sharedWSR μ hcheck Ptd < α := by dsimp [α]; linarith
  have hα_pos : 0 < α := hratio_pos.trans hα_gt
  have hα_lt : α < 1 := by dsimp [α]; linarith
  obtain ⟨Rtd, hRtd_feas, hwsr_dom, hpow_dom⟩ :=
    exists_tdSlot_dominating_shared hNt hPt.le (fun _ ↦ zero_le_one) hshared hwsr_lt hα_gt δ θm
  exact ⟨α, Ptd, Rtd, hα_pos, hα_lt, hPtd_feas, hRtd_feas, hwsr_dom, hpow_dom⟩

end Dominance

/-! ### Time-averaged vs active radar-slot TD erratum witnesses (Section V.B / Fig. 4) -/

section Errata

/-- For any time-division communication fraction `1 / 2 < α ≤ 1`, the supremum of the literal
time-averaged TD probing power `(1 - α) * aᴴ Rtd a` is `(1 - α) * Nt * Pt`, which is strictly
smaller than both the FD maximum `Nt * (Pt / 2)` and the shared / active-slot TD maximum
`Nt * Pt` whenever `0 < Nt`, `0 < K`, and `0 < Pt`. -/
theorem erratum_td_timeAvg_lt_fd {Nt K : ℕ} {Pt α : ℝ} (hNt : 0 < Nt) (hK : 0 < K)
    (hPt : 0 < Pt) (hα_gt : 1 / 2 < α) (hα_le : α ≤ 1) (δ θm : ℝ) :
    sSup {p : ℝ | ∃ Rtd : Matrix (Fin Nt) (Fin Nt) ℂ, IsTDRadarFeasible Nt Pt Rtd ∧
        p = tdProbingPower α (ulaSteeringVec Nt δ θm) Rtd} <
      sSup {p : ℝ | ∃ Rfd : Matrix (Fin Nt) (Fin Nt) ℂ, IsFDRadarFeasible Nt Pt Rfd ∧
        p = fdProbingPower (ulaSteeringVec Nt δ θm) Rfd} ∧
    sSup {p : ℝ | ∃ Rtd : Matrix (Fin Nt) (Fin Nt) ℂ, IsTDRadarFeasible Nt Pt Rtd ∧
        p = tdProbingPower α (ulaSteeringVec Nt δ θm) Rtd} <
      sSup {p : ℝ | ∃ Pshared : Matrix (Fin Nt) (Fin K) ℂ, IsSharedFeasible Nt K Pt Pshared ∧
        p = sharedProbingPower (ulaSteeringVec Nt δ θm) Pshared} := by
  have htd := (tdProbingPower_isGreatest_ula hNt hPt.le hα_le δ θm).csSup_eq
  have hfd := (fdProbingPower_isGreatest_ula hNt hPt.le δ θm).csSup_eq
  have hs := (sharedProbingPower_isGreatest_ula hNt hK hPt.le δ θm).csSup_eq
  have hNPt_pos : 0 < (Nt : ℝ) * Pt := mul_pos (Nat.cast_pos.mpr hNt) hPt
  have h1 : (1 - α) * (Nt : ℝ) * Pt < (Nt : ℝ) * (Pt / 2) := by
    nlinarith
  have h2 : (1 - α) * (Nt : ℝ) * Pt < (Nt : ℝ) * Pt := by
    nlinarith
  rw [htd, hfd, hs]
  exact ⟨h1, h2⟩

/-- Benchmark witness for the time-division probing-power convention on the `16`-antenna,
`4`-user, `100`-unit-power ULA setting at `α = 51 / 100`: every TD-feasible radar covariance
`Rtd` has literal time-averaged probing power at most `784`, strictly below both the FD optimal
value `800` and the shared / active radar-slot optimal value `1600`. -/
theorem erratum_td_timeAvg_benchmark_lt_fd {Rtd : Matrix (Fin 16) (Fin 16) ℂ}
    (hfeas : IsTDRadarFeasible 16 100 Rtd) :
    tdProbingPower (51 / 100) (ulaSteeringVec 16 (1 / 2) 0) Rtd ≤ 784 ∧
      tdProbingPower (51 / 100) (ulaSteeringVec 16 (1 / 2) 0) Rtd <
        sSup {p : ℝ | ∃ Rfd : Matrix (Fin 16) (Fin 16) ℂ,
          IsFDRadarFeasible 16 100 Rfd ∧
            p = fdProbingPower (ulaSteeringVec 16 (1 / 2) 0) Rfd} ∧
      sSup {p : ℝ | ∃ Rfd : Matrix (Fin 16) (Fin 16) ℂ,
          IsFDRadarFeasible 16 100 Rfd ∧
            p = fdProbingPower (ulaSteeringVec 16 (1 / 2) 0) Rfd} = 800 ∧
      tdProbingPower (51 / 100) (ulaSteeringVec 16 (1 / 2) 0) Rtd <
        sSup {p : ℝ | ∃ Pshared : Matrix (Fin 16) (Fin 4) ℂ,
          IsSharedFeasible 16 4 100 Pshared ∧
            p = sharedProbingPower (ulaSteeringVec 16 (1 / 2) 0) Pshared} ∧
      sSup {p : ℝ | ∃ Pshared : Matrix (Fin 16) (Fin 4) ℂ,
          IsSharedFeasible 16 4 100 Pshared ∧
            p = sharedProbingPower (ulaSteeringVec 16 (1 / 2) 0) Pshared} = 1600 ∧
      sSup {p : ℝ | ∃ Rtd' : Matrix (Fin 16) (Fin 16) ℂ,
          IsTDRadarFeasible 16 100 Rtd' ∧
            p = tdSlotProbingPower (ulaSteeringVec 16 (1 / 2) 0) Rtd'} = 1600 := by
  have hle : tdProbingPower (51 / 100) (ulaSteeringVec 16 (1 / 2) 0) Rtd ≤ 784 := by
    have h := tdProbingPower_le_ula (Nt := 16) (Pt := 100) (α := 51 / 100)
      (by norm_num) (by norm_num) (1 / 2) 0 hfeas
    linarith
  have hfd_eq :
      sSup {p : ℝ | ∃ Rfd : Matrix (Fin 16) (Fin 16) ℂ,
        IsFDRadarFeasible 16 100 Rfd ∧
          p = fdProbingPower (ulaSteeringVec 16 (1 / 2) 0) Rfd} = 800 := by
    rw [(fdProbingPower_isGreatest_ula (Nt := 16) (Pt := 100)
      (by norm_num) (by norm_num) (1 / 2) 0).csSup_eq]
    norm_num
  have hs_eq :
      sSup {p : ℝ | ∃ Pshared : Matrix (Fin 16) (Fin 4) ℂ,
        IsSharedFeasible 16 4 100 Pshared ∧
          p = sharedProbingPower (ulaSteeringVec 16 (1 / 2) 0) Pshared} = 1600 := by
    rw [(sharedProbingPower_isGreatest_ula (Nt := 16) (K := 4) (Pt := 100)
      (by norm_num) (by norm_num) (by norm_num) (1 / 2) 0).csSup_eq]
    norm_num
  have hslot_eq :
      sSup {p : ℝ | ∃ Rtd' : Matrix (Fin 16) (Fin 16) ℂ,
        IsTDRadarFeasible 16 100 Rtd' ∧
          p = tdSlotProbingPower (ulaSteeringVec 16 (1 / 2) 0) Rtd'} = 1600 := by
    rw [(tdSlotProbingPower_isGreatest_ula (Nt := 16) (Pt := 100)
      (by norm_num) (by norm_num) (1 / 2) 0).csSup_eq]
    norm_num
  exact ⟨hle, by linarith, hfd_eq, by linarith, hs_eq, hslot_eq⟩

end Errata

/-! ### Joint intended-domain non-vacuity witness (Section V benchmark) -/

section NonVacuity

/-- Joint intended-domain non-vacuity witness on the 16-antenna simulation benchmark (`Nt = 16`,
`Ntr = 8`, `Ntc = 8`, `K = 4`, `Pt = 100`, `Pr = Pc = 50`, `δ = 1 / 2`, `θm = 0`, `α = 51 / 100`):
all four transmission architectures (`separated`, `shared`, `FD`, and `TD`) are simultaneously
feasible with non-degenerate channels and positive probing powers achieving exact `1600 = 2 * 800`
(`3 dB` shared gain over separated/FD), active radar-slot TD probing power `1600` matching shared,
time-averaged TD probing power `784`, positive separated WSR, and strictly larger FD WSR. -/
theorem sectionV_benchmark_nonvacuity :
    let μ : Fin 4 → ℝ := fun _ ↦ 1
    let f : Fin 4 → Fin 8 → ℂ := fun _ _ ↦ 1
    let h : Fin 4 → Fin 8 → ℂ := fun _ ↦ ulaSteeringComm 8 8 (1 / 2) 0
    ∃ (Psep : Matrix (Fin 8) (Fin 4) ℂ) (Rxsep : Matrix (Fin 8) (Fin 8) ℂ)
      (Pshared : Matrix (Fin 16) (Fin 4) ℂ) (Pfd : Matrix (Fin 16) (Fin 4) ℂ)
      (Rfd : Matrix (Fin 16) (Fin 16) ℂ) (Ptd : Matrix (Fin 16) (Fin 4) ℂ)
      (Rtd : Matrix (Fin 16) (Fin 16) ℂ),
      IsSepFeasible 8 8 4 50 50 Psep Rxsep ∧
      IsSharedFeasible 16 4 100 Pshared ∧
      IsFDCommFeasible 16 4 100 Pfd ∧
      IsFDRadarFeasible 16 100 Rfd ∧
      IsTDCommFeasible 16 4 100 Ptd ∧
      IsTDRadarFeasible 16 100 Rtd ∧
      sharedProbingPower (ulaSteeringVec 16 (1 / 2) 0) Pshared = 1600 ∧
      sepProbingPower (ulaSteeringRadar 8 (1 / 2) 0)
        (ulaSteeringComm 8 8 (1 / 2) 0) Rxsep Psep = 800 ∧
      fdProbingPower (ulaSteeringVec 16 (1 / 2) 0) Rfd = 800 ∧
      tdSlotProbingPower (ulaSteeringVec 16 (1 / 2) 0) Rtd = 1600 ∧
      tdSlotProbingPower (ulaSteeringVec 16 (1 / 2) 0) Rtd =
        sharedProbingPower (ulaSteeringVec 16 (1 / 2) 0) Pshared ∧
      tdProbingPower (51 / 100) (ulaSteeringVec 16 (1 / 2) 0) Rtd = 784 ∧
      sharedProbingPower (ulaSteeringVec 16 (1 / 2) 0) Pshared =
        2 * sepProbingPower (ulaSteeringRadar 8 (1 / 2) 0)
          (ulaSteeringComm 8 8 (1 / 2) 0) Rxsep Psep ∧
      sharedProbingPower (ulaSteeringVec 16 (1 / 2) 0) Pshared =
        2 * fdProbingPower (ulaSteeringVec 16 (1 / 2) 0) Rfd ∧
      0 < sepWSR μ h f Psep Rxsep ∧
      sepWSR μ h f Psep Rxsep < fdWSR μ (matchedChannel f h) Pfd := by
  intro μ f h
  let a₁ := ulaSteeringRadar 8 (1 / 2) 0
  let a₂ := ulaSteeringComm 8 8 (1 / 2) 0
  let Psep := ulaRankOnePrecoder (N := 8) (K := 4) (by norm_num) 50 a₂
  let Rxsep := ulaRankOneCov (N := 8) 50 a₁
  let Pfd := embedCommPrecoder (Ntr := 8) Psep
  have hsep_feas : IsSepFeasible 8 8 4 50 50 Psep Rxsep := by
    refine isSepFeasible_iff.mpr
      ⟨fun i ↦ ulaRankOneCov_diag (norm_ulaSteeringRadar_apply 8 (1 / 2) 0) i,
        ?_, posSemidef_ulaRankOneCov (by norm_num) _⟩
    exact (re_trace_ulaRankOnePrecoder (by norm_num) (by norm_num) (by norm_num)
      (norm_ulaSteeringComm_apply 8 8 (1 / 2) 0)).le
  have hsep_pow : sepProbingPower a₁ a₂ Rxsep Psep = 800 := by
    rw [sepProbingPower_def, sepRadarProbingPower_def, sepCommProbingPower_def,
      hermQuadForm_ulaRankOneCov (by norm_num) 50 (norm_ulaSteeringRadar_apply 8 (1 / 2) 0),
      hermQuadForm_ulaRankOnePrecoder (by norm_num) (by norm_num) (by norm_num)
        (norm_ulaSteeringComm_apply 8 8 (1 / 2) 0)]
    norm_num
  have hfd_comm_feas : IsFDCommFeasible 16 4 100 Pfd := by
    rw [isFDCommFeasible_iff, re_trace_embedCommPrecoder]
    exact (isSepFeasible_iff.mp hsep_feas).2.1.trans (by norm_num)
  obtain ⟨Pshared, hshared_feas, hshared_pow⟩ :=
    exists_sharedProbingPower_eq_ula (Nt := 16) (K := 4) (Pt := 100)
      (by norm_num) (by norm_num) (by norm_num) (1 / 2) 0
  obtain ⟨Rfd, hfd_rad_feas, hfd_pow⟩ :=
    exists_fdProbingPower_eq_ula (Nt := 16) (Pt := 100) (by norm_num) (by norm_num) (1 / 2) 0
  obtain ⟨Rtd, htd_rad_feas, htd_slot_pow⟩ :=
    exists_tdSlotProbingPower_eq_ula (Nt := 16) (Pt := 100) (by norm_num) (by norm_num) (1 / 2) 0
  have htd_comm_feas : IsTDCommFeasible 16 4 100 Pshared := by
    rw [isTDCommFeasible_iff]
    exact (re_trace_eq_of_isSharedFeasible (by norm_num) hshared_feas).le
  have ha₁_one : a₁ = fun _ ↦ 1 := by
    ext i
    simp [a₁, ulaSteeringRadar_apply, ulaSteeringVec_apply]
  have hquad_pos : Matrix.hermQuadForm Rxsep (f 0) = 400 := by
    have hf0 : f 0 = a₁ := ha₁_one.symm
    rw [hf0, hermQuadForm_ulaRankOneCov (by norm_num) 50 (norm_ulaSteeringRadar_apply 8 (1 / 2) 0)]
    norm_num
  have hsig0_sq : ‖star (h 0) ⬝ᵥ (fun i ↦ Psep i 0)‖ ^ 2 = 400 := by
    have hcomm : sepCommProbingPower a₂ Psep = 400 := by
      rw [sepCommProbingPower_def,
        hermQuadForm_ulaRankOnePrecoder (by norm_num) (by norm_num) (by norm_num)
          (norm_ulaSteeringComm_apply 8 8 (1 / 2) 0)]
      norm_num
    rw [sepCommProbingPower_eq_sum_col, Finset.sum_eq_single (0 : Fin 4)] at hcomm
    · exact hcomm
    · intro k _ hk
      have hcol0 : (fun i ↦ Psep i k) = 0 := by
        ext i
        change ulaRankOnePrecoder (by norm_num) 50 a₂ i k = 0
        simp [ulaRankOnePrecoder_apply, hk]
      simp [hcol0]
    · exact fun hmem ↦ absurd (Finset.mem_univ (0 : Fin 4)) hmem
  have hsig0_ne : star (h 0) ⬝ᵥ (fun i ↦ Psep i 0) ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hsig0_sq
    norm_num at hsig0_sq
  have hpsd := (isSepFeasible_iff.mp hsep_feas).2.2
  have hrate0_pos : 0 < sepRate h f Psep Rxsep 0 := by
    rw [sepRate_def]
    refine Real.logb_pos one_lt_two ?_
    rw [lt_add_iff_pos_right, sepSINR_def]
    exact div_pos (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hsig0_ne))
      (sepInterfNoise_pos h f Psep hpsd 0)
  have hrate0_lt : sepRate h f Psep Rxsep 0 < sharedRate (matchedChannel f h) Pfd 0 := by
    rw [sepRate_def, sharedRate_def]
    refine Real.logb_lt_logb one_lt_two
      (by linarith [sepSINR_nonneg h f Psep hpsd 0]) ?_
    have hdot_eq : ∀ j : Fin 4,
        star (matchedChannel f h 0) ⬝ᵥ (fun i ↦ Pfd i j) = star (h 0) ⬝ᵥ (fun i ↦ Psep i j) :=
      fun j ↦ star_matchedChannel_dotProduct_embedCommPrecoder f h Psep 0 j
    have hden0_lt :
        sharedInterfNoise (matchedChannel f h) Pfd 0 < sepInterfNoise h f Psep Rxsep 0 := by
      rw [sharedInterfNoise_def, sepInterfNoise_def]
      simp_rw [hdot_eq]
      linarith [hquad_pos]
    have hsinr0_lt : sepSINR h f Psep Rxsep 0 < sharedSINR (matchedChannel f h) Pfd 0 := by
      rw [sepSINR_def, sharedSINR_def, hdot_eq 0]
      exact div_lt_div_of_pos_left (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hsig0_ne))
        (sharedInterfNoise_pos (matchedChannel f h) Pfd 0) hden0_lt
    linarith
  have hsep_wsr_pos : 0 < sepWSR μ h f Psep Rxsep := by
    rw [sepWSR_def]
    exact Finset.sum_pos' (fun k _ ↦ by simp [μ, sepRate_nonneg h f Psep hpsd k])
      ⟨0, Finset.mem_univ 0, by simp [μ, hrate0_pos]⟩
  have hwsr_lt : sepWSR μ h f Psep Rxsep < fdWSR μ (matchedChannel f h) Pfd := by
    rw [fdWSR_def, sepWSR_def, sharedWSR_def]
    exact Finset.sum_lt_sum
      (fun k _ ↦ by simp only [μ, one_mul]; exact sepRate_le_sharedRate_embed h f Psep hpsd k)
      ⟨0, Finset.mem_univ 0, by simp [μ, hrate0_lt]⟩
  have htd_slot_val : tdSlotProbingPower (ulaSteeringVec 16 (1 / 2) 0) Rtd = 1600 := by
    linarith [htd_slot_pow]
  have htd_avg_val : tdProbingPower (51 / 100) (ulaSteeringVec 16 (1 / 2) 0) Rtd = 784 := by
    rw [tdProbingPower_eq_one_sub_mul_slot, htd_slot_val]
    norm_num
  have hshared_val : sharedProbingPower (ulaSteeringVec 16 (1 / 2) 0) Pshared = 1600 := by
    linarith [hshared_pow]
  refine ⟨Psep, Rxsep, Pshared, Pfd, Rfd, Pshared, Rtd, hsep_feas, hshared_feas, hfd_comm_feas,
    hfd_rad_feas, htd_comm_feas, htd_rad_feas, hshared_val, hsep_pow, by linarith [hfd_pow],
    htd_slot_val, by linarith [htd_slot_val, hshared_val], htd_avg_val,
    by linarith [hshared_val, hsep_pow], by linarith [hshared_val, hfd_pow],
    hsep_wsr_pos, hwsr_lt⟩

/-- Joint intended-domain witness verifying global attainment (with saturated separated
communication trace) and monotone Algorithm 1 (`wmmseSdpIter`) and Algorithm 2
(`wmmseMmOuterIter`) trajectories on the 16-antenna / 4-user benchmark. -/
theorem sectionV_optimization_nonvacuity :
    let μ : Fin 4 → ℝ := fun _ ↦ 1
    let f : Fin 4 → Fin 8 → ℂ := fun _ _ ↦ 1
    let h : Fin 4 → Fin 8 → ℂ := fun _ ↦ ulaSteeringComm 8 8 (1 / 2) 0
    let a₁ := ulaSteeringRadar 8 (1 / 2) 0
    let a₂ := ulaSteeringComm 8 8 (1 / 2) 0
    let a := ulaSteeringVec 16 (1 / 2) 0
    let hcheck := matchedChannel f h
    ∃ (Psep : Matrix (Fin 8) (Fin 4) ℂ) (Rxsep : Matrix (Fin 8) (Fin 8) ℂ)
      (Pshared : Matrix (Fin 16) (Fin 4) ℂ),
      IsSepFeasible 8 8 4 50 50 Psep Rxsep ∧
      IsMaxOn (fun x ↦ sepObjective 1 μ h f a₁ a₂ x.1 x.2)
        {x | IsSepFeasible 8 8 4 50 50 x.1 x.2} (Psep, Rxsep) ∧
      ((Psep * Psepᴴ).trace).re = 50 ∧
      IsSharedFeasible 16 4 100 Pshared ∧
      IsMaxOn (sharedObjective 1 μ hcheck a)
        {P | IsSharedFeasible 16 4 100 P} Pshared ∧
      Monotone (fun t ↦ sepPenalizedObjective 1 μ h f a₁ a₂
        (wmmseSdpIter 1 μ h f a₁ a₂ (Pr := 50) (Pc := 50) (by norm_num) (by norm_num)
          (Psep, Rxsep) t).1
        (wmmseSdpIter 1 μ h f a₁ a₂ (Pr := 50) (Pc := 50) (by norm_num) (by norm_num)
          (Psep, Rxsep) t).2) ∧
      Monotone (fun t ↦ sharedObjective 1 μ hcheck a
        (wmmseMmOuterIter (by norm_num) (by norm_num) 1 μ hcheck a 100 2 Pshared t)) := by
  intro μ f h a₁ a₂ a hcheck
  obtain ⟨⟨Psep, Rxsep⟩, hsep_feas, hsep_max⟩ :=
    exists_isMaxOn_sepObjective (Ntr := 8) (Ntc := 8) (K := 4)
      1 μ h f a₁ a₂ (Pr := 50) (Pc := 50) (by norm_num) (by norm_num)
  have htr : ((Psep * Psepᴴ).trace).re = 50 :=
    re_trace_eq_of_isMaxOn_sepObjective (by norm_num) (by norm_num) zero_le_one
      (fun _ ↦ zero_le_one) (ulaSteeringComm_ne_zero 8 (by norm_num) (1 / 2) 0)
      hsep_feas hsep_max
  obtain ⟨Pshared, hshared_feas, hshared_max⟩ :=
    exists_isMaxOn_sharedObjective (Nt := 16) (K := 4)
      1 μ hcheck a (Pt := 100) (by norm_num) (by norm_num)
  have hsdp_mono := monotone_sepPenalizedObjective_wmmseSdpIter h f a₁ a₂
    (Pr := 50) (Pc := 50) (by norm_num) (by norm_num) zero_le_one (fun _ ↦ zero_le_one) hsep_feas
  have hmm_mono := monotone_sharedObjective_wmmseMmOuterIter (Nt := 16) (K := 4)
    (by norm_num) (by norm_num) zero_le_one (fun _ ↦ zero_le_one) hcheck a 2 hshared_feas
  exact ⟨Psep, Rxsep, Pshared, hsep_feas, hsep_max, htr, hshared_feas, hshared_max,
    hsdp_mono, hmm_mono⟩

end NonVacuity

end Papers.arxiv_2101_11957
