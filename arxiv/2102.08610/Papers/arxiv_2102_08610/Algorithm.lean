module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niangjun Chen, Christian Kurniawan, Yorie
   Nakahira, Lijun Chen, Steven H. Low, "Smoothed Least-Laxity-First Algorithm for EV Charging",
   arXiv:2102.08610 (v1), https://arxiv.org/abs/2102.08610, DOI:
   https://doi.org/10.1109/TSG.2021.3138615. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2102_08610.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smoothed Least-Laxity-First Online Algorithm and Laxity Persistence

This module formalizes the smoothed least-laxity-first (`sLLF`) causal online charging algorithm,
its per-step rate, power, and remaining-demand feasibility invariants, and the persistence of
relative laxity order among arrived EVs under standard Lean axioms, following Section II-C of
Niangjun Chen, Christian Kurniawan, Yorie Nakahira, Lijun Chen, and Steven H. Low, *Smoothed
Least-Laxity-First Algorithm for EV Charging* (`arXiv:2102.08610v1`).

## Main declarations

* `Papers.«arxiv-2102.08610».sLLFStep`, `Papers.«arxiv-2102.08610».sLLF`,
  `Papers.«arxiv-2102.08610».Instance.sLLFRunThreshold`: the causal `sLLF` online algorithm and its
  per-step laxity threshold $L(t)$.
* `Papers.«arxiv-2102.08610».sLLF_rateConstrained`,
  `Papers.«arxiv-2102.08610».sLLF_powerConstrained`,
  `Papers.«arxiv-2102.08610».sLLF_stepFeasible`: per-step feasibility of `sLLF.run`.
* `Papers.«arxiv-2102.08610».lemma_flip_conditions`,
  `Papers.«arxiv-2102.08610».lemma_flip_conditions_extLaxity`: persistence of relative laxity order
  among arrived EVs under `sLLF`.

## Source correspondence

* `\label{alg:proposed}`: `sLLFStep`, `sLLF`, `Instance.sLLFRunThreshold`, `sLLF_stepFeasible`,
  `sum_activeEVs_sLLF_run`.
* `\label{lemma:flip_conditions}`, `\label{eq:mn_condition}`, `\label{eq:flip_cases}`:
  `lemma_flip_conditions`, `lemma_flip_conditions_extLaxity`.

## Formalization notes

* In `\label{lemma:flip_conditions}`, quantifying over arbitrary $i, j \in \mathscr{V}$ without
  requiring that EV $j$ has arrived by time $t$ ($a_j \le t$) allows an EV arriving at time
  $a_j = t + 1$ to satisfy $\ell_i(t) \le \ell_j(t)$ and $\ell_i(t+1) > \ell_j(t+1)$ under `sLLF`
  while violating both cases of `\label{eq:flip_cases}` (both for extended laxity in `WithTop ℝ`
  and for real laxity; see `Errata.lean` and `README.md#formalization-notes`). Adding $a_i \le t$
  and $a_j \le t$
  (`lemma_flip_conditions`, or $a_j \le t$ for extended laxity in
  `lemma_flip_conditions_extLaxity`) yields the sharp persistence property used on
  $[\max(a_i, a_j), t_-]$ in Appendix A.
-/

public section

namespace Papers.arxiv_2102_08610

section SLLF

variable {V : Type*} [Fintype V]

/-- Single-step decision rule of the smoothed least-laxity-first (`sLLF`) algorithm. -/
noncomputable def sLLFStep (I : Instance V) (r : V → ℕ → ℝ) (t : ℕ) : V → ℝ :=
  let remE := fun i ↦ I.remEnergy r i t
  I.thresholdRate remE t (I.sLLFThreshold remE t)

/-- The smoothed least-laxity-first (`sLLF`) causal online charging algorithm. -/
noncomputable def sLLF : OnlineAlgorithm V where
  step := sLLFStep
  causal I₁ I₂ r₁ r₂ t hP ha hEV := by
    let rem₁ : V → ℝ := fun i ↦ I₁.remEnergy r₁ i t
    let rem₂ : V → ℝ := fun i ↦ I₂.remEnergy r₂ i t
    have hact_eq : I₁.activeEVs t = I₂.activeEVs t := by
      ext i
      simp only [Instance.mem_activeEVs_iff]
      constructor
      · rintro ⟨hai, hdi⟩
        rcases hEV i hai with ⟨_, hd_eq, _, _, _⟩
        exact ⟨(ha i).mp hai, hd_eq ▸ hdi⟩
      · rintro ⟨hai, hdi⟩
        have hai₁ : I₁.a i ≤ t := (ha i).mpr hai
        rcases hEV i hai₁ with ⟨_, hd_eq, _, _, _⟩
        exact ⟨hai₁, hd_eq.symm ▸ hdi⟩
    have hrem_eq : ∀ i ∈ I₁.activeEVs t, rem₁ i = rem₂ i := by
      intro i hi
      have hai : I₁.a i ≤ t := (Instance.mem_activeEVs_iff.mp hi).1
      rcases hEV i hai with ⟨_, _, he_eq, _, hr_eq⟩
      simp only [rem₁, rem₂, Instance.remEnergy_def, he_eq]
      congr 1
      refine Finset.sum_congr rfl fun τ hτ ↦ hr_eq τ (Finset.mem_range.mp hτ)
    have hcap_eq : ∀ i ∈ I₁.activeEVs t, I₁.stepCap rem₁ i = I₂.stepCap rem₂ i := by
      intro i hi
      have hai : I₁.a i ≤ t := (Instance.mem_activeEVs_iff.mp hi).1
      rcases hEV i hai with ⟨_, _, _, hrBar_eq, _⟩
      simp only [Instance.stepCap_def, hrBar_eq, hrem_eq i hi]
    have hlax_eq : ∀ i ∈ I₁.activeEVs t,
        I₁.laxityOfRem rem₁ t i = I₂.laxityOfRem rem₂ t i := by
      intro i hi
      have hai : I₁.a i ≤ t := (Instance.mem_activeEVs_iff.mp hi).1
      rcases hEV i hai with ⟨_, hd_eq, _, hrBar_eq, _⟩
      simp only [Instance.laxityOfRem_apply, hd_eq, hrBar_eq, hrem_eq i hi]
    have hrate_eq : ∀ (L : ℝ) (i : V),
        I₁.thresholdRate rem₁ t L i = I₂.thresholdRate rem₂ t L i := by
      intro L i
      by_cases hi : i ∈ I₁.activeEVs t
      · have hi₂ : i ∈ I₂.activeEVs t := hact_eq ▸ hi
        have hai : I₁.a i ≤ t := (Instance.mem_activeEVs_iff.mp hi).1
        rcases hEV i hai with ⟨_, _, _, hrBar_eq, _⟩
        rw [I₁.thresholdRate_of_active rem₁ L (Instance.mem_activeEVs_iff.mp hi),
          I₂.thresholdRate_of_active rem₂ L (Instance.mem_activeEVs_iff.mp hi₂),
          hcap_eq i hi, hrBar_eq, hlax_eq i hi]
      · have hi₂ : i ∉ I₂.activeEVs t := hact_eq ▸ hi
        rw [Instance.mem_activeEVs_iff] at hi hi₂
        rw [I₁.thresholdRate_of_inactive rem₁ L hi, I₂.thresholdRate_of_inactive rem₂ L hi₂]
    have hsum_eq : ∀ L : ℝ, I₁.thresholdSum rem₁ t L = I₂.thresholdSum rem₂ t L := by
      intro L
      rw [Instance.thresholdSum_def, Instance.thresholdSum_def, hact_eq]
      refine Finset.sum_congr rfl fun i hi ↦ hrate_eq L i
    have htgt_eq : I₁.targetPower rem₁ t = I₂.targetPower rem₂ t := by
      rw [Instance.targetPower_def, Instance.targetPower_def, hP t le_rfl, ← hact_eq]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ hcap_eq i hi
    let L₁ := I₁.sLLFThreshold rem₁ t
    let L₂ := I₂.sLLFThreshold rem₂ t
    have hsum_L₁_eq_L₂ : I₂.thresholdSum rem₂ t L₁ = I₂.thresholdSum rem₂ t L₂ := by
      rw [← hsum_eq L₁, I₁.sLLFThreshold_spec rem₁ t, htgt_eq, I₂.sLLFThreshold_spec rem₂ t]
    ext i
    change I₁.thresholdRate rem₁ t L₁ i = I₂.thresholdRate rem₂ t L₂ i
    rw [hrate_eq L₁ i]
    exact I₂.thresholdRate_unique rem₂ t hsum_L₁_eq_L₂ i

/-- Canonical laxity threshold $L(t)$ along the execution trajectory `sLLF.run I` at time $t$. -/
noncomputable def Instance.sLLFRunThreshold (I : Instance V) (t : ℕ) : ℝ :=
  I.sLLFThreshold (fun i ↦ I.remEnergy (sLLF.run I) i t) t

theorem Instance.sLLFRunThreshold_def (I : Instance V) (t : ℕ) :
    I.sLLFRunThreshold t = I.sLLFThreshold (fun i ↦ I.remEnergy (sLLF.run I) i t) t := by
  rfl

/-- Unfolding `sLLF.run I i t` in terms of `thresholdRate` and `sLLFRunThreshold`. -/
theorem sLLF_run_eq_thresholdRate (I : Instance V) (i : V) (t : ℕ) :
    sLLF.run I i t =
      I.thresholdRate (fun j ↦ I.remEnergy (sLLF.run I) j t) t (I.sLLFRunThreshold t) i := by
  rw [OnlineAlgorithm.run_apply]
  rfl

/-- `sLLF.run I` satisfies the individual charging rate constraint on every instance `I`. -/
theorem sLLF_rateConstrained (I : Instance V) : I.RateConstrained (sLLF.run I) := by
  rw [Instance.rateConstrained_iff]
  refine ⟨fun i t hai hdi ↦ ?_, fun i t hna ↦ ?_⟩
  · rw [sLLF_run_eq_thresholdRate]
    exact ⟨I.thresholdRate_nonneg _ _ _ _, I.thresholdRate_le_rBar _ _ _ _⟩
  · rw [sLLF_run_eq_thresholdRate]
    exact I.thresholdRate_of_inactive _ _ hna

/-- `sLLF.run I` satisfies the station power supply constraint on every instance `I`. -/
theorem sLLF_powerConstrained (I : Instance V) : I.PowerConstrained (sLLF.run I) := by
  rw [Instance.powerConstrained_iff]
  intro t _
  have heq : (∑ i : V, sLLF.run I i t) =
      I.thresholdSum (fun j ↦ I.remEnergy (sLLF.run I) j t) t (I.sLLFRunThreshold t) := by
    rw [I.thresholdSum_eq_sum_univ]
    exact Finset.sum_congr rfl fun i _ ↦ sLLF_run_eq_thresholdRate I i t
  rw [heq, Instance.sLLFRunThreshold, I.sLLFThreshold_spec, Instance.targetPower_def]
  exact min_le_left _ _

/-- Under `sLLF.run I`, remaining energy demand is non-negative at every time $t$ and every step
satisfies $r_i(t) \le e_i(t)$. -/
theorem sLLF_stepFeasible (I : Instance V) : I.StepFeasible (sLLF.run I) := by
  have hrem_and_step : ∀ t i,
      0 ≤ I.remEnergy (sLLF.run I) i t ∧ sLLF.run I i t ≤ I.remEnergy (sLLF.run I) i t := by
    intro t
    induction t with
    | zero =>
      intro i
      have h0 : 0 ≤ I.remEnergy (sLLF.run I) i 0 := by
        rw [I.remEnergy_zero]
        exact I.e_nonneg i
      refine ⟨h0, ?_⟩
      rw [sLLF_run_eq_thresholdRate]
      exact le_trans (I.thresholdRate_le_stepCap _ _ _ _) (I.stepCap_le_remE_of_nonneg h0)
    | succ t ih =>
      intro i
      have hnonneg : 0 ≤ I.remEnergy (sLLF.run I) i (t + 1) := by
        rw [I.remEnergy_succ]
        linarith [(ih i).2]
      refine ⟨hnonneg, ?_⟩
      rw [sLLF_run_eq_thresholdRate]
      exact le_trans (I.thresholdRate_le_stepCap _ _ _ _) (I.stepCap_le_remE_of_nonneg hnonneg)
  exact I.stepFeasible_iff.mpr
    ⟨sLLF_rateConstrained I, sLLF_powerConstrained I, fun i t ↦ (hrem_and_step t i).2⟩

/-- Remaining energy demand under `sLLF.run I` is non-negative at all times. -/
theorem remEnergy_sLLF_nonneg (I : Instance V) (i : V) (t : ℕ) :
    0 ≤ I.remEnergy (sLLF.run I) i t :=
  I.remEnergy_nonneg_of_stepFeasible (sLLF_stepFeasible I) i t

/-- Under `sLLF.run I`, charging rate at step $t$ is bounded by $\min(\bar{r}_i, e_i(t))$. -/
theorem sLLF_rate_le_min (I : Instance V) (i : V) (t : ℕ) :
    sLLF.run I i t ≤ min (I.rBar i) (I.remEnergy (sLLF.run I) i t) :=
  le_min (I.rate_le_rBar (sLLF_rateConstrained I) i t)
    ((sLLF_stepFeasible I).rate_le_remEnergy i t)

/-- Explicit projection formula for `sLLF.run I i t` on active EVs $i \in \mathscr{V}_t$. -/
theorem sLLF_run_of_mem_activeEVs (I : Instance V) {t : ℕ} {i : V} (hi : i ∈ I.activeEVs t) :
    sLLF.run I i t =
      clampRate (min (I.rBar i) (I.remEnergy (sLLF.run I) i t))
        (I.rBar i * (I.sLLFRunThreshold t - I.laxity (sLLF.run I) i t + 1)) := by
  rw [sLLF_run_eq_thresholdRate, I.thresholdRate_of_active _ _ (Instance.mem_activeEVs_iff.mp hi),
    I.stepCap_of_nonneg (remEnergy_sLLF_nonneg I i t), ← Instance.laxity_def]

/-- Inactive EVs receive zero charging rate under `sLLF.run I`. -/
theorem sLLF_run_of_not_mem_activeEVs (I : Instance V) {t : ℕ} {i : V}
    (hi : i ∉ I.activeEVs t) : sLLF.run I i t = 0 := by
  rw [Instance.mem_activeEVs_iff] at hi
  exact (I.rateConstrained_iff.mp (sLLF_rateConstrained I)).2 i t hi

/-- Boundary power sum identity for `sLLF.run I` at every time $t$:
$\sum_{i \in \mathscr{V}_t} r_i(t) =
\min(P(t), \sum_{i \in \mathscr{V}_t} \min(\bar{r}_i, e_i(t)))$. -/
theorem sum_activeEVs_sLLF_run (I : Instance V) (t : ℕ) :
    ∑ i ∈ I.activeEVs t, sLLF.run I i t =
      min (I.P t) (∑ i ∈ I.activeEVs t, min (I.rBar i) (I.remEnergy (sLLF.run I) i t)) := by
  have heq : (∑ i ∈ I.activeEVs t, sLLF.run I i t) =
      I.thresholdSum (fun j ↦ I.remEnergy (sLLF.run I) j t) t (I.sLLFRunThreshold t) := by
    rw [I.thresholdSum_def]
    exact Finset.sum_congr rfl fun i _ ↦ sLLF_run_eq_thresholdRate I i t
  rw [heq, Instance.sLLFRunThreshold, I.sLLFThreshold_spec, Instance.targetPower_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ I.stepCap_of_nonneg (remEnergy_sLLF_nonneg I i t)

/-- Total station power sum identity for `sLLF.run I` at every time $t$. -/
theorem sum_univ_sLLF_run (I : Instance V) (t : ℕ) :
    ∑ i : V, sLLF.run I i t =
      min (I.P t) (∑ i ∈ I.activeEVs t, min (I.rBar i) (I.remEnergy (sLLF.run I) i t)) := by
  rw [← I.sum_activeEVs_eq_sum_univ (sLLF_rateConstrained I) t, sum_activeEVs_sLLF_run]

/-- When total station power under `sLLF` is strictly below $P(t)$ (under-loaded slot), every
active EV is charged at its full cap $\min(\bar{r}_i, e_i(t))$. -/
theorem sLLF_run_eq_min_of_sum_lt_P (I : Instance V) {t : ℕ}
    (hlt : ∑ i : V, sLLF.run I i t < I.P t) {i : V} (hi : i ∈ I.activeEVs t) :
    sLLF.run I i t = min (I.rBar i) (I.remEnergy (sLLF.run I) i t) := by
  have hsum_eq : ∑ j ∈ I.activeEVs t, sLLF.run I j t =
      ∑ j ∈ I.activeEVs t, min (I.rBar j) (I.remEnergy (sLLF.run I) j t) := by
    have hsum_u := sum_univ_sLLF_run I t
    have hcap_lt : ∑ j ∈ I.activeEVs t, min (I.rBar j) (I.remEnergy (sLLF.run I) j t) < I.P t := by
      by_contra hge
      rw [min_eq_left (not_lt.mp hge)] at hsum_u
      linarith
    rw [sum_activeEVs_sLLF_run, min_eq_right hcap_lt.le]
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ sLLF_rate_le_min I j t)).mp hsum_eq i hi

/-- Under `sLLF.run I`, any active EV receiving strictly positive charging rate at time $t$
satisfies $\ell_i(t+1) \le L(t)$. -/
theorem sLLF_laxity_succ_le_threshold_of_pos (I : Instance V) {t : ℕ} {i : V}
    (hi : i ∈ I.activeEVs t) (hpos : 0 < sLLF.run I i t) :
    I.laxity (sLLF.run I) i (t + 1) ≤ I.sLLFRunThreshold t := by
  have hdi : t < I.d i := (Instance.mem_activeEVs_iff.mp hi).2
  have hraw : sLLF.run I i t ≤
      I.rBar i * (I.sLLFRunThreshold t - I.laxity (sLLF.run I) i t + 1) := by
    have hpos' := hpos
    rw [sLLF_run_of_mem_activeEVs I hi] at hpos' ⊢
    exact clampRate_le_self_of_pos hpos'
  have hdiv : sLLF.run I i t / I.rBar i ≤
      I.sLLFRunThreshold t - I.laxity (sLLF.run I) i t + 1 :=
    (div_le_iff₀ (I.rBar_pos i)).mpr (by linarith)
  rw [I.laxity_succ_of_lt_d (sLLF.run I) i hdi]
  linarith

/-- Under `sLLF.run I`, any active EV charged strictly below $\min(\bar{r}_i, e_i(t))$ at time $t$
satisfies $L(t) \le \ell_i(t+1)$. -/
theorem sLLF_threshold_le_laxity_succ_of_lt_min (I : Instance V) {t : ℕ} {i : V}
    (hi : i ∈ I.activeEVs t)
    (hlt : sLLF.run I i t < min (I.rBar i) (I.remEnergy (sLLF.run I) i t)) :
    I.sLLFRunThreshold t ≤ I.laxity (sLLF.run I) i (t + 1) := by
  have hdi : t < I.d i := (Instance.mem_activeEVs_iff.mp hi).2
  have hraw : I.rBar i * (I.sLLFRunThreshold t - I.laxity (sLLF.run I) i t + 1) ≤
      sLLF.run I i t := by
    have hlt' := hlt
    rw [sLLF_run_of_mem_activeEVs I hi] at hlt' ⊢
    exact le_clampRate_of_lt_cap hlt'
  have hdiv : I.sLLFRunThreshold t - I.laxity (sLLF.run I) i t + 1 ≤
      sLLF.run I i t / I.rBar i :=
    (le_div_iff₀ (I.rBar_pos i)).mpr (by linarith)
  rw [I.laxity_succ_of_lt_d (sLLF.run I) i hdi]
  linarith

/-- Characterization of `sLLF` feasibility on an instance `I` via non-negative laxity. -/
theorem sLLF_isFeasibleOn_iff_laxity_nonneg (I : Instance V) :
    sLLF.IsFeasibleOn I ↔ ∀ i, ∀ t ∈ I.timeHorizon, 0 ≤ I.laxity (sLLF.run I) i t :=
  sLLF.isFeasibleOn_iff_laxity_nonneg (sLLF_stepFeasible I)

/-- Characterization of `sLLF` feasibility on an instance `I` via non-negative extended laxity. -/
theorem sLLF_isFeasibleOn_iff_extLaxity_nonneg (I : Instance V) :
    sLLF.IsFeasibleOn I ↔ ∀ i, ∀ t ∈ I.timeHorizon, 0 ≤ I.extLaxity (sLLF.run I) i t :=
  sLLF.isFeasibleOn_iff_extLaxity_nonneg (sLLF_stepFeasible I)

/-- Persistence of relative laxity order under `sLLF` among arrived EVs: if $a_i \le t$,
$a_j \le t$, $\ell_i(t) \le \ell_j(t)$, and $\ell_i(t+1) > \ell_j(t+1)$ along `sLLF.run I`, then
either ($t \ge d_i$ and $r_i(t) = 0$) or ($t < d_i$, $t < d_j$, $e_j(t+1) = 0$, and
$r_i(t) \ne 0$). -/
theorem lemma_flip_conditions (I : Instance V) {i j : V} {t : ℕ}
    (hai : I.a i ≤ t) (haj : I.a j ≤ t)
    (hle : I.laxity (sLLF.run I) i t ≤ I.laxity (sLLF.run I) j t)
    (hgt : I.laxity (sLLF.run I) j (t + 1) < I.laxity (sLLF.run I) i (t + 1)) :
    (I.d i ≤ t ∧ sLLF.run I i t = 0) ∨
    (t < I.d i ∧ t < I.d j ∧ I.remEnergy (sLLF.run I) j (t + 1) = 0 ∧
      sLLF.run I i t ≠ 0) := by
  have hrc : I.RateConstrained (sLLF.run I) := sLLF_rateConstrained I
  by_cases hri : sLLF.run I i t = 0
  · left
    refine ⟨?_, hri⟩
    by_contra hlt_di
    have hdi : t < I.d i := not_le.mp hlt_di
    have hi_upd : I.laxity (sLLF.run I) i (t + 1) = I.laxity (sLLF.run I) i t - 1 := by
      rw [I.laxity_updates_of_rate_zero (sLLF.run I) i t hri,
        ite_eq_left_iff.mpr (fun h ↦ absurd hdi h)]
    have hj_lb : I.laxity (sLLF.run I) j t - 1 ≤ I.laxity (sLLF.run I) j (t + 1) :=
      I.laxity_sub_one_le_laxity_succ hrc j t
    linarith
  · right
    have hdi : t < I.d i := by
      by_contra hge_di
      exact hri (I.rate_eq_zero_of_d_le hrc (not_lt.mp hge_di))
    have hdj : t < I.d j := by
      by_contra hge_dj
      have hrj0 : sLLF.run I j t = 0 := I.rate_eq_zero_of_d_le hrc (not_lt.mp hge_dj)
      have hj_eq : I.laxity (sLLF.run I) j (t + 1) = I.laxity (sLLF.run I) j t :=
        I.laxity_succ_of_d_le (sLLF.run I) j (not_lt.mp hge_dj) hrj0
      have hi_ub : I.laxity (sLLF.run I) i (t + 1) ≤ I.laxity (sLLF.run I) i t :=
        I.laxity_succ_le_laxity hrc i t
      linarith
    have hi_act : i ∈ I.activeEVs t := Instance.mem_activeEVs_iff.mpr ⟨hai, hdi⟩
    have hj_act : j ∈ I.activeEVs t := Instance.mem_activeEVs_iff.mpr ⟨haj, hdj⟩
    have hri_pos : 0 < sLLF.run I i t :=
      lt_of_le_of_ne (I.rate_nonneg hrc i t) (Ne.symm hri)
    have hi_le_L : I.laxity (sLLF.run I) i (t + 1) ≤ I.sLLFRunThreshold t :=
      sLLF_laxity_succ_le_threshold_of_pos I hi_act hri_pos
    have hj_lt_L : I.laxity (sLLF.run I) j (t + 1) < I.sLLFRunThreshold t :=
      lt_of_lt_of_le hgt hi_le_L
    have hrj_cap : sLLF.run I j t = min (I.rBar j) (I.remEnergy (sLLF.run I) j t) := by
      by_contra hne_cap
      have hlt_cap : sLLF.run I j t < min (I.rBar j) (I.remEnergy (sLLF.run I) j t) :=
        lt_of_le_of_ne (sLLF_rate_le_min I j t) hne_cap
      have hL_le_j := sLLF_threshold_le_laxity_succ_of_lt_min I hj_act hlt_cap
      linarith
    have hrj_ne_rBar : sLLF.run I j t ≠ I.rBar j := by
      intro heq_rBar
      have hj_eq : I.laxity (sLLF.run I) j (t + 1) = I.laxity (sLLF.run I) j t := by
        rw [I.laxity_succ_of_lt_d (sLLF.run I) j hdj, heq_rBar,
          div_self (I.rBar_ne_zero j)]
        ring
      have hi_ub : I.laxity (sLLF.run I) i (t + 1) ≤ I.laxity (sLLF.run I) i t :=
        I.laxity_succ_le_laxity hrc i t
      linarith
    have hrj_eq_rem : sLLF.run I j t = I.remEnergy (sLLF.run I) j t := by
      rcases min_choice (I.rBar j) (I.remEnergy (sLLF.run I) j t) with hmin | hmin
      · rw [hmin] at hrj_cap
        exact absurd hrj_cap hrj_ne_rBar
      · rw [hmin] at hrj_cap
        exact hrj_cap
    refine ⟨hdi, hdj, ?_, hri⟩
    rw [I.remEnergy_succ]
    linarith

/-- Persistence of relative extended-laxity order under `sLLF`: if EV $j$ has arrived by time $t$
($a_j \le t$), $\ell_i(t) \le \ell_j(t)$ in `WithTop ℝ`, and $\ell_j(t+1) < \ell_i(t+1)$ in
`WithTop ℝ`, then EV $i$ has also arrived by time $t$ and the persistence dichotomy holds. -/
theorem lemma_flip_conditions_extLaxity (I : Instance V) {i j : V} {t : ℕ}
    (haj : I.a j ≤ t)
    (hle : I.extLaxity (sLLF.run I) i t ≤ I.extLaxity (sLLF.run I) j t)
    (hgt : I.extLaxity (sLLF.run I) j (t + 1) < I.extLaxity (sLLF.run I) i (t + 1)) :
    I.a i ≤ t ∧
    ((I.d i ≤ t ∧ sLLF.run I i t = 0) ∨
     (t < I.d i ∧ t < I.d j ∧ I.remEnergy (sLLF.run I) j (t + 1) = 0 ∧
       sLLF.run I i t ≠ 0)) := by
  rw [I.extLaxity_of_a_le (sLLF.run I) j haj] at hle
  have hai : I.a i ≤ t := by
    by_contra hlt_ai
    rw [I.extLaxity_of_lt_a (sLLF.run I) i (not_le.mp hlt_ai)] at hle
    exact WithTop.not_top_le_coe _ hle
  rw [I.extLaxity_of_a_le (sLLF.run I) i hai] at hle
  rw [I.extLaxity_of_a_le (sLLF.run I) i (le_trans hai (Nat.le_succ t)),
    I.extLaxity_of_a_le (sLLF.run I) j (le_trans haj (Nat.le_succ t))] at hgt
  exact ⟨hai, lemma_flip_conditions I hai haj
    (WithTop.coe_le_coe.mp hle) (WithTop.coe_lt_coe.mp hgt)⟩

end SLLF

end Papers.arxiv_2102_08610
