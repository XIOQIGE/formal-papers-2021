module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Carruth, Maximilian F. Eggl, Charles
   Fefferman, Clarence W. Rowley, Melanie Weber, "Controlling unknown linear dynamics with
   bounded multiplicative regret", arXiv:2109.06350, https://arxiv.org/abs/2109.06350, DOI:
   https://doi.org/10.4171/rmi/1377. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06350.StrategyAndWellPosedness
public import TauCeti.Probability.Process.HittingTime

import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Stopping

/-!
# Stochastic Epoch Stopping Times, Process Admissibility, and Cost Decomposition

Stochastic-process layer for the adaptive strategy $\sigma_*$ from Section 3 of `arXiv:2109.06350`
(Jacob Carruth, Maximilian F. Eggl, Charles Fefferman, Clarence W. Rowley, Melanie Weber,
*"Controlling Unknown Linear Dynamics with Bounded Multiplicative Regret"*):

1. **Epoch stopping times and inductive filtered measurability**: `epochStartTime`,
   `epochGainVar`, `epochTime`, `epochOccurs`, `epochPrevGainVar`,
   `isStoppingTime_epochStartTime`, `isStoppingTime_epochTime`, `measurableSet_epochOccurs`,
   `measurable_epochGainVar`, and `measurable_epochPrevGainVar`.
2. **Closed-loop stochastic process admissibility**: `starStateProcess`, `starCtrlProcess`,
   `stronglyAdapted_starStateProcess`, `stronglyAdapted_starCtrlProcess`,
   `isStronglyPredictable_starCtrlProcess`, and `isAdmissibleControlPair_starProcess` on any
   continuous filtered Brownian space `(ℱ, W, P)` with `W 0 = 0` almost surely.
3. **Countable epoch cost decomposition**: `epochCostENN`, `epochExpectedCostENN`,
   `expectedCostENN_starProcess_eq_tsum_epochExpectedCostENN`, and finite-cost reduction
   `expectedCost_starProcess_eq_tsum_epochExpectedCost`.

## Main declarations

* `Papers.arxiv_2109_06350.epochStartTime`, `Papers.arxiv_2109_06350.epochGainVar`,
  `Papers.arxiv_2109_06350.epochPrevGainVar`, `Papers.arxiv_2109_06350.epochTime`,
  `Papers.arxiv_2109_06350.epochOccurs`
* `Papers.arxiv_2109_06350.starStateProcess`, `Papers.arxiv_2109_06350.starCtrlProcess`
* `Papers.arxiv_2109_06350.isStoppingTime_epochStartTime`,
  `Papers.arxiv_2109_06350.isStoppingTime_epochTime`,
  `Papers.arxiv_2109_06350.isAdmissibleControlPair_starProcess`
* `Papers.arxiv_2109_06350.epochCostENN`, `Papers.arxiv_2109_06350.epochExpectedCostENN`,
  `Papers.arxiv_2109_06350.expectedCostENN_starProcess_eq_tsum_epochExpectedCostENN`

## Source correspondence

* `bounded_regret.tex`:
  * Section 3 (``, ``): `epochStartTime`, `epochGainVar`,
    `epochTime`, `epochOccurs`, `epochCostENN`, `epochExpectedCostENN`,
    `expectedCostENN_starProcess_eq_tsum_epochExpectedCostENN`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2109_06350

/-! ### 1. Epoch Stopping Times and Inductive Filtered Measurability -/

section EpochStoppingTimes

/-- Pathwise epoch entry time `t_{k-1}(ω)` (`k : ℕ`, corresponding to paper index $\nu = k - 1$)
as an extended nonnegative random time `Ω → WithTop ℝ≥0`: `epochStartTime a W 0 = 0`, and
`epochStartTime a W (k + 1) ω = epochStartPath a (fun s ↦ W s ω) (k + 1)` equals the first time
`|q_*(s)| ≥ 2 ^ k`. -/
def epochStartTime {Ω : Type*} (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  epochStartPath a (fun s ↦ W s ω) k

/-- Truncated epoch stopping time $t_\nu = \min(t_{\mathrm{start}, \nu + 1}, T)$ on `[0, T]` for
paper epoch index `ν : ℕ` (`ν = 0` gives `t_0`, `ν ≥ 1` gives `t_ν`). Note `t_{-1} = 0` is
`epochStartTime a W 0`. -/
def epochTime {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (ν : ℕ) (ω : Ω) : ℝ≥0 :=
  min (WithTop.untopD T (epochStartTime a W (ν + 1) ω)) T

/-- Adaptive feedback gain $a_{k-1}(\omega) = \mathrm{epochGainPath}(a, W(\cdot, \omega), k)$ used
during epoch `k : ℕ` (so `k = 0` gives `a_{-1} = 0`, `k = 1` gives `a_0 = 0`, and `k = ν + 1` gives
$a_\nu$). -/
def epochGainVar {Ω : Type*} (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  epochGainPath a (fun s ↦ W s ω) k

/-- Previous epoch gain $a_{k-2}(\omega)$ for `k ≥ 1` (`0` for `k = 0`). -/
def epochPrevGainVar {Ω : Type*} (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  match k with
  | 0 => 0
  | m + 1 => epochGainVar a W m ω

/-- Event $E_\nu$ that epoch `k : ℕ` occurs before horizon `T`: `epochStartTime a W k ω < T`
(for `k = ν + 1`, this is $t_\nu < T$; for `k = 0`, it holds whenever `0 < T`). -/
def epochOccurs {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (k : ℕ) : Set Ω :=
  {ω | epochStartTime a W k ω < (T : WithTop ℝ≥0)}

/-- Closed-loop state stochastic process `q_*(t, ω) = starStatePath a (fun s ↦ W s ω) t`. -/
def starStateProcess {Ω : Type*} (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  starStatePath a (fun s ↦ W s ω) t

/-- Closed-loop control stochastic process `u_*(t, ω) = starCtrlPath a (fun s ↦ W s ω) t`. -/
def starCtrlProcess {Ω : Type*} (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  starCtrlPath a (fun s ↦ W s ω) t

/-- Definitional unfolding of `epochStartTime`. -/
theorem epochStartTime_def {Ω : Type*} (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) :
    epochStartTime a W k ω = epochStartPath a (fun s ↦ W s ω) k := rfl

/-- Definitional unfolding of `epochTime`. -/
theorem epochTime_def {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (ν : ℕ) (ω : Ω) :
    epochTime T a W ν ω = min (WithTop.untopD T (epochStartTime a W (ν + 1) ω)) T := rfl

/-- Definitional unfolding of `epochGainVar`. -/
theorem epochGainVar_def {Ω : Type*} (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) :
    epochGainVar a W k ω = epochGainPath a (fun s ↦ W s ω) k := rfl

/-- Definitional unfolding of `epochPrevGainVar`. -/
theorem epochPrevGainVar_def {Ω : Type*} (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) :
    epochPrevGainVar a W k ω = match k with | 0 => 0 | m + 1 => epochGainVar a W m ω := rfl

/-- Definitional unfolding of `epochOccurs`. -/
theorem epochOccurs_def {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (k : ℕ) :
    epochOccurs T a W k = {ω | epochStartTime a W k ω < (T : WithTop ℝ≥0)} := rfl

/-- Definitional unfolding of `starStateProcess`. -/
theorem starStateProcess_def {Ω : Type*} (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    starStateProcess a W t ω = starStatePath a (fun s ↦ W s ω) t := rfl

/-- Definitional unfolding of `starCtrlProcess`. -/
theorem starCtrlProcess_def {Ω : Type*} (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    starCtrlProcess a W t ω = starCtrlPath a (fun s ↦ W s ω) t := rfl

/-- `(starStateProcess a W, starCtrlProcess a W)` implements `sigmaStar` pathwise whenever `W` has
everywhere continuous paths. -/
theorem starProcess_implementsCausalStrategy {Ω : Type*} (a : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (hW : ∀ ω, Continuous (fun t ↦ W t ω)) :
    ImplementsCausalStrategy sigmaStar (starStateProcess a W) (starCtrlProcess a W) :=
  starCtrlPath_implementsCausalStrategy a W hW

/-- Equivalence `(epochTime T a W ν ω : WithTop ℝ≥0) = min (epochStartTime a W (ν + 1) ω) T`. -/
@[grind =]
theorem coe_epochTime_eq_min {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (ν : ℕ) (ω : Ω) :
    ((epochTime T a W ν ω : ℝ≥0) : WithTop ℝ≥0) = min (epochStartTime a W (ν + 1) ω) T := by
  rw [epochTime_def]
  cases h : epochStartTime a W (ν + 1) ω with
  | top =>
      rw [WithTop.untopD_top, min_self]
      exact (min_eq_right (le_top : (T : WithTop ℝ≥0) ≤ ⊤)).symm
  | coe u => simp; rfl

/-- Monotonicity of `epochStartTime` in the epoch index `k`. -/
theorem epochStartTime_mono {Ω : Type*} (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Monotone (fun k ↦ epochStartTime a W k ω) :=
  epochStartPath_mono a (fun s ↦ W s ω)

/-- Monotonicity of truncated `epochTime T a W · ω` in `ν : ℕ`. -/
theorem epochTime_mono {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Monotone (fun ν ↦ epochTime T a W ν ω) := fun m n hmn ↦ by
  rw [← WithTop.coe_le_coe, coe_epochTime_eq_min, coe_epochTime_eq_min]
  exact min_le_min_right (T : WithTop ℝ≥0) (epochStartTime_mono a W ω (Nat.add_le_add_right hmn 1))

/-- Characterization of `epochOccurs T a W (ν + 1)` in terms of `epochTime T a W ν < T`. -/
theorem epochTime_lt_iff_occurs {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (ν : ℕ) (ω : Ω) :
    epochTime T a W ν ω < T ↔ ω ∈ epochOccurs T a W (ν + 1) := by
  rw [epochOccurs_def, mem_ofPred_eq, ← WithTop.coe_lt_coe, coe_epochTime_eq_min, min_lt_iff]
  exact ⟨fun h ↦ h.elim id fun hT ↦ absurd hT (lt_irrefl _), Or.inl⟩

private lemma riemann_sum_tendsto_intervalIntegral_nn {f : ℝ → ℝ} (hf : Continuous f)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦
        ∑ j ∈ Finset.range (n + 1), (t / (n + 1 : ℝ)) * f ((j : ℝ) * (t / (n + 1 : ℝ))))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, f s)) := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  rw [Metric.tendsto_nhds]; intro ε hε
  have huc : UniformContinuousOn f (Icc 0 t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * t)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (t / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  let Δ : ℝ := t / (n + 1 : ℝ)
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  have hΔ_pos : 0 < Δ := div_pos ht_pos hn_pos
  have hΔ_lt : Δ < δ := by
    dsimp only [Δ]; rw [div_lt_iff₀ hn_pos]
    have hN' : t / δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast (hn.trans (Nat.le_succ n)))
    rw [div_lt_iff₀ hδ_pos] at hN'; linarith
  let pts : ℕ → ℝ := fun j ↦ (j : ℝ) * Δ
  have hptsn : pts (n + 1) = t := by
    dsimp only [pts, Δ]; push_cast; field_simp [hn_pos.ne']
  have hsplit : ∫ s in (0 : ℝ)..t, f s =
      ∑ j ∈ Finset.range (n + 1), ∫ s in pts j..pts (j + 1), f s := by
    rw [← show pts 0 = 0 by simp [pts], ← hptsn]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (fun j _ ↦ hf.intervalIntegrable (pts j) (pts (j + 1)))).symm
  have hsum_eq : ∑ j ∈ Finset.range (n + 1), Δ * f (pts j) =
      ∑ j ∈ Finset.range (n + 1), ∫ _ in pts j..pts (j + 1), f (pts j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [intervalIntegral.integral_const,
        show pts (j + 1) - pts j = Δ by dsimp only [pts]; push_cast; ring, smul_eq_mul]
  rw [Real.dist_eq, hsum_eq, hsplit, ← Finset.sum_sub_distrib]
  have habs : |∑ j ∈ Finset.range (n + 1),
      ((∫ _ in pts j..pts (j + 1), f (pts j)) - ∫ s in pts j..pts (j + 1), f s)| ≤
      ∑ _ ∈ Finset.range (n + 1), Δ * (ε / (2 * t)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hle : pts j ≤ pts (j + 1) := by
      dsimp only [pts]; gcongr; exact Nat.cast_le.mpr (Nat.le_succ j)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := pts j) (b := pts (j + 1))
      (C := ε / (2 * t)) (f := fun s ↦ f (pts j) - f s) fun s hs ↦ by
      rw [uIoc_of_le hle] at hs
      have hpts_j_mem : pts j ∈ Icc 0 t :=
        ⟨mul_nonneg (Nat.cast_nonneg _) hΔ_pos.le, by
          rw [← hptsn]; dsimp only [pts]
          exact mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (hj_le.trans (Nat.le_succ n))) hΔ_pos.le⟩
      have hs_mem : s ∈ Icc 0 t :=
        ⟨(mul_nonneg (Nat.cast_nonneg _) hΔ_pos.le).trans hs.1.le,
          hs.2.trans (by
            rw [← hptsn]; dsimp only [pts]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_succ hj_le))
              hΔ_pos.le)⟩
      have hdist : dist (pts j) s < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.1.le), neg_sub]
        have hstep : pts (j + 1) - pts j = Δ := by dsimp only [pts]; push_cast; ring
        linarith [sub_le_sub_right hs.2 (pts j)]
      exact (hδ (pts j) hpts_j_mem s hs_mem hdist).le
    rw [Real.norm_eq_abs,
      show |pts (j + 1) - pts j| = Δ by
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]; dsimp only [pts]; push_cast; ring,
      mul_comm] at hnorm
    exact hnorm
  have htot : ∑ _ ∈ Finset.range (n + 1), Δ * (ε / (2 * t)) = ε / 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [Δ]; push_cast; field_simp [hn_pos.ne', ht_pos.ne']
  linarith

private lemma stronglyMeasurable_eval_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {σ : Ω → ℝ≥0} {T : ℝ≥0} (hσ_meas : Measurable[ℱ T] σ) (hσ_le : ∀ ω, σ ω ≤ T) :
    StronglyMeasurable[ℱ T] (fun ω ↦ W (σ ω) ω) := by
  have hW_prog : IsStronglyProgressive ℱ W :=
    (stronglyAdapted_iff_adapted.mpr hW_adp).isStronglyProgressive_of_continuous hW_cont
  have hcomp_eq : (fun ω ↦ W (σ ω) ω) =
      (fun p : Iic T × Ω ↦ W p.1 p.2) ∘ (fun ω ↦ (⟨σ ω, hσ_le ω⟩, ω)) := rfl
  rw [hcomp_eq]
  exact (hW_prog T).comp_measurable ((hσ_meas.subtype_mk).prodMk measurable_id)

private lemma measurable_untopD_min {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ_st : IsStoppingTime ℱ τ) (T : ℝ≥0) :
    Measurable[ℱ T] (fun ω ↦ (min (τ ω) (T : WithTop ℝ≥0)).untopD T) := by
  have hle : ∀ ω, min (τ ω) (T : WithTop ℝ≥0) ≤ T := fun ω ↦ min_le_right _ _
  have hm := (hτ_st.min_const T).measurable_of_le hle
  have heq : (fun ω ↦ (min (τ ω) (T : WithTop ℝ≥0)).untopD T) =
      WithTop.untopD T ∘ (fun ω ↦ min (τ ω) (T : WithTop ℝ≥0)) := rfl
  rw [heq]
  refine (measurable_of_Iic fun r ↦ ?_).comp hm
  have hpre : (WithTop.untopD T) ⁻¹' Iic r =
      if r < T then Iic (r : WithTop ℝ≥0) else Iic (r : WithTop ℝ≥0) ∪ {⊤} := by
    ext x
    cases x with
    | top =>
        simp only [mem_preimage, WithTop.untopD_top, mem_Iic]
        split_ifs with h
        · rw [iff_false_left h.not_ge]; exact not_le_of_gt (WithTop.coe_lt_top r)
        · rw [iff_true_left (le_of_not_gt h)]; exact Or.inr rfl
    | coe y =>
        simp only [mem_preimage, WithTop.untopD_coe, mem_Iic]
        split_ifs
        · exact WithTop.coe_le_coe.symm
        · exact ⟨fun h ↦ Or.inl (WithTop.coe_le_coe.mpr h), fun h ↦ h.elim
            WithTop.coe_le_coe.mp (fun htop ↦ absurd htop WithTop.coe_ne_top)⟩
  rw [hpre]
  split_ifs
  · exact measurableSet_Iic
  · exact measurableSet_Iic.union (measurableSet_singleton ⊤)

private lemma untopD_min_le {τ : WithTop ℝ≥0} {T : ℝ≥0} :
    (min τ (T : WithTop ℝ≥0)).untopD T ≤ T := by
  cases h : min τ (T : WithTop ℝ≥0) with
  | top =>
      exfalso
      exact absurd (h ▸ min_le_right τ (T : WithTop ℝ≥0)) (not_le_of_gt (WithTop.coe_lt_top T))
  | coe x =>
      rw [WithTop.untopD_coe]
      exact WithTop.coe_le_coe.mp (h ▸ min_le_right _ _)

private lemma linSol_congr_on_nn {b y₀ : ℝ} {δw₁ δw₂ : ℝ≥0 → ℝ} {t : ℝ≥0}
    (h : ∀ s ≤ t, δw₁ s = δw₂ s) :
    linSol b y₀ δw₁ t = linSol b y₀ δw₂ t := by
  rw [linSol_def, linSol_def, h t le_rfl]
  congr 1; congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le t.coe_nonneg] at hu
  have hu_le : u.toNNReal ≤ t := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu.1]; exact hu.2
  rw [h u.toNNReal hu_le]

private lemma stronglyMeasurable_branch_at_time {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {a : ℝ} {τ : Ω → WithTop ℝ≥0} {g y₀ : Ω → ℝ} {T : ℝ≥0}
    (hτ_st : IsStoppingTime ℱ τ)
    (hg : StronglyMeasurable[ℱ T] g) (hy₀ : StronglyMeasurable[ℱ T] y₀)
    {d : Ω → ℝ≥0} (hd_meas : Measurable[ℱ T] d) :
    StronglyMeasurable[ℱ T]
      (fun ω ↦ linSol (a - 2 * g ω) (y₀ ω)
        (fun s ↦ W (min ((min (τ ω) (T : WithTop ℝ≥0)).untopD T + s) T) ω -
          W ((min (τ ω) (T : WithTop ℝ≥0)).untopD T) ω)
        (d ω)) := by
  let u : Ω → ℝ≥0 := fun ω ↦ (min (τ ω) (T : WithTop ℝ≥0)).untopD T
  have hu_le (ω : Ω) : u ω ≤ T := untopD_min_le
  have hu_meas : Measurable[ℱ T] u := measurable_untopD_min hτ_st T
  have hWu : StronglyMeasurable[ℱ T] (fun ω ↦ W (u ω) ω) :=
    stronglyMeasurable_eval_of_le hW_adp hW_cont hu_meas hu_le
  have hWd : StronglyMeasurable[ℱ T] (fun ω ↦ W (min (u ω + d ω) T) ω) :=
    stronglyMeasurable_eval_of_le hW_adp hW_cont
      ((hu_meas.add hd_meas).min measurable_const) (fun _ ↦ min_le_right _ _)
  have hδw_d : StronglyMeasurable[ℱ T] (fun ω ↦ W (min (u ω + d ω) T) ω - W (u ω) ω) :=
    hWd.sub hWu
  have hb : StronglyMeasurable[ℱ T] (fun ω ↦ a - 2 * g ω) :=
    stronglyMeasurable_const.sub (hg.const_mul 2)
  have hd_real : StronglyMeasurable[ℱ T] (fun ω ↦ (d ω : ℝ)) :=
    NNReal.continuous_coe.comp_stronglyMeasurable hd_meas.stronglyMeasurable
  let S_n (n : ℕ) (ω : Ω) : ℝ :=
    ∑ j ∈ Finset.range (n + 1),
      ((d ω : ℝ) * (1 / ((n : ℝ) + 1))) *
        (Real.exp ((a - 2 * g ω) *
          ((d ω : ℝ) - (j : ℝ) * ((d ω : ℝ) * (1 / ((n : ℝ) + 1))))) *
          (W (min (u ω + ((j : ℝ) * ((d ω : ℝ) * (1 / ((n : ℝ) + 1)))).toNNReal) T) ω -
            W (u ω) ω))
  have hS_meas (n : ℕ) : StronglyMeasurable[ℱ T] (S_n n) := by
    refine Finset.stronglyMeasurable_fun_sum (Finset.range (n + 1)) fun j _ ↦ ?_
    let c : ℝ := 1 / ((n : ℝ) + 1)
    let qj : Ω → ℝ := fun ω ↦ (j : ℝ) * ((d ω : ℝ) * c)
    have hqj : StronglyMeasurable[ℱ T] qj := (hd_real.mul_const c).const_mul (j : ℝ)
    have hqj_nn : Measurable[ℱ T] (fun ω ↦ (qj ω).toNNReal) :=
      continuous_real_toNNReal.measurable.comp hqj.measurable
    have hWq : StronglyMeasurable[ℱ T] (fun ω ↦ W (min (u ω + (qj ω).toNNReal) T) ω) :=
      stronglyMeasurable_eval_of_le hW_adp hW_cont
        ((hu_meas.add hqj_nn).min measurable_const) (fun _ ↦ min_le_right _ _)
    have hexp : StronglyMeasurable[ℱ T]
        (fun ω ↦ Real.exp ((a - 2 * g ω) * ((d ω : ℝ) - qj ω))) :=
      Real.continuous_exp.comp_stronglyMeasurable (hb.mul (hd_real.sub hqj))
    exact (hd_real.mul_const c).mul (hexp.mul (hWq.sub hWu))
  have hS_lim (ω : Ω) : Tendsto (fun n ↦ S_n n ω) atTop
      (𝓝 (∫ r in (0 : ℝ)..(d ω : ℝ),
        Real.exp ((a - 2 * g ω) * ((d ω : ℝ) - r)) *
          (W (min (u ω + r.toNNReal) T) ω - W (u ω) ω))) := by
    have hadd_cont : Continuous fun r : ℝ ↦ min (u ω + r.toNNReal) T :=
      ((continuous_const (y := u ω)).add continuous_real_toNNReal).min continuous_const
    have hf_cont : Continuous fun r : ℝ ↦
        Real.exp ((a - 2 * g ω) * ((d ω : ℝ) - r)) *
          (W (min (u ω + r.toNNReal) T) ω - W (u ω) ω) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id'))).mul
        (((hW_cont ω).comp hadd_cont).sub continuous_const)
    have hlim := riemann_sum_tendsto_intervalIntegral_nn hf_cont (d ω).coe_nonneg
    convert hlim using 1; ext n; simp [S_n, div_eq_mul_inv]
  have hint_sm : StronglyMeasurable[ℱ T]
      (fun ω ↦ ∫ r in (0 : ℝ)..(d ω : ℝ),
        Real.exp ((a - 2 * g ω) * ((d ω : ℝ) - r)) *
          (W (min (u ω + r.toNNReal) T) ω - W (u ω) ω)) :=
    stronglyMeasurable_of_tendsto atTop hS_meas (tendsto_pi_nhds.mpr hS_lim)
  have hlin_eq (ω : Ω) :
      linSol (a - 2 * g ω) (y₀ ω) (fun s ↦ W (min (u ω + s) T) ω - W (u ω) ω) (d ω) =
        Real.exp ((a - 2 * g ω) * (d ω : ℝ)) * y₀ ω +
          (W (min (u ω + d ω) T) ω - W (u ω) ω) +
          (a - 2 * g ω) * ∫ r in (0 : ℝ)..(d ω : ℝ),
            Real.exp ((a - 2 * g ω) * ((d ω : ℝ) - r)) *
              (W (min (u ω + r.toNNReal) T) ω - W (u ω) ω) :=
    linSol_def _ _ _ _
  have hsum : StronglyMeasurable[ℱ T] (fun ω ↦
      Real.exp ((a - 2 * g ω) * (d ω : ℝ)) * y₀ ω +
        (W (min (u ω + d ω) T) ω - W (u ω) ω) +
        (a - 2 * g ω) * ∫ r in (0 : ℝ)..(d ω : ℝ),
          Real.exp ((a - 2 * g ω) * ((d ω : ℝ) - r)) *
            (W (min (u ω + r.toNNReal) T) ω - W (u ω) ω)) :=
    (((Real.continuous_exp.comp_stronglyMeasurable (hb.mul hd_real)).mul hy₀).add
      hδw_d).add (hb.mul hint_sm)
  convert hsum using 1; ext ω; exact hlin_eq ω

private lemma epochStartTime_and_gain_props {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (a : ℝ) :
    ∀ k : ℕ,
      IsStoppingTime ℱ (epochStartTime a W k) ∧
      (∀ T : ℝ≥0, StronglyMeasurable[ℱ T]
        (fun ω ↦ if epochStartTime a W k ω ≤ T then epochGainVar a W k ω else 0)) ∧
      (∀ T : ℝ≥0, StronglyMeasurable[ℱ T]
        (fun ω ↦ if epochStartTime a W k ω ≤ T then
          epochStateInitPath a (fun s ↦ W s ω) k else 0)) := by
  classical
  intro k
  induction k with
  | zero =>
      refine ⟨fun _ ↦ by simp [epochStartTime_def], fun _ ↦ ?_, fun _ ↦ ?_⟩
      · simp only [epochGainVar_def, epochGainPath_zero, ite_self]
        exact (stronglyMeasurable_zero : StronglyMeasurable[ℱ _] (fun _ : Ω ↦ (0 : ℝ)))
      · simp only [epochStateInitPath_zero, ite_self]
        exact (stronglyMeasurable_zero : StronglyMeasurable[ℱ _] (fun _ : Ω ↦ (0 : ℝ)))
  | succ m ih =>
      obtain ⟨hτm, hgm, hym⟩ := ih
      have hbranch_sm (T : ℝ≥0) {d : Ω → ℝ≥0} (hd : Measurable[ℱ T] d) :
          StronglyMeasurable[ℱ T]
            (fun ω ↦ linSol
              (a - 2 * (if epochStartTime a W m ω ≤ T then epochGainVar a W m ω else 0))
              (if epochStartTime a W m ω ≤ T then epochStateInitPath a (fun s ↦ W s ω) m else 0)
              (fun s ↦
                W (min ((min (epochStartTime a W m ω) (T : WithTop ℝ≥0)).untopD T + s) T) ω -
                W ((min (epochStartTime a W m ω) (T : WithTop ℝ≥0)).untopD T) ω)
              (d ω)) :=
        stronglyMeasurable_branch_at_time hW_adp hW_cont hτm (hgm T) (hym T) hd
      have hbranch_agree (T : ℝ≥0) {ω : Ω} (hω : epochStartTime a W m ω ≤ (T : WithTop ℝ≥0))
          {s : ℝ≥0} (hs : s ≤ T - (min (epochStartTime a W m ω) (T : WithTop ℝ≥0)).untopD T) :
          linSol
            (a - 2 * (if epochStartTime a W m ω ≤ T then epochGainVar a W m ω else 0))
            (if epochStartTime a W m ω ≤ T then epochStateInitPath a (fun r ↦ W r ω) m else 0)
            (fun r ↦
              W (min ((min (epochStartTime a W m ω) (T : WithTop ℝ≥0)).untopD T + r) T) ω -
              W ((min (epochStartTime a W m ω) (T : WithTop ℝ≥0)).untopD T) ω) s =
            epochBranchPath a (fun r ↦ W r ω) m s := by
        obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hω)
        have huT : u ≤ T := WithTop.coe_le_coe.mp (hu ▸ hω)
        have hmin_eq : (min (epochStartTime a W m ω) (T : WithTop ℝ≥0)).untopD T = u := by
          rw [← hu, min_eq_left (WithTop.coe_le_coe.mpr huT), WithTop.untopD_coe]
        have hu_untop : (epochStatePath a (fun r ↦ W r ω) m).start.untopD 0 = u := by
          rw [← epochStartPath_def]; change (epochStartTime a W m ω).untopD 0 = u
          rw [← hu, WithTop.untopD_coe]
        rw [hmin_eq] at hs ⊢
        have hus_le : u + s ≤ T := (add_le_add_right hs u).trans_eq (add_tsub_cancel_of_le huT)
        simp only [ite_eq_left hω, epochBranchPath_def, epochStepBranch_def, epochGainVar_def,
          epochGainPath_def, epochStateInitPath_def]
        refine linSol_congr_on_nn (fun r hr ↦ ?_)
        rw [min_eq_left ((add_le_add_right hr u).trans hus_le), hu_untop]
      have hτ_st : IsStoppingTime ℱ (epochStartTime a W (m + 1)) := by
        intro T
        let uT (ω : Ω) : ℝ≥0 := (min (epochStartTime a W m ω) (T : WithTop ℝ≥0)).untopD T
        let Z : ℝ≥0 → Ω → ℝ := fun r ω ↦
          linSol
            (a - 2 * (if epochStartTime a W m ω ≤ T then epochGainVar a W m ω else 0))
            (if epochStartTime a W m ω ≤ T then epochStateInitPath a (fun s ↦ W s ω) m else 0)
            (fun s ↦ W (min (uT ω + s) T) ω - W (uT ω) ω)
            (min r (T - uT ω))
        have hZ_cont (ω : Ω) : Continuous (fun r ↦ Z r ω) := by
          have hW_arg : Continuous fun s : ℝ≥0 ↦ min (uT ω + s) T :=
            ((continuous_const (y := uT ω)).add continuous_id').min continuous_const
          refine (continuous_linSol _ _ ?_).comp (continuous_id'.min continuous_const)
          exact ((hW_cont ω).comp hW_arg).sub continuous_const
        have hZ_meas (r : ℝ≥0) : StronglyMeasurable[ℱ T] (Z r) :=
          hbranch_sm T (measurable_const.min (measurable_const.sub (measurable_untopD_min hτm T)))
        have hZ_hit : MeasurableSet[ℱ T] {ω | hittingAfter Z {x : ℝ | (2 : ℝ) ^ m ≤ |x|} 0 ω ≤
            (T : WithTop ℝ≥0)} := by
          let 𝒢 : Filtration ℝ≥0 mΩ :=
            { seq := fun _ ↦ ℱ T, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ ℱ.le T }
          have hZ_adp_G : Adapted 𝒢 Z := fun r ↦ (hZ_meas r).measurable
          have hs_cl : IsClosed {x : ℝ | (2 : ℝ) ^ m ≤ |x|} := isClosed_Ici.preimage continuous_abs
          exact (hZ_adp_G.isStoppingTime_hittingAfter_of_isClosed hZ_cont hs_cl 0) T
        have heq_set : {ω | epochStartTime a W (m + 1) ω ≤ (T : WithTop ℝ≥0)} =
            {ω | epochStartTime a W m ω ≤ (T : WithTop ℝ≥0)} ∩
              {ω | hittingAfter Z {x : ℝ | (2 : ℝ) ^ m ≤ |x|} 0 ω ≤ (T : WithTop ℝ≥0)} := by
          ext ω
          rw [mem_ofPred_eq, mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq]
          constructor
          · intro hω1
            have hωm : epochStartTime a W m ω ≤ (T : WithTop ℝ≥0) :=
              (epochStartTime_mono a W ω (Nat.le_succ m)).trans hω1
            refine ⟨hωm, ?_⟩
            have hfin1 : epochStartTime a W (m + 1) ω < ⊤ := hω1.trans_lt (WithTop.coe_lt_top T)
            obtain ⟨_, u, d, hu, hv, _, hexit, _, _⟩ :=
              epochStartPath_strict_step a (hW_cont ω) hfin1
            have huT : u ≤ T := WithTop.coe_le_coe.mp (hu ▸ hωm)
            have hudT : u + d ≤ T := WithTop.coe_le_coe.mp (hv ▸ hω1)
            have hmin_eq : uT ω = u := by
              dsimp only [uT]; rw [show epochStartTime a W m ω = u from hu,
                min_eq_left (WithTop.coe_le_coe.mpr huT), WithTop.untopD_coe]
            have hd_le_sub : d ≤ T - uT ω := by rw [hmin_eq]; exact le_tsub_of_add_le_left hudT
            have hZd : Z d ω = epochBranchPath a (fun s ↦ W s ω) m d := by
              dsimp only [Z]; rw [min_eq_left hd_le_sub]; exact hbranch_agree T hωm hd_le_sub
            refine (hittingAfter_le_of_mem zero_le ?_).trans
              (WithTop.coe_le_coe.mpr (le_add_self.trans hudT))
            rw [mem_ofPred_eq, hZd, hexit]
          · rintro ⟨hωm, hZ_le⟩
            obtain ⟨u, hu⟩ :=
              WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hωm)
            have huT : u ≤ T := WithTop.coe_le_coe.mp (hu ▸ hωm)
            have hmin_eq : uT ω = u := by
              dsimp only [uT]; rw [← hu, min_eq_left (WithTop.coe_le_coe.mpr huT),
                WithTop.untopD_coe]
            obtain ⟨r, ⟨_, hrT⟩, hr_mem⟩ :=
              ((isClosed_Ici.preimage continuous_abs).hittingAfter_le_iff (hZ_cont ω)).mp hZ_le
            let d0 := min r (T - u)
            have hd0_le : d0 ≤ T - uT ω := by rw [hmin_eq]; exact min_le_right _ _
            have hZd0 : Z d0 ω = Z r ω := by
              dsimp only [Z, d0]; rw [hmin_eq]
              rcases le_total r (T - u) with hrt | htr
              · rw [min_eq_left hrt, min_eq_left hrt]
              · rw [min_eq_right htr, min_eq_left le_rfl]
            have hbr_mem :
                epochBranchPath a (fun s ↦ W s ω) m d0 ∈ {x : ℝ | (2 : ℝ) ^ m ≤ |x|} := by
              have hagr := hbranch_agree T hωm hd0_le
              have hZ_d0_eq : Z d0 ω = linSol
                  (a - 2 * (if epochStartTime a W m ω ≤ T then epochGainVar a W m ω else 0))
                  (if epochStartTime a W m ω ≤ T then epochStateInitPath a (fun r ↦ W r ω) m else 0)
                  (fun r ↦
                    W (min ((min (epochStartTime a W m ω) (T : WithTop ℝ≥0)).untopD T + r) T) ω -
                    W ((min (epochStartTime a W m ω) (T : WithTop ℝ≥0)).untopD T) ω) d0 := by
                dsimp only [Z]; rw [min_eq_left hd0_le]
              rw [← hagr, ← hZ_d0_eq, hZd0]; exact hr_mem
            have hhit_le : hittingAfter (fun s (_ : Unit) ↦
                  epochBranchPath a (fun r ↦ W r ω) m s)
                {x : ℝ | (2 : ℝ) ^ m ≤ |x|} 0 () ≤ (d0 : WithTop ℝ≥0) :=
              hittingAfter_le_of_mem zero_le hbr_mem
            obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp
              (ne_top_of_le_ne_top WithTop.coe_ne_top hhit_le)
            have hd_le : d ≤ d0 := WithTop.coe_le_coe.mp (hd ▸ hhit_le)
            have hstep_eq : epochStartTime a W (m + 1) ω = ((u + d : ℝ≥0) : WithTop ℝ≥0) := by
              rw [epochStartTime_def, epochStartPath_def, epochStatePath_succ_def, epochStep_def]
              have hm_eq : (epochStatePath a (fun r ↦ W r ω) m).start = (u : WithTop ℝ≥0) :=
                hu.symm
              simp only [hm_eq]
              change (match hittingAfter (fun r (_ : Unit) ↦
                  epochBranchPath a (fun s ↦ W s ω) m r)
                  {x : ℝ | (2 : ℝ) ^ m ≤ |x|} 0 () with
                | ⊤ => (⟨⊤, 0, 0⟩ : EpochState)
                | some d => ⟨((u + d : ℝ≥0) : WithTop ℝ≥0), _, _⟩).start = _
              rw [← hd]
            rw [hstep_eq, WithTop.coe_le_coe]
            exact (add_le_add_right (hd_le.trans (min_le_right _ _)) u).trans_eq
              (add_tsub_cancel_of_le huT)
        rw [heq_set]; exact (hτm T).inter hZ_hit
      refine ⟨hτ_st, fun T ↦ ?_, fun T ↦ ?_⟩
      · cases m with
        | zero =>
            simp only [epochGainVar_def, Nat.zero_add, epochGainPath_one, ite_self]
            exact (stronglyMeasurable_zero : StronglyMeasurable[ℱ T] (fun _ : Ω ↦ (0 : ℝ)))
        | succ n =>
            let hm1_set : Set Ω := {ω | epochStartTime a W (n + 2) ω ≤ T}
            have hm1_meas : MeasurableSet[ℱ T] hm1_set := hτ_st T
            have hdiff_meas : Measurable[ℱ T]
                (fun ω ↦
                  (((min (epochStartTime a W (n + 2) ω) (T : WithTop ℝ≥0)).untopD T : ℝ≥0) : ℝ) -
                  (((min (epochStartTime a W (n + 1) ω) (T : WithTop ℝ≥0)).untopD T : ℝ≥0) : ℝ)) :=
              (NNReal.continuous_coe.measurable.comp (measurable_untopD_min hτ_st T)).sub
                (NNReal.continuous_coe.measurable.comp (measurable_untopD_min hτm T))
            have hsm_all : StronglyMeasurable[ℱ T] (fun ω ↦
                C0 * Real.log 2 /
                  ((((min (epochStartTime a W (n + 2) ω) (T : WithTop ℝ≥0)).untopD T : ℝ≥0) : ℝ) -
                    (((min (epochStartTime a W (n + 1) ω) (T : WithTop ℝ≥0)).untopD T : ℝ≥0) :
                      ℝ)) +
                  C1 * (if epochStartTime a W (n + 1) ω ≤ T then epochGainVar a W (n + 1) ω
                    else 0)) :=
              (stronglyMeasurable_const.div hdiff_meas.stronglyMeasurable).add
                ((hgm T).const_mul C1)
            have hite : StronglyMeasurable[ℱ T] (fun ω ↦
                if epochStartTime a W (n + 2) ω ≤ T then
                  C0 * Real.log 2 /
                    ((((min (epochStartTime a W (n + 2) ω) (T : WithTop ℝ≥0)).untopD T : ℝ≥0) :
                      ℝ) -
                      (((min (epochStartTime a W (n + 1) ω) (T : WithTop ℝ≥0)).untopD T : ℝ≥0) :
                        ℝ)) +
                    C1 * (if epochStartTime a W (n + 1) ω ≤ T then epochGainVar a W (n + 1) ω
                      else 0)
                else 0) :=
              hsm_all.ite hm1_meas
                (stronglyMeasurable_zero : StronglyMeasurable[ℱ T] (fun _ : Ω ↦ (0 : ℝ)))
            convert hite using 1; ext ω
            by_cases hω : epochStartTime a W (n + 2) ω ≤ (T : WithTop ℝ≥0)
            · have hω1 : epochStartTime a W (n + 1) ω ≤ (T : WithTop ℝ≥0) :=
                (epochStartTime_mono a W ω (Nat.le_succ _)).trans hω
              have hfin2 : epochStartTime a W (n + 2) ω < ⊤ := hω.trans_lt (WithTop.coe_lt_top T)
              obtain ⟨_, u, d, hu, hv, _, _⟩ := epochStartPath_strict_step a (hW_cont ω) hfin2
              have huT : u ≤ T := WithTop.coe_le_coe.mp (hu ▸ hω1)
              have hudT : u + d ≤ T := WithTop.coe_le_coe.mp (hv ▸ hω)
              have hmin1 : (min (epochStartTime a W (n + 1) ω) (T : WithTop ℝ≥0)).untopD T = u := by
                rw [show epochStartTime a W (n + 1) ω = u from hu,
                  min_eq_left (WithTop.coe_le_coe.mpr huT), WithTop.untopD_coe]
              have hmin2 :
                  (min (epochStartTime a W (n + 2) ω) (T : WithTop ℝ≥0)).untopD T = u + d := by
                rw [show epochStartTime a W (n + 2) ω = ((u + d : ℝ≥0) : WithTop ℝ≥0) from hv,
                  min_eq_left (WithTop.coe_le_coe.mpr hudT), WithTop.untopD_coe]
              have hu_untop : (epochStartTime a W (n + 1) ω).untopD 0 = u := by
                rw [show epochStartTime a W (n + 1) ω = u from hu, WithTop.untopD_coe]
              have hv_untop : (epochStartTime a W (n + 2) ω).untopD 0 = u + d := by
                rw [show epochStartTime a W (n + 2) ω = ((u + d : ℝ≥0) : WithTop ℝ≥0) from hv,
                  WithTop.untopD_coe]
              rw [ite_eq_left hω, ite_eq_left hω, ite_eq_left hω1,
                hmin1, hmin2, epochGainVar_def,
                epochGainPath_succ_eq a (hW_cont ω) (Nat.le_add_left 1 n) hfin2]
              change C0 * Real.log 2 /
                ((((epochStartTime a W (n + 2) ω).untopD 0 : ℝ≥0) : ℝ) -
                  (((epochStartTime a W (n + 1) ω).untopD 0 : ℝ≥0) : ℝ)) +
                C1 * epochGainVar a W (n + 1) ω = _
              rw [hu_untop, hv_untop]
            · simp only [show epochStartTime a W (n + 1 + 1) ω = epochStartTime a W (n + 2) ω
                from rfl, ite_eq_right hω]
      · let hm1_set : Set Ω := {ω | epochStartTime a W (m + 1) ω ≤ T}
        have hm1_meas : MeasurableSet[ℱ T] hm1_set := hτ_st T
        let dT : Ω → ℝ≥0 := fun ω ↦
          (min (epochStartTime a W (m + 1) ω) (T : WithTop ℝ≥0)).untopD T -
            (min (epochStartTime a W m ω) (T : WithTop ℝ≥0)).untopD T
        have hdT_meas : Measurable[ℱ T] dT :=
          (measurable_untopD_min hτ_st T).sub (measurable_untopD_min hτm T)
        have hite : StronglyMeasurable[ℱ T] (fun ω ↦
            if epochStartTime a W (m + 1) ω ≤ T then
              linSol
                (a - 2 * (if epochStartTime a W m ω ≤ T then epochGainVar a W m ω else 0))
                (if epochStartTime a W m ω ≤ T then epochStateInitPath a (fun s ↦ W s ω) m
                  else 0)
                (fun s ↦
                  W (min ((min (epochStartTime a W m ω) (T : WithTop ℝ≥0)).untopD T + s) T) ω -
                  W ((min (epochStartTime a W m ω) (T : WithTop ℝ≥0)).untopD T) ω)
                (dT ω)
            else 0) :=
          (hbranch_sm T hdT_meas).ite hm1_meas
            (stronglyMeasurable_zero : StronglyMeasurable[ℱ T] (fun _ : Ω ↦ (0 : ℝ)))
        convert hite using 1; ext ω
        by_cases hω : epochStartTime a W (m + 1) ω ≤ (T : WithTop ℝ≥0)
        · have hωm : epochStartTime a W m ω ≤ (T : WithTop ℝ≥0) :=
            (epochStartTime_mono a W ω (Nat.le_succ _)).trans hω
          have hfin1 : epochStartTime a W (m + 1) ω < ⊤ := hω.trans_lt (WithTop.coe_lt_top T)
          obtain ⟨_, u, d, hu, hv, _, _, hinit, _⟩ :=
            epochStartPath_strict_step a (hW_cont ω) hfin1
          have huT : u ≤ T := WithTop.coe_le_coe.mp (hu ▸ hωm)
          have hudT : u + d ≤ T := WithTop.coe_le_coe.mp (hv ▸ hω)
          have hmin1 : (min (epochStartTime a W m ω) (T : WithTop ℝ≥0)).untopD T = u := by
            rw [show epochStartTime a W m ω = u from hu,
              min_eq_left (WithTop.coe_le_coe.mpr huT), WithTop.untopD_coe]
          have hmin2 : (min (epochStartTime a W (m + 1) ω) (T : WithTop ℝ≥0)).untopD T = u + d := by
            rw [show epochStartTime a W (m + 1) ω = ((u + d : ℝ≥0) : WithTop ℝ≥0) from hv,
              min_eq_left (WithTop.coe_le_coe.mpr hudT), WithTop.untopD_coe]
          have hdT_eq : dT ω = d := by dsimp only [dT]; rw [hmin1, hmin2, add_tsub_cancel_left]
          have hd_le_sub : d ≤ T - (min (epochStartTime a W m ω) (T : WithTop ℝ≥0)).untopD T := by
            rw [hmin1]; exact le_tsub_of_add_le_left hudT
          rw [ite_eq_left hω, ite_eq_left hω, hdT_eq, hbranch_agree T hωm hd_le_sub, hinit]
        · simp only [ite_eq_right hω]

/-- Every pathwise epoch start time `epochStartTime a W k` (`k : ℕ`) is an `ℱ`-stopping time on
any raw filtration `(ℱ, W)` with everywhere continuous paths. -/
theorem isStoppingTime_epochStartTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (a : ℝ) (k : ℕ) :
    IsStoppingTime ℱ (epochStartTime a W k) :=
  (epochStartTime_and_gain_props hW_adp hW_cont a k).1

/-- Every truncated epoch time `(epochTime T a W ν · : Ω → WithTop ℝ≥0)` is an `ℱ`-stopping time
bounded by `T`. -/
theorem isStoppingTime_epochTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (a : ℝ) (ν : ℕ) :
    IsStoppingTime ℱ (fun ω ↦ (epochTime T a W ν ω : WithTop ℝ≥0)) := by
  have heq : (fun ω ↦ (epochTime T a W ν ω : WithTop ℝ≥0)) =
      fun ω ↦ min (epochStartTime a W (ν + 1) ω) (T : WithTop ℝ≥0) := by
    ext ω; exact coe_epochTime_eq_min T a W ν ω
  rw [heq]
  exact (isStoppingTime_epochStartTime hW_adp hW_cont a (ν + 1)).min_const T

/-- On `{epochStartTime a W k ≤ T}`, the adaptive gain `epochGainVar a W k` is `ℱ T`-strongly
measurable. -/
theorem stronglyMeasurable_epochGainVar_ite_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (a : ℝ) (k : ℕ) (T : ℝ≥0) :
    StronglyMeasurable[ℱ T]
      (fun ω ↦ if epochStartTime a W k ω ≤ T then epochGainVar a W k ω else 0) :=
  (epochStartTime_and_gain_props hW_adp hW_cont a k).2.1 T

/-- On `{epochStartTime a W k ≤ T}`, the epoch initial state `epochStateInitPath a (W · ω) k` is
`ℱ T`-strongly measurable. -/
theorem stronglyMeasurable_epochStateInit_ite_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (a : ℝ) (k : ℕ) (T : ℝ≥0) :
    StronglyMeasurable[ℱ T]
      (fun ω ↦ if epochStartTime a W k ω ≤ T then
        epochStateInitPath a (fun s ↦ W s ω) k else 0) :=
  (epochStartTime_and_gain_props hW_adp hW_cont a k).2.2 T

/-- Event `epochOccurs T a W k` belongs to `ℱ T`. -/
theorem measurableSet_epochOccurs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (a : ℝ) (k : ℕ) :
    MeasurableSet[ℱ T] (epochOccurs T a W k) :=
  (isStoppingTime_epochStartTime hW_adp hW_cont a k).measurableSet_lt T

/-- The epoch gain `epochGainVar a W k` is measurable with respect to the stopping-time
$\sigma$-algebra `(isStoppingTime_epochStartTime hW_adp hW_cont a k).measurableSpace`. -/
theorem measurable_epochGainVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (a : ℝ) (k : ℕ) :
    Measurable[(isStoppingTime_epochStartTime hW_adp hW_cont a k).measurableSpace]
      (epochGainVar a W k) := by
  classical
  have hτ := isStoppingTime_epochStartTime hW_adp hW_cont a k
  intro s hs
  rw [hτ.measurableSet]
  refine ⟨?_, fun T ↦ ?_⟩
  · have hcov : epochGainVar a W k ⁻¹' s =
        (⋃ n : ℕ, (epochGainVar a W k ⁻¹' s ∩
          {ω | epochStartTime a W k ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)})) ∪
          (epochGainVar a W k ⁻¹' s ∩ {ω | epochStartTime a W k ω = ⊤}) := by
      ext ω
      simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      cases h : epochStartTime a W k ω with
      | top => simp
      | coe u =>
          obtain ⟨n, hn⟩ := exists_nat_ge u
          simp only [WithTop.coe_le_coe, WithTop.coe_ne_top, and_false, or_false]
          exact ⟨fun hs ↦ ⟨n, hs, hn⟩, fun ⟨_, hs, _⟩ ↦ hs⟩
    rw [hcov]
    refine .union (.iUnion fun n ↦ ?_) ?_
    · have hsub : epochGainVar a W k ⁻¹' s ∩
          {ω | epochStartTime a W k ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} =
          ((fun ω ↦ if epochStartTime a W k ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) then
            epochGainVar a W k ω else 0) ⁻¹' s) ∩
            {ω | epochStartTime a W k ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
        ext ω
        by_cases h : epochStartTime a W k ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)
        · simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, ite_eq_left h]
        · simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, h, and_false]
      rw [hsub]
      exact le_iSup ℱ (n : ℝ≥0) _ (((stronglyMeasurable_epochGainVar_ite_le hW_adp hW_cont a k
        n).measurable hs).inter (hτ n))
    · have hgain_top : ∀ {ω}, epochStartTime a W k ω = ⊤ → epochGainVar a W k ω = 0 := by
        intro ω htop
        cases k with
        | zero => simp [epochGainVar_def, epochGainPath_zero]
        | succ m =>
            rw [epochGainVar_def, epochGainPath_def]
            change (epochStatePath a (fun s ↦ W s ω) (m + 1)).start = ⊤ at htop
            simp only [epochStatePath_succ_def, epochStep_def] at htop ⊢
            cases hm : (epochStatePath a (fun s ↦ W s ω) m).start with
            | top => simp
            | coe u =>
                simp only [hm] at htop
                cases hh : hittingAfter
                    (fun r (_ : Unit) ↦
                      epochStepBranch a (fun s ↦ W s ω) (epochStatePath a (fun s ↦ W s ω) m) r)
                    {x : ℝ | (2 : ℝ) ^ m ≤ |x|} 0 () with
                | top => simp
                | coe d =>
                    simp only [hh] at htop
                    exact absurd htop WithTop.coe_ne_top
      have htop_eq : epochGainVar a W k ⁻¹' s ∩ {ω | epochStartTime a W k ω = ⊤} =
          if (0 : ℝ) ∈ s then {ω | epochStartTime a W k ω = ⊤} else ∅ := by
        ext ω
        split_ifs with h0
        · simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, and_iff_right_iff_imp]
          intro htop; exact (hgain_top htop).symm ▸ h0
        · simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false,
            not_and]
          intro hs' htop; exact h0 (hgain_top htop ▸ hs')
      rw [htop_eq]
      split_ifs
      · exact hτ.measurableSet_eq_top'
      · exact @MeasurableSet.empty _ (⨆ t, ℱ t)
  · have hsub : epochGainVar a W k ⁻¹' s ∩ {ω | epochStartTime a W k ω ≤ (T : WithTop ℝ≥0)} =
        ((fun ω ↦ if epochStartTime a W k ω ≤ (T : WithTop ℝ≥0) then
          epochGainVar a W k ω else 0) ⁻¹' s) ∩
          {ω | epochStartTime a W k ω ≤ (T : WithTop ℝ≥0)} := by
      ext ω
      by_cases h : epochStartTime a W k ω ≤ (T : WithTop ℝ≥0)
      · simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, ite_eq_left h]
      · simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, h, and_false]
    rw [hsub]
    exact ((stronglyMeasurable_epochGainVar_ite_le hW_adp hW_cont a k T).measurable hs).inter
      (hτ T)

/-- Strong measurability of `epochPrevGainVar a W k` at
`(isStoppingTime_epochStartTime hW_adp hW_cont a k).measurableSpace`
(used for $a_{\nu-1} \in \mathcal{F}_{t_{\nu-1}} \subseteq \mathcal{F}_{t_\nu}$). -/
theorem measurable_epochPrevGainVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (a : ℝ) (k : ℕ) :
    Measurable[(isStoppingTime_epochStartTime hW_adp hW_cont a k).measurableSpace]
      (epochPrevGainVar a W k) := by
  cases k with
  | zero => exact measurable_const
  | succ m =>
      refine (measurable_epochGainVar hW_adp hW_cont a m).mono ?_ le_rfl
      exact IsStoppingTime.measurableSpace_mono
        (isStoppingTime_epochStartTime hW_adp hW_cont a m)
        (isStoppingTime_epochStartTime hW_adp hW_cont a (m + 1))
        fun ω ↦ epochStartTime_mono a W ω (Nat.le_succ m)

end EpochStoppingTimes

/-! ### 2. Admissibility of the Adaptive Star Control `(starStateProcess, starCtrlProcess)` -/

section Admissibility

private lemma eq_starEpochIndex_of_mem {a : ℝ} {w : ℝ≥0 → ℝ} (hw : Continuous w) {t : ℝ≥0}
    {m : ℕ} (hm : epochStartPath a w m ≤ (t : WithTop ℝ≥0) ∧
      (t : WithTop ℝ≥0) < epochStartPath a w (m + 1)) :
    m = starEpochIndex a w t :=
  (starEpochIndex_eq_of_mem hw hm.1 hm.2).symm

private lemma stronglyMeasurable_of_epoch_terms {α : Type*} {mα : MeasurableSpace α}
    {a : ℝ} {W : ℝ≥0 → α → ℝ} {time : ℝ≥0} (f : ℕ → α → ℝ) (g : α → ℝ)
    (hterm_sm : ∀ k : ℕ, StronglyMeasurable[mα] (fun x ↦
      if epochStartTime a W k x ≤ (time : WithTop ℝ≥0) ∧
          (time : WithTop ℝ≥0) < epochStartTime a W (k + 1) x then f k x else 0))
    (hW_cont : ∀ x, Continuous (fun t ↦ W t x))
    (hmatch : ∀ x, f (starEpochIndex a (fun s ↦ W s x) time) x = g x) :
    StronglyMeasurable[mα] g := by
  let term (k : ℕ) (x : α) : ℝ :=
    if epochStartTime a W k x ≤ (time : WithTop ℝ≥0) ∧
        (time : WithTop ℝ≥0) < epochStartTime a W (k + 1) x then f k x else 0
  have hlim (x : α) : Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1), term k x) atTop (𝓝 (g x)) := by
    obtain ⟨hle0, hlt0⟩ := starEpochIndex_spec a (hW_cont x) time
    let k₀ := starEpochIndex a (fun s ↦ W s x) time
    rw [tendsto_atTop']
    intro s hs
    refine ⟨k₀, fun N hN ↦ ?_⟩
    have hsum_eq : ∑ k ∈ Finset.range (N + 1), term k x = g x := by
      rw [Finset.sum_eq_single k₀]
      · dsimp only [term]; rw [ite_eq_left ⟨hle0, hlt0⟩, hmatch x]
      · intro m _ hne
        dsimp only [term]
        by_cases hcond : epochStartTime a W m x ≤ (time : WithTop ℝ≥0) ∧
            (time : WithTop ℝ≥0) < epochStartTime a W (m + 1) x
        · exact absurd (eq_starEpochIndex_of_mem (hW_cont x) hcond) hne
        · exact ite_eq_right hcond
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hN)) hnot
    rw [hsum_eq]; exact mem_of_mem_nhds hs
  exact stronglyMeasurable_of_tendsto atTop
    (fun N ↦ Finset.stronglyMeasurable_fun_sum (Finset.range (N + 1)) fun k _ ↦ hterm_sm k)
    (tendsto_pi_nhds.mpr hlim)

private lemma stronglyAdapted_branch_eval {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (a : ℝ) (T : ℝ≥0) (k : ℕ) :
    StronglyMeasurable[ℱ T]
      (fun ω ↦ if epochStartTime a W k ω ≤ (T : WithTop ℝ≥0) then
        epochBranchPath a (fun s ↦ W s ω) k (T - (epochStartTime a W k ω).untopD 0) else 0) := by
  classical
  let uT (ω : Ω) : ℝ≥0 := (min (epochStartTime a W k ω) (T : WithTop ℝ≥0)).untopD T
  let dT (ω : Ω) : ℝ≥0 := T - uT ω
  have hdT_meas : Measurable[ℱ T] dT :=
    measurable_const.sub
      (measurable_untopD_min (isStoppingTime_epochStartTime hW_adp hW_cont a k) T)
  have hsm := stronglyMeasurable_branch_at_time hW_adp hW_cont
    (isStoppingTime_epochStartTime hW_adp hW_cont a k)
    (stronglyMeasurable_epochGainVar_ite_le hW_adp hW_cont a k T)
    (stronglyMeasurable_epochStateInit_ite_le hW_adp hW_cont a k T) hdT_meas (a := a)
  have hset : MeasurableSet[ℱ T] {ω | epochStartTime a W k ω ≤ (T : WithTop ℝ≥0)} :=
    isStoppingTime_epochStartTime hW_adp hW_cont a k T
  have hite : StronglyMeasurable[ℱ T] (fun ω ↦
      if epochStartTime a W k ω ≤ (T : WithTop ℝ≥0) then
        linSol
          (a - 2 * (if epochStartTime a W k ω ≤ T then epochGainVar a W k ω else 0))
          (if epochStartTime a W k ω ≤ T then epochStateInitPath a (fun s ↦ W s ω) k else 0)
          (fun s ↦ W (min (uT ω + s) T) ω - W (uT ω) ω) (dT ω)
      else 0) :=
    hsm.ite hset (stronglyMeasurable_zero : StronglyMeasurable[ℱ T] (fun _ : Ω ↦ (0 : ℝ)))
  convert hite using 1
  ext ω
  by_cases hω : epochStartTime a W k ω ≤ (T : WithTop ℝ≥0)
  · obtain ⟨u, hu⟩ :=
      WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hω)
    have huT : u ≤ T := WithTop.coe_le_coe.mp (hu ▸ hω)
    have hmin_eq : uT ω = u := by
      dsimp only [uT]; rw [← hu, min_eq_left (WithTop.coe_le_coe.mpr huT), WithTop.untopD_coe]
    have hu_untop : (epochStartTime a W k ω).untopD 0 = u := by
      rw [← hu, WithTop.untopD_coe]
    have hd_eq : dT ω = T - u := by dsimp only [dT]; rw [hmin_eq]
    rw [ite_eq_left hω, ite_eq_left hω, hu_untop, hd_eq, hmin_eq,
      ite_eq_left hω, ite_eq_left hω]
    simp only [epochBranchPath_def, epochStepBranch_def, epochGainVar_def, epochGainPath_def,
      epochStateInitPath_def]
    have hst_untop : (epochStatePath a (fun s ↦ W s ω) k).start.untopD 0 = u := by
      change (epochStartTime a W k ω).untopD 0 = u; exact hu_untop
    rw [hst_untop]
    refine linSol_congr_on_nn (fun r hr ↦ ?_)
    have hur : u + r ≤ T := (add_le_add_right hr u).trans_eq (add_tsub_cancel_of_le huT)
    rw [min_eq_left hur]
  · simp only [ite_eq_right hω]

/-- `starStateProcess a W` is `ℱ`-strongly adapted when `W` is `ℱ`-adapted and has everywhere
continuous paths. -/
theorem stronglyAdapted_starStateProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (a : ℝ) :
    StronglyAdapted ℱ (starStateProcess a W) := by
  classical
  intro t
  refine stronglyMeasurable_of_epoch_terms (a := a) (W := W) (time := t)
    (fun k ω ↦ epochBranchPath a (fun s ↦ W s ω) k (t - (epochStartTime a W k ω).untopD 0))
    (fun ω ↦ starStateProcess a W t ω) (fun k ↦ ?_) hW_cont (fun ω ↦ ?_)
  · have hlt_set : MeasurableSet[ℱ t] {ω | (t : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω} := by
      have hsub : {ω | (t : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω} =
          {ω | epochStartTime a W (k + 1) ω ≤ (t : WithTop ℝ≥0)}ᶜ := by
        ext ω; exact (not_le (a := epochStartTime a W (k + 1) ω) (b := (t : WithTop ℝ≥0))).symm
      rw [hsub]
      exact (isStoppingTime_epochStartTime hW_adp hW_cont a (k + 1) t).compl
    have hbranch := stronglyAdapted_branch_eval hW_adp hW_cont a t k
    have hprod : StronglyMeasurable[ℱ t] (fun ω ↦
        if (t : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω then
          if epochStartTime a W k ω ≤ (t : WithTop ℝ≥0) then
            epochBranchPath a (fun s ↦ W s ω) k (t - (epochStartTime a W k ω).untopD 0)
          else 0
        else 0) :=
      hbranch.ite hlt_set (stronglyMeasurable_zero : StronglyMeasurable[ℱ t] (fun _ : Ω ↦ (0 : ℝ)))
    convert hprod using 1
    ext ω
    by_cases h1 : epochStartTime a W k ω ≤ (t : WithTop ℝ≥0)
    · by_cases h2 : (t : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2, ite_eq_left h1]
      · rw [ite_eq_right (fun h ↦ h2 h.2), ite_eq_right h2]
    · by_cases h2 : (t : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω
      · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_left h2, ite_eq_right h1]
      · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right h2]
  · rw [starStateProcess_def, starStatePath_def, epochStartTime_def]

/-- `starCtrlProcess a W` is `ℱ`-strongly adapted when `W` is `ℱ`-adapted and has everywhere
continuous paths. -/
theorem stronglyAdapted_starCtrlProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (a : ℝ) :
    StronglyAdapted ℱ (starCtrlProcess a W) := by
  classical
  intro t
  refine stronglyMeasurable_of_epoch_terms (a := a) (W := W) (time := t)
    (fun k ω ↦ -2 * (epochGainVar a W k ω *
      epochBranchPath a (fun s ↦ W s ω) k (t - (epochStartTime a W k ω).untopD 0)))
    (fun ω ↦ starCtrlProcess a W t ω) (fun k ↦ ?_) hW_cont (fun ω ↦ ?_)
  · have hlt_set : MeasurableSet[ℱ t] {ω | (t : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω} := by
      have hsub : {ω | (t : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω} =
          {ω | epochStartTime a W (k + 1) ω ≤ (t : WithTop ℝ≥0)}ᶜ := by
        ext ω; exact (not_le (a := epochStartTime a W (k + 1) ω) (b := (t : WithTop ℝ≥0))).symm
      rw [hsub]
      exact (isStoppingTime_epochStartTime hW_adp hW_cont a (k + 1) t).compl
    have hg := stronglyMeasurable_epochGainVar_ite_le hW_adp hW_cont a k t
    have hb := stronglyAdapted_branch_eval hW_adp hW_cont a t k
    have hprod : StronglyMeasurable[ℱ t] (fun ω ↦
        if (t : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω then
          -2 * ((if epochStartTime a W k ω ≤ (t : WithTop ℝ≥0) then epochGainVar a W k ω else 0) *
            (if epochStartTime a W k ω ≤ (t : WithTop ℝ≥0) then
              epochBranchPath a (fun s ↦ W s ω) k (t - (epochStartTime a W k ω).untopD 0)
            else 0))
        else 0) :=
      ((hg.mul hb).const_mul (-2)).ite hlt_set
        (stronglyMeasurable_zero : StronglyMeasurable[ℱ t] (fun _ : Ω ↦ (0 : ℝ)))
    convert hprod using 1
    ext ω
    by_cases h1 : epochStartTime a W k ω ≤ (t : WithTop ℝ≥0)
    · by_cases h2 : (t : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2, ite_eq_left h1, ite_eq_left h1]
      · rw [ite_eq_right (fun h ↦ h2 h.2), ite_eq_right h2]
    · by_cases h2 : (t : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω
      · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_left h2, ite_eq_right h1, zero_mul, mul_zero]
      · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right h2]
  · rw [starCtrlProcess_def, starCtrlPath_def, starStatePath_def,
      epochGainVar_def, epochStartTime_def, mul_assoc]

private lemma measurableSet_predictable_epochStartTime_le_fst {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (a : ℝ) (k : ℕ) :
    MeasurableSet[ℱ.predictable]
      {p : ℝ≥0 × Ω | epochStartTime a W k p.2 ≤ (p.1 : WithTop ℝ≥0)} := by
  classical
  cases k with
  | zero =>
      have heq : {p : ℝ≥0 × Ω | epochStartTime a W 0 p.2 ≤ (p.1 : WithTop ℝ≥0)} = Set.univ := by
        ext p
        simp only [mem_ofPred_eq, mem_univ, iff_true, epochStartTime_def, epochStartPath_zero]
        exact WithTop.coe_le_coe.mpr zero_le
      rw [heq]; exact MeasurableSet.univ
  | succ m =>
      let target : Set (ℝ≥0 × Ω) :=
        ⋂ n : ℕ, ⋃ q : ℚ,
          Ioi (q.toNNRat : ℝ≥0) ×ˢ
            {ω | (2 : ℝ) ^ m - 1 / ((n : ℝ) + 1) < |starStateProcess a W (q.toNNRat : ℝ≥0) ω|}
      have hmeas : MeasurableSet[ℱ.predictable] target := by
        refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun q ↦ ?_
        have hsm := continuous_abs.comp_stronglyMeasurable
          (stronglyAdapted_starStateProcess hW_adp hW_cont a (q.toNNRat : ℝ≥0))
        exact measurableSet_predictable_Ioi_prod (hsm.measurable measurableSet_Ioi)
      have heq : {p : ℝ≥0 × Ω | epochStartTime a W (m + 1) p.2 ≤ (p.1 : WithTop ℝ≥0)} = target := by
        ext ⟨t, ω⟩
        rw [mem_ofPred_eq, mem_iInter]
        simp only [mem_iUnion, mem_prod, mem_Ioi, mem_ofPred_eq]
        have hcont_abs : Continuous (fun s : ℝ≥0 ↦ |starStateProcess a W s ω|) :=
          (continuous_starStatePath a (hW_cont ω)).abs
        constructor
        · intro hle n
          have hfin : epochStartTime a W (m + 1) ω < ⊤ := hle.trans_lt (WithTop.coe_lt_top t)
          obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
          have hvt : v ≤ t := WithTop.coe_le_coe.mp (hv ▸ hle)
          have hv_pos : 0 < v := by
            by_contra h0
            have hv0 : v = 0 := le_antisymm (not_lt.mp h0) zero_le
            have hpow := abs_epochStateInitPath_succ a (hW_cont ω) (k := m) hfin
            have hq0 : starStateProcess a W 0 ω = 0 := starStatePath_zero a (hW_cont ω)
            rw [← starStatePath_at_epochStart a (hW_cont ω) (hv.symm)] at hpow
            change |starStateProcess a W v ω| = (2 : ℝ) ^ m at hpow
            rw [hv0, hq0, abs_zero] at hpow
            exact absurd hpow (ne_of_lt (by positivity))
          have ht_pos : 0 < t := hv_pos.trans_le hvt
          have hpow : (2 : ℝ) ^ m ≤ |starStateProcess a W v ω| := by
            have h1 := abs_epochStateInitPath_succ a (hW_cont ω) (k := m) hfin
            rw [← starStatePath_at_epochStart a (hW_cont ω) hv.symm] at h1
            exact h1.ge
          have hlt_eps : (2 : ℝ) ^ m - 1 / ((n : ℝ) + 1) < |starStateProcess a W v ω| := by
            linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
          let U : Set ℝ :=
            {x : ℝ | (2 : ℝ) ^ m - 1 / ((n : ℝ) + 1) < |starStateProcess a W x.toNNReal ω|} ∩
              Ioo (0 : ℝ) (t : ℝ)
          have hU_open : IsOpen U :=
            (isOpen_Ioi.preimage (hcont_abs.comp continuous_real_toNNReal)).inter isOpen_Ioo
          have hU_ne : U.Nonempty := by
            rcases lt_or_eq_of_le hvt with hv_lt | hvt_eq
            · refine ⟨(v : ℝ), ?_, ⟨NNReal.coe_pos.mpr hv_pos, NNReal.coe_lt_coe.mpr hv_lt⟩⟩
              simpa [Real.toNNReal_coe] using hlt_eps
            · have hc : Continuous (fun x : ℝ ↦ |starStateProcess a W x.toNNReal ω|) :=
                hcont_abs.comp continuous_real_toNNReal
              have ht_mem : (2 : ℝ) ^ m - 1 / ((n : ℝ) + 1) <
                  |starStateProcess a W (t : ℝ).toNNReal ω| := by
                simpa [Real.toNNReal_coe, ← hvt_eq] using hlt_eps
              have hnhds : U ∈ 𝓝[<] (t : ℝ) :=
                inter_mem
                  (nhdsWithin_le_nhds ((isOpen_Ioi.preimage hc).mem_nhds ht_mem))
                  (Ioo_mem_nhdsLT (NNReal.coe_pos.mpr ht_pos))
              have : (𝓝[<] (t : ℝ)).NeBot :=
                nhdsLT_neBot_of_exists_lt ⟨0, NNReal.coe_pos.mpr ht_pos⟩
              exact Filter.nonempty_of_mem hnhds
          obtain ⟨q0, hq0_mem⟩ := Rat.denseRange_cast.exists_mem_open hU_open hU_ne
          have hq0_nn : (0 : ℚ) ≤ q0 := Rat.cast_nonneg.mp hq0_mem.2.1.le
          have hq0_real : ((q0.toNNRat : ℝ≥0) : ℝ) = (q0 : ℝ) := by
            change ((q0.toNNRat : ℚ) : ℝ) = (q0 : ℝ)
            rw [Rat.coe_toNNRat _ hq0_nn]
          have hq_nnreal : (q0.toNNRat : ℝ≥0) = (q0 : ℝ).toNNReal := by
            ext; rw [hq0_real, Real.coe_toNNReal _ hq0_mem.2.1.le]
          refine ⟨q0, ?_, ?_⟩
          · rw [← NNReal.coe_lt_coe, hq0_real]; exact hq0_mem.2.2
          · rw [hq_nnreal]; exact hq0_mem.1
        · intro hall
          by_contra hlt_top
          have ht_lt : (t : WithTop ℝ≥0) < epochStartTime a W (m + 1) ω := lt_of_not_ge hlt_top
          have hlt_pow : ∀ s ≤ t, |starStateProcess a W s ω| < (2 : ℝ) ^ m := fun s hs ↦
            abs_starStatePath_lt_pow a (hW_cont ω) ((WithTop.coe_le_coe.mpr hs).trans_lt ht_lt)
          have hmax : ∃ s ∈ Icc (0 : ℝ≥0) t, ∀ y ∈ Icc (0 : ℝ≥0) t,
              |starStateProcess a W y ω| ≤ |starStateProcess a W s ω| :=
            isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le⟩ hcont_abs.continuousOn
          obtain ⟨s, hs_mem, hs_max⟩ := hmax
          have hs_lt : |starStateProcess a W s ω| < (2 : ℝ) ^ m := hlt_pow s hs_mem.2
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hs_lt)
          obtain ⟨q, hqt, hq_gt⟩ := hall n
          have hq_le_max : |starStateProcess a W (q.toNNRat : ℝ≥0) ω| ≤
              |starStateProcess a W s ω| :=
            hs_max (q.toNNRat : ℝ≥0) ⟨zero_le, hqt.le⟩
          linarith
      rw [heq]; exact hmeas

private lemma measurable_predictable_ite_epochStartTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (a : ℝ) (j k : ℕ)
    (hjk : j ≤ k) :
    Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
      if epochStartTime a W k p.2 ≤ (p.1 : WithTop ℝ≥0) then
        ((epochStartTime a W j p.2).untopD 0 : ℝ≥0) else 0) := by
  classical
  have hτj := isStoppingTime_epochStartTime hW_adp hW_cont a j
  have hle_k := measurableSet_predictable_epochStartTime_le_fst hW_adp hW_cont a k
  refine measurable_of_Iic fun r ↦ ?_
  let A : Set (ℝ≥0 × Ω) :=
    ((Iic r ×ˢ (univ : Set Ω)) ∩
      {p : ℝ≥0 × Ω | epochStartTime a W k p.2 ≤ (p.1 : WithTop ℝ≥0)}) ∪
    (Ioi r ×ˢ {ω | epochStartTime a W j ω ≤ (r : WithTop ℝ≥0)}) ∪
    {p : ℝ≥0 × Ω | ¬ epochStartTime a W k p.2 ≤ (p.1 : WithTop ℝ≥0)}
  have hA_meas : MeasurableSet[ℱ.predictable] A := by
    have hIic : MeasurableSet[ℱ.predictable] (Iic r ×ˢ (univ : Set Ω)) := by
      rw [show Iic r ×ˢ (univ : Set Ω) = (Ioi r ×ˢ (univ : Set Ω))ᶜ by ext p; simp]
      exact (measurableSet_predictable_Ioi_prod MeasurableSet.univ).compl
    exact ((hIic.inter hle_k).union (measurableSet_predictable_Ioi_prod (hτj r))).union hle_k.compl
  have hpre : (fun p : ℝ≥0 × Ω ↦
      if epochStartTime a W k p.2 ≤ (p.1 : WithTop ℝ≥0) then
        ((epochStartTime a W j p.2).untopD 0 : ℝ≥0) else 0) ⁻¹' Iic r = A := by
    ext ⟨t, ω⟩
    simp only [mem_preimage, mem_Iic, A, mem_union, mem_inter_iff, mem_prod, mem_univ, and_true,
      mem_ofPred_eq, mem_Ioi]
    by_cases htk : epochStartTime a W k ω ≤ (t : WithTop ℝ≥0)
    · have htj : epochStartTime a W j ω ≤ (t : WithTop ℝ≥0) :=
        (epochStartTime_mono a W ω hjk).trans htk
      have hfin : epochStartTime a W j ω < ⊤ := htj.trans_lt (WithTop.coe_lt_top t)
      obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
      rw [ite_eq_left htk]
      have huntop : (epochStartTime a W j ω).untopD 0 = u := by rw [← hu, WithTop.untopD_coe]
      rw [huntop, ← hu, WithTop.coe_le_coe]
      constructor
      · intro hur
        rcases le_or_gt t r with htr | hrt
        · exact Or.inl (Or.inl ⟨htr, htk⟩)
        · exact Or.inl (Or.inr ⟨hrt, hur⟩)
      · rintro ((⟨htr, _⟩ | ⟨_, hur⟩) | hnot)
        · exact (WithTop.coe_le_coe.mp (hu ▸ htj)).trans htr
        · exact hur
        · exact absurd htk hnot
    · rw [ite_eq_right htk]
      exact iff_of_true zero_le (Or.inr htk)
  rw [hpre]; exact hA_meas

private lemma stronglyMeasurable_predictable_ite_epochGainVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (a : ℝ) :
    ∀ k : ℕ, ∀ m : ℕ, m ≤ k → StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
      if epochStartTime a W k p.2 ≤ (p.1 : WithTop ℝ≥0) then epochGainVar a W m p.2 else 0) := by
  classical
  intro k m hmk
  induction m generalizing k with
  | zero =>
      simp only [epochGainVar_def, epochGainPath_zero, ite_self]
      exact stronglyMeasurable_zero
  | succ j ih =>
      cases j with
      | zero =>
          simp only [epochGainVar_def, Nat.zero_add, epochGainPath_one, ite_self]
          exact stronglyMeasurable_zero
      | succ n =>
          have hn1_le : n + 1 ≤ k := by omega
          have hn2_le : n + 2 ≤ k := hmk
          have hle_k := measurableSet_predictable_epochStartTime_le_fst hW_adp hW_cont a k
          have hm1 := NNReal.continuous_coe.measurable.comp
            (measurable_predictable_ite_epochStartTime hW_adp hW_cont a (n + 1) k hn1_le)
          have hm2 := NNReal.continuous_coe.measurable.comp
            (measurable_predictable_ite_epochStartTime hW_adp hW_cont a (n + 2) k hn2_le)
          have hprev := ih (k := k) hn1_le
          have hsm : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
              C0 * Real.log 2 /
                (((if epochStartTime a W k p.2 ≤ (p.1 : WithTop ℝ≥0) then
                    ((epochStartTime a W (n + 2) p.2).untopD 0 : ℝ≥0) else 0 : ℝ≥0) : ℝ) -
                  ((if epochStartTime a W k p.2 ≤ (p.1 : WithTop ℝ≥0) then
                    ((epochStartTime a W (n + 1) p.2).untopD 0 : ℝ≥0) else 0 : ℝ≥0) : ℝ)) +
                C1 * (if epochStartTime a W k p.2 ≤ (p.1 : WithTop ℝ≥0) then
                  epochGainVar a W (n + 1) p.2 else 0)) :=
            (stronglyMeasurable_const.div (hm2.stronglyMeasurable.sub hm1.stronglyMeasurable)).add
              (hprev.const_mul C1)
          have hite : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
              if epochStartTime a W k p.2 ≤ (p.1 : WithTop ℝ≥0) then
                C0 * Real.log 2 /
                  (((if epochStartTime a W k p.2 ≤ (p.1 : WithTop ℝ≥0) then
                      ((epochStartTime a W (n + 2) p.2).untopD 0 : ℝ≥0) else 0 : ℝ≥0) : ℝ) -
                    ((if epochStartTime a W k p.2 ≤ (p.1 : WithTop ℝ≥0) then
                      ((epochStartTime a W (n + 1) p.2).untopD 0 : ℝ≥0) else 0 : ℝ≥0) : ℝ)) +
                  C1 * (if epochStartTime a W k p.2 ≤ (p.1 : WithTop ℝ≥0) then
                    epochGainVar a W (n + 1) p.2 else 0)
              else 0) :=
            hsm.ite hle_k stronglyMeasurable_zero
          convert hite using 1
          ext ⟨t, ω⟩
          by_cases htk : epochStartTime a W k ω ≤ (t : WithTop ℝ≥0)
          · have hfin2 : epochStartTime a W (n + 2) ω < ⊤ :=
              ((epochStartTime_mono a W ω hmk).trans htk).trans_lt (WithTop.coe_lt_top t)
            rw [ite_eq_left htk, ite_eq_left htk, ite_eq_left htk, ite_eq_left htk,
              ite_eq_left htk, epochGainVar_def,
              epochGainPath_succ_eq a (hW_cont ω) (Nat.le_add_left 1 n) hfin2]
            rfl
          · simp only [ite_eq_right htk]

/-- `starCtrlProcess a W` is literally `ℱ`-strongly predictable whenever `W` is `ℱ`-adapted with
everywhere continuous paths. -/
theorem isStronglyPredictable_starCtrlProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (a : ℝ) :
    IsStronglyPredictable ℱ (starCtrlProcess a W) := by
  classical
  have hq_pred : IsStronglyPredictable ℱ (starStateProcess a W) :=
    (stronglyAdapted_starStateProcess hW_adp hW_cont a).isStronglyPredictable_of_continuous
      (fun ω ↦ continuous_starStatePath a (hW_cont ω))
  let term (k : ℕ) (p : ℝ≥0 × Ω) : ℝ :=
    if epochStartTime a W k p.2 ≤ (p.1 : WithTop ℝ≥0) ∧
        (p.1 : WithTop ℝ≥0) < epochStartTime a W (k + 1) p.2 then
      -2 * ((if epochStartTime a W k p.2 ≤ (p.1 : WithTop ℝ≥0) then epochGainVar a W k p.2 else 0) *
        Function.uncurry (starStateProcess a W) p)
    else 0
  have hterm_sm (k : ℕ) : StronglyMeasurable[ℱ.predictable] (term k) := by
    have hlt_k1 : MeasurableSet[ℱ.predictable]
        {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) < epochStartTime a W (k + 1) p.2} := by
      have hsub : {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) < epochStartTime a W (k + 1) p.2} =
          {p : ℝ≥0 × Ω | epochStartTime a W (k + 1) p.2 ≤ (p.1 : WithTop ℝ≥0)}ᶜ := by
        ext p; exact (not_le (a := epochStartTime a W (k + 1) p.2) (b := (p.1 : WithTop ℝ≥0))).symm
      rw [hsub]
      exact (measurableSet_predictable_epochStartTime_le_fst hW_adp hW_cont a (k + 1)).compl
    have hge_k := measurableSet_predictable_epochStartTime_le_fst hW_adp hW_cont a k
    have hg := stronglyMeasurable_predictable_ite_epochGainVar hW_adp hW_cont a k k le_rfl
    exact (((hg.mul hq_pred).const_mul (-2)).ite (hge_k.inter hlt_k1) stronglyMeasurable_zero)
  have hlim (p : ℝ≥0 × Ω) : Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1), term k p) atTop
      (𝓝 (Function.uncurry (starCtrlProcess a W) p)) := by
    obtain ⟨t, ω⟩ := p
    obtain ⟨hle0, hlt0⟩ := starEpochIndex_spec a (hW_cont ω) t
    let k₀ := starEpochIndex a (fun s ↦ W s ω) t
    rw [tendsto_atTop']
    intro s hs
    refine ⟨k₀, fun N hN ↦ ?_⟩
    have hsum_eq : ∑ k ∈ Finset.range (N + 1), term k (t, ω) =
        Function.uncurry (starCtrlProcess a W) (t, ω) := by
      rw [Finset.sum_eq_single k₀]
      · dsimp only [term, Function.uncurry]
        have hle0' : epochStartTime a W k₀ ω ≤ (t : WithTop ℝ≥0) := hle0
        have hlt0' : (t : WithTop ℝ≥0) < epochStartTime a W (k₀ + 1) ω := hlt0
        rw [ite_eq_left ⟨hle0', hlt0'⟩, ite_eq_left hle0',
          starCtrlProcess_def, starCtrlPath_def, starStateProcess_def, starStatePath_def,
          epochGainVar_def, mul_assoc]
      · intro m _ hne
        dsimp only [term]
        by_cases hcond : epochStartTime a W m ω ≤ (t : WithTop ℝ≥0) ∧
            (t : WithTop ℝ≥0) < epochStartTime a W (m + 1) ω
        · exact absurd (eq_starEpochIndex_of_mem (hW_cont ω) hcond) hne
        · exact ite_eq_right hcond
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hN)) hnot
    rw [hsum_eq]; exact mem_of_mem_nhds hs
  exact stronglyMeasurable_of_tendsto atTop
    (fun N ↦ Finset.stronglyMeasurable_fun_sum (Finset.range (N + 1)) fun k _ ↦ hterm_sm k)
    (tendsto_pi_nhds.mpr hlim)

/-- The adaptive star control pair `(starStateProcess a W, starCtrlProcess a W)` is an admissible
control pair on any filtered probability space carrying a continuous pre-Brownian motion `W`
with `W 0 = 0` almost surely. -/
theorem isAdmissibleControlPair_starProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW_bm : IsFilteredPreBrownianReal ℱ W P)
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW_zero : ∀ᵐ ω ∂P, W 0 ω = 0) (a : ℝ) :
    IsAdmissibleControlPair ℱ W P a (starStateProcess a W) (starCtrlProcess a W) where
  isFilteredPreBrownian := hW_bm
  ae_continuous_W := ae_of_all P hW_cont
  ae_zero_W := hW_zero
  isStronglyPredictable_q :=
    (stronglyAdapted_starStateProcess hW_bm.adapted hW_cont a).isStronglyPredictable_of_continuous
      (fun ω ↦ continuous_starStatePath a (hW_cont ω))
  isStronglyPredictable_u := isStronglyPredictable_starCtrlProcess hW_bm.adapted hW_cont a
  ae_continuous_q := ae_of_all P (fun ω ↦ continuous_starStatePath a (hW_cont ω))
  ae_zero_q := by
    filter_upwards with ω
    exact starStatePath_zero a (hW_cont ω)
  ae_integrableOn_drift := by
    filter_upwards [hW_zero] with ω hω0 T
    exact (solvesPathwiseLinearControlSDE_iff.mp
      (starStatePath_solvesPathwiseLinearControlSDE a (hW_cont ω) hω0)).2.2.1 T
  eq_sde := by
    filter_upwards [hW_zero] with ω hω0 t
    exact (solvesPathwiseLinearControlSDE_iff.mp
      (starStatePath_solvesPathwiseLinearControlSDE a (hW_cont ω) hω0)).2.2.2 t

end Admissibility

/-! ### 3. Countable Epoch Cost Decomposition -/

section CostDecomposition

/-- Pathwise quadratic cost on `[0, T]` accumulated during epoch `k : ℕ`
($[t_{k-1}(\omega), t_k(\omega)) \cap (0, T]$):
$$\mathrm{epochCostENN}(T, a, W, k, \omega)
  = \int_{\mathrm{Ioc}(0, T) \cap [t_{k-1}(\omega), t_k(\omega))}
    \bigl(q_*(s,\omega)^2 + u_*(s,\omega)^2\bigr)\,ds.$$ -/
def epochCostENN {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s in Ioc 0 T,
    (if epochStartTime a W k ω ≤ (s : WithTop ℝ≥0) ∧
        (s : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω then
      ENNReal.ofReal (starStateProcess a W s ω ^ 2 + starCtrlProcess a W s ω ^ 2) else 0) ∂nnvolume

/-- Expected quadratic cost during epoch `k : ℕ` over `[0, T]`. -/
def epochExpectedCostENN {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0) (a : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (k : ℕ) (P : Measure Ω) : ℝ≥0∞ :=
  ∫⁻ ω, epochCostENN T a W k ω ∂P

/-- Definitional unfolding of `epochCostENN`. -/
theorem epochCostENN_def {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) :
    epochCostENN T a W k ω =
      ∫⁻ s in Ioc 0 T,
        (if epochStartTime a W k ω ≤ (s : WithTop ℝ≥0) ∧
            (s : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω then
          ENNReal.ofReal (starStateProcess a W s ω ^ 2 + starCtrlProcess a W s ω ^ 2)
        else 0) ∂nnvolume := rfl

/-- Definitional unfolding of `epochExpectedCostENN`. -/
theorem epochExpectedCostENN_def {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0) (a : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (k : ℕ) (P : Measure Ω) :
    epochExpectedCostENN T a W k P = ∫⁻ ω, epochCostENN T a W k ω ∂P := rfl

/-- On paths where `epochStartTime a W k ω ≥ T`, epoch `k` contributes `0` cost on `[0, T]`. -/
theorem epochCostENN_eq_zero_of_ge {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (k : ℕ)
    {ω : Ω} (hle : (T : WithTop ℝ≥0) ≤ epochStartTime a W k ω) :
    epochCostENN T a W k ω = 0 := by
  rw [epochCostENN_def]
  rw [show (nnvolume.restrict (Ioc 0 T)) = nnvolume.restrict (Ioo 0 T) from
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  refine setLIntegral_eq_zero measurableSet_Ioo fun s hs ↦ ?_
  have hnot : ¬ (epochStartTime a W k ω ≤ (s : WithTop ℝ≥0) ∧
      (s : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω) := fun h ↦
    not_lt_of_ge (hle.trans h.1) (WithTop.coe_lt_coe.mpr hs.2)
  exact ite_eq_right hnot

private lemma measurableSet_epochInterval {Ω : Type*} (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) :
    MeasurableSet {s : ℝ≥0 | epochStartTime a W k ω ≤ (s : WithTop ℝ≥0) ∧
      (s : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω} := by
  have h1 : MeasurableSet {s : ℝ≥0 | epochStartTime a W k ω ≤ (s : WithTop ℝ≥0)} := by
    cases hk : epochStartTime a W k ω with
    | top =>
        have heq : {s : ℝ≥0 | (⊤ : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} = ∅ := by
          ext s; exact iff_of_false (not_le.mpr (WithTop.coe_lt_top s)) (Set.notMem_empty s)
        rw [heq]; exact MeasurableSet.empty
    | coe u => convert measurableSet_Ici (a := u) using 1; ext s; exact WithTop.coe_le_coe
  have h2 : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω} := by
    cases hk1 : epochStartTime a W (k + 1) ω with
    | top =>
        have heq : {s : ℝ≥0 | (s : WithTop ℝ≥0) < ⊤} = Set.univ := by
          ext s; exact iff_of_true (WithTop.coe_lt_top s) trivial
        rw [heq]; exact MeasurableSet.univ
    | coe v => convert measurableSet_Iio (a := v) using 1; ext s; exact WithTop.coe_lt_coe
  exact h1.inter h2

/-- Alternative representation of `epochCostENN` integrating over `Ioc 0 T ∩ [t_{k-1}, t_k)`. -/
theorem epochCostENN_eq_setLIntegral_Ioc {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (k : ℕ) (ω : Ω) :
    epochCostENN T a W k ω =
      ∫⁻ s in Ioc 0 T ∩ {s : ℝ≥0 | epochStartTime a W k ω ≤ (s : WithTop ℝ≥0) ∧
          (s : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω},
        ENNReal.ofReal (starStateProcess a W s ω ^ 2 + starCtrlProcess a W s ω ^ 2) ∂nnvolume := by
  classical
  let E : Set ℝ≥0 := {s : ℝ≥0 | epochStartTime a W k ω ≤ (s : WithTop ℝ≥0) ∧
    (s : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω}
  have hE_meas : MeasurableSet E := measurableSet_epochInterval a W k ω
  rw [epochCostENN_def, ← lintegral_indicator (measurableSet_Ioc.inter hE_meas),
    ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs1 : s ∈ Ioc 0 T <;> by_cases hs2 : s ∈ E
  · have hs2' : epochStartTime a W k ω ≤ (s : WithTop ℝ≥0) ∧
        (s : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω := hs2
    have hmem : s ∈ Ioc 0 T ∩ E := ⟨hs1, hs2⟩
    rw [indicator_of_mem hs1, indicator_of_mem hmem, ite_eq_left hs2']
  · have hs2' : ¬ (epochStartTime a W k ω ≤ (s : WithTop ℝ≥0) ∧
        (s : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω) := hs2
    have hnmem : s ∉ Ioc 0 T ∩ E := fun h ↦ hs2 h.2
    rw [indicator_of_mem hs1, indicator_of_notMem hnmem, ite_eq_right hs2']
  · have hnmem : s ∉ Ioc 0 T ∩ E := fun h ↦ hs1 h.1
    rw [indicator_of_notMem hs1, indicator_of_notMem hnmem]
  · have hnmem : s ∉ Ioc 0 T ∩ E := fun h ↦ hs1 h.1
    rw [indicator_of_notMem hs1, indicator_of_notMem hnmem]

/-- Pathwise `epochCostENN` identity summing over all `k : ℕ`:
`pathCostENN T (starStateProcess a W) (starCtrlProcess a W) ω = ∑' k, epochCostENN T a W k ω`
for every `ω` with continuous path `W · ω`. -/
theorem pathCostENN_starProcess_eq_tsum_epochCostENN {Ω : Type*} (T : ℝ≥0) (a : ℝ)
    (W : ℝ≥0 → Ω → ℝ) {ω : Ω} (hw : Continuous (fun t ↦ W t ω)) :
    pathCostENN T (starStateProcess a W) (starCtrlProcess a W) ω =
      ∑' k : ℕ, epochCostENN T a W k ω := by
  classical
  let f (k : ℕ) (s : ℝ≥0) : ℝ≥0∞ :=
    if epochStartTime a W k ω ≤ (s : WithTop ℝ≥0) ∧
        (s : WithTop ℝ≥0) < epochStartTime a W (k + 1) ω then
      ENNReal.ofReal (starStateProcess a W s ω ^ 2 + starCtrlProcess a W s ω ^ 2)
    else 0
  have hf_meas (k : ℕ) : Measurable (f k) := by
    have hq := (continuous_starStatePath a hw).measurable
    have hu_meas : Measurable (fun s ↦ starCtrlProcess a W s ω) := by
      let kT := starEpochIndex a (fun r ↦ W r ω)
      have idx_mono : Monotone kT := fun s₁ s₂ hs ↦ by
        by_contra hgt
        exact (((starEpochIndex_spec a hw s₂).2.trans_le
          ((epochStartPath_mono a (fun r ↦ W r ω) (Nat.succ_le_of_lt (not_le.mp hgt))).trans
            (starEpochIndex_spec a hw s₁).1)).trans_le (WithTop.coe_le_coe.mpr hs)).false
      exact (measurable_const.mul ((measurable_from_top (f := epochGainPath a (fun r ↦ W r ω))).comp
        idx_mono.measurable)).mul hq
    have hval_meas : Measurable (fun s ↦
        ENNReal.ofReal (starStateProcess a W s ω ^ 2 + starCtrlProcess a W s ω ^ 2)) :=
      ((hq.pow_const 2).add (hu_meas.pow_const 2)).ennreal_ofReal
    exact hval_meas.ite (measurableSet_epochInterval a W k ω) measurable_const
  have hsum_pt (s : ℝ≥0) :
      ENNReal.ofReal (starStateProcess a W s ω ^ 2 + starCtrlProcess a W s ω ^ 2) =
        ∑' k : ℕ, f k s := by
    obtain ⟨hle0, hlt0⟩ := starEpochIndex_spec a hw s
    let k₀ := starEpochIndex a (fun r ↦ W r ω) s
    rw [tsum_eq_single k₀]
    · dsimp only [f]; exact (ite_eq_left ⟨hle0, hlt0⟩).symm
    · intro m hne
      by_cases hcond : epochStartTime a W m ω ≤ (s : WithTop ℝ≥0) ∧
          (s : WithTop ℝ≥0) < epochStartTime a W (m + 1) ω
      · exact absurd (eq_starEpochIndex_of_mem hw hcond) hne
      · dsimp only [f]; exact ite_eq_right hcond
  rw [pathCostENN_def]
  simp_rw [hsum_pt]
  exact lintegral_tsum fun k ↦ (hf_meas k).aemeasurable.restrict

/-- Countable Tonelli decomposition of the total expected `ENNReal` cost of `(q_*, u_*)`:
$$\mathbb{E}\!\left[\int_0^T (q_*^2 + u_*^2)\,dt\right]
  = \sum_{\nu = -1}^\infty \mathbb{E}\!\left[\int_{t_\nu \wedge T}^{t_{\nu+1} \wedge T}
    (q_*^2 + u_*^2)\,dt\right].$$ -/
theorem expectedCostENN_starProcess_eq_tsum_epochExpectedCostENN
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (a : ℝ) :
    expectedCostENN T (starStateProcess a W) (starCtrlProcess a W) P =
      ∑' k : ℕ, epochExpectedCostENN T a W k P := by
  have hq_pred : IsStronglyPredictable ℱ (starStateProcess a W) :=
    (stronglyAdapted_starStateProcess hW_adp hW_cont a).isStronglyPredictable_of_continuous
      (fun ω ↦ continuous_starStatePath a (hW_cont ω))
  have hu_pred : IsStronglyPredictable ℱ (starCtrlProcess a W) :=
    isStronglyPredictable_starCtrlProcess hW_adp hW_cont a
  have hmeas_cost (k : ℕ) : Measurable (epochCostENN T a W k) := by
    have hq_m : Measurable (Function.uncurry (starStateProcess a W)) :=
      (hq_pred.mono ℱ.predictable_le_prod).measurable
    have hu_m : Measurable (Function.uncurry (starCtrlProcess a W)) :=
      (hu_pred.mono ℱ.predictable_le_prod).measurable
    have hge_k : MeasurableSet {p : ℝ≥0 × Ω | epochStartTime a W k p.2 ≤ (p.1 : WithTop ℝ≥0)} :=
      ℱ.predictable_le_prod _ (measurableSet_predictable_epochStartTime_le_fst hW_adp hW_cont a k)
    have hlt_k1 : MeasurableSet
        {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) < epochStartTime a W (k + 1) p.2} := by
      have hsub : {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) < epochStartTime a W (k + 1) p.2} =
          {p : ℝ≥0 × Ω | epochStartTime a W (k + 1) p.2 ≤ (p.1 : WithTop ℝ≥0)}ᶜ := by
        ext p; exact (not_le (a := epochStartTime a W (k + 1) p.2) (b := (p.1 : WithTop ℝ≥0))).symm
      rw [hsub]
      exact (ℱ.predictable_le_prod _
        (measurableSet_predictable_epochStartTime_le_fst hW_adp hW_cont a (k + 1))).compl
    have hint_m : Measurable (fun p : ℝ≥0 × Ω ↦
        if epochStartTime a W k p.2 ≤ (p.1 : WithTop ℝ≥0) ∧
            (p.1 : WithTop ℝ≥0) < epochStartTime a W (k + 1) p.2 then
          ENNReal.ofReal (starStateProcess a W p.1 p.2 ^ 2 + starCtrlProcess a W p.1 p.2 ^ 2)
        else 0) :=
      (((hq_m.pow_const 2).add (hu_m.pow_const 2)).ennreal_ofReal).ite (hge_k.inter hlt_k1)
        measurable_const
    exact hint_m.lintegral_prod_left'
  rw [expectedCostENN_def]
  have heq : (fun ω ↦ pathCostENN T (starStateProcess a W) (starCtrlProcess a W) ω) =
      fun ω ↦ ∑' k : ℕ, epochCostENN T a W k ω := by
    ext ω; exact pathCostENN_starProcess_eq_tsum_epochCostENN T a W (hW_cont ω)
  rw [heq]
  exact lintegral_tsum fun k ↦ (hmeas_cost k).aemeasurable

/-- Real-valued epoch cost decomposition when `expectedCostENN` is finite:
$$\mathbb{E}\!\left[\int_0^T (q_*^2 + u_*^2)\,dt\right]
  = \sum_{k = 0}^\infty \mathbb{E}\!\left[\mathrm{epochCost}(T, a, W, k)\right]$$
provided `∑' k, epochExpectedCostENN T a W k P < ⊤`. -/
theorem expectedCost_starProcess_eq_tsum_epochExpectedCost {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW_adp : Adapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (a : ℝ) (hfin : ∑' k : ℕ, epochExpectedCostENN T a W k P < ⊤) :
    expectedCost T (starStateProcess a W) (starCtrlProcess a W) P =
      ∑' k : ℕ, (epochExpectedCostENN T a W k P).toReal := by
  rw [expectedCost_def, expectedCostENN_starProcess_eq_tsum_epochExpectedCostENN hW_adp hW_cont T a,
    ENNReal.tsum_toReal_eq fun k ↦ ((le_tsum (fun j ↦ epochExpectedCostENN T a W j P) k).trans_lt
      hfin).ne]

end CostDecomposition

end Papers.arxiv_2109_06350

end
