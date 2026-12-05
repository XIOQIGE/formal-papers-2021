module

public import Papers.arxiv_2112_14876.PoissonCellStats

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Count

/-!
# Strong Law of Large Numbers for Causal Compensated Poisson Jump Integrals

This module proves the pathwise strong law of large numbers `M_t / t → 0` almost surely for causal,
bounded, left-limited jump integrands driven by a marked Poisson random measure on `ℝ≥0 × Z` with
finite mark intensity `ν` (`ae_tendsto_causalCompensatedPoisson_div_zero`), used in the extinction
and persistence theorems of `arXiv:2112.14876` (Section 4).

## Main declarations

* `compPoissonInt`: pathwise compensated Poisson integral
  `∫ p in Ioc 0 t.toNNReal ×ˢ univ, Φ (leftLim (Y μ) p.1) p.2 ∂μ -`
  `∫ s in 0..t, ∫ u, Φ (Y μ s) u ∂ν`.
* `ae_tendsto_causalCompensatedPoisson_div_zero`: almost sure convergence
  `compPoissonInt Y Φ ν (Prm ω) t / t → 0` as `t → ∞`.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set Topology
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2112_14876

/-! ### 1. Compensated Integral, Dyadic Discretization Convergence, and SLLN -/

section CausalSLLN

/-- Pathwise compensated Poisson stochastic integral up to time `t : ℝ`. -/
@[expose]
def compPoissonInt {Z : Type*} [MeasurableSpace Z]
    (Y : Measure (ℝ≥0 × Z) → ℝ → ℝ) (Φ : ℝ → Z → ℝ) (ν : Measure Z)
    (μ : Measure (ℝ≥0 × Z)) (t : ℝ) : ℝ :=
  (∫ p in Ioc (0 : ℝ≥0) t.toNNReal ×ˢ Set.univ,
      Φ (Function.leftLim (Y μ) (p.1 : ℝ)) p.2 ∂μ) -
    ∫ s in (0 : ℝ)..t, ∫ u, Φ (Y μ s) u ∂ν

/-- Defining equation for `compPoissonInt`. -/
theorem compPoissonInt_def {Z : Type*} [MeasurableSpace Z]
    (Y : Measure (ℝ≥0 × Z) → ℝ → ℝ) (Φ : ℝ → Z → ℝ) (ν : Measure Z)
    (μ : Measure (ℝ≥0 × Z)) (t : ℝ) :
    compPoissonInt Y Φ ν μ t =
      (∫ p in Ioc (0 : ℝ≥0) t.toNNReal ×ˢ Set.univ,
          Φ (Function.leftLim (Y μ) (p.1 : ℝ)) p.2 ∂μ) -
        ∫ s in (0 : ℝ)..t, ∫ u, Φ (Y μ s) u ∂ν := rfl

private lemma two_pow_mul_inv_pow (m : ℕ) : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]

private lemma dyadic_cell_idx {s : ℝ} {N m : ℕ} (hs : s ∈ Ioc (0 : ℝ) N) :
    let δ : ℝ := (2 : ℝ)⁻¹ ^ m
    let j₀ : ℕ := Nat.ceil (s / δ) - 1
    j₀ < N * 2 ^ m ∧ s ∈ Ioc ((j₀ : ℝ) * δ) (((j₀ + 1 : ℕ) : ℝ) * δ) := by
  intro δ j₀
  have hδ_pos : 0 < δ := by positivity
  have hq_pos : 0 < Nat.ceil (s / δ) := Nat.ceil_pos.mpr (div_pos hs.1 hδ_pos)
  have hq_le : Nat.ceil (s / δ) ≤ N * 2 ^ m := Nat.ceil_le.mpr ((div_le_iff₀ hδ_pos).mpr (by
    have hpow : (N : ℝ) = ((N * 2 ^ m : ℕ) : ℝ) * δ := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, two_pow_mul_inv_pow, mul_one]
    exact hpow ▸ hs.2))
  refine ⟨by omega, (lt_div_iff₀ hδ_pos).mp (by
    by_contra! hle; have := Nat.ceil_le.mpr hle; omega), ?_⟩
  rw [show j₀ + 1 = Nat.ceil (s / δ) by omega]
  exact (div_le_iff₀ hδ_pos).mp (Nat.le_ceil _)

private def cellPt {Z : Type*} [MeasurableSpace Z] (Y : Measure (ℝ≥0 × Z) → ℝ → ℝ)
    (M : ℝ) (N m : ℕ) (μ : Measure (ℝ≥0 × Z)) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N * 2 ^ m),
    (Ioc ((j : ℝ) * (2 : ℝ)⁻¹ ^ m) (((j + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m)).indicator
      (fun _ ↦ discVal M m (discIdx M m (Y μ ((j : ℝ) * (2 : ℝ)⁻¹ ^ m)))) s

private lemma cellPt_eq_of_mem {Z : Type*} [MeasurableSpace Z]
    (Y : Measure (ℝ≥0 × Z) → ℝ → ℝ) (M : ℝ) {N m j : ℕ} (μ : Measure (ℝ≥0 × Z))
    (hj : j < N * 2 ^ m) {s : ℝ}
    (hs : s ∈ Ioc ((j : ℝ) * (2 : ℝ)⁻¹ ^ m) (((j + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m)) :
    cellPt Y M N m μ s = discVal M m (discIdx M m (Y μ ((j : ℝ) * (2 : ℝ)⁻¹ ^ m))) := by
  dsimp only [cellPt]
  rw [Finset.sum_eq_single j]
  · rw [Set.indicator_of_mem hs]
  · intro j' _ hne
    have hdisj : Disjoint
        (Ioc ((j' : ℝ) * (2 : ℝ)⁻¹ ^ m) (((j' + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m))
        (Ioc ((j : ℝ) * (2 : ℝ)⁻¹ ^ m) (((j + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m)) := by
      have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Ioc_disjoint_Ioc_of_le (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.succ_le_of_lt hlt) hpos.le)
      · exact (Ioc_disjoint_Ioc_of_le (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.succ_le_of_lt hgt) hpos.le)).symm
    rw [Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hs)]
  · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hj))

private lemma cellPt_bd {Z : Type*} [MeasurableSpace Z]
    (Y : Measure (ℝ≥0 × Z) → ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M) (N m : ℕ)
    (μ : Measure (ℝ≥0 × Z)) (s : ℝ) : |cellPt Y M N m μ s| ≤ M := by
  by_cases hs : s ∈ Ioc (0 : ℝ) N
  · obtain ⟨hj₀_lt, hs_mem⟩ := dyadic_cell_idx (N := N) (m := m) hs
    rw [cellPt_eq_of_mem Y M μ hj₀_lt hs_mem]
    exact abs_le.mpr (discVal_mem hM m _)
  · dsimp only [cellPt]
    rw [Finset.sum_eq_zero fun j hj ↦ ?_]
    · simp [hM]
    · have hnot : s ∉ Ioc ((j : ℝ) * (2 : ℝ)⁻¹ ^ m) (((j + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m) := by
        intro hmem
        apply hs
        refine ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) (by positivity)) hmem.1, ?_⟩
        have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (N * 2 ^ m : ℕ) :=
          by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        calc
          s ≤ ((j + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m := hmem.2
          _ ≤ ((N * 2 ^ m : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m :=
              mul_le_mul_of_nonneg_right hj1 (by positivity)
          _ = N := by
              rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
                two_pow_mul_inv_pow, mul_one]
      rw [Set.indicator_of_notMem hnot]

private lemma cellPt_tendsto {Z : Type*} [MeasurableSpace Z]
    {Y : Measure (ℝ≥0 × Z) → ℝ → ℝ} {M : ℝ}
    (hY_bound : ∀ μ, IsSimpleJumpMeasure μ → ∀ s ≥ (0 : ℝ), |Y μ s| ≤ M)
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) (N : ℕ)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) N) {l : ℝ} (hl : Tendsto (Y μ) (𝓝[<] s) (𝓝 l)) :
    Tendsto (fun m ↦ cellPt Y M N m μ s) atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl (ε / 2) (half_pos hε)
  have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
    (hpow.eventually (Iio_mem_nhds (lt_min hδ₁ (half_pos hε))))
  refine ⟨M₁, fun m hm ↦ ?_⟩
  have hm_lt : (2 : ℝ)⁻¹ ^ m < min δ₁ (ε / 2) := hM₁ m hm
  obtain ⟨hj₀_lt, hs_mem⟩ := dyadic_cell_idx (N := N) (m := m) hs
  rw [cellPt_eq_of_mem Y M μ hj₀_lt hs_mem]
  let j₀ := Nat.ceil (s / ((2 : ℝ)⁻¹ ^ m)) - 1
  let a : ℝ := (j₀ : ℝ) * (2 : ℝ)⁻¹ ^ m
  have ha_lt_s : a < s := hs_mem.1
  have ha_dist : dist a s < δ₁ := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    have hs_le_b : s ≤ a + (2 : ℝ)⁻¹ ^ m := by
      calc
        s ≤ ((j₀ + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m := hs_mem.2
        _ = a + (2 : ℝ)⁻¹ ^ m := by dsimp only [a]; push_cast; ring
    have hm_δ : (2 : ℝ)⁻¹ ^ m < δ₁ := hm_lt.trans_le (min_le_left _ _)
    constructor <;> linarith
  have hY_dist : dist (Y μ a) l < ε / 2 := hball ha_lt_s ha_dist
  have hdisc := abs_discVal_sub_le m (hY_bound μ hμ a
    (mul_nonneg (Nat.cast_nonneg _) (by positivity)))
  rw [Real.dist_eq] at hY_dist ⊢
  have hm_ε : (2 : ℝ)⁻¹ ^ m < ε / 2 := hm_lt.trans_le (min_le_right _ _)
  change |discVal M m (discIdx M m (Y μ a)) - l| < ε
  exact (abs_sub_le _ (Y μ a) _).trans_lt (by linarith)

private lemma measurable_cellPt_integral {Z : Type*} [MeasurableSpace Z]
    (Y : Measure (ℝ≥0 × Z) → ℝ → ℝ) (Φ : ℝ → Z → ℝ) (ν : Measure Z) (M : ℝ) (N m : ℕ)
    (μ : Measure (ℝ≥0 × Z)) :
    Measurable fun s ↦ ∫ u, Φ (cellPt Y M N m μ s) u ∂ν := by
  let F_m : ℤ → ℝ := fun z ↦ ∫ u, Φ (discVal M m z) u ∂ν
  have heq : (fun s ↦ ∫ u, Φ (cellPt Y M N m μ s) u ∂ν) = fun s ↦
      if s ∈ Ioc (0 : ℝ) N then
        ∑ j ∈ Finset.range (N * 2 ^ m),
          (Ioc ((j : ℝ) * (2 : ℝ)⁻¹ ^ m) (((j + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m)).indicator
            (fun _ ↦ F_m (discIdx M m (Y μ ((j : ℝ) * (2 : ℝ)⁻¹ ^ m)))) s
      else ∫ u, Φ 0 u ∂ν := by
    funext s
    by_cases hs : s ∈ Ioc (0 : ℝ) N
    · obtain ⟨hj₀_lt, hs_mem⟩ := dyadic_cell_idx (N := N) (m := m) hs
      let j₀ := Nat.ceil (s / ((2 : ℝ)⁻¹ ^ m)) - 1
      have hdisj (j' : ℕ) (hne : j' ≠ j₀) : Disjoint
          (Ioc ((j' : ℝ) * (2 : ℝ)⁻¹ ^ m) (((j' + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m))
          (Ioc ((j₀ : ℝ) * (2 : ℝ)⁻¹ ^ m) (((j₀ + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m)) := by
        have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Ioc_disjoint_Ioc_of_le (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.succ_le_of_lt hlt) hpos.le)
        · exact (Ioc_disjoint_Ioc_of_le (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.succ_le_of_lt hgt) hpos.le)).symm
      rw [ite_eq_left hs, cellPt_eq_of_mem Y M μ hj₀_lt hs_mem, Finset.sum_eq_single j₀]
      · rw [Set.indicator_of_mem hs_mem]
      · intro j' _ hne; rw [Set.indicator_of_notMem (Set.disjoint_right.mp (hdisj j' hne) hs_mem)]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hj₀_lt))
    · rw [ite_eq_right hs]
      have hc0 : cellPt Y M N m μ s = 0 := by
        dsimp only [cellPt]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hnot : s ∉ Ioc ((j : ℝ) * (2 : ℝ)⁻¹ ^ m) (((j + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m) := by
          intro hmem
          apply hs
          refine ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) (by positivity)) hmem.1, ?_⟩
          have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (N * 2 ^ m : ℕ) :=
            by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
          calc
            s ≤ ((j + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m := hmem.2
            _ ≤ ((N * 2 ^ m : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m :=
                mul_le_mul_of_nonneg_right hj1 (by positivity)
            _ = N := by
                rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
                  two_pow_mul_inv_pow, mul_one]
        rw [Set.indicator_of_notMem hnot]
      rw [hc0]
  rw [heq]
  exact Measurable.ite measurableSet_Ioc (Finset.measurable_sum _ fun j _ ↦
    measurable_const.indicator measurableSet_Ioc) measurable_const

private lemma integrableOn_integral_Y {Z : Type*} [MeasurableSpace Z]
    {ν : Measure Z} [IsFiniteMeasure ν] {Y : Measure (ℝ≥0 × Z) → ℝ → ℝ} {Φ : ℝ → Z → ℝ}
    {M C : ℝ} (hM : 0 ≤ M)
    (hY_bound : ∀ μ, IsSimpleJumpMeasure μ → ∀ s ≥ (0 : ℝ), |Y μ s| ≤ M)
    (hY_ae_cont : ∀ μ, IsSimpleJumpMeasure μ →
      ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ContinuousAt (Y μ) s)
    (hΦ_meas : ∀ y, Measurable (Φ y))
    (hΦ_bd : ∀ y, |y| ≤ M → ∀ u, |Φ y u| ≤ C)
    (hΦ_cont : ∀ u, ContinuousOn (fun y ↦ Φ y u) (Icc (-M) M))
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun s ↦ ∫ u, Φ (Y μ s) u ∂ν) volume 0 T := by
  let N := Nat.ceil T
  have hTN : T ≤ (N : ℝ) := Nat.le_ceil T
  have hcont_ae : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) N)), ContinuousAt (Y μ) s :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (hY_ae_cont μ hμ)
  have hcell_tend : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) N)),
      Tendsto (fun m ↦ ∫ u, Φ (cellPt Y M N m μ s) u ∂ν) atTop (𝓝 (∫ u, Φ (Y μ s) u ∂ν)) := by
    filter_upwards [hcont_ae, ae_restrict_mem measurableSet_Ioc] with s hs_cont hs_mem
    have hbd_s : |Y μ s| ≤ M := hY_bound μ hμ s hs_mem.1.le
    have hpt_s := cellPt_tendsto hY_bound hμ N hs_mem (hs_cont.tendsto.mono_left nhdsWithin_le_nhds)
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun m ↦ (hΦ_meas _).aestronglyMeasurable) (integrable_const C)
      (fun m ↦ ae_of_all _ fun u ↦ by
        simpa [Real.norm_eq_abs] using hΦ_bd _ (cellPt_bd Y hM N m μ s) u)
      (ae_of_all _ fun u ↦ ?_)
    exact ((hΦ_cont u) (Y μ s) (abs_le.mp hbd_s)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpt_s
        (Eventually.of_forall fun m ↦ abs_le.mp (cellPt_bd Y hM N m μ s)))
  have hmeas_N : AEStronglyMeasurable (fun s ↦ ∫ u, Φ (Y μ s) u ∂ν)
      (volume.restrict (Ioc (0 : ℝ) N)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦
      (measurable_cellPt_integral Y Φ ν M N m μ).aestronglyMeasurable) hcell_tend
  have hmeas_T : AEStronglyMeasurable (fun s ↦ ∫ u, Φ (Y μ s) u ∂ν)
      (volume.restrict (Ioc (0 : ℝ) T)) :=
    hmeas_N.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hTN) le_rfl)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])
  refine Integrable.of_bound hmeas_T (C * ν.real Set.univ)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ ?_))
  rw [Real.norm_eq_abs]
  calc
    |∫ u, Φ (Y μ s) u ∂ν| ≤ ∫ u, |Φ (Y μ s) u| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ _, C ∂ν := integral_mono (Integrable.of_bound (hΦ_meas _).aestronglyMeasurable C
        (ae_of_all _ fun u ↦ by
          simpa [Real.norm_eq_abs] using hΦ_bd _ (hY_bound μ hμ s hs.1.le) u)).abs
        (integrable_const _) fun u ↦ hΦ_bd _ (hY_bound μ hμ s hs.1.le) u
    _ = C * ν.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm, Measure.real_def]

private lemma tendsto_cellSum_compPoissonInt {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] {ν : Measure Z} [IsFiniteMeasure ν]
    {Y : Measure (ℝ≥0 × Z) → ℝ → ℝ} {Φ : ℝ → Z → ℝ} {M C : ℝ} (hM : 0 ≤ M)
    (hY_causal : ∀ μ, IsSimpleJumpMeasure μ → ∀ T : ℝ≥0, ∀ s ∈ Icc (0 : ℝ) T,
      Y (μ.restrict (Ioc 0 T ×ˢ Set.univ)) s = Y μ s)
    (hY_bound : ∀ μ, IsSimpleJumpMeasure μ → ∀ s ≥ (0 : ℝ), |Y μ s| ≤ M)
    (hY_left : ∀ μ, IsSimpleJumpMeasure μ → ∀ s > (0 : ℝ), ∃ l, Tendsto (Y μ) (𝓝[<] s) (𝓝 l))
    (hY_ae_cont : ∀ μ, IsSimpleJumpMeasure μ →
      ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ContinuousAt (Y μ) s)
    (hΦ_meas : ∀ y, Measurable (Φ y))
    (hΦ_bd : ∀ y, |y| ≤ M → ∀ u, |Φ y u| ≤ C)
    (hΦ_cont : ∀ u, ContinuousOn (fun y ↦ Φ y u) (Icc (-M) M))
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) (N : ℕ) :
    Tendsto (fun m ↦ cellSum Y Φ ν M N m μ) atTop (𝓝 (compPoissonInt Y Φ ν μ N)) := by
  have hcellSum_eq (m : ℕ) :
      cellSum Y Φ ν M N m μ =
        (∑ k ∈ Finset.range (jumpCount μ N),
          Option.elim (jumpMark μ k) (0 : ℝ)
            (fun u ↦ Φ (cellPt Y M N m μ (jumpTime μ k)) u)) -
        ∫ s in (0 : ℝ)..N, ∫ u, Φ (cellPt Y M N m μ s) u ∂ν := by
    let δnn : ℝ≥0 := (2 : ℝ≥0)⁻¹ ^ m
    have hterm (j : ℕ) (hj : j ∈ Finset.range (N * 2 ^ m)) :
        cellInc Y Φ ν M m j μ =
          (∑ k ∈ Finset.range (jumpCount μ N),
            if (jumpTimeNN μ k).toNNReal ∈ Ioc ((j : ℝ≥0) * δnn) (((j + 1 : ℕ) : ℝ≥0) * δnn) then
              Option.elim (jumpMark μ k) (0 : ℝ)
                (fun u ↦ Φ (cellPt Y M N m μ (jumpTime μ k)) u)
            else 0) -
          (δnn : ℝ) * ∫ u, Φ (discVal M m (discIdx M m (Y μ ((j : ℝ) * (2 : ℝ)⁻¹ ^ m)))) u ∂ν := by
      let a : ℝ≥0 := (j : ℝ≥0) * δnn
      let b : ℝ≥0 := ((j + 1 : ℕ) : ℝ≥0) * δnn
      have hba_nn : b - a = δnn := (eq_tsub_of_add_eq (by
        dsimp only [a, b]; push_cast; ring : δnn + a = b)).symm
      have hba : ((b - a : ℝ≥0) : ℝ) = (δnn : ℝ) := by rw [hba_nn]
      have hcausal : Y (μ.restrict (Ioc 0 a ×ˢ Set.univ)) (a : ℝ) = Y μ (a : ℝ) :=
        hY_causal μ hμ a (a : ℝ) ⟨a.coe_nonneg, le_rfl⟩
      rw [cellInc_eval, hcausal, hba]
      let val := discVal M m (discIdx M m (Y μ (a : ℝ)))
      have hval_bd : |val| ≤ M := abs_le.mpr (discVal_mem hM m _)
      have hb_le_N : b ≤ (N : ℝ≥0) := by
        have hj1 : ((j + 1 : ℕ) : ℝ≥0) ≤ (N * 2 ^ m : ℕ) := by
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        have hpow_nn : (2 : ℝ≥0) ^ m * δnn = 1 := by
          dsimp only [δnn]; rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
        calc
          b ≤ ((N * 2 ^ m : ℕ) : ℝ≥0) * δnn := mul_le_mul_of_nonneg_right hj1 δnn.coe_nonneg
          _ = N := by
              rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, hpow_nn, mul_one]
      have hB_sub : Ioc a b ×ˢ (Set.univ : Set Z) ⊆ Ioc 0 (N : ℝ≥0) ×ˢ Set.univ :=
        Set.prod_mono (Ioc_subset_Ioc zero_le hb_le_N) Subset.rfl
      have hμB_fin : μ (Ioc a b ×ˢ Set.univ) < ⊤ := by
        have hN_univ : (μ.restrict (Ioc 0 (N : ℝ≥0) ×ˢ Set.univ)) Set.univ = jumpCount μ N := by
          rw [hμ.restrict_Ioc_eq_sum_dirac N]
          simp only [sum_apply]
          have hdir (k : ℕ) (hk : k ∈ Finset.range (jumpCount μ N)) :
              ((jumpMark μ k).elim 0 fun u ↦ Measure.dirac ((jumpTimeNN μ k).toNNReal, u))
                Set.univ = 1 := by
            have hk_le : jumpTimeNN μ k ≤ N :=
              (hμ.jumpTimeNN_le_iff k N).mpr (Finset.mem_range.mp hk)
            obtain ⟨u, hu, _⟩ := hμ.jumpMark_eq_some (hk_le.trans_lt (by simp))
            simp [hu]
          rw [Finset.sum_congr rfl hdir, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [Measure.restrict_apply_univ] at hN_univ
        exact (measure_mono hB_sub).trans_lt (hN_univ ▸ ENNReal.natCast_lt_top _)
      have : IsFiniteMeasure (μ.restrict (Ioc a b ×ˢ Set.univ)) :=
        isFiniteMeasure_restrict.mpr hμB_fin.ne
      have hint_B : IntegrableOn (Φ val ∘ Prod.snd) (Ioc a b ×ˢ Set.univ) μ :=
        Integrable.of_bound ((hΦ_meas val).comp measurable_snd).aestronglyMeasurable C
          (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hΦ_bd val hval_bd p.2)
      rw [truncSetIntegral_eq_setIntegral ((hΦ_meas val).comp measurable_snd) hμB_fin hint_B]
      have hset_eq : ∫ p in Ioc a b ×ˢ Set.univ, (Φ val ∘ Prod.snd) p ∂μ =
          ∫ p in Ioc 0 (N : ℝ≥0) ×ˢ Set.univ,
            (Ioc a b ×ˢ (Set.univ : Set Z)).indicator (fun p ↦ Φ val p.2) p ∂μ := by
        rw [setIntegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
          Set.inter_eq_right.mpr hB_sub]
        rfl
      rw [hset_eq, (hμ.integral_Ioc_eq_finset_sum (N : ℝ≥0) _).2]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hmem : (jumpTimeNN μ k).toNNReal ∈ Ioc a b
      · have hmem_r : jumpTime μ k ∈ Ioc (a : ℝ) (b : ℝ) := by
          rw [jumpTime_def, ← ENNReal.coe_toNNReal_eq_toReal]
          simpa [mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe] using hmem
        have hcpt : cellPt Y M N m μ (jumpTime μ k) = val :=
          cellPt_eq_of_mem Y M μ (Finset.mem_range.mp hj) hmem_r
        have hmem_ind : ((jumpTimeNN μ k).toNNReal ∈ Ioc ((j : ℝ≥0) * δnn)
            (((j + 1 : ℕ) : ℝ≥0) * δnn)) := hmem
        rw [ite_eq_left hmem_ind]
        cases jumpMark μ k with
        | none => simp
        | some u =>
          simp only [Option.elim_some]
          rw [Set.indicator_of_mem (Set.mk_mem_prod hmem (Set.mem_univ _)), hcpt]
      · have hnot_ind : ¬ ((jumpTimeNN μ k).toNNReal ∈ Ioc ((j : ℝ≥0) * δnn)
            (((j + 1 : ℕ) : ℝ≥0) * δnn)) := hmem
        rw [ite_eq_right hnot_ind]
        cases jumpMark μ k with
        | none => simp
        | some u =>
          simp only [Option.elim_some]
          rw [Set.indicator_of_notMem (by simp [hmem])]
    rw [cellSum_def]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : jumpTimeNN μ k ≤ N := (hμ.jumpTimeNN_le_iff k N).mpr (Finset.mem_range.mp hk)
      have hk_fin : jumpTimeNN μ k < ∞ := hk_le.trans_lt (by simp)
      let t : ℝ≥0 := (jumpTimeNN μ k).toNNReal
      have ht_pos : 0 < t := by
        have h0 : (0 : ℝ≥0∞) < t := ENNReal.coe_toNNReal hk_fin.ne ▸ hμ.jumpTimeNN_pos k
        exact_mod_cast h0
      have ht_le : t ≤ N := by
        exact_mod_cast ((ENNReal.coe_toNNReal hk_fin.ne).symm ▸ hk_le : (t : ℝ≥0∞) ≤ N)
      have hδ_pos : (0 : ℝ≥0) < δnn := by positivity
      let q : ℕ := Nat.ceil (t / δnn)
      have hq_pos : 0 < q := Nat.ceil_pos.mpr (div_pos ht_pos hδ_pos)
      let j₀ : ℕ := q - 1
      have hj₀_succ : j₀ + 1 = q := Nat.sub_add_cancel hq_pos
      have hj₀_lt : j₀ < N * 2 ^ m := by
        have hpow_nn : (2 : ℝ≥0) ^ m * δnn = 1 := by
          dsimp only [δnn]; rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
        have hq_le : q ≤ N * 2 ^ m := Nat.ceil_le.mpr ((div_le_iff₀ hδ_pos).mpr (by
          calc
            t ≤ (N : ℝ≥0) := ht_le
            _ = ((N * 2 ^ m : ℕ) : ℝ≥0) * δnn := by
              rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, hpow_nn, mul_one]))
        omega
      have ht_mem : (jumpTimeNN μ k).toNNReal ∈
          Ioc ((j₀ : ℝ≥0) * δnn) (((j₀ + 1 : ℕ) : ℝ≥0) * δnn) := by
        refine ⟨(lt_div_iff₀ hδ_pos).mp (by
          by_contra! hle
          have hq_le : q ≤ j₀ := Nat.ceil_le.mpr hle
          dsimp only [j₀] at hq_le
          omega), ?_⟩
        rw [hj₀_succ]; exact (div_le_iff₀ hδ_pos).mp (Nat.le_ceil _)
      rw [Finset.sum_eq_single j₀]
      · rw [ite_eq_left ht_mem]
      · intro j' _ hne
        have hdisj : Disjoint
            (Ioc ((j' : ℝ≥0) * δnn) (((j' + 1 : ℕ) : ℝ≥0) * δnn))
            (Ioc ((j₀ : ℝ≥0) * δnn) (((j₀ + 1 : ℕ) : ℝ≥0) * δnn)) := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Ioc_disjoint_Ioc_of_le (mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.succ_le_of_lt hlt) hδ_pos.le)
          · exact (Ioc_disjoint_Ioc_of_le (mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.succ_le_of_lt hgt) hδ_pos.le)).symm
        rw [ite_eq_right (Set.disjoint_right.mp hdisj ht_mem)]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hj₀_lt))
    · rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
      have hbi : (⋃ j ∈ Finset.range (N * 2 ^ m),
          Ioc ((j : ℝ) * (2 : ℝ)⁻¹ ^ m) (((j + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m)) =
          Ioc (0 : ℝ) N := by
        ext s
        simp only [mem_iUnion, mem_Ioc, exists_prop]
        constructor
        · rintro ⟨j, hj, h1, h2⟩
          refine ⟨(mul_nonneg (Nat.cast_nonneg _) (by positivity)).trans_lt h1, h2.trans ?_⟩
          have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (N * 2 ^ m : ℕ) :=
            by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
          calc
            ((j + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m
              ≤ ((N * 2 ^ m : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m :=
                mul_le_mul_of_nonneg_right hj1 (by positivity)
            _ = N := by
                rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
                  two_pow_mul_inv_pow, mul_one]
        · intro hs
          obtain ⟨hj₀_lt, ha, hb⟩ := dyadic_cell_idx (N := N) (m := m) hs
          refine ⟨Nat.ceil (s / ((2 : ℝ)⁻¹ ^ m)) - 1, Finset.mem_range.mpr hj₀_lt, ha, ?_⟩
          have hq_pos : 0 < Nat.ceil (s / ((2 : ℝ)⁻¹ ^ m)) :=
            Nat.ceil_pos.mpr (div_pos hs.1 (by positivity))
          simpa only [Nat.sub_add_cancel hq_pos] using hb
      have hdisj : PairwiseDisjoint (Finset.range (N * 2 ^ m) : Set ℕ)
          (fun j ↦ Ioc ((j : ℝ) * (2 : ℝ)⁻¹ ^ m) (((j + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m)) := by
        intro j _ k _ hne
        have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Ioc_disjoint_Ioc_of_le (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.succ_le_of_lt hlt) hpos.le)
        · exact (Ioc_disjoint_Ioc_of_le (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.succ_le_of_lt hgt) hpos.le)).symm
      have hint_s : IntegrableOn (fun s ↦ ∫ u, Φ (cellPt Y M N m μ s) u ∂ν)
          (Ioc (0 : ℝ) N) volume := by
        have hm_int := measurable_cellPt_integral Y Φ ν M N m μ
        have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) N)) :=
          isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])
        refine Integrable.of_bound hm_int.aestronglyMeasurable (C * ν.real Set.univ)
          (ae_of_all _ fun s ↦ ?_)
        rw [Real.norm_eq_abs]
        calc
          |∫ u, Φ (cellPt Y M N m μ s) u ∂ν|
            ≤ ∫ u, |Φ (cellPt Y M N m μ s) u| ∂ν := abs_integral_le_integral_abs
          _ ≤ ∫ _, C ∂ν := integral_mono (Integrable.of_bound
              (hΦ_meas _).aestronglyMeasurable C (ae_of_all _ fun u ↦ by
                simpa [Real.norm_eq_abs] using hΦ_bd _ (cellPt_bd Y hM N m μ s) u)).abs
              (integrable_const _) fun u ↦ hΦ_bd _ (cellPt_bd Y hM N m μ s) u
          _ = C * ν.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm, Measure.real_def]
      rw [← hbi, integral_biUnion_finset (Finset.range (N * 2 ^ m))
        (fun _ _ ↦ measurableSet_Ioc) hdisj fun j hj ↦ ?_]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hc_eq : Set.EqOn (fun s ↦ ∫ u, Φ (cellPt Y M N m μ s) u ∂ν)
            (fun _ ↦ ∫ u, Φ (discVal M m (discIdx M m (Y μ ((j : ℝ) * (2 : ℝ)⁻¹ ^ m)))) u ∂ν)
            (Ioc ((j : ℝ) * (2 : ℝ)⁻¹ ^ m) (((j + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m)) := fun s hs ↦ by
          dsimp only
          rw [cellPt_eq_of_mem Y M μ (Finset.mem_range.mp hj) hs]
        rw [setIntegral_congr_fun measurableSet_Ioc hc_eq, setIntegral_const, smul_eq_mul,
          Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by
            have : (j : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.le_succ j
            nlinarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m by positivity])]
        congr 1
        have hlen : (((j + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m - (j : ℝ) * (2 : ℝ)⁻¹ ^ m) = (δnn : ℝ) := by
          dsimp only [δnn]
          simp only [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
          push_cast
          ring
        exact hlen.symm
      · refine hint_s.mono_set (Ioc_subset_Ioc (mul_nonneg (Nat.cast_nonneg _) (by positivity)) ?_)
        have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (N * 2 ^ m : ℕ) :=
          by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        calc
          ((j + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m
            ≤ ((N * 2 ^ m : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m :=
              mul_le_mul_of_nonneg_right hj1 (by positivity)
          _ = N := by
              rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
                two_pow_mul_inv_pow, mul_one]
  simp_rw [hcellSum_eq]
  rw [compPoissonInt_def]
  refine Tendsto.sub ?_ ?_
  · rw [show ((N : ℝ).toNNReal : ℝ≥0) = (N : ℝ≥0) by simp,
      (hμ.integral_Ioc_eq_finset_sum (N : ℝ≥0) _).2]
    refine tendsto_finsetSum (Finset.range (jumpCount μ N)) fun k hk ↦ ?_
    cases hmk : jumpMark μ k with
    | none => simp
    | some u =>
      simp only [Option.elim_some]
      have hk_le : jumpTimeNN μ k ≤ N := (hμ.jumpTimeNN_le_iff k N).mpr (Finset.mem_range.mp hk)
      have hk_fin : jumpTimeNN μ k < ∞ := hk_le.trans_lt (by simp)
      have ht_pos : (0 : ℝ) < jumpTime μ k := by
        rw [jumpTime_def]
        exact ENNReal.toReal_pos (hμ.jumpTimeNN_pos k).ne' hk_fin.ne
      have ht_le : jumpTime μ k ≤ N := by
        rw [jumpTime_def, ← ENNReal.coe_toNNReal_eq_toReal]
        exact_mod_cast ((ENNReal.coe_toNNReal hk_fin.ne).symm ▸ hk_le :
          ((jumpTimeNN μ k).toNNReal : ℝ≥0∞) ≤ N)
      obtain ⟨l, hl⟩ := hY_left μ hμ (jumpTime μ k) ht_pos
      have hl_bd : |l| ≤ M := abs_le.mpr (isClosed_Icc.mem_of_tendsto hl
        (eventually_nhdsWithin_iff.mpr ((eventually_gt_nhds ht_pos).mono fun s hs _ ↦
          abs_le.mp (hY_bound μ hμ s hs.le))))
      have hl_eq : Function.leftLim (Y μ) ((jumpTimeNN μ k).toNNReal : ℝ) = l := by
        rw [ENNReal.coe_toNNReal_eq_toReal, ← jumpTime_def]
        exact leftLim_eq_of_tendsto hl
      rw [hl_eq]
      exact ((hΦ_cont u) l (abs_le.mp hl_bd)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (cellPt_tendsto hY_bound hμ N ⟨ht_pos, ht_le⟩ hl)
          (Eventually.of_forall fun m ↦ abs_le.mp (cellPt_bd Y hM N m μ (jumpTime μ k))))
  · simp_rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
    have hcont_ae : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) N)), ContinuousAt (Y μ) s :=
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (hY_ae_cont μ hμ)
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) N)) :=
      isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C * ν.real Set.univ)
      (fun m ↦ (measurable_cellPt_integral Y Φ ν M N m μ).aestronglyMeasurable)
      (integrable_const _) (fun m ↦ ae_of_all _ fun s ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      calc
        |∫ u, Φ (cellPt Y M N m μ s) u ∂ν|
          ≤ ∫ u, |Φ (cellPt Y M N m μ s) u| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ _, C ∂ν := integral_mono (Integrable.of_bound
            (hΦ_meas _).aestronglyMeasurable C (ae_of_all _ fun u ↦ by
              simpa [Real.norm_eq_abs] using hΦ_bd _ (cellPt_bd Y hM N m μ s) u)).abs
            (integrable_const _) fun u ↦ hΦ_bd _ (cellPt_bd Y hM N m μ s) u
        _ = C * ν.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm, Measure.real_def]
    · filter_upwards [hcont_ae, ae_restrict_mem measurableSet_Ioc] with s hs_cont hs_mem
      have hbd_s : |Y μ s| ≤ M := hY_bound μ hμ s hs_mem.1.le
      have htend_pt := cellPt_tendsto hY_bound hμ N hs_mem
        (hs_cont.tendsto.mono_left nhdsWithin_le_nhds)
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
        (fun m ↦ (hΦ_meas _).aestronglyMeasurable) (integrable_const C)
        (fun m ↦ ae_of_all _ fun u ↦ by
          simpa [Real.norm_eq_abs] using hΦ_bd _ (cellPt_bd Y hM N m μ s) u)
        (ae_of_all _ fun u ↦ ?_)
      have hc := ((hΦ_cont u) (Y μ s) (abs_le.mp hbd_s)).tendsto
      exact hc.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        htend_pt (Eventually.of_forall fun m ↦ abs_le.mp (cellPt_bd Y hM N m μ s)))

/-- Uniform $L^2$ upper bound for `compPoissonInt` at integer times `N : ℕ`:
`∫⁻ ω, ENNReal.ofReal (compPoissonInt Y Φ ν (Prm ω) N ^ 2) ∂P ≤`
`ENNReal.ofReal ((N : ℝ) * C ^ 2 * ν.real Set.univ)`. -/
theorem lintegral_compPoissonInt_sq_le
    {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z]
    {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [IsFiniteMeasure ν]
    (hPrm : IsPoissonRandomMeasure P Prm (nnvolume.prod ν))
    {Y : Measure (ℝ≥0 × Z) → ℝ → ℝ} {Φ : ℝ → Z → ℝ} {M C : ℝ} (hM : 0 ≤ M)
    (hY_meas : ∀ s ≥ (0 : ℝ), Measurable (fun μ ↦ Y μ s))
    (hY_causal : ∀ μ, IsSimpleJumpMeasure μ → ∀ T : ℝ≥0, ∀ s ∈ Icc (0 : ℝ) T,
      Y (μ.restrict (Ioc 0 T ×ˢ Set.univ)) s = Y μ s)
    (hY_bound : ∀ μ, IsSimpleJumpMeasure μ → ∀ s ≥ (0 : ℝ), |Y μ s| ≤ M)
    (hY_left : ∀ μ, IsSimpleJumpMeasure μ → ∀ s > (0 : ℝ), ∃ l, Tendsto (Y μ) (𝓝[<] s) (𝓝 l))
    (hY_ae_cont : ∀ μ, IsSimpleJumpMeasure μ →
      ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ContinuousAt (Y μ) s)
    (hΦ_meas : ∀ y, Measurable (Φ y))
    (hΦ_bd : ∀ y, |y| ≤ M → ∀ u, |Φ y u| ≤ C)
    (hΦ_cont : ∀ u, ContinuousOn (fun y ↦ Φ y u) (Icc (-M) M))
    (N : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (compPoissonInt Y Φ ν (Prm ω) N ^ 2) ∂P ≤
      ENNReal.ofReal ((N : ℝ) * C ^ 2 * ν.real Set.univ) := by
  have : IsProbabilityMeasure P := hPrm.isProbabilityMeasure
  have hsimp_ae : ∀ᵐ ω ∂P, IsSimpleJumpMeasure (Prm ω) :=
    IsPoissonRandomMeasure.ae_isSimpleJumpMeasure hPrm
  have hpt : ∀ᵐ ω ∂P, Tendsto (fun m ↦ cellSum Y Φ ν M N m (Prm ω)) atTop
      (𝓝 (compPoissonInt Y Φ ν (Prm ω) N)) := by
    filter_upwards [hsimp_ae] with ω hω
    exact tendsto_cellSum_compPoissonInt hM hY_causal hY_bound hY_left hY_ae_cont
      hΦ_meas hΦ_bd hΦ_cont hω N
  have hsq_pt : ∀ᵐ ω ∂P,
      ENNReal.ofReal (compPoissonInt Y Φ ν (Prm ω) N ^ 2) =
        liminf (fun m ↦ ENNReal.ofReal (cellSum Y Φ ν M N m (Prm ω) ^ 2)) atTop := by
    filter_upwards [hpt] with ω hω
    exact (Filter.Tendsto.liminf_eq (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((continuous_pow 2).continuousAt.tendsto.comp hω))).symm
  have hm_cell (m : ℕ) : AEMeasurable
      (fun ω ↦ ENNReal.ofReal (cellSum Y Φ ν M N m (Prm ω) ^ 2)) P :=
    (ENNReal.continuous_ofReal.measurable.comp
      (((measurable_cellSum hY_meas hΦ_meas ν M N m).comp
        hPrm.measurable).pow_const 2)).aemeasurable
  calc
    ∫⁻ ω, ENNReal.ofReal (compPoissonInt Y Φ ν (Prm ω) N ^ 2) ∂P
      = ∫⁻ ω, liminf (fun m ↦ ENNReal.ofReal (cellSum Y Φ ν M N m (Prm ω) ^ 2)) atTop ∂P :=
        lintegral_congr_ae hsq_pt
    _ ≤ liminf (fun m ↦ ∫⁻ ω, ENNReal.ofReal (cellSum Y Φ ν M N m (Prm ω) ^ 2) ∂P) atTop :=
        lintegral_liminf_le' hm_cell
    _ ≤ ENNReal.ofReal ((N : ℝ) * C ^ 2 * ν.real Set.univ) :=
        Filter.liminf_le_of_frequently_le' (Eventually.of_forall fun m ↦
          lintegral_cellSum_sq_le hPrm hY_meas hΦ_meas hM hΦ_bd N m).frequently

/-- `ω ↦ compPoissonInt Y Φ ν (Prm ω) N` is `P`-a.e. measurable for every `N : ℕ`. -/
theorem aemeasurable_compPoissonInt
    {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z]
    {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [IsFiniteMeasure ν]
    (hPrm : IsPoissonRandomMeasure P Prm (nnvolume.prod ν))
    {Y : Measure (ℝ≥0 × Z) → ℝ → ℝ} {Φ : ℝ → Z → ℝ} {M C : ℝ} (hM : 0 ≤ M)
    (hY_meas : ∀ s ≥ (0 : ℝ), Measurable (fun μ ↦ Y μ s))
    (hY_causal : ∀ μ, IsSimpleJumpMeasure μ → ∀ T : ℝ≥0, ∀ s ∈ Icc (0 : ℝ) T,
      Y (μ.restrict (Ioc 0 T ×ˢ Set.univ)) s = Y μ s)
    (hY_bound : ∀ μ, IsSimpleJumpMeasure μ → ∀ s ≥ (0 : ℝ), |Y μ s| ≤ M)
    (hY_left : ∀ μ, IsSimpleJumpMeasure μ → ∀ s > (0 : ℝ), ∃ l, Tendsto (Y μ) (𝓝[<] s) (𝓝 l))
    (hY_ae_cont : ∀ μ, IsSimpleJumpMeasure μ →
      ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ContinuousAt (Y μ) s)
    (hΦ_meas : ∀ y, Measurable (Φ y))
    (hΦ_bd : ∀ y, |y| ≤ M → ∀ u, |Φ y u| ≤ C)
    (hΦ_cont : ∀ u, ContinuousOn (fun y ↦ Φ y u) (Icc (-M) M))
    (N : ℕ) :
    AEMeasurable (fun ω ↦ compPoissonInt Y Φ ν (Prm ω) N) P := by
  have hsimp_ae : ∀ᵐ ω ∂P, IsSimpleJumpMeasure (Prm ω) :=
    IsPoissonRandomMeasure.ae_isSimpleJumpMeasure hPrm
  have hpt : ∀ᵐ ω ∂P, Tendsto (fun m ↦ cellSum Y Φ ν M N m (Prm ω)) atTop
      (𝓝 (compPoissonInt Y Φ ν (Prm ω) N)) := by
    filter_upwards [hsimp_ae] with ω hω
    exact tendsto_cellSum_compPoissonInt hM hY_causal hY_bound hY_left hY_ae_cont
      hΦ_meas hΦ_bd hΦ_cont hω N
  exact (aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦
    ((measurable_cellSum hY_meas hΦ_meas ν M N m).comp hPrm.measurable).aestronglyMeasurable)
    hpt).aemeasurable

/-- **Strong law of large numbers for causal compensated Poisson jump integrals**: for any
`StandardBorelSpace` mark space `Z` with finite mark intensity `ν`, any causal, uniformly bounded,
left-limited, a.e.-continuous process `Y`, and any bounded, mark-measurable, state-continuous
kernel `Φ`, the time-averaged compensated Poisson integral `compPoissonInt Y Φ ν (Prm ω) t / t`
converges to `0` as `t → ∞` almost surely. -/
theorem ae_tendsto_causalCompensatedPoisson_div_zero
    {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z]
    {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [IsFiniteMeasure ν]
    (hPrm : IsPoissonRandomMeasure P Prm (nnvolume.prod ν))
    {Y : Measure (ℝ≥0 × Z) → ℝ → ℝ} {Φ : ℝ → Z → ℝ} {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hY_meas : ∀ s ≥ (0 : ℝ), Measurable (fun μ ↦ Y μ s))
    (hY_causal : ∀ μ, IsSimpleJumpMeasure μ → ∀ T : ℝ≥0, ∀ s ∈ Icc (0 : ℝ) T,
      Y (μ.restrict (Ioc 0 T ×ˢ Set.univ)) s = Y μ s)
    (hY_bound : ∀ μ, IsSimpleJumpMeasure μ → ∀ s ≥ (0 : ℝ), |Y μ s| ≤ M)
    (hY_left : ∀ μ, IsSimpleJumpMeasure μ → ∀ s > (0 : ℝ), ∃ l, Tendsto (Y μ) (𝓝[<] s) (𝓝 l))
    (hY_ae_cont : ∀ μ, IsSimpleJumpMeasure μ →
      ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ContinuousAt (Y μ) s)
    (hΦ_meas : ∀ y, Measurable (Φ y))
    (hΦ_bd : ∀ y, |y| ≤ M → ∀ u, |Φ y u| ≤ C)
    (hΦ_cont : ∀ u, ContinuousOn (fun y ↦ Φ y u) (Icc (-M) M)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ compPoissonInt Y Φ ν (Prm ω) t / t) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hPrm.isProbabilityMeasure
  have hsimp_ae : ∀ᵐ ω ∂P, IsSimpleJumpMeasure (Prm ω) :=
    IsPoissonRandomMeasure.ae_isSimpleJumpMeasure hPrm
  have hL2_nat (N : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (compPoissonInt Y Φ ν (Prm ω) N ^ 2) ∂P ≤
        ENNReal.ofReal ((N : ℝ) * C ^ 2 * ν.real Set.univ) :=
    lintegral_compPoissonInt_sq_le hPrm hM hY_meas hY_causal hY_bound hY_left hY_ae_cont
      hΦ_meas hΦ_bd hΦ_cont N
  have hcomp_meas (N : ℕ) :
      AEMeasurable (fun ω ↦ compPoissonInt Y Φ ν (Prm ω) N) P :=
    aemeasurable_compPoissonInt hPrm hM hY_meas hY_causal hY_bound hY_left hY_ae_cont
      hΦ_meas hΦ_bd hΦ_cont N
  have hsq_tend : ∀ᵐ ω ∂P,
      Tendsto (fun k : ℕ ↦ compPoissonInt Y Φ ν (Prm ω) (k ^ 2 : ℕ) / (k : ℝ) ^ 2) atTop (𝓝 0) := by
    have heps (n : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
        |compPoissonInt Y Φ ν (Prm ω) (k ^ 2 : ℕ)| / (k : ℝ) ^ 2 < ((n + 1 : ℕ) : ℝ)⁻¹ := by
      let ε : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
      have hε : 0 < ε := by positivity
      let A : ℕ → Set Ω := fun k ↦
        {ω | ε ≤ |compPoissonInt Y Φ ν (Prm ω) ((k + 1) ^ 2 : ℕ)| / ((k + 1) : ℝ) ^ 2}
      have hA_le (k : ℕ) : P (A k) ≤
          ENNReal.ofReal ((C ^ 2 * ν.real Set.univ / ε ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
        let N := (k + 1) ^ 2
        have hN_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
        have hsub : A k ⊆ {ω | ENNReal.ofReal (ε ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 4) ≤
            ENNReal.ofReal (compPoissonInt Y Φ ν (Prm ω) N ^ 2)} := by
          intro ω hω
          dsimp only [A, mem_ofPred_eq] at hω ⊢
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : ε * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ |compPoissonInt Y Φ ν (Prm ω) N| :=
            (le_div_iff₀ hN_pos).mp (by simpa only [Nat.cast_add, Nat.cast_one] using hω)
          calc
            ε ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 4 = (ε * ((k + 1 : ℕ) : ℝ) ^ 2) ^ 2 := by ring
            _ ≤ |compPoissonInt Y Φ ν (Prm ω) N| ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
            _ = compPoissonInt Y Φ ν (Prm ω) N ^ 2 := sq_abs _
        have hm_sq : AEMeasurable
            (fun ω ↦ ENNReal.ofReal (compPoissonInt Y Φ ν (Prm ω) N ^ 2)) P :=
          (ENNReal.continuous_ofReal.measurable.comp
            (continuous_pow 2).measurable).comp_aemeasurable (hcomp_meas N)
        have hc_pos : ENNReal.ofReal (ε ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 4) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        calc
          P (A k) ≤ P {ω | ENNReal.ofReal (ε ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 4) ≤
              ENNReal.ofReal (compPoissonInt Y Φ ν (Prm ω) N ^ 2)} := measure_mono hsub
          _ ≤ (∫⁻ ω, ENNReal.ofReal (compPoissonInt Y Φ ν (Prm ω) N ^ 2) ∂P) /
              ENNReal.ofReal (ε ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 4) :=
            meas_ge_le_lintegral_div hm_sq hc_pos ENNReal.ofReal_lt_top.ne
          _ ≤ ENNReal.ofReal ((N : ℝ) * C ^ 2 * ν.real Set.univ) /
              ENNReal.ofReal (ε ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 4) :=
            ENNReal.div_le_div_right (hL2_nat N) _
          _ = ENNReal.ofReal ((C ^ 2 * ν.real Set.univ / ε ^ 2) *
              (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
            rw [← ENNReal.ofReal_div_of_pos (by positivity)]
            congr 1
            simp only [N, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
            field_simp
      have hsum_ne_top : ∑' k : ℕ, P (A k) ≠ ∞ := by
        let g : ℕ → ℝ := fun k ↦
          (C ^ 2 * ν.real Set.univ / ε ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)
        have hsum_real : Summable g :=
          ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
            Nat.succ_injective).mul_left _
        have hsum_enn : (∑' k : ℕ, ((g k).toNNReal : ℝ≥0∞)) ≠ ∞ :=
          ENNReal.tsum_coe_ne_top_iff_summable.mpr hsum_real.toNNReal
        have hle_enn : ∑' k : ℕ, P (A k) ≤ ∑' k : ℕ, ((g k).toNNReal : ℝ≥0∞) :=
          tsum_le_tsum fun k ↦ by
            change P (A k) ≤ ENNReal.ofReal (g k)
            exact hA_le k
        exact ne_top_of_le_ne_top hsum_enn hle_enn
      have hbc := measure_limsup_atTop_eq_zero hsum_ne_top
      have hae_not : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ A k := by
        rw [ae_iff]
        have heq_set : {ω | ¬ ∀ᶠ k in atTop, ω ∉ A k} = limsup A atTop := by
          ext ω
          simp only [mem_ofPred_eq, Filter.not_eventually, not_not,
            Filter.mem_limsup_iff_frequently_mem]
        rw [heq_set]
        exact hbc
      filter_upwards [hae_not] with ω hω
      rw [eventually_atTop] at hω ⊢
      obtain ⟨K, hK⟩ := hω
      refine ⟨K + 1, fun k hk ↦ ?_⟩
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hnot := hK k' (by omega)
      dsimp only [A, mem_ofPred_eq] at hnot
      convert lt_of_not_ge hnot using 2
      push_cast
      rfl
    filter_upwards [ae_all_iff.mpr heps] with ω hω
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hω n)
    refine ⟨max K 1, fun k hk ↦ ?_⟩
    have hkK : K ≤ k := (le_max_left _ _).trans hk
    have hk_lt := hK k hkK
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
    exact hk_lt.trans (by simpa [one_div] using hn)
  let r : ℝ≥0 := (ν Set.univ).toNNReal
  let τ : Ω → Measure ℝ≥0 := fun ω ↦ (Prm ω).map Prod.fst
  have hτ : IsPoissonRandomMeasure P τ ((r : ℝ≥0∞) • nnvolume) :=
    isPoissonRandomMeasure_timeProj hPrm
  let X : ℕ → Ω → ℝ := fun n ω ↦ (⌊(τ ω (Ioc (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0))).toNNReal⌋₊ : ℝ)
  have hX_law (n : ℕ) : HasLaw (X n) ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) P := by
    have h1 := hτ.hasLaw_nat_count_Ioc_smul_nnvolume (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0)
    have hsub : ((n + 1 : ℕ) : ℝ≥0) - (n : ℝ≥0) = 1 := by push_cast; simp
    rw [hsub, mul_one] at h1
    exact (hasLaw_map (P := poissonMeasure r) Measurable.of_discrete.aemeasurable).comp h1
  have hX_int : Integrable (X 0) P :=
    (integrable_map_measure measurable_id.aestronglyMeasurable
      (hX_law 0).aemeasurable).mp ((hX_law 0).map_eq.symm ▸
        (memLp_id_map_cast_poissonMeasure r 1).integrable le_rfl)
  have hX_mean : ∫ ω, X 0 ω ∂P = ν.real Set.univ := by
    rw [integral_of_hasLaw_map_cast_poissonMeasure (hX_law 0), Measure.real_def]
    exact ENNReal.coe_toNNReal_eq_toReal _
  have hX_indep : Pairwise ((· ⟂ᵢ[P] ·) on X) := by
    have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ Ioc (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0)) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Ioc_disjoint_Ioc_of_le (by exact_mod_cast Nat.succ_le_of_lt hlt)
      · exact (Ioc_disjoint_Ioc_of_le (by exact_mod_cast Nat.succ_le_of_lt hgt)).symm
    have hi := hτ.iIndepFun_eval (fun _ ↦ measurableSet_Ioc) hdisj
    have hcomp := hi.comp (fun _ (x : ℝ≥0∞) ↦ (⌊x.toNNReal⌋₊ : ℝ)) (fun _ ↦ by fun_prop)
    exact fun i j hij ↦ hcomp.indepFun hij
  have hX_ident (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    (hX_law i).identDistrib (hX_law 0)
  have hslln_cnt := strong_law_ae_real X hX_int hX_indep hX_ident
  rw [hX_mean] at hslln_cnt
  have hcnt_tend : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦
      ((jumpCount (Prm ω) ((k + 1) ^ 2 : ℕ) - jumpCount (Prm ω) (k ^ 2 : ℕ) : ℕ) : ℝ) /
        (k : ℝ) ^ 2) atTop (𝓝 0) := by
    have hjump_sum (μ : Measure (ℝ≥0 × Z)) (hμ : IsSimpleJumpMeasure μ) (n : ℕ) :
        (jumpCount μ n : ℝ) = ∑ i ∈ Finset.range n,
          (⌊((μ.map Prod.fst) (Ioc (i : ℝ≥0) ((i + 1 : ℕ) : ℝ≥0))).toNNReal⌋₊ : ℝ) := by
      have hle_cnt : ∀ i ∈ Finset.range n,
          ((⌊((μ.map Prod.fst) (Ioc (i : ℝ≥0) ((i + 1 : ℕ) : ℝ≥0))).toNNReal⌋₊ : ℕ) : ℝ≥0∞) =
            (μ.map Prod.fst) (Ioc (i : ℝ≥0) ((i + 1 : ℕ) : ℝ≥0)) := by
        intro i _
        have : IsLocallyFiniteMeasure (μ.map Prod.fst) := hμ.2.1
        have hfin : (μ.map Prod.fst) (Ioc (i : ℝ≥0) ((i + 1 : ℕ) : ℝ≥0)) < ∞ :=
          (measure_mono Ioc_subset_Iic_self).trans_lt measure_Iic_lt_top
        obtain ⟨c, hc⟩ := hμ.2.2.1.exists_eq_natCast measurableSet_Ioc hfin
        rw [hc, ENNReal.toNNReal_natCast, Nat.floor_natCast]
      have hdisj : PairwiseDisjoint (Finset.range n : Set ℕ)
          (fun i ↦ Ioc (i : ℝ≥0) ((i + 1 : ℕ) : ℝ≥0)) := by
        intro i _ j _ hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Ioc_disjoint_Ioc_of_le (by exact_mod_cast Nat.succ_le_of_lt hlt)
        · exact (Ioc_disjoint_Ioc_of_le (by exact_mod_cast Nat.succ_le_of_lt hgt)).symm
      have hunion : (⋃ i ∈ Finset.range n, Ioc (i : ℝ≥0) ((i + 1 : ℕ) : ℝ≥0)) =
          Ioc (0 : ℝ≥0) (n : ℝ≥0) := by
        ext x
        simp only [mem_iUnion, mem_Ioc, exists_prop]
        constructor
        · rintro ⟨i, hi, h1, h2⟩
          exact ⟨lt_of_le_of_lt (zero_le (α := ℝ≥0)) h1,
            le_trans h2 (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi))⟩
        · rintro ⟨hx0, hxn⟩
          let k := Nat.ceil x
          have hk_pos : 0 < k := Nat.ceil_pos.mpr hx0
          refine ⟨k - 1, Finset.mem_range.mpr ?_, ?_, ?_⟩
          · have hk_le : k ≤ n := Nat.ceil_le.mpr hxn
            omega
          · by_contra! hle
            have := Nat.ceil_le.mpr hle
            omega
          · rw [Nat.sub_add_cancel hk_pos]
            exact Nat.le_ceil x
      have h0 : (μ.map Prod.fst) {0} = 0 := by
        rw [Measure.map_apply measurable_fst (measurableSet_singleton 0)]
        simpa [show Prod.fst ⁻¹' {(0 : ℝ≥0)} = ({0} ×ˢ Set.univ : Set (ℝ≥0 × Z)) by
          ext p; simp] using hμ.1
      have hunion0 : ({0} : Set ℝ≥0) ∪ Ioc (0 : ℝ≥0) (n : ℝ≥0) = Iic (n : ℝ≥0) := by
        ext t; simp only [mem_union, mem_singleton_iff, mem_Ioc, mem_Iic]
        constructor
        · rintro (rfl | h); exacts [zero_le, h.2]
        · intro h; exact (eq_or_lt_of_le (zero_le : 0 ≤ t)).imp Eq.symm fun ht ↦ ⟨ht, h⟩
      have hIoc_eq : (μ.map Prod.fst) (Ioc (0 : ℝ≥0) (n : ℝ≥0)) =
          (μ.map Prod.fst) (Iic (n : ℝ≥0)) := by
        have := measure_union (μ := μ.map Prod.fst) (s₁ := {0}) (s₂ := Ioc 0 (n : ℝ≥0))
          (by rw [Set.disjoint_singleton_left]; simp) measurableSet_Ioc
        rw [hunion0, h0, zero_add] at this
        exact this.symm
      have henn : (jumpCount μ n : ℝ≥0∞) =
          ((∑ i ∈ Finset.range n,
            ⌊((μ.map Prod.fst) (Ioc (i : ℝ≥0) ((i + 1 : ℕ) : ℝ≥0))).toNNReal⌋₊ : ℕ) : ℝ≥0∞) := by
        rw [hμ.jumpCount_eq_self, ← hIoc_eq, ← hunion,
          measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioc, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i hi ↦ (hle_cnt i hi).symm
      exact_mod_cast henn
    filter_upwards [hsimp_ae, hslln_cnt] with ω hω hlim
    have h1 : Tendsto (fun k : ℕ ↦ (jumpCount (Prm ω) (k ^ 2 : ℕ) : ℝ) / (k : ℝ) ^ 2)
        atTop (𝓝 (ν.real Set.univ)) := by
      have hsub := hlim.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      refine hsub.congr' (eventually_atTop.mpr ⟨1, fun k _ ↦ ?_⟩)
      dsimp only [Function.comp_apply]
      rw [hjump_sum (Prm ω) hω (k ^ 2)]
      simp only [X, τ, Nat.cast_pow]
    have h2 : Tendsto (fun k : ℕ ↦ (jumpCount (Prm ω) ((k + 1) ^ 2 : ℕ) : ℝ) / (k : ℝ) ^ 2)
        atTop (𝓝 (ν.real Set.univ)) := by
      have hsub := hlim.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_add_atTop_nat 1))
      have hratio : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ) ^ 2)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun k : ℕ ↦ (1 + (k : ℝ)⁻¹) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
          ((tendsto_const_nhds.add
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).pow 2)
        rw [add_zero, one_pow] at hinv
        refine hinv.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
        have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        push_cast
        field_simp [hk0]
      have hmul := hratio.mul hsub
      rw [one_mul] at hmul
      refine hmul.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hjump := hjump_sum (Prm ω) hω ((k + 1) ^ 2)
      dsimp only [Function.comp_apply] at *
      simp only [X, τ] at *
      rw [← hjump]
      push_cast
      field_simp [hk0]
    have hdiff := h2.sub h1
    rw [sub_self] at hdiff
    refine hdiff.congr' (eventually_atTop.mpr ⟨1, fun k _ ↦ ?_⟩)
    have hmono : jumpCount (Prm ω) (k ^ 2 : ℕ) ≤ jumpCount (Prm ω) ((k + 1) ^ 2 : ℕ) := by
      have : IsLocallyFiniteMeasure ((Prm ω).map Prod.fst) := hω.2.1
      have hle_m : ((Prm ω).map Prod.fst) (Iic ((k ^ 2 : ℕ) : ℝ≥0)) ≤
          ((Prm ω).map Prod.fst) (Iic (((k + 1) ^ 2 : ℕ) : ℝ≥0)) :=
        measure_mono (Iic_subset_Iic.mpr (by exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ k) 2))
      rw [← hω.jumpCount_eq_self, ← hω.jumpCount_eq_self] at hle_m
      exact_mod_cast hle_m
    rw [← sub_div, ← Nat.cast_sub hmono]
  filter_upwards [hsimp_ae, hsq_tend, hcnt_tend] with ω hω hsq hcnt
  let μ := Prm ω
  have hν_nn : 0 ≤ ν.real Set.univ := ENNReal.toReal_nonneg
  have hgap_tend : Tendsto (fun k : ℕ ↦
      (C * (jumpCount μ ((k + 1) ^ 2 : ℕ) - jumpCount μ (k ^ 2 : ℕ) : ℕ) +
        C * ν.real Set.univ * (2 * (k : ℝ) + 1)) / (k : ℝ) ^ 2) atTop (𝓝 0) := by
    have hlin : Tendsto (fun k : ℕ ↦ C * ν.real Set.univ * (2 * (k : ℝ) + 1) / (k : ℝ) ^ 2)
        atTop (𝓝 0) := by
      have hinv1 : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hcomb : Tendsto (fun k : ℕ ↦ C * ν.real Set.univ * (2 * (k : ℝ)⁻¹ + (k : ℝ)⁻¹ ^ 2))
          atTop (𝓝 (C * ν.real Set.univ * (2 * 0 + 0 ^ 2))) :=
        tendsto_const_nhds.mul ((tendsto_const_nhds.mul hinv1).add (hinv1.pow 2))
      rw [mul_zero, zero_pow two_ne_zero, add_zero, mul_zero] at hcomb
      refine hcomb.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      field_simp [hk0]
    have hcomb := (hcnt.const_mul C).add hlin
    rw [mul_zero, add_zero] at hcomb
    refine hcomb.congr (fun k ↦ by ring)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hsq (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hgap_tend (ε / 2) (half_pos hε)
  let K := max (max K₁ K₂) 1
  refine ⟨((K : ℝ) ^ 2), fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := by
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast le_max_right (max K₁ K₂) 1
    nlinarith
  let k : ℕ := Nat.floor (Real.sqrt t)
  have hk_ge_K : K ≤ k := Nat.le_floor (Real.le_sqrt_of_sq_le ht)
  have hk_pos : 0 < k := lt_of_lt_of_le (by exact_mod_cast (le_max_right (max K₁ K₂) 1)) hk_ge_K
  have hk_sq_le : (k : ℝ) ^ 2 ≤ t := by
    have h1 : (k : ℝ) ≤ Real.sqrt t := Nat.floor_le (Real.sqrt_nonneg t)
    calc
      (k : ℝ) ^ 2 ≤ (Real.sqrt t) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) h1 2
      _ = t := Real.sq_sqrt (by linarith)
  have ht_lt_succ : t < ((k + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : Real.sqrt t < k + 1 := Nat.lt_floor_add_one _
    calc
      t = (Real.sqrt t) ^ 2 := (Real.sq_sqrt (by linarith)).symm
      _ < ((k + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; exact pow_lt_pow_left₀ h1 (Real.sqrt_nonneg t) two_ne_zero
  have hk1 : K₁ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk_ge_K)
  have hk2 : K₂ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk_ge_K)
  have hsq_bd : |compPoissonInt Y Φ ν μ (k ^ 2 : ℕ)| / (k : ℝ) ^ 2 < ε / 2 := by
    have hd := hK₁ k hk1
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))] at hd
    exact hd
  have hgap_bd : (C * (jumpCount μ ((k + 1) ^ 2 : ℕ) - jumpCount μ (k ^ 2 : ℕ) : ℕ) +
      C * ν.real Set.univ * (2 * (k : ℝ) + 1)) / (k : ℝ) ^ 2 < ε / 2 := by
    have hd := hK₂ k hk2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (add_nonneg
      (mul_nonneg hC (Nat.cast_nonneg _))
      (mul_nonneg (mul_nonneg hC hν_nn) (by positivity))) (sq_nonneg _))] at hd
    exact hd
  have hdiff_bound : |compPoissonInt Y Φ ν μ t - compPoissonInt Y Φ ν μ (k ^ 2 : ℕ)| ≤
      C * (jumpCount μ ((k + 1) ^ 2 : ℕ) - jumpCount μ (k ^ 2 : ℕ) : ℕ) +
        C * ν.real Set.univ * (2 * (k : ℝ) + 1) := by
    let tnn : ℝ≥0 := t.toNNReal
    let knn : ℝ≥0 := (k ^ 2 : ℕ)
    let k1nn : ℝ≥0 := ((k + 1) ^ 2 : ℕ)
    have hknn_le : knn ≤ tnn :=
      (Real.le_toNNReal_iff_coe_le (by linarith)).mpr (by exact_mod_cast hk_sq_le)
    have htnn_le : tnn ≤ k1nn := Real.toNNReal_le_iff_le_coe.mpr (by exact_mod_cast ht_lt_succ.le)
    have hsplit_j :
        (∫ p in Ioc 0 tnn ×ˢ Set.univ, Φ (Function.leftLim (Y μ) (p.1 : ℝ)) p.2 ∂μ) -
          ∫ p in Ioc 0 knn ×ˢ Set.univ, Φ (Function.leftLim (Y μ) (p.1 : ℝ)) p.2 ∂μ =
          ∑ m_i ∈ Finset.range (jumpCount μ tnn) \ Finset.range (jumpCount μ knn),
            Option.elim (jumpMark μ m_i) (0 : ℝ)
              (fun u ↦ Φ (Function.leftLim (Y μ) ((jumpTimeNN μ m_i).toNNReal : ℝ)) u) := by
      rw [(hω.integral_Ioc_eq_finset_sum tnn _).2, (hω.integral_Ioc_eq_finset_sum knn _).2]
      have hmono_c : jumpCount μ knn ≤ jumpCount μ tnn := by
        have : IsLocallyFiniteMeasure (μ.map Prod.fst) := hω.2.1
        have hle_m := measure_mono (μ := μ.map Prod.fst) (Iic_subset_Iic.mpr hknn_le)
        rw [← hω.jumpCount_eq_self, ← hω.jumpCount_eq_self] at hle_m
        exact_mod_cast hle_m
      exact (Finset.sum_sdiff_eq_sub (Finset.range_mono hmono_c)).symm
    have hint_0t : IntervalIntegrable (fun s ↦ ∫ u, Φ (Y μ s) u ∂ν) volume 0 t :=
      integrableOn_integral_Y hM hY_bound hY_ae_cont hΦ_meas hΦ_bd hΦ_cont hω (by linarith)
    have hmem_k2 : ((k ^ 2 : ℕ) : ℝ) ∈ Set.uIcc 0 t :=
      Set.mem_uIcc.mpr (Or.inl ⟨Nat.cast_nonneg (k ^ 2), by exact_mod_cast hk_sq_le⟩)
    have hsplit_d :
        (∫ s in (0 : ℝ)..t, ∫ u, Φ (Y μ s) u ∂ν) -
          ∫ s in (0 : ℝ)..((k ^ 2 : ℕ) : ℝ), ∫ u, Φ (Y μ s) u ∂ν =
          ∫ s in ((k ^ 2 : ℕ) : ℝ)..t, ∫ u, Φ (Y μ s) u ∂ν := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_0t.mono_set (Set.uIcc_subset_uIcc_left hmem_k2))
        (hint_0t.mono_set (Set.uIcc_subset_uIcc_right hmem_k2))
      linarith
    have hcomp_eq : compPoissonInt Y Φ ν μ t - compPoissonInt Y Φ ν μ (k ^ 2 : ℕ) =
        ((∫ p in Ioc 0 tnn ×ˢ Set.univ, Φ (Function.leftLim (Y μ) (p.1 : ℝ)) p.2 ∂μ) -
          ∫ p in Ioc 0 knn ×ˢ Set.univ, Φ (Function.leftLim (Y μ) (p.1 : ℝ)) p.2 ∂μ) -
        ((∫ s in (0 : ℝ)..t, ∫ u, Φ (Y μ s) u ∂ν) -
          ∫ s in (0 : ℝ)..((k ^ 2 : ℕ) : ℝ), ∫ u, Φ (Y μ s) u ∂ν) := by
      dsimp only [compPoissonInt, tnn, knn]
      rw [show (((k ^ 2 : ℕ) : ℝ)).toNNReal = ((k ^ 2 : ℕ) : ℝ≥0) by
        rw [← NNReal.coe_natCast, Real.toNNReal_coe]]
      ring
    rw [hcomp_eq, hsplit_j, hsplit_d]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · have hterm_bd (m_i : ℕ)
          (hm_i : m_i ∈ Finset.range (jumpCount μ tnn) \ Finset.range (jumpCount μ knn)) :
          |Option.elim (jumpMark μ m_i) (0 : ℝ)
            (fun u ↦ Φ (Function.leftLim (Y μ) ((jumpTimeNN μ m_i).toNNReal : ℝ)) u)| ≤ C := by
        have hm_lt : jumpTimeNN μ m_i < ∞ :=
          ((hω.jumpTimeNN_le_iff m_i tnn).mpr
            (Finset.mem_range.mp (Finset.mem_sdiff.mp hm_i).1)).trans_lt (by simp)
        cases hmk : jumpMark μ m_i with
        | none => simp [hC]
        | some u =>
          simp only [Option.elim_some]
          have ht_pos : (0 : ℝ) < ((jumpTimeNN μ m_i).toNNReal : ℝ) := by
            have h0 : (0 : ℝ≥0∞) < ((jumpTimeNN μ m_i).toNNReal : ℝ≥0∞) := by
              rw [ENNReal.coe_toNNReal hm_lt.ne]; exact hω.jumpTimeNN_pos m_i
            exact_mod_cast h0
          obtain ⟨l, hl⟩ := hY_left μ hω _ ht_pos
          have hl_bd : |l| ≤ M := abs_le.mpr (isClosed_Icc.mem_of_tendsto hl
            (eventually_nhdsWithin_iff.mpr ((eventually_gt_nhds ht_pos).mono fun s hs _ ↦
              abs_le.mp (hY_bound μ hω s hs.le))))
          rw [leftLim_eq_of_tendsto hl]
          exact hΦ_bd l hl_bd u
      have hmono_c1 : jumpCount μ tnn ≤ jumpCount μ k1nn := by
        have : IsLocallyFiniteMeasure (μ.map Prod.fst) := hω.2.1
        have hle_m := measure_mono (μ := μ.map Prod.fst) (Iic_subset_Iic.mpr htnn_le)
        rw [← hω.jumpCount_eq_self, ← hω.jumpCount_eq_self] at hle_m
        exact_mod_cast hle_m
      have hmono_c2 : jumpCount μ knn ≤ jumpCount μ k1nn := by
        have : IsLocallyFiniteMeasure (μ.map Prod.fst) := hω.2.1
        have hle_m := measure_mono (μ := μ.map Prod.fst)
          (Iic_subset_Iic.mpr (hknn_le.trans htnn_le))
        rw [← hω.jumpCount_eq_self, ← hω.jumpCount_eq_self] at hle_m
        exact_mod_cast hle_m
      have hcard : (Finset.range (jumpCount μ tnn) \ Finset.range (jumpCount μ knn)).card ≤
          jumpCount μ ((k + 1) ^ 2 : ℕ) - jumpCount μ (k ^ 2 : ℕ) := by
        have hsub_f : Finset.range (jumpCount μ tnn) \ Finset.range (jumpCount μ knn) ⊆
            Finset.range (jumpCount μ k1nn) \ Finset.range (jumpCount μ knn) :=
          Finset.sdiff_subset_sdiff (Finset.range_mono hmono_c1) Subset.rfl
        refine (Finset.card_le_card hsub_f).trans_eq ?_
        rw [Finset.card_sdiff_of_subset (Finset.range_mono hmono_c2), Finset.card_range,
          Finset.card_range]
      calc
        |∑ m_i ∈ Finset.range (jumpCount μ tnn) \ Finset.range (jumpCount μ knn),
            Option.elim (jumpMark μ m_i) (0 : ℝ)
              (fun u ↦ Φ (Function.leftLim (Y μ) ((jumpTimeNN μ m_i).toNNReal : ℝ)) u)|
          ≤ ∑ m_i ∈ Finset.range (jumpCount μ tnn) \ Finset.range (jumpCount μ knn), C :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_bd)
        _ = C * (Finset.range (jumpCount μ tnn) \ Finset.range (jumpCount μ knn)).card := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ C * (jumpCount μ ((k + 1) ^ 2 : ℕ) - jumpCount μ (k ^ 2 : ℕ) : ℕ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hC
    · calc
        |∫ s in ((k ^ 2 : ℕ) : ℝ)..t, ∫ u, Φ (Y μ s) u ∂ν|
          ≤ ∫ s in ((k ^ 2 : ℕ) : ℝ)..t, C * ν.real Set.univ := by
            have hk_sq_le' : ((k ^ 2 : ℕ) : ℝ) ≤ t := by exact_mod_cast hk_sq_le
            refine (intervalIntegral.norm_integral_le_integral_norm hk_sq_le').trans
              (intervalIntegral.integral_mono_on hk_sq_le'
                (hint_0t.mono_set (Set.uIcc_subset_uIcc_right hmem_k2)).norm
                intervalIntegrable_const fun s hs ↦ ?_)
            calc
              |∫ u, Φ (Y μ s) u ∂ν| ≤ ∫ u, |Φ (Y μ s) u| ∂ν := abs_integral_le_integral_abs
              _ ≤ ∫ _, C ∂ν := integral_mono (Integrable.of_bound
                  (hΦ_meas _).aestronglyMeasurable C (ae_of_all _ fun u ↦ by
                    simpa [Real.norm_eq_abs] using hΦ_bd _ (hY_bound μ hω s
                      ((Nat.cast_nonneg _).trans hs.1)) u)).abs
                  (integrable_const _) fun u ↦ hΦ_bd _ (hY_bound μ hω s
                    ((Nat.cast_nonneg _).trans hs.1)) u
              _ = C * ν.real Set.univ := by
                rw [integral_const, smul_eq_mul, mul_comm, Measure.real_def]
        _ = C * ν.real Set.univ * (t - ((k ^ 2 : ℕ) : ℝ)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ C * ν.real Set.univ * (2 * (k : ℝ) + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC hν_nn)
            have ht_sub : t - ((k ^ 2 : ℕ) : ℝ) ≤ 2 * (k : ℝ) + 1 := by
              have h1 : ((k + 1 : ℕ) : ℝ) ^ 2 - ((k ^ 2 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by
                push_cast; ring
              linarith [ht_lt_succ]
            exact ht_sub
  change |compPoissonInt Y Φ ν μ t / t - 0| < ε
  rw [sub_zero, abs_div, abs_of_nonneg (by linarith : 0 ≤ t)]
  have h1 : |compPoissonInt Y Φ ν μ t| ≤
      |compPoissonInt Y Φ ν μ (k ^ 2 : ℕ)| +
        |compPoissonInt Y Φ ν μ t - compPoissonInt Y Φ ν μ (k ^ 2 : ℕ)| := by
    have htri := abs_add_le (compPoissonInt Y Φ ν μ (k ^ 2 : ℕ))
      (compPoissonInt Y Φ ν μ t - compPoissonInt Y Φ ν μ (k ^ 2 : ℕ))
    rw [add_sub_cancel] at htri
    simpa only [Nat.cast_pow] using htri
  calc
    |compPoissonInt Y Φ ν μ t| / t
      ≤ (|compPoissonInt Y Φ ν μ (k ^ 2 : ℕ)| +
          |compPoissonInt Y Φ ν μ t - compPoissonInt Y Φ ν μ (k ^ 2 : ℕ)|) / (k : ℝ) ^ 2 :=
        div_le_div₀ (by positivity) h1 (by positivity) hk_sq_le
    _ = |compPoissonInt Y Φ ν μ (k ^ 2 : ℕ)| / (k : ℝ) ^ 2 +
          |compPoissonInt Y Φ ν μ t - compPoissonInt Y Φ ν μ (k ^ 2 : ℕ)| / (k : ℝ) ^ 2 :=
        add_div _ _ _
    _ ≤ |compPoissonInt Y Φ ν μ (k ^ 2 : ℕ)| / (k : ℝ) ^ 2 +
          (C * (jumpCount μ ((k + 1) ^ 2 : ℕ) - jumpCount μ (k ^ 2 : ℕ) : ℕ) +
            C * ν.real Set.univ * (2 * (k : ℝ) + 1)) / (k : ℝ) ^ 2 :=
        add_le_add le_rfl (div_le_div_of_nonneg_right hdiff_bound (sq_nonneg _))
    _ < ε / 2 + ε / 2 := add_lt_add hsq_bd hgap_bd
    _ = ε := add_halves ε

end CausalSLLN

end Papers.arxiv_2112_14876
