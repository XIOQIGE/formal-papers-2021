module

public import Papers.arxiv_2112_14876.StochasticExtinction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Count

/-!
# Uniform Giry-Space Extinction Basin Trap

This module constructs positive basin radii `δ_S, δ_I, δ_R > 0` and a single `y`-independent
measurable Giry-space failure event `H_fail_trap : Set (Measure (ℝ≥0 × Z))` of Poisson probability
at most `1 / 2` outside which every trajectory starting in the disease-free basin satisfies
`sirJumpSol p ν ε μ y t 1 → 0` as `t → ∞` (`exists_uniform_extinction_basin_trap`).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2112_14876

/-! ### 1. Lipschitz Perturbation and Giry-Space Stay Bounds -/

section UniformTrap

private lemma abs_logJumpKernel_sub_le {Z : Type*} {ε : Z → ℝ} {B M₀ : ℝ}
    (hB_nn : 0 ≤ B) (hBM : B * M₀ < 1) (hε_bd : ∀ u, |ε u| ≤ B)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc 0 M₀) (hs₂ : s₂ ∈ Icc 0 M₀) (u : Z) :
    |logJumpKernel ε s₁ u - logJumpKernel ε s₂ u| ≤ (B / (1 - B * M₀)) * |s₁ - s₂| := by
  have hden_pos : 0 < 1 - B * M₀ := by linarith
  let L_val : ℝ := B / (1 - B * M₀)
  have hL_nn : 0 ≤ L_val := div_nonneg hB_nn hden_pos.le
  let L : ℝ≥0 := ⟨L_val, hL_nn⟩
  let f : ℝ → ℝ := fun s ↦ Real.log (1 + ε u * s)
  have hpos : ∀ s ∈ Icc 0 M₀, 0 < 1 + ε u * s := fun s hs ↦ by
    have hεu := abs_le.mp (hε_bd u)
    have hlo : -(B * M₀) ≤ ε u * s := by nlinarith [hs.1, hs.2]
    linarith
  have hf_diff : ∀ s ∈ Icc 0 M₀, HasDerivAt f (ε u / (1 + ε u * s)) s := fun s hs ↦ by
    have hlin : HasDerivAt (fun r ↦ 1 + ε u * r) (ε u) s := by
      simpa using ((hasDerivAt_id s).const_mul (ε u)).const_add 1
    exact hlin.log (hpos s hs).ne'
  have hderiv_le : ∀ s ∈ Icc 0 M₀, ‖deriv f s‖₊ ≤ L := fun s hs ↦ by
    rw [(hf_diff s hs).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_div,
      abs_of_pos (hpos s hs)]
    have hεu := abs_le.mp (hε_bd u)
    have hlo : 1 - B * M₀ ≤ 1 + ε u * s := by nlinarith [hs.1, hs.2]
    exact div_le_div₀ hB_nn (hε_bd u) hden_pos hlo
  have hlip : LipschitzOnWith L f (Icc 0 M₀) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun s hs ↦ (hf_diff s hs).differentiableAt)
      hderiv_le (convex_Icc 0 M₀)
  have hdist := hlip.dist_le_mul s₁ hs₁ s₂ hs₂
  rw [Real.dist_eq, Real.dist_eq] at hdist
  change |Real.log (1 + ε u * max s₁ 0) - Real.log (1 + ε u * max s₂ 0)| ≤ L_val * |s₁ - s₂|
  rw [max_eq_left hs₁.1, max_eq_left hs₂.1]
  exact hdist

private lemma compPoissonInt_const_eq_truncSetIntegral {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] {ε : Z → ℝ} (s₀ : ℝ) (hε : Measurable ε)
    (ν : Measure Z) {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) (t : ℝ) :
    compPoissonInt (fun _ _ ↦ s₀) (logJumpKernel ε) ν μ t =
      truncSetIntegral (Ioc 0 t.toNNReal ×ˢ Set.univ)
        (fun q : ℝ≥0 × Z ↦ logJumpKernel ε s₀ q.2) μ -
      t * ∫ u, logJumpKernel ε s₀ u ∂ν := by
  have hg_meas : Measurable (fun q : ℝ≥0 × Z ↦ logJumpKernel ε s₀ q.2) :=
    ((measurable_const.add (hε.mul_const (max s₀ 0))).log).comp measurable_snd
  have hfin : μ (Ioc 0 t.toNNReal ×ˢ Set.univ) < ⊤ := by
    have : IsLocallyFiniteMeasure (μ.map Prod.fst) := hμ.2.1
    rw [show (Ioc 0 t.toNNReal ×ˢ Set.univ : Set (ℝ≥0 × Z)) = Prod.fst ⁻¹' Ioc 0 t.toNNReal by
      ext q; simp, ← Measure.map_apply measurable_fst measurableSet_Ioc]
    exact (measure_mono Ioc_subset_Iic_self).trans_lt (measure_Iic_lt_top (μ := μ.map Prod.fst))
  have hint_on : IntegrableOn (fun q : ℝ≥0 × Z ↦ logJumpKernel ε s₀ q.2)
      (Ioc 0 t.toNNReal ×ˢ Set.univ) μ :=
    (hμ.integral_Ioc_eq_finset_sum t.toNNReal _).1
  rw [compPoissonInt_def, truncSetIntegral_eq_setIntegral hg_meas hfin hint_on]
  have hll : ∀ r : ℝ, Function.leftLim (fun _ : ℝ ↦ s₀) r = s₀ := fun r ↦
    leftLim_eq_of_tendsto tendsto_const_nhds
  simp_rw [hll]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]

private lemma abs_compPoissonInt_const_sub_nat_le {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] {ε : Z → ℝ} {B M₀ s₀ : ℝ}
    (hε : Measurable ε) (hB_nn : 0 ≤ B) (hBM : B * M₀ < 1) (hε_bd : ∀ u, |ε u| ≤ B)
    (hs₀ : s₀ ∈ Icc 0 M₀) {ν : Measure Z} [IsFiniteMeasure ν]
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) {a b : ℕ} (hab : a ≤ b)
    {t : ℝ} (ht : t ∈ Icc (a : ℝ) (b : ℝ)) :
    let C := max |Real.log (1 - B * M₀)| |Real.log (1 + B * M₀)|
    |compPoissonInt (fun _ _ ↦ s₀) (logJumpKernel ε) ν μ t -
        compPoissonInt (fun _ _ ↦ s₀) (logJumpKernel ε) ν μ (a : ℝ)| ≤
      C * (⌊((μ.map Prod.fst) (Ioc (a : ℝ≥0) (b : ℝ≥0))).toNNReal⌋₊ : ℝ) +
        C * ν.real Set.univ * ((b : ℝ) - (a : ℝ)) := by
  intro C
  have hden_pos : 0 < 1 - B * M₀ := by linarith
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (le_max_left _ _)
  have hν_nn : 0 ≤ ν.real Set.univ := ENNReal.toReal_nonneg
  have ht_nn : 0 ≤ t := (Nat.cast_nonneg a).trans ht.1
  let tnn : ℝ≥0 := t.toNNReal
  let ann : ℝ≥0 := (a : ℝ≥0)
  let bnn : ℝ≥0 := (b : ℝ≥0)
  have hann_le : ann ≤ tnn := (Real.le_toNNReal_iff_coe_le ht_nn).mpr ht.1
  have htnn_le : tnn ≤ bnn := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have hab_nn : ann ≤ bnn := Nat.cast_le.mpr hab
  have hpt_bd (u : Z) : |logJumpKernel ε s₀ u| ≤ C := by
    have hεu := abs_le.mp (hε_bd u)
    have hlo : 1 - B * M₀ ≤ 1 + ε u * s₀ := by nlinarith [hs₀.1, hs₀.2]
    have hhi : 1 + ε u * s₀ ≤ 1 + B * M₀ := by nlinarith [hs₀.1, hs₀.2]
    have hlog_lo : Real.log (1 - B * M₀) ≤ Real.log (1 + ε u * s₀) :=
      Real.log_le_log hden_pos hlo
    have hlog_hi : Real.log (1 + ε u * s₀) ≤ Real.log (1 + B * M₀) :=
      Real.log_le_log (lt_of_lt_of_le hden_pos hlo) hhi
    change |Real.log (1 + ε u * max s₀ 0)| ≤ C
    rw [max_eq_left hs₀.1, abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : -C ≤ -|Real.log (1 - B * M₀)| := neg_le_neg (le_max_left _ _)
      linarith [neg_abs_le (Real.log (1 - B * M₀))]
    · have h2 : |Real.log (1 + B * M₀)| ≤ C := le_max_right _ _
      linarith [le_abs_self (Real.log (1 + B * M₀))]
  have hll : ∀ r : ℝ, Function.leftLim (fun _ : ℝ ↦ s₀) r = s₀ := fun r ↦
    leftLim_eq_of_tendsto tendsto_const_nhds
  have hcomp_eq :
      compPoissonInt (fun _ _ ↦ s₀) (logJumpKernel ε) ν μ t -
        compPoissonInt (fun _ _ ↦ s₀) (logJumpKernel ε) ν μ (a : ℝ) =
      ((∫ q in Ioc 0 tnn ×ˢ Set.univ, logJumpKernel ε s₀ q.2 ∂μ) -
        ∫ q in Ioc 0 ann ×ˢ Set.univ, logJumpKernel ε s₀ q.2 ∂μ) -
      (t - (a : ℝ)) * ∫ u, logJumpKernel ε s₀ u ∂ν := by
    simp only [compPoissonInt_def, hll, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      tnn, ann, show ((a : ℝ)).toNNReal = (a : ℝ≥0) by rw [← NNReal.coe_natCast, Real.toNNReal_coe]]
    ring
  have hsplit_j :
      (∫ q in Ioc 0 tnn ×ˢ Set.univ, logJumpKernel ε s₀ q.2 ∂μ) -
        ∫ q in Ioc 0 ann ×ˢ Set.univ, logJumpKernel ε s₀ q.2 ∂μ =
      ∑ m_i ∈ Finset.range (jumpCount μ tnn) \ Finset.range (jumpCount μ ann),
        Option.elim (jumpMark μ m_i) (0 : ℝ) (fun u ↦ logJumpKernel ε s₀ u) := by
    rw [(hμ.integral_Ioc_eq_finset_sum tnn _).2, (hμ.integral_Ioc_eq_finset_sum ann _).2]
    have hmono_c : jumpCount μ ann ≤ jumpCount μ tnn := by
      have : IsLocallyFiniteMeasure (μ.map Prod.fst) := hμ.2.1
      have hle_m := measure_mono (μ := μ.map Prod.fst) (Iic_subset_Iic.mpr hann_le)
      rw [← hμ.jumpCount_eq_self, ← hμ.jumpCount_eq_self] at hle_m
      exact_mod_cast hle_m
    exact (Finset.sum_sdiff_eq_sub (Finset.range_mono hmono_c)).symm
  have hcount_diff : jumpCount μ bnn - jumpCount μ ann =
      ⌊((μ.map Prod.fst) (Ioc ann bnn)).toNNReal⌋₊ := by
    have : IsLocallyFiniteMeasure (μ.map Prod.fst) := hμ.2.1
    have hsplit_m : (μ.map Prod.fst) (Iic ann) + (μ.map Prod.fst) (Ioc ann bnn) =
        (μ.map Prod.fst) (Iic bnn) := by
      rw [← measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
        Iic_union_Ioc_eq_Iic hab_nn]
    rw [← hμ.jumpCount_eq_self ann, ← hμ.jumpCount_eq_self bnn] at hsplit_m
    obtain ⟨k, hk⟩ := hμ.2.2.1.exists_eq_natCast measurableSet_Ioc
      ((measure_mono Ioc_subset_Iic_self).trans_lt (measure_Iic_lt_top (μ := μ.map Prod.fst)))
    rw [hk] at hsplit_m ⊢
    simp only [ENNReal.toNNReal_natCast, Nat.floor_natCast]
    have hnat : jumpCount μ ann + k = jumpCount μ bnn := by exact_mod_cast hsplit_m
    omega
  rw [hcomp_eq, hsplit_j]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · have hmono_c1 : jumpCount μ tnn ≤ jumpCount μ bnn := by
      have : IsLocallyFiniteMeasure (μ.map Prod.fst) := hμ.2.1
      have hle_m := measure_mono (μ := μ.map Prod.fst) (Iic_subset_Iic.mpr htnn_le)
      rw [← hμ.jumpCount_eq_self, ← hμ.jumpCount_eq_self] at hle_m
      exact_mod_cast hle_m
    have hmono_c2 : jumpCount μ ann ≤ jumpCount μ bnn := by
      have : IsLocallyFiniteMeasure (μ.map Prod.fst) := hμ.2.1
      have hle_m := measure_mono (μ := μ.map Prod.fst) (Iic_subset_Iic.mpr hab_nn)
      rw [← hμ.jumpCount_eq_self, ← hμ.jumpCount_eq_self] at hle_m
      exact_mod_cast hle_m
    have hcard : (Finset.range (jumpCount μ tnn) \ Finset.range (jumpCount μ ann)).card ≤
        jumpCount μ bnn - jumpCount μ ann := by
      refine (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.range_mono hmono_c1)
        Subset.rfl)).trans_eq ?_
      rw [Finset.card_sdiff_of_subset (Finset.range_mono hmono_c2), Finset.card_range,
        Finset.card_range]
    calc
      |∑ m_i ∈ Finset.range (jumpCount μ tnn) \ Finset.range (jumpCount μ ann),
          Option.elim (jumpMark μ m_i) (0 : ℝ) (fun u ↦ logJumpKernel ε s₀ u)|
        ≤ ∑ _ ∈ Finset.range (jumpCount μ tnn) \ Finset.range (jumpCount μ ann), C :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m_i _ ↦ by
            cases jumpMark μ m_i with
            | none => simp [hC_nn]
            | some u => simpa using hpt_bd u)
      _ = C * (Finset.range (jumpCount μ tnn) \ Finset.range (jumpCount μ ann)).card := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ C * (jumpCount μ bnn - jumpCount μ ann : ℕ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hC_nn
      _ = C * (⌊((μ.map Prod.fst) (Ioc ann bnn)).toNNReal⌋₊ : ℝ) := by rw [hcount_diff]
  · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hint_bd : |∫ u, logJumpKernel ε s₀ u ∂ν| ≤ C * ν.real Set.univ := by
      have hint_k : Integrable (fun u ↦ logJumpKernel ε s₀ u) ν :=
        Integrable.of_bound ((measurable_const.add
          (hε.mul_const (max s₀ 0))).log).aestronglyMeasurable C
          (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hpt_bd u)
      calc
        |∫ u, logJumpKernel ε s₀ u ∂ν|
          ≤ ∫ u, |logJumpKernel ε s₀ u| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ _, C ∂ν := integral_mono hint_k.abs (integrable_const C) hpt_bd
        _ = C * ν.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm, Measure.real_def]
    calc
      (t - (a : ℝ)) * |∫ u, logJumpKernel ε s₀ u ∂ν|
        ≤ ((b : ℝ) - (a : ℝ)) * (C * ν.real Set.univ) :=
          mul_le_mul (sub_le_sub_right ht.2 _) hint_bd (abs_nonneg _)
            (sub_nonneg.mpr (Nat.cast_le.mpr hab))
      _ = C * ν.real Set.univ * ((b : ℝ) - (a : ℝ)) := by ring

private lemma abs_compPoissonInt_sub_const_le {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsNonneg) {ν : Measure Z} [IsFiniteMeasure ν]
    {ε : Z → ℝ} {B M₀ s₀ δ₁ : ℝ} (hM₀ : p.θ / p.η ≤ M₀)
    (hε : Measurable ε) (hB_nn : 0 ≤ B) (hBM : B * M₀ < 1) (hε_bd : ∀ u, |ε u| ≤ B)
    (hs₀ : s₀ ∈ Icc 0 M₀) (hδ₁_nn : 0 ≤ δ₁)
    {y : Fin 3 → ℝ} (hy_nn : y ∈ nonnegOrthant3) (hyM : totalPop y ≤ M₀)
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) {t : ℝ} (ht : 0 ≤ t)
    (hclose : ∀ s ∈ Ico 0 t, |sirJumpSol p ν ε μ y s 0 - s₀| ≤ δ₁) :
    let SProc : Measure (ℝ≥0 × Z) → ℝ → ℝ := fun μ' s ↦ sirJumpSol p ν ε μ' y s 0
    let L_lip : ℝ := B / (1 - B * M₀)
    |compPoissonInt SProc (logJumpKernel ε) ν μ t -
        compPoissonInt (fun _ _ ↦ s₀) (logJumpKernel ε) ν μ t| ≤
      L_lip * δ₁ * ((jumpCount μ t.toNNReal : ℝ) + ν.real Set.univ * t) := by
  intro SProc L_lip
  have hden_pos : 0 < 1 - B * M₀ := by linarith
  have hL_nn : 0 ≤ L_lip := div_nonneg hB_nn hden_pos.le
  have hMy_le : max (totalPop y) (p.θ / p.η) ≤ M₀ := max_le hyM hM₀
  have hbound_y : HasJumpPositivityBound ε (max (totalPop y) (p.θ / p.η)) :=
    ⟨hε, B, hB_nn, (mul_le_mul_of_nonneg_left hMy_le hB_nn).trans_lt hBM, hε_bd⟩
  have hM₀_nn : 0 ≤ M₀ := hs₀.1.trans hs₀.2
  let C := max |Real.log (1 - B * M₀)| |Real.log (1 + B * M₀)|
  have hpt_bd : ∀ s ∈ Icc 0 M₀, ∀ u : Z, |logJumpKernel ε s u| ≤ C := by
    intro s hs u
    have hεu := abs_le.mp (hε_bd u)
    have hlo : 1 - B * M₀ ≤ 1 + ε u * s := by nlinarith [hs.1, hs.2]
    have hhi : 1 + ε u * s ≤ 1 + B * M₀ := by nlinarith [hs.1, hs.2]
    have hlog_lo : Real.log (1 - B * M₀) ≤ Real.log (1 + ε u * s) :=
      Real.log_le_log hden_pos hlo
    have hlog_hi : Real.log (1 + ε u * s) ≤ Real.log (1 + B * M₀) :=
      Real.log_le_log (lt_of_lt_of_le hden_pos hlo) hhi
    change |Real.log (1 + ε u * max s 0)| ≤ C
    rw [max_eq_left hs.1, abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : -C ≤ -|Real.log (1 - B * M₀)| := neg_le_neg (le_max_left _ _)
      linarith [neg_abs_le (Real.log (1 - B * M₀))]
    · have h2 : |Real.log (1 + B * M₀)| ≤ C := le_max_right _ _
      linarith [le_abs_self (Real.log (1 + B * M₀))]
  have hll_const : ∀ r : ℝ, Function.leftLim (fun _ : ℝ ↦ s₀) r = s₀ := fun r ↦
    leftLim_eq_of_tendsto tendsto_const_nhds
  have hint_0t : IntervalIntegrable (fun s ↦ ∫ u, logJumpKernel ε (SProc μ s) u ∂ν) volume 0 t := by
    let safeK : (Fin 3 → ℝ) → ℝ := fun z ↦ ∫ u, logJumpKernel ε (min (max (z 0) 0) M₀) u ∂ν
    have hc_safe : ContinuousOn safeK nonnegOrthant3 := by
      refine continuousOn_of_dominated
        (fun z _ ↦ ((measurable_const.add
          (hε.mul_const (max (min (max (z 0) 0) M₀) 0))).log).aestronglyMeasurable)
        (fun z _ ↦ ae_of_all _ fun u ↦ ?_)
        (integrable_const C)
        (ae_of_all _ fun u ↦ ?_)
      · rw [Real.norm_eq_abs]
        exact hpt_bd _ ⟨le_min (le_max_right _ _) hM₀_nn, min_le_right _ _⟩ u
      · have hcl : ContinuousOn (fun z : Fin 3 → ℝ ↦ max (min (max (z 0) 0) M₀) 0)
            nonnegOrthant3 :=
          ((((continuous_apply 0).max continuous_const).min continuous_const).max
            continuous_const).continuousOn
        have harg : ContinuousOn (fun z : Fin 3 → ℝ ↦ 1 + ε u * max (min (max (z 0) 0) M₀) 0)
            nonnegOrthant3 :=
          continuousOn_const.add (continuousOn_const.mul hcl)
        exact harg.log fun z _ ↦ by
          have hεu := abs_le.mp (hε_bd u)
          have hlo : 1 - B * M₀ ≤ 1 + ε u * max (min (max (z 0) 0) M₀) 0 := by
            nlinarith [le_max_right (min (max (z 0) 0) M₀) 0,
              max_le (min_le_right (max (z 0) 0) M₀) hM₀_nn]
          linarith
    refine (intervalIntegrable_piecewise_sirJumpSol (ν := ν) hp hy_nn hbound_y hμ hc_safe ht).congr
      fun s hs ↦ ?_
    rw [uIoc_of_le ht] at hs
    have hYs := hμ.sirJumpSol_mem_nonnegOrthant3 hp ν hy_nn hbound_y hs.1.le
    have hYs0_M : SProc μ s ≤ M₀ :=
      ((coord_le_totalPop_of_mem_nonnegOrthant3 hYs.1 0).trans hYs.2).trans hMy_le
    dsimp only [safeK, SProc]
    rw [max_eq_left (hYs.1 0), min_eq_left hYs0_M]
  have hcomp_eq :
      compPoissonInt SProc (logJumpKernel ε) ν μ t -
        compPoissonInt (fun _ _ ↦ s₀) (logJumpKernel ε) ν μ t =
      ((∫ q in Ioc 0 t.toNNReal ×ˢ Set.univ,
          logJumpKernel ε (Function.leftLim (SProc μ) (q.1 : ℝ)) q.2 ∂μ) -
        ∫ q in Ioc 0 t.toNNReal ×ˢ Set.univ, logJumpKernel ε s₀ q.2 ∂μ) -
      ∫ s in (0 : ℝ)..t,
        ((∫ u, logJumpKernel ε (SProc μ s) u ∂ν) - ∫ u, logJumpKernel ε s₀ u ∂ν) := by
    simp only [compPoissonInt_def, hll_const]
    rw [intervalIntegral.integral_sub hint_0t intervalIntegrable_const]
    ring
  rw [hcomp_eq]
  refine (abs_sub _ _).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [(hμ.integral_Ioc_eq_finset_sum t.toNNReal _).2,
      (hμ.integral_Ioc_eq_finset_sum t.toNNReal _).2, ← Finset.sum_sub_distrib]
    calc
      |∑ k ∈ Finset.range (jumpCount μ t.toNNReal),
          (Option.elim (jumpMark μ k) (0 : ℝ)
            (fun u ↦ logJumpKernel ε
              (Function.leftLim (SProc μ) ((jumpTimeNN μ k).toNNReal : ℝ)) u) -
          Option.elim (jumpMark μ k) (0 : ℝ) (fun u ↦ logJumpKernel ε s₀ u))|
        ≤ ∑ _ ∈ Finset.range (jumpCount μ t.toNNReal), L_lip * δ₁ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          cases jumpMark μ k with
          | none => simp [mul_nonneg hL_nn hδ₁_nn]
          | some u =>
            simp only [Option.elim_some]
            have hk_le : jumpTimeNN μ k ≤ t.toNNReal :=
              (hμ.jumpTimeNN_le_iff k t.toNNReal).mpr (Finset.mem_range.mp hk)
            have hk_fin : jumpTimeNN μ k < ∞ := hk_le.trans_lt (by simp)
            let tk : ℝ := ((jumpTimeNN μ k).toNNReal : ℝ)
            have htk_pos : 0 < tk := by
              have h0 : (0 : ℝ≥0∞) < ((jumpTimeNN μ k).toNNReal : ℝ≥0∞) := by
                rw [ENNReal.coe_toNNReal hk_fin.ne]; exact hμ.jumpTimeNN_pos k
              exact_mod_cast h0
            have htk_le : tk ≤ t := by
              have hnn : (jumpTimeNN μ k).toNNReal ≤ t.toNNReal := by
                rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hk_fin.ne]; exact hk_le
              calc
                tk ≤ (t.toNNReal : ℝ) := by exact_mod_cast hnn
                _ = t := Real.coe_toNNReal t ht
            obtain ⟨l, hl⟩ := hμ.tendsto_sirJumpSol_nhdsLT hp ν hy_nn hbound_y htk_pos
            have hl0 : Tendsto (SProc μ) (𝓝[<] tk) (𝓝 (l 0)) :=
              (continuous_apply 0).continuousAt.tendsto.comp hl
            have hl0_icc : l 0 ∈ Icc 0 M₀ := by
              refine isClosed_Icc.mem_of_tendsto hl0
                (eventually_nhdsWithin_iff.mpr ((eventually_gt_nhds htk_pos).mono fun s hs _ ↦ ?_))
              have hYs := hμ.sirJumpSol_mem_nonnegOrthant3 hp ν hy_nn hbound_y hs.le
              exact ⟨hYs.1 0,
                ((coord_le_totalPop_of_mem_nonnegOrthant3 hYs.1 0).trans hYs.2).trans hMy_le⟩
            have hl0_close : |l 0 - s₀| ≤ δ₁ := by
              have hclosed : IsClosed {z : ℝ | |z - s₀| ≤ δ₁} :=
                isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
                  continuous_const
              refine hclosed.mem_of_tendsto hl0 (eventually_nhdsWithin_iff.mpr
                ((eventually_gt_nhds htk_pos).mono fun s hs hlt ↦ ?_))
              exact hclose s ⟨hs.le, hlt.trans_le htk_le⟩
            rw [leftLim_eq_of_tendsto hl0]
            exact (abs_logJumpKernel_sub_le hB_nn hBM hε_bd hl0_icc hs₀ u).trans
              (mul_le_mul_of_nonneg_left hl0_close hL_nn)
      _ = L_lip * δ₁ * (jumpCount μ t.toNNReal : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  · let g : ℝ → ℝ := fun s ↦
      if s < t then (∫ u, logJumpKernel ε (SProc μ s) u ∂ν) - ∫ u, logJumpKernel ε s₀ u ∂ν else 0
    have hint_diff : IntervalIntegrable
        (fun s ↦ (∫ u, logJumpKernel ε (SProc μ s) u ∂ν) - ∫ u, logJumpKernel ε s₀ u ∂ν)
        volume 0 t := hint_0t.sub intervalIntegrable_const
    have hae_g : ∀ᵐ s ∂volume, s ∈ uIoc 0 t →
        (∫ u, logJumpKernel ε (SProc μ s) u ∂ν) - ∫ u, logJumpKernel ε s₀ u ∂ν = g s := by
      have hne : ∀ᵐ s ∂volume, s ≠ t := compl_mem_ae_iff.mpr (measure_singleton t)
      filter_upwards [hne] with s hst hs_mem
      rw [uIoc_of_le ht] at hs_mem
      simp only [g, ite_eq_left (lt_of_le_of_ne hs_mem.2 hst)]
    have heq_g : ∫ s in (0 : ℝ)..t,
        ((∫ u, logJumpKernel ε (SProc μ s) u ∂ν) - ∫ u, logJumpKernel ε s₀ u ∂ν) =
        ∫ s in (0 : ℝ)..t, g s :=
      intervalIntegral.integral_congr_ae hae_g
    have hint_g : IntervalIntegrable g volume 0 t :=
      hint_diff.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae_g)
    rw [heq_g]
    calc
      |∫ s in (0 : ℝ)..t, g s|
        ≤ ∫ s in (0 : ℝ)..t, |g s| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := g) ht
      _ ≤ ∫ _ in (0 : ℝ)..t, L_lip * δ₁ * ν.real Set.univ := by
          refine intervalIntegral.integral_mono_on ht hint_g.norm intervalIntegrable_const
            fun s hs ↦ ?_
          dsimp only [g]
          split_ifs with hlt
          · have hYs := hμ.sirJumpSol_mem_nonnegOrthant3 hp ν hy_nn hbound_y hs.1
            have hYs0_icc : SProc μ s ∈ Icc 0 M₀ := ⟨hYs.1 0,
              ((coord_le_totalPop_of_mem_nonnegOrthant3 hYs.1 0).trans hYs.2).trans hMy_le⟩
            have hint1 : Integrable (fun u ↦ logJumpKernel ε (SProc μ s) u) ν :=
              Integrable.of_bound ((measurable_const.add
                (hε.mul_const (max (SProc μ s) 0))).log).aestronglyMeasurable C
                (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hpt_bd _ hYs0_icc u)
            have hint2 : Integrable (fun u ↦ logJumpKernel ε s₀ u) ν :=
              Integrable.of_bound ((measurable_const.add
                (hε.mul_const (max s₀ 0))).log).aestronglyMeasurable C
                (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hpt_bd _ hs₀ u)
            rw [← integral_sub hint1 hint2]
            calc
              |∫ u, (logJumpKernel ε (SProc μ s) u - logJumpKernel ε s₀ u) ∂ν|
                ≤ ∫ u, |logJumpKernel ε (SProc μ s) u - logJumpKernel ε s₀ u| ∂ν :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ _, L_lip * δ₁ ∂ν := integral_mono (hint1.sub hint2).abs (integrable_const _)
                  fun u ↦ (abs_logJumpKernel_sub_le hB_nn hBM hε_bd hYs0_icc hs₀ u).trans
                    (mul_le_mul_of_nonneg_left (hclose s ⟨hs.1, hlt⟩) hL_nn)
              _ = L_lip * δ₁ * ν.real Set.univ := by
                  rw [integral_const, smul_eq_mul, mul_comm, Measure.real_def]
          · simp only [abs_zero]
            exact mul_nonneg (mul_nonneg hL_nn hδ₁_nn) ENNReal.toReal_nonneg
      _ = L_lip * δ₁ * (ν.real Set.univ * t) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
          ring

private lemma stay_sum_term_le' {C lam K_tot a_sl B_stay : ℝ}
    (hlam : 0 ≤ lam) (hK : K_tot = C ^ 2 * lam + 36 * C ^ 2 * (lam ^ 2 + lam) + 1) (k : ℕ) :
    (((k : ℝ) ^ 2) * C ^ 2 * lam) / (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2 +
      (2 * C ^ 2 * ((2 * ((2 * (k : ℝ) + 1) * lam) ^ 2) + (2 * (k : ℝ) + 1) * lam)) /
        (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2 ≤
      (K_tot * max ((k : ℝ) ^ 2) 1) / (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2 := by
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hk_le : (k : ℝ) ^ 2 ≤ max ((k : ℝ) ^ 2) 1 := le_max_left _ _
  have hm_pos : 0 < max ((k : ℝ) ^ 2) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h2k1_sq : (2 * (k : ℝ) + 1) ^ 2 ≤ 9 * max ((k : ℝ) ^ 2) 1 := by
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      rw [max_eq_left (by nlinarith : (1 : ℝ) ≤ (k : ℝ) ^ 2)]
      nlinarith
  have h2k1_lin : 2 * (k : ℝ) + 1 ≤ 3 * max ((k : ℝ) ^ 2) 1 := by
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      rw [max_eq_left (by nlinarith : (1 : ℝ) ≤ (k : ℝ) ^ 2)]
      nlinarith
  have h1 : ((k : ℝ) ^ 2) * C ^ 2 * lam ≤ (C ^ 2 * lam) * max ((k : ℝ) ^ 2) 1 := by
    have heq : ((k : ℝ) ^ 2) * C ^ 2 * lam = (C ^ 2 * lam) * (k : ℝ) ^ 2 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hk_le (mul_nonneg (sq_nonneg C) hlam)
  have h2 : 2 * C ^ 2 * ((2 * ((2 * (k : ℝ) + 1) * lam) ^ 2) + (2 * (k : ℝ) + 1) * lam) ≤
      (36 * C ^ 2 * (lam ^ 2 + lam)) * max ((k : ℝ) ^ 2) 1 := by
    have ha : 2 * ((2 * (k : ℝ) + 1) * lam) ^ 2 = 2 * lam ^ 2 * (2 * (k : ℝ) + 1) ^ 2 := by ring
    rw [ha]
    have hb : 2 * lam ^ 2 * (2 * (k : ℝ) + 1) ^ 2 + (2 * (k : ℝ) + 1) * lam ≤
        (18 * lam ^ 2 + 3 * lam) * max ((k : ℝ) ^ 2) 1 := by
      nlinarith [sq_nonneg lam, hm_pos]
    have hc : (18 * lam ^ 2 + 3 * lam) * max ((k : ℝ) ^ 2) 1 ≤
        (18 * (lam ^ 2 + lam)) * max ((k : ℝ) ^ 2) 1 := by
      nlinarith [hm_pos]
    nlinarith [sq_nonneg C, sq_nonneg lam, hm_pos]
  rw [hK]
  nlinarith [hm_pos]

private lemma stay_head_term_le' {K_tot a_sl B_stay : ℝ} {N_cut k : ℕ}
    (hK_pos : 0 < K_tot) (ha_nn : 0 ≤ a_sl) (hN1_nat : 1 ≤ N_cut) (hk : k < N_cut)
    (hB_def : B_stay = 2 * Real.sqrt ((N_cut : ℝ) ^ 3 * K_tot / (1 / 16) + 1) + 2) :
    (K_tot * max ((k : ℝ) ^ 2) 1) / (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2 ≤
      (1 / 16 : ℝ) / (N_cut : ℝ) := by
  have hN_pos : (0 : ℝ) < N_cut := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN1_nat)
  have hk_lt_N : (k : ℝ) ≤ (N_cut : ℝ) := by exact_mod_cast hk.le
  have hN1 : (1 : ℝ) ≤ N_cut := by exact_mod_cast hN1_nat
  have hmax_le : max ((k : ℝ) ^ 2) 1 ≤ (N_cut : ℝ) ^ 2 :=
    max_le (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_lt_N 2) (by nlinarith)
  have hB_pos : 0 < B_stay := by rw [hB_def]; positivity
  have hden_ge : (B_stay / 2) ^ 2 ≤ (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by positivity)) 2
  have hB_sq : (N_cut : ℝ) ^ 3 * K_tot / (1 / 16) + 1 ≤ (B_stay / 2) ^ 2 := by
    have h1 : Real.sqrt ((N_cut : ℝ) ^ 3 * K_tot / (1 / 16) + 1) ≤ B_stay / 2 := by
      rw [hB_def]; linarith
    calc
      (N_cut : ℝ) ^ 3 * K_tot / (1 / 16) + 1
        = Real.sqrt ((N_cut : ℝ) ^ 3 * K_tot / (1 / 16) + 1) ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
      _ ≤ (B_stay / 2) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hnum_le : K_tot * max ((k : ℝ) ^ 2) 1 ≤ K_tot * (N_cut : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hmax_le hK_pos.le
  have hB_sub : (N_cut : ℝ) ^ 3 * K_tot ≤ ((B_stay / 2) ^ 2 - 1) * (1 / 16) :=
    (div_le_iff₀ (by positivity)).mp (by linarith)
  have hden_pos : 0 < (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2 :=
    sq_pos_of_pos (by linarith [mul_nonneg ha_nn (sq_nonneg (k : ℝ)), half_pos hB_pos])
  rw [div_le_div_iff₀ hden_pos hN_pos]
  calc
    K_tot * max ((k : ℝ) ^ 2) 1 * (N_cut : ℝ)
      ≤ K_tot * (N_cut : ℝ) ^ 2 * (N_cut : ℝ) :=
        mul_le_mul_of_nonneg_right hnum_le hN_pos.le
    _ = (N_cut : ℝ) ^ 3 * K_tot := by ring
    _ ≤ ((B_stay / 2) ^ 2 - 1) * (1 / 16) := hB_sub
    _ ≤ (B_stay / 2) ^ 2 * (1 / 16) := by nlinarith
    _ ≤ (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2 * (1 / 16) :=
        mul_le_mul_of_nonneg_right hden_ge (by positivity)
    _ = (1 / 16) * (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2 := by ring

private lemma stay_tail_term_le' {K_tot a_sl B_stay : ℝ} {N_cut k : ℕ}
    (hK_pos : 0 < K_tot) (ha_pos : 0 < a_sl) (hB_nn : 0 ≤ B_stay) (hN1_nat : 1 ≤ N_cut) :
    (K_tot * max (((k + N_cut : ℕ) : ℝ) ^ 2) 1) /
        (a_sl * (((k + N_cut : ℕ) : ℝ) ^ 2) + B_stay / 2) ^ 2 ≤
      (K_tot / a_sl ^ 2) * (1 / ((k + N_cut : ℕ) : ℝ) ^ 2) := by
  have hkN1 : (1 : ℝ) ≤ ((k + N_cut : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_add_left 1 k).trans (Nat.add_le_add_left hN1_nat k)
  have hkN_pos : (0 : ℝ) < ((k + N_cut : ℕ) : ℝ) := by linarith
  rw [max_eq_left (by nlinarith : (1 : ℝ) ≤ ((k + N_cut : ℕ) : ℝ) ^ 2)]
  have hden_ge : (a_sl * (((k + N_cut : ℕ) : ℝ) ^ 2)) ^ 2 ≤
      (a_sl * (((k + N_cut : ℕ) : ℝ) ^ 2) + B_stay / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) 2
  have hden_pos : 0 < (a_sl * (((k + N_cut : ℕ) : ℝ) ^ 2)) ^ 2 :=
    sq_pos_of_pos (mul_pos ha_pos (sq_pos_of_pos hkN_pos))
  calc
    (K_tot * ((k + N_cut : ℕ) : ℝ) ^ 2) /
        (a_sl * (((k + N_cut : ℕ) : ℝ) ^ 2) + B_stay / 2) ^ 2
      ≤ (K_tot * ((k + N_cut : ℕ) : ℝ) ^ 2) /
          (a_sl * (((k + N_cut : ℕ) : ℝ) ^ 2)) ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg hK_pos.le (sq_nonneg _)) hden_pos hden_ge
    _ = (K_tot / a_sl ^ 2) * (1 / ((k + N_cut : ℕ) : ℝ) ^ 2) := by
        field_simp [ha_pos.ne', hkN_pos.ne']

private lemma exists_giry_jumpCount_linear_bound {Z : Type*} [MeasurableSpace Z]
    (ν : Measure Z) [IsFiniteMeasure ν] :
    ∃ (B_cnt : ℝ) (H_cnt : Set (Measure (ℝ≥0 × Z))),
      0 < B_cnt ∧ MeasurableSet H_cnt ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)},
        IsPoissonRandomMeasure P Prm (nnvolume.prod ν) →
          P {ω | Prm ω ∈ H_cnt} ≤ ENNReal.ofReal (1 / 4)) ∧
      ∀ μ, IsSimpleJumpMeasure μ → μ ∉ H_cnt →
        ∀ t ≥ (0 : ℝ), (jumpCount μ t.toNNReal : ℝ) ≤
          2 * (ν.real Set.univ + 1) * t + B_cnt := by
  let lam : ℝ := ν.real Set.univ
  have hlam_nn : 0 ≤ lam := ENNReal.toReal_nonneg
  let r_nn : ℝ≥0 := (ν Set.univ).toNNReal
  have hr_coe : (r_nn : ℝ) = lam := by
    dsimp only [r_nn, lam]
    rw [Measure.real_def]
    exact ENNReal.coe_toNNReal_eq_toReal _
  have hsum_inv_sq : Summable (fun k : ℕ ↦ (lam + 1) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left _
  have htail_lim : Tendsto
      (fun N : ℕ ↦ ∑' k : ℕ, (lam + 1) * (1 / ((k + N + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h1 : ∀ N : ℕ, (∑' k : ℕ, (lam + 1) * (1 / ((k + N + 1 : ℕ) : ℝ) ^ 2)) =
        (∑' n : ℕ, (lam + 1) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) -
          ∑ n ∈ Finset.range N, (lam + 1) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
      intro N
      have hshift : (fun k : ℕ ↦ (lam + 1) * (1 / ((k + N + 1 : ℕ) : ℝ) ^ 2)) =
          fun k : ℕ ↦ (lam + 1) * (1 / (((k + N) + 1 : ℕ) : ℝ) ^ 2) := rfl
      rw [hshift, ← hsum_inv_sq.sum_add_tsum_nat_add N]
      ring
    simp_rw [h1]
    have hsub :=
      (tendsto_const_nhds (x := ∑' n : ℕ, (lam + 1) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2))).sub
        hsum_inv_sq.hasSum.tendsto_sum_nat
    rw [sub_self] at hsub
    exact hsub
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (htail_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  let N_cut : ℕ := max N₀ 1
  have hN_pos : (0 : ℝ) < N_cut := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_max_right N₀ 1))
  let B0 : ℝ := Real.sqrt (8 * (N_cut : ℝ) ^ 3 * (lam + 1) + 1) + 1
  have hB0_pos : 0 < B0 := by positivity
  let X_cnt (k : ℕ) (μ : Measure (ℝ≥0 × Z)) : ℝ :=
    (⌊((μ.map Prod.fst) (Ioc (0 : ℝ≥0) (((k + 1) ^ 2 : ℕ) : ℝ≥0))).toNNReal⌋₊ : ℝ)
  have hX_meas (k : ℕ) : Measurable (X_cnt k) :=
    Measurable.of_discrete.comp (Nat.measurable_floor.comp
      (((Measure.measurable_coe measurableSet_Ioc).comp
        (Measure.measurable_map Prod.fst measurable_fst)).ennreal_toNNReal))
  let BadCnt (k : ℕ) : Set (Measure (ℝ≥0 × Z)) :=
    {μ | (((k + 1 : ℕ) : ℝ) ^ 2 + B0) ^ 2 ≤
      (X_cnt k μ - (((k + 1 : ℕ) : ℝ) ^ 2) * lam) ^ 2}
  have hBad_meas (k : ℕ) : MeasurableSet (BadCnt k) :=
    measurableSet_le measurable_const (((hX_meas k).sub measurable_const).pow_const 2)
  let H_cnt : Set (Measure (ℝ≥0 × Z)) := ⋃ k : ℕ, BadCnt k
  let B_cnt : ℝ := 2 * (lam + 1) + B0
  refine ⟨B_cnt, H_cnt, by positivity, MeasurableSet.iUnion hBad_meas, ?_, ?_⟩
  · intro Ω _ P Prm hPrm
    have : IsProbabilityMeasure P := hPrm.isProbabilityMeasure
    have hτ : IsPoissonRandomMeasure P (fun ω ↦ (Prm ω).map Prod.fst)
        ((r_nn : ℝ≥0∞) • nnvolume) := isPoissonRandomMeasure_timeProj hPrm
    have hBad_prob (k : ℕ) :
        P {ω | Prm ω ∈ BadCnt k} ≤
          ENNReal.ofReal (((((k + 1 : ℕ) : ℝ) ^ 2) * (lam + 1)) /
            ((((k + 1 : ℕ) : ℝ) ^ 2) + B0) ^ 2) := by
      let rk : ℝ≥0 := (((k + 1) ^ 2 : ℕ) : ℝ≥0) * r_nn
      have hrk_coe : (rk : ℝ) = (((k + 1 : ℕ) : ℝ) ^ 2) * lam := by
        dsimp only [rk]; push_cast; rw [hr_coe]
      have hlaw_nat : HasLaw (fun ω ↦ ⌊(((Prm ω).map Prod.fst)
            (Ioc 0 (((k + 1) ^ 2 : ℕ) : ℝ≥0))).toNNReal⌋₊) (poissonMeasure rk) P := by
        have h1 := hτ.hasLaw_nat_count_Ioc_smul_nnvolume 0 (((k + 1) ^ 2 : ℕ) : ℝ≥0)
        simpa only [tsub_zero, mul_comm r_nn] using h1
      have hlaw_r : HasLaw (fun ω ↦ X_cnt k (Prm ω))
          ((poissonMeasure rk).map (Nat.cast : ℕ → ℝ)) P :=
        (hasLaw_map (P := poissonMeasure rk) Measurable.of_discrete.aemeasurable).comp hlaw_nat
      have hmean : ∫ ω, X_cnt k (Prm ω) ∂P = (((k + 1 : ℕ) : ℝ) ^ 2) * lam := by
        rw [integral_of_hasLaw_map_cast_poissonMeasure hlaw_r, hrk_coe]
      have hvar : Var[fun ω ↦ X_cnt k (Prm ω); P] = (((k + 1 : ℕ) : ℝ) ^ 2) * lam := by
        rw [variance_of_hasLaw_map_cast_poissonMeasure hlaw_r, hrk_coe]
      have hmem2 : MemLp (fun ω ↦ X_cnt k (Prm ω)) 2 P :=
        (memLp_map_measure_iff (by fun_prop) hlaw_r.aemeasurable).mp
          (hlaw_r.map_eq.symm ▸ memLp_id_map_cast_poissonMeasure rk 2)
      have hint_sq : Integrable (fun ω ↦ (X_cnt k (Prm ω) - (((k + 1 : ℕ) : ℝ) ^ 2) * lam) ^ 2) P :=
        (memLp_two_iff_integrable_sq
          ((hlaw_r.aemeasurable.sub measurable_const.aemeasurable).aestronglyMeasurable)).mp
          (hmem2.sub (memLp_const _))
      have hint_eq : ∫ ω, (X_cnt k (Prm ω) - (((k + 1 : ℕ) : ℝ) ^ 2) * lam) ^ 2 ∂P =
          (((k + 1 : ℕ) : ℝ) ^ 2) * lam := by
        have hv := variance_eq_integral hlaw_r.aemeasurable
        rw [hmean, hvar] at hv
        exact hv.symm
      have hL2 : ∫⁻ ω, ENNReal.ofReal
          ((X_cnt k (Prm ω) - (((k + 1 : ℕ) : ℝ) ^ 2) * lam) ^ 2) ∂P ≤
          ENNReal.ofReal (((((k + 1 : ℕ) : ℝ) ^ 2) * (lam + 1))) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
          hint_eq]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ((k + 1 : ℕ) : ℝ)])
      let c_val : ℝ := ((((k + 1 : ℕ) : ℝ) ^ 2) + B0) ^ 2
      have hc_pos : 0 < c_val := by positivity
      have hset_eq : {ω | Prm ω ∈ BadCnt k} = {ω | ENNReal.ofReal c_val ≤
          ENNReal.ofReal ((X_cnt k (Prm ω) - (((k + 1 : ℕ) : ℝ) ^ 2) * lam) ^ 2)} := by
        ext ω
        simp only [BadCnt, Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _), c_val]
      rw [hset_eq]
      refine (meas_ge_le_lintegral_div
        (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hint_sq.aemeasurable)
        (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top).trans ?_
      rw [ENNReal.ofReal_div_of_pos hc_pos]
      exact ENNReal.div_le_div_right hL2 (ENNReal.ofReal c_val)
    have htail_bd (k : ℕ) :
        (((((k + N_cut + 1 : ℕ) : ℝ) ^ 2) * (lam + 1)) /
          ((((k + N_cut + 1 : ℕ) : ℝ) ^ 2) + B0) ^ 2) ≤
        (lam + 1) * (1 / ((k + N_cut + 1 : ℕ) : ℝ) ^ 2) := by
      have hk_pos : (0 : ℝ) < ((k + N_cut + 1 : ℕ) : ℝ) := by positivity
      have hden_ge : (((k + N_cut + 1 : ℕ) : ℝ) ^ 2) ^ 2 ≤
          ((((k + N_cut + 1 : ℕ) : ℝ) ^ 2) + B0) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hB0_pos.le) 2
      calc
        (((((k + N_cut + 1 : ℕ) : ℝ) ^ 2) * (lam + 1)) /
            ((((k + N_cut + 1 : ℕ) : ℝ) ^ 2) + B0) ^ 2)
          ≤ (((((k + N_cut + 1 : ℕ) : ℝ) ^ 2) * (lam + 1)) /
              (((k + N_cut + 1 : ℕ) : ℝ) ^ 2) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = (lam + 1) * (1 / ((k + N_cut + 1 : ℕ) : ℝ) ^ 2) := by
            field_simp [hk_pos.ne']
    have hsum_all : Summable (fun k : ℕ ↦
        (((((k + 1 : ℕ) : ℝ) ^ 2) * (lam + 1)) /
          ((((k + 1 : ℕ) : ℝ) ^ 2) + B0) ^ 2)) := by
      rw [← summable_nat_add_iff N_cut]
      exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) htail_bd
        ((summable_nat_add_iff N_cut).mpr hsum_inv_sq)
    have hhead_le : (∑ k ∈ Finset.range N_cut,
        (((((k + 1 : ℕ) : ℝ) ^ 2) * (lam + 1)) /
          ((((k + 1 : ℕ) : ℝ) ^ 2) + B0) ^ 2)) ≤ 1 / 8 := by
      calc
        ∑ k ∈ Finset.range N_cut,
            (((((k + 1 : ℕ) : ℝ) ^ 2) * (lam + 1)) /
              ((((k + 1 : ℕ) : ℝ) ^ 2) + B0) ^ 2)
          ≤ ∑ _ ∈ Finset.range N_cut, (1 / 8 : ℝ) / (N_cut : ℝ) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (N_cut : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
            have hnum_le : (((k + 1 : ℕ) : ℝ) ^ 2) * (lam + 1) ≤ (N_cut : ℝ) ^ 2 * (lam + 1) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk_le 2) (by positivity)
            have hB0_sq : 8 * (N_cut : ℝ) ^ 3 * (lam + 1) + 1 ≤ B0 ^ 2 := by
              have h1 : Real.sqrt (8 * (N_cut : ℝ) ^ 3 * (lam + 1) + 1) ≤ B0 := by
                dsimp only [B0]; linarith
              calc
                8 * (N_cut : ℝ) ^ 3 * (lam + 1) + 1
                  = Real.sqrt (8 * (N_cut : ℝ) ^ 3 * (lam + 1) + 1) ^ 2 :=
                    (Real.sq_sqrt (by positivity)).symm
                _ ≤ B0 ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
            have hden_ge : B0 ^ 2 ≤ ((((k + 1 : ℕ) : ℝ) ^ 2) + B0) ^ 2 :=
              pow_le_pow_left₀ hB0_pos.le (le_add_of_nonneg_left (by positivity)) 2
            have hden_pos : 0 < ((((k + 1 : ℕ) : ℝ) ^ 2) + B0) ^ 2 := by positivity
            rw [div_le_div_iff₀ hden_pos hN_pos]
            calc
              (((k + 1 : ℕ) : ℝ) ^ 2) * (lam + 1) * (N_cut : ℝ)
                ≤ (N_cut : ℝ) ^ 2 * (lam + 1) * (N_cut : ℝ) :=
                  mul_le_mul_of_nonneg_right hnum_le hN_pos.le
              _ = (1 / 8) * (8 * (N_cut : ℝ) ^ 3 * (lam + 1)) := by ring
              _ ≤ (1 / 8) * B0 ^ 2 := by nlinarith [hB0_sq]
              _ ≤ (1 / 8) * ((((k + 1 : ℕ) : ℝ) ^ 2) + B0) ^ 2 := by nlinarith [hden_ge]
        _ = (N_cut : ℝ) * ((1 / 8 : ℝ) / (N_cut : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = 1 / 8 := by field_simp [hN_pos.ne']
    have htail_lt : (∑' k : ℕ, (((((k + N_cut + 1 : ℕ) : ℝ) ^ 2) * (lam + 1)) /
        ((((k + N_cut + 1 : ℕ) : ℝ) ^ 2) + B0) ^ 2)) < 1 / 8 := by
      have hsh := (summable_nat_add_iff N_cut).mpr hsum_inv_sq
      have hlhs := (summable_nat_add_iff N_cut).mpr hsum_all
      exact (hlhs.tsum_le_tsum htail_bd hsh).trans_lt (hN₀ N_cut (le_max_left _ _))
    have hpre_eq : {ω | Prm ω ∈ H_cnt} = ⋃ k : ℕ, {ω | Prm ω ∈ BadCnt k} := by
      ext ω; simp [H_cnt]
    rw [hpre_eq]
    calc
      P (⋃ k : ℕ, {ω | Prm ω ∈ BadCnt k})
        ≤ ∑' k : ℕ, P {ω | Prm ω ∈ BadCnt k} := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (((((k + 1 : ℕ) : ℝ) ^ 2) * (lam + 1)) /
            ((((k + 1 : ℕ) : ℝ) ^ 2) + B0) ^ 2) := tsum_le_tsum hBad_prob
      _ = ENNReal.ofReal (∑' k : ℕ, (((((k + 1 : ℕ) : ℝ) ^ 2) * (lam + 1)) /
            ((((k + 1 : ℕ) : ℝ) ^ 2) + B0) ^ 2)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_all).symm
      _ ≤ ENNReal.ofReal (1 / 4) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← hsum_all.sum_add_tsum_nat_add N_cut]
          linarith
  · intro μ hμ hnot t ht
    let k : ℕ := ⌊Real.sqrt t⌋₊
    have ht_lt : t < (((k + 1) ^ 2 : ℕ) : ℝ) := by
      have h1 : Real.sqrt t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      calc
        t = (Real.sqrt t) ^ 2 := (Real.sq_sqrt ht).symm
        _ < ((k : ℝ) + 1) ^ 2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg t) two_ne_zero
        _ = (((k + 1) ^ 2 : ℕ) : ℝ) := by push_cast; ring
    have htnn_le : t.toNNReal ≤ (((k + 1) ^ 2 : ℕ) : ℝ≥0) :=
      Real.toNNReal_le_iff_le_coe.mpr (by exact_mod_cast ht_lt.le)
    have hnot_k : μ ∉ BadCnt k := fun hmem ↦ hnot (Set.mem_iUnion.mpr ⟨k, hmem⟩)
    simp only [BadCnt, Set.mem_ofPred_eq, not_le] at hnot_k
    have habs_lt : |X_cnt k μ - (((k + 1 : ℕ) : ℝ) ^ 2) * lam| <
        (((k + 1 : ℕ) : ℝ) ^ 2) + B0 := by
      have hsq : |X_cnt k μ - (((k + 1 : ℕ) : ℝ) ^ 2) * lam| ^ 2 <
          ((((k + 1 : ℕ) : ℝ) ^ 2) + B0) ^ 2 := by
        rw [sq_abs]; exact hnot_k
      by_contra! hge
      have := pow_le_pow_left₀ (by positivity) hge 2
      linarith
    have hX_le : X_cnt k μ ≤ (lam + 1) * (((k + 1 : ℕ) : ℝ) ^ 2) + B0 := by
      linarith [(abs_lt.mp habs_lt).2]
    have hcnt_le_X : (jumpCount μ t.toNNReal : ℝ) ≤ X_cnt k μ := by
      have : IsLocallyFiniteMeasure (μ.map Prod.fst) := hμ.2.1
      have h0 : (μ.map Prod.fst) {0} = 0 := by
        rw [Measure.map_apply measurable_fst (measurableSet_singleton 0),
          show Prod.fst ⁻¹' {(0 : ℝ≥0)} = ({0} ×ˢ Set.univ : Set (ℝ≥0 × Z)) by ext q; simp]
        exact hμ.1
      have hIoc_eq : (μ.map Prod.fst) (Ioc 0 (((k + 1) ^ 2 : ℕ) : ℝ≥0)) =
          (μ.map Prod.fst) (Iic (((k + 1) ^ 2 : ℕ) : ℝ≥0)) := by
        have hunion : ({0} : Set ℝ≥0) ∪ Ioc 0 (((k + 1) ^ 2 : ℕ) : ℝ≥0) =
            Iic (((k + 1) ^ 2 : ℕ) : ℝ≥0) := by
          ext x; simp only [mem_union, mem_singleton_iff, mem_Ioc, mem_Iic]; constructor
          · rintro (rfl | h); exacts [zero_le, h.2]
          · intro hx; exact (eq_or_lt_of_le (zero_le : 0 ≤ x)).imp Eq.symm fun h ↦ ⟨h, hx⟩
        have hdisj : Disjoint ({0} : Set ℝ≥0) (Ioc 0 (((k + 1) ^ 2 : ℕ) : ℝ≥0)) := by
          rw [Set.disjoint_singleton_left]; simp
        rw [← hunion, measure_union hdisj measurableSet_Ioc, h0, zero_add]
      have hle_nat : jumpCount μ t.toNNReal ≤ jumpCount μ (((k + 1) ^ 2 : ℕ) : ℝ≥0) := by
        have hm := measure_mono (μ := μ.map Prod.fst) (Iic_subset_Iic.mpr htnn_le)
        rw [← hμ.jumpCount_eq_self, ← hμ.jumpCount_eq_self] at hm
        exact_mod_cast hm
      dsimp only [X_cnt]
      rw [hIoc_eq, ← jumpCount_def]
      exact_mod_cast hle_nat
    have hk1_sq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * t + 2 := by
      have hk_le : (k : ℝ) ≤ Real.sqrt t := Nat.floor_le (Real.sqrt_nonneg t)
      have hksq : (k : ℝ) ^ 2 ≤ t := by
        calc
          (k : ℝ) ^ 2 ≤ (Real.sqrt t) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 2
          _ = t := Real.sq_sqrt ht
      have h2k : 2 * (k : ℝ) ≤ t + 1 := by
        nlinarith [sq_nonneg ((k : ℝ) - 1)]
      push_cast
      linarith
    calc
      (jumpCount μ t.toNNReal : ℝ)
        ≤ (lam + 1) * (((k + 1 : ℕ) : ℝ) ^ 2) + B0 := hcnt_le_X.trans hX_le
      _ ≤ (lam + 1) * (2 * t + 2) + B0 := by nlinarith [hlam_nn, hk1_sq]
      _ = 2 * (lam + 1) * t + B_cnt := by dsimp only [B_cnt]; ring

private lemma exists_giry_const_compPoissonInt_stay_bound {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] (ν : Measure Z) [IsFiniteMeasure ν] {ε : Z → ℝ} {B M₀ s₀ : ℝ}
    (hε : Measurable ε) (hB_nn : 0 ≤ B) (hBM : B * M₀ < 1) (hε_bd : ∀ u, |ε u| ≤ B)
    (hs₀ : s₀ ∈ Icc 0 M₀) {slope : ℝ} (hslope : 0 < slope) :
    ∃ (B_stay : ℝ) (H_stay : Set (Measure (ℝ≥0 × Z))),
      0 < B_stay ∧ MeasurableSet H_stay ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)},
        IsPoissonRandomMeasure P Prm (nnvolume.prod ν) →
          P {ω | Prm ω ∈ H_stay} ≤ ENNReal.ofReal (1 / 4)) ∧
      ∀ μ, IsSimpleJumpMeasure μ → μ ∉ H_stay →
        ∀ t ≥ (0 : ℝ),
          |compPoissonInt (fun _ _ ↦ s₀) (logJumpKernel ε) ν μ t| ≤ slope * t + B_stay := by
  have hden_pos : 0 < 1 - B * M₀ := by linarith
  have hM₀_nn : 0 ≤ M₀ := hs₀.1.trans hs₀.2
  let C := max |Real.log (1 - B * M₀)| |Real.log (1 + B * M₀)|
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (le_max_left _ _)
  let lam := ν.real Set.univ
  have hlam_nn : 0 ≤ lam := ENNReal.toReal_nonneg
  let r_nn : ℝ≥0 := (ν Set.univ).toNNReal
  have hr_coe : (r_nn : ℝ) = lam := by
    dsimp only [r_nn, lam]; rw [Measure.real_def]; exact ENNReal.coe_toNNReal_eq_toReal _
  let K_tot : ℝ := C ^ 2 * lam + 36 * C ^ 2 * (lam ^ 2 + lam) + 1
  have hK_pos : 0 < K_tot := by positivity
  let a_sl : ℝ := slope / 2
  have ha_pos : 0 < a_sl := half_pos hslope
  have hsum_inv_sq : Summable (fun k : ℕ ↦ (K_tot / a_sl ^ 2) * (1 / (k : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _
  have htail_lim : Tendsto
      (fun N : ℕ ↦ ∑' k : ℕ, (K_tot / a_sl ^ 2) * (1 / ((k + N : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h1 : ∀ N : ℕ, (∑' k : ℕ, (K_tot / a_sl ^ 2) * (1 / ((k + N : ℕ) : ℝ) ^ 2)) =
        (∑' n : ℕ, (K_tot / a_sl ^ 2) * (1 / (n : ℝ) ^ 2)) -
          ∑ n ∈ Finset.range N, (K_tot / a_sl ^ 2) * (1 / (n : ℝ) ^ 2) := by
      intro N; rw [← hsum_inv_sq.sum_add_tsum_nat_add N]; ring
    simp_rw [h1]
    have hsub :=
      (tendsto_const_nhds (x := ∑' n : ℕ, (K_tot / a_sl ^ 2) * (1 / (n : ℝ) ^ 2))).sub
        hsum_inv_sq.hasSum.tendsto_sum_nat
    rw [sub_self] at hsub
    exact hsub
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (htail_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  let N_cut : ℕ := max N₀ 1
  have hN1_nat : 1 ≤ N_cut := le_max_right N₀ 1
  have hN_pos : (0 : ℝ) < N_cut := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN1_nat)
  let B_stay : ℝ := 2 * Real.sqrt ((N_cut : ℝ) ^ 3 * K_tot / (1 / 16) + 1) + 2
  have hB_stay_pos : 0 < B_stay := by positivity
  let M_giry (k : ℕ) (μ : Measure (ℝ≥0 × Z)) : ℝ :=
    truncSetIntegral (Ioc (0 : ℝ≥0) ((k ^ 2 : ℕ) : ℝ≥0) ×ˢ Set.univ)
      (fun q : ℝ≥0 × Z ↦ logJumpKernel ε s₀ q.2) μ -
      ((k ^ 2 : ℕ) : ℝ) * ∫ u, logJumpKernel ε s₀ u ∂ν
  have hg_meas : Measurable (fun q : ℝ≥0 × Z ↦ logJumpKernel ε s₀ q.2) :=
    ((measurable_const.add (hε.mul_const (max s₀ 0))).log).comp measurable_snd
  have hM_meas (k : ℕ) : Measurable (M_giry k) :=
    (measurable_truncSetIntegral (measurableSet_Ioc.prod MeasurableSet.univ) hg_meas).sub
      measurable_const
  let N_giry (k : ℕ) (μ : Measure (ℝ≥0 × Z)) : ℕ :=
    ⌊((μ.map Prod.fst) (Ioc ((k ^ 2 : ℕ) : ℝ≥0) (((k + 1) ^ 2 : ℕ) : ℝ≥0))).toNNReal⌋₊
  have hN_meas (k : ℕ) : Measurable (N_giry k) :=
    Nat.measurable_floor.comp (((Measure.measurable_coe measurableSet_Ioc).comp
      (Measure.measurable_map Prod.fst measurable_fst)).ennreal_toNNReal)
  let Bad1 (k : ℕ) : Set (Measure (ℝ≥0 × Z)) :=
    {μ | (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2 ≤ (M_giry k μ) ^ 2}
  let Bad2 (k : ℕ) : Set (Measure (ℝ≥0 × Z)) :=
    {μ | (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2 ≤
      (C * (N_giry k μ : ℝ) + C * lam * (2 * (k : ℝ) + 1)) ^ 2}
  have hBad1_meas (k : ℕ) : MeasurableSet (Bad1 k) :=
    measurableSet_le measurable_const ((hM_meas k).pow_const 2)
  have hBad2_meas (k : ℕ) : MeasurableSet (Bad2 k) :=
    measurableSet_le measurable_const
      ((((Measurable.of_discrete.comp (hN_meas k)).const_mul C).add_const _).pow_const 2)
  let H_stay : Set (Measure (ℝ≥0 × Z)) := (⋃ k : ℕ, Bad1 k) ∪ (⋃ k : ℕ, Bad2 k)
  refine ⟨B_stay, H_stay, hB_stay_pos,
    (MeasurableSet.iUnion hBad1_meas).union (MeasurableSet.iUnion hBad2_meas), ?_, ?_⟩
  · intro Ω _ P Prm hPrm
    have : IsProbabilityMeasure P := hPrm.isProbabilityMeasure
    have hsimp_ae := IsPoissonRandomMeasure.ae_isSimpleJumpMeasure hPrm
    have hBad1_le (k : ℕ) :
        P {ω | Prm ω ∈ Bad1 k} ≤
          ENNReal.ofReal ((((k : ℝ) ^ 2) * C ^ 2 * lam) /
            (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2) := by
      have hΦ_meas : ∀ z, Measurable (logJumpKernel ε z) :=
        fun z ↦ (measurable_const.add (hε.mul_const (max z 0))).log
      have hΦ_bd : ∀ z, |z| ≤ M₀ → ∀ u, |logJumpKernel ε z u| ≤ C := by
        intro z hz u
        have hz0 : 0 ≤ max z 0 := le_max_right z 0
        have hzM : max z 0 ≤ M₀ := max_le (abs_le.mp hz).2 hM₀_nn
        have hεu := abs_le.mp (hε_bd u)
        have hlo : 1 - B * M₀ ≤ 1 + ε u * max z 0 := by nlinarith
        have hhi : 1 + ε u * max z 0 ≤ 1 + B * M₀ := by nlinarith
        have hlog_lo : Real.log (1 - B * M₀) ≤ Real.log (1 + ε u * max z 0) :=
          Real.log_le_log hden_pos hlo
        have hlog_hi : Real.log (1 + ε u * max z 0) ≤ Real.log (1 + B * M₀) :=
          Real.log_le_log (lt_of_lt_of_le hden_pos hlo) hhi
        change |Real.log (1 + ε u * max z 0)| ≤ C
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · have h1 : -C ≤ -|Real.log (1 - B * M₀)| := neg_le_neg (le_max_left _ _)
          linarith [neg_abs_le (Real.log (1 - B * M₀))]
        · have h2 : |Real.log (1 + B * M₀)| ≤ C := le_max_right _ _
          linarith [le_abs_self (Real.log (1 + B * M₀))]
      have hΦ_cont : ∀ u, ContinuousOn (fun z ↦ logJumpKernel ε z u) (Icc (-M₀) M₀) :=
        fun u ↦ ((continuousOn_const.add
          (continuousOn_const.mul (continuous_id.max continuous_const).continuousOn)).log
          fun z hz ↦ by
            dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
            have hεu := abs_le.mp (hε_bd u)
            have hzM : max z 0 ≤ M₀ := max_le hz.2 hM₀_nn
            have hlo : 1 - B * M₀ ≤ 1 + ε u * max z 0 := by nlinarith [le_max_right z 0]
            linarith)
      have hL2 := lintegral_compPoissonInt_sq_le hPrm hM₀_nn
        (Y := fun _ _ ↦ s₀) (fun _ _ ↦ measurable_const) (fun _ _ _ _ _ ↦ rfl)
        (fun _ _ _ _ ↦ abs_le.mpr ⟨by linarith [hs₀.1, hM₀_nn], hs₀.2⟩)
        (fun _ _ _ _ ↦ ⟨s₀, tendsto_const_nhds⟩)
        (fun _ _ ↦ ae_of_all _ fun _ ↦ continuousAt_const)
        hΦ_meas hΦ_bd hΦ_cont (k ^ 2)
      have hae_eq : (fun ω ↦ ENNReal.ofReal (M_giry k (Prm ω) ^ 2)) =ᵐ[P]
          fun ω ↦ ENNReal.ofReal
            (compPoissonInt (fun _ _ ↦ s₀) (logJumpKernel ε) ν (Prm ω) ((k ^ 2 : ℕ) : ℝ) ^ 2) := by
        filter_upwards [hsimp_ae] with ω hω
        have hcomp := compPoissonInt_const_eq_truncSetIntegral s₀ hε ν hω ((k ^ 2 : ℕ) : ℝ)
        rw [show (((k ^ 2 : ℕ) : ℝ)).toNNReal = ((k ^ 2 : ℕ) : ℝ≥0) by
          rw [← NNReal.coe_natCast, Real.toNNReal_coe]] at hcomp
        change ENNReal.ofReal (M_giry k (Prm ω) ^ 2) = _
        rw [hcomp]
      have hL2' : ∫⁻ ω, ENNReal.ofReal (M_giry k (Prm ω) ^ 2) ∂P ≤
          ENNReal.ofReal ((((k : ℝ) ^ 2) * C ^ 2 * lam)) := by
        rw [lintegral_congr_ae hae_eq]
        simpa only [Nat.cast_pow] using hL2
      let c_val := (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2
      have hc_pos : 0 < c_val := by positivity
      have hset_eq : {ω | Prm ω ∈ Bad1 k} =
          {ω | ENNReal.ofReal c_val ≤ ENNReal.ofReal (M_giry k (Prm ω) ^ 2)} := by
        ext ω
        simp only [Bad1, Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _), c_val]
      have hm_f : AEMeasurable (fun ω ↦ ENNReal.ofReal (M_giry k (Prm ω) ^ 2)) P :=
        (ENNReal.continuous_ofReal.measurable.comp
          (((hM_meas k).comp hPrm.measurable).pow_const 2)).aemeasurable
      rw [hset_eq]
      refine (meas_ge_le_lintegral_div hm_f (ENNReal.ofReal_pos.mpr hc_pos).ne'
        ENNReal.ofReal_ne_top).trans ?_
      rw [ENNReal.ofReal_div_of_pos hc_pos]
      exact ENNReal.div_le_div_right hL2' (ENNReal.ofReal c_val)
    have hBad2_le (k : ℕ) :
        P {ω | Prm ω ∈ Bad2 k} ≤ ENNReal.ofReal
          ((2 * C ^ 2 * ((2 * ((2 * (k : ℝ) + 1) * lam) ^ 2) + (2 * (k : ℝ) + 1) * lam)) /
            (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2) := by
      have hτ : IsPoissonRandomMeasure P (fun ω ↦ (Prm ω).map Prod.fst)
          ((r_nn : ℝ≥0∞) • nnvolume) := isPoissonRandomMeasure_timeProj hPrm
      let rk : ℝ≥0 := ((2 * k + 1 : ℕ) : ℝ≥0) * r_nn
      have hrk_coe : (rk : ℝ) = (2 * (k : ℝ) + 1) * lam := by
        dsimp only [rk]; push_cast; rw [hr_coe]
      have hlaw_k : HasLaw (fun ω ↦ N_giry k (Prm ω)) (poissonMeasure rk) P := by
        have h1 := hτ.hasLaw_nat_count_Ioc_smul_nnvolume
          ((k ^ 2 : ℕ) : ℝ≥0) (((k + 1) ^ 2 : ℕ) : ℝ≥0)
        have hnat : (k + 1) ^ 2 = (2 * k + 1) + k ^ 2 := by ring
        have hsub : (((k + 1) ^ 2 : ℕ) : ℝ≥0) - ((k ^ 2 : ℕ) : ℝ≥0) = ((2 * k + 1 : ℕ) : ℝ≥0) := by
          rw [hnat, Nat.cast_add, add_tsub_cancel_right]
        rw [hsub, mul_comm r_nn] at h1
        exact h1
      have hlaw_real : HasLaw (fun ω ↦ (N_giry k (Prm ω) : ℝ))
          ((poissonMeasure rk).map (Nat.cast : ℕ → ℝ)) P :=
        (hasLaw_map (P := poissonMeasure rk) Measurable.of_discrete.aemeasurable).comp hlaw_k
      have hmem_sq : Integrable (fun ω ↦ (N_giry k (Prm ω) : ℝ) ^ 2) P :=
        (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
          hlaw_real.aemeasurable).mp (hlaw_real.map_eq.symm ▸
            (memLp_two_iff_integrable_sq (by fun_prop)).mp (memLp_id_map_cast_poissonMeasure rk 2))
      have hint_sq_N : ∫ ω, (N_giry k (Prm ω) : ℝ) ^ 2 ∂P =
          ((2 * (k : ℝ) + 1) * lam) ^ 2 + (2 * (k : ℝ) + 1) * lam := by
        have hmap_int : ∫ x, x ^ 2 ∂((poissonMeasure rk).map (Nat.cast : ℕ → ℝ)) =
            ∫ ω, (N_giry k (Prm ω) : ℝ) ^ 2 ∂P := by
          rw [← hlaw_real.map_eq]
          exact integral_map hlaw_real.aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable
        rw [← hmap_int, integral_sq_map_cast_poissonMeasure rk, hrk_coe]
      have hpt_le (ω : Ω) : (C * (N_giry k (Prm ω) : ℝ) + C * lam * (2 * (k : ℝ) + 1)) ^ 2 ≤
          2 * C ^ 2 * ((N_giry k (Prm ω) : ℝ) ^ 2 + ((2 * (k : ℝ) + 1) * lam) ^ 2) := by
        have h1 : (C * (N_giry k (Prm ω) : ℝ) + C * lam * (2 * (k : ℝ) + 1)) ^ 2 =
            C ^ 2 * ((N_giry k (Prm ω) : ℝ) + (2 * (k : ℝ) + 1) * lam) ^ 2 := by ring
        rw [h1]
        nlinarith [sq_nonneg ((N_giry k (Prm ω) : ℝ) - (2 * (k : ℝ) + 1) * lam), sq_nonneg C]
      have hint_maj : Integrable
          (fun ω ↦ 2 * C ^ 2 * ((N_giry k (Prm ω) : ℝ) ^ 2 + ((2 * (k : ℝ) + 1) * lam) ^ 2)) P :=
        (hmem_sq.add (integrable_const _)).const_mul _
      have hint_lhs :
          Integrable (fun ω ↦ (C * (N_giry k (Prm ω) : ℝ) + C * lam * (2 * (k : ℝ) + 1)) ^ 2) P :=
        hint_maj.mono'
          (((hlaw_real.aemeasurable.const_mul C).add_const
            (C * lam * (2 * (k : ℝ) + 1))).pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact hpt_le ω)
      have hint_le : ∫ ω, (C * (N_giry k (Prm ω) : ℝ) + C * lam * (2 * (k : ℝ) + 1)) ^ 2 ∂P ≤
          2 * C ^ 2 * ((2 * ((2 * (k : ℝ) + 1) * lam) ^ 2) + (2 * (k : ℝ) + 1) * lam) := by
        calc
          ∫ ω, (C * (N_giry k (Prm ω) : ℝ) + C * lam * (2 * (k : ℝ) + 1)) ^ 2 ∂P
            ≤ ∫ ω, 2 * C ^ 2 * ((N_giry k (Prm ω) : ℝ) ^ 2 + ((2 * (k : ℝ) + 1) * lam) ^ 2) ∂P :=
              integral_mono hint_lhs hint_maj hpt_le
          _ = 2 * C ^ 2 * ((2 * ((2 * (k : ℝ) + 1) * lam) ^ 2) + (2 * (k : ℝ) + 1) * lam) := by
              rw [integral_const_mul, integral_add hmem_sq (integrable_const _),
                hint_sq_N, integral_const, probReal_univ, one_smul]
              ring
      have hL2_N : ∫⁻ ω, ENNReal.ofReal
          ((C * (N_giry k (Prm ω) : ℝ) + C * lam * (2 * (k : ℝ) + 1)) ^ 2) ∂P ≤
          ENNReal.ofReal
            (2 * C ^ 2 * ((2 * ((2 * (k : ℝ) + 1) * lam) ^ 2) + (2 * (k : ℝ) + 1) * lam)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all _ fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hint_le
      let c_val := (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2
      have hc_pos : 0 < c_val := by positivity
      have hset_eq : {ω | Prm ω ∈ Bad2 k} = {ω | ENNReal.ofReal c_val ≤
          ENNReal.ofReal ((C * (N_giry k (Prm ω) : ℝ) + C * lam * (2 * (k : ℝ) + 1)) ^ 2)} := by
        ext ω
        simp only [Bad2, Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _), c_val]
      rw [hset_eq]
      refine (meas_ge_le_lintegral_div
        (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hint_lhs.aemeasurable)
        (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top).trans ?_
      rw [ENNReal.ofReal_div_of_pos hc_pos]
      exact ENNReal.div_le_div_right hL2_N (ENNReal.ofReal c_val)
    have hsum_term (k : ℕ) :
        P {ω | Prm ω ∈ Bad1 k} + P {ω | Prm ω ∈ Bad2 k} ≤
          ENNReal.ofReal ((K_tot * max ((k : ℝ) ^ 2) 1) /
            (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2) := by
      refine (add_le_add (hBad1_le k) (hBad2_le k)).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (stay_sum_term_le' hlam_nn rfl k)
    have htail_term (k : ℕ) :
        (K_tot * max (((k + N_cut : ℕ) : ℝ) ^ 2) 1) /
            (a_sl * (((k + N_cut : ℕ) : ℝ) ^ 2) + B_stay / 2) ^ 2 ≤
          (K_tot / a_sl ^ 2) * (1 / ((k + N_cut : ℕ) : ℝ) ^ 2) :=
      stay_tail_term_le' hK_pos ha_pos hB_stay_pos.le hN1_nat
    have htot_sum : Summable (fun k : ℕ ↦
        (K_tot * max ((k : ℝ) ^ 2) 1) / (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2) := by
      rw [← summable_nat_add_iff N_cut]
      exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) htail_term
        ((summable_nat_add_iff N_cut).mpr hsum_inv_sq)
    have hhead_le : (∑ k ∈ Finset.range N_cut,
        (K_tot * max ((k : ℝ) ^ 2) 1) / (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2) < 1 / 8 := by
      calc
        ∑ k ∈ Finset.range N_cut,
            (K_tot * max ((k : ℝ) ^ 2) 1) / (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2
          ≤ ∑ _ ∈ Finset.range N_cut, (1 / 16 : ℝ) / (N_cut : ℝ) :=
            Finset.sum_le_sum fun k hk ↦
              stay_head_term_le' hK_pos ha_pos.le hN1_nat (Finset.mem_range.mp hk) rfl
        _ = (N_cut : ℝ) * ((1 / 16 : ℝ) / (N_cut : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = 1 / 16 := by field_simp [hN_pos.ne']
        _ < 1 / 8 := by norm_num
    have htail_lt : (∑' k : ℕ, (K_tot * max (((k + N_cut : ℕ) : ℝ) ^ 2) 1) /
        (a_sl * (((k + N_cut : ℕ) : ℝ) ^ 2) + B_stay / 2) ^ 2) < 1 / 8 :=
      (((summable_nat_add_iff N_cut).mpr htot_sum).tsum_le_tsum htail_term
        ((summable_nat_add_iff N_cut).mpr hsum_inv_sq)).trans_lt (hN₀ N_cut (le_max_left _ _))
    have hpre_eq : {ω | Prm ω ∈ H_stay} =
        (⋃ k : ℕ, {ω | Prm ω ∈ Bad1 k}) ∪ (⋃ k : ℕ, {ω | Prm ω ∈ Bad2 k}) := by
      ext ω; simp [H_stay]
    rw [hpre_eq]
    calc
      P ((⋃ k : ℕ, {ω | Prm ω ∈ Bad1 k}) ∪ (⋃ k : ℕ, {ω | Prm ω ∈ Bad2 k}))
        ≤ P (⋃ k : ℕ, {ω | Prm ω ∈ Bad1 k}) + P (⋃ k : ℕ, {ω | Prm ω ∈ Bad2 k}) :=
          measure_union_le _ _
      _ ≤ (∑' k : ℕ, P {ω | Prm ω ∈ Bad1 k}) + ∑' k : ℕ, P {ω | Prm ω ∈ Bad2 k} :=
          add_le_add (measure_iUnion_le _) (measure_iUnion_le _)
      _ = ∑' k : ℕ, (P {ω | Prm ω ∈ Bad1 k} + P {ω | Prm ω ∈ Bad2 k}) := tsum_add.symm
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((K_tot * max ((k : ℝ) ^ 2) 1) /
            (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2) := tsum_le_tsum hsum_term
      _ = ENNReal.ofReal (∑' k : ℕ, (K_tot * max ((k : ℝ) ^ 2) 1) /
            (a_sl * ((k : ℝ) ^ 2) + B_stay / 2) ^ 2) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) htot_sum).symm
      _ ≤ ENNReal.ofReal (1 / 4) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← htot_sum.sum_add_tsum_nat_add N_cut]
          linarith
  · intro μ hμ hnot t ht
    let k := ⌊Real.sqrt t⌋₊
    have hk_sq_le : ((k ^ 2 : ℕ) : ℝ) ≤ t := by
      have h1 : (k : ℝ) ≤ Real.sqrt t := Nat.floor_le (Real.sqrt_nonneg t)
      push_cast
      calc
        (k : ℝ) ^ 2 ≤ (Real.sqrt t) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) h1 2
        _ = t := Real.sq_sqrt ht
    have ht_lt_succ : t < (((k + 1) ^ 2 : ℕ) : ℝ) := by
      have h1 : Real.sqrt t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      calc
        t = (Real.sqrt t) ^ 2 := (Real.sq_sqrt ht).symm
        _ < ((k : ℝ) + 1) ^ 2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg t) two_ne_zero
        _ = (((k + 1) ^ 2 : ℕ) : ℝ) := by push_cast; ring
    have hdiff := abs_compPoissonInt_const_sub_nat_le (ν := ν) hε hB_nn hBM hε_bd hs₀ hμ
      (Nat.pow_le_pow_left (Nat.le_succ k) 2) ⟨hk_sq_le, ht_lt_succ.le⟩
    dsimp only at hdiff
    have hgap : (((k + 1) ^ 2 : ℕ) : ℝ) - ((k ^ 2 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by
      push_cast; ring
    rw [hgap] at hdiff
    have hnot1 : μ ∉ Bad1 k := fun hmem ↦ hnot (Or.inl (Set.mem_iUnion.mpr ⟨k, hmem⟩))
    have hnot2 : μ ∉ Bad2 k := fun hmem ↦ hnot (Or.inr (Set.mem_iUnion.mpr ⟨k, hmem⟩))
    simp only [Bad1, Bad2, Set.mem_ofPred_eq, not_le] at hnot1 hnot2
    have hM_eq : compPoissonInt (fun _ _ ↦ s₀) (logJumpKernel ε) ν μ ((k ^ 2 : ℕ) : ℝ) =
        M_giry k μ := by
      rw [compPoissonInt_const_eq_truncSetIntegral s₀ hε ν hμ ((k ^ 2 : ℕ) : ℝ),
        show (((k ^ 2 : ℕ) : ℝ)).toNNReal = ((k ^ 2 : ℕ) : ℝ≥0) by
          rw [← NNReal.coe_natCast, Real.toNNReal_coe]]
    have h1_lt : |M_giry k μ| < a_sl * ((k : ℝ) ^ 2) + B_stay / 2 := by
      by_contra! hge
      have hsq := pow_le_pow_left₀ (by positivity) hge 2
      rw [sq_abs] at hsq
      linarith only [hnot1, hsq]
    have h2_lt : C * (N_giry k μ : ℝ) + C * lam * (2 * (k : ℝ) + 1) <
        a_sl * ((k : ℝ) ^ 2) + B_stay / 2 := by
      by_contra! hge
      have hsq := pow_le_pow_left₀ (by positivity) hge 2
      linarith only [hnot2, hsq]
    have htri := abs_add_le
      (compPoissonInt (fun _ _ ↦ s₀) (logJumpKernel ε) ν μ ((k ^ 2 : ℕ) : ℝ))
      (compPoissonInt (fun _ _ ↦ s₀) (logJumpKernel ε) ν μ t -
        compPoissonInt (fun _ _ ↦ s₀) (logJumpKernel ε) ν μ ((k ^ 2 : ℕ) : ℝ))
    rw [add_sub_cancel, hM_eq] at htri
    have hk_sq_le' : (k : ℝ) ^ 2 ≤ t := by exact_mod_cast hk_sq_le
    have hmul_sl : 2 * a_sl * ((k : ℝ) ^ 2) ≤ slope * t := by
      rw [show 2 * a_sl = slope by dsimp only [a_sl]; ring]
      exact mul_le_mul_of_nonneg_left hk_sq_le' hslope.le
    have hdiff' : |compPoissonInt (fun _ _ ↦ s₀) (logJumpKernel ε) ν μ t -
        compPoissonInt (fun _ _ ↦ s₀) (logJumpKernel ε) ν μ ((k ^ 2 : ℕ) : ℝ)| ≤
        C * (N_giry k μ : ℝ) + C * lam * (2 * (k : ℝ) + 1) := hdiff
    rw [hM_eq] at hdiff'
    linarith only [htri, h1_lt, h2_lt, hdiff', hmul_sl]

/-- **Uniform Giry-space extinction basin trap**: whenever `stochRepro p ν ε < 1`, there exist
deterministic positive radii `δ_S, δ_I, δ_R > 0` and a single `y`-independent measurable failure
event `H_fail_trap : Set (Measure (ℝ≥0 × Z))` such that:
1. For every marked Poisson random measure `Prm` with intensity `nnvolume.prod ν`,
   `P {ω | Prm ω ∈ H_fail_trap} ≤ ENNReal.ofReal (1 / 2)`.
2. For every simple jump measure `μ ∉ H_fail_trap` and every initial state `y ∈ posOrthant3` with
   `totalPop y ≤ max (totalPop x₀) (p.θ / p.η)`, `|totalPop y - p.θ / p.η| ≤ δ_S`, `y 1 ≤ δ_I`,
   and `y 2 ≤ δ_R`, the infected trajectory decays to `0` (`sirJumpSol p ν ε μ y t 1 → 0`). -/
theorem exists_uniform_extinction_basin_trap {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsPos) {ν : Measure Z} [IsFiniteMeasure ν]
    {ε : Z → ℝ} (x₀ : Fin 3 → ℝ)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    (hsub : stochRepro p ν ε < 1) :
    ∃ (δ_S δ_I δ_R : ℝ) (H_fail_trap : Set (Measure (ℝ≥0 × Z))),
      0 < δ_S ∧ 0 < δ_I ∧ 0 < δ_R ∧
      MeasurableSet H_fail_trap ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)},
        IsPoissonRandomMeasure P Prm (nnvolume.prod ν) →
          P {ω | Prm ω ∈ H_fail_trap} ≤ ENNReal.ofReal (1 / 2)) ∧
      ∀ μ, IsSimpleJumpMeasure μ → μ ∉ H_fail_trap →
        ∀ y ∈ posOrthant3, totalPop y ≤ max (totalPop x₀) (p.θ / p.η) →
          |totalPop y - p.θ / p.η| ≤ δ_S → y 1 ≤ δ_I → y 2 ≤ δ_R →
            Tendsto (fun t : ℝ ↦ sirJumpSol p ν ε μ y t 1) atTop (𝓝 0) := by
  have hθ := hp.θ_pos; have hη := hp.η_pos; have hγ := hp.γ_pos; have hρ := hp.ρ_pos
  have hηγ : 0 < p.η + p.γ := by linarith
  let M₀ := max (totalPop x₀) (p.θ / p.η)
  have hM₀ : p.θ / p.η ≤ M₀ := le_max_right _ _
  have hs0_icc : p.θ / p.η ∈ Icc 0 M₀ := ⟨div_nonneg hθ.le hη.le, hM₀⟩
  let r₀ := (p.η + p.γ) * (stochRepro p ν ε - 1)
  have hr₀_neg : r₀ < 0 := mul_neg_of_pos_of_neg hηγ (sub_neg.mpr hsub)
  let h : ℝ → ℝ := fun s ↦ p.ξ * s - (p.η + p.γ) + jumpLogDrift ν ε s
  have hh_dfe : h (p.θ / p.η) = r₀ := by
    dsimp only [h, r₀]
    rw [← paperPhi_def, stochRepro_def, SIRParams.basicRepro_def]
    field_simp [hη.ne', hηγ.ne']
    ring
  have hh_cont : ContinuousOn h (Icc 0 M₀) :=
    ((continuousOn_const.mul continuousOn_id).sub continuousOn_const).add
      (jumpLogDrift_continuousOn (ν := ν) hbound)
  have hca := hh_cont (p.θ / p.η) hs0_icc
  rw [Metric.continuousWithinAt_iff] at hca
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hca ((-r₀) / 2) (by linarith)
  obtain ⟨hε, B, hB_nn, hBM, hε_bd⟩ := hbound
  let L_lip : ℝ := B / (1 - B * M₀)
  have hL_nn : 0 ≤ L_lip := div_nonneg hB_nn (by linarith)
  let lam := ν.real Set.univ
  have hlam_nn : 0 ≤ lam := ENNReal.toReal_nonneg
  let δ_lip : ℝ := (-r₀) / (8 * (L_lip + 1) * (3 * lam + 2))
  have hδlip_pos : 0 < δ_lip := by
    dsimp only [δ_lip]
    have hr_pos : 0 < -r₀ := by linarith
    positivity
  let δ_1 := min (min (δ₀ / 2) (p.θ / (2 * p.η))) δ_lip
  have hδ1_pos : 0 < δ_1 :=
    lt_min (lt_min (half_pos hδ₀_pos) (div_pos hθ (by positivity))) hδlip_pos
  have hδ1_lt_δ₀ : δ_1 < δ₀ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδ₀_pos)
  have hδ1_le_lip : δ_1 ≤ δ_lip := min_le_right _ _
  let δ_S := δ_1 / 3
  let δ_R := δ_1 / 6
  let α := p.η + p.ρ
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  let I_max := min (δ_1 / 6) (α * δ_1 / (6 * (p.γ + 1)))
  have hImax_pos : 0 < I_max := lt_min (by positivity) (by positivity)
  obtain ⟨B_cnt, H_cnt, hBcnt_pos, hHcnt_meas, hHcnt_prob, hHcnt_bd⟩ :=
    exists_giry_jumpCount_linear_bound ν
  obtain ⟨B_stay, H_stay, hBstay_pos, hHstay_meas, hHstay_prob, hHstay_bd⟩ :=
    exists_giry_const_compPoissonInt_stay_bound ν hε hB_nn hBM hε_bd hs0_icc
      (slope := (-r₀) / 8) (by linarith)
  let B_tot : ℝ := B_stay + L_lip * δ_1 * B_cnt
  have hBtot_pos : 0 < B_tot := by positivity
  let δ_I := min (I_max / 2) (I_max * Real.exp (-B_tot - 1))
  have hδI_pos : 0 < δ_I := lt_min (half_pos hImax_pos) (mul_pos hImax_pos (Real.exp_pos _))
  let H_fail : Set (Measure (ℝ≥0 × Z)) := H_cnt ∪ H_stay
  refine ⟨δ_S, δ_I, δ_R, H_fail, by positivity, hδI_pos, by positivity,
    hHcnt_meas.union hHstay_meas, ?_, ?_⟩
  · intro Ω _ P Prm hPrm
    have hpre : {ω | Prm ω ∈ H_fail} = {ω | Prm ω ∈ H_cnt} ∪ {ω | Prm ω ∈ H_stay} := by
      ext ω; simp [H_fail]
    rw [hpre]
    calc
      P ({ω | Prm ω ∈ H_cnt} ∪ {ω | Prm ω ∈ H_stay})
        ≤ P {ω | Prm ω ∈ H_cnt} + P {ω | Prm ω ∈ H_stay} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) :=
          add_le_add (hHcnt_prob hPrm) (hHstay_prob hPrm)
      _ = ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  · intro μ hμ hnot y hy hyM hyS hyI hyR
    have hnot_cnt : μ ∉ H_cnt := fun hm ↦ hnot (Or.inl hm)
    have hnot_stay : μ ∉ H_stay := fun hm ↦ hnot (Or.inr hm)
    have hy_nn := posOrthant3_subset_nonnegOrthant3 hy
    have hMy_le : max (totalPop y) (p.θ / p.η) ≤ M₀ := max_le hyM hM₀
    have hbound_y : HasJumpPositivityBound ε (max (totalPop y) (p.θ / p.η)) :=
      ⟨hε, B, hB_nn, (mul_le_mul_of_nonneg_left hMy_le hB_nn).trans_lt hBM, hε_bd⟩
    let X := sirJumpSol p ν ε μ y
    let SProc : Measure (ℝ≥0 × Z) → ℝ → ℝ := fun μ' s ↦ sirJumpSol p ν ε μ' y s 0
    have hstep_lt : ∀ t ≥ (0 : ℝ), (∀ s ∈ Ico 0 t, X s 1 < I_max) →
        Real.log (X t 1) ≤ Real.log (y 1) + B_tot + (r₀ / 4) * t ∧ X t 1 < I_max := by
      intro t ht hsub_ico
      have hR_le : ∀ s ∈ Ico 0 t, X s 2 ≤ δ_1 / 3 := by
        intro s hs
        have hid := hμ.exp_mul_sirJumpSol_two_eq (ν := ν) (ε := ε) hp.isNonneg hy_nn hbound_y hs.1
        dsimp only at hid
        have hint_all : IntervalIntegrable (fun r ↦ Real.exp (α * r) * p.γ * X r 1) volume 0 s := by
          have hint1 : IntervalIntegrable (fun r ↦ X r 1) volume 0 s :=
            intervalIntegrable_piecewise_sirJumpSol (ν := ν) (ε := ε) hp.isNonneg hy_nn
              hbound_y hμ (continuous_apply 1).continuousOn hs.1
          have hcont : ContinuousOn (fun r ↦ Real.exp (α * r) * p.γ) (uIcc 0 s) := by
            rw [uIcc_of_le hs.1]
            exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
              continuousOn_const
          exact (hint1.continuousOn_mul hcont).congr fun r _ ↦ by ring
        have hint_le : ∫ r in (0 : ℝ)..s, Real.exp (α * r) * p.γ * X r 1 ≤
            (p.γ * I_max / α) * Real.exp (α * s) := by
          have hftc : ∫ r in (0 : ℝ)..s, Real.exp (α * r) * p.γ * I_max =
              (p.γ * I_max / α) * (Real.exp (α * s) - 1) := by
            have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (a := 0) (b := s) (f := fun r ↦ (p.γ * I_max / α) * Real.exp (α * r))
              (f' := fun r ↦ Real.exp (α * r) * p.γ * I_max)
              (fun r _ ↦ by
                have hexp : HasDerivAt (fun u ↦ Real.exp (α * u)) (Real.exp (α * r) * α) r :=
                  (((hasDerivAt_id r).const_mul α).congr_deriv (by ring)).exp
                refine (hexp.const_mul (p.γ * I_max / α)).congr_deriv ?_
                field_simp [hα_pos.ne'])
              (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
                continuousOn_const).mul continuousOn_const).intervalIntegrable
            rw [h1, mul_zero, Real.exp_zero]; ring
          have hmono : ∫ r in (0 : ℝ)..s, Real.exp (α * r) * p.γ * X r 1 ≤
              ∫ r in (0 : ℝ)..s, Real.exp (α * r) * p.γ * I_max :=
            intervalIntegral.integral_mono_on hs.1 hint_all
              (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
                continuousOn_const).mul continuousOn_const).intervalIntegrable
              fun r hr ↦ mul_le_mul_of_nonneg_left (hsub_ico r ⟨hr.1, hr.2.trans_lt hs.2⟩).le
                (mul_nonneg (Real.exp_pos _).le hγ.le)
          have hprod := mul_le_mul_of_nonneg_left
            (sub_le_self (Real.exp (α * s)) zero_le_one) (show 0 ≤ p.γ * I_max / α by positivity)
          linarith only [hftc, hmono, hprod]
        have hmul_le : Real.exp (α * s) * X s 2 ≤
            δ_R + (p.γ * I_max / α) * Real.exp (α * s) := by
          dsimp only [α] at hid ⊢
          change Real.exp ((p.η + p.ρ) * s) * X s 2 = _ at hid
          linarith only [hid, hyR, hint_le]
        have hXs2_le : X s 2 ≤ δ_R * Real.exp (-α * s) + p.γ * I_max / α := by
          have hcancel : Real.exp (-α * s) * (Real.exp (α * s) * X s 2) = X s 2 := by
            rw [← mul_assoc, ← Real.exp_add, show -α * s + α * s = 0 by ring, Real.exp_zero,
              one_mul]
          have hrhs : Real.exp (-α * s) * (δ_R + (p.γ * I_max / α) * Real.exp (α * s)) =
              δ_R * Real.exp (-α * s) + p.γ * I_max / α := by
            rw [mul_add, mul_comm (Real.exp (-α * s)) δ_R, ← mul_assoc,
              mul_comm (Real.exp (-α * s)) (p.γ * I_max / α), mul_assoc, ← Real.exp_add,
              show -α * s + α * s = 0 by ring, Real.exp_zero, mul_one]
          have hle' := mul_le_mul_of_nonneg_left hmul_le (Real.exp_pos (-α * s)).le
          linarith only [hcancel, hrhs, hle']
        have hexp_le1 : Real.exp (-α * s) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hα_pos]) hs.1)
        have hratio : p.γ * I_max / α ≤ δ_1 / 6 := by
          have hI_le : I_max ≤ α * δ_1 / (6 * (p.γ + 1)) := min_le_right _ _
          rw [div_le_iff₀ hα_pos]
          have h1 : p.γ * I_max ≤ p.γ * (α * δ_1 / (6 * (p.γ + 1))) :=
            mul_le_mul_of_nonneg_left hI_le hγ.le
          have h2 : p.γ * (α * δ_1 / (6 * (p.γ + 1))) ≤ (δ_1 / 6) * α := by
            rw [mul_div_assoc', div_mul_eq_mul_div, mul_comm δ_1 α,
              div_le_div_iff₀ (by positivity) (by positivity)]
            have hpos_prod : 0 < δ_1 * α := mul_pos hδ1_pos hα_pos
            linarith only [hpos_prod, hγ]
          linarith only [h1, h2]
        have hδR_le : δ_R * Real.exp (-α * s) ≤ δ_R :=
          mul_le_of_le_one_right (by positivity) hexp_le1
        have hδR_eq : δ_R = δ_1 / 6 := rfl
        linarith only [hXs2_le, hratio, hδR_le, hδR_eq]
      have hS_close : ∀ s ∈ Ico 0 t, |X s 0 - p.θ / p.η| ≤ δ_1 := by
        intro s hs
        have hXs := hμ.sirJumpSol_mem_nonnegOrthant3 hp.isNonneg ν hy_nn hbound_y hs.1
        have hN_eq := hμ.totalPop_sirJumpSol_eq hp.isNonneg ν hy_nn hbound_y hs.1
        have hN_close : |totalPop (X s) - p.θ / p.η| ≤ δ_1 / 3 := by
          rw [hN_eq, show p.θ / p.η + (totalPop y - p.θ / p.η) * Real.exp (-p.η * s) - p.θ / p.η =
            (totalPop y - p.θ / p.η) * Real.exp (-p.η * s) by ring, abs_mul,
            abs_of_pos (Real.exp_pos _)]
          have hexp1 : Real.exp (-p.η * s) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hη]) hs.1)
          exact (mul_le_of_le_one_right (abs_nonneg _) hexp1).trans hyS
        have hS_sub : X s 0 - p.θ / p.η = (totalPop (X s) - p.θ / p.η) - X s 1 - X s 2 := by
          simp only [totalPop_def]; ring
        rw [hS_sub]
        have htri1 := abs_sub ((totalPop (X s) - p.θ / p.η) - X s 1) (X s 2)
        have htri2 := abs_sub (totalPop (X s) - p.θ / p.η) (X s 1)
        have habs1 : |X s 1| = X s 1 := abs_of_nonneg (hXs.1 1)
        have habs2 : |X s 2| = X s 2 := abs_of_nonneg (hXs.1 2)
        change |totalPop (X s) - p.θ / p.η - X s 1 - X s 2| ≤
          |totalPop (X s) - p.θ / p.η - X s 1| + |X s 2| at htri1
        change |totalPop (X s) - p.θ / p.η - X s 1| ≤
          |totalPop (X s) - p.θ / p.η| + |X s 1| at htri2
        rw [habs2] at htri1
        rw [habs1] at htri2
        have hI_le : X s 1 ≤ δ_1 / 6 := (hsub_ico s hs).le.trans (min_le_left _ _)
        have hR_s := hR_le s hs
        linarith only [htri1, htri2, hN_close, hI_le, hR_s, hδ1_pos]
      have hh_ico : ∀ s ∈ Ico 0 t, h (X s 0) ≤ r₀ / 2 := by
        intro s hs
        have hXs := hμ.sirJumpSol_mem_nonnegOrthant3 hp.isNonneg ν hy_nn hbound_y hs.1
        have hXs0_M : X s 0 ≤ M₀ :=
          ((coord_le_totalPop_of_mem_nonnegOrthant3 hXs.1 0).trans hXs.2).trans hMy_le
        have hS_dist : dist (X s 0) (p.θ / p.η) < δ₀ := by
          rw [Real.dist_eq]
          exact (hS_close s hs).trans_lt hδ1_lt_δ₀
        have hnear := hδ₀ ⟨hXs.1 0, hXs0_M⟩ hS_dist
        rw [Real.dist_eq, abs_lt] at hnear
        have hnear2 := hnear.2
        linarith only [hh_dfe, hnear2]
      have hint_h_le : ∫ s in (0 : ℝ)..t, h (X s 0) ≤ (r₀ / 2) * t := by
        have hint_1 : IntervalIntegrable (fun s ↦ p.ξ * X s 0 - (p.η + p.γ)) volume 0 t := by
          have hc_f : ContinuousOn (fun z : Fin 3 → ℝ ↦ p.ξ * z 0 - (p.η + p.γ)) nonnegOrthant3 :=
            (continuousOn_const.mul ((continuous_apply 0).continuousOn)).sub continuousOn_const
          exact intervalIntegrable_piecewise_sirJumpSol (ν := ν) (ε := ε) hp.isNonneg hy_nn
            hbound_y hμ hc_f ht
        have hint_2 : IntervalIntegrable (fun s ↦ jumpLogDrift ν ε (X s 0)) volume 0 t := by
          let M_y := max (totalPop y) (p.θ / p.η)
          have hMy_pos : 0 < M_y := lt_of_lt_of_le (div_pos hθ hη) (le_max_right _ _)
          let safeDrift : (Fin 3 → ℝ) → ℝ := fun z ↦ jumpLogDrift ν ε (min (max (z 0) 0) M_y)
          have hc_s : ContinuousOn safeDrift nonnegOrthant3 :=
            (jumpLogDrift_continuousOn (ν := ν) hbound_y).comp
              (((continuous_apply 0).max continuous_const).min continuous_const).continuousOn
              fun z _ ↦ ⟨le_min (le_max_right _ _) hMy_pos.le, min_le_right _ _⟩
          refine (intervalIntegrable_piecewise_sirJumpSol (ν := ν) (ε := ε) hp.isNonneg hy_nn
            hbound_y hμ hc_s ht).congr fun s hs ↦ ?_
          rw [uIoc_of_le ht] at hs
          have hXs := hμ.sirJumpSol_mem_nonnegOrthant3 hp.isNonneg ν hy_nn hbound_y hs.1.le
          simp only [safeDrift, max_eq_left (hXs.1 0)]
          rw [min_eq_left ((coord_le_totalPop_of_mem_nonnegOrthant3 hXs.1 0).trans hXs.2)]
        have hint_h : IntervalIntegrable (fun s ↦ h (X s 0)) volume 0 t := hint_1.add hint_2
        let g : ℝ → ℝ := fun s ↦ if s < t then h (X s 0) else r₀ / 2
        have hae_hg : ∀ᵐ s ∂volume, s ∈ uIoc 0 t → h (X s 0) = g s := by
          have hne : ∀ᵐ s ∂volume, s ≠ t := compl_mem_ae_iff.mpr (measure_singleton t)
          filter_upwards [hne] with s hst hs_mem
          rw [uIoc_of_le ht] at hs_mem
          simp only [g, ite_eq_left (lt_of_le_of_ne hs_mem.2 hst)]
        have heq_g : ∫ s in (0 : ℝ)..t, h (X s 0) = ∫ s in (0 : ℝ)..t, g s :=
          intervalIntegral.integral_congr_ae hae_hg
        have hint_g : IntervalIntegrable g volume 0 t :=
          hint_h.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae_hg)
        have hmono_g : ∫ s in (0 : ℝ)..t, g s ≤ ∫ _ in (0 : ℝ)..t, (r₀ / 2) :=
          intervalIntegral.integral_mono_on ht hint_g intervalIntegrable_const fun s hs ↦ by
            dsimp only [g]
            split_ifs with hlt
            · exact hh_ico s ⟨hs.1, hlt⟩
            · exact le_rfl
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at hmono_g
        linarith
      have hcomp_diff := abs_compPoissonInt_sub_const_le hp.isNonneg hM₀ hε hB_nn hBM hε_bd
        hs0_icc hδ1_pos.le hy_nn hyM hμ ht hS_close
      dsimp only at hcomp_diff
      have hcnt_t := hHcnt_bd μ hμ hnot_cnt t ht
      have hconst_t := hHstay_bd μ hμ hnot_stay t ht
      have hlip_slope : L_lip * δ_1 * (3 * lam + 2) ≤ (-r₀) / 8 := by
        have h1 : L_lip * δ_1 ≤ (L_lip + 1) * δ_lip :=
          mul_le_mul (by linarith) hδ1_le_lip hδ1_pos.le (by positivity)
        have h2 : (L_lip + 1) * δ_lip * (3 * lam + 2) = (-r₀) / 8 := by
          dsimp only [δ_lip]
          field_simp [show (L_lip + 1 : ℝ) ≠ 0 by positivity,
            show (3 * lam + 2 : ℝ) ≠ 0 by positivity]
        calc
          L_lip * δ_1 * (3 * lam + 2)
            ≤ (L_lip + 1) * δ_lip * (3 * lam + 2) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (-r₀) / 8 := h2
      have hcomp_t_le : compPoissonInt SProc (logJumpKernel ε) ν μ t ≤
          ((-r₀) / 4) * t + B_tot := by
        have htri := abs_add_le
          (compPoissonInt (fun _ _ ↦ p.θ / p.η) (logJumpKernel ε) ν μ t)
          (compPoissonInt SProc (logJumpKernel ε) ν μ t -
            compPoissonInt (fun _ _ ↦ p.θ / p.η) (logJumpKernel ε) ν μ t)
        rw [add_sub_cancel] at htri
        have hle_abs : compPoissonInt SProc (logJumpKernel ε) ν μ t ≤
            |compPoissonInt SProc (logJumpKernel ε) ν μ t| := le_abs_self _
        have hsum_cnt : (jumpCount μ t.toNNReal : ℝ) + lam * t ≤ (3 * lam + 2) * t + B_cnt := by
          change (jumpCount μ t.toNNReal : ℝ) + ν.real Set.univ * t ≤
            (3 * ν.real Set.univ + 2) * t + B_cnt
          linarith only [hcnt_t]
        have hdiff_le : L_lip * δ_1 * ((jumpCount μ t.toNNReal : ℝ) + lam * t) ≤
            ((-r₀) / 8) * t + L_lip * δ_1 * B_cnt := by
          have hmul := mul_le_mul_of_nonneg_left hsum_cnt (mul_nonneg hL_nn hδ1_pos.le)
          have hdist_r : L_lip * δ_1 * ((3 * lam + 2) * t + B_cnt) =
              L_lip * δ_1 * (3 * lam + 2) * t + L_lip * δ_1 * B_cnt := by ring
          rw [hdist_r] at hmul
          have hslope_t : L_lip * δ_1 * (3 * lam + 2) * t ≤ ((-r₀) / 8) * t :=
            mul_le_mul_of_nonneg_right hlip_slope ht
          linarith only [hmul, hslope_t]
        have hcomp_diff' :
            |compPoissonInt SProc (logJumpKernel ε) ν μ t -
              compPoissonInt (fun _ _ ↦ p.θ / p.η) (logJumpKernel ε) ν μ t| ≤
            L_lip * δ_1 * ((jumpCount μ t.toNNReal : ℝ) + lam * t) := hcomp_diff
        have hBtot_eq : B_tot = B_stay + L_lip * δ_1 * B_cnt := rfl
        linarith only [hle_abs, htri, hconst_t, hcomp_diff', hdiff_le, hBtot_eq]
      have hlog_eq := hμ.log_sirJumpSol_one_sub_log_zero (ν := ν) (ε := ε)
        hp.isNonneg hy hbound_y ht
      dsimp only [Pi.add_apply] at hlog_eq ⊢
      have hlog_bd : Real.log (X t 1) ≤ Real.log (y 1) + B_tot + (r₀ / 4) * t := by
        have hint_h_le' :
            (∫ s in (0 : ℝ)..t, (p.ξ * X s 0 - (p.η + p.γ) + jumpLogDrift ν ε (X s 0))) ≤
            (r₀ / 2) * t := hint_h_le
        linarith only [hlog_eq, hint_h_le', hcomp_t_le]
      refine ⟨hlog_bd, ?_⟩
      have hXt1_pos : 0 < X t 1 := hμ.sirJumpSol_mem_posOrthant3 hp.isNonneg ν hy hbound_y ht 1
      have hlog_y1 : Real.log (y 1) ≤ Real.log δ_I := Real.log_le_log (hy 1) hyI
      have hlog_δI : Real.log δ_I ≤ Real.log I_max - B_tot - 1 := by
        have h1 : Real.log δ_I ≤ Real.log (I_max * Real.exp (-B_tot - 1)) :=
          Real.log_le_log hδI_pos (min_le_right _ _)
        rw [Real.log_mul hImax_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
        linarith only [h1]
      have hr_t_nonpos : (r₀ / 4) * t ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith only [hr₀_neg]) ht
      exact (Real.log_lt_log_iff hXt1_pos hImax_pos).mp
        (by linarith only [hlog_bd, hlog_y1, hlog_δI, hr_t_nonpos])
    have hall_lt : ∀ t ≥ (0 : ℝ), X t 1 < I_max := by
      by_contra! hex
      let E : Set ℝ := {t : ℝ | 0 ≤ t ∧ I_max ≤ X t 1}
      have hE_ne : E.Nonempty := hex
      have hE_bdd : BddBelow E := ⟨0, fun _ ht ↦ ht.1⟩
      let tStar := sInf E
      have htStar_nn : 0 ≤ tStar := le_csInf hE_ne fun _ ht ↦ ht.1
      have hico_lt : ∀ s ∈ Ico 0 tStar, X s 1 < I_max := by
        intro s hs
        by_contra! hge
        exact (csInf_le hE_bdd ⟨hs.1, hge⟩).not_gt hs.2
      have htStar_lt : X tStar 1 < I_max := (hstep_lt tStar htStar_nn hico_lt).2
      have hrc : ContinuousWithinAt (fun r : ℝ ↦ X r 1) (Ici tStar) tStar :=
        (continuous_apply 1).continuousAt.comp_continuousWithinAt
          (hμ.continuousWithinAt_sirJumpSol_Ici hp.isNonneg ν hy_nn hbound_y htStar_nn)
      have hev_lt : ∀ᶠ r in 𝓝[≥] tStar, X r 1 < I_max :=
        hrc.eventually (Iio_mem_nhds htStar_lt)
      rw [nhdsWithin, eventually_inf_principal] at hev_lt
      obtain ⟨η_rc, hη_rc_pos, hη_rc⟩ := Metric.eventually_nhds_iff.mp hev_lt
      have htStar_le : tStar + η_rc / 2 ≤ tStar := by
        refine le_csInf hE_ne fun r hr ↦ ?_
        by_contra! hlt_r
        have hr_ge : tStar ≤ r := csInf_le hE_bdd hr
        have hdist : dist r tStar < η_rc := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr_ge)]
          linarith
        exact (hη_rc hdist hr_ge).not_ge hr.2
      linarith
    have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (Real.log (y 1) + B_tot + (r₀ / 4) * t))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ Real.exp (Real.log (y 1) + B_tot) * Real.exp ((r₀ / 4) * t))
          atTop (𝓝 (Real.exp (Real.log (y 1) + B_tot) * 0)) :=
        tendsto_const_nhds.mul
          (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith)))
      rw [mul_zero] at h1
      exact h1.congr fun t ↦ (Real.exp_add _ _).symm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim ?_ ?_
    · exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        (hμ.sirJumpSol_mem_nonnegOrthant3 hp.isNonneg ν hy_nn hbound_y ht).1 1
    · exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
        have hpos := hμ.sirJumpSol_mem_posOrthant3 hp.isNonneg ν hy hbound_y ht 1
        rw [← Real.exp_log hpos]
        exact Real.exp_le_exp.mpr (hstep_lt t ht fun s hs ↦ hall_lt s hs.1).1

end UniformTrap

end Papers.arxiv_2112_14876
