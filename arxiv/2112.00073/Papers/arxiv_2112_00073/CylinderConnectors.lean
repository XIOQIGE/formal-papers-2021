module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael K.-H. Kiessling, Eric Ling, A.
   Shadi Tahvildar-Zadeh, "On the discrete Dirac spectrum of a point electron in the
   zero-gravity Kerr–Newman spacetime", arXiv:2112.00073, https://arxiv.org/abs/2112.00073, DOI:
   https://doi.org/10.1063/5.0084471. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2112_00073.CylinderContinuity

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Signed Area and Existence of Saddles Connectors on Finite Cylinders

This module completes Section 3.2 of Kiessling, Ling, and Tahvildar-Zadeh (2022),
`arXiv:2112.00073` by establishing Proposition 3.4 (`prop_saddles_conn`):

1. `signedArea`: the Green's-theorem signed area `a(μ) = ∫_{x_-}^{x_+} (y^+_μ - 2π N - y^-_μ) dx`.
2. `integrable_f_xFlow`: integrability of `τ ↦ V.f (xFlow τ)` on `ℝ`.
3. `continuousOn_signedArea`: continuity of `a(μ)` on `V.I` via Lebesgue dominated convergence.
4. `prop_saddles_conn`: existence of a saddles connector with winding number `N` in `[μ', μ'')`
   whenever `w_{μ'} ≤ N` and `N + 1 ≤ w_{μ''}`.

## Main declarations

* `signedArea`, `integrable_f_xFlow`, `continuousOn_signedArea`, `prop_saddles_conn`.

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`), Section 3.2:
  Proposition `\label{saddles conn prop}` (Prop. 3.4).
-/

@[expose] public section

open Filter MeasureTheory Real Set Topology

namespace Papers.arxiv_2112_00073

noncomputable section

/-- Signed area `a(μ) = ∫_{x_-}^{x_+} (y^+_μ - 2π N - y^-_μ) dx` between the unstable saddle
orbit `W^-_μ` and the `N`-shifted stable saddle orbit `σ_μ` (eq. in Prop. 3.4). -/
def signedArea (V : CylinderVectorField) (xFlow sMinus sPlus : ℝ → ℝ) (N : ℤ) (μ : ℝ) : ℝ :=
  ∫ τ : ℝ, ((stableSaddleOrbit V xFlow sPlus μ τ - 2 * Real.pi * N) -
    unstableSaddleOrbit V xFlow sMinus μ τ) * V.f (xFlow τ)

lemma signedArea_def (V : CylinderVectorField) (xFlow sMinus sPlus : ℝ → ℝ) (N : ℤ) (μ : ℝ) :
    signedArea V xFlow sMinus sPlus N μ =
      ∫ τ : ℝ, ((stableSaddleOrbit V xFlow sPlus μ τ - 2 * Real.pi * N) -
        unstableSaddleOrbit V xFlow sMinus μ τ) * V.f (xFlow τ) := rfl

/-- Integrability of `τ ↦ V.f (xFlow τ)` over `ℝ` with total mass `V.xPlus - V.xMinus`. -/
lemma integrable_f_xFlow {V : CylinderVectorField} (hflow : HasRightwardFlow V)
    {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow) :
    Integrable (fun τ : ℝ ↦ V.f (xFlow τ)) volume := by
  have hnonneg : ∀ τ : ℝ, 0 ≤ V.f (xFlow τ) :=
    fun τ ↦ (hflow.f_pos (xFlow τ) (hxFlow.mem_Ioo τ)).le
  have hioi : IntegrableOn (fun τ : ℝ ↦ V.f (xFlow τ)) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun τ _ ↦ hxFlow.hasDeriv τ)
      (fun τ _ ↦ hnonneg τ) hxFlow.tendsto_top
  have hiic_neg : IntegrableOn (fun s : ℝ ↦ V.f (xFlow (-s))) (Set.Ioi 0) := by
    refine integrableOn_Ioi_deriv_of_nonneg' (a := 0) (g := fun s ↦ -xFlow (-s))
      (fun s _ ↦ ?_) (fun s _ ↦ hnonneg (-s))
      (hxFlow.tendsto_bot.comp tendsto_neg_atTop_atBot).neg
    have hd := ((hxFlow.hasDeriv (-s)).comp s (hasDerivAt_neg s)).neg
    exact hd.congr_deriv (by ring)
  have hiio : IntegrableOn (fun τ : ℝ ↦ V.f (xFlow τ)) (Set.Iio 0) := by
    have hpre : (Neg.neg ⁻¹' Set.Iio (0 : ℝ)) = Set.Ioi 0 := by ext s; simp
    have hemp := (MeasurePreserving.integrableOn_comp_preimage
      (Measure.measurePreserving_neg volume) (Homeomorph.neg ℝ).measurableEmbedding
      (f := fun τ : ℝ ↦ V.f (xFlow τ)) (s := Set.Iio 0)).mp
    rw [hpre] at hemp
    exact hemp hiic_neg
  have huniv : IntegrableOn (fun τ : ℝ ↦ V.f (xFlow τ)) Set.univ := by
    have hsub : Set.univ = ({(0 : ℝ)} ∪ Set.Iio 0) ∪ Set.Ioi 0 := by
      ext x
      rcases lt_trichotomy x 0 with h | h | h <;> simp [h]
    rw [hsub]
    exact ((integrableOn_singleton (x := (0 : ℝ)) (hx := by simp)).union hiio).union hioi
  exact integrableOn_univ.mp huniv

private lemma bounded_of_continuous_tendsto {φ : ℝ → ℝ} {Lminus Lplus : ℝ}
    (hcont : Continuous φ) (hbot : Tendsto φ atBot (𝓝 Lminus))
    (htop : Tendsto φ atTop (𝓝 Lplus)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℝ, |φ τ| ≤ B := by
  obtain ⟨A, hA⟩ := eventually_atBot.mp (hbot.eventually (Metric.ball_mem_nhds Lminus one_pos))
  obtain ⟨B, hB⟩ := eventually_atTop.mp (htop.eventually (Metric.ball_mem_nhds Lplus one_pos))
  set a : ℝ := min A B
  set b : ℝ := max A B
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max (|Lminus| + 1) (max (|Lplus| + 1) M), by positivity, fun τ ↦ ?_⟩
  by_cases h1 : τ ≤ A
  · have hd := hA τ h1
    rw [Real.dist_eq] at hd
    have h_abs : |φ τ| ≤ |Lminus| + 1 := by
      calc
        |φ τ| = |(φ τ - Lminus) + Lminus| := by ring_nf
        _ ≤ |φ τ - Lminus| + |Lminus| := abs_add_le _ _
        _ ≤ 1 + |Lminus| := by linarith
        _ = |Lminus| + 1 := by ring
    exact h_abs.trans (le_max_left _ _)
  · by_cases h2 : B ≤ τ
    · have hd := hB τ h2
      rw [Real.dist_eq] at hd
      have h_abs : |φ τ| ≤ |Lplus| + 1 := by
        calc
          |φ τ| = |(φ τ - Lplus) + Lplus| := by ring_nf
          _ ≤ |φ τ - Lplus| + |Lplus| := abs_add_le _ _
          _ ≤ 1 + |Lplus| := by linarith
          _ = |Lplus| + 1 := by ring
      exact h_abs.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hmem : τ ∈ Set.Icc a b := ⟨(min_le_left A B).trans (not_le.mp h1).le,
        (not_le.mp h2).le.trans (le_max_right A B)⟩
      have hbd := hM τ hmem
      rw [Real.norm_eq_abs] at hbd
      exact hbd.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Continuity of the signed area `μ ↦ signedArea ... N μ` on `V.I`. -/
theorem continuousOn_signedArea {V : CylinderVectorField} (hreg : IsCylinderReg V)
    (hflow : HasRightwardFlow V) {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow)
    {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    (hmono : IsMonotoneInParam V) (hhet : IsHeteroclinicCylinderFlow V xFlow) (N : ℤ) :
    ContinuousOn (signedArea V xFlow sMinus sPlus N) V.I := by
  have hf_int := integrable_f_xFlow hflow hxFlow
  have hf_cont : Continuous (fun τ : ℝ ↦ V.f (xFlow τ)) :=
    hreg.f_smooth.continuous.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hxFlow.hasDeriv t).continuousAt)
  have hf_nn : ∀ τ : ℝ, 0 ≤ V.f (xFlow τ) :=
    fun τ ↦ (hflow.f_pos (xFlow τ) (hxFlow.mem_Ioo τ)).le
  have horbit_bdd : ∀ μ ∈ V.I,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℝ, |unstableSaddleOrbit V xFlow sMinus μ τ| ≤ B ∧
        |stableSaddleOrbit V xFlow sPlus μ τ| ≤ B := by
    intro μ hμ
    have hyM_cont : Continuous (unstableSaddleOrbit V xFlow sMinus μ) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ t).continuousAt
    have hyP_cont : Continuous (stableSaddleOrbit V xFlow sPlus μ) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (stableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ t).continuousAt
    obtain ⟨hlim_top, _⟩ := unstableSaddleOrbit_tendsto_top hreg hxFlow heq hhet hμ
    obtain ⟨hlim_bot, _⟩ := stableSaddleOrbit_tendsto_bot hreg hxFlow heq hhet hμ
    obtain ⟨BM, hBM0, hBM⟩ := bounded_of_continuous_tendsto hyM_cont
      (unstableSaddleOrbit_tendsto hreg hxFlow heq hμ) hlim_top
    obtain ⟨BP, hBP0, hBP⟩ := bounded_of_continuous_tendsto hyP_cont
      hlim_bot (stableSaddleOrbit_tendsto hreg hxFlow heq hμ)
    exact ⟨max BM BP, le_max_of_le_left hBM0, fun τ ↦
      ⟨(hBM τ).trans (le_max_left _ _), (hBP τ).trans (le_max_right _ _)⟩⟩
  intro μ₀ hμ₀
  obtain ⟨x_int, hx_int⟩ := hreg.I_int_nonempty
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx_int
  obtain ⟨r_int, hr_int, hball_int⟩ := hx_int
  have hbracket : ∃ μ₁ ∈ V.I, ∃ μ₂ ∈ V.I, μ₁ ≤ μ₀ ∧ μ₀ ≤ μ₂ ∧
      ∃ δ > 0, ∀ μ ∈ V.I, |μ - μ₀| < δ → μ ∈ Set.Icc μ₁ μ₂ := by
    by_cases hL : ∃ μ₁ ∈ V.I, μ₁ < μ₀
    · obtain ⟨μ₁, hμ₁, hlt₁⟩ := hL
      by_cases hR : ∃ μ₂ ∈ V.I, μ₀ < μ₂
      · obtain ⟨μ₂, hμ₂, hlt₂⟩ := hR
        refine ⟨μ₁, hμ₁, μ₂, hμ₂, hlt₁.le, hlt₂.le, min (μ₀ - μ₁) (μ₂ - μ₀),
          lt_min (sub_pos.mpr hlt₁) (sub_pos.mpr hlt₂), fun μ _ hdist ↦ ?_⟩
        rw [abs_lt] at hdist
        exact ⟨by linarith [min_le_left (μ₀ - μ₁) (μ₂ - μ₀)],
          by linarith [min_le_right (μ₀ - μ₁) (μ₂ - μ₀)]⟩
      · refine ⟨μ₁, hμ₁, μ₀, hμ₀, hlt₁.le, le_rfl, μ₀ - μ₁, sub_pos.mpr hlt₁,
          fun μ hμ hdist ↦ ?_⟩
        rw [abs_lt] at hdist
        exact ⟨by linarith, not_lt.mp fun hgt ↦ hR ⟨μ, hμ, hgt⟩⟩
    · have hgt_int : μ₀ < x_int := by
        by_contra hle
        have hlt_pt : x_int - r_int / 2 < μ₀ := by linarith
        have hmem_pt : x_int - r_int / 2 ∈ V.I := hball_int (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
        exact hL ⟨x_int - r_int / 2, hmem_pt, hlt_pt⟩
      refine ⟨μ₀, hμ₀, x_int, hball_int (Metric.mem_ball_self hr_int), le_rfl, hgt_int.le,
        x_int - μ₀, sub_pos.mpr hgt_int, fun μ hμ hdist ↦ ?_⟩
      rw [abs_lt] at hdist
      exact ⟨not_lt.mp fun hlt ↦ hL ⟨μ, hμ, hlt⟩, by linarith⟩
  obtain ⟨μ₁, hμ₁, μ₂, hμ₂, _, _, δ_box, hδ_box, hmem_box⟩ := hbracket
  obtain ⟨B₁, _, hB₁⟩ := horbit_bdd μ₁ hμ₁
  obtain ⟨B₂, _, hB₂⟩ := horbit_bdd μ₂ hμ₂
  set C : ℝ := 2 * max B₁ B₂ + 2 * Real.pi * |(N : ℝ)|
  have hdom : ∀ μ ∈ Set.Icc μ₁ μ₂, ∀ τ : ℝ,
      ‖((stableSaddleOrbit V xFlow sPlus μ τ - 2 * Real.pi * N) -
        unstableSaddleOrbit V xFlow sMinus μ τ) * V.f (xFlow τ)‖ ≤ C * V.f (xFlow τ) := by
    intro μ hμ_icc τ
    have hμ_in : μ ∈ V.I := hreg.I_convex.ordConnected.out hμ₁ hμ₂ hμ_icc
    have hyM_lo := antitoneOn_unstableSaddleOrbit hreg hxFlow heq hmono τ hμ_in hμ₂ hμ_icc.2
    have hyM_hi := antitoneOn_unstableSaddleOrbit hreg hxFlow heq hmono τ hμ₁ hμ_in hμ_icc.1
    have hyP_lo := monotoneOn_stableSaddleOrbit hreg hxFlow heq hmono τ hμ₁ hμ_in hμ_icc.1
    have hyP_hi := monotoneOn_stableSaddleOrbit hreg hxFlow heq hmono τ hμ_in hμ₂ hμ_icc.2
    have hm1 := abs_le.mp (hB₁ τ).1
    have hm2 := abs_le.mp (hB₂ τ).1
    have hp1 := abs_le.mp (hB₁ τ).2
    have hp2 := abs_le.mp (hB₂ τ).2
    have hyM_abs : |unstableSaddleOrbit V xFlow sMinus μ τ| ≤ max B₁ B₂ :=
      abs_le.mpr ⟨by linarith [le_max_right B₁ B₂], by linarith [le_max_left B₁ B₂]⟩
    have hyP_abs : |stableSaddleOrbit V xFlow sPlus μ τ| ≤ max B₁ B₂ :=
      abs_le.mpr ⟨by linarith [le_max_left B₁ B₂], by linarith [le_max_right B₁ B₂]⟩
    have hdiff_le : |(stableSaddleOrbit V xFlow sPlus μ τ - 2 * Real.pi * N) -
        unstableSaddleOrbit V xFlow sMinus μ τ| ≤ C := by
      calc
        |(stableSaddleOrbit V xFlow sPlus μ τ - 2 * Real.pi * N) -
            unstableSaddleOrbit V xFlow sMinus μ τ|
            ≤ |stableSaddleOrbit V xFlow sPlus μ τ - 2 * Real.pi * N| +
              |unstableSaddleOrbit V xFlow sMinus μ τ| := abs_sub _ _
        _ ≤ (|stableSaddleOrbit V xFlow sPlus μ τ| + |2 * Real.pi * (N : ℝ)|) +
            |unstableSaddleOrbit V xFlow sMinus μ τ| := by
              linarith [abs_sub (stableSaddleOrbit V xFlow sPlus μ τ) (2 * Real.pi * N)]
        _ ≤ C := by
            rw [abs_mul, abs_of_pos Real.two_pi_pos]
            have h1 := hyP_abs
            have h2 := hyM_abs
            dsimp only [C]
            linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn τ)]
    exact mul_le_mul_of_nonneg_right hdiff_le (hf_nn τ)
  refine Filter.tendsto_iff_seq_tendsto.mpr fun seq hseq ↦ ?_
  have hseq_nhds : Tendsto seq atTop (𝓝 μ₀) := hseq.mono_right nhdsWithin_le_nhds
  have hseq_mem : ∀ᶠ n in atTop, seq n ∈ V.I := (tendsto_nhdsWithin_iff.mp hseq).2
  have hseq_ball : ∀ᶠ n in atTop, |seq n - μ₀| < δ_box := by
    simpa only [Real.dist_eq] using hseq_nhds.eventually (Metric.ball_mem_nhds μ₀ hδ_box)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hseq_mem.and hseq_ball)
  rw [← tendsto_add_atTop_iff_nat N₀]
  set seq' : ℕ → ℝ := fun n ↦ seq (n + N₀)
  have hseq'_icc : ∀ n : ℕ, seq' n ∈ Set.Icc μ₁ μ₂ := fun n ↦
    hmem_box (seq' n) (hN₀ (n + N₀) (Nat.le_add_left _ _)).1
      (hN₀ (n + N₀) (Nat.le_add_left _ _)).2
  have hseq'_in : ∀ n : ℕ, seq' n ∈ V.I := fun n ↦ (hN₀ (n + N₀) (Nat.le_add_left _ _)).1
  have hseq'_tend : Tendsto seq' atTop (𝓝[V.I] μ₀) :=
    hseq.comp (tendsto_add_atTop_nat N₀)
  let F : ℕ → ℝ → ℝ := fun n τ ↦ ((stableSaddleOrbit V xFlow sPlus (seq' n) τ -
      2 * Real.pi * N) - unstableSaddleOrbit V xFlow sMinus (seq' n) τ) * V.f (xFlow τ)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n ↦ by
    have hyM_c : Continuous (unstableSaddleOrbit V xFlow sMinus (seq' n)) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (unstableSaddleOrbit_hasDerivAt hreg hxFlow heq (hseq'_in n) t).continuousAt
    have hyP_c : Continuous (stableSaddleOrbit V xFlow sPlus (seq' n)) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (stableSaddleOrbit_hasDerivAt hreg hxFlow heq (hseq'_in n) t).continuousAt
    exact (((hyP_c.sub continuous_const).sub hyM_c).mul hf_cont).aestronglyMeasurable
  have h_dct := tendsto_integral_of_dominated_convergence (fun τ ↦ C * V.f (xFlow τ))
    (f := fun τ ↦ ((stableSaddleOrbit V xFlow sPlus μ₀ τ - 2 * Real.pi * N) -
      unstableSaddleOrbit V xFlow sMinus μ₀ τ) * V.f (xFlow τ))
    hF_meas (hf_int.const_mul C)
    (fun n ↦ ae_of_all _ fun τ ↦ hdom (seq' n) (hseq'_icc n) τ)
    (ae_of_all _ fun τ ↦ ?_)
  · simpa only [signedArea_def, Function.comp_apply, F, seq'] using h_dct
  · have hP : Tendsto (fun n ↦ stableSaddleOrbit V xFlow sPlus (seq' n) τ) atTop
        (𝓝 (stableSaddleOrbit V xFlow sPlus μ₀ τ)) :=
      ((continuousOn_stableSaddleOrbit_eval hreg hxFlow heq hmono τ) μ₀ hμ₀).tendsto.comp
        hseq'_tend
    have hM : Tendsto (fun n ↦ unstableSaddleOrbit V xFlow sMinus (seq' n) τ) atTop
        (𝓝 (unstableSaddleOrbit V xFlow sMinus μ₀ τ)) :=
      ((continuousOn_unstableSaddleOrbit_eval hreg hxFlow heq hmono τ) μ₀ hμ₀).tendsto.comp
        hseq'_tend
    exact ((hP.sub tendsto_const_nhds).sub hM).mul tendsto_const_nhds

private lemma integral_neg_of_neg {φ : ℝ → ℝ} (hcont : Continuous φ) (hint : Integrable φ volume)
    (hneg : ∀ τ : ℝ, φ τ < 0) :
    ∫ τ : ℝ, φ τ < 0 := by
  obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMaxOn
    (⟨(0 : ℝ), le_rfl, zero_le_one⟩ : (Set.Icc (0 : ℝ) 1).Nonempty) hcont.continuousOn
  have hm_neg : φ m < 0 := hneg m
  have h_iic : ∫ τ in Set.Icc (0 : ℝ) 1, φ τ ≤ φ m := by
    calc
      ∫ τ in Set.Icc (0 : ℝ) 1, φ τ ≤ ∫ _ in Set.Icc (0 : ℝ) 1, φ m := by
        refine setIntegral_mono_on hint.integrableOn
          continuousOn_const.integrableOn_Icc measurableSet_Icc fun τ hτ ↦ hm hτ
      _ = φ m := by simp [Measure.real]
  have h_compl : ∫ τ in (Set.Icc (0 : ℝ) 1)ᶜ, φ τ ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Icc.compl fun τ _ ↦ (hneg τ).le
  have hsplit := integral_add_compl (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) hint
  linarith

private lemma integral_pos_of_pos {φ : ℝ → ℝ} (hcont : Continuous φ) (hint : Integrable φ volume)
    (hpos : ∀ τ : ℝ, 0 < φ τ) :
    0 < ∫ τ : ℝ, φ τ := by
  have hneg := integral_neg_of_neg hcont.neg hint.neg (fun τ ↦ neg_lt_zero.mpr (hpos τ))
  change ∫ τ : ℝ, -φ τ < 0 at hneg
  rw [integral_neg] at hneg
  linarith

/-- Proposition 3.4 (`saddles conn prop`): if `w_{μ'} ≤ N` and `w_{μ''} ≥ N + 1` with `μ' < μ''`,
then there exists `μ ∈ [μ', μ'')` such that `W^-_μ` is a saddles connector with winding number `N`.
-/
theorem prop_saddles_conn {V : CylinderVectorField} (hreg : IsCylinderReg V)
    (hflow : HasRightwardFlow V) {xFlow : ℝ → ℝ} (hxFlow : IsBaseFlow V xFlow)
    {y₀ : ℝ} {nMinus sMinus sPlus nPlus : ℝ → ℝ}
    (heq : HasCylinderEquilibria V y₀ nMinus sMinus sPlus nPlus)
    (hmono : IsMonotoneInParam V) (hhet : IsHeteroclinicCylinderFlow V xFlow)
    (N : ℤ) {μ' μ'' : ℝ} (hμ' : μ' ∈ V.I) (hμ'' : μ'' ∈ V.I) (hlt : μ' < μ'')
    (hw' : windingNumber V xFlow sMinus y₀ μ' ≤ N)
    (hw'' : N + 1 ≤ windingNumber V xFlow sMinus y₀ μ'') :
    ∃ μ ∈ Set.Ico μ' μ'', IsSaddlesConnector V xFlow sMinus sPlus μ N ∧
      windingNumber V xFlow sMinus y₀ μ = N := by
  by_cases hconn' : IsSaddlesConnector V xFlow sMinus sPlus μ' N
  · exact ⟨μ', ⟨le_rfl, hlt⟩, hconn',
      isSaddlesConnector_windingNumber_of_tendsto hreg hxFlow heq hμ' hconn'⟩
  have hf_int := integrable_f_xFlow hflow hxFlow
  have hf_cont : Continuous (fun τ : ℝ ↦ V.f (xFlow τ)) :=
    hreg.f_smooth.continuous.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hxFlow.hasDeriv t).continuousAt)
  have horbit_int : ∀ μ ∈ V.I, Integrable (fun τ : ℝ ↦
      ((stableSaddleOrbit V xFlow sPlus μ τ - 2 * Real.pi * N) -
        unstableSaddleOrbit V xFlow sMinus μ τ) * V.f (xFlow τ)) volume := by
    intro μ hμ
    have hyM_cont : Continuous (unstableSaddleOrbit V xFlow sMinus μ) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ t).continuousAt
    have hyP_cont : Continuous (stableSaddleOrbit V xFlow sPlus μ) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (stableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ t).continuousAt
    obtain ⟨hlim_top, _⟩ := unstableSaddleOrbit_tendsto_top hreg hxFlow heq hhet hμ
    obtain ⟨hlim_bot, _⟩ := stableSaddleOrbit_tendsto_bot hreg hxFlow heq hhet hμ
    obtain ⟨BM, _, hBM⟩ := bounded_of_continuous_tendsto hyM_cont
      (unstableSaddleOrbit_tendsto hreg hxFlow heq hμ) hlim_top
    obtain ⟨BP, _, hBP⟩ := bounded_of_continuous_tendsto hyP_cont
      hlim_bot (stableSaddleOrbit_tendsto hreg hxFlow heq hμ)
    set C : ℝ := BP + 2 * Real.pi * |(N : ℝ)| + BM
    refine (hf_int.const_mul C).mono' (((hyP_cont.sub continuous_const).sub hyM_cont).mul
      hf_cont).aestronglyMeasurable (ae_of_all _ fun τ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hflow.f_pos (xFlow τ) (hxFlow.mem_Ioo τ)).le]
    have hbd : |(stableSaddleOrbit V xFlow sPlus μ τ - 2 * Real.pi * N) -
        unstableSaddleOrbit V xFlow sMinus μ τ| ≤ C := by
      calc
        |(stableSaddleOrbit V xFlow sPlus μ τ - 2 * Real.pi * N) -
            unstableSaddleOrbit V xFlow sMinus μ τ|
            ≤ |stableSaddleOrbit V xFlow sPlus μ τ - 2 * Real.pi * N| +
              |unstableSaddleOrbit V xFlow sMinus μ τ| := abs_sub _ _
        _ ≤ (|stableSaddleOrbit V xFlow sPlus μ τ| + |2 * Real.pi * (N : ℝ)|) +
            |unstableSaddleOrbit V xFlow sMinus μ τ| := by
              linarith [abs_sub (stableSaddleOrbit V xFlow sPlus μ τ) (2 * Real.pi * N)]
        _ ≤ BP + 2 * Real.pi * |(N : ℝ)| + BM := by
            rw [abs_mul, abs_of_pos Real.two_pi_pos]
            linarith [hBP τ, hBM τ]
    exact mul_le_mul_of_nonneg_right hbd (hflow.f_pos (xFlow τ) (hxFlow.mem_Ioo τ)).le
  have ha_neg : signedArea V xFlow sMinus sPlus N μ' < 0 := by
    obtain ⟨hlim_top, hcases⟩ := unstableSaddleOrbit_tendsto_top hreg hxFlow heq hhet hμ'
    have hL_gt : sPlus μ' - 2 * Real.pi * N <
        Filter.limUnder atTop (unstableSaddleOrbit V xFlow sMinus μ') := by
      rcases hcases with hN | hS
      · rw [hN]
        have hlt_sn := (heq.fund_right μ' hμ').2.1
        have hwR : (kPlus V xFlow sMinus y₀ μ' : ℝ) ≤ N := by
          exact_mod_cast (show kPlus V xFlow sMinus y₀ μ' ≤ N from hw')
        nlinarith [Real.two_pi_pos]
      · have hne_w : windingNumber V xFlow sMinus y₀ μ' ≠ N := by
          intro heq_w
          apply hconn'
          refine (isSaddlesConnector_iff_tendsto_top hreg hxFlow heq hμ' N).mpr ?_
          have hS' : Filter.limUnder atTop (unstableSaddleOrbit V xFlow sMinus μ') =
              sPlus μ' - 2 * Real.pi * N := by
            rw [hS, ← heq_w]; rfl
          rwa [← hS']
        have hlt_w : windingNumber V xFlow sMinus y₀ μ' < N := lt_of_le_of_ne hw' hne_w
        have hltR : (kPlus V xFlow sMinus y₀ μ' : ℝ) < N := by
          exact_mod_cast (show kPlus V xFlow sMinus y₀ μ' < N from hlt_w)
        rw [hS]
        nlinarith [Real.two_pi_pos]
    have hyP_top : Tendsto (fun τ ↦ stableSaddleOrbit V xFlow sPlus μ' τ - 2 * Real.pi * N)
        atTop (𝓝 (sPlus μ' - 2 * Real.pi * N)) :=
      (stableSaddleOrbit_tendsto hreg hxFlow heq hμ').sub_const (2 * Real.pi * N)
    obtain ⟨τ₀, hτ₀⟩ := ((tendsto_order.1 (hlim_top.sub hyP_top)).1 0
      (sub_pos.mpr hL_gt)).exists
    have hyP_d := hasDerivAt_shift_two_pi hreg hμ' (-N)
      (stableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ')
    have hyP_d' : ∀ τ : ℝ, HasDerivAt
        (fun t ↦ stableSaddleOrbit V xFlow sPlus μ' t - 2 * Real.pi * N)
        (V.g μ' (xFlow τ) (stableSaddleOrbit V xFlow sPlus μ' τ - 2 * Real.pi * N)) τ := by
      intro τ
      simpa [sub_eq_add_neg, mul_neg] using hyP_d τ
    have hlt_all : ∀ τ : ℝ, stableSaddleOrbit V xFlow sPlus μ' τ - 2 * Real.pi * N <
        unstableSaddleOrbit V xFlow sMinus μ' τ :=
      lt_of_lt_at hreg hxFlow hμ' hyP_d' (unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ')
        (by linarith)
    have hcont_φ : Continuous (fun τ : ℝ ↦
        ((stableSaddleOrbit V xFlow sPlus μ' τ - 2 * Real.pi * N) -
          unstableSaddleOrbit V xFlow sMinus μ' τ) * V.f (xFlow τ)) := by
      have hyM_c : Continuous (unstableSaddleOrbit V xFlow sMinus μ') :=
        continuous_iff_continuousAt.mpr fun t ↦
          (unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ' t).continuousAt
      have hyP_c : Continuous (stableSaddleOrbit V xFlow sPlus μ') :=
        continuous_iff_continuousAt.mpr fun t ↦
          (stableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ' t).continuousAt
      exact ((hyP_c.sub continuous_const).sub hyM_c).mul hf_cont
    exact integral_neg_of_neg hcont_φ (horbit_int μ' hμ') fun τ ↦
      mul_neg_of_neg_of_pos (sub_neg.mpr (hlt_all τ)) (hflow.f_pos (xFlow τ) (hxFlow.mem_Ioo τ))
  have ha_pos : 0 < signedArea V xFlow sMinus sPlus N μ'' := by
    have hlim_lt := (lt_windingNumber_iff hreg hxFlow heq hhet hμ'' N).mp hw''
    obtain ⟨hlim_top, _⟩ := unstableSaddleOrbit_tendsto_top hreg hxFlow heq hhet hμ''
    have hyP_top : Tendsto (fun τ ↦ stableSaddleOrbit V xFlow sPlus μ'' τ - 2 * Real.pi * N)
        atTop (𝓝 (sPlus μ'' - 2 * Real.pi * N)) :=
      (stableSaddleOrbit_tendsto hreg hxFlow heq hμ'').sub_const (2 * Real.pi * N)
    obtain ⟨τ₀, hτ₀⟩ := ((tendsto_order.1 (hyP_top.sub hlim_top)).1 0
      (sub_pos.mpr hlim_lt)).exists
    have hyP_d := hasDerivAt_shift_two_pi hreg hμ'' (-N)
      (stableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ'')
    have hyP_d' : ∀ τ : ℝ, HasDerivAt
        (fun t ↦ stableSaddleOrbit V xFlow sPlus μ'' t - 2 * Real.pi * N)
        (V.g μ'' (xFlow τ) (stableSaddleOrbit V xFlow sPlus μ'' τ - 2 * Real.pi * N)) τ := by
      intro τ
      simpa [sub_eq_add_neg, mul_neg] using hyP_d τ
    have hlt_all : ∀ τ : ℝ, unstableSaddleOrbit V xFlow sMinus μ'' τ <
        stableSaddleOrbit V xFlow sPlus μ'' τ - 2 * Real.pi * N :=
      lt_of_lt_at hreg hxFlow hμ'' (unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ'') hyP_d'
        (by linarith)
    have hcont_φ : Continuous (fun τ : ℝ ↦
        ((stableSaddleOrbit V xFlow sPlus μ'' τ - 2 * Real.pi * N) -
          unstableSaddleOrbit V xFlow sMinus μ'' τ) * V.f (xFlow τ)) := by
      have hyM_c : Continuous (unstableSaddleOrbit V xFlow sMinus μ'') :=
        continuous_iff_continuousAt.mpr fun t ↦
          (unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ'' t).continuousAt
      have hyP_c : Continuous (stableSaddleOrbit V xFlow sPlus μ'') :=
        continuous_iff_continuousAt.mpr fun t ↦
          (stableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ'' t).continuousAt
      exact ((hyP_c.sub continuous_const).sub hyM_c).mul hf_cont
    exact integral_pos_of_pos hcont_φ (horbit_int μ'' hμ'') fun τ ↦
      mul_pos (sub_pos.mpr (hlt_all τ)) (hflow.f_pos (xFlow τ) (hxFlow.mem_Ioo τ))
  have hIcc_sub : Set.Icc μ' μ'' ⊆ V.I := hreg.I_convex.ordConnected.out hμ' hμ''
  have ha_cont := (continuousOn_signedArea hreg hflow hxFlow heq hmono hhet N).mono hIcc_sub
  obtain ⟨μ, hμ_mem, hμ_zero⟩ := intermediate_value_Icc hlt.le ha_cont ⟨ha_neg.le, ha_pos.le⟩
  have hμ_in : μ ∈ V.I := hIcc_sub hμ_mem
  have hμ_lt : μ < μ'' := lt_of_le_of_ne hμ_mem.2 fun heq_m ↦ by
    rw [heq_m] at hμ_zero; linarith
  have hconn_μ : IsSaddlesConnector V xFlow sMinus sPlus μ N := by
    have hyP_d := hasDerivAt_shift_two_pi hreg hμ_in (-N)
      (stableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ_in)
    have hyP_d' : ∀ τ : ℝ, HasDerivAt
        (fun t ↦ stableSaddleOrbit V xFlow sPlus μ t - 2 * Real.pi * N)
        (V.g μ (xFlow τ) (stableSaddleOrbit V xFlow sPlus μ τ - 2 * Real.pi * N)) τ := by
      intro τ
      simpa [sub_eq_add_neg, mul_neg] using hyP_d τ
    have hyM_d := unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ_in
    have hcont_φ : Continuous (fun τ : ℝ ↦
        ((stableSaddleOrbit V xFlow sPlus μ τ - 2 * Real.pi * N) -
          unstableSaddleOrbit V xFlow sMinus μ τ) * V.f (xFlow τ)) := by
      have hyM_c : Continuous (unstableSaddleOrbit V xFlow sMinus μ) :=
        continuous_iff_continuousAt.mpr fun t ↦ (hyM_d t).continuousAt
      have hyP_c : Continuous (stableSaddleOrbit V xFlow sPlus μ) :=
        continuous_iff_continuousAt.mpr fun t ↦
          (stableSaddleOrbit_hasDerivAt hreg hxFlow heq hμ_in t).continuousAt
      exact ((hyP_c.sub continuous_const).sub hyM_c).mul hf_cont
    rcases lt_trichotomy (stableSaddleOrbit V xFlow sPlus μ 0 - 2 * Real.pi * N)
        (unstableSaddleOrbit V xFlow sMinus μ 0) with hlt0 | heq0 | hgt0
    · exfalso
      have hlt_all := lt_of_lt_at hreg hxFlow hμ_in hyP_d' hyM_d hlt0
      have hneg_a := integral_neg_of_neg hcont_φ (horbit_int μ hμ_in) fun τ ↦
        mul_neg_of_neg_of_pos (sub_neg.mpr (hlt_all τ)) (hflow.f_pos (xFlow τ) (hxFlow.mem_Ioo τ))
      rw [signedArea_def] at hμ_zero
      linarith
    · intro τ
      have heq_τ := eqOn_of_eq_at hreg hxFlow hμ_in hyP_d' hyM_d heq0 τ
      linarith
    · exfalso
      have hlt_all := lt_of_lt_at hreg hxFlow hμ_in hyM_d hyP_d' hgt0
      have hpos_a := integral_pos_of_pos hcont_φ (horbit_int μ hμ_in) fun τ ↦
        mul_pos (sub_pos.mpr (hlt_all τ)) (hflow.f_pos (xFlow τ) (hxFlow.mem_Ioo τ))
      rw [signedArea_def] at hμ_zero
      linarith
  exact ⟨μ, ⟨hμ_mem.1, hμ_lt⟩, hconn_μ,
    isSaddlesConnector_windingNumber_of_tendsto hreg hxFlow heq hμ_in hconn_μ⟩

end

end Papers.arxiv_2112_00073
