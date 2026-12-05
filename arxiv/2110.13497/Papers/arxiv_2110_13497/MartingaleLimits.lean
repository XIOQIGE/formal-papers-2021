module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Gut, Ulrich Stadtmüller, "The
   Elephant random walk with gradually increasing memory", arXiv:2110.13497v1,
   https://arxiv.org/abs/2110.13497v1. Original paper copyright (c) 2021 Allan Gut and
   Ulrich Stadtmüller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.LimitProcess
public import Papers.arxiv_2110_13497.ClassicalMoments
public import Papers.arxiv_2110_13497.Construction

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Martingale.Convergence

/-!
# `L²`-Bounded Martingale Convergence and Canonical ERW Limits

This module establishes the general `L²`-bounded martingale convergence theorem and applies it to
the classical full-memory delayed and undelayed elephant random walk (`fullMem`) from
`arXiv:2110.13497`.

Main contents:
* `martingale_tendsto_ae_and_L2_of_bdd_L2`: any `L²`-bounded martingale converges almost
  everywhere and in `L²` to its canonical `Filtration.limitProcess`, preserving first moments,
  second moments, and variances.
* `erw_supercrit_limit_variance_pos`: strict positivity of the supercritical ERW limit variance
  for `3 / 4 < p < 1`.
* `superdiffusiveLimit`: canonical limit `L = lim_{m → ∞} S_m / m ^ (p - q)` in the supercritical
  regime `3 * q < p`, with a.e. and `L²` convergence and exact first/second moments and variance.
* `nonZeroLimit`: canonical limit `Y = lim_{m → ∞} Γ(2 - r) * N_m^* / m ^ (1 - r)` for `r < 1`,
  with a.e. and `L²` convergence, a.e. nonnegativity, and exact first/second moments.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2110_13497

/-! ## Section 1: `L²`-Bounded Martingale Convergence -/

/-- Orthogonality of increments for an `L²` martingale: for `n ≤ m`,
`E[(M m - M n)^2] = E[M m ^ 2] - E[M n ^ 2]`. -/
private lemma martingale_integral_sub_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : Martingale M 𝒢 P) (hL2 : ∀ n, MemLp (M n) 2 P) {n m : ℕ} (hnm : n ≤ m) :
    ∫ ω, (M m ω - M n ω) ^ 2 ∂P = (∫ ω, M m ω ^ 2 ∂P) - ∫ ω, M n ω ^ 2 ∂P := by
  have hcross : ∫ ω, M n ω * M m ω ∂P = ∫ ω, M n ω ^ 2 ∂P := by
    have hce : P[M n * M m | 𝒢 n] =ᵐ[P] fun ω ↦ M n ω ^ 2 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (hM.stronglyMeasurable n)
        ((hL2 n).integrable_mul (hL2 m)) (hM.integrable m),
        hM.condExp_ae_eq hnm] with ω h1 h2
      simp only [Pi.mul_apply] at h1; rw [h1, h2, sq]
    change ∫ ω, (M n * M m) ω ∂P = _
    rw [← integral_condExp (𝒢.le n), integral_congr_ae hce]
  have hexp : ∀ ω, (M m ω - M n ω) ^ 2 =
      (M m ω ^ 2 - 2 * (M n ω * M m ω)) + M n ω ^ 2 := fun _ ↦ by ring
  simp_rw [hexp]
  have hint_m : Integrable (fun ω ↦ M m ω ^ 2) P := (hL2 m).integrable_sq
  have hint_c : Integrable (fun ω ↦ 2 * (M n ω * M m ω)) P :=
    ((hL2 n).integrable_mul (hL2 m)).const_mul 2
  have hint_mc : Integrable (fun ω ↦ M m ω ^ 2 - 2 * (M n ω * M m ω)) P := hint_m.sub hint_c
  rw [integral_add hint_mc (hL2 n).integrable_sq, integral_sub hint_m hint_c,
    integral_const_mul, hcross]; ring

/-- Elementary Cauchy–Schwarz inequality for `L²` real functions: `(∫ f * g)^2 ≤ (∫ f^2)(∫ g^2)`. -/
private lemma integral_mul_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ ω, f ω * g ω ∂P) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂P) * (∫ ω, g ω ^ 2 ∂P) := by
  let A : ℝ := ∫ ω, f ω ^ 2 ∂P
  let B : ℝ := ∫ ω, f ω * g ω ∂P
  let C : ℝ := ∫ ω, g ω ^ 2 ∂P
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t ↦ by
    have hnn : 0 ≤ ∫ ω, (t * f ω + g ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ ω, (t * f ω + g ω) ^ 2 =
        (t ^ 2 * f ω ^ 2 + (2 * t) * (f ω * g ω)) + g ω ^ 2 := fun _ ↦ by ring
    simp_rw [hexp] at hnn
    have h1 : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2) P := hf.integrable_sq.const_mul _
    have h2 : Integrable (fun ω ↦ (2 * t) * (f ω * g ω)) P := (hf.integrable_mul hg).const_mul _
    have h12 : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2 + (2 * t) * (f ω * g ω)) P := h1.add h2
    rw [integral_add h12 hg.integrable_sq, integral_add h1 h2,
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * B + C := fun t ↦ by
      have := hquad t; rw [← hA0, mul_zero, zero_add] at this; exact this
    have hB0 : B = 0 := by
      by_contra hne
      have := hlin (-(C + 1) / (2 * B))
      have hcalc : 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by field_simp [hne]; ring
      linarith
    change B ^ 2 ≤ A * C
    rw [hB0, zero_pow two_ne_zero, ← hA0, zero_mul]
  · have := hquad (-B / A)
    have hcalc : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hcalc, div_nonneg_iff] at this
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

/-- Any convergent real sequence is bounded above. -/
private lemma exists_forall_le_of_tendsto {u : ℕ → ℝ} {L : ℝ}
    (hu : Tendsto u atTop (𝓝 L)) : ∃ C, ∀ n, u n ≤ C := by
  obtain ⟨C, hC⟩ := hu.isBoundedUnder_le
  rw [eventually_map, eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · exact ⟨C, fun n ↦ hN n (Nat.zero_le n)⟩
  · refine ⟨max C ((Finset.range N).sup' ⟨0, Finset.mem_range.mpr hNpos⟩ u), fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · exact (hN n hn).trans (le_max_left _ _)
    · push Not at hn
      exact (Finset.le_sup' u (Finset.mem_range.mpr hn)).trans (le_max_right _ _)

/-- **`L²`-bounded martingale convergence theorem:** any `L²`-bounded martingale converges almost
everywhere and in `L²` to its canonical `Filtration.limitProcess`, preserving first moments, second
moments, and variances. -/
theorem martingale_tendsto_ae_and_L2_of_bdd_L2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hM : Martingale M 𝒢 P) (hL2 : ∀ n, MemLp (M n) 2 P)
    (hbdd : ∃ C, ∀ n, ∫ ω, M n ω ^ 2 ∂P ≤ C) :
    let M_inf := 𝒢.limitProcess M P
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ M n ω) atTop (𝓝 (M_inf ω))) ∧
    MemLp M_inf 2 P ∧
    Tendsto (fun n ↦ ∫ ω, (M n ω - M_inf ω) ^ 2 ∂P) atTop (𝓝 0) ∧
    ∫ ω, M_inf ω ∂P = ∫ ω, M 0 ω ∂P ∧
    Tendsto (fun n ↦ ∫ ω, M n ω ^ 2 ∂P) atTop (𝓝 (∫ ω, M_inf ω ^ 2 ∂P)) ∧
    Tendsto (fun n ↦ Var[M n; P]) atTop (𝓝 Var[M_inf; P]) := by
  intro M_inf
  obtain ⟨C, hC⟩ := hbdd
  let R : ℝ≥0 := ⟨Real.sqrt C, Real.sqrt_nonneg C⟩
  have heLp2 : ∀ n, eLpNorm (M n) 2 P ≤ R := fun n ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (hL2 n).aestronglyMeasurable]
    have hlint : ∫⁻ ω, ‖M n ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (∫ ω, M n ω ^ 2 ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hL2 n).integrable_sq
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
      congr 1; norm_cast; exact sq_abs (M n ω)
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, hlint,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)]
    calc ENNReal.ofReal ((∫ ω, M n ω ^ 2 ∂P) ^ (1 / 2 : ℝ))
        ≤ ENNReal.ofReal (C ^ (1 / 2 : ℝ)) :=
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _)
            (hC n) (by norm_num))
      _ = R := by rw [← Real.sqrt_eq_rpow, ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg C)]; rfl
  have heLp1 : ∀ n, eLpNorm (M n) 1 P ≤ R := fun n ↦
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (heLp2 n)
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ M n ω) atTop (𝓝 (M_inf ω)) :=
    hM.submartingale.ae_tendsto_limitProcess (lt_of_le_of_lt (iSup_le heLp1) ENNReal.coe_lt_top)
  have hMinf_L2 : MemLp M_inf 2 P :=
    hM.submartingale.memLp_limitProcess (lt_of_le_of_lt (iSup_le heLp2) ENNReal.coe_lt_top)
  have hmono : Monotone (fun n ↦ ∫ ω, M n ω ^ 2 ∂P) := fun n m hnm ↦ by
    have h0 : 0 ≤ ∫ ω, (M m ω - M n ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    rw [martingale_integral_sub_sq hM hL2 hnm] at h0; linarith
  have hbdd_above : BddAbove (Set.range fun n ↦ ∫ ω, M n ω ^ 2 ∂P) :=
    ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩
  let L2 : ℝ := ⨆ n, ∫ ω, M n ω ^ 2 ∂P
  have hL2_lim : Tendsto (fun n ↦ ∫ ω, M n ω ^ 2 ∂P) atTop (𝓝 L2) :=
    tendsto_atTop_ciSup hmono hbdd_above
  have hfatou : ∀ n, ∫ ω, (M n ω - M_inf ω) ^ 2 ∂P ≤ L2 - ∫ ω, M n ω ^ 2 ∂P := fun n ↦ by
    have hnn_lim : 0 ≤ L2 - ∫ ω, M n ω ^ 2 ∂P := sub_nonneg.mpr (le_ciSup hbdd_above n)
    have hdiff_L2 : MemLp (fun ω ↦ M n ω - M_inf ω) 2 P := (hL2 n).sub hMinf_L2
    have hlint_le : ∫⁻ ω, ENNReal.ofReal ((M n ω - M_inf ω) ^ 2) ∂P ≤
        ENNReal.ofReal (L2 - ∫ ω, M n ω ^ 2 ∂P) := by
      have hae_liminf : (fun ω ↦ ENNReal.ofReal ((M n ω - M_inf ω) ^ 2)) =ᵐ[P]
          fun ω ↦ liminf (fun m ↦ ENNReal.ofReal ((M m ω - M n ω) ^ 2)) atTop := by
        filter_upwards [hae] with ω hω
        have ht : Tendsto (fun m ↦ ENNReal.ofReal ((M m ω - M n ω) ^ 2)) atTop
            (𝓝 (ENNReal.ofReal ((M_inf ω - M n ω) ^ 2))) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            ((continuous_pow 2).continuousAt.tendsto.comp (hω.sub_const (M n ω)))
        rw [ht.liminf_eq]; congr 1; ring
      have hlim_rhs : Tendsto (fun m ↦ ∫⁻ ω, ENNReal.ofReal ((M m ω - M n ω) ^ 2) ∂P) atTop
          (𝓝 (ENNReal.ofReal (L2 - ∫ ω, M n ω ^ 2 ∂P))) := by
        have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (hL2_lim.sub_const (∫ ω, M n ω ^ 2 ∂P))
        refine ht.congr' ?_
        filter_upwards [eventually_ge_atTop n] with m hm
        dsimp only [Function.comp_apply]
        have hdiff_mn : Integrable (fun ω ↦ (M m ω - M n ω) ^ 2) P :=
          ((hL2 m).sub (hL2 n)).integrable_sq
        rw [← martingale_integral_sub_sq hM hL2 hm,
          ofReal_integral_eq_lintegral_ofReal hdiff_mn
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      calc ∫⁻ ω, ENNReal.ofReal ((M n ω - M_inf ω) ^ 2) ∂P
          = ∫⁻ ω, liminf (fun m ↦ ENNReal.ofReal ((M m ω - M n ω) ^ 2)) atTop ∂P :=
            lintegral_congr_ae hae_liminf
        _ ≤ liminf (fun m ↦ ∫⁻ ω, ENNReal.ofReal ((M m ω - M n ω) ^ 2) ∂P) atTop :=
            lintegral_liminf_le' fun m ↦ ENNReal.continuous_ofReal.measurable.comp_aemeasurable
              (((hL2 m).sub (hL2 n)).aestronglyMeasurable.aemeasurable.pow_const 2)
        _ = ENNReal.ofReal (L2 - ∫ ω, M n ω ^ 2 ∂P) := hlim_rhs.liminf_eq
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff_L2.integrable_sq
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)] at hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff hnn_lim).mp hlint_le
  have hL2_conv : Tendsto (fun n ↦ ∫ ω, (M n ω - M_inf ω) ^ 2 ∂P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hL2_lim.const_sub L2)
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hfatou
  have hint_eq : ∀ n, ∫ ω, M n ω ∂P = ∫ ω, M 0 ω ∂P := fun n ↦ by
    simpa only [setIntegral_univ] using
      (hM.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ).symm
  have hint_inf : ∫ ω, M_inf ω ∂P = ∫ ω, M 0 ω ∂P := by
    have hsq_le : ∀ n, (∫ ω, M 0 ω ∂P - ∫ ω, M_inf ω ∂P) ^ 2 ≤
        ∫ ω, (M n ω - M_inf ω) ^ 2 ∂P := fun n ↦ by
      have hv := variance_nonneg (M n - M_inf) P
      rw [variance_eq_sub ((hL2 n).sub hMinf_L2)] at hv
      have hsub : ∫ ω, (M n ω - M_inf ω) ∂P = ∫ ω, M 0 ω ∂P - ∫ ω, M_inf ω ∂P := by
        rw [integral_sub (hM.integrable n) (hMinf_L2.integrable one_le_two), hint_eq n]
      simp only [Pi.pow_apply, Pi.sub_apply] at hv
      rw [hsub] at hv; linarith
    have hsq_zero : (∫ ω, M 0 ω ∂P - ∫ ω, M_inf ω ∂P) ^ 2 ≤ 0 :=
      ge_of_tendsto hL2_conv (Filter.Eventually.of_forall hsq_le)
    have h0 : ∫ ω, M 0 ω ∂P - ∫ ω, M_inf ω ∂P = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq_zero (sq_nonneg _))
    linarith
  have hsq_conv : Tendsto (fun n ↦ ∫ ω, M n ω ^ 2 ∂P) atTop (𝓝 (∫ ω, M_inf ω ^ 2 ∂P)) := by
    have hbound : ∀ n, |(∫ ω, M n ω ^ 2 ∂P) - ∫ ω, M_inf ω ^ 2 ∂P| ≤
        (∫ ω, (M n ω - M_inf ω) ^ 2 ∂P) +
          2 * Real.sqrt (∫ ω, (M n ω - M_inf ω) ^ 2 ∂P) *
            Real.sqrt (∫ ω, M_inf ω ^ 2 ∂P) := fun n ↦ by
      have hexp : ∀ ω, M n ω ^ 2 - M_inf ω ^ 2 =
          (M n ω - M_inf ω) ^ 2 + 2 * ((M n ω - M_inf ω) * M_inf ω) := fun _ ↦ by ring
      have hsub_int : (∫ ω, M n ω ^ 2 ∂P) - ∫ ω, M_inf ω ^ 2 ∂P =
          (∫ ω, (M n ω - M_inf ω) ^ 2 ∂P) + 2 * ∫ ω, (M n ω - M_inf ω) * M_inf ω ∂P := by
        rw [← integral_sub (hL2 n).integrable_sq hMinf_L2.integrable_sq]
        simp_rw [hexp]
        have hi1 : Integrable (fun ω ↦ (M n ω - M_inf ω) ^ 2) P :=
          ((hL2 n).sub hMinf_L2).integrable_sq
        have hi2 : Integrable (fun ω ↦ 2 * ((M n ω - M_inf ω) * M_inf ω)) P :=
          (((hL2 n).sub hMinf_L2).integrable_mul hMinf_L2).const_mul 2
        rw [integral_add hi1 hi2, integral_const_mul]
      have hcs : |∫ ω, (M n ω - M_inf ω) * M_inf ω ∂P| ≤
          Real.sqrt (∫ ω, (M n ω - M_inf ω) ^ 2 ∂P) * Real.sqrt (∫ ω, M_inf ω ^ 2 ∂P) := by
        rw [← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _), ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (integral_mul_sq_le ((hL2 n).sub hMinf_L2) hMinf_L2)
      rw [hsub_int]
      calc |(∫ ω, (M n ω - M_inf ω) ^ 2 ∂P) + 2 * ∫ ω, (M n ω - M_inf ω) * M_inf ω ∂P|
          ≤ |∫ ω, (M n ω - M_inf ω) ^ 2 ∂P| + |2 * ∫ ω, (M n ω - M_inf ω) * M_inf ω ∂P| :=
            abs_add_le _ _
        _ = (∫ ω, (M n ω - M_inf ω) ^ 2 ∂P) + 2 * |∫ ω, (M n ω - M_inf ω) * M_inf ω ∂P| := by
            rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ _ := by linarith
    have hupper : Tendsto (fun n ↦ (∫ ω, (M n ω - M_inf ω) ^ 2 ∂P) +
        2 * Real.sqrt (∫ ω, (M n ω - M_inf ω) ^ 2 ∂P) *
          Real.sqrt (∫ ω, M_inf ω ^ 2 ∂P)) atTop (𝓝 0) := by
      have hsqrt : Tendsto (fun n ↦ Real.sqrt (∫ ω, (M n ω - M_inf ω) ^ 2 ∂P)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          Real.continuous_sqrt.continuousAt.tendsto.comp hL2_conv
      simpa using hL2_conv.add ((hsqrt.const_mul 2).mul_const _)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa [Real.norm_eq_abs] using hbound n)
  have hvar_conv : Tendsto (fun n ↦ Var[M n; P]) atTop (𝓝 Var[M_inf; P]) := by
    have h1 := hsq_conv.sub_const ((∫ ω, M 0 ω ∂P) ^ 2)
    rw [← hint_inf] at h1
    rw [variance_eq_sub hMinf_L2]
    refine h1.congr fun n ↦ ?_
    rw [variance_eq_sub (hL2 n)]
    simp only [Pi.pow_apply, hint_eq n, hint_inf]
  exact ⟨hae, hMinf_L2, hL2_conv, hint_inf, hsq_conv, hvar_conv⟩

/-- Strict positivity of the supercritical ERW limit variance for `3 / 4 < p < 1`. -/
theorem erw_supercrit_limit_variance_pos {p : ℝ} (hp34 : 3 / 4 < p) (hp1 : p < 1) :
    0 < 1 / ((4 * p - 3) * Real.Gamma (2 * (2 * p - 1))) -
      (2 * p - 1) ^ 2 / Real.Gamma (2 * p) ^ 2 := by
  obtain ⟨Ω, mΩ, P, _, ℱ, X, h⟩ := exists_isERWWithMemory p (by linarith) hp1.le
    fullMem (fun _ _ ↦ fullMem_subset_range _) (fun _ hk ↦ fullMem_nonempty hk)
  let a : ℝ := 2 * p - 1
  let M : ℕ → Ω → ℝ := fun n ω ↦ gammaWeight a (n + 1) * partialSum X (n + 1) ω
  have hM : Martingale M (shiftFiltration ℱ) P := by
    have h1 := martingale_weighted_partialSum h (by linarith)
    have heq : (fun n ω ↦ gammaWeight (p - (1 - p)) (n + 1) * partialSum X (n + 1) ω) = M := by
      funext n ω; dsimp only [M, a]; congr 2; ring
    rwa [heq] at h1
  have hL2 : ∀ n, MemLp (M n) 2 P := fun n ↦ (h.memLp_partialSum (n + 1) 2).const_mul _
  have hvar_mono : ∀ n, Var[M 0; P] ≤ Var[M n; P] := fun n ↦ by
    have h0 : 0 ≤ ∫ ω, (M n ω - M 0 ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    rw [martingale_integral_sub_sq hM hL2 (Nat.zero_le n)] at h0
    have hint : ∫ ω, M n ω ∂P = ∫ ω, M 0 ω ∂P := by
      simpa only [setIntegral_univ] using
        (hM.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ).symm
    rw [variance_eq_sub (hL2 0), variance_eq_sub (hL2 n)]
    simp only [Pi.pow_apply, hint]; linarith
  have hvar0 : Var[M 0; P] = 4 * p * (1 - p) := by
    have hM0 : M 0 = X 0 := by
      ext ω
      simp only [M, Nat.reduceAdd, partialSum_one,
        gammaWeight_one (by dsimp only [a]; linarith : -1 < a), one_mul]
    rw [hM0, variance_eq_sub (h.memLp_step 0 2)]
    simp only [Pi.pow_apply, h.integral_sq_zero, h.integral_zero]; ring
  have hw : Tendsto (fun n : ℕ ↦ gammaWeight a (n + 1) * ((n + 1 : ℕ) : ℝ) ^ a)
      atTop (𝓝 (Real.Gamma (2 * p))) := by
    rw [show (2 * p : ℝ) = 1 + a by dsimp only [a]; ring]
    exact (tendsto_gammaWeight_mul_rpow (a := a) (by dsimp only [a]; linarith)).comp
      (tendsto_add_atTop_nat 1)
  have hvar_lim : Tendsto (fun n : ℕ ↦ Var[M n; P]) atTop
      (𝓝 (Real.Gamma (2 * p) ^ 2 *
        (1 / ((4 * p - 3) * Real.Gamma (2 * (2 * p - 1))) -
          (2 * p - 1) ^ 2 / Real.Gamma (2 * p) ^ 2))) := by
    have hv := (tendsto_variance_partialSum_div_erw_supercrit h hp34).comp
      (tendsto_add_atTop_nat 1)
    refine ((hw.pow 2).mul hv).congr fun n ↦ ?_
    dsimp only [M, Function.comp_apply, a]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hne : ((n + 1 : ℕ) : ℝ) ^ (2 * p - 1) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
    have hdiv : Var[fun ω ↦ partialSum X (n + 1) ω / ((n + 1 : ℕ) : ℝ) ^ (2 * p - 1); P] =
        Var[partialSum X (n + 1); P] * ((((n + 1 : ℕ) : ℝ) ^ (2 * p - 1))⁻¹) ^ 2 := by
      simpa only [div_eq_mul_inv] using
        variance_mul_const ((((n + 1 : ℕ) : ℝ) ^ (2 * p - 1))⁻¹) (partialSum X (n + 1)) P
    rw [variance_const_mul, hdiv]
    field_simp [hne]
  have hle : 4 * p * (1 - p) ≤ Real.Gamma (2 * p) ^ 2 *
      (1 / ((4 * p - 3) * Real.Gamma (2 * (2 * p - 1))) -
        (2 * p - 1) ^ 2 / Real.Gamma (2 * p) ^ 2) :=
    ge_of_tendsto hvar_lim (Filter.Eventually.of_forall fun n ↦ hvar0 ▸ hvar_mono n)
  have hpos_v0 : 0 < 4 * p * (1 - p) := by nlinarith
  have hG2p : 0 < Real.Gamma (2 * p) ^ 2 := sq_pos_of_pos (Real.Gamma_pos_of_pos (by linarith))
  nlinarith

/-! ## Section 2: Canonical Limits `superdiffusiveLimit` and `nonZeroLimit` -/

/-- Helper transferring `L²` convergence from `c n * Y n → Z` to `Y n → Z / L`. -/
private lemma tendsto_L2_div_of_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} {c : ℕ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hc : Tendsto c atTop (𝓝 L))
    (hY : ∀ n, MemLp (Y n) 2 P) (hZ : MemLp Z 2 P)
    (hL2 : Tendsto (fun n ↦ ∫ ω, (c n * Y n ω - Z ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, (Y n ω - Z ω / L) ^ 2 ∂P) atTop (𝓝 0) := by
  have hZdiv : MemLp (fun ω ↦ Z ω / L) 2 P := by
    simpa only [div_eq_mul_inv] using hZ.mul_const L⁻¹
  have hbound : ∀ᶠ n in atTop, ∫ ω, (Y n ω - Z ω / L) ^ 2 ∂P ≤
      (2 / c n ^ 2) * (∫ ω, (c n * Y n ω - Z ω) ^ 2 ∂P) +
        (2 * (1 / c n - 1 / L) ^ 2) * (∫ ω, Z ω ^ 2 ∂P) := by
    filter_upwards [hc.eventually_ne hL] with n hcn
    have hpt : ∀ ω, (Y n ω - Z ω / L) ^ 2 ≤
        (2 / c n ^ 2) * (c n * Y n ω - Z ω) ^ 2 +
          (2 * (1 / c n - 1 / L) ^ 2) * Z ω ^ 2 := fun ω ↦ by
      have hid : Y n ω - Z ω / L = (c n * Y n ω - Z ω) / c n + (1 / c n - 1 / L) * Z ω := by
        field_simp [hcn, hL]; ring
      rw [hid]
      have hsq : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y ↦ by
        nlinarith [sq_nonneg (x - y)]
      calc ((c n * Y n ω - Z ω) / c n + (1 / c n - 1 / L) * Z ω) ^ 2
          ≤ 2 * ((c n * Y n ω - Z ω) / c n) ^ 2 + 2 * ((1 / c n - 1 / L) * Z ω) ^ 2 := hsq _ _
        _ = (2 / c n ^ 2) * (c n * Y n ω - Z ω) ^ 2 +
            (2 * (1 / c n - 1 / L) ^ 2) * Z ω ^ 2 := by ring
    have hi1 : Integrable (fun ω ↦ (Y n ω - Z ω / L) ^ 2) P := ((hY n).sub hZdiv).integrable_sq
    have hi2 : Integrable (fun ω ↦ (2 / c n ^ 2) * (c n * Y n ω - Z ω) ^ 2) P :=
      (((hY n).const_mul (c n)).sub hZ).integrable_sq.const_mul _
    have hi3 : Integrable (fun ω ↦ (2 * (1 / c n - 1 / L) ^ 2) * Z ω ^ 2) P :=
      hZ.integrable_sq.const_mul _
    calc ∫ ω, (Y n ω - Z ω / L) ^ 2 ∂P
        ≤ ∫ ω, ((2 / c n ^ 2) * (c n * Y n ω - Z ω) ^ 2 +
            (2 * (1 / c n - 1 / L) ^ 2) * Z ω ^ 2) ∂P :=
          integral_mono hi1 (hi2.add hi3) hpt
      _ = _ := by rw [integral_add hi2 hi3, integral_const_mul, integral_const_mul]
  have hupper : Tendsto (fun n ↦ (2 / c n ^ 2) * (∫ ω, (c n * Y n ω - Z ω) ^ 2 ∂P) +
      (2 * (1 / c n - 1 / L) ^ 2) * (∫ ω, Z ω ^ 2 ∂P)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ 2 / c n ^ 2) atTop (𝓝 (2 / L ^ 2)) :=
      tendsto_const_nhds.div (hc.pow 2) (pow_ne_zero 2 hL)
    have h2 : Tendsto (fun n ↦ 2 * (1 / c n - 1 / L) ^ 2) atTop (𝓝 0) := by
      have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div hc hL
      simpa using ((hinv.sub_const (1 / L)).pow 2).const_mul 2
    simpa using (h1.mul hL2).add (h2.mul_const _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbound

/-- Canonical superdiffusive limit `L = lim_{m → ∞} S_m / m ^ (p - q)` for the full-memory
delayed ERW in the supercritical regime `3 * q < p`. -/
noncomputable def superdiffusiveLimit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (p q _r : ℝ) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (P : Measure Ω) (ω : Ω) : ℝ :=
  (shiftFiltration ℱ).limitProcess
    (fun n ω' ↦ gammaWeight (p - q) (n + 1) * partialSum X (n + 1) ω') P ω /
    Real.Gamma (1 + (p - q))

/-- Bundle of martingale convergence properties for `superdiffusiveLimit`. -/
private lemma superdiffusiveLimit_aux {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {p q r : ℝ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hsup : 3 * q < p) (hr1 : r < 1) :
    let M : ℕ → Ω → ℝ := fun n ω ↦ gammaWeight (p - q) (n + 1) * partialSum X (n + 1) ω
    let M_inf := (shiftFiltration ℱ).limitProcess M P
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ M n ω) atTop (𝓝 (M_inf ω))) ∧
    MemLp M_inf 2 P ∧
    Tendsto (fun n ↦ ∫ ω, (M n ω - M_inf ω) ^ 2 ∂P) atTop (𝓝 0) ∧
    ∫ ω, M_inf ω ∂P = p - q ∧
    ∫ ω, M_inf ω ^ 2 ∂P = Real.Gamma (1 + (p - q)) ^ 2 *
      ((p + q) / ((p - 3 * q) * Real.Gamma (2 * (p - q)))) := by
  intro M M_inf
  have hq1 : q < 1 := by linarith [h.hpqr, h.hr]
  have ha : -1 < p - q := by linarith [h.hp]
  have hM := martingale_weighted_partialSum h hq1
  have hL2 : ∀ n, MemLp (M n) 2 P := fun n ↦ (h.memLp_partialSum (n + 1) 2).const_mul _
  have hw : Tendsto (fun n : ℕ ↦ gammaWeight (p - q) (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (p - q))
      atTop (𝓝 (Real.Gamma (1 + (p - q)))) :=
    (tendsto_gammaWeight_mul_rpow ha).comp (tendsto_add_atTop_nat 1)
  have hMsq_lim : Tendsto (fun n ↦ ∫ ω, M n ω ^ 2 ∂P) atTop
      (𝓝 (Real.Gamma (1 + (p - q)) ^ 2 *
        ((p + q) / ((p - 3 * q) * Real.Gamma (2 * (p - q)))))) := by
    have h2 := (tendsto_integral_partialSum_sq_div_supercrit h hsup hr1).comp
      (tendsto_add_atTop_nat 1)
    refine ((hw.pow 2).mul h2).congr fun n ↦ ?_
    dsimp only [M, Function.comp_apply]
    have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hpow : ((n + 1 : ℕ) : ℝ) ^ (2 * (p - q)) = (((n + 1 : ℕ) : ℝ) ^ (p - q)) ^ 2 := by
      rw [← Real.rpow_mul_natCast hm_pos.le]; congr 1; push_cast; ring
    have hne : ((n + 1 : ℕ) : ℝ) ^ (p - q) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
    rw [hpow, show (fun ω ↦ (gammaWeight (p - q) (n + 1) * partialSum X (n + 1) ω) ^ 2) =
      fun ω ↦ gammaWeight (p - q) (n + 1) ^ 2 * partialSum X (n + 1) ω ^ 2 by ext ω; ring,
      integral_const_mul]
    field_simp [hne]
  obtain ⟨hae, hMinf_L2, hL2_conv, hint, hsq_conv, _⟩ :=
    martingale_tendsto_ae_and_L2_of_bdd_L2 hM hL2 (exists_forall_le_of_tendsto hMsq_lim)
  have hint0 : ∫ ω, M 0 ω ∂P = p - q := by
    simp [M, gammaWeight_one ha, h.integral_zero]
  exact ⟨hae, hMinf_L2, hL2_conv, hint.trans hint0, tendsto_nhds_unique hsq_conv hMsq_lim⟩

/-- Almost-sure convergence of `S_m / m ^ (p - q)` to `superdiffusiveLimit`. -/
theorem ae_tendsto_superdiffusiveLimit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {p q r : ℝ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hsup : 3 * q < p) (hr1 : r < 1) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ partialSum X m ω / (m : ℝ) ^ (p - q))
      atTop (𝓝 (superdiffusiveLimit p q r ℱ X P ω)) := by
  have ha : -1 < p - q := by linarith [h.hp]
  have hGne : Real.Gamma (1 + (p - q)) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hw := (tendsto_gammaWeight_mul_rpow ha).comp (tendsto_add_atTop_nat 1)
  filter_upwards [(superdiffusiveLimit_aux h hsup hr1).1] with ω hω
  rw [← tendsto_add_atTop_iff_nat 1]
  refine (hω.div hw hGne).congr fun n ↦ ?_
  dsimp only [Pi.div_apply, Function.comp_apply]
  have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  field_simp [(gammaWeight_pos ha (Nat.succ_pos n)).ne', (Real.rpow_pos_of_pos hm_pos _).ne']

/-- Square-integrability of `superdiffusiveLimit`. -/
theorem memLp_superdiffusiveLimit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {p q r : ℝ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hsup : 3 * q < p) (hr1 : r < 1) :
    MemLp (superdiffusiveLimit p q r ℱ X P) 2 P := by
  have heq : superdiffusiveLimit p q r ℱ X P =
      fun ω ↦ (shiftFiltration ℱ).limitProcess
        (fun n ω' ↦ gammaWeight (p - q) (n + 1) * partialSum X (n + 1) ω') P ω *
        (Real.Gamma (1 + (p - q)))⁻¹ := by
    ext ω; simp only [superdiffusiveLimit, div_eq_mul_inv]
  rw [heq]
  exact (superdiffusiveLimit_aux h hsup hr1).2.1.mul_const _

/-- `L²` convergence of `S_m / m ^ (p - q)` to `superdiffusiveLimit`. -/
theorem tendsto_L2_superdiffusiveLimit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {p q r : ℝ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hsup : 3 * q < p) (hr1 : r < 1) :
    Tendsto (fun m : ℕ ↦ ∫ ω,
        (partialSum X m ω / (m : ℝ) ^ (p - q) - superdiffusiveLimit p q r ℱ X P ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have ha : -1 < p - q := by linarith [h.hp]
  have hGne : Real.Gamma (1 + (p - q)) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have haux := superdiffusiveLimit_aux h hsup hr1
  rw [← tendsto_add_atTop_iff_nat 1]
  have hL2' : Tendsto (fun n : ℕ ↦ ∫ ω,
      ((gammaWeight (p - q) (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (p - q)) *
        (partialSum X (n + 1) ω / ((n + 1 : ℕ) : ℝ) ^ (p - q)) -
        (shiftFiltration ℱ).limitProcess
          (fun k ω' ↦ gammaWeight (p - q) (k + 1) * partialSum X (k + 1) ω') P ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
    refine haux.2.2.1.congr fun n ↦ integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    congr 2; field_simp [(Real.rpow_pos_of_pos hm_pos _).ne']
  exact tendsto_L2_div_of_mul hGne
    ((tendsto_gammaWeight_mul_rpow ha).comp (tendsto_add_atTop_nat 1))
    (fun n ↦ by simpa only [div_eq_mul_inv] using (h.memLp_partialSum (n + 1) 2).mul_const _)
    haux.2.1 hL2'

/-- Exact first moment of `superdiffusiveLimit`. -/
theorem integral_superdiffusiveLimit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {p q r : ℝ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hsup : 3 * q < p) (hr1 : r < 1) :
    ∫ ω, superdiffusiveLimit p q r ℱ X P ω ∂P = (p - q) / Real.Gamma (1 + (p - q)) := by
  dsimp only [superdiffusiveLimit]
  rw [integral_div, (superdiffusiveLimit_aux h hsup hr1).2.2.2.1]

/-- Exact second moment of `superdiffusiveLimit`. -/
theorem integral_sq_superdiffusiveLimit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {p q r : ℝ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hsup : 3 * q < p) (hr1 : r < 1) :
    ∫ ω, superdiffusiveLimit p q r ℱ X P ω ^ 2 ∂P =
      (p + q) / ((p - 3 * q) * Real.Gamma (2 * (p - q))) := by
  have hGne : Real.Gamma (1 + (p - q)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [h.hp, h.hq, h.hpqr])).ne'
  dsimp only [superdiffusiveLimit]
  simp_rw [div_pow]
  rw [integral_div, (superdiffusiveLimit_aux h hsup hr1).2.2.2.2]
  field_simp [hGne]

/-- Exact variance of `superdiffusiveLimit`. -/
theorem variance_superdiffusiveLimit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {p q r : ℝ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hsup : 3 * q < p) (hr1 : r < 1) :
    Var[superdiffusiveLimit p q r ℱ X P; P] =
      (p + q) / ((p - 3 * q) * Real.Gamma (2 * (p - q))) -
        (p - q) ^ 2 / Real.Gamma (1 + (p - q)) ^ 2 := by
  rw [variance_eq_sub (memLp_superdiffusiveLimit h hsup hr1)]
  simp only [Pi.pow_apply, integral_sq_superdiffusiveLimit h hsup hr1,
    integral_superdiffusiveLimit h hsup hr1, div_pow]

/-- Canonical nonzero-step limit `Y = lim_{m → ∞} Γ(2 - r) * N_m^* / m ^ (1 - r)` for the
full-memory delayed ERW with `r < 1`. -/
noncomputable def nonZeroLimit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (r : ℝ) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (P : Measure Ω) : Ω → ℝ :=
  (shiftFiltration ℱ).limitProcess
    (fun n ω ↦ gammaWeight (1 - r) (n + 1) * nonZeroCount X (n + 1) ω) P

/-- Bundle of martingale convergence properties for `nonZeroLimit`. -/
private lemma nonZeroLimit_aux {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {p q r : ℝ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hr1 : r < 1) :
    let M : ℕ → Ω → ℝ := fun n ω ↦ gammaWeight (1 - r) (n + 1) * nonZeroCount X (n + 1) ω
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ M n ω) atTop (𝓝 (nonZeroLimit r ℱ X P ω))) ∧
    MemLp (nonZeroLimit r ℱ X P) 2 P ∧
    Tendsto (fun n ↦ ∫ ω, (M n ω - nonZeroLimit r ℱ X P ω) ^ 2 ∂P) atTop (𝓝 0) ∧
    ∫ ω, nonZeroLimit r ℱ X P ω ∂P = 1 - r ∧
    ∫ ω, nonZeroLimit r ℱ X P ω ^ 2 ∂P = Real.Gamma (2 - r) ^ 2 / Real.Gamma (2 * (1 - r)) := by
  intro M
  have ha : -1 < 1 - r := by linarith
  have hM := martingale_weighted_nonZeroCount h hr1
  have hL2 : ∀ n, MemLp (M n) 2 P := fun n ↦ (h.memLp_nonZeroCount (n + 1) 2).const_mul _
  have hw : Tendsto (fun n : ℕ ↦ gammaWeight (1 - r) (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (1 - r))
      atTop (𝓝 (Real.Gamma (2 - r))) := by
    rw [show (2 - r : ℝ) = 1 + (1 - r) by ring]
    exact (tendsto_gammaWeight_mul_rpow ha).comp (tendsto_add_atTop_nat 1)
  have hMsq_lim : Tendsto (fun n ↦ ∫ ω, M n ω ^ 2 ∂P) atTop
      (𝓝 (Real.Gamma (2 - r) ^ 2 / Real.Gamma (2 * (1 - r)))) := by
    have h2 := (tendsto_integral_nonZeroCount_sq_div_rpow h hr1).comp (tendsto_add_atTop_nat 1)
    have hprod := (hw.pow 2).mul h2
    rw [mul_one_div] at hprod
    refine hprod.congr fun n ↦ ?_
    dsimp only [M, Function.comp_apply]
    have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hpow : ((n + 1 : ℕ) : ℝ) ^ (2 * (1 - r)) = (((n + 1 : ℕ) : ℝ) ^ (1 - r)) ^ 2 := by
      rw [← Real.rpow_mul_natCast hm_pos.le]; congr 1; push_cast; ring
    have hne : ((n + 1 : ℕ) : ℝ) ^ (1 - r) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
    rw [hpow, show (fun ω ↦ (gammaWeight (1 - r) (n + 1) * nonZeroCount X (n + 1) ω) ^ 2) =
      fun ω ↦ gammaWeight (1 - r) (n + 1) ^ 2 * nonZeroCount X (n + 1) ω ^ 2 by ext ω; ring,
      integral_const_mul]
    field_simp [hne]
  obtain ⟨hae, hMinf_L2, hL2_conv, hint, hsq_conv, _⟩ :=
    martingale_tendsto_ae_and_L2_of_bdd_L2 hM hL2 (exists_forall_le_of_tendsto hMsq_lim)
  have hpq : p + q = 1 - r := by linarith [h.hpqr]
  have hint0 : ∫ ω, M 0 ω ∂P = 1 - r := by
    simp [M, gammaWeight_one ha, h.integral_sq_zero, hpq]
  exact ⟨hae, hMinf_L2, hL2_conv, hint.trans hint0, tendsto_nhds_unique hsq_conv hMsq_lim⟩

/-- Almost-sure convergence of `N_m^* / m ^ (1 - r)` to `nonZeroLimit / Γ(2 - r)`. -/
theorem ae_tendsto_nonZeroLimit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {p q r : ℝ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hr1 : r < 1) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ nonZeroCount X m ω / (m : ℝ) ^ (1 - r))
      atTop (𝓝 (nonZeroLimit r ℱ X P ω / Real.Gamma (2 - r))) := by
  have ha : -1 < 1 - r := by linarith
  have hGne : Real.Gamma (2 - r) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hw : Tendsto (fun n : ℕ ↦ gammaWeight (1 - r) (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (1 - r))
      atTop (𝓝 (Real.Gamma (2 - r))) := by
    rw [show (2 - r : ℝ) = 1 + (1 - r) by ring]
    exact (tendsto_gammaWeight_mul_rpow ha).comp (tendsto_add_atTop_nat 1)
  filter_upwards [(nonZeroLimit_aux h hr1).1] with ω hω
  rw [← tendsto_add_atTop_iff_nat 1]
  refine (hω.div hw hGne).congr fun n ↦ ?_
  dsimp only [Pi.div_apply]
  have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  field_simp [(gammaWeight_pos ha (Nat.succ_pos n)).ne', (Real.rpow_pos_of_pos hm_pos _).ne']

/-- Square-integrability of `nonZeroLimit`. -/
theorem memLp_nonZeroLimit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {p q r : ℝ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hr1 : r < 1) :
    MemLp (nonZeroLimit r ℱ X P) 2 P :=
  (nonZeroLimit_aux h hr1).2.1

/-- `L²` convergence of `N_m^* / m ^ (1 - r)` to `nonZeroLimit / Γ(2 - r)`. -/
theorem tendsto_L2_nonZeroLimit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {p q r : ℝ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hr1 : r < 1) :
    Tendsto (fun m : ℕ ↦ ∫ ω,
        (nonZeroCount X m ω / (m : ℝ) ^ (1 - r) -
          nonZeroLimit r ℱ X P ω / Real.Gamma (2 - r)) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have ha : -1 < 1 - r := by linarith
  have hGne : Real.Gamma (2 - r) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have haux := nonZeroLimit_aux h hr1
  have hw : Tendsto (fun n : ℕ ↦ gammaWeight (1 - r) (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (1 - r))
      atTop (𝓝 (Real.Gamma (2 - r))) := by
    rw [show (2 - r : ℝ) = 1 + (1 - r) by ring]
    exact (tendsto_gammaWeight_mul_rpow ha).comp (tendsto_add_atTop_nat 1)
  rw [← tendsto_add_atTop_iff_nat 1]
  have hL2' : Tendsto (fun n : ℕ ↦ ∫ ω,
      ((gammaWeight (1 - r) (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (1 - r)) *
        (nonZeroCount X (n + 1) ω / ((n + 1 : ℕ) : ℝ) ^ (1 - r)) -
        nonZeroLimit r ℱ X P ω) ^ 2 ∂P) atTop (𝓝 0) := by
    refine haux.2.2.1.congr fun n ↦ integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    congr 2; field_simp [(Real.rpow_pos_of_pos hm_pos _).ne']
  exact tendsto_L2_div_of_mul hGne hw
    (fun n ↦ by simpa only [div_eq_mul_inv] using (h.memLp_nonZeroCount (n + 1) 2).mul_const _)
    haux.2.1 hL2'

/-- Almost-everywhere nonnegativity of `nonZeroLimit`. -/
theorem ae_nonneg_nonZeroLimit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {p q r : ℝ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hr1 : r < 1) :
    0 ≤ᵐ[P] nonZeroLimit r ℱ X P := by
  have ha : -1 < 1 - r := by linarith
  filter_upwards [(nonZeroLimit_aux h hr1).1] with ω hω
  exact ge_of_tendsto hω (Filter.Eventually.of_forall fun n ↦
    mul_nonneg (gammaWeight_pos ha (Nat.succ_pos n)).le (nonZeroCount_nonneg X (n + 1) ω))

/-- Exact first moment of `nonZeroLimit`: `E[Y] = 1 - r`. -/
theorem integral_nonZeroLimit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {p q r : ℝ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hr1 : r < 1) :
    ∫ ω, nonZeroLimit r ℱ X P ω ∂P = 1 - r :=
  (nonZeroLimit_aux h hr1).2.2.2.1

/-- Exact second moment of `nonZeroLimit`: `E[Y^2] = Γ(2 - r)^2 / Γ(2 * (1 - r))`. -/
theorem integral_sq_nonZeroLimit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {p q r : ℝ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hr1 : r < 1) :
    ∫ ω, nonZeroLimit r ℱ X P ω ^ 2 ∂P = Real.Gamma (2 - r) ^ 2 / Real.Gamma (2 * (1 - r)) :=
  (nonZeroLimit_aux h hr1).2.2.2.2

end Papers.arxiv_2110_13497
