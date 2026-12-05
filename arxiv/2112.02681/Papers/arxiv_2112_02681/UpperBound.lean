module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Bogoya, S. M. Grudsky, S.
   Serra-Capizzano, C. Tablino-Possio, "Fine spectral estimates with applications to the
   optimally fast solution of large FDE linear systems", arXiv:2112.02681,
   https://arxiv.org/abs/2112.02681. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_02681.SimpleLoopTestVector

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Upper Bound for the Smallest Eigenvalue of `A_n` (`arXiv:2112.02681`)

This module formalizes Section 2.1 (`\subsection{Upper bound for $\lambda_1(A_n)$}`) of
M. Bogoya, S. M. Grudsky, S. Serra-Capizzano, and C. Tablino-Possio, *Fine spectral estimates with
applications to the optimally fast solution of large FDE linear systems*
(`FirstEigenvaluePP.tex`, lines 266–315):

1. **Denominator and numerator integrands (`SpectralFDE.denomIntegrand`,
   `SpectralFDE.numIntegrand`)**:
   via dominated convergence from `SpectralFDE.integral_simpleLoopKernel_eq_pi` and
   `SpectralFDE.simpleLoopKernel_le_const_div_one_add_pow_four`, establishes
   `∫ u in Ioi 0, simpleLoopLimitKernel u = π`, hence
   `∫ u in Ioi 0, denomIntegrand u = (8 * π)⁻¹` (`SpectralFDE.integral_denomIntegrand_Ioi_eq`),
   matching `(2 / π ^ 2) = (16 / π) * ∫ u in Ioi 0, denomIntegrand u` for
   `cnConst n ^ (-2)`.
2. **Upper-bound constants `SpectralFDE.k1Exact` and `SpectralFDE.k1`**:
   `k1Exact = 8 * π * ∫ u in Ioi 0, numIntegrand u` uses the full `(0, ∞)` Parseval normalization,
   while `k1 = (∫ u in Ioi 0, numIntegrand u) / ∫ u in 0..π, denomIntegrand u` reproduces the
   literal ratio displayed in `\label{th:UBound}` (line 272), with `SpectralFDE.k1Exact_lt_k1`
   showing `0 < k1Exact < k1`.
3. **Rayleigh decomposition and main upper bound**:
   splitting the Rayleigh quotient of `anMatrix n` along `simpleLoopVec n` into `rayleighI1 n` and
   `rayleighI2 n` proves `I₂(n) = O(1 / n ^ 2)` (`SpectralFDE.i2_isBigO`),
   `n * λ_min(A_n) ≤ k1Exact + O(1 / n)` (`SpectralFDE.th_ubound_exact_isBigO`), and
   `n * λ_min(A_n) ≤ k1 + O(1 / n)` (`SpectralFDE.th_ubound`, `SpectralFDE.th_ubound_isBigO`).

## Main declarations

- `SpectralFDE.denomIntegrand`, `SpectralFDE.denomIntegrand_def`,
  `SpectralFDE.denomIntegrand_apply`, `SpectralFDE.denomIntegrand_nonneg`,
  `SpectralFDE.denomIntegrand_eq_limitKernel_div`, `SpectralFDE.denomIntegrand_ae_eq_uIoc`,
  `SpectralFDE.integrableOn_simpleLoopLimitKernel_Ioi`,
  `SpectralFDE.integral_simpleLoopLimitKernel_Ioi`, `SpectralFDE.integrableOn_denomIntegrand_Ioi`,
  `SpectralFDE.integral_denomIntegrand_Ioi_eq`, `SpectralFDE.tendsto_cnConst_inv_sq_eq`,
  `SpectralFDE.intervalIntegrable_limitKernel_div`, `SpectralFDE.intervalIntegrable_denomIntegrand`,
  `SpectralFDE.integral_denomIntegrand_Icc_pos`,
  `SpectralFDE.integral_denomIntegrand_Icc_lt_Ioi`.
- `SpectralFDE.numIntegrand`, `SpectralFDE.numIntegrand_def`, `SpectralFDE.numIntegrand_apply`,
  `SpectralFDE.numIntegrand_nonneg`, `SpectralFDE.numIntegrand_ae_eq_uIoc`,
  `SpectralFDE.integrableOn_numIntegrand_Ioi`, `SpectralFDE.intervalIntegrable_numIntegrand`,
  `SpectralFDE.k1Exact`, `SpectralFDE.k1Exact_def`, `SpectralFDE.k1Exact_eq_div_log`,
  `SpectralFDE.k1Exact_pos`, `SpectralFDE.k1`, `SpectralFDE.k1_def`, `SpectralFDE.k1_eq_div_log`,
  `SpectralFDE.k1_pos`, `SpectralFDE.k1Exact_lt_k1`.
- `SpectralFDE.rayleighI1`, `SpectralFDE.rayleighI1_def`, `SpectralFDE.rayleighI2`,
  `SpectralFDE.rayleighI2_def`, `SpectralFDE.minEigenvalue_anMatrix_le_I1_add_I2`,
  `SpectralFDE.nat_mul_I1_le`, `SpectralFDE.abs_rayleighI2_le`,
  `SpectralFDE.abs_nat_mul_I2_le`, `SpectralFDE.i2_isBigO`,
  `SpectralFDE.nat_mul_minEigenvalue_anMatrix_le_exact`, `SpectralFDE.th_ubound`,
  `SpectralFDE.th_ubound_isBigO`, `SpectralFDE.th_ubound_exact_isBigO`.

## Source correspondence

`FirstEigenvaluePP.tex`, Section 2.1 (`\label{sc:setting-sol}`,
lines 266–315):
- Lines 268–274 (`\label{th:UBound}`): `SpectralFDE.k1`, `SpectralFDE.k1_eq_div_log`,
  `SpectralFDE.k1Exact`, `SpectralFDE.k1Exact_lt_k1`, `SpectralFDE.th_ubound`,
  `SpectralFDE.th_ubound_isBigO`.
- Lines 283–298 (`\label{eq:laupL}`, `\label{eq:laupL1}`): `SpectralFDE.rayleighI1`,
  `SpectralFDE.rayleighI2`, `SpectralFDE.minEigenvalue_anMatrix_le_I1_add_I2`,
  `SpectralFDE.nat_mul_I1_le`.
- Lines 300–303 (`\label{eq:cnotn}`): `SpectralFDE.integral_denomIntegrand_Ioi_eq`,
  `SpectralFDE.tendsto_cnConst_inv_sq_eq`.
- Lines 304–313 (`\label{eq:laupL2}`): `SpectralFDE.abs_rayleighI2_le`,
  `SpectralFDE.i2_isBigO`.

-/

@[expose] public section

open Asymptotics MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2112_02681

/-! ### Denominator Integrand and Parseval Limit -/

section DenominatorLimit

/-- The denominator integrand `cos(u / 2) ^ 2 / (u ^ 2 - π ^ 2) ^ 2` from `\label{th:UBound}`. -/
noncomputable def denomIntegrand (u : ℝ) : ℝ :=
  Real.cos (u / 2) ^ 2 / (u ^ 2 - Real.pi ^ 2) ^ 2

/-- Definitional expansion of `SpectralFDE.denomIntegrand`. -/
theorem denomIntegrand_def (u : ℝ) :
    denomIntegrand u = Real.cos (u / 2) ^ 2 / (u ^ 2 - Real.pi ^ 2) ^ 2 :=
  rfl

/-- Evaluation formula for `SpectralFDE.denomIntegrand`. -/
@[simp, grind =]
theorem denomIntegrand_apply (u : ℝ) :
    denomIntegrand u = Real.cos (u / 2) ^ 2 / (u ^ 2 - Real.pi ^ 2) ^ 2 :=
  rfl

/-- `denomIntegrand u` is nonnegative everywhere. -/
theorem denomIntegrand_nonneg (u : ℝ) : 0 ≤ denomIntegrand u := by
  rw [denomIntegrand_def]
  positivity

/-- Away from `±π`, `denomIntegrand u = simpleLoopLimitKernel u / (8 * π ^ 2)`. -/
theorem denomIntegrand_eq_limitKernel_div {u : ℝ} (hπ : u ≠ Real.pi) (hneg : u ≠ -Real.pi) :
    denomIntegrand u = simpleLoopLimitKernel u / (8 * Real.pi ^ 2) := by
  rw [simpleLoopLimitKernel_eq_div hπ hneg, denomIntegrand_def]
  have hpi_ne : 8 * Real.pi ^ 2 ≠ 0 := by positivity [Real.pi_ne_zero]
  field_simp [hpi_ne]

private lemma inv_one_add_pow_four_le_two_mul_inv_one_add_sq (u : ℝ) :
    (1 + u ^ 4)⁻¹ ≤ 2 * (1 + u ^ 2)⁻¹ := by
  have hden1 : 0 < 1 + u ^ 4 := by positivity
  have hden2 : 0 < 1 + u ^ 2 := by positivity
  rw [inv_le_iff_one_le_mul₀ hden1]
  have h2u : 2 * u ^ 2 ≤ 1 + u ^ 4 := by nlinarith [sq_nonneg (u ^ 2 - 1)]
  have hpoly : 1 + u ^ 2 ≤ 2 * (1 + u ^ 4) := by nlinarith [sq_nonneg u]
  calc (1 : ℝ) = (1 + u ^ 2) * (1 + u ^ 2)⁻¹ := (mul_inv_cancel₀ hden2.ne').symm
    _ ≤ (2 * (1 + u ^ 4)) * (1 + u ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = 2 * (1 + u ^ 2)⁻¹ * (1 + u ^ 4) := by ring

/-- `simpleLoopLimitKernel` is integrable on `(0, ∞)`. -/
theorem integrableOn_simpleLoopLimitKernel_Ioi :
    IntegrableOn simpleLoopLimitKernel (Set.Ioi 0) := by
  obtain ⟨Clim, hClim_pos, hClim⟩ := simpleLoopLimitKernel_le_const_div_one_add_pow_four
  have hbound_int : IntegrableOn (fun u : ℝ ↦ (2 * Clim) * (1 + u ^ 2)⁻¹) (Set.Ioi 0) :=
    (integrable_inv_one_add_sq.integrableOn).const_mul (2 * Clim)
  refine hbound_int.mono'
    ((continuousOn_simpleLoopLimitKernel.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (simpleLoopLimitKernel_nonneg u)]
  calc simpleLoopLimitKernel u ≤ Clim / (1 + u ^ 4) := hClim (Set.mem_Ioi.mp hu).le
    _ = Clim * (1 + u ^ 4)⁻¹ := div_eq_mul_inv _ _
    _ ≤ Clim * (2 * (1 + u ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (inv_one_add_pow_four_le_two_mul_inv_one_add_sq u) hClim_pos.le
    _ = 2 * Clim * (1 + u ^ 2)⁻¹ := by ring

/-- Exact total mass `∫ u in Set.Ioi 0, simpleLoopLimitKernel u = π` via dominated convergence. -/
theorem integral_simpleLoopLimitKernel_Ioi :
    ∫ u in Set.Ioi 0, simpleLoopLimitKernel u = Real.pi := by
  obtain ⟨Ctail, hCtail_pos, hCtail⟩ := simpleLoopKernel_le_const_div_one_add_pow_four
  let seq : ℕ → ℝ → ℝ := fun n u ↦
    Set.indicator (Set.Ioc 0 (((n : ℝ) + 1) * Real.pi)) (simpleLoopKernel n) u
  have hseq_meas : ∀ᶠ n : ℕ in Filter.atTop,
      AEStronglyMeasurable (seq n) (volume.restrict (Set.Ioi 0)) := by
    refine Filter.Eventually.of_forall fun n ↦ ?_
    exact ((continuous_simpleLoopKernel n).aestronglyMeasurable.indicator
      measurableSet_Ioc).restrict
  have hseq_bound : ∀ᶠ n : ℕ in Filter.atTop, ∀ᵐ u ∂volume.restrict (Set.Ioi 0),
      ‖seq n u‖ ≤ (2 * Ctail) * (1 + u ^ 2)⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnz : NeZero n := NeZero.mk (by omega)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [Real.norm_eq_abs]
    dsimp only [seq]
    by_cases hu : u ∈ Set.Ioc 0 (((n : ℝ) + 1) * Real.pi)
    · rw [Set.indicator_of_mem hu, abs_of_nonneg (simpleLoopKernel_nonneg n u)]
      calc simpleLoopKernel n u ≤ Ctail / (1 + u ^ 4) :=
            hCtail n ⟨hu.1.le, hu.2⟩
        _ = Ctail * (1 + u ^ 4)⁻¹ := div_eq_mul_inv _ _
        _ ≤ Ctail * (2 * (1 + u ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left
              (inv_one_add_pow_four_le_two_mul_inv_one_add_sq u) hCtail_pos.le
        _ = 2 * Ctail * (1 + u ^ 2)⁻¹ := by ring
    · rw [Set.indicator_of_notMem hu, abs_zero]
      positivity [hCtail_pos]
  have hbound_int : Integrable (fun u : ℝ ↦ (2 * Ctail) * (1 + u ^ 2)⁻¹)
      (volume.restrict (Set.Ioi 0)) :=
    (integrable_inv_one_add_sq.integrableOn).const_mul (2 * Ctail)
  have hseq_lim : ∀ᵐ u ∂volume.restrict (Set.Ioi 0),
      Filter.Tendsto (fun n ↦ seq n u) Filter.atTop (nhds (simpleLoopLimitKernel u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (u / Real.pi)
    have hlim := tendsto_simpleLoopKernel u hu_pos.le
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    have hN₀_le : (N₀ : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast hn.trans (Nat.le_succ n)
    have hu_le : u ≤ ((n : ℝ) + 1) * Real.pi := by
      have : u / Real.pi < (n : ℝ) + 1 := hN₀.trans_le hN₀_le
      exact ((div_lt_iff₀ Real.pi_pos).mp this).le
    have hmem : u ∈ Set.Ioc 0 (((n : ℝ) + 1) * Real.pi) := ⟨hu_pos, hu_le⟩
    dsimp only [seq]
    rw [Set.indicator_of_mem hmem]
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := fun u : ℝ ↦ (2 * Ctail) * (1 + u ^ 2)⁻¹)
    hseq_meas hseq_bound hbound_int hseq_lim
  have hseq_val : ∀ᶠ n : ℕ in Filter.atTop,
      ∫ u in Set.Ioi 0, seq n u = Real.pi := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnz : NeZero n := NeZero.mk (by omega)
    have hN_nn : 0 ≤ ((n : ℝ) + 1) * Real.pi := by positivity [Real.pi_pos]
    have hIoc_sub : Set.Ioc 0 (((n : ℝ) + 1) * Real.pi) ⊆ Set.Ioi 0 :=
      fun _ hx ↦ Set.mem_Ioi.mpr hx.1
    calc ∫ u in Set.Ioi 0, seq n u
        = ∫ u in Set.Ioc 0 (((n : ℝ) + 1) * Real.pi), simpleLoopKernel n u := by
          dsimp only [seq]
          rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.mpr hIoc_sub]
      _ = ∫ u in (0 : ℝ)..(((n : ℝ) + 1) * Real.pi), simpleLoopKernel n u :=
          (intervalIntegral.integral_of_le hN_nn).symm
      _ = Real.pi := integral_simpleLoopKernel_eq_pi n
  have hconst_tend : Filter.Tendsto (fun n : ℕ ↦ ∫ u in Set.Ioi 0, seq n u)
      Filter.atTop (nhds Real.pi) :=
    tendsto_const_nhds.congr' (hseq_val.mono fun _ h ↦ h.symm)
  exact tendsto_nhds_unique hdct hconst_tend

private lemma denomIntegrand_ae_eq_Ioi :
    ∀ᵐ u ∂volume, u ∈ Set.Ioi (0 : ℝ) →
      denomIntegrand u = simpleLoopLimitKernel u / (8 * Real.pi ^ 2) := by
  filter_upwards [Measure.ae_ne volume Real.pi] with u hπ hu
  have hneg : u ≠ -Real.pi := by
    have : 0 < u := Set.mem_Ioi.mp hu
    linarith [Real.pi_pos]
  exact denomIntegrand_eq_limitKernel_div hπ hneg

/-- Away from `π`, `denomIntegrand` agrees `a.e.` on `Set.uIoc a b` with
`simpleLoopLimitKernel u / (8 * π ^ 2)` when `0 ≤ a` and `0 ≤ b`. -/
theorem denomIntegrand_ae_eq_uIoc {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ᵐ u ∂volume, u ∈ Set.uIoc a b →
      denomIntegrand u = simpleLoopLimitKernel u / (8 * Real.pi ^ 2) := by
  filter_upwards [Measure.ae_ne volume Real.pi] with u hπ hu
  rcases le_total a b with hab | hba
  · rw [Set.uIoc_of_le hab] at hu
    have hneg : u ≠ -Real.pi := by linarith [ha, hu.1, Real.pi_pos]
    exact denomIntegrand_eq_limitKernel_div hπ hneg
  · rw [Set.uIoc_of_ge hba] at hu
    have hneg : u ≠ -Real.pi := by linarith [hb, hu.1, Real.pi_pos]
    exact denomIntegrand_eq_limitKernel_div hπ hneg

/-- `denomIntegrand` is integrable on `(0, ∞)`. -/
theorem integrableOn_denomIntegrand_Ioi : IntegrableOn denomIntegrand (Set.Ioi 0) := by
  have hlim_div :
      IntegrableOn (fun u ↦ simpleLoopLimitKernel u / (8 * Real.pi ^ 2)) (Set.Ioi 0) :=
    integrableOn_simpleLoopLimitKernel_Ioi.div_const _
  have hae : denomIntegrand =ᵐ[volume.restrict (Set.Ioi 0)]
      fun u ↦ simpleLoopLimitKernel u / (8 * Real.pi ^ 2) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr denomIntegrand_ae_eq_Ioi
  exact MeasureTheory.Integrable.congr hlim_div hae.symm

/-- Exact `(0, ∞)` integral `∫ u in Set.Ioi 0, denomIntegrand u = (8 * π)⁻¹`. -/
theorem integral_denomIntegrand_Ioi_eq :
    ∫ u in Set.Ioi 0, denomIntegrand u = (8 * Real.pi)⁻¹ := by
  rw [MeasureTheory.setIntegral_congr_ae measurableSet_Ioi denomIntegrand_ae_eq_Ioi,
    MeasureTheory.integral_div, integral_simpleLoopLimitKernel_Ioi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- Limit identity `\eqref{eq:cnotn}`: `(cnConst n ^ 2)⁻¹ → (16 / π) * ∫_0^∞ denomIntegrand`. -/
theorem tendsto_cnConst_inv_sq_eq :
    Filter.Tendsto (fun n ↦ (cnConst n ^ 2)⁻¹) Filter.atTop
      (nhds ((16 / Real.pi) * ∫ u in Set.Ioi 0, denomIntegrand u)) := by
  rw [integral_denomIntegrand_Ioi_eq]
  have hlim : (16 / Real.pi) * (8 * Real.pi)⁻¹ = 2 / Real.pi ^ 2 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    norm_num
  rw [hlim]
  have hsq : Filter.Tendsto (fun n ↦ cnConst n ^ 2) Filter.atTop
      (nhds ((Real.pi / Real.sqrt 2) ^ 2)) := tendsto_cnConst.pow 2
  have hval : (Real.pi / Real.sqrt 2) ^ 2 = Real.pi ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
  rw [hval] at hsq
  have hinv := hsq.inv₀ (by positivity [Real.pi_pos])
  simpa only [inv_div] using hinv

/-- `fun u ↦ simpleLoopLimitKernel u / (8 * π ^ 2)` is interval integrable on `a..b`
for `0 ≤ a` and `0 ≤ b`. -/
theorem intervalIntegrable_limitKernel_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun u ↦ simpleLoopLimitKernel u / (8 * Real.pi ^ 2)) volume a b := by
  have hsub : Set.uIcc a b ⊆ Set.Ici 0 := fun u hu ↦ by
    rcases Set.mem_uIcc.mp hu with h | h <;> exact Set.mem_Ici.mpr (by linarith [ha, hb, h.1])
  exact ((continuousOn_simpleLoopLimitKernel.div_const _).mono hsub).intervalIntegrable

/-- `denomIntegrand` is interval integrable on `a..b` for `0 ≤ a` and `0 ≤ b`. -/
theorem intervalIntegrable_denomIntegrand {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable denomIntegrand volume a b := by
  have hae : denomIntegrand =ᵐ[volume.restrict (Set.uIoc a b)]
      fun u ↦ simpleLoopLimitKernel u / (8 * Real.pi ^ 2) :=
    (ae_restrict_iff' measurableSet_uIoc).mpr (denomIntegrand_ae_eq_uIoc ha hb)
  exact (intervalIntegrable_limitKernel_div ha hb).congr_ae hae.symm

private lemma simpleLoopLimitKernel_pos_of_lt_three_pi {u : ℝ}
    (hu0 : 0 ≤ u) (hu3 : u < 3 * Real.pi) : 0 < simpleLoopLimitKernel u := by
  rw [simpleLoopLimitKernel_def]
  have hsinc : 0 < Real.sinc ((u - Real.pi) / 2) := by
    refine Real.sinc_pos ?_
    rw [abs_lt]
    constructor <;> linarith [Real.pi_pos]
  have hup : 0 < u + Real.pi := by linarith [Real.pi_pos]
  positivity

/-- The denominator integral `∫ u in 0..π, denomIntegrand u` is strictly positive. -/
theorem integral_denomIntegrand_Icc_pos :
    0 < ∫ u in (0 : ℝ)..Real.pi, denomIntegrand u := by
  rw [intervalIntegral.integral_congr_ae (denomIntegrand_ae_eq_uIoc le_rfl Real.pi_pos.le)]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_limitKernel_div le_rfl Real.pi_pos.le) (fun u hu ↦ ?_) Real.pi_pos
  have hpos := simpleLoopLimitKernel_pos_of_lt_three_pi hu.1.le (by linarith [hu.2, Real.pi_pos])
  positivity [Real.pi_pos]

/-- Strict inequality `∫ u in 0..π, denomIntegrand u < ∫ u in Ioi 0, denomIntegrand u`. -/
theorem integral_denomIntegrand_Icc_lt_Ioi :
    ∫ u in (0 : ℝ)..Real.pi, denomIntegrand u < ∫ u in Set.Ioi 0, denomIntegrand u := by
  have hpi2 : Real.pi < 2 * Real.pi := by linarith [Real.pi_pos]
  have hpi2_nn : 0 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hi01 := intervalIntegrable_denomIntegrand le_rfl Real.pi_pos.le
  have hi12 := intervalIntegrable_denomIntegrand Real.pi_pos.le hpi2_nn
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi01 hi12
  have htail_pos : 0 < ∫ u in Real.pi..(2 * Real.pi), denomIntegrand u := by
    rw [intervalIntegral.integral_congr_ae (denomIntegrand_ae_eq_uIoc Real.pi_pos.le hpi2_nn)]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_limitKernel_div Real.pi_pos.le hpi2_nn) (fun u hu ↦ ?_) hpi2
    have hpos := simpleLoopLimitKernel_pos_of_lt_three_pi (Real.pi_pos.le.trans hu.1.le)
      (by linarith [hu.2, Real.pi_pos])
    positivity [Real.pi_pos]
  have hle_Ioi :
      ∫ u in (0 : ℝ)..(2 * Real.pi), denomIntegrand u ≤ ∫ u in Set.Ioi 0, denomIntegrand u := by
    rw [intervalIntegral.integral_of_le hpi2_nn]
    refine MeasureTheory.setIntegral_mono_set integrableOn_denomIntegrand_Ioi ?_ ?_
    · exact ae_of_all _ fun u ↦ denomIntegrand_nonneg u
    · refine Filter.Eventually.of_forall fun u hu ↦ Set.mem_Ioi.mpr hu.1
  linarith

end DenominatorLimit

/-! ### Numerator Integrand and Upper-Bound Constants `k1Exact`, `k1` -/

section ConstantsK1

/-- The numerator integrand `gAux u * denomIntegrand u` from `\label{th:UBound}`. -/
noncomputable def numIntegrand (u : ℝ) : ℝ :=
  gAux u * denomIntegrand u

/-- Definitional expansion of `SpectralFDE.numIntegrand`. -/
theorem numIntegrand_def (u : ℝ) :
    numIntegrand u = gAux u * denomIntegrand u :=
  rfl

/-- Evaluation formula for `SpectralFDE.numIntegrand`. -/
@[simp, grind =]
theorem numIntegrand_apply (u : ℝ) :
    numIntegrand u = gAux u * denomIntegrand u :=
  rfl

/-- `numIntegrand u` is nonnegative everywhere. -/
theorem numIntegrand_nonneg (u : ℝ) : 0 ≤ numIntegrand u := by
  rw [numIntegrand_def]
  exact mul_nonneg (gAux_nonneg u) (denomIntegrand_nonneg u)

private lemma numIntegrand_ae_eq_Ioi :
    ∀ᵐ u ∂volume, u ∈ Set.Ioi (0 : ℝ) →
      numIntegrand u = gAux u * (simpleLoopLimitKernel u / (8 * Real.pi ^ 2)) := by
  filter_upwards [denomIntegrand_ae_eq_Ioi] with u hu hmem
  rw [numIntegrand_def, hu hmem]

/-- Away from `π`, `numIntegrand` agrees `a.e.` on `Set.uIoc a b` with
`gAux u * (simpleLoopLimitKernel u / (8 * π ^ 2))` when `0 ≤ a` and `0 ≤ b`. -/
theorem numIntegrand_ae_eq_uIoc {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ᵐ u ∂volume, u ∈ Set.uIoc a b →
      numIntegrand u = gAux u * (simpleLoopLimitKernel u / (8 * Real.pi ^ 2)) := by
  filter_upwards [denomIntegrand_ae_eq_uIoc ha hb] with u hu hmem
  rw [numIntegrand_def, hu hmem]

/-- `numIntegrand` is integrable on `(0, ∞)`. -/
theorem integrableOn_numIntegrand_Ioi : IntegrableOn numIntegrand (Set.Ioi 0) := by
  obtain ⟨Clim, hClim_pos, hClim⟩ := simpleLoopLimitKernel_le_const_div_one_add_pow_four
  let regFn : ℝ → ℝ := fun u ↦ gAux u * (simpleLoopLimitKernel u / (8 * Real.pi ^ 2))
  let C : ℝ := 4 * Clim / (8 * Real.pi ^ 2)
  have hC_nn : 0 ≤ C := by positivity [hClim_pos]
  have hbound_int : IntegrableOn (fun u : ℝ ↦ C * (1 + u ^ 2)⁻¹) (Set.Ioi 0) :=
    (integrable_inv_one_add_sq.integrableOn).const_mul C
  have hreg_meas : AEStronglyMeasurable regFn (volume.restrict (Set.Ioi 0)) := by
    have hcont : ContinuousOn regFn (Set.Ioi 0) :=
      (continuous_gAux.continuousOn).mul
        ((continuousOn_simpleLoopLimitKernel.mono Set.Ioi_subset_Ici_self).div_const _)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hreg_int : IntegrableOn regFn (Set.Ioi 0) := by
    refine hbound_int.mono' hreg_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_nn : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    have hreg_nn : 0 ≤ regFn u := by
      dsimp only [regFn]
      exact mul_nonneg (gAux_nonneg u) (div_nonneg (simpleLoopLimitKernel_nonneg u) (by positivity))
    rw [Real.norm_eq_abs, abs_of_nonneg hreg_nn]
    have hg_le : gAux u ≤ 2 * (1 + u ^ 2) := by
      have h1 := gAux_le_add_sq hu_nn
      nlinarith [sq_nonneg (u - 1)]
    have hker_le : simpleLoopLimitKernel u ≤ Clim / (1 + u ^ 4) := hClim hu_nn
    have hinv_le : (1 + u ^ 2) / (1 + u ^ 4) ≤ 2 * (1 + u ^ 2)⁻¹ := by
      have h2u : 2 * u ^ 2 ≤ 1 + u ^ 4 := by nlinarith [sq_nonneg (u ^ 2 - 1)]
      have hpoly : (1 + u ^ 2) * (1 + u ^ 2) ≤ 2 * (1 + u ^ 4) := by nlinarith
      have hden1 : 0 < 1 + u ^ 4 := by positivity
      have hden2 : 0 < 1 + u ^ 2 := by positivity
      rw [div_le_iff₀ hden1, mul_comm (2 : ℝ) ((1 + u ^ 2)⁻¹)]
      calc 1 + u ^ 2 = ((1 + u ^ 2) * (1 + u ^ 2)) * (1 + u ^ 2)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hden2.ne', mul_one]
        _ ≤ (2 * (1 + u ^ 4)) * (1 + u ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hpoly (by positivity)
        _ = (1 + u ^ 2)⁻¹ * 2 * (1 + u ^ 4) := by ring
    dsimp only [regFn, C]
    calc gAux u * (simpleLoopLimitKernel u / (8 * Real.pi ^ 2))
        ≤ (2 * (1 + u ^ 2)) * ((Clim / (1 + u ^ 4)) / (8 * Real.pi ^ 2)) := by
          refine mul_le_mul hg_le (div_le_div_of_nonneg_right hker_le (by positivity)) ?_ ?_
          · exact div_nonneg (simpleLoopLimitKernel_nonneg u) (by positivity)
          · positivity
      _ = (2 * Clim / (8 * Real.pi ^ 2)) * ((1 + u ^ 2) / (1 + u ^ 4)) := by ring
      _ ≤ (2 * Clim / (8 * Real.pi ^ 2)) * (2 * (1 + u ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity [hClim_pos])
      _ = 4 * Clim / (8 * Real.pi ^ 2) * (1 + u ^ 2)⁻¹ := by ring
  have hae : numIntegrand =ᵐ[volume.restrict (Set.Ioi 0)] regFn :=
    (ae_restrict_iff' measurableSet_Ioi).mpr numIntegrand_ae_eq_Ioi
  exact MeasureTheory.Integrable.congr hreg_int hae.symm

/-- The exact upper-bound constant `k1Exact = 8 * π * ∫ u in Ioi 0, numIntegrand u` using the
full `(0, ∞)` Parseval normalization of `c_n`. -/
noncomputable def k1Exact : ℝ :=
  8 * Real.pi * ∫ u in Set.Ioi 0, numIntegrand u

/-- Definitional expansion of `SpectralFDE.k1Exact`. -/
theorem k1Exact_def : k1Exact = 8 * Real.pi * ∫ u in Set.Ioi 0, numIntegrand u :=
  rfl

/-- Integral formula for `k1Exact` matching the literal `(u ^ 2 - u) / log u` integrand. -/
theorem k1Exact_eq_div_log :
    k1Exact =
      8 * Real.pi *
        ∫ u in Set.Ioi 0,
          ((u ^ 2 - u) / (u ^ 2 - Real.pi ^ 2) ^ 2) * (Real.cos (u / 2) ^ 2 / Real.log u) := by
  rw [k1Exact_def]
  congr 1
  refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [Measure.ae_ne volume 1] with u hu1 hu_pos
  rw [numIntegrand_def, denomIntegrand_def, gAux_apply_pos (Set.mem_Ioi.mp hu_pos) hu1]
  ring

/-- `k1Exact` is strictly positive. -/
theorem k1Exact_pos : 0 < k1Exact := by
  have hint : 0 < ∫ u in Set.Ioi 0, numIntegrand u := by
    have h12 : (1 : ℝ) < 2 := by norm_num
    have hreg_int : IntervalIntegrable
        (fun u ↦ gAux u * (simpleLoopLimitKernel u / (8 * Real.pi ^ 2))) volume 1 2 :=
      ((continuous_gAux.continuousOn).mul
        ((continuousOn_simpleLoopLimitKernel.mono (fun u hu ↦ by
          rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu
          exact Set.mem_Ici.mpr (by linarith [hu.1]))).div_const _)).intervalIntegrable
    have hsub_pos :
        0 < ∫ u in (1 : ℝ)..2, gAux u * (simpleLoopLimitKernel u / (8 * Real.pi ^ 2)) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on hreg_int (fun u hu ↦ ?_) h12
      have hg_pos : 0 < gAux u := gAux_pos (by linarith [hu.1])
      have hker_pos : 0 < simpleLoopLimitKernel u :=
        simpleLoopLimitKernel_pos_of_lt_three_pi (by linarith [hu.1])
          (by linarith [hu.2, Real.pi_gt_three])
      positivity [Real.pi_pos]
    have hsub_eq :
        ∫ u in (1 : ℝ)..2, numIntegrand u =
          ∫ u in (1 : ℝ)..2, gAux u * (simpleLoopLimitKernel u / (8 * Real.pi ^ 2)) :=
      intervalIntegral.integral_congr_ae (numIntegrand_ae_eq_uIoc zero_le_one (by norm_num))
    have hle_Ioi :
        ∫ u in (1 : ℝ)..2, numIntegrand u ≤ ∫ u in Set.Ioi 0, numIntegrand u := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      refine MeasureTheory.setIntegral_mono_set integrableOn_numIntegrand_Ioi ?_ ?_
      · exact ae_of_all _ fun u ↦ numIntegrand_nonneg u
      · refine Filter.Eventually.of_forall fun u hu ↦ Set.mem_Ioi.mpr (by linarith [hu.1])
    linarith
  rw [k1Exact_def]
  positivity [Real.pi_pos]

/-- The literal constant `k1` displayed in `\label{th:UBound}` (line 272), using the `[0, π]`
denominator integral. -/
noncomputable def k1 : ℝ :=
  (∫ u in Set.Ioi 0, numIntegrand u) / ∫ u in (0 : ℝ)..Real.pi, denomIntegrand u

/-- Definitional expansion of `SpectralFDE.k1`. -/
theorem k1_def :
    k1 = (∫ u in Set.Ioi 0, numIntegrand u) / ∫ u in (0 : ℝ)..Real.pi, denomIntegrand u :=
  rfl

/-- Literal integral formula matching line 272 of the source. -/
theorem k1_eq_div_log :
    k1 =
      (∫ u in Set.Ioi 0,
        ((u ^ 2 - u) / (u ^ 2 - Real.pi ^ 2) ^ 2) * (Real.cos (u / 2) ^ 2 / Real.log u)) /
      ∫ u in (0 : ℝ)..Real.pi, Real.cos (u / 2) ^ 2 / (u ^ 2 - Real.pi ^ 2) ^ 2 := by
  rw [k1_def]
  have hnum :
      ∫ u in Set.Ioi 0, numIntegrand u =
        ∫ u in Set.Ioi 0,
          ((u ^ 2 - u) / (u ^ 2 - Real.pi ^ 2) ^ 2) * (Real.cos (u / 2) ^ 2 / Real.log u) := by
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [Measure.ae_ne volume 1] with u hu1 hu_pos
    rw [numIntegrand_def, denomIntegrand_def, gAux_apply_pos (Set.mem_Ioi.mp hu_pos) hu1]
    ring
  rw [hnum]
  rfl

/-- `k1` is strictly positive. -/
theorem k1_pos : 0 < k1 := by
  have hnum : 0 < ∫ u in Set.Ioi 0, numIntegrand u := by
    have hk := k1Exact_pos
    rw [k1Exact_def] at hk
    nlinarith [Real.pi_pos, mul_pos (by positivity : (0 : ℝ) < 8 * Real.pi)
      (by linarith : (0 : ℝ) < 1)]
  exact div_pos hnum integral_denomIntegrand_Icc_pos

/-- Strict comparison `k1Exact < k1` caused by restricting the denominator integral to `[0, π]`. -/
theorem k1Exact_lt_k1 : k1Exact < k1 := by
  have hnum_pos : 0 < ∫ u in Set.Ioi 0, numIntegrand u := by
    have hk := k1Exact_pos
    rw [k1Exact_def] at hk
    exact (mul_pos_iff_of_pos_left (by positivity [Real.pi_pos])).mp hk
  have hden_pos : 0 < ∫ u in (0 : ℝ)..Real.pi, denomIntegrand u :=
    integral_denomIntegrand_Icc_pos
  have hden_lt : ∫ u in (0 : ℝ)..Real.pi, denomIntegrand u < (8 * Real.pi)⁻¹ :=
    integral_denomIntegrand_Icc_lt_Ioi.trans_eq integral_denomIntegrand_Ioi_eq
  rw [k1Exact_def, k1_def]
  have hinv_lt : 8 * Real.pi < (∫ u in (0 : ℝ)..Real.pi, denomIntegrand u)⁻¹ := by
    rw [← inv_inv (8 * Real.pi)]
    exact inv_strictAnti₀ hden_pos hden_lt
  simpa [div_eq_mul_inv, mul_comm] using mul_lt_mul_of_pos_left hinv_lt hnum_pos

/-- `numIntegrand` is interval integrable on `a..b` for `0 ≤ a` and `0 ≤ b`. -/
theorem intervalIntegrable_numIntegrand {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable numIntegrand volume a b := by
  have hae : numIntegrand =ᵐ[volume.restrict (Set.uIoc a b)]
      fun u ↦ gAux u * (simpleLoopLimitKernel u / (8 * Real.pi ^ 2)) :=
    (ae_restrict_iff' measurableSet_uIoc).mpr (numIntegrand_ae_eq_uIoc ha hb)
  have hsub : Set.uIcc a b ⊆ Set.Ici 0 := fun u hu ↦ by
    rcases Set.mem_uIcc.mp hu with h | h <;> exact Set.mem_Ici.mpr (by linarith [ha, hb, h.1])
  exact ((continuous_gAux.continuousOn.mul
    ((continuousOn_simpleLoopLimitKernel.mono hsub).div_const _)).intervalIntegrable).congr_ae
    hae.symm

end ConstantsK1

/-! ### Rayleigh Quotient Decomposition and Upper Bound Theorems -/

section RayleighUpperBound

/-- First Rayleigh integral `I₁(n) = (2πn)⁻¹ ∫_{-π}^π gAux (n|θ|) ‖ψ₁(θ)‖² dθ`
(`\label{eq:laupL}`). -/
noncomputable def rayleighI1 (n : ℕ) : ℝ :=
  (2 * Real.pi * (n : ℝ))⁻¹ *
    ∫ θ in -Real.pi..Real.pi, gAux ((n : ℝ) * |θ|) * ‖psiOne n θ‖ ^ 2

/-- Definitional expansion of `SpectralFDE.rayleighI1`. -/
theorem rayleighI1_def (n : ℕ) :
    rayleighI1 n =
      (2 * Real.pi * (n : ℝ))⁻¹ *
        ∫ θ in -Real.pi..Real.pi, gAux ((n : ℝ) * |θ|) * ‖psiOne n θ‖ ^ 2 :=
  rfl

/-- Second Rayleigh integral `I₂(n) = (2πn)⁻¹ ∫_{-π}^π remSymbol n θ ‖ψ₁(θ)‖² dθ`
(`\label{eq:laupL}`). -/
noncomputable def rayleighI2 (n : ℕ) : ℝ :=
  (2 * Real.pi * (n : ℝ))⁻¹ *
    ∫ θ in -Real.pi..Real.pi, remSymbol n θ * ‖psiOne n θ‖ ^ 2

/-- Definitional expansion of `SpectralFDE.rayleighI2`. -/
theorem rayleighI2_def (n : ℕ) :
    rayleighI2 n =
      (2 * Real.pi * (n : ℝ))⁻¹ *
        ∫ θ in -Real.pi..Real.pi, remSymbol n θ * ‖psiOne n θ‖ ^ 2 :=
  rfl

/-- Rayleigh upper bound `λ_min(A_n) ≤ I₁(n) + I₂(n)` (`\label{eq:laupL}`) for `n ≥ 1`. -/
theorem minEigenvalue_anMatrix_le_I1_add_I2 (n : ℕ) [NeZero n] :
    (isHermitian_anMatrix n).minEigenvalue ≤ rayleighI1 n + rayleighI2 n := by
  have hray := Matrix.minEigenvalue_realToeplitzSymbol_le_rayleigh (N := n)
    (intervalIntegrable_fnSymbol n (-Real.pi) Real.pi) (simpleLoopVec n)
  rw [simpleLoopVec_dotProduct_self n, mul_one] at hray
  have hpsi_norm :
      (fun θ : ℝ ↦ fnSymbol n θ * ‖Matrix.trigPoly (fun j ↦ (simpleLoopVec n j : ℂ)) θ‖ ^ 2) =
        fun θ : ℝ ↦ fnSymbol n θ * ‖psiOne n θ‖ ^ 2 := by
    ext θ
    rw [norm_psiOne_eq_norm_trigPoly]
  rw [hpsi_norm] at hray
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hcont_psi : Continuous fun θ : ℝ ↦ ‖psiOne n θ‖ ^ 2 :=
    ((continuous_psiOne n).norm).pow 2
  have hi_g : IntervalIntegrable
      (fun θ ↦ gAux ((n : ℝ) * |θ|) * ‖psiOne n θ‖ ^ 2) volume (-Real.pi) Real.pi :=
    ((continuous_gAux.comp (continuous_const.mul continuous_abs)).mul hcont_psi).intervalIntegrable
      (-Real.pi) Real.pi
  have hi_r : IntervalIntegrable
      (fun θ ↦ remSymbol n θ * ‖psiOne n θ‖ ^ 2) volume (-Real.pi) Real.pi :=
    ((continuous_remSymbol n).mul hcont_psi).intervalIntegrable (-Real.pi) Real.pi
  have hsplit :
      ∫ θ in -Real.pi..Real.pi, fnSymbol n θ * ‖psiOne n θ‖ ^ 2 =
        (n : ℝ)⁻¹ * (∫ θ in -Real.pi..Real.pi, gAux ((n : ℝ) * |θ|) * ‖psiOne n θ‖ ^ 2) +
          (n : ℝ)⁻¹ * ∫ θ in -Real.pi..Real.pi, remSymbol n θ * ‖psiOne n θ‖ ^ 2 := by
    have hfn_eq :
        (fun θ ↦ fnSymbol n θ * ‖psiOne n θ‖ ^ 2) =
          fun θ ↦ (n : ℝ)⁻¹ * (gAux ((n : ℝ) * |θ|) * ‖psiOne n θ‖ ^ 2) +
            (n : ℝ)⁻¹ * (remSymbol n θ * ‖psiOne n θ‖ ^ 2) := by
      ext θ
      have hdec := nat_mul_fnSymbol_eq_gAux_add_remSymbol n θ
      calc fnSymbol n θ * ‖psiOne n θ‖ ^ 2
          = ((n : ℝ)⁻¹ * ((n : ℝ) * fnSymbol n θ)) * ‖psiOne n θ‖ ^ 2 := by
            rw [inv_mul_cancel_left₀ hn_pos.ne']
        _ = (n : ℝ)⁻¹ * (gAux ((n : ℝ) * |θ|) * ‖psiOne n θ‖ ^ 2) +
              (n : ℝ)⁻¹ * (remSymbol n θ * ‖psiOne n θ‖ ^ 2) := by
            rw [hdec]; ring
    rw [hfn_eq, intervalIntegral.integral_add (hi_g.const_mul _) (hi_r.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hrhs_eq :
      (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, fnSymbol n θ * ‖psiOne n θ‖ ^ 2 =
        rayleighI1 n + rayleighI2 n := by
    rw [hsplit, rayleighI1_def, rayleighI2_def]
    ring
  simpa only [anMatrix_def, ← hrhs_eq] using hray

private lemma integral_even_neg_pi_pi {h : ℝ → ℝ} (hcont : Continuous h)
    (heven : ∀ θ, h (-θ) = h θ) :
    ∫ θ in -Real.pi..Real.pi, h θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, h θ := by
  have hi1 : IntervalIntegrable h volume (-Real.pi) 0 := hcont.intervalIntegrable (-Real.pi) 0
  have hi2 : IntervalIntegrable h volume 0 Real.pi := hcont.intervalIntegrable 0 Real.pi
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hneg : ∫ θ in -Real.pi..0, h θ = ∫ θ in (0 : ℝ)..Real.pi, h θ := by
    have hc := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := 0) h
    rw [neg_zero, neg_neg] at hc
    have hfun : (fun θ ↦ h (-θ)) = h := funext heven
    rw [hfun] at hc
    linarith
  linarith

private lemma change_var_simpleLoopKernel (n : ℕ) (F : ℝ → ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, F θ * ‖psiOne n θ‖ ^ 2 =
      ∫ u in (0 : ℝ)..(((n : ℝ) + 1) * Real.pi), F (u / ((n : ℝ) + 1)) * simpleLoopKernel n u := by
  let N : ℝ := (n : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hcomp := intervalIntegral.integral_comp_mul_right
    (fun θ : ℝ ↦ F θ * ‖psiOne n θ‖ ^ 2)
    (a := (0 : ℝ)) (b := N * Real.pi) (inv_ne_zero hN_pos.ne')
  rw [zero_mul, show N * Real.pi * N⁻¹ = Real.pi by field_simp [hN_pos.ne'],
    smul_eq_mul, inv_inv] at hcomp
  have hleft :
      ∫ u in (0 : ℝ)..(N * Real.pi), F (u / N) * simpleLoopKernel n u =
        N⁻¹ * ∫ u in (0 : ℝ)..(N * Real.pi), F (u * N⁻¹) * ‖psiOne n (u * N⁻¹)‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [simpleLoopKernel_def, div_eq_mul_inv]
    change F (u * N⁻¹) * (‖psiOne n (u * N⁻¹)‖ ^ 2 * N⁻¹) =
      N⁻¹ * (F (u * N⁻¹) * ‖psiOne n (u * N⁻¹)‖ ^ 2)
    ring
  rw [hleft, hcomp, inv_mul_cancel_left₀ hN_pos.ne']


private lemma nat_mul_rayleighI1_eq (n : ℕ) [NeZero n] :
    (n : ℝ) * rayleighI1 n =
      Real.pi⁻¹ *
        ∫ u in (0 : ℝ)..(((n : ℝ) + 1) * Real.pi),
          gAux (((n : ℝ) / ((n : ℝ) + 1)) * u) * simpleLoopKernel n u := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let N : ℝ := (n : ℝ) + 1
  rw [rayleighI1_def]
  have hpull :
      (n : ℝ) * ((2 * Real.pi * (n : ℝ))⁻¹ *
          ∫ θ in -Real.pi..Real.pi, gAux ((n : ℝ) * |θ|) * ‖psiOne n θ‖ ^ 2) =
        (2 * Real.pi)⁻¹ *
          ∫ θ in -Real.pi..Real.pi, gAux ((n : ℝ) * |θ|) * ‖psiOne n θ‖ ^ 2 := by
    field_simp [hn_pos.ne', Real.pi_ne_zero]
  have hcont : Continuous (fun θ : ℝ ↦ gAux ((n : ℝ) * |θ|) * ‖psiOne n θ‖ ^ 2) :=
    (continuous_gAux.comp (continuous_const.mul continuous_abs)).mul
      (((continuous_psiOne n).norm).pow 2)
  have heven : ∀ θ : ℝ,
      gAux ((n : ℝ) * |-θ|) * ‖psiOne n (-θ)‖ ^ 2 =
        gAux ((n : ℝ) * |θ|) * ‖psiOne n θ‖ ^ 2 := fun θ ↦ by
    rw [abs_neg, norm_psiOne_neg]
  have hpos_int :
      ∫ θ in (0 : ℝ)..Real.pi, gAux ((n : ℝ) * |θ|) * ‖psiOne n θ‖ ^ 2 =
        ∫ θ in (0 : ℝ)..Real.pi, gAux ((n : ℝ) * θ) * ‖psiOne n θ‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    rw [abs_of_nonneg hθ.1]
  have hcv := change_var_simpleLoopKernel n (fun θ ↦ gAux ((n : ℝ) * θ))
  have hmul_arg :
      (fun u : ℝ ↦ gAux ((n : ℝ) * (u / N)) * simpleLoopKernel n u) =
        fun u : ℝ ↦ gAux (((n : ℝ) / N) * u) * simpleLoopKernel n u := by
    ext u; congr 2; ring
  rw [hpull, integral_even_neg_pi_pi hcont heven, hpos_int, hcv, hmul_arg]
  dsimp only [N]
  field_simp [Real.pi_ne_zero]

private lemma integral_gAux_simpleLoopLimitKernel_le {M : ℝ} (hM : 0 ≤ M) :
    ∫ u in (0 : ℝ)..M, gAux u * simpleLoopLimitKernel u ≤ Real.pi * k1Exact := by
  have hIoi_lim :
      ∫ u in Set.Ioi 0, gAux u * simpleLoopLimitKernel u = Real.pi * k1Exact := by
    rw [k1Exact_def]
    have hnum_eq :
        ∫ u in Set.Ioi 0, numIntegrand u =
          (8 * Real.pi ^ 2)⁻¹ * ∫ u in Set.Ioi 0, gAux u * simpleLoopLimitKernel u := by
      rw [MeasureTheory.setIntegral_congr_ae measurableSet_Ioi numIntegrand_ae_eq_Ioi]
      have heq :
          (fun u ↦ gAux u * (simpleLoopLimitKernel u / (8 * Real.pi ^ 2))) =
            fun u ↦ (8 * Real.pi ^ 2)⁻¹ * (gAux u * simpleLoopLimitKernel u) := by
        ext u; ring
      rw [heq, MeasureTheory.integral_const_mul]
    rw [hnum_eq]
    field_simp [Real.pi_ne_zero]
  rw [← hIoi_lim, intervalIntegral.integral_of_le hM]
  have hae : numIntegrand =ᵐ[volume.restrict (Set.Ioi 0)]
      fun u ↦ gAux u * (simpleLoopLimitKernel u / (8 * Real.pi ^ 2)) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr numIntegrand_ae_eq_Ioi
  have hint_lim : IntegrableOn (fun u ↦ gAux u * simpleLoopLimitKernel u) (Set.Ioi 0) := by
    have hint1 := (MeasureTheory.Integrable.congr integrableOn_numIntegrand_Ioi hae).const_mul
      (8 * Real.pi ^ 2)
    have hae2 :
        (fun u ↦ (8 * Real.pi ^ 2) * (gAux u * (simpleLoopLimitKernel u / (8 * Real.pi ^ 2)))) =ᵐ[
          volume.restrict (Set.Ioi 0)] fun u ↦ gAux u * simpleLoopLimitKernel u := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u _ ↦ ?_)
      have hpi_ne : 8 * Real.pi ^ 2 ≠ 0 := by positivity [Real.pi_ne_zero]
      field_simp [hpi_ne]
    exact MeasureTheory.Integrable.congr hint1 hae2
  refine MeasureTheory.setIntegral_mono_set hint_lim ?_ ?_
  · exact ae_of_all _ fun u ↦ mul_nonneg (gAux_nonneg u) (simpleLoopLimitKernel_nonneg u)
  · exact Filter.Eventually.of_forall fun u hu ↦ Set.mem_Ioi.mpr hu.1

/-- Upper bound `(n : ℝ) * rayleighI1 n ≤ k1Exact + C / n` (`\label{eq:laupL1}`) for `n ≥ 1`. -/
theorem nat_mul_I1_le :
    ∃ C ≥ 0, ∀ (n : ℕ) [NeZero n], (n : ℝ) * rayleighI1 n ≤ k1Exact + C / (n : ℝ) := by
  obtain ⟨Ck, hCk_pos, hCk⟩ := simpleLoopKernel_sub_limit_le
  refine ⟨2 * Ck, by positivity, fun n _ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let N : ℝ := (n : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hnI1_eq := nat_mul_rayleighI1_eq n
  have hN_nn : 0 ≤ N * Real.pi := by positivity [Real.pi_pos]
  have hcont_gl : Continuous (fun u : ℝ ↦ gAux u * simpleLoopKernel n u) :=
    continuous_gAux.mul (continuous_simpleLoopKernel n)
  have hcont_g : Continuous (fun u : ℝ ↦ gAux (((n : ℝ) / N) * u) * simpleLoopKernel n u) :=
    (continuous_gAux.comp (continuous_const.mul continuous_id)).mul (continuous_simpleLoopKernel n)
  have hmono1 :
      ∫ u in (0 : ℝ)..(N * Real.pi), gAux (((n : ℝ) / N) * u) * simpleLoopKernel n u ≤
        ∫ u in (0 : ℝ)..(N * Real.pi), gAux u * simpleLoopKernel n u := by
    refine intervalIntegral.integral_mono_on hN_nn
      (hcont_g.intervalIntegrable 0 (N * Real.pi))
      (hcont_gl.intervalIntegrable 0 (N * Real.pi)) fun u hu ↦ ?_
    have hscale_le : ((n : ℝ) / N) * u ≤ u := by
      have hdiv_le : (n : ℝ) / N ≤ 1 := by
        rw [div_le_one hN_pos]
        dsimp only [N]
        linarith
      nlinarith [hu.1]
    have hg_le := monotoneOn_gAux
      (Set.mem_Ici.mpr (mul_nonneg (div_nonneg hn_pos.le hN_pos.le) hu.1))
      (Set.mem_Ici.mpr hu.1) hscale_le
    exact mul_le_mul_of_nonneg_right hg_le (simpleLoopKernel_nonneg n u)
  have hcont_lim : IntervalIntegrable (fun u : ℝ ↦ gAux u * simpleLoopLimitKernel u)
      volume 0 (N * Real.pi) :=
    ((continuous_gAux.continuousOn).mul
      (continuousOn_simpleLoopLimitKernel.mono
        (fun u (hu : u ∈ Set.Icc 0 (N * Real.pi)) ↦
          Set.mem_Ici.mpr hu.1))).intervalIntegrable_of_Icc
      hN_nn
  have hdiff_int : IntervalIntegrable
      (fun u ↦ gAux u * (simpleLoopKernel n u - simpleLoopLimitKernel u))
      volume 0 (N * Real.pi) := by
    have heq :
        (fun u ↦ gAux u * (simpleLoopKernel n u - simpleLoopLimitKernel u)) =
          fun u ↦ gAux u * simpleLoopKernel n u - gAux u * simpleLoopLimitKernel u := by
      ext u; ring
    rw [heq]
    exact (hcont_gl.intervalIntegrable 0 (N * Real.pi)).sub hcont_lim
  have hsplit :
      ∫ u in (0 : ℝ)..(N * Real.pi), gAux u * simpleLoopKernel n u =
        (∫ u in (0 : ℝ)..(N * Real.pi), gAux u * simpleLoopLimitKernel u) +
          ∫ u in (0 : ℝ)..(N * Real.pi),
            gAux u * (simpleLoopKernel n u - simpleLoopLimitKernel u) := by
    have hfn :
        (fun u ↦ gAux u * simpleLoopKernel n u) =
          fun u ↦ gAux u * simpleLoopLimitKernel u +
            gAux u * (simpleLoopKernel n u - simpleLoopLimitKernel u) := by
      ext u; ring
    rw [hfn, intervalIntegral.integral_add hcont_lim hdiff_int]
  have hmain_le := integral_gAux_simpleLoopLimitKernel_le hN_nn
  have herr_le :
      ∫ u in (0 : ℝ)..(N * Real.pi), gAux u * (simpleLoopKernel n u - simpleLoopLimitKernel u) ≤
        Real.pi * (2 * Ck / N) := by
    have hmono := intervalIntegral.integral_mono_on hN_nn hdiff_int
      (intervalIntegrable_const :
        IntervalIntegrable (fun _ ↦ 2 * Ck / N ^ 2) volume 0 (N * Real.pi))
      fun u hu ↦ ?_
    · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      refine hmono.trans_eq ?_
      field_simp [hN_pos.ne']
    · have hg_le : gAux u ≤ 2 * (1 + u ^ 2) := by
        have h1 := gAux_le_add_sq hu.1
        nlinarith [sq_nonneg (u - 1)]
      have hker := hCk n hu
      have hden_pos : 0 < N ^ 2 * (1 + u ^ 2) := by positivity
      calc gAux u * (simpleLoopKernel n u - simpleLoopLimitKernel u)
          ≤ (2 * (1 + u ^ 2)) * (Ck / (N ^ 2 * (1 + u ^ 2))) := by
            rcases le_total (simpleLoopKernel n u - simpleLoopLimitKernel u) 0 with hd | hd
            · exact (mul_nonpos_of_nonneg_of_nonpos (gAux_nonneg u) hd).trans (by positivity)
            · exact mul_le_mul hg_le hker hd (by positivity)
        _ = 2 * Ck / N ^ 2 := by
            have h1u_ne : 1 + u ^ 2 ≠ 0 := by positivity
            field_simp [hN_pos.ne', h1u_ne]
  have hdivN : 2 * Ck / N ≤ 2 * Ck / (n : ℝ) :=
    div_le_div_of_nonneg_left (by positivity [hCk_pos]) hn_pos (by dsimp only [N]; linarith)
  rw [hnI1_eq]
  have hcombine :
      ∫ u in (0 : ℝ)..(N * Real.pi), gAux (((n : ℝ) / N) * u) * simpleLoopKernel n u ≤
        Real.pi * k1Exact + Real.pi * (2 * Ck / (n : ℝ)) := by
    calc ∫ u in (0 : ℝ)..(N * Real.pi), gAux (((n : ℝ) / N) * u) * simpleLoopKernel n u
        ≤ ∫ u in (0 : ℝ)..(N * Real.pi), gAux u * simpleLoopKernel n u := hmono1
      _ = (∫ u in (0 : ℝ)..(N * Real.pi), gAux u * simpleLoopLimitKernel u) +
            ∫ u in (0 : ℝ)..(N * Real.pi),
              gAux u * (simpleLoopKernel n u - simpleLoopLimitKernel u) := hsplit
      _ ≤ Real.pi * k1Exact + Real.pi * (2 * Ck / N) := add_le_add hmain_le herr_le
      _ ≤ Real.pi * k1Exact + Real.pi * (2 * Ck / (n : ℝ)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hdivN Real.pi_pos.le) _
  calc Real.pi⁻¹ *
        ∫ u in (0 : ℝ)..(N * Real.pi), gAux (((n : ℝ) / N) * u) * simpleLoopKernel n u
      ≤ Real.pi⁻¹ * (Real.pi * k1Exact + Real.pi * (2 * Ck / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hcombine (inv_nonneg.mpr Real.pi_pos.le)
    _ = k1Exact + 2 * Ck / (n : ℝ) := by field_simp [Real.pi_ne_zero]

/-- Explicit `O(1 / n ^ 2)` upper bound `|rayleighI2 n| ≤ C / n ^ 2` (`\label{eq:laupL2}`)
for `n ≥ 1`. -/
theorem abs_rayleighI2_le :
    ∃ C ≥ 0, ∀ (n : ℕ) [NeZero n], |rayleighI2 n| ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨Ctail, hCtail_pos, hCtail⟩ := simpleLoopKernel_le_const_div_one_add_pow_four
  refine ⟨2 * Ctail, by positivity, fun n _ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let N : ℝ := (n : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hN_nn : 0 ≤ N * Real.pi := by positivity [Real.pi_pos]
  rw [rayleighI2_def, abs_mul, abs_of_pos (inv_pos.mpr (by positivity [Real.pi_pos, hn_pos]))]
  have habs_int :
      |∫ θ in -Real.pi..Real.pi, remSymbol n θ * ‖psiOne n θ‖ ^ 2| ≤
        ∫ θ in -Real.pi..Real.pi, |remSymbol n θ| * ‖psiOne n θ‖ ^ 2 := by
    have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (a := -Real.pi) (b := Real.pi) (f := fun θ ↦ remSymbol n θ * ‖psiOne n θ‖ ^ 2)
      (by linarith [Real.pi_pos])
    refine hle.trans_eq (intervalIntegral.integral_congr fun θ _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖psiOne n θ‖)]
  have hcont_abs : Continuous (fun θ : ℝ ↦ |remSymbol n θ| * ‖psiOne n θ‖ ^ 2) :=
    ((continuous_remSymbol n).abs).mul (((continuous_psiOne n).norm).pow 2)
  have heven : ∀ θ : ℝ,
      |remSymbol n (-θ)| * ‖psiOne n (-θ)‖ ^ 2 = |remSymbol n θ| * ‖psiOne n θ‖ ^ 2 := fun θ ↦ by
    rw [remSymbol_neg, norm_psiOne_neg]
  have hpos_le :
      ∫ θ in (0 : ℝ)..Real.pi, |remSymbol n θ| * ‖psiOne n θ‖ ^ 2 ≤
        ∫ θ in (0 : ℝ)..Real.pi, ((n : ℝ) * θ ^ 2 + θ) * ‖psiOne n θ‖ ^ 2 := by
    have hcont_rhs : Continuous (fun θ : ℝ ↦ ((n : ℝ) * θ ^ 2 + θ) * ‖psiOne n θ‖ ^ 2) := by
      fun_prop
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      (hcont_abs.intervalIntegrable 0 Real.pi)
      (hcont_rhs.intervalIntegrable 0 Real.pi) fun θ hθ ↦ ?_
    have hrem := abs_remSymbol_le n θ
    rw [abs_of_nonneg hθ.1] at hrem
    exact mul_le_mul_of_nonneg_right hrem (sq_nonneg _)
  have hcv := change_var_simpleLoopKernel n (fun θ ↦ (n : ℝ) * θ ^ 2 + θ)
  have hker_bound :
      ∫ u in (0 : ℝ)..(N * Real.pi),
          ((n : ℝ) * (u / N) ^ 2 + u / N) * simpleLoopKernel n u ≤
        (4 * Ctail / N) * ∫ u in (0 : ℝ)..(N * Real.pi), (1 + u ^ 2)⁻¹ := by
    have hcont_lhs : Continuous
        (fun u : ℝ ↦ ((n : ℝ) * (u / N) ^ 2 + u / N) * simpleLoopKernel n u) := by
      have := continuous_simpleLoopKernel n
      fun_prop
    have hcont_rhs : Continuous (fun u : ℝ ↦ (4 * Ctail / N) * (1 + u ^ 2)⁻¹) := by
      refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun u ↦ (by positivity))
    have hmono :
        ∫ u in (0 : ℝ)..(N * Real.pi),
            ((n : ℝ) * (u / N) ^ 2 + u / N) * simpleLoopKernel n u ≤
          ∫ u in (0 : ℝ)..(N * Real.pi), (4 * Ctail / N) * (1 + u ^ 2)⁻¹ :=
      intervalIntegral.integral_mono_on hN_nn
        (hcont_lhs.intervalIntegrable (μ := volume) 0 (N * Real.pi))
        (hcont_rhs.intervalIntegrable (μ := volume) 0 (N * Real.pi)) fun u hu ↦ ?_
    · rw [intervalIntegral.integral_const_mul] at hmono
      exact hmono
    · have hu_nn : 0 ≤ u := hu.1
      have hn_le_N : (n : ℝ) ≤ N := by dsimp only [N]; linarith
      have harg_le : (n : ℝ) * (u / N) ^ 2 + u / N ≤ (u ^ 2 + u) / N := by
        rw [div_pow, ← mul_div_assoc, add_div]
        refine add_le_add ?_ le_rfl
        calc (n : ℝ) * u ^ 2 / N ^ 2 ≤ (N * u ^ 2) / N ^ 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn_le_N (sq_nonneg u))
                (sq_nonneg N)
          _ = u ^ 2 / N := by field_simp [hN_pos.ne']
      have hpoly : (u ^ 2 + u) * (1 + u ^ 2) ≤ 4 * (1 + u ^ 4) := by
        have h1 : u ≤ 1 + u ^ 4 := by
          rcases le_or_gt u 1 with h | h
          · linarith [pow_nonneg hu_nn 4]
          · have h_le : u ≤ u ^ 4 := le_self_pow₀ h.le (by norm_num)
            linarith
        have h2 : u ^ 2 ≤ 1 + u ^ 4 := by nlinarith [sq_nonneg (u ^ 2 - 1)]
        have h3 : u ^ 3 ≤ 1 + u ^ 4 := by
          rcases le_or_gt u 1 with h | h
          · have : u ^ 3 ≤ 1 := pow_le_one₀ hu_nn h
            linarith [pow_nonneg hu_nn 4]
          · have h_le : u ^ 3 ≤ u ^ 4 := pow_le_pow_right₀ h.le (by norm_num : 3 ≤ 4)
            linarith
        have h4 : u ^ 4 ≤ 1 + u ^ 4 := by linarith
        nlinarith
      have hker := hCtail n hu
      have hden1 : 0 < 1 + u ^ 4 := by positivity
      have hden2 : 0 < 1 + u ^ 2 := by positivity
      calc ((n : ℝ) * (u / N) ^ 2 + u / N) * simpleLoopKernel n u
          ≤ ((u ^ 2 + u) / N) * (Ctail / (1 + u ^ 4)) :=
            mul_le_mul harg_le hker (simpleLoopKernel_nonneg n u) (by positivity)
        _ = (Ctail / N) * ((u ^ 2 + u) / (1 + u ^ 4)) := by ring
        _ ≤ (Ctail / N) * (4 * (1 + u ^ 2)⁻¹) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity [hCtail_pos])
            rw [div_le_iff₀ hden1]
            calc u ^ 2 + u = ((u ^ 2 + u) * (1 + u ^ 2)) * (1 + u ^ 2)⁻¹ := by
                  rw [mul_assoc, mul_inv_cancel₀ hden2.ne', mul_one]
              _ ≤ (4 * (1 + u ^ 4)) * (1 + u ^ 2)⁻¹ :=
                  mul_le_mul_of_nonneg_right hpoly (by positivity)
              _ = 4 * (1 + u ^ 2)⁻¹ * (1 + u ^ 4) := by ring
        _ = (4 * Ctail / N) * (1 + u ^ 2)⁻¹ := by ring
  have hinv_int_le : ∫ u in (0 : ℝ)..(N * Real.pi), (1 + u ^ 2)⁻¹ ≤ Real.pi / 2 := by
    have hIoi_eq : ∫ u in Set.Ioi (0 : ℝ), (1 + u ^ 2)⁻¹ = Real.pi / 2 := by
      rw [integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
    rw [← hIoi_eq, intervalIntegral.integral_of_le hN_nn]
    refine MeasureTheory.setIntegral_mono_set integrable_inv_one_add_sq.integrableOn ?_ ?_
    · exact ae_of_all _ fun u ↦ inv_nonneg.mpr (by positivity)
    · exact Filter.Eventually.of_forall fun u hu ↦ Set.mem_Ioi.mpr hu.1
  have hn_le_N : (n : ℝ) ≤ N := by dsimp only [N]; linarith
  calc (2 * Real.pi * (n : ℝ))⁻¹ *
        |∫ θ in -Real.pi..Real.pi, remSymbol n θ * ‖psiOne n θ‖ ^ 2|
      ≤ (2 * Real.pi * (n : ℝ))⁻¹ *
          ∫ θ in -Real.pi..Real.pi, |remSymbol n θ| * ‖psiOne n θ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left habs_int (by positivity [Real.pi_pos])
    _ = (Real.pi * (n : ℝ))⁻¹ *
          ∫ θ in (0 : ℝ)..Real.pi, |remSymbol n θ| * ‖psiOne n θ‖ ^ 2 := by
        rw [integral_even_neg_pi_pi hcont_abs heven]
        field_simp [Real.pi_ne_zero, hn_pos.ne']
    _ ≤ (Real.pi * (n : ℝ))⁻¹ *
          ∫ θ in (0 : ℝ)..Real.pi, ((n : ℝ) * θ ^ 2 + θ) * ‖psiOne n θ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hpos_le (by positivity [Real.pi_pos])
    _ = (Real.pi * (n : ℝ))⁻¹ *
          ∫ u in (0 : ℝ)..(N * Real.pi),
            ((n : ℝ) * (u / N) ^ 2 + u / N) * simpleLoopKernel n u := by rw [hcv]
    _ ≤ (Real.pi * (n : ℝ))⁻¹ * ((4 * Ctail / N) * (Real.pi / 2)) :=
        mul_le_mul_of_nonneg_left
          (hker_bound.trans (mul_le_mul_of_nonneg_left hinv_int_le (by positivity [hCtail_pos])))
          (by positivity [Real.pi_pos])
    _ = (2 * Ctail) / ((n : ℝ) * N) := by
        field_simp [Real.pi_ne_zero, hn_pos.ne', hN_pos.ne']
        norm_num
    _ ≤ (2 * Ctail) / (n : ℝ) ^ 2 := by
        refine div_le_div_of_nonneg_left (by positivity [hCtail_pos]) (sq_pos_of_pos hn_pos) ?_
        calc (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) := sq _
          _ ≤ (n : ℝ) * N := mul_le_mul_of_nonneg_left hn_le_N hn_pos.le

/-- Corollary: `|(n : ℝ) * rayleighI2 n| ≤ C / n` for all `n ≥ 1`. -/
theorem abs_nat_mul_I2_le :
    ∃ C ≥ 0, ∀ (n : ℕ) [NeZero n], |(n : ℝ) * rayleighI2 n| ≤ C / (n : ℝ) := by
  obtain ⟨C, hC_nn, hC⟩ := abs_rayleighI2_le
  refine ⟨C, hC_nn, fun n _ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [abs_mul, abs_of_pos hn_pos]
  calc (n : ℝ) * |rayleighI2 n| ≤ (n : ℝ) * (C / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (hC n) hn_pos.le
    _ = C / (n : ℝ) := by field_simp [hn_pos.ne']

/-- Asymptotic decay `I₂(n) = O(1 / n ^ 2)` (`\label{eq:laupL2}`). -/
theorem i2_isBigO :
    rayleighI2 =O[Filter.atTop] fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ := by
  obtain ⟨C, _, hC⟩ := abs_rayleighI2_le
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnz : NeZero n := NeZero.mk (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hn_pos)),
    ← div_eq_mul_inv]
  exact hC n

/-- Non-asymptotic upper bound with exact Parseval constant `k1Exact`:
`n * λ_min(A_n) ≤ k1Exact + C / n` for every `n ≥ 1`. -/
theorem nat_mul_minEigenvalue_anMatrix_le_exact :
    ∃ C ≥ 0, ∀ (n : ℕ) [NeZero n],
      (n : ℝ) * (isHermitian_anMatrix n).minEigenvalue ≤ k1Exact + C / (n : ℝ) := by
  obtain ⟨C₁, hC₁, hI1⟩ := nat_mul_I1_le
  obtain ⟨C₂, hC₂, hI2⟩ := abs_nat_mul_I2_le
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun n _ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hray := mul_le_mul_of_nonneg_left (minEigenvalue_anMatrix_le_I1_add_I2 n) hn_pos.le
  have h2 := (le_abs_self ((n : ℝ) * rayleighI2 n)).trans (hI2 n)
  rw [mul_add] at hray
  have hsum : (n : ℝ) * rayleighI1 n + (n : ℝ) * rayleighI2 n ≤
      (k1Exact + C₁ / (n : ℝ)) + C₂ / (n : ℝ) := add_le_add (hI1 n) h2
  have hcomb : (k1Exact + C₁ / (n : ℝ)) + C₂ / (n : ℝ) = k1Exact + (C₁ + C₂) / (n : ℝ) := by
    ring
  linarith [hray, hsum, hcomb]

/-- Main upper bound (`\label{th:UBound}`): there exists `C ≥ 0` such that
`n * λ_min(A_n) ≤ k1 + C / n` for every `n ≥ 1`. -/
theorem th_ubound :
    ∃ C ≥ 0, ∀ (n : ℕ) [NeZero n],
      (n : ℝ) * (isHermitian_anMatrix n).minEigenvalue ≤ k1 + C / (n : ℝ) := by
  obtain ⟨C, hC, h⟩ := nat_mul_minEigenvalue_anMatrix_le_exact
  exact ⟨C, hC, fun n _ ↦ (h n).trans (add_le_add_left k1Exact_lt_k1.le _)⟩

/-- Asymptotic `O(1 / n)` upper bound (`\label{th:UBound}`) formulated with `Asymptotics.IsBigO`
using `k1`. -/
theorem th_ubound_isBigO :
    ∃ r : ℕ → ℝ, (r =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ)⁻¹) ∧
      ∀ (n : ℕ) [NeZero n], (n : ℝ) * (isHermitian_anMatrix n).minEigenvalue ≤ k1 + r n := by
  obtain ⟨C, hC, h⟩ := th_ubound
  refine ⟨fun n : ℕ ↦ C / (n : ℝ), ?_, h⟩
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hC hn_pos.le),
    abs_of_pos (inv_pos.mpr hn_pos), div_eq_mul_inv]

/-- Asymptotic `O(1 / n)` upper bound formulated with `Asymptotics.IsBigO` using `k1Exact`. -/
theorem th_ubound_exact_isBigO :
    ∃ r : ℕ → ℝ, (r =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ)⁻¹) ∧
      ∀ (n : ℕ) [NeZero n],
        (n : ℝ) * (isHermitian_anMatrix n).minEigenvalue ≤ k1Exact + r n := by
  obtain ⟨C, hC, h⟩ := nat_mul_minEigenvalue_anMatrix_le_exact
  refine ⟨fun n : ℕ ↦ C / (n : ℝ), ?_, h⟩
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hC hn_pos.le),
    abs_of_pos (inv_pos.mpr hn_pos), div_eq_mul_inv]

end RayleighUpperBound

end Papers.arxiv_2112_02681
