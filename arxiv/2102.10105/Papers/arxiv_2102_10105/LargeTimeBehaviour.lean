module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Abadias, Edgardo Alvarez, Stiven
   Diaz, "Subordination principle, Wright functions and large-time behaviour for the discrete in
   time fractional diffusion equation", arXiv:2102.10105, https://arxiv.org/abs/2102.10105.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2102_10105.AsymptoticDecay
public import Papers.arxiv_2102_10105.MomentDecomposition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import Papers.arxiv_2102_10105.FracHeatEquation

/-!
# Large-Time Asymptotic Behaviour of Fractional Discrete-in-Time Diffusion Solutions

This module formalizes Section 6.2 Theorem 6.5 (`\label{Theorem5.1}`, items `(i)` and `(ii)`) of
Abadias, Alvarez, and Díaz (`arXiv:2102.10105`, `main.tex`, lines
1373–1436) on a finite-dimensional real inner product space `E`, together with joint non-vacuity
witnesses on `EuclideanSpace ℝ (Fin 1)`, `EuclideanSpace ℝ (Fin 2)`, and
`EuclideanSpace ℝ (Fin 3)`, proved under standard Lean axioms.

## Main Results

* `Papers.«arxiv-2102.10105».exists_eLpNorm_fracHeatSol_sub_mass_le_of_first_moment`:
  **Theorem 6.5(ii)** (`\label{Theorem5.1}`, `main.tex:1404`) quantitative `L^p(E)` convergence
  rate `‖u(n h) - (∫ f) G^α_{n,h}‖_p ≤ C (n h)^{-α N / 2 * (1 - 1/p) - α/2} ‖‖·‖ |f|‖_1` when
  `f` has finite first moment.
* `Papers.«arxiv-2102.10105».tendsto_rpow_mul_eLpNorm_fracHeatSol_sub_mass` and
  `Papers.«arxiv-2102.10105».tendsto_rpow_mul_eLpNorm_toReal_fracHeatSol_sub_mass`:
  **Theorem 6.5(i)** (`\label{Theorem5.1}`, `main.tex:1400`) large-time asymptotic convergence
  `(n h)^{α N / 2 * (1 - 1/p)} ‖u(n h) - (∫ f) G^α_{n,h}‖_p → 0` as `n → ∞` for general
  `f ∈ L^1(E)`.
* `Papers.«arxiv-2102.10105».joint_nonvacuity_fracHeat_dim_one`,
  `Papers.«arxiv-2102.10105».joint_nonvacuity_fracHeat_dim_two`, and
  `Papers.«arxiv-2102.10105».joint_nonvacuity_fracHeat_dim_three`: simultaneous non-vacuity
  witnesses inhabiting Theorems 5.1, 6.2, and 6.5 on `ℝ¹`, `ℝ²`, and `ℝ³`.
-/

public section

namespace Papers.arxiv_2102_10105

open Filter InnerProductSpace MeasureTheory Real Set Topology
open scoped RealInnerProductSpace Convolution ContDiff ENNReal NNReal

section LargeTimeBehaviour

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma ae_pos_prod_Ioi :
    ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod
      (volume.restrict (Set.Ioi (0 : ℝ)))), 0 < q.1 ∧ 0 < q.2 :=
  let μ₀ := volume.restrict (Set.Ioi (0 : ℝ))
  ((Measure.quasiMeasurePreserving_fst (μ := μ₀) (ν := μ₀)).ae
    (ae_restrict_mem measurableSet_Ioi)).and
    ((Measure.quasiMeasurePreserving_snd (μ := μ₀) (ν := μ₀)).ae
      (ae_restrict_mem measurableSet_Ioi))

private lemma ae_ne_zero_of_finrank_ne_zero (hN : Module.finrank ℝ E ≠ 0) :
    ∀ᵐ x : E ∂volume, x ≠ 0 := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero hN)
  rw [ae_iff, show {x : E | ¬ x ≠ 0} = {(0 : E)} by ext x; simp]
  exact measure_singleton (0 : E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma fderiv_heatKernel_eq {t : ℝ} (ht : t ≠ 0) (x : E) :
    fderiv ℝ (TauCeti.heatKernel t : E → ℝ) x =
      (-(2 * t)⁻¹ * TauCeti.heatKernel t x) • innerSL ℝ x := by
  have h1 : HasFDerivAt (fun y : E => -‖y‖ ^ 2 / (4 * t))
      ((-(4 * t)⁻¹ * 2) • innerSL ℝ x) x := by
    refine (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg.const_mul
      (4 * t)⁻¹).congr_of_eventuallyEq ?_).congr_fderiv ?_
    · exact Filter.Eventually.of_forall fun y => by simp only [Pi.neg_apply]; ring
    · ext v
      simp [smul_eq_mul]
      ring
  have h2 : HasFDerivAt (TauCeti.heatKernel t : E → ℝ)
      (((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / (4 * t)) * (-(4 * t)⁻¹ * 2)) • innerSL ℝ x) x := by
    have hd := (h1.exp).const_mul ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2))
    simp_rw [← TauCeti.heatKernel_apply] at hd
    refine hd.congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
    ring
  rw [h2.fderiv, ← TauCeti.heatKernel_apply]
  congr 1
  field_simp
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma gamma_sub_mass_bounds {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp_dim : (Module.finrank ℝ E ≤ 1 ∧ p ≠ ⊤) ∨
      (1 < Module.finrank ℝ E ∧ p ≠ ⊤ ∧
        p.toReal < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1))) :
    0 ≤ (Module.finrank ℝ E : ℝ) / 2 * (1 - 1 / p.toReal) + 1 / 2 ∧
      (Module.finrank ℝ E : ℝ) / 2 * (1 - 1 / p.toReal) + 1 / 2 < 1 := by
  set N : ℕ := Module.finrank ℝ E
  have hpt : p ≠ ⊤ := by rcases hp_dim with ⟨_, h⟩ | ⟨_, h, _⟩ <;> exact h
  have hp_real : 1 ≤ p.toReal := by exact_mod_cast ENNReal.toReal_mono hpt hp1
  have hp_pos : 0 < p.toReal := by linarith
  have hdiv_le : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp_real hp_pos.le
  have hsub_nn : 0 ≤ 1 - 1 / p.toReal := by linarith
  refine ⟨by positivity, ?_⟩
  rcases hp_dim with ⟨hN1, _⟩ | ⟨hN1, _, hp_lt⟩
  · have hNr : (N : ℝ) ≤ 1 := by exact_mod_cast hN1
    have hdiv_pos : 0 < 1 / p.toReal := div_pos zero_lt_one hp_pos
    have hsub_lt : 1 - 1 / p.toReal < 1 := by linarith
    have hprod : (N : ℝ) / 2 * (1 - 1 / p.toReal) < 1 / 2 := by
      calc (N : ℝ) / 2 * (1 - 1 / p.toReal) ≤ (1 / 2) * (1 - 1 / p.toReal) :=
            mul_le_mul_of_nonneg_right (by linarith) hsub_nn
        _ < (1 / 2) * 1 := by linarith
        _ = 1 / 2 := mul_one _
    linarith
  · have hN_gt : (1 : ℝ) < N := by exact_mod_cast hN1
    have hNm1 : 0 < (N : ℝ) - 1 := by linarith
    have hN_pos : (0 : ℝ) < N := by linarith
    have hinv : ((N : ℝ) - 1) / (N : ℝ) < 1 / p.toReal := by
      rw [div_lt_div_iff₀ hN_pos hp_pos, one_mul]
      linarith [(lt_div_iff₀ hNm1).mp hp_lt]
    have hid : ((N : ℝ) - 1) / (N : ℝ) = 1 - 1 / (N : ℝ) := by field_simp
    have hsub_lt : 1 - 1 / p.toReal < 1 / (N : ℝ) := by linarith
    have hprod : (N : ℝ) / 2 * (1 - 1 / p.toReal) < 1 / 2 := by
      calc (N : ℝ) / 2 * (1 - 1 / p.toReal) < (N : ℝ) / 2 * (1 / (N : ℝ)) :=
            mul_lt_mul_of_pos_left hsub_lt (by positivity)
        _ = 1 / 2 := by field_simp
    linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hp_dim_to_fundamentalSol {p : ℝ≥0∞}
    (hp_dim : (Module.finrank ℝ E ≤ 1 ∧ p ≠ ⊤) ∨
      (1 < Module.finrank ℝ E ∧ p ≠ ⊤ ∧
        p.toReal < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1))) :
    (Module.finrank ℝ E ≤ 1) ∨ (Module.finrank ℝ E = 2 ∧ p ≠ ⊤) ∨
      (2 < Module.finrank ℝ E ∧ p ≠ ⊤ ∧
        p.toReal < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) := by
  rcases hp_dim with ⟨hN1, _⟩ | ⟨hN1, hpt, hp_lt⟩
  · exact Or.inl hN1
  · by_cases hN2 : Module.finrank ℝ E = 2
    · exact Or.inr (Or.inl ⟨hN2, hpt⟩)
    · have hN_gt2 : 2 < Module.finrank ℝ E := by omega
      have hNr : (2 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hN_gt2
      have hNm1 : 0 < (Module.finrank ℝ E : ℝ) - 1 := by linarith
      have hNm2 : 0 < (Module.finrank ℝ E : ℝ) - 2 := by linarith
      have hdiv_le : (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1) ≤
          (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2) :=
        div_le_div_of_nonneg_left (by positivity) hNm2 (by linarith)
      exact Or.inr (Or.inr ⟨hN_gt2, hpt, hp_lt.trans_le hdiv_le⟩)

private noncomputable def subWeight (h α : ℝ) (n : ℕ) (q : ℝ × ℝ) : ℝ :=
  (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
    (Real.exp (-q.1 / h) * q.1 ^ (n - 1) * Real.scaledWright α (1 - α) q.1 q.2)

private noncomputable def subWeightIte (h α : ℝ) (n : ℕ) (q : ℝ × ℝ) : ℝ :=
  (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
    (Real.exp (-q.1 / h) * q.1 ^ (n - 1) *
      (if 0 < q.1 then Real.scaledWright α (1 - α) q.1 q.2 else 0))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma subWeight_nonneg {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) {q : ℝ × ℝ} (hq1 : 0 < q.1) (hq2 : 0 < q.2) :
    0 ≤ subWeight h α n q := by
  dsimp only [subWeight]
  have hpre_nn : 0 ≤ (h ^ n * Real.Gamma (n : ℝ))⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (pow_nonneg hh.le n)
      (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn))).le)
  exact mul_nonneg hpre_nn (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hq1.le _))
    (Real.scaledWright_nonneg hα0 hα1 (sub_nonneg.mpr hα1.le) hq1 hq2.le))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma measurable_subWeightIte (h : ℝ) {α : ℝ} (hα1 : α < 1) (n : ℕ) :
    Measurable (subWeightIte h α n) :=
  measurable_const.mul (((Real.measurable_exp.comp (measurable_fst.neg.div_const h)).mul
    (measurable_fst.pow_const (n - 1))).mul (measurable_ite_scaledWright hα1 (1 - α)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma subWeight_eq_subWeightIte {h α : ℝ} {n : ℕ} {q : ℝ × ℝ} (hq1 : 0 < q.1) :
    subWeight h α n q = subWeightIte h α n q := by
  simp [subWeight, subWeightIte, hq1]

omit [FiniteDimensional ℝ E] in
private lemma measurable_fderiv_heatKernel_enorm_formula {X : Type*} [MeasurableSpace X]
    {t : X → ℝ} (ht : Measurable t) {z : X → E} (hz : Measurable z) :
    Measurable fun a : X =>
      ‖(-(2 * t a)⁻¹ * TauCeti.heatKernel (t a) (z a)) • innerSL ℝ (z a)‖ₑ := by
  have hhk : Measurable fun a : X => TauCeti.heatKernel (t a) (z a) := by
    simp_rw [TauCeti.heatKernel_apply]
    exact ((measurable_const.mul ht).pow_const _).mul
      (Real.measurable_exp.comp (((hz.norm.pow_const 2).neg).div (measurable_const.mul ht)))
  exact ((((ht.const_mul 2).inv.neg).mul hhk).smul
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.measurable.comp hz)).eNorm

private lemma ae_fundamentalSol_conv_eq_integral_heatKernel_conv
    {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1) (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹))
    {n : ℕ} (hn : 1 ≤ n) (hN0 : Module.finrank ℝ E ≠ 0)
    {f : E → ℝ} (hf : Integrable f volume) :
    let ν : Measure (ℝ × ℝ) :=
      (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))
    ∀ᵐ x : E ∂volume,
      Integrable (fun q : ℝ × ℝ => subWeight h α n q * (TauCeti.heatKernel q.2 ⋆ f) x) ν ∧
      (fundamentalSol h α n ⋆ f) x =
        ∫ q : ℝ × ℝ, subWeight h α n q * (TauCeti.heatKernel q.2 ⋆ f) x ∂ν := by
  dsimp only
  set ν : Measure (ℝ × ℝ) :=
    (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))
  obtain ⟨_, _, hW0⟩ := exists_integral_scaledWright_mul_rpow_le hα0 hα1 le_rfl zero_lt_one
  obtain ⟨hw0_int, _⟩ := hW0 hh hn
  have hw_int : Integrable (subWeight h α n) ν := by
    change Integrable (fun q : ℝ × ℝ => subWeight h α n q) ν
    dsimp only [subWeight]
    simpa only [neg_zero, Real.rpow_zero, mul_one] using
      hw0_int.const_mul (h ^ n * Real.Gamma (n : ℝ))⁻¹
  let T : ((ℝ × ℝ) × E) × E → ℝ := fun z =>
    subWeight h α n z.1.1 * TauCeti.heatKernel z.1.1.2 (z.2 - z.1.2) * f z.1.2
  have hhk_meas : Measurable (fun z : ((ℝ × ℝ) × E) × E =>
      TauCeti.heatKernel z.1.1.2 (z.2 - z.1.2)) := by
    simp_rw [TauCeti.heatKernel_apply]
    exact ((measurable_const.mul measurable_fst.fst.snd).pow_const _).mul
      (Real.measurable_exp.comp
        (((measurable_snd.sub measurable_fst.snd).norm.pow_const 2).neg.div
          (measurable_const.mul measurable_fst.fst.snd)))
  have hT_meas : AEStronglyMeasurable T ((ν.prod volume).prod volume) := by
    have hT0_meas : AEStronglyMeasurable (fun z : ((ℝ × ℝ) × E) × E =>
        subWeightIte h α n z.1.1 * TauCeti.heatKernel z.1.1.2 (z.2 - z.1.2) * f z.1.2)
        ((ν.prod volume).prod volume) :=
      ((((measurable_subWeightIte h hα1 n).comp measurable_fst.fst).aestronglyMeasurable).mul
        hhk_meas.aestronglyMeasurable).mul hf.aestronglyMeasurable.comp_snd.comp_fst
    refine hT0_meas.congr ?_
    have hae_z : ∀ᵐ z : ((ℝ × ℝ) × E) × E ∂((ν.prod volume).prod volume), 0 < z.1.1.1 :=
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst).ae
        (ae_pos_prod_Ioi.mono fun _ hq => hq.1)
    filter_upwards [hae_z] with z hz
    simp only [T, subWeight_eq_subWeightIte hz]
  have hae_prod : ∀ᵐ p : (ℝ × ℝ) × E ∂(ν.prod volume), 0 < p.1.1 ∧ 0 < p.1.2 :=
    Measure.quasiMeasurePreserving_fst.ae ae_pos_prod_Ioi
  have hT_int : Integrable T ((ν.prod volume).prod volume) := by
    rw [integrable_prod_iff hT_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [hae_prod] with p ⟨_, hp2⟩
      have heq : (fun x : E => T (p, x)) =
          fun x : E => (subWeight h α n p.1 * f p.2) * TauCeti.heatKernel p.1.2 (x - p.2) := by
        ext x; dsimp only [T]; ring
      rw [heq]
      exact ((TauCeti.integrable_heatKernel hp2).comp_sub_right p.2).const_mul _
    · have hdom : Integrable (fun p : (ℝ × ℝ) × E => subWeight h α n p.1 * ‖f p.2‖)
          (ν.prod volume) :=
        hw_int.mul_prod hf.norm
      refine hdom.congr ?_
      filter_upwards [hae_prod] with p ⟨hp1, hp2⟩
      have hwnn : 0 ≤ subWeight h α n p.1 := subWeight_nonneg hh hα0 hα1 hn hp1 hp2
      have hpt : (fun x : E => ‖T (p, x)‖) =
          fun x : E => (subWeight h α n p.1 * ‖f p.2‖) * TauCeti.heatKernel p.1.2 (x - p.2) := by
        ext x
        dsimp only [T]
        rw [norm_mul, norm_mul, Real.norm_of_nonneg hwnn,
          Real.norm_of_nonneg (TauCeti.heatKernel_pos hp2 _).le]
        ring
      rw [hpt, integral_const_mul, integral_sub_right_eq_self (TauCeti.heatKernel p.1.2) p.2,
        TauCeti.integral_heatKernel hp2, mul_one]
  filter_upwards [hT_int.prod_left_ae, ae_ne_zero_of_finrank_ne_zero hN0] with x hx_int hx0
  have hconv_eq : ∀ q : ℝ × ℝ,
      (∫ y : E, T ((q, y), x)) = subWeight h α n q * (TauCeti.heatKernel q.2 ⋆ f) x := fun q => by
    have hpt : (fun y : E => T ((q, y), x)) =
        fun y : E => subWeight h α n q * (TauCeti.heatKernel q.2 (x - y) * f y) := by
      ext y; dsimp only [T]; ring
    rw [hpt, integral_const_mul]
    congr 1
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_sub_left_eq_self (fun y => TauCeti.heatKernel q.2 y * f (x - y)) volume x]
    congr 1; ext y; rw [sub_sub_cancel]
  refine ⟨by simpa only [hconv_eq] using hx_int.integral_prod_left, ?_⟩
  have hL : (∫ p : (ℝ × ℝ) × E, T (p, x) ∂(ν.prod volume)) =
      ∫ q : ℝ × ℝ, subWeight h α n q * (TauCeti.heatKernel q.2 ⋆ f) x ∂ν := by
    rw [integral_prod _ hx_int]
    simp_rw [hconv_eq]
  have hae_sub : ∀ᵐ y : E ∂volume, x - y ≠ 0 := by
    have : Nontrivial E := Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero hN0)
    rw [ae_iff, show {y : E | ¬ x - y ≠ 0} = {x} by ext y; simp [sub_eq_zero, eq_comm]]
    exact measure_singleton x
  have hinner_y : (fun y : E => ∫ q : ℝ × ℝ, T ((q, y), x) ∂ν) =ᵐ[volume]
      fun y : E => fundamentalSol h α n (x - y) * f y := by
    filter_upwards [hae_sub] with y hy
    have hpt : (fun q : ℝ × ℝ => T ((q, y), x)) =
        fun q : ℝ × ℝ => (subWeight h α n q * TauCeti.heatKernel q.2 (x - y)) * f y := by
      ext q; dsimp only [T]
    rw [hpt, integral_mul_const]
    congr 1
    have hint_L := integrable_scaledWright_prod_heatKernel hh hα0 hα1 hn hy
    rw [fundamentalSol_eq_integral_scaledWright_mul_heatKernel_symm hh hα0 hα1 hh2 hn hy,
      ← integral_prod _ hint_L, ← integral_const_mul]
    congr 1; ext q; dsimp only [subWeight]; ring
  have hR : (∫ p : (ℝ × ℝ) × E, T (p, x) ∂(ν.prod volume)) = (fundamentalSol h α n ⋆ f) x := by
    rw [integral_prod_symm _ hx_int, integral_congr_ae hinner_y]
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_sub_left_eq_self (fun y => fundamentalSol h α n y * f (x - y)) volume x]
    congr 1; ext y; rw [sub_sub_cancel]
  exact hR.symm.trans hL

private lemma ae_enorm_fracHeatSol_sub_mass_le
    {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1) (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹))
    {n : ℕ} (hn : 1 ≤ n) (hN0 : Module.finrank ℝ E ≠ 0)
    {f : E → ℝ} (hf : Integrable f volume) (hxf : Integrable (fun x : E => ‖x‖ * ‖f x‖) volume) :
    let ν : Measure (ℝ × ℝ) :=
      (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))
    ∀ᵐ x : E ∂volume,
      ‖fracHeatSol h α f n x - (∫ y : E, f y) * fundamentalSol h α n x‖ₑ ≤
        ∫⁻ p : (ℝ × ℝ) × E,
          ENNReal.ofReal (subWeight h α n p.1) *
            ‖fderiv ℝ (TauCeti.heatKernel p.1.2 : E → ℝ) (x - p.2)‖ₑ *
            ‖momentFlux f p.2‖ₑ ∂(ν.prod volume) := by
  dsimp only
  set ν : Measure (ℝ × ℝ) :=
    (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))
  have hconv := ae_fundamentalSol_conv_eq_integral_heatKernel_conv hh hα0 hα1 hh2 hn hN0 hf
  have hflux_meas : AEStronglyMeasurable (momentFlux f) volume :=
    (integrable_momentFlux hf hxf).aestronglyMeasurable
  filter_upwards [hconv, ae_ne_zero_of_finrank_ne_zero hN0] with x ⟨hint_conv, hconv_x⟩ hx0
  have hint_ker : Integrable (fun q : ℝ × ℝ =>
      subWeight h α n q * ((∫ y : E, f y) * TauCeti.heatKernel q.2 x)) ν := by
    have hint_L := integrable_scaledWright_prod_heatKernel hh hα0 hα1 hn hx0
    have heq : (fun q : ℝ × ℝ =>
        subWeight h α n q * ((∫ y : E, f y) * TauCeti.heatKernel q.2 x)) =
        fun q => ((h ^ n * Real.Gamma (n : ℝ))⁻¹ * ∫ y : E, f y) *
          (Real.exp (-q.1 / h) * q.1 ^ (n - 1) * Real.scaledWright α (1 - α) q.1 q.2 *
            TauCeti.heatKernel q.2 x) := by
      ext q; dsimp only [subWeight]; ring
    rw [heq]
    exact hint_L.const_mul _
  have hmass_x : (∫ y : E, f y) * fundamentalSol h α n x =
      ∫ q : ℝ × ℝ, subWeight h α n q * ((∫ y : E, f y) * TauCeti.heatKernel q.2 x) ∂ν := by
    have hint_L := integrable_scaledWright_prod_heatKernel hh hα0 hα1 hn hx0
    rw [fundamentalSol_eq_integral_scaledWright_mul_heatKernel_symm hh hα0 hα1 hh2 hn hx0,
      ← integral_prod _ hint_L, ← mul_assoc, ← integral_const_mul]
    congr 1; ext q; dsimp only [subWeight]; ring
  have hdiff_eq : fracHeatSol h α f n x - (∫ y : E, f y) * fundamentalSol h α n x =
      ∫ q : ℝ × ℝ, subWeight h α n q *
        ((TauCeti.heatKernel q.2 ⋆ f) x - (∫ y : E, f y) * TauCeti.heatKernel q.2 x) ∂ν := by
    rw [fracHeatSol_of_one_le h α f hn, hconv_x, hmass_x, ← integral_sub hint_conv hint_ker]
    congr 1; ext q; ring
  rw [hdiff_eq]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hq_le : (fun q : ℝ × ℝ => ‖subWeight h α n q *
      ((TauCeti.heatKernel q.2 ⋆ f) x - (∫ y : E, f y) * TauCeti.heatKernel q.2 x)‖ₑ) ≤ᵐ[ν]
      fun q : ℝ × ℝ => ∫⁻ y : E,
        ENNReal.ofReal (subWeight h α n q) *
          ‖fderiv ℝ (TauCeti.heatKernel q.2 : E → ℝ) (x - y)‖ₑ *
          ‖momentFlux f y‖ₑ ∂volume := by
    filter_upwards [ae_pos_prod_Ioi] with q ⟨hq1, hq2⟩
    have hwnn : 0 ≤ subWeight h α n q := subWeight_nonneg hh hα0 hα1 hn hq1 hq2
    rw [heatKernel_convolution_sub_mass_eq hf hxf hq2 x, eNorm_mul, Real.eNorm_eq_ofReal hwnn]
    refine (mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.le_opNorm _ _)
  have hFx_meas : AEMeasurable (fun p : (ℝ × ℝ) × E =>
      ENNReal.ofReal (subWeight h α n p.1) *
        ‖fderiv ℝ (TauCeti.heatKernel p.1.2 : E → ℝ) (x - p.2)‖ₑ *
        ‖momentFlux f p.2‖ₑ) (ν.prod volume) := by
    have hfd_meas := measurable_fderiv_heatKernel_enorm_formula
      (t := fun p : (ℝ × ℝ) × E => p.1.2) measurable_fst.snd
      (z := fun p : (ℝ × ℝ) × E => x - p.2) (measurable_const.sub measurable_snd)
    have hm : AEMeasurable (fun p : (ℝ × ℝ) × E =>
        ENNReal.ofReal (subWeightIte h α n p.1) *
          ‖(-(2 * p.1.2)⁻¹ * TauCeti.heatKernel p.1.2 (x - p.2)) •
            innerSL ℝ (x - p.2)‖ₑ *
          ‖momentFlux f p.2‖ₑ) (ν.prod volume) :=
      ((((measurable_subWeightIte h hα1 n).comp measurable_fst).ennreal_ofReal).aemeasurable.mul
        hfd_meas.aemeasurable).mul hflux_meas.comp_snd.eNorm
    refine hm.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_pos_prod_Ioi] with p ⟨hp1, hp2⟩
    simp only [subWeight_eq_subWeightIte hp1, fderiv_heatKernel_eq hp2.ne']
  calc ∫⁻ q : ℝ × ℝ, ‖subWeight h α n q *
        ((TauCeti.heatKernel q.2 ⋆ f) x - (∫ y : E, f y) * TauCeti.heatKernel q.2 x)‖ₑ ∂ν
      ≤ ∫⁻ q : ℝ × ℝ, ∫⁻ y : E,
          ENNReal.ofReal (subWeight h α n q) *
            ‖fderiv ℝ (TauCeti.heatKernel q.2 : E → ℝ) (x - y)‖ₑ *
            ‖momentFlux f y‖ₑ ∂volume ∂ν := lintegral_mono_ae hq_le
    _ = ∫⁻ p : (ℝ × ℝ) × E,
          ENNReal.ofReal (subWeight h α n p.1) *
            ‖fderiv ℝ (TauCeti.heatKernel p.1.2 : E → ℝ) (x - p.2)‖ₑ *
            ‖momentFlux f p.2‖ₑ ∂(ν.prod volume) :=
        (lintegral_prod _ hFx_meas).symm

/-- **Theorem 6.5(ii)** (`\label{Theorem5.1}`, `main.tex:1404`): quantitative `L^p(E)` decay of
`u(n h) - (∫ f) G^α_{n,h}` when `f ∈ L^1(E)` has finite first moment `‖·‖ |f| ∈ L^1(E)`, for
`1 ≤ p < ∞` if `N ≤ 1` and `1 ≤ p < N / (N - 1)` if `N > 1`. -/
theorem exists_eLpNorm_fracHeatSol_sub_mass_le_of_first_moment
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp_dim : (Module.finrank ℝ E ≤ 1 ∧ p ≠ ⊤) ∨
      (1 < Module.finrank ℝ E ∧ p ≠ ⊤ ∧
        p.toReal < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1))) :
    ∃ C > 0, ∀ {h : ℝ}, 0 < h → h < (2 : ℝ) ^ ((1 - α)⁻¹) → ∀ {n : ℕ}, 1 ≤ n →
      ∀ {f : E → ℝ}, Integrable f volume → Integrable (fun x : E => ‖x‖ * ‖f x‖) volume →
        eLpNorm (fracHeatSol h α f n - (∫ y : E, f y) • (fundamentalSol h α n : E → ℝ))
            p volume ≤
          ENNReal.ofReal (C * ((n : ℝ) * h) ^
            (-α * (Module.finrank ℝ E : ℝ) / 2 * (1 - 1 / p.toReal) - α / 2) *
              ∫ x : E, ‖x‖ * ‖f x‖) := by
  set N : ℕ := Module.finrank ℝ E
  set γ : ℝ := (N : ℝ) / 2 * (1 - 1 / p.toReal) + 1 / 2
  obtain ⟨hγ0, hγ1⟩ := gamma_sub_mass_bounds hp1 hp_dim
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_integral_scaledWright_mul_rpow_le hα0 hα1 hγ0 hγ1
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_eLpNorm_fderiv_heatKernel_le (E := E) hp1
  refine ⟨C₁ * C₀, mul_pos hC₁_pos hC₀_pos, fun {h} hh hh2 {n} hn {f} hf hxf => ?_⟩
  have hexp_eq : -α * (N : ℝ) / 2 * (1 - 1 / p.toReal) - α / 2 = -α * γ := by
    dsimp only [γ]; ring
  rw [hexp_eq]
  by_cases hN0 : N = 0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hN0
    have hzero : fracHeatSol h α f n - (∫ y : E, f y) • (fundamentalSol h α n : E → ℝ) = 0 := by
      ext x
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        fundamentalSol_of_finrank_eq_zero hh hα0 hα1 hh2 n hN0 x, mul_one,
        fracHeatSol_of_one_le h α f hn, convolution_def]
      have hcongr : (fun y : E =>
          (ContinuousLinearMap.lsmul ℝ ℝ (fundamentalSol h α n y)) (f (x - y))) = f := by
        ext y
        rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul,
          fundamentalSol_of_finrank_eq_zero hh hα0 hα1 hh2 n hN0 y, one_mul,
          Subsingleton.elim (x - y) y]
      rw [hcongr, sub_self, Pi.zero_apply]
    rw [hzero, eLpNorm_zero]
    exact bot_le
  · have hpt : p ≠ ⊤ := by rcases hp_dim with ⟨_, h⟩ | ⟨_, h, _⟩ <;> exact h
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    have hr1 : 1 ≤ p.toReal := by exact_mod_cast ENNReal.toReal_mono hpt hp1
    have hr_pos : 0 < p.toReal := by linarith
    obtain ⟨hwγ_int, hwγ_le⟩ := hC₀ hh hn
    set ν : Measure (ℝ × ℝ) :=
      (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))
    let F : E → (ℝ × ℝ) × E → ℝ≥0∞ := fun x qy =>
      ENNReal.ofReal (subWeight h α n qy.1) *
        ‖fderiv ℝ (TauCeti.heatKernel qy.1.2 : E → ℝ) (x - qy.2)‖ₑ *
        ‖momentFlux f qy.2‖ₑ
    have hflux_int : Integrable (momentFlux f) volume := integrable_momentFlux hf hxf
    have hF_meas :
        AEMeasurable (Function.uncurry F) ((volume : Measure E).prod (ν.prod volume)) := by
      have hfd_meas := measurable_fderiv_heatKernel_enorm_formula
        (t := fun z : E × ((ℝ × ℝ) × E) => z.2.1.2) measurable_snd.fst.snd
        (z := fun z : E × ((ℝ × ℝ) × E) => z.1 - z.2.2) (measurable_fst.sub measurable_snd.snd)
      have hflux_z : AEMeasurable (fun z : E × ((ℝ × ℝ) × E) => ‖momentFlux f z.2.2‖ₑ)
          ((volume : Measure E).prod (ν.prod volume)) :=
        hflux_int.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
      have hm : AEMeasurable (fun z : E × ((ℝ × ℝ) × E) =>
          ENNReal.ofReal (subWeightIte h α n z.2.1) *
            ‖(-(2 * z.2.1.2)⁻¹ * TauCeti.heatKernel z.2.1.2 (z.1 - z.2.2)) •
              innerSL ℝ (z.1 - z.2.2)‖ₑ *
            ‖momentFlux f z.2.2‖ₑ) ((volume : Measure E).prod (ν.prod volume)) :=
        ((((measurable_subWeightIte h hα1 n).comp
          measurable_snd.fst).ennreal_ofReal).aemeasurable.mul
          hfd_meas.aemeasurable).mul hflux_z
      refine hm.congr ?_
      have hae_z : ∀ᵐ z : E × ((ℝ × ℝ) × E) ∂((volume : Measure E).prod (ν.prod volume)),
          0 < z.2.1.1 ∧ 0 < z.2.1.2 :=
        (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae
          ae_pos_prod_Ioi
      filter_upwards [hae_z] with z ⟨hz1, hz2⟩
      simp only [Function.uncurry, F, subWeight_eq_subWeightIte hz1, fderiv_heatKernel_eq hz2.ne']
    have hmink := TauCeti.lintegral_Lp_lintegral_le
      (μ := (volume : Measure E)) (ν := ν.prod volume) (f := F) hF_meas hr1
    have hLHS_le : ∀ᵐ x : E ∂volume,
        ‖(fracHeatSol h α f n - (∫ y : E, f y) • (fundamentalSol h α n : E → ℝ)) x‖ₑ ^
          p.toReal ≤
          (∫⁻ qy : (ℝ × ℝ) × E, F x qy ∂(ν.prod volume)) ^ p.toReal := by
      filter_upwards [ae_enorm_fracHeatSol_sub_mass_le hh hα0 hα1 hh2 hn hN0 hf hxf] with x hx
      refine ENNReal.rpow_le_rpow ?_ ENNReal.toReal_nonneg
      simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, F] using hx
    have hRHS_le : ∀ᵐ qy : (ℝ × ℝ) × E ∂(ν.prod volume),
        (∫⁻ x : E, F x qy ^ p.toReal ∂volume) ^ (1 / p.toReal) ≤
          ENNReal.ofReal (C₁ * (subWeight h α n qy.1 * qy.1.2 ^ (-γ))) *
            ‖momentFlux f qy.2‖ₑ := by
      have hae_qy : ∀ᵐ qy : (ℝ × ℝ) × E ∂(ν.prod volume), 0 < qy.1.1 ∧ 0 < qy.1.2 :=
        Measure.quasiMeasurePreserving_fst.ae ae_pos_prod_Ioi
      filter_upwards [hae_qy] with qy ⟨hq1, hq2⟩
      have hwq := subWeight_nonneg hh hα0 hα1 hn hq1 hq2
      set c : ℝ≥0∞ := ENNReal.ofReal (subWeight h α n qy.1) * ‖momentFlux f qy.2‖ₑ
      have hc_top : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top
      have hcp_top : c ^ p.toReal ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr_pos.le hc_top
      have hpt_eq : (fun x : E => F x qy ^ p.toReal) = fun x : E =>
          c ^ p.toReal *
            ‖fderiv ℝ (TauCeti.heatKernel qy.1.2 : E → ℝ) (x - qy.2)‖ₑ ^ p.toReal := by
        ext x
        rw [show F x qy = c * ‖fderiv ℝ (TauCeti.heatKernel qy.1.2 : E → ℝ) (x - qy.2)‖ₑ by
          dsimp only [F, c]; ring, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
      have hint_x : ∫⁻ x : E, F x qy ^ p.toReal ∂volume =
          c ^ p.toReal * ∫⁻ x : E,
            ‖fderiv ℝ (TauCeti.heatKernel qy.1.2 : E → ℝ) x‖ₑ ^ p.toReal ∂volume := by
        rw [funext (fun x => congrFun hpt_eq x), lintegral_const_mul' _ _ hcp_top,
          lintegral_sub_right_eq_self
            (fun x : E => ‖fderiv ℝ (TauCeti.heatKernel qy.1.2 : E → ℝ) x‖ₑ ^ p.toReal) qy.2]
      have hm_fd : AEStronglyMeasurable
          (fun x : E => fderiv ℝ (TauCeti.heatKernel qy.1.2 : E → ℝ) x) volume :=
        ((TauCeti.contDiff_heatKernel (k := (1 : ℕ)) qy.1.2).continuous_fderiv
          one_ne_zero).aestronglyMeasurable
      have heLp_fd := (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm_fd).symm
      rw [hint_x, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one, heLp_fd]
      calc c * eLpNorm (fun x : E => fderiv ℝ (TauCeti.heatKernel qy.1.2 : E → ℝ) x) p volume
          ≤ c * ENNReal.ofReal (C₁ * qy.1.2 ^ (-(N : ℝ) / 2 * (1 - 1 / p.toReal) - 1 / 2)) := by
            gcongr; exact hC₁ hq2
        _ = ENNReal.ofReal (C₁ * (subWeight h α n qy.1 * qy.1.2 ^ (-γ))) *
              ‖momentFlux f qy.2‖ₑ := by
            dsimp only [c]
            rw [mul_right_comm, ← ENNReal.ofReal_mul hwq]
            congr 2
            rw [show -(N : ℝ) / 2 * (1 - 1 / p.toReal) - 1 / 2 = -γ by dsimp only [γ]; ring]
            ring
    have hint_R : Integrable (fun q : ℝ × ℝ => C₁ * (subWeight h α n q * q.2 ^ (-γ))) ν := by
      simpa only [subWeight, mul_assoc] using
        (hwγ_int.const_mul (h ^ n * Real.Gamma (n : ℝ))⁻¹).const_mul C₁
    have hnn_R : ∀ᵐ q : ℝ × ℝ ∂ν, 0 ≤ C₁ * (subWeight h α n q * q.2 ^ (-γ)) := by
      filter_upwards [ae_pos_prod_Ioi] with q ⟨hq1, hq2⟩
      exact mul_nonneg hC₁_pos.le
        (mul_nonneg (subWeight_nonneg hh hα0 hα1 hn hq1 hq2) (Real.rpow_nonneg hq2.le _))
    have hR_meas : AEMeasurable (fun qy : (ℝ × ℝ) × E =>
        ENNReal.ofReal (C₁ * (subWeight h α n qy.1 * qy.1.2 ^ (-γ))) * ‖momentFlux f qy.2‖ₑ)
        (ν.prod volume) :=
      (hint_R.aestronglyMeasurable.aemeasurable.ennreal_ofReal.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
        (hflux_int.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)
    have h_diff_meas : AEStronglyMeasurable
        (fracHeatSol h α f n - (∫ y : E, f y) • (fundamentalSol h α n : E → ℝ)) volume :=
      (integrable_fracHeatSol hh hα0 hα1 hh2 hf n).aestronglyMeasurable.sub
        ((measurable_fundamentalSol hh α n).aestronglyMeasurable.const_smul _)
    have h_m_prod : (∫⁻ qy : (ℝ × ℝ) × E,
          ENNReal.ofReal (C₁ * (subWeight h α n qy.1 * qy.1.2 ^ (-γ))) *
            ‖momentFlux f qy.2‖ₑ ∂(ν.prod volume)) =
        (∫⁻ q : ℝ × ℝ, ENNReal.ofReal (C₁ * (subWeight h α n q * q.2 ^ (-γ))) ∂ν) *
          (∫⁻ y : E, ‖momentFlux f y‖ₑ ∂volume) := by
      rw [lintegral_prod _ hR_meas]
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mul_const'' _ hint_R.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have h_m1 : (∫⁻ q : ℝ × ℝ, ENNReal.ofReal (C₁ * (subWeight h α n q * q.2 ^ (-γ))) ∂ν) ≤
        ENNReal.ofReal (C₁ * C₀ * ((n : ℝ) * h) ^ (-α * γ)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_R hnn_R]
      refine ENNReal.ofReal_le_ofReal ?_
      have hprod_eq : (∫ q : ℝ × ℝ, C₁ * (subWeight h α n q * q.2 ^ (-γ)) ∂ν) =
          C₁ * ((h ^ n * Real.Gamma (n : ℝ))⁻¹ *
            ∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
              Real.exp (-s / h) * s ^ (n - 1) * Real.scaledWright α (1 - α) s t * t ^ (-γ)) := by
        rw [integral_const_mul, ← integral_prod _ hwγ_int]
        have hpull : (∫ q : ℝ × ℝ, subWeight h α n q * q.2 ^ (-γ) ∂ν) =
            (h ^ n * Real.Gamma (n : ℝ))⁻¹ *
              ∫ q : ℝ × ℝ, Real.exp (-q.1 / h) * q.1 ^ (n - 1) *
                Real.scaledWright α (1 - α) q.1 q.2 * q.2 ^ (-γ) ∂ν := by
          rw [← integral_const_mul]; congr 1; ext q; dsimp only [subWeight]; ring
        rw [hpull]
      rw [hprod_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left hwγ_le hC₁_pos.le
    have h_m2 :
        (∫⁻ y : E, ‖momentFlux f y‖ₑ ∂volume) ≤ ENNReal.ofReal (∫ x : E, ‖x‖ * ‖f x‖) := by
      rw [← eLpNorm_one_eq_lintegral_eNorm hflux_int.aestronglyMeasurable]
      refine (eLpNorm_one_momentFlux_le hf hxf).trans_eq ?_
      rw [eLpNorm_one_eq_lintegral_eNorm hxf.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hxf]
      congr 2; ext x
      exact Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt h_diff_meas]
    calc (∫⁻ x : E,
          ‖(fracHeatSol h α f n - (∫ y : E, f y) • (fundamentalSol h α n : E → ℝ)) x‖ₑ ^
            p.toReal ∂volume) ^ (1 / p.toReal)
        ≤ (∫⁻ x : E, (∫⁻ qy : (ℝ × ℝ) × E, F x qy ∂(ν.prod volume)) ^ p.toReal ∂volume) ^
            (1 / p.toReal) :=
          ENNReal.rpow_le_rpow (lintegral_mono_ae hLHS_le) (by positivity)
      _ ≤ ∫⁻ qy : (ℝ × ℝ) × E,
            (∫⁻ x : E, F x qy ^ p.toReal ∂volume) ^ (1 / p.toReal) ∂(ν.prod volume) := hmink
      _ ≤ ∫⁻ qy : (ℝ × ℝ) × E,
            ENNReal.ofReal (C₁ * (subWeight h α n qy.1 * qy.1.2 ^ (-γ))) *
              ‖momentFlux f qy.2‖ₑ ∂(ν.prod volume) :=
          lintegral_mono_ae hRHS_le
      _ = (∫⁻ q : ℝ × ℝ, ENNReal.ofReal (C₁ * (subWeight h α n q * q.2 ^ (-γ))) ∂ν) *
            (∫⁻ y : E, ‖momentFlux f y‖ₑ ∂volume) := h_m_prod
      _ ≤ ENNReal.ofReal (C₁ * C₀ * ((n : ℝ) * h) ^ (-α * γ)) *
            ENNReal.ofReal (∫ x : E, ‖x‖ * ‖f x‖) := by gcongr
      _ = ENNReal.ofReal (C₁ * C₀ * ((n : ℝ) * h) ^ (-α * γ) * ∫ x : E, ‖x‖ * ‖f x‖) :=
          (ENNReal.ofReal_mul (by positivity)).symm

/-- **Theorem 6.5(i)** (`\label{Theorem5.1}`, `main.tex:1400`): large-time asymptotic convergence
`(n h)^{α N / 2 * (1 - 1 / p)} ‖u(n h) - (∫ f) G^α_{n,h}‖_p → 0` in `ℝ≥0∞` for `f ∈ L^1(E)`,
`1 ≤ p < ∞` if `N ≤ 1` and `1 ≤ p < N / (N - 1)` if `N > 1`. -/
theorem tendsto_rpow_mul_eLpNorm_fracHeatSol_sub_mass
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {h : ℝ} (hh : 0 < h)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp_dim : (Module.finrank ℝ E ≤ 1 ∧ p ≠ ⊤) ∨
      (1 < Module.finrank ℝ E ∧ p ≠ ⊤ ∧
        p.toReal < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)))
    {f : E → ℝ} (hf : Integrable f volume) :
    Tendsto (fun n : ℕ =>
      ENNReal.ofReal (((n : ℝ) * h) ^
        (α * (Module.finrank ℝ E : ℝ) / 2 * (1 - 1 / p.toReal))) *
        eLpNorm (fracHeatSol h α f n - (∫ y : E, f y) • (fundamentalSol h α n : E → ℝ))
          p volume) atTop (𝓝 0) := by
  set N : ℕ := Module.finrank ℝ E
  set β : ℝ := α * (N : ℝ) / 2 * (1 - 1 / p.toReal)
  have hpt : p ≠ ⊤ := by rcases hp_dim with ⟨_, h⟩ | ⟨_, h, _⟩ <;> exact h
  have hp_real : 1 ≤ p.toReal := by exact_mod_cast ENNReal.toReal_mono hpt hp1
  have hp_pos : 0 < p.toReal := by linarith
  have hβ_nn : 0 ≤ β := by
    have hsub_nn : 0 ≤ 1 - 1 / p.toReal := by
      have : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp_real hp_pos.le
      linarith
    positivity
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_eLpNorm_fundamentalSol_le (E := E) hα0 hα1 hp1
    (hp_dim_to_fundamentalSol hp_dim)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_eLpNorm_fracHeatSol_sub_mass_le_of_first_moment (E := E) hα0 hα1 hp1 hp_dim
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set e : ℝ≥0∞ := min ε 1
  have he_pos : 0 < e := lt_min hε zero_lt_one
  have he_top : e ≠ ⊤ := (min_le_right ε 1 |>.trans_lt ENNReal.one_lt_top).ne
  set r : ℝ := e.toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos he_pos.ne' he_top
  have her : ENNReal.ofReal r = e := ENNReal.ofReal_toReal he_top
  set δ : ℝ := r / (3 * C₁)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨η, hη_cd, hη_cs, hη_mass, hxη_int, _, hη_l1⟩ :=
    exists_contDiff_hasCompactSupport_integral_eq_and_l1_sub_lt hf hδ_pos
  have hη_int : Integrable η volume := hη_cd.continuous.integrable_of_hasCompactSupport hη_cs
  set Mη : ℝ := ∫ x : E, ‖x‖ * ‖η x‖
  have hMη_nn : 0 ≤ Mη := integral_nonneg fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have htend_neg : Tendsto (fun n : ℕ => C₂ * Mη * ((n : ℝ) * h) ^ (-α / 2)) atTop (𝓝 0) := by
    have htend_nh : Tendsto (fun n : ℕ => (n : ℝ) * h) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hh
    have htend_pow : Tendsto (fun n : ℕ => ((n : ℝ) * h) ^ (-α / 2)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (half_pos hα0)).comp htend_nh).congr fun n => by
        rw [Function.comp_apply, neg_div]
    simpa only [mul_zero] using htend_pow.const_mul (C₂ * Mη)
  have hev_small := htend_neg.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < r / 3))
  filter_upwards [eventually_ge_atTop 1, hev_small] with n hn hsmall
  have hs_pos : 0 < (n : ℝ) * h := mul_pos (Nat.cast_pos.mpr hn) hh
  have hfs_int := integrable_fundamentalSol (E := E) hh hα0 hα1 hh2 n
  have hae_conv : ∀ᵐ x : E ∂volume,
      ConvolutionExistsAt (fundamentalSol h α n : E → ℝ) (f - η) x
        (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    hfs_int.ae_convolution_exists _ (hf.sub hη_int)
  have hη_conv : ConvolutionExists (fundamentalSol h α n : E → ℝ) η
      (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    hη_cs.convolutionExists_right _ hfs_int.locallyIntegrable hη_cd.continuous
  have hae_split :
      (fracHeatSol h α f n - (∫ y : E, f y) • (fundamentalSol h α n : E → ℝ)) =ᵐ[volume]
      fracHeatSol h α (f - η) n +
        (fracHeatSol h α η n - (∫ y : E, η y) • (fundamentalSol h α n : E → ℝ)) := by
    filter_upwards [hae_conv] with x hx_conv
    have hsplit_conv : (fundamentalSol h α n ⋆ f) x =
        (fundamentalSol h α n ⋆ (f - η)) x + (fundamentalSol h α n ⋆ η) x := by
      have heq := hx_conv.distrib_add (hη_conv x)
      simpa only [sub_add_cancel] using heq
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      fracHeatSol_of_one_le h α _ hn, hsplit_conv, hη_mass]
    ring
  have hL : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ ≤ 1 := by
    rw [← ENNReal.ofReal_one, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.opNorm_lsmul_le
  have hterm1 : eLpNorm (fracHeatSol h α (f - η) n) p volume ≤
      ENNReal.ofReal (C₁ * ((n : ℝ) * h) ^ (-β)) * ENNReal.ofReal δ := by
    rw [fracHeatSol_of_one_le h α (f - η) hn]
    have hy := MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq
      (ContinuousLinearMap.lsmul ℝ ℝ) (p := p) (q := p) (r := 1) hp1 le_rfl
      (by rw [inv_one, add_comm])
      (measurable_fundamentalSol hh α n).aestronglyMeasurable
      (hf.sub hη_int).aestronglyMeasurable
    have hy1 : eLpNorm (fundamentalSol h α n ⋆ (f - η)) p volume ≤
        eLpNorm (fundamentalSol h α n : E → ℝ) p volume * eLpNorm (f - η) 1 volume := by
      calc eLpNorm (fundamentalSol h α n ⋆ (f - η)) p volume
          ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ *
              eLpNorm (fundamentalSol h α n : E → ℝ) p volume * eLpNorm (f - η) 1 volume := hy
        _ ≤ 1 * eLpNorm (fundamentalSol h α n : E → ℝ) p volume * eLpNorm (f - η) 1 volume := by
              gcongr
        _ = eLpNorm (fundamentalSol h α n : E → ℝ) p volume * eLpNorm (f - η) 1 volume := by
              rw [one_mul]
    have h1 := hC₁ hh hh2 hn
    rw [show -α * (N : ℝ) / 2 * (1 - 1 / p.toReal) = -β by dsimp only [β]; ring] at h1
    calc eLpNorm (fundamentalSol h α n ⋆ (f - η)) p volume
        ≤ eLpNorm (fundamentalSol h α n : E → ℝ) p volume * eLpNorm (f - η) 1 volume := hy1
      _ ≤ ENNReal.ofReal (C₁ * ((n : ℝ) * h) ^ (-β)) * ENNReal.ofReal δ :=
          mul_le_mul' h1 hη_l1.le
  have hterm2 := hC₂ hh hh2 hn hη_int hxη_int
  have hadd : eLpNorm (fracHeatSol h α f n - (∫ y : E, f y) • (fundamentalSol h α n : E → ℝ))
      p volume ≤
      ENNReal.ofReal (C₁ * ((n : ℝ) * h) ^ (-β)) * ENNReal.ofReal δ +
        ENNReal.ofReal (C₂ * ((n : ℝ) * h) ^ (-β - α / 2) * Mη) := by
    rw [eLpNorm_congr_ae hae_split]
    refine (eLpNorm_add_le hp1).trans (add_le_add hterm1 ?_)
    simpa only [β, neg_mul, mul_neg, neg_div] using hterm2
  have hpow_cancel : ((n : ℝ) * h) ^ β * ((n : ℝ) * h) ^ (-β) = 1 := by
    rw [← Real.rpow_add hs_pos, add_neg_cancel, Real.rpow_zero]
  have hpow_sub : ((n : ℝ) * h) ^ β * ((n : ℝ) * h) ^ (-β - α / 2) =
      ((n : ℝ) * h) ^ (-α / 2) := by
    rw [← Real.rpow_add hs_pos, show β + (-β - α / 2) = -α / 2 by ring]
  have hmul1 : ENNReal.ofReal (((n : ℝ) * h) ^ β) *
      (ENNReal.ofReal (C₁ * ((n : ℝ) * h) ^ (-β)) * ENNReal.ofReal δ) =
      ENNReal.ofReal (r / 3) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc ((n : ℝ) * h) ^ β * (C₁ * ((n : ℝ) * h) ^ (-β) * δ)
        = C₁ * (((n : ℝ) * h) ^ β * ((n : ℝ) * h) ^ (-β)) * δ := by ring
      _ = C₁ * δ := by rw [hpow_cancel, mul_one]
      _ = r / 3 := by dsimp only [δ]; field_simp [hC₁_pos.ne']
  have hmul2 : ENNReal.ofReal (((n : ℝ) * h) ^ β) *
      ENNReal.ofReal (C₂ * ((n : ℝ) * h) ^ (-β - α / 2) * Mη) ≤ ENNReal.ofReal (r / 3) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ((n : ℝ) * h) ^ β * (C₂ * ((n : ℝ) * h) ^ (-β - α / 2) * Mη)
        = C₂ * Mη * (((n : ℝ) * h) ^ β * ((n : ℝ) * h) ^ (-β - α / 2)) := by ring
      _ = C₂ * Mη * ((n : ℝ) * h) ^ (-α / 2) := by rw [hpow_sub]
      _ ≤ r / 3 := hsmall
  calc ENNReal.ofReal (((n : ℝ) * h) ^ β) *
        eLpNorm (fracHeatSol h α f n - (∫ y : E, f y) • (fundamentalSol h α n : E → ℝ))
          p volume
      ≤ ENNReal.ofReal (((n : ℝ) * h) ^ β) *
          (ENNReal.ofReal (C₁ * ((n : ℝ) * h) ^ (-β)) * ENNReal.ofReal δ +
            ENNReal.ofReal (C₂ * ((n : ℝ) * h) ^ (-β - α / 2) * Mη)) := by gcongr
    _ = ENNReal.ofReal (((n : ℝ) * h) ^ β) *
          (ENNReal.ofReal (C₁ * ((n : ℝ) * h) ^ (-β)) * ENNReal.ofReal δ) +
          ENNReal.ofReal (((n : ℝ) * h) ^ β) *
            ENNReal.ofReal (C₂ * ((n : ℝ) * h) ^ (-β - α / 2) * Mη) := by rw [mul_add]
    _ ≤ ENNReal.ofReal (r / 3) + ENNReal.ofReal (r / 3) := add_le_add hmul1.le hmul2
    _ = ENNReal.ofReal (2 * r / 3) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ε := her ▸ min_le_left ε 1

/-- Real-valued (`ℝ`) form of **Theorem 6.5(i)** (`\label{Theorem5.1}`, `main.tex:1400`):
`(n h)^{α N / 2 * (1 - 1 / p)} (‖u(n h) - (∫ f) G^α_{n,h}‖_p).toReal → 0` as `n → ∞`. -/
theorem tendsto_rpow_mul_eLpNorm_toReal_fracHeatSol_sub_mass
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {h : ℝ} (hh : 0 < h)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp_dim : (Module.finrank ℝ E ≤ 1 ∧ p ≠ ⊤) ∨
      (1 < Module.finrank ℝ E ∧ p ≠ ⊤ ∧
        p.toReal < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)))
    {f : E → ℝ} (hf : Integrable f volume) :
    Tendsto (fun n : ℕ =>
      ((n : ℝ) * h) ^ (α * (Module.finrank ℝ E : ℝ) / 2 * (1 - 1 / p.toReal)) *
        (eLpNorm (fracHeatSol h α f n - (∫ y : E, f y) • (fundamentalSol h α n : E → ℝ))
          p volume).toReal) atTop (𝓝 0) := by
  have hlim := ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
    (tendsto_rpow_mul_eLpNorm_fracHeatSol_sub_mass (E := E) hα0 hα1 hh hh2 hp1 hp_dim hf))
  rw [ENNReal.toReal_zero] at hlim
  refine hlim.congr fun n => ?_
  have hnn : 0 ≤ ((n : ℝ) * h) ^ (α * (Module.finrank ℝ E : ℝ) / 2 * (1 - 1 / p.toReal)) :=
    Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg n) hh.le) _
  rw [Function.comp_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn]

end LargeTimeBehaviour

section JointNonVacuity

private lemma bump_profile_props (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ f : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      Integrable f volume ∧ Integrable (fun x : E => ‖x‖ * ‖f x‖) volume ∧
      (∀ r : ℝ≥0∞, MemLp f r volume) ∧ (∫ x : E, f x = 1) ∧ (∫ x : E, f x ≠ 0) := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f : E → ℝ := b.normed volume
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := b.contDiff_normed
  have hf_cs : HasCompactSupport f := b.hasCompactSupport_normed
  have hf_int : Integrable f volume := b.integrable_normed
  have hxf_cs : HasCompactSupport (fun x : E => ‖x‖ * ‖f x‖) :=
    hf_cs.mono fun x hx => by
      rw [Function.mem_support] at hx ⊢
      intro h0; exact hx (by simp [h0])
  have hxf_int : Integrable (fun x : E => ‖x‖ * ‖f x‖) volume :=
    (continuous_norm.mul hf_cd.continuous.norm).integrable_of_hasCompactSupport hxf_cs
  have hf_lp : ∀ r : ℝ≥0∞, MemLp f r volume := fun r =>
    hf_cd.continuous.memLp_of_hasCompactSupport hf_cs
  have hf_mass : ∫ x : E, f x = 1 := b.integral_normed
  exact ⟨f, hf_cd, hf_cs, hf_int, hxf_int, hf_lp, hf_mass, by rw [hf_mass]; exact one_ne_zero⟩

private lemma half_param_bounds :
    (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
      (0 < (1 : ℝ) ∧ (1 : ℝ) < (2 : ℝ) ^ ((1 - (1 / 2 : ℝ))⁻¹)) := by
  refine ⟨⟨by norm_num, by norm_num⟩, zero_lt_one, ?_⟩
  rw [show (1 - (1 / 2 : ℝ))⁻¹ = (2 : ℝ) by norm_num, Real.rpow_two]
  norm_num

private lemma joint_nonvacuity_fracHeat_core
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp_dim : (Module.finrank ℝ E ≤ 1 ∧ p ≠ ⊤) ∨
      (1 < Module.finrank ℝ E ∧ p ≠ ⊤ ∧
        p.toReal < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)))
    (hdecay : ∃ C₁ > 0, ∀ {f : E → ℝ}, MemLp f 1 volume → ∀ {n : ℕ}, 1 ≤ n →
      eLpNorm (fracHeatSol 1 (1 / 2) f n) p volume ≤
        ENNReal.ofReal (C₁ * ((n : ℝ) * 1) ^
          (-(1 / 2 : ℝ) * (Module.finrank ℝ E : ℝ) / 2 *
            (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal))) *
          eLpNorm f 1 volume) :
    ∃ f : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      Integrable f volume ∧ Integrable (fun x : E => ‖x‖ * ‖f x‖) volume ∧
      MemLp f 1 volume ∧ MemLp f p volume ∧
      (∫ x : E, f x = 1) ∧ (∫ x : E, f x ≠ 0) ∧
      IsDistributionalFracHeatSol 1 (1 / 2) f (fracHeatSol 1 (1 / 2) f) ∧
      (∀ n : ℕ, MemLp (fracHeatSol 1 (1 / 2) f n) p volume ∧
        ∫ x : E, fracHeatSol 1 (1 / 2) f n x = 1) ∧
      (∃ C₁ > 0, ∀ {n : ℕ}, 1 ≤ n →
        eLpNorm (fracHeatSol 1 (1 / 2) f n) p volume ≤
          ENNReal.ofReal (C₁ * ((n : ℝ) * 1) ^
            (-(1 / 2 : ℝ) * (Module.finrank ℝ E : ℝ) / 2 *
              (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal))) *
            eLpNorm f 1 volume) ∧
      (∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n →
        eLpNorm (fracHeatSol 1 (1 / 2) f n -
            (∫ y : E, f y) • (fundamentalSol 1 (1 / 2) n : E → ℝ))
            p volume ≤
          ENNReal.ofReal (C₂ * ((n : ℝ) * 1) ^
            (-(1 / 2 : ℝ) * (Module.finrank ℝ E : ℝ) / 2 *
              (1 - 1 / p.toReal) - (1 / 2 : ℝ) / 2) *
              ∫ x : E, ‖x‖ * ‖f x‖)) ∧
      Tendsto (fun n : ℕ =>
        ENNReal.ofReal (((n : ℝ) * 1) ^
          ((1 / 2 : ℝ) * (Module.finrank ℝ E : ℝ) / 2 * (1 - 1 / p.toReal))) *
          eLpNorm (fracHeatSol 1 (1 / 2) f n -
              (∫ y : E, f y) • (fundamentalSol 1 (1 / 2) n : E → ℝ))
            p volume) atTop (𝓝 0) := by
  obtain ⟨⟨hα0, hα1⟩, ⟨hh, hh2⟩⟩ := half_param_bounds
  obtain ⟨f, hf_cd, hf_cs, hf_int, hxf_int, hf_lp, hf_mass, hf_ne⟩ := bump_profile_props E
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hdecay
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_eLpNorm_fracHeatSol_sub_mass_le_of_first_moment
    (E := E) hα0 hα1 hp1 hp_dim
  exact ⟨f, hf_cd, hf_cs, hf_int, hxf_int, hf_lp 1, hf_lp p, hf_mass, hf_ne,
    isDistributionalFracHeatSol_fracHeatSol hh hα0 hα1 hh2 hp1 (hf_lp p),
    fun n => ⟨memLp_fracHeatSol hh hα0 hα1 hh2 hp1 (hf_lp p) n,
      (integral_fracHeatSol hh hα0 hα1 hh2 hf_int n).trans hf_mass⟩,
    ⟨C₁, hC₁_pos, fun {n} hn => hC₁ (hf_lp 1) hn⟩,
    ⟨C₂, hC₂_pos, fun {n} hn => hC₂ hh hh2 hn hf_int hxf_int⟩,
    tendsto_rpow_mul_eLpNorm_fracHeatSol_sub_mass hα0 hα1 hh hh2 hp1 hp_dim hf_int⟩

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` (`N = 1`, `α = 1/2`, `h = 1`,
`q = 1`, `p = 2`) simultaneously inhabiting Theorems 5.1, 6.2(iv), and 6.5(i)–(ii). -/
theorem joint_nonvacuity_fracHeat_dim_one :
    (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
      (0 < (1 : ℝ) ∧ (1 : ℝ) < (2 : ℝ) ^ ((1 - (1 / 2 : ℝ))⁻¹)) ∧
      (1 ≤ (1 : ℝ≥0∞) ∧ (1 : ℝ≥0∞) ≠ ⊤ ∧
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) < 2 * (1 : ℝ≥0∞).toReal ∧
        (1 : ℝ≥0∞) ≤ 2) ∧
      (1 ≤ (2 : ℝ≥0∞) ∧ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) ≤ 1 ∧ (2 : ℝ≥0∞) ≠ ⊤) ∧
      ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
        Integrable f volume ∧
        Integrable (fun x : EuclideanSpace ℝ (Fin 1) => ‖x‖ * ‖f x‖) volume ∧
        MemLp f 1 volume ∧ MemLp f 2 volume ∧
        (∫ x : EuclideanSpace ℝ (Fin 1), f x = 1) ∧
        (∫ x : EuclideanSpace ℝ (Fin 1), f x ≠ 0) ∧
        IsDistributionalFracHeatSol 1 (1 / 2) f (fracHeatSol 1 (1 / 2) f) ∧
        (∀ n : ℕ, MemLp (fracHeatSol 1 (1 / 2) f n) 2 volume ∧
          ∫ x : EuclideanSpace ℝ (Fin 1), fracHeatSol 1 (1 / 2) f n x = 1) ∧
        (∃ C₁ > 0, ∀ {n : ℕ}, 1 ≤ n →
          eLpNorm (fracHeatSol 1 (1 / 2) f n) 2 volume ≤
            ENNReal.ofReal (C₁ * ((n : ℝ) * 1) ^
              (-(1 / 2 : ℝ) * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2 *
                (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal))) *
              eLpNorm f 1 volume) ∧
        (∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n →
          eLpNorm (fracHeatSol 1 (1 / 2) f n -
              (∫ y : EuclideanSpace ℝ (Fin 1), f y) •
                (fundamentalSol 1 (1 / 2) n : EuclideanSpace ℝ (Fin 1) → ℝ))
              2 volume ≤
            ENNReal.ofReal (C₂ * ((n : ℝ) * 1) ^
              (-(1 / 2 : ℝ) * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2 *
                (1 - 1 / (2 : ℝ≥0∞).toReal) - (1 / 2 : ℝ) / 2) *
                ∫ x : EuclideanSpace ℝ (Fin 1), ‖x‖ * ‖f x‖)) ∧
        Tendsto (fun n : ℕ =>
          ENNReal.ofReal (((n : ℝ) * 1) ^
            ((1 / 2 : ℝ) * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2 *
              (1 - 1 / (2 : ℝ≥0∞).toReal))) *
            eLpNorm (fracHeatSol 1 (1 / 2) f n -
                (∫ y : EuclideanSpace ℝ (Fin 1), f y) •
                  (fundamentalSol 1 (1 / 2) n : EuclideanSpace ℝ (Fin 1) → ℝ))
              2 volume) atTop (𝓝 0) := by
  obtain ⟨⟨hα0, hα1⟩, ⟨hh, hh2⟩⟩ := half_param_bounds
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  have hq1 : (1 : ℝ≥0∞) ≤ 1 := le_rfl
  have hqt : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
  have hN_lt : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) <
      2 * (1 : ℝ≥0∞).toReal := by rw [hdim]; norm_num
  have hqp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hpt : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hp_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) ≤ 1 ∧ (2 : ℝ≥0∞) ≠ ⊤ :=
    ⟨by rw [hdim], hpt⟩
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_eLpNorm_fracHeatSol_decay_lt
    (E := EuclideanSpace ℝ (Fin 1)) hα0 hα1 hq1 hqt hN_lt hqp
  exact ⟨⟨hα0, hα1⟩, ⟨hh, hh2⟩, ⟨hq1, hqt, hN_lt, hqp⟩, ⟨hqp, hp_dim⟩,
    joint_nonvacuity_fracHeat_core (EuclideanSpace ℝ (Fin 1)) hqp (Or.inl hp_dim)
      ⟨C₁, hC₁_pos, fun {f} hf {n} hn => hC₁ hh hh2 hn hf⟩⟩

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` (`N = 2`, `α = 1/2`, `h = 1`,
`q = 1`, `p = 3/2`) simultaneously inhabiting Theorems 5.1, 6.2(iii), and 6.5(i)–(ii). -/
theorem joint_nonvacuity_fracHeat_dim_two :
    (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
      (0 < (1 : ℝ) ∧ (1 : ℝ) < (2 : ℝ) ^ ((1 - (1 / 2 : ℝ))⁻¹)) ∧
      (1 ≤ (1 : ℝ≥0∞) ∧ (1 : ℝ≥0∞) ≠ ⊤ ∧
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 * (1 : ℝ≥0∞).toReal ∧
        (1 : ℝ≥0∞) ≤ 3 / 2 ∧ (3 : ℝ≥0∞) / 2 ≠ ⊤) ∧
      (1 ≤ (3 : ℝ≥0∞) / 2 ∧ 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ∧
        (3 : ℝ≥0∞) / 2 ≠ ⊤ ∧
        ((3 : ℝ≥0∞) / 2).toReal <
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) /
            ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1)) ∧
      ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
        Integrable f volume ∧
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ * ‖f x‖) volume ∧
        MemLp f 1 volume ∧ MemLp f (3 / 2) volume ∧
        (∫ x : EuclideanSpace ℝ (Fin 2), f x = 1) ∧
        (∫ x : EuclideanSpace ℝ (Fin 2), f x ≠ 0) ∧
        IsDistributionalFracHeatSol 1 (1 / 2) f (fracHeatSol 1 (1 / 2) f) ∧
        (∀ n : ℕ, MemLp (fracHeatSol 1 (1 / 2) f n) (3 / 2) volume ∧
          ∫ x : EuclideanSpace ℝ (Fin 2), fracHeatSol 1 (1 / 2) f n x = 1) ∧
        (∃ C₁ > 0, ∀ {n : ℕ}, 1 ≤ n →
          eLpNorm (fracHeatSol 1 (1 / 2) f n) (3 / 2) volume ≤
            ENNReal.ofReal (C₁ * ((n : ℝ) * 1) ^
              (-(1 / 2 : ℝ) * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2 *
                (1 / (1 : ℝ≥0∞).toReal - 1 / ((3 : ℝ≥0∞) / 2).toReal))) *
              eLpNorm f 1 volume) ∧
        (∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n →
          eLpNorm (fracHeatSol 1 (1 / 2) f n -
              (∫ y : EuclideanSpace ℝ (Fin 2), f y) •
                (fundamentalSol 1 (1 / 2) n : EuclideanSpace ℝ (Fin 2) → ℝ))
              (3 / 2) volume ≤
            ENNReal.ofReal (C₂ * ((n : ℝ) * 1) ^
              (-(1 / 2 : ℝ) * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2 *
                (1 - 1 / ((3 : ℝ≥0∞) / 2).toReal) - (1 / 2 : ℝ) / 2) *
                ∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ * ‖f x‖)) ∧
        Tendsto (fun n : ℕ =>
          ENNReal.ofReal (((n : ℝ) * 1) ^
            ((1 / 2 : ℝ) * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2 *
              (1 - 1 / ((3 : ℝ≥0∞) / 2).toReal))) *
            eLpNorm (fracHeatSol 1 (1 / 2) f n -
                (∫ y : EuclideanSpace ℝ (Fin 2), f y) •
                  (fundamentalSol 1 (1 / 2) n : EuclideanSpace ℝ (Fin 2) → ℝ))
              (3 / 2) volume) atTop (𝓝 0) := by
  obtain ⟨⟨hα0, hα1⟩, ⟨hh, hh2⟩⟩ := half_param_bounds
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hq1 : (1 : ℝ≥0∞) ≤ 1 := le_rfl
  have hqt : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
  have hN_eq : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 * (1 : ℝ≥0∞).toReal := by
    rw [hdim]; norm_num
  have hp_val : ((3 : ℝ≥0∞) / 2).toReal = 3 / 2 := by rw [ENNReal.toReal_div]; norm_num
  have hpt : (3 : ℝ≥0∞) / 2 ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hqp : (1 : ℝ≥0∞) ≤ 3 / 2 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
  have hp_lt : ((3 : ℝ≥0∞) / 2).toReal <
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) /
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) := by
    rw [hdim, hp_val]; norm_num
  have hp_dim : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ∧ (3 : ℝ≥0∞) / 2 ≠ ⊤ ∧
      ((3 : ℝ≥0∞) / 2).toReal < (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) /
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) :=
    ⟨by rw [hdim]; norm_num, hpt, hp_lt⟩
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_eLpNorm_fracHeatSol_decay_eq
    (E := EuclideanSpace ℝ (Fin 2)) hα0 hα1 hq1 hqt hN_eq hqp hpt
  exact ⟨⟨hα0, hα1⟩, ⟨hh, hh2⟩, ⟨hq1, hqt, hN_eq, hqp, hpt⟩, ⟨hqp, hp_dim⟩,
    joint_nonvacuity_fracHeat_core (EuclideanSpace ℝ (Fin 2)) hqp (Or.inr hp_dim)
      ⟨C₁, hC₁_pos, fun {f} hf {n} hn => hC₁ hh hh2 hn hf⟩⟩

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` (`N = 3`, `α = 1/2`, `h = 1`,
`q = 1`, `p = 5/4`) simultaneously inhabiting Theorems 5.1, 6.2(ii), and 6.5(i)–(ii). -/
theorem joint_nonvacuity_fracHeat_dim_three :
    (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
      (0 < (1 : ℝ) ∧ (1 : ℝ) < (2 : ℝ) ^ ((1 - (1 / 2 : ℝ))⁻¹)) ∧
      (1 ≤ (1 : ℝ≥0∞) ∧ (1 : ℝ≥0∞) ≠ ⊤ ∧
        2 * (1 : ℝ≥0∞).toReal < (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) ∧
        (1 : ℝ≥0∞) ≤ 5 / 4 ∧ (5 : ℝ≥0∞) / 4 ≠ ⊤ ∧
        ((5 : ℝ≥0∞) / 4).toReal <
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) * (1 : ℝ≥0∞).toReal /
            ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 2 * (1 : ℝ≥0∞).toReal)) ∧
      (1 ≤ (5 : ℝ≥0∞) / 4 ∧ 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
        (5 : ℝ≥0∞) / 4 ≠ ⊤ ∧
        ((5 : ℝ≥0∞) / 4).toReal <
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) /
            ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1)) ∧
      ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
        Integrable f volume ∧
        Integrable (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖ * ‖f x‖) volume ∧
        MemLp f 1 volume ∧ MemLp f (5 / 4) volume ∧
        (∫ x : EuclideanSpace ℝ (Fin 3), f x = 1) ∧
        (∫ x : EuclideanSpace ℝ (Fin 3), f x ≠ 0) ∧
        IsDistributionalFracHeatSol 1 (1 / 2) f (fracHeatSol 1 (1 / 2) f) ∧
        (∀ n : ℕ, MemLp (fracHeatSol 1 (1 / 2) f n) (5 / 4) volume ∧
          ∫ x : EuclideanSpace ℝ (Fin 3), fracHeatSol 1 (1 / 2) f n x = 1) ∧
        (∃ C₁ > 0, ∀ {n : ℕ}, 1 ≤ n →
          eLpNorm (fracHeatSol 1 (1 / 2) f n) (5 / 4) volume ≤
            ENNReal.ofReal (C₁ * ((n : ℝ) * 1) ^
              (-(1 / 2 : ℝ) * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2 *
                (1 / (1 : ℝ≥0∞).toReal - 1 / ((5 : ℝ≥0∞) / 4).toReal))) *
              eLpNorm f 1 volume) ∧
        (∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n →
          eLpNorm (fracHeatSol 1 (1 / 2) f n -
              (∫ y : EuclideanSpace ℝ (Fin 3), f y) •
                (fundamentalSol 1 (1 / 2) n : EuclideanSpace ℝ (Fin 3) → ℝ))
              (5 / 4) volume ≤
            ENNReal.ofReal (C₂ * ((n : ℝ) * 1) ^
              (-(1 / 2 : ℝ) * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2 *
                (1 - 1 / ((5 : ℝ≥0∞) / 4).toReal) - (1 / 2 : ℝ) / 2) *
                ∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ * ‖f x‖)) ∧
        Tendsto (fun n : ℕ =>
          ENNReal.ofReal (((n : ℝ) * 1) ^
            ((1 / 2 : ℝ) * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2 *
              (1 - 1 / ((5 : ℝ≥0∞) / 4).toReal))) *
            eLpNorm (fracHeatSol 1 (1 / 2) f n -
                (∫ y : EuclideanSpace ℝ (Fin 3), f y) •
                  (fundamentalSol 1 (1 / 2) n : EuclideanSpace ℝ (Fin 3) → ℝ))
              (5 / 4) volume) atTop (𝓝 0) := by
  obtain ⟨⟨hα0, hα1⟩, ⟨hh, hh2⟩⟩ := half_param_bounds
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hq1 : (1 : ℝ≥0∞) ≤ 1 := le_rfl
  have hqt : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
  have hN_gt : 2 * (1 : ℝ≥0∞).toReal < (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) := by
    rw [hdim]; norm_num
  have hp_val : ((5 : ℝ≥0∞) / 4).toReal = 5 / 4 := by rw [ENNReal.toReal_div]; norm_num
  have hpt : (5 : ℝ≥0∞) / 4 ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hqp : (1 : ℝ≥0∞) ≤ 5 / 4 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
  have hp_lt_decay : ((5 : ℝ≥0∞) / 4).toReal <
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) * (1 : ℝ≥0∞).toReal /
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 2 * (1 : ℝ≥0∞).toReal) := by
    rw [hdim, hp_val]; norm_num
  have hp_lt : ((5 : ℝ≥0∞) / 4).toReal <
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) /
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) := by
    rw [hdim, hp_val]; norm_num
  have hp_dim : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧ (5 : ℝ≥0∞) / 4 ≠ ⊤ ∧
      ((5 : ℝ≥0∞) / 4).toReal < (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) /
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) :=
    ⟨by rw [hdim]; norm_num, hpt, hp_lt⟩
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_eLpNorm_fracHeatSol_decay_gt
    (E := EuclideanSpace ℝ (Fin 3)) hα0 hα1 hq1 hqt hN_gt hqp hpt hp_lt_decay
  exact ⟨⟨hα0, hα1⟩, ⟨hh, hh2⟩, ⟨hq1, hqt, hN_gt, hqp, hpt, hp_lt_decay⟩, ⟨hqp, hp_dim⟩,
    joint_nonvacuity_fracHeat_core (EuclideanSpace ℝ (Fin 3)) hqp (Or.inr hp_dim)
      ⟨C₁, hC₁_pos, fun {f} hf {n} hn => hC₁ hh hh2 hn hf⟩⟩

end JointNonVacuity

end Papers.arxiv_2102_10105

end
