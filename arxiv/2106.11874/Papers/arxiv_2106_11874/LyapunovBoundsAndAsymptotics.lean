module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Pirjol, "Growth rate of a stochastic
   growth process driven by an exponential Ornstein-Uhlenbeck process", arXiv:2106.11874 (v1),
   https://arxiv.org/abs/2106.11874, DOI: https://doi.org/10.1063/5.0065342. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11874.VariationalFunctional
public import Papers.arxiv_2106_11874.KacIntegralEquations
public import Papers.arxiv_2106_11874.MeanFieldPhaseTransition

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bounds, Small- and Large-Mean-Reversion Asymptotics, and Kac–Helfand Limit

Formalizes Section 4 (Proposition 3 ``, Remarks 4 and 5, Section 4.2 large-$a$
asymptotics) and Section 6 (``, Kac–Helfand van der Waals limit) of
`arXiv:2106.11874v1` (`paper.tex`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_11874.lyapunovSup_zero_beta`,
  `Papers.arxiv_2106_11874.continuous_lyapunovSup`,
  `Papers.arxiv_2106_11874.tendsto_lyapunovSup_zero_beta`: Proposition 3(i)
  (``), $\lim_{\beta \to 0} \lambda(\rho, \beta) = \lambda(\rho, 0) =
  \log(\rho + 1)$.
* `Papers.arxiv_2106_11874.prop_bounds_stationaryOU`: Proposition 3(ii) (``,
  ``), $\underline{\lambda}(\rho,\beta) \le \lambda(\rho,\beta) \le
  \bar{\lambda}(\rho,\beta)$.
* `Papers.arxiv_2106_11874.prop_bounds_zeroInitOU`,
  `Papers.arxiv_2106_11874.kacEigenvalue2_lt_kacEigenvalue1`,
  `Papers.arxiv_2106_11874.ouMeanKernel2_small_a_bound`,
  `Papers.arxiv_2106_11874.tendsto_ouMeanKernel2_zero`: Remark 4 (`paper.tex:459-471`)
  zero-initialized OU bounds and $k_2(a) = \frac{1}{3} - \frac{1}{4}a + O(a^2)$.
* `Papers.arxiv_2106_11874.lyapunovSup_lt_weak`,
  `Papers.arxiv_2106_11874.lyapunovVdW_lt_weak`,
  `Papers.arxiv_2106_11874.lyapunovSup_le_weak`,
  `Papers.arxiv_2106_11874.weak_lt_lyapunovVdW`: Remark 5 (`` repaired,
  ``).
* `Papers.arxiv_2106_11874.ouMeanKernel1_large_a_bound`,
  `Papers.arxiv_2106_11874.kacRoot1_large_a_bound`,
  `Papers.arxiv_2106_11874.kacEigenvalue1_large_a_bound`,
  `Papers.arxiv_2106_11874.ouMeanKernel2_large_a_bound`,
  `Papers.arxiv_2106_11874.tendsto_mul_sq_kacEigenvalue2`: Section 4.2 (``,
  ``, ``) large mean-reversion asymptotics as $a \to \infty$.
* `Papers.arxiv_2106_11874.tendsto_kacHelfand_lyapunovSup`: Section 6 (``)
  convergence of the Kac–Helfand scaled variational functional to the van der Waals limit.

## Source correspondence

* `paper.tex` (`arXiv:2106.11874v1`):
  - Section 4 (Proposition 3 ``, ``, ``,
    Remark 4, Remark 5 ``, ``, lines 431–602)
  - Section 4.2 (``, ``, ``, lines 731–766)
  - Section 6 (``, lines 1115–1150)

## Formalization Notes

* In Remark 5 (``, `paper.tex:579`), the weak upper bound is written as
  $k(a)\beta + \log(\rho + 1) > \bar{\lambda}(\rho,\beta) \ge \lambda(\rho,\beta)$; for large
  $\beta > 0$ the first inequality reverses because $\lambda_0(a) > k(a)$ (see
  `Papers.arxiv_2106_11874.erratum_UBweak`), whereas `lyapunovSup_lt_weak` proves the strict
  inequality $\lambda(\rho,\beta) < k(a)\beta + \log(\rho + 1)$ for all $a > 0$, $\rho > 0$, and
  $\beta > 0$.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2106_11874

section PropositionThree

private lemma vdwObjective_zero_eq_one (ρ x : ℝ) :
    vdwObjective 0 ρ 0 x = vdwObjective 1 ρ 0 x := by
  simp [vdwObjective_apply]

private lemma isVdWStationary_zero_beta_sol {ρ : ℝ} (hρ : 0 < ρ) :
    IsVdWStationary 1 ρ 0 (ρ / (ρ + 1)) := by
  rw [isVdWStationary_iff]
  have hpos : 0 < ρ / (ρ + 1) := div_pos hρ (by linarith)
  have hlt : ρ / (ρ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine ⟨⟨hpos, hlt⟩, ?_⟩
  have hratio : (ρ / (ρ + 1)) / (1 - ρ / (ρ + 1)) = ρ := by
    have h1 : 1 - ρ / (ρ + 1) = 1 / (ρ + 1) := by field_simp; ring
    rw [h1]; field_simp
  rw [hratio]; ring

/-- Evaluation of the mean-field functional at `β = 0`: `lyapunovVdW k ρ 0 = log (ρ + 1)` for all
`k : ℝ` and `ρ > 0`. -/
theorem lyapunovVdW_zero_beta (k : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    lyapunovVdW k ρ 0 = Real.log (ρ + 1) := by
  have heq : lyapunovVdW k ρ 0 = lyapunovVdW 1 ρ 0 := by
    rw [lyapunovVdW_def, lyapunovVdW_def]
    congr 1; ext v
    simp only [mem_image, vdwObjective_apply, mul_zero, zero_mul]
  rw [heq]
  have hcw := (prop_CW_subcritical zero_lt_one hρ (by norm_num)).2
    (ρ / (ρ + 1)) (isVdWStationary_zero_beta_sol hρ)
  rw [hcw.2.2.2.2]
  have h1 : 1 - ρ / (ρ + 1) = (ρ + 1)⁻¹ := by field_simp; ring
  rw [h1, Real.log_inv]
  ring

/-- Evaluation of the variational supremum at `β = 0`: for any continuous kernel `K` and `ρ > 0`,
`lyapunovSup K ρ 0 = log (ρ + 1)`. -/
theorem lyapunovSup_zero_beta {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K))
    {ρ : ℝ} (hρ : 0 < ρ) :
    lyapunovSup K ρ 0 = Real.log (ρ + 1) := by
  refine le_antisymm ?_ ?_
  · rw [lyapunovSup_def]
    refine csSup_le ⟨landauFunctional K ρ 0 (fun t ↦ 0 * t),
      ⟨fun t ↦ 0 * t, isAdmissibleProfile_const_mul (by simp), rfl⟩⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
    have hint_g : Integrable (deriv g) μ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hg.intervalIntegrable_deriv
    have hint_ent : Integrable (fun x ↦ ouEntropy (deriv g x)) μ :=
      integrableOn_ouEntropy_deriv hg
    have hae_mem : ∀ᵐ x ∂μ, deriv g x ∈ Icc (0 : ℝ) 1 := by
      dsimp only [μ]; rw [restrict_Ioc_eq_restrict_Icc]; exact hg.ae_deriv_mem
    have hjensen := ouEntropy_convexOn.map_integral_le ouEntropy_continuous.continuousOn
      isClosed_Icc hae_mem hint_g hint_ent
    have hint_val : ∫ x, deriv g x ∂μ = g 1 := by
      dsimp only [μ]; rw [← intervalIntegral.integral_of_le zero_le_one]
      exact hg.integral_deriv_eq (by simp)
    rw [hint_val] at hjensen
    have hle_vdw : vdwObjective 0 ρ 0 (g 1) ≤ lyapunovVdW 0 ρ 0 :=
      vdwObjective_le_lyapunovVdW (hg.mapsTo 1 (by simp))
    rw [lyapunovVdW_zero_beta 0 hρ, vdwObjective_apply] at hle_vdw
    rw [landauFunctional_def, zero_mul, add_zero, intervalIntegral.integral_of_le zero_le_one]
    linarith
  · have hpos : 0 < ρ / (ρ + 1) := div_pos hρ (by linarith)
    have hlt : ρ / (ρ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    rw [lyapunovSup_def]
    have hsup := le_csSup (bddAbove_landauFunctional_image hK ρ 0)
      ⟨fun t ↦ (ρ / (ρ + 1)) * t, isAdmissibleProfile_const_mul ⟨hpos.le, hlt.le⟩, rfl⟩
    rw [landauFunctional_const_mul] at hsup
    have hval : (Real.log ρ * (ρ / (ρ + 1)) +
        0 * (ρ / (ρ + 1)) ^ 2 * ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, K y z) -
        ouEntropy (ρ / (ρ + 1)) = Real.log (ρ + 1) := by
      rw [ouEntropy_eq, show 1 - ρ / (ρ + 1) = (ρ + 1)⁻¹ by field_simp; ring,
        show ρ / (ρ + 1) = ρ * (ρ + 1)⁻¹ by ring,
        Real.log_mul hρ.ne' (inv_ne_zero (by linarith)), Real.log_inv]
      field_simp; ring
    linarith

/-- Continuity of the variational Lyapunov exponent `β ↦ lyapunovSup K ρ β` on `ℝ` for any
continuous kernel `K`. -/
@[continuity, fun_prop]
theorem continuous_lyapunovSup {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K)) (ρ : ℝ) :
    Continuous (fun β ↦ lyapunovSup K ρ β) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) hK.continuousOn
  set C := max M 0
  have hC_nn : 0 ≤ C := le_max_right M 0
  have hdbl_abs : ∀ {g : ℝ → ℝ}, IsAdmissibleProfile g →
      |∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, deriv g y * deriv g z * K y z| ≤ C := by
    intro g hg
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
    have hint := integrableOn_double_kernel hK hg hg
    rw [IntegrableOn, ← Measure.prod_restrict] at hint
    have hae_mem : ∀ᵐ y ∂μ, deriv g y ∈ Icc (0 : ℝ) 1 := by
      dsimp only [μ]; rw [restrict_Ioc_eq_restrict_Icc]; exact hg.ae_deriv_mem
    have hmem_Ioc : ∀ᵐ y ∂μ, y ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    have hae_bd : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ),
        ‖deriv g p.1 * deriv g p.2 * K p.1 p.2‖ ≤ C := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_mem,
        Measure.quasiMeasurePreserving_snd.ae hae_mem,
        Measure.quasiMeasurePreserving_fst.ae hmem_Ioc,
        Measure.quasiMeasurePreserving_snd.ae hmem_Ioc] with p hd1 hd2 hp1 hp2
      have hK_bd : |K p.1 p.2| ≤ C := by
        have h1 := hM p ⟨Ioc_subset_Icc_self hp1, Ioc_subset_Icc_self hp2⟩
        rw [Function.uncurry_apply_pair, Real.norm_eq_abs] at h1
        exact h1.trans (le_max_left M 0)
      have hprod_le : deriv g p.1 * deriv g p.2 ≤ 1 :=
        (mul_le_of_le_one_left hd2.1 hd1.2).trans hd2.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hd1.1 hd2.1)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hprod_le).trans hK_bd
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    rw [← integral_prod _ hint, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hint.norm (integrable_const C) hae_bd).trans_eq (by simp))
  have hhalf : ∀ b₁ b₂ : ℝ, lyapunovSup K ρ b₁ ≤ lyapunovSup K ρ b₂ + C * |b₁ - b₂| := by
    intro b₁ b₂
    rw [lyapunovSup_def]
    refine csSup_le ⟨landauFunctional K ρ b₁ (fun t ↦ 0 * t),
      ⟨fun t ↦ 0 * t, isAdmissibleProfile_const_mul (by simp), rfl⟩⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    have hsup2 : landauFunctional K ρ b₂ g ≤ lyapunovSup K ρ b₂ := by
      rw [lyapunovSup_def]
      exact le_csSup (bddAbove_landauFunctional_image hK ρ b₂) ⟨g, hg, rfl⟩
    set I := ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, deriv g y * deriv g z * K y z
    have hdiff : landauFunctional K ρ b₁ g - landauFunctional K ρ b₂ g = (b₁ - b₂) * I := by
      rw [landauFunctional_def, landauFunctional_def]; ring
    have hprod_le : (b₁ - b₂) * I ≤ C * |b₁ - b₂| := by
      calc (b₁ - b₂) * I ≤ |(b₁ - b₂) * I| := le_abs_self _
        _ = |b₁ - b₂| * |I| := abs_mul _ _
        _ ≤ |b₁ - b₂| * C := mul_le_mul_of_nonneg_left (hdbl_abs hg) (abs_nonneg _)
        _ = C * |b₁ - b₂| := mul_comm _ _
    linarith
  refine continuous_iff_continuousAt.mpr fun b₀ ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε / (C + 1), div_pos hε (by positivity), ?_⟩
  intro b hb
  rw [Real.dist_eq] at hb ⊢
  have habs : |lyapunovSup K ρ b - lyapunovSup K ρ b₀| ≤ C * |b - b₀| :=
    abs_sub_le_iff.mpr ⟨by linarith [hhalf b b₀],
      by have := hhalf b₀ b; rw [abs_sub_comm] at this; linarith⟩
  calc |lyapunovSup K ρ b - lyapunovSup K ρ b₀|
      ≤ C * |b - b₀| := habs
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hb.le hC_nn
    _ < (C + 1) * (ε / (C + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one C) (div_pos hε (by positivity))
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Small-volatility limit `lim_{β → 0} lyapunovSup K ρ β = log (ρ + 1)` for any continuous
kernel `K` and fugacity `ρ > 0`. -/
theorem tendsto_lyapunovSup_zero_beta {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K))
    {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun β ↦ lyapunovSup K ρ β) (nhds 0) (nhds (Real.log (ρ + 1))) := by
  simpa only [lyapunovSup_zero_beta hK hρ] using
    (continuous_lyapunovSup hK ρ).continuousAt (x := 0) |>.tendsto

/-- General mean-field sandwich for any continuous kernel `K` satisfying a quadratic-form bound
`k_hi` and having mean value `k_lo = ∫_0^1 ∫_0^1 K(y, z) dz dy`, for `β ≥ 0`. -/
theorem lyapunovVdW_le_lyapunovSup_le_lyapunovVdW {K : ℝ → ℝ → ℝ}
    (hK : Continuous (Function.uncurry K)) {ρ β k_lo k_hi : ℝ} (hβ : 0 ≤ β)
    (hk_lo : k_lo = ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, K y z)
    (hquad : ∀ φ : ℝ → ℝ, IntegrableOn φ (Ioc 0 1) volume →
      IntegrableOn (fun x ↦ φ x ^ 2) (Ioc 0 1) volume →
      |∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, φ y * φ z * K y z| ≤
        k_hi * ∫ y in (0 : ℝ)..1, φ y ^ 2) :
    lyapunovVdW k_lo ρ β ≤ lyapunovSup K ρ β ∧ lyapunovSup K ρ β ≤ lyapunovVdW k_hi ρ β := by
  constructor
  · rw [lyapunovVdW_def]
    refine csSup_le (Set.Nonempty.image _ ⟨0, by simp⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [vdwObjective_eq_landauFunctional hk_lo ρ β x, lyapunovSup_def]
    exact le_csSup (bddAbove_landauFunctional_image hK ρ β)
      ⟨fun t ↦ x * t, isAdmissibleProfile_const_mul hx, rfl⟩
  · rw [lyapunovSup_def]
    refine csSup_le ⟨landauFunctional K ρ β (fun t ↦ 0 * t),
      ⟨fun t ↦ 0 * t, isAdmissibleProfile_const_mul (by simp), rfl⟩⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    have hd1 : IntegrableOn (deriv g) (Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hg.intervalIntegrable_deriv
    have hae_mem : ∀ᵐ y ∂(volume.restrict (Ioc (0 : ℝ) 1)), deriv g y ∈ Icc (0 : ℝ) 1 := by
      rw [restrict_Ioc_eq_restrict_Icc]; exact hg.ae_deriv_mem
    have hd2 : IntegrableOn (fun y ↦ (deriv g y) ^ 2) (Ioc 0 1) volume := by
      refine ⟨hd1.aestronglyMeasurable.pow 2, HasFiniteIntegral.of_bounded (C := 1) ?_⟩
      filter_upwards [hae_mem] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [hy.1, hy.2]
    have hq := (le_abs_self _).trans (hquad (deriv g) hd1 hd2)
    have hmul : β * (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, deriv g y * deriv g z * K y z) ≤
        β * (k_hi * ∫ y in (0 : ℝ)..1, (deriv g y) ^ 2) :=
      mul_le_mul_of_nonneg_left hq hβ
    have hg1 : Real.log ρ * g 1 = ∫ y in (0 : ℝ)..1, Real.log ρ * deriv g y := by
      rw [← hg.integral_deriv_eq (by simp), intervalIntegral.integral_const_mul]
    have hint_comb : (∫ y in (0 : ℝ)..1, Real.log ρ * deriv g y) +
        β * (k_hi * ∫ y in (0 : ℝ)..1, (deriv g y) ^ 2) -
        ∫ y in (0 : ℝ)..1, ouEntropy (deriv g y) =
        ∫ y in (0 : ℝ)..1, vdwObjective k_hi ρ β (deriv g y) := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      have h1 : Integrable (fun y ↦ Real.log ρ * deriv g y) (volume.restrict (Ioc 0 1)) :=
        hd1.const_mul (Real.log ρ)
      have h2 : Integrable (fun y ↦ k_hi * β * (deriv g y) ^ 2) (volume.restrict (Ioc 0 1)) :=
        hd2.const_mul (k_hi * β)
      have h3 : Integrable (fun y ↦ ouEntropy (deriv g y)) (volume.restrict (Ioc 0 1)) :=
        integrableOn_ouEntropy_deriv hg
      have h2' : β * (k_hi * ∫ a in Ioc (0 : ℝ) 1, (deriv g a) ^ 2) =
          ∫ a in Ioc (0 : ℝ) 1, k_hi * β * (deriv g a) ^ 2 := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y ↦ by ring)
      have h12 : (∫ y in Ioc (0 : ℝ) 1, Real.log ρ * deriv g y) +
          (∫ y in Ioc (0 : ℝ) 1, k_hi * β * (deriv g y) ^ 2) =
          ∫ y in Ioc (0 : ℝ) 1, (Real.log ρ * deriv g y + k_hi * β * (deriv g y) ^ 2) :=
        (integral_add h1 h2).symm
      have h123 : (∫ y in Ioc (0 : ℝ) 1, (Real.log ρ * deriv g y + k_hi * β * (deriv g y) ^ 2)) -
          ∫ y in Ioc (0 : ℝ) 1, ouEntropy (deriv g y) =
          ∫ y in Ioc (0 : ℝ) 1, (Real.log ρ * deriv g y + k_hi * β * (deriv g y) ^ 2 -
            ouEntropy (deriv g y)) :=
        (integral_sub (h1.add h2) h3).symm
      rw [h2', h12, h123]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [vdwObjective_apply]
    have hpoint : ∫ y in (0 : ℝ)..1, vdwObjective k_hi ρ β (deriv g y) ≤ lyapunovVdW k_hi ρ β := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      have hint_obj : Integrable (fun y ↦ vdwObjective k_hi ρ β (deriv g y))
          (volume.restrict (Ioc 0 1)) :=
        (((hd1.const_mul (Real.log ρ)).add (hd2.const_mul (k_hi * β))).sub
          (integrableOn_ouEntropy_deriv hg)).congr
          (ae_of_all _ fun y ↦ (vdwObjective_apply k_hi ρ β (deriv g y)).symm)
      have hconst : Integrable (fun _ : ℝ ↦ lyapunovVdW k_hi ρ β) (volume.restrict (Ioc 0 1)) :=
        integrableOn_const (hs := by simp [Real.volume_Ioc])
      calc ∫ y in Ioc (0 : ℝ) 1, vdwObjective k_hi ρ β (deriv g y)
          ≤ ∫ _ in Ioc (0 : ℝ) 1, lyapunovVdW k_hi ρ β :=
            integral_mono_ae hint_obj hconst
              (hae_mem.mono fun y hy ↦ vdwObjective_le_lyapunovVdW hy)
        _ = lyapunovVdW k_hi ρ β := by simp [Measure.real, Real.volume_Ioc]
    rw [landauFunctional_def]
    linarith

/-- Mean-field lower and upper bounds for the stationary Ornstein–Uhlenbeck kernel `ouKernel1 a`:
for `a > 0`, `ρ > 0`, and `β ≥ 0`,
`lyapunovVdW (ouMeanKernel1 a) ρ β ≤ lyapunovSup (ouKernel1 a) ρ β ≤
lyapunovVdW (kacEigenvalue1 a) ρ β`. -/
theorem prop_bounds_stationaryOU {a ρ β : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hβ : 0 ≤ β) :
    lyapunovVdW (ouMeanKernel1 a) ρ β ≤ lyapunovSup (ouKernel1 a) ρ β ∧
      lyapunovSup (ouKernel1 a) ρ β ≤ lyapunovVdW (kacEigenvalue1 a) ρ β := by
  rw [← Real.exp_log hρ]
  exact lyapunovVdW_le_lyapunovSup_le_lyapunovVdW (continuous_ouKernel1 a) hβ (ouMeanKernel1_def a)
    (fun _ h1 h2 ↦ ouKernel1_quad_le ha h1 h2)

/-- Mean-field lower and upper bounds for the zero-initialized Ornstein–Uhlenbeck kernel
`ouKernel2 a` when `a > 0`, `ρ > 0`, and `β ≥ 0`. -/
theorem prop_bounds_zeroInitOU {a ρ β : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hβ : 0 ≤ β) :
    lyapunovVdW (ouMeanKernel2 a) ρ β ≤ lyapunovSup (ouKernel2 a) ρ β ∧
      lyapunovSup (ouKernel2 a) ρ β ≤ lyapunovVdW (kacEigenvalue2 a) ρ β := by
  rw [← Real.exp_log hρ]
  exact lyapunovVdW_le_lyapunovSup_le_lyapunovVdW (continuous_ouKernel2 a) hβ (ouMeanKernel2_def a)
    (fun _ h1 h2 ↦ ouKernel2_quad_le ha h1 h2)

end PropositionThree

section RemarksFourAndFive

/-- Strict ordering `kacEigenvalue2 a < kacEigenvalue1 a` between the largest eigenvalues of the
zero-initialized and stationary OU kernels for `a > 0`. -/
theorem kacEigenvalue2_lt_kacEigenvalue1 {a : ℝ} (ha : 0 < a) :
    kacEigenvalue2 a < kacEigenvalue1 a := by
  have hy1 := kacRoot1_spec ha
  have hy2 := kacRoot2_spec ha
  have hk2_pos : 0 < kacRoot2 a := lt_trans (by positivity) hy2.1.1
  have hroot_lt : kacRoot1 a < kacRoot2 a := by
    by_contra hle; rw [not_lt] at hle
    have hhalf_pos : 0 < a * kacRoot2 a / 2 := by positivity
    have hhalf_lt : a * kacRoot2 a / 2 < Real.pi / 2 := by
      have : a * kacRoot2 a < Real.pi := (lt_div_iff₀' ha).mp hy2.1.2; linarith
    have hsin_pos : 0 < Real.sin (a * kacRoot2 a / 2) :=
      Real.sin_pos_of_pos_of_lt_pi hhalf_pos (hhalf_lt.trans (by linarith [Real.pi_pos]))
    have hcos_pos : 0 < Real.cos (a * kacRoot2 a / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhalf_lt⟩
    let g : ℝ → ℝ := fun y ↦ y * Real.sin (a * y / 2) - Real.cos (a * y / 2)
    have hg_deriv : ∀ y : ℝ, HasDerivAt g
        ((1 + a / 2) * Real.sin (a * y / 2) + (a / 2) * y * Real.cos (a * y / 2)) y := fun y ↦
      let harg := ((hasDerivAt_id y).const_mul a).div_const 2
      (((hasDerivAt_id y).fun_mul harg.sin).fun_sub harg.cos).congr_deriv (by dsimp only [id]; ring)
    have hg_mono : StrictMonoOn g (Icc 0 (Real.pi / a)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / a))
        (by fun_prop : Continuous g).continuousOn fun y hy ↦ ?_
      rw [interior_Icc] at hy; rw [(hg_deriv y).deriv]
      have hlt' : a * y / 2 < Real.pi / 2 := by
        have : a * y < Real.pi := (lt_div_iff₀' ha).mp hy.2; linarith
      have hs : 0 < Real.sin (a * y / 2) := Real.sin_pos_of_pos_of_lt_pi
        (by have : 0 < y := hy.1; positivity) (hlt'.trans (by linarith [Real.pi_pos]))
      have hc : 0 < Real.cos (a * y / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_pos ha hy.1, Real.pi_pos], hlt'⟩
      have hy0 : 0 < y := hy.1; positivity
    have h2_mem : kacRoot2 a ∈ Icc 0 (Real.pi / a) := ⟨hk2_pos.le, hy2.1.2.le⟩
    have h1_mem : kacRoot1 a ∈ Icc 0 (Real.pi / a) := ⟨hy1.1.1.le, hy1.1.2.le⟩
    have hg_le : g (kacRoot2 a) ≤ g (kacRoot1 a) := hg_mono.monotoneOn h2_mem h1_mem hle
    have hg1_zero : g (kacRoot1 a) = 0 := sub_eq_zero.mpr hy1.2
    have hsin2 : Real.sin (a * kacRoot2 a) =
        2 * Real.sin (a * kacRoot2 a / 2) * Real.cos (a * kacRoot2 a / 2) := by
      simpa [two_mul, add_halves] using Real.sin_two_mul (a * kacRoot2 a / 2)
    have hcos2 : Real.cos (a * kacRoot2 a) =
        Real.cos (a * kacRoot2 a / 2) ^ 2 - Real.sin (a * kacRoot2 a / 2) ^ 2 := by
      simpa [two_mul, add_halves] using Real.cos_two_mul' (a * kacRoot2 a / 2)
    have hid := hy2.2
    rw [hsin2, hcos2] at hid
    have hprod_pos : 0 < Real.cos (a * kacRoot2 a / 2) *
        (kacRoot2 a * Real.sin (a * kacRoot2 a / 2) - Real.cos (a * kacRoot2 a / 2)) := by
      nlinarith [sq_pos_of_pos hsin_pos, sq_pos_of_pos hcos_pos,
        mul_pos hk2_pos (sq_pos_of_pos hsin_pos)]
    have hg2_pos : 0 < g (kacRoot2 a) :=
      pos_of_mul_pos_right hprod_pos hcos_pos.le
    linarith
  rw [kacEigenvalue2_def, kacEigenvalue1_def]
  have hsq : kacRoot1 a ^ 2 < kacRoot2 a ^ 2 := sq_lt_sq' (by linarith [hy1.1.1]) hroot_lt
  exact div_lt_div_of_pos_left zero_lt_one (by positivity)
    (mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos ha))

private lemma hasDerivAt_exp_neg (c t : ℝ) :
    HasDerivAt (fun u ↦ c * Real.exp (-u)) (-c * Real.exp (-t)) t :=
  ((hasDerivAt_neg t).exp.const_mul c).congr_deriv (by ring)

private lemma hasDerivAt_exp_neg_two (c t : ℝ) :
    HasDerivAt (fun u ↦ c * Real.exp (-2 * u)) (-2 * c * Real.exp (-2 * t)) t := by
  have hd : HasDerivAt (fun u : ℝ ↦ -2 * u) (-2) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
  exact (hd.exp.const_mul c).congr_deriv (by ring)

/-- Non-asymptotic small-`a` Taylor bound `|k₂(a) - (1 / 3 - a / 4)| ≤ (2 / 15) * a ^ 2` for the
zero-initialized OU mean kernel when `a > 0`. -/
theorem ouMeanKernel2_small_a_bound {a : ℝ} (ha : 0 < a) :
    |ouMeanKernel2 a - (1 / 3 - a / 4)| ≤ (2 / 15) * a ^ 2 := by
  let f0 : ℝ → ℝ := fun t ↦ 2 * t - 3 + 4 * Real.exp (-t) - Real.exp (-2 * t)
  let f1 : ℝ → ℝ := fun t ↦ 2 - 4 * Real.exp (-t) + 2 * Real.exp (-2 * t)
  let f2 : ℝ → ℝ := fun t ↦ 4 * Real.exp (-t) - 4 * Real.exp (-2 * t)
  let f3 : ℝ → ℝ := fun t ↦ -4 * Real.exp (-t) + 8 * Real.exp (-2 * t)
  let f4 : ℝ → ℝ := fun t ↦ 4 * Real.exp (-t) - 16 * Real.exp (-2 * t)
  let f5 : ℝ → ℝ := fun t ↦ -4 * Real.exp (-t) + 32 * Real.exp (-2 * t)
  have hd01 : ∀ t : ℝ, HasDerivAt f0 (f1 t) t := fun t ↦
    (((((hasDerivAt_id t).const_mul 2).sub_const 3).fun_add (hasDerivAt_exp_neg 4 t)).fun_sub
      (by simpa only [one_mul] using hasDerivAt_exp_neg_two 1 t)).congr_deriv
      (show 2 * 1 + -4 * Real.exp (-t) - -2 * 1 * Real.exp (-2 * t) = f1 t by
        dsimp only [f1]; ring)
  have hd12 : ∀ t : ℝ, HasDerivAt f1 (f2 t) t := fun t ↦
    (((hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_exp_neg 4 t)).fun_add
      (hasDerivAt_exp_neg_two 2 t)).congr_deriv (by dsimp only [f2]; ring)
  have hd23 : ∀ t : ℝ, HasDerivAt f2 (f3 t) t := fun t ↦
    ((hasDerivAt_exp_neg 4 t).fun_sub (hasDerivAt_exp_neg_two 4 t)).congr_deriv
      (by dsimp only [f3]; ring)
  have hd34 : ∀ t : ℝ, HasDerivAt f3 (f4 t) t := fun t ↦
    ((hasDerivAt_exp_neg (-4) t).fun_add (hasDerivAt_exp_neg_two 8 t)).congr_deriv
      (by dsimp only [f4]; ring)
  have hd45 : ∀ t : ℝ, HasDerivAt f4 (f5 t) t := fun t ↦
    ((hasDerivAt_exp_neg 4 t).fun_sub (hasDerivAt_exp_neg_two 16 t)).congr_deriv
      (by dsimp only [f5]; ring)
  have hf5_bd : ∀ t ∈ Ici (0 : ℝ), -4 ≤ f5 t ∧ f5 t ≤ 32 := fun t ht ↦ by
    have he1 : 0 < Real.exp (-t) := Real.exp_pos _
    have he2 : 0 < Real.exp (-2 * t) := Real.exp_pos _
    have he1_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp ht])
    have he2_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp ht])
    dsimp only [f5]; constructor <;> linarith
  have hf4_bd : ∀ t ∈ Ici (0 : ℝ), -12 - 4 * t ≤ f4 t ∧ f4 t ≤ -12 + 32 * t := fun t ht ↦ by
    refine ⟨?_, ?_⟩
    · have hm : MonotoneOn (fun u ↦ f4 u - (-12 - 4 * u)) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
          (fun u _ ↦ ((hd45 u).fun_sub ((hasDerivAt_const u (-12 : ℝ)).fun_sub
            ((hasDerivAt_id u).const_mul 4))).differentiableAt.differentiableWithinAt)
          fun u hu ↦ by
            rw [interior_Ici] at hu
            have hdu : HasDerivAt (fun s ↦ f4 s - (-12 - 4 * s)) (f5 u + 4) u := by
              convert (hd45 u).fun_sub
                ((hasDerivAt_const u (-12 : ℝ)).fun_sub ((hasDerivAt_id u).const_mul 4)) using 1
              · ext s; dsimp only [id]
              · ring
            rw [hdu.deriv]; linarith [(hf5_bd u (Ioi_subset_Ici_self hu)).1]
      have h0 := hm (mem_Ici.mpr le_rfl) ht ht
      simp only [f4, neg_zero, Real.exp_zero, mul_one, mul_zero] at h0
      linarith
    · have hm : MonotoneOn (fun u ↦ (-12 + 32 * u) - f4 u) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
          (fun u _ ↦ (((hasDerivAt_const u (-12 : ℝ)).fun_add
            ((hasDerivAt_id u).const_mul 32)).fun_sub
            (hd45 u)).differentiableAt.differentiableWithinAt)
          fun u hu ↦ by
            rw [interior_Ici] at hu
            have hdu : HasDerivAt (fun s ↦ (-12 + 32 * s) - f4 s) (32 - f5 u) u := by
              convert ((hasDerivAt_const u (-12 : ℝ)).fun_add
                ((hasDerivAt_id u).const_mul 32)).fun_sub (hd45 u) using 1
              · ext s; dsimp only [id]
              · ring
            rw [hdu.deriv]; linarith [(hf5_bd u (Ioi_subset_Ici_self hu)).2]
      have h0 := hm (mem_Ici.mpr le_rfl) ht ht
      simp only [f4, neg_zero, Real.exp_zero, mul_one, mul_zero] at h0
      linarith
  have hf3_bd : ∀ t ∈ Ici (0 : ℝ), 4 - 12 * t - 2 * t ^ 2 ≤ f3 t ∧
      f3 t ≤ 4 - 12 * t + 16 * t ^ 2 := fun t ht ↦ by
    refine ⟨?_, ?_⟩
    · have hd : ∀ u : ℝ, HasDerivAt (fun s ↦ f3 s - (4 - 12 * s - 2 * s ^ 2))
          (f4 u - (-12 - 4 * u)) u := fun u ↦
        ((hd34 u).fun_sub (((hasDerivAt_const u (4 : ℝ)).fun_sub
          ((hasDerivAt_id u).const_mul 12)).fun_sub ((hasDerivAt_pow 2 u).const_mul 2))).congr_deriv
          (by simp; ring)
      have hm : MonotoneOn (fun s ↦ f3 s - (4 - 12 * s - 2 * s ^ 2)) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
          (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
          fun u hu ↦ by
            rw [interior_Ici] at hu; rw [(hd u).deriv]
            linarith [(hf4_bd u (Ioi_subset_Ici_self hu)).1]
      have h0 := hm (mem_Ici.mpr le_rfl) ht ht
      simp only [f3, neg_zero, Real.exp_zero, mul_one, mul_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
      linarith
    · have hd : ∀ u : ℝ, HasDerivAt (fun s ↦ (4 - 12 * s + 16 * s ^ 2) - f3 s)
          ((-12 + 32 * u) - f4 u) u := fun u ↦
        ((((hasDerivAt_const u (4 : ℝ)).fun_sub ((hasDerivAt_id u).const_mul 12)).fun_add
          ((hasDerivAt_pow 2 u).const_mul 16)).fun_sub (hd34 u)).congr_deriv (by simp; ring)
      have hm : MonotoneOn (fun s ↦ (4 - 12 * s + 16 * s ^ 2) - f3 s) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
          (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
          fun u hu ↦ by
            rw [interior_Ici] at hu; rw [(hd u).deriv]
            linarith [(hf4_bd u (Ioi_subset_Ici_self hu)).2]
      have h0 := hm (mem_Ici.mpr le_rfl) ht ht
      simp only [f3, neg_zero, Real.exp_zero, mul_one, mul_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
      linarith
  have hf2_bd : ∀ t ∈ Ici (0 : ℝ), 4 * t - 6 * t ^ 2 - (2 / 3 : ℝ) * t ^ 3 ≤ f2 t ∧
      f2 t ≤ 4 * t - 6 * t ^ 2 + (16 / 3 : ℝ) * t ^ 3 := fun t ht ↦ by
    refine ⟨?_, ?_⟩
    · have hd : ∀ u : ℝ, HasDerivAt (fun s ↦ f2 s - (4 * s - 6 * s ^ 2 - (2 / 3 : ℝ) * s ^ 3))
          (f3 u - (4 - 12 * u - 2 * u ^ 2)) u := fun u ↦
        ((hd23 u).fun_sub ((((hasDerivAt_id u).const_mul 4).fun_sub
          ((hasDerivAt_pow 2 u).const_mul 6)).fun_sub
          ((hasDerivAt_pow 3 u).const_mul (2 / 3)))).congr_deriv (by simp; ring)
      have hm : MonotoneOn (fun s ↦ f2 s - (4 * s - 6 * s ^ 2 - (2 / 3 : ℝ) * s ^ 3)) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
          (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
          fun u hu ↦ by
            rw [interior_Ici] at hu; rw [(hd u).deriv]
            linarith [(hf3_bd u (Ioi_subset_Ici_self hu)).1]
      have h0 := hm (mem_Ici.mpr le_rfl) ht ht
      simp only [f2, neg_zero, Real.exp_zero, mul_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] at h0
      linarith
    · have hd : ∀ u : ℝ, HasDerivAt (fun s ↦ (4 * s - 6 * s ^ 2 + (16 / 3 : ℝ) * s ^ 3) - f2 s)
          ((4 - 12 * u + 16 * u ^ 2) - f3 u) u := fun u ↦
        (((((hasDerivAt_id u).const_mul 4).fun_sub ((hasDerivAt_pow 2 u).const_mul 6)).fun_add
          ((hasDerivAt_pow 3 u).const_mul (16 / 3))).fun_sub (hd23 u)).congr_deriv (by simp; ring)
      have hm : MonotoneOn (fun s ↦ (4 * s - 6 * s ^ 2 + (16 / 3 : ℝ) * s ^ 3) - f2 s) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
          (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
          fun u hu ↦ by
            rw [interior_Ici] at hu; rw [(hd u).deriv]
            linarith [(hf3_bd u (Ioi_subset_Ici_self hu)).2]
      have h0 := hm (mem_Ici.mpr le_rfl) ht ht
      simp only [f2, neg_zero, Real.exp_zero, mul_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] at h0
      linarith
  have hf1_bd : ∀ t ∈ Ici (0 : ℝ), 2 * t ^ 2 - 2 * t ^ 3 - (1 / 6 : ℝ) * t ^ 4 ≤ f1 t ∧
      f1 t ≤ 2 * t ^ 2 - 2 * t ^ 3 + (4 / 3 : ℝ) * t ^ 4 := fun t ht ↦ by
    refine ⟨?_, ?_⟩
    · have hd : ∀ u : ℝ, HasDerivAt (fun s ↦ f1 s - (2 * s ^ 2 - 2 * s ^ 3 - (1 / 6 : ℝ) * s ^ 4))
          (f2 u - (4 * u - 6 * u ^ 2 - (2 / 3 : ℝ) * u ^ 3)) u := fun u ↦
        ((hd12 u).fun_sub ((((hasDerivAt_pow 2 u).const_mul 2).fun_sub
          ((hasDerivAt_pow 3 u).const_mul 2)).fun_sub
          ((hasDerivAt_pow 4 u).const_mul (1 / 6)))).congr_deriv (by simp; ring)
      have hm : MonotoneOn (fun s ↦ f1 s - (2 * s ^ 2 - 2 * s ^ 3 - (1 / 6 : ℝ) * s ^ 4)) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
          (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
          fun u hu ↦ by
            rw [interior_Ici] at hu; rw [(hd u).deriv]
            linarith [(hf2_bd u (Ioi_subset_Ici_self hu)).1]
      have h0 := hm (mem_Ici.mpr le_rfl) ht ht
      simp only [f1, neg_zero, Real.exp_zero, mul_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] at h0
      linarith
    · have hd : ∀ u : ℝ, HasDerivAt (fun s ↦ (2 * s ^ 2 - 2 * s ^ 3 + (4 / 3 : ℝ) * s ^ 4) - f1 s)
          ((4 * u - 6 * u ^ 2 + (16 / 3 : ℝ) * u ^ 3) - f2 u) u := fun u ↦
        (((((hasDerivAt_pow 2 u).const_mul 2).fun_sub ((hasDerivAt_pow 3 u).const_mul 2)).fun_add
          ((hasDerivAt_pow 4 u).const_mul (4 / 3))).fun_sub (hd12 u)).congr_deriv (by simp; ring)
      have hm : MonotoneOn (fun s ↦ (2 * s ^ 2 - 2 * s ^ 3 + (4 / 3 : ℝ) * s ^ 4) - f1 s) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
          (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
          fun u hu ↦ by
            rw [interior_Ici] at hu; rw [(hd u).deriv]
            linarith [(hf2_bd u (Ioi_subset_Ici_self hu)).2]
      have h0 := hm (mem_Ici.mpr le_rfl) ht ht
      simp only [f1, neg_zero, Real.exp_zero, mul_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] at h0
      linarith
  have hf0_lo : (2 / 3 : ℝ) * a ^ 3 - (1 / 2 : ℝ) * a ^ 4 - (1 / 30 : ℝ) * a ^ 5 ≤ f0 a := by
    have hd : ∀ u : ℝ, HasDerivAt
        (fun s ↦ f0 s - ((2 / 3 : ℝ) * s ^ 3 - (1 / 2 : ℝ) * s ^ 4 - (1 / 30 : ℝ) * s ^ 5))
        (f1 u - (2 * u ^ 2 - 2 * u ^ 3 - (1 / 6 : ℝ) * u ^ 4)) u := fun u ↦
      ((hd01 u).fun_sub ((((hasDerivAt_pow 3 u).const_mul (2 / 3)).fun_sub
        ((hasDerivAt_pow 4 u).const_mul (1 / 2))).fun_sub
        ((hasDerivAt_pow 5 u).const_mul (1 / 30)))).congr_deriv (by simp; ring)
    have hm : MonotoneOn
        (fun s ↦ f0 s - ((2 / 3 : ℝ) * s ^ 3 - (1 / 2 : ℝ) * s ^ 4 - (1 / 30 : ℝ) * s ^ 5))
        (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
        fun u hu ↦ by
          rw [interior_Ici] at hu; rw [(hd u).deriv]
          linarith [(hf1_bd u (Ioi_subset_Ici_self hu)).1]
    have h0 := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ha.le) (mem_Ici.mpr ha.le)
    simp only [f0, mul_zero, neg_zero, Real.exp_zero, mul_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
    linarith
  have hf0_hi : f0 a ≤ (2 / 3 : ℝ) * a ^ 3 - (1 / 2 : ℝ) * a ^ 4 + (4 / 15 : ℝ) * a ^ 5 := by
    have hd : ∀ u : ℝ, HasDerivAt
        (fun s ↦ ((2 / 3 : ℝ) * s ^ 3 - (1 / 2 : ℝ) * s ^ 4 + (4 / 15 : ℝ) * s ^ 5) - f0 s)
        ((2 * u ^ 2 - 2 * u ^ 3 + (4 / 3 : ℝ) * u ^ 4) - f1 u) u := fun u ↦
      (((((hasDerivAt_pow 3 u).const_mul (2 / 3)).fun_sub
        ((hasDerivAt_pow 4 u).const_mul (1 / 2))).fun_add
        ((hasDerivAt_pow 5 u).const_mul (4 / 15))).fun_sub (hd01 u)).congr_deriv (by simp; ring)
    have hm : MonotoneOn
        (fun s ↦ ((2 / 3 : ℝ) * s ^ 3 - (1 / 2 : ℝ) * s ^ 4 + (4 / 15 : ℝ) * s ^ 5) - f0 s)
        (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
        fun u hu ↦ by
          rw [interior_Ici] at hu; rw [(hd u).deriv]
          linarith [(hf1_bd u (Ioi_subset_Ici_self hu)).2]
    have h0 := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ha.le) (mem_Ici.mpr ha.le)
    simp only [f0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      neg_zero, Real.exp_zero, mul_one] at h0
    linarith
  have hk2_eq : ouMeanKernel2 a = f0 a / (2 * a ^ 3) := by
    rw [ouMeanKernel2_eq ha.ne']
    have hexp2 : Real.exp (-a) ^ 2 = Real.exp (-2 * a) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    dsimp only [f0]; linear_combination -hexp2 / (2 * a ^ 3)
  have hden : 0 < 2 * a ^ 3 := by positivity
  rw [hk2_eq, show f0 a / (2 * a ^ 3) - (1 / 3 - a / 4) =
      (f0 a - (2 * a ^ 3) * (1 / 3 - a / 4)) / (2 * a ^ 3) by field_simp [hden.ne'],
    abs_le, le_div_iff₀ hden, div_le_iff₀ hden]
  have ha5_nn : 0 ≤ a ^ 5 := pow_nonneg ha.le 5
  constructor <;> nlinarith [show a ^ 5 = a ^ 2 * a ^ 3 by ring]

/-- Brownian-motion limit `lim_{a → 0⁺} k₂(a) = 1 / 3` of the zero-initialized OU kernel
average. -/
theorem tendsto_ouMeanKernel2_zero :
    Tendsto ouMeanKernel2 (nhdsWithin 0 (Ioi 0)) (nhds (1 / 3)) := by
  have hbound : ∀ᶠ a in nhdsWithin (0 : ℝ) (Ioi 0),
      |ouMeanKernel2 a - 1 / 3| ≤ a / 4 + (2 / 15) * a ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have h1 := ouMeanKernel2_small_a_bound ha
    have ha4 : 0 < a / 4 := div_pos ha (by norm_num)
    have h2 : |ouMeanKernel2 a - 1 / 3| ≤ |ouMeanKernel2 a - (1 / 3 - a / 4)| + a / 4 := by
      have habs : |-(a / 4)| = a / 4 := by rw [abs_neg, abs_of_pos ha4]
      simpa [sub_eq_add_neg, add_assoc, habs] using
        abs_add_le (ouMeanKernel2 a - (1 / 3 - a / 4)) (-(a / 4))
    linarith
  have hlim : Tendsto (fun a : ℝ ↦ a / 4 + (2 / 15) * a ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun a : ℝ ↦ a / 4 + (2 / 15) * a ^ 2) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  simpa using (squeeze_zero_norm'
    (f := fun a : ℝ ↦ ouMeanKernel2 a - 1 / 3) hbound hlim).add_const (1 / 3 : ℝ)

/-- Non-strict weak upper bound `lyapunovSup (ouKernel1 a) ρ β ≤ ouMeanKernel1 a * β + log (ρ + 1)`
for `a > 0`, `ρ > 0`, and `β ≥ 0`. -/
theorem lyapunovSup_le_weak {a ρ β : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hβ : 0 ≤ β) :
    lyapunovSup (ouKernel1 a) ρ β ≤ ouMeanKernel1 a * β + Real.log (ρ + 1) := by
  rw [lyapunovSup_def]
  refine csSup_le ⟨landauFunctional (ouKernel1 a) ρ β (fun t ↦ 0 * t),
    ⟨fun t ↦ 0 * t, isAdmissibleProfile_const_mul (by simp), rfl⟩⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  have h1 : Real.log ρ * g 1 - ∫ x in (0 : ℝ)..1, ouEntropy (deriv g x) ≤ Real.log (ρ + 1) := by
    have h0 := le_csSup (bddAbove_landauFunctional_image (continuous_ouKernel1 a) ρ 0) ⟨g, hg, rfl⟩
    rw [← lyapunovSup_def, lyapunovSup_zero_beta (continuous_ouKernel1 a) hρ,
      landauFunctional_def, zero_mul, add_zero] at h0
    exact h0
  have hint_prod := integrableOn_double_kernel (continuous_ouKernel1 a) hg hg
  have hint_K : Integrable (fun p : ℝ × ℝ ↦ ouKernel1 a p.1 p.2)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have h := integrableOn_double_kernel (continuous_ouKernel1 a)
      (isAdmissibleProfile_const_mul ⟨zero_le_one, le_rfl⟩)
      (isAdmissibleProfile_const_mul ⟨zero_le_one, le_rfl⟩)
    rw [IntegrableOn, ← Measure.prod_restrict] at h
    simpa using h
  rw [IntegrableOn, ← Measure.prod_restrict] at hint_prod
  have hae_mem : ∀ᵐ y ∂(volume.restrict (Ioc (0 : ℝ) 1)), deriv g y ∈ Icc (0 : ℝ) 1 := by
    rw [restrict_Ioc_eq_restrict_Icc]; exact hg.ae_deriv_mem
  have hae_le : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod
      (volume.restrict (Ioc (0 : ℝ) 1))),
      deriv g p.1 * deriv g p.2 * ouKernel1 a p.1 p.2 ≤ ouKernel1 a p.1 p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_mem,
      Measure.quasiMeasurePreserving_snd.ae hae_mem] with p hp1 hp2
    have hprod_le : deriv g p.1 * deriv g p.2 ≤ 1 :=
      (mul_le_of_le_one_left hp2.1 hp1.2).trans hp2.2
    exact mul_le_of_le_one_left (ouKernel1_nonneg ha p.1 p.2) hprod_le
  have hdbl_le : (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
        deriv g y * deriv g z * ouKernel1 a y z) ≤ ouMeanKernel1 a := by
    rw [ouMeanKernel1_def]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    rw [← integral_prod _ hint_prod, ← integral_prod _ hint_K]
    exact integral_mono_ae hint_prod hint_K hae_le
  rw [landauFunctional_def]
  nlinarith

/-- Strict weak upper bound `lyapunovVdW k ρ β < k * β + log (ρ + 1)` for the mean-field
functional whenever `k > 0`, `ρ > 0`, and `β > 0`. -/
theorem lyapunovVdW_lt_weak {k ρ β : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (hβ : 0 < β) :
    lyapunovVdW k ρ β < k * β + Real.log (ρ + 1) := by
  obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_vdwObjective k ρ β
  have hx_ioo := mem_Ioo_of_isMaxOn_vdwObjective hx hmax
  have hle0 : vdwObjective 0 ρ 0 x ≤ Real.log (ρ + 1) := by
    rw [← lyapunovVdW_zero_beta 0 hρ]
    exact vdwObjective_le_lyapunovVdW hx
  rw [lyapunovVdW_eq_of_isMaxOn hx hmax, vdwObjective_apply]
  rw [vdwObjective_apply] at hle0
  have hx2_lt : x ^ 2 < 1 := by nlinarith [hx_ioo.1, hx_ioo.2]
  have hkb_pos : 0 < k * β := mul_pos hk hβ
  nlinarith

/-- Strict weak upper bound `lyapunovSup (ouKernel1 a) ρ β < ouMeanKernel1 a * β + log (ρ + 1)`
for all `a > 0`, `ρ > 0`, and `β > 0`. -/
theorem lyapunovSup_lt_weak {a ρ β : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hβ : 0 < β) :
    lyapunovSup (ouKernel1 a) ρ β < ouMeanKernel1 a * β + Real.log (ρ + 1) := by
  set c₀ : ℝ := Real.exp (-a) / (2 * a)
  have hc₀_pos : 0 < c₀ := div_pos (Real.exp_pos _) (by positivity)
  have hK_ge : ∀ y ∈ Ioc (0 : ℝ) 1, ∀ z ∈ Ioc (0 : ℝ) 1, c₀ ≤ ouKernel1 a y z := by
    intro y hy z hz
    rw [ouKernel1_apply]
    have habs : |y - z| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hz.1]⟩
    have hexp : Real.exp (-a) ≤ Real.exp (-a * |y - z|) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc c₀ = (1 / (2 * a)) * Real.exp (-a) := by dsimp [c₀]; ring
      _ ≤ (1 / (2 * a)) * Real.exp (-a * |y - z|) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  have hsup_le : lyapunovSup (ouKernel1 a) ρ β ≤
      (ouMeanKernel1 a - c₀) * β + lyapunovVdW c₀ ρ β := by
    rw [lyapunovSup_def]
    refine csSup_le ⟨landauFunctional (ouKernel1 a) ρ β (fun t ↦ 0 * t),
      ⟨fun t ↦ 0 * t, isAdmissibleProfile_const_mul (by simp), rfl⟩⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
    have hint_g : Integrable (deriv g) μ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hg.intervalIntegrable_deriv
    have hint_ent : Integrable (fun x ↦ ouEntropy (deriv g x)) μ :=
      integrableOn_ouEntropy_deriv hg
    have hae_mem : ∀ᵐ y ∂μ, deriv g y ∈ Icc (0 : ℝ) 1 := by
      dsimp only [μ]; rw [restrict_Ioc_eq_restrict_Icc]; exact hg.ae_deriv_mem
    have hmem_Ioc : ∀ᵐ y ∂μ, y ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    have hjensen := ouEntropy_convexOn.map_integral_le ouEntropy_continuous.continuousOn
      isClosed_Icc hae_mem hint_g hint_ent
    have hint_val : ∫ x, deriv g x ∂μ = g 1 := by
      dsimp only [μ]; rw [← intervalIntegral.integral_of_le zero_le_one]
      exact hg.integral_deriv_eq (by simp)
    rw [hint_val] at hjensen
    have hint_prod := integrableOn_double_kernel (continuous_ouKernel1 a) hg hg
    rw [IntegrableOn, ← Measure.prod_restrict] at hint_prod
    have hint_K : Integrable (fun p : ℝ × ℝ ↦ ouKernel1 a p.1 p.2) (μ.prod μ) := by
      have h := integrableOn_double_kernel (continuous_ouKernel1 a)
        (isAdmissibleProfile_const_mul ⟨zero_le_one, le_rfl⟩)
        (isAdmissibleProfile_const_mul ⟨zero_le_one, le_rfl⟩)
      rw [IntegrableOn, ← Measure.prod_restrict] at h
      simpa using h
    have hint_dg_prod : Integrable (fun p : ℝ × ℝ ↦ deriv g p.1 * deriv g p.2) (μ.prod μ) := by
      have h := integrableOn_double_kernel (K := fun _ _ ↦ (1 : ℝ)) continuous_const hg hg
      rw [IntegrableOn, ← Measure.prod_restrict] at h
      simpa using h
    have hae_gap : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ),
        c₀ * (1 - deriv g p.1 * deriv g p.2) ≤
          (1 - deriv g p.1 * deriv g p.2) * ouKernel1 a p.1 p.2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_mem,
        Measure.quasiMeasurePreserving_snd.ae hae_mem,
        Measure.quasiMeasurePreserving_fst.ae hmem_Ioc,
        Measure.quasiMeasurePreserving_snd.ae hmem_Ioc] with p hd1 hd2 hp1 hp2
      have hprod_le : deriv g p.1 * deriv g p.2 ≤ 1 :=
        (mul_le_of_le_one_left hd2.1 hd1.2).trans hd2.2
      rw [mul_comm c₀]
      exact mul_le_mul_of_nonneg_left (hK_ge p.1 hp1 p.2 hp2) (sub_nonneg.mpr hprod_le)
    have hgap_int : c₀ * (1 - g 1 ^ 2) ≤
        ouMeanKernel1 a - ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
          deriv g y * deriv g z * ouKernel1 a y z := by
      have hlhs : ∫ p : ℝ × ℝ, c₀ * (1 - deriv g p.1 * deriv g p.2) ∂(μ.prod μ) =
          c₀ * (1 - g 1 ^ 2) := by
        rw [integral_const_mul, integral_sub (integrable_const (1 : ℝ)) hint_dg_prod,
          integral_const, integral_prod_mul]
        simp [hint_val, sq]
      have hrhs : ∫ p : ℝ × ℝ, (1 - deriv g p.1 * deriv g p.2) * ouKernel1 a p.1 p.2 ∂(μ.prod μ) =
          ouMeanKernel1 a - ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
            deriv g y * deriv g z * ouKernel1 a y z := by
        have hfun : (fun p : ℝ × ℝ ↦ (1 - deriv g p.1 * deriv g p.2) * ouKernel1 a p.1 p.2) =
            fun p ↦ ouKernel1 a p.1 p.2 - deriv g p.1 * deriv g p.2 * ouKernel1 a p.1 p.2 :=
          funext fun p ↦ by ring
        rw [hfun, integral_sub hint_K hint_prod, integral_prod _ hint_K,
          integral_prod _ hint_prod, ouMeanKernel1_def]
        simp_rw [intervalIntegral.integral_of_le zero_le_one]
        rfl
      have hint_lhs : Integrable (fun p : ℝ × ℝ ↦ c₀ * (1 - deriv g p.1 * deriv g p.2))
          (μ.prod μ) := ((integrable_const (1 : ℝ)).sub hint_dg_prod).const_mul c₀
      have hint_rhs : Integrable
          (fun p : ℝ × ℝ ↦ (1 - deriv g p.1 * deriv g p.2) * ouKernel1 a p.1 p.2) (μ.prod μ) :=
        (hint_K.sub hint_prod).congr (ae_of_all _ fun p ↦ by dsimp only [Pi.sub_apply]; ring)
      have hmono := integral_mono_ae hint_lhs hint_rhs hae_gap
      linarith
    have hvdw_le : vdwObjective c₀ ρ β (g 1) ≤ lyapunovVdW c₀ ρ β :=
      vdwObjective_le_lyapunovVdW (hg.mapsTo 1 (by simp))
    rw [vdwObjective_apply] at hvdw_le
    rw [landauFunctional_def]
    have hent_eq : ∫ x in (0 : ℝ)..1, ouEntropy (deriv g x) = ∫ x, ouEntropy (deriv g x) ∂μ := by
      dsimp only [μ]; exact intervalIntegral.integral_of_le zero_le_one
    rw [hent_eq]
    nlinarith
  have hlt_vdw := lyapunovVdW_lt_weak hc₀_pos hρ hβ
  linarith

/-- Weak lower bound `k * β + log ρ < lyapunovVdW k ρ β` and exponential form
`ρ * exp (k * β) < exp (lyapunovVdW k ρ β)` for any `k, β : ℝ` and `ρ > 0`. -/
theorem weak_lt_lyapunovVdW (k : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (β : ℝ) :
    k * β + Real.log ρ < lyapunovVdW k ρ β ∧
      ρ * Real.exp (k * β) < Real.exp (lyapunovVdW k ρ β) := by
  obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_vdwObjective k ρ β
  have h1_lt : vdwObjective k ρ β 1 < vdwObjective k ρ β x := by
    refine lt_of_le_of_ne (hmax ⟨zero_le_one, le_rfl⟩) fun heq ↦ ?_
    exact not_isMaxOn_one_vdwObjective k ρ β fun y hy ↦ (hmax hy).trans_eq heq.symm
  rw [lyapunovVdW_eq_of_isMaxOn hx hmax]
  have hval1 : vdwObjective k ρ β 1 = k * β + Real.log ρ := by
    rw [vdwObjective_one]; ring
  have hlt : k * β + Real.log ρ < vdwObjective k ρ β x := by linarith
  refine ⟨hlt, ?_⟩
  calc ρ * Real.exp (k * β) = Real.exp (Real.log ρ) * Real.exp (k * β) := by rw [Real.exp_log hρ]
    _ = Real.exp (k * β + Real.log ρ) := by rw [← Real.exp_add, add_comm]
    _ < Real.exp (vdwObjective k ρ β x) := Real.exp_lt_exp.mpr hlt

end RemarksFourAndFive

section LargeMeanReversionAsymptotics

/-- Exact exponential remainder `k(a) - (1 / a ^ 2 - 1 / a ^ 3) = exp (-a) / a ^ 3` and
bound `|k(a) - (1 / a ^ 2 - 1 / a ^ 3)| ≤ exp (-a)` for `a ≥ 1`. -/
theorem ouMeanKernel1_large_a_bound {a : ℝ} (ha : 0 < a) :
    ouMeanKernel1 a - (1 / a ^ 2 - 1 / a ^ 3) = Real.exp (-a) / a ^ 3 ∧
      (1 ≤ a → |ouMeanKernel1 a - (1 / a ^ 2 - 1 / a ^ 3)| ≤ Real.exp (-a)) := by
  have heq : ouMeanKernel1 a - (1 / a ^ 2 - 1 / a ^ 3) = Real.exp (-a) / a ^ 3 := by
    rw [ouMeanKernel1_eq ha.ne']; field_simp; ring
  refine ⟨heq, fun ha1 ↦ ?_⟩
  rw [heq, abs_of_pos (by positivity)]
  have ha3_ge : 1 ≤ a ^ 3 := one_le_pow₀ ha1
  exact div_le_self (Real.exp_pos _).le ha3_ge

/-- Leading large-`a` asymptotic `lim_{a → ∞} a ^ 2 * ouMeanKernel1 a = 1`. -/
theorem tendsto_mul_sq_ouMeanKernel1 :
    Tendsto (fun a : ℝ ↦ a ^ 2 * ouMeanKernel1 a) atTop (nhds 1) := by
  have hev : ∀ᶠ a : ℝ in atTop,
      a ^ 2 * ouMeanKernel1 a = 1 - 1 / a + Real.exp (-a) / a := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have h1 := (ouMeanKernel1_large_a_bound ha).1
    have hmul : a ^ 2 * (ouMeanKernel1 a - (1 / a ^ 2 - 1 / a ^ 3)) =
        a ^ 2 * (Real.exp (-a) / a ^ 3) := congrArg (a ^ 2 * ·) h1
    have hrhs : a ^ 2 * (Real.exp (-a) / a ^ 3) = Real.exp (-a) / a := by
      field_simp [ha.ne']
    have hlhs : a ^ 2 * (ouMeanKernel1 a - (1 / a ^ 2 - 1 / a ^ 3)) =
        a ^ 2 * ouMeanKernel1 a - (1 - 1 / a) := by
      field_simp [ha.ne']
    linarith
  have h1 : Tendsto (fun a : ℝ ↦ (1 : ℝ) - 1 / a + Real.exp (-a) / a) atTop (nhds 1) := by
    have hinv : Tendsto (fun a : ℝ ↦ 1 / a) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hexp : Tendsto (fun a : ℝ ↦ Real.exp (-a) / a) atTop (nhds 0) := by
      refine squeeze_zero_norm' (f := fun a : ℝ ↦ Real.exp (-a) / a) ?_ hinv
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos ha]
      exact div_le_div_of_nonneg_right
        (Real.exp_le_one_iff.mpr (by linarith)) ha.le
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).add hexp
  exact h1.congr' (hev.mono fun _ h ↦ h.symm)

/-- Exact exponential remainder `k₂(a) - (1 / a ^ 2 - 3 / (2 * a ^ 3))` and bound
`|k₂(a) - (1 / a ^ 2 - 3 / (2 * a ^ 3))| ≤ 2 * exp (-a)` for `a ≥ 1`. -/
theorem ouMeanKernel2_large_a_bound {a : ℝ} (ha : 0 < a) :
    ouMeanKernel2 a - (1 / a ^ 2 - 3 / (2 * a ^ 3)) =
      (4 * Real.exp (-a) - Real.exp (-2 * a)) / (2 * a ^ 3) ∧
      (1 ≤ a → |ouMeanKernel2 a - (1 / a ^ 2 - 3 / (2 * a ^ 3))| ≤ 2 * Real.exp (-a)) := by
  have heq : ouMeanKernel2 a - (1 / a ^ 2 - 3 / (2 * a ^ 3)) =
      (4 * Real.exp (-a) - Real.exp (-2 * a)) / (2 * a ^ 3) := by
    rw [ouMeanKernel2_eq ha.ne']
    have hexp2 : Real.exp (-a) ^ 2 = Real.exp (-(2 * a)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    field_simp; linear_combination -hexp2
  refine ⟨heq, fun ha1 ↦ ?_⟩
  rw [heq, abs_div, abs_of_pos (by positivity : 0 < 2 * a ^ 3)]
  have hexp_pos : 0 < Real.exp (-2 * a) := Real.exp_pos _
  have hexp_le : Real.exp (-2 * a) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  have habs_num : |4 * Real.exp (-a) - Real.exp (-2 * a)| ≤ 4 * Real.exp (-a) := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have ha3_ge : 1 ≤ a ^ 3 := one_le_pow₀ ha1
  calc |4 * Real.exp (-a) - Real.exp (-2 * a)| / (2 * a ^ 3)
      ≤ (4 * Real.exp (-a)) / (2 * a ^ 3) := div_le_div_of_nonneg_right habs_num (by positivity)
    _ = (2 * Real.exp (-a)) / a ^ 3 := by ring
    _ ≤ 2 * Real.exp (-a) := div_le_self (by positivity) ha3_ge

/-- Leading large-`a` asymptotic `lim_{a → ∞} a ^ 2 * ouMeanKernel2 a = 1`. -/
theorem tendsto_mul_sq_ouMeanKernel2 :
    Tendsto (fun a : ℝ ↦ a ^ 2 * ouMeanKernel2 a) atTop (nhds 1) := by
  have hev : ∀ᶠ a : ℝ in atTop,
      a ^ 2 * ouMeanKernel2 a = 1 - 3 / (2 * a) +
        (4 * Real.exp (-a) - Real.exp (-2 * a)) / (2 * a) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have h1 := (ouMeanKernel2_large_a_bound ha).1
    have hmul : a ^ 2 * (ouMeanKernel2 a - (1 / a ^ 2 - 3 / (2 * a ^ 3))) =
        a ^ 2 * ((4 * Real.exp (-a) - Real.exp (-2 * a)) / (2 * a ^ 3)) :=
      congrArg (a ^ 2 * ·) h1
    have hrhs : a ^ 2 * ((4 * Real.exp (-a) - Real.exp (-2 * a)) / (2 * a ^ 3)) =
        (4 * Real.exp (-a) - Real.exp (-2 * a)) / (2 * a) := by
      field_simp [ha.ne']
    have hlhs : a ^ 2 * (ouMeanKernel2 a - (1 / a ^ 2 - 3 / (2 * a ^ 3))) =
        a ^ 2 * ouMeanKernel2 a - (1 - 3 / (2 * a)) := by
      field_simp [ha.ne']
    linarith
  have hinv : Tendsto (fun a : ℝ ↦ 3 / (2 * a)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  have hexp : Tendsto (fun a : ℝ ↦ (4 * Real.exp (-a) - Real.exp (-2 * a)) / (2 * a))
      atTop (nhds 0) := by
    refine squeeze_zero_norm'
      (f := fun a : ℝ ↦ (4 * Real.exp (-a) - Real.exp (-2 * a)) / (2 * a))
      ?_ ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
    dsimp only [id]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < 2 * a)]
    have hexp_pos : 0 < Real.exp (-2 * a) := Real.exp_pos _
    have hexp_le : Real.exp (-2 * a) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
    have hexp1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_of_nonneg (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h1 : Tendsto (fun a : ℝ ↦ 1 - 3 / (2 * a) +
      (4 * Real.exp (-a) - Real.exp (-2 * a)) / (2 * a)) atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).add hexp
  exact h1.congr' (hev.mono fun _ h ↦ h.symm)

/-- Large-`a` limit `lim_{a → ∞} y₀⁽²⁾(a) = 0` of the zero-initialized Kac wavenumber. -/
theorem tendsto_kacRoot2_zero : Tendsto kacRoot2 atTop (nhds 0) := by
  refine squeeze_zero' (g := fun a : ℝ ↦ Real.pi / a) ?_ ?_
    (tendsto_const_nhds.div_atTop tendsto_id)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    exact (lt_trans (by positivity) (kacRoot2_spec ha).1.1).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    exact (kacRoot2_spec ha).1.2.le

/-- Leading large-`a` asymptotic `lim_{a → ∞} a ^ 2 * kacEigenvalue2 a = 1`. -/
theorem tendsto_mul_sq_kacEigenvalue2 :
    Tendsto (fun a : ℝ ↦ a ^ 2 * kacEigenvalue2 a) atTop (nhds 1) := by
  have hev : ∀ᶠ a : ℝ in atTop, a ^ 2 * kacEigenvalue2 a = 1 / (1 + kacRoot2 a ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    rw [kacEigenvalue2_def]; field_simp
  have hlim : Tendsto (fun a : ℝ ↦ 1 / (1 + kacRoot2 a ^ 2)) atTop (nhds 1) := by
    have hsq : Tendsto (fun a : ℝ ↦ 1 + kacRoot2 a ^ 2) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_kacRoot2_zero.pow 2)
    simpa only [one_div, inv_one] using hsq.inv₀ one_ne_zero
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

private lemma kacRoot1_delta_bounds {a : ℝ} (ha : 4 ≤ a) :
    let δ := Real.pi / 2 - a * kacRoot1 a / 2
    0 < δ ∧ δ ≤ Real.pi ^ 2 / (2 * a) ∧
      |δ - Real.pi / (a + 2)| ≤ Real.pi ^ 6 / (8 * a ^ 3) := by
  have ha_pos : 0 < a := by linarith
  have hspec := kacRoot1_spec ha_pos
  have hy_pos : 0 < kacRoot1 a := hspec.1.1
  have hay_lt : a * kacRoot1 a < Real.pi := (lt_div_iff₀' ha_pos).mp hspec.1.2
  dsimp only
  set δ := Real.pi / 2 - a * kacRoot1 a / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt_half : δ < Real.pi / 2 := by dsimp [δ]; linarith [mul_pos ha_pos hy_pos]
  have hsin_eq : Real.sin (a * kacRoot1 a / 2) = Real.cos δ := by
    dsimp [δ]; rw [Real.cos_pi_div_two_sub]
  have hcos_eq : Real.cos (a * kacRoot1 a / 2) = Real.sin δ := by
    dsimp [δ]; rw [Real.sin_pi_div_two_sub]
  have hmaster : a * Real.sin δ = (Real.pi - 2 * δ) * Real.cos δ := by
    have heq := hspec.2
    rw [hsin_eq, hcos_eq] at heq
    have hy_eq : kacRoot1 a = (Real.pi - 2 * δ) / a := by
      dsimp [δ]; field_simp; ring
    rw [hy_eq] at heq
    have hmul := congrArg (· * a) heq
    field_simp at hmul
    linarith
  have hsin_lb1 : (2 / Real.pi) * δ ≤ Real.sin δ :=
    Real.mul_le_sin hδ_pos.le hδ_lt_half.le
  have hcos_le1 : Real.cos δ ≤ 1 := Real.cos_le_one δ
  have hδ_rough : δ ≤ Real.pi ^ 2 / (2 * a) := by
    have h1 : a * ((2 / Real.pi) * δ) ≤ (Real.pi - 2 * δ) * 1 := by
      nlinarith [hmaster, hsin_lb1, hcos_le1, Real.pi_pos]
    rw [le_div_iff₀ (by positivity)]
    have h2 : (2 * a) * δ ≤ Real.pi ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
      have hpi : Real.pi * (a * ((2 / Real.pi) * δ)) = 2 * a * δ := by
        field_simp [Real.pi_pos.ne']
      nlinarith [Real.pi_pos]
    linarith
  have hsin_lb2 : δ - δ ^ 3 / 4 ≤ Real.sin δ := by
    have h1 : δ - δ ^ 3 / 6 ≤ Real.sin δ := by
      have hd3 : ∀ t : ℝ, HasDerivAt (fun u ↦ Real.sin u - (u - u ^ 3 / 6))
          (Real.cos t - (1 - t ^ 2 / 2)) t := fun t ↦
        ((Real.hasDerivAt_sin t).fun_sub
          ((hasDerivAt_id t).fun_sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv
          (by simp; ring)
      have hd2 : ∀ t : ℝ, HasDerivAt (fun u ↦ Real.cos u - (1 - u ^ 2 / 2)) (t - Real.sin t) t :=
        fun t ↦ ((Real.hasDerivAt_cos t).fun_sub
          ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv
          (by simp; ring)
      have hd1 : ∀ t : ℝ, HasDerivAt (fun u ↦ u - Real.sin u) (1 - Real.cos t) t :=
        fun t ↦ (hasDerivAt_id t).fun_sub (Real.hasDerivAt_sin t)
      have hm1 : MonotoneOn (fun u ↦ u - Real.sin u) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
          (fun u _ ↦ (hd1 u).differentiableAt.differentiableWithinAt)
          fun u _ ↦ by rw [(hd1 u).deriv]; linarith [Real.cos_le_one u]
      have hm2 : MonotoneOn (fun u ↦ Real.cos u - (1 - u ^ 2 / 2)) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
          (fun u _ ↦ (hd2 u).differentiableAt.differentiableWithinAt)
          fun u hu ↦ by
            rw [interior_Ici] at hu; rw [(hd2 u).deriv]
            simpa using hm1 (mem_Ici.mpr le_rfl) (Ioi_subset_Ici_self hu) (Ioi_subset_Ici_self hu)
      have hm3 : MonotoneOn (fun u ↦ Real.sin u - (u - u ^ 3 / 6)) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
          (fun u _ ↦ (hd3 u).differentiableAt.differentiableWithinAt)
          fun u hu ↦ by
            rw [interior_Ici] at hu; rw [(hd3 u).deriv]
            simpa using hm2 (mem_Ici.mpr le_rfl) (Ioi_subset_Ici_self hu) (Ioi_subset_Ici_self hu)
      have h0 := hm3 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hδ_pos.le) hδ_pos.le
      simp only [Real.sin_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div] at h0
      linarith
    nlinarith [pow_pos hδ_pos 3]
  have hcos_lb : 1 - δ ^ 2 / 2 ≤ Real.cos δ := Real.one_sub_sq_div_two_le_cos
  have hsin_ub : Real.sin δ ≤ δ := Real.sin_le hδ_pos.le
  have hδ_pow2 : δ ^ 2 ≤ Real.pi ^ 4 / (4 * a ^ 2) := by
    calc δ ^ 2 ≤ (Real.pi ^ 2 / (2 * a)) ^ 2 := sq_le_sq' (by linarith) hδ_rough
      _ = Real.pi ^ 4 / (4 * a ^ 2) := by ring
  have hδ_pow3 : δ ^ 3 ≤ Real.pi ^ 6 / (8 * a ^ 3) := by
    calc δ ^ 3 = δ ^ 2 * δ := by ring
      _ ≤ (Real.pi ^ 4 / (4 * a ^ 2)) * (Real.pi ^ 2 / (2 * a)) :=
          mul_le_mul hδ_pow2 hδ_rough hδ_pos.le (by positivity)
      _ = Real.pi ^ 6 / (8 * a ^ 3) := by ring
  have hupper_a : (a + 2) * δ ≤ Real.pi + a * δ ^ 3 / 4 := by
    nlinarith [hmaster, hsin_lb2, hcos_le1, hδ_lt_half]
  have hlower_a : Real.pi - (Real.pi / 2) * δ ^ 2 ≤ (a + 2) * δ := by
    have h1 : (Real.pi - 2 * δ) * (1 - δ ^ 2 / 2) ≤ a * δ := by
      nlinarith [hmaster, hcos_lb, hsin_ub, hδ_lt_half]
    nlinarith [pow_pos hδ_pos 3]
  have ha2_ne : a + 2 ≠ 0 := by linarith
  refine ⟨hδ_pos, hδ_rough, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hpi2 : (Real.pi / 2) * δ ^ 2 ≤ Real.pi ^ 5 / (8 * a ^ 2) := by
      calc (Real.pi / 2) * δ ^ 2
          ≤ (Real.pi / 2) * (Real.pi ^ 4 / (4 * a ^ 2)) :=
            mul_le_mul_of_nonneg_left hδ_pow2 (by positivity)
        _ = Real.pi ^ 5 / (8 * a ^ 2) := by ring
    have hrem : Real.pi ^ 5 / (8 * a ^ 2) ≤ (Real.pi ^ 6 / (8 * a ^ 3)) * (a + 2) := by
      rw [show (Real.pi ^ 6 / (8 * a ^ 3)) * (a + 2) =
          (Real.pi ^ 6 * (a + 2)) / (8 * a ^ 3) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hpi_a : 8 * a ≤ 8 * Real.pi * (a + 2) := by nlinarith [Real.pi_gt_three]
      have hmul := mul_le_mul_of_nonneg_left hpi_a
        (mul_nonneg (pow_nonneg Real.pi_pos.le 5) (sq_nonneg a))
      linarith [show Real.pi ^ 5 * a ^ 2 * (8 * a) = Real.pi ^ 5 * (8 * a ^ 3) by ring,
        show Real.pi ^ 5 * a ^ 2 * (8 * Real.pi * (a + 2)) =
          Real.pi ^ 6 * (a + 2) * (8 * a ^ 2) by ring]
    have heq : δ - (Real.pi / (a + 2) - Real.pi ^ 6 / (8 * a ^ 3)) =
        ((a + 2) * δ - Real.pi + (Real.pi ^ 6 / (8 * a ^ 3)) * (a + 2)) / (a + 2) := by
      field_simp [ha2_ne]; ring
    have hpos : 0 ≤ ((a + 2) * δ - Real.pi + (Real.pi ^ 6 / (8 * a ^ 3)) * (a + 2)) / (a + 2) :=
      div_nonneg (by linarith) (by linarith)
    linarith
  · have ha3 : a * δ ^ 3 / 4 ≤ Real.pi ^ 6 / (32 * a ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hδ_pow3 (by positivity : (0 : ℝ) ≤ a / 4)
      have heq : (a / 4) * (Real.pi ^ 6 / (8 * a ^ 3)) = Real.pi ^ 6 / (32 * a ^ 2) := by
        field_simp [ha_pos.ne']; ring
      linarith
    have hrem : Real.pi ^ 6 / (32 * a ^ 2) ≤ (Real.pi ^ 6 / (8 * a ^ 3)) * (a + 2) := by
      rw [show (Real.pi ^ 6 / (8 * a ^ 3)) * (a + 2) =
          (Real.pi ^ 6 * (a + 2)) / (8 * a ^ 3) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left (show 8 * a ≤ 32 * (a + 2) by linarith)
        (mul_nonneg (pow_nonneg Real.pi_pos.le 6) (sq_nonneg a))
      linarith [show Real.pi ^ 6 * a ^ 2 * (8 * a) = Real.pi ^ 6 * (8 * a ^ 3) by ring,
        show Real.pi ^ 6 * a ^ 2 * (32 * (a + 2)) =
          Real.pi ^ 6 * (a + 2) * (32 * a ^ 2) by ring]
    have heq : (Real.pi / (a + 2) + Real.pi ^ 6 / (8 * a ^ 3)) - δ =
        (Real.pi + (Real.pi ^ 6 / (8 * a ^ 3)) * (a + 2) - (a + 2) * δ) / (a + 2) := by
      field_simp [ha2_ne]
    have hpos : 0 ≤ (Real.pi + (Real.pi ^ 6 / (8 * a ^ 3)) * (a + 2) - (a + 2) * δ) / (a + 2) :=
      div_nonneg (by linarith) (by linarith)
    linarith

/-- Explicit `O(a⁻⁴)` asymptotic bound for the ground-state wavenumber
`y₀(a) = π / a - 2π / (a(a + 2)) + O(a⁻⁴)` when `a ≥ 4`. -/
theorem kacRoot1_large_a_bound {a : ℝ} (ha : 4 ≤ a) :
    |kacRoot1 a - (Real.pi / a - 2 * Real.pi / (a * (a + 2)))| ≤ Real.pi ^ 6 / (4 * a ^ 4) := by
  have ha_pos : 0 < a := by linarith
  obtain ⟨_, _, hδ⟩ := kacRoot1_delta_bounds ha
  set δ := Real.pi / 2 - a * kacRoot1 a / 2
  have hy_eq : kacRoot1 a - (Real.pi / a - 2 * Real.pi / (a * (a + 2))) =
      (-2 / a) * (δ - Real.pi / (a + 2)) := by
    dsimp [δ]; field_simp [ha_pos.ne', (by linarith : a + 2 ≠ 0)]; ring
  rw [hy_eq, abs_mul, abs_div, abs_neg, abs_of_pos two_pos, abs_of_pos ha_pos]
  calc (2 / a) * |δ - Real.pi / (a + 2)|
      ≤ (2 / a) * (Real.pi ^ 6 / (8 * a ^ 3)) :=
        mul_le_mul_of_nonneg_left hδ (by positivity)
    _ = Real.pi ^ 6 / (4 * a ^ 4) := by field_simp [ha_pos.ne']; ring

/-- Explicit `O(a⁻⁵)` asymptotic bound for the largest eigenvalue
`λ₀(a) = 1 / a^2 - π^2 / a^4 + O(a⁻⁵)` when `a ≥ 4`. -/
theorem kacEigenvalue1_large_a_bound {a : ℝ} (ha : 4 ≤ a) :
    |kacEigenvalue1 a - (1 / a ^ 2 - Real.pi ^ 2 / a ^ 4)| ≤
      (2 * Real.pi ^ 3 + Real.pi ^ 4) / a ^ 5 := by
  have ha_pos : 0 < a := by linarith
  obtain ⟨hδ_pos, hδ_ub, _⟩ := kacRoot1_delta_bounds ha
  set δ := Real.pi / 2 - a * kacRoot1 a / 2
  have hay_eq : a * kacRoot1 a = Real.pi - 2 * δ := by dsimp [δ]; ring
  have hy_pos : 0 < kacRoot1 a := (kacRoot1_spec ha_pos).1.1
  have hy_lt : kacRoot1 a < Real.pi / a := (kacRoot1_spec ha_pos).1.2
  have hdiff : kacEigenvalue1 a - (1 / a ^ 2 - Real.pi ^ 2 / a ^ 4) =
      (Real.pi ^ 2 - (a * kacRoot1 a) ^ 2 + Real.pi ^ 2 * kacRoot1 a ^ 2) /
        (a ^ 4 * (1 + kacRoot1 a ^ 2)) := by
    rw [kacEigenvalue1_def]; field_simp [ha_pos.ne']; ring
  have hnum1 : |Real.pi ^ 2 - (a * kacRoot1 a) ^ 2| ≤ 2 * Real.pi ^ 3 / a := by
    rw [hay_eq, show Real.pi ^ 2 - (Real.pi - 2 * δ) ^ 2 = 4 * Real.pi * δ - 4 * δ ^ 2 by ring]
    have hδ_lt_pi : δ < Real.pi / 2 := by dsimp [δ]; linarith [mul_pos ha_pos hy_pos]
    rw [abs_of_nonneg (by nlinarith [Real.pi_pos])]
    have hmul := mul_le_mul_of_nonneg_left hδ_ub (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
    have heq : 4 * Real.pi * (Real.pi ^ 2 / (2 * a)) = 2 * Real.pi ^ 3 / a := by
      field_simp [ha_pos.ne']; ring
    nlinarith [sq_pos_of_pos hδ_pos]
  have hnum2 : |Real.pi ^ 2 * kacRoot1 a ^ 2| ≤ Real.pi ^ 4 / a := by
    rw [abs_of_nonneg (by positivity)]
    have hy2 : kacRoot1 a ^ 2 ≤ Real.pi ^ 2 / a ^ 2 := by
      calc kacRoot1 a ^ 2 ≤ (Real.pi / a) ^ 2 := sq_le_sq' (by linarith) hy_lt.le
        _ = Real.pi ^ 2 / a ^ 2 := by ring
    have ha2_ge : a ≤ a ^ 2 := by nlinarith
    calc Real.pi ^ 2 * kacRoot1 a ^ 2
        ≤ Real.pi ^ 2 * (Real.pi ^ 2 / a ^ 2) := mul_le_mul_of_nonneg_left hy2 (by positivity)
      _ = Real.pi ^ 4 / a ^ 2 := by ring
      _ ≤ Real.pi ^ 4 / a := div_le_div_of_nonneg_left (by positivity) ha_pos ha2_ge
  rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < a ^ 4 * (1 + kacRoot1 a ^ 2))]
  have hden_ge : a ^ 4 ≤ a ^ 4 * (1 + kacRoot1 a ^ 2) := by
    nlinarith [sq_nonneg (kacRoot1 a), pow_pos ha_pos 4]
  have habs_num : |Real.pi ^ 2 - (a * kacRoot1 a) ^ 2 + Real.pi ^ 2 * kacRoot1 a ^ 2| ≤
      (2 * Real.pi ^ 3 + Real.pi ^ 4) / a := by
    have htri := abs_add_le (Real.pi ^ 2 - (a * kacRoot1 a) ^ 2) (Real.pi ^ 2 * kacRoot1 a ^ 2)
    have hsum : 2 * Real.pi ^ 3 / a + Real.pi ^ 4 / a = (2 * Real.pi ^ 3 + Real.pi ^ 4) / a := by
      ring
    linarith
  calc |Real.pi ^ 2 - (a * kacRoot1 a) ^ 2 + Real.pi ^ 2 * kacRoot1 a ^ 2| /
          (a ^ 4 * (1 + kacRoot1 a ^ 2))
      ≤ ((2 * Real.pi ^ 3 + Real.pi ^ 4) / a) / a ^ 4 :=
        div_le_div₀ (by positivity) habs_num (pow_pos ha_pos 4) hden_ge
    _ = (2 * Real.pi ^ 3 + Real.pi ^ 4) / a ^ 5 := by field_simp [ha_pos.ne']

/-- Leading large-`a` asymptotic `lim_{a → ∞} a ^ 2 * kacEigenvalue1 a = 1`. -/
theorem tendsto_mul_sq_kacEigenvalue1 :
    Tendsto (fun a : ℝ ↦ a ^ 2 * kacEigenvalue1 a) atTop (nhds 1) := by
  have hev : ∀ᶠ a : ℝ in atTop,
      |a ^ 2 * kacEigenvalue1 a - 1| ≤
        Real.pi ^ 2 / a ^ 2 + (2 * Real.pi ^ 3 + Real.pi ^ 4) / a ^ 3 := by
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with a ha
    have ha_pos : 0 < a := by linarith
    have hbd := kacEigenvalue1_large_a_bound ha
    have hsplit : a ^ 2 * kacEigenvalue1 a - 1 =
        a ^ 2 * (kacEigenvalue1 a - (1 / a ^ 2 - Real.pi ^ 2 / a ^ 4)) - Real.pi ^ 2 / a ^ 2 := by
      field_simp [ha_pos.ne']; ring
    rw [hsplit]
    have htri := abs_sub (a ^ 2 * (kacEigenvalue1 a - (1 / a ^ 2 - Real.pi ^ 2 / a ^ 4)))
      (Real.pi ^ 2 / a ^ 2)
    rw [abs_mul, abs_of_pos (sq_pos_of_pos ha_pos),
      abs_of_pos (by positivity : 0 < Real.pi ^ 2 / a ^ 2)] at htri
    have hmul := mul_le_mul_of_nonneg_left hbd (sq_nonneg a)
    have heq : a ^ 2 * ((2 * Real.pi ^ 3 + Real.pi ^ 4) / a ^ 5) =
        (2 * Real.pi ^ 3 + Real.pi ^ 4) / a ^ 3 := by field_simp [ha_pos.ne']
    linarith
  have hlim : Tendsto (fun a : ℝ ↦ Real.pi ^ 2 / a ^ 2 + (2 * Real.pi ^ 3 + Real.pi ^ 4) / a ^ 3)
      atTop (nhds 0) := by
    have h2 : Tendsto (fun a : ℝ ↦ Real.pi ^ 2 / a ^ 2) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have h3 : Tendsto (fun a : ℝ ↦ (2 * Real.pi ^ 3 + Real.pi ^ 4) / a ^ 3) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 3 ≠ 0))
    simpa using h2.add h3
  simpa using (squeeze_zero_norm'
    (f := fun a : ℝ ↦ a ^ 2 * kacEigenvalue1 a - 1) hev hlim).add_const (1 : ℝ)

end LargeMeanReversionAsymptotics

section KacHelfandLimit

/-- Continuity of `k ↦ lyapunovVdW k ρ β` on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_lyapunovVdW_kernel (ρ β : ℝ) :
    Continuous (fun k ↦ lyapunovVdW k ρ β) := by
  have hhalf : ∀ k₁ k₂ : ℝ, lyapunovVdW k₁ ρ β - lyapunovVdW k₂ ρ β ≤ |β| * |k₁ - k₂| := by
    intro k₁ k₂
    obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_vdwObjective k₁ ρ β
    have h1 := lyapunovVdW_eq_of_isMaxOn hx hmax
    have h2 := vdwObjective_le_lyapunovVdW (k := k₂) (ρ := ρ) (β := β) hx
    have hdiff : vdwObjective k₁ ρ β x - vdwObjective k₂ ρ β x = β * (k₁ - k₂) * x ^ 2 := by
      simp [vdwObjective_apply]; ring
    have hbd : β * (k₁ - k₂) * x ^ 2 ≤ |β| * |k₁ - k₂| :=
      (le_abs_self _).trans <| by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x)]
        exact mul_le_of_le_one_right (by positivity) (by nlinarith [hx.1, hx.2])
    linarith
  refine continuous_iff_continuousAt.mpr fun k₀ ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε / (|β| + 1), div_pos hε (by positivity), ?_⟩
  intro k hk
  rw [Real.dist_eq] at hk ⊢
  calc |lyapunovVdW k ρ β - lyapunovVdW k₀ ρ β|
      ≤ |β| * |k - k₀| := abs_sub_le_iff.mpr ⟨hhalf k k₀, by simpa [abs_sub_comm] using hhalf k₀ k⟩
    _ ≤ |β| * (ε / (|β| + 1)) := by gcongr
    _ < (|β| + 1) * (ε / (|β| + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε (by positivity))
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Kac–Helfand van der Waals limit: under the scaling `c(a) = α_KH * a ^ 2` (`α_KH > 0`,
`ρ > 0`, `β ≥ 0`), both scaled mean-field bounds converge to `α_KH` and the scaled variational
Lyapunov functional converges as `a → ∞` to `lyapunovVdW α_KH ρ β`. -/
theorem tendsto_kacHelfand_lyapunovSup {α_KH ρ β : ℝ} (hα : 0 < α_KH) (hρ : 0 < ρ) (hβ : 0 ≤ β) :
    Tendsto (fun a : ℝ ↦ (α_KH * a ^ 2) * ouMeanKernel1 a) atTop (nhds α_KH) ∧
      Tendsto (fun a : ℝ ↦ (α_KH * a ^ 2) * kacEigenvalue1 a) atTop (nhds α_KH) ∧
      Tendsto (fun a : ℝ ↦ lyapunovSup (fun y z ↦ (α_KH * a ^ 2) * ouKernel1 a y z) ρ β)
        atTop (nhds (lyapunovVdW α_KH ρ β)) := by
  have hlim_lo : Tendsto (fun a : ℝ ↦ (α_KH * a ^ 2) * ouMeanKernel1 a) atTop (nhds α_KH) := by
    simpa [mul_assoc] using tendsto_mul_sq_ouMeanKernel1.const_mul α_KH
  have hlim_hi : Tendsto (fun a : ℝ ↦ (α_KH * a ^ 2) * kacEigenvalue1 a) atTop (nhds α_KH) := by
    simpa [mul_assoc] using tendsto_mul_sq_kacEigenvalue1.const_mul α_KH
  refine ⟨hlim_lo, hlim_hi, ?_⟩
  have hcont := (continuous_lyapunovVdW_kernel ρ β).continuousAt (x := α_KH)
  have ht_lo : Tendsto (fun a : ℝ ↦ lyapunovVdW ((α_KH * a ^ 2) * ouMeanKernel1 a) ρ β)
      atTop (nhds (lyapunovVdW α_KH ρ β)) := hcont.tendsto.comp hlim_lo
  have ht_hi : Tendsto (fun a : ℝ ↦ lyapunovVdW ((α_KH * a ^ 2) * kacEigenvalue1 a) ρ β)
      atTop (nhds (lyapunovVdW α_KH ρ β)) := hcont.tendsto.comp hlim_hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo ht_hi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have hc_pos : 0 < α_KH * a ^ 2 := by positivity
    have hsmul : lyapunovSup (fun y z ↦ (α_KH * a ^ 2) * ouKernel1 a y z) ρ β =
        lyapunovSup (ouKernel1 a) ρ ((α_KH * a ^ 2) * β) := by
      rw [lyapunovSup_def, lyapunovSup_def]
      congr 1; ext v
      simp only [mem_image, mem_ofPred_eq, landauFunctional_def]
      refine exists_congr fun g ↦ and_congr_right fun _ ↦ ?_
      have hinner : ∀ y : ℝ,
          ∫ z in (0 : ℝ)..1, deriv g y * deriv g z * ((α_KH * a ^ 2) * ouKernel1 a y z) =
          (α_KH * a ^ 2) * ∫ z in (0 : ℝ)..1, deriv g y * deriv g z * ouKernel1 a y z := fun y ↦ by
        rw [show (fun z ↦ deriv g y * deriv g z * ((α_KH * a ^ 2) * ouKernel1 a y z)) =
            fun z ↦ (α_KH * a ^ 2) * (deriv g y * deriv g z * ouKernel1 a y z) from
            funext fun z ↦ by ring, intervalIntegral.integral_const_mul]
      simp_rw [hinner, intervalIntegral.integral_const_mul]
      ring_nf
    have hvdw_smul : lyapunovVdW ((α_KH * a ^ 2) * ouMeanKernel1 a) ρ β =
        lyapunovVdW (ouMeanKernel1 a) ρ ((α_KH * a ^ 2) * β) := by
      rw [lyapunovVdW_def, lyapunovVdW_def]
      congr 1; ext v
      simp only [mem_image, vdwObjective_apply]
      refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
      ring_nf
    rw [hsmul, hvdw_smul]
    exact (prop_bounds_stationaryOU ha hρ (mul_nonneg hc_pos.le hβ)).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have hc_pos : 0 < α_KH * a ^ 2 := by positivity
    have hsmul : lyapunovSup (fun y z ↦ (α_KH * a ^ 2) * ouKernel1 a y z) ρ β =
        lyapunovSup (ouKernel1 a) ρ ((α_KH * a ^ 2) * β) := by
      rw [lyapunovSup_def, lyapunovSup_def]
      congr 1; ext v
      simp only [mem_image, mem_ofPred_eq, landauFunctional_def]
      refine exists_congr fun g ↦ and_congr_right fun _ ↦ ?_
      have hinner : ∀ y : ℝ,
          ∫ z in (0 : ℝ)..1, deriv g y * deriv g z * ((α_KH * a ^ 2) * ouKernel1 a y z) =
          (α_KH * a ^ 2) * ∫ z in (0 : ℝ)..1, deriv g y * deriv g z * ouKernel1 a y z := fun y ↦ by
        rw [show (fun z ↦ deriv g y * deriv g z * ((α_KH * a ^ 2) * ouKernel1 a y z)) =
            fun z ↦ (α_KH * a ^ 2) * (deriv g y * deriv g z * ouKernel1 a y z) from
            funext fun z ↦ by ring, intervalIntegral.integral_const_mul]
      simp_rw [hinner, intervalIntegral.integral_const_mul]
      ring_nf
    have hvdw_smul : lyapunovVdW ((α_KH * a ^ 2) * kacEigenvalue1 a) ρ β =
        lyapunovVdW (kacEigenvalue1 a) ρ ((α_KH * a ^ 2) * β) := by
      rw [lyapunovVdW_def, lyapunovVdW_def]
      congr 1; ext v
      simp only [mem_image, vdwObjective_apply]
      refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
      ring_nf
    rw [hsmul, hvdw_smul]
    exact (prop_bounds_stationaryOU ha hρ (mul_nonneg hc_pos.le hβ)).2

end KacHelfandLimit

end Papers.arxiv_2106_11874
