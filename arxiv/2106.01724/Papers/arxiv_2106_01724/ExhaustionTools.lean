module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yadong Zheng, "Liouville theorems to system
   of elliptic differential inequalities on the Heisenberg group", arXiv:2106.01724,
   https://arxiv.org/abs/2106.01724. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01724.SubLaplacianCalculus
public import Papers.arxiv_2106_01724.TestFunctions

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Measure-Theoretic Exhaustion, Annulus Decay, and Kernel Integrability Tools

This module provides shared measure-theoretic convergence and vanishing lemmas on open domains
$\Omega \subseteq \mathbf{H}_N$ (`HeisenbergGroupN N`) used in the proofs of Theorem 1.1
(Section 3) and Theorems 1.2–1.3 / Remark 1.4 (Section 4) of `arXiv:2106.01724`:

- Monotone exhaustion integrability (`integrableOn_of_monotone_exhaustion`) and set-integral
  convergence (`tendsto_setIntegral_exhaustion`).
- Dominated convergence on escaping annular regions (`tendsto_annulus_integral_zero`).
- Almost-everywhere and continuous pointwise vanishing from zero weighted integrals
  (`ae_eq_zero_of_weighted_integral_eq_zero`, `eqOn_zero_of_continuousOn_ae_eq_zero`).
- Dyadic closed-ball exhaustion (`wholeBallExhaustion`) and compact-support kernel integrability
  (`integrableOn_LaplacianKernel_of_compactSupport_outside_ball`,
  `integrableOn_affineGradKernel_of_compactSupport_outside_ball`).

## Main declarations

- `volume_singleton_one_eq_zero`, `isOpenPosMeasure_volume`.
- `integrableOn_of_monotone_exhaustion`, `tendsto_setIntegral_exhaustion`,
  `tendsto_annulus_integral_zero`.
- `ae_eq_zero_of_weighted_integral_eq_zero`, `eqOn_zero_of_continuousOn_ae_eq_zero`.
- `wholeBallExhaustion`, `measurableSet_wholeBallExhaustion`, `monotone_wholeBallExhaustion`,
  `cov_wholeBallExhaustion`.
- `subLaplacian_const_one`, `horizGradNorm_const_one`, `subLaplacian_const_mul_of_contDiff`.
- `integrableOn_weighted_v_of_cutoff_eq_one`, `integrableOn_weighted_u_of_cutoff_eq_one`,
  `integrableOn_kernel_of_compactSupport_outside_ball`,
  `integrableOn_LaplacianKernel_of_compactSupport_outside_ball`,
  `integrableOn_affineGradKernel_of_compactSupport_outside_ball`.

## Source correspondence

* `main.tex` (`arXiv:2106.01724`):
  * Sections 3–4: monotone and dominated convergence exhaustion arguments for $I_i$ and $J_i$.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_01724

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal MeasureTheory NNReal RealInnerProductSpace

section ExhaustionTools

variable {N : ℕ}

private theorem continuous_koranyiNorm_group (N : ℕ) :
    Continuous (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN N → ℝ) := by
  have heq : (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN N → ℝ) =
      fun η ↦ Real.sqrt (Real.sqrt ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ 2 + η.τ ^ 2)) :=
    funext HeisenbergGroupN.koranyiNorm_def
  rw [heq]
  have hx : Continuous (fun η : HeisenbergGroupN N ↦ η.x) :=
    continuous_fst.comp HeisenbergGroupN.homeomorphProd.continuous
  have hy : Continuous (fun η : HeisenbergGroupN N ↦ η.y) :=
    continuous_fst.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
  have hτ : Continuous (fun η : HeisenbergGroupN N ↦ η.τ) :=
    continuous_snd.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
  exact (((hx.norm.pow 2).add (hy.norm.pow 2)).pow 2 |>.add (hτ.pow 2)).sqrt.sqrt

private theorem continuous_subLaplacian_group {ψ : HeisenbergGroupN N → ℝ}
    (hψ : ContDiff ℝ 2 (ψ ∘ HeisenbergGroupN.equivProd.symm)) :
    Continuous (HeisenbergGroupN.subLaplacian ψ) := by
  let F := ψ ∘ HeisenbergGroupN.equivProd.symm
  have hψ1 : ContDiff ℝ 1 (fderiv ℝ F) := hψ.fderiv_right (m := 1) (by norm_num)
  have hH_cont : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    (hψ1.fderiv_right (m := 0) (by norm_num)).continuous
  have heq : HeisenbergGroupN.subLaplacian ψ = fun η : HeisenbergGroupN N ↦
      (∑ j : Fin N,
        (fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (EuclideanSpace.single j 1, 0, 0) (EuclideanSpace.single j 1, 0, 0) +
          fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (0, EuclideanSpace.single j 1, 0) (0, EuclideanSpace.single j 1, 0))) +
      4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) *
        fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η) (0, 0, 1) (0, 0, 1) +
      4 * ∑ j : Fin N,
        (η.x j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (0, EuclideanSpace.single j 1, 0) (0, 0, 1) -
          η.y j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (EuclideanSpace.single j 1, 0, 0) (0, 0, 1)) :=
    funext fun η ↦ HeisenbergGroupN.subLaplacian_eq_fderiv hψ.contDiffAt
  rw [heq]
  have hev : Continuous (fun η : HeisenbergGroupN N ↦
      fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)) :=
    hH_cont.comp HeisenbergGroupN.homeomorphProd.continuous
  have hx : Continuous (fun η : HeisenbergGroupN N ↦ η.x) :=
    continuous_fst.comp HeisenbergGroupN.homeomorphProd.continuous
  have hy : Continuous (fun η : HeisenbergGroupN N ↦ η.y) :=
    continuous_fst.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
  have happly : ∀ u v, Continuous (fun η : HeisenbergGroupN N ↦
      fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η) u v) := fun u v ↦
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous).comp
      (((ContinuousLinearMap.apply ℝ _ u).continuous).comp hev)
  have h1 : Continuous (fun η : HeisenbergGroupN N ↦ ∑ j : Fin N,
      (fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
          (EuclideanSpace.single j 1, 0, 0) (EuclideanSpace.single j 1, 0, 0) +
        fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
          (0, EuclideanSpace.single j 1, 0) (0, EuclideanSpace.single j 1, 0))) := by
    have : ∀ j : Fin N, Continuous (fun η : HeisenbergGroupN N ↦
        fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (EuclideanSpace.single j 1, 0, 0) (EuclideanSpace.single j 1, 0, 0) +
          fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (0, EuclideanSpace.single j 1, 0) (0, EuclideanSpace.single j 1, 0)) := fun j ↦
      (happly _ _).add (happly _ _)
    fun_prop
  have h2 : Continuous (fun η : HeisenbergGroupN N ↦
      4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) *
        fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η) (0, 0, 1) (0, 0, 1)) :=
    (continuous_const.mul ((hx.norm.pow 2).add (hy.norm.pow 2))).mul (happly _ _)
  have h3 : Continuous (fun η : HeisenbergGroupN N ↦ 4 * ∑ j : Fin N,
      (η.x j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
          (0, EuclideanSpace.single j 1, 0) (0, 0, 1) -
        η.y j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
          (EuclideanSpace.single j 1, 0, 0) (0, 0, 1))) := by
    have : ∀ j : Fin N, Continuous (fun η : HeisenbergGroupN N ↦
        η.x j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (0, EuclideanSpace.single j 1, 0) (0, 0, 1) -
          η.y j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (EuclideanSpace.single j 1, 0, 0) (0, 0, 1)) := fun j ↦ by
      have hxj : Continuous (fun η : HeisenbergGroupN N ↦ η.x j) :=
        (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp hx
      have hyj : Continuous (fun η : HeisenbergGroupN N ↦ η.y j) :=
        (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp hy
      exact (hxj.mul (happly _ _)).sub (hyj.mul (happly _ _))
    fun_prop
  exact (h1.add h2).add h3

/-- Measure-zero property of the group identity singleton `{1}` in `HeisenbergGroupN N`. -/
theorem volume_singleton_one_eq_zero (N : ℕ) :
    (volume : Measure (HeisenbergGroupN N)) {(1 : HeisenbergGroupN N)} = 0 := by
  have h0 : (volume : Measure (HeisenbergGroupN N))
      (Metric.closedBall (1 : HeisenbergGroupN N) 0) = 0 := by
    rw [HeisenbergGroupN.volume_closedBall_eq (1 : HeisenbergGroupN N) le_rfl]
    have hQ : 0 < HeisenbergGroupN.homDimNat N := by
      change 0 < 2 * N + 2; omega
    simp [zero_pow hQ.ne']
  exact measure_mono_null (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self le_rfl)) h0

/-- The Haar/Lebesgue volume measure on `HeisenbergGroupN N` gives positive measure to every
nonempty open set. -/
theorem isOpenPosMeasure_volume (N : ℕ) :
    (volume : Measure (HeisenbergGroupN N)).IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
    let Q : ℝ := (2 * N + 2 : ℝ)
    let hlow := MeasureTheory.isLowerAhlforsRegularWith_lowerAhlforsRegularConstant Q
      (volume : Measure (HeisenbergGroupN N))
    let C₁ := MeasureTheory.lowerAhlforsRegularConstant Q (volume : Measure (HeisenbergGroupN N))
    have hC₁_pos : 0 < C₁ := hlow.pos
    let R : ℝ := max (r + 1) 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let ζ : HeisenbergGroupN N := ⟨0, 0, R ^ 2⟩
    have hnorm_ζ : HeisenbergGroupN.koranyiNorm ζ = R := by
      rw [HeisenbergGroupN.koranyiNorm_def]
      have h1 : (‖ζ.x‖ ^ 2 + ‖ζ.y‖ ^ 2) ^ 2 + ζ.τ ^ 2 = (R ^ 2) ^ 2 := by
        simp [ζ]
      rw [h1, Real.sqrt_sq (sq_nonneg R), Real.sqrt_sq hR_pos.le]
    have hdist_ζ : dist (1 : HeisenbergGroupN N) ζ = R := by
      rw [HeisenbergGroupN.dist_eq, mul_one, HeisenbergGroupN.koranyiNorm_inv, hnorm_ζ]
    have hdiam : ENNReal.ofReal r < Metric.ediam (Set.univ : Set (HeisenbergGroupN N)) := by
      have hlt : ENNReal.ofReal r < ENNReal.ofReal R :=
        (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr
          (lt_of_lt_of_le (by linarith) (le_max_left _ _))
      refine hlt.trans_le ?_
      rw [← hdist_ζ, ← edist_dist]
      exact Metric.edist_le_ediam_of_mem (Set.mem_univ _) (Set.mem_univ _)
    have hball_pos : 0 < volume (Metric.closedBall x r) := by
      have hle := hlow.le_measure_closedBall x hr_pos hdiam
      have hprod_pos : 0 < (C₁ : ℝ≥0∞) * ENNReal.ofReal r ^ Q :=
        ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hC₁_pos.ne')
          (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hr_pos) ENNReal.ofReal_ne_top).ne'
      exact hprod_pos.trans_le hle
    exact (hball_pos.trans_le (measure_mono hr_sub)).ne'

/-- Monotone exhaustion integrability criterion: if `W ≥ 0` is a.e. strongly measurable on `Ω`,
`E : ℕ → Set (HeisenbergGroupN N)` is a monotone family of measurable subsets covering `Ω`, `W` is
integrable on each `E n`, and `c * ∫ η in E n, W η ≤ C` for constants `0 < c` and `0 ≤ C`, then
`IntegrableOn W Ω volume`. -/
theorem integrableOn_of_monotone_exhaustion {Ω : Set (HeisenbergGroupN N)}
    (hΩ_meas : MeasurableSet Ω) {W : HeisenbergGroupN N → ℝ} (hW_nn : ∀ η ∈ Ω, 0 ≤ W η)
    (hW_meas : AEStronglyMeasurable W (volume.restrict Ω))
    {E : ℕ → Set (HeisenbergGroupN N)} (hE_meas : ∀ n, MeasurableSet (E n))
    (hE_sub : ∀ n, E n ⊆ Ω) (hE_mono : Monotone E) (hE_cov : ∀ η ∈ Ω, ∃ n, η ∈ E n)
    (hW_int_E : ∀ n, IntegrableOn W (E n) volume)
    {c C : ℝ} (hc : 0 < c)
    (hbnd : ∀ n, c * ∫ η in E n, W η ≤ C) :
    IntegrableOn W Ω volume := by
  let μ : Measure (HeisenbergGroupN N) := volume.restrict Ω
  let g : ℕ → HeisenbergGroupN N → ℝ≥0∞ :=
    fun n ↦ (E n).indicator (fun η ↦ ENNReal.ofReal (W η))
  have hg_meas : ∀ n, AEMeasurable (g n) μ :=
    fun n ↦ hW_meas.aemeasurable.ennreal_ofReal.indicator (hE_meas n)
  have hg_mono : ∀ η, Monotone (fun n ↦ g n η) := by
    intro η m n hmn
    by_cases hη : η ∈ E m
    · simp [g, hη, hE_mono hmn hη]
    · simp [g, hη]
  have hg_tendsto : ∀ᵐ η ∂μ, Tendsto (fun n ↦ g n η) atTop (𝓝 (ENNReal.ofReal (W η))) := by
    refine (ae_restrict_mem hΩ_meas).mono fun η hη ↦ ?_
    obtain ⟨n₀, hn₀⟩ := hE_cov η hη
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simp [g, hE_mono hn hn₀]
  have hlim := lintegral_tendsto_of_tendsto_of_monotone hg_meas (ae_of_all μ hg_mono) hg_tendsto
  have hle_const : ∀ n, ∫⁻ η in Ω, g n η ≤ ENNReal.ofReal (C / c) := by
    intro n
    have hμ_E : μ.restrict (E n) = volume.restrict (E n) :=
      Measure.restrict_restrict_of_subset (hE_sub n)
    have hlint : ∫⁻ η in Ω, g n η = ∫⁻ η in E n, ENNReal.ofReal (W η) := by
      rw [lintegral_indicator (hE_meas n), hμ_E]
    rw [hlint, ← ofReal_integral_eq_lintegral_ofReal (hW_int_E n)
      (ae_restrict_of_forall_mem (hE_meas n) fun η hη ↦ hW_nn η (hE_sub n hη))]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hc).mpr (hbnd n))
  have hfin : ∫⁻ η in Ω, ENNReal.ofReal (W η) < ⊤ :=
    (le_of_tendsto' hlim hle_const).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hW_meas, ?_⟩
  have heq : (fun η ↦ (‖W η‖ₑ : ℝ≥0∞)) =ᵐ[μ] fun η ↦ ENNReal.ofReal (W η) := by
    refine (ae_restrict_mem hΩ_meas).mono fun η hη ↦ ?_
    simp only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hW_nn η hη)]
  rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae heq]
  exact hfin

/-- Convergence of integrals along a monotone exhaustion `E n ↑ Ω` for an integrable function. -/
theorem tendsto_setIntegral_exhaustion {Ω : Set (HeisenbergGroupN N)}
    (hΩ_meas : MeasurableSet Ω) {W : HeisenbergGroupN N → ℝ} (hW_nn : ∀ η ∈ Ω, 0 ≤ W η)
    (hW_int : IntegrableOn W Ω volume)
    {E : ℕ → Set (HeisenbergGroupN N)} (hE_meas : ∀ n, MeasurableSet (E n))
    (hE_sub : ∀ n, E n ⊆ Ω) (hE_mono : Monotone E) (hE_cov : ∀ η ∈ Ω, ∃ n, η ∈ E n) :
    Tendsto (fun n ↦ ∫ η in E n, W η) atTop (𝓝 (∫ η in Ω, W η)) := by
  have h_eq : ∀ n, ∫ η in E n, W η = ∫ η in Ω, (E n).indicator W η := by
    intro n
    rw [integral_indicator (hE_meas n), Measure.restrict_restrict_of_subset (hE_sub n)]
  simp_rw [h_eq]
  refine tendsto_integral_of_dominated_convergence W
    (fun n ↦ hW_int.1.indicator (hE_meas n)) hW_int
    (fun n ↦ (ae_restrict_mem hΩ_meas).mono fun η hη ↦ ?_)
    ((ae_restrict_mem hΩ_meas).mono fun η hη ↦ ?_)
  · by_cases hηE : η ∈ E n
    · simp [hηE, Real.norm_eq_abs, abs_of_nonneg (hW_nn η hη)]
    · simp [hηE, hW_nn η hη]
  · obtain ⟨n₀, hn₀⟩ := hE_cov η hη
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simp [hE_mono hn hn₀]

/-- Dominated convergence on shrinking / escaping measurable regions `S n`: if `W ≥ 0` is
integrable on `Ω` and every `η ∈ Ω` eventually lies outside `S n`, then `∫_{Ω ∩ S n} W → 0`. -/
theorem tendsto_annulus_integral_zero {Ω : Set (HeisenbergGroupN N)}
    (hΩ_meas : MeasurableSet Ω) {W : HeisenbergGroupN N → ℝ} (hW_nn : ∀ η ∈ Ω, 0 ≤ W η)
    (hW_int : IntegrableOn W Ω volume)
    {S : ℕ → Set (HeisenbergGroupN N)} (hS_meas : ∀ n, MeasurableSet (S n))
    (hS_esc : ∀ η ∈ Ω, ∀ᶠ n in atTop, η ∉ S n) :
    Tendsto (fun n ↦ ∫ η in Ω ∩ S n, W η) atTop (𝓝 0) := by
  have h_eq : ∀ n, ∫ η in Ω ∩ S n, W η = ∫ η in Ω, (S n).indicator W η := by
    intro n
    rw [integral_indicator (hS_meas n), Measure.restrict_restrict (hS_meas n), inter_comm]
  simp_rw [h_eq]
  have h0 : (0 : ℝ) = ∫ _η in Ω, (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence W
    (fun n ↦ hW_int.1.indicator (hS_meas n)) hW_int
    (fun n ↦ (ae_restrict_mem hΩ_meas).mono fun η hη ↦ ?_)
    ((ae_restrict_mem hΩ_meas).mono fun η hη ↦ ?_)
  · by_cases hηS : η ∈ S n
    · simp [hηS, Real.norm_eq_abs, abs_of_nonneg (hW_nn η hη)]
    · simp [hηS, hW_nn η hη]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hS_esc η hη] with n hn
    simp [hn]

/-- Vanishing a.e. on `Ω` from `∫_Ω |η|_H^γ |w(η)|^r f(η) dη = 0` when `f > 0` on `Ω` and
`r > 0`. -/
theorem ae_eq_zero_of_weighted_integral_eq_zero {Ω : Set (HeisenbergGroupN N)}
    (hΩ_meas : MeasurableSet Ω) {w f : HeisenbergGroupN N → ℝ} {γ r : ℝ} (hr : 0 < r)
    (hf_pos : ∀ η ∈ Ω, 0 < f η)
    (hint : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ * |w η| ^ r * f η) Ω volume)
    (hzero : ∫ η in Ω, HeisenbergGroupN.koranyiNorm η ^ γ * |w η| ^ r * f η = 0) :
    w =ᵐ[volume.restrict Ω] 0 := by
  have hnn : (0 : HeisenbergGroupN N → ℝ) ≤ᶠ[MeasureTheory.ae (volume.restrict Ω)]
      fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ * |w η| ^ r * f η :=
    (ae_restrict_mem hΩ_meas).mono fun η hη ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
        (Real.rpow_nonneg (abs_nonneg _) _)) (hf_pos η hη).le
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero
  have hne1 : ∀ᵐ η ∂(volume.restrict Ω), η ≠ (1 : HeisenbergGroupN N) :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (volume_singleton_one_eq_zero N))
  refine ((ae_restrict_mem hΩ_meas).and (hae.and hne1)).mono fun η ⟨hηΩ, hprod, hη1⟩ ↦ ?_
  have hρ_pos : 0 < HeisenbergGroupN.koranyiNorm η :=
    lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg η)
      (Ne.symm (HeisenbergGroupN.koranyiNorm_eq_zero_iff.not.mpr hη1))
  have h1 : HeisenbergGroupN.koranyiNorm η ^ γ ≠ 0 :=
    (Real.rpow_pos_of_pos hρ_pos γ).ne'
  have h2 : f η ≠ 0 := (hf_pos η hηΩ).ne'
  have hpow : |w η| ^ r = 0 := by
    rcases mul_eq_zero.mp hprod with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · exact absurd h1' h1
      · exact h2'
    · exact absurd h3 h2
  exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hr.ne').mp hpow)

/-- Upgrade `w =ᵐ[volume.restrict Ω] 0` on an open set `Ω ⊆ HeisenbergGroupN N` to pointwise
vanishing `∀ η ∈ Ω, w η = 0` when `ContinuousOn w Ω`. -/
theorem eqOn_zero_of_continuousOn_ae_eq_zero {Ω : Set (HeisenbergGroupN N)}
    (hΩ : IsOpen Ω) {w : HeisenbergGroupN N → ℝ} (hw_cont : ContinuousOn w Ω)
    (hw_ae : w =ᵐ[volume.restrict Ω] 0) :
    ∀ η ∈ Ω, w η = 0 := by
  have : (volume : Measure (HeisenbergGroupN N)).IsOpenPosMeasure := isOpenPosMeasure_volume N
  exact Measure.eqOn_open_of_ae_eq hw_ae hΩ hw_cont continuousOn_const

/-- Closed-ball exhaustion `B_n = closedBall 1 (2 ^ n)` for `HeisenbergGroupN N`. -/
noncomputable def wholeBallExhaustion (N : ℕ) (n : ℕ) : Set (HeisenbergGroupN N) :=
  Metric.closedBall (1 : HeisenbergGroupN N) ((2 : ℝ) ^ n)

/-- Definitional unfolding of `wholeBallExhaustion`. -/
theorem wholeBallExhaustion_def (N : ℕ) (n : ℕ) :
    wholeBallExhaustion N n = Metric.closedBall (1 : HeisenbergGroupN N) ((2 : ℝ) ^ n) := rfl

/-- Each dyadic closed ball `wholeBallExhaustion N n` is measurable. -/
theorem measurableSet_wholeBallExhaustion (N n : ℕ) :
    MeasurableSet (wholeBallExhaustion N n) :=
  isClosed_closedBall.measurableSet

/-- `wholeBallExhaustion N` is monotone in `n`. -/
theorem monotone_wholeBallExhaustion (N : ℕ) : Monotone (wholeBallExhaustion N) := by
  intro m n hmn
  exact Metric.closedBall_subset_closedBall (pow_le_pow_right₀ one_le_two hmn)

/-- Every element of `HeisenbergGroupN N` lies in `wholeBallExhaustion N n` for some `n`. -/
theorem cov_wholeBallExhaustion {N : ℕ} (η : HeisenbergGroupN N) :
    ∃ n, η ∈ wholeBallExhaustion N n := by
  obtain ⟨n, hn⟩ := exists_nat_ge (HeisenbergGroupN.koranyiNorm η)
  refine ⟨n, ?_⟩
  have h2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  simpa [wholeBallExhaustion, Metric.mem_closedBall, dist_one_right] using hn.trans h2n

/-- The horizontal gradient norm of the constant function `1` vanishes identically. -/
theorem horizGradNorm_const_one (N : ℕ) (η : HeisenbergGroupN N) :
    horizGradNorm (fun _ : HeisenbergGroupN N ↦ (1 : ℝ)) η = 0 := by
  rw [horizGradNorm_def, horizGradNormSq_def]
  have h0 : ∑ j : Fin N,
      (HeisenbergGroupN.leftFieldX j (fun _ : HeisenbergGroupN N ↦ (1 : ℝ)) η ^ 2 +
        HeisenbergGroupN.leftFieldY j (fun _ : HeisenbergGroupN N ↦ (1 : ℝ)) η ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldY_def]
  rw [h0, Real.sqrt_zero]

/-- The sub-Laplacian of the constant function `1` vanishes identically. -/
theorem subLaplacian_const_one (N : ℕ) (η : HeisenbergGroupN N) :
    HeisenbergGroupN.subLaplacian (fun _ : HeisenbergGroupN N ↦ (1 : ℝ)) η = 0 :=
  subLaplacian_const 1 η

/-- Scalar multiplication law `Δ_H (c * φ) = c * Δ_H φ` for `C^2` functions. -/
theorem subLaplacian_const_mul_of_contDiff {c : ℝ} {φ : HeisenbergGroupN N → ℝ}
    (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm)) (η : HeisenbergGroupN N) :
    HeisenbergGroupN.subLaplacian (fun ξ ↦ c * φ ξ) η =
      c * HeisenbergGroupN.subLaplacian φ η := by
  have hinner : horizGradInner (fun _ : HeisenbergGroupN N ↦ c) φ η = 0 := by
    simp [horizGradInner_def, HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldY_def]
  rw [subLaplacian_mul (f := fun _ ↦ c) contDiffAt_const hφ.contDiffAt, subLaplacian_const,
    hinner, mul_zero, mul_zero, add_zero, add_zero]

/-- Scalar multiplication law `horizGradNormSq (c * φ) = c^2 * horizGradNormSq φ` for `C^2`
functions. -/
theorem horizGradNormSq_const_mul_of_contDiff {c : ℝ} {φ : HeisenbergGroupN N → ℝ}
    (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm)) (η : HeisenbergGroupN N) :
    horizGradNormSq (fun ξ ↦ c * φ ξ) η = c ^ 2 * horizGradNormSq φ η := by
  have hd : DifferentiableAt ℝ (φ ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd η) := (hφ.differentiable two_ne_zero).differentiableAt
  rw [horizGradNormSq_def, horizGradNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hX := leftFieldX_mul (f := fun _ : HeisenbergGroupN N ↦ c) (differentiableAt_const c) hd j
  have hY := leftFieldY_mul (f := fun _ : HeisenbergGroupN N ↦ c) (differentiableAt_const c) hd j
  have hcX : HeisenbergGroupN.leftFieldX j (fun _ : HeisenbergGroupN N ↦ c) η = 0 := by
    simp [HeisenbergGroupN.leftFieldX_def]
  have hcY : HeisenbergGroupN.leftFieldY j (fun _ : HeisenbergGroupN N ↦ c) η = 0 := by
    simp [HeisenbergGroupN.leftFieldY_def]
  rw [hX, hY, hcX, hcY]; ring

private theorem subLaplacian_eq_zero_of_eventuallyEq_const {c : ℝ}
    {φ : HeisenbergGroupN N → ℝ} {η : HeisenbergGroupN N} (hev : φ =ᶠ[𝓝 η] fun _ ↦ c) :
    HeisenbergGroupN.subLaplacian φ η = 0 := by
  have hX_ev : ∀ j : Fin N, HeisenbergGroupN.leftFieldX j φ =ᶠ[𝓝 η] 0 := fun j ↦ by
    filter_upwards [eventually_eventually_nhds.mpr hev] with ζ hζ
    rw [HeisenbergGroupN.leftFieldX_def]
    have hcurve : (fun s : ℝ ↦ φ (ζ * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =ᶠ[
        𝓝 (0 : ℝ)] fun _ ↦ c := by
      have h0 : ζ * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ = ζ := by ext <;> simp
      have hcont : Continuous (fun s : ℝ ↦ ζ * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) := by
        rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
        have hcomp : HeisenbergGroupN.homeomorphProd ∘
            (fun s : ℝ ↦ ζ * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) =
            fun s : ℝ ↦ (ζ.x + s • EuclideanSpace.single j 1, ζ.y,
              ζ.τ - 2 * inner ℝ (s • EuclideanSpace.single j 1) ζ.y) := by
          ext s <;>
            [simp; simp; (simp only [Function.comp_apply, HeisenbergGroupN.homeomorphProd_apply,
              HeisenbergGroupN.mul_τ, inner_zero_right, zero_sub]; ring)]
        rw [hcomp]; fun_prop
      have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
      rw [h0] at ht
      exact ht.eventually hζ
    rw [Filter.EventuallyEq.deriv_eq hcurve]; simp
  have hY_ev : ∀ j : Fin N, HeisenbergGroupN.leftFieldY j φ =ᶠ[𝓝 η] 0 := fun j ↦ by
    filter_upwards [eventually_eventually_nhds.mpr hev] with ζ hζ
    rw [HeisenbergGroupN.leftFieldY_def]
    have hcurve : (fun s : ℝ ↦ φ (ζ * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =ᶠ[
        𝓝 (0 : ℝ)] fun _ ↦ c := by
      have h0 : ζ * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ = ζ := by ext <;> simp
      have hcont : Continuous (fun s : ℝ ↦ ζ * ⟨0, s • EuclideanSpace.single j 1, 0⟩) := by
        rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
        have hcomp : HeisenbergGroupN.homeomorphProd ∘
            (fun s : ℝ ↦ ζ * ⟨0, s • EuclideanSpace.single j 1, 0⟩) =
            fun s : ℝ ↦ (ζ.x, ζ.y + s • EuclideanSpace.single j 1,
              ζ.τ + 2 * inner ℝ ζ.x (s • EuclideanSpace.single j 1)) := by
          ext s <;>
            [simp; simp; (simp only [Function.comp_apply, HeisenbergGroupN.homeomorphProd_apply,
              HeisenbergGroupN.mul_τ, inner_zero_left, sub_zero]; ring)]
        rw [hcomp]; fun_prop
      have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
      rw [h0] at ht
      exact ht.eventually hζ
    rw [Filter.EventuallyEq.deriv_eq hcurve]; simp
  rw [HeisenbergGroupN.subLaplacian_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hXX : HeisenbergGroupN.leftFieldX j (HeisenbergGroupN.leftFieldX j φ) η = 0 := by
    rw [HeisenbergGroupN.leftFieldX_def]
    have h0 : η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ = η := by ext <;> simp
    have hcont : Continuous (fun s : ℝ ↦ η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) := by
      rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
      have hcomp : HeisenbergGroupN.homeomorphProd ∘
          (fun s : ℝ ↦ η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) =
          fun s : ℝ ↦ (η.x + s • EuclideanSpace.single j 1, η.y,
            η.τ - 2 * inner ℝ (s • EuclideanSpace.single j 1) η.y) := by
        ext s <;>
          [simp; simp; (simp only [Function.comp_apply, HeisenbergGroupN.homeomorphProd_apply,
            HeisenbergGroupN.mul_τ, inner_zero_right, zero_sub]; ring)]
      rw [hcomp]; fun_prop
    have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
    rw [h0] at ht
    have hcurve : (fun s : ℝ ↦ HeisenbergGroupN.leftFieldX j φ
        (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =ᶠ[𝓝 (0 : ℝ)] 0 := ht.eventually (hX_ev j)
    rw [Filter.EventuallyEq.deriv_eq hcurve]; simp
  have hYY : HeisenbergGroupN.leftFieldY j (HeisenbergGroupN.leftFieldY j φ) η = 0 := by
    rw [HeisenbergGroupN.leftFieldY_def]
    have h0 : η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ = η := by ext <;> simp
    have hcont : Continuous (fun s : ℝ ↦ η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) := by
      rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
      have hcomp : HeisenbergGroupN.homeomorphProd ∘
          (fun s : ℝ ↦ η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) =
          fun s : ℝ ↦ (η.x, η.y + s • EuclideanSpace.single j 1,
            η.τ + 2 * inner ℝ η.x (s • EuclideanSpace.single j 1)) := by
        ext s <;>
          [simp; simp; (simp only [Function.comp_apply, HeisenbergGroupN.homeomorphProd_apply,
            HeisenbergGroupN.mul_τ, inner_zero_left, sub_zero]; ring)]
      rw [hcomp]; fun_prop
    have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
    rw [h0] at ht
    have hcurve : (fun s : ℝ ↦ HeisenbergGroupN.leftFieldY j φ
        (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =ᶠ[𝓝 (0 : ℝ)] 0 := ht.eventually (hY_ev j)
    rw [Filter.EventuallyEq.deriv_eq hcurve]; simp
  rw [hXX, hYY, add_zero]

private theorem horizGradNorm_eq_zero_of_eventuallyEq_const {c : ℝ}
    {φ : HeisenbergGroupN N → ℝ} {η : HeisenbergGroupN N} (hev : φ =ᶠ[𝓝 η] fun _ ↦ c) :
    horizGradNorm φ η = 0 := by
  rw [horizGradNorm_def, horizGradNormSq_def]
  have hsum : ∑ j : Fin N,
      (HeisenbergGroupN.leftFieldX j φ η ^ 2 + HeisenbergGroupN.leftFieldY j φ η ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hX : HeisenbergGroupN.leftFieldX j φ η = 0 := by
      rw [HeisenbergGroupN.leftFieldX_def]
      have h0 : η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ = η := by ext <;> simp
      have hcont : Continuous (fun s : ℝ ↦ η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) := by
        rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
        have hcomp : HeisenbergGroupN.homeomorphProd ∘
            (fun s : ℝ ↦ η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) =
            fun s : ℝ ↦ (η.x + s • EuclideanSpace.single j 1, η.y,
              η.τ - 2 * inner ℝ (s • EuclideanSpace.single j 1) η.y) := by
          ext s <;>
            [simp; simp; (simp only [Function.comp_apply, HeisenbergGroupN.homeomorphProd_apply,
              HeisenbergGroupN.mul_τ, inner_zero_right, zero_sub]; ring)]
        rw [hcomp]; fun_prop
      have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
      rw [h0] at ht
      have hcurve : (fun s : ℝ ↦ φ (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =ᶠ[
          𝓝 (0 : ℝ)] fun _ ↦ c := ht.eventually hev
      rw [Filter.EventuallyEq.deriv_eq hcurve]; simp
    have hY : HeisenbergGroupN.leftFieldY j φ η = 0 := by
      rw [HeisenbergGroupN.leftFieldY_def]
      have h0 : η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ = η := by ext <;> simp
      have hcont : Continuous (fun s : ℝ ↦ η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) := by
        rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
        have hcomp : HeisenbergGroupN.homeomorphProd ∘
            (fun s : ℝ ↦ η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) =
            fun s : ℝ ↦ (η.x, η.y + s • EuclideanSpace.single j 1,
              η.τ + 2 * inner ℝ η.x (s • EuclideanSpace.single j 1)) := by
          ext s <;>
            [simp; simp; (simp only [Function.comp_apply, HeisenbergGroupN.homeomorphProd_apply,
              HeisenbergGroupN.mul_τ, inner_zero_left, sub_zero]; ring)]
        rw [hcomp]; fun_prop
      have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
      rw [h0] at ht
      have hcurve : (fun s : ℝ ↦ φ (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =ᶠ[
          𝓝 (0 : ℝ)] fun _ ↦ c := ht.eventually hev
      rw [Filter.EventuallyEq.deriv_eq hcurve]; simp
    rw [hX, hY]; ring
  rw [hsum, Real.sqrt_zero]

/-- Integrability of `|η|_H^γ |v(η)|^p f(η)` on a measurable subset `E ⊆ Ω` whenever an
admissible test function `ψ = f * φ^b` satisfies `φ = 1` on `E`. -/
theorem integrableOn_weighted_v_of_cutoff_eq_one {Ω E : Set (HeisenbergGroupN N)}
    (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Ω)
    {u v f φ : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ b : ℝ}
    (hsol : IsWeakSolution Ω p q m₁ m₂ γ₁ γ₂ u v)
    (hψ : IsAdmissibleTest Ω (fun η ↦ f η * φ η ^ b))
    (hφ_one : ∀ η ∈ E, φ η = 1) :
    IntegrableOn (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₁ * |v η| ^ p * f η) E volume := by
  have hint : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₁ * |v η| ^ p * (f η * φ η ^ b)) Ω volume :=
    hsol.integrableOn_v _ hψ
  refine (hint.mono_set hE_sub).congr_fun (fun η hη ↦ ?_) hE_meas
  simp [hφ_one η hη, Real.one_rpow]

/-- Integrability of `|η|_H^γ |u(η)|^q f(η)` on a measurable subset `E ⊆ Ω` whenever an
admissible test function `ψ = f * φ^b` satisfies `φ = 1` on `E`. -/
theorem integrableOn_weighted_u_of_cutoff_eq_one {Ω E : Set (HeisenbergGroupN N)}
    (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Ω)
    {u v f φ : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ b : ℝ}
    (hsol : IsWeakSolution Ω p q m₁ m₂ γ₁ γ₂ u v)
    (hψ : IsAdmissibleTest Ω (fun η ↦ f η * φ η ^ b))
    (hφ_one : ∀ η ∈ E, φ η = 1) :
    IntegrableOn (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₂ * |u η| ^ q * f η) E volume := by
  have hint : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₂ * |u η| ^ q * (f η * φ η ^ b)) Ω volume :=
    hsol.integrableOn_u _ hψ
  refine (hint.mono_set hE_sub).congr_fun (fun η hη ↦ ?_) hE_meas
  simp [hφ_one η hη, Real.one_rpow]

/-- General compact-annulus integrability helper: if `K = tsupport φ ∩ (Metric.ball 1 R)ᶜ`
(`R > 0`), `W_ker` and `D_pow` are continuous on `HeisenbergGroupN N`, `D_pow` vanishes outside `K`,
and `hΩ_meas : MeasurableSet Ω`, then `koranyiNorm η ^ s * W_ker η * D_pow η` is integrable on
`Ω`. -/
theorem integrableOn_kernel_of_compactSupport_outside_ball
    {Ω : Set (HeisenbergGroupN N)} (hΩ_meas : MeasurableSet Ω)
    {φ W_ker D_pow : HeisenbergGroupN N → ℝ} (hφ_supp : HasCompactSupport φ)
    {R : ℝ} (hR : 0 < R) (s : ℝ)
    (hW_cont : Continuous W_ker) (hD_cont : Continuous D_pow)
    (hD_zero : ∀ η ∉ tsupport φ ∩ (Metric.ball (1 : HeisenbergGroupN N) R)ᶜ, D_pow η = 0) :
    IntegrableOn (fun η : HeisenbergGroupN N ↦
        HeisenbergGroupN.koranyiNorm η ^ s * W_ker η * D_pow η)
      Ω volume := by
  have : MeasureTheory.IsFiniteMeasureOnCompacts
      (MeasureTheory.volume : MeasureTheory.Measure (HeisenbergGroupN N)) :=
    { lt_top_of_isCompact := fun K hK ↦ by
        rcases hK.isBounded.subset_closedBall (1 : HeisenbergGroupN N) with ⟨r, hr⟩
        have hr0 : 0 ≤ max r 0 := le_max_right r 0
        refine (MeasureTheory.measure_mono
          (hr.trans (Metric.closedBall_subset_closedBall (le_max_left r 0)))).trans_lt ?_
        rw [HeisenbergGroupN.volume_closedBall_eq 1 hr0]
        exact ENNReal.mul_lt_top (HeisenbergGroupN.unitKoranyiBallVol_lt_top N)
          ENNReal.ofReal_lt_top }
  let K : Set (HeisenbergGroupN N) := tsupport φ ∩ (Metric.ball (1 : HeisenbergGroupN N) R)ᶜ
  have hK_comp : IsCompact K := hφ_supp.inter_right isOpen_ball.isClosed_compl
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  let g : HeisenbergGroupN N → ℝ := fun η ↦
    HeisenbergGroupN.koranyiNorm η ^ s * W_ker η * D_pow η
  have h_meas_g : AEStronglyMeasurable g (volume.restrict Ω) :=
    ((((continuous_koranyiNorm_group N).measurable.pow_const s).mul hW_cont.measurable).mul
      hD_cont.measurable).aestronglyMeasurable
  have h_on_K : IntegrableOn g (Ω ∩ K) volume := by
    have hg_cont_K : ContinuousOn g K := by
      refine ContinuousOn.mul (ContinuousOn.mul ?_ hW_cont.continuousOn) hD_cont.continuousOn
      exact (continuous_koranyiNorm_group N).continuousOn.rpow_const fun η hη ↦ Or.inl <| by
        have hge : R ≤ HeisenbergGroupN.koranyiNorm η := by
          simpa [K, Metric.mem_ball, dist_one_right, not_lt] using hη.2
        linarith
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hg_cont_K
    have h_meas_ΩK : MeasurableSet (Ω ∩ K) := hΩ_meas.inter hK_meas
    have hvol_lt : volume (Ω ∩ K) < ⊤ :=
      (measure_mono Set.inter_subset_right).trans_lt hK_comp.measure_lt_top
    have hconst_int : IntegrableOn (fun _ : HeisenbergGroupN N ↦ M) (Ω ∩ K) volume :=
      integrableOn_const hvol_lt.ne
    exact hconst_int.mono' (h_meas_g.mono_set Set.inter_subset_left)
      ((ae_restrict_mem h_meas_ΩK).mono fun η hη ↦ hM η hη.2)
  have h_off_K : IntegrableOn g (Ω \ K) volume := by
    refine integrableOn_zero.congr_fun (fun η hη ↦ ?_) (hΩ_meas.diff hK_meas)
    simp [g, hD_zero η hη.2]
  have hunion : (Ω ∩ K) ∪ (Ω \ K) = Ω := Set.inter_union_sdiff Ω K
  rw [← hunion]
  exact h_on_K.union h_off_K

/-- Integrability on `Ω` of `|η|_H^{(1 - λ)γ} f(η) |Δ_H φ(η)|^λ` when `f` is continuous on
`HeisenbergGroupN N` and `φ` is smooth, compactly supported, and constant on `Metric.ball 1 R`
(`R > 0`). -/
theorem integrableOn_LaplacianKernel_of_compactSupport_outside_ball
    {Ω : Set (HeisenbergGroupN N)} (hΩ_meas : MeasurableSet Ω)
    {f φ : HeisenbergGroupN N → ℝ} (hf_cont : Continuous f)
    (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm))
    (hφ_supp : HasCompactSupport φ) {R c₀ lam : ℝ} (hR : 0 < R) (hlam : 0 < lam)
    (hφ_const : ∀ η ∈ Metric.ball (1 : HeisenbergGroupN N) R, φ η = c₀) (γ : ℝ) :
    IntegrableOn (fun η : HeisenbergGroupN N ↦
        HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * f η *
          |HeisenbergGroupN.subLaplacian φ η| ^ lam)
      Ω volume := by
  have hlap_cont := continuous_subLaplacian_group hφ
  refine integrableOn_kernel_of_compactSupport_outside_ball hΩ_meas hφ_supp hR ((1 - lam) * γ)
    hf_cont ((hlap_cont.abs).rpow_const fun _ ↦ Or.inr hlam.le) fun η hη ↦ ?_
  rw [mem_inter_iff, mem_compl_iff, not_and_or, not_not] at hη
  have hlap0 : HeisenbergGroupN.subLaplacian φ η = 0 := by
    rcases hη with hnot_supp | hin_ball
    · exact subLaplacian_eq_zero_of_eventuallyEq_const
        (notMem_tsupport_iff_eventuallyEq.mp hnot_supp)
    · exact subLaplacian_eq_zero_of_eventuallyEq_const
        (Filter.Eventually.mono (isOpen_ball.mem_nhds hin_ball) hφ_const)
  simp [hlap0, Real.zero_rpow hlam.ne']

/-- Integrability on `Ω` of `|η|_H^{(1 - λ)γ} f(η) (horizGradNormSq φ η)^λ` when `f` is continuous
on `HeisenbergGroupN N` and `φ` is smooth, compactly supported, and constant on `Metric.ball 1 R`
(`R > 0`). -/
theorem integrableOn_gradSqKernel_of_compactSupport_outside_ball
    {Ω : Set (HeisenbergGroupN N)} (hΩ_meas : MeasurableSet Ω)
    {f φ : HeisenbergGroupN N → ℝ} (hf_cont : Continuous f)
    (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm))
    (hφ_supp : HasCompactSupport φ) {R c₀ lam : ℝ} (hR : 0 < R) (hlam : 0 < lam)
    (hφ_const : ∀ η ∈ Metric.ball (1 : HeisenbergGroupN N) R, φ η = c₀) (γ : ℝ) :
    IntegrableOn (fun η : HeisenbergGroupN N ↦
        HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * f η *
          horizGradNormSq φ η ^ lam)
      Ω volume := by
  have hsq_cont : Continuous (horizGradNormSq φ) := by
    rw [show horizGradNormSq φ = fun η ↦ horizGradNorm φ η ^ 2 from
      funext fun η ↦ (horizGradNorm_sq φ η).symm]
    exact (continuous_horizGradNorm_of_contDiff hφ).pow 2
  refine integrableOn_kernel_of_compactSupport_outside_ball hΩ_meas hφ_supp hR ((1 - lam) * γ)
    hf_cont (hsq_cont.rpow_const fun _ ↦ Or.inr hlam.le) fun η hη ↦ ?_
  rw [mem_inter_iff, mem_compl_iff, not_and_or, not_not] at hη
  have hg0 : horizGradNorm φ η = 0 := by
    rcases hη with hnot_supp | hin_ball
    · exact horizGradNorm_eq_zero_of_eventuallyEq_const
        (notMem_tsupport_iff_eventuallyEq.mp hnot_supp)
    · exact horizGradNorm_eq_zero_of_eventuallyEq_const
        (Filter.Eventually.mono (isOpen_ball.mem_nhds hin_ball) hφ_const)
  rw [← horizGradNorm_sq, hg0, zero_pow two_ne_zero, Real.zero_rpow hlam.ne']

/-- Continuous horizontal gradient norm of `affineWeight a b c d` on `HeisenbergGroupN N`. -/
theorem continuous_horizGradNorm_affineWeight (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ) :
    Continuous (horizGradNorm (affineWeight a b c d)) := by
  have hsq : Continuous (horizGradNormSq (affineWeight a b c d)) := by
    have heq : horizGradNormSq (affineWeight a b c d) = fun η ↦
        ∑ j : Fin N, ((a j - 2 * c * η.y j) ^ 2 + (b j + 2 * c * η.x j) ^ 2) := by
      ext η
      rw [horizGradNormSq_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [leftFieldX_affineWeight, leftFieldY_affineWeight]
    rw [heq]
    have hx : Continuous (fun η : HeisenbergGroupN N ↦ η.x) :=
      continuous_fst.comp HeisenbergGroupN.homeomorphProd.continuous
    have hy : Continuous (fun η : HeisenbergGroupN N ↦ η.y) :=
      continuous_fst.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
    have hterm : ∀ j : Fin N, Continuous (fun η : HeisenbergGroupN N ↦
        (a j - 2 * c * η.y j) ^ 2 + (b j + 2 * c * η.x j) ^ 2) := fun j ↦ by
      have hxj : Continuous (fun η : HeisenbergGroupN N ↦ η.x j) :=
        (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp hx
      have hyj : Continuous (fun η : HeisenbergGroupN N ↦ η.y j) :=
        (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp hy
      exact ((continuous_const.sub (continuous_const.mul hyj)).pow 2).add
        ((continuous_const.add (continuous_const.mul hxj)).pow 2)
    fun_prop
  rw [show horizGradNorm (affineWeight a b c d) =
      fun η ↦ Real.sqrt (horizGradNormSq (affineWeight a b c d) η) from rfl]
  exact hsq.sqrt

/-- Continuous affine power weight `affinePowerWeight α a b c d` when `0 ≤ α`. -/
theorem continuous_affinePowerWeight {α : ℝ} (hα : 0 ≤ α)
    (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ) :
    Continuous (affinePowerWeight α a b c d) := by
  have hw : Continuous (affineWeight a b c d) := by
    have hx : Continuous (fun η : HeisenbergGroupN N ↦ η.x) :=
      continuous_fst.comp HeisenbergGroupN.homeomorphProd.continuous
    have hy : Continuous (fun η : HeisenbergGroupN N ↦ η.y) :=
      continuous_fst.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
    have hτ : Continuous (fun η : HeisenbergGroupN N ↦ η.τ) :=
      continuous_snd.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
    exact (((continuous_const.inner hx).add (continuous_const.inner hy)).add
      (continuous_const.mul hτ)).add continuous_const
  rw [show affinePowerWeight α a b c d =
      fun η ↦ max (affineWeight a b c d η) 0 ^ α from rfl]
  exact (hw.max continuous_const).rpow_const fun _ ↦ Or.inr hα

/-- Integrability on `affineHalfSpace a b c d` of the gradient kernel integrand for
`f = affinePowerWeight α a b c d` when `0 < lam ≤ α` and `φ` is smooth, compactly supported,
and constant on `Metric.ball 1 R` (`R > 0`). -/
theorem integrableOn_affineGradKernel_of_compactSupport_outside_ball
    (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ)
    {α lam : ℝ} (hlam : 0 < lam) (hα : lam ≤ α)
    {φ : HeisenbergGroupN N → ℝ} (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm))
    (hφ_supp : HasCompactSupport φ) {R c₀ : ℝ} (hR : 0 < R)
    (hφ_const : ∀ η ∈ Metric.ball (1 : HeisenbergGroupN N) R, φ η = c₀) (γ : ℝ) :
    IntegrableOn (fun η : HeisenbergGroupN N ↦
        HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) *
          affinePowerWeight α a b c d η ^ (1 - lam) *
          horizGradNorm (affinePowerWeight α a b c d) η ^ lam *
          horizGradNorm φ η ^ lam)
      (affineHalfSpace a b c d) volume := by
  have hα_pos : 0 < α := hlam.trans_le hα
  let W_ker : HeisenbergGroupN N → ℝ := fun η ↦
    α ^ lam * affinePowerWeight (α - lam) a b c d η *
      horizGradNorm (affineWeight a b c d) η ^ lam
  have hW_cont : Continuous W_ker :=
    (continuous_const.mul (continuous_affinePowerWeight (sub_nonneg.mpr hα) a b c d)).mul
      ((continuous_horizGradNorm_affineWeight a b c d).rpow_const fun _ ↦ Or.inr hlam.le)
  have hker := integrableOn_kernel_of_compactSupport_outside_ball
    (isOpen_affineHalfSpace a b c d).measurableSet hφ_supp hR ((1 - lam) * γ)
    hW_cont ((continuous_horizGradNorm_of_contDiff hφ).rpow_const fun _ ↦ Or.inr hlam.le)
    fun η hη ↦ by
      rw [mem_inter_iff, mem_compl_iff, not_and_or, not_not] at hη
      have hg0 : horizGradNorm φ η = 0 := by
        rcases hη with hnot_supp | hin_ball
        · exact horizGradNorm_eq_zero_of_eventuallyEq_const
            (notMem_tsupport_iff_eventuallyEq.mp hnot_supp)
        · exact horizGradNorm_eq_zero_of_eventuallyEq_const
            (Filter.Eventually.mono (isOpen_ball.mem_nhds hin_ball) hφ_const)
      simp [hg0, Real.zero_rpow hlam.ne']
  refine hker.congr_fun (fun η hη ↦ ?_) (isOpen_affineHalfSpace a b c d).measurableSet
  have hw_pos : 0 < affineWeight a b c d η := hη
  rw [horizGradNorm_affinePowerWeight hα_pos a b c d hη]
  simp only [W_ker, affinePowerWeight_def, max_eq_left hw_pos.le]
  have hpow : affineWeight a b c d η ^ (α - lam) =
      affineWeight a b c d η ^ (α * (1 - lam)) *
        affineWeight a b c d η ^ ((α - 1) * lam) := by
    rw [← Real.rpow_add hw_pos]; congr 1; ring
  have hpow1 : (affineWeight a b c d η ^ α) ^ (1 - lam) =
      affineWeight a b c d η ^ (α * (1 - lam)) :=
    (Real.rpow_mul hw_pos.le _ _).symm
  have hpow2 : (α * affineWeight a b c d η ^ (α - 1) *
      horizGradNorm (affineWeight a b c d) η) ^ lam =
      α ^ lam * affineWeight a b c d η ^ ((α - 1) * lam) *
        horizGradNorm (affineWeight a b c d) η ^ lam := by
    rw [Real.mul_rpow (mul_nonneg hα_pos.le (Real.rpow_nonneg hw_pos.le _))
        (horizGradNorm_nonneg _ _),
      Real.mul_rpow hα_pos.le (Real.rpow_nonneg hw_pos.le _),
      ← Real.rpow_mul hw_pos.le]
  rw [hpow, hpow1, hpow2]
  ring

end ExhaustionTools

/-! ### Smooth Sobolev Membership and Global Sub-Laplacian Integration by Parts -/

section SmoothIntegrationByParts

private abbrev SmoothProdSpace (N : ℕ) := EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × ℝ

private instance instIsFiniteMeasureOnCompactsVolumeSmooth (N : ℕ) :
    IsFiniteMeasureOnCompacts (volume : Measure (HeisenbergGroupN N)) where
  lt_top_of_isCompact K hK := by
    rcases hK.isBounded.subset_closedBall (1 : HeisenbergGroupN N) with ⟨r, hr⟩
    refine (measure_mono
      (hr.trans (Metric.closedBall_subset_closedBall (le_max_left r 0)))).trans_lt ?_
    rw [HeisenbergGroupN.volume_closedBall_eq 1 (le_max_right r 0)]
    exact ENNReal.mul_lt_top (HeisenbergGroupN.unitKoranyiBallVol_lt_top N) ENNReal.ofReal_lt_top

private theorem deriv_horiz_eq_zero_of_ev_const {N : ℕ} {c : ℝ}
    (vx vy : EuclideanSpace ℝ (Fin N)) {f : HeisenbergGroupN N → ℝ} {η : HeisenbergGroupN N}
    (hev : f =ᶠ[𝓝 η] fun _ ↦ c) :
    deriv (fun s : ℝ ↦ f (η * ⟨s • vx, s • vy, 0⟩)) 0 = 0 := by
  have h0 : η * ⟨(0 : ℝ) • vx, (0 : ℝ) • vy, 0⟩ = η := by ext <;> simp
  have hc : Continuous (fun s : ℝ ↦ η * ⟨s • vx, s • vy, 0⟩) := by
    rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
    have hcomp : HeisenbergGroupN.homeomorphProd ∘ (fun s : ℝ ↦ η * ⟨s • vx, s • vy, 0⟩) =
        fun s ↦ (η.x + s • vx, η.y + s • vy,
          η.τ + 2 * (inner ℝ η.x (s • vy) - inner ℝ (s • vx) η.y)) := by
      ext s <;> simp [Function.comp_apply, HeisenbergGroupN.homeomorphProd_apply]
    rw [hcomp]; fun_prop
  have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto; rw [h0] at ht
  have hev' : (fun s : ℝ ↦ f (η * ⟨s • vx, s • vy, 0⟩)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ c :=
    ht.eventually hev
  rw [Filter.EventuallyEq.deriv_eq hev']; simp

private theorem memLp_of_continuous_isCompact {N : ℕ} {K : Set (HeisenbergGroupN N)}
    (hK : IsCompact K) (p : ℝ) {f : HeisenbergGroupN N → ℝ} (hf : Continuous f) :
    MemLp f (ENNReal.ofReal p) (volume.restrict K) := by
  have : Fact (volume K < ⊤) := ⟨hK.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact (memLp_top_of_bound hf.aestronglyMeasurable M
    ((ae_restrict_mem hK.isClosed.measurableSet).mono hM)).mono_exponent le_top

/-- Every globally $C^2$ function on `HeisenbergGroupN N` belongs to
$W_{\mathrm{loc}}^{1,p}(\Omega)$ for any $\Omega \subseteq \mathbf{H}_N$ and $p \in \mathbb{R}$. -/
theorem memW1pLoc_of_contDiff {N : ℕ} (Ω : Set (HeisenbergGroupN N)) (p : ℝ)
    {u : HeisenbergGroupN N → ℝ} (hu : ContDiff ℝ 2 (u ∘ HeisenbergGroupN.equivProd.symm)) :
    MemW1pLoc Ω p u := by
  have hu_cont : Continuous u := by
    have hcomp : u = (u ∘ HeisenbergGroupN.equivProd.symm) ∘ HeisenbergGroupN.homeomorphProd := rfl
    rw [hcomp]; exact hu.continuous.comp HeisenbergGroupN.homeomorphProd.continuous
  have hg_cont : Continuous (horizGradNorm u) := continuous_horizGradNorm_of_contDiff hu
  exact ⟨hu_cont.aestronglyMeasurable, fun K hK _ ↦
    ⟨memLp_of_continuous_isCompact hK p hu_cont, memLp_of_continuous_isCompact hK p hg_cont⟩⟩

private theorem contDiff_one_leftFieldX {N : ℕ} (j : Fin N) {f : HeisenbergGroupN N → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ HeisenbergGroupN.equivProd.symm)) :
    ContDiff ℝ 1 (HeisenbergGroupN.leftFieldX j f ∘ HeisenbergGroupN.equivProd.symm) := by
  let F := f ∘ HeisenbergGroupN.equivProd.symm
  have hDF : ContDiff ℝ 1 (fderiv ℝ F) := hf.fderiv_right (m := 1) (by norm_num)
  have heq : (HeisenbergGroupN.leftFieldX j f ∘ HeisenbergGroupN.equivProd.symm) =
      fun p : SmoothProdSpace N ↦
        fderiv ℝ F p (EuclideanSpace.single j 1, 0, 0) - 2 * p.2.1 j * fderiv ℝ F p (0, 0, 1) := by
    ext p
    have hξ : HeisenbergGroupN.equivProd (HeisenbergGroupN.equivProd.symm p) = p :=
      HeisenbergGroupN.equivProd.apply_symm_apply p
    have hd : DifferentiableAt ℝ F
        (HeisenbergGroupN.equivProd (HeisenbergGroupN.equivProd.symm p)) := by
      rw [hξ]; exact hf.contDiffAt.differentiableAt two_ne_zero
    change HeisenbergGroupN.leftFieldX j f (HeisenbergGroupN.equivProd.symm p) = _
    rw [HeisenbergGroupN.leftFieldX_eq_fderiv j hd, HeisenbergGroupN.centralDeriv_eq_fderiv hd, hξ]
    rfl
  rw [heq]
  have hyj : ContDiff ℝ 1 (fun p : SmoothProdSpace N ↦ p.2.1 j) := by
    have h : (fun p : SmoothProdSpace N ↦ p.2.1 j) =
        fun p : SmoothProdSpace N ↦ inner ℝ (EuclideanSpace.single j (1 : ℝ)) p.2.1 := by
      ext p; rw [EuclideanSpace.inner_single_left]; simp
    rw [h]
    exact (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
      (contDiff_fst.comp contDiff_snd)
  exact (hDF.clm_apply contDiff_const).sub
    ((contDiff_const.mul hyj).mul (hDF.clm_apply contDiff_const))

private theorem contDiff_one_leftFieldY {N : ℕ} (j : Fin N) {f : HeisenbergGroupN N → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ HeisenbergGroupN.equivProd.symm)) :
    ContDiff ℝ 1 (HeisenbergGroupN.leftFieldY j f ∘ HeisenbergGroupN.equivProd.symm) := by
  let F := f ∘ HeisenbergGroupN.equivProd.symm
  have hDF : ContDiff ℝ 1 (fderiv ℝ F) := hf.fderiv_right (m := 1) (by norm_num)
  have heq : (HeisenbergGroupN.leftFieldY j f ∘ HeisenbergGroupN.equivProd.symm) =
      fun p : SmoothProdSpace N ↦
        fderiv ℝ F p (0, EuclideanSpace.single j 1, 0) + 2 * p.1 j * fderiv ℝ F p (0, 0, 1) := by
    ext p
    have hξ : HeisenbergGroupN.equivProd (HeisenbergGroupN.equivProd.symm p) = p :=
      HeisenbergGroupN.equivProd.apply_symm_apply p
    have hd : DifferentiableAt ℝ F
        (HeisenbergGroupN.equivProd (HeisenbergGroupN.equivProd.symm p)) := by
      rw [hξ]; exact hf.contDiffAt.differentiableAt two_ne_zero
    change HeisenbergGroupN.leftFieldY j f (HeisenbergGroupN.equivProd.symm p) = _
    rw [HeisenbergGroupN.leftFieldY_eq_fderiv j hd, HeisenbergGroupN.centralDeriv_eq_fderiv hd, hξ]
    rfl
  rw [heq]
  have hxj : ContDiff ℝ 1 (fun p : SmoothProdSpace N ↦ p.1 j) := by
    have h : (fun p : SmoothProdSpace N ↦ p.1 j) =
        fun p : SmoothProdSpace N ↦ inner ℝ (EuclideanSpace.single j (1 : ℝ)) p.1 := by
      ext p; rw [EuclideanSpace.inner_single_left]; simp
    rw [h]
    exact (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp contDiff_fst
  exact (hDF.clm_apply contDiff_const).add
    ((contDiff_const.mul hxj).mul (hDF.clm_apply contDiff_const))

private theorem diffAt_horiz_X {N : ℕ} {f : HeisenbergGroupN N → ℝ} {η : HeisenbergGroupN N}
    (hf : DifferentiableAt ℝ (f ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η))
    (j : Fin N) :
    DifferentiableAt ℝ (fun s : ℝ ↦ f (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) 0 := by
  have h0 : HeisenbergGroupN.equivProd (η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩) =
      HeisenbergGroupN.equivProd η := by ext <;> simp
  have hcurve : DifferentiableAt ℝ (fun s : ℝ ↦
      HeisenbergGroupN.equivProd (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) 0 := by
    have hc : (fun s : ℝ ↦
        HeisenbergGroupN.equivProd (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =
        fun s : ℝ ↦ (η.x + s • EuclideanSpace.single j 1, η.y, η.τ - 2 * (s * η.y j)) := by
      ext s
      · simp
      · simp
      · have hin : inner ℝ (s • EuclideanSpace.single j (1 : ℝ)) η.y = s * η.y j := by
          rw [real_inner_smul_left, EuclideanSpace.inner_single_left]; simp
        simp only [HeisenbergGroupN.equivProd_apply, HeisenbergGroupN.mul_τ,
          inner_zero_right, zero_sub, hin]; ring
    rw [hc]; fun_prop
  have hf' : DifferentiableAt ℝ (f ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd (η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩)) := by
    rwa [h0]
  change DifferentiableAt ℝ ((f ∘ HeisenbergGroupN.equivProd.symm) ∘ fun s : ℝ ↦
    HeisenbergGroupN.equivProd (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) 0
  exact hf'.comp (0 : ℝ) hcurve

private theorem diffAt_horiz_Y {N : ℕ} {f : HeisenbergGroupN N → ℝ} {η : HeisenbergGroupN N}
    (hf : DifferentiableAt ℝ (f ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η))
    (j : Fin N) :
    DifferentiableAt ℝ (fun s : ℝ ↦ f (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) 0 := by
  have h0 : HeisenbergGroupN.equivProd (η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩) =
      HeisenbergGroupN.equivProd η := by ext <;> simp
  have hcurve : DifferentiableAt ℝ (fun s : ℝ ↦
      HeisenbergGroupN.equivProd (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) 0 := by
    have hc : (fun s : ℝ ↦
        HeisenbergGroupN.equivProd (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =
        fun s : ℝ ↦ (η.x, η.y + s • EuclideanSpace.single j 1, η.τ + 2 * (s * η.x j)) := by
      ext s
      · simp
      · simp
      · have hin : inner ℝ η.x (s • EuclideanSpace.single j (1 : ℝ)) = s * η.x j := by
          rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp
        simp only [HeisenbergGroupN.equivProd_apply, HeisenbergGroupN.mul_τ,
          inner_zero_left, sub_zero, hin]; ring
    rw [hc]; fun_prop
  have hf' : DifferentiableAt ℝ (f ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd (η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩)) := by
    rwa [h0]
  change DifferentiableAt ℝ ((f ∘ HeisenbergGroupN.equivProd.symm) ∘ fun s : ℝ ↦
    HeisenbergGroupN.equivProd (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) 0
  exact hf'.comp (0 : ℝ) hcurve

private theorem integral_deriv_horiz_curve_eq_zero {N : ℕ}
    (vx vy : EuclideanSpace ℝ (Fin N)) {H : HeisenbergGroupN N → ℝ}
    (hH : ContDiff ℝ 1 (H ∘ HeisenbergGroupN.equivProd.symm)) (hsupp : HasCompactSupport H) :
    ∫ η : HeisenbergGroupN N, deriv (fun t : ℝ ↦ H (η * ⟨t • vx, t • vy, 0⟩)) 0 = 0 := by
  let γ : ℝ → HeisenbergGroupN N := fun t ↦ ⟨t • vx, t • vy, 0⟩
  let FP : SmoothProdSpace N → ℝ := H ∘ HeisenbergGroupN.equivProd.symm
  let Dγ : HeisenbergGroupN N → SmoothProdSpace N :=
    fun η ↦ (vx, vy, 2 * (inner ℝ η.x vy - inner ℝ vx η.y))
  have hline : ∀ (t : ℝ) (η : HeisenbergGroupN N),
      HeisenbergGroupN.equivProd (η * γ t) = HeisenbergGroupN.equivProd η + t • Dγ η := by
    intro t η
    ext <;> [simp [γ, Dγ]; simp [γ, Dγ];
      (simp only [HeisenbergGroupN.equivProd_apply, HeisenbergGroupN.mul_τ, γ, Dγ,
        inner_smul_right, inner_smul_left, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
        starRingEnd_apply, star_trivial]; ring)]
  let F : ℝ → HeisenbergGroupN N → ℝ := fun t η ↦ H (η * γ t)
  let F' : ℝ → HeisenbergGroupN N → ℝ :=
    fun t η ↦ fderiv ℝ FP (HeisenbergGroupN.equivProd (η * γ t)) (Dγ η)
  have hdiff : ∀ η : HeisenbergGroupN N, ∀ t : ℝ, HasDerivAt (F · η) (F' t η) t := by
    intro η t
    have hfun : (F · η) = fun s : ℝ ↦ FP (HeisenbergGroupN.equivProd η + s • Dγ η) := by
      ext s; simp only [F, FP, Function.comp_apply, ← hline s η,
        HeisenbergGroupN.equivProd.symm_apply_apply]
    rw [hfun]
    have hl : HasDerivAt (fun s : ℝ ↦ HeisenbergGroupN.equivProd η + s • Dγ η) (Dγ η) t := by
      simpa [one_smul] using
        ((hasDerivAt_id t).smul_const (Dγ η)).const_add (HeisenbergGroupN.equivProd η)
    have hFP_d : DifferentiableAt ℝ FP (HeisenbergGroupN.equivProd η + t • Dγ η) :=
      (hH.differentiable one_ne_zero) _
    dsimp only [F']; rw [hline t η]
    exact hFP_d.hasFDerivAt.comp_hasDerivAt t hl
  have hH_cont : Continuous H := by
    have hcomp : H = FP ∘ HeisenbergGroupN.homeomorphProd := rfl
    rw [hcomp]; exact hH.continuous.comp HeisenbergGroupN.homeomorphProd.continuous
  have hγ_cont : Continuous γ := by
    rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
    change Continuous (fun t : ℝ ↦ (t • vx, t • vy, (0 : ℝ)))
    fun_prop
  have hF'_cont : Continuous (Function.uncurry F') := by
    have hDF_cont : Continuous (fderiv ℝ FP) := (hH.fderiv_right (m := 0) (by norm_num)).continuous
    have hp_cont : Continuous (fun q : ℝ × HeisenbergGroupN N ↦
        HeisenbergGroupN.equivProd (q.2 * γ q.1)) :=
      HeisenbergGroupN.homeomorphProd.continuous.comp
        (continuous_snd.mul (hγ_cont.comp continuous_fst))
    have hD_cont : Continuous (fun q : ℝ × HeisenbergGroupN N ↦ Dγ q.2) := by
      have hx : Continuous (fun q : ℝ × HeisenbergGroupN N ↦ q.2.x) :=
        continuous_fst.comp (HeisenbergGroupN.homeomorphProd.continuous.comp continuous_snd)
      have hy : Continuous (fun q : ℝ × HeisenbergGroupN N ↦ q.2.y) :=
        continuous_fst.comp (continuous_snd.comp
          (HeisenbergGroupN.homeomorphProd.continuous.comp continuous_snd))
      have hsub : Continuous (fun q : ℝ × HeisenbergGroupN N ↦
          inner ℝ q.2.x vy - inner ℝ vx q.2.y) :=
        (hx.inner continuous_const).sub (continuous_const.inner hy)
      exact Continuous.prodMk continuous_const
        (Continuous.prodMk continuous_const (continuous_const.mul hsub))
    exact Continuous.clm_apply (hDF_cont.comp hp_cont) hD_cont
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (1 : HeisenbergGroupN N)
  let R₁ : ℝ := max R 0 + HeisenbergGroupN.koranyiNorm (γ 1) + 1
  let K₁ : Set (HeisenbergGroupN N) := Metric.closedBall 1 R₁
  have hK₁_comp : IsCompact K₁ := isCompact_closedBall_one R₁
  have hout_K₁ : ∀ {t : ℝ}, t ∈ Metric.ball (0 : ℝ) 1 → ∀ {η : HeisenbergGroupN N},
      η ∉ K₁ → η * γ t ∉ tsupport H := by
    intro t ht η hηK hmem
    have ht_lt : |t| < 1 := by simpa [Real.dist_eq] using ht
    have h1 : dist (η * γ t) 1 ≤ max R 0 := (hR hmem).trans (le_max_left R 0)
    have hdil : γ t = HeisenbergGroupN.dilation t (γ 1) := by ext <;> simp [γ]
    have h2 : dist η (η * γ t) ≤ HeisenbergGroupN.koranyiNorm (γ 1) := by
      rw [HeisenbergGroupN.dist_eq, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one,
        HeisenbergGroupN.koranyiNorm_inv, hdil, HeisenbergGroupN.koranyiNorm_dilation]
      exact mul_le_of_le_one_left (HeisenbergGroupN.koranyiNorm_nonneg _) ht_lt.le
    have htri := (dist_triangle η (η * γ t) 1).trans (add_le_add h2 h1)
    apply hηK
    rw [Metric.mem_closedBall]
    dsimp only [R₁]; linarith
  have hF'_zero_out : ∀ {t : ℝ}, t ∈ Metric.ball (0 : ℝ) 1 → ∀ {η : HeisenbergGroupN N},
      η ∉ K₁ → F' t η = 0 := by
    intro t ht η hηK
    have hnot : η * γ t ∉ tsupport H := hout_K₁ ht hηK
    have hev : FP =ᶠ[𝓝 (HeisenbergGroupN.equivProd (η * γ t))] 0 := by
      have hopen : IsOpen (tsupport H)ᶜ := (isClosed_tsupport H).isOpen_compl
      have htend : Tendsto HeisenbergGroupN.homeomorphProd.symm
          (𝓝 (HeisenbergGroupN.equivProd (η * γ t))) (𝓝 (η * γ t)) :=
        HeisenbergGroupN.homeomorphProd.symm.continuous.continuousAt.tendsto
      filter_upwards [htend.eventually (hopen.mem_nhds hnot)] with p hp
      change H (HeisenbergGroupN.homeomorphProd.symm p) = 0
      exact Function.notMem_support.mp fun hs ↦ hp (subset_tsupport H hs)
    dsimp only [F']
    rw [hev.fderiv_eq]; simp
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod hK₁_comp).exists_bound_of_continuousOn
    hF'_cont.continuousOn
  let bound : HeisenbergGroupN N → ℝ := K₁.indicator (fun _ ↦ max M 0)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const hK₁_comp.measure_lt_top.ne).integrable_indicator
      isClosed_closedBall.measurableSet
  have hbound_le : ∀ᵐ η ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F' t η‖ ≤ bound η := by
    refine Eventually.of_forall fun η t ht ↦ ?_
    by_cases hη : η ∈ K₁
    · simp only [bound, Set.indicator_of_mem hη]
      exact (hM (t, η) ⟨Metric.ball_subset_closedBall ht, hη⟩).trans (le_max_left M 0)
    · simp only [bound, Set.indicator_of_notMem hη, hF'_zero_out ht hη, norm_zero, le_rfl]
  have hF0_eq : F 0 = H := by
    ext η; dsimp only [F, γ]; rw [zero_smul, zero_smul]; change H (η * 1) = H η; rw [mul_one]
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) volume :=
    Eventually.of_forall fun t ↦
      (hH_cont.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
  have hF0_int : Integrable (F 0) volume := by
    rw [hF0_eq]; exact hH_cont.integrable_of_hasCompactSupport hsupp
  have hF'0_meas : AEStronglyMeasurable (F' 0) volume :=
    (hF'_cont.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) hF_meas hF0_int hF'0_meas hbound_le hbound_int
    (Eventually.of_forall fun η t _ ↦ hdiff η t)).2
  have hconst_int : ∀ t : ℝ, ∫ η, F t η = ∫ η, H η := fun t ↦ integral_mul_right_eq_self H (γ t)
  have hzero_deriv : HasDerivAt (fun t : ℝ ↦ ∫ η, F t η) 0 0 := by
    simpa [funext hconst_int] using hasDerivAt_const (0 : ℝ) (∫ η, H η)
  have hint_zero : ∫ η, F' 0 η = 0 := hparam.unique hzero_deriv
  have hpt_eq : ∀ η : HeisenbergGroupN N,
      deriv (fun t : ℝ ↦ H (η * ⟨t • vx, t • vy, 0⟩)) 0 = F' 0 η :=
    fun η ↦ (hdiff η 0).deriv
  simpa only [hpt_eq] using hint_zero

/-- Global sub-Laplacian integration by parts on `HeisenbergGroupN N` for $u \in C^2(\mathbf{H}_N)$
and $\varphi \in C^2_c(\mathbf{H}_N)$:
$$\int_{\mathbf{H}_N} u(\eta)\,\Delta_{\mathrm{H}}\varphi(\eta)\,d\eta =
  \int_{\mathbf{H}_N} \Delta_{\mathrm{H}} u(\eta)\,\varphi(\eta)\,d\eta.$$ -/
theorem integral_mul_subLaplacian_eq {N : ℕ} {u φ : HeisenbergGroupN N → ℝ}
    (hu : ContDiff ℝ 2 (u ∘ HeisenbergGroupN.equivProd.symm))
    (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm))
    (hsupp : HasCompactSupport φ) :
    ∫ η : HeisenbergGroupN N, u η * HeisenbergGroupN.subLaplacian φ η =
      ∫ η : HeisenbergGroupN N, HeisenbergGroupN.subLaplacian u η * φ η := by
  have hu_cont : Continuous u := by
    have hcomp : u = (u ∘ HeisenbergGroupN.equivProd.symm) ∘ HeisenbergGroupN.homeomorphProd := rfl
    rw [hcomp]; exact hu.continuous.comp HeisenbergGroupN.homeomorphProd.continuous
  have hφ_cont : Continuous φ := by
    have hcomp : φ = (φ ∘ HeisenbergGroupN.equivProd.symm) ∘ HeisenbergGroupN.homeomorphProd := rfl
    rw [hcomp]; exact hφ.continuous.comp HeisenbergGroupN.homeomorphProd.continuous
  have hlap_u_cont : Continuous (HeisenbergGroupN.subLaplacian u) :=
    continuous_subLaplacian_of_contDiff hu
  have hlap_φ_cont : Continuous (HeisenbergGroupN.subLaplacian φ) :=
    continuous_subLaplacian_of_contDiff hφ
  have hsupp_X_of : ∀ {f : HeisenbergGroupN N → ℝ}, HasCompactSupport f → ∀ j : Fin N,
      HasCompactSupport (HeisenbergGroupN.leftFieldX j f) := by
    intro f hf j
    refine hf.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport f))
    intro η hη
    by_contra hnot
    have h0 := deriv_horiz_eq_zero_of_ev_const (EuclideanSpace.single j 1) 0
      (notMem_tsupport_iff_eventuallyEq.mp hnot)
    exact hη (by simpa [HeisenbergGroupN.leftFieldX_def] using h0)
  have hsupp_Y_of : ∀ {f : HeisenbergGroupN N → ℝ}, HasCompactSupport f → ∀ j : Fin N,
      HasCompactSupport (HeisenbergGroupN.leftFieldY j f) := by
    intro f hf j
    refine hf.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport f))
    intro η hη
    by_contra hnot
    have h0 := deriv_horiz_eq_zero_of_ev_const 0 (EuclideanSpace.single j 1)
      (notMem_tsupport_iff_eventuallyEq.mp hnot)
    exact hη (by simpa [HeisenbergGroupN.leftFieldY_def] using h0)
  let WX : Fin N → HeisenbergGroupN N → ℝ := fun j η ↦
    u η * HeisenbergGroupN.leftFieldX j φ η - HeisenbergGroupN.leftFieldX j u η * φ η
  let WY : Fin N → HeisenbergGroupN N → ℝ := fun j η ↦
    u η * HeisenbergGroupN.leftFieldY j φ η - HeisenbergGroupN.leftFieldY j u η * φ η
  have hWX_cd : ∀ j, ContDiff ℝ 1 (WX j ∘ HeisenbergGroupN.equivProd.symm) := fun j ↦
    ((hu.of_le (by norm_num)).mul (contDiff_one_leftFieldX j hφ)).sub
      ((contDiff_one_leftFieldX j hu).mul (hφ.of_le (by norm_num)))
  have hWY_cd : ∀ j, ContDiff ℝ 1 (WY j ∘ HeisenbergGroupN.equivProd.symm) := fun j ↦
    ((hu.of_le (by norm_num)).mul (contDiff_one_leftFieldY j hφ)).sub
      ((contDiff_one_leftFieldY j hu).mul (hφ.of_le (by norm_num)))
  have hWX_supp : ∀ j, HasCompactSupport (WX j) := fun j ↦
    ((hsupp_X_of hsupp j).mul_left).sub hsupp.mul_left
  have hWY_supp : ∀ j, HasCompactSupport (WY j) := fun j ↦
    ((hsupp_Y_of hsupp j).mul_left).sub hsupp.mul_left
  have hWX_id : ∀ (j : Fin N) (η : HeisenbergGroupN N),
      HeisenbergGroupN.leftFieldX j (WX j) η =
        u η * HeisenbergGroupN.leftFieldX j (HeisenbergGroupN.leftFieldX j φ) η -
          HeisenbergGroupN.leftFieldX j (HeisenbergGroupN.leftFieldX j u) η * φ η := by
    intro j η
    let f1 : HeisenbergGroupN N → ℝ := fun ξ ↦ u ξ * HeisenbergGroupN.leftFieldX j φ ξ
    let f2 : HeisenbergGroupN N → ℝ := fun ξ ↦ -(HeisenbergGroupN.leftFieldX j u ξ * φ ξ)
    have hf1_d : DifferentiableAt ℝ (f1 ∘ HeisenbergGroupN.equivProd.symm)
        (HeisenbergGroupN.equivProd η) :=
      ((hu.of_le (by norm_num)).mul (contDiff_one_leftFieldX j hφ)).contDiffAt.differentiableAt
        one_ne_zero
    have hf2_d : DifferentiableAt ℝ (f2 ∘ HeisenbergGroupN.equivProd.symm)
        (HeisenbergGroupN.equivProd η) :=
      (((contDiff_one_leftFieldX j hu).mul
        (hφ.of_le (by norm_num))).neg).contDiffAt.differentiableAt one_ne_zero
    have h1 := leftFieldX_mul (f := u) (g := HeisenbergGroupN.leftFieldX j φ) (η := η)
      (hu.contDiffAt.differentiableAt two_ne_zero)
      ((contDiff_one_leftFieldX j hφ).contDiffAt.differentiableAt one_ne_zero) j
    have h2 := leftFieldX_mul (f := HeisenbergGroupN.leftFieldX j u) (g := φ) (η := η)
      ((contDiff_one_leftFieldX j hu).contDiffAt.differentiableAt one_ne_zero)
      (hφ.contDiffAt.differentiableAt two_ne_zero) j
    have hadd : HeisenbergGroupN.leftFieldX j (WX j) η =
        HeisenbergGroupN.leftFieldX j f1 η + HeisenbergGroupN.leftFieldX j f2 η := by
      have hc1 := diffAt_horiz_X hf1_d j
      have hc2 := diffAt_horiz_X hf2_d j
      rw [HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldX_def,
        HeisenbergGroupN.leftFieldX_def]
      simpa only [WX, f1, f2, sub_eq_add_neg] using (hc1.hasDerivAt.fun_add hc2.hasDerivAt).deriv
    have hneg2 : HeisenbergGroupN.leftFieldX j f2 η =
        -HeisenbergGroupN.leftFieldX j (fun ξ ↦ HeisenbergGroupN.leftFieldX j u ξ * φ ξ) η := by
      rw [HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldX_def]
      exact deriv.neg
    rw [hadd, hneg2, h1, h2]; ring
  have hWY_id : ∀ (j : Fin N) (η : HeisenbergGroupN N),
      HeisenbergGroupN.leftFieldY j (WY j) η =
        u η * HeisenbergGroupN.leftFieldY j (HeisenbergGroupN.leftFieldY j φ) η -
          HeisenbergGroupN.leftFieldY j (HeisenbergGroupN.leftFieldY j u) η * φ η := by
    intro j η
    let f1 : HeisenbergGroupN N → ℝ := fun ξ ↦ u ξ * HeisenbergGroupN.leftFieldY j φ ξ
    let f2 : HeisenbergGroupN N → ℝ := fun ξ ↦ -(HeisenbergGroupN.leftFieldY j u ξ * φ ξ)
    have hf1_d : DifferentiableAt ℝ (f1 ∘ HeisenbergGroupN.equivProd.symm)
        (HeisenbergGroupN.equivProd η) :=
      ((hu.of_le (by norm_num)).mul (contDiff_one_leftFieldY j hφ)).contDiffAt.differentiableAt
        one_ne_zero
    have hf2_d : DifferentiableAt ℝ (f2 ∘ HeisenbergGroupN.equivProd.symm)
        (HeisenbergGroupN.equivProd η) :=
      (((contDiff_one_leftFieldY j hu).mul
        (hφ.of_le (by norm_num))).neg).contDiffAt.differentiableAt one_ne_zero
    have h1 := leftFieldY_mul (f := u) (g := HeisenbergGroupN.leftFieldY j φ) (η := η)
      (hu.contDiffAt.differentiableAt two_ne_zero)
      ((contDiff_one_leftFieldY j hφ).contDiffAt.differentiableAt one_ne_zero) j
    have h2 := leftFieldY_mul (f := HeisenbergGroupN.leftFieldY j u) (g := φ) (η := η)
      ((contDiff_one_leftFieldY j hu).contDiffAt.differentiableAt one_ne_zero)
      (hφ.contDiffAt.differentiableAt two_ne_zero) j
    have hadd : HeisenbergGroupN.leftFieldY j (WY j) η =
        HeisenbergGroupN.leftFieldY j f1 η + HeisenbergGroupN.leftFieldY j f2 η := by
      have hc1 := diffAt_horiz_Y hf1_d j
      have hc2 := diffAt_horiz_Y hf2_d j
      rw [HeisenbergGroupN.leftFieldY_def, HeisenbergGroupN.leftFieldY_def,
        HeisenbergGroupN.leftFieldY_def]
      simpa only [WY, f1, f2, sub_eq_add_neg] using (hc1.hasDerivAt.fun_add hc2.hasDerivAt).deriv
    have hneg2 : HeisenbergGroupN.leftFieldY j f2 η =
        -HeisenbergGroupN.leftFieldY j (fun ξ ↦ HeisenbergGroupN.leftFieldY j u ξ * φ ξ) η := by
      rw [HeisenbergGroupN.leftFieldY_def, HeisenbergGroupN.leftFieldY_def]
      exact deriv.neg
    rw [hadd, hneg2, h1, h2]; ring
  have hX_int : ∀ j : Fin N, Integrable (HeisenbergGroupN.leftFieldX j (WX j)) volume := fun j ↦ by
    let F := WX j ∘ HeisenbergGroupN.equivProd.symm
    have hDF : Continuous (fderiv ℝ F) :=
      ((hWX_cd j).fderiv_right (m := 0) (by norm_num)).continuous
    have hy : Continuous (fun η : HeisenbergGroupN N ↦ η.y j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp
        (continuous_fst.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous))
    have hcont : Continuous (HeisenbergGroupN.leftFieldX j (WX j)) := by
      have heq : HeisenbergGroupN.leftFieldX j (WX j) = fun η ↦
          fderiv ℝ F (HeisenbergGroupN.equivProd η) (EuclideanSpace.single j 1, 0, 0) -
            2 * η.y j * fderiv ℝ F (HeisenbergGroupN.equivProd η) (0, 0, 1) := by
        ext η
        have hd := ((hWX_cd j).differentiable one_ne_zero) (HeisenbergGroupN.equivProd η)
        rw [HeisenbergGroupN.leftFieldX_eq_fderiv j hd, HeisenbergGroupN.centralDeriv_eq_fderiv hd]
      rw [heq]
      exact (((hDF.comp HeisenbergGroupN.homeomorphProd.continuous).clm_apply continuous_const).sub
        ((continuous_const.mul hy).mul
          ((hDF.comp HeisenbergGroupN.homeomorphProd.continuous).clm_apply continuous_const)))
    exact hcont.integrable_of_hasCompactSupport (hsupp_X_of (hWX_supp j) j)
  have hY_int : ∀ j : Fin N, Integrable (HeisenbergGroupN.leftFieldY j (WY j)) volume := fun j ↦ by
    let F := WY j ∘ HeisenbergGroupN.equivProd.symm
    have hDF : Continuous (fderiv ℝ F) :=
      ((hWY_cd j).fderiv_right (m := 0) (by norm_num)).continuous
    have hx : Continuous (fun η : HeisenbergGroupN N ↦ η.x j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp
        (continuous_fst.comp HeisenbergGroupN.homeomorphProd.continuous)
    have hcont : Continuous (HeisenbergGroupN.leftFieldY j (WY j)) := by
      have heq : HeisenbergGroupN.leftFieldY j (WY j) = fun η ↦
          fderiv ℝ F (HeisenbergGroupN.equivProd η) (0, EuclideanSpace.single j 1, 0) +
            2 * η.x j * fderiv ℝ F (HeisenbergGroupN.equivProd η) (0, 0, 1) := by
        ext η
        have hd := ((hWY_cd j).differentiable one_ne_zero) (HeisenbergGroupN.equivProd η)
        rw [HeisenbergGroupN.leftFieldY_eq_fderiv j hd, HeisenbergGroupN.centralDeriv_eq_fderiv hd]
      rw [heq]
      exact (((hDF.comp HeisenbergGroupN.homeomorphProd.continuous).clm_apply continuous_const).add
        ((continuous_const.mul hx).mul
          ((hDF.comp HeisenbergGroupN.homeomorphProd.continuous).clm_apply continuous_const)))
    exact hcont.integrable_of_hasCompactSupport (hsupp_Y_of (hWY_supp j) j)
  have hint_lhs : Integrable (fun η ↦ u η * HeisenbergGroupN.subLaplacian φ η) volume := by
    have hlap_supp : HasCompactSupport (HeisenbergGroupN.subLaplacian φ) := by
      refine hsupp.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal ?_ (isClosed_tsupport φ))
      intro η hη
      by_contra hnot
      exact hη (subLaplacian_eq_zero_of_eventuallyEq_const
        (notMem_tsupport_iff_eventuallyEq.mp hnot))
    exact (hu_cont.mul hlap_φ_cont).integrable_of_hasCompactSupport hlap_supp.mul_left
  have hint_rhs : Integrable (fun η ↦ HeisenbergGroupN.subLaplacian u η * φ η) volume :=
    (hlap_u_cont.mul hφ_cont).integrable_of_hasCompactSupport hsupp.mul_left
  have hsub_zero : ∫ η, (u η * HeisenbergGroupN.subLaplacian φ η -
      HeisenbergGroupN.subLaplacian u η * φ η) = 0 := by
    have hpt : (fun η ↦ u η * HeisenbergGroupN.subLaplacian φ η -
        HeisenbergGroupN.subLaplacian u η * φ η) =
        fun η ↦ ∑ j : Fin N,
          (HeisenbergGroupN.leftFieldX j (WX j) η + HeisenbergGroupN.leftFieldY j (WY j) η) := by
      ext η
      rw [HeisenbergGroupN.subLaplacian_def, HeisenbergGroupN.subLaplacian_def,
        Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hWX_id j η, hWY_id j η]; ring
    have hint_sum : ∀ s : Finset (Fin N),
        Integrable (fun η ↦ ∑ j ∈ s,
          (HeisenbergGroupN.leftFieldX j (WX j) η + HeisenbergGroupN.leftFieldY j (WY j) η))
          volume ∧
        (∫ η, ∑ j ∈ s,
          (HeisenbergGroupN.leftFieldX j (WX j) η + HeisenbergGroupN.leftFieldY j (WY j) η)) =
        ∑ j ∈ s, ∫ η,
          (HeisenbergGroupN.leftFieldX j (WX j) η + HeisenbergGroupN.leftFieldY j (WY j) η) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert k s hks ih =>
        have hk : Integrable
            (fun η ↦ HeisenbergGroupN.leftFieldX k (WX k) η +
              HeisenbergGroupN.leftFieldY k (WY k) η) volume :=
          (hX_int k).fun_add (hY_int k)
        simp_rw [Finset.sum_insert hks]
        exact ⟨hk.fun_add ih.1, by rw [integral_add hk ih.1, ih.2]⟩
    rw [hpt, (hint_sum Finset.univ).2]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_add (hX_int j) (hY_int j)]
    have h0X : ∫ η, HeisenbergGroupN.leftFieldX j (WX j) η = 0 := by
      have h := integral_deriv_horiz_curve_eq_zero (EuclideanSpace.single j 1) 0
        (hWX_cd j) (hWX_supp j)
      simpa only [HeisenbergGroupN.leftFieldX_def, smul_zero] using h
    have h0Y : ∫ η, HeisenbergGroupN.leftFieldY j (WY j) η = 0 := by
      have h := integral_deriv_horiz_curve_eq_zero 0 (EuclideanSpace.single j 1)
        (hWY_cd j) (hWY_supp j)
      simpa only [HeisenbergGroupN.leftFieldY_def, smul_zero] using h
    rw [h0X, h0Y, add_zero]
  linarith [integral_sub hint_lhs hint_rhs]

end SmoothIntegrationByParts

end Papers.arxiv_2106_01724
