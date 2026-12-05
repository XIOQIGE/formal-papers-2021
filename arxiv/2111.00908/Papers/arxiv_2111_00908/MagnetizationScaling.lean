module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tor Jonas Sjöstrand, Ferdi Aryasetiawan,
   "Magnon-phonon coupling from a crossing symmetric screened interaction", arXiv:2111.00908
   (v1), https://arxiv.org/abs/2111.00908. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2111_00908.IsotropicModel
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fock Spin Magnetization, Curie Temperature, and Bloch $T^{3/2}$ Scaling

Sharp $\eta \to 0^+$ Fock Bose-weighted spectral limit repairing the Sec. IV.B line-670 cutoff
divergence, Fock spin magnetization $m(T)$, unit-cell volume $V_u$ and $g\mu_B$ normalization
theorems (regularization and normalization notes for line 670), unique Fock Curie temperature $T_c$,
exact parabolic Bloch integral via $\Gamma(3/2)\zeta(3/2)$, and low-temperature Bloch $T^{3/2}$
scaling for `modelMagnonDispersion` (`arXiv:2111.00908v1`, Sec. IV.B lines 647–670, Fig. 6). All
results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2111.00908».tendsto_integral_Ioi_bose_mul_fockSpectralFn`,
  `fockMagnonReduction`, `intervalIntegrable_fockMagnonReduction_model`,
  `tendsto_integral_Ioi_bose_mul_fockTotalSpectral`,
  `tendsto_fockMagnonReduction_cutoff_at_zero`: sharp $\eta \to 0^+$ limit above $a > 0$ and
  cutoff removal $a \to 0^+$.
* `Papers.«arxiv-2111.00908».fockSpinMagnetization`,
  `tendsto_fockSpinMagnetization_zero_temp`, `tendsto_fockSpinMagnetization_temp_zero`,
  `errata_line670_normalization_mismatch`: magnetization $m(T)$, zero-temperature limit, and
  line-670 normalization comparison against Fig. 6 and $K = \pi / 7$.
* `Papers.«arxiv-2111.00908».strictMonoOn_fockMagnonReduction_temp`,
  `continuousOn_fockMagnonReduction_temp`, `tendsto_fockMagnonReduction_temp_zero`,
  `tendsto_fockMagnonReduction_temp_atTop`, `existsUnique_fockCurieTemp`,
  `fockSpinMagnetization_sign_of_curieTemp`: monotonicity, continuity, limits, and unique $T_c$.
* `Papers.«arxiv-2111.00908».bloch_parabolic_integral_eq`,
  `tendsto_fockMagnonReduction_bloch_t_rpow`, `tendsto_fockSpinMagnetization_bloch_t_rpow`:
  exact parabolic Bloch integral and low-temperature $T^{3/2}$ scaling law.
-/

public section

namespace Papers.arxiv_2111_00908

open MeasureTheory Filter Set
open scoped Topology Interval

/-! ### 1. Sharp $\eta \to 0^+$ Bose-Weighted Fock Limit and Cutoff Repair -/

private lemma measurable_boseDistribution (β : ℝ) :
    Measurable fun ω : ℝ ↦ Real.boseDistribution β ω := by
  simp_rw [Real.boseDistribution_apply]; fun_prop

private lemma continuousAt_boseDistribution {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω) :
    ContinuousAt (fun x : ℝ ↦ Real.boseDistribution β x) ω := by
  simp_rw [Real.boseDistribution_apply]
  exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
    continuous_const).continuousAt).inv₀
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβ hω))).ne'

private lemma boseDistribution_le_of_le_beta {β₁ β₂ ω : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) (hω : 0 < ω) :
    Real.boseDistribution β₂ ω ≤ Real.boseDistribution β₁ ω := by
  rw [Real.boseDistribution_apply, Real.boseDistribution_apply]
  exact inv_anti₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβ₁ hω)))
    (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hβ hω.le)) 1)

private lemma boseDistribution_lt_of_lt_beta {β₁ β₂ ω : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (hω : 0 < ω) :
    Real.boseDistribution β₂ ω < Real.boseDistribution β₁ ω := by
  rw [Real.boseDistribution_apply, Real.boseDistribution_apply]
  exact inv_strictAnti₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβ₁ hω)))
    (sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hβ hω)) 1)

private lemma measurable_fockSpectralFn (ωM : ℝ) {η : ℝ} (hη : 0 < η) :
    Measurable fun ω : ℝ ↦ fockSpectralFn ωM ω η := by
  rw [funext fun ω ↦ fockSpectralFn_eq ωM ω hη]; fun_prop

private lemma integral_Ioi_bose_mul_fockSpectralFn_bounds {a E β η : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hη : 0 < η) :
    0 ≤ ∫ ω in Set.Ioi a, Real.boseDistribution β ω * fockSpectralFn E ω η ∧
      (∫ ω in Set.Ioi a, Real.boseDistribution β ω * fockSpectralFn E ω η) ≤
        Real.boseDistribution β a := by
  have hnonneg : ∀ ω ∈ Set.Ioi a, 0 ≤ Real.boseDistribution β ω * fockSpectralFn E ω η :=
    fun ω hω ↦ mul_nonneg (Real.boseDistribution_pos hβ (ha.trans hω)).le
      (fockSpectralFn_pos E ω hη).le
  have hle : ∀ ω ∈ Set.Ioi a, Real.boseDistribution β ω * fockSpectralFn E ω η ≤
      Real.boseDistribution β a * fockSpectralFn E ω η := fun ω hω ↦
    mul_le_mul_of_nonneg_right
      ((Real.strictAntiOn_boseDistribution hβ).antitoneOn ha (ha.trans hω) hω.le)
      (fockSpectralFn_pos E ω hη).le
  have hdom : IntegrableOn
      (fun ω : ℝ ↦ Real.boseDistribution β a * fockSpectralFn E ω η) (Set.Ioi a) :=
    ((integrable_fockSpectralFn E hη).const_mul _).integrableOn
  have hlhs : IntegrableOn
      (fun ω : ℝ ↦ Real.boseDistribution β ω * fockSpectralFn E ω η) (Set.Ioi a) :=
    hdom.mono' ((measurable_boseDistribution β).mul
      (measurable_fockSpectralFn E hη)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (hnonneg ω hω)]; exact hle ω hω)
  refine ⟨setIntegral_nonneg measurableSet_Ioi hnonneg, ?_⟩
  calc ∫ ω in Set.Ioi a, Real.boseDistribution β ω * fockSpectralFn E ω η
      ≤ ∫ ω in Set.Ioi a, Real.boseDistribution β a * fockSpectralFn E ω η :=
        setIntegral_mono_on hlhs hdom measurableSet_Ioi hle
    _ = Real.boseDistribution β a * ∫ ω in Set.Ioi a, fockSpectralFn E ω η := integral_const_mul _ _
    _ ≤ Real.boseDistribution β a * ∫ ω : ℝ, fockSpectralFn E ω η :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable_fockSpectralFn E hη)
          (ae_of_all _ fun ω ↦ (fockSpectralFn_pos E ω hη).le))
          (Real.boseDistribution_pos hβ ha).le
    _ = Real.boseDistribution β a := by rw [integral_fockSpectralFn E hη, mul_one]

private lemma tendsto_integral_Ioi_bose_mul_fockSpectralFn_indicator {a E β : ℝ}
    (ha : 0 < a) (hE : E ≠ a) (hβ : 0 < β) :
    Tendsto
      (fun η : ℝ ↦ ∫ ω in Set.Ioi a, Real.boseDistribution β ω * fockSpectralFn E ω η)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((Set.Ioi a).indicator (Real.boseDistribution β) E)) := by
  let F : ℝ → ℝ → ℝ := fun η u ↦ (Set.Ioi ((a - E) / η)).indicator
    (fun u : ℝ ↦ Real.boseDistribution β (E + η * u) * (1 / Real.pi) / (1 + u ^ 2)) u
  let bound : ℝ → ℝ := fun u ↦ Real.boseDistribution β a / (Real.pi * (1 + u ^ 2))
  have hint_eq : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (∫ ω in Set.Ioi a, Real.boseDistribution β ω * fockSpectralFn E ω η) = ∫ u : ℝ, F η u :=
    eventually_mem_nhdsWithin.mono fun η (hηpos : 0 < η) ↦ by
      let g : ℝ → ℝ := fun ω ↦ Real.boseDistribution β ω * fockSpectralFn E ω η
      have hcomp := Measure.integral_comp_mul_left (fun x : ℝ ↦ (Set.Ioi a).indicator g (x + E)) η
      rw [abs_inv, abs_of_pos hηpos, smul_eq_mul] at hcomp
      have hmul : ∫ x : ℝ, (Set.Ioi a).indicator g (x + E) =
          η * ∫ u : ℝ, (Set.Ioi a).indicator g (η * u + E) := by
        rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hηpos.ne', one_mul]
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_add_right_eq_self (fun ω ↦ (Set.Ioi a).indicator g ω) E,
        hmul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only [F]
      by_cases hu : (a - E) / η < u
      · have harg : E + η * u ∈ Set.Ioi a := by
          rw [Set.mem_Ioi]; rw [div_lt_iff₀ hηpos] at hu; linarith
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu), add_comm (η * u) E,
          Set.indicator_of_mem harg]
        dsimp only [g]; rw [fockSpectralFn_eq E (E + η * u) hηpos]
        field_simp [hηpos.ne', Real.pi_ne_zero,
          show (E + η * u - E) ^ 2 + η ^ 2 ≠ 0 by positivity, show 1 + u ^ 2 ≠ 0 by positivity]
        ring
      · have harg : η * u + E ∉ Set.Ioi a := by
          rw [Set.mem_Ioi, not_lt]
          have := mul_le_mul_of_nonneg_left (not_lt.mp hu) hηpos.le
          rw [mul_div_cancel₀ _ hηpos.ne'] at this; linarith
        rw [Set.indicator_of_notMem (show u ∉ Set.Ioi ((a - E) / η) from hu),
          Set.indicator_of_notMem harg, mul_zero]
  have hF_meas : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0), AEStronglyMeasurable (F η) volume :=
    eventually_mem_nhdsWithin.mono fun η _ ↦ (Measurable.indicator
      ((((measurable_boseDistribution β).comp
        (measurable_const.add (measurable_const.mul measurable_id))).mul measurable_const).div
        (measurable_const.add (measurable_id.pow_const 2)))
      measurableSet_Ioi).aestronglyMeasurable
  have h_bound : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ᵐ u : ℝ ∂volume, ‖F η u‖ ≤ bound u :=
    eventually_mem_nhdsWithin.mono fun η (hηpos : 0 < η) ↦ ae_of_all _ fun u ↦ by
      dsimp only [F, bound]
      by_cases hu : (a - E) / η < u
      · have ha_lt : a < E + η * u := by rw [div_lt_iff₀ hηpos] at hu; linarith
        have hb_pos := Real.boseDistribution_pos hβ (ha.trans ha_lt)
        have hb_le :=
          (Real.strictAntiOn_boseDistribution hβ).antitoneOn ha (ha.trans ha_lt) ha_lt.le
        rw [Set.indicator_of_mem hu, Real.norm_of_nonneg (by positivity)]
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb_le (by positivity))
          (by positivity)).trans_eq
          (by field_simp [Real.pi_ne_zero, show 1 + u ^ 2 ≠ 0 by positivity])
      · rw [Set.indicator_of_notMem hu, norm_zero]
        exact div_nonneg (Real.boseDistribution_pos hβ ha).le (by positivity)
  have h_bound_int : Integrable bound volume := by
    rw [show bound = fun u : ℝ ↦ (Real.boseDistribution β a / Real.pi) * (1 + (1 * u) ^ 2)⁻¹ by
      ext u; simp only [bound, one_mul, div_eq_mul_inv, mul_inv]; ring]
    exact (integrable_inv_one_add_mul_sq one_ne_zero).const_mul _
  let limFun : ℝ → ℝ := fun u ↦
    (Set.Ioi a).indicator (Real.boseDistribution β) E * (1 / Real.pi) / (1 + u ^ 2)
  have h_lim : ∀ᵐ u : ℝ ∂volume, Tendsto (fun η : ℝ ↦ F η u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (limFun u)) := ae_of_all _ fun u ↦ by
    rcases lt_or_gt_of_ne hE with hlt | hgt
    · have hev : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0), F η u = 0 :=
        (tendsto_atTop.mp (Tendsto.const_mul_atTop (sub_pos.mpr hlt)
          tendsto_inv_nhdsGT_zero) u).mono fun η hη ↦ by
          dsimp only [F]; rw [← div_eq_mul_inv] at hη; rw [Set.indicator_of_notMem (not_lt.mpr hη)]
      simpa only [limFun, Set.indicator_of_notMem (show E ∉ Set.Ioi a from not_lt.mpr hlt.le),
        zero_mul, zero_div] using tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · have hev : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0),
          F η u = Real.boseDistribution β (E + η * u) * (1 / Real.pi) / (1 + u ^ 2) :=
        (tendsto_atBot.mp (Tendsto.const_mul_atTop_of_neg (sub_neg.mpr hgt)
          tendsto_inv_nhdsGT_zero) (u - 1)).mono fun η hη ↦ by
          dsimp only [F]; rw [← div_eq_mul_inv] at hη
          rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (lt_of_le_of_lt hη (by linarith)))]
      have harg : Tendsto (fun η : ℝ ↦ E + η * u) (nhdsWithin 0 (Set.Ioi 0)) (nhds E) := by
        simpa using (tendsto_const_nhds.add
          ((continuousAt_id (x := (0 : ℝ))).tendsto.mul_const u)).mono_left nhdsWithin_le_nhds
      simp only [limFun, Set.indicator_of_mem (Set.mem_Ioi.mpr hgt)]
      exact ((((continuousAt_boseDistribution hβ (ha.trans hgt)).tendsto.comp harg).mul_const
        (1 / Real.pi)).div_const (1 + u ^ 2)).congr' (hev.mono fun _ h ↦ h.symm)
  have hdom := tendsto_integral_filter_of_dominated_convergence
    bound hF_meas h_bound h_bound_int h_lim
  have hlim_int : ∫ u : ℝ, limFun u = (Set.Ioi a).indicator (Real.boseDistribution β) E := by
    rw [show limFun = fun u : ℝ ↦
        ((Set.Ioi a).indicator (Real.boseDistribution β) E * (1 / Real.pi)) *
          (1 + (1 * u) ^ 2)⁻¹ by ext u; simp only [limFun, one_mul, div_eq_mul_inv],
      integral_const_mul, integral_univ_inv_one_add_mul_sq 1, abs_one, div_one]
    field_simp [Real.pi_ne_zero]
  rw [hlim_int] at hdom; exact hdom.congr' (hint_eq.mono fun _ h ↦ h.symm)

/-- Sharp $\eta \to 0^+$ limit of the Bose-weighted Fock spectral integral above a positive cutoff
$0 < a < E$: $\lim_{\eta \to 0^+} \int_a^\infty n_B^\beta(\omega) A^{\mathrm{FM}}(E, \omega)\,
d\omega = n_B^\beta(E)$. -/
theorem tendsto_integral_Ioi_bose_mul_fockSpectralFn {a E β : ℝ}
    (ha : 0 < a) (haE : a < E) (hβ : 0 < β) :
    Tendsto
      (fun η : ℝ ↦ ∫ ω in Set.Ioi a, Real.boseDistribution β ω * fockSpectralFn E ω η)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.boseDistribution β E)) := by
  simpa [Set.indicator_of_mem (Set.mem_Ioi.mpr haE)] using
    tendsto_integral_Ioi_bose_mul_fockSpectralFn_indicator ha haE.ne' hβ

/-- Momentum-space Fock thermal magnon reduction integral
$\Delta n(\beta) = \int_0^K \frac{4\pi q^2\, dq}{\Omega_{\mathrm{BZ}}}
n_B^\beta(\omega^{\mathrm{M}}_q)$ (Sec. IV.B). -/
noncomputable def fockMagnonReduction (K ΩBZ β : ℝ) (ωM : ℝ → ℝ) : ℝ :=
  ∫ q in (0 : ℝ)..K, (4 * Real.pi * q ^ 2 / ΩBZ) * Real.boseDistribution β (ωM q)

theorem fockMagnonReduction_def (K ΩBZ β : ℝ) (ωM : ℝ → ℝ) :
    fockMagnonReduction K ΩBZ β ωM =
      ∫ q in (0 : ℝ)..K, (4 * Real.pi * q ^ 2 / ΩBZ) * Real.boseDistribution β (ωM q) := (rfl)

@[simp]
theorem fockMagnonReduction_apply (K ΩBZ β : ℝ) (ωM : ℝ → ℝ) :
    fockMagnonReduction K ΩBZ β ωM =
      ∫ q in (0 : ℝ)..K, (4 * Real.pi * q ^ 2 / ΩBZ) * Real.boseDistribution β (ωM q) := (rfl)

/-- Quadratic lower bound $0.1 (q / K)^2 \le \omega^{\mathrm{M}}_q$ for `modelMagnonDispersion K`
on $[0, K]$ ($K > 0$). -/
theorem modelMagnonDispersion_ge_quadratic {K q : ℝ} (hK : 0 < K) (hq : q ∈ Set.Icc 0 K) :
    0.1 * (q / K) ^ 2 ≤ modelMagnonDispersion K q := by
  have hθ_le : q * Real.pi / (2 * K) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos, hq.2]
  have hsin_lb : q / K ≤ Real.sin (q * Real.pi / (2 * K)) := by
    have h := Real.mul_le_sin (by positivity [hq.1]) hθ_le
    have heq : 2 / Real.pi * (q * Real.pi / (2 * K)) = q / K := by
      field_simp [Real.pi_ne_zero, hK.ne']
    linarith
  rw [modelMagnonDispersion_apply]
  have hqK : 0 ≤ q / K := div_nonneg hq.1 hK.le
  nlinarith [sq_nonneg (Real.sin (q * Real.pi / (2 * K)) - q / K)]

private lemma modelMagnonDispersion_pos_Ioc {K q : ℝ} (hK : 0 < K) (hq : q ∈ Set.Ioc 0 K) :
    0 < modelMagnonDispersion K q :=
  lt_of_lt_of_le (by positivity [hq.1] : 0 < 0.1 * (q / K) ^ 2)
    (modelMagnonDispersion_ge_quadratic hK ⟨hq.1.le, hq.2⟩)

/-- Uniform upper bound on the Fock magnon-reduction integrand for `modelMagnonDispersion K` on
$(0, K]$: $\left|\frac{4\pi q^2}{\Omega_{\mathrm{BZ}}} n_B^\beta(\omega^{\mathrm{M}}_q)\right|
\le \frac{40\pi K^2}{\beta |\Omega_{\mathrm{BZ}}|}$. -/
theorem norm_fockMagnonReduction_integrand_model_le {K ΩBZ β q : ℝ}
    (hK : 0 < K) (hΩ : ΩBZ ≠ 0) (hβ : 0 < β) (hq : q ∈ Set.Ioc 0 K) :
    ‖(4 * Real.pi * q ^ 2 / ΩBZ) * Real.boseDistribution β (modelMagnonDispersion K q)‖ ≤
      40 * Real.pi * K ^ 2 / (β * |ΩBZ|) := by
  have hdisp_lb := modelMagnonDispersion_ge_quadratic hK ⟨hq.1.le, hq.2⟩
  have hquad_pos : 0 < 0.1 * (q / K) ^ 2 := by positivity [hq.1]
  have hdisp_pos := lt_of_lt_of_le hquad_pos hdisp_lb
  have hb_le : Real.boseDistribution β (modelMagnonDispersion K q) ≤
      (β * (0.1 * (q / K) ^ 2))⁻¹ :=
    (Real.boseDistribution_le_inv_mul hβ hdisp_pos).trans
      (inv_anti₀ (mul_pos hβ hquad_pos) (mul_le_mul_of_nonneg_left hdisp_lb hβ.le))
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi * q ^ 2),
    abs_of_pos (Real.boseDistribution_pos hβ hdisp_pos)]
  calc (4 * Real.pi * q ^ 2 / |ΩBZ|) * Real.boseDistribution β (modelMagnonDispersion K q)
      ≤ (4 * Real.pi * q ^ 2 / |ΩBZ|) * (β * (0.1 * (q / K) ^ 2))⁻¹ := by gcongr
    _ = 40 * Real.pi * K ^ 2 / (β * |ΩBZ|) := by
        field_simp [hq.1.ne', hK.ne', hβ.ne', abs_ne_zero.mpr hΩ]; norm_num

/-- Interval integrability of the Fock magnon-reduction integrand for `modelMagnonDispersion K` on
$[0, K]$ ($K > 0$, $\Omega_{\mathrm{BZ}} \neq 0$, $\beta > 0$). -/
theorem intervalIntegrable_fockMagnonReduction_model {K ΩBZ β : ℝ}
    (hK : 0 < K) (hΩ : ΩBZ ≠ 0) (hβ : 0 < β) :
    IntervalIntegrable
      (fun q : ℝ ↦
        (4 * Real.pi * q ^ 2 / ΩBZ) * Real.boseDistribution β (modelMagnonDispersion K q))
      volume 0 K := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hK.le]
  have hmeas : AEStronglyMeasurable (fun q : ℝ ↦
      (4 * Real.pi * q ^ 2 / ΩBZ) * Real.boseDistribution β (modelMagnonDispersion K q))
      (volume.restrict (Set.Ioc 0 K)) :=
    (((continuous_const.mul (continuous_pow 2)).div_const ΩBZ).measurable.mul
      ((measurable_boseDistribution β).comp
        (continuous_modelMagnonDispersion K).measurable)).aestronglyMeasurable
  exact (integrableOn_const (C := 40 * Real.pi * K ^ 2 / (β * |ΩBZ|))
    (hs := measure_Ioc_lt_top.ne)).mono' hmeas
    ((ae_restrict_mem measurableSet_Ioc).mono fun q hq ↦
      norm_fockMagnonReduction_integrand_model_le hK hΩ hβ hq)

private lemma integrable_uncurry_bose_fockTotal {K ΩBZ β a : ℝ}
    (hΩ : 0 < ΩBZ) (hβ : 0 < β) (ha : 0 < a)
    {ωM : ℝ → ℝ} (hωM : ContinuousOn ωM (Set.Icc 0 K)) {η : ℝ} (hη : 0 < η) :
    Integrable
      (Function.uncurry fun ω q : ℝ ↦
        Real.boseDistribution β ω * ((4 * Real.pi * q ^ 2 / ΩBZ) * fockSpectralFn (ωM q) ω η))
      ((volume.restrict (Set.Ioi a)).prod (volume.restrict (Set.Ioc 0 K))) := by
  let F : ℝ → ℝ → ℝ := fun ω q ↦
    Real.boseDistribution β ω * ((4 * Real.pi * q ^ 2 / ΩBZ) * fockSpectralFn (ωM q) ω η)
  have hF_cont : ContinuousOn
      (fun z : ℝ × ℝ ↦ Real.boseDistribution β z.1 * ((4 * Real.pi * z.2 ^ 2 / ΩBZ) *
        ((1 / Real.pi) * (η / ((z.1 - ωM z.2) ^ 2 + η ^ 2)))))
      (Set.Ioi a ×ˢ Set.Ioc 0 K) := by
    have hb_cont : ContinuousOn (fun z : ℝ × ℝ ↦ Real.boseDistribution β z.1)
        (Set.Ioi a ×ˢ Set.Ioc 0 K) := by
      simp_rw [Real.boseDistribution_apply]
      exact ContinuousOn.inv₀ ((Real.continuous_exp.comp
        (continuous_const.mul continuous_fst)).sub continuous_const).continuousOn fun z hz ↦
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβ (ha.trans hz.1)))).ne'
    have hωM_snd : ContinuousOn (fun z : ℝ × ℝ ↦ ωM z.2) (Set.Ioi a ×ˢ Set.Ioc 0 K) :=
      hωM.comp continuousOn_snd fun _ hz ↦ Set.Ioc_subset_Icc_self hz.2
    exact hb_cont.mul
      (((continuous_const.mul (continuous_snd.pow 2)).div_const ΩBZ).continuousOn.mul
        (continuousOn_const.mul (continuousOn_const.div
          (((continuousOn_fst.sub hωM_snd).pow 2).add continuousOn_const) fun _ _ ↦ by positivity)))
  have hmeas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.Ioi a)).prod (volume.restrict (Set.Ioc 0 K))) := by
    rw [Measure.prod_restrict]
    exact (hF_cont.congr fun z _ ↦ by
      dsimp only [Function.uncurry, F]; rw [fockSpectralFn_eq _ _ hη]).aestronglyMeasurable
      (measurableSet_Ioi.prod measurableSet_Ioc)
  rw [integrable_prod_iff' hmeas]
  refine ⟨Eventually.of_forall fun q ↦ ?_, ?_⟩
  · have hdom : IntegrableOn (fun ω : ℝ ↦ Real.boseDistribution β a *
        (|4 * Real.pi * q ^ 2 / ΩBZ| * fockSpectralFn (ωM q) ω η)) (Set.Ioi a) :=
      ((integrable_fockSpectralFn (ωM q) hη).const_mul _).const_mul _ |>.integrableOn
    have hmeas_q : AEStronglyMeasurable (fun ω : ℝ ↦ F ω q) (volume.restrict (Set.Ioi a)) :=
      ((measurable_boseDistribution β).mul
        (measurable_const.mul (measurable_fockSpectralFn (ωM q) hη))).aestronglyMeasurable
    refine hdom.mono' hmeas_q ((ae_restrict_mem measurableSet_Ioi).mono fun ω hω ↦ ?_)
    have hb_pos := Real.boseDistribution_pos hβ (ha.trans hω)
    have hf_pos := fockSpectralFn_pos (ωM q) ω hη
    dsimp only [Function.uncurry, F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hb_pos, abs_of_pos hf_pos]
    exact mul_le_mul_of_nonneg_right
      ((Real.strictAntiOn_boseDistribution hβ).antitoneOn ha (ha.trans hω) hω.le) (by positivity)
  · have hpoly : IntegrableOn
        (fun q : ℝ ↦ Real.boseDistribution β a * (4 * Real.pi * q ^ 2 / ΩBZ)) (Set.Ioc 0 K) :=
      (continuous_const.mul ((continuous_const.mul (continuous_pow 2)).div_const ΩBZ)).continuousOn
        |>.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine hpoly.mono' (hmeas.norm.prod_swap).integral_prod_right'
      ((ae_restrict_mem measurableSet_Ioc).mono fun q _ ↦ ?_)
    have hcongr_int : (∫ ω in Set.Ioi a, ‖Function.uncurry F (ω, q)‖) =
        (4 * Real.pi * q ^ 2 / ΩBZ) *
          ∫ ω in Set.Ioi a, Real.boseDistribution β ω * fockSpectralFn (ωM q) ω η := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun ω hω ↦ ?_
      dsimp only [Function.uncurry, F]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.boseDistribution_pos hβ (ha.trans hω)).le
        (mul_nonneg (by positivity) (fockSpectralFn_pos (ωM q) ω hη).le))]; ring
    rw [Real.norm_of_nonneg (integral_nonneg fun ω ↦ norm_nonneg _), hcongr_int,
      mul_comm (Real.boseDistribution β a)]
    exact mul_le_mul_of_nonneg_left
      (integral_Ioi_bose_mul_fockSpectralFn_bounds (E := ωM q) ha hβ hη).2 (by positivity)

/-- Sharp $\eta \to 0^+$ limit of the Bose-weighted total Fock spectral integral above a positive
cutoff $a > 0$: provided $\omega^{\mathrm{M}}_q \neq a$ almost everywhere on $(0, K]$,
$\lim_{\eta \to 0^+} \int_a^\infty n_B^\beta(\omega) A^{\mathrm{FM}}(\omega)\, d\omega =
\int_0^K \frac{4\pi q^2\, dq}{\Omega_{\mathrm{BZ}}} \mathbf{1}_{a < \omega^{\mathrm{M}}_q}
n_B^\beta(\omega^{\mathrm{M}}_q)$. -/
theorem tendsto_integral_Ioi_bose_mul_fockTotalSpectral {K ΩBZ β a : ℝ}
    (hK : 0 ≤ K) (hΩ : 0 < ΩBZ) (hβ : 0 < β) (ha : 0 < a)
    {ωM : ℝ → ℝ} (hωM : ContinuousOn ωM (Set.Icc 0 K))
    (ha_ne : ∀ᵐ q ∂volume.restrict (Set.Ioc 0 K), ωM q ≠ a) :
    Tendsto
      (fun η : ℝ ↦ ∫ ω in Set.Ioi a, Real.boseDistribution β ω * fockTotalSpectral K ΩBZ ωM ω η)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ q in (0 : ℝ)..K, (4 * Real.pi * q ^ 2 / ΩBZ) *
        (Set.Ioi a).indicator (Real.boseDistribution β) (ωM q))) := by
  let G : ℝ → ℝ → ℝ := fun η q ↦ (4 * Real.pi * q ^ 2 / ΩBZ) *
    ∫ ω in Set.Ioi a, Real.boseDistribution β ω * fockSpectralFn (ωM q) ω η
  have hswap : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (∫ ω in Set.Ioi a, Real.boseDistribution β ω * fockTotalSpectral K ΩBZ ωM ω η) =
        ∫ q in (0 : ℝ)..K, G η q :=
    eventually_mem_nhdsWithin.mono fun η hη ↦ by
      have hleft :
          (∫ ω in Set.Ioi a, Real.boseDistribution β ω * fockTotalSpectral K ΩBZ ωM ω η) =
            ∫ ω in Set.Ioi a, ∫ q in Set.Ioc 0 K, Real.boseDistribution β ω *
              ((4 * Real.pi * q ^ 2 / ΩBZ) * fockSpectralFn (ωM q) ω η) :=
        setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ by
          simp only [fockTotalSpectral_apply, totalSpectralFn_apply, fockSpectralFn_apply,
            intervalIntegral.integral_of_le hK, integral_const_mul]
      rw [hleft, integral_integral_swap (integrable_uncurry_bose_fockTotal hΩ hβ ha hωM hη),
        intervalIntegral.integral_of_le hK]
      refine setIntegral_congr_fun measurableSet_Ioc fun q _ ↦ ?_
      dsimp only [G]; rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ by ring
  let bound : ℝ → ℝ := fun q ↦ (4 * Real.pi * q ^ 2 / ΩBZ) * Real.boseDistribution β a
  have hF_meas : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0),
      AEStronglyMeasurable (G η) (volume.restrict (Ι 0 K)) :=
    eventually_mem_nhdsWithin.mono fun η hη ↦ by
      rw [uIoc_of_le hK]
      refine (integrable_uncurry_bose_fockTotal hΩ hβ ha hωM hη).integral_prod_right.1.congr
        ((ae_restrict_mem measurableSet_Ioc).mono fun q _ ↦ ?_)
      dsimp only [Function.uncurry, G]; rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ by ring
  have h_bound : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ᵐ q : ℝ ∂volume, q ∈ Ι 0 K → ‖G η q‖ ≤ bound q :=
    eventually_mem_nhdsWithin.mono fun η hη ↦ ae_of_all _ fun q _ ↦ by
      have hbnd := integral_Ioi_bose_mul_fockSpectralFn_bounds (E := ωM q) ha hβ hη
      dsimp only [G, bound]; rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hbnd.1)]
      exact mul_le_mul_of_nonneg_left hbnd.2 (by positivity)
  have h_lim : ∀ᵐ q : ℝ ∂volume, q ∈ Ι 0 K →
      Tendsto (fun η : ℝ ↦ G η q) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((4 * Real.pi * q ^ 2 / ΩBZ) *
          (Set.Ioi a).indicator (Real.boseDistribution β) (ωM q))) := by
    rw [uIoc_of_le hK, ← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ha_ne] with q hq
    exact (tendsto_integral_Ioi_bose_mul_fockSpectralFn_indicator ha hq hβ).const_mul _
  exact (intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound
    (((continuous_const.mul (continuous_pow 2)).div_const ΩBZ).mul continuous_const
      |>.intervalIntegrable 0 K) h_lim).congr' (hswap.mono fun _ h ↦ h.symm)

/-- Specialization of `tendsto_integral_Ioi_bose_mul_fockTotalSpectral` to
`modelMagnonDispersion K` ($K > 0$). -/
theorem tendsto_integral_Ioi_bose_mul_fockTotalSpectral_model {K ΩBZ β a : ℝ}
    (hK : 0 < K) (hΩ : 0 < ΩBZ) (hβ : 0 < β) (ha : 0 < a) :
    Tendsto
      (fun η : ℝ ↦ ∫ ω in Set.Ioi a,
        Real.boseDistribution β ω * fockTotalSpectral K ΩBZ (modelMagnonDispersion K) ω η)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ q in (0 : ℝ)..K, (4 * Real.pi * q ^ 2 / ΩBZ) *
        (Set.Ioi a).indicator (Real.boseDistribution β) (modelMagnonDispersion K q))) := by
  have ha_ne : ∀ᵐ q ∂volume.restrict (Set.Ioc 0 K), modelMagnonDispersion K q ≠ a := by
    have hsub : (Set.Ioc 0 K ∩ {q : ℝ | modelMagnonDispersion K q = a}).Subsingleton :=
      fun q₁ hq₁ q₂ hq₂ ↦ (strictMonoOn_modelMagnonDispersion hK).injOn
        (Set.Ioc_subset_Icc_self hq₁.1) (Set.Ioc_subset_Icc_self hq₂.1) (hq₁.2.trans hq₂.2.symm)
    rw [ae_restrict_iff' measurableSet_Ioc, ae_iff,
      show {q : ℝ | ¬(q ∈ Set.Ioc 0 K → modelMagnonDispersion K q ≠ a)} =
        Set.Ioc 0 K ∩ {q : ℝ | modelMagnonDispersion K q = a} by ext q; simp; tauto]
    exact hsub.countable.measure_zero volume
  exact tendsto_integral_Ioi_bose_mul_fockTotalSpectral hK.le hΩ hβ ha
    (continuous_modelMagnonDispersion K).continuousOn ha_ne

/-- Cutoff removal $a \to 0^+$: the cutoff Brillouin-zone integral
$\int_0^K \frac{4\pi q^2\, dq}{\Omega_{\mathrm{BZ}}} \mathbf{1}_{a < \omega^{\mathrm{M}}_q}
n_B^\beta(\omega^{\mathrm{M}}_q)$ converges to `fockMagnonReduction K ΩBZ β ωM` as $a \to 0^+$.
-/
theorem tendsto_fockMagnonReduction_cutoff_at_zero {K : ℝ} (hK : 0 ≤ K) (ΩBZ β : ℝ)
    {ωM : ℝ → ℝ} (hωM : AEMeasurable ωM (volume.restrict (Set.Ioc 0 K)))
    (hωM_pos : ∀ᵐ q ∂volume.restrict (Set.Ioc 0 K), 0 < ωM q)
    (hint : IntervalIntegrable
      (fun q : ℝ ↦ (4 * Real.pi * q ^ 2 / ΩBZ) * Real.boseDistribution β (ωM q))
      volume 0 K) :
    Tendsto
      (fun a : ℝ ↦ ∫ q in (0 : ℝ)..K, (4 * Real.pi * q ^ 2 / ΩBZ) *
        (Set.Ioi a).indicator (Real.boseDistribution β) (ωM q))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (fockMagnonReduction K ΩBZ β ωM)) := by
  let F : ℝ → ℝ → ℝ := fun a q ↦
    (4 * Real.pi * q ^ 2 / ΩBZ) * (Set.Ioi a).indicator (Real.boseDistribution β) (ωM q)
  let bound : ℝ → ℝ := fun q ↦
    ‖(4 * Real.pi * q ^ 2 / ΩBZ) * Real.boseDistribution β (ωM q)‖
  have hF_meas : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0),
      AEStronglyMeasurable (F a) (volume.restrict (Ι 0 K)) :=
    Eventually.of_forall fun a ↦ by
      rw [uIoc_of_le hK]
      exact (((continuous_const.mul (continuous_pow 2)).div_const ΩBZ).aestronglyMeasurable.mul
        (((measurable_boseDistribution β).indicator measurableSet_Ioi).comp_aemeasurable
          hωM).aestronglyMeasurable)
  have h_bound : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ᵐ q : ℝ ∂volume, q ∈ Ι 0 K → ‖F a q‖ ≤ bound q :=
    eventually_mem_nhdsWithin.mono fun a _ ↦ by
      rw [uIoc_of_le hK, ← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hωM_pos] with q _
      dsimp only [F, bound]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      by_cases hmem : ωM q ∈ Set.Ioi a
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem, abs_zero]; exact abs_nonneg _
  have h_lim : ∀ᵐ q : ℝ ∂volume, q ∈ Ι 0 K →
      Tendsto (fun a : ℝ ↦ F a q) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((4 * Real.pi * q ^ 2 / ΩBZ) * Real.boseDistribution β (ωM q))) := by
    rw [uIoc_of_le hK, ← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hωM_pos] with q hq
    exact tendsto_const_nhds.congr'
      ((Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hq)).mono fun a ha_lt ↦ by
        dsimp only [F]; rw [Set.indicator_of_mem ha_lt])
  simpa only [fockMagnonReduction_apply] using
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      bound hF_meas h_bound hint.norm h_lim

/-- Specialization of `tendsto_fockMagnonReduction_cutoff_at_zero` to `modelMagnonDispersion K`
($K > 0$, $\Omega_{\mathrm{BZ}} \neq 0$, $\beta > 0$). -/
theorem tendsto_fockMagnonReduction_cutoff_at_zero_model {K ΩBZ β : ℝ}
    (hK : 0 < K) (hΩ : ΩBZ ≠ 0) (hβ : 0 < β) :
    Tendsto
      (fun a : ℝ ↦ ∫ q in (0 : ℝ)..K, (4 * Real.pi * q ^ 2 / ΩBZ) *
        (Set.Ioi a).indicator (Real.boseDistribution β) (modelMagnonDispersion K q))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (fockMagnonReduction K ΩBZ β (modelMagnonDispersion K))) :=
  tendsto_fockMagnonReduction_cutoff_at_zero hK.le ΩBZ β
    (continuous_modelMagnonDispersion K).measurable.aemeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hq ↦ modelMagnonDispersion_pos_Ioc hK hq)
    (intervalIntegrable_fockMagnonReduction_model hK hΩ hβ)

/-! ### 2. Spin Magnetization, Zero-Temperature Limit, and Line-670 Normalization -/

/-- Fock spin magnetization per unit cell volume $m(\beta) = \frac{g \mu_B}{V_u}
\left(\frac{1}{2} - \Delta n(\beta)\right)$ (Sec. IV.B line 670 and Fig. 6). -/
noncomputable def fockSpinMagnetization (g μB Vu K ΩBZ β : ℝ) (ωM : ℝ → ℝ) : ℝ :=
  (g * μB / Vu) * (0.5 - fockMagnonReduction K ΩBZ β ωM)

theorem fockSpinMagnetization_def (g μB Vu K ΩBZ β : ℝ) (ωM : ℝ → ℝ) :
    fockSpinMagnetization g μB Vu K ΩBZ β ωM =
      (g * μB / Vu) * (0.5 - fockMagnonReduction K ΩBZ β ωM) := (rfl)

@[simp]
theorem fockSpinMagnetization_apply (g μB Vu K ΩBZ β : ℝ) (ωM : ℝ → ℝ) :
    fockSpinMagnetization g μB Vu K ΩBZ β ωM =
      (g * μB / Vu) * (0.5 - fockMagnonReduction K ΩBZ β ωM) := (rfl)

/-- Zero-temperature limit $\lim_{\beta \to +\infty} \Delta n(\beta) = 0$ of the Fock thermal
magnon reduction integral. -/
theorem tendsto_fockMagnonReduction_atTop {K : ℝ} (hK : 0 ≤ K) (ΩBZ : ℝ)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) {ωM : ℝ → ℝ}
    (hωM : AEMeasurable ωM (volume.restrict (Set.Ioc 0 K)))
    (hωM_pos : ∀ᵐ q ∂volume.restrict (Set.Ioc 0 K), 0 < ωM q)
    (hint : IntervalIntegrable
      (fun q : ℝ ↦ (4 * Real.pi * q ^ 2 / ΩBZ) * Real.boseDistribution β₀ (ωM q))
      volume 0 K) :
    Tendsto (fun β : ℝ ↦ fockMagnonReduction K ΩBZ β ωM) atTop (nhds 0) := by
  let F : ℝ → ℝ → ℝ := fun β q ↦ (4 * Real.pi * q ^ 2 / ΩBZ) * Real.boseDistribution β (ωM q)
  let bound : ℝ → ℝ := fun q ↦ ‖(4 * Real.pi * q ^ 2 / ΩBZ) * Real.boseDistribution β₀ (ωM q)‖
  have hF_meas : ∀ᶠ β : ℝ in atTop, AEStronglyMeasurable (F β) (volume.restrict (Ι 0 K)) :=
    Eventually.of_forall fun β ↦ by
      rw [uIoc_of_le hK]
      exact (((continuous_const.mul (continuous_pow 2)).div_const ΩBZ).aestronglyMeasurable.mul
        ((measurable_boseDistribution β).comp_aemeasurable hωM).aestronglyMeasurable)
  have h_bound : ∀ᶠ β : ℝ in atTop, ∀ᵐ q : ℝ ∂volume, q ∈ Ι 0 K → ‖F β q‖ ≤ bound q :=
    eventually_atTop.mpr ⟨β₀, fun β hβ ↦ by
      rw [uIoc_of_le hK, ← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hωM_pos] with q hq
      dsimp only [F, bound]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.boseDistribution_pos (lt_of_lt_of_le hβ₀ hβ) hq),
        abs_of_pos (Real.boseDistribution_pos hβ₀ hq)]
      exact mul_le_mul_of_nonneg_left (boseDistribution_le_of_le_beta hβ₀ hβ hq) (abs_nonneg _)⟩
  have h_lim : ∀ᵐ q : ℝ ∂volume, q ∈ Ι 0 K → Tendsto (fun β : ℝ ↦ F β q) atTop (nhds 0) := by
    rw [uIoc_of_le hK, ← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hωM_pos] with q hq
    simpa only [mul_zero] using
      (Real.tendsto_boseDistribution_atTop hq).const_mul (4 * Real.pi * q ^ 2 / ΩBZ)
  simpa only [fockMagnonReduction_apply, intervalIntegral.integral_zero] using
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      bound hF_meas h_bound hint.norm h_lim

/-- Zero-temperature limit $\lim_{\beta \to +\infty} m(\beta) = 0.5\, g \mu_B / V_u$ of the Fock
spin magnetization. -/
theorem tendsto_fockSpinMagnetization_zero_temp {g μB Vu K ΩBZ β₀ : ℝ}
    (hK : 0 ≤ K) (hβ₀ : 0 < β₀) {ωM : ℝ → ℝ}
    (hωM : AEMeasurable ωM (volume.restrict (Set.Ioc 0 K)))
    (hωM_pos : ∀ᵐ q ∂volume.restrict (Set.Ioc 0 K), 0 < ωM q)
    (hint : IntervalIntegrable
      (fun q : ℝ ↦ (4 * Real.pi * q ^ 2 / ΩBZ) * Real.boseDistribution β₀ (ωM q))
      volume 0 K) :
    Tendsto (fun β : ℝ ↦ fockSpinMagnetization g μB Vu K ΩBZ β ωM)
      atTop (nhds (0.5 * g * μB / Vu)) := by
  rw [show (0.5 * g * μB / Vu) = (g * μB / Vu) * (0.5 - 0) by ring]
  exact ((tendsto_const_nhds.sub
    (tendsto_fockMagnonReduction_atTop hK ΩBZ hβ₀ hωM hωM_pos hint)).const_mul
      (g * μB / Vu)).congr fun β ↦ (fockSpinMagnetization_apply g μB Vu K ΩBZ β ωM).symm

/-- Zero-temperature limit $\lim_{T \to 0^+} m(T) = 0.5\, g\mu_B / V_u$ for
`modelMagnonDispersion K`. -/
theorem tendsto_fockSpinMagnetization_temp_zero {g μB Vu K ΩBZ kB : ℝ}
    (hK : 0 < K) (hΩ : ΩBZ ≠ 0) (hkB : 0 < kB) :
    Tendsto
      (fun T : ℝ ↦
        fockSpinMagnetization g μB Vu K ΩBZ (1 / (kB * T)) (modelMagnonDispersion K))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (0.5 * g * μB / Vu)) :=
  (tendsto_fockSpinMagnetization_zero_temp hK.le one_pos
    (continuous_modelMagnonDispersion K).measurable.aemeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hq ↦ modelMagnonDispersion_pos_Ioc hK hq)
    (intervalIntegrable_fockMagnonReduction_model hK hΩ one_pos)).comp
      ((Tendsto.const_mul_atTop (inv_pos.mpr hkB) tendsto_inv_nhdsGT_zero).congr fun _ ↦ by ring)

/-- **Sec. IV.B line 670 normalization note**:
1. With $m_0 = 0.5\, g\mu_B / V_u$, the Fig. 6 ordinate $m_0 / (g\mu_B V_u^{-1})$ equals $0.5$,
   whereas the prose value $0.5\, g\mu_B$ yields $0.5\, V_u \neq 0.5$ whenever $V_u \neq 1$.
2. For $K = \pi / 7$ and $\Omega_{\mathrm{BZ}} = \frac{4\pi}{3} K^3$, the model unit-cell volume
   $V_u = (2\pi)^3 / \Omega_{\mathrm{BZ}} = 6 \cdot 7^3 / \pi \neq 1$.
3. Dividing $\Delta n$ by $V_u (g\mu_B)$ disagrees with $(g\mu_B)\Delta n / V_u$ whenever
   $(g\mu_B)^2 \neq 1$ (and $\Delta n \neq 0$), agreeing numerically only when $g\mu_B = 1$. -/
theorem errata_line670_normalization_mismatch (g μB Vu Δn : ℝ)
    (hg : g ≠ 0) (hμ : μB ≠ 0) (hVu : Vu ≠ 0) :
    (0.5 * g * μB / Vu) / (g * μB * Vu⁻¹) = 0.5 ∧
      (0.5 * g * μB) / (g * μB * Vu⁻¹) = 0.5 * Vu ∧
      (Vu ≠ 1 → (0.5 * g * μB) / (g * μB * Vu⁻¹) ≠ 0.5) ∧
      (let K : ℝ := Real.pi / 7
       let ΩBZ : ℝ := 4 * Real.pi / 3 * K ^ 3
       let VuModel : ℝ := (2 * Real.pi) ^ 3 / ΩBZ
       VuModel = 6 * 7 ^ 3 / Real.pi ∧ VuModel ≠ 1 ∧
         sphereRadiusOfBZVolume ΩBZ = K) ∧
      (Δn ≠ 0 → (g * μB) ^ 2 ≠ 1 →
        Δn / (Vu * (g * μB)) ≠ (g * μB) * Δn / Vu) ∧
      Δn / (Vu * ((2 : ℝ) * (1 / 2))) = ((2 : ℝ) * (1 / 2)) * Δn / Vu := by
  refine ⟨by field_simp [hg, hμ, hVu], by field_simp [hg, hμ, hVu], ?_, ?_, ?_, by norm_num⟩
  · intro hVu1 hbad
    have hnorm : (0.5 * g * μB) / (g * μB * Vu⁻¹) = 0.5 * Vu := by field_simp [hg, hμ, hVu]
    rw [hnorm] at hbad; exact hVu1 (by linarith)
  · dsimp only
    refine ⟨by field_simp [Real.pi_ne_zero]; ring, ?_, ?_⟩
    · have heq : (2 * Real.pi) ^ 3 / (4 * Real.pi / 3 * (Real.pi / 7) ^ 3) =
          2058 / Real.pi := by field_simp [Real.pi_ne_zero]; ring
      have hgt : 1 < 2058 / Real.pi := by rw [one_lt_div Real.pi_pos]; linarith [Real.pi_lt_four]
      exact (heq ▸ hgt).ne'
    · rw [sphereRadiusOfBZVolume_apply,
        show 3 * (4 * Real.pi / 3 * (Real.pi / 7) ^ 3) / (4 * Real.pi) =
          (Real.pi / 7) ^ 3 by field_simp [Real.pi_ne_zero],
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ Real.pi / 7)]; norm_num
  · intro hΔ hgm heq; apply hgm
    have heq' := congrArg (· * (Vu * (g * μB))) heq
    field_simp [hVu, mul_ne_zero hg hμ] at heq'; linear_combination -heq'

/-! ### 3. Existence and Uniqueness of the Fock Curie Temperature $T_c$ -/

/-- Strict monotonicity of `fockMagnonReduction K ΩBZ (1 / (kB * T)) (modelMagnonDispersion K)`
with respect to temperature $T \in (0, \infty)$ ($K > 0, \Omega_{\mathrm{BZ}} > 0, k_B > 0$). -/
theorem strictMonoOn_fockMagnonReduction_temp {K ΩBZ kB : ℝ}
    (hK : 0 < K) (hΩ : 0 < ΩBZ) (hkB : 0 < kB) :
    StrictMonoOn
      (fun T : ℝ ↦ fockMagnonReduction K ΩBZ (1 / (kB * T)) (modelMagnonDispersion K))
      (Set.Ioi 0) := by
  intro T₁ (hT₁pos : 0 < T₁) T₂ (hT₂pos : 0 < T₂) hlt
  have hβ₁ : 0 < 1 / (kB * T₁) := by positivity
  have hβ₂ : 0 < 1 / (kB * T₂) := by positivity
  have hi₁ := intervalIntegrable_fockMagnonReduction_model hK hΩ.ne' hβ₁
  have hi₂ := intervalIntegrable_fockMagnonReduction_model hK hΩ.ne' hβ₂
  dsimp only
  rw [fockMagnonReduction_apply, fockMagnonReduction_apply, ← sub_pos,
    ← intervalIntegral.integral_sub hi₂ hi₁]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hi₂.sub hi₁) (fun q hq ↦ ?_) hK
  have hb_lt := boseDistribution_lt_of_lt_beta hβ₂
    (one_div_lt_one_div_of_lt (mul_pos hkB hT₁pos) (mul_lt_mul_of_pos_left hlt hkB))
    (modelMagnonDispersion_pos_of_mem_Ioo hK hq)
  have hpos : 0 < 4 * Real.pi * q ^ 2 / ΩBZ := by have := hq.1; positivity
  nlinarith

/-- Continuity of `fockMagnonReduction K ΩBZ (1 / (kB * T)) (modelMagnonDispersion K)` in
temperature $T \in (0, \infty)$ ($K > 0, \Omega_{\mathrm{BZ}} > 0, k_B > 0$). -/
theorem continuousOn_fockMagnonReduction_temp {K ΩBZ kB : ℝ}
    (hK : 0 < K) (hΩ : 0 < ΩBZ) (hkB : 0 < kB) :
    ContinuousOn
      (fun T : ℝ ↦ fockMagnonReduction K ΩBZ (1 / (kB * T)) (modelMagnonDispersion K))
      (Set.Ioi 0) := by
  refine continuousOn_of_forall_continuousAt fun T₀ (hT₀_pos : 0 < T₀) ↦ ?_
  let F : ℝ → ℝ → ℝ := fun T q ↦
    (4 * Real.pi * q ^ 2 / ΩBZ) * Real.boseDistribution (1 / (kB * T)) (modelMagnonDispersion K q)
  let bound : ℝ → ℝ := fun _ ↦ 80 * Real.pi * K ^ 2 * kB * T₀ / ΩBZ
  have hF_meas : ∀ᶠ T : ℝ in nhds T₀, AEStronglyMeasurable (F T) (volume.restrict (Ι 0 K)) :=
    Eventually.of_forall fun T ↦ by
      rw [uIoc_of_le hK.le]
      exact (((continuous_const.mul (continuous_pow 2)).div_const ΩBZ).measurable.mul
        ((measurable_boseDistribution (1 / (kB * T))).comp
          (continuous_modelMagnonDispersion K).measurable)).aestronglyMeasurable
  have h_bound : ∀ᶠ T : ℝ in nhds T₀, ∀ᵐ q : ℝ ∂volume, q ∈ Ι 0 K → ‖F T q‖ ≤ bound q :=
    eventually_of_mem
      (Ioo_mem_nhds (by linarith : T₀ / 2 < T₀) (by linarith : T₀ < 2 * T₀)) fun T hT ↦ by
      have hTpos : 0 < T := by linarith [hT.1]
      rw [uIoc_of_le hK.le]
      refine ae_of_all _ fun q hq ↦
        (norm_fockMagnonReduction_integrand_model_le hK hΩ.ne' (by positivity) hq).trans ?_
      have heq : 40 * Real.pi * K ^ 2 / (1 / (kB * T) * ΩBZ) =
          40 * Real.pi * K ^ 2 * kB * T / ΩBZ := by field_simp [hkB.ne', hTpos.ne', hΩ.ne']
      rw [abs_of_pos hΩ, heq]; dsimp only [bound]
      exact div_le_div_of_nonneg_right
        (by nlinarith [hT.2, show 0 ≤ 40 * Real.pi * K ^ 2 * kB by positivity]) hΩ.le
  have h_lim : ∀ᵐ q : ℝ ∂volume, q ∈ Ι 0 K →
      Tendsto (fun T : ℝ ↦ F T q) (nhds T₀) (nhds (F T₀ q)) := by
    rw [uIoc_of_le hK.le]
    refine ae_of_all _ fun q hq ↦ ?_
    have hω_pos : 0 < modelMagnonDispersion K q := modelMagnonDispersion_pos_Ioc hK hq
    have harg : ContinuousAt (fun T : ℝ ↦ (1 / (kB * T)) * modelMagnonDispersion K q) T₀ :=
      ((continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (mul_ne_zero hkB.ne' hT₀_pos.ne'))).mul continuousAt_const
    have hb_cont : ContinuousAt
        (fun T : ℝ ↦ Real.boseDistribution (1 / (kB * T)) (modelMagnonDispersion K q)) T₀ := by
      simp_rw [Real.boseDistribution_apply]
      exact ((Real.continuous_exp.continuousAt.comp harg).sub continuousAt_const).inv₀
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
    exact hb_cont.tendsto.const_mul (4 * Real.pi * q ^ 2 / ΩBZ)
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    bound hF_meas h_bound intervalIntegrable_const h_lim

/-- Low-temperature limit $\lim_{T \to 0^+} \Delta n(T) = 0$ for `modelMagnonDispersion K`. -/
theorem tendsto_fockMagnonReduction_temp_zero {K ΩBZ kB : ℝ}
    (hK : 0 < K) (hΩ : 0 < ΩBZ) (hkB : 0 < kB) :
    Tendsto
      (fun T : ℝ ↦ fockMagnonReduction K ΩBZ (1 / (kB * T)) (modelMagnonDispersion K))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  (tendsto_fockMagnonReduction_atTop hK.le ΩBZ one_pos
    (continuous_modelMagnonDispersion K).measurable.aemeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hq ↦ modelMagnonDispersion_pos_Ioc hK hq)
    (intervalIntegrable_fockMagnonReduction_model hK hΩ.ne' one_pos)).comp
      ((Tendsto.const_mul_atTop (inv_pos.mpr hkB) tendsto_inv_nhdsGT_zero).congr fun _ ↦ by ring)

/-- High-temperature divergence $\lim_{T \to +\infty} \Delta n(T) = +\infty$ for
`modelMagnonDispersion K`. -/
theorem tendsto_fockMagnonReduction_temp_atTop {K ΩBZ kB : ℝ}
    (hK : 0 < K) (hΩ : 0 < ΩBZ) (hkB : 0 < kB) :
    Tendsto
      (fun T : ℝ ↦ fockMagnonReduction K ΩBZ (1 / (kB * T)) (modelMagnonDispersion K))
      atTop atTop := by
  let c : ℝ := 4 * Real.pi * K ^ 3 / (3 * ΩBZ)
  have hconst_int : ∫ q in (0 : ℝ)..K, (4 * Real.pi * q ^ 2 / ΩBZ) = c := by
    rw [show (fun q : ℝ ↦ 4 * Real.pi * q ^ 2 / ΩBZ) =
        fun q ↦ (4 * Real.pi / ΩBZ) * q ^ 2 by ext q; ring,
      intervalIntegral.integral_const_mul, integral_pow]; dsimp only [c]; ring
  have hlb : ∀ᶠ T : ℝ in atTop,
      c * Real.boseDistribution (1 / (kB * T)) 0.1 ≤
        fockMagnonReduction K ΩBZ (1 / (kB * T)) (modelMagnonDispersion K) :=
    eventually_atTop.mpr ⟨1, fun T hT ↦ by
      have hTpos : 0 < T := by linarith
      have hβpos : 0 < 1 / (kB * T) := by positivity
      calc c * Real.boseDistribution (1 / (kB * T)) 0.1
          = ∫ q in (0 : ℝ)..K,
              (4 * Real.pi * q ^ 2 / ΩBZ) * Real.boseDistribution (1 / (kB * T)) 0.1 := by
            rw [intervalIntegral.integral_mul_const, hconst_int]
        _ ≤ fockMagnonReduction K ΩBZ (1 / (kB * T)) (modelMagnonDispersion K) := by
            rw [fockMagnonReduction_apply]
            refine intervalIntegral.integral_mono_on hK.le
              ((((continuous_const.mul (continuous_pow 2)).div_const ΩBZ).mul
                continuous_const).intervalIntegrable 0 K)
              (intervalIntegrable_fockMagnonReduction_model hK hΩ.ne' hβpos) fun q hq ↦ ?_
            rcases eq_or_lt_of_le hq.1 with rfl | hq_pos
            · simp
            · exact mul_le_mul_of_nonneg_left ((Real.strictAntiOn_boseDistribution hβpos).antitoneOn
                (modelMagnonDispersion_pos_Ioc hK ⟨hq_pos, hq.2⟩) (by norm_num)
                (modelMagnonDispersion_le K q)) (by positivity)⟩
  have harg : Tendsto (fun T : ℝ ↦ 1 / (kB * T) * 0.1) atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.const_mul (0.1 / kB)).congr fun T ↦ by ring
  have hexp0 : Tendsto (fun T : ℝ ↦ Real.exp (1 / (kB * T) * 0.1) - 1) atTop (nhds 0) := by
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp harg).sub_const 1
  have hexp_gt : Tendsto (fun T : ℝ ↦ Real.exp ((1 / (kB * T)) * 0.1) - 1)
      atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hexp0, eventually_atTop.mpr ⟨1, fun T hT ↦
      Set.mem_Ioi.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))⟩⟩
  have hdiv : Tendsto (fun T : ℝ ↦ c * Real.boseDistribution (1 / (kB * T)) 0.1) atTop atTop := by
    simp_rw [Real.boseDistribution_apply]
    exact Tendsto.const_mul_atTop (by positivity : 0 < c) (tendsto_inv_nhdsGT_zero.comp hexp_gt)
  exact tendsto_atTop_mono' atTop hlb hdiv

/-- Existence and uniqueness of the Fock Curie temperature $T_c > 0$ (Fig. 6): for $K > 0$,
$\Omega_{\mathrm{BZ}} > 0$, $k_B > 0$, there exists a unique $T_c > 0$ where
`fockMagnonReduction K ΩBZ (1 / (kB * Tc)) (modelMagnonDispersion K) = 0.5`. -/
theorem existsUnique_fockCurieTemp {K ΩBZ kB : ℝ}
    (hK : 0 < K) (hΩ : 0 < ΩBZ) (hkB : 0 < kB) :
    ∃! Tc : ℝ, 0 < Tc ∧
      fockMagnonReduction K ΩBZ (1 / (kB * Tc)) (modelMagnonDispersion K) = 0.5 := by
  obtain ⟨T₁, hT₁_lt, (hT₁_pos : 0 < T₁)⟩ :=
    (((tendsto_fockMagnonReduction_temp_zero hK hΩ hkB).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 0.5))).and eventually_mem_nhdsWithin).exists
  obtain ⟨T₂_raw, hT₂_raw⟩ := eventually_atTop.mp
    ((tendsto_fockMagnonReduction_temp_atTop hK hΩ hkB) (Ioi_mem_atTop 0.5))
  let T₂ : ℝ := max T₁ T₂_raw + 1
  obtain ⟨Tc, hTc_mem, hTc_eq⟩ := intermediate_value_Icc
    (by dsimp [T₂]; linarith [le_max_left T₁ T₂_raw] : T₁ ≤ T₂)
    ((continuousOn_fockMagnonReduction_temp hK hΩ hkB).mono fun _ hT ↦ lt_of_lt_of_le hT₁_pos hT.1)
    ⟨hT₁_lt.le, (hT₂_raw T₂ (by dsimp [T₂]; linarith [le_max_right T₁ T₂_raw])).le⟩
  refine ⟨Tc, ⟨lt_of_lt_of_le hT₁_pos hTc_mem.1, hTc_eq⟩, fun T' ⟨hT'_pos, hT'_eq⟩ ↦ ?_⟩
  have hmono := strictMonoOn_fockMagnonReduction_temp hK hΩ hkB
  rcases lt_trichotomy T' Tc with h1 | rfl | h2
  · exact absurd (hT'_eq.trans hTc_eq.symm) (hmono hT'_pos (lt_of_lt_of_le hT₁_pos hTc_mem.1) h1).ne
  · rfl
  · exact absurd (hTc_eq.trans hT'_eq.symm) (hmono (lt_of_lt_of_le hT₁_pos hTc_mem.1) hT'_pos h2).ne

/-- Sign change of `fockSpinMagnetization` across the Fock Curie temperature $T_c$: $m(T_c) = 0$,
$m(T) > 0$ for $0 < T < T_c$, and $m(T) < 0$ for $T > T_c$ (Fig. 6). -/
theorem fockSpinMagnetization_sign_of_curieTemp {g μB Vu K ΩBZ kB Tc : ℝ}
    (hg : 0 < g) (hμ : 0 < μB) (hVu : 0 < Vu)
    (hK : 0 < K) (hΩ : 0 < ΩBZ) (hkB : 0 < kB) (hTc_pos : 0 < Tc)
    (hTc : fockMagnonReduction K ΩBZ (1 / (kB * Tc)) (modelMagnonDispersion K) = 0.5) :
    fockSpinMagnetization g μB Vu K ΩBZ (1 / (kB * Tc)) (modelMagnonDispersion K) = 0 ∧
      (∀ T : ℝ, 0 < T → T < Tc →
        0 < fockSpinMagnetization g μB Vu K ΩBZ (1 / (kB * T)) (modelMagnonDispersion K)) ∧
      (∀ T : ℝ, Tc < T →
        fockSpinMagnetization g μB Vu K ΩBZ (1 / (kB * T)) (modelMagnonDispersion K) < 0) := by
  have hpref : 0 < g * μB / Vu := by positivity
  have hmono := strictMonoOn_fockMagnonReduction_temp hK hΩ hkB
  refine ⟨by rw [fockSpinMagnetization_apply, hTc, sub_self, mul_zero],
    fun T hT hlt ↦ ?_, fun T hgt ↦ ?_⟩
  · rw [fockSpinMagnetization_apply, ← hTc]
    exact mul_pos hpref (sub_pos.mpr (hmono hT hTc_pos hlt))
  · rw [fockSpinMagnetization_apply, ← hTc]
    exact mul_neg_of_pos_of_neg hpref (sub_neg.mpr (hmono hTc_pos (hTc_pos.trans hgt) hgt))

/-! ### 4. Exact Parabolic Bloch Integral and Low-Temperature $T^{3/2}$ Scaling Law -/

/-- Integrability of the parabolic 3D Bloch Bose integral
$q \mapsto \frac{4\pi q^2}{\Omega_{\mathrm{BZ}}} n_B^\beta(D q^2)$ on $(0, \infty)$ for
$\Omega_{\mathrm{BZ}} > 0, D > 0, \beta > 0$. -/
theorem integrableOn_bloch_parabolic {ΩBZ D β : ℝ}
    (hΩ : 0 < ΩBZ) (hD : 0 < D) (hβ : 0 < β) :
    IntegrableOn
      (fun q : ℝ ↦ (4 * Real.pi * q ^ 2 / ΩBZ) * Real.boseDistribution β (D * q ^ 2))
      (Set.Ioi 0) := by
  have hf_meas : AEStronglyMeasurable
      (fun q : ℝ ↦ (4 * Real.pi * q ^ 2 / ΩBZ) * Real.boseDistribution β (D * q ^ 2))
      (volume.restrict (Set.Ioi 0)) :=
    (((continuous_const.mul (continuous_pow 2)).div_const ΩBZ).measurable.mul
      ((measurable_boseDistribution β).comp
        (measurable_const.mul (measurable_id.pow_const 2)))).aestronglyMeasurable
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  constructor
  · refine (integrableOn_const (C := 4 * Real.pi / (ΩBZ * β * D))
        (hs := measure_Ioc_lt_top.ne)).mono'
      (hf_meas.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl))
      ((ae_restrict_mem measurableSet_Ioc).mono fun q hq ↦ ?_)
    have hq_pos : 0 < q := hq.1
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (Real.boseDistribution_pos hβ (by positivity : 0 < D * q ^ 2)).le)]
    calc (4 * Real.pi * q ^ 2 / ΩBZ) * Real.boseDistribution β (D * q ^ 2)
        ≤ (4 * Real.pi * q ^ 2 / ΩBZ) * (β * (D * q ^ 2))⁻¹ :=
          mul_le_mul_of_nonneg_left (Real.boseDistribution_le_inv_mul hβ (by positivity))
            (by positivity)
      _ = 4 * Real.pi / (ΩBZ * β * D) := by field_simp [hq.1.ne', hΩ.ne', hβ.ne', hD.ne']
  · let c : ℝ := 1 - Real.exp (-(β * D))
    have hc_pos : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [mul_pos hβ hD]))
    refine (IntegrableOn.mono_set (Integrable.const_mul (integrableOn_rpow_mul_exp_neg_mul_sq
      (mul_pos hβ hD) (by norm_num : (-1 : ℝ) < 2)) (4 * Real.pi / (ΩBZ * c)))
      (Set.Ioi_subset_Ioi zero_le_one)).mono'
      (hf_meas.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi zero_le_one) le_rfl))
      ((ae_restrict_mem measurableSet_Ioi).mono fun q (hq1 : 1 < q) ↦ ?_)
    have hu_ge : β * D ≤ β * (D * q ^ 2) := by
      have h1 : 1 ≤ q ^ 2 := by nlinarith
      nlinarith [mul_pos hβ hD]
    have hexp_pos : 0 < Real.exp (β * (D * q ^ 2)) := Real.exp_pos _
    have hden_ge : c * Real.exp (β * (D * q ^ 2)) ≤ Real.exp (β * (D * q ^ 2)) - 1 :=
      (mul_le_mul_of_nonneg_right (sub_le_sub_left
        (Real.exp_le_exp.mpr (neg_le_neg hu_ge)) 1) hexp_pos.le).trans_eq (by
          rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero])
    have hb_le : Real.boseDistribution β (D * q ^ 2) ≤ c⁻¹ * Real.exp (-(β * D) * q ^ 2) := by
      rw [Real.boseDistribution_apply, show -(β * D) * q ^ 2 = -(β * (D * q ^ 2)) by ring,
        Real.exp_neg]
      exact (inv_anti₀ (mul_pos hc_pos hexp_pos) hden_ge).trans_eq (by rw [mul_inv, mul_comm])
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (Real.boseDistribution_pos hβ (by positivity : 0 < D * q ^ 2)).le), Real.rpow_two]
    exact (mul_le_mul_of_nonneg_left hb_le (by positivity)).trans_eq
      (by simp only [div_eq_mul_inv, mul_inv]; ring)

private lemma integral_Ioi_bloch_gaussian_term (ΩBZ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ q in Set.Ioi (0 : ℝ), (4 * Real.pi * q ^ 2 / ΩBZ) * Real.exp (-r * q ^ 2) =
      (Real.pi / r) ^ ((3 : ℝ) / 2) / ΩBZ := by
  let g : ℝ → ℝ := fun y ↦ y ^ ((1 : ℝ) / 2) * Real.exp (-(r * y))
  have hcomp := MeasureTheory.integral_comp_rpow_Ioi_of_pos (g := g) zero_lt_two
  have hcongr :
      ∫ q in Set.Ioi (0 : ℝ), (4 * Real.pi * q ^ 2 / ΩBZ) * Real.exp (-r * q ^ 2) =
        (2 * Real.pi / ΩBZ) *
          ∫ q in Set.Ioi (0 : ℝ), (2 * q ^ ((2 : ℝ) - 1)) • g (q ^ (2 : ℝ)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun q (hq_pos : 0 < q) ↦ ?_
    dsimp only [g]
    have hq_sq_half : (q ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = q := by
      rw [← Real.rpow_mul hq_pos.le, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    rw [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hq_sq_half, Real.rpow_two,
      show -(r * q ^ 2) = -r * q ^ 2 by ring]; ring
  have hgamma_int : ∫ y in Set.Ioi (0 : ℝ), g y =
      (1 / r) ^ ((3 : ℝ) / 2) * Real.Gamma ((3 : ℝ) / 2) := by
    simpa [g, show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num] using
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 3 / 2) hr
  have hgamma_val : Real.Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * Real.pi ^ ((1 : ℝ) / 2) := by
    rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  have hpi32 : Real.pi * Real.pi ^ ((1 : ℝ) / 2) = Real.pi ^ ((3 : ℝ) / 2) := by
    nth_rw 1 [← Real.rpow_one Real.pi]
    rw [← Real.rpow_add Real.pi_pos]; norm_num
  rw [hcongr, hcomp, hgamma_int, hgamma_val,
    show (2 * Real.pi / ΩBZ) * ((1 / r) ^ ((3 : ℝ) / 2) * ((1 / 2) * Real.pi ^ ((1 : ℝ) / 2))) =
      ((Real.pi * Real.pi ^ ((1 : ℝ) / 2)) * (1 / r) ^ ((3 : ℝ) / 2)) / ΩBZ by ring,
    hpi32, Real.div_rpow Real.pi_pos.le hr.le, one_div, Real.inv_rpow hr.le]; ring

/-- Exact parabolic 3D Bloch integral in terms of $\Gamma(3/2)\zeta(3/2)$ (Sec. IV.B):
$\int_0^\infty \frac{4\pi q^2\, dq}{\Omega_{\mathrm{BZ}}}\, n_B^\beta(D q^2) =
\frac{(\pi / (\beta D))^{3/2}}{\Omega_{\mathrm{BZ}}}\, \mathrm{Re}\,\zeta(3/2)$. -/
theorem bloch_parabolic_integral_eq {ΩBZ D β : ℝ}
    (hΩ : 0 < ΩBZ) (hD : 0 < D) (hβ : 0 < β) :
    ∫ q in Set.Ioi (0 : ℝ),
        (4 * Real.pi * q ^ 2 / ΩBZ) * Real.boseDistribution β (D * q ^ 2) =
      ((Real.pi / (β * D)) ^ ((3 : ℝ) / 2) / ΩBZ) *
        (riemannZeta ((3 : ℝ) / 2 : ℂ)).re := by
  let F : ℕ → ℝ → ℝ := fun n q ↦
    (4 * Real.pi * q ^ 2 / ΩBZ) * Real.exp (-((n + 1 : ℝ) * (β * D)) * q ^ 2)
  let C : ℝ := (Real.pi / (β * D)) ^ ((3 : ℝ) / 2) / ΩBZ
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioi 0)) := fun n ↦
    IntegrableOn.congr_fun (Integrable.const_mul (integrableOn_rpow_mul_exp_neg_mul_sq
      (by positivity : 0 < (n + 1 : ℝ) * (β * D)) (by norm_num : (-1 : ℝ) < 2))
      (4 * Real.pi / ΩBZ))
      (fun q _ ↦ by dsimp only [F]; rw [Real.rpow_two]; ring) measurableSet_Ioi
  have hF_eval : ∀ n : ℕ, ∫ q in Set.Ioi (0 : ℝ), F n q =
      C * (1 / (n + 1 : ℝ) ^ ((3 : ℝ) / 2)) := fun n ↦ by
    have hr : 0 < (n + 1 : ℝ) * (β * D) := by positivity
    rw [integral_Ioi_bloch_gaussian_term ΩBZ hr]; dsimp only [C]
    rw [Real.div_rpow Real.pi_pos.le hr.le, Real.div_rpow Real.pi_pos.le (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]; ring
  have hF_norm : ∀ n : ℕ, ∫ q in Set.Ioi (0 : ℝ), ‖F n q‖ =
      C * (1 / (n + 1 : ℝ) ^ ((3 : ℝ) / 2)) := fun n ↦ by
    rw [← hF_eval n]
    exact setIntegral_congr_fun measurableSet_Ioi fun q _ ↦
      Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
  have hsum_rpow : Summable fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ ((3 : ℝ) / 2) :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < (3 : ℝ) / 2))).congr
      fun n ↦ by push_cast; rfl
  have htsum_eq := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int
    (by simp_rw [hF_norm]; exact hsum_rpow.mul_left C)
  have hpointwise : EqOn (fun q : ℝ ↦ ∑' n : ℕ, F n q)
      (fun q : ℝ ↦ (4 * Real.pi * q ^ 2 / ΩBZ) * Real.boseDistribution β (D * q ^ 2))
      (Set.Ioi 0) := fun q (hq_pos : 0 < q) ↦ by
    have hu_pos : 0 < β * (D * q ^ 2) := by positivity
    have hgeom := (hasSum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu_pos))).mul_left (Real.exp (-(β * (D * q ^ 2))))
    have hb_eq : Real.exp (-(β * (D * q ^ 2))) * (1 - Real.exp (-(β * (D * q ^ 2))))⁻¹ =
        Real.boseDistribution β (D * q ^ 2) := by
      rw [Real.boseDistribution_apply, Real.exp_neg]
      field_simp [(Real.exp_pos _).ne',
        show 1 - (Real.exp (β * (D * q ^ 2)))⁻¹ ≠ 0 by
          linarith [inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr hu_pos)],
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu_pos)).ne']
    rw [hb_eq] at hgeom
    have hterm : ∀ n : ℕ, Real.exp (-(β * (D * q ^ 2))) *
        (Real.exp (-(β * (D * q ^ 2)))) ^ n = Real.exp (-((n + 1 : ℝ) * (β * D)) * q ^ 2) :=
      fun n ↦ by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    dsimp only [F]; rw [tsum_mul_left]; congr 1; simp_rw [← hterm]; exact hgeom.tsum_eq
  have hzeta : (riemannZeta ((3 : ℝ) / 2 : ℂ)).re =
      ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num : 1 < (((3 : ℝ) / 2 : ℂ)).re)]
    have hcast : ∀ n : ℕ, 1 / ((n : ℂ) + 1) ^ ((3 : ℝ) / 2 : ℂ) =
        Complex.ofRealCLM (1 / (n + 1 : ℝ) ^ ((3 : ℝ) / 2)) := fun n ↦ by
      rw [show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; ring,
        show ((3 : ℝ) / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity : 0 ≤ (n + 1 : ℝ))]
      simp [Complex.ofRealCLM_apply]
    simp_rw [hcast, ← Complex.ofRealCLM.map_tsum hsum_rpow]
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_re]
  rw [← setIntegral_congr_fun measurableSet_Ioi hpointwise, ← htsum_eq]
  simp_rw [hF_eval]; rw [tsum_mul_left, ← hzeta]

/-- Low-temperature Bloch $T^{3/2}$ asymptotic scaling law for `modelMagnonDispersion K`
(Sec. IV.B): with parabolic spin-wave stiffness $D = 0.1 (\pi / (2K))^2$,
$\lim_{T \to 0^+} \Delta n(T) / T^{3/2} = \frac{(\pi k_B / D)^{3/2}}{\Omega_{\mathrm{BZ}}}
\mathrm{Re}\,\zeta(3/2)$. -/
theorem tendsto_fockMagnonReduction_bloch_t_rpow {K ΩBZ kB : ℝ}
    (hK : 0 < K) (hΩ : 0 < ΩBZ) (hkB : 0 < kB) :
    let D : ℝ := 0.1 * (Real.pi / (2 * K)) ^ 2
    Tendsto (fun T : ℝ ↦
        fockMagnonReduction K ΩBZ (1 / (kB * T)) (modelMagnonDispersion K) / T ^ ((3 : ℝ) / 2))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((Real.pi * kB / D) ^ ((3 : ℝ) / 2) / ΩBZ) *
        (riemannZeta ((3 : ℝ) / 2 : ℂ)).re)) := by
  intro D
  let Dmin : ℝ := 0.1 / K ^ 2
  have hD_pos : 0 < D := by positivity
  have hβk_pos : 0 < 1 / kB := by positivity
  let H : ℝ → ℝ → ℝ := fun T x ↦ (Set.Iic (K / Real.sqrt T)).indicator
    (fun x : ℝ ↦ (4 * Real.pi * x ^ 2 / ΩBZ) *
      Real.boseDistribution (1 / kB) (modelMagnonDispersion K (Real.sqrt T * x) / T)) x
  let bound : ℝ → ℝ := fun x ↦
    (4 * Real.pi * x ^ 2 / ΩBZ) * Real.boseDistribution (1 / kB) (Dmin * x ^ 2)
  have hint_eq : ∀ᶠ T : ℝ in nhdsWithin 0 (Set.Ioi 0),
      fockMagnonReduction K ΩBZ (1 / (kB * T)) (modelMagnonDispersion K) / T ^ ((3 : ℝ) / 2) =
        ∫ x in Set.Ioi (0 : ℝ), H T x :=
    eventually_mem_nhdsWithin.mono fun T (hTpos : 0 < T) ↦ by
      let c : ℝ := Real.sqrt T
      have hc_pos : 0 < c := Real.sqrt_pos.mpr hTpos
      have hc_sq : c ^ 2 = T := Real.sq_sqrt hTpos.le
      have hT32 : T ^ ((3 : ℝ) / 2) = T * c := by
        rw [show (3 : ℝ) / 2 = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hTpos, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
      have hcomp := intervalIntegral.smul_integral_comp_mul_left
        (f := fun q : ℝ ↦ (4 * Real.pi * q ^ 2 / ΩBZ) *
          Real.boseDistribution (1 / (kB * T)) (modelMagnonDispersion K q)) c (a := 0) (b := K / c)
      rw [mul_zero, mul_div_cancel₀ K hc_pos.ne', smul_eq_mul] at hcomp
      rw [fockMagnonReduction_apply, ← hcomp, hT32]
      have hdiv_eq : c * (∫ x in (0 : ℝ)..(K / c), (4 * Real.pi * (c * x) ^ 2 / ΩBZ) *
            Real.boseDistribution (1 / (kB * T)) (modelMagnonDispersion K (c * x))) / (T * c) =
          ∫ x in (0 : ℝ)..(K / c), (4 * Real.pi * x ^ 2 / ΩBZ) *
            Real.boseDistribution (1 / kB) (modelMagnonDispersion K (c * x) / T) := by
        rw [show (c * ∫ x in (0 : ℝ)..(K / c), _) / (T * c) =
            T⁻¹ * ∫ x in (0 : ℝ)..(K / c), _ by field_simp [hTpos.ne', hc_pos.ne'],
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have hb_eq : Real.boseDistribution (1 / (kB * T)) (modelMagnonDispersion K (c * x)) =
            Real.boseDistribution (1 / kB) (modelMagnonDispersion K (c * x) / T) := by
          rw [Real.boseDistribution_apply, Real.boseDistribution_apply]
          congr 2; field_simp [hTpos.ne']
        rw [hb_eq, ← hc_sq]; field_simp [hc_pos.ne', hΩ.ne']
      rw [hdiv_eq, intervalIntegral.integral_of_le (div_nonneg hK.le hc_pos.le),
        ← show Set.Ioi (0 : ℝ) ∩ Set.Iic (K / c) = Set.Ioc (0 : ℝ) (K / c) from rfl,
        ← MeasureTheory.setIntegral_indicator measurableSet_Iic]
  have hF_meas : ∀ᶠ T : ℝ in nhdsWithin 0 (Set.Ioi 0),
      AEStronglyMeasurable (H T) (volume.restrict (Set.Ioi 0)) :=
    Eventually.of_forall fun T ↦ (Measurable.indicator
      (((continuous_const.mul (continuous_pow 2)).div_const ΩBZ).measurable.mul
        ((measurable_boseDistribution (1 / kB)).comp
          (((continuous_modelMagnonDispersion K).measurable.comp
            (measurable_const.mul measurable_id)).div_const T)))
      measurableSet_Iic).aestronglyMeasurable
  have h_bound : ∀ᶠ T : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ᵐ x : ℝ ∂volume.restrict (Set.Ioi 0), ‖H T x‖ ≤ bound x :=
    eventually_mem_nhdsWithin.mono fun T (hTpos : 0 < T) ↦
      (ae_restrict_mem measurableSet_Ioi).mono fun x (hx_pos : 0 < x) ↦ by
      dsimp only [H, bound]
      by_cases hx_le : x ≤ K / Real.sqrt T
      · have hq_le : Real.sqrt T * x ≤ K := (mul_le_mul_of_nonneg_left hx_le
          (Real.sqrt_nonneg T)).trans_eq (mul_div_cancel₀ K (Real.sqrt_pos.mpr hTpos).ne')
        have hid : 0.1 * ((Real.sqrt T * x) / K) ^ 2 / T = Dmin * x ^ 2 := by
          dsimp only [Dmin]; rw [div_pow, mul_pow, Real.sq_sqrt hTpos.le]
          field_simp [hTpos.ne', hK.ne']
        have hdiv_lb : Dmin * x ^ 2 ≤ modelMagnonDispersion K (Real.sqrt T * x) / T := by
          rw [← hid]; exact div_le_div_of_nonneg_right
            (modelMagnonDispersion_ge_quadratic hK ⟨by positivity, hq_le⟩) hTpos.le
        have hdx : 0 < Dmin * x ^ 2 := by positivity
        have hdp := lt_of_lt_of_le hdx hdiv_lb
        rw [Set.indicator_of_mem (Set.mem_Iic.mpr hx_le), Real.norm_of_nonneg
          (mul_nonneg (by positivity) (Real.boseDistribution_pos hβk_pos hdp).le)]
        exact mul_le_mul_of_nonneg_left
          ((Real.strictAntiOn_boseDistribution hβk_pos).antitoneOn hdx hdp hdiv_lb) (by positivity)
      · rw [Set.indicator_of_notMem (show x ∉ Set.Iic (K / Real.sqrt T) from hx_le), norm_zero]
        exact mul_nonneg (by positivity)
          (Real.boseDistribution_pos hβk_pos (by positivity : 0 < Dmin * x ^ 2)).le
  have h_lim : ∀ᵐ x : ℝ ∂volume.restrict (Set.Ioi 0),
      Tendsto (fun T : ℝ ↦ H T x) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((4 * Real.pi * x ^ 2 / ΩBZ) * Real.boseDistribution (1 / kB) (D * x ^ 2))) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x (hx_pos : 0 < x) ↦ by
      have hev_le : ∀ᶠ T : ℝ in nhdsWithin 0 (Set.Ioi 0), x ≤ K / Real.sqrt T := by
        have hlt : ∀ᶠ T : ℝ in nhds (0 : ℝ), T < (K / x) ^ 2 :=
          continuousAt_id.tendsto (Iio_mem_nhds (by positivity : 0 < (K / x) ^ 2))
        refine ((hlt.filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin).mono
          fun T ⟨hT_lt, (hT : 0 < T)⟩ ↦ (le_div_iff₀ (Real.sqrt_pos.mpr hT)).mpr (by
            have hsqrt_lt : Real.sqrt T < K / x :=
              (Real.sqrt_lt_sqrt hT.le hT_lt).trans_eq (Real.sqrt_sq (by positivity))
            linarith [(lt_div_iff₀ hx_pos).mp hsqrt_lt])
      have hθ : Tendsto (fun T : ℝ ↦ Real.sqrt T * x * Real.pi / (2 * K))
          (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by simpa using ((((Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mul_const
              x).mul_const Real.pi).div_const (2 * K)).mono_left nhdsWithin_le_nhds,
            eventually_mem_nhdsWithin.mono fun T (hT : 0 < T) ↦
              Set.mem_compl_singleton_iff.mpr (by have := Real.sqrt_pos.mpr hT; positivity)⟩
      have harg : Tendsto (fun T : ℝ ↦ modelMagnonDispersion K (Real.sqrt T * x) / T)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (D * x ^ 2)) := by
        have h0 : Tendsto (fun T : ℝ ↦ D * (Real.sin (Real.sqrt T * x * Real.pi / (2 * K)) /
              (Real.sqrt T * x * Real.pi / (2 * K))) ^ 2 * x ^ 2)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (D * 1 ^ 2 * x ^ 2)) :=
          (((Real.tendsto_sin_div_nhdsNE_zero.comp hθ).pow 2).const_mul D).mul_const (x ^ 2)
        rw [one_pow, mul_one] at h0
        refine h0.congr' (eventually_mem_nhdsWithin.mono fun T (hTpos : 0 < T) ↦ ?_)
        have hden : Real.sqrt T * x * Real.pi / (2 * K) ≠ 0 := by
          have := Real.sqrt_pos.mpr hTpos; positivity
        simp only [modelMagnonDispersion_apply, D, div_pow, mul_pow, Real.sq_sqrt hTpos.le]
        field_simp [hTpos.ne', hK.ne', Real.pi_ne_zero, hx_pos.ne', hden]
      have hlim_inner : Tendsto (fun T : ℝ ↦ (4 * Real.pi * x ^ 2 / ΩBZ) *
            Real.boseDistribution (1 / kB) (modelMagnonDispersion K (Real.sqrt T * x) / T))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds ((4 * Real.pi * x ^ 2 / ΩBZ) * Real.boseDistribution (1 / kB) (D * x ^ 2))) :=
        ((continuousAt_boseDistribution hβk_pos (by positivity)).tendsto.comp harg).const_mul _
      exact hlim_inner.congr' (hev_le.mono fun T hT_le ↦ by
        dsimp only [H]; rw [Set.indicator_of_mem (Set.mem_Iic.mpr hT_le)])
  have hdom := tendsto_integral_filter_of_dominated_convergence
    bound hF_meas h_bound (integrableOn_bloch_parabolic hΩ (by positivity) hβk_pos) h_lim
  have hpi : Real.pi / ((1 / kB) * D) = Real.pi * kB / D := by field_simp [hkB.ne', hD_pos.ne']
  exact ((hpi ▸ bloch_parabolic_integral_eq hΩ hD_pos hβk_pos) ▸ hdom).congr'
    (hint_eq.mono fun _ h ↦ h.symm)

/-- Low-temperature Bloch $T^{3/2}$ scaling law for `fockSpinMagnetization`:
$(m(0) - m(T)) / T^{3/2} \to \frac{g \mu_B}{V_u} \frac{(\pi k_B / D)^{3/2}}{\Omega_{\mathrm{BZ}}}
\mathrm{Re}\,\zeta(3/2)$ as $T \to 0^+$ (Sec. IV.B line 670). -/
theorem tendsto_fockSpinMagnetization_bloch_t_rpow {g μB Vu K ΩBZ kB : ℝ}
    (hK : 0 < K) (hΩ : 0 < ΩBZ) (hkB : 0 < kB) :
    let D : ℝ := 0.1 * (Real.pi / (2 * K)) ^ 2
    Tendsto
      (fun T : ℝ ↦ (0.5 * g * μB / Vu -
          fockSpinMagnetization g μB Vu K ΩBZ (1 / (kB * T)) (modelMagnonDispersion K)) /
        T ^ ((3 : ℝ) / 2))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((g * μB / Vu) * (((Real.pi * kB / D) ^ ((3 : ℝ) / 2) / ΩBZ) *
        (riemannZeta ((3 : ℝ) / 2 : ℂ)).re))) := by
  intro D
  refine ((tendsto_fockMagnonReduction_bloch_t_rpow hK hΩ hkB).const_mul (g * μB / Vu)).congr
    fun T ↦ ?_
  rw [fockSpinMagnetization_apply]; ring

end Papers.arxiv_2111_00908
