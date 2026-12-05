module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cocconi, Guillaume Salbreux, Gunnar
   Pruessner, "Scaling of Entropy Production under Coarse Graining in Active Disordered Media",
   arXiv:2109.05288 (v2), https://arxiv.org/abs/2109.05288, DOI:
   https://doi.org/10.1103/PhysRevE.105.L042601. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05288.RegularizedCorrelation
public import Papers.arxiv_2109_05288.SpectralCorrelation
public import Papers.arxiv_2109_05288.TorquatoOverlap

import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Zero-Mode Cancellation, Integrability, and Class I Dipole Positivity

Bridge module for Appendix C.3 (`supp.tex:1408-1461`) of Cocconi, Salbreux, and Pruessner,
*"Scaling of Entropy Production under Coarse Graining in Active Disordered Media"*,
`arXiv:2109.05288v2` (2021), DOI `10.1103/PhysRevE.105.L042601`:

* `regularizedInterfaceCorrIntegral_eq_exact_all`: unified exact evaluation across all `d ≥ 2`.
* `regularizedInterfaceCorrExact_eta_one_eq`, `regularizedInterfaceCorrExact_eta_one_pos`: exact
  Poisson-kernel form and strict positivity everywhere at `η = 1` (needed for Erratum #6.3).
* `integrable_of_norm_bounds`, `regularizedInterfaceCorrIntegral_integrable`,
  `integrable_norm_mul_regularizedInterfaceCorrIntegral`: global `L^1(ℝ^{d-1})` and first-moment
  integrability for `-1 < η ≤ 1` and `-1 < η < 0`, respectively.
* `integral_regularizedInterfaceCorrIntegral_eq`: zero-mode spectral identity
  (`eq:cancell_hypun`, `main.tex:1602`), equal to `0` for `-1 < η < 1` and
  `interfaceSpectralDensityCoeff lam V 1` at `η = 1`.
* `gaussian_mollified_corr_integral_eq`,
  `neg_integral_norm_mul_regularizedInterfaceCorrIntegral_pos`:
  strict positivity of the Class I (`-1 < η < 0`) dipole integral `-∫ r, ‖r‖ * C^R(0, r; β)` via
  Schwinger parameterization, Fubini, and Gaussian-Fourier positivity.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_05288

open MeasureTheory Real Set Filter Asymptotics
open scoped BigOperators Topology FourierTransform RealInnerProductSpace ENNReal

/-! ### 1. Unified Exact Formula Across `d ≥ 2` and Exact `η = 1` Poisson Kernel -/

section ExactAndEtaOne

/-- Unified exact formula `regularizedInterfaceCorrIntegral = regularizedInterfaceCorrExact` for
all dimensions `d ≥ 2`, all `η < d`, and `0 < β`. -/
theorem regularizedInterfaceCorrIntegral_eq_exact_all (d : ℕ) (hd : 2 ≤ d) (lam V η β : ℝ)
    (hη : η < d) (hβ : 0 < β) (r : EuclideanSpace ℝ (Fin (d - 1))) :
    regularizedInterfaceCorrIntegral lam V η β r =
      regularizedInterfaceCorrExact d lam V η β ‖r‖ := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · have hnorm : ‖r‖ ^ 2 = (r 0) ^ 2 := by
      simp [EuclideanSpace.norm_eq, Real.sq_sqrt (sq_nonneg _)]
    have hd2 := regularizedInterfaceCorrIntegral_d2_eq lam V η β (by exact_mod_cast hη) hβ r
    have hex := regularizedInterfaceCorrExact_d2_eq lam V η β (r 0) hβ
    rw [hd2, ← hex]
    simp only [regularizedInterfaceCorrExact_def, hnorm]
  · exact regularizedInterfaceCorrIntegral_eq_exact d hd3 lam V η β hη hβ r

private lemma ordinaryHypergeometric_zero_snd (b c z : ℝ) :
    ordinaryHypergeometric b 0 c z = 1 := by
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp only [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
      zero_mul, mul_zero, zero_smul]

/-- At `η = 1`, `₂F₁((d - 1)/2, d/2; (d - 1)/2; -rNorm^2 / β^2) = (1 + rNorm^2 / β^2)^(-d/2)`
(exact Poisson kernel), refuting the claim (`supp.tex:1421`) that `C_{xx}` is a Dirac delta. -/
theorem regularizedInterfaceCorrExact_eta_one_eq (d : ℕ) (hd : 2 ≤ d) (lam V β rNorm : ℝ)
    (_hβ : 0 < β) :
    regularizedInterfaceCorrExact d lam V 1 β rNorm =
      interfaceSpectralDensityCoeff lam V 1 * (2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) *
        (2 * Real.pi ^ (((d - 1 : ℕ) : ℝ) / 2) / Real.Gamma (((d - 1 : ℕ) : ℝ) / 2)) *
        Real.Gamma ((d : ℝ) - 1) * β ^ ((1 : ℝ) - d) *
        (1 + rNorm ^ 2 / β ^ 2) ^ (-((d : ℝ) / 2)) := by
  let a : ℝ := ((d : ℝ) - 1) / 2
  let b : ℝ := ((d : ℝ) - 1 + 1) / 2
  let x : ℝ := -(rNorm ^ 2 / β ^ 2)
  have hc_ne : ∀ n : ℕ, a + n ≠ 0 := fun n ↦ by
    dsimp [a]; linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd, Nat.cast_nonneg (α := ℝ) n]
  have hx : x < 1 / 2 := by dsimp [x]; linarith [div_nonneg (sq_nonneg rNorm) (sq_nonneg β)]
  have hsymm := Real.ordinaryHypergeometricPfaff_symm a b (c := a) hc_ne hx
  conv_rhs at hsymm => rw [Real.ordinaryHypergeometricPfaff_def]
  have hba : a - a = 0 := sub_self a
  have hb_eq : b = (d : ℝ) / 2 := by dsimp [b]; ring
  have h1x : 1 - x = 1 + rNorm ^ 2 / β ^ 2 := by dsimp [x]; ring
  rw [hba, ordinaryHypergeometric_zero_snd, mul_one, hb_eq, h1x] at hsymm
  rw [regularizedInterfaceCorrExact_def]
  change interfaceSpectralDensityCoeff lam V 1 * (2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) *
      (2 * Real.pi ^ (((d - 1 : ℕ) : ℝ) / 2) / Real.Gamma (((d - 1 : ℕ) : ℝ) / 2)) *
      Real.Gamma ((d : ℝ) - 1) * β ^ ((1 : ℝ) - d) *
      Real.ordinaryHypergeometricPfaff a b a x = _
  rw [hb_eq, hsymm]

/-- Strict pointwise positivity of `regularizedInterfaceCorrExact` at `η = 1` for all `rNorm`. -/
theorem regularizedInterfaceCorrExact_eta_one_pos (d : ℕ) (hd : 2 ≤ d) {lam V β : ℝ}
    (hlam : 0 < lam) (hV : V ≠ 0) (hβ : 0 < β) (rNorm : ℝ) :
    0 < regularizedInterfaceCorrExact d lam V 1 β rNorm := by
  rw [regularizedInterfaceCorrExact_eta_one_eq d hd lam V β rNorm hβ]
  have hd1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  have hc_pos : 0 < interfaceSpectralDensityCoeff lam V 1 :=
    interfaceSpectralDensityCoeff_pos hlam hV (by norm_num)
  have hG1 : 0 < Real.Gamma ((d : ℝ) - 1) :=
    Real.Gamma_pos_of_pos (by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd])
  have hG2 : 0 < Real.Gamma (((d - 1 : ℕ) : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h1r : 0 < 1 + rNorm ^ 2 / β ^ 2 := by positivity
  positivity

/-- Continuity of `r ↦ regularizedInterfaceCorrIntegral lam V η β r` for `2 ≤ d`, `η < d`,
`0 < β`. -/
theorem continuous_regularizedInterfaceCorrIntegral (d : ℕ) (hd : 2 ≤ d) (lam V η β : ℝ)
    (hη : η < d) (hβ : 0 < β) :
    Continuous (regularizedInterfaceCorrIntegral lam V η β :
      EuclideanSpace ℝ (Fin (d - 1)) → ℝ) := by
  have heq : (regularizedInterfaceCorrIntegral lam V η β : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) =
      fun r ↦ regularizedInterfaceCorrExact d lam V η β ‖r‖ :=
    funext (regularizedInterfaceCorrIntegral_eq_exact_all d hd lam V η β hη hβ)
  rw [heq]
  exact (continuous_regularizedInterfaceCorrExact d lam V η β).comp continuous_norm

/-- Ball integrability of `regularizedInterfaceCorrIntegral` for all `2 ≤ d`, `η < d`, `0 < β`. -/
theorem integrableOn_regularizedInterfaceCorrIntegral_ball (d : ℕ) (hd : 2 ≤ d)
    (lam V η β R : ℝ) (hη : η < d) (hβ : 0 < β) :
    IntegrableOn (regularizedInterfaceCorrIntegral lam V η β :
      EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (Metric.ball 0 R) :=
  ((continuous_regularizedInterfaceCorrIntegral d hd lam V η β hη
    hβ).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) R)).mono_set
    Metric.ball_subset_closedBall

end ExactAndEtaOne

/-! ### 2. Radial Integrability Criteria on `EuclideanSpace ℝ (Fin m)` -/

section Integrability

/-- General polar-coordinate integrability criterion on `EuclideanSpace ℝ (Fin m)` (`m ≥ 1`):
an a.e.-strongly measurable function bounded by `M₀ * ‖x‖ ^ (-q)` for `‖x‖ < R` (`q < m`) and
by `M₁ * ‖x‖ ^ (-p)` for `R ≤ ‖x‖` (`m < p`) is globally `Integrable`. -/
theorem integrable_of_norm_bounds {m : ℕ} (hm : 1 ≤ m) {R M₀ M₁ q p : ℝ} (hR : 0 < R)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hq : q < m) (hp : (m : ℝ) < p)
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hnear : ∀ x : EuclideanSpace ℝ (Fin m), x ≠ 0 → ‖x‖ < R → |f x| ≤ M₀ * ‖x‖ ^ (-q))
    (hfar : ∀ x : EuclideanSpace ℝ (Fin m), R ≤ ‖x‖ → |f x| ≤ M₁ * ‖x‖ ^ (-p)) :
    Integrable f volume := by
  let E := EuclideanSpace ℝ (Fin m)
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [E]; omega)
  let env : E → ℝ := fun x ↦ if ‖x‖ < R then M₀ * ‖x‖ ^ (-q) else M₁ * ‖x‖ ^ (-p)
  have henv_meas : Measurable (fun x : E ↦ ENNReal.ofReal (env x)) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.ite (isOpen_lt continuous_norm
      continuous_const).measurableSet ?_ ?_)
    · exact measurable_const.mul (measurable_norm.pow_const (-q))
    · exact measurable_const.mul (measurable_norm.pow_const (-p))
  have hae_le : ∀ᵐ x ∂(volume : Measure E), ‖f x‖ₑ ≤ ENNReal.ofReal (env x) := by
    have hne : ∀ᵐ x ∂(volume : Measure E), x ≠ 0 := by
      rw [ae_iff]; simp
    refine hne.mono fun x hx ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [env]
    split_ifs with hlt
    · exact hnear x hx hlt
    · exact hfar x (not_lt.mp hlt)
  refine ⟨hf_meas, ?_⟩
  have hle_env : (∫⁻ x : E, ‖f x‖ₑ) ≤ ∫⁻ x : E, ENNReal.ofReal (env x) :=
    lintegral_mono_ae hae_le
  refine lt_of_le_of_lt hle_env ?_
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi henv_meas,
    show Module.finrank ℝ E - 1 = m - 1 by simp [E]]
  let g : ℝ → ℝ := fun r ↦ if r < R then M₀ * r ^ ((m : ℝ) - 1 - q) else M₁ * r ^ ((m : ℝ) - 1 - p)
  have hg_nonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ g r := fun r (hr : 0 < r) ↦ by
    dsimp only [g]
    split_ifs
    · exact mul_nonneg hM₀ (Real.rpow_nonneg hr.le _)
    · exact mul_nonneg hM₁ (Real.rpow_nonneg hr.le _)
  have hg_near : IntegrableOn g (Ioc 0 R) := by
    have hi : IntegrableOn (fun r : ℝ ↦ M₀ * r ^ ((m : ℝ) - 1 - q)) (Ioc 0 R) := by
      have hII := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R)
        (by linarith : -1 < (m : ℝ) - 1 - q)).1
      exact hII.const_mul M₀
    have hae : ∀ᵐ r ∂volume.restrict (Ioc 0 R), r ≠ R := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
      have : {a : ℝ | ¬a ≠ R} ∩ Ioc 0 R ⊆ {R} := fun a ha ↦ by simpa using ha.1
      exact measure_mono_null this Real.volume_singleton
    refine Integrable.congr hi ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae] with r hmem hr
    dsimp only [g]; simp [lt_of_le_of_ne hmem.2 hr]
  have hg_far : IntegrableOn g (Ioi R) := by
    have hi : IntegrableOn (fun r : ℝ ↦ M₁ * r ^ ((m : ℝ) - 1 - p)) (Ioi R) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : (m : ℝ) - 1 - p < -1) hR).const_mul M₁
    refine hi.congr_fun (fun r (hr : R < r) ↦ ?_) measurableSet_Ioi
    dsimp only [g]; simp [not_lt.mpr hr.le]
  have hg_int : IntegrableOn g (Ioi 0) :=
    (hg_near.union hg_far).mono_set fun r hr ↦ by
      rcases le_or_gt r R with hle | hgt
      · exact .inl ⟨hr, hle⟩
      · exact .inr hgt
  have hinner (u : Metric.sphere (0 : E) 1) :
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (m - 1)) * ENNReal.ofReal (env (r • (u : E)))) ≤
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (g r) := by
    refine setLIntegral_mono_ae' measurableSet_Ioi ?_
    filter_upwards with r hr
    have hnorm : ‖r • (u : E)‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
    have hle : r ^ (m - 1) * env (r • (u : E)) ≤ g r := by
      dsimp only [env, g]
      have hp_eq (e : ℝ) : r ^ (m - 1) * r ^ (-e) = r ^ ((m : ℝ) - 1 - e) := by
        rw [← Real.rpow_natCast r (m - 1), ← Real.rpow_add hr, Nat.cast_sub hm, Nat.cast_one]
        congr 1
      rw [hnorm]
      split_ifs with hlt
      · exact le_of_eq <| by
          calc r ^ (m - 1) * (M₀ * r ^ (-q)) = M₀ * (r ^ (m - 1) * r ^ (-q)) := by ring
            _ = M₀ * r ^ ((m : ℝ) - 1 - q) := by rw [hp_eq q]
      · exact le_of_eq <| by
          calc r ^ (m - 1) * (M₁ * r ^ (-p)) = M₁ * (r ^ (m - 1) * r ^ (-p)) := by ring
            _ = M₁ * r ^ ((m : ℝ) - 1 - p) := by rw [hp_eq p]
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    exact ENNReal.ofReal_le_ofReal hle
  have hfin : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (g r)) < ⊤ := by
    have hL : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (g r)) = ∫⁻ r in Ioi (0 : ℝ), ‖g r‖ₑ :=
      setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nonneg r hr)]
    exact hL.symm ▸ hg_int.hasFiniteIntegral
  calc ∫⁻ ω : Metric.sphere (0 : E) 1,
          (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (m - 1)) * ENNReal.ofReal (env (r • (ω : E))))
        ∂(volume : Measure E).toSphere
      ≤ ∫⁻ _ : Metric.sphere (0 : E) 1, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (g r))
          ∂(volume : Measure E).toSphere := lintegral_mono hinner
    _ = (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (g r)) * (volume : Measure E).toSphere univ := by
        rw [lintegral_const, mul_comm]
    _ < ⊤ := by
        rw [TauCeti.toSphere_volume_apply_univ]
        exact ENNReal.mul_lt_top hfin ENNReal.ofReal_lt_top

/-- Global `L^1(ℝ^{d-1})` integrability of `regularizedInterfaceCorrIntegral` for `2 ≤ d`,
`-1 < η ≤ 1`, and `0 < β`. -/
theorem regularizedInterfaceCorrIntegral_integrable (d : ℕ) (hd : 2 ≤ d) (lam V η β : ℝ)
    (_hη_lo : -1 < η) (hη_hi : η ≤ 1) (hβ : 0 < β) :
    Integrable (regularizedInterfaceCorrIntegral lam V η β :
      EuclideanSpace ℝ (Fin (d - 1)) → ℝ) volume := by
  have hm : 1 ≤ d - 1 := by omega
  have hηd : η < d := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  have hcont := continuous_regularizedInterfaceCorrIntegral d hd lam V η β hηd hβ
  have heq (r : EuclideanSpace ℝ (Fin (d - 1))) :
      regularizedInterfaceCorrIntegral lam V η β r =
        regularizedInterfaceCorrExact d lam V η β ‖r‖ :=
    regularizedInterfaceCorrIntegral_eq_exact_all d hd lam V η β hηd hβ r
  obtain ⟨M₀, hM₀, hB₀⟩ := (regularizedInterfaceCorrExact_bounds d hd lam V η β hηd hβ).1
  rcases hη_hi.eq_or_lt with rfl | hlt1
  · obtain ⟨C, hC⟩ := isBigO_iff.mp (regularizedInterfaceCorrExact_eta_one_isBigO d hd lam V β hβ)
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hC
    let R := max R₁ 1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let M₁ := max C 1
    refine integrable_of_norm_bounds hm (q := 0) (p := (d : ℝ)) hR hM₀.le (by positivity : 0 ≤ M₁)
      (by positivity : (0 : ℝ) < ((d - 1 : ℕ) : ℝ))
      (by rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith)
      hcont.aestronglyMeasurable (fun x _ _ ↦ by
        rw [heq, neg_zero, Real.rpow_zero, mul_one]; exact hB₀ ‖x‖)
      fun x hx ↦ by
        have h1 := hR₁ ‖x‖ ((le_max_left R₁ 1).trans hx)
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (by positivity) _)] at h1
        rw [heq]
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg
          (norm_nonneg _) _))
  · obtain ⟨M₁, hM₁, hB₁⟩ := (regularizedInterfaceCorrExact_bounds d hd lam V η β hηd hβ).2
    refine integrable_of_norm_bounds hm (q := 0) (p := (d : ℝ) - η) one_pos hM₀.le hM₁.le
      (by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd])
      (by rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith)
      hcont.aestronglyMeasurable
      (fun x _ _ ↦ by rw [heq, neg_zero, Real.rpow_zero, mul_one]; exact hB₀ ‖x‖)
      fun x hx ↦ by
        rw [heq, neg_sub]
        exact hB₁ ‖x‖ (lt_of_lt_of_le one_pos hx)

/-- Global `L^1(ℝ^{d-1})` integrability of `r ↦ ‖r‖ * regularizedInterfaceCorrIntegral lam V η β r`
for `2 ≤ d`, `-1 < η < 0`, and `0 < β`. -/
theorem integrable_norm_mul_regularizedInterfaceCorrIntegral (d : ℕ) (hd : 2 ≤ d)
    (lam V η β : ℝ) (_hη_lo : -1 < η) (hη_hi : η < 0) (hβ : 0 < β) :
    Integrable (fun r : EuclideanSpace ℝ (Fin (d - 1)) ↦
      ‖r‖ * regularizedInterfaceCorrIntegral lam V η β r) volume := by
  have hm : 1 ≤ d - 1 := by omega
  have hηd : η < d := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  have hcont : Continuous (fun r : EuclideanSpace ℝ (Fin (d - 1)) ↦
      ‖r‖ * regularizedInterfaceCorrIntegral lam V η β r) :=
    continuous_norm.mul (continuous_regularizedInterfaceCorrIntegral d hd lam V η β hηd hβ)
  have heq (r : EuclideanSpace ℝ (Fin (d - 1))) :
      regularizedInterfaceCorrIntegral lam V η β r =
        regularizedInterfaceCorrExact d lam V η β ‖r‖ :=
    regularizedInterfaceCorrIntegral_eq_exact_all d hd lam V η β hηd hβ r
  obtain ⟨⟨M₀, hM₀, hB₀⟩, ⟨M₁, hM₁, hB₁⟩⟩ :=
    regularizedInterfaceCorrExact_bounds d hd lam V η β hηd hβ
  refine integrable_of_norm_bounds hm (q := 0) (p := (d : ℝ) - 1 - η) one_pos hM₀.le hM₁.le
    (by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd])
    (by rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith)
    hcont.aestronglyMeasurable
    (fun x _ hx ↦ by
      rw [abs_mul, abs_norm, heq, neg_zero, Real.rpow_zero, mul_one]
      calc ‖x‖ * |regularizedInterfaceCorrExact d lam V η β ‖x‖|
          ≤ 1 * M₀ := mul_le_mul hx.le (hB₀ ‖x‖) (abs_nonneg _) zero_le_one
        _ = M₀ := one_mul M₀)
    fun x hx ↦ by
      have hpos : 0 < ‖x‖ := lt_of_lt_of_le one_pos hx
      rw [abs_mul, abs_norm, heq]
      calc ‖x‖ * |regularizedInterfaceCorrExact d lam V η β ‖x‖|
          ≤ ‖x‖ * (M₁ * ‖x‖ ^ (η - (d : ℝ))) :=
            mul_le_mul_of_nonneg_left (hB₁ ‖x‖ hpos) (norm_nonneg x)
        _ = M₁ * ‖x‖ ^ (-((d : ℝ) - 1 - η)) := by
            conv_lhs => lhs; rw [← Real.rpow_one ‖x‖]
            calc ‖x‖ ^ (1 : ℝ) * (M₁ * ‖x‖ ^ (η - (d : ℝ)))
                = M₁ * (‖x‖ ^ (1 : ℝ) * ‖x‖ ^ (η - (d : ℝ))) := by ring
              _ = M₁ * ‖x‖ ^ ((1 : ℝ) + (η - (d : ℝ))) := by rw [← Real.rpow_add hpos]
              _ = M₁ * ‖x‖ ^ (-((d : ℝ) - 1 - η)) := by congr 2; ring

end Integrability

/-! ### 3. Zero-Mode Integral (`eq:cancell_hypun`, `supp.tex:1408-1412`) -/

section ZeroMode

/-- **Zero-mode cancellation / spectral limit (`eq:cancell_hypun`, `supp.tex:1410`)**: for all
`2 ≤ d`, `0 < β`, and `-1 < η ≤ 1`,
`∫ r : ℝ^{d-1}, C^R_{xx}(0, r; β) = if η = 1 then interfaceSpectralDensityCoeff lam V 1 else 0`. -/
theorem integral_regularizedInterfaceCorrIntegral_eq (d : ℕ) (hd : 2 ≤ d) (lam V η β : ℝ)
    (hη_lo : -1 < η) (hη_hi : η ≤ 1) (hβ : 0 < β) :
    (∫ r : EuclideanSpace ℝ (Fin (d - 1)), regularizedInterfaceCorrIntegral lam V η β r) =
      if η = 1 then interfaceSpectralDensityCoeff lam V 1 else 0 := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  have hm : 1 ≤ d - 1 := by omega
  have hηm : η < ((d - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  let g : E → ℝ := fun k ↦ interfaceSpectralDensity lam V η k * Real.exp (-β * ‖k‖)
  let f : E → ℂ := fun w ↦ (g ((2 * Real.pi) • w) : ℂ)
  have hg_meas : Measurable g := by
    have heq : g = fun k : E ↦
        interfaceSpectralDensityCoeff lam V η * ‖k‖ ^ (1 - η) * Real.exp (-β * ‖k‖) :=
      funext fun k ↦ by dsimp only [g]; rw [interfaceSpectralDensity_apply]
    rw [heq]
    exact (measurable_const.mul (measurable_norm.pow_const (1 - η))).mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_norm))
  have hg_real_int : Integrable g volume := by
    let N : ℕ := (d - 1) + 2 + Nat.ceil |η|
    have hN_gt : ((d - 1 : ℕ) : ℝ) < (N : ℝ) + η - 1 := by
      have hceil : |η| ≤ (Nat.ceil |η| : ℝ) := Nat.le_ceil _
      have hsub : -|η| ≤ η := neg_abs_le _
      dsimp [N]; push_cast; linarith
    refine integrable_of_norm_bounds hm (q := η - 1) (p := (N : ℝ) + η - 1) one_pos
      (abs_nonneg (interfaceSpectralDensityCoeff lam V η))
      (mul_nonneg (abs_nonneg (interfaceSpectralDensityCoeff lam V η))
        (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ.le N)))
      (by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd])
      hN_gt hg_meas.aestronglyMeasurable
      (fun k _ _ ↦ by
        dsimp only [g]; rw [interfaceSpectralDensity_apply, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg k) _), abs_of_pos (Real.exp_pos _)]
        calc |interfaceSpectralDensityCoeff lam V η| * ‖k‖ ^ (1 - η) * Real.exp (-β * ‖k‖)
            ≤ |interfaceSpectralDensityCoeff lam V η| * ‖k‖ ^ (1 - η) * 1 :=
              mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
                (mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _))) (by positivity)
          _ = |interfaceSpectralDensityCoeff lam V η| * ‖k‖ ^ (-(η - 1)) := by
              rw [mul_one]; congr 2; ring)
      fun k hk ↦ by
        have hkpos : 0 < ‖k‖ := lt_of_lt_of_le one_pos hk
        have hexp_le : Real.exp (-β * ‖k‖) ≤ (N.factorial : ℝ) / β ^ N * ‖k‖ ^ (-(N : ℝ)) := by
          have hpow := Real.pow_div_factorial_le_exp (β * ‖k‖) (by positivity) N
          have h1 : Real.exp (-β * ‖k‖) = (Real.exp (β * ‖k‖))⁻¹ := by
            rw [← Real.exp_neg]; ring_nf
          rw [h1, Real.rpow_neg hkpos.le, Real.rpow_natCast]
          calc (Real.exp (β * ‖k‖))⁻¹
              ≤ ((β * ‖k‖) ^ N / (N.factorial : ℝ))⁻¹ :=
                inv_anti₀ (div_pos (pow_pos (by positivity) N)
                  (Nat.cast_pos.mpr (Nat.factorial_pos N))) hpow
            _ = (N.factorial : ℝ) / β ^ N * (‖k‖ ^ N)⁻¹ := by rw [inv_div, mul_pow]; ring
        dsimp only [g]; rw [interfaceSpectralDensity_apply, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg hkpos.le _), abs_of_pos (Real.exp_pos _)]
        calc |interfaceSpectralDensityCoeff lam V η| * ‖k‖ ^ (1 - η) * Real.exp (-β * ‖k‖)
            ≤ |interfaceSpectralDensityCoeff lam V η| * ‖k‖ ^ (1 - η) *
                ((N.factorial : ℝ) / β ^ N * ‖k‖ ^ (-(N : ℝ))) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = |interfaceSpectralDensityCoeff lam V η| * ((N.factorial : ℝ) / β ^ N) *
                (‖k‖ ^ (1 - η) * ‖k‖ ^ (-(N : ℝ))) := by ring
          _ = |interfaceSpectralDensityCoeff lam V η| * ((N.factorial : ℝ) / β ^ N) *
                ‖k‖ ^ (-((N : ℝ) + η - 1)) := by
              rw [← Real.rpow_add hkpos]; congr 2; ring
  have hg_int : Integrable (fun k : E ↦ (g k : ℂ)) volume := hg_real_int.ofReal
  have hf_int : Integrable f volume := hg_int.comp_smul (by positivity : 2 * Real.pi ≠ 0)
  have hfinv_eq (r : E) : 𝓕⁻ f r = ((regularizedInterfaceCorrIntegral lam V η β r : ℝ) : ℂ) := by
    let J : ℂ := ∫ k : E, Complex.exp (Complex.I * (inner ℝ k r : ℂ)) * (g k : ℂ)
    have hval : 𝓕⁻ f r = (((2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * J := by
      rw [Real.fourierInv_eq']
      have heq : (fun w : E ↦ Complex.exp ((↑(2 * Real.pi * inner ℝ w r) * Complex.I)) • f w) =
          fun w : E ↦ (fun k : E ↦ Complex.exp (Complex.I * (inner ℝ k r : ℂ)) * (g k : ℂ))
            ((2 * Real.pi) • w) := funext fun w ↦ by
        dsimp only [f]
        rw [smul_eq_mul, real_inner_smul_left]
        congr 2; push_cast; ring
      rw [heq]; rw [Measure.integral_comp_smul_of_nonneg volume
        (fun k : E ↦ Complex.exp (Complex.I * (inner ℝ k r : ℂ)) * (g k : ℂ)) (2 * Real.pi)
        (hR := by positivity)]
      simp only [show Module.finrank ℝ E = d - 1 by simp [E]]
      rw [Complex.real_smul, Real.rpow_neg (by positivity), Real.rpow_natCast]
    have hconj : starRingEnd ℂ J = J := by
      rw [← integral_conj]
      refine (integral_congr_ae (ae_of_all _ fun k ↦ ?_)).trans
        (MeasureTheory.integral_comp (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E)
          (fun k ↦ Complex.exp (Complex.I * (inner ℝ k r : ℂ)) * (g k : ℂ)))
      have hnegk : (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) k = -k := rfl
      rw [hnegk]
      have hg_neg : g (-k) = g k := by
        simp only [g, interfaceSpectralDensity_apply, norm_neg]
      rw [hg_neg, inner_neg_left, Complex.ofReal_neg, mul_neg, map_mul, Complex.conj_ofReal,
        ← Complex.exp_conj, show starRingEnd ℂ (Complex.I * (inner ℝ k r : ℂ)) =
          -(Complex.I * (inner ℝ k r : ℂ)) by simp]
    have him0 : J.im = 0 := by
      have h1 := congrArg Complex.im hconj
      simp only [Complex.conj_im] at h1
      linarith
    have hJ_re : J = (J.re : ℂ) := Complex.ext rfl (by simp [him0])
    rw [hval, hJ_re, ← Complex.ofReal_mul, regularizedInterfaceCorrIntegral_def]
  have hCf_int : Integrable (𝓕 f) volume := by
    have hC_int := regularizedInterfaceCorrIntegral_integrable d hd lam V η β hη_lo hη_hi hβ
    have hneg_int : Integrable (fun r : E ↦
        ((regularizedInterfaceCorrIntegral lam V η β (-r) : ℝ) : ℂ)) volume :=
      (hC_int.comp_neg).ofReal
    refine hneg_int.congr (ae_of_all _ fun r ↦ ?_)
    rw [show r = -(-r) from (neg_neg r).symm, ← Real.fourierInv_eq_fourier_neg, neg_neg,
      hfinv_eq (-r)]
  have hf_cont0 : ContinuousAt f 0 := by
    have hsc : Continuous (fun w : E ↦ (2 * Real.pi) • w) := continuous_const_smul _
    have hn : Continuous (fun w : E ↦ ‖(2 * Real.pi) • w‖) := continuous_norm.comp hsc
    have hexp : Continuous (fun w : E ↦ Real.exp (-β * ‖(2 * Real.pi) • w‖)) :=
      Real.continuous_exp.comp (continuous_const.mul hn)
    have hpow : Continuous (fun w : E ↦ ‖(2 * Real.pi) • w‖ ^ (1 - η)) := by
      rcases hη_hi.eq_or_lt with rfl | hlt
      · simp only [sub_self, Real.rpow_zero]; exact continuous_const
      · exact hn.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hlt).le
    have hf_eq : f = fun w : E ↦
        ((interfaceSpectralDensityCoeff lam V η * ‖(2 * Real.pi) • w‖ ^ (1 - η) *
          Real.exp (-β * ‖(2 * Real.pi) • w‖) : ℝ) : ℂ) :=
      funext fun w ↦ by dsimp only [f, g]; rw [interfaceSpectralDensity_apply]
    have hcont : Continuous f := by
      rw [hf_eq]
      exact Complex.continuous_ofReal.comp ((continuous_const.mul hpow).mul hexp)
    exact hcont.continuousAt
  have hinv := hf_int.fourier_fourierInv_eq hCf_int hf_cont0
  have hLHS : 𝓕 (𝓕⁻ f) 0 =
      ((∫ r : E, regularizedInterfaceCorrIntegral lam V η β r : ℝ) : ℂ) := by
    rw [Real.fourier_eq']
    simp_rw [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul, hfinv_eq]
    have hC_int := regularizedInterfaceCorrIntegral_integrable d hd lam V η β hη_lo hη_hi hβ
    exact Complex.ofRealCLM.integral_comp_comm hC_int
  have hRHS : f 0 = ((if η = 1 then interfaceSpectralDensityCoeff lam V 1 else 0 : ℝ) : ℂ) := by
    dsimp only [f, g]
    rw [smul_zero, norm_zero, mul_zero, Real.exp_zero, mul_one, interfaceSpectralDensity_apply,
      norm_zero]
    split_ifs with h1
    · subst h1; simp
    · rw [Real.zero_rpow (sub_ne_zero.mpr (Ne.symm h1)), mul_zero, Complex.ofReal_zero]
  have hre := congrArg Complex.re (hLHS.symm.trans (hinv.trans hRHS))
  simpa using hre

end ZeroMode

/-! ### 4. Schwinger Identity and Class I (`-1 < η < 0`) Dipole Strict Positivity -/

section ClassIPositivity

private lemma integrableOn_Ioi_one_sub_exp_rpow :
    IntegrableOn (fun s : ℝ ↦ (1 - Real.exp (-s)) * s ^ (-(3 / 2 : ℝ))) (Ioi 0) := by
  let f : ℝ → ℝ := fun s ↦ (1 - Real.exp (-s)) * s ^ (-(3 / 2 : ℝ))
  have hf_meas : AEStronglyMeasurable f volume :=
    ((measurable_const.sub (Real.measurable_exp.comp measurable_id.neg)).mul
      (measurable_id.pow_const (-(3 / 2 : ℝ)))).aestronglyMeasurable
  have hnear : IntegrableOn f (Ioc 0 1) := by
    have hdom : IntegrableOn (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).1
    refine hdom.mono' hf_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h1s : 0 ≤ 1 - Real.exp (-s) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hs.1]))
    have hle : 1 - Real.exp (-s) ≤ s := by linarith [Real.add_one_le_exp (-s)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1s (Real.rpow_nonneg hs.1.le _))]
    calc (1 - Real.exp (-s)) * s ^ (-(3 / 2 : ℝ))
        ≤ s * s ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hs.1.le _)
      _ = s ^ (-(1 / 2 : ℝ)) := by
          conv_lhs => lhs; rw [← Real.rpow_one s]
          rw [← Real.rpow_add hs.1]; norm_num
  have hfar : IntegrableOn f (Ioi 1) := by
    have hdom := integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2 : ℝ)) < -1) one_pos
    refine hdom.mono' hf_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
    have h1s : 0 ≤ 1 - Real.exp (-s) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hle1 : 1 - Real.exp (-s) ≤ 1 := by linarith [Real.exp_pos (-s)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1s (Real.rpow_nonneg (by linarith) _))]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) hle1
  exact (hnear.union hfar).mono_set fun s hs ↦ by
    rcases le_or_gt s 1 with h | h
    · exact .inl ⟨hs, h⟩
    · exact .inr h

private lemma integral_Ioi_one_sub_exp_div_rpow :
    (∫ s in Ioi (0 : ℝ), (1 - Real.exp (-s)) * s ^ (-(3 / 2 : ℝ))) = 2 * √Real.pi := by
  let f : ℝ → ℝ := fun s ↦ (1 - Real.exp (-s)) * s ^ (-(3 / 2 : ℝ))
  let g : ℝ → ℝ := fun s ↦ Real.exp (-s) * s ^ (-(1 / 2 : ℝ))
  let F : ℝ → ℝ := fun s ↦ -2 * s ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-s))
  have hf_int : IntegrableOn f (Ioi 0) := integrableOn_Ioi_one_sub_exp_rpow
  have hg_meas : AEStronglyMeasurable g volume :=
    ((Real.measurable_exp.comp measurable_id.neg).mul
      (measurable_id.pow_const (-(1 / 2 : ℝ)))).aestronglyMeasurable
  have hg_int : IntegrableOn g (Ioi 0) := by
    have hnear : IntegrableOn g (Ioc 0 1) := by
      have hdom : IntegrableOn (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).1
      refine hdom.mono' hg_meas.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg hs.1.le _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hs.1.le _)
        (Real.exp_le_one_iff.mpr (by linarith [hs.1]))
    have hfar : IntegrableOn g (Ioi 1) := by
      have hdom := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(5 / 2 : ℝ)) < -1)
        one_pos).const_mul 2
      refine hdom.mono' hg_meas.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
      have hs0 : 0 < s := by linarith
      have hexp : Real.exp (-s) ≤ 2 * s ^ (-2 : ℝ) := by
        have hpow := Real.pow_div_factorial_le_exp s hs0.le 2
        have h1 : Real.exp (-s) = (Real.exp s)⁻¹ := by rw [← Real.exp_neg]
        rw [h1, Real.rpow_neg hs0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        calc (Real.exp s)⁻¹ ≤ (s ^ 2 / ↑(Nat.factorial 2))⁻¹ :=
              inv_anti₀ (div_pos (sq_pos_of_pos hs0) (by positivity)) hpow
          _ = 2 * (s ^ 2)⁻¹ := by norm_num [Nat.factorial]; ring
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg hs0.le _))]
      calc Real.exp (-s) * s ^ (-(1 / 2 : ℝ))
          ≤ (2 * s ^ (-2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hs0.le _)
        _ = 2 * (s ^ (-2 : ℝ) * s ^ (-(1 / 2 : ℝ))) := by ring
        _ = 2 * s ^ (-(5 / 2 : ℝ)) := by rw [← Real.rpow_add hs0]; norm_num
    exact (hnear.union hfar).mono_set fun s hs ↦ by
      rcases le_or_gt s 1 with h | h <;> [exact .inl ⟨hs, h⟩; exact .inr h]
  have hg_val : ∫ s in Ioi (0 : ℝ), g s = √Real.pi := by
    rw [← Real.Gamma_one_half_eq, Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 2)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    dsimp only [g]; norm_num
  have hF_deriv (s : ℝ) (hs : 0 < s) : HasDerivAt F (f s - 2 * g s) s := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ -2 * t ^ (-(1 / 2 : ℝ))) (s ^ (-(3 / 2 : ℝ))) s := by
      have h0 := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hs.ne')).const_mul (-2)
      refine h0.congr_deriv ?_; ring_nf
    have hd2 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-s)) s := by
      have h0 := (hasDerivAt_id s).neg.exp.const_sub 1
      refine h0.congr_deriv ?_; simp
    refine (hd1.mul hd2).congr_deriv ?_
    dsimp only [f, g]; ring
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have ha_pos (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hab (n : ℕ) : a n ≤ b n := by
    dsimp [a, b]
    calc ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      _ ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hFTC (n : ℕ) : ∫ s in a n..b n, f s = (F (b n) - F (a n)) + 2 * ∫ s in a n..b n, g s := by
    have hsub_set : Ioc (a n) (b n) ⊆ Ioi (0 : ℝ) := fun x hx ↦ (ha_pos n).trans hx.1
    have hf_ii : IntervalIntegrable f volume (a n) (b n) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hab n)).mpr (hf_int.mono_set hsub_set)
    have hg_ii : IntervalIntegrable g volume (a n) (b n) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hab n)).mpr (hg_int.mono_set hsub_set)
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
      rw [Set.uIcc_of_le (hab n)] at hs
      exact hF_deriv s (lt_of_lt_of_le (ha_pos n) hs.1)) (hf_ii.sub (hg_ii.const_mul 2))
    rw [intervalIntegral.integral_sub hf_ii (hg_ii.const_mul 2),
      intervalIntegral.integral_const_mul] at hsub
    linarith
  have hlim_seq {h : ℝ → ℝ} (hh : IntegrableOn h (Ioi 0)) :
      Tendsto (fun n : ℕ ↦ ∫ s in a n..b n, h s) atTop (𝓝 (∫ s in Ioi (0 : ℝ), h s)) := by
    have heq (n : ℕ) : ∫ s in a n..b n, h s =
        ∫ s in Ioi (0 : ℝ), (Ioc (a n) (b n)).indicator h s := by
      rw [intervalIntegral.integral_of_le (hab n)]
      symm
      rw [setIntegral_indicator measurableSet_Ioc,
        inter_eq_self_of_subset_right
          (show Ioc (a n) (b n) ⊆ Ioi 0 from fun _ hx ↦ (ha_pos n).trans hx.1)]
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖h s‖)
      (fun n ↦ (hh.aestronglyMeasurable.indicator measurableSet_Ioc)) hh.norm
      (fun n ↦ ae_of_all _ fun s ↦ ?_) ?_
    · by_cases hs : s ∈ Ioc (a n) (b n) <;> simp [hs]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hs
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt s
      refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun n hn ↦ ?_
      have h1 : a n < s := by
        dsimp [a]; rw [inv_eq_one_div]
        exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by
          exact_mod_cast (by linarith [le_max_left N₁ N₂] : N₁ + 1 ≤ n + 1))) hN₁
      have h2 : s ≤ b n := by
        dsimp [b]
        exact hN₂.le.trans (by exact_mod_cast (by linarith [le_max_right N₁ N₂] : N₂ ≤ n + 1))
      exact Set.indicator_of_mem (show s ∈ Ioc (a n) (b n) from ⟨h1, h2⟩) h
  have hFa : Tendsto (fun n : ℕ ↦ F (a n)) atTop (𝓝 0) := by
    have hnorm (n : ℕ) : ‖F (a n)‖ ≤ 2 * (a n) ^ (1 / 2 : ℝ) := by
      have h1a : 0 ≤ 1 - Real.exp (-a n) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [ha_pos n]))
      have hle : 1 - Real.exp (-a n) ≤ a n := by linarith [Real.add_one_le_exp (-a n)]
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_two,
        abs_of_nonneg (Real.rpow_nonneg (ha_pos n).le _), abs_of_nonneg h1a]
      calc 2 * (a n) ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-a n))
          ≤ 2 * (a n) ^ (-(1 / 2 : ℝ)) * a n :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 2 * (a n) ^ (1 / 2 : ℝ) := by
            rw [mul_assoc]; conv_lhs => rhs; rhs; rw [← Real.rpow_one (a n)]
            rw [← Real.rpow_add (ha_pos n)]; norm_num
    have ha_lim : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun n ↦ by
      simp [a, one_div])
    have hrpow : Tendsto (fun n : ℕ ↦ 2 * (a n) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa using ((ha_lim.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))).const_mul 2)
    exact squeeze_zero_norm hnorm hrpow
  have hFb : Tendsto (fun n : ℕ ↦ F (b n)) atTop (𝓝 0) := by
    have hnorm (n : ℕ) : ‖F (b n)‖ ≤ 2 * (b n) ^ (-(1 / 2 : ℝ)) := by
      have hb_pos : 0 < b n := by dsimp [b]; positivity
      have h1b : 0 ≤ 1 - Real.exp (-b n) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      have hle1 : 1 - Real.exp (-b n) ≤ 1 := by linarith [Real.exp_pos (-b n)]
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_two,
        abs_of_nonneg (Real.rpow_nonneg (by positivity) _), abs_of_nonneg h1b]
      calc 2 * (b n) ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-b n))
          ≤ 2 * (b n) ^ (-(1 / 2 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = 2 * (b n) ^ (-(1 / 2 : ℝ)) := mul_one _
    have hb_lim : Tendsto b atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hrpow : Tendsto (fun n : ℕ ↦ 2 * (b n) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        hb_lim).const_mul 2
    exact squeeze_zero_norm hnorm hrpow
  have hR_lim : Tendsto (fun n : ℕ ↦ (F (b n) - F (a n)) + 2 * ∫ s in a n..b n, g s) atTop
      (𝓝 (0 - 0 + 2 * √Real.pi)) :=
    (hFb.sub hFa).add (by simpa [hg_val] using (hlim_seq hg_int).const_mul 2)
  simpa using tendsto_nhds_unique (hlim_seq hf_int) (hR_lim.congr fun n ↦ (hFTC n).symm)

private lemma integral_Ioi_one_sub_exp_mul {a : ℝ} (ha : 0 ≤ a) :
    (∫ s in Ioi (0 : ℝ), (1 - Real.exp (-s * a)) * s ^ (-(3 / 2 : ℝ))) = 2 * √Real.pi * √a := by
  rcases ha.eq_or_lt with rfl | hpos
  · simp
  · have hcomp := integral_comp_mul_left_Ioi (fun u : ℝ ↦ (1 - Real.exp (-u)) * u ^ (-(3 / 2 : ℝ)))
      0 hpos
    rw [mul_zero] at hcomp
    have hcongr : (∫ s in Ioi (0 : ℝ), (1 - Real.exp (-s * a)) * s ^ (-(3 / 2 : ℝ))) =
        ∫ s in Ioi (0 : ℝ), a ^ (3 / 2 : ℝ) *
          ((1 - Real.exp (-(a * s))) * (a * s) ^ (-(3 / 2 : ℝ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      rw [Real.mul_rpow hpos.le hs.le, neg_mul, mul_comm s a]
      calc (1 - Real.exp (-(a * s))) * s ^ (-(3 / 2 : ℝ))
          = 1 * ((1 - Real.exp (-(a * s))) * s ^ (-(3 / 2 : ℝ))) := (one_mul _).symm
        _ = (a ^ (3 / 2 : ℝ) * a ^ (-(3 / 2 : ℝ))) *
              ((1 - Real.exp (-(a * s))) * s ^ (-(3 / 2 : ℝ))) := by
            rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero]
        _ = _ := by ring
    rw [hcongr, integral_const_mul, hcomp, smul_eq_mul, integral_Ioi_one_sub_exp_div_rpow]
    calc a ^ (3 / 2 : ℝ) * (a⁻¹ * (2 * √Real.pi))
        = 2 * √Real.pi * (a ^ (3 / 2 : ℝ) * a ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
      _ = 2 * √Real.pi * a ^ (3 / 2 + -1 : ℝ) := by rw [← Real.rpow_add hpos]
      _ = 2 * √Real.pi * √a := by congr 1; norm_num; exact (Real.sqrt_eq_rpow a).symm

private lemma integrable_spectral_exp_mul (m : ℕ) (hm : 1 ≤ m) (lam V η β : ℝ) (hηm : η < m + 1)
    (hβ : 0 < β) :
    Integrable (fun k : EuclideanSpace ℝ (Fin m) ↦
      interfaceSpectralDensity lam V η k * Real.exp (-β * ‖k‖)) volume := by
  let E := EuclideanSpace ℝ (Fin m)
  let N : ℕ := m + 2 + Nat.ceil |η|
  have hN_gt : (m : ℝ) < (N : ℝ) + η - 1 := by
    have hceil : |η| ≤ (Nat.ceil |η| : ℝ) := Nat.le_ceil _
    have hsub : -|η| ≤ η := neg_abs_le _
    dsimp [N]; push_cast; linarith
  have hmeas : Measurable (fun k : E ↦
      interfaceSpectralDensity lam V η k * Real.exp (-β * ‖k‖)) := by
    have heq : (fun k : E ↦ interfaceSpectralDensity lam V η k * Real.exp (-β * ‖k‖)) =
        fun k : E ↦ interfaceSpectralDensityCoeff lam V η * ‖k‖ ^ (1 - η) * Real.exp (-β * ‖k‖) :=
      funext fun k ↦ by rw [interfaceSpectralDensity_apply]
    rw [heq]
    exact (measurable_const.mul (measurable_norm.pow_const (1 - η))).mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_norm))
  refine integrable_of_norm_bounds hm (q := η - 1) (p := (N : ℝ) + η - 1) one_pos
    (abs_nonneg (interfaceSpectralDensityCoeff lam V η))
    (mul_nonneg (abs_nonneg (interfaceSpectralDensityCoeff lam V η))
      (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ.le N)))
    (by linarith) hN_gt hmeas.aestronglyMeasurable
    (fun k _ _ ↦ by
      rw [interfaceSpectralDensity_apply, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg k) _), abs_of_pos (Real.exp_pos _)]
      calc |interfaceSpectralDensityCoeff lam V η| * ‖k‖ ^ (1 - η) * Real.exp (-β * ‖k‖)
          ≤ |interfaceSpectralDensityCoeff lam V η| * ‖k‖ ^ (1 - η) * 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _))) (by positivity)
        _ = |interfaceSpectralDensityCoeff lam V η| * ‖k‖ ^ (-(η - 1)) := by
            rw [mul_one]; congr 2; ring)
    fun k hk ↦ by
      have hkpos : 0 < ‖k‖ := lt_of_lt_of_le one_pos hk
      have hexp_le : Real.exp (-β * ‖k‖) ≤ (N.factorial : ℝ) / β ^ N * ‖k‖ ^ (-(N : ℝ)) := by
        have hpow := Real.pow_div_factorial_le_exp (β * ‖k‖) (by positivity) N
        have h1 : Real.exp (-β * ‖k‖) = (Real.exp (β * ‖k‖))⁻¹ := by
          rw [← Real.exp_neg]; ring_nf
        rw [h1, Real.rpow_neg hkpos.le, Real.rpow_natCast]
        calc (Real.exp (β * ‖k‖))⁻¹
            ≤ ((β * ‖k‖) ^ N / (N.factorial : ℝ))⁻¹ :=
              inv_anti₀ (div_pos (pow_pos (by positivity) N)
                (Nat.cast_pos.mpr (Nat.factorial_pos N))) hpow
          _ = (N.factorial : ℝ) / β ^ N * (‖k‖ ^ N)⁻¹ := by rw [inv_div, mul_pow]; ring
      rw [interfaceSpectralDensity_apply, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hkpos.le _), abs_of_pos (Real.exp_pos _)]
      calc |interfaceSpectralDensityCoeff lam V η| * ‖k‖ ^ (1 - η) * Real.exp (-β * ‖k‖)
          ≤ |interfaceSpectralDensityCoeff lam V η| * ‖k‖ ^ (1 - η) *
              ((N.factorial : ℝ) / β ^ N * ‖k‖ ^ (-(N : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = |interfaceSpectralDensityCoeff lam V η| * ((N.factorial : ℝ) / β ^ N) *
              (‖k‖ ^ (1 - η) * ‖k‖ ^ (-(N : ℝ))) := by ring
        _ = |interfaceSpectralDensityCoeff lam V η| * ((N.factorial : ℝ) / β ^ N) *
              ‖k‖ ^ (-((N : ℝ) + η - 1)) := by
            rw [← Real.rpow_add hkpos]; congr 2; ring

/-- Gaussian-mollified spectral evaluation: for all `2 ≤ d`, `-1 < η < d`, `0 < β`, `0 < s`,
`∫ r : ℝ^{d-1}, exp(-s * ‖r‖^2) * C^R_{xx}(0, r; β)` equals its positive Gaussian-damped
Fourier integral. -/
theorem gaussian_mollified_corr_integral_eq (d : ℕ) (hd : 2 ≤ d) (lam V η β s : ℝ)
    (_hη_lo : -1 < η) (hη_hi : η < d) (hβ : 0 < β) (hs : 0 < s) :
    (∫ r : EuclideanSpace ℝ (Fin (d - 1)),
        Real.exp (-s * ‖r‖ ^ 2) * regularizedInterfaceCorrIntegral lam V η β r) =
      (2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) * (Real.pi / s) ^ (((d - 1 : ℕ) : ℝ) / 2) *
        ∫ k : EuclideanSpace ℝ (Fin (d - 1)),
          interfaceSpectralDensity lam V η k * Real.exp (-β * ‖k‖ - ‖k‖ ^ 2 / (4 * s)) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  have hm : 1 ≤ d - 1 := by omega
  have hηm : η < ((d - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  let g : E → ℝ := fun k ↦ interfaceSpectralDensity lam V η k * Real.exp (-β * ‖k‖)
  have hg_int : Integrable (fun k : E ↦ (g k : ℂ)) volume :=
    (integrable_spectral_exp_mul (d - 1) hm lam V η β hηm hβ).ofReal
  have hexp_int : Integrable (fun r : E ↦ Real.exp (-s * ‖r‖ ^ 2)) volume := by
    have hg0 := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E)
      (show 0 < (s : ℂ).re from hs) 0 0).norm
    refine hg0.congr (ae_of_all _ fun r ↦ ?_)
    dsimp only
    rw [Complex.norm_exp, zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  let hfun : E → E → ℂ := fun r k ↦ ((Real.exp (-s * ‖r‖ ^ 2) : ℝ) : ℂ) *
    (Complex.exp (Complex.I * (inner ℝ k r : ℂ)) * (g k : ℂ))
  have hH_meas : AEStronglyMeasurable (Function.uncurry hfun) (volume.prod volume) := by
    have hm1 : Measurable (fun p : E × E ↦ ((Real.exp (-s * ‖p.1‖ ^ 2) : ℝ) : ℂ)) :=
      Complex.measurable_ofReal.comp ((Real.measurable_exp.comp
        (measurable_const.mul ((measurable_norm.comp measurable_fst).pow_const 2))))
    have hm2 : Measurable (fun p : E × E ↦ Complex.exp (Complex.I * (inner ℝ p.2 p.1 : ℂ))) :=
      Complex.measurable_exp.comp (measurable_const.mul
        (Complex.measurable_ofReal.comp (continuous_inner.comp
          (continuous_snd.prodMk continuous_fst)).measurable))
    have hm3 : Measurable (fun p : E × E ↦ (g p.2 : ℂ)) := by
      have heq : (fun p : E × E ↦ (g p.2 : ℂ)) = fun p : E × E ↦
          ((interfaceSpectralDensityCoeff lam V η * ‖p.2‖ ^ (1 - η) *
            Real.exp (-β * ‖p.2‖) : ℝ) : ℂ) :=
        funext fun p ↦ by dsimp only [g]; rw [interfaceSpectralDensity_apply]
      rw [heq]
      exact Complex.continuous_ofReal.measurable.comp
        (((measurable_const.mul (measurable_norm.pow_const (1 - η))).mul
          (Real.measurable_exp.comp (measurable_const.mul measurable_norm))).comp measurable_snd)
    exact (hm1.mul (hm2.mul hm3)).aestronglyMeasurable
  have hH_int : Integrable (Function.uncurry hfun) (volume.prod volume) := by
    have hdom : Integrable (fun p : E × E ↦ Real.exp (-s * ‖p.1‖ ^ 2) * |g p.2|)
        (volume.prod volume) :=
      hexp_int.mul_prod hg_int.norm |>.congr (ae_of_all _ fun p ↦ by simp)
    refine hdom.mono' hH_meas (ae_of_all _ fun p ↦ ?_)
    rw [Function.uncurry_apply_pair, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      one_mul, Real.norm_eq_abs]
  have hswap := MeasureTheory.integral_integral_swap hH_int
  have hr_int : Integrable (fun r : E ↦ ∫ k : E, hfun r k) volume := hH_int.integral_prod_left
  have hre_out : (∫ r : E, (∫ k : E, hfun r k)).re = ∫ r : E, (∫ k : E, hfun r k).re :=
    (Complex.reCLM.integral_comp_comm hr_int).symm
  have hinner_r (r : E) : (∫ k : E, hfun r k).re =
      (2 * Real.pi) ^ ((d - 1 : ℕ) : ℝ) * (Real.exp (-s * ‖r‖ ^ 2) *
        regularizedInterfaceCorrIntegral lam V η β r) := by
    have hmul : ∫ k : E, hfun r k = ((Real.exp (-s * ‖r‖ ^ 2) : ℝ) : ℂ) *
        ∫ k : E, Complex.exp (Complex.I * (inner ℝ k r : ℂ)) * (g k : ℂ) := by
      dsimp only [hfun]; rw [← integral_const_mul]
    rw [hmul, Complex.re_ofReal_mul, regularizedInterfaceCorrIntegral_def]
    have h2pi : (2 * Real.pi) ^ ((d - 1 : ℕ) : ℝ) * (2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) = 1 := by
      rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
    calc Real.exp (-s * ‖r‖ ^ 2) *
          (∫ k : E, Complex.exp (Complex.I * (inner ℝ k r : ℂ)) * (g k : ℂ)).re
        = (2 * Real.pi) ^ ((d - 1 : ℕ) : ℝ) * (2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) *
            (Real.exp (-s * ‖r‖ ^ 2) * (∫ k : E, Complex.exp (Complex.I * (inner ℝ k r : ℂ)) *
              (g k : ℂ)).re) := by rw [h2pi, one_mul]
      _ = _ := by ring
  have hinner_k (k : E) : ∫ r : E, hfun r k =
      ((g k * (Real.pi / s) ^ (((d - 1 : ℕ) : ℝ) / 2) * Real.exp (-‖k‖ ^ 2 / (4 * s)) : ℝ) :
        ℂ) := by
    have heq : (fun r : E ↦ hfun r k) = fun r ↦ (g k : ℂ) *
        Complex.exp (-(s : ℂ) * (‖r‖ : ℂ) ^ 2 + Complex.I * (inner ℝ k r : ℂ)) := funext fun r ↦ by
      dsimp only [hfun]
      rw [Complex.exp_add, show (-(s : ℂ) * (‖r‖ : ℂ) ^ 2) = ((-s * ‖r‖ ^ 2 : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_exp]
      ring
    rw [heq, integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add
      (show 0 < (s : ℂ).re from hs) Complex.I k]
    rw [show Module.finrank ℝ E = d - 1 by simp [E]]
    have hpow : (((Real.pi : ℂ) / (s : ℂ)) ^ (((d - 1 : ℕ) : ℂ) / 2)) =
        (((Real.pi / s) ^ (((d - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
      congr 1; push_cast; rfl
    have hexp : Complex.exp (Complex.I ^ 2 * (‖k‖ : ℂ) ^ 2 / (4 * (s : ℂ))) =
        ((Real.exp (-‖k‖ ^ 2 / (4 * s)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp, Complex.I_sq]; congr 1; push_cast; ring
    rw [hpow, hexp]; push_cast; ring
  have hL : (∫ r : E, (∫ k : E, hfun r k).re) = (2 * Real.pi) ^ ((d - 1 : ℕ) : ℝ) *
      ∫ r : E, Real.exp (-s * ‖r‖ ^ 2) * regularizedInterfaceCorrIntegral lam V η β r := by
    simp_rw [hinner_r, integral_const_mul]
  have hR : (∫ k : E, ∫ r : E, hfun r k).re = (Real.pi / s) ^ (((d - 1 : ℕ) : ℝ) / 2) *
      ∫ k : E, interfaceSpectralDensity lam V η k * Real.exp (-β * ‖k‖ - ‖k‖ ^ 2 / (4 * s)) := by
    simp_rw [hinner_k]
    have hR_int : Integrable (fun k : E ↦ ((g k * (Real.pi / s) ^ (((d - 1 : ℕ) : ℝ) / 2) *
        Real.exp (-‖k‖ ^ 2 / (4 * s)) : ℝ) : ℂ)) volume :=
      hH_int.integral_prod_right.congr (ae_of_all _ fun k ↦ hinner_k k)
    have hre_k : (∫ k : E, ((g k * (Real.pi / s) ^ (((d - 1 : ℕ) : ℝ) / 2) *
        Real.exp (-‖k‖ ^ 2 / (4 * s)) : ℝ) : ℂ)).re =
        ∫ k : E, g k * (Real.pi / s) ^ (((d - 1 : ℕ) : ℝ) / 2) *
          Real.exp (-‖k‖ ^ 2 / (4 * s)) := by
      have hcomm := (Complex.reCLM.integral_comp_comm hR_int).symm
      change (∫ k : E, ((g k * (Real.pi / s) ^ (((d - 1 : ℕ) : ℝ) / 2) *
          Real.exp (-‖k‖ ^ 2 / (4 * s)) : ℝ) : ℂ)).re = _ at hcomm
      refine hcomm.trans (integral_congr_ae (ae_of_all _ fun k ↦ ?_))
      exact Complex.ofReal_re _
    rw [hre_k]
    have hpull : (fun k : E ↦ g k * (Real.pi / s) ^ (((d - 1 : ℕ) : ℝ) / 2) *
        Real.exp (-‖k‖ ^ 2 / (4 * s))) = fun k ↦ (Real.pi / s) ^ (((d - 1 : ℕ) : ℝ) / 2) *
          (interfaceSpectralDensity lam V η k * Real.exp (-β * ‖k‖ - ‖k‖ ^ 2 / (4 * s))) :=
      funext fun k ↦ by
        dsimp only [g]
        rw [sub_eq_add_neg, neg_div, Real.exp_add]; ring
    rw [hpull, integral_const_mul]
  have hmain := congrArg Complex.re hswap
  rw [← hre_out] at hL
  rw [hL, hR] at hmain
  have hpos : (2 * Real.pi) ^ ((d - 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmain' := (eq_inv_mul_iff_mul_eq₀ hpos).mpr hmain
  rw [← Real.rpow_neg (by positivity), ← mul_assoc] at hmain'
  exact hmain'

/-- Strict positivity of the Gaussian-mollified correlation integral for `lam > 0`, `V ≠ 0`. -/
theorem gaussian_mollified_corr_integral_pos (d : ℕ) (hd : 2 ≤ d) {lam V η β s : ℝ}
    (hlam : 0 < lam) (hV : V ≠ 0) (hη_lo : -1 < η) (hη_hi : η < d) (hβ : 0 < β) (hs : 0 < s) :
    0 < ∫ r : EuclideanSpace ℝ (Fin (d - 1)),
      Real.exp (-s * ‖r‖ ^ 2) * regularizedInterfaceCorrIntegral lam V η β r := by
  rw [gaussian_mollified_corr_integral_eq d hd lam V η β s hη_lo hη_hi hβ hs]
  refine mul_pos (by positivity) ?_
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let F : E → ℝ := fun k ↦
    interfaceSpectralDensity lam V η k * Real.exp (-β * ‖k‖ - ‖k‖ ^ 2 / (4 * s))
  have hm : 1 ≤ d - 1 := by omega
  have hηm : η < ((d - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  have hg_int : Integrable (fun k : E ↦
      interfaceSpectralDensity lam V η k * Real.exp (-β * ‖k‖)) volume :=
    integrable_spectral_exp_mul (d - 1) hm lam V η β hηm hβ
  have hF_meas : AEStronglyMeasurable F volume := by
    have hm1 : Measurable (fun k : E ↦ interfaceSpectralDensity lam V η k) := by
      simp_rw [interfaceSpectralDensity_apply]
      exact measurable_const.mul (measurable_norm.pow_const (1 - η))
    have hm2 : Measurable (fun k : E ↦ Real.exp (-β * ‖k‖ - ‖k‖ ^ 2 / (4 * s))) :=
      (Real.measurable_exp.comp ((measurable_const.mul measurable_norm).sub
        ((measurable_norm.pow_const 2).div_const (4 * s))))
    exact (hm1.mul hm2).aestronglyMeasurable
  have hF_nonneg : ∀ k : E, 0 ≤ F k := fun k ↦ by
    dsimp only [F]; rw [interfaceSpectralDensity_apply]
    exact mul_nonneg (mul_nonneg (interfaceSpectralDensityCoeff_pos hlam hV hη_lo).le
      (Real.rpow_nonneg (norm_nonneg k) _)) (Real.exp_pos _).le
  have hF_int : Integrable F volume := by
    refine hg_int.mono' hF_meas (ae_of_all _ fun k ↦ ?_)
    rw [Real.norm_of_nonneg (hF_nonneg k)]
    dsimp only [F]
    rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg (by
      rw [interfaceSpectralDensity_apply]
      exact mul_nonneg (interfaceSpectralDensityCoeff_pos hlam hV hη_lo).le
        (Real.rpow_nonneg (norm_nonneg k) _)) (Real.exp_pos _).le)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg ‖k‖)
        (mul_pos (by norm_num) hs).le)))
  rw [← setIntegral_univ]
  change 0 < ∫ k in (univ : Set E), F k ∂volume
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hF_nonneg) hF_int.integrableOn]
  let k₀ : E := (EuclideanSpace.equiv (Fin (d - 1)) ℝ).symm (fun _ ↦ 1)
  have hk₀_norm : 1 ≤ ‖k₀‖ := by
    have hsq : (1 : ℝ) ≤ ‖k₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : Fin (d - 1), ‖k₀ i‖ ^ 2 = ((d - 1 : ℕ) : ℝ) := by
        simp [k₀]
      rw [hsum]
      exact_mod_cast hm
    nlinarith [norm_nonneg k₀]
  have hball_sub : Metric.ball k₀ (1 / 2) ⊆ Function.support F ∩ univ := fun k hk ↦ ⟨by
    change F k ≠ 0
    have hnorm_pos : 0 < ‖k‖ := by
      have htri : ‖k₀‖ - ‖k‖ ≤ ‖k₀ - k‖ := norm_sub_norm_le k₀ k
      have hdist : ‖k₀ - k‖ < 1 / 2 := by
        rw [← dist_eq_norm, dist_comm]; exact Metric.mem_ball.mp hk
      linarith
    dsimp only [F]; rw [interfaceSpectralDensity_apply]
    exact (mul_pos (mul_pos (interfaceSpectralDensityCoeff_pos hlam hV hη_lo)
      (Real.rpow_pos_of_pos hnorm_pos _)) (Real.exp_pos _)).ne', mem_univ k⟩
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume k₀ (by norm_num))
    (measure_mono hball_sub)

/-- **Class I dipole strict positivity (`-1 < η < 0`)**: for all `2 ≤ d`, `0 < lam`, `V ≠ 0`,
`-1 < η < 0`, and `0 < β`,
`0 < - ∫ r : ℝ^{d-1}, ‖r‖ * C^R_{xx}(0, r; β)`. -/
theorem neg_integral_norm_mul_regularizedInterfaceCorrIntegral_pos (d : ℕ) (hd : 2 ≤ d)
    {lam V η β : ℝ} (hlam : 0 < lam) (hV : V ≠ 0) (hη_lo : -1 < η) (hη_hi : η < 0)
    (hβ : 0 < β) :
    0 < - ∫ r : EuclideanSpace ℝ (Fin (d - 1)),
      ‖r‖ * regularizedInterfaceCorrIntegral lam V η β r := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  have hηd : η < d := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let phi : E → ℝ → ℝ := fun r s ↦ (1 - Real.exp (-s * ‖r‖ ^ 2)) * s ^ (-(3 / 2 : ℝ)) *
    regularizedInterfaceCorrIntegral lam V η β r
  have hφ_meas : AEStronglyMeasurable (Function.uncurry phi) (volume.prod ν) := by
    have hm1 : Measurable (fun p : E × ℝ ↦ (1 - Real.exp (-p.2 * ‖p.1‖ ^ 2)) *
        p.2 ^ (-(3 / 2 : ℝ))) :=
      (measurable_const.sub (Real.measurable_exp.comp ((measurable_snd.neg).mul
        ((measurable_norm.comp measurable_fst).pow_const 2)))).mul
        (measurable_snd.pow_const (-(3 / 2 : ℝ)))
    have hm2 : Measurable (fun p : E × ℝ ↦ regularizedInterfaceCorrIntegral lam V η β p.1) :=
      (continuous_regularizedInterfaceCorrIntegral d hd lam V η β hηd hβ).measurable.comp
        measurable_fst
    exact (hm1.mul hm2).aestronglyMeasurable
  have hinner_norm (r : E) : (∫ s : ℝ, ‖phi r s‖ ∂ν) =
      2 * √Real.pi * |‖r‖ * regularizedInterfaceCorrIntegral lam V η β r| := by
    have heq : (fun s : ℝ ↦ ‖phi r s‖) =ᵐ[ν] fun s ↦
        |regularizedInterfaceCorrIntegral lam V η β r| *
          ((1 - Real.exp (-s * ‖r‖ ^ 2)) * s ^ (-(3 / 2 : ℝ))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have h1s : 0 ≤ 1 - Real.exp (-s * ‖r‖ ^ 2) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (sq_nonneg _)))
      dsimp only [phi]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1s,
        abs_of_nonneg (Real.rpow_nonneg hs.le _)]
      ring
    rw [integral_congr_ae heq, integral_const_mul]
    change |regularizedInterfaceCorrIntegral lam V η β r| *
        ∫ s in Ioi (0 : ℝ), (1 - Real.exp (-s * ‖r‖ ^ 2)) * s ^ (-(3 / 2 : ℝ)) = _
    rw [integral_Ioi_one_sub_exp_mul (sq_nonneg ‖r‖), Real.sqrt_sq (norm_nonneg r),
      abs_mul, abs_norm]
    ring
  have hinner_int (r : E) : Integrable (fun s : ℝ ↦ phi r s) ν := by
    let a := ‖r‖ ^ 2
    have hm_sub : Measurable (fun s : ℝ ↦ (1 - Real.exp (-s * a)) * s ^ (-(3 / 2 : ℝ))) :=
      (measurable_const.sub (Real.measurable_exp.comp (measurable_id.neg.mul_const a))).mul
        (measurable_id.pow_const (-(3 / 2 : ℝ)))
    have hI : IntegrableOn (fun s : ℝ ↦ (1 - Real.exp (-s * a)) * s ^ (-(3 / 2 : ℝ)))
        (Ioi 0) := by
      have hnear : IntegrableOn (fun s : ℝ ↦ (1 - Real.exp (-s * a)) * s ^ (-(3 / 2 : ℝ)))
          (Ioc 0 1) := by
        have hdom : IntegrableOn (fun s : ℝ ↦ a * s ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
          (intervalIntegral.intervalIntegrable_rpow'
            (by norm_num : (-1 : ℝ) < -(1 / 2))).1.const_mul a
        refine hdom.mono' hm_sub.aestronglyMeasurable.restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have h1s : 0 ≤ 1 - Real.exp (-s * a) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (by linarith [hs.1]) (sq_nonneg _)))
        have hle : 1 - Real.exp (-s * a) ≤ s * a := by linarith [Real.add_one_le_exp (-s * a)]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1s (Real.rpow_nonneg hs.1.le _))]
        calc (1 - Real.exp (-s * a)) * s ^ (-(3 / 2 : ℝ))
            ≤ (s * a) * s ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hs.1.le _)
          _ = a * (s ^ (1 : ℝ) * s ^ (-(3 / 2 : ℝ))) := by rw [Real.rpow_one]; ring
          _ = a * s ^ (-(1 / 2 : ℝ)) := by
              rw [← Real.rpow_add hs.1]; congr 2; norm_num
      have hfar : IntegrableOn (fun s : ℝ ↦ (1 - Real.exp (-s * a)) * s ^ (-(3 / 2 : ℝ)))
          (Ioi 1) := by
        have hdom := integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2 : ℝ)) < -1) one_pos
        refine hdom.mono' hm_sub.aestronglyMeasurable.restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
        have h1s : 0 ≤ 1 - Real.exp (-s * a) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
            (sq_nonneg _)))
        have hle1 : 1 - Real.exp (-s * a) ≤ 1 := by linarith [Real.exp_pos (-s * a)]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1s (Real.rpow_nonneg (by linarith) _))]
        exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) hle1
      exact (hnear.union hfar).mono_set fun s hs ↦ by
        rcases le_or_gt s 1 with h | h <;> [exact .inl ⟨hs, h⟩; exact .inr h]
    exact (Integrable.mul_const hI (regularizedInterfaceCorrIntegral lam V η β r)).congr
      (ae_of_all _ fun s ↦ by dsimp only [phi, a])
  have hnorm_int : Integrable (fun r : E ↦ ∫ s : ℝ, ‖phi r s‖ ∂ν) volume := by
    simp_rw [hinner_norm]
    exact (integrable_norm_mul_regularizedInterfaceCorrIntegral d hd lam V η β hη_lo hη_hi
      hβ).norm.const_mul (2 * √Real.pi)
  have hφ_int : Integrable (Function.uncurry phi) (volume.prod ν) :=
    (MeasureTheory.integrable_prod_iff hφ_meas).mpr ⟨ae_of_all _ hinner_int, hnorm_int⟩
  have hswap := MeasureTheory.integral_integral_swap hφ_int
  have hC_int := regularizedInterfaceCorrIntegral_integrable d hd lam V η β hη_lo
    (by linarith : η ≤ 1) hβ
  have hC_zero : (∫ r : E, regularizedInterfaceCorrIntegral lam V η β r) = 0 := by
    rw [integral_regularizedInterfaceCorrIntegral_eq d hd lam V η β hη_lo
      (by linarith : η ≤ 1) hβ]
    simp [(by linarith : η ≠ 1)]
  have hLHS : (∫ r : E, ∫ s : ℝ, phi r s ∂ν) =
      2 * √Real.pi * ∫ r : E, ‖r‖ * regularizedInterfaceCorrIntegral lam V η β r := by
    have hinner_eq (r : E) : (∫ s : ℝ, phi r s ∂ν) =
        2 * √Real.pi * (‖r‖ * regularizedInterfaceCorrIntegral lam V η β r) := by
      have heq : (fun s : ℝ ↦ phi r s) = fun s ↦ regularizedInterfaceCorrIntegral lam V η β r *
          ((1 - Real.exp (-s * ‖r‖ ^ 2)) * s ^ (-(3 / 2 : ℝ))) := funext fun s ↦ by
        dsimp only [phi]; ring
      rw [heq, integral_const_mul]
      change regularizedInterfaceCorrIntegral lam V η β r *
          ∫ s in Ioi (0 : ℝ), (1 - Real.exp (-s * ‖r‖ ^ 2)) * s ^ (-(3 / 2 : ℝ)) = _
      rw [integral_Ioi_one_sub_exp_mul (sq_nonneg ‖r‖), Real.sqrt_sq (norm_nonneg r)]
      ring
    simp_rw [hinner_eq, integral_const_mul]
  have hRHS_neg (s : ℝ) (hs : 0 < s) :
      -(∫ r : E, phi r s) = s ^ (-(3 / 2 : ℝ)) *
        ∫ r : E, Real.exp (-s * ‖r‖ ^ 2) * regularizedInterfaceCorrIntegral lam V η β r := by
    have hexp_int : Integrable (fun r : E ↦
        Real.exp (-s * ‖r‖ ^ 2) * regularizedInterfaceCorrIntegral lam V η β r) volume := by
      refine hC_int.norm.mono' (Continuous.aestronglyMeasurable
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).mul
          (continuous_regularizedInterfaceCorrIntegral d hd lam V η β hηd hβ)))
        (ae_of_all _ fun r ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le)
          (sq_nonneg ‖r‖)))
    have hsplit : (fun r : E ↦ phi r s) = fun r ↦ s ^ (-(3 / 2 : ℝ)) *
        (regularizedInterfaceCorrIntegral lam V η β r -
          Real.exp (-s * ‖r‖ ^ 2) * regularizedInterfaceCorrIntegral lam V η β r) :=
      funext fun r ↦ by dsimp only [phi]; ring
    rw [hsplit, integral_const_mul, integral_sub hC_int hexp_int, hC_zero, zero_sub, mul_neg,
      neg_neg]
  have hneg_pos : 0 < ∫ s : ℝ, -(∫ r : E, phi r s) ∂ν := by
    have hint_rhs : Integrable (fun s : ℝ ↦ -(∫ r : E, phi r s)) ν :=
      hφ_int.integral_prod_right.neg
    have hnn : ∀ᵐ s ∂ν, 0 ≤ -(∫ r : E, phi r s) := by
      refine ae_restrict_mem measurableSet_Ioi |>.mono fun s hs ↦ ?_
      rw [hRHS_neg s hs]
      exact mul_nonneg (Real.rpow_nonneg hs.le _)
        (gaussian_mollified_corr_integral_pos d hd hlam hV hη_lo hηd hβ hs).le
    have hnn_u : ∀ᵐ s ∂ν.restrict univ, 0 ≤ -(∫ r : E, phi r s) := by
      simpa [Measure.restrict_univ] using hnn
    rw [← setIntegral_univ]
    change 0 < ∫ s in univ, -(∫ r : E, phi r s) ∂ν
    rw [setIntegral_pos_iff_support_of_nonneg_ae (μ := ν) (s := univ) hnn_u
      hint_rhs.integrableOn]
    have hsupp : Ioi (0 : ℝ) ⊆ Function.support (fun s : ℝ ↦ -(∫ r : E, phi r s)) :=
      fun s hs ↦ by
        rw [Function.mem_support, hRHS_neg s hs]
        exact (mul_pos (Real.rpow_pos_of_pos hs _)
          (gaussian_mollified_corr_integral_pos d hd hlam hV hη_lo hηd hβ hs)).ne'
    have hvol : 0 < ν (Ioi (0 : ℝ)) := by
      rw [Measure.restrict_apply measurableSet_Ioi, inter_self, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    exact lt_of_lt_of_le hvol (measure_mono (subset_inter hsupp (subset_univ _)))
  rw [hLHS] at hswap
  rw [integral_neg] at hneg_pos
  have h2pi : 0 < 2 * √Real.pi := by positivity
  have hneg_mul : 0 < -(2 * √Real.pi *
      ∫ r : E, ‖r‖ * regularizedInterfaceCorrIntegral lam V η β r) := by
    rw [hswap]; exact hneg_pos
  rw [← mul_neg] at hneg_mul
  exact (mul_pos_iff_of_pos_left h2pi).mp hneg_mul

end ClassIPositivity

end Papers.arxiv_2109_05288

end
