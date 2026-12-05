module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youjun Deng, Yan Jiang, Hongyu Liu, Kai
   Zhang, "On new surface-localized transmission eigenmodes", arXiv:2103.08415v1,
   https://arxiv.org/abs/2103.08415. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselZero
public import Papers.arxiv_2103_08415.BesselEstimates
public import Papers.arxiv_2103_08415.RadialLocalization

import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Main Surface-Localization Theorems in Two and Three Dimensions

This module constructs the explicit two-dimensional and three-dimensional surface-localized
interior transmission eigenmodes and proves all main results of Youjun Deng, Yan Jiang, Hongyu
Liu, and Kai Zhang, *On new surface-localized transmission eigenmodes* (`arXiv:2103.08415v1`):

- Two-dimensional transmission eigenmodes `(w_m, v_m)` (Equations (2.6)–(2.8)), Theorem 2.2
  (`thm:surloc`, localization of `{v_m}`), and Theorem 2.3 (`thm:surloc2`, localization of
  `{w_m}`).
- Three-dimensional spherical-Bessel transmission eigenmodes `(w_{0, m}, v_{0, m})` (Equation
  (2.30) and Section 2.2) and Theorem 2.4 (three-dimensional localization for `n > 1`).
- Theorem 2.1 (`thm:main1`, Equation (2.3)) in both `ℝ²` and `ℝ³` for every positive constant
  refractive index `n ≠ 1` (combining `n > 1` with the `0 < n < 1` duality of Remark 2.2).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Real Real Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2103_08415

/-! ### General radial-angular mode calculus and spherical `L²` reduction -/

/-- Linearity of the Euclidean Laplacian under constant scalar multiplication for `C²` functions. -/
private lemma laplacian_const_mul {N : ℕ} (c : ℝ) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin N)) :
    Laplacian.laplacian (fun y ↦ c * u y) x = c * Laplacian.laplacian u x := by
  have h := (contDiff_const.contDiffAt : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) x)
    |>.laplacian_fun_mul hu.contDiffAt
  have hgrad : gradient (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) x = 0 := by
    simp [gradient]
  have hlap : Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) x = 0 := by
    rw [TauCeti.laplacian_eq_traceL]
    simp
  simpa [hgrad, hlap] using h

/-- Exterior normal derivative on the unit sphere via radial differentiation along `t ↦ t • x`. -/
private lemma normalDeriv_eq_of_ray_hasDerivAt {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : DifferentiableAt ℝ u x) {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasDerivAt g g' 1) (heq : ∀ᶠ t in 𝓝 (1 : ℝ), u (t • x) = g t) :
    normalDeriv u x = g' := by
  have hγ : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const x
  have hcomp : HasDerivAt (fun t : ℝ ↦ u (t • x)) (fderiv ℝ u x x) 1 := by
    have h1 : (1 : ℝ) • x = x := one_smul ℝ x
    have hf : HasFDerivAt u (fderiv ℝ u ((1 : ℝ) • x)) ((1 : ℝ) • x) := by
      rw [h1]; exact hu.hasFDerivAt
    have hc := hf.comp_hasDerivAt 1 hγ
    rw [h1] at hc
    exact hc
  have hcomp' : HasDerivAt g (fderiv ℝ u x x) 1 :=
    hcomp.congr_of_eventuallyEq (heq.mono fun _ ht ↦ ht.symm)
  rw [normalDeriv_apply]
  exact hcomp'.unique hg

/-- Strict positivity of the squared spherical integral of a continuous function that does not
vanish identically on the unit sphere `S^{N - 1}`. -/
private lemma spherical_sq_integral_pos {N : ℕ} {ang : EuclideanSpace ℝ (Fin N) → ℝ}
    (hang : Continuous ang) {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ unitSphere N)
    (hne : ang x₀ ≠ 0) :
    0 < ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      ang (θ : EuclideanSpace ℝ (Fin N)) ^ 2 ∂(volume.toSphere) := by
  have hx₀_ne : x₀ ≠ 0 := by
    intro h
    have h1 := mem_unitSphere.mp hx₀
    rw [h, norm_zero] at h1
    norm_num at h1
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := ⟨⟨x₀, 0, hx₀_ne⟩⟩
  let cut : ℝ → ℝ := fun r ↦ max 0 (r - 1 / 2)
  let F : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    if ‖x‖ ≤ 1 / 2 then 0 else (‖x‖ - 1 / 2) * ang (‖x‖⁻¹ • x) ^ 2
  have hF_nonneg : ∀ x, 0 ≤ F x := fun x ↦ by
    dsimp only [F]
    split_ifs with h
    · exact le_rfl
    · exact mul_nonneg (by linarith) (sq_nonneg _)
  have hF_cont : Continuous F := by
    have hF_eq : F = fun x ↦ cut ‖x‖ * ang (‖x‖⁻¹ • x) ^ 2 := by
      ext x
      dsimp only [F, cut]
      split_ifs with h
      · rw [max_eq_left (by linarith), zero_mul]
      · rw [max_eq_right (by linarith)]
    rw [hF_eq, continuous_iff_continuousAt]
    intro x
    by_cases hx : ‖x‖ < 1 / 2
    · have hzero : ∀ᶠ y in 𝓝 x, cut ‖y‖ * ang (‖y‖⁻¹ • y) ^ 2 = 0 := by
        filter_upwards [(continuous_norm.tendsto x).eventually (gt_mem_nhds hx)] with y hy
        dsimp only [cut]
        rw [max_eq_left (by linarith), zero_mul]
      exact (continuousAt_const (y := (0 : ℝ))).congr (hzero.mono fun _ h ↦ h.symm)
    · have hx_ne : x ≠ 0 := fun h ↦ by simp [h] at hx
      have hnorm : ContinuousAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖) x :=
        continuous_norm.continuousAt
      have hcut : ContinuousAt (fun y : EuclideanSpace ℝ (Fin N) ↦ cut ‖y‖) x :=
        (continuous_const.max (continuous_norm.sub continuous_const)).continuousAt
      have hunit : ContinuousAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖⁻¹ • y) x :=
        (hnorm.inv₀ (norm_ne_zero_iff.mpr hx_ne)).smul continuousAt_id
      exact hcut.mul ((hang.continuousAt.comp hunit).pow 2)
  have hF_int_ball : IntegrableOn F (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) volume :=
    (hF_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)).mono_set ball_subset_closedBall
  have hF_int : IntegrableOn F (unitBall N) volume := by
    rw [unitBall_def]; exact hF_int_ball
  let p₀ : EuclideanSpace ℝ (Fin N) := (3 / 4 : ℝ) • x₀
  have hx₀_norm : ‖x₀‖ = 1 := mem_unitSphere.mp hx₀
  have hp₀_norm : ‖p₀‖ = 3 / 4 := by
    simp only [p₀, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4), hx₀_norm,
      mul_one]
  have hp₀_mem : p₀ ∈ unitBall N := by
    rw [mem_unitBall, hp₀_norm]; norm_num
  have hp₀_pos : 0 < F p₀ := by
    dsimp only [F]
    have hnot : ¬‖p₀‖ ≤ 1 / 2 := by rw [hp₀_norm]; norm_num
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), hp₀_norm]
    have hscale : (3 / 4 : ℝ)⁻¹ • p₀ = x₀ := by
      simp only [p₀, smul_smul]; norm_num
    rw [hscale]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero hne)
  have hball_pos : 0 < ∫ x in unitBall N, F x := by
    have hopen : IsOpen ({x | 0 < F x} ∩ unitBall N) := by
      rw [unitBall_def]
      exact (isOpen_lt continuous_const hF_cont).inter isOpen_ball
    have hnonempty : ({x | 0 < F x} ∩ unitBall N).Nonempty := ⟨p₀, hp₀_pos, hp₀_mem⟩
    have hmeas_pos : 0 < volume ({x | 0 < F x} ∩ unitBall N) :=
      hopen.measure_pos volume hnonempty
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall hF_nonneg) hF_int]
    refine lt_of_lt_of_le hmeas_pos (measure_mono ?_)
    intro x ⟨hxpos, hxball⟩
    exact ⟨hxpos.ne', hxball⟩
  have hpolar : ∫ x in unitBall N, F x =
      (∫ s in Ioo (0 : ℝ) 1, s ^ (N - 1) * cut s) *
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          ang (θ : EuclideanSpace ℝ (Fin N)) ^ 2 ∂(volume.toSphere) := by
    rw [unitBall_def, TauCeti.setIntegral_ball_zero_eq_integral_Ioo hF_int_ball]
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
    rw [hfin]
    have hinner : ∀ s ∈ Ioo (0 : ℝ) 1,
        s ^ (N - 1) • ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          F (s • (θ : EuclideanSpace ℝ (Fin N))) ∂(volume.toSphere) =
        (s ^ (N - 1) * cut s) *
          ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
            ang (θ : EuclideanSpace ℝ (Fin N)) ^ 2 ∂(volume.toSphere) := by
      intro s hs
      have hcongr : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
          F (s • (θ : EuclideanSpace ℝ (Fin N)))) =
          fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
            cut s * ang (θ : EuclideanSpace ℝ (Fin N)) ^ 2 := by
        ext θ
        have hθ1 : ‖(θ : EuclideanSpace ℝ (Fin N))‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
        have hns : ‖s • (θ : EuclideanSpace ℝ (Fin N))‖ = s := by
          rw [norm_smul, Real.norm_of_nonneg hs.1.le, hθ1, mul_one]
        have hunit : s⁻¹ • (s • (θ : EuclideanSpace ℝ (Fin N))) = (θ : EuclideanSpace ℝ (Fin N)) :=
          by rw [smul_smul, inv_mul_cancel₀ hs.1.ne', one_smul]
        dsimp only [F, cut]
        rw [hns, hunit]
        split_ifs with h
        · rw [max_eq_left (by linarith), zero_mul]
        · rw [max_eq_right (by linarith)]
      rw [hcongr, MeasureTheory.integral_const_mul, smul_eq_mul, mul_assoc]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hinner,
      MeasureTheory.integral_mul_const]
  have hrad_nonneg : 0 ≤ ∫ s in Ioo (0 : ℝ) 1, s ^ (N - 1) * cut s :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (pow_nonneg hs.1.le _) (le_max_left _ _)
  rw [hpolar] at hball_pos
  rcases mul_pos_iff.mp hball_pos with ⟨_, hpos⟩ | ⟨hneg, _⟩
  · exact hpos
  · linarith

/-- General `N`-dimensional spherical-coordinate reduction of `ballEnergySq R u` for a continuous
radial-angular Bessel mode `u(r • θ) = c * r ^ (-((N - 2) / 2)) * J_ν(κ r) * ang(θ)`. -/
private lemma ballEnergySq_of_radial_angular {N : ℕ} (hN : 2 ≤ N) {R ν κ c : ℝ} (hR : 0 < R)
    {u ang : EuclideanSpace ℝ (Fin N) → ℝ} (hu : Continuous u)
    (hfac : ∀ r > 0, ∀ θ ∈ unitSphere N,
      u (r • θ) = c * r ^ (-(((N : ℝ) - 2) / 2)) * besselJ ν (κ * r) * ang θ) :
    ballEnergySq R u =
      c ^ 2 *
        (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          ang (θ : EuclideanSpace ℝ (Fin N)) ^ 2 ∂(volume.toSphere)) *
        radialBesselIntegral ν κ R := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    ⟨⟨WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ)), 0, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v ⟨0, by omega⟩) h
      simp at h0⟩⟩
  have hint :
      IntegrableOn (fun x ↦ u x ^ 2) (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) volume :=
    ((hu.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R)).mono_set ball_subset_closedBall
  rw [ballEnergySq_apply, subBall_def, TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  rw [hfin]
  have hcongr : ∀ r ∈ Ioo (0 : ℝ) R,
      r ^ (N - 1) • ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        u (r • (θ : EuclideanSpace ℝ (Fin N))) ^ 2 ∂(volume.toSphere) =
      (c ^ 2 *
        ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
          ang (θ : EuclideanSpace ℝ (Fin N)) ^ 2 ∂(volume.toSphere)) *
        radialBesselIntegrand ν κ r := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hinner : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
        u (r • (θ : EuclideanSpace ℝ (Fin N))) ^ 2) =
        fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
          (c ^ 2 * (r ^ (-(((N : ℝ) - 2) / 2))) ^ 2 * besselJ ν (κ * r) ^ 2) *
            ang (θ : EuclideanSpace ℝ (Fin N)) ^ 2 := by
      ext θ
      have hθ : (θ : EuclideanSpace ℝ (Fin N)) ∈ unitSphere N := by
        rw [unitSphere_def]; exact θ.2
      rw [hfac r hr0 _ hθ]
      ring
    rw [hinner, MeasureTheory.integral_const_mul, smul_eq_mul]
    have hpow : r ^ (N - 1) * (r ^ (-(((N : ℝ) - 2) / 2))) ^ 2 = r := by
      have hsq : (r ^ (-(((N : ℝ) - 2) / 2))) ^ 2 = r ^ (-((N : ℝ) - 2)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
        congr 1
        push_cast
        ring
      have hnat : r ^ (N - 1) = r ^ ((N : ℝ) - 1) := by
        rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      rw [hsq, hnat, ← Real.rpow_add hr0]
      norm_num
    calc r ^ (N - 1) *
          (c ^ 2 * (r ^ (-(((N : ℝ) - 2) / 2))) ^ 2 * besselJ ν (κ * r) ^ 2 *
            ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
              ang (θ : EuclideanSpace ℝ (Fin N)) ^ 2 ∂(volume.toSphere))
        = (c ^ 2 *
            ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
              ang (θ : EuclideanSpace ℝ (Fin N)) ^ 2 ∂(volume.toSphere)) *
          ((r ^ (N - 1) * (r ^ (-(((N : ℝ) - 2) / 2))) ^ 2) * besselJ ν (κ * r) ^ 2) := by ring
      _ = (c ^ 2 *
            ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
              ang (θ : EuclideanSpace ℝ (Fin N)) ^ 2 ∂(volume.toSphere)) *
          radialBesselIntegrand ν κ r := by rw [hpow, radialBesselIntegrand_apply]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
    MeasureTheory.integral_const_mul, radialBesselIntegral_def,
    intervalIntegral.integral_of_le hR.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Reduction of `energyRatioSq τ u` to `radialBesselRatio ν κ τ` for radial-angular modes. -/
private lemma energyRatioSq_of_radial_angular {N : ℕ} (hN : 2 ≤ N) {τ ν κ c : ℝ} (hτ : 0 < τ)
    (hc : c ≠ 0) {u ang : EuclideanSpace ℝ (Fin N) → ℝ} (hu : Continuous u)
    (hang_pos : 0 < ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      ang (θ : EuclideanSpace ℝ (Fin N)) ^ 2 ∂(volume.toSphere))
    (hfac : ∀ r > 0, ∀ θ ∈ unitSphere N,
      u (r • θ) = c * r ^ (-(((N : ℝ) - 2) / 2)) * besselJ ν (κ * r) * ang θ) :
    energyRatioSq τ u = radialBesselRatio ν κ τ := by
  have h1 := ballEnergySq_of_radial_angular hN hτ hu hfac
  have h2 := ballEnergySq_of_radial_angular hN zero_lt_one hu hfac
  rw [ballEnergySq_apply] at h1
  rw [ballEnergySq_apply, subBall_one] at h2
  have hne : c ^ 2 * (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      ang (θ : EuclideanSpace ℝ (Fin N)) ^ 2 ∂(volume.toSphere)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hc) hang_pos.ne'
  rw [energyRatioSq_def, h1, h2, radialBesselRatio_def, mul_div_mul_left _ _ hne]

/-- Positivity of `radialBesselIntegral ν κ 1` for every `ν > 0` and `κ > 0`. -/
private lemma radialBesselIntegral_one_pos {ν κ : ℝ} (hν : 0 < ν) (hκ : 0 < κ) :
    0 < radialBesselIntegral ν κ 1 := by
  rcases le_total κ ν with hle | hge
  · have hJ := (besselJ_pos_and_ratio_lt_of_le_add_one hν hκ (by linarith)).1
    have hJ' : 0 < deriv (besselJ ν) κ :=
      deriv_besselJ_pos_of_lt_besselJDerivOrderZero_one hν hκ
        (lt_of_le_of_lt hle (lt_besselJDerivOrderZero_one hν))
    have htri : 0 < tangentTriangleArea ν κ := by rw [tangentTriangleArea_apply]; positivity
    exact lt_of_lt_of_le htri (tangentTriangleArea_le_radialBesselIntegral hν hκ hle)
  · have hcont := continuous_radialBesselIntegrand hν κ
    have hνκ : 0 < ν / κ := div_pos hν hκ
    have hsub : ∫ r in (0 : ℝ)..(ν / κ), radialBesselIntegrand ν κ r ≤
        radialBesselIntegral ν κ 1 := by
      rw [radialBesselIntegral_def, ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 (ν / κ)) (hcont.intervalIntegrable (ν / κ) 1)]
      have htail : 0 ≤ ∫ r in (ν / κ)..1, radialBesselIntegrand ν κ r :=
        intervalIntegral.integral_nonneg ((div_le_one hκ).mpr hge) fun r hr ↦
          radialBesselIntegrand_nonneg ν κ (le_trans hνκ.le hr.1)
      linarith
    have hscale : ∫ r in (0 : ℝ)..(ν / κ), radialBesselIntegrand ν κ r =
        (ν / κ) ^ 2 * radialBesselIntegral ν ν 1 := by
      have hcomp := intervalIntegral.integral_comp_mul_left
        (f := radialBesselIntegrand ν κ) (a := (0 : ℝ)) (b := 1) (c := ν / κ) hνκ.ne'
      simp only [mul_zero, mul_one] at hcomp
      have hfeq : (fun u : ℝ ↦ radialBesselIntegrand ν κ (ν / κ * u)) =
          fun u : ℝ ↦ (ν / κ) * radialBesselIntegrand ν ν u := by
        ext u
        simp only [radialBesselIntegrand_apply]
        rw [show κ * (ν / κ * u) = ν * u by field_simp [hκ.ne']]
        ring
      rw [hfeq, intervalIntegral.integral_const_mul] at hcomp
      have hmul := congrArg ((ν / κ) * ·) hcomp
      have hlhs : (ν / κ) * ((ν / κ)⁻¹ • ∫ x in (0 : ℝ)..(ν / κ), radialBesselIntegrand ν κ x) =
          ∫ x in (0 : ℝ)..(ν / κ), radialBesselIntegrand ν κ x := by
        rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hνκ.ne', one_mul]
      rw [hlhs] at hmul
      rw [← hmul, radialBesselIntegral_def]
      ring
    have hJν := (besselJ_pos_and_ratio_lt_of_le_add_one hν hν (by linarith)).1
    have hJν' : 0 < deriv (besselJ ν) ν :=
      deriv_besselJ_pos_of_lt_besselJDerivOrderZero_one hν hν (lt_besselJDerivOrderZero_one hν)
    have htri : 0 < tangentTriangleArea ν ν := by rw [tangentTriangleArea_apply]; positivity
    have hpos_ν : 0 < radialBesselIntegral ν ν 1 :=
      lt_of_lt_of_le htri (tangentTriangleArea_le_radialBesselIntegral hν hν le_rfl)
    calc 0 < (ν / κ) ^ 2 * radialBesselIntegral ν ν 1 := mul_pos (sq_pos_of_pos hνκ) hpos_ν
      _ = ∫ r in (0 : ℝ)..(ν / κ), radialBesselIntegrand ν κ r := hscale.symm
      _ ≤ radialBesselIntegral ν κ 1 := hsub

/-- Non-vanishing of `J_ν` strictly between consecutive positive zeros `j_{ν, s₀}` and
`j_{ν, s₀ + 1}`. -/
private lemma besselJ_ne_zero_of_mem_Ioo_zeros {ν : ℝ} {s₀ : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (besselJOrderZero ν s₀) (besselJOrderZero ν (s₀ + 1))) :
    besselJ ν x ≠ 0 := by
  intro hz
  have hle : besselJOrderZero ν (s₀ + 1) ≤ x := by
    rw [Real.besselJOrderZero_succ]
    exact csInf_le ⟨besselJOrderZero ν s₀, fun _ h ↦ h.1.le⟩ ⟨hx.1, hz⟩
  linarith [hx.2]

/-- Bessel derivative identity `x * J'_ν(x) = x * J_{ν - 1}(x) - ν * J_ν(x)` for `x > 0`. -/
private lemma mul_deriv_besselJ_eq_sub {ν x : ℝ} (hx : 0 < x) :
    x * deriv (besselJ ν) x = x * besselJ (ν - 1) x - ν * besselJ ν x := by
  have h1 := Real.two_mul_self_mul_besselJ ν x
  have h2 := Real.deriv_besselJ_eq_sub_div ν hx
  linarith [congrArg (x * ·) h2]

/-- Algebraic Neumann matching identity: if `transCharFun ν n k = 0` with `k > 0`, `n > 0`, then
`α = J_ν(k)` and `β = J_ν(k n)` satisfy the radial derivative transmission condition for any
spatial dimension `d`. -/
private lemma radial_neumann_eq_of_transCharFun_eq_zero (d : ℕ) {ν n k : ℝ} (hn : 0 < n)
    (hk : 0 < k) (hchar : transCharFun ν n k = 0) :
    besselJ ν k * (-(((d : ℝ) - 2) / 2) * besselJ ν (k * n) +
        (k * n) * deriv (besselJ ν) (k * n)) =
      besselJ ν (k * n) * (-(((d : ℝ) - 2) / 2) * besselJ ν k +
        k * deriv (besselJ ν) k) := by
  rw [mul_deriv_besselJ_eq_sub (mul_pos hk hn), mul_deriv_besselJ_eq_sub hk]
  rw [transCharFun_apply] at hchar
  linear_combination -k * hchar

/-! ### Section 2.1: Two-dimensional transmission eigenmodes and Theorems 2.2 & 2.3 -/

/-- The 2D angular cosine harmonic `(x₀ + i x₁)^m.re` on `ℝ²`. -/
private def ang2D (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (((⟨x 0, x 1⟩ : ℂ) ^ m)).re

/-- Radial-angular factorization of `unitDiskBesselCosMode m s` along any ray `r • θ` (`θ ∈ S¹`). -/
private lemma unitDiskBesselCosMode_smul_unitSphere (m : ℕ) (s r : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ unitSphere 2) :
    unitDiskBesselCosMode m s (r • θ) = besselJ (m : ℝ) (s * r) * ang2D m θ := by
  have hθnorm : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
    have h1 : ‖θ‖ ^ 2 = 1 := by rw [mem_unitSphere.mp hθ, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h1
  have hz : (⟨(r • θ) 0, (r • θ) 1⟩ : ℂ) = (r : ℂ) * ⟨θ 0, θ 1⟩ := by
    apply Complex.ext <;> simp [PiLp.smul_apply]
  have hre : (((⟨(r • θ) 0, (r • θ) 1⟩ : ℂ) ^ m)).re = r ^ m * ang2D m θ := by
    rw [hz, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    rfl
  have hsq : (r • θ) 0 ^ 2 + (r • θ) 1 ^ 2 = r ^ 2 := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    calc (r * θ 0) ^ 2 + (r * θ 1) ^ 2 = r ^ 2 * (θ 0 ^ 2 + θ 1 ^ 2) := by ring
      _ = r ^ 2 := by rw [hθnorm, mul_one]
  rw [unitDiskBesselCosMode_def, hre, hsq, besselJ_natCast_eq_pow_mul_besselJReduced]
  have hpow : (s * r / 2) ^ m = (s / 2) ^ m * r ^ m := by
    rw [show s * r / 2 = (s / 2) * r by ring, mul_pow]
  rw [hpow, show (s * r) ^ 2 = s ^ 2 * r ^ 2 by ring]
  ring

/-- The 2D internal transmission eigenfunction `w_m` (Equations (2.6)–(2.7)) associated with
`k_{l_m} = transWavenumber2D n s₀ m`, normalized by `α_m = J_m(k_{l_m})`. -/
def transEigenfun2D_w (n : ℝ) (s₀ m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  besselJ (m : ℝ) (transWavenumber2D n s₀ m) *
    unitDiskBesselCosMode m (transWavenumber2D n s₀ m * n) x

/-- Unfolding lemma for `transEigenfun2D_w`. -/
@[simp]
theorem transEigenfun2D_w_apply (n : ℝ) (s₀ m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    transEigenfun2D_w n s₀ m x =
      besselJ (m : ℝ) (transWavenumber2D n s₀ m) *
        unitDiskBesselCosMode m (transWavenumber2D n s₀ m * n) x := by rfl

/-- The 2D external transmission eigenfunction `v_m` (Equations (2.6)–(2.7)) associated with
`k_{l_m} = transWavenumber2D n s₀ m`, normalized by `β_m = J_m(k_{l_m} n)`. -/
def transEigenfun2D_v (n : ℝ) (s₀ m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  besselJ (m : ℝ) (transWavenumber2D n s₀ m * n) *
    unitDiskBesselCosMode m (transWavenumber2D n s₀ m) x

/-- Unfolding lemma for `transEigenfun2D_v`. -/
@[simp]
theorem transEigenfun2D_v_apply (n : ℝ) (s₀ m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    transEigenfun2D_v n s₀ m x =
      besselJ (m : ℝ) (transWavenumber2D n s₀ m * n) *
        unitDiskBesselCosMode m (transWavenumber2D n s₀ m) x := by rfl

/-- Continuity of `ang2D m` on `ℝ²`. -/
private lemma continuous_ang2D (m : ℕ) : Continuous (ang2D m) := by
  have hpair : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟨x 0, x 1⟩ : ℂ) := by
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact ((Complex.continuous_ofReal.comp h0).add
      ((Complex.continuous_ofReal.comp h1).mul (continuous_const (y := Complex.I)))).congr fun x ↦
      by apply Complex.ext <;> simp
  exact Complex.continuous_re.comp (hpair.pow m)

/-- Strict positivity of the angular `L²(S¹)` norm of `ang2D m`. -/
private lemma ang2D_sphere_integral_pos (m : ℕ) :
    0 < ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ang2D m (θ : EuclideanSpace ℝ (Fin 2)) ^ 2 ∂(volume.toSphere) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀ : e₀ ∈ unitSphere 2 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e₀, Fin.sum_univ_two]
    rw [mem_unitSphere]
    nlinarith [norm_nonneg e₀]
  have hval : ang2D m e₀ = 1 := by
    dsimp only [ang2D, e₀]
    change (((1 : ℂ) ^ m)).re = 1
    simp
  exact spherical_sq_integral_pos (continuous_ang2D m) he₀ (by rw [hval]; norm_num)

/-- For `n > 1`, `s₀ ≥ 1`, `m ≥ 1`, and `j_{m, s₀ + 1} / n ≤ m`, the constructed pair
`(transEigenfun2D_w n s₀ m, transEigenfun2D_v n s₀ m)` is a genuine 2D transmission eigenpair for
wavenumber `k_{l_m} = transWavenumber2D n s₀ m`. -/
theorem isTransmissionEigenpair_twoD {n : ℝ} (hn : 1 < n) {s₀ m : ℕ} (hs₀ : 1 ≤ s₀) (hm : 1 ≤ m)
    (hbound : besselJNatZero m (s₀ + 1) / n ≤ (m : ℝ)) :
    IsTransmissionEigenpair 2 n (transWavenumber2D n s₀ m)
      (transEigenfun2D_w n s₀ m) (transEigenfun2D_v n s₀ m) := by
  have hn0 : 0 < n := by linarith
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hbound' : besselJOrderZero (m : ℝ) (s₀ + 1) / n ≤ (m : ℝ) := by
    simpa [besselJOrderZero_natCast] using hbound
  set k : ℝ := transWavenumber2D n s₀ m
  have hspec := selectedTransWavenumber_mem_Ioo_and_eq_zero hm_pos hn hs₀ hbound'
  have hk_mem : k ∈ Ioo (besselJOrderZero (m : ℝ) s₀ / n)
      (besselJOrderZero (m : ℝ) (s₀ + 1) / n) := by
    simpa only [k, transWavenumber2D_apply] using hspec.1
  have hchar : transCharFun (m : ℝ) n k = 0 := by
    simpa only [k, transWavenumber2D_apply] using hspec.2
  have hk_pos : 0 < k := lt_trans (div_pos (besselJOrderZero_pos (by linarith) hs₀) hn0) hk_mem.1
  have hkn_mem : k * n ∈ Ioo (besselJOrderZero (m : ℝ) s₀) (besselJOrderZero (m : ℝ) (s₀ + 1)) :=
    ⟨(div_lt_iff₀ hn0).mp hk_mem.1, (lt_div_iff₀ hn0).mp hk_mem.2⟩
  have hJk_pos : 0 < besselJ (m : ℝ) k := by
    have hm_lt : (m : ℝ) < besselJOrderZero (m : ℝ) 1 :=
      (lt_besselJDerivOrderZero_one hm_pos).trans
        (besselJDerivOrderZero_one_lt_besselJOrderZero_one hm_pos)
    exact besselJ_pos_of_pos_of_lt_first_zero (by linarith) hk_pos
      (lt_trans (lt_of_lt_of_le hk_mem.2 hbound') hm_lt)
  have hJkn_ne : besselJ (m : ℝ) (k * n) ≠ 0 := besselJ_ne_zero_of_mem_Ioo_zeros hkn_mem
  have h2le : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hcw_mode : ContDiff ℝ 2 (unitDiskBesselCosMode m (k * n)) :=
    (contDiff_unitDiskBesselCosMode m (k * n)).of_le h2le
  have hcv_mode : ContDiff ℝ 2 (unitDiskBesselCosMode m k) :=
    (contDiff_unitDiskBesselCosMode m k).of_le h2le
  have hcw : ContDiff ℝ 2 (transEigenfun2D_w n s₀ m) := contDiff_const.mul hcw_mode
  have hcv : ContDiff ℝ 2 (transEigenfun2D_v n s₀ m) := contDiff_const.mul hcv_mode
  refine ⟨hk_pos, hcw, hcv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    change Laplacian.laplacian (fun y ↦ besselJ (m : ℝ) k * unitDiskBesselCosMode m (k * n) y) x +
      k ^ 2 * n ^ 2 * (besselJ (m : ℝ) k * unitDiskBesselCosMode m (k * n) x) = 0
    rw [laplacian_const_mul _ hcw_mode x, laplacian_unitDiskBesselCosMode]
    ring
  · intro x _
    change Laplacian.laplacian (fun y ↦ besselJ (m : ℝ) (k * n) * unitDiskBesselCosMode m k y) x +
      k ^ 2 * (besselJ (m : ℝ) (k * n) * unitDiskBesselCosMode m k x) = 0
    rw [laplacian_const_mul _ hcv_mode x, laplacian_unitDiskBesselCosMode]
    ring
  · intro x hx
    have h1 : x = (1 : ℝ) • x := (one_smul ℝ x).symm
    rw [transEigenfun2D_w_apply, transEigenfun2D_v_apply]
    conv_lhs => rw [h1, unitDiskBesselCosMode_smul_unitSphere m (k * n) 1 hx]
    conv_rhs => rw [h1, unitDiskBesselCosMode_smul_unitSphere m k 1 hx]
    simp only [mul_one]
    ring
  · intro x hx
    have hdw : normalDeriv (transEigenfun2D_w n s₀ m) x =
        besselJ (m : ℝ) k * ((k * n) * deriv (besselJ (m : ℝ)) (k * n)) * ang2D m x := by
      have hg : HasDerivAt
          (fun t : ℝ ↦ besselJ (m : ℝ) k * (besselJ (m : ℝ) ((k * n) * t) * ang2D m x))
          (besselJ (m : ℝ) k * ((k * n) * deriv (besselJ (m : ℝ)) (k * n)) * ang2D m x) 1 := by
        have h1 := ((hasDerivAt_besselJ_natCast_mul m (k * n) 1).mul_const (ang2D m x)).const_mul
          (besselJ (m : ℝ) k)
        convert h1 using 1
        simp only [mul_one]
        ring
      refine normalDeriv_eq_of_ray_hasDerivAt (hcw.differentiable (by simp) x) hg
        (Eventually.of_forall fun t ↦ ?_)
      rw [transEigenfun2D_w_apply, unitDiskBesselCosMode_smul_unitSphere m (k * n) t hx]
    have hdv : normalDeriv (transEigenfun2D_v n s₀ m) x =
        besselJ (m : ℝ) (k * n) * (k * deriv (besselJ (m : ℝ)) k) * ang2D m x := by
      have hg : HasDerivAt
          (fun t : ℝ ↦ besselJ (m : ℝ) (k * n) * (besselJ (m : ℝ) (k * t) * ang2D m x))
          (besselJ (m : ℝ) (k * n) * (k * deriv (besselJ (m : ℝ)) k) * ang2D m x) 1 := by
        have h1 := ((hasDerivAt_besselJ_natCast_mul m k 1).mul_const (ang2D m x)).const_mul
          (besselJ (m : ℝ) (k * n))
        convert h1 using 1
        simp only [mul_one]
        ring
      refine normalDeriv_eq_of_ray_hasDerivAt (hcv.differentiable (by simp) x) hg
        (Eventually.of_forall fun t ↦ ?_)
      rw [transEigenfun2D_v_apply, unitDiskBesselCosMode_smul_unitSphere m k t hx]
    rw [hdw, hdv]
    have hneu := radial_neumann_eq_of_transCharFun_eq_zero 2 hn0 hk_pos hchar
    norm_num at hneu
    rw [hneu]
  · have hfac : ∀ r > 0, ∀ θ ∈ unitSphere 2,
        transEigenfun2D_w n s₀ m (r • θ) =
          besselJ (m : ℝ) k * r ^ (-((((2 : ℕ) : ℝ) - 2) / 2)) *
            besselJ (m : ℝ) ((k * n) * r) * ang2D m θ := by
      intro r _ θ hθ
      have hexp : -((((2 : ℕ) : ℝ) - 2) / 2) = 0 := by norm_num
      rw [transEigenfun2D_w_apply, unitDiskBesselCosMode_smul_unitSphere m (k * n) r hθ,
        hexp, rpow_zero]
      ring
    have heq := ballEnergySq_of_radial_angular le_rfl zero_lt_one hcw.continuous hfac
    rw [ballEnergySq_apply, subBall_one] at heq
    rw [heq]
    exact mul_pos (mul_pos (sq_pos_of_pos hJk_pos) (ang2D_sphere_integral_pos m))
      (radialBesselIntegral_one_pos hm_pos (mul_pos hk_pos hn0))
  · have hfac : ∀ r > 0, ∀ θ ∈ unitSphere 2,
        transEigenfun2D_v n s₀ m (r • θ) =
          besselJ (m : ℝ) (k * n) * r ^ (-((((2 : ℕ) : ℝ) - 2) / 2)) *
            besselJ (m : ℝ) (k * r) * ang2D m θ := by
      intro r _ θ hθ
      have hexp : -((((2 : ℕ) : ℝ) - 2) / 2) = 0 := by norm_num
      rw [transEigenfun2D_v_apply, unitDiskBesselCosMode_smul_unitSphere m k r hθ,
        hexp, rpow_zero]
      ring
    have heq := ballEnergySq_of_radial_angular le_rfl zero_lt_one hcv.continuous hfac
    rw [ballEnergySq_apply, subBall_one] at heq
    rw [heq]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero hJkn_ne) (ang2D_sphere_integral_pos m))
      (radialBesselIntegral_one_pos hm_pos hk_pos)

/-- Eventual transmission-eigenpair property for the 2D constructed sequence. -/
theorem eventually_isTransmissionEigenpair_twoD {n : ℝ} (hn : 1 < n) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    ∀ᶠ m : ℕ in atTop,
      IsTransmissionEigenpair 2 n (transWavenumber2D n s₀ m)
        (transEigenfun2D_w n s₀ m) (transEigenfun2D_v n s₀ m) := by
  obtain ⟨m₀, hm₀⟩ := lemma_2_1 hn (s₀ + 1)
  filter_upwards [eventually_gt_atTop m₀] with m hm
  exact isTransmissionEigenpair_twoD hn hs₀ (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hm)) (hm₀ m hm)

/-- **Theorem 2.2 (`thm:surloc`, lines 432–437)**: For `n > 1`, `s₀ ≥ 1`, and fixed `τ ∈ (0, 1)`,
the 2D external transmission eigenfunctions `{v_m}` associated with `k_{l_m}` are surface-localized:
`lim_{m → ∞} ‖v_m‖_{L²(Ω_τ)} / ‖v_m‖_{L²(Ω)} = 0`. -/
theorem theorem_2_2 {n τ : ℝ} (hn : 1 < n) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun m : ℕ ↦ energyRatio τ (transEigenfun2D_v n s₀ m)) atTop (𝓝 0) := by
  apply tendsto_energyRatio_zero_of_sq
  have hrad : Tendsto (fun m : ℕ ↦ radialBesselRatio (m : ℝ) (transWavenumber2D n s₀ m) τ)
      atTop (𝓝 0) :=
    tendsto_radialBesselRatio_zero_of_div_tendsto_lt_one tendsto_natCast_atTop_atTop
      (div_pos zero_lt_one (by linarith)) ((div_lt_one (by linarith)).mpr hn)
      (tendsto_transWavenumber2D_div_atTop hn hs₀) hτ
  refine hrad.congr' ?_
  filter_upwards [eventually_transWavenumber2D_mem_Ioo_and_eq_zero hn hs₀] with m hm
  have hkn_mem : transWavenumber2D n s₀ m * n ∈
      Ioo (besselJOrderZero (m : ℝ) s₀) (besselJOrderZero (m : ℝ) (s₀ + 1)) := by
    have hn0 : 0 < n := by linarith
    simpa [besselJOrderZero_natCast] using
      And.intro ((div_lt_iff₀ hn0).mp hm.1.1) ((lt_div_iff₀ hn0).mp hm.1.2)
  have hJkn_ne : besselJ (m : ℝ) (transWavenumber2D n s₀ m * n) ≠ 0 :=
    besselJ_ne_zero_of_mem_Ioo_zeros hkn_mem
  have hcv : Continuous (transEigenfun2D_v n s₀ m) :=
    (contDiff_unitDiskBesselCosMode m (transWavenumber2D n s₀ m)).continuous.const_mul _
  have hfac : ∀ r > 0, ∀ θ ∈ unitSphere 2,
      transEigenfun2D_v n s₀ m (r • θ) =
        besselJ (m : ℝ) (transWavenumber2D n s₀ m * n) * r ^ (-((((2 : ℕ) : ℝ) - 2) / 2)) *
          besselJ (m : ℝ) (transWavenumber2D n s₀ m * r) * ang2D m θ := by
    intro r _ θ hθ
    rw [transEigenfun2D_v_apply, unitDiskBesselCosMode_smul_unitSphere m _ r hθ]
    norm_num [rpow_zero]
    ring
  exact (energyRatioSq_of_radial_angular le_rfl hτ.1 hJkn_ne hcv
    (ang2D_sphere_integral_pos m) hfac).symm

/-- **Theorem 2.3 (`thm:surloc2`, Equation (2.25), lines 584–590)**: For `n > 1`, `s₀ ≥ 1`, and
fixed `τ ∈ (0, 1)`, the corresponding 2D internal transmission eigenfunctions `{w_m}` associated
with `k_{l_m}` are also surface-localized: `lim_{m → ∞} ‖w_m‖_{L²(Ω_τ)} / ‖w_m‖_{L²(Ω)} = 0`. -/
theorem theorem_2_3 {n τ : ℝ} (hn : 1 < n) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun m : ℕ ↦ energyRatio τ (transEigenfun2D_w n s₀ m)) atTop (𝓝 0) := by
  apply tendsto_energyRatio_zero_of_sq
  have hkn_div : Tendsto (fun m : ℕ ↦ (transWavenumber2D n s₀ m * n) / (m : ℝ)) atTop (𝓝 1) :=
    (tendsto_mul_transWavenumber2D_div_atTop hn hs₀).congr fun _ ↦ by ring
  have hm_le : ∀ᶠ m : ℕ in atTop, (m : ℝ) ≤ transWavenumber2D n s₀ m * n := by
    filter_upwards [eventually_gt_atTop 0,
      eventually_transWavenumber2D_mem_Ioo_and_eq_zero hn hs₀] with m hm hspec
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    have hlt := lt_besselJDerivOrderZero_one_and_lt_besselJOrderZero hm_pos hs₀
    have h1 : besselJOrderZero (m : ℝ) s₀ < transWavenumber2D n s₀ m * n := by
      have hn0 : 0 < n := by linarith
      simpa [besselJOrderZero_natCast] using (div_lt_iff₀ hn0).mp hspec.1.1
    exact (lt_trans (lt_trans hlt.1 hlt.2) h1).le
  have hrad : Tendsto (fun m : ℕ ↦ radialBesselRatio (m : ℝ) (transWavenumber2D n s₀ m * n) τ)
      atTop (𝓝 0) :=
    tendsto_radialBesselRatio_zero_of_div_tendsto_one tendsto_natCast_atTop_atTop hkn_div hm_le hτ
  refine hrad.congr' ?_
  obtain ⟨m₀, hm₀⟩ := lemma_2_1 hn (s₀ + 1)
  filter_upwards [eventually_gt_atTop m₀,
    eventually_transWavenumber2D_mem_Ioo_and_eq_zero hn hs₀] with m hm hspec
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm)
  have hbound : besselJOrderZero (m : ℝ) (s₀ + 1) / n ≤ (m : ℝ) := by
    simpa [besselJOrderZero_natCast] using hm₀ m hm
  have hk_pos : 0 < transWavenumber2D n s₀ m :=
    lt_trans (div_pos (besselJNatZero_pos m hs₀) (by linarith)) hspec.1.1
  have hJk_pos : 0 < besselJ (m : ℝ) (transWavenumber2D n s₀ m) := by
    have hm_lt : (m : ℝ) < besselJOrderZero (m : ℝ) 1 :=
      (lt_besselJDerivOrderZero_one hm_pos).trans
        (besselJDerivOrderZero_one_lt_besselJOrderZero_one hm_pos)
    have hk_lt : transWavenumber2D n s₀ m < besselJOrderZero (m : ℝ) (s₀ + 1) / n := by
      simpa [besselJOrderZero_natCast] using hspec.1.2
    exact besselJ_pos_of_pos_of_lt_first_zero (by linarith) hk_pos
      (lt_trans (lt_of_lt_of_le hk_lt hbound) hm_lt)
  have hcw : Continuous (transEigenfun2D_w n s₀ m) :=
    (contDiff_unitDiskBesselCosMode m (transWavenumber2D n s₀ m * n)).continuous.const_mul _
  have hfac : ∀ r > 0, ∀ θ ∈ unitSphere 2,
      transEigenfun2D_w n s₀ m (r • θ) =
        besselJ (m : ℝ) (transWavenumber2D n s₀ m) * r ^ (-((((2 : ℕ) : ℝ) - 2) / 2)) *
          besselJ (m : ℝ) ((transWavenumber2D n s₀ m * n) * r) * ang2D m θ := by
    intro r _ θ hθ
    rw [transEigenfun2D_w_apply, unitDiskBesselCosMode_smul_unitSphere m _ r hθ]
    norm_num [rpow_zero]
    ring
  exact (energyRatioSq_of_radial_angular le_rfl hτ.1 hJk_pos.ne' hcw
    (ang2D_sphere_integral_pos m) hfac).symm

/-! ### Section 2.2: Three-dimensional transmission eigenmodes and Theorem 2.4 -/

/-- The 3D zonal solid harmonic polynomial `Y_m^0(x) = solidHarmonicCos m 0` evaluated on `ℝ³`. -/
private def ang3D (m : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  MvPolynomial.eval x.ofLp (Real.solidHarmonicCos m 0)

/-- The 3D spherical-Bessel zonal Helmholtz mode `j_m(s |x|) Y_m^0(x / |x|)` (Equations
(2.28)–(2.30)), constructed smoothly across the origin via `Real.ballHarmonicMode`. -/
def sphericalBesselMode3D (m : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (π / (2 * s)) * (s / 2) ^ ((m : ℝ) + 1 / 2) *
    Real.ballHarmonicMode m s (Real.solidHarmonicCos m 0) x

/-- Unfolding lemma for `sphericalBesselMode3D`. -/
@[simp]
theorem sphericalBesselMode3D_apply (m : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    sphericalBesselMode3D m s x =
      Real.sqrt (π / (2 * s)) * (s / 2) ^ ((m : ℝ) + 1 / 2) *
        Real.ballHarmonicMode m s (Real.solidHarmonicCos m 0) x := by rfl

/-- Radial-angular factorization of `sphericalBesselMode3D` along `r • θ` (`r > 0`, `θ ∈ S²`). -/
private lemma sphericalBesselMode3D_smul_unitSphere (m : ℕ) {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    {θ : EuclideanSpace ℝ (Fin 3)} (hθ : θ ∈ unitSphere 3) :
    sphericalBesselMode3D m s (r • θ) =
      Real.sqrt (π / (2 * s)) * r ^ (-(1 / 2 : ℝ)) *
        besselJ ((m : ℝ) + 1 / 2) (s * r) * ang3D m θ := by
  have hθ1 : ‖θ‖ = 1 := mem_unitSphere.mp hθ
  have hnr : ‖r • θ‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hθ1, mul_one]
  have hne : r • θ ≠ 0 := by rw [← norm_ne_zero_iff, hnr]; exact hr.ne'
  have hunit : ‖r • θ‖⁻¹ • (r • θ) = θ := by
    rw [hnr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hbm := Real.ballHarmonicMode_fin_three_spherical hs
    (Real.solidHarmonicCos_mem_harmonicSubmodule (Nat.zero_le m)) hne
  rw [sphericalBesselMode3D_apply, hbm, hunit, hnr]
  have hcancel : (s / 2) ^ ((m : ℝ) + 1 / 2) * (s / 2) ^ (-((m : ℝ) + 1 / 2)) = 1 := by
    rw [← rpow_add (half_pos hs), add_neg_cancel, rpow_zero]
  dsimp only [ang3D]
  calc Real.sqrt (π / (2 * s)) * (s / 2) ^ ((m : ℝ) + 1 / 2) *
        ((s / 2) ^ (-((m : ℝ) + 1 / 2)) * r ^ (-(1 / 2 : ℝ)) *
          besselJ ((m : ℝ) + 1 / 2) (s * r) * MvPolynomial.eval θ.ofLp (solidHarmonicCos m 0))
      = Real.sqrt (π / (2 * s)) *
          ((s / 2) ^ ((m : ℝ) + 1 / 2) * (s / 2) ^ (-((m : ℝ) + 1 / 2))) *
          r ^ (-(1 / 2 : ℝ)) * besselJ ((m : ℝ) + 1 / 2) (s * r) *
          MvPolynomial.eval θ.ofLp (solidHarmonicCos m 0) := by ring
    _ = Real.sqrt (π / (2 * s)) * r ^ (-(1 / 2 : ℝ)) *
          besselJ ((m : ℝ) + 1 / 2) (s * r) *
          MvPolynomial.eval θ.ofLp (solidHarmonicCos m 0) := by rw [hcancel, mul_one]

/-- Away from the origin, `sphericalBesselMode3D m s x` coincides with
`j_m(s ‖x‖) Y_m^0(x / ‖x‖)` (Equation (2.29)). -/
theorem sphericalBesselMode3D_eq_sphericalBesselJ (m : ℕ) {s : ℝ} (hs : 0 < s)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    sphericalBesselMode3D m s x =
      Real.sphericalBesselJ m (s * ‖x‖) *
        MvPolynomial.eval (‖x‖⁻¹ • x).ofLp (Real.solidHarmonicCos m 0) := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hθ : ‖x‖⁻¹ • x ∈ unitSphere 3 := by
    rw [mem_unitSphere, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le),
      inv_mul_cancel₀ hnx.ne']
  have hrep : ‖x‖ • (‖x‖⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
  have hfac := sphericalBesselMode3D_smul_unitSphere m hs hnx hθ
  rw [hrep] at hfac
  rw [hfac, Real.sphericalBesselJ_eq_sqrt_mul_besselJ_nat_add_half m (mul_pos hs hnx)]
  have hsqrt : Real.sqrt (π / (2 * s)) * ‖x‖ ^ (-(1 / 2 : ℝ)) =
      Real.sqrt (π / (2 * (s * ‖x‖))) := by
    rw [Real.rpow_neg hnx.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv,
      ← Real.sqrt_mul (div_nonneg pi_pos.le (by positivity))]
    congr 1
    field_simp [hs.ne', hnx.ne']
  dsimp only [ang3D]
  rw [← hsqrt]

/-- The 3D internal transmission eigenfunction `w_m` (Section 2.2, Equation (2.30)) associated with
`k_{l_m} = transWavenumber3D n s₀ m`, normalized so
`β_m / α_m = n^{-1/2} J_{m+1/2}(k n) / J_{m+1/2}(k)`. -/
def transEigenfun3D_w (n : ℝ) (s₀ m : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt n * besselJ ((m : ℝ) + 1 / 2) (transWavenumber3D n s₀ m) *
    sphericalBesselMode3D m (transWavenumber3D n s₀ m * n) x

/-- Unfolding lemma for `transEigenfun3D_w`. -/
@[simp]
theorem transEigenfun3D_w_apply (n : ℝ) (s₀ m : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    transEigenfun3D_w n s₀ m x =
      Real.sqrt n * besselJ ((m : ℝ) + 1 / 2) (transWavenumber3D n s₀ m) *
        sphericalBesselMode3D m (transWavenumber3D n s₀ m * n) x := by rfl

/-- The 3D external transmission eigenfunction `v_m` (Section 2.2, Equation (2.30)) associated with
`k_{l_m} = transWavenumber3D n s₀ m`. -/
def transEigenfun3D_v (n : ℝ) (s₀ m : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  besselJ ((m : ℝ) + 1 / 2) (transWavenumber3D n s₀ m * n) *
    sphericalBesselMode3D m (transWavenumber3D n s₀ m) x

/-- Unfolding lemma for `transEigenfun3D_v`. -/
@[simp]
theorem transEigenfun3D_v_apply (n : ℝ) (s₀ m : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    transEigenfun3D_v n s₀ m x =
      besselJ ((m : ℝ) + 1 / 2) (transWavenumber3D n s₀ m * n) *
        sphericalBesselMode3D m (transWavenumber3D n s₀ m) x := by rfl

/-- Continuity of `ang3D m` on `ℝ³`. -/
private lemma continuous_ang3D (m : ℕ) : Continuous (ang3D m) := by
  change Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
    MvPolynomial.eval x.ofLp (Real.solidHarmonicCos m 0)
  refine MvPolynomial.induction_on
    (motive := fun P : MvPolynomial (Fin 3) ℝ ↦
      Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval x.ofLp P)
    (Real.solidHarmonicCos m 0)
    (fun a ↦ by simpa using (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 3) ↦ a))
    (fun p q hp hq ↦ by
      simp only [map_add]
      exact hp.add hq)
    (fun p i hp ↦ by
      simp only [map_mul, MvPolynomial.eval_X]
      exact hp.mul (EuclideanSpace.proj i).continuous)

/-- Strict positivity of the angular `L²(S²)` norm of `ang3D m`. -/
private lemma ang3D_sphere_integral_pos (m : ℕ) :
    0 < ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ang3D m (θ : EuclideanSpace ℝ (Fin 3)) ^ 2 ∂(volume.toSphere) := by
  let pN : EuclideanSpace ℝ (Fin 3) := Real.sphericalPoint3D 1 0 0
  have hpN : pN ∈ unitSphere 3 := by
    rw [mem_unitSphere, Real.norm_sphericalPoint3D, abs_one]
  have hval : ang3D m pN = 1 := by
    dsimp only [ang3D, pN]
    rw [Real.eval_solidHarmonicCos_sphericalPoint3D (Nat.zero_le m) 1
      ⟨le_rfl, pi_pos.le⟩ 0, one_pow, one_mul, cos_zero, mul_zero, cos_zero, mul_one,
      Int.ofNat_zero, Real.assocLegendre_zero_right, Polynomial.legendre_eval_one]
  exact spherical_sq_integral_pos (continuous_ang3D m) hpN (by rw [hval]; norm_num)

/-- For `n > 1`, `s₀ ≥ 1`, and `j_{m + 1/2, s₀ + 1} / n ≤ m + 1/2`, the constructed 3D pair
`(transEigenfun3D_w n s₀ m, transEigenfun3D_v n s₀ m)` is a genuine 3D transmission eigenpair for
wavenumber `k_{l_m} = transWavenumber3D n s₀ m`. -/
theorem isTransmissionEigenpair_threeD {n : ℝ} (hn : 1 < n) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (m : ℕ)
    (hbound : besselJOrderZero ((m : ℝ) + 1 / 2) (s₀ + 1) / n ≤ (m : ℝ) + 1 / 2) :
    IsTransmissionEigenpair 3 n (transWavenumber3D n s₀ m)
      (transEigenfun3D_w n s₀ m) (transEigenfun3D_v n s₀ m) := by
  have hn0 : 0 < n := by linarith
  set ν : ℝ := (m : ℝ) + 1 / 2
  have hν : 0 < ν := by dsimp only [ν]; positivity
  set k : ℝ := transWavenumber3D n s₀ m
  have hspec := selectedTransWavenumber_mem_Ioo_and_eq_zero hν hn hs₀ hbound
  have hk_mem : k ∈ Ioo (besselJOrderZero ν s₀ / n) (besselJOrderZero ν (s₀ + 1) / n) := by
    simpa only [k, transWavenumber3D_apply] using hspec.1
  have hchar : transCharFun ν n k = 0 := by
    simpa only [k, transWavenumber3D_apply] using hspec.2
  have hk_pos : 0 < k := lt_trans (div_pos (besselJOrderZero_pos (by linarith) hs₀) hn0) hk_mem.1
  have hkn_mem : k * n ∈ Ioo (besselJOrderZero ν s₀) (besselJOrderZero ν (s₀ + 1)) :=
    ⟨(div_lt_iff₀ hn0).mp hk_mem.1, (lt_div_iff₀ hn0).mp hk_mem.2⟩
  have hJk_pos : 0 < besselJ ν k := by
    have hν_lt : ν < besselJOrderZero ν 1 :=
      (lt_besselJDerivOrderZero_one hν).trans (besselJDerivOrderZero_one_lt_besselJOrderZero_one hν)
    exact besselJ_pos_of_pos_of_lt_first_zero (by linarith) hk_pos
      (lt_trans (lt_of_lt_of_le hk_mem.2 hbound) hν_lt)
  have hJkn_ne : besselJ ν (k * n) ≠ 0 := besselJ_ne_zero_of_mem_Ioo_zeros hkn_mem
  have hsqrt_eq : Real.sqrt n * Real.sqrt (π / (2 * (k * n))) = Real.sqrt (π / (2 * k)) := by
    rw [← Real.sqrt_mul hn0.le]
    congr 1
    field_simp [hn0.ne', hk_pos.ne']
  have h2le : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hbm_w : ContDiff ℝ 2 (Real.ballHarmonicMode m (k * n) (Real.solidHarmonicCos m 0)) :=
    (Real.contDiff_ballHarmonicMode m (k * n) _).of_le h2le
  have hbm_v : ContDiff ℝ 2 (Real.ballHarmonicMode m k (Real.solidHarmonicCos m 0)) :=
    (Real.contDiff_ballHarmonicMode m k _).of_le h2le
  have hcw_mode : ContDiff ℝ 2 (sphericalBesselMode3D m (k * n)) := contDiff_const.mul hbm_w
  have hcv_mode : ContDiff ℝ 2 (sphericalBesselMode3D m k) := contDiff_const.mul hbm_v
  have hcw : ContDiff ℝ 2 (transEigenfun3D_w n s₀ m) := contDiff_const.mul hcw_mode
  have hcv : ContDiff ℝ 2 (transEigenfun3D_v n s₀ m) := contDiff_const.mul hcv_mode
  have hfac_w : ∀ r > 0, ∀ θ ∈ unitSphere 3,
      transEigenfun3D_w n s₀ m (r • θ) =
        (Real.sqrt (π / (2 * k)) * besselJ ν k) * r ^ (-((((3 : ℕ) : ℝ) - 2) / 2)) *
          besselJ ν ((k * n) * r) * ang3D m θ := by
    intro r hr θ hθ
    rw [transEigenfun3D_w_apply,
      sphericalBesselMode3D_smul_unitSphere m (mul_pos hk_pos hn0) hr hθ]
    have hexp : -((((3 : ℕ) : ℝ) - 2) / 2) = -(1 / 2 : ℝ) := by norm_num
    rw [hexp]
    calc Real.sqrt n * besselJ ν k *
          (Real.sqrt (π / (2 * (k * n))) * r ^ (-(1 / 2 : ℝ)) *
            besselJ ν ((k * n) * r) * ang3D m θ)
        = (Real.sqrt n * Real.sqrt (π / (2 * (k * n)))) * besselJ ν k *
          r ^ (-(1 / 2 : ℝ)) * besselJ ν ((k * n) * r) * ang3D m θ := by ring
      _ = Real.sqrt (π / (2 * k)) * besselJ ν k *
          r ^ (-(1 / 2 : ℝ)) * besselJ ν ((k * n) * r) * ang3D m θ := by rw [hsqrt_eq]
  have hfac_v : ∀ r > 0, ∀ θ ∈ unitSphere 3,
      transEigenfun3D_v n s₀ m (r • θ) =
        (Real.sqrt (π / (2 * k)) * besselJ ν (k * n)) * r ^ (-((((3 : ℕ) : ℝ) - 2) / 2)) *
          besselJ ν (k * r) * ang3D m θ := by
    intro r hr θ hθ
    rw [transEigenfun3D_v_apply, sphericalBesselMode3D_smul_unitSphere m hk_pos hr hθ]
    have hexp : -((((3 : ℕ) : ℝ) - 2) / 2) = -(1 / 2 : ℝ) := by norm_num
    rw [hexp]
    ring
  refine ⟨hk_pos, hcw, hcv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    have hlap_mode : Laplacian.laplacian (sphericalBesselMode3D m (k * n)) x =
        -((k * n) ^ 2) * sphericalBesselMode3D m (k * n) x := by
      change Laplacian.laplacian (fun y ↦ (Real.sqrt (π / (2 * (k * n))) *
          ((k * n) / 2) ^ ((m : ℝ) + 1 / 2)) *
        Real.ballHarmonicMode m (k * n) (Real.solidHarmonicCos m 0) y) x = _
      rw [laplacian_const_mul _ hbm_w x,
        Laplacian.laplacian_ballHarmonicMode (k * n)
          (Real.solidHarmonicCos_mem_harmonicSubmodule (Nat.zero_le m)) x,
        sphericalBesselMode3D_apply]
      ring
    change Laplacian.laplacian (fun y ↦ Real.sqrt n * besselJ ν k *
        sphericalBesselMode3D m (k * n) y) x +
      k ^ 2 * n ^ 2 * (Real.sqrt n * besselJ ν k * sphericalBesselMode3D m (k * n) x) = 0
    rw [laplacian_const_mul _ hcw_mode x, hlap_mode]
    ring
  · intro x _
    have hlap_mode : Laplacian.laplacian (sphericalBesselMode3D m k) x =
        -(k ^ 2) * sphericalBesselMode3D m k x := by
      change Laplacian.laplacian (fun y ↦ (Real.sqrt (π / (2 * k)) *
          (k / 2) ^ ((m : ℝ) + 1 / 2)) *
        Real.ballHarmonicMode m k (Real.solidHarmonicCos m 0) y) x = _
      rw [laplacian_const_mul _ hbm_v x,
        Laplacian.laplacian_ballHarmonicMode k
          (Real.solidHarmonicCos_mem_harmonicSubmodule (Nat.zero_le m)) x,
        sphericalBesselMode3D_apply]
      ring
    change Laplacian.laplacian (fun y ↦ besselJ ν (k * n) * sphericalBesselMode3D m k y) x +
      k ^ 2 * (besselJ ν (k * n) * sphericalBesselMode3D m k x) = 0
    rw [laplacian_const_mul _ hcv_mode x, hlap_mode]
    ring
  · intro x hx
    have h1 : x = (1 : ℝ) • x := (one_smul ℝ x).symm
    conv_lhs => rw [h1, hfac_w 1 zero_lt_one x hx]
    conv_rhs => rw [h1, hfac_v 1 zero_lt_one x hx]
    simp only [mul_one, one_rpow]
    ring
  · intro x hx
    have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ)) 1 := by
      simpa using Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl one_ne_zero)
    have hdw : normalDeriv (transEigenfun3D_w n s₀ m) x =
        Real.sqrt (π / (2 * k)) *
          (besselJ ν k * (-(1 / 2 : ℝ) * besselJ ν (k * n) +
            (k * n) * deriv (besselJ ν) (k * n))) * ang3D m x := by
      have hJ : HasDerivAt (fun t : ℝ ↦ besselJ ν ((k * n) * t))
          (deriv (besselJ ν) (k * n) * (k * n)) 1 := by
        have hmul : HasDerivAt (fun t : ℝ ↦ (k * n) * t) (k * n) 1 := by
          simpa using (hasDerivAt_id' (1 : ℝ)).const_mul (k * n)
        have hJ0 : HasDerivAt (besselJ ν) (deriv (besselJ ν) (k * n)) ((k * n) * 1) := by
          simpa [mul_one] using
            (analyticAt_besselJ ν (mul_pos hk_pos hn0)).differentiableAt.hasDerivAt
        exact hJ0.comp 1 hmul
      have hg : HasDerivAt
          (fun t : ℝ ↦ (Real.sqrt (π / (2 * k)) * besselJ ν k) *
            t ^ (-(1 / 2 : ℝ)) * besselJ ν ((k * n) * t) * ang3D m x)
          (Real.sqrt (π / (2 * k)) *
            (besselJ ν k * (-(1 / 2 : ℝ) * besselJ ν (k * n) +
              (k * n) * deriv (besselJ ν) (k * n))) * ang3D m x) 1 := by
        have hprod := ((hrpow.fun_mul hJ).const_mul (Real.sqrt (π / (2 * k)) * besselJ ν k))
          |>.mul_const (ang3D m x)
        convert hprod using 1
        · ext t; ring
        · simp only [one_rpow, mul_one]; ring
      refine normalDeriv_eq_of_ray_hasDerivAt (hcw.differentiable (by simp) x) hg ?_
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      have hexp : -((((3 : ℕ) : ℝ) - 2) / 2) = -(1 / 2 : ℝ) := by norm_num
      have h := hfac_w t ht x hx
      rw [hexp] at h
      exact h
    have hdv : normalDeriv (transEigenfun3D_v n s₀ m) x =
        Real.sqrt (π / (2 * k)) *
          (besselJ ν (k * n) * (-(1 / 2 : ℝ) * besselJ ν k +
            k * deriv (besselJ ν) k)) * ang3D m x := by
      have hJ : HasDerivAt (fun t : ℝ ↦ besselJ ν (k * t)) (deriv (besselJ ν) k * k) 1 := by
        have hmul : HasDerivAt (fun t : ℝ ↦ k * t) k 1 := by
          simpa using (hasDerivAt_id' (1 : ℝ)).const_mul k
        have hJ0 : HasDerivAt (besselJ ν) (deriv (besselJ ν) k) (k * 1) := by
          simpa [mul_one] using (analyticAt_besselJ ν hk_pos).differentiableAt.hasDerivAt
        exact hJ0.comp 1 hmul
      have hg : HasDerivAt
          (fun t : ℝ ↦ (Real.sqrt (π / (2 * k)) * besselJ ν (k * n)) *
            t ^ (-(1 / 2 : ℝ)) * besselJ ν (k * t) * ang3D m x)
          (Real.sqrt (π / (2 * k)) *
            (besselJ ν (k * n) * (-(1 / 2 : ℝ) * besselJ ν k +
              k * deriv (besselJ ν) k)) * ang3D m x) 1 := by
        have hprod := ((hrpow.fun_mul hJ).const_mul (Real.sqrt (π / (2 * k)) * besselJ ν (k * n)))
          |>.mul_const (ang3D m x)
        convert hprod using 1
        · ext t; ring
        · simp only [one_rpow, mul_one]; ring
      refine normalDeriv_eq_of_ray_hasDerivAt (hcv.differentiable (by simp) x) hg ?_
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      have hexp : -((((3 : ℕ) : ℝ) - 2) / 2) = -(1 / 2 : ℝ) := by norm_num
      have h := hfac_v t ht x hx
      rw [hexp] at h
      exact h
    rw [hdw, hdv]
    have hneu := radial_neumann_eq_of_transCharFun_eq_zero 3 hn0 hk_pos hchar
    have h3 : -((((3 : ℕ) : ℝ) - 2) / 2) = -(1 / 2 : ℝ) := by norm_num
    rw [h3] at hneu
    rw [hneu]
  · have hc_pos : 0 < Real.sqrt (π / (2 * k)) * besselJ ν k :=
      mul_pos (Real.sqrt_pos.mpr (div_pos pi_pos (by positivity))) hJk_pos
    have heq := ballEnergySq_of_radial_angular (by omega) zero_lt_one hcw.continuous hfac_w
    rw [ballEnergySq_apply, subBall_one] at heq
    rw [heq]
    exact mul_pos (mul_pos (sq_pos_of_pos hc_pos) (ang3D_sphere_integral_pos m))
      (radialBesselIntegral_one_pos hν (mul_pos hk_pos hn0))
  · have hc_ne : Real.sqrt (π / (2 * k)) * besselJ ν (k * n) ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr (div_pos pi_pos (by positivity))).ne' hJkn_ne
    have heq := ballEnergySq_of_radial_angular (by omega) zero_lt_one hcv.continuous hfac_v
    rw [ballEnergySq_apply, subBall_one] at heq
    rw [heq]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero hc_ne) (ang3D_sphere_integral_pos m))
      (radialBesselIntegral_one_pos hν hk_pos)

/-- Eventual transmission-eigenpair property for the 3D constructed sequence. -/
theorem eventually_isTransmissionEigenpair_threeD {n : ℝ} (hn : 1 < n) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    ∀ᶠ m : ℕ in atTop,
      IsTransmissionEigenpair 3 n (transWavenumber3D n s₀ m)
        (transEigenfun3D_w n s₀ m) (transEigenfun3D_v n s₀ m) := by
  obtain ⟨m₀, hm₀⟩ := lemma_2_1_threeD hn (s₀ + 1)
  filter_upwards [eventually_gt_atTop m₀] with m hm
  exact isTransmissionEigenpair_threeD hn hs₀ m (hm₀ m hm)

/-- **Theorem 2.4 (Three-dimensional surface localization, Section 2.2, lines 653–656)**: For
`n > 1`, `s₀ ≥ 1`, and fixed `τ ∈ (0, 1)`, both 3D transmission eigenfunction sequences `{w_m}`
and `{v_m}` associated with `k_{l_m} = transWavenumber3D n s₀ m` are surface-localized:
`lim_{m → ∞} ‖ψ_m‖_{L²(Ω_τ)} / ‖ψ_m‖_{L²(Ω)} = 0` for `ψ_m = w_m, v_m`. -/
theorem theorem_2_4 {n τ : ℝ} (hn : 1 < n) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun m : ℕ ↦ energyRatio τ (transEigenfun3D_w n s₀ m)) atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦ energyRatio τ (transEigenfun3D_v n s₀ m)) atTop (𝓝 0) := by
  have hn0 : 0 < n := by linarith
  have hν_atTop : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1 / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  constructor
  · apply tendsto_energyRatio_zero_of_sq
    have hkn_div : Tendsto (fun m : ℕ ↦ (transWavenumber3D n s₀ m * n) / ((m : ℝ) + 1 / 2))
        atTop (𝓝 1) :=
      (tendsto_mul_transWavenumber3D_div_atTop hn hs₀).congr fun _ ↦ by ring
    have hν_le : ∀ᶠ m : ℕ in atTop, (m : ℝ) + 1 / 2 ≤ transWavenumber3D n s₀ m * n := by
      filter_upwards [eventually_transWavenumber3D_mem_Ioo_and_eq_zero hn hs₀] with m hspec
      have hν : 0 < (m : ℝ) + 1 / 2 := by positivity
      have hlt := lt_besselJDerivOrderZero_one_and_lt_besselJOrderZero hν hs₀
      have h1 : besselJOrderZero ((m : ℝ) + 1 / 2) s₀ < transWavenumber3D n s₀ m * n :=
        (div_lt_iff₀ hn0).mp hspec.1.1
      exact (lt_trans (lt_trans hlt.1 hlt.2) h1).le
    have hrad := tendsto_radialBesselRatio_zero_of_div_tendsto_one hν_atTop hkn_div hν_le hτ
    refine hrad.congr' ?_
    obtain ⟨m₀, hm₀⟩ := lemma_2_1_threeD hn (s₀ + 1)
    filter_upwards [eventually_gt_atTop m₀,
      eventually_transWavenumber3D_mem_Ioo_and_eq_zero hn hs₀] with m hm hspec
    set ν : ℝ := (m : ℝ) + 1 / 2
    set k : ℝ := transWavenumber3D n s₀ m
    have hν : 0 < ν := by dsimp only [ν]; positivity
    have hk_pos : 0 < k :=
      lt_trans (div_pos (besselJOrderZero_pos (by linarith) hs₀) hn0) hspec.1.1
    have hJk_pos : 0 < besselJ ν k := by
      have hν_lt : ν < besselJOrderZero ν 1 :=
        (lt_besselJDerivOrderZero_one hν).trans
          (besselJDerivOrderZero_one_lt_besselJOrderZero_one hν)
      exact besselJ_pos_of_pos_of_lt_first_zero (by linarith) hk_pos
        (lt_trans (lt_of_lt_of_le hspec.1.2 (hm₀ m hm)) hν_lt)
    have hsqrt_eq : Real.sqrt n * Real.sqrt (π / (2 * (k * n))) = Real.sqrt (π / (2 * k)) := by
      rw [← Real.sqrt_mul hn0.le]; congr 1; field_simp [hn0.ne', hk_pos.ne']
    have hc_ne : Real.sqrt (π / (2 * k)) * besselJ ν k ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr (div_pos pi_pos (by positivity))).ne' hJk_pos.ne'
    have hcw : Continuous (transEigenfun3D_w n s₀ m) :=
      (((Real.contDiff_ballHarmonicMode m (k * n) _).continuous).const_mul _).const_mul _
    have hfac : ∀ r > 0, ∀ θ ∈ unitSphere 3,
        transEigenfun3D_w n s₀ m (r • θ) =
          (Real.sqrt (π / (2 * k)) * besselJ ν k) * r ^ (-((((3 : ℕ) : ℝ) - 2) / 2)) *
            besselJ ν ((k * n) * r) * ang3D m θ := by
      intro r hr θ hθ
      rw [transEigenfun3D_w_apply,
        sphericalBesselMode3D_smul_unitSphere m (mul_pos hk_pos hn0) hr hθ]
      have hexp : -((((3 : ℕ) : ℝ) - 2) / 2) = -(1 / 2 : ℝ) := by norm_num
      rw [hexp]
      calc Real.sqrt n * besselJ ν k *
            (Real.sqrt (π / (2 * (k * n))) * r ^ (-(1 / 2 : ℝ)) *
              besselJ ν ((k * n) * r) * ang3D m θ)
          = (Real.sqrt n * Real.sqrt (π / (2 * (k * n)))) * besselJ ν k *
            r ^ (-(1 / 2 : ℝ)) * besselJ ν ((k * n) * r) * ang3D m θ := by ring
        _ = Real.sqrt (π / (2 * k)) * besselJ ν k *
            r ^ (-(1 / 2 : ℝ)) * besselJ ν ((k * n) * r) * ang3D m θ := by rw [hsqrt_eq]
    exact (energyRatioSq_of_radial_angular (by omega) hτ.1 hc_ne hcw
      (ang3D_sphere_integral_pos m) hfac).symm
  · apply tendsto_energyRatio_zero_of_sq
    have hrad := tendsto_radialBesselRatio_zero_of_div_tendsto_lt_one hν_atTop
      (div_pos zero_lt_one hn0) ((div_lt_one hn0).mpr hn)
      (tendsto_transWavenumber3D_div_atTop hn hs₀) hτ
    refine hrad.congr' ?_
    filter_upwards [eventually_transWavenumber3D_mem_Ioo_and_eq_zero hn hs₀] with m hspec
    set ν : ℝ := (m : ℝ) + 1 / 2
    set k : ℝ := transWavenumber3D n s₀ m
    have hν : 0 < ν := by dsimp only [ν]; positivity
    have hk_pos : 0 < k :=
      lt_trans (div_pos (besselJOrderZero_pos (by linarith) hs₀) hn0) hspec.1.1
    have hkn_mem : k * n ∈ Ioo (besselJOrderZero ν s₀) (besselJOrderZero ν (s₀ + 1)) :=
      ⟨(div_lt_iff₀ hn0).mp hspec.1.1, (lt_div_iff₀ hn0).mp hspec.1.2⟩
    have hJkn_ne : besselJ ν (k * n) ≠ 0 := besselJ_ne_zero_of_mem_Ioo_zeros hkn_mem
    have hc_ne : Real.sqrt (π / (2 * k)) * besselJ ν (k * n) ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr (div_pos pi_pos (by positivity))).ne' hJkn_ne
    have hcv : Continuous (transEigenfun3D_v n s₀ m) :=
      (((Real.contDiff_ballHarmonicMode m k _).continuous).const_mul _).const_mul _
    have hfac : ∀ r > 0, ∀ θ ∈ unitSphere 3,
        transEigenfun3D_v n s₀ m (r • θ) =
          (Real.sqrt (π / (2 * k)) * besselJ ν (k * n)) * r ^ (-((((3 : ℕ) : ℝ) - 2) / 2)) *
            besselJ ν (k * r) * ang3D m θ := by
      intro r hr θ hθ
      rw [transEigenfun3D_v_apply, sphericalBesselMode3D_smul_unitSphere m hk_pos hr hθ]
      have hexp : -((((3 : ℕ) : ℝ) - 2) / 2) = -(1 / 2 : ℝ) := by norm_num
      rw [hexp]
      ring
    exact (energyRatioSq_of_radial_angular (by omega) hτ.1 hc_ne hcv
      (ang3D_sphere_integral_pos m) hfac).symm

/-! ### Theorem 2.1 (`thm:main1`): Complete result in `ℝ²` and `ℝ³` for all `n > 0, n ≠ 1` -/

/-- **Two-dimensional Theorem 2.1 (`thm:main1`, uniform in `τ`)**: For every positive constant
refractive index `n ≠ 1`, there exists a sequence of 2D transmission eigenpairs `(w_m, v_m)` on
the unit disk associated with eigenvalues `k_m → ∞` such that both `{w_m}` and `{v_m}` are
asymptotically surface-localized for every `τ ∈ (0, 1)`. -/
theorem theorem_2_1_twoD {n : ℝ} (hn0 : 0 < n) (hn1 : n ≠ 1) :
    ∃ (k : ℕ → ℝ) (w v : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ m, IsTransmissionEigenpair 2 n (k m) (w m) (v m)) ∧
      Tendsto k atTop atTop ∧
      IsSurfaceLocalizedSeq w ∧
      IsSurfaceLocalizedSeq v := by
  have hgt : ∀ {r : ℝ}, 1 < r →
      ∃ (k : ℕ → ℝ) (w v : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ),
        (∀ m, IsTransmissionEigenpair 2 r (k m) (w m) (v m)) ∧
        Tendsto k atTop atTop ∧
        IsSurfaceLocalizedSeq w ∧
        IsSurfaceLocalizedSeq v := by
    intro r hr
    obtain ⟨m₀, hm₀⟩ := lemma_2_1 hr 2
    refine ⟨fun m ↦ transWavenumber2D r 1 (m + (m₀ + 1)),
      fun m ↦ transEigenfun2D_w r 1 (m + (m₀ + 1)),
      fun m ↦ transEigenfun2D_v r 1 (m + (m₀ + 1)), ?_, ?_, ?_, ?_⟩
    · intro m
      exact isTransmissionEigenpair_twoD hr le_rfl (by omega) (hm₀ (m + (m₀ + 1)) (by omega))
    · exact (tendsto_transWavenumber2D_atTop hr le_rfl).comp (tendsto_add_atTop_nat (m₀ + 1))
    · rw [isSurfaceLocalizedSeq_iff]
      refine ⟨fun m ↦ ?_, fun τ hτ ↦
        (theorem_2_3 hr le_rfl hτ).comp (tendsto_add_atTop_nat (m₀ + 1))⟩
      rw [ballEnergySq_apply, subBall_one]
      exact (isTransmissionEigenpair_twoD hr le_rfl (by omega)
        (hm₀ (m + (m₀ + 1)) (by omega))).l2_pos_w
    · rw [isSurfaceLocalizedSeq_iff]
      refine ⟨fun m ↦ ?_, fun τ hτ ↦
        (theorem_2_2 hr le_rfl hτ).comp (tendsto_add_atTop_nat (m₀ + 1))⟩
      rw [ballEnergySq_apply, subBall_one]
      exact (isTransmissionEigenpair_twoD hr le_rfl (by omega)
        (hm₀ (m + (m₀ + 1)) (by omega))).l2_pos_v
  rcases lt_or_gt_of_ne hn1 with hlt | hgt1
  · obtain ⟨kt, wt, vt, heig, hk, hw, hv⟩ := hgt (one_lt_inv₀ hn0 |>.mpr hlt)
    exact ⟨fun m ↦ kt m / n, vt, wt,
      fun m ↦ (heig m).swap_of_inv hn0, hk.atTop_div_const hn0, hv, hw⟩
  · exact hgt hgt1

/-- **Three-dimensional Theorem 2.1 (`thm:main1`, uniform in `τ`)**: For every positive constant
refractive index `n ≠ 1`, there exists a sequence of 3D transmission eigenpairs `(w_m, v_m)` on
the unit ball in `ℝ³` associated with eigenvalues `k_m → ∞` such that both `{w_m}` and `{v_m}`
are asymptotically surface-localized for every `τ ∈ (0, 1)`. -/
theorem theorem_2_1_threeD {n : ℝ} (hn0 : 0 < n) (hn1 : n ≠ 1) :
    ∃ (k : ℕ → ℝ) (w v : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ),
      (∀ m, IsTransmissionEigenpair 3 n (k m) (w m) (v m)) ∧
      Tendsto k atTop atTop ∧
      IsSurfaceLocalizedSeq w ∧
      IsSurfaceLocalizedSeq v := by
  have hgt : ∀ {r : ℝ}, 1 < r →
      ∃ (k : ℕ → ℝ) (w v : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ),
        (∀ m, IsTransmissionEigenpair 3 r (k m) (w m) (v m)) ∧
        Tendsto k atTop atTop ∧
        IsSurfaceLocalizedSeq w ∧
        IsSurfaceLocalizedSeq v := by
    intro r hr
    obtain ⟨m₀, hm₀⟩ := lemma_2_1_threeD hr 2
    refine ⟨fun m ↦ transWavenumber3D r 1 (m + (m₀ + 1)),
      fun m ↦ transEigenfun3D_w r 1 (m + (m₀ + 1)),
      fun m ↦ transEigenfun3D_v r 1 (m + (m₀ + 1)), ?_, ?_, ?_, ?_⟩
    · intro m
      exact isTransmissionEigenpair_threeD hr le_rfl (m + (m₀ + 1)) (hm₀ (m + (m₀ + 1)) (by omega))
    · exact (tendsto_transWavenumber3D_atTop hr le_rfl).comp (tendsto_add_atTop_nat (m₀ + 1))
    · rw [isSurfaceLocalizedSeq_iff]
      refine ⟨fun m ↦ ?_, fun τ hτ ↦
        (theorem_2_4 hr le_rfl hτ).1.comp (tendsto_add_atTop_nat (m₀ + 1))⟩
      rw [ballEnergySq_apply, subBall_one]
      exact (isTransmissionEigenpair_threeD hr le_rfl (m + (m₀ + 1))
        (hm₀ (m + (m₀ + 1)) (by omega))).l2_pos_w
    · rw [isSurfaceLocalizedSeq_iff]
      refine ⟨fun m ↦ ?_, fun τ hτ ↦
        (theorem_2_4 hr le_rfl hτ).2.comp (tendsto_add_atTop_nat (m₀ + 1))⟩
      rw [ballEnergySq_apply, subBall_one]
      exact (isTransmissionEigenpair_threeD hr le_rfl (m + (m₀ + 1))
        (hm₀ (m + (m₀ + 1)) (by omega))).l2_pos_v
  rcases lt_or_gt_of_ne hn1 with hlt | hgt1
  · obtain ⟨kt, wt, vt, heig, hk, hw, hv⟩ := hgt (one_lt_inv₀ hn0 |>.mpr hlt)
    exact ⟨fun m ↦ kt m / n, vt, wt,
      fun m ↦ (heig m).swap_of_inv hn0, hk.atTop_div_const hn0, hv, hw⟩
  · exact hgt hgt1

/-- **Theorem 2.1 (`thm:main1`, Equation (2.3), lines 261–266)**: Consider the interior
transmission eigenvalue problem (1.1) on the unit ball `Ω ⊂ ℝ^N` (`N = 2` or `N = 3`) with
constant positive refractive index `n ≠ 1`. Then for any given `τ ∈ (0, 1)`, there exists a
sequence of transmission eigenfunctions `{(w_m, v_m)}_{m ∈ ℕ}` associated to eigenvalues `k_m`
such that `k_m → ∞` as `m → ∞` and
`lim_{m → ∞} ‖ψ_m‖_{L²(Ω_τ)} / ‖ψ_m‖_{L²(Ω)} = 0` for both `ψ_m = w_m` and `ψ_m = v_m`. -/
theorem theorem_2_1 {N : ℕ} (hN : N = 2 ∨ N = 3) {n τ : ℝ} (hn0 : 0 < n) (hn1 : n ≠ 1)
    (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ∃ (k : ℕ → ℝ) (w v : ℕ → EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ m, IsTransmissionEigenpair N n (k m) (w m) (v m)) ∧
      Tendsto k atTop atTop ∧
      Tendsto (fun m ↦ energyRatio τ (w m)) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ energyRatio τ (v m)) atTop (𝓝 0) := by
  rcases hN with rfl | rfl
  · obtain ⟨k, w, v, heig, hk, hw, hv⟩ := theorem_2_1_twoD hn0 hn1
    exact ⟨k, w, v, heig, hk, ((isSurfaceLocalizedSeq_iff w).mp hw).2 τ hτ,
      ((isSurfaceLocalizedSeq_iff v).mp hv).2 τ hτ⟩
  · obtain ⟨k, w, v, heig, hk, hw, hv⟩ := theorem_2_1_threeD hn0 hn1
    exact ⟨k, w, v, heig, hk, ((isSurfaceLocalizedSeq_iff w).mp hw).2 τ hτ,
      ((isSurfaceLocalizedSeq_iff v).mp hv).2 τ hτ⟩

end Papers.arxiv_2103_08415
