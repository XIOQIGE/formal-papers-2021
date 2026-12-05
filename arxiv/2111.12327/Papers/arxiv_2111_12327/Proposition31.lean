module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guo-Dong Hong, Chun-Yen Shen, "The Group
   Action Method and Radial Projection", arXiv:2111.12327, https://arxiv.org/abs/2111.12327.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12327.RadialSliceIdentity

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Proposition 3.1: Spherical Plancherel Identity for the Radial Radon Transform

Formalization of Proposition 3.1 (`main.tex`, Section 3.1,
lines 400–517) for all dimensions `1 ≤ d`, real Schwartz functions
`g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)`, and basepoints `x : EuclideanSpace ℝ (Fin d)`:
$$\int_{\mathbb{S}^{d-1}} \Bigl(\int_0^\infty g(x - t\omega) t^{d-1} \, dt\Bigr)^2 \, d\omega
  = \int_{\mathbb{S}^{d-1}} \Bigl\Vert\int_0^\infty
    \widehat{g_x(\cdot)|\cdot|^{d/2}}(t\omega) t^{d/2 - 1} \, dt\Bigr\Vert^2 \, d\omega.$$

The left-hand side is rewritten via radial ray rescaling and polar coordinates as the spatial
kernel integral for the homogeneous weight $W(y) = |y|^{d/2}$, while the $O(t^{-d})$ Fourier
decay hypothesis of `spatial_weight_eq_spherical_plancherel` is established by excising the
singularity at the origin with smooth dilated bump cutoffs `1 - b(δ⁻¹ • y)`, proving a
`δ`-independent integrable bound on order-`d` derivatives, and passing `δ → 0⁺` by dominated
convergence.

## Main declarations

- `Papers.arxiv_2111_12327.proposition_3_1`: Proposition 3.1 of `arXiv:2111.12327` for every
  `1 ≤ d`, `g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)`, and `x : EuclideanSpace ℝ (Fin d)`.

## Source correspondence

- `main.tex` (Section 3.1, Proposition 3.1, lines 400–517):
  `proposition_3_1` (with `‖...‖ ^ 2` modulus on the complex-valued Fourier integral).

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Real FourierTransform RealInnerProductSpace SchwartzMap LineDeriv
  Topology

namespace Papers.arxiv_2111_12327

section LeftHandSidePolar

private noncomputable def reflectTranslateSchwartz {d : ℕ}
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℝ) :=
  have hanti : AntilipschitzWith 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ x - y) := by
    intro y₁ y₂
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    have hdiff : (x - y₁) - (x - y₂) = -(y₁ - y₂) := by abel
    rw [hdiff, norm_neg]
  have htemp : Function.HasTemperateGrowth (fun y : EuclideanSpace ℝ (Fin d) ↦ x - y) :=
    (Function.HasTemperateGrowth.const x).sub
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).hasTemperateGrowth
  SchwartzMap.compCLMOfAntilipschitz ℝ htemp hanti g

private lemma reflectTranslateSchwartz_apply {d : ℕ}
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (x y : EuclideanSpace ℝ (Fin d)) :
    reflectTranslateSchwartz g x y = g (x - y) :=
  rfl

private lemma one_add_pow_le {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    (1 + a) ^ k ≤ (2 : ℝ) ^ k * (1 + a ^ k) := by
  rcases le_or_gt a 1 with h | h
  · calc (1 + a) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ ≤ (2 : ℝ) ^ k * (1 + a ^ k) := le_mul_of_one_le_right (by positivity)
          (by linarith [pow_nonneg ha k])
  · calc (1 + a) ^ k ≤ (2 * a) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ = (2 : ℝ) ^ k * a ^ k := mul_pow 2 a k
      _ ≤ (2 : ℝ) ^ k * (1 + a ^ k) := by gcongr; linarith

private lemma ray_integral_bound {d : ℕ} (hd : 1 ≤ d)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      |∫ u in Ioi (0 : ℝ), g (x - u • (ω : EuclideanSpace ℝ (Fin d))) * u ^ (d - 1)| ≤ M := by
  let E := EuclideanSpace ℝ (Fin d)
  let gx : 𝓢(E, ℝ) := reflectTranslateSchwartz g x
  obtain ⟨C₀, _, hC₀⟩ := gx.decay 0 0
  obtain ⟨Cd, _, hCd⟩ := gx.decay (d + 1) 0
  let M₀ : ℝ := (2 : ℝ) ^ (d + 1) * (C₀ + Cd)
  have hgx_dec : ∀ z : E, (1 + ‖z‖) ^ (d + 1) * |g (x - z)| ≤ M₀ := fun z ↦ by
    have h0 : |g (x - z)| ≤ C₀ := by
      simpa [gx, reflectTranslateSchwartz_apply g x z] using hC₀ z
    have hd1 : ‖z‖ ^ (d + 1) * |g (x - z)| ≤ Cd := by
      simpa [gx, reflectTranslateSchwartz_apply g x z] using hCd z
    calc (1 + ‖z‖) ^ (d + 1) * |g (x - z)|
        ≤ (2 : ℝ) ^ (d + 1) * (1 + ‖z‖ ^ (d + 1)) * |g (x - z)| :=
          mul_le_mul_of_nonneg_right (one_add_pow_le (norm_nonneg z) (d + 1)) (abs_nonneg _)
      _ = (2 : ℝ) ^ (d + 1) * (|g (x - z)| + ‖z‖ ^ (d + 1) * |g (x - z)|) := by ring
      _ ≤ M₀ := mul_le_mul_of_nonneg_left (add_le_add h0 hd1) (by positivity)
  have hint_dom : IntegrableOn (fun u : ℝ ↦ (1 + u) ^ (-2 : ℝ)) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · exact (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun u hu ↦
        Or.inl (by change 1 + u ≠ 0; linarith [hu.1])).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · refine (integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) zero_lt_one).mono'
        ((ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun u hu ↦
          Or.inl (by change 1 + u ≠ 0; linarith [hu.out])).aestronglyMeasurable
          measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hu) (by linarith) (by norm_num)
  let M : ℝ := M₀ * ∫ u in Ioi (0 : ℝ), (1 + u) ^ (-2 : ℝ)
  have hM : 0 ≤ M := mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Ioi fun u hu ↦ Real.rpow_nonneg (by linarith [hu.out]) _)
  refine ⟨M, hM, fun ω ↦ ?_⟩
  have hω : ‖(ω : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have hdom : IntegrableOn (fun u : ℝ ↦ M₀ * (1 + u) ^ (-2 : ℝ)) (Ioi 0) := hint_dom.const_mul M₀
  have hpt : ∀ u ∈ Ioi (0 : ℝ),
      ‖g (x - u • (ω : E)) * u ^ (d - 1)‖ ≤ M₀ * (1 + u) ^ (-2 : ℝ) := by
    intro u (hu : 0 < u)
    have hu1 : 0 < 1 + u := by linarith
    have hunorm : ‖u • (ω : E)‖ = u := by
      rw [norm_smul, Real.norm_of_nonneg hu.le, hω, mul_one]
    have hg_le : |g (x - u • (ω : E))| ≤ M₀ * (1 + u) ^ (-(d + 1 : ℝ)) := by
      rw [Real.rpow_neg hu1.le, inv_eq_one_div, mul_one_div, le_div_iff₀ (by positivity), mul_comm,
        show (d : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      simpa [hunorm] using hgx_dec (u • (ω : E))
    have hu_pow : u ^ (d - 1) ≤ (1 + u) ^ ((d - 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hu.le (by linarith) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu.le _)]
    calc |g (x - u • (ω : E))| * u ^ (d - 1)
        ≤ (M₀ * (1 + u) ^ (-(d + 1 : ℝ))) * (1 + u) ^ ((d - 1 : ℕ) : ℝ) :=
          mul_le_mul hg_le hu_pow (pow_nonneg hu.le _) (by positivity)
      _ = M₀ * (1 + u) ^ (-2 : ℝ) := by
          have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) hd
          rw [mul_assoc, ← Real.rpow_add hu1, hd_cast]; congr 2; ring
  have hint_line : IntegrableOn (fun u : ℝ ↦ g (x - u • (ω : E)) * u ^ (d - 1)) (Ioi 0) :=
    hdom.mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono hpt)
  calc |∫ u in Ioi (0 : ℝ), g (x - u • (ω : E)) * u ^ (d - 1)|
      = ‖∫ u in Ioi (0 : ℝ), g (x - u • (ω : E)) * u ^ (d - 1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u in Ioi (0 : ℝ), ‖g (x - u • (ω : E)) * u ^ (d - 1)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi (0 : ℝ), M₀ * (1 + u) ^ (-2 : ℝ) :=
        setIntegral_mono_on hint_line.norm hdom measurableSet_Ioi hpt
    _ = M := integral_const_mul M₀ _

private lemma ray_rescale_nonzero {d : ℕ} (hd : 1 ≤ d)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (x y : EuclideanSpace ℝ (Fin d)) (hy0 : y ≠ 0) :
    (∫ u in Ioi (0 : ℝ), g (x - u • y) * u ^ (d - 1)) =
      (‖y‖ ^ d)⁻¹ * radialRadonTransform g x ⟨‖y‖⁻¹ • y, by
        simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hy0).ne']⟩ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let ωy : sphere (0 : E) 1 := ⟨‖y‖⁻¹ • y, by simp [norm_smul, inv_mul_cancel₀ hr.ne']⟩
  have huy : ∀ u : ℝ, u • y = (u * ‖y‖) • (ωy : E) := fun u ↦ by
    simp [ωy, smul_smul, mul_assoc, mul_inv_cancel₀ hr.ne']
  have himg : (fun u : ℝ ↦ u * ‖y‖) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ mul_pos hu hr,
      fun hs ↦ ⟨s / ‖y‖, div_pos hs hr, div_mul_cancel₀ s hr.ne'⟩⟩
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasFDerivWithinAt (fun u : ℝ ↦ u * ‖y‖)
      (ContinuousLinearMap.toSpanSingleton ℝ ‖y‖) (Ioi 0) u := fun u _ ↦
    (by simpa using (hasDerivAt_id u).mul_const ‖y‖ :
      HasDerivAt _ ‖y‖ u).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ u * ‖y‖) (Ioi (0 : ℝ)) := fun _ _ _ _ h_eq ↦
    mul_right_cancel₀ hr.ne' h_eq
  have h1 : radialRadonTransform g x ωy =
      ∫ u in Ioi (0 : ℝ), ‖y‖ • (g (x - (u * ‖y‖) • (ωy : E)) * (u * ‖y‖) ^ (d - 1)) := by
    rw [radialRadonTransform_def]
    nth_rw 1 [← himg]
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      volume measurableSet_Ioi hderiv hinj _]
    simp [abs_of_pos hr]
  rw [h1, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [huy u, mul_pow, smul_eq_mul]
  have hpow : ‖y‖ * ‖y‖ ^ (d - 1) = ‖y‖ ^ d := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hd]
  have hne : ‖y‖ ^ d ≠ 0 := pow_ne_zero d hr.ne'
  calc g (x - (u * ‖y‖) • (ωy : E)) * u ^ (d - 1)
      = (‖y‖ ^ d)⁻¹ * (‖y‖ ^ d * (g (x - (u * ‖y‖) • (ωy : E)) * u ^ (d - 1))) := by
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = (‖y‖ ^ d)⁻¹ *
          (‖y‖ * (g (x - (u * ‖y‖) • (ωy : E)) * (u ^ (d - 1) * ‖y‖ ^ (d - 1)))) := by
        rw [← hpow]; ring

private lemma spatial_kernel_integrable {d : ℕ} (hd : 1 ≤ d)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      g (x - y) * (‖y‖ ^ ((d : ℝ) / 2)) ^ 2 *
        (∫ u in Ioi (0 : ℝ), g (x - u • y) * u ^ (d - 1))) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨M, hM, hray_bdd⟩ := ray_integral_bound hd g x
  have hmeas : AEStronglyMeasurable
      (fun y : E ↦ g (x - y) * (‖y‖ ^ ((d : ℝ) / 2)) ^ 2 *
        (∫ u in Ioi (0 : ℝ), g (x - u • y) * u ^ (d - 1))) volume :=
    (((g.continuous.comp (continuous_const.sub continuous_id)).mul
      ((continuous_norm.rpow_const (fun _ ↦ Or.inr (by positivity))).pow
        2)).aestronglyMeasurable).mul
      (StronglyMeasurable.integral_prod_right (by fun_prop)).aestronglyMeasurable
  have hh0_int : Integrable (fun y : E ↦ |g (x - y)|) :=
    (reflectTranslateSchwartz g x).integrable.abs
  refine (hh0_int.const_mul M).mono' hmeas (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hy0 : y = 0
  · subst hy0
    have hd_pos : (d : ℝ) / 2 ≠ 0 := by have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; positivity
    simp [Real.zero_rpow hd_pos, mul_nonneg hM (abs_nonneg _)]
  · have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let ωy : sphere (0 : E) 1 := ⟨‖y‖⁻¹ • y, by simp [norm_smul, inv_mul_cancel₀ hr.ne']⟩
    have hsq_eq : (‖y‖ ^ ((d : ℝ) / 2)) ^ 2 = ‖y‖ ^ d := by
      rw [← Real.rpow_natCast (‖y‖ ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul (norm_nonneg y),
        Nat.cast_ofNat, div_mul_cancel₀ (d : ℝ) two_ne_zero, Real.rpow_natCast]
    rw [hsq_eq, ray_rescale_nonzero hd g x y hy0, abs_mul, abs_mul, abs_inv, abs_pow, abs_norm,
      ← mul_assoc, mul_inv_cancel_right₀ (pow_ne_zero d hr.ne'), mul_comm]
    exact mul_le_mul_of_nonneg_right (hray_bdd ωy) (abs_nonneg _)

private lemma integral_radialRadonTransform_sq_eq_spatial {d : ℕ} (hd : 1 ≤ d)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (radialRadonTransform g x ω) ^ 2 ∂volume.toSphere =
    ∫ y : EuclideanSpace ℝ (Fin d),
      g (x - y) * (‖y‖ ^ ((d : ℝ) / 2)) ^ 2 *
        (∫ u in Ioi (0 : ℝ), g (x - u • y) * u ^ (d - 1)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have : Nontrivial E :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, ne_of_apply_ne (fun v ↦ v ⟨0, hd⟩) (by simp)⟩⟩
  let f : E → ℝ := fun y ↦
    g (x - y) * (‖y‖ ^ ((d : ℝ) / 2)) ^ 2 * (∫ u in Ioi (0 : ℝ), g (x - u • y) * u ^ (d - 1))
  have hf_int : Integrable f := spatial_kernel_integrable hd g x
  have hmp : MeasurePreserving (homeomorphUnitSphereProd E)
      (volume.comap (Subtype.val : ({(0 : E)}ᶜ : Set E) → E))
      ((volume : Measure E).toSphere.prod (.volumeIoiPow (d - 1))) := by
    convert (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
    exact finrank_euclideanSpace_fin.symm
  have hemp := (homeomorphUnitSphereProd E).measurableEmbedding
  have hsimp_pt : ∀ y : ({(0 : E)}ᶜ : Set E),
      f ((homeomorphUnitSphereProd E y).2.1 • (homeomorphUnitSphereProd E y).1.1) = f y.1 :=
    fun y ↦ by simp [homeomorphUnitSphereProd, homeomorphSphereProd,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr y.2)]
  have hf_comp : Integrable (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ f (p.2.1 • p.1.1))
      ((volume : Measure E).toSphere.prod (.volumeIoiPow (d - 1))) := by
    rw [← hmp.integrable_comp_emb hemp]
    exact ((integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp
      hf_int.integrableOn).congr (ae_of_all _ fun y ↦ (hsimp_pt y).symm)
  calc ∫ ω : sphere (0 : E) 1, (radialRadonTransform g x ω) ^ 2 ∂volume.toSphere
      = ∫ ω : sphere (0 : E) 1,
          (∫ t in Ioi (0 : ℝ), t ^ (d - 1) * f (t • (ω : E))) ∂(volume : Measure E).toSphere := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only
        have hω : ‖(ω : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
        have hsub : ∀ t ∈ Ioi (0 : ℝ), t ^ (d - 1) * f (t • (ω : E)) =
            (g (x - t • (ω : E)) * t ^ (d - 1)) * radialRadonTransform g x ω := by
          intro t (ht : 0 < t)
          have htω_ne : t • (ω : E) ≠ 0 :=
            smul_ne_zero ht.ne' (norm_ne_zero_iff.mp (by simp [hω]))
          have htω_norm : ‖t • (ω : E)‖ = t := by
            rw [norm_smul, Real.norm_of_nonneg ht.le, hω, mul_one]
          have hres := ray_rescale_nonzero hd g x (t • (ω : E)) htω_ne
          have hunit_eq : (⟨‖t • (ω : E)‖⁻¹ • (t • (ω : E)), by
              simp [norm_smul, Real.norm_of_nonneg ht.le, hω, inv_mul_cancel₀ ht.ne']⟩ :
              sphere (0 : E) 1) = ω :=
            Subtype.ext (by dsimp only; rw [htω_norm, smul_smul, inv_mul_cancel₀ ht.ne', one_smul])
          rw [hunit_eq, htω_norm] at hres
          have hsq_t : (t ^ ((d : ℝ) / 2)) ^ 2 = t ^ d := by
            rw [← Real.rpow_natCast (t ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul ht.le,
              Nat.cast_ofNat, div_mul_cancel₀ (d : ℝ) two_ne_zero, Real.rpow_natCast]
          dsimp only [f]; rw [htω_norm, hsq_t, hres]
          have ht_ne : t ^ d ≠ 0 := pow_ne_zero d ht.ne'
          field_simp
        rw [setIntegral_congr_fun measurableSet_Ioi hsub, integral_mul_const,
          radialRadonTransform_def, sq]
    _ = ∫ p : sphere (0 : E) 1 × Ioi (0 : ℝ), f (p.2.1 • p.1.1)
          ∂((volume : Measure E).toSphere.prod (.volumeIoiPow (d - 1))) := by
        rw [MeasureTheory.integral_prod _ hf_comp]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul,
          integral_subtype_comap (α := ℝ) (s := Ioi (0 : ℝ)) (μ := volume) measurableSet_Ioi
            fun r : ℝ ↦ Real.toNNReal (r ^ (d - 1)) • f (r • (ω : E)),
          setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_]
        · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), smul_eq_mul]
        · exact (measurable_subtype_coe.pow_const _).real_toNNReal
    _ = ∫ y : ({(0 : E)}ᶜ : Set E), f y.1
          ∂(volume.comap (Subtype.val : ({(0 : E)}ᶜ : Set E) → E)) := by
        have hint_eq := hmp.integral_comp hemp
          (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ f (p.2.1 • p.1.1))
        simp_rw [hsimp_pt] at hint_eq
        exact hint_eq.symm
    _ = ∫ y : E, f y := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]

end LeftHandSidePolar

section FourierDecayOfWeightedSchwartz

private noncomputable def cutoffBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def cutoffEta {d : ℕ} (δ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 - cutoffBump d (δ⁻¹ • y)

private lemma cutoffEta_nonneg {d : ℕ} (δ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ cutoffEta δ y := sub_nonneg.mpr (cutoffBump d).le_one

private lemma cutoffEta_le_one {d : ℕ} (δ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    cutoffEta δ y ≤ 1 := sub_le_self 1 (cutoffBump d).nonneg

private lemma cutoffEta_contDiff {d : ℕ} (δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoffEta (d := d) δ) :=
  contDiff_const.sub ((cutoffBump d).contDiff.comp (contDiff_id.const_smul δ⁻¹))

private lemma cutoffEta_eventuallyEq_zero {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ < δ) : cutoffEta δ =ᶠ[𝓝 y] 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hmem : δ⁻¹ • y ∈ ball (0 : E) (cutoffBump d).rIn := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
    change δ⁻¹ * ‖y‖ < 1; rwa [inv_mul_lt_one₀ hδ]
  exact ((continuous_const_smul δ⁻¹).continuousAt.tendsto.eventually
    ((cutoffBump d).eventuallyEq_one_of_mem_ball hmem)).mono fun z hz ↦ by simp [cutoffEta, hz]

private lemma cutoffEta_eventuallyEq_one {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {y : EuclideanSpace ℝ (Fin d)} (hy : 2 * δ < ‖y‖) : cutoffEta δ =ᶠ[𝓝 y] 1 := by
  refine Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hy)
    fun z (hz : 2 * δ < ‖z‖) ↦ ?_
  have hdist : (cutoffBump d).rOut ≤ dist (δ⁻¹ • z) 0 := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
    change 2 ≤ δ⁻¹ * ‖z‖; rw [le_inv_mul_iff₀ hδ]; linarith
  simp [cutoffEta, (cutoffBump d).zero_of_le_dist hdist]

private lemma norm_iteratedFDeriv_cutoffEta_le {d : ℕ} (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ m, ∀ (δ : ℝ) (y : EuclideanSpace ℝ (Fin d)), 0 < δ →
      ‖iteratedFDeriv ℝ i (cutoffEta δ) y‖ ≤ B * (δ⁻¹) ^ i := by
  let b := cutoffBump d
  obtain ⟨B₀, _, hB₀⟩ := b.hasCompactSupport.exists_bound_iteratedFDeriv b.contDiff m
  refine ⟨max 1 B₀, by positivity, fun i hi δ y hδ ↦ ?_⟩
  cases i with
  | zero =>
    rw [pow_zero, mul_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs,
      abs_of_nonneg (cutoffEta_nonneg δ y)]
    exact (cutoffEta_le_one δ y).trans (le_max_left 1 B₀)
  | succ k =>
    have hb_comp : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin d) ↦ b (δ⁻¹ • z)) :=
      b.contDiff.comp (contDiff_id.const_smul δ⁻¹)
    have heq : cutoffEta δ = (fun _ ↦ (1 : ℝ)) - (fun z ↦ b (δ⁻¹ • z)) := rfl
    rw [heq, iteratedFDeriv_sub_apply contDiffAt_const (hb_comp.of_le (mod_cast le_top)).contDiffAt,
      iteratedFDeriv_succ_const, Pi.zero_apply, zero_sub, norm_neg,
      iteratedFDeriv_comp_const_smul δ⁻¹ (b.contDiff.of_le (mod_cast le_top)),
      norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) _), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hB₀ (k + 1) hi (δ⁻¹ • y)).trans (le_max_right 1 B₀))
      (pow_nonneg (inv_nonneg.mpr hδ.le) _)

private noncomputable def cutoffWeight {d : ℕ} (δ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  cutoffEta δ y * ‖y‖ ^ ((d : ℝ) / 2)

private lemma cutoffWeight_contDiff {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoffWeight (d := d) δ) := by
  let E := EuclideanSpace ℝ (Fin d)
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (cutoffWeight (d := d) δ) (ball (0 : E) δ) := fun y hy ↦ by
    have h0 : cutoffWeight δ =ᶠ[𝓝 y] 0 :=
      (cutoffEta_eventuallyEq_zero hδ (mem_ball_zero_iff.mp hy)).mono fun z hz ↦ by
        simp [cutoffWeight, hz]
    exact (contDiffAt_const.congr_of_eventuallyEq h0).contDiffWithinAt
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (cutoffWeight (d := d) δ) ({(0 : E)}ᶜ) :=
    (cutoffEta_contDiff δ).contDiffOn.mul (contDiffOn_norm_rpow_compl_zero ((d : ℝ) / 2))
  refine contDiff_of_contDiffOn_union_of_isOpen h1 h2 ?_ isOpen_ball isOpen_compl_singleton
  ext y
  simp only [mem_union, mem_ball_zero_iff, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
  by_cases hy : y = 0
  · left; simpa [hy] using hδ
  · right; exact hy

private lemma iteratedFDeriv_cutoffWeight_eq_zero_of_lt {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ < δ) (m : ℕ) :
    iteratedFDeriv ℝ m (cutoffWeight δ) y = 0 := by
  have h0 : cutoffWeight δ =ᶠ[𝓝 y] 0 :=
    (cutoffEta_eventuallyEq_zero hδ hy).mono fun z hz ↦ by simp [cutoffWeight, hz]
  rw [(h0.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero]; rfl

private lemma norm_iteratedFDeriv_cutoffWeight_le {d : ℕ} (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (δ : ℝ) (y : EuclideanSpace ℝ (Fin d)), 0 < δ → y ≠ 0 →
      ‖iteratedFDeriv ℝ m (cutoffWeight δ) y‖ ≤ K * ‖y‖ ^ ((d : ℝ) / 2 - m) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨B, hB0, hB⟩ := norm_iteratedFDeriv_cutoffEta_le (d := d) m
  choose M hM0 hM using fun j ↦ norm_iteratedFDeriv_norm_rpow_le (d := d) ((d : ℝ) / 2) j
  let K : ℝ := max (M m)
    (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (B * (2 : ℝ) ^ i) * M (m - i))
  have hK0 : 0 ≤ K := le_trans (hM0 m) (le_max_left _ _)
  refine ⟨K, hK0, fun δ y hδ hy0 ↦ ?_⟩
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  by_cases h1 : ‖y‖ < δ
  · rw [iteratedFDeriv_cutoffWeight_eq_zero_of_lt hδ h1 m, norm_zero]
    exact mul_nonneg hK0 (Real.rpow_nonneg hy_pos.le _)
  · push Not at h1
    by_cases h2 : ‖y‖ ≤ 2 * δ
    · let S : Set E := {(0 : E)}ᶜ
      have hS_open : IsOpen S := isOpen_compl_singleton
      have hyS : y ∈ S := hy0
      rw [← iteratedFDerivWithin_of_isOpen m hS_open hyS]
      have hmul := norm_iteratedFDerivWithin_mul_le (cutoffEta_contDiff δ).contDiffOn
        (contDiffOn_norm_rpow_compl_zero ((d : ℝ) / 2)) hS_open.uniqueDiffOn hyS
        (mod_cast le_top : (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
      refine hmul.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg hy_pos.le _)))
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [iteratedFDerivWithin_of_isOpen i hS_open hyS,
        iteratedFDerivWithin_of_isOpen (m - i) hS_open hyS]
      have hinv_le : δ⁻¹ ≤ 2 * ‖y‖⁻¹ := by
        rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hδ hy_pos]; linarith
      have hpow_eta : (δ⁻¹) ^ i ≤ (2 : ℝ) ^ i * ‖y‖ ^ (-(i : ℝ)) := by
        simpa [mul_pow, Real.rpow_neg hy_pos.le, Real.rpow_natCast, inv_pow] using
          pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) hinv_le i
      have heta_i : ‖iteratedFDeriv ℝ i (cutoffEta δ) y‖ ≤ B * (2 : ℝ) ^ i * ‖y‖ ^ (-(i : ℝ)) :=
        (hB i hi_le δ y hδ).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow_eta hB0)
      have hw_i : ‖iteratedFDeriv ℝ (m - i) (fun z : E ↦ ‖z‖ ^ ((d : ℝ) / 2)) y‖ ≤
          M (m - i) * ‖y‖ ^ ((d : ℝ) / 2 - ((m - i : ℕ) : ℝ)) := hM (m - i) y hy0
      have hexp : ‖y‖ ^ (-(i : ℝ)) * ‖y‖ ^ ((d : ℝ) / 2 - ((m - i : ℕ) : ℝ)) =
          ‖y‖ ^ ((d : ℝ) / 2 - m) := by
        rw [← Real.rpow_add hy_pos, Nat.cast_sub hi_le]; congr 1; ring
      calc (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (cutoffEta δ) y‖ *
            ‖iteratedFDeriv ℝ (m - i) (fun z : E ↦ ‖z‖ ^ ((d : ℝ) / 2)) y‖
          ≤ (m.choose i : ℝ) * (B * (2 : ℝ) ^ i * ‖y‖ ^ (-(i : ℝ))) *
              (M (m - i) * ‖y‖ ^ ((d : ℝ) / 2 - ((m - i : ℕ) : ℝ))) := by gcongr
        _ = (m.choose i : ℝ) * (B * (2 : ℝ) ^ i) * M (m - i) * ‖y‖ ^ ((d : ℝ) / 2 - m) := by
              rw [← hexp]; ring
    · push Not at h2
      have h_eq : cutoffWeight δ =ᶠ[𝓝 y] fun z : E ↦ ‖z‖ ^ ((d : ℝ) / 2) :=
        (cutoffEta_eventuallyEq_one hδ h2).mono fun z hz ↦ by simp [cutoffWeight, hz]
      rw [(h_eq.iteratedFDeriv ℝ m).eq_of_nhds]
      exact (hM m y hy0).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hy_pos.le _))

private lemma cutoffWeight_hasTemperateGrowth {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (cutoffWeight (d := d) δ).HasTemperateGrowth := by
  let E := EuclideanSpace ℝ (Fin d)
  refine ⟨cutoffWeight_contDiff hδ, fun n ↦ ?_⟩
  obtain ⟨K, hK0, hK⟩ := norm_iteratedFDeriv_cutoffWeight_le (d := d) n
  refine ⟨d, K * max 1 (δ ^ ((d : ℝ) / 2 - n)), fun y ↦ ?_⟩
  by_cases hy : ‖y‖ < δ
  · rw [iteratedFDeriv_cutoffWeight_eq_zero_of_lt hδ hy n, norm_zero]; positivity
  · push Not at hy
    have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hδ hy).ne'
    have hr_le : ‖y‖ ^ ((d : ℝ) / 2 - n) ≤ max 1 (δ ^ ((d : ℝ) / 2 - n)) * (1 + ‖y‖) ^ d := by
      rcases le_or_gt 0 ((d : ℝ) / 2 - n) with hexp | hexp
      · calc ‖y‖ ^ ((d : ℝ) / 2 - n) ≤ (1 + ‖y‖) ^ ((d : ℝ) / 2 - n) :=
              Real.rpow_le_rpow (norm_nonneg y) (by linarith) hexp
          _ ≤ (1 + ‖y‖) ^ (d : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg y]) (by linarith)
          _ ≤ max 1 (δ ^ ((d : ℝ) / 2 - n)) * (1 + ‖y‖) ^ d := by
              rw [Real.rpow_natCast]; exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
      · calc ‖y‖ ^ ((d : ℝ) / 2 - n) ≤ δ ^ ((d : ℝ) / 2 - n) :=
              Real.rpow_le_rpow_of_nonpos hδ hy hexp.le
          _ ≤ max 1 (δ ^ ((d : ℝ) / 2 - n)) * (1 + ‖y‖) ^ d := by
              simpa using mul_le_mul (le_max_right (1 : ℝ) _)
                (one_le_pow₀ (by linarith [norm_nonneg y])) zero_le_one (by positivity)
    simpa [mul_assoc] using (hK δ y hδ hy0).trans (mul_le_mul_of_nonneg_left hr_le hK0)

private lemma integrable_radDom {d : ℕ} (hd : 1 ≤ d) {A₁ A₂ : ℝ} (hA₂ : 0 ≤ A₂) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      if ‖y‖ ≤ 1 then A₁ * ‖y‖ ^ (-(d : ℝ) / 2) else A₂ * (1 + ‖y‖) ^ (-(d + 1 : ℝ))) := by
  let E := EuclideanSpace ℝ (Fin d)
  have : Nontrivial E :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, ne_of_apply_ne (fun v ↦ v ⟨0, hd⟩) (by simp)⟩⟩
  let radDom : ℝ → ℝ := fun r ↦
    if r ≤ 1 then A₁ * r ^ (-(d : ℝ) / 2) else A₂ * (1 + r) ^ (-(d + 1 : ℝ))
  change Integrable (fun y : E ↦ radDom ‖y‖)
  rw [integrable_fun_norm_addHaar (μ := volume) (f := radDom),
    finrank_euclideanSpace_fin, ← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h_rpow : IntegrableOn (fun r : ℝ ↦ A₁ * r ^ ((d : ℝ) / 2 - 1)) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow'
          (by have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; linarith))).const_mul A₁
    refine h_rpow.congr_fun (fun r (hr : r ∈ Ioc 0 1) ↦ ?_) measurableSet_Ioc
    simp only [radDom, hr.2, ↓reduceIte, smul_eq_mul]
    have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hd
    rw [← Real.rpow_natCast r (d - 1), hd_cast, mul_left_comm, ← Real.rpow_add hr.1]
    congr 2; ring
  · have hr2 : IntegrableOn (fun r : ℝ ↦ A₂ * r ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) zero_lt_one).const_mul A₂
    have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (d - 1) * (A₂ * (1 + r) ^ (-(d + 1 : ℝ))))
        (Ioi 1) :=
      (continuousOn_id.pow _).mul (continuousOn_const.mul
        ((continuousOn_const.add continuousOn_id).rpow_const fun r hr ↦
          Or.inl (by change 1 + r ≠ 0; linarith [hr.out])))
    have hmeas : AEStronglyMeasurable
        (fun r : ℝ ↦ r ^ (d - 1) • radDom r) (volume.restrict (Ioi 1)) :=
      (hcont.aestronglyMeasurable measurableSet_Ioi).congr
        ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 1 < r) ↦ by
          simp [radDom, not_le.mpr hr])
    refine hr2.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hr1 : 0 < 1 + r := by linarith
    simp only [radDom, not_le.mpr hr, ↓reduceIte, smul_eq_mul]
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0.le _)
      (mul_nonneg hA₂ (Real.rpow_nonneg hr1.le _)))]
    have hpow : r ^ (d - 1) * (1 + r) ^ (-(d + 1 : ℝ)) ≤ r ^ (-2 : ℝ) := by
      have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hd
      calc r ^ (d - 1) * (1 + r) ^ (-(d + 1 : ℝ))
          ≤ (1 + r) ^ (d - 1) * (1 + r) ^ (-(d + 1 : ℝ)) := by gcongr; linarith
        _ = (1 + r) ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast, hd_cast, ← Real.rpow_add hr1]; congr 1; ring
        _ ≤ r ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by norm_num)
    simpa [mul_left_comm] using mul_le_mul_of_nonneg_left hpow hA₂

private lemma cutoff_schwartz_fourier_unif {d : ℕ} (hd : 1 ≤ d)
    (gx : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    ∃ C_unif : ℝ, 0 ≤ C_unif ∧ ∀ {δ : ℝ}, 0 < δ → ∀ (ξ : EuclideanSpace ℝ (Fin d)),
      ‖ξ‖ ^ d *
        ‖𝓕 (⇑((SchwartzMap.smulLeftCLM ℝ (cutoffWeight δ) gx).postcompCLM
          Complex.ofRealCLM)) ξ‖ ≤ C_unif := by
  let E := EuclideanSpace ℝ (Fin d)
  choose K hK0 hK using fun m ↦ norm_iteratedFDeriv_cutoffWeight_le (d := d) m
  have hgx0 : ∀ j : ℕ, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ y : E, ‖iteratedFDeriv ℝ j (⇑gx) y‖ ≤ C₀ := fun j ↦
    let ⟨C₀, hC₀_pos, hC₀⟩ := gx.decay 0 j; ⟨C₀, hC₀_pos.le, fun y ↦ by simpa using hC₀ y⟩
  choose C₀ hC₀0 hC₀ using hgx0
  have hgx1 : ∀ j : ℕ, ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ y : E, ‖y‖ ^ (2 * d + 1) * ‖iteratedFDeriv ℝ j (⇑gx) y‖ ≤ C₁ := fun j ↦
    let ⟨C₁, hC₁_pos, hC₁⟩ := gx.decay (2 * d + 1) j; ⟨C₁, hC₁_pos.le, hC₁⟩
  choose C₁ hC₁0 hC₁ using hgx1
  let A₁ : ℝ := ∑ m ∈ Finset.range (d + 1), (d.choose m : ℝ) * K m * C₀ (d - m)
  let A₂ : ℝ := ∑ m ∈ Finset.range (d + 1),
    (d.choose m : ℝ) * K m * ((2 : ℝ) ^ (d + 1) * C₁ (d - m))
  have hA₂ : 0 ≤ A₂ := Finset.sum_nonneg fun m _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hK0 m)) (mul_nonneg (by positivity) (hC₁0 (d - m)))
  let F_dom : E → ℝ := fun y ↦
    if ‖y‖ ≤ 1 then A₁ * ‖y‖ ^ (-(d : ℝ) / 2) else A₂ * (1 + ‖y‖) ^ (-(d + 1 : ℝ))
  have hF_dom_nonneg : ∀ y : E, 0 ≤ F_dom y := fun y ↦ by
    have hA₁ : 0 ≤ A₁ := Finset.sum_nonneg fun m _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hK0 m)) (hC₀0 (d - m))
    dsimp [F_dom]; split_ifs
    · exact mul_nonneg hA₁ (Real.rpow_nonneg (norm_nonneg y) _)
    · exact mul_nonneg hA₂ (Real.rpow_nonneg (by linarith [norm_nonneg y]) _)
  have hF_dom_int : Integrable F_dom := integrable_radDom hd hA₂
  have hu_bound : ∀ {δ : ℝ} (hδ : 0 < δ) (y : E),
      ‖iteratedFDeriv ℝ d (⇑(SchwartzMap.smulLeftCLM ℝ (cutoffWeight δ) gx)) y‖ ≤ F_dom y := by
    intro δ hδ y
    have hfun : (⇑(SchwartzMap.smulLeftCLM ℝ (cutoffWeight δ) gx) : E → ℝ) =
        fun z ↦ cutoffWeight δ z * gx z := funext fun z ↦ by
      rw [SchwartzMap.smulLeftCLM_apply_apply (cutoffWeight_hasTemperateGrowth hδ), smul_eq_mul]
    rw [hfun]
    by_cases hy0 : y = 0
    · subst hy0
      have h0 : (fun z : E ↦ cutoffWeight δ z * gx z) =ᶠ[𝓝 0] 0 :=
        (cutoffEta_eventuallyEq_zero hδ (by simpa using hδ)).mono fun z hz ↦ by
          simp [cutoffWeight, hz]
      rw [(h0.iteratedFDeriv ℝ d).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      exact hF_dom_nonneg 0
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      refine (norm_iteratedFDeriv_mul_le (cutoffWeight_contDiff hδ) (gx.smooth ⊤) y
        (mod_cast le_top : (d : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).trans ?_
      dsimp only [F_dom]; split_ifs with hy1
      · rw [Finset.sum_mul]; refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm_le : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hpow_le : ‖y‖ ^ ((d : ℝ) / 2 - m) ≤ ‖y‖ ^ (-(d : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge hy_pos hy1
            (by have : (m : ℝ) ≤ d := Nat.cast_le.mpr hm_le; linarith)
        have hk : ‖iteratedFDeriv ℝ m (cutoffWeight δ) y‖ ≤ K m * ‖y‖ ^ (-(d : ℝ) / 2) :=
          (hK m δ y hδ hy0).trans (mul_le_mul_of_nonneg_left hpow_le (hK0 m))
        calc (d.choose m : ℝ) * ‖iteratedFDeriv ℝ m (cutoffWeight δ) y‖ *
              ‖iteratedFDeriv ℝ (d - m) (⇑gx) y‖
            ≤ (d.choose m : ℝ) * (K m * ‖y‖ ^ (-(d : ℝ) / 2)) * C₀ (d - m) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)) (hC₀ (d - m) y)
                (norm_nonneg _) (by have := hK0 m; positivity)
          _ = (d.choose m : ℝ) * K m * C₀ (d - m) * ‖y‖ ^ (-(d : ℝ) / 2) := by ring
      · push Not at hy1
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun m _ ↦ ?_
        have hy1_pos : 0 < 1 + ‖y‖ := by linarith
        have hpow1 : ‖y‖ ^ ((d : ℝ) / 2 - m) ≤ ‖y‖ ^ d := by
          rw [← Real.rpow_natCast ‖y‖ d]
          exact Real.rpow_le_rpow_of_exponent_le hy1.le (by linarith)
        have hterm : ‖y‖ ^ d * ‖iteratedFDeriv ℝ (d - m) (⇑gx) y‖ ≤
            ((2 : ℝ) ^ (d + 1) * C₁ (d - m)) * (1 + ‖y‖) ^ (-(d + 1 : ℝ)) := by
          have h_nat : (1 + ‖y‖) ^ ((d : ℝ) + 1) = (1 + ‖y‖) ^ (d + 1) := by
            rw [show (d : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
          rw [Real.rpow_neg hy1_pos.le, inv_eq_one_div, mul_one_div, le_div_iff₀ (by positivity),
            h_nat]
          calc ‖y‖ ^ d * ‖iteratedFDeriv ℝ (d - m) (⇑gx) y‖ * (1 + ‖y‖) ^ (d + 1)
              ≤ ‖y‖ ^ d * ‖iteratedFDeriv ℝ (d - m) (⇑gx) y‖ * (2 * ‖y‖) ^ (d + 1) := by
                gcongr; linarith
            _ = (2 : ℝ) ^ (d + 1) * (‖y‖ ^ (2 * d + 1) * ‖iteratedFDeriv ℝ (d - m) (⇑gx) y‖) := by
                rw [mul_pow, show 2 * d + 1 = d + (d + 1) by omega, pow_add]; ring
            _ ≤ (2 : ℝ) ^ (d + 1) * C₁ (d - m) := by gcongr; exact hC₁ (d - m) y
        have hk : ‖iteratedFDeriv ℝ m (cutoffWeight δ) y‖ ≤ K m * ‖y‖ ^ d :=
          (hK m δ y hδ hy0).trans (mul_le_mul_of_nonneg_left hpow1 (hK0 m))
        calc (d.choose m : ℝ) * ‖iteratedFDeriv ℝ m (cutoffWeight δ) y‖ *
              ‖iteratedFDeriv ℝ (d - m) (⇑gx) y‖
            ≤ (d.choose m : ℝ) * (K m * ‖y‖ ^ d) * ‖iteratedFDeriv ℝ (d - m) (⇑gx) y‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _))
                (norm_nonneg _)
          _ = (d.choose m : ℝ) * K m * (‖y‖ ^ d * ‖iteratedFDeriv ℝ (d - m) (⇑gx) y‖) := by ring
          _ ≤ (d.choose m : ℝ) * K m *
                (((2 : ℝ) ^ (d + 1) * C₁ (d - m)) * (1 + ‖y‖) ^ (-(d + 1 : ℝ))) :=
              mul_le_mul_of_nonneg_left hterm (mul_nonneg (Nat.cast_nonneg _) (hK0 m))
          _ = (d.choose m : ℝ) * K m * ((2 : ℝ) ^ (d + 1) * C₁ (d - m)) *
                (1 + ‖y‖) ^ (-(d + 1 : ℝ)) := by ring
  let I_dom : ℝ := ∫ y : E, F_dom y
  have hI_dom_nonneg : 0 ≤ I_dom := integral_nonneg hF_dom_nonneg
  refine ⟨(Real.sqrt d / (2 * Real.pi)) ^ d * I_dom, by positivity, fun {δ} hδ ξ ↦ ?_⟩
  let uδ : 𝓢(E, ℝ) := SchwartzMap.smulLeftCLM ℝ (cutoffWeight δ) gx
  let hδ_s : 𝓢(E, ℂ) := uδ.postcompCLM Complex.ofRealCLM
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun j : Fin d ↦ |ξ j|)
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let ei : E := EuclideanSpace.single i 1
  let v : Fin d → E := fun _ ↦ ei
  have hei_norm : ‖ei‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i
  have hinner : ∀ j : Fin d, ⟪ξ, v j⟫ = ξ i := fun _ ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [v, ei, dotProduct]
  have hf_deriv := SchwartzMap.fourier_iteratedLineDerivOp_apply hδ_s v ξ
  have h_norm_lhs : (2 * Real.pi * |ξ i|) ^ d * ‖𝓕 (⇑hδ_s) ξ‖ = ‖𝓕 (⇑(∂^{v} hδ_s)) ξ‖ := by
    simp_rw [SchwartzMap.fourier_coe] at hf_deriv
    rw [hf_deriv]
    simp only [hinner, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      norm_mul, norm_pow, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
  have h_norm_rhs : ‖𝓕 (⇑(∂^{v} hδ_s)) ξ‖ ≤ I_dom := by
    refine (Real.norm_fourier_le_integral_norm _ ξ).trans ?_
    refine integral_mono (∂^{v} hδ_s).integrable.norm hF_dom_int fun y ↦ ?_
    rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    have hop : ‖iteratedFDeriv ℝ d (⇑hδ_s) y v‖ ≤ ‖iteratedFDeriv ℝ d (⇑hδ_s) y‖ := by
      simpa [v, hei_norm] using
        ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ d (⇑hδ_s) y) v
    have hclm_le : ‖Complex.ofRealCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp
    have hcomp_norm : ‖iteratedFDeriv ℝ d (⇑hδ_s) y‖ ≤ ‖iteratedFDeriv ℝ d (⇑uδ) y‖ := by
      change ‖iteratedFDeriv ℝ d (Complex.ofRealCLM ∘ ⇑uδ) y‖ ≤ _
      exact (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (uδ.smooth ⊤).contDiffAt
        (mod_cast le_top : (d : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).trans
        (mul_le_of_le_one_left (norm_nonneg _) hclm_le)
    exact hop.trans (hcomp_norm.trans (hu_bound hδ y))
  have hξ_le : ‖ξ‖ ≤ Real.sqrt d * |ξ i| := by
    have hsq : ‖ξ‖ ^ 2 ≤ (Real.sqrt d * |ξ i|) ^ 2 := by
      have hsum : ‖ξ‖ ^ 2 = ∑ j : Fin d, (ξ j) ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq ξ
      rw [hsum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), sq_abs]
      calc ∑ j : Fin d, (ξ j) ^ 2 ≤ ∑ _j : Fin d, (ξ i) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [← sq_abs (ξ j), ← sq_abs (ξ i)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hi j (Finset.mem_univ j)) 2
        _ = (d : ℝ) * (ξ i) ^ 2 := by simp
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  calc ‖ξ‖ ^ d * ‖𝓕 (⇑hδ_s) ξ‖ ≤ (Real.sqrt d * |ξ i|) ^ d * ‖𝓕 (⇑hδ_s) ξ‖ := by gcongr
    _ = (Real.sqrt d / (2 * Real.pi)) ^ d * ((2 * Real.pi * |ξ i|) ^ d * ‖𝓕 (⇑hδ_s) ξ‖) := by
          have hpi : (2 * Real.pi) ^ d ≠ 0 := pow_ne_zero d (by positivity)
          rw [div_pow, mul_pow, mul_pow]; field_simp [hpi]; ring
    _ ≤ (Real.sqrt d / (2 * Real.pi)) ^ d * I_dom := by gcongr; rw [h_norm_lhs]; exact h_norm_rhs

private lemma norm_rpow_half_fourier_decay {d : ℕ} (hd : 1 ≤ d)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ), 1 ≤ t →
      ‖𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ ((g (x - y) * ‖y‖ ^ ((d : ℝ) / 2) : ℝ) : ℂ))
        (t • (ω : EuclideanSpace ℝ (Fin d)))‖ ≤ C * t ^ (-(d : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let gx : 𝓢(E, ℝ) := reflectTranslateSchwartz g x
  obtain ⟨C_unif, hC_unif_nonneg, h_unif⟩ := cutoff_schwartz_fourier_unif hd gx
  have htemp : Function.HasTemperateGrowth (fun z : E ↦ (1 + ‖z‖ ^ 2) ^ d) :=
    ((Function.HasTemperateGrowth.const 1).add (Function.hasTemperateGrowth_norm_sq E)).pow d
  let domS : 𝓢(E, ℝ) := SchwartzMap.smulLeftCLM ℝ (fun z : E ↦ (1 + ‖z‖ ^ 2) ^ d) gx
  have hdom_int : Integrable (fun y : E ↦ (2 : ℝ) ^ d * |domS y|) :=
    domS.integrable.abs.const_mul ((2 : ℝ) ^ d)
  refine ⟨C_unif, hC_unif_nonneg, fun ω t ht ↦ ?_⟩
  let ξ : E := t • (ω : E)
  let δ : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ))⁻¹
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ inv_pos.mpr (by positivity)
  let h_of : ℕ → 𝓢(E, ℂ) := fun n ↦
    (SchwartzMap.smulLeftCLM ℝ (cutoffWeight (δ n)) gx).postcompCLM Complex.ofRealCLM
  have hh_val : ∀ (n : ℕ) (y : E), h_of n y =
      ((cutoffEta (δ n) y * ‖y‖ ^ ((d : ℝ) / 2) * g (x - y) : ℝ) : ℂ) := fun n y ↦ by
    dsimp [h_of]
    rw [SchwartzMap.smulLeftCLM_apply_apply (cutoffWeight_hasTemperateGrowth (hδ_pos n)),
      smul_eq_mul, cutoffWeight, reflectTranslateSchwartz_apply]
  have h_tendsto : Tendsto (fun n : ℕ ↦ 𝓕 (⇑(h_of n)) ξ) atTop
      (𝓝 (𝓕 (fun y : E ↦ ((g (x - y) * ‖y‖ ^ ((d : ℝ) / 2) : ℝ) : ℂ)) ξ)) := by
    simp only [Real.fourier_eq]
    refine tendsto_integral_of_dominated_convergence
      (fun y : E ↦ (2 : ℝ) ^ d * |domS y|) ?_ hdom_int ?_ ?_
    · intro n; refine (Continuous.smul ?_ (h_of n).continuous).aestronglyMeasurable; fun_prop
    · intro n; refine ae_of_all _ fun y ↦ ?_
      have hsmul_apply : domS y = (1 + ‖y‖ ^ 2) ^ d * g (x - y) := by
        dsimp [domS]
        rw [SchwartzMap.smulLeftCLM_apply_apply htemp, smul_eq_mul, reflectTranslateSchwartz_apply]
      have h_norm_e : ∀ (θ : ℝ) (z : ℂ), ‖(𝐞 θ : Circle) • z‖ = ‖z‖ := fun θ z ↦ by
        rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
      have hy_rpow : ‖y‖ ^ ((d : ℝ) / 2) ≤ (2 : ℝ) ^ d * (1 + ‖y‖ ^ 2) ^ d := by
        have h1y : 1 + ‖y‖ ≤ 2 * (1 + ‖y‖ ^ 2) := by
          rcases le_or_gt ‖y‖ 1 with h | h
          · nlinarith [norm_nonneg y, sq_nonneg ‖y‖]
          · nlinarith [norm_nonneg y, sq_nonneg (‖y‖ - 1)]
        calc ‖y‖ ^ ((d : ℝ) / 2) ≤ (1 + ‖y‖) ^ ((d : ℝ) / 2) :=
              Real.rpow_le_rpow (norm_nonneg y) (by linarith) (by positivity)
          _ ≤ (1 + ‖y‖) ^ (d : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg y]) (by linarith)
          _ ≤ (2 * (1 + ‖y‖ ^ 2)) ^ d := by
              rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (by linarith [norm_nonneg y]) h1y d
          _ = (2 : ℝ) ^ d * (1 + ‖y‖ ^ 2) ^ d := mul_pow 2 (1 + ‖y‖ ^ 2) d
      rw [h_norm_e, hh_val n y, Complex.norm_real, Real.norm_eq_abs, hsmul_apply,
        abs_mul, abs_mul, abs_mul, abs_of_nonneg (cutoffEta_nonneg _ _),
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _),
        abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖y‖ ^ 2) d)]
      calc cutoffEta (δ n) y * ‖y‖ ^ ((d : ℝ) / 2) * |g (x - y)|
          ≤ 1 * ((2 : ℝ) ^ d * (1 + ‖y‖ ^ 2) ^ d) * |g (x - y)| := by
            gcongr; exact cutoffEta_le_one _ _
        _ = (2 : ℝ) ^ d * ((1 + ‖y‖ ^ 2) ^ d * |g (x - y)|) := by ring
    · refine ae_of_all _ fun y ↦ ?_
      by_cases hy0 : y = 0
      · subst hy0
        have hd_pos : (d : ℝ) / 2 ≠ 0 := by have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; positivity
        have hconst : (fun n : ℕ ↦ 𝐞 (-⟪(0 : E), ξ⟫) • ⇑(h_of n) 0) =
            fun _ ↦ 𝐞 (-⟪(0 : E), ξ⟫) • ((g (x - 0) * ‖(0 : E)‖ ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
          ext n; rw [hh_val n 0]; simp [Real.zero_rpow hd_pos]
        rw [hconst]; exact tendsto_const_nhds
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        obtain ⟨N, hN⟩ := exists_nat_gt (2 / ‖y‖)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hN_le : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        have h2δ : 2 * δ n < ‖y‖ := by
          dsimp [δ]; rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
          calc 2 = (2 / ‖y‖) * ‖y‖ := (div_mul_cancel₀ 2 hy_pos.ne').symm
            _ < (N : ℝ) * ‖y‖ := mul_lt_mul_of_pos_right hN hy_pos
            _ ≤ (n + 1 : ℝ) * ‖y‖ := by gcongr; linarith
            _ = ‖y‖ * (n + 1 : ℝ) := mul_comm _ _
        have heta1 : cutoffEta (δ n) y = 1 :=
          (cutoffEta_eventuallyEq_one (hδ_pos n) h2δ).eq_of_nhds
        rw [hh_val n y, heta1, one_mul, mul_comm (‖y‖ ^ ((d : ℝ) / 2))]
  have hlim_bound : ‖ξ‖ ^ d *
      ‖𝓕 (fun y : E ↦ ((g (x - y) * ‖y‖ ^ ((d : ℝ) / 2) : ℝ) : ℂ)) ξ‖ ≤ C_unif :=
    le_of_tendsto (tendsto_const_nhds.mul h_tendsto.norm)
      (Eventually.of_forall fun n ↦ h_unif (hδ_pos n) ξ)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hω : ‖(ω : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have hξ_norm : ‖ξ‖ = t := by
    dsimp [ξ]; rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hω, mul_one]
  rw [hξ_norm] at hlim_bound
  calc ‖𝓕 (fun y : E ↦ ((g (x - y) * ‖y‖ ^ ((d : ℝ) / 2) : ℝ) : ℂ)) ξ‖
      = (t ^ d)⁻¹ * (t ^ d * ‖𝓕 (fun y : E ↦ ((g (x - y) * ‖y‖ ^ ((d : ℝ) / 2) : ℝ) : ℂ)) ξ‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d ht_pos.ne'), one_mul]
    _ ≤ (t ^ d)⁻¹ * C_unif := mul_le_mul_of_nonneg_left hlim_bound (by positivity)
    _ = C_unif * t ^ (-(d : ℝ)) := by rw [Real.rpow_neg ht_pos.le, Real.rpow_natCast, mul_comm]

end FourierDecayOfWeightedSchwartz

section Proposition31Theorem

/-- **Proposition 3.1 (`arXiv:2111.12327`, Section 3.1, lines 400–517)**: for every dimension
`1 ≤ d`, real Schwartz function `g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)`, and basepoint
`x : EuclideanSpace ℝ (Fin d)`, the spherical `L²` norm of the radial Radon transform equals the
spherical `L²` norm of the Mellin-type radial Fourier integral of
`y ↦ g (x - y) * ‖y‖ ^ (d / 2)`. -/
theorem proposition_3_1 {d : ℕ} (hd : 1 ≤ d)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (radialRadonTransform g x ω) ^ 2 ∂volume.toSphere =
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ‖∫ t in Ioi (0 : ℝ),
        𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ ((g (x - y) * ‖y‖ ^ ((d : ℝ) / 2) : ℝ) : ℂ))
          (t • (ω : EuclideanSpace ℝ (Fin d))) *
        ((t ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ)‖ ^ 2 ∂volume.toSphere := by
  let E := EuclideanSpace ℝ (Fin d)
  let W : E → ℝ := fun y ↦ ‖y‖ ^ ((d : ℝ) / 2)
  have hW_cont : Continuous W := continuous_norm.rpow_const fun _ ↦ Or.inr (by positivity)
  have hW_hom : ∀ (u : ℝ) (y : E), 0 < u → W (u • y) = u ^ ((d : ℝ) / 2) * W y := fun u y hu ↦ by
    simp only [W, norm_smul, Real.norm_of_nonneg hu.le, Real.mul_rpow hu.le (norm_nonneg y)]
  have hW_growth : ∃ (m : ℕ) (C : ℝ), ∀ y : E, |W y| ≤ C * (1 + ‖y‖) ^ m := by
    refine ⟨d, 1, fun y ↦ ?_⟩
    rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
    calc ‖y‖ ^ ((d : ℝ) / 2) ≤ (1 + ‖y‖) ^ ((d : ℝ) / 2) :=
          Real.rpow_le_rpow (norm_nonneg y) (by linarith) (by positivity)
      _ ≤ (1 + ‖y‖) ^ (d : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg y]) (by linarith)
      _ = (1 + ‖y‖) ^ d := Real.rpow_natCast _ d
  rw [integral_radialRadonTransform_sq_eq_spatial hd g x]
  exact spatial_weight_eq_spherical_plancherel hd g x W hW_cont hW_hom hW_growth
    (norm_rpow_half_fourier_decay hd g x)

end Proposition31Theorem

end Papers.arxiv_2111_12327
