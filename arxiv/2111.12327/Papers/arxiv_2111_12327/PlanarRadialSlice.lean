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
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Planar Radial Slice Identities and Fourier Derivative Expansion

Formalization of Section 3.1 (Remarks 3.2–3.3 and the Fourier coordinate-derivative identity) from
Guo-Dong Hong and Chun-Yen Shen, *The Group Action Method and Radial Projection*
(`arXiv:2111.12327`, lines 519–586):

1. **Schwartz specialization of the spherical Plancherel identity
   (`spatial_weight_eq_spherical_plancherel_of_schwartz`)**: whenever $y \mapsto g(x - y) W(y)$
   agrees pointwise with a real Schwartz function $\psi \in \mathcal{S}(\mathbb{R}^d)$, its Fourier
   transform decays rapidly at infinity and `spatial_weight_eq_spherical_plancherel` applies.
2. **Planar coordinate-weight spherical Plancherel identity (Remark 3.2 in $d = 2$,
   `planar_radialRadonTransform_sq_eq_sum_coord`)**:
   $$\int_{\mathbb{S}^1} \Bigl(\int_0^\infty g(x - t\omega) \, t \, dt\Bigr)^2 \, d\omega
     = \sum_{j=1}^2 \int_{\mathbb{S}^1} \Bigl\Vert\int_0^\infty
       \widehat{g_x(\cdot) (\cdot)_j}(t\omega) \, dt\Bigr\Vert^2 \, d\omega.$$
3. **Planar two-sided Fourier integral identity (Remark 3.3 in $d = 2$,
   `integral_fourier_line_eq_two_mul_re_Ioi`)**: for real-valued $h \in \mathcal{S}(\mathbb{R}^d)$,
   the two-sided line integral $\int_{-\infty}^\infty \widehat{h}(t\omega) \, dt$ equals twice
   the real part of the half-line integral $\int_0^\infty \widehat{h}(t\omega) \, dt$.
4. **Fourier coordinate-multiplication derivative expansion (`fourier_mul_coord_eq_fderiv`)**:
   expresses $\widehat{g_x(\cdot)(\cdot)_j}(\xi)$ in terms of the directional derivative
   $\partial_{e_j} \widehat{g_x}(\xi)$.

## Main declarations

- `Papers.arxiv_2111_12327.spatial_weight_eq_spherical_plancherel_of_schwartz`: spherical
  Plancherel identity when `y ↦ g (x - y) * W y` is Schwartz.
- `Papers.arxiv_2111_12327.planar_radialRadonTransform_sq_eq_sum_coord`: Remark 3.2 coordinate
  decomposition in dimension `2`.
- `Papers.arxiv_2111_12327.integral_fourier_line_eq_two_mul_re_Ioi`: Remark 3.3 two-sided
  Fourier line integral identity for real-valued Schwartz functions.
- `Papers.arxiv_2111_12327.fourier_mul_coord_eq_fderiv`: Fourier derivative expansion for
  `y ↦ g (x - y) * y j`.

## Source correspondence

- `main.tex` (Section 3.1, Remark 3.2, lines 519–530):
  `spatial_weight_eq_spherical_plancherel_of_schwartz`,
  `planar_radialRadonTransform_sq_eq_sum_coord`.
- `main.tex` (Section 3.1, Remark 3.3, lines 532–561):
  `integral_fourier_line_eq_two_mul_re_Ioi`.
- `main.tex` (Section 3.1, lines 566–586):
  `fourier_mul_coord_eq_fderiv`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Real FourierTransform RealInnerProductSpace SchwartzMap LineDeriv

namespace Papers.arxiv_2111_12327

section PlanarSliceIdentities

/-- Spherical Plancherel identity specialized to weights `W` such that `y ↦ g (x - y) * W y`
agrees pointwise with a real Schwartz function `ψ`. -/
theorem spatial_weight_eq_spherical_plancherel_of_schwartz {d : ℕ} (hd : 1 ≤ d)
    (g ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d))
    (W : EuclideanSpace ℝ (Fin d) → ℝ) (hW_cont : Continuous W)
    (hW_hom : ∀ (u : ℝ) (y : EuclideanSpace ℝ (Fin d)), 0 < u →
      W (u • y) = u ^ ((d : ℝ) / 2) * W y)
    (hW_growth : ∃ (m : ℕ) (C : ℝ), ∀ y : EuclideanSpace ℝ (Fin d), |W y| ≤ C * (1 + ‖y‖) ^ m)
    (hψ : ∀ y : EuclideanSpace ℝ (Fin d), g (x - y) * W y = ψ y) :
    ∫ y : EuclideanSpace ℝ (Fin d),
      g (x - y) * (W y) ^ 2 *
        (∫ u in Ioi (0 : ℝ), g (x - u • y) * u ^ (d - 1)) =
      ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖∫ t in Ioi (0 : ℝ),
          𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ ((g (x - y) * W y : ℝ) : ℂ))
            (t • (ω : EuclideanSpace ℝ (Fin d))) *
          ((t ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ)‖ ^ 2 ∂volume.toSphere := by
  let ψℂ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := ψ.postcompCLM Complex.ofRealCLM
  let Fψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := 𝓕 ψℂ
  obtain ⟨C, hC_pos, hC⟩ := Fψ.decay d 0
  refine spatial_weight_eq_spherical_plancherel hd g x W hW_cont hW_hom hW_growth
    ⟨C, hC_pos.le, fun ω t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hω_norm : ‖(ω : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have htω_norm : ‖t • (ω : EuclideanSpace ℝ (Fin d))‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hω_norm, mul_one]
  have hdec := hC (t • (ω : EuclideanSpace ℝ (Fin d)))
  rw [norm_iteratedFDeriv_zero, htω_norm] at hdec
  have hfeq : ∀ ξ : EuclideanSpace ℝ (Fin d),
      𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ ((g (x - y) * W y : ℝ) : ℂ)) ξ = Fψ ξ := by
    intro ξ
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ ((g (x - y) * W y : ℝ) : ℂ)) = ⇑ψℂ := by
      ext y
      simp [ψℂ, hψ y]
    rw [hfun]
    rfl
  rw [hfeq]
  calc
    ‖Fψ (t • (ω : EuclideanSpace ℝ (Fin d)))‖
        = (t ^ d)⁻¹ * (t ^ d * ‖Fψ (t • (ω : EuclideanSpace ℝ (Fin d)))‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d ht_pos.ne'), one_mul]
    _ ≤ (t ^ d)⁻¹ * C := mul_le_mul_of_nonneg_left hdec (by positivity)
    _ = C * t ^ (-(d : ℝ)) := by
          rw [Real.rpow_neg ht_pos.le, Real.rpow_natCast, mul_comm]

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

private noncomputable def coordWeightSchwartz {d : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) : 𝓢(EuclideanSpace ℝ (Fin d), ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y j)
    (reflectTranslateSchwartz g x)

private lemma coordWeightSchwartz_apply {d : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    coordWeightSchwartz g x j y = g (x - y) * y j := by
  have hcoord : Function.HasTemperateGrowth (fun z : EuclideanSpace ℝ (Fin d) ↦ z j) :=
    (EuclideanSpace.proj j).hasTemperateGrowth
  dsimp only [coordWeightSchwartz]
  rw [SchwartzMap.smulLeftCLM_apply_apply hcoord, smul_eq_mul, mul_comm,
    reflectTranslateSchwartz_apply]

private lemma radialRadonTransform_line_integrable {d : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Integrable (fun t : ℝ ↦ g (x - t • (ω : EuclideanSpace ℝ (Fin d))) * t ^ (d - 1)) := by
  have hω : ‖(ω : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have hanti : AntilipschitzWith 1 (fun t : ℝ ↦ x - t • (ω : EuclideanSpace ℝ (Fin d))) := by
    intro t₁ t₂
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, Real.dist_eq, dist_eq_norm]
    have hdiff : (x - t₁ • (ω : EuclideanSpace ℝ (Fin d))) -
        (x - t₂ • (ω : EuclideanSpace ℝ (Fin d))) =
        (t₂ - t₁) • (ω : EuclideanSpace ℝ (Fin d)) := by
      rw [sub_smul]
      abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, hω, mul_one, abs_sub_comm]
  have htemp : Function.HasTemperateGrowth (fun t : ℝ ↦ x - t • (ω : EuclideanSpace ℝ (Fin d))) :=
    (Function.HasTemperateGrowth.const x).sub
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (ω : EuclideanSpace ℝ (Fin d))).hasTemperateGrowth
  have hpow : Function.HasTemperateGrowth (fun t : ℝ ↦ t ^ (d - 1)) :=
    Function.HasTemperateGrowth.pow (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth (d - 1)
  let h : 𝓢(ℝ, ℝ) := SchwartzMap.smulLeftCLM ℝ (fun t : ℝ ↦ t ^ (d - 1))
    (SchwartzMap.compCLMOfAntilipschitz ℝ htemp hanti g)
  have heq : (fun t : ℝ ↦ g (x - t • (ω : EuclideanSpace ℝ (Fin d))) * t ^ (d - 1)) = ⇑h := by
    ext t
    change g (x - t • (ω : EuclideanSpace ℝ (Fin d))) * t ^ (d - 1) =
      (SchwartzMap.smulLeftCLM ℝ (fun s : ℝ ↦ s ^ (d - 1))
        (SchwartzMap.compCLMOfAntilipschitz ℝ htemp hanti g)) t
    rw [SchwartzMap.smulLeftCLM_apply_apply hpow, smul_eq_mul, mul_comm]
    rfl
  rw [heq]
  exact h.integrable

private lemma planar_ray_integral_bound
    (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      |∫ u in Ioi (0 : ℝ), g (x - u • (ω : EuclideanSpace ℝ (Fin 2))) * u| ≤ M := by
  let E := EuclideanSpace ℝ (Fin 2)
  obtain ⟨Cg, hCg_pos, hCg⟩ := g.decay 3 0
  let C₀ : ℝ := max Cg (SchwartzMap.seminorm ℝ 0 0 g)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le hCg_pos (le_max_left _ _)
  have hint_rpow : IntegrableOn (fun u : ℝ ↦ (1 + u) ^ (-2 : ℝ)) (Ioi 0) := by
    have h1 := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) zero_lt_one
    have himg : (fun u : ℝ ↦ 1 + u) '' Ioi (0 : ℝ) = Ioi (1 : ℝ) := by
      ext v
      simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨u, hu, rfl⟩; linarith
      · intro hv; exact ⟨v - 1, by linarith, add_sub_cancel 1 v⟩
    have hderiv : ∀ u ∈ Ioi (0 : ℝ),
        HasFDerivWithinAt (fun u : ℝ ↦ 1 + u)
          (ContinuousLinearMap.toSpanSingleton ℝ 1) (Ioi 0) u :=
      fun u _ ↦ by
        simpa using ((hasDerivAt_id u).const_add (1 : ℝ)).hasFDerivAt.hasFDerivWithinAt
    have hinj : InjOn (fun u : ℝ ↦ 1 + u) (Ioi (0 : ℝ)) := fun _ _ _ _ h_eq ↦
      add_left_cancel h_eq
    rw [← himg, MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume measurableSet_Ioi hderiv hinj] at h1
    simpa using h1
  let M : ℝ := (1 + ‖x‖) ^ 3 * (8 * (2 * C₀)) * ∫ u in Ioi (0 : ℝ), (1 + u) ^ (-2 : ℝ)
  have hM : 0 ≤ M := by
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun u hu ↦ ?_)
    exact Real.rpow_nonneg (by linarith [hu.out]) _
  refine ⟨M, hM, fun ω ↦ ?_⟩
  have hω_norm : ‖(ω : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have hdom : IntegrableOn
      (fun u : ℝ ↦ (1 + ‖x‖) ^ 3 * (8 * (2 * C₀)) * (1 + u) ^ (-2 : ℝ)) (Ioi 0) :=
    hint_rpow.const_mul _
  calc
    |∫ u in Ioi (0 : ℝ), g (x - u • (ω : E)) * u|
        ≤ ∫ u in Ioi (0 : ℝ), |g (x - u • (ω : E)) * u| := abs_integral_le_integral_abs
    _ ≤ ∫ u in Ioi (0 : ℝ), (1 + ‖x‖) ^ 3 * (8 * (2 * C₀)) * (1 + u) ^ (-2 : ℝ) := by
          refine setIntegral_mono_on
            (by simpa using (radialRadonTransform_line_integrable g x ω).abs.integrableOn)
            hdom measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
          have hu1 : 0 < 1 + u := by linarith
          have h1u : 1 + u ≤ (1 + ‖x‖) * (1 + ‖x - u • (ω : E)‖) := by
            have hnu : u ≤ ‖x‖ + ‖x - u • (ω : E)‖ := by
              calc
                u = ‖u • (ω : E)‖ := by
                      rw [norm_smul, Real.norm_of_nonneg hu.le, hω_norm, mul_one]
                _ = ‖x - (x - u • (ω : E))‖ := by abel_nf
                _ ≤ ‖x‖ + ‖x - u • (ω : E)‖ := norm_sub_le _ _
            nlinarith [norm_nonneg x, norm_nonneg (x - u • (ω : E))]
          have hg_dec : (1 + ‖x - u • (ω : E)‖) ^ 3 * |g (x - u • (ω : E))| ≤ 8 * (2 * C₀) := by
            have hsup := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
              (m := (3, 0)) (le_refl _) (le_refl _) g (x - u • (ω : E))
            simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hsup
            norm_num only [Nat.reducePow] at hsup
            refine hsup.trans (mul_le_mul_of_nonneg_left (a := 8) ?_ (by norm_num))
            rw [Seminorm.finset_sup_apply, ← NNReal.coe_mk (2 * C₀) (by positivity),
              NNReal.coe_le_coe, Finset.sup_le_iff]
            rintro ⟨a, b⟩ hab
            rw [Finset.mem_Iic, Prod.mk_le_mk, Nat.le_zero] at hab
            rcases hab with ⟨ha, rfl⟩
            refine SchwartzMap.seminorm_le_bound ℝ a 0 g (by linarith : 0 ≤ 2 * C₀) fun z ↦ ?_
            have hz : ‖z‖ ^ 3 * |g z| ≤ C₀ := by
              have h1 : ‖z‖ ^ 3 * ‖iteratedFDeriv ℝ 0 (⇑g) z‖ ≤ C₀ :=
                (hCg z).trans (le_max_left Cg _)
              simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h1
            have hz0 : |g z| ≤ C₀ := by
              have h1 : ‖g z‖ ≤ C₀ := (g.norm_le_seminorm ℝ z).trans (le_max_right Cg _)
              simpa [Real.norm_eq_abs] using h1
            simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
            have hza : ‖z‖ ^ a ≤ 1 + ‖z‖ ^ 3 := by
              rcases le_or_gt ‖z‖ 1 with hz1 | hz1
              · exact (pow_le_one₀ (norm_nonneg z) hz1).trans
                  (by linarith [pow_nonneg (norm_nonneg z) 3])
              · exact (pow_le_pow_right₀ hz1.le ha).trans (by linarith)
            calc
              ‖z‖ ^ a * |g z| ≤ (1 + ‖z‖ ^ 3) * |g z| :=
                mul_le_mul_of_nonneg_right hza (abs_nonneg _)
              _ = |g z| + ‖z‖ ^ 3 * |g z| := by ring
              _ ≤ C₀ + C₀ := add_le_add hz0 hz
              _ = 2 * C₀ := by ring
          have hg_bound : (1 + u) ^ 3 * |g (x - u • (ω : E))| ≤
              (1 + ‖x‖) ^ 3 * (8 * (2 * C₀)) := by
            calc
              (1 + u) ^ 3 * |g (x - u • (ω : E))|
                  ≤ ((1 + ‖x‖) * (1 + ‖x - u • (ω : E)‖)) ^ 3 * |g (x - u • (ω : E))| := by
                    gcongr
              _ = (1 + ‖x‖) ^ 3 * ((1 + ‖x - u • (ω : E)‖) ^ 3 * |g (x - u • (ω : E))|) := by
                    rw [mul_pow, mul_assoc]
              _ ≤ (1 + ‖x‖) ^ 3 * (8 * (2 * C₀)) := by gcongr
          rw [abs_mul, abs_of_pos hu]
          have hule : u ≤ 1 + u := by linarith
          have hdiv : |g (x - u • (ω : E))| ≤
              (1 + ‖x‖) ^ 3 * (8 * (2 * C₀)) * (1 + u) ^ (-3 : ℝ) := by
            rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg hu1.le, Real.rpow_natCast,
              inv_eq_one_div, mul_one_div, le_div_iff₀ (by positivity)]
            linarith
          calc
            |g (x - u • (ω : E))| * u
                ≤ ((1 + ‖x‖) ^ 3 * (8 * (2 * C₀)) * (1 + u) ^ (-3 : ℝ)) * (1 + u) :=
                  mul_le_mul hdiv hule hu.le (by positivity)
            _ = (1 + ‖x‖) ^ 3 * (8 * (2 * C₀)) * ((1 + u) ^ (-3 : ℝ) * (1 + u) ^ (1 : ℝ)) := by
                  rw [Real.rpow_one]
                  ring
            _ = (1 + ‖x‖) ^ 3 * (8 * (2 * C₀)) * (1 + u) ^ (-2 : ℝ) := by
                  rw [← Real.rpow_add hu1]
                  congr 2
                  ring
    _ = M := integral_const_mul _ _

private lemma planar_ray_rescale_nonzero
    (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) (x y : EuclideanSpace ℝ (Fin 2)) (hy0 : y ≠ 0) :
    (∫ u in Ioi (0 : ℝ), g (x - u • y) * u) =
      (‖y‖ ^ 2)⁻¹ *
        ∫ s in Ioi (0 : ℝ),
          g (x - s • ((⟨‖y‖⁻¹ • y, by
            simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hy0).ne']⟩ :
            sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : EuclideanSpace ℝ (Fin 2))) * s := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let ωy : sphere (0 : E) 1 := ⟨‖y‖⁻¹ • y, by simp [norm_smul, inv_mul_cancel₀ hr.ne']⟩
  have huy : ∀ u : ℝ, u • y = (u * ‖y‖) • (ωy : E) := fun u ↦ by
    simp [ωy, smul_smul, mul_assoc, mul_inv_cancel₀ hr.ne']
  have himg : (fun u : ℝ ↦ u * ‖y‖) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact mul_pos hu hr
    · intro hs; exact ⟨s / ‖y‖, div_pos hs hr, div_mul_cancel₀ s hr.ne'⟩
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasFDerivWithinAt (fun u : ℝ ↦ u * ‖y‖)
        (ContinuousLinearMap.toSpanSingleton ℝ ‖y‖) (Ioi 0) u :=
    fun u _ ↦ (by simpa using (hasDerivAt_id u).mul_const ‖y‖ :
      HasDerivAt _ ‖y‖ u).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ u * ‖y‖) (Ioi (0 : ℝ)) := fun _ _ _ _ h_eq ↦
    mul_right_cancel₀ hr.ne' h_eq
  have h1 : ∫ s in Ioi (0 : ℝ), g (x - s • (ωy : E)) * s =
      ∫ u in Ioi (0 : ℝ), ‖y‖ • (g (x - (u * ‖y‖) • (ωy : E)) * (u * ‖y‖)) := by
    calc
      ∫ s in Ioi (0 : ℝ), g (x - s • (ωy : E)) * s
          = ∫ s in (fun u : ℝ ↦ u * ‖y‖) '' Ioi (0 : ℝ), g (x - s • (ωy : E)) * s := by
            rw [himg]
      _ = ∫ u in Ioi (0 : ℝ), |(ContinuousLinearMap.toSpanSingleton ℝ ‖y‖).det| •
            (g (x - (u * ‖y‖) • (ωy : E)) * (u * ‖y‖)) :=
          MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
            volume measurableSet_Ioi hderiv hinj _
      _ = ∫ u in Ioi (0 : ℝ), ‖y‖ • (g (x - (u * ‖y‖) • (ωy : E)) * (u * ‖y‖)) := by
          simp [abs_of_pos hr]
  rw [h1, ← integral_const_mul]
  refine setIntegral_congr_fun (E := ℝ) (s := Ioi (0 : ℝ)) (μ := volume) measurableSet_Ioi
    fun u _ ↦ ?_
  rw [huy u, smul_eq_mul]
  have hr_ne : ‖y‖ ≠ 0 := hr.ne'
  field_simp

private lemma planar_spatial_kernel_integrable
    (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      g (x - y) * ‖y‖ ^ 2 * (∫ u in Ioi (0 : ℝ), g (x - u • y) * u)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hh0_int : Integrable (fun y : E ↦ |g (x - y)|) := by
    have heq : (fun y : E ↦ |g (x - y)|) = fun y : E ↦ |reflectTranslateSchwartz g x y| := rfl
    rw [heq]
    exact (reflectTranslateSchwartz g x).integrable.abs
  obtain ⟨M, hM, hray_bdd⟩ := planar_ray_integral_bound g x
  have hmeas : AEStronglyMeasurable
      (fun y : E ↦ g (x - y) * ‖y‖ ^ 2 * (∫ u in Ioi (0 : ℝ), g (x - u • y) * u)) volume := by
    refine (((g.continuous.comp (continuous_const.sub continuous_id)).mul
      (continuous_norm.pow 2)).aestronglyMeasurable).mul ?_
    have h_inner_meas : StronglyMeasurable
        (fun y : E ↦ ∫ u in Ioi (0 : ℝ), g (x - u • y) * u) :=
      StronglyMeasurable.integral_prod_right (by fun_prop)
    exact h_inner_meas.aestronglyMeasurable
  refine (hh0_int.const_mul M).mono' hmeas (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hy0 : y = 0
  · subst hy0; simp [mul_nonneg hM (abs_nonneg _)]
  · have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let ωy : sphere (0 : E) 1 := ⟨‖y‖⁻¹ • y, by simp [norm_smul, inv_mul_cancel₀ hr.ne']⟩
    rw [planar_ray_rescale_nonzero g x y hy0, abs_mul, abs_mul, abs_inv, abs_pow, sq_abs,
      ← mul_assoc, mul_inv_cancel_right₀ (pow_ne_zero 2 hr.ne'), mul_comm]
    exact mul_le_mul_of_nonneg_right (hray_bdd ωy) (abs_nonneg _)

private lemma integral_radialRadonTransform_sq_eq_spatial
    (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (radialRadonTransform g x ω) ^ 2 ∂volume.toSphere =
    ∫ y : EuclideanSpace ℝ (Fin 2),
      g (x - y) * ‖y‖ ^ 2 *
        (∫ u in Ioi (0 : ℝ), g (x - u • y) * u) := by
  let E := EuclideanSpace ℝ (Fin 2)
  have : Nontrivial E := by
    refine Module.nontrivial_of_finrank_pos (R := ℝ) ?_
    rw [finrank_euclideanSpace_fin]
    decide
  let f : E → ℝ := fun y ↦ g (x - y) * ‖y‖ ^ 2 * (∫ u in Ioi (0 : ℝ), g (x - u • y) * u)
  have hf_int : Integrable f := planar_spatial_kernel_integrable g x
  have hmp : MeasurePreserving (homeomorphUnitSphereProd E)
      (volume.comap (Subtype.val : ({(0 : E)}ᶜ : Set E) → E))
      ((volume : Measure E).toSphere.prod (.volumeIoiPow 1)) := by
    convert (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
    rw [finrank_euclideanSpace_fin]
  have hemp := (homeomorphUnitSphereProd E).measurableEmbedding
  have hsimp_pt : ∀ y : ({(0 : E)}ᶜ : Set E),
      f ((homeomorphUnitSphereProd E y).2.1 • (homeomorphUnitSphereProd E y).1.1) = f y.1 := by
    intro y
    simp [homeomorphUnitSphereProd, homeomorphSphereProd, smul_inv_smul₀ (norm_ne_zero_iff.mpr y.2)]
  have hf_comp : Integrable
      (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ f (p.2.1 • p.1.1))
      ((volume : Measure E).toSphere.prod (.volumeIoiPow 1)) := by
    rw [← hmp.integrable_comp_emb hemp]
    exact ((integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp
      hf_int.integrableOn).congr (ae_of_all _ fun y ↦ (hsimp_pt y).symm)
  calc
    ∫ ω : sphere (0 : E) 1, (radialRadonTransform g x ω) ^ 2 ∂volume.toSphere
        = ∫ ω : sphere (0 : E) 1,
            (∫ t in Ioi (0 : ℝ), t * f (t • (ω : E))) ∂(volume : Measure E).toSphere := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only
          have hω : ‖(ω : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
          have hsub : ∀ t ∈ Ioi (0 : ℝ),
              t * f (t • (ω : E)) =
                (g (x - t • (ω : E)) * t) *
                  (∫ s in Ioi (0 : ℝ), g (x - s • (ω : E)) * s) := by
            intro t (ht : 0 < t)
            have htω_ne : t • (ω : E) ≠ 0 := by
              intro h0
              have := congr_arg norm h0
              rw [norm_smul, Real.norm_of_nonneg ht.le, hω, mul_one, norm_zero] at this
              exact ht.ne' this
            have htω_norm : ‖t • (ω : E)‖ = t := by
              rw [norm_smul, Real.norm_of_nonneg ht.le, hω, mul_one]
            have hres := planar_ray_rescale_nonzero g x (t • (ω : E)) htω_ne
            have hunit_eq :
                (⟨‖t • (ω : E)‖⁻¹ • (t • (ω : E)), by
                  simp [norm_smul, Real.norm_of_nonneg ht.le, hω, inv_mul_cancel₀ ht.ne']⟩ :
                  sphere (0 : E) 1) = ω := by
              apply Subtype.ext
              dsimp only
              rw [htω_norm, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
            rw [hunit_eq, htω_norm] at hres
            dsimp only [f]
            rw [htω_norm, hres]
            have ht_ne : t ≠ 0 := ht.ne'
            field_simp
          rw [setIntegral_congr_fun (E := ℝ) (s := Ioi (0 : ℝ)) (μ := volume)
              measurableSet_Ioi hsub,
            integral_mul_const, radialRadonTransform_def, sq]
          simp only [Nat.reduceSub, pow_one]
    _ = ∫ p : sphere (0 : E) 1 × Ioi (0 : ℝ), f (p.2.1 • p.1.1)
          ∂((volume : Measure E).toSphere.prod (.volumeIoiPow 1)) := by
          rw [MeasureTheory.integral_prod _ hf_comp]
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          simp only [Measure.volumeIoiPow, ENNReal.ofReal, pow_one]
          rw [integral_withDensity_eq_integral_smul,
            integral_subtype_comap (α := ℝ) (s := Ioi (0 : ℝ)) (μ := volume) measurableSet_Ioi
              fun r : ℝ ↦ Real.toNNReal r • f (r • (ω : E)),
            setIntegral_congr_fun (E := ℝ) (s := Ioi (0 : ℝ)) (μ := volume) measurableSet_Ioi
              fun r hr ↦ ?_]
          · rw [NNReal.smul_def, Real.coe_toNNReal _ hr.out.le, smul_eq_mul]
          · exact measurable_subtype_coe.real_toNNReal
    _ = ∫ y : ({(0 : E)}ᶜ : Set E), f y.1
          ∂(volume.comap (Subtype.val : ({(0 : E)}ᶜ : Set E) → E)) := by
          have hint_eq := hmp.integral_comp hemp
            (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ f (p.2.1 • p.1.1))
          simp_rw [hsimp_pt] at hint_eq
          exact hint_eq.symm
    _ = ∫ y : E, f y := by
          rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]

/-- **Remark 3.2 in dimension `2` (`arXiv:2111.12327`, lines 519–530)**: for every real Schwartz
function `g : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)` and `x : EuclideanSpace ℝ (Fin 2)`, the spherical
`L²` norm of `radialRadonTransform g x` decomposes into the sum of coordinate-weighted spherical
Plancherel integrals. -/
theorem planar_radialRadonTransform_sq_eq_sum_coord
    (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (radialRadonTransform g x ω) ^ 2 ∂volume.toSphere =
    ∑ j : Fin 2,
      ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖∫ t in Ioi (0 : ℝ),
          𝓕 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((g (x - y) * y j : ℝ) : ℂ))
            (t • (ω : EuclideanSpace ℝ (Fin 2)))‖ ^ 2 ∂volume.toSphere := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hf_int := planar_spatial_kernel_integrable g x
  have hterm : ∀ j : Fin 2,
      ∫ y : E, g (x - y) * (y j) ^ 2 * (∫ u in Ioi (0 : ℝ), g (x - u • y) * u) =
      ∫ ω : sphere (0 : E) 1,
        ‖∫ t in Ioi (0 : ℝ),
          𝓕 (fun y : E ↦ ((g (x - y) * y j : ℝ) : ℂ))
            (t • (ω : E))‖ ^ 2 ∂volume.toSphere := by
    intro j
    have hid := spatial_weight_eq_spherical_plancherel_of_schwartz
      (d := 2) (by decide) g (coordWeightSchwartz g x j) x (fun y : E ↦ y j)
      (PiLp.continuous_apply 2 _ j)
      (fun u y hu ↦ by
        rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one, PiLp.smul_apply, smul_eq_mul])
      ⟨1, 1, fun y ↦ by
        rw [one_mul, pow_one]
        exact (PiLp.norm_apply_le y j).trans (by linarith [norm_nonneg y])⟩
      (fun y ↦ (coordWeightSchwartz_apply g x j y).symm)
    simpa [show (((2 : ℕ) : ℝ) / 2 - 1 : ℝ) = 0 by norm_num] using hid
  have hint_j : ∀ j : Fin 2,
      Integrable (fun y : E ↦ g (x - y) * (y j) ^ 2 * (∫ u in Ioi (0 : ℝ), g (x - u • y) * u)) := by
    intro j
    have hmeas : AEStronglyMeasurable
        (fun y : E ↦ g (x - y) * (y j) ^ 2 * (∫ u in Ioi (0 : ℝ), g (x - u • y) * u)) volume := by
      refine (((g.continuous.comp (continuous_const.sub continuous_id)).mul
        ((PiLp.continuous_apply 2 _ j).pow 2)).aestronglyMeasurable).mul ?_
      have h_inner_meas : StronglyMeasurable
          (fun y : E ↦ ∫ u in Ioi (0 : ℝ), g (x - u • y) * u) :=
        StronglyMeasurable.integral_prod_right (by fun_prop)
      exact h_inner_meas.aestronglyMeasurable
    refine hf_int.abs.mono' hmeas (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg (y j)), abs_of_nonneg (sq_nonneg ‖y‖)]
    have hyj : (y j) ^ 2 ≤ ‖y‖ ^ 2 := by
      have h1 : |y j| ≤ ‖y‖ := PiLp.norm_apply_le y j
      nlinarith [abs_nonneg (y j), norm_nonneg y, sq_abs (y j)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hyj (abs_nonneg _)) (abs_nonneg _)
  have hsum_spatial :
      (∑ j : Fin 2, ∫ y : E, g (x - y) * (y j) ^ 2 * (∫ u in Ioi (0 : ℝ), g (x - u • y) * u)) =
      ∫ y : E, g (x - y) * ‖y‖ ^ 2 * (∫ u in Ioi (0 : ℝ), g (x - u • y) * u) := by
    rw [Fin.sum_univ_two, ← integral_add (hint_j 0) (hint_j 1)]
    congr 1 with y
    have hnorm2 : (y 0) ^ 2 + (y 1) ^ 2 = ‖y‖ ^ 2 := by
      have hsq := EuclideanSpace.norm_sq_eq y
      rw [Fin.sum_univ_two] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
    calc
      g (x - y) * (y 0) ^ 2 * (∫ u in Ioi (0 : ℝ), g (x - u • y) * u) +
          g (x - y) * (y 1) ^ 2 * (∫ u in Ioi (0 : ℝ), g (x - u • y) * u)
          = g (x - y) * ((y 0) ^ 2 + (y 1) ^ 2) * (∫ u in Ioi (0 : ℝ), g (x - u • y) * u) := by
            ring
      _ = g (x - y) * ‖y‖ ^ 2 * (∫ u in Ioi (0 : ℝ), g (x - u • y) * u) := by rw [hnorm2]
  rw [integral_radialRadonTransform_sq_eq_spatial, ← hsum_spatial]
  exact Finset.sum_congr rfl fun j _ ↦ hterm j

/-- **Remark 3.3 line-integral identity (`arXiv:2111.12327`, lines 532–561)**: for any real-valued
Schwartz function `h : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)` and unit direction `ω ∈ 𝕊^{d-1}`, the
two-sided line integral of `𝓕 h` equals twice the real part of the half-line integral over
`(0, ∞)`. -/
theorem integral_fourier_line_eq_two_mul_re_Ioi {d : ℕ}
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∫ t : ℝ, 𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ (h y : ℂ))
        (t • (ω : EuclideanSpace ℝ (Fin d))) =
      2 * ((∫ t in Ioi (0 : ℝ),
        𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ (h y : ℂ))
          (t • (ω : EuclideanSpace ℝ (Fin d)))).re : ℂ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let hℂ : 𝓢(E, ℂ) := h.postcompCLM Complex.ofRealCLM
  let Fh : 𝓢(E, ℂ) := 𝓕 hℂ
  change (∫ t : ℝ, Fh (t • (ω : E))) = 2 * ((∫ t in Ioi (0 : ℝ), Fh (t • (ω : E))).re : ℂ)
  have hanti : AntilipschitzWith 1 (fun t : ℝ ↦ t • (ω : E)) := by
    intro t₁ t₂
    have hω : ‖(ω : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, Real.dist_eq, dist_eq_norm,
      ← sub_smul, norm_smul, Real.norm_eq_abs, hω, mul_one]
  have htemp : Function.HasTemperateGrowth (fun t : ℝ ↦ t • (ω : E)) :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (ω : E)).hasTemperateGrowth
  let lineF : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfAntilipschitz ℝ htemp hanti Fh
  have hint_line : Integrable (fun t : ℝ ↦ Fh (t • (ω : E))) := lineF.integrable
  have hsplit : (∫ t : ℝ, Fh (t • (ω : E))) =
      (∫ t in Iic (0 : ℝ), Fh (t • (ω : E))) + (∫ t in Ioi (0 : ℝ), Fh (t • (ω : E))) := by
    rw [← Set.compl_Iic]
    exact (integral_add_compl measurableSet_Iic hint_line).symm
  have hneg_Iic : (∫ t in Iic (0 : ℝ), Fh (t • (ω : E))) =
      star (∫ t in Ioi (0 : ℝ), Fh (t • (ω : E))) := by
    have hneg_eq : ∀ t : ℝ, Fh ((-t) • (ω : E)) = star (Fh (t • (ω : E))) := by
      intro t
      change 𝓕 (fun y : E ↦ (h y : ℂ)) ((-t) • (ω : E)) =
        star (𝓕 (fun y : E ↦ (h y : ℂ)) (t • (ω : E)))
      rw [neg_smul, Real.fourier_eq, Real.fourier_eq, Complex.star_def, ← integral_conj]
      congr 1
      ext y
      rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, map_mul,
        Complex.conj_ofReal, inner_neg_right, neg_neg, ← Circle.coe_inv_eq_conj,
        Real.fourierChar.map_neg_eq_inv, inv_inv]
    have himg : Neg.neg '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      rw [Set.image_neg_Ioi, neg_zero]
    have hderiv : ∀ t ∈ Ioi (0 : ℝ),
        HasFDerivWithinAt (Neg.neg : ℝ → ℝ)
          (ContinuousLinearMap.toSpanSingleton ℝ (-1)) (Ioi 0) t :=
      fun t _ ↦ ((by simpa using (hasDerivAt_neg t : HasDerivAt (Neg.neg : ℝ → ℝ) (-1) t) :
        HasDerivAt (Neg.neg : ℝ → ℝ) (-1) t)).hasFDerivAt.hasFDerivWithinAt
    have hinj : InjOn (Neg.neg : ℝ → ℝ) (Ioi (0 : ℝ)) := fun _ _ _ _ h_eq ↦ neg_injective h_eq
    calc
      (∫ t in Iic (0 : ℝ), Fh (t • (ω : E)))
          = ∫ t in Iio (0 : ℝ), Fh (t • (ω : E)) :=
            setIntegral_congr_set Iio_ae_eq_Iic.symm
      _ = ∫ t in Neg.neg '' Ioi (0 : ℝ), Fh (t • (ω : E)) := by rw [himg]
      _ = ∫ t in Ioi (0 : ℝ), |(ContinuousLinearMap.toSpanSingleton ℝ (-1)).det| •
            Fh ((-t) • (ω : E)) :=
          MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
            volume measurableSet_Ioi hderiv hinj _
      _ = ∫ t in Ioi (0 : ℝ), star (Fh (t • (ω : E))) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          rw [hneg_eq t]
          simp [abs_one]
      _ = star (∫ t in Ioi (0 : ℝ), Fh (t • (ω : E))) := integral_conj
  rw [hsplit, hneg_Iic]
  apply Complex.ext <;> simp [two_mul]

/-- **Fourier coordinate-multiplication derivative identity (`arXiv:2111.12327`, lines 566–586)**:
for `g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)`, `x : EuclideanSpace ℝ (Fin d)`, `j : Fin d`, and
`ξ : EuclideanSpace ℝ (Fin d)`, expresses `𝓕 (fun y ↦ g (x - y) * y j) ξ` via the directional
derivative of `𝓕 (fun y ↦ (g (x - y) : ℂ))` along `EuclideanSpace.single j 1`. -/
theorem fourier_mul_coord_eq_fderiv {d : ℕ}
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ ((g (x - y) * y j : ℝ) : ℂ)) ξ =
      (Complex.I / (2 * (Real.pi : ℂ))) *
        (fderiv ℝ (fun η : EuclideanSpace ℝ (Fin d) ↦
          𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ (g (x - y) : ℂ)) η) ξ
            (EuclideanSpace.single j 1)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let gxℂ : 𝓢(E, ℂ) := (reflectTranslateSchwartz g x).postcompCLM Complex.ofRealCLM
  let ej : E := EuclideanSpace.single j 1
  have hline : ∂_{ej} (𝓕 gxℂ) =
      𝓕 (-(2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · ej) gxℂ) :=
    SchwartzMap.lineDerivOp_fourier_eq gxℂ ej
  have heval : (∂_{ej} (𝓕 gxℂ)) ξ =
      𝓕 (-(2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · ej) gxℂ) ξ :=
    congr_fun (congr_arg DFunLike.coe hline) ξ
  have hinner_ej : ∀ y : E, inner ℝ y ej = y j := by
    intro y
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [ej, dotProduct]
  have hsmul_eq : (-(2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · ej) gxℂ :
      𝓢(E, ℂ)) =
      (-(2 * Real.pi * Complex.I)) •
        ((coordWeightSchwartz g x j).postcompCLM Complex.ofRealCLM) := by
    ext y
    have htemp : (inner ℝ · ej).HasTemperateGrowth := ((innerSL ℝ).flip ej).hasTemperateGrowth
    change -(2 * (Real.pi : ℂ) * Complex.I) *
      ((SchwartzMap.smulLeftCLM ℂ (inner ℝ · ej) gxℂ) y) =
      -(2 * (Real.pi : ℂ) * Complex.I) *
        (((coordWeightSchwartz g x j).postcompCLM Complex.ofRealCLM) y)
    rw [SchwartzMap.smulLeftCLM_apply_apply htemp, hinner_ej y]
    dsimp only [gxℂ]
    rw [SchwartzMap.postcompCLM_apply, SchwartzMap.postcompCLM_apply,
      Complex.ofRealCLM_apply, Complex.ofRealCLM_apply,
      coordWeightSchwartz_apply, reflectTranslateSchwartz_apply, Complex.real_smul]
    push_cast
    ring
  have hfderiv_eq : fderiv ℝ (fun η : E ↦ 𝓕 (fun y : E ↦ (g (x - y) : ℂ)) η) ξ ej =
      (∂_{ej} (𝓕 gxℂ)) ξ := rfl
  rw [hfderiv_eq, heval, hsmul_eq, SchwartzMap.fourier_coe]
  have hf_pull :
      𝓕 (⇑((-(2 * (Real.pi : ℂ) * Complex.I)) •
        ((coordWeightSchwartz g x j).postcompCLM Complex.ofRealCLM))) ξ =
      (-(2 * (Real.pi : ℂ) * Complex.I)) *
        𝓕 (fun y : E ↦ ((g (x - y) * y j : ℝ) : ℂ)) ξ := by
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
    congr 1
    ext y
    rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, smul_apply,
      SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, coordWeightSchwartz_apply,
      smul_eq_mul]
    ring
  rw [hf_pull, ← mul_assoc]
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcancel : (Complex.I / (2 * (Real.pi : ℂ))) * -(2 * (Real.pi : ℂ) * Complex.I) = 1 := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp
    linear_combination -hI2
  rw [hcancel, one_mul]

end PlanarSliceIdentities

end Papers.arxiv_2111_12327
