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

public import Papers.arxiv_2111_12327.SalemGroupActionBound
public import Papers.arxiv_2111_12327.SalemMultiplierDecay
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Liu's $L^2$ Radial Projection Identity and Positivity Criterion

Formalization of Liu's $L^2$ radial projection identity (Theorem 2.1 and Remark 2.2) and the
resulting Hausdorff measure positivity criterion from Guo-Dong Hong and Chun-Yen Shen,
*The Group Action Method and Radial Projection* (`arXiv:2111.12327`, Section 2.1, lines 245–261):

1. **Mollified radial pushforward (`mollifiedRadialPushforward`)**: for Schwartz functions
   $g_1, g_2 \in \mathcal{S}(\mathbb{R}^d)$ and unit direction $\omega \in \mathbb{S}^{d-1}$,
   $$\nu(g_1, g_2)(\omega) = \int_{\mathbb{R}^d} g_1(x) \int_0^\infty
     g_2(x + r\omega) r^{d-1} \, dr \, dx.$$
2. **Total mass identities (`integral_mollifiedMeasureDensity_eq`,
   `integral_toSphere_mollifiedRadialPushforward_eq`)**: integrating `mollifiedMeasureDensity`
   recovers $\mu(\mathbb{R}^d)$, and integrating `mollifiedRadialPushforward g₁ g₂` over
   $\mathbb{S}^{d-1}$ yields $(\int g_1)(\int g_2)$.
3. **Liu's $L^2$ two-sided identity (`liu_radial_l2_bounds`)**: when $g_1, g_2 \ge 0$ have
   supports inside $\overline{B(0, R_0)}$ separated by distance at least $\delta_0 > 0$,
   $\int_{\mathbb{S}^{d-1}} \nu(g_1, g_2)(\omega)^2 \, d\omega$ is bounded above and below by
   $\delta_0^d$ and $(2 R_0)^d$ times
   $\int_{\delta_0 / (2 R_0)}^{(2 R_0) / \delta_0} t^{-1} \int_{\mathbb{R}^d}
     C_{g_1}(t, z) C_{g_2}(t, z) \, dz \, dt$.
4. **Hausdorff measure positivity criterion (`liu_radialProj_hausdorffMeasure_pos`)**: uniform
   $L^2$ control of the mollified radial pushforward as $\varepsilon \downarrow 0$ forces
   $\mathcal{H}^{d-1}(\Phi(E_1 \times E_2)) > 0$.

## Main declarations

- `Papers.arxiv_2111_12327.mollifiedRadialPushforward`: spherical pushforward density of two
  Schwartz functions under radial projection.
- `Papers.arxiv_2111_12327.integral_mollifiedMeasureDensity_eq`: mass conservation for
  `mollifiedMeasureDensity`.
- `Papers.arxiv_2111_12327.integral_toSphere_mollifiedRadialPushforward_eq`: total spherical
  mass of `mollifiedRadialPushforward`.
- `Papers.arxiv_2111_12327.liu_radial_l2_bounds`: two-sided $L^2$ comparison between
  `mollifiedRadialPushforward` and the translation-dilation group-action integral.
- `Papers.arxiv_2111_12327.liu_radialProj_hausdorffMeasure_pos`: Liu's positivity criterion for
  `μH[(d : ℝ) - 1]` of the radial projection image `radialProj '' (E₁ ×ˢ E₂)`.

## Source correspondence

- `main.tex` (Section 2.1, Theorem 2.1 and Remark 2.2,
  lines 245–261): `mollifiedRadialPushforward`, `integral_toSphere_mollifiedRadialPushforward_eq`,
  `liu_radial_l2_bounds`, `liu_radialProj_hausdorffMeasure_pos`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Real RealInnerProductSpace SchwartzMap Pointwise

namespace Papers.arxiv_2111_12327

section RadialPushforwardDefinitions

variable {d : ℕ}

/-- The spherical radial-projection pushforward density
`ω ↦ ∫ x, g₁ x * ∫ r in Ioi 0, g₂ (x + r • ω) * r ^ (d - 1)` of two Schwartz functions
`g₁, g₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)`. -/
@[expose] noncomputable def mollifiedRadialPushforward
    (g₁ g₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d),
    g₁ x * ∫ r in Ioi (0 : ℝ), g₂ (x + r • (ω : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1)

lemma mollifiedRadialPushforward_def
    (g₁ g₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    mollifiedRadialPushforward g₁ g₂ ω =
      ∫ x : EuclideanSpace ℝ (Fin d),
        g₁ x * ∫ r in Ioi (0 : ℝ), g₂ (x + r • (ω : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1) :=
  rfl

@[simp]
lemma mollifiedRadialPushforward_zero_left
    (g₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    mollifiedRadialPushforward 0 g₂ ω = 0 := by
  simp [mollifiedRadialPushforward_def]

@[simp]
lemma mollifiedRadialPushforward_zero_right
    (g₁ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    mollifiedRadialPushforward g₁ 0 ω = 0 := by
  simp [mollifiedRadialPushforward_def]

lemma mollifiedRadialPushforward_nonneg
    {g₁ g₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)}
    (hg₁ : ∀ x, 0 ≤ g₁ x) (hg₂ : ∀ y, 0 ≤ g₂ y)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    0 ≤ mollifiedRadialPushforward g₁ g₂ ω := by
  rw [mollifiedRadialPushforward_def]
  refine integral_nonneg fun x ↦ mul_nonneg (hg₁ x) ?_
  refine setIntegral_nonneg measurableSet_Ioi fun r hr ↦ ?_
  exact mul_nonneg (hg₂ _) (pow_nonneg hr.out.le _)

end RadialPushforwardDefinitions

section PrivateHelpers

variable {d : ℕ}

private lemma integrable_mollifiedMeasureDensity_prod
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ε ^ (-(d : ℝ)) * ψ (ε⁻¹ • (p.1 - p.2)))
      (volume.prod μ) := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [← Measure.measurePreserving_swap.integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding, integrable_prod_iff]
  · simp only [Function.comp_apply, Prod.swap_prod_mk]
    constructor
    · refine ae_of_all _ fun y ↦ ?_
      exact ((ψ.integrable.comp_smul (μ := volume)
        (inv_ne_zero hε.ne')).comp_sub_right y).const_mul _
    · have hconst : ∀ y : E,
          ∫ x : E, ‖ε ^ (-(d : ℝ)) * ψ (ε⁻¹ • (x - y))‖ = ∫ w : E, |ψ w| := fun y ↦ by
        simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hε.le _)]
        have hdim : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
        have hdet : |(ε⁻¹ ^ d)⁻¹| = ε ^ d := by
          rw [abs_of_pos (by positivity), inv_pow, inv_inv]
        rw [integral_const_mul,
          integral_sub_right_eq_self (fun x : E ↦ |ψ (ε⁻¹ • x)|) y,
          volume.integral_comp_smul (fun w : E ↦ |ψ w|) ε⁻¹, hdim,
          Real.rpow_neg hε.le, Real.rpow_natCast, smul_eq_mul, hdet,
          ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hε.ne'), one_mul]
      rw [funext hconst]
      exact integrable_const _
  · exact (by fun_prop : Continuous fun p : E × E ↦
      ε ^ (-(d : ℝ)) * ψ (ε⁻¹ • (p.2 - p.1))).aestronglyMeasurable

private lemma integrable_one_add_norm_pow_mul
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖) ^ k * ‖g x‖) := by
  have h0 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖g x‖) := g.integrable.norm
  have hk : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ k * ‖g x‖) :=
    g.integrable_pow_mul volume k
  refine ((h0.add hk).const_mul ((2 : ℝ) ^ k)).mono'
    ((((continuous_const.add continuous_norm).pow k).mul
      g.continuous.norm).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith [norm_nonneg x]) _)
    (norm_nonneg _))]
  have hb : (1 + ‖x‖) ^ k ≤ 2 ^ k * (1 + ‖x‖ ^ k) := by
    rcases le_or_gt ‖x‖ 1 with h | h
    · calc (1 + ‖x‖) ^ k ≤ (1 + 1) ^ k := by gcongr
        _ = 2 ^ k * 1 := by ring
        _ ≤ 2 ^ k * (1 + ‖x‖ ^ k) := by gcongr; linarith [pow_nonneg (norm_nonneg x) k]
    · calc (1 + ‖x‖) ^ k ≤ (‖x‖ + ‖x‖) ^ k := by gcongr
        _ = 2 ^ k * ‖x‖ ^ k := by rw [← two_mul, mul_pow]
        _ ≤ 2 ^ k * (1 + ‖x‖ ^ k) := by gcongr; linarith
  calc
    (1 + ‖x‖) ^ k * ‖g x‖ ≤ 2 ^ k * (1 + ‖x‖ ^ k) * ‖g x‖ :=
      mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = 2 ^ k * (‖g x‖ + ‖x‖ ^ k * ‖g x‖) := by ring

private lemma radialLine_integrable_Ioi (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    IntegrableOn
      (fun r : ℝ ↦ g (x + r • (ω : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1)) (Ioi 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hω : ‖(ω : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have hanti : AntilipschitzWith 1 (fun r : ℝ ↦ x + r • (ω : E)) := by
    intro r₁ r₂
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, Real.dist_eq, dist_eq_norm]
    have hdiff : (x + r₁ • (ω : E)) - (x + r₂ • (ω : E)) = (r₁ - r₂) • (ω : E) := by
      rw [sub_smul]; abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, hω, mul_one]
  have htemp : Function.HasTemperateGrowth (fun r : ℝ ↦ x + r • (ω : E)) :=
    (Function.HasTemperateGrowth.const x).add
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (ω : E)).hasTemperateGrowth
  have hpow : Function.HasTemperateGrowth (fun r : ℝ ↦ r ^ (d - 1)) :=
    Function.HasTemperateGrowth.pow (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth (d - 1)
  let h : 𝓢(ℝ, ℝ) := SchwartzMap.smulLeftCLM ℝ (fun r : ℝ ↦ r ^ (d - 1))
    (SchwartzMap.compCLMOfAntilipschitz ℝ htemp hanti g)
  have heq : (fun r : ℝ ↦ g (x + r • (ω : E)) * r ^ (d - 1)) = ⇑h := by
    ext r
    change g (x + r • (ω : E)) * r ^ (d - 1) =
      (SchwartzMap.smulLeftCLM ℝ (fun s : ℝ ↦ s ^ (d - 1))
        (SchwartzMap.compCLMOfAntilipschitz ℝ htemp hanti g)) r
    rw [SchwartzMap.smulLeftCLM_apply_apply hpow, smul_eq_mul, mul_comm]
    rfl
  rw [heq]
  exact h.integrable.integrableOn

private lemma radialLine_bound (hd : 1 ≤ d) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : EuclideanSpace ℝ (Fin d))
      (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      ∫ r in Ioi (0 : ℝ), |g (x + r • (ω : EuclideanSpace ℝ (Fin d)))| * r ^ (d - 1) ≤
        M * (1 + ‖x‖) ^ (d + 1) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨Cg, hCg_pos, hCg⟩ := g.decay (d + 1) 0
  let C₀ : ℝ := max Cg (SchwartzMap.seminorm ℝ 0 0 g)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le hCg_pos (le_max_left _ _)
  have hint_rpow : IntegrableOn (fun r : ℝ ↦ (1 + r) ^ (-2 : ℝ)) (Ioi 0) := by
    have h1 := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) zero_lt_one
    have himg : (fun r : ℝ ↦ 1 + r) '' Ioi (0 : ℝ) = Ioi (1 : ℝ) := by
      ext v
      simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨r, hr, rfl⟩; linarith
      · intro hv; exact ⟨v - 1, by linarith, add_sub_cancel 1 v⟩
    have hderiv : ∀ r ∈ Ioi (0 : ℝ),
        HasFDerivWithinAt (fun r : ℝ ↦ 1 + r)
          (ContinuousLinearMap.toSpanSingleton ℝ 1) (Ioi 0) r := fun r _ ↦ by
      simpa using ((hasDerivAt_id r).const_add (1 : ℝ)).hasFDerivAt.hasFDerivWithinAt
    have hinj : InjOn (fun r : ℝ ↦ 1 + r) (Ioi (0 : ℝ)) := fun _ _ _ _ h_eq ↦
      add_left_cancel h_eq
    rw [← himg, MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume measurableSet_Ioi hderiv hinj] at h1
    simpa using h1
  let K : ℝ := 2 ^ (d + 1) * (2 * C₀) * ∫ r in Ioi (0 : ℝ), (1 + r) ^ (-2 : ℝ)
  have hK : 0 ≤ K := mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun r hr ↦
    Real.rpow_nonneg (by linarith [hr.out]) _)
  refine ⟨K, hK, fun x ω ↦ ?_⟩
  have hω_norm : ‖(ω : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  have hdom : IntegrableOn
      (fun r : ℝ ↦ (1 + ‖x‖) ^ (d + 1) * (2 ^ (d + 1) * (2 * C₀)) * (1 + r) ^ (-2 : ℝ))
      (Ioi 0) := hint_rpow.const_mul _
  have hline_abs : IntegrableOn
      (fun r : ℝ ↦ |g (x + r • (ω : E))| * r ^ (d - 1)) (Ioi 0) :=
    (radialLine_integrable_Ioi g x ω).abs.congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ by
        dsimp only
        rw [abs_mul, abs_of_pos (pow_pos hr _)])
  calc
    ∫ r in Ioi (0 : ℝ), |g (x + r • (ω : E))| * r ^ (d - 1)
        ≤ ∫ r in Ioi (0 : ℝ),
            (1 + ‖x‖) ^ (d + 1) * (2 ^ (d + 1) * (2 * C₀)) * (1 + r) ^ (-2 : ℝ) := by
          refine setIntegral_mono_on hline_abs hdom measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
          have hr1 : 0 < 1 + r := by linarith
          have h1r : 1 + r ≤ (1 + ‖x‖) * (1 + ‖x + r • (ω : E)‖) := by
            have hnr : r ≤ ‖x‖ + ‖x + r • (ω : E)‖ := by
              calc r = ‖r • (ω : E)‖ := by
                    rw [norm_smul, Real.norm_of_nonneg hr.le, hω_norm, mul_one]
                _ = ‖(x + r • (ω : E)) - x‖ := by abel_nf
                _ ≤ ‖x + r • (ω : E)‖ + ‖x‖ := norm_sub_le _ _
                _ = ‖x‖ + ‖x + r • (ω : E)‖ := add_comm _ _
            nlinarith [norm_nonneg x, norm_nonneg (x + r • (ω : E))]
          have hg_dec : (1 + ‖x + r • (ω : E)‖) ^ (d + 1) * |g (x + r • (ω : E))| ≤
              2 ^ (d + 1) * (2 * C₀) := by
            have hsup := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
              (m := (d + 1, 0)) (le_refl _) (le_refl _) g (x + r • (ω : E))
            simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hsup
            refine hsup.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            rw [Seminorm.finset_sup_apply, ← NNReal.coe_mk (2 * C₀) (by positivity),
              NNReal.coe_le_coe, Finset.sup_le_iff]
            rintro ⟨a, b⟩ hab
            rw [Finset.mem_Iic, Prod.mk_le_mk, Nat.le_zero] at hab
            rcases hab with ⟨ha, rfl⟩
            refine SchwartzMap.seminorm_le_bound ℝ a 0 g
              (mul_nonneg zero_le_two hC₀_pos.le) fun z ↦ ?_
            have hz : ‖z‖ ^ (d + 1) * |g z| ≤ C₀ := by
              have h1 : ‖z‖ ^ (d + 1) * ‖iteratedFDeriv ℝ 0 (⇑g) z‖ ≤ C₀ :=
                (hCg z).trans (le_max_left Cg _)
              simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h1
            have hz0 : |g z| ≤ C₀ := by
              have h1 : ‖g z‖ ≤ C₀ := (g.norm_le_seminorm ℝ z).trans (le_max_right Cg _)
              rwa [Real.norm_eq_abs] at h1
            simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
            have hza : ‖z‖ ^ a ≤ 1 + ‖z‖ ^ (d + 1) := by
              rcases le_or_gt ‖z‖ 1 with hz1 | hz1
              · exact (pow_le_one₀ (norm_nonneg z) hz1).trans
                  (by linarith [pow_nonneg (norm_nonneg z) (d + 1)])
              · exact (pow_le_pow_right₀ hz1.le ha).trans (by linarith)
            calc ‖z‖ ^ a * |g z| ≤ (1 + ‖z‖ ^ (d + 1)) * |g z| :=
                  mul_le_mul_of_nonneg_right hza (abs_nonneg _)
              _ = |g z| + ‖z‖ ^ (d + 1) * |g z| := by ring
              _ ≤ C₀ + C₀ := add_le_add hz0 hz
              _ = 2 * C₀ := by ring
          have hg_bound : (1 + r) ^ (d + 1) * |g (x + r • (ω : E))| ≤
              (1 + ‖x‖) ^ (d + 1) * (2 ^ (d + 1) * (2 * C₀)) := by
            calc (1 + r) ^ (d + 1) * |g (x + r • (ω : E))|
                ≤ ((1 + ‖x‖) * (1 + ‖x + r • (ω : E)‖)) ^ (d + 1) * |g (x + r • (ω : E))| := by
                  gcongr
              _ = (1 + ‖x‖) ^ (d + 1) *
                    ((1 + ‖x + r • (ω : E)‖) ^ (d + 1) * |g (x + r • (ω : E))|) := by
                  rw [mul_pow, mul_assoc]
              _ ≤ (1 + ‖x‖) ^ (d + 1) * (2 ^ (d + 1) * (2 * C₀)) := by gcongr
          have hdiv : |g (x + r • (ω : E))| ≤
              (1 + ‖x‖) ^ (d + 1) * (2 ^ (d + 1) * (2 * C₀)) * (1 + r) ^ (-(d + 1 : ℝ)) := by
            rw [show (-(d + 1 : ℝ)) = -((d + 1 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_neg hr1.le, Real.rpow_natCast, inv_eq_one_div, mul_one_div,
              le_div_iff₀ (by positivity), mul_comm]
            exact hg_bound
          have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) hd
          have hrpow : r ^ (d - 1) ≤ (1 + r) ^ ((d : ℝ) - 1) := by
            rw [← Real.rpow_natCast, hd_cast]
            exact Real.rpow_le_rpow hr.le (by linarith) (by
              have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; linarith)
          calc |g (x + r • (ω : E))| * r ^ (d - 1)
              ≤ ((1 + ‖x‖) ^ (d + 1) * (2 ^ (d + 1) * (2 * C₀)) *
                  (1 + r) ^ (-(d + 1 : ℝ))) * (1 + r) ^ ((d : ℝ) - 1) :=
                mul_le_mul hdiv hrpow (pow_nonneg hr.le _) (by positivity)
            _ = (1 + ‖x‖) ^ (d + 1) * (2 ^ (d + 1) * (2 * C₀)) *
                  ((1 + r) ^ (-(d + 1 : ℝ)) * (1 + r) ^ ((d : ℝ) - 1)) := by ring
            _ = (1 + ‖x‖) ^ (d + 1) * (2 ^ (d + 1) * (2 * C₀)) * (1 + r) ^ (-2 : ℝ) := by
                rw [← Real.rpow_add hr1]; congr 2; ring
    _ = K * (1 + ‖x‖) ^ (d + 1) := by
          rw [integral_const_mul]; dsimp only [K]; ring

private lemma radialLine_abs_integral_le {d : ℕ} (M : ℝ)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hray : ∀ (x : EuclideanSpace ℝ (Fin d)) (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      ∫ r in Ioi (0 : ℝ), |g (x + r • (ω : EuclideanSpace ℝ (Fin d)))| * r ^ (d - 1) ≤
        M * (1 + ‖x‖) ^ (d + 1))
    (x : EuclideanSpace ℝ (Fin d)) (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    |∫ r in Ioi (0 : ℝ), g (x + r • (ω : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1)| ≤
      M * (1 + ‖x‖) ^ (d + 1) := by
  calc |∫ r in Ioi (0 : ℝ), g (x + r • (ω : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1)|
      ≤ ∫ r in Ioi (0 : ℝ), |g (x + r • (ω : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1)| :=
        abs_integral_le_integral_abs
    _ = ∫ r in Ioi (0 : ℝ), |g (x + r • (ω : EuclideanSpace ℝ (Fin d)))| * r ^ (d - 1) :=
        setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by
          rw [abs_mul, abs_of_pos (pow_pos hr _)]
    _ ≤ M * (1 + ‖x‖) ^ (d + 1) := hray x ω

private lemma integrable_mollifiedRadialPushforward_inner (hd : 1 ≤ d)
    (g₁ g₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      g₁ x * ∫ r in Ioi (0 : ℝ), g₂ (x + r • (ω : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1)) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨M, _, hray⟩ := radialLine_bound hd g₂
  have hdom : Integrable (fun x : E ↦ M * (1 + ‖x‖) ^ (d + 1) * ‖g₁ x‖) := by
    simpa [mul_assoc] using (integrable_one_add_norm_pow_mul g₁ (d + 1)).const_mul M
  have hmeas : AEStronglyMeasurable
      (fun x : E ↦ g₁ x * ∫ r in Ioi (0 : ℝ), g₂ (x + r • (ω : E)) * r ^ (d - 1)) volume :=
    g₁.continuous.aestronglyMeasurable.mul
      (StronglyMeasurable.integral_prod_right (by fun_prop)).aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |g₁ x| * |∫ r in Ioi (0 : ℝ), g₂ (x + r • (ω : E)) * r ^ (d - 1)|
      ≤ |g₁ x| * (M * (1 + ‖x‖) ^ (d + 1)) :=
        mul_le_mul_of_nonneg_left (radialLine_abs_integral_le M g₂ hray x ω) (abs_nonneg _)
    _ = M * (1 + ‖x‖) ^ (d + 1) * ‖g₁ x‖ := by rw [Real.norm_eq_abs]; ring

private lemma aestronglyMeasurable_mollifiedRadialPushforward
    (g₁ g₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    AEStronglyMeasurable (mollifiedRadialPushforward g₁ g₂) volume.toSphere := by
  let E := EuclideanSpace ℝ (Fin d)
  have hsm_inner : StronglyMeasurable (fun p : sphere (0 : E) 1 × E ↦
      g₁ p.2 * ∫ r in Ioi (0 : ℝ), g₂ (p.2 + r • (p.1 : E)) * r ^ (d - 1)) :=
    (g₁.continuous.comp continuous_snd).stronglyMeasurable.mul
      (StronglyMeasurable.integral_prod_right (by fun_prop))
  have hsm : StronglyMeasurable (mollifiedRadialPushforward g₁ g₂) := by
    unfold mollifiedRadialPushforward
    exact hsm_inner.integral_prod_right
  exact hsm.aestronglyMeasurable

private lemma integrable_mollifiedRadialPushforward_sq (hd : 1 ≤ d)
    (g₁ g₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    Integrable (fun ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (mollifiedRadialPushforward g₁ g₂ ω) ^ 2) volume.toSphere := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨M, _, hray⟩ := radialLine_bound hd g₂
  have hdom_x : Integrable (fun x : E ↦ M * (1 + ‖x‖) ^ (d + 1) * ‖g₁ x‖) := by
    simpa [mul_assoc] using (integrable_one_add_norm_pow_mul g₁ (d + 1)).const_mul M
  let C : ℝ := ∫ x : E, M * (1 + ‖x‖) ^ (d + 1) * ‖g₁ x‖
  have hbdd : ∀ ω : sphere (0 : E) 1, |mollifiedRadialPushforward g₁ g₂ ω| ≤ C := fun ω ↦ by
    rw [mollifiedRadialPushforward_def]
    calc |∫ x : E, g₁ x * ∫ r in Ioi (0 : ℝ), g₂ (x + r • (ω : E)) * r ^ (d - 1)|
        ≤ ∫ x : E, |g₁ x * ∫ r in Ioi (0 : ℝ), g₂ (x + r • (ω : E)) * r ^ (d - 1)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x : E, M * (1 + ‖x‖) ^ (d + 1) * ‖g₁ x‖ := by
          refine integral_mono (integrable_mollifiedRadialPushforward_inner hd g₁ g₂ ω).abs hdom_x
            fun x ↦ ?_
          rw [abs_mul]
          calc |g₁ x| * |∫ r in Ioi (0 : ℝ), g₂ (x + r • (ω : E)) * r ^ (d - 1)|
              ≤ |g₁ x| * (M * (1 + ‖x‖) ^ (d + 1)) :=
                mul_le_mul_of_nonneg_left (radialLine_abs_integral_le M g₂ hray x ω)
                  (abs_nonneg _)
            _ = M * (1 + ‖x‖) ^ (d + 1) * ‖g₁ x‖ := by rw [Real.norm_eq_abs]; ring
  have hmeas := ((aestronglyMeasurable_mollifiedRadialPushforward g₁ g₂).pow 2)
  refine (integrable_const (C ^ 2)).mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hbdd ω) 2

private lemma integrable_mollifiedRadialPushforward (hd : 1 ≤ d)
    (g₁ g₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    Integrable (mollifiedRadialPushforward g₁ g₂) volume.toSphere := by
  refine ((integrable_const (1 : ℝ)).add (integrable_mollifiedRadialPushforward_sq hd g₁ g₂)).mono'
    (aestronglyMeasurable_mollifiedRadialPushforward g₁ g₂) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (|mollifiedRadialPushforward g₁ g₂ ω| - 1),
    sq_abs (mollifiedRadialPushforward g₁ g₂ ω)]

private lemma lintegral_Ioi_mul_left {c : ℝ} (hc : 0 < c) (h : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioi (0 : ℝ), h r = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal c * h (c * t) := by
  have himg : (fun t : ℝ ↦ c * t) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext r
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact mul_pos hc ht
    · intro hr; exact ⟨r / c, div_pos hr hc, mul_div_cancel₀ r hc.ne'⟩
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasFDerivWithinAt (fun t : ℝ ↦ c * t) (ContinuousLinearMap.toSpanSingleton ℝ c) (Ioi 0) t :=
    fun t _ ↦ by simpa using ((hasDerivAt_id t).const_mul c).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ c * t) (Ioi (0 : ℝ)) := fun _ _ _ _ h_eq ↦
    mul_left_cancel₀ hc.ne' h_eq
  calc ∫⁻ r in Ioi (0 : ℝ), h r
      = ∫⁻ r in (fun t : ℝ ↦ c * t) '' Ioi (0 : ℝ), h r := by rw [himg]
    _ = ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal |(ContinuousLinearMap.toSpanSingleton ℝ c).det| * h (c * t) :=
        MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
          volume measurableSet_Ioi hderiv hinj h
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal c * h (c * t) := by simp [abs_of_pos hc]

private lemma lintegral_polar_sphereProd (hd : 1 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z : EuclideanSpace ℝ (Fin d), f z =
      ∫⁻ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * f (r • (ω : EuclideanSpace ℝ (Fin d))))
      ∂volume.toSphere := by
  let E := EuclideanSpace ℝ (Fin d)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    dsimp only [E]; rw [finrank_euclideanSpace_fin]; exact hd)
  let μ : Measure E := volume
  have h0_eq : ∫⁻ z : E, f z = ∫⁻ z in ({(0 : E)}ᶜ : Set E), f z := by
    have hae : ({(0 : E)}ᶜ : Set E) =ᵐ[μ] (univ : Set E) := by rw [ae_eq_univ]; simp
    rw [setLIntegral_congr hae, setLIntegral_univ]
  have h1 : ∫⁻ z in ({(0 : E)}ᶜ : Set E), f z =
      ∫⁻ z : ({(0 : E)}ᶜ : Set E), f z.1 ∂(μ.comap Subtype.val) :=
    (lintegral_subtype_comap (measurableSet_singleton _).compl f).symm
  have hmp : MeasurePreserving (homeomorphUnitSphereProd E)
      (μ.comap Subtype.val) (μ.toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    convert μ.measurePreserving_homeomorphUnitSphereProd
    rw [finrank_euclideanSpace_fin]
  have h2 := hmp.lintegral_comp_emb (homeomorphUnitSphereProd E).measurableEmbedding
    (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ f (p.2.1 • (p.1 : E)))
  have hcomp_eq : (fun z : ({(0 : E)}ᶜ : Set E) ↦
      f ((homeomorphUnitSphereProd E z).2.1 • ((homeomorphUnitSphereProd E z).1 : E))) =
      fun z : ({(0 : E)}ᶜ : Set E) ↦ f z.1 := by
    ext z
    simp [homeomorphUnitSphereProd, homeomorphSphereProd,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr z.2)]
  rw [hcomp_eq] at h2
  have hmeas_prod : Measurable (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦
      f (p.2.1 • (p.1 : E))) :=
    hf.comp ((continuous_subtype_val.comp continuous_snd).measurable.smul
      (continuous_subtype_val.comp continuous_fst).measurable)
  rw [h0_eq, h1, h2, lintegral_prod _ hmeas_prod.aemeasurable]
  refine lintegral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Measure.volumeIoiPow]
  have hρ_meas : Measurable (fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.1 ^ (d - 1))) :=
    ENNReal.measurable_ofReal.comp (continuous_subtype_val.pow _).measurable
  have hg_meas : Measurable (fun r : Ioi (0 : ℝ) ↦ f (r.1 • (ω : E))) :=
    hf.comp (continuous_subtype_val.measurable.smul measurable_const)
  rw [lintegral_withDensity_eq_lintegral_mul _ hρ_meas hg_meas]
  dsimp only [Pi.mul_apply]
  exact lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ ↦ ENNReal.ofReal (r ^ (d - 1)) * f (r • (ω : E)))

private lemma integral_polar_toSphere_shift (hd : 1 ≤ d)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∫ r in Ioi (0 : ℝ), g (x + r • (ω : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1))
      ∂volume.toSphere =
    ∫ y : EuclideanSpace ℝ (Fin d), g y := by
  let E := EuclideanSpace ℝ (Fin d)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    dsimp only [E]; rw [finrank_euclideanSpace_fin]; exact hd)
  let μ : Measure E := volume
  have hf_int : Integrable (fun z : E ↦ g (x + z)) := g.integrable.comp_add_left x
  have h1 : ∫ y : E, g y = ∫ z : E, g (x + z) := (integral_add_left_eq_self (⇑g) x).symm
  have h2 : ∫ z : E, g (x + z) =
      ∫ z : ({(0 : E)}ᶜ : Set E), g (x + z.1) ∂(μ.comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl (fun z : E ↦ g (x + z)),
      restrict_compl_singleton]
  have hmp : MeasurePreserving (homeomorphUnitSphereProd E)
      (μ.comap Subtype.val) (μ.toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    convert μ.measurePreserving_homeomorphUnitSphereProd
    rw [finrank_euclideanSpace_fin]
  have h3 := hmp.integral_comp (homeomorphUnitSphereProd E).measurableEmbedding
    (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ g (x + p.2.1 • (p.1 : E)))
  have hsimp : (fun z : ({(0 : E)}ᶜ : Set E) ↦
      g (x + (homeomorphUnitSphereProd E z).2.1 • ((homeomorphUnitSphereProd E z).1 : E))) =
      fun z : ({(0 : E)}ᶜ : Set E) ↦ g (x + z.1) := by
    ext z
    simp [homeomorphUnitSphereProd, homeomorphSphereProd,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr z.2)]
  rw [hsimp] at h3
  have hcomp_int : Integrable
      (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ g (x + p.2.1 • (p.1 : E)))
      (μ.toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    rw [← hmp.integrable_comp_emb (homeomorphUnitSphereProd E).measurableEmbedding]
    change Integrable (fun z : ({(0 : E)}ᶜ : Set E) ↦
      g (x + (homeomorphUnitSphereProd E z).2.1 • ((homeomorphUnitSphereProd E z).1 : E)))
      (μ.comap Subtype.val)
    rw [hsimp]
    change Integrable ((fun z : E ↦ g (x + z)) ∘ Subtype.val) (μ.comap Subtype.val)
    rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hf_int.integrableOn
  rw [h1, h2, h3, MeasureTheory.integral_prod _ hcomp_int]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (μ := (volume : Measure ℝ).comap Subtype.val)
      (measurable_subtype_coe.pow_const _).real_toNNReal,
    integral_subtype_comap (α := ℝ) (s := Ioi (0 : ℝ)) (μ := volume) measurableSet_Ioi
      fun r : ℝ ↦ Real.toNNReal (r ^ (d - 1)) • g (x + r • (ω : E))]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.le _), smul_eq_mul, mul_comm]

private lemma groupActionCorr_nonneg {g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)}
    (hg : ∀ x, 0 ≤ g x) (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ groupActionCorr g t z := by
  rw [groupActionCorr_def]
  exact integral_nonneg fun x ↦ mul_nonneg (hg x) (hg _)

private lemma integrable_groupActionCorr_integrand (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ g x * g (t • x - z)) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ g (t • x - z)) :=
    g.continuous.comp ((continuous_const_smul t).sub continuous_const)
  exact (g.integrable.bdd_mul hcont.aestronglyMeasurable
    (ae_of_all _ fun x ↦ g.norm_le_seminorm ℝ _)).congr (ae_of_all _ fun x ↦ mul_comm _ _)

private lemma stronglyMeasurable_groupActionCorr (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    StronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ groupActionCorr g p.1 p.2) := by
  simp only [groupActionCorr_def]
  exact StronglyMeasurable.integral_prod_right (by fun_prop)

private lemma integrable_groupActionCorr_z (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hg : ∀ y, 0 ≤ g y) (t : ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ groupActionCorr g t z) ∧
    ∫ z : EuclideanSpace ℝ (Fin d), groupActionCorr g t z =
      (∫ y : EuclideanSpace ℝ (Fin d), g y) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let Ig : ℝ := ∫ y : E, g y
  have hprod : Integrable (fun p : E × E ↦ g p.2 * g (t • p.2 - p.1)) (volume.prod volume) := by
    rw [← Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding, integrable_prod_iff]
    · simp only [Function.comp_apply, Prod.swap_prod_mk]
      refine ⟨ae_of_all _ fun y ↦ (g.integrable.comp_sub_left (t • y)).const_mul (g y), ?_⟩
      have hconst : ∀ y : E, ∫ z : E, ‖g y * g (t • y - z)‖ = g y * Ig := fun y ↦ by
        simp_rw [Real.norm_of_nonneg (mul_nonneg (hg y) (hg _)),
          integral_const_mul, integral_sub_left_eq_self (fun w : E ↦ g w) volume (t • y)]
        dsimp only [Ig]
      rw [funext hconst]
      exact g.integrable.mul_const Ig
    · exact (by fun_prop :
        Continuous fun p : E × E ↦ g p.1 * g (t • p.1 - p.2)).aestronglyMeasurable
  refine ⟨hprod.integral_prod_left, ?_⟩
  rw [show (fun z : E ↦ groupActionCorr g t z) = fun z : E ↦ ∫ y : E, g y * g (t • y - z) from rfl,
    integral_integral_swap (f := fun z y : E ↦ g y * g (t • y - z)) hprod]
  have hinner : ∀ y : E, (∫ z : E, g y * g (t • y - z)) = g y * Ig := fun y ↦ by
    rw [integral_const_mul, integral_sub_left_eq_self (fun w : E ↦ g w) volume (t • y)]
  rw [funext hinner, integral_mul_const, ← sq]

private lemma integrable_groupActionCorr_slice
    (g₁ g₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hg₁ : ∀ x, 0 ≤ g₁ x) (hg₂ : ∀ y, 0 ≤ g₂ y) (t : ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      t⁻¹ * (groupActionCorr g₁ t z * groupActionCorr g₂ t z)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Mg₁ : ℝ := SchwartzMap.seminorm ℝ 0 0 g₁
  let Ig₁ : ℝ := ∫ x : E, g₁ x
  have hC₁_bdd : ∀ z : E, ‖groupActionCorr g₁ t z‖ ≤ Mg₁ * Ig₁ := fun z ↦ by
    rw [Real.norm_of_nonneg (groupActionCorr_nonneg hg₁ t z), groupActionCorr_def]
    calc ∫ x : E, g₁ x * g₁ (t • x - z)
        ≤ ∫ x : E, g₁ x * Mg₁ := by
          refine integral_mono (integrable_groupActionCorr_integrand g₁ t z)
            (g₁.integrable.mul_const Mg₁) fun x ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (hg₁ x)
          have h1 := g₁.norm_le_seminorm ℝ (t • x - z)
          rwa [Real.norm_of_nonneg (hg₁ _)] at h1
      _ = Mg₁ * Ig₁ := by rw [integral_mul_const, mul_comm]
  have hC₂_int := (integrable_groupActionCorr_z g₂ hg₂ t).1
  have hsm1 : AEStronglyMeasurable (fun z : E ↦ groupActionCorr g₁ t z) volume :=
    ((stronglyMeasurable_groupActionCorr g₁).comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact (hC₂_int.bdd_mul hsm1 (ae_of_all _ hC₁_bdd)).const_mul t⁻¹

private lemma integrable_groupActionCorr_prod_Icc
    {a b : ℝ} (ha : 0 < a)
    (g₁ g₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hg₁ : ∀ x, 0 ≤ g₁ x) (hg₂ : ∀ y, 0 ≤ g₂ y) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      p.1⁻¹ * (groupActionCorr g₁ p.1 p.2 * groupActionCorr g₂ p.1 p.2))
      ((volume.restrict (Icc a b)).prod volume) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Mg₁ : ℝ := SchwartzMap.seminorm ℝ 0 0 g₁
  let Ig₁ : ℝ := ∫ x : E, g₁ x
  let Ig₂ : ℝ := ∫ y : E, g₂ y
  have hMg₁ : 0 ≤ Mg₁ := apply_nonneg (SchwartzMap.seminorm ℝ 0 0) g₁
  have hIg₁ : 0 ≤ Ig₁ := integral_nonneg hg₁
  have hsm1 := stronglyMeasurable_groupActionCorr g₁
  have hsm2 := stronglyMeasurable_groupActionCorr g₂
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × E ↦ p.1⁻¹ * (groupActionCorr g₁ p.1 p.2 * groupActionCorr g₂ p.1 p.2))
      ((volume.restrict (Icc a b)).prod volume) :=
    (measurable_fst.inv.stronglyMeasurable.mul (hsm1.mul hsm2)).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  refine ⟨ae_of_all _ fun t ↦ integrable_groupActionCorr_slice g₁ g₂ hg₁ hg₂ t, ?_⟩
  have hmeas_z : AEStronglyMeasurable (fun t : ℝ ↦
      ∫ z : E, ‖t⁻¹ * (groupActionCorr g₁ t z * groupActionCorr g₂ t z)‖)
      (volume.restrict (Icc a b)) := hmeas.norm.integral_prod_right'
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp [Real.volume_Icc]⟩
  refine (integrable_const (a⁻¹ * (Mg₁ * Ig₁ * Ig₂ ^ 2))).mono' hmeas_z ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  obtain ⟨hC₂_i, hC₂_val⟩ := integrable_groupActionCorr_z g₂ hg₂ t
  have hC₁_bdd : ∀ z : E, groupActionCorr g₁ t z ≤ Mg₁ * Ig₁ := fun z ↦ by
    rw [groupActionCorr_def]
    calc ∫ x : E, g₁ x * g₁ (t • x - z)
        ≤ ∫ x : E, g₁ x * Mg₁ := by
          refine integral_mono (integrable_groupActionCorr_integrand g₁ t z)
            (g₁.integrable.mul_const Mg₁) fun x ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (hg₁ x)
          have h1 := g₁.norm_le_seminorm ℝ (t • x - z)
          rwa [Real.norm_of_nonneg (hg₁ _)] at h1
      _ = Mg₁ * Ig₁ := by rw [integral_mul_const, mul_comm]
  have hterm_le : ∀ z : E, ‖t⁻¹ * (groupActionCorr g₁ t z * groupActionCorr g₂ t z)‖ ≤
      (a⁻¹ * (Mg₁ * Ig₁)) * groupActionCorr g₂ t z := fun z ↦ by
    have hC₁0 := groupActionCorr_nonneg hg₁ t z
    have hC₂0 := groupActionCorr_nonneg hg₂ t z
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr ht_pos.le) (mul_nonneg hC₁0 hC₂0))]
    calc t⁻¹ * (groupActionCorr g₁ t z * groupActionCorr g₂ t z)
        ≤ a⁻¹ * ((Mg₁ * Ig₁) * groupActionCorr g₂ t z) :=
          mul_le_mul (inv_anti₀ ha ht.1)
            (mul_le_mul_of_nonneg_right (hC₁_bdd z) hC₂0)
            (mul_nonneg hC₁0 hC₂0) (inv_nonneg.mpr ha.le)
      _ = (a⁻¹ * (Mg₁ * Ig₁)) * groupActionCorr g₂ t z := by ring
  calc ∫ z : E, ‖t⁻¹ * (groupActionCorr g₁ t z * groupActionCorr g₂ t z)‖
      ≤ ∫ z : E, (a⁻¹ * (Mg₁ * Ig₁)) * groupActionCorr g₂ t z :=
        integral_mono (integrable_groupActionCorr_slice g₁ g₂ hg₁ hg₂ t).norm
          (hC₂_i.const_mul _) hterm_le
    _ = a⁻¹ * (Mg₁ * Ig₁ * Ig₂ ^ 2) := by rw [integral_const_mul, hC₂_val]; ring

private lemma cauchy_schwarz_restrict {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (U : Set α) (hU : μ U < ⊤)
    {f : α → ℝ} (hf_sq : Integrable (fun x ↦ f x ^ 2) (μ.restrict U))
    (hf_int : Integrable f (μ.restrict U)) :
    (∫ x in U, f x ∂μ) ^ 2 ≤ μ.real U * ∫ x in U, f x ^ 2 ∂μ := by
  let ν : Measure α := μ.restrict U
  have : IsFiniteMeasure ν := ⟨by simpa [ν] using hU⟩
  let A : ℝ := ∫ x, f x ∂ν
  let B : ℝ := ν.real univ
  have hB : 0 ≤ B := measureReal_nonneg
  have hquad : 0 ≤ ∫ x, (B * f x - A) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have hint1 : Integrable (fun x : α ↦ B ^ 2 * f x ^ 2) ν := hf_sq.const_mul _
  have hint2 : Integrable (fun x : α ↦ (2 * B * A) * f x) ν := hf_int.const_mul _
  have hint12 : Integrable (fun x : α ↦ B ^ 2 * f x ^ 2 - (2 * B * A) * f x) ν :=
    hint1.sub hint2
  have hquad_eq : ∫ x, (B * f x - A) ^ 2 ∂ν =
      B ^ 2 * ∫ x, f x ^ 2 ∂ν - 2 * B * A * A + B * A ^ 2 := by
    rw [show (fun x ↦ (B * f x - A) ^ 2) = fun x ↦ (B ^ 2 * f x ^ 2 - (2 * B * A) * f x) + A ^ 2
        from funext fun x ↦ by ring,
      integral_add hint12 (integrable_const _), integral_sub hint1 hint2,
      integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]
  rw [hquad_eq] at hquad
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · have hν0 : ν = 0 := by
      have h0 := hB0.symm
      dsimp only [B] at h0
      rwa [Measure.real, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top ν univ),
        Measure.measure_univ_eq_zero] at h0
    simp [ν, hν0]
  · have hcalc : B * (B * ∫ x, f x ^ 2 ∂ν - A ^ 2) =
        B ^ 2 * ∫ x, f x ^ 2 ∂ν - 2 * B * A * A + B * A ^ 2 := by ring
    have hdiff : 0 ≤ B * ∫ x, f x ^ 2 ∂ν - A ^ 2 := by nlinarith
    have hU_real : μ.real U = B := by
      dsimp only [B, ν]
      rw [Measure.real, Measure.real, Measure.restrict_apply_univ]
    rw [hU_real]
    linarith

private lemma mollifiedMeasureDensity_supp_dist
    {E₁ : Set (EuclideanSpace ℝ (Fin d))} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hμ_supp : μ E₁ᶜ = 0)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (hψ_ball : ∀ u, 1 < ‖u‖ → ψ u = 0)
    {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin d)}
    (hx : mollifiedMeasureDensity μ ψ ε x ≠ 0) :
    ∃ x₀ ∈ E₁, ‖x - x₀‖ ≤ ε := by
  rw [mollifiedMeasureDensity_def] at hx
  have hint_ne : ∫ y : EuclideanSpace ℝ (Fin d), ψ (ε⁻¹ • (x - y)) ∂μ ≠ 0 :=
    right_ne_zero_of_mul hx
  by_contra! hno
  have hae : ∀ᵐ y : EuclideanSpace ℝ (Fin d) ∂μ, ψ (ε⁻¹ • (x - y)) = 0 := by
    filter_upwards [ae_iff.mpr hμ_supp] with y hy
    apply hψ_ball
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    calc 1 = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
      _ < ε⁻¹ * ‖x - y‖ := mul_lt_mul_of_pos_left (hno y hy) (inv_pos.mpr hε)
  exact hint_ne (integral_eq_zero_of_ae hae)

private lemma exists_radius_toSphere_lt
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hH0 : μH[(d : ℝ) - 1] K = 0) (hd : 1 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∃ r₀ > 0, (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
      {ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        Metric.infDist (ω : EuclideanSpace ℝ (Fin d)) K < r₀} < ENNReal.ofReal η := by
  let E := EuclideanSpace ℝ (Fin d)
  have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) hd
  have hHE0 : μHE[Module.finrank ℝ E - 1] K = 0 := by
    rw [finrank_euclideanSpace_fin, Measure.euclideanHausdorffMeasure_eq_zero_iff]
    simpa [hd_cast] using hH0
  have hS0 : (volume : Measure E).toSphere (Subtype.val ⁻¹' K) = 0 := by
    have hmap : ((volume : Measure E).toSphere.map Subtype.val) K = 0 := by
      rw [← TauCeti.euclideanHausdorffMeasure_restrict_sphere, Measure.restrict_apply']
      · exact measure_mono_null inter_subset_left hHE0
      · exact isClosed_sphere.measurableSet
    rwa [Measure.map_apply measurable_subtype_coe hK.measurableSet] at hmap
  let U : ℕ → Set (sphere (0 : E) 1) := fun n ↦
    {ω : sphere (0 : E) 1 | Metric.infDist (ω : E) K < 1 / ((n : ℝ) + 1)}
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦
    isOpen_lt (Metric.continuous_infDist_pt K |>.comp continuous_subtype_val) continuous_const
  have hU_anti : Antitone U := fun m n hmn ω hω ↦ by
    dsimp only [U, mem_ofPred_eq] at hω ⊢
    refine lt_of_lt_of_le hω ?_
    gcongr
  have hU_inter : (⋂ n : ℕ, U n) = Subtype.val ⁻¹' K := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, mem_preimage, U]
    constructor
    · intro h
      have h0 : Metric.infDist (ω : E) K ≤ 0 := by
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
        have hlt := h n
        simp only [one_div] at hn hlt
        linarith
      exact (hK.isClosed.mem_iff_infDist_zero hK_ne).mpr (le_antisymm h0 Metric.infDist_nonneg)
    · intro hω n
      rw [(hK.isClosed.mem_iff_infDist_zero hK_ne).mp hω]
      positivity
  have h_tendsto := MeasureTheory.tendsto_measure_iInter_atTop
    (fun n ↦ (hU_open n).measurableSet.nullMeasurableSet) hU_anti
    ⟨0, measure_ne_top ((volume : Measure E).toSphere) (U 0)⟩
  rw [hU_inter, hS0] at h_tendsto
  have hev : ∀ᶠ n in atTop, (volume : Measure E).toSphere (U n) < ENNReal.ofReal η :=
    (tendsto_order.mp h_tendsto).2 (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

end PrivateHelpers

section MainTheorems

variable {d : ℕ}

/-- Total mass conservation for mollification: if `ψ` is a Schwartz mollifier with `∫ ψ = 1`
and `μ` is finite, then `∫ x, mollifiedMeasureDensity μ ψ ε x = μ.real univ` for `0 < ε`. -/
theorem integral_mollifiedMeasureDensity_eq
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hψ₁ : ∫ u : EuclideanSpace ℝ (Fin d), ψ u = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x : EuclideanSpace ℝ (Fin d), mollifiedMeasureDensity μ ψ ε x = μ.real univ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hprod := integrable_mollifiedMeasureDensity_prod μ ψ hε
  have hswap := integral_integral_swap
    (f := fun x y : E ↦ ε ^ (-(d : ℝ)) * ψ (ε⁻¹ • (x - y))) hprod
  have hlhs : (∫ x : E, mollifiedMeasureDensity μ ψ ε x) =
      ∫ x : E, ∫ y : E, ε ^ (-(d : ℝ)) * ψ (ε⁻¹ • (x - y)) ∂μ := by
    congr 1 with x
    rw [mollifiedMeasureDensity_def, integral_const_mul]
  rw [hlhs, hswap]
  have hinner : ∀ y : E, (∫ x : E, ε ^ (-(d : ℝ)) * ψ (ε⁻¹ • (x - y))) = 1 := fun y ↦ by
    have hdim : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
    have hdet : |(ε⁻¹ ^ d)⁻¹| = ε ^ d := by
      rw [abs_of_pos (by positivity), inv_pow, inv_inv]
    rw [integral_const_mul, integral_sub_right_eq_self (fun x : E ↦ ψ (ε⁻¹ • x)) y,
      volume.integral_comp_smul (fun u : E ↦ ψ u) ε⁻¹, hdim,
      Real.rpow_neg hε.le, Real.rpow_natCast, smul_eq_mul, hdet, hψ₁, mul_one,
      inv_mul_cancel₀ (pow_ne_zero d hε.ne')]
  rw [funext hinner, integral_const, smul_eq_mul, mul_one]

/-- Total spherical mass of `mollifiedRadialPushforward`: for `1 ≤ d` and real Schwartz functions
`g₁, g₂`, integrating over the unit sphere yields `(∫ x, g₁ x) * (∫ y, g₂ y)`. -/
theorem integral_toSphere_mollifiedRadialPushforward_eq (hd : 1 ≤ d)
    (g₁ g₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      mollifiedRadialPushforward g₁ g₂ ω ∂volume.toSphere =
      (∫ x : EuclideanSpace ℝ (Fin d), g₁ x) * (∫ y : EuclideanSpace ℝ (Fin d), g₂ y) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ_sph : Measure (sphere (0 : E) 1) := volume.toSphere
  let F : E → sphere (0 : E) 1 → ℝ := fun x ω ↦
    g₁ x * ∫ r in Ioi (0 : ℝ), g₂ (x + r • (ω : E)) * r ^ (d - 1)
  obtain ⟨M, hM, hray⟩ := radialLine_bound hd g₂
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.prod μ_sph) :=
    (g₁.continuous.comp continuous_fst).aestronglyMeasurable.mul
      (StronglyMeasurable.integral_prod_right (by fun_prop)).aestronglyMeasurable
  have hF_int : Integrable (Function.uncurry F) (volume.prod μ_sph) := by
    rw [MeasureTheory.integrable_prod_iff hF_meas]
    refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
    · have hdom_ω : Integrable (fun _ : sphere (0 : E) 1 ↦ M * (1 + ‖x‖) ^ (d + 1) * ‖g₁ x‖)
          μ_sph := integrable_const _
      refine hdom_ω.mono'
        (((StronglyMeasurable.integral_prod_right (by fun_prop)).const_mul
          (g₁ x)).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ ?_)
      dsimp only [Function.uncurry, F]
      rw [Real.norm_eq_abs, abs_mul]
      calc |g₁ x| * |∫ r in Ioi (0 : ℝ), g₂ (x + r • (ω : E)) * r ^ (d - 1)|
          ≤ |g₁ x| * (M * (1 + ‖x‖) ^ (d + 1)) :=
            mul_le_mul_of_nonneg_left (radialLine_abs_integral_le M g₂ hray x ω) (abs_nonneg _)
        _ = M * (1 + ‖x‖) ^ (d + 1) * ‖g₁ x‖ := by rw [Real.norm_eq_abs]; ring
    · have hdom_x : Integrable (fun x : E ↦
          μ_sph.real univ * (M * (1 + ‖x‖) ^ (d + 1) * ‖g₁ x‖)) := by
        simpa [mul_assoc] using
          ((integrable_one_add_norm_pow_mul g₁ (d + 1)).const_mul M).const_mul _
      refine hdom_x.mono' hF_meas.norm.integral_prod_right' (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ ω : sphere (0 : E) 1, ‖F x ω‖ ∂μ_sph
          ≤ ∫ _ : sphere (0 : E) 1, M * (1 + ‖x‖) ^ (d + 1) * ‖g₁ x‖ ∂μ_sph := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (integrable_const _) (ae_of_all _ fun ω ↦ ?_)
            dsimp only [F]
            rw [Real.norm_eq_abs, abs_mul]
            calc |g₁ x| * |∫ r in Ioi (0 : ℝ), g₂ (x + r • (ω : E)) * r ^ (d - 1)|
                ≤ |g₁ x| * (M * (1 + ‖x‖) ^ (d + 1)) :=
                  mul_le_mul_of_nonneg_left (radialLine_abs_integral_le M g₂ hray x ω)
                    (abs_nonneg _)
              _ = M * (1 + ‖x‖) ^ (d + 1) * ‖g₁ x‖ := by rw [Real.norm_eq_abs]; ring
        _ = μ_sph.real univ * (M * (1 + ‖x‖) ^ (d + 1) * ‖g₁ x‖) := by
            simp [smul_eq_mul]
  have hswap := integral_integral_swap (f := F) hF_int
  have hrhs : (∫ x : E, ∫ ω : sphere (0 : E) 1, F x ω ∂μ_sph) =
      (∫ x : E, g₁ x) * (∫ y : E, g₂ y) := by
    have hinner : ∀ x : E, (∫ ω : sphere (0 : E) 1, F x ω ∂μ_sph) = g₁ x * ∫ y : E, g₂ y := by
      intro x
      dsimp only [F]
      rw [integral_const_mul, integral_polar_toSphere_shift hd g₂ x]
    rw [funext hinner, integral_mul_const]
  rw [← hrhs, hswap]
  rfl

/-- **Liu's $L^2$ two-sided identity (`arXiv:2111.12327`, Theorem 2.1 and Remark 2.2)**:
for nonnegative Schwartz functions `g₁, g₂` supported inside `closedBall 0 R₀` and separated by
distance at least `δ₀ > 0`, the spherical $L^2$ norm squared of `mollifiedRadialPushforward g₁ g₂`
lies between `δ₀ ^ d` and `(2 * R₀) ^ d` times the translation-dilation group-action integral over
`Icc (δ₀ / (2 * R₀)) ((2 * R₀) / δ₀)`. -/
theorem liu_radial_l2_bounds (hd : 1 ≤ d)
    {δ₀ R₀ : ℝ} (hδ₀ : 0 < δ₀) (hR₀ : 0 < R₀)
    (g₁ g₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hg₁ : ∀ x, 0 ≤ g₁ x) (hg₂ : ∀ y, 0 ≤ g₂ y)
    (hsupp : ∀ x y : EuclideanSpace ℝ (Fin d),
      g₁ x ≠ 0 → g₂ y ≠ 0 → δ₀ ≤ dist x y ∧ ‖x‖ ≤ R₀ ∧ ‖y‖ ≤ R₀) :
    let D : ℝ := 2 * R₀
    let a : ℝ := δ₀ / D
    let b : ℝ := D / δ₀
    δ₀ ^ d * ∫ t in Icc a b, t⁻¹ *
        ∫ z : EuclideanSpace ℝ (Fin d), groupActionCorr g₁ t z * groupActionCorr g₂ t z ≤
      ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (mollifiedRadialPushforward g₁ g₂ ω) ^ 2 ∂volume.toSphere ∧
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (mollifiedRadialPushforward g₁ g₂ ω) ^ 2 ∂volume.toSphere ≤
      (2 * R₀) ^ d * ∫ t in Icc a b, t⁻¹ *
        ∫ z : EuclideanSpace ℝ (Fin d), groupActionCorr g₁ t z * groupActionCorr g₂ t z := by
  let E := EuclideanSpace ℝ (Fin d)
  let D : ℝ := 2 * R₀
  let a : ℝ := δ₀ / D
  let b : ℝ := D / δ₀
  have hD : 0 < D := by dsimp [D]; linarith
  have ha : 0 < a := div_pos hδ₀ hD
  have h_lhs_int : Integrable (fun ω : sphere (0 : E) 1 ↦
      (mollifiedRadialPushforward g₁ g₂ ω) ^ 2) volume.toSphere :=
    integrable_mollifiedRadialPushforward_sq hd g₁ g₂
  have h_rhs_int := integrable_groupActionCorr_prod_Icc (b := b) ha g₁ g₂ hg₁ hg₂
  have h_rhs_t_int : IntegrableOn (fun t : ℝ ↦
      t⁻¹ * ∫ z : E, groupActionCorr g₁ t z * groupActionCorr g₂ t z) (Icc a b) := by
    refine h_rhs_int.integral_prod_left.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    exact integral_const_mul t⁻¹ (fun z : E ↦
      groupActionCorr g₁ t z * groupActionCorr g₂ t z)
  have h_lhs_ofReal : ENNReal.ofReal
      (∫ ω : sphere (0 : E) 1, (mollifiedRadialPushforward g₁ g₂ ω) ^ 2 ∂volume.toSphere) =
      ∫⁻ ω : sphere (0 : E) 1,
        ENNReal.ofReal ((mollifiedRadialPushforward g₁ g₂ ω) ^ 2) ∂volume.toSphere :=
    ofReal_integral_eq_lintegral_ofReal h_lhs_int (ae_of_all _ fun _ ↦ sq_nonneg _)
  have h_lhs_expand : ENNReal.ofReal
      (∫ ω : sphere (0 : E) 1, (mollifiedRadialPushforward g₁ g₂ ω) ^ 2 ∂volume.toSphere) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z : E, ∫⁻ x : E, ∫⁻ y : E,
        ENNReal.ofReal (t⁻¹ * (t * ‖y - x‖) ^ d *
          (g₁ x * g₁ (t • x - z) * g₂ y * g₂ (t • y - z))) := by
    rw [h_lhs_ofReal]
    have h_inner_ofReal : ∀ ω : sphere (0 : E) 1,
        ENNReal.ofReal ((mollifiedRadialPushforward g₁ g₂ ω) ^ 2) =
          ∫⁻ x : E, ∫⁻ x' : E, ∫⁻ r₁ in Ioi (0 : ℝ), ∫⁻ r₂ in Ioi (0 : ℝ),
            ENNReal.ofReal (r₁ ^ (d - 1) * r₂ ^ (d - 1) *
              (g₁ x * g₁ x' * g₂ (x + r₁ • (ω : E)) * g₂ (x' + r₂ • (ω : E)))) := by
      intro ω
      have hν : ENNReal.ofReal (mollifiedRadialPushforward g₁ g₂ ω) =
          ∫⁻ x : E, ∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (g₁ x * g₂ (x + r • (ω : E)) * r ^ (d - 1)) := by
        rw [mollifiedRadialPushforward_def, ofReal_integral_eq_lintegral_ofReal
            (integrable_mollifiedRadialPushforward_inner hd g₁ g₂ ω)
            (ae_of_all _ fun x ↦ mul_nonneg (hg₁ x) (setIntegral_nonneg measurableSet_Ioi
              fun r hr ↦ mul_nonneg (hg₂ _) (pow_nonneg hr.out.le _)))]
        refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [ENNReal.ofReal_mul (hg₁ x),
          ofReal_integral_eq_lintegral_ofReal (radialLine_integrable_Ioi g₂ x ω)
            ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦
              mul_nonneg (hg₂ _) (pow_nonneg hr.le _)),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
        rw [← ENNReal.ofReal_mul (hg₁ x)]
        congr 1; ring
      have hsq : ENNReal.ofReal ((mollifiedRadialPushforward g₁ g₂ ω) ^ 2) =
          ENNReal.ofReal (mollifiedRadialPushforward g₁ g₂ ω) *
            ENNReal.ofReal (mollifiedRadialPushforward g₁ g₂ ω) := by
        rw [sq, ENNReal.ofReal_mul (mollifiedRadialPushforward_nonneg hg₁ hg₂ ω)]
      rw [hsq, hν]
      let A : E → ℝ≥0∞ := fun x ↦ ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (g₁ x * g₂ (x + r • (ω : E)) * r ^ (d - 1))
      have hA_cont : Continuous
          (fun p : E × ℝ ↦ g₁ p.1 * g₂ (p.1 + p.2 • (ω : E)) * p.2 ^ (d - 1)) := by
        fun_prop
      have hA_meas : Measurable A :=
        Measurable.lintegral_prod_right' (ENNReal.measurable_ofReal.comp hA_cont.measurable)
      change (∫⁻ x : E, A x) * (∫⁻ x' : E, A x') = _
      rw [← lintegral_mul_const _ hA_meas]
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [← lintegral_const_mul _ hA_meas]
      refine lintegral_congr_ae (ae_of_all _ fun x' ↦ ?_)
      dsimp only [A]
      have hAx_cont : Continuous
          (fun r : ℝ ↦ g₁ x * g₂ (x + r • (ω : E)) * r ^ (d - 1)) := by
        fun_prop
      have hAx_meas : Measurable (fun r : ℝ ↦
          ENNReal.ofReal (g₁ x * g₂ (x + r • (ω : E)) * r ^ (d - 1))) :=
        ENNReal.measurable_ofReal.comp hAx_cont.measurable
      rw [← lintegral_mul_const _ hAx_meas]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r₁ (hr₁ : 0 < r₁) ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r₂ _ ↦ ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hg₁ x) (hg₂ _)) (pow_nonneg hr₁.le _))]
      congr 1; ring
    simp_rw [h_inner_ofReal]
    have h_rescale_r₂ : ∀ (ω : sphere (0 : E) 1) (x x' : E) (r₁ : ℝ), 0 < r₁ →
        (∫⁻ r₂ in Ioi (0 : ℝ), ENNReal.ofReal (r₁ ^ (d - 1) * r₂ ^ (d - 1) *
          (g₁ x * g₁ x' * g₂ (x + r₁ • (ω : E)) * g₂ (x' + r₂ • (ω : E))))) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (r₁ ^ (d - 1)) *
          ENNReal.ofReal (t ^ (d - 1) * r₁ ^ d *
            (g₁ x * g₁ x' * g₂ (x + r₁ • (ω : E)) * g₂ (x' + (t * r₁) • (ω : E)))) := by
      intro ω x x' r₁ hr₁
      rw [lintegral_Ioi_mul_left hr₁]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [← ENNReal.ofReal_mul hr₁.le, ← ENNReal.ofReal_mul (pow_nonneg hr₁.le _)]
      congr 1
      calc r₁ * (r₁ ^ (d - 1) * (r₁ * t) ^ (d - 1) *
            (g₁ x * g₁ x' * g₂ (x + r₁ • (ω : E)) * g₂ (x' + (r₁ * t) • (ω : E))))
          = r₁ ^ (d - 1) * (t ^ (d - 1) * (r₁ ^ (d - 1) * r₁) *
              (g₁ x * g₁ x' * g₂ (x + r₁ • (ω : E)) * g₂ (x' + (t * r₁) • (ω : E)))) := by
            rw [mul_pow, mul_comm r₁ t]; ring
        _ = r₁ ^ (d - 1) * (t ^ (d - 1) * r₁ ^ d *
              (g₁ x * g₁ x' * g₂ (x + r₁ • (ω : E)) * g₂ (x' + (t * r₁) • (ω : E)))) := by
            rw [← pow_succ, Nat.sub_add_cancel hd]
    have h_swap1 : ∀ ω : sphere (0 : E) 1,
        (∫⁻ x : E, ∫⁻ x' : E, ∫⁻ r₁ in Ioi (0 : ℝ), ∫⁻ r₂ in Ioi (0 : ℝ),
          ENNReal.ofReal (r₁ ^ (d - 1) * r₂ ^ (d - 1) *
            (g₁ x * g₁ x' * g₂ (x + r₁ • (ω : E)) * g₂ (x' + r₂ • (ω : E))))) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : E, ∫⁻ x' : E, ∫⁻ r₁ in Ioi (0 : ℝ),
          ENNReal.ofReal (r₁ ^ (d - 1)) *
            ENNReal.ofReal (t ^ (d - 1) * r₁ ^ d *
              (g₁ x * g₁ x' * g₂ (x + r₁ • (ω : E)) * g₂ (x' + (t * r₁) • (ω : E)))) := by
      intro ω
      let G : E → E → ℝ → ℝ → ℝ≥0∞ := fun x x' r₁ t ↦
        ENNReal.ofReal (r₁ ^ (d - 1)) *
          ENNReal.ofReal (t ^ (d - 1) * r₁ ^ d *
            (g₁ x * g₁ x' * g₂ (x + r₁ • (ω : E)) * g₂ (x' + (t * r₁) • (ω : E))))
      have hG_meas : ∀ x x' : E, Measurable (Function.uncurry (G x x')) := by
        intro x x'
        have hc : Continuous (fun p : ℝ × ℝ ↦ p.2 ^ (d - 1) * p.1 ^ d *
            (g₁ x * g₁ x' * g₂ (x + p.1 • (ω : E)) *
              g₂ (x' + (p.2 * p.1) • (ω : E)))) := by
          fun_prop
        exact (ENNReal.measurable_ofReal.comp (continuous_fst.pow _).measurable).mul
          (ENNReal.measurable_ofReal.comp hc.measurable)
      have h_in : ∀ x x' : E,
          (∫⁻ r₁ in Ioi (0 : ℝ), ∫⁻ r₂ in Ioi (0 : ℝ),
            ENNReal.ofReal (r₁ ^ (d - 1) * r₂ ^ (d - 1) *
              (g₁ x * g₁ x' * g₂ (x + r₁ • (ω : E)) * g₂ (x' + r₂ • (ω : E))))) =
          ∫⁻ t in Ioi (0 : ℝ), ∫⁻ r₁ in Ioi (0 : ℝ), G x x' r₁ t := fun x x' ↦ by
        rw [setLIntegral_congr_fun measurableSet_Ioi (fun r₁ hr₁ ↦ h_rescale_r₂ ω x x' r₁ hr₁)]
        exact lintegral_lintegral_swap (hG_meas x x').aemeasurable
      simp_rw [h_in]
      have hG_xr : ∀ x : E,
          Measurable (fun p : (E × ℝ) × ℝ ↦ G x p.1.1 p.2 p.1.2) := by
        intro x
        have hc : Continuous (fun p : (E × ℝ) × ℝ ↦ p.1.2 ^ (d - 1) * p.2 ^ d *
            (g₁ x * g₁ p.1.1 * g₂ (x + p.2 • (ω : E)) *
              g₂ (p.1.1 + (p.1.2 * p.2) • (ω : E)))) := by
          fun_prop
        exact (ENNReal.measurable_ofReal.comp (continuous_snd.pow _).measurable).mul
          (ENNReal.measurable_ofReal.comp hc.measurable)
      have h_out1 : ∀ x : E,
          (∫⁻ x' : E, ∫⁻ t in Ioi (0 : ℝ), ∫⁻ r₁ in Ioi (0 : ℝ), G x x' r₁ t) =
          ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x' : E, ∫⁻ r₁ in Ioi (0 : ℝ), G x x' r₁ t := fun x ↦
        lintegral_lintegral_swap (μ := volume) (ν := volume.restrict (Ioi 0))
          (Measurable.lintegral_prod_right' (hG_xr x)).aemeasurable
      simp_rw [h_out1]
      refine lintegral_lintegral_swap (μ := volume) (ν := volume.restrict (Ioi 0)) ?_
      have hG_all :
          Measurable (fun q : ((E × ℝ) × E) × ℝ ↦ G q.1.1.1 q.1.2 q.2 q.1.1.2) := by
        have hc : Continuous (fun q : ((E × ℝ) × E) × ℝ ↦
            q.1.1.2 ^ (d - 1) * q.2 ^ d *
              (g₁ q.1.1.1 * g₁ q.1.2 * g₂ (q.1.1.1 + q.2 • (ω : E)) *
                g₂ (q.1.2 + (q.1.1.2 * q.2) • (ω : E)))) := by
          fun_prop
        exact (ENNReal.measurable_ofReal.comp (continuous_snd.pow _).measurable).mul
          (ENNReal.measurable_ofReal.comp hc.measurable)
      have hm : Measurable
          (fun p : E × ℝ ↦ ∫⁻ x' : E, ∫⁻ r₁ in Ioi (0 : ℝ), G p.1 x' r₁ p.2) :=
        Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right' hG_all)
      exact hm.aemeasurable
    simp_rw [h_swap1]
    have h_swap_ω :
        (∫⁻ ω : sphere (0 : E) 1, (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : E, ∫⁻ x' : E,
          ∫⁻ r₁ in Ioi (0 : ℝ),
            ENNReal.ofReal (r₁ ^ (d - 1)) *
              ENNReal.ofReal (t ^ (d - 1) * r₁ ^ d *
                (g₁ x * g₁ x' * g₂ (x + r₁ • (ω : E)) * g₂ (x' + (t * r₁) • (ω : E)))))
          ∂volume.toSphere) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : E, ∫⁻ x' : E,
          (∫⁻ ω : sphere (0 : E) 1, (∫⁻ r₁ in Ioi (0 : ℝ),
            ENNReal.ofReal (r₁ ^ (d - 1)) *
              ENNReal.ofReal (t ^ (d - 1) * r₁ ^ d *
                (g₁ x * g₁ x' * g₂ (x + r₁ • (ω : E)) * g₂ (x' + (t * r₁) • (ω : E)))))
            ∂volume.toSphere) := by
      let H : sphere (0 : E) 1 → ℝ → E → E → ℝ → ℝ≥0∞ := fun ω t x x' r₁ ↦
        ENNReal.ofReal (r₁ ^ (d - 1)) *
          ENNReal.ofReal (t ^ (d - 1) * r₁ ^ d *
            (g₁ x * g₁ x' * g₂ (x + r₁ • (ω : E)) * g₂ (x' + (t * r₁) • (ω : E))))
      have h1_meas : Measurable (fun q : (((sphere (0 : E) 1 × ℝ) × E) × E) × ℝ ↦
          H q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2) := by
        have hc : Continuous (fun q : (((sphere (0 : E) 1 × ℝ) × E) × E) × ℝ ↦
            q.1.1.1.2 ^ (d - 1) * q.2 ^ d *
              (g₁ q.1.1.2 * g₁ q.1.2 * g₂ (q.1.1.2 + q.2 • (q.1.1.1.1 : E)) *
                g₂ (q.1.2 + (q.1.1.1.2 * q.2) • (q.1.1.1.1 : E)))) := by
          fun_prop
        exact (ENNReal.measurable_ofReal.comp (continuous_snd.pow _).measurable).mul
          (ENNReal.measurable_ofReal.comp hc.measurable)
      have h1 :
          (∫⁻ ω : sphere (0 : E) 1, (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : E, ∫⁻ x' : E,
            ∫⁻ r₁ in Ioi (0 : ℝ), H ω t x x' r₁) ∂volume.toSphere) =
          ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ω : sphere (0 : E) 1, (∫⁻ x : E, ∫⁻ x' : E,
            ∫⁻ r₁ in Ioi (0 : ℝ), H ω t x x' r₁) ∂volume.toSphere :=
        lintegral_lintegral_swap (μ := volume.toSphere) (ν := volume.restrict (Ioi 0))
          (Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right'
            (Measurable.lintegral_prod_right' h1_meas))).aemeasurable
      change (∫⁻ ω : sphere (0 : E) 1, (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : E, ∫⁻ x' : E,
        ∫⁻ r₁ in Ioi (0 : ℝ), H ω t x x' r₁) ∂volume.toSphere) = _
      rw [h1]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      have ht_meas : Measurable (fun q : ((sphere (0 : E) 1 × E) × E) × ℝ ↦
          H q.1.1.1 t q.1.1.2 q.1.2 q.2) := by
        have hc : Continuous (fun q : ((sphere (0 : E) 1 × E) × E) × ℝ ↦
            t ^ (d - 1) * q.2 ^ d *
              (g₁ q.1.1.2 * g₁ q.1.2 * g₂ (q.1.1.2 + q.2 • (q.1.1.1 : E)) *
                g₂ (q.1.2 + (t * q.2) • (q.1.1.1 : E)))) := by
          fun_prop
        exact (ENNReal.measurable_ofReal.comp (continuous_snd.pow _).measurable).mul
          (ENNReal.measurable_ofReal.comp hc.measurable)
      have h2 :
          (∫⁻ ω : sphere (0 : E) 1, (∫⁻ x : E, ∫⁻ x' : E, ∫⁻ r₁ in Ioi (0 : ℝ),
            H ω t x x' r₁) ∂volume.toSphere) =
          ∫⁻ x : E, ∫⁻ ω : sphere (0 : E) 1, (∫⁻ x' : E, ∫⁻ r₁ in Ioi (0 : ℝ),
            H ω t x x' r₁) ∂volume.toSphere :=
        lintegral_lintegral_swap (μ := volume.toSphere) (ν := volume)
          (Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right'
            ht_meas)).aemeasurable
      rw [h2]
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have htx_meas : Measurable (fun q : (sphere (0 : E) 1 × E) × ℝ ↦
          H q.1.1 t x q.1.2 q.2) := by
        have hc : Continuous (fun q : (sphere (0 : E) 1 × E) × ℝ ↦
            t ^ (d - 1) * q.2 ^ d *
              (g₁ x * g₁ q.1.2 * g₂ (x + q.2 • (q.1.1 : E)) *
                g₂ (q.1.2 + (t * q.2) • (q.1.1 : E)))) := by
          fun_prop
        exact (ENNReal.measurable_ofReal.comp (continuous_snd.pow _).measurable).mul
          (ENNReal.measurable_ofReal.comp hc.measurable)
      exact lintegral_lintegral_swap (μ := volume.toSphere) (ν := volume)
        (Measurable.lintegral_prod_right' htx_meas).aemeasurable
    rw [h_swap_ω]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have h_polar : ∀ x x' : E,
        (∫⁻ ω : sphere (0 : E) 1, (∫⁻ r₁ in Ioi (0 : ℝ),
          ENNReal.ofReal (r₁ ^ (d - 1)) *
            ENNReal.ofReal (t ^ (d - 1) * r₁ ^ d *
              (g₁ x * g₁ x' * g₂ (x + r₁ • (ω : E)) * g₂ (x' + (t * r₁) • (ω : E)))))
          ∂volume.toSphere) =
        ∫⁻ y : E, ENNReal.ofReal (t⁻¹ * (t * ‖y - x‖) ^ d *
          (g₁ x * g₁ x' * g₂ y * g₂ (x' + t • (y - x)))) := by
      intro x x'
      let F_y : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (t⁻¹ * (t * ‖y - x‖) ^ d *
        (g₁ x * g₁ x' * g₂ y * g₂ (x' + t • (y - x))))
      have hcF : Continuous (fun y : E ↦ t⁻¹ * (t * ‖y - x‖) ^ d *
          (g₁ x * g₁ x' * g₂ y * g₂ (x' + t • (y - x)))) := by
        fun_prop
      have hF_meas : Measurable F_y := ENNReal.measurable_ofReal.comp hcF.measurable
      have hF_shift_meas : Measurable (fun z : E ↦ F_y (x + z)) :=
        hF_meas.comp (measurable_const.add measurable_id)
      have heq_y : (∫⁻ y : E, F_y y) = ∫⁻ z : E, F_y (x + z) :=
        (lintegral_add_left_eq_self F_y x).symm
      rw [heq_y, lintegral_polar_sphereProd hd hF_shift_meas]
      refine lintegral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      refine setLIntegral_congr_fun measurableSet_Ioi fun r₁ (hr₁ : 0 < r₁) ↦ ?_
      congr 1
      have hω_norm : ‖(ω : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
      have hnr : ‖r₁ • (ω : E)‖ = r₁ := by
        rw [norm_smul, Real.norm_of_nonneg hr₁.le, hω_norm, mul_one]
      have ht_pow : t ^ (d - 1) = t⁻¹ * t ^ d := by
        conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ]
        field_simp [ht.ne']
      dsimp only [F_y]
      rw [add_sub_cancel_left, hnr, smul_smul, mul_pow, ht_pow]
      congr 1; ring
    simp_rw [h_polar]
    have hswap_xy : ∀ x : E,
        (∫⁻ x' : E, ∫⁻ y : E, ENNReal.ofReal (t⁻¹ * (t * ‖y - x‖) ^ d *
          (g₁ x * g₁ x' * g₂ y * g₂ (x' + t • (y - x))))) =
        ∫⁻ y : E, ∫⁻ x' : E, ENNReal.ofReal (t⁻¹ * (t * ‖y - x‖) ^ d *
          (g₁ x * g₁ x' * g₂ y * g₂ (x' + t • (y - x)))) := fun x ↦ by
      have hc : Continuous (fun p : E × E ↦ t⁻¹ * (t * ‖p.2 - x‖) ^ d *
          (g₁ x * g₁ p.1 * g₂ p.2 * g₂ (p.1 + t • (p.2 - x)))) := by
        fun_prop
      exact lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp hc.measurable).aemeasurable
    have hsub_x' : ∀ x y : E,
        (∫⁻ x' : E, ENNReal.ofReal (t⁻¹ * (t * ‖y - x‖) ^ d *
          (g₁ x * g₁ x' * g₂ y * g₂ (x' + t • (y - x))))) =
        ∫⁻ z : E, ENNReal.ofReal (t⁻¹ * (t * ‖y - x‖) ^ d *
          (g₁ x * g₁ (t • x - z) * g₂ y * g₂ (t • y - z))) := fun x y ↦ by
      rw [← lintegral_sub_left_eq_self (fun z ↦ ENNReal.ofReal (t⁻¹ * (t * ‖y - x‖) ^ d *
        (g₁ x * g₁ z * g₂ y * g₂ (z + t • (y - x))))) (t • x)]
      refine lintegral_congr_ae (ae_of_all _ fun z ↦ ?_)
      have hvec : (t • x - z) + t • (y - x) = t • y - z := by rw [smul_sub]; abel
      dsimp only
      rw [hvec]
    simp_rw [hswap_xy, hsub_x']
    have h1 :
        (∫⁻ x : E, ∫⁻ y : E, ∫⁻ z : E, ENNReal.ofReal (t⁻¹ * (t * ‖y - x‖) ^ d *
          (g₁ x * g₁ (t • x - z) * g₂ y * g₂ (t • y - z)))) =
        ∫⁻ x : E, ∫⁻ z : E, ∫⁻ y : E, ENNReal.ofReal (t⁻¹ * (t * ‖y - x‖) ^ d *
          (g₁ x * g₁ (t • x - z) * g₂ y * g₂ (t • y - z))) := by
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hc : Continuous (fun p : E × E ↦ t⁻¹ * (t * ‖p.1 - x‖) ^ d *
          (g₁ x * g₁ (t • x - p.2) * g₂ p.1 * g₂ (t • p.1 - p.2))) := by
        fun_prop
      exact lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp hc.measurable).aemeasurable
    rw [h1]
    have hc_all : Continuous (fun q : (E × E) × E ↦ t⁻¹ * (t * ‖q.2 - q.1.1‖) ^ d *
        (g₁ q.1.1 * g₁ (t • q.1.1 - q.1.2) * g₂ q.2 * g₂ (t • q.2 - q.1.2))) := by
      fun_prop
    exact lintegral_lintegral_swap (Measurable.lintegral_prod_right'
      (ENNReal.measurable_ofReal.comp hc_all.measurable)).aemeasurable
  have hsupp_bound : ∀ t ∈ Ioi (0 : ℝ), ∀ z x y : E,
      g₁ x * g₁ (t • x - z) * g₂ y * g₂ (t • y - z) ≠ 0 →
      t ∈ Icc a b ∧ δ₀ ≤ t * ‖y - x‖ ∧ t * ‖y - x‖ ≤ D := by
    intro t (ht : 0 < t) z x y hne
    have hg₁x : g₁ x ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hg₁tz : g₁ (t • x - z) ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hg₂y : g₂ y ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hg₂tz : g₂ (t • y - z) ≠ 0 := fun h0 ↦ hne (by simp [h0])
    obtain ⟨hd1, hxR, hyR⟩ := hsupp x y hg₁x hg₂y
    obtain ⟨hd2, htxR, htyR⟩ := hsupp (t • x - z) (t • y - z) hg₁tz hg₂tz
    have hxy_pos : δ₀ ≤ ‖y - x‖ := by rwa [dist_eq_norm, norm_sub_rev] at hd1
    have hxy_le : ‖y - x‖ ≤ D := by
      calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
        _ ≤ R₀ + R₀ := add_le_add hyR hxR
        _ = D := by dsimp [D]; ring
    have hdist_t : dist (t • x - z) (t • y - z) = t * ‖y - x‖ := by
      rw [dist_eq_norm]
      have hvec : (t • x - z) - (t • y - z) = (-t) • (y - x) := by rw [neg_smul, smul_sub]; abel
      rw [hvec, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht]
    rw [hdist_t] at hd2
    have htxy_le : t * ‖y - x‖ ≤ D := by
      rw [← hdist_t, dist_eq_norm]
      calc ‖(t • x - z) - (t • y - z)‖ ≤ ‖t • x - z‖ + ‖t • y - z‖ := norm_sub_le _ _
        _ ≤ R₀ + R₀ := add_le_add htxR htyR
        _ = D := by dsimp [D]; ring
    have ha_le : a ≤ t := by
      rw [show a = δ₀ / D from rfl, div_le_iff₀ hD]
      exact hd2.trans (mul_le_mul_of_nonneg_left hxy_le ht.le)
    have hb_ge : t ≤ b := by
      rw [show b = D / δ₀ from rfl, le_div_iff₀ hδ₀]
      exact (mul_le_mul_of_nonneg_left hxy_pos ht.le).trans htxy_le
    exact ⟨⟨ha_le, hb_ge⟩, hd2, htxy_le⟩
  have h_core_eq : ∀ t ∈ Ioi (0 : ℝ), ∀ z : E,
      (∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (t⁻¹ * (g₁ x * g₁ (t • x - z) * g₂ y * g₂ (t • y - z)))) =
        ENNReal.ofReal (t⁻¹ * (groupActionCorr g₁ t z * groupActionCorr g₂ t z)) := by
    intro t (ht : 0 < t) z
    have hC₁_ofReal : ENNReal.ofReal (groupActionCorr g₁ t z) =
        ∫⁻ x : E, ENNReal.ofReal (g₁ x * g₁ (t • x - z)) := by
      rw [groupActionCorr_def]
      exact ofReal_integral_eq_lintegral_ofReal (integrable_groupActionCorr_integrand g₁ t z)
        (ae_of_all _ fun x ↦ mul_nonneg (hg₁ x) (hg₁ _))
    have hC₂_ofReal : ENNReal.ofReal (groupActionCorr g₂ t z) =
        ∫⁻ y : E, ENNReal.ofReal (g₂ y * g₂ (t • y - z)) := by
      rw [groupActionCorr_def]
      exact ofReal_integral_eq_lintegral_ofReal (integrable_groupActionCorr_integrand g₂ t z)
        (ae_of_all _ fun y ↦ mul_nonneg (hg₂ y) (hg₂ _))
    have hF1_cont : Continuous (fun x : E ↦ g₁ x * g₁ (t • x - z)) := by fun_prop
    have hF1_meas : Measurable (fun x : E ↦ ENNReal.ofReal (g₁ x * g₁ (t • x - z))) :=
      ENNReal.measurable_ofReal.comp hF1_cont.measurable
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr ht.le),
      ENNReal.ofReal_mul (groupActionCorr_nonneg hg₁ t z),
      hC₁_ofReal, hC₂_ofReal, ← lintegral_mul_const _ hF1_meas,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [← ENNReal.ofReal_mul (mul_nonneg (hg₁ x) (hg₁ _)),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le)]
    congr 1; ring
  have h_rhs_ofReal : ENNReal.ofReal (∫ t in Icc a b,
      t⁻¹ * ∫ z : E, groupActionCorr g₁ t z * groupActionCorr g₂ t z) =
      ∫⁻ t in Icc a b, ∫⁻ z : E,
        ENNReal.ofReal (t⁻¹ * (groupActionCorr g₁ t z * groupActionCorr g₂ t z)) := by
    rw [ofReal_integral_eq_lintegral_ofReal h_rhs_t_int]
    · refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
      have h_inner_int := integrable_groupActionCorr_slice g₁ g₂ hg₁ hg₂ t
      rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal h_inner_int]
      filter_upwards with z
      exact mul_nonneg (inv_nonneg.mpr ht_pos.le)
        (mul_nonneg (groupActionCorr_nonneg hg₁ t z) (groupActionCorr_nonneg hg₂ t z))
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact mul_nonneg (inv_nonneg.mpr (lt_of_lt_of_le ha ht.1).le)
        (integral_nonneg fun z ↦ mul_nonneg
          (groupActionCorr_nonneg hg₁ t z) (groupActionCorr_nonneg hg₂ t z))
  have hIcc_sub : Icc a b ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le ha ht.1
  constructor
  · rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_mul (pow_nonneg hδ₀.le d), h_lhs_expand, h_rhs_ofReal,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (lintegral_mono_set hIcc_sub)
    refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z ↦ ?_
    rw [← h_core_eq t ht_pos z, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y ↦ ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hδ₀.le d)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hne : g₁ x * g₁ (t • x - z) * g₂ y * g₂ (t • y - z) = 0
    · simp [hne]
    · have hprod_nonneg : 0 ≤ g₁ x * g₁ (t • x - z) * g₂ y * g₂ (t • y - z) :=
        mul_nonneg (mul_nonneg (mul_nonneg (hg₁ _) (hg₁ _)) (hg₂ _)) (hg₂ _)
      obtain ⟨_, hd_low, _⟩ := hsupp_bound t ht_pos z x y hne
      have hpow : δ₀ ^ d ≤ (t * ‖y - x‖) ^ d := pow_le_pow_left₀ hδ₀.le hd_low d
      calc δ₀ ^ d * (t⁻¹ * (g₁ x * g₁ (t • x - z) * g₂ y * g₂ (t • y - z)))
          = t⁻¹ * δ₀ ^ d * (g₁ x * g₁ (t • x - z) * g₂ y * g₂ (t • y - z)) := by ring
        _ ≤ t⁻¹ * (t * ‖y - x‖) ^ d * (g₁ x * g₁ (t • x - z) * g₂ y * g₂ (t • y - z)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr ht_pos.le)) hprod_nonneg
  · change ∫ ω : sphere (0 : E) 1, (mollifiedRadialPushforward g₁ g₂ ω) ^ 2 ∂volume.toSphere ≤
      D ^ d * ∫ t in Icc a b, t⁻¹ * ∫ z : E, groupActionCorr g₁ t z * groupActionCorr g₂ t z
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hD.le d)
        (setIntegral_nonneg measurableSet_Icc fun t ht ↦ mul_nonneg
          (inv_nonneg.mpr (lt_of_lt_of_le ha ht.1).le)
          (integral_nonneg fun z ↦ mul_nonneg
            (groupActionCorr_nonneg hg₁ t z) (groupActionCorr_nonneg hg₂ t z)))),
      ENNReal.ofReal_mul (pow_nonneg hD.le d), h_lhs_expand, h_rhs_ofReal,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hpt_all :
        (∫⁻ t in Ioi (0 : ℝ), ∫⁻ z : E, ∫⁻ x : E, ∫⁻ y : E,
          ENNReal.ofReal (t⁻¹ * (t * ‖y - x‖) ^ d *
            (g₁ x * g₁ (t • x - z) * g₂ y * g₂ (t • y - z)))) ≤
        ∫⁻ t in Ioi (0 : ℝ), (Icc a b).indicator (fun t ↦
          ENNReal.ofReal (D ^ d) * ∫⁻ z : E,
            ENNReal.ofReal (t⁻¹ * (groupActionCorr g₁ t z * groupActionCorr g₂ t z))) t := by
      refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      by_cases ht_mem : t ∈ Icc a b
      · rw [indicator_of_mem ht_mem, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun z ↦ ?_
        rw [← h_core_eq t ht z, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun x ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun y ↦ ?_
        rw [← ENNReal.ofReal_mul (pow_nonneg hD.le d)]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hne : g₁ x * g₁ (t • x - z) * g₂ y * g₂ (t • y - z) = 0
        · simp [hne]
        · have hprod_nonneg : 0 ≤ g₁ x * g₁ (t • x - z) * g₂ y * g₂ (t • y - z) :=
            mul_nonneg (mul_nonneg (mul_nonneg (hg₁ _) (hg₁ _)) (hg₂ _)) (hg₂ _)
          obtain ⟨_, _, hd_high⟩ := hsupp_bound t ht z x y hne
          have hpow : (t * ‖y - x‖) ^ d ≤ D ^ d :=
            pow_le_pow_left₀ (mul_nonneg ht.le (norm_nonneg _)) hd_high d
          calc t⁻¹ * (t * ‖y - x‖) ^ d * (g₁ x * g₁ (t • x - z) * g₂ y * g₂ (t • y - z))
              ≤ t⁻¹ * D ^ d * (g₁ x * g₁ (t • x - z) * g₂ y * g₂ (t • y - z)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr ht.le)) hprod_nonneg
            _ = D ^ d * (t⁻¹ * (g₁ x * g₁ (t • x - z) * g₂ y * g₂ (t • y - z))) := by ring
      · rw [indicator_of_notMem ht_mem, nonpos_iff_eq_zero]
        have h0 : ∀ z x y : E,
            ENNReal.ofReal (t⁻¹ * (t * ‖y - x‖) ^ d *
              (g₁ x * g₁ (t • x - z) * g₂ y * g₂ (t • y - z))) = 0 := fun z x y ↦ by
          by_cases hne : g₁ x * g₁ (t • x - z) * g₂ y * g₂ (t • y - z) = 0
          · simp [hne]
          · exact absurd (hsupp_bound t ht z x y hne).1 ht_mem
        simp_rw [h0, lintegral_zero]
    refine hpt_all.trans_eq ?_
    rw [setLIntegral_indicator measurableSet_Icc, inter_eq_left.mpr hIcc_sub]

/-- **Liu's Hausdorff measure positivity criterion (`arXiv:2111.12327`, Theorem 2.1)**:
if `2 ≤ d`, `E₁, E₂` are positively separated compact sets carrying finite nonzero measures
`μ₁, μ₂`, and the spherical $L^2$ norms of the mollified radial pushforwards stay uniformly bounded
for small `ε > 0`, then `0 < μH[(d : ℝ) - 1] (EuclideanSpace.radialProj '' (E₁ ×ˢ E₂))`. -/
theorem liu_radialProj_hausdorffMeasure_pos (hd : 2 ≤ d)
    {E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hE₁ : IsCompact E₁) (hE₂ : IsCompact E₂)
    {δ R : ℝ} (hδ : 0 < δ) (hsep : ∀ x ∈ E₁, ∀ y ∈ E₂, δ ≤ dist x y)
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hμ₁_ne : μ₁ ≠ 0) (hμ₂_ne : μ₂ ≠ 0)
    (hμ₁_supp : μ₁ E₁ᶜ = 0) (hμ₂_supp : μ₂ E₂ᶜ = 0)
    (hμ₁_ball : μ₁ (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    (hμ₂_ball : μ₂ (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (hψ_cs : HasCompactSupport (ψ : _ → ℝ))
    (hψ_ball : ∀ u, 1 < ‖u‖ → ψ u = 0)
    (hψ₁ : ∫ u : EuclideanSpace ℝ (Fin d), ψ u = 1)
    {M : ℝ}
    (hM : ∀ {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (min 1 (δ / 4))),
      ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (mollifiedRadialPushforward
          (mollifiedSchwartz μ₁ hμ₁_ball ψ hψ_cs hε.1)
          (mollifiedSchwartz μ₂ hμ₂_ball ψ hψ_cs hε.1) ω) ^ 2 ∂volume.toSphere ≤ M) :
    0 < μH[(d : ℝ) - 1]
      ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        EuclideanSpace.radialProj p.1 p.2) '' (E₁ ×ˢ E₂)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hd1 : 1 ≤ d := by omega
  let K : Set E := (fun p : E × E ↦ EuclideanSpace.radialProj p.1 p.2) '' (E₁ ×ˢ E₂)
  have hE₁_ne : E₁.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h
    exact hμ₁_ne (by rwa [← Measure.measure_univ_eq_zero, ← compl_empty, ← h])
  have hE₂_ne : E₂.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h
    exact hμ₂_ne (by rwa [← Measure.measure_univ_eq_zero, ← compl_empty, ← h])
  have hK_ne : K.Nonempty :=
    let ⟨x₀, hx₀⟩ := hE₁_ne; let ⟨y₀, hy₀⟩ := hE₂_ne
    ⟨EuclideanSpace.radialProj x₀ y₀, ⟨(x₀, y₀), ⟨hx₀, hy₀⟩, rfl⟩⟩
  have hK_comp : IsCompact K := (hE₁.prod hE₂).image_of_continuousOn
    (lipschitzWith_radialProj_on_separated hδ hsep).continuousOn
  by_contra! hzero
  have hH0 : μH[(d : ℝ) - 1] K = 0 := le_antisymm hzero zero_le
  have hμ₁_pos : 0 < μ₁.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hμ₁_ne).ne' (measure_ne_top _ _)
  have hμ₂_pos : 0 < μ₂.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hμ₂_ne).ne' (measure_ne_top _ _)
  let P : ℝ := μ₁.real univ * μ₂.real univ
  have hP_pos : 0 < P := mul_pos hμ₁_pos hμ₂_pos
  let η : ℝ := P ^ 2 / (2 * max M 1)
  have hη_pos : 0 < η := div_pos (sq_pos_of_pos hP_pos) (by positivity)
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := exists_radius_toSphere_lt K hK_comp hK_ne hH0 hd1 hη_pos
  let U : Set (sphere (0 : E) 1) :=
    {ω : sphere (0 : E) 1 | Metric.infDist (ω : E) K < r₀}
  have hU_meas : MeasurableSet U :=
    (isOpen_lt (Metric.continuous_infDist_pt K |>.comp continuous_subtype_val)
      continuous_const).measurableSet
  let ε : ℝ := min (min 1 (δ / 4)) (δ * r₀ / 16)
  have hε_pos : 0 < ε := lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
  have hε_mem : ε ∈ Ioc (0 : ℝ) (min 1 (δ / 4)) := ⟨hε_pos, min_le_left _ _⟩
  have hε_delta : ε ≤ δ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_r0 : (8 / δ) * ε < r₀ := by
    have hle : ε ≤ δ * r₀ / 16 := min_le_right _ _
    calc (8 / δ) * ε ≤ (8 / δ) * (δ * r₀ / 16) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = r₀ / 2 := by field_simp; ring
      _ < r₀ := half_lt_self hr₀_pos
  let g₁ : 𝓢(E, ℝ) := mollifiedSchwartz μ₁ hμ₁_ball ψ hψ_cs hε_pos
  let g₂ : 𝓢(E, ℝ) := mollifiedSchwartz μ₂ hμ₂_ball ψ hψ_cs hε_pos
  have hg₁_eq : (⇑g₁ : E → ℝ) = mollifiedMeasureDensity μ₁ ψ ε :=
    funext fun x ↦ mollifiedSchwartz_apply μ₁ hμ₁_ball ψ hψ_cs hε_pos x
  have hg₂_eq : (⇑g₂ : E → ℝ) = mollifiedMeasureDensity μ₂ ψ ε :=
    funext fun y ↦ mollifiedSchwartz_apply μ₂ hμ₂_ball ψ hψ_cs hε_pos y
  have hg₁_supp : ∀ x : E, g₁ x ≠ 0 → ∃ x₀ ∈ E₁, ‖x - x₀‖ ≤ ε := fun x hx ↦
    mollifiedMeasureDensity_supp_dist μ₁ hμ₁_supp ψ hψ_ball hε_pos (by rwa [← hg₁_eq])
  have hg₂_supp : ∀ y : E, g₂ y ≠ 0 → ∃ y₀ ∈ E₂, ‖y - y₀‖ ≤ ε := fun y hy ↦
    mollifiedMeasureDensity_supp_dist μ₂ hμ₂_supp ψ hψ_ball hε_pos (by rwa [← hg₂_eq])
  have hν_zero : ∀ ω : sphere (0 : E) 1, ω ∉ U → mollifiedRadialPushforward g₁ g₂ ω = 0 := by
    intro ω hω
    rw [mollifiedRadialPushforward_def]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    change g₁ x * ∫ r in Ioi (0 : ℝ), g₂ (x + r • (ω : E)) * r ^ (d - 1) = (0 : ℝ)
    by_cases hx0 : g₁ x = 0
    · simp [hx0]
    · obtain ⟨x₀, hx₀E₁, hx₀_dist⟩ := hg₁_supp x hx0
      have h_inner0 : ∫ r in Ioi (0 : ℝ), g₂ (x + r • (ω : E)) * r ^ (d - 1) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun r (hr : 0 < r) ↦ ?_
        by_cases hy0 : g₂ (x + r • (ω : E)) = 0
        · simp [hy0]
        · exfalso
          obtain ⟨y₀, hy₀E₂, hy₀_dist⟩ := hg₂_supp (x + r • (ω : E)) hy0
          let y : E := x + r • (ω : E)
          have h0 : δ ≤ dist x₀ y₀ := hsep x₀ hx₀E₁ y₀ hy₀E₂
          have hy₀' : ‖y - y₀‖ ≤ ε := hy₀_dist
          have hsep_xy : δ / 2 ≤ ‖y - x‖ := by
            have htri : dist x₀ y₀ ≤ dist x₀ x + dist x y + dist y y₀ := dist_triangle4 x₀ x y y₀
            rw [dist_eq_norm x₀ x, norm_sub_rev x₀ x, dist_eq_norm x y,
              norm_sub_rev x y, dist_eq_norm y y₀] at htri
            linarith
          have hsep_0 : δ / 2 ≤ ‖y₀ - x₀‖ := by
            rw [dist_eq_norm, norm_sub_rev] at h0; linarith
          have hlip := norm_radialProj_sub_radialProj_le (half_pos hδ) hsep_xy hsep_0
          have hω_norm : ‖(ω : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
          have hrad_ω : EuclideanSpace.radialProj x y = (ω : E) := by
            have hsub : y - x = r • (ω : E) := add_sub_cancel_left x _
            have hnorm_sub : ‖y - x‖ = r := by
              rw [hsub, norm_smul, Real.norm_of_nonneg hr.le, hω_norm, mul_one]
            rw [EuclideanSpace.radialProj_def, hnorm_sub, hsub, smul_smul,
              inv_mul_cancel₀ hr.ne', one_smul]
          have hdist_K : dist (ω : E) (EuclideanSpace.radialProj x₀ y₀) < r₀ := by
            rw [dist_eq_norm, ← hrad_ω]
            calc ‖EuclideanSpace.radialProj x y - EuclideanSpace.radialProj x₀ y₀‖
                ≤ (2 / (δ / 2)) * (‖x - x₀‖ + ‖y - y₀‖) := hlip
              _ ≤ (4 / δ) * (ε + ε) := by
                  rw [show (2 / (δ / 2) : ℝ) = 4 / δ by ring]
                  exact mul_le_mul_of_nonneg_left (add_le_add hx₀_dist hy₀_dist) (by positivity)
              _ = (8 / δ) * ε := by ring
              _ < r₀ := hε_r0
          have hmemK : EuclideanSpace.radialProj x₀ y₀ ∈ K := ⟨(x₀, y₀), ⟨hx₀E₁, hy₀E₂⟩, rfl⟩
          exact hω ((Metric.infDist_le_dist_of_mem hmemK).trans_lt hdist_K)
      rw [h_inner0, mul_zero]
  have hint_all := integrable_mollifiedRadialPushforward hd1 g₁ g₂
  have hsq_all := integrable_mollifiedRadialPushforward_sq hd1 g₁ g₂
  have hP_eq : ∫ ω in U, mollifiedRadialPushforward g₁ g₂ ω ∂volume.toSphere = P := by
    have hsplit := integral_add_compl hU_meas hint_all
    have hcompl0 : ∫ ω in Uᶜ, mollifiedRadialPushforward g₁ g₂ ω ∂volume.toSphere = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ hν_zero ω hω
    rw [hcompl0, add_zero] at hsplit
    rw [hsplit, integral_toSphere_mollifiedRadialPushforward_eq hd1 g₁ g₂]
    have hg₁_int : ∫ x : E, g₁ x = μ₁.real univ := by
      rw [show (fun x : E ↦ g₁ x) = mollifiedMeasureDensity μ₁ ψ ε from hg₁_eq]
      exact integral_mollifiedMeasureDensity_eq μ₁ ψ hψ₁ hε_pos
    have hg₂_int : ∫ y : E, g₂ y = μ₂.real univ := by
      rw [show (fun y : E ↦ g₂ y) = mollifiedMeasureDensity μ₂ ψ ε from hg₂_eq]
      exact integral_mollifiedMeasureDensity_eq μ₂ ψ hψ₁ hε_pos
    rw [hg₁_int, hg₂_int]
  have hcs := cauchy_schwarz_restrict volume.toSphere U (measure_lt_top _ _)
    hsq_all.integrableOn hint_all.integrableOn
  rw [hP_eq] at hcs
  have hU_real : (volume : Measure E).toSphere.real U ≤ η := by
    rw [Measure.real, ← ENNReal.toReal_ofReal hη_pos.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hr₀_lt.le
  have h_l2_le : ∫ ω in U, (mollifiedRadialPushforward g₁ g₂ ω) ^ 2 ∂volume.toSphere ≤ max M 1 :=
    (setIntegral_le_integral hsq_all (ae_of_all _ fun _ ↦ sq_nonneg _)).trans
      ((hM hε_mem).trans (le_max_left M 1))
  have hcontra : P ^ 2 ≤ η * max M 1 :=
    hcs.trans (mul_le_mul hU_real h_l2_le
      (setIntegral_nonneg hU_meas fun _ _ ↦ sq_nonneg _) hη_pos.le)
  have hMpos : (0 : ℝ) < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hη_mul : η * max M 1 = P ^ 2 / 2 := by dsimp only [η]; field_simp [hMpos.ne']
  linarith [half_lt_self (sq_pos_of_pos hP_pos)]

end MainTheorems

end Papers.arxiv_2111_12327
