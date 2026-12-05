module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Guo, Duong H. Phong, Freid Tong,
   "Stability estimates for the complex Monge-Ampère and Hessian equations", arXiv:2106.03913,
   https://arxiv.org/abs/2106.03913, DOI: https://doi.org/10.1007/s00526-022-02344-y. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_03913.Defs

import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejHarmonic
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejIntegrability
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric

/-!
# Tian's $\alpha$-Invariant Exponential Integrability (`arXiv:2106.03913`, Section 3)

Unconditional proof under standard Lean axioms of Tian's $\alpha$-invariant exponential
integrability bound for normalized smooth Kähler potentials, both on a fixed compact connected
Kähler manifold $(M, \sigma)$ and uniformly across the degenerating family
$\omega_t = \chi + t\omega$ ($t \in (0, 1]$) via inclusion into $(\chi + \omega)$-potentials.

## Main declarations

* `Papers.arxiv_2106_03913.exists_alphaInvariant_exp_integral_bound`:
  uniform exponential integrability $\int_M e^{-\alpha_0 \varphi}\,d\mu_\sigma \le C$ for all
  $\varphi \in \mathcal{H}(M, \sigma)$ with $\sup_M \varphi = 0$.
* `Papers.arxiv_2106_03913.degeneratingForm_mem_kahlerPotentials_add`:
  inclusion $\mathcal{H}(M, \chi + t\omega) \subseteq \mathcal{H}(M, \chi + \omega)$ for
  $t \in (0, 1]$.
* `Papers.arxiv_2106_03913.exists_degeneratingForm_alphaInvariant_bound`:
  uniform exponential integrability $\int_M e^{-\alpha_0 \psi}\,d\mu_\omega \le C$ with
  $\alpha_0, C > 0$ independent of $t \in (0, 1]$ for all $\psi \in \mathcal{H}(M, \omega_t)$ with
  $\sup_M \psi = 0$.

## Source correspondence

* `main.tex` (`arXiv:2106.03913`): Section 3, lines 458–464.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Bundle Complex Filter MeasureTheory Metric Set TauCeti TauCeti.KolodziejHarmonic
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace Papers.arxiv_2106_03913

/-! ### Part 1: Factorial Growth Bound for 2D and $n$D Subharmonic $L^k$ Constants -/

section SubharmonicExponential

private lemma disc2DConst_nat_le {R : ℝ} (hR : 0 < R) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 1 ≤ C₂ ∧
      ∀ k : ℕ, 1 ≤ k → disc2DConst R (k : ℝ) ≤ C₁ * C₂ ^ k * (k.factorial : ℝ) := by
  have hlog : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have h2pi_gt1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  let C₁ : ℝ := Real.pi * R ^ 2 + 2 * Real.pi * (3 * R) ^ 2
  let M_base : ℝ := max 9 (2 * Real.pi / Real.log (7 / 6))
  let C₂ : ℝ := 2 * M_base
  have hC₁ : 0 < C₁ := by positivity
  have hM_ge9 : (9 : ℝ) ≤ M_base := le_max_left _ _
  have hC₂ : 1 ≤ C₂ := by dsimp only [C₂]; linarith
  refine ⟨C₁, C₂, hC₁, hC₂, fun k _ ↦ ?_⟩
  have hfac_ge1 : (1 : ℝ) ≤ (k.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos k)
  have hinv_le1 : (2 * Real.pi)⁻¹ ^ k ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h2pi_gt1)
  have h9_le : (9 : ℝ) ^ k ≤ M_base ^ k := pow_le_pow_left₀ (by norm_num) hM_ge9 k
  have hL_le : (2 * Real.pi / Real.log (7 / 6)) ^ k ≤ M_base ^ k :=
    pow_le_pow_left₀ (by positivity) (le_max_right _ _) k
  rw [disc2DConst_def, Nat.ceil_natCast, Real.rpow_natCast, Real.rpow_natCast,
    Real.rpow_natCast, Real.rpow_natCast]
  have ht1 : Real.pi * R ^ 2 * 9 ^ k ≤ Real.pi * R ^ 2 * (M_base ^ k * (k.factorial : ℝ)) := by
    calc Real.pi * R ^ 2 * 9 ^ k
        ≤ Real.pi * R ^ 2 * (M_base ^ k * 1) := by rw [mul_one]; gcongr
      _ ≤ Real.pi * R ^ 2 * (M_base ^ k * (k.factorial : ℝ)) := by gcongr
  have ht2 : (2 * Real.pi)⁻¹ ^ k * (2 * Real.pi * (3 * R) ^ 2 * (k.factorial : ℝ)) *
      (2 * Real.pi / Real.log (7 / 6)) ^ k ≤
      2 * Real.pi * (3 * R) ^ 2 * (M_base ^ k * (k.factorial : ℝ)) := by
    calc (2 * Real.pi)⁻¹ ^ k * (2 * Real.pi * (3 * R) ^ 2 * (k.factorial : ℝ)) *
          (2 * Real.pi / Real.log (7 / 6)) ^ k
        ≤ 1 * (2 * Real.pi * (3 * R) ^ 2 * (k.factorial : ℝ)) * M_base ^ k := by gcongr
      _ = 2 * Real.pi * (3 * R) ^ 2 * (M_base ^ k * (k.factorial : ℝ)) := by ring
  calc (2 : ℝ) ^ k * (Real.pi * R ^ 2 * 9 ^ k +
        (2 * Real.pi)⁻¹ ^ k * (2 * Real.pi * (3 * R) ^ 2 * (k.factorial : ℝ)) *
          (2 * Real.pi / Real.log (7 / 6)) ^ k)
      ≤ (2 : ℝ) ^ k * (Real.pi * R ^ 2 * (M_base ^ k * (k.factorial : ℝ)) +
          2 * Real.pi * (3 * R) ^ 2 * (M_base ^ k * (k.factorial : ℝ))) := by gcongr
    _ = C₁ * C₂ ^ k * (k.factorial : ℝ) := by
        dsimp only [C₁, C₂]; rw [mul_pow]; ring

private lemma rot_measurePreserving {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (θ : ℝ) :
    MeasurePreserving (fun z : E ↦ unitVec θ • z) μ μ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let L : E ≃ₗ[ℝ] E :=
    { toFun := fun z ↦ unitVec θ • z
      invFun := fun z ↦ unitVec (-θ) • z
      left_inv := fun z ↦ by dsimp only; rw [smul_smul, unitVec_neg_mul_unitVec, one_smul]
      right_inv := fun z ↦ by
        dsimp only; rw [smul_smul, mul_comm, unitVec_neg_mul_unitVec, one_smul]
      map_add' := fun x y ↦ smul_add _ x y
      map_smul' := fun r x ↦ by
        change unitVec θ • (r • x) = r • (unitVec θ • x)
        rw [smul_comm] }
  have hball : L ⁻¹' ball (0 : E) 1 = ball (0 : E) 1 := by
    ext z; simp [L, norm_smul, unitVec_norm]
  have hscale : ENNReal.ofReal |(L.symm : E →ₗ[ℝ] E).det| = 1 := by
    have h1 := μ.addHaar_preimage_linearEquiv L (ball (0 : E) 1)
    rw [hball] at h1
    have hpos : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 zero_lt_one).ne'
    have htop : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
    exact (ENNReal.mul_left_inj hpos htop).mp (by simpa using h1.symm)
  have hm : Measurable (fun z : E ↦ unitVec θ • z) :=
    (continuous_const.smul continuous_id).measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  have h2 := μ.addHaar_preimage_linearEquiv L s
  rw [hscale, one_mul] at h2
  exact h2

private lemma lintegral_neg_pow_ball_le_of_psh {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {R : ℝ} (hR : 0 < R) :
    ∃ B₁ B₂ : ℝ, 0 < B₁ ∧ 1 ≤ B₂ ∧
      ∀ (k : ℕ) {a : ℝ} {u : E → ℝ}, 1 ≤ k → 0 ≤ a →
        ContDiffOn ℝ 2 u (ball (0 : E) (2 * R)) →
        (∀ z ∈ ball (0 : E) (2 * R), u z ≤ 0) →
        (∀ z ∈ ball (0 : E) (2 * R), ∀ v : E, 0 ≤ (leviForm u z v v).re) →
        -a ≤ u 0 →
        (∫⁻ z in ball (0 : E) R, ENNReal.ofReal ((-u z) ^ k) ∂μ) ≤
          ENNReal.ofReal (B₁ * B₂ ^ k * (k.factorial : ℝ) * a ^ k) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hd2 : 2 ≤ Module.finrank ℝ E := by
    have hc : 0 < Module.finrank ℂ E := Module.finrank_pos
    have hr : Module.finrank ℝ E = 2 * Module.finrank ℂ E := by
      simpa [Complex.finrank_real_complex] using (Module.finrank_mul_finrank ℝ ℂ E).symm
    omega
  obtain ⟨C₁, C₂, hC₁, hC₂, hdisc⟩ := disc2DConst_nat_le hR
  let B₁ : ℝ := (2 * Real.pi)⁻¹ * R ^ (Module.finrank ℝ E - 2) * C₁ *
    ((μ.toSphere univ).toReal + 1)
  have hB₁ : 0 < B₁ := by positivity
  refine ⟨B₁, C₂, hB₁, hC₂, fun k {a u} hk1 ha hu hu_nonpos hu_psh hu0 ↦ ?_⟩
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have hu_rot_cont :
      ContinuousOn (fun p : ℝ × E ↦ ENNReal.ofReal ((-u (unitVec p.1 • p.2)) ^ k))
        (Ioo (-Real.pi) Real.pi ×ˢ ball (0 : E) R) := by
    refine ENNReal.continuous_ofReal.comp_continuousOn
      ((hu.continuousOn.neg.comp ((continuous_unitVec.comp continuous_fst).smul
        continuous_snd).continuousOn
        fun p hp ↦ ?_).pow k)
    rw [mem_ball_zero_iff]
    change ‖unitVec p.1 • p.2‖ < 2 * R
    rw [norm_smul, unitVec_norm, one_mul]
    linarith [mem_ball_zero_iff.mp hp.2]
  have hjoint : AEMeasurable (fun p : ℝ × E ↦ ENNReal.ofReal ((-u (unitVec p.1 • p.2)) ^ k))
      ((volume.restrict (Ioo (-Real.pi) Real.pi)).prod (μ.restrict (ball (0 : E) R))) := by
    rw [Measure.prod_restrict]
    exact hu_rot_cont.aemeasurable (measurableSet_Ioo.prod measurableSet_ball)
  let f : E → ℝ≥0∞ := fun z ↦
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal ((-u (unitVec θ • z)) ^ k)
  have hrot_avg : ENNReal.ofReal (2 * Real.pi) *
      (∫⁻ z in ball (0 : E) R, ENNReal.ofReal ((-u z) ^ k) ∂μ) = ∫⁻ z in ball (0 : E) R, f z ∂μ :=
        by
    have hconst : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
        (∫⁻ z in ball (0 : E) R, ENNReal.ofReal ((-u (unitVec θ • z)) ^ k) ∂μ) =
          ∫⁻ z in ball (0 : E) R, ENNReal.ofReal ((-u z) ^ k) ∂μ := fun θ _ ↦ by
      have hmp := rot_measurePreserving μ θ
      have hpre : (fun z : E ↦ unitVec θ • z) ⁻¹' ball (0 : E) R = ball (0 : E) R := by
        ext z; simp [norm_smul, unitVec_norm]
      have hme : MeasurableEmbedding (fun z : E ↦ unitVec θ • z) :=
        { injective := fun x y h ↦ by
            have := congrArg (unitVec (-θ) • ·) h
            simpa only [smul_smul, unitVec_neg_mul_unitVec, one_smul] using this
          measurable := (continuous_const.smul continuous_id).measurable
          measurableSet_image' := fun s hs ↦ by
            have heq : (fun z : E ↦ unitVec θ • z) '' s =
                (fun z : E ↦ unitVec (-θ) • z) ⁻¹' s := by
              ext z; constructor
              · rintro ⟨x, hx, rfl⟩; simpa only [mem_preimage, smul_smul,
                unitVec_neg_mul_unitVec, one_smul] using hx
              · intro hz; refine ⟨unitVec (-θ) • z, hz, ?_⟩
                dsimp only; rw [smul_smul, mul_comm, unitVec_neg_mul_unitVec, one_smul]
            rw [heq]; exact (continuous_const.smul continuous_id).measurable hs }
      have h1 := hmp.setLIntegral_comp_preimage_emb hme (fun z ↦
        ENNReal.ofReal ((-u z) ^ k)) (ball (0 : E) R)
      rwa [hpre] at h1
    calc ENNReal.ofReal (2 * Real.pi) * (∫⁻ z in ball (0 : E) R, ENNReal.ofReal ((-u z) ^ k) ∂μ)
        = ∫⁻ _ in Ioo (-Real.pi) Real.pi,
            (∫⁻ z in ball (0 : E) R, ENNReal.ofReal ((-u z) ^ k) ∂μ) := by
          rw [setLIntegral_const, Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring,
            mul_comm]
      _ = ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ∫⁻ z in ball (0 : E) R, ENNReal.ofReal ((-u (unitVec θ • z)) ^ k) ∂μ :=
          (setLIntegral_congr_fun measurableSet_Ioo hconst).symm
      _ = ∫⁻ z in ball (0 : E) R, f z ∂μ := lintegral_lintegral_swap hjoint
  have hf_meas : AEMeasurable f (μ.restrict (ball (0 : E) R)) := hjoint.lintegral_prod_left'
  have hind_meas : AEMeasurable ((ball (0 : E) R).indicator f) μ :=
    (aemeasurable_indicator_iff measurableSet_ball).mpr hf_meas
  have hpolar_E : (∫⁻ z in ball (0 : E) R, f z ∂μ) =
      ∫⁻ ξ : sphere (0 : E) 1,
        (∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f (r • ξ.1))
      ∂μ.toSphere := by
    have h0 : (∫⁻ z in ball (0 : E) R, f z ∂μ) =
        ∫⁻ z : ({(0 : E)}ᶜ : Set E), (ball (0 : E) R).indicator f z.1 ∂(μ.comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl
        ((ball (0 : E) R).indicator f),
        restrict_compl_singleton (μ := μ) (0 : E),
        lintegral_indicator measurableSet_ball]
    rw [h0]
    have hmp := μ.measurePreserving_homeomorphUnitSphereProd
    have hcomp := hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
      (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦
        (ball (0 : E) R).indicator f (p.2.1 • p.1.1))
    have hcongr : (fun z : ({(0 : E)}ᶜ : Set E) ↦
        (ball (0 : E) R).indicator f ((homeomorphUnitSphereProd E z).2.1 •
          (homeomorphUnitSphereProd E z).1.1)) =
        fun z : ({(0 : E)}ᶜ : Set E) ↦ (ball (0 : E) R).indicator f z.1 := by
      funext z; congr 1
      simp only [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe]
      exact smul_inv_smul₀ (norm_ne_zero_iff.mpr z.2) z.1
    rw [hcongr] at hcomp; rw [hcomp]
    have hprod_meas : AEMeasurable (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦
        (ball (0 : E) R).indicator f (p.2.1 • p.1.1))
        (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
      have hm1_r : AEMeasurable ((ball (0 : E) R).indicator f) (μ.restrict ({(0 : E)}ᶜ : Set E)) :=
        hind_meas.restrict
      have hm1 : AEMeasurable (fun z : ({(0 : E)}ᶜ : Set E) ↦ (ball (0 : E) R).indicator f z.1)
          (μ.comap Subtype.val) :=
        hm1_r.comp_quasiMeasurePreserving
          (measurePreserving_subtype_coe (measurableSet_singleton (0 :
            E)).compl).quasiMeasurePreserving
      rw [← hmp.map_eq]
      exact (MeasurableEmbedding.aemeasurable_map_iff (Homeomorph.measurableEmbedding _)).mpr
        (by simpa only [Function.comp_def, hcongr] using hm1)
    rw [lintegral_prod _ hprod_meas]
    refine lintegral_congr fun ξ ↦ ?_
    have hξ : ‖ξ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    have hm_pow : Measurable (fun r : Ioi (0 : ℝ) ↦
      ENNReal.ofReal (r.1 ^ (Module.finrank ℝ E - 1))) :=
      ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const _)
    rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm_pow
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    dsimp only [Pi.mul_apply]
    rw [lintegral_subtype_comap measurableSet_Ioi
      (fun r : ℝ ↦
        ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * (ball (0 : E) R).indicator f (r • ξ.1)),
      ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr0 : 0 < r
    · by_cases hrR : r < R
      · have hmem : r • ξ.1 ∈ ball (0 : E) R := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le, hξ, mul_one]; exact hrR
        rw [indicator_of_mem hr0, indicator_of_mem hmem,
          indicator_of_mem (show r ∈ Ioo 0 R from ⟨hr0, hrR⟩)]
      · have hnmem : r • ξ.1 ∉ ball (0 : E) R := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le, hξ, mul_one]; exact hrR
        rw [indicator_of_mem hr0, indicator_of_notMem hnmem, mul_zero,
          indicator_of_notMem (fun h : r ∈ Ioo 0 R ↦ hrR h.2)]
    · rw [indicator_of_notMem hr0, indicator_of_notMem (fun h : r ∈ Ioo 0 R ↦ hr0 h.1)]
  have hslice : ∀ ξ : sphere (0 : E) 1,
      (∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f (r • ξ.1)) ≤
        ENNReal.ofReal (R ^ (Module.finrank ℝ E - 2) * disc2DConst R (k : ℝ) * a ^ k) := by
    intro ξ
    have hξ : ‖ξ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    let w : ℂ → ℝ := fun t ↦ u (t • ξ.1)
    have hmap : MapsTo (fun t : ℂ ↦ t • ξ.1) (ball (0 : ℂ) (2 * R)) (ball (0 : E) (2 * R)) :=
      fun t ht ↦ by
      rw [mem_ball_zero_iff] at ht ⊢; rw [norm_smul, hξ, mul_one]; exact ht
    have hw_c2 : ContDiffOn ℝ 2 w (ball (0 : ℂ) (2 * R)) :=
      hu.comp ((contDiff_id.smul contDiff_const).contDiffOn) hmap
    have hw_sub : ∀ t ∈ ball (0 : ℂ) (2 * R), 0 ≤ lap2D w t := fun t ht ↦ by
      have hlevi := leviForm_comp_apply (f := u) (g := ((ContinuousLinearMap.id ℂ ℂ).smulRight ξ.1))
        (hu.contDiffAt (isOpen_ball.mem_nhds (hmap ht)))
        ((ContinuousLinearMap.id ℂ ℂ).smulRight ξ.1).contDiff.contDiffAt (1 : ℂ) (1 : ℂ)
      rw [ContinuousLinearMap.fderiv] at hlevi
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        one_smul] at hlevi
      change 0 ≤ 4 * (leviForm (u ∘ ((ContinuousLinearMap.id ℂ ℂ).smulRight ξ.1)) t 1 1).re
      rw [hlevi]
      exact mul_nonneg (by norm_num) (hu_psh _ (hmap ht) ξ.1)
    have hw_disc := lintegral_neg_rpow_disc_le hR hk_ge1 ha hw_c2
      (fun t ht ↦ hu_nonpos _ (hmap ht)) hw_sub (by simpa [w] using hu0)
    simp_rw [Real.rpow_natCast] at hw_disc
    have hmeas_w : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal ((-w (p.1 • unitVec p.2)) ^ k))
        ((volume.restrict (Ioo (0 : ℝ) R)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict]
      exact (ENNReal.continuous_ofReal.comp_continuousOn
        ((hw_c2.continuousOn.neg.comp continuous_polar_prod.continuousOn fun p hp ↦ by
          rw [mem_ball_zero_iff, norm_smul_unitVec hp.1.1.le]
          linarith [hp.1.2]).pow k)).aemeasurable
        (measurableSet_Ioo.prod measurableSet_Ioo)
    calc (∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f (r • ξ.1))
        ≤ ∫⁻ r in Ioo (0 : ℝ) R,
            ENNReal.ofReal (R ^ (Module.finrank ℝ E - 2)) *
              (∫⁻ θ in Ioo (-Real.pi) Real.pi,
                ENNReal.ofReal r * ENNReal.ofReal ((-w (r • unitVec θ)) ^ k)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_mono' measurableSet_Ioo fun θ _ ↦ ?_
          have hsmul : unitVec θ • (r • ξ.1) = (r • unitVec θ) • ξ.1 := by
            rw [smul_comm, smul_assoc]
          rw [show w (r • unitVec θ) = u (unitVec θ • (r • ξ.1)) by simp [w, hsmul],
            ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hR.le _)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have hexp : Module.finrank ℝ E - 1 = (Module.finrank ℝ E - 2) + 1 := by omega
          rw [hexp, pow_succ]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1.le hr.2.le _) hr.1.le
      _ = ENNReal.ofReal (R ^ (Module.finrank ℝ E - 2)) *
            ∫⁻ t in ball (0 : ℂ) R, ENNReal.ofReal ((-w t) ^ k) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_ball_eq_polar hmeas_w]
      _ ≤ ENNReal.ofReal (R ^ (Module.finrank ℝ E - 2)) *
            ENNReal.ofReal (disc2DConst R (k : ℝ) * a ^ k) := by gcongr
      _ = ENNReal.ofReal (R ^ (Module.finrank ℝ E - 2) * disc2DConst R (k : ℝ) * a ^ k) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg hR.le _)]; congr 1; ring
  have hsph_lt_top : μ.toSphere univ ≠ ⊤ := measure_ne_top _ _
  have hmul : ENNReal.ofReal (2 * Real.pi) *
      (∫⁻ z in ball (0 : E) R, ENNReal.ofReal ((-u z) ^ k) ∂μ) ≤
      ENNReal.ofReal (2 * Real.pi) *
        ENNReal.ofReal (B₁ * C₂ ^ k * (k.factorial : ℝ) * a ^ k) := by
    rw [hrot_avg, hpolar_E]
    calc (∫⁻ ξ : sphere (0 : E) 1,
            (∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f (r • ξ.1))
          ∂μ.toSphere)
        ≤ ∫⁻ _ : sphere (0 : E) 1,
            ENNReal.ofReal (R ^ (Module.finrank ℝ E - 2) * disc2DConst R (k : ℝ) * a ^ k)
          ∂μ.toSphere := lintegral_mono hslice
      _ = ENNReal.ofReal (R ^ (Module.finrank ℝ E - 2) * disc2DConst R (k : ℝ) * a ^ k) *
            μ.toSphere univ := by rw [lintegral_const]
      _ ≤ ENNReal.ofReal (2 * Real.pi) *
            ENNReal.ofReal (B₁ * C₂ ^ k * (k.factorial : ℝ) * a ^ k) := by
          rw [← ENNReal.ofReal_toReal hsph_lt_top,
            ← ENNReal.ofReal_mul (by
              have := (disc2DConst_pos (Q := (k : ℝ)) hR).le; positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hd_k := hdisc k hk1
          have hsph_le : (μ.toSphere univ).toReal ≤ (μ.toSphere univ).toReal + 1 := by linarith
          calc R ^ (Module.finrank ℝ E - 2) * disc2DConst R (k : ℝ) * a ^ k *
                (μ.toSphere univ).toReal
              ≤ R ^ (Module.finrank ℝ E - 2) * (C₁ * C₂ ^ k * (k.factorial : ℝ)) * a ^ k *
                  ((μ.toSphere univ).toReal + 1) := by
                have := (disc2DConst_pos (Q := (k : ℝ)) hR).le
                gcongr
            _ = 2 * Real.pi * (B₁ * C₂ ^ k * (k.factorial : ℝ) * a ^ k) := by
                dsimp only [B₁]; field_simp
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top).mp hmul

private lemma exists_psh_quad_barrier (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] :
    ∃ (ψ : E → ℝ) (c : ℝ), 0 < c ∧ ContDiff ℝ 2 ψ ∧ (∀ z, 0 ≤ ψ z) ∧
      ∀ z v : E, c * ‖v‖ ^ 2 ≤ (leviForm ψ z v v).re := by
  let e : E ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin (Module.finrank ℂ E)) ℂ).symm.toContinuousLinearEquiv
  let eL : E →L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) := e.toContinuousLinearMap
  let C := max ‖(e.symm : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) →L[ℂ] E)‖ 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨fun z ↦ ‖eL z‖ ^ 2, C⁻¹ ^ 2, by positivity, ?_, fun z ↦ sq_nonneg _, fun z v ↦ ?_⟩
  · exact ((contDiff_norm_sq ℝ).comp
      (eL.contDiff.restrict_scalars ℝ)).of_le (by exact_mod_cast le_top)
  · have hlevi := leviForm_comp_apply (f := fun w : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) ↦
        ‖w‖ ^ 2)
      (g := eL) (b := z) ((contDiff_norm_sq ℝ).of_le (by exact_mod_cast le_top)).contDiffAt
      eL.contDiff.contDiffAt v v
    rw [ContinuousLinearMap.fderiv, leviForm_norm_sq] at hlevi
    change C⁻¹ ^ 2 * ‖v‖ ^ 2 ≤ (leviForm ((fun w ↦ ‖w‖ ^ 2) ∘ eL) z v v).re
    rw [hlevi]
    simp only [innerₛₗ_apply_apply, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    have hv_le : ‖v‖ ≤ C * ‖eL v‖ := by
      calc ‖v‖ = ‖(e.symm : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) →L[ℂ] E) (eL v)‖ := by
            simp [eL]
        _ ≤ ‖(e.symm : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) →L[ℂ] E)‖ * ‖eL v‖ :=
            (e.symm : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) →L[ℂ] E).le_opNorm (eL v)
        _ ≤ C * ‖eL v‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hsq := sq_le_sq' (by nlinarith [norm_nonneg v, norm_nonneg (eL v)]) hv_le
    rw [mul_pow] at hsq
    calc C⁻¹ ^ 2 * ‖v‖ ^ 2 ≤ C⁻¹ ^ 2 * (C ^ 2 * ‖eL v‖ ^ 2) := by gcongr
      _ = ‖eL v‖ ^ 2 := by field_simp

end SubharmonicExponential

/-! ### Part 2: Tian's $\alpha$-Invariant on $(M, \sigma)$ and Degenerating $(M, \chi + t\omega)$ -/

section AlphaInvariantBounds

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

omit [T2Space M] in
/-- **Tian's $\alpha$-invariant exponential integrability**: on any compact connected Hausdorff
Kähler manifold `(M, σ)`, there exist `α₀ > 0` and `C > 0` depending only on `(M, σ)` such that
`∫ x, Real.exp (-α₀ * φ x) ∂hσ.kahlerVolMeasure ≤ C` for every smooth Kähler potential
`φ ∈ σ.kahlerPotentials` normalized by `sSup (Set.range φ) = 0`. -/
theorem exists_alphaInvariant_exp_integral_bound [ConnectedSpace M] [Nonempty M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    ∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧
      ∀ φ ∈ σ.kahlerPotentials, sSup (Set.range φ) = 0 →
        ∫ x, Real.exp (-α₀ * φ x) ∂hσ.kahlerVolMeasure ≤ C := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : IsFiniteMeasure hσ.kahlerVolMeasure := hσ.isFiniteMeasure_kahlerVolMeasure
  let _ : Measure.IsOpenPosMeasure hσ.kahlerVolMeasure := hσ.isOpenPosMeasure_kahlerVolMeasure
  let _ : Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContinuousRiemannianBundle
      hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric
  have hmeas_eq : hσ.kahlerVolMeasure = riemannianVolume 𝓘(ℝ, E) M :=
    (WithMetric.measurePreserving_ofWithMetric hσ.toContMDiffRiemannianMetric).map_eq
  by_cases hnt : Nontrivial E
  swap
  · have hsubE : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    let V : ℝ := (hσ.kahlerVolMeasure Set.univ).toReal
    refine ⟨1, V + 1, zero_lt_one, by positivity, fun φ _ hsup ↦ ?_⟩
    obtain ⟨x₀⟩ := ‹Nonempty M›
    have hopen_pt : IsOpen ({x₀} : Set M) := by
      have hsrc : (chartAt E x₀).source = {x₀} := by
        ext x; constructor
        · intro hx
          exact (chartAt E x₀).injOn hx (mem_chart_source E x₀) (Subsingleton.elim _ _)
        · rintro rfl; exact mem_chart_source E _
      rw [← hsrc]; exact (chartAt E x₀).open_source
    have hall : ∀ x : M, x = x₀ := fun x ↦ by
      have hcl : IsClosed ({x₀} : Set M) := by
        rw [← isOpen_compl_iff]
        refine isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_
        have hsrcy : (chartAt E y).source = {y} := by
          ext z; constructor
          · intro hz
            exact (chartAt E y).injOn hz (mem_chart_source E y) (Subsingleton.elim _ _)
          · rintro rfl; exact mem_chart_source E _
        exact Filter.mem_of_superset
          (hsrcy ▸ (chartAt E y).open_source.mem_nhds (mem_chart_source E y))
          (singleton_subset_iff.mpr hy)
      exact mem_singleton_iff.mp ((IsClopen.eq_univ ⟨hcl, hopen_pt⟩ (singleton_nonempty x₀)).symm ▸
        mem_univ x)
    have hφ0 : ∀ x : M, φ x = 0 := fun x ↦ by
      have hconst : Set.range φ = {φ x₀} := by
        ext y; simp only [mem_range, mem_singleton_iff]
        exact ⟨fun ⟨z, hz⟩ ↦ by rw [← hz, hall z], fun hy ↦ ⟨x₀, hy.symm⟩⟩
      rw [hall x, ← csSup_singleton (φ x₀), ← hconst, hsup]
    simp [hφ0, V, Measure.real]
  let _ : Nontrivial E := hnt
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let μE : Measure E := (Module.finBasis ℝ E).addHaar
  obtain ⟨C_L1, hC_L1_nn, hL1_bound⟩ :=
    hσ.exists_integral_neg_rpow_le_of_mem_kahlerPotentials_sSup le_rfl
  obtain ⟨ψ, cψ, hcψ, hψ_c2, hψ_nonneg, hψ_levi⟩ := exists_psh_quad_barrier E
  have hrad : ∀ p : M, ∃ r : ℝ, 0 < r ∧
      closedBall (extChartAt 𝓘(ℂ, E) p p) (3 * r) ⊆ (extChartAt 𝓘(ℂ, E) p).target := fun p ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) p)
      (extChartAt 𝓘(ℂ, E) p p) (mem_extChartAt_target p)
    exact ⟨ε / 4, by positivity, (closedBall_subset_ball (by linarith)).trans hball⟩
  let r₀ : M → ℝ := fun p ↦ (hrad p).choose
  have hr₀_pos : ∀ p : M, 0 < r₀ p := fun p ↦ (hrad p).choose_spec.1
  have hr₀_sub : ∀ p : M, closedBall (extChartAt 𝓘(ℂ, E) p p) (3 * r₀ p) ⊆
      (extChartAt 𝓘(ℂ, E) p).target := fun p ↦ (hrad p).choose_spec.2
  let V₀ : M → Set M := fun p ↦
    (extChartAt 𝓘(ℂ, E) p).source ∩
      extChartAt 𝓘(ℂ, E) p ⁻¹' ball (extChartAt 𝓘(ℂ, E) p p) (r₀ p / 2)
  have hV₀_open : ∀ p : M, IsOpen (V₀ p) := fun p ↦
    isOpen_extChartAt_preimage' (I := 𝓘(ℂ, E)) p isOpen_ball
  have hV₀_mem : ∀ p : M, p ∈ V₀ p := fun p ↦
    ⟨mem_extChartAt_source p, by simpa using half_pos (hr₀_pos p)⟩
  obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover V₀ hV₀_open
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hV₀_mem x⟩)
  let m := t.card
  let eFin : Fin m ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let p : Fin m → M := fun i ↦ (eFin i).1
  let r : Fin m → ℝ := fun i ↦ r₀ (p i)
  let V : Fin m → Set M := fun i ↦ V₀ (p i)
  have hcover : (⋃ i : Fin m, V i) = univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨q, hqt, hxq⟩ := mem_iUnion₂.mp (ht_cover (mem_univ x))
    exact ⟨eFin.symm ⟨q, hqt⟩, by simpa [V, p] using hxq⟩
  have hchart_data : ∀ i : Fin m, ∃ (A B D B₁ B₂ : ℝ),
      0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ D ∧ 0 < B₁ ∧ 1 ≤ B₂ ∧
      (∀ z ∈ closedBall (extChartAt 𝓘(ℂ, E) (p i) (p i)) (3 * r i),
        A * ψ z ≤ B ∧
        ∀ v : E, RoughForm.inChartAt σ.1 (p i) z ![v, Complex.I • v] ≤
          2 * (A * (leviForm ψ z v v).re)) ∧
      (∀ y ∈ ball (extChartAt 𝓘(ℂ, E) (p i) (p i)) (r i / 2),
        chartVolumeDensity (I := 𝓘(ℝ, E)) (p i) ((extChartAt 𝓘(ℝ, E) (p i)).symm y) ≤ D) ∧
      (∀ (k : ℕ) {a : ℝ} {u : E → ℝ}, 1 ≤ k → 0 ≤ a →
        ContDiffOn ℝ 2 u (ball (0 : E) (2 * r i)) →
        (∀ z ∈ ball (0 : E) (2 * r i), u z ≤ 0) →
        (∀ z ∈ ball (0 : E) (2 * r i), ∀ v : E, 0 ≤ (leviForm u z v v).re) →
        -a ≤ u 0 →
        (∫⁻ z in ball (0 : E) (r i), ENNReal.ofReal ((-u z) ^ k) ∂μE) ≤
          ENNReal.ofReal (B₁ * B₂ ^ k * (k.factorial : ℝ) * a ^ k)) := by
    intro i
    have _ : IsManifold 𝓘(ℝ, E) ((∞ : WithTop ℕ∞) + 1) M := by
      rw [show (∞ : WithTop ℕ∞) + 1 = (∞ : WithTop ℕ∞) by simp]; infer_instance
    have hopenR : IsOpen (extChartAt 𝓘(ℝ, E) (p i)).target := isOpen_extChartAt_target (p i)
    have hcb3 : closedBall (extChartAt 𝓘(ℂ, E) (p i) (p i)) (3 * r i) ⊆
        (extChartAt 𝓘(ℝ, E) (p i)).target := hr₀_sub (p i)
    have hσ_cont : ContinuousOn (RoughForm.inChartAt σ.1 (p i))
        (closedBall (extChartAt 𝓘(ℂ, E) (p i) (p i)) (3 * r i)) := by
      have hsm := σ.isSmoothForm.contDiffOn_inChartAt_interior_target (p i)
      rw [hopenR.interior_eq] at hsm
      exact hsm.continuousOn.mono hcb3
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hσ_cont
    let M₁ := max M₀ 0
    have hM₁ : 0 ≤ M₁ := le_max_right _ _
    let A := M₁ / (2 * cψ)
    have hA : 0 ≤ A := by positivity
    obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (continuous_const.mul hψ_c2.continuous).continuousOn
    let B := max B₀ 0
    have hB : 0 ≤ B := le_max_right _ _
    have hcb_half : closedBall (extChartAt 𝓘(ℂ, E) (p i) (p i)) (r i / 2) ⊆
        (extChartAt 𝓘(ℝ, E) (p i)).target :=
      (closedBall_subset_closedBall (by linarith [hr₀_pos (p i)])).trans hcb3
    have hdens_cont : ContinuousOn
        (fun y ↦ chartVolumeDensity (I := 𝓘(ℝ, E)) (p i) ((extChartAt 𝓘(ℝ, E) (p i)).symm y))
        (closedBall (extChartAt 𝓘(ℂ, E) (p i) (p i)) (r i / 2)) := by
      let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
        Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
      have hcd : ContinuousOn (chartVolumeDensity (I := 𝓘(ℝ, E)) (p i)) (chartAt E (p i)).source :=
        (contMDiffOn_chartVolumeDensity (I := 𝓘(ℝ, E)) (n := (∞ : ℕ∞ω)) (p i)).continuousOn
      refine hcd.comp ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) (p i)).mono hcb_half)
        fun y hy ↦ ?_
      rw [← extChartAt_source (I := 𝓘(ℝ, E))]
      exact (extChartAt 𝓘(ℝ, E) (p i)).map_target (hcb_half hy)
    obtain ⟨D₀, hD₀⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hdens_cont
    obtain ⟨B₁, B₂, hB₁, hB₂, hball_k⟩ := lintegral_neg_pow_ball_le_of_psh μE (hr₀_pos (p i))
    refine ⟨A, B, max D₀ 0, B₁, B₂, hA, hB, le_max_right _ _, hB₁, hB₂,
      fun z hz ↦ ⟨?_, fun v ↦ ?_⟩, fun y hy ↦ ?_, hball_k⟩
    · exact (le_abs_self _).trans ((hB₀ z hz).trans (le_max_left _ _))
    · have hnorm_le : RoughForm.inChartAt σ.1 (p i) z ![v, Complex.I • v] ≤ M₁ * ‖v‖ ^ 2 := by
        calc RoughForm.inChartAt σ.1 (p i) z ![v, Complex.I • v]
            ≤ ‖RoughForm.inChartAt σ.1 (p i) z ![v, Complex.I • v]‖ := le_abs_self _
          _ ≤ ‖RoughForm.inChartAt σ.1 (p i) z‖ *
                ∏ k : Fin 2, ‖(![v, Complex.I • v] : Fin 2 → E) k‖ :=
              ContinuousAlternatingMap.le_opNorm _ _
          _ ≤ M₁ * (‖v‖ * ‖Complex.I • v‖) := by
              rw [Fin.prod_univ_two]; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
              exact mul_le_mul_of_nonneg_right ((hM₀ z hz).trans (le_max_left _ _)) (by positivity)
          _ = M₁ * ‖v‖ ^ 2 := by rw [norm_smul, Complex.norm_I, one_mul, sq]
      calc RoughForm.inChartAt σ.1 (p i) z ![v, Complex.I • v]
          ≤ M₁ * ‖v‖ ^ 2 := hnorm_le
        _ = 2 * A * (cψ * ‖v‖ ^ 2) := by dsimp only [A]; field_simp
        _ ≤ 2 * A * (leviForm ψ z v v).re := mul_le_mul_of_nonneg_left (hψ_levi z v) (by positivity)
        _ = 2 * (A * (leviForm ψ z v v).re) := by ring
    · exact (le_abs_self _).trans ((hD₀ y (ball_subset_closedBall hy)).trans (le_max_left _ _))
  let A_c : Fin m → ℝ := fun i ↦ (hchart_data i).choose
  let B_c : Fin m → ℝ := fun i ↦ (hchart_data i).choose_spec.choose
  let D_c : Fin m → ℝ := fun i ↦ (hchart_data i).choose_spec.choose_spec.choose
  let B₁_c : Fin m → ℝ := fun i ↦ (hchart_data i).choose_spec.choose_spec.choose_spec.choose
  let B₂_c : Fin m → ℝ := fun i ↦
    (hchart_data i).choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hA_nn : ∀ i, 0 ≤ A_c i := fun i ↦
    (hchart_data i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hB_nn : ∀ i, 0 ≤ B_c i := fun i ↦
    (hchart_data i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hD_nn : ∀ i, 0 ≤ D_c i := fun i ↦
    (hchart_data i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  have hB₁_pos : ∀ i, 0 < B₁_c i := fun i ↦
    (hchart_data i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
  have hB₂_ge1 : ∀ i, 1 ≤ B₂_c i := fun i ↦
    (hchart_data i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1
  have hAB : ∀ i, ∀ z ∈ closedBall (extChartAt 𝓘(ℂ, E) (p i) (p i)) (3 * r i),
      A_c i * ψ z ≤ B_c i ∧
      ∀ v : E, RoughForm.inChartAt σ.1 (p i) z ![v, Complex.I • v] ≤
        2 * (A_c i * (leviForm ψ z v v).re) := fun i ↦
    (hchart_data i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
  have hD : ∀ i, ∀ y ∈ ball (extChartAt 𝓘(ℂ, E) (p i) (p i)) (r i / 2),
      chartVolumeDensity (I := 𝓘(ℝ, E)) (p i) ((extChartAt 𝓘(ℝ, E) (p i)).symm y) ≤ D_c i :=
    fun i ↦
      (hchart_data i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
  have hball_k : ∀ i (k : ℕ) {a : ℝ} {u : E → ℝ}, 1 ≤ k → 0 ≤ a →
      ContDiffOn ℝ 2 u (ball (0 : E) (2 * r i)) →
      (∀ z ∈ ball (0 : E) (2 * r i), u z ≤ 0) →
      (∀ z ∈ ball (0 : E) (2 * r i), ∀ v : E, 0 ≤ (leviForm u z v v).re) →
      -a ≤ u 0 →
      (∫⁻ z in ball (0 : E) (r i), ENNReal.ofReal ((-u z) ^ k) ∂μE) ≤
        ENNReal.ofReal (B₁_c i * B₂_c i ^ k * (k.factorial : ℝ) * a ^ k) := fun i ↦
    (hchart_data i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2
  have hVi_pos : ∀ i : Fin m, 0 < (hσ.kahlerVolMeasure (V i)).toReal := fun i ↦
    ENNReal.toReal_pos
      ((hV₀_open (p i)).measure_pos hσ.kahlerVolMeasure ⟨p i, hV₀_mem (p i)⟩).ne'
      (measure_ne_top _ _)
  let a_c : Fin m → ℝ := fun i ↦ C_L1 / (hσ.kahlerVolMeasure (V i)).toReal + B_c i
  have ha_nn : ∀ i, 0 ≤ a_c i := fun i ↦ add_nonneg (div_nonneg hC_L1_nn (hVi_pos i).le) (hB_nn i)
  let M₀ : ℝ := (∑ i : Fin m, D_c i * B₁_c i) + (hσ.kahlerVolMeasure Set.univ).toReal + 1
  let M_base : ℝ := Finset.univ.fold max 1 (fun i : Fin m ↦ B₂_c i * (a_c i + 1))
  have hM₀_pos : 0 < M₀ := by
    have : 0 ≤ ∑ i : Fin m, D_c i * B₁_c i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hD_nn i) (hB₁_pos i).le
    positivity
  have hM_ge1 : 1 ≤ M_base :=
    (Finset.le_fold_max (b := (1 : ℝ)) (s := Finset.univ)
      (f := fun i : Fin m ↦ B₂_c i * (a_c i + 1)) (c := 1)).mpr (Or.inl le_rfl)
  have hMi_le : ∀ i : Fin m, B₂_c i * a_c i ≤ M_base := fun i ↦ by
    have h1 : B₂_c i * (a_c i + 1) ≤ M_base :=
      (Finset.le_fold_max (b := (1 : ℝ)) (s := Finset.univ)
        (f := fun i : Fin m ↦ B₂_c i * (a_c i + 1)) (c := B₂_c i * (a_c i + 1))).mpr
        (Or.inr ⟨i, Finset.mem_univ _, le_rfl⟩)
    nlinarith [hB₂_ge1 i, ha_nn i]
  let α₀ : ℝ := (2 * M_base)⁻¹
  have hα₀_pos : 0 < α₀ := by positivity
  refine ⟨α₀, 2 * M₀, hα₀_pos, by positivity, fun φ hφ hsup ↦ ?_⟩
  have hbdd : BddAbove (Set.range φ) := by
    rw [← Set.image_univ]; exact (isCompact_univ.image φ.contMDiff.continuous).bddAbove
  have hφ_le : ∀ x : M, φ x ≤ 0 := fun x ↦ hsup ▸ le_csSup hbdd ⟨x, rfl⟩
  have hL1 : ∫ x, (-φ x) ∂hσ.kahlerVolMeasure ≤ C_L1 := by
    have h1 := hL1_bound φ hφ hsup
    simp only [Real.rpow_one] at h1
    exact h1
  have hexists_pt : ∀ i : Fin m, ∃ x ∈ V i, -φ x + B_c i ≤ a_c i := fun i ↦ by
    suffices h : ∃ x ∈ V i, -φ x ≤ C_L1 / (hσ.kahlerVolMeasure (V i)).toReal by
      obtain ⟨x, hx, hle⟩ := h; exact ⟨x, hx, by dsimp only [a_c]; linarith⟩
    by_contra hno; push Not at hno
    let c₀ := C_L1 / (hσ.kahlerVolMeasure (V i)).toReal
    have hint_φ : Integrable (fun x ↦ -φ x) hσ.kahlerVolMeasure :=
      φ.contMDiff.continuous.neg.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hp_mem : p i ∈ V i := hV₀_mem (p i)
    have hlt_p : c₀ < -φ (p i) := hno (p i) hp_mem
    let ε := (-φ (p i) - c₀) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    have hcont_p : ContinuousAt (fun x ↦ -φ x) (p i) :=
      φ.contMDiff.continuous.neg.continuousAt
    obtain ⟨U_δ, ⟨hp_Uδ, hU_δ_open⟩, hU_δ_sub⟩ :=
      (nhds_basis_opens (p i)).mem_iff.mp (hcont_p (Metric.ball_mem_nhds (-φ (p i)) hε_pos))
    let U_p := V i ∩ U_δ
    have hUp_open : IsOpen U_p := (hV₀_open (p i)).inter hU_δ_open
    have hUp_sub : U_p ⊆ V i := Set.inter_subset_left
    have hUp_mem : p i ∈ U_p := ⟨hp_mem, hp_Uδ⟩
    have hUp_pos : 0 < (hσ.kahlerVolMeasure U_p).toReal :=
      ENNReal.toReal_pos (hUp_open.measure_pos hσ.kahlerVolMeasure ⟨p i, hUp_mem⟩).ne'
        (measure_ne_top _ _)
    have hsplit_int :
        (∫ x in V i, (-φ x) ∂hσ.kahlerVolMeasure) =
          (∫ x in U_p, (-φ x) ∂hσ.kahlerVolMeasure) +
            ∫ x in V i \ U_p, (-φ x) ∂hσ.kahlerVolMeasure := by
      rw [← setIntegral_union disjoint_sdiff_self_right
        ((hV₀_open (p i)).measurableSet.diff hUp_open.measurableSet)
        hint_φ.integrableOn hint_φ.integrableOn, Set.union_sdiff_cancel hUp_sub]
    have hInt1 : (c₀ + ε) * (hσ.kahlerVolMeasure U_p).toReal ≤
        ∫ x in U_p, (-φ x) ∂hσ.kahlerVolMeasure := by
      have h1 := setIntegral_mono_on
        (integrable_const (c₀ + ε)).integrableOn
        hint_φ.integrableOn hUp_open.measurableSet fun x hx ↦ by
          have hd : -φ x ∈ Metric.ball (-φ (p i)) ε := hU_δ_sub hx.2
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hd
          have hε2 : 2 * ε = -φ (p i) - c₀ := by dsimp only [ε]; ring
          linarith [hd.1, hε2]
      rwa [integral_const, Measure.real, smul_eq_mul, mul_comm,
        Measure.restrict_apply_univ] at h1
    have hInt2 : c₀ * (hσ.kahlerVolMeasure (V i \ U_p)).toReal ≤
        ∫ x in V i \ U_p, (-φ x) ∂hσ.kahlerVolMeasure := by
      have h2 := setIntegral_mono_on
        (integrable_const c₀).integrableOn
        hint_φ.integrableOn ((hV₀_open (p i)).measurableSet.diff hUp_open.measurableSet)
        fun x hx ↦ (hno x hx.1).le
      rwa [integral_const, Measure.real, smul_eq_mul, mul_comm,
        Measure.restrict_apply_univ] at h2
    have hmeas_add :
        (hσ.kahlerVolMeasure (V i)).toReal =
          (hσ.kahlerVolMeasure U_p).toReal + (hσ.kahlerVolMeasure (V i \ U_p)).toReal := by
      have hu := measure_union (μ := hσ.kahlerVolMeasure) disjoint_sdiff_self_right
        ((hV₀_open (p i)).measurableSet.diff hUp_open.measurableSet)
      rw [Set.union_sdiff_cancel hUp_sub] at hu
      rw [hu, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have hc₀_mul : c₀ * (hσ.kahlerVolMeasure (V i)).toReal = C_L1 := by
      dsimp only [c₀]; exact div_mul_cancel₀ _ (hVi_pos i).ne'
    rw [hmeas_add, mul_add] at hc₀_mul
    have hVi_le : ∫ x in V i, (-φ x) ∂hσ.kahlerVolMeasure ≤ C_L1 :=
      (setIntegral_le_integral hint_φ (ae_of_all _ fun x ↦ neg_nonneg.mpr (hφ_le x))).trans hL1
    have hpos : 0 < ε * (hσ.kahlerVolMeasure U_p).toReal := mul_pos hε_pos hUp_pos
    linarith [show (c₀ + ε) * (hσ.kahlerVolMeasure U_p).toReal +
        c₀ * (hσ.kahlerVolMeasure (V i \ U_p)).toReal =
        (c₀ * (hσ.kahlerVolMeasure U_p).toReal + c₀ * (hσ.kahlerVolMeasure (V i \ U_p)).toReal) +
          ε * (hσ.kahlerVolMeasure U_p).toReal by ring]
  have hmoment : ∀ k : ℕ,
      ∫ x, (-φ x) ^ k ∂hσ.kahlerVolMeasure ≤ M₀ * M_base ^ k * (k.factorial : ℝ) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp only [pow_zero, integral_const, Measure.real, smul_eq_mul, mul_one,
        Nat.factorial_zero, Nat.cast_one]
      have : 0 ≤ ∑ i : Fin m, D_c i * B₁_c i :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hD_nn i) (hB₁_pos i).le
      dsimp only [M₀]; linarith
    · have hφ_int : Integrable (fun x : M ↦ (-φ x) ^ k) hσ.kahlerVolMeasure :=
        (φ.contMDiff.continuous.neg.pow k).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      let C_k : ℝ := ∑ i : Fin m, D_c i * (B₁_c i * B₂_c i ^ k * (k.factorial : ℝ) * a_c i ^ k)
      have hCk_nn : 0 ≤ C_k := Finset.sum_nonneg fun i _ ↦ by
        have hB1 := (hB₁_pos i).le
        have hB2_i : 0 ≤ B₂_c i := by linarith [hB₂_ge1 i]
        have ha := ha_nn i
        exact mul_nonneg (hD_nn i) (by positivity)
      have hCk_le : C_k ≤ M₀ * M_base ^ k * (k.factorial : ℝ) := by
        have hsum_le :
            C_k ≤ ∑ i : Fin m, (D_c i * B₁_c i) * (M_base ^ k * (k.factorial : ℝ)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hB2_nn : 0 ≤ B₂_c i := by linarith [hB₂_ge1 i]
          have ha_i_nn : 0 ≤ a_c i := ha_nn i
          have hpow_le : (B₂_c i * a_c i) ^ k ≤ M_base ^ k :=
            pow_le_pow_left₀ (by positivity) (hMi_le i) k
          calc D_c i * (B₁_c i * B₂_c i ^ k * (k.factorial : ℝ) * a_c i ^ k)
              = (D_c i * B₁_c i) * ((B₂_c i * a_c i) ^ k * (k.factorial : ℝ)) := by
                  rw [mul_pow]; ring
            _ ≤ (D_c i * B₁_c i) * (M_base ^ k * (k.factorial : ℝ)) := by
                  have hDB : 0 ≤ D_c i * B₁_c i := mul_nonneg (hD_nn i) (hB₁_pos i).le
                  gcongr
        rw [← Finset.sum_mul] at hsum_le
        have hM_sum : ∑ i : Fin m, D_c i * B₁_c i ≤ M₀ := by
          have : 0 ≤ (hσ.kahlerVolMeasure Set.univ).toReal := ENNReal.toReal_nonneg
          dsimp only [M₀]; linarith
        calc C_k ≤ (∑ i : Fin m, D_c i * B₁_c i) * (M_base ^ k * (k.factorial : ℝ)) := hsum_le
          _ ≤ M₀ * (M_base ^ k * (k.factorial : ℝ)) := by gcongr
          _ = M₀ * M_base ^ k * (k.factorial : ℝ) := by ring
      have hlint :
          (∫⁻ x, ENNReal.ofReal ((-φ x) ^ k) ∂riemannianVolume 𝓘(ℝ, E) M) ≤
            ENNReal.ofReal C_k := by
        calc (∫⁻ x, ENNReal.ofReal ((-φ x) ^ k) ∂riemannianVolume 𝓘(ℝ, E) M)
            = ∫⁻ x in ⋃ i : Fin m, V i,
                ENNReal.ofReal ((-φ x) ^ k) ∂riemannianVolume 𝓘(ℝ, E) M := by
              rw [hcover, Measure.restrict_univ]
          _ ≤ ∑ i : Fin m,
                ∫⁻ x in V i, ENNReal.ofReal ((-φ x) ^ k) ∂riemannianVolume 𝓘(ℝ, E) M :=
              (lintegral_iUnion_le _ _).trans (by rw [tsum_fintype])
          _ ≤ ∑ i : Fin m,
                ENNReal.ofReal (D_c i * (B₁_c i * B₂_c i ^ k * (k.factorial : ℝ) * a_c i ^ k)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              obtain ⟨x, hx, hle⟩ := hexists_pt i
              set z₀ := extChartAt 𝓘(ℂ, E) (p i) x
              let u : E → ℝ := fun y ↦ φ ((extChartAt 𝓘(ℂ,
                E) (p i)).symm (z₀ + y)) + A_c i * ψ (z₀ + y) - B_c i
              have hshift : MapsTo (fun y : E ↦ z₀ + y) (ball (0 : E) (2 * r i))
                  (closedBall (extChartAt 𝓘(ℂ, E) (p i) (p i)) (3 * r i)) := fun y hy ↦ by
                rw [mem_closedBall, dist_eq_norm]; rw [mem_ball_zero_iff] at hy
                have hx_ball : ‖z₀ - extChartAt 𝓘(ℂ, E) (p i) (p i)‖ < r i / 2 := by
                  simpa [z₀, mem_ball, dist_eq_norm] using hx.2
                calc ‖z₀ + y - extChartAt 𝓘(ℂ, E) (p i) (p i)‖
                    = ‖(z₀ - extChartAt 𝓘(ℂ, E) (p i) (p i)) + y‖ := by abel_nf
                  _ ≤ ‖z₀ - extChartAt 𝓘(ℂ, E) (p i) (p i)‖ + ‖y‖ := norm_add_le _ _
                  _ ≤ 3 * r i := by linarith [hr₀_pos (p i)]
              have hφ_c2_tgt : ContDiffOn ℝ 2 (φ ∘ (extChartAt 𝓘(ℂ, E) (p i)).symm)
                  (extChartAt 𝓘(ℂ, E) (p i)).target :=
                (contMDiffOn_iff_contDiffOn.mp
                  (φ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ,
                    E)) (p i)))).of_le (by simp)
              have hφ_shift_c2 :
                  ContDiffOn ℝ 2 (fun y ↦ φ ((extChartAt 𝓘(ℂ, E) (p i)).symm (z₀ + y)))
                    (ball (0 : E) (2 * r i)) :=
                hφ_c2_tgt.comp (contDiff_const.add contDiff_id).contDiffOn
                  (hshift.mono_right (hr₀_sub (p i)))
              have hq_c2 : ContDiffOn ℝ 2 (fun y ↦ A_c i * ψ (z₀ + y)) (ball (0 : E) (2 * r i)) :=
                contDiffOn_const.mul
                  (hψ_c2.contDiffOn.comp (contDiff_const.add contDiff_id).contDiffOn
                  (mapsTo_univ _ _))
              have hu_c2 : ContDiffOn ℝ 2 u (ball (0 : E) (2 * r i)) :=
                (hφ_shift_c2.add hq_c2).sub contDiffOn_const
              have hu_np : ∀ y ∈ ball (0 : E) (2 * r i), u y ≤ 0 := fun y hy ↦ by
                linarith [hφ_le ((extChartAt 𝓘(ℂ, E) (p i)).symm (z₀ + y)),
                  (hAB i (z₀ + y) (hshift hy)).1]
              have hu_psh : ∀ y ∈ ball (0 : E) (2 * r i), ∀ v : E, 0 ≤ (leviForm u y v v).re := by
                intro y hy v
                have hy_cb := hshift hy
                have hy_tgt : z₀ + y ∈ (extChartAt 𝓘(ℂ, E) (p i)).target := hr₀_sub (p i) hy_cb
                have hφ_at := hφ_shift_c2.contDiffAt (isOpen_ball.mem_nhds hy)
                have hq_at := hq_c2.contDiffAt (isOpen_ball.mem_nhds hy)
                have hu_add : leviForm u y =
                    leviForm (fun w ↦ φ ((extChartAt 𝓘(ℂ, E) (p i)).symm (z₀ + w))) y +
                      leviForm (fun w ↦ A_c i * ψ (z₀ + w)) y := by
                  let f₁ : E → ℝ := fun w ↦ φ ((extChartAt 𝓘(ℂ, E) (p i)).symm (z₀ + w))
                  let f₂ : E → ℝ := fun w ↦ A_c i * ψ (z₀ + w)
                  change ContDiffAt ℝ 2 f₁ y at hφ_at
                  change ContDiffAt ℝ 2 f₂ y at hq_at
                  have h1 : u = (f₁ + f₂) + fun _ ↦ -B_c i := by
                    funext w; simp [u, f₁, f₂, sub_eq_add_neg]
                  erw [h1, leviForm_add (hφ_at.add hq_at) contDiffAt_const,
                    leviForm_add hφ_at hq_at]
                  have hconst0 : leviForm (fun _ : E ↦ -B_c i) y = 0 := by
                    ext a b; apply Complex.ext
                    · rw [re_leviForm_apply]; simp
                    · rw [im_leviForm_apply]; simp
                  rw [hconst0, add_zero]
                rw [hu_add, LinearMap.add_apply, LinearMap.add_apply, Complex.add_re]
                have hlevi_φ :
                    leviForm (fun w ↦ φ ((extChartAt 𝓘(ℂ, E) (p i)).symm (z₀ + w))) y v v =
                      leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) (p i)).symm) (z₀ + y) v v := by
                  have h := leviForm_comp_apply (f := φ ∘ (extChartAt 𝓘(ℂ, E) (p i)).symm)
                    (g := fun w : E ↦ z₀ + w)
                    (hφ_c2_tgt.contDiffAt ((isOpen_extChartAt_target (I := 𝓘(ℂ, E))
                      (p i)).mem_nhds hy_tgt))
                    (contDiff_const.add contDiff_id).contDiffAt v v
                  rw [fderiv_const_add, fderiv_fun_id, ContinuousLinearMap.id_apply] at h
                  exact h
                have hlevi_q : leviForm (fun w ↦ A_c i * ψ (z₀ + w)) y v v =
                    (A_c i : ℂ) * leviForm ψ (z₀ + y) v v := by
                  have h2 : leviForm (fun w ↦ ψ (z₀ + w)) y v v = leviForm ψ (z₀ + y) v v := by
                    have h := leviForm_comp_apply (f := ψ) (g := fun w : E ↦ z₀ + w)
                      (hψ_c2.contDiffAt (x := z₀ + y))
                      ((contDiff_const.add contDiff_id).contDiffAt (x := y)) v v
                    rw [fderiv_const_add, fderiv_fun_id, ContinuousLinearMap.id_apply] at h
                    exact h
                  have hsmul : leviForm (fun w ↦ A_c i * ψ (z₀ + w)) y =
                      (A_c i : ℂ) • leviForm (fun w ↦ ψ (z₀ + w)) y :=
                    leviForm_smul (A_c i) (fun w ↦ ψ (z₀ + w)) y
                  rw [hsmul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, h2]
                rw [hlevi_φ, hlevi_q, Complex.re_ofReal_mul]
                have hkah := hσ.isKahler_perturbedForm_of_mem hφ
                let w_tv : TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) (p i)).symm (z₀ + y)) :=
                  mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (p i)).symm
                    (range 𝓘(ℝ, E)) (z₀ + y) v
                have htames : 0 ≤ (σ.perturbedForm φ).eval₂ ((extChartAt 𝓘(ℝ, E) (p i)).symm
                    (z₀ + y)) w_tv
                    (SmoothAlmostComplexStructure.ofComplexManifold E M
                      ((extChartAt 𝓘(ℝ, E) (p i)).symm (z₀ + y)) w_tv) := by
                  by_cases hw0 : w_tv = 0
                  · rw [hw0, SmoothBundleForm.eval₂_zero_left]
                  · exact ((SmoothTwoForm.tames_iff.mp hkah.tames) _ w_tv hw0).le
                have hin := RoughForm.inChartAt_apply (σ.perturbedForm φ).1 (p i) (z₀ + y)
                  ![v, Complex.I • v]
                have hJ_v : SmoothAlmostComplexStructure.ofComplexManifold E M
                    ((extChartAt 𝓘(ℝ, E) (p i)).symm (z₀ + y)) w_tv =
                    mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (p i)).symm
                      (range 𝓘(ℝ, E)) (z₀ + y) (Complex.I • v) :=
                  (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) _ _).trans
                    (mfderivWithin_extChartAt_symm_smul (x := p i) ℝ (𝕜' := ℂ)
                      hy_tgt Complex.I v).symm
                rw [hJ_v] at htames
                have hfin :
                    (fun i_1 : Fin 2 ↦
                      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (p i)).symm
                        (range 𝓘(ℝ, E)) (z₀ + y) (![v, Complex.I • v] i_1)) =
                    ![w_tv,
                      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (p i)).symm
                        (range 𝓘(ℝ, E)) (z₀ + y) (Complex.I • v)] := by
                  ext i_1; fin_cases i_1 <;> rfl
                have hin_nn : 0 ≤ RoughForm.inChartAt (σ.perturbedForm φ).1 (p i) (z₀ + y)
                    ![v, Complex.I • v] := by
                  rw [hin, hfin, ← SmoothBundleForm.eval₂_apply]; exact htames
                have hpert_eq : (σ.perturbedForm φ).1 = σ.1 + (realIDelDelBar E φ).1 := by
                  rw [SmoothTwoForm.perturbedForm_def]; rfl
                rw [hpert_eq, RoughForm.inChartAt_add] at hin_nn
                change 0 ≤ RoughForm.inChartAt σ.1 (p i) (z₀ + y) ![v, Complex.I • v] +
                  RoughForm.inChartAt (realIDelDelBar E φ).1 (p i) (z₀ + y)
                    ![v, Complex.I • v] at hin_nn
                rw [inChartAt_realIDelDelBar_apply_I_smul φ (p i) hy_tgt v] at hin_nn
                have h2 := (hAB i (z₀ + y) hy_cb).2 v
                rw [← mul_assoc] at h2
                linarith
              have hu0 : -a_c i ≤ u 0 := by
                have hinv : (extChartAt 𝓘(ℂ, E) (p i)).symm z₀ = x :=
                  (extChartAt 𝓘(ℂ, E) (p i)).left_inv hx.1
                have h0 : u 0 = φ x + A_c i * ψ z₀ - B_c i := by
                  simp only [u, add_zero, hinv]
                have hψ0 : 0 ≤ A_c i * ψ z₀ := mul_nonneg (hA_nn i) (hψ_nonneg z₀)
                linarith
              have hsub_tgt : ball (extChartAt 𝓘(ℂ, E) (p i) (p i)) (r i / 2) ⊆
                  (extChartAt 𝓘(ℝ, E) (p i)).target :=
                (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
                  (show r i / 2 ≤ 3 * r i by linarith [hr₀_pos (p i)]))).trans (hr₀_sub (p i))
              change (∫⁻ x in (extChartAt 𝓘(ℝ, E) (p i)).source ∩
                  extChartAt 𝓘(ℝ, E) (p i) ⁻¹' ball (extChartAt 𝓘(ℂ, E) (p i) (p i)) (r i / 2),
                  ENNReal.ofReal ((-φ x) ^ k) ∂riemannianVolume 𝓘(ℝ, E) M) ≤ _
              rw [setLIntegral_riemannianVolume_inter_preimage (I := 𝓘(ℝ, E)) (p i) isOpen_ball
                hsub_tgt]
              calc (∫⁻ y in ball (extChartAt 𝓘(ℂ, E) (p i) (p i)) (r i / 2),
                    ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, E)) (p i)
                      ((extChartAt 𝓘(ℝ, E) (p i)).symm y)) *
                    ENNReal.ofReal ((-φ ((extChartAt 𝓘(ℝ, E) (p i)).symm y)) ^ k) ∂μE)
                  ≤ ENNReal.ofReal (D_c i) *
                      ∫⁻ y in ball (extChartAt 𝓘(ℂ, E) (p i) (p i)) (r i / 2),
                        ENNReal.ofReal ((-φ ((extChartAt 𝓘(ℝ, E) (p i)).symm y)) ^ k) ∂μE := by
                    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                    exact setLIntegral_mono' measurableSet_ball fun y hy ↦
                      mul_le_mul_left (ENNReal.ofReal_le_ofReal (hD i y hy)) _
                _ ≤ ENNReal.ofReal (D_c i) *
                      ∫⁻ v in ball (0 : E) (r i), ENNReal.ofReal ((-u v) ^ k) ∂μE := by
                    refine mul_le_mul_right ?_ _
                    have hball_sub : ball (extChartAt 𝓘(ℂ, E) (p i) (p i)) (r i / 2) ⊆
                        ball z₀ (r i) := fun y hy ↦ by
                      rw [mem_ball, dist_eq_norm]
                      have hx_b : ‖z₀ - extChartAt 𝓘(ℂ, E) (p i) (p i)‖ < r i / 2 := by
                        simpa [z₀, mem_ball, dist_eq_norm] using hx.2
                      have hy_b : ‖y - extChartAt 𝓘(ℂ, E) (p i) (p i)‖ < r i / 2 := by
                        simpa [mem_ball, dist_eq_norm] using hy
                      calc ‖y - z₀‖ = ‖(y - extChartAt 𝓘(ℂ, E) (p i) (p i)) -
                              (z₀ - extChartAt 𝓘(ℂ, E) (p i) (p i))‖ := by abel_nf
                        _ ≤ ‖y - extChartAt 𝓘(ℂ, E) (p i) (p i)‖ +
                              ‖z₀ - extChartAt 𝓘(ℂ, E) (p i) (p i)‖ := norm_sub_le _ _
                        _ < r i := by linarith
                    have htr :
                        (∫⁻ y in ball z₀ (r i), ENNReal.ofReal ((-u (y - z₀)) ^ k) ∂μE) =
                          ∫⁻ v in ball (0 : E) (r i), ENNReal.ofReal ((-u v) ^ k) ∂μE := by
                      rw [← lintegral_indicator measurableSet_ball,
                        ← lintegral_indicator measurableSet_ball,
                        ← lintegral_add_left_eq_self (μ := μE) _ z₀]
                      refine lintegral_congr fun v ↦ ?_
                      by_cases hv : v ∈ ball (0 : E) (r i)
                      · rw [indicator_of_mem hv, indicator_of_mem (by simpa [mem_ball,
                          dist_eq_norm] using hv), add_sub_cancel_left]
                      · rw [indicator_of_notMem hv, indicator_of_notMem (by simpa [mem_ball,
                          dist_eq_norm] using hv)]
                    rw [← htr]
                    refine (setLIntegral_mono' measurableSet_ball fun y hy ↦
                      ?_).trans (lintegral_mono_set hball_sub)
                    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (neg_nonneg.mpr (hφ_le _))
                      ?_ k)
                    have hy_cb : y ∈ closedBall (extChartAt 𝓘(ℂ, E) (p i) (p i)) (3 * r i) :=
                      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by
                        linarith [hr₀_pos (p i)]))) hy
                    have hchart_eq : (extChartAt 𝓘(ℂ, E) (p i)).symm y =
                        (extChartAt 𝓘(ℝ, E) (p i)).symm y := rfl
                    have hu_eq : u (y - z₀) =
                        φ ((extChartAt 𝓘(ℝ, E) (p i)).symm y) + A_c i * ψ y - B_c i := by
                      dsimp only [u]; rw [add_sub_cancel, hchart_eq]
                    linarith [(hAB i y hy_cb).1]
                _ ≤ ENNReal.ofReal (D_c i) *
                      ENNReal.ofReal (B₁_c i * B₂_c i ^ k * (k.factorial : ℝ) * a_c i ^ k) := by
                    gcongr
                    exact hball_k i k hk1 (ha_nn i) hu_c2 hu_np hu_psh hu0
                _ = ENNReal.ofReal (D_c i * (B₁_c i * B₂_c i ^ k * (k.factorial : ℝ) *
                      a_c i ^ k)) := (ENNReal.ofReal_mul (hD_nn i)).symm
          _ = ENNReal.ofReal C_k := by
              dsimp only [C_k]
              rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by
                have hB1 := (hB₁_pos i).le
                have hB2 : 0 ≤ B₂_c i := by linarith [hB₂_ge1 i]
                have ha := ha_nn i
                exact mul_nonneg (hD_nn i) (by positivity)]
      rw [hmeas_eq] at hφ_int ⊢
      have hM_nn : 0 ≤ M₀ * M_base ^ k * (k.factorial : ℝ) := by positivity
      rw [← ENNReal.ofReal_le_ofReal_iff hM_nn,
        ofReal_integral_eq_lintegral_ofReal hφ_int (ae_of_all _ fun x ↦
          pow_nonneg (neg_nonneg.mpr (hφ_le x)) _)]
      exact hlint.trans (ENNReal.ofReal_le_ofReal hCk_le)
  have hexp_int : Integrable (fun x : M ↦ Real.exp (-α₀ * φ x)) hσ.kahlerVolMeasure :=
    (Real.continuous_exp.comp
      (continuous_const.mul φ.contMDiff.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hterm_meas (k : ℕ) :
      Measurable (fun x : M ↦ (α₀ * (-φ x)) ^ k / (k.factorial : ℝ)) :=
    (((continuous_const.mul φ.contMDiff.continuous.neg).pow k).div_const _).measurable
  have hterm_int (k : ℕ) :
      Integrable (fun x : M ↦ (α₀ * (-φ x)) ^ k / (k.factorial : ℝ)) hσ.kahlerVolMeasure :=
    (((continuous_const.mul
      φ.contMDiff.continuous.neg).pow k).div_const _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hexp_series (x : M) :
      ENNReal.ofReal (Real.exp (-α₀ * φ x)) =
        ∑' k : ℕ, ENNReal.ofReal ((α₀ * (-φ x)) ^ k / (k.factorial : ℝ)) := by
    have hs := (NormedSpace.expSeries_div_hasSum_exp (α₀ * (-φ x))).tsum_eq
    rw [Real.exp_eq_exp_ℝ, show -α₀ * φ x = α₀ * (-φ x) by ring, ← hs,
      ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
        have := neg_nonneg.mpr (hφ_le x); positivity)
        (NormedSpace.expSeries_div_hasSum_exp (α₀ * (-φ x))).summable]
  have hgeom :
      (∑' k : ℕ, ENNReal.ofReal (M₀ * ((1 / 2 : ℝ) ^ k))) = ENNReal.ofReal (2 * M₀) := by
    have hs : HasSum (fun k : ℕ ↦ M₀ * ((1 / 2 : ℝ) ^ k)) (2 * M₀) := by
      have h1 :=
        (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left M₀
      convert h1 using 1; ring
    rw [← hs.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs.summable]
  have hlint_exp :
      (∫⁻ x, ENNReal.ofReal (Real.exp (-α₀ * φ x)) ∂hσ.kahlerVolMeasure) ≤
        ENNReal.ofReal (2 * M₀) := by
    simp_rw [hexp_series]
    erw [lintegral_tsum (fun k ↦ (ENNReal.measurable_ofReal.comp (hterm_meas k)).aemeasurable)]
    refine (tsum_le_tsum fun k ↦ ?_).trans_eq hgeom
    dsimp only [Function.comp]
    rw [← ofReal_integral_eq_lintegral_ofReal (hterm_int k) (ae_of_all _ fun x ↦ by
      have := neg_nonneg.mpr (hφ_le x); positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq : (∫ x, (α₀ * (-φ x)) ^ k / (k.factorial : ℝ) ∂hσ.kahlerVolMeasure) =
        (α₀ ^ k / (k.factorial : ℝ)) * ∫ x, (-φ x) ^ k ∂hσ.kahlerVolMeasure := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [mul_pow]; ring
    rw [heq]
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    calc (α₀ ^ k / (k.factorial : ℝ)) * ∫ x, (-φ x) ^ k ∂hσ.kahlerVolMeasure
        ≤ (α₀ ^ k / (k.factorial : ℝ)) * (M₀ * M_base ^ k * (k.factorial : ℝ)) := by
            gcongr; exact hmoment k
      _ = M₀ * (α₀ * M_base) ^ k := by
            rw [mul_pow]; field_simp
      _ = M₀ * ((1 / 2 : ℝ) ^ k) := by
            congr 1; congr 1; dsimp only [α₀]; field_simp
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hexp_int (ae_of_all _ fun x ↦ Real.exp_nonneg _)]
  exact hlint_exp

omit [FiniteDimensional ℂ E] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- For `t ∈ Set.Ioc 0 1` and closed $J_M$-invariant nonnegative `χ`, every smooth
`(χ + t • ω)`-Kähler potential belongs to `(χ + ω).kahlerPotentials`. -/
theorem degeneratingForm_mem_kahlerPotentials_add {χ «ω» : SmoothTwoForm 𝓘(ℝ, E) M}
    (hχ_closed : χ.IsClosed)
    (hχ_inv : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hχ_nn : ∀ y v, 0 ≤ χ.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v))
    (hω : «ω».IsKahler E) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hψ : ψ ∈ (degeneratingForm χ «ω» t).kahlerPotentials) :
    ψ ∈ (χ + «ω»).kahlerPotentials := by
  have hωt := isKahler_degeneratingForm hχ_closed hχ_inv hχ_nn hω ht0
  have hωtψ : ((degeneratingForm χ «ω» t).perturbedForm ψ).IsKahler E :=
    hωt.isKahler_perturbedForm_of_mem hψ
  have hsplit : (χ + «ω»).perturbedForm ψ =
      (degeneratingForm χ «ω» t).perturbedForm ψ + (1 - t) • «ω» := by
    simp only [SmoothTwoForm.perturbedForm_def, degeneratingForm_def]; module
  rw [SmoothTwoForm.mem_kahlerPotentials_iff, hsplit]
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · simpa using hωtψ.tames
  · exact (hωtψ.add (hω.smul_of_pos (sub_pos.mpr ht_lt))).tames

omit [T2Space M] in
/-- **Uniform $\alpha$-invariant exponential integrability along $\omega_t = \chi + t\omega$**
(`main.tex`, lines 458–464): there exist constants `α₀ > 0` and `C > 0` depending only on
`(M, ω, χ)` (and independent of `t ∈ (0, 1]`) such that for every `t ∈ (0, 1]` and every smooth
`ω_t`-Kähler potential `ψ` with `sSup (Set.range ψ) = 0`,
`∫ x, Real.exp (-α₀ * ψ x) ∂hω.kahlerVolMeasure ≤ C`. -/
theorem exists_degeneratingForm_alphaInvariant_bound [ConnectedSpace M] [Nonempty M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {χ : SmoothTwoForm 𝓘(ℝ, E) M} (hχ_closed : χ.IsClosed)
    (hχ_inv : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hχ_nn : ∀ y v, 0 ≤ χ.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v)) :
    ∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 →
        ∀ ψ ∈ (degeneratingForm χ «ω» t).kahlerPotentials, sSup (Set.range ψ) = 0 →
          ∫ x, Real.exp (-α₀ * ψ x) ∂hω.kahlerVolMeasure ≤ C := by
  let σ : SmoothTwoForm 𝓘(ℝ, E) M := χ + «ω»
  have hσ : σ.IsKahler E := by
    have h1 := isKahler_degeneratingForm hχ_closed hχ_inv hχ_nn hω zero_lt_one
    simpa [σ, degeneratingForm_def] using h1
  obtain ⟨α₀, C₀, hα₀, hC₀, hbound⟩ := exists_alphaInvariant_exp_integral_bound hσ
  have hρ_cont : Continuous (hω.maRatio σ hn) := (hω.contMDiff_maRatio σ hn).continuous
  obtain ⟨x_min, _, hmin⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hρ_cont.continuousOn
  set c_min := hω.maRatio σ hn x_min
  have hc_min_pos : 0 < c_min := hω.maRatio_pos hσ hn x_min
  refine ⟨α₀, c_min⁻¹ * C₀, hα₀, by positivity, fun t ht0 ht1 ψ hψ hsup ↦ ?_⟩
  have hψ_σ : ψ ∈ σ.kahlerPotentials :=
    degeneratingForm_mem_kahlerPotentials_add hχ_closed hχ_inv hχ_nn hω ht0 ht1 hψ
  have hexp_cont : Continuous (fun x : M ↦ Real.exp (-α₀ * ψ x)) :=
    Real.continuous_exp.comp (continuous_const.mul ψ.contMDiff.continuous)
  have hexp_int_ω : Integrable (fun x : M ↦ Real.exp (-α₀ * ψ x)) hω.kahlerVolMeasure :=
    hexp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp_int_σ : Integrable (fun x : M ↦ Real.exp (-α₀ * ψ x)) hσ.kahlerVolMeasure :=
    hexp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hwd := hω.kahlerVolMeasure_eq_withDensity_maRatio hσ hn
  have hσ_eq :
      (∫ x, Real.exp (-α₀ * ψ x) ∂hσ.kahlerVolMeasure) =
        ∫ x, hω.maRatio σ hn x * Real.exp (-α₀ * ψ x) ∂hω.kahlerVolMeasure := by
    rw [hwd, integral_withDensity_eq_integral_toReal_smul
      (hρ_cont.measurable.ennreal_ofReal) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hω.maRatio_pos hσ hn x).le, smul_eq_mul]
  have hle_pt :
      (∫ x, Real.exp (-α₀ * ψ x) ∂hω.kahlerVolMeasure) ≤
        c_min⁻¹ * ∫ x, hω.maRatio σ hn x * Real.exp (-α₀ * ψ x) ∂hω.kahlerVolMeasure := by
    rw [← integral_const_mul]
    refine integral_mono hexp_int_ω ((hρ_cont.mul hexp_cont).const_mul c_min⁻¹
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun x ↦ ?_
    have hx_ge : c_min ≤ hω.maRatio σ hn x := hmin (Set.mem_univ x)
    calc Real.exp (-α₀ * ψ x)
        = (c_min⁻¹ * c_min) * Real.exp (-α₀ * ψ x) := by
            rw [inv_mul_cancel₀ hc_min_pos.ne', one_mul]
      _ ≤ (c_min⁻¹ * hω.maRatio σ hn x) * Real.exp (-α₀ * ψ x) := by
            gcongr
      _ = c_min⁻¹ * (hω.maRatio σ hn x * Real.exp (-α₀ * ψ x)) := by ring
  calc (∫ x, Real.exp (-α₀ * ψ x) ∂hω.kahlerVolMeasure)
      ≤ c_min⁻¹ * ∫ x, Real.exp (-α₀ * ψ x) ∂hσ.kahlerVolMeasure := by rwa [hσ_eq]
    _ ≤ c_min⁻¹ * C₀ := by gcongr; exact hbound ψ hψ_σ hsup

end AlphaInvariantBounds

end Papers.arxiv_2106_03913
