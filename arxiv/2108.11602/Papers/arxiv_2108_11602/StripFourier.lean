module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Del Zotto, "Enhanced Dissipation
   and Transition Threshold for the Poiseuille Flow in a Periodic Strip", arXiv:2108.11602,
   https://arxiv.org/abs/2108.11602, DOI: https://doi.org/10.1137/21m1444011. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Papers.arxiv_2108_11602.StripDefs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hilbert-Space Horizontal Fourier Mode Decomposition on the Periodic Strip

Hilbert-space $x$-Fourier mode extraction, Parseval identities, single-band orthogonal embeddings,
full mode synthesis, bounded orthogonal projections $\mathbb{P}_0$, $\mathbb{P}_{\neq}$,
$\mathbb{P}_k$ on $L^2(\mathbb{T} \times \mathbb{R}; \mathbb{R})$, and $L^\infty$ series
subadditivity for Minkowski-type mode bounds under standard Lean axioms (`arXiv:2108.11602`).

## Main declarations

- Real strip Hilbert space and horizontal mode extraction: `StripL2`, `instNontrivialStripL2`,
  `instSecondCountableTopologyStripL2`, `instMeasurableSpaceStripL2`, `instBorelSpaceStripL2`,
  `memLp_xFourierCoeff`, `stripModeCLM`, `coeFn_stripModeCLM`, `norm_stripModeCLM_le`,
  `coeFn_stripModeCLM_neg`, `norm_stripModeCLM_neg`, `im_stripModeCLM_zero`
- Parseval identities and mode extensionality: `summable_norm_stripModeCLM_sq`,
  `norm_stripL2_sq_eq_tsum`, `summable_re_inner_stripModeCLM`, `inner_stripL2_eq_tsum`,
  `stripL2_ext_modes`
- Single-band embeddings and orthogonal synthesis: `embedModeZeroCLM`, `coeFn_embedModeZeroCLM`,
  `stripModeCLM_embedModeZeroCLM_zero_of_im_zero`, `stripModeCLM_embedModeZeroCLM_ne_zero`,
  `norm_embedModeZeroCLM_sq_of_im_zero`, `embedModePosCLM`, `embedModePosCLM_zero`,
  `coeFn_embedModePosCLM`, `stripModeCLM_embedModePosCLM_pos`,
  `stripModeCLM_embedModePosCLM_neg`, `stripModeCLM_embedModePosCLM_other`,
  `norm_embedModePosCLM_sq`, `eLpNorm_embedModePosCLM_top_le`, `IsConjSymmModes`, `stripOfModes`,
  `hasSum_stripOfModes`, `stripModeCLM_stripOfModes`, `norm_stripOfModes_sq`,
  `stripOfModes_stripModeCLM`
- Bounded orthogonal projections and pointwise bridges: `projZeroL2`, `projNonzeroL2`,
  `projModeL2`, `projModeL2_zero`, `stripModeCLM_projZeroL2`, `stripModeCLM_projNonzeroL2`,
  `stripModeCLM_projModeL2`, `projZeroL2_add_projNonzeroL2`, `projZeroL2_projZeroL2`,
  `projNonzeroL2_projNonzeroL2`, `projModeL2_projModeL2`, `projZeroL2_projNonzeroL2`,
  `projNonzeroL2_projZeroL2`, `projModeL2_projModeL2_of_ne`, `inner_projZeroL2_projNonzeroL2`,
  `inner_projModeL2_of_ne`, `inner_projZeroL2_left`, `inner_projNonzeroL2_left`,
  `inner_projModeL2_left`, `norm_projZeroL2_sq`, `norm_projModeL2_sq`, `norm_projZeroL2_le`,
  `norm_projNonzeroL2_le`, `norm_projModeL2_le`,
  `norm_stripL2_sq_eq_projZeroL2_add_projNonzeroL2`, `norm_stripL2_sq_eq_tsum_projModeL2`,
  `norm_projNonzeroL2_sq_eq_tsum_projModeL2_succ`, `hasSum_projModeL2`, `hasSum_projModeL2_succ`,
  `coeFn_projZeroL2_toLp`, `coeFn_projNonzeroL2_toLp`, `coeFn_projModeL2_toLp`
- $L^\infty$-norm measurability, series subadditivity, and witnesses:
  `lowerSemicontinuous_eLpNorm_top`, `measurable_eLpNorm_top`,
  `lowerSemicontinuous_eLpNorm_pair_top`, `measurable_eLpNorm_pair_top`,
  `eLpNorm_top_le_tsum_of_hasSum`, `eLpNorm_pair_top_le_tsum_of_hasSum`,
  `exists_nontrivial_isConjSymmModes`, `exists_not_isConjSymmModes`

## Source correspondence

- Horizontal Fourier expansion `(160)`–`(168)` and projections `(172)`–`(174)` (ll. 158–176):
  `StripL2`, `stripModeCLM`, `norm_stripL2_sq_eq_tsum`, `inner_stripL2_eq_tsum`,
  `embedModeZeroCLM`, `embedModePosCLM`, `stripOfModes`, `projZeroL2`, `projNonzeroL2`,
  `projModeL2`, `hasSum_projModeL2`, `hasSum_projModeL2_succ`
- Modewise $L^\infty$ series reduction `\eqref{after minkowski}` (ll. 408–415):
  `eLpNorm_embedModePosCLM_top_le`, `measurable_eLpNorm_top`, `measurable_eLpNorm_pair_top`,
  `eLpNorm_top_le_tsum_of_hasSum`, `eLpNorm_pair_top_le_tsum_of_hasSum`

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ### 1. Real Strip Hilbert Space `StripL2` and Horizontal Fourier Mode Extraction -/

/-- The real Hilbert space $L^2(\mathbb{T} \times \mathbb{R}; \mathbb{R})$ on `PeriodicStrip`. -/
abbrev StripL2 : Type := Lp ℝ 2 (volume : Measure PeriodicStrip)

/-- Second-countability of the $2\pi$-periodic torus `Torus2Pi`. -/
scoped instance instSecondCountableTopologyTorus2Pi : SecondCountableTopology Torus2Pi :=
  Topology.IsOpenQuotientMap.secondCountableTopology QuotientAddGroup.isOpenQuotientMap_mk

/-- Second-countability of the separable Hilbert space `StripL2`. -/
scoped instance instSecondCountableTopologyStripL2 : SecondCountableTopology StripL2 :=
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  inferInstance

/-- Canonical Borel measurable space structure on `StripL2`. -/
scoped instance instMeasurableSpaceStripL2 : MeasurableSpace StripL2 := borel StripL2

/-- Witness that `instMeasurableSpaceStripL2` is the Borel $\sigma$-algebra of `StripL2`. -/
scoped instance instBorelSpaceStripL2 : BorelSpace StripL2 := ⟨rfl⟩

/-- Non-triviality of the real Hilbert space `StripL2`. -/
scoped instance instNontrivialStripL2 : Nontrivial StripL2 := by
  let s : Set PeriodicStrip := Set.univ ×ˢ Set.Icc (0 : ℝ) 1
  have hs : MeasurableSet s := MeasurableSet.univ.prod measurableSet_Icc
  have hvol : (volume : Measure PeriodicStrip) s = ENNReal.ofReal (2 * Real.pi) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_torus2Pi_univ, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_one, mul_one]
  have hlt : (volume : Measure PeriodicStrip) s ≠ ⊤ := hvol ▸ ENNReal.ofReal_ne_top
  refine ⟨0, indicatorConstLp 2 hs hlt (1 : ℝ), fun h ↦ ?_⟩
  have hn := congrArg norm h.symm
  rw [norm_zero, norm_indicatorConstLp (by norm_num) (by simp), Measure.real, hvol, norm_one,
    one_mul, one_div, ENNReal.toReal_ofReal Real.two_pi_pos.le] at hn
  linarith [Real.rpow_pos_of_pos Real.two_pi_pos (ENNReal.toReal 2)⁻¹]

private lemma ae_slice_of_ae_strip {P : PeriodicStrip → Prop}
    (h : ∀ᵐ z ∂(volume : Measure PeriodicStrip), P z) :
    ∀ᵐ y ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure Torus2Pi), P (x, y) := by
  rw [Measure.volume_eq_prod] at h
  exact Measure.ae_ae_of_ae_prod
    ((QuasiMeasurePreserving.tendsto_ae Measure.measurePreserving_swap.quasiMeasurePreserving)
      |>.eventually h)

private lemma ae_strip_of_ae_y {P : ℝ → Prop} (h : ∀ᵐ y ∂(volume : Measure ℝ), P y) :
    ∀ᵐ z : PeriodicStrip ∂(volume : Measure PeriodicStrip), P z.2 := by
  rw [Measure.volume_eq_prod]
  exact (QuasiMeasurePreserving.tendsto_ae Measure.quasiMeasurePreserving_snd).eventually h

private lemma ae_haar_of_ae_volume_torus {f g : Torus2Pi → ℂ} (h : f =ᵐ[volume] g) :
    f =ᵐ[AddCircle.haarAddCircle] g := by
  rcases Filter.eventuallyEq_iff_exists_mem.mp h with ⟨s, hs, hsub⟩
  rw [volume_torus2Pi_eq_smul_haarAddCircle, mem_ae_iff, smul_apply, smul_eq_mul, mul_eq_zero] at hs
  exact Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨s, mem_ae_iff.mpr (hs.resolve_left (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'), hsub⟩

private lemma ae_memLp_slice_haar (f : StripL2) :
    ∀ᵐ y ∂(volume : Measure ℝ),
      MemLp (fun x : Torus2Pi ↦ (f (x, y) : ℂ)) 2 AddCircle.haarAddCircle ∧
        Integrable (fun x : Torus2Pi ↦ f (x, y) ^ 2) (volume : Measure Torus2Pi) := by
  have hf_meas : AEStronglyMeasurable (f : PeriodicStrip → ℝ)
      ((volume : Measure Torus2Pi).prod (volume : Measure ℝ)) := by
    simpa only [← Measure.volume_eq_prod] using Lp.aestronglyMeasurable f
  have hf_sq : Integrable (fun p : PeriodicStrip ↦ f p ^ 2)
      ((volume : Measure Torus2Pi).prod (volume : Measure ℝ)) := by
    simpa only [← Measure.volume_eq_prod] using (Lp.memLp f).integrable_sq
  filter_upwards [hf_meas.prodMk_right, hf_sq.prod_left_ae] with y hy_meas hy_sq
  refine ⟨?_, hy_sq⟩
  have hmem_vol : MemLp (fun x : Torus2Pi ↦ (f (x, y) : ℂ)) 2 (volume : Measure Torus2Pi) :=
    (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hy_meas)).mpr
      (by simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hy_sq)
  have hne : ENNReal.ofReal (2 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  have hsmul := hmem_vol.smul_measure (c := (ENNReal.ofReal (2 * Real.pi))⁻¹)
    (ENNReal.inv_ne_top.mpr hne)
  rwa [volume_torus2Pi_eq_smul_haarAddCircle, smul_smul,
    ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top, one_smul] at hsmul

private lemma hasSum_sq_xFourierCoeff_ae (f : StripL2) :
    ∀ᵐ y ∂(volume : Measure ℝ),
      HasSum (fun j : ℤ ↦ ‖xFourierCoeff (fun p ↦ (f p : ℂ)) j y‖ ^ 2)
        ((2 * Real.pi)⁻¹ * ∫ x : Torus2Pi, f (x, y) ^ 2) := by
  filter_upwards [ae_memLp_slice_haar f] with y ⟨hmem, _⟩
  have hsum := hasSum_sq_fourierCoeff (hmem.toLp (fun x : Torus2Pi ↦ (f (x, y) : ℂ)))
  have h1 : (∫ x : Torus2Pi,
      ‖(hmem.toLp (fun x : Torus2Pi ↦ (f (x, y) : ℂ)) : Torus2Pi → ℂ) x‖ ^ 2
        ∂AddCircle.haarAddCircle) = (2 * Real.pi)⁻¹ * ∫ x : Torus2Pi, f (x, y) ^ 2 := by
    have hc : (∫ x : Torus2Pi,
        ‖(hmem.toLp (fun x : Torus2Pi ↦ (f (x, y) : ℂ)) : Torus2Pi → ℂ) x‖ ^ 2
          ∂AddCircle.haarAddCircle) = ∫ x : Torus2Pi, f (x, y) ^ 2 ∂AddCircle.haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with x hx
      rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hc, volume_torus2Pi_eq_smul_haarAddCircle, integral_smul_measure,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul,
      inv_mul_cancel_left₀ Real.two_pi_pos.ne']
  rw [h1] at hsum
  have hcoeff : ∀ j : ℤ, fourierCoeff (hmem.toLp (fun x : Torus2Pi ↦ (f (x, y) : ℂ))) j =
      xFourierCoeff (fun p ↦ (f p : ℂ)) j y := fun j ↦ by
    rw [xFourierCoeff_def, congrFun (fourierCoeff_congr_ae hmem.coeFn_toLp) j]
  simpa only [hcoeff] using hsum

/-- Every horizontal Fourier mode `xFourierCoeff (fun p ↦ (f p : ℂ)) j` of `f : StripL2` belongs
to $L^2(\mathbb{R}; \mathbb{C})$. -/
theorem memLp_xFourierCoeff (j : ℤ) (f : StripL2) :
    MemLp (xFourierCoeff (fun p ↦ (f p : ℂ)) j) 2 (volume : Measure ℝ) := by
  have hmeas : AEStronglyMeasurable (xFourierCoeff (fun p ↦ (f p : ℂ)) j) (volume : Measure ℝ) := by
    rw [funext (xFourierCoeff_eq_integral (fun p ↦ (f p : ℂ)) j)]
    have hf_c : AEStronglyMeasurable (fun p : PeriodicStrip ↦ (f p : ℂ))
        ((volume : Measure Torus2Pi).prod (volume : Measure ℝ)) := by
      simpa only [← Measure.volume_eq_prod] using
        Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)
    have hfour : Continuous (fun p : PeriodicStrip ↦ fourier (-j) p.1) :=
      (map_continuous (fourier (-j))).comp continuous_fst
    exact (((hf_c.mul hfour.aestronglyMeasurable).prod_swap).integral_prod_right').const_mul _
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hf_sq : Integrable (fun p : PeriodicStrip ↦ f p ^ 2)
      ((volume : Measure Torus2Pi).prod (volume : Measure ℝ)) := by
    simpa only [← Measure.volume_eq_prod] using (Lp.memLp f).integrable_sq
  refine ((hf_sq.swap.integral_prod_left).const_mul (2 * Real.pi)⁻¹).mono' (hmeas.norm.pow 2) ?_
  filter_upwards [hasSum_sq_xFourierCoeff_ae f] with y hy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (hy.summable.le_tsum j fun _ _ ↦ sq_nonneg _).trans_eq hy.tsum_eq

private lemma integral_sq_stripL2 (f : StripL2) :
    (∫ p : Torus2Pi × ℝ, f p ^ 2 ∂(volume : Measure Torus2Pi).prod (volume : Measure ℝ)) =
      ‖f‖ ^ 2 := by
  rw [← Measure.volume_eq_prod]
  simpa only [real_inner_self_eq_norm_sq, RCLike.inner_apply, conj_trivial, sq] using
    (L2.inner_def (𝕜 := ℝ) f f).symm

private lemma norm_lp_two_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (u : Lp E 2 μ) :
    ENNReal.ofReal (‖u‖ ^ 2) = ∫⁻ x : α, ‖u x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable u)]
  simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat,
    ENNReal.rpow_inv_rpow two_ne_zero]

/-- Linearity and $L^2$-norm bound for the horizontal mode `Lp` lift of `xFourierCoeff`. -/
theorem memLp_xFourierCoeff_linear_and_bound (j : ℤ) :
    (∀ f g : StripL2,
      (memLp_xFourierCoeff j (f + g)).toLp (xFourierCoeff (fun p ↦ ((f + g : StripL2) p : ℂ)) j) =
        (memLp_xFourierCoeff j f).toLp (xFourierCoeff (fun p ↦ (f p : ℂ)) j) +
          (memLp_xFourierCoeff j g).toLp (xFourierCoeff (fun p ↦ (g p : ℂ)) j)) ∧
    (∀ (c : ℝ) (f : StripL2),
      (memLp_xFourierCoeff j (c • f)).toLp (xFourierCoeff (fun p ↦ ((c • f : StripL2) p : ℂ)) j) =
        c • (memLp_xFourierCoeff j f).toLp (xFourierCoeff (fun p ↦ (f p : ℂ)) j)) ∧
    (∀ f : StripL2,
      ‖(memLp_xFourierCoeff j f).toLp (xFourierCoeff (fun p ↦ (f p : ℂ)) j)‖ ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * ‖f‖) := by
  refine ⟨fun f g ↦ ?_, fun c f ↦ ?_, fun f ↦ ?_⟩
  · rw [Lp.ext_iff]
    filter_upwards [(memLp_xFourierCoeff j (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_xFourierCoeff j f).toLp _) ((memLp_xFourierCoeff j g).toLp _),
      (memLp_xFourierCoeff j f).coeFn_toLp, (memLp_xFourierCoeff j g).coeFn_toLp,
      ae_slice_of_ae_strip (Lp.coeFn_add f g), ae_memLp_slice_haar f, ae_memLp_slice_haar g] with
      y hfg hadd hf hg hxy ⟨hf_m, _⟩ ⟨hg_m, _⟩
    rw [hfg, hadd, Pi.add_apply, hf, hg, xFourierCoeff_def, xFourierCoeff_def, xFourierCoeff_def]
    have hv : (fun x : Torus2Pi ↦ (((f + g : StripL2) (x, y) : ℝ) : ℂ)) =ᵐ[volume]
        fun x : Torus2Pi ↦ (f (x, y) : ℂ) + (g (x, y) : ℂ) := by
      filter_upwards [hxy] with x hx; rw [hx, Pi.add_apply, Complex.ofReal_add]
    rw [congrFun (fourierCoeff_congr_ae (ae_haar_of_ae_volume_torus hv)) j]
    exact congrFun
      (fourierCoeff.add (hf_m.integrable one_le_two) (hg_m.integrable one_le_two)) j
  · rw [Lp.ext_iff]
    filter_upwards [(memLp_xFourierCoeff j (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_xFourierCoeff j f).toLp _),
      (memLp_xFourierCoeff j f).coeFn_toLp, ae_slice_of_ae_strip (Lp.coeFn_smul c f)] with
      y hcf hsmul hf hxy
    rw [hcf, hsmul, Pi.smul_apply, hf, Complex.real_smul,
      xFourierCoeff_eq_integral, xFourierCoeff_eq_integral]
    have hint : (∫ x : Torus2Pi, (((c • f : StripL2) (x, y) : ℝ) : ℂ) * fourier (-j) x) =
        (c : ℂ) * ∫ x : Torus2Pi, (f (x, y) : ℂ) * fourier (-j) x := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hxy] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
    rw [hint]; ring
  · set u := (memLp_xFourierCoeff j f).toLp (xFourierCoeff (fun p ↦ (f p : ℂ)) j)
    have hf_sq : Integrable (fun p : PeriodicStrip ↦ f p ^ 2)
        ((volume : Measure Torus2Pi).prod (volume : Measure ℝ)) := by
      simpa only [← Measure.volume_eq_prod] using (Lp.memLp f).integrable_sq
    have hdom : Integrable (fun y : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ x : Torus2Pi, f (x, y) ^ 2)
        (volume : Measure ℝ) := (hf_sq.swap.integral_prod_left).const_mul (2 * Real.pi)⁻¹
    have hnonneg : 0 ≤ᵐ[volume] fun y : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ x : Torus2Pi, f (x, y) ^ 2 :=
      Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have h1 : (∫⁻ y : ℝ, ‖u y‖ₑ ^ (2 : ℝ)) ≤
        ∫⁻ y : ℝ, ENNReal.ofReal ((2 * Real.pi)⁻¹ * ∫ x : Torus2Pi, f (x, y) ^ 2) := by
      refine lintegral_mono_ae ?_
      filter_upwards [(memLp_xFourierCoeff j f).coeFn_toLp, hasSum_sq_xFourierCoeff_ae f]
        with y hy hsum
      rw [hy, ← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        ((hsum.summable.le_tsum j fun _ _ ↦ sq_nonneg _).trans_eq hsum.tsum_eq)
    rw [← norm_lp_two_sq u, ← ofReal_integral_eq_lintegral_ofReal hdom hnonneg, integral_const_mul,
      ← integral_prod_symm _ hf_sq, integral_sq_stripL2 f] at h1
    have hlint : ENNReal.ofReal (‖u‖ ^ 2) ≤
        ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹ * ‖f‖) ^ 2) := by
      simpa only [mul_pow, inv_pow, Real.sq_sqrt Real.two_pi_pos.le] using h1
    exact (abs_le_of_sq_le_sq' ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hlint)
      (by positivity)).2

/-- Continuous $\mathbb{R}$-linear extraction $f \mapsto a_j \in L^2(\mathbb{R}; \mathbb{C})$ of
the $j$-th horizontal Fourier mode of $f \in L^2(\mathbb{T} \times \mathbb{R}; \mathbb{R})$. -/
def stripModeCLM (j : ℤ) : StripL2 →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_xFourierCoeff j f).toLp (xFourierCoeff (fun p ↦ (f p : ℂ)) j)
      map_add' := (memLp_xFourierCoeff_linear_and_bound j).1
      map_smul' := fun c f ↦ by
        simpa only [RingHom.id_apply] using (memLp_xFourierCoeff_linear_and_bound j).2.1 c f }
    (Real.sqrt (2 * Real.pi))⁻¹
    (memLp_xFourierCoeff_linear_and_bound j).2.2

/-- Pointwise a.e. characterization of `stripModeCLM j f` via `xFourierCoeff`. -/
theorem coeFn_stripModeCLM (j : ℤ) (f : StripL2) :
    (stripModeCLM j f : ℝ → ℂ) =ᵐ[volume] xFourierCoeff (fun p ↦ (f p : ℂ)) j :=
  (memLp_xFourierCoeff j f).coeFn_toLp

/-- Operator norm bound $\|a_j\|_{L^2(\mathbb{R})} \le (2\pi)^{-1/2} \|f\|_{L^2}$ for horizontal
Fourier modes. -/
theorem norm_stripModeCLM_le (j : ℤ) (f : StripL2) :
    ‖stripModeCLM j f‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ‖f‖ :=
  (memLp_xFourierCoeff_linear_and_bound j).2.2 f

/-- Reality conjugate symmetry $a_{-j}(y) = \overline{a_j(y)}$ a.e. for $f \in \mathrm{StripL2}$. -/
theorem coeFn_stripModeCLM_neg (j : ℤ) (f : StripL2) :
    (stripModeCLM (-j) f : ℝ → ℂ) =ᵐ[volume] fun y ↦ starRingEnd ℂ (stripModeCLM j f y) := by
  filter_upwards [coeFn_stripModeCLM (-j) f, coeFn_stripModeCLM j f] with y hneg hpos
  rw [hneg, hpos, conj_xFourierCoeff_ofReal]

/-- Norm symmetry $\|a_{-j}\|_{L^2(\mathbb{R})} = \|a_j\|_{L^2(\mathbb{R})}$ for
$f \in \mathrm{StripL2}$. -/
@[simp] theorem norm_stripModeCLM_neg (j : ℤ) (f : StripL2) :
    ‖stripModeCLM (-j) f‖ = ‖stripModeCLM j f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  exact congrArg ENNReal.toReal
    ((eLpNorm_congr_ae (coeFn_stripModeCLM_neg j f)).trans
      (eLpNorm_conj (stripModeCLM j f) 2 volume))

/-- The $0$-th horizontal mode $a_0(y)$ of a real strip function has zero imaginary part a.e. -/
theorem im_stripModeCLM_zero (f : StripL2) :
    ∀ᵐ y ∂volume, (stripModeCLM 0 f y).im = 0 := by
  filter_upwards [coeFn_stripModeCLM_neg 0 f] with y hy
  rw [neg_zero] at hy
  exact Complex.conj_eq_iff_im.mp hy.symm

/-! ### 2. Parseval Identities and Mode Extensionality on `StripL2` -/

private lemma tsum_lintegral_stripModeCLM_sq (f : StripL2) :
    (∑' j : ℤ, ENNReal.ofReal (‖stripModeCLM j f‖ ^ 2)) =
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * ‖f‖ ^ 2) := by
  simp_rw [norm_lp_two_sq]
  rw [← lintegral_tsum fun j ↦
    ((Lp.aestronglyMeasurable (stripModeCLM j f)).eNorm.pow_const (2 : ℝ))]
  have hae_all : ∀ᵐ y ∂(volume : Measure ℝ),
      ∀ j : ℤ, stripModeCLM j f y = xFourierCoeff (fun p ↦ (f p : ℂ)) j y :=
    ae_all_iff.mpr fun j ↦ coeFn_stripModeCLM j f
  have hcongr : (∫⁻ y : ℝ, ∑' j : ℤ, ‖stripModeCLM j f y‖ₑ ^ (2 : ℝ)) =
      ∫⁻ y : ℝ, ENNReal.ofReal ((2 * Real.pi)⁻¹ * ∫ x : Torus2Pi, f (x, y) ^ 2) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_all, hasSum_sq_xFourierCoeff_ae f] with y hy hsum
    have hterm : ∀ j : ℤ, ‖stripModeCLM j f y‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (‖xFourierCoeff (fun p ↦ (f p : ℂ)) j y‖ ^ 2) := fun j ↦ by
      rw [hy j, ← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum.summable, hsum.tsum_eq]
  have hf_sq : Integrable (fun p : PeriodicStrip ↦ f p ^ 2)
      ((volume : Measure Torus2Pi).prod (volume : Measure ℝ)) := by
    simpa only [← Measure.volume_eq_prod] using (Lp.memLp f).integrable_sq
  have hdom : Integrable (fun y : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ x : Torus2Pi, f (x, y) ^ 2)
      (volume : Measure ℝ) := (hf_sq.swap.integral_prod_left).const_mul (2 * Real.pi)⁻¹
  have hnonneg : 0 ≤ᵐ[volume] fun y : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ x : Torus2Pi, f (x, y) ^ 2 :=
    Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hdom hnonneg, integral_const_mul,
    ← integral_prod_symm _ hf_sq, integral_sq_stripL2 f]

/-- Summability of squared $L^2(\mathbb{R})$ norms $\sum_{j \in \mathbb{Z}} \|a_j\|^2 < \infty$. -/
theorem summable_norm_stripModeCLM_sq (f : StripL2) :
    Summable (fun j : ℤ ↦ ‖stripModeCLM j f‖ ^ 2) := by
  have hne : (∑' j : ℤ, ENNReal.ofReal (‖stripModeCLM j f‖ ^ 2)) ≠ ⊤ :=
    tsum_lintegral_stripModeCLM_sq f ▸ ENNReal.ofReal_ne_top
  simpa only [Real.coe_toNNReal _ (sq_nonneg _)] using
    NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne)

/-- Parseval norm identity $\|f\|_{L^2(\mathbb{T} \times \mathbb{R})}^2 =
2\pi \sum_{j \in \mathbb{Z}} \|a_j\|_{L^2(\mathbb{R})}^2$. -/
theorem norm_stripL2_sq_eq_tsum (f : StripL2) :
    ‖f‖ ^ 2 = 2 * Real.pi * ∑' j : ℤ, ‖stripModeCLM j f‖ ^ 2 := by
  have h := tsum_lintegral_stripModeCLM_sq f
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (summable_norm_stripModeCLM_sq f)] at h
  have hreal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (by positivity)] at hreal
  rw [hreal, mul_inv_cancel_left₀ Real.two_pi_pos.ne']

private lemma re_inner_stripModeCLM_eq_quarter (f g : StripL2) (j : ℤ) :
    (⟪stripModeCLM j f, stripModeCLM j g⟫_ℂ).re =
      4⁻¹ * (‖stripModeCLM j (f + g)‖ ^ 2 - ‖stripModeCLM j (f - g)‖ ^ 2) := by
  have h1 := norm_add_sq (𝕜 := ℂ) (stripModeCLM j f) (stripModeCLM j g)
  have h2 := norm_sub_sq (𝕜 := ℂ) (stripModeCLM j f) (stripModeCLM j g)
  rw [RCLike.re_to_complex] at h1 h2
  rw [map_add, map_sub]; linarith

/-- Summability of the modewise real inner products $\mathrm{Re}\langle a_j, b_j \rangle$. -/
theorem summable_re_inner_stripModeCLM (f g : StripL2) :
    Summable (fun j : ℤ ↦ (⟪stripModeCLM j f, stripModeCLM j g⟫_ℂ).re) := by
  simp_rw [re_inner_stripModeCLM_eq_quarter f g]
  exact ((summable_norm_stripModeCLM_sq (f + g)).sub
    (summable_norm_stripModeCLM_sq (f - g))).mul_left 4⁻¹

/-- Parseval inner-product identity $\langle f, g \rangle_{L^2} =
2\pi \sum_{j \in \mathbb{Z}} \mathrm{Re}\langle a_j, b_j \rangle_{L^2(\mathbb{R})}$. -/
theorem inner_stripL2_eq_tsum (f g : StripL2) :
    ⟪f, g⟫_ℝ = 2 * Real.pi * ∑' j : ℤ, (⟪stripModeCLM j f, stripModeCLM j g⟫_ℂ).re := by
  have hpol : ⟪f, g⟫_ℝ = 4⁻¹ * (‖f + g‖ ^ 2 - ‖f - g‖ ^ 2) := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  simp_rw [re_inner_stripModeCLM_eq_quarter f g, tsum_mul_left,
    (summable_norm_stripModeCLM_sq (f + g)).tsum_sub (summable_norm_stripModeCLM_sq (f - g)),
    hpol, norm_stripL2_sq_eq_tsum (f + g), norm_stripL2_sq_eq_tsum (f - g)]
  ring

/-- Mode extensionality on `StripL2`: two elements with identical horizontal Fourier modes
coincide. -/
theorem stripL2_ext_modes {f g : StripL2} (h : ∀ j : ℤ, stripModeCLM j f = stripModeCLM j g) :
    f = g := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  refine sq_eq_zero_iff.mp ?_
  rw [norm_stripL2_sq_eq_tsum (f - g)]
  simp [map_sub, h]

/-! ### 3. Single-Band Embeddings and Orthogonal Mode Synthesis `stripOfModes` -/

private lemma norm_re_mul_fourier_le (m : ℤ) (w : ℂ) (x : Torus2Pi) :
    ‖(w * fourier m x).re‖ ≤ ‖w‖ := by
  rw [Real.norm_eq_abs]
  calc |(w * fourier m x).re|
      ≤ ‖w * fourier m x‖ := Complex.abs_re_le_norm _
    _ = ‖w‖ * ‖fourier m x‖ := norm_mul _ _
    _ = ‖w‖ := by rw [fourier_apply, Circle.norm_coe, mul_one]

/-- For any $m \in \mathbb{Z}$ and $a \in L^2(\mathbb{R}; \mathbb{C})$, the modulated real profile
$z \mapsto \mathrm{Re}(a(z_2) e^{i m z_1})$ belongs to `StripL2`. -/
theorem memLp_re_mul_fourier (m : ℤ) (a : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun z : PeriodicStrip ↦ (a z.2 * fourier m z.1).re) 2
      (volume : Measure PeriodicStrip) := by
  have ha_snd : MemLp (fun z : PeriodicStrip ↦ a z.2) 2 (volume : Measure PeriodicStrip) := by
    rw [Measure.volume_eq_prod]; exact (Lp.memLp a).comp_snd (volume : Measure Torus2Pi)
  have hfour : Continuous (fun z : PeriodicStrip ↦ fourier m z.1) :=
    (map_continuous (fourier m)).comp continuous_fst
  refine ha_snd.norm.mono' (Complex.reCLM.continuous.comp_aestronglyMeasurable
    (ha_snd.aestronglyMeasurable.mul hfour.aestronglyMeasurable))
    (Eventually.of_forall fun z ↦ norm_re_mul_fourier_le m (a z.2) z.1)

/-- Linearity and $L^2$-norm bound for the modulated real profile lift `memLp_re_mul_fourier`. -/
theorem memLp_re_mul_fourier_linear_and_bound (m : ℤ) :
    (∀ a b : Lp ℂ 2 (volume : Measure ℝ),
      (memLp_re_mul_fourier m (a + b)).toLp
          (fun z : PeriodicStrip ↦ ((a + b : Lp ℂ 2 (volume : Measure ℝ)) z.2 * fourier m z.1).re) =
        (memLp_re_mul_fourier m a).toLp (fun z : PeriodicStrip ↦ (a z.2 * fourier m z.1).re) +
          (memLp_re_mul_fourier m b).toLp (fun z : PeriodicStrip ↦ (b z.2 * fourier m z.1).re)) ∧
    (∀ (c : ℝ) (a : Lp ℂ 2 (volume : Measure ℝ)),
      (memLp_re_mul_fourier m (c • a)).toLp
          (fun z : PeriodicStrip ↦ ((c • a : Lp ℂ 2 (volume : Measure ℝ)) z.2 * fourier m z.1).re) =
        c • (memLp_re_mul_fourier m a).toLp
          (fun z : PeriodicStrip ↦ (a z.2 * fourier m z.1).re)) ∧
    (∀ a : Lp ℂ 2 (volume : Measure ℝ),
      ‖((memLp_re_mul_fourier m a).toLp
          (fun z : PeriodicStrip ↦ (a z.2 * fourier m z.1).re) : StripL2)‖ ≤
        Real.sqrt (2 * Real.pi) * ‖a‖) := by
  refine ⟨fun a b ↦ ?_, fun c a ↦ ?_, fun a ↦ ?_⟩
  · rw [Lp.ext_iff]
    filter_upwards [(memLp_re_mul_fourier m (a + b)).coeFn_toLp,
      Lp.coeFn_add ((memLp_re_mul_fourier m a).toLp _) ((memLp_re_mul_fourier m b).toLp _),
      (memLp_re_mul_fourier m a).coeFn_toLp, (memLp_re_mul_fourier m b).coeFn_toLp,
      ae_strip_of_ae_y (Lp.coeFn_add a b)] with z hab hadd ha hb hz
    rw [hab, hadd, Pi.add_apply, ha, hb, hz, Pi.add_apply, add_mul, Complex.add_re]
  · rw [Lp.ext_iff]
    filter_upwards [(memLp_re_mul_fourier m (c • a)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_re_mul_fourier m a).toLp _),
      (memLp_re_mul_fourier m a).coeFn_toLp,
      ae_strip_of_ae_y (Lp.coeFn_smul c a)] with z hca hsmul ha hz
    rw [hca, hsmul, Pi.smul_apply, smul_eq_mul, ha, hz, Pi.smul_apply, Complex.real_smul,
      mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · set u : StripL2 :=
      (memLp_re_mul_fourier m a).toLp (fun z : PeriodicStrip ↦ (a z.2 * fourier m z.1).re)
    have hle1 : (∫⁻ z : PeriodicStrip, ‖u z‖ₑ ^ (2 : ℝ)) ≤
        ∫⁻ z : PeriodicStrip, ‖a z.2‖ₑ ^ (2 : ℝ) := by
      refine lintegral_mono_ae ?_
      filter_upwards [(memLp_re_mul_fourier m a).coeFn_toLp] with z hz
      rw [hz]
      exact ENNReal.rpow_le_rpow
        (by simpa only [← ofReal_norm] using
          ENNReal.ofReal_le_ofReal (norm_re_mul_fourier_le m (a z.2) z.1))
        two_pos.le
    have hprod : (∫⁻ z : PeriodicStrip, ‖a z.2‖ₑ ^ (2 : ℝ)) =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * ‖a‖) ^ 2) := by
      rw [Measure.volume_eq_prod,
        lintegral_prod _ ((Lp.aestronglyMeasurable a).comp_snd.eNorm.pow_const (2 : ℝ))]
      simp only [lintegral_const, volume_torus2Pi_univ, ← norm_lp_two_sq a,
        mul_pow, Real.sq_sqrt Real.two_pi_pos.le, ENNReal.ofReal_mul Real.two_pi_pos.le]
      exact mul_comm _ _
    rw [← norm_lp_two_sq u, hprod] at hle1
    exact (abs_le_of_sq_le_sq' ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hle1)
      (by positivity)).2

/-- Continuous $\mathbb{R}$-linear modulated embedding $a \mapsto (z \mapsto
\mathrm{Re}(a(z_2) e^{i m z_1}))$ into `StripL2`. -/
def embedFourierCLM (m : ℤ) : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] StripL2 :=
  LinearMap.mkContinuous
    { toFun := fun a ↦
        (memLp_re_mul_fourier m a).toLp (fun z : PeriodicStrip ↦ (a z.2 * fourier m z.1).re)
      map_add' := (memLp_re_mul_fourier_linear_and_bound m).1
      map_smul' := fun c a ↦ by
        simpa only [RingHom.id_apply] using (memLp_re_mul_fourier_linear_and_bound m).2.1 c a }
    (Real.sqrt (2 * Real.pi))
    (memLp_re_mul_fourier_linear_and_bound m).2.2

private lemma coeFn_embedFourierCLM (m : ℤ) (a : Lp ℂ 2 (volume : Measure ℝ)) :
    (embedFourierCLM m a : PeriodicStrip → ℝ) =ᵐ[volume]
      fun z : PeriodicStrip ↦ (a z.2 * fourier m z.1).re :=
  (memLp_re_mul_fourier m a).coeFn_toLp

/-- Continuous $\mathbb{R}$-linear horizontal mode-$0$ embedding
$a \mapsto (z \mapsto \mathrm{Re}(a(z_2)))$ from $L^2(\mathbb{R}; \mathbb{C})$ into `StripL2`. -/
def embedModeZeroCLM : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] StripL2 :=
  embedFourierCLM 0

/-- Definitional characterization of `embedModeZeroCLM` as `embedFourierCLM 0`. -/
lemma embedModeZeroCLM_def : embedModeZeroCLM = embedFourierCLM 0 := rfl

/-- Pointwise a.e. formula `(embedModeZeroCLM a) z = (a z.2).re`. -/
theorem coeFn_embedModeZeroCLM (a : Lp ℂ 2 (volume : Measure ℝ)) :
    (embedModeZeroCLM a : PeriodicStrip → ℝ) =ᵐ[volume] fun z ↦ (a z.2).re := by
  filter_upwards [coeFn_embedFourierCLM 0 a] with z hz
  rw [embedModeZeroCLM_def, hz, fourier_zero, mul_one]

private lemma ae_stripModeCLM_embedModeZeroCLM (j : ℤ) (a : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ᵐ y ∂volume,
      stripModeCLM j (embedModeZeroCLM a) y = if j = 0 then ((a y).re : ℂ) else 0 := by
  filter_upwards [coeFn_stripModeCLM j (embedModeZeroCLM a),
    ae_slice_of_ae_strip (coeFn_embedModeZeroCLM a)] with y hy hslice
  rw [hy, xFourierCoeff_def]
  have hv : (fun x : Torus2Pi ↦ ((embedModeZeroCLM a (x, y) : ℝ) : ℂ)) =ᵐ[volume]
      fun _ : Torus2Pi ↦ ((a y).re : ℂ) := by
    filter_upwards [hslice] with x hx; rw [hx]
  rw [congrFun (fourierCoeff_congr_ae (ae_haar_of_ae_volume_torus hv)) j,
    congrFun (fourierCoeff_const ((a y).re : ℂ)) j]
  simp [Pi.single_apply]

/-- Extracting mode $0$ from `embedModeZeroCLM a` recovers `a` whenever $\mathrm{Im}(a) = 0$ a.e. -/
theorem stripModeCLM_embedModeZeroCLM_zero_of_im_zero {a : Lp ℂ 2 (volume : Measure ℝ)}
    (ha : ∀ᵐ y ∂volume, (a y).im = 0) :
    stripModeCLM 0 (embedModeZeroCLM a) = a := by
  rw [Lp.ext_iff]
  filter_upwards [ae_stripModeCLM_embedModeZeroCLM 0 a, ha] with y hy him
  rw [hy, ite_eq_left rfl]
  exact Complex.ext rfl him.symm

/-- Nonzero horizontal Fourier modes of `embedModeZeroCLM a` vanish identically. -/
theorem stripModeCLM_embedModeZeroCLM_ne_zero {j : ℤ} (hj : j ≠ 0)
    (a : Lp ℂ 2 (volume : Measure ℝ)) :
    stripModeCLM j (embedModeZeroCLM a) = 0 := by
  rw [Lp.ext_iff]
  filter_upwards [ae_stripModeCLM_embedModeZeroCLM j a, Lp.coeFn_zero ℂ 2 volume] with y hy hz
  rw [hy, hz, Pi.zero_apply, ite_eq_right hj]

/-- Squared $L^2$ norm of `embedModeZeroCLM a` for real-valued profiles
($\mathrm{Im}(a) = 0$ a.e.). -/
theorem norm_embedModeZeroCLM_sq_of_im_zero {a : Lp ℂ 2 (volume : Measure ℝ)}
    (ha : ∀ᵐ y ∂volume, (a y).im = 0) :
    ‖embedModeZeroCLM a‖ ^ 2 = 2 * Real.pi * ‖a‖ ^ 2 := by
  rw [norm_stripL2_sq_eq_tsum (embedModeZeroCLM a),
    tsum_eq_single 0 fun j hj ↦ by simp [stripModeCLM_embedModeZeroCLM_ne_zero hj a],
    stripModeCLM_embedModeZeroCLM_zero_of_im_zero ha]

/-- Continuous $\mathbb{R}$-linear single-band embedding `embedModePosCLM k` into `StripL2`:
equals `embedModeZeroCLM` at $k = 0$ and $a \mapsto (z \mapsto 2\,\mathrm{Re}(a(z_2) e^{i k z_1}))$
for $k \ge 1$. -/
def embedModePosCLM (k : ℕ) : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] StripL2 :=
  match k with
  | 0 => embedModeZeroCLM
  | n + 1 => (2 : ℝ) • embedFourierCLM ((n + 1 : ℕ) : ℤ)

/-- At $k = 0$, `embedModePosCLM 0` coincides with `embedModeZeroCLM`. -/
@[simp, grind =] theorem embedModePosCLM_zero : embedModePosCLM 0 = embedModeZeroCLM := rfl

/-- At $k = n + 1$, `embedModePosCLM (n + 1)` equals `2 • embedFourierCLM (n + 1)`. -/
lemma embedModePosCLM_succ (n : ℕ) :
    embedModePosCLM (n + 1) = (2 : ℝ) • embedFourierCLM ((n + 1 : ℕ) : ℤ) := rfl

/-- Pointwise a.e. formula `(embedModePosCLM k a) z = 2 * (a z.2 * fourier (k : ℤ) z.1).re`
for $k \neq 0$. -/
theorem coeFn_embedModePosCLM {k : ℕ} (hk : k ≠ 0) (a : Lp ℂ 2 (volume : Measure ℝ)) :
    (embedModePosCLM k a : PeriodicStrip → ℝ) =ᵐ[volume]
      fun z ↦ 2 * (a z.2 * fourier (k : ℤ) z.1).re := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [embedModePosCLM_succ, smul_apply]
  filter_upwards [Lp.coeFn_smul (2 : ℝ) (embedFourierCLM ((n + 1 : ℕ) : ℤ) a),
    coeFn_embedFourierCLM ((n + 1 : ℕ) : ℤ) a] with z hsm hz
  rw [hsm, Pi.smul_apply, smul_eq_mul, hz]

private lemma ae_xFourierCoeff_embedModePosCLM {k : ℕ} (hk : k ≠ 0) (j : ℤ)
    (a : Lp ℂ 2 (volume : Measure ℝ)) :
    ∀ᵐ y ∂(volume : Measure ℝ),
      stripModeCLM j (embedModePosCLM k a) y =
        (if j = (k : ℤ) then a y else 0) +
          if j = -(k : ℤ) then starRingEnd ℂ (a y) else 0 := by
  filter_upwards [coeFn_stripModeCLM j (embedModePosCLM k a),
    ae_slice_of_ae_strip (coeFn_embedModePosCLM hk a)] with y hy hslice
  rw [hy, xFourierCoeff_def]
  have hv : (fun x : Torus2Pi ↦ ((embedModePosCLM k a (x, y) : ℝ) : ℂ)) =ᵐ[volume]
      (fun x : Torus2Pi ↦ a y * fourier (k : ℤ) x) +
        fun x : Torus2Pi ↦ starRingEnd ℂ (a y) * fourier (-(k : ℤ)) x := by
    filter_upwards [hslice] with x hx
    have hc := (Complex.add_conj (a y * fourier (k : ℤ) x)).symm
    rw [map_mul, ← fourier_neg] at hc
    simpa only [hx, Pi.add_apply, Complex.ofReal_mul, Complex.ofReal_ofNat] using hc
  have hi (m : ℤ) (c : ℂ) : Integrable (fun x : Torus2Pi ↦ c * fourier m x)
      AddCircle.haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport
      (continuous_const.mul (map_continuous (fourier m))) (HasCompactSupport.of_compactSpace _)
  rw [congrFun (fourierCoeff_congr_ae (ae_haar_of_ae_volume_torus hv)) j,
    congrFun (fourierCoeff.add (hi (k : ℤ) (a y)) (hi (-(k : ℤ)) (starRingEnd ℂ (a y)))) j,
    Pi.add_apply, fourierCoeff.const_mul, fourierCoeff.const_mul,
    congrFun (fourierCoeff_fourier (k : ℤ)) j, congrFun (fourierCoeff_fourier (-(k : ℤ))) j]
  simp [Pi.single_apply]

/-- Positive mode-$k$ extraction from `embedModePosCLM k a` ($k \neq 0$) recovers `a`. -/
theorem stripModeCLM_embedModePosCLM_pos {k : ℕ} (hk : k ≠ 0) (a : Lp ℂ 2 (volume : Measure ℝ)) :
    stripModeCLM (k : ℤ) (embedModePosCLM k a) = a := by
  rw [Lp.ext_iff]
  have hne : (k : ℤ) ≠ -(k : ℤ) := by omega
  filter_upwards [ae_xFourierCoeff_embedModePosCLM hk (k : ℤ) a] with y hy
  rw [hy, ite_eq_left rfl, ite_eq_right hne, add_zero]

/-- Negative mode-$(-k)$ extraction from `embedModePosCLM k a` ($k \neq 0$) recovers $\overline{a}$
almost everywhere. -/
theorem stripModeCLM_embedModePosCLM_neg {k : ℕ} (hk : k ≠ 0) (a : Lp ℂ 2 (volume : Measure ℝ)) :
    (stripModeCLM (-(k : ℤ)) (embedModePosCLM k a) : ℝ → ℂ) =ᵐ[volume]
      fun y ↦ starRingEnd ℂ (a y) := by
  have h := coeFn_stripModeCLM_neg (k : ℤ) (embedModePosCLM k a)
  rwa [stripModeCLM_embedModePosCLM_pos hk a] at h

/-- Modes $j$ with $|j| \neq k$ of `embedModePosCLM k a` ($k \neq 0$) vanish identically. -/
theorem stripModeCLM_embedModePosCLM_other {k : ℕ} (hk : k ≠ 0) {j : ℤ} (hj : j.natAbs ≠ k)
    (a : Lp ℂ 2 (volume : Measure ℝ)) :
    stripModeCLM j (embedModePosCLM k a) = 0 := by
  rw [Lp.ext_iff]
  have hne1 : j ≠ (k : ℤ) := fun h ↦ hj (by omega)
  have hne2 : j ≠ -(k : ℤ) := fun h ↦ hj (by omega)
  filter_upwards [ae_xFourierCoeff_embedModePosCLM hk j a, Lp.coeFn_zero ℂ 2 volume] with y hy hz
  rw [hy, hz, Pi.zero_apply, ite_eq_right hne1, ite_eq_right hne2, add_zero]

/-- Exact squared $L^2$ norm
$\|\mathrm{embedModePosCLM}\;k\;a\|_{L^2}^2 = 4\pi \|a\|_{L^2(\mathbb{R})}^2$ for $k \neq 0$. -/
theorem norm_embedModePosCLM_sq {k : ℕ} (hk : k ≠ 0) (a : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖embedModePosCLM k a‖ ^ 2 = 4 * Real.pi * ‖a‖ ^ 2 := by
  have hne : (-(k : ℤ)) ≠ (k : ℤ) := by omega
  let s : Finset ℤ := {(k : ℤ), -(k : ℤ)}
  rw [norm_stripL2_sq_eq_tsum (embedModePosCLM k a),
    tsum_eq_sum (s := s) fun j hj ↦ by
      have h1 : j ≠ (k : ℤ) := fun h ↦ hj (by simp [s, h])
      have h2 : j ≠ -(k : ℤ) := fun h ↦ hj (by simp [s, h])
      have hnat : j.natAbs ≠ k := by omega
      simp [stripModeCLM_embedModePosCLM_other hk hnat a]]
  rw [Finset.sum_pair hne.symm, norm_stripModeCLM_neg, stripModeCLM_embedModePosCLM_pos hk a]
  ring

/-- $L^\infty$ bound $\|\mathrm{embedModePosCLM}\;k\;a\|_{L^\infty} \le 2 \|a\|_{L^\infty}$ for
$k \neq 0$. -/
theorem eLpNorm_embedModePosCLM_top_le {k : ℕ} (hk : k ≠ 0) (a : Lp ℂ 2 (volume : Measure ℝ)) :
    eLpNorm (embedModePosCLM k a) ⊤ volume ≤ 2 * eLpNorm a ⊤ volume := by
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _),
    eLpNorm_exponent_top (Lp.aestronglyMeasurable a)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [coeFn_embedModePosCLM hk a,
    ae_strip_of_ae_y (ae_le_eLpNormEssSup (f := (a : ℝ → ℂ)) (μ := volume))] with z hz hza
  have hpt : ‖embedModePosCLM k a z‖ ≤ 2 * ‖a z.2‖ := by
    rw [hz, norm_mul, Real.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (norm_re_mul_fourier_le (k : ℤ) (a z.2) z.1) zero_le_two
  calc ‖embedModePosCLM k a z‖ₑ
      = ENNReal.ofReal ‖embedModePosCLM k a z‖ := by rw [ofReal_norm]
    _ ≤ ENNReal.ofReal (2 * ‖a z.2‖) := ENNReal.ofReal_le_ofReal hpt
    _ = 2 * ‖a z.2‖ₑ := by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ofReal_norm]
    _ ≤ 2 * eLpNormEssSup a volume := by gcongr

/-- Conjugate-symmetry and $\ell^2$-summability condition characterizing horizontal Fourier mode
sequences of real `StripL2` functions. -/
def IsConjSymmModes (a : ℤ → Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  (∀ j : ℤ, (a (-j) : ℝ → ℂ) =ᵐ[volume] fun y ↦ starRingEnd ℂ (a j y)) ∧
    Summable (fun j : ℤ ↦ ‖a j‖ ^ 2)

/-- Unfolding equivalence for `IsConjSymmModes`. -/
@[simp, grind =] lemma isConjSymmModes_iff {a : ℤ → Lp ℂ 2 (volume : Measure ℝ)} :
    IsConjSymmModes a ↔
      (∀ j : ℤ, (a (-j) : ℝ → ℂ) =ᵐ[volume] fun y ↦ starRingEnd ℂ (a j y)) ∧
        Summable (fun j : ℤ ↦ ‖a j‖ ^ 2) := Iff.rfl

/-- Orthogonal synthesis reconstructing a real strip field from a mode sequence via
$\sum_{k \in \mathbb{N}} \mathrm{embedModePosCLM}\;k\;(a_k)$. -/
def stripOfModes (a : ℤ → Lp ℂ 2 (volume : Measure ℝ)) : StripL2 :=
  ∑' k : ℕ, embedModePosCLM k (a (k : ℤ))

/-- Definitional formula for `stripOfModes`. -/
lemma stripOfModes_def (a : ℤ → Lp ℂ 2 (volume : Measure ℝ)) :
    stripOfModes a = ∑' k : ℕ, embedModePosCLM k (a (k : ℤ)) := rfl

private lemma stripModeCLM_embedModePosCLM_eq_zero_of_natAbs_ne {k : ℕ} {j : ℤ}
    (hj : j.natAbs ≠ k) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    stripModeCLM j (embedModePosCLM k u) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact stripModeCLM_embedModeZeroCLM_ne_zero (Int.natAbs_ne_zero.mp hj) u
  · exact stripModeCLM_embedModePosCLM_other hk hj u

private lemma inner_embedModePosCLM_of_ne {k l : ℕ} (hkl : k ≠ l)
    (u v : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪embedModePosCLM k u, embedModePosCLM l v⟫_ℝ = 0 := by
  rw [inner_stripL2_eq_tsum]
  have hzero : ∀ j : ℤ,
      (⟪stripModeCLM j (embedModePosCLM k u), stripModeCLM j (embedModePosCLM l v)⟫_ℂ).re = 0 :=
    fun j ↦ by
      by_cases hjk : j.natAbs = k
      · simp [stripModeCLM_embedModePosCLM_eq_zero_of_natAbs_ne (hjk ▸ hkl) v]
      · simp [stripModeCLM_embedModePosCLM_eq_zero_of_natAbs_ne hjk u]
  simp [hzero]

private lemma norm_sum_sq_of_pairwise_orthogonal {v : ℕ → StripL2}
    (horth : Pairwise (fun k l ↦ ⟪v k, v l⟫_ℝ = 0)) (s : Finset ℕ) :
    ‖∑ k ∈ s, v k‖ ^ 2 = ∑ k ∈ s, ‖v k‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, norm_add_sq_real, ih, inner_sum]
    have h0 : ∑ k ∈ t, ⟪v a, v k⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun k hkt ↦ horth (fun h ↦ hat (h ▸ hkt))
    rw [h0, mul_zero, add_zero]

private lemma summable_of_pairwise_orthogonal {v : ℕ → StripL2}
    (horth : Pairwise (fun k l ↦ ⟪v k, v l⟫_ℝ = 0))
    (hsq : Summable (fun k : ℕ ↦ ‖v k‖ ^ 2)) :
    Summable v := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hsq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s, fun t hts ↦ ?_⟩
  have ht := hs t hts
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    ← norm_sum_sq_of_pairwise_orthogonal horth t] at ht
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ht

private lemma im_zero_of_isConjSymmModes {a : ℤ → Lp ℂ 2 (volume : Measure ℝ)}
    (ha : IsConjSymmModes a) :
    ∀ᵐ y ∂volume, (a 0 y).im = 0 := by
  have h0 := ha.1 0; rw [neg_zero] at h0
  filter_upwards [h0] with y hy
  exact Complex.conj_eq_iff_im.mp hy.symm

/-- Unconditional $L^2$ convergence of the horizontal band series to `stripOfModes a` under
`IsConjSymmModes a`. -/
theorem hasSum_stripOfModes {a : ℤ → Lp ℂ 2 (volume : Measure ℝ)} (ha : IsConjSymmModes a) :
    HasSum (fun k : ℕ ↦ embedModePosCLM k (a (k : ℤ))) (stripOfModes a) := by
  rw [stripOfModes_def]
  refine (summable_of_pairwise_orthogonal
    (fun k l hkl ↦ inner_embedModePosCLM_of_ne hkl _ _) ?_).hasSum
  have hnat : Summable (fun k : ℕ ↦ (4 * Real.pi) * ‖a (k : ℤ)‖ ^ 2) :=
    (ha.2.comp_injective Nat.cast_injective).mul_left (4 * Real.pi)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hnat
  rcases eq_or_ne k 0 with rfl | hk
  · rw [embedModePosCLM_zero, Nat.cast_zero,
      norm_embedModeZeroCLM_sq_of_im_zero (im_zero_of_isConjSymmModes ha)]
    nlinarith [Real.pi_pos, sq_nonneg ‖a 0‖]
  · rw [norm_embedModePosCLM_sq hk]

/-- Extracting the $j$-th horizontal mode of `stripOfModes a` recovers $a_j$ for every
$j \in \mathbb{Z}$. -/
theorem stripModeCLM_stripOfModes {a : ℤ → Lp ℂ 2 (volume : Measure ℝ)}
    (ha : IsConjSymmModes a) (j : ℤ) :
    stripModeCLM j (stripOfModes a) = a j := by
  have hsum := (stripModeCLM j).hasSum (hasSum_stripOfModes ha)
  have hterm : (fun k : ℕ ↦ stripModeCLM j (embedModePosCLM k (a (k : ℤ)))) =
      fun k : ℕ ↦ if k = j.natAbs then a j else 0 := funext fun k ↦ by
    split_ifs with hkj
    · subst hkj
      rcases lt_trichotomy j 0 with hjneg | rfl | hjpos
      · have hk : j.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hjneg.ne
        have hcast : -((j.natAbs : ℤ)) = j := by omega
        rw [Lp.ext_iff]
        have h1 := stripModeCLM_embedModePosCLM_neg hk (a (j.natAbs : ℤ))
        have h2 := ha.1 (j.natAbs : ℤ)
        rw [hcast] at h1 h2
        exact h1.trans h2.symm
      · simp [stripModeCLM_embedModeZeroCLM_zero_of_im_zero (im_zero_of_isConjSymmModes ha)]
      · have hk : j.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hjpos.ne'
        simpa only [Int.natAbs_of_nonneg hjpos.le] using
          stripModeCLM_embedModePosCLM_pos hk (a (j.natAbs : ℤ))
    · exact stripModeCLM_embedModePosCLM_eq_zero_of_natAbs_ne (Ne.symm hkj) (a (k : ℤ))
  rw [hterm] at hsum
  exact hsum.unique (hasSum_ite_eq j.natAbs (a j))

/-- Parseval identity for orthogonal mode synthesis:
$\|\mathrm{stripOfModes}\;a\|_{L^2}^2 = 2\pi \sum_{j \in \mathbb{Z}} \|a_j\|_{L^2}^2$. -/
theorem norm_stripOfModes_sq {a : ℤ → Lp ℂ 2 (volume : Measure ℝ)} (ha : IsConjSymmModes a) :
    ‖stripOfModes a‖ ^ 2 = 2 * Real.pi * ∑' j : ℤ, ‖a j‖ ^ 2 := by
  rw [norm_stripL2_sq_eq_tsum (stripOfModes a)]
  simp_rw [stripModeCLM_stripOfModes ha]

private lemma isConjSymmModes_stripModeCLM (f : StripL2) :
    IsConjSymmModes (fun j ↦ stripModeCLM j f) :=
  ⟨fun j ↦ coeFn_stripModeCLM_neg j f, summable_norm_stripModeCLM_sq f⟩

/-- Reconstructing from extracted horizontal Fourier modes recovers any $f \in \mathrm{StripL2}$. -/
@[simp] theorem stripOfModes_stripModeCLM (f : StripL2) :
    stripOfModes (fun j ↦ stripModeCLM j f) = f :=
  stripL2_ext_modes fun j ↦ stripModeCLM_stripOfModes (isConjSymmModes_stripModeCLM f) j

/-! ### 4. Bounded Orthogonal Projections `projZeroL2`, `projNonzeroL2`, `projModeL2` and Bridges -/

/-- Bounded orthogonal projection $\mathbb{P}_0$ onto the zero horizontal Fourier mode in
`StripL2`. -/
def projZeroL2 : StripL2 →L[ℝ] StripL2 :=
  embedModeZeroCLM.comp (stripModeCLM 0)

/-- Bounded orthogonal projection $\mathbb{P}_{\neq} = I - \mathbb{P}_0$ onto nonzero horizontal
Fourier modes in `StripL2`. -/
def projNonzeroL2 : StripL2 →L[ℝ] StripL2 :=
  ContinuousLinearMap.id ℝ StripL2 - projZeroL2

/-- Bounded orthogonal projection $\mathbb{P}_k$ onto the $\pm k$-th horizontal Fourier band in
`StripL2`. -/
def projModeL2 (k : ℕ) : StripL2 →L[ℝ] StripL2 :=
  (embedModePosCLM k).comp (stripModeCLM (k : ℤ))

/-- Definitional formula for `projZeroL2`. -/
lemma projZeroL2_def : projZeroL2 = embedModeZeroCLM.comp (stripModeCLM 0) := rfl

/-- Definitional formula for `projNonzeroL2`. -/
lemma projNonzeroL2_def : projNonzeroL2 = ContinuousLinearMap.id ℝ StripL2 - projZeroL2 := rfl

/-- Definitional formula for `projModeL2`. -/
lemma projModeL2_def (k : ℕ) : projModeL2 k = (embedModePosCLM k).comp (stripModeCLM (k : ℤ)) :=
  rfl

/-- At $k = 0$, `projModeL2 0` coincides with `projZeroL2`. -/
@[simp, grind =] theorem projModeL2_zero : projModeL2 0 = projZeroL2 := rfl

/-- Horizontal Fourier modes of `projZeroL2 f`. -/
theorem stripModeCLM_projZeroL2 (j : ℤ) (f : StripL2) :
    stripModeCLM j (projZeroL2 f) = if j = 0 then stripModeCLM 0 f else 0 := by
  rw [projZeroL2_def, ContinuousLinearMap.comp_apply]
  split_ifs with hj
  · subst hj; exact stripModeCLM_embedModeZeroCLM_zero_of_im_zero (im_stripModeCLM_zero f)
  · exact stripModeCLM_embedModeZeroCLM_ne_zero hj (stripModeCLM 0 f)

/-- Horizontal Fourier modes of `projNonzeroL2 f`. -/
theorem stripModeCLM_projNonzeroL2 (j : ℤ) (f : StripL2) :
    stripModeCLM j (projNonzeroL2 f) = if j = 0 then 0 else stripModeCLM j f := by
  rw [projNonzeroL2_def, sub_apply, ContinuousLinearMap.id_apply, map_sub, stripModeCLM_projZeroL2]
  split_ifs with hj
  · subst hj; exact sub_self _
  · exact sub_zero _

/-- Horizontal Fourier modes of `projModeL2 k f`. -/
theorem stripModeCLM_projModeL2 (k : ℕ) (j : ℤ) (f : StripL2) :
    stripModeCLM j (projModeL2 k f) = if j.natAbs = k then stripModeCLM j f else 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [projModeL2_zero, stripModeCLM_projZeroL2]
    by_cases hj : j = 0
    · subst hj; simp
    · rw [ite_eq_right hj, ite_eq_right (Int.natAbs_ne_zero.mpr hj)]
  · rw [projModeL2_def, ContinuousLinearMap.comp_apply]
    split_ifs with hjk
    · rcases Int.natAbs_eq_iff.mp hjk with rfl | rfl
      · exact stripModeCLM_embedModePosCLM_pos hk (stripModeCLM (k : ℤ) f)
      · rw [Lp.ext_iff]
        exact (stripModeCLM_embedModePosCLM_neg hk (stripModeCLM (k : ℤ) f)).trans
          (coeFn_stripModeCLM_neg (k : ℤ) f).symm
    · exact stripModeCLM_embedModePosCLM_other hk hjk (stripModeCLM (k : ℤ) f)

/-- Shear/non-shear decomposition $\mathbb{P}_0 f + \mathbb{P}_{\neq} f = f$ in `StripL2`. -/
@[simp, grind =] theorem projZeroL2_add_projNonzeroL2 (f : StripL2) :
    projZeroL2 f + projNonzeroL2 f = f :=
  add_sub_cancel (projZeroL2 f) f

/-- Idempotence $\mathbb{P}_0 (\mathbb{P}_0 f) = \mathbb{P}_0 f$ in `StripL2`. -/
@[simp, grind =] theorem projZeroL2_projZeroL2 (f : StripL2) :
    projZeroL2 (projZeroL2 f) = projZeroL2 f :=
  stripL2_ext_modes fun j ↦ by simp only [stripModeCLM_projZeroL2]; split_ifs <;> rfl

/-- Idempotence $\mathbb{P}_{\neq} (\mathbb{P}_{\neq} f) = \mathbb{P}_{\neq} f$ in `StripL2`. -/
@[simp, grind =] theorem projNonzeroL2_projNonzeroL2 (f : StripL2) :
    projNonzeroL2 (projNonzeroL2 f) = projNonzeroL2 f :=
  stripL2_ext_modes fun j ↦ by simp only [stripModeCLM_projNonzeroL2]; split_ifs <;> rfl

/-- Idempotence $\mathbb{P}_k (\mathbb{P}_k f) = \mathbb{P}_k f$ in `StripL2`. -/
@[simp, grind =] theorem projModeL2_projModeL2 (k : ℕ) (f : StripL2) :
    projModeL2 k (projModeL2 k f) = projModeL2 k f :=
  stripL2_ext_modes fun j ↦ by simp only [stripModeCLM_projModeL2]; split_ifs <;> rfl

/-- Mutual annihilation $\mathbb{P}_0 (\mathbb{P}_{\neq} f) = 0$ in `StripL2`. -/
@[simp, grind =] theorem projZeroL2_projNonzeroL2 (f : StripL2) :
    projZeroL2 (projNonzeroL2 f) = 0 :=
  stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_projZeroL2, map_zero]
    split_ifs <;> simp [stripModeCLM_projNonzeroL2]

/-- Mutual annihilation $\mathbb{P}_{\neq} (\mathbb{P}_0 f) = 0$ in `StripL2`. -/
@[simp, grind =] theorem projNonzeroL2_projZeroL2 (f : StripL2) :
    projNonzeroL2 (projZeroL2 f) = 0 :=
  stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_projNonzeroL2, map_zero]
    split_ifs with hj <;> simp [hj, stripModeCLM_projZeroL2]

/-- Distinct mode bands annihilate one another: $\mathbb{P}_k (\mathbb{P}_l f) = 0$ for
$k \neq l$. -/
theorem projModeL2_projModeL2_of_ne {k l : ℕ} (hkl : k ≠ l) (f : StripL2) :
    projModeL2 k (projModeL2 l f) = 0 :=
  stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_projModeL2, stripModeCLM_projModeL2, map_zero]
    split_ifs with hjk hjl
    · exact absurd (hjk.symm.trans hjl) hkl
    · rfl
    · rfl

/-- Zero-mode projection annihilates nonzero bands $\mathbb{P}_k f$ ($k \neq 0$). -/
theorem projZeroL2_projModeL2_of_ne_zero {k : ℕ} (hk : k ≠ 0) (f : StripL2) :
    projZeroL2 (projModeL2 k f) = 0 :=
  projModeL2_zero ▸ projModeL2_projModeL2_of_ne hk.symm f

/-- Nonzero-mode projection acts as the identity on nonzero bands $\mathbb{P}_k f$ ($k \neq 0$). -/
theorem projNonzeroL2_projModeL2_of_ne_zero {k : ℕ} (hk : k ≠ 0) (f : StripL2) :
    projNonzeroL2 (projModeL2 k f) = projModeL2 k f := by
  rw [projNonzeroL2_def, sub_apply, ContinuousLinearMap.id_apply,
    projZeroL2_projModeL2_of_ne_zero hk, sub_zero]

/-- Extracting band $k \neq 0$ commutes with `projNonzeroL2` and absorbs it. -/
theorem projModeL2_projNonzeroL2_of_ne_zero {k : ℕ} (hk : k ≠ 0) (f : StripL2) :
    projModeL2 k (projNonzeroL2 f) = projModeL2 k f :=
  stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_projModeL2, stripModeCLM_projModeL2, stripModeCLM_projNonzeroL2]
    split_ifs with hjk hj0
    · exact absurd (Int.natAbs_eq_zero.mpr hj0 |>.symm.trans hjk) hk.symm
    · rfl
    · rfl

/-- Self-adjointness of `projZeroL2` on `StripL2`. -/
theorem inner_projZeroL2_left (f g : StripL2) :
    ⟪projZeroL2 f, g⟫_ℝ = ⟪f, projZeroL2 g⟫_ℝ := by
  rw [inner_stripL2_eq_tsum, inner_stripL2_eq_tsum]
  congr 1; apply tsum_congr; intro j
  rw [stripModeCLM_projZeroL2, stripModeCLM_projZeroL2]
  split_ifs with hj
  · subst hj; rfl
  · simp

/-- Self-adjointness of `projNonzeroL2` on `StripL2`. -/
theorem inner_projNonzeroL2_left (f g : StripL2) :
    ⟪projNonzeroL2 f, g⟫_ℝ = ⟪f, projNonzeroL2 g⟫_ℝ := by
  rw [projNonzeroL2_def, sub_apply, ContinuousLinearMap.id_apply, sub_apply,
    ContinuousLinearMap.id_apply, inner_sub_left, inner_sub_right, inner_projZeroL2_left]

/-- Self-adjointness of `projModeL2 k` on `StripL2`. -/
theorem inner_projModeL2_left (k : ℕ) (f g : StripL2) :
    ⟪projModeL2 k f, g⟫_ℝ = ⟪f, projModeL2 k g⟫_ℝ := by
  rw [inner_stripL2_eq_tsum, inner_stripL2_eq_tsum]
  congr 1; apply tsum_congr; intro j
  rw [stripModeCLM_projModeL2, stripModeCLM_projModeL2]
  split_ifs with hjk
  · rfl
  · simp

/-- Inner-product orthogonality $\langle \mathbb{P}_0 f, \mathbb{P}_{\neq} g \rangle = 0$. -/
theorem inner_projZeroL2_projNonzeroL2 (f g : StripL2) :
    ⟪projZeroL2 f, projNonzeroL2 g⟫_ℝ = 0 := by
  rw [inner_projZeroL2_left, projZeroL2_projNonzeroL2, inner_zero_right]

/-- Inner-product orthogonality $\langle \mathbb{P}_k f, \mathbb{P}_l g \rangle = 0$ for
$k \neq l$. -/
theorem inner_projModeL2_of_ne {k l : ℕ} (hkl : k ≠ l) (f g : StripL2) :
    ⟪projModeL2 k f, projModeL2 l g⟫_ℝ = 0 := by
  rw [inner_projModeL2_left, projModeL2_projModeL2_of_ne hkl, inner_zero_right]

/-- Exact squared $L^2$ norm $\|\mathbb{P}_0 f\|_{L^2}^2 = 2\pi \|a_0\|_{L^2(\mathbb{R})}^2$. -/
theorem norm_projZeroL2_sq (f : StripL2) :
    ‖projZeroL2 f‖ ^ 2 = 2 * Real.pi * ‖stripModeCLM 0 f‖ ^ 2 :=
  norm_embedModeZeroCLM_sq_of_im_zero (im_stripModeCLM_zero f)

/-- Exact squared $L^2$ norm $\|\mathbb{P}_k f\|_{L^2}^2 = 4\pi \|a_k\|_{L^2(\mathbb{R})}^2$ for
$k \neq 0$. -/
theorem norm_projModeL2_sq {k : ℕ} (hk : k ≠ 0) (f : StripL2) :
    ‖projModeL2 k f‖ ^ 2 = 4 * Real.pi * ‖stripModeCLM (k : ℤ) f‖ ^ 2 :=
  norm_embedModePosCLM_sq hk (stripModeCLM (k : ℤ) f)

/-- Pythagorean decomposition $\|f\|^2 = \|\mathbb{P}_0 f\|^2 + \|\mathbb{P}_{\neq} f\|^2$. -/
theorem norm_stripL2_sq_eq_projZeroL2_add_projNonzeroL2 (f : StripL2) :
    ‖f‖ ^ 2 = ‖projZeroL2 f‖ ^ 2 + ‖projNonzeroL2 f‖ ^ 2 := by
  conv_lhs => rw [← projZeroL2_add_projNonzeroL2 f]
  rw [norm_add_sq_real, inner_projZeroL2_projNonzeroL2, mul_zero, add_zero]

/-- Unconditional $L^2$ orthogonal band decomposition $f = \sum_{k=0}^\infty \mathbb{P}_k f$. -/
theorem hasSum_projModeL2 (f : StripL2) :
    HasSum (fun k : ℕ ↦ projModeL2 k f) f := by
  simpa only [projModeL2_def, ContinuousLinearMap.comp_apply, stripOfModes_stripModeCLM] using
    hasSum_stripOfModes (isConjSymmModes_stripModeCLM f)

/-- Unconditional $L^2$ orthogonal band decomposition
$\mathbb{P}_{\neq} f = \sum_{k=0}^\infty \mathbb{P}_{k+1} f$. -/
theorem hasSum_projModeL2_succ (f : StripL2) :
    HasSum (fun k : ℕ ↦ projModeL2 (k + 1) f) (projNonzeroL2 f) := by
  rw [projNonzeroL2_def, sub_apply, ContinuousLinearMap.id_apply, ← projModeL2_zero,
    ← Finset.sum_range_one (fun k ↦ projModeL2 k f)]
  exact (hasSum_nat_add_iff' 1).mpr (hasSum_projModeL2 f)

private lemma hasSum_norm_projModeL2_sq (f : StripL2) :
    HasSum (fun k : ℕ ↦ ‖projModeL2 k f‖ ^ 2) (‖f‖ ^ 2) := by
  have htend := ((hasSum_projModeL2 f).tendsto_sum_nat.norm).pow 2
  have heq : (fun N : ℕ ↦ (‖∑ k ∈ Finset.range N, projModeL2 k f‖) ^ 2) =
      fun N : ℕ ↦ ∑ k ∈ Finset.range N, ‖projModeL2 k f‖ ^ 2 := funext fun N ↦
    norm_sum_sq_of_pairwise_orthogonal (fun k l hkl ↦ inner_projModeL2_of_ne hkl f f) _
  rw [heq] at htend
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _) _).mpr htend

/-- Summability of squared band norms $\sum_{k \in \mathbb{N}} \|\mathbb{P}_k f\|^2 < \infty$. -/
theorem summable_norm_projModeL2_sq (f : StripL2) :
    Summable (fun k : ℕ ↦ ‖projModeL2 k f‖ ^ 2) :=
  (hasSum_norm_projModeL2_sq f).summable

/-- Pythagorean band series $\|f\|^2 = \sum_{k=0}^\infty \|\mathbb{P}_k f\|^2$. -/
theorem norm_stripL2_sq_eq_tsum_projModeL2 (f : StripL2) :
    ‖f‖ ^ 2 = ∑' k : ℕ, ‖projModeL2 k f‖ ^ 2 :=
  (hasSum_norm_projModeL2_sq f).tsum_eq.symm

/-- Nonzero-band Pythagorean series $\|\mathbb{P}_{\neq} f\|^2 =
\sum_{k=0}^\infty \|\mathbb{P}_{k+1} f\|^2$. -/
theorem norm_projNonzeroL2_sq_eq_tsum_projModeL2_succ (f : StripL2) :
    ‖projNonzeroL2 f‖ ^ 2 = ∑' k : ℕ, ‖projModeL2 (k + 1) f‖ ^ 2 := by
  have h1 := norm_stripL2_sq_eq_projZeroL2_add_projNonzeroL2 f
  have h2 := norm_stripL2_sq_eq_tsum_projModeL2 f
  rw [(summable_norm_projModeL2_sq f).tsum_eq_zero_add, projModeL2_zero] at h2
  linarith

/-- Contraction bound $\|\mathbb{P}_0 f\| \le \|f\|$ on `StripL2`. -/
theorem norm_projZeroL2_apply_le (f : StripL2) : ‖projZeroL2 f‖ ≤ ‖f‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg f)).2
  rw [norm_stripL2_sq_eq_projZeroL2_add_projNonzeroL2 f]
  linarith [sq_nonneg ‖projNonzeroL2 f‖]

/-- Operator norm bound $\|\mathbb{P}_0\| \le 1$. -/
theorem norm_projZeroL2_le : ‖projZeroL2‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa using norm_projZeroL2_apply_le f

/-- Contraction bound $\|\mathbb{P}_{\neq} f\| \le \|f\|$ on `StripL2`. -/
theorem norm_projNonzeroL2_apply_le (f : StripL2) : ‖projNonzeroL2 f‖ ≤ ‖f‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg f)).2
  rw [norm_stripL2_sq_eq_projZeroL2_add_projNonzeroL2 f]
  linarith [sq_nonneg ‖projZeroL2 f‖]

/-- Operator norm bound $\|\mathbb{P}_{\neq}\| \le 1$. -/
theorem norm_projNonzeroL2_le : ‖projNonzeroL2‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa using norm_projNonzeroL2_apply_le f

/-- Contraction bound $\|\mathbb{P}_k f\| \le \|f\|$ on `StripL2`. -/
theorem norm_projModeL2_apply_le (k : ℕ) (f : StripL2) : ‖projModeL2 k f‖ ≤ ‖f‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg f)).2
  rw [norm_stripL2_sq_eq_tsum_projModeL2 f]
  exact (summable_norm_projModeL2_sq f).le_tsum k fun _ _ ↦ sq_nonneg _

/-- Operator norm bound $\|\mathbb{P}_k\| \le 1$. -/
theorem norm_projModeL2_le (k : ℕ) : ‖projModeL2 k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa using norm_projModeL2_apply_le k f

/-- Pointwise a.e. bridge from `projZeroL2 (hf.toLp f)` to `projZero f` for $f \in L^2$. -/
theorem coeFn_projZeroL2_toLp {f : PeriodicStrip → ℝ}
    (hf : MemLp f 2 (volume : Measure PeriodicStrip)) :
    (projZeroL2 (hf.toLp f) : PeriodicStrip → ℝ) =ᵐ[volume] projZero f := by
  have hmode0 : ∀ᵐ y ∂(volume : Measure ℝ),
      (stripModeCLM 0 (hf.toLp f) y).re = (2 * Real.pi)⁻¹ * ∫ x : Torus2Pi, f (x, y) := by
    filter_upwards [coeFn_stripModeCLM 0 (hf.toLp f), ae_slice_of_ae_strip hf.coeFn_toLp] with
      y hy hslice
    rw [hy, xFourierCoeff_eq_integral]
    have hc : (∫ x : Torus2Pi, (((hf.toLp f : StripL2) (x, y) : ℝ) : ℂ) * fourier (-0) x) =
        ∫ x : Torus2Pi, Complex.ofReal (f (x, y)) := by
      refine integral_congr_ae ?_
      filter_upwards [hslice] with x hx
      rw [hx, neg_zero, fourier_zero, mul_one]
    have hint : (∫ x : Torus2Pi, (((hf.toLp f : StripL2) (x, y) : ℝ) : ℂ) * fourier (-0) x) =
        Complex.ofReal (∫ x : Torus2Pi, f (x, y)) := hc.trans integral_ofReal
    have hcast : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Complex.ofReal (∫ x : Torus2Pi, f (x, y)) =
        Complex.ofReal ((2 * Real.pi)⁻¹ * ∫ x : Torus2Pi, f (x, y)) := by push_cast; rfl
    rw [hint, hcast, Complex.ofReal_re]
  filter_upwards [coeFn_embedModeZeroCLM (stripModeCLM 0 (hf.toLp f)),
    ae_strip_of_ae_y hmode0] with z h1 h2
  rw [projZeroL2_def, ContinuousLinearMap.comp_apply, h1, h2, projZero_def]

/-- Pointwise a.e. bridge from `projNonzeroL2 (hf.toLp f)` to `projNonzero f` for $f \in L^2$. -/
theorem coeFn_projNonzeroL2_toLp {f : PeriodicStrip → ℝ}
    (hf : MemLp f 2 (volume : Measure PeriodicStrip)) :
    (projNonzeroL2 (hf.toLp f) : PeriodicStrip → ℝ) =ᵐ[volume] projNonzero f := by
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (projZeroL2 (hf.toLp f)),
    hf.coeFn_toLp, coeFn_projZeroL2_toLp hf] with z hsub h1 h0
  rw [projNonzeroL2_def, sub_apply, ContinuousLinearMap.id_apply, hsub,
    Pi.sub_apply, h1, h0, projNonzero_def]

/-- Pointwise a.e. bridge from `projModeL2 k (hf.toLp f)` to `projMode k f` for $f \in L^2$. -/
theorem coeFn_projModeL2_toLp (k : ℕ) {f : PeriodicStrip → ℝ}
    (hf : MemLp f 2 (volume : Measure PeriodicStrip)) :
    (projModeL2 k (hf.toLp f) : PeriodicStrip → ℝ) =ᵐ[volume] projMode k f := by
  cases k with
  | zero =>
    filter_upwards [coeFn_projZeroL2_toLp hf] with z hz
    rw [projModeL2_zero, hz, projMode_zero]
  | succ n =>
    set m : ℤ := ((n + 1 : ℕ) : ℤ)
    have hm : ∀ᵐ y ∂(volume : Measure ℝ),
        stripModeCLM m (hf.toLp f) y = xFourierCoeff (fun p ↦ (f p : ℂ)) m y := by
      filter_upwards [coeFn_stripModeCLM m (hf.toLp f), ae_slice_of_ae_strip hf.coeFn_toLp] with
        y hy hslice
      rw [hy, xFourierCoeff_eq_integral, xFourierCoeff_eq_integral]
      exact congrArg _ (integral_congr_ae (hslice.mono fun x hx ↦ by dsimp only; rw [hx]))
    filter_upwards [coeFn_embedModePosCLM (Nat.succ_ne_zero n) (stripModeCLM m (hf.toLp f)),
      ae_strip_of_ae_y hm] with z h1 h2
    rw [projModeL2_def, ContinuousLinearMap.comp_apply, h1, show ((n.succ : ℕ) : ℤ) = m from rfl,
      h2, projMode_succ, show ((n + 1 : ℕ) : ℤ) = m from rfl]
    set c := xFourierCoeff (fun p ↦ (f p : ℂ)) m z.2
    have hconj : xFourierCoeff (fun p ↦ (f p : ℂ)) (-m) z.2 * fourier (-m) z.1 =
        starRingEnd ℂ (c * fourier m z.1) := by
      rw [map_mul, conj_xFourierCoeff_ofReal, fourier_neg]
    rw [show c * fourier m z.1 +
        xFourierCoeff (fun p ↦ (f p : ℂ)) (-m) z.2 * fourier (-m) z.1 =
      c * fourier m z.1 + starRingEnd ℂ (c * fourier m z.1) from congrArg _ hconj,
      Complex.add_conj (c * fourier m z.1), Complex.ofReal_re]

/-! ### 5. $L^\infty$-Norm Measurability, Series Subadditivity, and Non-Vacuity Witnesses -/

private lemma lowerSemicontinuous_eLpNorm_top_comp {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) :
    LowerSemicontinuous
      (fun p : StripL2 × StripL2 ↦ eLpNorm (fun z ↦ φ (p.1 z, p.2 z)) ⊤ volume) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  refine IsSeqClosed.isClosed fun pseq p hp_mem hp_tendsto ↦ ?_
  have ht1 := continuous_fst.continuousAt.tendsto.comp hp_tendsto
  have ht2 := continuous_snd.continuousAt.tendsto.comp hp_tendsto
  obtain ⟨ns₁, hns₁_mono, hns₁_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ht1).exists_seq_tendsto_ae
  obtain ⟨ns₂, hns₂_mono, hns₂_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (ht2.comp hns₁_mono.tendsto_atTop)).exists_seq_tendsto_ae
  let ns : ℕ → ℕ := ns₁ ∘ ns₂
  have hmeas_q (q : StripL2 × StripL2) :
      AEStronglyMeasurable (fun z ↦ φ (q.1 z, q.2 z)) volume :=
    hφ.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable q.1).prodMk (Lp.aestronglyMeasurable q.2))
  have hbound_k (k : ℕ) : ∀ᵐ z ∂volume, ‖φ ((pseq (ns k)).1 z, (pseq (ns k)).2 z)‖ₑ ≤ c := by
    have hk : eLpNorm (fun z ↦ φ ((pseq (ns k)).1 z, (pseq (ns k)).2 z)) ⊤ volume ≤ c :=
      hp_mem (ns k)
    rw [eLpNorm_exponent_top (hmeas_q (pseq (ns k)))] at hk
    exact ae_le_eLpNormEssSup.mono fun _ hz ↦ hz.trans hk
  have hae_lim : ∀ᵐ z ∂volume, ‖φ (p.1 z, p.2 z)‖ₑ ≤ c := by
    filter_upwards [hns₁_ae, hns₂_ae, ae_all_iff.mpr hbound_k] with z hz1 hz2 hzk
    exact le_of_tendsto'
      (hφ.eNorm.continuousAt.tendsto.comp ((hz1.comp hns₂_mono.tendsto_atTop).prodMk_nhds hz2)) hzk
  change eLpNorm (fun z ↦ φ (p.1 z, p.2 z)) ⊤ volume ≤ c
  rw [eLpNorm_exponent_top (hmeas_q p)]
  exact eLpNormEssSup_le_of_ae_eNorm_bound hae_lim

/-- Lower semicontinuity of $u \mapsto \|u\|_{L^\infty}$ on `StripL2`. -/
theorem lowerSemicontinuous_eLpNorm_top :
    LowerSemicontinuous (fun u : StripL2 ↦ eLpNorm u ⊤ volume) :=
  (lowerSemicontinuous_eLpNorm_top_comp continuous_fst).comp
    (continuous_id.prodMk (continuous_const (y := (0 : StripL2))))

/-- Borel measurability of $u \mapsto \|u\|_{L^\infty}$ on `StripL2`. -/
theorem measurable_eLpNorm_top :
    Measurable (fun u : StripL2 ↦ eLpNorm u ⊤ volume) :=
  lowerSemicontinuous_eLpNorm_top.measurable

/-- Lower semicontinuity of the Euclidean pair $L^\infty$ norm
$(u_1, u_2) \mapsto \|\sqrt{u_1^2 + u_2^2}\|_{L^\infty}$ on `StripL2 × StripL2`. -/
theorem lowerSemicontinuous_eLpNorm_pair_top :
    LowerSemicontinuous
      (fun p : StripL2 × StripL2 ↦
        eLpNorm (fun z ↦ Real.sqrt (p.1 z ^ 2 + p.2 z ^ 2)) ⊤ volume) :=
  lowerSemicontinuous_eLpNorm_top_comp
    (φ := fun q : ℝ × ℝ ↦ Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) (by fun_prop)

/-- Borel measurability of $(u_1, u_2) \mapsto \|\sqrt{u_1^2 + u_2^2}\|_{L^\infty}$ on
`StripL2 × StripL2`. -/
theorem measurable_eLpNorm_pair_top :
    Measurable
      (fun p : StripL2 × StripL2 ↦
        eLpNorm (fun z ↦ Real.sqrt (p.1 z ^ 2 + p.2 z ^ 2)) ⊤ volume) :=
  lowerSemicontinuous_eLpNorm_pair_top.measurable

private lemma sqrt_add_sq_le (a₁ a₂ b₁ b₂ : ℝ) :
    Real.sqrt ((a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2) ≤
      Real.sqrt (a₁ ^ 2 + a₂ ^ 2) + Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
  have hcs : a₁ * b₁ + a₂ * b₂ ≤ Real.sqrt (a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)])))
  have hlhs : (Real.sqrt ((a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2)) ^ 2 =
      (a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2 := Real.sq_sqrt (by positivity)
  have hrhs : (Real.sqrt (a₁ ^ 2 + a₂ ^ 2) + Real.sqrt (b₁ ^ 2 + b₂ ^ 2)) ^ 2 =
      (a₁ ^ 2 + a₂ ^ 2) + 2 * (Real.sqrt (a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2)) +
        (b₁ ^ 2 + b₂ ^ 2) := by
    rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  exact (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2

/-- Countable Euclidean-pair $L^\infty$ triangle inequality for $L^2$-convergent series on
`StripL2` (used in `\eqref{after minkowski}`). -/
theorem eLpNorm_pair_top_le_tsum_of_hasSum {u₁ u₂ : ℕ → StripL2} {s₁ s₂ : StripL2}
    (h₁ : HasSum u₁ s₁) (h₂ : HasSum u₂ s₂) :
    eLpNorm (fun z ↦ Real.sqrt (s₁ z ^ 2 + s₂ z ^ 2)) ⊤ volume ≤
      ∑' k : ℕ, eLpNorm (fun z ↦ Real.sqrt (u₁ k z ^ 2 + u₂ k z ^ 2)) ⊤ volume := by
  let C : ℝ≥0∞ := ∑' k : ℕ, eLpNorm (fun z ↦ Real.sqrt (u₁ k z ^ 2 + u₂ k z ^ 2)) ⊤ volume
  have hclosed : IsClosed
      {p : StripL2 × StripL2 |
        eLpNorm (fun z ↦ Real.sqrt (p.1 z ^ 2 + p.2 z ^ 2)) ⊤ volume ≤ C} :=
    lowerSemicontinuous_iff_isClosed_preimage.mp lowerSemicontinuous_eLpNorm_pair_top C
  have hmeas_pair (v₁ v₂ : StripL2) :
      AEStronglyMeasurable (fun z ↦ Real.sqrt (v₁ z ^ 2 + v₂ z ^ 2)) volume :=
    Continuous.comp_aestronglyMeasurable
      (g := fun q : ℝ × ℝ ↦ Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) (by fun_prop)
      ((Lp.aestronglyMeasurable v₁).prodMk (Lp.aestronglyMeasurable v₂))
  refine hclosed.mem_of_tendsto (h₁.tendsto_sum_nat.prodMk_nhds h₂.tendsto_sum_nat)
    (Eventually.of_forall fun N ↦ ?_)
  have hsum_le (n : ℕ) :
      eLpNorm (fun z ↦ Real.sqrt
          ((∑ k ∈ Finset.range n, u₁ k) z ^ 2 + (∑ k ∈ Finset.range n, u₂ k) z ^ 2)) ⊤ volume ≤
        ∑ k ∈ Finset.range n,
          eLpNorm (fun z ↦ Real.sqrt (u₁ k z ^ 2 + u₂ k z ^ 2)) ⊤ volume := by
    induction n with
    | zero =>
      have h0 : ∀ᵐ z ∂volume,
          Real.sqrt ((0 : StripL2) z ^ 2 + (0 : StripL2) z ^ 2) = (0 : ℝ) := by
        filter_upwards [Lp.coeFn_zero ℝ 2 volume] with z hz; rw [hz]; simp
      simp only [Finset.range_zero, Finset.sum_empty, nonpos_iff_eq_zero]
      rw [eLpNorm_congr_ae h0]; exact eLpNorm_zero
    | succ m ih =>
      set S₁ := ∑ k ∈ Finset.range m, u₁ k
      set S₂ := ∑ k ∈ Finset.range m, u₂ k
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have hae : ∀ᵐ z ∂volume,
          ‖Real.sqrt ((S₁ + u₁ m : StripL2) z ^ 2 + (S₂ + u₂ m : StripL2) z ^ 2)‖ ≤
            1 * ‖Real.sqrt (S₁ z ^ 2 + S₂ z ^ 2) +
              Real.sqrt (u₁ m z ^ 2 + u₂ m z ^ 2)‖ := by
        filter_upwards [Lp.coeFn_add S₁ (u₁ m), Lp.coeFn_add S₂ (u₂ m)] with z hz1 hz2
        rw [one_mul, hz1, hz2, Pi.add_apply, Pi.add_apply,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
        exact sqrt_add_sq_le (S₁ z) (S₂ z) (u₁ m z) (u₂ m z)
      have hmono := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hmeas_pair (S₁ + u₁ m) (S₂ + u₂ m)) hae ⊤
      rw [ENNReal.ofReal_one, one_mul] at hmono
      exact (hmono.trans (eLpNorm_add_le le_top)).trans (by gcongr)
  change eLpNorm (fun z ↦ Real.sqrt
      ((∑ k ∈ Finset.range N, u₁ k) z ^ 2 + (∑ k ∈ Finset.range N, u₂ k) z ^ 2)) ⊤ volume ≤ C
  exact (hsum_le N).trans (sum_le_tsum (Finset.range N))

/-- Countable $L^\infty$ triangle inequality for any $L^2$-convergent series on `StripL2`. -/
theorem eLpNorm_top_le_tsum_of_hasSum {u : ℕ → StripL2} {s : StripL2} (h : HasSum u s) :
    eLpNorm s ⊤ volume ≤ ∑' k : ℕ, eLpNorm (u k) ⊤ volume := by
  have heq (v : StripL2) :
      eLpNorm (fun z ↦ Real.sqrt (v z ^ 2 + (0 : StripL2) z ^ 2)) ⊤ volume =
        eLpNorm v ⊤ volume := by
    have hae : ∀ᵐ z ∂volume, ‖Real.sqrt (v z ^ 2 + (0 : StripL2) z ^ 2)‖ = ‖v z‖ := by
      filter_upwards [Lp.coeFn_zero ℝ 2 volume] with z hz
      rw [hz]; simp [Real.sqrt_sq_eq_abs]
    have hm : AEStronglyMeasurable (fun z ↦ Real.sqrt (v z ^ 2 + (0 : StripL2) z ^ 2)) volume :=
      Continuous.comp_aestronglyMeasurable
        (g := fun q : ℝ × ℝ ↦ Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) (by fun_prop)
        ((Lp.aestronglyMeasurable v).prodMk (Lp.aestronglyMeasurable 0))
    exact eLpNorm_congr_norm_ae hm (Lp.aestronglyMeasurable v) hae
  simpa only [heq] using
    eLpNorm_pair_top_le_tsum_of_hasSum h (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : StripL2)) 0)

/-- Non-vacuity witness: there exists a nonzero mode family satisfying `IsConjSymmModes`. -/
theorem exists_nontrivial_isConjSymmModes :
    ∃ a : ℤ → Lp ℂ 2 (volume : Measure ℝ), a ≠ 0 ∧ IsConjSymmModes a := by
  have hlt : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]; exact ENNReal.one_ne_top
  let u₀ : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hlt (1 : ℂ)
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have hn := congrArg norm h0
    rw [norm_zero, norm_indicatorConstLp (by norm_num) (by simp), Measure.real,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, norm_one] at hn
    norm_num at hn
  refine ⟨fun j ↦ stripModeCLM j (embedModePosCLM 1 u₀), fun h0 ↦ hu₀_ne ?_,
    isConjSymmModes_stripModeCLM (embedModePosCLM 1 u₀)⟩
  have h1 := congrFun h0 1
  rwa [Pi.zero_apply, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
    stripModeCLM_embedModePosCLM_pos one_ne_zero u₀] at h1

/-- Non-tautology witnesses: both conjugate symmetry and $\ell^2$-summability in `IsConjSymmModes`
can fail independently on nontrivial $L^2(\mathbb{R}; \mathbb{C})$ mode sequences. -/
theorem exists_not_isConjSymmModes :
    (∃ a : ℤ → Lp ℂ 2 (volume : Measure ℝ),
      Summable (fun j : ℤ ↦ ‖a j‖ ^ 2) ∧ ¬ IsConjSymmModes a) ∧
    (∃ b : ℤ → Lp ℂ 2 (volume : Measure ℝ),
      (∀ j : ℤ, (b (-j) : ℝ → ℂ) =ᵐ[volume] fun y ↦ starRingEnd ℂ (b j y)) ∧
      ¬ IsConjSymmModes b) := by
  have hlt : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]; exact ENNReal.one_ne_top
  let u₀ : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hlt (1 : ℂ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_indicatorConstLp (by norm_num) (by simp), Measure.real, Real.volume_Icc,
      sub_zero, ENNReal.toReal_ofReal zero_le_one, norm_one]; norm_num
  refine ⟨⟨fun j ↦ if j = 1 then u₀ else 0, ?_, ?_⟩, ⟨fun _ ↦ u₀, ?_, ?_⟩⟩
  · refine summable_of_ne_finset_zero (s := {(1 : ℤ)}) fun j hj ↦ ?_
    have hj1 : j ≠ 1 := fun h ↦ hj (Finset.mem_singleton.mpr h)
    simp [hj1]
  · intro h
    have hconj := h.1 1
    dsimp only at hconj
    rw [ite_eq_right (by omega : (-1 : ℤ) ≠ 1), ite_eq_left rfl] at hconj
    have heq : ‖(0 : Lp ℂ 2 (volume : Measure ℝ))‖ = ‖u₀‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      exact congrArg ENNReal.toReal
        ((eLpNorm_congr_ae hconj).trans (eLpNorm_conj u₀ 2 volume))
    rw [norm_zero, hu₀_norm] at heq; norm_num at heq
  · intro j
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc) (hμs := hlt)
      (c := (1 : ℂ))] with y hy
    rw [hy]; by_cases hmem : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [hmem]
  · intro h
    have hsum := h.2
    simp only [hu₀_norm, one_pow] at hsum
    have hzero : (1 : ℝ) = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hsum.tendsto_cofinite_zero
    norm_num at hzero

end Papers.arxiv_2108_11602
