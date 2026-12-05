module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Bahadur efficiency of the maximum likelihood estimator and one-step estimator for
   quasi-arithmetic means of the Cauchy distribution", arXiv:2104.06112 (v2),
   https://arxiv.org/abs/2104.06112, DOI: https://doi.org/10.1007/s10463-021-00818-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Papers.arxiv_2104_06112.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.Conformal.Biholomorph
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Quasi-Arithmetic Mean Generators and the Cauchy Residue Expectation Identity

This module develops the general analytic and probabilistic theory of quasi-arithmetic mean
generators for upper-half-plane Cauchy distributions from `arXiv:2104.06112v2` under standard Lean
axioms:

* Structural, measurability, and conformal properties of `IsQuasiArithmeticGenerator`,
  non-vanishing derivative, local inverse holomorphy of `genInv`, convex closure of
  `sampleGenMean` and `quasiArithTuple` on `closedUHPSlit`, and the M-estimator zero-sum
  characterization.
* The Cauchy residue expectation identity `∫ x : ℝ, f (x : ℂ) ∂cauchyUHP θ = f (θ : ℂ)` via
  rectangular contour integration of the desingularized kernel, together with finite-moment and
  `MemLp` consequences of `HasExpMoment`.

## Main declarations

* `Papers.«arxiv-2104.06112».IsQuasiArithmeticGenerator.deriv_ne_zero`
* `Papers.«arxiv-2104.06112».IsQuasiArithmeticGenerator.toOpenPartialHomeomorph`
* `Papers.«arxiv-2104.06112».quasiArithTuple_mem_closedUHPSlit`
* `Papers.«arxiv-2104.06112».quasiArithTuple_eq_iff_sum_sub_eq_zero`
* `Papers.«arxiv-2104.06112».integral_generator_cauchyUHP`
* `Papers.«arxiv-2104.06112».HasExpMoment.memLp`
* `Papers.«arxiv-2104.06112».HasExpMoment.integrable`
* `Papers.«arxiv-2104.06112».HasExpMoment.integral_eq`

## Source correspondence

* Section 1.1 (`2-LDP-GM-revision.tex`, lines 118–138, `\label{residue}`, `\label{exp-moment}`):
  `closedUHPSlit_eq_closedUHP_of_im_neg`, `closedUHPSlit_ssubset_closedUHP_of_im_eq_zero`,
  `integral_generator_cauchyUHP`, `HasExpMoment.memLp`, `HasExpMoment.integrable`,
  `HasExpMoment.integral_eq`.
* Section 2 (`2-LDP-GM-revision.tex`, lines 185–189):
  `quasiArithTuple_eq_iff_sum_sub_eq_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_06112

open MeasureTheory ProbabilityTheory Complex Filter Topology Set
open scoped ENNReal NNReal Real Interval UpperHalfPlane

/-! ### Punctured closed upper half-plane and generator conformal API -/

/-- When `Im(α) < 0`, omitting `α` leaves the closed upper half-plane unchanged. -/
theorem closedUHPSlit_eq_closedUHP_of_im_neg {α : ℂ} (hα : α.im < 0) :
    closedUHPSlit α = closedUHP := by
  ext z; simp only [mem_closedUHPSlit_iff, mem_closedUHP_iff, and_iff_left_iff_imp]
  intro hz hEq; rw [hEq] at hz; linarith

/-- When `Im(α) = 0`, `closedUHPSlit α` is a strict subset of `closedUHP`. -/
theorem closedUHPSlit_ssubset_closedUHP_of_im_eq_zero {α : ℂ} (hα : α.im = 0) :
    closedUHPSlit α ⊂ closedUHP := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨fun _ hz ↦ mem_closedUHP_iff.mpr (mem_closedUHPSlit_iff.mp hz).1, fun hEq ↦ ?_⟩
  have hmem : α ∈ closedUHP := mem_closedUHP_iff.mpr hα.ge
  rw [← hEq, mem_closedUHPSlit_iff] at hmem; exact hmem.2 rfl

/-- Singleton subsets of `ℝ` have zero `cauchyUHP θ` measure. -/
theorem cauchyUHP_singleton (θ : ℍ) (a : ℝ) : cauchyUHP θ {a} = 0 := by
  rw [cauchyUHP_eq_withDensity, withDensity_apply _ (measurableSet_singleton a),
    Measure.restrict_eq_zero.mpr (Real.volume_singleton (a := a)), lintegral_zero_measure]

/-- The set of real points casting to `α : ℂ` has zero `cauchyUHP θ` measure. -/
theorem cauchyUHP_ofReal_eq (θ : ℍ) (α : ℂ) : cauchyUHP θ {x : ℝ | (x : ℂ) = α} = 0 :=
  measure_mono_null (fun _ hx ↦ by simpa using congrArg Complex.re hx)
    (cauchyUHP_singleton θ α.re)

/-- Under `cauchyUHP θ` marginals, finite samples almost surely avoid any complex point `α`. -/
theorem ae_forall_ofReal_ne_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : ℕ → Ω → ℝ} {θ : ℍ}
    (hlaw : ∀ j : Fin n, HasLaw (X j) (cauchyUHP θ) P) (α : ℂ) :
    ∀ᵐ ω ∂P, ∀ j : Fin n, (X j ω : ℂ) ≠ α := by
  rw [ae_all_iff]; intro j
  have hnull : P ((X j) ⁻¹' {x : ℝ | (x : ℂ) = α}) = 0 := by
    have hm : MeasurableSet {x : ℝ | (x : ℂ) = α} :=
      (isClosed_eq Complex.continuous_ofReal continuous_const).measurableSet
    rw [← Measure.map_apply_of_aemeasurable (hlaw j).aemeasurable hm, (hlaw j).map_eq]
    exact cauchyUHP_ofReal_eq θ α
  rw [ae_iff]; convert hnull using 2; ext ω; simp

/-- Every point of `ℍ` lies in the domain `U` of a quasi-arithmetic generator. -/
theorem IsQuasiArithmeticGenerator.coe_mem_domain {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ) : (θ : ℂ) ∈ U :=
  hf.subset_domain (coe_mem_closedUHPSlit_of_im_nonpos hf.im_nonpos θ)

/-- A quasi-arithmetic generator is continuous on its domain `U`. -/
theorem IsQuasiArithmeticGenerator.continuousOn {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) : ContinuousOn f U :=
  hf.differentiableOn.continuousOn

/-- A quasi-arithmetic generator is continuous on `closedUHPSlit α`. -/
theorem IsQuasiArithmeticGenerator.continuousOn_closedUHPSlit {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) : ContinuousOn f (closedUHPSlit α) :=
  hf.continuousOn.mono hf.subset_domain

/-- Restriction of a quasi-arithmetic generator to `ℝ` is Borel measurable. -/
theorem IsQuasiArithmeticGenerator.measurable_ofReal {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) : Measurable (fun x : ℝ ↦ f (x : ℂ)) := by
  classical
  let S : Set ℝ := {x : ℝ | (x : ℂ) ≠ α}
  have hS_open : IsOpen S := isOpen_ne.preimage Complex.continuous_ofReal
  have hcont : ContinuousOn (fun x : ℝ ↦ f (x : ℂ)) S :=
    hf.continuousOn_closedUHPSlit.comp Complex.continuous_ofReal.continuousOn fun _ hx ↦
      mem_closedUHPSlit_iff.mpr ⟨by simp, hx⟩
  intro B hB
  have h1 : MeasurableSet (S ∩ (fun x : ℝ ↦ f (x : ℂ)) ⁻¹' B) :=
    ((hcont.measurable_piecewise (g := fun _ ↦ (0 : ℂ)) continuousOn_const
      hS_open.measurableSet hB).inter hS_open.measurableSet).congr
      (Set.ext fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])
  have h2 : MeasurableSet (Sᶜ ∩ (fun x : ℝ ↦ f (x : ℂ)) ⁻¹' B) :=
    (show (Sᶜ ∩ (fun x : ℝ ↦ f (x : ℂ)) ⁻¹' B).Subsingleton from fun x ⟨hx, _⟩ y ⟨hy, _⟩ ↦ by
      simp only [S, mem_compl_iff, mem_ofPred_eq, Classical.not_not] at hx hy
      exact Complex.ofReal_injective (hx.trans hy.symm)).finite.isClosed.measurableSet
  have hEq : (fun x : ℝ ↦ f (x : ℂ)) ⁻¹' B =
      (S ∩ (fun x : ℝ ↦ f (x : ℂ)) ⁻¹' B) ∪ (Sᶜ ∩ (fun x : ℝ ↦ f (x : ℂ)) ⁻¹' B) := by
    ext x; by_cases hx : x ∈ S <;> simp [hx]
  rw [hEq]
  exact h1.union h2

/-- The complex derivative of a quasi-arithmetic generator never vanishes on `U`. -/
theorem IsQuasiArithmeticGenerator.deriv_ne_zero {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) {z : ℂ} (hz : z ∈ U) : deriv f z ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn hf.isOpen_domain hf.injOn hz

/-- Open partial homeomorphism `U ≃ f '' U` induced by an injective holomorphic generator. -/
noncomputable def IsQuasiArithmeticGenerator.toOpenPartialHomeomorph
    {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) : OpenPartialHomeomorph ℂ ℂ :=
  DifferentiableOn.toOpenPartialHomeomorph hf.differentiableOn hf.isOpen_domain hf.injOn

/-- The image `f '' U` of a quasi-arithmetic generator's domain is open in `ℂ`. -/
theorem IsQuasiArithmeticGenerator.isOpen_image {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) : IsOpen (f '' U) := by
  have h := hf.toOpenPartialHomeomorph.open_target
  rwa [toOpenPartialHomeomorph,
    DifferentiableOn.toOpenPartialHomeomorph_target hf.differentiableOn hf.isOpen_domain
      hf.injOn] at h

/-- A quasi-arithmetic generator maps every open subset `V ⊆ U` to an open subset of `ℂ`. -/
theorem IsQuasiArithmeticGenerator.isOpen_image_of_subset {α : ℂ} {U V : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (hV : IsOpen V) (hVU : V ⊆ U) : IsOpen (f '' V) := by
  have htarget := (DifferentiableOn.toOpenPartialHomeomorph (hf.differentiableOn.mono hVU) hV
    (hf.injOn.mono hVU)).open_target
  rwa [DifferentiableOn.toOpenPartialHomeomorph_target (hf.differentiableOn.mono hVU) hV
    (hf.injOn.mono hVU)] at htarget

private theorem genInv_eq_invFunOn {U : Set ℂ} {f : ℂ → ℂ} (hinj : Set.InjOn f U)
    {w : ℂ} (hw : w ∈ f '' U) : genInv U f w = Function.invFunOn f U w := by
  rcases hw with ⟨z, hz, rfl⟩
  rw [genInv_apply_image hinj hz]
  exact (hinj (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz (Function.invFunOn_eq ⟨z, hz, rfl⟩)).symm

/-- The canonical inverse `genInv U f` is complex-differentiable on the open set `f '' U`. -/
theorem IsQuasiArithmeticGenerator.differentiableOn_genInv {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) : DifferentiableOn ℂ (genInv U f) (f '' U) :=
  (DifferentiableOn.invFunOn hf.differentiableOn hf.isOpen_domain hf.injOn).congr
    fun _ hw ↦ genInv_eq_invFunOn hf.injOn hw

/-- The canonical inverse `genInv U f` is continuous on `f '' U`. -/
theorem IsQuasiArithmeticGenerator.continuousOn_genInv {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) : ContinuousOn (genInv U f) (f '' U) :=
  hf.differentiableOn_genInv.continuousOn

/-- Pointwise complex derivative of `genInv U f` at `f z` for `z ∈ U`. -/
theorem IsQuasiArithmeticGenerator.hasDerivAt_genInv {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (genInv U f) (deriv f z)⁻¹ (f z) :=
  (TauCeti.hasDerivAt_invFunOn hf.differentiableOn hf.isOpen_domain hf.injOn hz
    ).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (hf.isOpen_image.mem_nhds ⟨z, hz, rfl⟩) fun _ hw ↦ genInv_eq_invFunOn hf.injOn hw)

/-- Convexity of `f '' closedUHPSlit α` keeps `sampleGenMean f x` inside `f '' closedUHPSlit α`
whenever `n ≥ 1` and all sample points avoid `α`. -/
theorem sampleGenMean_mem_image_closedUHPSlit {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ j : Fin n, (x j : ℂ) ≠ α) : sampleGenMean f x ∈ f '' closedUHPSlit α := by
  have hcm := hf.convex_image.centerMass_mem
    (fun (_ : Fin n) _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n))
    (by simp [Finset.card_univ, Nat.pos_iff_ne_zero.mp hn] :
      0 < ∑ _j ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹)
    fun j _ ↦ ⟨(x j : ℂ), mem_closedUHPSlit_iff.mpr ⟨by simp, hx j⟩, rfl⟩
  rw [Finset.centerMass, show ∑ _j ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ = 1 by
    simp [Finset.card_univ, Nat.pos_iff_ne_zero.mp hn], inv_one, one_smul, ← Finset.smul_sum]
    at hcm
  rwa [← show ((n : ℝ)⁻¹ : ℝ) • ∑ j : Fin n, f (x j : ℂ) = sampleGenMean f x by
    rw [sampleGenMean_apply, Complex.real_smul]; simp]

/-- For `n ≥ 1` and real samples avoiding `α`, `quasiArithTuple U f x` lies in `closedUHPSlit α`
and satisfies `f (quasiArithTuple U f x) = sampleGenMean f x`. -/
theorem quasiArithTuple_mem_closedUHPSlit {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ j : Fin n, (x j : ℂ) ≠ α) :
    quasiArithTuple U f x ∈ closedUHPSlit α ∧ f (quasiArithTuple U f x) = sampleGenMean f x := by
  rcases sampleGenMean_mem_image_closedUHPSlit hf hn hx with ⟨z, hz, hfz⟩
  rw [quasiArithTuple_apply, ← hfz, genInv_apply_image hf.injOn (hf.subset_domain hz)]
  exact ⟨hz, rfl⟩

/-- M-estimator zero-sum characterization of the quasi-arithmetic mean on `closedUHPSlit α`. -/
theorem quasiArithTuple_eq_iff_sum_sub_eq_zero {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ j : Fin n, (x j : ℂ) ≠ α) {z : ℂ} (hz : z ∈ closedUHPSlit α) :
    quasiArithTuple U f x = z ↔ ∑ j : Fin n, (f (x j : ℂ) - f z) = 0 := by
  obtain ⟨hq_mem, hfq⟩ := quasiArithTuple_mem_closedUHPSlit hf hn hx
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  constructor
  · intro hEq
    rw [← hEq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hfq, sampleGenMean_apply]; field_simp [hn_ne]; ring
  · intro hsum
    apply hf.injOn (hf.subset_domain hq_mem) (hf.subset_domain hz)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_eq_zero] at hsum
    rw [hfq, sampleGenMean_apply, hsum]; field_simp [hn_ne]

/-! ### General Cauchy residue expectation identity and `HasExpMoment` consequences -/

private noncomputable def residueAuxKernel {f : ℂ → ℂ} (θ : ℍ) (z : ℂ) : ℂ :=
  dslope f (θ : ℂ) z * ((θ.im / Real.pi : ℂ) / (z - starRingEnd ℂ (θ : ℂ)))

private theorem residueAuxKernel_eq_of_ne {f : ℂ → ℂ} (θ : ℍ) {z : ℂ} (hz : z ≠ (θ : ℂ)) :
    residueAuxKernel (f := f) θ z =
      (f z - f (θ : ℂ)) * ((θ.im / Real.pi : ℂ) /
        ((z - (θ : ℂ)) * (z - starRingEnd ℂ (θ : ℂ)))) := by
  rw [residueAuxKernel, dslope_of_ne f hz, slope_def_field]; field_simp [sub_ne_zero.mpr hz]

private theorem residueAuxKernel_ofReal {f : ℂ → ℂ} (θ : ℍ) (x : ℝ) :
    residueAuxKernel (f := f) θ (x : ℂ) =
      cauchyUHPPDFReal θ x • (f (x : ℂ) - f (θ : ℂ)) := by
  have hprod : ((x : ℂ) - (θ : ℂ)) * ((x : ℂ) - starRingEnd ℂ (θ : ℂ)) =
      (‖(x : ℂ) - (θ : ℂ)‖ ^ 2 : ℝ) := by
    rw [show (x : ℂ) - starRingEnd ℂ (θ : ℂ) = starRingEnd ℂ ((x : ℂ) - (θ : ℂ)) by simp,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [residueAuxKernel_eq_of_ne θ (θ.ne_ofReal x).symm, Complex.real_smul,
    cauchyUHPPDFReal_eq_div_norm_sq, hprod, div_div]
  push_cast; ring

private theorem differentiableOn_residueAuxKernel {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ) :
    DifferentiableOn ℂ (residueAuxKernel (f := f) θ) (U ∩ {z : ℂ | -θ.im < z.im}) := by
  have hdslope : DifferentiableOn ℂ (dslope f (θ : ℂ)) U :=
    (Complex.differentiableOn_dslope (hf.isOpen_domain.mem_nhds (hf.coe_mem_domain θ))).mpr
      hf.differentiableOn
  refine (hdslope.mono Set.inter_subset_left).mul (DifferentiableOn.div (differentiableOn_const _)
    (differentiableOn_id.sub (differentiableOn_const _)) fun z ⟨_, hz⟩ hzero ↦ ?_)
  have him : z.im + θ.im = 0 := by simpa [sub_neg_eq_add] using congrArg Complex.im hzero
  have hz' : -θ.im < z.im := hz; linarith [θ.im_pos]

private theorem rect_residueAuxKernel_eq_zero {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hsub : Icc a b ×ℂ Icc c d ⊆ closedUHPSlit α) :
    (∫ x : ℝ in a..b, residueAuxKernel (f := f) θ ((x : ℂ) + (c : ℂ) * Complex.I)) -
      (∫ x : ℝ in a..b, residueAuxKernel (f := f) θ ((x : ℂ) + (d : ℂ) * Complex.I)) +
      Complex.I * (∫ y : ℝ in c..d, residueAuxKernel (f := f) θ ((b : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I *
        (∫ y : ℝ in c..d, residueAuxKernel (f := f) θ ((a : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
  let z₀ : ℂ := (a : ℂ) + (c : ℂ) * Complex.I
  let w₀ : ℂ := (b : ℂ) + (d : ℂ) * Complex.I
  have hzre : z₀.re = a := by simp [z₀]
  have hwre : w₀.re = b := by simp [w₀]
  have hzim : z₀.im = c := by simp [z₀]
  have hwim : w₀.im = d := by simp [w₀]
  have hdiff : DifferentiableOn ℂ (residueAuxKernel (f := f) θ)
      ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]) := by
    rw [hzre, hwre, hzim, hwim, uIcc_of_le hab, uIcc_of_le hcd]
    exact (differentiableOn_residueAuxKernel hf θ).mono (hsub.trans fun _ hζ ↦
      ⟨hf.subset_domain hζ, (neg_lt_zero.mpr θ.im_pos).trans_le (mem_closedUHPSlit_iff.mp hζ).1⟩)
  simpa only [hzre, hwre, hzim, hwim, smul_eq_mul] using
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn (residueAuxKernel (f := f) θ)
      z₀ w₀ hdiff

private theorem norm_residueAuxKernel_le_near_real {f : ℂ → ℂ} (θ : ℍ) {z : ℂ}
    (hz0 : 0 ≤ z.im) (hz_hi : z.im ≤ θ.im / 2) :
    ‖residueAuxKernel (f := f) θ z‖ ≤ 2 / (Real.pi * θ.im) * (‖f z‖ + ‖f (θ : ℂ)‖) := by
  have hθ_pos : 0 < θ.im := θ.im_pos
  have hne : z ≠ (θ : ℂ) := fun hEq ↦ by
    have him := congrArg Complex.im hEq; simp only [UpperHalfPlane.coe_im] at him; linarith
  rw [residueAuxKernel_eq_of_ne θ hne, norm_mul, norm_div, norm_mul,
    ← Complex.ofReal_div, Complex.norm_of_nonneg (div_nonneg hθ_pos.le Real.pi_pos.le)]
  have hd1 : θ.im / 2 ≤ ‖z - (θ : ℂ)‖ :=
    (show θ.im / 2 ≤ |(z - (θ : ℂ)).im| by
      simp only [Complex.sub_im, UpperHalfPlane.coe_im]
      exact le_trans (by linarith) (neg_le_abs _)).trans (Complex.abs_im_le_norm _)
  have hd2 : θ.im ≤ ‖z - starRingEnd ℂ (θ : ℂ)‖ := im_le_norm_sub_conj_of_im_nonneg hz0 θ
  have hdiv : (θ.im / Real.pi) / (‖z - (θ : ℂ)‖ * ‖z - starRingEnd ℂ (θ : ℂ)‖) ≤
      2 / (Real.pi * θ.im) :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul hd1 hd2 hθ_pos.le (by positivity))).trans_eq
      (by field_simp [Real.pi_pos.ne', hθ_pos.ne'])
  exact (mul_le_mul (norm_sub_le _ _) hdiv (by positivity) (by positivity)).trans_eq (mul_comm _ _)

private theorem norm_integral_seg_le {g : ℂ → ℂ} {p d : ℂ} {u v B : ℝ}
    (huv : u ≤ v) (hB : ∀ t ∈ Ioc u v, ‖g (p + (t : ℂ) * d)‖ ≤ B) :
    ‖∫ t : ℝ in u..v, g (p + (t : ℂ) * d)‖ ≤ B * (v - u) := by
  rw [← abs_of_nonneg (sub_nonneg.mpr huv)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
  rw [uIoc_of_le huv] at ht; exact hB t ht

private theorem tendsto_small_indent_zero {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (hα : α.im = 0) (θ : ℍ) :
    Tendsto (fun r : ℝ ↦
      (∫ x : ℝ in (α.re - r)..(α.re + r),
        residueAuxKernel (f := f) θ ((x : ℂ) + (r : ℂ) * Complex.I)) +
      Complex.I * (∫ y : ℝ in (0 : ℝ)..r,
        residueAuxKernel (f := f) θ (((α.re - r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y : ℝ in (0 : ℝ)..r,
        residueAuxKernel (f := f) θ (((α.re + r : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let C : ℝ := 2 / (Real.pi * θ.im); have hC : 0 < C := by positivity
  let η : ℝ := ε / (8 * C); have hη : 0 < η := by positivity
  have hlim := Metric.tendsto_nhds.mp hf.tendsto_sub_mul_zero η hη
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlim
  rcases hlim with ⟨δ, hδ, hball⟩
  let r₀ : ℝ := min (min (δ / 3) (θ.im / 2)) (ε / (8 * C * (‖f (θ : ℂ)‖ + 1)))
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < r₀)] with r ⟨hr_pos, hr_lt⟩
  have hr_δ : 2 * r < δ := by
    linarith [lt_of_lt_of_le hr_lt (le_trans (min_le_left _ _) (min_le_left _ _))]
  have hr_θ : r ≤ θ.im / 2 :=
    (lt_of_lt_of_le hr_lt (le_trans (min_le_left _ _) (min_le_right _ _))).le
  have hr_fθ : 4 * C * ‖f (θ : ℂ)‖ * r < ε / 2 := by
    have h2 : r * (8 * C * (‖f (θ : ℂ)‖ + 1)) < ε :=
      (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hr_lt (min_le_right _ _))
    nlinarith [norm_nonneg (f (θ : ℂ))]
  have hα_eq : α = (α.re : ℂ) := by apply Complex.ext <;> simp [hα]
  let B : ℝ := C * (η / r + ‖f (θ : ℂ)‖)
  have hbound_pt : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ r → r ≤ ‖z - α‖ → ‖z - α‖ ≤ 2 * r →
      ‖residueAuxKernel (f := f) θ z‖ ≤ B := fun z hz0 hzr hlo hhi ↦ by
    have hz_slit : z ∈ closedUHPSlit α := mem_closedUHPSlit_iff.mpr ⟨hz0, fun hEq ↦ by
      rw [hEq, sub_self, norm_zero] at hlo; linarith⟩
    have hsub_lt : ‖(z - α) * f z‖ < η := by
      simpa [dist_zero_right] using
        hball (by simpa [dist_eq_norm] using lt_of_le_of_lt hhi hr_δ) hz_slit
    have hfz : ‖f z‖ ≤ η / r := by
      rw [norm_mul] at hsub_lt
      exact ((le_div_iff₀' (lt_of_lt_of_le hr_pos hlo)).mpr hsub_lt.le).trans
        (div_le_div_of_nonneg_left hη.le hr_pos hlo)
    exact (norm_residueAuxKernel_le_near_real θ hz0 (hzr.trans hr_θ)).trans
      (by dsimp only [B]; gcongr)
  have hI1 : ‖∫ x : ℝ in (α.re - r)..(α.re + r),
      residueAuxKernel (f := f) θ ((x : ℂ) + (r : ℂ) * Complex.I)‖ ≤ B * (2 * r) := by
    have h1 := norm_integral_seg_le (g := residueAuxKernel (f := f) θ)
      (p := (r : ℂ) * Complex.I) (d := 1) (u := α.re - r) (v := α.re + r) (B := B)
      (by linarith) fun x hx ↦ by
        rw [show (r : ℂ) * Complex.I + (x : ℂ) * 1 = (x : ℂ) + (r : ℂ) * Complex.I by ring]
        refine hbound_pt _ (by simp [hr_pos.le]) (by simp)
          ((show r ≤ |((x : ℂ) + (r : ℂ) * Complex.I - α).im| by
            simp [hα, abs_of_pos hr_pos]).trans (Complex.abs_im_le_norm _)) ?_
        rw [hα_eq, show (x : ℂ) + (r : ℂ) * Complex.I - (α.re : ℂ) =
          ((x - α.re : ℝ) : ℂ) + (r : ℂ) * Complex.I by push_cast; ring_nf]
        refine (norm_add_le _ _).trans ?_
        simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one]
        have hxa : |x - α.re| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        linarith [abs_of_pos hr_pos]
    simp only [mul_one, add_comm ((r : ℂ) * Complex.I)] at h1; linarith
  have hI_vert : ∀ b : ℝ, |b - α.re| = r →
      ‖∫ y : ℝ in (0 : ℝ)..r, residueAuxKernel (f := f) θ ((b : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        B * r := fun b hb ↦ by
    simpa only [sub_zero] using norm_integral_seg_le (g := residueAuxKernel (f := f) θ)
      (p := (b : ℂ)) (d := Complex.I) (u := 0) (v := r) (B := B) hr_pos.le fun y hy ↦ by
        refine hbound_pt _ (by simp [hy.1.le]) (by simpa using hy.2)
          ((show r ≤ |((b : ℂ) + (y : ℂ) * Complex.I - α).re| by simp [hb]).trans
            (Complex.abs_re_le_norm _)) ?_
        rw [hα_eq, show (b : ℂ) + (y : ℂ) * Complex.I - (α.re : ℂ) =
          ((b - α.re : ℝ) : ℂ) + (y : ℂ) * Complex.I by push_cast; ring_nf]
        refine (norm_add_le _ _).trans ?_
        simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one]
        linarith [hb, abs_of_pos hy.1, hy.2]
  have hI2 := hI_vert (α.re - r) (by simp [abs_of_pos hr_pos])
  have hI3 := hI_vert (α.re + r) (by simp [abs_of_pos hr_pos])
  rw [dist_zero_right]
  have htri1 := norm_sub_le
    ((∫ x : ℝ in (α.re - r)..(α.re + r),
        residueAuxKernel (f := f) θ ((x : ℂ) + (r : ℂ) * Complex.I)) +
      Complex.I * (∫ y : ℝ in (0 : ℝ)..r,
        residueAuxKernel (f := f) θ (((α.re - r : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
    (Complex.I * (∫ y : ℝ in (0 : ℝ)..r,
      residueAuxKernel (f := f) θ (((α.re + r : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
  have htri2 := norm_add_le
    (∫ x : ℝ in (α.re - r)..(α.re + r),
      residueAuxKernel (f := f) θ ((x : ℂ) + (r : ℂ) * Complex.I))
    (Complex.I * (∫ y : ℝ in (0 : ℝ)..r,
      residueAuxKernel (f := f) θ (((α.re - r : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
  simp only [norm_mul, Complex.norm_I, one_mul] at htri1 htri2
  have hsum_eq : B * (2 * r) + B * r + B * r = ε / 2 + 4 * C * ‖f (θ : ℂ)‖ * r := by
    dsimp only [B, η]; field_simp [hr_pos.ne', hC.ne']; ring
  linarith

private theorem intervalIntegral_residueAuxKernel_eq_outer_sides {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ)
    (hint : Integrable (fun x : ℝ ↦ residueAuxKernel (f := f) θ (x : ℂ)) volume)
    {R : ℝ} (hR : |α.re| + 1 < R) :
    (∫ x : ℝ in (-R)..R, residueAuxKernel (f := f) θ (x : ℂ)) =
      (∫ x : ℝ in (-R)..R, residueAuxKernel (f := f) θ ((x : ℂ) + (R : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..R,
          residueAuxKernel (f := f) θ ((R : ℂ) + (y : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..R,
          residueAuxKernel (f := f) θ ((-R : ℝ) + (y : ℂ) * Complex.I)) := by
  have hR_pos : 0 < R := by linarith [abs_nonneg α.re]
  rcases lt_or_eq_of_le hf.im_nonpos with hα_neg | hα_zero
  · have hrect := rect_residueAuxKernel_eq_zero hf θ (a := -R) (b := R) (c := 0) (d := R)
      (by linarith) hR_pos.le (by
        rw [closedUHPSlit_eq_closedUHP_of_im_neg hα_neg]
        rintro ζ ⟨_, hζ⟩; exact mem_closedUHP_iff.mpr hζ.1)
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hrect; linear_combination hrect
  · let RHS : ℂ :=
      (∫ x : ℝ in (-R)..R, residueAuxKernel (f := f) θ ((x : ℂ) + (R : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..R,
          residueAuxKernel (f := f) θ ((R : ℂ) + (y : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..R,
          residueAuxKernel (f := f) θ ((-R : ℝ) + (y : ℂ) * Complex.I))
    have hcont_slit : ContinuousOn (residueAuxKernel (f := f) θ) (closedUHPSlit α) :=
      (differentiableOn_residueAuxKernel hf θ).continuousOn.mono fun ζ hζ ↦
        ⟨hf.subset_domain hζ, (neg_lt_zero.mpr θ.im_pos).trans_le (mem_closedUHPSlit_iff.mp hζ).1⟩
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
        (∫ x : ℝ in (-R)..R, residueAuxKernel (f := f) θ (x : ℂ)) -
          (∫ x : ℝ in (α.re - r)..(α.re + r), residueAuxKernel (f := f) θ (x : ℂ)) =
        RHS -
          ((∫ x : ℝ in (α.re - r)..(α.re + r),
              residueAuxKernel (f := f) θ ((x : ℂ) + (r : ℂ) * Complex.I)) +
            Complex.I * (∫ y : ℝ in (0 : ℝ)..r,
              residueAuxKernel (f := f) θ (((α.re - r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
            Complex.I * (∫ y : ℝ in (0 : ℝ)..r,
              residueAuxKernel (f := f) θ (((α.re + r : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r ⟨hr0, hr1⟩
      have ha1 : -R < α.re - r := by linarith [(abs_lt.mp (by linarith : |α.re| < R - 1)).1]
      have ha2 : α.re + r < R := by linarith [(abs_lt.mp (by linarith : |α.re| < R - 1)).2]
      have hrR : r < R := by linarith [abs_nonneg α.re]
      have hL := rect_residueAuxKernel_eq_zero hf θ (a := -R) (b := α.re - r) (c := 0) (d := R)
        ha1.le hR_pos.le fun ζ ⟨hre, him⟩ ↦ mem_closedUHPSlit_iff.mpr
          ⟨him.1, fun hEq ↦ by linarith [congrArg Complex.re hEq, hre.2]⟩
      have hM := rect_residueAuxKernel_eq_zero hf θ (a := α.re - r) (b := α.re + r)
        (c := r) (d := R) (by linarith) hrR.le fun ζ ⟨_, him⟩ ↦ mem_closedUHPSlit_iff.mpr
          ⟨by linarith [him.1], fun hEq ↦ by linarith [congrArg Complex.im hEq, him.1]⟩
      have hRt := rect_residueAuxKernel_eq_zero hf θ (a := α.re + r) (b := R) (c := 0) (d := R)
        ha2.le hR_pos.le fun ζ ⟨hre, him⟩ ↦ mem_closedUHPSlit_iff.mpr
          ⟨him.1, fun hEq ↦ by linarith [congrArg Complex.re hEq, hre.1]⟩
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at hL hRt
      have hint_real : ∀ u v : ℝ, IntervalIntegrable
          (fun x : ℝ ↦ residueAuxKernel (f := f) θ (x : ℂ)) volume u v :=
        fun _ _ ↦ hint.intervalIntegrable
      have hsplit_bot := intervalIntegral.integral_add_adjacent_intervals
        (hint_real (-R) (α.re - r)) (hint_real (α.re - r) (α.re + r))
      have hsplit_bot2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_real (-R) (α.re + r)) (hint_real (α.re + r) R)
      have hint_top : ∀ u v : ℝ, IntervalIntegrable
          (fun x : ℝ ↦ residueAuxKernel (f := f) θ ((x : ℂ) + (R : ℂ) * Complex.I))
          volume u v := fun u v ↦
        (hcont_slit.comp (Complex.continuous_ofReal.add continuous_const).continuousOn fun x _ ↦
          mem_closedUHPSlit_iff.mpr ⟨by simp [hR_pos.le], fun hEq ↦ by
            linarith [show R = α.im by simpa using congrArg Complex.im hEq]⟩).intervalIntegrable
      have hsplit_top1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_top (-R) (α.re - r)) (hint_top (α.re - r) (α.re + r))
      have hsplit_top2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_top (-R) (α.re + r)) (hint_top (α.re + r) R)
      have hint_vert : ∀ b : ℝ, b ≠ α.re → ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → IntervalIntegrable
          (fun y : ℝ ↦ residueAuxKernel (f := f) θ ((b : ℂ) + (y : ℂ) * Complex.I))
          volume u v := fun b hb u v hu hv ↦
        (hcont_slit.comp (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y hy ↦
          mem_closedUHPSlit_iff.mpr ⟨by simp [le_trans (le_min hu hv) hy.1], fun hEq ↦
            hb (by simpa using congrArg Complex.re hEq)⟩).intervalIntegrable
      have hsplit_vL := intervalIntegral.integral_add_adjacent_intervals
        (hint_vert (α.re - r) (by linarith) 0 r le_rfl hr0.le)
        (hint_vert (α.re - r) (by linarith) r R hr0.le hR_pos.le)
      have hsplit_vR := intervalIntegral.integral_add_adjacent_intervals
        (hint_vert (α.re + r) (by linarith) 0 r le_rfl hr0.le)
        (hint_vert (α.re + r) (by linarith) r R hr0.le hR_pos.le)
      dsimp only [RHS]
      linear_combination hL + hM + hRt - hsplit_bot - hsplit_bot2 + hsplit_top1 + hsplit_top2 +
        Complex.I * hsplit_vL - Complex.I * hsplit_vR
    have hlim_mid : Tendsto
        (fun r : ℝ ↦ ∫ x : ℝ in (α.re - r)..(α.re + r), residueAuxKernel (f := f) θ (x : ℂ))
        (𝓝[>] 0) (𝓝 0) := by
      have hdct : Tendsto
          (fun r : ℝ ↦ ∫ x : ℝ, (Ioc (α.re - r) (α.re + r)).indicator
            (fun t : ℝ ↦ residueAuxKernel (f := f) θ (t : ℂ)) x)
          (𝓝[>] 0) (𝓝 (∫ _x : ℝ, (0 : ℂ))) := by
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (fun x : ℝ ↦ ‖residueAuxKernel (f := f) θ (x : ℂ)‖)
          (Eventually.of_forall fun _ ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioc)
          (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ norm_indicator_le_norm_self _ _)
          hint.norm ?_
        filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ α.re by rw [ae_iff]; simp] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr (sub_ne_zero.mpr hx))] with r ⟨_, hr⟩
        rw [Set.indicator_of_notMem]; rintro ⟨h1, h2⟩
        exact lt_irrefl |x - α.re| (lt_of_le_of_lt (abs_le.mpr ⟨by linarith, by linarith⟩) hr)
      rw [integral_zero] at hdct
      refine hdct.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      rw [MeasureTheory.integral_indicator measurableSet_Ioc,
        intervalIntegral.integral_of_le (by linarith)]
    have hRHS : Tendsto (fun r : ℝ ↦ RHS -
        ((∫ x : ℝ in (α.re - r)..(α.re + r),
            residueAuxKernel (f := f) θ ((x : ℂ) + (r : ℂ) * Complex.I)) +
          Complex.I * (∫ y : ℝ in (0 : ℝ)..r,
            residueAuxKernel (f := f) θ (((α.re - r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y : ℝ in (0 : ℝ)..r,
            residueAuxKernel (f := f) θ (((α.re + r : ℝ) : ℂ) + (y : ℂ) * Complex.I))))
        (𝓝[>] 0) (𝓝 RHS) := by
      simpa using tendsto_const_nhds.sub (tendsto_small_indent_zero hf hα_zero θ)
    exact tendsto_nhds_unique (by simpa using tendsto_const_nhds.sub hlim_mid)
      (hRHS.congr' (hev.mono fun _ h ↦ h.symm))

private theorem tendsto_outer_sides_zero {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ) :
    Tendsto (fun R : ℝ ↦
      (∫ x : ℝ in (-R)..R, residueAuxKernel (f := f) θ ((x : ℂ) + (R : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..R,
          residueAuxKernel (f := f) θ ((R : ℂ) + (y : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..R,
          residueAuxKernel (f := f) θ ((-R : ℝ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let C : ℝ := 4 * θ.im / Real.pi
  have hC : 0 < C := by have := θ.im_pos; have := Real.pi_pos; positivity
  let η : ℝ := ε / (16 * C); have hη : 0 < η := by positivity
  have hlim := Metric.tendsto_nhds.mp hf.tendsto_div_norm_atTop η hη
  rw [Filter.eventually_inf_principal, ← Metric.cobounded_eq_cocompact] at hlim
  rcases ((Filter.HasBasis.cobounded_of_norm Filter.atTop_basis).eventually_iff.mp hlim)
    with ⟨M, _, hM⟩
  let R₀ : ℝ := max (max (max M 1) (2 * ‖(θ : ℂ)‖ + ‖α‖ + 1))
    (8 * C * (‖f (θ : ℂ)‖ + 1) / ε)
  filter_upwards [Filter.eventually_gt_atTop R₀] with R hR
  have hR_M : M ≤ R :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hR.le)
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hR.le))
  have hR_θ : 2 * ‖(θ : ℂ)‖ + ‖α‖ + 1 < R :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hR_fθ : 4 * C * ‖f (θ : ℂ)‖ / R < ε / 2 := by
    have h2 : 8 * C * (‖f (θ : ℂ)‖ + 1) < R * ε :=
      (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hR)
    rw [div_lt_iff₀ hR_pos]; nlinarith [norm_nonneg (f (θ : ℂ))]
  let B : ℝ := C * (2 * η * R + ‖f (θ : ℂ)‖) / R ^ 2
  have hbound_pt : ∀ z : ℂ, 0 ≤ z.im → R ≤ ‖z‖ → ‖z‖ ≤ 2 * R →
      ‖residueAuxKernel (f := f) θ z‖ ≤ B := fun z hz0 hlo hhi ↦ by
    have hz_ne_θ : z ≠ (θ : ℂ) := fun hEq ↦ by
      rw [hEq] at hlo; linarith [norm_nonneg (θ : ℂ), norm_nonneg α]
    have hz_slit : z ∈ closedUHPSlit α := mem_closedUHPSlit_iff.mpr ⟨hz0, fun hEq ↦ by
      rw [hEq] at hlo; linarith [norm_nonneg (θ : ℂ), norm_nonneg α]⟩
    have hdiv_lt : ‖f z / (‖z‖ : ℂ)‖ < η := by
      simpa [dist_zero_right] using hM (le_trans hR_M hlo) hz_slit
    have hfz : ‖f z‖ ≤ 2 * η * R := by
      have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hR_pos hlo
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, div_lt_iff₀ hz_pos]
        at hdiv_lt
      nlinarith
    have hd1 : R / 2 ≤ ‖z - (θ : ℂ)‖ := by linarith [norm_sub_norm_le z (θ : ℂ), norm_nonneg α]
    have hd2 : R / 2 ≤ ‖z - starRingEnd ℂ (θ : ℂ)‖ := by
      have h1 := norm_sub_norm_le z (starRingEnd ℂ (θ : ℂ))
      rw [Complex.norm_conj] at h1; linarith [norm_nonneg α]
    rw [residueAuxKernel_eq_of_ne θ hz_ne_θ, norm_mul, norm_div, norm_mul,
      ← Complex.ofReal_div, Complex.norm_of_nonneg (div_nonneg θ.im_pos.le Real.pi_pos.le)]
    have hdiv : (θ.im / Real.pi) / (‖z - (θ : ℂ)‖ * ‖z - starRingEnd ℂ (θ : ℂ)‖) ≤
        C / R ^ 2 :=
      (div_le_div_of_nonneg_left (div_nonneg θ.im_pos.le Real.pi_pos.le) (by positivity)
        (mul_le_mul hd1 hd2 (by positivity) (by positivity))).trans_eq
        (by dsimp only [C]; field_simp [Real.pi_pos.ne', hR_pos.ne']; ring)
    exact ((mul_le_mul (norm_sub_le (f z) (f (θ : ℂ))) hdiv (by positivity) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (add_le_add_left hfz _) (by positivity))).trans_eq
      (by dsimp only [B]; ring)
  have hI1 : ‖∫ x : ℝ in (-R)..R, residueAuxKernel (f := f) θ ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤
      B * (2 * R) := by
    have h1 := norm_integral_seg_le (g := residueAuxKernel (f := f) θ)
      (p := (R : ℂ) * Complex.I) (d := 1) (u := -R) (v := R) (B := B)
      (by linarith) fun x hx ↦ by
        rw [show (R : ℂ) * Complex.I + (x : ℂ) * 1 = (x : ℂ) + (R : ℂ) * Complex.I by ring]
        refine hbound_pt _ (by simp [hR_pos.le])
          ((show R ≤ |((x : ℂ) + (R : ℂ) * Complex.I).im| by
            simp [abs_of_pos hR_pos]).trans (Complex.abs_im_le_norm _))
          ((norm_add_le _ _).trans ?_)
        simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one]
        linarith [abs_le.mpr ⟨hx.1.le, hx.2⟩, abs_of_pos hR_pos]
    simp only [mul_one, add_comm ((R : ℂ) * Complex.I)] at h1; linarith
  have hI_vert : ∀ s : ℝ, |s| = R →
      ‖∫ y : ℝ in (0 : ℝ)..R, residueAuxKernel (f := f) θ ((s : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        B * R := fun s hs ↦ by
    simpa only [sub_zero] using norm_integral_seg_le (g := residueAuxKernel (f := f) θ)
      (p := (s : ℂ)) (d := Complex.I) (u := 0) (v := R) (B := B) hR_pos.le fun y hy ↦ by
        refine hbound_pt _ (by simp [hy.1.le])
          ((show R ≤ |((s : ℂ) + (y : ℂ) * Complex.I).re| by simp [hs]).trans
            (Complex.abs_re_le_norm _)) ((norm_add_le _ _).trans ?_)
        simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one]
        linarith [hs, abs_of_pos hy.1, hy.2]
  have hI2 := hI_vert R (abs_of_pos hR_pos)
  have hI3 := hI_vert (-R) (by simp [abs_of_pos hR_pos])
  rw [dist_zero_right]
  have htri : ‖(∫ x : ℝ in (-R)..R, residueAuxKernel (f := f) θ ((x : ℂ) + (R : ℂ) * Complex.I)) -
      Complex.I * (∫ y : ℝ in (0 : ℝ)..R,
        residueAuxKernel (f := f) θ ((R : ℂ) + (y : ℂ) * Complex.I)) +
      Complex.I * (∫ y : ℝ in (0 : ℝ)..R,
        residueAuxKernel (f := f) θ ((-R : ℝ) + (y : ℂ) * Complex.I))‖ ≤
      B * (2 * R) + B * R + B * R := by
    calc _ ≤ ‖(∫ x : ℝ in (-R)..R, residueAuxKernel (f := f) θ ((x : ℂ) + (R : ℂ) * Complex.I)) -
            Complex.I * (∫ y : ℝ in (0 : ℝ)..R,
              residueAuxKernel (f := f) θ ((R : ℂ) + (y : ℂ) * Complex.I))‖ +
            ‖Complex.I * (∫ y : ℝ in (0 : ℝ)..R,
              residueAuxKernel (f := f) θ ((-R : ℝ) + (y : ℂ) * Complex.I))‖ := norm_add_le _ _
      _ ≤ ‖∫ x : ℝ in (-R)..R, residueAuxKernel (f := f) θ ((x : ℂ) + (R : ℂ) * Complex.I)‖ +
            ‖Complex.I * (∫ y : ℝ in (0 : ℝ)..R,
              residueAuxKernel (f := f) θ ((R : ℂ) + (y : ℂ) * Complex.I))‖ +
            ‖Complex.I * (∫ y : ℝ in (0 : ℝ)..R,
              residueAuxKernel (f := f) θ ((-R : ℝ) + (y : ℂ) * Complex.I))‖ :=
          add_le_add_left (norm_sub_le _ _) _
      _ ≤ B * (2 * R) + B * R + B * R := by simp only [norm_mul, Complex.norm_I, one_mul]; linarith
  have hsum_eq : B * (2 * R) + B * R + B * R = ε / 2 + 4 * C * ‖f (θ : ℂ)‖ / R := by
    dsimp only [B, η]; field_simp [hR_pos.ne', hC.ne']; ring
  linarith

/-- Residue expectation identity: for every quasi-arithmetic generator `f` integrable under
`cauchyUHP θ`, its expectation under `cauchyUHP θ` equals `f (θ : ℂ)`. -/
theorem integral_generator_cauchyUHP {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ)
    (hint : Integrable (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP θ)) :
    ∫ x : ℝ, f (x : ℂ) ∂cauchyUHP θ = f (θ : ℂ) := by
  have hint_vol : Integrable (fun x : ℝ ↦ residueAuxKernel (f := f) θ (x : ℂ)) volume := by
    have h := hint.sub (integrable_const (f (θ : ℂ)))
    rw [cauchyUHP_def, TauCeti.Probability.integrable_cauchyMeasure_iff θ.re
      (cauchyScale_ne_zero θ)] at h
    simp_rw [← cauchyUHPPDFReal_def] at h
    exact h.congr (ae_of_all _ fun x ↦ (residueAuxKernel_ofReal θ x).symm)
  have htend_zero : Tendsto
      (fun R : ℝ ↦ ∫ x : ℝ in (-R)..R, residueAuxKernel (f := f) θ (x : ℂ)) atTop (𝓝 0) :=
    (tendsto_outer_sides_zero hf θ).congr' <| by
      filter_upwards [Filter.eventually_gt_atTop (|α.re| + 1)] with R hR
      exact (intervalIntegral_residueAuxKernel_eq_outer_sides hf θ hint_vol hR).symm
  have hzero_vol : ∫ x : ℝ, residueAuxKernel (f := f) θ (x : ℂ) = 0 :=
    tendsto_nhds_unique
      (MeasureTheory.intervalIntegral_tendsto_integral hint_vol tendsto_neg_atTop_atBot tendsto_id)
      htend_zero
  have hzero_cauchy : ∫ x : ℝ, (f (x : ℂ) - f (θ : ℂ)) ∂cauchyUHP θ = 0 := by
    rw [cauchyUHP_def, TauCeti.Probability.integral_cauchyMeasure_eq θ.re
      (cauchyScale_ne_zero θ)]
    have hcongr : (fun x : ℝ ↦
        ProbabilityTheory.cauchyPDFReal θ.re (cauchyScale θ) x • (f (x : ℂ) - f (θ : ℂ))) =
        fun x : ℝ ↦ residueAuxKernel (f := f) θ (x : ℂ) := by
      ext x; rw [← cauchyUHPPDFReal_def, residueAuxKernel_ofReal]
    rwa [hcongr]
  rwa [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul,
    sub_eq_zero] at hzero_cauchy

/-- An exponentially integrable observable belongs to `MemLp` for every finite exponent `p < ∞`. -/
theorem HasExpMoment.memLp {θ : ℍ} {f : ℂ → ℂ} (hexp : HasExpMoment θ f)
    (hmeas : AEStronglyMeasurable (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP θ))
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun x : ℝ ↦ f (x : ℂ)) p (cauchyUHP θ) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · exact MeasureTheory.memLp_zero_iff_aestronglyMeasurable.mpr hmeas
  · rcases hasExpMoment_iff.mp hexp with ⟨lam, hlam, hint⟩
    let q : ℝ := p.toReal
    have hq : 0 < q := ENNReal.toReal_pos hp0 hp
    let m : ℕ := ⌈q⌉₊
    let C : ℝ := max 1 ((m.factorial : ℝ) / lam ^ m)
    refine (MeasureTheory.integrable_norm_rpow_iff hmeas hp0 hp).mp ?_
    refine (hint.const_mul C).mono' (hmeas.norm.aemeasurable.pow_const q).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hexp_pos : 0 < Real.exp (lam * ‖f (x : ℂ)‖) := Real.exp_pos _
    by_cases h1 : ‖f (x : ℂ)‖ ≤ 1
    · calc
        ‖f (x : ℂ)‖ ^ q ≤ 1 := Real.rpow_le_one (norm_nonneg _) h1 hq.le
        _ ≤ 1 * Real.exp (lam * ‖f (x : ℂ)‖) := by
          rw [one_mul]; exact Real.one_le_exp (by positivity)
        _ ≤ C * Real.exp (lam * ‖f (x : ℂ)‖) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hexp_pos.le
    · push Not at h1
      have hpow_le : ‖f (x : ℂ)‖ ^ q ≤ ‖f (x : ℂ)‖ ^ m := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h1.le (Nat.le_ceil q)
      have hfac := Real.pow_div_factorial_le_exp (x := lam * ‖f (x : ℂ)‖) (by positivity) m
      rw [mul_pow] at hfac
      have hbound : ‖f (x : ℂ)‖ ^ m ≤ ((m.factorial : ℝ) / lam ^ m) *
          Real.exp (lam * ‖f (x : ℂ)‖) := by
        have hpos_fac : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr m.factorial_pos
        have hpos_lam : 0 < lam ^ m := pow_pos hlam m
        rw [div_le_iff₀ hpos_fac] at hfac
        rw [div_mul_eq_mul_div, le_div_iff₀' hpos_lam]
        linarith
      calc
        ‖f (x : ℂ)‖ ^ q ≤ ‖f (x : ℂ)‖ ^ m := hpow_le
        _ ≤ ((m.factorial : ℝ) / lam ^ m) * Real.exp (lam * ‖f (x : ℂ)‖) := hbound
        _ ≤ C * Real.exp (lam * ‖f (x : ℂ)‖) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hexp_pos.le

/-- Exponential moment integrability implies `L¹` integrability under `cauchyUHP θ`. -/
theorem HasExpMoment.integrable {θ : ℍ} {f : ℂ → ℂ} (hexp : HasExpMoment θ f)
    (hmeas : AEStronglyMeasurable (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP θ)) :
    Integrable (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP θ) :=
  memLp_one_iff_integrable.mp (hexp.memLp hmeas ENNReal.one_ne_top)

/-- Every quasi-arithmetic generator satisfying `HasExpMoment θ f` is integrable and satisfies
`∫ x : ℝ, f (x : ℂ) ∂cauchyUHP θ = f (θ : ℂ)`. -/
theorem HasExpMoment.integral_eq {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ} {θ : ℍ}
    (hf : IsQuasiArithmeticGenerator α U f) (hexp : HasExpMoment θ f) :
    ∫ x : ℝ, f (x : ℂ) ∂cauchyUHP θ = f (θ : ℂ) :=
  integral_generator_cauchyUHP hf θ (hexp.integrable hf.measurable_ofReal.aestronglyMeasurable)


end Papers.arxiv_2104_06112
