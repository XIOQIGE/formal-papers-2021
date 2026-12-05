module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
V. Jain and M. Gerritsma, "Estimation and numerical validation of inf-sup constant for bilinear
form (p, div u)", arXiv:2105.10673 (v1), https://arxiv.org/abs/2105.10673. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2105_10673.Defs

import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Duality, Weak-Divergence Uniqueness, and Constructors on `H(div; Ω)`

This module develops integration-by-parts duality, weak-divergence uniqueness, and smooth or weakly
differentiable vector-field constructors on the canonical Hilbert space `H(div; Ω)`
(`HDiv mu Ω = SobolevDiv.HDiv mu Ω` from `Papers.arxiv_2105_10673.Defs`) for Section 1 of
V. Jain and M. Gerritsma, *"Estimation and numerical validation of inf-sup constant for bilinear
form `(p, div u)`"*, `arXiv:2105.10673v1`:

1. **Integration by parts and weak-divergence uniqueness**: derives the `W^{1,2}_0(Ω)` Green
   duality `⟪v, div u⟫_{L^2(Ω)} = -⟪u, ∇v⟫_{L^2(Ω)}`
   (`HDiv.inner_valueL_div_eq_neg_inner_field_gradientL`) and extensionality (`HDiv.ext`) directly
   from `SobolevDiv.HDiv.green_w1p0` and `SobolevDiv.HDiv.ext_field`.
2. **Weakly differentiable and `C^1` constructors**: builds elements of `H(div; Ω)` from weakly
   differentiable vector fields (`HDiv.ofHasWeakFDerivOn`), locally `C^1` vector fields
   (`HDiv.ofContDiffOn`), and globally `C^1` vector fields on bounded open sets (`HDiv.ofContDiff`),
   together with almost-everywhere field and weak-divergence identifications.

## Main declarations

- `Papers.arxiv_2105_10673.HDiv.inner_valueL_div_eq_neg_inner_field_gradientL`,
  `Papers.arxiv_2105_10673.HDiv.ext`: `W^{1,2}_0(Ω)` integration-by-parts duality and
  uniqueness of weak divergence on `H(div; Ω)`.
- `Papers.arxiv_2105_10673.HDiv.ofHasWeakFDerivOn`,
  `Papers.arxiv_2105_10673.HDiv.field_ofHasWeakFDerivOn_ae`,
  `Papers.arxiv_2105_10673.HDiv.div_ofHasWeakFDerivOn_ae`: constructor from a weak Fréchet
  derivative whose trace lies in `L^2(Ω; ℝ)`.
- `Papers.arxiv_2105_10673.HDiv.ofContDiffOn`,
  `Papers.arxiv_2105_10673.HDiv.field_ofContDiffOn_ae`,
  `Papers.arxiv_2105_10673.HDiv.div_ofContDiffOn_ae`: constructor for `C^1` vector fields on `Ω`
  with `L^2(Ω)` values and classical divergence.
- `Papers.arxiv_2105_10673.HDiv.ofContDiff`,
  `Papers.arxiv_2105_10673.HDiv.field_ofContDiff_ae`,
  `Papers.arxiv_2105_10673.HDiv.div_ofContDiff_ae`: constructor for globally `C^1` vector fields
  on a bounded open set `Ω ⊆ E`.

## Source correspondence

- `stability_constant3.tex`:
  - Section 1, line 135 (`u ∈ H(div; Ω)`): `Papers.arxiv_2105_10673.HDiv`,
    `Papers.arxiv_2105_10673.HDiv.inner_valueL_div_eq_neg_inner_field_gradientL`,
    `Papers.arxiv_2105_10673.HDiv.ext`, `Papers.arxiv_2105_10673.HDiv.ofContDiff`.

## Formalization notes

None in this foundational space interface; minor notational discrepancies in Sections 1–3 of
`arXiv:2105.10673v1` are documented under `## Formalization Notes` in
`Papers/arxiv_2105_10673/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_10673

open Filter MeasureTheory Metric Module Set SobolevDiv TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

section HDivProperties

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Ω : Opens E}

/-- Integration-by-parts duality between `H(div; Ω)` and `W^{1,2}_0(Ω)`: for every `u ∈ H(div; Ω)`
and `v ∈ W^{1,2}_0(Ω)`, `⟪v, div u⟫_{L^2(Ω)} = -⟪u, ∇v⟫_{L^2(Ω)}`. -/
theorem HDiv.inner_valueL_div_eq_neg_inner_field_gradientL (u : HDiv mu Ω) (v : W1p0 mu Ω 2) :
    ⟪W1p0.valueL v, SobolevDiv.HDiv.div u⟫_ℝ = -⟪SobolevDiv.HDiv.field u, W1p0.gradientL v⟫_ℝ := by
  have h := SobolevDiv.HDiv.green_w1p0 u v
  rw [real_inner_comm (W1p0.valueL v), ← W1p0.gradientL_apply] at h
  exact eq_neg_of_add_eq_zero_right h

/-- **Uniqueness of weak divergence (`H(div; Ω)` extensionality).** Two elements of `H(div; Ω)` are
equal as soon as their underlying `L^2(Ω; E)` vector fields coincide. -/
theorem HDiv.ext {u₁ u₂ : HDiv mu Ω}
    (hfield : SobolevDiv.HDiv.field u₁ = SobolevDiv.HDiv.field u₂) : u₁ = u₂ :=
  SobolevDiv.HDiv.ext_field hfield

/-- Construct an element of `H(div; Ω)` from a vector field `g : E → E` in `L^2(Ω; E)` possessing a
weak Fréchet derivative `G : E → E →L[ℝ] E` on `Ω` whose trace lies in `L^2(Ω; ℝ)`. -/
def HDiv.ofHasWeakFDerivOn {g : E → E} {G : E → E →L[ℝ] E}
    (hg : MemLp g 2 (mu.restrict Ω))
    (hdiv : MemLp (fun x ↦ LinearMap.trace ℝ E (G x : E →ₗ[ℝ] E)) 2 (mu.restrict Ω))
    (hw : HasWeakFDerivOn mu Ω g G) : HDiv mu Ω :=
  SobolevDiv.HDiv.mkOfTest (hg.toLp g) (hdiv.toLp _) fun φ ↦ by
    have h1 : ∫ x in (Ω : Set E), ⟪hg.toLp g x, _root_.gradient (φ : E → ℝ) x⟫_ℝ ∂mu =
        ∫ x, ⟪_root_.gradient (φ : E → ℝ) x, g x⟫_ℝ ∂mu := by
      have hae : ∫ x in (Ω : Set E), ⟪hg.toLp g x, _root_.gradient (φ : E → ℝ) x⟫_ℝ ∂mu =
          ∫ x in (Ω : Set E), ⟪_root_.gradient (φ : E → ℝ) x, g x⟫_ℝ ∂mu := by
        refine integral_congr_ae ?_
        filter_upwards [hg.coeFn_toLp] with x hx
        rw [hx, real_inner_comm]
      rw [hae]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have h0 : _root_.gradient (φ : E → ℝ) x = 0 := by
          by_contra hne
          exact hx (support_gradient_testFunction_subset φ hne)
        simp [h0]
    have h2 : ∫ x in (Ω : Set E), hdiv.toLp _ x * (φ : E → ℝ) x ∂mu =
        ∫ x, (φ : E → ℝ) x • LinearMap.trace ℝ E (G x : E →ₗ[ℝ] E) ∂mu := by
      have hae : ∫ x in (Ω : Set E), hdiv.toLp _ x * (φ : E → ℝ) x ∂mu =
          ∫ x in (Ω : Set E), (φ : E → ℝ) x • LinearMap.trace ℝ E (G x : E →ₗ[ℝ] E) ∂mu := by
        refine integral_congr_ae ?_
        filter_upwards [hdiv.coeFn_toLp] with x hx
        rw [hx, mul_comm, smul_eq_mul]
      rw [hae]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport (f := (φ : E → ℝ))
          fun h ↦ hx (φ.tsupport_subset h)]
    rw [h1, h2, hw.integral_inner_gradient_eq_neg_integral_smul_trace φ, neg_add_cancel]

/-- Almost everywhere on `Ω`, `SobolevDiv.HDiv.field (HDiv.ofHasWeakFDerivOn hg hdiv hw)` agrees
with `g`. -/
theorem HDiv.field_ofHasWeakFDerivOn_ae {g : E → E} {G : E → E →L[ℝ] E}
    (hg : MemLp g 2 (mu.restrict Ω))
    (hdiv : MemLp (fun x ↦ LinearMap.trace ℝ E (G x : E →ₗ[ℝ] E)) 2 (mu.restrict Ω))
    (hw : HasWeakFDerivOn mu Ω g G) :
    SobolevDiv.HDiv.field (HDiv.ofHasWeakFDerivOn hg hdiv hw) =ᵐ[mu.restrict Ω] g := by
  simpa only [HDiv.ofHasWeakFDerivOn, SobolevDiv.HDiv.field_mkOfTest] using hg.coeFn_toLp

/-- Almost everywhere on `Ω`, `SobolevDiv.HDiv.div (HDiv.ofHasWeakFDerivOn hg hdiv hw)` equals the
trace of the weak Fréchet derivative `G`. -/
theorem HDiv.div_ofHasWeakFDerivOn_ae {g : E → E} {G : E → E →L[ℝ] E}
    (hg : MemLp g 2 (mu.restrict Ω))
    (hdiv : MemLp (fun x ↦ LinearMap.trace ℝ E (G x : E →ₗ[ℝ] E)) 2 (mu.restrict Ω))
    (hw : HasWeakFDerivOn mu Ω g G) :
    SobolevDiv.HDiv.div (HDiv.ofHasWeakFDerivOn hg hdiv hw) =ᵐ[mu.restrict Ω]
      fun x ↦ LinearMap.trace ℝ E (G x : E →ₗ[ℝ] E) := by
  simpa only [HDiv.ofHasWeakFDerivOn, SobolevDiv.HDiv.div_mkOfTest] using hdiv.coeFn_toLp

/-- Construct an element of `H(div; Ω)` from a `C^1` vector field `g : E → E` on `Ω` whose values
and classical divergence `x ↦ tr(Dg(x))` belong to `L^2(Ω)`. -/
def HDiv.ofContDiffOn {g : E → E} (hg_diff : ContDiffOn ℝ 1 g Ω)
    (hg : MemLp g 2 (mu.restrict Ω))
    (hdiv : MemLp (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ g x : E →ₗ[ℝ] E)) 2 (mu.restrict Ω)) :
    HDiv mu Ω :=
  HDiv.ofHasWeakFDerivOn hg hdiv <|
    hasWeakFDerivOn_of_differentiableOn
      ((hg_diff.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).locallyIntegrableOn
        Ω.isOpen.measurableSet)
      fun x hx ↦ (hg_diff.differentiableOn one_ne_zero x hx).differentiableAt (Ω.isOpen.mem_nhds hx)

/-- Almost everywhere on `Ω`, `SobolevDiv.HDiv.field (HDiv.ofContDiffOn hg_diff hg hdiv)` agrees
with `g`. -/
theorem HDiv.field_ofContDiffOn_ae {g : E → E} (hg_diff : ContDiffOn ℝ 1 g Ω)
    (hg : MemLp g 2 (mu.restrict Ω))
    (hdiv : MemLp (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ g x : E →ₗ[ℝ] E)) 2 (mu.restrict Ω)) :
    SobolevDiv.HDiv.field (HDiv.ofContDiffOn hg_diff hg hdiv) =ᵐ[mu.restrict Ω] g :=
  HDiv.field_ofHasWeakFDerivOn_ae hg hdiv _

/-- Almost everywhere on `Ω`, `SobolevDiv.HDiv.div (HDiv.ofContDiffOn hg_diff hg hdiv)` equals the
classical divergence `x ↦ tr(Dg(x))`. -/
theorem HDiv.div_ofContDiffOn_ae {g : E → E} (hg_diff : ContDiffOn ℝ 1 g Ω)
    (hg : MemLp g 2 (mu.restrict Ω))
    (hdiv : MemLp (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ g x : E →ₗ[ℝ] E)) 2 (mu.restrict Ω)) :
    SobolevDiv.HDiv.div (HDiv.ofContDiffOn hg_diff hg hdiv) =ᵐ[mu.restrict Ω]
      fun x ↦ LinearMap.trace ℝ E (fderiv ℝ g x : E →ₗ[ℝ] E) :=
  HDiv.div_ofHasWeakFDerivOn_ae hg hdiv _

private lemma memLp_two_of_contDiff (hΩ : Bornology.IsBounded (Ω : Set E)) {g : E → E}
    (hg : ContDiff ℝ 1 g) : MemLp g 2 (mu.restrict Ω) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact hg.continuous.continuousOn
    hΩ.isCompact_closure Ω.isOpen.measurableSet subset_closure 2

private lemma memLp_two_trace_fderiv_of_contDiff (hΩ : Bornology.IsBounded (Ω : Set E)) {g : E → E}
    (hg : ContDiff ℝ 1 g) :
    MemLp (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ g x : E →ₗ[ℝ] E)) 2 (mu.restrict Ω) := by
  have htr_cont : Continuous fun x ↦ LinearMap.trace ℝ E (fderiv ℝ g x : E →ₗ[ℝ] E) := by
    simpa [Function.comp_def] using
      (traceCLM ℝ E).continuous.comp (hg.continuous_fderiv one_ne_zero)
  exact ContinuousOn.memLp_restrict_of_subset_isCompact htr_cont.continuousOn
    hΩ.isCompact_closure Ω.isOpen.measurableSet subset_closure 2

/-- On a bounded open set `Ω ⊆ E`, every globally `C^1` vector field `g : E → E` defines an element
of `H(div; Ω)` with classical divergence `x ↦ tr(Dg(x))`. -/
def HDiv.ofContDiff (hΩ : Bornology.IsBounded (Ω : Set E)) {g : E → E}
    (hg : ContDiff ℝ 1 g) : HDiv mu Ω :=
  HDiv.ofContDiffOn hg.contDiffOn (memLp_two_of_contDiff hΩ hg)
    (memLp_two_trace_fderiv_of_contDiff hΩ hg)

/-- Almost everywhere on a bounded open set `Ω`, `SobolevDiv.HDiv.field (HDiv.ofContDiff hΩ hg)`
agrees with `g`. -/
theorem HDiv.field_ofContDiff_ae (hΩ : Bornology.IsBounded (Ω : Set E)) {g : E → E}
    (hg : ContDiff ℝ 1 g) :
    SobolevDiv.HDiv.field (HDiv.ofContDiff (mu := mu) hΩ hg) =ᵐ[mu.restrict Ω] g :=
  HDiv.field_ofContDiffOn_ae hg.contDiffOn (memLp_two_of_contDiff hΩ hg)
    (memLp_two_trace_fderiv_of_contDiff hΩ hg)

/-- Almost everywhere on a bounded open set `Ω`, `SobolevDiv.HDiv.div (HDiv.ofContDiff hΩ hg)`
equals the classical divergence `x ↦ tr(Dg(x))`. -/
theorem HDiv.div_ofContDiff_ae (hΩ : Bornology.IsBounded (Ω : Set E)) {g : E → E}
    (hg : ContDiff ℝ 1 g) :
    SobolevDiv.HDiv.div (HDiv.ofContDiff (mu := mu) hΩ hg) =ᵐ[mu.restrict Ω]
      fun x ↦ LinearMap.trace ℝ E (fderiv ℝ g x : E →ₗ[ℝ] E) :=
  HDiv.div_ofContDiffOn_ae hg.contDiffOn (memLp_two_of_contDiff hΩ hg)
    (memLp_two_trace_fderiv_of_contDiff hΩ hg)

end HDivProperties

end Papers.arxiv_2105_10673
