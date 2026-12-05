module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdolreza Tahmasebi Birgani, Mohammad
   Sadegh Asgari, "(p, q)-Frame measures on LCA groups: Perturbations and construction",
   arXiv:2103.14993, https://arxiv.org/abs/2103.14993, DOI:
   https://doi.org/10.1016/j.jmaa.2021.125183. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PontryaginTopology
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.FourierTransform
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.Topology.Algebra.PontryaginDual

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Core Definitions for `(p, q)`-Frame Measures on LCA Groups

This module formalizes the foundational definitions and Fourier-analytic API for
`arXiv:2103.14993` (*"(p, q)-Frame measures on LCA groups: Perturbations and construction"*):

* Topological and measure-theoretic bridges between an additive LCA group `G` and
  `Multiplicative G` / `PontryaginDual (Multiplicative G)` (`T2Space`, `SecondCountableTopology`,
  `SigmaCompactSpace`, `PolishSpace`, and `Measure.Regular`).
* Definition 2.3 (`def2.3`): `fourierTransform`, `fourierStieltjes`, `inverseFourierTransform`.
* Definition 2.5 (`def2.5`): `IsPQBesselMeasureWith`, `IsPQBesselMeasure`,
  `IsPQBesselMeasureOnL1InterLpWith`, `IsPQBesselMeasureOnL1InterLp`,
  `IsPQFrameMeasureWith`, `IsPQFrameMeasure`, `IsFrameMeasureWith`, `IsFrameMeasure`,
  `IsPQPlancherelMeasure`.
* Definition 2.11 (`def2.11`): `IsQFrameForLpWith`, `IsWeightedQFrameForLpWith`,
  `IsPQFrameSpectralWith`, `IsPQFrameSpectral`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2103_14993

/-! ### Topological and measure-theoretic bridges for `σ`-compact metrizable LCA groups -/

section DualTopology

/-- Homeomorphism between `Multiplicative G` and `G`. -/
def multiplicativeHomeomorph (G : Type*) [TopologicalSpace G] : Multiplicative G ≃ₜ G where
  toFun := Multiplicative.toAdd
  invFun := Multiplicative.ofAdd
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

@[simp]
theorem multiplicativeHomeomorph_apply {G : Type*} [TopologicalSpace G] (x : Multiplicative G) :
    multiplicativeHomeomorph G x = x.toAdd := by
  unfold multiplicativeHomeomorph; rfl

@[simp]
theorem multiplicativeHomeomorph_symm_apply {G : Type*} [TopologicalSpace G] (x : G) :
    (multiplicativeHomeomorph G).symm x = Multiplicative.ofAdd x := by
  unfold multiplicativeHomeomorph; rfl

/-- Transport `T2Space` from `G` to `Multiplicative G`. -/
theorem t2Space_multiplicative (G : Type*) [TopologicalSpace G] [T2Space G] :
    T2Space (Multiplicative G) :=
  (multiplicativeHomeomorph G).symm.t2Space

/-- Transport `SecondCountableTopology` from `G` to `Multiplicative G`. -/
theorem secondCountable_multiplicative (G : Type*) [TopologicalSpace G]
    [SecondCountableTopology G] : SecondCountableTopology (Multiplicative G) :=
  (multiplicativeHomeomorph G).secondCountableTopology

/-- Transport `SigmaCompactSpace` from `G` to `Multiplicative G`. -/
theorem sigmaCompact_multiplicative (G : Type*) [TopologicalSpace G] [SigmaCompactSpace G] :
    SigmaCompactSpace (Multiplicative G) :=
  ⟨⟨fun n ↦ (multiplicativeHomeomorph G).symm '' compactCovering G n,
    fun n ↦ (isCompact_compactCovering G n).image (multiplicativeHomeomorph G).symm.continuous,
    by
      rw [← image_iUnion, iUnion_compactCovering,
        image_univ_of_surjective (multiplicativeHomeomorph G).symm.surjective]⟩⟩

/-- Transport `Measure.Regular` from `G` to `Multiplicative G`. -/
theorem regular_multiplicative (G : Type*) [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) [hμ : μ.Regular] : Measure.Regular (μ : Measure (Multiplicative G)) :=
  { outerRegular := fun A hA r hr ↦ by
      obtain ⟨U, hAU, hUo, hUr⟩ := hμ.toOuterRegular.outerRegular hA r hr
      exact ⟨multiplicativeHomeomorph G ⁻¹' U, hAU,
        hUo.preimage (multiplicativeHomeomorph G).continuous, hUr⟩
    innerRegular := fun U hUo r hr ↦ by
      have hUo' : IsOpen ((multiplicativeHomeomorph G).symm ⁻¹' U) :=
        hUo.preimage (multiplicativeHomeomorph G).symm.continuous
      obtain ⟨K, hKU, hKc, hKr⟩ := hμ.innerRegular hUo' r hr
      exact ⟨(multiplicativeHomeomorph G).symm '' K, image_subset_iff.2 hKU,
        hKc.image (multiplicativeHomeomorph G).symm.continuous,
        by
          unfold multiplicativeHomeomorph
          change r < μ ((fun x : G ↦ x) '' K)
          simpa using hKr⟩ }

/-- On a `σ`-compact metrizable LCA group `G`, `PontryaginDual (Multiplicative G)` is Polish. -/
theorem polishSpace_pontryaginDual (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [LocallyCompactSpace G] [SigmaCompactSpace G]
    [TopologicalSpace.MetrizableSpace G] :
    PolishSpace (PontryaginDual (Multiplicative G)) := by
  have : SecondCountableTopology (Multiplicative G) := secondCountable_multiplicative G
  exact TauCeti.instPolishSpacePontryaginDual

/-- On a metrizable LCA group `G`, `PontryaginDual (Multiplicative G)` is `σ`-compact. -/
theorem sigmaCompactSpace_pontryaginDual (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [TopologicalSpace.MetrizableSpace G] :
    SigmaCompactSpace (PontryaginDual (Multiplicative G)) := by
  let _ : MetricSpace G := TopologicalSpace.metrizableSpaceMetric G
  let B : ℕ → Set (Multiplicative G) := fun n ↦
    multiplicativeHomeomorph G ⁻¹' Metric.ball (0 : G) (1 / ((n : ℝ) + 1))
  let K : ℕ → Set (PontryaginDual (Multiplicative G)) := fun n ↦
    {χ | ∀ x ∈ B n, ‖(χ x : ℂ) - 1‖ ≤ 1 / 2}
  have hK_comp : ∀ n : ℕ, IsCompact (K n) := fun n ↦ by
    refine PontryaginDual.isCompact_polar ?_
    have hmem : Metric.ball (0 : G) (1 / ((n : ℝ) + 1)) ∈ 𝓝 (0 : G) :=
      Metric.ball_mem_nhds 0 (by positivity)
    exact (multiplicativeHomeomorph G).continuous.continuousAt.preimage_mem_nhds hmem
  have h_univ : (⋃ n : ℕ, K n) = Set.univ := by
    ext χ
    refine ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_iUnion.2 ?_⟩
    have hcont : Continuous (fun x : G ↦ (χ (Multiplicative.ofAdd x) : ℂ)) :=
      continuous_subtype_val.comp
        ((map_continuous χ).comp (multiplicativeHomeomorph G).symm.continuous)
    have hball : {x : G | ‖(χ (Multiplicative.ofAdd x) : ℂ) - 1‖ < 1 / 2} ∈ 𝓝 (0 : G) := by
      have h1 : (fun x : G ↦ ‖(χ (Multiplicative.ofAdd x) : ℂ) - 1‖) 0 < 1 / 2 := by
        change ‖(χ 1 : ℂ) - 1‖ < 1 / 2
        simp
      exact (isOpen_lt (hcont.sub continuous_const).norm continuous_const).mem_nhds h1
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.1 hball
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr_pos
    refine ⟨n, fun x hx ↦ ?_⟩
    have hxG : x.toAdd ∈ Metric.ball (0 : G) r := by
      have hx' : dist x.toAdd 0 < 1 / ((n : ℝ) + 1) := by simpa [B] using hx
      exact hx'.trans hn
    exact le_of_lt (hr hxG)
  exact ⟨⟨K, hK_comp, h_univ⟩⟩

/-- Any finite Borel measure on `PontryaginDual (Multiplicative G)` is regular when `G` is a
`σ`-compact metrizable LCA group. -/
theorem isFiniteMeasure_regular_dual (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    (ν : Measure (PontryaginDual (Multiplicative G))) [IsFiniteMeasure ν] :
    ν.Regular := by
  have : PolishSpace (PontryaginDual (Multiplicative G)) := polishSpace_pontryaginDual G
  infer_instance

end DualTopology

/-! ### Definition 2.3: Fourier, Fourier-Stieltjes, and inverse Fourier transforms -/

section CharPairing

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- Character pairing `⟨x, γ⟩` evaluated in `ℂ` for `x : G` and
`γ : PontryaginDual (Multiplicative G)`. -/
def charPairing (x : G) (γ : PontryaginDual (Multiplicative G)) : ℂ :=
  (γ (Multiplicative.ofAdd x) : ℂ)

theorem charPairing_def (x : G) (γ : PontryaginDual (Multiplicative G)) :
    charPairing x γ = (γ (Multiplicative.ofAdd x) : ℂ) := by
  unfold charPairing; rfl

@[simp]
theorem charPairing_apply (x : G) (γ : PontryaginDual (Multiplicative G)) :
    charPairing x γ = (γ (Multiplicative.ofAdd x) : ℂ) := by
  unfold charPairing; rfl

theorem charPairing_zero (γ : PontryaginDual (Multiplicative G)) : charPairing (0 : G) γ = 1 := by
  simp

theorem charPairing_one (x : G) : charPairing x (1 : PontryaginDual (Multiplicative G)) = 1 := by
  simp

theorem charPairing_add (x y : G) (γ : PontryaginDual (Multiplicative G)) :
    charPairing (x + y) γ = charPairing x γ * charPairing y γ := by
  simp [ofAdd_add, map_mul, Circle.coe_mul]

theorem charPairing_neg (x : G) (γ : PontryaginDual (Multiplicative G)) :
    charPairing (-x) γ = star (charPairing x γ) := by
  rw [charPairing_def, charPairing_def, ofAdd_neg, map_inv, Circle.coe_inv_eq_conj, RCLike.star_def]

theorem charPairing_sub (x y : G) (γ : PontryaginDual (Multiplicative G)) :
    charPairing (x - y) γ = charPairing x γ * star (charPairing y γ) := by
  rw [sub_eq_add_neg, charPairing_add, charPairing_neg]

theorem charPairing_mul (x : G) (γ ω : PontryaginDual (Multiplicative G)) :
    charPairing x (γ * ω) = charPairing x γ * charPairing x ω := by
  simp [Circle.coe_mul]

theorem charPairing_inv (x : G) (γ : PontryaginDual (Multiplicative G)) :
    charPairing x γ⁻¹ = star (charPairing x γ) := by
  rw [charPairing_def, charPairing_def, PontryaginDual.inv_apply, Circle.coe_inv_eq_conj,
    RCLike.star_def]

theorem norm_charPairing (x : G) (γ : PontryaginDual (Multiplicative G)) :
    ‖charPairing x γ‖ = 1 := by
  simp

theorem mul_star_charPairing (x : G) (γ : PontryaginDual (Multiplicative G)) :
    charPairing x γ * star (charPairing x γ) = 1 := by
  rw [← charPairing_inv, ← charPairing_mul, mul_inv_cancel, charPairing_one]

theorem star_mul_charPairing (x : G) (γ : PontryaginDual (Multiplicative G)) :
    star (charPairing x γ) * charPairing x γ = 1 := by
  rw [mul_comm, mul_star_charPairing]

theorem continuous_charPairing_left (γ : PontryaginDual (Multiplicative G)) :
    Continuous (fun x : G ↦ charPairing x γ) := by
  rw [show (fun x : G ↦ charPairing x γ) = fun x ↦ (γ (Multiplicative.ofAdd x) : ℂ) from
    funext fun _ ↦ charPairing_def _ _]
  exact (continuous_subtype_val.comp (map_continuous γ)).comp
    (multiplicativeHomeomorph G).symm.continuous

theorem continuous_charPairing_right (x : G) :
    Continuous (fun γ : PontryaginDual (Multiplicative G) ↦ charPairing x γ) := by
  have heval : Continuous (fun f : C(Multiplicative G, Circle) ↦ f (Multiplicative.ofAdd x)) :=
    continuous_eval_const (Multiplicative.ofAdd x)
  have hcomp : Continuous (fun γ : PontryaginDual (Multiplicative G) ↦
      γ (Multiplicative.ofAdd x)) :=
    heval.comp (ContinuousMonoidHom.isInducing_toContinuousMap (Multiplicative G) Circle).continuous
  rw [show (fun γ : PontryaginDual (Multiplicative G) ↦ charPairing x γ) =
      fun γ ↦ (γ (Multiplicative.ofAdd x) : ℂ) from funext fun _ ↦ charPairing_def _ _]
  exact continuous_subtype_val.comp hcomp

end CharPairing

section FourierDefinitions

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]

/-- **Definition 2.3(i)**: Fourier transform of `f : G → ℂ` with respect to `μ : Measure G`,
`fourierTransform μ f γ = ∫ x, f x * star (charPairing x γ) ∂μ`. -/
def fourierTransform (μ : Measure G) (f : G → ℂ)
    (γ : PontryaginDual (Multiplicative G)) : ℂ :=
  ∫ x, f x * star (charPairing x γ) ∂μ

theorem fourierTransform_def (μ : Measure G) (f : G → ℂ)
    (γ : PontryaginDual (Multiplicative G)) :
    fourierTransform μ f γ = ∫ x, f x * star (charPairing x γ) ∂μ := by
  unfold fourierTransform; rfl

@[simp]
theorem fourierTransform_apply (μ : Measure G) (f : G → ℂ)
    (γ : PontryaginDual (Multiplicative G)) :
    fourierTransform μ f γ = ∫ x, f x * star (charPairing x γ) ∂μ := by
  unfold fourierTransform; rfl

/-- Comparison between additive-group `fourierTransform` and `MeasureTheory.fourierTransform`
evaluated at `γ⁻¹`. -/
theorem fourierTransform_eq_measureTheory_inv (μ : Measure G) (f : G → ℂ)
    (γ : PontryaginDual (Multiplicative G)) :
    fourierTransform μ f γ =
      MeasureTheory.fourierTransform (G := Multiplicative G)
        (μ : Measure (Multiplicative G)) f γ⁻¹ := by
  let μ' : Measure (Multiplicative G) := μ
  have h1 : fourierTransform μ f γ = ∫ x, f x * star (charPairing x γ) ∂μ :=
    fourierTransform_def μ f γ
  have h2 : MeasureTheory.fourierTransform (G := Multiplicative G) μ' f γ⁻¹ =
      ∫ g : Multiplicative G, f g * (γ⁻¹ g : ℂ) ∂μ' :=
    MeasureTheory.fourierTransform_apply (G := Multiplicative G) μ' f γ⁻¹
  change fourierTransform μ f γ =
    MeasureTheory.fourierTransform (G := Multiplicative G) μ' f γ⁻¹
  rw [h1, h2]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change f x * star (charPairing x γ) = f x * (γ⁻¹ (Multiplicative.ofAdd x) : ℂ)
  rw [← charPairing_inv, charPairing_def]

/-- **Definition 2.3(i) (Fourier-Stieltjes transform)**:
`fourierStieltjes μ γ = ∫ x, star (charPairing x γ) ∂μ`. -/
def fourierStieltjes (μ : Measure G) (γ : PontryaginDual (Multiplicative G)) : ℂ :=
  ∫ x, star (charPairing x γ) ∂μ

theorem fourierStieltjes_def (μ : Measure G) (γ : PontryaginDual (Multiplicative G)) :
    fourierStieltjes μ γ = ∫ x, star (charPairing x γ) ∂μ := by
  unfold fourierStieltjes; rfl

@[simp]
theorem fourierStieltjes_apply (μ : Measure G) (γ : PontryaginDual (Multiplicative G)) :
    fourierStieltjes μ γ = ∫ x, star (charPairing x γ) ∂μ := by
  unfold fourierStieltjes; rfl

theorem fourierTransform_one_eq_fourierStieltjes (μ : Measure G)
    (γ : PontryaginDual (Multiplicative G)) :
    fourierTransform μ (fun _ ↦ (1 : ℂ)) γ = fourierStieltjes μ γ := by
  simp

theorem fourierTransform_indicator_support_eq_fourierStieltjes
    [SecondCountableTopology G] (μ : Measure G) (γ : PontryaginDual (Multiplicative G)) :
    fourierTransform μ (μ.support.indicator (fun _ ↦ (1 : ℂ))) γ = fourierStieltjes μ γ := by
  rw [fourierTransform_def, fourierStieltjes_def]
  refine integral_congr_ae ?_
  filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
  simp [hx]

theorem fourierTransform_zero (μ : Measure G) (γ : PontryaginDual (Multiplicative G)) :
    fourierTransform μ 0 γ = 0 := by
  simp

theorem fourierTransform_congr_ae {μ : Measure G} {f₁ f₂ : G → ℂ} (h : f₁ =ᵐ[μ] f₂)
    (γ : PontryaginDual (Multiplicative G)) :
    fourierTransform μ f₁ γ = fourierTransform μ f₂ γ :=
  integral_congr_ae (h.mono fun x hx ↦ congrArg (· * star (charPairing x γ)) hx)

theorem integrable_mul_star_charPairing [BorelSpace G] {μ : Measure G} {f : G → ℂ}
    (hf : Integrable f μ) (γ : PontryaginDual (Multiplicative G)) :
    Integrable (fun x ↦ f x * star (charPairing x γ)) μ := by
  refine hf.norm.mono'
    (hf.aestronglyMeasurable.mul ((continuous_charPairing_left γ).star).aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  simp

theorem fourierTransform_add [BorelSpace G] {μ : Measure G} {f₁ f₂ : G → ℂ}
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) (γ : PontryaginDual (Multiplicative G)) :
    fourierTransform μ (fun x ↦ f₁ x + f₂ x) γ =
      fourierTransform μ f₁ γ + fourierTransform μ f₂ γ := by
  rw [fourierTransform_def, fourierTransform_def, fourierTransform_def,
    ← integral_add (integrable_mul_star_charPairing hf₁ γ)
      (integrable_mul_star_charPairing hf₂ γ)]
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

theorem fourierTransform_sub [BorelSpace G] {μ : Measure G} {f₁ f₂ : G → ℂ}
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) (γ : PontryaginDual (Multiplicative G)) :
    fourierTransform μ (fun x ↦ f₁ x - f₂ x) γ =
      fourierTransform μ f₁ γ - fourierTransform μ f₂ γ := by
  rw [fourierTransform_def, fourierTransform_def, fourierTransform_def,
    ← integral_sub (integrable_mul_star_charPairing hf₁ γ)
      (integrable_mul_star_charPairing hf₂ γ)]
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

theorem fourierTransform_smul (μ : Measure G) (c : ℂ) (f : G → ℂ)
    (γ : PontryaginDual (Multiplicative G)) :
    fourierTransform μ (fun x ↦ c * f x) γ = c * fourierTransform μ f γ := by
  rw [fourierTransform_def, fourierTransform_def, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

theorem norm_fourierTransform_le (μ : Measure G) (f : G → ℂ)
    (γ : PontryaginDual (Multiplicative G)) :
    ‖fourierTransform μ f γ‖ ≤ ∫ x, ‖f x‖ ∂μ := by
  calc
    ‖fourierTransform μ f γ‖ = ‖∫ x, f x * star (charPairing x γ) ∂μ‖ := by
      rw [fourierTransform_def]
    _ ≤ ∫ x, ‖f x * star (charPairing x γ)‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖f x‖ ∂μ := integral_congr_ae (.of_forall fun x ↦ by simp)

theorem continuous_fourierTransform [T2Space G] [BorelSpace G] {μ : Measure G} [μ.Regular]
    {f : G → ℂ} (hf : Integrable f μ) : Continuous (fourierTransform μ f) := by
  let μ' : Measure (Multiplicative G) := μ
  have heq : fourierTransform μ f =
      PontryaginDual.l1FourierTransform (G := Multiplicative G) μ' f :=
    funext fun γ ↦ by
      rw [fourierTransform_def,
        PontryaginDual.l1FourierTransform_def (G := Multiplicative G) μ' f γ]
      rfl
  rw [heq]
  exact @PontryaginDual.continuous_l1FourierTransform (Multiplicative G) _ _
    TauCeti.instMeasurableSpaceMultiplicative (t2Space_multiplicative G)
    (TauCeti.instBorelSpaceMultiplicative (α := G)) μ' (regular_multiplicative G μ) f hf

theorem fourierTransform_mul_char (μ : Measure G) (f : G → ℂ)
    (ω γ : PontryaginDual (Multiplicative G)) :
    fourierTransform μ (fun x ↦ charPairing x ω * f x) (ω * γ) = fourierTransform μ f γ := by
  rw [fourierTransform_def, fourierTransform_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [charPairing_mul, star_mul']
  calc
    charPairing x ω * f x * (star (charPairing x ω) * star (charPairing x γ))
        = (charPairing x ω * star (charPairing x ω)) * (f x * star (charPairing x γ)) := by ring
    _ = f x * star (charPairing x γ) := by rw [mul_star_charPairing, one_mul]

theorem fourierTransform_mul_inv_char (μ : Measure G) (f : G → ℂ)
    (ω γ : PontryaginDual (Multiplicative G)) :
    fourierTransform μ (fun x ↦ star (charPairing x ω) * f x) γ =
      fourierTransform μ f (ω * γ) := by
  rw [← fourierTransform_mul_char μ (fun x ↦ star (charPairing x ω) * f x) ω γ]
  refine fourierTransform_congr_ae (.of_forall fun x ↦ ?_) (ω * γ)
  rw [← mul_assoc, mul_star_charPairing, one_mul]

end FourierDefinitions

section InverseFourierDefinitions

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]
  [MeasurableSpace (PontryaginDual (Multiplicative G))]

/-- **Definition 2.3(ii)**: inverse Fourier transform of `φ : Ĝ → ℂ` with respect to
`ν : Measure Ĝ`, `inverseFourierTransform ν φ x = ∫ γ, φ γ * charPairing x γ ∂ν`. -/
def inverseFourierTransform (ν : Measure (PontryaginDual (Multiplicative G)))
    (φ : PontryaginDual (Multiplicative G) → ℂ) (x : G) : ℂ :=
  ∫ γ, φ γ * charPairing x γ ∂ν

theorem inverseFourierTransform_def (ν : Measure (PontryaginDual (Multiplicative G)))
    (φ : PontryaginDual (Multiplicative G) → ℂ) (x : G) :
    inverseFourierTransform ν φ x = ∫ γ, φ γ * charPairing x γ ∂ν := by
  unfold inverseFourierTransform; rfl

@[simp]
theorem inverseFourierTransform_apply (ν : Measure (PontryaginDual (Multiplicative G)))
    (φ : PontryaginDual (Multiplicative G) → ℂ) (x : G) :
    inverseFourierTransform ν φ x = ∫ γ, φ γ * charPairing x γ ∂ν := by
  unfold inverseFourierTransform; rfl

theorem inverseFourierTransform_zero (ν : Measure (PontryaginDual (Multiplicative G))) (x : G) :
    inverseFourierTransform ν 0 x = 0 := by
  simp

theorem inverseFourierTransform_congr_ae {ν : Measure (PontryaginDual (Multiplicative G))}
    {φ₁ φ₂ : PontryaginDual (Multiplicative G) → ℂ} (h : φ₁ =ᵐ[ν] φ₂) (x : G) :
    inverseFourierTransform ν φ₁ x = inverseFourierTransform ν φ₂ x :=
  integral_congr_ae (h.mono fun γ hγ ↦ congrArg (· * charPairing x γ) hγ)

theorem integrable_mul_charPairing [BorelSpace (PontryaginDual (Multiplicative G))]
    {ν : Measure (PontryaginDual (Multiplicative G))}
    {φ : PontryaginDual (Multiplicative G) → ℂ} (hφ : Integrable φ ν) (x : G) :
    Integrable (fun γ ↦ φ γ * charPairing x γ) ν := by
  refine hφ.norm.mono'
    (hφ.aestronglyMeasurable.mul (continuous_charPairing_right x).aestronglyMeasurable)
    (.of_forall fun γ ↦ ?_)
  simp

theorem inverseFourierTransform_add [BorelSpace (PontryaginDual (Multiplicative G))]
    {ν : Measure (PontryaginDual (Multiplicative G))}
    {φ₁ φ₂ : PontryaginDual (Multiplicative G) → ℂ}
    (hφ₁ : Integrable φ₁ ν) (hφ₂ : Integrable φ₂ ν) (x : G) :
    inverseFourierTransform ν (fun γ ↦ φ₁ γ + φ₂ γ) x =
      inverseFourierTransform ν φ₁ x + inverseFourierTransform ν φ₂ x := by
  rw [inverseFourierTransform_def, inverseFourierTransform_def, inverseFourierTransform_def,
    ← integral_add (integrable_mul_charPairing hφ₁ x) (integrable_mul_charPairing hφ₂ x)]
  exact integral_congr_ae (.of_forall fun γ ↦ by ring)

theorem inverseFourierTransform_smul (ν : Measure (PontryaginDual (Multiplicative G))) (c : ℂ)
    (φ : PontryaginDual (Multiplicative G) → ℂ) (x : G) :
    inverseFourierTransform ν (fun γ ↦ c * φ γ) x = c * inverseFourierTransform ν φ x := by
  rw [inverseFourierTransform_def, inverseFourierTransform_def, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun γ ↦ by ring)

theorem norm_inverseFourierTransform_le (ν : Measure (PontryaginDual (Multiplicative G)))
    (φ : PontryaginDual (Multiplicative G) → ℂ) (x : G) :
    ‖inverseFourierTransform ν φ x‖ ≤ ∫ γ, ‖φ γ‖ ∂ν := by
  calc
    ‖inverseFourierTransform ν φ x‖ = ‖∫ γ, φ γ * charPairing x γ ∂ν‖ := by
      rw [inverseFourierTransform_def]
    _ ≤ ∫ γ, ‖φ γ * charPairing x γ‖ ∂ν := norm_integral_le_integral_norm _
    _ = ∫ γ, ‖φ γ‖ ∂ν := integral_congr_ae (.of_forall fun γ ↦ by simp)

end InverseFourierDefinitions

/-! ### Definitions 2.5 and 2.11: `(p, q)`-Bessel, frame, Plancherel, and frame-spectral measures -/

section FrameDefinitions

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
  [MeasurableSpace (PontryaginDual (Multiplicative G))]

/-- **Definition 2.5 (Bessel bound)**: `ν` is `(p, q)`-Bessel for `μ` with bound `B > 0`. -/
def IsPQBesselMeasureWith (p q B : ℝ) (μ : Measure G)
    (ν : Measure (PontryaginDual (Multiplicative G))) : Prop :=
  1 < p ∧ 1 < q ∧ 0 < B ∧
    ∀ f : G → ℂ, MemLp f (ENNReal.ofReal p) μ →
      MemLp (fourierTransform μ f) (ENNReal.ofReal q) ν ∧
        eLpNorm (fourierTransform μ f) (ENNReal.ofReal q) ν ^ q ≤
          ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) μ ^ q

/-- **Definition 2.5 (`L^1 ∩ L^p` domain)**: `ν` is `(p, q)`-Bessel for `μ` on `L^1 ∩ L^p`. -/
def IsPQBesselMeasureOnL1InterLpWith (p q B : ℝ) (μ : Measure G)
    (ν : Measure (PontryaginDual (Multiplicative G))) : Prop :=
  1 < p ∧ 1 < q ∧ 0 < B ∧
    ∀ f : G → ℂ, Integrable f μ → MemLp f (ENNReal.ofReal p) μ →
      MemLp (fourierTransform μ f) (ENNReal.ofReal q) ν ∧
        eLpNorm (fourierTransform μ f) (ENNReal.ofReal q) ν ^ q ≤
          ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) μ ^ q

/-- **Definition 2.5**: `ν` is a `(p, q)`-Bessel measure for `μ`. -/
def IsPQBesselMeasure (p q : ℝ) (μ : Measure G)
    (ν : Measure (PontryaginDual (Multiplicative G))) : Prop :=
  ∃ B : ℝ, IsPQBesselMeasureWith p q B μ ν

/-- **Definition 2.5 (`L^1 ∩ L^p` version for infinite measures)**: `∃ B > 0`. -/
def IsPQBesselMeasureOnL1InterLp (p q : ℝ) (μ : Measure G)
    (ν : Measure (PontryaginDual (Multiplicative G))) : Prop :=
  ∃ B : ℝ, IsPQBesselMeasureOnL1InterLpWith p q B μ ν

/-- **Definition 2.5 (`(p, q)`-frame measure with bounds `0 < A ≤ B`)**. -/
def IsPQFrameMeasureWith (p q A B : ℝ) (μ : Measure G)
    (ν : Measure (PontryaginDual (Multiplicative G))) : Prop :=
  1 < p ∧ 1 < q ∧ 0 < A ∧ A ≤ B ∧
    ∀ f : G → ℂ, MemLp f (ENNReal.ofReal p) μ →
      MemLp (fourierTransform μ f) (ENNReal.ofReal q) ν ∧
        ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) μ ^ q ≤
          eLpNorm (fourierTransform μ f) (ENNReal.ofReal q) ν ^ q ∧
        eLpNorm (fourierTransform μ f) (ENNReal.ofReal q) ν ^ q ≤
          ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) μ ^ q

/-- **Definition 2.5**: `ν` is a `(p, q)`-frame measure for `μ`. -/
def IsPQFrameMeasure (p q : ℝ) (μ : Measure G)
    (ν : Measure (PontryaginDual (Multiplicative G))) : Prop :=
  ∃ A B : ℝ, IsPQFrameMeasureWith p q A B μ ν

/-- **Definition 2.5 (`p = q = 2`)**: `ν` is a frame measure for `μ` with bounds `A, B`. -/
def IsFrameMeasureWith (A B : ℝ) (μ : Measure G)
    (ν : Measure (PontryaginDual (Multiplicative G))) : Prop :=
  IsPQFrameMeasureWith 2 2 A B μ ν

/-- **Definition 2.5 (`p = q = 2`)**: `ν` is a frame measure for `μ`. -/
def IsFrameMeasure (μ : Measure G)
    (ν : Measure (PontryaginDual (Multiplicative G))) : Prop :=
  IsPQFrameMeasure 2 2 μ ν

/-- **Definition 2.5 (`A = B = 1`)**: `ν` is a `(p, q)`-Plancherel measure for `μ`. -/
def IsPQPlancherelMeasure (p q : ℝ) (μ : Measure G)
    (ν : Measure (PontryaginDual (Multiplicative G))) : Prop :=
  IsPQFrameMeasureWith p q 1 1 μ ν

omit [MeasurableSpace (PontryaginDual (Multiplicative G))] in
/-- **Definition 2.11**: countable set `Ω ⊆ Ĝ` forming a `q`-frame for `L^p(μ)`. -/
def IsQFrameForLpWith (p q A B : ℝ) (μ : Measure G)
    (Ω : Set (PontryaginDual (Multiplicative G))) : Prop :=
  1 < p ∧ 1 < q ∧ 0 < A ∧ A ≤ B ∧ Ω.Countable ∧
    ∀ f : G → ℂ, MemLp f (ENNReal.ofReal p) μ →
      ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) μ ^ q ≤
        (∑' ω : Ω, ‖fourierTransform μ f ω.1‖ₑ ^ q) ∧
      (∑' ω : Ω, ‖fourierTransform μ f ω.1‖ₑ ^ q) ≤
        ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) μ ^ q

omit [MeasurableSpace (PontryaginDual (Multiplicative G))] in
/-- Weighted `q`-frame family `{(c ω)^(1/q) * e_ω}_{ω ∈ Ω}` for `L^p(μ)` (used in the repaired
converse of Remark 2.12). -/
def IsWeightedQFrameForLpWith (p q A B : ℝ) (μ : Measure G)
    (Ω : Set (PontryaginDual (Multiplicative G))) (c : Ω → ℝ) : Prop :=
  1 < p ∧ 1 < q ∧ 0 < A ∧ A ≤ B ∧ Ω.Countable ∧ (∀ ω, 0 < c ω) ∧
    ∀ f : G → ℂ, MemLp f (ENNReal.ofReal p) μ →
      ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) μ ^ q ≤
        (∑' ω : Ω, ENNReal.ofReal (c ω) * ‖fourierTransform μ f ω.1‖ₑ ^ q) ∧
      (∑' ω : Ω, ENNReal.ofReal (c ω) * ‖fourierTransform μ f ω.1‖ₑ ^ q) ≤
        ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) μ ^ q

omit [MeasurableSpace (PontryaginDual (Multiplicative G))] in
/-- **Definition 2.11**: `μ` is `(p, q)`-frame-spectral with `(p, q)`-frame-spectrum `Ω`. -/
def IsPQFrameSpectralWith (p q : ℝ) (μ : Measure G)
    (Ω : Set (PontryaginDual (Multiplicative G))) : Prop :=
  ∃ A B : ℝ, IsQFrameForLpWith p q A B μ Ω

omit [MeasurableSpace (PontryaginDual (Multiplicative G))] in
/-- **Definition 2.11**: `μ` is a `(p, q)`-frame-spectral measure. -/
def IsPQFrameSpectral (p q : ℝ) (μ : Measure G) : Prop :=
  ∃ Ω : Set (PontryaginDual (Multiplicative G)), IsPQFrameSpectralWith p q μ Ω

theorem isPQBesselMeasureWith_iff {p q B : ℝ} {μ : Measure G}
    {ν : Measure (PontryaginDual (Multiplicative G))} :
    IsPQBesselMeasureWith p q B μ ν ↔
      1 < p ∧ 1 < q ∧ 0 < B ∧ ∀ f : G → ℂ, MemLp f (ENNReal.ofReal p) μ →
        MemLp (fourierTransform μ f) (ENNReal.ofReal q) ν ∧
          eLpNorm (fourierTransform μ f) (ENNReal.ofReal q) ν ^ q ≤
            ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) μ ^ q := by
  unfold IsPQBesselMeasureWith; rfl

theorem isPQBesselMeasureOnL1InterLpWith_iff {p q B : ℝ} {μ : Measure G}
    {ν : Measure (PontryaginDual (Multiplicative G))} :
    IsPQBesselMeasureOnL1InterLpWith p q B μ ν ↔
      1 < p ∧ 1 < q ∧ 0 < B ∧
        ∀ f : G → ℂ, Integrable f μ → MemLp f (ENNReal.ofReal p) μ →
          MemLp (fourierTransform μ f) (ENNReal.ofReal q) ν ∧
            eLpNorm (fourierTransform μ f) (ENNReal.ofReal q) ν ^ q ≤
              ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) μ ^ q := by
  unfold IsPQBesselMeasureOnL1InterLpWith; rfl

theorem isPQBesselMeasure_iff {p q : ℝ} {μ : Measure G}
    {ν : Measure (PontryaginDual (Multiplicative G))} :
    IsPQBesselMeasure p q μ ν ↔ ∃ B : ℝ, IsPQBesselMeasureWith p q B μ ν := by
  unfold IsPQBesselMeasure; rfl

theorem isPQBesselMeasureOnL1InterLp_iff {p q : ℝ} {μ : Measure G}
    {ν : Measure (PontryaginDual (Multiplicative G))} :
    IsPQBesselMeasureOnL1InterLp p q μ ν ↔
      ∃ B : ℝ, IsPQBesselMeasureOnL1InterLpWith p q B μ ν := by
  unfold IsPQBesselMeasureOnL1InterLp; rfl

theorem isPQFrameMeasureWith_iff {p q A B : ℝ} {μ : Measure G}
    {ν : Measure (PontryaginDual (Multiplicative G))} :
    IsPQFrameMeasureWith p q A B μ ν ↔
      1 < p ∧ 1 < q ∧ 0 < A ∧ A ≤ B ∧ ∀ f : G → ℂ, MemLp f (ENNReal.ofReal p) μ →
        MemLp (fourierTransform μ f) (ENNReal.ofReal q) ν ∧
          ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) μ ^ q ≤
            eLpNorm (fourierTransform μ f) (ENNReal.ofReal q) ν ^ q ∧
          eLpNorm (fourierTransform μ f) (ENNReal.ofReal q) ν ^ q ≤
            ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) μ ^ q := by
  unfold IsPQFrameMeasureWith; rfl

theorem isPQFrameMeasure_iff {p q : ℝ} {μ : Measure G}
    {ν : Measure (PontryaginDual (Multiplicative G))} :
    IsPQFrameMeasure p q μ ν ↔ ∃ A B : ℝ, IsPQFrameMeasureWith p q A B μ ν := by
  unfold IsPQFrameMeasure; rfl

theorem isFrameMeasureWith_iff {A B : ℝ} {μ : Measure G}
    {ν : Measure (PontryaginDual (Multiplicative G))} :
    IsFrameMeasureWith A B μ ν ↔ IsPQFrameMeasureWith 2 2 A B μ ν := by
  unfold IsFrameMeasureWith; rfl

theorem isFrameMeasure_iff {μ : Measure G}
    {ν : Measure (PontryaginDual (Multiplicative G))} :
    IsFrameMeasure μ ν ↔ IsPQFrameMeasure 2 2 μ ν := by
  unfold IsFrameMeasure; rfl

theorem isPQPlancherelMeasure_iff {p q : ℝ} {μ : Measure G}
    {ν : Measure (PontryaginDual (Multiplicative G))} :
    IsPQPlancherelMeasure p q μ ν ↔ IsPQFrameMeasureWith p q 1 1 μ ν := by
  unfold IsPQPlancherelMeasure; rfl

omit [MeasurableSpace (PontryaginDual (Multiplicative G))] in
theorem isQFrameForLpWith_iff {p q A B : ℝ} {μ : Measure G}
    {Ω : Set (PontryaginDual (Multiplicative G))} :
    IsQFrameForLpWith p q A B μ Ω ↔
      1 < p ∧ 1 < q ∧ 0 < A ∧ A ≤ B ∧ Ω.Countable ∧
        ∀ f : G → ℂ, MemLp f (ENNReal.ofReal p) μ →
          ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) μ ^ q ≤
            (∑' ω : Ω, ‖fourierTransform μ f ω.1‖ₑ ^ q) ∧
          (∑' ω : Ω, ‖fourierTransform μ f ω.1‖ₑ ^ q) ≤
            ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) μ ^ q := by
  unfold IsQFrameForLpWith; rfl

omit [MeasurableSpace (PontryaginDual (Multiplicative G))] in
theorem isWeightedQFrameForLpWith_iff {p q A B : ℝ} {μ : Measure G}
    {Ω : Set (PontryaginDual (Multiplicative G))} {c : Ω → ℝ} :
    IsWeightedQFrameForLpWith p q A B μ Ω c ↔
      1 < p ∧ 1 < q ∧ 0 < A ∧ A ≤ B ∧ Ω.Countable ∧ (∀ ω, 0 < c ω) ∧
        ∀ f : G → ℂ, MemLp f (ENNReal.ofReal p) μ →
          ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) μ ^ q ≤
            (∑' ω : Ω, ENNReal.ofReal (c ω) * ‖fourierTransform μ f ω.1‖ₑ ^ q) ∧
          (∑' ω : Ω, ENNReal.ofReal (c ω) * ‖fourierTransform μ f ω.1‖ₑ ^ q) ≤
            ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) μ ^ q := by
  unfold IsWeightedQFrameForLpWith; rfl

omit [MeasurableSpace (PontryaginDual (Multiplicative G))] in
theorem isPQFrameSpectralWith_iff {p q : ℝ} {μ : Measure G}
    {Ω : Set (PontryaginDual (Multiplicative G))} :
    IsPQFrameSpectralWith p q μ Ω ↔ ∃ A B : ℝ, IsQFrameForLpWith p q A B μ Ω := by
  unfold IsPQFrameSpectralWith; rfl

omit [MeasurableSpace (PontryaginDual (Multiplicative G))] in
theorem isPQFrameSpectral_iff {p q : ℝ} {μ : Measure G} :
    IsPQFrameSpectral p q μ ↔
      ∃ Ω : Set (PontryaginDual (Multiplicative G)), IsPQFrameSpectralWith p q μ Ω := by
  unfold IsPQFrameSpectral; rfl

theorem IsPQFrameMeasureWith.toBessel {p q A B : ℝ} {μ : Measure G}
    {ν : Measure (PontryaginDual (Multiplicative G))} (h : IsPQFrameMeasureWith p q A B μ ν) :
    IsPQBesselMeasureWith p q B μ ν :=
  ⟨h.1, h.2.1, lt_of_lt_of_le h.2.2.1 h.2.2.2.1, fun f hf ↦
    ⟨(h.2.2.2.2 f hf).1, (h.2.2.2.2 f hf).2.2⟩⟩

theorem IsPQFrameMeasure.toBessel {p q : ℝ} {μ : Measure G}
    {ν : Measure (PontryaginDual (Multiplicative G))} (h : IsPQFrameMeasure p q μ ν) :
    IsPQBesselMeasure p q μ ν :=
  let ⟨_, B, hAB⟩ := h
  ⟨B, hAB.toBessel⟩

end FrameDefinitions

end Papers.arxiv_2103_14993
