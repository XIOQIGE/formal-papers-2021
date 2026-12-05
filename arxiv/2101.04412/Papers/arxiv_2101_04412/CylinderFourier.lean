module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, "Quantum confinement in
   $\alpha$-Grushin planes", arXiv:2101.04412 (v1), https://arxiv.org/abs/2101.04412. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2101_04412.CylinderManifold
public import Papers.arxiv_2101_04412.GrushinDifferential
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.MeasureTheory.Function.Lp.Product

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Cylindrical Hilbert Spaces, Gauge Transform, and Partial Fourier Transform

This module formalizes the cylindrical $L^2$ Hilbert spaces, test-function embeddings and density,
unitary gauge transformation $\widetilde{U}_\alpha$, circle Fourier orthonormal basis, and partial
Fourier transform $\widetilde{\mathcal{F}}_2$ on $\widetilde{M}_\alpha$ for Section 3
(`The compactification of M_α`, `Quantum_confinement.tex:366-385`) of Eugenio Pozzoli,
*Quantum confinement in $\alpha$-Grushin planes* (`arXiv:2101.04412v1`) under standard Lean
axioms.

## Main declarations

* `CylManifoldL2`, `CylProdL2`, `CylFlatProdL2`, `CylDirectSumL2`: cylindrical $L^2$ spaces.
* `cylTestToLp`, `cylFlatTestToLp`, `cylTestSubmodule`, `cylFlatTestSubmodule`,
  `dense_cylFlatTestSubmodule`, `dense_cylTestSubmodule`: embeddings and density of `CylTestFun`.
* `cylManifoldToProdL2`, `cylGaugeEquiv`, `cylFourierChar`, `cylCircleFourierBasis`,
  `cylFourierModeTest`, `cylPartialFourierEquiv`, `cylTotalEquiv`: unitary reductions and Fourier
  mode test functions.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Distributions ENNReal InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2101_04412

private lemma two_pi_pos_cyl : 0 < 2 * Real.pi := by positivity

local instance instFactTwoPiPosCylFourier : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos_cyl⟩

/-! ### 1. Cylindrical Hilbert Spaces and Test-Function Embeddings -/

/-- The manifold Hilbert space $L^2(\widetilde{M}_\alpha)$ with respect to the Riemannian volume
measure of `GrushinCylinder α`. -/
abbrev CylManifoldL2 (α : ℝ) : Type :=
  Lp ℂ 2 (TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (GrushinCylinder α))

/-- The weighted cylindrical product Hilbert space
$L^2(\mathbb{R}^+ \times S^1, x^{-\alpha}\,\mathrm{d}x\,\mathrm{d}\theta)$. -/
abbrev CylProdL2 (α : ℝ) : Type := Lp ℂ 2 (cylMeasure α)

/-- The unweighted flat cylindrical product Hilbert space
$L^2(\mathbb{R}^+ \times S^1, \mathrm{d}x\,\mathrm{d}\theta)$. -/
abbrev CylFlatProdL2 : Type :=
  Lp ℂ 2 ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (AddCircle (2 * Real.pi))))

/-- The discrete direct-sum Hilbert space
$\ell^2(\mathbb{Z}; L^2(\mathbb{R}^+, \mathrm{d}x))$. -/
abbrev CylDirectSumL2 : Type := lp (fun _ : ℤ ↦ GrushinFiberL2) 2

private lemma cylFlatMeasure_eq_restrict :
    ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (AddCircle (2 * Real.pi)))) =
      (volume : Measure (ℝ × AddCircle (2 * Real.pi))).restrict (Ioi (0 : ℝ) ×ˢ Set.univ) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

private lemma cylWeight_measurable (α : ℝ) :
    Measurable (fun p : ℝ × AddCircle (2 * Real.pi) ↦
      ENNReal.ofReal (grushinVolumeDensity α p.1)) := by
  simp_rw [grushinVolumeDensity_def]
  exact ENNReal.continuous_ofReal.measurable.comp
    ((measurable_id.pow_const (-α)).comp measurable_fst)

theorem cylMeasure_eq_withDensity_flat (α : ℝ) :
    cylMeasure α =
      ((volume.restrict (Ioi (0 : ℝ))).prod
        (volume : Measure (AddCircle (2 * Real.pi)))).withDensity
        (fun p ↦ ENNReal.ofReal (grushinVolumeDensity α p.1)) := by
  ext s hs
  rw [cylMeasure_def, withDensity_apply _ hs, Measure.prod_apply hs]
  have hw1 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (grushinVolumeDensity α x)) := by
    simp_rw [grushinVolumeDensity_def]
    exact ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const (-α))
  rw [lintegral_withDensity_eq_lintegral_mul _ hw1 (measurable_measure_prodMk_left hs),
    ← lintegral_indicator hs, lintegral_prod _ ((cylWeight_measurable α).indicator hs).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  have hind : (fun θ : AddCircle (2 * Real.pi) ↦
      s.indicator (fun p : ℝ × AddCircle (2 * Real.pi) ↦
        ENNReal.ofReal (grushinVolumeDensity α p.1)) (x, θ)) =
      (Prod.mk x ⁻¹' s).indicator (fun _ ↦ ENNReal.ofReal (grushinVolumeDensity α x)) := by
    funext θ; by_cases h : (x, θ) ∈ s <;> simp [h]
  rw [hind, lintegral_indicator (hs.preimage measurable_prodMk_left), setLIntegral_const]; rfl

theorem cylMeasure_zero :
    cylMeasure 0 =
      (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (AddCircle (2 * Real.pi))) := by
  rw [cylMeasure_eq_withDensity_flat, show (fun p : ℝ × AddCircle (2 * Real.pi) ↦
    ENNReal.ofReal (grushinVolumeDensity 0 p.1)) = 1 from funext fun _ ↦ by simp, withDensity_one]

/-- Every cylindrical test function `ψ : CylTestFun` belongs to `L²(cylMeasure α)`. -/
theorem memLp_cylTestFun_cylMeasure (α : ℝ) (ψ : CylTestFun) :
    MemLp (ψ : ℝ × AddCircle (2 * Real.pi) → ℂ) 2 (cylMeasure α) := by
  let K := tsupport (ψ : ℝ × AddCircle (2 * Real.pi) → ℂ)
  let _ : IsFiniteMeasure ((cylMeasure α).restrict K) :=
    ⟨by simpa [Measure.restrict_apply_univ] using
      cylMeasure_lt_top_of_isCompact_subset (α := α) ψ.hasCompactSupport ψ.tsupport_subset⟩
  obtain ⟨C, hC⟩ := ψ.hasCompactSupport.exists_bound_of_continuousOn ψ.continuous.continuousOn
  have hbound : ∀ p, ‖ψ p‖ ≤ max C 0 := fun p ↦ by
    by_cases hp : p ∈ K
    · exact (hC p hp).trans (le_max_left _ _)
    · simp [image_eq_zero_of_notMem_tsupport hp]
  have hmem := MemLp.of_bound (p := 2) (μ := (cylMeasure α).restrict K)
    ψ.continuous.aestronglyMeasurable (max C 0) (Eventually.of_forall hbound)
  rw [← memLp_indicator_iff_restrict ψ.hasCompactSupport.isClosed.measurableSet.nullMeasurableSet]
    at hmem
  simpa only [Set.indicator_eq_self.mpr (subset_tsupport (ψ : ℝ × AddCircle (2 * Real.pi) → ℂ))]
    using hmem

/-- Every cylindrical test function `ψ : CylTestFun` belongs to `CylFlatProdL2`. -/
theorem memLp_cylTestFun_flat (ψ : CylTestFun) :
    MemLp (ψ : ℝ × AddCircle (2 * Real.pi) → ℂ) 2
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (AddCircle (2 * Real.pi)))) :=
  cylMeasure_zero ▸ memLp_cylTestFun_cylMeasure 0 ψ

/-- Canonical $\mathbb{C}$-linear embedding of `CylTestFun` into `CylProdL2 α`. -/
def cylTestToLp (α : ℝ) : CylTestFun →ₗ[ℂ] CylProdL2 α where
  toFun ψ := (memLp_cylTestFun_cylMeasure α ψ).toLp ψ
  map_add' φ ψ := by rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (.of_eq (by ext; rfl))
  map_smul' c ψ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_eq (by ext; rfl))

@[simp]
theorem cylTestToLp_apply (α : ℝ) (ψ : CylTestFun) :
    cylTestToLp α ψ = (memLp_cylTestFun_cylMeasure α ψ).toLp ψ := by rfl

theorem coeFn_cylTestToLp (α : ℝ) (ψ : CylTestFun) : ⇑(cylTestToLp α ψ) =ᵐ[cylMeasure α] ψ :=
  (memLp_cylTestFun_cylMeasure α ψ).coeFn_toLp

/-- Canonical $\mathbb{C}$-linear embedding of `CylTestFun` into `CylFlatProdL2`. -/
def cylFlatTestToLp : CylTestFun →ₗ[ℂ] CylFlatProdL2 where
  toFun ψ := (memLp_cylTestFun_flat ψ).toLp ψ
  map_add' φ ψ := by rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (.of_eq (by ext; rfl))
  map_smul' c ψ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_eq (by ext; rfl))

@[simp]
theorem cylFlatTestToLp_apply (ψ : CylTestFun) :
    cylFlatTestToLp ψ = (memLp_cylTestFun_flat ψ).toLp ψ := by rfl

theorem coeFn_cylFlatTestToLp (ψ : CylTestFun) :
    ⇑(cylFlatTestToLp ψ) =ᵐ[
      (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (AddCircle (2 * Real.pi)))] ψ :=
  (memLp_cylTestFun_flat ψ).coeFn_toLp

theorem injective_cylTestToLp (α : ℝ) : Function.Injective (cylTestToLp α) := by
  intro φ ψ h
  have hae_m : (φ : ℝ × AddCircle (2 * Real.pi) → ℂ) =ᵐ[cylMeasure α] ψ :=
    (coeFn_cylTestToLp α φ).symm.trans (by rw [h]; exact coeFn_cylTestToLp α ψ)
  rw [EventuallyEq, cylMeasure_eq_withDensity_flat, ae_withDensity_iff (cylWeight_measurable α),
    cylFlatMeasure_eq_restrict,
    ae_restrict_iff' (isOpen_Ioi.prod isOpen_univ).measurableSet] at hae_m
  have hae_vol : (φ : ℝ × AddCircle (2 * Real.pi) → ℂ) =ᵐ[volume] ψ := by
    filter_upwards [hae_m] with p hp
    by_cases hp_mem : p ∈ Ioi (0 : ℝ) ×ˢ (Set.univ : Set (AddCircle (2 * Real.pi)))
    · exact hp hp_mem (ENNReal.ofReal_pos.mpr (grushinVolumeDensity_pos α hp_mem.1)).ne'
    · rw [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hp_mem (φ.tsupport_subset hmem)),
        image_eq_zero_of_notMem_tsupport (fun hmem ↦ hp_mem (ψ.tsupport_subset hmem))]
  exact DFunLike.coe_injective (Measure.eq_of_ae_eq hae_vol φ.continuous ψ.continuous)

theorem injective_cylFlatTestToLp : Function.Injective cylFlatTestToLp := by
  intro φ ψ h
  apply injective_cylTestToLp 0
  apply Lp.ext
  have hae := (coeFn_cylFlatTestToLp φ).symm.trans (h ▸ coeFn_cylFlatTestToLp ψ)
  rw [← cylMeasure_zero] at hae
  exact (coeFn_cylTestToLp 0 φ).trans (hae.trans (coeFn_cylTestToLp 0 ψ).symm)

/-- The dense $\mathbb{C}$-submodule of cylindrical test functions in `CylProdL2 α`. -/
def cylTestSubmodule (α : ℝ) : Submodule ℂ (CylProdL2 α) := LinearMap.range (cylTestToLp α)

@[simp]
theorem mem_cylTestSubmodule_iff (α : ℝ) (u : CylProdL2 α) :
    u ∈ cylTestSubmodule α ↔ ∃ ψ : CylTestFun, cylTestToLp α ψ = u := Iff.rfl

theorem cylTestToLp_mem_cylTestSubmodule (α : ℝ) (ψ : CylTestFun) :
    cylTestToLp α ψ ∈ cylTestSubmodule α := ⟨ψ, rfl⟩

/-- The dense $\mathbb{C}$-submodule of cylindrical test functions in `CylFlatProdL2`. -/
def cylFlatTestSubmodule : Submodule ℂ CylFlatProdL2 := LinearMap.range cylFlatTestToLp

@[simp]
theorem mem_cylFlatTestSubmodule_iff (u : CylFlatProdL2) :
    u ∈ cylFlatTestSubmodule ↔ ∃ ψ : CylTestFun, cylFlatTestToLp ψ = u := Iff.rfl

theorem cylFlatTestToLp_mem_cylFlatTestSubmodule (ψ : CylTestFun) :
    cylFlatTestToLp ψ ∈ cylFlatTestSubmodule := ⟨ψ, rfl⟩

/-! ### 2. Unitary Equivalences: Manifold, Gauge $\widetilde{U}_\alpha$, and Partial Fourier -/

private def cylProdToManifoldRaw (α : ℝ) (p : ℝ × AddCircle (2 * Real.pi)) : GrushinCylinder α :=
  TauCeti.WithMetric.toWithMetric (cylGrushinMetric α)
    (if h : 0 < p.1 then ⟨p.1, mem_grushinOpenPosReal_iff.mpr h⟩
      else ⟨1, mem_grushinOpenPosReal_iff.mpr one_pos⟩,
      TauCeti.WithMetric.toWithMetric (TauCeti.Manifold.flatAddCircleMetric (2 * Real.pi)) p.2)

private lemma measurable_cylProdToManifoldRaw (α : ℝ) :
    Measurable (cylProdToManifoldRaw α) := by
  refine TauCeti.WithMetric.continuous_toWithMetric.measurable.comp ?_
  have hfst : Measurable (fun p : ℝ × AddCircle (2 * Real.pi) ↦
      if h : 0 < p.1 then (⟨p.1, mem_grushinOpenPosReal_iff.mpr h⟩ : grushinOpenPosReal)
      else ⟨1, mem_grushinOpenPosReal_iff.mpr one_pos⟩) := by
    have hemb := grushinOpenPosReal.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
    rw [← hemb.measurable_comp_iff]
    have hmeas : Measurable (fun p : ℝ × AddCircle (2 * Real.pi) ↦ if 0 < p.1 then p.1 else 1) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_fst)
        measurable_fst measurable_const
    convert hmeas using 1
    funext p; dsimp only [Function.comp_apply]; split_ifs <;> rfl
  exact hfst.prodMk (TauCeti.WithMetric.continuous_toWithMetric.measurable.comp measurable_snd)

private lemma cylProdToManifoldRaw_comp_toProd (α : ℝ) :
    cylProdToManifoldRaw α ∘ grushinCylinderToProd α = id := by
  funext q
  rw [Function.comp_apply, cylProdToManifoldRaw, grushinCylinderToProd_apply]
  have hx : 0 < (q.ofWithMetric.1 : ℝ) := mem_grushinOpenPosReal_iff.mp q.ofWithMetric.1.2
  split_ifs with h
  · rw [Subtype.eta, TauCeti.WithMetric.toWithMetric_ofWithMetric, Prod.mk.eta,
      TauCeti.WithMetric.toWithMetric_ofWithMetric]; rfl
  · exact absurd hx h

private lemma toProd_comp_cylProdToManifoldRaw_ae (α : ℝ) :
    grushinCylinderToProd α ∘ cylProdToManifoldRaw α =ᵐ[cylMeasure α] id := by
  rw [EventuallyEq, cylMeasure_eq_withDensity_flat, ae_withDensity_iff (cylWeight_measurable α),
    cylFlatMeasure_eq_restrict, ae_restrict_iff' (isOpen_Ioi.prod isOpen_univ).measurableSet]
  refine Eventually.of_forall fun p hp _ ↦ ?_
  dsimp only [Function.comp_apply, id_eq, cylProdToManifoldRaw]
  split_ifs with h
  · simp [grushinCylinderToProd_apply]
  · exact absurd hp.1 h

/-- The chart map `grushinCylinderToProd α` is measure-preserving from the Riemannian volume
measure on `GrushinCylinder α` to `cylMeasure α`. -/
theorem measurePreserving_grushinCylinderToProd (α : ℝ) :
    MeasurePreserving (grushinCylinderToProd α)
      (TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (GrushinCylinder α)) (cylMeasure α) :=
  ⟨(measurableEmbedding_grushinCylinderToProd α).measurable,
    map_grushinCylinderToProd_riemannianVolume α⟩

private lemma measurePreserving_cylProdToManifoldRaw (α : ℝ) :
    MeasurePreserving (cylProdToManifoldRaw α) (cylMeasure α)
      (TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (GrushinCylinder α)) := by
  refine ⟨measurable_cylProdToManifoldRaw α, ?_⟩
  rw [← map_grushinCylinderToProd_riemannianVolume α,
    Measure.map_map (measurable_cylProdToManifoldRaw α)
      (measurableEmbedding_grushinCylinderToProd α).measurable,
    cylProdToManifoldRaw_comp_toProd α, Measure.map_id]

/-- Unitary equivalence between $L^2(\widetilde{M}_\alpha)$ and `CylProdL2 α`. -/
def cylManifoldToProdL2 (α : ℝ) : CylManifoldL2 α ≃ₗᵢ[ℂ] CylProdL2 α :=
  (Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_grushinCylinderToProd α)
    (measurePreserving_cylProdToManifoldRaw α)
    (toProd_comp_cylProdToManifoldRaw_ae α)).symm

theorem coeFn_cylManifoldToProdL2_symm (α : ℝ) (g : CylProdL2 α) :
    ⇑((cylManifoldToProdL2 α).symm g) =ᵐ[
        TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (GrushinCylinder α)]
      ⇑g ∘ grushinCylinderToProd α :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv (𝕜 := ℂ) _ _ _ g

theorem coeFn_cylManifoldToProdL2 (α : ℝ) (f : CylManifoldL2 α) :
    ⇑(cylManifoldToProdL2 α f) ∘ grushinCylinderToProd α =ᵐ[
        TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (GrushinCylinder α)]
      ⇑f := by
  have h := coeFn_cylManifoldToProdL2_symm α (cylManifoldToProdL2 α f)
  rw [(cylManifoldToProdL2 α).symm_apply_apply] at h; exact h.symm

private lemma cylFlatMeasure_ac_cylMeasure (α : ℝ) :
    ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (AddCircle (2 * Real.pi)))) ≪
      cylMeasure α := by
  intro s hs
  rw [measure_eq_zero_iff_ae_notMem, cylMeasure_eq_withDensity_flat,
    ae_withDensity_iff (cylWeight_measurable α), cylFlatMeasure_eq_restrict,
    ae_restrict_iff' (isOpen_Ioi.prod isOpen_univ).measurableSet] at hs
  rw [measure_eq_zero_iff_ae_notMem, cylFlatMeasure_eq_restrict,
    ae_restrict_iff' (isOpen_Ioi.prod isOpen_univ).measurableSet]
  filter_upwards [hs] with p hp hmem
  exact hp hmem (ENNReal.ofReal_pos.mpr (grushinVolumeDensity_pos α hmem.1)).ne'

private lemma enorm_ofReal_rpow_pos {x β : ℝ} (hx : 0 < x) :
    ‖((x ^ β : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (x ^ β) := by
  rw [eNorm_eq_nnNorm, Complex.nnNorm_real, ← eNorm_eq_nnNorm,
    Real.eNorm_eq_ofReal (Real.rpow_pos_of_pos hx _).le]

private lemma cylGaugeRaw_memLp_flat {α : ℝ} {f : ℝ × AddCircle (2 * Real.pi) → ℂ}
    (hf : MemLp f 2 (cylMeasure α)) :
    MemLp (fun p : ℝ × AddCircle (2 * Real.pi) ↦ ((p.1 ^ (-α / 2) : ℝ) : ℂ) * f p) 2
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (AddCircle (2 * Real.pi)))) ∧
      eLpNorm (fun p : ℝ × AddCircle (2 * Real.pi) ↦ ((p.1 ^ (-α / 2) : ℝ) : ℂ) * f p) 2
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (AddCircle (2 * Real.pi)))) =
        eLpNorm f 2 (cylMeasure α) := by
  have hf_m := hf.aestronglyMeasurable.mono_ac (cylFlatMeasure_ac_cylMeasure α)
  have hg_m : AEStronglyMeasurable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦ ((p.1 ^ (-α / 2) : ℝ) : ℂ) * f p)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (AddCircle (2 * Real.pi)))) :=
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_id.pow_const (-α / 2)).comp measurable_fst)).aestronglyMeasurable.mul hf_m
  have hnorm : eLpNorm (fun p : ℝ × AddCircle (2 * Real.pi) ↦ ((p.1 ^ (-α / 2) : ℝ) : ℂ) * f p) 2
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (AddCircle (2 * Real.pi)))) =
      eLpNorm f 2 (cylMeasure α) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hg_m,
      eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hf.aestronglyMeasurable,
      eLpNorm', eLpNorm']
    simp only [ENNReal.toReal_ofNat]; congr 1
    rw [cylMeasure_eq_withDensity_flat,
      lintegral_withDensity_eq_lintegral_mul₀ (cylWeight_measurable α).aemeasurable
        (hf_m.eNorm.pow_const 2)]
    refine lintegral_congr_ae ?_
    rw [cylFlatMeasure_eq_restrict, EventuallyEq,
      ae_restrict_iff' (isOpen_Ioi.prod isOpen_univ).measurableSet]
    refine Eventually.of_forall fun p hp ↦ ?_
    have hpow : ENNReal.ofReal (p.1 ^ (-α / 2)) ^ (2 : ℝ) =
        ENNReal.ofReal (grushinVolumeDensity α p.1) := by
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hp.1 _), ← Real.rpow_mul hp.1.le,
        grushinVolumeDensity_def]; congr 2; ring
    rw [Pi.mul_apply, eNorm_mul, enorm_ofReal_rpow_pos hp.1,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hpow, mul_comm]
  exact ⟨memLp_iff.mpr (hnorm.symm ▸ hf.eLpNorm_lt_top), hnorm⟩

private lemma cylGaugeRaw_inv_memLp_prod {α : ℝ} {g : ℝ × AddCircle (2 * Real.pi) → ℂ}
    (hg : MemLp g 2
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (AddCircle (2 * Real.pi))))) :
    MemLp (fun p : ℝ × AddCircle (2 * Real.pi) ↦ ((p.1 ^ (α / 2) : ℝ) : ℂ) * g p) 2
        (cylMeasure α) := by
  have hg_m : AEStronglyMeasurable g (cylMeasure α) := by
    rw [cylMeasure_eq_withDensity_flat]
    exact hg.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
  have hf_m : AEStronglyMeasurable
      (fun p : ℝ × AddCircle (2 * Real.pi) ↦ ((p.1 ^ (α / 2) : ℝ) : ℂ) * g p) (cylMeasure α) :=
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_id.pow_const (α / 2)).comp measurable_fst)).aestronglyMeasurable.mul hg_m
  have hnorm : eLpNorm (fun p : ℝ × AddCircle (2 * Real.pi) ↦ ((p.1 ^ (α / 2) : ℝ) : ℂ) * g p) 2
        (cylMeasure α) =
      eLpNorm g 2
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (AddCircle (2 * Real.pi)))) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hf_m,
      eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hg.aestronglyMeasurable,
      eLpNorm', eLpNorm']
    simp only [ENNReal.toReal_ofNat]; congr 1
    rw [cylMeasure_eq_withDensity_flat,
      lintegral_withDensity_eq_lintegral_mul₀ (cylWeight_measurable α).aemeasurable
        ((hf_m.mono_ac (cylFlatMeasure_ac_cylMeasure α)).eNorm.pow_const 2)]
    refine lintegral_congr_ae ?_
    rw [cylFlatMeasure_eq_restrict, EventuallyEq,
      ae_restrict_iff' (isOpen_Ioi.prod isOpen_univ).measurableSet]
    refine Eventually.of_forall fun p hp ↦ ?_
    rw [Pi.mul_apply, eNorm_mul, enorm_ofReal_rpow_pos hp.1,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hp.1 _), ← Real.rpow_mul hp.1.le,
      grushinVolumeDensity_def, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hp.1 _).le, ← Real.rpow_add hp.1,
      show -α + α / 2 * 2 = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  exact memLp_iff.mpr (hnorm.symm ▸ hg.eLpNorm_lt_top)

/-- The unitary gauge transformation
$\widetilde{U}_\alpha : L^2(\mathbb{R}^+ \times S^1, x^{-\alpha}\,\mathrm{d}x\,\mathrm{d}\theta)
\xrightarrow{\sim} L^2(\mathbb{R}^+ \times S^1, \mathrm{d}x\,\mathrm{d}\theta)$
(`Quantum_confinement.tex:378`). -/
def cylGaugeEquiv (α : ℝ) : CylProdL2 α ≃ₗᵢ[ℂ] CylFlatProdL2 where
  toFun f := (cylGaugeRaw_memLp_flat (α := α) (Lp.memLp f)).1.toLp _
  invFun g := (cylGaugeRaw_inv_memLp_prod (α := α) (Lp.memLp g)).toLp _
  left_inv f := by
    apply Lp.ext
    have hac : cylMeasure α ≪
        (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (AddCircle (2 * Real.pi))) :=
      cylMeasure_eq_withDensity_flat α ▸ withDensity_absolutelyContinuous _ _
    have hpos : ∀ᵐ p ∂cylMeasure α, 0 < p.1 := by
      rw [cylMeasure_eq_withDensity_flat, ae_withDensity_iff (cylWeight_measurable α),
        cylFlatMeasure_eq_restrict, ae_restrict_iff' (isOpen_Ioi.prod isOpen_univ).measurableSet]
      exact Eventually.of_forall fun p hp _ ↦ hp.1
    filter_upwards [(cylGaugeRaw_inv_memLp_prod (α := α) (Lp.memLp _)).coeFn_toLp,
      hac (cylGaugeRaw_memLp_flat (α := α) (Lp.memLp f)).1.coeFn_toLp, hpos] with p h1 h2 hx
    rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hx,
      show α / 2 + -α / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]
  right_inv g := by
    apply Lp.ext
    have hpos : ∀ᵐ p ∂((volume.restrict (Ioi (0 : ℝ))).prod
        (volume : Measure (AddCircle (2 * Real.pi)))), 0 < p.1 := by
      rw [cylFlatMeasure_eq_restrict, ae_restrict_iff' (isOpen_Ioi.prod isOpen_univ).measurableSet]
      exact Eventually.of_forall fun p hp ↦ hp.1
    filter_upwards [(cylGaugeRaw_memLp_flat (α := α) (Lp.memLp _)).1.coeFn_toLp,
      cylFlatMeasure_ac_cylMeasure α (cylGaugeRaw_inv_memLp_prod (α := α) (Lp.memLp g)).coeFn_toLp,
      hpos] with p h1 h2 hx
    rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hx,
      show -α / 2 + α / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]
  map_add' f₁ f₂ := by
    apply Lp.ext
    filter_upwards [(cylGaugeRaw_memLp_flat (α := α) (Lp.memLp (f₁ + f₂))).1.coeFn_toLp,
      Lp.coeFn_add ((cylGaugeRaw_memLp_flat (α := α) (Lp.memLp f₁)).1.toLp _)
        ((cylGaugeRaw_memLp_flat (α := α) (Lp.memLp f₂)).1.toLp _),
      (cylGaugeRaw_memLp_flat (α := α) (Lp.memLp f₁)).1.coeFn_toLp,
      (cylGaugeRaw_memLp_flat (α := α) (Lp.memLp f₂)).1.coeFn_toLp,
      cylFlatMeasure_ac_cylMeasure α (Lp.coeFn_add f₁ f₂)] with p h1 h2 h3 h4 ha
    rw [h1, h2, Pi.add_apply, h3, h4, ha, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(cylGaugeRaw_memLp_flat (α := α) (Lp.memLp (c • f))).1.coeFn_toLp,
      Lp.coeFn_smul c ((cylGaugeRaw_memLp_flat (α := α) (Lp.memLp f)).1.toLp _),
      (cylGaugeRaw_memLp_flat (α := α) (Lp.memLp f)).1.coeFn_toLp,
      cylFlatMeasure_ac_cylMeasure α (Lp.coeFn_smul c f)] with p h1 h2 h3 hs
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, hs, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_left_comm]
  norm_map' f := by
    change ‖(cylGaugeRaw_memLp_flat (α := α) (Lp.memLp f)).1.toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, (cylGaugeRaw_memLp_flat (α := α) (Lp.memLp f)).2]

theorem coeFn_cylGaugeEquiv (α : ℝ) (f : CylProdL2 α) :
    ⇑(cylGaugeEquiv α f) =ᵐ[
        (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (AddCircle (2 * Real.pi)))]
      fun p : ℝ × AddCircle (2 * Real.pi) ↦ ((p.1 ^ (-α / 2) : ℝ) : ℂ) * f p :=
  (cylGaugeRaw_memLp_flat (α := α) (Lp.memLp f)).1.coeFn_toLp

theorem coeFn_cylGaugeEquiv_symm (α : ℝ) (g : CylFlatProdL2) :
    ⇑((cylGaugeEquiv α).symm g) =ᵐ[cylMeasure α]
      fun p : ℝ × AddCircle (2 * Real.pi) ↦ ((p.1 ^ (α / 2) : ℝ) : ℂ) * g p :=
  (cylGaugeRaw_inv_memLp_prod (α := α) (Lp.memLp g)).coeFn_toLp

theorem cylGaugeEquiv_cylTestToLp (α : ℝ) (ψ : CylTestFun) :
    cylGaugeEquiv α (cylTestToLp α ψ) = cylFlatTestToLp (cylGaugeTestFun (-α) ψ) := by
  apply Lp.ext
  filter_upwards [coeFn_cylGaugeEquiv α (cylTestToLp α ψ),
    cylFlatMeasure_ac_cylMeasure α (coeFn_cylTestToLp α ψ),
    coeFn_cylFlatTestToLp (cylGaugeTestFun (-α) ψ)] with p h1 h2 h3
  rw [h1, h2, h3, cylGaugeTestFun_apply]

theorem cylGaugeEquiv_symm_cylFlatTestToLp (α : ℝ) (ψ : CylTestFun) :
    (cylGaugeEquiv α).symm (cylFlatTestToLp ψ) = cylTestToLp α (cylGaugeTestFun α ψ) := by
  apply (cylGaugeEquiv α).injective
  rw [(cylGaugeEquiv α).apply_symm_apply, cylGaugeEquiv_cylTestToLp, cylGaugeTestFun_cancel_neg]

/-! ### 3. Circle Fourier Basis, Mode Test Functions, and Partial Fourier Transform -/

/-- Normalized $k$-th Fourier character $\theta \mapsto (2\pi)^{-1/2} e^{ik\theta}$ on $S^1$. -/
def cylFourierChar (k : ℤ) : AddCircle (2 * Real.pi) → ℂ :=
  fun θ ↦ (((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * fourier k θ

@[simp]
theorem cylFourierChar_apply (k : ℤ) (θ : AddCircle (2 * Real.pi)) :
    cylFourierChar k θ = (((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * fourier k θ := by rfl

private lemma haar_ac_vol_addCircle :
    (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) ≪ volume := fun _ hs ↦ by
  have hT_ne : ENNReal.ofReal (2 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.mpr two_pi_pos_cyl).ne'
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul, mul_eq_zero] at hs
  exact hs.resolve_left hT_ne

private lemma vol_ac_haar_addCircle :
    (volume : Measure (AddCircle (2 * Real.pi))) ≪ AddCircle.haarAddCircle := fun _ hs ↦ by
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, hs, smul_zero]

private lemma circleScale_memLp_vol {f : AddCircle (2 * Real.pi) → ℂ}
    (hf : MemLp f 2 AddCircle.haarAddCircle) :
    MemLp (fun θ ↦ (((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * f θ) 2
        (volume : Measure (AddCircle (2 * Real.pi))) ∧
      eLpNorm (fun θ ↦ (((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * f θ) 2
          (volume : Measure (AddCircle (2 * Real.pi))) =
        eLpNorm f 2 AddCircle.haarAddCircle := by
  have hT_ne : ENNReal.ofReal (2 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.mpr two_pi_pos_cyl).ne'
  have hnorm : eLpNorm (fun θ ↦ (((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * f θ) 2
        (volume : Measure (AddCircle (2 * Real.pi))) =
      eLpNorm f 2 AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, eLpNorm_smul_measure_of_ne_zero hT_ne]
    change ENNReal.ofReal (2 * Real.pi) ^ (1 / (2 : ℝ≥0∞)).toReal *
        eLpNorm ((((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) • f) 2 AddCircle.haarAddCircle = _
    rw [eLpNorm_const_smul, enorm_ofReal_rpow_pos two_pi_pos_cyl, ← mul_assoc,
      show (1 / (2 : ℝ≥0∞)).toReal = (1 : ℝ) / 2 by norm_num,
      ENNReal.ofReal_rpow_of_pos two_pi_pos_cyl,
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos two_pi_pos_cyl _).le,
      ← Real.rpow_add two_pi_pos_cyl, show (1 : ℝ) / 2 + -1 / 2 = 0 by ring,
      Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  exact ⟨memLp_iff.mpr (hnorm.symm ▸ hf.eLpNorm_lt_top), hnorm⟩

private lemma circleScale_inv_memLp_haar {g : AddCircle (2 * Real.pi) → ℂ}
    (hg : MemLp g 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    MemLp (fun θ ↦ (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * g θ) 2 AddCircle.haarAddCircle := by
  have hT_ne : ENNReal.ofReal (2 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.mpr two_pi_pos_cyl).ne'
  have hnorm : eLpNorm (fun θ ↦ (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * g θ) 2
        AddCircle.haarAddCircle =
      eLpNorm g 2 (volume : Measure (AddCircle (2 * Real.pi))) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, eLpNorm_smul_measure_of_ne_zero hT_ne]
    change eLpNorm ((((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • g) 2 AddCircle.haarAddCircle =
      ENNReal.ofReal (2 * Real.pi) ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm g 2 AddCircle.haarAddCircle
    rw [eLpNorm_const_smul, enorm_ofReal_rpow_pos two_pi_pos_cyl,
      show (1 / (2 : ℝ≥0∞)).toReal = (1 : ℝ) / 2 by norm_num,
      ENNReal.ofReal_rpow_of_pos two_pi_pos_cyl]
  exact memLp_iff.mpr (hnorm.symm ▸ hg.eLpNorm_lt_top)

private def cylCircleHaarToVol :
    Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) where
  toFun f := (circleScale_memLp_vol (Lp.memLp f)).1.toLp _
  invFun g := (circleScale_inv_memLp_haar (Lp.memLp g)).toLp _
  left_inv f := by
    apply Lp.ext
    filter_upwards [(circleScale_inv_memLp_haar (Lp.memLp _)).coeFn_toLp,
      haar_ac_vol_addCircle (circleScale_memLp_vol (Lp.memLp f)).1.coeFn_toLp] with θ h1 h2
    rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add two_pi_pos_cyl,
      show (1 / 2 : ℝ) + -1 / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]
  right_inv g := by
    apply Lp.ext
    filter_upwards [(circleScale_memLp_vol (Lp.memLp _)).1.coeFn_toLp,
      vol_ac_haar_addCircle (circleScale_inv_memLp_haar (Lp.memLp g)).coeFn_toLp] with θ h1 h2
    rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add two_pi_pos_cyl,
      show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]
  map_add' f₁ f₂ := by
    apply Lp.ext
    filter_upwards [(circleScale_memLp_vol (Lp.memLp (f₁ + f₂))).1.coeFn_toLp,
      Lp.coeFn_add ((circleScale_memLp_vol (Lp.memLp f₁)).1.toLp _)
        ((circleScale_memLp_vol (Lp.memLp f₂)).1.toLp _),
      (circleScale_memLp_vol (Lp.memLp f₁)).1.coeFn_toLp,
      (circleScale_memLp_vol (Lp.memLp f₂)).1.coeFn_toLp,
      vol_ac_haar_addCircle (Lp.coeFn_add f₁ f₂)] with θ h1 h2 h3 h4 ha
    rw [h1, h2, Pi.add_apply, h3, h4, ha, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(circleScale_memLp_vol (Lp.memLp (c • f))).1.coeFn_toLp,
      Lp.coeFn_smul c ((circleScale_memLp_vol (Lp.memLp f)).1.toLp _),
      (circleScale_memLp_vol (Lp.memLp f)).1.coeFn_toLp,
      vol_ac_haar_addCircle (Lp.coeFn_smul c f)] with θ h1 h2 h3 hs
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, hs, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_left_comm]
  norm_map' f := by
    change ‖(circleScale_memLp_vol (Lp.memLp f)).1.toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, (circleScale_memLp_vol (Lp.memLp f)).2]

/-- Orthonormal Fourier basis $\{(2\pi)^{-1/2} e^{ik\theta}\}_{k \in \mathbb{Z}}$ of
$L^2(S^1, \mathrm{d}\theta)$. -/
def cylCircleFourierBasis :
    HilbertBasis ℤ ℂ (Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :=
  HilbertBasis.ofRepr (cylCircleHaarToVol.symm.trans (fourierBasis (T := 2 * Real.pi)).repr)

theorem coeFn_cylCircleFourierBasis (k : ℤ) :
    ⇑(cylCircleFourierBasis k) =ᵐ[(volume : Measure (AddCircle (2 * Real.pi)))]
      cylFourierChar k := by
  have happ : cylCircleFourierBasis k = cylCircleHaarToVol (fourierBasis (T := 2 * Real.pi) k) := by
    apply cylCircleFourierBasis.repr.injective
    rw [cylCircleFourierBasis.repr_self]
    symm
    change (cylCircleHaarToVol.symm.trans (fourierBasis (T := 2 * Real.pi)).repr)
      (cylCircleHaarToVol (fourierBasis (T := 2 * Real.pi) k)) = lp.single 2 k 1
    rw [LinearIsometryEquiv.trans_apply, cylCircleHaarToVol.symm_apply_apply,
      HilbertBasis.repr_self]
  rw [happ]
  have h1 : ⇑(cylCircleHaarToVol (fourierBasis (T := 2 * Real.pi) k)) =ᵐ[volume]
      fun θ ↦ (((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
        (fourierBasis (T := 2 * Real.pi) k) θ :=
    (circleScale_memLp_vol (Lp.memLp (fourierBasis (T := 2 * Real.pi) k))).1.coeFn_toLp
  have h2 : ⇑(fourierBasis (T := 2 * Real.pi) k) =ᵐ[AddCircle.haarAddCircle]
      ⇑(fourier (T := 2 * Real.pi) k) := by rw [coe_fourierBasis]; exact coeFn_fourierLp 2 k
  filter_upwards [h1, vol_ac_haar_addCircle h2] with θ hθ1 hθ2
  rw [hθ1, hθ2, cylFourierChar_apply]

private def cylFiberBasisIdx : Type := (exists_hilbertBasis ℂ GrushinFiberL2).choose

private def cylFiberBasis : HilbertBasis cylFiberBasisIdx ℂ GrushinFiberL2 :=
  (exists_hilbertBasis ℂ GrushinFiberL2).choose_spec.choose

private lemma orthonormal_cylDirectSumBasis :
    Orthonormal ℂ (fun ik : cylFiberBasisIdx × ℤ ↦
      (lp.single 2 ik.2 (cylFiberBasis ik.1) : CylDirectSumL2)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  rw [lp.inner_single_right]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [lp.coeFn_single, Pi.single_eq_same, Prod.mk.injEq, and_true]
    exact (orthonormal_iff_ite.mp cylFiberBasis.orthonormal) i₁ i₂
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hk (congrArg Prod.snd h)).elim)]
    simp only [lp.coeFn_single, Pi.single_eq_of_ne (Ne.symm hk), inner_zero_left]

private lemma orthogonal_span_cylDirectSumBasis_eq_bot :
    (Submodule.span ℂ (Set.range (fun ik : cylFiberBasisIdx × ℤ ↦
      (lp.single 2 ik.2 (cylFiberBasis ik.1) : CylDirectSumL2))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  rw [Submodule.mem_orthogonal'] at hu
  apply lp.ext; funext k
  rw [lp.coeFn_zero, Pi.zero_apply]
  apply cylFiberBasis.repr.injective
  rw [map_zero]; apply lp.ext; funext i
  rw [cylFiberBasis.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply, ← inner_conj_symm,
    ← lp.inner_single_right k (cylFiberBasis i) u,
    hu _ (Submodule.subset_span ⟨(i, k), rfl⟩), map_zero]

private def cylDirectSumBasis : HilbertBasis (cylFiberBasisIdx × ℤ) ℂ CylDirectSumL2 :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_cylDirectSumBasis
    orthogonal_span_cylDirectSumBasis_eq_bot

/-- The partial Fourier transform
$\widetilde{\mathcal{F}}_2 : L^2(\mathbb{R}^+ \times S^1, \mathrm{d}x\,\mathrm{d}\theta)
\xrightarrow{\sim} \ell^2(\mathbb{Z}; L^2(\mathbb{R}^+, \mathrm{d}x))$
(`Quantum_confinement.tex:378-381`). -/
def cylPartialFourierEquiv : CylFlatProdL2 ≃ₗᵢ[ℂ] CylDirectSumL2 :=
  (cylFiberBasis.prod cylCircleFourierBasis).repr.trans cylDirectSumBasis.repr.symm

theorem cylPartialFourierEquiv_prodMul (F : GrushinFiberL2) (k : ℤ) :
    cylPartialFourierEquiv (Lp.prodMul F (cylCircleFourierBasis k)) = lp.single 2 k F := by
  classical
  let U : CylFlatProdL2 →L[ℂ] CylDirectSumL2 :=
    cylPartialFourierEquiv.toLinearIsometry.toContinuousLinearMap
  let L₁ : GrushinFiberL2 →L[ℂ] CylDirectSumL2 :=
    U.comp (Lp.prodMulL.flip (cylCircleFourierBasis k))
  let L₂ : GrushinFiberL2 →L[ℂ] CylDirectSumL2 :=
    LinearMap.mkContinuous (lp.lsingle (𝕜 := ℂ) (E := fun _ : ℤ ↦ GrushinFiberL2) 2 k) 1
      fun G ↦ by simp
  suffices h : L₁ = L₂ by
    simpa only [L₁, L₂, U, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      Lp.prodMulL_apply, LinearMap.mkContinuous_apply, lp.lsingle_apply] using
      DFunLike.congr_fun h F
  apply ContinuousLinearMap.ext_on (s := Set.range cylFiberBasis)
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr cylFiberBasis.dense_span)
  rintro _ ⟨i, rfl⟩
  have hgoal : cylPartialFourierEquiv (Lp.prodMul (cylFiberBasis i) (cylCircleFourierBasis k)) =
      lp.single 2 k (cylFiberBasis i) := by
    rw [← HilbertBasis.prod_apply cylFiberBasis cylCircleFourierBasis (i, k)]
    simp only [cylPartialFourierEquiv, LinearIsometryEquiv.trans_apply]
    rw [HilbertBasis.repr_self, cylDirectSumBasis.repr_symm_single]
    simp [cylDirectSumBasis]
  simpa [L₁, L₂, U, Lp.prodMulL_apply, lp.lsingle_apply] using hgoal

/-- Conjugate Fourier character in angle coordinates:
$\overline{e_k(t)} = \exp(-ikt)$. -/
theorem star_fourier_coe_eq (k : ℤ) (t : ℝ) :
    star (fourier k (t : AddCircle (2 * Real.pi))) =
      Complex.exp (-(k : ℂ) * (t : ℂ) * Complex.I) := by
  change (starRingEnd ℂ) (fourier k (t : AddCircle (2 * Real.pi))) = _
  rw [← fourier_neg, fourier_coe_apply]; congr 1
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr two_pi_pos_cyl.ne'
  push_cast; field_simp [h2pi]

/-- Smoothness of the lifted conjugate Fourier character on $\mathbb{R}$. -/
theorem contDiff_star_fourier (k : ℤ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ star (fourier k (t : AddCircle (2 * Real.pi)))) := by
  rw [show (fun t : ℝ ↦ star (fourier k (t : AddCircle (2 * Real.pi)))) =
      fun t : ℝ ↦ Complex.exp (-(k : ℂ) * (t : ℂ) * Complex.I) from funext (star_fourier_coe_eq k)]
  exact Complex.contDiff_exp.comp
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const)

/-- Integration over the circle $S^1 = \mathbb{R} / (2\pi\mathbb{Z})$ written as a set integral
over $[0, 2\pi]$. -/
theorem integral_circle_eq_Icc (f : AddCircle (2 * Real.pi) → ℂ) :
    ∫ θ : AddCircle (2 * Real.pi), f θ =
      ∫ t in Icc (0 : ℝ) (2 * Real.pi), f (t : AddCircle (2 * Real.pi)) ∂volume := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  have h := AddCircle.integral_preimage (2 * Real.pi) 0 f
  rw [zero_add] at h; exact h.symm

private lemma support_cylFourierMode_subset (ψ : CylTestFun) (k : ℤ) :
    Function.support (fun x : ℝ ↦ (((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
        ∫ θ : AddCircle (2 * Real.pi), ψ (x, θ) * star (fourier k θ)) ⊆
      Prod.fst '' tsupport (ψ : ℝ × AddCircle (2 * Real.pi) → ℂ) := by
  intro x hx; by_contra hx_not; apply hx; dsimp only
  rw [show (fun θ : AddCircle (2 * Real.pi) ↦ ψ (x, θ) * star (fourier k θ)) = fun _ ↦ 0 from
      funext fun θ ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx_not ⟨(x, θ), h, rfl⟩), zero_mul],
    integral_zero, mul_zero]

/-- The $k$-th Fourier mode of a cylindrical test function $\psi \in C_c^\infty(\mathbb{R}^+ \times
S^1; \mathbb{C})$:
$x \mapsto (2\pi)^{-1/2} \int_{S^1} \psi(x, \theta) e^{-ik\theta}\,\mathrm{d}\theta$. -/
def cylFourierModeTest (ψ : CylTestFun) (k : ℤ) : 𝓓(grushinOpenPosReal, ℂ) where
  toFun x := (((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
    ∫ θ : AddCircle (2 * Real.pi), ψ (x, θ) * star (fourier k θ)
  contDiff' := by
    rw [show (fun x : ℝ ↦ (((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          ∫ θ : AddCircle (2 * Real.pi), ψ (x, θ) * star (fourier k θ)) =
        fun x : ℝ ↦ (((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          ∫ t in Icc (0 : ℝ) (2 * Real.pi),
            ψ (x, (t : AddCircle (2 * Real.pi))) *
              star (fourier k (t : AddCircle (2 * Real.pi))) ∂volume from
      funext fun x ↦ by rw [integral_circle_eq_Icc]]
    exact contDiff_const.mul
      (ContDiff.parametric_integral isCompact_Icc Subset.rfl isCompact_Icc.measure_lt_top.ne
        (ψ.contDiff_lift.mul ((contDiff_star_fourier k).comp contDiff_snd)))
  hasCompactSupport' :=
    HasCompactSupport.of_support_subset_isCompact (ψ.hasCompactSupport.image continuous_fst)
      (support_cylFourierMode_subset ψ k)
  tsupport_subset' :=
    (closure_minimal (support_cylFourierMode_subset ψ k)
      (ψ.hasCompactSupport.image continuous_fst).isClosed).trans
      (by
        rintro x ⟨⟨x', θ'⟩, hmem, rfl⟩
        exact mem_grushinOpenPosReal_iff.mpr (ψ.tsupport_subset hmem).1)

@[simp]
theorem cylFourierModeTest_apply (ψ : CylTestFun) (k : ℤ) (x : ℝ) :
    cylFourierModeTest ψ k x =
      (((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
        ∫ θ : AddCircle (2 * Real.pi), ψ (x, θ) * star (fourier k θ) := by rfl

/-- Explicit coordinate formula for `cylPartialFourierEquiv` on cylindrical test functions. -/
theorem cylPartialFourierEquiv_cylFlatTestToLp_coord (ψ : CylTestFun) (k : ℤ) :
    cylPartialFourierEquiv (cylFlatTestToLp ψ) k =
      TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) (cylFourierModeTest ψ k) := by
  apply ext_inner_left ℂ; intro F
  rw [← lp.inner_single_left k F (cylPartialFourierEquiv (cylFlatTestToLp ψ)),
    ← cylPartialFourierEquiv_prodMul F k, cylPartialFourierEquiv.inner_map_map,
    L2.inner_def, L2.inner_def]
  have hprod_ae : ⇑(Lp.prodMul F (cylCircleFourierBasis k)) =ᵐ[
      (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (AddCircle (2 * Real.pi)))]
      fun p : ℝ × AddCircle (2 * Real.pi) ↦ F p.1 * cylFourierChar k p.2 := by
    filter_upwards [Lp.coeFn_prodMul F (cylCircleFourierBasis k),
      Measure.quasiMeasurePreserving_snd.ae (coeFn_cylCircleFourierBasis k)] with p hp1 hp2
    rw [hp1, hp2]
  have hint_prod : Integrable (fun p : ℝ × AddCircle (2 * Real.pi) ↦
      ⟪F p.1 * cylFourierChar k p.2, ψ p⟫_ℂ)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (AddCircle (2 * Real.pi)))) :=
    ((Lp.memLp (Lp.prodMul F (cylCircleFourierBasis k))).integrable_inner
      (memLp_cylTestFun_flat ψ)).congr (hprod_ae.mono fun p hp ↦ by dsimp only; rw [hp])
  have hL : ∫ p : ℝ × AddCircle (2 * Real.pi),
        ⟪(Lp.prodMul F (cylCircleFourierBasis k)) p, (cylFlatTestToLp ψ) p⟫_ℂ
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (AddCircle (2 * Real.pi)))) =
      ∫ x in Ioi (0 : ℝ), ∫ θ : AddCircle (2 * Real.pi),
        ⟪F x * cylFourierChar k θ, ψ (x, θ)⟫_ℂ ∂volume ∂volume := by
    rw [← integral_prod _ hint_prod]
    refine integral_congr_ae ?_
    filter_upwards [hprod_ae, coeFn_cylFlatTestToLp ψ] with p hp1 hp2
    rw [hp1, hp2]
  rw [hL]
  refine integral_congr_ae ?_
  filter_upwards [TestFunction.coeFn_ambientToLp (p := 2)
    (ν := volume.restrict (Ioi (0 : ℝ))) (cylFourierModeTest ψ k)] with x hx
  rw [hx, cylFourierModeTest_apply, RCLike.inner_apply, ← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  simp only [cylFourierChar_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
    RCLike.star_def]
  ring

/-- `cylPartialFourierEquiv` sends `cylModeTestFun φ k` to `lp.single 2 k (ambientToLp φ)`. -/
theorem cylPartialFourierEquiv_cylModeTestFun (φ : 𝓓(grushinOpenPosReal, ℂ)) (k : ℤ) :
    cylPartialFourierEquiv (cylFlatTestToLp (cylModeTestFun φ k)) =
      lp.single 2 k (TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ) := by
  have heq : cylFlatTestToLp (cylModeTestFun φ k) =
      Lp.prodMul (TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ)
        (cylCircleFourierBasis k) := by
    apply Lp.ext
    filter_upwards [coeFn_cylFlatTestToLp (cylModeTestFun φ k),
      Lp.coeFn_prodMul (TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ)
        (cylCircleFourierBasis k),
      Measure.quasiMeasurePreserving_fst.ae (TestFunction.coeFn_ambientToLp (p := 2)
        (ν := volume.restrict (Ioi (0 : ℝ))) φ),
      Measure.quasiMeasurePreserving_snd.ae (coeFn_cylCircleFourierBasis k)] with p h1 h2 h3 h4
    rw [h1, h2, h3, h4, cylModeTestFun_apply, cylFourierChar_apply]; ring
  rw [heq, cylPartialFourierEquiv_prodMul]

/-- Density of `cylFlatTestSubmodule` in `CylFlatProdL2`. -/
theorem dense_cylFlatTestSubmodule : Dense (cylFlatTestSubmodule : Set CylFlatProdL2) := by
  have himg_dense : Dense ((cylFlatTestSubmodule.map cylPartialFourierEquiv.toLinearMap) :
      Set CylDirectSumL2) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro y hy
    apply lp.ext; funext k
    have hyk : y k ∈ posRealTestSubmoduleᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      obtain ⟨φ, rfl⟩ := (mem_posRealTestSubmodule_iff u).mp hu
      rw [← lp.inner_single_right k _ y, ← cylPartialFourierEquiv_cylModeTestFun φ k]
      exact (Submodule.mem_orthogonal' _ y).mp hy _
        ⟨cylFlatTestToLp (cylModeTestFun φ k), cylFlatTestToLp_mem_cylFlatTestSubmodule _, rfl⟩
    have hbot : posRealTestSubmoduleᗮ = ⊥ := by
      rw [← Submodule.topologicalClosure_eq_top_iff,
        ← Submodule.dense_iff_topologicalClosure_eq_top]
      exact dense_posRealTestSubmodule
    rw [hbot, Submodule.mem_bot] at hyk; exact hyk
  have hpre : (cylFlatTestSubmodule : Set CylFlatProdL2) =
      cylPartialFourierEquiv.symm.toHomeomorph ''
        ((cylFlatTestSubmodule.map cylPartialFourierEquiv.toLinearMap) : Set CylDirectSumL2) := by
    ext u
    simp only [SetLike.mem_coe, Submodule.mem_map, Set.mem_image]
    refine ⟨fun hu ↦ ⟨cylPartialFourierEquiv u, ⟨u, hu, rfl⟩,
        cylPartialFourierEquiv.symm_apply_apply u⟩, ?_⟩
    rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    change cylPartialFourierEquiv.symm (cylPartialFourierEquiv v) ∈ cylFlatTestSubmodule
    rwa [cylPartialFourierEquiv.symm_apply_apply]
  rw [dense_iff_closure_eq, hpre, ← cylPartialFourierEquiv.symm.toHomeomorph.image_closure,
    himg_dense.closure_eq, Set.image_univ,
    cylPartialFourierEquiv.symm.toHomeomorph.surjective.range_eq]

/-- Density of `cylTestSubmodule α` in `CylProdL2 α` for every `α : ℝ`. -/
theorem dense_cylTestSubmodule (α : ℝ) : Dense (cylTestSubmodule α : Set (CylProdL2 α)) := by
  have hpre : (cylTestSubmodule α : Set (CylProdL2 α)) =
      (cylGaugeEquiv α).symm.toHomeomorph '' (cylFlatTestSubmodule : Set CylFlatProdL2) := by
    ext u
    simp only [SetLike.mem_coe, mem_cylTestSubmodule_iff, Set.mem_image,
      mem_cylFlatTestSubmodule_iff]
    exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨cylFlatTestToLp (cylGaugeTestFun (-α) ψ), ⟨_, rfl⟩, by
        change (cylGaugeEquiv α).symm _ = u
        rw [cylGaugeEquiv_symm_cylFlatTestToLp, cylGaugeTestFun_neg_cancel, hψ]⟩,
      fun ⟨_, ⟨ψ, rfl⟩, h⟩ ↦ ⟨cylGaugeTestFun α ψ, by
        rw [← h]; exact (cylGaugeEquiv_symm_cylFlatTestToLp α ψ).symm⟩⟩
  rw [dense_iff_closure_eq, hpre, ← (cylGaugeEquiv α).symm.toHomeomorph.image_closure,
    dense_cylFlatTestSubmodule.closure_eq, Set.image_univ,
    (cylGaugeEquiv α).symm.toHomeomorph.surjective.range_eq]

/-- Combined unitary equivalence
$\widetilde{U}_{\mathrm{tot}} = \widetilde{\mathcal{F}}_2 \circ \widetilde{U}_\alpha :
L^2(\widetilde{M}_\alpha) \xrightarrow{\sim} \ell^2(\mathbb{Z}; L^2(\mathbb{R}^+))$. -/
def cylTotalEquiv (α : ℝ) : CylManifoldL2 α ≃ₗᵢ[ℂ] CylDirectSumL2 :=
  (cylManifoldToProdL2 α).trans ((cylGaugeEquiv α).trans cylPartialFourierEquiv)

theorem cylTotalEquiv_def (α : ℝ) :
    cylTotalEquiv α =
      (cylManifoldToProdL2 α).trans ((cylGaugeEquiv α).trans cylPartialFourierEquiv) := by rfl

end Papers.arxiv_2101_04412
