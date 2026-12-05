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

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.FiberedSpectral.Operator
public import Mathlib.Analysis.Distribution.TestFunction
public import Papers.arxiv_2101_04412.GrushinManifold
public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.MeasureTheory.Function.Lp.Product

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Grushin Hilbert Spaces and Unitary Equivalences

This module formalizes the Hilbert-space setup and the unitary equivalences $U_\alpha$ and
$\mathcal{F}_2$ from Sections 1–2 of Eugenio Pozzoli, *Quantum confinement in $\alpha$-Grushin
planes* (`arXiv:2101.04412v1`, `Quantum_confinement.tex:308-332`).

## Main definitions

* `Papers.«arxiv-2101.04412».grushinPlaneOpen`: the open half-plane $\mathbb{R}^+ \times \mathbb{R}$
  as an open subset of $\mathbb{R}^2$.
* `Papers.«arxiv-2101.04412».GrushinFiberL2`, `Papers.«arxiv-2101.04412».GrushinDirectIntL2`,
  `Papers.«arxiv-2101.04412».GrushinFlatProdL2`, `Papers.«arxiv-2101.04412».GrushinHalfPlaneL2`,
  and `Papers.«arxiv-2101.04412».GrushinManifoldL2`: the $L^2$ Hilbert spaces of the reduction.
* `Papers.«arxiv-2101.04412».grushinTestToLp`: canonical embedding of $\mathcal{D}(\mathbb{R}^+
  \times \mathbb{R}; \mathbb{C})$ into $L^2(\mathbb{R}^+ \times \mathbb{R}, x^{-\alpha}\,
  \mathrm{d}x\,\mathrm{d}y)$ valid for every $\alpha \in \mathbb{R}$.
* `Papers.«arxiv-2101.04412».grushinManifoldTestSubmodule`,
  `Papers.«arxiv-2101.04412».grushinFlatTestSubmodule`, and
  `Papers.«arxiv-2101.04412».posRealTestSubmodule`: dense test-function submodules.
* `Papers.«arxiv-2101.04412».grushinManifoldToHalfPlaneL2`,
  `Papers.«arxiv-2101.04412».grushinGaugeEquiv`,
  `Papers.«arxiv-2101.04412».grushinProdToFiberEquiv`,
  `Papers.«arxiv-2101.04412».grushinPartialFourierEquiv`, and
  `Papers.«arxiv-2101.04412».grushinTotalEquiv`: the unitary maps identifying $L^2(M_\alpha)$ with
  $L^2(\mathbb{R}; L^2(\mathbb{R}^+))$.

## Main results

* `Papers.«arxiv-2101.04412».denseRange_grushinTestToLp`,
  `Papers.«arxiv-2101.04412».denseRange_ambientToLp_grushinFlat`, and
  `Papers.«arxiv-2101.04412».denseRange_ambientToLp_posHalfLine`: density and injectivity of test
  functions in each $L^2$ space for all $\alpha \in \mathbb{R}$.
* `Papers.«arxiv-2101.04412».grushinGaugeEquiv_grushinTestToLp` and
  `Papers.«arxiv-2101.04412».grushinGaugeEquiv_symm_ambientToLp`: exact intertwining of the gauge
  unitary $U_\alpha$ with test-function multiplication by $x^{\pm \alpha/2}$.
* `Papers.«arxiv-2101.04412».grushinPartialFourierEquiv_apply_of_slice`: slicewise representation
  of the partial Fourier transform $\mathcal{F}_2$ via `MeasureTheory.bochnerFourier`.
-/

public section

open scoped ComplexConjugate ContDiff Distributions ENNReal InnerProductSpace Manifold
open Filter LineDeriv MeasureTheory Set TopologicalSpace

noncomputable section

namespace Papers.arxiv_2101_04412

/-! ### 1. Open Domains, Measures, Hilbert Spaces, and Test-Function Embeddings -/

/-- The open right half-plane $\mathbb{R}^+ \times \mathbb{R}$ as an open subset of
$\mathbb{R}^2$. -/
def grushinPlaneOpen : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨grushinHalfPlane, grushinHalfPlane_eq_prod ▸ isOpen_Ioi.prod isOpen_univ⟩

theorem grushinPlaneOpen_def :
    grushinPlaneOpen =
      ⟨grushinHalfPlane, grushinHalfPlane_eq_prod ▸ isOpen_Ioi.prod isOpen_univ⟩ := by
  rfl

@[simp]
theorem mem_grushinPlaneOpen_iff {p : ℝ × ℝ} : p ∈ grushinPlaneOpen ↔ 0 < p.1 :=
  mem_grushinHalfPlane_iff

private lemma grushinFlatProd_eq_restrict :
    ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) =
      (volume : Measure (ℝ × ℝ)).restrict grushinPlaneOpen := by
  change _ = (volume : Measure (ℝ × ℝ)).restrict grushinHalfPlane
  rw [grushinHalfPlane_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ]

/-- The 1D fiber Hilbert space $L^2(\mathbb{R}^+, \mathrm{d}x)$. -/
abbrev GrushinFiberL2 : Type :=
  Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ)))

/-- The constant-fiber direct integral Hilbert space
$\mathcal{H} = L^2(\mathbb{R}, \mathrm{d}\xi; L^2(\mathbb{R}^+, \mathrm{d}x))$. -/
abbrev GrushinDirectIntL2 : Type :=
  Lp GrushinFiberL2 2 (volume : Measure ℝ)

/-- The unweighted flat product Hilbert space $L^2(\mathbb{R}^+ \times \mathbb{R},
\mathrm{d}x\,\mathrm{d}y)$. -/
abbrev GrushinFlatProdL2 : Type :=
  Lp ℂ 2 ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ))

/-- The weighted half-plane Hilbert space $L^2(\mathbb{R}^+ \times \mathbb{R},
x^{-\alpha}\,\mathrm{d}x\,\mathrm{d}y)$. -/
abbrev GrushinHalfPlaneL2 (α : ℝ) : Type :=
  Lp ℂ 2 (grushinMeasure α)

/-- The manifold Hilbert space $L^2(M_\alpha)$ with respect to the Riemannian volume measure of
`GrushinPlane α`. -/
abbrev GrushinManifoldL2 (α : ℝ) : Type :=
  Lp ℂ 2 (TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (GrushinPlane α))

theorem grushinMeasure_eq_withDensity_flat (α : ℝ) :
    grushinMeasure α =
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)).withDensity
        (fun p ↦ ENNReal.ofReal (grushinVolumeDensity α p.1)) := by
  rw [grushinMeasure_def]
  change ((volume : Measure (ℝ × ℝ)).restrict grushinPlaneOpen).withDensity _ = _
  rw [grushinFlatProd_eq_restrict]

private lemma denseRange_ambientToLp_open_restrict {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)] (Ω : Opens E) :
    DenseRange (TestFunction.ambientToLp (n := (⊤ : ℕ∞)) (Ω := Ω) (F := ℂ) 2
      ((volume : Measure E).restrict Ω)) := by
  let μSub : Measure Ω := Measure.comap (Subtype.val : Ω → E) (volume : Measure E)
  have hopen : Topology.IsOpenEmbedding (Subtype.val : Ω → E) :=
    Ω.isOpen.isOpenEmbedding_subtypeVal
  have : μSub.Regular := Measure.Regular.comap' volume hopen
  have hmp : MeasurePreserving (Subtype.val : Ω → E) μSub ((volume : Measure E).restrict Ω) := by
    refine ⟨hopen.continuous.measurable, ?_⟩
    exact map_comap_subtype_coe Ω.isOpen.measurableSet volume
  have hdense_sub := TestFunction.denseRange_toLp (n := (⊤ : ℕ∞)) (Ω := Ω) (F := ℂ)
    (p := 2) (μ := μSub) (by norm_num)
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hf_sub : MemLp (fun z : Ω ↦ f z.1) 2 μSub := (Lp.memLp f).comp_measurePreserving hmp
  obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hdense_sub (hf_sub.toLp _)) ε hε
  refine ⟨TestFunction.ambientToLp 2 _ φ, mem_range_self φ, ?_⟩
  rw [dist_eq_norm, Lp.norm_def]
  have hsub_ae : ⇑(f - TestFunction.ambientToLp 2 ((volume : Measure E).restrict Ω) φ) =ᵐ[
      (volume : Measure E).restrict Ω] fun z ↦ f z - φ z := by
    filter_upwards [Lp.coeFn_sub f (TestFunction.ambientToLp 2 _ φ),
      TestFunction.coeFn_ambientToLp (p := 2) (ν := (volume : Measure E).restrict Ω) φ] with
      z h1 h2
    rw [h1, Pi.sub_apply, h2]
  have hsub_sub : ⇑(hf_sub.toLp _ - TestFunction.toLp 2 μSub φ) =ᵐ[μSub]
      fun z : Ω ↦ f z.1 - φ z.1 := by
    filter_upwards [Lp.coeFn_sub (hf_sub.toLp _) (TestFunction.toLp 2 μSub φ),
      hf_sub.coeFn_toLp, TestFunction.coeFn_toLp (p := 2) (μ := μSub) φ] with z h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  rw [eLpNorm_congr_ae hsub_ae,
    ← eLpNorm_comp_measurePreserving (g := fun z ↦ f z - φ z)
      ((Lp.aestronglyMeasurable f).sub φ.continuous.aestronglyMeasurable) hmp]
  change (eLpNorm (fun z : Ω ↦ f z.1 - φ z.1) 2 μSub).toReal < ε
  rw [← eLpNorm_congr_ae hsub_sub, ← Lp.norm_def, ← dist_eq_norm]
  exact hdist

private lemma denseRange_ambientToLp_of_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)] {Ω : Opens E}
    {ν : Measure E} [IsFiniteMeasureOnCompacts ν] (hν : ν = (volume : Measure E).restrict Ω) :
    DenseRange (TestFunction.ambientToLp (n := (⊤ : ℕ∞)) (Ω := Ω) (F := ℂ) 2 ν) := by
  subst hν
  convert denseRange_ambientToLp_open_restrict Ω

private lemma injective_ambientToLp_open_restrict {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
    {Ω : Opens E} (hvol : (volume : Measure E).IsOpenPosMeasure)
    {ν : Measure E} [IsFiniteMeasureOnCompacts ν] (hν : ν = (volume : Measure E).restrict Ω) :
    Function.Injective (TestFunction.ambientToLp (n := (⊤ : ℕ∞)) (Ω := Ω) (F := ℂ) 2 ν) := by
  intro φ ψ h
  have hae_res : (φ : E → ℂ) =ᵐ[(volume : Measure E).restrict Ω] ψ := by
    rw [← hν]
    exact (TestFunction.coeFn_ambientToLp (p := 2) (ν := ν) φ).symm.trans
      (by rw [h]; exact TestFunction.coeFn_ambientToLp (p := 2) (ν := ν) ψ)
  rw [EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet] at hae_res
  have hae_vol : (φ : E → ℂ) =ᵐ[volume] ψ := by
    filter_upwards [hae_res] with a ha
    by_cases ha_mem : a ∈ (Ω : Set E)
    · exact ha ha_mem
    · have hnot : a ∉ tsupport (φ : E → ℂ) ∧ a ∉ tsupport (ψ : E → ℂ) :=
        ⟨fun hmem ↦ ha_mem (φ.tsupport_subset hmem), fun hmem ↦ ha_mem (ψ.tsupport_subset hmem)⟩
      rw [image_eq_zero_of_notMem_tsupport hnot.1, image_eq_zero_of_notMem_tsupport hnot.2]
  exact DFunLike.coe_injective (Measure.eq_of_ae_eq hae_vol φ.continuous ψ.continuous)

/-- Density of `𝓓(grushinOpenPosReal, ℂ)` in `GrushinFiberL2`. -/
theorem denseRange_ambientToLp_posHalfLine :
    DenseRange (TestFunction.ambientToLp (n := (⊤ : ℕ∞)) (Ω := grushinOpenPosReal)
      (F := ℂ) 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :=
  denseRange_ambientToLp_of_eq (by rw [coe_grushinOpenPosReal])

/-- Injectivity of `TestFunction.ambientToLp` on `grushinOpenPosReal`. -/
theorem injective_ambientToLp_posHalfLine :
    Function.Injective (TestFunction.ambientToLp (n := (⊤ : ℕ∞)) (Ω := grushinOpenPosReal)
      (F := ℂ) 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :=
  injective_ambientToLp_open_restrict inferInstance (by rw [coe_grushinOpenPosReal])

/-- Density of `𝓓(grushinPlaneOpen, ℂ)` in `GrushinFlatProdL2`. -/
theorem denseRange_ambientToLp_grushinFlat :
    DenseRange (TestFunction.ambientToLp (n := (⊤ : ℕ∞)) (Ω := grushinPlaneOpen)
      (F := ℂ) 2 ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ))) :=
  denseRange_ambientToLp_of_eq grushinFlatProd_eq_restrict

/-- Injectivity of `TestFunction.ambientToLp` on `grushinPlaneOpen` into `GrushinFlatProdL2`. -/
theorem injective_ambientToLp_grushinFlat :
    Function.Injective (TestFunction.ambientToLp (n := (⊤ : ℕ∞)) (Ω := grushinPlaneOpen)
      (F := ℂ) 2 ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ))) :=
  injective_ambientToLp_open_restrict inferInstance grushinFlatProd_eq_restrict

/-- Every test function `φ : 𝓓(grushinPlaneOpen, ℂ)` is in `L²(grushinMeasure α)` for every
`α : ℝ` (including `α ≥ 1`, where `grushinMeasure α` is not finite on arbitrary compacts of
`ℝ²`). -/
theorem memLp_testFunction_grushinMeasure (α : ℝ) (φ : 𝓓(grushinPlaneOpen, ℂ)) :
    MemLp (φ : ℝ × ℝ → ℂ) 2 (grushinMeasure α) := by
  let K : Set (ℝ × ℝ) := tsupport (φ : ℝ × ℝ → ℂ)
  have hK_lt : grushinMeasure α K < ⊤ :=
    grushinMeasure_lt_top_of_isCompact_subset φ.hasCompactSupport φ.tsupport_subset
  let _ : IsFiniteMeasure ((grushinMeasure α).restrict K) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hK_lt⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ p : ℝ × ℝ, ‖φ p‖ ≤ C := by
    by_cases hne : K.Nonempty
    · obtain ⟨pm, -, hpm⟩ := φ.hasCompactSupport.exists_isMaxOn hne φ.continuous.norm.continuousOn
      refine ⟨max ‖φ pm‖ 0, fun p ↦ ?_⟩
      by_cases hp : p ∈ K
      · exact (hpm hp).trans (le_max_left _ _)
      · simp [image_eq_zero_of_notMem_tsupport hp]
    · refine ⟨0, fun p ↦ ?_⟩
      have hp : p ∉ K := by
        rw [Set.not_nonempty_iff_eq_empty.mp hne]
        exact Set.notMem_empty p
      simp [image_eq_zero_of_notMem_tsupport hp]
  have hmem : MemLp (φ : ℝ × ℝ → ℂ) 2 ((grushinMeasure α).restrict K) :=
    MemLp.of_bound φ.continuous.aestronglyMeasurable C (Eventually.of_forall hC)
  rw [← memLp_indicator_iff_restrict φ.hasCompactSupport.isClosed.measurableSet.nullMeasurableSet]
    at hmem
  simpa only [Set.indicator_eq_self.mpr (subset_tsupport (φ : ℝ × ℝ → ℂ))] using hmem

/-- Canonical embedding of `𝓓(grushinPlaneOpen, ℂ)` into `GrushinHalfPlaneL2 α` valid for all
`α : ℝ`. -/
def grushinTestToLp (α : ℝ) : 𝓓(grushinPlaneOpen, ℂ) →ₗ[ℝ] GrushinHalfPlaneL2 α where
  toFun φ := (memLp_testFunction_grushinMeasure α φ).toLp φ
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_eq (by ext; simp))
  map_smul' c φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_eq (by ext; simp))

theorem grushinTestToLp_def (α : ℝ) (φ : 𝓓(grushinPlaneOpen, ℂ)) :
    grushinTestToLp α φ = (memLp_testFunction_grushinMeasure α φ).toLp φ := by
  rfl

@[simp]
theorem grushinTestToLp_apply (α : ℝ) (φ : 𝓓(grushinPlaneOpen, ℂ)) :
    grushinTestToLp α φ = (memLp_testFunction_grushinMeasure α φ).toLp φ := by
  rfl

theorem coeFn_grushinTestToLp (α : ℝ) (φ : 𝓓(grushinPlaneOpen, ℂ)) :
    ⇑(grushinTestToLp α φ) =ᵐ[grushinMeasure α] φ :=
  (memLp_testFunction_grushinMeasure α φ).coeFn_toLp

theorem grushinTestToLp_smul (α : ℝ) (c : ℂ) (φ : 𝓓(grushinPlaneOpen, ℂ)) :
    grushinTestToLp α (c • φ) = c • grushinTestToLp α φ := by
  apply Lp.ext
  filter_upwards [coeFn_grushinTestToLp α (c • φ), Lp.coeFn_smul c (grushinTestToLp α φ),
    coeFn_grushinTestToLp α φ] with p h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3]
  rfl

theorem ambientToLp_grushinFlat_smul (c : ℂ) (φ : 𝓓(grushinPlaneOpen, ℂ)) :
    TestFunction.ambientToLp 2
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) (c • φ) =
      c • TestFunction.ambientToLp 2
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) φ := by
  apply Lp.ext
  filter_upwards [TestFunction.coeFn_ambientToLp (p := 2)
      (ν := (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) (c • φ),
    Lp.coeFn_smul c (TestFunction.ambientToLp 2
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) φ),
    TestFunction.coeFn_ambientToLp (p := 2)
      (ν := (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) φ] with p h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3]
  rfl

theorem ambientToLp_posHalfLine_smul (c : ℂ) (φ : 𝓓(grushinOpenPosReal, ℂ)) :
    TestFunction.ambientToLp 2 (volume.restrict (Set.Ioi (0 : ℝ))) (c • φ) =
      c • TestFunction.ambientToLp 2 (volume.restrict (Set.Ioi (0 : ℝ))) φ := by
  apply Lp.ext
  filter_upwards [TestFunction.coeFn_ambientToLp (p := 2)
      (ν := volume.restrict (Set.Ioi (0 : ℝ))) (c • φ),
    Lp.coeFn_smul c (TestFunction.ambientToLp 2 (volume.restrict (Set.Ioi (0 : ℝ))) φ),
    TestFunction.coeFn_ambientToLp (p := 2)
      (ν := volume.restrict (Set.Ioi (0 : ℝ))) φ] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3]
  rfl

theorem injective_grushinTestToLp (α : ℝ) :
    Function.Injective (grushinTestToLp α) := by
  intro φ ψ h
  have hae_m : (φ : ℝ × ℝ → ℂ) =ᵐ[grushinMeasure α] ψ :=
    (coeFn_grushinTestToLp α φ).symm.trans (by rw [h]; exact coeFn_grushinTestToLp α ψ)
  have hw_meas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (grushinVolumeDensity α p.1)) := by
    simp_rw [grushinVolumeDensity_def]
    exact ENNReal.continuous_ofReal.measurable.comp
      ((measurable_id.pow_const (-α)).comp measurable_fst)
  rw [EventuallyEq, grushinMeasure_eq_withDensity_flat, ae_withDensity_iff hw_meas,
    grushinFlatProd_eq_restrict, ae_restrict_iff' grushinPlaneOpen.isOpen.measurableSet] at hae_m
  have hae_vol : (φ : ℝ × ℝ → ℂ) =ᵐ[volume] ψ := by
    filter_upwards [hae_m] with p hp
    by_cases hp_mem : p ∈ (grushinPlaneOpen : Set (ℝ × ℝ))
    · have hpos : ENNReal.ofReal (grushinVolumeDensity α p.1) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr
          (grushinVolumeDensity_pos α (mem_grushinPlaneOpen_iff.mp hp_mem))).ne'
      exact hp hp_mem hpos
    · have hnot : p ∉ tsupport (φ : ℝ × ℝ → ℂ) ∧ p ∉ tsupport (ψ : ℝ × ℝ → ℂ) :=
        ⟨fun hmem ↦ hp_mem (φ.tsupport_subset hmem), fun hmem ↦ hp_mem (ψ.tsupport_subset hmem)⟩
      rw [image_eq_zero_of_notMem_tsupport hnot.1, image_eq_zero_of_notMem_tsupport hnot.2]
  exact DFunLike.coe_injective (Measure.eq_of_ae_eq hae_vol φ.continuous ψ.continuous)

/-- The dense $\mathbb{C}$-submodule of test functions in `GrushinHalfPlaneL2 α`. -/
def grushinManifoldTestSubmodule (α : ℝ) : Submodule ℂ (GrushinHalfPlaneL2 α) where
  carrier := Set.range (grushinTestToLp α)
  zero_mem' := ⟨0, (grushinTestToLp α).map_zero⟩
  add_mem' := by rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩; exact ⟨φ + ψ, (grushinTestToLp α).map_add φ ψ⟩
  smul_mem' := by rintro c _ ⟨φ, rfl⟩; exact ⟨c • φ, grushinTestToLp_smul α c φ⟩

@[simp]
theorem mem_grushinManifoldTestSubmodule_iff (α : ℝ) (u : GrushinHalfPlaneL2 α) :
    u ∈ grushinManifoldTestSubmodule α ↔ ∃ φ : 𝓓(grushinPlaneOpen, ℂ), grushinTestToLp α φ = u :=
  Iff.rfl

theorem grushinTestToLp_mem_grushinManifoldTestSubmodule (α : ℝ) (φ : 𝓓(grushinPlaneOpen, ℂ)) :
    grushinTestToLp α φ ∈ grushinManifoldTestSubmodule α :=
  ⟨φ, rfl⟩

/-- The dense $\mathbb{C}$-submodule of test functions in `GrushinFlatProdL2`. -/
def grushinFlatTestSubmodule : Submodule ℂ GrushinFlatProdL2 where
  carrier := Set.range
    (TestFunction.ambientToLp 2 ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)))
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩; exact ⟨φ + ψ, map_add _ φ ψ⟩
  smul_mem' := by rintro c _ ⟨φ, rfl⟩; exact ⟨c • φ, ambientToLp_grushinFlat_smul c φ⟩

@[simp]
theorem mem_grushinFlatTestSubmodule_iff (u : GrushinFlatProdL2) :
    u ∈ grushinFlatTestSubmodule ↔
      ∃ φ : 𝓓(grushinPlaneOpen, ℂ),
        TestFunction.ambientToLp 2
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) φ = u :=
  Iff.rfl

theorem ambientToLp_mem_grushinFlatTestSubmodule (φ : 𝓓(grushinPlaneOpen, ℂ)) :
    TestFunction.ambientToLp 2
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) φ ∈
      grushinFlatTestSubmodule :=
  ⟨φ, rfl⟩

/-- The dense $\mathbb{C}$-submodule of test functions in `GrushinFiberL2`. -/
def posRealTestSubmodule : Submodule ℂ GrushinFiberL2 where
  carrier := Set.range (TestFunction.ambientToLp 2 (volume.restrict (Set.Ioi (0 : ℝ))))
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩; exact ⟨φ + ψ, map_add _ φ ψ⟩
  smul_mem' := by rintro c _ ⟨φ, rfl⟩; exact ⟨c • φ, ambientToLp_posHalfLine_smul c φ⟩

@[simp]
theorem mem_posRealTestSubmodule_iff (u : GrushinFiberL2) :
    u ∈ posRealTestSubmodule ↔
      ∃ φ : 𝓓(grushinOpenPosReal, ℂ),
        TestFunction.ambientToLp 2 (volume.restrict (Set.Ioi (0 : ℝ))) φ = u :=
  Iff.rfl

theorem ambientToLp_mem_posRealTestSubmodule (φ : 𝓓(grushinOpenPosReal, ℂ)) :
    TestFunction.ambientToLp 2 (volume.restrict (Set.Ioi (0 : ℝ))) φ ∈ posRealTestSubmodule :=
  ⟨φ, rfl⟩

theorem dense_grushinFlatTestSubmodule : Dense (grushinFlatTestSubmodule : Set GrushinFlatProdL2) :=
  dense_iff_closure_eq.mpr denseRange_ambientToLp_grushinFlat.closure_eq

theorem dense_posRealTestSubmodule : Dense (posRealTestSubmodule : Set GrushinFiberL2) :=
  dense_iff_closure_eq.mpr denseRange_ambientToLp_posHalfLine.closure_eq

/-! ### 2. Unitary Equivalences: Manifold, Gauge $U_\alpha$, and Partial Fourier $\mathcal{F}_2$ -/

private def grushinHalfToManifoldRaw (α : ℝ) (p : ℝ × ℝ) : GrushinPlane α :=
  TauCeti.WithMetric.toWithMetric (grushinPlaneMetric α)
    (if h : 0 < p.1 then (⟨p.1, mem_grushinOpenPosReal_iff.mpr h⟩, p.2)
      else (⟨1, mem_grushinOpenPosReal_iff.mpr one_pos⟩, p.2))

private lemma measurable_grushinHalfToManifoldRaw (α : ℝ) :
    Measurable (grushinHalfToManifoldRaw α) := by
  refine TauCeti.WithMetric.continuous_toWithMetric.measurable.comp ?_
  have hfst : Measurable (fun p : ℝ × ℝ ↦
      if h : 0 < p.1 then (⟨p.1, mem_grushinOpenPosReal_iff.mpr h⟩ : grushinOpenPosReal)
      else ⟨1, mem_grushinOpenPosReal_iff.mpr one_pos⟩) := by
    have hemb : MeasurableEmbedding (Subtype.val : grushinOpenPosReal → ℝ) :=
      (TopologicalSpace.Opens.isOpen
        grushinOpenPosReal).isOpenEmbedding_subtypeVal.measurableEmbedding
    rw [← hemb.measurable_comp_iff]
    have hcomp : ((Subtype.val : grushinOpenPosReal → ℝ) ∘ fun p : ℝ × ℝ ↦
        if h : 0 < p.1 then (⟨p.1, mem_grushinOpenPosReal_iff.mpr h⟩ : grushinOpenPosReal)
        else ⟨1, mem_grushinOpenPosReal_iff.mpr one_pos⟩) =
        fun p : ℝ × ℝ ↦ if 0 < p.1 then p.1 else 1 := by
      funext p
      dsimp only [Function.comp_apply]
      split_ifs <;> rfl
    rw [hcomp]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      measurable_fst measurable_const
  have hpair : (fun p : ℝ × ℝ ↦
      if h : 0 < p.1 then (⟨p.1, mem_grushinOpenPosReal_iff.mpr h⟩, p.2)
      else (⟨1, mem_grushinOpenPosReal_iff.mpr one_pos⟩, p.2)) =
      fun p : ℝ × ℝ ↦
        ((if h : 0 < p.1 then (⟨p.1, mem_grushinOpenPosReal_iff.mpr h⟩ : grushinOpenPosReal)
          else ⟨1, mem_grushinOpenPosReal_iff.mpr one_pos⟩), p.2) := by
    funext p; split_ifs <;> rfl
  rw [hpair]
  exact hfst.prodMk measurable_snd

private lemma grushinHalfToManifoldRaw_comp_toHalfPlane (α : ℝ) :
    grushinHalfToManifoldRaw α ∘ grushinPlaneToHalfPlane α = id := by
  funext q
  rw [Function.comp_apply, grushinHalfToManifoldRaw, grushinPlaneToHalfPlane_apply]
  have hx : 0 < (q.ofWithMetric.1 : ℝ) := mem_grushinOpenPosReal_iff.mp q.ofWithMetric.1.2
  split_ifs with h
  · rw [Subtype.eta, Prod.mk.eta, TauCeti.WithMetric.toWithMetric_ofWithMetric]
    rfl
  · exact absurd hx h

private lemma toHalfPlane_comp_grushinHalfToManifoldRaw_ae (α : ℝ) :
    grushinPlaneToHalfPlane α ∘ grushinHalfToManifoldRaw α =ᵐ[grushinMeasure α] id := by
  have hw_meas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (grushinVolumeDensity α p.1)) := by
    simp_rw [grushinVolumeDensity_def]
    exact ENNReal.continuous_ofReal.measurable.comp
      ((measurable_id.pow_const (-α)).comp measurable_fst)
  rw [EventuallyEq, grushinMeasure_eq_withDensity_flat, ae_withDensity_iff hw_meas,
    grushinFlatProd_eq_restrict, ae_restrict_iff' grushinPlaneOpen.isOpen.measurableSet]
  refine Eventually.of_forall fun p hp _ ↦ ?_
  have hx : 0 < p.1 := mem_grushinPlaneOpen_iff.mp hp
  dsimp only [Function.comp_apply, id_eq, grushinHalfToManifoldRaw]
  split_ifs
  simp [grushinPlaneToHalfPlane_apply]

private lemma measurePreserving_grushinPlaneToHalfPlane (α : ℝ) :
    MeasurePreserving (grushinPlaneToHalfPlane α)
      (TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (GrushinPlane α)) (grushinMeasure α) :=
  ⟨(measurableEmbedding_grushinPlaneToHalfPlane α).measurable,
    map_grushinPlaneToHalfPlane_riemannianVolume α⟩

private lemma measurePreserving_grushinHalfToManifoldRaw (α : ℝ) :
    MeasurePreserving (grushinHalfToManifoldRaw α) (grushinMeasure α)
      (TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (GrushinPlane α)) := by
  refine ⟨measurable_grushinHalfToManifoldRaw α, ?_⟩
  rw [← map_grushinPlaneToHalfPlane_riemannianVolume α,
    Measure.map_map (measurable_grushinHalfToManifoldRaw α)
      (measurableEmbedding_grushinPlaneToHalfPlane α).measurable,
    grushinHalfToManifoldRaw_comp_toHalfPlane α, Measure.map_id]

/-- Unitary equivalence between $L^2(M_\alpha)$ and $L^2(\mathbb{R}^+ \times \mathbb{R},
x^{-\alpha}\,\mathrm{d}x\,\mathrm{d}y)$. -/
def grushinManifoldToHalfPlaneL2 (α : ℝ) :
    GrushinManifoldL2 α ≃ₗᵢ[ℂ] GrushinHalfPlaneL2 α :=
  (Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_grushinPlaneToHalfPlane α)
    (measurePreserving_grushinHalfToManifoldRaw α)
    (toHalfPlane_comp_grushinHalfToManifoldRaw_ae α)).symm

theorem coeFn_grushinManifoldToHalfPlaneL2_symm (α : ℝ) (g : GrushinHalfPlaneL2 α) :
    ⇑((grushinManifoldToHalfPlaneL2 α).symm g) =ᵐ[
        TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (GrushinPlane α)]
      ⇑g ∘ grushinPlaneToHalfPlane α :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv (𝕜 := ℂ) _ _ _ g

theorem coeFn_grushinManifoldToHalfPlaneL2 (α : ℝ) (f : GrushinManifoldL2 α) :
    ⇑(grushinManifoldToHalfPlaneL2 α f) ∘ grushinPlaneToHalfPlane α =ᵐ[
        TauCeti.riemannianVolume (𝓘(ℝ).prod 𝓘(ℝ)) (GrushinPlane α)]
      ⇑f := by
  have h := coeFn_grushinManifoldToHalfPlaneL2_symm α (grushinManifoldToHalfPlaneL2 α f)
  rw [(grushinManifoldToHalfPlaneL2 α).symm_apply_apply] at h
  exact h.symm

private lemma contDiffOn_rpow_fst (β : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 ^ (β / 2)) grushinPlaneOpen := fun p hp ↦
  ((Real.contDiffAt_rpow_const_of_ne (n := (∞ : ℕ∞ω))
    (mem_grushinPlaneOpen_iff.mp hp).ne').comp p contDiffAt_fst).contDiffWithinAt

/-- Multiplication of a test function on `grushinPlaneOpen` by $x^{\beta/2}$. -/
def grushinGaugeTestFun (β : ℝ) (φ : 𝓓(grushinPlaneOpen, ℂ)) : 𝓓(grushinPlaneOpen, ℂ) :=
  (TestFunction.exists_coe_eq_smul_of_contDiffOn (contDiffOn_rpow_fst β) φ).choose

@[simp]
theorem grushinGaugeTestFun_apply (β : ℝ) (φ : 𝓓(grushinPlaneOpen, ℂ)) (p : ℝ × ℝ) :
    grushinGaugeTestFun β φ p = ((p.1 ^ (β / 2) : ℝ) : ℂ) * φ p := by
  have h := (TestFunction.exists_coe_eq_smul_of_contDiffOn (contDiffOn_rpow_fst β) φ).choose_spec
  simpa [grushinGaugeTestFun, Complex.real_smul] using congrFun h p

theorem grushinGaugeTestFun_neg_cancel (α : ℝ) (φ : 𝓓(grushinPlaneOpen, ℂ)) :
    grushinGaugeTestFun α (grushinGaugeTestFun (-α) φ) = φ := by
  ext p
  simp only [grushinGaugeTestFun_apply, ← mul_assoc]
  by_cases hp : 0 < p.1
  · rw [← Complex.ofReal_mul, ← Real.rpow_add hp, show α / 2 + -α / 2 = 0 by ring,
      Real.rpow_zero, Complex.ofReal_one, one_mul]
  · have hnot : p ∉ tsupport (φ : ℝ × ℝ → ℂ) := fun h ↦ hp (mem_grushinPlaneOpen_iff.mp
      (φ.tsupport_subset h))
    simp only [image_eq_zero_of_notMem_tsupport hnot, mul_zero]

theorem grushinGaugeTestFun_cancel_neg (α : ℝ) (φ : 𝓓(grushinPlaneOpen, ℂ)) :
    grushinGaugeTestFun (-α) (grushinGaugeTestFun α φ) = φ := by
  have h := grushinGaugeTestFun_neg_cancel (-α) φ
  rwa [neg_neg] at h

private lemma grushinFlatMeasure_ac_grushinMeasure (α : ℝ) :
    ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) ≪ grushinMeasure α := by
  intro s hs
  have hw_meas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (grushinVolumeDensity α p.1)) := by
    simp_rw [grushinVolumeDensity_def]
    exact ENNReal.continuous_ofReal.measurable.comp
      ((measurable_id.pow_const (-α)).comp measurable_fst)
  rw [measure_eq_zero_iff_ae_notMem, grushinMeasure_eq_withDensity_flat,
    ae_withDensity_iff hw_meas, grushinFlatProd_eq_restrict,
    ae_restrict_iff' grushinPlaneOpen.isOpen.measurableSet] at hs
  rw [measure_eq_zero_iff_ae_notMem, grushinFlatProd_eq_restrict,
    ae_restrict_iff' grushinPlaneOpen.isOpen.measurableSet]
  filter_upwards [hs] with p hp hmem
  exact hp hmem (ENNReal.ofReal_pos.mpr
    (grushinVolumeDensity_pos α (mem_grushinPlaneOpen_iff.mp hmem))).ne'

private lemma grushinGaugeRaw_memLp_flat {α : ℝ} {f : ℝ × ℝ → ℂ}
    (hf : MemLp f 2 (grushinMeasure α)) :
    MemLp (fun p : ℝ × ℝ ↦ ((p.1 ^ (-α / 2) : ℝ) : ℂ) * f p) 2
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) ∧
      eLpNorm (fun p : ℝ × ℝ ↦ ((p.1 ^ (-α / 2) : ℝ) : ℂ) * f p) 2
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) =
        eLpNorm f 2 (grushinMeasure α) := by
  have hw_meas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (grushinVolumeDensity α p.1)) := by
    simp_rw [grushinVolumeDensity_def]
    exact ENNReal.continuous_ofReal.measurable.comp
      ((measurable_id.pow_const (-α)).comp measurable_fst)
  have hf_meas : AEStronglyMeasurable f
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) :=
    hf.aestronglyMeasurable.mono_ac (grushinFlatMeasure_ac_grushinMeasure α)
  have hg_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ ((p.1 ^ (-α / 2) : ℝ) : ℂ) * f p)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) :=
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_id.pow_const (-α / 2)).comp measurable_fst)).aestronglyMeasurable.mul hf_meas
  have hnorm_eq : eLpNorm (fun p : ℝ × ℝ ↦ ((p.1 ^ (-α / 2) : ℝ) : ℂ) * f p) 2
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) =
      eLpNorm f 2 (grushinMeasure α) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hg_meas,
      eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hf.aestronglyMeasurable,
      eLpNorm', eLpNorm']
    simp only [ENNReal.toReal_ofNat]
    congr 1
    rw [grushinMeasure_eq_withDensity_flat,
      lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable
        (hf_meas.eNorm.pow_const 2)]
    refine lintegral_congr_ae ?_
    rw [grushinFlatProd_eq_restrict, EventuallyEq,
      ae_restrict_iff' grushinPlaneOpen.isOpen.measurableSet]
    refine Eventually.of_forall fun p hp ↦ ?_
    have hx : 0 < p.1 := mem_grushinPlaneOpen_iff.mp hp
    have hpow : ENNReal.ofReal (p.1 ^ (-α / 2)) ^ (2 : ℝ) =
        ENNReal.ofReal (grushinVolumeDensity α p.1) := by
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hx _),
        ← Real.rpow_mul hx.le, grushinVolumeDensity_def]
      congr 2
      ring
    have henorm : ‖((p.1 ^ (-α / 2) : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (p.1 ^ (-α / 2)) := by
      rw [eNorm_eq_nnNorm, Complex.nnNorm_real, ← eNorm_eq_nnNorm,
        Real.eNorm_eq_ofReal (Real.rpow_pos_of_pos hx _).le]
    rw [Pi.mul_apply, eNorm_mul, henorm,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hpow, mul_comm]
  exact ⟨by rw [memLp_iff, hnorm_eq]; exact hf.eLpNorm_lt_top, hnorm_eq⟩

private lemma grushinGaugeRaw_inv_memLp_half {α : ℝ} {g : ℝ × ℝ → ℂ}
    (hg : MemLp g 2 ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ))) :
    MemLp (fun p : ℝ × ℝ ↦ ((p.1 ^ (α / 2) : ℝ) : ℂ) * g p) 2 (grushinMeasure α) ∧
      eLpNorm (fun p : ℝ × ℝ ↦ ((p.1 ^ (α / 2) : ℝ) : ℂ) * g p) 2 (grushinMeasure α) =
        eLpNorm g 2 ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) := by
  have hw_meas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (grushinVolumeDensity α p.1)) := by
    simp_rw [grushinVolumeDensity_def]
    exact ENNReal.continuous_ofReal.measurable.comp
      ((measurable_id.pow_const (-α)).comp measurable_fst)
  have hg_meas_m : AEStronglyMeasurable g (grushinMeasure α) := by
    rw [grushinMeasure_eq_withDensity_flat]
    exact hg.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
  have hf_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ ((p.1 ^ (α / 2) : ℝ) : ℂ) * g p) (grushinMeasure α) :=
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_id.pow_const (α / 2)).comp measurable_fst)).aestronglyMeasurable.mul hg_meas_m
  have hnorm_eq : eLpNorm (fun p : ℝ × ℝ ↦ ((p.1 ^ (α / 2) : ℝ) : ℂ) * g p) 2 (grushinMeasure α) =
      eLpNorm g 2 ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hf_meas,
      eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hg.aestronglyMeasurable,
      eLpNorm', eLpNorm']
    simp only [ENNReal.toReal_ofNat]
    congr 1
    rw [grushinMeasure_eq_withDensity_flat,
      lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable
        ((hf_meas.mono_ac (grushinFlatMeasure_ac_grushinMeasure α)).eNorm.pow_const 2)]
    refine lintegral_congr_ae ?_
    rw [grushinFlatProd_eq_restrict, EventuallyEq,
      ae_restrict_iff' grushinPlaneOpen.isOpen.measurableSet]
    refine Eventually.of_forall fun p hp ↦ ?_
    have hx : 0 < p.1 := mem_grushinPlaneOpen_iff.mp hp
    have henorm : ‖((p.1 ^ (α / 2) : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (p.1 ^ (α / 2)) := by
      rw [eNorm_eq_nnNorm, Complex.nnNorm_real, ← eNorm_eq_nnNorm,
        Real.eNorm_eq_ofReal (Real.rpow_pos_of_pos hx _).le]
    rw [Pi.mul_apply, eNorm_mul, henorm,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hx _), ← Real.rpow_mul hx.le,
      grushinVolumeDensity_def, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hx _).le, ← Real.rpow_add hx]
    have hexp : -α + α / 2 * 2 = 0 := by ring
    rw [hexp, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  exact ⟨by rw [memLp_iff, hnorm_eq]; exact hg.eLpNorm_lt_top, hnorm_eq⟩

/-- The unitary gauge transformation $U_\alpha : L^2(\mathbb{R}^+ \times \mathbb{R},
x^{-\alpha}\,\mathrm{d}x\,\mathrm{d}y) \xrightarrow{\sim} L^2(\mathbb{R}^+ \times \mathbb{R},
\mathrm{d}x\,\mathrm{d}y)$ given by $(U_\alpha \psi)(x, y) = x^{-\alpha/2}\psi(x, y)$
(`Quantum_confinement.tex:317`). -/
def grushinGaugeEquiv (α : ℝ) : GrushinHalfPlaneL2 α ≃ₗᵢ[ℂ] GrushinFlatProdL2 where
  toFun f := (grushinGaugeRaw_memLp_flat (α := α) (Lp.memLp f)).1.toLp _
  invFun g := (grushinGaugeRaw_inv_memLp_half (α := α) (Lp.memLp g)).1.toLp _
  left_inv f := by
    apply Lp.ext
    dsimp only
    let u : GrushinFlatProdL2 := (grushinGaugeRaw_memLp_flat (α := α) (Lp.memLp f)).1.toLp _
    have h1 := (grushinGaugeRaw_inv_memLp_half (α := α) (Lp.memLp u)).1.coeFn_toLp
    have h2 : ⇑u =ᵐ[(volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)]
        fun p : ℝ × ℝ ↦ ((p.1 ^ (-α / 2) : ℝ) : ℂ) * f p :=
      (grushinGaugeRaw_memLp_flat (α := α) (Lp.memLp f)).1.coeFn_toLp
    have hac : grushinMeasure α ≪
        (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ) :=
      grushinMeasure_eq_withDensity_flat α ▸ withDensity_absolutelyContinuous _ _
    have h2' : ⇑u =ᵐ[grushinMeasure α]
        fun p : ℝ × ℝ ↦ ((p.1 ^ (-α / 2) : ℝ) : ℂ) * f p := hac h2
    have hpos : ∀ᵐ p ∂grushinMeasure α, 0 < p.1 := by
      have hw : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (grushinVolumeDensity α p.1)) := by
        simp_rw [grushinVolumeDensity_def]
        exact ENNReal.continuous_ofReal.measurable.comp
          ((measurable_id.pow_const (-α)).comp measurable_fst)
      rw [grushinMeasure_eq_withDensity_flat, ae_withDensity_iff hw,
        grushinFlatProd_eq_restrict, ae_restrict_iff' grushinPlaneOpen.isOpen.measurableSet]
      exact Eventually.of_forall fun p hp _ ↦ mem_grushinPlaneOpen_iff.mp hp
    filter_upwards [h1, h2', hpos] with p hp1 hp2 hx
    rw [hp1, hp2, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hx,
      show α / 2 + -α / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]
  right_inv g := by
    apply Lp.ext
    dsimp only
    let v : GrushinHalfPlaneL2 α :=
      (grushinGaugeRaw_inv_memLp_half (α := α) (Lp.memLp g)).1.toLp _
    have h1 := (grushinGaugeRaw_memLp_flat (α := α) (Lp.memLp v)).1.coeFn_toLp
    have h2 : ⇑v =ᵐ[grushinMeasure α] fun p : ℝ × ℝ ↦ ((p.1 ^ (α / 2) : ℝ) : ℂ) * g p :=
      (grushinGaugeRaw_inv_memLp_half (α := α) (Lp.memLp g)).1.coeFn_toLp
    have h2' := (grushinFlatMeasure_ac_grushinMeasure α) h2
    have hpos : ∀ᵐ p ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)),
        0 < p.1 := by
      rw [grushinFlatProd_eq_restrict, ae_restrict_iff' grushinPlaneOpen.isOpen.measurableSet]
      exact Eventually.of_forall fun p hp ↦ mem_grushinPlaneOpen_iff.mp hp
    filter_upwards [h1, h2', hpos] with p hp1 hp2 hx
    rw [hp1, hp2, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hx,
      show -α / 2 + α / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]
  map_add' f₁ f₂ := by
    apply Lp.ext
    have hadd := Lp.coeFn_add f₁ f₂
    have h1 := (grushinGaugeRaw_memLp_flat (α := α) (Lp.memLp (f₁ + f₂))).1.coeFn_toLp
    have h2 := Lp.coeFn_add ((grushinGaugeRaw_memLp_flat (α := α) (Lp.memLp f₁)).1.toLp _)
      ((grushinGaugeRaw_memLp_flat (α := α) (Lp.memLp f₂)).1.toLp _)
    have h3 := (grushinGaugeRaw_memLp_flat (α := α) (Lp.memLp f₁)).1.coeFn_toLp
    have h4 := (grushinGaugeRaw_memLp_flat (α := α) (Lp.memLp f₂)).1.coeFn_toLp
    filter_upwards [h1, h2, h3, h4, grushinFlatMeasure_ac_grushinMeasure α hadd]
      with p hp1 hp2 hp3 hp4 hp_add
    rw [hp1, hp2, Pi.add_apply, hp3, hp4, hp_add, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    have hsm := Lp.coeFn_smul c f
    have h1 := (grushinGaugeRaw_memLp_flat (α := α) (Lp.memLp (c • f))).1.coeFn_toLp
    have h2 := Lp.coeFn_smul c ((grushinGaugeRaw_memLp_flat (α := α) (Lp.memLp f)).1.toLp _)
    have h3 := (grushinGaugeRaw_memLp_flat (α := α) (Lp.memLp f)).1.coeFn_toLp
    filter_upwards [h1, h2, h3, grushinFlatMeasure_ac_grushinMeasure α hsm]
      with p hp1 hp2 hp3 hp_sm
    rw [RingHom.id_apply, hp1, hp2, Pi.smul_apply, hp3, hp_sm, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_left_comm]
  norm_map' f := by
    change ‖(grushinGaugeRaw_memLp_flat (α := α) (Lp.memLp f)).1.toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, (grushinGaugeRaw_memLp_flat (α := α) (Lp.memLp f)).2]

theorem coeFn_grushinGaugeEquiv (α : ℝ) (f : GrushinHalfPlaneL2 α) :
    ⇑(grushinGaugeEquiv α f) =ᵐ[(volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)]
      fun p : ℝ × ℝ ↦ ((p.1 ^ (-α / 2) : ℝ) : ℂ) * f p :=
  (grushinGaugeRaw_memLp_flat (α := α) (Lp.memLp f)).1.coeFn_toLp

theorem coeFn_grushinGaugeEquiv_symm (α : ℝ) (g : GrushinFlatProdL2) :
    ⇑((grushinGaugeEquiv α).symm g) =ᵐ[grushinMeasure α]
      fun p : ℝ × ℝ ↦ ((p.1 ^ (α / 2) : ℝ) : ℂ) * g p :=
  (grushinGaugeRaw_inv_memLp_half (α := α) (Lp.memLp g)).1.coeFn_toLp

theorem grushinGaugeEquiv_grushinTestToLp (α : ℝ) (φ : 𝓓(grushinPlaneOpen, ℂ)) :
    grushinGaugeEquiv α (grushinTestToLp α φ) =
      TestFunction.ambientToLp 2
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ))
        (grushinGaugeTestFun (-α) φ) := by
  apply Lp.ext
  filter_upwards [coeFn_grushinGaugeEquiv α (grushinTestToLp α φ),
    grushinFlatMeasure_ac_grushinMeasure α (coeFn_grushinTestToLp α φ),
    TestFunction.coeFn_ambientToLp (p := 2)
      (ν := (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ))
      (grushinGaugeTestFun (-α) φ)] with p h1 h2 h3
  rw [h1, h2, h3, grushinGaugeTestFun_apply]

theorem grushinGaugeEquiv_symm_ambientToLp (α : ℝ) (φ : 𝓓(grushinPlaneOpen, ℂ)) :
    (grushinGaugeEquiv α).symm (TestFunction.ambientToLp 2
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) φ) =
      grushinTestToLp α (grushinGaugeTestFun α φ) := by
  apply (grushinGaugeEquiv α).injective
  rw [(grushinGaugeEquiv α).apply_symm_apply, grushinGaugeEquiv_grushinTestToLp,
    grushinGaugeTestFun_cancel_neg]

/-- Density of `𝓓(grushinPlaneOpen, ℂ)` in `GrushinHalfPlaneL2 α` for every `α : ℝ`. -/
theorem denseRange_grushinTestToLp (α : ℝ) :
    DenseRange (grushinTestToLp α) := by
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨ψ, rfl⟩, hdist⟩ :=
    Metric.mem_closure_iff.mp (denseRange_ambientToLp_grushinFlat (grushinGaugeEquiv α f)) ε hε
  refine ⟨grushinTestToLp α (grushinGaugeTestFun α ψ), mem_range_self _, ?_⟩
  rw [← grushinGaugeEquiv_symm_ambientToLp α ψ,
    dist_eq_norm, ← (grushinGaugeEquiv α).norm_map, map_sub,
    (grushinGaugeEquiv α).apply_symm_apply, ← dist_eq_norm]
  exact hdist

theorem dense_grushinManifoldTestSubmodule (α : ℝ) :
    Dense (grushinManifoldTestSubmodule α : Set (GrushinHalfPlaneL2 α)) :=
  dense_iff_closure_eq.mpr (denseRange_grushinTestToLp α).closure_eq

private def fiberTensor (F : GrushinFiberL2) (G : Lp ℂ 2 (volume : Measure ℝ)) :
    GrushinDirectIntL2 :=
  (ContinuousLinearMap.toSpanSingleton ℂ F).compLpL 2 (volume : Measure ℝ) G

private lemma coeFn_fiberTensor (F : GrushinFiberL2) (G : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(fiberTensor F G) =ᵐ[volume] fun y ↦ G y • F := by
  dsimp only [fiberTensor]
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ F).coeFn_compLpL G] with y hy
  rw [hy, ContinuousLinearMap.toSpanSingleton_apply]

private lemma inner_fiberTensor (F₁ F₂ : GrushinFiberL2) (G₁ G₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪fiberTensor F₁ G₁, fiberTensor F₂ G₂⟫_ℂ = ⟪F₁, F₂⟫_ℂ * ⟪G₁, G₂⟫_ℂ := by
  rw [L2.inner_def]
  calc
    ∫ y : ℝ, ⟪fiberTensor F₁ G₁ y, fiberTensor F₂ G₂ y⟫_ℂ ∂volume
      = ∫ y : ℝ, ⟪G₁ y • F₁, G₂ y • F₂⟫_ℂ ∂volume := by
          refine integral_congr_ae ?_
          filter_upwards [coeFn_fiberTensor F₁ G₁, coeFn_fiberTensor F₂ G₂] with y h1 h2
          rw [h1, h2]
    _ = ∫ y : ℝ, ⟪G₁ y, G₂ y⟫_ℂ * ⟪F₁, F₂⟫_ℂ ∂volume := by
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          dsimp only
          rw [inner_smul_left, inner_smul_right, RCLike.inner_apply]
          ring
    _ = (∫ y : ℝ, ⟪G₁ y, G₂ y⟫_ℂ ∂volume) * ⟪F₁, F₂⟫_ℂ := integral_mul_const _ _
    _ = ⟪F₁, F₂⟫_ℂ * ⟪G₁, G₂⟫_ℂ := by rw [← L2.inner_def, mul_comm]

private lemma norm_fiberTensor (F : GrushinFiberL2) (G : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖fiberTensor F G‖ = ‖F‖ * ‖G‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  have h := inner_fiberTensor F F G G
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

private lemma fiberTensor_add_left (F₁ F₂ : GrushinFiberL2) (G : Lp ℂ 2 (volume : Measure ℝ)) :
    fiberTensor (F₁ + F₂) G = fiberTensor F₁ G + fiberTensor F₂ G := by
  apply Lp.ext
  filter_upwards [coeFn_fiberTensor (F₁ + F₂) G, coeFn_fiberTensor F₁ G,
    coeFn_fiberTensor F₂ G, Lp.coeFn_add (fiberTensor F₁ G) (fiberTensor F₂ G)]
    with y h h1 h2 ha
  rw [h, ha, Pi.add_apply, h1, h2, smul_add]

private lemma fiberTensor_smul_left (c : ℂ) (F : GrushinFiberL2)
    (G : Lp ℂ 2 (volume : Measure ℝ)) :
    fiberTensor (c • F) G = c • fiberTensor F G := by
  apply Lp.ext
  filter_upwards [coeFn_fiberTensor (c • F) G, coeFn_fiberTensor F G,
    Lp.coeFn_smul c (fiberTensor F G)] with y h h1 hs
  rw [h, hs, Pi.smul_apply, h1, smul_comm]

private lemma fiberTensor_add_right (F : GrushinFiberL2) (G₁ G₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    fiberTensor F (G₁ + G₂) = fiberTensor F G₁ + fiberTensor F G₂ :=
  map_add ((ContinuousLinearMap.toSpanSingleton ℂ F).compLpL 2 (volume : Measure ℝ)) G₁ G₂

private lemma fiberTensor_smul_right (c : ℂ) (F : GrushinFiberL2)
    (G : Lp ℂ 2 (volume : Measure ℝ)) :
    fiberTensor F (c • G) = c • fiberTensor F G :=
  map_smul ((ContinuousLinearMap.toSpanSingleton ℂ F).compLpL 2 (volume : Measure ℝ)) c G

private def fiberTensorL :
    GrushinFiberL2 →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] GrushinDirectIntL2 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ fiberTensor fiberTensor_add_left fiberTensor_smul_left
      fiberTensor_add_right fiberTensor_smul_right)
    1 fun F G ↦ by simpa using (norm_fiberTensor F G).le

private lemma fiberTensorL_apply (F : GrushinFiberL2) (G : Lp ℂ 2 (volume : Measure ℝ)) :
    fiberTensorL F G = fiberTensor F G := rfl

private def fiberBasis1Idx : Type := (exists_hilbertBasis ℂ GrushinFiberL2).choose
private def fiberBasis1 : HilbertBasis fiberBasis1Idx ℂ GrushinFiberL2 :=
  (exists_hilbertBasis ℂ GrushinFiberL2).choose_spec.choose
private def fiberBasis2Idx : Type := (exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))).choose
private def fiberBasis2 : HilbertBasis fiberBasis2Idx ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  (exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))).choose_spec.choose

private lemma orthonormal_fiberBasisTensor :
    Orthonormal ℂ (fun ij : fiberBasis1Idx × fiberBasis2Idx ↦
      fiberTensor (fiberBasis1 ij.1) (fiberBasis2 ij.2)) := by
  classical
  rw [orthonormal_iff_ite]
  intro ij kl
  have h1 := orthonormal_iff_ite.mp fiberBasis1.orthonormal ij.1 kl.1
  have h2 := orthonormal_iff_ite.mp fiberBasis2.orthonormal ij.2 kl.2
  rw [inner_fiberTensor, h1, h2]
  by_cases ha : ij.1 = kl.1 <;> by_cases hb : ij.2 = kl.2 <;> simp [ha, hb, Prod.ext_iff]

private lemma orthogonal_span_fiberBasisTensor_eq_bot :
    (Submodule.span ℂ (Set.range (fun ij : fiberBasis1Idx × fiberBasis2Idx ↦
      fiberTensor (fiberBasis1 ij.1) (fiberBasis2 ij.2))))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_
  rw [Submodule.mem_orthogonal] at hf
  have hz : ∀ (F : GrushinFiberL2) (G : Lp ℂ 2 (volume : Measure ℝ)),
      ⟪fiberTensor F G, f⟫_ℂ = 0 := by
    intro F G
    rw [inner_eq_zero_symm]
    have hstep (i : fiberBasis1Idx) :
        (innerSL ℂ f).comp (fiberTensorL (fiberBasis1 i)) = 0 := by
      apply ContinuousLinearMap.ext_on (s := Set.range fiberBasis2)
        (Submodule.dense_iff_topologicalClosure_eq_top.mpr fiberBasis2.dense_span)
      rintro _ ⟨j, rfl⟩
      simp only [ContinuousLinearMap.comp_apply, zero_apply, innerSL_apply_apply,
        fiberTensorL_apply]
      exact inner_eq_zero_symm.mp (hf _ (Submodule.subset_span ⟨(i, j), rfl⟩))
    have hzero : (innerSL ℂ f).comp (fiberTensorL.flip G) = 0 := by
      apply ContinuousLinearMap.ext_on (s := Set.range fiberBasis1)
        (Submodule.dense_iff_topologicalClosure_eq_top.mpr fiberBasis1.dense_span)
      rintro _ ⟨i, rfl⟩
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        zero_apply, innerSL_apply_apply, fiberTensorL_apply]
      have hi := DFunLike.congr_fun (hstep i) G
      simpa only [ContinuousLinearMap.comp_apply, zero_apply, innerSL_apply_apply,
        fiberTensorL_apply] using hi
    have h0 := DFunLike.congr_fun hzero F
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, innerSL_apply_apply, fiberTensorL_apply] using h0
  have hF_ae (F : GrushinFiberL2) : ∀ᵐ y ∂(volume : Measure ℝ), ⟪F, f y⟫_ℂ = 0 := by
    have hmem : MemLp (fun y : ℝ ↦ ⟪F, f y⟫_ℂ) 2 (volume : Measure ℝ) :=
      (innerSL ℂ F).comp_memLp' (Lp.memLp f)
    have hae := Lp.ae_eq_zero_of_forall_setIntegral_eq_zero
      (hmem.toLp _) (by norm_num) (by norm_num)
      (fun s _ hs ↦ integrableOn_Lp_of_measure_ne_top _ one_le_two hs.ne)
      (fun s hs hs_fin ↦ by
        let G : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 hs hs_fin.ne (1 : ℂ)
        have hG_ae : ⇑G =ᵐ[volume] s.indicator fun _ ↦ (1 : ℂ) := indicatorConstLp_coeFn
        have h0 := hz F G
        rw [L2.inner_def] at h0
        have heq : ∫ y : ℝ, ⟪(fiberTensor F G) y, f y⟫_ℂ ∂volume =
            ∫ y in s, ⟪F, f y⟫_ℂ ∂volume := by
          rw [← integral_indicator hs]
          refine integral_congr_ae ?_
          filter_upwards [coeFn_fiberTensor F G, hG_ae] with y hy1 hy2
          rw [hy1, hy2]
          by_cases hys : y ∈ s <;> simp [hys]
        rw [heq] at h0
        rw [setIntegral_congr_ae hs ((hmem.coeFn_toLp).mono fun y hy _ ↦ hy)]
        exact h0)
    filter_upwards [hmem.coeFn_toLp, hae] with y hy1 hy2
    rw [← hy1, hy2]; rfl
  obtain ⟨D, hD_cnt, hD_sub⟩ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.isSeparable_range
  have hD_ae : ∀ᵐ y ∂(volume : Measure ℝ), ∀ F ∈ D, ⟪F, f y⟫_ℂ = 0 :=
    (ae_ball_iff hD_cnt).mpr fun F _ ↦ hF_ae F
  apply Lp.ext
  filter_upwards [(Lp.aestronglyMeasurable f).ae_eq_mk, hD_ae,
    Lp.coeFn_zero GrushinFiberL2 2 (volume : Measure ℝ)] with y hy_mk hyD hy0
  rw [hy0, Pi.zero_apply]
  have hy_cl : f y ∈ closure D := by
    rw [hy_mk]
    exact hD_sub ⟨y, rfl⟩
  have hinner_zero : ⟪f y, f y⟫_ℂ = 0 := by
    have hcont : Continuous (fun F : GrushinFiberL2 ↦ ⟪F, f y⟫_ℂ) :=
      continuous_id.inner continuous_const
    exact (isClosed_singleton.preimage hcont).closure_subset_iff.mpr
      (fun F hF ↦ hyD F hF) hy_cl
  exact inner_self_eq_zero.mp hinner_zero

private def grushinDirectIntBasis :
    HilbertBasis (fiberBasis1Idx × fiberBasis2Idx) ℂ GrushinDirectIntL2 :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_fiberBasisTensor
    orthogonal_span_fiberBasisTensor_eq_bot

/-- Unitary equivalence between $L^2(\mathbb{R}^+ \times \mathbb{R}, \mathrm{d}x\,\mathrm{d}y)$
and the constant-fiber direct integral space $L^2(\mathbb{R}; L^2(\mathbb{R}^+))$
(`Quantum_confinement.tex:329`). -/
def grushinProdToFiberEquiv : GrushinFlatProdL2 ≃ₗᵢ[ℂ] GrushinDirectIntL2 :=
  (fiberBasis1.prod fiberBasis2).repr.trans grushinDirectIntBasis.repr.symm

theorem grushinProdToFiberEquiv_prodMul (F : GrushinFiberL2) (G : Lp ℂ 2 (volume : Measure ℝ)) :
    grushinProdToFiberEquiv (Lp.prodMul F G) =
      (ContinuousLinearMap.toSpanSingleton ℂ F).compLpL 2 (volume : Measure ℝ) G := by
  classical
  let U : GrushinFlatProdL2 →L[ℂ] GrushinDirectIntL2 :=
    grushinProdToFiberEquiv.toLinearIsometry.toContinuousLinearMap
  let L₁ : GrushinFiberL2 →L[ℂ] GrushinDirectIntL2 := U.comp (Lp.prodMulL.flip G)
  let L₂ : GrushinFiberL2 →L[ℂ] GrushinDirectIntL2 := fiberTensorL.flip G
  suffices h : L₁ = L₂ by
    have hF := DFunLike.congr_fun h F
    simpa only [L₁, L₂, U, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      Lp.prodMulL_apply, fiberTensorL_apply, fiberTensor] using hF
  apply ContinuousLinearMap.ext_on (s := Set.range fiberBasis1)
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr fiberBasis1.dense_span)
  rintro _ ⟨i, rfl⟩
  let M₁ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] GrushinDirectIntL2 :=
    U.comp (Lp.prodMulL (fiberBasis1 i))
  let M₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] GrushinDirectIntL2 := fiberTensorL (fiberBasis1 i)
  suffices hM : M₁ = M₂ by
    have hG := DFunLike.congr_fun hM G
    simpa only [M₁, M₂, L₁, L₂, U, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, Lp.prodMulL_apply, fiberTensorL_apply] using hG
  apply ContinuousLinearMap.ext_on (s := Set.range fiberBasis2)
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr fiberBasis2.dense_span)
  rintro _ ⟨j, rfl⟩
  have hgoal : grushinProdToFiberEquiv (Lp.prodMul (fiberBasis1 i) (fiberBasis2 j)) =
      fiberTensor (fiberBasis1 i) (fiberBasis2 j) := by
    rw [← HilbertBasis.prod_apply fiberBasis1 fiberBasis2 (i, j)]
    simp only [grushinProdToFiberEquiv, LinearIsometryEquiv.trans_apply]
    rw [HilbertBasis.repr_self, grushinDirectIntBasis.repr_symm_single]
    simp [grushinDirectIntBasis]
  simpa [M₁, M₂, U, fiberTensorL_apply, Lp.prodMulL_apply] using hgoal

theorem grushinProdToFiberEquiv_toLp_of_slice {u : ℝ × ℝ → ℂ}
    (hu : MemLp u 2 ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)))
    {v : ℝ → GrushinFiberL2} (hv : MemLp v 2 (volume : Measure ℝ))
    (hslice : ∀ᵐ y ∂(volume : Measure ℝ),
      ⇑(v y) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun x ↦ u (x, y)) :
    grushinProdToFiberEquiv (hu.toLp u) = hv.toLp v := by
  suffices h : ∀ (F : GrushinFiberL2) (G : Lp ℂ 2 (volume : Measure ℝ)),
      ⟪fiberTensor F G, hv.toLp v⟫_ℂ = ⟪fiberTensor F G, grushinProdToFiberEquiv (hu.toLp u)⟫_ℂ by
    symm
    apply grushinDirectIntBasis.repr.injective
    ext ij
    simp only [HilbertBasis.repr_apply_apply, grushinDirectIntBasis,
      HilbertBasis.coe_mkOfOrthogonalEqBot]
    exact h (fiberBasis1 ij.1) (fiberBasis2 ij.2)
  intro F G
  have hprod : grushinProdToFiberEquiv (Lp.prodMul F G) = fiberTensor F G :=
    grushinProdToFiberEquiv_prodMul F G
  have hR_int : Integrable (fun p : ℝ × ℝ ↦ ⟪(Lp.prodMul F G) p, u p⟫_ℂ)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) :=
    (Lp.memLp (Lp.prodMul F G)).integrable_inner hu
  have hR_eq : ⟪fiberTensor F G, grushinProdToFiberEquiv (hu.toLp u)⟫_ℂ =
      ∫ y : ℝ, ∫ x in Set.Ioi (0 : ℝ), ⟪F x * G y, u (x, y)⟫_ℂ ∂volume := by
    rw [← hprod, grushinProdToFiberEquiv.inner_map_map, L2.inner_def]
    have h1 : ∫ p : ℝ × ℝ, ⟪(Lp.prodMul F G) p, (hu.toLp u) p⟫_ℂ
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) =
        ∫ p : ℝ × ℝ, ⟪F p.1 * G p.2, u p⟫_ℂ
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_prodMul F G, hu.coeFn_toLp] with p hp1 hp2
      rw [hp1, hp2]
    rw [h1]
    refine integral_prod_symm (fun p : ℝ × ℝ ↦ ⟪F p.1 * G p.2, u p⟫_ℂ) ?_
    refine hR_int.congr ?_
    filter_upwards [Lp.coeFn_prodMul F G] with p hp
    rw [hp]
  have hL_eq : ⟪fiberTensor F G, hv.toLp v⟫_ℂ =
      ∫ y : ℝ, ∫ x in Set.Ioi (0 : ℝ), ⟪F x * G y, u (x, y)⟫_ℂ ∂volume := by
    rw [L2.inner_def]
    have h1 : ∫ y : ℝ, ⟪(fiberTensor F G) y, (hv.toLp v) y⟫_ℂ ∂volume =
        ∫ y : ℝ, ⟪G y • F, v y⟫_ℂ ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_fiberTensor F G, hv.coeFn_toLp] with y hy1 hy2
      rw [hy1, hy2]
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [hslice] with y hy
    rw [inner_smul_left, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hy] with x hx
    rw [hx, RCLike.inner_apply, RCLike.inner_apply, map_mul]
    ring
  rw [hL_eq, hR_eq]

/-- Partial Fourier transform in the $y$-variable,
$\mathcal{F}_2 : L^2(\mathbb{R}^+ \times \mathbb{R}, \mathrm{d}x\,\mathrm{d}y) \xrightarrow{\sim}
L^2(\mathbb{R}, \mathrm{d}\xi; L^2(\mathbb{R}^+, \mathrm{d}x))$
(`Quantum_confinement.tex:319-322`). -/
def grushinPartialFourierEquiv : GrushinFlatProdL2 ≃ₗᵢ[ℂ] GrushinDirectIntL2 :=
  grushinProdToFiberEquiv.trans (Lp.bochnerPlancherelEquivReal GrushinFiberL2)

theorem grushinPartialFourierEquiv_def :
    grushinPartialFourierEquiv =
      grushinProdToFiberEquiv.trans (Lp.bochnerPlancherelEquivReal GrushinFiberL2) := by
  rfl

theorem grushinPartialFourierEquiv_apply_of_slice {u : ℝ × ℝ → ℂ}
    (hu : MemLp u 2 ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure ℝ)))
    {v : ℝ → GrushinFiberL2} (hv_int : Integrable v (volume : Measure ℝ))
    (hv : MemLp v 2 (volume : Measure ℝ))
    (hslice : ∀ᵐ y ∂(volume : Measure ℝ),
      ⇑(v y) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun x ↦ u (x, y)) :
    ⇑(grushinPartialFourierEquiv (hu.toLp u)) =ᵐ[volume] bochnerFourier v := by
  rw [grushinPartialFourierEquiv_def, LinearIsometryEquiv.trans_apply,
    grushinProdToFiberEquiv_toLp_of_slice hu hv hslice]
  exact hv_int.coeFn_bochnerPlancherelEquiv_toLp hv

/-- Combined unitary equivalence $U_{\mathrm{tot}} = \mathcal{F}_2 \circ U_\alpha : L^2(M_\alpha)
\xrightarrow{\sim} L^2(\mathbb{R}; L^2(\mathbb{R}^+))$ reducing $\Delta_\alpha$ to $A_\alpha$. -/
def grushinTotalEquiv (α : ℝ) : GrushinManifoldL2 α ≃ₗᵢ[ℂ] GrushinDirectIntL2 :=
  (grushinManifoldToHalfPlaneL2 α).trans ((grushinGaugeEquiv α).trans grushinPartialFourierEquiv)

theorem grushinTotalEquiv_def (α : ℝ) :
    grushinTotalEquiv α =
      (grushinManifoldToHalfPlaneL2 α).trans
        ((grushinGaugeEquiv α).trans grushinPartialFourierEquiv) := by
  rfl

end Papers.arxiv_2101_04412
