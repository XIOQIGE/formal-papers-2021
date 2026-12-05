module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwu Guo, Andrea Manzoni, Maurice Amendt,
   Paolo Conti, Jan S. Hesthaven, "Multi-fidelity regression using artificial neural networks:
   efficient approximation of parameter-dependent output quantities", arXiv:2102.13403 (v1),
   https://arxiv.org/abs/2102.13403, DOI: https://doi.org/10.1016/j.cma.2021.114378. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.ComplexHelmholtz
public import PaperLib.Analysis.Sobolev.ComplexW12.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2102_13403.AcousticHornReducedOrder

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Acoustic Horn Strong-to-Weak Equivalence, Reflection Intensity, and Waveguide Witness

Formalization of the polyhedral Green's-identity implication from the strong-form mixed
Neumann–Robin Helmholtz BVP (Section 5, Eq. (15)) to the continuous weak formulation (Appendix B,
Eqs. (16)–(18)), the trace-based index of reflection intensity (IRI) functional and its
$H^1(\Omega)$-Lipschitz stability bound, and the concrete non-vacuity witness on the open unit
square waveguide $(0, 1)^2$ in Mengwu Guo, Andrea Manzoni, Maurice Amendt, Paolo Conti, and Jan S.
Hesthaven, *Multi-fidelity regression using artificial neural networks: efficient approximation of
parameter-dependent output quantities* (`arXiv:2102.13403v1`), proved under standard Lean axioms.

## Main declarations

* `AcousticHorn.strongHelmholtzHorn_implies_weakForm`: Green's-identity implication from the
  strong-form mixed Neumann–Robin Helmholtz BVP (Eq. (15)) to the weak formulation (Eqs. (16)–(18))
  on bounded convex polyhedra.
* `AcousticHorn.constW12Complex`, `AcousticHorn.value_constW12Complex_ae`,
  `AcousticHorn.reflectionIntensityIndex`, `AcousticHorn.reflectionIntensityIndex_def`,
  `AcousticHorn.reflectionIntensityIndex_nonneg`,
  `AcousticHorn.reflectionIntensityIndex_eq_zero_of_value_ae_eq_one`,
  `AcousticHorn.reflectionIntensityIndex_const_one`,
  `AcousticHorn.abs_reflectionIntensityIndex_sub_le`: canonical trace-based index of reflection
  intensity (IRI) functional and $H^1(\Omega)$-Lipschitz stability bound.
* `AcousticHorn.exists_nontrivial_acousticHorn_witness`: concrete non-vacuity witness on the open
  unit square waveguide $(0, 1)^2$ verifying positive radiation dissipation, nonzero load form,
  and zero reflection intensity for a unit right-propagating plane wave.

## Source correspondence

From `main.tex` (`arXiv:2102.13403v1`):

* Section 5 (`\label{eq: Helmholtz_system}`, `\label{fig:geom_horn}`, lines 507–543):
  `reflectionIntensityIndex`, `reflectionIntensityIndex_nonneg`,
  `reflectionIntensityIndex_const_one`, `abs_reflectionIntensityIndex_sub_le`.
* Appendix B (`\label{eq: weak_form}`, lines 746–757):
  `strongHelmholtzHorn_implies_weakForm`, `exists_nontrivial_acousticHorn_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_13403

namespace AcousticHorn

open scoped Matrix ComplexConjugate ContDiff Distributions ENNReal Gradient
  InnerProductSpace NNReal Topology
open Bornology Finset Laplacian MeasureTheory Metric Module Set TopologicalSpace TauCeti

/-! ### Section 5 → Appendix B: Strong-to-Weak Green's Identity Equivalence (Eqs. (15)–(18)) -/

section PolyhedralStrongToWeak

private lemma dense_range_ofTestFunction_pair {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
    [MeasurableSpace F] [BorelSpace F]
    {ι : Type*} [Finite ι] {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) :
    DenseRange fun p : 𝓓((⊤ : Opens F), ℝ) × 𝓓((⊤ : Opens F), ℝ) ↦ W12Complex.mk
        (W1p.restrictL (le_top : openPolyhedronOpens ν c ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 p.1))
        (W1p.restrictL (le_top : openPolyhedronOpens ν c ≤ ⊤)
          (W1p.ofTestFunctionₗ volume ⊤ 2 p.2)) := by
  rw [Metric.denseRange_iff]; intro v ε hε
  have hd := Metric.denseRange_iff.1
    (W1p.denseRange_restrictL_ofTestFunctionₗ_openPolyhedron (p := 2) ENNReal.ofNat_ne_top hbdd)
  obtain ⟨φ₁, hφ₁⟩ := hd v.re (ε / 2) (half_pos hε)
  obtain ⟨φ₂, hφ₂⟩ := hd v.im (ε / 2) (half_pos hε)
  refine ⟨(φ₁, φ₂), ?_⟩; rw [dist_eq_norm] at hφ₁ hφ₂ ⊢
  set w₁ := W1p.restrictL (le_top : openPolyhedronOpens ν c ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ₁)
  set w₂ := W1p.restrictL (le_top : openPolyhedronOpens ν c ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ₂)
  have hsq : ‖v - W12Complex.mk w₁ w₂‖ ^ 2 ≤ (‖v.re - w₁‖ + ‖v.im - w₂‖) ^ 2 := by
    rw [W12Complex.norm_sq_eq, W12Complex.re_sub, W12Complex.im_sub,
      W12Complex.re_mk, W12Complex.im_mk]
    nlinarith [norm_nonneg (v.re - w₁), norm_nonneg (v.im - w₂)]
  nlinarith [norm_nonneg (v - W12Complex.mk w₁ w₂), norm_nonneg (v.re - w₁),
    norm_nonneg (v.im - w₂)]

private lemma measurableSet_openPolyhedronFacet {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {ι : Type*} [Finite ι] (ν : ι → F) (c : ι → ℝ) (i : ι) :
    MeasurableSet (openPolyhedronFacet ν c i) := by
  have heq : openPolyhedronFacet ν c i =
      polyhedronFacet ν c i ∩ ⋂ (j : ι) (_ : j ≠ i), {x | ⟪x, ν j⟫_ℝ < c j} := by
    ext x
    simp only [mem_openPolyhedronFacet_iff, mem_inter_iff, mem_polyhedronFacet_iff,
      mem_iInter, mem_ofPred_eq, and_assoc]
  rw [heq]
  exact (measurableSet_polyhedronFacet ν c i).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet)

private lemma setIntegral_biUnion_polyhedronFacet {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {ι : Type*} [Finite ι] {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ) (hbdd : IsBounded (openPolyhedron ν c))
    (S : Finset ι) {f : F → ℂ} (hf : Continuous f) :
    ∫ x in ⋃ i ∈ S, polyhedronFacet ν c i, f x ∂μHE[finrank ℝ F - 1] =
      ∑ i ∈ S, ∫ x in polyhedronFacet ν c i, f x ∂μHE[finrank ℝ F - 1] := by
  classical
  set μ := (μHE[finrank ℝ F - 1] : Measure F)
  have hae_facet : ∀ i : ι,
      (openPolyhedronFacet ν c i : Set F) =ᵐ[μ] polyhedronFacet ν c i := fun i ↦ by
    have hsub : openPolyhedronFacet ν c i ⊆ polyhedronFacet ν c i := fun x hx ↦ ⟨hx.1, hx.2.1⟩
    conv_rhs => rw [← union_sdiff_cancel hsub]
    exact (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2
      (euclideanHausdorffMeasure_polyhedronFacet_diff_open_eq_zero hν hdist c i))).symm
  have hae_union : (⋃ i ∈ S, openPolyhedronFacet ν c i : Set F) =ᵐ[μ]
      (⋃ i ∈ S, polyhedronFacet ν c i : Set F) :=
    ae_eq_set_biUnion S.countable_toSet fun i _ ↦ hae_facet i
  have hint : ∀ i ∈ S, IntegrableOn f (openPolyhedronFacet ν c i) μ := fun i _ ↦ by
    obtain ⟨M, hM⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
    have hsub : openPolyhedronFacet ν c i ⊆ polyhedronFacet ν c i := fun x hx ↦ ⟨hx.1, hx.2.1⟩
    have : IsFiniteMeasure (μ.restrict (openPolyhedronFacet ν c i)) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact lt_of_le_of_lt (measure_mono hsub)
            (euclideanHausdorffMeasure_polyhedronFacet_lt_top hν c hbdd i)⟩
    exact Integrable.of_bound hf.aestronglyMeasurable M
      ((ae_restrict_iff' (measurableSet_openPolyhedronFacet ν c i)).2
        (Filter.Eventually.of_forall fun x hx ↦ hM x (frontier_subset_closure hx.1)))
  rw [← setIntegral_congr_set hae_union,
    integral_biUnion_finset S (fun i _ ↦ measurableSet_openPolyhedronFacet ν c i)
      (fun i _ j _ hij ↦ pairwise_disjoint_openPolyhedronFacet ν c hij) hint]
  refine Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_set (hae_facet i)

private lemma sum_polyhedronFacet_complexNormalDeriv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : ι → WithLp 2 (ℝ × ℝ)} (hν : ∀ i, ‖ν i‖ = 1)
    (c : ι → ℝ) (hbdd : IsBounded (openPolyhedron ν c))
    (Io Ii In : Finset ι) (hIoIi : Disjoint Io Ii) (hIoIn : Disjoint Io In)
    (hIiIn : Disjoint Ii In) (huniv : Io ∪ Ii ∪ In = Finset.univ)
    (k R A : ℝ) {u ψ : WithLp 2 (ℝ × ℝ) → ℂ} (hu : Continuous u) (hψ : Continuous ψ)
    (hbc_o : ∀ i ∈ Io, ∀ x ∈ polyhedronFacet ν c i,
      (Complex.I * (k : ℂ) + ((1 / (2 * R) : ℝ) : ℂ)) * u x +
        Helmholtz.complexNormalDeriv (ν i) u x = 0)
    (hbc_i : ∀ i ∈ Ii, ∀ x ∈ polyhedronFacet ν c i,
      Complex.I * (k : ℂ) * u x + Helmholtz.complexNormalDeriv (ν i) u x =
        2 * Complex.I * (k : ℂ) * (A : ℂ))
    (hbc_n : ∀ i ∈ In, ∀ x ∈ polyhedronFacet ν c i,
      Helmholtz.complexNormalDeriv (ν i) u x = 0) :
    (∑ i : ι, ∫ x in polyhedronFacet ν c i,
        Helmholtz.complexNormalDeriv (ν i) u x * starRingEnd ℂ (ψ x) ∂μHE[1]) =
      -(Complex.I * (k : ℂ) + ((1 / (2 * R) : ℝ) : ℂ)) *
          (∑ i ∈ Io, ∫ x in polyhedronFacet ν c i, u x * starRingEnd ℂ (ψ x) ∂μHE[1]) +
        ((2 * Complex.I * (k : ℂ) * (A : ℂ)) *
          (∑ i ∈ Ii, ∫ x in polyhedronFacet ν c i, starRingEnd ℂ (ψ x) ∂μHE[1]) -
        (Complex.I * (k : ℂ)) *
          (∑ i ∈ Ii, ∫ x in polyhedronFacet ν c i, u x * starRingEnd ℂ (ψ x) ∂μHE[1])) := by
  have hdim2 : finrank ℝ (WithLp 2 (ℝ × ℝ)) - 1 = 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, finrank_prod, finrank_self]
  have hsum_split :
      (∑ i : ι, ∫ x in polyhedronFacet ν c i,
          Helmholtz.complexNormalDeriv (ν i) u x * starRingEnd ℂ (ψ x) ∂μHE[1]) =
      (∑ i ∈ Io, ∫ x in polyhedronFacet ν c i,
          Helmholtz.complexNormalDeriv (ν i) u x * starRingEnd ℂ (ψ x) ∂μHE[1]) +
      (∑ i ∈ Ii, ∫ x in polyhedronFacet ν c i,
          Helmholtz.complexNormalDeriv (ν i) u x * starRingEnd ℂ (ψ x) ∂μHE[1]) +
      (∑ i ∈ In, ∫ x in polyhedronFacet ν c i,
          Helmholtz.complexNormalDeriv (ν i) u x * starRingEnd ℂ (ψ x) ∂μHE[1]) := by
    rw [← huniv, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hIoIn, hIiIn⟩),
      Finset.sum_union hIoIi]
  have hfacet_int : ∀ (i : ι) (g : WithLp 2 (ℝ × ℝ) → ℂ), Continuous g →
      IntegrableOn g (polyhedronFacet ν c i) μHE[1] := fun i g hg ↦ by
    obtain ⟨M, hM⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
    have hfin : IsFiniteMeasure ((μHE[1] : Measure _).restrict (polyhedronFacet ν c i)) :=
      ⟨by rw [Measure.restrict_apply_univ]
          simpa [hdim2] using euclideanHausdorffMeasure_polyhedronFacet_lt_top hν c hbdd i⟩
    exact Integrable.of_bound hg.aestronglyMeasurable M
      ((ae_restrict_iff' (measurableSet_polyhedronFacet ν c i)).2
        (Filter.Eventually.of_forall fun x hx ↦ hM x (frontier_subset_closure hx.1)))
  have ho_bc :
      (∑ i ∈ Io, ∫ x in polyhedronFacet ν c i,
          Helmholtz.complexNormalDeriv (ν i) u x * starRingEnd ℂ (ψ x) ∂μHE[1]) =
      -(Complex.I * (k : ℂ) + ((1 / (2 * R) : ℝ) : ℂ)) *
        (∑ i ∈ Io, ∫ x in polyhedronFacet ν c i, u x * starRingEnd ℂ (ψ x) ∂μHE[1]) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_polyhedronFacet ν c i) fun x hx ↦ ?_
    have h1 := eq_neg_of_add_eq_zero_right (hbc_o i hi x hx)
    rw [h1]; ring
  have hi_bc :
      (∑ i ∈ Ii, ∫ x in polyhedronFacet ν c i,
          Helmholtz.complexNormalDeriv (ν i) u x * starRingEnd ℂ (ψ x) ∂μHE[1]) =
      (2 * Complex.I * (k : ℂ) * (A : ℂ)) *
        (∑ i ∈ Ii, ∫ x in polyhedronFacet ν c i, starRingEnd ℂ (ψ x) ∂μHE[1]) -
      (Complex.I * (k : ℂ)) *
        (∑ i ∈ Ii, ∫ x in polyhedronFacet ν c i, u x * starRingEnd ℂ (ψ x) ∂μHE[1]) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 := hfacet_int i (fun x ↦ starRingEnd ℂ (ψ x)) (Complex.continuous_conj.comp hψ)
    have hi2 := hfacet_int i (fun x ↦ u x * starRingEnd ℂ (ψ x))
      (hu.mul (Complex.continuous_conj.comp hψ))
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hi1.const_mul _) (hi2.const_mul _)]
    refine setIntegral_congr_fun (measurableSet_polyhedronFacet ν c i) fun x hx ↦ ?_
    have h1 : Helmholtz.complexNormalDeriv (ν i) u x =
        2 * Complex.I * (k : ℂ) * (A : ℂ) - Complex.I * (k : ℂ) * u x :=
      eq_sub_of_add_eq' (hbc_i i hi x hx)
    rw [h1]; ring
  have hn_bc :
      (∑ i ∈ In, ∫ x in polyhedronFacet ν c i,
          Helmholtz.complexNormalDeriv (ν i) u x * starRingEnd ℂ (ψ x) ∂μHE[1]) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have h0 : ∫ x in polyhedronFacet ν c i,
        Helmholtz.complexNormalDeriv (ν i) u x * starRingEnd ℂ (ψ x) ∂μHE[1] =
        ∫ _ in polyhedronFacet ν c i, (0 : ℂ) ∂μHE[1] :=
      setIntegral_congr_fun (measurableSet_polyhedronFacet ν c i) fun x hx ↦ by
        rw [hbc_n i hi x hx, zero_mul]
    rw [h0, integral_zero]
  rw [hsum_split, ho_bc, hi_bc, hn_bc, add_zero]

private lemma integral_helmholtz_sub_eq_of_ae {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (k : ℝ) {u ψ : WithLp 2 (ℝ × ℝ) → ℂ} (uW wφ : W12Complex volume Ω)
    (hu_val : W12Complex.value uW =ᵐ[volume.restrict (Ω : Set _)] u)
    (hw_val : W12Complex.value wφ =ᵐ[volume.restrict (Ω : Set _)] ψ)
    (hu_gre : W12Complex.gradRe uW =ᵐ[volume.restrict (Ω : Set _)] ∇ (fun x ↦ (u x).re))
    (hu_gim : W12Complex.gradIm uW =ᵐ[volume.restrict (Ω : Set _)] ∇ (fun x ↦ (u x).im))
    (hw_re : W12Complex.gradRe wφ =ᵐ[volume.restrict (Ω : Set _)] ∇ (fun x ↦ (ψ x).re))
    (hw_im : W12Complex.gradIm wφ =ᵐ[volume.restrict (Ω : Set _)] ∇ (fun x ↦ (ψ x).im))
    (hpde : ∀ x ∈ (Ω : Set _), Helmholtz.complexLaplacian u x + (k ^ 2 : ℂ) * u x = 0) :
    (∫ x in (Ω : Set _),
        (Helmholtz.sobolevComplexGradInner uW wφ x -
          (k ^ 2 : ℂ) * W12Complex.value uW x * starRingEnd ℂ (W12Complex.value wφ x))) =
      ∫ x in (Ω : Set _),
        (Helmholtz.complexLaplacian u x * starRingEnd ℂ (ψ x) +
          Helmholtz.complexGradInner u ψ x) := by
  refine integral_congr_ae ?_
  filter_upwards [hu_val, hw_val, hu_gre, hu_gim, hw_re, hw_im,
    ae_restrict_mem Ω.isOpen.measurableSet] with x huv hwv hugr hugi hwgr hwgi hx
  rw [Helmholtz.sobolevComplexGradInner_def, Helmholtz.complexGradInner_def,
    huv, hwv, hugr, hugi, hwgr, hwgi]
  have hlap : Helmholtz.complexLaplacian u x = -(k ^ 2 : ℂ) * u x := by
    simpa [neg_mul] using eq_neg_of_add_eq_zero_left (hpde x hx)
  rw [hlap]; ring

private lemma testFunctionPair_w12_ae {ι : Type*} [Finite ι]
    {ν : ι → WithLp 2 (ℝ × ℝ)} (c : ι → ℝ)
    (p : 𝓓((⊤ : Opens (WithLp 2 (ℝ × ℝ))), ℝ) × 𝓓((⊤ : Opens (WithLp 2 (ℝ × ℝ))), ℝ))
    (wφ : W12Complex volume (openPolyhedronOpens ν c))
    (hwφ : wφ = W12Complex.mk
      (W1p.restrictL (le_top : openPolyhedronOpens ν c ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 p.1))
      (W1p.restrictL (le_top : openPolyhedronOpens ν c ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 p.2))) :
    let ψ : WithLp 2 (ℝ × ℝ) → ℂ := fun x ↦ (p.1 x : ℂ) + Complex.I * (p.2 x : ℂ)
    (W12Complex.value wφ =ᵐ[volume.restrict (openPolyhedronOpens ν c : Set _)] ψ) ∧
    (W12Complex.gradRe wφ =ᵐ[volume.restrict (openPolyhedronOpens ν c : Set _)]
      ∇ (fun x ↦ (ψ x).re)) ∧
    (W12Complex.gradIm wφ =ᵐ[volume.restrict (openPolyhedronOpens ν c : Set _)]
      ∇ (fun x ↦ (ψ x).im)) := by
  intro ψ
  have hw_val : W12Complex.value wφ =ᵐ[volume.restrict (openPolyhedronOpens ν c : Set _)] ψ := by
    filter_upwards [W12Complex.value_apply_ae wφ,
      W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
        (le_top : openPolyhedronOpens ν c ≤ ⊤) p.1,
      W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
        (le_top : openPolyhedronOpens ν c ≤ ⊤) p.2] with x h1 hr hi
    rw [h1, hwφ, W12Complex.re_mk, W12Complex.im_mk, hr, hi]
  have hgrad_tf (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × ℝ))), ℝ)) :
      W1p.gradient (W1p.restrictL (le_top : openPolyhedronOpens ν c ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) =ᵐ[
        volume.restrict (openPolyhedronOpens ν c : Set _)]
      ∇ (φ : WithLp 2 (ℝ × ℝ) → ℝ) :=
    (W1p.gradient_restrictL_ae (le_top : openPolyhedronOpens ν c ≤ ⊤) _).trans
      (ae_restrict_of_ae_restrict_of_subset (subset_univ _)
        (W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) φ ▸
          gradientTestFunctionLp_apply_ae (mu := volume) 2 φ))
  have hψ_re : (fun x ↦ (ψ x).re) = (p.1 : WithLp 2 (ℝ × ℝ) → ℝ) := by ext x; simp [ψ]
  have hψ_im : (fun x ↦ (ψ x).im) = (p.2 : WithLp 2 (ℝ × ℝ) → ℝ) := by ext x; simp [ψ]
  refine ⟨hw_val, ?_, ?_⟩
  · rw [hψ_re, hwφ, W12Complex.gradRe_def, W12Complex.re_mk]; exact hgrad_tf p.1
  · rw [hψ_im, hwφ, W12Complex.gradIm_def, W12Complex.im_mk]; exact hgrad_tf p.2

private lemma setIntegral_bdry_trace_mul_eq {ι : Type*} [Finite ι]
    {ν : ι → WithLp 2 (ℝ × ℝ)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ) (hbdd : IsBounded (openPolyhedron ν c))
    {L : ℝ≥0} (hΩ : (openPolyhedronOpens ν c : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (S : Finset ι) (uW wφ : W12Complex volume (openPolyhedronOpens ν c))
    {u ψ : WithLp 2 (ℝ × ℝ) → ℂ} (hu : Continuous u) (hψ : Continuous ψ)
    (hu_val : W12Complex.value uW =ᵐ[volume.restrict (openPolyhedronOpens ν c : Set _)] u)
    (hw_val : W12Complex.value wφ =ᵐ[volume.restrict (openPolyhedronOpens ν c : Set _)] ψ) :
    let Γ := ⋃ i ∈ S, polyhedronFacet ν c i
    (∫ x in Γ, w12BoundaryTrace hΩ hbdd Γ uW x *
        starRingEnd ℂ (w12BoundaryTrace hΩ hbdd Γ wφ x) ∂μHE[1]) =
      ∑ i ∈ S, ∫ x in polyhedronFacet ν c i, u x * starRingEnd ℂ (ψ x) ∂μHE[1] := by
  intro Γ
  have hdim1 : finrank ℝ ℝ = 1 := finrank_self ℝ
  have hdim2 : finrank ℝ (WithLp 2 (ℝ × ℝ)) - 1 = 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, finrank_prod, finrank_self]
  have hΓ_sub : Γ ⊆ frontier (openPolyhedron ν c) := iUnion₂_subset fun i _ x hx ↦ hx.1
  have hΓ_meas : MeasurableSet Γ :=
    Finset.measurableSet_biUnion S fun i _ ↦ measurableSet_polyhedronFacet ν c i
  have hu_tr : w12BoundaryTrace hΩ hbdd Γ uW =ᵐ[(μHE[1] : Measure _).restrict Γ] u := by
    simpa [hdim1] using w12BoundaryTrace_ae_eq_of_continuousOn hΩ hbdd hΓ_sub hΓ_meas
      hu.continuousOn hu_val
  have hw_tr : w12BoundaryTrace hΩ hbdd Γ wφ =ᵐ[(μHE[1] : Measure _).restrict Γ] ψ := by
    simpa [hdim1] using w12BoundaryTrace_ae_eq_of_continuousOn hΩ hbdd hΓ_sub hΓ_meas
      hψ.continuousOn hw_val
  have hae : (∫ x in Γ, w12BoundaryTrace hΩ hbdd Γ uW x *
        starRingEnd ℂ (w12BoundaryTrace hΩ hbdd Γ wφ x) ∂μHE[1]) =
      ∫ x in Γ, u x * starRingEnd ℂ (ψ x) ∂μHE[1] := by
    refine integral_congr_ae ?_
    filter_upwards [hu_tr, hw_tr] with x h1 h2; rw [h1, h2]
  rw [hae]
  have hsum := setIntegral_biUnion_polyhedronFacet hν hdist c hbdd S
    (hu.mul (Complex.continuous_conj.comp hψ))
  rwa [hdim2] at hsum

private lemma setIntegral_bdry_trace_conj_eq {ι : Type*} [Finite ι]
    {ν : ι → WithLp 2 (ℝ × ℝ)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ) (hbdd : IsBounded (openPolyhedron ν c))
    {L : ℝ≥0} (hΩ : (openPolyhedronOpens ν c : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (S : Finset ι) (wφ : W12Complex volume (openPolyhedronOpens ν c))
    {ψ : WithLp 2 (ℝ × ℝ) → ℂ} (hψ : Continuous ψ)
    (hw_val : W12Complex.value wφ =ᵐ[volume.restrict (openPolyhedronOpens ν c : Set _)] ψ) :
    let Γ := ⋃ i ∈ S, polyhedronFacet ν c i
    (∫ x in Γ, starRingEnd ℂ (w12BoundaryTrace hΩ hbdd Γ wφ x) ∂μHE[1]) =
      ∑ i ∈ S, ∫ x in polyhedronFacet ν c i, starRingEnd ℂ (ψ x) ∂μHE[1] := by
  intro Γ
  have hdim1 : finrank ℝ ℝ = 1 := finrank_self ℝ
  have hdim2 : finrank ℝ (WithLp 2 (ℝ × ℝ)) - 1 = 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, finrank_prod, finrank_self]
  have hΓ_sub : Γ ⊆ frontier (openPolyhedron ν c) := iUnion₂_subset fun i _ x hx ↦ hx.1
  have hΓ_meas : MeasurableSet Γ :=
    Finset.measurableSet_biUnion S fun i _ ↦ measurableSet_polyhedronFacet ν c i
  have hw_tr : w12BoundaryTrace hΩ hbdd Γ wφ =ᵐ[(μHE[1] : Measure _).restrict Γ] ψ := by
    simpa [hdim1] using w12BoundaryTrace_ae_eq_of_continuousOn hΩ hbdd hΓ_sub hΓ_meas
      hψ.continuousOn hw_val
  have hae : (∫ x in Γ, starRingEnd ℂ (w12BoundaryTrace hΩ hbdd Γ wφ x) ∂μHE[1]) =
      ∫ x in Γ, starRingEnd ℂ (ψ x) ∂μHE[1] := by
    refine integral_congr_ae ?_
    filter_upwards [hw_tr] with x h2; rw [h2]
  rw [hae]
  have hsum := setIntegral_biUnion_polyhedronFacet hν hdist c hbdd S
    (Complex.continuous_conj.comp hψ)
  rwa [hdim2] at hsum

private lemma strongHelmholtzHorn_testPair_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : ι → WithLp 2 (ℝ × ℝ)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ) (hbdd : IsBounded (openPolyhedron ν c))
    {L : ℝ≥0} (hΩ : (openPolyhedronOpens ν c : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (Io Ii In : Finset ι) (hIoIi : Disjoint Io Ii) (hIoIn : Disjoint Io In)
    (hIiIn : Disjoint Ii In) (huniv : Io ∪ Ii ∪ In = Finset.univ)
    (k R A : ℝ) {u ψ : WithLp 2 (ℝ × ℝ) → ℂ} (hu : ContDiff ℝ 2 u) (hψ : ContDiff ℝ 1 ψ)
    (hpde : ∀ x ∈ openPolyhedron ν c, Helmholtz.complexLaplacian u x + (k ^ 2 : ℂ) * u x = 0)
    (hbc_o : ∀ i ∈ Io, ∀ x ∈ polyhedronFacet ν c i,
      (Complex.I * (k : ℂ) + ((1 / (2 * R) : ℝ) : ℂ)) * u x +
        Helmholtz.complexNormalDeriv (ν i) u x = 0)
    (hbc_i : ∀ i ∈ Ii, ∀ x ∈ polyhedronFacet ν c i,
      Complex.I * (k : ℂ) * u x + Helmholtz.complexNormalDeriv (ν i) u x =
        2 * Complex.I * (k : ℂ) * (A : ℂ))
    (hbc_n : ∀ i ∈ In, ∀ x ∈ polyhedronFacet ν c i,
      Helmholtz.complexNormalDeriv (ν i) u x = 0)
    (uW wφ : W12Complex volume (openPolyhedronOpens ν c))
    (hu_val : W12Complex.value uW =ᵐ[volume.restrict (openPolyhedronOpens ν c : Set _)] u)
    (hu_gre : W12Complex.gradRe uW =ᵐ[volume.restrict (openPolyhedronOpens ν c : Set _)]
      ∇ (fun x ↦ (u x).re))
    (hu_gim : W12Complex.gradIm uW =ᵐ[volume.restrict (openPolyhedronOpens ν c : Set _)]
      ∇ (fun x ↦ (u x).im))
    (hw_val : W12Complex.value wφ =ᵐ[volume.restrict (openPolyhedronOpens ν c : Set _)] ψ)
    (hw_re : W12Complex.gradRe wφ =ᵐ[volume.restrict (openPolyhedronOpens ν c : Set _)]
      ∇ (fun x ↦ (ψ x).re))
    (hw_im : W12Complex.gradIm wφ =ᵐ[volume.restrict (openPolyhedronOpens ν c : Set _)]
      ∇ (fun x ↦ (ψ x).im)) :
    let Γo : Set (WithLp 2 (ℝ × ℝ)) := ⋃ i ∈ Io, polyhedronFacet ν c i
    let Γi : Set (WithLp 2 (ℝ × ℝ)) := ⋃ i ∈ Ii, polyhedronFacet ν c i
    acousticHornHelmholtzForm hΩ hbdd Γo Γi k R uW wφ =
      acousticHornLoadForm hΩ hbdd Γi k A wφ := by
  intro Γo Γi
  have hdim2 : finrank ℝ (WithLp 2 (ℝ × ℝ)) - 1 = 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, finrank_prod, finrank_self]
  have hΓo_sub : Γo ⊆ frontier (openPolyhedron ν c) := iUnion₂_subset fun i _ x hx ↦ hx.1
  have hΓi_sub : Γi ⊆ frontier (openPolyhedron ν c) := iUnion₂_subset fun i _ x hx ↦ hx.1
  have hΓo_meas : MeasurableSet Γo :=
    Finset.measurableSet_biUnion Io fun i _ ↦ measurableSet_polyhedronFacet ν c i
  have hΓi_meas : MeasurableSet Γi :=
    Finset.measurableSet_biUnion Ii fun i _ ↦ measurableSet_polyhedronFacet ν c i
  have hbulk_eq := integral_helmholtz_sub_eq_of_ae (Ω := openPolyhedronOpens ν c) k uW wφ
    hu_val hw_val hu_gre hu_gim hw_re hw_im
    (fun x hx ↦ hpde x (coe_openPolyhedronOpens ν c ▸ hx))
  have ho_eq := setIntegral_bdry_trace_mul_eq hν hdist c hbdd hΩ Io uW wφ
    hu.continuous hψ.continuous hu_val hw_val
  have hi_eq := setIntegral_bdry_trace_mul_eq hν hdist c hbdd hΩ Ii uW wφ
    hu.continuous hψ.continuous hu_val hw_val
  have hload_eq := setIntegral_bdry_trace_conj_eq hν hdist c hbdd hΩ Ii wφ hψ.continuous hw_val
  have hgreen := Helmholtz.setIntegral_openPolyhedron_complex_green_first hν hdist c hbdd hu hψ
  rw [hdim2, ← coe_openPolyhedronOpens] at hgreen
  have hbdry := sum_polyhedronFacet_complexNormalDeriv_eq hν c hbdd Io Ii In hIoIi hIoIn hIiIn
    huniv k R A hu.continuous hψ.continuous hbc_o hbc_i hbc_n
  rw [acousticHornHelmholtzForm_apply hΩ hbdd hΓo_sub hΓo_meas hΓi_sub hΓi_meas,
    acousticHornLoadForm_apply hΩ hbdd hΓi_sub hΓi_meas,
    ho_eq, hi_eq, hload_eq]
  conv_lhs => arg 1; arg 1; rw [hbulk_eq, hgreen, hbdry]
  ring

private lemma strongHelmholtzHorn_testPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : ι → WithLp 2 (ℝ × ℝ)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ) (hbdd : IsBounded (openPolyhedron ν c))
    {L : ℝ≥0} (hΩ : (openPolyhedronOpens ν c : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (Io Ii In : Finset ι) (hIoIi : Disjoint Io Ii) (hIoIn : Disjoint Io In)
    (hIiIn : Disjoint Ii In) (huniv : Io ∪ Ii ∪ In = Finset.univ)
    (k R A : ℝ) {u : WithLp 2 (ℝ × ℝ) → ℂ} (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x ∈ openPolyhedron ν c, Helmholtz.complexLaplacian u x + (k ^ 2 : ℂ) * u x = 0)
    (hbc_o : ∀ i ∈ Io, ∀ x ∈ polyhedronFacet ν c i,
      (Complex.I * (k : ℂ) + ((1 / (2 * R) : ℝ) : ℂ)) * u x +
        Helmholtz.complexNormalDeriv (ν i) u x = 0)
    (hbc_i : ∀ i ∈ Ii, ∀ x ∈ polyhedronFacet ν c i,
      Complex.I * (k : ℂ) * u x + Helmholtz.complexNormalDeriv (ν i) u x =
        2 * Complex.I * (k : ℂ) * (A : ℂ))
    (hbc_n : ∀ i ∈ In, ∀ x ∈ polyhedronFacet ν c i,
      Helmholtz.complexNormalDeriv (ν i) u x = 0)
    (p : 𝓓((⊤ : Opens (WithLp 2 (ℝ × ℝ))), ℝ) × 𝓓((⊤ : Opens (WithLp 2 (ℝ × ℝ))), ℝ)) :
    let Γo : Set (WithLp 2 (ℝ × ℝ)) := ⋃ i ∈ Io, polyhedronFacet ν c i
    let Γi : Set (WithLp 2 (ℝ × ℝ)) := ⋃ i ∈ Ii, polyhedronFacet ν c i
    let wφ := W12Complex.mk
      (W1p.restrictL (le_top : openPolyhedronOpens ν c ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 p.1))
      (W1p.restrictL (le_top : openPolyhedronOpens ν c ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 p.2))
    acousticHornHelmholtzForm hΩ hbdd Γo Γi k R
        (W12Complex.ofContDiff hbdd (hu.of_le one_le_two)) wφ =
      acousticHornLoadForm hΩ hbdd Γi k A wφ := by
  intro Γo Γi wφ
  have hψ : ContDiff ℝ 1 (fun x ↦ (p.1 x : ℂ) + Complex.I * (p.2 x : ℂ)) :=
    ((Complex.ofRealCLM.contDiff.comp p.1.contDiff).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp p.2.contDiff))).of_le (by simp)
  obtain ⟨hw_val, hw_re, hw_im⟩ := testFunctionPair_w12_ae c p wφ rfl
  exact strongHelmholtzHorn_testPair_aux hν hdist c hbdd hΩ Io Ii In hIoIi hIoIn hIiIn huniv
    k R A hu hψ hpde hbc_o hbc_i hbc_n (W12Complex.ofContDiff hbdd (hu.of_le one_le_two)) wφ
    (W12Complex.value_ofContDiff_ae hbdd (hu.of_le one_le_two))
    (W12Complex.gradRe_ofContDiff_ae hbdd (hu.of_le one_le_two))
    (W12Complex.gradIm_ofContDiff_ae hbdd (hu.of_le one_le_two)) hw_val hw_re hw_im

/-- **Strong-to-weak equivalence for the acoustic horn Helmholtz BVP (Eq. (15) → Eqs. (16)–(18))**:
on any bounded open convex polyhedron in $\mathbb{R}^2$ whose facets are partitioned into outlet
($I_o$), inlet ($I_i$), and sound-hard/symmetry Neumann ($I_n$) subsets, any $C^2$ solution $u$ of
the strong Helmholtz boundary value problem satisfies
$a(u, v; \boldsymbol{\mu}) = f(v; \boldsymbol{\mu})$ for all $v \in W^{1,2}(\Omega; \mathbb{C})$. -/
theorem strongHelmholtzHorn_implies_weakForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : ι → WithLp 2 (ℝ × ℝ)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ) (hbdd : IsBounded (openPolyhedron ν c))
    {L : ℝ≥0} (hΩ : (openPolyhedronOpens ν c : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (Io Ii In : Finset ι) (hIoIi : Disjoint Io Ii) (hIoIn : Disjoint Io In)
    (hIiIn : Disjoint Ii In) (huniv : Io ∪ Ii ∪ In = Finset.univ)
    (k R A : ℝ) {u : WithLp 2 (ℝ × ℝ) → ℂ} (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x ∈ openPolyhedron ν c, Helmholtz.complexLaplacian u x + (k ^ 2 : ℂ) * u x = 0)
    (hbc_o : ∀ i ∈ Io, ∀ x ∈ polyhedronFacet ν c i,
      (Complex.I * (k : ℂ) + ((1 / (2 * R) : ℝ) : ℂ)) * u x +
        Helmholtz.complexNormalDeriv (ν i) u x = 0)
    (hbc_i : ∀ i ∈ Ii, ∀ x ∈ polyhedronFacet ν c i,
      Complex.I * (k : ℂ) * u x + Helmholtz.complexNormalDeriv (ν i) u x =
        2 * Complex.I * (k : ℂ) * (A : ℂ))
    (hbc_n : ∀ i ∈ In, ∀ x ∈ polyhedronFacet ν c i,
      Helmholtz.complexNormalDeriv (ν i) u x = 0)
    (v : W12Complex volume (openPolyhedronOpens ν c)) :
    let Γo : Set (WithLp 2 (ℝ × ℝ)) := ⋃ i ∈ Io, polyhedronFacet ν c i
    let Γi : Set (WithLp 2 (ℝ × ℝ)) := ⋃ i ∈ Ii, polyhedronFacet ν c i
    acousticHornHelmholtzForm hΩ hbdd Γo Γi k R
        (W12Complex.ofContDiff hbdd (hu.of_le one_le_two)) v =
      acousticHornLoadForm hΩ hbdd Γi k A v := by
  intro Γo Γi
  let uW := W12Complex.ofContDiff hbdd (hu.of_le one_le_two)
  exact congrFun
    ((dense_range_ofTestFunction_pair hbdd).equalizer
      (acousticHornHelmholtzForm hΩ hbdd Γo Γi k R uW).continuous
      (acousticHornLoadForm hΩ hbdd Γi k A).continuous
      (funext fun p ↦ strongHelmholtzHorn_testPair hν hdist c hbdd hΩ Io Ii In hIoIi hIoIn hIiIn
        huniv k R A hu hpde hbc_o hbc_i hbc_n p)) v

end PolyhedralStrongToWeak

/-! ### Section 5: Canonical Trace-Based Index of Reflection Intensity (IRI) -/

section ReflectionIntensity

/-- Canonical constant function `c : ℂ` in `W12Complex volume Ω` on any bounded open set `Ω`. -/
noncomputable def constW12Complex {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} (hb : Bornology.IsBounded (Ω : Set F)) (c : ℂ) :
    W12Complex volume Ω :=
  let uRe := (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := Ω) (p := 2) isOpen_univ (contDiff_const (c := c.re)).contDiffOn
    hb.isCompact_closure subset_closure (subset_univ _)).choose
  let uIm := (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := Ω) (p := 2) isOpen_univ (contDiff_const (c := c.im)).contDiffOn
    hb.isCompact_closure subset_closure (subset_univ _)).choose
  W12Complex.mk uRe uIm

/-- The underlying `L²(Ω; ℂ)` function of `constW12Complex hb c` is a.e. equal to `c`. -/
theorem value_constW12Complex_ae {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} (hb : Bornology.IsBounded (Ω : Set F)) (c : ℂ) :
    W12Complex.value (constW12Complex hb c) =ᵐ[volume.restrict (Ω : Set F)] fun _ ↦ c := by
  have hre := (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := Ω) (p := 2) isOpen_univ (contDiff_const (c := c.re)).contDiffOn
    hb.isCompact_closure subset_closure (subset_univ _)).choose_spec.1
  have him := (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := Ω) (p := 2) isOpen_univ (contDiff_const (c := c.im)).contDiffOn
    hb.isCompact_closure subset_closure (subset_univ _)).choose_spec.1
  filter_upwards [W12Complex.value_apply_ae (constW12Complex hb c), hre, him] with x hx hr hi
  rw [hx, constW12Complex, W12Complex.re_mk, W12Complex.im_mk, hr, hi, mul_comm]
  exact Complex.re_add_im c

/-- Canonical trace-based index of reflection intensity (IRI) functional (`main.tex`, line 533):
$J(p) = \left| \frac{1}{|\Gamma_i|} \int_{\Gamma_i} p \, d\Gamma - 1 \right|$
evaluated via the Sobolev boundary trace `w12BoundaryTrace hΩ hb Γi p` on
$W^{1,2}(\Omega; \mathbb{C})$. -/
noncomputable def reflectionIntensityIndex
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    (Γi : Set (WithLp 2 (ℝ × ℝ))) (p : W12Complex volume Ω) : ℝ :=
  ‖(1 / (μHE[1] Γi).toReal : ℂ) *
    (∫ x in Γi, w12BoundaryTrace hΩ hb Γi p x ∂μHE[1]) - 1‖

theorem reflectionIntensityIndex_def
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    (Γi : Set (WithLp 2 (ℝ × ℝ))) (p : W12Complex volume Ω) :
    reflectionIntensityIndex hΩ hb Γi p =
      ‖(1 / (μHE[1] Γi).toReal : ℂ) *
        (∫ x in Γi, w12BoundaryTrace hΩ hb Γi p x ∂μHE[1]) - 1‖ := by rfl

/-- Nonnegativity of `reflectionIntensityIndex`. -/
theorem reflectionIntensityIndex_nonneg
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    (Γi : Set (WithLp 2 (ℝ × ℝ))) (p : W12Complex volume Ω) :
    0 ≤ reflectionIntensityIndex hΩ hb Γi p :=
  norm_nonneg _

/-- Zero reflection (`J(p) = 0`) whenever $p \in W^{1,2}(\Omega; \mathbb{C})$ equals `1` a.e.
on $\Omega$ and $0 < |\Gamma_i| < \infty$. -/
theorem reflectionIntensityIndex_eq_zero_of_value_ae_eq_one
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    {Γi : Set (WithLp 2 (ℝ × ℝ))}
    (hΓi : Γi ⊆ frontier (Ω : Set (WithLp 2 (ℝ × ℝ)))) (hΓim : MeasurableSet Γi)
    (hΓi_pos : 0 < (μHE[1] Γi).toReal)
    {p : W12Complex volume Ω}
    (hp : W12Complex.value p =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × ℝ)))] fun _ ↦ (1 : ℂ)) :
    reflectionIntensityIndex hΩ hb Γi p = 0 := by
  have hdim : finrank ℝ ℝ = 1 := finrank_self ℝ
  have htr : w12BoundaryTrace hΩ hb Γi p =ᵐ[(μHE[1] : Measure _).restrict Γi]
      fun _ ↦ (1 : ℂ) := by
    simpa [hdim] using w12BoundaryTrace_ae_eq_of_continuousOn hΩ hb hΓi hΓim
      continuous_const.continuousOn hp
  have hint : ∫ x in Γi, w12BoundaryTrace hΩ hb Γi p x ∂μHE[1] =
      ((μHE[1] Γi).toReal : ℂ) := by
    rw [integral_congr_ae htr, setIntegral_const, Complex.real_smul, mul_one,
      Measure.real_def]
  rw [reflectionIntensityIndex_def, hint,
    one_div_mul_cancel (Complex.ofReal_ne_zero.mpr hΓi_pos.ne'),
    sub_self, norm_zero]

/-- Zero reflection (`J(1) = 0`) for the unit constant pressure field $p = 1$ in
$W^{1,2}(\Omega; \mathbb{C})$. -/
theorem reflectionIntensityIndex_const_one
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    {Γi : Set (WithLp 2 (ℝ × ℝ))}
    (hΓi : Γi ⊆ frontier (Ω : Set (WithLp 2 (ℝ × ℝ)))) (hΓim : MeasurableSet Γi)
    (hΓi_pos : 0 < (μHE[1] Γi).toReal) :
    reflectionIntensityIndex hΩ hb Γi (constW12Complex hb 1) = 0 :=
  reflectionIntensityIndex_eq_zero_of_value_ae_eq_one hΩ hb hΓi hΓim hΓi_pos
    (value_constW12Complex_ae hb 1)

private lemma norm_integral_le_sqrt_real_mul_norm_Lp {α : Type*} [MeasurableSpace α]
    (σ : Measure α) [IsFiniteMeasure σ] (f : Lp ℂ 2 σ) :
    ‖∫ x, f x ∂σ‖ ≤ Real.sqrt (σ.real Set.univ) * ‖f‖ := by
  let oneLp : Lp ℂ 2 σ := (memLp_const (1 : ℂ)).toLp (fun _ ↦ (1 : ℂ))
  have hinner_eq : ⟪oneLp, f⟫_ℂ = ∫ x, f x ∂σ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℂ)).coeFn_toLp] with x hx
    change ⟪oneLp x, f x⟫_ℂ = f x
    rw [hx, RCLike.inner_apply, map_one, mul_one]
  have hone_norm_sq : ‖oneLp‖ ^ 2 = σ.real Set.univ := by
    rw [← Lp.integral_norm_sq_eq_norm_sq oneLp]
    have hae_sq : (fun x ↦ ‖oneLp x‖ ^ 2) =ᵐ[σ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [(memLp_const (1 : ℂ)).coeFn_toLp] with x hx
      rw [hx, norm_one, one_pow]
    rw [integral_congr_ae hae_sq, integral_const, smul_eq_mul, mul_one]
  have hone_norm : ‖oneLp‖ = Real.sqrt (σ.real Set.univ) := by
    rw [← hone_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [← hinner_eq, ← hone_norm]
  exact norm_inner_le_norm oneLp f

private lemma sub_setIntegral_trace_eq {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    {σΓ : Measure (WithLp 2 (ℝ × ℝ))} [IsFiniteMeasure σΓ]
    {Γi : Set (WithLp 2 (ℝ × ℝ))}
    (hmeas : σΓ = (μHE[1] : Measure (WithLp 2 (ℝ × ℝ))).restrict Γi)
    (T : W12Complex volume Ω →L[ℂ] Lp ℂ 2 σΓ) (p₁ p₂ : W12Complex volume Ω) :
    (∫ x in Γi, T p₁ x ∂μHE[1]) - (∫ x in Γi, T p₂ x ∂μHE[1]) =
      ∫ x, T (p₁ - p₂) x ∂σΓ := by
  have hint₁ : IntegrableOn (T p₁) Γi μHE[1] := by
    rw [IntegrableOn, ← hmeas]
    exact (Lp.memLp (T p₁)).integrable one_le_two
  have hint₂ : IntegrableOn (T p₂) Γi μHE[1] := by
    rw [IntegrableOn, ← hmeas]
    exact (Lp.memLp (T p₂)).integrable one_le_two
  rw [← integral_sub hint₁ hint₂, ← hmeas]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (T p₁) (T p₂)] with x hx
  rw [map_sub, hx, Pi.sub_apply]

private lemma abs_iri_diff_le_of_trace {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    {σΓ : Measure (WithLp 2 (ℝ × ℝ))} [IsFiniteMeasure σΓ]
    {Γi : Set (WithLp 2 (ℝ × ℝ))}
    (hmeas : σΓ = (μHE[1] : Measure (WithLp 2 (ℝ × ℝ))).restrict Γi)
    (hΓi_pos : 0 < (μHE[1] Γi).toReal)
    (T : W12Complex volume Ω →L[ℂ] Lp ℂ 2 σΓ) (p₁ p₂ : W12Complex volume Ω) :
    |‖(1 / (μHE[1] Γi).toReal : ℂ) * (∫ x in Γi, T p₁ x ∂μHE[1]) - 1‖ -
        ‖(1 / (μHE[1] Γi).toReal : ℂ) * (∫ x in Γi, T p₂ x ∂μHE[1]) - 1‖| ≤
      (‖T‖ / Real.sqrt (μHE[1] Γi).toReal) * ‖p₁ - p₂‖ := by
  have hdiff_int := sub_setIntegral_trace_eq hmeas T p₁ p₂
  have hreal_univ : σΓ.real Set.univ = (μHE[1] Γi).toReal := by
    rw [Measure.real_def, hmeas, Measure.restrict_apply_univ]
  have hcs : ‖∫ x, T (p₁ - p₂) x ∂σΓ‖ ≤
      Real.sqrt (μHE[1] Γi).toReal * ‖T (p₁ - p₂)‖ := by
    simpa only [hreal_univ] using norm_integral_le_sqrt_real_mul_norm_Lp σΓ (T (p₁ - p₂))
  have h1 : ‖(1 : ℂ) / ((μHE[1] Γi).toReal : ℂ)‖ = 1 / (μHE[1] Γi).toReal := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hΓi_pos.le]
  calc |‖(1 / (μHE[1] Γi).toReal : ℂ) * (∫ x in Γi, T p₁ x ∂μHE[1]) - 1‖ -
          ‖(1 / (μHE[1] Γi).toReal : ℂ) * (∫ x in Γi, T p₂ x ∂μHE[1]) - 1‖|
      ≤ ‖(1 / (μHE[1] Γi).toReal : ℂ) *
          ((∫ x in Γi, T p₁ x ∂μHE[1]) - (∫ x in Γi, T p₂ x ∂μHE[1]))‖ := by
        refine (abs_norm_sub_norm_le _ _).trans_eq ?_; congr 1; ring
    _ = (1 / (μHE[1] Γi).toReal) * ‖∫ x, T (p₁ - p₂) x ∂σΓ‖ := by
        rw [hdiff_int, norm_mul, h1]
    _ ≤ (1 / (μHE[1] Γi).toReal) *
          (Real.sqrt (μHE[1] Γi).toReal * (‖T‖ * ‖p₁ - p₂‖)) := by
        gcongr; exact hcs.trans (mul_le_mul_of_nonneg_left (T.le_opNorm _) (Real.sqrt_nonneg _))
    _ = (‖T‖ / Real.sqrt (μHE[1] Γi).toReal) * ‖p₁ - p₂‖ := by
        have hsq_ne : Real.sqrt (μHE[1] Γi).toReal ≠ 0 := (Real.sqrt_pos.mpr hΓi_pos).ne'
        field_simp; rw [Real.sq_sqrt hΓi_pos.le]

/-- **$H^1(\Omega)$-Lipschitz continuity bound for `reflectionIntensityIndex`**:
$|J(p_1) - J(p_2)| \le \frac{\|T_{\Gamma_i}\|}{\sqrt{|\Gamma_i|}} \|p_1 - p_2\|_{W^{1,2}(\Omega)}$
proved via Cauchy–Schwarz on $L^2(\Gamma_i)$ and boundedness of the Sobolev trace operator. -/
theorem abs_reflectionIntensityIndex_sub_le
    {L : ℝ≥0} {Ω : Opens (WithLp 2 (ℝ × ℝ))}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × ℝ))))
    {Γi : Set (WithLp 2 (ℝ × ℝ))}
    (hΓi : Γi ⊆ frontier (Ω : Set (WithLp 2 (ℝ × ℝ)))) (hΓim : MeasurableSet Γi)
    (hΓi_pos : 0 < (μHE[1] Γi).toReal)
    (p₁ p₂ : W12Complex volume Ω) :
    |reflectionIntensityIndex hΩ hb Γi p₁ - reflectionIntensityIndex hΩ hb Γi p₂| ≤
      (‖w12BoundaryTrace hΩ hb Γi‖ / Real.sqrt (μHE[1] Γi).toReal) * ‖p₁ - p₂‖ := by
  have hdim : finrank ℝ ℝ = 1 := finrank_self ℝ
  have hmeas :
      ((μHE[finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × ℝ))))).restrict Γi =
      (μHE[1] : Measure (WithLp 2 (ℝ × ℝ))).restrict Γi := by
    rw [hdim, Measure.restrict_restrict hΓim, inter_eq_left.mpr hΓi]
  have hfin := isFiniteMeasure_boundaryRestrict hΩ hb Γi
  simpa only [reflectionIntensityIndex_def] using
    abs_iri_diff_le_of_trace hmeas hΓi_pos (w12BoundaryTrace hΩ hb Γi) p₁ p₂

end ReflectionIntensity

/-! ### Concrete Non-Vacuity Witness on the Open Unit Square Waveguide `(0, 1)²` -/

section UnitSquareWitness

/-- Outward unit normals of the open unit square `(0, 1)² ⊂ WithLp 2 (ℝ × ℝ)`. -/
@[expose] def unitSquareNormal : Fin 2 ⊕ Fin 2 → WithLp 2 (ℝ × ℝ)
  | Sum.inl 0 => WithLp.toLp 2 (1, 0)
  | Sum.inl 1 => WithLp.toLp 2 (0, 1)
  | Sum.inr 0 => WithLp.toLp 2 (-1, 0)
  | Sum.inr 1 => WithLp.toLp 2 (0, -1)

/-- Half-space thresholds of the open unit square `(0, 1)² ⊂ WithLp 2 (ℝ × ℝ)`. -/
@[expose] def unitSquareThreshold : Fin 2 ⊕ Fin 2 → ℝ
  | Sum.inl _ => 1
  | Sum.inr _ => 0

private def euclideanTwoEquivProdLp : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) where
  toFun y := WithLp.toLp 2 (y 0, y 1)
  invFun x := WithLp.toLp 2 ![x.fst, x.snd]
  left_inv y := by ext i; fin_cases i <;> rfl
  right_inv x := by apply (WithLp.equiv 2 (ℝ × ℝ)).injective; apply Prod.ext <;> rfl
  map_add' y₁ y₂ := by apply (WithLp.equiv 2 (ℝ × ℝ)).injective; apply Prod.ext <;> rfl
  map_smul' r y := by apply (WithLp.equiv 2 (ℝ × ℝ)).injective; apply Prod.ext <;> rfl
  norm_map' y := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg y)]
    congr 1
    change ‖WithLp.toLp 2 (y 0, y 1)‖ ^ 2 = ‖y‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma euclideanTwoEquivProdLp_unitCubeNormal (i : Fin 2 ⊕ Fin 2) :
    euclideanTwoEquivProdLp (unitCubeNormal 2 i) = unitSquareNormal i := by
  have hinl (k : Fin 2) : unitCubeNormal 2 (Sum.inl k) = EuclideanSpace.single k 1 := rfl
  have hinr (k : Fin 2) : unitCubeNormal 2 (Sum.inr k) = -EuclideanSpace.single k 1 := rfl
  apply (WithLp.equiv 2 (ℝ × ℝ)).injective
  apply Prod.ext <;> rcases i with k | k <;> fin_cases k <;>
    simp [euclideanTwoEquivProdLp, unitSquareNormal, hinl, hinr]

private lemma unitSquareThreshold_eq (i : Fin 2 ⊕ Fin 2) :
    unitSquareThreshold i = unitCubeThreshold 2 i := by
  rcases i with k | k <;> rfl

private lemma norm_unitSquareNormal (i : Fin 2 ⊕ Fin 2) : ‖unitSquareNormal i‖ = 1 := by
  rw [← euclideanTwoEquivProdLp_unitCubeNormal, euclideanTwoEquivProdLp.norm_map,
    norm_unitCubeNormal]

private lemma pairwise_ne_unitSquareNormal :
    Pairwise fun i j ↦ unitSquareNormal i ≠ unitSquareNormal j := by
  intro i j hij h
  apply pairwise_ne_unitCubeNormal 2 hij
  apply euclideanTwoEquivProdLp.injective
  simpa only [euclideanTwoEquivProdLp_unitCubeNormal] using h

private lemma openPolyhedron_unitSquare_eq :
    openPolyhedron unitSquareNormal unitSquareThreshold =
      euclideanTwoEquivProdLp '' openPolyhedron (unitCubeNormal 2) (unitCubeThreshold 2) := by
  ext x
  constructor
  · intro hx
    refine ⟨euclideanTwoEquivProdLp.symm x, fun i ↦ ?_, euclideanTwoEquivProdLp.apply_symm_apply x⟩
    have hxi := hx i
    rw [← euclideanTwoEquivProdLp_unitCubeNormal, unitSquareThreshold_eq] at hxi
    rwa [← euclideanTwoEquivProdLp.inner_map_map (euclideanTwoEquivProdLp.symm x)
      (unitCubeNormal 2 i), euclideanTwoEquivProdLp.apply_symm_apply]
  · rintro ⟨y, hy, rfl⟩ i
    rw [← euclideanTwoEquivProdLp_unitCubeNormal, euclideanTwoEquivProdLp.inner_map_map,
      unitSquareThreshold_eq]
    exact hy i

private lemma polyhedronFacet_unitSquare_eq (i : Fin 2 ⊕ Fin 2) :
    polyhedronFacet unitSquareNormal unitSquareThreshold i =
      euclideanTwoEquivProdLp '' polyhedronFacet (unitCubeNormal 2) (unitCubeThreshold 2) i := by
  have hfr : frontier (openPolyhedron unitSquareNormal unitSquareThreshold) =
      euclideanTwoEquivProdLp ''
        frontier (openPolyhedron (unitCubeNormal 2) (unitCubeThreshold 2)) := by
    rw [openPolyhedron_unitSquare_eq]
    exact (euclideanTwoEquivProdLp.toHomeomorph.image_frontier _).symm
  ext x
  constructor
  · rintro ⟨hxfr, hxeq⟩
    rw [hfr] at hxfr
    obtain ⟨y, hyfr, rfl⟩ := hxfr
    refine ⟨y, ⟨hyfr, ?_⟩, rfl⟩
    rw [mem_polyhedronHyperplane_iff] at hxeq ⊢
    rwa [← euclideanTwoEquivProdLp_unitCubeNormal, euclideanTwoEquivProdLp.inner_map_map,
      unitSquareThreshold_eq] at hxeq
  · rintro ⟨y, ⟨hyfr, hyeq⟩, rfl⟩
    refine ⟨hfr ▸ mem_image_of_mem _ hyfr, ?_⟩
    rw [mem_polyhedronHyperplane_iff] at hyeq ⊢
    rwa [← euclideanTwoEquivProdLp_unitCubeNormal, euclideanTwoEquivProdLp.inner_map_map,
      unitSquareThreshold_eq]

private lemma unitSquare_norm_sq_o_i_helper
    {L : ℝ≥0} {hΩ : (openPolyhedronOpens unitSquareNormal unitSquareThreshold :
      Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L}
    {hbdd : IsBounded (openPolyhedron unitSquareNormal unitSquareThreshold)}
    {Γ : Set (WithLp 2 (ℝ × ℝ))}
    (hΓ_sub : Γ ⊆ frontier (openPolyhedron unitSquareNormal unitSquareThreshold))
    (hΓ_meas : MeasurableSet Γ) (hΓ_len : μHE[1] Γ = 1)
    {pW : W12Complex volume (openPolyhedronOpens unitSquareNormal unitSquareThreshold)}
    {p : WithLp 2 (ℝ × ℝ) → ℂ}
    (hp_tr : w12BoundaryTrace hΩ hbdd Γ pW =ᵐ[(μHE[1] : Measure _).restrict Γ] p)
    (hnorm : ∀ x, ‖p x‖ = 1) :
    ‖w12BoundaryTrace hΩ hbdd Γ pW‖ ^ 2 = 1 := by
  have hdim1 : finrank ℝ ℝ = 1 := finrank_self ℝ
  let μΓ : Measure (WithLp 2 (ℝ × ℝ)) :=
    ((μHE[finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
      (frontier (openPolyhedronOpens unitSquareNormal unitSquareThreshold :
        Set (WithLp 2 (ℝ × ℝ))))).restrict Γ
  have hmeas : μΓ = (μHE[1] : Measure (WithLp 2 (ℝ × ℝ))).restrict Γ := by
    dsimp only [μΓ]
    rw [coe_openPolyhedronOpens, hdim1, Measure.restrict_restrict hΓ_meas,
      inter_eq_left.mpr hΓ_sub]
  have huniv : ((μHE[1] : Measure (WithLp 2 (ℝ × ℝ))).restrict Γ).real Set.univ = 1 := by
    rw [Measure.real_def, Measure.restrict_apply_univ, hΓ_len, ENNReal.toReal_one]
  let g := w12BoundaryTrace hΩ hbdd Γ pW
  change ‖g‖ ^ 2 = 1
  rw [← Lp.integral_norm_sq_eq_norm_sq g]
  have hp' : ⇑g =ᵐ[μΓ] p := by rw [hmeas]; exact hp_tr
  have hae : (fun x ↦ ‖g x‖ ^ 2) =ᵐ[μΓ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hp'] with x hx; rw [hx, hnorm x, one_pow]
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, hmeas, huniv]

private lemma euclideanHausdorffMeasure_polyhedronFacet_unitSquare (i : Fin 2 ⊕ Fin 2) :
    μHE[1] (polyhedronFacet unitSquareNormal unitSquareThreshold i) = 1 := by
  rw [polyhedronFacet_unitSquare_eq,
    euclideanTwoEquivProdLp.isometry.euclideanHausdorffMeasure_image,
    euclideanHausdorffMeasure_polyhedronFacet_unitCube (n := 1) i]

/-- **Concrete non-vacuity witness on the open unit square waveguide `(0, 1)²`**:
exhibits a bounded Lipschitz polyhedral domain `Ω = (0, 1)² ⊂ WithLp 2 (ℝ × ℝ)` with boundary
facets `Γo` and `Γi`, physical frequency $f = 100 \in \mathcal{D}_1$ ($k = 200\pi/340 > 0$,
$R = 1$, $A = 1$), and a right-propagating plane wave $p(\mathbf{x}) = e^{-i k x_0}$ (with
Sobolev lift `pW`) solving the Helmholtz PDE, the time-harmonic wave equation, and the incoming
Robin BC on $\Gamma_i$, with strictly positive radiation dissipation `0 < (a pW pW).im`, nonzero
load functional `f pW ≠ 0`, and zero reflection intensity `J(pW) = 0`. -/
theorem exists_nontrivial_acousticHorn_witness :
    ∃ (L : ℝ≥0)
      (hΩ : (openPolyhedronOpens unitSquareNormal unitSquareThreshold :
        Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
      (hbdd : IsBounded (openPolyhedron unitSquareNormal unitSquareThreshold))
      (Γo Γi : Set (WithLp 2 (ℝ × ℝ)))
      (f : ℝ) (p : WithLp 2 (ℝ × ℝ) → ℂ)
      (pW : W12Complex volume (openPolyhedronOpens unitSquareNormal unitSquareThreshold)),
      f ∈ hornOneParamDomain ∧
      0 < hornWaveNumber f hornSoundSpeed ∧
      (∀ x, Helmholtz.complexLaplacian p x +
        (hornWaveNumber f hornSoundSpeed ^ 2 : ℂ) * p x = 0) ∧
      (∀ x t, (1 / hornSoundSpeed ^ 2) *
        deriv (deriv (fun s ↦ realAcousticPressure p (hornAngularFreq f) x s)) t -
        Δ (fun y ↦ realAcousticPressure p (hornAngularFreq f) y t) x = 0) ∧
      (∀ x ∈ Γi, Complex.I * (hornWaveNumber f hornSoundSpeed : ℂ) * p x +
        Helmholtz.complexNormalDeriv (unitSquareNormal (Sum.inr 0)) p x =
        2 * Complex.I * (hornWaveNumber f hornSoundSpeed : ℂ) * (hornInletAmplitude : ℂ)) ∧
      0 < (acousticHornHelmholtzForm hΩ hbdd Γo Γi
        (hornWaveNumber f hornSoundSpeed) hornFarFieldRadius pW pW).im ∧
      acousticHornLoadForm hΩ hbdd Γi
        (hornWaveNumber f hornSoundSpeed) hornInletAmplitude pW ≠ 0 ∧
      reflectionIntensityIndex hΩ hbdd Γi pW = 0 := by
  have hbdd : IsBounded (openPolyhedron unitSquareNormal unitSquareThreshold) := by
    rw [openPolyhedron_unitSquare_eq]
    exact euclideanTwoEquivProdLp.lipschitzWith.isBounded_image
      (nonempty_and_isBounded_openPolyhedron_unitCube 2).2
  obtain ⟨L, hΩ⟩ := exists_isLipschitzDomainWith_openPolyhedron hbdd
  let Γo : Set (WithLp 2 (ℝ × ℝ)) :=
    polyhedronFacet unitSquareNormal unitSquareThreshold (Sum.inl 0)
  let Γi : Set (WithLp 2 (ℝ × ℝ)) :=
    polyhedronFacet unitSquareNormal unitSquareThreshold (Sum.inr 0)
  let f : ℝ := 100
  let k : ℝ := hornWaveNumber f hornSoundSpeed
  let ξ : WithLp 2 (ℝ × ℝ) := k • unitSquareNormal (Sum.inr 0)
  let p : WithLp 2 (ℝ × ℝ) → ℂ := Helmholtz.planeWave ξ
  have hp_smooth : ContDiff ℝ 2 p := Helmholtz.contDiff_planeWave ξ
  let pW : W12Complex volume (openPolyhedronOpens unitSquareNormal unitSquareThreshold) :=
    W12Complex.ofContDiff hbdd (hp_smooth.of_le one_le_two)
  have hf_mem : f ∈ hornOneParamDomain := by
    rw [hornOneParamDomain_def, Set.mem_Icc]; constructor <;> norm_num
  have hk_pos : 0 < k :=
    hornWaveNumber_pos (by norm_num : (0 : ℝ) < f) (by norm_num [hornSoundSpeed])
  have hξ_norm : ‖ξ‖ ^ 2 = k ^ 2 := by
    rw [norm_smul, norm_unitSquareNormal, mul_one, Real.norm_eq_abs, sq_abs]
  have hpde : ∀ x, Helmholtz.complexLaplacian p x + (k ^ 2 : ℂ) * p x = 0 := fun x ↦
    neg_eq_zero.mp (Helmholtz.helmholtz_eq_zero_planeWave hξ_norm x)
  have hwave : ∀ x t, (1 / hornSoundSpeed ^ 2) *
      deriv (deriv (fun s ↦ realAcousticPressure p (hornAngularFreq f) x s)) t -
      Δ (fun y ↦ realAcousticPressure p (hornAngularFreq f) y t) x = 0 := fun x t ↦
    realAcousticPressure_wave_eq hp_smooth.contDiffAt rfl
      (by norm_num [hornSoundSpeed]) (hpde x)
  have hΓi_val : ∀ x ∈ Γi, p x = 1 := fun x hx ↦ by
    have hx_eq : ⟪x, unitSquareNormal (Sum.inr 0)⟫_ℝ = 0 := hx.2
    have hinner : ⟪ξ, x⟫_ℝ = 0 := by
      rw [real_inner_smul_left, real_inner_comm, hx_eq, mul_zero]
    dsimp only [p]; rw [Helmholtz.planeWave_def, real_inner_comm, hinner]; simp
  have hbc_i : ∀ x ∈ Γi, Complex.I * (k : ℂ) * p x +
      Helmholtz.complexNormalDeriv (unitSquareNormal (Sum.inr 0)) p x =
      2 * Complex.I * (k : ℂ) * (hornInletAmplitude : ℂ) := fun x hx ↦ by
    rw [Helmholtz.complexNormalDeriv_planeWave, show Helmholtz.planeWave ξ x = p x from rfl,
      hΓi_val x hx]
    have hinner : ⟪ξ, unitSquareNormal (Sum.inr 0)⟫_ℝ = k := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitSquareNormal,
        one_pow, mul_one]
    rw [hinner, hornInletAmplitude_def]; push_cast; ring
  have hΓo_sub : Γo ⊆ frontier (openPolyhedron unitSquareNormal unitSquareThreshold) :=
    fun _ hx ↦ hx.1
  have hΓi_sub : Γi ⊆ frontier (openPolyhedron unitSquareNormal unitSquareThreshold) :=
    fun _ hx ↦ hx.1
  have hΓo_meas : MeasurableSet Γo :=
    measurableSet_polyhedronFacet unitSquareNormal unitSquareThreshold (Sum.inl 0)
  have hΓi_meas : MeasurableSet Γi :=
    measurableSet_polyhedronFacet unitSquareNormal unitSquareThreshold (Sum.inr 0)
  have hdim1 : finrank ℝ ℝ = 1 := finrank_self ℝ
  have hp_tr_o : w12BoundaryTrace hΩ hbdd Γo pW =ᵐ[(μHE[1] : Measure _).restrict Γo] p := by
    simpa [hdim1] using w12BoundaryTrace_ae_eq_of_continuousOn hΩ hbdd hΓo_sub hΓo_meas
      hp_smooth.continuous.continuousOn
      (W12Complex.value_ofContDiff_ae hbdd (hp_smooth.of_le one_le_two))
  have hp_tr_i : w12BoundaryTrace hΩ hbdd Γi pW =ᵐ[(μHE[1] : Measure _).restrict Γi] p := by
    simpa [hdim1] using w12BoundaryTrace_ae_eq_of_continuousOn hΩ hbdd hΓi_sub hΓi_meas
      hp_smooth.continuous.continuousOn
      (W12Complex.value_ofContDiff_ae hbdd (hp_smooth.of_le one_le_two))
  have hnorm_o : ‖w12BoundaryTrace hΩ hbdd Γo pW‖ ^ 2 = 1 :=
    unitSquare_norm_sq_o_i_helper hΓo_sub hΓo_meas
      (euclideanHausdorffMeasure_polyhedronFacet_unitSquare _) hp_tr_o
      (Helmholtz.norm_planeWave ξ)
  have hnorm_i : ‖w12BoundaryTrace hΩ hbdd Γi pW‖ ^ 2 = 1 :=
    unitSquare_norm_sq_o_i_helper hΓi_sub hΓi_meas
      (euclideanHausdorffMeasure_polyhedronFacet_unitSquare _) hp_tr_i
      (Helmholtz.norm_planeWave ξ)
  have him_pos : 0 < (acousticHornHelmholtzForm hΩ hbdd Γo Γi k hornFarFieldRadius pW pW).im := by
    rw [im_acousticHornHelmholtzForm_self, hnorm_o, hnorm_i]
    linarith
  have hint_i : ∫ x in Γi, w12BoundaryTrace hΩ hbdd Γi pW x ∂μHE[1] = 1 := by
    have hae : w12BoundaryTrace hΩ hbdd Γi pW =ᵐ[(μHE[1] : Measure _).restrict Γi]
        fun _ ↦ (1 : ℂ) := by
      filter_upwards [hp_tr_i, ae_restrict_mem hΓi_meas] with x hx hxi
      rw [hx, hΓi_val x hxi]
    rw [integral_congr_ae hae, setIntegral_const, Complex.real_smul, mul_one,
      Measure.real_def, euclideanHausdorffMeasure_polyhedronFacet_unitSquare]
    simp
  have hload_ne : acousticHornLoadForm hΩ hbdd Γi k hornInletAmplitude pW ≠ 0 := by
    rw [acousticHornLoadForm_apply hΩ hbdd hΓi_sub hΓi_meas]
    have hae_conj : (fun x ↦ starRingEnd ℂ (w12BoundaryTrace hΩ hbdd Γi pW x)) =ᵐ[
        (μHE[1] : Measure _).restrict Γi] fun _ ↦ (1 : ℂ) := by
      filter_upwards [hp_tr_i, ae_restrict_mem hΓi_meas] with x hx hxi
      rw [hx, hΓi_val x hxi, map_one]
    rw [integral_congr_ae hae_conj, setIntegral_const, Complex.real_smul, mul_one,
      Measure.real_def, euclideanHausdorffMeasure_polyhedronFacet_unitSquare,
      hornInletAmplitude_def]
    simp only [ENNReal.toReal_one, Complex.ofReal_one, mul_one, ne_eq, mul_eq_zero,
      OfNat.ofNat_ne_zero, Complex.I_ne_zero, or_self, Complex.ofReal_eq_zero, false_or]
    exact hk_pos.ne'
  have hiri_zero : reflectionIntensityIndex hΩ hbdd Γi pW = 0 := by
    rw [reflectionIntensityIndex_def, hint_i, euclideanHausdorffMeasure_polyhedronFacet_unitSquare]
    simp
  exact ⟨L, hΩ, hbdd, Γo, Γi, f, p, pW, hf_mem, hk_pos, hpde, hwave, hbc_i,
    him_pos, hload_ne, hiri_zero⟩

end UnitSquareWitness

end AcousticHorn

end Papers.arxiv_2102_13403
