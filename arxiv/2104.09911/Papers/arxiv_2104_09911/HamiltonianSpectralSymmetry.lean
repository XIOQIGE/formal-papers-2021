/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Angulo Pava, Ramón G. Plaza,
   "Instability theory of kink and anti-kink profiles for the sine-Gordon equation on Josephson
   tricrystal boundaries", arXiv:2104.09911, https://arxiv.org/abs/2104.09911. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum
public import Papers.arxiv_2104_09911.LinearCriterion

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Spectral Symmetry and Essential Spectrum of the Hamiltonian Generator (Section 2 Remark)

Formalization of the Section 2 Remark following Definition 2.1 in Angulo Pava & Plaza
(`arXiv:2104.09911`):

1. **Complex conjugation and four-fold axis symmetry**:
   - `conj_mem_spectrum_complexify_iff`, `conj_mem_pointSpectrum_complexifyL2_iff`,
     `conj_mem_discreteSpectrum_complexifyL2_iff`, and
     `conj_mem_nonDiscreteSpectrum_complexifyL2_iff` for general real operators.
   - `hamiltonianGenerator_complex_eigenpair_symm`, `hamiltonianGenerator_spectrum_fourfold_symm`,
     `hamiltonianGenerator_pointSpectrum_fourfold_symm`,
     `hamiltonianGenerator_discreteSpectrum_fourfold_symm`, and
     `hamiltonianGenerator_nonDiscreteSpectrum_fourfold_symm` establishing reflection symmetry
     across both the real and imaginary axes (`z ↔ -z ↔ star z ↔ -star z`).
2. **Closed-graph `H¹`-resolvent bridge & `σ_ess((J E)_ℂ) ⊆ iℝ`**:
   - `hamiltonianGenerator_mem_resolventSet_of_neg_sq_mem_resolventSet` via the Closed Graph
     Theorem (`ContinuousLinearMap.ofSeqClosedGraph`),
   - `hamiltonianGenerator_spectrum_subset_imag_union_real` (`σ((J E)_ℂ) ⊆ iℝ ∪ ℝ`),
    - `hamiltonianGenerator_nonDiscreteSpectrum_subset_imag` and
      `hamiltonianGenerator_nonDiscreteSpectrum_subset_imag_of_morseIndex_one`
      (`σ_ess((J E)_ℂ) ⊆ iℝ`).
3. **Spectral stability & instability equivalences**:
   - `hamiltonianGenerator_isSpectrallyStable_iff` (`IsSpectrallyStable ↔ σ_pt ⊆ iℝ`) and
     `hamiltonianGenerator_isSpectrallyUnstable_iff`
     (`IsSpectrallyUnstable ↔ ∃ z ∈ σ_pt, 0 < z.re`).
-/

public section

noncomputable section

open Complex ContinuousLinearMap MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap Topology

namespace Papers.arxiv_2104_09911

open TauCeti (Complexification)

/-! ### 1. Conjugation Symmetry for Real Hilbert-Space Operators -/

private def conjL2 (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (z : WithLp 2 (Complexification X)) : WithLp 2 (Complexification X) :=
  WithLp.toLp 2 (Complexification.conj X z.ofLp)

private lemma conjL2_conjL2 {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (z : WithLp 2 (Complexification X)) : conjL2 X (conjL2 X z) = z := by
  apply WithLp.ofLp_injective 2
  exact Complexification.conj_conj z.ofLp

private lemma conjL2_add {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (z₁ z₂ : WithLp 2 (Complexification X)) :
    conjL2 X (z₁ + z₂) = conjL2 X z₁ + conjL2 X z₂ := by
  apply WithLp.ofLp_injective 2
  apply Complexification.ext <;> simp [conjL2]

private lemma conjL2_sub {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (z₁ z₂ : WithLp 2 (Complexification X)) :
    conjL2 X (z₁ - z₂) = conjL2 X z₁ - conjL2 X z₂ := by
  apply WithLp.ofLp_injective 2
  apply Complexification.ext <;> simp [conjL2]

private lemma conjL2_smul {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (c : ℂ) (z : WithLp 2 (Complexification X)) :
    conjL2 X (c • z) = star c • conjL2 X z := by
  apply WithLp.ofLp_injective 2
  apply Complexification.ext <;>
    simp [conjL2, Complexification.smul_re, Complexification.smul_im,
      Complex.conj_re, Complex.conj_im]

private lemma conjL2_mem_complexifyL2_domain_iff {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (A : X →ₗ.[ℝ] X) (z : WithLp 2 (Complexification X)) :
    conjL2 X z ∈ A.complexifyL2.domain ↔ z ∈ A.complexifyL2.domain := by
  rw [LinearPMap.mem_complexifyL2_domain, LinearPMap.mem_complexifyL2_domain]
  simp only [conjL2, WithLp.ofLp_toLp, Complexification.conj_re, Complexification.conj_im,
    A.domain.neg_mem_iff]

private lemma complexifyL2_conjL2 {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (A : X →ₗ.[ℝ] X) (z : A.complexifyL2.domain) :
    A.complexifyL2 ⟨conjL2 X z.1, (conjL2_mem_complexifyL2_domain_iff A z.1).mpr z.2⟩ =
      conjL2 X (A.complexifyL2 z) := by
  apply WithLp.ofLp_injective 2
  apply Complexification.ext
  · simp only [conjL2, WithLp.ofLp_toLp, Complexification.conj_re,
      LinearPMap.complexifyL2_apply_re]
  · simp only [conjL2, WithLp.ofLp_toLp, Complexification.conj_im,
      LinearPMap.complexifyL2_apply_im]
    exact A.map_neg ⟨z.1.ofLp.im, ((A.mem_complexifyL2_domain _).mp z.2).2⟩

private lemma finiteDimensional_ker_conj_complexifyL2 {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (A : X →ₗ.[ℝ] X) {z : ℂ}
    (hfin : FiniteDimensional ℂ (LinearMap.ker (A.complexifyL2.smulSub z))) :
    FiniteDimensional ℂ (LinearMap.ker (A.complexifyL2.smulSub (star z))) := by
  let K₁ := LinearMap.ker (A.complexifyL2.smulSub z)
  let f : A.complexifyL2.domain → A.complexifyL2.domain := fun x ↦
    ⟨conjL2 X x.1, (conjL2_mem_complexifyL2_domain_iff A x.1).mpr x.2⟩
  have hf_add : ∀ a b : A.complexifyL2.domain, f (a + b) = f a + f b := fun a b ↦
    Subtype.ext (conjL2_add a.1 b.1)
  have hf_smul : ∀ (c : ℂ) (a : A.complexifyL2.domain), f (c • a) = star c • f a := fun c a ↦
    Subtype.ext (conjL2_smul c a.1)
  have hf_zero : f 0 = 0 := Subtype.ext <| by
    dsimp only [f]
    apply WithLp.ofLp_injective 2; apply Complexification.ext <;> simp [conjL2]
  have hf_self : ∀ x : A.complexifyL2.domain, f (f x) = x := fun x ↦
    Subtype.ext (conjL2_conjL2 x.1)
  have hf_mem : ∀ {w : ℂ} {x : A.complexifyL2.domain},
      x ∈ LinearMap.ker (A.complexifyL2.smulSub w) →
        f x ∈ LinearMap.ker (A.complexifyL2.smulSub (star w)) := fun {w} {x} hx ↦ by
    rw [LinearMap.mem_ker, LinearPMap.smulSub_apply] at hx ⊢
    change star w • conjL2 X x.1 - A.complexifyL2 (f x) = 0
    rw [show A.complexifyL2 (f x) = conjL2 X (A.complexifyL2 x) from complexifyL2_conjL2 A x,
      ← conjL2_smul, ← conjL2_sub, hx]
    apply WithLp.ofLp_injective 2; apply Complexification.ext <;> simp [conjL2]
  have hf_sum : ∀ (s : Finset A.complexifyL2.domain) (c : A.complexifyL2.domain → ℂ),
      f (∑ i ∈ s, c i • i) = ∑ i ∈ s, star (c i) • f i := by
    intro s c
    classical
    induction s using Finset.induction with
    | empty => simp [hf_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, hf_add, hf_smul, ih, Finset.sum_insert ha]
  classical
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp hfin
  refine Module.Finite.iff_fg.mpr ⟨s.image f, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨x, hx, rfl⟩
    exact hf_mem (hs ▸ Submodule.subset_span (Finset.mem_coe.mpr hx))
  · intro y hy
    have hfy : f y ∈ K₁ := by
      have := hf_mem (w := star z) hy
      rwa [star_star] at this
    dsimp only [K₁] at hfy
    rw [← hs] at hfy
    obtain ⟨c, hc⟩ := Submodule.mem_span_finset.mp hfy
    rw [← hf_self y, ← hc.2, hf_sum]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hi))

/-- Complex conjugation preserves `A.complexifyL2.resolventSet`. -/
theorem conj_mem_resolventSet_complexifyL2_iff {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (A : X →ₗ.[ℝ] X) (z : ℂ) :
    star z ∈ A.complexifyL2.resolventSet ↔ z ∈ A.complexifyL2.resolventSet := by
  rw [mem_resolventSet_complexifyL2_iff_complexify,
    mem_resolventSet_complexifyL2_iff_complexify, LinearPMap.conj_mem_resolventSet_complexify_iff]

/-- Complex conjugation preserves `A.complexifyL2.spectrum`. -/
theorem conj_mem_spectrum_complexifyL2_iff {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (A : X →ₗ.[ℝ] X) (z : ℂ) :
    star z ∈ A.complexifyL2.spectrum ↔ z ∈ A.complexifyL2.spectrum := by
  simp only [LinearPMap.mem_spectrum_iff, conj_mem_resolventSet_complexifyL2_iff]

/-- Complex conjugation preserves `A.complexify.spectrum`. -/
theorem conj_mem_spectrum_complexify_iff {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (A : X →ₗ.[ℝ] X) (z : ℂ) :
    star z ∈ A.complexify.spectrum ↔ z ∈ A.complexify.spectrum := by
  rw [← spectrum_complexifyL2_eq_complexify A]
  exact conj_mem_spectrum_complexifyL2_iff A z

/-- Complex conjugation preserves `A.complexifyL2.pointSpectrum`. -/
theorem conj_mem_pointSpectrum_complexifyL2_iff {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (A : X →ₗ.[ℝ] X) (z : ℂ) :
    star z ∈ A.complexifyL2.pointSpectrum ↔ z ∈ A.complexifyL2.pointSpectrum := by
  have hdir : ∀ w : ℂ, w ∈ A.complexifyL2.pointSpectrum →
      star w ∈ A.complexifyL2.pointSpectrum := fun w hw ↦ by
    obtain ⟨x, hx0, hAx⟩ := (LinearPMap.mem_pointSpectrum_iff).mp hw
    refine ⟨⟨conjL2 X x.1, (conjL2_mem_complexifyL2_domain_iff A x.1).mpr x.2⟩,
      fun h0 ↦ hx0 (conjL2_conjL2 x.1 ▸ by
        have := congrArg (conjL2 X) h0
        simpa [conjL2] using this), ?_⟩
    rw [complexifyL2_conjL2 A x, hAx, conjL2_smul]
  exact ⟨fun h ↦ star_star z ▸ hdir (star z) h, hdir z⟩

/-- Complex conjugation preserves `A.complexifyL2.discreteSpectrum`. -/
theorem conj_mem_discreteSpectrum_complexifyL2_iff {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (A : X →ₗ.[ℝ] X) (z : ℂ) :
    star z ∈ A.complexifyL2.discreteSpectrum ↔ z ∈ A.complexifyL2.discreteSpectrum := by
  have hiso : ∀ w : ℂ, (∃ r > 0, Metric.ball w r ∩ A.complexifyL2.spectrum = {w}) →
      ∃ r > 0, Metric.ball (star w) r ∩ A.complexifyL2.spectrum = {star w} := by
    rintro w ⟨r, hr, hball⟩
    refine ⟨r, hr, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨Metric.mem_ball_self hr, ?_⟩, ?_⟩⟩
    · have hw : w ∈ Metric.ball w r ∩ A.complexifyL2.spectrum := hball.symm ▸ Set.mem_singleton w
      exact (conj_mem_spectrum_complexifyL2_iff A w).mpr hw.2
    · rintro ζ ⟨hζ_ball, hζ_spec⟩
      have hconj_ball : star ζ ∈ Metric.ball w r := by
        rw [Metric.mem_ball, Complex.dist_eq] at hζ_ball ⊢
        rw [← star_star w, ← star_sub, ← starRingEnd_apply, Complex.norm_conj]
        exact hζ_ball
      have hconj_spec : star ζ ∈ A.complexifyL2.spectrum :=
        (conj_mem_spectrum_complexifyL2_iff A ζ).mpr hζ_spec
      have heq : star ζ = w := Set.mem_singleton_iff.mp (hball ▸ ⟨hconj_ball, hconj_spec⟩)
      exact star_star ζ ▸ congrArg star heq
  have hdir : ∀ w : ℂ, w ∈ A.complexifyL2.discreteSpectrum →
      star w ∈ A.complexifyL2.discreteSpectrum := fun w hw ↦
    ⟨(conj_mem_spectrum_complexifyL2_iff A w).mpr hw.1, hiso w hw.2.1,
      (conj_mem_pointSpectrum_complexifyL2_iff A w).mpr hw.2.2.1,
      finiteDimensional_ker_conj_complexifyL2 A hw.2.2.2⟩
  exact ⟨fun h ↦ star_star z ▸ hdir (star z) h, hdir z⟩

/-- Complex conjugation preserves `A.complexifyL2.nonDiscreteSpectrum`. -/
theorem conj_mem_nonDiscreteSpectrum_complexifyL2_iff {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (A : X →ₗ.[ℝ] X) (z : ℂ) :
    star z ∈ A.complexifyL2.nonDiscreteSpectrum ↔ z ∈ A.complexifyL2.nonDiscreteSpectrum := by
  simp only [LinearPMap.mem_nonDiscreteSpectrum_iff, conj_mem_spectrum_complexifyL2_iff,
    conj_mem_discreteSpectrum_complexifyL2_iff]

/-! ### 2. Complexified Energy-Space Involution & Four-Fold Axis Symmetry -/

private abbrev TricrystalH1C : Type := WithLp 2 (Complexification TricrystalH1)

private abbrev TricrystalEnergySpaceC : Type := WithLp 2 (Complexification TricrystalEnergySpace)

private def energyFstCLM : TricrystalEnergySpace →L[ℝ] TricrystalH1 :=
  (ContinuousLinearMap.fst ℝ TricrystalH1 TricrystalL2).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ TricrystalH1 TricrystalL2).toContinuousLinearMap

private def energySndCLM : TricrystalEnergySpace →L[ℝ] TricrystalL2 :=
  (ContinuousLinearMap.snd ℝ TricrystalH1 TricrystalL2).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ TricrystalH1 TricrystalL2).toContinuousLinearMap

private def energyInlCLM : TricrystalH1 →L[ℝ] TricrystalEnergySpace :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ TricrystalH1 TricrystalL2).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ TricrystalH1 TricrystalL2)

private def energyInrCLM : TricrystalL2 →L[ℝ] TricrystalEnergySpace :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ TricrystalH1 TricrystalL2).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ TricrystalH1 TricrystalL2)

private lemma energyFstCLM_apply (v : TricrystalEnergySpace) : energyFstCLM v = v.ofLp.1 := by
  simp [energyFstCLM]

private lemma energySndCLM_apply (v : TricrystalEnergySpace) : energySndCLM v = v.ofLp.2 := by
  simp [energySndCLM]

private def energyFstC : TricrystalEnergySpaceC →L[ℂ] TricrystalH1C :=
  energyFstCLM.complexifyL2

private def energySndC : TricrystalEnergySpaceC →L[ℂ] TricrystalL2C :=
  energySndCLM.complexifyL2

private def energyInlC : TricrystalH1C →L[ℂ] TricrystalEnergySpaceC :=
  energyInlCLM.complexifyL2

private def energyInrC : TricrystalL2C →L[ℂ] TricrystalEnergySpaceC :=
  energyInrCLM.complexifyL2

private lemma energyFstC_re (w : TricrystalEnergySpaceC) :
    (energyFstC w).ofLp.re = w.ofLp.re.ofLp.1 := by
  rw [energyFstC, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re, energyFstCLM_apply]

private lemma energyFstC_im (w : TricrystalEnergySpaceC) :
    (energyFstC w).ofLp.im = w.ofLp.im.ofLp.1 := by
  rw [energyFstC, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_im, energyFstCLM_apply]

private lemma energySndC_re (w : TricrystalEnergySpaceC) :
    (energySndC w).ofLp.re = w.ofLp.re.ofLp.2 := by
  rw [energySndC, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re, energySndCLM_apply]

private lemma energySndC_im (w : TricrystalEnergySpaceC) :
    (energySndC w).ofLp.im = w.ofLp.im.ofLp.2 := by
  rw [energySndC, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_im, energySndCLM_apply]

private lemma energyFstC_inl : energyFstC.comp energyInlC = ContinuousLinearMap.id ℂ _ := by
  dsimp only [energyFstC, energyInlC]
  rw [← ContinuousLinearMap.complexifyL2_comp]
  convert ContinuousLinearMap.complexifyL2_id
  ext1 x; simp [energyFstCLM, energyInlCLM]

private lemma energyFstC_inr : energyFstC.comp energyInrC = 0 := by
  dsimp only [energyFstC, energyInrC]
  rw [← ContinuousLinearMap.complexifyL2_comp]
  convert ContinuousLinearMap.complexifyL2_zero
  ext1 x; simp [energyFstCLM, energyInrCLM]

private lemma energySndC_inl : energySndC.comp energyInlC = 0 := by
  dsimp only [energySndC, energyInlC]
  rw [← ContinuousLinearMap.complexifyL2_comp]
  convert ContinuousLinearMap.complexifyL2_zero
  ext1 x; simp [energySndCLM, energyInlCLM]

private lemma energySndC_inr : energySndC.comp energyInrC = ContinuousLinearMap.id ℂ _ := by
  dsimp only [energySndC, energyInrC]
  rw [← ContinuousLinearMap.complexifyL2_comp]
  convert ContinuousLinearMap.complexifyL2_id
  ext1 x; simp [energySndCLM, energyInrCLM]

private lemma energySpaceC_ext {a b : TricrystalEnergySpaceC}
    (h1 : energyFstC a = energyFstC b) (h2 : energySndC a = energySndC b) : a = b := by
  apply WithLp.ofLp_injective 2
  apply Complexification.ext
  · apply WithLp.ofLp_injective 2
    exact Prod.ext
      (by simpa only [energyFstC_re] using congrArg (fun z : TricrystalH1C ↦ z.ofLp.re) h1)
      (by simpa only [energySndC_re] using congrArg (fun z : TricrystalL2C ↦ z.ofLp.re) h2)
  · apply WithLp.ofLp_injective 2
    exact Prod.ext
      (by simpa only [energyFstC_im] using congrArg (fun z : TricrystalH1C ↦ z.ofLp.im) h1)
      (by simpa only [energySndC_im] using congrArg (fun z : TricrystalL2C ↦ z.ofLp.im) h2)

private lemma hamiltonianGenerator_real_components {L : TricrystalL2 →ₗ.[ℝ] TricrystalL2}
    {w : TricrystalEnergySpace} (hw : w ∈ (hamiltonianGenerator L).domain) :
    ∃ (hu : tricrystalH1ToL2CLM w.ofLp.1 ∈ L.domain),
      tricrystalH1ToL2CLM ((hamiltonianGenerator L ⟨w, hw⟩).ofLp.1) = w.ofLp.2 ∧
      (hamiltonianGenerator L ⟨w, hw⟩).ofLp.2 = -L ⟨tricrystalH1ToL2CLM w.ofLp.1, hu⟩ := by
  have hw' := hw
  rw [hamiltonianGenerator_domain, mem_energyOpDomain_iff] at hw'
  rcases hw' with ⟨hu, v, hv⟩
  rw [ContinuousLinearMap.coe_coe] at hv
  let w' : TricrystalEnergySpace := WithLp.toLp 2 (w.ofLp.1, tricrystalH1ToL2CLM v)
  have hw_eq : w = w' := WithLp.ofLp_injective 2 (Prod.ext rfl hv.symm)
  have hw'_dom : w' ∈ (hamiltonianGenerator L).domain := hw_eq ▸ hw
  have hG : hamiltonianGenerator L ⟨w, hw⟩ = hamiltonianGenerator L ⟨w', hw'_dom⟩ :=
    congrArg (hamiltonianGenerator L) (Subtype.ext hw_eq)
  rw [hamiltonianGenerator_apply hu hw'_dom] at hG
  refine ⟨hu, ?_, ?_⟩
  · have h1 := congrArg (fun z : TricrystalEnergySpace ↦ z.ofLp.1) hG
    rw [WithLp.ofLp_toLp] at h1
    rw [h1, hv]
  · have h2 := congrArg (fun z : TricrystalEnergySpace ↦ z.ofLp.2) hG
    rw [WithLp.ofLp_toLp] at h2
    exact h2

private lemma hamiltonianGenerator_complexifyL2_mem_L {L : TricrystalL2 →ₗ.[ℝ] TricrystalL2}
    (x : (hamiltonianGenerator L).complexifyL2.domain) :
    tricrystalH1ToL2CLM.complexifyL2 (energyFstC x.1) ∈ L.complexifyL2.domain := by
  have hx := ((hamiltonianGenerator L).mem_complexifyL2_domain _).mp x.2
  rw [hamiltonianGenerator_domain, mem_energyOpDomain_iff, mem_energyOpDomain_iff] at hx
  rw [LinearPMap.mem_complexifyL2_domain, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
    energyFstC_re, energyFstC_im]
  exact ⟨hx.1.1, hx.2.1⟩

private lemma hamiltonianGenerator_complexifyL2_fst {L : TricrystalL2 →ₗ.[ℝ] TricrystalL2}
    (x : (hamiltonianGenerator L).complexifyL2.domain) :
    tricrystalH1ToL2CLM.complexifyL2 (energyFstC ((hamiltonianGenerator L).complexifyL2 x)) =
      energySndC x.1 := by
  have hx := ((hamiltonianGenerator L).mem_complexifyL2_domain _).mp x.2
  obtain ⟨_, hre, _⟩ := hamiltonianGenerator_real_components hx.1
  obtain ⟨_, him, _⟩ := hamiltonianGenerator_real_components hx.2
  apply WithLp.ofLp_injective 2; apply Complexification.ext
  · rw [ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re,
      energyFstC_re, energySndC_re, LinearPMap.complexifyL2_apply_re]
    exact hre
  · rw [ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im,
      energyFstC_im, energySndC_im, LinearPMap.complexifyL2_apply_im]
    exact him

private lemma hamiltonianGenerator_complexifyL2_snd {L : TricrystalL2 →ₗ.[ℝ] TricrystalL2}
    (x : (hamiltonianGenerator L).complexifyL2.domain) :
    energySndC ((hamiltonianGenerator L).complexifyL2 x) =
      -L.complexifyL2 ⟨tricrystalH1ToL2CLM.complexifyL2 (energyFstC x.1),
        hamiltonianGenerator_complexifyL2_mem_L x⟩ := by
  have hx := ((hamiltonianGenerator L).mem_complexifyL2_domain _).mp x.2
  obtain ⟨_, _, hre⟩ := hamiltonianGenerator_real_components hx.1
  obtain ⟨_, _, him⟩ := hamiltonianGenerator_real_components hx.2
  apply WithLp.ofLp_injective 2; apply Complexification.ext
  · rw [energySndC_re, LinearPMap.complexifyL2_apply_re, WithLp.ofLp_neg,
      Complexification.neg_re, LinearPMap.complexifyL2_apply_re, hre]
    congr 1; apply congrArg L; apply Subtype.ext; dsimp only
    rw [ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re,
      energyFstC_re]
  · rw [energySndC_im, LinearPMap.complexifyL2_apply_im, WithLp.ofLp_neg,
      Complexification.neg_im, LinearPMap.complexifyL2_apply_im, him]
    congr 1; apply congrArg L; apply Subtype.ext; dsimp only
    rw [ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im,
      energyFstC_im]

private def flipSndCLM : TricrystalEnergySpace →L[ℝ] TricrystalEnergySpace :=
  energyInlCLM.comp energyFstCLM - energyInrCLM.comp energySndCLM

private def flipSndC : TricrystalEnergySpaceC →L[ℂ] TricrystalEnergySpaceC :=
  flipSndCLM.complexifyL2

private lemma flipSndC_comp_self : flipSndC.comp flipSndC = ContinuousLinearMap.id ℂ _ := by
  dsimp only [flipSndC]
  rw [← ContinuousLinearMap.complexifyL2_comp]
  convert ContinuousLinearMap.complexifyL2_id
  ext1 x
  apply WithLp.ofLp_injective 2
  ext <;> simp [flipSndCLM, energyFstCLM, energySndCLM, energyInlCLM, energyInrCLM]

private lemma flipSndC_apply_flipSndC (w : TricrystalEnergySpaceC) :
    flipSndC (flipSndC w) = w :=
  DFunLike.congr_fun flipSndC_comp_self w

private lemma flipSndC_mem_domain_iff (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2)
    (w : TricrystalEnergySpaceC) :
    flipSndC w ∈ (hamiltonianGenerator L).complexifyL2.domain ↔
      w ∈ (hamiltonianGenerator L).complexifyL2.domain := by
  have hreal : ∀ u : TricrystalEnergySpace,
      flipSndCLM u ∈ (hamiltonianGenerator L).domain → u ∈ (hamiltonianGenerator L).domain := by
    intro u hu
    rw [hamiltonianGenerator_domain, mem_energyOpDomain_iff] at hu ⊢
    obtain ⟨v, hv⟩ := hu.2
    rw [ContinuousLinearMap.coe_coe] at hv
    have hu1 : (flipSndCLM u).ofLp.1 = u.ofLp.1 := by
      simp [flipSndCLM, energyFstCLM, energyInlCLM, energySndCLM, energyInrCLM]
    have hu2 : (flipSndCLM u).ofLp.2 = -u.ofLp.2 := by
      simp [flipSndCLM, energyFstCLM, energyInlCLM, energySndCLM, energyInrCLM]
    refine ⟨hu1 ▸ hu.1, -v, ?_⟩
    rw [ContinuousLinearMap.coe_coe, map_neg, hv, hu2, neg_neg]
  have hreal_iff : ∀ u : TricrystalEnergySpace,
      flipSndCLM u ∈ (hamiltonianGenerator L).domain ↔ u ∈ (hamiltonianGenerator L).domain := by
    intro u
    refine ⟨hreal u, fun hu ↦ ?_⟩
    have hff : flipSndCLM (flipSndCLM u) = u := by
      apply WithLp.ofLp_injective 2
      ext <;> simp [flipSndCLM, energyFstCLM, energySndCLM, energyInlCLM, energyInrCLM]
    exact hreal (flipSndCLM u) (by rw [hff]; exact hu)
  rw [LinearPMap.mem_complexifyL2_domain, LinearPMap.mem_complexifyL2_domain]
  simp only [flipSndC, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im, hreal_iff]

private lemma hamiltonianGenerator_complexifyL2_flipSndC (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2)
    (w : (hamiltonianGenerator L).complexifyL2.domain) :
    (hamiltonianGenerator L).complexifyL2
        ⟨flipSndC w.1, (flipSndC_mem_domain_iff L w.1).mpr w.2⟩ =
      -flipSndC ((hamiltonianGenerator L).complexifyL2 w) := by
  have hfst_comp : energyFstCLM.comp flipSndCLM = energyFstCLM := by
    ext1 u; simp [flipSndCLM, energyFstCLM, energyInlCLM, energySndCLM, energyInrCLM]
  have hsnd_comp : energySndCLM.comp flipSndCLM = -energySndCLM := by
    ext1 u; simp [flipSndCLM, energyFstCLM, energyInlCLM, energySndCLM, energyInrCLM]
  have hfst_flip : ∀ a : TricrystalEnergySpaceC, energyFstC (flipSndC a) = energyFstC a := fun a ↦
    by
      change (energyFstC.comp flipSndC) a = energyFstC a
      rw [energyFstC, flipSndC, ← ContinuousLinearMap.complexifyL2_comp, hfst_comp]
  have hsnd_flip : ∀ a : TricrystalEnergySpaceC, energySndC (flipSndC a) = -energySndC a := fun a ↦
    by
      change (energySndC.comp flipSndC) a = -energySndC a
      rw [energySndC, flipSndC, ← ContinuousLinearMap.complexifyL2_comp, hsnd_comp,
        ← neg_one_smul ℝ energySndCLM, ContinuousLinearMap.complexifyL2_smul,
        neg_one_smul ℝ (energySndCLM.complexifyL2), neg_apply]
  have hι_inj : Function.Injective tricrystalH1ToL2CLM.complexifyL2 := fun u v h ↦ by
    apply WithLp.ofLp_injective 2; apply Complexification.ext
    · exact injective_tricrystalH1ToL2CLM (by
        simpa only [ContinuousLinearMap.ofLp_complexifyL2_apply,
          ContinuousLinearMap.complexify_apply_re] using
          congrArg (fun a : TricrystalL2C ↦ a.ofLp.re) h)
    · exact injective_tricrystalH1ToL2CLM (by
        simpa only [ContinuousLinearMap.ofLp_complexifyL2_apply,
          ContinuousLinearMap.complexify_apply_im] using
          congrArg (fun a : TricrystalL2C ↦ a.ofLp.im) h)
  apply energySpaceC_ext
  · apply hι_inj
    rw [hamiltonianGenerator_complexifyL2_fst, hsnd_flip, map_neg, hfst_flip, map_neg,
      hamiltonianGenerator_complexifyL2_fst]
  · rw [hamiltonianGenerator_complexifyL2_snd, map_neg, hsnd_flip, neg_neg,
      hamiltonianGenerator_complexifyL2_snd]
    congr 1; apply congrArg L.complexifyL2; exact Subtype.ext (by simp [hfst_flip])

private lemma neg_mem_resolventSet_hamiltonianGenerator_complexifyL2_iff
    (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2) (z : ℂ) :
    -z ∈ (hamiltonianGenerator L).complexifyL2.resolventSet ↔
      z ∈ (hamiltonianGenerator L).complexifyL2.resolventSet := by
  have hdir : ∀ ζ : ℂ, ζ ∈ (hamiltonianGenerator L).complexifyL2.resolventSet →
      -ζ ∈ (hamiltonianGenerator L).complexifyL2.resolventSet := fun ζ hζ ↦ by
    rw [LinearPMap.mem_resolventSet_iff] at hζ ⊢
    obtain ⟨R, hR⟩ := hζ
    rw [LinearPMap.isResolventAt_iff_forall_mem_graph] at hR
    refine ⟨-(flipSndC.comp (R.comp flipSndC)),
      LinearPMap.isResolventAt_iff_forall_mem_graph.mpr ⟨fun w ↦ ?_, fun ⟨p, q⟩ hp ↦ ?_⟩⟩
    · have hw := hR.1 (flipSndC w)
      obtain ⟨x, hx1, hx2⟩ :=
        (hamiltonianGenerator L).complexifyL2.mem_graph_iff.mp hw
      dsimp only at hx1 hx2
      let y : (hamiltonianGenerator L).complexifyL2.domain :=
        ⟨-flipSndC (x : TricrystalEnergySpaceC),
          (hamiltonianGenerator L).complexifyL2.domain.neg_mem
            ((flipSndC_mem_domain_iff L _).mpr x.2)⟩
      refine (hamiltonianGenerator L).complexifyL2.mem_graph_iff.mpr ⟨y, ?_, ?_⟩
      · change (-flipSndC (x : _)) = -(flipSndC (R (flipSndC w)))
        rw [hx1]
      · have hy_val : (hamiltonianGenerator L).complexifyL2 y =
            flipSndC ((hamiltonianGenerator L).complexifyL2 x) := by
          have hy' : y = -⟨flipSndC x.1, (flipSndC_mem_domain_iff L x.1).mpr x.2⟩ := rfl
          rw [hy', (hamiltonianGenerator L).complexifyL2.map_neg,
            hamiltonianGenerator_complexifyL2_flipSndC, neg_neg]
        change (hamiltonianGenerator L).complexifyL2 y =
          (-ζ) • (-(flipSndC (R (flipSndC w)))) - w
        rw [hy_val, hx2, ← hx1, map_sub, map_smul, flipSndC_apply_flipSndC, neg_smul, smul_neg,
          neg_neg]
    · obtain ⟨x, rfl, rfl⟩ :=
        (hamiltonianGenerator L).complexifyL2.mem_graph_iff.mp hp
      let fx : (hamiltonianGenerator L).complexifyL2.domain :=
        ⟨flipSndC x.1, (flipSndC_mem_domain_iff L x.1).mpr x.2⟩
      have hflip : flipSndC ((-ζ) • (x : _) - (hamiltonianGenerator L).complexifyL2 x) =
          -(ζ • (fx : TricrystalEnergySpaceC) - (hamiltonianGenerator L).complexifyL2 fx) := by
        rw [map_sub, map_smul, show (fx : TricrystalEnergySpaceC) = flipSndC x.1 from rfl,
          hamiltonianGenerator_complexifyL2_flipSndC, neg_smul]
        abel
      have harg := hR.2 (fx.1, (hamiltonianGenerator L).complexifyL2 fx)
        ((hamiltonianGenerator L).complexifyL2.mem_graph fx)
      simp only [neg_apply, comp_apply]
      rw [hflip, map_neg, harg, map_neg, neg_neg,
        show (fx : TricrystalEnergySpaceC) = flipSndC x.1 from rfl, flipSndC_apply_flipSndC]
  exact ⟨fun h ↦ neg_neg z ▸ hdir (-z) h, hdir z⟩

/-- **Section 2 Remark (Complex eigenvector symmetry)**: if `(hamiltonianGenerator L).complexifyL2`
has eigenvector `w` with eigenvalue `z : ℂ`, then `-z`, `star z`, and `-star z` are also
eigenvalues of `(hamiltonianGenerator L).complexifyL2`. -/
theorem hamiltonianGenerator_complex_eigenpair_symm (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2)
    {z : ℂ} {w : (hamiltonianGenerator L).complexifyL2.domain}
    (hw_ne : (w : WithLp 2 (Complexification TricrystalEnergySpace)) ≠ 0)
    (heig : (hamiltonianGenerator L).complexifyL2 w =
      z • (w : WithLp 2 (Complexification TricrystalEnergySpace))) :
    (-z ∈ (hamiltonianGenerator L).complexifyL2.pointSpectrum) ∧
      (star z ∈ (hamiltonianGenerator L).complexifyL2.pointSpectrum) ∧
      (-star z ∈ (hamiltonianGenerator L).complexifyL2.pointSpectrum) := by
  have hneg : ∀ ζ : ℂ, ζ ∈ (hamiltonianGenerator L).complexifyL2.pointSpectrum →
      -ζ ∈ (hamiltonianGenerator L).complexifyL2.pointSpectrum := fun ζ hζ ↦ by
    obtain ⟨v, hv0, hv_eig⟩ := (LinearPMap.mem_pointSpectrum_iff).mp hζ
    refine ⟨⟨flipSndC v.1, (flipSndC_mem_domain_iff L v.1).mpr v.2⟩, fun h0 ↦ hv0 ?_, ?_⟩
    · have h0' := congrArg flipSndC h0
      rw [flipSndC_apply_flipSndC, map_zero] at h0'
      exact h0'
    · rw [hamiltonianGenerator_complexifyL2_flipSndC, hv_eig, map_smul, neg_smul]
  have hz_pt : z ∈ (hamiltonianGenerator L).complexifyL2.pointSpectrum := ⟨w, hw_ne, heig⟩
  have hconj := (conj_mem_pointSpectrum_complexifyL2_iff (hamiltonianGenerator L) z).mpr hz_pt
  exact ⟨hneg z hz_pt, hconj, hneg (star z) hconj⟩

/-- **Section 2 Remark (Four-fold symmetry of `σ((J E)_ℂ)`)**: the spectrum of
`(hamiltonianGenerator L).complexify` (and `.complexifyL2`) is symmetric with respect to both the
real and imaginary axes (`z`, `-z`, `star z`, `-star z`). -/
theorem hamiltonianGenerator_spectrum_fourfold_symm (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2)
    (z : ℂ) :
    (z ∈ (hamiltonianGenerator L).complexify.spectrum ↔
        -z ∈ (hamiltonianGenerator L).complexify.spectrum) ∧
      (z ∈ (hamiltonianGenerator L).complexify.spectrum ↔
        star z ∈ (hamiltonianGenerator L).complexify.spectrum) ∧
      (z ∈ (hamiltonianGenerator L).complexify.spectrum ↔
        -star z ∈ (hamiltonianGenerator L).complexify.spectrum) := by
  rw [← spectrum_complexifyL2_eq_complexify (hamiltonianGenerator L)]
  have hneg : ∀ ζ : ℂ, ζ ∈ (hamiltonianGenerator L).complexifyL2.spectrum ↔
      -ζ ∈ (hamiltonianGenerator L).complexifyL2.spectrum := fun ζ ↦ by
    simp only [LinearPMap.mem_spectrum_iff,
      neg_mem_resolventSet_hamiltonianGenerator_complexifyL2_iff]
  have hconj := (conj_mem_spectrum_complexifyL2_iff (hamiltonianGenerator L) z).symm
  exact ⟨hneg z, hconj, hconj.trans (hneg (star z))⟩

/-- **Section 2 Remark (Four-fold symmetry of `σ_p((J E)_ℂ)`)**: the point spectrum of
`(hamiltonianGenerator L).complexifyL2` is symmetric with respect to both coordinate axes. -/
theorem hamiltonianGenerator_pointSpectrum_fourfold_symm (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2)
    (z : ℂ) :
    (z ∈ (hamiltonianGenerator L).complexifyL2.pointSpectrum ↔
        -z ∈ (hamiltonianGenerator L).complexifyL2.pointSpectrum) ∧
      (z ∈ (hamiltonianGenerator L).complexifyL2.pointSpectrum ↔
        star z ∈ (hamiltonianGenerator L).complexifyL2.pointSpectrum) ∧
      (z ∈ (hamiltonianGenerator L).complexifyL2.pointSpectrum ↔
        -star z ∈ (hamiltonianGenerator L).complexifyL2.pointSpectrum) := by
  have hdir : ∀ μ : ℂ, μ ∈ (hamiltonianGenerator L).complexifyL2.pointSpectrum →
      -μ ∈ (hamiltonianGenerator L).complexifyL2.pointSpectrum := fun μ hμ ↦ by
    obtain ⟨w, hw0, hwe⟩ := (LinearPMap.mem_pointSpectrum_iff).mp hμ
    exact (hamiltonianGenerator_complex_eigenpair_symm L hw0 hwe).1
  have hneg : z ∈ (hamiltonianGenerator L).complexifyL2.pointSpectrum ↔
      -z ∈ (hamiltonianGenerator L).complexifyL2.pointSpectrum :=
    ⟨hdir z, fun h ↦ neg_neg z ▸ hdir (-z) h⟩
  have hconj := (conj_mem_pointSpectrum_complexifyL2_iff (hamiltonianGenerator L) z).symm
  exact ⟨hneg, hconj, hconj.trans ⟨hdir (star z), fun h ↦ neg_neg (star z) ▸ hdir (-star z) h⟩⟩

/-- **Section 2 Remark (Four-fold symmetry of `σ_pt((J E)_ℂ)`)**: the discrete spectrum
(isolated finite-multiplicity eigenvalues) of `(hamiltonianGenerator L).complexifyL2` is symmetric
with respect to both the real and imaginary axes. -/
theorem hamiltonianGenerator_discreteSpectrum_fourfold_symm (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2)
    (z : ℂ) :
    (z ∈ (hamiltonianGenerator L).complexifyL2.discreteSpectrum ↔
        -z ∈ (hamiltonianGenerator L).complexifyL2.discreteSpectrum) ∧
      (z ∈ (hamiltonianGenerator L).complexifyL2.discreteSpectrum ↔
        star z ∈ (hamiltonianGenerator L).complexifyL2.discreteSpectrum) ∧
      (z ∈ (hamiltonianGenerator L).complexifyL2.discreteSpectrum ↔
        -star z ∈ (hamiltonianGenerator L).complexifyL2.discreteSpectrum) := by
  have hspec := fun ζ ↦ (hamiltonianGenerator_spectrum_fourfold_symm L ζ).1
  rw [← spectrum_complexifyL2_eq_complexify (hamiltonianGenerator L)] at hspec
  have hpt := fun ζ ↦ (hamiltonianGenerator_pointSpectrum_fourfold_symm L ζ).1
  have hker : ∀ ζ : ℂ,
      FiniteDimensional ℂ (LinearMap.ker ((hamiltonianGenerator L).complexifyL2.smulSub ζ)) ↔
        FiniteDimensional ℂ
          (LinearMap.ker ((hamiltonianGenerator L).complexifyL2.smulSub (-ζ))) := by
    have hdir : ∀ μ : ℂ,
        FiniteDimensional ℂ (LinearMap.ker ((hamiltonianGenerator L).complexifyL2.smulSub μ)) →
        FiniteDimensional ℂ
          (LinearMap.ker ((hamiltonianGenerator L).complexifyL2.smulSub (-μ))) := fun μ hfin ↦ by
      let Φ : LinearMap.ker ((hamiltonianGenerator L).complexifyL2.smulSub (-μ)) →ₗ[ℂ]
          LinearMap.ker ((hamiltonianGenerator L).complexifyL2.smulSub μ) :=
        { toFun := fun x ↦
            ⟨⟨flipSndC (x.1 : _), (flipSndC_mem_domain_iff L _).mpr x.1.2⟩, by
              have hx := LinearMap.mem_ker.mp x.2
              rw [LinearPMap.smulSub_apply, sub_eq_zero] at hx
              rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, sub_eq_zero,
                hamiltonianGenerator_complexifyL2_flipSndC]
              have hflip := congrArg flipSndC hx
              rw [map_smul, neg_smul] at hflip
              rw [← hflip, neg_neg]⟩
          map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (flipSndC.map_add _ _))
          map_smul' := fun c x ↦ Subtype.ext (Subtype.ext (flipSndC.map_smul c _)) }
      have hΦ_inj : Function.Injective Φ := fun x y hxy ↦ by
        apply Subtype.ext; apply Subtype.ext
        have h1 := congrArg (fun a ↦ flipSndC ((a.1 : _) : TricrystalEnergySpaceC)) hxy
        simpa [Φ, flipSndC_apply_flipSndC] using h1
      exact Module.Finite.of_injective Φ hΦ_inj
    exact fun ζ ↦ ⟨hdir ζ, fun h ↦ neg_neg ζ ▸ hdir (-ζ) h⟩
  have hneg : ∀ ζ : ℂ, ζ ∈ (hamiltonianGenerator L).complexifyL2.discreteSpectrum ↔
      -ζ ∈ (hamiltonianGenerator L).complexifyL2.discreteSpectrum := by
    have hdir : ∀ μ : ℂ, μ ∈ (hamiltonianGenerator L).complexifyL2.discreteSpectrum →
        -μ ∈ (hamiltonianGenerator L).complexifyL2.discreteSpectrum := fun μ hμ ↦ by
      refine ⟨(hspec μ).mp hμ.1, ?_, (hpt μ).mp hμ.2.2.1, (hker μ).mp hμ.2.2.2⟩
      obtain ⟨r, hr, hball⟩ := hμ.2.1
      refine ⟨r, hr, Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨Metric.mem_ball_self hr, (hspec μ).mp hμ.1⟩, fun w ⟨hw_ball, hw_spec⟩ ↦ ?_⟩⟩
      have hnb : -w ∈ Metric.ball μ r := by
        rw [Metric.mem_ball, dist_eq_norm] at hw_ball ⊢
        rwa [show -w - μ = -(w - -μ) by abel, norm_neg]
      have hns : -w ∈ (hamiltonianGenerator L).complexifyL2.spectrum :=
        (hspec (-w)).mpr (by rwa [neg_neg])
      have heq : -w = μ := Set.mem_singleton_iff.mp (hball ▸ ⟨hnb, hns⟩)
      exact neg_neg w ▸ congrArg Neg.neg heq
    exact fun ζ ↦ ⟨hdir ζ, fun h ↦ neg_neg ζ ▸ hdir (-ζ) h⟩
  have hconj := (conj_mem_discreteSpectrum_complexifyL2_iff (hamiltonianGenerator L) z).symm
  exact ⟨hneg z, hconj, hconj.trans (hneg (star z))⟩

/-- **Section 2 Remark (Four-fold symmetry of `σ_ess((J E)_ℂ)`)**: the non-discrete essential
spectrum of `(hamiltonianGenerator L).complexifyL2` is symmetric with respect to both axes. -/
theorem hamiltonianGenerator_nonDiscreteSpectrum_fourfold_symm
    (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2) (z : ℂ) :
    (z ∈ (hamiltonianGenerator L).complexifyL2.nonDiscreteSpectrum ↔
        -z ∈ (hamiltonianGenerator L).complexifyL2.nonDiscreteSpectrum) ∧
      (z ∈ (hamiltonianGenerator L).complexifyL2.nonDiscreteSpectrum ↔
        star z ∈ (hamiltonianGenerator L).complexifyL2.nonDiscreteSpectrum) ∧
      (z ∈ (hamiltonianGenerator L).complexifyL2.nonDiscreteSpectrum ↔
        -star z ∈ (hamiltonianGenerator L).complexifyL2.nonDiscreteSpectrum) := by
  have hspec := hamiltonianGenerator_spectrum_fourfold_symm L z
  rw [← spectrum_complexifyL2_eq_complexify (hamiltonianGenerator L)] at hspec
  have hdisc := hamiltonianGenerator_discreteSpectrum_fourfold_symm L z
  simp only [LinearPMap.mem_nonDiscreteSpectrum_iff]
  exact ⟨and_congr hspec.1 hdisc.1.not, and_congr hspec.2.1 hdisc.2.1.not,
    and_congr hspec.2.2 hdisc.2.2.not⟩

/-! ### 3. Closed-Graph `H¹`-Resolvent Bridge and `σ_ess((J E)_ℂ) ⊆ iℝ` -/

/-- Every tricrystal Schrödinger operator `T_λ + V` has domain inside `H¹(Y)`. -/
theorem tricrystalSchrodingerOp_domain_le_h1 (c : Fin 3 → ℝ) (lam : ℝ) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C) :
    (tricrystalSchrodingerOp c lam V hVm hVb).domain ≤
      LinearMap.range tricrystalH1ToL2CLM.toLinearMap := by
  rw [tricrystalSchrodingerOp_domain]
  intro x hx
  obtain ⟨u, _, rfl⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam x).mp hx
  refine ⟨tricrystalH2ToH1CLM u, ?_⟩
  rw [ContinuousLinearMap.coe_coe]
  ext j : 1
  rw [tricrystalH1ToL2CLM_apply, tricrystalH2ToH1CLM_apply, tricrystalH2ToL2CLM_apply,
    TauCeti.Wkp.halfLineH2ValueL_apply]

/-- Closed-graph `H¹`-resolvent criterion for `J E`: whenever `D(L) ⊆ H¹(Y)` and
`-z² ∈ ρ(L_ℂ)`, `z` lies in the resolvent set of `(hamiltonianGenerator L).complexifyL2` (and
hence of `(hamiltonianGenerator L).complexify`). -/
theorem hamiltonianGenerator_mem_resolventSet_of_neg_sq_mem_resolventSet
    (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2)
    (hdom : L.domain ≤ LinearMap.range tricrystalH1ToL2CLM.toLinearMap) (z : ℂ)
    (hw_res : -(z ^ 2) ∈ L.complexifyL2.resolventSet) :
    z ∈ (hamiltonianGenerator L).complexifyL2.resolventSet ∧
      z ∈ (hamiltonianGenerator L).complexify.resolventSet := by
  let ιC : TricrystalH1C →L[ℂ] TricrystalL2C := tricrystalH1ToL2CLM.complexifyL2
  let R₀ : TricrystalL2C →L[ℂ] TricrystalL2C := L.complexifyL2.resolvent (-(z ^ 2))
  have hι_inj : Function.Injective ιC := fun u v h ↦ by
    apply WithLp.ofLp_injective 2; apply Complexification.ext
    · exact injective_tricrystalH1ToL2CLM (by
        simpa only [ιC, ContinuousLinearMap.ofLp_complexifyL2_apply,
          ContinuousLinearMap.complexify_apply_re] using
          congrArg (fun w : TricrystalL2C ↦ w.ofLp.re) h)
    · exact injective_tricrystalH1ToL2CLM (by
        simpa only [ιC, ContinuousLinearMap.ofLp_complexifyL2_apply,
          ContinuousLinearMap.complexify_apply_im] using
          congrArg (fun w : TricrystalL2C ↦ w.ofLp.im) h)
  have hex_u : ∀ y : TricrystalL2C, ∃! u : TricrystalH1C, ιC u = R₀ y := fun y ↦ by
    have hy_dom := (L.mem_complexifyL2_domain _).mp (LinearPMap.resolvent_mem_domain hw_res y)
    obtain ⟨ur, hur⟩ := hdom hy_dom.1
    obtain ⟨ui, hui⟩ := hdom hy_dom.2
    rw [ContinuousLinearMap.coe_coe] at hur hui
    refine ⟨WithLp.toLp 2 ⟨ur, ui⟩, ?_, fun u₁ hu₁ ↦ hι_inj ?_⟩
    · apply WithLp.ofLp_injective 2; apply Complexification.ext
      · simpa [ιC] using hur
      · simpa [ιC] using hui
    · rw [hu₁]
      apply WithLp.ofLp_injective 2; apply Complexification.ext
      · simpa [ιC] using hur.symm
      · simpa [ιC] using hui.symm
  let uOf : TricrystalL2C → TricrystalH1C := fun y ↦ (hex_u y).exists.choose
  have huOf : ∀ y : TricrystalL2C, ιC (uOf y) = R₀ y := fun y ↦
    (hex_u y).exists.choose_spec
  let R_H1_lin : TricrystalL2C →ₗ[ℂ] TricrystalH1C :=
    { toFun := uOf
      map_add' := fun y₁ y₂ ↦ hι_inj <| by rw [map_add, huOf, huOf, huOf, map_add]
      map_smul' := fun a y ↦ hι_inj <| by
        rw [map_smul, RingHom.id_apply, huOf, huOf, map_smul] }
  let R_H1 : TricrystalL2C →L[ℂ] TricrystalH1C :=
    ContinuousLinearMap.ofSeqClosedGraph (g := R_H1_lin) fun u x y hux huy ↦ by
      have hι_lim : Filter.Tendsto (fun n ↦ ιC (R_H1_lin (u n))) Filter.atTop (𝓝 (ιC y)) :=
        (ιC.continuous.tendsto y).comp huy
      have hR₀_lim : Filter.Tendsto (fun n ↦ R₀ (u n)) Filter.atTop (𝓝 (R₀ x)) :=
        (R₀.continuous.tendsto x).comp hux
      have heq_fun : (fun n ↦ ιC (R_H1_lin (u n))) = fun n ↦ R₀ (u n) :=
        funext fun n ↦ huOf (u n)
      rw [heq_fun] at hι_lim
      exact hι_inj ((tendsto_nhds_unique hι_lim hR₀_lim).trans (huOf x).symm)
  have hR_H1 : ∀ y : TricrystalL2C, ιC (R_H1 y) = R₀ y := huOf
  let rhsCLM : TricrystalEnergySpaceC →L[ℂ] TricrystalL2C :=
    -(z • (ιC.comp energyFstC) + energySndC)
  let uCLM : TricrystalEnergySpaceC →L[ℂ] TricrystalH1C := R_H1.comp rhsCLM
  let v₁CLM : TricrystalEnergySpaceC →L[ℂ] TricrystalH1C := z • uCLM - energyFstC
  let R_E : TricrystalEnergySpaceC →L[ℂ] TricrystalEnergySpaceC :=
    energyInlC.comp uCLM + energyInrC.comp (ιC.comp v₁CLM)
  have hrhs_apply : ∀ y : TricrystalEnergySpaceC,
      rhsCLM y = -(z • ιC (energyFstC y) + energySndC y) := fun y ↦ by
    simp only [rhsCLM, neg_apply, add_apply, smul_apply, comp_apply]
  have hR_E_p₁ : ∀ w, energyFstC (R_E w) = uCLM w := fun w ↦ by
    change energyFstC (energyInlC (uCLM w) + energyInrC (ιC (v₁CLM w))) = uCLM w
    rw [map_add, ← comp_apply, energyFstC_inl, id_apply, ← comp_apply, energyFstC_inr,
      zero_apply, add_zero]
  have hR_E_p₂ : ∀ w, energySndC (R_E w) = ιC (v₁CLM w) := fun w ↦ by
    change energySndC (energyInlC (uCLM w) + energyInrC (ιC (v₁CLM w))) = ιC (v₁CLM w)
    rw [map_add, ← comp_apply, energySndC_inl, zero_apply, ← comp_apply, energySndC_inr,
      id_apply, zero_add]
  have hR_E_mem : ∀ w, R_E w ∈ (hamiltonianGenerator L).complexifyL2.domain := fun w ↦ by
    rw [LinearPMap.mem_complexifyL2_domain, hamiltonianGenerator_domain,
      mem_energyOpDomain_iff, mem_energyOpDomain_iff]
    have hu_mem := (L.mem_complexifyL2_domain _).mp
      (LinearPMap.resolvent_mem_domain hw_res (rhsCLM w))
    have hre₁ : (R_E w).ofLp.re.ofLp.1 = (uCLM w).ofLp.re := by
      simpa only [energyFstC_re] using
        congrArg (fun a : TricrystalH1C ↦ a.ofLp.re) (hR_E_p₁ w)
    have him₁ : (R_E w).ofLp.im.ofLp.1 = (uCLM w).ofLp.im := by
      simpa only [energyFstC_im] using
        congrArg (fun a : TricrystalH1C ↦ a.ofLp.im) (hR_E_p₁ w)
    have hre₂ : (R_E w).ofLp.re.ofLp.2 = tricrystalH1ToL2CLM (v₁CLM w).ofLp.re := by
      simpa only [energySndC_re, ιC, ContinuousLinearMap.ofLp_complexifyL2_apply,
        ContinuousLinearMap.complexify_apply_re] using
        congrArg (fun a : TricrystalL2C ↦ a.ofLp.re) (hR_E_p₂ w)
    have him₂ : (R_E w).ofLp.im.ofLp.2 = tricrystalH1ToL2CLM (v₁CLM w).ofLp.im := by
      simpa only [energySndC_im, ιC, ContinuousLinearMap.ofLp_complexifyL2_apply,
        ContinuousLinearMap.complexify_apply_im] using
        congrArg (fun a : TricrystalL2C ↦ a.ofLp.im) (hR_E_p₂ w)
    have hι_re : tricrystalH1ToL2CLM (uCLM w).ofLp.re = (R₀ (rhsCLM w)).ofLp.re := by
      simpa only [uCLM, comp_apply, ιC, ContinuousLinearMap.ofLp_complexifyL2_apply,
        ContinuousLinearMap.complexify_apply_re] using
        congrArg (fun a : TricrystalL2C ↦ a.ofLp.re) (hR_H1 (rhsCLM w))
    have hι_im : tricrystalH1ToL2CLM (uCLM w).ofLp.im = (R₀ (rhsCLM w)).ofLp.im := by
      simpa only [uCLM, comp_apply, ιC, ContinuousLinearMap.ofLp_complexifyL2_apply,
        ContinuousLinearMap.complexify_apply_im] using
        congrArg (fun a : TricrystalL2C ↦ a.ofLp.im) (hR_H1 (rhsCLM w))
    refine ⟨⟨?_, ⟨(v₁CLM w).ofLp.re, hre₂.symm⟩⟩, ⟨?_, ⟨(v₁CLM w).ofLp.im, him₂.symm⟩⟩⟩
    · rw [hre₁, hι_re]; exact hu_mem.1
    · rw [him₁, hι_im]; exact hu_mem.2
  have h_inv_left : ∀ x : (hamiltonianGenerator L).complexifyL2.domain,
      uCLM (z • (x : TricrystalEnergySpaceC) - (hamiltonianGenerator L).complexifyL2 x) =
        energyFstC (x : TricrystalEnergySpaceC) := fun x ↦ by
    set y := z • (x : TricrystalEnergySpaceC) - (hamiltonianGenerator L).complexifyL2 x
    have h1 : energyFstC y = z • energyFstC (x : TricrystalEnergySpaceC) -
        energyFstC ((hamiltonianGenerator L).complexifyL2 x) := by
      simp only [y, map_sub, map_smul]
    have h2 : energySndC y = z • energySndC (x : TricrystalEnergySpaceC) -
        energySndC ((hamiltonianGenerator L).complexifyL2 x) := by
      simp only [y, map_sub, map_smul]
    have hι1 : ιC (energyFstC y) =
        z • ιC (energyFstC (x : TricrystalEnergySpaceC)) -
          energySndC (x : TricrystalEnergySpaceC) := by
      rw [h1, map_sub, map_smul]
      dsimp only [ιC]
      rw [hamiltonianGenerator_complexifyL2_fst x]
    have hrhs_val : rhsCLM y =
        -(z ^ 2) • ιC (energyFstC (x : TricrystalEnergySpaceC)) -
          L.complexifyL2 ⟨ιC (energyFstC (x : TricrystalEnergySpaceC)),
            hamiltonianGenerator_complexifyL2_mem_L x⟩ := by
      rw [hrhs_apply, hι1, h2, hamiltonianGenerator_complexifyL2_snd x, smul_sub, smul_smul,
        ← sq, neg_smul]
      abel
    apply hι_inj
    change ιC (R_H1 (rhsCLM y)) = _
    rw [hR_H1, hrhs_val]
    exact LinearPMap.resolvent_smul_sub_apply hw_res
      ⟨ιC (energyFstC (x : TricrystalEnergySpaceC)), hamiltonianGenerator_complexifyL2_mem_L x⟩
  have hz_l2 : z ∈ (hamiltonianGenerator L).complexifyL2.resolventSet := by
    rw [LinearPMap.mem_resolventSet_iff]
    refine ⟨R_E, ⟨hR_E_mem, fun w ↦ energySpaceC_ext ?_ ?_, fun x ↦ energySpaceC_ext ?_ ?_⟩⟩
    · apply hι_inj
      rw [map_sub, map_smul, map_sub, map_smul, hR_E_p₁ w]
      dsimp only [ιC]
      rw [hamiltonianGenerator_complexifyL2_fst ⟨R_E w, hR_E_mem w⟩]
      change z • ιC (uCLM w) - energySndC (R_E w) = ιC (energyFstC w)
      rw [hR_E_p₂ w]
      have hv₁ : v₁CLM w = z • uCLM w - energyFstC w := by
        simp only [v₁CLM, sub_apply, smul_apply]
      rw [hv₁, map_sub, map_smul]
      abel
    · rw [map_sub, map_smul, hR_E_p₂ w,
        hamiltonianGenerator_complexifyL2_snd ⟨R_E w, hR_E_mem w⟩]
      have hι_u : ιC (uCLM w) = R₀ (rhsCLM w) := hR_H1 (rhsCLM w)
      have hsub_u :
          (⟨ιC (energyFstC (R_E w)),
              hamiltonianGenerator_complexifyL2_mem_L ⟨R_E w, hR_E_mem w⟩⟩ :
              L.complexifyL2.domain) =
            ⟨R₀ (rhsCLM w), LinearPMap.resolvent_mem_domain hw_res (rhsCLM w)⟩ := by
        apply Subtype.ext; dsimp only; rw [hR_E_p₁ w, hι_u]
      rw [hsub_u]
      have hres_eq := LinearPMap.apply_resolvent hw_res (rhsCLM w)
      dsimp only [R₀] at hres_eq ⊢
      rw [hres_eq]
      have hv₁ : v₁CLM w = z • uCLM w - energyFstC w := by
        simp only [v₁CLM, sub_apply, smul_apply]
      rw [hv₁, map_sub, map_smul, hι_u, hrhs_apply, smul_sub, smul_smul, ← sq, neg_smul]
      abel
    · rw [hR_E_p₁, h_inv_left x]
    · rw [hR_E_p₂]
      have hv₁ :
          v₁CLM (z • (x : TricrystalEnergySpaceC) - (hamiltonianGenerator L).complexifyL2 x) =
            z • uCLM (z • (x : TricrystalEnergySpaceC) - (hamiltonianGenerator L).complexifyL2 x) -
              energyFstC (z • (x : TricrystalEnergySpaceC) -
                (hamiltonianGenerator L).complexifyL2 x) := by
        simp only [v₁CLM, sub_apply, smul_apply]
      rw [hv₁, h_inv_left x]
      simp only [map_sub, map_smul, ιC, hamiltonianGenerator_complexifyL2_fst x]
      abel
  exact ⟨hz_l2, (mem_resolventSet_complexifyL2_iff_complexify (hamiltonianGenerator L) z).mp hz_l2⟩

/-- **Section 2 Remark**: when `D(L) ⊆ H¹(Y)` and `L_ℂ` is self-adjoint, every point in
`σ((J E)_ℂ)` lies on the union `iℝ ∪ ℝ` of the imaginary and real axes. -/
theorem hamiltonianGenerator_spectrum_subset_imag_union_real
    (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2)
    (hdom : L.domain ≤ LinearMap.range tricrystalH1ToL2CLM.toLinearMap)
    (hsa : IsSelfAdjoint L.complexifyL2) :
    ∀ z ∈ (hamiltonianGenerator L).complexify.spectrum, z.re = 0 ∨ z.im = 0 := by
  intro z hz
  have hsq : -(z ^ 2) ∈ L.complexifyL2.spectrum := by
    rw [LinearPMap.mem_spectrum_iff]
    intro hres
    exact (LinearPMap.mem_spectrum_iff _ _).mp hz
      (hamiltonianGenerator_mem_resolventSet_of_neg_sq_mem_resolventSet L hdom z hres).2
  have him : (-(z ^ 2)).im = 0 := hsa.spectrum_subset_im_eq_zero hsq
  have him' : -(z.re * z.im + z.im * z.re) = 0 := by
    simpa only [sq, Complex.neg_im, Complex.mul_im] using him
  have him'' : z.re * z.im = 0 := by linarith
  exact mul_eq_zero.mp him''

private lemma finiteDimensional_ker_hamiltonianGenerator
    (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2) (z : ℂ)
    (hfin : FiniteDimensional ℂ (LinearMap.ker (L.complexifyL2.smulSub (-(z ^ 2))))) :
    FiniteDimensional ℂ
      (LinearMap.ker ((hamiltonianGenerator L).complexifyL2.smulSub z)) := by
  have hι_inj : Function.Injective tricrystalH1ToL2CLM.complexifyL2 := fun u v h ↦ by
    apply WithLp.ofLp_injective 2; apply Complexification.ext
    · exact injective_tricrystalH1ToL2CLM (by
        simpa only [ContinuousLinearMap.ofLp_complexifyL2_apply,
          ContinuousLinearMap.complexify_apply_re] using
          congrArg (fun w : TricrystalL2C ↦ w.ofLp.re) h)
    · exact injective_tricrystalH1ToL2CLM (by
        simpa only [ContinuousLinearMap.ofLp_complexifyL2_apply,
          ContinuousLinearMap.complexify_apply_im] using
          congrArg (fun w : TricrystalL2C ↦ w.ofLp.im) h)
  let Φ : LinearMap.ker ((hamiltonianGenerator L).complexifyL2.smulSub z) →ₗ[ℂ]
      LinearMap.ker (L.complexifyL2.smulSub (-(z ^ 2))) :=
    { toFun := fun x ↦
        ⟨⟨tricrystalH1ToL2CLM.complexifyL2 (energyFstC x.1.1),
            hamiltonianGenerator_complexifyL2_mem_L x.1⟩, by
          have hx := LinearMap.mem_ker.mp x.2
          rw [LinearPMap.smulSub_apply, sub_eq_zero] at hx
          have h1 := congrArg energyFstC hx
          have h2 := congrArg energySndC hx
          rw [map_smul] at h1 h2
          have hι1 := congrArg tricrystalH1ToL2CLM.complexifyL2 h1
          rw [map_smul, hamiltonianGenerator_complexifyL2_fst] at hι1
          rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, sub_eq_add_neg,
            ← hamiltonianGenerator_complexifyL2_snd x.1]
          dsimp only
          rw [neg_smul, sq, ← smul_smul, hι1, h2, neg_add_cancel]⟩
      map_add' := fun a b ↦ Subtype.ext (Subtype.ext (by simp [map_add]))
      map_smul' := fun c a ↦ Subtype.ext (Subtype.ext (by simp [map_smul])) }
  have hΦ_inj : Function.Injective Φ := fun x y hxy ↦ by
    have hι_fst : tricrystalH1ToL2CLM.complexifyL2 (energyFstC x.1.1) =
        tricrystalH1ToL2CLM.complexifyL2 (energyFstC y.1.1) :=
      congrArg (fun a ↦ (a.1 : TricrystalL2C)) hxy
    have hfst_eq : energyFstC x.1.1 = energyFstC y.1.1 := hι_inj hι_fst
    have get_snd : ∀ v : LinearMap.ker ((hamiltonianGenerator L).complexifyL2.smulSub z),
        energySndC v.1.1 = z • tricrystalH1ToL2CLM.complexifyL2 (energyFstC v.1.1) := fun v ↦ by
      have hv := LinearMap.mem_ker.mp v.2
      rw [LinearPMap.smulSub_apply, sub_eq_zero] at hv
      have h1 := congrArg (fun a ↦ tricrystalH1ToL2CLM.complexifyL2 (energyFstC a)) hv
      rw [map_smul, map_smul, hamiltonianGenerator_complexifyL2_fst] at h1
      exact h1.symm
    have hsnd_eq : energySndC x.1.1 = energySndC y.1.1 := by
      rw [get_snd x, get_snd y, hfst_eq]
    exact Subtype.ext (Subtype.ext (energySpaceC_ext hfst_eq hsnd_eq))
  exact Module.Finite.of_injective Φ hΦ_inj

/-- **Section 2 Remark (`σ_ess(J E) ⊆ iℝ`)**: whenever `D(L) ⊆ H¹(Y)`, `L_ℂ` is self-adjoint,
and `σ_ess(L_ℂ) ⊆ [0, ∞)`, the non-discrete essential spectrum of
`(hamiltonianGenerator L).complexifyL2` is contained in the imaginary axis `iℝ`. -/
theorem hamiltonianGenerator_nonDiscreteSpectrum_subset_imag
    (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2)
    (hdom : L.domain ≤ LinearMap.range tricrystalH1ToL2CLM.toLinearMap)
    (hsa : IsSelfAdjoint L.complexifyL2)
    (hess : L.complexifyL2.nonDiscreteSpectrum ⊆ Complex.ofReal '' Ici (0 : ℝ)) :
    ∀ z ∈ (hamiltonianGenerator L).complexifyL2.nonDiscreteSpectrum, z.re = 0 := by
  intro z hz
  by_contra hz_re
  have hz_spec : z ∈ (hamiltonianGenerator L).complexify.spectrum := by
    rw [← spectrum_complexifyL2_eq_complexify]
    exact hz.1
  have hz_im : z.im = 0 :=
    (hamiltonianGenerator_spectrum_subset_imag_union_real L hdom hsa z hz_spec).resolve_left hz_re
  have hw_spec : -(z ^ 2) ∈ L.complexifyL2.spectrum := by
    rw [LinearPMap.mem_spectrum_iff]
    intro hres
    exact (LinearPMap.mem_spectrum_iff _ _).mp hz_spec
      (hamiltonianGenerator_mem_resolventSet_of_neg_sq_mem_resolventSet L hdom z hres).2
  have hw_eq : -(z ^ 2) = ((-(z.re ^ 2) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [sq, hz_im]
  have hw_not_ess : -(z ^ 2) ∉ L.complexifyL2.nonDiscreteSpectrum := by
    intro h
    obtain ⟨t, ht, hteq⟩ := hess h
    rw [hw_eq] at hteq
    have htre : t = -(z.re ^ 2) := Complex.ofReal_injective hteq
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    nlinarith [sq_pos_iff.mpr hz_re]
  have hw_disc : -(z ^ 2) ∈ L.complexifyL2.discreteSpectrum := by
    by_contra hnot
    exact hw_not_ess ⟨hw_spec, hnot⟩
  have hι_inj : Function.Injective tricrystalH1ToL2CLM.complexifyL2 := fun u v h ↦ by
    apply WithLp.ofLp_injective 2; apply Complexification.ext
    · exact injective_tricrystalH1ToL2CLM (by
        simpa only [ContinuousLinearMap.ofLp_complexifyL2_apply,
          ContinuousLinearMap.complexify_apply_re] using
          congrArg (fun w : TricrystalL2C ↦ w.ofLp.re) h)
    · exact injective_tricrystalH1ToL2CLM (by
        simpa only [ContinuousLinearMap.ofLp_complexifyL2_apply,
          ContinuousLinearMap.complexify_apply_im] using
          congrArg (fun w : TricrystalL2C ↦ w.ofLp.im) h)
  have hz_iso :
      ∃ r > 0, Metric.ball z r ∩ (hamiltonianGenerator L).complexifyL2.spectrum = {z} := by
    obtain ⟨δ, hδ, hball⟩ := hw_disc.2.1
    have hcont : Continuous (fun ζ : ℂ ↦ -(ζ ^ 2)) := (continuous_id.pow 2).neg
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := z)) δ hδ
    let r := min r₁ |z.re|
    have hr : 0 < r := lt_min hr₁ (abs_pos.mpr hz_re)
    refine ⟨r, hr, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨Metric.mem_ball_self hr, hz.1⟩, ?_⟩⟩
    rintro ζ ⟨hζ_ball, hζ_spec⟩
    have hζ_r₁ : dist ζ z < r₁ := (Metric.mem_ball.mp hζ_ball).trans_le (min_le_left _ _)
    have hsq_ball : -(ζ ^ 2) ∈ Metric.ball (-(z ^ 2)) δ := hball₁ hζ_r₁
    have hsq_spec : -(ζ ^ 2) ∈ L.complexifyL2.spectrum := by
      rw [LinearPMap.mem_spectrum_iff]
      intro hres
      exact (LinearPMap.mem_spectrum_iff _ _).mp hζ_spec
        (hamiltonianGenerator_mem_resolventSet_of_neg_sq_mem_resolventSet L hdom ζ hres).1
    have hsq_eq : -(ζ ^ 2) = -(z ^ 2) :=
      Set.mem_singleton_iff.mp (hball ▸ ⟨hsq_ball, hsq_spec⟩)
    have hmul : (ζ - z) * (ζ + z) = 0 := by linear_combination -hsq_eq
    rcases mul_eq_zero.mp hmul with hsub | hadd
    · exact sub_eq_zero.mp hsub
    · exfalso
      have hne : ζ = -z := eq_neg_of_add_eq_zero_left hadd
      have hzn : ‖z‖ = |z.re| := by
        conv_lhs => rw [show z = (z.re : ℂ) from Complex.ext rfl hz_im]
        rw [Complex.norm_real, Real.norm_eq_abs]
      have hdist : dist ζ z = 2 * |z.re| := by
        rw [hne, Complex.dist_eq, show -z - z = (-2 : ℂ) * z by ring, norm_mul,
          show ‖(-2 : ℂ)‖ = 2 by norm_num, hzn]
      have hlt : dist ζ z < |z.re| := (Metric.mem_ball.mp hζ_ball).trans_le (min_le_right _ _)
      linarith [abs_pos.mpr hz_re]
  have hz_pt : z ∈ (hamiltonianGenerator L).complexifyL2.pointSpectrum := by
    obtain ⟨ψ, hψ_ne, hψ_eig⟩ := (LinearPMap.mem_pointSpectrum_iff).mp hw_disc.2.2.1
    have hψ_dom := (L.mem_complexifyL2_domain _).mp ψ.2
    obtain ⟨ur, hur⟩ := hdom hψ_dom.1
    obtain ⟨ui, hui⟩ := hdom hψ_dom.2
    rw [ContinuousLinearMap.coe_coe] at hur hui
    let u : TricrystalH1C := WithLp.toLp 2 ⟨ur, ui⟩
    have hu_eq : tricrystalH1ToL2CLM.complexifyL2 u = (ψ : TricrystalL2C) := by
      apply WithLp.ofLp_injective 2; apply Complexification.ext <;>
        simp [u, ContinuousLinearMap.ofLp_complexifyL2_apply, hur, hui]
    let v : TricrystalH1C := z • u
    let w : TricrystalEnergySpaceC :=
      energyInlC u + energyInrC (tricrystalH1ToL2CLM.complexifyL2 v)
    have hw_fst : energyFstC w = u := by
      dsimp only [w]
      rw [map_add, ← comp_apply, energyFstC_inl, id_apply, ← comp_apply, energyFstC_inr,
        zero_apply, add_zero]
    have hw_snd : energySndC w = tricrystalH1ToL2CLM.complexifyL2 v := by
      dsimp only [w]
      rw [map_add, ← comp_apply, energySndC_inl, zero_apply, ← comp_apply, energySndC_inr,
        id_apply, zero_add]
    have hw_dom : w ∈ (hamiltonianGenerator L).complexifyL2.domain := by
      rw [LinearPMap.mem_complexifyL2_domain, hamiltonianGenerator_domain,
        mem_energyOpDomain_iff, mem_energyOpDomain_iff]
      have hre1 : w.ofLp.re.ofLp.1 = ur := by
        simpa [energyFstC_re, u] using congrArg (fun a : TricrystalH1C ↦ a.ofLp.re) hw_fst
      have him1 : w.ofLp.im.ofLp.1 = ui := by
        simpa [energyFstC_im, u] using congrArg (fun a : TricrystalH1C ↦ a.ofLp.im) hw_fst
      have hre2 : w.ofLp.re.ofLp.2 = tricrystalH1ToL2CLM v.ofLp.re := by
        simpa [energySndC_re, ContinuousLinearMap.ofLp_complexifyL2_apply,
          ContinuousLinearMap.complexify_apply_re] using
          congrArg (fun a : TricrystalL2C ↦ a.ofLp.re) hw_snd
      have him2 : w.ofLp.im.ofLp.2 = tricrystalH1ToL2CLM v.ofLp.im := by
        simpa [energySndC_im, ContinuousLinearMap.ofLp_complexifyL2_apply,
          ContinuousLinearMap.complexify_apply_im] using
          congrArg (fun a : TricrystalL2C ↦ a.ofLp.im) hw_snd
      exact ⟨⟨hre1 ▸ hur ▸ hψ_dom.1, ⟨v.ofLp.re, hre2.symm⟩⟩,
        ⟨him1 ▸ hui ▸ hψ_dom.2, ⟨v.ofLp.im, him2.symm⟩⟩⟩
    have hw_ne : w ≠ 0 := fun h0 ↦ hψ_ne <| by
      rw [← hu_eq]
      have hu0 : u = 0 := by rw [← hw_fst, h0, map_zero]
      rw [hu0, map_zero]
    refine ⟨⟨w, hw_dom⟩, hw_ne, energySpaceC_ext ?_ ?_⟩
    · apply hι_inj
      rw [hamiltonianGenerator_complexifyL2_fst ⟨w, hw_dom⟩, map_smul, hw_fst, hw_snd]
    · rw [hamiltonianGenerator_complexifyL2_snd ⟨w, hw_dom⟩, map_smul, hw_snd]
      have hsub_u :
          (⟨tricrystalH1ToL2CLM.complexifyL2 (energyFstC w),
              hamiltonianGenerator_complexifyL2_mem_L ⟨w, hw_dom⟩⟩ : L.complexifyL2.domain) =
            ψ := Subtype.ext (show tricrystalH1ToL2CLM.complexifyL2 (energyFstC w) = ψ.1 by
              rw [hw_fst, hu_eq])
      rw [hsub_u, hψ_eig, ← hu_eq]
      dsimp only [v]
      rw [map_smul, smul_smul, ← sq, neg_smul, neg_neg]
  have hz_fin : FiniteDimensional ℂ
      (LinearMap.ker ((hamiltonianGenerator L).complexifyL2.smulSub z)) :=
    finiteDimensional_ker_hamiltonianGenerator L z hw_disc.2.2.2
  exact hz.2 ⟨hz.1, hz_iso, hz_pt, hz_fin⟩

/-- **Section 2 Remark (`σ_ess(J E) ⊆ iℝ` under `(S₂)`–`(S₃)`)**: if `D(L) ⊆ H¹(Y)`, `L_ℂ` is
self-adjoint with Morse index `1`, and `σ(L_ℂ) ⊆ {λ₀} ∪ [r₀, ∞)` (`λ₀ < 0 < r₀`), then
`L_ℂ.nonDiscreteSpectrum ⊆ [0, ∞)` and `σ_ess((J E)_ℂ) ⊆ iℝ`. -/
theorem hamiltonianGenerator_nonDiscreteSpectrum_subset_imag_of_morseIndex_one
    (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2)
    (hdom : L.domain ≤ LinearMap.range tricrystalH1ToL2CLM.toLinearMap)
    (hS₂ : IsSelfAdjoint L.complexifyL2) (hS₃_morse : HasMorseIndex L.complexifyL2 hS₂ 1)
    {lam₀ r₀ : ℝ} (hlam : lam₀ < 0) (hr₀ : 0 < r₀)
    (hspec_sub : L.complexifyL2.spectrum ⊆ {(lam₀ : ℂ)} ∪ Complex.ofReal '' Ici r₀) :
    L.complexifyL2.nonDiscreteSpectrum ⊆ Complex.ofReal '' Ici (0 : ℝ) ∧
      ∀ z ∈ (hamiltonianGenerator L).complexifyL2.nonDiscreteSpectrum, z.re = 0 := by
  have hess : L.complexifyL2.nonDiscreteSpectrum ⊆ Complex.ofReal '' Ici (0 : ℝ) := by
    intro w hw
    rcases hspec_sub hw.1 with rfl | ⟨t, ht, rfl⟩
    · exfalso
      have hspec_mem : (lam₀ : ℂ) ∈ L.complexifyL2.spectrum := hw.1
      obtain ⟨ψ₀, hψ₀_dom, hψ₀_norm, hψ₀_eig, horth⟩ :=
        exists_eigenvector_of_morseIndex_one hS₂ hS₃_morse hlam hr₀ hspec_mem hspec_sub
      have hlam_iso :
          ∃ r > 0, Metric.ball (lam₀ : ℂ) r ∩ L.complexifyL2.spectrum = {(lam₀ : ℂ)} := by
        refine ⟨r₀ - lam₀, by linarith, Set.eq_singleton_iff_unique_mem.mpr
          ⟨⟨Metric.mem_ball_self (by linarith), hspec_mem⟩, fun ζ ⟨hζ_ball, hζ_spec⟩ ↦ ?_⟩⟩
        rcases hspec_sub hζ_spec with h0 | ⟨t, ht, rfl⟩
        · exact h0
        · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs] at hζ_ball
          linarith [(abs_lt.mp hζ_ball).2, mem_Ici.mp ht]
      let ψℂ : TricrystalL2C := WithLp.toLp 2 (Complexification.ofReal ψ₀)
      have hψℂ_dom : ψℂ ∈ L.complexifyL2.domain :=
        (L.mem_complexifyL2_domain _).mpr (by simpa [ψℂ] using hψ₀_dom)
      have hψℂ_ne : ψℂ ≠ 0 := fun h0 ↦ by
        have hn := congrArg norm h0
        rw [norm_zero, WithLp.complexification_norm_toLp_ofReal, hψ₀_norm] at hn
        exact one_ne_zero hn
      have hψℂ_eig : L.complexifyL2 ⟨ψℂ, hψℂ_dom⟩ = (lam₀ : ℂ) • ψℂ := by
        rw [LinearPMap.complexifyL2_ofReal L ⟨ψ₀, hψ₀_dom⟩, hψ₀_eig]
        apply WithLp.ofLp_injective 2
        ext <;> simp [ψℂ, WithLp.ofLp_smul]
      have hlam_pt : (lam₀ : ℂ) ∈ L.complexifyL2.pointSpectrum :=
        ⟨⟨ψℂ, hψℂ_dom⟩, hψℂ_ne, hψℂ_eig⟩
      have hreal_eig_span : ∀ (u : L.domain), L u = lam₀ • (u : TricrystalL2) →
          (u : TricrystalL2) = ⟪(u : TricrystalL2), ψ₀⟫_ℝ • ψ₀ := fun u hu_eig ↦ by
        let t := ⟪(u : TricrystalL2), ψ₀⟫_ℝ
        have hy_dom : (u : TricrystalL2) - t • ψ₀ ∈ L.domain :=
          L.domain.sub_mem u.2 (L.domain.smul_mem t hψ₀_dom)
        let y : L.domain := ⟨(u : TricrystalL2) - t • ψ₀, hy_dom⟩
        have hy_orth : ⟪(y : TricrystalL2), ψ₀⟫_ℝ = 0 := by
          change ⟪(u : TricrystalL2) - t • ψ₀, ψ₀⟫_ℝ = 0
          rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hψ₀_norm, one_pow,
            mul_one, starRingEnd_apply, star_trivial, sub_self]
        have hy_eig : L y = lam₀ • (y : TricrystalL2) := by
          have hy_sub : y = u - t • ⟨ψ₀, hψ₀_dom⟩ := Subtype.ext rfl
          rw [hy_sub, L.map_sub, L.map_smul, hu_eig, hψ₀_eig, Submodule.coe_sub,
            Submodule.coe_smul, smul_sub, smul_comm]
        have hgap := horth y hy_orth
        rw [hy_eig, inner_smul_right, real_inner_self_eq_norm_sq] at hgap
        have hnorm0 : ‖(y : TricrystalL2)‖ = 0 := by
          by_contra hne
          have hpos : 0 < ‖(y : TricrystalL2)‖ ^ 2 :=
            sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))
          linarith [mul_lt_mul_of_pos_right (hlam.trans hr₀) hpos]
        exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
      have hlam_fin :
          FiniteDimensional ℂ (LinearMap.ker (L.complexifyL2.smulSub (lam₀ : ℂ))) := by
        let Φ : LinearMap.ker (L.complexifyL2.smulSub (lam₀ : ℂ)) →ₗ[ℂ] ℂ :=
          { toFun := fun x ↦ ⟪ψℂ, (x.1 : TricrystalL2C)⟫_ℂ
            map_add' := fun a b ↦ inner_add_right _ _ _
            map_smul' := fun c a ↦ inner_smul_right _ _ _ }
        have hΦ_inj : Function.Injective Φ := by
          intro a b hab
          set d := (a.1 : TricrystalL2C) - (b.1 : TricrystalL2C)
          have hd_dom : d ∈ L.complexifyL2.domain := (a - b).1.2
          have hd_eig : L.complexifyL2 ⟨d, hd_dom⟩ = (lam₀ : ℂ) • d := by
            have hd' := LinearMap.mem_ker.mp (a - b).2
            rw [LinearPMap.smulSub_apply, sub_eq_zero] at hd'
            exact hd'.symm
          have hd_dom' := (L.mem_complexifyL2_domain _).mp hd_dom
          have hre_eig : L ⟨d.ofLp.re, hd_dom'.1⟩ = lam₀ • d.ofLp.re := by
            have hr := congrArg (fun q : TricrystalL2C ↦ q.ofLp.re) hd_eig
            simpa [LinearPMap.complexifyL2_apply_re, Complexification.smul_re] using hr
          have him_eig : L ⟨d.ofLp.im, hd_dom'.2⟩ = lam₀ • d.ofLp.im := by
            have hi := congrArg (fun q : TricrystalL2C ↦ q.ofLp.im) hd_eig
            simpa [LinearPMap.complexifyL2_apply_im, Complexification.smul_im] using hi
          have hd_re := hreal_eig_span ⟨d.ofLp.re, hd_dom'.1⟩ hre_eig
          have hd_im := hreal_eig_span ⟨d.ofLp.im, hd_dom'.2⟩ him_eig
          let c : ℂ := ⟨⟪d.ofLp.re, ψ₀⟫_ℝ, ⟪d.ofLp.im, ψ₀⟫_ℝ⟩
          have hd_eq : d = c • ψℂ := by
            apply WithLp.ofLp_injective 2; apply Complexification.ext
            · simpa [ψℂ, WithLp.ofLp_smul, Complexification.smul_re] using hd_re
            · simpa [ψℂ, WithLp.ofLp_smul, Complexification.smul_im] using hd_im
          have hinner0 : ⟪ψℂ, d⟫_ℂ = 0 := by
            dsimp only [d]
            rw [inner_sub_right]
            exact sub_eq_zero.mpr hab
          have hψ_self : ⟪ψℂ, ψℂ⟫_ℂ = 1 := by
            rw [inner_self_eq_norm_sq_to_K, WithLp.complexification_norm_toLp_ofReal, hψ₀_norm]
            norm_num
          have hc0 : c = 0 := by
            rw [hd_eq, inner_smul_right, hψ_self, mul_one] at hinner0
            exact hinner0
          have hd0 : d = 0 := by rw [hd_eq, hc0, zero_smul]
          exact Subtype.ext (Subtype.ext (sub_eq_zero.mp hd0))
        exact Module.Finite.of_injective Φ hΦ_inj
      exact hw.2 ⟨hspec_mem, hlam_iso, hlam_pt, hlam_fin⟩
    · exact ⟨t, (mem_Ici.mp ht).trans' hr₀.le, rfl⟩
  exact ⟨hess, hamiltonianGenerator_nonDiscreteSpectrum_subset_imag L hdom hS₂ hess⟩

/-! ### 4. Spectral Stability and Instability Equivalences (Section 2 Remark) -/

/-- **Section 2 Remark (Spectral stability equivalence)**: when `D(L) ⊆ H¹(Y)`, `L_ℂ` is
self-adjoint, and `σ_ess(L_ℂ) ⊆ [0, ∞)`, `hamiltonianGenerator L` is spectrally stable
(`σ((J E)_ℂ) ⊆ iℝ`) if and only if its discrete spectrum `σ_pt((J E)_ℂ)` lies in `iℝ`
(equivalently, if and only if its point spectrum lies in `iℝ`). -/
theorem hamiltonianGenerator_isSpectrallyStable_iff
    (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2)
    (hdom : L.domain ≤ LinearMap.range tricrystalH1ToL2CLM.toLinearMap)
    (hsa : IsSelfAdjoint L.complexifyL2)
    (hess : L.complexifyL2.nonDiscreteSpectrum ⊆ Complex.ofReal '' Ici (0 : ℝ)) :
    (IsSpectrallyStable (hamiltonianGenerator L) ↔
        ∀ z ∈ (hamiltonianGenerator L).complexifyL2.discreteSpectrum, z.re = 0) ∧
      (IsSpectrallyStable (hamiltonianGenerator L) ↔
        ∀ z ∈ (hamiltonianGenerator L).complexifyL2.pointSpectrum, z.re = 0) := by
  have hess_im := hamiltonianGenerator_nonDiscreteSpectrum_subset_imag L hdom hsa hess
  have hdisc : IsSpectrallyStable (hamiltonianGenerator L) ↔
      ∀ z ∈ (hamiltonianGenerator L).complexifyL2.discreteSpectrum, z.re = 0 := by
    constructor
    · intro hstab z hz
      apply hstab z
      rw [← spectrum_complexifyL2_eq_complexify]
      exact (hamiltonianGenerator L).complexifyL2.discreteSpectrum_subset_spectrum hz
    · intro hd z hz
      rw [← spectrum_complexifyL2_eq_complexify,
        ← (hamiltonianGenerator L).complexifyL2.discreteSpectrum_union_nonDiscreteSpectrum] at hz
      rcases hz with h | h
      · exact hd z h
      · exact hess_im z h
  have hpt : IsSpectrallyStable (hamiltonianGenerator L) ↔
      ∀ z ∈ (hamiltonianGenerator L).complexifyL2.pointSpectrum, z.re = 0 := by
    refine ⟨fun hstab z hz ↦ hstab z ?_, fun hp ↦ hdisc.mpr fun z hz ↦
      hp z ((hamiltonianGenerator L).complexifyL2.discreteSpectrum_subset_pointSpectrum hz)⟩
    rw [← spectrum_complexifyL2_eq_complexify]
    exact (hamiltonianGenerator L).complexifyL2.pointSpectrum_subset_spectrum hz
  exact ⟨hdisc, hpt⟩

/-- **Section 2 Remark (Spectral instability equivalence)**: when `D(L) ⊆ H¹(Y)`, `L_ℂ` is
self-adjoint, and `σ_ess(L_ℂ) ⊆ [0, ∞)`, `hamiltonianGenerator L` is spectrally unstable if and
only if its discrete spectrum `σ_pt((J E)_ℂ)` (equivalently, its point spectrum) contains an
eigenvalue with `0 < z.re`. -/
theorem hamiltonianGenerator_isSpectrallyUnstable_iff
    (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2)
    (hdom : L.domain ≤ LinearMap.range tricrystalH1ToL2CLM.toLinearMap)
    (hsa : IsSelfAdjoint L.complexifyL2)
    (hess : L.complexifyL2.nonDiscreteSpectrum ⊆ Complex.ofReal '' Ici (0 : ℝ)) :
    (IsSpectrallyUnstable (hamiltonianGenerator L) ↔
        ∃ z ∈ (hamiltonianGenerator L).complexifyL2.discreteSpectrum, 0 < z.re) ∧
      (IsSpectrallyUnstable (hamiltonianGenerator L) ↔
        ∃ z ∈ (hamiltonianGenerator L).complexifyL2.pointSpectrum, 0 < z.re) := by
  have heq := hamiltonianGenerator_isSpectrallyStable_iff L hdom hsa hess
  have hdisc : IsSpectrallyUnstable (hamiltonianGenerator L) ↔
      ∃ z ∈ (hamiltonianGenerator L).complexifyL2.discreteSpectrum, 0 < z.re := by
    change (¬ IsSpectrallyStable (hamiltonianGenerator L)) ↔ _
    rw [heq.1]
    simp only [not_forall, exists_prop]
    constructor
    · rintro ⟨z, hz, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨-z, (hamiltonianGenerator_discreteSpectrum_fourfold_symm L z).1.mp hz, ?_⟩
        simpa using neg_pos.mpr hlt
      · exact ⟨z, hz, hgt⟩
    · rintro ⟨z, hz, hpos⟩
      exact ⟨z, hz, hpos.ne'⟩
  have hpt : IsSpectrallyUnstable (hamiltonianGenerator L) ↔
      ∃ z ∈ (hamiltonianGenerator L).complexifyL2.pointSpectrum, 0 < z.re := by
    refine ⟨fun hu ↦ ?_, fun ⟨z, hz, hpos⟩ ↦ fun hstab ↦ ?_⟩
    · obtain ⟨z, hz, hpos⟩ := hdisc.mp hu
      exact ⟨z, (hamiltonianGenerator L).complexifyL2.discreteSpectrum_subset_pointSpectrum hz,
        hpos⟩
    · exact hpos.ne' ((heq.2.mp hstab) z hz)
  exact ⟨hdisc, hpt⟩

end Papers.arxiv_2104_09911

end
