/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javiera Barrera, Eduardo Moreno, Gonzalo
   Muñoz, "Convex envelopes for ray-concave functions", arXiv:2105.03532 (v1),
   https://arxiv.org/abs/2105.03532, DOI: https://doi.org/10.1007/s11590-022-01852-2. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03532.Regions
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Deriv

/-!
# Regionwise Convexity, Gradient Formula, and Local Midpoint Convexity

First-order and regionwise calculus for `raySecant P f` over the conical facet subdivision
`fullDimRegions P` of a full-dimensional convex polytope `P`:

* **Regionwise convexity (Lemma 1)**: `convexOn_raySecant_of_mem_fullDimRegions`.
* **Interior differentiability and gradient formula (Lemma 2)**:
  `exists_hasGradientAt_raySecant_of_mem_interior_regionOrigin`,
  `hasGradientAt_raySecant_of_mem_interior_regionOrigin`,
  `exists_hasGradientAt_raySecant_of_mem_interior_regionPair`,
  `hasGradientAt_raySecant_of_mem_interior_regionPair`, and
  `hasGradientAt_raySecant_of_mem_interior_fullDimRegions`.
* **Local midpoint convexity across adjacent regions**:
  `local_midpoint_raySecant_of_regions`, proving midpoint convexity along any direction `d` near
  any interior point `v ∈ interior P \ {0}` from regionwise convexity and continuous extensions of
  the Lemma 2 gradients.

## Main declarations

* `Papers.arxiv_2105_03532.IsPositivelyHomogeneousOn.mono`,
  `Papers.arxiv_2105_03532.IsPositivelyHomogeneousOn.congr`
* `Papers.arxiv_2105_03532.convexOn_raySecant_of_mem_fullDimRegions`
* `Papers.arxiv_2105_03532.exists_hasGradientAt_raySecant_of_mem_interior_regionOrigin`,
  `Papers.arxiv_2105_03532.hasGradientAt_raySecant_of_mem_interior_regionOrigin`,
  `Papers.arxiv_2105_03532.exists_hasGradientAt_raySecant_of_mem_interior_regionPair`,
  `Papers.arxiv_2105_03532.hasGradientAt_raySecant_of_mem_interior_regionPair`,
  `Papers.arxiv_2105_03532.hasGradientAt_raySecant_of_mem_interior_fullDimRegions`
* `Papers.arxiv_2105_03532.local_midpoint_raySecant_of_regions`

## Source correspondence

Corresponds to `ConvexEnvelopesReliability_arxiv.tex`
(`arXiv:2105.03532v1`), Sections 3.1–3.2:
* Section 3.1, Lemma 1 (lines 406–513): `convexOn_raySecant_of_mem_fullDimRegions`.
* Section 3.1, Lemma 2 (`\label{lemma:gradient}`, lines 517–645):
  `exists_hasGradientAt_raySecant_of_mem_interior_regionOrigin`,
  `hasGradientAt_raySecant_of_mem_interior_regionOrigin`,
  `exists_hasGradientAt_raySecant_of_mem_interior_regionPair`,
  `hasGradientAt_raySecant_of_mem_interior_regionPair`,
  `hasGradientAt_raySecant_of_mem_interior_fullDimRegions` (generalizing line 518 by dropping
  the unneeded `B ⊆ ℝ^n_+` restriction so all results hold on arbitrary polytopes `P` in any
  finite-dimensional real inner product space).
* Section 3.2, local midpoint inequality `(4)` inside the proof of Lemma 3 (lines 671–749):
  `local_midpoint_raySecant_of_regions`.

## Formalization notes

To cover functions nondifferentiable at the origin such as the reliability example
(`Papers.arxiv_2105_03532.example_prob_not_differentiable_at_zero`), Lemma 2 and
`local_midpoint_raySecant_of_regions` relax `ContDiffOn ℝ 1 f P` to `ContinuousOn f P` and
`ContDiffOn ℝ 1 f (P \ {0})`.
-/

public section

namespace Papers.arxiv_2105_03532

open Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

section Helpers

/-- Restricting positive homogeneity to a subset `Q ⊆ P`. -/
theorem IsPositivelyHomogeneousOn.mono {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P Q : Set E} {f : E → ℝ} (hf : IsPositivelyHomogeneousOn P f) (hQP : Q ⊆ P) :
    IsPositivelyHomogeneousOn Q f :=
  fun v hvQ t ht htv ↦ hf v (hQP hvQ) t ht (hQP htv)

/-- Transferring positive homogeneity along pointwise equality on `P`. -/
theorem IsPositivelyHomogeneousOn.congr {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} {f g : E → ℝ} (hf : IsPositivelyHomogeneousOn P f) (heq : Set.EqOn f g P) :
    IsPositivelyHomogeneousOn P g := fun v hvP t ht htvP ↦ by
  rw [← heq htvP, ← heq hvP]
  exact hf v hvP t ht htvP

end Helpers

/-! ### 1. Lemma 1: Regionwise Convexity -/

section Lemma1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma mem_regionPair_of_pos_smul_mem {P F₁ F₂ : Set E} (hP : Convex.IsPolytope P)
    {v : E} (hvB : v ∈ regionPair P F₁ F₂) {s : ℝ} (hs : 0 < s) (hsvP : s • v ∈ P) :
    s • v ∈ regionPair P F₁ F₂ := by
  obtain ⟨hvP, hvne, hv₁, hv₂⟩ := mem_regionPair_iff.mp hvB
  have hsvne : s • v ≠ 0 := smul_ne_zero hs.ne' hvne
  have hne : (rayScalarSet P v).Nonempty := ⟨1, one_mem_rayScalarSet hvP⟩
  refine mem_regionPair_iff.mpr ⟨hsvP, hsvne, ?_, ?_⟩
  · rwa [rayEntry_smul_pos hP.isCompact hvne hne hs]
  · rwa [rayExit_smul_pos hP.isCompact hvne hne hs]

private lemma convexOn_raySecant_of_mem_regionOrigin {P F : Set E}
    (hP : Convex.IsPolytope P) (h0 : (0 : E) ∈ P) (hF : Convex.IsFacet P F)
    {f : E → ℝ} (hf_facet : ConvexOn ℝ F f)
    (hB_int : (interior (regionOrigin P F)).Nonempty)
    (hghom : IsPositivelyHomogeneousOn (regionOrigin P F) (raySecant P f)) :
    ConvexOn ℝ (regionOrigin P F) (raySecant P f) := by
  have hBmem : regionOrigin P F ∈ fullDimRegions P := by
    rw [fullDimRegions_of_zero_mem h0]; exact ⟨F, hF, rfl, hB_int⟩
  have hconvB : Convex ℝ (regionOrigin P F) := convex_of_mem_fullDimRegions hP hBmem
  obtain ⟨a, ha, -⟩ := existsUnique_isOutHyperplaneVec_of_interior_regionOrigin hP h0 hF hB_int
  have h0B : (0 : E) ∈ regionOrigin P F := mem_regionOrigin_iff.mpr ⟨h0, Or.inl rfl⟩
  have hf0 : f 0 = 0 := by simpa using hghom.map_zero h0B
  have hg_formula : ∀ x ∈ regionOrigin P F,
      raySecant P f x = ⟪a, x⟫ * f (⟪a, x⟫⁻¹ • x) := fun x hxB ↦ by
    rw [raySecant_eq_of_mem_regionOrigin hP h0 ha f hxB, hf0, mul_zero, zero_add]
  refine ⟨hconvB, fun v hvB w hwB lam mu hlam hmu hsum ↦ ?_⟩
  have hmu_eq : mu = 1 - lam := by linarith
  subst hmu_eq
  by_cases hlam0 : lam = 0
  · simp [hlam0]
  by_cases hlam1 : lam = 1
  · simp [hlam1]
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
  have h1lam_pos : 0 < 1 - lam := lt_of_le_of_ne hmu fun h ↦ hlam1 (by linarith)
  by_cases hv0 : v = 0
  · subst hv0
    by_cases hw0 : w = 0
    · subst hw0; simp [raySecant_zero, hf0]
    · have hz_eq : lam • (0 : E) + (1 - lam) • w = (1 - lam) • w := by simp
      have hzB : (1 - lam) • w ∈ regionOrigin P F :=
        hz_eq ▸ hconvB hvB hwB hlam hmu (by ring)
      rw [hz_eq, hghom w hwB (1 - lam) h1lam_pos hzB, raySecant_zero, hf0]
      simp [smul_eq_mul]
  by_cases hw0 : w = 0
  · subst hw0
    have hz_eq : lam • v + (1 - lam) • (0 : E) = lam • v := by simp
    have hzB : lam • v ∈ regionOrigin P F :=
      hz_eq ▸ hconvB hvB hwB hlam hmu (by ring)
    rw [hz_eq, hghom v hvB lam hlam_pos hzB, raySecant_zero, hf0]
    simp [smul_eq_mul]
  have hvF : rayExit P v ∈ F := ((mem_regionOrigin_iff.mp hvB).2.resolve_left hv0).2
  have hwF : rayExit P w ∈ F := ((mem_regionOrigin_iff.mp hwB).2.resolve_left hw0).2
  have hav_pos : 0 < ⟪a, v⟫ := ha.inner_pos_of_mem_rayExit hvF
  have haw_pos : 0 < ⟪a, w⟫ := ha.inner_pos_of_mem_rayExit hwF
  set z : E := lam • v + (1 - lam) • w
  have hzB : z ∈ regionOrigin P F := hconvB hvB hwB hlam hmu (by ring)
  have haz_eq : ⟪a, z⟫ = lam * ⟪a, v⟫ + (1 - lam) * ⟪a, w⟫ := by
    simp only [z, inner_add_right, inner_smul_right]
  have haz_pos : 0 < ⟪a, z⟫ := by rw [haz_eq]; nlinarith
  have hz0 : z ≠ 0 := fun hz_eq ↦ by rw [hz_eq, inner_zero_right] at haz_pos; linarith
  have hzF : rayExit P z ∈ F := ((mem_regionOrigin_iff.mp hzB).2.resolve_left hz0).2
  let ρ : ℝ := lam * ⟪a, v⟫ / ⟪a, z⟫
  let σ : ℝ := (1 - lam) * ⟪a, w⟫ / ⟪a, z⟫
  have hρ0 : 0 ≤ ρ := div_nonneg (mul_nonneg hlam hav_pos.le) haz_pos.le
  have hσ0 : 0 ≤ σ := div_nonneg (mul_nonneg hmu haw_pos.le) haz_pos.le
  have hρσ : ρ + σ = 1 := by dsimp [ρ, σ]; field_simp [haz_pos.ne']; linarith [haz_eq]
  have hz_comb : ⟪a, z⟫⁻¹ • z = ρ • (⟪a, v⟫⁻¹ • v) + σ • (⟪a, w⟫⁻¹ • w) := by
    have hz_def : ⟪a, z⟫⁻¹ • z = (⟪a, z⟫⁻¹ * lam) • v + (⟪a, z⟫⁻¹ * (1 - lam)) • w := by
      dsimp only [z]; rw [smul_add, smul_smul, smul_smul]
    rw [hz_def, smul_smul, smul_smul]
    congr 1 <;> congr 1
    · dsimp [ρ]; field_simp [haz_pos.ne', hav_pos.ne']
    · dsimp [σ]; field_simp [haz_pos.ne', haw_pos.ne']
  have hv_memF : ⟪a, v⟫⁻¹ • v ∈ F := by rwa [← ha.rayExit_eq_inv_inner_smul hvF]
  have hw_memF : ⟪a, w⟫⁻¹ • w ∈ F := by rwa [← ha.rayExit_eq_inv_inner_smul hwF]
  have hconv_in := hf_facet.2 hv_memF hw_memF hρ0 hσ0 hρσ
  rw [← hz_comb] at hconv_in
  rw [hg_formula z hzB, hg_formula v hvB, hg_formula w hwB]
  calc
    ⟪a, z⟫ * f (⟪a, z⟫⁻¹ • z)
        ≤ ⟪a, z⟫ * (ρ * f (⟪a, v⟫⁻¹ • v) + σ * f (⟪a, w⟫⁻¹ • w)) :=
          mul_le_mul_of_nonneg_left hconv_in haz_pos.le
    _ = lam * (⟪a, v⟫ * f (⟪a, v⟫⁻¹ • v)) + (1 - lam) * (⟪a, w⟫ * f (⟪a, w⟫⁻¹ • w)) := by
        dsimp [ρ, σ]; field_simp [haz_pos.ne']

private lemma convexOn_raySecant_of_mem_regionPair {P F₁ F₂ : Set E}
    (hP : Convex.IsPolytope P) (h0 : (0 : E) ∉ P)
    (hF₁ : Convex.IsFacet P F₁) (hF₂ : Convex.IsFacet P F₂)
    {f : E → ℝ} (hf₁ : ConvexOn ℝ F₁ f) (hf₂ : ConvexOn ℝ F₂ f)
    (hB_int : (interior (regionPair P F₁ F₂)).Nonempty)
    (hghom : IsPositivelyHomogeneousOn (regionPair P F₁ F₂) (raySecant P f)) :
    ConvexOn ℝ (regionPair P F₁ F₂) (raySecant P f) := by
  have hBmem : regionPair P F₁ F₂ ∈ fullDimRegions P := by
    rw [fullDimRegions_of_zero_notMem h0]; exact ⟨F₁, F₂, hF₁, hF₂, rfl, hB_int⟩
  have hconvB : Convex ℝ (regionPair P F₁ F₂) := convex_of_mem_fullDimRegions hP hBmem
  obtain ⟨aIn, haIn, -⟩ :=
    existsUnique_isInHyperplaneVec_of_interior_regionPair hP h0 hF₁ hB_int
  obtain ⟨aOut, haOut, -⟩ :=
    existsUnique_isOutHyperplaneVec_of_interior_regionPair hP hF₂ hB_int
  refine ⟨hconvB, fun v hvB w hwB lam mu hlam hmu hsum ↦ ?_⟩
  have hmu_eq : mu = 1 - lam := by linarith
  subst hmu_eq
  set z : E := lam • v + (1 - lam) • w
  have hzB : z ∈ regionPair P F₁ F₂ := hconvB hvB hwB hlam hmu (by ring)
  obtain ⟨hvP, hvne, hv₁, hv₂⟩ := mem_regionPair_iff.mp hvB
  obtain ⟨hwP, hwne, hw₁, hw₂⟩ := mem_regionPair_iff.mp hwB
  obtain ⟨hzP, hzne, hz₁, hz₂⟩ := mem_regionPair_iff.mp hzB
  have haIn_v : 0 < ⟪aIn, v⟫ := haIn.inner_pos_of_mem_rayEntry hv₁
  have haIn_w : 0 < ⟪aIn, w⟫ := haIn.inner_pos_of_mem_rayEntry hw₁
  have haIn_z : 0 < ⟪aIn, z⟫ := haIn.inner_pos_of_mem_rayEntry hz₁
  have haOut_v : 0 < ⟪aOut, v⟫ := haOut.inner_pos_of_mem_rayExit hv₂
  have haOut_w : 0 < ⟪aOut, w⟫ := haOut.inner_pos_of_mem_rayExit hw₂
  have haOut_z : 0 < ⟪aOut, z⟫ := haOut.inner_pos_of_mem_rayExit hz₂
  have haIn_zeq : ⟪aIn, z⟫ = lam * ⟪aIn, v⟫ + (1 - lam) * ⟪aIn, w⟫ := by
    simp only [z, inner_add_right, inner_smul_right]
  have haOut_zeq : ⟪aOut, z⟫ = lam * ⟪aOut, v⟫ + (1 - lam) * ⟪aOut, w⟫ := by
    simp only [z, inner_add_right, inner_smul_right]
  let γ : ℝ := rayWeight P z
  have hγ_mem := rayWeight_mem_Icc hP.isCompact hzP hzne
  have hγ0 : 0 ≤ γ := hγ_mem.1
  have h1γ0 : 0 ≤ 1 - γ := sub_nonneg.mpr hγ_mem.2
  let ε : ℝ := lam * (⟪aIn, v⟫ / ⟪aIn, z⟫)
  let ρ : ℝ := lam * (⟪aOut, v⟫ / ⟪aOut, z⟫)
  have hε0 : 0 ≤ ε := mul_nonneg hlam (div_nonneg haIn_v.le haIn_z.le)
  have h1ε : 1 - ε = (1 - lam) * (⟪aIn, w⟫ / ⟪aIn, z⟫) := by
    dsimp [ε]; field_simp [haIn_z.ne']; linarith [haIn_zeq]
  have h1ε0 : 0 ≤ 1 - ε := by
    rw [h1ε]; exact mul_nonneg hmu (div_nonneg haIn_w.le haIn_z.le)
  have hρ0 : 0 ≤ ρ := mul_nonneg hlam (div_nonneg haOut_v.le haOut_z.le)
  have h1ρ : 1 - ρ = (1 - lam) * (⟪aOut, w⟫ / ⟪aOut, z⟫) := by
    dsimp [ρ]; field_simp [haOut_z.ne']; linarith [haOut_zeq]
  have h1ρ0 : 0 ≤ 1 - ρ := by
    rw [h1ρ]; exact mul_nonneg hmu (div_nonneg haOut_w.le haOut_z.le)
  have hz_minus : rayEntry P z = ε • rayEntry P v + (1 - ε) • rayEntry P w := by
    rw [haIn.rayEntry_eq_inv_inner_smul hz₁, haIn.rayEntry_eq_inv_inner_smul hv₁,
      haIn.rayEntry_eq_inv_inner_smul hw₁, h1ε]
    have hz_def : ⟪aIn, z⟫⁻¹ • z = (⟪aIn, z⟫⁻¹ * lam) • v + (⟪aIn, z⟫⁻¹ * (1 - lam)) • w := by
      dsimp only [z]; rw [smul_add, smul_smul, smul_smul]
    rw [hz_def, smul_smul, smul_smul]
    congr 1 <;> congr 1
    · dsimp [ε]; field_simp [haIn_z.ne', haIn_v.ne']
    · field_simp [haIn_z.ne', haIn_w.ne']
  have hz_plus : rayExit P z = ρ • rayExit P v + (1 - ρ) • rayExit P w := by
    rw [haOut.rayExit_eq_inv_inner_smul hz₂, haOut.rayExit_eq_inv_inner_smul hv₂,
      haOut.rayExit_eq_inv_inner_smul hw₂, h1ρ]
    have hz_def : ⟪aOut, z⟫⁻¹ • z = (⟪aOut, z⟫⁻¹ * lam) • v + (⟪aOut, z⟫⁻¹ * (1 - lam)) • w := by
      dsimp only [z]; rw [smul_add, smul_smul, smul_smul]
    rw [hz_def, smul_smul, smul_smul]
    congr 1 <;> congr 1
    · dsimp [ρ]; field_simp [haOut_z.ne', haOut_v.ne']
    · field_simp [haOut_z.ne', haOut_w.ne']
  have hconv_minus : f (rayEntry P z) ≤ ε * f (rayEntry P v) + (1 - ε) * f (rayEntry P w) := by
    rw [hz_minus]; exact hf₁.2 hv₁ hw₁ hε0 h1ε0 (add_sub_cancel _ _)
  have hconv_plus : f (rayExit P z) ≤ ρ * f (rayExit P v) + (1 - ρ) * f (rayExit P w) := by
    rw [hz_plus]; exact hf₂.2 hv₂ hw₂ hρ0 h1ρ0 (add_sub_cancel _ _)
  have hEq3 := rayWeight_div_add_one_sub_div_eq_one hP haIn haOut hzB
  have hrep : ∀ (x : E) (hxB : x ∈ regionPair P F₁ F₂) (hx₁ : rayEntry P x ∈ F₁)
      (hx₂ : rayExit P x ∈ F₂) (hxIn : 0 < ⟪aIn, x⟫) (hxOut : 0 < ⟪aOut, x⟫),
      raySecant P f x =
        (γ * (⟪aIn, x⟫ / ⟪aIn, z⟫)) * f (rayEntry P x) +
        ((1 - γ) * (⟪aOut, x⟫ / ⟪aOut, z⟫)) * f (rayExit P x) := by
    intro x hxB hx₁ hx₂ hxIn hxOut
    obtain ⟨hxP, hxne, -, -⟩ := mem_regionPair_iff.mp hxB
    set c₁ : ℝ := γ * (⟪aIn, x⟫ / ⟪aIn, z⟫)
    set c₂ : ℝ := (1 - γ) * (⟪aOut, x⟫ / ⟪aOut, z⟫)
    set Ω : ℝ := c₁ + c₂
    have hΩ_def : Ω = c₁ + c₂ := rfl
    have hc₁_nn : 0 ≤ c₁ := mul_nonneg hγ0 (div_nonneg hxIn.le haIn_z.le)
    have hc₂_nn : 0 ≤ c₂ := mul_nonneg h1γ0 (div_nonneg hxOut.le haOut_z.le)
    have hΩ_pos : 0 < Ω := by
      rcases le_or_gt (1 / 2 : ℝ) γ with hhalf | hhalf
      · have hc₁_pos : 0 < c₁ := mul_pos (by linarith) (div_pos hxIn haIn_z)
        linarith
      · have hc₂_pos : 0 < c₂ := mul_pos (by linarith) (div_pos hxOut haOut_z)
        linarith
    have hcomb_x : c₁ • rayEntry P x + c₂ • rayExit P x = x := by
      rw [haIn.rayEntry_eq_inv_inner_smul hx₁, haOut.rayExit_eq_inv_inner_smul hx₂,
        smul_smul, smul_smul, ← add_smul]
      have hsc : c₁ * ⟪aIn, x⟫⁻¹ + c₂ * ⟪aOut, x⟫⁻¹ = 1 := by
        dsimp [c₁, c₂]
        calc
          γ * (⟪aIn, x⟫ / ⟪aIn, z⟫) * ⟪aIn, x⟫⁻¹ +
              (1 - γ) * (⟪aOut, x⟫ / ⟪aOut, z⟫) * ⟪aOut, x⟫⁻¹
              = γ / ⟪aIn, z⟫ + (1 - γ) / ⟪aOut, z⟫ := by
                field_simp [hxIn.ne', hxOut.ne']
          _ = 1 := hEq3
      rw [hsc, one_smul]
    have hscaled : Ω⁻¹ • x = (c₁ / Ω) • rayEntry P x + (c₂ / Ω) • rayExit P x := by
      calc
        Ω⁻¹ • x = Ω⁻¹ • (c₁ • rayEntry P x + c₂ • rayExit P x) := by rw [hcomb_x]
        _ = (c₁ / Ω) • rayEntry P x + (c₂ / Ω) • rayExit P x := by
            rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
    have hdiv_sum : c₁ / Ω + c₂ / Ω = 1 := by
      rw [← add_div, ← hΩ_def, div_self hΩ_pos.ne']
    have hone_sub : 1 - c₁ / Ω = c₂ / Ω := by linarith [hdiv_sum]
    have hscaledP : Ω⁻¹ • x ∈ P := by
      have hmem := hP.convex (haIn.1.1.subset hx₁) (haOut.1.1.subset hx₂)
        (div_nonneg hc₁_nn hΩ_pos.le) (div_nonneg hc₂_nn hΩ_pos.le) hdiv_sum
      rwa [← hscaled] at hmem
    have hscaledB : Ω⁻¹ • x ∈ regionPair P F₁ F₂ :=
      mem_regionPair_of_pos_smul_mem hP hxB (inv_pos.mpr hΩ_pos) hscaledP
    have hne_sc : Ω⁻¹ • x ≠ 0 := smul_ne_zero (inv_pos.mpr hΩ_pos).ne' hxne
    have hent_sc : rayEntry P (Ω⁻¹ • x) = rayEntry P x :=
      rayEntry_smul_pos hP.isCompact hxne ⟨1, one_mem_rayScalarSet hxP⟩ (inv_pos.mpr hΩ_pos)
    have hex_sc : rayExit P (Ω⁻¹ • x) = rayExit P x :=
      rayExit_smul_pos hP.isCompact hxne ⟨1, one_mem_rayScalarSet hxP⟩ (inv_pos.mpr hΩ_pos)
    have hcomb_sc :
        Ω⁻¹ • x = (c₁ / Ω) • rayEntry P (Ω⁻¹ • x) + (1 - c₁ / Ω) • rayExit P (Ω⁻¹ • x) := by
      rw [hent_sc, hex_sc, hone_sub]; exact hscaled
    have hsec_sc :
        raySecant P f (Ω⁻¹ • x) = (c₁ / Ω) * f (rayEntry P x) + (c₂ / Ω) * f (rayExit P x) := by
      have htmp := raySecant_eq_of_convexComb (f := f) hne_sc hcomb_sc
      rwa [hent_sc, hex_sc, hone_sub] at htmp
    have hhom_eq := hghom x hxB Ω⁻¹ (inv_pos.mpr hΩ_pos) hscaledB
    have hgx : raySecant P f x = Ω * raySecant P f (Ω⁻¹ • x) := by
      rw [hhom_eq]; field_simp [hΩ_pos.ne']
    rw [hgx, hsec_sc]
    field_simp [hΩ_pos.ne']
  have hgz : raySecant P f z = γ * f (rayEntry P z) + (1 - γ) * f (rayExit P z) :=
    raySecant_of_ne_zero hzne
  have hgv := hrep v hvB hv₁ hv₂ haIn_v haOut_v
  have hgw := hrep w hwB hw₁ hw₂ haIn_w haOut_w
  have hineq := add_le_add (mul_le_mul_of_nonneg_left hconv_minus hγ0)
    (mul_le_mul_of_nonneg_left hconv_plus h1γ0)
  rw [← hgz] at hineq
  refine hineq.trans_eq ?_
  rw [hgv, hgw, h1ε, h1ρ]
  dsimp [ε, ρ]
  ring

/-- **Lemma 1**: If `f` is convex on every facet of a polytope `P` and `raySecant P f` is
positively homogeneous on a full-dimensional region `B ∈ fullDimRegions P`, then `raySecant P f`
is convex on `B`. -/
theorem convexOn_raySecant_of_mem_fullDimRegions {P : Set E} (hP : Convex.IsPolytope P)
    {f : E → ℝ} (hf_facet : ∀ F, Convex.IsFacet P F → ConvexOn ℝ F f)
    {B : Set E} (hB : B ∈ fullDimRegions P)
    (hghom : IsPositivelyHomogeneousOn B (raySecant P f)) :
    ConvexOn ℝ B (raySecant P f) := by
  rw [fullDimRegions_def] at hB
  rcases hB with ⟨h0, F, hF, rfl, hintB⟩ | ⟨h0, F₁, F₂, hF₁, hF₂, rfl, hintB⟩
  · exact convexOn_raySecant_of_mem_regionOrigin hP h0 hF (hf_facet F hF) hintB hghom
  · exact convexOn_raySecant_of_mem_regionPair hP h0 hF₁ hF₂
      (hf_facet F₁ hF₁) (hf_facet F₂ hF₂) hintB hghom

end Lemma1

/-! ### 2. Lemma 2: Differentiability and Gradient Formula on Regions -/

section Lemma2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma uniqueDiffOn_sdiff_zero {P : Set E} (hP : Convex ℝ P) (hint : (interior P).Nonempty) :
    UniqueDiffOn ℝ (P \ {0}) := fun x hx ↦
  (uniqueDiffOn_convex hP hint x hx.1).inter (isOpen_ne.mem_nhds hx.2)

private lemma continuousOn_gradientWithin_sdiff_zero {P : Set E}
    (hP : Convex ℝ P) (hint : (interior P).Nonempty) {f : E → ℝ}
    (hf_diff : ContDiffOn ℝ 1 f (P \ {0})) :
    ContinuousOn (gradientWithin f (P \ {0})) (P \ {0}) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
    (hf_diff.continuousOn_fderivWithin (uniqueDiffOn_sdiff_zero hP hint) le_rfl)

omit [FiniteDimensional ℝ E] in
private lemma differentiableWithinAt_of_contDiffOn {P : Set E} {f : E → ℝ}
    (hf_diff : ContDiffOn ℝ 1 f (P \ {0})) {x : E} (hx : x ∈ P \ {0}) :
    DifferentiableWithinAt ℝ f (P \ {0}) x :=
  (hf_diff.differentiableOn one_ne_zero) x hx

omit [FiniteDimensional ℝ E] in
private lemma hasFDerivAt_inv_inner {a v : E} (hav : ⟪a, v⟫ ≠ 0) :
    HasFDerivAt (fun w : E ↦ ⟪a, w⟫⁻¹) (-(⟪a, v⟫ ^ 2)⁻¹ • innerSL ℝ a) v :=
  (hasDerivAt_inv hav).comp_hasFDerivAt v (innerSL ℝ a).hasFDerivAt

omit [FiniteDimensional ℝ E] in
private lemma hasFDerivAt_proj_ray {a v : E} (hav : ⟪a, v⟫ ≠ 0) :
    HasFDerivAt (fun w : E ↦ ⟪a, w⟫⁻¹ • w)
      (⟪a, v⟫⁻¹ • ContinuousLinearMap.id ℝ E -
        ((⟪a, v⟫ ^ 2)⁻¹ • innerSL ℝ a).smulRight v) v := by
  have h : HasFDerivAt (fun w : E ↦ ⟪a, w⟫⁻¹ • w)
      (⟪a, v⟫⁻¹ • ContinuousLinearMap.id ℝ E +
        (-(⟪a, v⟫ ^ 2)⁻¹ • innerSL ℝ a).smulRight v) v :=
    (hasFDerivAt_inv_inner hav).smul (hasFDerivAt_id v)
  convert h using 1
  apply ContinuousLinearMap.ext
  intro u
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  module

private lemma hasFDerivAt_comp_proj_ray {P : Set E} {f : E → ℝ}
    (hf_diff : ContDiffOn ℝ 1 f (P \ {0})) {U : Set E} (hU : IsOpen U) {a v : E}
    (hvU : v ∈ U) (hav : ⟪a, v⟫ ≠ 0)
    (hmaps : ∀ w ∈ U, ⟪a, w⟫⁻¹ • w ∈ P \ {0}) :
    let π : E → E := fun w ↦ ⟪a, w⟫⁻¹ • w
    let G := gradientWithin f (P \ {0}) (π v)
    HasFDerivAt (fun w ↦ f (π w)) (toDual ℝ E (⟪a, v⟫⁻¹ • (G - ⟪G, π v⟫ • a))) v := by
  intro π G
  have hf_at : HasFDerivWithinAt f (toDual ℝ E G) (P \ {0}) (π v) :=
    ((differentiableWithinAt_of_contDiffOn hf_diff
      (hmaps v hvU)).hasGradientWithinAt).hasFDerivWithinAt
  have hπ_within : HasFDerivWithinAt π _ U v := (hasFDerivAt_proj_ray hav).hasFDerivWithinAt
  have hcomp_at : HasFDerivAt (fun w ↦ f (π w)) _ v :=
    (hf_at.comp v hπ_within hmaps).hasFDerivAt (hU.mem_nhds hvU)
  convert hcomp_at using 1
  ext u
  simp only [ContinuousLinearMap.comp_apply, toDual_apply_apply, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_sub_left, inner_smul_left, inner_smul_right, inner_sub_right, conj_trivial]
  simp only [π, inner_smul_right]
  ring

private lemma exists_mvt_openSegment {P : Set E} (hP : Convex.IsPolytope P)
    {f : E → ℝ} (hf_cont : ContinuousOn f P) (hf_diff : ContDiffOn ℝ 1 f (P \ {0}))
    {v₀ v₁ : E} (hv₀P : v₀ ∈ P) (hv₁P : v₁ ∈ P)
    (hopen : ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) • v₀ + t • v₁ ∈ P \ {0}) :
    ∃ vStar ∈ openSegment ℝ v₀ v₁,
      f v₁ - f v₀ = ⟪gradientWithin f (P \ {0}) vStar, v₁ - v₀⟫ := by
  let γ : ℝ → E := fun t ↦ (1 - t) • v₀ + t • v₁
  have hγ_line : ∀ t : ℝ, γ t = v₀ + t • (v₁ - v₀) := fun t ↦ by dsimp [γ]; module
  have hγ_maps : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ P := fun t ht ↦
    hP.convex hv₀P hv₁P (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hψ_cont : ContinuousOn (fun t : ℝ ↦ f (γ t)) (Icc (0 : ℝ) 1) :=
    hf_cont.comp (by fun_prop : Continuous γ).continuousOn hγ_maps
  have hψ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f (γ s))
        ⟪gradientWithin f (P \ {0}) (γ t), v₁ - v₀⟫ t := fun t ht ↦ by
    have hf_at : HasFDerivWithinAt f (toDual ℝ E (gradientWithin f (P \ {0}) (γ t)))
        (P \ {0}) (γ t) :=
      ((differentiableWithinAt_of_contDiffOn hf_diff
        (hopen t ht)).hasGradientWithinAt).hasFDerivWithinAt
    have hγ_within : HasDerivWithinAt γ (v₁ - v₀) (Ioo 0 1) t := by
      have hid : HasDerivAt (fun s : ℝ ↦ v₀ + s • (v₁ - v₀)) (v₁ - v₀) t := by
        simpa using ((hasDerivAt_id t).smul_const (v₁ - v₀)).const_add v₀
      exact (hid.congr_of_eventuallyEq (Eventually.of_forall hγ_line)).hasDerivWithinAt
    have hcomp_at : HasDerivAt (fun s : ℝ ↦ f (γ s)) _ t :=
      (hf_at.comp_hasDerivWithinAt t hγ_within hopen).hasDerivAt (isOpen_Ioo.mem_nhds ht)
    convert hcomp_at using 1
    rw [toDual_apply_apply]
  obtain ⟨tStar, htStar, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ f (γ t))
    (fun t ↦ ⟪gradientWithin f (P \ {0}) (γ t), v₁ - v₀⟫) zero_lt_one hψ_cont hψ_deriv
  refine ⟨γ tStar, ⟨1 - tStar, tStar, sub_pos.mpr htStar.2, htStar.1, sub_add_cancel 1 tStar, rfl⟩,
    ?_⟩
  have hγ0 : γ 0 = v₀ := by simp [γ]
  have hγ1 : γ 1 = v₁ := by simp [γ]
  rw [hγ1, hγ0, sub_zero, div_one] at hslope
  exact hslope.symm

private lemma inner_gradientWithin_ray_signs {P : Set E} (hP : Convex.IsPolytope P)
    {f : E → ℝ} (hf_diff : ContDiffOn ℝ 1 f (P \ {0}))
    (hf_ray : IsRayConcaveOn P f) {v vStar : E} (hvP : v ∈ P) (hvne : v ≠ 0)
    (hvStar : vStar ∈ openSegment ℝ (rayEntry P v) (rayExit P v)) :
    0 ≤ ⟪gradientWithin f (P \ {0}) vStar - gradientWithin f (P \ {0}) (rayExit P v),
        rayExit P v⟫ ∧
      ((0 : E) ∉ P →
        ⟪gradientWithin f (P \ {0}) vStar - gradientWithin f (P \ {0}) (rayEntry P v),
          rayEntry P v⟫ ≤ 0) := by
  by_cases heq : rayEntryScalar P v = rayExitScalar P v
  · have hpts : rayEntry P v = rayExit P v := by rw [rayEntry_def, rayExit_def, heq]
    have hvStar_eq : vStar = rayExit P v := by
      rw [hpts, openSegment_same] at hvStar; exact mem_singleton_iff.mp hvStar
    rw [hvStar_eq, ← hpts]
    simp [sub_self]
  · have hα_en_nn : 0 ≤ rayEntryScalar P v := rayEntryScalar_nonneg hP.isCompact hvP hvne
    have hα_ex_pos : 0 < rayExitScalar P v := rayExitScalar_pos hP.isCompact hvP hvne
    have hα_lt : rayEntryScalar P v < rayExitScalar P v :=
      lt_of_le_of_ne
        ((rayEntryScalar_le_one hvP).trans (one_le_rayExitScalar hP.isCompact hvP hvne)) heq
    have hconc : ConcaveOn ℝ (segment ℝ (rayEntry P v) (rayExit P v)) f :=
      (isRayConcaveOn_iff_concaveOn_segment hP.isCompact hP.convex).mp hf_ray v hvP hvne
    let γ : ℝ → E := fun t ↦ (1 - t) • rayEntry P v + t • rayExit P v
    have hγ_line : ∀ t : ℝ, γ t = rayEntry P v + t • (rayExit P v - rayEntry P v) :=
      fun t ↦ by dsimp [γ]; module
    have hγ_seg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ segment ℝ (rayEntry P v) (rayExit P v) :=
      fun t ht ↦ ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
    have hψ_conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ f (γ t)) := by
      refine ⟨convex_Icc 0 1, fun s hs t ht a b ha hb hab ↦ ?_⟩
      have hpt : γ (a * s + b * t) = a • γ s + b • γ t := by
        dsimp [γ]
        rw [show 1 - (a * s + b * t) = a * (1 - s) + b * (1 - t) by linarith]
        module
      simpa only [smul_eq_mul, ← hpt] using hconc.2 (hγ_seg s hs) (hγ_seg t ht) ha hb hab
    obtain ⟨u, tStar, hu_pos, htStar_pos, hut, hvStar_eq⟩ := hvStar
    have htStar_lt : tStar < 1 := by linarith
    have hu_eq : u = 1 - tStar := by linarith
    subst hu_eq
    have htStar_Ioo : tStar ∈ Ioo (0 : ℝ) 1 := ⟨htStar_pos, htStar_lt⟩
    have hγ_tStar : γ tStar = vStar := by simpa [γ] using hvStar_eq
    have hγ_zero : γ 0 = rayEntry P v := by simp [γ]
    have hγ_one : γ 1 = rayExit P v := by simp [γ]
    have hγ_Ioc : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∈ P \ {0} := fun s hs ↦ by
      refine ⟨hP.convex (rayEntry_mem hP.isCompact hvP hvne) (rayExit_mem hP.isCompact hvP hvne)
        (sub_nonneg.mpr hs.2) hs.1.le (sub_add_cancel 1 s), ?_⟩
      have hsc_pos : 0 < (1 - s) * rayEntryScalar P v + s * rayExitScalar P v := by
        have h1 : 0 ≤ (1 - s) * rayEntryScalar P v := mul_nonneg (sub_nonneg.mpr hs.2) hα_en_nn
        have h2 : 0 < s * rayExitScalar P v := mul_pos hs.1 hα_ex_pos
        linarith
      have hγ_eq : γ s = ((1 - s) * rayEntryScalar P v + s * rayExitScalar P v) • v := by
        dsimp [γ]; rw [rayEntry_def, rayExit_def, smul_smul, smul_smul, ← add_smul]
      rw [hγ_eq]
      exact smul_ne_zero hsc_pos.ne' hvne
    have hvStar_mem : vStar ∈ P \ {0} := hγ_tStar ▸ hγ_Ioc tStar ⟨htStar_Ioo.1, htStar_Ioo.2.le⟩
    have hγ_deriv : ∀ S t, HasDerivWithinAt γ (rayExit P v - rayEntry P v) S t := fun S t ↦ by
      have hid : HasDerivAt (fun s : ℝ ↦ rayEntry P v + s • (rayExit P v - rayEntry P v))
          (rayExit P v - rayEntry P v) t := by
        simpa using ((hasDerivAt_id t).smul_const (rayExit P v - rayEntry P v)).const_add
          (rayEntry P v)
      exact (hid.congr_of_eventuallyEq (Eventually.of_forall hγ_line)).hasDerivWithinAt
    have hψ_deriv_tStar :
        HasDerivWithinAt (fun s : ℝ ↦ f (γ s))
          ⟪gradientWithin f (P \ {0}) vStar, rayExit P v - rayEntry P v⟫ (Icc 0 1) tStar := by
      have hf_at : HasFDerivWithinAt f (toDual ℝ E (gradientWithin f (P \ {0}) vStar))
          (P \ {0}) (γ tStar) := by
        rw [hγ_tStar]
        exact ((differentiableWithinAt_of_contDiffOn hf_diff
          hvStar_mem).hasGradientWithinAt).hasFDerivWithinAt
      have hcomp := hf_at.comp_hasDerivWithinAt tStar (hγ_deriv (Ioo 0 1) tStar)
        fun s hs ↦ hγ_Ioc s ⟨hs.1, hs.2.le⟩
      have hcomp_at : HasDerivAt (fun s : ℝ ↦ f (γ s)) _ tStar :=
        hcomp.hasDerivAt (isOpen_Ioo.mem_nhds htStar_Ioo)
      simpa only [toDual_apply_apply] using hcomp_at.hasDerivWithinAt
    have hψ_deriv_one :
        HasDerivWithinAt (fun s : ℝ ↦ f (γ s))
          ⟪gradientWithin f (P \ {0}) (rayExit P v), rayExit P v - rayEntry P v⟫
          (Icc 0 1) 1 := by
      have hex_mem : rayExit P v ∈ P \ {0} :=
        ⟨rayExit_mem hP.isCompact hvP hvne, smul_ne_zero hα_ex_pos.ne' hvne⟩
      have hf_at : HasFDerivWithinAt f (toDual ℝ E (gradientWithin f (P \ {0}) (rayExit P v)))
          (P \ {0}) (γ 1) := by
        rw [hγ_one]
        exact ((differentiableWithinAt_of_contDiffOn hf_diff
          hex_mem).hasGradientWithinAt).hasFDerivWithinAt
      have hcomp := hf_at.comp_hasDerivWithinAt 1 (hγ_deriv (Ioc 0 1) 1) hγ_Ioc
      have hnhds : Ioc (0 : ℝ) 1 ∈ 𝓝[Icc (0 : ℝ) 1] 1 := by
        rw [show Ioc (0 : ℝ) 1 = Icc 0 1 ∩ Ioi 0 from
          Set.ext fun s ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩]
        exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds zero_lt_one))
      simpa only [Function.comp_def, toDual_apply_apply] using hcomp.mono_of_mem_nhdsWithin hnhds
    have hdiff_ex : 0 ≤ ⟪gradientWithin f (P \ {0}) vStar -
        gradientWithin f (P \ {0}) (rayExit P v), rayExit P v - rayEntry P v⟫ := by
      have h1 := hψ_conc.le_slope_of_hasDerivWithinAt
        ⟨htStar_Ioo.1.le, htStar_Ioo.2.le⟩ ⟨zero_le_one, le_rfl⟩ htStar_Ioo.2 hψ_deriv_one
      have h2 := hψ_conc.slope_le_of_hasDerivWithinAt
        ⟨htStar_Ioo.1.le, htStar_Ioo.2.le⟩ ⟨zero_le_one, le_rfl⟩ htStar_Ioo.2 hψ_deriv_tStar
      rw [inner_sub_left]; linarith
    have hsub_eq_ex :
        rayExit P v - rayEntry P v =
          ((rayExitScalar P v - rayEntryScalar P v) / rayExitScalar P v) • rayExit P v := by
      rw [rayExit_def, rayEntry_def, smul_smul, ← sub_smul]
      congr 1; field_simp [hα_ex_pos.ne']
    have hpos_ratio_ex : 0 < (rayExitScalar P v - rayEntryScalar P v) / rayExitScalar P v :=
      div_pos (sub_pos.mpr hα_lt) hα_ex_pos
    have hsign_ex :
        0 ≤ ⟪gradientWithin f (P \ {0}) vStar - gradientWithin f (P \ {0}) (rayExit P v),
          rayExit P v⟫ := by
      rw [hsub_eq_ex, inner_smul_right] at hdiff_ex
      exact nonneg_of_mul_nonneg_right hdiff_ex hpos_ratio_ex
    refine ⟨hsign_ex, fun h0not ↦ ?_⟩
    have hα_en_pos : 0 < rayEntryScalar P v :=
      rayEntryScalar_pos_of_zero_notMem hP.isCompact h0not hvP
    have hγ_Icc : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ P \ {0} := fun s hs ↦ by
      refine ⟨hP.convex (rayEntry_mem hP.isCompact hvP hvne) (rayExit_mem hP.isCompact hvP hvne)
        (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s), fun h0 ↦ h0not ?_⟩
      exact h0 ▸ hP.convex (rayEntry_mem hP.isCompact hvP hvne) (rayExit_mem hP.isCompact hvP hvne)
        (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    have hψ_deriv_zero :
        HasDerivWithinAt (fun s : ℝ ↦ f (γ s))
          ⟪gradientWithin f (P \ {0}) (rayEntry P v), rayExit P v - rayEntry P v⟫
          (Icc 0 1) 0 := by
      have hen_mem : rayEntry P v ∈ P \ {0} :=
        ⟨rayEntry_mem hP.isCompact hvP hvne, smul_ne_zero hα_en_pos.ne' hvne⟩
      have hf_at : HasFDerivWithinAt f (toDual ℝ E (gradientWithin f (P \ {0}) (rayEntry P v)))
          (P \ {0}) (γ 0) := by
        rw [hγ_zero]
        exact ((differentiableWithinAt_of_contDiffOn hf_diff
          hen_mem).hasGradientWithinAt).hasFDerivWithinAt
      have hcomp := hf_at.comp_hasDerivWithinAt 0 (hγ_deriv (Icc 0 1) 0) hγ_Icc
      simpa only [Function.comp_def, toDual_apply_apply] using hcomp
    have hdiff_en : ⟪gradientWithin f (P \ {0}) vStar -
        gradientWithin f (P \ {0}) (rayEntry P v), rayExit P v - rayEntry P v⟫ ≤ 0 := by
      have h1 := hψ_conc.slope_le_of_hasDerivWithinAt
        ⟨le_rfl, zero_le_one⟩ ⟨htStar_Ioo.1.le, htStar_Ioo.2.le⟩ htStar_Ioo.1 hψ_deriv_zero
      have h2 := hψ_conc.le_slope_of_hasDerivWithinAt
        ⟨le_rfl, zero_le_one⟩ ⟨htStar_Ioo.1.le, htStar_Ioo.2.le⟩ htStar_Ioo.1 hψ_deriv_tStar
      rw [inner_sub_left]; linarith
    have hsub_eq_en :
        rayExit P v - rayEntry P v =
          ((rayExitScalar P v - rayEntryScalar P v) / rayEntryScalar P v) • rayEntry P v := by
      rw [rayExit_def, rayEntry_def, smul_smul, ← sub_smul]
      congr 1; field_simp [hα_en_pos.ne']
    have hpos_ratio_en : 0 < (rayExitScalar P v - rayEntryScalar P v) / rayEntryScalar P v :=
      div_pos (sub_pos.mpr hα_lt) hα_en_pos
    rw [hsub_eq_en, inner_smul_right] at hdiff_en
    nlinarith

private noncomputable def regionGradOrigin (f : E → ℝ) (P : Set E) (aOut w : E) : E :=
  let G := gradientWithin f (P \ {0}) (⟪aOut, w⟫⁻¹ • w)
  ((f (⟪aOut, w⟫⁻¹ • w) - f 0) - ⟪G, ⟪aOut, w⟫⁻¹ • w⟫) • aOut + G

private noncomputable def regionGradPair (f : E → ℝ) (P : Set E) (aIn aOut w : E) : E :=
  let α : ℝ := (⟪aOut, w⟫⁻¹ - 1) / (⟪aOut, w⟫⁻¹ - ⟪aIn, w⟫⁻¹)
  let r : ℝ := (f (⟪aOut, w⟫⁻¹ • w) - f (⟪aIn, w⟫⁻¹ • w)) / (⟪aOut, w⟫⁻¹ - ⟪aIn, w⟫⁻¹)
  let GIn := gradientWithin f (P \ {0}) (⟪aIn, w⟫⁻¹ • w)
  let GOut := gradientWithin f (P \ {0}) (⟪aOut, w⟫⁻¹ • w)
  let δIn : ℝ := r / ⟪aIn, w⟫ - ⟪GIn, ⟪aIn, w⟫⁻¹ • w⟫
  let δOut : ℝ := r / ⟪aOut, w⟫ - ⟪GOut, ⟪aOut, w⟫⁻¹ • w⟫
  (α / ⟪aIn, w⟫) • (δIn • aIn + GIn) + ((1 - α) / ⟪aOut, w⟫) • (δOut • aOut + GOut)

private lemma hasGradientAt_regionGradOrigin {P F : Set E}
    (hP : Convex.IsPolytope P) (h0 : (0 : E) ∈ P) (hF : Convex.IsFacet P F)
    {aOut : E} (ha : IsOutHyperplaneVec P F aOut)
    {f : E → ℝ} (hf_diff : ContDiffOn ℝ 1 f (P \ {0}))
    {v : E} (hv : v ∈ interior (regionOrigin P F)) :
    HasGradientAt (raySecant P f) (regionGradOrigin f P aOut v) v := by
  let U : Set E := interior (regionOrigin P F)
  have hU_open : IsOpen U := isOpen_interior
  have hvB : v ∈ regionOrigin P F := interior_subset hv
  have hvne : v ≠ 0 := fun h ↦ zero_notMem_interior_regionOrigin hP hF (h ▸ hv)
  have hvF : rayExit P v ∈ F := ((mem_regionOrigin_iff.mp hvB).2.resolve_left hvne).2
  have hav_pos : 0 < ⟪aOut, v⟫ := ha.inner_pos_of_mem_rayExit hvF
  have hmaps : ∀ w ∈ U, ⟪aOut, w⟫⁻¹ • w ∈ P \ {0} := fun w hw ↦ by
    have hwB : w ∈ regionOrigin P F := interior_subset hw
    have hwne : w ≠ 0 := fun h ↦ zero_notMem_interior_regionOrigin hP hF (h ▸ hw)
    have hwF : rayExit P w ∈ F := ((mem_regionOrigin_iff.mp hwB).2.resolve_left hwne).2
    have hmem : ⟪aOut, w⟫⁻¹ • w ∈ F := by rwa [← ha.rayExit_eq_inv_inner_smul hwF]
    refine ⟨ha.1.1.subset hmem, fun h0eq ↦ ?_⟩
    have h1 : ⟪aOut, ⟪aOut, w⟫⁻¹ • w⟫ = 1 := by
      rw [isOutHyperplaneVec_def] at ha; rw [ha.2.2] at hmem; exact hmem.2
    rw [h0eq, inner_zero_right] at h1; norm_num at h1
  have hcomp := hasFDerivAt_comp_proj_ray hf_diff hU_open hv hav_pos.ne' hmaps
  have hlin : HasFDerivAt (fun w : E ↦ ⟪aOut, w⟫) (innerSL ℝ aOut) v :=
    (innerSL ℝ aOut).hasFDerivAt
  have hc1 : HasFDerivAt (fun w : E ↦ (1 - ⟪aOut, w⟫) * f 0)
      (-(f 0) • innerSL ℝ aOut) v := by
    have hsub := ((hasFDerivAt_const (1 : ℝ) v).sub hlin).mul_const (f 0)
    convert hsub using 1
    ext u; simp
  have hcomb : HasFDerivAt
      (fun w ↦ (1 - ⟪aOut, w⟫) * f 0 + ⟪aOut, w⟫ * f (⟪aOut, w⟫⁻¹ • w))
      (toDual ℝ E (regionGradOrigin f P aOut v)) v := by
    convert hc1.add (hlin.fun_mul hcomp) using 1
    ext u
    simp only [regionGradOrigin, add_apply, smul_apply, toDual_apply_apply,
      innerSL_apply_apply, smul_eq_mul, inner_add_left, inner_smul_left, inner_sub_left,
      conj_trivial]
    field_simp [hav_pos.ne']
    ring
  refine hasGradientAt_iff_hasFDerivAt.mpr (hcomb.congr_of_eventuallyEq ?_)
  filter_upwards [hU_open.mem_nhds hv] with w hw
  exact raySecant_eq_of_mem_regionOrigin hP h0 ha f (interior_subset hw)

private lemma regionGradPair_fderiv_alg
    {N D s t fIn fOut GInV GOutV GInU GOutU aInU aOutU : ℝ}
    (hs : s ≠ 0) (ht : t ≠ 0) (hD : D ≠ 0) :
    (N / D / s) * (((fOut - fIn) / D / s - GInV) * aInU + GInU) +
      ((1 - N / D) / t) * (((fOut - fIn) / D / t - GOutV) * aOutU + GOutU) =
    N * D⁻¹ * (s⁻¹ * (GInU - GInV * aInU)) +
      fIn * (N * (-(D ^ 2)⁻¹ * (-(t ^ 2)⁻¹ * aOutU - -(s ^ 2)⁻¹ * aInU)) +
        D⁻¹ * (-(t ^ 2)⁻¹ * aOutU)) +
      ((1 - N * D⁻¹) * (t⁻¹ * (GOutU - GOutV * aOutU)) +
        fOut * (0 - (N * (-(D ^ 2)⁻¹ * (-(t ^ 2)⁻¹ * aOutU - -(s ^ 2)⁻¹ * aInU)) +
          D⁻¹ * (-(t ^ 2)⁻¹ * aOutU)))) := by
  field_simp [hs, ht, hD]
  ring

private lemma hasGradientAt_regionGradPair {P F₁ F₂ : Set E} (h0 : (0 : E) ∉ P)
    {aIn aOut : E} (haIn : IsInHyperplaneVec P F₁ aIn) (haOut : IsOutHyperplaneVec P F₂ aOut)
    {f : E → ℝ} (hf_diff : ContDiffOn ℝ 1 f (P \ {0}))
    {v : E} (hv : v ∈ interior (regionPair P F₁ F₂)) :
    HasGradientAt (raySecant P f) (regionGradPair f P aIn aOut v) v := by
  let U : Set E := interior (regionPair P F₁ F₂)
  have hU_open : IsOpen U := isOpen_interior
  have hvB : v ∈ regionPair P F₁ F₂ := interior_subset hv
  obtain ⟨hvP, -, hv₁, hv₂⟩ := mem_regionPair_iff.mp hvB
  have hvPint : v ∈ interior P := interior_mono (fun _ hw ↦ (mem_regionPair_iff.mp hw).1) hv
  have haIn_pos : 0 < ⟪aIn, v⟫ := haIn.inner_pos_of_mem_rayEntry hv₁
  have haOut_pos : 0 < ⟪aOut, v⟫ := haOut.inner_pos_of_mem_rayExit hv₂
  have hbd := inner_lt_one_lt_inner_of_mem_interior haIn haOut hvPint
  have hinv_lt : ⟪aIn, v⟫⁻¹ < ⟪aOut, v⟫⁻¹ := by
    have h1 : ⟪aIn, v⟫⁻¹ < 1 := inv_lt_one_of_one_lt₀ hbd.2
    have h2 : 1 < ⟪aOut, v⟫⁻¹ := (one_lt_inv₀ haOut_pos).mpr hbd.1
    linarith
  have hD_ne : ⟪aOut, v⟫⁻¹ - ⟪aIn, v⟫⁻¹ ≠ 0 := sub_ne_zero.mpr hinv_lt.ne'
  have hmaps_in : ∀ w ∈ U, ⟪aIn, w⟫⁻¹ • w ∈ P \ {0} := fun w hw ↦ by
    have hwB := interior_subset hw
    have hw₁ := (mem_regionPair_iff.mp hwB).2.2.1
    have hmem : ⟪aIn, w⟫⁻¹ • w ∈ F₁ := by rwa [← haIn.rayEntry_eq_inv_inner_smul hw₁]
    exact ⟨haIn.1.1.subset hmem, fun h0eq ↦ h0 (h0eq ▸ haIn.1.1.subset hmem)⟩
  have hmaps_out : ∀ w ∈ U, ⟪aOut, w⟫⁻¹ • w ∈ P \ {0} := fun w hw ↦ by
    have hwB := interior_subset hw
    have hw₂ := (mem_regionPair_iff.mp hwB).2.2.2
    have hmem : ⟪aOut, w⟫⁻¹ • w ∈ F₂ := by rwa [← haOut.rayExit_eq_inv_inner_smul hw₂]
    exact ⟨haOut.1.1.subset hmem, fun h0eq ↦ h0 (h0eq ▸ haOut.1.1.subset hmem)⟩
  have hf_in := hasFDerivAt_comp_proj_ray hf_diff hU_open hv haIn_pos.ne' hmaps_in
  have hf_out := hasFDerivAt_comp_proj_ray hf_diff hU_open hv haOut_pos.ne' hmaps_out
  have hinv_in := hasFDerivAt_inv_inner haIn_pos.ne' (v := v)
  have hinv_out := hasFDerivAt_inv_inner haOut_pos.ne' (v := v)
  let N : E → ℝ := fun w ↦ ⟪aOut, w⟫⁻¹ - 1
  let D : E → ℝ := fun w ↦ ⟪aOut, w⟫⁻¹ - ⟪aIn, w⟫⁻¹
  have hN : HasFDerivAt N (-(⟪aOut, v⟫ ^ 2)⁻¹ • innerSL ℝ aOut) v := by
    convert hinv_out.sub (hasFDerivAt_const (1 : ℝ) v) using 1
    rw [sub_zero]
  have hD : HasFDerivAt D
      (-(⟪aOut, v⟫ ^ 2)⁻¹ • innerSL ℝ aOut - -(⟪aIn, v⟫ ^ 2)⁻¹ • innerSL ℝ aIn) v :=
    hinv_out.sub hinv_in
  have hDinv : HasFDerivAt (fun w ↦ (D w)⁻¹)
      (-(D v ^ 2)⁻¹ • (-(⟪aOut, v⟫ ^ 2)⁻¹ • innerSL ℝ aOut -
        -(⟪aIn, v⟫ ^ 2)⁻¹ • innerSL ℝ aIn)) v :=
    (hasDerivAt_inv hD_ne).comp_hasFDerivAt v hD
  have hα := hN.fun_mul hDinv
  have h1α := (hasFDerivAt_const (1 : ℝ) v).sub hα
  have hcomb : HasFDerivAt
      (fun w ↦ (N w * (D w)⁻¹) * f (⟪aIn, w⟫⁻¹ • w) +
        (1 - N w * (D w)⁻¹) * f (⟪aOut, w⟫⁻¹ • w))
      (toDual ℝ E (regionGradPair f P aIn aOut v)) v := by
    convert (hα.fun_mul hf_in).add (h1α.fun_mul hf_out) using 1
    ext u
    dsimp only [regionGradPair]
    simp only [add_apply, sub_apply, Pi.sub_apply, zero_apply, smul_apply,
      toDual_apply_apply, innerSL_apply_apply, smul_eq_mul, inner_add_left, inner_smul_left,
      inner_sub_left, conj_trivial]
    exact regionGradPair_fderiv_alg (N := N v) (D := D v)
      (s := ⟪aIn, v⟫) (t := ⟪aOut, v⟫)
      (fIn := f (⟪aIn, v⟫⁻¹ • v)) (fOut := f (⟪aOut, v⟫⁻¹ • v))
      (GInV := ⟪gradientWithin f (P \ {0}) (⟪aIn, v⟫⁻¹ • v), ⟪aIn, v⟫⁻¹ • v⟫)
      (GOutV := ⟪gradientWithin f (P \ {0}) (⟪aOut, v⟫⁻¹ • v), ⟪aOut, v⟫⁻¹ • v⟫)
      (GInU := ⟪gradientWithin f (P \ {0}) (⟪aIn, v⟫⁻¹ • v), u⟫)
      (GOutU := ⟪gradientWithin f (P \ {0}) (⟪aOut, v⟫⁻¹ • v), u⟫)
      (aInU := ⟪aIn, u⟫) (aOutU := ⟪aOut, u⟫)
      haIn_pos.ne' haOut_pos.ne' hD_ne
  refine hasGradientAt_iff_hasFDerivAt.mpr (hcomb.congr_of_eventuallyEq ?_)
  filter_upwards [hU_open.mem_nhds hv] with w hw
  have hwB : w ∈ regionPair P F₁ F₂ := interior_subset hw
  have hwPint : w ∈ interior P := interior_mono (fun _ hx ↦ (mem_regionPair_iff.mp hx).1) hw
  have hsec := raySecant_eq_of_mem_regionPair haIn haOut f hwB
  have hwt := rayWeight_eq_of_mem_regionPair_of_mem_interior haIn haOut hwB hwPint
  dsimp only [N, D]
  rw [hsec, hwt, div_eq_mul_inv]

/-- Differentiability and Eq. `(6)` gradient formula on `interior (regionOrigin P F)` without
assuming ray-concavity (cf. Section 3.1 remark at line 645). -/
theorem exists_hasGradientAt_raySecant_of_mem_interior_regionOrigin {P F : Set E}
    (hP : Convex.IsPolytope P) (h0 : (0 : E) ∈ P) (hF : Convex.IsFacet P F)
    {aOut : E} (ha : IsOutHyperplaneVec P F aOut)
    {f : E → ℝ} (hf_cont : ContinuousOn f P) (hf_diff : ContDiffOn ℝ 1 f (P \ {0}))
    {v : E} (hv : v ∈ interior (regionOrigin P F)) :
    ∃ vStar ∈ openSegment ℝ (0 : E) (rayExit P v),
      let δPlus : ℝ :=
        ⟪gradientWithin f (P \ {0}) vStar - gradientWithin f (P \ {0}) (rayExit P v),
          rayExit P v⟫
      HasGradientAt (raySecant P f)
        (((1 - rayWeight P v) / ⟪aOut, v⟫) •
          (δPlus • aOut + gradientWithin f (P \ {0}) (rayExit P v))) v := by
  have hvB : v ∈ regionOrigin P F := interior_subset hv
  have hvP : v ∈ P := (mem_regionOrigin_iff.mp hvB).1
  have hvne : v ≠ 0 := fun h ↦ zero_notMem_interior_regionOrigin hP hF (h ▸ hv)
  have hvF : rayExit P v ∈ F := ((mem_regionOrigin_iff.mp hvB).2.resolve_left hvne).2
  have hav_pos : 0 < ⟪aOut, v⟫ := ha.inner_pos_of_mem_rayExit hvF
  have hex_P : rayExit P v ∈ P := rayExit_mem hP.isCompact hvP hvne
  have hex_pos : 0 < rayExitScalar P v := rayExitScalar_pos hP.isCompact hvP hvne
  obtain ⟨vStar, hvStar, hmvt⟩ := exists_mvt_openSegment hP hf_cont hf_diff h0 hex_P
    fun t ht ↦ ⟨hP.convex h0 hex_P (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t), by
      have ht_eq : (1 - t) • (0 : E) + t • rayExit P v = (t * rayExitScalar P v) • v := by
        rw [smul_zero, zero_add, rayExit_def, smul_smul]
      rw [ht_eq]
      exact smul_ne_zero (mul_pos ht.1 hex_pos).ne' hvne⟩
  refine ⟨vStar, hvStar, ?_⟩
  have hgrad := hasGradientAt_regionGradOrigin hP h0 hF ha hf_diff hv
  have h1w : (1 - rayWeight P v) / ⟪aOut, v⟫ = 1 := by
    rw [one_sub_rayWeight_eq_inner_of_zero_mem hP h0 ha hvB hvne, div_self hav_pos.ne']
  have hex_eq : ⟪aOut, v⟫⁻¹ • v = rayExit P v := (ha.rayExit_eq_inv_inner_smul hvF).symm
  have hgrad_eq : regionGradOrigin f P aOut v =
      ((1 - rayWeight P v) / ⟪aOut, v⟫) •
        (⟪gradientWithin f (P \ {0}) vStar - gradientWithin f (P \ {0}) (rayExit P v),
          rayExit P v⟫ • aOut + gradientWithin f (P \ {0}) (rayExit P v)) := by
    dsimp only [regionGradOrigin]
    rw [h1w, one_smul, hex_eq, hmvt, sub_zero, inner_sub_left]
  dsimp only
  rwa [← hgrad_eq]

/-- **Lemma 2 (`\label{lemma:gradient}`, origin region)**: gradient formula on
`interior (regionOrigin P F)` with `0 ≤ δ⁺` from ray-concavity. -/
theorem hasGradientAt_raySecant_of_mem_interior_regionOrigin {P F : Set E}
    (hP : Convex.IsPolytope P) (h0 : (0 : E) ∈ P) (hF : Convex.IsFacet P F)
    {aOut : E} (ha : IsOutHyperplaneVec P F aOut)
    {f : E → ℝ} (hf_cont : ContinuousOn f P) (hf_diff : ContDiffOn ℝ 1 f (P \ {0}))
    (hf_ray : IsRayConcaveOn P f) {v : E} (hv : v ∈ interior (regionOrigin P F)) :
    ∃ vStar ∈ openSegment ℝ (0 : E) (rayExit P v),
      let δPlus : ℝ :=
        ⟪gradientWithin f (P \ {0}) vStar - gradientWithin f (P \ {0}) (rayExit P v),
          rayExit P v⟫
      0 ≤ δPlus ∧
      HasGradientAt (raySecant P f)
        (((1 - rayWeight P v) / ⟪aOut, v⟫) •
          (δPlus • aOut + gradientWithin f (P \ {0}) (rayExit P v))) v := by
  have hvB : v ∈ regionOrigin P F := interior_subset hv
  have hvP : v ∈ P := (mem_regionOrigin_iff.mp hvB).1
  have hvne : v ≠ 0 := fun h ↦ zero_notMem_interior_regionOrigin hP hF (h ▸ hv)
  obtain ⟨vStar, hvStar, hgrad⟩ :=
    exists_hasGradientAt_raySecant_of_mem_interior_regionOrigin hP h0 hF ha hf_cont hf_diff hv
  have hvStar' : vStar ∈ openSegment ℝ (rayEntry P v) (rayExit P v) := by
    rwa [rayEntry_eq_zero_of_zero_mem h0 v]
  exact ⟨vStar, hvStar, (inner_gradientWithin_ray_signs hP hf_diff hf_ray hvP hvne hvStar').1,
    hgrad⟩

/-- Differentiability and Eq. `(6)` gradient formula on `interior (regionPair P F₁ F₂)` without
assuming ray-concavity (cf. Section 3.1 remark at line 645). -/
theorem exists_hasGradientAt_raySecant_of_mem_interior_regionPair {P F₁ F₂ : Set E}
    (hP : Convex.IsPolytope P) (h0 : (0 : E) ∉ P)
    {aIn aOut : E} (haIn : IsInHyperplaneVec P F₁ aIn) (haOut : IsOutHyperplaneVec P F₂ aOut)
    {f : E → ℝ} (hf_diff : ContDiffOn ℝ 1 f (P \ {0}))
    {v : E} (hv : v ∈ interior (regionPair P F₁ F₂)) :
    ∃ vStar ∈ openSegment ℝ (rayEntry P v) (rayExit P v),
      HasGradientAt (raySecant P f)
        ((rayWeight P v / ⟪aIn, v⟫) •
            (⟪gradientWithin f (P \ {0}) vStar - gradientWithin f (P \ {0}) (rayEntry P v),
              rayEntry P v⟫ • aIn + gradientWithin f (P \ {0}) (rayEntry P v)) +
          ((1 - rayWeight P v) / ⟪aOut, v⟫) •
            (⟪gradientWithin f (P \ {0}) vStar - gradientWithin f (P \ {0}) (rayExit P v),
              rayExit P v⟫ • aOut + gradientWithin f (P \ {0}) (rayExit P v))) v := by
  have hvB : v ∈ regionPair P F₁ F₂ := interior_subset hv
  obtain ⟨hvP, hvne, hv₁, hv₂⟩ := mem_regionPair_iff.mp hvB
  have hvPint : v ∈ interior P := interior_mono (fun _ hw ↦ (mem_regionPair_iff.mp hw).1) hv
  have haIn_pos : 0 < ⟪aIn, v⟫ := haIn.inner_pos_of_mem_rayEntry hv₁
  have haOut_pos : 0 < ⟪aOut, v⟫ := haOut.inner_pos_of_mem_rayExit hv₂
  have hbd := inner_lt_one_lt_inner_of_mem_interior haIn haOut hvPint
  have hinv_lt : ⟪aIn, v⟫⁻¹ < ⟪aOut, v⟫⁻¹ := by
    have h1 : ⟪aIn, v⟫⁻¹ < 1 := inv_lt_one_of_one_lt₀ hbd.2
    have h2 : 1 < ⟪aOut, v⟫⁻¹ := (one_lt_inv₀ haOut_pos).mpr hbd.1
    linarith
  have hD_ne : ⟪aOut, v⟫⁻¹ - ⟪aIn, v⟫⁻¹ ≠ 0 := sub_ne_zero.mpr hinv_lt.ne'
  have hf_cont : ContinuousOn f P := by
    have hPs : P \ {0} = P := sdiff_singleton_eq_self h0
    rw [← hPs]
    exact hf_diff.continuousOn
  obtain ⟨vStar, hvStar, hmvt⟩ := exists_mvt_openSegment hP hf_cont hf_diff
    (rayEntry_mem hP.isCompact hvP hvne) (rayExit_mem hP.isCompact hvP hvne) fun t ht ↦ by
      have hmem := hP.convex (rayEntry_mem hP.isCompact hvP hvne)
        (rayExit_mem hP.isCompact hvP hvne) (sub_nonneg.mpr ht.2.le) ht.1.le
        (sub_add_cancel 1 t)
      exact ⟨hmem, fun h0eq ↦ h0 (h0eq ▸ hmem)⟩
  refine ⟨vStar, hvStar, ?_⟩
  have hgrad := hasGradientAt_regionGradPair h0 haIn haOut hf_diff hv
  have hwt := rayWeight_eq_of_mem_regionPair_of_mem_interior haIn haOut hvB hvPint
  have hen_eq : ⟪aIn, v⟫⁻¹ • v = rayEntry P v := (haIn.rayEntry_eq_inv_inner_smul hv₁).symm
  have hex_eq : ⟪aOut, v⟫⁻¹ • v = rayExit P v := (haOut.rayExit_eq_inv_inner_smul hv₂).symm
  have hr_eq :
      (f (rayExit P v) - f (rayEntry P v)) / (⟪aOut, v⟫⁻¹ - ⟪aIn, v⟫⁻¹) =
        ⟪gradientWithin f (P \ {0}) vStar, v⟫ := by
    rw [hmvt, ← hex_eq, ← hen_eq, ← sub_smul, inner_smul_right, mul_div_cancel_left₀ _ hD_ne]
  have hδ_en :
      ⟪gradientWithin f (P \ {0}) vStar, v⟫ / ⟪aIn, v⟫ -
          ⟪gradientWithin f (P \ {0}) (rayEntry P v), rayEntry P v⟫ =
        ⟪gradientWithin f (P \ {0}) vStar - gradientWithin f (P \ {0}) (rayEntry P v),
          rayEntry P v⟫ := by
    simp only [← hen_eq, inner_sub_left, inner_smul_right, div_eq_inv_mul, mul_sub]
  have hδ_ex :
      ⟪gradientWithin f (P \ {0}) vStar, v⟫ / ⟪aOut, v⟫ -
          ⟪gradientWithin f (P \ {0}) (rayExit P v), rayExit P v⟫ =
        ⟪gradientWithin f (P \ {0}) vStar - gradientWithin f (P \ {0}) (rayExit P v),
          rayExit P v⟫ := by
    simp only [← hex_eq, inner_sub_left, inner_smul_right, div_eq_inv_mul, mul_sub]
  have hgrad_eq : regionGradPair f P aIn aOut v =
      (rayWeight P v / ⟪aIn, v⟫) •
          (⟪gradientWithin f (P \ {0}) vStar - gradientWithin f (P \ {0}) (rayEntry P v),
            rayEntry P v⟫ • aIn + gradientWithin f (P \ {0}) (rayEntry P v)) +
        ((1 - rayWeight P v) / ⟪aOut, v⟫) •
          (⟪gradientWithin f (P \ {0}) vStar - gradientWithin f (P \ {0}) (rayExit P v),
            rayExit P v⟫ • aOut + gradientWithin f (P \ {0}) (rayExit P v)) := by
    dsimp only [regionGradPair]
    rw [← hwt, hen_eq, hex_eq, hr_eq, hδ_en, hδ_ex]
  rwa [← hgrad_eq]

/-- **Lemma 2 (`\label{lemma:gradient}`, pair region)**: gradient formula on
`interior (regionPair P F₁ F₂)` with `δ⁻ ≤ 0` and `0 ≤ δ⁺` from ray-concavity. -/
theorem hasGradientAt_raySecant_of_mem_interior_regionPair {P F₁ F₂ : Set E}
    (hP : Convex.IsPolytope P) (h0 : (0 : E) ∉ P)
    {aIn aOut : E} (haIn : IsInHyperplaneVec P F₁ aIn) (haOut : IsOutHyperplaneVec P F₂ aOut)
    {f : E → ℝ} (hf_diff : ContDiffOn ℝ 1 f (P \ {0}))
    (hf_ray : IsRayConcaveOn P f) {v : E} (hv : v ∈ interior (regionPair P F₁ F₂)) :
    ∃ vStar ∈ openSegment ℝ (rayEntry P v) (rayExit P v),
      let δMinus : ℝ :=
        ⟪gradientWithin f (P \ {0}) vStar - gradientWithin f (P \ {0}) (rayEntry P v),
          rayEntry P v⟫
      let δPlus : ℝ :=
        ⟪gradientWithin f (P \ {0}) vStar - gradientWithin f (P \ {0}) (rayExit P v),
          rayExit P v⟫
      δMinus ≤ 0 ∧ 0 ≤ δPlus ∧
      HasGradientAt (raySecant P f)
        ((rayWeight P v / ⟪aIn, v⟫) •
            (δMinus • aIn + gradientWithin f (P \ {0}) (rayEntry P v)) +
          ((1 - rayWeight P v) / ⟪aOut, v⟫) •
            (δPlus • aOut + gradientWithin f (P \ {0}) (rayExit P v))) v := by
  have hvB : v ∈ regionPair P F₁ F₂ := interior_subset hv
  obtain ⟨hvP, hvne, -, -⟩ := mem_regionPair_iff.mp hvB
  obtain ⟨vStar, hvStar, hgrad⟩ :=
    exists_hasGradientAt_raySecant_of_mem_interior_regionPair hP h0 haIn haOut hf_diff hv
  have hsigns := inner_gradientWithin_ray_signs hP hf_diff hf_ray hvP hvne hvStar
  exact ⟨vStar, hvStar, hsigns.2 h0, hsigns.1, hgrad⟩

/-- **Lemma 2 (`\label{lemma:gradient}`, unified over `fullDimRegions P`)**: on the interior of
any full-dimensional region `B ∈ fullDimRegions P`, `raySecant P f` is differentiable and has the
gradient representation `(6)` with `δ⁻ ≤ 0` and `0 ≤ δ⁺` (with the `a⁻` scalar factor `cIn = 0`
when `0 ∈ P`). -/
theorem hasGradientAt_raySecant_of_mem_interior_fullDimRegions {P B : Set E}
    (hP : Convex.IsPolytope P) (hB : B ∈ fullDimRegions P)
    {f : E → ℝ} (hf_cont : ContinuousOn f P) (hf_diff : ContDiffOn ℝ 1 f (P \ {0}))
    (hf_ray : IsRayConcaveOn P f) {v : E} (hv : v ∈ interior B) :
    ∃ (aIn aOut vStar : E) (cIn : ℝ),
      ((0 : E) ∈ P → ∃ F, B = regionOrigin P F ∧ IsOutHyperplaneVec P F aOut) ∧
      ((0 : E) ∉ P → ∃ F₁ F₂, B = regionPair P F₁ F₂ ∧
        IsInHyperplaneVec P F₁ aIn ∧ IsOutHyperplaneVec P F₂ aOut) ∧
      ((0 : E) ∈ P → cIn = 0) ∧
      ((0 : E) ∉ P → cIn = rayWeight P v / ⟪aIn, v⟫) ∧
      vStar ∈ openSegment ℝ (rayEntry P v) (rayExit P v) ∧
      let δMinus : ℝ :=
        ⟪gradientWithin f (P \ {0}) vStar - gradientWithin f (P \ {0}) (rayEntry P v),
          rayEntry P v⟫
      let δPlus : ℝ :=
        ⟪gradientWithin f (P \ {0}) vStar - gradientWithin f (P \ {0}) (rayExit P v),
          rayExit P v⟫
      δMinus ≤ 0 ∧ 0 ≤ δPlus ∧
      HasGradientAt (raySecant P f)
        (cIn • (δMinus • aIn + gradientWithin f (P \ {0}) (rayEntry P v)) +
          ((1 - rayWeight P v) / ⟪aOut, v⟫) •
            (δPlus • aOut + gradientWithin f (P \ {0}) (rayExit P v))) v := by
  rw [fullDimRegions_def] at hB
  rcases hB with ⟨h0, F, hF, rfl, hintB⟩ | ⟨h0, F₁, F₂, hF₁, hF₂, rfl, hintB⟩
  · obtain ⟨aOut, haOut, -⟩ :=
      existsUnique_isOutHyperplaneVec_of_interior_regionOrigin hP h0 hF hintB
    obtain ⟨vStar, hvStar, hpos, hgrad⟩ :=
      hasGradientAt_raySecant_of_mem_interior_regionOrigin hP h0 hF haOut hf_cont hf_diff hf_ray hv
    have hent0 : rayEntry P v = 0 := rayEntry_eq_zero_of_zero_mem h0 v
    refine ⟨0, aOut, vStar, 0, fun _ ↦ ⟨F, rfl, haOut⟩, fun hnot ↦ absurd h0 hnot,
      fun _ ↦ rfl, fun hnot ↦ absurd h0 hnot, by rwa [hent0], ?_, hpos, ?_⟩
    · simp [hent0]
    · simpa using hgrad
  · obtain ⟨aIn, haIn, -⟩ :=
      existsUnique_isInHyperplaneVec_of_interior_regionPair hP h0 hF₁ hintB
    obtain ⟨aOut, haOut, -⟩ :=
      existsUnique_isOutHyperplaneVec_of_interior_regionPair hP hF₂ hintB
    obtain ⟨vStar, hvStar, hneg, hpos, hgrad⟩ :=
      hasGradientAt_raySecant_of_mem_interior_regionPair hP h0 haIn haOut hf_diff hf_ray hv
    exact ⟨aIn, aOut, vStar, rayWeight P v / ⟪aIn, v⟫,
      fun hin ↦ absurd hin h0, fun _ ↦ ⟨F₁, F₂, rfl, haIn, haOut⟩,
      fun hin ↦ absurd hin h0, fun _ ↦ rfl, hvStar, hneg, hpos, hgrad⟩

end Lemma2

/-! ### 3. Local Midpoint Convexity Across Adjacent Regions -/

section LocalMidpoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma continuousOn_proj_ray_of_pos {a : E} {S : Set E}
    (hpos : ∀ w ∈ S, 0 < ⟪a, w⟫) :
    ContinuousOn (fun w : E ↦ ⟪a, w⟫⁻¹ • w) S :=
  (ContinuousOn.inv₀
    (continuous_inner.comp (continuous_const.prodMk continuous_id)).continuousOn
    fun w hw ↦ (hpos w hw).ne').smul continuousOn_id

private lemma regionGradOrigin_continuousOn {P F : Set E} (hP : Convex.IsPolytope P)
    (hint : (interior P).Nonempty) {aOut : E} (ha : IsOutHyperplaneVec P F aOut)
    {f : E → ℝ} (hf_cont : ContinuousOn f P) (hf_diff : ContDiffOn ℝ 1 f (P \ {0})) :
    ContinuousOn (regionGradOrigin f P aOut) (regionOrigin P F ∩ (interior P \ {0})) := by
  let S : Set E := regionOrigin P F ∩ (interior P \ {0})
  have hpos : ∀ w ∈ S, 0 < ⟪aOut, w⟫ := fun w hw ↦
    ha.inner_pos_of_mem_rayExit ((mem_regionOrigin_iff.mp hw.1).2.resolve_left hw.2.2).2
  have hmaps : MapsTo (fun w : E ↦ ⟪aOut, w⟫⁻¹ • w) S (P \ {0}) := fun w hw ↦ by
    have hwF := ((mem_regionOrigin_iff.mp hw.1).2.resolve_left hw.2.2).2
    have hmem : ⟪aOut, w⟫⁻¹ • w ∈ F := by rwa [← ha.rayExit_eq_inv_inner_smul hwF]
    refine ⟨ha.1.1.subset hmem, fun h0eq ↦ ?_⟩
    have h0' : ⟪aOut, w⟫⁻¹ • w = 0 := h0eq
    have h1 : ⟪aOut, ⟪aOut, w⟫⁻¹ • w⟫ = 1 := by
      rw [isOutHyperplaneVec_def] at ha; rw [ha.2.2] at hmem; exact hmem.2
    rw [h0', inner_zero_right] at h1; norm_num at h1
  have hπ_cont : ContinuousOn (fun w : E ↦ ⟪aOut, w⟫⁻¹ • w) S :=
    continuousOn_proj_ray_of_pos hpos
  have hfπ : ContinuousOn (fun w : E ↦ f (⟪aOut, w⟫⁻¹ • w)) S :=
    hf_cont.comp hπ_cont (hmaps.mono_right sdiff_subset)
  have hGπ : ContinuousOn (fun w : E ↦ gradientWithin f (P \ {0}) (⟪aOut, w⟫⁻¹ • w)) S :=
    (continuousOn_gradientWithin_sdiff_zero hP.convex hint hf_diff).comp hπ_cont hmaps
  have hinn : ContinuousOn
      (fun w : E ↦ ⟪gradientWithin f (P \ {0}) (⟪aOut, w⟫⁻¹ • w), ⟪aOut, w⟫⁻¹ • w⟫) S :=
    continuous_inner.comp_continuousOn (hGπ.prodMk hπ_cont)
  exact (((hfπ.sub continuousOn_const).sub hinn).smul continuousOn_const).add hGπ

private lemma regionGradPair_continuousOn {P F₁ F₂ : Set E} (hP : Convex.IsPolytope P)
    (hint : (interior P).Nonempty) (h0 : (0 : E) ∉ P)
    {aIn aOut : E} (haIn : IsInHyperplaneVec P F₁ aIn) (haOut : IsOutHyperplaneVec P F₂ aOut)
    {f : E → ℝ} (hf_diff : ContDiffOn ℝ 1 f (P \ {0})) :
    ContinuousOn (regionGradPair f P aIn aOut) (regionPair P F₁ F₂ ∩ interior P) := by
  let S : Set E := regionPair P F₁ F₂ ∩ interior P
  have haIn_pos : ∀ w ∈ S, 0 < ⟪aIn, w⟫ := fun w hw ↦
    haIn.inner_pos_of_mem_rayEntry (mem_regionPair_iff.mp hw.1).2.2.1
  have haOut_pos : ∀ w ∈ S, 0 < ⟪aOut, w⟫ := fun w hw ↦
    haOut.inner_pos_of_mem_rayExit (mem_regionPair_iff.mp hw.1).2.2.2
  have hD_ne : ∀ w ∈ S, ⟪aOut, w⟫⁻¹ - ⟪aIn, w⟫⁻¹ ≠ 0 := fun w hw ↦ by
    have hbd := inner_lt_one_lt_inner_of_mem_interior haIn haOut hw.2
    have h1 : ⟪aIn, w⟫⁻¹ < 1 := inv_lt_one_of_one_lt₀ hbd.2
    have h2 : 1 < ⟪aOut, w⟫⁻¹ := (one_lt_inv₀ (haOut_pos w hw)).mpr hbd.1
    linarith
  have hmaps_in : MapsTo (fun w : E ↦ ⟪aIn, w⟫⁻¹ • w) S (P \ {0}) := fun w hw ↦ by
    have hw₁ : rayEntry P w ∈ F₁ := (mem_regionPair_iff.mp hw.1).2.2.1
    have hmem : ⟪aIn, w⟫⁻¹ • w ∈ F₁ := by rwa [← haIn.rayEntry_eq_inv_inner_smul hw₁]
    exact ⟨haIn.1.1.subset hmem, fun h0eq ↦ h0 (h0eq ▸ haIn.1.1.subset hmem)⟩
  have hmaps_out : MapsTo (fun w : E ↦ ⟪aOut, w⟫⁻¹ • w) S (P \ {0}) := fun w hw ↦ by
    have hw₂ : rayExit P w ∈ F₂ := (mem_regionPair_iff.mp hw.1).2.2.2
    have hmem : ⟪aOut, w⟫⁻¹ • w ∈ F₂ := by rwa [← haOut.rayExit_eq_inv_inner_smul hw₂]
    exact ⟨haOut.1.1.subset hmem, fun h0eq ↦ h0 (h0eq ▸ haOut.1.1.subset hmem)⟩
  have hπIn := continuousOn_proj_ray_of_pos haIn_pos
  have hπOut := continuousOn_proj_ray_of_pos haOut_pos
  have hf_cont : ContinuousOn f (P \ {0}) := hf_diff.continuousOn
  have hfIn : ContinuousOn (fun w : E ↦ f (⟪aIn, w⟫⁻¹ • w)) S := hf_cont.comp hπIn hmaps_in
  have hfOut : ContinuousOn (fun w : E ↦ f (⟪aOut, w⟫⁻¹ • w)) S := hf_cont.comp hπOut hmaps_out
  have hGIn : ContinuousOn (fun w : E ↦ gradientWithin f (P \ {0}) (⟪aIn, w⟫⁻¹ • w)) S :=
    (continuousOn_gradientWithin_sdiff_zero hP.convex hint hf_diff).comp hπIn hmaps_in
  have hGOut : ContinuousOn (fun w : E ↦ gradientWithin f (P \ {0}) (⟪aOut, w⟫⁻¹ • w)) S :=
    (continuousOn_gradientWithin_sdiff_zero hP.convex hint hf_diff).comp hπOut hmaps_out
  have hiIn : ContinuousOn (fun w : E ↦ ⟪aIn, w⟫) S :=
    (continuous_inner.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hiOut : ContinuousOn (fun w : E ↦ ⟪aOut, w⟫) S :=
    (continuous_inner.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hiIn_inv : ContinuousOn (fun w : E ↦ ⟪aIn, w⟫⁻¹) S :=
    hiIn.inv₀ fun w hw ↦ (haIn_pos w hw).ne'
  have hiOut_inv : ContinuousOn (fun w : E ↦ ⟪aOut, w⟫⁻¹) S :=
    hiOut.inv₀ fun w hw ↦ (haOut_pos w hw).ne'
  have hD : ContinuousOn (fun w : E ↦ ⟪aOut, w⟫⁻¹ - ⟪aIn, w⟫⁻¹) S := hiOut_inv.sub hiIn_inv
  have hα : ContinuousOn (fun w : E ↦ (⟪aOut, w⟫⁻¹ - 1) / (⟪aOut, w⟫⁻¹ - ⟪aIn, w⟫⁻¹)) S :=
    (hiOut_inv.sub continuousOn_const).div hD hD_ne
  have hr : ContinuousOn
      (fun w : E ↦ (f (⟪aOut, w⟫⁻¹ • w) - f (⟪aIn, w⟫⁻¹ • w)) / (⟪aOut, w⟫⁻¹ - ⟪aIn, w⟫⁻¹)) S :=
    (hfOut.sub hfIn).div hD hD_ne
  have hδIn : ContinuousOn
      (fun w : E ↦
        (f (⟪aOut, w⟫⁻¹ • w) - f (⟪aIn, w⟫⁻¹ • w)) / (⟪aOut, w⟫⁻¹ - ⟪aIn, w⟫⁻¹) / ⟪aIn, w⟫ -
        ⟪gradientWithin f (P \ {0}) (⟪aIn, w⟫⁻¹ • w), ⟪aIn, w⟫⁻¹ • w⟫) S :=
    (hr.div hiIn fun w hw ↦ (haIn_pos w hw).ne').sub
      (continuous_inner.comp_continuousOn (hGIn.prodMk hπIn))
  have hδOut : ContinuousOn
      (fun w : E ↦
        (f (⟪aOut, w⟫⁻¹ • w) - f (⟪aIn, w⟫⁻¹ • w)) / (⟪aOut, w⟫⁻¹ - ⟪aIn, w⟫⁻¹) / ⟪aOut, w⟫ -
        ⟪gradientWithin f (P \ {0}) (⟪aOut, w⟫⁻¹ • w), ⟪aOut, w⟫⁻¹ • w⟫) S :=
    (hr.div hiOut fun w hw ↦ (haOut_pos w hw).ne').sub
      (continuous_inner.comp_continuousOn (hGOut.prodMk hπOut))
  exact ((hα.div hiIn fun w hw ↦ (haIn_pos w hw).ne').smul
      ((hδIn.smul continuousOn_const).add hGIn)).add
    (((continuousOn_const.sub hα).div hiOut fun w hw ↦ (haOut_pos w hw).ne').smul
      ((hδOut.smul continuousOn_const).add hGOut))

private lemma inner_le_sub_of_convexOn_interior_hasGradientAt {B : Set E}
    (hB_conv : Convex ℝ B) (hB_int : (interior B).Nonempty)
    {g : E → ℝ} (hg_conv : ConvexOn ℝ B g) (hg_cont : ContinuousOn g B)
    {G : E → E} (hG_grad : ∀ w ∈ interior B, HasGradientAt g (G w) w)
    {v y : E} (hvB : v ∈ B) (hyB : y ∈ B) (hG_cont : ContinuousWithinAt G B v) :
    ⟪G v, y - v⟫ ≤ g y - g v := by
  obtain ⟨u₀, hu₀⟩ := hB_int
  let t : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 2)
  let vk : ℕ → E := fun k ↦ t k • u₀ + (1 - t k) • v
  let yk : ℕ → E := fun k ↦ t k • u₀ + (1 - t k) • y
  have ht_Ioo : ∀ k : ℕ, t k ∈ Ioo (0 : ℝ) 1 := fun k ↦ by
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    refine ⟨div_pos zero_lt_one hk, (div_lt_one hk).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  have hmem_int : ∀ {z : E} (hzB : z ∈ B) (k : ℕ),
      t k • u₀ + (1 - t k) • z ∈ interior B := fun {z} hzB k ↦ by
    by_cases heq : u₀ = z
    · subst heq; simpa [← add_smul] using hu₀
    · exact hB_conv.openSegment_interior_self_subset_interior hu₀ hzB
        ⟨t k, 1 - t k, (ht_Ioo k).1, sub_pos.mpr (ht_Ioo k).2, by ring, rfl⟩
  have hineq_k : ∀ k : ℕ, ⟪G (vk k), (1 - t k) • (y - v)⟫ ≤ g (yk k) - g (vk k) := fun k ↦ by
    have hvk_int : vk k ∈ interior B := hmem_int hvB k
    have hyk_int : yk k ∈ interior B := hmem_int hyB k
    have hdiff_eq : yk k - vk k = (1 - t k) • (y - v) := by
      dsimp only [vk, yk]; module
    let L : ℝ →ᵃ[ℝ] E := AffineMap.lineMap (vk k) (yk k)
    have hL_maps : MapsTo L (Icc (0 : ℝ) 1) B := fun s hs ↦
      hB_conv.lineMap_mem (interior_subset hvk_int) (interior_subset hyk_int) hs
    have hφ_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) (g ∘ L) :=
      (hg_conv.comp_affineMap L).subset hL_maps (convex_Icc 0 1)
    have hφ_deriv : HasDerivAt (g ∘ L) ⟪G (vk k), yk k - vk k⟫ 0 := by
      have h0 : HasFDerivAt g (toDual ℝ E (G (vk k))) (L 0) := by
        rw [AffineMap.lineMap_apply_zero]; exact (hG_grad (vk k) hvk_int).hasFDerivAt
      convert h0.comp_hasDerivAt 0 AffineMap.hasDerivAt_lineMap using 1
      rw [toDual_apply_apply]
    have hslope := hφ_conv.le_slope_of_hasDerivAt (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_lt_one hφ_deriv
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one, sub_zero, div_one] at hslope
    rwa [← hdiff_eq]
  have ht_lim : Tendsto t atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1t_lim : Tendsto (fun k : ℕ ↦ 1 - t k) atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.sub ht_lim
  have hvk_lim : Tendsto vk atTop (𝓝 v) := by
    simpa [vk] using (ht_lim.smul_const u₀).add (h1t_lim.smul_const v)
  have hyk_lim : Tendsto yk atTop (𝓝 y) := by
    simpa [yk] using (ht_lim.smul_const u₀).add (h1t_lim.smul_const y)
  have hvk_nhds : Tendsto vk atTop (𝓝[B] v) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within vk hvk_lim
      (Eventually.of_forall fun k ↦ interior_subset (hmem_int hvB k))
  have hyk_nhds : Tendsto yk atTop (𝓝[B] y) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within yk hyk_lim
      (Eventually.of_forall fun k ↦ interior_subset (hmem_int hyB k))
  have hlhs : Tendsto (fun k : ℕ ↦ ⟪G (vk k), (1 - t k) • (y - v)⟫) atTop (𝓝 ⟪G v, y - v⟫) := by
    have hG_lim : Tendsto (fun k ↦ G (vk k)) atTop (𝓝 (G v)) := hG_cont.tendsto.comp hvk_nhds
    simpa using hG_lim.inner (h1t_lim.smul_const (y - v))
  have hrhs : Tendsto (fun k : ℕ ↦ g (yk k) - g (vk k)) atTop (𝓝 (g y - g v)) :=
    ((hg_cont y hyB).tendsto.comp hyk_nhds).sub ((hg_cont v hvB).tendsto.comp hvk_nhds)
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hineq_k)

private lemma exists_region_mem_segment_dir [Nontrivial E] {P : Set E}
    (hP : Convex.IsPolytope P) (hint : (interior P).Nonempty)
    (v d : E) {r : ℝ} (hr : 0 < r) (hseg : ∀ s ∈ Icc (0 : ℝ) r, v + s • d ∈ P) :
    ∃ B ∈ fullDimRegions P, ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧
      v ∈ B ∧ ∀ s ∈ Icc (0 : ℝ) δ, v + s • d ∈ B := by
  classical
  let finR : Finset (Set E) := (finite_fullDimRegions hP).toFinset
  have hcov : (⋃ B ∈ finR, B) = P := by
    simpa [finR, (finite_fullDimRegions hP).coe_toFinset] using biUnion_fullDimRegions_eq hP hint
  let miss : Finset (Set E) := finR.filter fun B ↦ v ∉ B
  have hex_rB : ∀ B ∈ miss, ∃ δB > 0, ∀ s : ℝ, |s| < δB → v + s • d ∉ B := fun B hB ↦ by
    have hBmem : B ∈ fullDimRegions P := (finite_fullDimRegions hP).mem_toFinset.mp
      (Finset.mem_filter.mp hB).1
    have hB_open : IsOpen Bᶜ := (isClosed_of_mem_fullDimRegions hP hBmem).isOpen_compl
    have hvBc : v ∈ Bᶜ := (Finset.mem_filter.mp hB).2
    have hcont : Continuous (fun s : ℝ ↦ v + s • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    obtain ⟨δB, hδB, hsub⟩ := Metric.isOpen_iff.mp (hB_open.preimage hcont) 0 (by simpa using hvBc)
    exact ⟨δB, hδB, fun s hs ↦ hsub (by simpa [Metric.mem_ball, Real.dist_eq] using hs)⟩
  choose δB hδB_pos hδB_out using fun B : miss ↦ hex_rB B.1 B.2
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧
      ∀ (B : Set E) (hB : B ∈ miss), δ < δB ⟨B, hB⟩ := by
    rcases miss.eq_empty_or_nonempty with hm_empty | hm_ne
    · refine ⟨r, hr, le_rfl, fun B hB ↦ ?_⟩
      rw [hm_empty] at hB
      exact False.elim (Finset.notMem_empty B hB)
    · have hm_att : miss.attach.Nonempty := Finset.attach_nonempty_iff.mpr hm_ne
      let m : ℝ := miss.attach.inf' hm_att fun B ↦ δB B / 2
      have hm_pos : 0 < m := (Finset.lt_inf'_iff hm_att).mpr fun B _ ↦ half_pos (hδB_pos B)
      refine ⟨min r m, lt_min hr hm_pos, min_le_left _ _, fun B hB ↦ ?_⟩
      have hle : m ≤ δB ⟨B, hB⟩ / 2 := Finset.inf'_le (fun X ↦ δB X / 2) (Finset.mem_attach _ _)
      have h1 : min r m ≤ δB ⟨B, hB⟩ / 2 := (min_le_right _ _).trans hle
      linarith [hδB_pos ⟨B, hB⟩]
  obtain ⟨δ, hδ_pos, hδ_le, hδ_lt⟩ := hδ_ex
  have hδ_memP : v + δ • d ∈ P := hseg δ ⟨hδ_pos.le, hδ_le⟩
  obtain ⟨B, hB_fin, hB_mem⟩ := mem_iUnion₂.mp (hcov.symm ▸ hδ_memP)
  have hB_reg : B ∈ fullDimRegions P := (finite_fullDimRegions hP).mem_toFinset.mp hB_fin
  have hvB : v ∈ B := by
    by_contra hv_not
    have hB_miss : B ∈ miss := Finset.mem_filter.mpr ⟨hB_fin, hv_not⟩
    have hlt : |δ| < δB ⟨B, hB_miss⟩ := by rw [abs_of_pos hδ_pos]; exact hδ_lt B hB_miss
    exact hδB_out ⟨B, hB_miss⟩ δ hlt hB_mem
  refine ⟨B, hB_reg, δ, hδ_pos, hδ_le, hvB, fun s hs ↦ ?_⟩
  have hB_conv := convex_of_mem_fullDimRegions hP hB_reg
  have hcomb : v + s • d = (1 - s / δ) • v + (s / δ) • (v + δ • d) := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hδ_pos.ne']
    module
  rw [hcomb]
  exact hB_conv hvB hB_mem (sub_nonneg.mpr ((div_le_one hδ_pos).mpr hs.2))
    (div_nonneg hs.1 hδ_pos.le) (sub_add_cancel 1 (s / δ))

/-- **Local midpoint convexity of `raySecant P f` across adjacent regions**: at any
`v ∈ interior P \ {0}` and direction `d`, if `raySecant P f` is convex on every region
`B ∈ fullDimRegions P`, then `g(v) ≤ (g(v - η • d) + g(v + η • d)) / 2` for all sufficiently
small `η > 0`. -/
theorem local_midpoint_raySecant_of_regions [Nontrivial E] {P : Set E}
    (hP : Convex.IsPolytope P) (hint : (interior P).Nonempty)
    {f : E → ℝ} (hf_cont : ContinuousOn f P) (hf_diff : ContDiffOn ℝ 1 f (P \ {0}))
    (hf_ray : IsRayConcaveOn P f)
    (hg_regions : ∀ B ∈ fullDimRegions P, ConvexOn ℝ B (raySecant P f))
    {v d : E} (hvint : v ∈ interior P) (hvne : v ≠ 0) :
    ∃ ε > 0, (∀ η ∈ Icc (-ε) ε, v + η • d ∈ interior P \ {0}) ∧
      ∀ η ∈ Ioo (0 : ℝ) ε,
        raySecant P f v ≤ (raySecant P f (v - η • d) + raySecant P f (v + η • d)) / 2 := by
  have hopen : IsOpen (interior P \ {0}) := isOpen_interior.sdiff isClosed_singleton
  have hcont : Continuous (fun s : ℝ ↦ v + s • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp (hopen.preimage hcont) 0
    (by simpa using ⟨hvint, hvne⟩)
  have hseg_r : ∀ s ∈ Icc (-(r / 2)) (r / 2), v + s • d ∈ interior P \ {0} := fun s hs ↦
    hr_ball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hs.1, hr], by linarith [hs.2, hr]⟩)
  obtain ⟨Bt, hBt_reg, δt, hδt_pos, -, hvBt, hseg_t⟩ :=
    exists_region_mem_segment_dir hP hint v d (half_pos hr)
      fun s hs ↦ interior_subset (hseg_r s ⟨by linarith [hs.1, hr], hs.2⟩).1
  obtain ⟨Bs, hBs_reg, δs, hδs_pos, -, hvBs, hseg_s⟩ :=
    exists_region_mem_segment_dir hP hint v (-d) (half_pos hr) fun s hs ↦ by
      rw [smul_neg, ← neg_smul]
      exact interior_subset (hseg_r (-s) ⟨by linarith [hs.2], by linarith [hs.1, hr]⟩).1
  let ε : ℝ := min (r / 2) (min δs δt)
  have hε_pos : 0 < ε := lt_min (half_pos hr) (lt_min hδs_pos hδt_pos)
  refine ⟨ε, hε_pos, fun η hη ↦ hseg_r η ⟨by linarith [hη.1, min_le_left (r / 2) (min δs δt)],
      by linarith [hη.2, min_le_left (r / 2) (min δs δt)]⟩, fun η hη ↦ ?_⟩
  have hη_t : η ≤ δt := hη.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη_s : η ≤ δs := hη.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hv_plus_Bt : v + η • d ∈ Bt := hseg_t η ⟨hη.1.le, hη_t⟩
  have hv_minus_Bs : v - η • d ∈ Bs := by
    simpa [sub_eq_add_neg, smul_neg] using hseg_s η ⟨hη.1.le, hη_s⟩
  have hvP : v ∈ P := interior_subset hvint
  have hsec_cont : ContinuousOn (raySecant P f) P := continuousOn_raySecant hP hint hf_cont
  have hBt_conv := convex_of_mem_fullDimRegions hP hBt_reg
  have hBs_conv := convex_of_mem_fullDimRegions hP hBs_reg
  have hBt_gconv := hg_regions Bt hBt_reg
  have hBs_gconv := hg_regions Bs hBs_reg
  have hBt_gcont : ContinuousOn (raySecant P f) Bt :=
    hsec_cont.mono (subset_of_mem_fullDimRegions hBt_reg)
  have hBs_gcont : ContinuousOn (raySecant P f) Bs :=
    hsec_cont.mono (subset_of_mem_fullDimRegions hBs_reg)
  by_cases h0 : (0 : E) ∈ P
  · rw [fullDimRegions_of_zero_mem h0] at hBs_reg hBt_reg
    obtain ⟨Fs, hFs, hBs_eq, hBs_int⟩ := hBs_reg
    obtain ⟨Ft, hFt, hBt_eq, hBt_int⟩ := hBt_reg
    subst hBs_eq; subst hBt_eq
    obtain ⟨asOut, hasOut, -⟩ :=
      existsUnique_isOutHyperplaneVec_of_interior_regionOrigin hP h0 hFs hBs_int
    obtain ⟨atOut, hatOut, -⟩ :=
      existsUnique_isOutHyperplaneVec_of_interior_regionOrigin hP h0 hFt hBt_int
    have hGs_cont :
        ContinuousWithinAt (regionGradOrigin f P asOut) (regionOrigin P Fs) v := by
      have hc :=
        (regionGradOrigin_continuousOn hP hint hasOut hf_cont hf_diff) v ⟨hvBs, hvint, hvne⟩
      have hsub : regionOrigin P Fs ∩ (interior P \ {0}) ∈ 𝓝[regionOrigin P Fs] v :=
        inter_mem self_mem_nhdsWithin <| nhdsWithin_le_nhds <|
          (isOpen_interior.sdiff isClosed_singleton).mem_nhds ⟨hvint, hvne⟩
      exact hc.mono_of_mem_nhdsWithin hsub
    have hGt_cont :
        ContinuousWithinAt (regionGradOrigin f P atOut) (regionOrigin P Ft) v := by
      have hc :=
        (regionGradOrigin_continuousOn hP hint hatOut hf_cont hf_diff) v ⟨hvBt, hvint, hvne⟩
      have hsub : regionOrigin P Ft ∩ (interior P \ {0}) ∈ 𝓝[regionOrigin P Ft] v :=
        inter_mem self_mem_nhdsWithin <| nhdsWithin_le_nhds <|
          (isOpen_interior.sdiff isClosed_singleton).mem_nhds ⟨hvint, hvne⟩
      exact hc.mono_of_mem_nhdsWithin hsub
    have h1 := inner_le_sub_of_convexOn_interior_hasGradientAt hBt_conv hBt_int hBt_gconv hBt_gcont
      (fun w hw ↦ hasGradientAt_regionGradOrigin hP h0 hFt hatOut hf_diff hw) hvBt hv_plus_Bt
      hGt_cont
    have h2 := inner_le_sub_of_convexOn_interior_hasGradientAt hBs_conv hBs_int hBs_gconv hBs_gcont
      (fun w hw ↦ hasGradientAt_regionGradOrigin hP h0 hFs hasOut hf_diff hw) hvBs hv_minus_Bs
      hGs_cont
    rw [show v + η • d - v = η • d by module, inner_smul_right] at h1
    rw [show v - η • d - v = (-η) • d by module, inner_smul_right] at h2
    have hex_P : rayExit P v ∈ P := rayExit_mem hP.isCompact hvP hvne
    have hex_pos : 0 < rayExitScalar P v := rayExitScalar_pos hP.isCompact hvP hvne
    obtain ⟨vStar, hvStar, hmvt⟩ := exists_mvt_openSegment hP hf_cont hf_diff h0 hex_P
      fun t ht ↦ ⟨hP.convex h0 hex_P (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t), by
        have ht_eq : (1 - t) • (0 : E) + t • rayExit P v = (t * rayExitScalar P v) • v := by
          rw [smul_zero, zero_add, rayExit_def, smul_smul]
        rw [ht_eq]
        exact smul_ne_zero (mul_pos ht.1 hex_pos).ne' hvne⟩
    have hvStar' : vStar ∈ openSegment ℝ (rayEntry P v) (rayExit P v) := by
      rwa [rayEntry_eq_zero_of_zero_mem h0 v]
    have hδPlus : 0 ≤ f (rayExit P v) - f 0 -
        ⟪gradientWithin f (P \ {0}) (rayExit P v), rayExit P v⟫ := by
      rw [hmvt, sub_zero, ← inner_sub_left]
      exact (inner_gradientWithin_ray_signs hP hf_diff hf_ray hvP hvne hvStar').1
    have hv_Fs : rayExit P v ∈ Fs := ((mem_regionOrigin_iff.mp hvBs).2.resolve_left hvne).2
    have hv_Ft : rayExit P v ∈ Ft := ((mem_regionOrigin_iff.mp hvBt).2.resolve_left hvne).2
    have has_v_eq : ⟪asOut, v⟫ = ⟪atOut, v⟫ :=
      inv_inj.mp ((hasOut.rayExitScalar_eq_inv_inner hv_Fs).symm.trans
        (hatOut.rayExitScalar_eq_inv_inner hv_Ft))
    have hplus_Ft : rayExit P (v + η • d) ∈ Ft := by
      have hne_p : v + η • d ≠ 0 := (hseg_r η
        ⟨by linarith [hη.1, min_le_left (r / 2) (min δs δt)],
         by linarith [hη.2, min_le_left (r / 2) (min δs δt)]⟩).2
      exact ((mem_regionOrigin_iff.mp hv_plus_Bt).2.resolve_left hne_p).2
    have hat_pos : 0 < ⟪atOut, v + η • d⟫ := hatOut.inner_pos_of_mem_rayExit hplus_Ft
    have hle_out : ⟪asOut, v + η • d⟫ ≤ ⟪atOut, v + η • d⟫ := by
      have h1_le : ⟪asOut, rayExit P (v + η • d)⟫ ≤ 1 :=
        (isOutHyperplaneVec_def P Fs asOut |>.mp hasOut).2.1 _ (hatOut.1.1.subset hplus_Ft)
      rw [hatOut.rayExit_eq_inv_inner_smul hplus_Ft, inner_smul_right, inv_mul_le_iff₀ hat_pos,
        mul_one] at h1_le
      exact h1_le
    have hd_out : ⟪asOut - atOut, d⟫ ≤ 0 := by
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, has_v_eq] at hle_out
      have hmul : η * ⟪asOut - atOut, d⟫ ≤ 0 := by rw [inner_sub_left]; linarith
      nlinarith [hη.1]
    have hG_diff : ⟪regionGradOrigin f P asOut v - regionGradOrigin f P atOut v, d⟫ ≤ 0 := by
      have hex_s : ⟪asOut, v⟫⁻¹ • v = rayExit P v := (hasOut.rayExit_eq_inv_inner_smul hv_Fs).symm
      have hex_t : ⟪atOut, v⟫⁻¹ • v = rayExit P v := (hatOut.rayExit_eq_inv_inner_smul hv_Ft).symm
      dsimp only [regionGradOrigin]
      rw [hex_s, hex_t]
      have heq_sub :
          ((f (rayExit P v) - f 0 - ⟪gradientWithin f (P \ {0}) (rayExit P v), rayExit P v⟫) •
              asOut + gradientWithin f (P \ {0}) (rayExit P v)) -
            ((f (rayExit P v) - f 0 - ⟪gradientWithin f (P \ {0}) (rayExit P v), rayExit P v⟫) •
              atOut + gradientWithin f (P \ {0}) (rayExit P v)) =
            (f (rayExit P v) - f 0 - ⟪gradientWithin f (P \ {0}) (rayExit P v), rayExit P v⟫) •
              (asOut - atOut) := by module
      rw [heq_sub, inner_smul_left, conj_trivial]
      exact mul_nonpos_of_nonneg_of_nonpos hδPlus hd_out
    rw [inner_sub_left] at hG_diff
    have hcomp : η * ⟪regionGradOrigin f P asOut v, d⟫ ≤ η * ⟪regionGradOrigin f P atOut v, d⟫ :=
      mul_le_mul_of_nonneg_left (by linarith) hη.1.le
    linarith
  · rw [fullDimRegions_of_zero_notMem h0] at hBs_reg hBt_reg
    obtain ⟨Fs₁, Fs₂, hFs₁, hFs₂, hBs_eq, hBs_int⟩ := hBs_reg
    obtain ⟨Ft₁, Ft₂, hFt₁, hFt₂, hBt_eq, hBt_int⟩ := hBt_reg
    subst hBs_eq; subst hBt_eq
    obtain ⟨asIn, hasIn, -⟩ :=
      existsUnique_isInHyperplaneVec_of_interior_regionPair hP h0 hFs₁ hBs_int
    obtain ⟨asOut, hasOut, -⟩ :=
      existsUnique_isOutHyperplaneVec_of_interior_regionPair hP hFs₂ hBs_int
    obtain ⟨atIn, hatIn, -⟩ :=
      existsUnique_isInHyperplaneVec_of_interior_regionPair hP h0 hFt₁ hBt_int
    obtain ⟨atOut, hatOut, -⟩ :=
      existsUnique_isOutHyperplaneVec_of_interior_regionPair hP hFt₂ hBt_int
    have hGs_cont :
        ContinuousWithinAt (regionGradPair f P asIn asOut) (regionPair P Fs₁ Fs₂) v := by
      have hc := (regionGradPair_continuousOn hP hint h0 hasIn hasOut hf_diff) v ⟨hvBs, hvint⟩
      have hsub : regionPair P Fs₁ Fs₂ ∩ interior P ∈ 𝓝[regionPair P Fs₁ Fs₂] v :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_interior.mem_nhds hvint))
      exact hc.mono_of_mem_nhdsWithin hsub
    have hGt_cont :
        ContinuousWithinAt (regionGradPair f P atIn atOut) (regionPair P Ft₁ Ft₂) v := by
      have hc := (regionGradPair_continuousOn hP hint h0 hatIn hatOut hf_diff) v ⟨hvBt, hvint⟩
      have hsub : regionPair P Ft₁ Ft₂ ∩ interior P ∈ 𝓝[regionPair P Ft₁ Ft₂] v :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_interior.mem_nhds hvint))
      exact hc.mono_of_mem_nhdsWithin hsub
    have h1 := inner_le_sub_of_convexOn_interior_hasGradientAt hBt_conv hBt_int hBt_gconv hBt_gcont
      (fun w hw ↦ hasGradientAt_regionGradPair h0 hatIn hatOut hf_diff hw)
      hvBt hv_plus_Bt hGt_cont
    have h2 := inner_le_sub_of_convexOn_interior_hasGradientAt hBs_conv hBs_int hBs_gconv hBs_gcont
      (fun w hw ↦ hasGradientAt_regionGradPair h0 hasIn hasOut hf_diff hw)
      hvBs hv_minus_Bs hGs_cont
    rw [show v + η • d - v = η • d by module, inner_smul_right] at h1
    rw [show v - η • d - v = (-η) • d by module, inner_smul_right] at h2
    obtain ⟨-, -, hvs₁, hvs₂⟩ := mem_regionPair_iff.mp hvBs
    obtain ⟨-, -, hvt₁, hvt₂⟩ := mem_regionPair_iff.mp hvBt
    have hasIn_pos : 0 < ⟪asIn, v⟫ := hasIn.inner_pos_of_mem_rayEntry hvs₁
    have hasOut_pos : 0 < ⟪asOut, v⟫ := hasOut.inner_pos_of_mem_rayExit hvs₂
    have hasIn_eq : ⟪asIn, v⟫ = ⟪atIn, v⟫ :=
      inv_inj.mp ((hasIn.rayEntryScalar_eq_inv_inner hvs₁).symm.trans
        (hatIn.rayEntryScalar_eq_inv_inner hvt₁))
    have hasOut_eq : ⟪asOut, v⟫ = ⟪atOut, v⟫ :=
      inv_inj.mp ((hasOut.rayExitScalar_eq_inv_inner hvs₂).symm.trans
        (hatOut.rayExitScalar_eq_inv_inner hvt₂))
    have hen_eq_s : ⟪asIn, v⟫⁻¹ • v = rayEntry P v := (hasIn.rayEntry_eq_inv_inner_smul hvs₁).symm
    have hex_eq_s : ⟪asOut, v⟫⁻¹ • v = rayExit P v := (hasOut.rayExit_eq_inv_inner_smul hvs₂).symm
    have hbd := inner_lt_one_lt_inner_of_mem_interior hasIn hasOut hvint
    have hD_ne : ⟪asOut, v⟫⁻¹ - ⟪asIn, v⟫⁻¹ ≠ 0 := by
      have h1' : ⟪asIn, v⟫⁻¹ < 1 := inv_lt_one_of_one_lt₀ hbd.2
      have h2' : 1 < ⟪asOut, v⟫⁻¹ := (one_lt_inv₀ hasOut_pos).mpr hbd.1
      linarith
    obtain ⟨vStar, hvStar, hmvt⟩ := exists_mvt_openSegment hP hf_cont hf_diff
      (rayEntry_mem hP.isCompact hvP hvne) (rayExit_mem hP.isCompact hvP hvne) fun t ht ↦ by
        have hmem := hP.convex (rayEntry_mem hP.isCompact hvP hvne)
          (rayExit_mem hP.isCompact hvP hvne) (sub_nonneg.mpr ht.2.le) ht.1.le
          (sub_add_cancel 1 t)
        exact ⟨hmem, fun h0eq ↦ h0 (h0eq ▸ hmem)⟩
    have hsigns := inner_gradientWithin_ray_signs hP hf_diff hf_ray hvP hvne hvStar
    let rVal : ℝ := (f (rayExit P v) - f (rayEntry P v)) / (⟪asOut, v⟫⁻¹ - ⟪asIn, v⟫⁻¹)
    have hrVal_eq : rVal = ⟪gradientWithin f (P \ {0}) vStar, v⟫ := by
      dsimp only [rVal]
      rw [hmvt, ← hex_eq_s, ← hen_eq_s, ← sub_smul, inner_smul_right, mul_div_cancel_left₀ _ hD_ne]
    let δIn : ℝ := rVal / ⟪asIn, v⟫ - ⟪gradientWithin f (P \ {0}) (rayEntry P v), rayEntry P v⟫
    let δOut : ℝ := rVal / ⟪asOut, v⟫ - ⟪gradientWithin f (P \ {0}) (rayExit P v), rayExit P v⟫
    have hδIn_nonpos : δIn ≤ 0 := by
      dsimp only [δIn]; rw [hrVal_eq]
      have hEq : ⟪gradientWithin f (P \ {0}) vStar, v⟫ / ⟪asIn, v⟫ -
          ⟪gradientWithin f (P \ {0}) (rayEntry P v), rayEntry P v⟫ =
          ⟪gradientWithin f (P \ {0}) vStar - gradientWithin f (P \ {0}) (rayEntry P v),
            rayEntry P v⟫ := by
        simp only [← hen_eq_s, inner_sub_left, inner_smul_right, div_eq_inv_mul, mul_sub]
      rw [hEq]; exact hsigns.2 h0
    have hδOut_nonneg : 0 ≤ δOut := by
      dsimp only [δOut]; rw [hrVal_eq]
      have hEq : ⟪gradientWithin f (P \ {0}) vStar, v⟫ / ⟪asOut, v⟫ -
          ⟪gradientWithin f (P \ {0}) (rayExit P v), rayExit P v⟫ =
          ⟪gradientWithin f (P \ {0}) vStar - gradientWithin f (P \ {0}) (rayExit P v),
            rayExit P v⟫ := by
        simp only [← hex_eq_s, inner_sub_left, inner_smul_right, div_eq_inv_mul, mul_sub]
      rw [hEq]; exact hsigns.1
    let α : ℝ := (⟪asOut, v⟫⁻¹ - 1) / (⟪asOut, v⟫⁻¹ - ⟪asIn, v⟫⁻¹)
    have hα_mem : α ∈ Icc (0 : ℝ) 1 := by
      dsimp only [α]
      rw [← rayWeight_eq_of_mem_regionPair_of_mem_interior hasIn hasOut hvBs hvint]
      exact rayWeight_mem_Icc hP.isCompact hvP hvne
    obtain ⟨-, -, hpt₁, hpt₂⟩ := mem_regionPair_iff.mp hv_plus_Bt
    have hatIn_pos : 0 < ⟪atIn, v + η • d⟫ := hatIn.inner_pos_of_mem_rayEntry hpt₁
    have hatOut_pos : 0 < ⟪atOut, v + η • d⟫ := hatOut.inner_pos_of_mem_rayExit hpt₂
    have hle_out : ⟪asOut, v + η • d⟫ ≤ ⟪atOut, v + η • d⟫ := by
      have h1_le : ⟪asOut, rayExit P (v + η • d)⟫ ≤ 1 :=
        (isOutHyperplaneVec_def P Fs₂ asOut |>.mp hasOut).2.1 _ (hatOut.1.1.subset hpt₂)
      rw [hatOut.rayExit_eq_inv_inner_smul hpt₂, inner_smul_right, inv_mul_le_iff₀ hatOut_pos,
        mul_one] at h1_le
      exact h1_le
    have hle_in : ⟪atIn, v + η • d⟫ ≤ ⟪asIn, v + η • d⟫ := by
      have h1_le : 1 ≤ ⟪asIn, rayEntry P (v + η • d)⟫ :=
        (isInHyperplaneVec_def P Fs₁ asIn |>.mp hasIn).2.1 _ (hatIn.1.1.subset hpt₁)
      rw [hatIn.rayEntry_eq_inv_inner_smul hpt₁, inner_smul_right, le_inv_mul_iff₀ hatIn_pos,
        mul_one] at h1_le
      exact h1_le
    have hd_out : ⟪asOut - atOut, d⟫ ≤ 0 := by
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        hasOut_eq] at hle_out
      have hmul : η * ⟪asOut - atOut, d⟫ ≤ 0 := by rw [inner_sub_left]; linarith
      nlinarith [hη.1]
    have hd_in : 0 ≤ ⟪asIn - atIn, d⟫ := by
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        hasIn_eq] at hle_in
      have hmul : 0 ≤ η * ⟪asIn - atIn, d⟫ := by rw [inner_sub_left]; linarith
      exact nonneg_of_mul_nonneg_right hmul hη.1
    have hGs_eq : regionGradPair f P asIn asOut v =
        (α / ⟪asIn, v⟫) • (δIn • asIn + gradientWithin f (P \ {0}) (rayEntry P v)) +
        ((1 - α) / ⟪asOut, v⟫) • (δOut • asOut + gradientWithin f (P \ {0}) (rayExit P v)) := by
      dsimp only [regionGradPair, α, δIn, δOut, rVal]
      rw [hen_eq_s, hex_eq_s]
    have hGt_eq : regionGradPair f P atIn atOut v =
        (α / ⟪asIn, v⟫) • (δIn • atIn + gradientWithin f (P \ {0}) (rayEntry P v)) +
        ((1 - α) / ⟪asOut, v⟫) • (δOut • atOut + gradientWithin f (P \ {0}) (rayExit P v)) := by
      dsimp only [regionGradPair, α, δIn, δOut, rVal]
      rw [← hasIn_eq, ← hasOut_eq, hen_eq_s, hex_eq_s]
    have hdiff_vec :
        regionGradPair f P asIn asOut v - regionGradPair f P atIn atOut v =
          ((α / ⟪asIn, v⟫) * δIn) • (asIn - atIn) +
            (((1 - α) / ⟪asOut, v⟫) * δOut) • (asOut - atOut) := by
      rw [hGs_eq, hGt_eq]
      module
    have hG_diff : ⟪regionGradPair f P asIn asOut v - regionGradPair f P atIn atOut v, d⟫ ≤ 0 := by
      rw [hdiff_vec, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
      have hterm1 : (α / ⟪asIn, v⟫) * δIn * ⟪asIn - atIn, d⟫ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hα_mem.1 hasIn_pos.le) hδIn_nonpos) hd_in
      have hterm2 : ((1 - α) / ⟪asOut, v⟫) * δOut * ⟪asOut - atOut, d⟫ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (div_nonneg (sub_nonneg.mpr hα_mem.2) hasOut_pos.le) hδOut_nonneg) hd_out
      linarith
    rw [inner_sub_left] at hG_diff
    have hcomp : η * ⟪regionGradPair f P asIn asOut v, d⟫ ≤
        η * ⟪regionGradPair f P atIn atOut v, d⟫ :=
      mul_le_mul_of_nonneg_left (by linarith) hη.1.le
    linarith

end LocalMidpoint

end Papers.arxiv_2105_03532
