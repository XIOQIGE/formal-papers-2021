/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osamu Hatori, "The Mazur–Ulam property for
   uniform algebras", arXiv:2107.01515, https://arxiv.org/abs/2107.01515, DOI:
   https://doi.org/10.4064/sm210703-11-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01515.Defs

import Mathlib.Analysis.Normed.Module.RCLike.Extend

/-!
# Spherical Faces, Representative Sets, and Induced Face Maps

This module formalizes Section 2 (plus the real-space counterparts used in Section 5) of Osamu
Hatori's *The Mazur–Ulam property for uniform algebras* (`arXiv:2107.01515`, `main.tex:258-388`,
`881-885`), establishing representative sets for maximal convex subsets of the unit sphere, the
coordinate bijections `I_B`, and the induced face map `\Psi = (\phi, \tau)`.

## Main declarations

* `Papers.arxiv_2107_01515.smul_mem_complexExtremeDuals`,
  `Papers.arxiv_2107_01515.smul_mem_realExtremeDuals`: unit-sphere scalar invariance of `Q`.
* `Papers.arxiv_2107_01515.complexFaceEquiv_equivalence`,
  `Papers.arxiv_2107_01515.realFaceEquiv_equivalence`,
  `Papers.arxiv_2107_01515.exists_isComplexRepSet`,
  `Papers.arxiv_2107_01515.exists_isRealRepSet`,
  `Papers.arxiv_2107_01515.norming_of_isComplexRepSet`,
  `Papers.arxiv_2107_01515.norming_of_isRealRepSet`: equivalence relation `\sim`
  (`Lemma \ref{lemma2}`), existence of representative sets `P`, and the norming property
  (`Definition \ref{def3}`, `main.tex:269-286`).
* `Papers.arxiv_2107_01515.existsUnique_complexFaceAt`,
  `Papers.arxiv_2107_01515.existsUnique_realFaceAt`,
  `Papers.arxiv_2107_01515.complexFaceCoords`,
  `Papers.arxiv_2107_01515.realFaceCoords`: unique face representation (`Lemma \ref{lemma4}`)
  and coordinate bijection `I_B` (`Definition \ref{def5}`, `main.tex:299-321`).
* `Papers.arxiv_2107_01515.complexPsi`, `Papers.arxiv_2107_01515.complexPhi`,
  `Papers.arxiv_2107_01515.complexTau`, `Papers.arxiv_2107_01515.sphereImage_complexFaceAt`,
  `Papers.arxiv_2107_01515.complexPhi_neg`, `Papers.arxiv_2107_01515.complexTau_neg`,
  `Papers.arxiv_2107_01515.complexPhi_apply_isometry`,
  `Papers.arxiv_2107_01515.realPsi`, `Papers.arxiv_2107_01515.realPhi`,
  `Papers.arxiv_2107_01515.realTau`, `Papers.arxiv_2107_01515.realPhi_indep`,
  `Papers.arxiv_2107_01515.realTau_eq_mul_one`,
  `Papers.arxiv_2107_01515.realPhi_apply_isometry_of_abs_eq_one`: induced face bijection
  `\Psi = (\phi, \tau)` and equations (2)–(4) (`Definition \ref{def7}`, `main.tex:331-388`,
  `881-885`).
-/

public section

open Set Metric

namespace Papers.arxiv_2107_01515

open scoped Pointwise

section Helpers

private lemma complex_star_mul_self {γ : ℂ} (hγ : γ ∈ sphere (0 : ℂ) 1) :
    star γ * γ = 1 := by
  have h1 : ‖γ‖ = 1 := mem_sphere_zero_iff_norm.mp hγ
  have h2 := Complex.mul_conj' γ
  rw [h1, Complex.ofReal_one, one_pow, mul_comm] at h2
  simpa using h2

private lemma complex_mul_star_self {γ : ℂ} (hγ : γ ∈ sphere (0 : ℂ) 1) :
    γ * star γ = 1 := by
  rw [mul_comm]
  exact complex_star_mul_self hγ

private lemma real_mul_self_of_mem_sphere {γ : ℝ} (hγ : γ ∈ sphere (0 : ℝ) 1) :
    γ * γ = 1 := by
  have h1 : |γ| = 1 := by
    rw [← Real.norm_eq_abs]
    exact mem_sphere_zero_iff_norm.mp hγ
  rcases abs_eq zero_le_one |>.mp h1 with rfl | rfl <;> norm_num

private noncomputable def smulSphereEquiv (𝕜 : Type*) {B : Type*}
    [NormedField 𝕜] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (γ : sphere (0 : 𝕜) 1) : sphere (0 : B) 1 ≃ᵢ sphere (0 : B) 1 where
  toFun x := ⟨γ.1 • x.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, mem_sphere_zero_iff_norm.mp γ.2,
      mem_sphere_zero_iff_norm.mp x.2, one_mul]⟩
  invFun x := ⟨γ.1⁻¹ • x.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, mem_sphere_zero_iff_norm.mp γ.2,
      mem_sphere_zero_iff_norm.mp x.2, inv_one, one_mul]⟩
  left_inv x := by
    have hγ : γ.1 ≠ 0 := by
      intro h0
      have h1 := mem_sphere_zero_iff_norm.mp γ.2
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    exact Subtype.ext (inv_smul_smul₀ hγ x.1)
  right_inv x := by
    have hγ : γ.1 ≠ 0 := by
      intro h0
      have h1 := mem_sphere_zero_iff_norm.mp γ.2
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    exact Subtype.ext (smul_inv_smul₀ hγ x.1)
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    change dist (γ.1 • x.1) (γ.1 • y.1) = dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      mem_sphere_zero_iff_norm.mp γ.2, one_mul]

theorem nontrivial_of_sphere_equiv {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1) : Nontrivial B₂ := by
  obtain ⟨x, hx⟩ := exists_norm_eq (E := B₁) zero_le_one
  have hx_sph : x ∈ sphere (0 : B₁) 1 := by simpa [mem_sphere_zero_iff_norm] using hx
  refine ⟨⟨(T ⟨x, hx_sph⟩).1, 0, fun h0 ↦ ?_⟩⟩
  have h1 := mem_sphere_zero_iff_norm.mp (T ⟨x, hx_sph⟩).2
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

theorem hausdorffDist_sphereImage {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedAddCommGroup B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {C₁ C₂ : Set B₁} (hC₁ : C₁ ⊆ sphere (0 : B₁) 1) (hC₂ : C₂ ⊆ sphere (0 : B₁) 1) :
    hausdorffDist (NormedSpace.sphereImage T C₁) (NormedSpace.sphereImage T C₂) =
      hausdorffDist C₁ C₂ := by
  let val₁ : sphere (0 : B₁) 1 → B₁ := Subtype.val
  have himg₁ : val₁ '' (val₁ ⁻¹' C₁) = C₁ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hC₁ hx⟩, hx, rfl⟩
  have himg₂ : val₁ '' (val₁ ⁻¹' C₂) = C₂ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hC₂ hx⟩, hx, rfl⟩
  rw [NormedSpace.sphereImage_def, NormedSpace.sphereImage_def,
    hausdorffDist_image isometry_subtype_coe, hausdorffDist_image T.isometry,
    ← hausdorffDist_image (isometry_subtype_coe : Isometry val₁),
    himg₁, himg₂]

theorem infDist_sphereImage {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedAddCommGroup B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    (a : sphere (0 : B₁) 1) {C : Set B₁} (hC : C ⊆ sphere (0 : B₁) 1) :
    infDist (T a).1 (NormedSpace.sphereImage T C) = infDist a.1 C := by
  let val₁ : sphere (0 : B₁) 1 → B₁ := Subtype.val
  have himg : val₁ '' (val₁ ⁻¹' C) = C := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hC hx⟩, hx, rfl⟩
  rw [NormedSpace.sphereImage_def, infDist_image isometry_subtype_coe,
    infDist_image T.isometry,
    ← infDist_image (isometry_subtype_coe : Isometry val₁),
    himg]

theorem complexFaceAt_smul {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (q : StrongDual ℂ B) {γ lam : ℂ} (hγ : γ ∈ sphere (0 : ℂ) 1) :
    complexFaceAt (γ • q) lam = complexFaceAt q (star γ * lam) := by
  ext a
  simp only [mem_complexFaceAt_iff, and_congr_right_iff]
  intro _
  change γ * q a = lam ↔ q a = star γ * lam
  constructor
  · intro h
    calc
      q a = (star γ * γ) * q a := by rw [complex_star_mul_self hγ, one_mul]
      _ = star γ * (γ * q a) := mul_assoc _ _ _
      _ = star γ * lam := by rw [h]
  · intro h
    calc
      γ * q a = γ * (star γ * lam) := by rw [h]
      _ = (γ * star γ) * lam := (mul_assoc _ _ _).symm
      _ = lam := by rw [complex_mul_star_self hγ, one_mul]

private lemma complexFaceAt_eq_sphereImage {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (q : StrongDual ℂ B) {γ lam : ℂ} (hγ : γ ∈ sphere (0 : ℂ) 1) :
    complexFaceAt (γ • q) lam =
      NormedSpace.sphereImage (smulSphereEquiv ℂ ⟨star γ, by
        rw [mem_sphere_zero_iff_norm, norm_star]
        exact mem_sphere_zero_iff_norm.mp hγ⟩)
        (complexFaceAt q lam) := by
  ext y
  rw [mem_complexFaceAt_iff, NormedSpace.mem_sphereImage_iff]
  constructor
  · rintro ⟨hy, hqy⟩
    have hγy : γ • y ∈ sphere (0 : B) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, mem_sphere_zero_iff_norm.mp hγ,
        mem_sphere_zero_iff_norm.mp hy, one_mul]
    refine ⟨⟨γ • y, hγy⟩, (mem_complexFaceAt_iff).mpr ⟨hγy, ?_⟩, ?_⟩
    · rw [map_smul, smul_eq_mul]
      exact hqy
    · change star γ • (γ • y) = y
      rw [smul_smul, complex_star_mul_self hγ, one_smul]
  · rintro ⟨x, hx, rfl⟩
    change star γ • x.1 ∈ sphere (0 : B) 1 ∧ (γ • q) (star γ • x.1) = lam
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_star,
        mem_sphere_zero_iff_norm.mp hγ, mem_sphere_zero_iff_norm.mp x.2, one_mul]
    · change γ * q (star γ • x.1) = lam
      rw [map_smul, smul_eq_mul, (mem_complexFaceAt_iff.mp hx).2, ← mul_assoc,
        complex_mul_star_self hγ, one_mul]

theorem complexFaceAt_neg_eq {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (q : StrongDual ℂ B) (lam : ℂ) :
    complexFaceAt q (-lam) = -complexFaceAt q lam := by
  ext a
  simp only [mem_complexFaceAt_iff, mem_neg, mem_sphere_zero_iff_norm, norm_neg, map_neg,
    and_congr_right_iff]
  intro _
  exact ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [← h, neg_neg]⟩

theorem realFaceAt_smul {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (q : StrongDual ℝ B) {γ lam : ℝ} (hγ : γ ∈ sphere (0 : ℝ) 1) :
    realFaceAt (γ • q) lam = realFaceAt q (γ * lam) := by
  ext a
  simp only [mem_realFaceAt_iff, and_congr_right_iff]
  intro _
  change γ * q a = lam ↔ q a = γ * lam
  constructor
  · intro h
    calc
      q a = (γ * γ) * q a := by rw [real_mul_self_of_mem_sphere hγ, one_mul]
      _ = γ * (γ * q a) := mul_assoc _ _ _
      _ = γ * lam := by rw [h]
  · intro h
    calc
      γ * q a = γ * (γ * lam) := by rw [h]
      _ = (γ * γ) * lam := (mul_assoc _ _ _).symm
      _ = lam := by rw [real_mul_self_of_mem_sphere hγ, one_mul]

private lemma realFaceAt_eq_sphereImage {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (q : StrongDual ℝ B) {γ lam : ℝ} (hγ : γ ∈ sphere (0 : ℝ) 1) :
    realFaceAt (γ • q) lam =
      NormedSpace.sphereImage (smulSphereEquiv ℝ ⟨γ, hγ⟩) (realFaceAt q lam) := by
  ext y
  rw [mem_realFaceAt_iff, NormedSpace.mem_sphereImage_iff]
  constructor
  · rintro ⟨hy, hqy⟩
    have hγy : γ • y ∈ sphere (0 : B) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, mem_sphere_zero_iff_norm.mp hγ,
        mem_sphere_zero_iff_norm.mp hy, one_mul]
    refine ⟨⟨γ • y, hγy⟩, (mem_realFaceAt_iff).mpr ⟨hγy, ?_⟩, ?_⟩
    · rw [map_smul, smul_eq_mul]
      exact hqy
    · change γ • (γ • y) = y
      rw [smul_smul, real_mul_self_of_mem_sphere hγ, one_smul]
  · rintro ⟨x, hx, rfl⟩
    change γ • x.1 ∈ sphere (0 : B) 1 ∧ (γ • q) (γ • x.1) = lam
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul,
        mem_sphere_zero_iff_norm.mp hγ, mem_sphere_zero_iff_norm.mp x.2, one_mul]
    · change γ * q (γ • x.1) = lam
      rw [map_smul, smul_eq_mul, (mem_realFaceAt_iff.mp hx).2, ← mul_assoc,
        real_mul_self_of_mem_sphere hγ, one_mul]

theorem realFaceAt_neg_eq {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (q : StrongDual ℝ B) (lam : ℝ) :
    realFaceAt q (-lam) = -realFaceAt q lam := by
  ext a
  simp only [mem_realFaceAt_iff, mem_neg, mem_sphere_zero_iff_norm, norm_neg, map_neg,
    and_congr_right_iff]
  intro _
  exact ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [← h, neg_neg]⟩

end Helpers

section Section2

open scoped ComplexOrder

theorem IsComplexRepSet.subset {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {P : Set (StrongDual ℂ B)} (hP : IsComplexRepSet P) : P ⊆ complexExtremeDuals B :=
  ((isComplexRepSet_iff P).mp hP).1

theorem IsComplexRepSet.existsUnique {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {P : Set (StrongDual ℂ B)} (hP : IsComplexRepSet P)
    {q : StrongDual ℂ B} (hq : q ∈ complexExtremeDuals B) :
    ∃! p : P, complexFaceEquiv q p.1 :=
  ((isComplexRepSet_iff P).mp hP).2 q hq

theorem IsRealRepSet.subset {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {P : Set (StrongDual ℝ B)} (hP : IsRealRepSet P) : P ⊆ realExtremeDuals B :=
  ((isRealRepSet_iff P).mp hP).1

theorem IsRealRepSet.existsUnique {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {P : Set (StrongDual ℝ B)} (hP : IsRealRepSet P)
    {q : StrongDual ℝ B} (hq : q ∈ realExtremeDuals B) :
    ∃! p : P, realFaceEquiv q p.1 :=
  ((isRealRepSet_iff P).mp hP).2 q hq

/-- If `\gamma \in \mathbb{T}` and `p \in Q`, then `\gamma p \in Q` (`main.tex:269`, complex). -/
theorem smul_mem_complexExtremeDuals {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {γ : ℂ} (hγ : γ ∈ sphere (0 : ℂ) 1) {p : StrongDual ℂ B}
    (hp : p ∈ complexExtremeDuals B) : γ • p ∈ complexExtremeDuals B := by
  rw [mem_complexExtremeDuals_iff] at hp ⊢
  have hγ_norm : ‖γ‖ = 1 := mem_sphere_zero_iff_norm.mp hγ
  have hγ_ne : γ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hγ_norm
    exact zero_ne_one hγ_norm
  refine ⟨⟨?_, fun q₁ hq₁ q₂ hq₂ hseg ↦ ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, hγ_norm, one_mul]
    exact mem_closedBall_zero_iff.mp hp.1.1
  · obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
    have hq₁' : γ⁻¹ • q₁ ∈ closedBall (0 : StrongDual ℂ B) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, hγ_norm, inv_one, one_mul]
      exact mem_closedBall_zero_iff.mp hq₁
    have hq₂' : γ⁻¹ • q₂ ∈ closedBall (0 : StrongDual ℂ B) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, hγ_norm, inv_one, one_mul]
      exact mem_closedBall_zero_iff.mp hq₂
    have hseg' : p ∈ openSegment ℂ (γ⁻¹ • q₁) (γ⁻¹ • q₂) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      calc
        a • (γ⁻¹ • q₁) + b • (γ⁻¹ • q₂) = γ⁻¹ • (a • q₁ + b • q₂) := by
          rw [smul_add, smul_comm a γ⁻¹ q₁, smul_comm b γ⁻¹ q₂]
        _ = γ⁻¹ • (γ • p) := by rw [hcomb]
        _ = p := inv_smul_smul₀ hγ_ne p
    have heq := hp.1.2 hq₁' hq₂' hseg'
    calc
      q₁ = γ • (γ⁻¹ • q₁) := (smul_inv_smul₀ hγ_ne q₁).symm
      _ = γ • p := by rw [heq]
  · rw [complexFaceAt_eq_sphereImage p hγ]
    exact NormedSpace.sphereImage_mem_maximalConvexSphereSubsets _ hp.2

/-- If `\gamma \in \{\pm 1\}` and `p \in Q`, then `\gamma p \in Q` (`main.tex:269`, real). -/
theorem smul_mem_realExtremeDuals {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {γ : ℝ} (hγ : γ ∈ sphere (0 : ℝ) 1) {p : StrongDual ℝ B}
    (hp : p ∈ realExtremeDuals B) : γ • p ∈ realExtremeDuals B := by
  rw [mem_realExtremeDuals_iff] at hp ⊢
  have hγ_norm : ‖γ‖ = 1 := mem_sphere_zero_iff_norm.mp hγ
  have hγ_ne : γ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hγ_norm
    exact zero_ne_one hγ_norm
  refine ⟨⟨?_, fun q₁ hq₁ q₂ hq₂ hseg ↦ ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, hγ_norm, one_mul]
    exact mem_closedBall_zero_iff.mp hp.1.1
  · obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
    have hq₁' : γ⁻¹ • q₁ ∈ closedBall (0 : StrongDual ℝ B) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, hγ_norm, inv_one, one_mul]
      exact mem_closedBall_zero_iff.mp hq₁
    have hq₂' : γ⁻¹ • q₂ ∈ closedBall (0 : StrongDual ℝ B) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, hγ_norm, inv_one, one_mul]
      exact mem_closedBall_zero_iff.mp hq₂
    have hseg' : p ∈ openSegment ℝ (γ⁻¹ • q₁) (γ⁻¹ • q₂) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      calc
        a • (γ⁻¹ • q₁) + b • (γ⁻¹ • q₂) = γ⁻¹ • (a • q₁ + b • q₂) := by
          rw [smul_add, smul_comm a γ⁻¹ q₁, smul_comm b γ⁻¹ q₂]
        _ = γ⁻¹ • (γ • p) := by rw [hcomb]
        _ = p := inv_smul_smul₀ hγ_ne p
    have heq := hp.1.2 hq₁' hq₂' hseg'
    calc
      q₁ = γ • (γ⁻¹ • q₁) := (smul_inv_smul₀ hγ_ne q₁).symm
      _ = γ • p := by rw [heq]
  · rw [realFaceAt_eq_sphereImage p hγ]
    exact NormedSpace.sphereImage_mem_maximalConvexSphereSubsets _ hp.2

theorem complexFaceAt_mem_maximalConvexSphereSubsets {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {q : StrongDual ℂ B} (hq : q ∈ complexExtremeDuals B)
    {lam : ℂ} (hlam : lam ∈ sphere (0 : ℂ) 1) :
    complexFaceAt q lam ∈ NormedSpace.maximalConvexSphereSubsets B := by
  have hstar : star lam ∈ sphere (0 : ℂ) 1 := by simpa using hlam
  have heq : complexFaceAt q lam = complexFaceAt (star lam • q) 1 := by
    rw [complexFaceAt_smul q hstar, star_star, mul_one]
  rw [heq]
  exact (mem_complexExtremeDuals_iff.mp (smul_mem_complexExtremeDuals hstar hq)).2

theorem realFaceAt_mem_maximalConvexSphereSubsets {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {q : StrongDual ℝ B} (hq : q ∈ realExtremeDuals B)
    {lam : ℝ} (hlam : lam ∈ sphere (0 : ℝ) 1) :
    realFaceAt q lam ∈ NormedSpace.maximalConvexSphereSubsets B := by
  have heq : realFaceAt q lam = realFaceAt (lam • q) 1 := by
    rw [realFaceAt_smul q hlam, mul_one]
  rw [heq]
  exact (mem_realExtremeDuals_iff.mp (smul_mem_realExtremeDuals hlam hq)).2

theorem norm_eq_one_of_mem_complexExtremeDuals {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [Nontrivial B]
    {q : StrongDual ℂ B} (hq : q ∈ complexExtremeDuals B) : ‖q‖ = 1 := by
  have hp := mem_complexExtremeDuals_iff.mp hq
  obtain ⟨x, hx⟩ := NormedSpace.nonempty_of_mem_maximalConvexSphereSubsets hp.2
  rw [mem_complexFaceAt_iff, mem_sphere_zero_iff_norm] at hx
  have hle : ‖q‖ ≤ 1 := mem_closedBall_zero_iff.mp hp.1.1
  have hge : 1 ≤ ‖q‖ := by
    calc
      (1 : ℝ) = ‖q x‖ := by rw [hx.2, norm_one]
      _ ≤ ‖q‖ * ‖x‖ := q.le_opNorm x
      _ = ‖q‖ := by rw [hx.1, mul_one]
  exact le_antisymm hle hge

theorem norm_eq_one_of_mem_realExtremeDuals {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [Nontrivial B]
    {q : StrongDual ℝ B} (hq : q ∈ realExtremeDuals B) : ‖q‖ = 1 := by
  have hp := mem_realExtremeDuals_iff.mp hq
  obtain ⟨x, hx⟩ := NormedSpace.nonempty_of_mem_maximalConvexSphereSubsets hp.2
  rw [mem_realFaceAt_iff, mem_sphere_zero_iff_norm] at hx
  have hle : ‖q‖ ≤ 1 := mem_closedBall_zero_iff.mp hp.1.1
  have hge : 1 ≤ ‖q‖ := by
    calc
      (1 : ℝ) = ‖q x‖ := by rw [hx.2, norm_one]
      _ ≤ ‖q‖ * ‖x‖ := q.le_opNorm x
      _ = ‖q‖ := by rw [hx.1, mul_one]
  exact le_antisymm hle hge

theorem complexFaceEquiv_refl {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (p : StrongDual ℂ B) : complexFaceEquiv p p :=
  (complexFaceEquiv_iff).mpr ⟨⟨1, by simp⟩, by rw [one_smul]⟩

theorem complexFaceEquiv_symm {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {p₁ p₂ : StrongDual ℂ B} (h : complexFaceEquiv p₁ p₂) : complexFaceEquiv p₂ p₁ := by
  obtain ⟨γ, hγ⟩ := (complexFaceEquiv_iff).mp h
  have hstar : star γ.1 ∈ sphere (0 : ℂ) 1 := by simp
  refine (complexFaceEquiv_iff).mpr ⟨⟨star γ.1, hstar⟩, ?_⟩
  have h1 : complexFaceAt (star γ.1 • p₁) 1 = complexFaceAt (star γ.1 • (γ.1 • p₂)) 1 := by
    rw [complexFaceAt_eq_sphereImage p₁ hstar, hγ,
      ← complexFaceAt_eq_sphereImage (γ.1 • p₂) hstar]
  rw [smul_smul, complex_star_mul_self γ.2, one_smul] at h1
  exact h1.symm

theorem complexFaceEquiv_trans {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {p₁ p₂ p₃ : StrongDual ℂ B}
    (h₁₂ : complexFaceEquiv p₁ p₂) (h₂₃ : complexFaceEquiv p₂ p₃) :
    complexFaceEquiv p₁ p₃ := by
  obtain ⟨γ₁, hγ₁⟩ := (complexFaceEquiv_iff).mp h₁₂
  obtain ⟨γ₂, hγ₂⟩ := (complexFaceEquiv_iff).mp h₂₃
  have hprod : γ₁.1 * γ₂.1 ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_mul, mem_sphere_zero_iff_norm.mp γ₁.2,
      mem_sphere_zero_iff_norm.mp γ₂.2, mul_one]
  refine (complexFaceEquiv_iff).mpr ⟨⟨γ₁.1 * γ₂.1, hprod⟩, ?_⟩
  have hstar : star γ₁.1 ∈ sphere (0 : ℂ) 1 := by simp
  have h1 : complexFaceAt (γ₁.1 • p₂) 1 = complexFaceAt (γ₁.1 • (γ₂.1 • p₃)) 1 := by
    calc
      complexFaceAt (γ₁.1 • p₂) 1 =
          NormedSpace.sphereImage (smulSphereEquiv ℂ ⟨star γ₁.1, hstar⟩)
            (complexFaceAt p₂ 1) := complexFaceAt_eq_sphereImage p₂ γ₁.2
      _ = NormedSpace.sphereImage (smulSphereEquiv ℂ ⟨star γ₁.1, hstar⟩)
            (complexFaceAt (γ₂.1 • p₃) 1) := by rw [hγ₂]
      _ = complexFaceAt (γ₁.1 • (γ₂.1 • p₃)) 1 :=
          (complexFaceAt_eq_sphereImage (γ₂.1 • p₃) γ₁.2).symm
  rw [hγ₁, h1, smul_smul]

/-- The relation `complexFaceEquiv` is an equivalence relation on `complexExtremeDuals B`
(`main.tex:272-274`). -/
theorem complexFaceEquiv_equivalence (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B] :
    Equivalence (fun p₁ p₂ : complexExtremeDuals B ↦ complexFaceEquiv p₁.1 p₂.1) :=
  ⟨fun p ↦ complexFaceEquiv_refl p.1, fun h ↦ complexFaceEquiv_symm h,
    fun h₁₂ h₂₃ ↦ complexFaceEquiv_trans h₁₂ h₂₃⟩

theorem realFaceEquiv_refl {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (p : StrongDual ℝ B) : realFaceEquiv p p :=
  (realFaceEquiv_iff).mpr ⟨⟨1, by simp⟩, by rw [one_smul]⟩

theorem realFaceEquiv_symm {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {p₁ p₂ : StrongDual ℝ B} (h : realFaceEquiv p₁ p₂) : realFaceEquiv p₂ p₁ := by
  obtain ⟨γ, hγ⟩ := (realFaceEquiv_iff).mp h
  refine (realFaceEquiv_iff).mpr ⟨γ, ?_⟩
  have h1 : realFaceAt (γ.1 • p₁) 1 = realFaceAt (γ.1 • (γ.1 • p₂)) 1 := by
    rw [realFaceAt_eq_sphereImage p₁ γ.2, hγ, ← realFaceAt_eq_sphereImage (γ.1 • p₂) γ.2]
  rw [smul_smul, real_mul_self_of_mem_sphere γ.2, one_smul] at h1
  exact h1.symm

theorem realFaceEquiv_trans {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {p₁ p₂ p₃ : StrongDual ℝ B}
    (h₁₂ : realFaceEquiv p₁ p₂) (h₂₃ : realFaceEquiv p₂ p₃) :
    realFaceEquiv p₁ p₃ := by
  obtain ⟨γ₁, hγ₁⟩ := (realFaceEquiv_iff).mp h₁₂
  obtain ⟨γ₂, hγ₂⟩ := (realFaceEquiv_iff).mp h₂₃
  have hprod : γ₁.1 * γ₂.1 ∈ sphere (0 : ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_mul, mem_sphere_zero_iff_norm.mp γ₁.2,
      mem_sphere_zero_iff_norm.mp γ₂.2, mul_one]
  refine (realFaceEquiv_iff).mpr ⟨⟨γ₁.1 * γ₂.1, hprod⟩, ?_⟩
  have h1 : realFaceAt (γ₁.1 • p₂) 1 = realFaceAt (γ₁.1 • (γ₂.1 • p₃)) 1 := by
    calc
      realFaceAt (γ₁.1 • p₂) 1 =
          NormedSpace.sphereImage (smulSphereEquiv ℝ γ₁) (realFaceAt p₂ 1) :=
        realFaceAt_eq_sphereImage p₂ γ₁.2
      _ = NormedSpace.sphereImage (smulSphereEquiv ℝ γ₁) (realFaceAt (γ₂.1 • p₃) 1) := by
        rw [hγ₂]
      _ = realFaceAt (γ₁.1 • (γ₂.1 • p₃)) 1 :=
        (realFaceAt_eq_sphereImage (γ₂.1 • p₃) γ₁.2).symm
  rw [hγ₁, h1, smul_smul]

/-- The relation `realFaceEquiv` is an equivalence relation on `realExtremeDuals B`
(`main.tex:272-274`). -/
theorem realFaceEquiv_equivalence (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] :
    Equivalence (fun p₁ p₂ : realExtremeDuals B ↦ realFaceEquiv p₁.1 p₂.1) :=
  ⟨fun p ↦ realFaceEquiv_refl p.1, fun h ↦ realFaceEquiv_symm h,
    fun h₁₂ h₂₃ ↦ realFaceEquiv_trans h₁₂ h₂₃⟩

/-- Existence of a set of representatives for `\mathfrak{F}_B` in the complex case
(`main.tex:286`). -/
theorem exists_isComplexRepSet (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B] :
    ∃ P : Set (StrongDual ℂ B), IsComplexRepSet P := by
  let s : Setoid (complexExtremeDuals B) :=
    ⟨fun x y ↦ complexFaceEquiv x.1 y.1, complexFaceEquiv_equivalence B⟩
  let P : Set (StrongDual ℂ B) :=
    Subtype.val '' Set.range (Quotient.out : Quotient s → complexExtremeDuals B)
  refine ⟨P, (isComplexRepSet_iff P).mpr ⟨?_, ?_⟩⟩
  · rintro _ ⟨p, _, rfl⟩
    exact p.2
  · intro q hq
    let q' : complexExtremeDuals B := ⟨q, hq⟩
    let c : Quotient s := Quotient.mk s q'
    let p₀ : complexExtremeDuals B := Quotient.out c
    have hp₀P : p₀.1 ∈ P := ⟨p₀, ⟨c, rfl⟩, rfl⟩
    have heqv : complexFaceEquiv q p₀.1 := by
      have hq₀ : Quotient.mk s p₀ = c := Quotient.out_eq c
      have hrel : s.r p₀ q' := Quotient.exact (hq₀.trans rfl)
      exact complexFaceEquiv_symm hrel
    refine ⟨⟨p₀.1, hp₀P⟩, heqv, ?_⟩
    rintro ⟨p₁, hp₁P⟩ hp₁
    obtain ⟨p₁', ⟨c₁, rfl⟩, hp₁_eq⟩ := hp₁P
    have hp₁' : s.r q' (Quotient.out c₁) := by
      change complexFaceEquiv q (Quotient.out c₁).1
      rw [hp₁_eq]
      exact hp₁
    have hc_eq : c = c₁ := (Quotient.sound hp₁').trans (Quotient.out_eq c₁)
    subst hc_eq
    exact Subtype.ext hp₁_eq.symm

/-- Existence of a set of representatives for `\mathfrak{F}_B` in the real case
(`main.tex:286`). -/
theorem exists_isRealRepSet (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] :
    ∃ P : Set (StrongDual ℝ B), IsRealRepSet P := by
  let s : Setoid (realExtremeDuals B) :=
    ⟨fun x y ↦ realFaceEquiv x.1 y.1, realFaceEquiv_equivalence B⟩
  let P : Set (StrongDual ℝ B) :=
    Subtype.val '' Set.range (Quotient.out : Quotient s → realExtremeDuals B)
  refine ⟨P, (isRealRepSet_iff P).mpr ⟨?_, ?_⟩⟩
  · rintro _ ⟨p, _, rfl⟩
    exact p.2
  · intro q hq
    let q' : realExtremeDuals B := ⟨q, hq⟩
    let c : Quotient s := Quotient.mk s q'
    let p₀ : realExtremeDuals B := Quotient.out c
    have hp₀P : p₀.1 ∈ P := ⟨p₀, ⟨c, rfl⟩, rfl⟩
    have heqv : realFaceEquiv q p₀.1 := by
      have hq₀ : Quotient.mk s p₀ = c := Quotient.out_eq c
      have hrel : s.r p₀ q' := Quotient.exact (hq₀.trans rfl)
      exact realFaceEquiv_symm hrel
    refine ⟨⟨p₀.1, hp₀P⟩, heqv, ?_⟩
    rintro ⟨p₁, hp₁P⟩ hp₁
    obtain ⟨p₁', ⟨c₁, rfl⟩, hp₁_eq⟩ := hp₁P
    have hp₁' : s.r q' (Quotient.out c₁) := by
      change realFaceEquiv q (Quotient.out c₁).1
      rw [hp₁_eq]
      exact hp₁
    have hc_eq : c = c₁ := (Quotient.sound hp₁').trans (Quotient.out_eq c₁)
    subst hc_eq
    exact Subtype.ext hp₁_eq.symm

theorem nonempty_of_isComplexRepSet {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {P : Set (StrongDual ℂ B)} (hP : IsComplexRepSet P) : P.Nonempty := by
  rcases subsingleton_or_nontrivial B with hsub | hnt
  · have h0 : (0 : StrongDual ℂ B) ∈ complexExtremeDuals B := by
      rw [mem_complexExtremeDuals_iff]
      refine ⟨?_, ?_⟩
      · rw [Set.extremePoints_eq_self]
        exact mem_closedBall_self zero_le_one
      · have hs : sphere (0 : B) 1 = ∅ := by
          ext x
          simp only [mem_sphere_zero_iff_norm, mem_empty_iff_false, iff_false]
          rw [Subsingleton.elim x 0, norm_zero]
          exact zero_ne_one
        have hf : complexFaceAt (0 : StrongDual ℂ B) 1 = ∅ := by
          ext x
          rw [mem_complexFaceAt_iff, hs]
          simp
        rw [hf, NormedSpace.mem_maximalConvexSphereSubsets_iff]
        refine ⟨convex_empty, empty_subset _, fun G _ hG _ ↦ ?_⟩
        rw [hs] at hG
        exact subset_empty_iff.mp hG
    obtain ⟨p, _, _⟩ := hP.existsUnique h0
    exact ⟨p.1, p.2⟩
  · obtain ⟨x, hx⟩ := exists_norm_eq (E := B) zero_le_one
    have hx_sph : x ∈ sphere (0 : B) 1 := by simpa [mem_sphere_zero_iff_norm] using hx
    obtain ⟨F, hFmax, hxF⟩ := NormedSpace.exists_maximalConvexSphereSubset B
      (convex_singleton x) (singleton_subset_iff.mpr hx_sph)
    obtain ⟨q, hq_ext, hFq⟩ := NormedSpace.exists_extremeDual_complex hFmax
    have hq_mem : q ∈ complexExtremeDuals B := by
      rw [mem_complexExtremeDuals_iff]
      refine ⟨hq_ext, ?_⟩
      have heq : complexFaceAt q 1 = F := by
        rw [hFq]
        ext y
        rw [mem_complexFaceAt_iff]
        rfl
      rwa [heq]
    obtain ⟨p, _, _⟩ := hP.existsUnique hq_mem
    exact ⟨p.1, p.2⟩

theorem nonempty_of_isRealRepSet {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {P : Set (StrongDual ℝ B)} (hP : IsRealRepSet P) : P.Nonempty := by
  rcases subsingleton_or_nontrivial B with hsub | hnt
  · have h0 : (0 : StrongDual ℝ B) ∈ realExtremeDuals B := by
      rw [mem_realExtremeDuals_iff]
      refine ⟨?_, ?_⟩
      · rw [Set.extremePoints_eq_self]
        exact mem_closedBall_self zero_le_one
      · have hs : sphere (0 : B) 1 = ∅ := by
          ext x
          simp only [mem_sphere_zero_iff_norm, mem_empty_iff_false, iff_false]
          rw [Subsingleton.elim x 0, norm_zero]
          exact zero_ne_one
        have hf : realFaceAt (0 : StrongDual ℝ B) 1 = ∅ := by
          ext x
          rw [mem_realFaceAt_iff, hs]
          simp
        rw [hf, NormedSpace.mem_maximalConvexSphereSubsets_iff]
        refine ⟨convex_empty, empty_subset _, fun G _ hG _ ↦ ?_⟩
        rw [hs] at hG
        exact subset_empty_iff.mp hG
    obtain ⟨p, _, _⟩ := hP.existsUnique h0
    exact ⟨p.1, p.2⟩
  · obtain ⟨x, hx⟩ := exists_norm_eq (E := B) zero_le_one
    have hx_sph : x ∈ sphere (0 : B) 1 := by simpa [mem_sphere_zero_iff_norm] using hx
    obtain ⟨F, hFmax, hxF⟩ := NormedSpace.exists_maximalConvexSphereSubset B
      (convex_singleton x) (singleton_subset_iff.mpr hx_sph)
    obtain ⟨q, hq_ext, hFq⟩ := NormedSpace.exists_extremeDual_real hFmax
    have hq_mem : q ∈ realExtremeDuals B := by
      rw [mem_realExtremeDuals_iff]
      refine ⟨hq_ext, ?_⟩
      have heq : realFaceAt q 1 = F := by
        rw [hFq]
        ext y
        rw [mem_realFaceAt_iff]
        rfl
      rwa [heq]
    obtain ⟨p, _, _⟩ := hP.existsUnique hq_mem
    exact ⟨p.1, p.2⟩

/-- A complex representative set `P` is a norming family for `B` (`main.tex:286`). -/
theorem norming_of_isComplexRepSet {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {P : Set (StrongDual ℂ B)} (hP : IsComplexRepSet P) (a : B) :
    ∃ p ∈ P, ‖p a‖ = ‖a‖ := by
  by_cases ha : a = 0
  · obtain ⟨p, hp⟩ := nonempty_of_isComplexRepSet hP
    exact ⟨p, hp, by simp [ha]⟩
  · have hnorm : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    let u : B := ‖a‖⁻¹ • a
    have hu_sph : u ∈ sphere (0 : B) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm]
    obtain ⟨F, hFmax, huF⟩ := NormedSpace.exists_maximalConvexSphereSubset B
      (convex_singleton u) (singleton_subset_iff.mpr hu_sph)
    obtain ⟨q, hq_ext, hFq⟩ := NormedSpace.exists_extremeDual_complex hFmax
    have hq_face : complexFaceAt q 1 = F := by
      rw [hFq]
      ext y
      rw [mem_complexFaceAt_iff]
      rfl
    have hq_mem : q ∈ complexExtremeDuals B := by
      rw [mem_complexExtremeDuals_iff]
      exact ⟨hq_ext, hq_face.symm ▸ hFmax⟩
    obtain ⟨p, hp_eqv, _⟩ := hP.existsUnique hq_mem
    obtain ⟨γ, hγ⟩ := (complexFaceEquiv_iff).mp hp_eqv
    have hu_mem : u ∈ complexFaceAt (γ.1 • p.1) 1 := by
      rw [← hγ, hq_face]
      exact huF (mem_singleton u)
    rw [mem_complexFaceAt_iff, smul_apply, smul_eq_mul] at hu_mem
    have hpu_norm : ‖p.1 u‖ = 1 := by
      have hmul := congrArg norm hu_mem.2
      rw [norm_mul, mem_sphere_zero_iff_norm.mp γ.2, one_mul, norm_one] at hmul
      exact hmul
    refine ⟨p.1, p.2, ?_⟩
    have ha_eq : a = (‖a‖ : ℝ) • u := (smul_inv_smul₀ hnorm a).symm
    calc
      ‖p.1 a‖ = ‖p.1 ((‖a‖ : ℝ) • u)‖ := by rw [← ha_eq]
      _ = ‖(‖a‖ : ℝ) • p.1 u‖ := by rw [p.1.map_smul_of_tower]
      _ = ‖a‖ * ‖p.1 u‖ := by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg a)]
      _ = ‖a‖ := by rw [hpu_norm, mul_one]

theorem eq_zero_of_forall_complexRepSet_eq_zero {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {P : Set (StrongDual ℂ B)} (hP : IsComplexRepSet P) {a : B}
    (ha : ∀ p ∈ P, p a = 0) : a = 0 := by
  obtain ⟨p, hpP, hnorm⟩ := norming_of_isComplexRepSet hP a
  rw [ha p hpP, norm_zero, eq_comm, norm_eq_zero] at hnorm
  exact hnorm

theorem eq_of_forall_complexRepSet_eq {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {P : Set (StrongDual ℂ B)} (hP : IsComplexRepSet P) {a b : B}
    (hab : ∀ p ∈ P, p a = p b) : a = b := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_complexRepSet_eq_zero hP fun p hp ↦ ?_
  rw [map_sub, hab p hp, sub_self]

/-- A real representative set `P` is a norming family for `B` (`main.tex:286`). -/
theorem norming_of_isRealRepSet {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {P : Set (StrongDual ℝ B)} (hP : IsRealRepSet P) (a : B) :
    ∃ p ∈ P, ‖p a‖ = ‖a‖ := by
  by_cases ha : a = 0
  · obtain ⟨p, hp⟩ := nonempty_of_isRealRepSet hP
    exact ⟨p, hp, by simp [ha]⟩
  · have hnorm : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    let u : B := ‖a‖⁻¹ • a
    have hu_sph : u ∈ sphere (0 : B) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm]
    obtain ⟨F, hFmax, huF⟩ := NormedSpace.exists_maximalConvexSphereSubset B
      (convex_singleton u) (singleton_subset_iff.mpr hu_sph)
    obtain ⟨q, hq_ext, hFq⟩ := NormedSpace.exists_extremeDual_real hFmax
    have hq_face : realFaceAt q 1 = F := by
      rw [hFq]
      ext y
      rw [mem_realFaceAt_iff]
      rfl
    have hq_mem : q ∈ realExtremeDuals B := by
      rw [mem_realExtremeDuals_iff]
      exact ⟨hq_ext, hq_face.symm ▸ hFmax⟩
    obtain ⟨p, hp_eqv, _⟩ := hP.existsUnique hq_mem
    obtain ⟨γ, hγ⟩ := (realFaceEquiv_iff).mp hp_eqv
    have hu_mem : u ∈ realFaceAt (γ.1 • p.1) 1 := by
      rw [← hγ, hq_face]
      exact huF (mem_singleton u)
    rw [mem_realFaceAt_iff, smul_apply, smul_eq_mul] at hu_mem
    have hpu_norm : ‖p.1 u‖ = 1 := by
      have hmul := congrArg norm hu_mem.2
      rw [norm_mul, mem_sphere_zero_iff_norm.mp γ.2, one_mul, norm_one] at hmul
      exact hmul
    refine ⟨p.1, p.2, ?_⟩
    have ha_eq : a = (‖a‖ : ℝ) • u := (smul_inv_smul₀ hnorm a).symm
    calc
      ‖p.1 a‖ = ‖p.1 ((‖a‖ : ℝ) • u)‖ := by rw [← ha_eq]
      _ = ‖(‖a‖ : ℝ) • p.1 u‖ := by rw [map_smul]
      _ = ‖a‖ * ‖p.1 u‖ := by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg a)]
      _ = ‖a‖ := by rw [hpu_norm, mul_one]

theorem eq_zero_of_forall_realRepSet_eq_zero {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {P : Set (StrongDual ℝ B)} (hP : IsRealRepSet P) {a : B}
    (ha : ∀ p ∈ P, p a = 0) : a = 0 := by
  obtain ⟨p, hpP, hnorm⟩ := norming_of_isRealRepSet hP a
  rw [ha p hpP, norm_zero, eq_comm, norm_eq_zero] at hnorm
  exact hnorm

theorem eq_of_forall_realRepSet_eq {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {P : Set (StrongDual ℝ B)} (hP : IsRealRepSet P) {a b : B}
    (hab : ∀ p ∈ P, p a = p b) : a = b := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_realRepSet_eq_zero hP fun p hp ↦ ?_
  rw [map_sub, hab p hp, sub_self]

theorem complexFaceAt_injective {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [Nontrivial B] {P : Set (StrongDual ℂ B)} (hP : IsComplexRepSet P) :
    Function.Injective (fun x : P × sphere (0 : ℂ) 1 ↦ complexFaceAt x.1.1 x.2.1) := by
  rintro ⟨p₁, lam₁⟩ ⟨p₂, lam₂⟩ heq
  dsimp only at heq
  have hstar₁ : star lam₁.1 ∈ sphere (0 : ℂ) 1 := by simp
  have hstar₂ : star lam₂.1 ∈ sphere (0 : ℂ) 1 := by simp
  have hface : complexFaceAt (star lam₁.1 • p₁.1) 1 =
      complexFaceAt (star lam₂.1 • p₂.1) 1 := by
    rw [complexFaceAt_smul p₁.1 hstar₁, star_star, mul_one,
      complexFaceAt_smul p₂.1 hstar₂, star_star, mul_one, heq]
  have hgam : lam₁.1 * star lam₂.1 ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_mul, mem_sphere_zero_iff_norm.mp lam₁.2,
      norm_star, mem_sphere_zero_iff_norm.mp lam₂.2, mul_one]
  have hface' : complexFaceAt p₁.1 1 = complexFaceAt ((lam₁.1 * star lam₂.1) • p₂.1) 1 := by
    calc
      complexFaceAt p₁.1 1 = complexFaceAt (lam₁.1 • (star lam₁.1 • p₁.1)) 1 := by
        rw [smul_smul, complex_mul_star_self lam₁.2, one_smul]
      _ = NormedSpace.sphereImage (smulSphereEquiv ℂ ⟨star lam₁.1, hstar₁⟩)
            (complexFaceAt (star lam₁.1 • p₁.1) 1) :=
          complexFaceAt_eq_sphereImage (star lam₁.1 • p₁.1) lam₁.2
      _ = NormedSpace.sphereImage (smulSphereEquiv ℂ ⟨star lam₁.1, hstar₁⟩)
            (complexFaceAt (star lam₂.1 • p₂.1) 1) := by rw [hface]
      _ = complexFaceAt (lam₁.1 • (star lam₂.1 • p₂.1)) 1 :=
          (complexFaceAt_eq_sphereImage (star lam₂.1 • p₂.1) lam₁.2).symm
      _ = complexFaceAt ((lam₁.1 * star lam₂.1) • p₂.1) 1 := by rw [smul_smul]
  have heqv₁ : complexFaceEquiv p₁.1 p₁.1 := complexFaceEquiv_refl p₁.1
  have heqv₂ : complexFaceEquiv p₁.1 p₂.1 :=
    (complexFaceEquiv_iff).mpr ⟨⟨lam₁.1 * star lam₂.1, hgam⟩, hface'⟩
  have hp_eq : p₁ = p₂ :=
    (hP.existsUnique (hP.subset p₁.2)).unique heqv₁ heqv₂
  subst hp_eq
  have hmax := (mem_complexExtremeDuals_iff.mp (hP.subset p₁.2)).2
  obtain ⟨a, ha⟩ := NormedSpace.nonempty_of_mem_maximalConvexSphereSubsets hmax
  have ha_sph : a ∈ sphere (0 : B) 1 := (mem_complexFaceAt_iff.mp ha).1
  have ha₁ : lam₁.1 • a ∈ complexFaceAt p₁.1 lam₁.1 := by
    refine (mem_complexFaceAt_iff).mpr ⟨?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, mem_sphere_zero_iff_norm.mp lam₁.2,
        mem_sphere_zero_iff_norm.mp ha_sph, one_mul]
    · rw [map_smul, smul_eq_mul, (mem_complexFaceAt_iff.mp ha).2, mul_one]
  have ha₂ : lam₁.1 • a ∈ complexFaceAt p₁.1 lam₂.1 := heq ▸ ha₁
  have hlam_eq : lam₁.1 = lam₂.1 := by
    have h2 := (mem_complexFaceAt_iff.mp ha₂).2
    rw [map_smul, smul_eq_mul, (mem_complexFaceAt_iff.mp ha).2, mul_one] at h2
    exact h2
  exact Prod.ext rfl (Subtype.ext hlam_eq)

theorem realFaceAt_injective {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [Nontrivial B] {P : Set (StrongDual ℝ B)} (hP : IsRealRepSet P) :
    Function.Injective (fun x : P × sphere (0 : ℝ) 1 ↦ realFaceAt x.1.1 x.2.1) := by
  rintro ⟨p₁, lam₁⟩ ⟨p₂, lam₂⟩ heq
  dsimp only at heq
  have hface : realFaceAt (lam₁.1 • p₁.1) 1 = realFaceAt (lam₂.1 • p₂.1) 1 := by
    rw [realFaceAt_smul p₁.1 lam₁.2, mul_one, realFaceAt_smul p₂.1 lam₂.2, mul_one, heq]
  have hgam : lam₁.1 * lam₂.1 ∈ sphere (0 : ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_mul, mem_sphere_zero_iff_norm.mp lam₁.2,
      mem_sphere_zero_iff_norm.mp lam₂.2, mul_one]
  have hface' : realFaceAt p₁.1 1 = realFaceAt ((lam₁.1 * lam₂.1) • p₂.1) 1 := by
    calc
      realFaceAt p₁.1 1 = realFaceAt (lam₁.1 • (lam₁.1 • p₁.1)) 1 := by
        rw [smul_smul, real_mul_self_of_mem_sphere lam₁.2, one_smul]
      _ = NormedSpace.sphereImage (smulSphereEquiv ℝ lam₁) (realFaceAt (lam₁.1 • p₁.1) 1) :=
          realFaceAt_eq_sphereImage (lam₁.1 • p₁.1) lam₁.2
      _ = NormedSpace.sphereImage (smulSphereEquiv ℝ lam₁) (realFaceAt (lam₂.1 • p₂.1) 1) := by
          rw [hface]
      _ = realFaceAt (lam₁.1 • (lam₂.1 • p₂.1)) 1 :=
          (realFaceAt_eq_sphereImage (lam₂.1 • p₂.1) lam₁.2).symm
      _ = realFaceAt ((lam₁.1 * lam₂.1) • p₂.1) 1 := by rw [smul_smul]
  have heqv₁ : realFaceEquiv p₁.1 p₁.1 := realFaceEquiv_refl p₁.1
  have heqv₂ : realFaceEquiv p₁.1 p₂.1 :=
    (realFaceEquiv_iff).mpr ⟨⟨lam₁.1 * lam₂.1, hgam⟩, hface'⟩
  have hp_eq : p₁ = p₂ := (hP.existsUnique (hP.subset p₁.2)).unique heqv₁ heqv₂
  subst hp_eq
  have hmax := (mem_realExtremeDuals_iff.mp (hP.subset p₁.2)).2
  obtain ⟨a, ha⟩ := NormedSpace.nonempty_of_mem_maximalConvexSphereSubsets hmax
  have ha_sph : a ∈ sphere (0 : B) 1 := (mem_realFaceAt_iff.mp ha).1
  have ha₁ : lam₁.1 • a ∈ realFaceAt p₁.1 lam₁.1 := by
    refine (mem_realFaceAt_iff).mpr ⟨?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, mem_sphere_zero_iff_norm.mp lam₁.2,
        mem_sphere_zero_iff_norm.mp ha_sph, one_mul]
    · rw [map_smul, smul_eq_mul, (mem_realFaceAt_iff.mp ha).2, mul_one]
  have ha₂ : lam₁.1 • a ∈ realFaceAt p₁.1 lam₂.1 := heq ▸ ha₁
  have hlam_eq : lam₁.1 = lam₂.1 := by
    have h2 := (mem_realFaceAt_iff.mp ha₂).2
    rw [map_smul, smul_eq_mul, (mem_realFaceAt_iff.mp ha).2, mul_one] at h2
    exact h2
  exact Prod.ext rfl (Subtype.ext hlam_eq)

/-- Unique `(p, \lambda) \in P \times \mathbb{T}` representation for maximal convex sphere
subsets in a nontrivial complex normed space (`main.tex:299-310`). -/
theorem existsUnique_complexFaceAt {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [Nontrivial B] {P : Set (StrongDual ℂ B)} (hP : IsComplexRepSet P)
    {F : Set B} (hF : F ∈ NormedSpace.maximalConvexSphereSubsets B) :
    ∃! x : P × sphere (0 : ℂ) 1, F = complexFaceAt x.1.1 x.2.1 := by
  obtain ⟨q, hq_ext, hFq⟩ := NormedSpace.exists_extremeDual_complex hF
  have hq_face : complexFaceAt q 1 = F := by
    rw [hFq]
    ext y
    rw [mem_complexFaceAt_iff]
    rfl
  have hq_mem : q ∈ complexExtremeDuals B := by
    rw [mem_complexExtremeDuals_iff]
    exact ⟨hq_ext, hq_face.symm ▸ hF⟩
  obtain ⟨p, hp_eqv, _⟩ := hP.existsUnique hq_mem
  obtain ⟨γ, hγ⟩ := (complexFaceEquiv_iff).mp hp_eqv
  have hstar : star γ.1 ∈ sphere (0 : ℂ) 1 := by simp
  have hF_eq : F = complexFaceAt p.1 (star γ.1) := by
    rw [← hq_face, hγ, complexFaceAt_smul p.1 γ.2, mul_one]
  refine ⟨⟨p, ⟨star γ.1, hstar⟩⟩, hF_eq, ?_⟩
  rintro ⟨p', lam'⟩ hF_eq'
  exact (complexFaceAt_injective hP (hF_eq'.symm.trans hF_eq))

/-- Unique `(p, \lambda) \in P \times \{\pm 1\}` representation for maximal convex sphere
subsets in a nontrivial real normed space (`main.tex:299-310`). -/
theorem existsUnique_realFaceAt {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [Nontrivial B] {P : Set (StrongDual ℝ B)} (hP : IsRealRepSet P)
    {F : Set B} (hF : F ∈ NormedSpace.maximalConvexSphereSubsets B) :
    ∃! x : P × sphere (0 : ℝ) 1, F = realFaceAt x.1.1 x.2.1 := by
  obtain ⟨q, hq_ext, hFq⟩ := NormedSpace.exists_extremeDual_real hF
  have hq_face : realFaceAt q 1 = F := by
    rw [hFq]
    ext y
    rw [mem_realFaceAt_iff]
    rfl
  have hq_mem : q ∈ realExtremeDuals B := by
    rw [mem_realExtremeDuals_iff]
    exact ⟨hq_ext, hq_face.symm ▸ hF⟩
  obtain ⟨p, hp_eqv, _⟩ := hP.existsUnique hq_mem
  obtain ⟨γ, hγ⟩ := (realFaceEquiv_iff).mp hp_eqv
  have hF_eq : F = realFaceAt p.1 γ.1 := by
    rw [← hq_face, hγ, realFaceAt_smul p.1 γ.2, mul_one]
  refine ⟨⟨p, γ⟩, hF_eq, ?_⟩
  rintro ⟨p', lam'⟩ hF_eq'
  exact (realFaceAt_injective hP (hF_eq'.symm.trans hF_eq))

/-- The coordinate bijection `I_B : \mathfrak{F}_B \to P \times \mathbb{T}` (`main.tex:313-321`,
complex). -/
noncomputable def complexFaceCoords {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [Nontrivial B] {P : Set (StrongDual ℂ B)} (hP : IsComplexRepSet P)
    (F : NormedSpace.maximalConvexSphereSubsets B) : P × sphere (0 : ℂ) 1 :=
  (existsUnique_complexFaceAt hP F.2).choose

theorem complexFaceCoords_def {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [Nontrivial B] {P : Set (StrongDual ℂ B)} (hP : IsComplexRepSet P)
    (F : NormedSpace.maximalConvexSphereSubsets B) :
    complexFaceCoords hP F = (existsUnique_complexFaceAt hP F.2).choose := by
  rfl

theorem complexFaceCoords_spec {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [Nontrivial B] {P : Set (StrongDual ℂ B)} (hP : IsComplexRepSet P)
    (F : NormedSpace.maximalConvexSphereSubsets B) :
    F.1 = complexFaceAt (complexFaceCoords hP F).1.1 (complexFaceCoords hP F).2.1 := by
  rw [complexFaceCoords_def]
  exact (existsUnique_complexFaceAt hP F.2).choose_spec.1

theorem complexFaceCoords_eq {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [Nontrivial B] {P : Set (StrongDual ℂ B)} (hP : IsComplexRepSet P)
    {F : NormedSpace.maximalConvexSphereSubsets B} {p : P} {lam : sphere (0 : ℂ) 1}
    (hF : F.1 = complexFaceAt p.1 lam.1) :
    complexFaceCoords hP F = (p, lam) := by
  rw [complexFaceCoords_def]
  exact ((existsUnique_complexFaceAt hP F.2).choose_spec.2 (p, lam) hF).symm

theorem complexFaceCoords_bijective {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [Nontrivial B] {P : Set (StrongDual ℂ B)} (hP : IsComplexRepSet P) :
    Function.Bijective (complexFaceCoords hP) := by
  refine ⟨fun F₁ F₂ h ↦ ?_, fun ⟨p, lam⟩ ↦ ?_⟩
  · apply Subtype.ext
    rw [complexFaceCoords_spec hP F₁, complexFaceCoords_spec hP F₂, h]
  · refine ⟨⟨complexFaceAt p.1 lam.1,
      complexFaceAt_mem_maximalConvexSphereSubsets (hP.subset p.2) lam.2⟩, ?_⟩
    exact complexFaceCoords_eq hP rfl

/-- The coordinate bijection `I_B : \mathfrak{F}_B \to P \times \{\pm 1\}` (`main.tex:313-321`,
real). -/
noncomputable def realFaceCoords {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [Nontrivial B] {P : Set (StrongDual ℝ B)} (hP : IsRealRepSet P)
    (F : NormedSpace.maximalConvexSphereSubsets B) : P × sphere (0 : ℝ) 1 :=
  (existsUnique_realFaceAt hP F.2).choose

theorem realFaceCoords_def {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [Nontrivial B] {P : Set (StrongDual ℝ B)} (hP : IsRealRepSet P)
    (F : NormedSpace.maximalConvexSphereSubsets B) :
    realFaceCoords hP F = (existsUnique_realFaceAt hP F.2).choose := by
  rfl

theorem realFaceCoords_spec {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [Nontrivial B] {P : Set (StrongDual ℝ B)} (hP : IsRealRepSet P)
    (F : NormedSpace.maximalConvexSphereSubsets B) :
    F.1 = realFaceAt (realFaceCoords hP F).1.1 (realFaceCoords hP F).2.1 := by
  rw [realFaceCoords_def]
  exact (existsUnique_realFaceAt hP F.2).choose_spec.1

theorem realFaceCoords_eq {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [Nontrivial B] {P : Set (StrongDual ℝ B)} (hP : IsRealRepSet P)
    {F : NormedSpace.maximalConvexSphereSubsets B} {p : P} {lam : sphere (0 : ℝ) 1}
    (hF : F.1 = realFaceAt p.1 lam.1) :
    realFaceCoords hP F = (p, lam) := by
  rw [realFaceCoords_def]
  exact ((existsUnique_realFaceAt hP F.2).choose_spec.2 (p, lam) hF).symm

theorem realFaceCoords_bijective {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [Nontrivial B] {P : Set (StrongDual ℝ B)} (hP : IsRealRepSet P) :
    Function.Bijective (realFaceCoords hP) := by
  refine ⟨fun F₁ F₂ h ↦ ?_, fun ⟨p, lam⟩ ↦ ?_⟩
  · apply Subtype.ext
    rw [realFaceCoords_spec hP F₁, realFaceCoords_spec hP F₂, h]
  · refine ⟨⟨realFaceAt p.1 lam.1,
      realFaceAt_mem_maximalConvexSphereSubsets (hP.subset p.2) lam.2⟩, ?_⟩
    exact realFaceCoords_eq hP rfl

/-- The induced bijection `\Psi = I_{B₂} \circ \mathfrak{T} \circ I_{B₁}^{-1}` on complex
spherical face coordinates (`main.tex:331-356`). -/
noncomputable def complexPsi {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂)
    (p : P₁) (lam : sphere (0 : ℂ) 1) : P₂ × sphere (0 : ℂ) 1 :=
  let _ : Nontrivial B₂ := nontrivial_of_sphere_equiv T
  complexFaceCoords hP₂ ⟨NormedSpace.sphereImage T (complexFaceAt p.1 lam.1),
    NormedSpace.sphereImage_mem_maximalConvexSphereSubsets T
      (complexFaceAt_mem_maximalConvexSphereSubsets (hP₁.subset p.2) lam.2)⟩

/-- First component `\phi(p, \lambda) = (\Psi(p, \lambda))_1` (`main.tex:342`). -/
noncomputable def complexPhi {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂)
    (p : P₁) (lam : sphere (0 : ℂ) 1) : P₂ :=
  (complexPsi T hP₁ hP₂ p lam).1

/-- Second component `\tau(p, \lambda) = (\Psi(p, \lambda))_2` (`main.tex:348`). -/
noncomputable def complexTau {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂)
    (p : P₁) (lam : sphere (0 : ℂ) 1) : sphere (0 : ℂ) 1 :=
  (complexPsi T hP₁ hP₂ p lam).2

theorem complexPsi_def {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂)
    (p : P₁) (lam : sphere (0 : ℂ) 1) :
    let _ : Nontrivial B₂ := nontrivial_of_sphere_equiv T
    complexPsi T hP₁ hP₂ p lam =
      complexFaceCoords hP₂ ⟨NormedSpace.sphereImage T (complexFaceAt p.1 lam.1),
        NormedSpace.sphereImage_mem_maximalConvexSphereSubsets T
          (complexFaceAt_mem_maximalConvexSphereSubsets (hP₁.subset p.2) lam.2)⟩ := by
  rfl

theorem complexPhi_def {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂)
    (p : P₁) (lam : sphere (0 : ℂ) 1) :
    complexPhi T hP₁ hP₂ p lam = (complexPsi T hP₁ hP₂ p lam).1 := by
  rfl

theorem complexTau_def {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂)
    (p : P₁) (lam : sphere (0 : ℂ) 1) :
    complexTau T hP₁ hP₂ p lam = (complexPsi T hP₁ hP₂ p lam).2 := by
  rfl

/-- Equation `\eqref{fundamental}` (`main.tex:361-363`):
`T(F_{p, \lambda}) = F_{\phi(p, \lambda), \tau(p, \lambda)}`. -/
theorem sphereImage_complexFaceAt {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂)
    (p : P₁) (lam : sphere (0 : ℂ) 1) :
    NormedSpace.sphereImage T (complexFaceAt p.1 lam.1) =
      complexFaceAt (complexPhi T hP₁ hP₂ p lam).1 (complexTau T hP₁ hP₂ p lam).1 := by
  have : Nontrivial B₂ := nontrivial_of_sphere_equiv T
  rw [complexPhi_def, complexTau_def, complexPsi_def]
  exact complexFaceCoords_spec hP₂ ⟨NormedSpace.sphereImage T (complexFaceAt p.1 lam.1),
    NormedSpace.sphereImage_mem_maximalConvexSphereSubsets T
      (complexFaceAt_mem_maximalConvexSphereSubsets (hP₁.subset p.2) lam.2)⟩

theorem complexPsi_bijective {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂) :
    Function.Bijective
      (fun x : P₁ × sphere (0 : ℂ) 1 ↦ complexPsi T hP₁ hP₂ x.1 x.2) := by
  have : Nontrivial B₂ := nontrivial_of_sphere_equiv T
  refine ⟨fun ⟨p₁, lam₁⟩ ⟨p₂, lam₂⟩ h ↦ ?_, fun ⟨q, μ⟩ ↦ ?_⟩
  · have himg : NormedSpace.sphereImage T (complexFaceAt p₁.1 lam₁.1) =
        NormedSpace.sphereImage T (complexFaceAt p₂.1 lam₂.1) := by
      have h1 := sphereImage_complexFaceAt T hP₁ hP₂ p₁ lam₁
      have h2 := sphereImage_complexFaceAt T hP₁ hP₂ p₂ lam₂
      have hphi : complexPhi T hP₁ hP₂ p₁ lam₁ = complexPhi T hP₁ hP₂ p₂ lam₂ :=
        congrArg Prod.fst h
      have htau : complexTau T hP₁ hP₂ p₁ lam₁ = complexTau T hP₁ hP₂ p₂ lam₂ :=
        congrArg Prod.snd h
      rw [h1, h2, hphi, htau]
    have hface : complexFaceAt p₁.1 lam₁.1 = complexFaceAt p₂.1 lam₂.1 := by
      have h1 : complexFaceAt p₁.1 lam₁.1 ⊆ sphere (0 : B₁) 1 := fun _ hx ↦
        (mem_complexFaceAt_iff.mp hx).1
      have h2 : complexFaceAt p₂.1 lam₂.1 ⊆ sphere (0 : B₁) 1 := fun _ hx ↦
        (mem_complexFaceAt_iff.mp hx).1
      rw [← NormedSpace.sphereImage_symm_sphereImage T h1, himg,
        NormedSpace.sphereImage_symm_sphereImage T h2]
    exact complexFaceAt_injective hP₁ hface
  · let G : Set B₂ := complexFaceAt q.1 μ.1
    have hG : G ∈ NormedSpace.maximalConvexSphereSubsets B₂ :=
      complexFaceAt_mem_maximalConvexSphereSubsets (hP₂.subset q.2) μ.2
    let F : Set B₁ := NormedSpace.sphereImage T.symm G
    have hF : F ∈ NormedSpace.maximalConvexSphereSubsets B₁ :=
      NormedSpace.sphereImage_mem_maximalConvexSphereSubsets T.symm hG
    obtain ⟨⟨p, lam⟩, hFp, _⟩ := existsUnique_complexFaceAt hP₁ hF
    refine ⟨(p, lam), ?_⟩
    dsimp only
    rw [complexPsi_def]
    refine complexFaceCoords_eq hP₂ ?_
    dsimp only
    rw [← hFp]
    exact NormedSpace.sphereImage_apply_symm_apply T fun _ hx ↦ (mem_complexFaceAt_iff.mp hx).1

theorem complexPhi_neg {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂)
    (p : P₁) (lam : sphere (0 : ℂ) 1) :
    complexPhi T hP₁ hP₂ p ⟨-lam.1, by simp⟩ =
      complexPhi T hP₁ hP₂ p lam := by
  have : Nontrivial B₂ := nontrivial_of_sphere_equiv T
  let nlam : sphere (0 : ℂ) 1 := ⟨-lam.1, by simp⟩
  let ntau : sphere (0 : ℂ) 1 := ⟨-(complexTau T hP₁ hP₂ p lam).1, by simp⟩
  have hmax := complexFaceAt_mem_maximalConvexSphereSubsets (hP₁.subset p.2) lam.2
  have heq : complexFaceAt (complexPhi T hP₁ hP₂ p nlam).1 (complexTau T hP₁ hP₂ p nlam).1 =
      complexFaceAt (complexPhi T hP₁ hP₂ p lam).1 ntau.1 := by
    calc
      complexFaceAt (complexPhi T hP₁ hP₂ p nlam).1 (complexTau T hP₁ hP₂ p nlam).1
          = NormedSpace.sphereImage T (complexFaceAt p.1 (-lam.1)) :=
        (sphereImage_complexFaceAt T hP₁ hP₂ p nlam).symm
      _ = NormedSpace.sphereImage T (-complexFaceAt p.1 lam.1) := by
        rw [complexFaceAt_neg_eq]
      _ = -NormedSpace.sphereImage T (complexFaceAt p.1 lam.1) :=
        NormedSpace.sphereImage_neg_eq_neg T hmax
      _ = -complexFaceAt (complexPhi T hP₁ hP₂ p lam).1 (complexTau T hP₁ hP₂ p lam).1 := by
        rw [sphereImage_complexFaceAt]
      _ = complexFaceAt (complexPhi T hP₁ hP₂ p lam).1 ntau.1 :=
        (complexFaceAt_neg_eq _ _).symm
  exact (Prod.ext_iff.mp
    (@complexFaceAt_injective B₂ _ _ _ P₂ hP₂
      (complexPhi T hP₁ hP₂ p nlam, complexTau T hP₁ hP₂ p nlam)
      (complexPhi T hP₁ hP₂ p lam, ntau) heq)).1

theorem complexTau_neg {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂)
    (p : P₁) (lam : sphere (0 : ℂ) 1) :
    (complexTau T hP₁ hP₂ p ⟨-lam.1, by simp⟩).1 =
      -(complexTau T hP₁ hP₂ p lam).1 := by
  have : Nontrivial B₂ := nontrivial_of_sphere_equiv T
  let nlam : sphere (0 : ℂ) 1 := ⟨-lam.1, by simp⟩
  let ntau : sphere (0 : ℂ) 1 := ⟨-(complexTau T hP₁ hP₂ p lam).1, by simp⟩
  have hmax := complexFaceAt_mem_maximalConvexSphereSubsets (hP₁.subset p.2) lam.2
  have heq : complexFaceAt (complexPhi T hP₁ hP₂ p nlam).1 (complexTau T hP₁ hP₂ p nlam).1 =
      complexFaceAt (complexPhi T hP₁ hP₂ p lam).1 ntau.1 := by
    calc
      complexFaceAt (complexPhi T hP₁ hP₂ p nlam).1 (complexTau T hP₁ hP₂ p nlam).1
          = NormedSpace.sphereImage T (complexFaceAt p.1 (-lam.1)) :=
        (sphereImage_complexFaceAt T hP₁ hP₂ p nlam).symm
      _ = NormedSpace.sphereImage T (-complexFaceAt p.1 lam.1) := by
        rw [complexFaceAt_neg_eq]
      _ = -NormedSpace.sphereImage T (complexFaceAt p.1 lam.1) :=
        NormedSpace.sphereImage_neg_eq_neg T hmax
      _ = -complexFaceAt (complexPhi T hP₁ hP₂ p lam).1 (complexTau T hP₁ hP₂ p lam).1 := by
        rw [sphereImage_complexFaceAt]
      _ = complexFaceAt (complexPhi T hP₁ hP₂ p lam).1 ntau.1 :=
        (complexFaceAt_neg_eq _ _).symm
  exact congrArg (fun x : P₂ × sphere (0 : ℂ) 1 ↦ x.2.1)
    (@complexFaceAt_injective B₂ _ _ _ P₂ hP₂
      (complexPhi T hP₁ hP₂ p nlam, complexTau T hP₁ hP₂ p nlam)
      (complexPhi T hP₁ hP₂ p lam, ntau) heq)

/-- Equation `\eqref{important}` (`main.tex:386-388`):
`\phi(p, \lambda)(T(a)) = \tau(p, \lambda)` for `a \in F_{p, \lambda}`. -/
theorem complexPhi_apply_isometry {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂)
    (p : P₁) (lam : sphere (0 : ℂ) 1) {a : B₁} (ha : a ∈ complexFaceAt p.1 lam.1) :
    (complexPhi T hP₁ hP₂ p lam).1 (T ⟨a, (mem_complexFaceAt_iff.mp ha).1⟩).1 =
      (complexTau T hP₁ hP₂ p lam).1 := by
  have hmem : (T ⟨a, (mem_complexFaceAt_iff.mp ha).1⟩).1 ∈
      NormedSpace.sphereImage T (complexFaceAt p.1 lam.1) :=
    (NormedSpace.mem_sphereImage_iff).mpr ⟨⟨a, (mem_complexFaceAt_iff.mp ha).1⟩, ha, rfl⟩
  rw [sphereImage_complexFaceAt T hP₁ hP₂ p lam, mem_complexFaceAt_iff] at hmem
  exact hmem.2

/-- Real version of `\Psi = I_{B₂} \circ \mathfrak{T} \circ I_{B₁}^{-1}` (`main.tex:331-356`). -/
noncomputable def realPsi {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℝ B₁)} {P₂ : Set (StrongDual ℝ B₂)}
    (hP₁ : IsRealRepSet P₁) (hP₂ : IsRealRepSet P₂)
    (p : P₁) (lam : sphere (0 : ℝ) 1) : P₂ × sphere (0 : ℝ) 1 :=
  let _ : Nontrivial B₂ := nontrivial_of_sphere_equiv T
  realFaceCoords hP₂ ⟨NormedSpace.sphereImage T (realFaceAt p.1 lam.1),
    NormedSpace.sphereImage_mem_maximalConvexSphereSubsets T
      (realFaceAt_mem_maximalConvexSphereSubsets (hP₁.subset p.2) lam.2)⟩

/-- First component `\phi(p, \lambda) = (\Psi(p, \lambda))_1` in the real case (`main.tex:342`). -/
noncomputable def realPhi {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℝ B₁)} {P₂ : Set (StrongDual ℝ B₂)}
    (hP₁ : IsRealRepSet P₁) (hP₂ : IsRealRepSet P₂)
    (p : P₁) (lam : sphere (0 : ℝ) 1) : P₂ :=
  (realPsi T hP₁ hP₂ p lam).1

/-- Second component `\tau(p, \lambda) = (\Psi(p, \lambda))_2` in the real case (`main.tex:348`). -/
noncomputable def realTau {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℝ B₁)} {P₂ : Set (StrongDual ℝ B₂)}
    (hP₁ : IsRealRepSet P₁) (hP₂ : IsRealRepSet P₂)
    (p : P₁) (lam : sphere (0 : ℝ) 1) : sphere (0 : ℝ) 1 :=
  (realPsi T hP₁ hP₂ p lam).2

theorem realPsi_def {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℝ B₁)} {P₂ : Set (StrongDual ℝ B₂)}
    (hP₁ : IsRealRepSet P₁) (hP₂ : IsRealRepSet P₂)
    (p : P₁) (lam : sphere (0 : ℝ) 1) :
    let _ : Nontrivial B₂ := nontrivial_of_sphere_equiv T
    realPsi T hP₁ hP₂ p lam =
      realFaceCoords hP₂ ⟨NormedSpace.sphereImage T (realFaceAt p.1 lam.1),
        NormedSpace.sphereImage_mem_maximalConvexSphereSubsets T
          (realFaceAt_mem_maximalConvexSphereSubsets (hP₁.subset p.2) lam.2)⟩ := by
  rfl

theorem realPhi_def {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℝ B₁)} {P₂ : Set (StrongDual ℝ B₂)}
    (hP₁ : IsRealRepSet P₁) (hP₂ : IsRealRepSet P₂)
    (p : P₁) (lam : sphere (0 : ℝ) 1) :
    realPhi T hP₁ hP₂ p lam = (realPsi T hP₁ hP₂ p lam).1 := by
  rfl

theorem realTau_def {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℝ B₁)} {P₂ : Set (StrongDual ℝ B₂)}
    (hP₁ : IsRealRepSet P₁) (hP₂ : IsRealRepSet P₂)
    (p : P₁) (lam : sphere (0 : ℝ) 1) :
    realTau T hP₁ hP₂ p lam = (realPsi T hP₁ hP₂ p lam).2 := by
  rfl

theorem sphereImage_realFaceAt {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℝ B₁)} {P₂ : Set (StrongDual ℝ B₂)}
    (hP₁ : IsRealRepSet P₁) (hP₂ : IsRealRepSet P₂)
    (p : P₁) (lam : sphere (0 : ℝ) 1) :
    NormedSpace.sphereImage T (realFaceAt p.1 lam.1) =
      realFaceAt (realPhi T hP₁ hP₂ p lam).1 (realTau T hP₁ hP₂ p lam).1 := by
  have : Nontrivial B₂ := nontrivial_of_sphere_equiv T
  rw [realPhi_def, realTau_def, realPsi_def]
  exact realFaceCoords_spec hP₂ ⟨NormedSpace.sphereImage T (realFaceAt p.1 lam.1),
    NormedSpace.sphereImage_mem_maximalConvexSphereSubsets T
      (realFaceAt_mem_maximalConvexSphereSubsets (hP₁.subset p.2) lam.2)⟩

theorem realPsi_bijective {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℝ B₁)} {P₂ : Set (StrongDual ℝ B₂)}
    (hP₁ : IsRealRepSet P₁) (hP₂ : IsRealRepSet P₂) :
    Function.Bijective
      (fun x : P₁ × sphere (0 : ℝ) 1 ↦ realPsi T hP₁ hP₂ x.1 x.2) := by
  have : Nontrivial B₂ := nontrivial_of_sphere_equiv T
  refine ⟨fun ⟨p₁, lam₁⟩ ⟨p₂, lam₂⟩ h ↦ ?_, fun ⟨q, μ⟩ ↦ ?_⟩
  · have himg : NormedSpace.sphereImage T (realFaceAt p₁.1 lam₁.1) =
        NormedSpace.sphereImage T (realFaceAt p₂.1 lam₂.1) := by
      have h1 := sphereImage_realFaceAt T hP₁ hP₂ p₁ lam₁
      have h2 := sphereImage_realFaceAt T hP₁ hP₂ p₂ lam₂
      have hphi : realPhi T hP₁ hP₂ p₁ lam₁ = realPhi T hP₁ hP₂ p₂ lam₂ :=
        congrArg Prod.fst h
      have htau : realTau T hP₁ hP₂ p₁ lam₁ = realTau T hP₁ hP₂ p₂ lam₂ :=
        congrArg Prod.snd h
      rw [h1, h2, hphi, htau]
    have hface : realFaceAt p₁.1 lam₁.1 = realFaceAt p₂.1 lam₂.1 := by
      have h1 : realFaceAt p₁.1 lam₁.1 ⊆ sphere (0 : B₁) 1 := fun _ hx ↦
        (mem_realFaceAt_iff.mp hx).1
      have h2 : realFaceAt p₂.1 lam₂.1 ⊆ sphere (0 : B₁) 1 := fun _ hx ↦
        (mem_realFaceAt_iff.mp hx).1
      rw [← NormedSpace.sphereImage_symm_sphereImage T h1, himg,
        NormedSpace.sphereImage_symm_sphereImage T h2]
    exact realFaceAt_injective hP₁ hface
  · let G : Set B₂ := realFaceAt q.1 μ.1
    have hG : G ∈ NormedSpace.maximalConvexSphereSubsets B₂ :=
      realFaceAt_mem_maximalConvexSphereSubsets (hP₂.subset q.2) μ.2
    let F : Set B₁ := NormedSpace.sphereImage T.symm G
    have hF : F ∈ NormedSpace.maximalConvexSphereSubsets B₁ :=
      NormedSpace.sphereImage_mem_maximalConvexSphereSubsets T.symm hG
    obtain ⟨⟨p, lam⟩, hFp, _⟩ := existsUnique_realFaceAt hP₁ hF
    refine ⟨(p, lam), ?_⟩
    dsimp only
    rw [realPsi_def]
    refine realFaceCoords_eq hP₂ ?_
    dsimp only
    rw [← hFp]
    exact NormedSpace.sphereImage_apply_symm_apply T fun _ hx ↦ (mem_realFaceAt_iff.mp hx).1

theorem realPhi_neg {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℝ B₁)} {P₂ : Set (StrongDual ℝ B₂)}
    (hP₁ : IsRealRepSet P₁) (hP₂ : IsRealRepSet P₂)
    (p : P₁) (lam : sphere (0 : ℝ) 1) :
    realPhi T hP₁ hP₂ p ⟨-lam.1, by simp⟩ =
      realPhi T hP₁ hP₂ p lam := by
  have : Nontrivial B₂ := nontrivial_of_sphere_equiv T
  let nlam : sphere (0 : ℝ) 1 := ⟨-lam.1, by simp⟩
  let ntau : sphere (0 : ℝ) 1 := ⟨-(realTau T hP₁ hP₂ p lam).1, by simp⟩
  have hmax := realFaceAt_mem_maximalConvexSphereSubsets (hP₁.subset p.2) lam.2
  have heq : realFaceAt (realPhi T hP₁ hP₂ p nlam).1 (realTau T hP₁ hP₂ p nlam).1 =
      realFaceAt (realPhi T hP₁ hP₂ p lam).1 ntau.1 := by
    calc
      realFaceAt (realPhi T hP₁ hP₂ p nlam).1 (realTau T hP₁ hP₂ p nlam).1
          = NormedSpace.sphereImage T (realFaceAt p.1 (-lam.1)) :=
        (sphereImage_realFaceAt T hP₁ hP₂ p nlam).symm
      _ = NormedSpace.sphereImage T (-realFaceAt p.1 lam.1) := by
        rw [realFaceAt_neg_eq]
      _ = -NormedSpace.sphereImage T (realFaceAt p.1 lam.1) :=
        NormedSpace.sphereImage_neg_eq_neg T hmax
      _ = -realFaceAt (realPhi T hP₁ hP₂ p lam).1 (realTau T hP₁ hP₂ p lam).1 := by
        rw [sphereImage_realFaceAt]
      _ = realFaceAt (realPhi T hP₁ hP₂ p lam).1 ntau.1 :=
        (realFaceAt_neg_eq _ _).symm
  exact (Prod.ext_iff.mp
    (@realFaceAt_injective B₂ _ _ _ P₂ hP₂
      (realPhi T hP₁ hP₂ p nlam, realTau T hP₁ hP₂ p nlam)
      (realPhi T hP₁ hP₂ p lam, ntau) heq)).1

theorem realTau_neg {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℝ B₁)} {P₂ : Set (StrongDual ℝ B₂)}
    (hP₁ : IsRealRepSet P₁) (hP₂ : IsRealRepSet P₂)
    (p : P₁) (lam : sphere (0 : ℝ) 1) :
    (realTau T hP₁ hP₂ p ⟨-lam.1, by simp⟩).1 =
      -(realTau T hP₁ hP₂ p lam).1 := by
  have : Nontrivial B₂ := nontrivial_of_sphere_equiv T
  let nlam : sphere (0 : ℝ) 1 := ⟨-lam.1, by simp⟩
  let ntau : sphere (0 : ℝ) 1 := ⟨-(realTau T hP₁ hP₂ p lam).1, by simp⟩
  have hmax := realFaceAt_mem_maximalConvexSphereSubsets (hP₁.subset p.2) lam.2
  have heq : realFaceAt (realPhi T hP₁ hP₂ p nlam).1 (realTau T hP₁ hP₂ p nlam).1 =
      realFaceAt (realPhi T hP₁ hP₂ p lam).1 ntau.1 := by
    calc
      realFaceAt (realPhi T hP₁ hP₂ p nlam).1 (realTau T hP₁ hP₂ p nlam).1
          = NormedSpace.sphereImage T (realFaceAt p.1 (-lam.1)) :=
        (sphereImage_realFaceAt T hP₁ hP₂ p nlam).symm
      _ = NormedSpace.sphereImage T (-realFaceAt p.1 lam.1) := by
        rw [realFaceAt_neg_eq]
      _ = -NormedSpace.sphereImage T (realFaceAt p.1 lam.1) :=
        NormedSpace.sphereImage_neg_eq_neg T hmax
      _ = -realFaceAt (realPhi T hP₁ hP₂ p lam).1 (realTau T hP₁ hP₂ p lam).1 := by
        rw [sphereImage_realFaceAt]
      _ = realFaceAt (realPhi T hP₁ hP₂ p lam).1 ntau.1 :=
        (realFaceAt_neg_eq _ _).symm
  exact congrArg (fun x : P₂ × sphere (0 : ℝ) 1 ↦ x.2.1)
    (@realFaceAt_injective B₂ _ _ _ P₂ hP₂
      (realPhi T hP₁ hP₂ p nlam, realTau T hP₁ hP₂ p nlam)
      (realPhi T hP₁ hP₂ p lam, ntau) heq)

theorem realPhi_indep {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℝ B₁)} {P₂ : Set (StrongDual ℝ B₂)}
    (hP₁ : IsRealRepSet P₁) (hP₂ : IsRealRepSet P₂)
    (p : P₁) (lam : sphere (0 : ℝ) 1) :
    realPhi T hP₁ hP₂ p lam = realPhi T hP₁ hP₂ p ⟨1, by simp⟩ := by
  have h1 : |lam.1| = 1 := by
    rw [← Real.norm_eq_abs]
    exact mem_sphere_zero_iff_norm.mp lam.2
  rcases abs_eq zero_le_one |>.mp h1 with hpos | hneg
  · have hlam : lam = ⟨1, by simp⟩ := Subtype.ext hpos
    rw [hlam]
  · have hlam : lam = ⟨-1, by simp⟩ := Subtype.ext hneg
    rw [hlam]
    exact realPhi_neg T hP₁ hP₂ p ⟨1, by simp⟩

theorem realTau_eq_mul_one {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℝ B₁)} {P₂ : Set (StrongDual ℝ B₂)}
    (hP₁ : IsRealRepSet P₁) (hP₂ : IsRealRepSet P₂)
    (p : P₁) (lam : sphere (0 : ℝ) 1) :
    (realTau T hP₁ hP₂ p lam).1 = lam.1 * (realTau T hP₁ hP₂ p ⟨1, by simp⟩).1 := by
  have h1 : |lam.1| = 1 := by
    rw [← Real.norm_eq_abs]
    exact mem_sphere_zero_iff_norm.mp lam.2
  rcases abs_eq zero_le_one |>.mp h1 with hpos | hneg
  · have hlam : lam = ⟨1, by simp⟩ := Subtype.ext hpos
    rw [hlam, one_mul]
  · have hlam : lam = ⟨-1, by simp⟩ := Subtype.ext hneg
    rw [hlam, realTau_neg T hP₁ hP₂ p ⟨1, by simp⟩]
    ring

/-- Real version of `\eqref{important}` (`main.tex:386-388`) and `\eqref{rthen}`
(`main.tex:881-885`). -/
theorem realPhi_apply_isometry {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℝ B₁)} {P₂ : Set (StrongDual ℝ B₂)}
    (hP₁ : IsRealRepSet P₁) (hP₂ : IsRealRepSet P₂)
    (p : P₁) (lam : sphere (0 : ℝ) 1) {a : B₁} (ha : a ∈ realFaceAt p.1 lam.1) :
    (realPhi T hP₁ hP₂ p lam).1 (T ⟨a, (mem_realFaceAt_iff.mp ha).1⟩).1 =
      (realTau T hP₁ hP₂ p lam).1 := by
  have hmem : (T ⟨a, (mem_realFaceAt_iff.mp ha).1⟩).1 ∈
      NormedSpace.sphereImage T (realFaceAt p.1 lam.1) :=
    (NormedSpace.mem_sphereImage_iff).mpr ⟨⟨a, (mem_realFaceAt_iff.mp ha).1⟩, ha, rfl⟩
  rw [sphereImage_realFaceAt T hP₁ hP₂ p lam, mem_realFaceAt_iff] at hmem
  exact hmem.2

/-- Equation `\eqref{rthen}` (`main.tex:881-885`): for real spaces,
`\phi(p)(T(a)) = \tau(p, 1) p(a)` whenever `a \in S(B₁)` and `|p(a)| = 1`. -/
theorem realPhi_apply_isometry_of_abs_eq_one {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℝ B₁)} {P₂ : Set (StrongDual ℝ B₂)}
    (hP₁ : IsRealRepSet P₁) (hP₂ : IsRealRepSet P₂)
    (p : P₁) {a : B₁} (ha : a ∈ sphere (0 : B₁) 1) (hpa : |p.1 a| = 1) :
    (realPhi T hP₁ hP₂ p ⟨1, by simp⟩).1 (T ⟨a, ha⟩).1 =
      (realTau T hP₁ hP₂ p ⟨1, by simp⟩).1 * p.1 a := by
  have hp_sph : p.1 a ∈ sphere (0 : ℝ) 1 := by simpa [mem_sphere_zero_iff_norm] using hpa
  have ha_mem : a ∈ realFaceAt p.1 (p.1 a) := (mem_realFaceAt_iff).mpr ⟨ha, rfl⟩
  have h1 := realPhi_apply_isometry T hP₁ hP₂ p ⟨p.1 a, hp_sph⟩ ha_mem
  rw [realPhi_indep T hP₁ hP₂ p ⟨p.1 a, hp_sph⟩,
    realTau_eq_mul_one T hP₁ hP₂ p ⟨p.1 a, hp_sph⟩] at h1
  rw [h1, mul_comm]

end Section2

end Papers.arxiv_2107_01515


