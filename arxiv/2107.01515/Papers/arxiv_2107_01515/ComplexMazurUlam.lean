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
public import Papers.arxiv_2107_01515.SphericalFaces
public import Papers.arxiv_2107_01515.UniformAlgebra
public import Papers.arxiv_2107_01515.UniformAlgebraMSet

import Mathlib.Topology.Instances.Discrete

/-!
# Complex Mazur–Ulam Property: Hausdorff Condition, `M_{p, \alpha}`, and Uniform Algebras

This module formalizes Sections 3 and 4 of Osamu Hatori's *The Mazur–Ulam property for uniform
algebras* (`arXiv:2107.01515`, `main.tex:441-873`), establishing `Lemma \ref{lemma8}` and the
representative-set Hausdorff characterization, `Lemma \ref{lemma9}` (`complexPhi` independence and
`complexPosReps` / `complexNegReps`), `Lemma \ref{mpalpha}`, `Lemma \ref{lemma}`,
`Proposition \ref{prop15}`, `Theorem \ref{main}`, and a witness on `C(Bool, \mathbb{C})`.
-/

public section

open Set Metric

namespace Papers.arxiv_2107_01515

section Helpers

private lemma sphere_ne_zero {γ : sphere (0 : ℂ) 1} : γ.1 ≠ 0 := fun h0 ↦ by
  have h1 := mem_sphere_zero_iff_norm.mp γ.2
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

private lemma conj_mul_self_of_mem_sphere {γ : sphere (0 : ℂ) 1} :
    starRingEnd ℂ γ.1 * γ.1 = 1 := by
  have h := Complex.mul_conj' γ.1
  rw [mem_sphere_zero_iff_norm.mp γ.2, Complex.ofReal_one, one_pow, mul_comm] at h
  simpa using h

private lemma mul_conj_self_of_mem_sphere {γ : sphere (0 : ℂ) 1} :
    γ.1 * starRingEnd ℂ γ.1 = 1 := by
  rw [mul_comm]; exact conj_mul_self_of_mem_sphere

private lemma re_sq_add_im_sq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z.re ^ 2 + z.im ^ 2 = 1 := by
  have h := congrArg (· ^ 2) hz
  rw [Complex.sq_norm, Complex.normSq_apply] at h; linarith [sq z.re, sq z.im]

private lemma sq_norm_sub_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z - 1‖ ^ 2 = 2 - 2 * z.re := by
  have hsq := re_sq_add_im_sq_of_norm_eq_one hz
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  linarith

private lemma sq_norm_sub_I_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z - Complex.I‖ ^ 2 = 2 - 2 * z.im := by
  have hsq := re_sq_add_im_sq_of_norm_eq_one hz
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.I_re, sub_zero, Complex.sub_im, Complex.I_im]
  linarith

private lemma sq_norm_add_I_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z + Complex.I‖ ^ 2 = 2 + 2 * z.im := by
  have hsq := re_sq_add_im_sq_of_norm_eq_one hz
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.I_re, add_zero, Complex.add_im, Complex.I_im]
  linarith

private lemma complexFaceAt_nonempty {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [Nontrivial B] {p : StrongDual ℂ B} (hp : p ∈ complexExtremeDuals B)
    (lam : sphere (0 : ℂ) 1) : (complexFaceAt p lam.1).Nonempty := by
  obtain ⟨a₀, ha₀⟩ := NormedSpace.nonempty_of_mem_maximalConvexSphereSubsets
    (mem_complexExtremeDuals_iff.mp hp).2
  rw [mem_complexFaceAt_iff] at ha₀
  exact ⟨lam.1 • a₀, mem_complexFaceAt_iff.mpr ⟨by
    rw [mem_sphere_zero_iff_norm, norm_smul, mem_sphere_zero_iff_norm.mp lam.2,
      mem_sphere_zero_iff_norm.mp ha₀.1, one_mul],
    by rw [map_smul, smul_eq_mul, ha₀.2, mul_one]⟩⟩

private lemma complexFaceAt_bounded {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (p : StrongDual ℂ B) (lam : ℂ) : Bornology.IsBounded (complexFaceAt p lam) :=
  isBounded_sphere.subset fun _ h ↦ (mem_complexFaceAt_iff.mp h).1

private lemma complexFaceAt_eq_of_one_eq {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {q₁ q₂ : StrongDual ℂ B} (h1 : complexFaceAt q₁ 1 = complexFaceAt q₂ 1)
    (lam : sphere (0 : ℂ) 1) : complexFaceAt q₁ lam.1 = complexFaceAt q₂ lam.1 := by
  have hiff : ∀ (q : StrongDual ℂ B) (a : B),
      a ∈ complexFaceAt q lam.1 ↔ lam.1⁻¹ • a ∈ complexFaceAt q 1 := fun q a ↦ by
    simp only [mem_complexFaceAt_iff, mem_sphere_zero_iff_norm, norm_smul, norm_inv,
      mem_sphere_zero_iff_norm.mp lam.2, inv_one, one_mul, map_smul, smul_eq_mul,
      inv_mul_eq_one₀ (sphere_ne_zero (γ := lam)), eq_comm]
  ext a; rw [hiff q₁ a, hiff q₂ a, h1]

private lemma sphere_circle_inter {lam lam' α : sphere (0 : ℂ) 1}
    (hdist : ‖lam.1 - α.1‖ = ‖lam.1 - lam'.1‖) :
    α = lam' ∨ α.1 = lam.1 ^ 2 * starRingEnd ℂ lam'.1 := by
  let u : ℂ := α.1 * starRingEnd ℂ lam.1
  let v : ℂ := lam'.1 * starRingEnd ℂ lam.1
  have hu : ‖u‖ = 1 := by
    rw [norm_mul, mem_sphere_zero_iff_norm.mp α.2, Complex.norm_conj,
      mem_sphere_zero_iff_norm.mp lam.2, mul_one]
  have hv : ‖v‖ = 1 := by
    rw [norm_mul, mem_sphere_zero_iff_norm.mp lam'.2, Complex.norm_conj,
      mem_sphere_zero_iff_norm.mp lam.2, mul_one]
  have hnorm_sub : ∀ (z : sphere (0 : ℂ) 1),
      ‖z.1 * starRingEnd ℂ lam.1 - 1‖ = ‖lam.1 - z.1‖ := fun z ↦ by
    calc ‖z.1 * starRingEnd ℂ lam.1 - 1‖
          = ‖(z.1 - lam.1) * starRingEnd ℂ lam.1‖ := by
            congr 1; rw [sub_mul, mul_conj_self_of_mem_sphere]
      _ = ‖lam.1 - z.1‖ := by
            rw [norm_mul, Complex.norm_conj, mem_sphere_zero_iff_norm.mp lam.2,
              mul_one, norm_sub_rev]
  have hsq_eq : ‖u - 1‖ ^ 2 = ‖v - 1‖ ^ 2 := by rw [hnorm_sub α, hnorm_sub lam', hdist]
  rw [sq_norm_sub_one_of_norm_eq_one hu, sq_norm_sub_one_of_norm_eq_one hv] at hsq_eq
  have hre : u.re = v.re := by linarith
  have husq := re_sq_add_im_sq_of_norm_eq_one hu
  have hvsq := re_sq_add_im_sq_of_norm_eq_one hv
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show u.im ^ 2 = v.im ^ 2 by rw [hre] at husq; linarith)
    with him | him
  · left; apply Subtype.ext
    calc α.1 = u * lam.1 := by dsimp [u]; rw [mul_assoc, conj_mul_self_of_mem_sphere, mul_one]
      _ = v * lam.1 := by rw [Complex.ext hre him]
      _ = lam'.1 := by dsimp [v]; rw [mul_assoc, conj_mul_self_of_mem_sphere, mul_one]
  · right
    have huconj : u = starRingEnd ℂ v := Complex.ext hre (by simpa using him)
    calc α.1 = u * lam.1 := by dsimp [u]; rw [mul_assoc, conj_mul_self_of_mem_sphere, mul_one]
      _ = starRingEnd ℂ v * lam.1 := by rw [huconj]
      _ = (lam.1 * starRingEnd ℂ lam'.1) * lam.1 := by
          dsimp [v]; rw [map_mul, Complex.conj_conj, mul_comm (starRingEnd ℂ lam'.1)]
      _ = lam.1 ^ 2 * starRingEnd ℂ lam'.1 := by ring

end Helpers

section HausdorffDistance

/-- First part of `Lemma \ref{lemma8}` (`main.tex:455-461`): for any `p ∈ complexExtremeDuals B`
in a nontrivial complex normed space `B` and `lam₁, lam₂ ∈ S(ℂ)`,
`d_H(F_{p, λ₁}, F_{p, λ₂}) = |λ₁ - λ₂|`. -/
theorem hausdorffDist_complexFaceAt_same {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [Nontrivial B] {p : StrongDual ℂ B} (hp : p ∈ complexExtremeDuals B)
    (lam₁ lam₂ : sphere (0 : ℂ) 1) :
    hausdorffDist (complexFaceAt p lam₁.1) (complexFaceAt p lam₂.1) = ‖lam₁.1 - lam₂.1‖ := by
  have hne₁ := complexFaceAt_nonempty hp lam₁
  have hne₂ := complexFaceAt_nonempty hp lam₂
  have hfin : hausdorffEDist (complexFaceAt p lam₁.1) (complexFaceAt p lam₂.1) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hne₁ hne₂
      (complexFaceAt_bounded p lam₁.1) (complexFaceAt_bounded p lam₂.1)
  have hp_norm : ‖p‖ ≤ 1 := mem_closedBall_zero_iff.mp (mem_complexExtremeDuals_iff.mp hp).1.1
  have hhalf : ∀ (μ₁ μ₂ : sphere (0 : ℂ) 1) (a : B), a ∈ complexFaceAt p μ₁.1 →
      ∃ b ∈ complexFaceAt p μ₂.1, dist a b ≤ ‖μ₁.1 - μ₂.1‖ := fun μ₁ μ₂ a ha ↦ by
    rw [mem_complexFaceAt_iff] at ha
    have hμ₁_ne : μ₁.1 ≠ 0 := sphere_ne_zero
    refine ⟨(μ₂.1 * μ₁.1⁻¹) • a, mem_complexFaceAt_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_mul, norm_inv,
        mem_sphere_zero_iff_norm.mp μ₂.2, mem_sphere_zero_iff_norm.mp μ₁.2,
        inv_one, mul_one, one_mul]; exact mem_sphere_zero_iff_norm.mp ha.1
    · rw [map_smul, smul_eq_mul, ha.2, mul_assoc, inv_mul_cancel₀ hμ₁_ne, mul_one]
    · rw [dist_eq_norm, show a - (μ₂.1 * μ₁.1⁻¹) • a = (1 - μ₂.1 * μ₁.1⁻¹) • a by
          rw [sub_smul, one_smul], norm_smul, mem_sphere_zero_iff_norm.mp ha.1, mul_one,
        show (1 : ℂ) - μ₂.1 * μ₁.1⁻¹ = (μ₁.1 - μ₂.1) * μ₁.1⁻¹ by field_simp [hμ₁_ne],
        norm_mul, norm_inv, mem_sphere_zero_iff_norm.mp μ₁.2, inv_one, mul_one]
  refine le_antisymm ?_ ?_
  · refine hausdorffDist_le_of_mem_dist (norm_nonneg _) (fun a ha ↦ hhalf lam₁ lam₂ a ha)
      fun b hb ↦ ?_
    obtain ⟨a, ha, hd⟩ := hhalf lam₂ lam₁ b hb
    exact ⟨a, ha, by rwa [norm_sub_rev] at hd⟩
  · obtain ⟨a, ha⟩ := hne₁
    refine ((le_infDist hne₂).mpr fun b hb ↦ ?_).trans (infDist_le_hausdorffDist_of_mem ha hfin)
    rw [mem_complexFaceAt_iff] at ha hb
    calc ‖lam₁.1 - lam₂.1‖ = ‖p (a - b)‖ := by rw [map_sub, ha.2, hb.2]
      _ ≤ ‖p‖ * ‖a - b‖ := p.le_opNorm _
      _ ≤ 1 * ‖a - b‖ := mul_le_mul_of_nonneg_right hp_norm (norm_nonneg _)
      _ = dist a b := by rw [one_mul, dist_eq_norm]

/-- Second part of `Lemma \ref{lemma8}` (`main.tex:462-468`): if
`(complexFaceAt p γ.1 ∩ complexFaceAt p' (-γ'.1)).Nonempty`, then
`d_H(F_{p, γ}, F_{p', γ'}) = 2`. -/
theorem hausdorffDist_complexFaceAt_of_inter_nonempty {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {p p' : StrongDual ℂ B} (_hp : p ∈ complexExtremeDuals B) (hp' : p' ∈ complexExtremeDuals B)
    {γ γ' : sphere (0 : ℂ) 1}
    (hne : (complexFaceAt p γ.1 ∩ complexFaceAt p' (-γ'.1)).Nonempty) :
    hausdorffDist (complexFaceAt p γ.1) (complexFaceAt p' γ'.1) = 2 := by
  obtain ⟨a, ha₁, ha₂⟩ := hne
  have hna₂ : -a ∈ complexFaceAt p' γ'.1 := by
    rw [mem_complexFaceAt_iff] at ha₂ ⊢
    exact ⟨by simpa [mem_sphere_zero_iff_norm] using ha₂.1, by simp [ha₂.2]⟩
  have hne₂ : (complexFaceAt p' γ'.1).Nonempty := ⟨-a, hna₂⟩
  have hfin : hausdorffEDist (complexFaceAt p γ.1) (complexFaceAt p' γ'.1) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨a, ha₁⟩ hne₂
      (complexFaceAt_bounded p γ.1) (complexFaceAt_bounded p' γ'.1)
  have hp'_norm : ‖p'‖ ≤ 1 := mem_closedBall_zero_iff.mp (mem_complexExtremeDuals_iff.mp hp').1.1
  have hle2 : ∀ x ∈ sphere (0 : B) 1, ∀ y ∈ sphere (0 : B) 1, dist x y ≤ 2 := fun x hx y hy ↦ by
    rw [dist_eq_norm]
    exact (norm_sub_le x y).trans (by
      rw [mem_sphere_zero_iff_norm.mp hx, mem_sphere_zero_iff_norm.mp hy]; norm_num)
  refine le_antisymm ?_ ?_
  · exact hausdorffDist_le_of_mem_dist (by norm_num)
      (fun x hx ↦ ⟨-a, hna₂, hle2 x (mem_complexFaceAt_iff.mp hx).1 (-a)
        (mem_complexFaceAt_iff.mp hna₂).1⟩)
      (fun y hy ↦ ⟨a, ha₁, hle2 y (mem_complexFaceAt_iff.mp hy).1 a
        (mem_complexFaceAt_iff.mp ha₁).1⟩)
  · refine ((le_infDist hne₂).mpr fun b hb ↦ ?_).trans (infDist_le_hausdorffDist_of_mem ha₁ hfin)
    rw [mem_complexFaceAt_iff] at ha₂ hb
    calc (2 : ℝ) = ‖(-2 : ℂ) * γ'.1‖ := by
          rw [norm_mul, mem_sphere_zero_iff_norm.mp γ'.2, mul_one]; norm_num
      _ = ‖p' (a - b)‖ := by rw [map_sub, ha₂.2, hb.2]; congr 1; ring
      _ ≤ ‖p'‖ * ‖a - b‖ := p'.le_opNorm _
      _ ≤ 1 * ‖a - b‖ := mul_le_mul_of_nonneg_right hp'_norm (norm_nonneg _)
      _ = dist a b := by rw [one_mul, dist_eq_norm]

/-- Characterization of `SatisfiesHausdorffCondition B` in terms of a representative set `P`
(`main.tex:486-496`): `B` satisfies the Hausdorff condition iff `d_H(F_{p, λ₁}, F_{p', λ₂}) = 2`
for all distinct `p ≠ p'` in `P` and all `λ₁, λ₂ ∈ S(ℂ)`. -/
theorem satisfiesHausdorffCondition_iff_repSet {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [Nontrivial B]
    {P : Set (StrongDual ℂ B)} (hP : IsComplexRepSet P) :
    SatisfiesHausdorffCondition B ↔
      ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → ∀ lam₁ lam₂ : sphere (0 : ℂ) 1,
        hausdorffDist (complexFaceAt p lam₁.1) (complexFaceAt p' lam₂.1) = 2 := by
  rw [satisfiesHausdorffCondition_iff]
  constructor
  · intro hH p hp p' hp' hpne lam₁ lam₂
    refine (hH p (hP.subset hp) p' (hP.subset hp') lam₁ lam₂).2 fun heqv ↦ hpne ?_
    exact congrArg Subtype.val ((hP.existsUnique (hP.subset hp)).unique
      (y₁ := ⟨p, hp⟩) (y₂ := ⟨p', hp'⟩) (complexFaceEquiv_refl p) heqv)
  · intro hRHS q₁ hq₁ q₂ hq₂ lam₁ lam₂
    constructor
    · intro γ hface
      have h1 := complexFaceAt_eq_of_one_eq hface lam₁
      have h2 : complexFaceAt q₂ lam₂.1 = complexFaceAt (γ.1 • q₂) (γ.1 * lam₂.1) := by
        rw [complexFaceAt_smul q₂ γ.2, Complex.star_def, ← mul_assoc,
          conj_mul_self_of_mem_sphere, one_mul]
      let μ₂ : sphere (0 : ℂ) 1 := ⟨γ.1 * lam₂.1, by
        rw [mem_sphere_zero_iff_norm, norm_mul, mem_sphere_zero_iff_norm.mp γ.2,
          mem_sphere_zero_iff_norm.mp lam₂.2, mul_one]⟩
      rw [h1, h2]
      exact hausdorffDist_complexFaceAt_same (smul_mem_complexExtremeDuals γ.2 hq₂) lam₁ μ₂
    · intro hneq
      obtain ⟨p₁, hp₁_eqv, _⟩ := hP.existsUnique hq₁
      obtain ⟨p₂, hp₂_eqv, _⟩ := hP.existsUnique hq₂
      have hpne : p₁.1 ≠ p₂.1 := fun hEq ↦ hneq (complexFaceEquiv_trans hp₁_eqv
        (hEq ▸ complexFaceEquiv_symm hp₂_eqv))
      obtain ⟨γ₁, hγ₁⟩ := complexFaceEquiv_iff.mp hp₁_eqv
      obtain ⟨γ₂, hγ₂⟩ := complexFaceEquiv_iff.mp hp₂_eqv
      let μ₁ : sphere (0 : ℂ) 1 := ⟨star γ₁.1 * lam₁.1, by
        rw [mem_sphere_zero_iff_norm, norm_mul, norm_star, mem_sphere_zero_iff_norm.mp γ₁.2,
          mem_sphere_zero_iff_norm.mp lam₁.2, one_mul]⟩
      let μ₂ : sphere (0 : ℂ) 1 := ⟨star γ₂.1 * lam₂.1, by
        rw [mem_sphere_zero_iff_norm, norm_mul, norm_star, mem_sphere_zero_iff_norm.mp γ₂.2,
          mem_sphere_zero_iff_norm.mp lam₂.2, one_mul]⟩
      rw [complexFaceAt_eq_of_one_eq hγ₁ lam₁, complexFaceAt_smul p₁.1 γ₁.2,
        complexFaceAt_eq_of_one_eq hγ₂ lam₂, complexFaceAt_smul p₂.1 γ₂.2]
      exact hRHS p₁.1 p₁.2 p₂.1 p₂.2 hpne μ₁ μ₂

end HausdorffDistance

section OrientationLemma

/-- First part of `Lemma \ref{lemma9}` (`main.tex:510`, `540-566`): when `B₁` satisfies the
Hausdorff distance condition, `\phi(p, \lambda)` does not depend on `\lambda \in \mathbb{T}`. -/
theorem complexPhi_indep_of_hausdorffCondition {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂)
    (hH : SatisfiesHausdorffCondition B₁)
    (p : P₁) (lam₁ lam₂ : sphere (0 : ℂ) 1) :
    complexPhi T hP₁ hP₂ p lam₁ = complexPhi T hP₁ hP₂ p lam₂ := by
  have : Nontrivial B₂ := nontrivial_of_sphere_equiv T
  by_contra hne
  have hne_lam : lam₁ ≠ lam₂ := fun h ↦ hne (congrArg (complexPhi T hP₁ hP₂ p) h)
  have hne_neg : lam₂ ≠ ⟨-lam₁.1, by simp⟩ := by
    rintro rfl; exact hne (complexPhi_neg T hP₁ hP₂ p lam₁).symm
  have hlt2 : ‖lam₁.1 - lam₂.1‖ < 2 := by
    have hle : ‖lam₁.1 - lam₂.1‖ ≤ 2 := (norm_sub_le lam₁.1 lam₂.1).trans (by
      rw [mem_sphere_zero_iff_norm.mp lam₁.2, mem_sphere_zero_iff_norm.mp lam₂.2]; norm_num)
    refine lt_of_le_of_ne hle fun heq ↦ hne_neg (Subtype.ext ?_)
    have h1 := re_sq_add_im_sq_of_norm_eq_one (mem_sphere_zero_iff_norm.mp lam₁.2)
    have h2 := re_sq_add_im_sq_of_norm_eq_one (mem_sphere_zero_iff_norm.mp lam₂.2)
    have hsum_sq : ‖lam₁.1 - lam₂.1‖ ^ 2 + ‖lam₁.1 + lam₂.1‖ ^ 2 = 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]; linarith
    have hzero : ‖lam₁.1 + lam₂.1‖ = 0 := by
      rw [heq] at hsum_sq; nlinarith [norm_nonneg (lam₁.1 + lam₂.1)]
    exact eq_neg_of_add_eq_zero_right (norm_eq_zero.mp hzero)
  let lam'' : sphere (0 : ℂ) 1 := ⟨lam₁.1 ^ 2 * starRingEnd ℂ lam₂.1, by
    rw [mem_sphere_zero_iff_norm, norm_mul, norm_pow, Complex.norm_conj,
      mem_sphere_zero_iff_norm.mp lam₁.2, mem_sphere_zero_iff_norm.mp lam₂.2]; norm_num⟩
  have hne_lam'' : lam₂ ≠ lam'' := fun h ↦ by
    have hval : lam₂.1 = lam₁.1 ^ 2 * starRingEnd ℂ lam₂.1 := congrArg Subtype.val h
    have hsq : lam₂.1 ^ 2 = lam₁.1 ^ 2 := calc
      lam₂.1 ^ 2 = (lam₁.1 ^ 2 * starRingEnd ℂ lam₂.1) * lam₂.1 := by
        rw [sq]; exact congrArg (· * lam₂.1) hval
      _ = lam₁.1 ^ 2 * (starRingEnd ℂ lam₂.1 * lam₂.1) := mul_assoc _ _ _
      _ = lam₁.1 ^ 2 := by rw [conj_mul_self_of_mem_sphere, mul_one]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq
    · exact hne_lam (Subtype.ext heq.symm)
    · exact hne_neg (Subtype.ext heq)
  have hdist_lam'' : ‖lam₁.1 - lam''.1‖ = ‖lam₁.1 - lam₂.1‖ := by
    calc ‖lam₁.1 - lam''.1‖ = ‖lam₁.1 * starRingEnd ℂ lam₂.1 * (lam₂.1 - lam₁.1)‖ := by
          congr 1; dsimp [lam'']
          calc lam₁.1 - lam₁.1 ^ 2 * starRingEnd ℂ lam₂.1
                = lam₁.1 * (lam₂.1 * starRingEnd ℂ lam₂.1) -
                    lam₁.1 ^ 2 * starRingEnd ℂ lam₂.1 := by
                    rw [mul_conj_self_of_mem_sphere, mul_one]
            _ = lam₁.1 * starRingEnd ℂ lam₂.1 * (lam₂.1 - lam₁.1) := by ring
      _ = ‖lam₁.1 - lam₂.1‖ := by
          rw [norm_mul, norm_mul, Complex.norm_conj, mem_sphere_zero_iff_norm.mp lam₁.2,
            mem_sphere_zero_iff_norm.mp lam₂.2, one_mul, one_mul, norm_sub_rev]
  have huniq : ∀ x : P₁ × sphere (0 : ℂ) 1,
      hausdorffDist (complexFaceAt p.1 lam₁.1) (complexFaceAt x.1.1 x.2.1) = ‖lam₁.1 - lam₂.1‖ →
      x = (p, lam₂) ∨ x = (p, lam'') := by
    rintro ⟨q, α⟩ hdist
    have hqp : q = p := by
      by_contra hqne
      have h2 := (satisfiesHausdorffCondition_iff_repSet hP₁).mp hH
        p.1 p.2 q.1 q.2 (fun h ↦ hqne (Subtype.ext h.symm)) lam₁ α
      linarith
    subst q
    rw [hausdorffDist_complexFaceAt_same (hP₁.subset p.2) lam₁ α] at hdist
    rcases sphere_circle_inter hdist with rfl | hα''
    · exact Or.inl rfl
    · exact Or.inr (Prod.ext rfl (Subtype.ext hα''))
  let p₂ := complexPhi T hP₁ hP₂ p lam₁
  let τ₁ := complexTau T hP₁ hP₂ p lam₁
  let y₁ : P₂ × sphere (0 : ℂ) 1 := (p₂, ⟨lam₁.1 * starRingEnd ℂ lam₂.1 * τ₁.1, by
    rw [mem_sphere_zero_iff_norm, norm_mul, norm_mul, Complex.norm_conj,
      mem_sphere_zero_iff_norm.mp lam₁.2, mem_sphere_zero_iff_norm.mp lam₂.2,
      mem_sphere_zero_iff_norm.mp τ₁.2, mul_one, mul_one]⟩)
  let y₂ : P₂ × sphere (0 : ℂ) 1 := (p₂, ⟨lam₁.1 * starRingEnd ℂ lam''.1 * τ₁.1, by
    rw [mem_sphere_zero_iff_norm, norm_mul, norm_mul, Complex.norm_conj,
      mem_sphere_zero_iff_norm.mp lam₁.2, mem_sphere_zero_iff_norm.mp lam''.2,
      mem_sphere_zero_iff_norm.mp τ₁.2, mul_one, mul_one]⟩)
  let y₃ : P₂ × sphere (0 : ℂ) 1 := (complexPhi T hP₁ hP₂ p lam₂, complexTau T hP₁ hP₂ p lam₂)
  have hy₁₂ : y₁ ≠ y₂ := fun h ↦ by
    have hv := congrArg (fun y : P₂ × sphere (0 : ℂ) 1 ↦ y.2.1) h
    dsimp [y₁, y₂] at hv
    exact hne_lam'' (Subtype.ext (star_injective (mul_left_cancel₀ (sphere_ne_zero (γ := lam₁))
      (mul_right_cancel₀ (sphere_ne_zero (γ := τ₁)) hv))))
  have hy₁₃ : y₁ ≠ y₃ := fun h ↦ hne (congrArg Prod.fst h)
  have hy₂₃ : y₂ ≠ y₃ := fun h ↦ hne (congrArg Prod.fst h)
  have htau_dist : ∀ μ : sphere (0 : ℂ) 1,
      ‖τ₁.1 - lam₁.1 * starRingEnd ℂ μ.1 * τ₁.1‖ = ‖lam₁.1 - μ.1‖ := fun μ ↦ by
    calc ‖τ₁.1 - lam₁.1 * starRingEnd ℂ μ.1 * τ₁.1‖
          = ‖(μ.1 - lam₁.1) * starRingEnd ℂ μ.1 * τ₁.1‖ := by
            congr 1
            calc τ₁.1 - lam₁.1 * starRingEnd ℂ μ.1 * τ₁.1
                  = (μ.1 * starRingEnd ℂ μ.1) * τ₁.1 -
                      lam₁.1 * starRingEnd ℂ μ.1 * τ₁.1 := by
                      rw [mul_conj_self_of_mem_sphere, one_mul]
              _ = (μ.1 - lam₁.1) * starRingEnd ℂ μ.1 * τ₁.1 := by ring
      _ = ‖lam₁.1 - μ.1‖ := by
            rw [norm_mul, norm_mul, Complex.norm_conj, mem_sphere_zero_iff_norm.mp μ.2,
              mem_sphere_zero_iff_norm.mp τ₁.2, mul_one, mul_one, norm_sub_rev]
  have hy_dist : ∀ y ∈ ({y₁, y₂, y₃} : Set (P₂ × sphere (0 : ℂ) 1)),
      hausdorffDist (complexFaceAt p₂.1 τ₁.1) (complexFaceAt y.1.1 y.2.1) =
        ‖lam₁.1 - lam₂.1‖ := by
    rintro y (rfl | rfl | rfl)
    · rw [hausdorffDist_complexFaceAt_same (hP₂.subset p₂.2) τ₁ y₁.2]; exact htau_dist lam₂
    · rw [hausdorffDist_complexFaceAt_same (hP₂.subset p₂.2) τ₁ y₂.2]
      exact (htau_dist lam'').trans hdist_lam''
    · rw [(sphereImage_complexFaceAt T hP₁ hP₂ p lam₁).symm,
        (sphereImage_complexFaceAt T hP₁ hP₂ p lam₂).symm,
        hausdorffDist_sphereImage T (fun _ h ↦ (mem_complexFaceAt_iff.mp h).1)
          (fun _ h ↦ (mem_complexFaceAt_iff.mp h).1),
        hausdorffDist_complexFaceAt_same (hP₁.subset p.2) lam₁ lam₂]
  have hbij := complexPsi_bijective T hP₁ hP₂
  obtain ⟨x₁, hx₁⟩ := hbij.surjective y₁
  obtain ⟨x₂, hx₂⟩ := hbij.surjective y₂
  obtain ⟨x₃, hx₃⟩ := hbij.surjective y₃
  have hx_dist : ∀ x : P₁ × sphere (0 : ℂ) 1,
      complexPsi T hP₁ hP₂ x.1 x.2 ∈ ({y₁, y₂, y₃} : Set (P₂ × sphere (0 : ℂ) 1)) →
      x = (p, lam₂) ∨ x = (p, lam'') := fun x hx_mem ↦ by
    refine huniq x ?_
    have hy := hy_dist _ hx_mem
    rw [← complexPhi_def, ← complexTau_def] at hy
    rw [← hausdorffDist_sphereImage T (fun _ h ↦ (mem_complexFaceAt_iff.mp h).1)
      (fun _ h ↦ (mem_complexFaceAt_iff.mp h).1),
      sphereImage_complexFaceAt T hP₁ hP₂ p lam₁,
      sphereImage_complexFaceAt T hP₁ hP₂ x.1 x.2]
    exact hy
  have hm₁ := hx_dist x₁ (hx₁ ▸ Or.inl rfl)
  have hm₂ := hx_dist x₂ (hx₂ ▸ Or.inr (Or.inl rfl))
  have hm₃ := hx_dist x₃ (hx₃ ▸ Or.inr (Or.inr rfl))
  rcases hm₁ with h₁ | h₁ <;> rcases hm₂ with h₂ | h₂
  · exact hy₁₂ (hx₁.symm.trans (by rw [h₁, ← h₂, hx₂]))
  · rcases hm₃ with h₃ | h₃
    · exact hy₁₃ (hx₁.symm.trans (by rw [h₁, ← h₃, hx₃]))
    · exact hy₂₃ (hx₂.symm.trans (by rw [h₂, ← h₃, hx₃]))
  · rcases hm₃ with h₃ | h₃
    · exact hy₂₃ (hx₂.symm.trans (by rw [h₂, ← h₃, hx₃]))
    · exact hy₁₃ (hx₁.symm.trans (by rw [h₁, ← h₃, hx₃]))
  · exact hy₁₂ (hx₁.symm.trans (by rw [h₁, ← h₂, hx₂]))

/-- The set `P_1^+` of representatives `p ∈ P_1` where `\tau(p, \cdot)` acts complex-linearly
(`main.tex:513`). -/
def complexPosReps {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂) : Set P₁ :=
  {p : P₁ | (complexTau T hP₁ hP₂ p ⟨Complex.I, by simp⟩).1 =
    Complex.I * (complexTau T hP₁ hP₂ p ⟨1, by simp⟩).1}

theorem complexPosReps_def {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂) :
    complexPosReps T hP₁ hP₂ = {p : P₁ | (complexTau T hP₁ hP₂ p ⟨Complex.I, by simp⟩).1 =
      Complex.I * (complexTau T hP₁ hP₂ p ⟨1, by simp⟩).1} := by
  rfl

@[simp, grind =]
theorem mem_complexPosReps_iff {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂) (p : P₁) :
    p ∈ complexPosReps T hP₁ hP₂ ↔
      (complexTau T hP₁ hP₂ p ⟨Complex.I, by simp⟩).1 =
        Complex.I * (complexTau T hP₁ hP₂ p ⟨1, by simp⟩).1 := Iff.rfl

/-- The set `P_1^-` of representatives `p ∈ P_1` where `\tau(p, \cdot)` acts conjugate-linearly
(`main.tex:519`). -/
def complexNegReps {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂) : Set P₁ :=
  {p : P₁ | (complexTau T hP₁ hP₂ p ⟨Complex.I, by simp⟩).1 =
    (-Complex.I) * (complexTau T hP₁ hP₂ p ⟨1, by simp⟩).1}

theorem complexNegReps_def {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂) :
    complexNegReps T hP₁ hP₂ = {p : P₁ | (complexTau T hP₁ hP₂ p ⟨Complex.I, by simp⟩).1 =
      (-Complex.I) * (complexTau T hP₁ hP₂ p ⟨1, by simp⟩).1} := by
  rfl

@[simp, grind =]
theorem mem_complexNegReps_iff {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂) (p : P₁) :
    p ∈ complexNegReps T hP₁ hP₂ ↔
      (complexTau T hP₁ hP₂ p ⟨Complex.I, by simp⟩).1 =
        (-Complex.I) * (complexTau T hP₁ hP₂ p ⟨1, by simp⟩).1 := Iff.rfl

/-- `P_1^+` and `P_1^-` are disjoint (`main.tex:522`). -/
theorem disjoint_complexPosReps_complexNegReps {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂) :
    Disjoint (complexPosReps T hP₁ hP₂) (complexNegReps T hP₁ hP₂) := by
  refine Set.disjoint_left.mpr fun p hpPos hpNeg ↦ ?_
  rw [mem_complexPosReps_iff] at hpPos; rw [mem_complexNegReps_iff] at hpNeg
  have him := congrArg Complex.im (mul_right_cancel₀ sphere_ne_zero (hpPos.symm.trans hpNeg))
  norm_num at him

private lemma norm_sub_complexTau_eq {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂)
    (hH : SatisfiesHausdorffCondition B₁) (p : P₁) (μ₁ μ₂ : sphere (0 : ℂ) 1) :
    ‖(complexTau T hP₁ hP₂ p μ₁).1 - (complexTau T hP₁ hP₂ p μ₂).1‖ = ‖μ₁.1 - μ₂.1‖ := by
  have : Nontrivial B₂ := nontrivial_of_sphere_equiv T
  have hphi := complexPhi_indep_of_hausdorffCondition T hP₁ hP₂ hH p μ₁ μ₂
  calc ‖(complexTau T hP₁ hP₂ p μ₁).1 - (complexTau T hP₁ hP₂ p μ₂).1‖
        = hausdorffDist
            (complexFaceAt (complexPhi T hP₁ hP₂ p μ₁).1 (complexTau T hP₁ hP₂ p μ₁).1)
            (complexFaceAt (complexPhi T hP₁ hP₂ p μ₁).1 (complexTau T hP₁ hP₂ p μ₂).1) :=
          (hausdorffDist_complexFaceAt_same (hP₂.subset (complexPhi T hP₁ hP₂ p μ₁).2)
            (complexTau T hP₁ hP₂ p μ₁) (complexTau T hP₁ hP₂ p μ₂)).symm
    _ = hausdorffDist
            (complexFaceAt (complexPhi T hP₁ hP₂ p μ₁).1 (complexTau T hP₁ hP₂ p μ₁).1)
            (complexFaceAt (complexPhi T hP₁ hP₂ p μ₂).1 (complexTau T hP₁ hP₂ p μ₂).1) := by
          rw [hphi]
    _ = hausdorffDist (NormedSpace.sphereImage T (complexFaceAt p.1 μ₁.1))
            (NormedSpace.sphereImage T (complexFaceAt p.1 μ₂.1)) := by
          rw [sphereImage_complexFaceAt, sphereImage_complexFaceAt]
    _ = hausdorffDist (complexFaceAt p.1 μ₁.1) (complexFaceAt p.1 μ₂.1) :=
          hausdorffDist_sphereImage T (fun _ h ↦ (mem_complexFaceAt_iff.mp h).1)
            (fun _ h ↦ (mem_complexFaceAt_iff.mp h).1)
    _ = ‖μ₁.1 - μ₂.1‖ := hausdorffDist_complexFaceAt_same (hP₁.subset p.2) μ₁ μ₂

private lemma complexTau_ratio_re_eq {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂)
    (hH : SatisfiesHausdorffCondition B₁) (p : P₁) (lam : sphere (0 : ℂ) 1) :
    let τ₁ := complexTau T hP₁ hP₂ p ⟨1, by simp⟩
    let w := (complexTau T hP₁ hP₂ p lam).1 * starRingEnd ℂ τ₁.1
    ‖w‖ = 1 ∧ w.re = lam.1.re := by
  let τ₁ := complexTau T hP₁ hP₂ p ⟨1, by simp⟩
  let w := (complexTau T hP₁ hP₂ p lam).1 * starRingEnd ℂ τ₁.1
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_mul, Complex.norm_conj,
      mem_sphere_zero_iff_norm.mp (complexTau T hP₁ hP₂ p lam).2,
      mem_sphere_zero_iff_norm.mp τ₁.2, mul_one]
  have hw1 : ‖w - 1‖ = ‖lam.1 - 1‖ := by
    calc ‖w - 1‖ = ‖((complexTau T hP₁ hP₂ p lam).1 - τ₁.1) * starRingEnd ℂ τ₁.1‖ := by
          dsimp [w]; rw [sub_mul, mul_conj_self_of_mem_sphere]
      _ = ‖(complexTau T hP₁ hP₂ p lam).1 - τ₁.1‖ := by
          rw [norm_mul, Complex.norm_conj, mem_sphere_zero_iff_norm.mp τ₁.2, mul_one]
      _ = ‖lam.1 - (⟨1, by simp⟩ : sphere (0 : ℂ) 1).1‖ :=
          norm_sub_complexTau_eq T hP₁ hP₂ hH p lam ⟨1, by simp⟩
  have hsq : ‖w - 1‖ ^ 2 = ‖lam.1 - 1‖ ^ 2 := by rw [hw1]
  rw [sq_norm_sub_one_of_norm_eq_one hw_norm,
    sq_norm_sub_one_of_norm_eq_one (mem_sphere_zero_iff_norm.mp lam.2)] at hsq
  exact ⟨hw_norm, by linarith⟩

/-- `P_1^+ \cup P_1^- = P_1` under the Hausdorff condition (`main.tex:523`). -/
theorem complexPosReps_union_complexNegReps_eq_univ {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂)
    (hH : SatisfiesHausdorffCondition B₁) :
    complexPosReps T hP₁ hP₂ ∪ complexNegReps T hP₁ hP₂ = Set.univ := by
  ext p
  simp only [Set.mem_union, Set.mem_univ, iff_true, mem_complexPosReps_iff,
    mem_complexNegReps_iff]
  let τ₁ := complexTau T hP₁ hP₂ p ⟨1, by simp⟩
  let w := (complexTau T hP₁ hP₂ p ⟨Complex.I, by simp⟩).1 * starRingEnd ℂ τ₁.1
  obtain ⟨hw_norm, hw_re⟩ := complexTau_ratio_re_eq T hP₁ hP₂ hH p ⟨Complex.I, by simp⟩
  have hsq := re_sq_add_im_sq_of_norm_eq_one hw_norm
  have hre0 : w.re = 0 := hw_re.trans Complex.I_re
  rw [hre0, zero_pow two_ne_zero, zero_add] at hsq
  rcases sq_eq_one_iff.mp hsq with him | him
  · left
    have hw_eq : w = Complex.I := Complex.ext hre0 him
    calc (complexTau T hP₁ hP₂ p ⟨Complex.I, by simp⟩).1
          = w * τ₁.1 := by dsimp [w]; rw [mul_assoc, conj_mul_self_of_mem_sphere, mul_one]
      _ = Complex.I * τ₁.1 := by rw [hw_eq]
  · right
    have him' : w.im = (-Complex.I).im := by rw [Complex.neg_im, Complex.I_im]; exact him
    have hw_eq : w = -Complex.I := Complex.ext (by simpa using hre0) him'
    calc (complexTau T hP₁ hP₂ p ⟨Complex.I, by simp⟩).1
          = w * τ₁.1 := by dsimp [w]; rw [mul_assoc, conj_mul_self_of_mem_sphere, mul_one]
      _ = (-Complex.I) * τ₁.1 := by rw [hw_eq]

/-- Formula `\tau(p, \lambda) = \lambda \tau(p, 1)` for `p ∈ P_1^+` (`main.tex:526`). -/
theorem complexTau_eq_mul_of_mem_posReps {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂)
    (hH : SatisfiesHausdorffCondition B₁)
    {p : P₁} (hp : p ∈ complexPosReps T hP₁ hP₂) (lam : sphere (0 : ℂ) 1) :
    (complexTau T hP₁ hP₂ p lam).1 = lam.1 * (complexTau T hP₁ hP₂ p ⟨1, by simp⟩).1 := by
  rw [mem_complexPosReps_iff] at hp
  let τ₁ := complexTau T hP₁ hP₂ p ⟨1, by simp⟩
  let w := (complexTau T hP₁ hP₂ p lam).1 * starRingEnd ℂ τ₁.1
  obtain ⟨hw_norm, hw_re⟩ := complexTau_ratio_re_eq T hP₁ hP₂ hH p lam
  have hwI : ‖w - Complex.I‖ = ‖lam.1 - Complex.I‖ := by
    calc ‖w - Complex.I‖
          = ‖((complexTau T hP₁ hP₂ p lam).1 -
                (complexTau T hP₁ hP₂ p ⟨Complex.I, by simp⟩).1) * starRingEnd ℂ τ₁.1‖ := by
            dsimp [w]; rw [sub_mul, hp, mul_assoc]
            change ‖(complexTau T hP₁ hP₂ p lam).1 * starRingEnd ℂ τ₁.1 - Complex.I‖ =
              ‖(complexTau T hP₁ hP₂ p lam).1 * starRingEnd ℂ τ₁.1 -
                Complex.I * (τ₁.1 * starRingEnd ℂ τ₁.1)‖
            rw [mul_conj_self_of_mem_sphere, mul_one]
      _ = ‖(complexTau T hP₁ hP₂ p lam).1 - (complexTau T hP₁ hP₂ p ⟨Complex.I, by simp⟩).1‖ := by
            rw [norm_mul, Complex.norm_conj, mem_sphere_zero_iff_norm.mp τ₁.2, mul_one]
      _ = ‖lam.1 - Complex.I‖ := norm_sub_complexTau_eq T hP₁ hP₂ hH p lam ⟨Complex.I, by simp⟩
  have hsq : ‖w - Complex.I‖ ^ 2 = ‖lam.1 - Complex.I‖ ^ 2 := by rw [hwI]
  rw [sq_norm_sub_I_of_norm_eq_one hw_norm,
    sq_norm_sub_I_of_norm_eq_one (mem_sphere_zero_iff_norm.mp lam.2)] at hsq
  have hw_eq : w = lam.1 := Complex.ext hw_re (by linarith)
  calc (complexTau T hP₁ hP₂ p lam).1
        = w * τ₁.1 := by dsimp [w]; rw [mul_assoc, conj_mul_self_of_mem_sphere, mul_one]
    _ = lam.1 * τ₁.1 := by rw [hw_eq]

/-- Formula `\tau(p, \lambda) = \overline{\lambda} \tau(p, 1)` for `p ∈ P_1^-`
(`main.tex:532`). -/
theorem complexTau_eq_conj_mul_of_mem_negReps {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂)
    (hH : SatisfiesHausdorffCondition B₁)
    {p : P₁} (hp : p ∈ complexNegReps T hP₁ hP₂) (lam : sphere (0 : ℂ) 1) :
    (complexTau T hP₁ hP₂ p lam).1 =
      starRingEnd ℂ lam.1 * (complexTau T hP₁ hP₂ p ⟨1, by simp⟩).1 := by
  rw [mem_complexNegReps_iff] at hp
  let τ₁ := complexTau T hP₁ hP₂ p ⟨1, by simp⟩
  let w := (complexTau T hP₁ hP₂ p lam).1 * starRingEnd ℂ τ₁.1
  obtain ⟨hw_norm, hw_re⟩ := complexTau_ratio_re_eq T hP₁ hP₂ hH p lam
  have hwI : ‖w + Complex.I‖ = ‖lam.1 - Complex.I‖ := by
    calc ‖w + Complex.I‖
          = ‖((complexTau T hP₁ hP₂ p lam).1 -
                (complexTau T hP₁ hP₂ p ⟨Complex.I, by simp⟩).1) * starRingEnd ℂ τ₁.1‖ := by
            dsimp [w]; rw [sub_mul, hp, neg_mul]
            change ‖(complexTau T hP₁ hP₂ p lam).1 * starRingEnd ℂ τ₁.1 + Complex.I‖ =
              ‖(complexTau T hP₁ hP₂ p lam).1 * starRingEnd ℂ τ₁.1 -
                -(Complex.I * τ₁.1) * starRingEnd ℂ τ₁.1‖
            rw [neg_mul, sub_neg_eq_add, mul_assoc, mul_conj_self_of_mem_sphere, mul_one]
      _ = ‖(complexTau T hP₁ hP₂ p lam).1 - (complexTau T hP₁ hP₂ p ⟨Complex.I, by simp⟩).1‖ := by
            rw [norm_mul, Complex.norm_conj, mem_sphere_zero_iff_norm.mp τ₁.2, mul_one]
      _ = ‖lam.1 - Complex.I‖ := norm_sub_complexTau_eq T hP₁ hP₂ hH p lam ⟨Complex.I, by simp⟩
  have hsq : ‖w + Complex.I‖ ^ 2 = ‖lam.1 - Complex.I‖ ^ 2 := by rw [hwI]
  rw [sq_norm_add_I_of_norm_eq_one hw_norm,
    sq_norm_sub_I_of_norm_eq_one (mem_sphere_zero_iff_norm.mp lam.2)] at hsq
  have hw_eq : w = starRingEnd ℂ lam.1 := Complex.ext hw_re (by simpa using by linarith)
  calc (complexTau T hP₁ hP₂ p lam).1
        = w * τ₁.1 := by dsimp [w]; rw [mul_assoc, conj_mul_self_of_mem_sphere, mul_one]
    _ = starRingEnd ℂ lam.1 * τ₁.1 := by rw [hw_eq]

end OrientationLemma

section MSetTransport

/-- Complex part of `Lemma \ref{lemma}` algebraic core (`main.tex:715-738`): if
`d(a, F_{p, u}) ≤ 1 - r` and `d(a, F_{p, -u}) ≤ 1 + r` for `u ∈ \mathbb{T}`, then `p(a) = r u`. -/
theorem apply_eq_of_infDist_complexFaceAt_le {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [Nontrivial B]
    {p : StrongDual ℂ B} (hp : p ∈ complexExtremeDuals B)
    {u : sphere (0 : ℂ) 1} {r : ℝ} {a : B}
    (h₁ : infDist a (complexFaceAt p u.1) ≤ 1 - r)
    (h₂ : infDist a (complexFaceAt p (-u.1)) ≤ 1 + r) :
    p a = (r : ℂ) * u.1 := by
  have hr₁ : 0 ≤ 1 - r := infDist_nonneg.trans h₁
  have hr₂ : 0 ≤ 1 + r := infDist_nonneg.trans h₂
  have hne₁ : (complexFaceAt p u.1).Nonempty := complexFaceAt_nonempty hp u
  have hne₂ : (complexFaceAt p (-u.1)).Nonempty := complexFaceAt_nonempty hp ⟨-u.1, by simp⟩
  have hp_norm : ‖p‖ ≤ 1 := mem_closedBall_zero_iff.mp (mem_complexExtremeDuals_iff.mp hp).1.1
  have hdist_le : ∀ (μ : ℂ) (s : ℝ), (complexFaceAt p μ).Nonempty →
      infDist a (complexFaceAt p μ) ≤ s → ‖p a - μ‖ ≤ s := fun μ s hne hinf ↦ by
    refine ((le_infDist hne).mpr fun b hb ↦ ?_).trans hinf
    rw [mem_complexFaceAt_iff] at hb
    calc ‖p a - μ‖ = ‖p (a - b)‖ := by rw [map_sub, hb.2]
      _ ≤ ‖p‖ * ‖a - b‖ := p.le_opNorm _
      _ ≤ 1 * ‖a - b‖ := mul_le_mul_of_nonneg_right hp_norm (norm_nonneg _)
      _ = dist a b := by rw [one_mul, dist_eq_norm]
  let w : ℂ := p a * starRingEnd ℂ u.1
  have hw₁ : ‖w - 1‖ ≤ 1 - r := by
    calc ‖w - 1‖ = ‖(p a - u.1) * starRingEnd ℂ u.1‖ := by
          dsimp [w]; rw [sub_mul, mul_conj_self_of_mem_sphere]
      _ = ‖p a - u.1‖ := by
          rw [norm_mul, Complex.norm_conj, mem_sphere_zero_iff_norm.mp u.2, mul_one]
      _ ≤ 1 - r := hdist_le u.1 (1 - r) hne₁ h₁
  have hw₂ : ‖w + 1‖ ≤ 1 + r := by
    calc ‖w + 1‖ = ‖(p a + u.1) * starRingEnd ℂ u.1‖ := by
          dsimp [w]; rw [add_mul, mul_conj_self_of_mem_sphere]
      _ = ‖p a - (-u.1)‖ := by
          rw [norm_mul, Complex.norm_conj, mem_sphere_zero_iff_norm.mp u.2, mul_one, sub_neg_eq_add]
      _ ≤ 1 + r := hdist_le (-u.1) (1 + r) hne₂ h₂
  have hw₁_sq : (w.re - 1) ^ 2 + w.im ^ 2 ≤ (1 - r) ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hw₁ 2
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h
    linarith [sq (w.re - 1), sq w.im]
  have hw₂_sq : (w.re + 1) ^ 2 + w.im ^ 2 ≤ (1 + r) ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hw₂ 2
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at h
    linarith [sq (w.re + 1), sq w.im]
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hw₁_sq hr₂)
    (mul_le_mul_of_nonneg_left hw₂_sq hr₁)
  have hw_re : w.re = r := by nlinarith [sq_nonneg (w.re - r), sq_nonneg w.im]
  have hw_im : w.im = 0 := by nlinarith [sq_nonneg (w.re - r), sq_nonneg w.im]
  have hw_eq : w = (r : ℂ) := Complex.ext hw_re (by simp [hw_im])
  calc p a = w * u.1 := by dsimp [w]; rw [mul_assoc, conj_mul_self_of_mem_sphere, mul_one]
    _ = (r : ℂ) * u.1 := by rw [hw_eq]

/-- Complex part of `Lemma \ref{lemma}` (`main.tex:715-721`):
`M_{p, \alpha} \subseteq F_{p, \alpha}`. -/
theorem complexMSet_subset_faceAt {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {p : StrongDual ℂ B} (hp : p ∈ complexExtremeDuals B) (α : ℂ) :
    complexMSet p α ⊆ complexFaceAt p α := by
  intro a ha
  rw [mem_complexMSet_iff] at ha
  have : Nontrivial B := ⟨⟨a, 0, fun h0 ↦ by
    have hn := mem_sphere_zero_iff_norm.mp ha.1; rw [h0, norm_zero] at hn; exact zero_ne_one hn⟩⟩
  let u : sphere (0 : ℂ) 1 := ⟨complexUnitDir α, by
    rw [mem_sphere_zero_iff_norm]; exact norm_complexUnitDir α⟩
  have hpa := apply_eq_of_infDist_complexFaceAt_le hp (u := u) (r := ‖α‖) ha.2.1 ha.2.2
  have hα_eq : (‖α‖ : ℂ) * u.1 = α := by
    by_cases hα : α = 0
    · simp [hα]
    · dsimp [u]; rw [complexUnitDir_of_ne_zero hα, mul_div_cancel₀ _
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα))]
  exact mem_complexFaceAt_iff.mpr ⟨ha.1, hpa.trans hα_eq⟩

private lemma complexUnitDir_mul_sphere {α : ℂ} (hα : α ≠ 0) (τ : sphere (0 : ℂ) 1) :
    complexUnitDir (α * τ.1) = complexUnitDir α * τ.1 := by
  rw [complexUnitDir_of_ne_zero (mul_ne_zero hα (sphere_ne_zero (γ := τ))),
    complexUnitDir_of_ne_zero hα, norm_mul, mem_sphere_zero_iff_norm.mp τ.2,
    mul_one, mul_div_right_comm]

private lemma complexUnitDir_conj_mul_sphere {α : ℂ} (hα : α ≠ 0) (τ : sphere (0 : ℂ) 1) :
    complexUnitDir (starRingEnd ℂ α * τ.1) = starRingEnd ℂ (complexUnitDir α) * τ.1 := by
  have hconj : starRingEnd ℂ α ≠ 0 := star_ne_zero.mpr hα
  rw [complexUnitDir_mul_sphere hconj τ, complexUnitDir_of_ne_zero hconj,
    complexUnitDir_of_ne_zero hα, map_div₀, Complex.conj_ofReal, Complex.norm_conj]

private lemma sphereImage_complexMSet_of_faces {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {p : StrongDual ℂ B₁} {q : StrongDual ℂ B₂}
    {α β : ℂ} (hnorm : ‖β‖ = ‖α‖)
    (hpos : NormedSpace.sphereImage T (complexFaceAt p (complexUnitDir α)) =
      complexFaceAt q (complexUnitDir β))
    (hneg : NormedSpace.sphereImage T (complexFaceAt p (-complexUnitDir α)) =
      complexFaceAt q (-complexUnitDir β)) :
    NormedSpace.sphereImage T (complexMSet p α) = complexMSet q β := by
  ext b
  rw [NormedSpace.mem_sphereImage_iff, mem_complexMSet_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [mem_complexMSet_iff] at ha
    exact ⟨(T a).2,
      by rw [← hpos, infDist_sphereImage T a (fun _ h ↦ (mem_complexFaceAt_iff.mp h).1), hnorm]
         exact ha.2.1,
      by rw [← hneg, infDist_sphereImage T a (fun _ h ↦ (mem_complexFaceAt_iff.mp h).1), hnorm]
         exact ha.2.2⟩
  · rintro ⟨hb_sph, h1, h2⟩
    let a : sphere (0 : B₁) 1 := T.symm ⟨b, hb_sph⟩
    have hTa : (T a).1 = b := congrArg Subtype.val (T.apply_symm_apply ⟨b, hb_sph⟩)
    refine ⟨a, mem_complexMSet_iff.mpr ⟨a.2, ?_, ?_⟩, hTa⟩
    · rw [← infDist_sphereImage T a (fun _ h ↦ (mem_complexFaceAt_iff.mp h).1), hpos,
        hTa, ← hnorm]; exact h1
    · rw [← infDist_sphereImage T a (fun _ h ↦ (mem_complexFaceAt_iff.mp h).1), hneg,
        hTa, ← hnorm]; exact h2

/-- Complex part of `Lemma \ref{mpalpha}` for `p ∈ P_1^+` and `\alpha \ne 0` (`main.tex:646-655`,
`693-705`): `T(M_{p, \alpha}) = M_{\phi(p), \alpha \tau(p, 1)}`. -/
theorem sphereImage_complexMSet_of_mem_posReps {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂)
    (hH : SatisfiesHausdorffCondition B₁)
    {p : P₁} (hp : p ∈ complexPosReps T hP₁ hP₂) {α : ℂ} (hα : α ≠ 0) :
    NormedSpace.sphereImage T (complexMSet p.1 α) =
      complexMSet (complexPhi T hP₁ hP₂ p ⟨1, by simp⟩).1
        (α * (complexTau T hP₁ hP₂ p ⟨1, by simp⟩).1) := by
  let τ₁ := complexTau T hP₁ hP₂ p ⟨1, by simp⟩
  let θ : sphere (0 : ℂ) 1 := ⟨complexUnitDir α, by
    rw [mem_sphere_zero_iff_norm]; exact norm_complexUnitDir α⟩
  let θn : sphere (0 : ℂ) 1 := ⟨-complexUnitDir α, by
    rw [mem_sphere_zero_iff_norm, norm_neg]; exact norm_complexUnitDir α⟩
  refine sphereImage_complexMSet_of_faces T
    (by rw [norm_mul, mem_sphere_zero_iff_norm.mp τ₁.2, mul_one]) ?_ ?_
  · change NormedSpace.sphereImage T (complexFaceAt p.1 θ.1) = _
    rw [sphereImage_complexFaceAt T hP₁ hP₂ p θ,
      complexPhi_indep_of_hausdorffCondition T hP₁ hP₂ hH p θ ⟨1, by simp⟩,
      complexTau_eq_mul_of_mem_posReps T hP₁ hP₂ hH hp θ, complexUnitDir_mul_sphere hα τ₁]
  · change NormedSpace.sphereImage T (complexFaceAt p.1 θn.1) = _
    rw [sphereImage_complexFaceAt T hP₁ hP₂ p θn,
      complexPhi_indep_of_hausdorffCondition T hP₁ hP₂ hH p θn ⟨1, by simp⟩,
      complexTau_eq_mul_of_mem_posReps T hP₁ hP₂ hH hp θn, complexUnitDir_mul_sphere hα τ₁]
    simp only [θn, neg_mul]; rfl

/-- Complex part of `Lemma \ref{mpalpha}` for `p ∈ P_1^-` and `\alpha \ne 0` (`main.tex:646-655`,
`705`): `T(M_{p, \alpha}) = M_{\phi(p), \overline{\alpha} \tau(p, 1)}`. -/
theorem sphereImage_complexMSet_of_mem_negReps {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂)
    (hH : SatisfiesHausdorffCondition B₁)
    {p : P₁} (hp : p ∈ complexNegReps T hP₁ hP₂) {α : ℂ} (hα : α ≠ 0) :
    NormedSpace.sphereImage T (complexMSet p.1 α) =
      complexMSet (complexPhi T hP₁ hP₂ p ⟨1, by simp⟩).1
        (starRingEnd ℂ α * (complexTau T hP₁ hP₂ p ⟨1, by simp⟩).1) := by
  let τ₁ := complexTau T hP₁ hP₂ p ⟨1, by simp⟩
  let θ : sphere (0 : ℂ) 1 := ⟨complexUnitDir α, by
    rw [mem_sphere_zero_iff_norm]; exact norm_complexUnitDir α⟩
  let θn : sphere (0 : ℂ) 1 := ⟨-complexUnitDir α, by
    rw [mem_sphere_zero_iff_norm, norm_neg]; exact norm_complexUnitDir α⟩
  refine sphereImage_complexMSet_of_faces T
    (by rw [norm_mul, Complex.norm_conj, mem_sphere_zero_iff_norm.mp τ₁.2, mul_one]) ?_ ?_
  · change NormedSpace.sphereImage T (complexFaceAt p.1 θ.1) = _
    rw [sphereImage_complexFaceAt T hP₁ hP₂ p θ,
      complexPhi_indep_of_hausdorffCondition T hP₁ hP₂ hH p θ ⟨1, by simp⟩,
      complexTau_eq_conj_mul_of_mem_negReps T hP₁ hP₂ hH hp θ,
      complexUnitDir_conj_mul_sphere hα τ₁]
  · change NormedSpace.sphereImage T (complexFaceAt p.1 θn.1) = _
    rw [sphereImage_complexFaceAt T hP₁ hP₂ p θn,
      complexPhi_indep_of_hausdorffCondition T hP₁ hP₂ hH p θn ⟨1, by simp⟩,
      complexTau_eq_conj_mul_of_mem_negReps T hP₁ hP₂ hH hp θn,
      complexUnitDir_conj_mul_sphere hα τ₁]
    simp only [θn, map_neg, neg_mul]; rfl

/-- At `\alpha = 0`, any `a ∈ M_{p, 0}` satisfies `\phi(p, 1)(T(a)) = 0` (avoiding the false
unrotated `T(M_{p, 0}) = M_{\phi(p), 0}` claim when `\tau(p, 1) \notin \{\pm 1\}`). -/
theorem complexPhi_apply_of_mem_complexMSet_zero {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℂ B₁)} {P₂ : Set (StrongDual ℂ B₂)}
    (hP₁ : IsComplexRepSet P₁) (hP₂ : IsComplexRepSet P₂)
    (p : P₁) {a : sphere (0 : B₁) 1} (ha : a.1 ∈ complexMSet p.1 0) :
    (complexPhi T hP₁ hP₂ p ⟨1, by simp⟩).1 (T a).1 = 0 := by
  have : Nontrivial B₂ := nontrivial_of_sphere_equiv T
  rw [mem_complexMSet_iff, complexUnitDir_zero, norm_zero, sub_zero, add_zero] at ha
  let φp := complexPhi T hP₁ hP₂ p ⟨1, by simp⟩
  let τ₁ := complexTau T hP₁ hP₂ p ⟨1, by simp⟩
  have h1 : infDist (T a).1 (complexFaceAt φp.1 τ₁.1) ≤ 1 - 0 := by
    rw [sub_zero, ← sphereImage_complexFaceAt T hP₁ hP₂ p ⟨1, by simp⟩,
      infDist_sphereImage T a (fun _ h ↦ (mem_complexFaceAt_iff.mp h).1)]; exact ha.2.1
  have h2 : infDist (T a).1 (complexFaceAt φp.1 (-τ₁.1)) ≤ 1 + 0 := by
    have hface_neg : NormedSpace.sphereImage T (complexFaceAt p.1 (-1 : ℂ)) =
        complexFaceAt φp.1 (-τ₁.1) := by
      change NormedSpace.sphereImage T
        (complexFaceAt p.1 (⟨-1, by simp⟩ : sphere (0 : ℂ) 1).1) = _
      rw [sphereImage_complexFaceAt T hP₁ hP₂ p ⟨-1, by simp⟩,
        complexPhi_neg T hP₁ hP₂ p ⟨1, by simp⟩, complexTau_neg T hP₁ hP₂ p ⟨1, by simp⟩]
    rw [add_zero, ← hface_neg,
      infDist_sphereImage T a (fun _ h ↦ (mem_complexFaceAt_iff.mp h).1)]; exact ha.2.2
  simpa using apply_eq_of_infDist_complexFaceAt_le (hP₂.subset φp.2) h1 h2

end MSetTransport

section ComplexMazurUlamCriterion

private lemma hasComplexMazurUlamProperty_of_subsingleton.{u, v}
    (B₁ : Type u) [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] (hsub : Subsingleton B₁) :
    HasComplexMazurUlamProperty.{u, v} B₁ := by
  rw [hasComplexMazurUlamProperty_iff]
  intro Y _ _ Δ
  have hsubY : Subsingleton Y := by
    by_contra hnt
    rw [not_subsingleton_iff_nontrivial] at hnt
    obtain ⟨y, hy⟩ := exists_norm_eq (E := Y) zero_le_one
    have hx := mem_sphere_zero_iff_norm.mp
      (Δ.symm ⟨y, by simpa [mem_sphere_zero_iff_norm] using hy⟩).2
    rw [Subsingleton.elim (Δ.symm _).1 0, norm_zero] at hx; exact zero_ne_one hx
  let f : B₁ →ₗᵢ[ℝ] Y :=
    { toFun := fun _ ↦ 0, map_add' := fun _ _ ↦ (add_zero (0 : Y)).symm,
      map_smul' := fun _ _ ↦ (smul_zero _).symm,
      norm_map' := fun x ↦ by
        rw [Subsingleton.elim x 0]; change ‖(0 : Y)‖ = ‖(0 : B₁)‖; simp [norm_zero] }
  exact ⟨LinearIsometryEquiv.ofSurjective f fun _ ↦ ⟨0, Subsingleton.elim _ _⟩,
    fun _ ↦ Subsingleton.elim _ _⟩

/-- `Proposition \ref{prop15}` (`main.tex:744-758`): a complex normed space `B₁` satisfying the
Hausdorff distance condition and `M_{p, \alpha} = F_{p, \alpha}` for all `p ∈ P₁` and `|\alpha| < 1`
has the complex Mazur–Ulam property. -/
theorem hasComplexMazurUlamProperty_of_hausdorff_and_mSet.{u, v}
    {B₁ : Type u} [NormedAddCommGroup B₁] [NormedSpace ℂ B₁]
    {P₁ : Set (StrongDual ℂ B₁)} (hP₁ : IsComplexRepSet P₁)
    (hH : SatisfiesHausdorffCondition B₁)
    (hM : ∀ p ∈ P₁, ∀ α : ℂ, ‖α‖ < 1 → complexMSet p α = complexFaceAt p α) :
    HasComplexMazurUlamProperty.{u, v} B₁ := by
  by_cases hnt : Nontrivial B₁
  · rw [hasComplexMazurUlamProperty_iff]
    intro Y _ _ Δ
    have : Nontrivial Y := nontrivial_of_sphere_equiv Δ
    obtain ⟨P₂, hP₂⟩ := exists_isComplexRepSet Y
    let φ : P₁ → P₂ := fun p ↦ complexPhi Δ hP₁ hP₂ p ⟨1, by simp⟩
    let τ₁ : P₁ → sphere (0 : ℂ) 1 := fun p ↦ complexTau Δ hP₁ hP₂ p ⟨1, by simp⟩
    have hphi_sphere : ∀ (p : P₁) (a : sphere (0 : B₁) 1),
        (p ∈ complexPosReps Δ hP₁ hP₂ → (φ p).1 (Δ a).1 = (τ₁ p).1 * p.1 a.1) ∧
        (p ∈ complexNegReps Δ hP₁ hP₂ →
          (φ p).1 (Δ a).1 = (τ₁ p).1 * starRingEnd ℂ (p.1 a.1)) := fun p a ↦ by
      set α : ℂ := p.1 a.1
      have hα_le : ‖α‖ ≤ 1 := by
        have hp_norm : ‖p.1‖ ≤ 1 :=
          mem_closedBall_zero_iff.mp (mem_complexExtremeDuals_iff.mp (hP₁.subset p.2)).1.1
        calc ‖p.1 a.1‖ ≤ ‖p.1‖ * ‖a.1‖ := p.1.le_opNorm a.1
          _ ≤ 1 * 1 := mul_le_mul hp_norm (mem_sphere_zero_iff_norm.mp a.2).le
              (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      rcases eq_or_lt_of_le hα_le with hα_eq1 | hα_lt1
      · have hα_sph : α ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hα_eq1
        have happ := complexPhi_apply_isometry Δ hP₁ hP₂ p ⟨α, hα_sph⟩
          (mem_complexFaceAt_iff.mpr ⟨a.2, rfl⟩)
        rw [complexPhi_indep_of_hausdorffCondition Δ hP₁ hP₂ hH p ⟨α, hα_sph⟩ ⟨1, by simp⟩]
          at happ
        refine ⟨fun hpPos ↦ ?_, fun hpNeg ↦ ?_⟩
        · rw [complexTau_eq_mul_of_mem_posReps Δ hP₁ hP₂ hH hpPos ⟨α, hα_sph⟩] at happ
          exact happ.trans (mul_comm _ _)
        · rw [complexTau_eq_conj_mul_of_mem_negReps Δ hP₁ hP₂ hH hpNeg ⟨α, hα_sph⟩] at happ
          exact happ.trans (mul_comm _ _)
      · have ha_mset : a.1 ∈ complexMSet p.1 α := by
          rw [hM p.1 p.2 α hα_lt1]; exact mem_complexFaceAt_iff.mpr ⟨a.2, rfl⟩
        by_cases hα0 : α = 0
        · rw [hα0] at ha_mset ⊢
          have h0 : (φ p).1 (Δ a).1 = 0 :=
            complexPhi_apply_of_mem_complexMSet_zero Δ hP₁ hP₂ p ha_mset
          exact ⟨fun _ ↦ by simp [h0], fun _ ↦ by simp [h0]⟩
        · refine ⟨fun hpPos ↦ ?_, fun hpNeg ↦ ?_⟩
          · have hTa : (Δ a).1 ∈ NormedSpace.sphereImage Δ (complexMSet p.1 α) :=
              (NormedSpace.mem_sphereImage_iff).mpr ⟨a, ha_mset, rfl⟩
            rw [sphereImage_complexMSet_of_mem_posReps Δ hP₁ hP₂ hH hpPos hα0] at hTa
            exact ((mem_complexFaceAt_iff.mp (complexMSet_subset_faceAt (hP₂.subset (φ p).2)
              (α * (τ₁ p).1) hTa)).2).trans (mul_comm _ _)
          · have hTa : (Δ a).1 ∈ NormedSpace.sphereImage Δ (complexMSet p.1 α) :=
              (NormedSpace.mem_sphereImage_iff).mpr ⟨a, ha_mset, rfl⟩
            rw [sphereImage_complexMSet_of_mem_negReps Δ hP₁ hP₂ hH hpNeg hα0] at hTa
            exact ((mem_complexFaceAt_iff.mp (complexMSet_subset_faceAt (hP₂.subset (φ p).2)
              (starRingEnd ℂ α * (τ₁ p).1) hTa)).2).trans (mul_comm _ _)
    let Δtilde := homogeneousExtension Δ
    have hphi_hom : ∀ (p : P₁) (c : B₁),
        (p ∈ complexPosReps Δ hP₁ hP₂ → (φ p).1 (Δtilde c) = (τ₁ p).1 * p.1 c) ∧
        (p ∈ complexNegReps Δ hP₁ hP₂ →
          (φ p).1 (Δtilde c) = (τ₁ p).1 * starRingEnd ℂ (p.1 c)) := fun p c ↦ by
      by_cases hc : c = 0
      · subst hc; simp [Δtilde]
      · have hnorm : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
        let u : sphere (0 : B₁) 1 := ⟨‖c‖⁻¹ • c, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ hnorm⟩
        have hΔc : Δtilde c = ‖c‖ • (Δ u).1 := homogeneousExtension_of_ne_zero Δ hc
        have hc_eq : c = ‖c‖ • u.1 := (smul_inv_smul₀ hnorm c).symm
        obtain ⟨hpos, hneg⟩ := hphi_sphere p u
        refine ⟨fun hpPos ↦ ?_, fun hpNeg ↦ ?_⟩
        · rw [hΔc, (φ p).1.map_smul_of_tower, hpos hpPos, Complex.real_smul]
          conv_rhs => rw [hc_eq, p.1.map_smul_of_tower, Complex.real_smul]
          ring
        · rw [hΔc, (φ p).1.map_smul_of_tower, hneg hpNeg, Complex.real_smul]
          conv_rhs =>
            rw [hc_eq, p.1.map_smul_of_tower, Complex.real_smul, map_mul, Complex.conj_ofReal]
          ring
    have hphi_surj : ∀ q : P₂, ∃ p : P₁, φ p = q := fun q ↦ by
      obtain ⟨⟨p, lam⟩, hp_eq⟩ := (complexPsi_bijective Δ hP₁ hP₂).surjective (q, ⟨1, by simp⟩)
      refine ⟨p, ?_⟩
      have h1 : complexPhi Δ hP₁ hP₂ p lam = q := by
        rw [complexPhi_def]; exact congrArg Prod.fst hp_eq
      rwa [complexPhi_indep_of_hausdorffCondition Δ hP₁ hP₂ hH p lam ⟨1, by simp⟩] at h1
    have hunion : ∀ p : P₁, p ∈ complexPosReps Δ hP₁ hP₂ ∨ p ∈ complexNegReps Δ hP₁ hP₂ :=
      fun p ↦ by rw [← Set.mem_union, complexPosReps_union_complexNegReps_eq_univ Δ hP₁ hP₂ hH]
                 exact mem_univ p
    have hadd : ∀ a b : B₁, Δtilde (a + b) = Δtilde a + Δtilde b := fun a b ↦ by
      refine eq_of_forall_complexRepSet_eq hP₂ fun q hq ↦ ?_
      obtain ⟨p, hpq⟩ := hphi_surj ⟨q, hq⟩
      rw [show q = (φ p).1 from congrArg Subtype.val hpq.symm, map_add]
      rcases hunion p with hpPos | hpNeg
      · rw [(hphi_hom p (a + b)).1 hpPos, (hphi_hom p a).1 hpPos, (hphi_hom p b).1 hpPos,
          map_add, mul_add]
      · rw [(hphi_hom p (a + b)).2 hpNeg, (hphi_hom p a).2 hpNeg, (hphi_hom p b).2 hpNeg,
          map_add, map_add, mul_add]
    have hsmul : ∀ (r : ℝ) (a : B₁), Δtilde (r • a) = r • Δtilde a := fun r a ↦ by
      refine eq_of_forall_complexRepSet_eq hP₂ fun q hq ↦ ?_
      obtain ⟨p, hpq⟩ := hphi_surj ⟨q, hq⟩
      rw [show q = (φ p).1 from congrArg Subtype.val hpq.symm,
        (φ p).1.map_smul_of_tower, Complex.real_smul]
      rcases hunion p with hpPos | hpNeg
      · rw [(hphi_hom p (r • a)).1 hpPos, (hphi_hom p a).1 hpPos, p.1.map_smul_of_tower,
          Complex.real_smul]; ring
      · rw [(hphi_hom p (r • a)).2 hpNeg, (hphi_hom p a).2 hpNeg, p.1.map_smul_of_tower,
          Complex.real_smul, map_mul, Complex.conj_ofReal]; ring
    let f : B₁ →ₗᵢ[ℝ] Y :=
      { toFun := Δtilde, map_add' := hadd, map_smul' := hsmul,
        norm_map' := norm_homogeneousExtension Δ }
    exact ⟨LinearIsometryEquiv.ofSurjective f (homogeneousExtension_bijective Δ).surjective,
      homogeneousExtension_coe_sphere Δ⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact hasComplexMazurUlamProperty_of_subsingleton B₁ hnt

/-- `Theorem \ref{main}` (`main.tex:864-866`): every uniform algebra satisfies the complex
Mazur–Ulam property. -/
theorem uniformAlgebra_hasComplexMazurUlamProperty.{u, v}
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) :
    HasComplexMazurUlamProperty.{u, v} A := by
  by_cases hnt : Nontrivial A
  · refine hasComplexMazurUlamProperty_of_hausdorff_and_mSet
      (uniformAlgebra_isComplexRepSet A hA)
      (uniformAlgebra_satisfiesHausdorffCondition A hA) ?_
    rintro _ ⟨x, hx, rfl⟩ α hα
    exact uniformAlgebra_complexMSet_eq A hA hx (mem_closedBall_zero_iff.mpr hα.le)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact hasComplexMazurUlamProperty_of_subsingleton A hnt

/-- Unconditional non-vacuity witness for `Proposition \ref{prop15}`: `C(Bool, ℂ)` as a
uniform `BanachFunctionAlgebra Bool` is nontrivial with two distinct Choquet boundary evaluations,
satisfies all hypotheses of `hasComplexMazurUlamProperty_of_hausdorff_and_mSet`, and satisfies
`HasComplexMazurUlamProperty`. -/
theorem prop15_nonvacuity_witness.{v} :
    ∃ (A : BanachFunctionAlgebra Bool) (P : Set (StrongDual ℂ A)),
      Nontrivial A ∧ A.IsUniformAlgebra ∧ IsComplexRepSet P ∧
        SatisfiesHausdorffCondition A ∧
        (∀ p ∈ P, ∀ α : ℂ, ‖α‖ < 1 → complexMSet p α = complexFaceAt p α) ∧
        HasComplexMazurUlamProperty.{0, v} A ∧
        ∃ p₁ ∈ P, ∃ p₂ ∈ P, p₁ ≠ p₂ := by
  let A : BanachFunctionAlgebra Bool :=
    { carrier := ⊤
      separatesPoints := fun x y hxy ↦ by
        let f : C(Bool, ℂ) := ⟨fun b ↦ if b then 1 else 0, continuous_of_discreteTopology⟩
        refine ⟨f, trivial, ?_⟩; cases x <;> cases y <;> simp_all [f]
      normedCommRing := inferInstance, normedAlgebra := inferInstance,
      completeSpace := isClosed_univ.completeSpace_coe }
  have hA : A.IsUniformAlgebra := fun _ ↦ rfl
  have hnt : Nontrivial A := ⟨⟨1, 0, fun h ↦ by
    have hval := congrArg (fun g : A ↦ A.toContinuousMap g true) h
    change (1 : ℂ) = 0 at hval; exact one_ne_zero hval⟩⟩
  let P : Set (StrongDual ℂ A) := evalDualA A hA '' A.choquetBoundary
  have hP : IsComplexRepSet P := uniformAlgebra_isComplexRepSet A hA
  have hH : SatisfiesHausdorffCondition A := uniformAlgebra_satisfiesHausdorffCondition A hA
  have hM : ∀ p ∈ P, ∀ α : ℂ, ‖α‖ < 1 → complexMSet p α = complexFaceAt p α := by
    rintro _ ⟨x, hx, rfl⟩ α hα
    exact uniformAlgebra_complexMSet_eq A hA hx (mem_closedBall_zero_iff.mpr hα.le)
  have hchoq : ∀ b : Bool, b ∈ A.choquetBoundary := fun b ↦ by
    refine A.strongBoundary_subset_choquetBoundary ?_
    intro U _ ε hε
    let fC : C(Bool, ℂ) := ⟨fun x ↦ if x = b then 1 else 0, continuous_of_discreteTopology⟩
    let f : A := ⟨⟨fC, trivial⟩⟩
    refine ⟨f, by simp [f, fC], le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ by
      dsimp [f, fC]; split_ifs <;> norm_num) ?_, fun x hxU ↦ ?_⟩
    · calc (1 : ℝ) = ‖A.toContinuousMap f b‖ := by simp [f, fC]
        _ ≤ ‖A.toContinuousMap f‖ := ContinuousMap.norm_coe_le_norm _ b
    · have hxb : x ≠ b := fun h ↦ hxU (h ▸ mem_of_mem_nhds (by assumption))
      simp [f, fC, hxb, hε.le]
  exact ⟨A, P, hnt, hA, hP, hH, hM,
    hasComplexMazurUlamProperty_of_hausdorff_and_mSet hP hH hM,
    evalDualA A hA true, ⟨true, hchoq true, rfl⟩,
    evalDualA A hA false, ⟨false, hchoq false, rfl⟩,
    fun h ↦ Bool.noConfusion (evalDualA_injective A hA h)⟩

end ComplexMazurUlamCriterion

end Papers.arxiv_2107_01515
