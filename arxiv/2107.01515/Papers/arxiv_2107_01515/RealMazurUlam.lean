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

public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2107_01515.Defs
public import Papers.arxiv_2107_01515.RealExamples
public import Papers.arxiv_2107_01515.RealSpaces
public import Papers.arxiv_2107_01515.SphericalFaces

import PaperLib.Topology.ContinuousMap.ExtremePoints

/-!
# The Real Mazur–Ulam Property for Function Spaces

This module formalizes the real-space portion of Section 4 (`Lemma \ref{mpalpha}`,
`Lemma \ref{lemma}`) and Section 5 (`Proposition \ref{prop2.2}`, `Example \ref{er}` MUP,
`Corollary \ref{cor2.3}`, `Example \ref{examp2.4}`, and `Example \ref{examp2.5}`) of Osamu
Hatori's *The Mazur–Ulam property for uniform algebras* (`arXiv:2107.01515`, `main.tex:641-738`,
`874-1088`).

## Main declarations

* `Papers.arxiv_2107_01515.sphereImage_realMSet`: transport of `M_{p, \alpha}` under a
  surjective sphere isometry (`Lemma \ref{mpalpha}`, real case, `main.tex:641-646`, `669-692`).
* `Papers.arxiv_2107_01515.realMSet_subset_faceAt`: inclusion `M_{p, \alpha} ⊆ F_{p, \alpha}`
  (`Lemma \ref{lemma}`, real case, `main.tex:715-721`).
* `Papers.arxiv_2107_01515.exists_linearIsometryEquiv_homogeneousExtension_of_realMSet_eq`,
  `Papers.arxiv_2107_01515.hasMazurUlamProperty_of_realMSet_eq`: real Mazur–Ulam criterion
  (`Proposition \ref{prop2.2}`, `main.tex:890-900`).
* `Papers.arxiv_2107_01515.subspace_hasMazurUlamProperty_of_choquetConditionR`,
  `Papers.arxiv_2107_01515.subspace_hasMazurUlamProperty_of_conditionR`,
  `Papers.arxiv_2107_01515.zeroAtInfty_hasMazurUlamProperty`,
  `Papers.arxiv_2107_01515.continuousMap_compact_hasMazurUlamProperty`,
  `Papers.arxiv_2107_01515.hatoriExampleSubspace_hasMazurUlamProperty`,
  `Papers.arxiv_2107_01515.c0_hasMazurUlamProperty`,
  `Papers.arxiv_2107_01515.ellInfty_hasMazurUlamProperty`,
  `Papers.arxiv_2107_01515.lpInfty_real_hasMazurUlamProperty`: the Mazur–Ulam property for
  subspaces satisfying Choquet-restricted or literal condition `(r)`, `C_0(Y, \mathbb{R})`,
  `C(X, \mathbb{R})`, `Example \ref{er}`, `c_0(\Gamma, \mathbb{R})`,
  `\ell^\infty(\Gamma, \mathbb{R})`, and `L^\infty(\Omega, \Sigma, \mu, \mathbb{R})`
  (`Corollary \ref{cor2.3}`, `Example \ref{examp2.4}`, `Example \ref{examp2.5}`,
  `main.tex:953-1088`).
* `Papers.arxiv_2107_01515.prop2_2_and_cor2_3_nonvacuity_witness`: unconditional non-vacuity
  witness on `C_0(\mathrm{Bool}, \mathbb{R})`.

## Source correspondence

* Section 4 (`main.tex:641-646`, `669-692`, `715-721`): `sphereImage_realMSet`,
  `realMSet_subset_faceAt`.
* Section 5 (`main.tex:890-900`, `953-1088`):
  `exists_linearIsometryEquiv_homogeneousExtension_of_realMSet_eq`,
  `hasMazurUlamProperty_of_realMSet_eq`,
  `subspace_hasMazurUlamProperty_of_choquetConditionR`,
  `subspace_hasMazurUlamProperty_of_conditionR`, `zeroAtInfty_hasMazurUlamProperty`,
  `continuousMap_compact_hasMazurUlamProperty`, `hatoriExampleSubspace_hasMazurUlamProperty`,
  `c0_hasMazurUlamProperty`, `ellInfty_hasMazurUlamProperty`,
  `lpInfty_real_hasMazurUlamProperty`.
-/

public section

open Set Metric
open scoped ZeroAtInfty ENNReal

namespace Papers.arxiv_2107_01515

section Helpers

private lemma realUnitDir_cases_aux (α : ℝ) :
    (realUnitDir α = 1 ∨ realUnitDir α = -1) ∧ α = ‖α‖ * realUnitDir α := by
  by_cases hα : α = 0
  · subst hα
    simp
  · rw [realUnitDir_of_ne_zero hα, Real.norm_eq_abs]
    have hmul : α = |α| * (α / |α|) := (mul_div_cancel₀ _ (abs_ne_zero.mpr hα)).symm
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · have hdiv : α / |α| = -1 := by
        rw [abs_of_neg hneg, div_neg_eq_neg_div, div_self hneg.ne]
      exact ⟨Or.inr hdiv, hmul⟩
    · have hdiv : α / |α| = 1 := by
        rw [abs_of_pos hpos, div_self hpos.ne']
      exact ⟨Or.inl hdiv, hmul⟩

private lemma real_sphere_eq_one_or_neg_one {γ : ℝ} (hγ : γ ∈ sphere (0 : ℝ) 1) :
    γ = 1 ∨ γ = -1 := by
  have h1 : |γ| = 1 := by
    rw [← Real.norm_eq_abs]
    exact mem_sphere_zero_iff_norm.mp hγ
  exact (abs_eq zero_le_one).mp h1

private lemma realUnitDir_mul_of_mem_sphere {α τ : ℝ} (hα : α ≠ 0)
    (hτ : τ ∈ sphere (0 : ℝ) 1) :
    realUnitDir (α * τ) = realUnitDir α * τ := by
  have hτ_norm : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp hτ
  have hτ_ne : τ ≠ 0 := norm_ne_zero_iff.mp (hτ_norm.symm ▸ one_ne_zero)
  rw [realUnitDir_of_ne_zero (mul_ne_zero hα hτ_ne), realUnitDir_of_ne_zero hα,
    norm_mul, hτ_norm, mul_one, mul_div_right_comm]

private lemma hasMazurUlamProperty_of_subsingleton.{u, v} {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E] :
    NormedSpace.HasMazurUlamProperty.{u, v} E := by
  rw [NormedSpace.hasMazurUlamProperty_iff]
  intro Y _ _ Δ
  have hsubY : Subsingleton Y := by
    by_contra hntY
    rw [not_subsingleton_iff_nontrivial] at hntY
    have hntE : Nontrivial E := nontrivial_of_sphere_equiv Δ.symm
    exact false_of_nontrivial_of_subsingleton E
  refine ⟨{
    toFun := fun _ ↦ 0
    invFun := fun _ ↦ 0
    left_inv := fun _ ↦ Subsingleton.elim _ _
    right_inv := fun _ ↦ Subsingleton.elim _ _
    map_add' := fun _ _ ↦ Subsingleton.elim _ _
    map_smul' := fun _ _ ↦ Subsingleton.elim _ _
    norm_map' := fun x ↦ by
      change ‖(0 : Y)‖ = ‖x‖
      rw [Subsingleton.elim x 0, norm_zero, norm_zero] },
    fun _ ↦ Subsingleton.elim _ _⟩

private noncomputable def topSubmoduleLinearIsometryEquiv (E : Type*)
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    (⊤ : Submodule ℝ E) ≃ₗᵢ[ℝ] E where
  toFun x := x.1
  invFun x := ⟨x, Submodule.mem_top⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

end Helpers

section Section4Real

/-- Real part of `Lemma \ref{mpalpha}` (`main.tex:641-646`, `669-692`): every surjective sphere
isometry `T : S(B₁) ≃ᵢ S(B₂)` maps `M_{p, \alpha}` onto `M_{\phi(p), \alpha \tau(p, 1)}` for all
`p \in P₁` and `\alpha \in \mathbb{R}` (including `\alpha = 0` and `|\alpha| \le 1`). -/
theorem sphereImage_realMSet {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [Nontrivial B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1)
    {P₁ : Set (StrongDual ℝ B₁)} {P₂ : Set (StrongDual ℝ B₂)}
    (hP₁ : IsRealRepSet P₁) (hP₂ : IsRealRepSet P₂)
    (p : P₁) (α : ℝ) :
    NormedSpace.sphereImage T (realMSet p.1 α) =
      realMSet (realPhi T hP₁ hP₂ p ⟨1, by simp⟩).1
        (α * (realTau T hP₁ hP₂ p ⟨1, by simp⟩).1) := by
  set q : P₂ := realPhi T hP₁ hP₂ p ⟨1, by simp⟩
  set τ : sphere (0 : ℝ) 1 := realTau T hP₁ hP₂ p ⟨1, by simp⟩
  have hτ_norm : ‖τ.1‖ = 1 := mem_sphere_zero_iff_norm.mp τ.2
  have hnorm_prod : ‖α * τ.1‖ = ‖α‖ := by rw [norm_mul, hτ_norm, mul_one]
  set u : ℝ := realUnitDir α
  let u_sph : sphere (0 : ℝ) 1 := ⟨u, mem_sphere_zero_iff_norm.mpr (norm_realUnitDir α)⟩
  let nu_sph : sphere (0 : ℝ) 1 := ⟨-u, by
    rw [mem_sphere_zero_iff_norm, norm_neg]
    exact norm_realUnitDir α⟩
  have himg_pos : NormedSpace.sphereImage T (realFaceAt p.1 u) = realFaceAt q.1 (u * τ.1) := by
    have h := sphereImage_realFaceAt T hP₁ hP₂ p u_sph
    rwa [realPhi_indep T hP₁ hP₂ p u_sph, realTau_eq_mul_one T hP₁ hP₂ p u_sph] at h
  have himg_neg :
      NormedSpace.sphereImage T (realFaceAt p.1 (-u)) = realFaceAt q.1 (-(u * τ.1)) := by
    have h := sphereImage_realFaceAt T hP₁ hP₂ p nu_sph
    rw [realPhi_indep T hP₁ hP₂ p nu_sph, realTau_eq_mul_one T hP₁ hP₂ p nu_sph] at h
    simpa [nu_sph, neg_mul] using h
  ext y
  rw [NormedSpace.mem_sphereImage_iff, mem_realMSet_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_realMSet_iff] at hx
    have hd1 : infDist (T x).1 (realFaceAt q.1 (u * τ.1)) ≤ 1 - ‖α‖ := by
      rw [← himg_pos, infDist_sphereImage T x fun _ h ↦ (mem_realFaceAt_iff.mp h).1]
      exact hx.2.1
    have hd2 : infDist (T x).1 (realFaceAt q.1 (-(u * τ.1))) ≤ 1 + ‖α‖ := by
      rw [← himg_neg, infDist_sphereImage T x fun _ h ↦ (mem_realFaceAt_iff.mp h).1]
      exact hx.2.2
    refine ⟨(T x).2, ?_⟩
    rw [hnorm_prod]
    by_cases hα : α = 0
    · subst hα
      have hu1 : u = 1 := by simp [u]
      simp only [zero_mul, realUnitDir_zero, norm_zero, sub_zero, add_zero]
      rw [hu1] at hd1 hd2
      rcases real_sphere_eq_one_or_neg_one τ.2 with hτ1 | hτ1
      · simp only [hτ1, mul_one, norm_zero, sub_zero, add_zero] at hd1 hd2
        exact ⟨hd1, hd2⟩
      · simp only [hτ1, mul_neg_one, neg_neg, norm_zero, sub_zero, add_zero] at hd1 hd2
        exact ⟨hd2, hd1⟩
    · have hdir : realUnitDir (α * τ.1) = u * τ.1 :=
        realUnitDir_mul_of_mem_sphere hα τ.2
      rw [hdir]
      exact ⟨hd1, hd2⟩
  · rintro ⟨hy_sph, hy1, hy2⟩
    refine ⟨T.symm ⟨y, hy_sph⟩, ?_, by simp⟩
    rw [mem_realMSet_iff]
    refine ⟨(T.symm ⟨y, hy_sph⟩).2, ?_⟩
    have hd1 : infDist (T.symm ⟨y, hy_sph⟩).1 (realFaceAt p.1 u) =
        infDist y (realFaceAt q.1 (u * τ.1)) := by
      have h := infDist_sphereImage T (T.symm ⟨y, hy_sph⟩) (C := realFaceAt p.1 u)
        (fun _ h ↦ (mem_realFaceAt_iff.mp h).1)
      simpa [himg_pos] using h.symm
    have hd2 : infDist (T.symm ⟨y, hy_sph⟩).1 (realFaceAt p.1 (-u)) =
        infDist y (realFaceAt q.1 (-(u * τ.1))) := by
      have h := infDist_sphereImage T (T.symm ⟨y, hy_sph⟩) (C := realFaceAt p.1 (-u))
        (fun _ h ↦ (mem_realFaceAt_iff.mp h).1)
      simpa [himg_neg] using h.symm
    rw [hd1, hd2]
    rw [hnorm_prod] at hy1 hy2
    by_cases hα : α = 0
    · subst hα
      have hu1 : u = 1 := by simp [u]
      simp only [zero_mul, realUnitDir_zero, norm_zero, sub_zero, add_zero] at hy1 hy2 ⊢
      rw [hu1]
      rcases real_sphere_eq_one_or_neg_one τ.2 with hτ1 | hτ1
      · simp only [hτ1, mul_one]
        exact ⟨hy1, hy2⟩
      · simp only [hτ1, mul_neg_one, neg_neg]
        exact ⟨hy2, hy1⟩
    · have hdir : realUnitDir (α * τ.1) = u * τ.1 :=
        realUnitDir_mul_of_mem_sphere hα τ.2
      rw [hdir] at hy1 hy2
      exact ⟨hy1, hy2⟩

/-- Real part of `Lemma \ref{lemma}` (`main.tex:715-721`): for any `p \in Q` and
`\alpha \in \mathbb{R}`, `M_{p, \alpha} \subseteq F_{p, \alpha}`. -/
theorem realMSet_subset_faceAt {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {p : StrongDual ℝ B} (hp : p ∈ realExtremeDuals B) (α : ℝ) :
    realMSet p α ⊆ realFaceAt p α := by
  intro a ha
  obtain ⟨ha_sph, hd1, hd2⟩ := mem_realMSet_iff.mp ha
  refine mem_realFaceAt_iff.mpr ⟨ha_sph, ?_⟩
  have ha_norm : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp ha_sph
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (ha_norm.symm ▸ one_ne_zero)
  have _ : Nontrivial B := ⟨⟨a, 0, ha_ne⟩⟩
  obtain ⟨hp_ext, hp_max⟩ := mem_realExtremeDuals_iff.mp hp
  have hp_norm : ‖p‖ ≤ 1 := mem_closedBall_zero_iff.mp hp_ext.1
  obtain ⟨b₀, hb₀⟩ := NormedSpace.nonempty_of_mem_maximalConvexSphereSubsets hp_max
  obtain ⟨hb₀_sph, hpb₀⟩ := mem_realFaceAt_iff.mp hb₀
  have hb₀_neg : -b₀ ∈ realFaceAt p (-1) := mem_realFaceAt_iff.mpr
    ⟨by simpa [mem_sphere_zero_iff_norm] using hb₀_sph, by rw [map_neg, hpb₀]⟩
  obtain ⟨hu_cases, hα_eq⟩ := realUnitDir_cases_aux α
  set u : ℝ := realUnitDir α
  have hne_pos : (realFaceAt p u).Nonempty := by
    rcases hu_cases with hu | hu <;> rw [hu]
    · exact ⟨b₀, hb₀⟩
    · exact ⟨-b₀, hb₀_neg⟩
  have hne_neg : (realFaceAt p (-u)).Nonempty := by
    rcases hu_cases with hu | hu <;> rw [hu]
    · exact ⟨-b₀, hb₀_neg⟩
    · simpa using ⟨b₀, hb₀⟩
  have hdist_le : ∀ {μ : ℝ}, (realFaceAt p μ).Nonempty →
      |p a - μ| ≤ infDist a (realFaceAt p μ) := fun {μ} hne ↦ by
    have _ : Nonempty (realFaceAt p μ) := hne.to_subtype
    rw [Metric.infDist_eq_iInf]
    refine le_ciInf fun b ↦ ?_
    have hb_eq : p b.1 = μ := (mem_realFaceAt_iff.mp b.2).2
    calc
      |p a - μ| = |p (a - b.1)| := by rw [map_sub, hb_eq]
      _ ≤ ‖p‖ * ‖a - b.1‖ := by simpa [Real.norm_eq_abs] using p.le_opNorm (a - b.1)
      _ ≤ 1 * dist a b.1 := by
        rw [dist_eq_norm]
        exact mul_le_mul_of_nonneg_right hp_norm (norm_nonneg _)
      _ = dist a b.1 := one_mul _
  have hbd1 : |p a - u| ≤ 1 - ‖α‖ := (hdist_le hne_pos).trans hd1
  have hbd2 : |p a + u| ≤ 1 + ‖α‖ := by
    simpa [sub_neg_eq_add] using (hdist_le hne_neg).trans hd2
  have hu_abs : |u| = 1 := by rcases hu_cases with hu | hu <;> simp [u, hu]
  have hu_sq : u * u = 1 := by rcases hu_cases with hu | hu <;> simp [u, hu]
  let t : ℝ := p a * u
  have ht1 : |t - 1| ≤ 1 - ‖α‖ := by
    have heq : t - 1 = (p a - u) * u := by dsimp [t]; rw [sub_mul, hu_sq]
    rwa [heq, abs_mul, hu_abs, mul_one]
  have ht2 : |t + 1| ≤ 1 + ‖α‖ := by
    have heq : t + 1 = (p a + u) * u := by dsimp [t]; rw [add_mul, hu_sq]
    rwa [heq, abs_mul, hu_abs, mul_one]
  rcases abs_le.mp ht1 with ⟨ht1l, _⟩
  rcases abs_le.mp ht2 with ⟨_, ht2r⟩
  have ht_eq : t = ‖α‖ := by linarith
  calc
    p a = p a * (u * u) := by rw [hu_sq, mul_one]
    _ = t * u := by dsimp [t]; rw [mul_assoc]
    _ = ‖α‖ * u := by rw [ht_eq]
    _ = α := hα_eq.symm

end Section4Real

section Section5Real

/-- `Proposition \ref{prop2.2}` (`main.tex:890-900`), extension form: if `P₁` is a real
representative set for `B₁` and `M_{p, \alpha} = F_{p, \alpha}` for all `p \in P₁` and
`‖\alpha‖ \le 1`, then every surjective sphere isometry `T : S(B₁) ≃ᵢ S(B₂)` extends via
`homogeneousExtension T` to a surjective real-linear isometry `L : B₁ ≃ₗᵢ[ℝ] B₂`. -/
theorem exists_linearIsometryEquiv_homogeneousExtension_of_realMSet_eq
    {B₁ : Type*} {B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    {P₁ : Set (StrongDual ℝ B₁)} (hP₁ : IsRealRepSet P₁)
    (hM : ∀ p ∈ P₁, ∀ α : ℝ, ‖α‖ ≤ 1 → realMSet p α = realFaceAt p α)
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1) :
    ∃ L : B₁ ≃ₗᵢ[ℝ] B₂, ∀ a : B₁, L a = homogeneousExtension T a := by
  by_cases hnt : Nontrivial B₁
  · have _ : Nontrivial B₂ := nontrivial_of_sphere_equiv T
    obtain ⟨P₂, hP₂⟩ := exists_isRealRepSet B₂
    let φ : P₁ → P₂ := fun p ↦ realPhi T hP₁ hP₂ p ⟨1, by simp⟩
    let τ : P₁ → ℝ := fun p ↦ (realTau T hP₁ hP₂ p ⟨1, by simp⟩).1
    have h_sphere : ∀ (p : P₁) {a : B₁} (ha : a ∈ sphere (0 : B₁) 1),
        (φ p).1 (T ⟨a, ha⟩).1 = τ p * p.1 a := fun p {a} ha ↦ by
      have hp_norm : ‖p.1‖ ≤ 1 := mem_closedBall_zero_iff.mp (mem_realExtremeDuals_iff.mp
        (hP₁.subset p.2)).1.1
      have hpa_le : ‖p.1 a‖ ≤ 1 := by
        calc
          ‖p.1 a‖ ≤ ‖p.1‖ * ‖a‖ := p.1.le_opNorm a
          _ ≤ 1 * 1 := mul_le_mul hp_norm (mem_sphere_zero_iff_norm.mp ha).le (norm_nonneg a)
            zero_le_one
          _ = 1 := one_mul 1
      have ha_face : a ∈ realFaceAt p.1 (p.1 a) := mem_realFaceAt_iff.mpr ⟨ha, rfl⟩
      have ha_mset : a ∈ realMSet p.1 (p.1 a) := by
        rw [hM p.1 p.2 (p.1 a) hpa_le]
        exact ha_face
      have hTa_mset : (T ⟨a, ha⟩).1 ∈
          realMSet (φ p).1 (p.1 a * τ p) := by
        have himg := sphereImage_realMSet T hP₁ hP₂ p (p.1 a)
        rw [← himg]
        exact (NormedSpace.mem_sphereImage_iff).mpr ⟨⟨a, ha⟩, ha_mset, rfl⟩
      have hTa_face : (T ⟨a, ha⟩).1 ∈ realFaceAt (φ p).1 (p.1 a * τ p) :=
        realMSet_subset_faceAt (hP₂.subset (φ p).2) (p.1 a * τ p) hTa_mset
      rw [(mem_realFaceAt_iff.mp hTa_face).2, mul_comm]
    have h_homog : ∀ (p : P₁) (c : B₁),
        (φ p).1 (homogeneousExtension T c) = τ p * p.1 c := fun p c ↦ by
      by_cases hc : c = 0
      · subst hc
        simp
      · have hc_norm : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
        set u : sphere (0 : B₁) 1 := ⟨‖c‖⁻¹ • c, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ hc_norm⟩
        have hu_val : p.1 u.1 = ‖c‖⁻¹ * p.1 c := by
          change p.1 (‖c‖⁻¹ • c) = ‖c‖⁻¹ * p.1 c
          rw [map_smul, smul_eq_mul]
        calc
          (φ p).1 (homogeneousExtension T c)
              = (φ p).1 (‖c‖ • (T u).1) := by
                rw [homogeneousExtension_of_ne_zero T hc]
          _ = ‖c‖ * (φ p).1 (T u).1 := by rw [map_smul, smul_eq_mul]
          _ = ‖c‖ * (τ p * p.1 u.1) := by rw [h_sphere p u.2]
          _ = τ p * p.1 c := by rw [hu_val]; field_simp [hc_norm]
    have hφ_surj : Function.Surjective φ := fun q ↦ by
      obtain ⟨⟨p, lam⟩, hpsi⟩ := (realPsi_bijective T hP₁ hP₂).2 (q, ⟨1, by simp⟩)
      refine ⟨p, ?_⟩
      have hphi : realPhi T hP₁ hP₂ p lam = q := by
        rw [realPhi_def]
        exact congrArg Prod.fst hpsi
      simpa [φ, realPhi_indep T hP₁ hP₂ p lam] using hphi
    have h_add : ∀ a b : B₁,
        homogeneousExtension T (a + b) = homogeneousExtension T a + homogeneousExtension T b := by
      intro a b
      refine eq_of_forall_realRepSet_eq hP₂ fun q hq ↦ ?_
      obtain ⟨p, hp⟩ := hφ_surj ⟨q, hq⟩
      have hpq : (φ p).1 = q := congrArg Subtype.val hp
      rw [← hpq, map_add, h_homog p (a + b), h_homog p a, h_homog p b, map_add, mul_add]
    have h_smul : ∀ (r : ℝ) (a : B₁),
        homogeneousExtension T (r • a) = r • homogeneousExtension T a := by
      intro r a
      refine eq_of_forall_realRepSet_eq hP₂ fun q hq ↦ ?_
      obtain ⟨p, hp⟩ := hφ_surj ⟨q, hq⟩
      have hpq : (φ p).1 = q := congrArg Subtype.val hp
      rw [← hpq, map_smul, smul_eq_mul, h_homog p (r • a), h_homog p a, map_smul, smul_eq_mul]
      ring
    let f : B₁ →ₗᵢ[ℝ] B₂ :=
      { toFun := homogeneousExtension T
        map_add' := h_add
        map_smul' := h_smul
        norm_map' := norm_homogeneousExtension T }
    refine ⟨LinearIsometryEquiv.ofSurjective f (homogeneousExtension_bijective T).2, fun a ↦ rfl⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hsubB₂ : Subsingleton B₂ := by
      by_contra hnt2
      rw [not_subsingleton_iff_nontrivial] at hnt2
      have hnt1 : Nontrivial B₁ := nontrivial_of_sphere_equiv T.symm
      exact false_of_nontrivial_of_subsingleton B₁
    refine ⟨{
      toFun := fun _ ↦ 0
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      map_add' := fun _ _ ↦ Subsingleton.elim _ _
      map_smul' := fun _ _ ↦ Subsingleton.elim _ _
      norm_map' := fun x ↦ by
        change ‖(0 : B₂)‖ = ‖x‖
        rw [Subsingleton.elim x 0, norm_zero, norm_zero] },
      fun _ ↦ Subsingleton.elim _ _⟩

/-- `Proposition \ref{prop2.2}` (`main.tex:890-900`): if `P₁` is a real representative set for
`B₁` and `M_{p, \alpha} = F_{p, \alpha}` for all `p \in P₁` and `‖\alpha‖ \le 1`, then `B₁` has
the Mazur–Ulam property. -/
theorem hasMazurUlamProperty_of_realMSet_eq.{u, v}
    {B₁ : Type u} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    {P₁ : Set (StrongDual ℝ B₁)} (hP₁ : IsRealRepSet P₁)
    (hM : ∀ p ∈ P₁, ∀ α : ℝ, ‖α‖ ≤ 1 → realMSet p α = realFaceAt p α) :
    NormedSpace.HasMazurUlamProperty.{u, v} B₁ := by
  rw [NormedSpace.hasMazurUlamProperty_iff]
  intro B₂ _ _ T
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_homogeneousExtension_of_realMSet_eq hP₁ hM T
  exact ⟨L, fun x ↦ by rw [hL x.1, homogeneousExtension_coe_sphere]⟩

/-- `Corollary \ref{cor2.3}` (`main.tex:965-968`), Choquet-repaired form: every closed subspace
`E ⊆ C_0(Y, \mathbb{R})` of a locally compact Hausdorff space `Y` satisfying
`SatisfiesChoquetConditionR E` has the Mazur–Ulam property (point separation is not required). -/
theorem subspace_hasMazurUlamProperty_of_choquetConditionR.{u, v}
    {Y : Type u} [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    (E : Submodule ℝ C₀(Y, ℝ)) (hE_closed : IsClosed (E : Set C₀(Y, ℝ)))
    (hE_choq : SatisfiesChoquetConditionR E) :
    NormedSpace.HasMazurUlamProperty.{u, v} E := by
  by_cases hnt : Nontrivial E
  · refine hasMazurUlamProperty_of_realMSet_eq
      (isRealRepSet_subspaceEvalDual_choquetBoundary E hE_choq) ?_
    rintro p ⟨y, hy, rfl⟩ α hα
    have hα_icc : α ∈ Icc (-1 : ℝ) 1 := abs_le.mp (by simpa [Real.norm_eq_abs] using hα)
    exact subspace_realMSet_eq_faceAt E hE_closed hE_choq hy hα_icc
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact hasMazurUlamProperty_of_subsingleton

/-- `Corollary \ref{cor2.3}` (`main.tex:965-968`), literal condition `(r)` form: every closed
subspace `E ⊆ C_0(Y, \mathbb{R})` satisfying `SatisfiesConditionR E` has the Mazur–Ulam
property (strictly generalizing the point-separating case). -/
theorem subspace_hasMazurUlamProperty_of_conditionR.{u, v}
    {Y : Type u} [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    (E : Submodule ℝ C₀(Y, ℝ)) (hE_closed : IsClosed (E : Set C₀(Y, ℝ)))
    (hE_r : SatisfiesConditionR E) :
    NormedSpace.HasMazurUlamProperty.{u, v} E :=
  subspace_hasMazurUlamProperty_of_choquetConditionR E hE_closed hE_r.toChoquet

/-- `Corollary \ref{cor2.3}` (`main.tex:967-968`): for every locally compact Hausdorff space `Y`,
the space `C_0(Y, \mathbb{R})` satisfies the Mazur–Ulam property. -/
theorem zeroAtInfty_hasMazurUlamProperty.{u, v}
    {Y : Type u} [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y] :
    NormedSpace.HasMazurUlamProperty.{u, v} C₀(Y, ℝ) := by
  have htop : NormedSpace.HasMazurUlamProperty.{u, v} (⊤ : Submodule ℝ C₀(Y, ℝ)) :=
    subspace_hasMazurUlamProperty_of_conditionR (⊤ : Submodule ℝ C₀(Y, ℝ)) isClosed_univ
      zeroAtInfty_satisfiesConditionR
  exact htop.of_linearIsometryEquiv (topSubmoduleLinearIsometryEquiv C₀(Y, ℝ))

/-- Compact specialization of `Corollary \ref{cor2.3}` (`main.tex:962`, `967-968`): for every
compact Hausdorff space `X`, `C(X, \mathbb{R})` satisfies the Mazur–Ulam property. -/
theorem continuousMap_compact_hasMazurUlamProperty.{u, v}
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    NormedSpace.HasMazurUlamProperty.{u, v} C(X, ℝ) :=
  zeroAtInfty_hasMazurUlamProperty.of_linearIsometryEquiv
    (ContinuousMap.liftZeroAtInftyLinearIsometryEquiv X ℝ ℝ).symm

/-- `Example \ref{examp2.4}` (`main.tex:1076-1077`), second half: for every discrete space
`\Gamma`, `c_0(\Gamma, \mathbb{R}) = C_0(\Gamma, \mathbb{R})` satisfies the Mazur–Ulam
property. -/
theorem c0_hasMazurUlamProperty.{u, v}
    {Γ : Type u} [TopologicalSpace Γ] [DiscreteTopology Γ] :
    NormedSpace.HasMazurUlamProperty.{u, v} C₀(Γ, ℝ) :=
  zeroAtInfty_hasMazurUlamProperty

/-- Downstream Mazur–Ulam property for `Example \ref{er}` (`main.tex:953-959`, `965-968`): the
subspace `hatoriExampleSubspace` satisfies the Mazur–Ulam property via its repaired Choquet
condition `(r)` (`hatoriExampleSubspace_satisfiesChoquetConditionR`). -/
theorem hatoriExampleSubspace_hasMazurUlamProperty.{v} :
    NormedSpace.HasMazurUlamProperty.{0, v} hatoriExampleSubspace := by
  have : LocallyCompactSpace (Set.Ioc (0 : ℝ) 2) :=
    (isOpen_Ioi.isLocallyClosed.inter isClosed_Iic.isLocallyClosed).locallyCompactSpace
  exact subspace_hasMazurUlamProperty_of_choquetConditionR hatoriExampleSubspace
    isClosed_hatoriExampleSubspace hatoriExampleSubspace_satisfiesChoquetConditionR

/-- `Example \ref{examp2.4}` (`main.tex:1074-1076`), first half: for every discrete space
`\Gamma`, `\ell^\infty(\Gamma, \mathbb{R})` satisfies the Mazur–Ulam property via its
Stone–Čech isometric identification with `C(\beta \Gamma, \mathbb{R})`. -/
theorem ellInfty_hasMazurUlamProperty.{u, v}
    {Γ : Type u} [TopologicalSpace Γ] [DiscreteTopology Γ] :
    NormedSpace.HasMazurUlamProperty.{u, v} (lp (fun _ : Γ ↦ ℝ) ∞) :=
  continuousMap_compact_hasMazurUlamProperty.of_linearIsometryEquiv
    (ellInfty_equiv_continuous Γ).symm

/-- `Example \ref{examp2.5}` (`main.tex:1083-1086`): for every positive measure space
`(\Omega, \Sigma, \mu)`, `L^\infty(\Omega, \Sigma, \mu, \mathbb{R})` satisfies the Mazur–Ulam
property via its real Gelfand isometric identification with `C(X, \mathbb{R})`. -/
theorem lpInfty_real_hasMazurUlamProperty.{u, v}
    {α : Type u} {m : MeasurableSpace α} (μ : MeasureTheory.Measure α) :
    NormedSpace.HasMazurUlamProperty.{u, v} (MeasureTheory.Lp ℝ ∞ μ) :=
  continuousMap_compact_hasMazurUlamProperty.of_linearIsometryEquiv
    (lpInfty_real_equiv_continuous μ).symm

end Section5Real

section Witness

/-- Unconditional non-vacuity witness for `Proposition \ref{prop2.2}` and `Corollary \ref{cor2.3}`
on `C_0(\mathrm{Bool}, \mathbb{R})` (`E = \top`). -/
theorem prop2_2_and_cor2_3_nonvacuity_witness.{v} :
    let E : Submodule ℝ C₀(Bool, ℝ) := ⊤
    let P : Set (StrongDual ℝ E) := subspaceEvalDual E '' choquetBoundarySubspace E
    Nontrivial E ∧ IsClosed (E : Set C₀(Bool, ℝ)) ∧ subspaceSeparatesPoints E ∧
      SatisfiesConditionR E ∧ SatisfiesChoquetConditionR E ∧ IsRealRepSet P ∧
      (∀ p ∈ P, ∀ α : ℝ, ‖α‖ ≤ 1 → realMSet p α = realFaceAt p α) ∧
      NormedSpace.HasMazurUlamProperty.{0, v} E ∧
      NormedSpace.HasMazurUlamProperty.{0, v} C₀(Bool, ℝ) := by
  let E : Submodule ℝ C₀(Bool, ℝ) := ⊤
  let P : Set (StrongDual ℝ E) := subspaceEvalDual E '' choquetBoundarySubspace E
  have hnt : Nontrivial E := by
    let oneC : C(Bool, ℝ) := 1
    let oneC0 : C₀(Bool, ℝ) := ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty oneC
    refine ⟨⟨⟨oneC0, Submodule.mem_top⟩, 0, fun h ↦ ?_⟩⟩
    have hval := congrArg (fun f : E ↦ f.1 true) h
    change (1 : ℝ) = 0 at hval
    exact one_ne_zero hval
  have hclosed : IsClosed (E : Set C₀(Bool, ℝ)) := isClosed_univ
  have hsep : subspaceSeparatesPoints E := zeroAtInfty_subspaceSeparatesPoints
  have hr : SatisfiesConditionR E := zeroAtInfty_satisfiesConditionR
  have hchoq : SatisfiesChoquetConditionR E := hr.toChoquet
  have hrep : IsRealRepSet P := isRealRepSet_subspaceEvalDual_choquetBoundary E hchoq
  have hmset : ∀ p ∈ P, ∀ α : ℝ, ‖α‖ ≤ 1 → realMSet p α = realFaceAt p α := by
    rintro p ⟨y, hy, rfl⟩ α hα
    have hα_icc : α ∈ Icc (-1 : ℝ) 1 := abs_le.mp (by simpa [Real.norm_eq_abs] using hα)
    exact subspace_realMSet_eq_faceAt E hclosed hchoq hy hα_icc
  exact ⟨hnt, hclosed, hsep, hr, hchoq, hrep, hmset,
    subspace_hasMazurUlamProperty_of_conditionR E hclosed hr,
    zeroAtInfty_hasMazurUlamProperty⟩

end Witness

end Papers.arxiv_2107_01515
