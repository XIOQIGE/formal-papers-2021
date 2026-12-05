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

public import PaperLib.Analysis.Normed.Mankiewicz
public import PaperLib.Analysis.Normed.UnitSphereFaces
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Definitions for the Complex Mazur–Ulam Property, Spherical Faces, and Condition (r)

This module defines the paper-specific predicates, faces, equivalence relations, distance
conditions, and function-space regularity conditions used throughout Osamu Hatori's
*The Mazur–Ulam property for uniform algebras* (`arXiv:2107.01515`, `main.tex`).

## Main declarations

* `Papers.arxiv_2107_01515.HasComplexMazurUlamProperty`: the complex Mazur–Ulam property for
  complex normed spaces (`main.tex:219`).
* `Papers.arxiv_2107_01515.homogeneousExtension`: the homogeneous extension `\widetilde{T}` of
  a map between unit spheres (`main.tex:247-254`).
* `Papers.arxiv_2107_01515.complexFaceAt`, `Papers.arxiv_2107_01515.complexExtremeDuals`,
  `Papers.arxiv_2107_01515.complexFaceEquiv`, `Papers.arxiv_2107_01515.IsComplexRepSet`, and
  their real counterparts `realFaceAt`, `realExtremeDuals`, `realFaceEquiv`, `IsRealRepSet`:
  dual slices `F_{q, \lambda}`, the set `Q` of extreme duals defining maximal convex sphere
  subsets, equivalence relation `\sim`, and sets of representatives `P` (`main.tex:258-321`).
* `Papers.arxiv_2107_01515.SatisfiesHausdorffCondition`: the Hausdorff distance condition on
  maximal convex subsets of a complex normed space (`main.tex:486-496`).
* `Papers.arxiv_2107_01515.complexMSet`, `Papers.arxiv_2107_01515.realMSet`: the sets
  `M_{p, \alpha}` defined via distances to `F_{p, \alpha/|\alpha|}` and `F_{p, -\alpha/|\alpha|}`
  (`main.tex:629-638`).
* `Papers.arxiv_2107_01515.subspaceSeparatesPoints`,
  `Papers.arxiv_2107_01515.subspaceEvalDual`,
  `Papers.arxiv_2107_01515.choquetBoundarySubspace`,
  `Papers.arxiv_2107_01515.SatisfiesConditionR`,
  `Papers.arxiv_2107_01515.SatisfiesChoquetConditionR`: point-separating subspaces of
  `C_0(Y, \mathbb{R})`, their Choquet boundaries, literal condition `(r)` (`main.tex:938-942`),
  and the Choquet-restricted repair for `Example \ref{er}`.

## Source correspondence

* Section 1 (`main.tex:219-221`): `HasComplexMazurUlamProperty`,
  `hasComplexMazurUlamProperty_of_hasMazurUlamProperty`.
* Section 2 (`main.tex:244-321`): `homogeneousExtension`, `complexFaceAt`, `complexExtremeDuals`,
  `complexFaceEquiv`, `IsComplexRepSet`, `realFaceAt`, `realExtremeDuals`, `realFaceEquiv`,
  `IsRealRepSet`.
* Section 3 (`main.tex:486-496`): `SatisfiesHausdorffCondition`.
* Section 4 (`main.tex:629-638`): `complexMSet`, `realMSet`.
* Section 5 (`main.tex:938-942`): `subspaceSeparatesPoints`, `subspaceEvalDual`,
  `choquetBoundarySubspace`, `SatisfiesConditionR`, `SatisfiesChoquetConditionR`.

## Formalization notes

* `Example \ref{er}` (`main.tex:953-959`) asserts literal condition `(r)` for
  `E = {f \in C_0((0, 2], \mathbb{R}) : \exists a,\, f(t) = at \text{ on } (0, 1]}`, which fails
  at `y = 1`. `SatisfiesChoquetConditionR` captures the sharp repaired condition verified in
  `RealSpaces.lean` and documented in `README.md` (`## Formalization Notes`).
-/

public section

open Set Metric Topology
open scoped ZeroAtInfty

namespace Papers.arxiv_2107_01515

section MazurUlam

/-- A complex normed space `B` satisfies the **complex Mazur–Ulam property** (with targets in
universe `v`) if every surjective isometry from `Metric.sphere (0 : B) 1` onto
`Metric.sphere (0 : Y) 1` for a complex normed space `Y` extends to a surjective real-linear
isometry `B ≃ₗᵢ[ℝ] Y`. (This strictly generalizes restricting `Y` to complex Banach spaces.) -/
def HasComplexMazurUlamProperty.{u, v} (B : Type u)
    [NormedAddCommGroup B] [NormedSpace ℂ B] : Prop :=
  ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (Δ : sphere (0 : B) 1 ≃ᵢ sphere (0 : Y) 1),
    ∃ T : B ≃ₗᵢ[ℝ] Y, ∀ x : sphere (0 : B) 1, T x.1 = (Δ x).1

theorem hasComplexMazurUlamProperty_def.{u, v} (B : Type u)
    [NormedAddCommGroup B] [NormedSpace ℂ B] :
    HasComplexMazurUlamProperty.{u, v} B =
      (∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
        (Δ : sphere (0 : B) 1 ≃ᵢ sphere (0 : Y) 1),
        ∃ T : B ≃ₗᵢ[ℝ] Y, ∀ x : sphere (0 : B) 1, T x.1 = (Δ x).1) := by
  rfl

@[simp, grind =]
theorem hasComplexMazurUlamProperty_iff.{u, v} (B : Type u)
    [NormedAddCommGroup B] [NormedSpace ℂ B] :
    HasComplexMazurUlamProperty.{u, v} B ↔
      ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
        (Δ : sphere (0 : B) 1 ≃ᵢ sphere (0 : Y) 1),
        ∃ T : B ≃ₗᵢ[ℝ] Y, ∀ x : sphere (0 : B) 1, T x.1 = (Δ x).1 :=
  Iff.rfl

/-- Any complex normed space satisfying the real Mazur–Ulam property satisfies the complex
Mazur–Ulam property (`main.tex:221`). -/
theorem hasComplexMazurUlamProperty_of_hasMazurUlamProperty.{u, v}
    (B : Type u) [NormedAddCommGroup B] [NormedSpace ℂ B]
    (hB : NormedSpace.HasMazurUlamProperty.{u, v} B) :
    HasComplexMazurUlamProperty.{u, v} B :=
  fun Y _ _ Δ ↦ (NormedSpace.hasMazurUlamProperty_iff.{u, v} B).mp hB Y Δ

/-- The **homogeneous extension** `\widetilde{T} : B₁ → B₂` of a map
`T : sphere (0 : B₁) 1 → sphere (0 : B₂) 1`, defined by `\widetilde{T}(0) = 0` and
`\widetilde{T}(a) = ‖a‖ • T(a / ‖a‖)` for `a ≠ 0` (`main.tex:247-254`). -/
noncomputable def homogeneousExtension {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (T : sphere (0 : B₁) 1 → sphere (0 : B₂) 1) (a : B₁) : B₂ := by
  classical
  exact if _ : a = 0 then 0 else
    ‖a‖ • (T ⟨‖a‖⁻¹ • a, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr ‹a ≠ 0›)⟩).1

@[simp, grind =]
theorem homogeneousExtension_zero {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (T : sphere (0 : B₁) 1 → sphere (0 : B₂) 1) :
    homogeneousExtension T 0 = 0 := by
  classical
  exact dite_eq_left rfl

theorem homogeneousExtension_of_ne_zero {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (T : sphere (0 : B₁) 1 → sphere (0 : B₂) 1) {a : B₁} (ha : a ≠ 0) :
    homogeneousExtension T a =
      ‖a‖ • (T ⟨‖a‖⁻¹ • a, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)⟩).1 := by
  classical
  exact dite_eq_right ha

@[simp]
theorem homogeneousExtension_coe_sphere {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (T : sphere (0 : B₁) 1 → sphere (0 : B₂) 1) (u : sphere (0 : B₁) 1) :
    homogeneousExtension T u.1 = (T u).1 := by
  have hnorm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hne : u.1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hunit : (⟨‖u.1‖⁻¹ • u.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)⟩ : sphere (0 : B₁) 1) = u := by
    ext1
    simp [hnorm]
  rw [homogeneousExtension_of_ne_zero T hne, hunit, hnorm, one_smul]

theorem norm_homogeneousExtension {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (T : sphere (0 : B₁) 1 → sphere (0 : B₂) 1) (a : B₁) :
    ‖homogeneousExtension T a‖ = ‖a‖ := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [homogeneousExtension_of_ne_zero T ha, norm_smul, Real.norm_of_nonneg (norm_nonneg a),
      mem_sphere_zero_iff_norm.mp (T _).2, mul_one]

theorem homogeneousExtension_nonneg_smul {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (T : sphere (0 : B₁) 1 → sphere (0 : B₂) 1) {r : ℝ} (hr : 0 ≤ r) (a : B₁) :
    homogeneousExtension T (r • a) = r • homogeneousExtension T a := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp
  · by_cases ha : a = 0
    · simp [ha]
    · have hra : r • a ≠ 0 := smul_ne_zero hrpos.ne' ha
      have hnorm : ‖r • a‖ = r * ‖a‖ := by rw [norm_smul, Real.norm_of_nonneg hrpos.le]
      have hunit : (⟨‖r • a‖⁻¹ • (r • a), by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hra)⟩ : sphere (0 : B₁) 1) =
          ⟨‖a‖⁻¹ • a, by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
            exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)⟩ := by
        apply Subtype.ext
        dsimp only
        rw [hnorm, smul_smul]
        congr 1
        field_simp [hrpos.ne']
      rw [homogeneousExtension_of_ne_zero T hra, homogeneousExtension_of_ne_zero T ha,
        hunit, hnorm, smul_smul]

theorem homogeneousExtension_bijective {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (T : sphere (0 : B₁) 1 ≃ᵢ sphere (0 : B₂) 1) :
    Function.Bijective (homogeneousExtension T) := by
  refine ⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩
  · have hnorm_eq : ‖a‖ = ‖b‖ := by
      rw [← norm_homogeneousExtension T a, ← norm_homogeneousExtension T b, hab]
    by_cases ha : a = 0
    · subst ha
      rw [norm_zero, eq_comm, norm_eq_zero] at hnorm_eq
      exact hnorm_eq.symm
    · have hb : b ≠ 0 := by
        intro hb0
        rw [hb0, norm_zero, norm_eq_zero] at hnorm_eq
        exact ha hnorm_eq
      rw [homogeneousExtension_of_ne_zero T ha, homogeneousExtension_of_ne_zero T hb] at hab
      have hhab :
          ‖b‖ • (T ⟨‖a‖⁻¹ • a, by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
            exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)⟩).1 =
          ‖b‖ • (T ⟨‖b‖⁻¹ • b, by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
            exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb)⟩).1 :=
        (congrArg (· • (T ⟨‖a‖⁻¹ • a, _⟩).1) hnorm_eq.symm).trans hab
      have hunit : (T ⟨‖a‖⁻¹ • a, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)⟩) =
          (T ⟨‖b‖⁻¹ • b, by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
            exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb)⟩) :=
        Subtype.ext (smul_right_injective B₂ (norm_ne_zero_iff.mpr hb) hhab)
      have hinj := Subtype.ext_iff.mp (T.injective hunit)
      dsimp only at hinj
      have h1 : a = ‖a‖ • (‖a‖⁻¹ • a) := (smul_inv_smul₀ (norm_ne_zero_iff.mpr ha) a).symm
      have h2 : b = ‖b‖ • (‖b‖⁻¹ • b) := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hb) b).symm
      rw [h1, h2, hinj, hnorm_eq]
  · by_cases hb : b = 0
    · exact ⟨0, by simp [hb]⟩
    · set u : sphere (0 : B₂) 1 := ⟨‖b‖⁻¹ • b, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb)⟩
      set v : sphere (0 : B₁) 1 := T.symm u
      refine ⟨‖b‖ • v.1, ?_⟩
      have hnonneg : 0 ≤ ‖b‖ := norm_nonneg b
      rw [homogeneousExtension_nonneg_smul T hnonneg v.1, homogeneousExtension_coe_sphere T v]
      have hTv : (T v).1 = u.1 := congrArg Subtype.val (T.apply_symm_apply u)
      rw [hTv]
      exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hb) b

end MazurUlam

section ComplexFaces

open scoped ComplexOrder

/-- The sphere slice `F_{q, \lambda} = \{a \in S(B) : q(a) = \lambda\}` (`main.tex:314`). -/
def complexFaceAt {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (q : StrongDual ℂ B) (lam : ℂ) : Set B :=
  {a ∈ sphere (0 : B) 1 | q a = lam}

theorem complexFaceAt_def {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (q : StrongDual ℂ B) (lam : ℂ) :
    complexFaceAt q lam = {a ∈ sphere (0 : B) 1 | q a = lam} := by
  rfl

@[simp, grind =]
theorem mem_complexFaceAt_iff {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {q : StrongDual ℂ B} {lam : ℂ} {a : B} :
    a ∈ complexFaceAt q lam ↔ a ∈ sphere (0 : B) 1 ∧ q a = lam :=
  Iff.rfl

/-- The set `Q` of extreme points `p` of the dual closed unit ball `B(B^*)` whose `1`-slice
`F_{p, 1}` is a maximal convex subset of `S(B)` (`main.tex:258`). -/
def complexExtremeDuals (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B] :
    Set (StrongDual ℂ B) :=
  {p ∈ Set.extremePoints ℂ (closedBall (0 : StrongDual ℂ B) 1) |
    complexFaceAt p 1 ∈ NormedSpace.maximalConvexSphereSubsets B}

theorem complexExtremeDuals_def (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B] :
    complexExtremeDuals B =
      {p ∈ Set.extremePoints ℂ (closedBall (0 : StrongDual ℂ B) 1) |
        complexFaceAt p 1 ∈ NormedSpace.maximalConvexSphereSubsets B} := by
  rfl

@[simp, grind =]
theorem mem_complexExtremeDuals_iff {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {p : StrongDual ℂ B} :
    p ∈ complexExtremeDuals B ↔
      p ∈ Set.extremePoints ℂ (closedBall (0 : StrongDual ℂ B) 1) ∧
        complexFaceAt p 1 ∈ NormedSpace.maximalConvexSphereSubsets B :=
  Iff.rfl

/-- The equivalence relation `p₁ \sim p₂` on `Q`, meaning `F_{p₁, 1} = F_{\gamma p₂, 1}` for
some `\gamma \in \mathbb{T}` (`main.tex:264-266`). -/
def complexFaceEquiv {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (p₁ p₂ : StrongDual ℂ B) : Prop :=
  ∃ γ : sphere (0 : ℂ) 1, complexFaceAt p₁ 1 = complexFaceAt (γ.1 • p₂) 1

theorem complexFaceEquiv_def {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (p₁ p₂ : StrongDual ℂ B) :
    complexFaceEquiv p₁ p₂ =
      (∃ γ : sphere (0 : ℂ) 1, complexFaceAt p₁ 1 = complexFaceAt (γ.1 • p₂) 1) := by
  rfl

@[simp, grind =]
theorem complexFaceEquiv_iff {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {p₁ p₂ : StrongDual ℂ B} :
    complexFaceEquiv p₁ p₂ ↔
      ∃ γ : sphere (0 : ℂ) 1, complexFaceAt p₁ 1 = complexFaceAt (γ.1 • p₂) 1 :=
  Iff.rfl

/-- A set of representatives `P \subseteq Q` for `\mathfrak{F}_B` with respect to `\sim`:
every `q \in Q` is equivalent to a unique `p \in P` (`main.tex:280-283`). -/
def IsComplexRepSet {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (P : Set (StrongDual ℂ B)) : Prop :=
  P ⊆ complexExtremeDuals B ∧ ∀ q ∈ complexExtremeDuals B, ∃! p : P, complexFaceEquiv q p.1

theorem isComplexRepSet_def {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (P : Set (StrongDual ℂ B)) :
    IsComplexRepSet P =
      (P ⊆ complexExtremeDuals B ∧
        ∀ q ∈ complexExtremeDuals B, ∃! p : P, complexFaceEquiv q p.1) := by
  rfl

@[simp, grind =]
theorem isComplexRepSet_iff {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (P : Set (StrongDual ℂ B)) :
    IsComplexRepSet P ↔
      P ⊆ complexExtremeDuals B ∧
        ∀ q ∈ complexExtremeDuals B, ∃! p : P, complexFaceEquiv q p.1 :=
  Iff.rfl

/-- The Hausdorff distance condition on maximal convex unit-sphere subsets of a complex normed
space `B` (`main.tex:486-496`). -/
def SatisfiesHausdorffCondition (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B] : Prop :=
  ∀ q₁ ∈ complexExtremeDuals B, ∀ q₂ ∈ complexExtremeDuals B,
    ∀ lam₁ lam₂ : sphere (0 : ℂ) 1,
      (∀ γ : sphere (0 : ℂ) 1,
        complexFaceAt q₁ 1 = complexFaceAt (γ.1 • q₂) 1 →
        hausdorffDist (complexFaceAt q₁ lam₁.1) (complexFaceAt q₂ lam₂.1) =
          ‖lam₁.1 - γ.1 * lam₂.1‖) ∧
      (¬ complexFaceEquiv q₁ q₂ →
        hausdorffDist (complexFaceAt q₁ lam₁.1) (complexFaceAt q₂ lam₂.1) = 2)

theorem satisfiesHausdorffCondition_def (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B] :
    SatisfiesHausdorffCondition B =
      (∀ q₁ ∈ complexExtremeDuals B, ∀ q₂ ∈ complexExtremeDuals B,
        ∀ lam₁ lam₂ : sphere (0 : ℂ) 1,
          (∀ γ : sphere (0 : ℂ) 1,
            complexFaceAt q₁ 1 = complexFaceAt (γ.1 • q₂) 1 →
            hausdorffDist (complexFaceAt q₁ lam₁.1) (complexFaceAt q₂ lam₂.1) =
              ‖lam₁.1 - γ.1 * lam₂.1‖) ∧
          (¬ complexFaceEquiv q₁ q₂ →
            hausdorffDist (complexFaceAt q₁ lam₁.1) (complexFaceAt q₂ lam₂.1) = 2)) := by
  rfl

@[simp, grind =]
theorem satisfiesHausdorffCondition_iff (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B] :
    SatisfiesHausdorffCondition B ↔
      ∀ q₁ ∈ complexExtremeDuals B, ∀ q₂ ∈ complexExtremeDuals B,
        ∀ lam₁ lam₂ : sphere (0 : ℂ) 1,
          (∀ γ : sphere (0 : ℂ) 1,
            complexFaceAt q₁ 1 = complexFaceAt (γ.1 • q₂) 1 →
            hausdorffDist (complexFaceAt q₁ lam₁.1) (complexFaceAt q₂ lam₂.1) =
              ‖lam₁.1 - γ.1 * lam₂.1‖) ∧
          (¬ complexFaceEquiv q₁ q₂ →
            hausdorffDist (complexFaceAt q₁ lam₁.1) (complexFaceAt q₂ lam₂.1) = 2) :=
  Iff.rfl

/-- The normalized radial direction `\alpha / |\alpha|` for `\alpha \ne 0`, defaulting to `1`
when `\alpha = 0` (`main.tex:637`). -/
noncomputable def complexUnitDir (α : ℂ) : ℂ :=
  if α = 0 then 1 else α / (‖α‖ : ℂ)

theorem complexUnitDir_def (α : ℂ) :
    complexUnitDir α = if α = 0 then 1 else α / (‖α‖ : ℂ) := by
  rfl

@[simp, grind =]
theorem complexUnitDir_zero : complexUnitDir 0 = 1 := by
  rw [complexUnitDir_def]
  simp

theorem complexUnitDir_of_ne_zero {α : ℂ} (hα : α ≠ 0) :
    complexUnitDir α = α / (‖α‖ : ℂ) := by
  rw [complexUnitDir_def, ite_eq_right_iff.mpr fun h ↦ absurd h hα]

theorem norm_complexUnitDir (α : ℂ) : ‖complexUnitDir α‖ = 1 := by
  by_cases hα : α = 0
  · simp [hα]
  · rw [complexUnitDir_of_ne_zero hα, norm_div, Complex.norm_real, norm_norm]
    exact div_self (norm_ne_zero_iff.mpr hα)

/-- The set `M_{p, \alpha}` in a complex normed space for `p : StrongDual ℂ B` and
`\alpha \in \mathbb{C}` (`main.tex:629-638`):
`{a ∈ S(B) | infDist a F_{p, α/|α|} ≤ 1 - |α| ∧ infDist a F_{p, -α/|α|} ≤ 1 + |α|}`. -/
noncomputable def complexMSet {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (p : StrongDual ℂ B) (α : ℂ) : Set B :=
  {a ∈ sphere (0 : B) 1 |
    infDist a (complexFaceAt p (complexUnitDir α)) ≤ 1 - ‖α‖ ∧
    infDist a (complexFaceAt p (-complexUnitDir α)) ≤ 1 + ‖α‖}

theorem complexMSet_def {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (p : StrongDual ℂ B) (α : ℂ) :
    complexMSet p α =
      {a ∈ sphere (0 : B) 1 |
        infDist a (complexFaceAt p (complexUnitDir α)) ≤ 1 - ‖α‖ ∧
        infDist a (complexFaceAt p (-complexUnitDir α)) ≤ 1 + ‖α‖} := by
  rfl

@[simp, grind =]
theorem mem_complexMSet_iff {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {p : StrongDual ℂ B} {α : ℂ} {a : B} :
    a ∈ complexMSet p α ↔
      a ∈ sphere (0 : B) 1 ∧
        infDist a (complexFaceAt p (complexUnitDir α)) ≤ 1 - ‖α‖ ∧
        infDist a (complexFaceAt p (-complexUnitDir α)) ≤ 1 + ‖α‖ :=
  Iff.rfl

end ComplexFaces

section RealFaces

/-- The real sphere slice `F_{q, \lambda} = \{a \in S(B) : q(a) = \lambda\}` (`main.tex:314`). -/
def realFaceAt {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (q : StrongDual ℝ B) (lam : ℝ) : Set B :=
  {a ∈ sphere (0 : B) 1 | q a = lam}

theorem realFaceAt_def {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (q : StrongDual ℝ B) (lam : ℝ) :
    realFaceAt q lam = {a ∈ sphere (0 : B) 1 | q a = lam} := by
  rfl

@[simp, grind =]
theorem mem_realFaceAt_iff {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {q : StrongDual ℝ B} {lam : ℝ} {a : B} :
    a ∈ realFaceAt q lam ↔ a ∈ sphere (0 : B) 1 ∧ q a = lam :=
  Iff.rfl

/-- The set `Q` of real extreme duals whose `1`-slice is a maximal convex subset of `S(B)`
(`main.tex:258`). -/
def realExtremeDuals (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] :
    Set (StrongDual ℝ B) :=
  {p ∈ Set.extremePoints ℝ (closedBall (0 : StrongDual ℝ B) 1) |
    realFaceAt p 1 ∈ NormedSpace.maximalConvexSphereSubsets B}

theorem realExtremeDuals_def (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] :
    realExtremeDuals B =
      {p ∈ Set.extremePoints ℝ (closedBall (0 : StrongDual ℝ B) 1) |
        realFaceAt p 1 ∈ NormedSpace.maximalConvexSphereSubsets B} := by
  rfl

@[simp, grind =]
theorem mem_realExtremeDuals_iff {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {p : StrongDual ℝ B} :
    p ∈ realExtremeDuals B ↔
      p ∈ Set.extremePoints ℝ (closedBall (0 : StrongDual ℝ B) 1) ∧
        realFaceAt p 1 ∈ NormedSpace.maximalConvexSphereSubsets B :=
  Iff.rfl

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The equivalence relation `p₁ \sim p₂` on real `Q` (`main.tex:264-266`). -/
def realFaceEquiv (p₁ p₂ : StrongDual ℝ B) : Prop :=
  ∃ γ : sphere (0 : ℝ) 1, realFaceAt p₁ 1 = realFaceAt (γ.1 • p₂) 1

theorem realFaceEquiv_def (p₁ p₂ : StrongDual ℝ B) :
    realFaceEquiv p₁ p₂ =
      (∃ γ : sphere (0 : ℝ) 1, realFaceAt p₁ 1 = realFaceAt (γ.1 • p₂) 1) := by
  rfl

@[simp, grind =]
theorem realFaceEquiv_iff {p₁ p₂ : StrongDual ℝ B} :
    realFaceEquiv p₁ p₂ ↔
      ∃ γ : sphere (0 : ℝ) 1, realFaceAt p₁ 1 = realFaceAt (γ.1 • p₂) 1 :=
  Iff.rfl

/-- A set of representatives `P \subseteq Q` for real `\mathfrak{F}_B` (`main.tex:280-283`). -/
def IsRealRepSet (P : Set (StrongDual ℝ B)) : Prop :=
  P ⊆ realExtremeDuals B ∧ ∀ q ∈ realExtremeDuals B, ∃! p : P, realFaceEquiv q p.1

theorem isRealRepSet_def (P : Set (StrongDual ℝ B)) :
    IsRealRepSet P =
      (P ⊆ realExtremeDuals B ∧ ∀ q ∈ realExtremeDuals B, ∃! p : P, realFaceEquiv q p.1) := by
  rfl

@[simp, grind =]
theorem isRealRepSet_iff (P : Set (StrongDual ℝ B)) :
    IsRealRepSet P ↔
      P ⊆ realExtremeDuals B ∧ ∀ q ∈ realExtremeDuals B, ∃! p : P, realFaceEquiv q p.1 :=
  Iff.rfl

/-- The normalized real sign `\alpha / |\alpha|` for `\alpha \ne 0`, defaulting to `1` when
`\alpha = 0` (`main.tex:637`). -/
noncomputable def realUnitDir (α : ℝ) : ℝ :=
  if α = 0 then 1 else α / ‖α‖

theorem realUnitDir_def (α : ℝ) :
    realUnitDir α = if α = 0 then 1 else α / ‖α‖ := by
  rfl

@[simp, grind =]
theorem realUnitDir_zero : realUnitDir 0 = 1 := by
  rw [realUnitDir_def]
  simp

theorem realUnitDir_of_ne_zero {α : ℝ} (hα : α ≠ 0) :
    realUnitDir α = α / ‖α‖ := by
  rw [realUnitDir_def, ite_eq_right_iff.mpr fun h ↦ absurd h hα]

theorem norm_realUnitDir (α : ℝ) : ‖realUnitDir α‖ = 1 := by
  by_cases hα : α = 0
  · simp [hα]
  · rw [realUnitDir_of_ne_zero hα, Real.norm_eq_abs, abs_div, Real.norm_eq_abs, abs_abs]
    exact div_self (abs_ne_zero.mpr hα)

/-- The set `M_{p, \alpha}` in a real normed space (`main.tex:629-638`). -/
noncomputable def realMSet (p : StrongDual ℝ B) (α : ℝ) : Set B :=
  {a ∈ sphere (0 : B) 1 |
    infDist a (realFaceAt p (realUnitDir α)) ≤ 1 - ‖α‖ ∧
    infDist a (realFaceAt p (-realUnitDir α)) ≤ 1 + ‖α‖}

theorem realMSet_def (p : StrongDual ℝ B) (α : ℝ) :
    realMSet p α =
      {a ∈ sphere (0 : B) 1 |
        infDist a (realFaceAt p (realUnitDir α)) ≤ 1 - ‖α‖ ∧
        infDist a (realFaceAt p (-realUnitDir α)) ≤ 1 + ‖α‖} := by
  rfl

@[simp, grind =]
theorem mem_realMSet_iff {p : StrongDual ℝ B} {α : ℝ} {a : B} :
    a ∈ realMSet p α ↔
      a ∈ sphere (0 : B) 1 ∧
        infDist a (realFaceAt p (realUnitDir α)) ≤ 1 - ‖α‖ ∧
        infDist a (realFaceAt p (-realUnitDir α)) ≤ 1 + ‖α‖ :=
  Iff.rfl

end RealFaces

section ConditionR

variable {Y : Type*} [TopologicalSpace Y]

/-- A subspace `E \subseteq C_0(Y, \mathbb{R})` separates points of `Y` if distinct points
`y₁ \ne y₂` admit `e \in E` with `e(y₁) \ne e(y₂)` (`main.tex:941`). -/
def subspaceSeparatesPoints (E : Submodule ℝ C₀(Y, ℝ)) : Prop :=
  ∀ y₁ y₂ : Y, y₁ ≠ y₂ → ∃ e ∈ E, e y₁ ≠ e y₂

theorem subspaceSeparatesPoints_def (E : Submodule ℝ C₀(Y, ℝ)) :
    subspaceSeparatesPoints E = (∀ y₁ y₂ : Y, y₁ ≠ y₂ → ∃ e ∈ E, e y₁ ≠ e y₂) := by
  rfl

@[simp, grind =]
theorem subspaceSeparatesPoints_iff (E : Submodule ℝ C₀(Y, ℝ)) :
    subspaceSeparatesPoints E ↔ ∀ y₁ y₂ : Y, y₁ ≠ y₂ → ∃ e ∈ E, e y₁ ≠ e y₂ :=
  Iff.rfl

/-- Point evaluation at `y : Y` restricted to a subspace `E \subseteq C_0(Y, \mathbb{R})`
as a continuous real-linear functional on `E`. -/
noncomputable def subspaceEvalDual (E : Submodule ℝ C₀(Y, ℝ)) (y : Y) : StrongDual ℝ E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.1 y
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by
      rw [one_mul]
      exact (f.1.toBCF.norm_coe_le_norm y).trans_eq f.1.norm_toBCF_eq_norm

theorem subspaceEvalDual_def (E : Submodule ℝ C₀(Y, ℝ)) (y : Y) :
    subspaceEvalDual E y =
      LinearMap.mkContinuous
        { toFun := fun f ↦ f.1 y
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1 fun f ↦ by
          rw [one_mul]
          exact (f.1.toBCF.norm_coe_le_norm y).trans_eq f.1.norm_toBCF_eq_norm := by
  rfl

@[simp, grind =]
theorem subspaceEvalDual_apply (E : Submodule ℝ C₀(Y, ℝ)) (y : Y) (f : E) :
    subspaceEvalDual E y f = f.1 y := by
  rfl

theorem norm_subspaceEvalDual_le_one (E : Submodule ℝ C₀(Y, ℝ)) (y : Y) :
    ‖subspaceEvalDual E y‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The **Choquet boundary** `\mathrm{Ch}(E)` of a subspace `E \subseteq C_0(Y, \mathbb{R})`,
consisting of points `y \in Y` whose evaluation functional is an extreme point of the closed unit
ball of `E^*` (`main.tex:941`, `975`). -/
def choquetBoundarySubspace (E : Submodule ℝ C₀(Y, ℝ)) : Set Y :=
  {y : Y | subspaceEvalDual E y ∈ Set.extremePoints ℝ (closedBall (0 : StrongDual ℝ E) 1)}

theorem choquetBoundarySubspace_def (E : Submodule ℝ C₀(Y, ℝ)) :
    choquetBoundarySubspace E =
      {y : Y | subspaceEvalDual E y ∈ Set.extremePoints ℝ (closedBall (0 : StrongDual ℝ E) 1)} :=
  by rfl

@[simp, grind =]
theorem mem_choquetBoundarySubspace_iff (E : Submodule ℝ C₀(Y, ℝ)) (y : Y) :
    y ∈ choquetBoundarySubspace E ↔
      subspaceEvalDual E y ∈ Set.extremePoints ℝ (closedBall (0 : StrongDual ℝ E) 1) :=
  Iff.rfl

/-- Literal **condition (r)** of `main.tex:941`: for every `y \in \mathrm{Ch}(E)`, neighborhood
`V` of `y`, and `\varepsilon > 0`, there exists `u \in E` with `0 \le u \le 1 = u(y)` on `Y`
and `0 \le u \le \varepsilon` on `Y \setminus V`. -/
def SatisfiesConditionR (E : Submodule ℝ C₀(Y, ℝ)) : Prop :=
  ∀ y ∈ choquetBoundarySubspace E, ∀ V ∈ 𝓝 y, ∀ ε : ℝ, 0 < ε →
    ∃ u ∈ E, u y = 1 ∧ (∀ z : Y, 0 ≤ u z ∧ u z ≤ 1) ∧ (∀ z ∉ V, u z ≤ ε)

theorem satisfiesConditionR_def (E : Submodule ℝ C₀(Y, ℝ)) :
    SatisfiesConditionR E =
      (∀ y ∈ choquetBoundarySubspace E, ∀ V ∈ 𝓝 y, ∀ ε : ℝ, 0 < ε →
        ∃ u ∈ E, u y = 1 ∧ (∀ z : Y, 0 ≤ u z ∧ u z ≤ 1) ∧ (∀ z ∉ V, u z ≤ ε)) := by
  rfl

@[simp, grind =]
theorem satisfiesConditionR_iff (E : Submodule ℝ C₀(Y, ℝ)) :
    SatisfiesConditionR E ↔
      ∀ y ∈ choquetBoundarySubspace E, ∀ V ∈ 𝓝 y, ∀ ε : ℝ, 0 < ε →
        ∃ u ∈ E, u y = 1 ∧ (∀ z : Y, 0 ≤ u z ∧ u z ≤ 1) ∧ (∀ z ∉ V, u z ≤ ε) :=
  Iff.rfl

/-- Choquet-restricted **condition (r)** (sharp repair of `Example \ref{er}`): for every
`y \in \mathrm{Ch}(E)`, neighborhood `V` of `y`, and `\varepsilon > 0`, there exists `u \in E`
with `0 \le u \le 1 = u(y)` on `Y` and `0 \le u \le \varepsilon` on
`\mathrm{Ch}(E) \setminus V`. -/
def SatisfiesChoquetConditionR (E : Submodule ℝ C₀(Y, ℝ)) : Prop :=
  ∀ y ∈ choquetBoundarySubspace E, ∀ V ∈ 𝓝 y, ∀ ε : ℝ, 0 < ε →
    ∃ u ∈ E, u y = 1 ∧ (∀ z : Y, 0 ≤ u z ∧ u z ≤ 1) ∧
      (∀ z ∈ choquetBoundarySubspace E \ V, u z ≤ ε)

theorem satisfiesChoquetConditionR_def (E : Submodule ℝ C₀(Y, ℝ)) :
    SatisfiesChoquetConditionR E =
      (∀ y ∈ choquetBoundarySubspace E, ∀ V ∈ 𝓝 y, ∀ ε : ℝ, 0 < ε →
        ∃ u ∈ E, u y = 1 ∧ (∀ z : Y, 0 ≤ u z ∧ u z ≤ 1) ∧
          (∀ z ∈ choquetBoundarySubspace E \ V, u z ≤ ε)) := by
  rfl

@[simp, grind =]
theorem satisfiesChoquetConditionR_iff (E : Submodule ℝ C₀(Y, ℝ)) :
    SatisfiesChoquetConditionR E ↔
      ∀ y ∈ choquetBoundarySubspace E, ∀ V ∈ 𝓝 y, ∀ ε : ℝ, 0 < ε →
        ∃ u ∈ E, u y = 1 ∧ (∀ z : Y, 0 ≤ u z ∧ u z ≤ 1) ∧
          (∀ z ∈ choquetBoundarySubspace E \ V, u z ≤ ε) :=
  Iff.rfl

theorem SatisfiesConditionR.toChoquet {E : Submodule ℝ C₀(Y, ℝ)}
    (hE : SatisfiesConditionR E) : SatisfiesChoquetConditionR E := by
  intro y hy V hV ε hε
  obtain ⟨u, huE, huy, hu01, huV⟩ := hE y hy V hV ε hε
  exact ⟨u, huE, huy, hu01, fun z hz ↦ huV z hz.2⟩

end ConditionR

end Papers.arxiv_2107_01515
