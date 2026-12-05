module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari Aiolfi, Leonardo Bonorino, Jaime
   Ripoll, Marc Soret, Marina Ville, "A Moser/Bernstein type theorem in a Lie group with a left
   invariant metric under a gradient decay condition", arXiv:2108.02844,
   https://arxiv.org/abs/2108.02844, DOI: https://doi.org/10.1007/s00013-022-01728-y. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.CayleyModel
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.LorentzClassification
public import Papers.arxiv_2108_02844.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Completeness
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature

/-!
# Iwasawa `AN` Lie Group Structure and Adjoint Norm on Hyperbolic Space

This module formalizes the solvable Iwasawa `AN` Lie group structure on the upper-half-space model
`UpperHalfSpace E` of hyperbolic space `ℍⁿ` (`n = dim E + 1 ≥ 2`), proves left-invariance of the
hyperbolic metric, computes the conjugation action, adjoint representation, and Euclidean circle
description of hyperbolic geodesic balls around the neutral element `1 = (0, 1)`, and establishes
Proposition 2 of `arXiv:2108.02844v1`.

## Main declarations

* `Papers.arxiv_2108_02844.upperHalfSpaceDilation`,
  `Papers.arxiv_2108_02844.upperHalfSpaceTranslation`,
  `Papers.arxiv_2108_02844.upperHalfSpaceAN`,
  `Papers.arxiv_2108_02844.upperHalfSpaceIwasawaIsom`: Iwasawa dilations `a_s`, horizontal
  translations `n_t`, the `AN` subgroup of `Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)`, and
  the unique `AN` isometry `g_p = n_{p.fst} ∘ a_{height p}` sending `(0, 1)` to `p`.
* `Papers.arxiv_2108_02844.instGroupUpperHalfSpace`,
  `Papers.arxiv_2108_02844.instLieGroupUpperHalfSpace`,
  `Papers.arxiv_2108_02844.isLeftInvariantMetric_upperHalfSpace`: scoped Lie group structure on
  `UpperHalfSpace E` with neutral element `(0, 1)` for which the hyperbolic metric is
  left-invariant.
* `Papers.arxiv_2108_02844.coe_conj_upperHalfSpace`,
  `Papers.arxiv_2108_02844.tangentSpaceCastModel_adjointMap_upperHalfSpace`,
  `Papers.arxiv_2108_02844.norm_sq_adjointMap_upperHalfSpace`,
  `norm_adjointMap_upperHalfSpace`: explicit conjugation formula, differential `Ad_p`, and
  Riemannian norm formula.
* `Papers.arxiv_2108_02844.cosh_dist_one_upperHalfSpace`,
  `Papers.arxiv_2108_02844.mem_closedBall_one_upperHalfSpace_iff`,
  `Papers.arxiv_2108_02844.mem_sphere_one_upperHalfSpace_iff`,
  `Papers.arxiv_2108_02844.verticalPoint`,
  `Papers.arxiv_2108_02844.dist_one_verticalPoint`: hyperbolic distance from `1 = (0, 1)`,
  Euclidean ball/sphere equations, and arc-length vertical geodesic `(0, e^t)`.
* `Papers.arxiv_2108_02844.supAdjointNorm_closedBall_upperHalfSpace`,
  `Papers.arxiv_2108_02844.supAdjointNorm_sphere_upperHalfSpace`,
  `supAdjointNorm_ball_upperHalfSpace`: Proposition 2, proving `sup_{g ∈ B_R} ‖Ad_g‖ = cosh R +
  sinh R` on closed balls, spheres, and
  open balls of radius `R`.

## Source correspondence

* `main.tex` (`arXiv:2108.02844`):
  * Section 3 opening and `\label{for}` (lines 621–702): `upperHalfSpaceDilation`,
    `upperHalfSpaceTranslation`, `upperHalfSpaceAN`, `upperHalfSpaceIwasawaIsom`,
    `upperHalfSpaceIwasawaIsom_eq_translation_mul_dilation`,
    `existsUnique_mem_upperHalfSpaceAN_apply_basePoint`, `instGroupUpperHalfSpace`,
    `instLieGroupUpperHalfSpace`, `isLeftInvariantMetric_upperHalfSpace`.
  * Proposition 2 (`\label{norad}`,
    lines 704–822): `coe_conj_upperHalfSpace`, `tangentSpaceCastModel_adjointMap_upperHalfSpace`,
    `norm_adjointMap_upperHalfSpace`, `mem_closedBall_one_upperHalfSpace_iff`,
    `mem_sphere_one_upperHalfSpace_iff`, `mem_ball_one_upperHalfSpace_iff`, `verticalPoint`,
    `dist_one_verticalPoint`, `adjointNorm_le_of_mem_closedBall`,
    `supAdjointNorm_closedBall_upperHalfSpace`, `supAdjointNorm_sphere_upperHalfSpace`,
    `supAdjointNorm_ball_upperHalfSpace`.
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2108_02844

section IwasawaLieGroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### 1. Iwasawa `AN` isometries and Lie group structure on `UpperHalfSpace E` -/

/-- Hyperbolic dilation `a_s(x, y) = (s • x, s * y)` for `s > 0`. -/
def upperHalfSpaceDilation (s : ℝ) (hs : 0 < s) :
    Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E) :=
  UpperHalfSpace.similarity s hs (.refl ℝ E) 0

theorem upperHalfSpaceDilation_def (s : ℝ) (hs : 0 < s) :
    upperHalfSpaceDilation (E := E) s hs = UpperHalfSpace.similarity s hs (.refl ℝ E) 0 := by
  rfl

@[simp]
theorem coe_upperHalfSpaceDilation_apply (s : ℝ) (hs : 0 < s) (x : UpperHalfSpace E) :
    (upperHalfSpaceDilation s hs x : WithLp 2 (E × ℝ)) =
      WithLp.toLp 2 (s • (x : WithLp 2 (E × ℝ)).fst, s * UpperHalfSpace.height x) := by
  simp [upperHalfSpaceDilation_def]

@[simp]
theorem height_upperHalfSpaceDilation_apply (s : ℝ) (hs : 0 < s) (x : UpperHalfSpace E) :
    UpperHalfSpace.height (upperHalfSpaceDilation s hs x) = s * UpperHalfSpace.height x := by
  simp [upperHalfSpaceDilation_def]

@[simp]
theorem upperHalfSpaceDilation_one : upperHalfSpaceDilation (E := E) 1 one_pos = 1 := by
  simp [upperHalfSpaceDilation_def]

/-- Composition law for hyperbolic dilations: `a_s ∘ a_t = a_{s * t}`. -/
theorem upperHalfSpaceDilation_mul (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    upperHalfSpaceDilation (E := E) s hs * upperHalfSpaceDilation t ht =
      upperHalfSpaceDilation (s * t) (mul_pos hs ht) := by
  simp [upperHalfSpaceDilation_def]

/-- Horizontal translation `n_t(x, y) = (x + t, y)`. -/
def upperHalfSpaceTranslation (t : E) :
    Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E) :=
  UpperHalfSpace.similarity 1 one_pos (.refl ℝ E) t

theorem upperHalfSpaceTranslation_def (t : E) :
    upperHalfSpaceTranslation t = UpperHalfSpace.similarity 1 one_pos (.refl ℝ E) t := by
  rfl

@[simp]
theorem coe_upperHalfSpaceTranslation_apply (t : E) (x : UpperHalfSpace E) :
    (upperHalfSpaceTranslation t x : WithLp 2 (E × ℝ)) =
      WithLp.toLp 2 ((x : WithLp 2 (E × ℝ)).fst + t, UpperHalfSpace.height x) := by
  simp [upperHalfSpaceTranslation_def]

@[simp]
theorem height_upperHalfSpaceTranslation_apply (t : E) (x : UpperHalfSpace E) :
    UpperHalfSpace.height (upperHalfSpaceTranslation t x) = UpperHalfSpace.height x := by
  simp [upperHalfSpaceTranslation_def]

@[simp]
theorem upperHalfSpaceTranslation_zero : upperHalfSpaceTranslation (0 : E) = 1 := by
  simp [upperHalfSpaceTranslation_def]

/-- Composition law for horizontal translations: `n_{t₁ + t₂} = n_{t₁} ∘ n_{t₂}`. -/
theorem upperHalfSpaceTranslation_add (t₁ t₂ : E) :
    upperHalfSpaceTranslation (t₁ + t₂) =
      upperHalfSpaceTranslation t₁ * upperHalfSpaceTranslation t₂ := by
  simp [upperHalfSpaceTranslation_def, add_comm]

/-- Normalizing dilation-translation product `a_s ∘ n_t` as a similarity on `UpperHalfSpace E`. -/
theorem upperHalfSpaceDilation_mul_translation (s : ℝ) (hs : 0 < s) (t : E) :
    upperHalfSpaceDilation s hs * upperHalfSpaceTranslation t =
      UpperHalfSpace.similarity s hs (.refl ℝ E) (s • t) := by
  simp [upperHalfSpaceDilation_def, upperHalfSpaceTranslation_def]

/-- Normalizing translation-dilation product `n_t ∘ a_s` as a similarity on `UpperHalfSpace E`. -/
theorem upperHalfSpaceTranslation_mul_dilation (t : E) (s : ℝ) (hs : 0 < s) :
    upperHalfSpaceTranslation t * upperHalfSpaceDilation s hs =
      UpperHalfSpace.similarity s hs (.refl ℝ E) t := by
  simp [upperHalfSpaceDilation_def, upperHalfSpaceTranslation_def]

variable (E) in
/-- The Iwasawa subgroup `G = AN = {a_s ∘ n_t | s > 0, t ∈ E}` of the hyperbolic isometry
group. -/
def upperHalfSpaceAN :
    Subgroup (Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)) where
  carrier := {g | ∃ (s : ℝ) (hs : 0 < s) (t : E),
    g = upperHalfSpaceDilation s hs * upperHalfSpaceTranslation t}
  one_mem' := ⟨1, one_pos, 0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨s₁, hs₁, t₁, rfl⟩ ⟨s₂, hs₂, t₂, rfl⟩
    refine ⟨s₁ * s₂, mul_pos hs₁ hs₂, s₂⁻¹ • t₁ + t₂, ?_⟩
    rw [upperHalfSpaceDilation_mul_translation, upperHalfSpaceDilation_mul_translation,
      upperHalfSpaceDilation_mul_translation, UpperHalfSpace.similarity_mul_similarity]
    congr 1
    simp [smul_add, mul_smul, hs₂.ne', add_comm]
  inv_mem' := by
    rintro _ ⟨s, hs, t, rfl⟩
    refine ⟨s⁻¹, inv_pos.mpr hs, -(s • t), ?_⟩
    apply RiemannianIsometry.ext
    intro q
    apply UpperHalfSpace.ext_fst_height
    · simp [upperHalfSpaceDilation_def, upperHalfSpaceTranslation_def, smul_neg,
        inv_smul_smul₀ hs.ne']
      rfl
    · simp [upperHalfSpaceDilation_def, upperHalfSpaceTranslation_def]

@[simp]
theorem mem_upperHalfSpaceAN_iff {g : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)} :
    g ∈ upperHalfSpaceAN E ↔
      ∃ (s : ℝ) (hs : 0 < s) (t : E),
        g = upperHalfSpaceDilation s hs * upperHalfSpaceTranslation t := by
  rfl

/-- The Iwasawa isometry `g_p = n_{p.fst} ∘ a_{height p}` sending `(0, 1)` to `p`. -/
def upperHalfSpaceIwasawaIsom (p : UpperHalfSpace E) :
    Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E) :=
  UpperHalfSpace.similarity (UpperHalfSpace.height p) (UpperHalfSpace.height_pos p) (.refl ℝ E)
    (p : WithLp 2 (E × ℝ)).fst

theorem upperHalfSpaceIwasawaIsom_def (p : UpperHalfSpace E) :
    upperHalfSpaceIwasawaIsom p =
      UpperHalfSpace.similarity (UpperHalfSpace.height p) (UpperHalfSpace.height_pos p)
        (.refl ℝ E) (p : WithLp 2 (E × ℝ)).fst := by
  rfl

@[simp]
theorem coe_upperHalfSpaceIwasawaIsom_apply (p q : UpperHalfSpace E) :
    (upperHalfSpaceIwasawaIsom p q : WithLp 2 (E × ℝ)) =
      WithLp.toLp 2
        (UpperHalfSpace.height p • (q : WithLp 2 (E × ℝ)).fst + (p : WithLp 2 (E × ℝ)).fst,
          UpperHalfSpace.height p * UpperHalfSpace.height q) := by
  simp [upperHalfSpaceIwasawaIsom_def]

@[simp]
theorem height_upperHalfSpaceIwasawaIsom_apply (p q : UpperHalfSpace E) :
    UpperHalfSpace.height (upperHalfSpaceIwasawaIsom p q) =
      UpperHalfSpace.height p * UpperHalfSpace.height q := by
  simp [upperHalfSpaceIwasawaIsom_def]

/-- Iwasawa factorization of `g_p` into horizontal translation and dilation:
`g_p = n_{p.fst} ∘ a_{height p}`. -/
theorem upperHalfSpaceIwasawaIsom_eq_translation_mul_dilation (p : UpperHalfSpace E) :
    upperHalfSpaceIwasawaIsom p =
      upperHalfSpaceTranslation (p : WithLp 2 (E × ℝ)).fst *
        upperHalfSpaceDilation (UpperHalfSpace.height p) (UpperHalfSpace.height_pos p) := by
  rw [upperHalfSpaceTranslation_mul_dilation, upperHalfSpaceIwasawaIsom_def]

/-- Membership decomposition of `g_p` in `AN`: `g_p = a_{height p} ∘ n_{(height p)⁻¹ • p.fst}`. -/
theorem upperHalfSpaceIwasawaIsom_eq_dilation_mul_translation (p : UpperHalfSpace E) :
    upperHalfSpaceIwasawaIsom p =
      upperHalfSpaceDilation (UpperHalfSpace.height p) (UpperHalfSpace.height_pos p) *
        upperHalfSpaceTranslation ((UpperHalfSpace.height p)⁻¹ • (p : WithLp 2 (E × ℝ)).fst) := by
  rw [upperHalfSpaceDilation_mul_translation, upperHalfSpaceIwasawaIsom_def]
  congr 1
  rw [smul_inv_smul₀ (UpperHalfSpace.height_pos p).ne']

/-- Every Iwasawa isometry `upperHalfSpaceIwasawaIsom p` belongs to `upperHalfSpaceAN E`. -/
theorem upperHalfSpaceIwasawaIsom_mem_an (p : UpperHalfSpace E) :
    upperHalfSpaceIwasawaIsom p ∈ upperHalfSpaceAN E :=
  ⟨UpperHalfSpace.height p, UpperHalfSpace.height_pos p,
    (UpperHalfSpace.height p)⁻¹ • (p : WithLp 2 (E × ℝ)).fst,
    upperHalfSpaceIwasawaIsom_eq_dilation_mul_translation p⟩

/-- `g_p` sends the base point `(0, 1)` to `p`. -/
@[simp]
theorem upperHalfSpaceIwasawaIsom_basePoint (p : UpperHalfSpace E) :
    upperHalfSpaceIwasawaIsom p upperHalfSpaceBasePoint = p := by
  apply UpperHalfSpace.ext_fst_height
  · simp [coe_upperHalfSpaceBasePoint]
  · simp [height_upperHalfSpaceBasePoint]

/-- Uniqueness of `g_p` in `AN`: any `g ∈ AN` sending `(0, 1)` to `p` equals
`upperHalfSpaceIwasawaIsom p`. -/
theorem eq_upperHalfSpaceIwasawaIsom_of_mem_an
    {g : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)} (hg : g ∈ upperHalfSpaceAN E)
    {p : UpperHalfSpace E} (hp : g upperHalfSpaceBasePoint = p) :
    g = upperHalfSpaceIwasawaIsom p := by
  rcases hg with ⟨s, hs, t, rfl⟩
  rw [upperHalfSpaceDilation_mul_translation] at hp ⊢
  have hs_eq : s = UpperHalfSpace.height p := by
    have h := congrArg UpperHalfSpace.height hp
    simpa [height_upperHalfSpaceBasePoint] using h
  have ht_eq : s • t = (p : WithLp 2 (E × ℝ)).fst := by
    have h := congrArg (fun q : UpperHalfSpace E ↦ (q : WithLp 2 (E × ℝ)).fst) hp
    simpa [coe_upperHalfSpaceBasePoint] using h
  subst hs_eq
  rw [ht_eq, upperHalfSpaceIwasawaIsom_def]

/-- For every `p ∈ ℍⁿ`, there is a unique `g ∈ AN` sending `(0, 1)` to `p`. -/
theorem existsUnique_mem_upperHalfSpaceAN_apply_basePoint (p : UpperHalfSpace E) :
    ∃! g : Isom 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E),
      g ∈ upperHalfSpaceAN E ∧ g upperHalfSpaceBasePoint = p := by
  refine ⟨upperHalfSpaceIwasawaIsom p,
    ⟨upperHalfSpaceIwasawaIsom_mem_an p, upperHalfSpaceIwasawaIsom_basePoint p⟩, ?_⟩
  rintro g ⟨hg, hp⟩
  exact eq_upperHalfSpaceIwasawaIsom_of_mem_an hg hp

/-- Scoped Iwasawa group structure on `UpperHalfSpace E` with neutral element `(0, 1)` and product
`p * q = g_p(q) = (g_p ∘ g_q)(0, 1)`. -/
scoped instance instGroupUpperHalfSpace : Group (UpperHalfSpace E) where
  one := upperHalfSpaceBasePoint
  mul p q := upperHalfSpaceIwasawaIsom p q
  inv p := UpperHalfSpace.mk
    (WithLp.toLp 2
      (-(UpperHalfSpace.height p)⁻¹ • (p : WithLp 2 (E × ℝ)).fst, (UpperHalfSpace.height p)⁻¹))
    (inv_pos.mpr (UpperHalfSpace.height_pos p))
  mul_assoc p q r := by
    change upperHalfSpaceIwasawaIsom (upperHalfSpaceIwasawaIsom p q) r =
      upperHalfSpaceIwasawaIsom p (upperHalfSpaceIwasawaIsom q r)
    apply UpperHalfSpace.ext_fst_height
    · simp [smul_add, mul_smul, add_assoc]
    · simp [mul_assoc]
  one_mul p := by
    change upperHalfSpaceIwasawaIsom upperHalfSpaceBasePoint p = p
    apply UpperHalfSpace.ext_fst_height
    · simp [coe_upperHalfSpaceBasePoint, height_upperHalfSpaceBasePoint]
    · simp [height_upperHalfSpaceBasePoint]
  mul_one p := upperHalfSpaceIwasawaIsom_basePoint p
  inv_mul_cancel p := by
    have hp : UpperHalfSpace.height p ≠ 0 := (UpperHalfSpace.height_pos p).ne'
    set q := UpperHalfSpace.mk
      (WithLp.toLp 2
        (-(UpperHalfSpace.height p)⁻¹ • (p : WithLp 2 (E × ℝ)).fst, (UpperHalfSpace.height p)⁻¹))
      (inv_pos.mpr (UpperHalfSpace.height_pos p))
    change upperHalfSpaceIwasawaIsom q p = upperHalfSpaceBasePoint
    apply UpperHalfSpace.ext_fst_height
    · simp [q, coe_upperHalfSpaceBasePoint, inv_mul_cancel₀ hp]
    · simp [q, height_upperHalfSpaceBasePoint, inv_mul_cancel₀ hp]

theorem one_upperHalfSpace_def : (1 : UpperHalfSpace E) = upperHalfSpaceBasePoint := by
  rfl

/-- Ambient coordinates of the neutral element `1 = (0, 1)` in `UpperHalfSpace E`. -/
theorem coe_one_upperHalfSpace :
    ((1 : UpperHalfSpace E) : WithLp 2 (E × ℝ)) = WithLp.toLp 2 (0, 1) :=
  coe_upperHalfSpaceBasePoint

@[simp]
theorem fst_one_upperHalfSpace : ((1 : UpperHalfSpace E) : WithLp 2 (E × ℝ)).fst = 0 := by
  rw [coe_one_upperHalfSpace]
  rfl

@[simp]
theorem height_one_upperHalfSpace : UpperHalfSpace.height (1 : UpperHalfSpace E) = 1 :=
  height_upperHalfSpaceBasePoint

theorem mul_upperHalfSpace_def (p q : UpperHalfSpace E) :
    p * q = upperHalfSpaceIwasawaIsom p q := by
  rfl

/-- Compatibility of the Iwasawa group product with `p · q = (g_p ∘ g_q)(0, 1)`. -/
theorem mul_upperHalfSpace_eq_comp_basePoint (p q : UpperHalfSpace E) :
    p * q =
      (upperHalfSpaceIwasawaIsom p * upperHalfSpaceIwasawaIsom q) upperHalfSpaceBasePoint := by
  rw [RiemannianIsometry.mul_apply, upperHalfSpaceIwasawaIsom_basePoint, mul_upperHalfSpace_def]

/-- Ambient coordinates of the Iwasawa group product `p * q` in `UpperHalfSpace E`. -/
theorem coe_mul_upperHalfSpace (p q : UpperHalfSpace E) :
    ((p * q : UpperHalfSpace E) : WithLp 2 (E × ℝ)) =
      WithLp.toLp 2
        (UpperHalfSpace.height p • (q : WithLp 2 (E × ℝ)).fst + (p : WithLp 2 (E × ℝ)).fst,
          UpperHalfSpace.height p * UpperHalfSpace.height q) :=
  coe_upperHalfSpaceIwasawaIsom_apply p q

@[simp]
theorem fst_mul_upperHalfSpace (p q : UpperHalfSpace E) :
    ((p * q : UpperHalfSpace E) : WithLp 2 (E × ℝ)).fst =
      UpperHalfSpace.height p • (q : WithLp 2 (E × ℝ)).fst + (p : WithLp 2 (E × ℝ)).fst := by
  rw [coe_mul_upperHalfSpace]
  rfl

@[simp]
theorem height_mul_upperHalfSpace (p q : UpperHalfSpace E) :
    UpperHalfSpace.height (p * q) = UpperHalfSpace.height p * UpperHalfSpace.height q :=
  height_upperHalfSpaceIwasawaIsom_apply p q

/-- Ambient coordinates of the Iwasawa group inverse `p⁻¹` in `UpperHalfSpace E`. -/
theorem coe_inv_upperHalfSpace (p : UpperHalfSpace E) :
    ((p⁻¹ : UpperHalfSpace E) : WithLp 2 (E × ℝ)) =
      WithLp.toLp 2
        (-(UpperHalfSpace.height p)⁻¹ • (p : WithLp 2 (E × ℝ)).fst,
          (UpperHalfSpace.height p)⁻¹) :=
  UpperHalfSpace.coe_mk _ _

@[simp]
theorem fst_inv_upperHalfSpace (p : UpperHalfSpace E) :
    ((p⁻¹ : UpperHalfSpace E) : WithLp 2 (E × ℝ)).fst =
      -(UpperHalfSpace.height p)⁻¹ • (p : WithLp 2 (E × ℝ)).fst := by
  rw [coe_inv_upperHalfSpace]
  rfl

@[simp]
theorem height_inv_upperHalfSpace (p : UpperHalfSpace E) :
    UpperHalfSpace.height p⁻¹ = (UpperHalfSpace.height p)⁻¹ :=
  UpperHalfSpace.height_mk _ _

@[simp]
theorem upperHalfSpaceIwasawaIsom_one : upperHalfSpaceIwasawaIsom (1 : UpperHalfSpace E) = 1 := by
  simp [upperHalfSpaceIwasawaIsom_def]

/-- Homomorphism property `g_{p * q} = g_p * g_q` of the Iwasawa isometry assignment. -/
theorem upperHalfSpaceIwasawaIsom_mul (p q : UpperHalfSpace E) :
    upperHalfSpaceIwasawaIsom (p * q) =
      upperHalfSpaceIwasawaIsom p * upperHalfSpaceIwasawaIsom q := by
  rw [upperHalfSpaceIwasawaIsom_def, upperHalfSpaceIwasawaIsom_def, upperHalfSpaceIwasawaIsom_def,
    UpperHalfSpace.similarity_mul_similarity]
  congr 1 <;> simp

/-- Inversion compatibility `g_{p⁻¹} = (g_p)⁻¹` of the Iwasawa isometry assignment. -/
theorem upperHalfSpaceIwasawaIsom_inv (p : UpperHalfSpace E) :
    upperHalfSpaceIwasawaIsom p⁻¹ = (upperHalfSpaceIwasawaIsom p)⁻¹ := by
  apply RiemannianIsometry.ext
  intro q
  apply UpperHalfSpace.ext_fst_height
  · simp [upperHalfSpaceIwasawaIsom_def]
    rfl
  · simp [upperHalfSpaceIwasawaIsom_def]

/-- Scoped Lie group structure on `UpperHalfSpace E`. -/
scoped instance instLieGroupUpperHalfSpace {n : ℕ∞ω} :
    LieGroup 𝓘(ℝ, WithLp 2 (E × ℝ)) n (UpperHalfSpace E) where
  contMDiff_mul := by
    rw [← UpperHalfSpace.contMDiff_coe_comp_iff]
    set mulAmbient : WithLp 2 (E × ℝ) × WithLp 2 (E × ℝ) → WithLp 2 (E × ℝ) :=
      fun uv ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
        (WithLp.sndL 2 ℝ E ℝ uv.1 • WithLp.fstL 2 ℝ E ℝ uv.2 + WithLp.fstL 2 ℝ E ℝ uv.1,
          WithLp.sndL 2 ℝ E ℝ uv.1 * WithLp.sndL 2 ℝ E ℝ uv.2)
    have hmul_smooth : ContDiff ℝ n mulAmbient :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp <|
        ((((WithLp.sndL 2 ℝ E ℝ).contDiff.comp contDiff_fst).smul
            ((WithLp.fstL 2 ℝ E ℝ).contDiff.comp contDiff_snd)).add
          ((WithLp.fstL 2 ℝ E ℝ).contDiff.comp contDiff_fst)).prodMk
        (((WithLp.sndL 2 ℝ E ℝ).contDiff.comp contDiff_fst).mul
          ((WithLp.sndL 2 ℝ E ℝ).contDiff.comp contDiff_snd))
    have hc : ContMDiff
        (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, WithLp 2 (E × ℝ)))
        𝓘(ℝ, WithLp 2 (E × ℝ) × WithLp 2 (E × ℝ)) n
        (fun pq : UpperHalfSpace E × UpperHalfSpace E ↦
          ((pq.1 : WithLp 2 (E × ℝ)), (pq.2 : WithLp 2 (E × ℝ)))) :=
      ((UpperHalfSpace.contMDiff_coe.of_le le_top).comp contMDiff_fst).prodMk_space
        ((UpperHalfSpace.contMDiff_coe.of_le le_top).comp contMDiff_snd)
    have heq : (UpperHalfSpace.coe ∘ fun pq : UpperHalfSpace E × UpperHalfSpace E ↦ pq.1 * pq.2) =
        mulAmbient ∘ fun pq ↦ ((pq.1 : WithLp 2 (E × ℝ)), (pq.2 : WithLp 2 (E × ℝ))) := by
      ext pq
      simp only [Function.comp_apply, coe_mul_upperHalfSpace, mulAmbient,
        ← UpperHalfSpace.snd_coe]
      rfl
    rw [heq]
    exact hmul_smooth.contMDiff.comp hc
  contMDiff_inv := by
    rw [← UpperHalfSpace.contMDiff_coe_comp_iff]
    set invAmbient : WithLp 2 (E × ℝ) → WithLp 2 (E × ℝ) :=
      fun u ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
        (-(WithLp.sndL 2 ℝ E ℝ u)⁻¹ • WithLp.fstL 2 ℝ E ℝ u, (WithLp.sndL 2 ℝ E ℝ u)⁻¹)
    have hinv_at : ∀ p : UpperHalfSpace E, ContDiffAt ℝ n invAmbient (p : WithLp 2 (E × ℝ)) := by
      intro p
      have hp : WithLp.sndL 2 ℝ E ℝ (p : WithLp 2 (E × ℝ)) ≠ 0 := by
        change (p : WithLp 2 (E × ℝ)).snd ≠ 0
        rw [UpperHalfSpace.snd_coe]
        exact (UpperHalfSpace.height_pos p).ne'
      have hsnd_inv : ContDiffAt ℝ n (fun u : WithLp 2 (E × ℝ) ↦ (WithLp.sndL 2 ℝ E ℝ u)⁻¹)
          (p : WithLp 2 (E × ℝ)) :=
        (WithLp.sndL 2 ℝ E ℝ).contDiff.contDiffAt.inv hp
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.contDiffAt.comp _
        ((hsnd_inv.neg.smul (WithLp.fstL 2 ℝ E ℝ).contDiff.contDiffAt).prodMk hsnd_inv)
    have heq : (UpperHalfSpace.coe ∘ fun p : UpperHalfSpace E ↦ p⁻¹) =
        invAmbient ∘ UpperHalfSpace.coe := by
      ext p
      simp only [Function.comp_apply, coe_inv_upperHalfSpace, invAmbient,
        ← UpperHalfSpace.snd_coe]
      rfl
    rw [heq]
    exact fun p ↦ (hinv_at p).contMDiffAt.comp p ((UpperHalfSpace.contMDiff_coe.of_le le_top) p)

/-- The hyperbolic metric on `UpperHalfSpace E` is left-invariant with respect to the Iwasawa
group structure. -/
theorem isLeftInvariantMetric_upperHalfSpace :
    IsLeftInvariantMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E) := by
  apply isLeftInvariantMetric_of_inner_eq_mfderiv_inv_mul
  intro g u v
  have hfun : (g⁻¹ * · : UpperHalfSpace E → UpperHalfSpace E) =
      ⇑(upperHalfSpaceIwasawaIsom g⁻¹) :=
    funext (mul_upperHalfSpace_def g⁻¹)
  rw [hfun]
  exact (RiemannianIsometry.inner_mfderiv (upperHalfSpaceIwasawaIsom g⁻¹) g u v).symm

/-- Every tangent two-plane of `UpperHalfSpace E` has sectional curvature `-1`. -/
theorem sectionalCurvature_upperHalfSpace_eq_neg_one [FiniteDimensional ℝ E]
    (g : UpperHalfSpace E) (u v : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) g)
    (huv : LinearIndependent ℝ ![u, v]) :
    (leviCivitaConnection 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, WithLp 2 (E × ℝ))) g u v = -1 :=
  (UpperHalfSpace.hasConstantSectionalCurvature.hasSectionalCurvatureAt g).sectionalCurvature_eq
    u v huv

/-- Every tangent two-plane of `UpperHalfSpace E` has strictly negative sectional curvature. -/
theorem sectionalCurvature_upperHalfSpace_neg [FiniteDimensional ℝ E]
    (g : UpperHalfSpace E) (u v : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) g)
    (huv : LinearIndependent ℝ ![u, v]) :
    (leviCivitaConnection 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, WithLp 2 (E × ℝ))) g u v < 0 := by
  rw [sectionalCurvature_upperHalfSpace_eq_neg_one g u v huv]
  norm_num

/-! ### 2. Conjugation, adjoint representation, and operator norms -/

private theorem withLp_prod_ext {u v : WithLp 2 (E × ℝ)} (h1 : u.fst = v.fst)
    (h2 : u.snd = v.snd) : u = v :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).injective (Prod.ext h1 h2)

/-- Horizontal coordinate of the group conjugate `p * q * p⁻¹` in `UpperHalfSpace E`. -/
theorem fst_conj_upperHalfSpace (p q : UpperHalfSpace E) :
    ((p * q * p⁻¹ : UpperHalfSpace E) : WithLp 2 (E × ℝ)).fst =
      UpperHalfSpace.height p • (q : WithLp 2 (E × ℝ)).fst +
        (1 - UpperHalfSpace.height q) • (p : WithLp 2 (E × ℝ)).fst := by
  have hp : UpperHalfSpace.height p ≠ 0 := (UpperHalfSpace.height_pos p).ne'
  simp only [fst_mul_upperHalfSpace, fst_inv_upperHalfSpace, height_mul_upperHalfSpace]
  rw [neg_smul, smul_neg, mul_comm (UpperHalfSpace.height p) (UpperHalfSpace.height q),
    mul_smul, smul_inv_smul₀ hp, sub_smul, one_smul]
  abel

/-- Height coordinate of the group conjugate `p * q * p⁻¹` in `UpperHalfSpace E`. -/
theorem height_conj_upperHalfSpace (p q : UpperHalfSpace E) :
    UpperHalfSpace.height (p * q * p⁻¹) = UpperHalfSpace.height q := by
  have hp : UpperHalfSpace.height p ≠ 0 := (UpperHalfSpace.height_pos p).ne'
  rw [height_mul_upperHalfSpace, height_mul_upperHalfSpace, height_inv_upperHalfSpace]
  field_simp [hp]

/-- Explicit conjugation formula in `UpperHalfSpace E`:
`C_{(x, y)}(z, w) = (y • z + (1 - w) • x, w)`. -/
theorem coe_conj_upperHalfSpace (p q : UpperHalfSpace E) :
    ((p * q * p⁻¹ : UpperHalfSpace E) : WithLp 2 (E × ℝ)) =
      WithLp.toLp 2
        (UpperHalfSpace.height p • (q : WithLp 2 (E × ℝ)).fst +
            (1 - UpperHalfSpace.height q) • (p : WithLp 2 (E × ℝ)).fst,
          UpperHalfSpace.height q) := by
  apply withLp_prod_ext
  · rw [fst_conj_upperHalfSpace]
    rfl
  · rw [UpperHalfSpace.snd_coe, height_conj_upperHalfSpace]
    rfl

private def conjLinearPart (p : UpperHalfSpace E) :
    WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
    (((UpperHalfSpace.height p • WithLp.fstL 2 ℝ E ℝ) -
        (WithLp.sndL 2 ℝ E ℝ).smulRight (p : WithLp 2 (E × ℝ)).fst).prod
      (WithLp.sndL 2 ℝ E ℝ))

private theorem conjLinearPart_apply (p : UpperHalfSpace E) (v : WithLp 2 (E × ℝ)) :
    conjLinearPart p v =
      WithLp.toLp 2
        (UpperHalfSpace.height p • v.fst - v.snd • (p : WithLp 2 (E × ℝ)).fst, v.snd) := by
  rfl

/-- Differential `Ad_p = d(C_p)_1` in model coordinates:
`Ad_{(x, y)}(a, b) = (y • a - b • x, b)`. -/
theorem tangentSpaceCastModel_adjointMap_upperHalfSpace (p : UpperHalfSpace E)
    (X : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E)) :
    tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E)
        (adjointMap 𝓘(ℝ, WithLp 2 (E × ℝ)) p X) =
      WithLp.toLp 2
        (UpperHalfSpace.height p •
            (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) X).fst -
          (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) X).snd •
            (p : WithLp 2 (E × ℝ)).fst,
          (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) X).snd) := by
  set A : WithLp 2 (E × ℝ) → WithLp 2 (E × ℝ) :=
    fun zw ↦ conjLinearPart p zw + WithLp.toLp 2 ((p : WithLp 2 (E × ℝ)).fst, 0)
  have hA : HasFDerivAt A (conjLinearPart p) ((1 : UpperHalfSpace E) : WithLp 2 (E × ℝ)) :=
    (conjLinearPart p).hasFDerivAt.add_const _
  have hcomp : UpperHalfSpace.coe ∘
      (TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, WithLp 2 (E × ℝ))) (n := 1) p :
        UpperHalfSpace E → UpperHalfSpace E) =
      A ∘ UpperHalfSpace.coe := by
    ext q
    simp only [Function.comp_apply, TauCeti.Lie.conjDiffeomorph_apply, coe_conj_upperHalfSpace, A,
      conjLinearPart_apply, UpperHalfSpace.snd_coe]
    apply withLp_prod_ext
    · change UpperHalfSpace.height p • (q : WithLp 2 (E × ℝ)).fst +
          (1 - UpperHalfSpace.height q) • (p : WithLp 2 (E × ℝ)).fst =
        (UpperHalfSpace.height p • (q : WithLp 2 (E × ℝ)).fst -
          UpperHalfSpace.height q • (p : WithLp 2 (E × ℝ)).fst) + (p : WithLp 2 (E × ℝ)).fst
      rw [sub_smul, one_smul]
      abel
    · change UpperHalfSpace.height q = UpperHalfSpace.height q + 0
      ring
  have h1 : (TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, WithLp 2 (E × ℝ))) (n := 1) p :
      UpperHalfSpace E → UpperHalfSpace E) 1 = 1 := by
    simp [TauCeti.Lie.conjDiffeomorph_apply]
  have hcast := UpperHalfSpace.tangentSpaceCastModel_mfderiv_apply hA hcomp X
  have heq : ∀ (y : UpperHalfSpace E) (hy : y = 1)
      (w : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) y),
      tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) y w =
        tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) (hy ▸ w) := by
    rintro _ rfl _
    rfl
  have hvec : (h1 ▸ mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ))
      (TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, WithLp 2 (E × ℝ))) (n := 1) p) 1 X :
        TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E)) =
      adjointMap 𝓘(ℝ, WithLp 2 (E × ℝ)) p X := by
    have hcast_eq : ∀ {y : UpperHalfSpace E} (hy : y = 1)
        (w : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) y),
        ((hy ▸ w : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E)) :
          WithLp 2 (E × ℝ)) = (w : WithLp 2 (E × ℝ)) := by
      rintro _ rfl _
      rfl
    change ((h1 ▸ mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ))
        (TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, WithLp 2 (E × ℝ))) (n := 1) p) 1 X :
          TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E)) :
        WithLp 2 (E × ℝ)) =
      (adjointMap 𝓘(ℝ, WithLp 2 (E × ℝ)) p X : WithLp 2 (E × ℝ))
    rw [hcast_eq h1, adjointMap_apply, TauCeti.Lie.adjointContinuousLinearMap_apply]
  rw [← hvec, ← heq _ h1, hcast, conjLinearPart_apply]

/-- Squared Riemannian norm of `Ad_p(X)` at the neutral element `1 = (0, 1)`. -/
theorem norm_sq_adjointMap_upperHalfSpace (p : UpperHalfSpace E)
    (X : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E)) :
    ‖adjointMap 𝓘(ℝ, WithLp 2 (E × ℝ)) p X‖ ^ 2 =
      ‖UpperHalfSpace.height p •
          (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) X).fst -
        (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) X).snd •
          (p : WithLp 2 (E × ℝ)).fst‖ ^ 2 +
        (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) X).snd ^ 2 := by
  rw [UpperHalfSpace.norm_def, height_one_upperHalfSpace, div_one,
    tangentSpaceCastModel_adjointMap_upperHalfSpace, WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- Explicit Riemannian norm formula for the adjoint map at `1 = (0, 1)`:
`‖Ad_{(x, y)}(a, b)‖ = √(‖y • a - b • x‖² + b²)`. -/
theorem norm_adjointMap_upperHalfSpace (p : UpperHalfSpace E)
    (X : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E)) :
    ‖adjointMap 𝓘(ℝ, WithLp 2 (E × ℝ)) p X‖ =
      √(‖UpperHalfSpace.height p •
            (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) X).fst -
          (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) X).snd •
            (p : WithLp 2 (E × ℝ)).fst‖ ^ 2 +
          (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) X).snd ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_adjointMap_upperHalfSpace]

private theorem norm_sq_tangent_one_upperHalfSpace
    (X : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E)) :
    ‖X‖ ^ 2 =
      ‖(tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) X).fst‖ ^ 2 +
        (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) X).snd ^ 2 := by
  rw [UpperHalfSpace.norm_def, height_one_upperHalfSpace, div_one, WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

private def rightMulLinear (g : UpperHalfSpace E) :
    WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
    ((((WithLp.sndL 2 ℝ E ℝ).smulRight (g : WithLp 2 (E × ℝ)).fst) +
        WithLp.fstL 2 ℝ E ℝ).prod
      ((WithLp.sndL 2 ℝ E ℝ).smulRight (UpperHalfSpace.height g)))

private theorem rightMulLinear_apply (g : UpperHalfSpace E) (v : WithLp 2 (E × ℝ)) :
    rightMulLinear g v =
      WithLp.toLp 2
        (v.snd • (g : WithLp 2 (E × ℝ)).fst + v.fst, v.snd * UpperHalfSpace.height g) := by
  rfl

/-- Relation `R(g) = ‖Ad_{g⁻¹}‖` on `UpperHalfSpace E` via `L_{g⁻¹} ∘ R_g = C_{g⁻¹}`. -/
theorem rightTransNorm_upperHalfSpace_eq_adjointNorm_inv (g : UpperHalfSpace E) :
    rightTransNorm 𝓘(ℝ, WithLp 2 (E × ℝ)) g = adjointNorm 𝓘(ℝ, WithLp 2 (E × ℝ)) g⁻¹ := by
  rw [rightTransNorm_def, adjointNorm_def]
  have hnorm : ∀ X : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E),
      ‖mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) (· * g)
          (1 : UpperHalfSpace E) X‖ =
        ‖adjointMap 𝓘(ℝ, WithLp 2 (E × ℝ)) g⁻¹ X‖ := by
    intro X
    have hA : HasFDerivAt (rightMulLinear g) (rightMulLinear g)
        ((1 : UpperHalfSpace E) : WithLp 2 (E × ℝ)) :=
      (rightMulLinear g).hasFDerivAt
    have hcomp : UpperHalfSpace.coe ∘ (· * g) = rightMulLinear g ∘ UpperHalfSpace.coe := by
      ext q
      simp only [Function.comp_apply, coe_mul_upperHalfSpace, rightMulLinear_apply,
        UpperHalfSpace.snd_coe]
    have hcast := UpperHalfSpace.tangentSpaceCastModel_mfderiv_apply hA hcomp X
    have hg_pos : 0 < UpperHalfSpace.height g := UpperHalfSpace.height_pos g
    have hg_ne : UpperHalfSpace.height g ≠ 0 := hg_pos.ne'
    set a := (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) X).fst
    set b := (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) X).snd
    have hnorm_R :
        ‖mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) (· * g)
            (1 : UpperHalfSpace E) X‖ ^ 2 =
          ‖(UpperHalfSpace.height g)⁻¹ • a -
              b • (-(UpperHalfSpace.height g)⁻¹ • (g : WithLp 2 (E × ℝ)).fst)‖ ^ 2 + b ^ 2 := by
      rw [UpperHalfSpace.norm_def, hcast, rightMulLinear_apply, one_mul, div_pow,
        WithLp.prod_norm_sq_eq_of_L2]
      have hvec_eq : (UpperHalfSpace.height g)⁻¹ • (b • (g : WithLp 2 (E × ℝ)).fst + a) =
          (UpperHalfSpace.height g)⁻¹ • a -
            b • (-(UpperHalfSpace.height g)⁻¹ • (g : WithLp 2 (E × ℝ)).fst) := by
        rw [smul_add, neg_smul, smul_neg, sub_neg_eq_add, smul_comm]
        abel
      have hvec_norm : ‖b • (g : WithLp 2 (E × ℝ)).fst + a‖ ^ 2 / UpperHalfSpace.height g ^ 2 =
          ‖(UpperHalfSpace.height g)⁻¹ • (b • (g : WithLp 2 (E × ℝ)).fst + a)‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hg_pos, mul_pow, inv_pow]
        ring
      have hsnd_norm : ‖b * UpperHalfSpace.height g‖ ^ 2 / UpperHalfSpace.height g ^ 2 = b ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero 2 hg_ne)]
      change (‖b • (g : WithLp 2 (E × ℝ)).fst + a‖ ^ 2 + ‖b * UpperHalfSpace.height g‖ ^ 2) /
          UpperHalfSpace.height g ^ 2 = _
      rw [add_div, hvec_norm, hvec_eq, hsnd_norm]
    have hnorm_Ad : ‖adjointMap 𝓘(ℝ, WithLp 2 (E × ℝ)) g⁻¹ X‖ ^ 2 =
        ‖(UpperHalfSpace.height g)⁻¹ • a -
            b • (-(UpperHalfSpace.height g)⁻¹ • (g : WithLp 2 (E × ℝ)).fst)‖ ^ 2 + b ^ 2 := by
      rw [norm_sq_adjointMap_upperHalfSpace, height_inv_upperHalfSpace, fst_inv_upperHalfSpace]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnorm_R.trans hnorm_Ad.symm)
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _
      (norm_nonneg (adjointMap 𝓘(ℝ, WithLp 2 (E × ℝ)) g⁻¹)) fun X ↦ ?_
    rw [hnorm X]
    exact ContinuousLinearMap.le_opNorm _ X
  · refine ContinuousLinearMap.opNorm_le_bound _
      (norm_nonneg (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) (· * g)
        (1 : UpperHalfSpace E))) fun X ↦ ?_
    rw [← hnorm X]
    exact ContinuousLinearMap.le_opNorm _ X

/-! ### 3. Hyperbolic geodesic distance, vertical geodesic, and Euclidean circle geometry -/

/-- Scoped Riemannian metric-space structure on `UpperHalfSpace E`. -/
@[reducible]
scoped instance instMetricSpaceUpperHalfSpace : MetricSpace (UpperHalfSpace E) :=
  MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)

/-- Completeness of `UpperHalfSpace E` in finite dimension. -/
scoped instance instCompleteSpaceUpperHalfSpace [FiniteDimensional ℝ E] :
    CompleteSpace (UpperHalfSpace E) :=
  UpperHalfSpace.completeSpace_of_riemannianMetric

/-- Hyperbolic distance on `UpperHalfSpace E` coincides with hyperboloid distance under the Cayley
isometry. -/
theorem dist_upperHalfSpace_eq_hyperboloidDist (p q : UpperHalfSpace E) :
    dist p q = Hyperboloid.hyperboloidDist (cayleyToHyperboloid p) (cayleyToHyperboloid q) := by
  rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist 𝓘(ℝ, WithLp 2 (E × ℝ)),
    riemannianEDist_upperHalfSpace_eq_hyperboloidDist,
    ENNReal.toReal_ofReal (Hyperboloid.hyperboloidDist_nonneg _ _)]

/-- General hyperbolic distance formula on `UpperHalfSpace E`:
`cosh(dist p q) - 1 = (‖p.fst - q.fst‖² + (height p - height q)²) / (2 * height p * height q)`. -/
theorem cosh_dist_upperHalfSpace_sub_one (p q : UpperHalfSpace E) :
    Real.cosh (dist p q) - 1 =
      (‖(p : WithLp 2 (E × ℝ)).fst - (q : WithLp 2 (E × ℝ)).fst‖ ^ 2 +
          (UpperHalfSpace.height p - UpperHalfSpace.height q) ^ 2) /
        (2 * UpperHalfSpace.height p * UpperHalfSpace.height q) := by
  rw [dist_upperHalfSpace_eq_hyperboloidDist, cosh_hyperboloidDist_cayley_sub_one]

/-- Exact formula for `cosh(dist 1 p)` from the neutral element `1 = (0, 1)`:
`cosh(dist 1 p) = (‖p.fst‖² + height p² + 1) / (2 * height p)`. -/
theorem cosh_dist_one_upperHalfSpace (p : UpperHalfSpace E) :
    Real.cosh (dist (1 : UpperHalfSpace E) p) =
      (‖(p : WithLp 2 (E × ℝ)).fst‖ ^ 2 + UpperHalfSpace.height p ^ 2 + 1) /
        (2 * UpperHalfSpace.height p) := by
  have hp : UpperHalfSpace.height p ≠ 0 := (UpperHalfSpace.height_pos p).ne'
  have h := cosh_dist_upperHalfSpace_sub_one (1 : UpperHalfSpace E) p
  simp only [fst_one_upperHalfSpace, zero_sub, norm_neg, height_one_upperHalfSpace] at h
  linarith [(show (‖(p : WithLp 2 (E × ℝ)).fst‖ ^ 2 + (1 - UpperHalfSpace.height p) ^ 2) /
        (2 * 1 * UpperHalfSpace.height p) + 1 =
      (‖(p : WithLp 2 (E × ℝ)).fst‖ ^ 2 + UpperHalfSpace.height p ^ 2 + 1) /
        (2 * UpperHalfSpace.height p) by field_simp [hp]; ring)]

private theorem cosh_le_cosh_iff_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.cosh a ≤ Real.cosh b ↔ a ≤ b := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have hea : 1 ≤ Real.exp a := Real.one_le_exp ha
  have heb : 1 ≤ Real.exp b := Real.one_le_exp hb
  have hprod : 0 < Real.exp a * Real.exp b := by positivity
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hexp : Real.exp b < Real.exp a := Real.exp_lt_exp.mpr hlt
    have hgt1 : 1 < Real.exp a * Real.exp b := by nlinarith
    have hdiff : 0 < (Real.exp a + Real.exp (-a)) - (Real.exp b + Real.exp (-b)) := by
      rw [Real.exp_neg, Real.exp_neg]
      have : Real.exp a + (Real.exp a)⁻¹ - (Real.exp b + (Real.exp b)⁻¹) =
          (Real.exp a - Real.exp b) * (Real.exp a * Real.exp b - 1) /
            (Real.exp a * Real.exp b) := by
        field_simp [(Real.exp_pos a).ne', (Real.exp_pos b).ne']
        ring
      rw [this]
      exact div_pos (mul_pos (sub_pos.mpr hexp) (sub_pos.mpr hgt1)) hprod
    linarith
  · intro h
    have hexp : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr h
    have hge1 : 1 ≤ Real.exp a * Real.exp b := by nlinarith
    have hdiff : 0 ≤ (Real.exp b + Real.exp (-b)) - (Real.exp a + Real.exp (-a)) := by
      rw [Real.exp_neg, Real.exp_neg]
      have : Real.exp b + (Real.exp b)⁻¹ - (Real.exp a + (Real.exp a)⁻¹) =
          (Real.exp b - Real.exp a) * (Real.exp a * Real.exp b - 1) /
            (Real.exp a * Real.exp b) := by
        field_simp [(Real.exp_pos a).ne', (Real.exp_pos b).ne']
        ring
      rw [this]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hexp) (sub_nonneg.mpr hge1)) hprod.le
    linarith

private theorem cosh_eq_cosh_iff_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.cosh a = Real.cosh b ↔ a = b :=
  ⟨fun h ↦ le_antisymm ((cosh_le_cosh_iff_of_nonneg ha hb).mp h.le)
    ((cosh_le_cosh_iff_of_nonneg hb ha).mp h.ge), fun h ↦ h ▸ rfl⟩

private theorem cosh_lt_cosh_iff_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.cosh a < Real.cosh b ↔ a < b := by
  rw [← not_le, cosh_le_cosh_iff_of_nonneg hb ha, not_le]

/-- Euclidean ball description of the closed hyperbolic geodesic ball centered at `1 = (0, 1)`
with radius `R ≥ 0`: Euclidean center `(0, cosh R)` and Euclidean radius `sinh R`. -/
theorem mem_closedBall_one_upperHalfSpace_iff {R : ℝ} (hR : 0 ≤ R) {p : UpperHalfSpace E} :
    p ∈ Metric.closedBall (1 : UpperHalfSpace E) R ↔
      ‖(p : WithLp 2 (E × ℝ)).fst‖ ^ 2 + (UpperHalfSpace.height p - Real.cosh R) ^ 2 ≤
        Real.sinh R ^ 2 := by
  have hy : 0 < 2 * UpperHalfSpace.height p := mul_pos zero_lt_two (UpperHalfSpace.height_pos p)
  rw [Metric.mem_closedBall, dist_comm, ← cosh_le_cosh_iff_of_nonneg dist_nonneg hR,
    cosh_dist_one_upperHalfSpace, div_le_iff₀ hy]
  have hid := Real.cosh_sq_sub_sinh_sq R
  constructor <;> intro h <;> nlinarith

/-- Euclidean sphere description of the hyperbolic geodesic sphere centered at `1 = (0, 1)` with
radius `R ≥ 0`. -/
theorem mem_sphere_one_upperHalfSpace_iff {R : ℝ} (hR : 0 ≤ R) {p : UpperHalfSpace E} :
    p ∈ Metric.sphere (1 : UpperHalfSpace E) R ↔
      ‖(p : WithLp 2 (E × ℝ)).fst‖ ^ 2 + (UpperHalfSpace.height p - Real.cosh R) ^ 2 =
        Real.sinh R ^ 2 := by
  have hy : (2 * UpperHalfSpace.height p) ≠ 0 :=
    (mul_pos zero_lt_two (UpperHalfSpace.height_pos p)).ne'
  rw [Metric.mem_sphere, dist_comm, ← cosh_eq_cosh_iff_of_nonneg dist_nonneg hR,
    cosh_dist_one_upperHalfSpace, div_eq_iff hy]
  have hid := Real.cosh_sq_sub_sinh_sq R
  constructor <;> intro h <;> nlinarith

/-- Euclidean ball description of the open hyperbolic geodesic ball centered at `1 = (0, 1)` with
radius `R > 0`. -/
theorem mem_ball_one_upperHalfSpace_iff {R : ℝ} (hR : 0 < R) {p : UpperHalfSpace E} :
    p ∈ Metric.ball (1 : UpperHalfSpace E) R ↔
      ‖(p : WithLp 2 (E × ℝ)).fst‖ ^ 2 + (UpperHalfSpace.height p - Real.cosh R) ^ 2 <
        Real.sinh R ^ 2 := by
  have hy : 0 < 2 * UpperHalfSpace.height p := mul_pos zero_lt_two (UpperHalfSpace.height_pos p)
  rw [Metric.mem_ball, dist_comm, ← cosh_lt_cosh_iff_of_nonneg dist_nonneg hR.le,
    cosh_dist_one_upperHalfSpace, div_lt_iff₀ hy]
  have hid := Real.cosh_sq_sub_sinh_sq R
  constructor <;> intro h <;> nlinarith

/-- Point `γ(t) = (0, e^t)` along the arc-length vertical geodesic through `1 = (0, 1)`. -/
def verticalPoint (t : ℝ) : UpperHalfSpace E :=
  UpperHalfSpace.mk (WithLp.toLp 2 (0, Real.exp t)) (Real.exp_pos t)

omit [InnerProductSpace ℝ E] in
/-- Ambient coordinates of `verticalPoint t = (0, e^t)` in `UpperHalfSpace E`. -/
theorem coe_verticalPoint (t : ℝ) :
    (verticalPoint (E := E) t : WithLp 2 (E × ℝ)) = WithLp.toLp 2 (0, Real.exp t) :=
  UpperHalfSpace.coe_mk _ _

omit [InnerProductSpace ℝ E] in
@[simp]
theorem fst_verticalPoint (t : ℝ) :
    ((verticalPoint (E := E) t : UpperHalfSpace E) : WithLp 2 (E × ℝ)).fst = 0 := by
  rw [coe_verticalPoint]
  rfl

omit [InnerProductSpace ℝ E] in
@[simp]
theorem height_verticalPoint (t : ℝ) :
    UpperHalfSpace.height (verticalPoint (E := E) t) = Real.exp t :=
  UpperHalfSpace.height_mk _ _

@[simp]
theorem verticalPoint_zero : verticalPoint (E := E) 0 = 1 := by
  apply UpperHalfSpace.ext_fst_height <;> simp

/-- Multiplicative homomorphism `verticalPoint (s + t) = verticalPoint s * verticalPoint t`. -/
theorem verticalPoint_add (s t : ℝ) :
    verticalPoint (E := E) (s + t) = verticalPoint s * verticalPoint t := by
  apply UpperHalfSpace.ext_fst_height <;> simp [Real.exp_add]

@[simp]
theorem verticalPoint_inv (t : ℝ) :
    (verticalPoint (E := E) t)⁻¹ = verticalPoint (-t) := by
  apply UpperHalfSpace.ext_fst_height <;> simp [Real.exp_neg]

/-- Inversion symmetry `verticalPoint (-t) = (verticalPoint t)⁻¹`. -/
theorem verticalPoint_neg (t : ℝ) :
    verticalPoint (E := E) (-t) = (verticalPoint t)⁻¹ :=
  (verticalPoint_inv t).symm

/-- Exact distance `d(1, (0, e^t)) = |t|` along the vertical geodesic. -/
@[simp]
theorem dist_one_verticalPoint (t : ℝ) :
    dist (1 : UpperHalfSpace E) (verticalPoint (E := E) t) = |t| := by
  apply (cosh_eq_cosh_iff_of_nonneg dist_nonneg (abs_nonneg t)).mp
  rw [cosh_dist_one_upperHalfSpace, fst_verticalPoint, height_verticalPoint, Real.cosh_abs,
    Real.cosh_eq]
  have hexp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  rw [Real.exp_neg, norm_zero]
  field_simp [hexp]
  ring

/-- Membership of `verticalPoint R` in the geodesic sphere `Metric.sphere 1 R` for `R ≥ 0`. -/
theorem verticalPoint_mem_sphere_one {R : ℝ} (hR : 0 ≤ R) :
    verticalPoint (E := E) R ∈ Metric.sphere (1 : UpperHalfSpace E) R := by
  rw [Metric.mem_sphere, dist_comm, dist_one_verticalPoint, abs_of_nonneg hR]

/-- Membership of `verticalPoint (-R)` in the geodesic sphere `Metric.sphere 1 R` for `R ≥ 0`. -/
theorem verticalPoint_neg_mem_sphere_one {R : ℝ} (hR : 0 ≤ R) :
    verticalPoint (E := E) (-R) ∈ Metric.sphere (1 : UpperHalfSpace E) R := by
  rw [Metric.mem_sphere, dist_comm, dist_one_verticalPoint, abs_neg, abs_of_nonneg hR]

/-- Membership of `verticalPoint R` in the closed geodesic ball `Metric.closedBall 1 R` for
`R ≥ 0`. -/
theorem verticalPoint_mem_closedBall_one {R : ℝ} (hR : 0 ≤ R) :
    verticalPoint (E := E) R ∈ Metric.closedBall (1 : UpperHalfSpace E) R :=
  Metric.sphere_subset_closedBall (verticalPoint_mem_sphere_one hR)

/-- `UpperHalfSpace E` is noncompact since `dist 1 (verticalPoint k) = k` is unbounded. -/
scoped instance instNoncompactSpaceUpperHalfSpace : NoncompactSpace (UpperHalfSpace E) := by
  rw [← not_compactSpace_iff]
  intro hcomp
  have hbdd : Bornology.IsBounded (univ : Set (UpperHalfSpace E)) :=
    hcomp.isCompact_univ.isBounded
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall (1 : UpperHalfSpace E)
  set k : ℕ := Nat.ceil (max C 0) + 1
  have hmem : verticalPoint (E := E) (k : ℝ) ∈ Metric.closedBall (1 : UpperHalfSpace E) C :=
    hC (mem_univ _)
  rw [Metric.mem_closedBall, dist_comm, dist_one_verticalPoint,
    abs_of_nonneg (Nat.cast_nonneg k)] at hmem
  have hgt : C < (k : ℝ) := by
    have h1 : C ≤ max C 0 := le_max_left _ _
    have h2 : max C 0 ≤ Nat.ceil (max C 0) := Nat.le_ceil _
    have h3 : (k : ℝ) = (Nat.ceil (max C 0) : ℝ) + 1 := by simp [k]
    linarith
  linarith

/-! ### 4. Proposition 2: supremum of `‖Ad_g‖` on hyperbolic geodesic balls -/

private theorem exists_norm_eq_one_of_finrank_pos [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ a₀ : E, ‖a₀‖ = 1 :=
  ⟨stdOrthonormalBasis ℝ E ⟨0, hdim⟩, (stdOrthonormalBasis ℝ E).orthonormal.1 ⟨0, hdim⟩⟩

/-- Exact adjoint norm at `verticalPoint t = (0, e^t)` for `t ≥ 0`: `‖Ad_{(0, e^t)}‖ = e^t`. -/
theorem adjointNorm_verticalPoint_of_nonneg [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E) {t : ℝ} (ht : 0 ≤ t) :
    adjointNorm 𝓘(ℝ, WithLp 2 (E × ℝ)) (verticalPoint (E := E) t) = Real.exp t := by
  rw [adjointNorm_def]
  have hr_ge : 1 ≤ Real.exp t := Real.one_le_exp ht
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos t).le fun X ↦ ?_
    have hsq : ‖adjointMap 𝓘(ℝ, WithLp 2 (E × ℝ)) (verticalPoint (E := E) t) X‖ ^ 2 ≤
        (Real.exp t * ‖X‖) ^ 2 := by
      rw [norm_sq_adjointMap_upperHalfSpace, fst_verticalPoint, height_verticalPoint, smul_zero,
        sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t), mul_pow, mul_pow,
        norm_sq_tangent_one_upperHalfSpace]
      have h1 : 1 ≤ Real.exp t ^ 2 := by nlinarith
      nlinarith [sq_nonneg
        (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) X).snd]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  · obtain ⟨a₀, ha₀⟩ := exists_norm_eq_one_of_finrank_pos hdim
    set X₀ : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) :=
      (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E)).symm
        (WithLp.toLp 2 (a₀, 0))
    have hX₀_norm : ‖X₀‖ = 1 := by
      have hsq : ‖X₀‖ ^ 2 = 1 := by
        rw [norm_sq_tangent_one_upperHalfSpace]
        simp [X₀, ha₀]
      nlinarith [norm_nonneg X₀]
    have hadj : ‖adjointMap 𝓘(ℝ, WithLp 2 (E × ℝ)) (verticalPoint (E := E) t) X₀‖ =
        Real.exp t := by
      rw [norm_adjointMap_upperHalfSpace]
      simp [X₀, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t), ha₀,
        Real.sqrt_sq (Real.exp_pos t).le]
    have hle := ContinuousLinearMap.le_opNorm
      (adjointMap 𝓘(ℝ, WithLp 2 (E × ℝ)) (verticalPoint (E := E) t)) X₀
    rw [hadj, hX₀_norm, mul_one] at hle
    exact hle

/-- Exact adjoint norm at `verticalPoint t = (0, e^t)` for `t ≤ 0`: `‖Ad_{(0, e^t)}‖ = 1`. -/
theorem adjointNorm_verticalPoint_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    adjointNorm 𝓘(ℝ, WithLp 2 (E × ℝ)) (verticalPoint (E := E) t) = 1 := by
  rw [adjointNorm_def]
  have hr_le : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦ ?_
    have hsq : ‖adjointMap 𝓘(ℝ, WithLp 2 (E × ℝ)) (verticalPoint (E := E) t) X‖ ^ 2 ≤
        (1 * ‖X‖) ^ 2 := by
      rw [norm_sq_adjointMap_upperHalfSpace, fst_verticalPoint, height_verticalPoint, smul_zero,
        sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t), mul_pow, one_mul,
        norm_sq_tangent_one_upperHalfSpace]
      have h1 : Real.exp t ^ 2 ≤ 1 := by nlinarith [Real.exp_pos t]
      nlinarith [sq_nonneg
        ‖(tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) X).fst‖]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  · set X₀ : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) :=
      (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E)).symm
        (WithLp.toLp 2 (0, 1))
    have hX₀_norm : ‖X₀‖ = 1 := by
      have hsq : ‖X₀‖ ^ 2 = 1 := by
        rw [norm_sq_tangent_one_upperHalfSpace]
        simp [X₀]
      nlinarith [norm_nonneg X₀]
    have hadj : ‖adjointMap 𝓘(ℝ, WithLp 2 (E × ℝ)) (verticalPoint (E := E) t) X₀‖ = 1 := by
      rw [norm_adjointMap_upperHalfSpace]
      simp [X₀]
    have hle := ContinuousLinearMap.le_opNorm
      (adjointMap 𝓘(ℝ, WithLp 2 (E × ℝ)) (verticalPoint (E := E) t)) X₀
    rw [hadj, hX₀_norm, mul_one] at hle
    exact hle

/-- Exact right-translation norm at `verticalPoint t = (0, e^t)` for `t ≥ 0`:
`R(0, e^t) = ‖Ad_{(0, e^{-t})}‖ = 1`. -/
theorem rightTransNorm_verticalPoint_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    rightTransNorm 𝓘(ℝ, WithLp 2 (E × ℝ)) (verticalPoint (E := E) t) = 1 := by
  rw [rightTransNorm_upperHalfSpace_eq_adjointNorm_inv, verticalPoint_inv]
  exact adjointNorm_verticalPoint_of_nonpos (neg_nonpos.mpr ht)

/-- Pointwise upper bound on `‖Ad_p‖` across the closed geodesic ball `closedBall 1 R`. -/
theorem adjointNorm_le_of_mem_closedBall {R : ℝ} (hR : 0 ≤ R) {p : UpperHalfSpace E}
    (hp : p ∈ Metric.closedBall (1 : UpperHalfSpace E) R) :
    adjointNorm 𝓘(ℝ, WithLp 2 (E × ℝ)) p ≤ Real.cosh R + Real.sinh R := by
  rw [Real.cosh_add_sinh, adjointNorm_def]
  set r := Real.exp R
  set y := UpperHalfSpace.height p
  set s := ‖(p : WithLp 2 (E × ℝ)).fst‖
  have hr_pos : 0 < r := Real.exp_pos R
  have hr_ge : 1 ≤ r := Real.one_le_exp hR
  have hy_pos : 0 < y := UpperHalfSpace.height_pos p
  have hs_nonneg : 0 ≤ s := norm_nonneg _
  have hball := (mem_closedBall_one_upperHalfSpace_iff hR).mp hp
  have hsinh_nonneg : 0 ≤ Real.sinh R := Real.sinh_nonneg_iff.mpr hR
  have hy_le_r : y ≤ r := by
    have hsq : (y - Real.cosh R) ^ 2 ≤ Real.sinh R ^ 2 := by nlinarith [sq_nonneg s]
    have hle := (abs_le_of_sq_le_sq' hsq hsinh_nonneg).2
    have hexp := Real.cosh_add_sinh R
    linarith
  have hquad : s ^ 2 + y ^ 2 + 1 ≤ y * (r + r⁻¹) := by
    have hcosh : Real.cosh (dist (1 : UpperHalfSpace E) p) ≤ Real.cosh R :=
      (cosh_le_cosh_iff_of_nonneg dist_nonneg hR).mpr (by rwa [dist_comm, ← Metric.mem_closedBall])
    rw [cosh_dist_one_upperHalfSpace, Real.cosh_eq, Real.exp_neg,
      div_le_div_iff₀ (by positivity) zero_lt_two] at hcosh
    change (s ^ 2 + y ^ 2 + 1) * 2 ≤ (r + r⁻¹) * (2 * y) at hcosh
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ hr_pos.le fun X ↦ ?_
  set α := ‖(tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) X).fst‖
  set b := (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) X).snd
  set β := |b|
  have hα : 0 ≤ α := norm_nonneg _
  have hβ : 0 ≤ β := abs_nonneg b
  have htri : ‖y • (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) X).fst -
      b • (p : WithLp 2 (E × ℝ)).fst‖ ≤ y * α + s * β := by
    calc
      ‖y • (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) X).fst -
          b • (p : WithLp 2 (E × ℝ)).fst‖
        ≤ ‖y • (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) X).fst‖ +
            ‖b • (p : WithLp 2 (E × ℝ)).fst‖ := norm_sub_le _ _
      _ = y * α + s * β := by
        simp [α, β, s, norm_smul, Real.norm_eq_abs, abs_of_pos hy_pos, mul_comm]
  have hnorm_adj_le : ‖adjointMap 𝓘(ℝ, WithLp 2 (E × ℝ)) p X‖ ^ 2 ≤
      (y * α + s * β) ^ 2 + β ^ 2 := by
    rw [norm_sq_adjointMap_upperHalfSpace]
    have h1 : ‖y • (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (1 : UpperHalfSpace E) X).fst -
        b • (p : WithLp 2 (E × ℝ)).fst‖ ^ 2 ≤ (y * α + s * β) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : b ^ 2 = β ^ 2 := (sq_abs b).symm
    linarith
  have hmain : (y * α + s * β) ^ 2 + β ^ 2 ≤ r ^ 2 * (α ^ 2 + β ^ 2) := by
    rcases eq_or_lt_of_le hy_le_r with hy_eq_r | hy_lt_r
    · have hs0 : s = 0 := by
        have hrr : r * (r + r⁻¹) = r ^ 2 + 1 := by
          field_simp [hr_pos.ne']
        rw [hy_eq_r] at hquad
        nlinarith [sq_nonneg s]
      have hr2 : 1 ≤ r ^ 2 := by nlinarith
      rw [hy_eq_r, hs0]
      nlinarith [sq_nonneg β, hr2]
    · have hdiff_pos : 0 < r ^ 2 - y ^ 2 := by nlinarith
      have hid : (r ^ 2 - y ^ 2) * (r ^ 2 * (α ^ 2 + β ^ 2) - ((y * α + s * β) ^ 2 + β ^ 2)) =
          ((r ^ 2 - y ^ 2) * α - y * s * β) ^ 2 +
            β ^ 2 * (r ^ 2 * (y * (r + r⁻¹) - s ^ 2 - y ^ 2 - 1) +
              (r - y) * (r ^ 3 - y)) := by
        field_simp [hr_pos.ne']
        ring
      have hr3 : y < r ^ 3 := by
        have : r ≤ r ^ 3 := by nlinarith
        linarith
      have hnonneg : 0 ≤ (r ^ 2 - y ^ 2) *
          (r ^ 2 * (α ^ 2 + β ^ 2) - ((y * α + s * β) ^ 2 + β ^ 2)) := by
        rw [hid]
        have hterm1 : 0 ≤ r ^ 2 * (y * (r + r⁻¹) - s ^ 2 - y ^ 2 - 1) :=
          mul_nonneg (sq_nonneg r) (by linarith)
        have hterm2 : 0 ≤ (r - y) * (r ^ 3 - y) :=
          mul_nonneg (sub_nonneg.mpr hy_lt_r.le) (sub_nonneg.mpr hr3.le)
        exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg β) (add_nonneg hterm1 hterm2))
      have hsub := nonneg_of_mul_nonneg_right hnonneg hdiff_pos
      linarith
  have hsq_X : ‖X‖ ^ 2 = α ^ 2 + β ^ 2 := by
    rw [norm_sq_tangent_one_upperHalfSpace]
    simp [α, β, b, sq_abs]
  have hsq_bound : ‖adjointMap 𝓘(ℝ, WithLp 2 (E × ℝ)) p X‖ ^ 2 ≤ (r * ‖X‖) ^ 2 := by
    rw [mul_pow, hsq_X]
    exact hnorm_adj_le.trans hmain
  exact (abs_le_of_sq_le_sq' hsq_bound (by positivity)).2

/-- On `ℍⁿ` (`n ≥ 2`), the supremum of `‖Ad_g‖` over the closed geodesic ball `B_R` of radius
`R ≥ 0` centered at the neutral element `1 = (0, 1)` equals `cosh R + sinh R`. -/
theorem supAdjointNorm_closedBall_upperHalfSpace [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E) {R : ℝ} (hR : 0 ≤ R) :
    supAdjointNorm 𝓘(ℝ, WithLp 2 (E × ℝ)) (Metric.closedBall (1 : UpperHalfSpace E) R) =
      Real.cosh R + Real.sinh R := by
  rw [supAdjointNorm_def]
  have hmem : verticalPoint (E := E) R ∈ Metric.closedBall (1 : UpperHalfSpace E) R :=
    verticalPoint_mem_closedBall_one hR
  have hbdd : BddAbove (adjointNorm 𝓘(ℝ, WithLp 2 (E × ℝ)) ''
      Metric.closedBall (1 : UpperHalfSpace E) R) :=
    ⟨Real.cosh R + Real.sinh R, by
      rintro _ ⟨p, hp, rfl⟩
      exact adjointNorm_le_of_mem_closedBall hR hp⟩
  apply le_antisymm
  · refine csSup_le ⟨_, Set.mem_image_of_mem _ hmem⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact adjointNorm_le_of_mem_closedBall hR hp
  · calc
      Real.cosh R + Real.sinh R = Real.exp R := Real.cosh_add_sinh R
      _ = adjointNorm 𝓘(ℝ, WithLp 2 (E × ℝ)) (verticalPoint (E := E) R) :=
        (adjointNorm_verticalPoint_of_nonneg hdim hR).symm
      _ ≤ sSup (adjointNorm 𝓘(ℝ, WithLp 2 (E × ℝ)) ''
          Metric.closedBall (1 : UpperHalfSpace E) R) :=
        le_csSup hbdd (Set.mem_image_of_mem _ hmem)

/-- Supremum of `‖Ad_g‖` over the hyperbolic geodesic sphere `sphere 1 R` of radius `R ≥ 0` on
`ℍⁿ` (`n ≥ 2`), equal to `cosh R + sinh R`. -/
theorem supAdjointNorm_sphere_upperHalfSpace [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E) {R : ℝ} (hR : 0 ≤ R) :
    supAdjointNorm 𝓘(ℝ, WithLp 2 (E × ℝ)) (Metric.sphere (1 : UpperHalfSpace E) R) =
      Real.cosh R + Real.sinh R := by
  rw [supAdjointNorm_def]
  have hmem : verticalPoint (E := E) R ∈ Metric.sphere (1 : UpperHalfSpace E) R :=
    verticalPoint_mem_sphere_one hR
  have hbdd : BddAbove (adjointNorm 𝓘(ℝ, WithLp 2 (E × ℝ)) ''
      Metric.sphere (1 : UpperHalfSpace E) R) :=
    ⟨Real.cosh R + Real.sinh R, by
      rintro _ ⟨p, hp, rfl⟩
      exact adjointNorm_le_of_mem_closedBall hR (Metric.sphere_subset_closedBall hp)⟩
  apply le_antisymm
  · refine csSup_le ⟨_, Set.mem_image_of_mem _ hmem⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact adjointNorm_le_of_mem_closedBall hR (Metric.sphere_subset_closedBall hp)
  · calc
      Real.cosh R + Real.sinh R = Real.exp R := Real.cosh_add_sinh R
      _ = adjointNorm 𝓘(ℝ, WithLp 2 (E × ℝ)) (verticalPoint (E := E) R) :=
        (adjointNorm_verticalPoint_of_nonneg hdim hR).symm
      _ ≤ sSup (adjointNorm 𝓘(ℝ, WithLp 2 (E × ℝ)) ''
          Metric.sphere (1 : UpperHalfSpace E) R) :=
        le_csSup hbdd (Set.mem_image_of_mem _ hmem)

/-- Supremum of `‖Ad_g‖` over the open hyperbolic geodesic ball `ball 1 R` of radius `R > 0` on
`ℍⁿ` (`n ≥ 2`), equal to `cosh R + sinh R`. -/
theorem supAdjointNorm_ball_upperHalfSpace [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E) {R : ℝ} (hR : 0 < R) :
    supAdjointNorm 𝓘(ℝ, WithLp 2 (E × ℝ)) (Metric.ball (1 : UpperHalfSpace E) R) =
      Real.cosh R + Real.sinh R := by
  rw [supAdjointNorm_def]
  have h1_mem : (1 : UpperHalfSpace E) ∈ Metric.ball (1 : UpperHalfSpace E) R :=
    Metric.mem_ball_self hR
  have hbdd : BddAbove (adjointNorm 𝓘(ℝ, WithLp 2 (E × ℝ)) ''
      Metric.ball (1 : UpperHalfSpace E) R) :=
    ⟨Real.cosh R + Real.sinh R, by
      rintro _ ⟨p, hp, rfl⟩
      exact adjointNorm_le_of_mem_closedBall hR.le (Metric.ball_subset_closedBall hp)⟩
  apply le_antisymm
  · refine csSup_le ⟨_, Set.mem_image_of_mem _ h1_mem⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact adjointNorm_le_of_mem_closedBall hR.le (Metric.ball_subset_closedBall hp)
  · rw [Real.cosh_add_sinh]
    set seq : ℕ → ℝ := fun k ↦ (1 - 1 / ((k : ℝ) + 2)) * R
    have hseq_nonneg : ∀ k, 0 ≤ seq k := fun k ↦ by
      refine mul_nonneg ?_ hR.le
      rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    have hseq_lt : ∀ k, seq k < R := fun k ↦ by
      have hlt1 : 1 - 1 / ((k : ℝ) + 2) < 1 := sub_lt_self 1 (by positivity)
      nlinarith
    have hseq_le_sup : ∀ k,
        Real.exp (seq k) ≤
          sSup (adjointNorm 𝓘(ℝ, WithLp 2 (E × ℝ)) ''
            Metric.ball (1 : UpperHalfSpace E) R) := by
      intro k
      have hmem : verticalPoint (E := E) (seq k) ∈ Metric.ball (1 : UpperHalfSpace E) R := by
        rw [Metric.mem_ball, dist_comm, dist_one_verticalPoint, abs_of_nonneg (hseq_nonneg k)]
        exact hseq_lt k
      rw [← adjointNorm_verticalPoint_of_nonneg hdim (hseq_nonneg k)]
      exact le_csSup hbdd (Set.mem_image_of_mem _ hmem)
    have htend : Tendsto (fun k ↦ Real.exp (seq k)) atTop (𝓝 (Real.exp R)) := by
      refine (Real.continuous_exp.tendsto R).comp ?_
      have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto seq atTop (𝓝 ((1 - 0) * R)) :=
        (tendsto_const_nhds.sub h0).mul tendsto_const_nhds
      simpa using h1
    exact le_of_tendsto' htend hseq_le_sup

end IwasawaLieGroup

end Papers.arxiv_2108_02844
