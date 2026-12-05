module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-yu Cheng, "Variation of Stratifications
   From Toric GIT", arXiv:2102.02686, https://arxiv.org/abs/2102.02686. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.PolyhedralFan.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Convex.Cone.Face.Lattice
public import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Convex.Cone.Face.Finite

/-!
# Linear Programming on Polyhedral Cones and Projection Indexing

This module formalizes under standard Lean axioms the inner-product, polyhedral-cone,
unit-sphere minimization, and orthogonal-projection indexing results from Sections 2.1 and 2.2 of
Chi-yu Cheng, *Variation of Stratifications From Toric GIT* (`arXiv:2102.02686v1`).

## Mathematical overview

1. **Orthogonal projections, Riesz dual vectors, and polyhedral cones**:
   In a finite-dimensional real inner product space $V$, we formalize the orthogonal projection
   $\mathrm{Proj}_W : V \to W$, the Riesz dual vector $f^* \in V$ satisfying $(v, f^*) = f(v)$,
   hyperplanes $H_f$, closed half-spaces $H_f^+$, supporting hyperplanes, exposed-face equivalence,
   disjoint relative-interior decomposition
   $\sigma = \bigsqcup_{F \preceq \sigma} \mathrm{Relint}(F)$, and the finite candidate set
   $\Lambda^f_\sigma$ of vectors $-\mathrm{Proj}_{\mathrm{Sp}(F)} f^* \in \sigma$.
2. **Cone minimization on the unit sphere**:
   When a linear functional $f$ attains a negative value on a polyhedral cone $\sigma$, $f$ attains
   its minimum on $S \cap \sigma$ at a unique unit vector $s$, determined on its unique carrier face
   $F \preceq \sigma$ ($s \in \mathrm{Relint}(F)$) by
   $s = -\mathrm{Proj}_{\mathrm{Sp}(F)} f^* / \|\mathrm{Proj}_{\mathrm{Sp}(F)} f^*\|$, and realized
   by the unique longest vector in $\Lambda^f_\sigma$.
3. **Projection-equality criterion**:
   If $\mathrm{Proj}_{W_1} v$ and $\mathrm{Proj}_{W_2} v$ are both nonzero and linearly
   dependent (or unconditionally if one is a positive scalar multiple of the other), then they are
   equal and coincide with $\mathrm{Proj}_{W_1 \cap W_2} v$. We also include an explicit
   counterexample on $\mathbb{R}^2$ when one projection vanishes.

## Main declarations

- `Papers.«arxiv-2102.02686».orthProj`, `Papers.«arxiv-2102.02686».rieszDual`,
  `Papers.«arxiv-2102.02686».hyperplane`, `Papers.«arxiv-2102.02686».closedHalfSpace`,
  `Papers.«arxiv-2102.02686».IsSupportingHyperplane`, `Papers.«arxiv-2102.02686».coneMinCandidates`.
- `Papers.«arxiv-2102.02686».existsUnique_coneMin_sphere`,
  `Papers.«arxiv-2102.02686».unique_cone_min`, `Papers.«arxiv-2102.02686».compute_cone_min`,
  `Papers.«arxiv-2102.02686».coneSphereMinimizer`, `Papers.«arxiv-2102.02686».coneMinimizer`.
- `Papers.«arxiv-2102.02686».lem_for_indexing_projections`,
  `Papers.«arxiv-2102.02686».exists_pos_smul_orthProj_iff_eq`,
  `Papers.«arxiv-2102.02686».not_lem_for_indexing_projections_unrestricted`.

## Source correspondence

Source: `main.tex` (`arXiv:2102.02686v1`).
- Section 2.1 (`\label{Notations}`, `\label{Pythagorean}`, `\label{normal_vector}`,
  `\label{facialdecomposition}`): `norm_add_sq_eq_of_inner_eq_zero`, `orthProj`, `rieszDual`,
  `hyperplane`, `closedHalfSpace`, `IsSupportingHyperplane`, `facial_decomposition_union`,
  `facial_decomposition_pairwise_disjoint`, `coneMinCandidates`.
- Section 2.2, Theorem 2.1 (`\label{unique_cone_min}`): `existsUnique_coneMin_sphere`,
  `orthProj_rieszDual_eq_apply_smul_of_mem_intrinsicInterior`, `unique_cone_min`.
- Section 2.2, Corollary 2.2 (`\label{compute_cone_min}`): `compute_cone_min`, `coneMinimizer`.
- Section 2.2, Lemma 2.4 (`\label{lem_for_indexing_projections}`): `lem_for_indexing_projections`,
  `exists_pos_smul_orthProj_iff_eq`, `not_lem_for_indexing_projections_unrestricted`.

## Formalization notes

See `README.md#formalization-notes` for Lemma 2.4 (`\label{lem_for_indexing_projections}`),
formalized here both under the nonzero-projection condition (`lem_for_indexing_projections`) and in
the unconditional positive-proportionality form used in Section 5
(`exists_pos_smul_orthProj_iff_eq`), alongside the $\mathbb{R}^2$ counterexample when one
projection vanishes (`not_lem_for_indexing_projections_unrestricted`).
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2102_02686

/-! ### 1. Hyperplanes, closed half-spaces, and polyhedral cone faces -/

section HyperplanesAndCones

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The kernel set $H_f = \{v \in V \mid f(v) = 0\}$ associated to a linear functional $f$. -/
def hyperplane (f : Module.Dual ℝ V) : Set V :=
  (LinearMap.ker f : Set V)

/-- Definitional unfolding of `hyperplane`. -/
theorem hyperplane_def (f : Module.Dual ℝ V) : hyperplane f = (LinearMap.ker f : Set V) :=
  rfl

/-- Membership in $H_f$ is equivalent to $f(v) = 0$. -/
@[simp, grind =]
theorem mem_hyperplane_iff {f : Module.Dual ℝ V} {v : V} : v ∈ hyperplane f ↔ f v = 0 :=
  Iff.rfl

/-- The closed half-space $H_f^+ = \{v \in V \mid f(v) \ge 0\}$ defined by a linear functional. -/
def closedHalfSpace (f : Module.Dual ℝ V) : Set V :=
  {v : V | 0 ≤ f v}

/-- Definitional unfolding of `closedHalfSpace`. -/
theorem closedHalfSpace_def (f : Module.Dual ℝ V) : closedHalfSpace f = {v : V | 0 ≤ f v} :=
  rfl

/-- Membership in $H_f^+$ is equivalent to $0 \le f(v)$. -/
@[simp, grind =]
theorem mem_closedHalfSpace_iff {f : Module.Dual ℝ V} {v : V} :
    v ∈ closedHalfSpace f ↔ 0 ≤ f v :=
  Iff.rfl

/-- $H_f$ is a supporting hyperplane for a pointed cone $\sigma$ if $\sigma \subseteq H_f^+$. -/
def IsSupportingHyperplane (f : Module.Dual ℝ V) (σ : PointedCone ℝ V) : Prop :=
  (σ : Set V) ⊆ closedHalfSpace f

/-- Definitional unfolding of `IsSupportingHyperplane`. -/
theorem isSupportingHyperplane_def (f : Module.Dual ℝ V) (σ : PointedCone ℝ V) :
    IsSupportingHyperplane f σ = ((σ : Set V) ⊆ closedHalfSpace f) :=
  rfl

/-- Pointwise characterization of a supporting hyperplane: $f$ is nonnegative on $\sigma$. -/
@[simp, grind =]
theorem isSupportingHyperplane_iff {f : Module.Dual ℝ V} {σ : PointedCone ℝ V} :
    IsSupportingHyperplane f σ ↔ ∀ v ∈ σ, 0 ≤ f v :=
  Iff.rfl

/-- Supporting hyperplanes of $\sigma$ correspond to elements of the dual cone $\sigma^\vee$. -/
theorem isSupportingHyperplane_iff_mem_dual {f : Module.Dual ℝ V} {σ : PointedCone ℝ V} :
    IsSupportingHyperplane f σ ↔ f ∈ PointedCone.dual (Module.Dual.eval ℝ V) (σ : Set V) :=
  Iff.rfl

/-- Minkowski–Weyl characterization of polyhedral cones: a pointed cone in $V$ is an intersection
of finitely many closed half-spaces if and only if it is finitely generated. -/
theorem exists_finset_closedHalfSpace_iff_fg [Module.Finite ℝ V] {σ : PointedCone ℝ V} :
    (∃ S : Finset (Module.Dual ℝ V), (σ : Set V) = ⋂ f ∈ S, closedHalfSpace f) ↔ σ.FG := by
  rw [PointedCone.fg_iff_dualFG]
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨S, ?_⟩, fun ⟨S, hS⟩ ↦ ⟨S, ?_⟩⟩
  · ext v
    have hv := Set.ext_iff.mp hS v
    simpa [PointedCone.mem_dual, closedHalfSpace] using hv.symm
  · ext v
    have hv := SetLike.ext_iff.mp hS v
    simpa [PointedCone.mem_dual, closedHalfSpace] using hv.symm

/-- For a finitely generated pointed cone $\sigma$, algebraic faces coincide with subsets cut out
by supporting hyperplanes $H_f \cap \sigma$. -/
theorem isFaceOf_iff_exists_supportingHyperplane {σ F : PointedCone ℝ V} (hσ : σ.FG) :
    F.IsFaceOf σ ↔
      ∃ f : Module.Dual ℝ V, IsSupportingHyperplane f σ ∧
        (F : Set V) = hyperplane f ∩ (σ : Set V) := by
  constructor
  · intro hF
    obtain ⟨f, hf, hEq⟩ := hF.exists_nonneg_linear_inf_ker hσ
    refine ⟨f, hf, ?_⟩
    ext v
    have hv := congrArg (v ∈ ·) hEq
    simpa [hyperplane, and_comm] using hv.symm
  · rintro ⟨f, hf, hEq⟩
    have hface : (σ ⊓ PointedCone.ofSubmodule (LinearMap.ker f)).IsFaceOf σ :=
      PointedCone.isFaceOf_inf_ker hf
    convert hface
    ext v
    have hv := Set.ext_iff.mp hEq v
    simpa [hyperplane, and_comm] using hv

end HyperplanesAndCones

section FacialDecomposition

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Every finitely generated pointed cone is the union of the relative interiors of its faces. -/
theorem facial_decomposition_union {σ : PointedCone ℝ V} (hσ : σ.FG) :
    (σ : Set V) = ⋃ F : PointedCone.Face σ, intrinsicInterior ℝ (F.toPointedCone : Set V) := by
  ext v
  simp only [SetLike.mem_coe, mem_iUnion]
  refine ⟨fun hv ↦ ?_, fun ⟨F, hvF⟩ ↦ F.isFaceOf.le (intrinsicInterior_subset hvF)⟩
  obtain ⟨τ, ⟨hτ, hvτ⟩, -⟩ := PointedCone.FG.existsUnique_isFaceOf_mem_intrinsicInterior hσ hv
  exact ⟨⟨τ, hτ⟩, hvτ⟩

/-- Distinct faces of a finitely generated pointed cone have disjoint relative interiors. -/
theorem facial_decomposition_pairwise_disjoint {σ : PointedCone ℝ V} (hσ : σ.FG) :
    Pairwise fun F₁ F₂ : PointedCone.Face σ ↦
      Disjoint (intrinsicInterior ℝ (F₁.toPointedCone : Set V))
        (intrinsicInterior ℝ (F₂.toPointedCone : Set V)) := by
  intro F₁ F₂ hne
  refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_
  have hvσ : v ∈ σ := F₁.isFaceOf.le (intrinsicInterior_subset hv₁)
  obtain ⟨τ, -, huniq⟩ := PointedCone.FG.existsUnique_isFaceOf_mem_intrinsicInterior hσ hvσ
  have h₁ : F₁.toPointedCone = τ := huniq F₁.toPointedCone ⟨F₁.isFaceOf, hv₁⟩
  have h₂ : F₂.toPointedCone = τ := huniq F₂.toPointedCone ⟨F₂.isFaceOf, hv₂⟩
  exact PointedCone.Face.ext fun x ↦ SetLike.ext_iff.mp (h₁.trans h₂.symm) x

end FacialDecomposition

/-! ### 2. Orthogonal projections, Riesz duals, and candidate sets -/

section ProjectionsAndRiesz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Pythagorean identity in a real inner product space: orthogonal vectors satisfy
$\|v + w\|^2 = \|v\|^2 + \|w\|^2$. -/
theorem norm_add_sq_eq_of_inner_eq_zero {v w : V} (h : ⟪v, w⟫ = 0) :
    ‖v + w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, h]
  ring

variable [FiniteDimensional ℝ V]

/-- Orthogonal projection $\mathrm{Proj}_W : V \to W \subseteq V$ onto a linear subspace $W$ along
its orthogonal complement $W^\perp$, bundled as a continuous linear endomorphism of $V$. -/
noncomputable def orthProj (W : Submodule ℝ V) : V →L[ℝ] V :=
  W.starProjection

/-- Definitional unfolding of `orthProj` as `Submodule.starProjection`. -/
theorem orthProj_def (W : Submodule ℝ V) : orthProj W = W.starProjection :=
  rfl

/-- Pointwise evaluation of `orthProj` agrees with `Submodule.starProjection`. -/
@[grind =]
theorem orthProj_apply (W : Submodule ℝ V) (v : V) : orthProj W v = W.starProjection v :=
  rfl

/-- The orthogonal projection onto $W$ lands in $W$. -/
theorem orthProj_mem (W : Submodule ℝ V) (v : V) : orthProj W v ∈ W :=
  W.starProjection_apply_mem v

/-- The residual $v - \mathrm{Proj}_W v$ belongs to the orthogonal complement $W^\perp$. -/
theorem sub_orthProj_mem_orthogonal (W : Submodule ℝ V) (v : V) : v - orthProj W v ∈ Wᗮ :=
  W.sub_starProjection_mem_orthogonal v

/-- Orthogonality of the projection residual: $(v - \mathrm{Proj}_W v, w) = 0$ for all $w \in W$. -/
theorem inner_sub_orthProj_eq_zero (W : Submodule ℝ V) (v : V) {w : V} (hw : w ∈ W) :
    ⟪v - orthProj W v, w⟫ = 0 :=
  W.starProjection_inner_eq_zero v w hw

/-- Uniqueness characterization of $\mathrm{Proj}_W v$ as the unique vector $u \in W$ such that
$(v - u, w) = 0$ for all $w \in W$. -/
theorem eq_orthProj_iff {W : Submodule ℝ V} {v u : V} :
    u = orthProj W v ↔ u ∈ W ∧ ∀ w ∈ W, ⟪v - u, w⟫ = 0 :=
  ⟨fun h ↦ h ▸ ⟨orthProj_mem W v, fun _ hw ↦ inner_sub_orthProj_eq_zero W v hw⟩,
    fun ⟨hu, h_orth⟩ ↦ (W.eq_starProjection_of_mem_of_inner_eq_zero hu h_orth).symm⟩

/-- A vector equals its orthogonal projection onto $W$ if and only if it belongs to $W$. -/
@[simp]
theorem orthProj_eq_self_iff {W : Submodule ℝ V} {v : V} : orthProj W v = v ↔ v ∈ W :=
  W.starProjection_eq_self_iff

/-- The orthogonal projection of $v$ onto $W$ vanishes if and only if $v \in W^\perp$. -/
@[simp]
theorem orthProj_eq_zero_iff {W : Submodule ℝ V} {v : V} : orthProj W v = 0 ↔ v ∈ Wᗮ := by
  rw [orthProj_apply]
  exact SetLike.ext_iff.mp (Submodule.ker_starProjection W) v

/-- Orthogonal projection onto the zero subspace is zero. -/
@[simp]
theorem orthProj_bot (v : V) : orthProj (⊥ : Submodule ℝ V) v = 0 := by
  simp [orthProj]

/-- Orthogonal projection onto the ambient space is the identity. -/
@[simp]
theorem orthProj_top (v : V) : orthProj (⊤ : Submodule ℝ V) v = v := by
  rw [orthProj_apply, Submodule.starProjection_top, ContinuousLinearMap.id_apply]

/-- Orthogonal projection is idempotent:
$\mathrm{Proj}_W(\mathrm{Proj}_W v) = \mathrm{Proj}_W v$. -/
@[simp]
theorem orthProj_idem (W : Submodule ℝ V) (v : V) : orthProj W (orthProj W v) = orthProj W v :=
  orthProj_eq_self_iff.mpr (orthProj_mem W v)

/-- Tower property of nested orthogonal projections: if $W_1 \subseteq W_2$, projecting onto $W_2$
and then onto $W_1$ agrees with projecting directly onto $W_1$. -/
theorem orthProj_of_le {W₁ W₂ : Submodule ℝ V} (h : W₁ ≤ W₂) (v : V) :
    orthProj W₁ (orthProj W₂ v) = orthProj W₁ v := by
  symm
  rw [eq_orthProj_iff]
  refine ⟨orthProj_mem W₁ v, fun w hw ↦ ?_⟩
  have hsub : orthProj W₂ v - orthProj W₁ v = (v - orthProj W₁ v) - (v - orthProj W₂ v) := by
    abel
  rw [hsub, inner_sub_left, inner_sub_orthProj_eq_zero W₁ v hw,
    inner_sub_orthProj_eq_zero W₂ v (h hw), sub_zero]

/-- Self-adjointness of orthogonal projection:
$(\mathrm{Proj}_W u, v) = (u, \mathrm{Proj}_W v)$. -/
theorem inner_orthProj_left (W : Submodule ℝ V) (u v : V) :
    ⟪orthProj W u, v⟫ = ⟪u, orthProj W v⟫ := by
  have hu : ⟪v - orthProj W v, orthProj W u⟫ = 0 :=
    inner_sub_orthProj_eq_zero W v (orthProj_mem W u)
  have hv : ⟪u - orthProj W u, orthProj W v⟫ = 0 :=
    inner_sub_orthProj_eq_zero W u (orthProj_mem W v)
  rw [inner_sub_left] at hu hv
  linarith [hu, hv, real_inner_comm v (orthProj W u),
    real_inner_comm (orthProj W v) (orthProj W u)]

/-- Pairing a vector with its orthogonal projection yields the squared norm of the projection. -/
theorem inner_orthProj_self_right (W : Submodule ℝ V) (v : V) :
    ⟪v, orthProj W v⟫ = ‖orthProj W v‖ ^ 2 := by
  conv_lhs => rw [← orthProj_idem W v]
  rw [← inner_orthProj_left, real_inner_self_eq_norm_sq]

/-- Pythagorean decomposition of $\|v\|^2$ along $W \oplus W^\perp$. -/
theorem norm_sq_eq_norm_orthProj_sq_add_norm_sub_sq (W : Submodule ℝ V) (v : V) :
    ‖v‖ ^ 2 = ‖orthProj W v‖ ^ 2 + ‖v - orthProj W v‖ ^ 2 := by
  have hv : v = orthProj W v + (v - orthProj W v) := (add_sub_cancel _ _).symm
  conv_lhs => rw [hv]
  refine norm_add_sq_eq_of_inner_eq_zero ?_
  rw [real_inner_comm]
  exact inner_sub_orthProj_eq_zero W v (orthProj_mem W v)

/-- Orthogonal projection does not increase norms: $\|\mathrm{Proj}_W v\| \le \|v\|$. -/
theorem norm_orthProj_le (W : Submodule ℝ V) (v : V) : ‖orthProj W v‖ ≤ ‖v‖ :=
  W.norm_starProjection_apply_le v

/-- The Riesz dual vector $f^* \in V$ representing a linear functional $f : V \to \mathbb{R}$ via
$(v, f^*) = f(v)$ for all $v \in V$. -/
noncomputable def rieszDual (f : Module.Dual ℝ V) : V :=
  (InnerProductSpace.toDual ℝ V).symm f.toContinuousLinearMap

/-- Definitional unfolding of `rieszDual`. -/
theorem rieszDual_def (f : Module.Dual ℝ V) :
    rieszDual f = (InnerProductSpace.toDual ℝ V).symm f.toContinuousLinearMap :=
  rfl

/-- Defining Riesz representation identity $(v, f^*) = f(v)$. -/
@[simp, grind =]
theorem inner_rieszDual (f : Module.Dual ℝ V) (v : V) : ⟪v, rieszDual f⟫ = f v := by
  rw [real_inner_comm, rieszDual_def, InnerProductSpace.toDual_symm_apply]
  rfl

/-- Symmetric Riesz representation identity $(f^*, v) = f(v)$. -/
@[simp]
theorem inner_rieszDual_left (f : Module.Dual ℝ V) (v : V) : ⟪rieszDual f, v⟫ = f v := by
  rw [real_inner_comm, inner_rieszDual]

/-- Uniqueness characterization of the Riesz dual vector $f^*$. -/
theorem eq_rieszDual_iff {f : Module.Dual ℝ V} {u : V} :
    u = rieszDual f ↔ ∀ v : V, ⟪v, u⟫ = f v := by
  refine ⟨fun h v ↦ h ▸ inner_rieszDual f v, fun h ↦ ?_⟩
  apply ext_inner_left ℝ
  intro v
  rw [h v, inner_rieszDual]

/-- Taking the Riesz dual vector is additive. -/
@[simp]
theorem rieszDual_add (f g : Module.Dual ℝ V) :
    rieszDual (f + g) = rieszDual f + rieszDual g := by
  symm
  rw [eq_rieszDual_iff]
  intro v
  simp [inner_add_right]

/-- Taking the Riesz dual vector commutes with real scalar multiplication. -/
@[simp]
theorem rieszDual_smul (c : ℝ) (f : Module.Dual ℝ V) :
    rieszDual (c • f) = c • rieszDual f := by
  symm
  rw [eq_rieszDual_iff]
  intro v
  simp [inner_smul_right]

/-- The Riesz dual vector of the zero functional is zero. -/
@[simp]
theorem rieszDual_zero : rieszDual (0 : Module.Dual ℝ V) = 0 := by
  symm
  rw [eq_rieszDual_iff]
  simp

/-- Taking the Riesz dual vector commutes with negation. -/
@[simp]
theorem rieszDual_neg (f : Module.Dual ℝ V) : rieszDual (-f) = -rieszDual f := by
  simpa using rieszDual_smul (-1 : ℝ) f

/-- The Riesz dual vector vanishes if and only if the linear functional vanishes. -/
@[simp]
theorem rieszDual_eq_zero_iff {f : Module.Dual ℝ V} : rieszDual f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ LinearMap.ext fun v ↦ ?_, fun h ↦ h ▸ rieszDual_zero⟩
  simpa [h] using (inner_rieszDual f v).symm

/-- Finiteness of the set of candidate cone-minimizing vectors `coneMinCandidates f σ hσ`. -/
theorem finite_coneMinCandidateSet (f : Module.Dual ℝ V) {σ : PointedCone ℝ V}
    (hσ : σ.FG) :
    {v : V | ∃ F : PointedCone ℝ V, F.IsFaceOf σ ∧
      -orthProj (Submodule.span ℝ (F : Set V)) (rieszDual f) = v ∧ v ∈ σ}.Finite := by
  have := PointedCone.FG.finite_face hσ
  refine ((Set.finite_univ (α := PointedCone.Face σ)).image
    fun F : PointedCone.Face σ ↦
      -orthProj (Submodule.span ℝ (F.toPointedCone : Set V)) (rieszDual f)).subset ?_
  rintro v ⟨F, hF, rfl, -⟩
  exact ⟨⟨F, hF⟩, Set.mem_univ _, rfl⟩

/-- The finite set $\Lambda^f_\sigma$ of candidate cone-minimizing vectors
$\{-\mathrm{Proj}_{\mathrm{Sp}(F)} f^* \mid -\mathrm{Proj}_{\mathrm{Sp}(F)} f^* \in \sigma,\;
F \preceq \sigma\}$ for a linear functional $f$ and a finitely generated pointed cone $\sigma$. -/
noncomputable def coneMinCandidates (f : Module.Dual ℝ V) (σ : PointedCone ℝ V)
    (hσ : σ.FG) : Finset V :=
  (finite_coneMinCandidateSet f hσ).toFinset

/-- Definitional unfolding of the underlying set of `coneMinCandidates`. -/
theorem coe_coneMinCandidates (f : Module.Dual ℝ V) (σ : PointedCone ℝ V) (hσ : σ.FG) :
    (coneMinCandidates f σ hσ : Set V) =
      {v : V | ∃ F : PointedCone ℝ V, F.IsFaceOf σ ∧
        -orthProj (Submodule.span ℝ (F : Set V)) (rieszDual f) = v ∧ v ∈ σ} :=
  Set.Finite.coe_toFinset _

/-- Membership characterization for $\Lambda^f_\sigma$: $v \in \Lambda^f_\sigma$ if and only if
$v = -\mathrm{Proj}_{\mathrm{Sp}(F)} f^* \in \sigma$ for some face $F \preceq \sigma$. -/
@[simp, grind =]
theorem mem_coneMinCandidates_iff {f : Module.Dual ℝ V} {σ : PointedCone ℝ V}
    {hσ : σ.FG} {v : V} :
    v ∈ coneMinCandidates f σ hσ ↔
      ∃ F : PointedCone ℝ V, F.IsFaceOf σ ∧
        -orthProj (Submodule.span ℝ (F : Set V)) (rieszDual f) = v ∧ v ∈ σ := by
  rw [← Finset.mem_coe, coe_coneMinCandidates, Set.mem_ofPred_eq]

/-- Every candidate vector $v \in \Lambda^f_\sigma$ belongs to $\sigma$ and satisfies
$f(v) = -\|v\|^2$. -/
theorem mem_cone_and_apply_eq_neg_norm_sq_of_mem_coneMinCandidates {f : Module.Dual ℝ V}
    {σ : PointedCone ℝ V} {hσ : σ.FG} {v : V} (hv : v ∈ coneMinCandidates f σ hσ) :
    v ∈ σ ∧ f v = -‖v‖ ^ 2 := by
  obtain ⟨F, -, rfl, hvσ⟩ := mem_coneMinCandidates_iff.mp hv
  refine ⟨hvσ, ?_⟩
  rw [map_neg, ← inner_rieszDual, real_inner_comm, inner_orthProj_self_right, norm_neg]

end ProjectionsAndRiesz

/-! ### 3. Linear programming on polyhedral cones and projection indexing -/

section LinearProgramming

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private lemma apply_lt_zero_of_isMinOn_sphere_inter_cone {f : Module.Dual ℝ V}
    {σ : PointedCone ℝ V} (hf : ∃ v ∈ σ, f v < 0) {s : V}
    (hs_min : IsMinOn f (Metric.sphere (0 : V) 1 ∩ (σ : Set V)) s) :
    f s < 0 := by
  obtain ⟨v, hvσ, hfv⟩ := hf
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hfv
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let u : V := ‖v‖⁻¹ • v
  have hu_mem : u ∈ Metric.sphere (0 : V) 1 ∩ (σ : Set V) := by
    refine ⟨?_, σ.smul_mem (inv_nonneg.mpr hv_norm.le) hvσ⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hv_norm), inv_mul_cancel₀ hv_norm.ne']
  have hle : f s ≤ f u := hs_min hu_mem
  have hfu : f u < 0 := by
    simp only [u, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hv_norm) hfv
  exact hle.trans_lt hfu

/-- Existence and uniqueness of the unit-sphere minimizer of a linear functional $f$ attaining a
negative value on a finitely generated pointed cone $\sigma$. -/
theorem existsUnique_coneMin_sphere {f : Module.Dual ℝ V} {σ : PointedCone ℝ V} (hσ : σ.FG)
    (hf : ∃ v ∈ σ, f v < 0) :
    ∃! s : V, s ∈ Metric.sphere (0 : V) 1 ∩ (σ : Set V) ∧
      IsMinOn f (Metric.sphere (0 : V) 1 ∩ (σ : Set V)) s := by
  let K : Set V := Metric.sphere (0 : V) 1 ∩ (σ : Set V)
  have hK_compact : IsCompact K :=
    (isCompact_sphere (0 : V) 1).inter_right (PointedCone.FG.isClosed hσ)
  obtain ⟨v₀, hv₀σ, hfv₀⟩ := hf
  have hv₀_norm : 0 < ‖v₀‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hfv₀
  have hK_ne : K.Nonempty := ⟨‖v₀‖⁻¹ • v₀, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hv₀_norm), inv_mul_cancel₀ hv₀_norm.ne'],
    σ.smul_mem (inv_nonneg.mpr hv₀_norm.le) hv₀σ⟩
  obtain ⟨s, hsK, hs_min⟩ :=
    hK_compact.exists_isMinOn hK_ne f.continuous_of_finiteDimensional.continuousOn
  refine ⟨s, ⟨hsK, hs_min⟩, fun s' ⟨hs'K, hs'_min⟩ ↦ ?_⟩
  by_contra hne
  have hfs_eq : f s' = f s := le_antisymm (hs'_min hsK) (hs_min hs'K)
  have hfs_neg : f s < 0 := apply_lt_zero_of_isMinOn_sphere_inter_cone ⟨v₀, hv₀σ, hfv₀⟩ hs_min
  have hs_norm : ‖s‖ = 1 := by simpa using hsK.1
  have hs'_norm : ‖s'‖ = 1 := by simpa using hs'K.1
  have hdiff_pos : 0 < ‖s - s'‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)))
  have hpara : ‖s + s'‖ ^ 2 + ‖s - s'‖ ^ 2 = 4 := by
    rw [norm_add_sq_real, norm_sub_sq_real, hs_norm, hs'_norm]
    ring
  have hsum_lt_four : ‖s + s'‖ ^ 2 < 2 ^ 2 := by linarith
  have hsum_lt_two : ‖s + s'‖ < 2 := by
    nlinarith [norm_nonneg (s + s')]
  have hsum_ne : s + s' ≠ 0 := by
    intro h0
    have hfsum : f (s + s') = 0 := by simp [h0]
    rw [map_add, hfs_eq] at hfsum
    linarith
  have hsum_pos : 0 < ‖s + s'‖ := norm_pos_iff.mpr hsum_ne
  let mid : V := ‖s + s'‖⁻¹ • (s + s')
  have hmid_K : mid ∈ K := by
    refine ⟨?_, σ.smul_mem (inv_nonneg.mpr hsum_pos.le) (σ.add_mem hsK.2 hs'K.2)⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hsum_pos), inv_mul_cancel₀ hsum_pos.ne']
  have hmid_ge : f s ≤ f mid := hs_min hmid_K
  have hmid_val : f mid = ‖s + s'‖⁻¹ * (2 * f s) := by
    simp only [mid, map_smul, map_add, hfs_eq, smul_eq_mul]
    ring
  rw [hmid_val] at hmid_ge
  have hmul : ‖s + s'‖ * f s ≤ 2 * f s := by
    have := mul_le_mul_of_nonneg_left hmid_ge hsum_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hsum_pos.ne', one_mul] at this
  have hstrict : 2 * f s < ‖s + s'‖ * f s := mul_lt_mul_of_neg_right hsum_lt_two hfs_neg
  linarith

/-- On the face $F \preceq \sigma$ containing the unit-sphere minimizer $s$ in its relative
interior, the orthogonal projection of $f^*$ onto $\mathrm{Sp}(F)$ equals $f(s)\,s$. -/
theorem orthProj_rieszDual_eq_apply_smul_of_mem_intrinsicInterior {f : Module.Dual ℝ V}
    {σ F : PointedCone ℝ V} (hf : ∃ v ∈ σ, f v < 0) {s : V}
    (hs_mem : s ∈ Metric.sphere (0 : V) 1 ∩ (σ : Set V))
    (hs_min : IsMinOn f (Metric.sphere (0 : V) 1 ∩ (σ : Set V)) s)
    (hF : F.IsFaceOf σ) (hsF : s ∈ intrinsicInterior ℝ (F : Set V)) :
    orthProj (Submodule.span ℝ (F : Set V)) (rieszDual f) = f s • s := by
  let W : Submodule ℝ V := Submodule.span ℝ (F : Set V)
  have hs_norm : ‖s‖ = 1 := by simpa using hs_mem.1
  have hss : ⟪s, s⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hs_norm, one_pow]
  have hfs_neg : f s < 0 := apply_lt_zero_of_isMinOn_sphere_inter_cone hf hs_min
  have hsW : s ∈ W := Submodule.subset_span (intrinsicInterior_subset hsF)
  symm
  rw [eq_orthProj_iff]
  refine ⟨W.smul_mem (f s) hsW, fun w hw ↦ ?_⟩
  suffices h_orth_zero : ∀ u ∈ W, ⟪s, u⟫ = 0 → f u < 0 → False by
    let u : V := w - ⟪s, w⟫ • s
    have huW : u ∈ W := W.sub_mem hw (W.smul_mem _ hsW)
    have hsu : ⟪s, u⟫ = 0 := by
      rw [inner_sub_right, inner_smul_right, hss, mul_one, sub_self]
    have hfu : f u = 0 := by
      by_contra hfu_ne
      rcases lt_or_gt_of_ne hfu_ne with hlt | hgt
      · exact h_orth_zero u huW hsu hlt
      · refine h_orth_zero (-u) (W.neg_mem huW) ?_ ?_
        · rw [inner_neg_right, hsu, neg_zero]
        · rw [map_neg]; linarith
    have hcalc : ⟪rieszDual f - f s • s, w⟫ = f u := by
      simp only [u, inner_sub_left, inner_rieszDual_left, inner_smul_left, RCLike.conj_to_real,
        map_sub, map_smul, smul_eq_mul]
      ring
    rw [hcalc, hfu]
  intro u huW hsu hfu
  have hu_dir : u ∈ (affineSpan ℝ (F : Set V)).direction := by
    rw [direction_affineSpan]
    have hW_le : W ≤ vectorSpan ℝ (F : Set V) :=
      Submodule.span_le.mpr fun x hx ↦ by
        simpa using vsub_mem_vectorSpan ℝ hx F.zero_mem
    exact hW_le huW
  have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hsF hu_dir
  obtain ⟨δ, hδ_pos, hδ_mem⟩ := Metric.eventually_nhds_iff.mp hev
  let D : ℝ := (f s) ^ 2 * ‖u‖ ^ 2 + 1
  have hD_pos : 0 < D := by positivity
  have hprod_pos : 0 < f s * f u := mul_pos_of_neg_of_neg hfs_neg hfu
  let t : ℝ := min (δ / 2) (f s * f u / D)
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (div_pos hprod_pos hD_pos)
  have ht_lt_δ : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hst_F : s + t • u ∈ F := hδ_mem ht_lt_δ
  let r : ℝ := ‖s + t • u‖
  have hr_sq : r ^ 2 = 1 + t ^ 2 * ‖u‖ ^ 2 := by
    dsimp [r]
    rw [norm_add_sq_eq_of_inner_eq_zero]
    · rw [hs_norm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_pow]
    · rw [inner_smul_right, hsu, mul_zero]
  have hr_pos : 0 < r := by
    have hr1 : 1 ≤ r ^ 2 := by rw [hr_sq]; nlinarith [sq_nonneg (t * ‖u‖)]
    have hr_nn : 0 ≤ r := norm_nonneg _
    nlinarith
  let q : V := r⁻¹ • (s + t • u)
  have hq_mem : q ∈ Metric.sphere (0 : V) 1 ∩ (σ : Set V) := by
    refine ⟨?_, σ.smul_mem (inv_nonneg.mpr hr_pos.le) (hF.le hst_F)⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
  have hmin_q : f s ≤ f q := hs_min hq_mem
  have hfq : f q = r⁻¹ * (f s + t * f u) := by
    simp only [q, map_smul, map_add, smul_eq_mul]
  rw [hfq] at hmin_q
  have hmul : r * f s ≤ f s + t * f u := by
    have := mul_le_mul_of_nonneg_left hmin_q hr_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at this
  have hsq_ineq : (f s + t * f u) ^ 2 ≤ (f s) ^ 2 * (1 + t ^ 2 * ‖u‖ ^ 2) := by
    have hneg_rhs : f s + t * f u < 0 := by nlinarith
    have habs : -(f s + t * f u) ≤ -(r * f s) := by linarith
    have hsq : (-(f s + t * f u)) ^ 2 ≤ (-(r * f s)) ^ 2 := by nlinarith
    calc
      (f s + t * f u) ^ 2 = (-(f s + t * f u)) ^ 2 := by ring
      _ ≤ (-(r * f s)) ^ 2 := hsq
      _ = (f s) ^ 2 * r ^ 2 := by ring
      _ = (f s) ^ 2 * (1 + t ^ 2 * ‖u‖ ^ 2) := by rw [hr_sq]
  have hlin : 2 * (f s * f u) ≤ t * ((f s) ^ 2 * ‖u‖ ^ 2) := by
    have h1 : 2 * t * (f s * f u) + t ^ 2 * (f u) ^ 2 ≤ t ^ 2 * ((f s) ^ 2 * ‖u‖ ^ 2) := by
      linarith
    have h2 : 2 * t * (f s * f u) ≤ t * (t * ((f s) ^ 2 * ‖u‖ ^ 2)) := by
      nlinarith [sq_nonneg (f u)]
    exact le_of_mul_le_mul_left (by linarith) ht_pos
  have ht_le : t ≤ f s * f u / D := min_le_right _ _
  have htD : t * D ≤ f s * f u := (le_div_iff₀ hD_pos).mp ht_le
  have hstrict : t * ((f s) ^ 2 * ‖u‖ ^ 2) < t * D := by
    dsimp [D]
    linarith
  linarith

/-- Cone minimization on the unit sphere: if $f$ assumes a negative value on a finitely generated
pointed cone $\sigma$, then $f$ attains its minimum on $S \cap \sigma$ at a unique unit vector $s$,
and on the face $F \preceq \sigma$ with $s \in \mathrm{Relint}(F)$ one has
$\mathrm{Proj}_{\mathrm{Sp}(F)} f^* \neq 0$ and
$s = -\mathrm{Proj}_{\mathrm{Sp}(F)} f^* / \|\mathrm{Proj}_{\mathrm{Sp}(F)} f^*\|$. -/
theorem unique_cone_min {f : Module.Dual ℝ V} {σ : PointedCone ℝ V} (hσ : σ.FG)
    (hf : ∃ v ∈ σ, f v < 0) :
    (∃! s : V, s ∈ Metric.sphere (0 : V) 1 ∩ (σ : Set V) ∧
      IsMinOn f (Metric.sphere (0 : V) 1 ∩ (σ : Set V)) s) ∧
    ∀ ⦃s : V⦄ ⦃F : PointedCone ℝ V⦄,
      s ∈ Metric.sphere (0 : V) 1 ∩ (σ : Set V) →
      IsMinOn f (Metric.sphere (0 : V) 1 ∩ (σ : Set V)) s →
      F.IsFaceOf σ →
      s ∈ intrinsicInterior ℝ (F : Set V) →
      orthProj (Submodule.span ℝ (F : Set V)) (rieszDual f) ≠ 0 ∧
        s = -(‖orthProj (Submodule.span ℝ (F : Set V)) (rieszDual f)‖⁻¹ •
          orthProj (Submodule.span ℝ (F : Set V)) (rieszDual f)) := by
  refine ⟨existsUnique_coneMin_sphere hσ hf, fun s F hs_mem hs_min hF hsF ↦ ?_⟩
  have hp := orthProj_rieszDual_eq_apply_smul_of_mem_intrinsicInterior hf hs_mem hs_min hF hsF
  have hfs_neg : f s < 0 := apply_lt_zero_of_isMinOn_sphere_inter_cone hf hs_min
  have hs_norm : ‖s‖ = 1 := by simpa using hs_mem.1
  have hp_norm : ‖orthProj (Submodule.span ℝ (F : Set V)) (rieszDual f)‖ = -f s := by
    rw [hp, norm_smul, Real.norm_eq_abs, abs_of_neg hfs_neg, hs_norm, mul_one]
  refine ⟨?_, ?_⟩
  · intro hp0
    rw [hp0, norm_zero] at hp_norm
    linarith
  · rw [hp_norm, hp, smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ hfs_neg.ne,
      neg_one_smul, neg_neg]

/-- Finite candidate search for cone minimization: the unique unit-sphere minimizer $s$ of $f$ on
$S \cap \sigma$ has the form $s = v / \|v\|$ for a unique vector $v \in \Lambda^f_\sigma$; moreover
$v$ is strictly longer than every other vector in $\Lambda^f_\sigma$ and satisfies
$f(s) = -\|v\|$. -/
theorem compute_cone_min {f : Module.Dual ℝ V} {σ : PointedCone ℝ V} (hσ : σ.FG)
    (hf : ∃ v ∈ σ, f v < 0) {s : V}
    (hs_mem : s ∈ Metric.sphere (0 : V) 1 ∩ (σ : Set V))
    (hs_min : IsMinOn f (Metric.sphere (0 : V) 1 ∩ (σ : Set V)) s) :
    ∃! v : V, v ∈ coneMinCandidates f σ hσ ∧ v ≠ 0 ∧ s = ‖v‖⁻¹ • v ∧
      (∀ v' ∈ coneMinCandidates f σ hσ, ‖v'‖ ≤ ‖v‖) ∧
      (∀ v' ∈ coneMinCandidates f σ hσ, v' ≠ v → ‖v'‖ < ‖v‖) ∧
      f s = -‖v‖ := by
  obtain ⟨s₀, ⟨hs₀_mem, hs₀_min⟩, hs₀_uniq⟩ := existsUnique_coneMin_sphere hσ hf
  have hs_eq_s₀ : s = s₀ := hs₀_uniq s ⟨hs_mem, hs_min⟩
  have hs_norm : ‖s‖ = 1 := by simpa using hs_mem.1
  have hfs_neg : f s < 0 := apply_lt_zero_of_isMinOn_sphere_inter_cone hf hs_min
  obtain ⟨F, ⟨hF, hsF⟩, -⟩ :=
    PointedCone.FG.existsUnique_isFaceOf_mem_intrinsicInterior hσ hs_mem.2
  have hp := orthProj_rieszDual_eq_apply_smul_of_mem_intrinsicInterior hf hs_mem hs_min hF hsF
  let v : V := -orthProj (Submodule.span ℝ (F : Set V)) (rieszDual f)
  have hv_eq : v = (-f s) • s := by simp [v, hp, neg_smul]
  have hv_norm : ‖v‖ = -f s := by
    rw [hv_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (neg_pos.mpr hfs_neg), hs_norm, mul_one]
  have hv_ne : v ≠ 0 := by
    intro hv0
    rw [hv0, norm_zero] at hv_norm
    linarith
  have hv_cand : v ∈ coneMinCandidates f σ hσ := by
    rw [mem_coneMinCandidates_iff]
    exact ⟨F, hF, rfl, hv_eq ▸ σ.smul_mem (by linarith) hs_mem.2⟩
  have hs_v : s = ‖v‖⁻¹ • v := by
    rw [hv_norm, hv_eq, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hfs_neg.ne), one_smul]
  have hbound : ∀ v' ∈ coneMinCandidates f σ hσ, ‖v'‖ ≤ ‖v‖ ∧ (‖v'‖ = ‖v‖ → v' = v) := by
    intro v' hv'
    obtain ⟨hv'σ, hfv'⟩ := mem_cone_and_apply_eq_neg_norm_sq_of_mem_coneMinCandidates hv'
    by_cases hv'0 : v' = 0
    · subst hv'0
      refine ⟨by rw [norm_zero]; positivity, fun h0 ↦ ?_⟩
      rw [norm_zero] at h0
      linarith [hv_norm]
    · have hv'_pos : 0 < ‖v'‖ := norm_pos_iff.mpr hv'0
      let u' : V := ‖v'‖⁻¹ • v'
      have hu'_mem : u' ∈ Metric.sphere (0 : V) 1 ∩ (σ : Set V) := by
        refine ⟨?_, σ.smul_mem (inv_nonneg.mpr hv'_pos.le) hv'σ⟩
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv'_pos), inv_mul_cancel₀ hv'_pos.ne']
      have hfu' : f u' = -‖v'‖ := by
        simp only [u', map_smul, hfv', smul_eq_mul, sq]
        field_simp [hv'_pos.ne']
      have hmin_u' : f s ≤ f u' := hs_min hu'_mem
      have hle : ‖v'‖ ≤ ‖v‖ := by linarith [hv_norm]
      refine ⟨hle, fun heq_norm ↦ ?_⟩
      have hu'_min : IsMinOn f (Metric.sphere (0 : V) 1 ∩ (σ : Set V)) u' := by
        intro y hy
        calc
          f u' = -‖v'‖ := hfu'
          _ = f s := by linarith [hv_norm, heq_norm]
          _ ≤ f y := hs_min hy
      have hu'_eq_s : u' = s := (hs₀_uniq u' ⟨hu'_mem, hu'_min⟩).trans hs_eq_s₀.symm
      calc
        v' = ‖v'‖ • u' := by rw [smul_smul, mul_inv_cancel₀ hv'_pos.ne', one_smul]
        _ = ‖v‖ • s := by rw [heq_norm, hu'_eq_s]
        _ = v := by rw [hs_v, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv_ne), one_smul]
  refine ⟨v, ⟨hv_cand, hv_ne, hs_v, (fun v' hv' ↦ (hbound v' hv').1),
    (fun v' hv' hne ↦ lt_of_le_of_ne (hbound v' hv').1 fun heq ↦ hne ((hbound v' hv').2 heq)),
    by linarith [hv_norm]⟩, ?_⟩
  rintro w ⟨hw_cand, hw_ne, hs_w, -⟩
  obtain ⟨-, hfw⟩ := mem_cone_and_apply_eq_neg_norm_sq_of_mem_coneMinCandidates hw_cand
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hfs_w : f s = -‖w‖ := by
    rw [hs_w, map_smul, hfw, smul_eq_mul, sq]
    field_simp [hw_pos.ne']
  exact (hbound w hw_cand).2 (by linarith [hv_norm, hfs_w])

/-- The unique unit vector $s \in S \cap \sigma$ minimizing a linear functional $f$ that takes a
negative value on a finitely generated pointed cone $\sigma$. -/
noncomputable def coneSphereMinimizer (f : Module.Dual ℝ V) (σ : PointedCone ℝ V) (hσ : σ.FG)
    (hf : ∃ v ∈ σ, f v < 0) : V :=
  (existsUnique_coneMin_sphere hσ hf).choose

/-- Definitional characterization of `coneSphereMinimizer` on $S \cap \sigma$. -/
theorem coneSphereMinimizer_spec (f : Module.Dual ℝ V) (σ : PointedCone ℝ V) (hσ : σ.FG)
    (hf : ∃ v ∈ σ, f v < 0) :
    coneSphereMinimizer f σ hσ hf ∈ Metric.sphere (0 : V) 1 ∩ (σ : Set V) ∧
      IsMinOn f (Metric.sphere (0 : V) 1 ∩ (σ : Set V)) (coneSphereMinimizer f σ hσ hf) :=
  (existsUnique_coneMin_sphere hσ hf).choose_spec.1

/-- `coneSphereMinimizer` has unit norm. -/
@[simp]
theorem norm_coneSphereMinimizer (f : Module.Dual ℝ V) (σ : PointedCone ℝ V) (hσ : σ.FG)
    (hf : ∃ v ∈ σ, f v < 0) : ‖coneSphereMinimizer f σ hσ hf‖ = 1 := by
  simpa using (coneSphereMinimizer_spec f σ hσ hf).1.1

/-- `coneSphereMinimizer` belongs to $\sigma$. -/
theorem coneSphereMinimizer_mem_cone (f : Module.Dual ℝ V) (σ : PointedCone ℝ V) (hσ : σ.FG)
    (hf : ∃ v ∈ σ, f v < 0) : coneSphereMinimizer f σ hσ hf ∈ σ :=
  (coneSphereMinimizer_spec f σ hσ hf).1.2

/-- Uniqueness of `coneSphereMinimizer`. -/
theorem eq_coneSphereMinimizer_of_isMinOn {f : Module.Dual ℝ V} {σ : PointedCone ℝ V} (hσ : σ.FG)
    (hf : ∃ v ∈ σ, f v < 0) {s : V}
    (hs_mem : s ∈ Metric.sphere (0 : V) 1 ∩ (σ : Set V))
    (hs_min : IsMinOn f (Metric.sphere (0 : V) 1 ∩ (σ : Set V)) s) :
    s = coneSphereMinimizer f σ hσ hf :=
  (existsUnique_coneMin_sphere hσ hf).choose_spec.2 s ⟨hs_mem, hs_min⟩

/-- The unique longest candidate vector $v \in \Lambda^f_\sigma$ whose normalization on the unit
sphere minimizes $f$ on $S \cap \sigma$. -/
noncomputable def coneMinimizer (f : Module.Dual ℝ V) (σ : PointedCone ℝ V) (hσ : σ.FG)
    (hf : ∃ v ∈ σ, f v < 0) : V :=
  (compute_cone_min hσ hf (coneSphereMinimizer_spec f σ hσ hf).1
    (coneSphereMinimizer_spec f σ hσ hf).2).choose

/-- Complete specification of `coneMinimizer` in $\Lambda^f_\sigma$. -/
theorem coneMinimizer_spec (f : Module.Dual ℝ V) (σ : PointedCone ℝ V) (hσ : σ.FG)
    (hf : ∃ v ∈ σ, f v < 0) :
    coneMinimizer f σ hσ hf ∈ coneMinCandidates f σ hσ ∧
      coneMinimizer f σ hσ hf ≠ 0 ∧
      coneSphereMinimizer f σ hσ hf = ‖coneMinimizer f σ hσ hf‖⁻¹ • coneMinimizer f σ hσ hf ∧
      (∀ v' ∈ coneMinCandidates f σ hσ, ‖v'‖ ≤ ‖coneMinimizer f σ hσ hf‖) ∧
      (∀ v' ∈ coneMinCandidates f σ hσ,
        v' ≠ coneMinimizer f σ hσ hf → ‖v'‖ < ‖coneMinimizer f σ hσ hf‖) ∧
      f (coneSphereMinimizer f σ hσ hf) = -‖coneMinimizer f σ hσ hf‖ :=
  (compute_cone_min hσ hf (coneSphereMinimizer_spec f σ hσ hf).1
    (coneSphereMinimizer_spec f σ hσ hf).2).choose_spec.1

/-- `coneMinimizer` belongs to $\Lambda^f_\sigma$. -/
theorem coneMinimizer_mem_candidates (f : Module.Dual ℝ V) (σ : PointedCone ℝ V) (hσ : σ.FG)
    (hf : ∃ v ∈ σ, f v < 0) : coneMinimizer f σ hσ hf ∈ coneMinCandidates f σ hσ :=
  (coneMinimizer_spec f σ hσ hf).1

/-- `coneMinimizer` belongs to $\sigma$. -/
theorem coneMinimizer_mem_cone (f : Module.Dual ℝ V) (σ : PointedCone ℝ V) (hσ : σ.FG)
    (hf : ∃ v ∈ σ, f v < 0) : coneMinimizer f σ hσ hf ∈ σ :=
  (mem_cone_and_apply_eq_neg_norm_sq_of_mem_coneMinCandidates
    (coneMinimizer_mem_candidates f σ hσ hf)).1

/-- `coneMinimizer` is nonzero. -/
theorem coneMinimizer_ne_zero (f : Module.Dual ℝ V) (σ : PointedCone ℝ V) (hσ : σ.FG)
    (hf : ∃ v ∈ σ, f v < 0) : coneMinimizer f σ hσ hf ≠ 0 :=
  (coneMinimizer_spec f σ hσ hf).2.1

/-- Every candidate vector in $\Lambda^f_\sigma$ has norm at most that of `coneMinimizer`. -/
theorem norm_le_norm_coneMinimizer (f : Module.Dual ℝ V) (σ : PointedCone ℝ V) (hσ : σ.FG)
    (hf : ∃ v ∈ σ, f v < 0) {v' : V} (hv' : v' ∈ coneMinCandidates f σ hσ) :
    ‖v'‖ ≤ ‖coneMinimizer f σ hσ hf‖ :=
  (coneMinimizer_spec f σ hσ hf).2.2.2.1 v' hv'

/-- Uniqueness of `coneMinimizer` as the unique candidate vector maximizing the norm in
$\Lambda^f_\sigma$. -/
theorem eq_coneMinimizer_of_forall_norm_le {f : Module.Dual ℝ V} {σ : PointedCone ℝ V}
    (hσ : σ.FG) (hf : ∃ v ∈ σ, f v < 0) {v : V} (hv : v ∈ coneMinCandidates f σ hσ)
    (hmax : ∀ v' ∈ coneMinCandidates f σ hσ, ‖v'‖ ≤ ‖v‖) :
    v = coneMinimizer f σ hσ hf := by
  by_contra hne
  exact (lt_irrefl ‖coneMinimizer f σ hσ hf‖)
    ((hmax _ (coneMinimizer_mem_candidates f σ hσ hf)).trans_lt
      ((coneMinimizer_spec f σ hσ hf).2.2.2.2.1 v hv hne))

/-- Ray-quotient optimality of `coneMinimizer`: for every nonzero $w \in \sigma$,
$-\|\mathrm{coneMinimizer}\| \le f(w) / \|w\|$, with equality if and only if $w$ lies on the open
positive ray $\mathbb{R}_{>0} \cdot \mathrm{coneMinimizer}$. -/
theorem neg_norm_coneMinimizer_le_div_norm {f : Module.Dual ℝ V} {σ : PointedCone ℝ V}
    (hσ : σ.FG) (hf : ∃ v ∈ σ, f v < 0) {w : V} (hwσ : w ∈ σ) (hw0 : w ≠ 0) :
    -‖coneMinimizer f σ hσ hf‖ ≤ f w / ‖w‖ ∧
      (f w / ‖w‖ = -‖coneMinimizer f σ hσ hf‖ ↔
        ∃ c : ℝ, 0 < c ∧ w = c • coneMinimizer f σ hσ hf) := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let uw : V := ‖w‖⁻¹ • w
  have huw_mem : uw ∈ Metric.sphere (0 : V) 1 ∩ (σ : Set V) := by
    refine ⟨?_, σ.smul_mem (inv_nonneg.mpr hw_pos.le) hwσ⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
  have hfuw : f uw = f w / ‖w‖ := by
    simp [uw, map_smul, smul_eq_mul, div_eq_inv_mul]
  have hs_val := (coneMinimizer_spec f σ hσ hf).2.2.2.2.2
  have hs_min := (coneSphereMinimizer_spec f σ hσ hf).2
  have hle : -‖coneMinimizer f σ hσ hf‖ ≤ f w / ‖w‖ := by
    rw [← hs_val, ← hfuw]
    exact hs_min huw_mem
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    have huw_min : IsMinOn f (Metric.sphere (0 : V) 1 ∩ (σ : Set V)) uw := by
      intro y hy
      calc
        f uw = -‖coneMinimizer f σ hσ hf‖ := by rw [hfuw, heq]
        _ = f (coneSphereMinimizer f σ hσ hf) := hs_val.symm
        _ ≤ f y := hs_min hy
    have huw_eq : uw = coneSphereMinimizer f σ hσ hf :=
      eq_coneSphereMinimizer_of_isMinOn hσ hf huw_mem huw_min
    have hv_pos : 0 < ‖coneMinimizer f σ hσ hf‖ :=
      norm_pos_iff.mpr (coneMinimizer_ne_zero f σ hσ hf)
    refine ⟨‖w‖ * ‖coneMinimizer f σ hσ hf‖⁻¹, by positivity, ?_⟩
    calc
      w = ‖w‖ • uw := by rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
      _ = ‖w‖ • (‖coneMinimizer f σ hσ hf‖⁻¹ • coneMinimizer f σ hσ hf) := by
        rw [huw_eq, (coneMinimizer_spec f σ hσ hf).2.2.1]
      _ = (‖w‖ * ‖coneMinimizer f σ hσ hf‖⁻¹) • coneMinimizer f σ hσ hf := by rw [smul_smul]
  · rintro ⟨c, hc, rfl⟩
    have hcm_ne := coneMinimizer_ne_zero f σ hσ hf
    have hcm_pos : 0 < ‖coneMinimizer f σ hσ hf‖ := norm_pos_iff.mpr hcm_ne
    obtain ⟨-, hfcm⟩ := mem_cone_and_apply_eq_neg_norm_sq_of_mem_coneMinCandidates
      (coneMinimizer_mem_candidates f σ hσ hf)
    rw [map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hc, hfcm, sq]
    field_simp [hc.ne', hcm_pos.ne']

/-- Projection-equality criterion for nonzero projections: for subspaces $W_1, W_2 \subseteq V$
and $v \in V$ such that $\mathrm{Proj}_{W_1} v \neq 0$ and $\mathrm{Proj}_{W_2} v \neq 0$, linear
dependence of $\mathrm{Proj}_{W_1} v$ and $\mathrm{Proj}_{W_2} v$ is equivalent to
$\mathrm{Proj}_{W_1} v = \mathrm{Proj}_{W_2} v$, in which case both equal
$\mathrm{Proj}_{W_1 \cap W_2} v$. -/
theorem lem_for_indexing_projections (W₁ W₂ : Submodule ℝ V) (v : V)
    (h₁ : orthProj W₁ v ≠ 0) (h₂ : orthProj W₂ v ≠ 0) :
    (¬LinearIndependent ℝ ![orthProj W₁ v, orthProj W₂ v] ↔
      orthProj W₁ v = orthProj W₂ v) ∧
    (orthProj W₁ v = orthProj W₂ v →
      orthProj W₁ v = orthProj (W₁ ⊓ W₂) v ∧ orthProj W₂ v = orthProj (W₁ ⊓ W₂) v) := by
  have heq_both : orthProj W₁ v = orthProj W₂ v →
      orthProj W₁ v = orthProj (W₁ ⊓ W₂) v ∧ orthProj W₂ v = orthProj (W₁ ⊓ W₂) v := by
    intro heq
    have hmem : orthProj W₁ v ∈ W₁ ⊓ W₂ := ⟨orthProj_mem W₁ v, heq ▸ orthProj_mem W₂ v⟩
    have h12 : orthProj (W₁ ⊓ W₂) v = orthProj W₁ v := by
      rw [← orthProj_of_le (inf_le_left : W₁ ⊓ W₂ ≤ W₁), orthProj_eq_self_iff.mpr hmem]
    exact ⟨h12.symm, heq.symm.trans h12.symm⟩
  refine ⟨⟨fun hdep ↦ ?_, fun heq hli ↦ ?_⟩, heq_both⟩
  · rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨c, hc0, i, hi⟩ := hdep
    have hc01 : c 0 • orthProj W₁ v + c 1 • orthProj W₂ v = 0 := by
      simpa [Fin.sum_univ_two] using hc0
    have hc_both : c 0 ≠ 0 ∧ c 1 ≠ 0 := by
      fin_cases i
      · refine ⟨hi, fun hc1 ↦ h₁ ?_⟩
        rw [hc1, zero_smul, add_zero] at hc01
        exact (smul_eq_zero.mp hc01).resolve_left hi
      · refine ⟨fun hc0' ↦ h₂ ?_, hi⟩
        rw [hc0', zero_smul, zero_add] at hc01
        exact (smul_eq_zero.mp hc01).resolve_left hi
    have hmem₁ : orthProj W₁ v ∈ W₁ ⊓ W₂ := by
      refine ⟨orthProj_mem W₁ v, ?_⟩
      have heq_smul : orthProj W₁ v = (-(c 0)⁻¹ * c 1) • orthProj W₂ v := by
        have hneg : c 0 • orthProj W₁ v = (-c 1) • orthProj W₂ v := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_left hc01
        calc
          orthProj W₁ v = (c 0)⁻¹ • (c 0 • orthProj W₁ v) := by
            rw [smul_smul, inv_mul_cancel₀ hc_both.1, one_smul]
          _ = (c 0)⁻¹ • ((-c 1) • orthProj W₂ v) := by rw [hneg]
          _ = (-(c 0)⁻¹ * c 1) • orthProj W₂ v := by rw [smul_smul]; ring_nf
      rw [heq_smul]
      exact W₂.smul_mem _ (orthProj_mem W₂ v)
    have hmem₂ : orthProj W₂ v ∈ W₁ ⊓ W₂ := by
      refine ⟨?_, orthProj_mem W₂ v⟩
      have heq_smul : orthProj W₂ v = (-(c 1)⁻¹ * c 0) • orthProj W₁ v := by
        have hneg : c 1 • orthProj W₂ v = (-c 0) • orthProj W₁ v := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_right hc01
        calc
          orthProj W₂ v = (c 1)⁻¹ • (c 1 • orthProj W₂ v) := by
            rw [smul_smul, inv_mul_cancel₀ hc_both.2, one_smul]
          _ = (c 1)⁻¹ • ((-c 0) • orthProj W₁ v) := by rw [hneg]
          _ = (-(c 1)⁻¹ * c 0) • orthProj W₁ v := by rw [smul_smul]; ring_nf
      rw [heq_smul]
      exact W₁.smul_mem _ (orthProj_mem W₁ v)
    have hp₁ : orthProj W₁ v = orthProj (W₁ ⊓ W₂) v := by
      rw [← orthProj_of_le (inf_le_left : W₁ ⊓ W₂ ≤ W₁), orthProj_eq_self_iff.mpr hmem₁]
    have hp₂ : orthProj W₂ v = orthProj (W₁ ⊓ W₂) v := by
      rw [← orthProj_of_le (inf_le_right : W₁ ⊓ W₂ ≤ W₂), orthProj_eq_self_iff.mpr hmem₂]
    exact hp₁.trans hp₂.symm
  · have hzero := (Fintype.linearIndependent_iff.mp hli) ![1, -1] (by
      simp [Fin.sum_univ_two, heq])
    have h1 : (1 : ℝ) = 0 := by simpa using hzero 0
    norm_num at h1

/-- Positive-proportionality criterion for orthogonal projections: two orthogonal projections of $v$
are positively scalar proportional if and only if they are equal (even when both vanish). -/
theorem exists_pos_smul_orthProj_iff_eq (W₁ W₂ : Submodule ℝ V) (v : V) :
    (∃ c : ℝ, 0 < c ∧ orthProj W₁ v = c • orthProj W₂ v) ↔ orthProj W₁ v = orthProj W₂ v := by
  refine ⟨fun ⟨c, hc, hrel⟩ ↦ ?_, fun heq ↦ ⟨1, one_pos, by simp [heq]⟩⟩
  by_cases h₂ : orthProj W₂ v = 0
  · simp [hrel, h₂]
  · have h₁ : orthProj W₁ v ≠ 0 := by
      rw [hrel]
      exact smul_ne_zero hc.ne' h₂
    refine (lem_for_indexing_projections W₁ W₂ v h₁ h₂).1.mp fun hli ↦ ?_
    have hzero := (Fintype.linearIndependent_iff.mp hli) ![1, -c] (by
      simp [Fin.sum_univ_two, hrel, neg_smul])
    have h1 : (1 : ℝ) = 0 := by simpa using hzero 0
    norm_num at h1

/-- Counterexample showing that dropping the nonzero hypothesis in
`lem_for_indexing_projections` makes linear dependence strictly weaker than projection equality:
in $\mathbb{R}^2$, for $W_1 = \{0\}$, $W_2 = \mathbb{R} e_0$, and $v = e_0$,
$\mathrm{Proj}_{W_1} v = 0$ and $\mathrm{Proj}_{W_2} v = e_0$ are linearly dependent yet unequal. -/
theorem not_lem_for_indexing_projections_unrestricted :
    ∃ (W₁ W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2)),
      ¬LinearIndependent ℝ ![orthProj W₁ v, orthProj W₂ v] ∧
      orthProj W₁ v ≠ orthProj W₂ v := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let W₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊥
  let W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
  refine ⟨W₁, W₂, e₀, ?_, ?_⟩
  · intro hli
    have hzero : orthProj W₁ e₀ = 0 := orthProj_bot e₀
    have h0 := hli.ne_zero 0
    exact h0 (by simpa using hzero)
  · have h1 : orthProj W₁ e₀ = 0 := orthProj_bot e₀
    have h2 : orthProj W₂ e₀ = e₀ := orthProj_eq_self_iff.mpr (Submodule.mem_span_singleton_self e₀)
    rw [h1, h2]
    intro heq
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq.symm
    simp [e₀] at hcoord

end LinearProgramming

end Papers.arxiv_2102_02686
