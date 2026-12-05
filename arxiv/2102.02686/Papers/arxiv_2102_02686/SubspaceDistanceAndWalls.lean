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

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Papers.arxiv_2102_02686.ConeMinimization
public import TauCeti.Geometry.Manifold.RegularValue.Level
public import TauCeti.Geometry.Manifold.RegularValue.ManifoldLevel
public import TauCeti.Geometry.Toric.Algebraic.Ray.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Geometry.Convex.Cone.Face.Finite
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Toric.Algebraic.Ray.Generation

/-!
# Distance to Linear Subspaces, Equidistant Walls, and Cone Interiors

This module formalizes under standard Lean axioms the subspace-distance and regular-level-set
foundations from Section 2.3 together with the full-dimensional polyhedral-cone hyperplane and
cross-section criteria from Sections 6.2 and 6.4 of Chi-yu Cheng, *Variation of Stratifications From
Toric GIT* (`arXiv:2102.02686v1`).

## Mathematical overview

1. **Distance to linear subspaces and regular level sets**:
   For $W \subseteq V$, we define $\mathrm{dist}(v, W) = \|v - \mathrm{Proj}_W v\|$, identify it
   with `Metric.infDist`, expand it in any orthonormal basis of $W^\perp$, and prove the regular
   level set theorem on finite-dimensional boundaryless smooth manifolds.
2. **Smooth structure of equidistant loci**:
   For linear subspaces $W_1, W_2 \subseteq V$, we study the equidistant locus
   $Z = \{v \in V \mid \mathrm{dist}(v, W_1) = \mathrm{dist}(v, W_2)\}$: under containment
   $W_1 \subseteq W_2$, $Z$ equals the linear subspace $W_1 + W_2^\perp$, whereas under mutual
   non-containment, $Z \setminus V'$ is a nonempty smooth embedded codimension-$1$ submanifold of
   $V$ away from the singular subspace $V' = (W_1 \cap W_2) \oplus (W_1 + W_2)^\perp$ of
   codimension at least $2$.
3. **Hyperplane cuts and ray sums in full-dimensional polyhedral cones**:
   We characterize when a hyperplane $H_f$ ($f \neq 0$) meets $\mathrm{int}(\sigma)$, show that
   the sum of extreme-ray generators of a full-dimensional salient polyhedral cone belongs to
   $\mathrm{int}(\sigma)$, and prove that $H_m \cap \sigma = \{0\}$ characterizes $m \in
   \mathrm{int}(\sigma^\vee)$.

## Main declarations

- `Papers.«arxiv-2102.02686».subspaceDist`, `Papers.«arxiv-2102.02686».equidistantLocus`,
  `Papers.«arxiv-2102.02686».equidistantSingularSubspace`.
- `Papers.«arxiv-2102.02686».regularLevelSet_submanifold`,
  `Papers.«arxiv-2102.02686».equidistantLocus_eq_sup_orthogonal_of_le`,
  `Papers.«arxiv-2102.02686».equidistantLocus_ne_left_of_lt_example`,
  `Papers.«arxiv-2102.02686».type_two_wall_is_codim_1`.
- `Papers.«arxiv-2102.02686».type_one_critical_subset_reasoning`,
  `Papers.«arxiv-2102.02686».sum_hull_generators_mem_interior`,
  `Papers.«arxiv-2102.02686».ker_inter_cone_eq_zero_iff_mem_interior_dual`,
  `Papers.«arxiv-2102.02686».cross_section_poly_cone`.

## Source correspondence

Source: `main.tex` (`arXiv:2102.02686v1`).
- Section 2.3 (`\label{Distance to linear subspaces}`), Theorem 2.5 (`\label{regularlevelset}`),
  Proposition 2.6 (`\label{type_two_wall_is_codim_1}`): `subspaceDist`, `equidistantLocus`,
  `regularLevelSet_submanifold`, `equidistantLocus_eq_sup_orthogonal_of_le`,
  `equidistantLocus_ne_left_of_lt_example`, `type_two_wall_is_codim_1`.
- Section 6.2, Proposition 6.6 (`\label{type_one_critical_subset_reasoning}`):
  `type_one_critical_subset_reasoning`.
- Section 6.4, Proposition 6.7 (`\label{cross_section_poly_cone}`):
  `sum_hull_generators_mem_interior`, `ker_inter_cone_eq_zero_iff_mem_interior_dual`,
  `cross_section_poly_cone`.

## Formalization notes

See `README.md#formalization-notes` for Proposition 2.6 (`\label{type_two_wall_is_codim_1}`):
under $W_1 \subseteq W_2$, the equidistant locus equals $W_1 + W_2^\perp$
(`equidistantLocus_eq_sup_orthogonal_of_le`), and equals $W_1$ only when $W_2 = V$
(`equidistantLocus_ne_left_of_lt_example`).
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff Manifold Pointwise RealInnerProductSpace

namespace Papers.arxiv_2102_02686

/-! ### 1. Distance to linear subspaces and equidistant loci -/

section DistanceToSubspaces

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Distance from a vector $v$ to a linear subspace $W \subseteq V$, defined as
$\mathrm{dist}(v, W) = \|v - \mathrm{Proj}_W v\|$. -/
noncomputable def subspaceDist (W : Submodule ℝ V) (v : V) : ℝ :=
  ‖v - orthProj W v‖

/-- Definitional unfolding of `subspaceDist`. -/
theorem subspaceDist_def (W : Submodule ℝ V) (v : V) :
    subspaceDist W v = ‖v - orthProj W v‖ :=
  rfl

/-- `subspaceDist` agrees with `Metric.infDist v (W : Set V)`. -/
@[grind =]
theorem subspaceDist_eq_infDist (W : Submodule ℝ V) (v : V) :
    subspaceDist W v = Metric.infDist v (W : Set V) := by
  rw [subspaceDist_def, ← dist_eq_norm]
  exact W.dist_starProjection_eq_infDist v

/-- Minimality characterization: $\mathrm{Proj}_W v$ minimizes $\|v - w\|$ over $w \in W$, and
$\|v - w\|^2 = \mathrm{dist}(v, W)^2 + \|\mathrm{Proj}_W v - w\|^2$. -/
theorem norm_sub_sq_eq_subspaceDist_sq_add (W : Submodule ℝ V) (v : V) {w : V} (hw : w ∈ W) :
    ‖v - w‖ ^ 2 = subspaceDist W v ^ 2 + ‖orthProj W v - w‖ ^ 2 := by
  have hrew : v - w = (v - orthProj W v) + (orthProj W v - w) := by abel
  rw [hrew, subspaceDist_def]
  refine norm_add_sq_eq_of_inner_eq_zero ?_
  exact inner_sub_orthProj_eq_zero W v (W.sub_mem (orthProj_mem W v) hw)

/-- `subspaceDist` is nonnegative and bounded above by `‖v - w‖` for every $w \in W$. -/
theorem subspaceDist_le_norm_sub (W : Submodule ℝ V) (v : V) {w : V} (hw : w ∈ W) :
    subspaceDist W v ≤ ‖v - w‖ := by
  rw [subspaceDist_eq_infDist, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hw

/-- `subspaceDist W v = 0` if and only if $v \in W$. -/
@[simp]
theorem subspaceDist_eq_zero_iff (W : Submodule ℝ V) (v : V) :
    subspaceDist W v = 0 ↔ v ∈ W := by
  rw [subspaceDist_def, norm_eq_zero, sub_eq_zero, eq_comm, orthProj_eq_self_iff]

/-- Distance to a subspace is nonnegative. -/
theorem subspaceDist_nonneg (W : Submodule ℝ V) (v : V) : 0 ≤ subspaceDist W v :=
  norm_nonneg _

/-- Squared distance identity $\mathrm{dist}(v, W)^2 = \|v\|^2 - \|\mathrm{Proj}_W v\|^2$. -/
theorem subspaceDist_sq_eq_norm_sq_sub_norm_orthProj_sq (W : Submodule ℝ V) (v : V) :
    subspaceDist W v ^ 2 = ‖v‖ ^ 2 - ‖orthProj W v‖ ^ 2 := by
  have h := norm_sq_eq_norm_orthProj_sq_add_norm_sub_sq W v
  rw [subspaceDist_def]
  linarith

/-- For any orthonormal basis $\{f_1^*, \ldots, f_\epsilon^*\}$ of $W^\perp$,
$v - \mathrm{Proj}_W v = \sum_i \langle v, f_i^* \rangle f_i^*$ and
$\mathrm{dist}(v, W) = \sqrt{\sum_i \langle v, f_i^* \rangle^2}$. -/
theorem sub_orthProj_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι] (W : Submodule ℝ V)
    (b : OrthonormalBasis ι ℝ Wᗮ) (v : V) :
    v - orthProj W v = ∑ i, ⟪v, (b i : V)⟫ • (b i : V) ∧
    subspaceDist W v = Real.sqrt (∑ i, ⟪v, (b i : V)⟫ ^ 2) := by
  let z : Wᗮ := ⟨v - orthProj W v, sub_orthProj_mem_orthogonal W v⟩
  have hrepr : z = ∑ i, ⟪(b i : Wᗮ), z⟫ • b i := (b.sum_repr' z).symm
  have hinner_eq : ∀ i, ⟪(b i : Wᗮ), z⟫ = ⟪v, (b i : V)⟫ := fun i ↦ by
    have hb_orth : (b i : V) ∈ Wᗮ := (b i).2
    have hpi : ⟪(b i : V), orthProj W v⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal W (b i : V)).mp hb_orth (orthProj W v) (orthProj_mem W v)
    calc
      ⟪(b i : Wᗮ), z⟫ = ⟪(b i : V), v - orthProj W v⟫ := rfl
      _ = ⟪(b i : V), v⟫ - ⟪(b i : V), orthProj W v⟫ := inner_sub_right _ _ _
      _ = ⟪v, (b i : V)⟫ := by rw [hpi, sub_zero, real_inner_comm]
  have hvec : v - orthProj W v = ∑ i, ⟪v, (b i : V)⟫ • (b i : V) := by
    have hz : v - orthProj W v = ∑ i, ⟪(b i : Wᗮ), z⟫ • (b i : V) := by
      have hz' := congrArg Subtype.val hrepr
      simpa [z, Submodule.coe_sum, Submodule.coe_smul] using hz'
    rw [hz]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hinner_eq i]
  refine ⟨hvec, ?_⟩
  have hnorm_sq : ‖z‖ ^ 2 = ∑ i, ⟪v, (b i : V)⟫ ^ 2 := by
    calc
      ‖z‖ ^ 2 = ∑ i, ‖⟪(b i : Wᗮ), z⟫‖ ^ 2 := b.sum_sq_norm_inner_right z |>.symm
      _ = ∑ i, ⟪v, (b i : V)⟫ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hinner_eq i, Real.norm_eq_abs, sq_abs]
  rw [subspaceDist_def, show ‖v - orthProj W v‖ = ‖z‖ from rfl, ← Real.sqrt_sq (norm_nonneg z),
    hnorm_sq]

/-- Equidistant locus $Z = \{v \in V \mid \mathrm{dist}(v, W_1) = \mathrm{dist}(v, W_2)\}$ for two
linear subspaces $W_1, W_2 \subseteq V$. -/
def equidistantLocus (W₁ W₂ : Submodule ℝ V) : Set V :=
  {v : V | subspaceDist W₁ v = subspaceDist W₂ v}

/-- Definitional unfolding of `equidistantLocus`. -/
theorem equidistantLocus_def (W₁ W₂ : Submodule ℝ V) :
    equidistantLocus W₁ W₂ = {v : V | subspaceDist W₁ v = subspaceDist W₂ v} :=
  rfl

/-- Membership in `equidistantLocus`. -/
@[simp, grind =]
theorem mem_equidistantLocus_iff {W₁ W₂ : Submodule ℝ V} {v : V} :
    v ∈ equidistantLocus W₁ W₂ ↔ subspaceDist W₁ v = subspaceDist W₂ v :=
  Iff.rfl

/-- Squared-norm and projection-norm characterizations of the equidistant locus:
$\mathrm{dist}(v, W_1) = \mathrm{dist}(v, W_2) \iff
\|\mathrm{Proj}_{W_1} v\| = \|\mathrm{Proj}_{W_2} v\|$. -/
theorem mem_equidistantLocus_iff_norm_orthProj_eq {W₁ W₂ : Submodule ℝ V} {v : V} :
    v ∈ equidistantLocus W₁ W₂ ↔ ‖orthProj W₁ v‖ = ‖orthProj W₂ v‖ := by
  rw [mem_equidistantLocus_iff]
  have h₁ := subspaceDist_sq_eq_norm_sq_sub_norm_orthProj_sq W₁ v
  have h₂ := subspaceDist_sq_eq_norm_sq_sub_norm_orthProj_sq W₂ v
  constructor
  · intro h
    have hsq : ‖orthProj W₁ v‖ ^ 2 = ‖orthProj W₂ v‖ ^ 2 := by
      have : subspaceDist W₁ v ^ 2 = subspaceDist W₂ v ^ 2 := congrArg (· ^ 2) h
      linarith
    nlinarith [norm_nonneg (orthProj W₁ v), norm_nonneg (orthProj W₂ v)]
  · intro h
    have hsq : subspaceDist W₁ v ^ 2 = subspaceDist W₂ v ^ 2 := by
      have : ‖orthProj W₁ v‖ ^ 2 = ‖orthProj W₂ v‖ ^ 2 := congrArg (· ^ 2) h
      linarith
    nlinarith [subspaceDist_nonneg W₁ v, subspaceDist_nonneg W₂ v]

/-- **Regular level set theorem**: for a smooth ($C^\infty$) map $F : N \to M$
between finite-dimensional boundaryless smooth real manifolds, any regular value $c \in M$ makes
the level set $F^{-1}(c)$ a smooth embedded submanifold of $N$ of dimension
$\dim N - \dim M$ with tangent image equal to $\ker(\mathrm{d}F)_z$ at every $z \in F^{-1}(c)$. -/
theorem regularLevelSet_submanifold {E H N F' G M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    [TopologicalSpace G] {J : ModelWithCorners ℝ F' G}
    [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M] [BoundarylessManifold J M]
    {f : N → M} {c : M} (hf : ContMDiff I J ∞ f) (hreg : TauCeti.IsRegularValue I J f c) :
    ∃ a : ChartedSpace (Fin (Module.finrank ℝ E - Module.finrank ℝ F') → ℝ) {x : N // f x = c},
      let _ := a
      IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F') → ℝ) ∞ {x : N // f x = c} ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F') → ℝ) I ∞
        (Subtype.val : {x : N // f x = c} → N) ∧
      ∀ z : {x : N // f x = c},
        (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F') → ℝ) I
          Subtype.val z).range = (mfderiv I J f z.1).ker :=
  TauCeti.exists_regularFiber_smoothEmbedding (WithTop.coe_le_coe.mpr le_top : (1 : ℕ∞ω) ≤ ∞) hf
    BoundarylessManifold.isInteriorPoint hreg

/-- Equidistant locus under containment $W_1 \subseteq W_2$:
$Z = \{v \in V \mid \mathrm{dist}(v, W_1) = \mathrm{dist}(v, W_2)\} = W_1 + W_2^\perp$. -/
theorem equidistantLocus_eq_sup_orthogonal_of_le {W₁ W₂ : Submodule ℝ V} (h : W₁ ≤ W₂) :
    equidistantLocus W₁ W₂ = (W₁ ⊔ W₂ᗮ : Submodule ℝ V) := by
  ext v
  rw [SetLike.mem_coe, mem_equidistantLocus_iff_norm_orthProj_eq]
  have hsplit : orthProj W₂ v = orthProj W₁ v + (orthProj W₂ v - orthProj W₁ v) := by abel
  have horth : ⟪orthProj W₁ v, orthProj W₂ v - orthProj W₁ v⟫ = 0 := by
    have h0 := inner_sub_orthProj_eq_zero W₁ (orthProj W₂ v) (orthProj_mem W₁ v)
    rw [orthProj_of_le h, real_inner_comm] at h0
    exact h0
  have hnorm_sq : ‖orthProj W₂ v‖ ^ 2 =
      ‖orthProj W₁ v‖ ^ 2 + ‖orthProj W₂ v - orthProj W₁ v‖ ^ 2 := by
    conv_lhs => rw [hsplit]
    exact norm_add_sq_eq_of_inner_eq_zero horth
  have h_iff_eq : ‖orthProj W₁ v‖ = ‖orthProj W₂ v‖ ↔ orthProj W₂ v = orthProj W₁ v := by
    constructor
    · intro hnorm
      have hsq : ‖orthProj W₂ v - orthProj W₁ v‖ ^ 2 = 0 := by
        have : ‖orthProj W₁ v‖ ^ 2 = ‖orthProj W₂ v‖ ^ 2 := congrArg (· ^ 2) hnorm
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    · intro heq
      rw [heq]
  rw [h_iff_eq]
  constructor
  · intro heq
    have hv_decomp : v = orthProj W₁ v + (v - orthProj W₂ v) := by rw [heq]; abel
    rw [hv_decomp]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (orthProj_mem W₁ v))
      (Submodule.mem_sup_right (sub_orthProj_mem_orthogonal W₂ v))
  · intro hv
    obtain ⟨w₁, hw₁, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
    have hp₁ : orthProj W₁ (w₁ + z) = w₁ := by
      rw [map_add, orthProj_eq_self_iff.mpr hw₁,
        orthProj_eq_zero_iff.mpr (Submodule.orthogonal_le h hz), add_zero]
    have hp₂ : orthProj W₂ (w₁ + z) = w₁ := by
      rw [map_add, orthProj_eq_self_iff.mpr (h hw₁), orthProj_eq_zero_iff.mpr hz, add_zero]
    rw [hp₁, hp₂]

/-- When $W_1 \le W_2$ and $W_2 = \top$, the equidistant locus equals $W_1$. -/
theorem equidistantLocus_eq_left_of_eq_top {W₁ : Submodule ℝ V} :
    equidistantLocus W₁ ⊤ = (W₁ : Set V) := by
  rw [equidistantLocus_eq_sup_orthogonal_of_le (le_top : W₁ ≤ ⊤)]
  simp

/-- Counterexample showing that for $W_1 \subsetneq W_2 \subsetneq V$, the equidistant locus
$\{v \in V \mid \mathrm{dist}(v, W_1) = \mathrm{dist}(v, W_2)\}$ properly contains $W_1$ (it
equals $W_1 \oplus W_2^\perp$): in $\mathbb{R}^2$ with $W_1 = \{0\}$ and $W_2 = \mathbb{R} e_0$,
$e_1 \in Z \setminus W_1$. -/
theorem equidistantLocus_ne_left_of_lt_example :
    ∃ (W₁ W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      W₁ ≤ W₂ ∧ equidistantLocus W₁ W₂ ≠ (W₁ : Set (EuclideanSpace ℝ (Fin 2))) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let W₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊥
  let W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
  refine ⟨W₁, W₂, bot_le, fun hEq ↦ ?_⟩
  have he₁_orth : e₁ ∈ W₂ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [e₀, e₁, PiLp.inner_apply, EuclideanSpace.single]
  have he₁_Z : e₁ ∈ equidistantLocus W₁ W₂ := by
    rw [equidistantLocus_eq_sup_orthogonal_of_le bot_le]
    exact Submodule.mem_sup_right he₁_orth
  have he₁_W₁ : e₁ ∈ (W₁ : Set (EuclideanSpace ℝ (Fin 2))) := hEq ▸ he₁_Z
  have h10 : e₁ = 0 := he₁_W₁
  have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h10
  simp [e₁] at hcoord

/-- The singular subspace $V' = (W_1 \cap W_2) \oplus (W_1 + W_2)^\perp$ where
$\mathrm{Proj}_{W_1} v = \mathrm{Proj}_{W_2} v$. -/
noncomputable def equidistantSingularSubspace (W₁ W₂ : Submodule ℝ V) : Submodule ℝ V :=
  (W₁ ⊓ W₂) ⊔ (W₁ ⊔ W₂)ᗮ

omit [FiniteDimensional ℝ V] in
/-- Definitional unfolding of `equidistantSingularSubspace`. -/
theorem equidistantSingularSubspace_def (W₁ W₂ : Submodule ℝ V) :
    equidistantSingularSubspace W₁ W₂ = (W₁ ⊓ W₂) ⊔ (W₁ ⊔ W₂)ᗮ :=
  rfl

/-- Characterization of `equidistantSingularSubspace`: $v \in V'$ if and only if
$\mathrm{Proj}_{W_1} v = \mathrm{Proj}_{W_2} v$. -/
theorem mem_equidistantSingularSubspace_iff {W₁ W₂ : Submodule ℝ V} {v : V} :
    v ∈ equidistantSingularSubspace W₁ W₂ ↔ orthProj W₁ v = orthProj W₂ v := by
  constructor
  · intro hv
    obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
    have hz₁ : z ∈ W₁ᗮ := Submodule.orthogonal_le (le_sup_left : W₁ ≤ W₁ ⊔ W₂) hz
    have hz₂ : z ∈ W₂ᗮ := Submodule.orthogonal_le (le_sup_right : W₂ ≤ W₁ ⊔ W₂) hz
    have hp₁ : orthProj W₁ (u + z) = u := by
      rw [map_add, orthProj_eq_self_iff.mpr hu.1, orthProj_eq_zero_iff.mpr hz₁, add_zero]
    have hp₂ : orthProj W₂ (u + z) = u := by
      rw [map_add, orthProj_eq_self_iff.mpr hu.2, orthProj_eq_zero_iff.mpr hz₂, add_zero]
    rw [hp₁, hp₂]
  · intro heq
    let u : V := orthProj W₁ v
    have hu : u ∈ W₁ ⊓ W₂ := ⟨orthProj_mem W₁ v, by
      change orthProj W₁ v ∈ W₂
      rw [heq]
      exact orthProj_mem W₂ v⟩
    have hz : v - u ∈ (W₁ ⊔ W₂)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hw
      rw [inner_add_left]
      have h1 : ⟪w₁, v - u⟫ = 0 := by
        rw [real_inner_comm]
        exact inner_sub_orthProj_eq_zero W₁ v hw₁
      have h2 : ⟪w₂, v - u⟫ = 0 := by
        change ⟪w₂, v - orthProj W₁ v⟫ = 0
        rw [heq, real_inner_comm]
        exact inner_sub_orthProj_eq_zero W₂ v hw₂
      rw [h1, h2, add_zero]
    have hv_eq : v = u + (v - u) := (add_sub_cancel _ _).symm
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hu) (Submodule.mem_sup_right hz)

/-- The equidistant singular subspace $V'$ is contained in `equidistantLocus W₁ W₂`. -/
theorem equidistantSingularSubspace_subset_equidistantLocus (W₁ W₂ : Submodule ℝ V) :
    (equidistantSingularSubspace W₁ W₂ : Set V) ⊆ equidistantLocus W₁ W₂ := fun _ hv ↦
  mem_equidistantLocus_iff_norm_orthProj_eq.mpr
    (congrArg norm (mem_equidistantSingularSubspace_iff.mp hv))

/-- When neither $W_1 \subseteq W_2$ nor $W_2 \subseteq W_1$, the singular subspace
$V' = (W_1 \cap W_2) \oplus (W_1 + W_2)^\perp$ has codimension at least $2$ in $V$. -/
theorem finrank_equidistantSingularSubspace_add_two_le {W₁ W₂ : Submodule ℝ V}
    (h12 : ¬W₁ ≤ W₂) (h21 : ¬W₂ ≤ W₁) :
    Module.finrank ℝ (equidistantSingularSubspace W₁ W₂) + 2 ≤ Module.finrank ℝ V := by
  have hlt1 : W₁ ⊓ W₂ < W₁ := lt_of_le_of_ne inf_le_left fun heq ↦
    h12 (heq ▸ inf_le_right)
  have hlt2 : W₁ < W₁ ⊔ W₂ := lt_of_le_of_ne le_sup_left fun heq ↦
    h21 (heq ▸ le_sup_right)
  have hd1 : Module.finrank ℝ ↥(W₁ ⊓ W₂) < Module.finrank ℝ ↥W₁ :=
    Submodule.finrank_lt_finrank_of_lt hlt1
  have hd2 : Module.finrank ℝ ↥W₁ < Module.finrank ℝ ↥(W₁ ⊔ W₂) :=
    Submodule.finrank_lt_finrank_of_lt hlt2
  have hdisj : Disjoint (W₁ ⊓ W₂) (W₁ ⊔ W₂)ᗮ := by
    have h1 : W₁ ⊓ W₂ ≤ W₁ := inf_le_left
    have h2 : W₁ ≤ W₁ ⊔ W₂ := le_sup_left
    exact Disjoint.mono_left (h1.trans h2) (Submodule.orthogonal_disjoint (W₁ ⊔ W₂))
  have hfin_V' : Module.finrank ℝ ↥(equidistantSingularSubspace W₁ W₂) =
      Module.finrank ℝ ↥(W₁ ⊓ W₂) + Module.finrank ℝ ↥(W₁ ⊔ W₂)ᗮ := by
    rw [equidistantSingularSubspace_def]
    exact Submodule.finrank_sup_add_finrank_inf_eq (W₁ ⊓ W₂) (W₁ ⊔ W₂)ᗮ ▸
      by rw [hdisj.eq_bot, finrank_bot, add_zero]
  have hfin_V : Module.finrank ℝ ↥(W₁ ⊔ W₂) + Module.finrank ℝ ↥(W₁ ⊔ W₂)ᗮ =
      Module.finrank ℝ V :=
    (W₁ ⊔ W₂).finrank_add_finrank_orthogonal
  omega

/-- Smooth codimension-1 structure of the equidistant locus:
- If there is a containment $W_1 \subseteq W_2$ (resp. $W_2 \subseteq W_1$), then $Z$ is the
  linear subspace $W_1 + W_2^\perp$ (resp. $W_2 + W_1^\perp$).
- If there is no containment between $W_1$ and $W_2$, then the singular subspace
  $V' = (W_1 \cap W_2) \oplus (W_1 + W_2)^\perp$ has codimension at least $2$ in $V$, and on the
  open complement $U = V \setminus V'$, $Z \setminus V'$ is nonempty and admits the structure of a
  smooth embedded submanifold of dimension $\dim V - 1$ (codimension $1$). -/
theorem type_two_wall_is_codim_1 (W₁ W₂ : Submodule ℝ V) :
    (W₁ ≤ W₂ → equidistantLocus W₁ W₂ = (W₁ ⊔ W₂ᗮ : Submodule ℝ V)) ∧
    (W₂ ≤ W₁ → equidistantLocus W₁ W₂ = (W₂ ⊔ W₁ᗮ : Submodule ℝ V)) ∧
    ((¬W₁ ≤ W₂ ∧ ¬W₂ ≤ W₁) →
      Module.finrank ℝ (equidistantSingularSubspace W₁ W₂) + 2 ≤ Module.finrank ℝ V ∧
      (equidistantLocus W₁ W₂ \ (equidistantSingularSubspace W₁ W₂ : Set V)).Nonempty ∧
      let U : TopologicalSpace.Opens V :=
        ⟨(equidistantSingularSubspace W₁ W₂ : Set V)ᶜ,
          (equidistantSingularSubspace W₁ W₂).isClosed_of_finiteDimensional.isOpen_compl⟩
      ∃ a : ChartedSpace (Fin (Module.finrank ℝ V - 1) → ℝ)
          {x : U // x.1 ∈ equidistantLocus W₁ W₂},
        let _ := a
        IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ V - 1) → ℝ) ⊤
          {x : U // x.1 ∈ equidistantLocus W₁ W₂} ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ V - 1) → ℝ) 𝓘(ℝ, V) ⊤
          (fun x : {x : U // x.1 ∈ equidistantLocus W₁ W₂} ↦ (x.1 : V))) := by
  refine ⟨fun h ↦ equidistantLocus_eq_sup_orthogonal_of_le h,
    fun h ↦ by
      rw [show equidistantLocus W₁ W₂ = equidistantLocus W₂ W₁ by
        ext v; simp only [mem_equidistantLocus_iff, eq_comm]]
      exact equidistantLocus_eq_sup_orthogonal_of_le h, ?_⟩
  rintro ⟨h12, h21⟩
  have hcodim : Module.finrank ℝ (equidistantSingularSubspace W₁ W₂) + 2 ≤ Module.finrank ℝ V :=
    finrank_equidistantSingularSubspace_add_two_le h12 h21
  let U : TopologicalSpace.Opens V :=
    ⟨(equidistantSingularSubspace W₁ W₂ : Set V)ᶜ,
      (equidistantSingularSubspace W₁ W₂).isClosed_of_finiteDimensional.isOpen_compl⟩
  let L₁ : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - orthProj W₁
  let L₂ : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - orthProj W₂
  let F : V → ℝ := fun v ↦ ‖L₁ v‖ ^ 2 - ‖L₂ v‖ ^ 2
  have hF_zero : ∀ v : V, F v = 0 ↔ v ∈ equidistantLocus W₁ W₂ := fun v ↦ by
    simp only [F, L₁, L₂, sub_apply, ContinuousLinearMap.id_apply,
      sub_eq_zero, mem_equidistantLocus_iff, subspaceDist_def]
    constructor
    · intro hsq
      nlinarith [norm_nonneg (v - orthProj W₁ v), norm_nonneg (v - orthProj W₂ v)]
    · intro h
      rw [h]
  have hF_contDiff : ContDiff ℝ ⊤ F :=
    (L₁.contDiff.norm_sq ℝ).sub (L₂.contDiff.norm_sq ℝ)
  have hF_hasFDeriv : ∀ v : V,
      HasFDerivAt F (2 • innerSL ℝ (orthProj W₂ v - orthProj W₁ v)) v := by
    intro v
    have h₁ : HasFDerivAt (fun x ↦ ‖L₁ x‖ ^ 2) (2 • (innerSL ℝ (L₁ v)).comp L₁) v :=
      L₁.hasFDerivAt.norm_sq
    have h₂ : HasFDerivAt (fun x ↦ ‖L₂ x‖ ^ 2) (2 • (innerSL ℝ (L₂ v)).comp L₂) v :=
      L₂.hasFDerivAt.norm_sq
    have hdiff := h₁.sub h₂
    convert hdiff using 1
    ext w
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    have hl1 : ⟪L₁ v, L₁ w⟫ = ⟪v - orthProj W₁ v, w⟫ := by
      change ⟪v - orthProj W₁ v, w - orthProj W₁ w⟫ = ⟪v - orthProj W₁ v, w⟫
      rw [inner_sub_right, inner_sub_orthProj_eq_zero W₁ v (orthProj_mem W₁ w), sub_zero]
    have hl2 : ⟪L₂ v, L₂ w⟫ = ⟪v - orthProj W₂ v, w⟫ := by
      change ⟪v - orthProj W₂ v, w - orthProj W₂ w⟫ = ⟪v - orthProj W₂ v, w⟫
      rw [inner_sub_right, inner_sub_orthProj_eq_zero W₂ v (orthProj_mem W₂ w), sub_zero]
    rw [hl1, hl2]
    have hsub : (v - orthProj W₁ v) - (v - orthProj W₂ v) = orthProj W₂ v - orthProj W₁ v := by
      abel
    have hsub' : 2 • ⟪orthProj W₂ v - orthProj W₁ v, w⟫ =
        2 • ⟪v - orthProj W₁ v, w⟫ - 2 • ⟪v - orthProj W₂ v, w⟫ := by
      rw [← hsub, inner_sub_left, smul_sub]
    exact hsub'
  have hne : (equidistantLocus W₁ W₂ \ (equidistantSingularSubspace W₁ W₂ : Set V)).Nonempty := by
    obtain ⟨w₁, hw₁, hw₁_not⟩ := IsConcreteLE.not_le_iff_exists.mp h12
    obtain ⟨w₂, hw₂, hw₂_not⟩ := IsConcreteLE.not_le_iff_exists.mp h21
    let γ : ℝ → V := fun t ↦ (1 - t) • w₁ + t • w₂
    have hγ_cont : Continuous γ := by fun_prop
    have hγ_not_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ equidistantSingularSubspace W₁ W₂ := by
      intro t ht hmem
      obtain ⟨u, hu, z, hz, heq⟩ := Submodule.mem_sup.mp hmem
      have hγ_sup : γ t ∈ W₁ ⊔ W₂ :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_left hw₁))
          (Submodule.smul_mem _ _ (Submodule.mem_sup_right hw₂))
      have hz_sup : z ∈ W₁ ⊔ W₂ := by
        have hsub : γ t - u = z := by rw [← heq]; abel
        rw [← hsub]
        exact Submodule.sub_mem _ hγ_sup (Submodule.mem_sup_left hu.1)
      have hz0 : z = 0 := by
        have hbot : (W₁ ⊔ W₂) ⊓ (W₁ ⊔ W₂)ᗮ = ⊥ :=
          (Submodule.orthogonal_disjoint (W₁ ⊔ W₂)).eq_bot
        have hinf : z ∈ (W₁ ⊔ W₂) ⊓ (W₁ ⊔ W₂)ᗮ := Submodule.mem_inf.mpr ⟨hz_sup, hz⟩
        rw [hbot] at hinf
        exact hinf
      have hγ_u : γ t ∈ W₁ ⊓ W₂ := by rw [← heq, hz0, add_zero]; exact hu
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · have hw₂_eq : γ 1 = w₂ := by simp [γ]
        rw [hw₂_eq] at hγ_u
        exact hw₂_not hγ_u.1
      · have h1mt_ne : (1 - t) ≠ 0 := sub_ne_zero.mpr ht1.ne'
        have h1w₁ : (1 - t) • w₁ ∈ W₂ := by
          have : γ t - t • w₂ = (1 - t) • w₁ := by dsimp [γ]; abel
          rw [← this]
          exact W₂.sub_mem hγ_u.2 (W₂.smul_mem t hw₂)
        have : w₁ ∈ W₂ := by
          simpa [h1mt_ne] using W₂.smul_mem (1 - t)⁻¹ h1w₁
        exact hw₁_not this
    have hF0 : F (γ 0) < 0 := by
      have hγ0 : γ 0 = w₁ := by simp [γ]
      have h1 : ‖L₁ w₁‖ = 0 := by simp [L₁, orthProj_eq_self_iff.mpr hw₁]
      have h2 : 0 < ‖L₂ w₁‖ := norm_pos_iff.mpr fun h0 ↦ hw₁_not <| by
        have : w₁ = orthProj W₂ w₁ := sub_eq_zero.mp (by simpa [L₂] using h0)
        exact this ▸ orthProj_mem W₂ w₁
      simp only [F, hγ0, h1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub,
        neg_lt_zero]
      exact sq_pos_of_pos h2
    have hF1 : 0 < F (γ 1) := by
      have hγ1 : γ 1 = w₂ := by simp [γ]
      have h2 : ‖L₂ w₂‖ = 0 := by simp [L₂, orthProj_eq_self_iff.mpr hw₂]
      have h1 : 0 < ‖L₁ w₂‖ := norm_pos_iff.mpr fun h0 ↦ hw₂_not <| by
        have : w₂ = orthProj W₁ w₂ := sub_eq_zero.mp (by simpa [L₁] using h0)
        exact this ▸ orthProj_mem W₁ w₂
      simp only [F, hγ1, h2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      exact sq_pos_of_pos h1
    have hIVT : (0 : ℝ) ∈ (F ∘ γ) '' Icc 0 1 :=
      intermediate_value_Icc zero_le_one (hF_contDiff.continuous.comp hγ_cont).continuousOn
        ⟨hF0.le, hF1.le⟩
    obtain ⟨t, ht, ht0⟩ := hIVT
    exact ⟨γ t, (hF_zero (γ t)).mp ht0, hγ_not_mem t ht⟩
  refine ⟨hcodim, hne, ?_⟩
  let g : U → ℝ := fun x ↦ F x.1
  have hg_diff : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) ⊤ g :=
    hF_contDiff.contMDiff.comp contMDiff_subtype_val
  have hg_reg : TauCeti.IsRegularValue 𝓘(ℝ, V) 𝓘(ℝ) g 0 := by
    rw [TauCeti.isRegularValue_iff]
    intro x _
    rw [TauCeti.isRegularPoint_iff]
    have hx_not : x.1 ∉ equidistantSingularSubspace W₁ W₂ := x.2
    have hdiff_ne : orthProj W₂ x.1 - orthProj W₁ x.1 ≠ 0 := by
      intro h0
      exact hx_not (mem_equidistantSingularSubspace_iff.mpr (sub_eq_zero.mp h0).symm)
    let w : V := orthProj W₂ x.1 - orthProj W₁ x.1
    have hw_sq : ⟪w, w⟫ ≠ 0 := inner_self_ne_zero.mpr hdiff_ne
    have hF_mf : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ) F x.1 (2 • innerSL ℝ w) :=
      (hF_hasFDeriv x.1).hasMFDerivAt
    have hval_mf : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : U → V) x
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : U → V) x) :=
      ((contMDiff_subtype_val (n := ⊤) x).mdifferentiableAt (by simp)).hasMFDerivAt
    have hmf_eq : mfderiv 𝓘(ℝ, V) 𝓘(ℝ) g x =
        (2 • innerSL ℝ w).comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : U → V) x) :=
      (hF_mf.comp x hval_mf).mfderiv
    have hval_loc :=
      TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, V)) (n := (⊤ : ℕ∞ω)) (U := U) x
    have hval_surj : Function.Surjective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : U → V) x) :=
      (hval_loc.isInvertible_mfderiv (by simp)).surjective
    intro y
    let y' : ℝ := y
    obtain ⟨u, hu⟩ := hval_surj ((y' / (2 * ⟪w, w⟫)) • w)
    refine ⟨u, ?_⟩
    rw [hmf_eq]
    change (2 • innerSL ℝ w) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : U → V) x u) = y'
    rw [hu]
    simp only [smul_apply, innerSL_apply_apply, inner_smul_right]
    rw [nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hw_sq]
  have hdim_eq : Module.finrank ℝ V - Module.finrank ℝ ℝ = Module.finrank ℝ V - 1 := by
    rw [Module.finrank_self]
  let e : {x : U // x.1 ∈ equidistantLocus W₁ W₂} ≃ₜ {x : U // g x = 0} :=
    { toFun x := ⟨x.1, (hF_zero x.1.1).mpr x.2⟩
      invFun x := ⟨x.1, (hF_zero x.1.1).mp x.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let K := 𝓘(ℝ, Fin (Module.finrank ℝ V - 1) → ℝ)
  let _ := TauCeti.regularLevelChartedSpace (fun x _ ↦ (hg_diff x).of_le le_top) hg_reg hdim_eq
  have _ := TauCeti.isManifold_regularLevel (le_top : (1 : ℕ∞ω) ≤ ⊤) (fun x _ ↦ hg_diff x) hg_reg
    hdim_eq
  have hlev_emb : Manifold.IsSmoothEmbedding K 𝓘(ℝ, V) ⊤ (Subtype.val : {x : U // g x = 0} → U) :=
    TauCeti.isSmoothEmbedding_coe_regularLevel (le_top : (1 : ℕ∞ω) ≤ ⊤) (fun x _ ↦ hg_diff x)
      hg_reg hdim_eq
  let _ := e.pullbackChartedSpace (H := Fin (Module.finrank ℝ V - 1) → ℝ)
  have _ := e.pullback_isManifold K ⊤
  refine ⟨e.pullbackChartedSpace, inferInstance, ?_⟩
  have hcomp_U : Manifold.IsSmoothEmbedding K 𝓘(ℝ, V) ⊤
      (fun x : {x : U // x.1 ∈ equidistantLocus W₁ W₂} ↦ x.1) := by
    have hcomp_eq : (fun x : {x : U // x.1 ∈ equidistantLocus W₁ W₂} ↦ x.1) =
        (Subtype.val : {x : U // g x = 0} → U) ∘ e.pullbackDiffeomorph K ⊤ := by
      ext x
      simp [e]
    rw [hcomp_eq]
    exact TauCeti.isSmoothEmbedding_comp_isLocalDiffeomorph
      (e.pullbackDiffeomorph K ⊤).isLocalDiffeomorph
      (e.pullbackDiffeomorph K ⊤).toHomeomorph.isEmbedding hlev_emb
  exact (TauCeti.isSmoothEmbedding_subtypeVal_comp_iff (U := U)).mpr hcomp_U

end DistanceToSubspaces

/-! ### 2. Hyperplane intersections and ray sums in full-dimensional polyhedral cones -/

section ConeInteriorAndHyperplanes

/-- Hyperplane-interior intersection criterion: for a full-dimensional pointed cone
$\sigma \subseteq V$ and a nonzero linear functional $f \in V^\vee$, the hyperplane $H_f$ meets
$\mathrm{int}(\sigma)$ if and only if neither $f$ nor $-f$ lies in the dual cone $\sigma^\vee$. -/
theorem type_one_critical_subset_reasoning {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {σ : PointedCone ℝ V}
    (hfull : (interior (σ : Set V)).Nonempty) {f : Module.Dual ℝ V} (hf : f ≠ 0) :
    (hyperplane f ∩ interior (σ : Set V)).Nonempty ↔
      f ∉ PointedCone.dual (Module.Dual.eval ℝ V) (σ : Set V) ∧
      -f ∉ PointedCone.dual (Module.Dual.eval ℝ V) (σ : Set V) := by
  constructor
  · rintro ⟨v, hv_ker, hv_int⟩
    have hv0 : f v = 0 := mem_hyperplane_iff.mp hv_ker
    obtain ⟨w, hw0⟩ : ∃ w : V, f w ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hf (LinearMap.ext h0)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior v hv_int
    let δ : ℝ := r / (2 * (‖w‖ + 1))
    have hδ_pos : 0 < δ := by positivity
    have hδw_norm : ‖δ • w‖ < r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      have h1 : ‖w‖ < 2 * (‖w‖ + 1) := by linarith [norm_nonneg w]
      calc
        δ * ‖w‖ = r * (‖w‖ / (2 * (‖w‖ + 1))) := by dsimp [δ]; ring
        _ < r * 1 := by
          gcongr
          exact (div_lt_one (by positivity)).mpr h1
        _ = r := mul_one r
    have hplus : v + δ • w ∈ σ := interior_subset (hr_sub (by simpa [dist_eq_norm] using hδw_norm))
    have hminus : v - δ • w ∈ σ :=
      interior_subset (hr_sub (by simpa [dist_eq_norm, norm_neg] using hδw_norm))
    have hval_plus : f (v + δ • w) = δ * f w := by simp [hv0]
    have hval_minus : f (v - δ • w) = -(δ * f w) := by simp [hv0]
    refine ⟨fun hf_dual ↦ ?_, fun hneg_dual ↦ ?_⟩
    · have h1 : 0 ≤ f (v + δ • w) := hf_dual hplus
      have h2 : 0 ≤ f (v - δ • w) := hf_dual hminus
      rw [hval_plus] at h1
      rw [hval_minus] at h2
      have : δ * f w = 0 := by linarith
      exact hw0 ((mul_eq_zero.mp this).resolve_left hδ_pos.ne')
    · have h1 : 0 ≤ (-f) (v + δ • w) := hneg_dual hplus
      have h2 : 0 ≤ (-f) (v - δ • w) := hneg_dual hminus
      simp only [LinearMap.neg_apply, hval_plus, hval_minus, neg_neg] at h1 h2
      have : δ * f w = 0 := by linarith
      exact hw0 ((mul_eq_zero.mp this).resolve_left hδ_pos.ne')
  · rintro ⟨hf_not, hneg_not⟩
    rw [PointedCone.mem_dual] at hf_not hneg_not
    push Not at hf_not hneg_not
    obtain ⟨u₁, hu₁σ, hu₁_neg⟩ := hf_not
    obtain ⟨u₂, hu₂σ, hu₂_neg⟩ := hneg_not
    have hu₂_pos : 0 < f u₂ := by simpa using hu₂_neg
    obtain ⟨p, hp_int⟩ := hfull
    have hseg₁ : ∃ v₁ ∈ interior (σ : Set V), f v₁ < 0 := by
      have hcont : ContinuousAt (fun t : ℝ ↦ (1 - t) * f p + t * f u₁) 1 := by fun_prop
      obtain ⟨t, ht_neg, ht_Ioo⟩ :=
        (((hcont.eventually_lt continuousAt_const (by simpa using hu₁_neg)).filter_mono
          nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT zero_lt_one)).exists
      refine ⟨(1 - t) • p + t • u₁, ?_, ?_⟩
      · rw [add_comm]
        exact σ.convex.combo_self_interior_mem_interior hu₁σ hp_int
          ht_Ioo.1.le (sub_pos.mpr ht_Ioo.2) (by ring)
      · simpa [map_add, map_smul, smul_eq_mul] using ht_neg
    have hseg₂ : ∃ v₂ ∈ interior (σ : Set V), 0 < f v₂ := by
      have hcont : ContinuousAt (fun t : ℝ ↦ (1 - t) * f p + t * f u₂) 1 := by fun_prop
      obtain ⟨t, ht_pos, ht_Ioo⟩ :=
        (((continuousAt_const.eventually_lt hcont (by simpa using hu₂_pos)).filter_mono
          nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT zero_lt_one)).exists
      refine ⟨(1 - t) • p + t • u₂, ?_, ?_⟩
      · rw [add_comm]
        exact σ.convex.combo_self_interior_mem_interior hu₂σ hp_int
          ht_Ioo.1.le (sub_pos.mpr ht_Ioo.2) (by ring)
      · simpa [map_add, map_smul, smul_eq_mul] using ht_pos
    obtain ⟨v₁, hv₁_int, hv₁_neg⟩ := hseg₁
    obtain ⟨v₂, hv₂_int, hv₂_pos⟩ := hseg₂
    let γ : ℝ → V := fun t ↦ (1 - t) • v₁ + t • v₂
    have hγ_cont : Continuous (fun t ↦ f (γ t)) :=
      f.continuous_of_finiteDimensional.comp (by fun_prop)
    obtain ⟨t, ht_Icc, ht0⟩ := intermediate_value_Icc zero_le_one hγ_cont.continuousOn
      ⟨by simpa [γ] using hv₁_neg.le, by simpa [γ] using hv₂_pos.le⟩
    refine ⟨γ t, mem_hyperplane_iff.mpr ht0, ?_⟩
    have hv_conv : Convex ℝ (interior (σ : Set V)) := σ.convex.interior
    exact hv_conv hv₁_int hv₂_int (sub_nonneg.mpr ht_Icc.2) ht_Icc.1 (by ring)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- For a full-dimensional salient polyhedral cone $\sigma$, the sum of any family of nonzero
generators of its extreme rays belongs to $\mathrm{int}(\sigma)$. -/
theorem sum_hull_generators_mem_interior {σ : PointedCone ℝ V} (hσ : σ.FG)
    (hsal : (σ : ConvexCone ℝ V).Salient) (hfull : (interior (σ : Set V)).Nonempty)
    (g : TauCeti.Toric.ToricRay σ → V)
    (hg : ∀ ρ : TauCeti.Toric.ToricRay σ, g ρ ∈ ρ ∧ g ρ ≠ 0) :
    let _ := TauCeti.Toric.ToricRay.finite_of_fg hσ
    let _ := Fintype.ofFinite (TauCeti.Toric.ToricRay σ)
    (∑ ρ : TauCeti.Toric.ToricRay σ, g ρ) ∈ interior (σ : Set V) := by
  classical
  let _ := TauCeti.Toric.ToricRay.finite_of_fg hσ
  let _ := Fintype.ofFinite (TauCeti.Toric.ToricRay σ)
  let u : V := ∑ ρ : TauCeti.Toric.ToricRay σ, g ρ
  have huσ : u ∈ σ := σ.sum_mem fun ρ _ ↦ ρ.1.isFaceOf.le (hg ρ).1
  have haff : affineSpan ℝ (σ : Set V) = ⊤ :=
    (σ.convex.interior_nonempty_iff_affineSpan_eq_top).mp hfull
  have hint_eq : intrinsicInterior ℝ (σ : Set V) = interior (σ : Set V) := by
    refine Subset.antisymm (fun x hx ↦ mem_interior_iff_mem_nhds.mpr ?_)
      interior_subset_intrinsicInterior
    have hmem := (TauCeti.mem_intrinsicInterior_iff_eventually.mp hx).2
    filter_upwards [hmem] with y hy
    exact hy (haff.symm ▸ trivial)
  obtain ⟨F, ⟨hF, huF⟩, -⟩ :=
    PointedCone.FG.existsUnique_isFaceOf_mem_intrinsicInterior hσ huσ
  have hF_eq : F = σ := by
    refine le_antisymm hF.le ?_
    rw [← TauCeti.Toric.ToricRay.iSup_toPointedCone hσ hsal]
    refine iSup_le fun ρ ↦ ?_
    have hρ_hull := ρ.eq_hull_singleton (hsal.anti ρ.1.isFaceOf.le) (hg ρ).1 (hg ρ).2
    rw [hρ_hull, Submodule.span_le, Set.singleton_subset_iff]
    have hsum_split : g ρ + ∑ ρ' ∈ Finset.univ.erase ρ, g ρ' = u :=
      Finset.add_sum_erase Finset.univ g (Finset.mem_univ ρ)
    have hremσ : (∑ ρ' ∈ Finset.univ.erase ρ, g ρ') ∈ σ :=
      σ.sum_mem fun ρ' _ ↦ ρ'.1.isFaceOf.le (hg ρ').1
    exact hF.mem_of_add_mem_left (ρ.1.isFaceOf.le (hg ρ).1) hremσ
      (hsum_split ▸ intrinsicInterior_subset huF)
  rw [← hint_eq]
  simpa [u, hF_eq] using huF

/-- For $m \in \sigma^\vee$ where $\sigma$ is a full-dimensional polyhedral cone,
$H_m \cap \sigma = \{0\}$ if and only if $m$ lies in the interior of the dual cone $\sigma^\vee$
(in `StrongDual ℝ V`). -/
theorem ker_inter_cone_eq_zero_iff_mem_interior_dual {σ : PointedCone ℝ V} (hσ : σ.FG)
    (hfull : (interior (σ : Set V)).Nonempty)
    {m : StrongDual ℝ V} (hm : ∀ v ∈ σ, 0 ≤ m v) :
    (hyperplane (m : Module.Dual ℝ V) ∩ (σ : Set V) = {(0 : V)}) ↔
      m ∈ interior {f : StrongDual ℝ V | ∀ v ∈ σ, 0 ≤ f v} := by
  let dualSet : Set (StrongDual ℝ V) := {f : StrongDual ℝ V | ∀ v ∈ σ, 0 ≤ f v}
  have h_char : hyperplane (m : Module.Dual ℝ V) ∩ (σ : Set V) = {(0 : V)} ↔
      ∀ v ∈ σ, v ≠ 0 → 0 < m v := by
    constructor
    · intro hEq v hvσ hv0
      refine lt_of_le_of_ne (hm v hvσ) fun h0 ↦ hv0 ?_
      have hv_mem : v ∈ hyperplane (m : Module.Dual ℝ V) ∩ (σ : Set V) :=
        ⟨mem_hyperplane_iff.mpr h0.symm, hvσ⟩
      rw [hEq, Set.mem_singleton_iff] at hv_mem
      exact hv_mem
    · intro hpos
      ext v
      simp only [Set.mem_inter_iff, mem_hyperplane_iff, ContinuousLinearMap.coe_coe,
        SetLike.mem_coe, Set.mem_singleton_iff]
      refine ⟨fun ⟨hmv, hvσ⟩ ↦ by_contra fun hv0 ↦ (hpos v hvσ hv0).ne' hmv, ?_⟩
      rintro rfl
      exact ⟨map_zero m, σ.zero_mem⟩
  rw [h_char]
  constructor
  · intro hpos
    by_cases hsub : Subsingleton V
    · have hdual_univ : {f : StrongDual ℝ V | ∀ v ∈ σ, 0 ≤ f v} = Set.univ := by
        ext f
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro v _
        rw [Subsingleton.elim v 0, map_zero]
      rw [hdual_univ, interior_univ]
      exact Set.mem_univ m
    have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    have hK_compact : IsCompact (Metric.sphere (0 : V) 1 ∩ (σ : Set V)) :=
      (isCompact_sphere (0 : V) 1).inter_right (PointedCone.FG.isClosed hσ)
    have hσ_ne_bot : σ ≠ ⊥ := by
      intro hbot
      obtain ⟨p, hp_int⟩ := hfull
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
      obtain ⟨y, hy_ne⟩ := exists_ne (0 : V)
      let w : V := p + ((r / (2 * ‖y‖)) • y)
      have hw_ball : w ∈ Metric.ball p r := by
        rw [Metric.mem_ball, show w = p + ((r / (2 * ‖y‖)) • y) from rfl, dist_self_add_left,
          norm_smul, Real.norm_eq_abs]
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
        rw [abs_of_pos (by positivity)]
        calc
          r / (2 * ‖y‖) * ‖y‖ = r / 2 := by field_simp [hy_pos.ne']
          _ < r := half_lt_self hr_pos
      have hwσ : w ∈ σ := interior_subset (hr_ball hw_ball)
      have hpσ : p ∈ σ := interior_subset hp_int
      rw [hbot] at hwσ hpσ
      have hw0 : w = 0 := hwσ
      have hp0 : p = 0 := hpσ
      have : (r / (2 * ‖y‖)) • y = 0 := by simpa [w, hp0] using hw0
      have hcoef : r / (2 * ‖y‖) ≠ 0 := by positivity
      exact hy_ne ((smul_eq_zero.mp this).resolve_left hcoef)
    have hK_ne : (Metric.sphere (0 : V) 1 ∩ (σ : Set V)).Nonempty := by
      obtain ⟨v₀, hv₀σ, hv₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hσ_ne_bot
      have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀0
      refine ⟨‖v₀‖⁻¹ • v₀, ?_, σ.smul_mem (inv_nonneg.mpr hv₀_pos.le) hv₀σ⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hv₀_pos), inv_mul_cancel₀ hv₀_pos.ne']
    obtain ⟨u, huK, hu_min⟩ :=
      hK_compact.exists_isMinOn hK_ne m.continuous.continuousOn
    have hu_pos : 0 < m u := by
      have hu_norm : ‖u‖ = 1 := by simpa using huK.1
      have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
      exact hpos u huK.2 hu_ne
    refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨m u, hu_pos, ?_⟩)
    intro f hf_ball v hvσ
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let uv : V := ‖v‖⁻¹ • v
      have huvK : uv ∈ Metric.sphere (0 : V) 1 ∩ (σ : Set V) := by
        refine ⟨?_, σ.smul_mem (inv_nonneg.mpr hv_pos.le) hvσ⟩
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
      have hdist : ‖f - m‖ < m u := by simpa [dist_eq_norm] using hf_ball
      have hbound : |(f - m) uv| ≤ ‖f - m‖ * ‖uv‖ := (f - m).le_opNorm uv
      have huv_norm : ‖uv‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
          inv_mul_cancel₀ hv_pos.ne']
      rw [huv_norm, mul_one] at hbound
      have hfuv_pos : 0 ≤ f uv := by
        have h1 : m uv - f uv ≤ |(f - m) uv| := by
          simpa [sub_apply] using neg_le_abs ((f - m) uv)
        have h2 : m u ≤ m uv := hu_min huvK
        linarith
      have hv_eq : v = ‖v‖ • uv := by
        simp [uv, smul_smul, mul_inv_cancel₀ hv_pos.ne']
      rw [hv_eq, map_smul, smul_eq_mul]
      exact mul_nonneg hv_pos.le hfuv_pos
  · intro hm_int v hvσ hv0
    refine lt_of_le_of_ne (hm v hvσ) fun hm0 ↦ ?_
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior m hm_int
    let g₀ : StrongDual ℝ V := (InnerProductSpace.toDual ℝ V) v
    have hg₀_ne : g₀ ≠ 0 := by
      intro h0
      exact hv0 ((InnerProductSpace.toDual ℝ V).injective (by simpa [g₀] using h0))
    have hg₀_pos : 0 < ‖g₀‖ := norm_pos_iff.mpr hg₀_ne
    let δ : ℝ := r / (2 * ‖g₀‖)
    have hδ_pos : 0 < δ := by positivity
    let f : StrongDual ℝ V := m - δ • g₀
    have hf_ball : f ∈ Metric.ball m r := by
      rw [Metric.mem_ball, dist_eq_norm, show f - m = -(δ • g₀) by simp [f], norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos hδ_pos]
      calc
        δ * ‖g₀‖ = r / 2 := by dsimp [δ]; field_simp [hg₀_pos.ne']
        _ < r := half_lt_self hr_pos
    have hf_dual : f ∈ dualSet := interior_subset (hr_sub hf_ball)
    have hfv_nn : 0 ≤ f v := hf_dual v hvσ
    have hfv_neg : f v = -δ * ‖v‖ ^ 2 := by
      simp only [f, sub_apply, smul_apply, smul_eq_mul,
        ← hm0, zero_sub, g₀, InnerProductSpace.toDual_apply_apply,
        real_inner_self_eq_norm_sq]
      ring
    have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
    linarith [mul_pos hδ_pos hv_sq]

/-- Cross-section proposition for full-dimensional salient polyhedral cones:
(1) the sum of extreme-ray generators of $\sigma$ lies in $\mathrm{int}(\sigma)$, and
(2) for $m \in \sigma^\vee$, $H_m \cap \sigma = \{0\}$ iff $m \in \mathrm{int}(\sigma^\vee)$. -/
theorem cross_section_poly_cone {σ : PointedCone ℝ V} (hσ : σ.FG)
    (hsal : (σ : ConvexCone ℝ V).Salient) (hfull : (interior (σ : Set V)).Nonempty) :
    (let _ := TauCeti.Toric.ToricRay.finite_of_fg hσ
     let _ := Fintype.ofFinite (TauCeti.Toric.ToricRay σ)
     ∀ g : TauCeti.Toric.ToricRay σ → V,
       (∀ ρ : TauCeti.Toric.ToricRay σ, g ρ ∈ ρ ∧ g ρ ≠ 0) →
       (∑ ρ : TauCeti.Toric.ToricRay σ, g ρ) ∈ interior (σ : Set V)) ∧
    ∀ m : StrongDual ℝ V, (∀ v ∈ σ, 0 ≤ m v) →
      ((hyperplane (m : Module.Dual ℝ V) ∩ (σ : Set V) = {(0 : V)}) ↔
        m ∈ interior {f : StrongDual ℝ V | ∀ v ∈ σ, 0 ≤ f v}) :=
  ⟨fun g hg ↦ sum_hull_generators_mem_interior hσ hsal hfull g hg,
    fun _ hm ↦ ker_inter_cone_eq_zero_iff_mem_interior_dual hσ hfull hm⟩

end ConeInteriorAndHyperplanes

end Papers.arxiv_2102_02686
