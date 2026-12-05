module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Manish Krishan Lal,
   Xianfu Wang, "The projection onto the cross", arXiv:2108.04382 (v2),
   https://arxiv.org/abs/2108.04382. Original paper copyright (c) 2021-2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Sequences

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The Projection onto the Cross: Introduction and Known Results

This module formalizes Sections 1 and 2 of Bauschke, Lal, and Wang, *The projection onto the
cross* (`arXiv:2108.04382v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_04382.cross`, `bilinearConstraintSet`, `dualCone`,
  `conicComplementaritySet`, `IsProximinal`.
- `Papers.arxiv_2108_04382.convexHull_cross`, `not_convex_cross`.
- `Papers.arxiv_2108_04382.isClosed_cross`, `isProximinal_cross_of_finiteDimensional`,
  `seqClosure_toWeakSpace_cross`, `closure_toWeakSpace_cross`,
  `not_isSeqClosed_toWeakSpace_cross`, `not_isClosed_toWeakSpace_cross`.
- `Papers.arxiv_2108_04382.existsUnique_lagrange_multiplier_of_isLocalMinOn`.
- `Papers.arxiv_2108_04382.blockOp`, `blockOpEquiv`, `blockOp_comp_neg`,
  `neg_comp_blockOp`.
- `Papers.arxiv_2108_04382.sphericalCoords`, `IsValidSphericalAngles`,
  `norm_sphericalCoords`, `surjective_sphericalCoords_sphere`,
  `existsUnique_sphericalCoords_two`, `existsUnique_sphericalCoords_of_tail_ne_zero`,
  `sphericalCoords_not_mem_unitSphere_of_ne_one`,
  `sphericalCoords_three_north_pole_not_unique`.

## Source correspondence

- Section 1 (`e:defC`, bilinear constraint set, conic complementarity set):
  `cross`, `bilinearConstraintSet`, `dualCone`, `conicComplementaritySet`, `IsProximinal`.
- Section 1, Lemma on convex hull of the cross: `convexHull_cross`, `not_convex_cross`.
- Section 1, Lemma on weak (sequential) closure of the cross: `isClosed_cross`,
  `isProximinal_cross_of_finiteDimensional`, `seqClosure_toWeakSpace_cross`,
  `closure_toWeakSpace_cross`, `not_isSeqClosed_toWeakSpace_cross`,
  `not_isClosed_toWeakSpace_cross`.
- Section 2, Lagrange multiplier fact (`f:Bert1`):
  `existsUnique_lagrange_multiplier_of_isLocalMinOn`.
- Section 2, 2x2 block operator inverse lemma (`l:2x2`): `blockOp`, `blockOpEquiv`.
- Section 2, spherical coordinates parametrization (`f:para`): `sphericalCoords`,
  `sphericalCoords_def`, `sphericalCoords_of_lt`, `IsValidSphericalAngles`,
  `isValidSphericalAngles_def`, `isValidSphericalAngles_iff`, `norm_sphericalCoords`,
  `surjective_sphericalCoords_sphere`, `existsUnique_sphericalCoords_two`,
  `existsUnique_sphericalCoords_of_tail_ne_zero`.

## Formalization Notes

- In Section 2 (`f:para`), the compiled source writes `x ∈ 𝕊` (the unit sphere) alongside
  arbitrary `ρ > 0` in the coordinate formulas and claims uniqueness on `[0, π]^{n-2} × [0, 2π)`.
  Witnesses `sphericalCoords_not_mem_unitSphere_of_ne_one` and
  `sphericalCoords_three_north_pole_not_unique` document that radius `ρ` parametrizes the sphere
  of radius `ρ` (not the unit sphere when `ρ ≠ 1`) and that uniqueness for `n ≥ 3` requires
  restricting away from the polar locus where a latitude angle is `0` or `π`.
-/

@[expose] public section

open Filter Function Metric Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2108_04382

section CrossDefinitions

/-- The cross in the product inner product space `WithLp 2 (X × X)`, consisting of all pairs
`(x, y)` of orthogonal vectors `⟪x, y⟫ = 0`. -/
def cross (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    Set (WithLp 2 (X × X)) :=
  {p | ⟪(WithLp.ofLp p).1, (WithLp.ofLp p).2⟫ = 0}

/-- Definitional unfolding of `cross`. -/
theorem cross_def (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    cross X = {p | ⟪(WithLp.ofLp p).1, (WithLp.ofLp p).2⟫ = 0} := rfl

/-- The bilinear constraint set `C_γ = {(x, y) ∈ X × X | ⟪x, y⟫ = γ}`. -/
def bilinearConstraintSet (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (γ : ℝ) : Set (WithLp 2 (X × X)) :=
  {p | ⟪(WithLp.ofLp p).1, (WithLp.ofLp p).2⟫ = γ}

/-- Definitional unfolding of `bilinearConstraintSet`. -/
theorem bilinearConstraintSet_def (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (γ : ℝ) :
    bilinearConstraintSet X γ = {p | ⟪(WithLp.ofLp p).1, (WithLp.ofLp p).2⟫ = γ} := rfl

section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Membership characterization of `cross`. -/
@[simp, grind =]
theorem mem_cross_iff {p : WithLp 2 (X × X)} :
    p ∈ cross X ↔ ⟪(WithLp.ofLp p).1, (WithLp.ofLp p).2⟫ = 0 := Iff.rfl

/-- Membership characterization of `cross` on `WithLp.toLp 2 (x, y)`. -/
theorem toLp_mem_cross_iff {x y : X} :
    WithLp.toLp 2 (x, y) ∈ cross X ↔ ⟪x, y⟫ = 0 := Iff.rfl

/-- The origin belongs to `cross X`. -/
theorem zero_mem_cross : (0 : WithLp 2 (X × X)) ∈ cross X := by simp

/-- `cross X` is nonempty. -/
theorem cross_nonempty : (cross X).Nonempty := ⟨0, zero_mem_cross⟩

/-- Every pair `(x, 0)` belongs to `cross X`. -/
theorem fst_zero_mem_cross (x : X) : WithLp.toLp 2 (x, (0 : X)) ∈ cross X := by simp

/-- Every pair `(0, y)` belongs to `cross X`. -/
theorem snd_zero_mem_cross (y : X) : WithLp.toLp 2 ((0 : X), y) ∈ cross X := by simp

/-- `cross X` is closed under scalar multiplication (a cone). -/
theorem smul_mem_cross (c : ℝ) {p : WithLp 2 (X × X)} (hp : p ∈ cross X) :
    c • p ∈ cross X := by
  rw [mem_cross_iff] at hp ⊢
  change ⟪c • (WithLp.ofLp p).1, c • (WithLp.ofLp p).2⟫ = 0
  rw [inner_smul_left, inner_smul_right, hp, mul_zero, mul_zero]

/-- Swapping coordinates preserves membership in `cross X`. -/
theorem swap_mem_cross_iff {x y : X} :
    WithLp.toLp 2 (y, x) ∈ cross X ↔ WithLp.toLp 2 (x, y) ∈ cross X := by
  simp only [toLp_mem_cross_iff, real_inner_comm]

/-- Swapping coordinates maps `cross X` into `cross X`. -/
theorem swap_mem_cross {x y : X} (h : WithLp.toLp 2 (x, y) ∈ cross X) :
    WithLp.toLp 2 (y, x) ∈ cross X := swap_mem_cross_iff.2 h

/-- Membership characterization of `bilinearConstraintSet`. -/
@[simp, grind =]
theorem mem_bilinearConstraintSet_iff {γ : ℝ} {p : WithLp 2 (X × X)} :
    p ∈ bilinearConstraintSet X γ ↔ ⟪(WithLp.ofLp p).1, (WithLp.ofLp p).2⟫ = γ := Iff.rfl

/-- Membership characterization of `bilinearConstraintSet` on `WithLp.toLp 2 (x, y)`. -/
theorem toLp_mem_bilinearConstraintSet_iff {γ : ℝ} {x y : X} :
    WithLp.toLp 2 (x, y) ∈ bilinearConstraintSet X γ ↔ ⟪x, y⟫ = γ := Iff.rfl

/-- At `γ = 0`, `bilinearConstraintSet X 0` coincides with `cross X`. -/
@[simp]
theorem bilinearConstraintSet_zero : bilinearConstraintSet X 0 = cross X := rfl

/-- The positive dual cone `K^⊕ = {y ∈ X | ∀ x ∈ K, 0 ≤ ⟪x, y⟫}` of a set `K ⊆ X`. -/
def dualCone (K : Set X) : Set X := {y : X | ∀ x ∈ K, 0 ≤ ⟪x, y⟫}

/-- Definitional unfolding of `dualCone`. -/
theorem dualCone_def (K : Set X) : dualCone K = {y : X | ∀ x ∈ K, 0 ≤ ⟪x, y⟫} := rfl

/-- Membership characterization of `dualCone`. -/
@[simp, grind =]
theorem mem_dualCone_iff {K : Set X} {y : X} :
    y ∈ dualCone K ↔ ∀ x ∈ K, 0 ≤ ⟪x, y⟫ := Iff.rfl

/-- The conic complementarity set `C ∩ (K × K^⊕)`. -/
def conicComplementaritySet (K : Set X) : Set (WithLp 2 (X × X)) :=
  cross X ∩ {p | (WithLp.ofLp p).1 ∈ K ∧ (WithLp.ofLp p).2 ∈ dualCone K}

/-- Definitional unfolding of `conicComplementaritySet`. -/
theorem conicComplementaritySet_def (K : Set X) :
    conicComplementaritySet K =
      cross X ∩ {p | (WithLp.ofLp p).1 ∈ K ∧ (WithLp.ofLp p).2 ∈ dualCone K} := rfl

/-- Membership characterization of `conicComplementaritySet`. -/
@[simp, grind =]
theorem mem_conicComplementaritySet_iff {K : Set X} {p : WithLp 2 (X × X)} :
    p ∈ conicComplementaritySet K ↔
      p ∈ cross X ∧ (WithLp.ofLp p).1 ∈ K ∧ (WithLp.ofLp p).2 ∈ dualCone K := Iff.rfl

/-- Membership characterization of `conicComplementaritySet` on `WithLp.toLp 2 (x, y)`. -/
theorem toLp_mem_conicComplementaritySet_iff {K : Set X} {x y : X} :
    WithLp.toLp 2 (x, y) ∈ conicComplementaritySet K ↔
      ⟪x, y⟫ = 0 ∧ x ∈ K ∧ y ∈ dualCone K := Iff.rfl

end

/-- A set `S` in a pseudometric space is proximinal if every point admits at least one nearest
point in `S`. -/
def IsProximinal {M : Type*} [PseudoMetricSpace M] (S : Set M) : Prop :=
  ∀ x : M, (VariationalAnalysis.nearestPts S x).Nonempty

/-- Definitional unfolding of `IsProximinal`. -/
theorem isProximinal_def {M : Type*} [PseudoMetricSpace M] (S : Set M) :
    IsProximinal S = ∀ x : M, (VariationalAnalysis.nearestPts S x).Nonempty := rfl

/-- Equivalence characterization of `IsProximinal`. -/
@[simp, grind =]
theorem isProximinal_iff {M : Type*} [PseudoMetricSpace M] {S : Set M} :
    IsProximinal S ↔ ∀ x : M, (VariationalAnalysis.nearestPts S x).Nonempty := Iff.rfl

end CrossDefinitions

section CrossGeometry

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The convex hull of `cross X` is the entire product space `WithLp 2 (X × X)`. -/
theorem convexHull_cross : convexHull ℝ (cross X) = Set.univ := by
  rw [eq_univ_iff_forall]
  intro p
  set p₁ : WithLp 2 (X × X) := WithLp.toLp 2 ((2 : ℝ) • (WithLp.ofLp p).1, (0 : X))
  set p₂ : WithLp 2 (X × X) := WithLp.toLp 2 ((0 : X), (2 : ℝ) • (WithLp.ofLp p).2)
  have hp₁ : p₁ ∈ convexHull ℝ (cross X) := subset_convexHull ℝ (cross X) (by simp [p₁])
  have hp₂ : p₂ ∈ convexHull ℝ (cross X) := subset_convexHull ℝ (cross X) (by simp [p₂])
  have hconv := (convex_convexHull ℝ (cross X)) hp₁ hp₂
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have heq : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = p := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [p₁, p₂, smul_smul]
  rwa [heq] at hconv

/-- Whenever `X` is nontrivial, `cross X` is not convex. -/
theorem not_convex_cross [Nontrivial X] : ¬ Convex ℝ (cross X) := by
  intro hconv
  obtain ⟨u, hu⟩ := exists_ne (0 : X)
  have h1 : WithLp.toLp 2 ((2 : ℝ) • u, (0 : X)) ∈ cross X := by simp
  have h2 : WithLp.toLp 2 ((0 : X), (2 : ℝ) • u) ∈ cross X := by simp
  have hmid := hconv h1 h2
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have heq : (1 / 2 : ℝ) • WithLp.toLp 2 ((2 : ℝ) • u, (0 : X)) +
      (1 / 2 : ℝ) • WithLp.toLp 2 ((0 : X), (2 : ℝ) • u) = WithLp.toLp 2 (u, u) := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [smul_smul]
  rw [heq, toLp_mem_cross_iff, inner_self_eq_zero] at hmid
  exact hu hmid

/-- The cross `cross X` is closed in `WithLp 2 (X × X)`. -/
theorem isClosed_cross : IsClosed (cross X) := by
  have hcont : Continuous fun p : WithLp 2 (X × X) ↦
      ⟪(WithLp.ofLp p).1, (WithLp.ofLp p).2⟫ := by
    have hof : Continuous (fun p : WithLp 2 (X × X) ↦ WithLp.ofLp p) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ X X).continuous
    exact (continuous_fst.comp hof).inner (continuous_snd.comp hof)
  exact isClosed_eq hcont continuous_const

/-- In a finite-dimensional real inner product space, `cross X` is proximinal. -/
theorem isProximinal_cross_of_finiteDimensional [FiniteDimensional ℝ X] :
    IsProximinal (cross X) := by
  have : FiniteDimensional ℝ (WithLp 2 (X × X)) :=
    Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (X × X)).symm
  have : ProperSpace (WithLp 2 (X × X)) := FiniteDimensional.proper ℝ _
  exact VariationalAnalysis.nonempty_nearestPts_of_isClosed cross_nonempty isClosed_cross

private theorem exists_orthonormal_seq_of_not_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hE : ¬ FiniteDimensional ℝ E) :
    ∃ e : ℕ → E, Orthonormal ℝ e := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ E
  have hinf : Infinite w := by
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    have hwfin : w.Finite := Set.finite_coe_iff.1 hnot
    have hspan_fin : FiniteDimensional ℝ (Submodule.span ℝ w) :=
      FiniteDimensional.span_of_finite ℝ hwfin
    have hclosed : IsClosed (Submodule.span ℝ w : Set E) :=
      Submodule.isClosed_of_finiteDimensional _
    have hd : (Submodule.span ℝ (Set.range b)).topologicalClosure = ⊤ := b.dense_span
    have hrange : Set.range b = w := by
      rw [hb]
      exact Subtype.range_coe
    rw [hrange] at hd
    have hcl : (Submodule.span ℝ w).topologicalClosure = Submodule.span ℝ w :=
      SetLike.ext'_iff.2 hclosed.closure_eq
    rw [hcl] at hd
    have htop : FiniteDimensional ℝ (⊤ : Submodule ℝ E) := by rwa [← hd]
    exact hE (Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule ℝ E) ≃ₗ[ℝ] E))
  let ι : ℕ ↪ w := Infinite.natEmbedding w
  exact ⟨fun n ↦ b (ι n), b.orthonormal.comp ι ι.injective⟩

/-- In an infinite-dimensional real Hilbert space, the weak sequential closure of `cross X` is the
entire product space `WeakSpace ℝ (WithLp 2 (X × X))`. -/
theorem seqClosure_toWeakSpace_cross [CompleteSpace X] (hX : ¬ FiniteDimensional ℝ X) :
    seqClosure (toWeakSpace ℝ (WithLp 2 (X × X)) '' cross X) = Set.univ := by
  rw [eq_univ_iff_forall]
  intro q
  obtain ⟨p, rfl⟩ := (toWeakSpace ℝ (WithLp 2 (X × X))).surjective q
  set x : X := (WithLp.ofLp p).1
  set y : X := (WithLp.ofLp p).2
  let V : Submodule ℝ X := Submodule.span ℝ ({x, y} : Set X)
  have hVfin : FiniteDimensional ℝ V :=
    FiniteDimensional.span_of_finite ℝ (Set.Finite.insert x (Set.finite_singleton y))
  have hVcomp : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hVperp_closed : IsClosed (Vᗮ : Set X) := V.isClosed_orthogonal
  have hVperp_comp : CompleteSpace Vᗮ := hVperp_closed.completeSpace_coe
  have hVperp_inf : ¬ FiniteDimensional ℝ Vᗮ := by
    intro hfin
    have hprod_fin : FiniteDimensional ℝ (WithLp 2 (V × Vᗮ)) :=
      Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (V × Vᗮ)).symm
    exact hX (Module.Finite.equiv V.orthogonalDecomposition.toLinearEquiv.symm)
  obtain ⟨e₀, he₀⟩ := exists_orthonormal_seq_of_not_finiteDimensional hVperp_inf
  let e : ℕ → X := fun n ↦ (e₀ n : X)
  have he : Orthonormal ℝ e := by
    refine ⟨fun n ↦ by simpa [e] using he₀.1 n, fun {i j} hij ↦ ?_⟩
    simpa [e] using he₀.2 hij
  have hex : ∀ n, ⟪x, e n⟫ = 0 := fun n ↦ by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' V (e n)).1 (e₀ n).2 x (Submodule.subset_span (by simp))
  have hey : ∀ n, ⟪e n, y⟫ = 0 := fun n ↦
    (Submodule.mem_orthogonal' V (e n)).1 (e₀ n).2 y (Submodule.subset_span (by simp))
  let ζ : ℝ := ⟪x, y⟫
  let seq : ℕ → WithLp 2 (X × X) := fun n ↦ WithLp.toLp 2 (x + ζ • e n, y - e n)
  have hseq_mem : ∀ n, seq n ∈ cross X := by
    intro n
    have hself : ⟪e n, e n⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, he.1 n, one_pow]
    rw [toLp_mem_cross_iff, inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, hex n, hey n, hself]
    ring
  refine ⟨fun n ↦ toWeakSpace ℝ (WithLp 2 (X × X)) (seq n),
    fun n ↦ ⟨seq n, hseq_mem n, rfl⟩, ?_⟩
  have hinj : Function.Injective (topDualPairing ℝ (WithLp 2 (X × X))).flip := by
    intro a b hab
    exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun f ↦
      DFunLike.congr_fun hab f
  let B := (topDualPairing ℝ (WithLp 2 (X × X))).flip
  refine (WeakBilin.tendsto_iff_forall_eval_tendsto B hinj).2 fun f ↦ ?_
  let w : WithLp 2 (X × X) := (InnerProductSpace.toDual ℝ (WithLp 2 (X × X))).symm f
  have hf_eq : ∀ u : WithLp 2 (X × X), f u = ⟪w, u⟫ := fun u ↦ by
    simp [w]
  set w₁ : X := (WithLp.ofLp w).1
  set w₂ : X := (WithLp.ofLp w).2
  have hinner_tendsto : ∀ u : X, Tendsto (fun n ↦ ⟪u, e n⟫) atTop (𝓝 0) := fun u ↦ by
    have hsq : Tendsto (fun n ↦ ‖⟪e n, u⟫‖ ^ 2) atTop (𝓝 0) :=
      (he.inner_products_summable u).tendsto_atTop_zero
    have hnorm : Tendsto (fun n ↦ |⟪e n, u⟫|) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq_eq_abs] using (Real.continuous_sqrt.tendsto 0).comp hsq
    have hzero : Tendsto (fun n ↦ ⟪e n, u⟫) atTop (𝓝 0) :=
      (tendsto_zero_iff_abs_tendsto_zero (fun n ↦ ⟪e n, u⟫)).2 hnorm
    simpa only [real_inner_comm] using hzero
  have hw₁ := hinner_tendsto w₁
  have hw₂ := hinner_tendsto w₂
  have hval : ∀ n,
      B (toWeakSpace ℝ _ (seq n)) f =
        ⟪w₁, x⟫ + ⟪w₂, y⟫ + ζ * ⟪w₁, e n⟫ - ⟪w₂, e n⟫ := fun n ↦ by
    change f (seq n) = _
    rw [hf_eq, WithLp.prod_inner_apply]
    simp [seq, w₁, w₂, inner_add_right, inner_sub_right, inner_smul_right]
    ring
  have hlim : B (toWeakSpace ℝ _ p) f = ⟪w₁, x⟫ + ⟪w₂, y⟫ := by
    change f p = _
    rw [hf_eq, WithLp.prod_inner_apply]
  simp_rw [hval, hlim]
  have hcomb : Tendsto (fun n ↦ ⟪w₁, x⟫ + ⟪w₂, y⟫ + ζ * ⟪w₁, e n⟫ - ⟪w₂, e n⟫)
      atTop (𝓝 (⟪w₁, x⟫ + ⟪w₂, y⟫ + ζ * 0 - 0)) :=
    ((tendsto_const_nhds.add (tendsto_const_nhds.mul hw₁)).sub hw₂)
  simpa using hcomb

/-- In an infinite-dimensional real Hilbert space, the weak closure of `cross X` is the entire
product space `WeakSpace ℝ (WithLp 2 (X × X))`. -/
theorem closure_toWeakSpace_cross [CompleteSpace X] (hX : ¬ FiniteDimensional ℝ X) :
    closure (toWeakSpace ℝ (WithLp 2 (X × X)) '' cross X) = Set.univ :=
  Set.eq_univ_of_univ_subset
    ((seqClosure_toWeakSpace_cross hX).symm.subset.trans seqClosure_subset_closure)

/-- In an infinite-dimensional real Hilbert space, `cross X` is not weakly sequentially closed. -/
theorem not_isSeqClosed_toWeakSpace_cross [CompleteSpace X] (hX : ¬ FiniteDimensional ℝ X) :
    ¬ IsSeqClosed (toWeakSpace ℝ (WithLp 2 (X × X)) '' cross X) := by
  intro hsc
  have huniv : toWeakSpace ℝ (WithLp 2 (X × X)) '' cross X = Set.univ := by
    rw [← hsc.seqClosure_eq, seqClosure_toWeakSpace_cross hX]
  have hnontriv : Nontrivial X := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact hX inferInstance
  obtain ⟨u, hu⟩ := exists_ne (0 : X)
  have hmem : toWeakSpace ℝ (WithLp 2 (X × X)) (WithLp.toLp 2 (u, u)) ∈
      toWeakSpace ℝ (WithLp 2 (X × X)) '' cross X := by
    rw [huniv]
    trivial
  rcases hmem with ⟨q, hq, hqe⟩
  have hqp : q = WithLp.toLp 2 (u, u) := (toWeakSpace ℝ (WithLp 2 (X × X))).injective hqe
  rw [hqp, toLp_mem_cross_iff, inner_self_eq_zero] at hq
  exact hu hq

/-- In an infinite-dimensional real Hilbert space, `cross X` is not weakly closed. -/
theorem not_isClosed_toWeakSpace_cross [CompleteSpace X] (hX : ¬ FiniteDimensional ℝ X) :
    ¬ IsClosed (toWeakSpace ℝ (WithLp 2 (X × X)) '' cross X) :=
  fun hc ↦ not_isSeqClosed_toWeakSpace_cross hX hc.isSeqClosed

end CrossGeometry

section KnownResults

/-- Lagrange multiplier existence and uniqueness at a local minimizer of a `C^1` function `f`
subject to a single `C^1` equality constraint `h x = 0` with nonvanishing gradient
`gradient h xStar ≠ 0` in a real Hilbert space. -/
theorem existsUnique_lagrange_multiplier_of_isLocalMinOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f h : E → ℝ} {xStar : E}
    (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h)
    (hx_eq : h xStar = 0)
    (hmin : IsLocalMinOn f {x : E | h x = 0} xStar)
    (hgrad : gradient h xStar ≠ 0) :
    ∃! lam : ℝ, gradient f xStar + lam • gradient h xStar = 0 := by
  have hsf : HasStrictFDerivAt f (fderiv ℝ f xStar) xStar := hf.hasStrictFDerivAt one_ne_zero
  have hsh : HasStrictFDerivAt h (fderiv ℝ h xStar) xStar := hh.hasStrictFDerivAt one_ne_zero
  have hset : {x : E | h x = 0} = {x : E | h x = h xStar} := by
    simp [hx_eq]
  rw [hset] at hmin
  have hextr : IsLocalExtrOn f {x : E | h x = h xStar} xStar := Or.inl hmin
  obtain ⟨a, b, hab, hlin⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt_1d hsh hsf
  have hgrad_lin : a • gradient h xStar + b • gradient f xStar = 0 := by
    have := congrArg (InnerProductSpace.toDual ℝ E).symm hlin
    simpa only [map_add, map_smul, map_zero, gradient] using this
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_smul, add_zero] at hgrad_lin
    have ha : a ≠ 0 := fun ha0 ↦ hab (Prod.ext ha0 hb0)
    exact hgrad ((smul_eq_zero.1 hgrad_lin).resolve_left ha)
  refine ⟨a / b, ?_, ?_⟩
  · dsimp only
    have hmul := congrArg (fun v : E ↦ b⁻¹ • v) hgrad_lin
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hb, one_smul, smul_zero] at hmul
    rw [add_comm, div_eq_mul_inv, mul_comm]
    exact hmul
  · intro lam hlam
    have hmul : (a / b) • gradient h xStar + gradient f xStar = 0 := by
      have h0 := congrArg (fun v : E ↦ b⁻¹ • v) hgrad_lin
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hb, one_smul, smul_zero] at h0
      rwa [div_eq_mul_inv, mul_comm]
    have hdiff : (lam - a / b) • gradient h xStar = 0 := by
      calc
        (lam - a / b) • gradient h xStar
            = (gradient f xStar + lam • gradient h xStar) -
              ((a / b) • gradient h xStar + gradient f xStar) := by
          rw [sub_smul]
          abel
        _ = 0 := by rw [hlam, hmul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 hdiff).resolve_right hgrad)

section BlockOperator

/-- The 2x2 block continuous linear operator `(x, y) ↦ (x + lam • y, lam • x + y)` on
`WithLp 2 (X × X)`. -/
def blockOp (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] (lam : ℝ) :
    WithLp 2 (X × X) →L[ℝ] WithLp 2 (X × X) where
  toLinearMap :=
    { toFun := fun p ↦
        WithLp.toLp 2 ((WithLp.ofLp p).1 + lam • (WithLp.ofLp p).2,
          lam • (WithLp.ofLp p).1 + (WithLp.ofLp p).2)
      map_add' := fun p q ↦ by
        apply WithLp.ofLp_injective 2
        ext <;> simp [smul_add] <;> abel
      map_smul' := fun c p ↦ by
        apply WithLp.ofLp_injective 2
        ext <;> simp [smul_add, smul_comm c lam] }
  cont := by
    have hof : Continuous (fun p : WithLp 2 (X × X) ↦ WithLp.ofLp p) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ X X).continuous
    have h1 := continuous_fst.comp hof
    have h2 := continuous_snd.comp hof
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.continuous.comp
      ((h1.add (h2.const_smul lam)).prodMk ((h1.const_smul lam).add h2))

section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Definitional unfolding of `blockOp`. -/
theorem blockOp_def (lam : ℝ) (p : WithLp 2 (X × X)) :
    blockOp X lam p =
      WithLp.toLp 2 ((WithLp.ofLp p).1 + lam • (WithLp.ofLp p).2,
        lam • (WithLp.ofLp p).1 + (WithLp.ofLp p).2) := rfl

/-- Coordinate application formula for `blockOp`. -/
@[simp, grind =]
theorem blockOp_apply (lam : ℝ) (p : WithLp 2 (X × X)) :
    blockOp X lam p =
      WithLp.toLp 2 ((WithLp.ofLp p).1 + lam • (WithLp.ofLp p).2,
        lam • (WithLp.ofLp p).1 + (WithLp.ofLp p).2) := rfl

/-- Evaluation of `blockOp` on `WithLp.toLp 2 (x, y)`. -/
@[simp, grind =]
theorem blockOp_toLp (lam : ℝ) (x y : X) :
    blockOp X lam (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (x + lam • y, lam • x + y) := rfl

/-- Composition of `blockOp X lam` and `blockOp X (-lam)` equals `(1 - lam ^ 2) • id`. -/
theorem blockOp_comp_neg (lam : ℝ) :
    (blockOp X lam).comp (blockOp X (-lam)) =
      (1 - lam ^ 2) • ContinuousLinearMap.id ℝ (WithLp 2 (X × X)) := by
  ext1 p
  apply WithLp.ofLp_injective 2
  ext <;> simp [smul_add, smul_smul, sub_smul] <;> module

/-- Composition of `blockOp X (-lam)` and `blockOp X lam` equals `(1 - lam ^ 2) • id`. -/
theorem neg_comp_blockOp (lam : ℝ) :
    (blockOp X (-lam)).comp (blockOp X lam) =
      (1 - lam ^ 2) • ContinuousLinearMap.id ℝ (WithLp 2 (X × X)) := by
  ext1 p
  apply WithLp.ofLp_injective 2
  ext <;> simp [smul_add, smul_smul, sub_smul] <;> module

end

/-- When `lam ∉ {-1, 1}`, `blockOp X lam` is a continuous linear equivalence on
`WithLp 2 (X × X)` with inverse `(1 / (1 - lam ^ 2)) • blockOp X (-lam)`. -/
noncomputable def blockOpEquiv (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (lam : ℝ) (hlam : lam ∉ ({-1, 1} : Set ℝ)) :
    WithLp 2 (X × X) ≃L[ℝ] WithLp 2 (X × X) where
  toFun := blockOp X lam
  map_add' := (blockOp X lam).map_add
  map_smul' := (blockOp X lam).map_smul
  invFun := (1 / (1 - lam ^ 2)) • blockOp X (-lam)
  left_inv p := by
    have hne : 1 - lam ^ 2 ≠ 0 := by
      intro h0
      have hsq : lam ^ 2 = 1 := (sub_eq_zero.1 h0).symm
      rcases sq_eq_one_iff.1 hsq with rfl | rfl <;> simp at hlam
    have hcomp := congrArg (fun T : WithLp 2 (X × X) →L[ℝ] WithLp 2 (X × X) ↦ T p)
      (neg_comp_blockOp (X := X) lam)
    change (blockOp X (-lam)) ((blockOp X lam) p) = (1 - lam ^ 2) • p at hcomp
    change (1 / (1 - lam ^ 2)) • ((blockOp X (-lam)) ((blockOp X lam) p)) = p
    rw [hcomp, smul_smul, one_div, inv_mul_cancel₀ hne, one_smul]
  right_inv p := by
    have hne : 1 - lam ^ 2 ≠ 0 := by
      intro h0
      have hsq : lam ^ 2 = 1 := (sub_eq_zero.1 h0).symm
      rcases sq_eq_one_iff.1 hsq with rfl | rfl <;> simp at hlam
    have hcomp := congrArg (fun T : WithLp 2 (X × X) →L[ℝ] WithLp 2 (X × X) ↦ T p)
      (blockOp_comp_neg (X := X) lam)
    change (blockOp X lam) ((blockOp X (-lam)) p) = (1 - lam ^ 2) • p at hcomp
    change (blockOp X lam) ((1 / (1 - lam ^ 2)) • (blockOp X (-lam)) p) = p
    rw [map_smul, hcomp, smul_smul, one_div, inv_mul_cancel₀ hne, one_smul]
  continuous_toFun := (blockOp X lam).continuous
  continuous_invFun := ((1 / (1 - lam ^ 2)) • blockOp X (-lam)).continuous

section

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Application formula for `blockOpEquiv`. -/
@[simp]
theorem blockOpEquiv_apply (lam : ℝ) (hlam : lam ∉ ({-1, 1} : Set ℝ))
    (p : WithLp 2 (X × X)) :
    blockOpEquiv X lam hlam p = blockOp X lam p := rfl

/-- The forward continuous linear map of `blockOpEquiv` is `blockOp X lam`. -/
@[simp]
theorem blockOpEquiv_toContinuousLinearMap (lam : ℝ) (hlam : lam ∉ ({-1, 1} : Set ℝ)) :
    (blockOpEquiv X lam hlam).toContinuousLinearMap = blockOp X lam := rfl

/-- The inverse continuous linear map of `blockOpEquiv` is
`(1 / (1 - lam ^ 2)) • blockOp X (-lam)`. -/
@[simp]
theorem blockOpEquiv_symm_eq (lam : ℝ) (hlam : lam ∉ ({-1, 1} : Set ℝ)) :
    (blockOpEquiv X lam hlam).symm.toContinuousLinearMap =
      (1 / (1 - lam ^ 2)) • blockOp X (-lam) := rfl

/-- Evaluation of `(blockOpEquiv X lam hlam).symm`. -/
@[simp]
theorem blockOpEquiv_symm_apply (lam : ℝ) (hlam : lam ∉ ({-1, 1} : Set ℝ))
    (p : WithLp 2 (X × X)) :
    (blockOpEquiv X lam hlam).symm p = (1 / (1 - lam ^ 2)) • blockOp X (-lam) p := rfl

end

end BlockOperator

section SphericalCoordinates

/-- Spherical coordinate parametrization of radius `ρ` in `EuclideanSpace ℝ (Fin n)` for `n ≥ 2`
(and `0` for `n < 2`). The `n - 1` angles `θ : Fin (n - 1) → ℝ` give
`x i = ρ * cos (θ i) * ∏ j < i, sin (θ j)` for `i < n - 1`, and
`x (n - 1) = ρ * sin (θ (n - 2)) * ∏ j < n - 2, sin (θ j)`. -/
noncomputable def sphericalCoords (n : ℕ) (ρ : ℝ) (θ : Fin (n - 1) → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  if hn : n < 2 then 0 else
  WithLp.toLp 2 fun i : Fin n ↦
    if hi : i.1 + 1 < n then
      ρ * Real.cos (θ ⟨i.1, by omega⟩) * ∏ j : Fin i.1, Real.sin (θ ⟨j.1, by omega⟩)
    else
      ρ * Real.sin (θ ⟨n - 2, by omega⟩) * ∏ j : Fin (n - 2), Real.sin (θ ⟨j.1, by omega⟩)

/-- Definitional unfolding of `sphericalCoords`. -/
theorem sphericalCoords_def (n : ℕ) (ρ : ℝ) (θ : Fin (n - 1) → ℝ) :
    sphericalCoords n ρ θ =
      if hn : n < 2 then 0 else
      WithLp.toLp 2 fun i : Fin n ↦
        if hi : i.1 + 1 < n then
          ρ * Real.cos (θ ⟨i.1, by omega⟩) * ∏ j : Fin i.1, Real.sin (θ ⟨j.1, by omega⟩)
        else
          ρ * Real.sin (θ ⟨n - 2, by omega⟩) *
            ∏ j : Fin (n - 2), Real.sin (θ ⟨j.1, by omega⟩) := rfl

/-- Boundary evaluation `sphericalCoords n ρ θ = 0` when `n < 2`. -/
@[simp, grind =]
theorem sphericalCoords_of_lt {n : ℕ} (hn : n < 2) (ρ : ℝ) (θ : Fin (n - 1) → ℝ) :
    sphericalCoords n ρ θ = 0 := by
  simp [sphericalCoords, hn]

/-- Standard domain condition on spherical angles: latitude angles `θ j` (`j < n - 2`) lie in
`[0, π]` and the azimuthal angle `θ (n - 2)` lies in `[0, 2π)`. -/
def IsValidSphericalAngles (n : ℕ) (θ : Fin (n - 1) → ℝ) : Prop :=
  (∀ j : Fin (n - 1), j.1 < n - 2 → θ j ∈ Set.Icc 0 Real.pi) ∧
    ∀ h : 2 ≤ n, θ ⟨n - 2, by omega⟩ ∈ Set.Ico 0 (2 * Real.pi)

/-- Definitional unfolding of `IsValidSphericalAngles`. -/
theorem isValidSphericalAngles_def (n : ℕ) (θ : Fin (n - 1) → ℝ) :
    IsValidSphericalAngles n θ =
      ((∀ j : Fin (n - 1), j.1 < n - 2 → θ j ∈ Set.Icc 0 Real.pi) ∧
        ∀ h : 2 ≤ n, θ ⟨n - 2, by omega⟩ ∈ Set.Ico 0 (2 * Real.pi)) := rfl

/-- Characterization of `IsValidSphericalAngles`. -/
@[simp, grind =]
theorem isValidSphericalAngles_iff {n : ℕ} {θ : Fin (n - 1) → ℝ} :
    IsValidSphericalAngles n θ ↔
      (∀ j : Fin (n - 1), j.1 < n - 2 → θ j ∈ Set.Icc 0 Real.pi) ∧
        ∀ h : 2 ≤ n, θ ⟨n - 2, by omega⟩ ∈ Set.Ico 0 (2 * Real.pi) := Iff.rfl

/-- Coordinate formula for `sphericalCoords` at index `i` with `i.1 + 1 < n`. -/
theorem sphericalCoords_apply_lt {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) (θ : Fin (n - 1) → ℝ)
    {i : Fin n} (hi : i.1 + 1 < n) :
    sphericalCoords n ρ θ i =
      ρ * Real.cos (θ ⟨i.1, by omega⟩) * ∏ j : Fin i.1, Real.sin (θ ⟨j.1, by omega⟩) := by
  simp [sphericalCoords, not_lt.2 hn, hi]

/-- Coordinate formula for `sphericalCoords` at the penultimate index `n - 2`. -/
theorem sphericalCoords_apply_sub_two {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) (θ : Fin (n - 1) → ℝ) :
    sphericalCoords n ρ θ ⟨n - 2, by omega⟩ =
      ρ * Real.cos (θ ⟨n - 2, by omega⟩) * ∏ j : Fin (n - 2), Real.sin (θ ⟨j.1, by omega⟩) :=
  sphericalCoords_apply_lt hn ρ θ (i := ⟨n - 2, by omega⟩) (by dsimp; omega)

/-- Coordinate formula for `sphericalCoords` at the last index `n - 1`. -/
theorem sphericalCoords_apply_last {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) (θ : Fin (n - 1) → ℝ) :
    sphericalCoords n ρ θ ⟨n - 1, by omega⟩ =
      ρ * Real.sin (θ ⟨n - 2, by omega⟩) * ∏ j : Fin (n - 2), Real.sin (θ ⟨j.1, by omega⟩) := by
  have hi : ¬ (n - 1 + 1 < n) := by omega
  simp [sphericalCoords, not_lt.2 hn, hi]

private theorem sphericalCoords_succ_zero {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ)
    (θ : Fin ((n + 1) - 1) → ℝ) :
    sphericalCoords (n + 1) ρ θ 0 = ρ * Real.cos (θ ⟨0, by omega⟩) := by
  rw [sphericalCoords_apply_lt (by omega) ρ θ (i := 0) (by dsimp; omega)]
  have h0 : (∏ j : Fin ((0 : Fin (n + 1)).1), Real.sin (θ ⟨j.1, by omega⟩)) = 1 :=
    Finset.prod_empty
  rw [h0, mul_one]
  simp only [Fin.val_zero]

private theorem sphericalCoords_succ_succ {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ)
    (θ : Fin ((n + 1) - 1) → ℝ) (i : Fin n) :
    sphericalCoords (n + 1) ρ θ i.succ =
      sphericalCoords n (ρ * Real.sin (θ ⟨0, by omega⟩))
        (fun j : Fin (n - 1) ↦ θ ⟨j.1 + 1, by omega⟩) i := by
  by_cases hi : i.1 + 1 < n
  · rw [sphericalCoords_apply_lt (by omega) ρ θ (i := i.succ) (by dsimp; omega)]
    rw [sphericalCoords_apply_lt hn _ _ hi]
    simp only [Fin.val_succ, Fin.prod_univ_succ, Fin.val_zero]
    have hidx : (⟨i.1 + 1, by omega⟩ : Fin ((n + 1) - 1)) =
        ⟨(⟨i.1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ := rfl
    rw [hidx]
    ring
  · have his : i.1 = n - 1 := by omega
    have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext his
    have hs_eq : (⟨n - 1, by omega⟩ : Fin n).succ = ⟨(n + 1) - 1, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hi_eq, hs_eq, sphericalCoords_apply_last (by omega), sphericalCoords_apply_last hn]
    have hcast : (n + 1) - 2 = (n - 2) + 1 := by omega
    have hprod :
        ∏ j : Fin ((n + 1) - 2), Real.sin (θ ⟨j.1, by omega⟩) =
          Real.sin (θ ⟨0, by omega⟩) *
            ∏ j : Fin (n - 2), Real.sin (θ ⟨j.1 + 1, by omega⟩) := by
      have h1 : ∏ j : Fin ((n + 1) - 2), Real.sin (θ ⟨j.1, by omega⟩) =
          ∏ j : Fin ((n - 2) + 1), Real.sin (θ ⟨j.1, by omega⟩) :=
        Fin.prod_congr' (fun k : Fin ((n - 2) + 1) ↦ Real.sin (θ ⟨k.1, by omega⟩)) hcast
      rw [h1, Fin.prod_univ_succ]
      simp [Fin.val_succ]
    have hlast : (⟨(n + 1) - 2, by omega⟩ : Fin ((n + 1) - 1)) =
        ⟨(n - 2) + 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hprod, hlast]
    ring

/-- Squared Euclidean norm of `sphericalCoords n ρ θ` equals `ρ ^ 2` for `n ≥ 2`. -/
theorem norm_sq_sphericalCoords {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) (θ : Fin (n - 1) → ℝ) :
    ‖sphericalCoords n ρ θ‖ ^ 2 = ρ ^ 2 := by
  induction n, hn using Nat.le_induction generalizing ρ with
  | base =>
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 : sphericalCoords 2 ρ θ 0 = ρ * Real.cos (θ 0) := by
      simpa using sphericalCoords_apply_lt (le_refl 2) ρ θ (i := 0) (by decide)
    have h1 : sphericalCoords 2 ρ θ 1 = ρ * Real.sin (θ 0) := by
      simpa using sphericalCoords_apply_last (le_refl 2) ρ θ
    rw [h0, h1]
    calc
      (ρ * Real.cos (θ 0)) ^ 2 + (ρ * Real.sin (θ 0)) ^ 2
          = ρ ^ 2 * (Real.cos (θ 0) ^ 2 + Real.sin (θ 0) ^ 2) := by ring
      _ = ρ ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = ρ ^ 2 := mul_one _
  | succ k hk ih =>
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, sphericalCoords_succ_zero hk]
    have htail :
        ∑ i : Fin k, sphericalCoords (k + 1) ρ θ i.succ ^ 2 =
          ‖sphericalCoords k (ρ * Real.sin (θ ⟨0, by omega⟩))
            (fun j : Fin (k - 1) ↦ θ ⟨j.1 + 1, by omega⟩)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sphericalCoords_succ_succ hk]
    rw [htail, ih]
    calc
      (ρ * Real.cos (θ ⟨0, by omega⟩)) ^ 2 + (ρ * Real.sin (θ ⟨0, by omega⟩)) ^ 2
          = ρ ^ 2 * (Real.cos (θ ⟨0, by omega⟩) ^ 2 + Real.sin (θ ⟨0, by omega⟩) ^ 2) := by
        ring
      _ = ρ ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = ρ ^ 2 := mul_one _

/-- For `n ≥ 2` and `0 ≤ ρ`, `‖sphericalCoords n ρ θ‖ = ρ`. -/
theorem norm_sphericalCoords {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (θ : Fin (n - 1) → ℝ) :
    ‖sphericalCoords n ρ θ‖ = ρ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hρ, norm_sq_sphericalCoords hn]

/-- Every spherical coordinate point of radius `ρ ≥ 0` lies on the sphere of radius `ρ` around
the origin. -/
theorem sphericalCoords_mem_sphere {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (θ : Fin (n - 1) → ℝ) :
    sphericalCoords n ρ θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ := by
  rw [mem_sphere_zero_iff_norm]
  exact norm_sphericalCoords hn hρ θ

private theorem sphericalCoords_two_surjective {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) ρ) :
    ∃ θ : Fin 1 → ℝ, IsValidSphericalAngles 2 θ ∧ sphericalCoords 2 ρ θ = x := by
  rw [mem_sphere_zero_iff_norm] at hx
  have hsq : x 0 ^ 2 + x 1 ^ 2 = ρ ^ 2 := by
    simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hx] using
      (EuclideanSpace.real_norm_sq_eq x).symm
  have hunit : (x 0 / ρ) ^ 2 + (x 1 / ρ) ^ 2 = 1 := by
    field_simp
    exact hsq
  have hx0_sq : (x 0 / ρ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 1 / ρ)]
  have hx0_abs : |x 0 / ρ| ≤ 1 :=
    (sq_le_one_iff_abs_le_one (x 0 / ρ)).1 hx0_sq
  have hx0_ge : -1 ≤ x 0 / ρ := (abs_le.1 hx0_abs).1
  have hx0_le : x 0 / ρ ≤ 1 := (abs_le.1 hx0_abs).2
  by_cases hx1 : 0 ≤ x 1
  · let α : ℝ := Real.arccos (x 0 / ρ)
    have hα_nonneg : 0 ≤ α := Real.arccos_nonneg _
    have hα_le : α ≤ Real.pi := Real.arccos_le_pi _
    have hα_lt : α < 2 * Real.pi := lt_of_le_of_lt hα_le (by linarith [Real.pi_pos])
    refine ⟨fun _ ↦ α, ⟨fun j hj ↦ absurd hj (by omega), fun _ ↦ ⟨hα_nonneg, hα_lt⟩⟩, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · change sphericalCoords 2 ρ (fun _ ↦ α) 0 = x 0
      rw [sphericalCoords_apply_lt (le_refl 2) ρ _ (i := 0) (by decide)]
      simp [α, Real.cos_arccos hx0_ge hx0_le, mul_div_cancel₀ _ hρ.ne']
    · change sphericalCoords 2 ρ (fun _ ↦ α) 1 = x 1
      have h1_idx : ∀ y : EuclideanSpace ℝ (Fin 2), y 1 = y ⟨2 - 1, by decide⟩ := fun _ ↦ rfl
      rw [h1_idx (sphericalCoords 2 ρ _), sphericalCoords_apply_last (le_refl 2) ρ _]
      have hprod0 : (∏ j : Fin (2 - 2), Real.sin α) = 1 := Finset.prod_empty
      rw [hprod0, mul_one]
      simp only [α, Real.sin_arccos]
      have hs : 1 - (x 0 / ρ) ^ 2 = (x 1 / ρ) ^ 2 := by linarith
      rw [hs, Real.sqrt_sq (div_nonneg hx1 hρ.le), mul_div_cancel₀ _ hρ.ne']
  · push Not at hx1
    let α : ℝ := Real.arccos (x 0 / ρ)
    have hlt_one : x 0 / ρ < 1 := by
      have hsq_lt : (x 0 / ρ) ^ 2 < 1 := by
        have hpos : 0 < (x 1 / ρ) ^ 2 := sq_pos_of_neg (div_neg_of_neg_of_pos hx1 hρ)
        linarith
      by_contra hge
      push Not at hge
      nlinarith
    have hα_pos : 0 < α := Real.arccos_pos.2 hlt_one
    have hα_le : α ≤ Real.pi := Real.arccos_le_pi _
    let β : ℝ := 2 * Real.pi - α
    have hβ_mem : β ∈ Set.Ico 0 (2 * Real.pi) := ⟨by linarith, by linarith⟩
    refine ⟨fun _ ↦ β, ⟨fun j hj ↦ absurd hj (by omega), fun _ ↦ hβ_mem⟩, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · change sphericalCoords 2 ρ (fun _ ↦ β) 0 = x 0
      rw [sphericalCoords_apply_lt (le_refl 2) ρ _ (i := 0) (by decide)]
      simp only [Fin.val_zero, Fin.prod_univ_zero, mul_one, β, Real.cos_two_pi_sub]
      rw [Real.cos_arccos hx0_ge hx0_le, mul_div_cancel₀ _ hρ.ne']
    · change sphericalCoords 2 ρ (fun _ ↦ β) 1 = x 1
      have h1_idx : ∀ y : EuclideanSpace ℝ (Fin 2), y 1 = y ⟨2 - 1, by decide⟩ := fun _ ↦ rfl
      rw [h1_idx (sphericalCoords 2 ρ _), sphericalCoords_apply_last (le_refl 2) ρ _]
      have hprod0 : (∏ j : Fin (2 - 2), Real.sin β) = 1 := Finset.prod_empty
      rw [hprod0, mul_one]
      simp only [β, Real.sin_two_pi_sub, α, Real.sin_arccos]
      have hs : 1 - (x 0 / ρ) ^ 2 = (-x 1 / ρ) ^ 2 := by
        have : (-x 1 / ρ) ^ 2 = (x 1 / ρ) ^ 2 := by ring
        linarith
      rw [hs, Real.sqrt_sq (div_nonneg (neg_pos.2 hx1).le hρ.le)]
      field_simp

/-- Surjectivity of `sphericalCoords n ρ` from `IsValidSphericalAngles n` onto
`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ` for every `n ≥ 2` and `ρ > 0`. -/
theorem surjective_sphericalCoords_sphere {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ) :
    ∃ θ : Fin (n - 1) → ℝ, IsValidSphericalAngles n θ ∧ sphericalCoords n ρ θ = x := by
  induction n, hn using Nat.le_induction generalizing ρ with
  | base => exact sphericalCoords_two_surjective hρ hx
  | succ k hk ih =>
    rw [mem_sphere_zero_iff_norm] at hx
    let xTail : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i : Fin k ↦ x i.succ
    have hnorm_sq : x 0 ^ 2 + ‖xTail‖ ^ 2 = ρ ^ 2 := by
      have hsum : ‖x‖ ^ 2 = x 0 ^ 2 + ‖xTail‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.real_norm_sq_eq]
      rw [hx] at hsum
      exact hsum.symm
    have hx0_sq : (x 0 / ρ) ^ 2 ≤ 1 := by
      have : x 0 ^ 2 ≤ ρ ^ 2 := by nlinarith [sq_nonneg ‖xTail‖]
      rw [div_pow]
      exact (div_le_one (sq_pos_of_pos hρ)).2 this
    have hx0_abs : |x 0 / ρ| ≤ 1 :=
      (sq_le_one_iff_abs_le_one (x 0 / ρ)).1 hx0_sq
    have hx0_ge : -1 ≤ x 0 / ρ := (abs_le.1 hx0_abs).1
    have hx0_le : x 0 / ρ ≤ 1 := (abs_le.1 hx0_abs).2
    let θ₀ : ℝ := Real.arccos (x 0 / ρ)
    have hθ₀_mem : θ₀ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hsin_eq : ρ * Real.sin θ₀ = ‖xTail‖ := by
      rw [Real.sin_arccos]
      have hs : 1 - (x 0 / ρ) ^ 2 = (‖xTail‖ / ρ) ^ 2 := by
        field_simp
        linarith
      rw [hs, Real.sqrt_sq (div_nonneg (norm_nonneg _) hρ.le), mul_div_cancel₀ _ hρ.ne']
    by_cases htail0 : ‖xTail‖ = 0
    · have hxTail0 : xTail = 0 := norm_eq_zero.1 htail0
      let θ : Fin ((k + 1) - 1) → ℝ := fun j ↦ if j.1 = 0 then θ₀ else 0
      refine ⟨θ, ⟨fun j hj ↦ ?_, fun _ ↦ ?_⟩, ?_⟩
      · by_cases hj0 : j.1 = 0
        · simp [θ, hj0, hθ₀_mem]
        · simp [θ, hj0, Real.pi_nonneg]
      · dsimp only [θ]
        split_ifs with h
        · omega
        · exact ⟨le_refl 0, Real.two_pi_pos⟩
      · ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · rw [sphericalCoords_succ_zero hk]
          simp [θ, θ₀, Real.cos_arccos hx0_ge hx0_le, mul_div_cancel₀ _ hρ.ne']
        · rw [sphericalCoords_succ_succ hk]
          have hsin0 : ρ * Real.sin (θ ⟨0, by omega⟩) = 0 := by
            simpa [θ, htail0] using hsin_eq
          have hsc0 : sphericalCoords k 0 (fun m : Fin (k - 1) ↦ θ ⟨m.1 + 1, by omega⟩) j = 0 := by
            have := norm_sphericalCoords hk le_rfl (fun m : Fin (k - 1) ↦ θ ⟨m.1 + 1, by omega⟩)
            have hz : sphericalCoords k 0 (fun m : Fin (k - 1) ↦ θ ⟨m.1 + 1, by omega⟩) = 0 :=
              norm_eq_zero.1 this
            simp [hz]
          rw [hsin0, hsc0]
          have hxj : xTail j = 0 := by simp [hxTail0]
          simpa [xTail] using hxj.symm
    · have htail_pos : 0 < ‖xTail‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm htail0)
      have hρ'_pos : 0 < ρ * Real.sin θ₀ := by linarith
      have hxTail_mem : xTail ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) (ρ * Real.sin θ₀) := by
        rw [mem_sphere_zero_iff_norm, hsin_eq]
      obtain ⟨ψ, hψ_valid, hψ_eq⟩ := ih hρ'_pos hxTail_mem
      let θ : Fin ((k + 1) - 1) → ℝ := fun j ↦
        if hj0 : j.1 = 0 then θ₀ else ψ ⟨j.1 - 1, by omega⟩
      refine ⟨θ, ⟨fun j hj ↦ ?_, fun _ ↦ ?_⟩, ?_⟩
      · by_cases hj0 : j.1 = 0
        · simp [θ, hj0, hθ₀_mem]
        · simpa [θ, hj0] using hψ_valid.1 ⟨j.1 - 1, by omega⟩ (by dsimp; omega)
      · dsimp only [θ]
        split_ifs with h
        · omega
        · have heq_idx : (⟨(k + 1) - 2 - 1, by omega⟩ : Fin (k - 1)) = ⟨k - 2, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [heq_idx]
          exact hψ_valid.2 hk
      · ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · rw [sphericalCoords_succ_zero hk]
          simp [θ, θ₀, Real.cos_arccos hx0_ge hx0_le, mul_div_cancel₀ _ hρ.ne']
        · rw [sphericalCoords_succ_succ hk]
          have hθ0_eq : θ ⟨0, by omega⟩ = θ₀ := by simp [θ]
          have htail_θ : (fun m : Fin (k - 1) ↦ θ ⟨m.1 + 1, by omega⟩) = ψ := by
            ext m
            simp [θ]
          rw [hθ0_eq, htail_θ, hψ_eq]

private theorem eq_of_cos_eq_of_sin_eq_of_mem_Ico {α β : ℝ}
    (hα : α ∈ Set.Ico 0 (2 * Real.pi)) (hβ : β ∈ Set.Ico 0 (2 * Real.pi))
    (hcos : Real.cos α = Real.cos β) (hsin : Real.sin α = Real.sin β) : α = β := by
  have hle_pi : ∀ γ ∈ Set.Ico 0 (2 * Real.pi), 0 ≤ Real.sin γ → γ ≤ Real.pi := by
    intro γ hγ hsg
    by_contra hgt
    push Not at hgt
    have hsin_pos : 0 < Real.sin (γ - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hγ.2])
    have hsub : Real.sin γ = -Real.sin (γ - Real.pi) := by rw [Real.sin_sub_pi]; ring
    linarith
  by_cases hs : 0 ≤ Real.sin α
  · rw [← Real.arccos_cos hα.1 (hle_pi α hα hs),
      ← Real.arccos_cos hβ.1 (hle_pi β hβ (hsin ▸ hs)), hcos]
  · push Not at hs
    have hgt_pi : ∀ γ ∈ Set.Ico 0 (2 * Real.pi), Real.sin γ < 0 → Real.pi < γ := by
      intro γ hγ hsn
      by_contra hle
      push Not at hle
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi hγ.1 hle]
    have hα_gt := hgt_pi α hα hs
    have hβ_gt := hgt_pi β hβ (hsin ▸ hs)
    have hcos' : Real.cos (2 * Real.pi - α) = Real.cos (2 * Real.pi - β) := by
      simpa [Real.cos_two_pi_sub] using hcos
    have heq := congrArg Real.arccos hcos'
    rw [Real.arccos_cos (by linarith [hα.2]) (by linarith),
      Real.arccos_cos (by linarith [hβ.2]) (by linarith)] at heq
    linarith

private theorem sphericalCoords_injOn_of_tail_ne_zero {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ}
    (hρ : 0 < ρ) {θ₁ θ₂ : Fin (n - 1) → ℝ}
    (h1 : IsValidSphericalAngles n θ₁) (h2 : IsValidSphericalAngles n θ₂)
    (heq : sphericalCoords n ρ θ₁ = sphericalCoords n ρ θ₂)
    (htail : (sphericalCoords n ρ θ₁ ⟨n - 2, by omega⟩,
      sphericalCoords n ρ θ₁ ⟨n - 1, by omega⟩) ≠ (0, 0)) :
    θ₁ = θ₂ := by
  induction n, hn using Nat.le_induction generalizing ρ with
  | base =>
    have h0 : sphericalCoords 2 ρ θ₁ 0 = sphericalCoords 2 ρ θ₂ 0 := congrFun (congrArg (⇑) heq) 0
    have h1' : sphericalCoords 2 ρ θ₁ 1 = sphericalCoords 2 ρ θ₂ 1 := congrFun (congrArg (⇑) heq) 1
    have hc1 : sphericalCoords 2 ρ θ₁ 0 = ρ * Real.cos (θ₁ 0) := by
      simpa using sphericalCoords_apply_lt (le_refl 2) ρ θ₁ (i := 0) (by decide)
    have hc2 : sphericalCoords 2 ρ θ₂ 0 = ρ * Real.cos (θ₂ 0) := by
      simpa using sphericalCoords_apply_lt (le_refl 2) ρ θ₂ (i := 0) (by decide)
    have hs1 : sphericalCoords 2 ρ θ₁ 1 = ρ * Real.sin (θ₁ 0) := by
      simpa using sphericalCoords_apply_last (le_refl 2) ρ θ₁
    have hs2 : sphericalCoords 2 ρ θ₂ 1 = ρ * Real.sin (θ₂ 0) := by
      simpa using sphericalCoords_apply_last (le_refl 2) ρ θ₂
    rw [hc1, hc2] at h0
    rw [hs1, hs2] at h1'
    ext j
    fin_cases j
    exact eq_of_cos_eq_of_sin_eq_of_mem_Ico (h1.2 (le_refl 2)) (h2.2 (le_refl 2))
      (mul_left_cancel₀ hρ.ne' h0) (mul_left_cancel₀ hρ.ne' h1')
  | succ k hk ih =>
    have h0_eq : sphericalCoords (k + 1) ρ θ₁ 0 = sphericalCoords (k + 1) ρ θ₂ 0 :=
      congrFun (congrArg (⇑) heq) 0
    rw [sphericalCoords_succ_zero hk, sphericalCoords_succ_zero hk] at h0_eq
    have hcos0 : Real.cos (θ₁ ⟨0, by omega⟩) = Real.cos (θ₂ ⟨0, by omega⟩) :=
      mul_left_cancel₀ hρ.ne' h0_eq
    have hθ₁0 : θ₁ ⟨0, by omega⟩ ∈ Set.Icc 0 Real.pi := h1.1 ⟨0, by omega⟩ (by dsimp; omega)
    have hθ₂0 : θ₂ ⟨0, by omega⟩ ∈ Set.Icc 0 Real.pi := h2.1 ⟨0, by omega⟩ (by dsimp; omega)
    have h0_angle : θ₁ ⟨0, by omega⟩ = θ₂ ⟨0, by omega⟩ := by
      have := congrArg Real.arccos hcos0
      rwa [Real.arccos_cos hθ₁0.1 hθ₁0.2, Real.arccos_cos hθ₂0.1 hθ₂0.2] at this
    have hsin_ne : Real.sin (θ₁ ⟨0, by omega⟩) ≠ 0 := by
      intro hsin0
      have hz : ∀ j : Fin k, sphericalCoords (k + 1) ρ θ₁ j.succ = 0 := fun j ↦ by
        rw [sphericalCoords_succ_succ hk, hsin0, mul_zero]
        have hzero : sphericalCoords k 0 (fun m : Fin (k - 1) ↦ θ₁ ⟨m.1 + 1, by omega⟩) = 0 :=
          norm_eq_zero.1 (norm_sphericalCoords hk le_rfl _)
        simp [hzero]
      have hidx1 : (⟨(k + 1) - 2, by omega⟩ : Fin (k + 1)) = (⟨k - 2, by omega⟩ : Fin k).succ :=
        Fin.ext (by simp; omega)
      have hidx2 : (⟨(k + 1) - 1, by omega⟩ : Fin (k + 1)) = (⟨k - 1, by omega⟩ : Fin k).succ :=
        Fin.ext (by simp; omega)
      apply htail
      rw [hidx1, hidx2, hz _, hz _]
    have hsin_pos : 0 < Real.sin (θ₁ ⟨0, by omega⟩) :=
      lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi hθ₁0.1 hθ₁0.2) (Ne.symm hsin_ne)
    have hρ'_pos : 0 < ρ * Real.sin (θ₁ ⟨0, by omega⟩) := mul_pos hρ hsin_pos
    let ψ₁ : Fin (k - 1) → ℝ := fun m ↦ θ₁ ⟨m.1 + 1, by omega⟩
    let ψ₂ : Fin (k - 1) → ℝ := fun m ↦ θ₂ ⟨m.1 + 1, by omega⟩
    have hψ₁ : IsValidSphericalAngles k ψ₁ := by
      refine ⟨fun j hj ↦ h1.1 ⟨j.1 + 1, by omega⟩ (by dsimp; omega), fun _ ↦ ?_⟩
      have heq_idx : (⟨(k + 1) - 2, by omega⟩ : Fin ((k + 1) - 1)) =
          ⟨(k - 2) + 1, by omega⟩ := Fin.ext (by simp; omega)
      have h1last := h1.2 (by omega : 2 ≤ k + 1)
      rw [heq_idx] at h1last
      exact h1last
    have hψ₂ : IsValidSphericalAngles k ψ₂ := by
      refine ⟨fun j hj ↦ h2.1 ⟨j.1 + 1, by omega⟩ (by dsimp; omega), fun _ ↦ ?_⟩
      have heq_idx : (⟨(k + 1) - 2, by omega⟩ : Fin ((k + 1) - 1)) =
          ⟨(k - 2) + 1, by omega⟩ := Fin.ext (by simp; omega)
      have h2last := h2.2 (by omega : 2 ≤ k + 1)
      rw [heq_idx] at h2last
      exact h2last
    have hψ_eq : sphericalCoords k (ρ * Real.sin (θ₁ ⟨0, by omega⟩)) ψ₁ =
        sphericalCoords k (ρ * Real.sin (θ₁ ⟨0, by omega⟩)) ψ₂ := by
      ext j
      have hj := congrFun (congrArg (⇑) heq) j.succ
      rw [sphericalCoords_succ_succ hk, sphericalCoords_succ_succ hk, ← h0_angle] at hj
      exact hj
    have hψ_tail : (sphericalCoords k (ρ * Real.sin (θ₁ ⟨0, by omega⟩)) ψ₁ ⟨k - 2, by omega⟩,
        sphericalCoords k (ρ * Real.sin (θ₁ ⟨0, by omega⟩)) ψ₁ ⟨k - 1, by omega⟩) ≠ (0, 0) := by
      have h1_eq : sphericalCoords k (ρ * Real.sin (θ₁ ⟨0, by omega⟩)) ψ₁ ⟨k - 2, by omega⟩ =
          sphericalCoords (k + 1) ρ θ₁ ⟨(k + 1) - 2, by omega⟩ := by
        have hidx : (⟨(k + 1) - 2, by omega⟩ : Fin (k + 1)) = (⟨k - 2, by omega⟩ : Fin k).succ :=
          Fin.ext (by simp; omega)
        rw [hidx, sphericalCoords_succ_succ hk]
      have h2_eq : sphericalCoords k (ρ * Real.sin (θ₁ ⟨0, by omega⟩)) ψ₁ ⟨k - 1, by omega⟩ =
          sphericalCoords (k + 1) ρ θ₁ ⟨(k + 1) - 1, by omega⟩ := by
        have hidx : (⟨(k + 1) - 1, by omega⟩ : Fin (k + 1)) = (⟨k - 1, by omega⟩ : Fin k).succ :=
          Fin.ext (by simp; omega)
        rw [hidx, sphericalCoords_succ_succ hk]
      rw [h1_eq, h2_eq]
      exact htail
    have hψ_id : ψ₁ = ψ₂ := ih hρ'_pos hψ₁ hψ₂ hψ_eq hψ_tail
    ext j
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, h0_angle]
    · have hm := congrFun hψ_id ⟨j.1 - 1, by omega⟩
      have hj_eq : j = ⟨(j.1 - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
      simpa [ψ₁, ψ₂, ← hj_eq] using hm

/-- In dimension `n = 2`, every point on `Metric.sphere 0 ρ` (`ρ > 0`) admits a unique valid
angle vector in `IsValidSphericalAngles 2`. -/
theorem existsUnique_sphericalCoords_two {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) ρ) :
    ∃! θ : Fin 1 → ℝ, IsValidSphericalAngles 2 θ ∧ sphericalCoords 2 ρ θ = x := by
  obtain ⟨θ, hθ, heq⟩ := sphericalCoords_two_surjective hρ hx
  refine ⟨θ, ⟨hθ, heq⟩, fun θ' ⟨hθ', heq'⟩ ↦ ?_⟩
  have htail : (sphericalCoords 2 ρ θ' 0, sphericalCoords 2 ρ θ' 1) ≠ (0, 0) := by
    intro hp
    have hx0 : x 0 = 0 := by
      simpa [Prod.ext_iff] using (congrFun (congrArg (⇑) heq') 0).symm.trans (Prod.ext_iff.1 hp).1
    have hx1 : x 1 = 0 := by
      simpa [Prod.ext_iff] using (congrFun (congrArg (⇑) heq') 1).symm.trans (Prod.ext_iff.1 hp).2
    have hx_zero : x = 0 := by ext i; fin_cases i <;> assumption
    rw [mem_sphere_zero_iff_norm, hx_zero, norm_zero] at hx
    exact hρ.ne hx
  exact sphericalCoords_injOn_of_tail_ne_zero (le_refl 2) hρ hθ' hθ (heq'.trans heq.symm) htail

/-- For `n ≥ 2` and `ρ > 0`, every point `x ∈ Metric.sphere 0 ρ` off the polar locus
`(x (n - 2), x (n - 1)) = (0, 0)` admits a unique angle vector in `IsValidSphericalAngles n`. -/
theorem existsUnique_sphericalCoords_of_tail_ne_zero {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ)
    (htail : (x ⟨n - 2, by omega⟩, x ⟨n - 1, by omega⟩) ≠ (0, 0)) :
    ∃! θ : Fin (n - 1) → ℝ, IsValidSphericalAngles n θ ∧ sphericalCoords n ρ θ = x := by
  obtain ⟨θ, hθ, heq⟩ := surjective_sphericalCoords_sphere hn hρ hx
  refine ⟨θ, ⟨hθ, heq⟩, fun θ' ⟨hθ', heq'⟩ ↦ ?_⟩
  have htail' : (sphericalCoords n ρ θ' ⟨n - 2, by omega⟩,
      sphericalCoords n ρ θ' ⟨n - 1, by omega⟩) ≠ (0, 0) := by
    rwa [heq']
  exact sphericalCoords_injOn_of_tail_ne_zero hn hρ hθ' hθ (heq'.trans heq.symm) htail'

/-- When `ρ > 0` and `ρ ≠ 1`, `sphericalCoords n ρ θ` does not lie on the unit sphere
`Metric.sphere 0 1`. In particular, for `n = 2` and `ρ = 2`, `sphericalCoords 2 2 0` is not on the
unit sphere. -/
theorem sphericalCoords_not_mem_unitSphere_of_ne_one {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≠ 1) (θ : Fin (n - 1) → ℝ) :
    sphericalCoords n ρ θ ∉ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_sphericalCoords hn hρ]
  exact hρ1

/-- At the north pole in dimension `n = 3` (`ρ = 1`), distinct angle vectors `![0, 0]` and
`![0, Real.pi]` both satisfy `IsValidSphericalAngles 3` and map to the same point on the unit
sphere. -/
theorem sphericalCoords_three_north_pole_not_unique :
    ∃ θ₁ θ₂ : Fin 2 → ℝ,
      θ₁ ≠ θ₂ ∧
      IsValidSphericalAngles 3 θ₁ ∧
      IsValidSphericalAngles 3 θ₂ ∧
      sphericalCoords 3 1 θ₁ = sphericalCoords 3 1 θ₂ ∧
      sphericalCoords 3 1 θ₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  let θ₁ : Fin 2 → ℝ := fun j ↦ if j.1 = 0 then 0 else 0
  let θ₂ : Fin 2 → ℝ := fun j ↦ if j.1 = 0 then 0 else Real.pi
  refine ⟨θ₁, θ₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrFun h 1
    simp [θ₁, θ₂] at h1
    exact Real.pi_ne_zero h1.symm
  · refine ⟨fun j _ ↦ ?_, fun _ ↦ ?_⟩
    · simp [θ₁, Real.pi_nonneg]
    · simp [θ₁, Real.pi_pos]
  · refine ⟨fun j hj ↦ ?_, fun _ ↦ ?_⟩
    · fin_cases j
      · simp [θ₂, Real.pi_nonneg]
      · simp at hj
    · simp [θ₂, Real.pi_nonneg, Real.pi_pos]
  · apply PiLp.ext
    intro i
    fin_cases i
    · change sphericalCoords 3 1 θ₁ 0 = sphericalCoords 3 1 θ₂ 0
      rw [sphericalCoords_apply_lt (n := 3) (by omega) 1 θ₁ (i := 0) (by decide),
        sphericalCoords_apply_lt (n := 3) (by omega) 1 θ₂ (i := 0) (by decide)]
      simp [θ₁, θ₂]
    · change sphericalCoords 3 1 θ₁ 1 = sphericalCoords 3 1 θ₂ 1
      rw [sphericalCoords_apply_lt (n := 3) (by omega) 1 θ₁ (i := 1) (by decide),
        sphericalCoords_apply_lt (n := 3) (by omega) 1 θ₂ (i := 1) (by decide)]
      simp [θ₁, θ₂]
    · change sphericalCoords 3 1 θ₁ 2 = sphericalCoords 3 1 θ₂ 2
      have h2_idx : ∀ y : EuclideanSpace ℝ (Fin 3), y 2 = y ⟨3 - 1, by decide⟩ := fun _ ↦ rfl
      rw [h2_idx (sphericalCoords 3 1 θ₁), h2_idx (sphericalCoords 3 1 θ₂),
        sphericalCoords_apply_last (n := 3) (by omega) 1 θ₁,
        sphericalCoords_apply_last (n := 3) (by omega) 1 θ₂]
      simp [θ₁, θ₂]
  · exact sphericalCoords_mem_sphere (n := 3) (by decide) zero_le_one θ₁

end SphericalCoordinates

end KnownResults

end Papers.arxiv_2108_04382
