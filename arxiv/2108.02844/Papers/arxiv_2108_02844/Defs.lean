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

public import PaperLib.Geometry.Riemannian.DomainPoisson
public import PaperLib.Geometry.Riemannian.IsometryLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant

/-!
# Foundational Definitions for Geometric and Left-Invariant PDEs on Riemannian Lie Groups

This module formalizes the core definitions and operator-norm quantities from Section 1 and the
opening of Section 2 of `arXiv:2108.02844v1`, together with the canonical Laplace–Beltrami PDE
instantiation on complete Riemannian manifolds.

## Main declarations

* `Papers.arxiv_2108_02844.ScalarPDE`: a scalar partial differential equation on a manifold `M`,
  specified via its local solution relation `IsSolution Ω u` on subsets `Ω ⊆ M`.
* `Papers.arxiv_2108_02844.LeavesCompactSubsets`: predicate that a sequence `x : ℕ → M` in `Ω`
  eventually leaves every compact subset `K ⊆ Ω`.
* `Papers.arxiv_2108_02844.HasComparisonPrinciple`: comparison principle via sequential cocompact
  boundary `limsup ≤ 0` in `EReal`.
* `Papers.arxiv_2108_02844.IsAddConstInvariantPDE`: invariance of solutions under `u ↦ u + c`.
* `Papers.arxiv_2108_02844.IsGeometricPDE`: invariance of solutions under Riemannian isometries.
* `Papers.arxiv_2108_02844.IsLeftInvariantMetric`,
  `Papers.arxiv_2108_02844.IsLeftInvariantPDE`: left-invariant Riemannian metrics and
  left-invariant PDEs on Lie groups.
* `Papers.arxiv_2108_02844.IsC1OpenSubset`, `Papers.arxiv_2108_02844.IsBoundedC1Domain`:
  manifold-level `C¹` open subsets and bounded `C¹` domains via local `C¹` defining functions.
* `Papers.arxiv_2108_02844.rightTransNormAt`, `Papers.arxiv_2108_02844.rightTransNorm`,
  `Papers.arxiv_2108_02844.adjointNorm`, `Papers.arxiv_2108_02844.supNormGrad`,
  `Papers.arxiv_2108_02844.supAdjointNorm`: operator norms of right translation and the adjoint
  representation, and setwise suprema of gradient and adjoint norms.
* `Papers.arxiv_2108_02844.laplaceBeltramiPDE`: canonical harmonic PDE `Δ_M u = 0`, proved to be
  geometric, left-invariant, additive-constant-invariant, and to satisfy `HasComparisonPrinciple` on
  every complete connected noncompact Riemannian manifold of positive dimension.

## Source correspondence

* `main.tex` (`arXiv:2108.02844`):
  * `\label{def1}` (lines 116–126): `HasComparisonPrinciple`.
  * `\label{def2}` (lines 128–133): `IsGeometricPDE`.
  * Unlabelled definition (lines 207–212) and remark (line 214): `IsLeftInvariantPDE`,
    `IsGeometricPDE.isLeftInvariantPDE`.
  * Equations (lines 197–204, 266–282): `IsLeftInvariantMetric`, `rightTransNormAt`,
    `rightTransNorm`, `adjointNorm`.

## Formalization notes

* In the proof of `\label{mpg}` (lines 435–448), comparing `u` with `u_z` via `\label{def1}` uses
  that `u_z + c` remains a solution for constants `c ∈ ℝ`; this property is isolated explicitly as
  `IsAddConstInvariantPDE` (see `Papers/arxiv_2108_02844/README.md`, `## Formalization Notes`).
-/

public section

open Bundle Filter Function Manifold Metric Module Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2108_02844

/-! ### 1. Scalar PDEs, comparison principle, and symmetry predicates -/

/-- A scalar partial differential equation on `M`, specifying for each subset `Ω : Set M` which
functions `u : M → ℝ` are solutions on `Ω`. -/
@[ext]
structure ScalarPDE (M : Type*) where
  /-- `P.IsSolution Ω u` holds when `u` is a solution of `P` on `Ω`. -/
  IsSolution : Set M → (M → ℝ) → Prop

section TopologicalPredicates

variable {M : Type*} [TopologicalSpace M]

/-- A sequence `x : ℕ → M` leaves every compact subset of `Ω` if `x k ∈ Ω` for all `k` and, for
every compact subset `K ⊆ Ω`, `x k ∉ K` eventually as `k → ∞`. -/
def LeavesCompactSubsets (Ω : Set M) (x : ℕ → M) : Prop :=
  (∀ k, x k ∈ Ω) ∧ ∀ K : Set M, IsCompact K → K ⊆ Ω → ∀ᶠ k in atTop, x k ∉ K

theorem leavesCompactSubsets_def (Ω : Set M) (x : ℕ → M) :
    LeavesCompactSubsets Ω x =
      ((∀ k, x k ∈ Ω) ∧ ∀ K : Set M, IsCompact K → K ⊆ Ω → ∀ᶠ k in atTop, x k ∉ K) := by
  rfl

@[simp]
theorem leavesCompactSubsets_iff {Ω : Set M} {x : ℕ → M} :
    LeavesCompactSubsets Ω x ↔
      (∀ k, x k ∈ Ω) ∧ ∀ K : Set M, IsCompact K → K ⊆ Ω → ∀ᶠ k in atTop, x k ∉ K := by
  rfl

/-- If `x` leaves every compact subset of `Ω`, so does any subsequence `x ∘ φ` along `φ → ∞`. -/
theorem LeavesCompactSubsets.comp_tendsto {Ω : Set M} {x : ℕ → M}
    (hx : LeavesCompactSubsets Ω x) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    LeavesCompactSubsets Ω (x ∘ φ) :=
  ⟨fun k ↦ hx.1 (φ k), fun K hK hKΩ ↦ hφ.eventually (hx.2 K hK hKΩ)⟩

/-- Any sequence in `Ω` converging to a point outside `Ω` in a Hausdorff space leaves every compact
subset of `Ω`. -/
theorem leavesCompactSubsets_of_tendsto_notMem [T2Space M] {Ω : Set M} {x : ℕ → M} {z : M}
    (hxΩ : ∀ k, x k ∈ Ω) (hz : z ∉ Ω) (htend : Tendsto x atTop (𝓝 z)) :
    LeavesCompactSubsets Ω x := by
  refine ⟨hxΩ, fun K hK hKΩ ↦ ?_⟩
  have hzK : z ∉ K := fun hmem ↦ hz (hKΩ hmem)
  exact htend.eventually (hK.isClosed.isOpen_compl.mem_nhds hzK)

end TopologicalPredicates

section ComparisonPrinciple

variable {M : Type*} [PseudoMetricSpace M]

/-- A scalar PDE `P` on `M` satisfies the **comparison principle** if, on every bounded open
subset `Ω ⊆ M`, whenever `u` and `v` solve `P` on `Ω` and
`limsup_{k → ∞} (u (x k) - v (x k)) ≤ 0` (in `EReal`, avoiding conditional-completeness defaults)
for every sequence `x` leaving every compact subset of `Ω`, one has `u ≤ v` on `Ω`. -/
def HasComparisonPrinciple (P : ScalarPDE M) : Prop :=
  ∀ ⦃Ω : Set M⦄, IsOpen Ω → Bornology.IsBounded Ω →
    ∀ ⦃u v : M → ℝ⦄, P.IsSolution Ω u → P.IsSolution Ω v →
      (∀ x : ℕ → M, LeavesCompactSubsets Ω x →
        Filter.limsup (fun k ↦ ((u (x k) - v (x k) : ℝ) : EReal)) atTop ≤ 0) →
      ∀ y ∈ Ω, u y ≤ v y

theorem hasComparisonPrinciple_def (P : ScalarPDE M) :
    HasComparisonPrinciple P =
      ∀ ⦃Ω : Set M⦄, IsOpen Ω → Bornology.IsBounded Ω →
        ∀ ⦃u v : M → ℝ⦄, P.IsSolution Ω u → P.IsSolution Ω v →
          (∀ x : ℕ → M, LeavesCompactSubsets Ω x →
            Filter.limsup (fun k ↦ ((u (x k) - v (x k) : ℝ) : EReal)) atTop ≤ 0) →
          ∀ y ∈ Ω, u y ≤ v y := by
  rfl

@[simp]
theorem hasComparisonPrinciple_iff {P : ScalarPDE M} :
    HasComparisonPrinciple P ↔
      ∀ ⦃Ω : Set M⦄, IsOpen Ω → Bornology.IsBounded Ω →
        ∀ ⦃u v : M → ℝ⦄, P.IsSolution Ω u → P.IsSolution Ω v →
          (∀ x : ℕ → M, LeavesCompactSubsets Ω x →
            Filter.limsup (fun k ↦ ((u (x k) - v (x k) : ℝ) : EReal)) atTop ≤ 0) →
          ∀ y ∈ Ω, u y ≤ v y := by
  rfl

/-- Characterization of the `EReal` sequential boundary `limsup ≤ 0` condition via `ε > 0`
eventual upper bounds. -/
theorem limsup_coe_ereal_nonpos_iff {a : ℕ → ℝ} :
    Filter.limsup (fun k ↦ (a k : EReal)) atTop ≤ (0 : EReal) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, a k ≤ ε := by
  constructor
  · intro h ε hε
    have hlt : Filter.limsup (fun k ↦ (a k : EReal)) atTop < (ε : EReal) :=
      lt_of_le_of_lt h (EReal.coe_pos.mpr hε)
    filter_upwards [eventually_lt_of_limsup_lt hlt] with k hk
    exact (EReal.coe_lt_coe_iff.mp hk).le
  · intro h
    refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    induction b with
    | bot => exact absurd hb (not_lt_bot)
    | top => exact le_top
    | coe r =>
      have hr : 0 < r := EReal.coe_pos.mp hb
      exact Filter.limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩
        ((h r hr).mono fun k hk ↦ EReal.coe_le_coe_iff.mpr hk)

end ComparisonPrinciple

/-- A scalar PDE `P` is **additive-constant invariant** if adding any real constant `c` to a
solution on `Ω` yields a solution on `Ω`. -/
def IsAddConstInvariantPDE {M : Type*} (P : ScalarPDE M) : Prop :=
  ∀ ⦃Ω : Set M⦄ ⦃u : M → ℝ⦄ (c : ℝ), P.IsSolution Ω u → P.IsSolution Ω (fun x ↦ u x + c)

theorem isAddConstInvariantPDE_def {M : Type*} (P : ScalarPDE M) :
    IsAddConstInvariantPDE P =
      ∀ ⦃Ω : Set M⦄ ⦃u : M → ℝ⦄ (c : ℝ), P.IsSolution Ω u → P.IsSolution Ω (fun x ↦ u x + c) := by
  rfl

@[simp]
theorem isAddConstInvariantPDE_iff {M : Type*} {P : ScalarPDE M} :
    IsAddConstInvariantPDE P ↔
      ∀ ⦃Ω : Set M⦄ ⦃u : M → ℝ⦄ (c : ℝ), P.IsSolution Ω u → P.IsSolution Ω (fun x ↦ u x + c) := by
  rfl

section GeometricAndLeftInvariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- A scalar PDE `P` on a Riemannian manifold `M` is a **geometric PDE** if for every Riemannian
isometry `φ : Isom I M` and every `Ω : Set M`, whenever `u` solves `P` on `Ω`, `u ∘ φ` solves `P`
on `φ ⁻¹' Ω`. -/
def IsGeometricPDE {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (P : ScalarPDE M) : Prop :=
  ∀ ⦃Ω : Set M⦄ ⦃u : M → ℝ⦄, P.IsSolution Ω u →
    ∀ φ : Isom I M, P.IsSolution (φ ⁻¹' Ω) (u ∘ φ)

theorem isGeometricPDE_def {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (P : ScalarPDE M) :
    IsGeometricPDE I P =
      ∀ ⦃Ω : Set M⦄ ⦃u : M → ℝ⦄, P.IsSolution Ω u →
        ∀ φ : Isom I M, P.IsSolution (φ ⁻¹' Ω) (u ∘ φ) := by
  rfl

@[simp]
theorem isGeometricPDE_iff {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {P : ScalarPDE M} :
    IsGeometricPDE I P ↔
      ∀ ⦃Ω : Set M⦄ ⦃u : M → ℝ⦄, P.IsSolution Ω u →
        ∀ φ : Isom I M, P.IsSolution (φ ⁻¹' Ω) (u ∘ φ) := by
  rfl

/-- A Riemannian metric on a Lie group `G` is **left-invariant** if left-invariant vector fields
have constant inner products equal to their inner product at the neutral element `1 : G`. -/
def IsLeftInvariantMetric (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)] : Prop :=
  ∀ (x : G) (a c : TangentSpace I (1 : G)),
    ⟪mulInvariantVectorField a x, mulInvariantVectorField c x⟫_ℝ = ⟪a, c⟫_ℝ

theorem isLeftInvariantMetric_def (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)] :
    IsLeftInvariantMetric I G =
      ∀ (x : G) (a c : TangentSpace I (1 : G)),
        ⟪mulInvariantVectorField a x, mulInvariantVectorField c x⟫_ℝ = ⟪a, c⟫_ℝ := by
  rfl

@[simp]
theorem isLeftInvariantMetric_iff {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)] :
    IsLeftInvariantMetric I G ↔
      ∀ (x : G) (a c : TangentSpace I (1 : G)),
        ⟪mulInvariantVectorField a x, mulInvariantVectorField c x⟫_ℝ = ⟪a, c⟫_ℝ := by
  rfl

variable {I} in
/-- Characterization of a left-invariant metric directly via pullback to the identity by
`L_{g⁻¹}`: `⟪u, v⟫_ℝ = ⟪d(L_{g⁻¹})_g u, d(L_{g⁻¹})_g v⟫_ℝ`. -/
theorem IsLeftInvariantMetric.inner_eq_mfderiv_inv_mul
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [ContMDiffMul I 1 G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    (hL : IsLeftInvariantMetric I G) (g : G) (u v : TangentSpace I g) :
    ⟪u, v⟫_ℝ = ⟪mfderiv I I (g⁻¹ * ·) g u, mfderiv I I (g⁻¹ * ·) g v⟫_ℝ := by
  have h := TauCeti.inner_mfderiv_mul_left_of_inner_mulInvariantVectorField hL g⁻¹ g u v
  exact h.symm

variable {I} in
/-- Conversely, if every left translation `L_{g⁻¹}` preserves the inner product against `1 : G`,
the metric satisfies `IsLeftInvariantMetric I G`. -/
theorem isLeftInvariantMetric_of_inner_eq_mfderiv_inv_mul
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [ContMDiffMul I 1 G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    (h : ∀ (g : G) (u v : TangentSpace I g),
      ⟪u, v⟫_ℝ = ⟪mfderiv I I (g⁻¹ * ·) g u, mfderiv I I (g⁻¹ * ·) g v⟫_ℝ) :
    IsLeftInvariantMetric I G := by
  intro x a c
  rw [h x (mulInvariantVectorField a x) (mulInvariantVectorField c x),
    TauCeti.mfderiv_inv_mul_mulInvariantVectorField,
    TauCeti.mfderiv_inv_mul_mulInvariantVectorField]
  have heq : ∀ p : G, p = 1 →
      @inner ℝ (TangentSpace I p) _ a c = @inner ℝ (TangentSpace I (1 : G)) _ a c := by
    rintro _ rfl
    rfl
  exact heq (x⁻¹ * x) (inv_mul_cancel x)

/-- A scalar PDE `P` on a group `G` is **left-invariant** if whenever `u` solves `P` on `Ω`,
`u ∘ (g * ·)` solves `P` on `(g * ·) ⁻¹' Ω` for every `g : G`. -/
def IsLeftInvariantPDE {G : Type*} [Mul G] (P : ScalarPDE G) : Prop :=
  ∀ ⦃Ω : Set G⦄ ⦃u : G → ℝ⦄, P.IsSolution Ω u →
    ∀ g : G, P.IsSolution ((g * ·) ⁻¹' Ω) (fun x ↦ u (g * x))

theorem isLeftInvariantPDE_def {G : Type*} [Mul G] (P : ScalarPDE G) :
    IsLeftInvariantPDE P =
      ∀ ⦃Ω : Set G⦄ ⦃u : G → ℝ⦄, P.IsSolution Ω u →
        ∀ g : G, P.IsSolution ((g * ·) ⁻¹' Ω) (fun x ↦ u (g * x)) := by
  rfl

@[simp]
theorem isLeftInvariantPDE_iff {G : Type*} [Mul G] {P : ScalarPDE G} :
    IsLeftInvariantPDE P ↔
      ∀ ⦃Ω : Set G⦄ ⦃u : G → ℝ⦄, P.IsSolution Ω u →
        ∀ g : G, P.IsSolution ((g * ·) ⁻¹' Ω) (fun x ↦ u (g * x)) := by
  rfl

variable {I} in
/-- Every geometric PDE on a Lie group with a left-invariant Riemannian metric is
left-invariant. -/
theorem IsGeometricPDE.isLeftInvariantPDE
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    (hL : IsLeftInvariantMetric I G) {P : ScalarPDE G} (hP : IsGeometricPDE I P) :
    IsLeftInvariantPDE P := by
  intro Ω u hu g
  have hcoe : (⇑(TauCeti.mulLeftIsom hL g) : G → G) = (g * ·) :=
    funext (TauCeti.mulLeftIsom_apply hL g)
  simpa only [Function.comp_def, hcoe] using hP hu (TauCeti.mulLeftIsom hL g)

/-! ### 2. `C¹` open subsets and bounded `C¹` domains on manifolds -/

/-- An open subset `Ω` of a manifold `M` is a **`C¹` open subset** if around every boundary point
`x₀ ∈ frontier Ω` there is an open neighborhood `U` and a `C¹` defining function `ρ : M → ℝ` on `U`
with nonvanishing differential at `x₀` such that `U ∩ Ω = {x ∈ U | ρ x < 0}`. -/
def IsC1OpenSubset {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (Ω : Set M) : Prop :=
  IsOpen Ω ∧ ∀ x₀ ∈ frontier Ω, ∃ (U : Set M) (ρ : M → ℝ),
    IsOpen U ∧ x₀ ∈ U ∧ ContMDiffOn I 𝓘(ℝ) 1 ρ U ∧ mfderiv I 𝓘(ℝ) ρ x₀ ≠ 0 ∧
      U ∩ Ω = {x ∈ U | ρ x < 0}

theorem isC1OpenSubset_def {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (Ω : Set M) :
    IsC1OpenSubset I Ω =
      (IsOpen Ω ∧ ∀ x₀ ∈ frontier Ω, ∃ (U : Set M) (ρ : M → ℝ),
        IsOpen U ∧ x₀ ∈ U ∧ ContMDiffOn I 𝓘(ℝ) 1 ρ U ∧ mfderiv I 𝓘(ℝ) ρ x₀ ≠ 0 ∧
          U ∩ Ω = {x ∈ U | ρ x < 0}) := by
  rfl

@[simp]
theorem isC1OpenSubset_iff {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {Ω : Set M} :
    IsC1OpenSubset I Ω ↔
      IsOpen Ω ∧ ∀ x₀ ∈ frontier Ω, ∃ (U : Set M) (ρ : M → ℝ),
        IsOpen U ∧ x₀ ∈ U ∧ ContMDiffOn I 𝓘(ℝ) 1 ρ U ∧ mfderiv I 𝓘(ℝ) ρ x₀ ≠ 0 ∧
          U ∩ Ω = {x ∈ U | ρ x < 0} := by
  rfl

/-- A **bounded `C¹` domain** on `M` is a nonempty connected bounded `C¹` open subset `Ω ⊆ M`. -/
def IsBoundedC1Domain {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] (Ω : Set M) : Prop :=
  IsC1OpenSubset I Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω

theorem isBoundedC1Domain_def {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] (Ω : Set M) :
    IsBoundedC1Domain I Ω = (IsC1OpenSubset I Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω) := by
  rfl

@[simp]
theorem isBoundedC1Domain_iff {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] {Ω : Set M} :
    IsBoundedC1Domain I Ω ↔ IsC1OpenSubset I Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω := by
  rfl

/-! ### 3. Right-translation norms, adjoint norms, and setwise suprema -/

/-- The operator norm `R(g)_h = ‖(R_g)_{*, h}‖` of the differential of right translation by `g`
at `h ∈ G`. -/
def rightTransNormAt {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)] (g h : G) : ℝ :=
  ‖mfderiv I I (· * g) h‖

theorem rightTransNormAt_def {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)] (g h : G) :
    rightTransNormAt I g h = ‖mfderiv I I (· * g) h‖ := by
  rfl

/-- The operator norm `R(g) = ‖(R_g)_{*, 1}‖` of the differential of right translation by `g` at
the neutral element `1 : G`. -/
def rightTransNorm {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)] (g : G) : ℝ :=
  rightTransNormAt I g 1

theorem rightTransNorm_def {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)] (g : G) :
    rightTransNorm I g = ‖mfderiv I I (· * g) (1 : G)‖ := by
  rfl

@[simp]
theorem rightTransNormAt_one_right {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)] (g : G) :
    rightTransNormAt I g 1 = rightTransNorm I g := by
  rfl

/-- The adjoint linear map `Ad_g : T₁G →L[ℝ] T₁G`, typed on `TangentSpace I (1 : G)` so it carries
the Riemannian operator norm at the neutral element `1 : G`. -/
def adjointMap {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]
    (g : G) : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) :=
  TauCeti.Lie.adjointContinuousLinearMap (I := I) g

@[simp]
theorem adjointMap_apply {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I 1 G] (g : G) (X : TangentSpace I (1 : G)) :
    adjointMap I g X = TauCeti.Lie.adjointContinuousLinearMap (I := I) g X := by
  rfl

@[simp]
theorem adjointMap_one {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I 1 G] :
    adjointMap I (1 : G) = ContinuousLinearMap.id ℝ (TangentSpace I (1 : G)) := by
  ext X
  simp

@[simp]
theorem adjointMap_mul {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I 1 G] (g h : G) :
    adjointMap I (g * h) = (adjointMap I g).comp (adjointMap I h) := by
  ext X
  change TauCeti.Lie.adjointContinuousLinearMap (I := I) (g * h) X =
    TauCeti.Lie.adjointContinuousLinearMap (I := I) g
      (TauCeti.Lie.adjointContinuousLinearMap (I := I) h X)
  rw [TauCeti.Lie.adjointContinuousLinearMap_mul, ContinuousLinearMap.comp_apply]

/-- The operator norm `‖Ad_g‖` of `Ad_g : T₁G →L[ℝ] T₁G` with respect to the Riemannian inner
product on `T₁G`. -/
def adjointNorm {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)] (g : G) : ℝ :=
  ‖adjointMap I g‖

theorem adjointNorm_def {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I 1 G] [RiemannianBundle (fun x : G ↦ TangentSpace I x)] (g : G) :
    adjointNorm I g = ‖adjointMap I g‖ := by
  rfl

variable {I} in
/-- Nonnegativity of the adjoint operator norm `adjointNorm I g`. -/
theorem adjointNorm_nonneg {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I 1 G] [RiemannianBundle (fun x : G ↦ TangentSpace I x)] (g : G) :
    0 ≤ adjointNorm I g := by
  rw [adjointNorm_def]
  exact norm_nonneg _

variable {I} in
/-- Nonnegativity of the right-translation operator norm `rightTransNormAt I g h`. -/
theorem rightTransNormAt_nonneg {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)] (g h : G) :
    0 ≤ rightTransNormAt I g h := by
  rw [rightTransNormAt_def]
  exact norm_nonneg _

variable {I} in
/-- Nonnegativity of the right-translation operator norm `rightTransNorm I g`. -/
theorem rightTransNorm_nonneg {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)] (g : G) :
    0 ≤ rightTransNorm I g := by
  rw [rightTransNorm_def]
  exact norm_nonneg _

/-- Supremum `sup_{x ∈ S} ‖∇ u(x)‖` of the Riemannian gradient norm of `u` over `S : Set M`. -/
def supNormGrad [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (S : Set M)
    (u : M → ℝ) : ℝ :=
  sSup ((fun x ↦ ‖mgradient I u x‖) '' S)

theorem supNormGrad_def [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (S : Set M)
    (u : M → ℝ) :
    supNormGrad I S u = sSup ((fun x ↦ ‖mgradient I u x‖) '' S) := by
  rfl

/-- Supremum `sup_{g ∈ S} ‖Ad_g‖` of the adjoint operator norm over `S : Set G`. -/
def supAdjointNorm {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)] (S : Set G) : ℝ :=
  sSup (adjointNorm I '' S)

theorem supAdjointNorm_def {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I 1 G] [RiemannianBundle (fun x : G ↦ TangentSpace I x)] (S : Set G) :
    supAdjointNorm I S = sSup (adjointNorm I '' S) := by
  rfl

end GeometricAndLeftInvariant

/-! ### 4. Canonical instantiation: the Laplace–Beltrami PDE `Δ_M u = 0` -/

section LaplaceBeltramiPDE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- The **Laplace–Beltrami PDE** `Δ_M u = 0` on a Riemannian manifold `M`: `u` solves
`laplaceBeltramiPDE I M` on `Ω` iff `u` is `C²` at every point of `Ω` and `laplaceBeltrami I u`
vanishes throughout `Ω`. -/
def laplaceBeltramiPDE (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] : ScalarPDE M where
  IsSolution Ω u := ∀ x ∈ Ω, ContMDiffAt I 𝓘(ℝ) 2 u x ∧ laplaceBeltrami I u x = 0

theorem laplaceBeltramiPDE_isSolution_def {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (Ω : Set M) (u : M → ℝ) :
    (laplaceBeltramiPDE I M).IsSolution Ω u =
      (∀ x ∈ Ω, ContMDiffAt I 𝓘(ℝ) 2 u x ∧ laplaceBeltrami I u x = 0) := by
  rfl

@[simp]
theorem laplaceBeltramiPDE_isSolution_iff {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {Ω : Set M} {u : M → ℝ} :
    (laplaceBeltramiPDE I M).IsSolution Ω u ↔
      ∀ x ∈ Ω, ContMDiffAt I 𝓘(ℝ) 2 u x ∧ laplaceBeltrami I u x = 0 := by
  rfl

/-- The Laplace–Beltrami PDE is a geometric PDE on every smooth Riemannian manifold. -/
theorem isGeometricPDE_laplaceBeltramiPDE {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsGeometricPDE I (laplaceBeltramiPDE I M) := by
  intro Ω u hu φ x hx
  obtain ⟨hu_reg, hu_lap⟩ := hu (φ x) hx
  refine ⟨hu_reg.comp x (φ.toDiffeomorph.contMDiff.of_le (by simp)).contMDiffAt, ?_⟩
  rw [RiemannianIsometry.laplaceBeltrami_comp φ hu_reg, hu_lap]

/-- The Laplace–Beltrami PDE is left-invariant on every Lie group with a left-invariant metric. -/
theorem isLeftInvariantPDE_laplaceBeltramiPDE {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
    (hL : IsLeftInvariantMetric I G) :
    IsLeftInvariantPDE (laplaceBeltramiPDE I G) :=
  (isGeometricPDE_laplaceBeltramiPDE I).isLeftInvariantPDE hL

/-- The Laplace–Beltrami PDE is invariant under adding real constants. -/
theorem isAddConstInvariantPDE_laplaceBeltramiPDE [I.Boundaryless] {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : 1 ≤ Module.finrank ℝ E) :
    IsAddConstInvariantPDE (laplaceBeltramiPDE I M) := by
  intro Ω u c hu x hx
  obtain ⟨hu_reg, hu_lap⟩ := hu x hx
  refine ⟨hu_reg.add contMDiffAt_const, ?_⟩
  have hsub : (fun y ↦ u y + c) = fun y ↦ u y - (-c) := by
    ext y
    ring
  rw [hsub, laplaceBeltrami_sub_at hdim hu_reg contMDiffAt_const, laplaceBeltrami_const, hu_lap,
    sub_zero]

/-- On every complete connected noncompact boundaryless Riemannian manifold of dimension `≥ 1`,
the Laplace–Beltrami PDE satisfies the comparison principle. -/
theorem hasComparisonPrinciple_laplaceBeltramiPDE [I.Boundaryless] {M : Type*} [MetricSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M] [NoncompactSpace M]
    (hdim : 1 ≤ Module.finrank ℝ E) :
    HasComparisonPrinciple (laplaceBeltramiPDE I M) := by
  have _ : ProperSpace M := properSpace_of_completeSpace (I := I)
  intro Ω hΩ_open hΩ_bdd u v hu hv hbdry y₀ hy₀
  by_contra hlt
  push Not at hlt
  set w : M → ℝ := fun x ↦ u x - v x
  have hw_pos : 0 < w y₀ := sub_pos.mpr hlt
  have hw_reg : ∀ x ∈ Ω, ContMDiffAt I 𝓘(ℝ) 2 w x := fun x hx ↦ (hu x hx).1.sub (hv x hx).1
  have hw_lap : ∀ x ∈ Ω, laplaceBeltrami I w x = 0 := fun x hx ↦ by
    rw [laplaceBeltrami_sub_at hdim (hu x hx).1 (hv x hx).1, (hu x hx).2, (hv x hx).2, sub_zero]
  have hK_clos : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  -- First show `w` is bounded above on `Ω`, else a sequence in `Ω` with `w(x_k) → +∞` has a
  -- convergent subsequence either inside `Ω` (contradicting continuity) or outside `Ω`
  -- (leaving compact subsets of `Ω`, contradicting `hbdry`).
  have hbdd : BddAbove (w '' Ω) := by
    by_contra hnot_bdd
    have hseq : ∀ k : ℕ, ∃ x ∈ Ω, (k : ℝ) < w x := fun k ↦ by
      rw [not_bddAbove_iff] at hnot_bdd
      exact let ⟨_, ⟨x, hx, rfl⟩, hkx⟩ := hnot_bdd k; ⟨x, hx, hkx⟩
    choose x hxΩ hkx using hseq
    obtain ⟨z, _, φ, hφ_mono, hφ_tend⟩ :=
      hK_clos.isSeqCompact (fun k ↦ subset_closure (hxΩ k))
    by_cases hz : z ∈ Ω
    · have hw_cont : ContinuousAt w z := (hw_reg z hz).continuousAt
      have hconv : Tendsto (w ∘ x ∘ φ) atTop (𝓝 (w z)) := hw_cont.tendsto.comp hφ_tend
      have hge := hφ_mono.tendsto_atTop.eventually_ge_atTop (Nat.ceil (w z) + 1)
      have hle := hconv.eventually (gt_mem_nhds (lt_add_one (w z)))
      obtain ⟨k, hk⟩ := (hle.and hge).exists
      have h1 : (Nat.ceil (w z) + 1 : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk.2
      have h2 : w z + 1 ≤ (Nat.ceil (w z) + 1 : ℝ) := by
        linarith [Nat.le_ceil (w z)]
      have hwk : w (x (φ k)) < w z + 1 := hk.1
      linarith [hkx (φ k), hwk, h1, h2]
    · have hleaves : LeavesCompactSubsets Ω (x ∘ φ) :=
        leavesCompactSubsets_of_tendsto_notMem (fun k ↦ hxΩ (φ k)) hz hφ_tend
      have hlim := (limsup_coe_ereal_nonpos_iff.mp (hbdry (x ∘ φ) hleaves)) 1 one_pos
      have hge := hφ_mono.tendsto_atTop.eventually_ge_atTop 2
      obtain ⟨k, hk⟩ := (hlim.and hge).exists
      have h2 : (2 : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk.2
      have hwk : w (x (φ k)) ≤ 1 := hk.1
      linarith [hkx (φ k), hwk, h2]
  -- Now extract a maximizing sequence `x_k ∈ Ω` with `w(x_k) → sSup (w '' Ω) ≥ w y₀ > 0`.
  set S := sSup (w '' Ω)
  have hS_pos : 0 < S := lt_of_lt_of_le hw_pos (le_csSup hbdd ⟨y₀, hy₀, rfl⟩)
  have hne : (w '' Ω).Nonempty := ⟨w y₀, Set.mem_image_of_mem w hy₀⟩
  have hmax_seq : ∀ k : ℕ, ∃ x ∈ Ω, S - 1 / ((k : ℝ) + 1) < w x := fun k ↦ by
    have hlt_S : S - 1 / ((k : ℝ) + 1) < S := sub_lt_self S (by positivity)
    obtain ⟨_, ⟨x, hx, rfl⟩, hwx⟩ := exists_lt_of_lt_csSup hne hlt_S
    exact ⟨x, hx, hwx⟩
  choose x hxΩ hwx using hmax_seq
  obtain ⟨z, _, φ, hφ_mono, hφ_tend⟩ :=
    hK_clos.isSeqCompact (fun k ↦ subset_closure (hxΩ k))
  by_cases hz : z ∈ Ω
  · -- `z ∈ Ω` attains the global maximum `S > 0`; by the strong maximum principle `w ≡ S` on the
    -- connected component `C` of `z` in `Ω`, and `frontier C` provides a sequence leaving every
    -- compact subset of `Ω` with `w = S > 0`.
    have hw_z : w z = S := by
      apply le_antisymm (le_csSup hbdd ⟨z, hz, rfl⟩)
      have htend0 : Tendsto (fun k : ℕ ↦ S - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (S - 0)) := by
        refine tendsto_const_nhds.sub ?_
        exact tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      rw [sub_zero] at htend0
      exact le_of_tendsto_of_tendsto' htend0 ((hw_reg z hz).continuousAt.tendsto.comp hφ_tend)
        fun k ↦ (hwx (φ k)).le
    set C : Set M := connectedComponentIn Ω z
    have hC_open : IsOpen C := isOpen_connectedComponentIn_of_isOpen (I := I) hΩ_open z
    have hC_sub : C ⊆ Ω := connectedComponentIn_subset Ω z
    have hz_C : z ∈ C := mem_connectedComponentIn hz
    have hC_const : ∀ p ∈ C, w p = S :=
      eq_const_of_isPreconnected_of_le_of_laplaceBeltrami_nonneg hdim hC_open
        isPreconnected_connectedComponentIn
        (fun p hp ↦ (hw_reg p (hC_sub hp)).contMDiffWithinAt)
        (fun p hp ↦ le_csSup hbdd ⟨p, hC_sub hp, rfl⟩)
        (fun p hp ↦ (hw_lap p (hC_sub hp)).ge) ⟨z, hz_C, hw_z⟩
    have hfr_ne : (frontier C).Nonempty := by
      by_contra hfr_empty
      rw [Set.not_nonempty_iff_eq_empty] at hfr_empty
      have hclopen : IsClopen C := ⟨isClosed_of_closure_subset fun p hp ↦ by
        by_contra hpC
        have hp_fr : p ∈ frontier C := ⟨hp, by rwa [hC_open.interior_eq]⟩
        rw [hfr_empty] at hp_fr
        exact hp_fr, hC_open⟩
      have hC_univ : C = univ := IsClopen.eq_univ hclopen ⟨z, hz_C⟩
      have hC_cpt : IsCompact C :=
        (hΩ_bdd.subset hC_sub).isCompact_closure.of_isClosed_subset hclopen.1 subset_closure
      rw [hC_univ] at hC_cpt
      exact NoncompactSpace.noncompact_univ hC_cpt
    obtain ⟨p, hp_clos, hp_not_int⟩ := hfr_ne
    rw [hC_open.interior_eq] at hp_not_int
    have hp_not_Ω : p ∉ Ω := fun hpΩ ↦ by
      obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.mp hp_clos _
        (isOpen_connectedComponentIn_of_isOpen (I := I) hΩ_open p) (mem_connectedComponentIn hpΩ)
      have heq : connectedComponentIn Ω p = C :=
        (connectedComponentIn_eq hq1).trans (connectedComponentIn_eq hq2).symm
      exact hp_not_int (heq ▸ mem_connectedComponentIn hpΩ)
    obtain ⟨q, hqC, hq_tend⟩ := mem_closure_iff_seq_limit.mp hp_clos
    have hleaves : LeavesCompactSubsets Ω q :=
      leavesCompactSubsets_of_tendsto_notMem (fun k ↦ hC_sub (hqC k)) hp_not_Ω hq_tend
    have hlim := (limsup_coe_ereal_nonpos_iff.mp (hbdry q hleaves)) (S / 2) (half_pos hS_pos)
    obtain ⟨k, hk⟩ := hlim.exists
    have hwk : w (q k) ≤ S / 2 := hk
    linarith [hC_const (q k) (hqC k), hwk, hS_pos]
  · -- `z ∉ Ω`, so `x ∘ φ` leaves every compact subset of `Ω`, contradicting `w(x(φ k)) → S > 0`.
    have hleaves : LeavesCompactSubsets Ω (x ∘ φ) :=
      leavesCompactSubsets_of_tendsto_notMem (fun k ↦ hxΩ (φ k)) hz hφ_tend
    have hlim :=
      (limsup_coe_ereal_nonpos_iff.mp (hbdry (x ∘ φ) hleaves)) (S / 2) (half_pos hS_pos)
    have hge := hφ_mono.tendsto_atTop.eventually_ge_atTop (Nat.ceil (2 / S) + 1)
    obtain ⟨k, hk⟩ := (hlim.and hge).exists
    have h1 : (2 / S : ℝ) < (φ k : ℝ) + 1 := by
      have hceil : (2 / S : ℝ) ≤ Nat.ceil (2 / S) := Nat.le_ceil _
      have hnat : (Nat.ceil (2 / S) + 1 : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk.2
      linarith
    have hinv : 1 / ((φ k : ℝ) + 1) < S / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hS_pos).mp h1
      linarith
    have hwk : w (x (φ k)) ≤ S / 2 := hk.1
    linarith [hwx (φ k), hwk, hinv]

end LaplaceBeltramiPDE

end Papers.arxiv_2108_02844
