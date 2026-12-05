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

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Papers.arxiv_2108_02844.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance

/-!
# Gradient Estimates and Moser/Bernstein Theorem on Left-Invariant Riemannian Lie Groups

This module formalizes the preliminary lemmas and main theorems of Section 2 (lines 219–500) of
`arXiv:2108.02844v1`: invariance of right-translation operator norms, comparison with the adjoint
representation norm, directional derivative along arc-length geodesics, right-translation Lipschitz
bounds for Riemannian distance, the Giusti-type boundary gradient estimate on bounded domains
(Theorem 2), and the Moser/Bernstein constancy theorem under asymptotic gradient
decay (Corollary 1).

## Main declarations

* `Papers.arxiv_2108_02844.IsLocalScalarPDE`,
  `Papers.arxiv_2108_02844.hasComparisonPrinciple_of_isConnected`: restriction of PDE solutions
  to open subsets, instantiation on `laplaceBeltramiPDE`, and equivalence on manifolds with the
  connected-domain comparison principle.
* `Papers.arxiv_2108_02844.rightTransNormAt_eq_rightTransNorm`: independence of `R(g)_h` from `h`
  (unlabelled lemma, `main.tex` lines 271–329).
* `Papers.arxiv_2108_02844.rightTransNorm_eq_adjointNorm_inv`,
  `Papers.arxiv_2108_02844.rightTransNorm_inv_eq_adjointNorm`: identification `R(g) = ‖Ad_{g⁻¹}‖`
  (repaired Lemma 2).
* `Papers.arxiv_2108_02844.norm_mgradient_eq_tendsto_abs_sub_div_dist`: arc-length geodesic limit
  for `‖∇ u(x₀)‖` (Lemma 3).
* `Papers.arxiv_2108_02844.dist_mul_right_le_rightTransNorm`,
  `Papers.arxiv_2108_02844.dist_le_rightTransNorm_inv_mul_dist_mul_right`: right-translation
  Lipschitz bounds on Riemannian distance (Lemma 4).
* `Papers.arxiv_2108_02844.supNormGrad_le_supAdjointNorm_inv_mul_of_isBoundedC1Domain`,
  `Papers.arxiv_2108_02844.supNormGrad_le_sq_supAdjointNorm_union_inv`,
  `Papers.arxiv_2108_02844.norm_mgradient_one_le_supAdjointNorm_union_inv`: boundary gradient
  estimates for left-invariant PDEs (repaired Theorem 2).
* `Papers.arxiv_2108_02844.eq_const_of_limsup_supAdjointNorm_mul_supNormGrad_eq_zero`:
  Moser/Bernstein theorem on noncompact connected Lie groups (Corollary 1).

## Source correspondence

* `main.tex` (`arXiv:2108.02844`):
  * Unlabelled lemma (lines 271–329): `rightTransNormAt_eq_rightTransNorm`.
  * Lemma 2 (`\label{RAd}`, lines 331–350): `rightTransNorm_eq_adjointNorm_inv`,
    `rightTransNorm_inv_eq_adjointNorm`, `rightTransNormAt_eq_adjointNorm_inv`.
  * Lemma 3 (`\label{g1}`, lines 355–375): `norm_mgradient_eq_tendsto_abs_sub_div_dist`.
  * Lemma 4 (`\label{inegalite}`, lines 377–402): `dist_mul_right_le_rightTransNorm`,
    `dist_le_rightTransNorm_inv_mul_dist_mul_right`.
  * Theorem 2 (`\label{mpg}`, lines 219–230, 404–482) and remark (lines 232–235):
    `supNormGrad_le_supAdjointNorm_inv_mul_of_isBoundedC1Domain`,
    `supNormGrad_le_sq_supAdjointNorm_union_inv`,
    `norm_mgradient_one_le_supAdjointNorm_union_inv`,
    `supNormGrad_eq_frontier_of_norm_adjointMap_eq`, `supNormGrad_eq_frontier_of_biInvariant`,
    `adjointNorm_eq_one_of_norm_eq`.
  * Corollary 1 (`\label{mt}`, lines 237–248, 484–499):
    `eq_const_of_limsup_supAdjointNorm_mul_supNormGrad_eq_zero`,
    `exists_eq_const_of_limsup_supAdjointNorm_mul_supNormGrad_eq_zero`,
    `dist_one_inv_eq_dist_one`, `inv_sphere_one_eq`, `inv_ball_one_eq`,
    `noncompactSpace_of_isSolution_univ`.

## Formalization notes

* Lemma 2 writes `R(g) = ‖Ad_g‖` whereas `(L_{g⁻¹})_* ∘ (R_g)_*` equals `Ad_{g⁻¹}`;
  Theorem 2 requires `IsAddConstInvariantPDE` and either
  `Ω⁻¹ * Ω`, the squared `Ω ∪ Ω⁻¹` factor, or `1 ∈ Ω` for the pointwise single-factor bound
  (see `Papers/arxiv_2108_02844/README.md`, `## Formalization Notes`).
-/

public section

open Bundle Filter Function Manifold Metric Module Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Pointwise RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2108_02844

/-! ### 1. Open-subset locality of scalar PDEs -/

/-- A scalar PDE `P` on `M` is **local** (restricts to open subsets) if whenever `u` solves `P` on
`V` and `U ⊆ V` is open, `u` also solves `P` on `U`. -/
def IsLocalScalarPDE {M : Type*} [TopologicalSpace M] (P : ScalarPDE M) : Prop :=
  ∀ ⦃U V : Set M⦄ ⦃u : M → ℝ⦄, IsOpen U → U ⊆ V → P.IsSolution V u → P.IsSolution U u

theorem isLocalScalarPDE_def {M : Type*} [TopologicalSpace M] (P : ScalarPDE M) :
    IsLocalScalarPDE P =
      ∀ ⦃U V : Set M⦄ ⦃u : M → ℝ⦄, IsOpen U → U ⊆ V → P.IsSolution V u → P.IsSolution U u := by
  rfl

@[simp]
theorem isLocalScalarPDE_iff {M : Type*} [TopologicalSpace M] {P : ScalarPDE M} :
    IsLocalScalarPDE P ↔
      ∀ ⦃U V : Set M⦄ ⦃u : M → ℝ⦄, IsOpen U → U ⊆ V → P.IsSolution V u → P.IsSolution U u := by
  rfl

/-- The canonical Laplace–Beltrami PDE `Δ_M u = 0` restricts to open subsets. -/
theorem isLocalScalarPDE_laplaceBeltramiPDE
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] :
    IsLocalScalarPDE (laplaceBeltramiPDE I M) := by
  rw [isLocalScalarPDE_iff]
  intro U V u _ hUV hu
  rw [laplaceBeltramiPDE_isSolution_iff] at hu ⊢
  exact fun x hx ↦ hu x (hUV hx)

/-- For a local PDE on a boundaryless manifold `M`, the comparison principle on connected
bounded open domains implies `HasComparisonPrinciple P` on all bounded open subsets `Ω ⊆ M`. -/
theorem hasComparisonPrinciple_of_isConnected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M]
    {P : ScalarPDE M} (hloc : IsLocalScalarPDE P)
    (hconn : ∀ ⦃Ω : Set M⦄, IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
      ∀ ⦃u v : M → ℝ⦄, P.IsSolution Ω u → P.IsSolution Ω v →
        (∀ x : ℕ → M, LeavesCompactSubsets Ω x →
          Filter.limsup (fun k ↦ ((u (x k) - v (x k) : ℝ) : EReal)) atTop ≤ 0) →
        ∀ y ∈ Ω, u y ≤ v y) :
    HasComparisonPrinciple P := by
  rw [hasComparisonPrinciple_iff]
  intro Ω hΩ_open hΩ_bdd u v hu hv hbdry y hy
  set C : Set M := connectedComponentIn Ω y
  have hC_open : IsOpen C := isOpen_connectedComponentIn_of_isOpen (I := I) hΩ_open y
  have hC_sub : C ⊆ Ω := connectedComponentIn_subset Ω y
  have hy_C : y ∈ C := mem_connectedComponentIn hy
  have hC_conn : IsConnected C := ⟨⟨y, hy_C⟩, isPreconnected_connectedComponentIn⟩
  have hC_bdd : Bornology.IsBounded C := hΩ_bdd.subset hC_sub
  have hu_C : P.IsSolution C u := isLocalScalarPDE_iff.mp hloc hC_open hC_sub hu
  have hv_C : P.IsSolution C v := isLocalScalarPDE_iff.mp hloc hC_open hC_sub hv
  have hbdry_C : ∀ x : ℕ → M, LeavesCompactSubsets C x →
      Filter.limsup (fun k ↦ ((u (x k) - v (x k) : ℝ) : EReal)) atTop ≤ 0 := by
    intro x hx
    rw [leavesCompactSubsets_iff] at hx
    refine hbdry x ((leavesCompactSubsets_iff).mpr ⟨fun k ↦ hC_sub (hx.1 k), fun K hK hKΩ ↦ ?_⟩)
    have hKC_sub : K ∩ C ⊆ C := inter_subset_right
    have hKC_cpt : IsCompact (K ∩ C) := by
      let ι : Ω → M := Subtype.val
      have hK_sub_cpt : IsCompact (ι ⁻¹' K) :=
        IsInducing.subtypeVal.isCompact_preimage' hK (by simpa [ι] using hKΩ)
      have hC_sub_closed : IsClosed (ι ⁻¹' C) := by
        change IsClosed (Subtype.val ⁻¹' connectedComponentIn Ω y)
        rw [connectedComponentIn_eq_image hy, Subtype.val_injective.preimage_image]
        exact isClosed_connectedComponent
      have hinter_cpt : IsCompact (ι ⁻¹' K ∩ ι ⁻¹' C) := hK_sub_cpt.inter_right hC_sub_closed
      have him : ι '' (ι ⁻¹' K ∩ ι ⁻¹' C) = K ∩ C := by
        ext z
        constructor
        · rintro ⟨⟨w, hw⟩, ⟨hwK, hwC⟩, rfl⟩
          exact ⟨hwK, hwC⟩
        · rintro ⟨hzK, hzC⟩
          exact ⟨⟨z, hKΩ hzK⟩, ⟨hzK, hzC⟩, rfl⟩
      exact him ▸ hinter_cpt.image continuous_subtype_val
    filter_upwards [hx.2 (K ∩ C) hKC_cpt hKC_sub] with k hk hmem
    exact hk ⟨hmem, hx.1 k⟩
  exact hconn hC_open hC_conn hC_bdd hu_C hv_C hbdry_C y hy_C

/-! ### 2. Right-translation and adjoint operator norms (Lemmas 1 and 2) -/

section RightTranslationAndAdjoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]

private theorem norm_mulInvariantVectorField_eq (hL : IsLeftInvariantMetric I G) (x : G)
    (X : TangentSpace I (1 : G)) :
    ‖mulInvariantVectorField X x‖ = ‖X‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, (isLeftInvariantMetric_iff I).mp hL x X X]

private theorem norm_mfderiv_mul_right_mulInvariantVectorField [LieGroup I 1 G]
    (hL : IsLeftInvariantMetric I G) (g h : G) (X : TangentSpace I (1 : G)) :
    ‖mfderiv I I (· * g) h (mulInvariantVectorField X h)‖ = ‖adjointMap I g⁻¹ X‖ := by
  have h1 : mfderiv I I (· * g) h (mulInvariantVectorField X h) =
      mulInvariantVectorField (adjointMap I g⁻¹ X) (h * g) := by
    rw [adjointMap_apply]
    exact TauCeti.Lie.mfderiv_mul_right_mulInvariantVectorField (I := I) g h X
  rw [h1, norm_mulInvariantVectorField_eq hL (h * g) (adjointMap I g⁻¹ X)]

private theorem norm_mfderiv_mul_right_one [LieGroup I 1 G]
    (hL : IsLeftInvariantMetric I G) (g : G) (X : TangentSpace I (1 : G)) :
    ‖mfderiv I I (· * g) (1 : G) X‖ = ‖adjointMap I g⁻¹ X‖ := by
  have h := norm_mfderiv_mul_right_mulInvariantVectorField hL g (1 : G) X
  rwa [mulInvariantVectorField_one] at h

/-- For a left-invariant Riemannian metric on a Lie group `G`, the operator norm
`R(g)_h = ‖(R_g)_{*, h}‖` is independent of `h ∈ G`. -/
theorem rightTransNormAt_eq_rightTransNorm [LieGroup I 1 G] (hL : IsLeftInvariantMetric I G)
    (g h : G) :
    rightTransNormAt I g h = rightTransNorm I g := by
  rw [rightTransNormAt_def, rightTransNorm_def]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _
      (ContinuousLinearMap.opNorm_nonneg (mfderiv I I (· * g) (1 : G))) fun v ↦ ?_
    obtain ⟨X : TangentSpace I (1 : G), rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
    rw [norm_mfderiv_mul_right_mulInvariantVectorField hL g h X,
      ← norm_mfderiv_mul_right_one hL g X, norm_mulInvariantVectorField_eq hL h X]
    exact ContinuousLinearMap.le_opNorm (mfderiv I I (· * g) (1 : G)) X
  · refine ContinuousLinearMap.opNorm_le_bound _
      (ContinuousLinearMap.opNorm_nonneg (mfderiv I I (· * g) h)) fun X ↦ ?_
    rw [norm_mfderiv_mul_right_one hL g X,
      ← norm_mfderiv_mul_right_mulInvariantVectorField hL g h X,
      ← norm_mulInvariantVectorField_eq hL h X]
    exact ContinuousLinearMap.le_opNorm (mfderiv I I (· * g) h) (mulInvariantVectorField X h)

private theorem norm_adjointMap_le [LieGroup I 1 G] (g : G) (X : TangentSpace I (1 : G)) :
    ‖adjointMap I g X‖ ≤ adjointNorm I g * ‖X‖ := by
  rw [adjointNorm_def]
  exact @ContinuousLinearMap.le_opNorm ℝ ℝ (TangentSpace I (1 : G)) (TangentSpace I (1 : G))
    inferInstance inferInstance _ _ inferInstance inferInstance (RingHom.id ℝ) _
    (adjointMap I g) X

private theorem adjointNorm_le_bound [LieGroup I 1 G] (g : G) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ X : TangentSpace I (1 : G), ‖adjointMap I g X‖ ≤ M * ‖X‖) :
    adjointNorm I g ≤ M := by
  rw [adjointNorm_def]
  exact @ContinuousLinearMap.opNorm_le_bound ℝ ℝ (TangentSpace I (1 : G)) (TangentSpace I (1 : G))
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (RingHom.id ℝ) (adjointMap I g) M hM h

/-- On a Lie group with a left-invariant Riemannian metric, `R(g) = ‖Ad_{g⁻¹}‖` (since
`(L_{g⁻¹})_* ∘ (R_g)_*` at `1` is the differential of `x ↦ g⁻¹ x g`, which is `Ad_{g⁻¹}`). -/
theorem rightTransNorm_eq_adjointNorm_inv [LieGroup I 1 G] (hL : IsLeftInvariantMetric I G)
    (g : G) :
    rightTransNorm I g = adjointNorm I g⁻¹ := by
  apply le_antisymm
  · rw [rightTransNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (adjointNorm_nonneg g⁻¹) fun X ↦ ?_
    rw [norm_mfderiv_mul_right_one hL g X]
    exact norm_adjointMap_le g⁻¹ X
  · refine adjointNorm_le_bound g⁻¹ (rightTransNorm_nonneg g) fun X ↦ ?_
    rw [← norm_mfderiv_mul_right_one hL g X, rightTransNorm_def]
    exact ContinuousLinearMap.le_opNorm (mfderiv I I (· * g) (1 : G)) X

/-- Inverse-argument form of the right-translation adjoint identity: `R(g⁻¹) = ‖Ad_g‖`. -/
theorem rightTransNorm_inv_eq_adjointNorm [LieGroup I 1 G] (hL : IsLeftInvariantMetric I G)
    (g : G) :
    rightTransNorm I g⁻¹ = adjointNorm I g := by
  rw [rightTransNorm_eq_adjointNorm_inv hL g⁻¹, inv_inv]

/-- Basepoint-independent right-translation adjoint identity: `R(g)_h = ‖Ad_{g⁻¹}‖` for all
`g, h ∈ G`. -/
theorem rightTransNormAt_eq_adjointNorm_inv [LieGroup I 1 G] (hL : IsLeftInvariantMetric I G)
    (g h : G) :
    rightTransNormAt I g h = adjointNorm I g⁻¹ := by
  rw [rightTransNormAt_eq_rightTransNorm hL g h, rightTransNorm_eq_adjointNorm_inv hL g]

/-- Submultiplicativity of the adjoint operator norm: `‖Ad_{g h}‖ ≤ ‖Ad_g‖ * ‖Ad_h‖`. -/
theorem adjointNorm_mul_le [LieGroup I 1 G] (g h : G) :
    adjointNorm I (g * h) ≤ adjointNorm I g * adjointNorm I h := by
  rw [adjointNorm_def, adjointNorm_def, adjointNorm_def, adjointMap_mul]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- At the neutral element `1 : G`, `‖Ad_1‖ = 1` whenever the Lie algebra is nontrivial. -/
theorem adjointNorm_one [LieGroup I 1 G] [Nontrivial E] :
    adjointNorm I (1 : G) = 1 := by
  have : Nontrivial (TangentSpace I (1 : G)) := ‹Nontrivial E›
  rw [adjointNorm_def, adjointMap_one, ContinuousLinearMap.norm_id]

/-- Since `Ad_g ∘ Ad_{g⁻¹} = id`, at least one of `‖Ad_g‖` and `‖Ad_{g⁻¹}‖` is `≥ 1` on any
nontrivial Lie group. -/
theorem one_le_max_adjointNorm_inv [LieGroup I 1 G] [Nontrivial E] (g : G) :
    1 ≤ max (adjointNorm I g) (adjointNorm I g⁻¹) := by
  have h1 : (1 : ℝ) = adjointNorm I (g * g⁻¹) := by
    rw [mul_inv_cancel, adjointNorm_one (I := I) (G := G)]
  have hmul : (1 : ℝ) ≤ adjointNorm I g * adjointNorm I g⁻¹ := by
    rw [h1]
    exact adjointNorm_mul_le g g⁻¹
  by_contra hlt
  push Not at hlt
  rcases max_lt_iff.mp hlt with ⟨hg, hginv⟩
  have hprod : adjointNorm I g * adjointNorm I g⁻¹ < 1 * 1 :=
    mul_lt_mul'' hg hginv (adjointNorm_nonneg g) (adjointNorm_nonneg g⁻¹)
  linarith

/-- If `Ad_g` preserves norms on `T₁G` (as holds for any bi-invariant metric) and `E` is
nontrivial, then `‖Ad_g‖ = 1`. -/
theorem adjointNorm_eq_one_of_norm_eq [LieGroup I 1 G] [Nontrivial E] {g : G}
    (hiso : ∀ X : TangentSpace I (1 : G), ‖adjointMap I g X‖ = ‖X‖) :
    adjointNorm I g = 1 := by
  apply le_antisymm
  · refine adjointNorm_le_bound g zero_le_one fun X ↦ ?_
    rw [hiso X, one_mul]
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    set X : TangentSpace I (1 : G) := v
    have hXpos : 0 < ‖X‖ :=
      (@norm_pos_iff (TangentSpace I (1 : G)) inferInstance X).mpr hv
    have hle := norm_adjointMap_le g X
    rw [hiso X] at hle
    nlinarith

omit [RiemannianBundle (fun x : G ↦ TangentSpace I x)] in
/-- Smoothness/continuity of `adjointMap`: on a finite-dimensional smooth Lie group, `g ↦ Ad_g` is
continuous into `T₁G →L[ℝ] T₁G`. -/
theorem continuous_adjointMap [FiniteDimensional ℝ E] [LieGroup I ∞ G] :
    Continuous (adjointMap I : G → TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G)) := by
  have _ : FiniteDimensional ℝ (TangentSpace I (1 : G)) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) (1 : G)
  let eLin : E ≃ₗ[ℝ] TangentSpace I (1 : G) :=
    { toFun := fun v ↦ v
      invFun := fun v ↦ v
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e : E ≃L[ℝ] TangentSpace I (1 : G) := eLin.toContinuousLinearEquiv
  have heq : (adjointMap I : G → TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G)) =
      (e.arrowCongr e) ∘
        fun g : G ↦ show E →L[ℝ] E from TauCeti.Lie.adjointContinuousLinearMap (I := I) g := by
    funext g
    ext X
    rw [Function.comp_apply, ContinuousLinearEquiv.arrowCongr_apply, adjointMap_apply]
    rfl
  rw [heq]
  exact (e.arrowCongr e).continuous.comp
    (TauCeti.Lie.contMDiff_adjointContinuousLinearMap (I := I) (G := G)).continuous

/-- On a finite-dimensional smooth Lie group, `g ↦ adjointNorm I g` is continuous. -/
theorem continuous_adjointNorm [FiniteDimensional ℝ E] [LieGroup I ∞ G] :
    Continuous (adjointNorm I : G → ℝ) := by
  let instSN : SeminormedAddCommGroup (TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G)) :=
    @ContinuousLinearMap.toSeminormedAddCommGroup ℝ ℝ
      (TangentSpace I (1 : G)) (TangentSpace I (1 : G))
      inferInstance inferInstance _ _ inferInstance inferInstance (RingHom.id ℝ) _
  have heq : (adjointNorm I : G → ℝ) = fun g : G ↦ ‖adjointMap I g‖ :=
    funext fun g ↦ adjointNorm_def I g
  rw [heq]
  exact (@continuous_norm _ instSN.toSeminormedAddGroup).comp
    (continuous_adjointMap (I := I) (G := G))

end RightTranslationAndAdjoint

/-! ### 3. Gradient norm as an arc-length geodesic limit (Lemma 3) -/

section GeodesicGradientLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Along any curve `γ` on `[0, ε)` differentiable at `0` with initial velocity `v₀` at `x₀ = γ 0`,
`dist (γ t) x₀ / t → ‖v₀‖` as `t → 0⁺`. -/
private theorem tendsto_dist_div_of_mdifferentiableWithinAt {ε : ℝ} (hε : 0 < ε) {γ : ℝ → M}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Ico 0 ε) 0) :
    Tendsto (fun t ↦ dist (γ t) (γ 0) / t) (𝓝[>] 0)
      (𝓝 ‖curveVelocityWithin I γ (Ico 0 ε) 0‖) := by
  set p := γ 0
  set v₀ : TangentSpace I p := curveVelocityWithin I γ (Ico 0 ε) 0
  have h0_mem : (0 : ℝ) ∈ Ico 0 ε := left_mem_Ico.mpr hε
  have hu_diff : UniqueDiffWithinAt ℝ (Ico 0 ε) 0 := uniqueDiffOn_Ico 0 ε 0 h0_mem
  obtain ⟨r, _, hN⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
  set U : Set (TangentSpace I p) := Metric.ball 0 r
  set L : M → E := fun q ↦ (riemannianLog I M p U q : E)
  have hL_mdiff : MDifferentiableAt I 𝓘(ℝ, E) L p :=
    hN.mdifferentiableAt_riemannianLog hN.self_mem_image
  have hL_deriv_id : mfderiv I 𝓘(ℝ, E) L p v₀ = (v₀ : E) := by
    have hcomp := hN.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hN.zero_mem
    have happ := DFunLike.congr_fun hcomp v₀
    change mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) (riemannianExp I M p 0)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 v₀) = v₀ at happ
    rw [mfderiv_riemannianExp_apply_zero p v₀] at happ
    have hexp0 : riemannianExp I M p 0 = p := riemannianExp_zero p
    exact (congrArg (fun q ↦ (mfderiv I 𝓘(ℝ, E) L q v₀ : E)) hexp0).symm.trans happ
  have hcomp_diff : DifferentiableWithinAt ℝ (L ∘ γ) (Ico 0 ε) 0 :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.mp
      (hL_mdiff.comp_mdifferentiableWithinAt 0 hγ)
  have hderiv_val : derivWithin (L ∘ γ) (Ico 0 ε) 0 = (v₀ : E) := by
    rw [← curveVelocityWithin_eq_derivWithin]
    exact (curveVelocityWithin_map hL_mdiff hu_diff hγ).trans hL_deriv_id
  have hderiv_Ico : HasDerivWithinAt (L ∘ γ) (v₀ : E) (Ico 0 ε) 0 :=
    hderiv_val ▸ hcomp_diff.hasDerivWithinAt
  have hmem_Ico : Ico (0 : ℝ) ε ∈ 𝓝[>] 0 :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨ε, hε, Ioo_subset_Ico_self⟩
  have hderiv_Ioi : HasDerivWithinAt (L ∘ γ) (v₀ : E) (Ioi 0) 0 :=
    hderiv_Ico.mono_of_mem_nhdsWithin hmem_Ico
  have hslope0 : Tendsto (slope (L ∘ γ) 0) (𝓝[Ioi (0 : ℝ) \ {0}] 0) (𝓝 (v₀ : E)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hderiv_Ioi
  have hIoi_diff : Ioi (0 : ℝ) \ {0} = Ioi 0 :=
    sdiff_eq_left.mpr (disjoint_singleton_right.mpr (lt_irrefl 0))
  rw [hIoi_diff] at hslope0
  have hLp : L p = 0 := hN.riemannianLog_self
  have hslope_tp : Tendsto (fun t : ℝ ↦ (t⁻¹ • riemannianLog I M p U (γ t))) (𝓝[>] 0)
      (𝓝 v₀) := by
    refine hslope0.congr fun t ↦ ?_
    change (t - 0)⁻¹ • (L (γ t) - L p) = t⁻¹ • L (γ t)
    rw [sub_zero, hLp, sub_zero]
  have hcont_tp : Continuous (fun w : TangentSpace I p ↦ ‖w‖) := continuous_norm
  have hnorm_slope : Tendsto ((fun w : TangentSpace I p ↦ ‖w‖) ∘
      fun t : ℝ ↦ t⁻¹ • riemannianLog I M p U (γ t)) (𝓝[>] 0) (𝓝 ‖v₀‖) :=
    hcont_tp.continuousAt.tendsto.comp hslope_tp
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ riemannianExp I M p '' U := by
    have hcont_γ : ContinuousWithinAt γ (Ioi 0) 0 :=
      hγ.continuousWithinAt.mono_of_mem_nhdsWithin hmem_Ico
    exact hcont_γ hN.image_mem_nhds
  refine hnorm_slope.congr' ?_
  filter_upwards [hnear, self_mem_nhdsWithin] with t ht (ht_pos : 0 < t)
  dsimp only [Function.comp_apply]
  have hedist := hN.edist_eq_enorm_riemannianLog_of_mem_ball subset_rfl ht
  have hdist : dist (γ t) p = ‖riemannianLog I M p U (γ t)‖ := by
    rw [dist_comm, dist_edist, hedist, eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht_pos, inv_mul_eq_div, hdist]

/-- Pointwise Riemannian directional gradient limit: if `u` is `C¹` at `x₀`, `∇ u(x₀) ≠ 0`, and
`γ` is a geodesic on `[0, ε)` starting at `x₀` with unit velocity `± ∇ u(x₀) / ‖∇ u(x₀)‖`, then
`|u(γ t) - u(x₀)| / dist(γ t, x₀) → ‖∇ u(x₀)‖` as `t → 0⁺`. -/
theorem norm_mgradient_eq_tendsto_abs_sub_div_dist_of_contMDiffAt
    {u : M → ℝ} {x₀ : M} (hu : ContMDiffAt I 𝓘(ℝ) 1 u x₀) (hgrad : mgradient I u x₀ ≠ 0)
    {ε : ℝ} (hε : 0 < ε) {γ : ℝ → M} (hγ : IsGeodesicCurveOn I γ (Ico 0 ε)) (hγ0 : γ 0 = x₀)
    (hγ' : curveVelocityWithin I γ (Ico 0 ε) 0 = ‖mgradient I u x₀‖⁻¹ • mgradient I u x₀ ∨
      curveVelocityWithin I γ (Ico 0 ε) 0 = -(‖mgradient I u x₀‖⁻¹ • mgradient I u x₀)) :
    Tendsto (fun t ↦ |u (γ t) - u x₀| / dist (γ t) x₀) (𝓝[>] 0) (𝓝 ‖mgradient I u x₀‖) := by
  subst hγ0
  set g₀ : TangentSpace I (γ 0) := mgradient I u (γ 0)
  set v₀ : TangentSpace I (γ 0) := curveVelocityWithin I γ (Ico 0 ε) 0
  have hg_pos : 0 < ‖g₀‖ := norm_pos_iff.mpr hgrad
  have h0_mem : (0 : ℝ) ∈ Ico 0 ε := left_mem_Ico.mpr hε
  have hu_diff : UniqueDiffWithinAt ℝ (Ico 0 ε) 0 := uniqueDiffOn_Ico 0 ε 0 h0_mem
  have hγ_mdiff : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Ico 0 ε) 0 :=
    hγ.mdifferentiableOn 0 h0_mem
  have hv₀_norm : ‖v₀‖ = 1 := by
    rcases hγ' with hpos | hneg
    · rw [hpos, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hg_pos,
        inv_mul_cancel₀ hg_pos.ne']
    · rw [hneg, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hg_pos,
        inv_mul_cancel₀ hg_pos.ne']
  have hdist_lim : Tendsto (fun t ↦ dist (γ t) (γ 0) / t) (𝓝[>] 0) (𝓝 1) := by
    simpa [v₀, hv₀_norm] using tendsto_dist_div_of_mdifferentiableWithinAt hε hγ_mdiff
  have hu_mdiff : MDifferentiableAt I 𝓘(ℝ) u (γ 0) := hu.mdifferentiableAt one_ne_zero
  have hcomp_diff : DifferentiableWithinAt ℝ (u ∘ γ) (Ico 0 ε) 0 :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.mp
      (hu_mdiff.comp_mdifferentiableWithinAt 0 hγ_mdiff)
  have hderiv_val : derivWithin (u ∘ γ) (Ico 0 ε) 0 = mvfderiv I u (γ 0) v₀ := by
    rw [← curveVelocityWithin_eq_derivWithin, mvfderiv_apply_eq_mfderiv_apply]
    exact curveVelocityWithin_map hu_mdiff hu_diff hγ_mdiff
  have hderiv_Ico : HasDerivWithinAt (u ∘ γ) (mvfderiv I u (γ 0) v₀) (Ico 0 ε) 0 :=
    hderiv_val ▸ hcomp_diff.hasDerivWithinAt
  have hmem_Ico : Ico (0 : ℝ) ε ∈ 𝓝[>] 0 :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨ε, hε, Ioo_subset_Ico_self⟩
  have hderiv_Ioi : HasDerivWithinAt (u ∘ γ) (mvfderiv I u (γ 0) v₀) (Ioi 0) 0 :=
    hderiv_Ico.mono_of_mem_nhdsWithin hmem_Ico
  have hslope0 : Tendsto (slope (u ∘ γ) 0) (𝓝[Ioi (0 : ℝ) \ {0}] 0)
      (𝓝 (mvfderiv I u (γ 0) v₀)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hderiv_Ioi
  have hIoi_diff : Ioi (0 : ℝ) \ {0} = Ioi 0 :=
    sdiff_eq_left.mpr (disjoint_singleton_right.mpr (lt_irrefl 0))
  rw [hIoi_diff] at hslope0
  have hslope : Tendsto (fun t : ℝ ↦ (u (γ t) - u (γ 0)) / t) (𝓝[>] 0)
      (𝓝 (mvfderiv I u (γ 0) v₀)) := by
    refine hslope0.congr fun t ↦ ?_
    change (t - 0)⁻¹ * (u (γ t) - u (γ 0)) = (u (γ t) - u (γ 0)) / t
    rw [sub_zero, inv_mul_eq_div]
  have habs_L : |mvfderiv I u (γ 0) v₀| = ‖g₀‖ := by
    rw [← inner_mgradient v₀]
    rcases hγ' with hpos | hneg
    · rw [hpos, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hg_pos.ne', one_mul, abs_of_pos hg_pos]
    · rw [hneg, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hg_pos.ne', one_mul, abs_neg, abs_of_pos hg_pos]
  have hnum_lim : Tendsto (fun t : ℝ ↦ |u (γ t) - u (γ 0)| / t) (𝓝[>] 0) (𝓝 ‖g₀‖) := by
    have habs_slope : Tendsto (abs ∘ fun t : ℝ ↦ (u (γ t) - u (γ 0)) / t) (𝓝[>] 0) (𝓝 ‖g₀‖) := by
      rw [← habs_L]
      exact continuous_abs.continuousAt.tendsto.comp hslope
    refine habs_slope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [Function.comp_apply]
    rw [abs_div, abs_of_pos ht]
  have hquot := hnum_lim.div hdist_lim one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact div_div_div_cancel_right₀ ht.ne' |u (γ t) - u (γ 0)| (dist (γ t) (γ 0))

/-- Directional gradient limit on `closure Ω`: for `u ∈ C¹(closure Ω)` and `x₀ ∈ closure Ω`
with `∇ u(x₀) ≠ 0`, along any geodesic `γ` on `[0, ε)` starting at `x₀` with initial velocity
`± ∇ u(x₀) / ‖∇ u(x₀)‖`, `|u(γ t) - u(x₀)| / dist(γ t, x₀) → ‖∇ u(x₀)‖` as `t → 0⁺`. -/
theorem norm_mgradient_eq_tendsto_abs_sub_div_dist
    {Ω : Set M} {u : M → ℝ} (hu : ∀ x ∈ closure Ω, ContMDiffAt I 𝓘(ℝ) 1 u x)
    {x₀ : M} (hx₀ : x₀ ∈ closure Ω) (hgrad : mgradient I u x₀ ≠ 0)
    {ε : ℝ} (hε : 0 < ε) {γ : ℝ → M} (hγ : IsGeodesicCurveOn I γ (Ico 0 ε)) (hγ0 : γ 0 = x₀)
    (hγ' : curveVelocityWithin I γ (Ico 0 ε) 0 = ‖mgradient I u x₀‖⁻¹ • mgradient I u x₀ ∨
      curveVelocityWithin I γ (Ico 0 ε) 0 = -(‖mgradient I u x₀‖⁻¹ • mgradient I u x₀)) :
    Tendsto (fun t ↦ |u (γ t) - u x₀| / dist (γ t) x₀) (𝓝[>] 0) (𝓝 ‖mgradient I u x₀‖) :=
  norm_mgradient_eq_tendsto_abs_sub_div_dist_of_contMDiffAt (hu x₀ hx₀) hgrad hε hγ hγ0 hγ'

end GeodesicGradientLimit

/-! ### 4. Right-translation Lipschitz bounds on distance (Lemma 4) -/

section RightTranslationDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [MetricSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
  [IsRiemannianManifold I G]

/-- Right-translation Lipschitz bound: on a Lie group `G` with a left-invariant Riemannian metric,
`dist (a * g) (b * g) ≤ R(g) * dist a b`. -/
theorem dist_mul_right_le_rightTransNorm (hL : IsLeftInvariantMetric I G) (a b g : G) :
    dist (a * g) (b * g) ≤ rightTransNorm I g * dist a b := by
  have _ : CompleteSpace G :=
    TauCeti.completeSpace_of_inner_mulInvariantVectorField ((isLeftInvariantMetric_iff I).mp hL)
  have ha : expDomain I G a = univ := expDomain_eq_univ_of_completeSpace (I := I) a
  obtain ⟨γ, hγ, hγ0, hγ1, hlen, -⟩ := exists_isGeodesicCurveOn_Icc_pathELength_eq_edist ha b
  have hγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) := hγ.contMDiffOn.of_le (by norm_num)
  have hR_c1 : ContMDiff I I 1 (· * g) := contMDiff_mul_right (I := I) (n := 1)
  have hcomp_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 ((· * g) ∘ γ) (Icc 0 1) :=
    hR_c1.comp_contMDiffOn hγ_c1
  have hedist_le : edist (a * g) (b * g) ≤ pathELength I ((· * g) ∘ γ) 0 1 := by
    simpa [Function.comp_apply, hγ0, hγ1] using
      IsRiemannianManifold.edist_le_pathELength hcomp_c1 zero_le_one
  have hptwise : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖mfderiv 𝓘(ℝ, ℝ) I ((· * g) ∘ γ) t 1‖ₑ ≤
        ENNReal.ofReal (rightTransNorm I g) * ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ₑ := by
    intro t ht
    have hγ_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
      (hγ.mdifferentiableOn t (Ioo_subset_Icc_self ht)).mdifferentiableAt (Icc_mem_nhds ht.1 ht.2)
    have hR_mdiff : MDifferentiableAt I I (· * g) (γ t) := hR_c1.mdifferentiable one_ne_zero (γ t)
    have hchain : mfderiv 𝓘(ℝ, ℝ) I ((· * g) ∘ γ) t 1 =
        mfderiv I I (· * g) (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) :=
      DFunLike.congr_fun (mfderiv_comp t hR_mdiff hγ_mdiff) (1 : ℝ)
    have hnorm : ‖mfderiv 𝓘(ℝ, ℝ) I ((· * g) ∘ γ) t 1‖ ≤
        rightTransNorm I g * ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ := by
      rw [hchain, ← rightTransNormAt_eq_rightTransNorm hL g (γ t), rightTransNormAt_def]
      exact ContinuousLinearMap.le_opNorm (mfderiv I I (· * g) (γ t)) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (rightTransNorm_nonneg g)]
    exact ENNReal.ofReal_le_ofReal hnorm
  have hpath_le : pathELength I ((· * g) ∘ γ) 0 1 ≤
      ENNReal.ofReal (rightTransNorm I g) * pathELength I γ 0 1 := by
    rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo,
      ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact MeasureTheory.lintegral_mono_ae
      ((MeasureTheory.ae_restrict_mem measurableSet_Ioo).mono hptwise)
  have htot : edist (a * g) (b * g) ≤ ENNReal.ofReal (rightTransNorm I g * dist a b) := by
    calc edist (a * g) (b * g)
        ≤ pathELength I ((· * g) ∘ γ) 0 1 := hedist_le
      _ ≤ ENNReal.ofReal (rightTransNorm I g) * pathELength I γ 0 1 := hpath_le
      _ = ENNReal.ofReal (rightTransNorm I g) * edist a b := by rw [hlen]
      _ = ENNReal.ofReal (rightTransNorm I g * dist a b) := by
          rw [edist_dist, ENNReal.ofReal_mul (rightTransNorm_nonneg g)]
  exact (edist_le_ofReal (mul_nonneg (rightTransNorm_nonneg g) dist_nonneg)).mp htot

/-- Lower bound for right-translation distance: `dist a b ≤ R(g⁻¹) * dist (a * g) (b * g)`. -/
theorem dist_le_rightTransNorm_inv_mul_dist_mul_right (hL : IsLeftInvariantMetric I G)
    (a b g : G) :
    dist a b ≤ rightTransNorm I g⁻¹ * dist (a * g) (b * g) := by
  simpa only [mul_inv_cancel_right] using
    dist_mul_right_le_rightTransNorm hL (a * g) (b * g) g⁻¹

end RightTranslationDistance

/-! ### 5. Boundary gradient estimates on bounded domains (Theorem 2) -/

section GradientEstimates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

omit [I.Boundaryless] in
private theorem continuousAt_norm_mgradient
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {u : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) 1 u x) :
    ContinuousAt (fun y ↦ ‖mgradient I u y‖) x := by
  have _ : IsManifold I ((0 : ℕ∞ω) + 1) M := by
    simpa only [zero_add] using (inferInstance : IsManifold I 1 M)
  have hgrad : ContMDiffAt I I.tangent 0
      (fun y ↦ (⟨y, mgradient I u y⟩ : TangentBundle I M)) x :=
    contMDiffAt_mgradient (n := 0) (by simpa only [zero_add] using hu)
  have hsq : ContMDiffAt I 𝓘(ℝ) 0
      (fun y ↦ inner ℝ (mgradient I u y) (mgradient I u y)) x :=
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
      (b := id) hgrad hgrad
  have hcont_sq : ContinuousAt (fun y ↦ ‖mgradient I u y‖ ^ 2) x := by
    simpa only [real_inner_self_eq_norm_sq] using hsq.continuousAt
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    Real.continuous_sqrt.continuousAt.comp hcont_sq

/-- Local Riemannian Lipschitz bound near a `C¹` point `y₀`: on any complete Riemannian manifold,
for every `δ > 0` there is `r > 0` such that `|u q - u p| ≤ (‖∇ u(y₀)‖ + δ) * dist p q` for all
`p, q ∈ B(y₀, r)`. -/
private theorem exists_abs_sub_le_norm_mgradient_add_mul_dist
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {u : M → ℝ} {y₀ : M} (hu : ContMDiffAt I 𝓘(ℝ) 1 u y₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ p ∈ Metric.ball y₀ r, ∀ q ∈ Metric.ball y₀ r,
      |u q - u p| ≤ (‖mgradient I u y₀‖ + δ) * dist p q := by
  obtain ⟨V, hV_open, hy₀V, huV_raw⟩ :=
    (contMDiffWithinAt_univ.mpr hu).contMDiffOn' (m := 1) le_rfl (by simp)
  have huV : ContMDiffOn I 𝓘(ℝ) 1 u V := by
    simpa only [insert_eq_of_mem (mem_univ y₀), univ_inter] using huV_raw
  have hnorm_nhds : {w : M | ‖mgradient I u w‖ < ‖mgradient I u y₀‖ + δ} ∈ 𝓝 y₀ :=
    (continuousAt_norm_mgradient hu).eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (hV_open.mem_nhds hy₀V) hnorm_nhds)
  refine ⟨r / 3, by positivity, fun p hp q hq ↦ ?_⟩
  have hp_univ : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace (I := I) p
  obtain ⟨σ, hσ, hσ0, hσ1, hlen, hsublen⟩ :=
    exists_isGeodesicCurveOn_Icc_pathELength_eq_edist hp_univ q
  have hσ_in_ball : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Metric.ball y₀ r := by
    intro t ht
    have hed : edist p (σ t) ≤ edist p q := by
      calc edist p (σ t)
          = edist (σ 0) (σ t) := by rw [hσ0]
        _ = pathELength I σ 0 t := (hsublen 0 (left_mem_Icc.mpr zero_le_one) t ht ht.1).symm
        _ ≤ pathELength I σ 0 1 := pathELength_mono le_rfl ht.2
        _ = edist p q := hlen
    have hdp : dist p (σ t) ≤ dist p q := by
      rw [edist_dist, edist_dist] at hed
      exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hed
    have hp_lt : dist p y₀ < r / 3 := hp
    have hq_lt : dist q y₀ < r / 3 := hq
    have hpq_lt : dist p q < 2 * (r / 3) := by
      linarith [dist_triangle_right p q y₀]
    rw [Metric.mem_ball]
    calc dist (σ t) y₀
        ≤ dist (σ t) p + dist p y₀ := dist_triangle (σ t) p y₀
      _ = dist p (σ t) + dist p y₀ := by rw [dist_comm (σ t) p]
      _ < r := by linarith
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ‖curveVelocityWithin I σ (Icc 0 1) t‖ = dist p q := by
    intro t ht
    have hpath := hσ.pathELength_eq isPreconnected_Icc (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) ht
    rw [hlen, sub_zero, ENNReal.ofReal_one, mul_one, edist_dist, ← ofReal_norm] at hpath
    exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) dist_nonneg).mp hpath.symm
  have hD : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (u ∘ σ)
        (mvfderiv I u (σ t) (curveVelocityWithin I σ (Icc 0 1) t)) (Icc 0 1) t := by
    intro t ht
    have hw := hr_sub (hσ_in_ball t ht)
    have hu_mdiff : MDifferentiableAt I 𝓘(ℝ) u (σ t) :=
      ((huV (σ t) hw.1).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
        (hV_open.mem_nhds hw.1)
    have hσ_mdiff : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I σ (Icc 0 1) t :=
      hσ.mdifferentiableOn t ht
    have hu_uniq : UniqueDiffWithinAt ℝ (Icc 0 1) t := uniqueDiffOn_Icc zero_lt_one t ht
    have hcomp_diff : DifferentiableWithinAt ℝ (u ∘ σ) (Icc 0 1) t :=
      mdifferentiableWithinAt_iff_differentiableWithinAt.mp
        (hu_mdiff.comp_mdifferentiableWithinAt t hσ_mdiff)
    have hval : derivWithin (u ∘ σ) (Icc 0 1) t =
        mvfderiv I u (σ t) (curveVelocityWithin I σ (Icc 0 1) t) := by
      rw [← curveVelocityWithin_eq_derivWithin, mvfderiv_apply_eq_mfderiv_apply]
      exact curveVelocityWithin_map hu_mdiff hu_uniq hσ_mdiff
    exact hval ▸ hcomp_diff.hasDerivWithinAt
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖mvfderiv I u (σ t) (curveVelocityWithin I σ (Icc 0 1) t)‖ ≤
        (‖mgradient I u y₀‖ + δ) * dist p q := by
    intro t ht
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    have hw := hr_sub (hσ_in_ball t ht_Icc)
    rw [Real.norm_eq_abs, ← inner_mgradient]
    calc |⟪mgradient I u (σ t), curveVelocityWithin I σ (Icc 0 1) t⟫_ℝ|
        ≤ ‖mgradient I u (σ t)‖ * ‖curveVelocityWithin I σ (Icc 0 1) t‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖mgradient I u (σ t)‖ * dist p q := by rw [hspeed t ht_Icc]
      _ ≤ (‖mgradient I u y₀‖ + δ) * dist p q :=
          mul_le_mul_of_nonneg_right hw.2.le dist_nonneg
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hD hbound
  simpa only [Function.comp_apply, hσ0, hσ1, Real.norm_eq_abs] using hmvt

/-- On a proper metric space, any nonempty bounded open set carrying a solution of an
additive-constant-invariant PDE with the comparison principle has nonempty frontier. -/
private theorem nonempty_frontier_of_isSolution
    {M : Type*} [MetricSpace M] [ProperSpace M] {P : ScalarPDE M}
    (hadd : IsAddConstInvariantPDE P) (hcomp : HasComparisonPrinciple P)
    {Ω : Set M} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u : M → ℝ} (hu : P.IsSolution Ω u) {x : M} (hx : x ∈ Ω) :
    (frontier Ω).Nonempty := by
  by_contra hfr_empty
  rw [Set.not_nonempty_iff_eq_empty] at hfr_empty
  have hclos_eq : closure Ω = Ω := by
    apply Subset.antisymm _ subset_closure
    intro z hz
    by_contra hzΩ
    have hz_fr : z ∈ frontier Ω := ⟨hz, by rwa [hΩ_open.interior_eq]⟩
    rw [hfr_empty] at hz_fr
    exact hz_fr
  have hΩ_cpt : IsCompact Ω := hclos_eq ▸ hΩ_bdd.isCompact_closure
  have hno_leaves : ∀ seq : ℕ → M, ¬ LeavesCompactSubsets Ω seq := by
    intro seq hseq
    rw [leavesCompactSubsets_iff] at hseq
    obtain ⟨k, hk⟩ := (hseq.2 Ω hΩ_cpt Subset.rfl).exists
    exact hk (hseq.1 k)
  have hv : P.IsSolution Ω (fun y ↦ u y + (-1)) :=
    isAddConstInvariantPDE_iff.mp hadd (-1) hu
  have hle := hasComparisonPrinciple_iff.mp hcomp hΩ_open hΩ_bdd hu hv
    (fun seq hseq ↦ (hno_leaves seq hseq).elim) x hx
  linarith

/-- Boundary maximum principle for differences of two solutions continuous on `closure U`. -/
private theorem le_exists_frontier_of_isSolution
    {M : Type*} [MetricSpace M] [ProperSpace M] {P : ScalarPDE M}
    (hadd : IsAddConstInvariantPDE P) (hcomp : HasComparisonPrinciple P)
    {U : Set M} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {u v : M → ℝ} (hu : P.IsSolution U u) (hv : P.IsSolution U v)
    (hu_cont : ContinuousOn u (closure U)) (hv_cont : ContinuousOn v (closure U))
    {x : M} (hx : x ∈ U) :
    ∃ y ∈ frontier U, u x - v x ≤ u y - v y := by
  have hfr_ne : (frontier U).Nonempty :=
    nonempty_frontier_of_isSolution hadd hcomp hU_open hU_bdd hu hx
  have hfr_cpt : IsCompact (frontier U) :=
    hU_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  set w : M → ℝ := fun z ↦ u z - v z
  have hw_cont : ContinuousOn w (closure U) := hu_cont.sub hv_cont
  obtain ⟨y, hy_fr, hy_max⟩ :=
    hfr_cpt.exists_isMaxOn hfr_ne (hw_cont.mono frontier_subset_closure)
  set c : ℝ := w y
  have hv' : P.IsSolution U (fun z ↦ v z + c) :=
    isAddConstInvariantPDE_iff.mp hadd c hv
  have hbdry : ∀ q : ℕ → M, LeavesCompactSubsets U q →
      Filter.limsup (fun n ↦ ((u (q n) - (v (q n) + c) : ℝ) : EReal)) atTop ≤ 0 := by
    intro q hq
    rw [limsup_coe_ereal_nonpos_iff]
    intro η hη
    by_contra hnot
    rw [Filter.eventually_atTop] at hnot
    push Not at hnot
    choose ψ hψ_ge hψ_gt using hnot
    have hψ_tend : Tendsto ψ atTop atTop := tendsto_atTop_mono hψ_ge tendsto_id
    rw [leavesCompactSubsets_iff] at hq
    obtain ⟨p₀, hp₀_clos, θ, hθ_mono, hθ_tend⟩ :=
      hU_bdd.isCompact_closure.isSeqCompact fun m ↦ subset_closure (hq.1 (ψ m))
    have hp₀_not_U : p₀ ∉ U := by
      intro hp₀U
      obtain ⟨r, hr_pos, hr_sub⟩ :=
        Metric.nhds_basis_closedBall.mem_iff.mp (hU_open.mem_nhds hp₀U)
      have hev_out := (hψ_tend.comp hθ_mono.tendsto_atTop).eventually
        (hq.2 (Metric.closedBall p₀ r) (isCompact_closedBall p₀ r) hr_sub)
      have hev_in := hθ_tend.eventually
        (Filter.mem_of_superset (Metric.ball_mem_nhds p₀ hr_pos) Metric.ball_subset_closedBall)
      obtain ⟨m, hm_out, hm_in⟩ := (hev_out.and hev_in).exists
      exact hm_out hm_in
    have hp₀_fr : p₀ ∈ frontier U := ⟨hp₀_clos, by rwa [hU_open.interior_eq]⟩
    have hw_p₀_le : w p₀ ≤ c := hy_max hp₀_fr
    have hw_tend : Tendsto (fun m ↦ w (q (ψ (θ m)))) atTop (𝓝 (w p₀)) := by
      have hsub_tend : Tendsto (fun m ↦ q (ψ (θ m))) atTop (𝓝[closure U] p₀) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_tend
          (Eventually.of_forall fun m ↦ subset_closure (hq.1 (ψ (θ m))))
      exact (hw_cont p₀ hp₀_clos).tendsto.comp hsub_tend
    have hge_lim : c + η ≤ w p₀ :=
      ge_of_tendsto' hw_tend fun m ↦ by
        dsimp only [w]
        linarith [hψ_gt (θ m)]
    linarith
  have hcmp := hasComparisonPrinciple_iff.mp hcomp hU_open hU_bdd hu hv' hbdry x hx
  exact ⟨y, hy_fr, by linarith⟩

section LieGroupEstimates

variable {G : Type*} [MetricSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
  [IsRiemannianManifold I G]

private theorem bddAbove_adjointNorm_image_of_isBounded (hL : IsLeftInvariantMetric I G)
    {S : Set G} (hS : Bornology.IsBounded S) :
    BddAbove (adjointNorm I '' S) := by
  have _ : CompleteSpace G :=
    TauCeti.completeSpace_of_inner_mulInvariantVectorField ((isLeftInvariantMetric_iff I).mp hL)
  have _ : ProperSpace G := properSpace_of_completeSpace (I := I)
  exact (hS.isCompact_closure.image continuous_adjointNorm).bddAbove.mono
    (image_mono subset_closure)

private theorem bddAbove_norm_mgradient_image_of_isBounded (hL : IsLeftInvariantMetric I G)
    {Ω S : Set G} (hΩ_bdd : Bornology.IsBounded Ω) (hS : S ⊆ closure Ω)
    {u : G → ℝ} (hu : ∀ x ∈ closure Ω, ContMDiffAt I 𝓘(ℝ) 1 u x) :
    BddAbove ((fun x ↦ ‖mgradient I u x‖) '' S) := by
  have _ : CompleteSpace G :=
    TauCeti.completeSpace_of_inner_mulInvariantVectorField ((isLeftInvariantMetric_iff I).mp hL)
  have _ : ProperSpace G := properSpace_of_completeSpace (I := I)
  have hcont : ContinuousOn (fun x ↦ ‖mgradient I u x‖) (closure Ω) :=
    fun x hx ↦ (continuousAt_norm_mgradient (hu x hx)).continuousWithinAt
  exact (hΩ_bdd.isCompact_closure.image_of_continuousOn hcont).bddAbove.mono (image_mono hS)

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
  [IsRiemannianManifold I G] in
private theorem supNormGrad_nonneg {S : Set G} {u : G → ℝ} :
    0 ≤ supNormGrad I S u := by
  rw [supNormGrad_def]
  exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _)

omit [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)] [IsRiemannianManifold I G] in
private theorem supAdjointNorm_nonneg {S : Set G} :
    0 ≤ supAdjointNorm I S := by
  rw [supAdjointNorm_def]
  exact Real.sSup_nonneg (by rintro _ ⟨g, _, rfl⟩; exact adjointNorm_nonneg (I := I) g)

/-- Master pointwise-to-frontier gradient estimate on any bounded open set `Ω ⊆ G`: for every
`x ∈ Ω`, there exists a boundary point `y₀ ∈ frontier Ω` such that
`‖∇ u(x)‖ ≤ ‖Ad_{y₀⁻¹ x}‖ * ‖∇ u(y₀)‖`. -/
theorem norm_mgradient_le_exists_frontier_of_isOpen_isBounded
    (hL : IsLeftInvariantMetric I G) {P : ScalarPDE G}
    (hloc : IsLocalScalarPDE P) (hleft : IsLeftInvariantPDE P)
    (hadd : IsAddConstInvariantPDE P) (hcomp : HasComparisonPrinciple P)
    {Ω : Set G} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u : G → ℝ} (hu_reg : ∀ y ∈ closure Ω, ContMDiffAt I 𝓘(ℝ) 1 u y)
    (hu_sol : P.IsSolution Ω u) {x : G} (hx : x ∈ Ω) :
    ∃ y₀ ∈ frontier Ω,
      ‖mgradient I u x‖ ≤ adjointNorm I (y₀⁻¹ * x) * ‖mgradient I u y₀‖ := by
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞ (G := G)
  have _ : CompleteSpace G :=
    TauCeti.completeSpace_of_inner_mulInvariantVectorField ((isLeftInvariantMetric_iff I).mp hL)
  have _ : ProperSpace G := properSpace_of_completeSpace (I := I)
  by_cases hgrad : mgradient I u x = 0
  · obtain ⟨y₀, hy₀⟩ := nonempty_frontier_of_isSolution hadd hcomp hΩ_open hΩ_bdd hu_sol hx
    refine ⟨y₀, hy₀, ?_⟩
    rw [hgrad, norm_zero]
    exact mul_nonneg (adjointNorm_nonneg (I := I) _) (norm_nonneg _)
  -- Unit steepest-descent geodesic ray from `x`.
  set g₀ : TangentSpace I x := mgradient I u x
  have hg₀_pos : 0 < ‖g₀‖ := norm_pos_iff.mpr hgrad
  set v : TangentSpace I x := -(‖g₀‖⁻¹ • g₀)
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hg₀_pos,
      inv_mul_cancel₀ hg₀_pos.ne']
  set γ : ℝ → G := maximalGeodesic I G x v
  have hγ_from : IsGeodesicCurveOnFrom I γ univ x v :=
    isGeodesicCurveOnFrom_maximalGeodesic_univ (I := I) x v
  have hγ0 : γ 0 = x := maximalGeodesic_zero x v
  obtain ⟨r_x, hr_x_pos, hNx⟩ := exists_isNormalDomain_ball (I := I) (M := G) x
  have hγ_cont : Continuous γ := by
    rw [← continuousOn_univ]
    exact hγ_from.isGeodesicCurveOn.continuousOn
  have hγ_in_Ω : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ Ω :=
    hγ_cont.continuousAt.preimage_mem_nhds (hΩ_open.mem_nhds (hγ0 ▸ hx))
  obtain ⟨δ_x, hδ_x_pos, hδ_x_Ω⟩ := Metric.mem_nhds_iff.mp hγ_in_Ω
  set ε : ℝ := min (min δ_x r_x) 1
  have hε_pos : 0 < ε := lt_min (lt_min hδ_x_pos hr_x_pos) zero_lt_one
  have hε_lt_rx : ε ≤ r_x := (min_le_left _ _).trans (min_le_right _ _)
  have hε_sub_Ω : ∀ s ∈ Ico 0 ε, γ s ∈ Ω := by
    intro s hs
    apply hδ_x_Ω
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hγ_geo : IsGeodesicCurveOn I γ (Ico 0 ε) :=
    hγ_from.isGeodesicCurveOn.mono (uniqueDiffOn_Ico 0 ε) (subset_univ _)
  have hγ_vel : curveVelocityWithin I γ (Ico 0 ε) 0 =
      -(‖mgradient I u x‖⁻¹ • mgradient I u x) := by
    have hmf := (hγ_from.hasMFDerivAt_zero Filter.univ_mem).hasMFDerivWithinAt (s := Ico 0 ε)
    have huniq := uniqueDiffOn_Ico 0 ε 0 (left_mem_Ico.mpr hε_pos)
    have heq := curveVelocityWithin_eq_of_hasMFDerivWithinAt hmf huniq
    exact heq
  -- Sequence `t k = ε / (k + 2) → 0⁺` inside the normal ball and inside `Ω`.
  set t : ℕ → ℝ := fun k ↦ ε / ((k : ℝ) + 2)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ div_pos hε_pos (by positivity)
  have ht_lt_ε : ∀ k, t k < ε := fun k ↦
    div_lt_self hε_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have ht_tend_zero : Tendsto t atTop (𝓝 0) := by
    have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
    simpa only [div_zero] using (tendsto_const_nhds (x := ε)).div_atTop hden
  have ht_tend : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht_tend_zero, Eventually.of_forall ht_pos⟩
  have hdist_pos : ∀ k, 0 < dist (γ (t k)) x := by
    intro k
    have hmem_ball : (t k) • v ∈ Metric.ball (0 : TangentSpace I x) r_x := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, hv_norm, mul_one,
        Real.norm_of_nonneg (ht_pos k).le]
      exact (ht_lt_ε k).trans_le hε_lt_rx
    have hd := hNx.dist_riemannianExp_eq_of_mem_ball Subset.rfl hmem_ball
    rw [riemannianExp_smul x v (t k), norm_smul, hv_norm, mul_one,
      Real.norm_of_nonneg (ht_pos k).le, dist_comm] at hd
    linarith [ht_pos k]
  -- Left translations `z k = γ (t k) * x⁻¹`.
  set z : ℕ → G := fun k ↦ γ (t k) * x⁻¹
  have hz_mul_x : ∀ k, z k * x = γ (t k) := fun k ↦ inv_mul_cancel_right (γ (t k)) x
  have hz_tend : Tendsto z atTop (𝓝 1) := by
    have hγ_tend : Tendsto (fun k ↦ γ (t k)) atTop (𝓝 x) :=
      hγ0 ▸ hγ_cont.continuousAt.tendsto.comp ht_tend_zero
    simpa only [mul_inv_cancel] using hγ_tend.mul (tendsto_const_nhds (x := x⁻¹))
  -- Apply the boundary maximum principle on `U_k = Ω ∩ (z k * ·) ⁻¹' Ω` for each `k`.
  have hex_yk : ∀ k : ℕ, ∃ y ∈ frontier (Ω ∩ (z k * ·) ⁻¹' Ω),
      u x - u (γ (t k)) ≤ u y - u (z k * y) := by
    intro k
    set Ωk : Set G := (z k * ·) ⁻¹' Ω
    set Uk : Set G := Ω ∩ Ωk
    have hΩk_open : IsOpen Ωk := hΩ_open.preimage (continuous_const.mul continuous_id)
    have hUk_open : IsOpen Uk := hΩ_open.inter hΩk_open
    have hUk_bdd : Bornology.IsBounded Uk := hΩ_bdd.subset inter_subset_left
    have hx_Uk : x ∈ Uk := ⟨hx, by
      change z k * x ∈ Ω
      rw [hz_mul_x k]
      exact hε_sub_Ω (t k) ⟨(ht_pos k).le, ht_lt_ε k⟩⟩
    have hu_Uk : P.IsSolution Uk u := isLocalScalarPDE_iff.mp hloc hUk_open inter_subset_left hu_sol
    have huk_Uk : P.IsSolution Uk (fun y ↦ u (z k * y)) :=
      isLocalScalarPDE_iff.mp hloc hUk_open inter_subset_right
        (isLeftInvariantPDE_iff.mp hleft hu_sol (z k))
    have hu_cont_clos : ContinuousOn u (closure Ω) :=
      fun p hp ↦ (hu_reg p hp).continuousAt.continuousWithinAt
    have hu_cont_Uk : ContinuousOn u (closure Uk) :=
      hu_cont_clos.mono (closure_mono inter_subset_left)
    have huk_cont_Uk : ContinuousOn (fun y ↦ u (z k * y)) (closure Uk) := by
      refine hu_cont_clos.comp (continuous_const.mul continuous_id).continuousOn fun p hp ↦ ?_
      have hp_clos : p ∈ closure Ωk := closure_mono inter_subset_right hp
      exact (continuous_const.mul continuous_id).closure_preimage_subset Ω hp_clos
    obtain ⟨y, hy_fr, hle⟩ := le_exists_frontier_of_isSolution hadd hcomp hUk_open hUk_bdd
      hu_Uk huk_Uk hu_cont_Uk huk_cont_Uk hx_Uk
    exact ⟨y, hy_fr, by simpa only [hz_mul_x k] using hle⟩
  choose y hy_fr hy_ineq using hex_yk
  have hy_clos_Ω : ∀ k, y k ∈ closure Ω := fun k ↦
    closure_mono inter_subset_left (frontier_subset_closure (hy_fr k))
  obtain ⟨y₀, hy₀_clos, φ, hφ_mono, hφ_tend⟩ :=
    hΩ_bdd.isCompact_closure.isSeqCompact hy_clos_Ω
  have hy₀_fr : y₀ ∈ frontier Ω := by
    refine ⟨hy₀_clos, ?_⟩
    rw [hΩ_open.interior_eq]
    intro hy₀_in_Ω
    have hzφ_tend : Tendsto (fun m ↦ z (φ m) * y (φ m)) atTop (𝓝 y₀) := by
      simpa only [Function.comp_apply, one_mul] using
        (hz_tend.comp hφ_mono.tendsto_atTop).mul hφ_tend
    have hev1 : ∀ᶠ m in atTop, y (φ m) ∈ Ω := hφ_tend.eventually (hΩ_open.mem_nhds hy₀_in_Ω)
    have hev2 : ∀ᶠ m in atTop, z (φ m) * y (φ m) ∈ Ω :=
      hzφ_tend.eventually (hΩ_open.mem_nhds hy₀_in_Ω)
    obtain ⟨m, hm1, hm2⟩ := (hev1.and hev2).exists
    have hUk_open : IsOpen (Ω ∩ (z (φ m) * ·) ⁻¹' Ω) :=
      hΩ_open.inter (hΩ_open.preimage (continuous_const.mul continuous_id))
    have hnot_in : y (φ m) ∉ Ω ∩ (z (φ m) * ·) ⁻¹' Ω := by
      have hfr := (hy_fr (φ m)).2
      rwa [hUk_open.interior_eq] at hfr
    exact hnot_in ⟨hm1, hm2⟩
  refine ⟨y₀, hy₀_fr, ?_⟩
  -- Show `‖g₀‖ ≤ adjointNorm I (y₀⁻¹ * x) * ‖mgradient I u y₀‖ + ...` via arbitrary `δ > 0`.
  have hfor_δ : ∀ δ > 0,
      ‖g₀‖ ≤ adjointNorm I (y₀⁻¹ * x) * (‖mgradient I u y₀‖ + δ) := by
    intro δ hδ
    obtain ⟨r_y, hr_y_pos, hlip⟩ :=
      exists_abs_sub_le_norm_mgradient_add_mul_dist (hu_reg y₀ hy₀_clos) hδ
    have hzφ_tend : Tendsto (fun m ↦ z (φ m) * y (φ m)) atTop (𝓝 y₀) := by
      simpa only [Function.comp_apply, one_mul] using
        (hz_tend.comp hφ_mono.tendsto_atTop).mul hφ_tend
    have hev_y : ∀ᶠ m in atTop, y (φ m) ∈ Metric.ball y₀ r_y :=
      hφ_tend.eventually (Metric.ball_mem_nhds y₀ hr_y_pos)
    have hev_zy : ∀ᶠ m in atTop, z (φ m) * y (φ m) ∈ Metric.ball y₀ r_y :=
      hzφ_tend.eventually (Metric.ball_mem_nhds y₀ hr_y_pos)
    -- Also `u x - u (γ (t (φ m))) > 0` eventually because `(u(γ s) - u x) / s → -‖g₀‖ < 0`.
    have hderiv_neg : ∀ᶠ m in atTop, 0 ≤ u x - u (γ (t (φ m))) := by
      have hu_mdiff : MDifferentiableAt I 𝓘(ℝ) u (γ 0) := by
        rw [hγ0]
        exact (hu_reg x (subset_closure hx)).mdifferentiableAt one_ne_zero
      have hγ_mdiff : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Ico 0 ε) 0 :=
        hγ_geo.mdifferentiableOn 0 (left_mem_Ico.mpr hε_pos)
      have hu_diff : UniqueDiffWithinAt ℝ (Ico 0 ε) 0 :=
        uniqueDiffOn_Ico 0 ε 0 (left_mem_Ico.mpr hε_pos)
      have hcomp_diff : DifferentiableWithinAt ℝ (u ∘ γ) (Ico 0 ε) 0 :=
        mdifferentiableWithinAt_iff_differentiableWithinAt.mp
          (hu_mdiff.comp_mdifferentiableWithinAt 0 hγ_mdiff)
      have hval : derivWithin (u ∘ γ) (Ico 0 ε) 0 = -‖g₀‖ := by
        rw [← curveVelocityWithin_eq_derivWithin,
          curveVelocityWithin_map hu_mdiff hu_diff hγ_mdiff, hγ_vel]
        have hmf_eq : (mfderiv I 𝓘(ℝ) u (γ 0) v : ℝ) = (mfderiv I 𝓘(ℝ) u x v : ℝ) :=
          congrArg (fun p : G ↦ (mfderiv I 𝓘(ℝ) u p (v : E) : ℝ)) hγ0
        refine hmf_eq.trans ?_
        rw [← mvfderiv_apply_eq_mfderiv_apply, ← inner_mgradient, inner_neg_right,
          inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hg₀_pos.ne', one_mul]
      have hmem_Ico : Ico (0 : ℝ) ε ∈ 𝓝[>] 0 :=
        mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨ε, hε_pos, Ioo_subset_Ico_self⟩
      have hderiv_Ioi : HasDerivWithinAt (u ∘ γ) (-‖g₀‖) (Ioi 0) 0 :=
        (hval ▸ hcomp_diff.hasDerivWithinAt).mono_of_mem_nhdsWithin hmem_Ico
      have hslope0 := hasDerivWithinAt_iff_tendsto_slope.mp hderiv_Ioi
      have hIoi_diff : Ioi (0 : ℝ) \ {0} = Ioi 0 :=
        sdiff_eq_left.mpr (disjoint_singleton_right.mpr (lt_irrefl 0))
      rw [hIoi_diff] at hslope0
      have hseq_lim := hslope0.comp (ht_tend.comp hφ_mono.tendsto_atTop)
      have hev_lt := hseq_lim.eventually (gt_mem_nhds (neg_lt_zero.mpr hg₀_pos))
      filter_upwards [hev_lt] with m hm
      change (t (φ m) - 0)⁻¹ * (u (γ (t (φ m))) - u (γ 0)) < 0 at hm
      rw [sub_zero, hγ0, inv_mul_lt_iff₀ (ht_pos (φ m)), mul_zero] at hm
      linarith
    have hlhs_lim : Tendsto
        (fun m ↦ |u (γ (t (φ m))) - u x| / dist (γ (t (φ m))) x)
        atTop (𝓝 ‖g₀‖) :=
      (norm_mgradient_eq_tendsto_abs_sub_div_dist_of_contMDiffAt
        (hu_reg x (subset_closure hx)) hgrad hε_pos hγ_geo hγ0 (Or.inr hγ_vel)).comp
        (ht_tend.comp hφ_mono.tendsto_atTop)
    have hrhs_lim : Tendsto
        (fun m ↦ adjointNorm I ((y (φ m))⁻¹ * x) * (‖mgradient I u y₀‖ + δ))
        atTop (𝓝 (adjointNorm I (y₀⁻¹ * x) * (‖mgradient I u y₀‖ + δ))) :=
      ((continuous_adjointNorm.tendsto _).comp
        ((hφ_tend.inv).mul tendsto_const_nhds)).mul tendsto_const_nhds
    refine le_of_tendsto_of_tendsto hlhs_lim hrhs_lim ?_
    filter_upwards [hev_y, hev_zy, hderiv_neg] with m hmy hmzy hnonneg
    have habs_eq : |u (γ (t (φ m))) - u x| = u x - u (γ (t (φ m))) := by
      rw [abs_sub_comm, abs_of_nonneg hnonneg]
    have hstep1 : |u (γ (t (φ m))) - u x| ≤ |u (y (φ m)) - u (z (φ m) * y (φ m))| := by
      rw [habs_eq]
      exact (hy_ineq (φ m)).trans (le_abs_self _)
    have hstep2 : |u (y (φ m)) - u (z (φ m) * y (φ m))| ≤
        (‖mgradient I u y₀‖ + δ) * dist (y (φ m)) (z (φ m) * y (φ m)) := by
      rw [abs_sub_comm]
      exact hlip (y (φ m)) hmy (z (φ m) * y (φ m)) hmzy
    have hstep3 : dist (y (φ m)) (z (φ m) * y (φ m)) ≤
        adjointNorm I ((y (φ m))⁻¹ * x) * dist (γ (t (φ m))) x := by
      have hy_id : x * (x⁻¹ * y (φ m)) = y (φ m) := mul_inv_cancel_left x (y (φ m))
      have hzy_id : γ (t (φ m)) * (x⁻¹ * y (φ m)) = z (φ m) * y (φ m) := by
        simp only [z, mul_assoc]
      have hd := dist_mul_right_le_rightTransNorm hL x (γ (t (φ m))) (x⁻¹ * y (φ m))
      rw [hy_id, hzy_id, rightTransNorm_eq_adjointNorm_inv hL, mul_inv_rev, inv_inv,
        dist_comm x] at hd
      exact hd
    have hcomb : |u (γ (t (φ m))) - u x| ≤
        (adjointNorm I ((y (φ m))⁻¹ * x) * (‖mgradient I u y₀‖ + δ)) * dist (γ (t (φ m))) x := by
      calc |u (γ (t (φ m))) - u x|
          ≤ (‖mgradient I u y₀‖ + δ) * dist (y (φ m)) (z (φ m) * y (φ m)) := hstep1.trans hstep2
        _ ≤ (‖mgradient I u y₀‖ + δ) *
              (adjointNorm I ((y (φ m))⁻¹ * x) * dist (γ (t (φ m))) x) :=
            mul_le_mul_of_nonneg_left hstep3 (by positivity)
        _ = (adjointNorm I ((y (φ m))⁻¹ * x) * (‖mgradient I u y₀‖ + δ)) *
              dist (γ (t (φ m))) x := by ring
    exact (div_le_iff₀ (hdist_pos (φ m))).mpr hcomb
  -- Let `δ → 0⁺`.
  by_contra hlt
  push Not at hlt
  set gap : ℝ := ‖g₀‖ - adjointNorm I (y₀⁻¹ * x) * ‖mgradient I u y₀‖
  have hgap_pos : 0 < gap := sub_pos.mpr hlt
  set A : ℝ := adjointNorm I (y₀⁻¹ * x)
  have hA_nn : 0 ≤ A := adjointNorm_nonneg (I := I) _
  have hδ_pos : 0 < gap / (2 * (A + 1)) := by positivity
  have hbound := hfor_δ (gap / (2 * (A + 1))) hδ_pos
  have hmul_lt : A * (gap / (2 * (A + 1))) < gap := by
    have hle : A / (2 * (A + 1)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have := mul_lt_mul_of_pos_left hle hgap_pos
    linarith [show gap * (A / (2 * (A + 1))) = A * (gap / (2 * (A + 1))) by ring]
  linarith

private theorem adjointNorm_inv_mul_le_supAdjointNorm (hL : IsLeftInvariantMetric I G)
    {Ω : Set G} (hΩ_bdd : Bornology.IsBounded Ω) {y₀ x : G}
    (hy₀ : y₀ ∈ closure Ω) (hx : x ∈ Ω) :
    adjointNorm I (y₀⁻¹ * x) ≤ supAdjointNorm I (Ω⁻¹ * Ω) := by
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞ (G := G)
  have _ : CompleteSpace G :=
    TauCeti.completeSpace_of_inner_mulInvariantVectorField ((isLeftInvariantMetric_iff I).mp hL)
  have _ : ProperSpace G := properSpace_of_completeSpace (I := I)
  have hprod_bdd : Bornology.IsBounded (Ω⁻¹ * Ω) := by
    have hcpt : IsCompact ((closure Ω)⁻¹ * closure Ω) :=
      (hΩ_bdd.isCompact_closure.inv).mul hΩ_bdd.isCompact_closure
    exact hcpt.isBounded.subset (Set.mul_subset_mul (Set.inv_subset_inv.mpr subset_closure)
      subset_closure)
  have hbdd : BddAbove (adjointNorm I '' (Ω⁻¹ * Ω)) :=
    bddAbove_adjointNorm_image_of_isBounded hL hprod_bdd
  obtain ⟨w, hwΩ, hw_tend⟩ := mem_closure_iff_seq_limit.mp hy₀
  have hlim : Tendsto (fun n ↦ adjointNorm I ((w n)⁻¹ * x)) atTop
      (𝓝 (adjointNorm I (y₀⁻¹ * x))) :=
    (continuous_adjointNorm.tendsto _).comp (hw_tend.inv.mul tendsto_const_nhds)
  rw [supAdjointNorm_def]
  refine le_of_tendsto' hlim fun n ↦ le_csSup hbdd ?_
  exact ⟨(w n)⁻¹ * x, Set.mul_mem_mul (Set.inv_mem_inv.mpr (hwΩ n)) hx, rfl⟩

private theorem adjointNorm_inv_le_supAdjointNorm_union_inv (hL : IsLeftInvariantMetric I G)
    {Ω : Set G} (hΩ_bdd : Bornology.IsBounded Ω) {y₀ : G} (hy₀ : y₀ ∈ closure Ω) :
    adjointNorm I y₀⁻¹ ≤ supAdjointNorm I (Ω ∪ Ω⁻¹) := by
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞ (G := G)
  have _ : CompleteSpace G :=
    TauCeti.completeSpace_of_inner_mulInvariantVectorField ((isLeftInvariantMetric_iff I).mp hL)
  have _ : ProperSpace G := properSpace_of_completeSpace (I := I)
  have hunion_bdd : Bornology.IsBounded (Ω ∪ Ω⁻¹) :=
    (hΩ_bdd.union hΩ_bdd.isCompact_closure.inv.isBounded).subset
      (union_subset_union_right Ω (Set.inv_subset_inv.mpr subset_closure))
  have hbdd : BddAbove (adjointNorm I '' (Ω ∪ Ω⁻¹)) :=
    bddAbove_adjointNorm_image_of_isBounded hL hunion_bdd
  obtain ⟨w, hwΩ, hw_tend⟩ := mem_closure_iff_seq_limit.mp hy₀
  have hlim : Tendsto (fun n ↦ adjointNorm I (w n)⁻¹) atTop (𝓝 (adjointNorm I y₀⁻¹)) :=
    (continuous_adjointNorm.tendsto _).comp hw_tend.inv
  rw [supAdjointNorm_def]
  refine le_of_tendsto' hlim fun n ↦ le_csSup hbdd ?_
  exact ⟨(w n)⁻¹, Or.inr (Set.inv_mem_inv.mpr (hwΩ n)), rfl⟩

private theorem supNormGrad_le_mul_frontier_of_adjointNorm_le
    (hL : IsLeftInvariantMetric I G) {P : ScalarPDE G}
    (hloc : IsLocalScalarPDE P) (hleft : IsLeftInvariantPDE P)
    (hadd : IsAddConstInvariantPDE P) (hcomp : HasComparisonPrinciple P)
    {Ω : Set G} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u : G → ℝ} (hu_reg : ∀ x ∈ closure Ω, ContMDiffAt I 𝓘(ℝ) 1 u x)
    (hu_sol : P.IsSolution Ω u) {K : ℝ} (hK : 0 ≤ K)
    (hK_bound : ∀ x ∈ Ω, ∀ y₀ ∈ frontier Ω, adjointNorm I (y₀⁻¹ * x) ≤ K) :
    supNormGrad I Ω u ≤ K * supNormGrad I (frontier Ω) u := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · rw [supNormGrad_def, image_empty, Real.sSup_empty]
    exact mul_nonneg hK supNormGrad_nonneg
  have hbdd_fr : BddAbove ((fun x ↦ ‖mgradient I u x‖) '' frontier Ω) :=
    bddAbove_norm_mgradient_image_of_isBounded hL hΩ_bdd frontier_subset_closure hu_reg
  rw [supNormGrad_def]
  refine csSup_le (hΩ_ne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y₀, hy₀_fr, hpt⟩ := norm_mgradient_le_exists_frontier_of_isOpen_isBounded
    hL hloc hleft hadd hcomp hΩ_open hΩ_bdd hu_reg hu_sol hx
  have hgrad_le : ‖mgradient I u y₀‖ ≤ supNormGrad I (frontier Ω) u := by
    rw [supNormGrad_def]
    exact le_csSup hbdd_fr ⟨y₀, hy₀_fr, rfl⟩
  exact hpt.trans (mul_le_mul (hK_bound x hx y₀ hy₀_fr) hgrad_le (norm_nonneg _) hK)

/-- Interior gradient bound on any bounded open set `Ω ⊆ G` (sharp `Ω⁻¹ * Ω` form):
`sup_Ω ‖∇ u‖ ≤ sup_{g ∈ Ω⁻¹ * Ω} ‖Ad_g‖ * sup_{∂Ω} ‖∇ u‖`. Requiring only `IsOpen Ω` and
`Bornology.IsBounded Ω` (without `C¹` boundary regularity) allows direct application to geodesic
balls `B_R(1)` without cut-locus smoothness assumptions. -/
theorem supNormGrad_le_supAdjointNorm_inv_mul_of_isOpen_isBounded
    (hL : IsLeftInvariantMetric I G) {P : ScalarPDE G}
    (hloc : IsLocalScalarPDE P) (hleft : IsLeftInvariantPDE P)
    (hadd : IsAddConstInvariantPDE P) (hcomp : HasComparisonPrinciple P)
    {Ω : Set G} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u : G → ℝ} (hu_reg : ∀ x ∈ closure Ω, ContMDiffAt I 𝓘(ℝ) 1 u x)
    (hu_sol : P.IsSolution Ω u) :
    supNormGrad I Ω u ≤ supAdjointNorm I (Ω⁻¹ * Ω) * supNormGrad I (frontier Ω) u :=
  supNormGrad_le_mul_frontier_of_adjointNorm_le hL hloc hleft hadd hcomp hΩ_open hΩ_bdd
    hu_reg hu_sol supAdjointNorm_nonneg fun _ hx _ hy₀_fr ↦
      adjointNorm_inv_mul_le_supAdjointNorm hL hΩ_bdd (frontier_subset_closure hy₀_fr) hx

/-- Interior gradient estimate on a bounded `C¹` domain `Ω ⊆ G` (sharp `Ω⁻¹ * Ω` form):
`sup_Ω ‖∇ u‖ ≤ sup_{g ∈ Ω⁻¹ * Ω} ‖Ad_g‖ * sup_{∂Ω} ‖∇ u‖`. -/
theorem supNormGrad_le_supAdjointNorm_inv_mul_of_isBoundedC1Domain
    (hL : IsLeftInvariantMetric I G) {P : ScalarPDE G}
    (hloc : IsLocalScalarPDE P) (hleft : IsLeftInvariantPDE P)
    (hadd : IsAddConstInvariantPDE P) (hcomp : HasComparisonPrinciple P)
    {Ω : Set G} (hΩ : IsBoundedC1Domain I Ω)
    {u : G → ℝ} (hu_reg : ∀ x ∈ closure Ω, ContMDiffAt I 𝓘(ℝ) 1 u x)
    (hu_sol : P.IsSolution Ω u) :
    supNormGrad I Ω u ≤ supAdjointNorm I (Ω⁻¹ * Ω) * supNormGrad I (frontier Ω) u := by
  rcases (isBoundedC1Domain_iff I).mp hΩ with ⟨hΩ_c1, _, hΩ_bdd⟩
  exact supNormGrad_le_supAdjointNorm_inv_mul_of_isOpen_isBounded
    hL hloc hleft hadd hcomp ((isC1OpenSubset_iff I).mp hΩ_c1).1 hΩ_bdd hu_reg hu_sol

/-- Interior gradient bound on any bounded open set `Ω ⊆ G` (squared `Ω ∪ Ω⁻¹` form):
`sup_Ω ‖∇ u‖ ≤ (sup_{g ∈ Ω ∪ Ω⁻¹} ‖Ad_g‖)² * sup_{∂Ω} ‖∇ u‖`. -/
theorem supNormGrad_le_sq_supAdjointNorm_union_inv_of_isOpen_isBounded
    (hL : IsLeftInvariantMetric I G) {P : ScalarPDE G}
    (hloc : IsLocalScalarPDE P) (hleft : IsLeftInvariantPDE P)
    (hadd : IsAddConstInvariantPDE P) (hcomp : HasComparisonPrinciple P)
    {Ω : Set G} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u : G → ℝ} (hu_reg : ∀ x ∈ closure Ω, ContMDiffAt I 𝓘(ℝ) 1 u x)
    (hu_sol : P.IsSolution Ω u) :
    supNormGrad I Ω u ≤ supAdjointNorm I (Ω ∪ Ω⁻¹) ^ 2 * supNormGrad I (frontier Ω) u := by
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞ (G := G)
  have _ : CompleteSpace G :=
    TauCeti.completeSpace_of_inner_mulInvariantVectorField ((isLeftInvariantMetric_iff I).mp hL)
  have _ : ProperSpace G := properSpace_of_completeSpace (I := I)
  have hunion_bdd : Bornology.IsBounded (Ω ∪ Ω⁻¹) :=
    (hΩ_bdd.union hΩ_bdd.isCompact_closure.inv.isBounded).subset
      (union_subset_union_right Ω (Set.inv_subset_inv.mpr subset_closure))
  have hbdd_adj : BddAbove (adjointNorm I '' (Ω ∪ Ω⁻¹)) :=
    bddAbove_adjointNorm_image_of_isBounded hL hunion_bdd
  refine supNormGrad_le_mul_frontier_of_adjointNorm_le hL hloc hleft hadd hcomp hΩ_open hΩ_bdd
    hu_reg hu_sol (sq_nonneg _) fun x hx y₀ hy₀_fr ↦ ?_
  have hadj_y : adjointNorm I y₀⁻¹ ≤ supAdjointNorm I (Ω ∪ Ω⁻¹) :=
    adjointNorm_inv_le_supAdjointNorm_union_inv hL hΩ_bdd (frontier_subset_closure hy₀_fr)
  have hadj_x : adjointNorm I x ≤ supAdjointNorm I (Ω ∪ Ω⁻¹) := by
    rw [supAdjointNorm_def]
    exact le_csSup hbdd_adj ⟨x, Or.inl hx, rfl⟩
  rw [sq]
  exact (adjointNorm_mul_le y₀⁻¹ x).trans
    (mul_le_mul hadj_y hadj_x (adjointNorm_nonneg (I := I) _) supAdjointNorm_nonneg)

/-- Interior gradient estimate on a bounded `C¹` domain `Ω ⊆ G` (squared `Ω ∪ Ω⁻¹` form):
`sup_Ω ‖∇ u‖ ≤ (sup_{g ∈ Ω ∪ Ω⁻¹} ‖Ad_g‖)² * sup_{∂Ω} ‖∇ u‖`. -/
theorem supNormGrad_le_sq_supAdjointNorm_union_inv
    (hL : IsLeftInvariantMetric I G) {P : ScalarPDE G}
    (hloc : IsLocalScalarPDE P) (hleft : IsLeftInvariantPDE P)
    (hadd : IsAddConstInvariantPDE P) (hcomp : HasComparisonPrinciple P)
    {Ω : Set G} (hΩ : IsBoundedC1Domain I Ω)
    {u : G → ℝ} (hu_reg : ∀ x ∈ closure Ω, ContMDiffAt I 𝓘(ℝ) 1 u x)
    (hu_sol : P.IsSolution Ω u) :
    supNormGrad I Ω u ≤ supAdjointNorm I (Ω ∪ Ω⁻¹) ^ 2 * supNormGrad I (frontier Ω) u := by
  rcases (isBoundedC1Domain_iff I).mp hΩ with ⟨hΩ_c1, _, hΩ_bdd⟩
  exact supNormGrad_le_sq_supAdjointNorm_union_inv_of_isOpen_isBounded
    hL hloc hleft hadd hcomp ((isC1OpenSubset_iff I).mp hΩ_c1).1 hΩ_bdd hu_reg hu_sol

/-- Pointwise single-factor gradient estimate at the neutral element `1 ∈ Ω` on a bounded `C¹`
domain `Ω ⊆ G`: `‖∇ u(1)‖ ≤ sup_{g ∈ Ω ∪ Ω⁻¹} ‖Ad_g‖ * sup_{∂Ω} ‖∇ u‖`. -/
theorem norm_mgradient_one_le_supAdjointNorm_union_inv
    (hL : IsLeftInvariantMetric I G) {P : ScalarPDE G}
    (hloc : IsLocalScalarPDE P) (hleft : IsLeftInvariantPDE P)
    (hadd : IsAddConstInvariantPDE P) (hcomp : HasComparisonPrinciple P)
    {Ω : Set G} (hΩ : IsBoundedC1Domain I Ω) (hone : (1 : G) ∈ Ω)
    {u : G → ℝ} (hu_reg : ∀ x ∈ closure Ω, ContMDiffAt I 𝓘(ℝ) 1 u x)
    (hu_sol : P.IsSolution Ω u) :
    ‖mgradient I u (1 : G)‖ ≤ supAdjointNorm I (Ω ∪ Ω⁻¹) * supNormGrad I (frontier Ω) u := by
  rcases (isBoundedC1Domain_iff I).mp hΩ with ⟨hΩ_c1, _, hΩ_bdd⟩
  have hΩ_open : IsOpen Ω := ((isC1OpenSubset_iff I).mp hΩ_c1).1
  obtain ⟨y₀, hy₀_fr, hpt⟩ := norm_mgradient_le_exists_frontier_of_isOpen_isBounded
    hL hloc hleft hadd hcomp hΩ_open hΩ_bdd hu_reg hu_sol hone
  rw [mul_one] at hpt
  have hadj : adjointNorm I y₀⁻¹ ≤ supAdjointNorm I (Ω ∪ Ω⁻¹) :=
    adjointNorm_inv_le_supAdjointNorm_union_inv hL hΩ_bdd (frontier_subset_closure hy₀_fr)
  have hbdd_fr : BddAbove ((fun x ↦ ‖mgradient I u x‖) '' frontier Ω) :=
    bddAbove_norm_mgradient_image_of_isBounded hL hΩ_bdd frontier_subset_closure hu_reg
  have hgrad_le : ‖mgradient I u y₀‖ ≤ supNormGrad I (frontier Ω) u := by
    rw [supNormGrad_def]
    exact le_csSup hbdd_fr ⟨y₀, hy₀_fr, rfl⟩
  exact hpt.trans (mul_le_mul hadj hgrad_le (norm_nonneg _) supAdjointNorm_nonneg)

/-- If `Ad_g` preserves norms on `T₁G` for all `g ∈ G` (for instance under a bi-invariant metric),
then `u` satisfies the exact gradient maximum principle `sup_Ω ‖∇ u‖ = sup_{∂Ω} ‖∇ u‖` on any
bounded `C¹` domain `Ω ⊆ G`. -/
theorem supNormGrad_eq_frontier_of_norm_adjointMap_eq
    (hL : IsLeftInvariantMetric I G)
    (hbi : ∀ (g : G) (X : TangentSpace I (1 : G)), ‖adjointMap I g X‖ = ‖X‖)
    {P : ScalarPDE G} (hloc : IsLocalScalarPDE P) (hleft : IsLeftInvariantPDE P)
    (hadd : IsAddConstInvariantPDE P) (hcomp : HasComparisonPrinciple P)
    {Ω : Set G} (hΩ : IsBoundedC1Domain I Ω)
    {u : G → ℝ} (hu_reg : ∀ x ∈ closure Ω, ContMDiffAt I 𝓘(ℝ) 1 u x)
    (hu_sol : P.IsSolution Ω u) :
    supNormGrad I Ω u = supNormGrad I (frontier Ω) u := by
  have _ : CompleteSpace G :=
    TauCeti.completeSpace_of_inner_mulInvariantVectorField ((isLeftInvariantMetric_iff I).mp hL)
  have _ : ProperSpace G := properSpace_of_completeSpace (I := I)
  rcases (isBoundedC1Domain_iff I).mp hΩ with ⟨hΩ_c1, hΩ_conn, hΩ_bdd⟩
  have hΩ_open : IsOpen Ω := ((isC1OpenSubset_iff I).mp hΩ_c1).1
  obtain ⟨x₀, hx₀⟩ := hΩ_conn.1
  have hfr_ne : (frontier Ω).Nonempty :=
    nonempty_frontier_of_isSolution hadd hcomp hΩ_open hΩ_bdd hu_sol hx₀
  have hbdd_Ω : BddAbove ((fun x ↦ ‖mgradient I u x‖) '' Ω) :=
    bddAbove_norm_mgradient_image_of_isBounded hL hΩ_bdd subset_closure hu_reg
  apply le_antisymm
  · simpa only [one_mul] using
      supNormGrad_le_mul_frontier_of_adjointNorm_le hL hloc hleft hadd hcomp hΩ_open hΩ_bdd
        hu_reg hu_sol zero_le_one fun x _ y₀ _ ↦
          adjointNorm_le_bound (y₀⁻¹ * x) zero_le_one fun X ↦ by rw [hbi (y₀⁻¹ * x) X, one_mul]
  · rw [supNormGrad_def]
    refine csSup_le (hfr_ne.image _) ?_
    rintro _ ⟨y, hy_fr, rfl⟩
    obtain ⟨w, hwΩ, hw_tend⟩ := mem_closure_iff_seq_limit.mp hy_fr.1
    have hlim : Tendsto (fun n ↦ ‖mgradient I u (w n)‖) atTop (𝓝 ‖mgradient I u y‖) :=
      (continuousAt_norm_mgradient (hu_reg y hy_fr.1)).tendsto.comp hw_tend
    refine le_of_tendsto' hlim fun n ↦ ?_
    rw [supNormGrad_def]
    exact le_csSup hbdd_Ω ⟨w n, hwΩ n, rfl⟩

/-- Under a bi-invariant Riemannian metric on `G` (left-invariant and right-invariant),
`Ad_g` preserves norms on `T₁G` (`‖Ad_g‖ = 1` when `Nontrivial E`) and every solution satisfies
the exact gradient maximum principle `sup_Ω ‖∇ u‖ = sup_{∂Ω} ‖∇ u‖`. -/
theorem supNormGrad_eq_frontier_of_biInvariant
    (hL : IsLeftInvariantMetric I G)
    (hR : ∀ (g x : G) (u v : TangentSpace I x),
      ⟪mfderiv I I (· * g) x u, mfderiv I I (· * g) x v⟫_ℝ = ⟪u, v⟫_ℝ)
    {P : ScalarPDE G} (hloc : IsLocalScalarPDE P) (hleft : IsLeftInvariantPDE P)
    (hadd : IsAddConstInvariantPDE P) (hcomp : HasComparisonPrinciple P)
    {Ω : Set G} (hΩ : IsBoundedC1Domain I Ω)
    {u : G → ℝ} (hu_reg : ∀ x ∈ closure Ω, ContMDiffAt I 𝓘(ℝ) 1 u x)
    (hu_sol : P.IsSolution Ω u) :
    supNormGrad I Ω u = supNormGrad I (frontier Ω) u := by
  refine supNormGrad_eq_frontier_of_norm_adjointMap_eq hL (fun g X ↦ ?_)
    hloc hleft hadd hcomp hΩ hu_reg hu_sol
  have h1 : ‖adjointMap I g X‖ = ‖mfderiv I I (· * g⁻¹) (1 : G) X‖ := by
    rw [← inv_inv g, ← norm_mfderiv_mul_right_one hL g⁻¹ X, inv_inv]
  have h2 : ‖mfderiv I I (· * g⁻¹) (1 : G) X‖ = ‖X‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hR g⁻¹ 1 X X]
  exact h1.trans h2

/-! ### 6. Moser/Bernstein theorem under asymptotic gradient decay (Corollary 1) -/

omit [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)] in
/-- Inversion symmetry of distance from `1`: `dist 1 g⁻¹ = dist 1 g`. -/
theorem dist_one_inv_eq_dist_one (hL : IsLeftInvariantMetric I G) (g : G) :
    dist (1 : G) g⁻¹ = dist (1 : G) g := by
  have hiso : Isometry (TauCeti.mulLeftIsom ((isLeftInvariantMetric_iff I).mp hL) g⁻¹) :=
    IsometryClass.isometry (TauCeti.mulLeftIsom ((isLeftInvariantMetric_iff I).mp hL) g⁻¹)
  have hd := hiso.dist_eq g (1 : G)
  simp only [TauCeti.mulLeftIsom_apply, inv_mul_cancel, mul_one] at hd
  exact hd.trans (dist_comm g 1)

omit [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)] in
/-- Inversion symmetry of geodesic spheres centered at `1`: `(S_R)⁻¹ = S_R`. -/
theorem inv_sphere_one_eq (hL : IsLeftInvariantMetric I G) (R : ℝ) :
    (Metric.sphere (1 : G) R)⁻¹ = Metric.sphere (1 : G) R := by
  ext g
  simp only [Set.mem_inv, Metric.mem_sphere, dist_comm _ (1 : G), dist_one_inv_eq_dist_one hL]

omit [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)] in
/-- Inversion symmetry of geodesic balls centered at `1`: `(B_R)⁻¹ = B_R`. -/
theorem inv_ball_one_eq (hL : IsLeftInvariantMetric I G) (R : ℝ) :
    (Metric.ball (1 : G) R)⁻¹ = Metric.ball (1 : G) R := by
  ext g
  simp only [Set.mem_inv, Metric.mem_ball, dist_comm _ (1 : G), dist_one_inv_eq_dist_one hL]

/-- On a complete Riemannian Lie group, `sphere 1 R ⊆ closure (ball 1 R)` for every `R > 0`. -/
private theorem sphere_one_subset_closure_ball (hL : IsLeftInvariantMetric I G)
    {R : ℝ} (hR : 0 < R) :
    Metric.sphere (1 : G) R ⊆ closure (Metric.ball (1 : G) R) := by
  have _ : CompleteSpace G :=
    TauCeti.completeSpace_of_inner_mulInvariantVectorField ((isLeftInvariantMetric_iff I).mp hL)
  have h1_univ : expDomain I G (1 : G) = univ := expDomain_eq_univ_of_completeSpace (I := I) (1 : G)
  intro y hy
  have hy_dist : dist (1 : G) y = R := by simpa only [Metric.mem_sphere, dist_comm] using hy
  obtain ⟨v, hv_eq, hv_norm⟩ := exists_riemannianExp_eq_and_norm_eq_dist h1_univ y
  have hmin : dist (1 : G) (riemannianExp I G (1 : G) v) = ‖v‖ := by rw [hv_eq, hv_norm]
  set s : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hs_Icc : ∀ n, s n ∈ Icc (0 : ℝ) 1 := fun n ↦
    ⟨by
      have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀
        (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      linarith,
     sub_le_self 1 (by positivity)⟩
  have hs_lt_one : ∀ n, s n < 1 := fun n ↦ sub_lt_self 1 (by positivity)
  have hs_tend : Tendsto s atTop (𝓝 1) := by
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden)
  have hexp_cont : Continuous (riemannianExp I G (1 : G)) := by
    rw [← continuousOn_univ, ← h1_univ]
    exact continuousOn_riemannianExp (1 : G)
  have hsmul_tend : Tendsto (fun n ↦ s n • v) atTop (𝓝 v) := by
    simpa only [one_smul] using hs_tend.smul (tendsto_const_nhds (x := v))
  have hseq_tend : Tendsto (fun n ↦ riemannianExp I G (1 : G) (s n • v)) atTop (𝓝 y) := by
    rw [← hv_eq]
    exact hexp_cont.continuousAt.tendsto.comp hsmul_tend
  refine mem_closure_of_tendsto hseq_tend (Eventually.of_forall fun n ↦ ?_)
  rw [Metric.mem_ball, dist_comm, dist_riemannianExp_smul_eq_norm hmin (hs_Icc n),
    norm_smul, hv_norm, hy_dist, Real.norm_of_nonneg (hs_Icc n).1]
  exact mul_lt_of_lt_one_left hR (hs_lt_one n)

/-- Any Lie group with a left-invariant Riemannian metric admitting an entire solution of an
additive-constant-invariant PDE with the comparison principle is automatically noncompact. -/
theorem noncompactSpace_of_isSolution_univ
    (hL : IsLeftInvariantMetric I G) {P : ScalarPDE G}
    (hadd : IsAddConstInvariantPDE P) (hcomp : HasComparisonPrinciple P)
    {u : G → ℝ} (hu_sol : P.IsSolution univ u) :
    NoncompactSpace G := by
  have _ : CompleteSpace G :=
    TauCeti.completeSpace_of_inner_mulInvariantVectorField ((isLeftInvariantMetric_iff I).mp hL)
  have _ : ProperSpace G := properSpace_of_completeSpace (I := I)
  rw [← not_compactSpace_iff]
  intro hCpt
  obtain ⟨y, hy⟩ := nonempty_frontier_of_isSolution hadd hcomp isOpen_univ
    isCompact_univ.isBounded hu_sol (mem_univ (1 : G))
  simp [frontier_univ] at hy

/-- Moser/Bernstein constancy theorem: on a connected Lie group `G` with a left-invariant
Riemannian metric (automatically noncompact by `noncompactSpace_of_isSolution_univ`), any `C¹`
entire solution `u` of a local, left-invariant, additive-constant-invariant PDE satisfying the
comparison principle with `limsup_{R → ∞} (sup_{B_R(1)} ‖Ad_g‖ * sup_{S_R(1)} ‖∇ u‖) = 0` is
constant. -/
theorem eq_const_of_limsup_supAdjointNorm_mul_supNormGrad_eq_zero
    [ConnectedSpace G] (hL : IsLeftInvariantMetric I G)
    {P : ScalarPDE G} (hloc : IsLocalScalarPDE P) (hleft : IsLeftInvariantPDE P)
    (hadd : IsAddConstInvariantPDE P) (hcomp : HasComparisonPrinciple P)
    {u : G → ℝ} (hu_reg : ContMDiff I 𝓘(ℝ) 1 u) (hu_sol : P.IsSolution univ u)
    (hlim : Filter.limsup (fun R : ℝ ↦
      ((supAdjointNorm I (Metric.ball (1 : G) R) *
        supNormGrad I (Metric.sphere (1 : G) R) u : ℝ) : EReal)) atTop = 0) :
    ∀ x y : G, u x = u y := by
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞ (G := G)
  have _ : CompleteSpace G :=
    TauCeti.completeSpace_of_inner_mulInvariantVectorField ((isLeftInvariantMetric_iff I).mp hL)
  have _ : ProperSpace G := properSpace_of_completeSpace (I := I)
  have hgrad_zero : ∀ x₀ : G, mgradient I u x₀ = 0 := by
    intro x₀
    suffices hnorm0 : ‖mgradient I u x₀‖ = 0 from norm_eq_zero.mp hnorm0
    apply le_antisymm _ (norm_nonneg _)
    by_contra hpos
    push Not at hpos
    set C : ℝ := adjointNorm I x₀ + 1
    have hC_pos : 0 < C := by linarith [adjointNorm_nonneg (I := I) x₀]
    set ε : ℝ := ‖mgradient I u x₀‖ / (2 * C)
    have hε_pos : 0 < ε := div_pos hpos (by positivity)
    have hlt_ereal : Filter.limsup (fun R : ℝ ↦
        ((supAdjointNorm I (Metric.ball (1 : G) R) *
          supNormGrad I (Metric.sphere (1 : G) R) u : ℝ) : EReal)) atTop < (ε : EReal) := by
      rw [hlim]
      exact EReal.coe_pos.mpr hε_pos
    have hev_lim := eventually_lt_of_limsup_lt hlt_ereal
    have hev_R : ∀ᶠ R : ℝ in atTop, max (dist (1 : G) x₀) 0 + 1 < R :=
      Filter.eventually_gt_atTop _
    obtain ⟨R, hR_lim, hR_gt⟩ := (hev_lim.and hev_R).exists
    have hR_pos : 0 < R := by linarith [le_max_right (dist (1 : G) x₀) 0]
    have hx₀_ball : x₀ ∈ Metric.ball (1 : G) R := by
      rw [Metric.mem_ball, dist_comm]
      linarith [le_max_left (dist (1 : G) x₀) 0]
    have hFR_lt : supAdjointNorm I (Metric.ball (1 : G) R) *
        supNormGrad I (Metric.sphere (1 : G) R) u < ε := EReal.coe_lt_coe_iff.mp hR_lim
    have hu_ball : P.IsSolution (Metric.ball (1 : G) R) u :=
      isLocalScalarPDE_iff.mp hloc Metric.isOpen_ball (subset_univ _) hu_sol
    obtain ⟨y₀, hy₀_fr, hpt⟩ := norm_mgradient_le_exists_frontier_of_isOpen_isBounded
      hL hloc hleft hadd hcomp Metric.isOpen_ball Metric.isBounded_ball
      (fun y _ ↦ hu_reg.contMDiffAt) hu_ball hx₀_ball
    have hy₀_sph : y₀ ∈ Metric.sphere (1 : G) R := frontier_ball_subset_sphere hy₀_fr
    have hy₀_inv_sph : y₀⁻¹ ∈ Metric.sphere (1 : G) R := by
      rw [← inv_sphere_one_eq hL R]
      exact Set.inv_mem_inv.mpr hy₀_sph
    have hy₀_inv_clos : y₀⁻¹ ∈ closure (Metric.ball (1 : G) R) :=
      sphere_one_subset_closure_ball hL hR_pos hy₀_inv_sph
    have hbdd_adj : BddAbove (adjointNorm I '' Metric.ball (1 : G) R) :=
      bddAbove_adjointNorm_image_of_isBounded hL Metric.isBounded_ball
    have hadj_y₀_inv : adjointNorm I y₀⁻¹ ≤ supAdjointNorm I (Metric.ball (1 : G) R) := by
      obtain ⟨w, hwB, hw_tend⟩ := mem_closure_iff_seq_limit.mp hy₀_inv_clos
      have hlim_w : Tendsto (fun n ↦ adjointNorm I (w n)) atTop (𝓝 (adjointNorm I y₀⁻¹)) :=
        (continuous_adjointNorm.tendsto _).comp hw_tend
      refine le_of_tendsto' hlim_w fun n ↦ ?_
      rw [supAdjointNorm_def]
      exact le_csSup hbdd_adj ⟨w n, hwB n, rfl⟩
    have hbdd_sph : BddAbove ((fun y ↦ ‖mgradient I u y‖) '' Metric.sphere (1 : G) R) := by
      have hcont : Continuous (fun y ↦ ‖mgradient I u y‖) :=
        continuous_iff_continuousAt.mpr fun y ↦ continuousAt_norm_mgradient hu_reg.contMDiffAt
      exact ((isCompact_sphere (1 : G) R).image hcont).bddAbove
    have hgrad_y₀ : ‖mgradient I u y₀‖ ≤ supNormGrad I (Metric.sphere (1 : G) R) u := by
      rw [supNormGrad_def]
      exact le_csSup hbdd_sph ⟨y₀, hy₀_sph, rfl⟩
    have hbound : ‖mgradient I u x₀‖ ≤ C * (supAdjointNorm I (Metric.ball (1 : G) R) *
        supNormGrad I (Metric.sphere (1 : G) R) u) := by
      have hadj_prod : adjointNorm I (y₀⁻¹ * x₀) ≤
          supAdjointNorm I (Metric.ball (1 : G) R) * C := by
        calc adjointNorm I (y₀⁻¹ * x₀)
            ≤ adjointNorm I y₀⁻¹ * adjointNorm I x₀ := adjointNorm_mul_le y₀⁻¹ x₀
          _ ≤ supAdjointNorm I (Metric.ball (1 : G) R) * C :=
              mul_le_mul hadj_y₀_inv (by linarith) (adjointNorm_nonneg (I := I) _)
                supAdjointNorm_nonneg
      calc ‖mgradient I u x₀‖
          ≤ adjointNorm I (y₀⁻¹ * x₀) * ‖mgradient I u y₀‖ := hpt
        _ ≤ (supAdjointNorm I (Metric.ball (1 : G) R) * C) *
              supNormGrad I (Metric.sphere (1 : G) R) u :=
            mul_le_mul hadj_prod hgrad_y₀ (norm_nonneg _)
              (mul_nonneg supAdjointNorm_nonneg hC_pos.le)
        _ = C * (supAdjointNorm I (Metric.ball (1 : G) R) *
              supNormGrad I (Metric.sphere (1 : G) R) u) := by ring
    have hlt_half : C * (supAdjointNorm I (Metric.ball (1 : G) R) *
        supNormGrad I (Metric.sphere (1 : G) R) u) < ‖mgradient I u x₀‖ / 2 := by
      have := mul_lt_mul_of_pos_left hFR_lt hC_pos
      have hCε : C * ε = ‖mgradient I u x₀‖ / 2 := by
        dsimp only [ε]
        field_simp [hC_pos.ne']
      linarith
    linarith
  have hmf_zero : ∀ x : G, mfderiv I 𝓘(ℝ) u x = 0 := by
    intro x
    have hmv : mvfderiv I u x = 0 := mgradient_eq_zero_iff.mp (hgrad_zero x)
    ext v
    exact mvfderiv_apply_eq_mfderiv_apply u x v ▸ DFunLike.congr_fun hmv v
  exact (hu_reg.mdifferentiable one_ne_zero).apply_eq_of_mfderiv_eq_zero hmf_zero

/-- Existential constancy form: under the hypotheses of
`eq_const_of_limsup_supAdjointNorm_mul_supNormGrad_eq_zero`, there exists `c : ℝ` such that
`u x = c` for all `x ∈ G`. -/
theorem exists_eq_const_of_limsup_supAdjointNorm_mul_supNormGrad_eq_zero
    [ConnectedSpace G] (hL : IsLeftInvariantMetric I G)
    {P : ScalarPDE G} (hloc : IsLocalScalarPDE P) (hleft : IsLeftInvariantPDE P)
    (hadd : IsAddConstInvariantPDE P) (hcomp : HasComparisonPrinciple P)
    {u : G → ℝ} (hu_reg : ContMDiff I 𝓘(ℝ) 1 u) (hu_sol : P.IsSolution univ u)
    (hlim : Filter.limsup (fun R : ℝ ↦
      ((supAdjointNorm I (Metric.ball (1 : G) R) *
        supNormGrad I (Metric.sphere (1 : G) R) u : ℝ) : EReal)) atTop = 0) :
    ∃ c : ℝ, ∀ x : G, u x = c :=
  ⟨u 1, fun x ↦ eq_const_of_limsup_supAdjointNorm_mul_supNormGrad_eq_zero
    hL hloc hleft hadd hcomp hu_reg hu_sol hlim x 1⟩

end LieGroupEstimates

end GradientEstimates

end Papers.arxiv_2108_02844
