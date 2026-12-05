module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remie Janssen, Leonie van Steijn,
   "Connectedness of Unit Distance Subgraphs Induced by Closed Convex Sets", arXiv:2102.12815,
   https://arxiv.org/abs/2102.12815. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Intrinsic
public import Papers.arxiv_2102_12815.EnclosingBall

/-!
# Seidel's Sphere Lemma and Well-Centered Simplices

This module formalizes Seidel's minimal-enclosing-ball characterization (`\label{lem:Seidel}`) and
the relative-interior characterization of well-centered simplices in Section 2.2 of Remie Janssen
and Leonie van Steijn, "Connectedness of Unit Distance Subgraphs Induced by Closed Convex Sets"
(`arXiv:2102.12815`):

1. **Characterization of minimal enclosing balls on spheres (`lem:Seidel`)**:
   unconditional sufficiency `C ∈ convexHull ℝ X → IsMinimalEnclosingBall X C r` when
   `X ⊆ Metric.sphere C r`, exact characterization via `C ∈ convexHull ℝ (closure X)` for nonempty
   subsets of spheres in finite-dimensional real inner product spaces, specialization to closed and
   finite point sets, and an explicit planar counterexample showing necessity of closedness.
2. **Relative interiors and well-centered simplices**:
   identification `intrinsicInterior ℝ S.closedInterior = S.interior` for positive-dimensional
   simplices (`simplex_intrinsicInterior_closedInterior`), well-centered simplices
   (`IsWellCenteredSimplex`), and vertex equidistance from the minimal-enclosing-ball center
   (`IsWellCenteredSimplex.dist_points_eq`).

## Main declarations

- `Papers.«arxiv-2102.12815».isMinimalEnclosingBall_of_mem_convexHull_of_subset_sphere`
- `Papers.«arxiv-2102.12815».isMinimalEnclosingBall_iff_mem_convexHull_closure_of_subset_sphere`
- `Papers.«arxiv-2102.12815».isMinimalEnclosingBall_iff_mem_convexHull_of_isClosed_of_subset_sphere`
- `Papers.«arxiv-2102.12815».isMinimalEnclosingBall_iff_mem_convexHull_of_finite_of_subset_sphere`
- `Papers.«arxiv-2102.12815».exists_isMinimalEnclosingBall_subset_sphere_and_not_mem_convexHull`
- `Papers.«arxiv-2102.12815».simplex_intrinsicInterior_closedInterior`
- `Papers.«arxiv-2102.12815».IsWellCenteredSimplex`
- `Papers.«arxiv-2102.12815».IsWellCenteredSimplex.dist_points_eq`

## Source correspondence

- `\label{lem:Seidel}`: `isMinimalEnclosingBall_of_mem_convexHull_of_subset_sphere`,
  `isMinimalEnclosingBall_iff_mem_convexHull_closure_of_subset_sphere`,
  `isMinimalEnclosingBall_iff_mem_convexHull_of_isClosed_of_subset_sphere`,
  `isMinimalEnclosingBall_iff_mem_convexHull_of_finite_of_subset_sphere`,
  `exists_isMinimalEnclosingBall_subset_sphere_and_not_mem_convexHull`.
- Section 2.2 (Well-centered simplices): `simplex_intrinsicInterior_closedInterior`,
  `IsWellCenteredSimplex`, `IsWellCenteredSimplex.dist_points_eq`.

## Formalization notes

- In `\label{lem:Seidel}` (`arXiv:2102.12815`, Section 2.2), the sufficiency direction
  ($C \in \mathrm{Conv}(X) \implies B$ is the minimal enclosing ball of $X$) holds unconditionally
  (`isMinimalEnclosingBall_of_mem_convexHull_of_subset_sphere`), whereas the forward implication
  requires a closedness hypothesis on the nonempty subset $X \subseteq \partial B$ (every
  downstream application in the paper applies `\label{lem:Seidel}` to finite subsets of vertices or
  contact points). For general non-closed subsets $X \subseteq \partial B$, the exact condition is
  $C \in \mathrm{Conv}(\overline{X})$
  (`isMinimalEnclosingBall_iff_mem_convexHull_closure_of_subset_sphere`), witnessed by
  `exists_isMinimalEnclosingBall_subset_sphere_and_not_mem_convexHull`.
-/

@[expose] public section

namespace Papers.arxiv_2102_12815

open Metric Set
open scoped RealInnerProductSpace Topology

/-! ### Characterization of minimal enclosing balls on spheres (`lem:Seidel`) -/

/-- Unconditional sufficiency in Seidel's sphere lemma: if `X ⊆ sphere C r` and
`C ∈ convexHull ℝ X`, then `closedBall C r` is a minimal enclosing ball of `X`. -/
theorem isMinimalEnclosingBall_of_mem_convexHull_of_subset_sphere {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E} {C : E} {r : ℝ}
    (hX : X ⊆ sphere C r) (hC : C ∈ convexHull ℝ X) :
    IsMinimalEnclosingBall X C r := by
  have hX_ne : X.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at hC
  obtain ⟨x₀, hx₀⟩ := hX_ne
  have hr : 0 ≤ r := by
    rw [← mem_sphere.1 (hX hx₀)]
    exact dist_nonneg
  have henc : IsEnclosingBall X C r :=
    ⟨hr, hX.trans sphere_subset_closedBall⟩
  refine ⟨henc, fun w s hws ↦ ?_⟩
  rw [mem_convexHull_iff_exists_fintype] at hC
  obtain ⟨ι, _, coeff, z, hcoeff_nonneg, hcoeff_sum, hzX, hsum_z⟩ := hC
  have hsum_sub : ∑ i : ι, coeff i • (z i - C) = 0 := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, hsum_z, ← Finset.sum_smul, hcoeff_sum, one_smul,
      sub_self]
  have hsum_sq : ∑ i : ι, coeff i * dist w (z i) ^ 2 = dist w C ^ 2 + r ^ 2 := by
    have hterm (i : ι) :
        dist w (z i) ^ 2 = dist w C ^ 2 + r ^ 2 - 2 * ⟪w - C, z i - C⟫ := by
      have hzi_norm : ‖z i - C‖ = r := by
        rw [← dist_eq_norm]
        exact mem_sphere.1 (hX (hzX i))
      have hsplit : w - z i = (w - C) - (z i - C) := by abel
      rw [dist_eq_norm, dist_eq_norm, hsplit, @norm_sub_sq_real E, hzi_norm]
      ring
    simp_rw [hterm, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hcoeff_sum, one_mul]
    have hinner0 : ∑ i : ι, coeff i * (2 * ⟪w - C, z i - C⟫) = 0 := by
      calc ∑ i : ι, coeff i * (2 * ⟪w - C, z i - C⟫)
          = 2 * ∑ i : ι, ⟪w - C, coeff i • (z i - C)⟫ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [inner_smul_right]
              ring
        _ = 2 * ⟪w - C, ∑ i : ι, coeff i • (z i - C)⟫ := by rw [inner_sum]
        _ = 0 := by rw [hsum_sub, inner_zero_right, mul_zero]
    linarith
  have hsum_le : ∑ i : ι, coeff i * dist w (z i) ^ 2 ≤ s ^ 2 := by
    calc ∑ i : ι, coeff i * dist w (z i) ^ 2
        ≤ ∑ i : ι, coeff i * s ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hcoeff_nonneg i)
            have hle := hws.dist_le (hzX i)
            nlinarith [dist_nonneg (x := w) (y := z i)]
      _ = s ^ 2 := by rw [← Finset.sum_mul, hcoeff_sum, one_mul]
  have hr_sq_le : r ^ 2 ≤ s ^ 2 := by linarith [sq_nonneg (dist w C)]
  nlinarith [hws.nonneg]

/-- Exact topological form of Seidel's sphere lemma (`\label{lem:Seidel}`): in a finite-dimensional
real inner product space, for any nonempty subset `X ⊆ sphere C r`, `closedBall C r` is a minimal
enclosing ball of `X` if and only if `C ∈ convexHull ℝ (closure X)`. -/
theorem isMinimalEnclosingBall_iff_mem_convexHull_closure_of_subset_sphere {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E} {C : E}
    {r : ℝ} (hX_ne : X.Nonempty) (hX : X ⊆ sphere C r) :
    IsMinimalEnclosingBall X C r ↔ C ∈ convexHull ℝ (closure X) := by
  have hcl_sub : closure X ⊆ sphere C r := closure_minimal hX isClosed_sphere
  refine ⟨fun hmeb ↦ ?_, fun hC ↦ ?_⟩
  · have hbdd : Bornology.IsBounded (closure X) := isBounded_sphere.subset hcl_sub
    have hcomp : IsCompact (closure X) :=
      isCompact_of_isClosed_isBounded isClosed_closure hbdd
    have hmeb_cl : IsMinimalEnclosingBall (closure X) C r :=
      isMinimalEnclosingBall_closure_iff.2 hmeb
    obtain ⟨hc, _⟩ := (isMinimalEnclosingBall_iff_isCircumcenter hX_ne.closure hbdd).1 hmeb_cl
    have hcontact : C ∈ convexHull ℝ (circumcenterContactSet (closure X) C) :=
      (isCircumcenter_iff_mem_convexHull_circumcenterContactSet hX_ne.closure hcomp).1 hc
    exact convexHull_mono (fun _ ha ↦ (mem_circumcenterContactSet.1 ha).1) hcontact
  · exact isMinimalEnclosingBall_closure_iff.1
      (isMinimalEnclosingBall_of_mem_convexHull_of_subset_sphere hcl_sub hC)

/-- Repaired closed-set form of Seidel's sphere lemma (`\label{lem:Seidel}`): in a
finite-dimensional real inner product space, for any nonempty closed subset `X ⊆ sphere C r`,
`closedBall C r` is a minimal enclosing ball of `X` if and only if `C ∈ convexHull ℝ X`. -/
theorem isMinimalEnclosingBall_iff_mem_convexHull_of_isClosed_of_subset_sphere {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E} {C : E}
    {r : ℝ} (hX_ne : X.Nonempty) (hclosed : IsClosed X) (hX : X ⊆ sphere C r) :
    IsMinimalEnclosingBall X C r ↔ C ∈ convexHull ℝ X := by
  rw [isMinimalEnclosingBall_iff_mem_convexHull_closure_of_subset_sphere hX_ne hX,
    hclosed.closure_eq]

/-- Finite-set specialization of Seidel's sphere lemma (`\label{lem:Seidel}`): in a
finite-dimensional real inner product space, for any nonempty finite subset `X ⊆ sphere C r`,
`closedBall C r` is a minimal enclosing ball of `X` if and only if `C ∈ convexHull ℝ X`. -/
theorem isMinimalEnclosingBall_iff_mem_convexHull_of_finite_of_subset_sphere {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E} {C : E}
    {r : ℝ} (hX_ne : X.Nonempty) (hfin : X.Finite) (hX : X ⊆ sphere C r) :
    IsMinimalEnclosingBall X C r ↔ C ∈ convexHull ℝ X :=
  isMinimalEnclosingBall_iff_mem_convexHull_of_isClosed_of_subset_sphere hX_ne hfin.isClosed hX

/-- Counterexample witnessing that topological closedness cannot be omitted in the necessity
direction of `\label{lem:Seidel}`: on the unit circle in `EuclideanSpace ℝ (Fin 2)`, the open upper
semicircle together with `(-1, 0)` has `closedBall 0 1` as its minimal enclosing ball while
`0 ∉ convexHull ℝ X`. -/
theorem exists_isMinimalEnclosingBall_subset_sphere_and_not_mem_convexHull :
    ∃ X : Set (EuclideanSpace ℝ (Fin 2)),
      X.Nonempty ∧ X ⊆ sphere 0 1 ∧ IsMinimalEnclosingBall X 0 1 ∧ 0 ∉ convexHull ℝ X := by
  let pNeg := planarPoint (-1) 0
  let pPos := planarPoint 1 0
  let pUp := planarPoint 0 1
  let X : Set (EuclideanSpace ℝ (Fin 2)) := {p ∈ sphere 0 1 | 0 < p 1 ∨ p = pNeg}
  have hpNeg_sphere : pNeg ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_planarPoint]
    norm_num
  have hpNeg_mem : pNeg ∈ X := ⟨hpNeg_sphere, Or.inr rfl⟩
  have hX_ne : X.Nonempty := ⟨pNeg, hpNeg_mem⟩
  have hX_sub : X ⊆ sphere 0 1 := fun _ hp ↦ hp.1
  have hpPos_cl : pPos ∈ closure X := by
    let a : ℕ → ℝ := fun n ↦ Real.sqrt (1 - (1 / (n + 1 : ℝ)) ^ 2)
    let b : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
    let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ planarPoint (a n) (b n)
    have hu_mem : ∀ n, u n ∈ X := fun n ↦ by
      have hn_pos : 0 < b n := by dsimp [b]; positivity
      have hn_le : b n ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hsub_nonneg : 0 ≤ 1 - b n ^ 2 := by nlinarith
      refine ⟨?_, Or.inl hn_pos⟩
      rw [mem_sphere_zero_iff_norm, norm_planarPoint, Real.sq_sqrt hsub_nonneg]
      norm_num
    have hb_tendsto : Filter.Tendsto b Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have ha_tendsto : Filter.Tendsto a Filter.atTop (𝓝 1) := by
      have hsq : Filter.Tendsto (fun n : ℕ ↦ 1 - b n ^ 2) Filter.atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (hb_tendsto.pow 2)
      have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hsq
      rwa [Real.sqrt_one] at hsqrt
    have hu_eq : u = fun n ↦ a n • pPos + b n • pUp := by
      ext n i
      fin_cases i <;> simp [u, pPos, pUp]
    have hu_tendsto : Filter.Tendsto u Filter.atTop (𝓝 pPos) := by
      rw [hu_eq]
      have hlin := (ha_tendsto.smul_const pPos).add (hb_tendsto.smul_const pUp)
      simpa using hlin
    exact mem_closure_of_tendsto hu_tendsto (Filter.Eventually.of_forall hu_mem)
  have h0_cl : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ (closure X) := by
    have hmid : (1 / 2 : ℝ) • pNeg + (1 / 2 : ℝ) • pPos = 0 := by
      rw [planarPoint_smul, planarPoint_smul, planarPoint_add, ← planarPoint_zero_zero]
      norm_num
    rw [← hmid]
    exact (convex_convexHull ℝ (closure X))
      (subset_convexHull ℝ (closure X) (subset_closure hpNeg_mem))
      (subset_convexHull ℝ (closure X) hpPos_cl)
      (by norm_num) (by norm_num) (by norm_num)
  have hmeb : IsMinimalEnclosingBall X 0 1 :=
    (isMinimalEnclosingBall_iff_mem_convexHull_closure_of_subset_sphere hX_ne hX_sub).2 h0_cl
  have h0_not_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∉ convexHull ℝ X := by
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 < p 1 ∨ (p 1 = 0 ∧ p 0 < 0)}
    have hK_nonneg : ∀ p ∈ K, 0 ≤ p 1 := by
      rintro p (hp | ⟨hp, _⟩) <;> linarith
    have hK_conv : Convex ℝ K := by
      intro p hp q hq a b ha hb hab
      have hp1 := hK_nonneg p hp
      have hq1 := hK_nonneg q hq
      have hr1_eq : (a • p + b • q) 1 = a * p 1 + b * q 1 := by simp
      have hr0_eq : (a • p + b • q) 0 = a * p 0 + b * q 0 := by simp
      rcases (show 0 ≤ (a • p + b • q) 1 by nlinarith).eq_or_lt with hr1_zero | hr1_pos
      · right
        refine ⟨hr1_zero.symm, ?_⟩
        rcases ha.eq_or_lt with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1
          simp only [zero_smul, zero_add, one_smul] at hr1_zero ⊢
          rcases hq with hq_pos | ⟨_, hq0⟩
          · linarith
          · exact hq0
        · rcases hb.eq_or_lt with rfl | hb_pos
          · have ha1 : a = 1 := by linarith
            subst ha1
            simp only [zero_smul, add_zero, one_smul] at hr1_zero ⊢
            rcases hp with hp_pos | ⟨_, hp0⟩
            · linarith
            · exact hp0
          · have hp1_0 : p 1 = 0 := by nlinarith
            have hq1_0 : q 1 = 0 := by nlinarith
            have hp0 : p 0 < 0 := (hp.resolve_left (by linarith)).2
            have hq0 : q 0 < 0 := (hq.resolve_left (by linarith)).2
            rw [hr0_eq]
            nlinarith
      · exact Or.inl hr1_pos
    have hXK : X ⊆ K := by
      rintro p ⟨_, hp | rfl⟩
      · exact Or.inl hp
      · exact Or.inr ⟨rfl, by norm_num [pNeg]⟩
    intro h0
    have h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K := convexHull_min hXK hK_conv h0
    rcases h0K with h0_pos | ⟨_, h0_neg⟩
    · simp at h0_pos
    · simp at h0_neg
  exact ⟨X, hX_ne, hX_sub, hmeb, h0_not_mem⟩

/-! ### Well-centered simplices and relative interiors -/

private theorem simplex_affineSpan_closedInterior {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} (S : Affine.Simplex ℝ E k) :
    affineSpan ℝ S.closedInterior = affineSpan ℝ (range S.points) := by
  rw [← S.convexHull_eq_closedInterior, affineSpan_convexHull]

/-- For a positive-dimensional simplex `S` (`[NeZero k]`) in a real normed space, the relative
interior `intrinsicInterior ℝ S.closedInterior` coincides with `S.interior`. -/
theorem simplex_intrinsicInterior_closedInterior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} [NeZero k] (S : Affine.Simplex ℝ E k) :
    intrinsicInterior ℝ S.closedInterior = S.interior := by
  let τ : E ≃ᵃⁱ[ℝ] E := AffineIsometryEquiv.vaddConst ℝ (-S.points 0)
  let S' : Affine.Simplex ℝ E k := S.map τ.toAffineIsometry.toAffineMap τ.injective
  have hS'_closed : S'.closedInterior = τ.toAffineIsometry '' S.closedInterior := by
    simpa [S'] using S.closedInterior_map (f := τ.toAffineIsometry.toAffineMap) τ.injective
  have hS'_int : S'.interior = τ.toAffineIsometry '' S.interior := by
    simpa [S'] using S.interior_map (f := τ.toAffineIsometry.toAffineMap) τ.injective
  suffices h0 : intrinsicInterior ℝ S'.closedInterior = S'.interior by
    rw [hS'_closed, τ.toAffineIsometry.intrinsicInterior_image, hS'_int] at h0
    exact τ.injective.image_injective h0
  have hp0 : S'.points 0 = 0 := by
    change τ (S.points 0) = 0
    simp [τ]
  let V : Submodule ℝ E := Submodule.span ℝ (range S'.points)
  let ιV : V →ᵃⁱ[ℝ] E := V.subtypeₗᵢ.toAffineIsometry
  let ptsV : Fin (k + 1) → V := fun i ↦ ⟨S'.points i, Submodule.subset_span (mem_range_self i)⟩
  have hindV : AffineIndependent ℝ ptsV :=
    AffineIndependent.of_comp ιV.toAffineMap S'.independent
  let SV : Affine.Simplex ℝ V k := ⟨ptsV, hindV⟩
  have hmap_SV : SV.map ιV.toAffineMap ιV.injective = S' := by
    ext i
    rfl
  have hSV_closed : S'.closedInterior = ιV '' SV.closedInterior := by
    rw [← hmap_SV, SV.closedInterior_map (f := ιV.toAffineMap) ιV.injective]
    rfl
  have hSV_int : S'.interior = ιV '' SV.interior := by
    rw [← hmap_SV, SV.interior_map (f := ιV.toAffineMap) ιV.injective]
    rfl
  rw [hSV_closed, ιV.intrinsicInterior_image, hSV_int]
  congr 1
  have hSV0 : SV.points 0 = 0 := Subtype.ext hp0
  have hspan_top : affineSpan ℝ (range SV.points) = ⊤ := by
    ext v
    simp only [AffineSubspace.mem_top, iff_true]
    have hv : (v : E) ∈ Submodule.span ℝ (range S'.points) := v.2
    have himg : Submodule.span ℝ (range S'.points) = Submodule.map V.subtype
        (Submodule.span ℝ (range SV.points)) := by
      rw [Submodule.map_span]
      congr 1
      ext x
      simp [SV, ptsV]
    rw [himg, Submodule.mem_map] at hv
    obtain ⟨w, hw, hw_eq⟩ := hv
    have hwv : w = v := Subtype.ext hw_eq
    rw [hwv] at hw
    have h0_range : (0 : V) ∈ range SV.points := ⟨0, hSV0⟩
    have h0_mem : (0 : V) ∈ affineSpan ℝ (range SV.points) := mem_affineSpan ℝ h0_range
    have hdir : vectorSpan ℝ (range SV.points) = Submodule.span ℝ (range SV.points) := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ h0_range]
      simp
    have hv_vadd : v = (v -ᵥ (0 : V)) +ᵥ (0 : V) := (vsub_vadd v 0).symm
    rw [hv_vadd]
    refine AffineSubspace.vadd_mem_of_mem_direction ?_ h0_mem
    rw [direction_affineSpan, hdir]
    simpa using hw
  let b : AffineBasis (Fin (k + 1)) ℝ V := ⟨SV.points, SV.independent, hspan_top⟩
  have hint_eq : intrinsicInterior ℝ SV.closedInterior = _root_.interior SV.closedInterior := by
    have htop : (affineSpan ℝ SV.closedInterior : Set V) = univ := by
      rw [simplex_affineSpan_closedInterior SV, hspan_top]
      rfl
    let e : (affineSpan ℝ SV.closedInterior) ≃ₜ V :=
      (Homeomorph.setCongr htop).trans (Homeomorph.Set.univ V)
    have hcoe : ((↑) : affineSpan ℝ SV.closedInterior → V) = e := rfl
    rw [intrinsicInterior, hcoe, e.image_interior, image_preimage_eq _ e.surjective]
  have hnt : Nontrivial (Fin (k + 1)) := Fin.nontrivial_iff_two_le.2 (by have := NeZero.ne k; omega)
  have hrb : range ⇑b = range SV.points := rfl
  rw [hint_eq, ← SV.convexHull_eq_closedInterior, ← hrb, b.interior_convexHull]
  ext x
  simp only [mem_ofPred_eq]
  have hx_comb : Finset.univ.affineCombination ℝ SV.points (fun i ↦ b.coord i x) = x :=
    b.affineCombination_coord_eq_self x
  have hsum_coord : ∑ i, b.coord i x = 1 := b.sum_coord_apply_eq_one x
  conv_rhs => rw [← hx_comb, SV.affineCombination_mem_interior_iff hsum_coord]
  refine ⟨fun hpos i ↦ ⟨hpos i, ?_⟩, fun hIoo i ↦ (hIoo i).1⟩
  obtain ⟨j, hij⟩ := exists_ne i
  rw [← hsum_coord]
  exact Finset.single_lt_sum hij (Finset.mem_univ i) (Finset.mem_univ j) (hpos j)
    fun m _ _ ↦ (hpos m).le

/-- A simplex `S` in a real inner product space is well-centered if the center of its minimal
enclosing ball lies in `S.interior`. -/
def IsWellCenteredSimplex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (S : Affine.Simplex ℝ E k) : Prop :=
  ∃ c r, IsMinimalEnclosingBall S.closedInterior c r ∧ c ∈ S.interior

/-- Definitional expansion of `IsWellCenteredSimplex`. -/
theorem isWellCenteredSimplex_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (S : Affine.Simplex ℝ E k) :
    IsWellCenteredSimplex S =
      (∃ c r, IsMinimalEnclosingBall S.closedInterior c r ∧ c ∈ S.interior) :=
  rfl

@[simp, grind =]
theorem isWellCenteredSimplex_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {S : Affine.Simplex ℝ E k} :
    IsWellCenteredSimplex S ↔
      ∃ c r, IsMinimalEnclosingBall S.closedInterior c r ∧ c ∈ S.interior :=
  Iff.rfl

/-- If `(c, r)` is a minimal enclosing ball of `S.closedInterior` and `c ∈ S.interior`, then every
vertex `S.points i` lies at distance `r` from `c`. -/
theorem dist_points_eq_of_isMinimalEnclosingBall_of_mem_interior {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ} (S : Affine.Simplex ℝ E k) {c : E}
    {r : ℝ} (hmeb : IsMinimalEnclosingBall S.closedInterior c r) (hc : c ∈ S.interior)
    (i : Fin (k + 1)) :
    dist c (S.points i) = r := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp at hc
  have : NeZero k := ⟨hk0⟩
  let W : Submodule ℝ E := Submodule.span ℝ (insert c (range S.points))
  have hW_fin : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ ((finite_range S.points).insert c)
  let cW : W := ⟨c, Submodule.subset_span (mem_insert c _)⟩
  let ptsW : Fin (k + 1) → W := fun j ↦
    ⟨S.points j, Submodule.subset_span (mem_insert_of_mem c (mem_range_self j))⟩
  have hindW : AffineIndependent ℝ ptsW :=
    AffineIndependent.of_comp W.subtypeₗᵢ.toAffineIsometry.toAffineMap S.independent
  let SW : Affine.Simplex ℝ W k := ⟨ptsW, hindW⟩
  have hSW_map : SW.map W.subtypeₗᵢ.toAffineIsometry.toAffineMap W.subtype_injective = S := by
    ext j
    rfl
  have hSW_closed : W.subtype '' SW.closedInterior = S.closedInterior := by
    rw [← hSW_map, SW.closedInterior_map (f := W.subtypeₗᵢ.toAffineIsometry.toAffineMap)
      W.subtype_injective]
    rfl
  have hmebW : IsMinimalEnclosingBall SW.closedInterior cW r := by
    refine ⟨⟨hmeb.1.1, fun x hx ↦ mem_closedBall'.2 ?_⟩, fun w s hws ↦ ?_⟩
    · have hxS : (x : E) ∈ S.closedInterior := hSW_closed ▸ mem_image_of_mem _ hx
      rw [Subtype.dist_eq]
      exact hmeb.1.dist_le hxS
    · refine hmeb.2 (w : E) s ⟨hws.1, ?_⟩
      rw [← hSW_closed]
      rintro _ ⟨x, hx, rfl⟩
      refine mem_closedBall'.2 ?_
      change dist (w : E) (x : E) ≤ s
      rw [← Subtype.dist_eq]
      exact hws.dist_le hx
  have hbddW : Bornology.IsBounded SW.closedInterior := hmebW.isBounded
  obtain ⟨hcW_circ, rfl⟩ :=
    (isMinimalEnclosingBall_iff_isCircumcenter SW.nonempty_closedInterior hbddW).1 hmebW
  set r₀ := circumradius SW.closedInterior cW
  have hcW_contact : cW ∈ convexHull ℝ (circumcenterContactSet SW.closedInterior cW) :=
    (isCircumcenter_iff_mem_convexHull_circumcenterContactSet
      SW.nonempty_closedInterior SW.isCompact_closedInterior).1 hcW_circ
  have hcW_int : cW ∈ SW.interior := by
    have himg : W.subtype '' SW.interior = S.interior := by
      rw [← hSW_map, SW.interior_map (f := W.subtypeₗᵢ.toAffineIsometry.toAffineMap)
        W.subtype_injective]
      rfl
    rw [← himg] at hc
    obtain ⟨y, hy, hy_eq⟩ := hc
    have hyc : y = cW := Subtype.ext hy_eq
    exact hyc ▸ hy
  change dist cW (SW.points i) = r₀
  by_contra hne
  have hlt : dist cW (SW.points i) < r₀ :=
    lt_of_le_of_ne (hmebW.1.dist_le (SW.point_mem_closedInterior i)) hne
  have hcontact_sub :
      circumcenterContactSet SW.closedInterior cW ⊆ (SW.faceOpposite i).closedInterior := by
    intro x hx
    obtain ⟨hx_mem, hx_dist⟩ := mem_circumcenterContactSet.1 hx
    obtain ⟨u, hu1, rfl⟩ :=
      eq_affineCombination_of_mem_affineSpan_of_fintype (SW.closedInterior_subset_affineSpan hx_mem)
    have hu_Icc : ∀ j, u j ∈ Icc 0 1 := (SW.affineCombination_mem_closedInterior_iff hu1).1 hx_mem
    have hui_zero : u i = 0 := by
      by_contra hui_ne
      have hui_pos : 0 < u i := lt_of_le_of_ne (hu_Icc i).1 (Ne.symm hui_ne)
      have hsub_comb :
          cW - Finset.univ.affineCombination ℝ SW.points u =
            ∑ j, u j • (cW - SW.points j) := by
        rw [Finset.affineCombination_eq_linear_combination Finset.univ SW.points u hu1]
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hu1, one_smul]
      have hnorm_le :
          dist cW (Finset.univ.affineCombination ℝ SW.points u) ≤
            ∑ j, u j * dist cW (SW.points j) := by
        rw [dist_eq_norm, hsub_comb]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (hu_Icc j).1, ← dist_eq_norm]
      have hsum_lt : ∑ j, u j * dist cW (SW.points j) < r₀ := by
        have hsum_r : ∑ j : Fin (k + 1), u j * r₀ = r₀ := by
          rw [← Finset.sum_mul, hu1, one_mul]
        rw [← hsum_r]
        refine Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left
          (hmebW.1.dist_le (SW.point_mem_closedInterior j)) (hu_Icc j).1)
          ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt hui_pos⟩
      linarith
    rw [Affine.Simplex.faceOpposite, SW.affineCombination_mem_closedInterior_face_iff_mem_Icc _ hu1]
    refine ⟨fun j _ ↦ hu_Icc j, fun j hj ↦ ?_⟩
    have hji : j = i := by simpa using hj
    exact hji ▸ hui_zero
  have hconv_face : Convex ℝ (SW.faceOpposite i).closedInterior := by
    rw [← (SW.faceOpposite i).convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _
  have hcW_face : cW ∈ (SW.faceOpposite i).closedInterior :=
    convexHull_min hcontact_sub hconv_face hcW_contact
  exact Set.disjoint_left.1 (SW.disjoint_interior_closedInterior_faceOpposite i) hcW_int hcW_face

/-- In a well-centered simplex `S`, every vertex `S.points i` lies at distance `r` from the center
`c` of the minimal enclosing ball `(c, r)` of `S.closedInterior`. -/
theorem IsWellCenteredSimplex.dist_points_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {k : ℕ} {S : Affine.Simplex ℝ E k}
    (hS : IsWellCenteredSimplex S) {c : E} {r : ℝ}
    (hmeb : IsMinimalEnclosingBall S.closedInterior c r) (i : Fin (k + 1)) :
    dist c (S.points i) = r := by
  obtain ⟨c', r', hmeb', hc'⟩ := hS
  obtain ⟨rfl, _⟩ := hmeb.unique S.nonempty_closedInterior hmeb'
  exact dist_points_eq_of_isMinimalEnclosingBall_of_mem_interior S hmeb hc' i

end Papers.arxiv_2102_12815
