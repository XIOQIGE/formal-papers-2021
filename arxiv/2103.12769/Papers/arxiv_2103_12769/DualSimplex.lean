module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Bozóki, Gábor Domokos, Flórián
   Kovács, Krisztina Regős, "Mono-monostatic polyhedra with uniform point masses have at least 8
   vertices", arXiv:2103.12769, https://arxiv.org/abs/2103.12769, DOI:
   https://doi.org/10.1016/j.ijsolstr.2021.111276. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import PaperLib.LinearAlgebra.AffineSpace.SimplexFace
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2103_12769.Basic
public import Papers.arxiv_2103_12769.FaceShadowing

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.Jacobian

/-!
# Dawson's Tipping Condition and Dual 0-Skeletons of Simplices

Formalization of Section 6.1 (and the simplex centroid and median-ratio facts from Sections 1.2
and 6.1) of Bozóki, Domokos, Kovács, and Regős, *Mono-monostatic polyhedra with uniform point
masses have at least 8 vertices* (`arXiv:2103.12769`), on the canonical closed simplex
`s.closedSimplex` (`Affine.Simplex.closedSimplex`) of `s : Affine.Simplex ℝ E d`.

## Source correspondence

- Section 1.2 (`main.tex:140`): `simplex_volumeCentroid_eq_centroid`,
  `simplex_haarCentroid_eq_centroid`
- Simplex polytope/facet bridge & median ratio (`main.tex:785`): `isPolytope_closedSimplex`,
  `simplex_facet_isFacet`, `isFacet_closedSimplex_iff`, `simplexFacetEquiv`,
  `simplex_barycentric_mem_interior`, `simplex_centroid_mem_interior`, `simplex_median_ratio`
- Outward area-normals & (`dawson1`, `forditott_index`, `prop:tip`, `main.tex:760-798`):
  `simplexFacetUnitNormal`, `simplexFacetAreaNormal`, `faceVec_of_barycentric`,
  `norm_areaNormal_mul_norm_faceVec_centroid`, `DawsonTipping`,
  `faceShadows_centroid_iff_dawsonTipping`, `faceShadows_volumeCentroid_iff_dawsonTipping`
- Dual 0-skeletons (`def:fheavy`, `s3dual`, `prop:counter-tip`, `main.tex:808-833`):
  `IsDualZeroSkeleton`, `sum_simplexFacetAreaNormal_eq_zero`, `dualZeroSkeletonCenter`,
  `dualZeroSkeletonCenter_mem_interior`, `faceVec_dualZeroSkeletonCenter_eq_smul`,
  `isDualZeroSkeleton_dualZeroSkeletonCenter`, `eq_dualZeroSkeletonCenter_of_isDualZeroSkeleton`,
  `faceShadows_dualZeroSkeleton_iff_dawsonTipping_swap`,
  `faceShadows_of_isDualZeroSkeleton_iff_dawsonTipping_swap`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_12769

open scoped RealInnerProductSpace
open Convex MeasureTheory Set

/-! ### 1. Simplex–polytope bridge, facets, interior, median ratio, and volume centroid -/

section SimplexPolytopeBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every closed `d`-simplex `s.closedSimplex` is a convex polytope. -/
theorem isPolytope_closedSimplex {d : ℕ} (s : Affine.Simplex ℝ E d) :
    IsPolytope s.closedSimplex := by
  classical
  exact ⟨Finset.univ.image s.points, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Affine.Simplex.closedSimplex_def]⟩

private lemma finrank_vectorSpan_closedSimplex {d : ℕ} (s : Affine.Simplex ℝ E d) :
    Module.finrank ℝ (vectorSpan ℝ s.closedSimplex) = d := by
  rw [Affine.Simplex.closedSimplex_def, ← direction_affineSpan, affineSpan_convexHull,
    direction_affineSpan, s.independent.finrank_vectorSpan (Fintype.card_fin _)]

private lemma finrank_vectorSpan_convexHull_simplexImage {d : ℕ} (s : Affine.Simplex ℝ E d)
    (I : Set (Fin (d + 1))) (hIne : I.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (s.points '' I))) + 1 = I.ncard := by
  classical
  let Ifin : Finset (Fin (d + 1)) := I.toFinite.toFinset
  have hIfin : (Ifin : Set (Fin (d + 1))) = I := Set.Finite.coe_toFinset _
  have hpos : 0 < Ifin.card := (Finset.coe_nonempty.mp (hIfin ▸ hIne)).card_pos
  let f : Ifin → E := s.points ∘ Function.Embedding.subtype _
  have hrange : Set.range f = s.points '' I := by
    ext x
    simp only [Set.mem_range, Function.comp_apply, Function.Embedding.coe_subtype, Subtype.exists,
      exists_prop, Set.mem_image, ← hIfin, Finset.mem_coe, f]
  have hfin := (s.independent.comp_embedding (Function.Embedding.subtype _)).finrank_vectorSpan
    (by rw [Fintype.card_coe]; exact (Nat.sub_add_cancel hpos).symm)
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan, ← hrange]
  change Module.finrank ℝ (vectorSpan ℝ (Set.range f)) = Ifin.card - 1 at hfin
  rw [hfin, Set.ncard_eq_toFinset_card _ I.toFinite]
  change Ifin.card - 1 + 1 = Ifin.card; omega

/-- Distinct vertex indices determine distinct opposite facets of a simplex. -/
theorem faceOpposite_closedSimplex_injective {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) :
    Function.Injective (fun i : Fin (d + 1) ↦ (s.faceOpposite i).closedSimplex) := by
  intro i j hij; dsimp only at hij; by_contra hne
  have hmem : s.points i ∈ (s.faceOpposite j).closedSimplex := by
    rw [s.faceOpposite_closedSimplex, s.point_mem_faceSet_iff]; simpa using hne
  rw [← hij, s.faceOpposite_closedSimplex, s.point_mem_faceSet_iff] at hmem; simp at hmem

/-- Median ratio (`main.tex:785`): the centroid divides every median in ratio `d : 1`. -/
theorem simplex_median_ratio {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    dist (s.points i) s.centroid = (d : ℝ) * dist s.centroid (s.faceOppositeCentroid i) := by
  rw [dist_eq_norm_vsub E, dist_eq_norm_vsub E, s.point_vsub_centroid_eq_smul_vsub i,
    norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg d)]

variable [FiniteDimensional ℝ E]

private lemma affineSpan_range_simplex_eq_top {d : ℕ} (s : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) : affineSpan ℝ (Set.range s.points) = ⊤ := by
  rw [← AffineSubspace.direction_eq_top_iff_of_nonempty
    ⟨s.points 0, subset_affineSpan ℝ (Set.range s.points) (Set.mem_range_self 0)⟩]
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [direction_affineSpan, s.independent.finrank_vectorSpan (Fintype.card_fin _), hdim]

private noncomputable def simplexAffineBasis {d : ℕ} (s : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) : AffineBasis (Fin (d + 1)) ℝ E :=
  ⟨s.points, s.independent, affineSpan_range_simplex_eq_top s hdim⟩

/-- Each opposite face `(s.faceOpposite i).closedSimplex` is a facet of `s.closedSimplex`. -/
theorem simplex_facet_isFacet {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    IsFacet s.closedSimplex (s.faceOpposite i).closedSimplex := by
  rw [isFacet_iff_finrank_vectorSpan]
  refine ⟨(isFace_closedSimplex_iff s).mpr ⟨{i}ᶜ, by
      rw [Affine.Simplex.closedSimplex_def, Affine.Simplex.range_faceOpposite_points]⟩,
    (s.faceOpposite i).closedSimplex_nonempty, ?_⟩
  rw [finrank_vectorSpan_closedSimplex, finrank_vectorSpan_closedSimplex]
  exact Nat.sub_add_cancel NeZero.one_le

/-- Complete facet classification: `F` is a facet of `s.closedSimplex` iff
`F = (s.faceOpposite i).closedSimplex` for some `i : Fin (d + 1)`. -/
theorem isFacet_closedSimplex_iff {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) {F : Set E} :
    IsFacet s.closedSimplex F ↔ ∃ i : Fin (d + 1), F = (s.faceOpposite i).closedSimplex := by
  classical
  refine ⟨fun hF ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ simplex_facet_isFacet s i⟩
  obtain ⟨I, rfl⟩ := (isFace_closedSimplex_iff s).mp hF.isFace
  have hIne : I.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have := hF.nonempty; simp [hemp] at this
  have hIcard : I.ncard = d := by
    have h1 := finrank_vectorSpan_convexHull_simplexImage s I hIne
    have h2 := hF.finrank_vectorSpan; rw [finrank_vectorSpan_closedSimplex] at h2; omega
  have hcompl : (Iᶜ : Set (Fin (d + 1))).ncard = 1 := by
    have hdiff := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ I)
    rw [Set.ncard_univ, Nat.card_fin, ← Set.compl_eq_univ_sdiff, hIcard] at hdiff; omega
  obtain ⟨i, hi⟩ := Set.ncard_eq_one.mp hcompl
  refine ⟨i, ?_⟩
  rw [show I = ({i}ᶜ : Set (Fin (d + 1))) by rw [← compl_compl I, hi],
    Affine.Simplex.closedSimplex_def, Affine.Simplex.range_faceOpposite_points]

/-- Unique-index facet classification of a `d`-simplex (`d ≥ 1`). -/
theorem isFacet_closedSimplex_iff_existsUnique {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    {F : Set E} :
    IsFacet s.closedSimplex F ↔ ∃! i : Fin (d + 1), F = (s.faceOpposite i).closedSimplex := by
  rw [isFacet_closedSimplex_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi, fun j hj ↦
      faceOpposite_closedSimplex_injective s (hj.symm.trans hi)⟩,
    fun ⟨i, hi, _⟩ ↦ ⟨i, hi⟩⟩

/-- Canonical bijection between `Fin (d + 1)` and the facets of `s.closedSimplex`. -/
noncomputable def simplexFacetEquiv {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) :
    Fin (d + 1) ≃ {F : Set E // IsFacet s.closedSimplex F} :=
  Equiv.ofBijective
    (fun i ↦ ⟨(s.faceOpposite i).closedSimplex, simplex_facet_isFacet s i⟩)
    ⟨fun _ _ h ↦ faceOpposite_closedSimplex_injective s (congrArg Subtype.val h),
      fun ⟨_, hF⟩ ↦ let ⟨i, hi⟩ := (isFacet_closedSimplex_iff s).mp hF
        ⟨i, Subtype.ext hi.symm⟩⟩

@[simp] theorem simplexFacetEquiv_apply_val {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) : (simplexFacetEquiv s i).1 = (s.faceOpposite i).closedSimplex := rfl

/-- Any strictly positive convex combination of the vertices of a full-dimensional `d`-simplex lies
in `interior s.closedSimplex`. -/
theorem simplex_barycentric_mem_interior {d : ℕ} (s : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) {w : Fin (d + 1) → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) :
    (∑ i, w i • s.points i) ∈ interior s.closedSimplex := by
  let b := simplexAffineBasis s hdim
  rw [Affine.Simplex.closedSimplex_def, show Set.range s.points = Set.range b from rfl,
    b.interior_convexHull]
  intro i; change 0 < b.coord i (∑ k, w k • b k)
  rw [← Finset.univ.affineCombination_eq_linear_combination (⇑b) w hw_sum,
    b.coord_apply_combination_of_mem (Finset.mem_univ i) hw_sum]
  exact hw_pos i

/-- The vertex centroid `s.centroid` lies in `interior s.closedSimplex`. -/
theorem simplex_centroid_mem_interior {d : ℕ} (s : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) : s.centroid ∈ interior s.closedSimplex := by
  rw [Affine.Simplex.closedSimplex_def]
  exact (simplexAffineBasis s hdim).centroid_mem_interior_convexHull

private noncomputable def permSimplexMap {d : ℕ} (s : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) (σ : Equiv.Perm (Fin (d + 1))) : E →ᴬ[ℝ] E :=
  let b := simplexAffineBasis s hdim
  let f : E →ᵃ[ℝ] E :=
    { toFun := fun x ↦ ∑ i, b.coord i x • s.points (σ i)
      linear :=
        { toFun := fun v ↦ ∑ i, (b.coord i).linear v • s.points (σ i)
          map_add' := fun _ _ ↦ by simp only [map_add, add_smul, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by
            simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_add_distrib,
          ← add_smul]
        exact Finset.sum_congr rfl fun i _ ↦
          congrArg (· • s.points (σ i)) ((b.coord i).map_vadd p v) }
  ⟨f, f.continuous_of_finiteDimensional⟩

private lemma permSimplexMap_image_closedSimplex {d : ℕ} (s : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) (σ : Equiv.Perm (Fin (d + 1))) :
    permSimplexMap s hdim σ '' s.closedSimplex = s.closedSimplex := by
  let b := simplexAffineBasis s hdim
  have hpt (k : Fin (d + 1)) : permSimplexMap s hdim σ (s.points k) = s.points (σ k) := by
    change ∑ i, b.coord i (b k) • s.points (σ i) = s.points (σ k)
    rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [b.coord_apply_ne hik]) (by simp)]
    simp [b.coord_apply_eq]
  rw [Affine.Simplex.closedSimplex_def,
    show (permSimplexMap s hdim σ : E → E) '' convexHull ℝ (Set.range s.points) =
      convexHull ℝ ((permSimplexMap s hdim σ : E → E) '' Set.range s.points) from
      (permSimplexMap s hdim σ).toAffineMap.image_convexHull _]
  congr 1; ext y; simp only [mem_image, mem_range]
  exact ⟨fun ⟨_, ⟨k, rfl⟩, hy⟩ ↦ ⟨σ k, (hpt k).symm.trans hy⟩,
    fun ⟨k, hk⟩ ↦ ⟨s.points (σ.symm k), ⟨σ.symm k, rfl⟩, by rw [hpt, Equiv.apply_symm_apply, hk]⟩⟩

/-- For any additive Haar measure `μ` on `E` and full-dimensional `d`-simplex `s`, the
homogeneous (`h = d`) centroid coincides with the 0-skeleton vertex centroid `s.centroid`
(`main.tex:140, 766`). -/
theorem simplex_haarCentroid_eq_centroid [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {d : ℕ} (s : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) :
    (μ.real s.closedSimplex)⁻¹ • ∫ x in s.closedSimplex, x ∂μ = s.centroid := by
  let b := simplexAffineBasis s hdim
  set c : E := (μ.real s.closedSimplex)⁻¹ • ∫ x in s.closedSimplex, x ∂μ
  have hfin : μ s.closedSimplex ≠ ⊤ := s.isCompact_closedSimplex.measure_lt_top.ne
  have hpos : 0 < μ.real s.closedSimplex := ENNReal.toReal_pos
    (lt_of_lt_of_le (isOpen_interior.measure_pos μ
      ⟨s.centroid, simplex_centroid_mem_interior s hdim⟩) (measure_mono interior_subset)).ne' hfin
  have hint : IntegrableOn (fun x : E ↦ x) s.closedSimplex μ :=
    continuous_id.continuousOn.integrableOn_compact s.isCompact_closedSimplex
  have hfix (σ : Equiv.Perm (Fin (d + 1))) : permSimplexMap s hdim σ c = c := by
    set T := permSimplexMap s hdim σ
    have hinv : ∫ x in s.closedSimplex, T x ∂μ = ∫ x in s.closedSimplex, x ∂μ :=
      T.setIntegral_comp_of_image_eq μ hfin
        (permSimplexMap_image_closedSimplex s hdim σ) id
    have haff (x : E) : T x = T 0 + T.contLinear x := by
      have h := T.map_vadd (0 : E) x
      rw [vadd_eq_add, add_zero, vadd_eq_add, add_comm] at h; exact h
    have hlin : IntegrableOn (fun x : E ↦ T.contLinear x) s.closedSimplex μ :=
      T.contLinear.continuous.continuousOn.integrableOn_compact s.isCompact_closedSimplex
    have hcalc : ∫ x in s.closedSimplex, T x ∂μ =
        μ.real s.closedSimplex • T 0 + T.contLinear (∫ x in s.closedSimplex, x ∂μ) := by
      rw [setIntegral_congr_fun s.measurableSet_closedSimplex fun x _ ↦ haff x,
        integral_add (integrableOn_const hfin) hlin, setIntegral_const,
        T.contLinear.integral_comp_comm hint]
    have hsmul := congrArg ((μ.real s.closedSimplex)⁻¹ • ·) (hcalc.symm.trans hinv)
    rw [smul_add, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul, ← map_smul] at hsmul
    rw [haff c]; exact hsmul
  have hcoord_eq (i j : Fin (d + 1)) : b.coord i c = b.coord j c := by
    set σ := Equiv.swap i j
    have hTc : permSimplexMap s hdim σ c = ∑ m, b.coord (σ.symm m) c • b m :=
      (Equiv.sum_comp σ.symm (fun k ↦ b.coord k c • s.points (σ k))).symm.trans (by simp; rfl)
    have hsum1 : ∑ m, b.coord (σ.symm m) c = 1 :=
      (Equiv.sum_comp σ.symm (fun k ↦ b.coord k c)).trans (b.sum_coord_apply_eq_one c)
    have happly : b.coord i (permSimplexMap s hdim σ c) = b.coord j c := by
      rw [hTc, ← Finset.univ.affineCombination_eq_linear_combination (⇑b) _ hsum1,
        b.coord_apply_combination_of_mem (Finset.mem_univ i) hsum1]
      simp [σ]
    rw [← happly, hfix σ]
  have hcoord_val (i : Fin (d + 1)) : b.coord i c = ((d : ℝ) + 1)⁻¹ := by
    have h1 := b.sum_coord_apply_eq_one c
    rw [Finset.sum_congr rfl fun j _ ↦ hcoord_eq j i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  rw [(b.linear_combination_coord_eq_self c).symm]
  simp_rw [hcoord_val]; rw [← Finset.smul_sum, s.centroid_eq_smul_sum]; rfl

/-- Volume centroid equals vertex centroid for any full-dimensional `d`-simplex (`main.tex:140`,
`main.tex:766`). -/
theorem simplex_volumeCentroid_eq_centroid [MeasurableSpace E] [BorelSpace E]
    {d : ℕ} (s : Affine.Simplex ℝ E d) (hdim : Module.finrank ℝ E = d) :
    (volume.real s.closedSimplex)⁻¹ • ∫ x in s.closedSimplex, x = s.centroid :=
  simplex_haarCentroid_eq_centroid volume s hdim

end SimplexPolytopeBridge

/-! ### 2. Outward normals, area-normals, barycentric face vectors, and `forditott_index` -/

section SimplexAreaNormals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Outward unit normal `u_i` of the facet opposite vertex `s.points i`. -/
noncomputable def simplexFacetUnitNormal {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) : E := -(s.height i)⁻¹ • (s.points i - s.altitudeFoot i)

theorem simplexFacetUnitNormal_def {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) :
    simplexFacetUnitNormal s i = -(s.height i)⁻¹ • (s.points i - s.altitudeFoot i) := rfl

/-- `simplexFacetUnitNormal s i` has unit norm. -/
theorem norm_simplexFacetUnitNormal {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) : ‖simplexFacetUnitNormal s i‖ = 1 := by
  have hpos := s.height_pos i
  rw [simplexFacetUnitNormal_def, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (inv_pos.mpr hpos), show ‖s.points i - s.altitudeFoot i‖ = s.height i by
      rw [Affine.Simplex.height, dist_eq_norm], inv_mul_cancel₀ hpos.ne']

/-- Outward area-normal vector `x_i = Vol(f_i) • u_i` of the opposite facet (`main.tex:760-765`). -/
noncomputable def simplexFacetAreaNormal {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) : E := (s.faceOpposite i).volume • simplexFacetUnitNormal s i

theorem simplexFacetAreaNormal_def {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) :
    simplexFacetAreaNormal s i = (s.faceOpposite i).volume • simplexFacetUnitNormal s i := rfl

/-- The norm of `simplexFacetAreaNormal s i` is the `(d - 1)`-volume of the opposite facet. -/
theorem norm_simplexFacetAreaNormal {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) : ‖simplexFacetAreaNormal s i‖ = (s.faceOpposite i).volume := by
  rw [simplexFacetAreaNormal_def, norm_smul, Real.norm_of_nonneg (s.faceOpposite i).volume_pos.le,
    norm_simplexFacetUnitNormal, mul_one]

/-- Every outward area-normal vector of a simplex is nonzero. -/
theorem simplexFacetAreaNormal_ne_zero {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) : simplexFacetAreaNormal s i ≠ 0 := by
  rw [← norm_pos_iff, norm_simplexFacetAreaNormal]; exact (s.faceOpposite i).volume_pos

private lemma inner_point_sub_altitudeFoot_unitNormal {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i j : Fin (d + 1)) :
    ⟪s.points j - s.altitudeFoot i, simplexFacetUnitNormal s i⟫ =
      if j = i then -s.height i else 0 := by
  rw [simplexFacetUnitNormal_def, real_inner_smul_right]
  split_ifs with hji
  · subst hji
    rw [real_inner_self_eq_norm_sq, show ‖s.points j - s.altitudeFoot j‖ = s.height j by
      rw [Affine.Simplex.height, dist_eq_norm]]
    field_simp [(s.height_pos j).ne']
  · have horth :=
      s.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (i := i) (j := j) (Ne.symm hji)
    simpa [vsub_eq_sub] using congrArg (-(s.height i)⁻¹ * ·) horth

private lemma unitNormal_mem_orthogonal_faceOpposite {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    simplexFacetUnitNormal s i ∈ (vectorSpan ℝ (s.faceOpposite i).closedSimplex)ᗮ := by
  rw [Affine.Simplex.closedSimplex_def, ← direction_affineSpan, affineSpan_convexHull,
    direction_affineSpan, Affine.Simplex.range_faceOpposite_points, vectorSpan_def,
    Submodule.mem_orthogonal]
  intro w hw
  refine Submodule.span_induction (p := fun w _ ↦ ⟪w, simplexFacetUnitNormal s i⟫ = 0)
    ?_ (by simp) (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun _ _ _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hw
  rintro _ ⟨_, ⟨j, hj, rfl⟩, _, ⟨k, hk, rfl⟩, rfl⟩; dsimp only
  have hsub : s.points j -ᵥ s.points k =
      (s.points j - s.altitudeFoot i) - (s.points k - s.altitudeFoot i) := by simp [vsub_eq_sub]
  rw [hsub, inner_sub_left, inner_point_sub_altitudeFoot_unitNormal,
    inner_point_sub_altitudeFoot_unitNormal]
  simp [show j ≠ i from hj, show k ≠ i from hk]

/-- `simplexFacetUnitNormal s i` belongs to the normal cone of `s.closedSimplex` at facet `i`. -/
theorem simplexFacetUnitNormal_mem_normalCone {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) :
    simplexFacetUnitNormal s i ∈ normalCone s.closedSimplex (s.faceOpposite i).closedSimplex := by
  rw [mem_normalCone_iff_forall (by
    rw [s.faceOpposite_closedSimplex]; exact s.faceSet_subset_closedSimplex _)]
  intro x hx y hy
  have hx_inner : ⟪x, simplexFacetUnitNormal s i⟫ =
      ⟪s.altitudeFoot i, simplexFacetUnitNormal s i⟫ := by
    have hxspan : x ∈ affineSpan ℝ (Set.range (s.faceOpposite i).points) := by
      rw [← affineSpan_convexHull (s := Set.range (s.faceOpposite i).points),
        ← Affine.Simplex.closedSimplex_def]
      exact subset_affineSpan ℝ _ hx
    have hmem : x - s.altitudeFoot i ∈ vectorSpan ℝ (s.faceOpposite i).closedSimplex := by
      rw [Affine.Simplex.closedSimplex_def, ← direction_affineSpan, affineSpan_convexHull]
      simpa [vsub_eq_sub] using
        AffineSubspace.vsub_mem_direction hxspan (s.altitudeFoot_mem_affineSpan_faceOpposite i)
    have h0 := (Submodule.mem_orthogonal _ _).mp (unitNormal_mem_orthogonal_faceOpposite s i) _ hmem
    rw [inner_sub_left] at h0; linarith
  obtain ⟨w, hw0, hw1, rfl⟩ := s.mem_closedSimplex_iff.mp hy
  rw [hx_inner, ← sub_nonpos, ← inner_sub_left,
    show (∑ k, w k • s.points k) - s.altitudeFoot i = ∑ k, w k • (s.points k - s.altitudeFoot i) by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul],
    sum_inner]
  have hsum : ∑ k, ⟪w k • (s.points k - s.altitudeFoot i), simplexFacetUnitNormal s i⟫ =
      -(w i * s.height i) := by
    simp_rw [real_inner_smul_left, inner_point_sub_altitudeFoot_unitNormal]
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki]) (by simp)]; simp
  rw [hsum]; nlinarith [hw0 i, (s.height_pos i).le]

variable [FiniteDimensional ℝ E]

/-- General barycentric formula for simplex face vectors: for any `o = ∑ k, w k • s.points k`
with `∑ k, w k = 1`, `faceVec o f_i = (w i * s.height i) • u_i`. -/
theorem faceVec_of_barycentric {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    {w : Fin (d + 1) → ℝ} (hw : ∑ k, w k = 1) (i : Fin (d + 1)) :
    faceVec (∑ k, w k • s.points k) (s.faceOpposite i).closedSimplex =
      (w i * s.height i) • simplexFacetUnitNormal s i := by
  set o : E := ∑ k, w k • s.points k
  set p : E := o + (w i * s.height i) • simplexFacetUnitNormal s i
  have hp_eq : p = Finset.univ.affineCombination ℝ
      (Function.update s.points i (s.altitudeFoot i)) w := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw]
    have hsmul : (w i * s.height i) • simplexFacetUnitNormal s i =
        -(w i • (s.points i - s.altitudeFoot i)) := by
      rw [simplexFacetUnitNormal_def, smul_smul, mul_neg,
        mul_inv_cancel_right₀ (s.height_pos i).ne', neg_smul]
    have hsplit_o : o = w i • s.points i + ∑ k ∈ Finset.univ.erase i, w k • s.points k :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hsplit_u : ∑ k, w k • Function.update s.points i (s.altitudeFoot i) k =
        w i • s.altitudeFoot i + ∑ k ∈ Finset.univ.erase i, w k • s.points k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      exact congrArg (w i • s.altitudeFoot i + ·) (Finset.sum_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
    dsimp only [p]; rw [hsmul, hsplit_o, hsplit_u, smul_sub]; abel
  have hp_mem : p ∈ affineSpan ℝ (s.faceOpposite i).closedSimplex := by
    rw [Affine.Simplex.closedSimplex_def, affineSpan_convexHull, hp_eq]
    refine (affineSpan_le.mpr ?_) (affineCombination_mem_affineSpan hw _)
    rintro _ ⟨k, rfl⟩
    by_cases hki : k = i
    · subst hki; rw [Function.update_self]; exact s.altitudeFoot_mem_affineSpan_faceOpposite k
    · rw [Function.update_of_ne hki]
      exact subset_affineSpan ℝ _
        (by rw [Affine.Simplex.range_faceOpposite_points]; exact ⟨k, hki, rfl⟩)
  have horth : o - p ∈ (vectorSpan ℝ (s.faceOpposite i).closedSimplex)ᗮ := by
    rw [show o - p = -(w i * s.height i) • simplexFacetUnitNormal s i by
      dsimp only [p]; rw [neg_smul]; abel]
    exact Submodule.smul_mem _ _ (unitNormal_mem_orthogonal_faceOpposite s i)
  rw [faceVec_def, faceProj_eq_of_mem_affineSpan_of_sub_mem_orthogonal hp_mem horth]
  dsimp only [p]; rw [add_sub_cancel_left]

/-- Face vector from the simplex centroid `s.centroid` to the opposite facet `i`. -/
theorem faceVec_centroid {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    faceVec s.centroid (s.faceOpposite i).closedSimplex =
      (s.height i / ((d : ℝ) + 1)) • simplexFacetUnitNormal s i := by
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hsum : ∑ _k : Fin (d + 1), ((d : ℝ) + 1)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    exact mul_inv_cancel₀ hd1
  rw [s.centroid_eq_smul_sum, Finset.smul_sum, faceVec_of_barycentric s hsum i, inv_mul_eq_div]

/-- Length of the face vector from `s.centroid` to the opposite facet `i`. -/
theorem faceVec_centroid_norm {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    ‖faceVec s.centroid (s.faceOpposite i).closedSimplex‖ = s.height i / ((d : ℝ) + 1) := by
  rw [faceVec_centroid, norm_smul, Real.norm_of_nonneg (by positivity),
    norm_simplexFacetUnitNormal, mul_one]

/-- Equation (`forditott_index`, `main.tex:776`): `‖x_i‖ * ‖q_i‖ = d * Vol(s) / (d + 1)`. -/
theorem norm_areaNormal_mul_norm_faceVec_centroid {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) :
    ‖simplexFacetAreaNormal s i‖ * ‖faceVec s.centroid (s.faceOpposite i).closedSimplex‖ =
      (d : ℝ) * s.volume / ((d : ℝ) + 1) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [norm_simplexFacetAreaNormal, faceVec_centroid_norm, s.volume_eq i]; field_simp [hd]

end SimplexAreaNormals

/-! ### 3. Dawson's tipping condition and Proposition `prop:tip` -/

section DawsonTippingSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Dawson's tipping condition (`dawson1`, `main.tex:760`): `‖x_i‖ < ‖x_j‖ * cos θ_{ij}`. -/
def DawsonTipping (x_i x_j : E) : Prop :=
  ‖x_i‖ < ‖x_j‖ * Real.cos (InnerProductGeometry.angle x_i x_j)

theorem dawsonTipping_def (x_i x_j : E) :
    DawsonTipping x_i x_j = (‖x_i‖ < ‖x_j‖ * Real.cos (InnerProductGeometry.angle x_i x_j)) := rfl

@[simp] theorem dawsonTipping_iff {x_i x_j : E} :
    DawsonTipping x_i x_j ↔ ‖x_i‖ < ‖x_j‖ * Real.cos (InnerProductGeometry.angle x_i x_j) :=
  Iff.rfl

/-- Inner-product characterization: `DawsonTipping x_i x_j ↔ ‖x_i‖ ^ 2 < ⟪x_j, x_i⟫`. -/
theorem dawsonTipping_iff_norm_sq_lt_inner {x_i x_j : E} :
    DawsonTipping x_i x_j ↔ ‖x_i‖ ^ 2 < ⟪x_j, x_i⟫ := by
  rw [dawsonTipping_iff, InnerProductGeometry.cos_angle]
  by_cases hi : x_i = 0
  · subst hi; simp
  by_cases hj : x_j = 0
  · subst hj; have hpos := norm_pos_iff.mpr hi
    simp [hpos.not_gt, (sq_pos_of_pos hpos).not_gt]
  have hi_pos := norm_pos_iff.mpr hi; have hj_pos := norm_pos_iff.mpr hj
  have hsimp : ‖x_j‖ * (⟪x_i, x_j⟫ / (‖x_i‖ * ‖x_j‖)) = ⟪x_j, x_i⟫ / ‖x_i‖ := by
    rw [real_inner_comm]; field_simp [hi_pos.ne', hj_pos.ne']
  rw [hsimp, lt_div_iff₀ hi_pos, sq]

variable [FiniteDimensional ℝ E]

/-- **Proposition `prop:tip`** (0-skeletal simplex, `main.tex:769-798`): face shadowing at
`s.centroid` is equivalent to Dawson's tipping condition `DawsonTipping x_i x_j`. -/
theorem faceShadows_centroid_iff_dawsonTipping {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i j : Fin (d + 1)) :
    FaceShadows (faceVec s.centroid (s.faceOpposite i).closedSimplex)
        (faceVec s.centroid (s.faceOpposite j).closedSimplex) ↔
      DawsonTipping (simplexFacetAreaNormal s i) (simplexFacetAreaNormal s j) := by
  set u_i := simplexFacetUnitNormal s i; set u_j := simplexFacetUnitNormal s j
  set A_i := (s.faceOpposite i).volume; set A_j := (s.faceOpposite j).volume
  set h_i := s.height i / ((d : ℝ) + 1); set h_j := s.height j / ((d : ℝ) + 1)
  set C := (d : ℝ) * s.volume / ((d : ℝ) + 1)
  have hAi : 0 < A_i := (s.faceOpposite i).volume_pos
  have hAj : 0 < A_j := (s.faceOpposite j).volume_pos
  have hhj : 0 < h_j := by positivity
  have hC : 0 < C :=
    div_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos d)) s.volume_pos) (by positivity)
  have hprod_i : A_i * h_i = C := by
    have h := norm_areaNormal_mul_norm_faceVec_centroid s i
    rwa [norm_simplexFacetAreaNormal, faceVec_centroid_norm] at h
  have hprod_j : A_j * h_j = C := by
    have h := norm_areaNormal_mul_norm_faceVec_centroid s j
    rwa [norm_simplexFacetAreaNormal, faceVec_centroid_norm] at h
  rw [faceShadows_iff_norm_sq_lt_inner, dawsonTipping_iff_norm_sq_lt_inner,
    faceVec_centroid_norm, faceVec_centroid, faceVec_centroid,
    norm_simplexFacetAreaNormal, simplexFacetAreaNormal_def, simplexFacetAreaNormal_def]
  change h_j ^ 2 < ⟪h_i • u_i, h_j • u_j⟫ ↔ A_i ^ 2 < ⟪A_j • u_j, A_i • u_i⟫
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    show ⟪u_j, u_i⟫ = ⟪u_i, u_j⟫ from real_inner_comm u_i u_j]
  have hstep1 : h_j ^ 2 < h_i * (h_j * ⟪u_i, u_j⟫) ↔ h_j < h_i * ⟪u_i, u_j⟫ :=
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have hstep2 : A_i ^ 2 < A_j * (A_i * ⟪u_i, u_j⟫) ↔ A_i < A_j * ⟪u_i, u_j⟫ :=
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [hstep1, hstep2, show h_j = C / A_j from eq_div_of_mul_eq hAj.ne' (by linarith [hprod_j]),
    show h_i = C / A_i from eq_div_of_mul_eq hAi.ne' (by linarith [hprod_i]),
    div_mul_eq_mul_div, div_lt_div_iff₀ hAj hAi]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- **Proposition `prop:tip`** (homogeneous `h = d` simplex, `main.tex:769-798`). -/
theorem faceShadows_volumeCentroid_iff_dawsonTipping [MeasurableSpace E] [BorelSpace E]
    {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) (hdim : Module.finrank ℝ E = d)
    (i j : Fin (d + 1)) :
    FaceShadows
        (faceVec ((volume.real s.closedSimplex)⁻¹ • ∫ x in s.closedSimplex, x)
          (s.faceOpposite i).closedSimplex)
        (faceVec ((volume.real s.closedSimplex)⁻¹ • ∫ x in s.closedSimplex, x)
          (s.faceOpposite j).closedSimplex) ↔
      DawsonTipping (simplexFacetAreaNormal s i) (simplexFacetAreaNormal s j) := by
  rw [simplex_volumeCentroid_eq_centroid s hdim]
  exact faceShadows_centroid_iff_dawsonTipping s i j

end DawsonTippingSection

/-! ### 4. Dual 0-skeletons, Minkowski balance, Lemoine point, and Proposition `prop:counter-tip` -/

section DualZeroSkeleton

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_edge_simplexFacetAreaNormal {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (j k i : Fin (d + 1)) :
    ⟪s.points j - s.points k, simplexFacetAreaNormal s i⟫ =
      (if i = k then (d : ℝ) * s.volume else 0) - (if i = j then (d : ℝ) * s.volume else 0) := by
  have hsub : s.points j - s.points k =
      (s.points j - s.altitudeFoot i) - (s.points k - s.altitudeFoot i) := by abel
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hvol : (s.faceOpposite i).volume * s.height i = (d : ℝ) * s.volume := by
    rw [s.volume_eq i]; field_simp [hd]
  rw [hsub, simplexFacetAreaNormal_def, real_inner_smul_right, inner_sub_left,
    inner_point_sub_altitudeFoot_unitNormal, inner_point_sub_altitudeFoot_unitNormal]
  by_cases hji : j = i <;> by_cases hki : k = i
  · subst hji; subst hki; simp
  · subst hji; simp [hki, Ne.symm hki]; linarith
  · subst hki; simp [hji, Ne.symm hji]; linarith
  · simp [hji, hki, Ne.symm hji, Ne.symm hki]

/-- **Minkowski balance for simplices**: the outward area-normals of any `d`-simplex sum to zero. -/
theorem sum_simplexFacetAreaNormal_eq_zero {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) :
    ∑ i : Fin (d + 1), simplexFacetAreaNormal s i = 0 := by
  set S : E := ∑ i : Fin (d + 1), simplexFacetAreaNormal s i
  have hS_mem : S ∈ vectorSpan ℝ (Set.range s.points) := by
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [simplexFacetAreaNormal_def, simplexFacetUnitNormal_def]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    rw [← direction_affineSpan]
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ (Set.range s.points) (Set.mem_range_self i))
      (s.altitudeFoot_mem_affineSpan i)
  have hS_orth : S ∈ (vectorSpan ℝ (Set.range s.points))ᗮ := by
    rw [vectorSpan_def, Submodule.mem_orthogonal]
    intro w hw
    refine Submodule.span_induction (p := fun w _ ↦ ⟪w, S⟫ = 0) ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hw
    rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    simp only [S, vsub_eq_sub, inner_sum, inner_edge_simplexFacetAreaNormal,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hS_orth S hS_mem)

private lemma coeff_eq_of_sum_smul_areaNormal_eq_zero {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) {c : Fin (d + 1) → ℝ}
    (h : ∑ i : Fin (d + 1), c i • simplexFacetAreaNormal s i = 0) (j k : Fin (d + 1)) :
    c j = c k := by
  have hinner : ⟪s.points j - s.points k, ∑ i, c i • simplexFacetAreaNormal s i⟫ = 0 := by
    rw [h, inner_zero_right]
  rw [inner_sum] at hinner
  simp only [real_inner_smul_right, inner_edge_simplexFacetAreaNormal, mul_sub,
    Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hinner
  have hpos : 0 < (d : ℝ) * s.volume := mul_pos (Nat.cast_pos.mpr (NeZero.pos d)) s.volume_pos
  nlinarith

/-- Unique dual 0-skeleton center (Lemoine / symmedian point) of a `d`-simplex `s`, weighted
proportionally to `Vol(f_i)^2` (`main.tex:819-825`). -/
noncomputable def dualZeroSkeletonCenter {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) : E :=
  ∑ i : Fin (d + 1),
    (((s.faceOpposite i).volume ^ 2) / ∑ k : Fin (d + 1), (s.faceOpposite k).volume ^ 2) •
      s.points i

theorem dualZeroSkeletonCenter_def {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) :
    dualZeroSkeletonCenter s =
      ∑ i : Fin (d + 1),
        (((s.faceOpposite i).volume ^ 2) / ∑ k : Fin (d + 1), (s.faceOpposite k).volume ^ 2) •
          s.points i := rfl

private lemma sum_faceOpposite_volume_sq_pos {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) :
    0 < ∑ k : Fin (d + 1), (s.faceOpposite k).volume ^ 2 :=
  Finset.sum_pos (fun k _ ↦ sq_pos_of_pos (s.faceOpposite k).volume_pos) Finset.univ_nonempty

variable [FiniteDimensional ℝ E]

/-- Definition `def:fheavy` (`main.tex:808-811`): `P` with center of mass `o` is a **dual
0-skeleton** if the sum of its facet vectors `faceVec o F` over all facets `F` vanishes. -/
def IsDualZeroSkeleton (P : Set E) (o : E) : Prop :=
  ∑ᶠ F ∈ {G : Set E | IsFacet P G}, faceVec o F = 0

theorem isDualZeroSkeleton_def (P : Set E) (o : E) :
    IsDualZeroSkeleton P o = (∑ᶠ F ∈ {G : Set E | IsFacet P G}, faceVec o F = 0) := rfl

@[simp] theorem isDualZeroSkeleton_iff {P : Set E} {o : E} :
    IsDualZeroSkeleton P o ↔ ∑ᶠ F ∈ {G : Set E | IsFacet P G}, faceVec o F = 0 := Iff.rfl

/-- Indexed characterization of `IsDualZeroSkeleton` via a facet bijection `f`. -/
theorem isDualZeroSkeleton_iff_sum_eq_zero {P : Set E} {o : E} {F : ℕ}
    (f : Fin F ≃ {G : Set E // IsFacet P G}) :
    IsDualZeroSkeleton P o ↔ ∑ i : Fin F, faceVec o (f i).1 = 0 := by
  classical
  have hfin : {G : Set E | IsFacet P G}.Finite := Set.finite_coe_iff.mp (Finite.of_equiv (Fin F) f)
  rw [isDualZeroSkeleton_iff, finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hsum : ∑ G ∈ hfin.toFinset, faceVec o G = ∑ i : Fin F, faceVec o (f i).1 := by
    symm
    exact Finset.sum_bij (fun i _ ↦ (f i).1)
      (fun i _ ↦ hfin.mem_toFinset.mpr (f i).2)
      (fun _ _ _ _ h ↦ f.injective (Subtype.ext h))
      (fun G hG ↦ ⟨f.symm ⟨G, hfin.mem_toFinset.mp hG⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ ↦ rfl)
  rw [hsum]

/-- Coordinate balance equations (`s3dual`, `main.tex:813-815`) in any orthonormal basis `b`. -/
theorem isDualZeroSkeleton_iff_coord_sum_eq_zero {P : Set E} {o : E} {F : ℕ} {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) (f : Fin F ≃ {G : Set E // IsFacet P G}) :
    IsDualZeroSkeleton P o ↔ ∀ k : ι, ∑ i : Fin F, ⟪faceVec o (f i).1, b k⟫ = 0 := by
  rw [isDualZeroSkeleton_iff_sum_eq_zero f]
  refine ⟨fun h k ↦ by rw [← sum_inner, h, inner_zero_left], fun h ↦ ?_⟩
  rw [← b.repr.map_eq_zero_iff]; ext k
  rw [b.repr_apply_apply, PiLp.zero_apply, real_inner_comm, sum_inner]; exact h k

/-- `dualZeroSkeletonCenter s` lies in `interior s.closedSimplex` (`main.tex:820, 832`). -/
theorem dualZeroSkeletonCenter_mem_interior {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) : dualZeroSkeletonCenter s ∈ interior s.closedSimplex := by
  have hW := sum_faceOpposite_volume_sq_pos s
  refine simplex_barycentric_mem_interior s hdim
    (fun i ↦ div_pos (sq_pos_of_pos (s.faceOpposite i).volume_pos) hW) ?_
  rw [← Finset.sum_div, div_self hW.ne']

/-- Exact proportionality `faceVec o* f_i = α • x_i` (`α = d * Vol(s) / ∑_k Vol(f_k)^2 > 0`,
`main.tex:822, 832`). -/
theorem faceVec_dualZeroSkeletonCenter_eq_smul {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) :
    faceVec (dualZeroSkeletonCenter s) (s.faceOpposite i).closedSimplex =
      (((d : ℝ) * s.volume) / ∑ k : Fin (d + 1), (s.faceOpposite k).volume ^ 2) •
        simplexFacetAreaNormal s i := by
  have hW := sum_faceOpposite_volume_sq_pos s
  have hw : ∑ j : Fin (d + 1),
      ((s.faceOpposite j).volume ^ 2) / ∑ k : Fin (d + 1), (s.faceOpposite k).volume ^ 2 = 1 := by
    rw [← Finset.sum_div, div_self hW.ne']
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [dualZeroSkeletonCenter_def, faceVec_of_barycentric s hw i, simplexFacetAreaNormal_def,
    smul_smul]
  congr 1; rw [s.volume_eq i]; field_simp [hd, hW.ne']

/-- `dualZeroSkeletonCenter s` satisfies `IsDualZeroSkeleton`. -/
theorem isDualZeroSkeleton_dualZeroSkeletonCenter {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) :
    IsDualZeroSkeleton s.closedSimplex (dualZeroSkeletonCenter s) := by
  rw [isDualZeroSkeleton_iff_sum_eq_zero (simplexFacetEquiv s)]
  simp only [simplexFacetEquiv_apply_val, faceVec_dualZeroSkeletonCenter_eq_smul, ← Finset.smul_sum,
    sum_simplexFacetAreaNormal_eq_zero, smul_zero]

/-- Uniqueness of the dual 0-skeleton center of a full-dimensional `d`-simplex (`main.tex:820`). -/
theorem eq_dualZeroSkeletonCenter_of_isDualZeroSkeleton {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (hdim : Module.finrank ℝ E = d) {o : E}
    (ho : IsDualZeroSkeleton s.closedSimplex o) : o = dualZeroSkeletonCenter s := by
  let b := simplexAffineBasis s hdim
  let w : Fin (d + 1) → ℝ := fun k ↦ b.coord k o
  have hw : ∑ k, w k = 1 := b.sum_coord_apply_eq_one o
  have ho_eq : o = ∑ k, w k • s.points k := (b.linear_combination_coord_eq_self o).symm
  rw [isDualZeroSkeleton_iff_sum_eq_zero (simplexFacetEquiv s)] at ho
  simp only [simplexFacetEquiv_apply_val] at ho
  let lam : Fin (d + 1) → ℝ := fun i ↦ w i * s.height i / (s.faceOpposite i).volume
  have hsum_lam : ∑ i : Fin (d + 1), lam i • simplexFacetAreaNormal s i = 0 := by
    rw [← ho]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ho_eq, faceVec_of_barycentric s hw i, simplexFacetAreaNormal_def, smul_smul]
    congr 1; exact div_mul_cancel₀ _ (s.faceOpposite i).volume_pos.ne'
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hW := sum_faceOpposite_volume_sq_pos s
  have hw_rel (i : Fin (d + 1)) :
      w i * ((d : ℝ) * s.volume) = lam 0 * (s.faceOpposite i).volume ^ 2 := by
    have h1 : w i * s.height i = lam 0 * (s.faceOpposite i).volume :=
      (div_eq_iff (s.faceOpposite i).volume_pos.ne').mp
        (coeff_eq_of_sum_smul_areaNormal_eq_zero s hsum_lam i 0)
    have hvol : s.height i * (s.faceOpposite i).volume = (d : ℝ) * s.volume := by
      rw [s.volume_eq i]; field_simp [hd]
    calc w i * ((d : ℝ) * s.volume) = (w i * s.height i) * (s.faceOpposite i).volume := by
          rw [← hvol]; ring
      _ = lam 0 * (s.faceOpposite i).volume ^ 2 := by rw [h1]; ring
  have hsum_rel : (d : ℝ) * s.volume =
      lam 0 * ∑ k : Fin (d + 1), (s.faceOpposite k).volume ^ 2 := by
    calc (d : ℝ) * s.volume = (∑ i, w i) * ((d : ℝ) * s.volume) := by rw [hw, one_mul]
      _ = ∑ i, lam 0 * (s.faceOpposite i).volume ^ 2 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ hw_rel i
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hlam0 : lam 0 ≠ 0 := fun h0 ↦ by
    have hpos : 0 < (d : ℝ) * s.volume := mul_pos (Nat.cast_pos.mpr (NeZero.pos d)) s.volume_pos
    rw [h0, zero_mul] at hsum_rel; linarith
  rw [ho_eq, dualZeroSkeletonCenter_def]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • s.points i) ?_
  have hli := hw_rel i; rw [hsum_rel] at hli
  exact (eq_div_iff hW.ne').mpr (mul_left_cancel₀ hlam0 (by linarith))

/-- **Proposition `prop:counter-tip`** (`main.tex:827-833`): for the dual 0-skeleton center
`dualZeroSkeletonCenter s` of any `d`-simplex `s`, Dawson's tipping condition is reversed. -/
theorem faceShadows_dualZeroSkeleton_iff_dawsonTipping_swap {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i j : Fin (d + 1)) :
    FaceShadows
        (faceVec (dualZeroSkeletonCenter s) (s.faceOpposite i).closedSimplex)
        (faceVec (dualZeroSkeletonCenter s) (s.faceOpposite j).closedSimplex) ↔
      DawsonTipping (simplexFacetAreaNormal s j) (simplexFacetAreaNormal s i) := by
  set α : ℝ := ((d : ℝ) * s.volume) / ∑ k : Fin (d + 1), (s.faceOpposite k).volume ^ 2
  have hα : 0 < α := div_pos
    (mul_pos (Nat.cast_pos.mpr (NeZero.pos d)) s.volume_pos) (sum_faceOpposite_volume_sq_pos s)
  rw [faceShadows_iff_norm_sq_lt_inner, dawsonTipping_iff_norm_sq_lt_inner,
    faceVec_dualZeroSkeletonCenter_eq_smul, faceVec_dualZeroSkeletonCenter_eq_smul]
  change ‖α • simplexFacetAreaNormal s j‖ ^ 2 <
      ⟪α • simplexFacetAreaNormal s i, α • simplexFacetAreaNormal s j⟫ ↔
    ‖simplexFacetAreaNormal s j‖ ^ 2 < ⟪simplexFacetAreaNormal s i, simplexFacetAreaNormal s j⟫
  rw [norm_smul, Real.norm_of_nonneg hα.le, mul_pow, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← sq]
  exact mul_lt_mul_iff_right₀ (sq_pos_of_pos hα)

/-- **Proposition `prop:counter-tip`** stated for any dual 0-skeleton center `o` of a
full-dimensional `d`-simplex `s`. -/
theorem faceShadows_of_isDualZeroSkeleton_iff_dawsonTipping_swap {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (hdim : Module.finrank ℝ E = d) {o : E}
    (ho : IsDualZeroSkeleton s.closedSimplex o) (i j : Fin (d + 1)) :
    FaceShadows (faceVec o (s.faceOpposite i).closedSimplex)
        (faceVec o (s.faceOpposite j).closedSimplex) ↔
      DawsonTipping (simplexFacetAreaNormal s j) (simplexFacetAreaNormal s i) := by
  rw [eq_dualZeroSkeletonCenter_of_isDualZeroSkeleton s hdim ho]
  exact faceShadows_dualZeroSkeleton_iff_dawsonTipping_swap s i j

end DualZeroSkeleton

end Papers.arxiv_2103_12769
