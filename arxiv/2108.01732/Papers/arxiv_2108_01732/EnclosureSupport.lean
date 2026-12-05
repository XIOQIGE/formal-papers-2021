module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Morales-Amaya, J. Jerónimo-Castro, D.
   J. Verdusco-Hernández, "A characterization of centrally symmetric convex bodies in terms of
   visual cones", arXiv:2108.01732, https://arxiv.org/abs/2108.01732, DOI:
   https://doi.org/10.1515/advgeom-2022-0006. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01732.ChordHomothety
public import TauCeti.Analysis.Normed.Module.FilledHull

import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue

/-!
# Jordan–Brouwer Sphere Enclosure and Supporting Hyperplane Separation

Enclosure properties of the Jordan–Brouwer interior `TauCeti.filledHull L \ L` of an embedded
$(n - 1)$-sphere $L$, strict convexity of convex bodies, and existence of supporting hyperplanes
containing an exterior point, a tangent ray, or a disjoint affine line.

## Main declarations

- `isOpen_enclosure`, `isBounded_enclosure`, `frontier_enclosure_subset`, `enclosure_sphere`,
  `exists_thickening_subset_enclosure`, `exists_pos_smul_mem_of_mem_enclosure`,
  `exists_mem_segment_mem_of_mem_enclosure_of_notMem`.
- `IsStrictlyConvexBody`, `isStrictlyConvexBody_closedBall`,
  `IsStrictlyConvexBody.eq_of_mem_supportingHyperplane`,
  `inner_lt_of_mem_interior_of_supportingHyperplane`,
  `IsConvexBody.exists_supportingHyperplane_through_ray`,
  `IsConvexBody.exists_two_supportingHyperplanes_of_disjoint_affineSpan_pair`.

## Source correspondence

- `conos_simetricos.tex:98, 133, 145` (strictly convex body $K$, embedded sphere $L$, interior
  $K \subset \mathrm{int}\,L$): `IsStrictlyConvexBody`, `TauCeti.filledHull L \ L`.
- `conos_simetricos.tex:166–168, 229, 257, 267` (supporting hyperplanes through exterior points,
  contact rays, and two-plane line intersections):
  `IsConvexBody.exists_supportingHyperplane_through_ray`,
  `IsConvexBody.exists_two_supportingHyperplanes_of_disjoint_affineSpan_pair`.
-/

public section

namespace Papers.arxiv_2108_01732

open Affine AffineSubspace Convex InnerProductSpace Metric Set Topology
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Jordan–Brouwer enclosure (`TauCeti.filledHull L \ L`) API -/

section Enclosure

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Set E}

/-- The Jordan–Brouwer interior `TauCeti.filledHull L \ L` of an embedded sphere is open. -/
theorem isOpen_enclosure (hL : IsEmbeddedSphereOfDim m L) : IsOpen (TauCeti.filledHull L \ L) :=
  hL.isClosed.isOpen_filledHull_sdiff

/-- The Jordan–Brouwer interior `TauCeti.filledHull L \ L` of an embedded sphere is bounded. -/
theorem isBounded_enclosure (hL : IsEmbeddedSphereOfDim m L) :
    Bornology.IsBounded (TauCeti.filledHull L \ L) :=
  (TauCeti.isBounded_filledHull.mpr hL.isBounded).subset Set.sdiff_subset

/-- The frontier of `TauCeti.filledHull L \ L` is contained in $L$. -/
theorem frontier_enclosure_subset (hL : IsEmbeddedSphereOfDim m L) :
    frontier (TauCeti.filledHull L \ L) ⊆ L :=
  hL.isClosed.frontier_filledHull_sdiff_subset

/-- For a Euclidean sphere of positive radius, `TauCeti.filledHull L \ L` is the open ball. -/
theorem enclosure_sphere (c : EuclideanSpace ℝ (Fin m)) {R : ℝ} (hR : 0 < R) :
    TauCeti.filledHull (Metric.sphere c R) \ Metric.sphere c R = Metric.ball c R := by
  rw [TauCeti.filledHull_sphere c hR.le, Metric.closedBall_sdiff_sphere]

/-- Any compact subset $K \subseteq \mathrm{filledHull}(L) \setminus L$ admits a positive metric
thickening inside $\mathrm{filledHull}(L) \setminus L$. -/
theorem exists_thickening_subset_enclosure {K : Set E} (hK : IsCompact K)
    (hL : IsEmbeddedSphereOfDim m L) (hKL : K ⊆ TauCeti.filledHull L \ L) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.thickening δ K ⊆ TauCeti.filledHull L \ L :=
  hK.exists_thickening_subset_open (isOpen_enclosure hL) hKL

private lemma exists_param_mem_of_mem_enclosure (hL : IsEmbeddedSphereOfDim m L) {z₀ v : E}
    (hz₀ : z₀ ∈ TauCeti.filledHull L \ L) {t₁ : ℝ} (ht₁_nonneg : 0 ≤ t₁)
    (ht₁_notMem : z₀ + t₁ • v ∉ TauCeti.filledHull L \ L) :
    ∃ t : ℝ, 0 < t ∧ t ≤ t₁ ∧ z₀ + t • v ∈ L := by
  let S : Set ℝ := {t ∈ Icc 0 t₁ | z₀ + t • v ∈ TauCeti.filledHull L \ L}
  have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht₁_nonneg⟩, by simpa using hz₀⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun _ ht ↦ ht.1.2⟩
  let t : ℝ := sSup S
  have ht_nonneg : 0 ≤ t := le_csSup hS_bdd hS0
  have ht_le : t ≤ t₁ := csSup_le ⟨0, hS0⟩ fun _ hs ↦ hs.1.2
  have hcont : Continuous fun s : ℝ ↦ z₀ + s • v := by fun_prop
  have ht_mem_closure : t ∈ closure S := csSup_mem_closure ⟨0, hS0⟩ hS_bdd
  have hz_closure : z₀ + t • v ∈ closure (TauCeti.filledHull L \ L) :=
    (Continuous.closure_preimage_subset hcont (TauCeti.filledHull L \ L))
      (closure_mono (fun s (hs : s ∈ S) ↦ hs.2) ht_mem_closure)
  have hz_filled : z₀ + t • v ∈ TauCeti.filledHull L :=
    (closure_minimal Set.sdiff_subset hL.isClosed.isClosed_filledHull) hz_closure
  have hz_notOpen : z₀ + t • v ∉ TauCeti.filledHull L \ L := by
    intro hopen
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.isOpen_iff.mp (hcont.isOpen_preimage _ (isOpen_enclosure hL)) t hopen
    have ht_lt : t < t₁ := lt_of_le_of_ne ht_le fun hEq ↦ ht₁_notMem (hEq ▸ hopen)
    let s : ℝ := min (t + δ / 2) t₁
    have hs_nonneg : 0 ≤ s := le_min (by linarith) ht₁_nonneg
    have hs_le_t₁ : s ≤ t₁ := min_le_right _ _
    have hs_ge_t : t ≤ s := le_min (by linarith) ht_le
    have hs_mem : s ∈ S := by
      refine ⟨⟨hs_nonneg, hs_le_t₁⟩, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_ge_t)]
      linarith [min_le_left (t + δ / 2) t₁]
    have hs_le : s ≤ t := le_csSup hS_bdd hs_mem
    linarith [lt_min (by linarith : t < t + δ / 2) ht_lt]
  have hzL : z₀ + t • v ∈ L := by
    by_contra hnotL
    exact hz_notOpen ⟨hz_filled, hnotL⟩
  have ht_ne : t ≠ 0 := fun ht0 ↦ hz₀.2 (by simpa [ht0] using hzL)
  exact ⟨t, lt_of_le_of_ne ht_nonneg ht_ne.symm, ht_le, hzL⟩

/-- Every nonzero ray starting at $z_0 \in \mathrm{filledHull}(L) \setminus L$ meets $L$ at some
positive parameter $t > 0$. -/
theorem exists_pos_smul_mem_of_mem_enclosure (hL : IsEmbeddedSphereOfDim m L) {z₀ v : E}
    (hz₀ : z₀ ∈ TauCeti.filledHull L \ L) (hv : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ z₀ + t • v ∈ L := by
  obtain ⟨R, hR⟩ := (isBounded_enclosure hL).subset_closedBall z₀
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t₁ : ℝ := (max R 0 + 1) / ‖v‖
  have ht₁_nonneg : 0 ≤ t₁ := by positivity
  have ht₁_notMem : z₀ + t₁ • v ∉ TauCeti.filledHull L \ L := fun hmem ↦ by
    have hdist := mem_closedBall.mp (hR hmem)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₁_nonneg] at hdist
    have hmul : t₁ * ‖v‖ = max R 0 + 1 := div_mul_cancel₀ _ hv_pos.ne'
    linarith [le_max_left R 0]
  obtain ⟨t, ht, _, hzL⟩ := exists_param_mem_of_mem_enclosure hL hz₀ ht₁_nonneg ht₁_notMem
  exact ⟨t, ht, hzL⟩

/-- Any segment joining a point inside $\mathrm{filledHull}(L) \setminus L$ to a point outside
meets $L$. -/
theorem exists_mem_segment_mem_of_mem_enclosure_of_notMem (hL : IsEmbeddedSphereOfDim m L)
    {z₀ w : E} (hz₀ : z₀ ∈ TauCeti.filledHull L \ L) (hw : w ∉ TauCeti.filledHull L \ L) :
    ∃ z ∈ segment ℝ z₀ w, z ∈ L := by
  have hw' : z₀ + (1 : ℝ) • (w - z₀) ∉ TauCeti.filledHull L \ L := by simpa using hw
  obtain ⟨t, ht_pos, ht_le, hzL⟩ :=
    exists_param_mem_of_mem_enclosure hL hz₀ zero_le_one hw'
  refine ⟨z₀ + t • (w - z₀), ⟨1 - t, t, sub_nonneg.mpr ht_le, ht_pos.le, sub_add_cancel 1 t, ?_⟩,
    hzL⟩
  module

end Enclosure

/-! ### 2. Strict convexity and supporting hyperplanes -/

/-- A subset $K \subseteq E$ is a strictly convex body if it is a convex body
(`Convex.IsConvexBody`) and strictly convex (`StrictConvex ℝ K`). -/
def IsStrictlyConvexBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) : Prop :=
  IsConvexBody K ∧ StrictConvex ℝ K

theorem isStrictlyConvexBody_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) :
    IsStrictlyConvexBody K = (IsConvexBody K ∧ StrictConvex ℝ K) := by rw [IsStrictlyConvexBody]

@[simp, grind =]
theorem isStrictlyConvexBody_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} :
    IsStrictlyConvexBody K ↔ IsConvexBody K ∧ StrictConvex ℝ K := by rw [IsStrictlyConvexBody]

/-- Underlying `Convex.IsConvexBody` property of a strictly convex body. -/
theorem IsStrictlyConvexBody.isConvexBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsStrictlyConvexBody K) : IsConvexBody K :=
  (isStrictlyConvexBody_iff.mp hK).1

/-- Underlying `StrictConvex ℝ` property of a strictly convex body. -/
theorem IsStrictlyConvexBody.strictConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsStrictlyConvexBody K) : StrictConvex ℝ K :=
  (isStrictlyConvexBody_iff.mp hK).2

/-- Every closed ball of positive radius in a Euclidean space is a strictly convex body. -/
theorem isStrictlyConvexBody_closedBall {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) {r : ℝ}
    (hr : 0 < r) : IsStrictlyConvexBody (Metric.closedBall c r) :=
  isStrictlyConvexBody_iff.mpr ⟨isConvexBody_closedBall c hr, strictConvex_closedBall ℝ c r⟩

/-- An interior point of a set $K$ has strictly smaller inner product with any outward
supporting normal than the supporting hyperplane value. -/
theorem inner_lt_of_mem_interior_of_supportingHyperplane {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E} {q : E}
    {α : ℝ} (hq : q ≠ 0) (hle : ∀ z ∈ K, ⟪q, z⟫ ≤ α) {p₀ : E} (hp₀ : p₀ ∈ interior K) :
    ⟪q, p₀⟫ < α := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  let w : E := p₀ + ((ε / 2) / ‖q‖) • q
  have hw_mem : w ∈ K := interior_subset (hball (by
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hq_pos.ne']; linarith))
  have hw_le := hle w hw_mem
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hw_le
  have hstep : 0 < ((ε / 2) / ‖q‖) * ‖q‖ ^ 2 := by positivity
  linarith

/-- On a strictly convex body, every supporting hyperplane meets $K$ in a unique point. -/
theorem IsStrictlyConvexBody.eq_of_mem_supportingHyperplane {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K H : Set E} (hK : IsStrictlyConvexBody K)
    (hH : TauCeti.PDE.IsSupportingHyperplane K H) {k₁ k₂ : E} (hk₁ : k₁ ∈ K ∩ H)
    (hk₂ : k₂ ∈ K ∩ H) : k₁ = k₂ := by
  by_contra hne
  obtain ⟨q, α, hq, rfl, hle, _⟩ := (TauCeti.PDE.isSupportingHyperplane_iff K H).mp hH
  have hmid_int : midpoint ℝ k₁ k₂ ∈ interior K := by
    rw [midpoint_eq_smul_add, smul_add, invOf_eq_inv]
    exact hK.strictConvex hk₁.1 hk₂.1 hne (by norm_num) (by norm_num) (by norm_num)
  have hlt :=
    inner_lt_of_mem_interior_of_supportingHyperplane hq hle hmid_int
  have hmid_eq : ⟪q, midpoint ℝ k₁ k₂⟫ = α := by
    rw [midpoint_eq_smul_add, real_inner_smul_right, inner_add_right,
      show ⟪q, k₁⟫ = α from hk₁.2, show ⟪q, k₂⟫ = α from hk₂.2, invOf_eq_inv]
    linarith
  linarith

/-- For a convex body $K$, any point $x \notin K$ and $k \in K$ whose forward ray from $x$ through
$k$ avoids $\mathrm{interior}(K)$ lie together in a supporting hyperplane of $K$. -/
theorem IsConvexBody.exists_supportingHyperplane_through_ray {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : Set E} (hK : IsConvexBody K) {x k : E}
    (hk : k ∈ K) (hray : ∀ t : ℝ, 0 < t → x + t • (k - x) ∉ interior K) :
    ∃ H : Set E, TauCeti.PDE.IsSupportingHyperplane K H ∧ x ∈ H ∧ k ∈ H := by
  let f : ℝ →ᵃ[ℝ] E := (LinearMap.id.smulRight (k - x)).toAffineMap + AffineMap.const ℝ ℝ x
  have hf_apply : ∀ t : ℝ, f t = x + t • (k - x) := fun t ↦ by simp [f, add_comm]
  let R : Set E := f '' Ioi 0
  have hR_conv : Convex ℝ R := (convex_Ioi (0 : ℝ)).affine_image f
  have hdisj : Disjoint (interior K) R := Set.disjoint_left.mpr fun z hz_int ⟨t, ht, htz⟩ ↦
    hray t ht (by rw [← hf_apply t, htz]; exact hz_int)
  obtain ⟨φ, u, hφ_int, hφ_R⟩ :=
    geometric_hahn_banach_open hK.convex.interior isOpen_interior hR_conv hdisj
  have hcl : closure (interior K) = K :=
    (hK.convex.closure_interior_eq_closure_of_nonempty_interior hK.nonempty_interior).trans
      hK.isClosed.closure_eq
  have hφ_K : ∀ z ∈ K, φ z ≤ u := fun z hz ↦ by
    rw [← hcl] at hz
    exact isClosed_le φ.continuous continuous_const |>.closure_subset_iff.mpr
      (fun w hw ↦ (hφ_int w hw).le) hz
  have hk_R : k ∈ R := ⟨1, zero_lt_one, by simp [hf_apply]⟩
  have hφk : φ k = u := le_antisymm (hφ_K k hk) (hφ_R k hk_R)
  have hφx : φ x = u := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hhalf : u ≤ φ (x + (1 / 2 : ℝ) • (k - x)) :=
        hφ_R _ ⟨1 / 2, by norm_num, hf_apply (1 / 2)⟩
      rw [map_add, map_smul, map_sub, hφk, smul_eq_mul] at hhalf; linarith
    · have htwo : u ≤ φ (x + (2 : ℝ) • (k - x)) :=
        hφ_R _ ⟨2, by norm_num, hf_apply 2⟩
      rw [map_add, map_smul, map_sub, hφk, smul_eq_mul] at htwo; linarith
  let q : E := (InnerProductSpace.toDual ℝ E).symm φ
  have hq_inner : ∀ z : E, ⟪q, z⟫ = φ z := fun z ↦ InnerProductSpace.toDual_symm_apply
  have hq_ne : q ≠ 0 := fun hq0 ↦ by
    obtain ⟨p₀, hp₀⟩ := hK.nonempty_interior
    have h1 := hφ_int p₀ hp₀; rw [← hq_inner, hq0, inner_zero_left] at h1
    have h2 := hφx; rw [← hq_inner, hq0, inner_zero_left] at h2; linarith
  refine ⟨{z : E | ⟪q, z⟫ = u}, (TauCeti.PDE.isSupportingHyperplane_iff K _).mpr
    ⟨q, u, hq_ne, rfl, fun z hz ↦ (hq_inner z).symm ▸ hφ_K z hz,
      ⟨k, hk, (hq_inner k).trans hφk⟩⟩, (hq_inner x).trans hφx, (hq_inner k).trans hφk⟩

/-- In dimension $n \ge 3$, every affine line $\mathrm{aff}\{x, a\}$ ($x \ne a$) disjoint from a
convex body $K$ lies in two distinct supporting hyperplanes of $K$. -/
theorem IsConvexBody.exists_two_supportingHyperplanes_of_disjoint_affineSpan_pair
    {n : ℕ} (hn : 3 ≤ n) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K)
    {x a : EuclideanSpace ℝ (Fin n)} (hxa : x ≠ a)
    (hdisj : Disjoint (affineSpan ℝ ({x, a} : Set (EuclideanSpace ℝ (Fin n))) : Set _) K) :
    ∃ H₁ H₂ : Set (EuclideanSpace ℝ (Fin n)),
      TauCeti.PDE.IsSupportingHyperplane K H₁ ∧ TauCeti.PDE.IsSupportingHyperplane K H₂ ∧
      x ∈ H₁ ∧ a ∈ H₁ ∧ x ∈ H₂ ∧ a ∈ H₂ ∧ H₁ ≠ H₂ := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ ({a - x} : Set _)
  let K' : Set (EuclideanSpace ℝ (Fin n)) := Vᗮ.starProjection '' K
  have hK'_conv : Convex ℝ K' := hK.convex.linear_image Vᗮ.starProjection.toLinearMap
  have hK'_comp : IsCompact K' := hK.isCompact.image Vᗮ.starProjection.continuous
  have hx'_notMem : Vᗮ.starProjection x ∉ K' := by
    rintro ⟨k, hkK, hproj⟩
    have hker : Vᗮ.starProjection (k - x) = 0 := by rw [map_sub, hproj, sub_self]
    have horth_V : k - x ∈ Vᗮᗮ := (Submodule.mem_orthogonal Vᗮ (k - x)).mpr fun u hu ↦ by
      rw [← Submodule.starProjection_eq_self_iff.mpr hu,
        Submodule.inner_starProjection_left_eq_right, hker, inner_zero_right]
    have hsub_V : k - x ∈ V := by rwa [Submodule.orthogonal_orthogonal] at horth_V
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hsub_V
    have hk_aff : k ∈ (affineSpan ℝ ({x, a} : Set _) : Set _) := by
      rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨t, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ht, sub_add_cancel]
    exact Set.disjoint_left.mp hdisj hk_aff hkK
  obtain ⟨φ, c, hφ_K', hφ_x'⟩ :=
    geometric_hahn_banach_closed_point hK'_conv hK'_comp.isClosed hx'_notMem
  let w₀ : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ _).symm φ
  have hw₀_inner : ∀ z : EuclideanSpace ℝ (Fin n), ⟪w₀, z⟫ = φ z :=
    fun _ ↦ InnerProductSpace.toDual_symm_apply
  let u₀ : Vᗮ := ⟨Vᗮ.starProjection w₀, Submodule.starProjection_apply_mem Vᗮ w₀⟩
  have hu₀_inner : ∀ z : EuclideanSpace ℝ (Fin n),
      ⟪(u₀ : EuclideanSpace ℝ (Fin n)), z⟫ = φ (Vᗮ.starProjection z) := fun z ↦ by
    change ⟪Vᗮ.starProjection w₀, z⟫ = φ (Vᗮ.starProjection z)
    rw [Submodule.inner_starProjection_left_eq_right, hw₀_inner]
  let δ : ℝ := (φ (Vᗮ.starProjection x) - c) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hu₀_K : ∀ z ∈ K, ⟪(u₀ : EuclideanSpace ℝ (Fin n)), z - x⟫ ≤ -δ := fun z hz ↦ by
    have h1 : φ (Vᗮ.starProjection z) < c := hφ_K' _ ⟨z, hz, rfl⟩
    rw [inner_sub_right, hu₀_inner z, hu₀_inner x]
    dsimp [δ] at hδ ⊢; linarith
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    obtain ⟨k₀, hk₀⟩ := hK.nonempty
    have h1 := hu₀_K k₀ hk₀; rw [h0, Submodule.coe_zero, inner_zero_left] at h1; linarith
  have hV_rank : Module.finrank ℝ V ≤ 1 := finrank_span_singleton (sub_ne_zero.mpr hxa.symm) |>.le
  have hV_orth_rank : 2 ≤ Module.finrank ℝ Vᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal V
    rw [finrank_euclideanSpace_fin] at hsum; omega
  have hu₀_span_rank : Module.finrank ℝ (Submodule.span ℝ ({u₀} : Set Vᗮ)) ≤ 1 :=
    finrank_span_singleton hu₀_ne |>.le
  have he_nontriv : Nontrivial (Submodule.span ℝ ({u₀} : Set Vᗮ))ᗮ := by
    refine (@Module.finrank_pos_iff ℝ _ _ _ _ _).mp ?_
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({u₀} : Set Vᗮ))
    omega
  obtain ⟨e, he_ne⟩ := exists_ne (0 : (Submodule.span ℝ ({u₀} : Set Vᗮ))ᗮ)
  have hdir_support : ∀ d : (Submodule.span ℝ ({u₀} : Set Vᗮ))ᗮ, d ≠ 0 →
      ∃ t : ℝ,
        (∀ z ∈ K,
          ⟪(d : EuclideanSpace ℝ (Fin n)) + t • (u₀ : EuclideanSpace ℝ (Fin n)), z⟫ ≤
            ⟪(d : EuclideanSpace ℝ (Fin n)) + t • (u₀ : EuclideanSpace ℝ (Fin n)), x⟫) ∧
        TauCeti.PDE.IsSupportingHyperplane K
          {z : EuclideanSpace ℝ (Fin n) |
            ⟪(d : EuclideanSpace ℝ (Fin n)) + t • (u₀ : EuclideanSpace ℝ (Fin n)), z⟫ =
              ⟪(d : EuclideanSpace ℝ (Fin n)) + t • (u₀ : EuclideanSpace ℝ (Fin n)), x⟫} ∧
        x ∈ {z : EuclideanSpace ℝ (Fin n) |
          ⟪(d : EuclideanSpace ℝ (Fin n)) + t • (u₀ : EuclideanSpace ℝ (Fin n)), z⟫ =
            ⟪(d : EuclideanSpace ℝ (Fin n)) + t • (u₀ : EuclideanSpace ℝ (Fin n)), x⟫} ∧
        a ∈ {z : EuclideanSpace ℝ (Fin n) |
          ⟪(d : EuclideanSpace ℝ (Fin n)) + t • (u₀ : EuclideanSpace ℝ (Fin n)), z⟫ =
            ⟪(d : EuclideanSpace ℝ (Fin n)) + t • (u₀ : EuclideanSpace ℝ (Fin n)), x⟫} := by
    intro d hd_ne_sub
    have hd_ne : (d : EuclideanSpace ℝ (Fin n)) ≠ 0 :=
      fun h0 ↦ hd_ne_sub (Subtype.ext (Subtype.ext h0))
    let M : ℝ → ℝ := fun t ↦
      sSup ((fun z : EuclideanSpace ℝ (Fin n) ↦
        ⟪(d : EuclideanSpace ℝ (Fin n)) + t • (u₀ : EuclideanSpace ℝ (Fin n)), z - x⟫) '' K)
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall x
    have hM_cont : Continuous M := by
      refine Metric.continuous_iff.mpr fun t ε hε ↦ ?_
      let C : ℝ := (max R 0 + 1) * ‖(u₀ : EuclideanSpace ℝ (Fin n))‖
      have hC_pos : 0 < C := by
        have : 0 < ‖(u₀ : EuclideanSpace ℝ (Fin n))‖ :=
          norm_pos_iff.mpr (fun h0 ↦ hu₀_ne (Subtype.ext h0))
        positivity
      refine ⟨ε / C, div_pos hε hC_pos, fun s hs ↦ by
        have hbound : ∀ z ∈ K,
            |⟪(d : EuclideanSpace ℝ (Fin n)) + s • (u₀ : EuclideanSpace ℝ (Fin n)), z - x⟫ -
              ⟪(d : EuclideanSpace ℝ (Fin n)) + t • (u₀ : EuclideanSpace ℝ (Fin n)), z - x⟫| ≤
              C * dist s t := fun z hz ↦ by
          have hdiff :
              ⟪(d : EuclideanSpace ℝ (Fin n)) + s • (u₀ : EuclideanSpace ℝ (Fin n)), z - x⟫ -
                ⟪(d : EuclideanSpace ℝ (Fin n)) + t • (u₀ : EuclideanSpace ℝ (Fin n)), z - x⟫ =
                (s - t) * ⟪(u₀ : EuclideanSpace ℝ (Fin n)), z - x⟫ := by
            rw [← inner_sub_left, add_sub_add_left_eq_sub, ← sub_smul, real_inner_smul_left]
          rw [hdiff, abs_mul, Real.dist_eq]
          have hzx : ‖z - x‖ ≤ max R 0 + 1 :=
            (dist_eq_norm z x ▸ mem_closedBall.mp (hR hz)).trans (by linarith [le_max_left R 0])
          calc |s - t| * |⟪(u₀ : EuclideanSpace ℝ (Fin n)), z - x⟫|
              ≤ |s - t| * (‖(u₀ : EuclideanSpace ℝ (Fin n))‖ * ‖z - x‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
            _ ≤ |s - t| * C := by
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                dsimp [C]; rw [mul_comm]
                exact mul_le_mul_of_nonneg_right hzx (norm_nonneg _)
            _ = C * |s - t| := mul_comm _ _
        have himg_ne : ∀ r : ℝ, ((fun z : EuclideanSpace ℝ (Fin n) ↦
            ⟪(d : EuclideanSpace ℝ (Fin n)) + r • (u₀ : EuclideanSpace ℝ (Fin n)),
              z - x⟫) '' K).Nonempty := fun r ↦ hK.nonempty.image _
        have himg_comp : ∀ r : ℝ, IsCompact ((fun z : EuclideanSpace ℝ (Fin n) ↦
            ⟪(d : EuclideanSpace ℝ (Fin n)) + r • (u₀ : EuclideanSpace ℝ (Fin n)),
              z - x⟫) '' K) := fun r ↦ hK.isCompact.image (by fun_prop)
        have h1 : M s ≤ M t + C * dist s t := by
          refine csSup_le (himg_ne s) ?_
          rintro _ ⟨z, hz, rfl⟩
          have hle_t :
              ⟪(d : EuclideanSpace ℝ (Fin n)) + t • (u₀ : EuclideanSpace ℝ (Fin n)), z - x⟫ ≤
                M t := le_csSup (himg_comp t).bddAbove (Set.mem_image_of_mem _ hz)
          linarith [(abs_sub_le_iff.mp (hbound z hz)).1]
        have h2 : M t ≤ M s + C * dist s t := by
          refine csSup_le (himg_ne t) ?_
          rintro _ ⟨z, hz, rfl⟩
          have hle_s :
              ⟪(d : EuclideanSpace ℝ (Fin n)) + s • (u₀ : EuclideanSpace ℝ (Fin n)), z - x⟫ ≤
                M s := le_csSup (himg_comp s).bddAbove (Set.mem_image_of_mem _ hz)
          linarith [(abs_sub_le_iff.mp (hbound z hz)).2]
        rw [Real.dist_eq, abs_sub_lt_iff]
        have hmul_lt : C * dist s t < ε := by
          calc C * dist s t < C * (ε / C) := mul_lt_mul_of_pos_left hs hC_pos
            _ = ε := mul_div_cancel₀ _ hC_pos.ne'
        exact ⟨by linarith, by linarith⟩⟩
    let tPos : ℝ := (‖(d : EuclideanSpace ℝ (Fin n))‖ * (max R 0 + 1) + 1) / δ
    have htPos_pos : 0 < tPos := by positivity
    have hmul_eq : tPos * δ = ‖(d : EuclideanSpace ℝ (Fin n))‖ * (max R 0 + 1) + 1 :=
      div_mul_cancel₀ _ hδ.ne'
    have hM_tPos : M tPos < 0 := by
      have himg_ne : ((fun z : EuclideanSpace ℝ (Fin n) ↦
          ⟪(d : EuclideanSpace ℝ (Fin n)) + tPos • (u₀ : EuclideanSpace ℝ (Fin n)),
            z - x⟫) '' K).Nonempty := hK.nonempty.image _
      obtain ⟨_, ⟨z, hz, rfl⟩, hy_max⟩ :=
        (hK.isCompact.image (by fun_prop)).exists_isMaxOn himg_ne continuousOn_id
      have hsup_eq : M tPos =
          ⟪(d : EuclideanSpace ℝ (Fin n)) + tPos • (u₀ : EuclideanSpace ℝ (Fin n)), z - x⟫ :=
        le_antisymm (csSup_le himg_ne fun w hw ↦ hy_max hw)
          (le_csSup ((hK.isCompact.image (by fun_prop)).bddAbove) (Set.mem_image_of_mem _ hz))
      rw [hsup_eq, inner_add_left, real_inner_smul_left]
      have hzx : ‖z - x‖ ≤ max R 0 + 1 :=
        (dist_eq_norm z x ▸ mem_closedBall.mp (hR hz)).trans (by linarith [le_max_left R 0])
      have hd_le : ⟪(d : EuclideanSpace ℝ (Fin n)), z - x⟫ ≤
          ‖(d : EuclideanSpace ℝ (Fin n))‖ * (max R 0 + 1) :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hzx (norm_nonneg _))
      have hu_prod : tPos * ⟪(u₀ : EuclideanSpace ℝ (Fin n)), z - x⟫ ≤ -(tPos * δ) := by
        calc tPos * ⟪(u₀ : EuclideanSpace ℝ (Fin n)), z - x⟫
              ≤ tPos * (-δ) := mul_le_mul_of_nonneg_left (hu₀_K z hz) htPos_pos.le
          _ = -(tPos * δ) := mul_neg _ _
      have hsum := add_le_add hd_le hu_prod
      linarith [hsum, hmul_eq]
    have hM_tNeg : 0 < M (-tPos) := by
      obtain ⟨k₀, hk₀⟩ := hK.nonempty
      have hle :
          ⟪(d : EuclideanSpace ℝ (Fin n)) + (-tPos) • (u₀ : EuclideanSpace ℝ (Fin n)),
            k₀ - x⟫ ≤ M (-tPos) :=
        le_csSup ((hK.isCompact.image (by fun_prop)).bddAbove) (Set.mem_image_of_mem _ hk₀)
      rw [inner_add_left, real_inner_smul_left] at hle
      have hkx : ‖k₀ - x‖ ≤ max R 0 + 1 :=
        (dist_eq_norm k₀ x ▸ mem_closedBall.mp (hR hk₀)).trans (by linarith [le_max_left R 0])
      have hd_ge : -(‖(d : EuclideanSpace ℝ (Fin n))‖ * (max R 0 + 1)) ≤
          ⟪(d : EuclideanSpace ℝ (Fin n)), k₀ - x⟫ := by
        have habs : |⟪(d : EuclideanSpace ℝ (Fin n)), k₀ - x⟫| ≤
            ‖(d : EuclideanSpace ℝ (Fin n))‖ * (max R 0 + 1) :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hkx (norm_nonneg _))
        linarith [(abs_le.mp habs).1]
      have hu_ge : tPos * δ ≤ (-tPos) * ⟪(u₀ : EuclideanSpace ℝ (Fin n)), k₀ - x⟫ := by
        calc tPos * δ ≤ tPos * (-⟪(u₀ : EuclideanSpace ℝ (Fin n)), k₀ - x⟫) :=
              mul_le_mul_of_nonneg_left (by linarith [hu₀_K k₀ hk₀]) htPos_pos.le
          _ = (-tPos) * ⟪(u₀ : EuclideanSpace ℝ (Fin n)), k₀ - x⟫ := by ring
      have hsum := add_le_add hd_ge hu_ge
      linarith [hsum, hmul_eq, hle]
    obtain ⟨t, _, ht_zero⟩ := intermediate_value_Icc' (by linarith : -tPos ≤ tPos)
      hM_cont.continuousOn ⟨hM_tPos.le, hM_tNeg.le⟩
    let q : EuclideanSpace ℝ (Fin n) :=
      (d : EuclideanSpace ℝ (Fin n)) + t • (u₀ : EuclideanSpace ℝ (Fin n))
    have hq_V_orth : q ∈ Vᗮ := Vᗮ.add_mem (d.1).2 (Vᗮ.smul_mem t u₀.2)
    have hd_orth_u₀ : ⟪(d : EuclideanSpace ℝ (Fin n)), (u₀ : EuclideanSpace ℝ (Fin n))⟫ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mp d.2 : ⟪(d : Vᗮ), u₀⟫ = 0)
    have hq_d : ⟪q, (d : EuclideanSpace ℝ (Fin n))⟫ = ‖(d : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
      dsimp [q]
      rw [inner_add_left, real_inner_smul_left,
        real_inner_comm (d : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin n)),
        hd_orth_u₀, real_inner_self_eq_norm_sq]; ring
    have hq_ne : q ≠ 0 := fun hq0 ↦ by
      rw [hq0, inner_zero_left] at hq_d
      exact hd_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hq_d.symm))
    have himg_ne : ((fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪q, z - x⟫) '' K).Nonempty :=
      hK.nonempty.image _
    obtain ⟨_, ⟨k₀, hk₀K, rfl⟩, hk₀_max⟩ :=
      (hK.isCompact.image (by fun_prop)).exists_isMaxOn himg_ne continuousOn_id
    have hsup_q : M t = ⟪q, k₀ - x⟫ :=
      le_antisymm (csSup_le himg_ne fun w hw ↦ hk₀_max hw)
        (le_csSup ((hK.isCompact.image (by fun_prop)).bddAbove) (Set.mem_image_of_mem _ hk₀K))
    have hkq_eq : ⟪q, k₀⟫ = ⟪q, x⟫ := by
      have h0 : ⟪q, k₀ - x⟫ = 0 := hsup_q.symm.trans ht_zero
      rw [inner_sub_right] at h0; linarith
    have hle_q : ∀ z ∈ K, ⟪q, z⟫ ≤ ⟪q, x⟫ := fun z hz ↦ by
      have h1 : ⟪q, z - x⟫ ≤ ⟪q, k₀ - x⟫ := hk₀_max (Set.mem_image_of_mem _ hz)
      rw [inner_sub_right, inner_sub_right] at h1; linarith
    have ha_H : ⟪q, a⟫ = ⟪q, x⟫ := by
      have hax : a - x ∈ V := Submodule.mem_span_singleton_self (a - x)
      have horth : ⟪q, a - x⟫ = 0 :=
        (Submodule.mem_orthogonal' V q).mp hq_V_orth (a - x) hax
      rw [inner_sub_right] at horth; linarith
    exact ⟨t, hle_q, (TauCeti.PDE.isSupportingHyperplane_iff K _).mpr
      ⟨q, ⟪q, x⟫, hq_ne, rfl, hle_q, ⟨k₀, hk₀K, hkq_eq⟩⟩, rfl, ha_H⟩
  obtain ⟨t₁, hle_q₁, hH₁, hx₁, ha₁⟩ := hdir_support e he_ne
  obtain ⟨t₂, hle_q₂, hH₂, hx₂, ha₂⟩ := hdir_support (-e) (neg_ne_zero.mpr he_ne)
  refine ⟨_, _, hH₁, hH₂, hx₁, ha₁, hx₂, ha₂, fun hEq ↦ ?_⟩
  have he_vec_ne : (e : EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    fun h0 ↦ he_ne (Subtype.ext (Subtype.ext h0))
  have he_orth_u₀ : ⟪(e : EuclideanSpace ℝ (Fin n)), (u₀ : EuclideanSpace ℝ (Fin n))⟫ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mp e.2 : ⟪(e : Vᗮ), u₀⟫ = 0)
  have hq₂_e :
      ⟪((-e : (Submodule.span ℝ ({u₀} : Set Vᗮ))ᗮ) : EuclideanSpace ℝ (Fin n)) +
        t₂ • (u₀ : EuclideanSpace ℝ (Fin n)), (e : EuclideanSpace ℝ (Fin n))⟫ =
        -(‖(e : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by
    change ⟪-((e : Vᗮ) : EuclideanSpace ℝ (Fin n)) +
      t₂ • (u₀ : EuclideanSpace ℝ (Fin n)), (e : EuclideanSpace ℝ (Fin n))⟫ = _
    rw [inner_add_left, inner_neg_left, real_inner_smul_left,
      real_inner_comm (e : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin n)),
      he_orth_u₀, real_inner_self_eq_norm_sq]; ring
  have hu₀_vec_ne : (u₀ : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦ hu₀_ne (Subtype.ext h0)
  have he_norm_pos : 0 < ‖(e : EuclideanSpace ℝ (Fin n))‖ := norm_pos_iff.mpr he_vec_ne
  have hu₀_norm_pos : 0 < ‖(u₀ : EuclideanSpace ℝ (Fin n))‖ := norm_pos_iff.mpr hu₀_vec_ne
  let q₁ : EuclideanSpace ℝ (Fin n) :=
    (e : EuclideanSpace ℝ (Fin n)) + t₁ • (u₀ : EuclideanSpace ℝ (Fin n))
  let q₂ : EuclideanSpace ℝ (Fin n) :=
    ((-e : (Submodule.span ℝ ({u₀} : Set Vᗮ))ᗮ) : EuclideanSpace ℝ (Fin n)) +
      t₂ • (u₀ : EuclideanSpace ℝ (Fin n))
  let w : EuclideanSpace ℝ (Fin n) :=
    (‖(e : EuclideanSpace ℝ (Fin n))‖ ^ 2) • (u₀ : EuclideanSpace ℝ (Fin n)) -
      (t₁ * ‖(u₀ : EuclideanSpace ℝ (Fin n))‖ ^ 2) • (e : EuclideanSpace ℝ (Fin n))
  have hq₁_w : ⟪q₁, w⟫ = 0 := by
    dsimp [q₁, w]
    rw [inner_sub_right, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (e : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin n)),
      he_orth_u₀, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
  have hmem_H₂ : x + w ∈
      {z : EuclideanSpace ℝ (Fin n) | ⟪q₂, z⟫ = ⟪q₂, x⟫} := by
    rw [← hEq]
    change ⟪q₁, x + w⟫ = ⟪q₁, x⟫
    rw [inner_add_right, hq₁_w, add_zero]
  change ⟪q₂, x + w⟫ = ⟪q₂, x⟫ at hmem_H₂
  rw [inner_add_right] at hmem_H₂
  have hq₂_w : ⟪q₂, w⟫ = 0 := by linear_combination hmem_H₂
  have ht_sum : (t₁ + t₂) * (‖(e : EuclideanSpace ℝ (Fin n))‖ ^ 2 *
      ‖(u₀ : EuclideanSpace ℝ (Fin n))‖ ^ 2) = 0 := by
    have hcalc : ⟪q₂, w⟫ = (t₁ + t₂) * (‖(e : EuclideanSpace ℝ (Fin n))‖ ^ 2 *
        ‖(u₀ : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by
      change ⟪-((e : Vᗮ) : EuclideanSpace ℝ (Fin n)) + t₂ • (u₀ : EuclideanSpace ℝ (Fin n)),
        w⟫ = _
      dsimp [w]
      rw [inner_sub_right, inner_add_left, inner_add_left, inner_neg_left, inner_neg_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (e : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin n)),
        he_orth_u₀, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
    linarith
  have ht₂_eq : t₂ = -t₁ := by
    have hpos : 0 < ‖(e : EuclideanSpace ℝ (Fin n))‖ ^ 2 * ‖(u₀ : EuclideanSpace ℝ (Fin n))‖ ^ 2 :=
      by positivity
    rcases mul_eq_zero.mp ht_sum with h12 | h0
    · linarith
    · exact False.elim (hpos.ne' h0)
  have hq₂_neg_q₁ : q₂ = -q₁ := by
    change -((e : Vᗮ) : EuclideanSpace ℝ (Fin n)) + t₂ • (u₀ : EuclideanSpace ℝ (Fin n)) =
      -((e : EuclideanSpace ℝ (Fin n)) + t₁ • (u₀ : EuclideanSpace ℝ (Fin n)))
    rw [ht₂_eq]; module
  have hq₁_ne : q₁ ≠ 0 := fun hq0 ↦ by
    have hd : ⟪q₁, (e : EuclideanSpace ℝ (Fin n))⟫ = ‖(e : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
      dsimp [q₁]
      rw [inner_add_left, real_inner_smul_left,
        real_inner_comm (e : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin n)),
        he_orth_u₀, real_inner_self_eq_norm_sq]; ring
    rw [hq0, inner_zero_left] at hd
    exact he_norm_pos.ne' (sq_eq_zero_iff.mp hd.symm)
  obtain ⟨p₀, hp₀⟩ := hK.nonempty_interior
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
  have hq₁_norm_pos : 0 < ‖q₁‖ := norm_pos_iff.mpr hq₁_ne
  let z₁ : EuclideanSpace ℝ (Fin n) := p₀ + ((ε / 2) / ‖q₁‖) • q₁
  have hz₁K : z₁ ∈ K := interior_subset (hball (by
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hq₁_norm_pos.ne']; linarith))
  have hconst_K : ∀ z ∈ K, ⟪q₁, z⟫ = ⟪q₁, x⟫ := fun z hz ↦ by
    have h1 : ⟪q₁, z⟫ ≤ ⟪q₁, x⟫ := hle_q₁ z hz
    have h2 : ⟪q₂, z⟫ ≤ ⟪q₂, x⟫ := hle_q₂ z hz
    rw [hq₂_neg_q₁, inner_neg_left, inner_neg_left] at h2
    linarith
  have hp₀_eq : ⟪q₁, p₀⟫ = ⟪q₁, x⟫ := hconst_K p₀ (interior_subset hp₀)
  have hz₁_eq : ⟪q₁, z₁⟫ = ⟪q₁, x⟫ := hconst_K z₁ hz₁K
  dsimp [z₁] at hz₁_eq
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp₀_eq] at hz₁_eq
  have hpos_step : 0 < ((ε / 2) / ‖q₁‖) * ‖q₁‖ ^ 2 := by positivity
  linarith

end Papers.arxiv_2108_01732
