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

public import Papers.arxiv_2108_01732.ConeHomeomorph
public import Papers.arxiv_2108_01732.SupportContact

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff

/-!
# Graze Rigidity, Support Double-Cone Intersections, and Continuity

Spherical section homeomorphism and topological properties of `graze K x`, characterization of
`supportDoubleCone K x ∩ supportDoubleCone K y` (Lemma 2 ``, Eq. ``),
counterexample to the unrepaired statement with $y = x$, partner continuity, and continuity of
`Metric.diam (graze K x)` on an enclosing embedded sphere $L$ (`arXiv:2108.01732v1`).

## Main declarations
- `ne_of_mem_graze`, `mem_graze_iff_frontier_forwardVisualCone`,
  `mem_graze_iff_exists_supporting_unit`, `graze_homeomorph_frontier_inter_sphere`,
  `isEmbeddedSphereOfDim_graze`, `isConnected_graze`, `diam_graze_pos`.
- `sub_mem_interior_forwardVisualCone_of_eq_neg`, `graze_homeomorph_supportDoubleCone_inter`,
  `lemma_two_cone_inter_embedded_sphere`, `not_unrepaired_lemma_two`,
  `continuousOn_partner_of_forall_exists`, `continuousOn_diam_graze`.

## Source correspondence
- `conos_simetricos.tex:157–164, 265, 322` (graze homeomorphism, Lemma 2 ``,
  Eq. ``, partner continuity, diameter continuity):
  `graze_homeomorph_frontier_inter_sphere`, `graze_homeomorph_supportDoubleCone_inter`,
  `lemma_two_cone_inter_embedded_sphere`, `continuousOn_partner_of_forall_exists`,
  `continuousOn_diam_graze`.
-/

public section

namespace Papers.arxiv_2108_01732

open Convex InnerProductSpace Metric Set Topology
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Graze characterization and sphere homeomorphism -/

private lemma norm_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
    (hv : 0 < ‖v‖) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hv.ne']

private lemma smul_mem_forwardVisualCone {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}
    {x v : E} (hv : v ∈ forwardVisualCone K x) {s : ℝ} (hs : 0 ≤ s) :
    s • v ∈ forwardVisualCone K x :=
  let ⟨t, ht, z, hz, h⟩ := mem_forwardVisualCone_iff.mp hv
  mem_forwardVisualCone_iff.mpr ⟨s * t, mul_nonneg hs ht, z, hz, h ▸ (mul_smul s t (z - x)).symm⟩

private lemma smul_mem_frontier_forwardVisualCone_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {x v : E} {c : ℝ} (hc : 0 < c) :
    c • v ∈ frontier (forwardVisualCone K x) ↔ v ∈ frontier (forwardVisualCone K x) := by
  let e : E ≃ₜ E :=
    { toFun := (c • ·), invFun := (c⁻¹ • ·),
      left_inv := fun _ ↦ by simp [smul_smul, inv_mul_cancel₀ hc.ne'],
      right_inv := fun _ ↦ by simp [smul_smul, mul_inv_cancel₀ hc.ne'],
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have he_eq : e '' forwardVisualCone K x = forwardVisualCone K x := Set.ext fun w ↦
    ⟨fun ⟨_, hu, hwu⟩ ↦ hwu ▸ smul_mem_forwardVisualCone hu hc.le,
     fun hw ↦ ⟨c⁻¹ • w, smul_mem_forwardVisualCone hw (inv_nonneg.mpr hc.le), e.right_inv w⟩⟩
  have hfr := (e.image_frontier _).trans (congrArg frontier he_eq)
  exact ⟨fun h ↦ let ⟨_, hu, huv⟩ := hfr ▸ h; (smul_right_injective E hc.ne' huv) ▸ hu,
    fun h ↦ hfr ▸ ⟨v, h, rfl⟩⟩

private lemma exists_sep_clm_forwardVisualCone {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsConvexBody K) {x : E} (hx : x ∉ K) :
    ∃ (φ : E →L[ℝ] ℝ) (δ M : ℝ), 0 < δ ∧ 0 < M ∧ (∀ v ∈ forwardVisualCone K x,
      φ v ≤ 0 ∧ (φ v = 0 → v = 0) ∧ δ * ‖v‖ ≤ M * (-φ v)) := by
  obtain ⟨φ, c, hφK, hφx⟩ := geometric_hahn_banach_closed_point hK.convex hK.isClosed hx
  let δ := φ x - c; have hδ : 0 < δ := sub_pos.mpr hφx
  obtain ⟨R, hR⟩ := hK.isCompact.isBounded.subset_closedBall x
  let M := max R 0 + 1; have hM : 0 < M := by positivity
  refine ⟨φ, δ, M, hδ, hM, fun v hv ↦ ?_⟩
  obtain ⟨t, ht, z, hz, rfl⟩ := mem_forwardVisualCone_iff.mp hv
  have hfz : φ (z - x) ≤ -δ := by rw [map_sub]; dsimp [δ]; linarith [hφK z hz]
  have hnorm_sub : ‖z - x‖ ≤ M := (dist_eq_norm z x ▸ mem_closedBall.mp (hR hz)).trans
    (by dsimp [M]; linarith [le_max_left R 0])
  refine ⟨by rw [map_smul, smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos ht (by linarith),
    fun h0 ↦ by rw [map_smul, smul_eq_mul] at h0; rcases mul_eq_zero.mp h0 with rfl | h0' <;>
      [simp; linarith], ?_⟩
  rw [norm_smul, Real.norm_of_nonneg ht, map_smul, smul_eq_mul]
  have h1 : t * δ ≤ -(t * φ (z - x)) := by nlinarith
  calc δ * (t * ‖z - x‖) = (t * δ) * ‖z - x‖ := by ring
    _ ≤ -(t * φ (z - x)) * M := mul_le_mul h1 hnorm_sub (norm_nonneg _) (by nlinarith)
    _ = M * (-(t * φ (z - x))) := mul_comm _ _

private lemma eq_zero_of_mem_neg_mem_forwardVisualCone {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsConvexBody K) {x v : E} (hx : x ∉ K)
    (hv : v ∈ forwardVisualCone K x) (hnv : -v ∈ forwardVisualCone K x) : v = 0 := by
  obtain ⟨φ, _, _, _, _, hcone⟩ := exists_sep_clm_forwardVisualCone hK hx
  have h1 := (hcone v hv).1; have h2 := (hcone (-v) hnv).1; rw [map_neg] at h2
  exact (hcone v hv).2.1 (by linarith)

private lemma add_mem_interior_forwardVisualCone {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsConvexBody K) {x u v : E}
    (hu : u ∈ interior (forwardVisualCone K x)) (hv : v ∈ forwardVisualCone K x) :
    u + v ∈ interior (forwardVisualCone K x) := by
  obtain ⟨r, hr, hball⟩ := isOpen_iff.mp isOpen_interior u hu
  refine mem_interior.mpr ⟨ball (u + v) r, fun q hq ↦ ?_, isOpen_ball, mem_ball_self hr⟩
  have hqv : q - v ∈ forwardVisualCone K x := interior_subset (hball (by
    rwa [mem_ball, dist_eq_norm, show q - v - u = q - (u + v) by module, ← dist_eq_norm]))
  have hmid : (1 / 2 : ℝ) • (q - v) + (1 / 2 : ℝ) • v ∈ forwardVisualCone K x :=
    (convex_forwardVisualCone hK.convex x) hqv hv (by norm_num) (by norm_num) (by norm_num)
  exact (show (2 : ℝ) • ((1 / 2 : ℝ) • (q - v) + (1 / 2 : ℝ) • v) = q by module) ▸
    smul_mem_forwardVisualCone hmid (by norm_num)

private lemma frontier_neg_eq {E : Type*} [NormedAddCommGroup E] (s : Set E) :
    frontier (-s) = -(frontier s) := by
  simpa [Homeomorph.neg, image_neg_eq_neg] using ((Homeomorph.neg E).image_frontier s).symm

/-- Every point in `graze K x` is distinct from the exterior apex `x` when `K` is closed. -/
theorem ne_of_mem_graze {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {K : Set E} (hK : IsClosed K) {x k : E} (hx : x ∉ K) (hk : k ∈ graze K x) : k ≠ x :=
  fun hEq ↦ hx (hEq ▸ hK.frontier_subset (mem_graze_iff.mp hk).2)

/-- Characterization of `graze K x` via the frontier of `forwardVisualCone K x` ($n \ge 2$). -/
theorem mem_graze_iff_frontier_forwardVisualCone {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) {k : EuclideanSpace ℝ (Fin n)} :
    k ∈ graze K x ↔ k ∈ K ∧ k - x ∈ frontier (forwardVisualCone K x) := by
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; omega
  rw [mem_graze_iff]
  refine ⟨fun ⟨hkC, hkfr⟩ ↦ have hkK := hK.isClosed.frontier_subset hkfr; ⟨hkK, ?_⟩,
    fun ⟨hkK, hkfr⟩ ↦ ?_⟩
  · rw [supportDoubleCone_eq_vadd_frontier hdim hK hx, mem_image] at hkC
    obtain ⟨v, hv, hvk⟩ := hkC; have hv_eq : k - x = v := by rw [← hvk]; abel
    rcases hv with hv_fr | hv_neg; · exact hv_eq ▸ hv_fr
    have h1 : k - x ∈ forwardVisualCone K x :=
      mem_forwardVisualCone_iff.mpr ⟨1, zero_le_one, k, hkK, (one_smul _ _).symm⟩
    have h2 : -(k - x) ∈ forwardVisualCone K x :=
      (isClosed_forwardVisualCone hK hx).frontier_subset (hv_eq ▸ mem_neg.mp hv_neg)
    exact absurd (sub_eq_zero.mp (eq_zero_of_mem_neg_mem_forwardVisualCone hK hx h1 h2) ▸ hkK) hx
  · refine ⟨(supportDoubleCone_eq_vadd_frontier hdim hK hx).symm ▸
      ⟨k - x, Or.inl hkfr, add_sub_cancel x k⟩, hK.isClosed.frontier_eq ▸ ⟨hkK, fun hk_int ↦ ?_⟩⟩
    exact hkfr.2 ((interior_forwardVisualCone_eq hK x).symm ▸
      ⟨1, zero_lt_one, k, hk_int, (one_smul _ _).symm⟩)

/-- Characterization of `graze K x` via a unit supporting hyperplane passing through `x`
($n \ge 2$). -/
theorem mem_graze_iff_exists_supporting_unit {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) {k : EuclideanSpace ℝ (Fin n)} :
    k ∈ graze K x ↔ k ∈ K ∧ ∃ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∀ z ∈ K, ⟪u, z⟫ ≤ ⟪u, k⟫) ∧ ⟪u, x⟫ = ⟪u, k⟫ := by
  rw [mem_graze_iff_frontier_forwardVisualCone hn hK hx]
  refine ⟨fun ⟨hkK, hkfr⟩ ↦ ?_, fun ⟨hkK, u, hu_sph, hle, heq⟩ ↦ ⟨hkK, ?_⟩⟩
  · have hray : ∀ t : ℝ, 0 < t → x + t • (k - x) ∉ interior K := fun t ht h_int ↦ hkfr.2
      ((interior_forwardVisualCone_eq hK x).symm ▸ ⟨t⁻¹, inv_pos.mpr ht, x + t • (k - x),
        h_int, by simp [smul_smul, inv_mul_cancel₀ ht.ne']⟩)
    obtain ⟨H, hH, hxH, hkH⟩ := IsConvexBody.exists_supportingHyperplane_through_ray hK hkK hray
    obtain ⟨q, _, hq_ne, rfl, hqK, _⟩ := (TauCeti.PDE.isSupportingHyperplane_iff K H).mp hH
    have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
    refine ⟨hkK, ‖q‖⁻¹ • q, mem_sphere_zero_iff_norm.mpr (norm_inv_smul hq_pos), fun z hz ↦ ?_,
      by rw [real_inner_smul_left, real_inner_smul_left, hxH, hkH]⟩
    rw [real_inner_smul_left, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left ((hqK z hz).trans hkH.symm.le) (inv_nonneg.mpr hq_pos.le)
  · refine (isClosed_forwardVisualCone hK hx).frontier_eq ▸
      ⟨mem_forwardVisualCone_iff.mpr ⟨1, zero_le_one, k, hkK, (one_smul _ _).symm⟩,
        fun h_int ↦ ?_⟩
    rw [interior_forwardVisualCone_eq hK x] at h_int
    obtain ⟨t, ht, z, hz_int, hEq⟩ := h_int
    have hlt := inner_lt_of_mem_interior_of_supportingHyperplane
      (fun h0 ↦ by simp [h0] at hu_sph) hle hz_int
    have h0 : ⟪u, k - x⟫ = 0 := by rw [inner_sub_right, heq, sub_self]
    rw [hEq, real_inner_smul_right, inner_sub_right] at h0
    exact (mul_eq_zero.mp h0).elim ht.ne' fun hzx ↦ by linarith

private lemma radial_homeomorph_sphere {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S)
    (hsub : ∀ z ∈ S, z - x ∈ frontier (forwardVisualCone K x) ∧ z ≠ x)
    (hinj : ∀ z₁ ∈ S, ∀ z₂ ∈ S, ‖z₁ - x‖⁻¹ • (z₁ - x) = ‖z₂ - x‖⁻¹ • (z₂ - x) → z₁ = z₂)
    (hsurj : ∀ u ∈ frontier (forwardVisualCone K x) ∩ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∃ z ∈ S, ‖z - x‖⁻¹ • (z - x) = u) :
    Nonempty (↥S ≃ₜ ↥(frontier (forwardVisualCone K x) ∩
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hpos : ∀ z : S, 0 < ‖z.1 - x‖ :=
    fun z ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hsub z.1 z.2).2)
  let f : S → ↥(frontier (forwardVisualCone K x) ∩ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    fun z ↦ ⟨‖z.1 - x‖⁻¹ • (z.1 - x),
      (smul_mem_frontier_forwardVisualCone_iff (inv_pos.mpr (hpos z))).mpr (hsub z.1 z.2).1,
      mem_sphere_zero_iff_norm.mpr (norm_inv_smul (hpos z))⟩
  have hf_cont : Continuous f :=
    have hd : Continuous (fun z : S ↦ z.1 - x) := continuous_subtype_val.sub continuous_const
    ((hd.norm.inv₀ fun z ↦ (hpos z).ne').smul hd).subtype_mk _
  exact ⟨(hf_cont.isClosedEmbedding fun a b h ↦ Subtype.ext (hinj a.1 a.2 b.1 b.2
    (congrArg Subtype.val h))).isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr
      (range_eq_univ.mpr fun u ↦ let ⟨z, hz, hzu⟩ := hsurj u.1 u.2
        ⟨⟨z, hz⟩, Subtype.ext hzu⟩)).trans (Homeomorph.Set.univ _))⟩

/-- For a strictly convex body $K \subseteq \mathbb{R}^n$ ($n \ge 2$) and $x \notin K$,
`graze K x` is homeomorphic to `frontier (forwardVisualCone K x) ∩ sphere 0 1`. -/
theorem graze_homeomorph_frontier_inter_sphere {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) : Nonempty (graze K x ≃ₜ
      ↥(frontier (forwardVisualCone K x) ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  have hK_cl := hK.isConvexBody.isClosed
  have hgr_sub : graze K x ⊆ K := fun _ hk ↦ hK_cl.frontier_subset (mem_graze_iff.mp hk).2
  have hgr_cl : IsClosed (graze K x) := by
    rw [graze_def, supportDoubleCone_def]; exact isClosed_frontier.inter isClosed_frontier
  refine radial_homeomorph_sphere (hK.isConvexBody.isCompact.of_isClosed_subset hgr_cl hgr_sub)
    (fun z hz ↦ ⟨((mem_graze_iff_frontier_forwardVisualCone hn hK.isConvexBody hx).mp hz).2,
      ne_of_mem_graze hK_cl hx hz⟩) (fun k₁ hk₁ k₂ hk₂ hunit ↦ ?_) (fun u hu ↦ ?_)
  · have hpos₂ : 0 < ‖k₂ - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_graze hK_cl hx hk₂))
    have hk₂_eq : k₂ - x = (‖k₂ - x‖ / ‖k₁ - x‖) • (k₁ - x) := by
      rw [div_eq_mul_inv, mul_smul, hunit, smul_smul, mul_inv_cancel₀ hpos₂.ne', one_smul]
    obtain ⟨hk₁K, u, hu_sph, hle, heq⟩ :=
      (mem_graze_iff_exists_supporting_unit hn hK.isConvexBody hx).mp hk₁
    have hk₂_in : ⟪u, k₂⟫ = ⟪u, k₁⟫ := by
      have hsub : ⟪u, k₂ - x⟫ = 0 := by rw [hk₂_eq, real_inner_smul_right,
        inner_sub_right, heq, sub_self, mul_zero]
      rw [inner_sub_right] at hsub; linarith
    have hH : TauCeti.PDE.IsSupportingHyperplane K {z | ⟪u, z⟫ = ⟪u, k₁⟫} :=
      (TauCeti.PDE.isSupportingHyperplane_iff K _).mpr
        ⟨u, ⟪u, k₁⟫, fun h0 ↦ by simp [h0] at hu_sph, rfl, hle, ⟨k₁, hk₁K, rfl⟩⟩
    exact hK.eq_of_mem_supportingHyperplane hH ⟨hk₁K, rfl⟩ ⟨hgr_sub hk₂, hk₂_in⟩
  · obtain ⟨t, ht0, z, hzK, hu_eq⟩ := mem_forwardVisualCone_iff.mp
      ((isClosed_forwardVisualCone hK.isConvexBody hx).frontier_subset hu.1)
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu.2
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun ht ↦ by
      rw [← ht, zero_smul] at hu_eq; simp [hu_eq] at hu_norm
    have hzx_eq : z - x = t⁻¹ • u := by
      rw [hu_eq, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    refine ⟨z, (mem_graze_iff_frontier_forwardVisualCone hn hK.isConvexBody hx).mpr
      ⟨hzK, hzx_eq ▸ (smul_mem_frontier_forwardVisualCone_iff (inv_pos.mpr ht_pos)).mpr hu.1⟩, ?_⟩
    rw [hzx_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), hu_norm, mul_one,
      inv_inv, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]

/-- For a strictly convex body $K \subseteq \mathbb{R}^n$ ($n \ge 2$) and $x \notin K$,
`graze K x` is an embedded $(n - 2)$-sphere. -/
theorem isEmbeddedSphereOfDim_graze {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) : IsEmbeddedSphereOfDim (n - 1) (graze K x) := by
  obtain ⟨e₁⟩ := frontier_forwardVisualCone_inter_sphere_homeomorph hn hK.isConvexBody hx
  obtain ⟨e₂⟩ := graze_homeomorph_frontier_inter_sphere hn hK hx
  exact isEmbeddedSphereOfDim_iff_nonempty_homeomorph.mpr ⟨e₁.trans e₂.symm⟩

/-- For a strictly convex body $K \subseteq \mathbb{R}^n$ ($n \ge 3$) and $x \notin K$,
`graze K x` is connected. -/
theorem isConnected_graze {n : ℕ} (hn : 3 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) : IsConnected (graze K x) :=
  (isEmbeddedSphereOfDim_graze (by omega) hK hx).isConnected (by omega : 2 ≤ n - 1)

/-- For a strictly convex body $K \subseteq \mathbb{R}^n$ ($n \ge 3$) and $x \notin K$,
`graze K x` has positive diameter. -/
theorem diam_graze_pos {n : ℕ} (hn : 3 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) : 0 < Metric.diam (graze K x) := by
  have hsp := isEmbeddedSphereOfDim_graze (by omega : 2 ≤ n) hK hx
  obtain ⟨a, ha, b, hb, hab⟩ := hsp.nontrivial (by omega : 2 ≤ n - 1)
  exact lt_of_lt_of_le (dist_pos.mpr hab) (Metric.dist_le_diam_of_mem hsp.isBounded ha hb)

/-! ### 2. Lemma 2 (``) and unrepaired statement counterexample -/

/-- If `forwardVisualCone K y = -forwardVisualCone K x` for a convex body $K$, then
$y - x \in \mathrm{interior}(\mathrm{forwardVisualCone}\;K\;x)$. -/
theorem sub_mem_interior_forwardVisualCone_of_eq_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsConvexBody K) {x y : E}
    (hcone : forwardVisualCone K y = -forwardVisualCone K x) :
    y - x ∈ interior (forwardVisualCone K x) := by
  obtain ⟨p₀, hp₀⟩ := hK.nonempty_interior
  have hpx : p₀ - x ∈ interior (forwardVisualCone K x) :=
    (interior_forwardVisualCone_eq hK x).symm ▸ ⟨1, zero_lt_one, p₀, hp₀, (one_smul _ _).symm⟩
  have hpy : p₀ - y ∈ interior (forwardVisualCone K y) :=
    (interior_forwardVisualCone_eq hK y).symm ▸ ⟨1, zero_lt_one, p₀, hp₀, (one_smul _ _).symm⟩
  have hyp : y - p₀ ∈ interior (forwardVisualCone K x) := by
    have hneg : -(interior (forwardVisualCone K x)) = interior (-forwardVisualCone K x) := by
      simpa [Homeomorph.neg, image_neg_eq_neg] using (Homeomorph.neg E).image_interior _
    rw [hcone, ← hneg, mem_neg] at hpy; simpa [neg_sub] using hpy
  have hmid : (1 / 2 : ℝ) • (y - x) ∈ interior (forwardVisualCone K x) :=
    (show (1 / 2 : ℝ) • (p₀ - x) + (1 / 2 : ℝ) • (y - p₀) = (1 / 2 : ℝ) • (y - x) by module) ▸
      (convex_forwardVisualCone hK.convex x).interior hpx hyp
        (by norm_num) (by norm_num) (by norm_num)
  rw [interior_forwardVisualCone_eq hK x] at hmid ⊢; obtain ⟨t, ht, z, hz, hEq⟩ := hmid
  exact ⟨2 * t, by positivity, z, hz, (show (2 : ℝ) • ((1 / 2 : ℝ) • (y - x)) = y - x by
    module).symm.trans (by rw [hEq, mul_smul])⟩

/-- Homeomorphism between `graze K x` and `supportDoubleCone K x ∩ supportDoubleCone K y` when
$n \ge 3$, $y \ne x$, and `supportDoubleCone K y = p +ᵥ supportDoubleCone K x`. -/
theorem graze_homeomorph_supportDoubleCone_inter {n : ℕ} (hn : 3 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    {x y p : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) (hy : y ∉ K) (hyx : y ≠ x)
    (hC : supportDoubleCone K y = p +ᵥ supportDoubleCone K x) :
    Nonempty (graze K x ≃ₜ ↥(supportDoubleCone K x ∩ supportDoubleCone K y)) := by
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; omega
  have hcone :=
    forwardVisualCone_eq_neg_of_supportDoubleCone_eq_vadd hn hK.isConvexBody hx hy hyx hC
  let Cx := forwardVisualCone K x; let w := y - x; have hw_ne : w ≠ 0 := sub_ne_zero.mpr hyx
  have hw_int : w ∈ interior Cx :=
    sub_mem_interior_forwardVisualCone_of_eq_neg hK.isConvexBody hcone
  have hCx_cl : IsClosed Cx := isClosed_forwardVisualCone hK.isConvexBody hx
  have hCy_fr : frontier (forwardVisualCone K y) = -(frontier Cx) := hcone ▸ frontier_neg_eq Cx
  have hmem_inter_iff : ∀ z, z ∈ supportDoubleCone K x ∩ supportDoubleCone K y ↔
      z - x ∈ frontier Cx ∧ w - (z - x) ∈ frontier Cx := fun z ↦ by
    rw [mem_inter_iff, supportDoubleCone_eq_vadd_frontier hdim hK.isConvexBody hx,
      supportDoubleCone_eq_vadd_frontier hdim hK.isConvexBody hy, hCy_fr, mem_image, mem_image]
    refine ⟨fun ⟨⟨v₁, hv₁, hv₁z⟩, ⟨v₂, hv₂, hv₂z⟩⟩ ↦ ?_, fun ⟨hzx, hwzx⟩ ↦ ?_⟩
    · have hv₁_eq : v₁ = z - x := by rw [← hv₁z]; abel
      have hv₂_eq : v₂ = (z - x) - w := by rw [← hv₂z]; dsimp [w]; module
      have hv₁_fr : v₁ ∈ frontier Cx := by
        rcases hv₁ with h1 | h1; · exact h1
        have hnv : -v₁ ∈ Cx := hCx_cl.frontier_subset (mem_neg.mp h1)
        rcases hv₂ with h2 | h2
        · exact absurd ((show -v₂ = w + (-v₁) by rw [hv₁_eq, hv₂_eq]; module) ▸
            add_mem_interior_forwardVisualCone hK.isConvexBody hw_int hnv) (mem_neg.mp h2).2
        · rw [mem_neg, mem_neg, neg_neg] at h2
          have hmid : (1 / 2 : ℝ) • (-v₁) + (1 / 2 : ℝ) • v₂ ∈ Cx :=
            (convex_forwardVisualCone hK.isConvexBody.convex x) hnv (hCx_cl.frontier_subset h2)
              (by norm_num) (by norm_num) (by norm_num)
          exact absurd (eq_zero_of_mem_neg_mem_forwardVisualCone hK.isConvexBody hx
            (interior_subset hw_int) ((show (2 : ℝ) • ((1 / 2 : ℝ) • (-v₁) +
              (1 / 2 : ℝ) • v₂) = -w by rw [hv₁_eq, hv₂_eq]; module) ▸
                smul_mem_forwardVisualCone hmid (by norm_num))) hw_ne
      have hwv_fr : w - v₁ ∈ frontier Cx := by
        rcases hv₂ with h2 | h2
        · simpa [mem_neg, hv₁_eq, hv₂_eq, show -(z - x - w) = w - (z - x) by module] using h2
        · rw [mem_neg, mem_neg, neg_neg] at h2
          exact absurd ((show v₁ = w + v₂ by rw [hv₁_eq, hv₂_eq]; module) ▸
            add_mem_interior_forwardVisualCone hK.isConvexBody hw_int (hCx_cl.frontier_subset h2))
            hv₁_fr.2
      exact ⟨hv₁_eq ▸ hv₁_fr, hv₁_eq ▸ hwv_fr⟩
    · exact ⟨⟨z - x, Or.inl hzx, add_sub_cancel x z⟩,
        ⟨-(w - (z - x)), Or.inl (by simpa [mem_neg] using hwzx), by dsimp [w]; module⟩⟩
  let S : Set (EuclideanSpace ℝ (Fin n)) := supportDoubleCone K x ∩ supportDoubleCone K y
  obtain ⟨φ, δ, M, hδ, hM, hcone_bd⟩ := exists_sep_clm_forwardVisualCone hK.isConvexBody hx
  have hS_cl : IsClosed S := by
    dsimp [S]; rw [supportDoubleCone_def, supportDoubleCone_def]
    exact isClosed_frontier.inter isClosed_frontier
  have hS_bdd : Bornology.IsBounded S :=
    isBounded_iff_subset_closedBall x |>.mpr ⟨max (M * (-φ w) / δ) 0, fun z hz ↦ by
      obtain ⟨hzx_fr, hwzx_fr⟩ := (hmem_inter_iff z).mp hz
      have h1 := (hcone_bd (z - x) (hCx_cl.frontier_subset hzx_fr)).2.2
      have h2 := (hcone_bd (w - (z - x)) (hCx_cl.frontier_subset hwzx_fr)).1; rw [map_sub] at h2
      exact mem_closedBall.mpr ((dist_eq_norm z x).symm ▸ ((le_div_iff₀' hδ).mpr
        (h1.trans (mul_le_mul_of_nonneg_left (by linarith) hM.le))).trans (le_max_left _ _))⟩
  have hS_ne : ∀ z ∈ S, z ≠ x := fun z hz h0 ↦ by
    have hzx := (hmem_inter_iff z).mp hz; rw [h0, sub_self, sub_zero] at hzx
    exact hzx.2.2 hw_int
  have hS_inj : ∀ z₁ ∈ S, ∀ z₂ ∈ S,
      ‖z₁ - x‖⁻¹ • (z₁ - x) = ‖z₂ - x‖⁻¹ • (z₂ - x) → z₁ = z₂ := fun z₁ hz₁ z₂ hz₂ hunit ↦ by
    let t₁ := ‖z₁ - x‖; let t₂ := ‖z₂ - x‖; let u := ‖z₁ - x‖⁻¹ • (z₁ - x)
    have ht₁ : 0 < t₁ := norm_pos_iff.mpr (sub_ne_zero.mpr (hS_ne z₁ hz₁))
    have ht₂ : 0 < t₂ := norm_pos_iff.mpr (sub_ne_zero.mpr (hS_ne z₂ hz₂))
    have hz₁_eq : z₁ - x = t₁ • u := by
      dsimp [u, t₁]; rw [smul_smul, mul_inv_cancel₀ ht₁.ne', one_smul]
    have hz₂_eq : z₂ - x = t₂ • u := by
      dsimp [u, t₂]; rw [hunit, smul_smul, mul_inv_cancel₀ ht₂.ne', one_smul]
    have ht_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (ha_fr : w - a • u ∈ frontier Cx)
        (hb_fr : w - b • u ∈ frontier Cx) : False := by
      have hb_pos : 0 < b := lt_trans ha hab
      have hw_int' := hw_int; rw [interior_forwardVisualCone_eq hK.isConvexBody x] at hw_int'
      obtain ⟨s, hs, p₀, hp₀, hp₀_eq⟩ := hw_int'
      have hw1 : (1 - a / b) • w ∈ interior Cx := (interior_forwardVisualCone_eq hK.isConvexBody
        x).symm ▸ ⟨(1 - a / b) * s, mul_pos (sub_pos.mpr ((div_lt_one hb_pos).mpr hab)) hs,
        p₀, hp₀, by rw [hp₀_eq, mul_smul]⟩
      have hw2 : (a / b) • (w - b • u) ∈ Cx :=
        smul_mem_forwardVisualCone (hCx_cl.frontier_subset hb_fr) (div_nonneg ha.le hb_pos.le)
      have hcomb : (1 - a / b) • w + (a / b) • (w - b • u) = w - a • u := by
        calc (1 - a / b) • w + (a / b) • (w - b • u)
            = ((1 - a / b) + a / b) • w - ((a / b) * b) • u := by module
          _ = w - a • u := by rw [sub_add_cancel, one_smul, div_mul_cancel₀ _ hb_pos.ne']
      exact ha_fr.2 (hcomb ▸ add_mem_interior_forwardVisualCone hK.isConvexBody hw1 hw2)
    have hw₁ := ((hmem_inter_iff z₁).mp hz₁).2; rw [hz₁_eq] at hw₁
    have hw₂ := ((hmem_inter_iff z₂).mp hz₂).2; rw [hz₂_eq] at hw₂
    have ht_eq : t₁ = t₂ := by_contra fun hne_t ↦ (lt_or_gt_of_ne hne_t).elim
      (fun hlt ↦ ht_lt ht₁ hlt hw₁ hw₂) (fun hgt ↦ ht_lt ht₂ hgt hw₂ hw₁)
    rw [← sub_add_cancel z₁ x, hz₁_eq, ht_eq, ← hz₂_eq, sub_add_cancel]
  have hS_surj : ∀ u ∈ frontier Cx ∩ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∃ z ∈ S, ‖z - x‖⁻¹ • (z - x) = u := fun u hu ↦ by
    have hu_cone : u ∈ Cx := hCx_cl.frontier_subset hu.1
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu.2
    have hφu_neg : φ u < 0 := lt_of_le_of_ne (hcone_bd u hu_cone).1
      fun h0 ↦ (fun h ↦ by simp [h] at hu_norm) ((hcone_bd u hu_cone).2.1 h0)
    let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ w - t • u ∈ Cx}
    have hT0 : (0 : ℝ) ∈ T := ⟨le_rfl, by simpa using interior_subset hw_int⟩
    have hT_bdd : BddAbove T := ⟨(-φ w) / (-φ u), fun t ht ↦ by
      have hle := (hcone_bd _ ht.2).1; rw [map_sub, map_smul, smul_eq_mul] at hle
      exact (le_div_iff₀ (neg_pos.mpr hφu_neg)).mpr (by linarith)⟩
    let t := sSup T
    have ht_pos : 0 < t := by
      obtain ⟨r, hr, hball⟩ := isOpen_iff.mp isOpen_interior w hw_int
      exact lt_of_lt_of_le (half_pos hr) (le_csSup hT_bdd ⟨(half_pos hr).le, interior_subset
        (hball (by rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (half_pos hr).le, hu_norm, mul_one]; linarith))⟩)
    have hw_mem : w - t • u ∈ Cx := (Set.ext_iff.mp hCx_cl.closure_eq _).mp
      (((by fun_prop : Continuous fun s : ℝ ↦ w - s • u).closure_preimage_subset Cx)
        (closure_mono (fun _ (hs : _ ∈ T) ↦ hs.2) (csSup_mem_closure ⟨0, hT0⟩ hT_bdd)))
    have hw_not_int : w - t • u ∉ interior Cx := fun hint ↦ by
      obtain ⟨ε, hε, hball⟩ := isOpen_iff.mp isOpen_interior (w - t • u) hint
      have hmem : t + ε / 2 ∈ T := ⟨by positivity, interior_subset (hball (by
        rw [mem_ball, dist_eq_norm, show w - (t + ε / 2) • u - (w - t • u) = (-(ε / 2)) • u by
          module, norm_smul, Real.norm_of_nonpos (by linarith), hu_norm, mul_one]; linarith))⟩
      linarith [le_csSup hT_bdd hmem, half_pos hε]
    let z := x + t • u; have hzx : z - x = t • u := by dsimp [z]; module
    refine ⟨z, (hmem_inter_iff z).mpr ⟨hzx ▸ (smul_mem_frontier_forwardVisualCone_iff ht_pos).mpr
      hu.1, hzx ▸ (Set.ext_iff.mp hCx_cl.frontier_eq _).mpr ⟨hw_mem, hw_not_int⟩⟩, ?_⟩
    rw [hzx, norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one, smul_smul,
      inv_mul_cancel₀ ht_pos.ne', one_smul]
  obtain ⟨e_g⟩ := graze_homeomorph_frontier_inter_sphere (by omega : 2 ≤ n) hK hx
  obtain ⟨e_S⟩ := radial_homeomorph_sphere (isCompact_of_isClosed_isBounded hS_cl hS_bdd)
    (fun z hz ↦ ⟨((hmem_inter_iff z).mp hz).1, hS_ne z hz⟩) hS_inj hS_surj
  exact ⟨e_g.trans e_S.symm⟩

/-- **Lemma 2 (``, Eq. ``)**: for a strictly convex body
$K \subseteq \mathbb{R}^n$ ($n \ge 3$), distinct exterior points $x, y \notin K$ with
`supportDoubleCone K y = p +ᵥ supportDoubleCone K x` have an embedded $(n - 2)$-sphere
intersection `supportDoubleCone K x ∩ supportDoubleCone K y` symmetric about `midpoint ℝ x y`,
with reflection across `midpoint ℝ x y` sending `supportDoubleCone K x` onto
`supportDoubleCone K y`. -/
theorem lemma_two_cone_inter_embedded_sphere {n : ℕ} (hn : 3 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    {x y p : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) (hy : y ∉ K) (hyx : y ≠ x)
    (hC : supportDoubleCone K y = p +ᵥ supportDoubleCone K x) :
    IsEmbeddedSphereOfDim (n - 1) (supportDoubleCone K x ∩ supportDoubleCone K y) ∧
      IsSymmetricAbout (midpoint ℝ x y) (supportDoubleCone K x ∩ supportDoubleCone K y) ∧
      ((fun z ↦ (x + y) - z) '' supportDoubleCone K x = supportDoubleCone K y) ∧
      (midpoint ℝ x y = 0 → -supportDoubleCone K x = supportDoubleCone K y) := by
  obtain ⟨e_gr⟩ := graze_homeomorph_supportDoubleCone_inter hn hK hx hy hyx hC
  obtain ⟨e_sp⟩ := isEmbeddedSphereOfDim_iff_nonempty_homeomorph.mp
    (isEmbeddedSphereOfDim_graze (by omega : 2 ≤ n) hK hx)
  have hrefl := supportDoubleCone_eq_reflection_of_eq_vadd hn hK.isConvexBody hx hy hyx hC
  have hsym : IsSymmetricAbout (midpoint ℝ x y)
      (supportDoubleCone K x ∩ supportDoubleCone K y) := by
    rw [isSymmetricAbout_iff_forall]; rintro z ⟨hzx, hzy⟩
    have h2m : 2 • midpoint ℝ x y - z = (x + y) - z := by rw [midpoint_eq_smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_smul]; norm_num
    rw [h2m]; refine ⟨?_, hrefl.1 ▸ ⟨z, hzx, rfl⟩⟩
    rw [← hrefl.1] at hzy; obtain ⟨w, hw, hwz⟩ := hzy; simpa [← hwz] using hw
  refine ⟨isEmbeddedSphereOfDim_iff_nonempty_homeomorph.mpr ⟨e_sp.trans e_gr⟩, hsym, hrefl.1,
    fun hmid ↦ hrefl.2
      (by simpa [midpoint_eq_smul_add, smul_smul] using congrArg ((2 : ℝ) • ·) hmid)⟩

/-- **Formalization note 2 (`` counterexample)**: without the hypothesis $y \ne x$,
Lemma 2 (``) is false for $K = \overline{B}_1(0) \subset \mathbb{R}^3$,
$L = 2\mathbb{S}^2$, $x = y = (2, 0, 0)$, and $p = 0$. -/
theorem not_unrepaired_lemma_two :
    ∃ K L : Set (EuclideanSpace ℝ (Fin 3)), ∃ x y p : EuclideanSpace ℝ (Fin 3),
      IsStrictlyConvexBody K ∧ IsEmbeddedSphereOfDim 3 L ∧ K ⊆ TauCeti.filledHull L \ L ∧
      x ∈ L ∧ y ∈ L ∧ supportDoubleCone K y = p +ᵥ supportDoubleCone K x ∧
      ¬ IsEmbeddedSphereOfDim 2 (supportDoubleCone K x ∩ supportDoubleCone K y) := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 1
  let L : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 2
  let x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 2
  have hKL : K ⊆ TauCeti.filledHull L \ L :=
    (enclosure_sphere 0 zero_lt_two).symm ▸ closedBall_subset_ball (by norm_num)
  have hxL : x ∈ L := by simp [L, x, PiLp.norm_single]
  have hxK : x ∉ K := fun hx ↦ (hKL hx).2 hxL
  have hK : IsStrictlyConvexBody K := isStrictlyConvexBody_closedBall 0 zero_lt_one
  refine ⟨K, L, x, x, 0, hK, isEmbeddedSphereOfDim_sphere 0 zero_lt_two, hKL, hxL, hxL,
    (zero_vadd _ _).symm, fun hEmb ↦ ?_⟩
  rw [inter_self] at hEmb; obtain ⟨R, hR⟩ := hEmb.isBounded.subset_closedBall x
  obtain ⟨k, hk⟩ := (isEmbeddedSphereOfDim_graze (by omega : 2 ≤ 3) hK hxK).nonempty (by omega)
  have hkx_pos : 0 < ‖k - x‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_graze hK.isConvexBody.isClosed hxK hk))
  let t := (max R 0 + 1) / ‖k - x‖
  have hmem_aff : x + t • (k - x) ∈ (affineSpan ℝ ({x, k} : Set _) : Set _) :=
    SetLike.mem_coe.mpr (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
      ⟨t, by rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]⟩)
  have hle := mem_closedBall.mp
    (hR (affineSpan_subset_supportDoubleCone (mem_graze_iff.mp hk).1 hmem_aff))
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ hkx_pos.ne'] at hle; linarith [le_max_left R 0]

/-! ### 3. Partner continuity and continuity of graze diameter -/

private lemma tendsto_of_dist_lt_one_div {E : Type*} [PseudoMetricSpace E] {x : ℕ → E} {x₀ : E}
    (hx : ∀ m : ℕ, dist (x m) x₀ < 1 / ((m : ℝ) + 1)) : Filter.Tendsto x Filter.atTop (𝓝 x₀) :=
  Metric.tendsto_atTop.mpr fun _ hε ↦ let ⟨N, hN⟩ := exists_nat_one_div_lt hε
    ⟨N, fun _ hm ↦ (hx _).trans_le (le_trans (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hm)) hN.le)⟩

private lemma mem_forwardVisualCone_of_tendsto {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsConvexBody K) {z w : ℕ → EuclideanSpace ℝ (Fin n)}
    {x v : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) (hz : Filter.Tendsto z Filter.atTop (𝓝 x))
    (hw : Filter.Tendsto w Filter.atTop (𝓝 v))
    (hmem : ∀ m : ℕ, w m ∈ forwardVisualCone K (z m)) : v ∈ forwardVisualCone K x := by
  obtain ⟨a₀, ha₀K, ha₀_min⟩ := hK.isCompact.exists_isMinOn hK.nonempty
    (by fun_prop : ContinuousOn (fun a ↦ ‖a - x‖) K)
  have hd_pos : 0 < ‖a₀ - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq ↦ hx (hEq ▸ ha₀K))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hz (‖a₀ - x‖ / 2) (half_pos hd_pos)
  obtain ⟨C, hC⟩ := (hw.cauchySeq.isBounded_range).subset_closedBall 0
  let B := 2 * (max C 0 + 1) / ‖a₀ - x‖
  have hpair : ∀ m : ℕ, N₁ ≤ m → ∃ t ∈ Icc (0 : ℝ) B, ∃ a ∈ K, w m = t • (a - z m) :=
    fun m hm ↦ by
      obtain ⟨t, ht, a, haK, hwa⟩ := mem_forwardVisualCone_iff.mp (hmem m)
      have hzx : ‖z m - x‖ < ‖a₀ - x‖ / 2 := by simpa [dist_eq_norm] using hN₁ m hm
      have haz : ‖a₀ - x‖ / 2 ≤ ‖a - z m‖ := by
        have h1 : ‖a₀ - x‖ ≤ ‖a - x‖ := ha₀_min haK
        have h2 := norm_add_le (a - z m) (z m - x); rw [sub_add_sub_cancel] at h2; linarith
      have hwm_bd : ‖w m‖ ≤ max C 0 + 1 := (dist_zero_right (w m) ▸
        mem_closedBall.mp (hC (mem_range_self m))).trans (by linarith [le_max_left C 0])
      have htn : t * (‖a₀ - x‖ / 2) ≤ ‖w m‖ := by
        rw [hwa, norm_smul, Real.norm_of_nonneg ht]; exact mul_le_mul_of_nonneg_left haz ht
      exact ⟨t, ⟨ht, (le_div_iff₀ hd_pos).mpr (by
        linarith [show t * ‖a₀ - x‖ = 2 * (t * (‖a₀ - x‖ / 2)) by ring])⟩, a, haK, hwa⟩
  choose t ht_mem a ha_K hP_eq using fun m : ℕ ↦ hpair (N₁ + m) (Nat.le_add_right N₁ m)
  obtain ⟨s, ⟨hs0, _⟩, φ₁, hφ₁, hs_tend⟩ := isCompact_Icc.tendsto_subseq ht_mem
  obtain ⟨a', ha'K, φ₂, hφ₂, ha_tend⟩ := hK.isCompact.tendsto_subseq fun m ↦ ha_K (φ₁ m)
  have hshift : Filter.Tendsto (fun m ↦ N₁ + (φ₁ ∘ φ₂) m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun m ↦ Nat.le_add_left _ N₁) (hφ₁.comp hφ₂).tendsto_atTop
  exact mem_forwardVisualCone_iff.mpr ⟨s, hs0, a', ha'K, tendsto_nhds_unique (hw.comp hshift)
    (((hs_tend.comp hφ₂.tendsto_atTop).smul (ha_tend.sub (hz.comp hshift))).congr'
      (Filter.Eventually.of_forall fun m ↦ (hP_eq ((φ₁ ∘ φ₂) m)).symm))⟩

/-- **Partner continuity**: for a convex body $K \subseteq \mathrm{filledHull}(L) \setminus L$
enclosed by an embedded $(n - 1)$-sphere $L \subseteq \mathbb{R}^n$ ($n \ge 3$), any selector
$f : L \to L$ choosing a distinct partner $f(x) \ne x$ with
`supportDoubleCone K (f x) = p +ᵥ supportDoubleCone K x` is continuous on $L$. -/
theorem continuousOn_partner_of_forall_exists {n : ℕ} (hn : 3 ≤ n)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K)
    (hL : IsEmbeddedSphereOfDim n L) (hKL : K ⊆ TauCeti.filledHull L \ L)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ x ∈ L, f x ∈ L ∧ f x ≠ x ∧
      ∃ p : EuclideanSpace ℝ (Fin n), supportDoubleCone K (f x) = p +ᵥ supportDoubleCone K x) :
    ContinuousOn f L := by
  intro x₀ hx₀; refine hL.isCompact.tendsto_nhds_of_unique_mapClusterPt
    (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz ↦ (hf z hz).1) ?_
  intro y' hy'L hy'_cl; have hkK : ∀ {p}, p ∈ L → p ∉ K := fun hp hmem ↦ (hKL hmem).2 hp
  have hseq : ∀ m : ℕ, ∃ z ∈ L,
      dist z x₀ < 1 / ((m : ℝ) + 1) ∧ dist (f z) y' < 1 / ((m : ℝ) + 1) := fun m ↦
    let hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    let ⟨z, hfz, hzL, hzx⟩ := ((mapClusterPt_iff_frequently.mp hy'_cl _
      (ball_mem_nhds y' hm)).and_eventually (eventually_mem_nhdsWithin.and
        (nhdsWithin_le_nhds (ball_mem_nhds x₀ hm)))).exists
    ⟨z, hzL, mem_ball.mp hzx, mem_ball.mp hfz⟩
  choose z hzL hzx hfz using hseq
  have hz_tend := tendsto_of_dist_lt_one_div hzx
  have hfz_tend := tendsto_of_dist_lt_one_div hfz
  have hcone_z : ∀ m : ℕ, forwardVisualCone K (f (z m)) = -forwardVisualCone K (z m) := fun m ↦
    let ⟨_, hp⟩ := (hf (z m) (hzL m)).2.2
    forwardVisualCone_eq_neg_of_supportDoubleCone_eq_vadd hn hK
      (hkK (hzL m)) (hkK (hf (z m) (hzL m)).1) (hf (z m) (hzL m)).2.1 hp
  have hcone_y' : forwardVisualCone K y' = -forwardVisualCone K x₀ := by
    ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · obtain ⟨t, ht, k, hk, rfl⟩ := mem_forwardVisualCone_iff.mp hv
      exact mem_neg.mpr (mem_forwardVisualCone_of_tendsto hK (hkK hx₀) hz_tend
        (((tendsto_const_nhds.sub hfz_tend).const_smul t).neg) fun m ↦ by
          rw [← neg_mem_neg, neg_neg, ← hcone_z m]
          exact mem_forwardVisualCone_iff.mpr ⟨t, ht, k, hk, rfl⟩)
    · obtain ⟨t, ht, k, hk, hEq⟩ := mem_forwardVisualCone_iff.mp (mem_neg.mp hv)
      exact mem_forwardVisualCone_of_tendsto hK (hkK hy'L) hfz_tend ((show v = -(t • (k - x₀))
        by rw [← hEq, neg_neg]) ▸ ((tendsto_const_nhds.sub hz_tend).const_smul t).neg)
        fun m ↦ by
          rw [hcone_z m, mem_neg, neg_neg]
          exact mem_forwardVisualCone_iff.mpr ⟨t, ht, k, hk, rfl⟩
  obtain ⟨_, hp₀⟩ := (hf x₀ hx₀).2.2
  exact eq_of_forwardVisualCone_eq (by rw [finrank_euclideanSpace_fin]; omega) hK
    (hkK (hf x₀ hx₀).1) (hcone_y'.trans (forwardVisualCone_eq_neg_of_supportDoubleCone_eq_vadd
      hn hK (hkK hx₀) (hkK (hf x₀ hx₀).1) (hf x₀ hx₀).2.1 hp₀).symm)

private lemma eventually_graze_upper_semicontinuous {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∉ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∀ a ∈ graze K x, ∃ b ∈ graze K x₀, dist a b < ε := by
  by_contra hnot; have hfreq : ∃ᶠ x in 𝓝 x₀, ∃ a ∈ graze K x, ∀ b ∈ graze K x₀, ε ≤ dist a b :=
    (Filter.not_eventually.mp hnot).mono fun _ hx ↦ by push Not at hx; exact hx
  have hstep : ∀ m : ℕ, ∃ x ∈ Kᶜ ∩ ball x₀ (1 / ((m : ℝ) + 1)),
      ∃ a ∈ graze K x, ∀ b ∈ graze K x₀, ε ≤ dist a b := fun m ↦
    let ⟨x, hx1, hx2⟩ := (hfreq.and_eventually (Filter.inter_mem
      (hK.isClosed.isOpen_compl.mem_nhds hx₀) (ball_mem_nhds x₀ (by positivity)))).exists
    ⟨x, hx2, hx1⟩
  choose x hx_in a ha_gr ha_far using hstep
  choose u hu_sph hu_le hu_eq using fun m ↦
    ((mem_graze_iff_exists_supporting_unit hn hK (hx_in m).1).mp (ha_gr m)).2
  obtain ⟨a', ha'K, φ₁, hφ₁, ha_sub⟩ := hK.isCompact.tendsto_subseq
    fun m ↦ hK.isClosed.frontier_subset (mem_graze_iff.mp (ha_gr m)).2
  obtain ⟨u', hu'_sph, φ₂, hφ₂, hu_tend⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq (fun m ↦ hu_sph (φ₁ m))
  let φ := φ₁ ∘ φ₂
  have ha_tend := ha_sub.comp hφ₂.tendsto_atTop
  have hx_sub := (tendsto_of_dist_lt_one_div fun m ↦ mem_ball.mp (hx_in m).2).comp
    (hφ₁.comp hφ₂).tendsto_atTop
  have ha'_gr : a' ∈ graze K x₀ := (mem_graze_iff_exists_supporting_unit hn hK hx₀).mpr ⟨ha'K, u',
    hu'_sph, fun z hz ↦ le_of_tendsto_of_tendsto (hu_tend.inner tendsto_const_nhds)
      (hu_tend.inner ha_tend) (Filter.Eventually.of_forall fun m ↦ hu_le (φ m) z hz),
    tendsto_nhds_unique (hu_tend.inner hx_sub)
      ((hu_tend.inner ha_tend).congr fun m ↦ (hu_eq (φ m)).symm)⟩
  have hdist_ge : ε ≤ 0 := dist_self a' ▸ ge_of_tendsto (ha_tend.dist tendsto_const_nhds)
    (Filter.Eventually.of_forall fun m ↦ ha_far (φ m) a' ha'_gr)
  linarith

private lemma eventually_graze_lower_point {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    {x₀ k₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∉ K) (hk₀ : k₀ ∈ graze K x₀)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ x in 𝓝 x₀, ∃ k ∈ graze K x, dist k k₀ < η := by
  obtain ⟨hk₀K, u₀, hu₀_sph, hu₀_le, hu₀_eq⟩ :=
    (mem_graze_iff_exists_supporting_unit hn hK.isConvexBody hx₀).mp hk₀
  have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀_sph
  have hk₀_eq : k₀ = contactPoint K hK u₀ := eq_contactPoint_of_mem_supportingHyperplane hK
    (fun h0 ↦ by simp [h0] at hu₀_norm) hu₀_le hk₀K rfl
  let v := x₀ - k₀
  have hv_pos : 0 < ‖v‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_graze hK.isConvexBody.isClosed hx₀ hk₀).symm)
  have hu₀_v : ⟪u₀, v⟫ = 0 := by dsimp [v]; rw [inner_sub_right, hu₀_eq, sub_self]
  let u : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ u₀ + t • v
  have hu_ne : ∀ t : ℝ, u t ≠ 0 := fun t h0 ↦ by
    have h1 : ⟪u₀, u t⟫ = 1 := by dsimp [u]; rw [inner_add_right, real_inner_smul_right, hu₀_v,
      mul_zero, add_zero, real_inner_self_eq_norm_sq, hu₀_norm, one_pow]
    rw [h0, inner_zero_right] at h1; norm_num at h1
  let k : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ contactPoint K hK (u t)
  have hk_cont : Continuous k :=
    (continuousOn_contactPoint hK).comp_continuous (by fun_prop) hu_ne
  have hk_zero : k 0 = k₀ := by dsimp [k, u]; simpa using hk₀_eq.symm
  let S₁ : Set ℝ := {t : ℝ | 0 < ⟪v, x₀ - k t⟫ ∧ dist (k t) k₀ < η}
  have hS₁_open : IsOpen S₁ :=
    (isOpen_Ioi.preimage (by fun_prop : Continuous fun t : ℝ ↦ ⟪v, x₀ - k t⟫)).inter
      (isOpen_Iio.preimage (by fun_prop : Continuous fun t : ℝ ↦ dist (k t) k₀))
  have h0_S₁ : (0 : ℝ) ∈ S₁ :=
    ⟨by rw [hk_zero, show x₀ - k₀ = v from rfl, real_inner_self_eq_norm_sq]; positivity,
     by simpa [hk_zero] using hη⟩
  obtain ⟨t₀, ht₀_pos, ht₀_ball⟩ := isOpen_iff.mp hS₁_open 0 h0_S₁
  have ht₀_half_Icc : Icc (-(t₀ / 2)) (t₀ / 2) ⊆ S₁ := fun t ht ↦ ht₀_ball (by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ht.1, ht.2])
  let t₁ := t₀ / 2; have ht₁_pos : 0 < t₁ := half_pos ht₀_pos
  have hf_neg : ⟪u (-t₁), x₀ - k (-t₁)⟫ < 0 := by
    have h1 : ⟪u (-t₁), x₀ - k (-t₁)⟫ ≤ ⟪u (-t₁), x₀ - k₀⟫ := by
      rw [inner_sub_right, inner_sub_right]
      linarith [inner_le_contactPoint hK (u (-t₁)) k₀ hk₀K]
    have h2 : ⟪u (-t₁), x₀ - k₀⟫ = (-t₁) * ‖v‖ ^ 2 := by
      change ⟪u₀ + (-t₁) • v, v⟫ = _
      rw [inner_add_left, real_inner_smul_left, hu₀_v, zero_add, real_inner_self_eq_norm_sq]
    linarith [mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht₁_pos) (sq_pos_of_pos hv_pos)]
  have hf_pos : 0 < ⟪u t₁, x₀ - k t₁⟫ := by
    have h0 : 0 ≤ ⟪u₀, x₀ - k t₁⟫ := by
      rw [inner_sub_right, hu₀_eq]; linarith [hu₀_le (k t₁) (contactPoint_mem hK (u t₁))]
    rw [show u t₁ = u₀ + t₁ • v from rfl, inner_add_left, real_inner_smul_left]
    linarith [mul_pos ht₁_pos (ht₀_half_Icc ⟨by linarith, le_rfl⟩).1]
  have hg_cont (s : ℝ) : Continuous fun x ↦ ⟪u s, x - k s⟫ := by fun_prop
  filter_upwards [hK.isConvexBody.isClosed.isOpen_compl.mem_nhds hx₀,
    (isOpen_Iio.preimage (hg_cont (-t₁))).mem_nhds hf_neg,
    (isOpen_Ioi.preimage (hg_cont t₁)).mem_nhds hf_pos] with x hxK hx_neg hx_pos
  obtain ⟨t, ht_Icc, ht_eq⟩ := intermediate_value_Icc (by linarith : -t₁ ≤ t₁)
    ((by fun_prop : Continuous u).inner (continuous_const.sub hk_cont)).continuousOn
    ⟨hx_neg.le, hx_pos.le⟩
  refine ⟨k t, (mem_graze_iff_exists_supporting_unit hn hK.isConvexBody hxK).mpr
    ⟨contactPoint_mem hK (u t), ‖u t‖⁻¹ • u t,
      mem_sphere_zero_iff_norm.mpr (norm_inv_smul (norm_pos_iff.mpr (hu_ne t))),
      fun z hz ↦ ?_, ?_⟩, (ht₀_half_Icc ht_Icc).2⟩
  · rw [real_inner_smul_left, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (inner_le_contactPoint hK (u t) z hz)
      (inv_nonneg.mpr (norm_nonneg _))
  · have h0 : ⟪u t, x - k t⟫ = 0 := ht_eq; rw [inner_sub_right, sub_eq_zero] at h0
    rw [real_inner_smul_left, real_inner_smul_left, h0]

/-- Continuity of the graze diameter $x \mapsto \mathrm{diam}(\Omega_x)$ along a set $L$
enclosing a strictly convex body $K \subseteq \mathbb{R}^n$ ($n \ge 2$). -/
theorem continuousOn_diam_graze {n : ℕ} (hn : 2 ≤ n)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    (hKL : K ⊆ TauCeti.filledHull L \ L) :
    ContinuousOn (fun x ↦ Metric.diam (graze K x)) L := by
  intro x₀ hx₀; refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let η := ε / 3; have hη : 0 < η := by positivity
  have hx₀K : x₀ ∉ K := fun hx ↦ (hKL hx).2 hx₀
  have h_upper : ∀ᶠ x in 𝓝[L] x₀, ∀ a ∈ graze K x, ∃ b ∈ graze K x₀, dist a b < η :=
    nhdsWithin_le_nhds (eventually_graze_upper_semicontinuous hn hK.isConvexBody hx₀K hη)
  have hsp₀ := isEmbeddedSphereOfDim_graze hn hK hx₀K
  obtain ⟨F, hF_sub⟩ := hsp₀.isCompact.elim_finite_subcover
    (fun b : graze K x₀ ↦ ball b.1 (η / 2))
    (fun _ ↦ isOpen_ball) (fun b hb ↦ mem_iUnion.mpr ⟨⟨b, hb⟩, mem_ball_self (by positivity)⟩)
  have hfin : ∀ᶠ x in 𝓝[L] x₀, ∀ b ∈ F, ∃ a ∈ graze K x, dist a b.1 < η / 2 :=
    (Filter.eventually_all_finset F).mpr fun b _ ↦
      nhdsWithin_le_nhds (eventually_graze_lower_point hn hK hx₀K b.2 (half_pos hη))
  filter_upwards [h_upper, hfin, eventually_mem_nhdsWithin] with x hup hlo hxL
  have hle_of : ∀ {A B : Set (EuclideanSpace ℝ (Fin n))}, Bornology.IsBounded B →
      (∀ a ∈ A, ∃ b ∈ B, dist a b < η) → Metric.diam A ≤ Metric.diam B + 2 * η :=
    fun hB hsub ↦ diam_le_of_forall_dist_le (by positivity) fun a₁ ha₁ a₂ ha₂ ↦ by
      obtain ⟨b₁, hb₁, h1⟩ := hsub a₁ ha₁; obtain ⟨b₂, hb₂, h2⟩ := hsub a₂ ha₂
      rw [dist_comm a₂ b₂] at h2
      linarith [dist_le_diam_of_mem hB hb₁ hb₂, dist_triangle a₁ b₁ b₂, dist_triangle a₁ b₂ a₂]
  have hle1 := hle_of hsp₀.isBounded hup
  have hle2 := hle_of (isEmbeddedSphereOfDim_graze hn hK fun hx ↦ (hKL hx).2 hxL).isBounded
    fun b hb ↦ by
      obtain ⟨b', hb'F, hbb'⟩ := mem_iUnion₂.mp (hF_sub hb)
      obtain ⟨a, ha, hab'⟩ := hlo b' hb'F
      exact ⟨a, ha, lt_of_le_of_lt (dist_triangle b b'.1 a)
        (by rw [dist_comm b'.1 a]; linarith [mem_ball.mp hbb'])⟩
  rw [Real.dist_eq, abs_lt]; dsimp [η] at hle1 hle2; constructor <;> linarith

end Papers.arxiv_2108_01732
