module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreenivas Gollapudi, Guru Guruganesh,
   Kostas Kollias, Pasin Manurangsi, Renato Paes Leme, Jon Schneider, "Contextual
   Recommendations and Low-Regret Cutting-Plane Algorithms", arXiv:2106.04819 (v1),
   https://arxiv.org/abs/2106.04819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.ApproximateGrunbaum
public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.NonSymmetricJohn
public import PaperLib.Geometry.Convex.OrthogonalGroup
public import Papers.arxiv_2106_04819.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Convex Geometry Prerequisites and John Ellipsoid Center

This module formalizes the convex-geometric lemmas, John ellipsoid halfspace ratio, and subspace
John-ellipsoid center construction from Sreenivas Gollapudi, Guru Guruganesh, Kostas Kollias,
Pasin Manurangsi, Renato Paes Leme, and Jon Schneider, *Contextual Recommendations and Low-Regret
Cutting-Plane Algorithms* (`arXiv:2106.04819v1`), on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `Papers.arxiv_2106_04819.approx_grunbaum`: approximate Grünbaum halfspace volume bound.
- `Papers.arxiv_2106_04819.johns_theorem`: John's ellipsoid theorem (`q +ᵥ unitBall d ⊆ A '' K`
  and `A '' K ⊆ q +ᵥ ((d : ℝ) • unitBall d)` with `A.symm q ∈ K`).
- `Papers.arxiv_2106_04819.cone_section_volume_bound`: cone cross-section bound on the
  `r`-ball neighborhood of a hyperplane slice.
- `Papers.arxiv_2106_04819.john_ellipsoid_halfspace_ratio`: volume-ratio bound for a hyperplane
  through the center of the John ellipsoid.
- `Papers.arxiv_2106_04819.johnEllipsoidCenter`: center of the John ellipsoid of `K` within its
  affine span.

## Source correspondence

- `model.tex`:
  - `thm:approx_grunbaum` (`model.tex:62-66`): `approx_grunbaum`.
  - `thm:john` (`model.tex:71-73`): `johns_theorem`.
  - `lem:conelem` (`model.tex:100-103`): `cone_section_volume_bound`.
- `cutting_planes.tex`:
  - `lem:expdratio` (`cutting_planes.tex:12-36`): `john_ellipsoid_halfspace_ratio`.

## Formalization Notes

- In `model.tex:72` (`thm:john`), the source states `q ∈ K` alongside
  `q + B ⊆ A(K) ⊆ q + d B` and defines the John ellipsoid as `E = A⁻¹(q + B)` (`model.tex:75`).
  In the transformed coordinates `A(K)`, the center `q` satisfies `q ∈ q + B ⊆ A(K)`, i.e.,
  `A⁻¹(q) ∈ K` (whereas `q` itself lies in `A(K)` rather than `K` in general). `johns_theorem`
  records the corrected condition `A.symm q ∈ K`.
-/

public section

namespace Papers.arxiv_2106_04819

open MeasureTheory Set
open scoped InnerProductSpace Pointwise RealInnerProductSpace Topology

/-! ### 1. Convex geometry prerequisites (`thm:approx_grunbaum`, `thm:john`, `lem:conelem`) -/

section ConvexPrerequisites

/-- Nontriviality of `EuclideanSpace ℝ (Fin d)` when `1 ≤ d`. -/
theorem nontrivial_euclideanSpace_fin {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ ?_⟩⟩
  have h0 := congrFun (congrArg WithLp.ofLp h) ⟨0, by omega⟩; norm_num at h0

/-- Scaling the unit closed ball by `0 ≤ r` yields `Metric.closedBall 0 r`. -/
theorem smul_closedBall_eq_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) :
    r • Metric.closedBall (0 : E) 1 = Metric.closedBall (0 : E) r := by
  ext x; simp only [mem_smul_set, Metric.mem_closedBall, dist_zero_right]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [← hyx, norm_smul, Real.norm_of_nonneg hr]; exact mul_le_of_le_one_right hr hy
  · rcases hr.eq_or_lt with rfl | hr_pos
    · exact ⟨0, by norm_num, by simp [norm_le_zero_iff.mp hx]⟩
    · refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr_pos.ne' x⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr)]; exact (inv_mul_le_one₀ hr_pos).mpr hx

/-- Scaling `unitBall d` by `0 ≤ r` yields `Metric.closedBall 0 r`. -/
theorem smul_unitBall_eq_closedBall {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    r • unitBall d = Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
  rw [unitBall_def]; exact smul_closedBall_eq_closedBall hr

private lemma affineEquiv_apply_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : E ≃ᵃ[ℝ] E) (x : E) : e x = e.linear x + e 0 := by
  simpa [vadd_eq_add] using e.map_vadd (0 : E) x

/-- Approximate Grünbaum halfspace volume ratio bound (`thm:approx_grunbaum`, `model.tex:62-66`):
for a convex body `K ⊆ EuclideanSpace ℝ (Fin d)` (`1 ≤ d`), unit direction `u ∈ unitSphere d`,
centroid `c = Convex.centroid K`, and offset `t ≥ 0`, the halfspace `H₊ = {x | t ≤ ⟪u, x - c⟫_ℝ}`
captures at least `Real.exp (-1) - 2 * t * (d + 1) / Convex.width K u` of the volume of `K`. -/
theorem approx_grunbaum {d : ℕ} (hd : 1 ≤ d) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Convex.IsConvexBody K) {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ unitSphere d)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-1) - 2 * t * ((d : ℝ) + 1) / Convex.width K u ≤
      volume.real (K ∩ {x | t ≤ ⟪u, x - Convex.centroid K⟫_ℝ}) / volume.real K := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin hd
  simpa only [finrank_euclideanSpace_fin] using
    Convex.approx_grunbaum_halfspace_volume_ratio hK (mem_unitSphere_iff.mp hu) ht

/-- John's ellipsoid theorem (`thm:john`, `model.tex:71-73`): every full-dimensional convex body
`K ⊆ EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) admits a point `q` and a linear equivalence `A` such
that `A.symm q ∈ K`, `q +ᵥ unitBall d ⊆ A '' K`, and `A '' K ⊆ q +ᵥ ((d : ℝ) • unitBall d)`. -/
theorem johns_theorem {d : ℕ} (hd : 1 ≤ d) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Convex.IsConvexBody K) :
    ∃ (q : EuclideanSpace ℝ (Fin d))
      (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)),
      A.symm q ∈ K ∧
      q +ᵥ unitBall d ⊆ A '' K ∧
      A '' K ⊆ q +ᵥ ((d : ℝ) • unitBall d) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin hd
  obtain ⟨e, h_in, h_out, _⟩ :=
    Convex.exists_affineEquiv_john_ellipsoid hK.convex hK.isCompact hK.nonempty_interior
  rw [finrank_euclideanSpace_fin] at h_out
  let A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := e.linear
  let q : EuclideanSpace ℝ (Fin d) := -e 0
  have he_eq (x : EuclideanSpace ℝ (Fin d)) : A x = q +ᵥ e x := by
    change e.linear x = -e 0 + e x; rw [affineEquiv_apply_eq e x]; abel
  have hq_in : q +ᵥ unitBall d ⊆ A '' K := by
    rintro _ ⟨y, hy, rfl⟩; rw [unitBall_def] at hy
    obtain ⟨x, hxK, hxy⟩ := h_in hy; exact ⟨x, hxK, by rw [he_eq x, hxy]⟩
  have hq_out : A '' K ⊆ q +ᵥ ((d : ℝ) • unitBall d) := by
    rintro _ ⟨x, hxK, rfl⟩; refine ⟨e x, ?_, (he_eq x).symm⟩
    rw [smul_unitBall_eq_closedBall (Nat.cast_nonneg d)]; exact h_out ⟨x, hxK, rfl⟩
  have hq_mem : A.symm q ∈ K := by
    have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitBall d := by simp [unitBall_def]
    obtain ⟨x, hxK, hxq⟩ :=
      hq_in (Set.mem_vadd_set.mpr ⟨0, h0_mem, (vadd_eq_add q 0).trans (add_zero q)⟩)
    have hsymm : A.symm q = x := by rw [← hxq, LinearEquiv.symm_apply_apply]
    rwa [hsymm]
  exact ⟨q, A, hq_mem, hq_in, hq_out⟩

/-- Cone cross-section bound (`lem:conelem`, `model.tex:100-103`): for a full-dimensional convex
body `K ⊆ EuclideanSpace ℝ (Fin d)` (`1 ≤ d`), unit vector `u ∈ unitSphere d`, hyperplane height
`b : ℝ`, and `0 ≤ r`, the `r`-ball neighborhood of `K ∩ {w | ⟪w, u⟫_ℝ = b}` has volume at most
`(2 * r * d / Convex.width K u) * volume.real (K + r • unitBall d)`. -/
theorem cone_section_volume_bound {d : ℕ} (hd : 1 ≤ d) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Convex.IsConvexBody K) {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ unitSphere d)
    (b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real ((K ∩ {w | ⟪w, u⟫_ℝ = b}) + r • unitBall d) ≤
      (2 * r * (d : ℝ) / Convex.width K u) * volume.real (K + r • unitBall d) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin hd
  simpa only [unitBall_def, finrank_euclideanSpace_fin] using
    Convex.volumeReal_inter_hyperplane_add_closedBall_le hK (mem_unitSphere_iff.mp hu) b hr

end ConvexPrerequisites

/-! ### 2. John ellipsoid halfspace volume ratio (`lem:expdratio`, `cutting_planes.tex:12-36`) -/

section JohnHalfspaceRatio

/-- General finite-dimensional inner-product-space version of `lem:expdratio`. -/
theorem john_ellipsoid_halfspace_ratio_in_space {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hn : 1 ≤ Module.finrank ℝ E) {K : Set E} {q : E} {A : E ≃ₗ[ℝ] E}
    (hq_inner : q +ᵥ Metric.closedBall (0 : E) 1 ⊆ A '' K)
    (hq_outer : A '' K ⊆ q +ᵥ ((Module.finrank ℝ E : ℝ) • Metric.closedBall (0 : E) 1))
    (v : E) {r : ℝ} (hr : 0 ≤ r) :
    let c : E := A.symm q
    let K_pos : Set E := K ∩ {x | 0 ≤ ⟪v, x - c⟫_ℝ}
    let K_neg : Set E := K ∩ {x | ⟪v, x - c⟫_ℝ ≤ 0}
    volume.real (K_pos + r • Metric.closedBall (0 : E) 1) ≤
      (1 - 1 / (10 * (Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E)) *
        (volume.real (K_pos + r • Metric.closedBall (0 : E) 1) +
          volume.real (K_neg + r • Metric.closedBall (0 : E) 1)) := by
  intro c K_pos K_neg; set n : ℕ := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let B : Set E := Metric.closedBall (0 : E) 1
  let L : Set E := A.symm '' B; let E0 : Set E := c +ᵥ L
  have hL_neg : -L = L := by
    ext x; simp only [L, B, mem_neg, mem_image, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨-y, by simpa using hy, by rw [map_neg, hyx, neg_neg]⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨-y, by simpa using hy, by rw [map_neg, hyx]⟩⟩
  have hE0_sub_K : E0 ⊆ K := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨x, hxK, hAx⟩ := hq_inner ⟨y, hy, rfl⟩; dsimp only at hAx
    have hxeq : c +ᵥ A.symm y = x := by
      dsimp only [c]
      rw [vadd_eq_add, ← map_add, ← vadd_eq_add, ← hAx, LinearEquiv.symm_apply_apply]
    change c +ᵥ A.symm y ∈ K; rwa [hxeq]
  have hK_sub_dE0 : K ⊆ c +ᵥ ((n : ℝ) • L) := by
    intro x hxK; obtain ⟨_, ⟨y, hy, rfl⟩, hAx⟩ := hq_outer ⟨x, hxK, rfl⟩; dsimp only at hAx
    refine ⟨(n : ℝ) • A.symm y, ⟨A.symm y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
    dsimp only [c]; rw [vadd_eq_add, ← map_smul, ← map_add, ← vadd_eq_add]
    rw [hAx, LinearEquiv.symm_apply_apply]
  let E_pos : Set E := E0 ∩ {x | 0 ≤ ⟪v, x - c⟫_ℝ}
  let E_neg : Set E := E0 ∩ {x | ⟪v, x - c⟫_ℝ ≤ 0}
  have hE0_union : E_pos ∪ E_neg = E0 := by
    ext x; simp only [E_pos, E_neg, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
      (le_total 0 ⟪v, x - c⟫_ℝ).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)⟩
  have hE_add_union : (E_pos + r • B) ∪ (E_neg + r • B) = E0 + r • B := by
    rw [← hE0_union, union_add]
  have hrefl_E : (c + c) +ᵥ (-E_neg) = E_pos := by
    ext z; simp only [E_neg, E_pos, E0, mem_vadd_set, mem_neg, mem_inter_iff, mem_ofPred_eq,
      vadd_eq_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, ⟨⟨u, hu, hux⟩, hxv⟩, rfl⟩
      have hx_eq : x = -(c + u) := by rw [hux, neg_neg]
      refine ⟨⟨-u, hL_neg ▸ neg_mem_neg.mpr hu, by rw [hx_eq]; abel⟩, ?_⟩
      have hdiff : c + c + x - c = -(-x - c) := by rw [hx_eq, hux]; abel
      rw [hdiff, inner_neg_right]; linarith
    · rintro ⟨⟨u, hu, huz⟩, hzv⟩
      refine ⟨z - (c + c), ⟨⟨-u, hL_neg ▸ neg_mem_neg.mpr hu, by rw [← huz]; abel⟩, ?_⟩,
        by abel⟩
      rw [show -(z - (c + c)) - c = -(z - c) by abel, inner_neg_right]; linarith
  have hB_neg : -B = B := by ext x; simp [B]
  have hrefl_ball : (c + c) +ᵥ (-(E_neg + r • B)) = E_pos + r • B := by
    calc (c + c) +ᵥ (-(E_neg + r • B))
        = (c + c) +ᵥ (-E_neg + -(r • B)) := by rw [neg_add]
      _ = ((c + c) +ᵥ (-E_neg)) + -(r • B) := (vadd_add_assoc (c + c) (-E_neg) (-(r • B))).symm
      _ = E_pos + r • (-B) := by
        rw [hrefl_E]; congr 1; ext x; simp [mem_neg, mem_smul_set]
      _ = E_pos + r • B := by rw [hB_neg]
  have hvol_E_symm : volume.real (E_pos + r • B) = volume.real (E_neg + r • B) := by
    rw [← hrefl_ball, measureReal_def, measure_vadd, ← measureReal_def, Convex.volumeReal_neg]
  have hL_comp : IsCompact L :=
    (isCompact_closedBall (0 : E) 1).image A.symm.toLinearMap.continuous_of_finiteDimensional
  have hE0_comp : IsCompact E0 := hL_comp.vadd c
  have hB_r_comp : IsCompact (r • B) := (isCompact_closedBall (0 : E) 1).smul r
  have hE_neg_comp : IsCompact (E_neg + r • B) :=
    (hE0_comp.inter_right (isClosed_le (continuous_const.inner (continuous_id.sub continuous_const))
      continuous_const)).add hB_r_comp
  have hE_pos_comp : IsCompact (E_pos + r • B) :=
    (hE0_comp.inter_right (isClosed_le continuous_const
      (continuous_const.inner (continuous_id.sub continuous_const)))).add hB_r_comp
  have hvol_E_half : volume.real (E0 + r • B) ≤ 2 * volume.real (E_neg + r • B) := by
    rw [← hE_add_union]
    have hpos_ne : volume (E_pos + r • B) ≠ ⊤ := (hE_pos_comp.measure_lt_top (μ := volume)).ne
    have hneg_ne : volume (E_neg + r • B) ≠ ⊤ := (hE_neg_comp.measure_lt_top (μ := volume)).ne
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hpos_ne, hneg_ne⟩)
      (measure_union_le (E_pos + r • B) (E_neg + r • B))
    rw [ENNReal.toReal_add hpos_ne hneg_ne] at hto
    change volume.real ((E_pos + r • B) ∪ (E_neg + r • B)) ≤
      volume.real (E_pos + r • B) + volume.real (E_neg + r • B) at hto; linarith
  have houter_comp : IsCompact ((c +ᵥ ((n : ℝ) • L)) + r • B) :=
    ((hL_comp.smul (n : ℝ)).vadd c).add hB_r_comp
  have hK_add_fin : volume (K + r • B) ≠ ⊤ :=
    ne_top_of_le_ne_top (houter_comp.measure_lt_top (μ := volume)).ne
      (measure_mono (add_subset_add_right hK_sub_dE0))
  have hK_neg_fin : volume (K_neg + r • B) ≠ ⊤ :=
    ne_top_of_le_ne_top hK_add_fin (measure_mono (add_subset_add_right inter_subset_left))
  have hE_neg_le_K_neg : volume.real (E_neg + r • B) ≤ volume.real (K_neg + r • B) :=
    ENNReal.toReal_mono hK_neg_fin
      (measure_mono (add_subset_add_right (inter_subset_inter_left _ hE0_sub_K)))
  have hK_pos_le_K : volume.real (K_pos + r • B) ≤ volume.real (K + r • B) :=
    ENNReal.toReal_mono hK_add_fin (measure_mono (add_subset_add_right inter_subset_left))
  have hK_add_sub : K + r • B ⊆ c +ᵥ ((n : ℝ) • (L + r • B)) := by
    rintro _ ⟨x, hxK, _, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨_, ⟨y, hyL, rfl⟩, hxc⟩ := hK_sub_dE0 hxK
    have hzr : (r / (n : ℝ)) • z ∈ r • B := by
      rw [smul_closedBall_eq_closedBall hr, Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr hn_pos.le)]
      have hz1 : ‖z‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hz
      have hmul : r / (n : ℝ) * ‖z‖ ≤ r / (n : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hz1 (div_nonneg hr hn_pos.le)
      have hrn_le : r / (n : ℝ) ≤ r := div_le_self hr (by exact_mod_cast hn); linarith
    refine ⟨(n : ℝ) • (y + (r / (n : ℝ)) • z),
      ⟨y + (r / (n : ℝ)) • z, ⟨y, hyL, (r / (n : ℝ)) • z, hzr, rfl⟩, rfl⟩, ?_⟩
    dsimp only at hxc ⊢; rw [← hxc, vadd_eq_add, vadd_eq_add, smul_add, smul_smul,
      mul_div_cancel₀ r hn_pos.ne']; abel
  have hvol_K_le_E0 : volume.real (K + r • B) ≤ (n : ℝ) ^ n * volume.real (E0 + r • B) := by
    have h1 : volume.real (K + r • B) ≤ volume.real (c +ᵥ ((n : ℝ) • (L + r • B))) :=
      ENNReal.toReal_mono (by
        rw [measure_vadd]; exact (((hL_comp.add hB_r_comp).smul (n : ℝ)).measure_lt_top
          (μ := volume)).ne) (measure_mono hK_add_sub)
    have h2 : volume.real (c +ᵥ ((n : ℝ) • (L + r • B))) =
        (n : ℝ) ^ n * volume.real (E0 + r • B) := by
      have hv1 : volume.real (c +ᵥ ((n : ℝ) • (L + r • B))) =
          volume.real ((n : ℝ) • (L + r • B)) := by
        rw [measureReal_def, measure_vadd, ← measureReal_def]
      have hv2 : volume.real (E0 + r • B) = volume.real (L + r • B) := by
        rw [vadd_add_assoc c L (r • B), measureReal_def, measure_vadd, ← measureReal_def]
      rw [hv1, hv2, Convex.volumeReal_smul_nonneg hn_pos.le]
    linarith
  have hpos_le_neg :
      volume.real (K_pos + r • B) ≤ 2 * (n : ℝ) ^ n * volume.real (K_neg + r • B) := by
    have h2 := mul_le_mul_of_nonneg_left
      (by linarith : volume.real (E0 + r • B) ≤ 2 * volume.real (K_neg + r • B))
      (pow_nonneg hn_pos.le n)
    linarith
  have hdn_ge : (1 : ℝ) ≤ (n : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hn)
  have hden_pos : (0 : ℝ) < 10 * (n : ℝ) ^ n := by positivity
  have hneg_nn : 0 ≤ volume.real (K_neg + r • B) := measureReal_nonneg
  have hstep : 1 / (10 * (n : ℝ) ^ n) *
      (volume.real (K_pos + r • B) + volume.real (K_neg + r • B)) ≤
      volume.real (K_neg + r • B) := by
    rw [one_div_mul_eq_div, div_le_iff₀ hden_pos]; nlinarith
  linarith [show (1 - 1 / (10 * (n : ℝ) ^ n)) *
      (volume.real (K_pos + r • B) + volume.real (K_neg + r • B)) =
      (volume.real (K_pos + r • B) + volume.real (K_neg + r • B)) -
      1 / (10 * (n : ℝ) ^ n) * (volume.real (K_pos + r • B) + volume.real (K_neg + r • B)) by ring]

/-- John ellipsoid halfspace volume ratio (`lem:expdratio`, `cutting_planes.tex:12-36`): if `q`
and `A` witness John's theorem for `K` (so `E = A.symm '' (q +ᵥ unitBall d)` is the John ellipsoid
with center `c = A.symm q`), and a hyperplane `{x | ⟪v, x - c⟫_ℝ = 0}` (`v ∈ unitSphere d`)
splits `K` into `K_pos = K ∩ {x | 0 ≤ ⟪v, x - c⟫_ℝ}` and `K_neg = K ∩ {x | ⟪v, x - c⟫_ℝ ≤ 0}`,
then for every `0 ≤ r`, `volume.real (K_pos + r • unitBall d)` is at most
`(1 - 1 / (10 * d ^ d)) * (volume.real (K_pos + r • unitBall d) +
volume.real (K_neg + r • unitBall d))`. -/
theorem john_ellipsoid_halfspace_ratio {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (_hK : Convex.IsConvexBody K)
    {q : EuclideanSpace ℝ (Fin d)}
    {A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hq_inner : q +ᵥ unitBall d ⊆ A '' K)
    (hq_outer : A '' K ⊆ q +ᵥ ((d : ℝ) • unitBall d))
    {v : EuclideanSpace ℝ (Fin d)} (_hv : v ∈ unitSphere d)
    {r : ℝ} (hr : 0 ≤ r) :
    let c : EuclideanSpace ℝ (Fin d) := A.symm q
    let K_pos : Set (EuclideanSpace ℝ (Fin d)) := K ∩ {x | 0 ≤ ⟪v, x - c⟫_ℝ}
    let K_neg : Set (EuclideanSpace ℝ (Fin d)) := K ∩ {x | ⟪v, x - c⟫_ℝ ≤ 0}
    volume.real (K_pos + r • unitBall d) ≤
      (1 - 1 / (10 * (d : ℝ) ^ d)) *
        (volume.real (K_pos + r • unitBall d) + volume.real (K_neg + r • unitBall d)) := by
  have hd' : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa only [finrank_euclideanSpace_fin] using hd
  rw [unitBall_def] at hq_inner hq_outer ⊢
  have h := john_ellipsoid_halfspace_ratio_in_space hd' hq_inner
    (by simpa only [finrank_euclideanSpace_fin] using hq_outer) v hr
  simpa only [finrank_euclideanSpace_fin] using h

end JohnHalfspaceRatio

/-! ### 3. Subspace John ellipsoid center -/

section SubspaceJohn

/-- Translate of `K ∩ (x₀ + W)` into a linear submodule `W ≤ E`. -/
def subspaceSet {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ E) (x₀ : E) (K : Set E) : Set W :=
  {y : W | x₀ + (y : E) ∈ K}

theorem subspaceSet_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ E) (x₀ : E) (K : Set E) :
    subspaceSet W x₀ K = {y : W | x₀ + (y : E) ∈ K} := by rfl

@[simp, grind =] theorem mem_subspaceSet_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {W : Submodule ℝ E} {x₀ : E} {K : Set E} {y : W} :
    y ∈ subspaceSet W x₀ K ↔ x₀ + (y : E) ∈ K := by rfl

/-- When `K` is nonempty, compact, and convex and `x₀ ∈ K`, `subspaceSet (vectorSpan ℝ K) x₀ K` is
a full-dimensional convex body inside `vectorSpan ℝ K`. -/
theorem isConvexBody_subspaceSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hKc : Convex ℝ K) (hKcp : IsCompact K)
    {x₀ : E} (hx₀ : x₀ ∈ K) :
    Convex.IsConvexBody (subspaceSet (vectorSpan ℝ K) x₀ K) := by
  let W := vectorSpan ℝ K
  have hconv : Convex ℝ (subspaceSet W x₀ K) := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    change x₀ + (a • (y₁ : E) + b • (y₂ : E)) ∈ K
    have heq : x₀ + (a • (y₁ : E) + b • (y₂ : E)) =
        a • (x₀ + (y₁ : E)) + b • (x₀ + (y₂ : E)) := by
      calc x₀ + (a • (y₁ : E) + b • (y₂ : E))
          = (a + b) • x₀ + (a • (y₁ : E) + b • (y₂ : E)) := by rw [hab, one_smul]
        _ = a • (x₀ + (y₁ : E)) + b • (x₀ + (y₂ : E)) := by rw [add_smul, smul_add, smul_add]; abel
    rw [heq]; exact hKc hy₁ hy₂ ha hb hab
  have hclosed : IsClosed (subspaceSet W x₀ K) :=
    hKcp.isClosed.preimage (continuous_const.add W.subtypeL.continuous)
  have hcomp : IsCompact (subspaceSet W x₀ K) := by
    obtain ⟨R, hR⟩ := hKcp.isBounded.subset_closedBall 0
    refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max R 0 + ‖x₀‖, fun y hy ↦ ?_⟩
    have hyR := hR hy; rw [Metric.mem_closedBall, dist_zero_right] at hyR
    have hx : ‖x₀ + (y : E)‖ ≤ max R 0 := hyR.trans (le_max_left R 0)
    calc ‖y‖ = ‖(x₀ + (y : E)) - x₀‖ := by simp
      _ ≤ ‖x₀ + (y : E)‖ + ‖x₀‖ := norm_sub_le _ _
      _ ≤ max R 0 + ‖x₀‖ := add_le_add_left hx _
  have h0_mem : (0 : W) ∈ subspaceSet W x₀ K := by change x₀ + (0 : E) ∈ K; simpa using hx₀
  have hspan_top : affineSpan ℝ (subspaceSet W x₀ K) = ⊤ := by
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0, subset_affineSpan ℝ _ h0_mem⟩,
      direction_affineSpan]
    apply Submodule.map_injective_of_injective (Submodule.subtype_injective W)
    have hvs : vectorSpan ℝ (subspaceSet W x₀ K) =
        Submodule.span ℝ (subspaceSet W x₀ K -ᵥ subspaceSet W x₀ K) := rfl
    rw [hvs, Submodule.map_span]
    have hvsub : W.subtype '' (subspaceSet W x₀ K -ᵥ subspaceSet W x₀ K) = K -ᵥ K := by
      ext z; simp only [mem_image, mem_vsub, Submodule.coe_subtype]
      refine ⟨fun ⟨_, ⟨y₁, hy₁, y₂, hy₂, rfl⟩, hyeq⟩ ↦
          ⟨x₀ + (y₁ : E), hy₁, x₀ + (y₂ : E), hy₂,
            by rw [← hyeq]; simp only [vsub_eq_sub, Submodule.coe_sub]; abel⟩,
        fun ⟨a, ha, b, hb, habe⟩ ↦ ?_⟩
      let y₁ : W := ⟨a - x₀, vsub_mem_vectorSpan ℝ ha hx₀⟩
      let y₂ : W := ⟨b - x₀, vsub_mem_vectorSpan ℝ hb hx₀⟩
      refine ⟨y₁ -ᵥ y₂, ⟨y₁, by change x₀ + (a - x₀) ∈ K; simpa using ha,
        y₂, by change x₀ + (b - x₀) ∈ K; simpa using hb, rfl⟩, ?_⟩
      rw [← habe]; simp only [vsub_eq_sub, Submodule.coe_sub, y₁, y₂]; abel
    rw [hvsub, Submodule.map_top W.subtype]; exact (Submodule.range_subtype W).symm
  exact ⟨hconv, hcomp, (Convex.interior_nonempty_iff_affineSpan_eq_top hconv).mpr hspan_top⟩

/-- Center of the John ellipsoid of `K` in `EuclideanSpace ℝ (Fin d)`. For any nonempty compact
convex set `K`, this selects `x₀ + c` where `c` is the center of the maximum-volume inscribed
ellipsoid of `K - x₀` inside `vectorSpan ℝ K` (and `x₀` when `K` is a singleton). -/
noncomputable def johnEllipsoidCenter {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : Convex ℝ K ∧ IsCompact K ∧ K.Nonempty then
    let x₀ := h.2.2.some
    if hnt : Nontrivial (vectorSpan ℝ K) then
      let hbody := isConvexBody_subspaceSet h.1 h.2.1 h.2.2.some_mem
      let e := Classical.choose
        (Convex.exists_affineEquiv_john_ellipsoid hbody.convex hbody.isCompact
          hbody.nonempty_interior)
      x₀ + ((e.symm 0 : vectorSpan ℝ K) : EuclideanSpace ℝ (Fin d))
    else x₀
  else 0

/-- For every nonempty compact convex `K`, `johnEllipsoidCenter K` lies in `K`. -/
theorem johnEllipsoidCenter_mem {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : Convex ℝ K) (hKcp : IsCompact K) (hKne : K.Nonempty) :
    johnEllipsoidCenter K ∈ K := by
  classical
  have h : Convex ℝ K ∧ IsCompact K ∧ K.Nonempty := ⟨hKc, hKcp, hKne⟩
  simp only [johnEllipsoidCenter]; rw [dite_eq_left h]
  split_ifs with hnt
  · set hbody := isConvexBody_subspaceSet h.1 h.2.1 h.2.2.some_mem
    have hex := Convex.exists_affineEquiv_john_ellipsoid hbody.convex hbody.isCompact
      hbody.nonempty_interior
    set e := Classical.choose hex
    obtain ⟨y, hy, hey⟩ := (Classical.choose_spec hex).1 (Metric.mem_closedBall_self zero_le_one)
    have hsymm : e.symm 0 = y := by rw [← hey, AffineEquiv.symm_apply_apply]
    rwa [hsymm]
  · exact h.2.2.some_mem

/-- Existence of linear John-position sandwiching around `johnEllipsoidCenter K` inside
`vectorSpan ℝ K`. -/
theorem exists_subspace_john_ellipsoid {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : Convex ℝ K) (hKcp : IsCompact K) (hKne : K.Nonempty)
    (hnt : Nontrivial (vectorSpan ℝ K)) :
    let W := vectorSpan ℝ K
    let x₀ := (⟨hKc, hKcp, hKne⟩ : Convex ℝ K ∧ IsCompact K ∧ K.Nonempty).2.2.some
    let K' := subspaceSet W x₀ K
    ∃ (c' : W) (A : W ≃ₗ[ℝ] W),
      (johnEllipsoidCenter K = x₀ + (c' : EuclideanSpace ℝ (Fin d))) ∧
      (A c' +ᵥ Metric.closedBall (0 : W) 1 ⊆ A '' K') ∧
      (A '' K' ⊆ A c' +ᵥ ((Module.finrank ℝ W : ℝ) • Metric.closedBall (0 : W) 1)) := by
  classical
  intro W x₀ K'
  have h : Convex ℝ K ∧ IsCompact K ∧ K.Nonempty := ⟨hKc, hKcp, hKne⟩
  set hbody := isConvexBody_subspaceSet h.1 h.2.1 h.2.2.some_mem
  have hex := Convex.exists_affineEquiv_john_ellipsoid hbody.convex hbody.isCompact
    hbody.nonempty_interior
  set e := Classical.choose hex
  obtain ⟨h_in, h_out, _⟩ := Classical.choose_spec hex
  have hmap0 : e.linear (e.symm 0) + e 0 = 0 := by
    rw [← affineEquiv_apply_eq e (e.symm 0), e.apply_symm_apply]
  refine ⟨e.symm 0, e.linear, ?_, ?_, ?_⟩
  · simp only [johnEllipsoidCenter]; rw [dite_eq_left h, dite_eq_left hnt]
  · rintro _ ⟨y, hy, rfl⟩; obtain ⟨z, hzK', hez⟩ := h_in hy; refine ⟨z, hzK', ?_⟩
    change e.linear z = e.linear (e.symm 0) + y
    have hz_eq := affineEquiv_apply_eq e z; rw [hez] at hz_eq
    calc e.linear z = y - e 0 := eq_sub_of_add_eq hz_eq.symm
      _ = y - e 0 + (e.linear (e.symm 0) + e 0) := by rw [hmap0, add_zero]
      _ = e.linear (e.symm 0) + y := by abel
  · rintro _ ⟨z, hzK', rfl⟩
    have hez : e z ∈ (Module.finrank ℝ W : ℝ) • Metric.closedBall (0 : W) 1 := by
      rw [smul_closedBall_eq_closedBall (Nat.cast_nonneg _)]; exact h_out ⟨z, hzK', rfl⟩
    refine ⟨e z, hez, ?_⟩; change e.linear (e.symm 0) + e z = e.linear z
    calc e.linear (e.symm 0) + e z
        = (e.linear (e.symm 0) + e 0) + e.linear z := by rw [affineEquiv_apply_eq e z]; abel
      _ = e.linear z := by rw [hmap0, zero_add]

end SubspaceJohn

end Papers.arxiv_2106_04819
