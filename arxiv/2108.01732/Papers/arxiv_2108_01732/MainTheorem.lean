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

public import Papers.arxiv_2108_01732.ParallelChordLemma

import PaperLib.Geometry.Convex.SupportFunction
import Mathlib.Analysis.Convex.Strict
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unit-Ratio Graze Reflection, Locus Connectedness, and Main Theorem

(`conos_simetricos.tex:132–138, 242–275, 307–336`, `arXiv:2108.01732v1`): Lemma 6
(``, Eq. ``), Lemma 7 (``), `unitRatioLocus`, Appendix
existence (``–``), Lemma 8 (``), Theorem 1
(``, Eq. ``), its biconditional characterization, and the unrepaired
statement counterexample (`not_unrepaired_theorem_one`) under standard Lean axioms (repaired with
`y ≠ x`).
-/

public section

namespace Papers.arxiv_2108_01732

open Affine AffineSubspace Convex InnerProductSpace Metric Set Topology
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Supporting-normal, midpoint, and opposite-nappe contact helpers -/

private lemma two_smul_midpoint {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) :
    2 • midpoint ℝ x y = x + y := (two_smul ℕ (midpoint ℝ x y)).trans (midpoint_add_self ℝ x y)

private lemma exists_ne_zero_inner_eq_zero {n : ℕ} (hn : 2 ≤ n)
    (u : EuclideanSpace ℝ (Fin n)) : ∃ w : EuclideanSpace ℝ (Fin n), w ≠ 0 ∧ ⟪u, w⟫ = 0 := by
  by_cases hu : u = 0
  · exact ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ by
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, by omega⟩) h, by simp [hu]⟩
  · let V := (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin n))))ᗮ
    have hV : Nontrivial V := (@Module.finrank_pos_iff ℝ _ _ _ _ _).mp (by
      have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({u} : Set _))
      rw [finrank_euclideanSpace_fin, finrank_span_singleton hu] at hsum
      change 1 + Module.finrank ℝ V = n at hsum; omega)
    obtain ⟨w, hw⟩ := exists_ne (0 : V)
    exact ⟨w, fun h ↦ hw (Subtype.ext h),
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2⟩

private lemma exists_supporting_normal_inner_pos {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K)
    {z₀ v w₀ : EuclideanSpace ℝ (Fin n)} (hw₀ : ∀ z ∈ K, ⟪w₀, z - z₀⟫ ≤ 0)
    (hwv : 0 < ⟪w₀, v⟫) : ∃ u : EuclideanSpace ℝ (Fin n), u ≠ 0 ∧
      (∀ z ∈ K, ⟪u, z - z₀⟫ ≤ 0) ∧ (∃ k ∈ K, ⟪u, k - z₀⟫ = 0) ∧ 0 < ⟪u, v⟫ := by
  obtain ⟨e₀, he₀_ne, he₀_v⟩ := exists_ne_zero_inner_eq_zero hn v; rw [real_inner_comm] at he₀_v
  obtain ⟨e, ⟨k, hkK, hek_pos⟩, he_v⟩ : ∃ e : EuclideanSpace ℝ (Fin n),
      (∃ k ∈ K, 0 < ⟪e, k - z₀⟫) ∧ ⟪e, v⟫ = 0 := by
    by_cases hle : ∀ z ∈ K, ⟪e₀, z - z₀⟫ ≤ 0
    · refine ⟨-e₀, ?_, by rw [inner_neg_left, he₀_v, neg_zero]⟩
      by_contra hno; push Not at hno; obtain ⟨p₀, hp₀⟩ := hK.nonempty_interior
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
      have he₀_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀_ne
      have h1 := hle (p₀ + ((r / 2) / ‖e₀‖) • e₀) (interior_subset (hb (by
        rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ he₀_pos.ne']; linarith)))
      have h2 := hno p₀ (interior_subset hp₀); rw [inner_neg_left] at h2
      rw [add_sub_right_comm, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq] at h1
      linarith [show 0 < ((r / 2) / ‖e₀‖) * ‖e₀‖ ^ 2 by positivity]
    · push Not at hle; exact ⟨e₀, hle, he₀_v⟩
  let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∀ z ∈ K, ⟪w₀ + t • e, z - z₀⟫ ≤ 0}
  have hT0 : (0 : ℝ) ∈ T := ⟨le_rfl, fun z hz ↦ by rw [zero_smul, add_zero]; exact hw₀ z hz⟩
  have hT_bdd : BddAbove T := ⟨(-⟪w₀, k - z₀⟫) / ⟪e, k - z₀⟫, fun s hs ↦ by
    have hle := hs.2 k hkK; rw [inner_add_left, real_inner_smul_left] at hle
    exact (le_div_iff₀ hek_pos).mpr (by linarith)⟩
  let t := sSup T
  have ht_le : ∀ z ∈ K, ⟪w₀ + t • e, z - z₀⟫ ≤ 0 := fun z hz ↦
    (isClosed_le (by fun_prop : Continuous fun s : ℝ ↦ ⟪w₀ + s • e, z - z₀⟫)
      continuous_const).closure_subset_iff.mpr (fun _ (hs : _ ∈ T) ↦ hs.2 z hz)
      (csSup_mem_closure ⟨0, hT0⟩ hT_bdd)
  obtain ⟨k₀, hk₀K, hk₀_max⟩ := hK.isCompact.exists_isMaxOn hK.nonempty
    (by fun_prop : ContinuousOn (fun z ↦ ⟪w₀ + t • e, z - z₀⟫) K)
  have hk₀_eq : ⟪w₀ + t • e, k₀ - z₀⟫ = 0 := by
    refine le_antisymm (ht_le k₀ hk₀K) (not_lt.mp fun hlt ↦ ?_)
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall z₀
    let B := max R 0 + 1; have hB : 0 < B := by positivity
    have hden : 0 < ‖e‖ * B + 1 := by positivity
    let δ := -⟪w₀ + t • e, k₀ - z₀⟫; let ε := δ / (2 * (‖e‖ * B + 1))
    have hε : 0 < ε := div_pos (neg_pos.mpr hlt) (by positivity)
    have htε : t + ε ∈ T := ⟨add_nonneg (le_csSup hT_bdd hT0) hε.le, fun z hz ↦ by
      have hzx : ‖z - z₀‖ ≤ B := (dist_eq_norm z z₀ ▸ mem_closedBall.mp (hR hz)).trans
        (by dsimp [B]; linarith [le_max_left R 0])
      have h3 : ε * ⟪e, z - z₀⟫ ≤ δ / 2 := (mul_le_mul_of_nonneg_left
        (((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hzx (norm_nonneg _))).trans
          (le_add_of_nonneg_right zero_le_one)) hε.le).trans (by dsimp [ε]; field_simp; rfl)
      rw [add_smul, ← add_assoc, inner_add_left, real_inner_smul_left]
      linarith [show ⟪w₀ + t • e, z - z₀⟫ ≤ -δ by dsimp [δ]; rw [neg_neg]; exact hk₀_max hz]⟩
    linarith [le_csSup hT_bdd htε]
  have huv : 0 < ⟪w₀ + t • e, v⟫ := by
    rw [inner_add_left, real_inner_smul_left, he_v, mul_zero, add_zero]; exact hwv
  exact ⟨w₀ + t • e, fun h0 ↦ by simp [h0] at huv, ht_le, ⟨k₀, hk₀K, hk₀_eq⟩, huv⟩

private lemma exists_supporting_normal_pair_inner_pos {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K)
    {x y v : EuclideanSpace ℝ (Fin n)} (hy : y ∉ K)
    (hcone : forwardVisualCone K y = -forwardVisualCone K x) (hv : v ≠ 0) :
    (∃ u : EuclideanSpace ℝ (Fin n), u ≠ 0 ∧ (∀ z ∈ K, ⟪u, z - y⟫ ≤ 0) ∧
      (∃ k ∈ K, ⟪u, k - y⟫ = 0) ∧ 0 < ⟪u, v⟫) ∨
    (∃ u : EuclideanSpace ℝ (Fin n), u ≠ 0 ∧ (∀ z ∈ K, ⟪u, z - x⟫ ≤ 0) ∧
      (∃ k ∈ K, ⟪u, k - x⟫ = 0) ∧ 0 < ⟪u, v⟫) := by
  have hor : (∃ w, (∀ z ∈ K, ⟪w, z - y⟫ ≤ 0) ∧ 0 < ⟪w, v⟫) ∨
      (∃ w, (∀ z ∈ K, ⟪w, z - x⟫ ≤ 0) ∧ 0 < ⟪w, v⟫) := by
    by_contra hnot; push Not at hnot; rcases hnot with ⟨hy_ex, hx_ex⟩
    obtain ⟨φ, c, hφK, hφy⟩ := geometric_hahn_banach_closed_point hK.convex hK.isClosed hy
    let u₀ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm φ
    let δ := φ y - c; have hδ : 0 < δ := sub_pos.mpr hφy
    have hu₀ : ∀ z ∈ K, ⟪u₀, z - y⟫ ≤ -δ := fun z hz ↦ by
      rw [InnerProductSpace.toDual_symm_apply, map_sub]; dsimp [δ]; linarith [hφK z hz]
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall y
    let B := max R 0 + 1; have hB : 0 < B := by positivity
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv; let w := u₀ + (δ / (2 * (‖v‖ * B))) • v
    have hw_y : ∀ z ∈ K, ⟪w, z - y⟫ ≤ 0 := fun z hz ↦ by
      have hzx : ‖z - y‖ ≤ B := (dist_eq_norm z y ▸ mem_closedBall.mp (hR hz)).trans
        (by dsimp [B]; linarith [le_max_left R 0])
      have h2 : (δ / (2 * (‖v‖ * B))) * ⟪v, z - y⟫ ≤ δ / 2 := (mul_le_mul_of_nonneg_left
        ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hzx hv_pos.le))
        (by positivity)).trans (by field_simp; rfl)
      rw [show ⟪w, z - y⟫ = ⟪u₀, z - y⟫ + (δ / (2 * (‖v‖ * B))) * ⟪v, z - y⟫ by
        dsimp [w]; rw [inner_add_left, real_inner_smul_left]]; linarith [hu₀ z hz]
    have hnu₀_x : ∀ z ∈ K, ⟪-u₀, z - x⟫ ≤ 0 := fun z hz ↦ by
      obtain ⟨t, ht, k, hkK, hk_eq⟩ := mem_forwardVisualCone_iff.mp (by
        rw [hcone, mem_neg, neg_neg]
        exact mem_forwardVisualCone_iff.mpr ⟨1, zero_le_one, z, hz, (one_smul _ _).symm⟩ :
        -(z - x) ∈ forwardVisualCone K y)
      rw [show ⟪-u₀, z - x⟫ = t * ⟪u₀, k - y⟫ by
        rw [inner_neg_left, ← inner_neg_right, hk_eq, real_inner_smul_right]]
      exact mul_nonpos_of_nonneg_of_nonpos ht (le_trans (hu₀ k hkK) (by linarith))
    have h1 := hy_ex w hw_y; have h2 := hx_ex (-u₀) hnu₀_x; rw [inner_neg_left] at h2
    dsimp [w] at h1; rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
    linarith [show 0 < (δ / (2 * (‖v‖ * B))) * ‖v‖ ^ 2 by positivity]
  exact hor.elim (fun ⟨w, hw, hwv⟩ ↦ Or.inl (exists_supporting_normal_inner_pos hn hK hw hwv))
    (fun ⟨w, hw, hwv⟩ ↦ Or.inr (exists_supporting_normal_inner_pos hn hK hw hwv))

private lemma contactPoint_mem_graze_of_eq {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    {x u : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) (hu : u ≠ 0)
    (hxH : ⟪u, x⟫ = ⟪u, contactPoint K hK u⟫) : contactPoint K hK u ∈ graze K x := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  refine (mem_graze_iff_exists_supporting_unit hn hK.isConvexBody hx).mpr
    ⟨contactPoint_mem hK u, ‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']),
      fun z hz ↦ ?_, by rw [real_inner_smul_left, real_inner_smul_left, hxH]⟩
  rw [real_inner_smul_left, real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (inner_le_contactPoint hK u z hz) (inv_nonneg.mpr hu_pos.le)

private lemma mem_graze_opp_contact {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    {x y u : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) (hy : y ∉ K) (hu : u ≠ 0)
    (hcone : forwardVisualCone K y = -forwardVisualCone K x)
    (hxH : ⟪u, x⟫ = ⟪u, contactPoint K hK u⟫) :
    contactPoint K hK (-u) ∈ graze K y ∧ (∀ z ∈ K, ⟪-u, z⟫ ≤ ⟪-u, y⟫) ∧
      ∃ t : ℝ, 0 < t ∧ contactPoint K hK (-u) - y = t • (x - contactPoint K hK u) := by
  obtain ⟨t, ht0, w, hwK, hxk_eq⟩ := mem_forwardVisualCone_iff.mp
    ((isClosed_forwardVisualCone hK.isConvexBody hy).frontier_subset (by
      rw [hcone, show frontier (-forwardVisualCone K x) = -frontier (forwardVisualCone K x) by
        simpa [Homeomorph.neg, image_neg_eq_neg] using
          ((Homeomorph.neg (EuclideanSpace ℝ (Fin n))).image_frontier _).symm, mem_neg, neg_sub]
      exact ((mem_graze_iff_frontier_forwardVisualCone hn hK.isConvexBody hx).mp
        (contactPoint_mem_graze_of_eq hn hK hx hu hxH)).2))
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun ht ↦ hx
    (sub_eq_zero.mp (by rw [hxk_eq, ← ht, zero_smul]) ▸ contactPoint_mem hK u)
  have hle_y : ∀ z ∈ K, ⟪-u, z⟫ ≤ ⟪-u, y⟫ := fun z hz ↦ by
    obtain ⟨t', ht', z', hz'K, hyz_eq⟩ := mem_forwardVisualCone_iff.mp (by
      rw [← neg_mem_neg, ← hcone, neg_sub]
      exact mem_forwardVisualCone_iff.mpr ⟨1, zero_le_one, z, hz, (one_smul _ _).symm⟩ :
      y - z ∈ forwardVisualCone K x)
    have hle_yz : ⟪u, y - z⟫ ≤ 0 := by
      rw [hyz_eq, real_inner_smul_right, inner_sub_right, hxH]
      exact mul_nonpos_of_nonneg_of_nonpos ht'
        (sub_nonpos.mpr (inner_le_contactPoint hK u z' hz'K))
    rw [inner_sub_right] at hle_yz; rw [inner_neg_left, inner_neg_left]; linarith
  have hw_eq : ⟪-u, w⟫ = ⟪-u, y⟫ := sub_eq_zero.mp (by
    have h0 := (mul_eq_zero.mp (by rw [← real_inner_smul_right, ← hxk_eq, inner_neg_left,
      inner_sub_right, hxH, sub_self, neg_zero] : t * ⟪-u, w - y⟫ = 0)).resolve_left ht_pos.ne'
    rwa [inner_sub_right] at h0)
  have hwl := eq_contactPoint_of_mem_supportingHyperplane hK (neg_ne_zero.mpr hu) hle_y hwK hw_eq
  exact ⟨contactPoint_mem_graze_of_eq hn hK hy (neg_ne_zero.mpr hu) (hwl ▸ hw_eq.symm), hle_y,
    t⁻¹, inv_pos.mpr ht_pos,
    by rw [← hwl, hxk_eq, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]⟩

/-! ### 2. Lemma 6 (``, Eq. ``) -/

private lemma lemma_six_false_of_inner_pos {n : ℕ} (hn : 3 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    {x y p c' u k_y : EuclideanSpace ℝ (Fin n)} (hxK : x ∉ K) (hyK : y ∉ K) (hyx : y ≠ x)
    (hC : supportDoubleCone K y = p +ᵥ supportDoubleCone K x)
    (hratio : IsInverseHomotheticWith c' 1 (graze K x) (graze K y)) (hu_ne : u ≠ 0)
    (hle_y : ∀ z ∈ K, ⟪u, z - y⟫ ≤ 0) (hk_yK : k_y ∈ K) (hk_y_eq : ⟪u, k_y - y⟫ = 0)
    (huv : 0 < ⟪u, (2 : ℝ) • (c' - midpoint ℝ x y)⟫) : False := by
  have hy_cp : ⟪u, y⟫ = ⟪u, contactPoint K hK u⟫ := by
    have hk_y_eq' : ⟪u, k_y⟫ = ⟪u, y⟫ := by rw [inner_sub_right] at hk_y_eq; linarith
    exact (eq_contactPoint_of_mem_supportingHyperplane hK hu_ne (fun z hz ↦ by
      have := hle_y z hz; rw [inner_sub_right] at this; linarith) hk_yK hk_y_eq') ▸ hk_y_eq'.symm
  obtain ⟨hk₀_gr, _, t, _, ht_eq⟩ := mem_graze_opp_contact (by omega) hK hyK hxK hu_ne (by
    rw [forwardVisualCone_eq_neg_of_supportDoubleCone_eq_vadd hn hK.isConvexBody hxK hyK hyx hC,
      neg_neg]) hy_cp
  let k₀ := contactPoint K hK (-u)
  have hu_Rc : ⟪u, ((x + y) - k₀) - y⟫ = 0 := by
    rw [show ((x + y) - k₀) - y = -(k₀ - x) by module, ht_eq, ← smul_neg,
      real_inner_smul_right, neg_sub, inner_sub_right, ← hy_cp, sub_self, mul_zero]
  have hle0 := hle_y (2 • c' - k₀) (hK.isConvexBody.isClosed.frontier_subset (mem_graze_iff.mp
    ((isInverseHomotheticWith_one_iff.mp hratio).symm ▸ mem_image_of_mem _ hk₀_gr)).2)
  rw [show 2 • c' - k₀ - y = (((x + y) - k₀) - y) + (2 : ℝ) • (c' - midpoint ℝ x y) by
    rw [two_smul ℝ, two_smul ℕ, sub_add_sub_comm, midpoint_add_self ℝ]; abel,
    inner_add_right, hu_Rc, zero_add] at hle0; linarith

/-- **Lemma 6 (``, Eq. ``)**: for distinct $x, y \in L$ ($n \ge 3$)
with translated support double-cones and unit-ratio inverse-homothetic grazes of center $c'$,
$c' = \frac{x + y}{2}$ and reflection across $\frac{x + y}{2}$ maps `graze K x` to `graze K y`. -/
theorem lemma_six_unit_ratio_graze_reflection {n : ℕ} (hn : 3 ≤ n)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    (hKL : K ⊆ TauCeti.filledHull L \ L) {x y p c' : EuclideanSpace ℝ (Fin n)}
    (hxL : x ∈ L) (hyL : y ∈ L) (hyx : y ≠ x)
    (hC : supportDoubleCone K y = p +ᵥ supportDoubleCone K x)
    (hratio : IsInverseHomotheticWith c' 1 (graze K x) (graze K y)) :
    c' = midpoint ℝ x y ∧ ((fun z ↦ (x + y) - z) '' graze K x = graze K y) ∧
      (midpoint ℝ x y = 0 → -graze K x = graze K y) := by
  have hxK : x ∉ K := fun hx ↦ (hKL hx).2 hxL; have hyK : y ∉ K := fun hy ↦ (hKL hy).2 hyL
  have hv0 : (2 : ℝ) • (c' - midpoint ℝ x y) = 0 := by_contra fun hv_ne ↦
    (exists_supporting_normal_pair_inner_pos (by omega) hK.isConvexBody hyK
      (forwardVisualCone_eq_neg_of_supportDoubleCone_eq_vadd hn hK.isConvexBody hxK hyK hyx hC)
      hv_ne).elim
      (fun ⟨u, hu, hle_y, ⟨k_y, hkK, hk_eq⟩, huv⟩ ↦
        lemma_six_false_of_inner_pos hn hK hxK hyK hyx hC hratio hu hle_y hkK hk_eq huv)
      fun ⟨u, hu, hle_x, ⟨k_x, hkK, hk_eq⟩, huv⟩ ↦ lemma_six_false_of_inner_pos hn hK hyK hxK
        hyx.symm (by rw [hC, vadd_vadd, neg_add_cancel, zero_vadd])
        (by simpa using hratio.symm) hu hle_x hkK hk_eq (by rwa [midpoint_comm] at huv)
  have hc' : c' = midpoint ℝ x y :=
    sub_eq_zero.mp ((smul_eq_zero.mp hv0).resolve_left two_ne_zero)
  have hrefl : (fun z ↦ (x + y) - z) '' graze K x = graze K y := by
    simpa [hc', two_smul_midpoint] using (isInverseHomotheticWith_one_iff.mp hratio).symm
  exact ⟨hc', hrefl, fun hmid ↦ by
    simpa [show x + y = 0 by rw [← two_smul_midpoint, hmid, smul_zero], image_neg_eq_neg]
      using hrefl⟩

/-! ### 3. Lemma 7 (``) -/

private lemma supporting_contact_of_mem {n : ℕ} (hn : 2 ≤ n)
    {K P : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    (hP : TauCeti.PDE.IsSupportingHyperplane K P) {k x xbar : EuclideanSpace ℝ (Fin n)}
    (hk : k ∈ K ∩ P) (hxP : x ∈ P) (hxbarP : xbar ∈ P) (hxK : x ∉ K) (hxbarK : xbar ∉ K) :
    ∃ u : EuclideanSpace ℝ (Fin n), u ≠ 0 ∧ k = contactPoint K hK u ∧
      ⟪u, x⟫ = ⟪u, contactPoint K hK u⟫ ∧ ⟪u, xbar⟫ = ⟪u, contactPoint K hK u⟫ ∧
      k ∈ graze K x ∧ k ∈ graze K xbar := by
  obtain ⟨u, _, hu_ne, rfl, hle, _⟩ := (TauCeti.PDE.isSupportingHyperplane_iff K P).mp hP
  have hk_c := eq_contactPoint_of_mem_supportingHyperplane hK hu_ne hle hk.1 hk.2
  have hx_u : ⟪u, x⟫ = ⟪u, contactPoint K hK u⟫ := hk_c ▸ hxP.trans hk.2.symm
  have hxbar_u : ⟪u, xbar⟫ = ⟪u, contactPoint K hK u⟫ := hk_c ▸ hxbarP.trans hk.2.symm
  exact ⟨u, hu_ne, hk_c, hx_u, hxbar_u, hk_c ▸ contactPoint_mem_graze_of_eq hn hK hxK hu_ne hx_u,
    hk_c ▸ contactPoint_mem_graze_of_eq hn hK hxbarK hu_ne hxbar_u⟩

/-- **Lemma 7 (``)**: if $x, \bar{x} \in L$ lie on two supporting hyperplanes at
distinct points $k_1 \ne k_2$ of $K$ and $(x, y)$ has unit graze ratio, then $(\bar{x}, \bar{y})$
also has unit graze ratio and $\frac{x + y}{2} = \frac{\bar{x} + \bar{y}}{2}$. -/
theorem lemma_seven_common_hyperplanes {n : ℕ} (hn : 3 ≤ n)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    (hL : IsEmbeddedSphereOfDim n L) (hKL : K ⊆ TauCeti.filledHull L \ L)
    (hcone : ∀ z ∈ L, ∃ w ∈ L, w ≠ z ∧ ∃ q : EuclideanSpace ℝ (Fin n),
      supportDoubleCone K w = q +ᵥ supportDoubleCone K z)
    {x y xbar ybar p q : EuclideanSpace ℝ (Fin n)} (hxL : x ∈ L) (hyL : y ∈ L)
    (hxbarL : xbar ∈ L) (hybarL : ybar ∈ L) (hyx : y ≠ x) (hyxbar : ybar ≠ xbar)
    (hC : supportDoubleCone K y = p +ᵥ supportDoubleCone K x)
    (hCbar : supportDoubleCone K ybar = q +ᵥ supportDoubleCone K xbar)
    {P₁ P₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hP₁ : TauCeti.PDE.IsSupportingHyperplane K P₁)
    (hP₂ : TauCeti.PDE.IsSupportingHyperplane K P₂)
    {k₁ k₂ : EuclideanSpace ℝ (Fin n)} (hk₁ : k₁ ∈ K ∩ P₁) (hk₂ : k₂ ∈ K ∩ P₂)
    (hk_ne : k₁ ≠ k₂) (hxP : x ∈ P₁ ∩ P₂) (hxbarP : xbar ∈ P₁ ∩ P₂)
    {c : EuclideanSpace ℝ (Fin n)} (hc : IsInverseHomotheticWith c 1 (graze K x) (graze K y)) :
    (∃ cbar : EuclideanSpace ℝ (Fin n),
        IsInverseHomotheticWith cbar 1 (graze K xbar) (graze K ybar)) ∧
      midpoint ℝ x y = midpoint ℝ xbar ybar := by
  have hxK : x ∉ K := fun h ↦ (hKL h).2 hxL; have hyK : y ∉ K := fun h ↦ (hKL h).2 hyL
  have hxbarK : xbar ∉ K := fun h ↦ (hKL h).2 hxbarL
  have hybarK : ybar ∉ K := fun h ↦ (hKL h).2 hybarL
  obtain ⟨rfl, hrefl, _⟩ := lemma_six_unit_ratio_graze_reflection hn hK hKL hxL hyL hyx hC hc
  have hcone_xy :=
    forwardVisualCone_eq_neg_of_supportDoubleCone_eq_vadd hn hK.isConvexBody hxK hyK hyx hC
  have hcone_xbar := forwardVisualCone_eq_neg_of_supportDoubleCone_eq_vadd hn hK.isConvexBody
    hxbarK hybarK hyxbar hCbar
  obtain ⟨u₁, hu₁, hk₁_c, hx₁, hxbar₁, hk₁_gx, hk₁_gxbar⟩ :=
    supporting_contact_of_mem (by omega) hK hP₁ hk₁ hxP.1 hxbarP.1 hxK hxbarK
  obtain ⟨u₂, hu₂, hk₂_c, hx₂, hxbar₂, hk₂_gx, hk₂_gxbar⟩ :=
    supporting_contact_of_mem (by omega) hK hP₂ hk₂ hxP.2 hxbarP.2 hxK hxbarK
  have hopp_eq : ∀ {u k : EuclideanSpace ℝ (Fin n)}, u ≠ 0 → k = contactPoint K hK u →
      ⟪u, x⟫ = ⟪u, contactPoint K hK u⟫ → ⟪u, xbar⟫ = ⟪u, contactPoint K hK u⟫ →
      k ∈ graze K x → (x + y) - k = contactPoint K hK (-u) ∧
        contactPoint K hK (-u) ∈ graze K ybar := fun {u k} hu hk_c hxu hxbaru hk_gx ↦ by
    obtain ⟨_, hle_y, _⟩ := mem_graze_opp_contact (by omega) hK hxK hyK hu hcone_xy hxu
    obtain ⟨hbar_gr, _⟩ := mem_graze_opp_contact (by omega) hK hxbarK hybarK hu hcone_xbar hxbaru
    refine ⟨eq_contactPoint_of_mem_supportingHyperplane hK (neg_ne_zero.mpr hu) hle_y
      (hK.isConvexBody.isClosed.frontier_subset (mem_graze_iff.mp (hrefl ▸
        mem_image_of_mem _ hk_gx)).2) ?_, hbar_gr⟩
    rw [show (x + y) - k = y + (x - k) by abel, inner_add_right, show ⟪-u, x - k⟫ = 0 by
      rw [inner_neg_left, inner_sub_right, hxu, ← hk_c, sub_self, neg_zero], add_zero]
  obtain ⟨hl₁_eq, hl₁_bar⟩ := hopp_eq hu₁ hk₁_c hx₁ hxbar₁ hk₁_gx
  obtain ⟨hl₂_eq, hl₂_bar⟩ := hopp_eq hu₂ hk₂_c hx₂ hxbar₂ hk₂_gx
  obtain ⟨cbar', _, rbar, hinv⟩ :=
    lemma_five_graze_inversely_homothetic hn hK hL hKL hcone hxbarL hybarL hyxbar hCbar
  obtain ⟨hrbar_pos, hinv_img⟩ := isInverseHomotheticWith_iff.mp hinv
  have hz_eq : ∀ {u k : EuclideanSpace ℝ (Fin n)}, u ≠ 0 → k = contactPoint K hK u →
      k ∈ graze K xbar → contactPoint K hK (-u) ∈ graze K ybar →
      cbar' - rbar • (k - cbar') = contactPoint K hK (-u) := fun {u k} hu hk_c hk_bar hl_bar ↦ by
    obtain ⟨w, hw_bar, hw_eq⟩ := hinv_img.symm ▸ hl_bar
    have h1 : ⟪u, (cbar' - rbar • (k - cbar')) - contactPoint K hK (-u)⟫ ≤ 0 := by
      rw [show (cbar' - rbar • (k - cbar')) - contactPoint K hK (-u) = rbar • (w - k) by
        rw [← hw_eq]; module, real_inner_smul_right, inner_sub_right, hk_c]
      exact mul_nonpos_of_nonneg_of_nonpos hrbar_pos.le (sub_nonpos.mpr
        (inner_le_contactPoint hK u w (hK.isConvexBody.isClosed.frontier_subset
          (mem_graze_iff.mp hw_bar).2)))
    rw [inner_sub_right] at h1
    exact eq_contactPoint_of_mem_of_le hK (neg_ne_zero.mpr hu)
      (hK.isConvexBody.isClosed.frontier_subset (mem_graze_iff.mp (hinv_img ▸
        mem_image_of_mem _ hk_bar)).2) (by rw [inner_neg_left, inner_neg_left]; linarith)
  have hz₁ := hz_eq hu₁ hk₁_c hk₁_gxbar hl₁_bar; have hz₂ := hz_eq hu₂ hk₂_c hk₂_gxbar hl₂_bar
  have hrbar_one : rbar = 1 := by_contra fun hr1 ↦ (smul_eq_zero.mp (by
    rw [show (rbar - 1) • (k₂ - k₁) = ((cbar' - rbar • (k₁ - cbar')) -
      (cbar' - rbar • (k₂ - cbar'))) - (((x + y) - k₁) - ((x + y) - k₂)) by module,
      hz₁, hz₂, hl₁_eq, hl₂_eq, sub_self] : (rbar - 1) • (k₂ - k₁) = 0)).elim
    (fun h ↦ hr1 (sub_eq_zero.mp h)) (fun h ↦ hk_ne (sub_eq_zero.mp h).symm)
  have hinv_one : IsInverseHomotheticWith cbar' 1 (graze K xbar) (graze K ybar) :=
    hrbar_one ▸ hinv
  obtain ⟨rfl, _⟩ :=
    lemma_six_unit_ratio_graze_reflection hn hK hKL hxbarL hybarL hyxbar hCbar hinv_one
  have h := hz₁.trans hl₁_eq.symm
  rw [hrbar_one, one_smul, show midpoint ℝ xbar ybar - (k₁ - midpoint ℝ xbar ybar) =
    (xbar + ybar) - k₁ by rw [← two_smul_midpoint xbar ybar, two_smul]; abel] at h
  exact ⟨⟨_, hinv_one⟩, by
    rw [midpoint_eq_smul_add, midpoint_eq_smul_add, sub_left_inj.mp h.symm]⟩

/-- Disjoint-secant version of Lemma 7 (``). -/
theorem lemma_seven_of_disjoint_affineSpan {n : ℕ} (hn : 3 ≤ n)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    (hL : IsEmbeddedSphereOfDim n L) (hKL : K ⊆ TauCeti.filledHull L \ L)
    (hcone : ∀ z ∈ L, ∃ w ∈ L, w ≠ z ∧ ∃ q : EuclideanSpace ℝ (Fin n),
      supportDoubleCone K w = q +ᵥ supportDoubleCone K z)
    {x y xbar ybar p q : EuclideanSpace ℝ (Fin n)} (hxL : x ∈ L) (hyL : y ∈ L)
    (hxbarL : xbar ∈ L) (hybarL : ybar ∈ L) (hyx : y ≠ x) (hyxbar : ybar ≠ xbar)
    (hxxbar : x ≠ xbar) (hC : supportDoubleCone K y = p +ᵥ supportDoubleCone K x)
    (hCbar : supportDoubleCone K ybar = q +ᵥ supportDoubleCone K xbar)
    (hdisj : Disjoint (affineSpan ℝ ({x, xbar} : Set (EuclideanSpace ℝ (Fin n))) : Set _) K)
    {c : EuclideanSpace ℝ (Fin n)} (hc : IsInverseHomotheticWith c 1 (graze K x) (graze K y)) :
    (∃ cbar : EuclideanSpace ℝ (Fin n),
        IsInverseHomotheticWith cbar 1 (graze K xbar) (graze K ybar)) ∧
      midpoint ℝ x y = midpoint ℝ xbar ybar := by
  obtain ⟨k₁, hk₁_fr, k₂, hk₂_fr, hk_ne, P₁, P₂, hP₁, hP₂, hx₁, hxbar₁, hk₁₁, hx₂, hxbar₂,
    hk₂₂⟩ := exists_two_graze_of_disjoint_affineSpan_pair hn hK.isConvexBody hxxbar hdisj
  exact lemma_seven_common_hyperplanes hn hK hL hKL hcone hxL hyL hxbarL hybarL hyx hyxbar
    hC hCbar hP₁ hP₂ ⟨hK.isConvexBody.isClosed.frontier_subset hk₁_fr, hk₁₁⟩
    ⟨hK.isConvexBody.isClosed.frontier_subset hk₂_fr, hk₂₂⟩ hk_ne ⟨hx₁, hx₂⟩ ⟨hxbar₁, hxbar₂⟩ hc

/-! ### 4. Unit-ratio locus, Appendix existence, and Lemma 8 (``) -/

/-- The locus of points $x \in L$ whose graze $\Omega_x$ is inversely homothetic with ratio $1$
to the graze $\Omega_y$ at any distinct opposite-cone partner $y \in L$. -/
def unitRatioLocus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K L : Set E) : Set E :=
  {x ∈ L | ∀ y ∈ L, y ≠ x → (∃ p : E, supportDoubleCone K y = p +ᵥ supportDoubleCone K x) →
    ∃ c : E, IsInverseHomotheticWith c 1 (graze K x) (graze K y)}

theorem unitRatioLocus_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K L : Set E) :
    unitRatioLocus K L = {x ∈ L | ∀ y ∈ L, y ≠ x →
      (∃ p : E, supportDoubleCone K y = p +ᵥ supportDoubleCone K x) →
      ∃ c : E, IsInverseHomotheticWith c 1 (graze K x) (graze K y)} := by rw [unitRatioLocus]

@[simp, grind =]
theorem mem_unitRatioLocus_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L : Set E} {x : E} : x ∈ unitRatioLocus K L ↔ x ∈ L ∧ ∀ y ∈ L, y ≠ x →
      (∃ p : E, supportDoubleCone K y = p +ᵥ supportDoubleCone K x) →
      ∃ c : E, IsInverseHomotheticWith c 1 (graze K x) (graze K y) := by
  rw [unitRatioLocus, mem_ofPred_eq]

private noncomputable def partnerOfCone {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (K L : Set E) (hcone : ∀ z ∈ L, ∃ w ∈ L, w ≠ z ∧
      ∃ q : E, supportDoubleCone K w = q +ᵥ supportDoubleCone K z) (z : E) : E := by
  classical
  exact if hz : z ∈ L then Classical.choose (hcone z hz) else z

private lemma partnerOfCone_spec {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {K L : Set E} (hcone : ∀ z ∈ L, ∃ w ∈ L, w ≠ z ∧
      ∃ q : E, supportDoubleCone K w = q +ᵥ supportDoubleCone K z) {z : E} (hz : z ∈ L) :
    partnerOfCone K L hcone z ∈ L ∧ partnerOfCone K L hcone z ≠ z ∧
      ∃ q : E, supportDoubleCone K (partnerOfCone K L hcone z) = q +ᵥ supportDoubleCone K z := by
  classical
  rw [partnerOfCone]; split_ifs; exact Classical.choose_spec (hcone z hz)

private lemma partnerOfCone_invol {n : ℕ} (hn : 3 ≤ n) {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsConvexBody K) (hKL : K ⊆ TauCeti.filledHull L \ L)
    (hcone : ∀ z ∈ L, ∃ w ∈ L, w ≠ z ∧ ∃ q : EuclideanSpace ℝ (Fin n),
      supportDoubleCone K w = q +ᵥ supportDoubleCone K z)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ L) :
    partnerOfCone K L hcone (partnerOfCone K L hcone z) = z := by
  obtain ⟨hwL, hwz, _, hC₁⟩ := partnerOfCone_spec hcone hz
  obtain ⟨hz'L, hz'w, _, hC₂⟩ := partnerOfCone_spec hcone hwL
  exact eq_of_supportDoubleCone_eq_vadd_of_ne hn hK (fun h ↦ (hKL h).2 hwL)
    (fun h ↦ (hKL h).2 hz'L) (fun h ↦ (hKL h).2 hz) hz'w hwz.symm hC₂
    (by rw [hC₁, vadd_vadd, neg_add_cancel, zero_vadd])

private lemma continuous_partnerOfCone {n : ℕ} (hn : 3 ≤ n)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K)
    (hL : IsEmbeddedSphereOfDim n L) (hKL : K ⊆ TauCeti.filledHull L \ L)
    (hcone : ∀ z ∈ L, ∃ w ∈ L, w ≠ z ∧ ∃ q : EuclideanSpace ℝ (Fin n),
      supportDoubleCone K w = q +ᵥ supportDoubleCone K z) :
    Continuous (fun x : L ↦ (⟨partnerOfCone K L hcone x.1,
      (partnerOfCone_spec hcone x.2).1⟩ : L)) :=
  (continuousOn_iff_continuous_domRestrict.mp (continuousOn_partner_of_forall_exists hn hK
    hL hKL (fun _ hz ↦ partnerOfCone_spec hcone hz))).subtype_mk _

private lemma mem_unitRatioLocus_iff_diam_eq {n : ℕ} (hn : 3 ≤ n)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    (hL : IsEmbeddedSphereOfDim n L) (hKL : K ⊆ TauCeti.filledHull L \ L)
    (hcone : ∀ z ∈ L, ∃ w ∈ L, w ≠ z ∧ ∃ q : EuclideanSpace ℝ (Fin n),
      supportDoubleCone K w = q +ᵥ supportDoubleCone K z) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitRatioLocus K L ↔
      x ∈ L ∧ Metric.diam (graze K (partnerOfCone K L hcone x)) = Metric.diam (graze K x) := by
  rw [mem_unitRatioLocus_iff]
  refine ⟨fun ⟨hxL, h⟩ ↦ ⟨hxL, ?_⟩, fun ⟨hxL, hdiam⟩ ↦ ⟨hxL, fun y hyL hyx ⟨p, hp⟩ ↦ ?_⟩⟩
  · obtain ⟨hyL, hyx, _, hC⟩ := partnerOfCone_spec hcone hxL
    rw [diam_eq_mul_of_isInverseHomotheticWith (h _ hyL hyx ⟨_, hC⟩).choose_spec, one_mul]
  · obtain ⟨hwL, hwx, _, hC⟩ := partnerOfCone_spec hcone hxL
    have hy_eq : y = partnerOfCone K L hcone x := eq_of_supportDoubleCone_eq_vadd_of_ne hn
      hK.isConvexBody (fun h ↦ (hKL h).2 hxL) (fun h ↦ (hKL h).2 hyL) (fun h ↦ (hKL h).2 hwL)
      hyx hwx hp hC
    obtain ⟨c, _, r, hinv⟩ :=
      lemma_five_graze_inversely_homothetic hn hK hL hKL hcone hxL hyL hyx hp
    have hmul := diam_eq_mul_of_isInverseHomotheticWith hinv; rw [hy_eq, hdiam] at hmul
    exact ⟨c, (mul_right_cancel₀ (diam_graze_pos hn hK fun h ↦ (hKL h).2 hxL).ne'
      (by linarith) : r = 1) ▸ hinv⟩

/-- **Appendix (``, ``, ``)**: under the opposite-cone
hypothesis in dimension $n \ge 3$, `unitRatioLocus K L` is nonempty. -/
theorem exists_mem_unitRatioLocus_of_appendix {n : ℕ} (hn : 3 ≤ n)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    (hL : IsEmbeddedSphereOfDim n L) (hKL : K ⊆ TauCeti.filledHull L \ L)
    (hcone : ∀ z ∈ L, ∃ w ∈ L, w ≠ z ∧ ∃ q : EuclideanSpace ℝ (Fin n),
      supportDoubleCone K w = q +ᵥ supportDoubleCone K z) :
    (unitRatioLocus K L).Nonempty := by
  obtain ⟨e⟩ := isEmbeddedSphereOfDim_iff_nonempty_homeomorph.mp hL
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < n)) 0 zero_le_one)
  obtain ⟨x₀, hx₀⟩ := hL.nonempty (by omega); let partner := partnerOfCone K L hcone
  let γ := PathConnectedSpace.somePath (e.symm ⟨x₀, hx₀⟩)
    (e.symm ⟨partner x₀, (partnerOfCone_spec hcone hx₀).1⟩)
  let α : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (e (γ (Set.projIcc 0 1 zero_le_one t))).1
  have hα_L : ∀ t : ℝ, α t ∈ L := fun t ↦ (e (γ (Set.projIcc 0 1 zero_le_one t))).2
  have hα_cont : Continuous α :=
    continuous_subtype_val.comp (e.continuous.comp (γ.continuous.comp continuous_projIcc))
  have hd_cont := continuousOn_diam_graze (by omega) hK hKL
  let g : ℝ → ℝ := fun t ↦ Metric.diam (graze K (partner (α t))) - Metric.diam (graze K (α t))
  have hg_cont : Continuous g := (hd_cont.comp_continuous
    ((continuousOn_partner_of_forall_exists hn hK.isConvexBody hL hKL
      (fun _ hz ↦ partnerOfCone_spec hcone hz)).comp_continuous hα_cont hα_L)
    (fun t ↦ (partnerOfCone_spec hcone (hα_L t)).1)).sub (hd_cont.comp_continuous hα_cont hα_L)
  have hg1 : g 1 = -g 0 := by
    have h0 : α 0 = x₀ := by simp [α, Set.projIcc_left, γ]
    have h1 : α 1 = partner x₀ := by simp [α, Set.projIcc_right, γ]
    dsimp [g, partner]; rw [h0, h1, partnerOfCone_invol hn hK.isConvexBody hKL hcone hx₀]; ring
  obtain ⟨t, _, ht⟩ : ∃ t ∈ Icc (0 : ℝ) 1, g t = 0 := (le_total (g 0) 0).elim
    (fun h ↦ intermediate_value_Icc zero_le_one hg_cont.continuousOn ⟨h, by linarith⟩)
    (fun h ↦ intermediate_value_Icc' zero_le_one hg_cont.continuousOn ⟨by linarith, h⟩)
  exact ⟨α t, (mem_unitRatioLocus_iff_diam_eq hn hK hL hKL hcone).mpr ⟨hα_L t, sub_eq_zero.mp ht⟩⟩

private lemma isOpen_disjoint_affineSpan {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_bdd : Bornology.IsBounded K) (hK_cl : IsClosed K) (u : E) :
    IsOpen {w : E | w ≠ u ∧ Disjoint (affineSpan ℝ ({u, w} : Set E) : Set E) K} := by
  refine isOpen_iff_mem_nhds.mpr fun w₀ ⟨hw₀_ne, hw₀_disj⟩ ↦ ?_
  have hw₀u : 0 < ‖w₀ - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw₀_ne)
  obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall u; let B : ℝ := 2 * max R 0 / ‖w₀ - u‖
  have : CompactSpace (Icc (-B) B) := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : E × Icc (-B) B → E := fun p ↦ p.2.1 • (p.1 - u) + u
  have hC_cl : IsClosed (Prod.fst '' (f ⁻¹' K)) :=
    isClosedMap_fst_of_compactSpace _ (hK_cl.preimage (by fun_prop))
  have hw₀C : w₀ ∉ Prod.fst '' (f ⁻¹' K) := fun ⟨⟨_, t⟩, hK_mem, hfst⟩ ↦
    Set.disjoint_left.mp hw₀_disj (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t.1, rfl⟩)
      (by dsimp [f] at hK_mem; rwa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← hfst])
  refine Filter.mem_of_superset (Filter.inter_mem (ball_mem_nhds w₀ (half_pos hw₀u))
    (hC_cl.isOpen_compl.mem_nhds hw₀C)) fun w ⟨hw_ball, hwC⟩ ↦ ?_
  have hw_norm : ‖w₀ - u‖ / 2 ≤ ‖w - u‖ := by
    have htri := norm_add_le (w₀ - w) (w - u)
    rw [sub_add_sub_cancel, norm_sub_rev w₀ w] at htri
    linarith [dist_eq_norm w w₀ ▸ mem_ball.mp hw_ball]
  refine ⟨fun h0 ↦ by rw [h0, sub_self, norm_zero] at hw_norm; linarith,
    Set.disjoint_left.mpr fun z hz_aff hzK ↦ ?_⟩
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz_aff
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hzK
  have hdist : |t| * ‖w - u‖ ≤ max R 0 := by
    rw [← Real.norm_eq_abs, ← norm_smul, ← add_sub_cancel_right (t • (w - u)) u, ← dist_eq_norm]
    exact (mem_closedBall.mp (hR hzK)).trans (le_max_left R 0)
  exact hwC ⟨⟨w, ⟨t, abs_le.mp ((le_div_iff₀ hw₀u).mpr (by
    linarith [(mul_le_mul_of_nonneg_left hw_norm (abs_nonneg _)).trans hdist]))⟩⟩, hzK, rfl⟩

private lemma isOpen_of_disjoint_affineSpan_prop {n : ℕ} (hn : 3 ≤ n)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    (hL : IsEmbeddedSphereOfDim n L) (hKL : K ⊆ TauCeti.filledHull L \ L)
    {P : EuclideanSpace ℝ (Fin n) → Prop} (hprop : ∀ u a, u ∈ L → a ∈ L → u ≠ a →
      Disjoint (affineSpan ℝ ({u, a} : Set (EuclideanSpace ℝ (Fin n))) : Set _) K → P u → P a) :
    IsOpen (Subtype.val ⁻¹' {x | P x} : Set L) := isOpen_iff_forall_mem_open.mpr fun u hu ↦ by
  obtain ⟨a, haL, hau, hdisj_ua⟩ :=
    exists_mem_ne_disjoint_affineSpan_of_enclosure (by omega) hK.isConvexBody hL hKL u.2
  exact ⟨Subtype.val ⁻¹' {w | w ≠ a ∧ Disjoint (affineSpan ℝ ({a, w} : Set _) : Set _) K},
    fun w hw ↦ hprop a w.1 haL w.2 hw.1.symm hw.2 (hprop u.1 a u.2 haL hau.symm hdisj_ua hu),
    (isOpen_disjoint_affineSpan hK.isConvexBody.isBounded hK.isConvexBody.isClosed a).preimage
      continuous_subtype_val, ⟨hau.symm, by simpa [Set.pair_comm] using hdisj_ua⟩⟩

/-- **Lemma 8 (``)**: under the opposite-cone hypothesis on an enclosing embedded
$(n - 1)$-sphere $L \subseteq \mathbb{R}^n$ ($n \ge 3$), `unitRatioLocus K L = L`. -/
theorem lemma_eight_unitRatioLocus_eq {n : ℕ} (hn : 3 ≤ n)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    (hL : IsEmbeddedSphereOfDim n L) (hKL : K ⊆ TauCeti.filledHull L \ L)
    (hcone : ∀ z ∈ L, ∃ w ∈ L, w ≠ z ∧ ∃ q : EuclideanSpace ℝ (Fin n),
      supportDoubleCone K w = q +ᵥ supportDoubleCone K z) :
    unitRatioLocus K L = L := by
  have : ConnectedSpace L := isConnected_iff_connectedSpace.mp (hL.isConnected (by omega))
  let N : Set L := Subtype.val ⁻¹' unitRatioLocus K L
  obtain ⟨x₀, hx₀⟩ := exists_mem_unitRatioLocus_of_appendix hn hK hL hKL hcone
  have hd_cont : Continuous (fun x : L ↦ Metric.diam (graze K x.1)) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_diam_graze (by omega) hK hKL)
  have hN_eq : N = {x : L | Metric.diam (graze K (partnerOfCone K L hcone x.1)) =
      Metric.diam (graze K x.1)} := Set.ext fun x ↦
    (mem_unitRatioLocus_iff_diam_eq hn hK hL hKL hcone).trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨x.2, h⟩⟩
  have hN_op : IsOpen N := isOpen_of_disjoint_affineSpan_prop hn hK hL hKL fun u a huL haL hua hd
      huN ↦ by
    obtain ⟨hyuL, hyuu, pu, hCu⟩ := partnerOfCone_spec hcone huL
    obtain ⟨hyaL, hyaa, pa, hCa⟩ := partnerOfCone_spec hcone haL
    obtain ⟨c, hc⟩ := (mem_unitRatioLocus_iff.mp huN).2 _ hyuL hyuu ⟨pu, hCu⟩
    obtain ⟨⟨cbar, hcbar⟩, _⟩ := lemma_seven_of_disjoint_affineSpan hn hK hL hKL hcone
      huL hyuL haL hyaL hyuu hyaa hua hCu hCa hd hc
    exact (mem_unitRatioLocus_iff_diam_eq hn hK hL hKL hcone).mpr
      ⟨haL, by rw [diam_eq_mul_of_isInverseHomotheticWith hcbar, one_mul]⟩
  exact Set.Subset.antisymm (fun x hx ↦ (mem_unitRatioLocus_iff.mp hx).1) fun x hxL ↦
    Set.eq_univ_iff_forall.mp (IsClopen.eq_univ ⟨hN_eq ▸ isClosed_eq
      (hd_cont.comp (continuous_partnerOfCone hn hK.isConvexBody hL hKL hcone)) hd_cont, hN_op⟩
      ⟨⟨x₀, (mem_unitRatioLocus_iff.mp hx₀).1⟩, hx₀⟩) ⟨x, hxL⟩

/-! ### 5. Theorem 1 (``, Eq. ``), biconditional, and note 1 -/

/-- **Theorem 1 (``, Eq. ``)**: for strictly convex $K \subseteq
\mathrm{filledHull}(L) \setminus L$ enclosed by an embedded $(n - 1)$-sphere $L$ ($n \ge 3$),
if every $x \in L$ has a distinct partner $y \in L$ with translated support double-cone, then $K$
and $L$ are concentric centrally symmetric. -/
theorem theorem_one_areConcentricSymmetric {n : ℕ} (hn : 3 ≤ n)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    (hL : IsEmbeddedSphereOfDim n L) (hKL : K ⊆ TauCeti.filledHull L \ L)
    (hcone : ∀ z ∈ L, ∃ w ∈ L, w ≠ z ∧ ∃ q : EuclideanSpace ℝ (Fin n),
      supportDoubleCone K w = q +ᵥ supportDoubleCone K z) :
    AreConcentricSymmetric K L := by
  let partner := partnerOfCone K L hcone
  have hunit : ∀ z ∈ L, ∃ c : EuclideanSpace ℝ (Fin n),
      IsInverseHomotheticWith c 1 (graze K z) (graze K (partner z)) := fun z hz ↦ by
    obtain ⟨hwL, hwz, _, hC⟩ := partnerOfCone_spec hcone hz
    exact (mem_unitRatioLocus_iff.mp
      ((lemma_eight_unitRatioLocus_eq hn hK hL hKL hcone).symm ▸ hz)).2 _ hwL hwz ⟨_, hC⟩
  have : ConnectedSpace L := isConnected_iff_connectedSpace.mp (hL.isConnected (by omega))
  obtain ⟨x₀, hx₀⟩ := hL.nonempty (by omega); let c₀ := midpoint ℝ x₀ (partner x₀)
  have hmid_cont : Continuous (fun x : L ↦ midpoint ℝ x.1 (partner x.1)) := by
    simp only [midpoint_eq_smul_add, invOf_eq_inv]
    exact (continuous_subtype_val.add (continuous_subtype_val.comp
      (continuous_partnerOfCone hn hK.isConvexBody hL hKL hcone))).const_smul (2⁻¹ : ℝ)
  have hM_op : IsOpen (Subtype.val ⁻¹' {x | midpoint ℝ x (partner x) = c₀} : Set L) :=
    isOpen_of_disjoint_affineSpan_prop hn hK hL hKL fun u a huL haL hua hd hmu ↦ by
      obtain ⟨hyuL, hyuu, _, hCu⟩ := partnerOfCone_spec hcone huL
      obtain ⟨hyaL, hyaa, _, hCa⟩ := partnerOfCone_spec hcone haL
      exact (lemma_seven_of_disjoint_affineSpan hn hK hL hKL hcone huL hyuL haL hyaL hyuu hyaa
        hua hCu hCa hd (hunit u huL).choose_spec).2.symm.trans hmu
  have hmid_const : ∀ x ∈ L, midpoint ℝ x (partner x) = c₀ := fun x hxL ↦
    Set.eq_univ_iff_forall.mp (IsClopen.eq_univ ⟨isClosed_singleton.preimage hmid_cont, hM_op⟩
      ⟨⟨x₀, hx₀⟩, rfl⟩) ⟨x, hxL⟩
  have hsymL : IsSymmetricAbout c₀ L := isSymmetricAbout_iff_forall.mpr fun x hxL ↦ by
    rw [show 2 • c₀ - x = partner x by rw [← hmid_const x hxL, two_smul_midpoint]; abel]
    exact (partnerOfCone_spec hcone hxL).1
  have hcp_ne : ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 →
      2 • c₀ - contactPoint K hK u = contactPoint K hK (-u) := fun u hu_ne ↦ by
    obtain ⟨w, hw_ne, huw⟩ := exists_ne_zero_inner_eq_zero (by omega) u
    let k := contactPoint K hK u
    obtain ⟨t, _, hxL⟩ :=
      exists_pos_smul_mem_of_mem_enclosure hL (hKL (contactPoint_mem hK u)) hw_ne
    let x := k + t • w; have hxK : x ∉ K := fun h ↦ (hKL h).2 hxL
    have hxu : ⟪u, x⟫ = ⟪u, k⟫ := by simp [x, inner_add_right, real_inner_smul_right, huw]
    obtain ⟨hyL, hyx, _, hC⟩ := partnerOfCone_spec hcone hxL
    obtain ⟨c, hc⟩ := hunit x hxL
    obtain ⟨_, hrefl, _⟩ := lemma_six_unit_ratio_graze_reflection hn hK hKL hxL hyL hyx hC hc
    have htwo : x + partner x = 2 • c₀ := by rw [← hmid_const x hxL, two_smul_midpoint]
    have hmem_K : 2 • c₀ - k ∈ K := hK.isConvexBody.isClosed.frontier_subset (mem_graze_iff.mp
      (htwo ▸ (hrefl ▸ mem_image_of_mem _
        (contactPoint_mem_graze_of_eq (by omega) hK hxK hu_ne hxu)))).2
    obtain ⟨_, hle_y, _⟩ := mem_graze_opp_contact (by omega) hK hxK (fun h ↦ (hKL h).2 hyL)
      hu_ne (forwardVisualCone_eq_neg_of_supportDoubleCone_eq_vadd hn hK.isConvexBody hxK
        (fun h ↦ (hKL h).2 hyL) hyx hC) hxu
    exact eq_contactPoint_of_mem_supportingHyperplane hK (neg_ne_zero.mpr hu_ne) hle_y hmem_K (by
      rw [show 2 • c₀ - k = partner x + (x - k) by rw [← htwo]; abel, inner_add_right,
        show ⟪-u, x - k⟫ = 0 by rw [inner_neg_left, inner_sub_right, hxu, sub_self, neg_zero],
        add_zero])
  let B : ConvexBody (EuclideanSpace ℝ (Fin n)) := (hK.isConvexBody.vadd (-c₀)).toConvexBody
  have hB_mem : ∀ {z}, z ∈ B ↔ z + c₀ ∈ K := fun {z} ↦ by
    rw [(hK.isConvexBody.vadd (-c₀)).mem_toConvexBody_iff]
    exact ⟨fun ⟨w, hw, h⟩ ↦ (show z + c₀ = w by dsimp only at h; rw [← h, vadd_eq_add]; abel) ▸
      hw, fun hz ↦ ⟨z + c₀, hz, by simp [vadd_eq_add]⟩⟩
  have hB_val : ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
      B.innerSupportFun v = ⟪v, contactPoint K hK v - c₀⟫ := fun v _ ↦ le_antisymm
    (B.innerSupportFun_le_iff.mpr fun z hz ↦ by
      have hle := inner_le_contactPoint hK v (z + c₀) (hB_mem.mp hz)
      rw [inner_add_right] at hle; rw [real_inner_comm, inner_sub_right]; linarith)
    (by
      rw [real_inner_comm]
      exact B.inner_le_innerSupportFun v
        (hB_mem.mpr (by rw [sub_add_cancel]; exact contactPoint_mem hK v)))
  have hB_eq : (-1 : ℝ) • B = B := ConvexBody.eq_iff_supportFun_eq.mpr (funext fun f ↦ by
    let u := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
    rw [ConvexBody.supportFun_smul, neg_one_smul,
      ← (InnerProductSpace.toDual ℝ _).apply_symm_apply f, ← map_neg,
      ← B.innerSupportFun_eq_supportFun_toDual u, ← B.innerSupportFun_eq_supportFun_toDual (-u)]
    rcases eq_or_ne u 0 with hu | hu
    · simp [hu]
    · rw [hB_val u hu, hB_val (-u) (neg_ne_zero.mpr hu), ← hcp_ne u hu,
        show 2 • c₀ - contactPoint K hK u - c₀ = -(contactPoint K hK u - c₀) by
          rw [two_smul]; abel, inner_neg_left, inner_neg_right, neg_neg])
  exact areConcentricSymmetric_iff.mpr ⟨c₀, by
    simpa [vadd_vadd] using (isSymmetricAbout_zero_iff.mpr (show -((-c₀) +ᵥ K) = (-c₀) +ᵥ K by
      ext z; simpa [B, ConvexBody.coe_smul] using
        Set.ext_iff.mp (congrArg (fun C : ConvexBody _ ↦ (C : Set _)) hB_eq) z)).vadd c₀, hsymL⟩

/-- **Theorem 1 (biconditional)**: $(K, L)$ is concentric centrally symmetric iff every $x \in L$
has a distinct partner $y \in L$ whose support double-cone is a translate of that at $x$. -/
theorem theorem_one_iff_areConcentricSymmetric {n : ℕ} (hn : 3 ≤ n)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    (hL : IsEmbeddedSphereOfDim n L) (hKL : K ⊆ TauCeti.filledHull L \ L) :
    AreConcentricSymmetric K L ↔
      ∀ x ∈ L, ∃ y ∈ L, y ≠ x ∧ ∃ p : EuclideanSpace ℝ (Fin n),
        supportDoubleCone K y = p +ᵥ supportDoubleCone K x := by
  refine ⟨fun hconc x hxL ↦ ?_, theorem_one_areConcentricSymmetric hn hK hL hKL⟩
  obtain ⟨c, hcK, hcL⟩ := areConcentricSymmetric_iff.mp hconc
  obtain ⟨z, hz⟩ := hK.isConvexBody.nonempty
  have hc_mem : c ∈ K := (by rw [midpoint_eq_smul_add, invOf_eq_inv, two_smul]; module :
      midpoint ℝ z (2 • c - z) = c) ▸
    hK.isConvexBody.convex.midpoint_mem hz (isSymmetricAbout_iff_forall.mp hcK z hz)
  have hy_ne : 2 • c - x ≠ x := fun hEq ↦ (hKL hc_mem).2 ((smul_right_injective _ two_ne_zero (by
    rw [two_smul, show x + x = (2 • c - x) + x by nth_rw 1 [← hEq], sub_add_cancel,
      ← Nat.cast_smul_eq_nsmul ℝ]; norm_num : (2 : ℝ) • x = (2 : ℝ) • c)) ▸ hxL)
  exact ⟨2 • c - x, isSymmetricAbout_iff_forall.mp hcL x hxL, hy_ne, 2 • c - 2 • x,
    supportDoubleCone_isSymmetricAbout hcK x⟩

/-- **Formalization note 1 (`` counterexample)**: without $y \ne x$, the condition
holds trivially with $y = x, p = 0$ for $K = \overline{B}_2(0) \cap \overline{B}_3((2,0,0))$
enclosed by $L = 3\mathbb{S}^2$. -/
theorem not_unrepaired_theorem_one :
    ∃ K L : Set (EuclideanSpace ℝ (Fin 3)), IsStrictlyConvexBody K ∧ IsEmbeddedSphereOfDim 3 L ∧
      K ⊆ TauCeti.filledHull L \ L ∧
      (∀ x ∈ L, ∃ y ∈ L, ∃ p : EuclideanSpace ℝ (Fin 3),
        supportDoubleCone K y = p +ᵥ supportDoubleCone K x) ∧ ¬ AreConcentricSymmetric K L := by
  let q : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 2
  let K : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 2 ∩ closedBall q 3
  let L : Set (EuclideanSpace ℝ (Fin 3)) := sphere (0 : EuclideanSpace ℝ (Fin 3)) 3
  have hq_norm : ‖q‖ = 2 := by simp [q, PiLp.norm_single]
  have hK : IsStrictlyConvexBody K := isStrictlyConvexBody_iff.mpr ⟨isConvexBody_iff.mpr
    ⟨(convex_closedBall 0 2).inter (convex_closedBall q 3),
      (isCompact_closedBall 0 2).inter (isCompact_closedBall q 3), ⟨0, mem_interior.mpr ⟨ball 0 1,
        fun z hz ↦ ⟨mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hz]),
          mem_closedBall.mpr ((dist_triangle z 0 q).trans (by
            rw [dist_zero_right, dist_zero_left, hq_norm]; linarith [mem_ball_zero_iff.mp hz]))⟩,
        isOpen_ball, mem_ball_zero_iff.mpr (by simp)⟩⟩⟩,
    (isStrictlyConvexBody_closedBall 0 (by norm_num)).strictConvex.inter
      (isStrictlyConvexBody_closedBall q (by norm_num)).strictConvex⟩
  have hL : IsEmbeddedSphereOfDim 3 L := isEmbeddedSphereOfDim_sphere 0 (by norm_num)
  refine ⟨K, L, hK, hL, fun z hz ↦ by
    rw [enclosure_sphere 0 (by norm_num : (0 : ℝ) < 3), mem_ball_zero_iff]
    exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz.1) (by norm_num),
    fun x hxL ↦ ⟨x, hxL, 0, (zero_vadd _ _).symm⟩, fun hconc ↦ ?_⟩
  obtain ⟨c, hcK, hcL⟩ := areConcentricSymmetric_iff.mp hconc
  have hc0 : c = 0 := eq_of_isSymmetricAbout_of_isBounded (hL.nonempty (by omega)) hL.isBounded
    hcL (isSymmetricAbout_iff_forall.mpr fun z hz ↦ by
      simpa only [L, smul_zero, zero_sub, mem_sphere_zero_iff_norm, norm_neg] using hz)
  have hdist : dist (-q) q ≤ 3 := mem_closedBall.mp (show -q ∈ K from
    (show 2 • c - q = -q by rw [hc0, smul_zero, zero_sub]) ▸ isSymmetricAbout_iff_forall.mp
      hcK q ⟨mem_closedBall_zero_iff.mpr hq_norm.le, mem_closedBall_self (by norm_num)⟩).2
  rw [dist_eq_norm, show -q - q = (-2 : ℝ) • q by module, norm_smul, hq_norm] at hdist
  norm_num at hdist

end Papers.arxiv_2108_01732
