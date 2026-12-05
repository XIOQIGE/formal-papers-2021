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

public import Papers.arxiv_2108_01732.GrazeRigidity

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Parallel-Chord Rigidity, Graze Inverse Homothety, and Parallel Sections

Lemma 3 (``, repaired: `lemma_three_parallel_chords_of_second_point`,
`lemma_three_parallel_chords_of_inter_enclosure`), Formalization note 3 (unrepaired statement
counterexample `not_unrepaired_lemma_three`), Lemma 5 (``), and Remark 1
(`conos_simetricos.tex:238`, `arXiv:2108.01732v1`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2108_01732

open Affine AffineSubspace Convex InnerProductSpace Metric Set Topology
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Parallel supporting hyperplane normals and opposite-nappe contact geometry -/

private lemma norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
    (hu : 0 < ‖u‖) : ‖‖u‖⁻¹ • u‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le), inv_mul_cancel₀ hu.ne']

private lemma vadd_hyperplane_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q v : E) (α : ℝ) : v +ᵥ {z : E | ⟪q, z⟫ = α} = {z : E | ⟪q, z⟫ = α + ⟪q, v⟫} := by
  ext z; simp only [mem_vadd_set, vadd_eq_add, mem_ofPred_eq]
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ by rw [← hwz, inner_add_right, hw, add_comm],
    fun hz ↦ ⟨z - v, by rw [inner_sub_right, hz]; ring, add_sub_cancel v z⟩⟩

private lemma supportingHyperplane_scale_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K H : Set E} (hK : IsStrictlyConvexBody K) {q u : E}
    (hu : u ≠ 0) {c α : ℝ} (hc : 0 < c) (hq : q = c • u) (hH : H = {z : E | ⟪q, z⟫ = α})
    (hle : ∀ z ∈ K, ⟪q, z⟫ ≤ α) {k : E} (hkK : k ∈ K) (hkH : k ∈ H) :
    H = {z : E | ⟪u, z⟫ = ⟪u, contactPoint K hK u⟫} ∧ contactPoint K hK u ∈ K ∩ H := by
  have hk_u : ⟪u, k⟫ = α / c := by
    have hq_k : ⟪q, k⟫ = α := by rwa [hH] at hkH
    rw [hq, real_inner_smul_left] at hq_k; exact (eq_div_iff hc.ne').mpr (by linarith)
  have hle_u : ∀ z ∈ K, ⟪u, z⟫ ≤ α / c := fun z hz ↦ by
    have hz' := hle z hz; rw [hq, real_inner_smul_left] at hz'; exact (le_div_iff₀' hc).mpr hz'
  obtain rfl := eq_contactPoint_of_mem_supportingHyperplane hK hu hle_u hkK hk_u
  refine ⟨?_, hkK, hkH⟩; ext z; simp only [hH, mem_ofPred_eq]
  rw [hq, real_inner_smul_left, ← mul_div_cancel₀ α hc.ne', ← hk_u, mul_right_inj' hc.ne']

private lemma opposite_normal_of_parallel_supportingHyperplanes {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K H₁ H₂ : Set E}
    (hK : IsStrictlyConvexBody K) (hH₁ : TauCeti.PDE.IsSupportingHyperplane K H₁)
    (hH₂ : TauCeti.PDE.IsSupportingHyperplane K H₂) (hne : H₁ ≠ H₂)
    (hpar : ∃ v : E, H₂ = v +ᵥ H₁) :
    ∃ u : E, ‖u‖ = 1 ∧ H₁ = {z : E | ⟪u, z⟫ = ⟪u, contactPoint K hK u⟫} ∧
      H₂ = {z : E | ⟪-u, z⟫ = ⟪-u, contactPoint K hK (-u)⟫} ∧
      contactPoint K hK u ∈ K ∩ H₁ ∧ contactPoint K hK (-u) ∈ K ∩ H₂ := by
  obtain ⟨q₁, α₁, hq₁_ne, hH₁_q, hle₁, ⟨k₁, hk₁K, hk₁H₁⟩⟩ :=
    (TauCeti.PDE.isSupportingHyperplane_iff K H₁).mp hH₁
  obtain ⟨q₂, α₂, hq₂_ne, hH₂_q, hle₂, ⟨k₂, hk₂K, hk₂H₂⟩⟩ :=
    (TauCeti.PDE.isSupportingHyperplane_iff K H₂).mp hH₂
  obtain ⟨v, hv⟩ := hpar
  have hH₂_q₁ : H₂ = {z : E | ⟪q₁, z⟫ = α₁ + ⟪q₁, v⟫} :=
    hv.trans (hH₁_q ▸ vadd_hyperplane_eq q₁ v α₁)
  have hk₂_q₁ : ⟪q₁, k₂⟫ = α₁ + ⟪q₁, v⟫ := by rwa [hH₂_q₁] at hk₂H₂
  have hk₂_q₂ : ⟪q₂, k₂⟫ = α₂ := by rwa [hH₂_q] at hk₂H₂
  let lam := ⟪q₂, q₁⟫ / ⟪q₁, q₁⟫
  have hq₂_eq : q₂ = lam • q₁ := by
    let w := q₂ - lam • q₁
    have hw₁ : ⟪q₁, w⟫ = 0 := by
      simp only [w, lam, inner_sub_right, real_inner_smul_right, real_inner_comm q₂ q₁]
      field_simp [inner_self_ne_zero.mpr hq₁_ne]; ring
    have hw₂ : ⟪q₂, w⟫ = 0 := by
      have hm : k₂ + w ∈ H₂ := by
        rw [hH₂_q₁, mem_ofPred_eq, inner_add_right, hk₂_q₁, hw₁, add_zero]
      rw [hH₂_q, mem_ofPred_eq, inner_add_right, hk₂_q₂] at hm; linarith
    have hww : ⟪w, w⟫ = 0 := by
      calc ⟪w, w⟫ = ⟪q₂ - lam • q₁, w⟫ := rfl
        _ = ⟪q₂, w⟫ - lam * ⟪q₁, w⟫ := by rw [inner_sub_left, real_inner_smul_left]
        _ = 0 := by rw [hw₁, hw₂, mul_zero, sub_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hww)
  have hlam_neg : lam < 0 := lt_of_le_of_ne (le_of_not_gt fun hgt ↦ by
    have hk₁_q₁ : ⟪q₁, k₁⟫ = α₁ := by rwa [hH₁_q] at hk₁H₁
    have hk₁_le := hle₂ k₁ hk₁K
    rw [hq₂_eq, real_inner_smul_left, hk₁_q₁, ← hk₂_q₂, hq₂_eq, real_inner_smul_left,
      hk₂_q₁] at hk₁_le
    have hαeq : α₁ = α₁ + ⟪q₁, v⟫ :=
      le_antisymm (le_of_mul_le_mul_left hk₁_le hgt) (hk₂_q₁ ▸ hle₁ k₂ hk₂K)
    exact hne (by rw [hH₁_q, hH₂_q₁, ← hαeq])) (fun h0 ↦ hq₂_ne (by rw [hq₂_eq, h0, zero_smul]))
  have hq₁_pos : 0 < ‖q₁‖ := norm_pos_iff.mpr hq₁_ne
  let u := ‖q₁‖⁻¹ • q₁
  have hu_norm : ‖u‖ = 1 := norm_inv_smul_eq_one hq₁_pos
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
  have hq₁_u : q₁ = ‖q₁‖ • u := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hq₁_pos.ne', one_smul]
  have hq₂_nu : q₂ = (-lam * ‖q₁‖) • (-u) := by
    conv_lhs => rw [hq₂_eq, hq₁_u]
    rw [smul_neg, neg_mul, neg_smul, neg_neg, mul_smul]
  obtain ⟨hH₁_eq, hk₁_c⟩ :=
    supportingHyperplane_scale_eq hK hu_ne hq₁_pos hq₁_u hH₁_q hle₁ hk₁K hk₁H₁
  obtain ⟨hH₂_eq, hk₂_c⟩ := supportingHyperplane_scale_eq hK (neg_ne_zero.mpr hu_ne)
    (mul_pos (neg_pos.mpr hlam_neg) hq₁_pos) hq₂_nu hH₂_q hle₂ hk₂K hk₂H₂
  exact ⟨u, hu_norm, hH₁_eq, hH₂_eq, hk₁_c, hk₂_c⟩

private lemma contactPoint_mem_graze_of_eq {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    {x u : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) (hu : u ≠ 0)
    (hxH : ⟪u, x⟫ = ⟪u, contactPoint K hK u⟫) : contactPoint K hK u ∈ graze K x := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  refine (mem_graze_iff_exists_supporting_unit hn hK.isConvexBody hx).mpr
    ⟨contactPoint_mem hK u, ‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (norm_inv_smul_eq_one hu_pos),
      fun z hz ↦ ?_, by rw [real_inner_smul_left, real_inner_smul_left, hxH]⟩
  rw [real_inner_smul_left, real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (inner_le_contactPoint hK u z hz) (inv_nonneg.mpr hu_pos.le)

private lemma contactPoint_neg_of_forwardVisualCone_eq_neg {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    {x y u : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) (hy : y ∉ K) (hu : u ≠ 0)
    (hcone : forwardVisualCone K y = -forwardVisualCone K x)
    (hxH : ⟪u, x⟫ = ⟪u, contactPoint K hK u⟫) :
    ⟪-u, y⟫ = ⟪-u, contactPoint K hK (-u)⟫ ∧ contactPoint K hK (-u) ∈ graze K y ∧
      0 < ‖contactPoint K hK (-u) - y‖ / ‖contactPoint K hK u - x‖ ∧
      contactPoint K hK (-u) - y =
        (‖contactPoint K hK (-u) - y‖ / ‖contactPoint K hK u - x‖) •
          (x - contactPoint K hK u) := by
  have hk_gr := contactPoint_mem_graze_of_eq hn hK hx hu hxH
  have hfr : frontier (-forwardVisualCone K x) = -frontier (forwardVisualCone K x) := by
    simpa [Homeomorph.neg, image_neg_eq_neg] using
      ((Homeomorph.neg (EuclideanSpace ℝ (Fin n))).image_frontier _).symm
  have hxk_cone : x - contactPoint K hK u ∈ forwardVisualCone K y :=
    (isClosed_forwardVisualCone hK.isConvexBody hy).frontier_subset (by
      rw [hcone, hfr, mem_neg, neg_sub]
      exact ((mem_graze_iff_frontier_forwardVisualCone hn hK.isConvexBody hx).mp hk_gr).2)
  obtain ⟨t, ht0, w, hwK, hxk_eq⟩ := mem_forwardVisualCone_iff.mp hxk_cone
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun ht ↦ hx (by
    have h0 : x - contactPoint K hK u = 0 := by rw [hxk_eq, ← ht, zero_smul]
    exact sub_eq_zero.mp h0 ▸ contactPoint_mem hK u)
  have hle_y : ∀ z ∈ K, ⟪-u, z⟫ ≤ ⟪-u, y⟫ := fun z hz ↦ by
    have hmem : y - z ∈ forwardVisualCone K x := by
      rw [← neg_mem_neg, ← hcone, neg_sub]
      exact mem_forwardVisualCone_iff.mpr ⟨1, zero_le_one, z, hz, (one_smul _ _).symm⟩
    obtain ⟨t', ht', z', hz'K, hyz_eq⟩ := mem_forwardVisualCone_iff.mp hmem
    have hle_yz : ⟪u, y - z⟫ ≤ 0 := by
      rw [hyz_eq, real_inner_smul_right]; refine mul_nonpos_of_nonneg_of_nonpos ht' ?_
      rw [inner_sub_right, hxH]; linarith [inner_le_contactPoint hK u z' hz'K]
    rw [inner_sub_right] at hle_yz; rw [inner_neg_left, inner_neg_left]; linarith
  have hw_eq : ⟪-u, w⟫ = ⟪-u, y⟫ := by
    have h0 : t * ⟪-u, w - y⟫ = 0 := by
      rw [← real_inner_smul_right, ← hxk_eq, inner_neg_left, inner_sub_right, hxH, sub_self,
        neg_zero]
    rw [inner_sub_right] at h0; linarith [(mul_eq_zero.mp h0).resolve_left ht_pos.ne']
  have hwl := eq_contactPoint_of_mem_supportingHyperplane hK (neg_ne_zero.mpr hu) hle_y hwK hw_eq
  have hyl : ⟪-u, y⟫ = ⟪-u, contactPoint K hK (-u)⟫ := hwl ▸ hw_eq.symm
  have hrel : contactPoint K hK (-u) - y = t⁻¹ • (x - contactPoint K hK u) := by
    rw [← hwl, hxk_eq, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
  have hr : ‖contactPoint K hK (-u) - y‖ / ‖contactPoint K hK u - x‖ = t⁻¹ := by
    have hkx_pos : 0 < ‖contactPoint K hK u - x‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_graze hK.isConvexBody.isClosed hx hk_gr))
    rw [hrel, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), norm_sub_rev,
      mul_div_cancel_right₀ _ hkx_pos.ne']
  exact ⟨hyl, contactPoint_mem_graze_of_eq hn hK hy (neg_ne_zero.mpr hu) hyl,
    hr ▸ inv_pos.mpr ht_pos, hr ▸ hrel⟩

private lemma inner_sub_lt_zero_of_contactPoint_ne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hK : IsStrictlyConvexBody K) {u₁ u₂ x : E}
    (hu₁ : u₁ ≠ 0) (hx : ⟪u₁, x⟫ = ⟪u₁, contactPoint K hK u₁⟫)
    (hne : contactPoint K hK u₁ ≠ contactPoint K hK u₂) :
    ⟪u₁, contactPoint K hK u₂ - x⟫ < 0 := by
  rw [inner_sub_right, hx]
  refine sub_neg.mpr (lt_of_le_of_ne (inner_le_contactPoint hK u₁ _ (contactPoint_mem hK u₂))
    fun hEq ↦ hne (eq_contactPoint_of_mem_supportingHyperplane hK hu₁
      (inner_le_contactPoint hK u₁) (contactPoint_mem hK u₂) hEq).symm)

private lemma right_coeff_eq_zero_of_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v₁ v₂ w : E} {a b c : ℝ}
    (heq : a • v₁ + b • v₂ = c • w) (hw : ⟪u, w⟫ = 0) (hv₁ : ⟪u, v₁⟫ = 0)
    (hv₂ : ⟪u, v₂⟫ ≠ 0) : b = 0 := by
  have hdot := congrArg (⟪u, ·⟫) heq
  simp only [inner_add_right, real_inner_smul_right, hw, hv₁, mul_zero, zero_add] at hdot
  exact (mul_eq_zero.mp hdot).resolve_right hv₂

private lemma left_coeff_eq_zero_of_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v₁ v₂ w : E} {a b c : ℝ}
    (heq : a • v₁ + b • v₂ = c • w) (hw : ⟪u, w⟫ = 0) (hv₂ : ⟪u, v₂⟫ = 0)
    (hv₁ : ⟪u, v₁⟫ ≠ 0) : a = 0 :=
  right_coeff_eq_zero_of_inner (add_comm (a • v₁) (b • v₂) ▸ heq) hw hv₂ hv₁

private lemma openSegment_invHom_center {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (x y : E) :
    (1 + r)⁻¹ • y + (r / (1 + r)) • x ∈ openSegment ℝ x y ∧ ∀ {k l : E}, l - y = r • (x - k) →
      ((1 + r)⁻¹ • y + (r / (1 + r)) • x) - r • (k - ((1 + r)⁻¹ • y + (r / (1 + r)) • x)) = l := by
  let c := (1 + r)⁻¹ • y + (r / (1 + r)) • x
  refine ⟨by rw [openSegment_eq_image₂]; exact ⟨(r / (1 + r), (1 + r)⁻¹),
    ⟨div_pos hr (by positivity), inv_pos.mpr (by positivity), by field_simp; ring⟩,
    by dsimp [c]; abel⟩, fun {k l} hkl ↦ ?_⟩
  have h1r : (1 + r) • c = y + r • x := by
    dsimp [c]; rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul,
      mul_div_cancel₀ _ (by positivity)]
  calc c - r • (k - c) = (1 + r) • c - r • k := by module
    _ = y + r • (x - k) := by rw [h1r]; module
    _ = l := by rw [← hkl]; abel

/-! ### 2. Lemma 3 (``, repaired) and Formalization note 3 counterexample -/

/-- **Lemma 3 (``, repaired)**: given distinct points $x, \bar{x} \notin K$ with
opposite-nappe partners $y, \bar{y} \notin K$ and two supporting hyperplanes $\Pi_1, \Pi_2$ of $K$
through $x$ and $\bar{x}$, the opposite parallel supporting hyperplanes $\Gamma_1 \ne \Pi_1$ and
$\Gamma_2 \ne \Pi_2$ have contact chord $[l_1, l_2]$ parallel to $[k_1, k_2]$. -/
theorem lemma_three_parallel_chords_of_second_point {n : ℕ} (hn : 3 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    {x y xbar ybar p q : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K) (hy : y ∉ K)
    (hxbar : xbar ∉ K) (hybar : ybar ∉ K) (hxy : y ≠ x) (hxybar : ybar ≠ xbar)
    (hxxbar : xbar ≠ x) (hC : supportDoubleCone K y = p +ᵥ supportDoubleCone K x)
    (hCbar : supportDoubleCone K ybar = q +ᵥ supportDoubleCone K xbar)
    {P₁ P₂ G₁ G₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hP₁ : TauCeti.PDE.IsSupportingHyperplane K P₁) (hP₂ : TauCeti.PDE.IsSupportingHyperplane K P₂)
    (hG₁ : TauCeti.PDE.IsSupportingHyperplane K G₁) (hG₂ : TauCeti.PDE.IsSupportingHyperplane K G₂)
    (hxP : x ∈ P₁ ∩ P₂) (hxbarP : xbar ∈ P₁ ∩ P₂)
    (hG₁_opp : G₁ ≠ P₁ ∧ ∃ v : EuclideanSpace ℝ (Fin n), G₁ = v +ᵥ P₁)
    (hG₂_opp : G₂ ≠ P₂ ∧ ∃ v : EuclideanSpace ℝ (Fin n), G₂ = v +ᵥ P₂)
    {k₁ k₂ l₁ l₂ : EuclideanSpace ℝ (Fin n)} (hk₁ : k₁ ∈ K ∩ P₁) (hk₂ : k₂ ∈ K ∩ P₂)
    (hl₁ : l₁ ∈ K ∩ G₁) (hl₂ : l₂ ∈ K ∩ G₂) : line[ℝ, k₁, k₂] ∥ line[ℝ, l₁, l₂] := by
  obtain ⟨u₁, hu₁_norm, hP₁_eq, hG₁_eq, hk₁_c, hl₁_c⟩ :=
    opposite_normal_of_parallel_supportingHyperplanes hK hP₁ hG₁ hG₁_opp.1.symm hG₁_opp.2
  obtain ⟨u₂, hu₂_norm, hP₂_eq, hG₂_eq, hk₂_c, hl₂_c⟩ :=
    opposite_normal_of_parallel_supportingHyperplanes hK hP₂ hG₂ hG₂_opp.1.symm hG₂_opp.2
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ by simp [h0] at hu₁_norm
  have hu₂_ne : u₂ ≠ 0 := fun h0 ↦ by simp [h0] at hu₂_norm
  obtain rfl := hK.eq_of_mem_supportingHyperplane hP₁ hk₁ hk₁_c
  obtain rfl := hK.eq_of_mem_supportingHyperplane hP₂ hk₂ hk₂_c
  obtain rfl := hK.eq_of_mem_supportingHyperplane hG₁ hl₁ hl₁_c
  obtain rfl := hK.eq_of_mem_supportingHyperplane hG₂ hl₂ hl₂_c
  have hcone :=
    forwardVisualCone_eq_neg_of_supportDoubleCone_eq_vadd hn hK.isConvexBody hx hy hxy hC
  have hconebar := forwardVisualCone_eq_neg_of_supportDoubleCone_eq_vadd hn hK.isConvexBody
    hxbar hybar hxybar hCbar
  have hx₁ : ⟪u₁, x⟫ = ⟪u₁, contactPoint K hK u₁⟫ := by have h := hxP.1; rwa [hP₁_eq] at h
  have hx₂ : ⟪u₂, x⟫ = ⟪u₂, contactPoint K hK u₂⟫ := by have h := hxP.2; rwa [hP₂_eq] at h
  have hxbar₁ : ⟪u₁, xbar⟫ = ⟪u₁, contactPoint K hK u₁⟫ := by
    have h := hxbarP.1; rwa [hP₁_eq] at h
  have hxbar₂ : ⟪u₂, xbar⟫ = ⟪u₂, contactPoint K hK u₂⟫ := by
    have h := hxbarP.2; rwa [hP₂_eq] at h
  obtain ⟨hy₁, _, hs₁_pos, hs₁⟩ :=
    contactPoint_neg_of_forwardVisualCone_eq_neg (by omega) hK hx hy hu₁_ne hcone hx₁
  obtain ⟨_, _, _, hs₂⟩ :=
    contactPoint_neg_of_forwardVisualCone_eq_neg (by omega) hK hx hy hu₂_ne hcone hx₂
  obtain ⟨_, _, _, ht₁⟩ :=
    contactPoint_neg_of_forwardVisualCone_eq_neg (by omega) hK hxbar hybar hu₁_ne hconebar hxbar₁
  obtain ⟨_, _, _, ht₂⟩ :=
    contactPoint_neg_of_forwardVisualCone_eq_neg (by omega) hK hxbar hybar hu₂_ne hconebar hxbar₂
  set s₁ := ‖contactPoint K hK (-u₁) - y‖ / ‖contactPoint K hK u₁ - x‖
  set s₂ := ‖contactPoint K hK (-u₂) - y‖ / ‖contactPoint K hK u₂ - x‖
  set t₁ := ‖contactPoint K hK (-u₁) - ybar‖ / ‖contactPoint K hK u₁ - xbar‖
  set t₂ := ‖contactPoint K hK (-u₂) - ybar‖ / ‖contactPoint K hK u₂ - xbar‖
  by_cases hk_eq : contactPoint K hK u₁ = contactPoint K hK u₂
  · have hl_rel : contactPoint K hK (-u₂) - y = (s₂ / s₁) • (contactPoint K hK (-u₁) - y) := by
      rw [hs₂, ← hk_eq, hs₁, smul_smul, div_mul_cancel₀ _ hs₁_pos.ne']
    have hl₂_in : contactPoint K hK (-u₂) ∈ G₁ := by
      rw [hG₁_eq, mem_ofPred_eq]
      have h0 : ⟪-u₁, contactPoint K hK (-u₂) - y⟫ = 0 := by
        rw [hl_rel, real_inner_smul_right, inner_sub_right, hy₁, sub_self, mul_zero]
      rw [inner_sub_right] at h0; linarith
    have hl_eq := hK.eq_of_mem_supportingHyperplane hG₁ hl₁_c ⟨hl₂_c.1, hl₂_in⟩
    exact AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul'.mpr
      ⟨1, by simp [hk_eq, hl_eq]⟩
  · have hu₁_lt := inner_sub_lt_zero_of_contactPoint_ne hK hu₁_ne hx₁ hk_eq
    have hu₂_lt := inner_sub_lt_zero_of_contactPoint_ne hK hu₂_ne hx₂ (Ne.symm hk_eq)
    have hl_diff₁ : contactPoint K hK (-u₁) - contactPoint K hK (-u₂) =
        s₁ • (x - contactPoint K hK u₁) - s₂ • (x - contactPoint K hK u₂) := by
      rw [← sub_sub_sub_cancel_right _ _ y, hs₁, hs₂]
    have hl_diff₂ : contactPoint K hK (-u₁) - contactPoint K hK (-u₂) =
        t₁ • (xbar - contactPoint K hK u₁) - t₂ • (xbar - contactPoint K hK u₂) := by
      rw [← sub_sub_sub_cancel_right _ _ ybar, ht₁, ht₂]
    have hvec : (t₁ - s₁) • (contactPoint K hK u₁ - x) +
        (-(t₂ - s₂)) • (contactPoint K hK u₂ - x) = (t₁ - t₂) • (xbar - x) := by
      rw [← sub_eq_zero]
      calc (t₁ - s₁) • (contactPoint K hK u₁ - x) + (-(t₂ - s₂)) • (contactPoint K hK u₂ - x) -
              (t₁ - t₂) • (xbar - x)
          = (s₁ • (x - contactPoint K hK u₁) - s₂ • (x - contactPoint K hK u₂)) -
              (t₁ • (xbar - contactPoint K hK u₁) - t₂ • (xbar - contactPoint K hK u₂)) := by
            module
        _ = 0 := sub_eq_zero.mpr (hl_diff₁.symm.trans hl_diff₂)
    have ht₂_eq : t₂ = s₂ := by
      have h := right_coeff_eq_zero_of_inner hvec (by rw [inner_sub_right, hxbar₁, hx₁, sub_self])
        (by rw [inner_sub_right, hx₁, sub_self]) hu₁_lt.ne
      linarith
    have ht₁_eq : t₁ = s₁ := left_coeff_eq_zero_of_inner hvec
      (by rw [inner_sub_right, hxbar₂, hx₂, sub_self])
      (by rw [inner_sub_right, hx₂, sub_self]) hu₂_lt.ne |> fun h ↦ by linarith
    rw [ht₁_eq, ht₂_eq] at hvec; simp only [sub_self, neg_zero, zero_smul, add_zero] at hvec
    have hs₁₂ : s₁ = s₂ := sub_eq_zero.mp ((smul_eq_zero.mp hvec.symm).resolve_right
      (sub_ne_zero.mpr hxxbar))
    refine AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul'.mpr
      ⟨Units.mk0 (-s₁) (neg_ne_zero.mpr hs₁_pos.ne'), ?_⟩
    rw [Units.smul_def, Units.val_mk0, vsub_eq_sub, vsub_eq_sub,
      ← neg_sub (contactPoint K hK (-u₁)), hl_diff₁, ← hs₁₂]; module

private noncomputable def vec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 + c • EuclideanSpace.single 2 1

private lemma vec3_inner (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪vec3 a₁ b₁ c₁, vec3 a₂ b₂ c₂⟫ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  have h20 : vec3 a₂ b₂ c₂ 0 = a₂ := by simp [vec3]
  have h21 : vec3 a₂ b₂ c₂ 1 = b₂ := by simp [vec3]
  have h22 : vec3 a₂ b₂ c₂ 2 = c₂ := by simp [vec3]
  nth_rw 1 [vec3]; simp only [inner_add_left, real_inner_smul_left,
    EuclideanSpace.inner_single_left, conj_trivial, one_mul, h20, h21, h22]

private lemma vec3_norm_sq (a b c : ℝ) : ‖vec3 a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, vec3_inner]; ring

/-- **Formalization note 3 (unrepaired statement counterexample)**: without $\Gamma_i \ne \Pi_i$,
Lemma 3 fails in $\mathbb{R}^3$ for $K = \overline{B}_1(0)$ and $L = 2\mathbb{S}^2$ when
$\Gamma_1 = \Pi_1$ and $\Gamma_2 \ne \Pi_2$. -/
theorem not_unrepaired_lemma_three :
    ∃ K L : Set (EuclideanSpace ℝ (Fin 3)), ∃ x y xbar ybar p q : EuclideanSpace ℝ (Fin 3),
      ∃ P₁ P₂ G₁ G₂ : Set (EuclideanSpace ℝ (Fin 3)), ∃ k₁ k₂ l₁ l₂ : EuclideanSpace ℝ (Fin 3),
        IsStrictlyConvexBody K ∧ IsEmbeddedSphereOfDim 3 L ∧ K ⊆ TauCeti.filledHull L \ L ∧
        x ∈ L ∧ y ∈ L ∧ y ≠ x ∧ xbar ∈ L ∧ ybar ∈ L ∧ ybar ≠ xbar ∧ xbar ≠ x ∧
        supportDoubleCone K y = p +ᵥ supportDoubleCone K x ∧
        supportDoubleCone K ybar = q +ᵥ supportDoubleCone K xbar ∧
        TauCeti.PDE.IsSupportingHyperplane K P₁ ∧ TauCeti.PDE.IsSupportingHyperplane K P₂ ∧
        TauCeti.PDE.IsSupportingHyperplane K G₁ ∧ TauCeti.PDE.IsSupportingHyperplane K G₂ ∧
        P₁ ≠ P₂ ∧ x ∈ P₁ ∩ P₂ ∧ xbar ∈ P₁ ∩ P₂ ∧
        (P₁ ∩ P₂ ∩ (TauCeti.filledHull L \ L)).Nonempty ∧
        (∃ v : EuclideanSpace ℝ (Fin 3), G₁ = v +ᵥ P₁) ∧
        (∃ v : EuclideanSpace ℝ (Fin 3), G₂ = v +ᵥ P₂) ∧
        k₁ ∈ K ∩ P₁ ∧ k₂ ∈ K ∩ P₂ ∧ l₁ ∈ K ∩ G₁ ∧ l₂ ∈ K ∩ G₂ ∧
        ¬ (line[ℝ, k₁, k₂] ∥ line[ℝ, l₁, l₂]) := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 1
  let L : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 2
  let x := vec3 2 0 0
  let xbar := vec3 (-2 / 5) (4 * Real.sqrt 3 / 5) (4 * Real.sqrt 3 / 5)
  let k₁ := vec3 (1 / 2) (Real.sqrt 3 / 2) 0
  let k₂ := vec3 (1 / 2) 0 (Real.sqrt 3 / 2)
  let P₁ : Set (EuclideanSpace ℝ (Fin 3)) := {z | ⟪k₁, z⟫ = 1}
  let P₂ : Set (EuclideanSpace ℝ (Fin 3)) := {z | ⟪k₂, z⟫ = 1}
  let G₂ : Set (EuclideanSpace ℝ (Fin 3)) := {z | ⟪-k₂, z⟫ = 1}
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnsq : ∀ {v : EuclideanSpace ℝ (Fin 3)} {r : ℝ}, 0 ≤ r → ‖v‖ ^ 2 = r ^ 2 → ‖v‖ = r :=
    fun {v} {r} hr h ↦ by nlinarith [norm_nonneg v]
  have hk₁_norm : ‖k₁‖ = 1 :=
    hnsq zero_le_one (by dsimp [k₁]; rw [vec3_norm_sq]; simp only [div_pow, hsq3]; norm_num)
  have hk₂_norm : ‖k₂‖ = 1 :=
    hnsq zero_le_one (by dsimp [k₂]; rw [vec3_norm_sq]; simp only [div_pow, hsq3]; norm_num)
  have hx_norm : ‖x‖ = 2 := hnsq zero_le_two (by dsimp [x]; rw [vec3_norm_sq]; norm_num)
  have hxbar_norm : ‖xbar‖ = 2 :=
    hnsq zero_le_two (by dsimp [xbar]; rw [vec3_norm_sq]; ring_nf; rw [hsq3]; norm_num)
  have hsymK : IsSymmetricAbout (0 : EuclideanSpace ℝ (Fin 3)) K :=
    isSymmetricAbout_zero_iff.mpr (by ext w; simp [K])
  have hcone_neg : ∀ z : EuclideanSpace ℝ (Fin 3),
      supportDoubleCone K (-z) = (-z - z) +ᵥ supportDoubleCone K z := fun z ↦ by
    have h := supportDoubleCone_isSymmetricAbout hsymK z
    rwa [smul_zero, zero_sub, zero_sub, show -(2 • z) = -z - z by rw [two_smul]; abel] at h
  have hsupp : ∀ {v : EuclideanSpace ℝ (Fin 3)}, ‖v‖ = 1 →
      TauCeti.PDE.IsSupportingHyperplane K {z | ⟪v, z⟫ = 1} ∧ v ∈ K ∩ {z | ⟪v, z⟫ = 1} :=
    fun {v} hv ↦
      have hm : v ∈ K ∩ {z | ⟪v, z⟫ = 1} := ⟨mem_closedBall_zero_iff.mpr hv.le,
        by rw [mem_ofPred_eq, real_inner_self_eq_norm_sq, hv, one_pow]⟩
      ⟨(TauCeti.PDE.isSupportingHyperplane_iff K _).mpr ⟨v, 1, fun h0 ↦ by simp [h0] at hv, rfl,
        fun z hz ↦ (real_inner_le_norm v z).trans
          (by rw [hv, one_mul]; exact mem_closedBall_zero_iff.mp hz), ⟨v, hm.1, hm.2⟩⟩, hm⟩
  have hx₁ : ⟪k₁, x⟫ = 1 := by dsimp [k₁, x]; rw [vec3_inner]; norm_num
  have hx₂ : ⟪k₂, x⟫ = 1 := by dsimp [k₂, x]; rw [vec3_inner]; norm_num
  have hxbar₁ : ⟪k₁, xbar⟫ = 1 := by
    dsimp [k₁, xbar]; rw [vec3_inner]; ring_nf; rw [hsq3]; norm_num
  have hxbar₂ : ⟪k₂, xbar⟫ = 1 := by
    dsimp [k₂, xbar]; rw [vec3_inner]; ring_nf; rw [hsq3]; norm_num
  have hmid_mem : midpoint ℝ x xbar ∈ P₁ ∩ P₂ ∩ (TauCeti.filledHull L \ L) := by
    rw [enclosure_sphere 0 zero_lt_two]; refine ⟨⟨?_, ?_⟩, mem_ball_zero_iff.mpr ?_⟩
    · simp only [P₁, mem_ofPred_eq, midpoint_eq_smul_add, real_inner_smul_right, inner_add_right,
        hx₁, hxbar₁, invOf_eq_inv]; norm_num
    · simp only [P₂, mem_ofPred_eq, midpoint_eq_smul_add, real_inner_smul_right, inner_add_right,
        hx₂, hxbar₂, invOf_eq_inv]; norm_num
    · have hxxb : ⟪x, xbar⟫ = -4 / 5 := by dsimp [x, xbar]; rw [vec3_inner]; ring
      have hsq : ‖midpoint ℝ x xbar‖ ^ 2 < 4 := by
        rw [midpoint_eq_smul_add, invOf_eq_inv, ← real_inner_self_eq_norm_sq,
          real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
          inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx_norm,
          hxbar_norm, (real_inner_comm x xbar).trans hxxb, hxxb]; norm_num
      nlinarith [norm_nonneg (midpoint ℝ x xbar)]
  have hG₂_par : G₂ = ((-2 : ℝ) • k₂) +ᵥ P₂ := by
    rw [show P₂ = {z | ⟪k₂, z⟫ = 1} from rfl, vadd_hyperplane_eq, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hk₂_norm]
    ext z; simp only [G₂, mem_ofPred_eq, inner_neg_left]; constructor <;> intro h <;> linarith
  have hk₁₂_ne : k₁ ≠ k₂ := fun hEq ↦ by
    have hsqrt : Real.sqrt 3 / 2 = 0 := by
      simpa [k₁, k₂, vec3] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) hEq
    linarith [show (0 : ℝ) < Real.sqrt 3 / 2 by positivity]
  have hP_ne : P₁ ≠ P₂ := fun hEq ↦ by
    have hk₁_in : k₁ ∈ P₂ := hEq ▸ (hsupp hk₁_norm).2.2
    have h1 : ⟪k₂, k₁⟫ = 1 / 4 := by dsimp [k₁, k₂]; rw [vec3_inner]; norm_num
    rw [mem_ofPred_eq] at hk₁_in; linarith
  have hne0 : ∀ {v₁ v₂ : EuclideanSpace ℝ (Fin 3)}, v₁ 0 ≠ v₂ 0 → v₁ ≠ v₂ :=
    fun hne hEq ↦ hne (congrArg (· 0) hEq)
  refine ⟨K, L, x, -x, xbar, -xbar, -x - x, -xbar - xbar, P₁, P₂, P₁, G₂, k₁, k₂, k₁, -k₂,
    isStrictlyConvexBody_closedBall 0 zero_lt_one, isEmbeddedSphereOfDim_sphere 0 zero_lt_two,
    (enclosure_sphere 0 zero_lt_two).symm ▸ closedBall_subset_ball (by norm_num),
    mem_sphere_zero_iff_norm.mpr hx_norm, mem_sphere_zero_iff_norm.mpr (by simpa using hx_norm),
    hne0 (by simp [x, vec3]; norm_num), mem_sphere_zero_iff_norm.mpr hxbar_norm,
    mem_sphere_zero_iff_norm.mpr (by simpa using hxbar_norm), hne0 (by simp [xbar, vec3]; norm_num),
    hne0 (by simp [x, xbar, vec3]; norm_num), hcone_neg x, hcone_neg xbar,
    (hsupp hk₁_norm).1, (hsupp hk₂_norm).1, (hsupp hk₁_norm).1,
    (hsupp (by simpa using hk₂_norm)).1, hP_ne, ⟨hx₁, hx₂⟩, ⟨hxbar₁, hxbar₂⟩,
    ⟨_, hmid_mem⟩, ⟨0, (zero_vadd _ _).symm⟩, ⟨(-2 : ℝ) • k₂, hG₂_par⟩,
    (hsupp hk₁_norm).2, (hsupp hk₂_norm).2, (hsupp hk₁_norm).2,
    (hsupp (by simpa using hk₂_norm)).2, fun hpar ↦ ?_⟩
  obtain ⟨c, hc⟩ := AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul'.mp hpar
  rw [Units.smul_def, vsub_eq_sub, vsub_eq_sub] at hc
  have h0 : ⟪k₂ - k₁, -k₂ - k₁⟫ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_neg_right, inner_neg_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hk₁_norm, hk₂_norm,
      real_inner_comm k₁ k₂]; ring
  have hdot := congrArg (⟪k₂ - k₁, ·⟫) hc
  rw [h0, real_inner_smul_right, real_inner_self_eq_norm_sq] at hdot
  exact (mul_eq_zero.mp hdot).elim c.ne_zero
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hk₁₂_ne.symm))).ne'

/-! ### 3. Lemma 5 (``): local parallel-chord propagation and inverse homothety -/

private lemma exists_mem_inter_two_planes_ne {n : ℕ} (hn : 3 ≤ n)
    {L : Set (EuclideanSpace ℝ (Fin n))} (hL : IsEmbeddedSphereOfDim n L)
    {z x u₀ u₁ : EuclideanSpace ℝ (Fin n)} {α₀ α₁ : ℝ}
    (hz_enc : z ∈ TauCeti.filledHull L \ L) (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ≠ 0)
    (hz₀ : ⟪u₀, z⟫ = α₀) (hz₁ : ⟪u₁, z⟫ = α₁) :
    ∃ xbar ∈ L, xbar ≠ x ∧ ⟪u₀, xbar⟫ = α₀ ∧ ⟪u₁, xbar⟫ = α₁ := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {u₀, u₁}
  have hW_nontriv : Nontrivial Wᗮ := (@Module.finrank_pos_iff ℝ _ _ _ _ _).mp (by
    have hsp : W = Submodule.span ℝ {u₀} ⊔ Submodule.span ℝ {u₁} := by
      dsimp [W]; rw [← Submodule.span_union, singleton_union]
    have hs₀ := finrank_span_singleton (K := ℝ) hu₀
    have hs₁ := finrank_span_singleton (K := ℝ) hu₁
    have hW_le : Module.finrank ℝ W ≤ 2 := by
      rw [hsp]; linarith [Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span ℝ {u₀}) (Submodule.span ℝ {u₁}), hs₀, hs₁]
    have hW_orth := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace_fin] at hW_orth; omega)
  obtain ⟨wV, hwV_ne⟩ := exists_ne (0 : Wᗮ)
  have hw_ne : (wV : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦ hwV_ne (Subtype.ext h0)
  have hu₀_w : ⟪u₀, (wV : EuclideanSpace ℝ (Fin n))⟫ = 0 :=
    (Submodule.mem_orthogonal W wV).mp wV.2 u₀ (Submodule.subset_span (mem_insert u₀ _))
  have hu₁_w : ⟪u₁, (wV : EuclideanSpace ℝ (Fin n))⟫ = 0 := (Submodule.mem_orthogonal W wV).mp
    wV.2 u₁ (Submodule.subset_span (mem_insert_of_mem u₀ rfl))
  have himp : ∀ {c : ℝ} {v : EuclideanSpace ℝ (Fin n)},
      ⟪u₀, v⟫ = 0 → ⟪u₁, v⟫ = 0 → ⟪u₀, z + c • v⟫ = α₀ ∧ ⟪u₁, z + c • v⟫ = α₁ := fun h0 h1 ↦
    ⟨by rw [inner_add_right, real_inner_smul_right, h0, mul_zero, add_zero, hz₀],
     by rw [inner_add_right, real_inner_smul_right, h1, mul_zero, add_zero, hz₁]⟩
  obtain ⟨tP, htP_pos, hxP_L⟩ := exists_pos_smul_mem_of_mem_enclosure hL hz_enc hw_ne
  obtain ⟨tN, htN_pos, hxN_L⟩ :=
    exists_pos_smul_mem_of_mem_enclosure hL hz_enc (neg_ne_zero.mpr hw_ne)
  by_cases hP : z + tP • (wV : EuclideanSpace ℝ (Fin n)) = x
  · refine ⟨z + tN • -(wV : EuclideanSpace ℝ (Fin n)), hxN_L, fun hN ↦ hw_ne ?_,
      himp (by rw [inner_neg_right, hu₀_w, neg_zero]) (by rw [inner_neg_right, hu₁_w, neg_zero])⟩
    have hsum : (tP + tN) • (wV : EuclideanSpace ℝ (Fin n)) = 0 := by
      calc (tP + tN) • (wV : EuclideanSpace ℝ (Fin n))
          = (z + tP • (wV : _)) - (z + tN • -(wV : _)) := by module
        _ = 0 := by rw [hP, hN, sub_self]
    exact (smul_eq_zero.mp hsum).resolve_left (by positivity)
  · exact ⟨z + tP • (wV : EuclideanSpace ℝ (Fin n)), hxP_L, hP, himp hu₀_w hu₁_w⟩

/-- **Lemma 3 (``, repaired, enclosure form)**: for a strictly convex body
$K \subseteq \mathrm{filledHull}(L) \setminus L$ enclosed by an embedded $(n - 1)$-sphere
$L \subseteq \mathbb{R}^n$ ($n \ge 3$) satisfying the opposite-cone condition, if $x, y \in L$
with $y \ne x$ satisfy `supportDoubleCone K y = p +ᵥ supportDoubleCone K x`, and supporting
hyperplanes $\Pi_1, \Pi_2$ through $x$ have $\Pi_1 \cap \Pi_2$ meeting $\mathrm{filledHull}(L)
\setminus L$, then the opposite parallel supporting hyperplanes $\Gamma_1 \ne \Pi_1$ and
$\Gamma_2 \ne \Pi_2$ have contact chord $[l_1, l_2]$ parallel to $[k_1, k_2]$. -/
theorem lemma_three_parallel_chords_of_inter_enclosure {n : ℕ} (hn : 3 ≤ n)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    (hL : IsEmbeddedSphereOfDim n L) (hKL : K ⊆ TauCeti.filledHull L \ L)
    (hcone : ∀ z ∈ L, ∃ w ∈ L, w ≠ z ∧ ∃ q : EuclideanSpace ℝ (Fin n),
      supportDoubleCone K w = q +ᵥ supportDoubleCone K z)
    {x y p : EuclideanSpace ℝ (Fin n)} (hxL : x ∈ L) (hyL : y ∈ L) (hxy : y ≠ x)
    (hC : supportDoubleCone K y = p +ᵥ supportDoubleCone K x)
    {P₁ P₂ G₁ G₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hP₁ : TauCeti.PDE.IsSupportingHyperplane K P₁) (hP₂ : TauCeti.PDE.IsSupportingHyperplane K P₂)
    (hG₁ : TauCeti.PDE.IsSupportingHyperplane K G₁) (hG₂ : TauCeti.PDE.IsSupportingHyperplane K G₂)
    (hxP : x ∈ P₁ ∩ P₂) (hinter : (P₁ ∩ P₂ ∩ (TauCeti.filledHull L \ L)).Nonempty)
    (hG₁_opp : G₁ ≠ P₁ ∧ ∃ v : EuclideanSpace ℝ (Fin n), G₁ = v +ᵥ P₁)
    (hG₂_opp : G₂ ≠ P₂ ∧ ∃ v : EuclideanSpace ℝ (Fin n), G₂ = v +ᵥ P₂)
    {k₁ k₂ l₁ l₂ : EuclideanSpace ℝ (Fin n)} (hk₁ : k₁ ∈ K ∩ P₁) (hk₂ : k₂ ∈ K ∩ P₂)
    (hl₁ : l₁ ∈ K ∩ G₁) (hl₂ : l₂ ∈ K ∩ G₂) : line[ℝ, k₁, k₂] ∥ line[ℝ, l₁, l₂] := by
  obtain ⟨u₁, α₁, hu₁_ne, hP₁_eq, _, _⟩ := (TauCeti.PDE.isSupportingHyperplane_iff K P₁).mp hP₁
  obtain ⟨u₂, α₂, hu₂_ne, hP₂_eq, _, _⟩ := (TauCeti.PDE.isSupportingHyperplane_iff K P₂).mp hP₂
  obtain ⟨z, ⟨hzP₁, hzP₂⟩, hz_enc⟩ := hinter
  have hz₁ : ⟪u₁, z⟫ = α₁ := by rwa [hP₁_eq] at hzP₁
  have hz₂ : ⟪u₂, z⟫ = α₂ := by rwa [hP₂_eq] at hzP₂
  obtain ⟨xbar, hxbarL, hxbar_ne, hxbar₁, hxbar₂⟩ :=
    exists_mem_inter_two_planes_ne hn hL hz_enc hu₁_ne hu₂_ne hz₁ hz₂
  have hxbarP : xbar ∈ P₁ ∩ P₂ := ⟨by rw [hP₁_eq]; exact hxbar₁, by rw [hP₂_eq]; exact hxbar₂⟩
  obtain ⟨ybar, hybarL, hybar_ne, _, hCbar⟩ := hcone xbar hxbarL
  exact lemma_three_parallel_chords_of_second_point hn hK (fun h ↦ (hKL h).2 hxL)
    (fun h ↦ (hKL h).2 hyL) (fun h ↦ (hKL h).2 hxbarL) (fun h ↦ (hKL h).2 hybarL)
    hxy hybar_ne hxbar_ne hC hCbar hP₁ hP₂ hG₁ hG₂ hxP hxbarP hG₁_opp hG₂_opp hk₁ hk₂ hl₁ hl₂

private lemma contactPoint_opp_hyperplanes {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hK : IsStrictlyConvexBody K) {u : E} (hu : u ≠ 0) :
    {z : E | ⟪-u, z⟫ = ⟪-u, contactPoint K hK (-u)⟫} ≠
        {z : E | ⟪u, z⟫ = ⟪u, contactPoint K hK u⟫} ∧
      ∃ v : E, {z : E | ⟪-u, z⟫ = ⟪-u, contactPoint K hK (-u)⟫} =
        v +ᵥ {z : E | ⟪u, z⟫ = ⟪u, contactPoint K hK u⟫} := by
  obtain ⟨p₀, hp₀⟩ := hK.isConvexBody.nonempty_interior
  have h1 := inner_lt_of_mem_interior_of_supportingHyperplane
    hu (inner_le_contactPoint hK u) hp₀
  have h2 := inner_lt_of_mem_interior_of_supportingHyperplane
    (neg_ne_zero.mpr hu) (inner_le_contactPoint hK (-u)) hp₀
  rw [inner_neg_left, inner_neg_left] at h2
  refine ⟨fun hEq ↦ ?_, contactPoint K hK (-u) - contactPoint K hK u, ?_⟩
  · have hm := Set.ext_iff.mp hEq (contactPoint K hK u)
    simp only [mem_ofPred_eq, iff_true, inner_neg_left] at hm; linarith
  · rw [vadd_hyperplane_eq]; ext z
    simp only [mem_ofPred_eq, inner_neg_left, inner_sub_right]; constructor <;> intro h <;> linarith

/-- **Lemma 5 (``)**: for a strictly convex body
$K \subseteq \mathrm{filledHull}(L) \setminus L$ enclosed by an embedded $(n - 1)$-sphere
$L \subseteq \mathbb{R}^n$ ($n \ge 3$) satisfying the opposite-cone condition, if $x, y \in L$
with $y \ne x$ satisfy `supportDoubleCone K y = p +ᵥ supportDoubleCone K x`, then `graze K x` and
`graze K y` are inversely homothetic with center in `openSegment ℝ x y`. -/
theorem lemma_five_graze_inversely_homothetic {n : ℕ} (hn : 3 ≤ n)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    (hL : IsEmbeddedSphereOfDim n L) (hKL : K ⊆ TauCeti.filledHull L \ L)
    (hcone : ∀ z ∈ L, ∃ w ∈ L, w ≠ z ∧ ∃ q : EuclideanSpace ℝ (Fin n),
      supportDoubleCone K w = q +ᵥ supportDoubleCone K z)
    {x y p : EuclideanSpace ℝ (Fin n)} (hxL : x ∈ L) (hyL : y ∈ L) (hyx : y ≠ x)
    (hC : supportDoubleCone K y = p +ᵥ supportDoubleCone K x) :
    ∃ c ∈ openSegment ℝ x y, ∃ r : ℝ,
      IsInverseHomotheticWith c r (graze K x) (graze K y) := by
  have hxK : x ∉ K := fun hx ↦ (hKL hx).2 hxL
  have hyK : y ∉ K := fun hy ↦ (hKL hy).2 hyL
  have hcone_xy :=
    forwardVisualCone_eq_neg_of_supportDoubleCone_eq_vadd hn hK.isConvexBody hxK hyK hyx hC
  let Nx : Set (EuclideanSpace ℝ (Fin n)) := frontier (dualVisualCone K x) ∩ sphere 0 1
  have hNx_conn := isConnected_frontier_dualVisualCone_inter_sphere hn hK.isConvexBody hxK
  have hNx_eq := frontier_dualVisualCone_inter_sphere_eq hK.isConvexBody hxK
  have hmem_Nx : ∀ {w}, w ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      ⟪w, x⟫ = ⟪w, contactPoint K hK w⟫ → w ∈ Nx := fun {w} hw_sph hw_eq ↦ by
    dsimp only [Nx]; rw [hNx_eq]
    refine ⟨hw_sph, fun z hz ↦ ?_, ⟨contactPoint K hK w, contactPoint_mem hK w, ?_⟩⟩
    · rw [inner_sub_right, hw_eq]; exact sub_nonpos.mpr (inner_le_contactPoint hK w z hz)
    · rw [inner_sub_right, hw_eq, sub_self]
  let F : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun u ↦ ‖contactPoint K hK (-u) - y‖ / ‖contactPoint K hK u - x‖
  have hNx_prop : ∀ u ∈ Nx, ‖u‖ = 1 ∧ u ≠ 0 ∧ ⟪u, x⟫ = ⟪u, contactPoint K hK u⟫ ∧
      ⟪-u, y⟫ = ⟪-u, contactPoint K hK (-u)⟫ ∧ 0 < F u ∧
      contactPoint K hK (-u) - y = F u • (x - contactPoint K hK u) := fun u hu ↦ by
    dsimp only [Nx] at hu; rw [hNx_eq] at hu
    obtain ⟨hu_sph, hle, k₀, hk₀K, hk₀_eq⟩ := hu
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sph
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
    have hx_c : ⟪u, x⟫ = ⟪u, contactPoint K hK u⟫ := by
      have hle_x : ∀ z ∈ K, ⟪u, z⟫ ≤ ⟪u, x⟫ := fun z hz ↦ by
        have := hle z hz; rw [inner_sub_right] at this; linarith
      have hk₀_eq' : ⟪u, k₀⟫ = ⟪u, x⟫ := by rw [inner_sub_right] at hk₀_eq; linarith
      exact eq_contactPoint_of_mem_supportingHyperplane hK hu_ne hle_x hk₀K hk₀_eq' ▸ hk₀_eq'.symm
    obtain ⟨hy_c, _, hF_pos, hF_eq⟩ :=
      contactPoint_neg_of_forwardVisualCone_eq_neg (by omega) hK hxK hyK hu_ne hcone_xy hx_c
    exact ⟨hu_norm, hu_ne, hx_c, hy_c, hF_pos, hF_eq⟩
  have hF_cont : ContinuousOn F Nx :=
    (((continuousOn_contactPoint hK).comp continuousOn_neg fun u hu ↦
      neg_ne_zero.mpr (hNx_prop u hu).2.1).sub continuousOn_const).norm.div
      (((continuousOn_contactPoint hK).mono fun u hu ↦ (hNx_prop u hu).2.1).sub
        continuousOn_const).norm fun u hu ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne_of_mem_graze
          hK.isConvexBody.isClosed hxK (contactPoint_mem_graze_of_eq (by omega) hK hxK
            (hNx_prop u hu).2.1 (hNx_prop u hu).2.2.1)))
  obtain ⟨δ, hδ_pos, hthick⟩ := exists_thickening_subset_enclosure hK.isConvexBody.isCompact hL hKL
  have hF_loc : ∀ u₀ ∈ Nx, ∃ ε : ℝ, 0 < ε ∧ ∀ u₁ ∈ Nx, dist u₁ u₀ < ε → F u₁ = F u₀ := by
    intro u₀ hu₀; have hu₀_ne : u₀ ≠ 0 := (hNx_prop u₀ hu₀).2.1
    obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.continuousWithinAt_iff.mp
      ((continuousOn_contactPoint hK).continuousWithinAt hu₀_ne) δ hδ_pos
    refine ⟨min ε₁ 1, lt_min hε₁_pos zero_lt_one, fun u₁ hu₁ hdist ↦ ?_⟩
    obtain ⟨hu₀_norm, _, hx₀, hy₀, hF₀_pos, hF₀⟩ := hNx_prop u₀ hu₀
    obtain ⟨hu₁_norm, hu₁_ne, hx₁, _, hF₁_pos, hF₁⟩ := hNx_prop u₁ hu₁
    have hdot_pos : 0 < ⟪u₁, u₀⟫ := by
      have hdist1 : ‖u₁ - u₀‖ < 1 := dist_eq_norm u₁ u₀ ▸ hdist.trans_le (min_le_right _ _)
      have hsq : ‖u₁ - u₀‖ ^ 2 < 1 := by
        have := mul_self_lt_mul_self (norm_nonneg _) hdist1; linarith [sq (‖u₁ - u₀‖)]
      have h2 : ‖u₁ - u₀‖ ^ 2 = 2 - 2 * ⟪u₁, u₀⟫ := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₁_norm, hu₀_norm,
          real_inner_comm u₀ u₁]; ring
      linarith
    have hk_dist : ‖contactPoint K hK u₁ - contactPoint K hK u₀‖ < δ := by
      rw [← dist_eq_norm]; exact hε₁ hu₁_ne (hdist.trans_le (min_le_left _ _))
    by_cases hk_eq : contactPoint K hK u₁ = contactPoint K hK u₀
    · have hl₁_eq : ⟪-u₀, contactPoint K hK (-u₁)⟫ = ⟪-u₀, contactPoint K hK (-u₀)⟫ := by
        have hrel : contactPoint K hK (-u₁) - y =
            (F u₁ / F u₀) • (contactPoint K hK (-u₀) - y) := by
          rw [hF₁, hk_eq, hF₀, smul_smul, div_mul_cancel₀ _ hF₀_pos.ne']
        have h0 : ⟪-u₀, contactPoint K hK (-u₁) - y⟫ = 0 := by
          rw [hrel, real_inner_smul_right, inner_sub_right, hy₀, sub_self, mul_zero]
        rw [inner_sub_right] at h0; linarith
      have hl_eq := eq_contactPoint_of_mem_supportingHyperplane hK (neg_ne_zero.mpr hu₀_ne)
        (inner_le_contactPoint hK (-u₀)) (contactPoint_mem hK (-u₁)) hl₁_eq
      dsimp only [F]; rw [hk_eq, hl_eq]
    · have hu₁₀ : u₁ ≠ u₀ := fun hEq ↦ hk_eq (congrArg (contactPoint K hK) hEq)
      obtain ⟨z, ⟨hz₀, hz₁⟩, hz_dist⟩ := exists_mem_inter_supportingHyperplanes_dist_le
        hK hu₀_norm hu₁_norm hu₁₀ hdot_pos
      have hz_enc : z ∈ TauCeti.filledHull L \ L := hthick (Metric.mem_thickening_iff.mpr
        ⟨contactPoint K hK u₀, contactPoint_mem hK u₀,
          (dist_eq_norm z _).symm ▸ hz_dist.trans_lt hk_dist⟩)
      obtain ⟨xbar, hxbarL, hxbar_ne, hxbar₀, hxbar₁⟩ := exists_mem_inter_two_planes_ne hn hL
        hz_enc hu₀_ne hu₁_ne (mem_ofPred_eq.mp hz₀) (mem_ofPred_eq.mp hz₁)
      obtain ⟨ybar, hybarL, hybar_ne, _, hCbar⟩ := hcone xbar hxbarL
      have hpar := lemma_three_parallel_chords_of_second_point hn hK hxK hyK
        (fun h ↦ (hKL h).2 hxbarL) (fun h ↦ (hKL h).2 hybarL) hyx hybar_ne hxbar_ne hC hCbar
        (isSupportingHyperplane_contactPoint hK hu₀_ne)
        (isSupportingHyperplane_contactPoint hK hu₁_ne)
        (isSupportingHyperplane_contactPoint hK (neg_ne_zero.mpr hu₀_ne))
        (isSupportingHyperplane_contactPoint hK (neg_ne_zero.mpr hu₁_ne)) ⟨hx₀, hx₁⟩
        ⟨hxbar₀, hxbar₁⟩ (contactPoint_opp_hyperplanes hK hu₀_ne)
        (contactPoint_opp_hyperplanes hK hu₁_ne) ⟨contactPoint_mem hK u₀, rfl⟩
        ⟨contactPoint_mem hK u₁, rfl⟩ ⟨contactPoint_mem hK (-u₀), rfl⟩
        ⟨contactPoint_mem hK (-u₁), rfl⟩
      obtain ⟨c, hc⟩ := AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul'.mp hpar
      rw [Units.smul_def, vsub_eq_sub, vsub_eq_sub] at hc
      have hlin : (F u₀ + (c : ℝ)) • (contactPoint K hK u₀ - x) +
          (-(F u₁ + (c : ℝ))) • (contactPoint K hK u₁ - x) =
          (0 : ℝ) • (0 : EuclideanSpace ℝ (Fin n)) := by
        have hl_eq : contactPoint K hK (-u₁) - contactPoint K hK (-u₀) =
            F u₀ • (contactPoint K hK u₀ - x) - F u₁ • (contactPoint K hK u₁ - x) := by
          rw [← sub_sub_sub_cancel_right _ _ y, hF₁, hF₀]; module
        calc (F u₀ + (c : ℝ)) • (contactPoint K hK u₀ - x) +
              (-(F u₁ + (c : ℝ))) • (contactPoint K hK u₁ - x)
            = (F u₀ • (contactPoint K hK u₀ - x) - F u₁ • (contactPoint K hK u₁ - x)) -
                (c : ℝ) • (contactPoint K hK u₁ - contactPoint K hK u₀) := by module
          _ = (0 : ℝ) • (0 : EuclideanSpace ℝ (Fin n)) := by rw [← hl_eq, hc, sub_self, smul_zero]
      have hc₁ := right_coeff_eq_zero_of_inner hlin (inner_zero_right _)
        (by rw [inner_sub_right, hx₀, sub_self])
        (inner_sub_lt_zero_of_contactPoint_ne hK hu₀_ne hx₀ (Ne.symm hk_eq)).ne
      have hc₀ := left_coeff_eq_zero_of_inner hlin (inner_zero_right _)
        (by rw [inner_sub_right, hx₁, sub_self])
        (inner_sub_lt_zero_of_contactPoint_ne hK hu₁_ne hx₁ hk_eq).ne
      linarith
  obtain ⟨u₀, hu₀⟩ := hNx_conn.nonempty
  have : ConnectedSpace Nx := isConnected_iff_connectedSpace.mp hNx_conn
  let S : Set Nx := {u : Nx | F u.1 = F u₀}
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun u₁ hu₁ ↦ by
    obtain ⟨ε, hε_pos, hε⟩ := hF_loc u₁.1 u₁.2
    exact Metric.mem_nhds_iff.mpr ⟨ε, hε_pos, fun u₂ hu₂ ↦
      (hε u₂.1 u₂.2 (by simpa [Subtype.dist_eq] using Metric.mem_ball.mp hu₂)).trans hu₁⟩
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_singleton.preimage hF_cont.domRestrict, hS_open⟩ ⟨⟨u₀, hu₀⟩, rfl⟩
  let r := F u₀; have hr_pos : 0 < r := (hNx_prop u₀ hu₀).2.2.2.2.1
  have hF_const : ∀ u ∈ Nx, F u = r := fun u hu ↦ (Set.ext_iff.mp hS_univ ⟨u, hu⟩).mpr trivial
  obtain ⟨hc_seg, hinv_pt⟩ := openSegment_invHom_center hr_pos x y
  refine ⟨_, hc_seg, r, isInverseHomotheticWith_iff.mpr ⟨hr_pos, ?_⟩⟩
  ext z; refine ⟨fun hz ↦ ?_, fun ⟨k, hk, hkz⟩ ↦ ?_⟩
  · obtain ⟨hzK, v, hv_sph, hle, heq⟩ :=
      (mem_graze_iff_exists_supporting_unit (by omega) hK.isConvexBody hyK).mp hz
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_sph
    have hz_c := eq_contactPoint_of_mem_supportingHyperplane hK hv_ne hle hzK rfl
    obtain ⟨hx_c, _, _, _⟩ := contactPoint_neg_of_forwardVisualCone_eq_neg (by omega) hK
      hyK hxK hv_ne (by rw [hcone_xy, neg_neg]) (hz_c ▸ heq)
    have hnv_Nx : -v ∈ Nx := hmem_Nx (by simpa using hv_sph) hx_c
    have hrel := (hNx_prop (-v) hnv_Nx).2.2.2.2.2
    rw [hF_const (-v) hnv_Nx, neg_neg, ← hz_c] at hrel
    exact ⟨contactPoint K hK (-v), contactPoint_mem_graze_of_eq (by omega) hK hxK
      (neg_ne_zero.mpr hv_ne) hx_c, hinv_pt hrel⟩
  · obtain ⟨hkK, u, hu_sph, hle, heq⟩ :=
      (mem_graze_iff_exists_supporting_unit (by omega) hK.isConvexBody hxK).mp hk
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_sph
    have hk_c := eq_contactPoint_of_mem_supportingHyperplane hK hu_ne hle hkK rfl
    have hu_Nx : u ∈ Nx := hmem_Nx hu_sph (hk_c ▸ heq)
    have hrel := (hNx_prop u hu_Nx).2.2.2.2.2
    rw [hF_const u hu_Nx, ← hk_c] at hrel
    rw [← hkz]; dsimp only; rw [hinv_pt hrel]
    exact (contactPoint_neg_of_forwardVisualCone_eq_neg (by omega) hK hxK hyK hu_ne hcone_xy
      (hk_c ▸ heq)).2.1

/-! ### 4. Remark 1 (`conos_simetricos.tex:238`): inverse homothety of parallel sections of $L$ -/

private lemma sub_mem_span_of_mem_affineSpan_pair {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b k : E} (hak : a ≠ k) (hk : k ∈ affineSpan ℝ ({a, b} : Set E)) :
    b - k ∈ Submodule.span ℝ ({a - k} : Set E) := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hk
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at ht
  have ht0 : t ≠ 0 := fun h0 ↦ hak (by simpa [h0] using ht)
  have hlin : t • (b - k) = (t - 1) • (a - k) := by
    calc t • (b - k) = (t • (b - a) + a) - a + t • (a - k) := by module
      _ = (t - 1) • (a - k) := by rw [ht]; module
  exact (show b - k = ((t - 1) / t) • (a - k) by
    rw [div_eq_inv_mul, ← smul_smul, ← hlin, smul_smul, inv_mul_cancel₀ ht0, one_smul]) ▸
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- **Remark 1 (`conos_simetricos.tex:238`)**: under the opposite-cone hypothesis on an enclosing
embedded $(n - 1)$-sphere $L \subseteq \mathbb{R}^n$ ($n \ge 3$), any two distinct parallel
supporting hyperplanes $\Pi, \Gamma$ of $K$ cut inversely homothetic sections $\Pi \cap L$ and
$\Gamma \cap L$ with center in `openSegment ℝ k l` for the contact points $k \in K \cap \Pi$ and
$l \in K \cap \Gamma$. -/
theorem remark_one_parallel_support_sections_inverse_homothetic {n : ℕ} (hn : 3 ≤ n)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsStrictlyConvexBody K)
    (hL : IsEmbeddedSphereOfDim n L) (hKL : K ⊆ TauCeti.filledHull L \ L)
    (hcone : ∀ z ∈ L, ∃ w ∈ L, w ≠ z ∧ ∃ q : EuclideanSpace ℝ (Fin n),
      supportDoubleCone K w = q +ᵥ supportDoubleCone K z)
    {P G : Set (EuclideanSpace ℝ (Fin n))}
    (hP : TauCeti.PDE.IsSupportingHyperplane K P) (hG : TauCeti.PDE.IsSupportingHyperplane K G)
    (hPG_ne : P ≠ G) (hPG_par : ∃ v : EuclideanSpace ℝ (Fin n), G = v +ᵥ P) :
    ∃ k ∈ K ∩ P, ∃ l ∈ K ∩ G, ∃ c ∈ openSegment ℝ k l, ∃ r : ℝ,
      IsInverseHomotheticWith c r (P ∩ L) (G ∩ L) := by
  classical
  obtain ⟨u, hu_norm, hP_eq, hG_eq, hk_mem, hl_mem⟩ :=
    opposite_normal_of_parallel_supportingHyperplanes hK hP hG hPG_ne hPG_par
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
  let partner : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ if hz : z ∈ L then Classical.choose (hcone z hz) else z
  have hpartner_spec : ∀ {z}, z ∈ L → partner z ∈ L ∧ partner z ≠ z ∧
      ∃ q : EuclideanSpace ℝ (Fin n),
        supportDoubleCone K (partner z) = q +ᵥ supportDoubleCone K z := fun {z} hz ↦ by
    dsimp [partner]; split_ifs; exact Classical.choose_spec (hcone z hz)
  have hpartner_invol : ∀ {z}, z ∈ L → partner (partner z) = z := fun {z} hz ↦ by
    obtain ⟨hwL, hwz, _, hC₁⟩ := hpartner_spec hz
    obtain ⟨hz'L, hz'w, _, hC₂⟩ := hpartner_spec hwL
    exact eq_of_supportDoubleCone_eq_vadd_of_ne hn hK.isConvexBody
      (fun h ↦ (hKL h).2 hwL) (fun h ↦ (hKL h).2 hz'L) (fun h ↦ (hKL h).2 hz)
      hz'w hwz.symm hC₂ (by rw [hC₁, vadd_vadd, neg_add_cancel, zero_vadd])
  have hpartner_cp : ∀ {z v : EuclideanSpace ℝ (Fin n)}, z ∈ L → v ≠ 0 →
      ⟪v, z⟫ = ⟪v, contactPoint K hK v⟫ → ⟪-v, partner z⟫ = ⟪-v, contactPoint K hK (-v)⟫ ∧
        0 < ‖contactPoint K hK (-v) - partner z‖ / ‖contactPoint K hK v - z‖ ∧
        contactPoint K hK (-v) - partner z =
          (‖contactPoint K hK (-v) - partner z‖ / ‖contactPoint K hK v - z‖) •
            (z - contactPoint K hK v) := fun {z v} hz hv hv_eq ↦ by
    obtain ⟨hwL, hwz, _, hC⟩ := hpartner_spec hz
    obtain ⟨h1, _, h2, h3⟩ := contactPoint_neg_of_forwardVisualCone_eq_neg (by omega) hK
      (fun h ↦ (hKL h).2 hz) (fun h ↦ (hKL h).2 hwL) hv
      (forwardVisualCone_eq_neg_of_supportDoubleCone_eq_vadd hn hK.isConvexBody
        (fun h ↦ (hKL h).2 hz) (fun h ↦ (hKL h).2 hwL) hwz hC) hv_eq
    exact ⟨h1, h2, h3⟩
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ ‖contactPoint K hK (-u) - partner x‖ / ‖contactPoint K hK u - x‖
  have hmap_P : ∀ {x}, x ∈ P ∩ L → partner x ∈ G ∩ L ∧ 0 < ρ x ∧
      contactPoint K hK (-u) - partner x = ρ x • (x - contactPoint K hK u) :=
    fun {x} ⟨hxP, hxL⟩ ↦ by
      have hx_eq : ⟪u, x⟫ = ⟪u, contactPoint K hK u⟫ := by rwa [hP_eq] at hxP
      obtain ⟨h1, h2, h3⟩ := hpartner_cp hxL hu_ne hx_eq
      exact ⟨⟨by rw [hG_eq]; exact h1, (hpartner_spec hxL).1⟩, h2, h3⟩
  have hmap_G : ∀ {y}, y ∈ G ∩ L → partner y ∈ P ∩ L := fun {y} ⟨hyG, hyL⟩ ↦ by
    have hy_eq : ⟪-u, y⟫ = ⟪-u, contactPoint K hK (-u)⟫ := by rwa [hG_eq] at hyG
    obtain ⟨h1, _⟩ := hpartner_cp hyL (neg_ne_zero.mpr hu_ne) hy_eq
    rw [neg_neg] at h1; exact ⟨by rw [hP_eq]; exact h1, (hpartner_spec hyL).1⟩
  let W₁ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ {u})ᗮ
  have hW₁_rank : 2 ≤ Module.finrank ℝ W₁ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u})
    rw [finrank_euclideanSpace_fin, finrank_span_singleton hu_ne] at hsum
    change 2 ≤ Module.finrank ℝ (Submodule.span ℝ {u})ᗮ; omega
  have hPL_ne : (P ∩ L).Nonempty := by
    have : Nontrivial W₁ := (@Module.finrank_pos_iff ℝ _ _ _ _ _).mp (by omega)
    obtain ⟨wV, hwV_ne⟩ := exists_ne (0 : W₁)
    obtain ⟨t, _, hx₀L⟩ := exists_pos_smul_mem_of_mem_enclosure hL (hKL hk_mem.1)
      (fun h0 ↦ hwV_ne (Subtype.ext h0) : (wV : EuclideanSpace ℝ (Fin n)) ≠ 0)
    refine ⟨contactPoint K hK u + t • (wV : EuclideanSpace ℝ (Fin n)), ?_, hx₀L⟩
    rw [hP_eq, mem_ofPred_eq, inner_add_right, real_inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp wV.2, mul_zero, add_zero]
  have hρ_disj : ∀ {x₁ x₂}, x₁ ∈ P ∩ L → x₂ ∈ P ∩ L → x₁ ≠ x₂ →
      contactPoint K hK u ∉ (affineSpan ℝ {x₁, x₂} : Set _) → ρ x₁ = ρ x₂ :=
    fun {x₁ x₂} hx₁ hx₂ hx₁₂ hk_notMem ↦ by
      have hx₁_u : ⟪u, x₁⟫ = ⟪u, contactPoint K hK u⟫ := by have h := hx₁.1; rwa [hP_eq] at h
      have hx₂_u : ⟪u, x₂⟫ = ⟪u, contactPoint K hK u⟫ := by have h := hx₂.1; rwa [hP_eq] at h
      have hdisj :
          Disjoint (affineSpan ℝ ({x₁, x₂} : Set (EuclideanSpace ℝ (Fin n))) : Set _) K :=
        Set.disjoint_left.mpr fun z hz_aff hzK ↦ by
          obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz_aff
          have hzP : AffineMap.lineMap x₁ x₂ t ∈ P := by
            rw [hP_eq, mem_ofPred_eq, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
              inner_add_right, real_inner_smul_right, inner_sub_right, hx₁_u, hx₂_u]; ring
          exact hk_notMem (hK.eq_of_mem_supportingHyperplane hP ⟨hzK, hzP⟩ hk_mem ▸ hz_aff)
      obtain ⟨k₁, hk₁_fr, k₂, hk₂_fr, hk₁₂_ne, H₁, H₂, hH₁, hH₂, hx₁₁, hx₂₁, hk₁H₁,
        hx₁₂', hx₂₂, hk₂H₂⟩ :=
        exists_two_graze_of_disjoint_affineSpan_pair hn hK.isConvexBody hx₁₂ hdisj
      obtain ⟨k', H', hH', hk'K, hk'H', hk'_ne, hx₁H', hx₂H'⟩ :
          ∃ k' H', TauCeti.PDE.IsSupportingHyperplane K H' ∧ k' ∈ K ∧ k' ∈ H' ∧
            k' ≠ contactPoint K hK u ∧ x₁ ∈ H' ∧ x₂ ∈ H' := by
        by_cases hk_eq₁ : k₁ = contactPoint K hK u
        · exact ⟨k₂, H₂, hH₂, hK.isConvexBody.isClosed.frontier_subset hk₂_fr, hk₂H₂,
            fun h ↦ hk₁₂_ne (hk_eq₁.trans h.symm), hx₁₂', hx₂₂⟩
        · exact ⟨k₁, H₁, hH₁, hK.isConvexBody.isClosed.frontier_subset hk₁_fr, hk₁H₁,
            hk_eq₁, hx₁₁, hx₂₁⟩
      obtain ⟨u', α', hu'_ne, hH'_eq, hle', _⟩ :=
        (TauCeti.PDE.isSupportingHyperplane_iff K H').mp hH'
      have hx₁_u' : ⟪u', x₁⟫ = ⟪u', k'⟫ := by
        rw [hH'_eq] at hx₁H' hk'H'; exact hx₁H'.trans hk'H'.symm
      have hx₂_u' : ⟪u', x₂⟫ = ⟪u', k'⟫ := by
        rw [hH'_eq] at hx₂H' hk'H'; exact hx₂H'.trans hk'H'.symm
      have hk'_c := eq_contactPoint_of_mem_supportingHyperplane hK hu'_ne hle' hk'K
        (show ⟪u', k'⟫ = α' by rwa [hH'_eq] at hk'H')
      have hkk'_ne : ⟪u', contactPoint K hK u⟫ - ⟪u', k'⟫ ≠ 0 := fun h0 ↦ hk'_ne
        (hK.eq_of_mem_supportingHyperplane hH' ⟨hk'K, hk'H'⟩
          ⟨hk_mem.1, by
            rw [hH'_eq, mem_ofPred_eq]; rw [hH'_eq, mem_ofPred_eq] at hk'H'; linarith⟩)
      let σ₁ := ‖contactPoint K hK (-u') - partner x₁‖ / ‖contactPoint K hK u' - x₁‖
      let σ₂ := ‖contactPoint K hK (-u') - partner x₂‖ / ‖contactPoint K hK u' - x₂‖
      obtain ⟨_, _, h1b⟩ := hpartner_cp hx₁.2 hu'_ne (hk'_c ▸ hx₁_u')
      obtain ⟨_, _, h2b⟩ := hpartner_cp hx₂.2 hu'_ne (hk'_c ▸ hx₂_u')
      have heq : ρ x₁ • (x₁ - contactPoint K hK u) - σ₁ • (x₁ - k') =
          ρ x₂ • (x₂ - contactPoint K hK u) - σ₂ • (x₂ - k') := by
        have h1b' : contactPoint K hK (-u') - partner x₁ = σ₁ • (x₁ - k') := by
          dsimp only [σ₁]; rw [hk'_c]; exact h1b
        have h2b' : contactPoint K hK (-u') - partner x₂ = σ₂ • (x₂ - k') := by
          dsimp only [σ₂]; rw [hk'_c]; exact h2b
        calc ρ x₁ • (x₁ - contactPoint K hK u) - σ₁ • (x₁ - k')
            = (contactPoint K hK (-u) - partner x₁) - (contactPoint K hK (-u') - partner x₁) := by
              rw [(hmap_P hx₁).2.2, h1b']
          _ = (contactPoint K hK (-u) - contactPoint K hK (-u')) := by module
          _ = (contactPoint K hK (-u) - partner x₂) - (contactPoint K hK (-u') - partner x₂) := by
              module
          _ = ρ x₂ • (x₂ - contactPoint K hK u) - σ₂ • (x₂ - k') := by
              rw [(hmap_P hx₂).2.2, h2b']
      have hdot_u' := congrArg (⟪u', ·⟫) heq
      have hx₁_u'' : ⟪u', x₁ - contactPoint K hK u⟫ = ⟪u', k'⟫ - ⟪u', contactPoint K hK u⟫ := by
        rw [inner_sub_right, hx₁_u']
      have hx₂_u'' : ⟪u', x₂ - contactPoint K hK u⟫ = ⟪u', k'⟫ - ⟪u', contactPoint K hK u⟫ := by
        rw [inner_sub_right, hx₂_u']
      simp only [inner_sub_right, real_inner_smul_right, hx₁_u'', hx₂_u'',
        show ⟪u', x₁⟫ - ⟪u', k'⟫ = 0 by linarith, show ⟪u', x₂⟫ - ⟪u', k'⟫ = 0 by linarith,
        mul_zero, sub_zero] at hdot_u'
      exact mul_right_cancel₀ (neg_ne_zero.mpr hkk'_ne) (by linarith)
  have hρ_const : ∀ x₁ ∈ P ∩ L, ∀ x₂ ∈ P ∩ L, ρ x₁ = ρ x₂ := fun x₁ hx₁ x₂ hx₂ ↦ by
    by_cases hx₁₂ : x₁ = x₂
    · subst hx₁₂; rfl
    · by_cases hk_aff : contactPoint K hK u ∈ (affineSpan ℝ {x₁, x₂} : Set _)
      · let S₁ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
          Submodule.span ℝ {x₁ - contactPoint K hK u}
        have hS₁_rank : Module.finrank ℝ S₁ ≤ 1 := finrank_span_singleton
          (sub_ne_zero.mpr fun h ↦ (hKL hk_mem.1).2 (by rw [← h]; exact hx₁.2)) |>.le
        have hnot_sub : ∃ w ∈ W₁, w ∉ S₁ := by
          by_contra hno; push Not at hno
          have := Submodule.finrank_mono (show W₁ ≤ S₁ from fun _ hw ↦ hno _ hw); omega
        obtain ⟨w, hwW₁, hwS₁⟩ := hnot_sub
        obtain ⟨s, hs_pos, hx₃L⟩ := exists_pos_smul_mem_of_mem_enclosure hL (hKL hk_mem.1)
          (fun h0 ↦ hwS₁ (by rw [h0]; exact S₁.zero_mem) : w ≠ 0)
        let x₃ := contactPoint K hK u + s • w
        have hx₃P : x₃ ∈ P ∩ L := ⟨by
          rw [hP_eq, mem_ofPred_eq, inner_add_right, real_inner_smul_right,
            Submodule.mem_orthogonal_singleton_iff_inner_right.mp hwW₁, mul_zero, add_zero], hx₃L⟩
        have hx₃_not_S₁ : x₃ - contactPoint K hK u ∉ S₁ := fun hmem ↦ hwS₁ (by
          rw [show x₃ - contactPoint K hK u = s • w by dsimp [x₃]; abel] at hmem
          simpa [smul_smul, inv_mul_cancel₀ hs_pos.ne'] using S₁.smul_mem s⁻¹ hmem)
        have hnot_aff : ∀ {a}, a ∈ P ∩ L → a - contactPoint K hK u ∈ S₁ →
            a ≠ x₃ ∧ contactPoint K hK u ∉ (affineSpan ℝ {a, x₃} : Set _) :=
          fun {a} ha haS₁ ↦ ⟨fun hEq ↦ hx₃_not_S₁ (hEq ▸ haS₁), fun hk_a3 ↦ hx₃_not_S₁
            (Submodule.span_le.mpr (singleton_subset_iff.mpr haS₁)
              (sub_mem_span_of_mem_affineSpan_pair
                (fun h ↦ (hKL hk_mem.1).2 (by rw [← h]; exact ha.2)) hk_a3))⟩
        obtain ⟨hx₁₃, hk_13⟩ := hnot_aff hx₁ (Submodule.mem_span_singleton_self _)
        obtain ⟨hx₂₃, hk_23⟩ := hnot_aff hx₂ (sub_mem_span_of_mem_affineSpan_pair
          (fun h ↦ (hKL hk_mem.1).2 (by rw [← h]; exact hx₁.2)) hk_aff)
        exact (hρ_disj hx₁ hx₃P hx₁₃ hk_13).trans (hρ_disj hx₂ hx₃P hx₂₃ hk_23).symm
      · exact hρ_disj hx₁ hx₂ hx₁₂ hk_aff
  obtain ⟨x₀, hx₀⟩ := hPL_ne; let r := ρ x₀; have hr_pos : 0 < r := (hmap_P hx₀).2.1
  obtain ⟨hc_seg, hinv_pt⟩ :=
    openSegment_invHom_center hr_pos (contactPoint K hK u) (contactPoint K hK (-u))
  refine ⟨contactPoint K hK u, hk_mem, contactPoint K hK (-u), hl_mem, _, hc_seg, r,
    isInverseHomotheticWith_iff.mpr ⟨hr_pos, ?_⟩⟩
  ext y; refine ⟨fun hy ↦ ?_, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
  · have hx := hmap_G hy; have h2 := (hmap_P hx).2.2; rw [hρ_const _ hx x₀ hx₀] at h2
    have hrel : partner (partner y) - contactPoint K hK (-u) =
        r • (contactPoint K hK u - partner y) := by
      rw [← neg_sub (contactPoint K hK (-u)), h2, ← smul_neg, neg_sub]
    exact ⟨partner y, hx, (hinv_pt hrel).trans (hpartner_invol hy.2)⟩
  · have h2 := (hmap_P hx).2.2; rw [hρ_const x hx x₀ hx₀] at h2
    have hrel : partner x - contactPoint K hK (-u) = r • (contactPoint K hK u - x) := by
      rw [← neg_sub (contactPoint K hK (-u)), h2, ← smul_neg, neg_sub]
    rw [← hxy]; dsimp only; rw [hinv_pt hrel]; exact (hmap_P hx).1

end Papers.arxiv_2108_01732
