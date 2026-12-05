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

public import Papers.arxiv_2108_01732.EnclosureSupport

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Support Contact Map, Hyperplane Intersection Proximity, and Grazing Pairs

Support contact point map on strictly convex bodies, continuity on nonzero directions, local
supporting-hyperplane intersection proximity bound, existence of a disjoint secant line from an
enclosure point, and existence of two distinct grazing contact points through a disjoint line for
Morales-Amaya, Jerónimo-Castro, and Verdusco-Hernández, *A characterization of centrally symmetric
convex bodies in terms of visual cones* (`conos_simetricos.tex`,
`arXiv:2108.01732v1`).

## Main declarations

- `contactPoint`, `contactPoint_mem`, `inner_le_contactPoint`, `eq_contactPoint_of_mem_of_le`,
  `contactPoint_mem_frontier`, `isSupportingHyperplane_contactPoint`,
  `eq_contactPoint_of_mem_supportingHyperplane`, `contactPoint_smul_pos`,
  `continuousOn_contactPoint`.
- `exists_mem_inter_supportingHyperplanes_dist_le`.
- `exists_mem_ne_disjoint_affineSpan_of_enclosure`, `exists_two_graze_of_disjoint_affineSpan_pair`.

## Source correspondence

- `conos_simetricos.tex:98, 166–168, 229, 257, 267, 322` (unique support contact point map, local
  hyperplane intersection bound, disjoint secant line, and grazing contact pairs): `contactPoint`,
  `continuousOn_contactPoint`, `exists_mem_inter_supportingHyperplanes_dist_le`,
  `exists_mem_ne_disjoint_affineSpan_of_enclosure`, `exists_two_graze_of_disjoint_affineSpan_pair`.
-/

public section

namespace Papers.arxiv_2108_01732

open Affine AffineSubspace Convex InnerProductSpace Metric Set Topology
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Unique support contact point for strictly convex bodies (`contactPoint`) -/

section ContactPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma exists_isMaxOn_inner {K : Set E} (hK : IsStrictlyConvexBody K) (u : E) :
    ∃ x ∈ K, IsMaxOn (fun z : E ↦ ⟪u, z⟫) K x :=
  hK.isConvexBody.isCompact.exists_isMaxOn hK.isConvexBody.nonempty
    (continuous_const.inner continuous_id).continuousOn

/-- The unique point of a strictly convex body $K$ maximizing the linear functional
`z ↦ ⟪u, z⟫`. -/
noncomputable def contactPoint (K : Set E) (hK : IsStrictlyConvexBody K) (u : E) : E :=
  Classical.choose (exists_isMaxOn_inner hK u)

/-- Every support contact point belongs to $K$. -/
theorem contactPoint_mem {K : Set E} (hK : IsStrictlyConvexBody K) (u : E) :
    contactPoint K hK u ∈ K :=
  (Classical.choose_spec (exists_isMaxOn_inner hK u)).1

/-- Every point of $K$ has inner product with $u$ at most that of `contactPoint K hK u`. -/
theorem inner_le_contactPoint {K : Set E} (hK : IsStrictlyConvexBody K) (u : E) :
    ∀ z ∈ K, ⟪u, z⟫ ≤ ⟪u, contactPoint K hK u⟫ :=
  fun _ hz ↦ (Classical.choose_spec (exists_isMaxOn_inner hK u)).2 hz

/-- For $u \ne 0$, $\{z \mid \langle u, z \rangle = \langle u, \mathrm{contactPoint}\,K\,u\rangle\}$
is a supporting hyperplane of $K$. -/
theorem isSupportingHyperplane_contactPoint {K : Set E} (hK : IsStrictlyConvexBody K) {u : E}
    (hu : u ≠ 0) :
    TauCeti.PDE.IsSupportingHyperplane K {z : E | ⟪u, z⟫ = ⟪u, contactPoint K hK u⟫} :=
  (TauCeti.PDE.isSupportingHyperplane_iff K _).mpr
    ⟨u, ⟪u, contactPoint K hK u⟫, hu, rfl, inner_le_contactPoint hK u,
      ⟨contactPoint K hK u, contactPoint_mem hK u, rfl⟩⟩

/-- For $u \ne 0$, any point $z \in K$ attaining at least the maximal inner product value with $u$
equals `contactPoint K hK u`. -/
theorem eq_contactPoint_of_mem_of_le {K : Set E} (hK : IsStrictlyConvexBody K) {u : E} (hu : u ≠ 0)
    {z : E} (hz : z ∈ K) (hle : ⟪u, contactPoint K hK u⟫ ≤ ⟪u, z⟫) :
    z = contactPoint K hK u := by
  have heq : ⟪u, z⟫ = ⟪u, contactPoint K hK u⟫ :=
    le_antisymm (inner_le_contactPoint hK u z hz) hle
  exact hK.eq_of_mem_supportingHyperplane (isSupportingHyperplane_contactPoint hK hu)
    ⟨hz, heq⟩ ⟨contactPoint_mem hK u, rfl⟩

/-- For $u \ne 0$, `contactPoint K hK u` lies on `frontier K`. -/
theorem contactPoint_mem_frontier {K : Set E} (hK : IsStrictlyConvexBody K) {u : E} (hu : u ≠ 0) :
    contactPoint K hK u ∈ frontier K := by
  refine ⟨hK.isConvexBody.isClosed.closure_eq.symm ▸ contactPoint_mem hK u, fun hint ↦ ?_⟩
  have hlt := inner_lt_of_mem_interior_of_supportingHyperplane hu
    (inner_le_contactPoint hK u) hint
  exact hlt.ne rfl

/-- Any point $k \in K$ lying in a supporting hyperplane with outward normal $u \ne 0$ equals
`contactPoint K hK u`. -/
theorem eq_contactPoint_of_mem_supportingHyperplane {K : Set E} (hK : IsStrictlyConvexBody K)
    {u : E} (hu : u ≠ 0) {α : ℝ} (hle : ∀ z ∈ K, ⟪u, z⟫ ≤ α) {k : E} (hkK : k ∈ K)
    (hkH : ⟪u, k⟫ = α) : k = contactPoint K hK u :=
  eq_contactPoint_of_mem_of_le hK hu hkK
    (hkH.symm ▸ hle (contactPoint K hK u) (contactPoint_mem hK u))

/-- Positive scaling of the direction preserves `contactPoint`. -/
theorem contactPoint_smul_pos {K : Set E} (hK : IsStrictlyConvexBody K) {u : E} (hu : u ≠ 0)
    {c : ℝ} (hc : 0 < c) : contactPoint K hK (c • u) = contactPoint K hK u := by
  refine (eq_contactPoint_of_mem_of_le hK hu (contactPoint_mem hK (c • u)) ?_)
  have hle := inner_le_contactPoint hK (c • u) (contactPoint K hK u) (contactPoint_mem hK u)
  rw [real_inner_smul_left, real_inner_smul_left] at hle
  exact le_of_mul_le_mul_left hle hc

/-- The support contact map $u \mapsto \mathrm{contactPoint}\,K\,u$ is continuous on
$\{u \in E \mid u \ne 0\}$. -/
theorem continuousOn_contactPoint {K : Set E} (hK : IsStrictlyConvexBody K) :
    ContinuousOn (contactPoint K hK) {u : E | u ≠ 0} := by
  intro u hu
  refine hK.isConvexBody.isCompact.tendsto_nhds_of_unique_mapClusterPt
    (Filter.Eventually.of_forall fun v ↦ contactPoint_mem hK v) ?_
  intro z hzK hz_cl
  refine eq_contactPoint_of_mem_of_le hK hu hzK (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  obtain ⟨R, hR⟩ := hK.isConvexBody.isBounded.subset_closedBall 0
  let M : ℝ := max R 1
  have hM : 0 < M := by positivity
  have hboundK : ∀ w ∈ K, ‖w‖ ≤ M := fun w hw ↦
    (dist_zero_right w ▸ mem_closedBall.mp (hR hw)).trans (le_max_left R 1)
  let δ₁ : ℝ := ε / (4 * M)
  let δ₂ : ℝ := ε / (4 * (‖u‖ + 1))
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₂ : 0 < δ₂ := by positivity
  have hev : ∀ᶠ v in 𝓝[{v : E | v ≠ 0}] u, v ∈ Metric.ball u δ₁ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds u hδ₁)
  have hfr : ∃ᶠ v in 𝓝[{v : E | v ≠ 0}] u, contactPoint K hK v ∈ Metric.ball z δ₂ :=
    mapClusterPt_iff_frequently.mp hz_cl _ (Metric.ball_mem_nhds z hδ₂)
  obtain ⟨v, hv₁, hv₂⟩ := (hev.and_frequently hfr).exists
  let a : E := contactPoint K hK u
  let w : E := contactPoint K hK v
  have hvw : ⟪v, a⟫ ≤ ⟪v, w⟫ := inner_le_contactPoint hK v a (contactPoint_mem hK u)
  have hdist_uv : ‖u - v‖ < δ₁ := by simpa [dist_eq_norm, norm_sub_rev] using mem_ball.mp hv₁
  have hdist_wz : ‖w - z‖ < δ₂ := by simpa [dist_eq_norm] using mem_ball.mp hv₂
  have h1 : ⟪u - v, a⟫ ≤ δ₁ * M := by
    calc ⟪u - v, a⟫ ≤ ‖u - v‖ * ‖a‖ := real_inner_le_norm _ _
      _ ≤ δ₁ * M := mul_le_mul hdist_uv.le (hboundK a (contactPoint_mem hK u))
          (norm_nonneg _) hδ₁.le
  have h2 : ⟪v - u, w⟫ ≤ δ₁ * M := by
    have hvu : ‖v - u‖ ≤ δ₁ := by simpa [norm_sub_rev] using hdist_uv.le
    calc ⟪v - u, w⟫ ≤ ‖v - u‖ * ‖w‖ := real_inner_le_norm _ _
      _ ≤ δ₁ * M := mul_le_mul hvu (hboundK w (contactPoint_mem hK v)) (norm_nonneg _) hδ₁.le
  have h3 : ⟪u, w - z⟫ ≤ (‖u‖ + 1) * δ₂ := by
    calc ⟪u, w - z⟫ ≤ ‖u‖ * ‖w - z‖ := real_inner_le_norm _ _
      _ ≤ (‖u‖ + 1) * δ₂ := mul_le_mul (by linarith) hdist_wz.le (norm_nonneg _) (by positivity)
  have hdecomp : ⟪u, a⟫ - ⟪u, z⟫ =
      ⟪u - v, a⟫ + (⟪v, a⟫ - ⟪v, w⟫) + ⟪v - u, w⟫ + ⟪u, w - z⟫ := by
    rw [inner_sub_left, inner_sub_left, inner_sub_right]; ring
  have hmul₁ : δ₁ * M = ε / 4 := by dsimp [δ₁]; field_simp
  have hmul₂ : (‖u‖ + 1) * δ₂ = ε / 4 := by dsimp [δ₂]; field_simp
  linarith

end ContactPoint

/-! ### 2. Supporting-hyperplane intersection proximity bound -/

section IntersectionProximity

/-- Given unit directions $u_0 \ne u_1$ with $\langle u_1, u_0 \rangle > 0$, the supporting
hyperplanes of $K$ at $a = \mathrm{contactPoint}\,K\,u_0$ and $b = \mathrm{contactPoint}\,K\,u_1$
meet at some point $z$ with $\|z - a\| \le \|b - a\|$. -/
theorem exists_mem_inter_supportingHyperplanes_dist_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hK : IsStrictlyConvexBody K) {u₀ u₁ : E}
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hne : u₁ ≠ u₀) (hpos : 0 < ⟪u₁, u₀⟫) :
    ∃ z ∈ {z : E | ⟪u₀, z⟫ = ⟪u₀, contactPoint K hK u₀⟫} ∩
        {z : E | ⟪u₁, z⟫ = ⟪u₁, contactPoint K hK u₁⟫},
      ‖z - contactPoint K hK u₀‖ ≤ ‖contactPoint K hK u₁ - contactPoint K hK u₀‖ := by
  let a : E := contactPoint K hK u₀
  let b : E := contactPoint K hK u₁
  let w : E := u₁ - ⟪u₁, u₀⟫ • u₀
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hu₁_eq : u₁ = ⟪u₁, u₀⟫ • u₀ := sub_eq_zero.mp hw0
    have hnorm : ⟪u₁, u₀⟫ = 1 := by
      have h1 : ‖⟪u₁, u₀⟫ • u₀‖ = 1 := hu₁_eq ▸ hu₁
      rw [norm_smul, hu₀, mul_one, Real.norm_of_nonneg hpos.le] at h1
      exact h1
    exact hne (by rw [hu₁_eq, hnorm, one_smul])
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hw_sq_pos : 0 < ‖w‖ ^ 2 := by positivity
  have hu₀_w : ⟪u₀, w⟫ = 0 := by
    dsimp [w]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu₀,
      real_inner_comm u₀ u₁]
    ring
  have hu₁_w : ⟪u₁, w⟫ = ‖w‖ ^ 2 := by
    have hww : ‖w‖ ^ 2 = ⟪w, w⟫ := (real_inner_self_eq_norm_sq w).symm
    have hwl : ⟪w, w⟫ = ⟪u₁, w⟫ := by
      dsimp [w]
      rw [inner_sub_left, real_inner_smul_left, hu₀_w, mul_zero, sub_zero]
    exact (hww.trans hwl).symm
  let c : ℝ := ⟪u₁, b - a⟫ / ‖w‖ ^ 2
  let z : E := a + c • w
  have hz₀ : ⟪u₀, z⟫ = ⟪u₀, a⟫ := by
    dsimp [z]
    rw [inner_add_right, real_inner_smul_right, hu₀_w, mul_zero, add_zero]
  have hz₁ : ⟪u₁, z⟫ = ⟪u₁, b⟫ := by
    dsimp [z, c]
    rw [inner_add_right, real_inner_smul_right, hu₁_w, div_mul_cancel₀ _ hw_sq_pos.ne',
      inner_sub_right]
    ring
  refine ⟨z, ⟨hz₀, hz₁⟩, ?_⟩
  have hu₁_ba_nonneg : 0 ≤ ⟪u₁, b - a⟫ := by
    rw [inner_sub_right]
    exact sub_nonneg.mpr (inner_le_contactPoint hK u₁ a (contactPoint_mem hK u₀))
  have hu₀_ba_nonpos : ⟪u₀, b - a⟫ ≤ 0 := by
    rw [inner_sub_right]
    exact sub_nonpos.mpr (inner_le_contactPoint hK u₀ b (contactPoint_mem hK u₁))
  have hc_nonneg : 0 ≤ c := div_nonneg hu₁_ba_nonneg hw_sq_pos.le
  have hba_le : ⟪u₁, b - a⟫ ≤ ‖w‖ * ‖b - a‖ := by
    have hsplit : ⟪u₁, b - a⟫ = ⟪w, b - a⟫ + ⟪u₁, u₀⟫ * ⟪u₀, b - a⟫ := by
      dsimp [w]
      rw [inner_sub_left, real_inner_smul_left]
      ring
    have hprod : ⟪u₁, u₀⟫ * ⟪u₀, b - a⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le hu₀_ba_nonpos
    exact (hsplit ▸ (add_le_of_nonpos_right hprod)).trans (real_inner_le_norm w (b - a))
  have hnorm_za : ‖z - a‖ = ⟪u₁, b - a⟫ / ‖w‖ := by
    dsimp [z]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc_nonneg]
    dsimp [c]
    rw [sq, div_mul_eq_mul_div, mul_div_mul_right _ _ hw_norm_pos.ne']
  rw [hnorm_za]
  calc ⟪u₁, b - a⟫ / ‖w‖ ≤ (‖w‖ * ‖b - a‖) / ‖w‖ := div_le_div_of_nonneg_right hba_le hw_norm_pos.le
    _ = ‖b - a‖ := mul_div_cancel_left₀ _ hw_norm_pos.ne'

end IntersectionProximity

/-! ### 3. Disjoint secant line existence and grazing contact pairs -/

section DisjointSecantAndGraze

private lemma exists_boundary_ray_of_notMem {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ K)
    (φ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hφ : ∀ z ∈ K, φ (z - x) ≤ -δ) :
    ∃ k ∈ K, ∀ t : ℝ, 0 < t → x + t • (k - x) ∉ interior K := by
  have hker_ne : LinearMap.ker φ.toLinearMap ≠ ⊥ := fun hbot ↦ by
    have hinj := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [finrank_euclideanSpace_fin, Module.finrank_self] at hle
    omega
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hφv₀ : φ v₀ = 0 := hv₀_mem
  obtain ⟨p₀, hp₀⟩ := hK.nonempty_interior
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ (1 - s) • (p₀ - x) + s • v₀
  have hg_cont : Continuous g := by fun_prop
  have hg_ne : ∀ s ∈ Icc (0 : ℝ) 1, g s ≠ 0 := fun s _ h0 ↦ by
    have hφg : φ (g s) = (1 - s) * φ (p₀ - x) := by
      dsimp [g]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hφv₀, mul_zero, add_zero]
    rw [h0, map_zero] at hφg
    have hp₀_neg : φ (p₀ - x) < 0 := lt_of_le_of_lt (hφ p₀ (interior_subset hp₀)) (by linarith)
    have hs1 : s = 1 := by
      rcases mul_eq_zero.mp hφg.symm with h1 | h2
      · linarith
      · exact False.elim (hp₀_neg.ne h2)
    rw [hs1] at h0
    simp only [g, sub_self, zero_smul, zero_add, one_smul] at h0
    exact hv₀_ne h0
  obtain ⟨s_min, hs_min_Icc, hs_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hg_cont.norm.continuousOn
  let m : ℝ := ‖g s_min‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hg_ne s_min hs_min_Icc)
  have hm_le : ∀ s ∈ Icc (0 : ℝ) 1, m ≤ ‖g s‖ := fun _ hs ↦ hs_min hs
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall x
  let M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  have hM_ge : ∀ z ∈ K, ‖z - x‖ ≤ M := fun z hz ↦
    (dist_eq_norm z x ▸ mem_closedBall.mp (hR hz)).trans (by dsimp [M]; linarith [le_max_left R 0])
  have hm_le_M : m ≤ M := by
    have hg0 : g 0 = p₀ - x := by simp [g]
    exact (hm_le 0 ⟨le_rfl, zero_le_one⟩).trans (hg0 ▸ hM_ge p₀ (interior_subset hp₀))
  let P : Set (ℝ × ℝ) :=
    {p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (M / m) | x + p.2 • g p.1 ∈ K}
  have hP_closed_sub : IsClosed {p : ℝ × ℝ | x + p.2 • g p.1 ∈ K} :=
    hK.isClosed.preimage (continuous_const.add (continuous_snd.smul (hg_cont.comp continuous_fst)))
  have hP_comp : IsCompact P :=
    (isCompact_Icc.prod isCompact_Icc).inter_right hP_closed_sub
  let S : Set ℝ := Prod.fst '' P
  have hS_comp : IsCompact S := hP_comp.image continuous_fst
  have h0P : ((0 : ℝ), (1 : ℝ)) ∈ P := by
    refine ⟨⟨⟨le_rfl, zero_le_one⟩, zero_le_one, (one_le_div₀ hm_pos).mpr hm_le_M⟩, ?_⟩
    dsimp [g]
    rw [sub_zero, one_smul, zero_smul, add_zero, one_smul, add_sub_cancel]
    exact interior_subset hp₀
  have h0S : (0 : ℝ) ∈ S := ⟨(0, 1), h0P, rfl⟩
  let s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_comp.isClosed.csSup_mem ⟨0, h0S⟩ hS_comp.bddAbove
  obtain ⟨⟨s', t₀⟩, hp₀_mem, hs'⟩ := hs₀_mem
  have hs₀_Icc : s₀ ∈ Icc (0 : ℝ) 1 := hs' ▸ hp₀_mem.1.1
  have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) (M / m) := hp₀_mem.1.2
  let k : EuclideanSpace ℝ (Fin n) := x + t₀ • g s₀
  have hkK : k ∈ K := by
    dsimp [k]; rw [← show s' = s₀ from hs']; exact hp₀_mem.2
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀_Icc.1 (fun ht0 ↦ hx ?_)
    have hkx : k = x := by dsimp [k]; rw [← ht0, zero_smul, add_zero]
    exact hkx ▸ hkK
  have hs₀_lt : s₀ < 1 := by
    refine lt_of_le_of_ne hs₀_Icc.2 (fun hs1 ↦ ?_)
    have hk_eq : k = x + t₀ • v₀ := by
      dsimp [k, g]; rw [hs1, sub_self, zero_smul, zero_add, one_smul]
    have hφk := hφ k hkK
    rw [hk_eq, add_sub_cancel_left, map_smul, smul_eq_mul, hφv₀, mul_zero] at hφk
    linarith
  refine ⟨k, hkK, fun t ht h_int ↦ ?_⟩
  have hkx_eq : x + t • (k - x) = x + (t * t₀) • g s₀ := by
    dsimp [k]; rw [add_sub_cancel_left, mul_smul]
  rw [hkx_eq] at h_int
  have hopen_pre : IsOpen {s : ℝ | x + (t * t₀) • g s ∈ interior K} :=
    isOpen_interior.preimage
      (by fun_prop : Continuous fun s : ℝ ↦ x + (t * t₀) • g s)
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hopen_pre s₀ h_int
  let s₁ : ℝ := min (s₀ + η / 2) 1
  have hs₀_lt_s₁ : s₀ < s₁ := lt_min (by linarith) hs₀_lt
  have hs₁_Icc : s₁ ∈ Icc (0 : ℝ) 1 := ⟨le_trans hs₀_Icc.1 hs₀_lt_s₁.le, min_le_right _ _⟩
  have hs₁_dist : dist s₁ s₀ < η := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs₀_lt_s₁.le)]
    linarith [min_le_left (s₀ + η / 2) 1]
  have hz₁_K : x + (t * t₀) • g s₁ ∈ K := interior_subset (hball hs₁_dist)
  have htt₀_nonneg : 0 ≤ t * t₀ := mul_nonneg ht.le ht₀_pos.le
  have htt₀_le : t * t₀ ≤ M / m := by
    refine (le_div_iff₀ hm_pos).mpr ?_
    calc (t * t₀) * m ≤ (t * t₀) * ‖g s₁‖ :=
          mul_le_mul_of_nonneg_left (hm_le s₁ hs₁_Icc) htt₀_nonneg
      _ = ‖(x + (t * t₀) • g s₁) - x‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htt₀_nonneg]
      _ ≤ M := hM_ge _ hz₁_K
  have hs₁_S : s₁ ∈ S := ⟨(s₁, t * t₀), ⟨⟨hs₁_Icc, htt₀_nonneg, htt₀_le⟩, hz₁_K⟩, rfl⟩
  have hs₁_le : s₁ ≤ s₀ := le_csSup hS_comp.bddAbove hs₁_S
  linarith

/-- For $n \ge 2$, any point $x \in L$ on an embedded $(n - 1)$-sphere $L$ enclosing a convex body
$K \subseteq \mathrm{filledHull}(L) \setminus L$ admits a second point $b \in L$, $b \ne x$, whose
secant line $\mathrm{aff}\{x, b\}$ is disjoint from $K$. -/
theorem exists_mem_ne_disjoint_affineSpan_of_enclosure {n : ℕ} (hn : 2 ≤ n)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K)
    (hL : IsEmbeddedSphereOfDim n L) (hKL : K ⊆ TauCeti.filledHull L \ L)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ L) :
    ∃ b ∈ L, b ≠ x ∧
      Disjoint (affineSpan ℝ ({x, b} : Set (EuclideanSpace ℝ (Fin n))) : Set _) K := by
  have hxK : x ∉ K := fun hmem ↦ (hKL hmem).2 hx
  obtain ⟨φ, c, hφK, hφx⟩ := geometric_hahn_banach_closed_point hK.convex hK.isClosed hxK
  let δ : ℝ := φ x - c
  have hδ : 0 < δ := sub_pos.mpr hφx
  have hφ_sub : ∀ z ∈ K, φ (z - x) ≤ -δ := fun z hz ↦ by
    rw [map_sub]; dsimp [δ]; linarith [hφK z hz]
  obtain ⟨k, hkK, hray⟩ := exists_boundary_ray_of_notMem hn hK hxK φ hδ hφ_sub
  obtain ⟨H, hH, hxH, hkH⟩ :=
    IsConvexBody.exists_supportingHyperplane_through_ray hK hkK hray
  obtain ⟨u, α, hu_ne, rfl, huK, _⟩ := (TauCeti.PDE.isSupportingHyperplane_iff K H).mp hH
  have hα : α = ⟪u, x⟫ := hxH.symm
  have huk : ⟪u, k - x⟫ = 0 := by rw [inner_sub_right, hkH, hxH, sub_self]
  have hφk_neg : φ (k - x) < 0 := lt_of_le_of_lt (hφ_sub k hkK) (by linarith)
  let w : EuclideanSpace ℝ (Fin n) := u - (φ u / φ (k - x)) • (k - x)
  have hφw : φ w = 0 := by
    dsimp [w]
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hφk_neg.ne, sub_self]
  have huw : ⟪u, w⟫ = ‖u‖ ^ 2 := by
    dsimp [w]
    rw [inner_sub_right, real_inner_smul_right, huk, mul_zero, sub_zero, real_inner_self_eq_norm_sq]
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    rw [hw0, inner_zero_right] at huw
    exact hu_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp huw.symm))
  obtain ⟨t₀, ht₀_pos, hbL⟩ := exists_pos_smul_mem_of_mem_enclosure hL (hKL hkK) hw_ne
  let b : EuclideanSpace ℝ (Fin n) := k + t₀ • w
  have hub_pos : 0 < ⟪u, b - x⟫ := by
    have hbx : b - x = (k - x) + t₀ • w := by dsimp [b]; abel
    rw [hbx, inner_add_right, real_inner_smul_right, huk, zero_add, huw]
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    positivity
  have hbx_ne : b ≠ x := fun hEq ↦ by
    rw [hEq, sub_self, inner_zero_right] at hub_pos
    exact hub_pos.false
  have hφb_neg : φ (b - x) ≤ -δ := by
    have hbx : b - x = (k - x) + t₀ • w := by dsimp [b]; abel
    rw [hbx, map_add, map_smul, hφw, smul_zero, add_zero]
    exact hφ_sub k hkK
  refine ⟨b, hbL, hbx_ne, Set.disjoint_left.mpr fun z hz_aff hzK ↦ ?_⟩
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz_aff
  have hzx : z - x = s • (b - x) := by
    rw [← hs, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]
  rcases lt_or_ge 0 s with hs_pos | hs_nonpos
  · have huz_gt : α < ⟪u, z⟫ := by
      have huz_eq : ⟪u, z⟫ = α + s * ⟪u, b - x⟫ := by
        calc ⟪u, z⟫ = ⟪u, x + (z - x)⟫ := by rw [add_sub_cancel]
          _ = ⟪u, x⟫ + ⟪u, s • (b - x)⟫ := by rw [inner_add_right, hzx]
          _ = α + s * ⟪u, b - x⟫ := by rw [hα, real_inner_smul_right]
      linarith [mul_pos hs_pos hub_pos]
    exact (huK z hzK).not_gt huz_gt
  · have hφz_nonneg : 0 ≤ φ (z - x) := by
      rw [hzx, map_smul, smul_eq_mul]
      exact mul_nonneg_of_nonpos_of_nonpos hs_nonpos (le_trans hφb_neg (by linarith))
    linarith [hφ_sub z hzK]

/-- In dimension $n \ge 3$, every affine line $\mathrm{aff}\{x, b\}$ ($x \ne b$) disjoint from a
convex body $K$ lies in two supporting hyperplanes of $K$ whose contact points with
$\mathrm{frontier}(K)$ are distinct. -/
theorem exists_two_graze_of_disjoint_affineSpan_pair {n : ℕ} (hn : 3 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K)
    {x b : EuclideanSpace ℝ (Fin n)} (hxb : x ≠ b)
    (hdisj : Disjoint (affineSpan ℝ ({x, b} : Set (EuclideanSpace ℝ (Fin n))) : Set _) K) :
    ∃ k₁ ∈ frontier K, ∃ k₂ ∈ frontier K, k₁ ≠ k₂ ∧
      ∃ H₁ H₂ : Set (EuclideanSpace ℝ (Fin n)),
        TauCeti.PDE.IsSupportingHyperplane K H₁ ∧
        TauCeti.PDE.IsSupportingHyperplane K H₂ ∧
        x ∈ H₁ ∧ b ∈ H₁ ∧ k₁ ∈ H₁ ∧ x ∈ H₂ ∧ b ∈ H₂ ∧ k₂ ∈ H₂ := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ ({b - x} : Set _)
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
    have hk_aff : k ∈ (affineSpan ℝ ({x, b} : Set _) : Set _) := by
      rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      exact ⟨t, by rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ht, sub_add_cancel]⟩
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
    have h1 := hu₀_K k₀ hk₀
    rw [h0, Submodule.coe_zero, inner_zero_left] at h1
    linarith
  have hV_rank : Module.finrank ℝ V ≤ 1 := finrank_span_singleton (sub_ne_zero.mpr hxb.symm) |>.le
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
  let eE : EuclideanSpace ℝ (Fin n) := (e : Vᗮ)
  let uE : EuclideanSpace ℝ (Fin n) := u₀
  have heE_V : eE ∈ Vᗮ := (e : Vᗮ).2
  have heE_ne : eE ≠ 0 := fun h0 ↦ he_ne (Subtype.ext (Subtype.ext h0))
  have heE_norm_pos : 0 < ‖eE‖ := norm_pos_iff.mpr heE_ne
  have heE_orth_uE : ⟪eE, uE⟫ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mp e.2 : ⟪(e : Vᗮ), u₀⟫ = 0)
  have huE_orth_eE : ⟪uE, eE⟫ = 0 := (real_inner_comm eE uE).trans heE_orth_uE
  let r : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ⟪eE, z - x⟫ / (-⟪uE, z - x⟫)
  have hdenom_pos : ∀ z ∈ K, 0 < -⟪uE, z - x⟫ := fun z hz ↦ by linarith [hu₀_K z hz]
  have hr_cont : ContinuousOn r K := ContinuousOn.div
    ((continuous_const.inner (continuous_id.sub continuous_const)).continuousOn)
    ((continuous_const.inner (continuous_id.sub continuous_const)).neg.continuousOn)
    (fun z hz ↦ (hdenom_pos z hz).ne')
  obtain ⟨k₁, hk₁K, hk₁_max⟩ := hK.isCompact.exists_isMaxOn hK.nonempty hr_cont
  obtain ⟨k₂, hk₂K, hk₂_min⟩ := hK.isCompact.exists_isMinOn hK.nonempty hr_cont
  let q₁ : EuclideanSpace ℝ (Fin n) := eE + r k₁ • uE
  let q₂ : EuclideanSpace ℝ (Fin n) := -eE + (-r k₂) • uE
  have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ by
    have hd : ⟪q₁, eE⟫ = ‖eE‖ ^ 2 := by
      dsimp [q₁]
      rw [inner_add_left, real_inner_smul_left, huE_orth_eE, real_inner_self_eq_norm_sq]; ring
    rw [h0, inner_zero_left] at hd
    exact heE_norm_pos.ne' (sq_eq_zero_iff.mp hd.symm)
  have hq₂_ne : q₂ ≠ 0 := fun h0 ↦ by
    have hd : ⟪q₂, eE⟫ = -(‖eE‖ ^ 2) := by
      dsimp [q₂]
      rw [inner_add_left, inner_neg_left, real_inner_smul_left, huE_orth_eE,
        real_inner_self_eq_norm_sq]; ring
    rw [h0, inner_zero_left] at hd
    exact heE_norm_pos.ne' (sq_eq_zero_iff.mp (by linarith))
  have hq₁_K : ∀ z ∈ K, ⟪q₁, z⟫ ≤ ⟪q₁, x⟫ := fun z hz ↦ by
    have hmul : ⟪eE, z - x⟫ ≤ r k₁ * (-⟪uE, z - x⟫) :=
      (div_le_iff₀ (hdenom_pos z hz)).mp (hk₁_max hz)
    have hsub : ⟪q₁, z - x⟫ ≤ 0 := by
      dsimp [q₁]; rw [inner_add_left, real_inner_smul_left]; linarith
    rw [inner_sub_right] at hsub; linarith
  have hq₂_K : ∀ z ∈ K, ⟪q₂, z⟫ ≤ ⟪q₂, x⟫ := fun z hz ↦ by
    have hmul : r k₂ * (-⟪uE, z - x⟫) ≤ ⟪eE, z - x⟫ :=
      (le_div_iff₀ (hdenom_pos z hz)).mp (hk₂_min hz)
    have hsub : ⟪q₂, z - x⟫ ≤ 0 := by
      dsimp [q₂]; rw [inner_add_left, inner_neg_left, real_inner_smul_left]; linarith
    rw [inner_sub_right] at hsub; linarith
  have hq₁_k₁ : ⟪q₁, k₁⟫ = ⟪q₁, x⟫ := by
    have hne : ⟪uE, k₁ - x⟫ ≠ 0 := neg_ne_zero.mp (hdenom_pos k₁ hk₁K).ne'
    have hsub : ⟪q₁, k₁ - x⟫ = 0 := by
      dsimp [q₁, r]; rw [inner_add_left, real_inner_smul_left]; field_simp; ring
    rw [inner_sub_right] at hsub; linarith
  have hq₂_k₂ : ⟪q₂, k₂⟫ = ⟪q₂, x⟫ := by
    have hne : ⟪uE, k₂ - x⟫ ≠ 0 := neg_ne_zero.mp (hdenom_pos k₂ hk₂K).ne'
    have hsub : ⟪q₂, k₂ - x⟫ = 0 := by
      dsimp [q₂, r]
      rw [inner_add_left, inner_neg_left, real_inner_smul_left]
      field_simp; ring
    rw [inner_sub_right] at hsub; linarith
  have hq₁_b : ⟪q₁, b⟫ = ⟪q₁, x⟫ := by
    have hq₁V : q₁ ∈ Vᗮ := Vᗮ.add_mem heE_V (Vᗮ.smul_mem (r k₁) u₀.2)
    have horth :=
      (Submodule.mem_orthogonal' V q₁).mp hq₁V (b - x) (Submodule.mem_span_singleton_self _)
    rw [inner_sub_right] at horth; linarith
  have hq₂_b : ⟪q₂, b⟫ = ⟪q₂, x⟫ := by
    have hq₂V : q₂ ∈ Vᗮ := Vᗮ.add_mem (Vᗮ.neg_mem heE_V) (Vᗮ.smul_mem (-r k₂) u₀.2)
    have horth :=
      (Submodule.mem_orthogonal' V q₂).mp hq₂V (b - x) (Submodule.mem_span_singleton_self _)
    rw [inner_sub_right] at horth; linarith
  have hk₁_fr : k₁ ∈ frontier K := by
    refine ⟨hK.isClosed.closure_eq.symm ▸ hk₁K, fun hint ↦ ?_⟩
    have hlt := inner_lt_of_mem_interior_of_supportingHyperplane hq₁_ne hq₁_K hint
    linarith [hq₁_k₁]
  have hk₂_fr : k₂ ∈ frontier K := by
    refine ⟨hK.isClosed.closure_eq.symm ▸ hk₂K, fun hint ↦ ?_⟩
    have hlt := inner_lt_of_mem_interior_of_supportingHyperplane hq₂_ne hq₂_K hint
    linarith [hq₂_k₂]
  have hk_ne : k₁ ≠ k₂ := fun hEq ↦ by
    obtain ⟨p₀, hp₀⟩ := hK.nonempty_interior
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
    let step : ℝ := (ε / 2) / ‖eE‖
    have hstep_pos : 0 < step := by positivity
    let zPos : EuclideanSpace ℝ (Fin n) := p₀ + step • eE
    let zNeg : EuclideanSpace ℝ (Fin n) := p₀ - step • eE
    have hzPosK : zPos ∈ K := interior_subset (hball (by
      rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hstep_pos.le]
      dsimp [step]; rw [div_mul_cancel₀ _ heE_norm_pos.ne']; linarith))
    have hzNegK : zNeg ∈ K := interior_subset (hball (by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hstep_pos.le]
      dsimp [step]; rw [div_mul_cancel₀ _ heE_norm_pos.ne']; linarith))
    have hu_pos : 0 < -⟪uE, p₀ - x⟫ := hdenom_pos p₀ (interior_subset hp₀)
    have hu_zPos : -⟪uE, zPos - x⟫ = -⟪uE, p₀ - x⟫ := by
      have hzpx : zPos - x = (p₀ - x) + step • eE := by dsimp [zPos]; abel
      rw [hzpx, inner_add_right, real_inner_smul_right, huE_orth_eE, mul_zero, add_zero]
    have hu_zNeg : -⟪uE, zNeg - x⟫ = -⟪uE, p₀ - x⟫ := by
      have hzmx : zNeg - x = (p₀ - x) - step • eE := by dsimp [zNeg]; abel
      rw [hzmx, inner_sub_right, real_inner_smul_right, huE_orth_eE, mul_zero, sub_zero]
    have he_lt : ⟪eE, zNeg - x⟫ < ⟪eE, zPos - x⟫ := by
      have hzpx : zPos - x = (p₀ - x) + step • eE := by dsimp [zPos]; abel
      have hzmx : zNeg - x = (p₀ - x) - step • eE := by dsimp [zNeg]; abel
      rw [hzpx, hzmx, inner_add_right, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      have hpos_diff : 0 < step * ‖eE‖ ^ 2 := by positivity
      linarith
    have hr_lt : r zNeg < r zPos := by
      dsimp [r]; rw [hu_zPos, hu_zNeg]
      exact div_lt_div_of_pos_right he_lt hu_pos
    have hmin_le : r k₂ ≤ r zNeg := hk₂_min hzNegK
    have hle_max : r zPos ≤ r k₁ := hk₁_max hzPosK
    rw [hEq] at hle_max
    linarith
  refine ⟨k₁, hk₁_fr, k₂, hk₂_fr, hk_ne,
    {z | ⟪q₁, z⟫ = ⟪q₁, x⟫}, {z | ⟪q₂, z⟫ = ⟪q₂, x⟫},
    (TauCeti.PDE.isSupportingHyperplane_iff K _).mpr
      ⟨q₁, ⟪q₁, x⟫, hq₁_ne, rfl, hq₁_K, ⟨k₁, hk₁K, hq₁_k₁⟩⟩,
    (TauCeti.PDE.isSupportingHyperplane_iff K _).mpr
      ⟨q₂, ⟪q₂, x⟫, hq₂_ne, rfl, hq₂_K, ⟨k₂, hk₂K, hq₂_k₂⟩⟩,
    rfl, hq₁_b, hq₁_k₁, rfl, hq₂_b, hq₂_k₂⟩

end DisjointSecantAndGraze

end Papers.arxiv_2108_01732
