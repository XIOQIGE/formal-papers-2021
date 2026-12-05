module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingzhai Fan, Xiaochun Fang, "Comparison
   properties of asymptotically tracially approximation C*-algebras", arXiv:2101.09881v1,
   https://arxiv.org/abs/2101.09881v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09881.CornerProjectionMaps
public import Papers.arxiv_2101_09881.SimpleCorners

import Mathlib.Order.Filter.Finite

/-!
# Corner Approximate Embeddings and Asymptotic Projection Families for $\mathrm{ATA}\mathcal{P}$

Construction of the corner projection $q = \mathrm{nearProjection}(\alpha(p)) \in B$, the
re-normalized unital completely positive approximate embedding
$\alpha_{\mathrm{in}} : p A p \to_{\mathrm{CP}} q B q$, and the asymptotic subprojection and
unitary families $(f_n, u_n)$ in $p A p$ and $\mathcal{U}(A)$ used in Lemma 2.4 of
`arXiv:2101.09881v1`, formalized in Lean with standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.09881».exists_corner_near_proj_approx`: constructs the corner projection
  $q \in B$ with $\mathcal{P}(q B q)$ and the unital CP $F$-$\varepsilon$ approximate embedding
  $\alpha_{\mathrm{in}} : p A p \to_{\mathrm{CP}} q B q$.
- `Papers.«arxiv-2101.09881».exists_corner_asymptotic_proj_family`: extracts the eventual
  subprojection family $f_n \in (p A p)_{\mathrm{proj}}$ and close unitaries
  $u_n \in \mathcal{U}(A)$ approximating $\beta_{n + N_0}(q)$, together with quantitative
  $\sqrt{3\delta}$ and $\delta$ distance estimates.

## Source correspondence

Source: Qingzhai Fan and Xiaochun Fang, `arXiv:2101.09881v1`.
- Section 2, Lemma 2.4 (`\label{lem:2.6}`, lines 172--176): hereditary corner approximation
  ingredients.
-/

public section
noncomputable section

open Filter
open scoped CStarAlgebra ComplexOrder Matrix Topology

universe u

namespace Papers.arxiv_2101_09881

section ATACornerApprox

/-- Given a unital CP $F_A$-$\delta$ approximate embedding $\alpha : A \to_{\mathrm{CP}} B$ with
$B \in \mathcal{P}$ and $p \in F_A$, constructs $q = \mathrm{nearProjection}(\alpha(p)) \in B$,
verifies $\mathcal{P}(q B q)$, and produces a unital CP $F$-$\varepsilon$ approximate embedding
$\alpha_{\mathrm{in}} : p A p \to_{\mathrm{CP}} q B q$. -/
theorem exists_corner_near_proj_approx
    {P : CStarProperty.{u}}
    (hP_her : ∀ (B D : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Nontrivial D]
      (ι : D →⋆ₙₐ[ℂ] B), Function.Injective ι → (NonUnitalStarAlgHom.range ι).IsHereditary →
      P B → P D)
    {A B : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {p : A} (hp : IsStarProjection p) (hp0 : p ≠ 0) [DecidableEq hp.corner] (hPB : P B)
    (α : A →CP B) (hα1 : α 1 = 1)
    {F : Finset hp.corner} {F_A : Finset A}
    (hp_FA : p ∈ F_A)
    (hmem_FA : ∀ x ∈ F ∪ (F.biUnion fun x ↦ F.image fun y ↦ x * y), (x : A) ∈ F_A)
    {M δ ε : ℝ} (hM1 : 1 ≤ M) (hM_mem : ∀ x ∈ F, ‖x‖ ≤ M)
    (hδ_pos : 0 < δ) (hδ_lt : δ ≤ 1 / 1000000)
    (hMδ : M * δ ≤ ε / 2000) (hM2δ : M ^ 2 * δ ≤ ε / 2000) (hδ_eps : 45 * M ^ 2 * δ + δ < ε)
    (hαemb : IsApproxEmbedding α F_A δ) :
    ∃ (q : B) (hq : IsStarProjection q),
      P hq.corner ∧
      ∃ α_in : hp.corner →CP hq.corner,
        ‖q - α p‖ ≤ 2 * δ ∧
        α_in 1 = 1 ∧
        (∀ x ∈ F ∪ (F.biUnion fun x ↦ F.image fun y ↦ x * y), ∀ K : ℝ, 1 ≤ K → ‖x‖ ≤ K →
          ‖(α_in x : B) - α (x : A)‖ ≤ 15 * K * δ) ∧
        IsApproxEmbedding α_in F ε := by
  let F_prod : Finset hp.corner := F ∪ (F.biUnion fun x ↦ F.image fun y ↦ x * y)
  have hmem_prod {x y : hp.corner} (hx : x ∈ F) (hy : y ∈ F) : x * y ∈ F_prod :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ hy⟩)
  have hαc : IsContractiveCP α := isContractiveCP_of_map_one hα1
  have hαp_sa : IsSelfAdjoint (α p) := (map_nonneg α hp.nonneg).isSelfAdjoint
  have hαp_near : ‖(α p) ^ 2 - α p‖ < δ := by
    have hm := hαemb.1 p hp_FA p hp_FA
    rw [hp.isIdempotentElem.eq, ← sq] at hm
    simpa only [norm_sub_rev] using hm
  have hαp_quarter : ‖(α p) ^ 2 - α p‖ < 1 / 4 :=
    hαp_near.trans_le (hδ_lt.trans (by norm_num))
  let q : B := CStarAlgebra.nearProjection (α p)
  have hq : IsStarProjection q := CStarAlgebra.isStarProjection_nearProjection (α p)
  have hq_dist : ‖q - α p‖ ≤ 2 * δ :=
    (CStarAlgebra.norm_nearProjection_sub_le hαp_sa hαp_quarter).trans (by linarith)
  have hp_norm : ‖p‖ = 1 := by
    refine le_antisymm hp.norm_le ?_
    by_contra hlt; push Not at hlt
    have hsq : ‖p‖ ^ 2 < ‖p‖ := by nlinarith [norm_nonneg p, norm_pos_iff.mpr hp0]
    have heq : ‖p‖ ^ 2 = ‖p‖ := by
      rw [sq, ← CStarRing.norm_self_mul_star, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
    linarith
  have hαp_gt : 1 - δ < ‖α p‖ := by
    have hgt := hαemb.2 p hp_FA
    rwa [hp_norm] at hgt
  have hq0 : q ≠ 0 := fun hq_zero ↦ by
    have hle : ‖α p‖ ≤ 2 * δ := by
      simpa only [hq_zero, zero_sub, norm_neg] using hq_dist
    linarith
  have _ : Nontrivial hq.corner := ⟨⟨0, 1, fun h01 ↦ hq0 (congrArg Subtype.val h01).symm⟩⟩
  have hP_qBq : P hq.corner := hP_her B hq.corner
    (NonUnitalStarSubalgebraClass.subtype hq.corner) Subtype.coe_injective
    (by
      have hrange : NonUnitalStarAlgHom.range (NonUnitalStarSubalgebraClass.subtype hq.corner) =
          hq.corner := NonUnitalStarSubalgebra.range_val hq.corner
      rw [hrange]; exact hq.isHereditary_corner) hPB
  have hqαpq_dist : ‖q * α p * q - q‖ ≤ 2 * δ := by
    have heq : q * α p * q - q = q * (α p - q) * q := by
      rw [mul_sub, sub_mul, mul_assoc q q q, hq.isIdempotentElem.eq, hq.isIdempotentElem.eq]
    rw [heq]
    calc ‖q * (α p - q) * q‖ ≤ ‖q‖ * ‖α p - q‖ * ‖q‖ := norm_mul₃_le
      _ ≤ 1 * (2 * δ) * 1 := by
          gcongr
          · exact hq.norm_le
          · rw [norm_sub_rev]; exact hq_dist
          · exact hq.norm_le
      _ = 2 * δ := by ring
  have hqαpq_half : ‖q * α p * q - q‖ < 1 / 2 := hqαpq_dist.trans_lt (by linarith)
  have hqαpq_sa : IsSelfAdjoint (q * α p * q) := by
    rw [IsSelfAdjoint, star_mul, star_mul, hq.isSelfAdjoint.star_eq, hαp_sa.star_eq, mul_assoc]
  obtain ⟨hα_inv, hhα_sa, hhα_mul, hhα_norm⟩ :=
    exists_near_proj_corner_invSqrt hq (hq.mul_mem_corner (α p)) hqαpq_sa hqαpq_half
  have hhα_dist : ‖(hα_inv : B) - q‖ ≤ 4 * δ := hhα_norm.trans (by linarith)
  have hhα_norm_le : ‖(hα_inv : B)‖ ≤ 1 + 4 * δ := by
    have hsplit : (hα_inv : B) = ((hα_inv : B) - q) + q := by abel
    calc ‖(hα_inv : B)‖ = ‖((hα_inv : B) - q) + q‖ := congrArg norm hsplit
      _ ≤ ‖(hα_inv : B) - q‖ + ‖q‖ := norm_add_le _ _
      _ ≤ 4 * δ + 1 := add_le_add hhα_dist hq.norm_le
      _ = 1 + 4 * δ := by ring
  let α_in : hp.corner →CP hq.corner :=
    compCP (cornerSandwichCP hq hα_inv hhα_sa) (compCP α
      (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap
        (NonUnitalStarSubalgebraClass.subtype hp.corner)))
  have hα_in_one : α_in 1 = 1 := hhα_mul
  have hα_in_c : IsContractiveCP α_in := isContractiveCP_of_map_one hα_in_one
  have hα_in_approx_bound (x : hp.corner) (hx : x ∈ F_prod) (K : ℝ) (hK1 : 1 ≤ K) (hxK : ‖x‖ ≤ K) :
      ‖(α_in x : B) - α (x : A)‖ ≤ 15 * K * δ := by
    have hax_norm : ‖α (x : A)‖ ≤ K := (hαc (x : A)).trans hxK
    have hpxp : ‖q * α (x : A) * q - α (x : A)‖ ≤ 4 * K * δ + 2 * δ := by
      have h1 : ‖α p * α (x : A) - α (x : A)‖ < δ := by
        have hm := hαemb.1 p hp_FA (x : A) (hmem_FA x hx)
        have hpx : p * (x : A) = (x : A) := congrArg Subtype.val (one_mul x)
        rw [hpx, norm_sub_rev] at hm; exact hm
      have h2 : ‖α (x : A) * α p - α (x : A)‖ < δ := by
        have hm := hαemb.1 (x : A) (hmem_FA x hx) p hp_FA
        have hxp : (x : A) * p = (x : A) := congrArg Subtype.val (mul_one x)
        rw [hxp, norm_sub_rev] at hm; exact hm
      have hqax : ‖q * α (x : A) - α (x : A)‖ ≤ 2 * K * δ + δ := by
        have heq : q * α (x : A) - α (x : A) =
            (q - α p) * α (x : A) + (α p * α (x : A) - α (x : A)) := by noncomm_ring
        have hmul_bd : ‖(q - α p) * α (x : A)‖ ≤ 2 * K * δ := by
          calc ‖(q - α p) * α (x : A)‖ ≤ ‖q - α p‖ * ‖α (x : A)‖ := norm_mul_le _ _
            _ ≤ (2 * δ) * K := mul_le_mul hq_dist hax_norm (norm_nonneg _) (by positivity)
            _ = 2 * K * δ := by ring
        rw [heq]; exact (norm_add_le _ _).trans (add_le_add hmul_bd h1.le)
      have haxq : ‖α (x : A) * q - α (x : A)‖ ≤ 2 * K * δ + δ := by
        have heq : α (x : A) * q - α (x : A) =
            α (x : A) * (q - α p) + (α (x : A) * α p - α (x : A)) := by noncomm_ring
        have hmul_bd : ‖α (x : A) * (q - α p)‖ ≤ 2 * K * δ := by
          calc ‖α (x : A) * (q - α p)‖ ≤ ‖α (x : A)‖ * ‖q - α p‖ := norm_mul_le _ _
            _ ≤ K * (2 * δ) := mul_le_mul hax_norm hq_dist (norm_nonneg _) (by positivity)
            _ = 2 * K * δ := by ring
        rw [heq]; exact (norm_add_le _ _).trans (add_le_add hmul_bd h2.le)
      have hsplit2 : q * α (x : A) * q - α (x : A) =
          q * (α (x : A) * q - α (x : A)) + (q * α (x : A) - α (x : A)) := by noncomm_ring
      rw [hsplit2]
      calc ‖q * (α (x : A) * q - α (x : A)) + (q * α (x : A) - α (x : A))‖
          ≤ ‖q * (α (x : A) * q - α (x : A))‖ + ‖q * α (x : A) - α (x : A)‖ := norm_add_le _ _
        _ ≤ ‖q‖ * ‖α (x : A) * q - α (x : A)‖ + ‖q * α (x : A) - α (x : A)‖ :=
            add_le_add (norm_mul_le _ _) le_rfl
        _ ≤ 1 * (2 * K * δ + δ) + (2 * K * δ + δ) := by gcongr; exact hq.norm_le
        _ = 4 * K * δ + 2 * δ := by ring
    have hconj : ‖(hα_inv : B) * (q * α (x : A) * q) * (hα_inv : B) - q * α (x : A) * q‖ ≤
        8 * K * δ + 16 * K * δ ^ 2 := by
      have hqaxq_le : ‖q * α (x : A) * q‖ ≤ K :=
        norm_mul₃_le.trans (by
          calc ‖q‖ * ‖α (x : A)‖ * ‖q‖ ≤ 1 * K * 1 := by
                gcongr
                · exact hq.norm_le
                · exact hq.norm_le
            _ = K := by ring)
      have hsplit : (hα_inv : B) * (q * α (x : A) * q) * (hα_inv : B) - q * α (x : A) * q =
          ((hα_inv : B) - q) * (q * α (x : A) * q) * (hα_inv : B) +
            (q * α (x : A) * q) * ((hα_inv : B) - q) := by
        have hq1 : q * (q * α (x : A) * q) = q * α (x : A) * q := by
          rw [← mul_assoc q (q * α (x : A)) q, ← mul_assoc q q (α (x : A)),
            hq.isIdempotentElem.eq]
        have hq2 : (q * α (x : A) * q) * q = q * α (x : A) * q := by
          rw [mul_assoc (q * α (x : A)) q q, hq.isIdempotentElem.eq]
        calc (hα_inv : B) * (q * α (x : A) * q) * (hα_inv : B) - q * α (x : A) * q
            = ((hα_inv : B) - q) * (q * α (x : A) * q) * (hα_inv : B) +
              (q * (q * α (x : A) * q)) * ((hα_inv : B) - q) +
              (q * (q * α (x : A) * q) * q - q * α (x : A) * q) := by noncomm_ring
          _ = ((hα_inv : B) - q) * (q * α (x : A) * q) * (hα_inv : B) +
              (q * α (x : A) * q) * ((hα_inv : B) - q) := by rw [hq1, hq2, sub_self, add_zero]
      rw [hsplit]
      calc ‖((hα_inv : B) - q) * (q * α (x : A) * q) * (hα_inv : B) +
              (q * α (x : A) * q) * ((hα_inv : B) - q)‖
          ≤ ‖(hα_inv : B) - q‖ * ‖q * α (x : A) * q‖ * ‖(hα_inv : B)‖ +
              ‖q * α (x : A) * q‖ * ‖(hα_inv : B) - q‖ :=
            (norm_add_le _ _).trans (add_le_add norm_mul₃_le (norm_mul_le _ _))
        _ ≤ (4 * δ) * K * (1 + 4 * δ) + K * (4 * δ) := by gcongr
        _ = 8 * K * δ + 16 * K * δ ^ 2 := by ring
    change ‖(hα_inv : B) * (q * α (x : A) * q) * (hα_inv : B) - α (x : A)‖ ≤ _
    have hsplit : (hα_inv : B) * (q * α (x : A) * q) * (hα_inv : B) - α (x : A) =
        ((hα_inv : B) * (q * α (x : A) * q) * (hα_inv : B) - q * α (x : A) * q) +
        (q * α (x : A) * q - α (x : A)) := by abel
    rw [hsplit]
    have h16 : 16 * K * δ ^ 2 ≤ K * δ := by
      have : 16 * δ ≤ 1 := by linarith
      nlinarith [show 0 ≤ K * δ by positivity]
    have h2d : 2 * δ ≤ 2 * K * δ := by nlinarith
    exact (norm_add_le _ _).trans (by linarith)
  have hα_in_emb : IsApproxEmbedding α_in F ε := by
    refine ⟨fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩
    · have h1 := hα_in_approx_bound x (Finset.mem_union_left _ hx) M hM1 (hM_mem x hx)
      have h2 := hα_in_approx_bound y (Finset.mem_union_left _ hy) M hM1 (hM_mem y hy)
      have h12 := hα_in_approx_bound (x * y) (hmem_prod hx hy) (M ^ 2)
        (one_le_pow₀ hM1)
        ((norm_mul_le x y).trans (by
          rw [sq]; exact mul_le_mul (hM_mem x hx) (hM_mem y hy) (norm_nonneg _) (by positivity)))
      have hdiff_xy : ‖(α_in x : B) * (α_in y : B) - α (x : A) * α (y : A)‖ ≤
          30 * M ^ 2 * δ := by
        have heq : (α_in x : B) * (α_in y : B) - α (x : A) * α (y : A) =
            ((α_in x : B) - α (x : A)) * (α_in y : B) +
              α (x : A) * ((α_in y : B) - α (y : A)) := by noncomm_ring
        have hax : ‖α (x : A)‖ ≤ M := (hαc (x : A)).trans (hM_mem x hx)
        have hay_in : ‖(α_in y : B)‖ ≤ M := (hα_in_c y).trans (hM_mem y hy)
        rw [heq]
        calc ‖((α_in x : B) - α (x : A)) * (α_in y : B) +
                α (x : A) * ((α_in y : B) - α (y : A))‖
            ≤ ‖(α_in x : B) - α (x : A)‖ * ‖(α_in y : B)‖ +
                ‖α (x : A)‖ * ‖(α_in y : B) - α (y : A)‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
          _ ≤ (15 * M * δ) * M + M * (15 * M * δ) := by gcongr
          _ = 30 * M ^ 2 * δ := by ring
      have hm_A := hαemb.1 (x : A) (hmem_FA x (Finset.mem_union_left _ hx))
        (y : A) (hmem_FA y (Finset.mem_union_left _ hy))
      have heq_sub : ((α_in (x * y) - α_in x * α_in y : hq.corner) : B) =
          ((α_in (x * y) : B) - α ((x * y : hp.corner) : A)) +
          (α ((x : A) * (y : A)) - α (x : A) * α (y : A)) -
          ((α_in x : B) * (α_in y : B) - α (x : A) * α (y : A)) := by
        have hxy_val : ((x * y : hp.corner) : A) = (x : A) * (y : A) := rfl
        rw [hxy_val]
        change (α_in (x * y) : B) - (α_in x : B) * (α_in y : B) = _
        abel
      have hnorm_eq : ‖α_in (x * y) - α_in x * α_in y‖ =
          ‖((α_in (x * y) - α_in x * α_in y : hq.corner) : B)‖ := rfl
      rw [hnorm_eq, heq_sub]
      have htri : ‖((α_in (x * y) : B) - α ((x * y : hp.corner) : A)) +
            (α ((x : A) * (y : A)) - α (x : A) * α (y : A)) -
            ((α_in x : B) * (α_in y : B) - α (x : A) * α (y : A))‖ ≤
          15 * M ^ 2 * δ + ‖α ((x : A) * (y : A)) - α (x : A) * α (y : A)‖ +
            30 * M ^ 2 * δ := by
        calc ‖((α_in (x * y) : B) - α ((x * y : hp.corner) : A)) +
                (α ((x : A) * (y : A)) - α (x : A) * α (y : A)) -
                ((α_in x : B) * (α_in y : B) - α (x : A) * α (y : A))‖
            ≤ ‖((α_in (x * y) : B) - α ((x * y : hp.corner) : A)) +
                (α ((x : A) * (y : A)) - α (x : A) * α (y : A))‖ +
                ‖(α_in x : B) * (α_in y : B) - α (x : A) * α (y : A)‖ := norm_sub_le _ _
          _ ≤ (‖(α_in (x * y) : B) - α ((x * y : hp.corner) : A)‖ +
                ‖α ((x : A) * (y : A)) - α (x : A) * α (y : A)‖) +
                ‖(α_in x : B) * (α_in y : B) - α (x : A) * α (y : A)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ _ := add_le_add (add_le_add h12 le_rfl) hdiff_xy
      linarith
    · have h1 := hα_in_approx_bound x (Finset.mem_union_left _ hx) M hM1 (hM_mem x hx)
      have h2 := hαemb.2 (x : A) (hmem_FA x (Finset.mem_union_left _ hx))
      have hnorm : ‖(x : A)‖ - δ < ‖(α_in x : B)‖ + 15 * M * δ := by
        have : ‖α (x : A)‖ ≤ ‖(α_in x : B)‖ + ‖(α_in x : B) - α (x : A)‖ := by
          have hsub : α (x : A) = (α_in x : B) - ((α_in x : B) - α (x : A)) := by abel
          calc ‖α (x : A)‖ = ‖(α_in x : B) - ((α_in x : B) - α (x : A))‖ := congrArg norm hsub
            _ ≤ _ := norm_sub_le _ _
        linarith
      have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
      have hδ_e : δ ≤ ε / 2000 :=
        calc δ = 1 * δ := (one_mul δ).symm
          _ ≤ M ^ 2 * δ := mul_le_mul_of_nonneg_right hM2 hδ_pos.le
          _ ≤ ε / 2000 := hM2δ
      have hx_norm : ‖(x : A)‖ = ‖x‖ := rfl
      have hax_norm : ‖(α_in x : B)‖ = ‖α_in x‖ := rfl
      linarith
  exact ⟨q, hq, hP_qBq, α_in, hq_dist, hα_in_one, hα_in_approx_bound, hα_in_emb⟩

/-- Extracts a threshold $N_0 \in \mathbb{N}$, a sequence of $*$-projections $f_n \in p A p$,
and a sequence of unitaries $u_n \in \mathcal{U}(A)$ such that $u_n^* f_n u_n$ is
$\mathrm{nearProjection}(\beta_{n+N_0}(q))$, together with quantitative closeness estimates. -/
theorem exists_corner_asymptotic_proj_family
    {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {p : A} (hp : IsStarProjection p) {q : B} (hq : IsStarProjection q)
    (α : A →CP B) (β : ℕ → B →CP A) (γ : ℕ → A →CP A)
    (hβc : ∀ n, IsContractiveCP (β n))
    {F_A : Finset A} (hp_FA : p ∈ F_A)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ ≤ 1 / 1000000)
    (hrem : ∀ x ∈ F_A, ∀ n, ‖x - γ n x - β n (α x)‖ < δ)
    (hβmul : ∀ x y : B, Tendsto (fun n ↦ ‖β n (x * y) - β n x * β n y‖) atTop (𝓝 0))
    (hq_dist : ‖q - α p‖ ≤ 2 * δ)
    (F : Finset hp.corner) (α_in : hp.corner →CP hq.corner) :
    ∃ (N₀ : ℕ) (f_n : ℕ → hp.corner) (u_n : ℕ → unitary A),
      (∀ n, ‖β (n + N₀) q ^ 2 - β (n + N₀) q‖ < δ) ∧
      Tendsto (fun n ↦ ‖β (n + N₀) q ^ 2 - β (n + N₀) q‖) atTop (𝓝 0) ∧
      (∀ n, ‖β (n + N₀) (1 - q) * β (n + N₀) (α p) - β (n + N₀) ((1 - q) * α p)‖ < δ) ∧
      (∀ n, ∀ x ∈ F,
        ‖β (n + N₀) (α_in x : B) - β (n + N₀) q * β (n + N₀) (α_in x : B) * β (n + N₀) q‖ < δ) ∧
      (∀ n, IsStarProjection (f_n n)) ∧
      (∀ n, ‖(f_n n : A) - (u_n n : A) * β (n + N₀) q * star (u_n n : A)‖ ≤
        2 * ‖β (n + N₀) q ^ 2 - β (n + N₀) q‖) ∧
      (∀ n, ‖(u_n n : A) - 1‖ ≤ 28 * Real.sqrt (3 * δ) + 56 * δ) ∧
      (∀ n, ‖(f_n n : A) - β (n + N₀) q‖ ≤ 56 * Real.sqrt (3 * δ) + 114 * δ) := by
  classical
  have hβq_sa (n : ℕ) : IsSelfAdjoint (β n q) := (map_nonneg (β n) hq.nonneg).isSelfAdjoint
  have hβq_idem : Tendsto (fun n ↦ ‖β n q ^ 2 - β n q‖) atTop (𝓝 0) := by
    have h := hβmul q q
    rw [hq.isIdempotentElem.eq] at h
    simpa only [sq, norm_sub_rev] using h
  have hβ1mq_p : Tendsto (fun n ↦ ‖β n (1 - q) * β n (α p) - β n ((1 - q) * α p)‖)
      atTop (𝓝 0) := by
    simpa only [norm_sub_rev] using hβmul (1 - q) (α p)
  have hβq_p_lim (n : ℕ) : ‖β n q - (p - γ n p)‖ < 3 * δ := by
    have h1 : ‖β n q - β n (α p)‖ ≤ 2 * δ := by
      rw [← map_sub]; exact (hβc n (q - α p)).trans hq_dist
    have h2 : ‖p - γ n p - β n (α p)‖ < δ := hrem p hp_FA n
    have hsplit : β n q - (p - γ n p) = (β n q - β n (α p)) - (p - γ n p - β n (α p)) := by
      abel
    rw [hsplit]; exact (norm_sub_le _ _).trans_lt (by linarith)
  have h1mp_βq (n : ℕ) : ‖(1 - p) * β n q‖ ≤ Real.sqrt (3 * δ) ∧
      ‖β n q * (1 - p)‖ ≤ Real.sqrt (3 * δ) := by
    have hba : 0 ≤ β n q := map_nonneg (β n) hq.nonneg
    have hγp_nn : 0 ≤ γ n p := map_nonneg (γ n) hp.nonneg
    have h1βq : ‖β n q‖ ≤ 1 := (hβc n q).trans hq.norm_le
    have hclose : ‖β n q + γ n p - (1 - (1 - p))‖ ≤ 3 * δ := by
      simpa [sub_sub_cancel, add_sub_assoc, sub_eq_add_neg, add_assoc] using (hβq_p_lim n).le
    exact norm_sub_mul_of_nonneg_close hp.one_sub hba hγp_nn h1βq hclose
  have hβ_qaxq_lim : ∀ x ∈ F,
      Tendsto (fun n ↦ ‖β n (α_in x : B) - β n q * β n (α_in x : B) * β n q‖) atTop (𝓝 0) := by
    intro x _
    have hq_id : q * (α_in x : B) * q = (α_in x : B) := (α_in x).2
    have hL : Tendsto (fun n ↦ ‖β n (q * (α_in x : B)) - β n q * β n (α_in x : B)‖) atTop (𝓝 0) :=
      hβmul q (α_in x : B)
    have hR : Tendsto (fun n ↦ ‖β n ((q * (α_in x : B)) * q) -
        β n (q * (α_in x : B)) * β n q‖) atTop (𝓝 0) :=
      hβmul (q * (α_in x : B)) q
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hL.add hR)
    have hsplit : β n (α_in x : B) - β n q * β n (α_in x : B) * β n q =
        (β n ((q * (α_in x : B)) * q) - β n (q * (α_in x : B)) * β n q) +
        (β n (q * (α_in x : B)) - β n q * β n (α_in x : B)) * β n q := by
      rw [hq_id]; noncomm_ring
    rw [hsplit]
    calc ‖(β n ((q * (α_in x : B)) * q) - β n (q * (α_in x : B)) * β n q) +
            (β n (q * (α_in x : B)) - β n q * β n (α_in x : B)) * β n q‖
        ≤ ‖β n ((q * (α_in x : B)) * q) - β n (q * (α_in x : B)) * β n q‖ +
            ‖β n (q * (α_in x : B)) - β n q * β n (α_in x : B)‖ * ‖β n q‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
      _ ≤ ‖β n ((q * (α_in x : B)) * q) - β n (q * (α_in x : B)) * β n q‖ +
            ‖β n (q * (α_in x : B)) - β n q * β n (α_in x : B)‖ * 1 := by
          gcongr; exact (hβc n q).trans hq.norm_le
      _ = _ := by ring
  have hev_cond : ∀ᶠ n in atTop,
      ‖β n q ^ 2 - β n q‖ < δ ∧
      ‖β n (1 - q) * β n (α p) - β n ((1 - q) * α p)‖ < δ ∧
      ∀ x ∈ F, ‖β n (α_in x : B) - β n q * β n (α_in x : B) * β n q‖ < δ := by
    refine ((tendsto_order.mp hβq_idem).2 δ hδ_pos).and
      (((tendsto_order.mp hβ1mq_p).2 δ hδ_pos).and ?_)
    exact (eventually_all_finset F).mpr fun x hx ↦
      (tendsto_order.mp (hβ_qaxq_lim x hx)).2 δ hδ_pos
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_cond
  have hev_data (n : ℕ) :
      ‖β (n + N₀) q ^ 2 - β (n + N₀) q‖ < δ ∧
      ‖β (n + N₀) (1 - q) * β (n + N₀) (α p) - β (n + N₀) ((1 - q) * α p)‖ < δ ∧
      ∀ x ∈ F, ‖β (n + N₀) (α_in x : B) -
        β (n + N₀) q * β (n + N₀) (α_in x : B) * β (n + N₀) q‖ < δ :=
    hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  let η_n (n : ℕ) : ℝ := ‖β (n + N₀) q ^ 2 - β (n + N₀) q‖
  have hη_lt (n : ℕ) : η_n n < δ := (hev_data n).1
  let e_n (n : ℕ) : A := CStarAlgebra.nearProjection (β (n + N₀) q)
  have he_proj (n : ℕ) : IsStarProjection (e_n n) :=
    CStarAlgebra.isStarProjection_nearProjection _
  have he_dist_exact (n : ℕ) : ‖e_n n - β (n + N₀) q‖ ≤ 2 * η_n n :=
    CStarAlgebra.norm_nearProjection_sub_le (hβq_sa (n + N₀))
      ((hη_lt n).trans_le (hδ_lt.trans (by norm_num)))
  have he_dist (n : ℕ) : ‖e_n n - β (n + N₀) q‖ ≤ 2 * δ :=
    (he_dist_exact n).trans (by linarith [hη_lt n])
  have he_pe_dist (n : ℕ) : ‖e_n n - p * e_n n * p‖ ≤ 2 * Real.sqrt (3 * δ) + 4 * δ := by
    have h1 : ‖(1 - p) * e_n n‖ ≤ Real.sqrt (3 * δ) + 2 * δ := by
      have heq : (1 - p) * e_n n = (1 - p) * (e_n n - β (n + N₀) q) + (1 - p) * β (n + N₀) q := by
        noncomm_ring
      rw [heq]
      calc ‖(1 - p) * (e_n n - β (n + N₀) q) + (1 - p) * β (n + N₀) q‖
          ≤ ‖1 - p‖ * ‖e_n n - β (n + N₀) q‖ + ‖(1 - p) * β (n + N₀) q‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
        _ ≤ 1 * (2 * δ) + Real.sqrt (3 * δ) := by
            gcongr
            · exact hp.one_sub.norm_le
            · exact he_dist n
            · exact (h1mp_βq (n + N₀)).1
        _ = Real.sqrt (3 * δ) + 2 * δ := by ring
    have h2 : ‖p * e_n n * (1 - p)‖ ≤ Real.sqrt (3 * δ) + 2 * δ := by
      have hR : ‖e_n n * (1 - p)‖ ≤ Real.sqrt (3 * δ) + 2 * δ := by
        have heq : e_n n * (1 - p) = (e_n n - β (n + N₀) q) * (1 - p) + β (n + N₀) q * (1 - p) := by
          noncomm_ring
        rw [heq]
        calc ‖(e_n n - β (n + N₀) q) * (1 - p) + β (n + N₀) q * (1 - p)‖
            ≤ ‖e_n n - β (n + N₀) q‖ * ‖1 - p‖ + ‖β (n + N₀) q * (1 - p)‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
          _ ≤ (2 * δ) * 1 + Real.sqrt (3 * δ) := by
              gcongr
              · exact he_dist n
              · exact hp.one_sub.norm_le
              · exact (h1mp_βq (n + N₀)).2
          _ = Real.sqrt (3 * δ) + 2 * δ := by ring
      calc ‖p * e_n n * (1 - p)‖ = ‖p * (e_n n * (1 - p))‖ := by rw [mul_assoc]
        _ ≤ ‖p‖ * ‖e_n n * (1 - p)‖ := norm_mul_le _ _
        _ ≤ 1 * (Real.sqrt (3 * δ) + 2 * δ) := by gcongr; exact hp.norm_le
        _ = Real.sqrt (3 * δ) + 2 * δ := one_mul _
    have hsplit : e_n n - p * e_n n * p = (1 - p) * e_n n + p * e_n n * (1 - p) := by noncomm_ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  have hsqrt3_le : Real.sqrt (3 * δ) ≤ 1 / 500 := by
    have h3d : 3 * δ ≤ (1 / 500 : ℝ) ^ 2 := by linarith
    calc Real.sqrt (3 * δ) ≤ Real.sqrt ((1 / 500 : ℝ) ^ 2) := Real.sqrt_le_sqrt h3d
      _ = 1 / 500 := Real.sqrt_sq (by norm_num)
  have he_pe_lt (n : ℕ) : ‖e_n n - p * e_n n * p‖ < 1 / 100 := by linarith [he_pe_dist n]
  have hpep_sq_dist (n : ℕ) :
      ‖(⟨p * e_n n * p, hp.mul_mem_corner (e_n n)⟩ : hp.corner) ^ 2 -
        ⟨p * e_n n * p, hp.mul_mem_corner (e_n n)⟩‖ < 1 / 4 := by
    let pe : A := p * e_n n * p
    have hpe_norm : ‖pe‖ ≤ 1 := norm_mul₃_le.trans (by
      calc ‖p‖ * ‖e_n n‖ * ‖p‖ ≤ 1 * 1 * 1 := by
            gcongr
            · exact hp.norm_le
            · exact (he_proj n).norm_le
            · exact hp.norm_le
        _ = 1 := by ring)
    have hid_pe : pe * pe - pe =
        (pe - e_n n) * pe + e_n n * (pe - e_n n) + (e_n n - pe) := by
      have hee : e_n n * e_n n = e_n n := (he_proj n).isIdempotentElem.eq
      calc pe * pe - pe
          = (pe - e_n n) * pe + e_n n * (pe - e_n n) + (e_n n * e_n n - pe) := by noncomm_ring
        _ = (pe - e_n n) * pe + e_n n * (pe - e_n n) + (e_n n - pe) := by rw [hee]
    rw [sq]
    change ‖pe * pe - pe‖ < 1 / 4
    rw [hid_pe]
    have hpe_e : ‖pe - e_n n‖ < 1 / 100 := by rw [norm_sub_rev]; exact he_pe_lt n
    calc ‖(pe - e_n n) * pe + e_n n * (pe - e_n n) + (e_n n - pe)‖
        ≤ ‖(pe - e_n n) * pe‖ + ‖e_n n * (pe - e_n n)‖ + ‖e_n n - pe‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖pe - e_n n‖ * ‖pe‖ + ‖e_n n‖ * ‖pe - e_n n‖ + ‖e_n n - pe‖ := by
          gcongr <;> exact norm_mul_le _ _
      _ ≤ ‖pe - e_n n‖ * 1 + 1 * ‖pe - e_n n‖ + ‖e_n n - pe‖ := by
          gcongr; exact (he_proj n).norm_le
      _ < 1 / 4 := by linarith [he_pe_lt n]
  let f_n (n : ℕ) : hp.corner :=
    CStarAlgebra.nearProjection ⟨p * e_n n * p, hp.mul_mem_corner (e_n n)⟩
  have hf_proj (n : ℕ) : IsStarProjection (f_n n : hp.corner) :=
    CStarAlgebra.isStarProjection_nearProjection _
  have hf_proj_A (n : ℕ) : IsStarProjection ((f_n n : hp.corner) : A) :=
    (hf_proj n).map (NonUnitalStarSubalgebraClass.subtype hp.corner)
  have hf_dist_pe (n : ℕ) : ‖(f_n n : A) - p * e_n n * p‖ ≤
      12 * Real.sqrt (3 * δ) + 24 * δ := by
    let pec : hp.corner := ⟨p * e_n n * p, hp.mul_mem_corner (e_n n)⟩
    have hpec_sa : IsSelfAdjoint pec := Subtype.ext <| by
      change star (p * e_n n * p) = p * e_n n * p
      rw [star_mul, star_mul, hp.isSelfAdjoint.star_eq, (he_proj n).isSelfAdjoint.star_eq,
        mul_assoc]
    have hnear := CStarAlgebra.norm_nearProjection_sub_le hpec_sa (hpep_sq_dist n)
    have hid_pe : ‖pec ^ 2 - pec‖ ≤ 3 * ‖e_n n - p * e_n n * p‖ := by
      let pe : A := p * e_n n * p
      have hpe_norm : ‖pe‖ ≤ 1 := norm_mul₃_le.trans (by
        calc ‖p‖ * ‖e_n n‖ * ‖p‖ ≤ 1 * 1 * 1 := by
              gcongr
              · exact hp.norm_le
              · exact (he_proj n).norm_le
              · exact hp.norm_le
          _ = 1 := by ring)
      have hid : pe * pe - pe = (pe - e_n n) * pe + e_n n * (pe - e_n n) + (e_n n - pe) := by
        have hee : e_n n * e_n n = e_n n := (he_proj n).isIdempotentElem.eq
        calc pe * pe - pe
            = (pe - e_n n) * pe + e_n n * (pe - e_n n) + (e_n n * e_n n - pe) := by noncomm_ring
          _ = (pe - e_n n) * pe + e_n n * (pe - e_n n) + (e_n n - pe) := by rw [hee]
      rw [sq]
      have heq_norm : ‖pec * pec - pec‖ = ‖pe * pe - pe‖ := rfl
      rw [heq_norm, hid]
      calc ‖(pe - e_n n) * pe + e_n n * (pe - e_n n) + (e_n n - pe)‖
          ≤ ‖(pe - e_n n) * pe‖ + ‖e_n n * (pe - e_n n)‖ + ‖e_n n - pe‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ ‖pe - e_n n‖ * ‖pe‖ + ‖e_n n‖ * ‖pe - e_n n‖ + ‖e_n n - pe‖ := by
            gcongr <;> exact norm_mul_le _ _
        _ ≤ ‖pe - e_n n‖ * 1 + 1 * ‖pe - e_n n‖ + ‖e_n n - pe‖ := by
            gcongr; exact (he_proj n).norm_le
        _ = 3 * ‖e_n n - pe‖ := by rw [norm_sub_rev]; ring
    have hnear' : ‖(f_n n : A) - p * e_n n * p‖ ≤ 2 * ‖pec ^ 2 - pec‖ := hnear
    have h6 : ‖(f_n n : A) - p * e_n n * p‖ ≤ 6 * ‖e_n n - p * e_n n * p‖ := by linarith
    have hpe' := he_pe_dist n
    linarith
  have hf_e_dist (n : ℕ) : ‖(f_n n : A) - e_n n‖ ≤ 14 * Real.sqrt (3 * δ) + 28 * δ := by
    have hsplit : (f_n n : A) - e_n n =
        ((f_n n : A) - p * e_n n * p) - (e_n n - p * e_n n * p) := by abel
    rw [hsplit]
    exact (norm_sub_le _ _).trans (by linarith [hf_dist_pe n, he_pe_dist n])
  have hf_e_lt1 (n : ℕ) : ‖e_n n - (f_n n : A)‖ < 1 / 4 := by
    rw [norm_sub_rev]; linarith [hf_e_dist n]
  let u_n (n : ℕ) : unitary A :=
    (he_proj n).closeProjUnitary (hf_proj_A n) ((hf_e_lt1 n).trans (by norm_num))
  have hu_conj (n : ℕ) : (u_n n : A) * e_n n * star (u_n n : A) = (f_n n : A) :=
    (he_proj n).closeProjUnitary_conj (hf_proj_A n) _
  have hu_dist (n : ℕ) : ‖(u_n n : A) - 1‖ ≤ 28 * Real.sqrt (3 * δ) + 56 * δ := by
    have h1 : ‖(u_n n : A) - 1‖ ≤ 2 * ‖e_n n - (f_n n : A)‖ :=
      norm_closeProjUnitary_sub_one_le (he_proj n) (hf_proj_A n)
        ((hf_e_lt1 n).trans (by norm_num))
    have hf' : ‖e_n n - (f_n n : A)‖ ≤ 14 * Real.sqrt (3 * δ) + 28 * δ := by
      rw [norm_sub_rev]; exact hf_e_dist n
    linarith
  have hu_norm_le (n : ℕ) : ‖(u_n n : A)‖ ≤ 1 := by
    by_cases hnt : Nontrivial A
    · exact (CStarRing.norm_coe_unitary (u_n n)).le
    · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
      rw [Subsingleton.elim (u_n n : A) 0, norm_zero]; exact zero_le_one
  have hf_βq_dist_exact (n : ℕ) :
      ‖(f_n n : A) - (u_n n : A) * β (n + N₀) q * star (u_n n : A)‖ ≤ 2 * η_n n := by
    rw [← hu_conj n]
    have heq : (u_n n : A) * e_n n * star (u_n n : A) -
        (u_n n : A) * β (n + N₀) q * star (u_n n : A) =
        (u_n n : A) * (e_n n - β (n + N₀) q) * star (u_n n : A) := by noncomm_ring
    rw [heq]
    calc ‖(u_n n : A) * (e_n n - β (n + N₀) q) * star (u_n n : A)‖
        ≤ ‖(u_n n : A)‖ * ‖e_n n - β (n + N₀) q‖ * ‖star (u_n n : A)‖ := norm_mul₃_le
      _ ≤ 1 * (2 * η_n n) * 1 := by
          gcongr
          · exact hu_norm_le n
          · exact he_dist_exact n
          · rw [norm_star]; exact hu_norm_le n
      _ = 2 * η_n n := by ring
  have hfn_βq_dist (n : ℕ) : ‖(f_n n : A) - β (n + N₀) q‖ ≤ 56 * Real.sqrt (3 * δ) + 114 * δ := by
    have h1 : ‖(f_n n : A) - (u_n n : A) * β (n + N₀) q * star (u_n n : A)‖ ≤ 2 * δ :=
      (hf_βq_dist_exact n).trans (by linarith [hη_lt n])
    have h2 : ‖(u_n n : A) * β (n + N₀) q * star (u_n n : A) - β (n + N₀) q‖ ≤
        56 * Real.sqrt (3 * δ) + 112 * δ := by
      have heq2 : (u_n n : A) * β (n + N₀) q * star (u_n n : A) - β (n + N₀) q =
          ((u_n n : A) - 1) * β (n + N₀) q * star (u_n n : A) +
            β (n + N₀) q * (star (u_n n : A) - 1) := by noncomm_ring
      rw [heq2]
      calc ‖((u_n n : A) - 1) * β (n + N₀) q * star (u_n n : A) +
              β (n + N₀) q * (star (u_n n : A) - 1)‖
          ≤ ‖(u_n n : A) - 1‖ * ‖β (n + N₀) q‖ * ‖star (u_n n : A)‖ +
              ‖β (n + N₀) q‖ * ‖star (u_n n : A) - 1‖ :=
            (norm_add_le _ _).trans (add_le_add norm_mul₃_le (norm_mul_le _ _))
        _ ≤ (28 * Real.sqrt (3 * δ) + 56 * δ) * 1 * 1 +
              1 * (28 * Real.sqrt (3 * δ) + 56 * δ) := by
            gcongr
            · exact hu_dist n
            · exact (hβc (n + N₀) q).trans hq.norm_le
            · rw [norm_star]; exact hu_norm_le n
            · exact (hβc (n + N₀) q).trans hq.norm_le
            · rw [← star_one (R := A), ← star_sub, norm_star]; exact hu_dist n
        _ = 56 * Real.sqrt (3 * δ) + 112 * δ := by ring
    have hsplit : (f_n n : A) - β (n + N₀) q =
        ((f_n n : A) - (u_n n : A) * β (n + N₀) q * star (u_n n : A)) +
        ((u_n n : A) * β (n + N₀) q * star (u_n n : A) - β (n + N₀) q) := by abel
    rw [hsplit]; exact (norm_add_le _ _).trans (by linarith)
  exact ⟨N₀, f_n, u_n, hη_lt, hβq_idem.comp (tendsto_add_atTop_nat N₀),
    fun n ↦ (hev_data n).2.1, fun n ↦ (hev_data n).2.2, hf_proj,
    hf_βq_dist_exact, hu_dist, hfn_βq_dist⟩

end ATACornerApprox

end Papers.arxiv_2101_09881
