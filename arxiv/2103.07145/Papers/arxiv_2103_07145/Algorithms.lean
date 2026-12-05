module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Zhou, "Block sparse signal recovery
   via minimizing the block $q$-ratio sparsity", arXiv:2103.07145 (v1),
   https://arxiv.org/abs/2103.07145. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07145.Defs

/-!
# Change-of-Variable Reformulations, CCP Ascent, and Toy Example

This module formalizes the algorithmic change-of-variable reformulations, the convex-concave
procedure (CCP) surrogate linearizations and monotone objective ascent theorems, and the concrete
five-block noiseless recovery toy example for block $q$-ratio sparsity minimization.

## Main declarations

- **Change-of-variable and maximization reformulations**: `Papers.arxiv_2103_07145.IsL2CvmMin`,
  `Papers.arxiv_2103_07145.IsL2TopCvmMin`, `Papers.arxiv_2103_07145.IsL2MaxQ`,
  `Papers.arxiv_2103_07145.IsL2TopMaxQ`,
  `Papers.arxiv_2103_07145.isL2ConstrainedMin_iff_isL2CvmMin`,
  `Papers.arxiv_2103_07145.isL2CvmMin_iff_isL2ConstrainedMin`,
  `Papers.arxiv_2103_07145.isL2TopConstrainedMin_iff_isL2TopCvmMin`,
  `Papers.arxiv_2103_07145.isL2TopCvmMin_iff_isL2TopConstrainedMin`,
  `Papers.arxiv_2103_07145.isL2MaxQ_iff_isL2ConstrainedMin`,
  `Papers.arxiv_2103_07145.isL2TopMaxQ_iff_isL2TopConstrainedMin`.
- **Convex-concave procedure (CCP) linearizations and ascent**:
  `Papers.arxiv_2103_07145.ccpSurrogate`, `Papers.arxiv_2103_07145.ccpTopSurrogate`,
  `Papers.arxiv_2103_07145.ccpSurrogate_le_blockLpNorm`,
  `Papers.arxiv_2103_07145.ccpTopSurrogate_le_blockLpNorm_top`,
  `Papers.arxiv_2103_07145.IsCcpL2Step`, `Papers.arxiv_2103_07145.IsCcpL2TopStep`,
  `Papers.arxiv_2103_07145.IsCcpTopL2Step`, `Papers.arxiv_2103_07145.IsCcpTopL2TopStep`,
  `Papers.arxiv_2103_07145.blockLpNorm_le_of_isCcpL2Step`,
  `Papers.arxiv_2103_07145.blockLpNorm_le_of_isCcpL2TopStep`,
  `Papers.arxiv_2103_07145.blockLpNorm_top_le_of_isCcpTopL2Step`,
  `Papers.arxiv_2103_07145.blockLpNorm_top_le_of_isCcpTopL2TopStep`.
- **Concrete five-block toy example**: `Papers.arxiv_2103_07145.toyBlockDim`,
  `Papers.arxiv_2103_07145.toyMatrix`, `Papers.arxiv_2103_07145.toyMeas`,
  `Papers.arxiv_2103_07145.toyParam`, `Papers.arxiv_2103_07145.toyMatrix_mulVec_eq_iff`,
  `Papers.arxiv_2103_07145.blockL0Norm_toyParam_zero`,
  `Papers.arxiv_2103_07145.blockL0Norm_toyParam_nine`,
  `Papers.arxiv_2103_07145.blockL0Norm_toyParam_ten`,
  `Papers.arxiv_2103_07145.isUniqueNoiselessMin_toyParam_zero_top`,
  `Papers.arxiv_2103_07145.isUniqueNoiselessMin_toyParam_zero_two`.

## Source correspondence

- `arXiv:2103.07145`
  `Block_sparse_signal_recovery_via_minimizing_block_q-ratio_sparsity.tex`:
  - Section 2 toy example (``): `toyBlockDim`, `toyMatrix`, `toyMeas`,
    `toyParam`, `toyMatrix_mulVec_eq_iff`, `blockL0Norm_toyParam_zero`,
    `blockL0Norm_toyParam_nine`, `blockL0Norm_toyParam_ten`,
    `isUniqueNoiselessMin_toyParam_zero_top`, `isUniqueNoiselessMin_toyParam_zero_two`.
  - Section 4 change-of-variable (``, ``): `IsL2CvmMin`, `IsL2TopCvmMin`,
    and global-minimizer equivalences with `IsL2ConstrainedMin` and `IsL2TopConstrainedMin`.
  - Section 4 maximization reformulations (``, ``): `IsL2MaxQ`,
    `IsL2TopMaxQ`, and their global-minimizer equivalences.
  - Section 4 convex-concave procedure (``): `ccpSurrogate`, `ccpTopSurrogate`,
    `IsCcpL2Step`, `IsCcpL2TopStep`, `IsCcpTopL2Step`, `IsCcpTopL2TopStep`, and monotone
    objective ascent theorems.

## Formalization Notes

None.
-/

@[expose] public section

open EuclideanSpace Filter Finset Real
open scoped ENNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2103_07145

/-! ### Change-of-Variable and Maximization Reformulations -/

section ChangeOfVariable

section AbstractEquivalences

private def IsConstrainedRatioMin
    {α : Type*} {ι : α → Type*} [Fintype α] [∀ j, Fintype (ι j)]
    (P : EuclideanSpace ℝ (Σ j : α, ι j) → Prop) (q : ℝ≥0∞)
    (xHat : EuclideanSpace ℝ (Σ j : α, ι j)) : Prop :=
  xHat ≠ 0 ∧ P xHat ∧ ∀ z : EuclideanSpace ℝ (Σ j : α, ι j), z ≠ 0 → P z →
    blockLpNorm xHat 1 / blockLpNorm xHat q ≤ blockLpNorm z 1 / blockLpNorm z q

private def IsCvmRatioMin {α : Type*} {ι : α → Type*} [Fintype α] [∀ j, Fintype (ι j)]
    (P : EuclideanSpace ℝ (Σ j : α, ι j) → Prop) (q : ℝ≥0∞)
    (vHat : EuclideanSpace ℝ (Σ j : α, ι j)) (tHat : ℝ) : Prop :=
  0 < tHat ∧ blockLpNorm vHat 1 = 1 ∧ P ((1 / tHat) • vHat) ∧
    ∀ (v : EuclideanSpace ℝ (Σ j : α, ι j)) (t : ℝ), 0 < t → blockLpNorm v 1 = 1 →
      P ((1 / t) • v) → 1 / blockLpNorm vHat q ≤ 1 / blockLpNorm v q

private def IsMaxQRatio {α : Type*} {ι : α → Type*} [Fintype α] [∀ j, Fintype (ι j)]
    (P : EuclideanSpace ℝ (Σ j : α, ι j) → Prop) (q : ℝ≥0∞) (t₀ : ℝ)
    (vHat : EuclideanSpace ℝ (Σ j : α, ι j)) (tHat : ℝ) : Prop :=
  t₀ ≤ tHat ∧ blockLpNorm vHat 1 ≤ 1 ∧ P ((1 / tHat) • vHat) ∧
    ∀ (v : EuclideanSpace ℝ (Σ j : α, ι j)) (t : ℝ), t₀ ≤ t → blockLpNorm v 1 ≤ 1 →
      P ((1 / t) • v) → blockLpNorm v q ≤ blockLpNorm vHat q

private lemma smul_inv_smul_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    {c : ℝ} (hc : c ≠ 0) (x : E) : c • ((1 / c) • x) = x := by
  rw [smul_smul, mul_one_div_cancel hc, one_smul]

private lemma norm_smul_inv_eq_one {α : Type*} {ι : α → Type*}
    [Fintype α] [∀ j, Fintype (ι j)] {x : EuclideanSpace ℝ (Σ j : α, ι j)} (hx : x ≠ 0) :
    blockLpNorm ((1 / blockLpNorm x 1) • x) 1 = 1 := by
  have hx1 : 0 < blockLpNorm x 1 := (blockLpNorm_pos_iff zero_lt_one x).mpr hx
  rw [blockLpNorm_smul zero_lt_one, Real.norm_of_nonneg (one_div_pos.mpr hx1).le,
    one_div_mul_cancel hx1.ne']

private lemma ratio_smul_of_norm_one {α : Type*} {ι : α → Type*}
    [Fintype α] [∀ j, Fintype (ι j)] {q : ℝ≥0∞} (hq : 0 < q)
    {v : EuclideanSpace ℝ (Σ j : α, ι j)} (hv : blockLpNorm v 1 = 1)
    {t : ℝ} (ht : 0 < t) :
    blockLpNorm ((1 / t) • v) 1 / blockLpNorm ((1 / t) • v) q = 1 / blockLpNorm v q := by
  have ht1 : 0 < 1 / t := one_div_pos.mpr ht
  rw [blockLpNorm_smul zero_lt_one, blockLpNorm_smul hq, Real.norm_of_nonneg ht1.le, hv, mul_one,
    div_mul_cancel_left₀ ht1.ne', one_div]

private lemma isConstrainedRatioMin_iff_isCvmRatioMin {α : Type*} {ι : α → Type*}
    [Fintype α] [∀ j, Fintype (ι j)]
    (P : EuclideanSpace ℝ (Σ j : α, ι j) → Prop) {q : ℝ≥0∞} (hq : 1 < q)
    (xHat : EuclideanSpace ℝ (Σ j : α, ι j)) :
    IsConstrainedRatioMin P q xHat ↔
      IsCvmRatioMin P q ((1 / blockLpNorm xHat 1) • xHat) (1 / blockLpNorm xHat 1) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  constructor
  · rintro ⟨hx0, hPx, hmin⟩
    have hx1 : 0 < blockLpNorm xHat 1 := (blockLpNorm_pos_iff zero_lt_one xHat).mpr hx0
    have htHat : 0 < 1 / blockLpNorm xHat 1 := one_div_pos.mpr hx1
    have hvHat1 := norm_smul_inv_eq_one hx0
    have hrec : (1 / (1 / blockLpNorm xHat 1)) • ((1 / blockLpNorm xHat 1) • xHat) = xHat := by
      rw [one_div_one_div]; exact smul_inv_smul_self hx1.ne' xHat
    refine ⟨htHat, hvHat1, by rwa [hrec], fun v t ht hv1 hPv ↦ ?_⟩
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv1
    have hle := hmin ((1 / t) • v) (smul_ne_zero (one_div_ne_zero ht.ne') hv0) hPv
    rwa [← hrec, ratio_smul_of_norm_one hq0 hvHat1 htHat, ratio_smul_of_norm_one hq0 hv1 ht] at hle
  · rintro ⟨htHat, hvHat1, hPv, hmin⟩
    have hx0 : xHat ≠ 0 := by rintro rfl; simp at htHat
    have hx1 : 0 < blockLpNorm xHat 1 := (blockLpNorm_pos_iff zero_lt_one xHat).mpr hx0
    have hrec : (1 / (1 / blockLpNorm xHat 1)) • ((1 / blockLpNorm xHat 1) • xHat) = xHat := by
      rw [one_div_one_div]; exact smul_inv_smul_self hx1.ne' xHat
    rw [hrec] at hPv
    refine ⟨hx0, hPv, fun z hz0 hPz ↦ ?_⟩
    have hz1 : 0 < blockLpNorm z 1 := (blockLpNorm_pos_iff zero_lt_one z).mpr hz0
    have hrec_z : (1 / (1 / blockLpNorm z 1)) • ((1 / blockLpNorm z 1) • z) = z := by
      rw [one_div_one_div]; exact smul_inv_smul_self hz1.ne' z
    have hle := hmin ((1 / blockLpNorm z 1) • z) (1 / blockLpNorm z 1)
      (one_div_pos.mpr hz1) (norm_smul_inv_eq_one hz0) (by rwa [hrec_z])
    rw [← ratio_smul_of_norm_one hq0 hvHat1 htHat,
      ← ratio_smul_of_norm_one hq0 (norm_smul_inv_eq_one hz0) (one_div_pos.mpr hz1),
      hrec, hrec_z] at hle
    exact hle

private lemma isCvmRatioMin_iff_isConstrainedRatioMin {α : Type*} {ι : α → Type*}
    [Fintype α] [∀ j, Fintype (ι j)]
    (P : EuclideanSpace ℝ (Σ j : α, ι j) → Prop) {q : ℝ≥0∞} (hq : 1 < q)
    (vHat : EuclideanSpace ℝ (Σ j : α, ι j)) (tHat : ℝ) :
    IsCvmRatioMin P q vHat tHat ↔ 0 < tHat ∧ blockLpNorm vHat 1 = 1 ∧
      IsConstrainedRatioMin P q ((1 / tHat) • vHat) := by
  have hbridge : ∀ (htHat : 0 < tHat) (hvHat1 : blockLpNorm vHat 1 = 1),
      1 / blockLpNorm ((1 / tHat) • vHat) 1 = tHat ∧
      (1 / blockLpNorm ((1 / tHat) • vHat) 1) • ((1 / tHat) • vHat) = vHat := by
    intro htHat hvHat1
    have h1 : blockLpNorm ((1 / tHat) • vHat) 1 = 1 / tHat := by
      rw [blockLpNorm_smul zero_lt_one, Real.norm_of_nonneg (one_div_pos.mpr htHat).le, hvHat1,
        mul_one]
    have ht_eq : 1 / blockLpNorm ((1 / tHat) • vHat) 1 = tHat := by rw [h1, one_div_one_div]
    exact ⟨ht_eq, by rw [ht_eq]; exact smul_inv_smul_self htHat.ne' vHat⟩
  constructor
  · intro h; obtain ⟨ht_eq, hv_eq⟩ := hbridge h.1 h.2.1
    refine ⟨h.1, h.2.1, ?_⟩
    rw [isConstrainedRatioMin_iff_isCvmRatioMin P hq, hv_eq, ht_eq]; exact h
  · rintro ⟨htHat, hvHat1, hc⟩; obtain ⟨ht_eq, hv_eq⟩ := hbridge htHat hvHat1
    rw [isConstrainedRatioMin_iff_isCvmRatioMin P hq, hv_eq, ht_eq] at hc; exact hc

private lemma isMaxQRatio_iff_isCvmRatioMin {α : Type*} {ι : α → Type*}
    [Fintype α] [∀ j, Fintype (ι j)]
    (P : EuclideanSpace ℝ (Σ j : α, ι j) → Prop) {q : ℝ≥0∞} (hq : 1 < q)
    {a t₀ : ℝ} (ha : 0 < a) (ht₀ : t₀ = 1 / a)
    (hbound : ∀ z, P z → blockLpNorm z 1 ≤ a) (hex : ∃ z₀, z₀ ≠ 0 ∧ P z₀)
    (vHat : EuclideanSpace ℝ (Σ j : α, ι j)) (tHat : ℝ) :
    IsMaxQRatio P q t₀ vHat tHat ↔ IsCvmRatioMin P q vHat tHat := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have ht₀_pos : 0 < t₀ := ht₀ ▸ one_div_pos.mpr ha
  constructor
  · rintro ⟨htHat_ge, hvHat_le, hPv, hmax⟩
    have htHat : 0 < tHat := ht₀_pos.trans_le htHat_ge
    obtain ⟨z₀, hz₀_ne, hPz₀⟩ := hex
    have hz₀_pos : 0 < blockLpNorm z₀ 1 := (blockLpNorm_pos_iff zero_lt_one z₀).mpr hz₀_ne
    have ht₁_ge : t₀ ≤ 1 / blockLpNorm z₀ 1 :=
      ht₀ ▸ one_div_le_one_div_of_le hz₀_pos (hbound z₀ hPz₀)
    have hrec_z₀ : (1 / (1 / blockLpNorm z₀ 1)) • ((1 / blockLpNorm z₀ 1) • z₀) = z₀ := by
      rw [one_div_one_div]; exact smul_inv_smul_self hz₀_pos.ne' z₀
    have hv₁_le_hat := hmax _ _ ht₁_ge (norm_smul_inv_eq_one hz₀_ne).le (by rwa [hrec_z₀])
    have hvHat_q_pos : 0 < blockLpNorm vHat q := ((blockLpNorm_pos_iff hq0 _).mpr
      (smul_ne_zero (one_div_ne_zero hz₀_pos.ne') hz₀_ne)).trans_le hv₁_le_hat
    have hvHat_ne : vHat ≠ 0 := (blockLpNorm_pos_iff hq0 vHat).mp hvHat_q_pos
    have hvHat_1_pos : 0 < blockLpNorm vHat 1 := (blockLpNorm_pos_iff zero_lt_one vHat).mpr hvHat_ne
    have hc_ge : 1 ≤ 1 / blockLpNorm vHat 1 := (one_le_div hvHat_1_pos).mpr hvHat_le
    have hrec_vHat : (1 / ((1 / blockLpNorm vHat 1) * tHat)) •
        ((1 / blockLpNorm vHat 1) • vHat) = (1 / tHat) • vHat := by
      rw [smul_smul]; congr 1; field_simp [hvHat_1_pos.ne', htHat.ne']
    have hmax_c := hmax ((1 / blockLpNorm vHat 1) • vHat) ((1 / blockLpNorm vHat 1) * tHat)
      (htHat_ge.trans (le_mul_of_one_le_left htHat.le hc_ge))
      (norm_smul_inv_eq_one hvHat_ne).le (by rwa [hrec_vHat])
    rw [blockLpNorm_smul hq0, Real.norm_of_nonneg (one_div_pos.mpr hvHat_1_pos).le] at hmax_c
    have hc_eq : 1 / blockLpNorm vHat 1 = 1 :=
      le_antisymm ((mul_le_iff_le_one_left hvHat_q_pos).mp hmax_c) hc_ge
    have hvHat1 : blockLpNorm vHat 1 = 1 := by rw [one_div, inv_eq_one] at hc_eq; exact hc_eq
    refine ⟨htHat, hvHat1, hPv, fun v t ht hv1 hPv_t ↦ ?_⟩
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv1
    have hz_le : blockLpNorm ((1 / t) • v) 1 ≤ a := hbound _ hPv_t
    rw [blockLpNorm_smul zero_lt_one, Real.norm_of_nonneg (one_div_pos.mpr ht).le, hv1,
      mul_one] at hz_le
    have ht_ge : t₀ ≤ t :=
      ht₀ ▸ (one_div_le_one_div_of_le (one_div_pos.mpr ht) hz_le).trans_eq (one_div_one_div t)
    exact one_div_le_one_div_of_le ((blockLpNorm_pos_iff hq0 v).mpr hv0)
      (hmax v t ht_ge hv1.le hPv_t)
  · rintro ⟨htHat, hvHat1, hPv, hmin⟩
    have hvHat0 : vHat ≠ 0 := by rintro rfl; simp at hvHat1
    have hvHat_q_pos : 0 < blockLpNorm vHat q := (blockLpNorm_pos_iff hq0 vHat).mpr hvHat0
    have hzHat_le : blockLpNorm ((1 / tHat) • vHat) 1 ≤ a := hbound _ hPv
    rw [blockLpNorm_smul zero_lt_one, Real.norm_of_nonneg (one_div_pos.mpr htHat).le, hvHat1,
      mul_one] at hzHat_le
    have htHat_ge : t₀ ≤ tHat := ht₀ ▸
      (one_div_le_one_div_of_le (one_div_pos.mpr htHat) hzHat_le).trans_eq (one_div_one_div tHat)
    refine ⟨htHat_ge, hvHat1.le, hPv, fun v t ht_ge hv_le hPv_t ↦ ?_⟩
    have ht : 0 < t := ht₀_pos.trans_le ht_ge
    by_cases hv0 : v = 0
    · subst hv0; rw [blockLpNorm_zero]; exact hvHat_q_pos.le
    · have hv1_pos : 0 < blockLpNorm v 1 := (blockLpNorm_pos_iff zero_lt_one v).mpr hv0
      have hc_ge : 1 ≤ 1 / blockLpNorm v 1 := (one_le_div hv1_pos).mpr hv_le
      have ht' : 0 < (1 / blockLpNorm v 1) * t := mul_pos (one_div_pos.mpr hv1_pos) ht
      have hrec_v : (1 / ((1 / blockLpNorm v 1) * t)) • ((1 / blockLpNorm v 1) • v) =
          (1 / t) • v := by rw [smul_smul]; congr 1; field_simp [hv1_pos.ne', ht.ne']
      have hmin_v := hmin ((1 / blockLpNorm v 1) • v) ((1 / blockLpNorm v 1) * t)
        ht' (norm_smul_inv_eq_one hv0) (by rwa [hrec_v])
      have hv'_q_pos : 0 < blockLpNorm ((1 / blockLpNorm v 1) • v) q :=
        (blockLpNorm_pos_iff hq0 _).mpr (smul_ne_zero (one_div_ne_zero hv1_pos.ne') hv0)
      have hv'_le := (one_div_le_one_div hvHat_q_pos hv'_q_pos).mp hmin_v
      rw [blockLpNorm_smul hq0, Real.norm_of_nonneg (one_div_pos.mpr hv1_pos).le] at hv'_le
      exact (le_mul_of_one_le_left (blockLpNorm_nonneg v q) hc_ge).trans hv'_le

end AbstractEquivalences

section L2CvmAndMaxQ

variable {m α : Type*} {ι : α → Type*}
  [Fintype m] [Fintype α] [∀ j, Fintype (ι j)] [DecidableEq α] [∀ j, DecidableEq (ι j)]

/-- Global minimizer predicate for the change-of-variable reformulation (``) of the
$\ell_2$-constrained $\ell_{2,1}/\ell_{2,q}$ problem: `0 < tHat`, `‖vHat‖_{2,1} = 1`,
`‖y - (1 / tHat) • A vHat‖₂ ≤ η`, and `1 / ‖vHat‖_{2,q} ≤ 1 / ‖v‖_{2,q}` for all feasible
`(v, t)`. -/
def IsL2CvmMin (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    (q : ℝ≥0∞) (η : ℝ) (vHat : EuclideanSpace ℝ (Σ j : α, ι j)) (tHat : ℝ) : Prop :=
  0 < tHat ∧ blockLpNorm vHat 1 = 1 ∧ ‖y - (1 / tHat) • Matrix.toEuclideanLin A vHat‖ ≤ η ∧
    ∀ (v : EuclideanSpace ℝ (Σ j : α, ι j)) (t : ℝ), 0 < t → blockLpNorm v 1 = 1 →
      ‖y - (1 / t) • Matrix.toEuclideanLin A v‖ ≤ η → 1 / blockLpNorm vHat q ≤ 1 / blockLpNorm v q

/-- Unfolding equivalence for `IsL2CvmMin`. -/
theorem isL2CvmMin_iff (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    (q : ℝ≥0∞) (η : ℝ) (vHat : EuclideanSpace ℝ (Σ j : α, ι j)) (tHat : ℝ) :
    IsL2CvmMin A y q η vHat tHat ↔
      0 < tHat ∧ blockLpNorm vHat 1 = 1 ∧ ‖y - (1 / tHat) • Matrix.toEuclideanLin A vHat‖ ≤ η ∧
        ∀ (v : EuclideanSpace ℝ (Σ j : α, ι j)) (t : ℝ), 0 < t → blockLpNorm v 1 = 1 →
          ‖y - (1 / t) • Matrix.toEuclideanLin A v‖ ≤ η →
            1 / blockLpNorm vHat q ≤ 1 / blockLpNorm v q :=
  Iff.rfl

/-- Global maximizer predicate for the relaxed maximization reformulation (``) of the
$\ell_2$-constrained $\ell_{2,1}/\ell_{2,q}$ problem: `t₀ ≤ tHat`, `‖vHat‖_{2,1} ≤ 1`,
`‖y - (1 / tHat) • A vHat‖₂ ≤ η`, and `‖v‖_{2,q} ≤ ‖vHat‖_{2,q}` for all feasible `(v, t)`. -/
def IsL2MaxQ (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    (q : ℝ≥0∞) (η t₀ : ℝ) (vHat : EuclideanSpace ℝ (Σ j : α, ι j)) (tHat : ℝ) : Prop :=
  t₀ ≤ tHat ∧ blockLpNorm vHat 1 ≤ 1 ∧ ‖y - (1 / tHat) • Matrix.toEuclideanLin A vHat‖ ≤ η ∧
    ∀ (v : EuclideanSpace ℝ (Σ j : α, ι j)) (t : ℝ), t₀ ≤ t → blockLpNorm v 1 ≤ 1 →
      ‖y - (1 / t) • Matrix.toEuclideanLin A v‖ ≤ η → blockLpNorm v q ≤ blockLpNorm vHat q

/-- Unfolding equivalence for `IsL2MaxQ`. -/
theorem isL2MaxQ_iff (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    (q : ℝ≥0∞) (η t₀ : ℝ) (vHat : EuclideanSpace ℝ (Σ j : α, ι j)) (tHat : ℝ) :
    IsL2MaxQ A y q η t₀ vHat tHat ↔
      t₀ ≤ tHat ∧ blockLpNorm vHat 1 ≤ 1 ∧ ‖y - (1 / tHat) • Matrix.toEuclideanLin A vHat‖ ≤ η ∧
        ∀ (v : EuclideanSpace ℝ (Σ j : α, ι j)) (t : ℝ), t₀ ≤ t → blockLpNorm v 1 ≤ 1 →
          ‖y - (1 / t) • Matrix.toEuclideanLin A v‖ ≤ η → blockLpNorm v q ≤ blockLpNorm vHat q :=
  Iff.rfl

private lemma isL2ConstrainedMin_eq_abstract (A : Matrix m (Σ j : α, ι j) ℝ)
    (y : EuclideanSpace ℝ m) (q : ℝ≥0∞) (η : ℝ) (xHat : EuclideanSpace ℝ (Σ j : α, ι j)) :
    IsL2ConstrainedMin A y q η xHat =
      IsConstrainedRatioMin (fun z ↦ ‖y - Matrix.toEuclideanLin A z‖ ≤ η) q xHat := rfl

private lemma isL2CvmMin_eq_abstract (A : Matrix m (Σ j : α, ι j) ℝ)
    (y : EuclideanSpace ℝ m) (q : ℝ≥0∞) (η : ℝ) (vHat : EuclideanSpace ℝ (Σ j : α, ι j))
    (tHat : ℝ) : IsL2CvmMin A y q η vHat tHat =
      IsCvmRatioMin (fun z ↦ ‖y - Matrix.toEuclideanLin A z‖ ≤ η) q vHat tHat := by
  simp only [IsL2CvmMin, IsCvmRatioMin, map_smul]

private lemma isL2MaxQ_eq_abstract (A : Matrix m (Σ j : α, ι j) ℝ)
    (y : EuclideanSpace ℝ m) (q : ℝ≥0∞) (η t₀ : ℝ) (vHat : EuclideanSpace ℝ (Σ j : α, ι j))
    (tHat : ℝ) : IsL2MaxQ A y q η t₀ vHat tHat =
      IsMaxQRatio (fun z ↦ ‖y - Matrix.toEuclideanLin A z‖ ≤ η) q t₀ vHat tHat := by
  simp only [IsL2MaxQ, IsMaxQRatio, map_smul]

/-- Global-minimizer equivalence from `IsL2ConstrainedMin` to `IsL2CvmMin` for `1 < q`. -/
theorem isL2ConstrainedMin_iff_isL2CvmMin (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    {q : ℝ≥0∞} (hq : 1 < q) (η : ℝ) (xHat : EuclideanSpace ℝ (Σ j : α, ι j)) :
    IsL2ConstrainedMin A y q η xHat ↔
      IsL2CvmMin A y q η ((1 / blockLpNorm xHat 1) • xHat) (1 / blockLpNorm xHat 1) := by
  rw [isL2ConstrainedMin_eq_abstract, isL2CvmMin_eq_abstract]
  exact isConstrainedRatioMin_iff_isCvmRatioMin _ hq xHat

/-- Global-minimizer equivalence from `IsL2CvmMin` to `IsL2ConstrainedMin` for `1 < q`. -/
theorem isL2CvmMin_iff_isL2ConstrainedMin (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    {q : ℝ≥0∞} (hq : 1 < q) (η : ℝ) (vHat : EuclideanSpace ℝ (Σ j : α, ι j)) (tHat : ℝ) :
    IsL2CvmMin A y q η vHat tHat ↔
      0 < tHat ∧ blockLpNorm vHat 1 = 1 ∧ IsL2ConstrainedMin A y q η ((1 / tHat) • vHat) := by
  rw [isL2CvmMin_eq_abstract, isL2ConstrainedMin_eq_abstract]
  exact isCvmRatioMin_iff_isConstrainedRatioMin _ hq vHat tHat

/-- Any global minimizer `(vHat, tHat)` of `IsL2CvmMin` yields a global minimizer
`(1 / tHat) • vHat` of `IsL2ConstrainedMin`. -/
theorem IsL2CvmMin.isL2ConstrainedMin {A : Matrix m (Σ j : α, ι j) ℝ}
    {y : EuclideanSpace ℝ m} {q : ℝ≥0∞} (hq : 1 < q) {η : ℝ}
    {vHat : EuclideanSpace ℝ (Σ j : α, ι j)} {tHat : ℝ} (h : IsL2CvmMin A y q η vHat tHat) :
    IsL2ConstrainedMin A y q η ((1 / tHat) • vHat) :=
  ((isL2CvmMin_iff_isL2ConstrainedMin A y hq η vHat tHat).mp h).2.2

/-- Global-optimality equivalence between `IsL2MaxQ` and `IsL2CvmMin` for `1 < q`. -/
theorem isL2MaxQ_iff_isL2CvmMin (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    {q : ℝ≥0∞} (hq : 1 < q) (η : ℝ) {a t₀ : ℝ} (ha : 0 < a) (ht₀ : t₀ = 1 / a)
    (hbound : ∀ z, ‖y - Matrix.toEuclideanLin A z‖ ≤ η → blockLpNorm z 1 ≤ a)
    (hex : ∃ z₀, z₀ ≠ 0 ∧ ‖y - Matrix.toEuclideanLin A z₀‖ ≤ η)
    (vHat : EuclideanSpace ℝ (Σ j : α, ι j)) (tHat : ℝ) :
    IsL2MaxQ A y q η t₀ vHat tHat ↔ IsL2CvmMin A y q η vHat tHat := by
  rw [isL2MaxQ_eq_abstract, isL2CvmMin_eq_abstract]
  exact isMaxQRatio_iff_isCvmRatioMin _ hq ha ht₀ hbound hex vHat tHat

/-- Global-optimality equivalence between `IsL2MaxQ` and `IsL2ConstrainedMin` for `1 < q`. -/
theorem isL2MaxQ_iff_isL2ConstrainedMin (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    {q : ℝ≥0∞} (hq : 1 < q) (η : ℝ) {a t₀ : ℝ} (ha : 0 < a) (ht₀ : t₀ = 1 / a)
    (hbound : ∀ z, ‖y - Matrix.toEuclideanLin A z‖ ≤ η → blockLpNorm z 1 ≤ a)
    (hex : ∃ z₀, z₀ ≠ 0 ∧ ‖y - Matrix.toEuclideanLin A z₀‖ ≤ η)
    (vHat : EuclideanSpace ℝ (Σ j : α, ι j)) (tHat : ℝ) :
    IsL2MaxQ A y q η t₀ vHat tHat ↔
      0 < tHat ∧ blockLpNorm vHat 1 = 1 ∧ IsL2ConstrainedMin A y q η ((1 / tHat) • vHat) :=
  (isL2MaxQ_iff_isL2CvmMin A y hq η ha ht₀ hbound hex vHat tHat).trans
    (isL2CvmMin_iff_isL2ConstrainedMin A y hq η vHat tHat)

/-- Global-optimality equivalence from `IsL2ConstrainedMin` to `IsL2MaxQ` for `1 < q`. -/
theorem isL2ConstrainedMin_iff_isL2MaxQ (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    {q : ℝ≥0∞} (hq : 1 < q) (η : ℝ) {a t₀ : ℝ} (ha : 0 < a) (ht₀ : t₀ = 1 / a)
    (hbound : ∀ z, ‖y - Matrix.toEuclideanLin A z‖ ≤ η → blockLpNorm z 1 ≤ a)
    (hex : ∃ z₀, z₀ ≠ 0 ∧ ‖y - Matrix.toEuclideanLin A z₀‖ ≤ η)
    (xHat : EuclideanSpace ℝ (Σ j : α, ι j)) :
    IsL2ConstrainedMin A y q η xHat ↔
      IsL2MaxQ A y q η t₀ ((1 / blockLpNorm xHat 1) • xHat) (1 / blockLpNorm xHat 1) :=
  (isL2ConstrainedMin_iff_isL2CvmMin A y hq η xHat).trans
    (isL2MaxQ_iff_isL2CvmMin A y hq η ha ht₀ hbound hex _ _).symm

/-- Any global maximizer `(vHat, tHat)` of `IsL2MaxQ` yields a global minimizer
`(1 / tHat) • vHat` of `IsL2ConstrainedMin`. -/
theorem IsL2MaxQ.isL2ConstrainedMin {A : Matrix m (Σ j : α, ι j) ℝ} {y : EuclideanSpace ℝ m}
    {q : ℝ≥0∞} (hq : 1 < q) {η a t₀ : ℝ} (ha : 0 < a) (ht₀ : t₀ = 1 / a)
    (hbound : ∀ z, ‖y - Matrix.toEuclideanLin A z‖ ≤ η → blockLpNorm z 1 ≤ a)
    (hex : ∃ z₀, z₀ ≠ 0 ∧ ‖y - Matrix.toEuclideanLin A z₀‖ ≤ η)
    {vHat : EuclideanSpace ℝ (Σ j : α, ι j)} {tHat : ℝ} (h : IsL2MaxQ A y q η t₀ vHat tHat) :
    IsL2ConstrainedMin A y q η ((1 / tHat) • vHat) :=
  ((isL2MaxQ_iff_isL2ConstrainedMin A y hq η ha ht₀ hbound hex vHat tHat).mp h).2.2

end L2CvmAndMaxQ

section L2TopCvmAndMaxQ

variable {m α : Type*} {ι : α → Type*}
  [Fintype m] [Fintype α] [∀ j, Fintype (ι j)]
  [DecidableEq m] [DecidableEq α] [∀ j, DecidableEq (ι j)]

/-- Global minimizer predicate for the change-of-variable reformulation (``) of the
$\ell_{2,\infty}$-constrained $\ell_{2,1}/\ell_{2,q}$ problem. -/
def IsL2TopCvmMin (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    (q : ℝ≥0∞) (μ : ℝ) (vHat : EuclideanSpace ℝ (Σ j : α, ι j)) (tHat : ℝ) : Prop :=
  0 < tHat ∧ blockLpNorm vHat 1 = 1 ∧
    blockLpNorm
      (Matrix.toEuclideanLin A.transpose (y - (1 / tHat) • Matrix.toEuclideanLin A vHat)) ⊤ ≤ μ ∧
    ∀ (v : EuclideanSpace ℝ (Σ j : α, ι j)) (t : ℝ), 0 < t → blockLpNorm v 1 = 1 →
      blockLpNorm
        (Matrix.toEuclideanLin A.transpose (y - (1 / t) • Matrix.toEuclideanLin A v)) ⊤ ≤ μ →
        1 / blockLpNorm vHat q ≤ 1 / blockLpNorm v q

/-- Unfolding equivalence for `IsL2TopCvmMin`. -/
theorem isL2TopCvmMin_iff (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    (q : ℝ≥0∞) (μ : ℝ) (vHat : EuclideanSpace ℝ (Σ j : α, ι j)) (tHat : ℝ) :
    IsL2TopCvmMin A y q μ vHat tHat ↔ 0 < tHat ∧ blockLpNorm vHat 1 = 1 ∧
      blockLpNorm (Matrix.toEuclideanLin A.transpose
        (y - (1 / tHat) • Matrix.toEuclideanLin A vHat)) ⊤ ≤ μ ∧
      ∀ (v : EuclideanSpace ℝ (Σ j : α, ι j)) (t : ℝ), 0 < t → blockLpNorm v 1 = 1 →
        blockLpNorm (Matrix.toEuclideanLin A.transpose
          (y - (1 / t) • Matrix.toEuclideanLin A v)) ⊤ ≤ μ →
          1 / blockLpNorm vHat q ≤ 1 / blockLpNorm v q := Iff.rfl

/-- Global maximizer predicate for the relaxed maximization reformulation (``) of
the $\ell_{2,\infty}$-constrained $\ell_{2,1}/\ell_{2,q}$ problem. -/
def IsL2TopMaxQ (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    (q : ℝ≥0∞) (μ t₀ : ℝ) (vHat : EuclideanSpace ℝ (Σ j : α, ι j)) (tHat : ℝ) : Prop :=
  t₀ ≤ tHat ∧ blockLpNorm vHat 1 ≤ 1 ∧
    blockLpNorm (Matrix.toEuclideanLin A.transpose
      (y - (1 / tHat) • Matrix.toEuclideanLin A vHat)) ⊤ ≤ μ ∧
    ∀ (v : EuclideanSpace ℝ (Σ j : α, ι j)) (t : ℝ), t₀ ≤ t → blockLpNorm v 1 ≤ 1 →
      blockLpNorm (Matrix.toEuclideanLin A.transpose
        (y - (1 / t) • Matrix.toEuclideanLin A v)) ⊤ ≤ μ → blockLpNorm v q ≤ blockLpNorm vHat q

/-- Unfolding equivalence for `IsL2TopMaxQ`. -/
theorem isL2TopMaxQ_iff (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    (q : ℝ≥0∞) (μ t₀ : ℝ) (vHat : EuclideanSpace ℝ (Σ j : α, ι j)) (tHat : ℝ) :
    IsL2TopMaxQ A y q μ t₀ vHat tHat ↔ t₀ ≤ tHat ∧ blockLpNorm vHat 1 ≤ 1 ∧
      blockLpNorm (Matrix.toEuclideanLin A.transpose
        (y - (1 / tHat) • Matrix.toEuclideanLin A vHat)) ⊤ ≤ μ ∧
      ∀ (v : EuclideanSpace ℝ (Σ j : α, ι j)) (t : ℝ), t₀ ≤ t → blockLpNorm v 1 ≤ 1 →
        blockLpNorm (Matrix.toEuclideanLin A.transpose
          (y - (1 / t) • Matrix.toEuclideanLin A v)) ⊤ ≤ μ →
          blockLpNorm v q ≤ blockLpNorm vHat q := Iff.rfl

private lemma isL2TopConstrainedMin_eq_abstract (A : Matrix m (Σ j : α, ι j) ℝ)
    (y : EuclideanSpace ℝ m) (q : ℝ≥0∞) (μ : ℝ) (xHat : EuclideanSpace ℝ (Σ j : α, ι j)) :
    IsL2TopConstrainedMin A y q μ xHat = IsConstrainedRatioMin (fun z ↦
      blockLpNorm (Matrix.toEuclideanLin A.transpose (y - Matrix.toEuclideanLin A z)) ⊤ ≤ μ)
      q xHat := rfl

private lemma isL2TopCvmMin_eq_abstract (A : Matrix m (Σ j : α, ι j) ℝ)
    (y : EuclideanSpace ℝ m) (q : ℝ≥0∞) (μ : ℝ)
    (vHat : EuclideanSpace ℝ (Σ j : α, ι j)) (tHat : ℝ) :
    IsL2TopCvmMin A y q μ vHat tHat = IsCvmRatioMin (fun z ↦
      blockLpNorm (Matrix.toEuclideanLin A.transpose (y - Matrix.toEuclideanLin A z)) ⊤ ≤ μ)
      q vHat tHat := by
  simp only [IsL2TopCvmMin, IsCvmRatioMin, map_smul]

private lemma isL2TopMaxQ_eq_abstract (A : Matrix m (Σ j : α, ι j) ℝ)
    (y : EuclideanSpace ℝ m) (q : ℝ≥0∞) (μ t₀ : ℝ)
    (vHat : EuclideanSpace ℝ (Σ j : α, ι j)) (tHat : ℝ) :
    IsL2TopMaxQ A y q μ t₀ vHat tHat = IsMaxQRatio (fun z ↦
      blockLpNorm (Matrix.toEuclideanLin A.transpose (y - Matrix.toEuclideanLin A z)) ⊤ ≤ μ)
      q t₀ vHat tHat := by
  simp only [IsL2TopMaxQ, IsMaxQRatio, map_smul]

/-- Global-minimizer equivalence from `IsL2TopConstrainedMin` to `IsL2TopCvmMin` for `1 < q`. -/
theorem isL2TopConstrainedMin_iff_isL2TopCvmMin (A : Matrix m (Σ j : α, ι j) ℝ)
    (y : EuclideanSpace ℝ m) {q : ℝ≥0∞} (hq : 1 < q) (μ : ℝ)
    (xHat : EuclideanSpace ℝ (Σ j : α, ι j)) :
    IsL2TopConstrainedMin A y q μ xHat ↔
      IsL2TopCvmMin A y q μ ((1 / blockLpNorm xHat 1) • xHat) (1 / blockLpNorm xHat 1) := by
  rw [isL2TopConstrainedMin_eq_abstract, isL2TopCvmMin_eq_abstract]
  exact isConstrainedRatioMin_iff_isCvmRatioMin _ hq xHat

/-- Global-minimizer equivalence from `IsL2TopCvmMin` to `IsL2TopConstrainedMin` for `1 < q`. -/
theorem isL2TopCvmMin_iff_isL2TopConstrainedMin (A : Matrix m (Σ j : α, ι j) ℝ)
    (y : EuclideanSpace ℝ m) {q : ℝ≥0∞} (hq : 1 < q) (μ : ℝ)
    (vHat : EuclideanSpace ℝ (Σ j : α, ι j)) (tHat : ℝ) :
    IsL2TopCvmMin A y q μ vHat tHat ↔
      0 < tHat ∧ blockLpNorm vHat 1 = 1 ∧ IsL2TopConstrainedMin A y q μ ((1 / tHat) • vHat) := by
  rw [isL2TopCvmMin_eq_abstract, isL2TopConstrainedMin_eq_abstract]
  exact isCvmRatioMin_iff_isConstrainedRatioMin _ hq vHat tHat

/-- Any global minimizer `(vHat, tHat)` of `IsL2TopCvmMin` yields a global minimizer
`(1 / tHat) • vHat` of `IsL2TopConstrainedMin`. -/
theorem IsL2TopCvmMin.isL2TopConstrainedMin {A : Matrix m (Σ j : α, ι j) ℝ}
    {y : EuclideanSpace ℝ m} {q : ℝ≥0∞} (hq : 1 < q) {μ : ℝ}
    {vHat : EuclideanSpace ℝ (Σ j : α, ι j)} {tHat : ℝ} (h : IsL2TopCvmMin A y q μ vHat tHat) :
    IsL2TopConstrainedMin A y q μ ((1 / tHat) • vHat) :=
  ((isL2TopCvmMin_iff_isL2TopConstrainedMin A y hq μ vHat tHat).mp h).2.2

/-- Global-optimality equivalence between `IsL2TopMaxQ` and `IsL2TopCvmMin` for `1 < q`. -/
theorem isL2TopMaxQ_iff_isL2TopCvmMin (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    {q : ℝ≥0∞} (hq : 1 < q) (μ : ℝ) {a t₀ : ℝ} (ha : 0 < a) (ht₀ : t₀ = 1 / a)
    (hbound : ∀ z, blockLpNorm (Matrix.toEuclideanLin A.transpose
      (y - Matrix.toEuclideanLin A z)) ⊤ ≤ μ → blockLpNorm z 1 ≤ a)
    (hex : ∃ z₀, z₀ ≠ 0 ∧ blockLpNorm (Matrix.toEuclideanLin A.transpose
      (y - Matrix.toEuclideanLin A z₀)) ⊤ ≤ μ)
    (vHat : EuclideanSpace ℝ (Σ j : α, ι j)) (tHat : ℝ) :
    IsL2TopMaxQ A y q μ t₀ vHat tHat ↔ IsL2TopCvmMin A y q μ vHat tHat := by
  rw [isL2TopMaxQ_eq_abstract, isL2TopCvmMin_eq_abstract]
  exact isMaxQRatio_iff_isCvmRatioMin _ hq ha ht₀ hbound hex vHat tHat

/-- Global-optimality equivalence between `IsL2TopMaxQ` and `IsL2TopConstrainedMin` for `1 < q`. -/
theorem isL2TopMaxQ_iff_isL2TopConstrainedMin (A : Matrix m (Σ j : α, ι j) ℝ)
    (y : EuclideanSpace ℝ m) {q : ℝ≥0∞} (hq : 1 < q) (μ : ℝ) {a t₀ : ℝ}
    (ha : 0 < a) (ht₀ : t₀ = 1 / a)
    (hbound : ∀ z, blockLpNorm (Matrix.toEuclideanLin A.transpose
      (y - Matrix.toEuclideanLin A z)) ⊤ ≤ μ → blockLpNorm z 1 ≤ a)
    (hex : ∃ z₀, z₀ ≠ 0 ∧ blockLpNorm (Matrix.toEuclideanLin A.transpose
      (y - Matrix.toEuclideanLin A z₀)) ⊤ ≤ μ)
    (vHat : EuclideanSpace ℝ (Σ j : α, ι j)) (tHat : ℝ) :
    IsL2TopMaxQ A y q μ t₀ vHat tHat ↔
      0 < tHat ∧ blockLpNorm vHat 1 = 1 ∧ IsL2TopConstrainedMin A y q μ ((1 / tHat) • vHat) :=
  (isL2TopMaxQ_iff_isL2TopCvmMin A y hq μ ha ht₀ hbound hex vHat tHat).trans
    (isL2TopCvmMin_iff_isL2TopConstrainedMin A y hq μ vHat tHat)

/-- Global-optimality equivalence from `IsL2TopConstrainedMin` to `IsL2TopMaxQ` for `1 < q`. -/
theorem isL2TopConstrainedMin_iff_isL2TopMaxQ (A : Matrix m (Σ j : α, ι j) ℝ)
    (y : EuclideanSpace ℝ m) {q : ℝ≥0∞} (hq : 1 < q) (μ : ℝ) {a t₀ : ℝ}
    (ha : 0 < a) (ht₀ : t₀ = 1 / a)
    (hbound : ∀ z, blockLpNorm (Matrix.toEuclideanLin A.transpose
      (y - Matrix.toEuclideanLin A z)) ⊤ ≤ μ → blockLpNorm z 1 ≤ a)
    (hex : ∃ z₀, z₀ ≠ 0 ∧ blockLpNorm (Matrix.toEuclideanLin A.transpose
      (y - Matrix.toEuclideanLin A z₀)) ⊤ ≤ μ)
    (xHat : EuclideanSpace ℝ (Σ j : α, ι j)) :
    IsL2TopConstrainedMin A y q μ xHat ↔
      IsL2TopMaxQ A y q μ t₀ ((1 / blockLpNorm xHat 1) • xHat) (1 / blockLpNorm xHat 1) :=
  (isL2TopConstrainedMin_iff_isL2TopCvmMin A y hq μ xHat).trans
    (isL2TopMaxQ_iff_isL2TopCvmMin A y hq μ ha ht₀ hbound hex _ _).symm

/-- Any global maximizer `(vHat, tHat)` of `IsL2TopMaxQ` yields a global minimizer
`(1 / tHat) • vHat` of `IsL2TopConstrainedMin`. -/
theorem IsL2TopMaxQ.isL2TopConstrainedMin {A : Matrix m (Σ j : α, ι j) ℝ} {y : EuclideanSpace ℝ m}
    {q : ℝ≥0∞} (hq : 1 < q) {μ a t₀ : ℝ} (ha : 0 < a) (ht₀ : t₀ = 1 / a)
    (hbound : ∀ z, blockLpNorm (Matrix.toEuclideanLin A.transpose
      (y - Matrix.toEuclideanLin A z)) ⊤ ≤ μ → blockLpNorm z 1 ≤ a)
    (hex : ∃ z₀, z₀ ≠ 0 ∧ blockLpNorm (Matrix.toEuclideanLin A.transpose
      (y - Matrix.toEuclideanLin A z₀)) ⊤ ≤ μ)
    {vHat : EuclideanSpace ℝ (Σ j : α, ι j)} {tHat : ℝ} (h : IsL2TopMaxQ A y q μ t₀ vHat tHat) :
    IsL2TopConstrainedMin A y q μ ((1 / tHat) • vHat) :=
  ((isL2TopMaxQ_iff_isL2TopConstrainedMin A y hq μ ha ht₀ hbound hex vHat tHat).mp h).2.2

end L2TopCvmAndMaxQ

end ChangeOfVariable

/-! ### Convex-Concave Procedure (CCP) Linearizations and Monotone Ascent -/

section ConvexConcaveProcedure

section Surrogates

variable {α : Type*} {ι : α → Type*} [Fintype α] [∀ j, Fintype (ι j)]

/-- First-order Taylor surrogate of `‖v‖_{2,q}` around `vK` for finite `q > 1`:
`‖vK‖_{2,q} + inner ℝ (blockLpNormGrad vK q) (v - vK)`. -/
noncomputable def ccpSurrogate (vK : EuclideanSpace ℝ (Σ j : α, ι j)) (q : ℝ)
    (v : EuclideanSpace ℝ (Σ j : α, ι j)) : ℝ :=
  blockLpNorm vK (ENNReal.ofReal q) + inner ℝ (blockLpNormGrad vK q) (v - vK)

/-- Definitional equation for `ccpSurrogate`. -/
theorem ccpSurrogate_def (vK : EuclideanSpace ℝ (Σ j : α, ι j)) (q : ℝ)
    (v : EuclideanSpace ℝ (Σ j : α, ι j)) :
    ccpSurrogate vK q v =
      blockLpNorm vK (ENNReal.ofReal q) + inner ℝ (blockLpNormGrad vK q) (v - vK) := rfl

@[simp, grind =]
theorem ccpSurrogate_self (vK : EuclideanSpace ℝ (Σ j : α, ι j)) (q : ℝ) :
    ccpSurrogate vK q vK = blockLpNorm vK (ENNReal.ofReal q) := by simp [ccpSurrogate_def]

/-- Convex minorization property: `ccpSurrogate vK q v ≤ ‖v‖_{2,q}` for `1 < q` and `vK ≠ 0`. -/
theorem ccpSurrogate_le_blockLpNorm {q : ℝ} (hq : 1 < q)
    {vK : EuclideanSpace ℝ (Σ j : α, ι j)} (hvK : vK ≠ 0)
    (v : EuclideanSpace ℝ (Σ j : α, ι j)) :
    ccpSurrogate vK q v ≤ blockLpNorm v (ENNReal.ofReal q) :=
  blockLpNorm_ge_add_inner_blockLpNormGrad hq hvK v

/-- Subgradient surrogate of `‖v‖_{2,∞}` around `vK` using block `j₀`:
`‖vK‖_{2,∞} + inner ℝ (blockTopSubgrad vK j₀) (v - vK)`. -/
noncomputable def ccpTopSurrogate [DecidableEq α] (vK : EuclideanSpace ℝ (Σ j : α, ι j))
    (j₀ : α) (v : EuclideanSpace ℝ (Σ j : α, ι j)) : ℝ :=
  blockLpNorm vK ⊤ + inner ℝ (blockTopSubgrad vK j₀) (v - vK)

/-- Definitional equation for `ccpTopSurrogate`. -/
theorem ccpTopSurrogate_def [DecidableEq α] (vK : EuclideanSpace ℝ (Σ j : α, ι j))
    (j₀ : α) (v : EuclideanSpace ℝ (Σ j : α, ι j)) :
    ccpTopSurrogate vK j₀ v =
      blockLpNorm vK ⊤ + inner ℝ (blockTopSubgrad vK j₀) (v - vK) := rfl

@[simp, grind =]
theorem ccpTopSurrogate_self [DecidableEq α] (vK : EuclideanSpace ℝ (Σ j : α, ι j)) (j₀ : α) :
    ccpTopSurrogate vK j₀ vK = blockLpNorm vK ⊤ := by simp [ccpTopSurrogate_def]

/-- Subgradient minorization property at `q = ∞`: if `vK ≠ 0` and
`‖blockSlice vK j₀‖ = ‖vK‖_{2,∞}`, then `ccpTopSurrogate vK j₀ v ≤ ‖v‖_{2,∞}`. -/
theorem ccpTopSurrogate_le_blockLpNorm_top [DecidableEq α]
    {vK : EuclideanSpace ℝ (Σ j : α, ι j)} (hvK : vK ≠ 0) {j₀ : α}
    (hj₀ : ‖blockSlice vK j₀‖ = blockLpNorm vK ⊤) (v : EuclideanSpace ℝ (Σ j : α, ι j)) :
    ccpTopSurrogate vK j₀ v ≤ blockLpNorm v ⊤ :=
  blockLpNorm_top_ge_add_inner_blockTopSubgrad hvK hj₀ v

/-- Existence of an attaining block index `j₀` where `‖blockSlice x j₀‖ = ‖x‖_{2,∞}` whenever
`α` is nonempty. -/
theorem exists_norm_blockSlice_eq_blockLpNorm_top [Nonempty α]
    (x : EuclideanSpace ℝ (Σ j : α, ι j)) :
    ∃ j₀ : α, ‖blockSlice x j₀‖ = blockLpNorm x ⊤ := by
  obtain ⟨j₀, _, hj₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : α ↦ ‖blockSlice x j‖)
  exact ⟨j₀, hj₀.symm.trans (blockLpNorm_top_eq_sup' x).symm⟩

end Surrogates

section SubproblemsAndAscent

variable {m α : Type*} {ι : α → Type*}
  [Fintype m] [Fintype α] [∀ j, Fintype (ι j)] [DecidableEq α] [∀ j, DecidableEq (ι j)]

/-- CCP linearized subproblem solution predicate for the $\ell_2$-constrained model with finite
`q > 1`. -/
def IsCcpL2Step (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m) (q η t₀ : ℝ)
    (vK vNext : EuclideanSpace ℝ (Σ j : α, ι j)) (tNext : ℝ) : Prop :=
  t₀ ≤ tNext ∧ blockLpNorm vNext 1 ≤ 1 ∧ ‖y - (1 / tNext) • Matrix.toEuclideanLin A vNext‖ ≤ η ∧
    ∀ (v : EuclideanSpace ℝ (Σ j : α, ι j)) (t : ℝ), t₀ ≤ t → blockLpNorm v 1 ≤ 1 →
      ‖y - (1 / t) • Matrix.toEuclideanLin A v‖ ≤ η → ccpSurrogate vK q v ≤ ccpSurrogate vK q vNext

/-- Unfolding equivalence for `IsCcpL2Step`. -/
theorem isCcpL2Step_iff (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m) (q η t₀ : ℝ)
    (vK vNext : EuclideanSpace ℝ (Σ j : α, ι j)) (tNext : ℝ) :
    IsCcpL2Step A y q η t₀ vK vNext tNext ↔ t₀ ≤ tNext ∧ blockLpNorm vNext 1 ≤ 1 ∧
      ‖y - (1 / tNext) • Matrix.toEuclideanLin A vNext‖ ≤ η ∧
      ∀ (v : EuclideanSpace ℝ (Σ j : α, ι j)) (t : ℝ), t₀ ≤ t → blockLpNorm v 1 ≤ 1 →
        ‖y - (1 / t) • Matrix.toEuclideanLin A v‖ ≤ η →
          ccpSurrogate vK q v ≤ ccpSurrogate vK q vNext := Iff.rfl

/-- Monotone objective ascent for one CCP step on the $\ell_2$-constrained model with finite
`q > 1`. -/
theorem blockLpNorm_le_of_isCcpL2Step (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    {q : ℝ} (hq : 1 < q) (η t₀ : ℝ) {vK vNext : EuclideanSpace ℝ (Σ j : α, ι j)} {tK tNext : ℝ}
    (hvK : vK ≠ 0) (htK : t₀ ≤ tK) (hvK_norm : blockLpNorm vK 1 ≤ 1)
    (hfeas : ‖y - (1 / tK) • Matrix.toEuclideanLin A vK‖ ≤ η)
    (hstep : IsCcpL2Step A y q η t₀ vK vNext tNext) :
    blockLpNorm vK (ENNReal.ofReal q) ≤ blockLpNorm vNext (ENNReal.ofReal q) :=
  (ccpSurrogate_self vK q).symm.trans_le
    ((hstep.2.2.2 vK tK htK hvK_norm hfeas).trans (ccpSurrogate_le_blockLpNorm hq hvK vNext))

/-- CCP linearized subproblem solution predicate for the $\ell_2$-constrained model at `q = ∞`
using attaining block `j₀`. -/
def IsCcpTopL2Step (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m) (j₀ : α) (η t₀ : ℝ)
    (vK vNext : EuclideanSpace ℝ (Σ j : α, ι j)) (tNext : ℝ) : Prop :=
  t₀ ≤ tNext ∧ blockLpNorm vNext 1 ≤ 1 ∧ ‖y - (1 / tNext) • Matrix.toEuclideanLin A vNext‖ ≤ η ∧
    ∀ (v : EuclideanSpace ℝ (Σ j : α, ι j)) (t : ℝ), t₀ ≤ t → blockLpNorm v 1 ≤ 1 →
      ‖y - (1 / t) • Matrix.toEuclideanLin A v‖ ≤ η →
        ccpTopSurrogate vK j₀ v ≤ ccpTopSurrogate vK j₀ vNext

/-- Unfolding equivalence for `IsCcpTopL2Step`. -/
theorem isCcpTopL2Step_iff (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    (j₀ : α) (η t₀ : ℝ) (vK vNext : EuclideanSpace ℝ (Σ j : α, ι j)) (tNext : ℝ) :
    IsCcpTopL2Step A y j₀ η t₀ vK vNext tNext ↔ t₀ ≤ tNext ∧ blockLpNorm vNext 1 ≤ 1 ∧
      ‖y - (1 / tNext) • Matrix.toEuclideanLin A vNext‖ ≤ η ∧
      ∀ (v : EuclideanSpace ℝ (Σ j : α, ι j)) (t : ℝ), t₀ ≤ t → blockLpNorm v 1 ≤ 1 →
        ‖y - (1 / t) • Matrix.toEuclideanLin A v‖ ≤ η →
          ccpTopSurrogate vK j₀ v ≤ ccpTopSurrogate vK j₀ vNext := Iff.rfl

/-- Monotone objective ascent for one CCP step on the $\ell_2$-constrained model at `q = ∞`. -/
theorem blockLpNorm_top_le_of_isCcpTopL2Step (A : Matrix m (Σ j : α, ι j) ℝ)
    (y : EuclideanSpace ℝ m) {j₀ : α} (η t₀ : ℝ)
    {vK vNext : EuclideanSpace ℝ (Σ j : α, ι j)} {tK tNext : ℝ}
    (hvK : vK ≠ 0) (hj₀ : ‖blockSlice vK j₀‖ = blockLpNorm vK ⊤) (htK : t₀ ≤ tK)
    (hvK_norm : blockLpNorm vK 1 ≤ 1) (hfeas : ‖y - (1 / tK) • Matrix.toEuclideanLin A vK‖ ≤ η)
    (hstep : IsCcpTopL2Step A y j₀ η t₀ vK vNext tNext) :
    blockLpNorm vK ⊤ ≤ blockLpNorm vNext ⊤ :=
  (ccpTopSurrogate_self vK j₀).symm.trans_le
    ((hstep.2.2.2 vK tK htK hvK_norm hfeas).trans
      (ccpTopSurrogate_le_blockLpNorm_top hvK hj₀ vNext))

variable [DecidableEq m]

/-- CCP linearized subproblem solution predicate for the $\ell_{2,\infty}$-constrained model with
finite `q > 1`. -/
def IsCcpL2TopStep (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m) (q μ t₀ : ℝ)
    (vK vNext : EuclideanSpace ℝ (Σ j : α, ι j)) (tNext : ℝ) : Prop :=
  t₀ ≤ tNext ∧ blockLpNorm vNext 1 ≤ 1 ∧
    blockLpNorm (Matrix.toEuclideanLin A.transpose
      (y - (1 / tNext) • Matrix.toEuclideanLin A vNext)) ⊤ ≤ μ ∧
    ∀ (v : EuclideanSpace ℝ (Σ j : α, ι j)) (t : ℝ), t₀ ≤ t → blockLpNorm v 1 ≤ 1 →
      blockLpNorm (Matrix.toEuclideanLin A.transpose (y - (1 / t) • Matrix.toEuclideanLin A v)) ⊤ ≤
        μ → ccpSurrogate vK q v ≤ ccpSurrogate vK q vNext

/-- Unfolding equivalence for `IsCcpL2TopStep`. -/
theorem isCcpL2TopStep_iff (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m) (q μ t₀ : ℝ)
    (vK vNext : EuclideanSpace ℝ (Σ j : α, ι j)) (tNext : ℝ) :
    IsCcpL2TopStep A y q μ t₀ vK vNext tNext ↔ t₀ ≤ tNext ∧ blockLpNorm vNext 1 ≤ 1 ∧
      blockLpNorm (Matrix.toEuclideanLin A.transpose
        (y - (1 / tNext) • Matrix.toEuclideanLin A vNext)) ⊤ ≤ μ ∧
      ∀ (v : EuclideanSpace ℝ (Σ j : α, ι j)) (t : ℝ), t₀ ≤ t → blockLpNorm v 1 ≤ 1 →
        blockLpNorm (Matrix.toEuclideanLin A.transpose
          (y - (1 / t) • Matrix.toEuclideanLin A v)) ⊤ ≤ μ →
          ccpSurrogate vK q v ≤ ccpSurrogate vK q vNext := Iff.rfl

/-- Monotone objective ascent for one CCP step on the $\ell_{2,\infty}$-constrained model with
finite `q > 1`. -/
theorem blockLpNorm_le_of_isCcpL2TopStep (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    {q : ℝ} (hq : 1 < q) (μ t₀ : ℝ) {vK vNext : EuclideanSpace ℝ (Σ j : α, ι j)} {tK tNext : ℝ}
    (hvK : vK ≠ 0) (htK : t₀ ≤ tK) (hvK_norm : blockLpNorm vK 1 ≤ 1)
    (hfeas : blockLpNorm
      (Matrix.toEuclideanLin A.transpose (y - (1 / tK) • Matrix.toEuclideanLin A vK)) ⊤ ≤ μ)
    (hstep : IsCcpL2TopStep A y q μ t₀ vK vNext tNext) :
    blockLpNorm vK (ENNReal.ofReal q) ≤ blockLpNorm vNext (ENNReal.ofReal q) :=
  (ccpSurrogate_self vK q).symm.trans_le
    ((hstep.2.2.2 vK tK htK hvK_norm hfeas).trans (ccpSurrogate_le_blockLpNorm hq hvK vNext))

/-- CCP linearized subproblem solution predicate for the $\ell_{2,\infty}$-constrained model at
`q = ∞` using attaining block `j₀`. -/
def IsCcpTopL2TopStep (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    (j₀ : α) (μ t₀ : ℝ) (vK vNext : EuclideanSpace ℝ (Σ j : α, ι j)) (tNext : ℝ) : Prop :=
  t₀ ≤ tNext ∧ blockLpNorm vNext 1 ≤ 1 ∧
    blockLpNorm (Matrix.toEuclideanLin A.transpose
      (y - (1 / tNext) • Matrix.toEuclideanLin A vNext)) ⊤ ≤ μ ∧
    ∀ (v : EuclideanSpace ℝ (Σ j : α, ι j)) (t : ℝ), t₀ ≤ t → blockLpNorm v 1 ≤ 1 →
      blockLpNorm (Matrix.toEuclideanLin A.transpose (y - (1 / t) • Matrix.toEuclideanLin A v)) ⊤ ≤
        μ → ccpTopSurrogate vK j₀ v ≤ ccpTopSurrogate vK j₀ vNext

/-- Unfolding equivalence for `IsCcpTopL2TopStep`. -/
theorem isCcpTopL2TopStep_iff (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    (j₀ : α) (μ t₀ : ℝ) (vK vNext : EuclideanSpace ℝ (Σ j : α, ι j)) (tNext : ℝ) :
    IsCcpTopL2TopStep A y j₀ μ t₀ vK vNext tNext ↔ t₀ ≤ tNext ∧ blockLpNorm vNext 1 ≤ 1 ∧
      blockLpNorm (Matrix.toEuclideanLin A.transpose
        (y - (1 / tNext) • Matrix.toEuclideanLin A vNext)) ⊤ ≤ μ ∧
      ∀ (v : EuclideanSpace ℝ (Σ j : α, ι j)) (t : ℝ), t₀ ≤ t → blockLpNorm v 1 ≤ 1 →
        blockLpNorm (Matrix.toEuclideanLin A.transpose
          (y - (1 / t) • Matrix.toEuclideanLin A v)) ⊤ ≤ μ →
          ccpTopSurrogate vK j₀ v ≤ ccpTopSurrogate vK j₀ vNext := Iff.rfl

/-- Monotone objective ascent for one CCP step on the $\ell_{2,\infty}$-constrained model at
`q = ∞`. -/
theorem blockLpNorm_top_le_of_isCcpTopL2TopStep (A : Matrix m (Σ j : α, ι j) ℝ)
    (y : EuclideanSpace ℝ m) {j₀ : α} (μ t₀ : ℝ)
    {vK vNext : EuclideanSpace ℝ (Σ j : α, ι j)} {tK tNext : ℝ}
    (hvK : vK ≠ 0) (hj₀ : ‖blockSlice vK j₀‖ = blockLpNorm vK ⊤) (htK : t₀ ≤ tK)
    (hvK_norm : blockLpNorm vK 1 ≤ 1)
    (hfeas : blockLpNorm
      (Matrix.toEuclideanLin A.transpose (y - (1 / tK) • Matrix.toEuclideanLin A vK)) ⊤ ≤ μ)
    (hstep : IsCcpTopL2TopStep A y j₀ μ t₀ vK vNext tNext) :
    blockLpNorm vK ⊤ ≤ blockLpNorm vNext ⊤ :=
  (ccpTopSurrogate_self vK j₀).symm.trans_le
    ((hstep.2.2.2 vK tK htK hvK_norm hfeas).trans
      (ccpTopSurrogate_le_blockLpNorm_top hvK hj₀ vNext))

end SubproblemsAndAscent

end ConvexConcaveProcedure

/-! ### Concrete Five-Block Toy Example -/

section ToyExample

/-- Block dimensions `(1, 1, 1, 2, 1)` for the five-block noiseless recovery toy example. -/
@[reducible] def toyBlockDim : Fin 5 → ℕ
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1

/-- Measurement matrix `A ∈ ℝ^{5 × 6}` partitioned according to `toyBlockDim`. -/
def toyMatrix : Matrix (Fin 5) (Σ j : Fin 5, Fin (toyBlockDim j)) ℝ :=
  Matrix.of fun i p ↦
    if (i.1, p.1.1) = (0, 0) ∨ (i.1, p.1.1) = (1, 0) ∨ (i.1, p.1.1) = (2, 1) ∨
        (i.1, p.1.1) = (2, 2) ∨ (i.1, p.1.1, p.2.1) = (2, 3, 0) ∨
        (i.1, p.1.1, p.2.1) = (3, 3, 1) ∨ (i.1, p.1.1) = (4, 0) ∨ (i.1, p.1.1) = (4, 1) then 1
    else if (i.1, p.1.1) = (0, 1) ∨ (i.1, p.1.1) = (1, 2) ∨ (i.1, p.1.1) = (4, 4) then -1
    else if (i.1, p.1.1) = (3, 0) ∨ (i.1, p.1.1) = (3, 1) then 2
    else 0

/-- Measurement vector `y = (0, 0, 20, 40, 18)^T` for the five-block toy example. -/
def toyMeas : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 0, 20, 40, 18]

/-- One-parameter family `z(t) = (t, t, t, 20 - 2t, 40 - 4t, 2(t - 9))^T` of solutions to
`toyMatrix * z = toyMeas`. -/
def toyParam (t : ℝ) : EuclideanSpace ℝ (Σ j : Fin 5, Fin (toyBlockDim j)) :=
  WithLp.toLp 2 fun p ↦
    if p.1.1 ≤ 2 then t
    else if p.1.1 = 3 then if p.2.1 = 0 then 20 - 2 * t else 40 - 4 * t
    else 2 * (t - 9)

private lemma fin5_forall_iff (P : Fin 5 → Prop) :
    (∀ j : Fin 5, P j) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩, fun ⟨h0, h1, h2, h3, h4⟩ j ↦ by fin_cases j <;> assumption⟩

private lemma toEuclideanLin_toyMatrix_eq
    (z : EuclideanSpace ℝ (Σ j : Fin 5, Fin (toyBlockDim j))) :
    ((Matrix.toEuclideanLin toyMatrix z).ofLp 0 = z.ofLp ⟨0, 0⟩ - z.ofLp ⟨1, 0⟩) ∧
    ((Matrix.toEuclideanLin toyMatrix z).ofLp 1 = z.ofLp ⟨0, 0⟩ - z.ofLp ⟨2, 0⟩) ∧
    ((Matrix.toEuclideanLin toyMatrix z).ofLp 2 =
      z.ofLp ⟨1, 0⟩ + z.ofLp ⟨2, 0⟩ + z.ofLp ⟨3, 0⟩) ∧
    ((Matrix.toEuclideanLin toyMatrix z).ofLp 3 =
      2 * z.ofLp ⟨0, 0⟩ + 2 * z.ofLp ⟨1, 0⟩ + z.ofLp ⟨3, 1⟩) ∧
    ((Matrix.toEuclideanLin toyMatrix z).ofLp 4 =
      z.ofLp ⟨0, 0⟩ + z.ofLp ⟨1, 0⟩ - z.ofLp ⟨4, 0⟩) := by
  have hdef : ∀ i : Fin 5, (Matrix.toEuclideanLin toyMatrix z).ofLp i =
      ∑ p : Σ j : Fin 5, Fin (toyBlockDim j), toyMatrix i p * z.ofLp p := fun _ ↦ rfl
  rw [hdef 0, hdef 1, hdef 2, hdef 3, hdef 4]
  simp_rw [Fintype.sum_sigma, Fin.sum_univ_five]
  repeat (first | rw [Fin.sum_univ_one] | rw [Fin.sum_univ_two])
  simp only [toyMatrix, Matrix.of_apply]; norm_num [sub_eq_add_neg]

/-- Exact parameterization of all solutions to `toyMatrix * z = toyMeas` by `toyParam t`. -/
theorem toyMatrix_mulVec_eq_iff (z : EuclideanSpace ℝ (Σ j : Fin 5, Fin (toyBlockDim j))) :
    Matrix.toEuclideanLin toyMatrix z = toyMeas ↔ ∃ t : ℝ, z = toyParam t := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := toEuclideanLin_toyMatrix_eq z
  constructor
  · intro hz
    have e : ∀ i : Fin 5, (Matrix.toEuclideanLin toyMatrix z).ofLp i = toyMeas.ofLp i :=
      fun i ↦ congrArg (fun x ↦ x.ofLp i) hz
    obtain ⟨e0, e1, e2, e3, e4⟩ := (fin5_forall_iff _).mp e
    simp only [toyMeas, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at e0 e1 e2 e3 e4
    refine ⟨z.ofLp ⟨0, 0⟩, ?_⟩
    ext ⟨j, k⟩
    fin_cases j <;> fin_cases k <;> simp [toyParam] <;> linarith
  · rintro ⟨t, rfl⟩
    obtain ⟨p0, p1, p2, p3, p4⟩ := toEuclideanLin_toyMatrix_eq (toyParam t)
    rw [PiLp.ext_iff, fin5_forall_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [p0]; simp [toyMeas, toyParam]
    · rw [p1]; simp [toyMeas, toyParam]
    · rw [p2]; simp [toyMeas, toyParam]; ring
    · rw [p3]; simp [toyMeas, toyParam]; ring
    · rw [p4]; simp [toyMeas, toyParam]; ring

private lemma norm_blockSlice_toyParam (t : ℝ) :
    ‖blockSlice (toyParam t) 0‖ = |t| ∧ ‖blockSlice (toyParam t) 1‖ = |t| ∧
    ‖blockSlice (toyParam t) 2‖ = |t| ∧
    ‖blockSlice (toyParam t) 3‖ = 2 * Real.sqrt 5 * |t - 10| ∧
    ‖blockSlice (toyParam t) 4‖ = 2 * |t - 9| := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [toyParam]
  · exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [toyParam]
  · exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [toyParam]
  · exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [blockSlice_apply, toyParam, Real.norm_eq_abs, sq_abs, mul_pow]; norm_num; ring
  · exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [blockSlice_apply, toyParam, Real.norm_eq_abs, sq_abs, mul_pow]; norm_num; ring

private lemma norm_blockSlice_toyParam_le (t : ℝ) (j : Fin 5) :
    ‖blockSlice (toyParam t) j‖ ≤ |t| ∨
    ‖blockSlice (toyParam t) j‖ = 2 * Real.sqrt 5 * |t - 10| ∨
    ‖blockSlice (toyParam t) j‖ = 2 * |t - 9| := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := norm_blockSlice_toyParam t
  fin_cases j <;> simp_all

private lemma blockSupport_toyParam_eq (t : ℝ) (S : Finset (Fin 5))
    (h0 : |t| ≠ 0 ↔ 0 ∈ S) (h1 : |t| ≠ 0 ↔ 1 ∈ S) (h2 : |t| ≠ 0 ↔ 2 ∈ S)
    (h3 : 2 * Real.sqrt 5 * |t - 10| ≠ 0 ↔ 3 ∈ S) (h4 : 2 * |t - 9| ≠ 0 ↔ 4 ∈ S) :
    blockSupport (toyParam t) = S := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := norm_blockSlice_toyParam t
  have hne : ∀ j : Fin 5, blockSlice (toyParam t) j ≠ 0 ↔ ‖blockSlice (toyParam t) j‖ ≠ 0 :=
    fun _ ↦ norm_ne_zero_iff.symm
  rw [Finset.ext_iff, fin5_forall_iff]
  simp only [mem_blockSupport_iff, hne, b0, b1, b2, b3, b4]
  exact ⟨h0, h1, h2, h3, h4⟩

/-- At `t = 0`, `toyParam 0` has block $\ell_0$-norm equal to `2`. -/
theorem blockL0Norm_toyParam_zero : blockL0Norm (toyParam 0) = 2 := by
  rw [blockL0Norm_def, blockSupport_toyParam_eq 0 {3, 4} (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Real.sqrt_eq_zero]) (by norm_num)]; decide

/-- At `t = 9`, `toyParam 9` has block $\ell_0$-norm equal to `4`. -/
theorem blockL0Norm_toyParam_nine : blockL0Norm (toyParam 9) = 4 := by
  rw [blockL0Norm_def, blockSupport_toyParam_eq 9 {0, 1, 2, 3} (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Real.sqrt_eq_zero]) (by norm_num)]; decide

/-- At `t = 10`, `toyParam 10` has block $\ell_0$-norm equal to `4`. -/
theorem blockL0Norm_toyParam_ten : blockL0Norm (toyParam 10) = 4 := by
  rw [blockL0Norm_def, blockSupport_toyParam_eq 10 {0, 1, 2, 4} (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Real.sqrt_eq_zero]) (by norm_num)]; decide

private lemma toyParam_ne_zero (t : ℝ) : toyParam t ≠ 0 := by
  by_cases ht : t = 0
  · subst ht; exact fun h ↦ by
      have h4 : (toyParam 0).ofLp ⟨4, 0⟩ = 0 := congrArg (fun x ↦ x.ofLp ⟨4, 0⟩) h
      dsimp only [toyParam] at h4; norm_num at h4
  · exact fun h ↦ ht (by
      have h0 : (toyParam t).ofLp ⟨0, 0⟩ = 0 := congrArg (fun x ↦ x.ofLp ⟨0, 0⟩) h
      dsimp only [toyParam] at h0; norm_num at h0; exact h0)

private lemma sqrt5_bounds : (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma blockLpNorm_toyParam_one (t : ℝ) :
    blockLpNorm (toyParam t) 1 = 3 * |t| + 2 * Real.sqrt 5 * |t - 10| + 2 * |t - 9| := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := norm_blockSlice_toyParam t
  rw [blockLpNorm_one_eq_sum, Fin.sum_univ_five, b0, b1, b2, b3, b4]; ring

private lemma blockLpNorm_toyParam_zero_top :
    blockLpNorm (toyParam 0) ⊤ = 20 * Real.sqrt 5 := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := norm_blockSlice_toyParam 0
  refine le_antisymm ?_ ?_
  · rw [blockLpNorm_top]; refine ciSup_le ?_
    rw [fin5_forall_iff, b0, b1, b2, b3, b4]
    have hsqrt5_gt := sqrt5_bounds.1
    norm_num
    refine ⟨by ring_nf; exact le_rfl, by
      calc (18 : ℝ) ≤ 20 * 2 := by norm_num
        _ ≤ 20 * Real.sqrt 5 := by gcongr⟩
  · calc 20 * Real.sqrt 5 = 2 * Real.sqrt 5 * |(0 : ℝ) - 10| := by norm_num; ring
      _ = ‖blockSlice (toyParam 0) 3‖ := b3.symm
      _ ≤ blockLpNorm (toyParam 0) ⊤ := norm_blockSlice_le_blockLpNorm (by simp) (toyParam 0) 3

private lemma blockLpNorm_toyParam_sq (t : ℝ) :
    blockLpNorm (toyParam t) 2 ^ 2 = 27 * t ^ 2 - 472 * t + 2324 := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := norm_blockSlice_toyParam t
  rw [blockLpNorm_two_eq_norm, norm_sq_eq_sum_norm_blockSlice_sq, Fin.sum_univ_five,
    b0, b1, b2, b3, b4, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
    sq_abs, sq_abs, sq_abs]; ring

private lemma toyParam_top_ratio_lt {t : ℝ} (ht : t ≠ 0) :
    blockLpNorm (toyParam 0) 1 / blockLpNorm (toyParam 0) ⊤ <
      blockLpNorm (toyParam t) 1 / blockLpNorm (toyParam t) ⊤ := by
  have hsqrt5_gt : (2 : ℝ) < Real.sqrt 5 := sqrt5_bounds.1
  have hsq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hpos : ∀ s : ℝ, 0 < blockLpNorm (toyParam s) ⊤ :=
    fun s ↦ (blockLpNorm_pos_iff (by simp) _).mpr (toyParam_ne_zero s)
  rw [div_lt_div_iff₀ (hpos 0) (hpos t)]
  obtain ⟨j, hj⟩ := exists_norm_blockSlice_eq_blockLpNorm_top (toyParam t)
  rw [show blockLpNorm (toyParam 0) 1 = 20 * Real.sqrt 5 + 18 by
    rw [blockLpNorm_toyParam_one]; norm_num; ring, blockLpNorm_toyParam_zero_top,
    blockLpNorm_toyParam_one, ← hj]
  have habs_t : 0 < |t| := abs_pos.mpr ht
  have ⟨h10, h9, hn1, hn2⟩ : 0 ≤ |t - 10| ∧ 0 ≤ |t - 9| ∧ 0 ≤ Real.sqrt 5 * |t - 10| ∧
      0 ≤ Real.sqrt 5 * |t - 9| := ⟨abs_nonneg _, abs_nonneg _, by positivity, by positivity⟩
  rcases norm_blockSlice_toyParam_le t j with hj_le | hj_eq | hj_eq
  · have hmul := mul_le_mul_of_nonneg_left hj_le (by positivity : (0 : ℝ) ≤ 20 * Real.sqrt 5 + 18)
    nlinarith
  · rw [hj_eq]
    have hlin : 9 * |t - 10| < 15 * |t| + 10 * |t - 9| := by
      rcases lt_or_ge t 0 with ht0 | ht0
      · rw [abs_of_neg ht0, abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
        rcases le_or_gt t 9 with ht9 | ht9
        · rw [abs_of_pos ht_pos, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rcases le_or_gt t 10 with ht10 | ht10
          · rw [abs_of_pos ht_pos, abs_of_nonpos (by linarith), abs_of_pos (by linarith)]; linarith
          · rw [abs_of_pos ht_pos, abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
    nlinarith [mul_lt_mul_of_pos_left hlin (by positivity : (0 : ℝ) < 4 * Real.sqrt 5)]
  · rw [hj_eq]
    have h9eq : t - 9 = (t - 10) + 1 := by ring
    have htri1 : |t - 9| ≤ |t - 10| + 1 := by simpa [h9eq] using abs_add_le (t - 10) 1
    have htri2 : 10 ≤ |t| + |t - 10| := by
      simpa [abs_sub_comm, add_comm] using abs_sub_le (10 : ℝ) t 0
    nlinarith

private lemma toyParam_two_ratio_lt {t : ℝ} (ht : t ≠ 0) :
    blockLpNorm (toyParam 0) 1 / blockLpNorm (toyParam 0) 2 <
      blockLpNorm (toyParam t) 1 / blockLpNorm (toyParam t) 2 := by
  obtain ⟨hsqrt5_gt, hsqrt5_lt⟩ := sqrt5_bounds
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : ∀ s : ℝ, 0 < blockLpNorm (toyParam s) 2 :=
    fun s ↦ (blockLpNorm_pos_iff (by simp) _).mpr (toyParam_ne_zero s)
  rw [div_lt_div_iff₀ (hpos 0) (hpos t),
    ← sq_lt_sq₀ (mul_nonneg (blockLpNorm_nonneg _ _) (hpos t).le)
      (mul_nonneg (blockLpNorm_nonneg _ _) (hpos 0).le),
    mul_pow, mul_pow, blockLpNorm_toyParam_sq 0, blockLpNorm_toyParam_sq t,
    blockLpNorm_toyParam_one 0, blockLpNorm_toyParam_one t,
    show 3 * |(0 : ℝ)| + 2 * Real.sqrt 5 * |(0 : ℝ) - 10| + 2 * |(0 : ℝ) - 9| =
      20 * Real.sqrt 5 + 18 by norm_num; ring]
  have ⟨hsq_t, hsq_10, hsq_9⟩ : |t| ^ 2 = t ^ 2 ∧ |t - 10| ^ 2 = (t - 10) ^ 2 ∧
      |t - 9| ^ 2 = (t - 9) ^ 2 := ⟨sq_abs _, sq_abs _, sq_abs _⟩
  rcases lt_or_ge t 0 with ht0 | ht0
  · rw [abs_of_neg ht0, abs_of_neg (by linarith), abs_of_neg (by linarith)]
    nlinarith [neg_pos.mpr ht0, sq_nonneg t]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    rcases le_or_gt t 9 with ht9 | ht9
    · rw [abs_of_pos ht_pos, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      nlinarith [mul_nonneg ht_pos.le (sub_nonneg.mpr ht9)]
    · rcases le_or_gt t 10 with ht10 | ht10
      · rw [abs_of_pos ht_pos, abs_of_nonpos (by linarith), abs_of_pos (by linarith)]
        nlinarith [mul_nonneg (sub_nonneg.mpr ht9.le) (sub_nonneg.mpr ht10)]
      · rw [abs_of_pos ht_pos, abs_of_pos (by linarith), abs_of_pos (by linarith)]
        nlinarith [sq_nonneg (t - 10)]

/-- At `q = ∞`, `toyParam 0` is the unique global minimizer of the noiseless
$\ell_{2,1}/\ell_{2,\infty}$ recovery problem for `toyMatrix` and `y = toyMatrix * toyParam 0`. -/
theorem isUniqueNoiselessMin_toyParam_zero_top :
    IsUniqueNoiselessMin toyMatrix ⊤ (toyParam 0) (toyParam 0) := by
  refine ⟨toyParam_ne_zero 0, rfl, fun z _ hAz hzne ↦ ?_⟩
  obtain ⟨t, rfl⟩ := (toyMatrix_mulVec_eq_iff z).mp
    (hAz.trans ((toyMatrix_mulVec_eq_iff (toyParam 0)).mpr ⟨0, rfl⟩))
  exact toyParam_top_ratio_lt fun ht0 ↦ hzne (ht0 ▸ rfl)

/-- At `q = 2`, `toyParam 0` is the unique global minimizer of the noiseless
$\ell_{2,1}/\ell_{2,2}$ recovery problem for `toyMatrix` and `y = toyMatrix * toyParam 0`. -/
theorem isUniqueNoiselessMin_toyParam_zero_two :
    IsUniqueNoiselessMin toyMatrix 2 (toyParam 0) (toyParam 0) := by
  refine ⟨toyParam_ne_zero 0, rfl, fun z _ hAz hzne ↦ ?_⟩
  obtain ⟨t, rfl⟩ := (toyMatrix_mulVec_eq_iff z).mp
    (hAz.trans ((toyMatrix_mulVec_eq_iff (toyParam 0)).mpr ⟨0, rfl⟩))
  exact toyParam_two_ratio_lt fun ht0 ↦ hzne (ht0 ▸ rfl)

end ToyExample

end Papers.arxiv_2103_07145
