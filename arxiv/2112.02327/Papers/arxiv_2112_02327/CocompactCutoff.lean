module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Zhao, "Cocompact imbedding theorem for
   functions of bounded variation into Lorentz spaces", arXiv:2112.02327,
   https://arxiv.org/abs/2112.02327. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_02327.Prelims

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.BoundedVariation.Approximation

/-!
# Dyadic Annular Cutoffs and Four-Residue-Class Variation Bound

This module provides the smooth dyadic annular cutoffs $\chi_j(t) = 2^{(N-1)j}\chi(2^{-(N-1)j}|t|)$
and the four-residue-class total variation bound
$\sum_{j \in \mathbb{Z}} |D(\chi_j(u))|(\mathbb{R}^N) \le 4 \|\chi'\|_{L^\infty} |Du|(\mathbb{R}^N)$
used in Step 2 of Theorem 2.1 of Lin Zhao, *Cocompact imbedding theorem for functions of bounded
variation into Lorentz spaces* (`arXiv:2112.02327v1`, `BV.tex`, lines 187–219).
-/

public noncomputable section

namespace Papers.arxiv_2112_02327

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti BoundedVariation
open scoped ENNReal NNReal Topology ContDiff

section DyadicCutoff

/-- Inner cutoff radius $2^{-(N-1)}$ for the smooth dyadic truncation function. -/
def cutoffInner (N : ℕ) : ℝ := (2 : ℝ) ^ (-((N : ℤ) - 1))

/-- Outer cutoff radius $4^{N-1}$ for the smooth dyadic truncation function. -/
def cutoffOuter (N : ℕ) : ℝ := (4 : ℝ) ^ (N - 1)

/-- Upper plateau radius $2^{N-1}$ for the smooth dyadic truncation function. -/
def cutoffMid (N : ℕ) : ℝ := (2 : ℝ) ^ (N - 1)

lemma cutoffInner_pos (N : ℕ) : 0 < cutoffInner N := zpow_pos two_pos _

private lemma cutoffInner_lt_one {N : ℕ} (hN : 2 ≤ N) : cutoffInner N < 1 := by
  have hneg : -((N : ℤ) - 1) < 0 := by omega
  simpa [cutoffInner] using zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hneg

private lemma two_le_cutoffMid {N : ℕ} (hN : 2 ≤ N) : 2 ≤ cutoffMid N := by
  have h1 : 1 ≤ N - 1 := by omega
  simpa [cutoffMid] using pow_le_pow_right₀ one_le_two h1

private lemma cutoffMid_lt_cutoffOuter {N : ℕ} (hN : 2 ≤ N) : cutoffMid N < cutoffOuter N := by
  have h1 : N - 1 ≠ 0 := by omega
  simpa [cutoffMid, cutoffOuter] using
    pow_lt_pow_left₀ (by norm_num : (2 : ℝ) < 4) zero_le_two h1

private def bumpBase {N : ℕ} (hN : 2 ≤ N) : ContDiffBump ((1 + cutoffMid N) / 2) where
  rIn := (cutoffMid N - 1) / 2
  rOut := ((cutoffMid N - 1) / 2 +
    min ((1 + cutoffMid N) / 2 - cutoffInner N) (cutoffOuter N - (1 + cutoffMid N) / 2)) / 2
  rIn_pos := by linarith [two_le_cutoffMid hN]
  rIn_lt_rOut := by
    have hlt : (cutoffMid N - 1) / 2 <
        min ((1 + cutoffMid N) / 2 - cutoffInner N) (cutoffOuter N - (1 + cutoffMid N) / 2) := by
      refine lt_min ?_ ?_
      · linarith [cutoffInner_lt_one hN]
      · linarith [cutoffMid_lt_cutoffOuter hN]
    linarith

private lemma bumpBase_rOut_lt_min {N : ℕ} (hN : 2 ≤ N) :
    (bumpBase hN).rOut <
      min ((1 + cutoffMid N) / 2 - cutoffInner N) (cutoffOuter N - (1 + cutoffMid N) / 2) := by
  have hlt : (cutoffMid N - 1) / 2 <
      min ((1 + cutoffMid N) / 2 - cutoffInner N) (cutoffOuter N - (1 + cutoffMid N) / 2) := by
    refine lt_min ?_ ?_
    · linarith [cutoffInner_lt_one hN]
    · linarith [cutoffMid_lt_cutoffOuter hN]
  dsimp [bumpBase]
  linarith

/-- Base smooth cutoff $\chi_0(t)$ equal to $t$ on $[1, 2^{N-1}]$ and supported in
$(2^{-(N-1)}, 4^{N-1})$. -/
def cutoffBase (N : ℕ) (t : ℝ) : ℝ :=
  if hN : 2 ≤ N then t * bumpBase hN t else 0

lemma cutoffBase_eq_self_of_mem_Icc {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ cutoffMid N) : cutoffBase N t = t := by
  simp only [cutoffBase, dite_eq_left hN]
  have hmem : t ∈ closedBall ((1 + cutoffMid N) / 2) (bumpBase hN).rIn := by
    rw [mem_closedBall, Real.dist_eq, abs_le]
    dsimp [bumpBase]
    constructor <;> linarith
  rw [(bumpBase hN).one_of_mem_closedBall hmem, mul_one]

lemma cutoffBase_eq_zero_of_notMem_Ioo {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (ht : t ∉ Ioo (cutoffInner N) (cutoffOuter N)) : cutoffBase N t = 0 := by
  simp only [cutoffBase, dite_eq_left hN]
  have hrout := bumpBase_rOut_lt_min hN
  have hmin1 := min_le_left ((1 + cutoffMid N) / 2 - cutoffInner N)
    (cutoffOuter N - (1 + cutoffMid N) / 2)
  have hmin2 := min_le_right ((1 + cutoffMid N) / 2 - cutoffInner N)
    (cutoffOuter N - (1 + cutoffMid N) / 2)
  have hnot : t ∉ ball ((1 + cutoffMid N) / 2) (bumpBase hN).rOut := by
    rw [mem_ball, Real.dist_eq, not_lt, le_abs]
    simp only [mem_Ioo, not_and_or, not_lt] at ht
    rcases ht with hle | hge
    · right; linarith
    · left; linarith
  have hb0 : (bumpBase hN) t = 0 :=
    Function.notMem_support.1 (by rwa [(bumpBase hN).support_eq])
  rw [hb0, mul_zero]

lemma cutoffBase_zero (N : ℕ) : cutoffBase N 0 = 0 := by
  by_cases hN : 2 ≤ N
  · exact cutoffBase_eq_zero_of_notMem_Ioo hN fun h ↦ not_lt_of_ge (cutoffInner_pos N).le h.1
  · simp [cutoffBase, hN]

lemma cutoffBase_nonneg (N : ℕ) (t : ℝ) : 0 ≤ cutoffBase N t := by
  by_cases hN : 2 ≤ N
  · by_cases ht : t ∈ Ioo (cutoffInner N) (cutoffOuter N)
    · simp only [cutoffBase, dite_eq_left hN]
      exact mul_nonneg ((cutoffInner_pos N).trans ht.1).le (bumpBase hN).nonneg
    · rw [cutoffBase_eq_zero_of_notMem_Ioo hN ht]
  · simp [cutoffBase, hN]

lemma cutoffBase_le_cutoffOuter {N : ℕ} (hN : 2 ≤ N) (t : ℝ) :
    cutoffBase N t ≤ cutoffOuter N := by
  by_cases ht : t ∈ Ioo (cutoffInner N) (cutoffOuter N)
  · simp only [cutoffBase, dite_eq_left hN]
    calc t * bumpBase hN t ≤ t * 1 :=
          mul_le_mul_of_nonneg_left (bumpBase hN).le_one ((cutoffInner_pos N).trans ht.1).le
      _ ≤ cutoffOuter N := by linarith [ht.2]
  · rw [cutoffBase_eq_zero_of_notMem_Ioo hN ht]
    exact (cutoffInner_pos N).le.trans ((cutoffInner_lt_one hN).le.trans
      ((by linarith [two_le_cutoffMid hN] : (1 : ℝ) ≤ cutoffMid N).trans
        (cutoffMid_lt_cutoffOuter hN).le))

private lemma lipschitzWith_const_mul_real (a : ℝ) :
    LipschitzWith ‖a‖₊ (fun t : ℝ ↦ a * t) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, coe_nnNorm, Real.norm_eq_abs]

lemma exists_lipschitzWith_cutoffBase (N : ℕ) :
    ∃ L : ℝ≥0, LipschitzWith L (cutoffBase N) := by
  by_cases hN : 2 ≤ N
  · have hcd : ContDiff ℝ 1 (cutoffBase N) := by
      have heq : cutoffBase N = fun t ↦ t * bumpBase hN t := by
        ext t; simp [cutoffBase, dite_eq_left hN]
      rw [heq]
      exact contDiff_id.mul ((bumpBase hN).contDiff (n := 1))
    have hsupp : HasCompactSupport (cutoffBase N) := by
      have heq : cutoffBase N = fun t ↦ t * bumpBase hN t := by
        ext t; simp [cutoffBase, dite_eq_left hN]
      rw [heq]
      exact (bumpBase hN).hasCompactSupport.mul_left
    exact hcd.lipschitzWith_of_hasCompactSupport hsupp one_ne_zero
  · refine ⟨0, ?_⟩
    have heq : cutoffBase N = 0 := by ext t; simp [cutoffBase, hN]
    rw [heq]
    exact LipschitzWith.const 0

/-- Dyadically rescaled smooth cutoff $\chi_j(t) = 2^{(N-1)j} \chi_0(2^{-(N-1)j}|t|)$ at level
$j \in \mathbb{Z}$. -/
def cutoffDyadic (N : ℕ) (j : ℤ) (t : ℝ) : ℝ :=
  (2 : ℝ) ^ (((N : ℤ) - 1) * j) * cutoffBase N ((2 : ℝ) ^ (-(((N : ℤ) - 1) * j)) * |t|)

lemma cutoffDyadic_zero (N : ℕ) (j : ℤ) : cutoffDyadic N j 0 = 0 := by
  simp [cutoffDyadic, cutoffBase_zero]

lemma lipschitzWith_cutoffDyadic {N : ℕ} {L : ℝ≥0} (hL : LipschitzWith L (cutoffBase N))
    (j : ℤ) : LipschitzWith L (cutoffDyadic N j) := by
  set c : ℝ := (2 : ℝ) ^ (((N : ℤ) - 1) * j)
  set cinv : ℝ := (2 : ℝ) ^ (-(((N : ℤ) - 1) * j))
  have hc_pos : 0 < c := zpow_pos two_pos _
  have hcinv_pos : 0 < cinv := zpow_pos two_pos _
  have h1 : LipschitzWith (‖cinv‖₊ * 1) (fun t : ℝ ↦ cinv * |t|) :=
    (lipschitzWith_const_mul_real cinv).comp
      (LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
        refine ⟨?_, abs_sub_abs_le_abs_sub x y⟩
        have hsym := abs_sub_abs_le_abs_sub y x
        rw [abs_sub_comm] at hsym
        linarith)
  have h2 : LipschitzWith (‖c‖₊ * (L * (‖cinv‖₊ * 1))) (cutoffDyadic N j) :=
    (lipschitzWith_const_mul_real c).comp (hL.comp h1)
  have hconst : ‖c‖₊ * (L * (‖cinv‖₊ * 1)) = L := by
    ext
    simp only [NNReal.coe_mul, mul_one, coe_nnNorm, Real.norm_eq_abs,
      abs_of_pos hc_pos, abs_of_pos hcinv_pos, c, cinv]
    calc (2 : ℝ) ^ (((N : ℤ) - 1) * j) * ((L : ℝ) * (2 : ℝ) ^ (-(((N : ℤ) - 1) * j)))
        = (L : ℝ) * ((2 : ℝ) ^ (((N : ℤ) - 1) * j) * (2 : ℝ) ^ (-(((N : ℤ) - 1) * j))) := by ring
      _ = (L : ℝ) * 1 := by rw [← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]
      _ = L := mul_one _
  rwa [hconst] at h2

lemma cutoffDyadic_eq_abs_of_mem {N : ℕ} (hN : 2 ≤ N) (j : ℤ) {t : ℝ}
    (ht1 : (2 : ℝ) ^ (((N : ℤ) - 1) * j) ≤ |t|)
    (ht2 : |t| < (2 : ℝ) ^ (((N : ℤ) - 1) * (j + 1))) :
    cutoffDyadic N j t = |t| := by
  set c : ℝ := (2 : ℝ) ^ (((N : ℤ) - 1) * j)
  set cinv : ℝ := (2 : ℝ) ^ (-(((N : ℤ) - 1) * j))
  have hc_pos : 0 < c := zpow_pos two_pos _
  have hcinv_pos : 0 < cinv := zpow_pos two_pos _
  have hcinv_c : cinv * c = 1 := by
    dsimp [cinv, c]
    rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
  have hc_cinv : c * cinv = 1 := mul_comm cinv c ▸ hcinv_c
  have hs1 : 1 ≤ cinv * |t| := by
    calc (1 : ℝ) = cinv * c := hcinv_c.symm
      _ ≤ cinv * |t| := mul_le_mul_of_nonneg_left ht1 hcinv_pos.le
  have hs2 : cinv * |t| ≤ cutoffMid N := by
    have hsplit : (2 : ℝ) ^ (((N : ℤ) - 1) * (j + 1)) = c * cutoffMid N := by
      dsimp [c, cutoffMid]
      rw [← zpow_natCast (2 : ℝ), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
        ← zpow_add₀ two_ne_zero]
      congr 1; ring
    calc cinv * |t| ≤ cinv * (2 : ℝ) ^ (((N : ℤ) - 1) * (j + 1)) :=
          mul_le_mul_of_nonneg_left ht2.le hcinv_pos.le
      _ = cinv * (c * cutoffMid N) := by rw [hsplit]
      _ = cutoffMid N := by rw [← mul_assoc, hcinv_c, one_mul]
  dsimp [cutoffDyadic]
  change c * cutoffBase N (cinv * |t|) = |t|
  rw [cutoffBase_eq_self_of_mem_Icc hN hs1 hs2, ← mul_assoc, hc_cinv, one_mul]

private lemma cutoffDyadic_eq_zero_of_notMem {N : ℕ} (hN : 2 ≤ N) (j : ℤ) {t : ℝ}
    (ht : ¬ ((2 : ℝ) ^ (((N : ℤ) - 1) * (j - 1)) < |t| ∧
      |t| < (2 : ℝ) ^ (((N : ℤ) - 1) * (j + 2)))) :
    cutoffDyadic N j t = 0 := by
  set c : ℝ := (2 : ℝ) ^ (((N : ℤ) - 1) * j)
  set cinv : ℝ := (2 : ℝ) ^ (-(((N : ℤ) - 1) * j))
  have hc_pos : 0 < c := zpow_pos two_pos _
  have hcinv_pos : 0 < cinv := zpow_pos two_pos _
  have hcinv_c : cinv * c = 1 := by
    dsimp [cinv, c]
    rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
  have hnot_Ioo : cinv * |t| ∉ Ioo (cutoffInner N) (cutoffOuter N) := by
    rintro ⟨h1, h2⟩
    apply ht
    refine ⟨?_, ?_⟩
    · have hlow : (2 : ℝ) ^ (((N : ℤ) - 1) * (j - 1)) = c * cutoffInner N := by
        dsimp [c, cutoffInner]
        rw [← zpow_add₀ two_ne_zero]; congr 1; ring
      rw [hlow]
      calc c * cutoffInner N < c * (cinv * |t|) := mul_lt_mul_of_pos_left h1 hc_pos
        _ = |t| := by rw [← mul_assoc, mul_comm c cinv, hcinv_c, one_mul]
    · have hhigh : (2 : ℝ) ^ (((N : ℤ) - 1) * (j + 2)) = c * cutoffOuter N := by
        dsimp [c, cutoffOuter]
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [h4, ← pow_mul, ← zpow_natCast (2 : ℝ)]
        push_cast [Nat.cast_sub (by omega : 1 ≤ N)]
        rw [← zpow_add₀ two_ne_zero]
        congr 1; ring
      rw [hhigh]
      calc |t| = c * (cinv * |t|) := by rw [← mul_assoc, mul_comm c cinv, hcinv_c, one_mul]
        _ < c * cutoffOuter N := mul_lt_mul_of_pos_left h2 hc_pos
  dsimp [cutoffDyadic]
  change c * cutoffBase N (cinv * |t|) = 0
  rw [cutoffBase_eq_zero_of_notMem_Ioo hN hnot_Ioo, mul_zero]

lemma dotBVScaleShiftFun_neg_cutoffDyadic (N : ℕ) (j : ℤ)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    dotBVScaleShiftFun N (-j) 0 (cutoffDyadic N j ∘ f) x =
      cutoffBase N (|dotBVScaleShiftFun N (-j) 0 f x|) := by
  simp only [dotBVScaleShiftFun_apply, sub_zero, Function.comp_apply, cutoffDyadic]
  have h1 : (2 : ℝ) ^ (((N : ℤ) - 1) * -j) *
      ((2 : ℝ) ^ (((N : ℤ) - 1) * j) *
        cutoffBase N ((2 : ℝ) ^ (-(((N : ℤ) - 1) * j)) * |f ((2 : ℝ) ^ (-j) • x)|)) =
      cutoffBase N ((2 : ℝ) ^ (-(((N : ℤ) - 1) * j)) * |f ((2 : ℝ) ^ (-j) • x)|) := by
    rw [← mul_assoc, ← zpow_add₀ two_ne_zero]
    have hexp : ((N : ℤ) - 1) * -j + ((N : ℤ) - 1) * j = 0 := by ring
    rw [hexp, zpow_zero, one_mul]
  rw [h1]
  congr 1
  have hpos : 0 ≤ (2 : ℝ) ^ (((N : ℤ) - 1) * -j) := (zpow_pos two_pos _).le
  rw [abs_mul, abs_of_nonneg hpos]
  congr 2; ring

end DyadicCutoff

section FourResidueBound

private def intMod4Equiv : ℤ × Fin 4 ≃ ℤ where
  toFun p := 4 * p.1 + (p.2.1 : ℤ)
  invFun j := (j / 4, ⟨(j % 4).toNat, by omega⟩)
  left_inv p := by
    rcases p with ⟨m, r⟩
    have hr := r.isLt
    ext <;> dsimp <;> omega
  right_inv j := by
    dsimp
    omega

private lemma norm_fderiv_comp_lipschitz_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) {w : E → ℝ} {x : E}
    (hw : DifferentiableAt ℝ w x) :
    ‖fderiv ℝ (g ∘ w) x‖ ≤ (L : ℝ) * ‖fderiv ℝ w x‖ := by
  by_cases hd : DifferentiableAt ℝ (g ∘ w) x
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have h1 := ((hd.hasFDerivAt).hasLineDerivAt v).tendsto_slope_zero_right
    have h2 := ((hw.hasFDerivAt).hasLineDerivAt v).tendsto_slope_zero_right
    have hlim_lhs : Tendsto (fun t : ℝ ↦ ‖(t⁻¹ • ((g ∘ w) (x + t • v) - (g ∘ w) x) : ℝ)‖)
        (𝓝[>] 0) (𝓝 ‖fderiv ℝ (g ∘ w) x v‖) := h1.norm
    have hlim_rhs : Tendsto (fun t : ℝ ↦ (L : ℝ) * ‖(t⁻¹ • (w (x + t • v) - w x) : ℝ)‖)
        (𝓝[>] 0) (𝓝 ((L : ℝ) * ‖fderiv ℝ w x v‖)) := h2.norm.const_mul (L : ℝ)
    have hle : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ‖(t⁻¹ • ((g ∘ w) (x + t • v) - (g ∘ w) x) : ℝ)‖ ≤
          (L : ℝ) * ‖(t⁻¹ • (w (x + t • v) - w x) : ℝ)‖ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hlhs : ‖(t⁻¹ • ((g ∘ w) (x + t • v) - (g ∘ w) x) : ℝ)‖ =
          t⁻¹ * dist (g (w (x + t • v))) (g (w x)) := by
        rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 ht), Real.dist_eq]
        rfl
      have hrhs : ‖(t⁻¹ • (w (x + t • v) - w x) : ℝ)‖ =
          t⁻¹ * dist (w (x + t • v)) (w x) := by
        rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 ht), Real.dist_eq]
      rw [hlhs, hrhs, ← mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hg.dist_le_mul _ _) (inv_nonneg.2 ht.le)
    calc ‖fderiv ℝ (g ∘ w) x v‖ ≤ (L : ℝ) * ‖fderiv ℝ w x v‖ :=
          le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hle
      _ ≤ (L : ℝ) * (‖fderiv ℝ w x‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) L.coe_nonneg
      _ = (L : ℝ) * ‖fderiv ℝ w x‖ * ‖v‖ := by ring
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]
    positivity

private lemma enorm_fderiv_cutoffDyadic_comp_le {N : ℕ} (hN : 2 ≤ N) {L : ℝ≥0}
    (hL : LipschitzWith L (cutoffBase N)) (j : ℤ)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw : ContDiff ℝ 1 w) (x : EuclideanSpace ℝ (Fin N)) :
    ‖fderiv ℝ (cutoffDyadic N j ∘ w) x‖ₑ ≤
      {z : EuclideanSpace ℝ (Fin N) | (2 : ℝ) ^ (((N : ℤ) - 1) * (j - 1)) < |w z| ∧
        |w z| < (2 : ℝ) ^ (((N : ℤ) - 1) * (j + 2))}.indicator
        (fun z ↦ (L : ℝ≥0∞) * ‖fderiv ℝ w z‖ₑ) x := by
  set B : Set (EuclideanSpace ℝ (Fin N)) :=
    {z | (2 : ℝ) ^ (((N : ℤ) - 1) * (j - 1)) < |w z| ∧
      |w z| < (2 : ℝ) ^ (((N : ℤ) - 1) * (j + 2))}
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx, ← ENNReal.ofReal_coe_nnreal, ← _root_.ofReal_norm,
      ← _root_.ofReal_norm, ← ENNReal.ofReal_mul L.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal
      (norm_fderiv_comp_lipschitz_le (lipschitzWith_cutoffDyadic hL j)
        (hw.differentiable one_ne_zero x))
  · rw [indicator_of_notMem hx]
    by_cases hcont_in : ∃ U ∈ 𝓝 x, ∀ z ∈ U, cutoffDyadic N j (w z) = 0
    · obtain ⟨U, hU, hzero⟩ := hcont_in
      have hf0 : fderiv ℝ (cutoffDyadic N j ∘ w) x = 0 := by
        have hcongr : (cutoffDyadic N j ∘ w) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          Filter.eventuallyEq_iff_exists_mem.2 ⟨U, hU, fun z hz ↦ hzero z hz⟩
        rw [hcongr.fderiv_eq, fderiv_const_apply]
      simp [hf0]
    · push Not at hcont_in
      have hB_nbhd : ∀ U ∈ 𝓝 x, (U ∩ B).Nonempty := by
        intro U hU
        obtain ⟨z, hzU, hzne⟩ := hcont_in U hU
        refine ⟨z, hzU, ?_⟩
        by_contra hzB
        exact hzne (cutoffDyadic_eq_zero_of_notMem hN j hzB)
      exfalso
      have hcl : x ∈ closure B := mem_closure_iff_nhds.2 hB_nbhd
      have hx_eq : |w x| = (2 : ℝ) ^ (((N : ℤ) - 1) * (j - 1)) ∨
          |w x| = (2 : ℝ) ^ (((N : ℤ) - 1) * (j + 2)) := by
        have hle1 : (2 : ℝ) ^ (((N : ℤ) - 1) * (j - 1)) ≤ |w x| :=
          isClosed_le continuous_const hw.continuous.abs |>.closure_subset_iff.2
            (fun _ hz ↦ by simp only [B, mem_ofPred_eq] at hz; exact hz.1.le) hcl
        have hle2 : |w x| ≤ (2 : ℝ) ^ (((N : ℤ) - 1) * (j + 2)) :=
          isClosed_le hw.continuous.abs continuous_const |>.closure_subset_iff.2
            (fun _ hz ↦ by simp only [B, mem_ofPred_eq] at hz; exact hz.2.le) hcl
        simp only [B, mem_ofPred_eq, not_and_or, not_lt] at hx
        rcases hx with h1 | h2
        · exact Or.inl (le_antisymm h1 hle1)
        · exact Or.inr (le_antisymm hle2 h2)
      have hrout := bumpBase_rOut_lt_min hN
      have hmin1 := min_le_left ((1 + cutoffMid N) / 2 - cutoffInner N)
        (cutoffOuter N - (1 + cutoffMid N) / 2)
      have hmin2 := min_le_right ((1 + cutoffMid N) / 2 - cutoffInner N)
        (cutoffOuter N - (1 + cutoffMid N) / 2)
      set a' : ℝ := (1 + cutoffMid N) / 2 - (bumpBase hN).rOut
      set b' : ℝ := (1 + cutoffMid N) / 2 + (bumpBase hN).rOut
      have ha' : cutoffInner N < a' := by dsimp [a']; linarith
      have hb' : b' < cutoffOuter N := by dsimp [b']; linarith
      have hc_pos : 0 < (2 : ℝ) ^ (((N : ℤ) - 1) * j) := zpow_pos two_pos _
      have hU_open : IsOpen {z : EuclideanSpace ℝ (Fin N) |
          |w z| < (2 : ℝ) ^ (((N : ℤ) - 1) * j) * a' ∨
          (2 : ℝ) ^ (((N : ℤ) - 1) * j) * b' < |w z|} :=
        (isOpen_lt hw.continuous.abs continuous_const).union
          (isOpen_lt continuous_const hw.continuous.abs)
      have hxU : x ∈ {z : EuclideanSpace ℝ (Fin N) |
          |w z| < (2 : ℝ) ^ (((N : ℤ) - 1) * j) * a' ∨
          (2 : ℝ) ^ (((N : ℤ) - 1) * j) * b' < |w z|} := by
        rcases hx_eq with heq1 | heq2
        · left
          have hlow : (2 : ℝ) ^ (((N : ℤ) - 1) * (j - 1)) =
              (2 : ℝ) ^ (((N : ℤ) - 1) * j) * cutoffInner N := by
            dsimp [cutoffInner]; rw [← zpow_add₀ two_ne_zero]; congr 1; ring
          rw [heq1, hlow]
          exact mul_lt_mul_of_pos_left ha' hc_pos
        · right
          have hhigh : (2 : ℝ) ^ (((N : ℤ) - 1) * (j + 2)) =
              (2 : ℝ) ^ (((N : ℤ) - 1) * j) * cutoffOuter N := by
            dsimp [cutoffOuter]
            have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
            rw [h4, ← pow_mul, ← zpow_natCast (2 : ℝ)]
            push_cast [Nat.cast_sub (by omega : 1 ≤ N)]
            rw [← zpow_add₀ two_ne_zero]
            congr 1; ring
          rw [heq2, hhigh]
          exact mul_lt_mul_of_pos_left hb' hc_pos
      obtain ⟨z, hzU, hzne⟩ := hcont_in _ (hU_open.mem_nhds hxU)
      apply hzne
      have hcinv_pos : 0 < (2 : ℝ) ^ (-(((N : ℤ) - 1) * j)) := zpow_pos two_pos _
      have hcinv_c : (2 : ℝ) ^ (-(((N : ℤ) - 1) * j)) * (2 : ℝ) ^ (((N : ℤ) - 1) * j) = 1 := by
        rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
      have hnot_ball : (2 : ℝ) ^ (-(((N : ℤ) - 1) * j)) * |w z| ∉
          ball ((1 + cutoffMid N) / 2) (bumpBase hN).rOut := by
        rw [mem_ball, Real.dist_eq, not_lt, le_abs]
        rcases hzU with hz1 | hz2
        · right
          have hlt1 : (2 : ℝ) ^ (-(((N : ℤ) - 1) * j)) * |w z| < a' := by
            calc (2 : ℝ) ^ (-(((N : ℤ) - 1) * j)) * |w z|
                < (2 : ℝ) ^ (-(((N : ℤ) - 1) * j)) * ((2 : ℝ) ^ (((N : ℤ) - 1) * j) * a') :=
                  mul_lt_mul_of_pos_left hz1 hcinv_pos
              _ = a' := by rw [← mul_assoc, hcinv_c, one_mul]
          dsimp [a'] at hlt1; linarith
        · left
          have hlt2 : b' < (2 : ℝ) ^ (-(((N : ℤ) - 1) * j)) * |w z| := by
            calc b' = (2 : ℝ) ^ (-(((N : ℤ) - 1) * j)) * ((2 : ℝ) ^ (((N : ℤ) - 1) * j) * b') := by
                  rw [← mul_assoc, hcinv_c, one_mul]
              _ < (2 : ℝ) ^ (-(((N : ℤ) - 1) * j)) * |w z| :=
                  mul_lt_mul_of_pos_left hz2 hcinv_pos
          dsimp [b'] at hlt2; linarith
      have hb0 : (bumpBase hN) ((2 : ℝ) ^ (-(((N : ℤ) - 1) * j)) * |w z|) = 0 :=
        Function.notMem_support.1 (by rwa [(bumpBase hN).support_eq])
      simp only [cutoffDyadic, cutoffBase, dite_eq_left hN, hb0, mul_zero]

private lemma locallyIntegrable_comp_lipschitz {N : ℕ} {g : ℝ → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : LocallyIntegrable f volume) : LocallyIntegrable (g ∘ f) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hdom : IntegrableOn (fun x ↦ ‖g 0‖ + (L : ℝ) * ‖f x‖) K volume :=
    (integrableOn_const (hs := hK.measure_lt_top.ne)).add
      ((hf.integrableOn_isCompact hK).norm.const_mul L)
  refine hdom.mono' (hg.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable).restrict
    (.of_forall fun x ↦ ?_)
  have hdist := hg.dist_le_mul (f x) 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at hdist
  calc ‖(g ∘ f) x‖ = ‖g (f x) - g 0 + g 0‖ := by simp [Function.comp]
    _ ≤ ‖g (f x) - g 0‖ + ‖g 0‖ := norm_add_le _ _
    _ ≤ (L : ℝ) * ‖f x‖ + ‖g 0‖ := add_le_add_left hdist _
    _ = ‖g 0‖ + (L : ℝ) * ‖f x‖ := add_comm _ _

private lemma liminf_add_le_ennreal (u v : ℕ → ℝ≥0∞) :
    liminf u atTop + liminf v atTop ≤ liminf (fun n ↦ u n + v n) atTop := by
  set C := liminf (fun n ↦ u n + v n) atTop
  rcases eq_or_ne C ⊤ with hC | hC
  · rw [hC]; exact le_top
  have huC : liminf u atTop ≤ C := liminf_le_liminf (.of_forall fun _ ↦ le_self_add)
  have hvC : liminf v atTop ≤ C := liminf_le_liminf (.of_forall fun _ ↦ le_add_self)
  have hA : liminf u atTop ≠ ⊤ := (huC.trans_lt (lt_top_iff_ne_top.2 hC)).ne
  have hB : liminf v atTop ≠ ⊤ := (hvC.trans_lt (lt_top_iff_ne_top.2 hC)).ne
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set δ : ℝ≥0 := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hε_eq : (δ : ℝ≥0∞) + (δ : ℝ≥0∞) = (ε : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, add_halves]
  have h1 : ∀ᶠ n in atTop, liminf u atTop - (δ : ℝ≥0∞) ≤ u n := by
    rcases eq_or_ne (liminf u atTop) 0 with hu0 | hu0
    · simp [hu0]
    · have hlt : liminf u atTop - (δ : ℝ≥0∞) < liminf u atTop :=
        ENNReal.sub_lt_self hA hu0 (ENNReal.coe_ne_zero.2 hδ.ne')
      filter_upwards [eventually_lt_of_lt_liminf hlt] with n hn using hn.le
  have h2 : ∀ᶠ n in atTop, liminf v atTop - (δ : ℝ≥0∞) ≤ v n := by
    rcases eq_or_ne (liminf v atTop) 0 with hv0 | hv0
    · simp [hv0]
    · have hlt : liminf v atTop - (δ : ℝ≥0∞) < liminf v atTop :=
        ENNReal.sub_lt_self hB hv0 (ENNReal.coe_ne_zero.2 hδ.ne')
      filter_upwards [eventually_lt_of_lt_liminf hlt] with n hn using hn.le
  have hsum : (liminf u atTop - (δ : ℝ≥0∞)) + (liminf v atTop - (δ : ℝ≥0∞)) ≤ C := by
    dsimp [C]
    exact le_liminf_of_le ⟨⊤, fun _ _ ↦ le_top⟩ (by
      filter_upwards [h1, h2] with n hun hvn using add_le_add hun hvn)
  calc liminf u atTop + liminf v atTop
      ≤ ((liminf u atTop - (δ : ℝ≥0∞)) + (δ : ℝ≥0∞)) +
          ((liminf v atTop - (δ : ℝ≥0∞)) + (δ : ℝ≥0∞)) :=
        add_le_add le_tsub_add le_tsub_add
    _ = ((liminf u atTop - (δ : ℝ≥0∞)) + (liminf v atTop - (δ : ℝ≥0∞))) +
          ((δ : ℝ≥0∞) + (δ : ℝ≥0∞)) := by ac_rfl
    _ ≤ C + (ε : ℝ≥0∞) := by rw [hε_eq]; exact add_le_add_left hsum _

private lemma liminf_finset_sum_le_ennreal {ι : Type*} (S : Finset ι) (u : ι → ℕ → ℝ≥0∞) :
    ∑ m ∈ S, liminf (u m) atTop ≤ liminf (fun n ↦ ∑ m ∈ S, u m n) atTop := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (add_le_add_right ih _).trans (liminf_add_le_ennreal _ _)

private lemma setLIntegral_finset_sum_measurable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} {ι : Type*} (S : Finset ι) (f : ι → α → ℝ≥0∞)
    (hf : ∀ i ∈ S, Measurable (f i)) :
    ∫⁻ x in s, ∑ i ∈ S, f i x ∂μ = ∑ i ∈ S, ∫⁻ x in s, f i x ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a S)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma sum_totalVariationOn_cutoffDyadic_mod4_le {N : ℕ} (hN : 2 ≤ N) {L : ℝ≥0}
    (hL : LipschitzWith L (cutoffBase N)) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : LocallyIntegrable f volume) (r : Fin 4) (S : Finset ℤ) :
    ∑ m ∈ S, totalVariationOn volume ⊤ (cutoffDyadic N (intMod4Equiv (m, r)) ∘ f) ≤
      (L : ℝ≥0∞) * totalVariationOn volume ⊤ f := by
  have hloc_top : MeasureTheory.LocallyIntegrableOn f (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
      volume := hf.locallyIntegrableOn (⊤ : Set _)
  obtain ⟨w, hw_cd, hw_L1, hw_tv⟩ :=
    MeasureTheory.LocallyIntegrableOn.exists_contDiffOn_tendsto_setLIntegral_enorm_fderiv hloc_top
  have hw_c1 : ∀ n : ℕ, ContDiff ℝ 1 (w n) := fun n ↦ by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact ((hw_cd n).contDiffAt univ_mem).of_le (WithTop.coe_le_coe.2 le_top)
  have hliminf_each : ∀ m ∈ S,
      totalVariationOn volume ⊤ (cutoffDyadic N (intMod4Equiv (m, r)) ∘ f) ≤
        liminf (fun n ↦
          ∫⁻ x in (⊤ : Opens (EuclideanSpace ℝ (Fin N))),
            ‖fderiv ℝ (cutoffDyadic N (intMod4Equiv (m, r)) ∘ w n) x‖ₑ ∂volume) atTop := by
    intro m _
    set j := intMod4Equiv (m, r)
    have hgj := lipschitzWith_cutoffDyadic hL j
    have hlim_m : Tendsto
        (fun n ↦ ∫⁻ x in (⊤ : Opens (EuclideanSpace ℝ (Fin N))),
          ‖(cutoffDyadic N j ∘ w n) x - (cutoffDyadic N j ∘ f) x‖ₑ ∂volume) atTop (𝓝 0) := by
      have hmul := ENNReal.Tendsto.const_mul (a := (L : ℝ≥0∞)) hw_L1 (.inr ENNReal.coe_ne_top)
      rw [mul_zero] at hmul
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
        (fun _ ↦ zero_le) fun n ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine setLIntegral_mono' (⊤ : Opens _).isOpen.measurableSet fun x _ ↦ ?_
      exact hgj.edist_le_mul (w n x) (f x)
    have htv_eq : ∀ n : ℕ,
        totalVariationOn volume ⊤ (cutoffDyadic N j ∘ w n) =
          ∫⁻ x in (⊤ : Opens (EuclideanSpace ℝ (Fin N))),
            ‖fderiv ℝ (cutoffDyadic N j ∘ w n) x‖ₑ ∂volume := by
      intro n
      refine LocallyLipschitzOn.totalVariationOn_eq_setLIntegral_enorm_fderiv fun x _ ↦ ?_
      obtain ⟨K, t, ht, hK⟩ := ((hw_c1 n).contDiffAt (x := x)).exists_lipschitzOnWith
      exact ⟨L * K, t, mem_nhdsWithin_of_mem_nhds ht, hgj.comp_lipschitzOnWith hK⟩
    have hsc := totalVariationOn_le_liminf (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin N))))
      (.of_forall fun n ↦
        (locallyIntegrable_comp_lipschitz hgj
          (hw_c1 n).continuous.locallyIntegrable).locallyIntegrableOn (⊤ : Set _))
      ((locallyIntegrable_comp_lipschitz hgj hf).locallyIntegrableOn (⊤ : Set _))
      fun K _ _ ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_m
        (fun _ ↦ zero_le) fun n ↦ lintegral_mono_set (subset_univ K)
    simpa only [htv_eq] using hsc
  have hpt_bound : ∀ n : ℕ,
      ∑ m ∈ S, ∫⁻ x in (⊤ : Opens (EuclideanSpace ℝ (Fin N))),
        ‖fderiv ℝ (cutoffDyadic N (intMod4Equiv (m, r)) ∘ w n) x‖ₑ ∂volume ≤
        (L : ℝ≥0∞) * ∫⁻ x in (⊤ : Opens (EuclideanSpace ℝ (Fin N))),
          ‖fderiv ℝ (w n) x‖ₑ ∂volume := by
    intro n
    rw [← setLIntegral_finset_sum_measurable volume S _
          (fun m _ ↦
            (measurable_fderiv ℝ (cutoffDyadic N (intMod4Equiv (m, r)) ∘ w n)).eNorm),
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine setLIntegral_mono' (⊤ : Opens _).isOpen.measurableSet fun x _ ↦ ?_
    let B : ℤ → Set (EuclideanSpace ℝ (Fin N)) := fun m ↦
      {z | (2 : ℝ) ^ (((N : ℤ) - 1) * (intMod4Equiv (m, r) - 1)) < |w n z| ∧
        |w n z| < (2 : ℝ) ^ (((N : ℤ) - 1) * (intMod4Equiv (m, r) + 2))}
    have hB_disj : (S : Set ℤ).PairwiseDisjoint B := by
      intro m₁ _ m₂ _ hm
      rw [Function.onFun, Set.disjoint_left]
      intro z hz1 hz2
      have hstep : ∀ a b : ℤ, a < b →
          (2 : ℝ) ^ (((N : ℤ) - 1) * (intMod4Equiv (a, r) + 2)) ≤
            (2 : ℝ) ^ (((N : ℤ) - 1) * (intMod4Equiv (b, r) - 1)) := by
        intro a b hab
        have hexp : ((N : ℤ) - 1) * (intMod4Equiv (a, r) + 2) ≤
            ((N : ℤ) - 1) * (intMod4Equiv (b, r) - 1) := by
          dsimp [intMod4Equiv]
          exact mul_le_mul_of_nonneg_left (by omega) (by omega)
        exact zpow_le_zpow_right₀ one_le_two hexp
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · exact not_lt_of_ge (hstep m₁ m₂ hlt) (lt_trans hz2.1 hz1.2)
      · exact not_lt_of_ge (hstep m₂ m₁ hgt) (lt_trans hz1.1 hz2.2)
    have hind_sum :
        ∑ m ∈ S, (B m).indicator (fun z ↦ (L : ℝ≥0∞) * ‖fderiv ℝ (w n) z‖ₑ) x =
          (⋃ m ∈ S, B m).indicator (fun z ↦ (L : ℝ≥0∞) * ‖fderiv ℝ (w n) z‖ₑ) x := by
      by_cases hxB : ∃ m ∈ S, x ∈ B m
      · obtain ⟨m₀, hm₀, hxm₀⟩ := hxB
        have hxU : x ∈ ⋃ m ∈ S, B m := mem_biUnion hm₀ hxm₀
        rw [indicator_of_mem hxU, Finset.sum_eq_single m₀]
        · exact indicator_of_mem hxm₀ _
        · intro m hm hmm₀
          exact indicator_of_notMem
            (fun hxm ↦ Set.disjoint_left.1 (hB_disj hm hm₀ hmm₀) hxm hxm₀) _
        · intro hnot; exact absurd hm₀ hnot
      · have hxU : x ∉ ⋃ m ∈ S, B m := by simpa only [mem_iUnion, exists_prop] using hxB
        rw [indicator_of_notMem hxU, Finset.sum_eq_zero]
        intro m hm
        exact indicator_of_notMem (fun hxm ↦ hxB ⟨m, hm, hxm⟩) _
    calc ∑ m ∈ S, ‖fderiv ℝ (cutoffDyadic N (intMod4Equiv (m, r)) ∘ w n) x‖ₑ
        ≤ ∑ m ∈ S, (B m).indicator (fun z ↦ (L : ℝ≥0∞) * ‖fderiv ℝ (w n) z‖ₑ) x :=
          Finset.sum_le_sum fun m _ ↦
            enorm_fderiv_cutoffDyadic_comp_le hN hL (intMod4Equiv (m, r)) (hw_c1 n) x
      _ = (⋃ m ∈ S, B m).indicator (fun z ↦ (L : ℝ≥0∞) * ‖fderiv ℝ (w n) z‖ₑ) x := hind_sum
      _ ≤ (L : ℝ≥0∞) * ‖fderiv ℝ (w n) x‖ₑ := indicator_le_self _ _ x
  have hlim_rhs : Tendsto
      (fun n ↦ (L : ℝ≥0∞) * ∫⁻ x in (⊤ : Opens (EuclideanSpace ℝ (Fin N))),
        ‖fderiv ℝ (w n) x‖ₑ ∂volume)
      atTop (𝓝 ((L : ℝ≥0∞) * totalVariationOn volume ⊤ f)) :=
    ENNReal.Tendsto.const_mul (a := (L : ℝ≥0∞)) hw_tv (.inr ENNReal.coe_ne_top)
  calc ∑ m ∈ S, totalVariationOn volume ⊤ (cutoffDyadic N (intMod4Equiv (m, r)) ∘ f)
      ≤ ∑ m ∈ S, liminf (fun n ↦
          ∫⁻ x in (⊤ : Opens (EuclideanSpace ℝ (Fin N))),
            ‖fderiv ℝ (cutoffDyadic N (intMod4Equiv (m, r)) ∘ w n) x‖ₑ ∂volume) atTop :=
        Finset.sum_le_sum hliminf_each
    _ ≤ liminf (fun n ↦ ∑ m ∈ S,
          ∫⁻ x in (⊤ : Opens (EuclideanSpace ℝ (Fin N))),
            ‖fderiv ℝ (cutoffDyadic N (intMod4Equiv (m, r)) ∘ w n) x‖ₑ ∂volume) atTop :=
        liminf_finset_sum_le_ennreal S _
    _ ≤ liminf (fun n ↦
          (L : ℝ≥0∞) * ∫⁻ x in (⊤ : Opens (EuclideanSpace ℝ (Fin N))),
            ‖fderiv ℝ (w n) x‖ₑ ∂volume) atTop :=
        liminf_le_liminf (.of_forall hpt_bound)
    _ = (L : ℝ≥0∞) * totalVariationOn volume ⊤ f := hlim_rhs.liminf_eq

theorem tsum_totalVariationOn_cutoffDyadic_le {N : ℕ} (hN : 2 ≤ N) {L : ℝ≥0}
    (hL : LipschitzWith L (cutoffBase N)) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : LocallyIntegrable f volume) :
    ∑' j : ℤ, totalVariationOn volume ⊤ (cutoffDyadic N j ∘ f) ≤
      4 * (L : ℝ≥0∞) * totalVariationOn volume ⊤ f := by
  rw [← intMod4Equiv.tsum_eq, tsum_prod', tsum_comm]
  simp only [tsum_fintype]
  calc ∑ r : Fin 4,
        ∑' m : ℤ, totalVariationOn volume ⊤ (cutoffDyadic N (intMod4Equiv (m, r)) ∘ f)
      ≤ ∑ _r : Fin 4, (L : ℝ≥0∞) * totalVariationOn volume ⊤ f := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [tsum_eq_iSup_sum]
        exact iSup_le (sum_totalVariationOn_cutoffDyadic_mod4_le hN hL hf r)
    _ = 4 * (L : ℝ≥0∞) * totalVariationOn volume ⊤ f := by
        simp [mul_assoc]

end FourResidueBound

end Papers.arxiv_2112_02327
