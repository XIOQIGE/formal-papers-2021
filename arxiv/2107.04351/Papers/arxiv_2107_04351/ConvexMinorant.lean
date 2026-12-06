module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank den Hollander, Maarten Markering,
   "Breaking of ensemble equivalence for dense random graphs under a single constraint",
   arXiv:2107.04351, https://arxiv.org/abs/2107.04351, DOI:
   https://doi.org/10.1017/jpr.2022.127. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ConvexEnvelope
public import Papers.arxiv_2107_04351.Variational1D

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Convex Minorant of `J_k` and Coexistence Endpoint Monotonicity

Exact convex envelope `jConvexEnvelope` of `jFun k` on `[0, 1]`, supporting-line characterizations
at all contact points in `[(1 / 2) ^ k, 1)`, and strict monotonicity of the coexistence edge and
subgraph densities `qOne`, `qTwo`, and `tOne` on `(kZero, ∞)`, proved under standard Lean axioms.

## Main declarations

- `jConvexEnvelope`, `jConvexEnvelope_of_le_kZero`, `jConvexEnvelope_of_mem_Ioo`,
  `jConvexEnvelope_of_not_mem_Ioo`
- `jFun_common_tangent_le_and_eq_iff`, `isConvexEnvelopeOn_jConvexEnvelope`,
  `jConvexEnvelope_eq_jFun_of_le_kZero`, `jConvexEnvelope_eq_jFun_iff`,
  `jFun_support_of_jConvexEnvelope_eq`
- `strictAntiOn_qOne`, `strictMonoOn_qTwo`, `strictAntiOn_tOne`
-/

public section

namespace Papers.arxiv_2107_04351

open Set Filter
open scoped Topology

private theorem hk_gt1 {k : ℝ} (hk : kZero < k) : 1 < k := lt_trans kZero_spec.1 hk
private theorem hk_pos {k : ℝ} (hk : kZero < k) : 0 < k := lt_trans zero_lt_one (hk_gt1 hk)
private theorem rpow_k_inv {k u : ℝ} (hk : 0 < k) (hu : 0 ≤ u) : (u ^ k) ^ (1 / k) = u := by
  rw [← Real.rpow_mul hu, mul_one_div_cancel hk.ne', Real.rpow_one]
private theorem rpow_inv_k {k x : ℝ} (hk : 0 < k) (hx : 0 ≤ x) : (x ^ (1 / k)) ^ k = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hk.ne', Real.rpow_one]
private theorem rpow_inv_mem_Ioo {k x : ℝ} (hk : 0 < k) (hx : x ∈ Ioo (0 : ℝ) 1) :
    x ^ (1 / k) ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.rpow_pos_of_pos hx.1 _, Real.rpow_lt_one hx.1.le hx.2 (one_div_pos.mpr hk)⟩
private theorem rpow_inv_mem_Icc {k x : ℝ} (hk : 0 < k) (hx : x ∈ Icc (0 : ℝ) 1) :
    x ^ (1 / k) ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.rpow_nonneg hx.1 _, Real.rpow_le_one hx.1 hx.2 (one_div_pos.mpr hk).le⟩
private theorem thetaHat_mem_lo {k : ℝ} (hk : kZero < k) : thetaHat k ∈ Icc 0 (thetaMax k) :=
  ⟨(thetaHat_pos hk).le, (thetaHat_mem_Ioo hk).2.le⟩
private theorem qOne_mem_Ioo01 {k : ℝ} (hk : kZero < k) : qOne k ∈ Ioo (0 : ℝ) 1 := by
  have hc := qOne_qTwo_chain hk
  exact ⟨by linarith [hc.1],
    by linarith [hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]⟩
private theorem qTwo_pos {k : ℝ} (hk : kZero < k) : 0 < qTwo k := by
  have hc := qOne_qTwo_chain hk; linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]
private theorem tOne_pos {k : ℝ} (hk : kZero < k) : 0 < tOne k :=
  lt_trans (Real.rpow_pos_of_pos (by norm_num) k) (tOne_tTwo_chain hk).1

private theorem lFun_strictMonoOn {θ k : ℝ} (a b : ℝ) (hk : 0 < k) (ha : 0 ≤ a) (hb : b ≤ 1)
    (h : ∀ u ∈ Ioo a b, phiFun k u < θ) : StrictMonoOn (lFun θ k) (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b)
    ((continuousOn_lFun hk θ).mono (Icc_subset_Icc ha hb)) fun u hu ↦ by
      rw [interior_Icc] at hu
      have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha hu.1, lt_of_lt_of_le hu.2 hb⟩
      rw [(hasDerivAt_lFun_factor hk hu01).deriv]
      exact mul_pos (mul_pos hk (Real.rpow_pos_of_pos hu01.1 _)) (sub_pos.mpr (h u hu))

private theorem lFun_strictAntiOn {θ k : ℝ} (a b : ℝ) (hk : 0 < k) (ha : 0 ≤ a) (hb : b ≤ 1)
    (h : ∀ u ∈ Ioo a b, θ < phiFun k u) : StrictAntiOn (lFun θ k) (Icc a b) :=
  strictAntiOn_of_deriv_neg (convex_Icc a b)
    ((continuousOn_lFun hk θ).mono (Icc_subset_Icc ha hb)) fun u hu ↦ by
      rw [interior_Icc] at hu
      have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha hu.1, lt_of_lt_of_le hu.2 hb⟩
      rw [(hasDerivAt_lFun_factor hk hu01).deriv]
      exact mul_neg_of_pos_of_neg (mul_pos hk (Real.rpow_pos_of_pos hu01.1 _))
        (sub_neg.mpr (h u hu))

private theorem lFun_lt_of_peak {θ k a c b u : ℝ} (hc : c ∈ Icc a b)
    (hinc : StrictMonoOn (lFun θ k) (Icc a c)) (hdec : StrictAntiOn (lFun θ k) (Icc c b))
    (hu : u ∈ Icc a b) (hne : u ≠ c) : lFun θ k u < lFun θ k c :=
  (lt_or_gt_of_ne hne).elim (fun h ↦ hinc ⟨hu.1, h.le⟩ ⟨hc.1, le_rfl⟩ h)
    fun h ↦ hdec ⟨le_rfl, hc.2⟩ ⟨h.le, hu.2⟩ h

private theorem isLMax_iff_of_strict {θ k u₀ u : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (hlt : ∀ v ∈ Icc (0 : ℝ) 1, v ≠ u₀ → lFun θ k v < lFun θ k u₀) :
    IsLMax θ k u ↔ u = u₀ := by
  rw [isLMax_def]
  exact ⟨fun hu ↦ by_contra fun hne ↦ not_le.mpr (hlt u hu.1 hne) (hu.2 u₀ hu₀),
    fun h ↦ h ▸ ⟨hu₀, fun v hv ↦ (eq_or_ne v u₀).elim (fun e ↦ e ▸ le_rfl)
      fun hne ↦ (hlt v hv hne).le⟩⟩

/-- Exact convex envelope of `jFun k` on `[0, 1]`. -/
noncomputable def jConvexEnvelope (k x : ℝ) : ℝ := by
  classical exact if k ≤ kZero then jFun k x
    else if x ∈ Ioo (tOne k) (tTwo k) then jFun k (tOne k) + thetaHat k * (x - tOne k)
    else jFun k x

/-- For `k ≤ kZero`, `jConvexEnvelope k x = jFun k x`. -/
theorem jConvexEnvelope_of_le_kZero {k : ℝ} (hk : k ≤ kZero) (x : ℝ) :
    jConvexEnvelope k x = jFun k x := by rw [jConvexEnvelope]; split_ifs; rfl

/-- For `k > kZero` and `x ∈ (tOne k, tTwo k)`, `jConvexEnvelope k x` is the common tangent. -/
theorem jConvexEnvelope_of_mem_Ioo {k x : ℝ} (hk : kZero < k) (hx : x ∈ Ioo (tOne k) (tTwo k)) :
    jConvexEnvelope k x = jFun k (tOne k) + thetaHat k * (x - tOne k) := by
  rw [jConvexEnvelope]; split_ifs <;> [linarith; rfl]

/-- Whenever `x ∉ (tOne k, tTwo k)`, `jConvexEnvelope k x = jFun k x`. -/
theorem jConvexEnvelope_of_not_mem_Ioo {k x : ℝ} (hx : x ∉ Ioo (tOne k) (tTwo k)) :
    jConvexEnvelope k x = jFun k x := by rw [jConvexEnvelope]; split_ifs <;> rfl

private theorem lFun_rpow_inv {θ k x : ℝ} (hk : 0 < k) (hx : 0 ≤ x) :
    lFun θ k (x ^ (1 / k)) = θ * x - jFun k x := by rw [lFun_def, rpow_inv_k hk hx, jFun_def]

/-- Two-point supporting tangent inequality for `k > kZero` on `[0, 1]`, with equality iff
`x = tOne k ∨ x = tTwo k`. -/
theorem jFun_common_tangent_le_and_eq_iff {k x : ℝ} (hk : kZero < k) (hx : x ∈ Icc (0 : ℝ) 1) :
    jFun k (tOne k) + thetaHat k * (x - tOne k) ≤ jFun k x ∧
      (jFun k (tOne k) + thetaHat k * (x - tOne k) = jFun k x ↔ x = tOne k ∨ x = tTwo k) := by
  have hk0 := hk_pos hk
  have hmax : IsLMax (thetaHat k) k (qOne k) :=
    (isLMax_iff_of_eq_thetaHat hk).mpr (Or.inl (qOne_def k))
  have hmax' := (isLMax_def _ _ _).mp hmax
  have hlt1 : lFun (thetaHat k) k (qOne k) = thetaHat k * tOne k - jFun k (tOne k) := by
    rw [lFun_def, ← jFun_rpow hk0 (qOne_mem_Ioo01 hk).1.le, ← tOne_def]
  have hle := hmax'.2 _ (rpow_inv_mem_Icc hk0 hx); rw [lFun_rpow_inv hk0 hx.1, hlt1] at hle
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun h ↦ h.elim (fun h ↦ by rw [h]; ring)
    fun h ↦ by rw [h]; linarith [jFun_common_tangent hk]⟩⟩
  have hu_max : IsLMax (thetaHat k) k (x ^ (1 / k)) :=
    (isLMax_def _ _ _).mpr ⟨rpow_inv_mem_Icc hk0 hx, fun v hv ↦ by
      rw [lFun_rpow_inv hk0 hx.1, show thetaHat k * x - jFun k x =
        lFun (thetaHat k) k (qOne k) by linarith]; exact hmax'.2 v hv⟩
  exact ((isLMax_iff_of_eq_thetaHat hk).mp hu_max).imp
    (fun h1 ↦ by rw [← rpow_inv_k hk0 hx.1, h1, ← qOne_def, tOne_def])
    fun h2 ↦ by rw [← rpow_inv_k hk0 hx.1, h2, ← qTwo_def, tTwo_def]

private theorem jConvexEnvelope_convexComb {k x : ℝ} (hk : kZero < k)
    (hx : x ∈ Ioo (tOne k) (tTwo k)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a * tOne k + b * tTwo k = x ∧
      a * jFun k (tOne k) + b * jFun k (tTwo k) = jConvexEnvelope k x := by
  have hd : 0 < tTwo k - tOne k := sub_pos.mpr (tOne_tTwo_chain hk).2.1
  refine ⟨(tTwo k - x) / (tTwo k - tOne k), (x - tOne k) / (tTwo k - tOne k),
    div_nonneg (sub_nonneg.mpr hx.2.le) hd.le, div_nonneg (sub_nonneg.mpr hx.1.le) hd.le,
    by field_simp [hd.ne']; ring, by field_simp [hd.ne']; ring, ?_⟩
  rw [jConvexEnvelope_of_mem_Ioo hk hx, show jFun k (tTwo k) =
    jFun k (tOne k) + thetaHat k * (tTwo k - tOne k) by linarith [jFun_common_tangent hk]]
  field_simp [hd.ne']; ring

private theorem affine_le_jConvexEnvelope {k c m : ℝ} (hk : kZero < k)
    (hle : ∀ x ∈ Icc (0 : ℝ) 1, c + m * x ≤ jFun k x) :
    ∀ x ∈ Icc (0 : ℝ) 1, c + m * x ≤ jConvexEnvelope k x := by
  have ht := tOne_tTwo_chain hk; intro x hx; by_cases hmem : x ∈ Ioo (tOne k) (tTwo k)
  · obtain ⟨a, b, ha, hb, hab, hxab, hjab⟩ := jConvexEnvelope_convexComb hk hmem
    rw [← hjab, show c + m * x = a * (c + m * tOne k) + b * (c + m * tTwo k) by
      rw [← hxab]; linear_combination -c * hab]
    exact add_le_add (mul_le_mul_of_nonneg_left (hle _ ⟨(tOne_pos hk).le,
      (ht.2.1.trans ht.2.2).le⟩) ha) (mul_le_mul_of_nonneg_left (hle _
      ⟨((tOne_pos hk).trans ht.2.1).le, ht.2.2.le⟩) hb)
  · rw [jConvexEnvelope_of_not_mem_Ioo hmem]; exact hle x hx

private theorem isLMax_iff_phiFun_lt_qOne {k u₀ u : ℝ} (hk : kZero < k)
    (hu₀ : u₀ ∈ Ioo (0 : ℝ) (qOne k)) : IsLMax (phiFun k u₀) k u ↔ u = u₀ := by
  have hc := qOne_qTwo_chain hk; have ha1 := aOne_mem_Ioo hk
  rcases le_or_gt (1 / 2 : ℝ) u₀ with hge | hlt
  · have hm_lt : phiFun k u₀ < thetaHat k := by
      rw [← phiFun_uOneBranch hk (thetaHat_mem_lo hk), ← qOne_def]
      exact strictMonoOn_phiFun_left hk ⟨hu₀.1, hu₀.2.le.trans hc.2.1.le⟩
        ⟨(qOne_mem_Ioo01 hk).1, hc.2.1.le⟩ hu₀.2
    rw [isLMax_iff_of_lt_thetaHat hk (phiFun_nonneg (hk_pos hk)
      ⟨hge, hu₀.2.trans (qOne_mem_Ioo01 hk).2⟩) hm_lt,
      uOneBranch_phiFun hk ⟨hge, hu₀.2.le.trans hc.2.1.le⟩]
  · have hm_neg : phiFun k u₀ < 0 := phiFun_half k ▸ strictMonoOn_phiFun_left hk
      ⟨hu₀.1, hlt.le.trans ha1.1.le⟩ ⟨by norm_num, ha1.1.le⟩ hlt
    exact isLMax_iff_of_strict ⟨hu₀.1.le, by linarith⟩ fun v hv hne ↦ lFun_lt_of_peak
      ⟨hu₀.1.le, by linarith⟩ (lFun_strictMonoOn 0 u₀ (hk_pos hk) le_rfl (by linarith) fun _ h ↦
        strictMonoOn_phiFun_left hk ⟨h.1, h.2.le.trans (hlt.le.trans ha1.1.le)⟩
          ⟨hu₀.1, hlt.le.trans ha1.1.le⟩ h.2)
      (lFun_strictAntiOn u₀ 1 (hk_pos hk) hu₀.1.le le_rfl fun _ h ↦ (le_or_gt _ (1 / 2)).elim
        (fun hvle ↦ strictMonoOn_phiFun_left hk ⟨hu₀.1, hlt.le.trans ha1.1.le⟩
          ⟨hu₀.1.trans h.1, hvle.trans ha1.1.le⟩ h.1)
        fun hvgt ↦ lt_trans hm_neg (phiFun_pos (hk_pos hk) ⟨hvgt, h.2⟩)) hv hne

private theorem isLMax_iff_phiFun_gt_qTwo {k u₀ u : ℝ} (hk : kZero < k)
    (hu₀ : u₀ ∈ Ioo (qTwo k) 1) : IsLMax (phiFun k u₀) k u ↔ u = u₀ := by
  have hc := qOne_qTwo_chain hk
  have hm_gt : thetaHat k < phiFun k u₀ := by
    rw [← phiFun_uTwoBranch hk (thetaHat_mem_Ioo hk).1.le, ← qTwo_def]
    exact strictMonoOn_phiFun_right hk ⟨hc.2.2.2.2.1.le, hc.2.2.2.2.2⟩
      ⟨hc.2.2.2.2.1.le.trans hu₀.1.le, hu₀.2⟩ hu₀.1
  rw [isLMax_iff_of_gt_thetaHat hk hm_gt,
    uTwoBranch_phiFun hk ⟨hc.2.2.2.2.1.le.trans hu₀.1.le, hu₀.2⟩]

private theorem jConvexEnvelope_has_support {k z : ℝ} (hk : kZero < k) (hz : z ∈ Ioo (0 : ℝ) 1) :
    ∃ m : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, jConvexEnvelope k z + m * (x - z) ≤ jConvexEnvelope k x := by
  have hk0 := hk_pos hk; have hinv : 0 < 1 / k := one_div_pos.mpr hk0
  have from_lMax : ∀ {m : ℝ}, IsLMax m k (z ^ (1 / k)) → jConvexEnvelope k z = jFun k z →
      ∀ x ∈ Icc (0 : ℝ) 1, jConvexEnvelope k z + m * (x - z) ≤ jConvexEnvelope k x :=
    fun {m} hmax hzeq x hx ↦ by
      have h := affine_le_jConvexEnvelope hk (c := jFun k z - m * z) (m := m) (fun y hy ↦ by
        have hle := ((isLMax_def _ _ _).mp hmax).2 _ (rpow_inv_mem_Icc hk0 hy)
        rw [lFun_rpow_inv hk0 hy.1, lFun_rpow_inv hk0 hz.1.le] at hle; linarith) x hx
      rw [hzeq]; linarith
  by_cases h1 : z < tOne k
  · exact ⟨phiFun k (z ^ (1 / k)), from_lMax ((isLMax_iff_phiFun_lt_qOne hk
      ⟨Real.rpow_pos_of_pos hz.1 _,
        tOne_rpow_inv hk ▸ Real.rpow_lt_rpow hz.1.le h1 hinv⟩).mpr rfl)
      (jConvexEnvelope_of_not_mem_Ioo fun h ↦ not_lt.mpr h1.le h.1)⟩
  push Not at h1; by_cases h2 : z ≤ tTwo k
  · refine ⟨thetaHat k, fun x hx ↦ ?_⟩
    have hzeq : jConvexEnvelope k z = jFun k (tOne k) + thetaHat k * (z - tOne k) :=
      h1.eq_or_lt.elim (fun h ↦ by
        rw [← h, jConvexEnvelope_of_not_mem_Ioo fun h' ↦ lt_irrefl _ h'.1]; ring) fun h1lt ↦
      h2.eq_or_lt.elim (fun h ↦ by
        rw [h, jConvexEnvelope_of_not_mem_Ioo fun h' ↦ lt_irrefl _ h'.2]
        linarith [jFun_common_tangent hk]) fun h2lt ↦ jConvexEnvelope_of_mem_Ioo hk ⟨h1lt, h2lt⟩
    have h := affine_le_jConvexEnvelope hk (c := jFun k (tOne k) - thetaHat k * tOne k)
      (m := thetaHat k) (fun _ hy ↦ by linarith [(jFun_common_tangent_le_and_eq_iff hk hy).1])
      x hx
    rw [hzeq]; linarith
  push Not at h2; have ht2_pos := (tOne_pos hk).trans (tOne_tTwo_chain hk).2.1
  exact ⟨phiFun k (z ^ (1 / k)), from_lMax ((isLMax_iff_phiFun_gt_qTwo hk
    ⟨tTwo_rpow_inv hk ▸ Real.rpow_lt_rpow ht2_pos.le h2 hinv,
      Real.rpow_lt_one hz.1.le hz.2 hinv⟩).mpr rfl)
    (jConvexEnvelope_of_not_mem_Ioo fun h ↦ not_lt.mpr h2.le h.2)⟩

private theorem convexOn_jConvexEnvelope_of_gt {k : ℝ} (hk : kZero < k) :
    ConvexOn ℝ (Icc 0 1) (jConvexEnvelope k) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  rcases ha.eq_or_lt with rfl | _; · rw [zero_add] at hab; subst hab; simp
  rcases hb.eq_or_lt with rfl | _; · rw [add_zero] at hab; subst hab; simp
  by_cases hxy : x = y; · subst hxy; rw [← add_mul, hab, one_mul, ← add_mul, hab, one_mul]
  set z := a * x + b * y
  have hz0 : 0 < z := hx.1.eq_or_lt.elim (fun h ↦ by nlinarith [lt_of_le_of_ne hy.1 (h ▸ hxy)])
    fun _ ↦ by nlinarith [hy.1]
  have hz1 : z < 1 := hx.2.eq_or_lt.elim
    (fun h ↦ by nlinarith [lt_of_le_of_ne hy.2 (Ne.symm (h ▸ hxy))]) fun _ ↦ by nlinarith [hy.2]
  obtain ⟨m, hm⟩ := jConvexEnvelope_has_support hk ⟨hz0, hz1⟩
  linarith [mul_le_mul_of_nonneg_left (hm x hx) ha, mul_le_mul_of_nonneg_left (hm y hy) hb,
    show a * (jConvexEnvelope k z + m * (x - z)) + b * (jConvexEnvelope k z + m * (y - z)) =
      jConvexEnvelope k z by linear_combination (jConvexEnvelope k z - m * z) * hab]

/-- For `k ≥ 1`, `jConvexEnvelope k` is the exact convex envelope of `jFun k` on `[0, 1]`. -/
theorem isConvexEnvelopeOn_jConvexEnvelope {k : ℝ} (hk : 1 ≤ k) :
    Convex.IsConvexEnvelopeOn (Icc 0 1) (jFun k) (jConvexEnvelope k) := by
  by_cases hle : k ≤ kZero
  · exact (Convex.IsConvexEnvelopeOn.of_convexOn (convexOn_jFun_of_le_kZero hk hle)).congr
      (Set.eqOn_refl _ _) fun x _ ↦ (jConvexEnvelope_of_le_kZero hle x).symm
  push Not at hle; have ht := tOne_tTwo_chain hle
  refine ⟨⟨convexOn_jConvexEnvelope_of_gt hle, fun x hx ↦ ?_⟩, fun h hh x hx ↦ ?_⟩
  · by_cases hmem : x ∈ Ioo (tOne k) (tTwo k)
    · rw [jConvexEnvelope_of_mem_Ioo hle hmem]; exact (jFun_common_tangent_le_and_eq_iff hle hx).1
    · rw [jConvexEnvelope_of_not_mem_Ioo hmem]
  · by_cases hmem : x ∈ Ioo (tOne k) (tTwo k)
    · obtain ⟨a, b, ha, hb, hab, hxab, hjab⟩ := jConvexEnvelope_convexComb hle hmem
      have ht1 : tOne k ∈ Icc (0 : ℝ) 1 := ⟨(tOne_pos hle).le, (ht.2.1.trans ht.2.2).le⟩
      have ht2 : tTwo k ∈ Icc (0 : ℝ) 1 := ⟨((tOne_pos hle).trans ht.2.1).le, ht.2.2.le⟩
      have hconv := hh.1.2 ht1 ht2 ha hb hab; simp only [smul_eq_mul, hxab] at hconv
      rw [← hjab]; exact hconv.trans (add_le_add (mul_le_mul_of_nonneg_left (hh.2 _ ht1) ha)
        (mul_le_mul_of_nonneg_left (hh.2 _ ht2) hb))
    · rw [jConvexEnvelope_of_not_mem_Ioo hmem]; exact hh.2 x hx

/-- For `k ≤ kZero`, `jConvexEnvelope k` agrees with `jFun k` everywhere on `[0, 1]`. -/
theorem jConvexEnvelope_eq_jFun_of_le_kZero {k : ℝ} (hk : k ≤ kZero) :
    ∀ x ∈ Icc 0 1, jConvexEnvelope k x = jFun k x := fun x _ ↦ jConvexEnvelope_of_le_kZero hk x

/-- For `k > kZero` and `x ∈ [0, 1]`, `jConvexEnvelope k x = jFun k x ↔ x ∉ (tOne k, tTwo k)`. -/
theorem jConvexEnvelope_eq_jFun_iff {k x : ℝ} (hk : kZero < k) (hx : x ∈ Icc (0 : ℝ) 1) :
    jConvexEnvelope k x = jFun k x ↔ x ∉ Ioo (tOne k) (tTwo k) := by
  refine ⟨fun heq hmem ↦ ?_, fun hnot ↦ jConvexEnvelope_of_not_mem_Ioo hnot⟩
  rw [jConvexEnvelope_of_mem_Ioo hk hmem] at heq
  exact ((jFun_common_tangent_le_and_eq_iff hk hx).2.mp heq).elim
    (fun h ↦ lt_irrefl _ (h ▸ hmem.1)) fun h ↦ lt_irrefl _ (h ▸ hmem.2)

private theorem isLMax_iff_of_contact {k x₀ u : ℝ} (hk1 : 1 ≤ k)
    (hx₀ : x₀ ∈ Ico ((1 / 2 : ℝ) ^ k) 1) (hconv : jConvexEnvelope k x₀ = jFun k x₀) :
    IsLMax (phiFun k (x₀ ^ (1 / k))) k u ↔ u = x₀ ^ (1 / k) ∨
      (kZero < k ∧ (x₀ = tOne k ∨ x₀ = tTwo k) ∧ (u = qOne k ∨ u = qTwo k)) := by
  have hk0 : 0 < k := by linarith
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) k) hx₀.1
  have hu₀ := rpow_inv_mem_Ioo hk0 ⟨hx₀_pos, hx₀.2⟩
  by_cases hle : k ≤ kZero
  · rw [isLMax_iff_eq_of_le_kZero hk1 hle hu₀]
    exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ absurd h'.1 hle.not_gt⟩
  push Not at hle; have hinv : 0 < 1 / k := one_div_pos.mpr hk0
  have hnot := (jConvexEnvelope_eq_jFun_iff hle ⟨hx₀_pos.le, hx₀.2.le⟩).mp hconv
  rcases le_or_gt x₀ (tOne k) with h1 | h1
  · rcases h1.eq_or_lt with rfl | h1lt
    · rw [tOne_rpow_inv hle, qOne_def, phiFun_uOneBranch hle (thetaHat_mem_lo hle),
        isLMax_iff_of_eq_thetaHat hle, ← qOne_def, ← qTwo_def]; tauto
    · rw [isLMax_iff_phiFun_lt_qOne hle
        ⟨hu₀.1, tOne_rpow_inv hle ▸ Real.rpow_lt_rpow hx₀_pos.le h1lt hinv⟩]
      exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ by
        rcases h'.2.1 with rfl | rfl <;> linarith [(tOne_tTwo_chain hle).2.1]⟩
  · rcases (not_lt.mp fun h2lt ↦ hnot ⟨h1, h2lt⟩).eq_or_lt with rfl | h2lt
    · rw [tTwo_rpow_inv hle, qTwo_def, phiFun_uTwoBranch hle (thetaHat_mem_Ioo hle).1.le,
        isLMax_iff_of_eq_thetaHat hle, ← qOne_def, ← qTwo_def]; tauto
    · rw [isLMax_iff_phiFun_gt_qTwo hle ⟨tTwo_rpow_inv hle ▸
        Real.rpow_lt_rpow ((tOne_pos hle).trans (tOne_tTwo_chain hle).2.1).le h2lt hinv, hu₀.2⟩]
      exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ by
        rcases h'.2.1 with rfl | rfl <;> linarith [(tOne_tTwo_chain hle).2.1]⟩

/-- Supporting-line characterization of `jFun k` at every contact point `x₀ ∈ [(1/2)^k, 1)` where
`jConvexEnvelope k x₀ = jFun k x₀`. -/
theorem jFun_support_of_jConvexEnvelope_eq {k x₀ : ℝ} (hk1 : 1 ≤ k)
    (hx₀ : x₀ ∈ Ico ((1 / 2 : ℝ) ^ k) 1) (hconv : jConvexEnvelope k x₀ = jFun k x₀) :
    0 ≤ phiFun k (x₀ ^ (1 / k)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, jFun k x₀ + phiFun k (x₀ ^ (1 / k)) * (x - x₀) ≤ jFun k x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        jFun k x₀ + phiFun k (x₀ ^ (1 / k)) * (x - x₀) = jFun k x ↔
          x = x₀ ∨ (kZero < k ∧ (x₀ = tOne k ∨ x₀ = tTwo k) ∧ (x = tOne k ∨ x = tTwo k))) := by
  have hk0 : 0 < k := by linarith
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) k) hx₀.1
  set u₀ := x₀ ^ (1 / k); set θ₀ := phiFun k u₀
  have hu₀_ge : 1 / 2 ≤ u₀ := rpow_k_inv hk0 (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸
    Real.rpow_le_rpow (by positivity) hx₀.1 (one_div_pos.mpr hk0).le
  have hmax : IsLMax θ₀ k u₀ := (isLMax_iff_of_contact hk1 hx₀ hconv).mpr (Or.inl rfl)
  refine ⟨phiFun_nonneg hk0 ⟨hu₀_ge, Real.rpow_lt_one hx₀_pos.le hx₀.2 (one_div_pos.mpr hk0)⟩,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hle := ((isLMax_def _ _ _).mp hmax).2 _ (rpow_inv_mem_Icc hk0 hx)
    rw [lFun_rpow_inv hk0 hx.1, lFun_rpow_inv hk0 hx₀_pos.le] at hle; linarith
  · have hmax' := (isLMax_def _ _ _).mp hmax
    have hxm_iff : jFun k x₀ + θ₀ * (x - x₀) = jFun k x ↔ IsLMax θ₀ k (x ^ (1 / k)) :=
      ⟨fun heq ↦ (isLMax_def _ _ _).mpr ⟨rpow_inv_mem_Icc hk0 hx, fun v hv ↦ by
        rw [lFun_rpow_inv hk0 hx.1, show θ₀ * x - jFun k x = lFun θ₀ k u₀ by
          rw [lFun_rpow_inv hk0 hx₀_pos.le]; linarith]; exact hmax'.2 v hv⟩,
       fun hxm ↦ by
        have hxm' := (isLMax_def _ _ _).mp hxm
        have heq := le_antisymm (hmax'.2 _ hxm'.1) (hxm'.2 _ hmax'.1)
        rw [lFun_rpow_inv hk0 hx.1, lFun_rpow_inv hk0 hx₀_pos.le] at heq; linarith⟩
    rw [hxm_iff, isLMax_iff_of_contact hk1 hx₀ hconv]
    refine ⟨fun h ↦ h.imp (fun hu ↦ by rw [← rpow_inv_k hk0 hx.1, hu, rpow_inv_k hk0 hx₀_pos.le])
      fun ⟨hk', hx0t, hu⟩ ↦ ⟨hk', hx0t, hu.imp
        (fun h1 ↦ by rw [← rpow_inv_k hk0 hx.1, h1, tOne_def])
        fun h2 ↦ by rw [← rpow_inv_k hk0 hx.1, h2, tTwo_def]⟩, ?_⟩
    rintro (rfl | ⟨hk', hx0t, rfl | rfl⟩)
    exacts [Or.inl rfl, Or.inr ⟨hk', hx0t, Or.inl (tOne_rpow_inv hk')⟩,
      Or.inr ⟨hk', hx0t, Or.inr (tTwo_rpow_inv hk')⟩]

private theorem qOne_qTwo_strict_step {k k' : ℝ} (hk : kZero < k) (hkk' : k < k') :
    qOne k' < qOne k ∧ qTwo k < qTwo k' := by
  have hk' : kZero < k' := lt_trans hk hkk'; have hk0 := hk_pos hk; have hk'0 := hk_pos hk'
  set α := k / k'; have hα_pos : 0 < α := div_pos hk0 hk'0
  have hα_lt : α < 1 := (div_lt_one hk'0).mpr hkk'
  have hc := qOne_qTwo_chain hk; have ht := tOne_tTwo_chain hk
  have hq1_pos := (qOne_mem_Ioo01 hk).1; have hq2_pos := qTwo_pos hk
  set x₁ := (qOne k) ^ k'; set x₂ := (qTwo k) ^ k'
  have hx₁_pos : 0 < x₁ := Real.rpow_pos_of_pos hq1_pos k'
  have hx₁_lt_x₂ : x₁ < x₂ := Real.rpow_lt_rpow hq1_pos.le
    (by linarith [hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]) hk'0
  have hx₂_lt_one : x₂ < 1 := Real.rpow_lt_one hq2_pos.le hc.2.2.2.2.2 hk'0
  have hx₁_α : x₁ ^ α = tOne k := by
    rw [tOne_def, ← Real.rpow_mul hq1_pos.le, mul_div_cancel₀ _ hk'0.ne']
  have hx₂_α : x₂ ^ α = tTwo k := by
    rw [tTwo_def, ← Real.rpow_mul hq2_pos.le, mul_div_cancel₀ _ hk'0.ne']
  have hj_comp : ∀ y ≥ (0 : ℝ), jFun k' y = jFun k (y ^ α) := fun y hy ↦ by
    rw [jFun_def, jFun_def, ← Real.rpow_mul hy]; congr 2; simp only [α]
    field_simp [hk0.ne', hk'0.ne']
  have hrpow_conc : StrictConcaveOn ℝ (Ici (0 : ℝ)) (fun y : ℝ ↦ y ^ α) :=
    StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα_pos.le) fun a ha b hb hab ↦ by
        rw [interior_Ici] at ha hb; rw [(Real.hasDerivAt_rpow_const (Or.inl ha.ne')).deriv,
          (Real.hasDerivAt_rpow_const (Or.inl hb.ne')).deriv]
        exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg ha hab (sub_neg.mpr hα_lt)) hα_pos
  have hsub : Ioo x₁ x₂ ⊆ Ioo (tOne k') (tTwo k') := fun x hx ↦ by
    have hd : 0 < x₂ - x₁ := sub_pos.mpr hx₁_lt_x₂
    set a := (x₂ - x) / (x₂ - x₁); set b := (x - x₁) / (x₂ - x₁)
    have ha : 0 < a := div_pos (sub_pos.mpr hx.2) hd
    have hb : 0 < b := div_pos (sub_pos.mpr hx.1) hd
    have hab : a + b = 1 := by simp only [a, b]; field_simp [hd.ne']; ring
    have hcomb : a * x₁ + b * x₂ = x := by simp only [a, b]; field_simp [hd.ne']; ring
    have hconc := hrpow_conc.2 hx₁_pos.le (hx₁_pos.trans hx₁_lt_x₂).le hx₁_lt_x₂.ne ha hb hab
    simp only [smul_eq_mul, hcomb, hx₁_α, hx₂_α] at hconc
    have hmid : a * tOne k + b * tTwo k ∈ Ioo (tOne k) (tTwo k) :=
      ⟨by nlinarith [ht.2.1], by nlinarith [ht.2.1]⟩
    have hinv : 0 < 1 / k := one_div_pos.mpr hk0
    have hmid_pos : 0 < a * tOne k + b * tTwo k := (tOne_pos hk).trans hmid.1
    have hj_step1 : jFun k (a * tOne k + b * tTwo k) < jFun k (x ^ α) := by
      have hmid_u : 1 / 2 ≤ (a * tOne k + b * tTwo k) ^ (1 / k) :=
        rpow_k_inv hk0 (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸
          Real.rpow_le_rpow (by positivity) (ht.1.trans hmid.1).le hinv.le
      have hlt := Real.rpow_lt_rpow hmid_pos.le hconc hinv
      have htop := Real.rpow_le_one (hmid_pos.trans hconc).le ((hx₂_α ▸
        Real.rpow_lt_rpow (hx₁_pos.trans hx.1).le hx.2 hα_pos).trans ht.2.2).le hinv.le
      rw [jFun_def, jFun_def]
      exact strictMonoOn_bernoulliEntropy ⟨hmid_u, hlt.le.trans htop⟩
        ⟨hmid_u.trans hlt.le, htop⟩ hlt
    have hj_step2 : a * jFun k (tOne k) + b * jFun k (tTwo k) <
        jFun k (a * tOne k + b * tTwo k) := by
      have htan := jFun_common_tangent_le_and_eq_iff hk ⟨hmid_pos.le, (hmid.2.trans ht.2.2).le⟩
      have hlt' := lt_of_le_of_ne htan.1 fun heq ↦ by
        rcases htan.2.mp heq with h | h <;> linarith [hmid.1, hmid.2]
      linarith [show a * jFun k (tOne k) + b * jFun k (tTwo k) =
        jFun k (tOne k) + thetaHat k * (a * tOne k + b * tTwo k - tOne k) by
          linear_combination b * jFun_common_tangent hk +
            (jFun k (tOne k) - thetaHat k * tOne k) * hab]
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := ⟨(hx₁_pos.trans hx.1).le, (hx.2.trans hx₂_lt_one).le⟩
    have hx1Icc : x₁ ∈ Icc (0 : ℝ) 1 := ⟨hx₁_pos.le, (hx₁_lt_x₂.trans hx₂_lt_one).le⟩
    have hx2Icc : x₂ ∈ Icc (0 : ℝ) 1 := ⟨(hx₁_pos.trans hx₁_lt_x₂).le, hx₂_lt_one.le⟩
    have hconv_k' := isConvexEnvelopeOn_jConvexEnvelope (hk_gt1 hk').le
    have h1 := hconv_k'.1.1.2 hx1Icc hx2Icc ha.le hb.le hab; simp only [smul_eq_mul, hcomb] at h1
    have henv_le := h1.trans (add_le_add (mul_le_mul_of_nonneg_left (hconv_k'.1.2 _ hx1Icc) ha.le)
      (mul_le_mul_of_nonneg_left (hconv_k'.1.2 _ hx2Icc) hb.le))
    rw [hj_comp x₁ hx₁_pos.le, hj_comp x₂ hx2Icc.1, hx₁_α, hx₂_α] at henv_le
    by_contra hnot
    exact (show jConvexEnvelope k' x < jFun k' x by
      rw [hj_comp x hxIcc.1]; linarith).ne ((jConvexEnvelope_eq_jFun_iff hk' hxIcc).mpr hnot)
  have ht1_le : tOne k' ≤ x₁ := not_lt.mp fun hlt ↦ by
    have hm := lt_min hx₁_lt_x₂ hlt; linarith [(hsub (a := (x₁ + min x₂ (tOne k')) / 2)
      ⟨by linarith, by linarith [min_le_left x₂ (tOne k')]⟩).1, min_le_right x₂ (tOne k')]
  have hx2_le : x₂ ≤ tTwo k' := not_lt.mp fun hlt ↦ by
    have hm := max_lt hx₁_lt_x₂ hlt; linarith [(hsub (a := (max x₁ (tTwo k') + x₂) / 2)
      ⟨by linarith [le_max_left x₁ (tTwo k')], by linarith⟩).2, le_max_right x₁ (tTwo k')]
  obtain ⟨c, hcIoo, hcmvt⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ y ^ α)
    (fun y : ℝ ↦ α * y ^ (α - 1)) hx₁_lt_x₂
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα_pos.le)
    fun y hy ↦ Real.hasDerivAt_rpow_const (Or.inl (hx₁_pos.trans hy.1).ne')
  have hd_comp : ∀ {y d : ℝ}, 0 < y → HasDerivAt (jFun k) d (y ^ α) →
      HasDerivAt (jFun k') (d * (α * y ^ (α - 1))) y := fun {y d} hy hd ↦
    (hd.comp y (Real.hasDerivAt_rpow_const (Or.inl hy.ne'))).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hy] with z hz; exact hj_comp z (le_of_lt hz))
  have hj_diff : jFun k' x₂ - jFun k' x₁ = thetaHat k * (x₂ ^ α - x₁ ^ α) := by
    rw [hj_comp x₂ (hx₁_pos.trans hx₁_lt_x₂).le, hj_comp x₁ hx₁_pos.le, hx₁_α, hx₂_α]
    linarith [jFun_common_tangent hk]
  have ht1_lt : tOne k' < x₁ := lt_of_le_of_ne ht1_le fun hEq ↦ by
    have hθ_eq := (hEq ▸ jFun_deriv_tOne hk').unique
      (hd_comp hx₁_pos (hx₁_α.symm ▸ jFun_deriv_tOne hk))
    have htan := (jFun_common_tangent_le_and_eq_iff hk'
      ⟨(hx₁_pos.trans hx₁_lt_x₂).le, hx₂_lt_one.le⟩).1; rw [hEq] at htan
    have hle_s := (le_div_iff₀ (sub_pos.mpr hx₁_lt_x₂)).mpr
      (by linarith : thetaHat k' * (x₂ - x₁) ≤ jFun k' x₂ - jFun k' x₁)
    rw [hj_diff, mul_div_assoc, hθ_eq] at hle_s
    linarith [mul_lt_mul_of_pos_left (hcmvt ▸ mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_neg hx₁_pos hcIoo.1 (sub_neg.mpr hα_lt)) hα_pos) (thetaHat_pos hk)]
  have hx2_lt : x₂ < tTwo k' := lt_of_le_of_ne hx2_le fun hEq ↦ by
    have hθ_eq := (hEq.symm ▸ jFun_deriv_tTwo hk').unique
      (hd_comp (hx₁_pos.trans hx₁_lt_x₂) (hx₂_α.symm ▸ jFun_deriv_tTwo hk))
    have htan := (jFun_common_tangent_le_and_eq_iff hk'
      ⟨hx₁_pos.le, (hx₁_lt_x₂.trans hx₂_lt_one).le⟩).1
    have hge_s := (div_le_iff₀ (sub_pos.mpr hx₁_lt_x₂)).mpr
      (by rw [hEq]; linarith [jFun_common_tangent hk'] :
        jFun k' x₂ - jFun k' x₁ ≤ thetaHat k' * (x₂ - x₁))
    rw [hj_diff, mul_div_assoc, hθ_eq] at hge_s
    linarith [mul_lt_mul_of_pos_left (hcmvt ▸ mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_neg (hx₁_pos.trans hcIoo.1) hcIoo.2 (sub_neg.mpr hα_lt)) hα_pos)
      (thetaHat_pos hk)]
  exact ⟨tOne_rpow_inv hk' ▸ rpow_k_inv hk'0 hq1_pos.le ▸
      Real.rpow_lt_rpow (tOne_pos hk').le ht1_lt (one_div_pos.mpr hk'0),
    tTwo_rpow_inv hk' ▸ rpow_k_inv hk'0 hq2_pos.le ▸
      Real.rpow_lt_rpow (hx₁_pos.trans hx₁_lt_x₂).le hx2_lt (one_div_pos.mpr hk'0)⟩

/-- The lower coexistence edge density `qOne` is strictly decreasing on `(kZero, ∞)`. -/
theorem strictAntiOn_qOne : StrictAntiOn qOne (Ioi kZero) :=
  fun _ hk _ _ hkk' ↦ (qOne_qTwo_strict_step hk hkk').1

/-- The upper coexistence edge density `qTwo` is strictly increasing on `(kZero, ∞)`. -/
theorem strictMonoOn_qTwo : StrictMonoOn qTwo (Ioi kZero) :=
  fun _ hk _ _ hkk' ↦ (qOne_qTwo_strict_step hk hkk').2

/-- The lower coexistence subgraph density `tOne` is strictly decreasing on `(kZero, ∞)`. -/
theorem strictAntiOn_tOne : StrictAntiOn tOne (Ioi kZero) := fun k hk k' hk' hkk' ↦ by
  rw [tOne_def, tOne_def]
  exact lt_trans (Real.rpow_lt_rpow (qOne_mem_Ioo01 hk').1.le (strictAntiOn_qOne hk hk' hkk')
    (hk_pos hk'))
    (Real.rpow_lt_rpow_of_exponent_gt (qOne_mem_Ioo01 hk).1 (qOne_mem_Ioo01 hk).2 hkk')

end Papers.arxiv_2107_04351
