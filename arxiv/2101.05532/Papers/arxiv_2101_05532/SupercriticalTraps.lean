module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Marc R. Roussel, Santiago
   Schnell, Sebastian Walcher, "On the quasi-steady-state approximation in an open
   Michaelis--Menten reaction mechanism", arXiv:2101.05532, https://arxiv.org/abs/2101.05532,
   DOI: https://doi.org/10.3934/math.2021398. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2101_05532.PoincareCharts
public import Papers.arxiv_2101_05532.Qualitative

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2101_05532.SupercriticalConvergence
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Supercritical Saddle Trapping Regions and Asymptotic Limits

Cooperative Southeast and Northwest trapping boxes relative to the hyperbolic saddle
$P_0 = (\widehat{s}, \widehat{c})$ in the supercritical regime ($k_2 e_T < k_0$), proving
global forward exit into the first quadrant and convergence to $P_1$ (SE branch) and global
exit to the antipode $-P_3$ in chart $U_2$ (NW branch).

## Main declarations

* `Papers.arxiv_2101_05532.ReactionRates.supercritical_saddle_data`,
  `Papers.arxiv_2101_05532.ReactionRates.exists_globalForward_of_seTrap`,
  `Papers.arxiv_2101_05532.ReactionRates.tendsto_neg_equatorP3_of_nwTrap`.

## Source correspondence

* `openMM1.tex` §6, Proposition `` and Remark (lines 731--742, 1027--1031).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05532

open Filter Function Matrix Metric ODE Set Topology
open scoped NNReal Topology

namespace ReactionRates

/-! ### 3. Saddle $P_0$ Trapping Regions, Forward Global Existence, and Chart $U_2$ Limit -/

lemma supercritical_saddle_data {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) :
    0 < r.k1 ∧ 0 < r.k2 ∧ 0 < r.k0 ∧ 0 < r.km1 + r.k2 ∧
      r.stationaryPt.1 < 0 ∧ r.eT < r.stationaryPt.2 ∧ r.field r.stationaryPt = 0 ∧
      r.k1 * r.stationaryPt.1 + r.km1 + r.k2 ≤ 0 ∧ r.k1 * r.stationaryPt.1 + r.km1 ≤ -r.k2 ∧
      (∀ s c, r.sDot s c = (r.k1 * r.stationaryPt.1 + r.km1) * (c - r.stationaryPt.2) -
        r.k1 * (r.eT - c) * (s - r.stationaryPt.1)) ∧
      (∀ s c, r.cDot s c = -(r.k1 * r.stationaryPt.1 + r.km1 + r.k2) * (c - r.stationaryPt.2) -
        r.k1 * (c - r.eT) * (s - r.stationaryPt.1)) := by
  obtain ⟨_, heT_nn, hk1_nn, hk2_nn, hkm1_nn⟩ := isNonneg_iff.mp hr
  obtain ⟨hk1_ne, hk2_ne, hcap_ne⟩ := isGeneric_iff.mp hgen
  have hk1 : 0 < r.k1 := lt_of_le_of_ne hk1_nn hk1_ne.symm
  have hk2 : 0 < r.k2 := lt_of_le_of_ne hk2_nn hk2_ne.symm
  have hk0 : 0 < r.k0 := lt_of_le_of_lt (mul_nonneg hk2_nn heT_nn) hcap
  have hsum : 0 < r.km1 + r.k2 := by linarith
  have hs_neg : r.stationaryPt.1 < 0 := by
    rw [stationaryPt_fst]
    exact div_neg_of_pos_of_neg (mul_pos hsum hk0) (mul_neg_of_pos_of_neg hk1 (sub_neg.mpr hcap))
  have hc_gt : r.eT < r.stationaryPt.2 := by rw [stationaryPt_snd, lt_div_iff₀ hk2]; linarith
  have hf0 : r.field r.stationaryPt = 0 := by
    rw [← mem_stationarySet_iff_field, r.stationarySet_eq_singleton_of_isGeneric hgen]; simp
  have hsc0 := mem_stationarySet_iff.mp (mem_stationarySet_iff_field.mpr hf0)
  have hle_b2 : r.k1 * r.stationaryPt.1 + r.km1 + r.k2 ≤ 0 := by
    have hid : r.k1 * r.stationaryPt.1 + r.km1 + r.k2 =
        -(r.km1 + r.k2) * r.k2 * r.eT / (r.k0 - r.k2 * r.eT) := by
      rw [stationaryPt_fst]; field_simp [hk1_ne, hcap_ne, (sub_pos.mpr hcap).ne']; ring
    rw [hid]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_nonneg hk2_nn heT_nn])
      (sub_pos.mpr hcap).le
  exact ⟨hk1, hk2, hk0, hsum, hs_neg, hc_gt, hf0, hle_b2, by linarith,
    fun s c ↦ by simp only [sDot_apply] at hsc0 ⊢; linarith,
    fun s c ↦ by simp only [cDot_apply] at hsc0 ⊢; linarith⟩

private lemma hasDerivAt_scaled_coords {r : ReactionRates} {w : ℝ → ℝ} {y : ℝ → ℝ × ℝ} {t : ℝ}
    (hy : HasDerivAt y (w t • r.field (y t)) t) :
    HasDerivAt (fun u ↦ (y u).1) (w t * r.sDot (y t).1 (y t).2) t ∧
      HasDerivAt (fun u ↦ (y u).2) (w t * r.cDot (y t).1 (y t).2) t := by
  rw [field_apply] at hy
  exact ⟨((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hy).congr_deriv rfl,
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hy).congr_deriv rfl⟩

private lemma exists_coord_bound {T : ℝ} {y : ℝ → ℝ × ℝ} (hy : ContinuousOn y (Icc 0 T)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioo 0 T, |(y t).1| ≤ M ∧ |(y t).2| ≤ M := by
  obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  refine ⟨|My|, abs_nonneg My, fun t ht ↦ ?_⟩
  have hy1 := (hMy t (Ioo_subset_Icc_self ht)).trans (le_abs_self My)
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hy1
  exact ⟨(le_max_left _ _).trans hy1, (le_max_right _ _).trans hy1⟩

private lemma mem_seTrap_of_sol {r : ReactionRates} (hr : r.IsNonneg) (hgen : r.IsGeneric)
    (hcap : r.k2 * r.eT < r.k0) {c₁ : ℝ} (hc₁_gt : r.eT < c₁) (hc₁_lt : c₁ < r.stationaryPt.2)
    {T : ℝ} {y : ℝ → ℝ × ℝ} (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_d : ∀ t ∈ Ioo 0 T, HasDerivAt y (r.field (y t)) t)
    (hy0 : r.stationaryPt.1 ≤ (y 0).1 ∧ (y 0).2 ≤ c₁) :
    ∀ t ∈ Icc 0 T, r.stationaryPt.1 ≤ (y t).1 ∧ (y t).2 ≤ c₁ := by
  obtain ⟨hk1, _, _, _, _, _, _, hb2_le, hb1_le, hs_id, hc_id⟩ :=
    supercritical_saddle_data hr hgen hcap
  obtain ⟨My, hMy_nn, hy_bd⟩ := exists_coord_bound hy_cont
  let M : ℝ := |r.eT| + My + 1; set b₁ := -(r.k1 * r.stationaryPt.1 + r.km1)
  set b₂ := -(r.k1 * r.stationaryPt.1 + r.km1 + r.k2)
  have hb1_nn : 0 ≤ b₁ := by dsimp [b₁]; linarith
  have hb2_nn : 0 ≤ b₂ := by dsimp [b₂]; linarith
  have hM_nn : 0 ≤ r.k1 * M := mul_nonneg hk1.le (by dsimp [M]; positivity)
  have hquad := nonneg_quadrant_of_deriv_ge hM_nn hb1_nn hb2_nn hM_nn (w := fun _ ↦ 1)
    (u₁ := fun t ↦ (y t).1 - r.stationaryPt.1) (u₂ := fun t ↦ c₁ - (y t).2)
    (v₁ := fun t ↦ r.sDot (y t).1 (y t).2) (v₂ := fun t ↦ -r.cDot (y t).1 (y t).2)
    continuousOn_const (fun _ _ ↦ zero_le_one)
    ((ContinuousOn.fst hy_cont).sub continuousOn_const)
    (continuousOn_const.sub (ContinuousOn.snd hy_cont))
    (sub_nonneg.mpr hy0.1) (sub_nonneg.mpr hy0.2)
    (fun t ht ↦ ((hasDerivAt_scaled_coords (w := fun _ ↦ 1)
      (by simpa using hy_d t ht)).1).sub_const _)
    (fun t ht ↦ ((hasDerivAt_const t c₁).fun_sub (hasDerivAt_scaled_coords (w := fun _ ↦ 1)
      (by simpa using hy_d t ht)).2).congr_deriv (by ring))
    (fun t ht (hu1 : (y t).1 - r.stationaryPt.1 ≤ 0) ↦ by
      have hid : r.sDot (y t).1 (y t).2 = b₁ * (r.stationaryPt.2 - c₁) + b₁ * (c₁ - (y t).2) +
          r.k1 * (r.eT - (y t).2) * (-((y t).1 - r.stationaryPt.1)) := by
        rw [hs_id]; dsimp [b₁]; ring
      have hec : -M ≤ r.eT - (y t).2 := by
        dsimp [M]; linarith [neg_abs_le r.eT, (abs_le.mp (hy_bd t ht).2).2]
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hec hk1.le)
        (show 0 ≤ -((y t).1 - r.stationaryPt.1) by linarith)
      rw [hid]; linarith [mul_nonneg hb1_nn (sub_nonneg.mpr hc₁_lt.le),
        mul_le_mul_of_nonneg_left (min_le_left (c₁ - (y t).2) 0) hb1_nn,
        show r.k1 * -M * -((y t).1 - r.stationaryPt.1) =
          r.k1 * M * ((y t).1 - r.stationaryPt.1) by ring])
    (fun t ht (hu2 : c₁ - (y t).2 ≤ 0) ↦ by
      have hid : -(r.cDot (y t).1 (y t).2) = b₂ * (r.stationaryPt.2 - c₁) + b₂ * (c₁ - (y t).2) +
          r.k1 * ((y t).2 - r.eT) * ((y t).1 - r.stationaryPt.1) := by
        rw [hc_id]; dsimp [b₂]; ring
      have hce_le : (y t).2 - r.eT ≤ M := by
        dsimp [M]; linarith [neg_abs_le r.eT, (abs_le.mp (hy_bd t ht).2).2]
      have hcross := (mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hce_le hk1.le)
        (min_le_right ((y t).1 - r.stationaryPt.1) 0)).trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg hk1.le (by linarith)))
      rw [hid]; linarith [mul_nonneg hb2_nn (sub_nonneg.mpr hc₁_lt.le)])
  exact fun t ht ↦ ⟨sub_nonneg.mp (hquad t ht).1, sub_nonneg.mp (hquad t ht).2⟩

private lemma mem_nwTrap_of_scaled {r : ReactionRates} (hr : r.IsNonneg) (hgen : r.IsGeneric)
    (hcap : r.k2 * r.eT < r.k0) {s₁ c₂ : ℝ} (hs₁ : s₁ ≤ r.stationaryPt.1)
    (hc₂ : r.stationaryPt.2 ≤ c₂) {T : ℝ} {w : ℝ → ℝ} {y : ℝ → ℝ × ℝ}
    (hw_cont : ContinuousOn w (Icc 0 T)) (hw_nn : ∀ t ∈ Icc 0 T, 0 ≤ w t)
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_d : ∀ t ∈ Ioo 0 T, HasDerivAt y (w t • r.field (y t)) t)
    (hy0 : (y 0).1 ≤ s₁ ∧ c₂ ≤ (y 0).2) : ∀ t ∈ Icc 0 T, (y t).1 ≤ s₁ ∧ c₂ ≤ (y t).2 := by
  obtain ⟨hk1, _, _, _, _, hc_gt, _, hb2_le, hb1_le, hs_id, hc_id⟩ :=
    supercritical_saddle_data hr hgen hcap
  obtain ⟨My, hMy_nn, hy_bd⟩ := exists_coord_bound hy_cont
  let M : ℝ := |r.eT| + |c₂| + |r.stationaryPt.1| + My + 1
  set b₁s := -(r.k1 * s₁ + r.km1); set b₂ := -(r.k1 * r.stationaryPt.1 + r.km1 + r.k2)
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hbs1 : 0 < b₁s := by dsimp [b₁s]; nlinarith
  have hb2_nn : 0 ≤ b₂ := by dsimp [b₂]; linarith
  have hce2 : 0 ≤ c₂ - r.eT := by linarith
  have hquad := nonneg_quadrant_of_deriv_ge (mul_nonneg hk1.le hM_nn) hbs1.le
    (add_nonneg hb2_nn (mul_nonneg hk1.le hM_nn)) (mul_nonneg hk1.le hce2) (w := w)
    (u₁ := fun t ↦ s₁ - (y t).1) (u₂ := fun t ↦ (y t).2 - c₂)
    (v₁ := fun t ↦ -r.sDot (y t).1 (y t).2) (v₂ := fun t ↦ r.cDot (y t).1 (y t).2) hw_cont hw_nn
    (continuousOn_const.sub (ContinuousOn.fst hy_cont))
    ((ContinuousOn.snd hy_cont).sub continuousOn_const)
    (sub_nonneg.mpr hy0.1) (sub_nonneg.mpr hy0.2)
    (fun t ht ↦ ((hasDerivAt_const t s₁).fun_sub
      (hasDerivAt_scaled_coords (hy_d t ht)).1).congr_deriv (by ring))
    (fun t ht ↦ (hasDerivAt_scaled_coords (hy_d t ht)).2.sub_const _)
    (fun t ht (hu1 : s₁ - (y t).1 ≤ 0) ↦ by
      have hid : -(r.sDot (y t).1 (y t).2) =
          (-(r.k1 * r.stationaryPt.1 + r.km1)) * (c₂ - r.stationaryPt.2) +
            r.k1 * (c₂ - r.eT) * (r.stationaryPt.1 - s₁) + b₁s * ((y t).2 - c₂) +
            r.k1 * (r.eT - (y t).2) * (-(s₁ - (y t).1)) := by rw [hs_id]; dsimp [b₁s]; ring
      have hc0 := add_nonneg
        (mul_nonneg (by linarith : 0 ≤ -(r.k1 * r.stationaryPt.1 + r.km1)) (sub_nonneg.mpr hc₂))
        (mul_nonneg (mul_nonneg hk1.le hce2) (sub_nonneg.mpr hs₁))
      have hec : -M ≤ r.eT - (y t).2 := by
        dsimp [M]; linarith [neg_abs_le r.eT, (abs_le.mp (hy_bd t ht).2).2, abs_nonneg c₂,
          abs_nonneg r.stationaryPt.1]
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hec hk1.le)
        (show 0 ≤ -(s₁ - (y t).1) by linarith)
      rw [hid]; linarith [mul_le_mul_of_nonneg_left (min_le_left ((y t).2 - c₂) 0) hbs1.le,
        show r.k1 * -M * -(s₁ - (y t).1) = r.k1 * M * (s₁ - (y t).1) by ring])
    (fun t ht (hu2 : (y t).2 - c₂ ≤ 0) ↦ by
      have hid : r.cDot (y t).1 (y t).2 = b₂ * (c₂ - r.stationaryPt.2) +
          r.k1 * (c₂ - r.eT) * (r.stationaryPt.1 - s₁) + r.k1 * (c₂ - r.eT) * (s₁ - (y t).1) +
          (b₂ - r.k1 * ((y t).1 - r.stationaryPt.1)) * ((y t).2 - c₂) := by
        rw [hc_id]; dsimp [b₂]; ring
      have hc0 := add_nonneg (mul_nonneg hb2_nn (sub_nonneg.mpr hc₂))
        (mul_nonneg (mul_nonneg hk1.le hce2) (sub_nonneg.mpr hs₁))
      have hbd : -((y t).1 - r.stationaryPt.1) ≤ M := by
        dsimp [M]; linarith [(abs_le.mp (hy_bd t ht).1).1, le_abs_self r.stationaryPt.1,
          abs_nonneg r.eT, abs_nonneg c₂]
      have h1 := mul_le_mul_of_nonpos_right (show b₂ - r.k1 * ((y t).1 - r.stationaryPt.1) ≤
        b₂ + r.k1 * M by linarith [mul_le_mul_of_nonneg_left hbd hk1.le]) hu2
      rw [hid]; linarith [mul_le_mul_of_nonneg_left (min_le_left (s₁ - (y t).1) 0)
        (mul_nonneg hk1.le hce2)])
  exact fun t ht ↦ ⟨sub_nonneg.mp (hquad t ht).1, sub_nonneg.mp (hquad t ht).2⟩

lemma exists_globalForward_of_seTrap {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) {x₀ : ℝ × ℝ}
    (hs₀ : r.stationaryPt.1 ≤ x₀.1) (hc₀_gt : r.eT < x₀.2) (hc₀_lt : x₀.2 < r.stationaryPt.2) :
    ∃ x : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol r.field univ x₀ x ∧
      Tendsto (fun t ↦ (x t).1) atTop atTop ∧ Tendsto (fun t ↦ (x t).2) atTop (𝓝 r.eT) ∧
      Tendsto (fun t ↦ liftUpperHemisphere (x t)) atTop (𝓝 equatorP1) := by
  obtain ⟨hk1, hk2, _, _, _, _, _, hb2_le, _, _, hc_id⟩ := supercritical_saddle_data hr hgen hcap
  obtain ⟨_, heT_nn, _, _, _⟩ := isNonneg_iff.mp hr
  have hc₀_pos : 0 < x₀.2 := lt_of_le_of_lt heT_nn hc₀_gt
  have hc_hat_pos : 0 < r.stationaryPt.2 := hc₀_pos.trans hc₀_lt
  set b₂ := -(r.k1 * r.stationaryPt.1 + r.km1 + r.k2)
  have hb2_nn : 0 ≤ b₂ := by dsimp [b₂]; linarith
  have hex_glob : ∃ x : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol r.field univ x₀ x := by
    rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ r.locallyLipschitzOn_field
      (mem_univ x₀) with ⟨x, hx, _⟩ | ⟨Tmax, hTmax, x, _, hxIco, _, hexit⟩
    · exact ⟨x, hx⟩
    · exfalso
      let Clow : ℝ := r.stationaryPt.2 * Real.exp (b₂ * Tmax)
      let Smax : ℝ := x₀.1 + x₀.2 + (r.k0 + r.k2 * Clow) * Tmax + Clow + 1
      let Kset : Set (ℝ × ℝ) := Icc r.stationaryPt.1 Smax ×ˢ Icc (-Clow) x₀.2
      have hstay : ∀ t ∈ Ico 0 Tmax, x t ∈ Kset := fun t ht ↦ by
        have hloc := hxIco.restrict_Icc ht.1 ht.2
        have hse := mem_seTrap_of_sol hr hgen hcap hc₀_gt hc₀_lt hloc.continuousOn
          (fun u hu ↦ hloc.hasDerivAt hu) (by rw [hloc.apply_zero]; exact ⟨hs₀, le_rfl⟩)
        let h : ℝ → ℝ := fun τ ↦ ((x τ).2 - r.stationaryPt.2) * Real.exp (-b₂ * τ)
        have hprod : ∀ τ, (x τ).2 - r.stationaryPt.2 = h τ * Real.exp (b₂ * τ) := fun τ ↦ by
          dsimp [h]; rw [mul_assoc, ← Real.exp_add]; simp
        have hh_d : ∀ τ ∈ Icc 0 t, HasDerivWithinAt h
            (r.k1 * (r.eT - (x τ).2) * ((x τ).1 - r.stationaryPt.1) * Real.exp (-b₂ * τ))
            (Icc 0 t) τ := fun τ hτ ↦ by
          have hd := hloc.hasDerivWithinAt hτ; rw [field_apply] at hd
          have hc' := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ
            hd).sub_const r.stationaryPt.2
          have hexp' : HasDerivAt (fun s ↦ Real.exp (-b₂ * s)) (-b₂ * Real.exp (-b₂ * τ)) τ := by
            simpa [mul_comm] using ((hasDerivAt_id' τ).const_mul (-b₂)).exp
          exact (hc'.mul hexp'.hasDerivWithinAt).congr_deriv
            (by dsimp; rw [hc_id]; dsimp [b₂]; ring)
        have hV : ∀ u ∈ Icc 0 t, -Clow ≤ (x u).2 := fun u hu ↦ by
          have hhu : -r.stationaryPt.2 ≤ h u := ge_on_Icc_of_deriv_nonneg_below
            (fun τ hτ ↦ (hh_d τ ⟨hτ.1, hτ.2.trans hu.2⟩).mono (Icc_subset_Icc_right hu.2))
            (by simp [h, hloc.apply_zero, hc₀_pos.le])
            (fun τ hτ hle ↦ by
              have hτ' : τ ∈ Icc 0 t := ⟨hτ.1.le, hτ.2.le.trans hu.2⟩
              have hc_np : (x τ).2 ≤ 0 := by
                have hexp_ge := Real.one_le_exp (mul_nonneg hb2_nn hτ.1.le)
                have := mul_le_mul_of_nonpos_left hexp_ge
                  (hle.trans (neg_nonpos.mpr hc_hat_pos.le))
                linarith [hprod τ]
              exact mul_nonneg (mul_nonneg (mul_nonneg hk1.le (by linarith))
                (sub_nonneg.mpr (hse τ hτ').1)) (Real.exp_pos _).le) hu.1
          have h1 := mul_le_mul_of_nonneg_right hhu (Real.exp_pos (b₂ * u)).le
          have h2 := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hu.2.trans ht.2.le) hb2_nn))
            hc_hat_pos.le
          change -(r.stationaryPt.2 * Real.exp (b₂ * Tmax)) ≤ (x u).2; linarith [hprod u]
        have hsum_le := linear_lower_on_Icc ht.1 (f := fun τ ↦ -((x τ).1 + (x τ).2))
          (f' := fun τ ↦ -(r.k0 - r.k2 * (x τ).2)) (η := -(r.k0 + r.k2 * Clow))
          (fun u hu ↦ by
            have hd := hloc.hasDerivWithinAt hu; rw [field_apply] at hd
            have hs' := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u hd
            have hc' := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u hd
            exact ((hs'.add hc').congr_deriv (r.sDot_add_cDot _ _)).fun_neg)
          (fun u hu ↦ by nlinarith [hV u hu])
        rw [hloc.apply_zero, sub_zero] at hsum_le; have hse_t := hse t ⟨ht.1, le_rfl⟩
        have hmul_t := mul_le_mul_of_nonneg_left ht.2.le (by positivity : 0 ≤ r.k0 + r.k2 * Clow)
        exact ⟨⟨hse_t.1, by dsimp [Smax]; linarith [hV t ⟨ht.1, le_rfl⟩]⟩,
          ⟨hV t ⟨ht.1, le_rfl⟩, hse_t.2⟩⟩
      obtain ⟨t, ht, hnot⟩ := hexit Kset (isCompact_Icc.prod isCompact_Icc) (subset_univ _)
      exact hnot t ⟨le_rfl, ht.2⟩ (hstay t ht)
  obtain ⟨x, hx⟩ := hex_glob
  have hse_all : ∀ t ≥ 0, r.stationaryPt.1 ≤ (x t).1 ∧ (x t).2 ≤ x₀.2 := fun t ht ↦ by
    have hloc := hx.restrict_Icc ht
    exact mem_seTrap_of_sol hr hgen hcap hc₀_gt hc₀_lt hloc.continuousOn
      (fun u hu ↦ hloc.hasDerivAt hu) (by rw [hloc.apply_zero]; exact ⟨hs₀, le_rfl⟩)
      t ⟨ht, le_rfl⟩
  have hsum_pos : 0 < r.k0 - r.k2 * x₀.2 := by
    have h := hc₀_lt; rw [stationaryPt_snd, lt_div_iff₀ hk2] at h; linarith
  have hs_top : Tendsto (fun t ↦ (x t).1) atTop atTop :=
    tendsto_fst_atTop_of_snd_le hx le_rfl hsum_pos fun u hu ↦
      ⟨(hse_all u hu).2, by nlinarith [(hse_all u hu).2]⟩
  obtain ⟨T₁, hT₁⟩ :=
    eventually_atTop.mp ((eventually_ge_atTop 0).and (hs_top.eventually_ge_atTop 1))
  have hT₁0 : 0 ≤ T₁ := (hT₁ T₁ le_rfl).1
  obtain ⟨T₂, hT₂, hxT₂⟩ : ∃ T₂ ≥ T₁, x T₂ ∈ firstQuadrant := by
    rcases eq_or_lt_of_le heT_nn with heT0 | heT
    · have heT0' : r.eT = 0 := heT0.symm
      let g : ℝ → ℝ := fun u ↦ -(r.k1 * (x u).1 + r.km1 + r.k2)
      have hg_cont : ContinuousOn g (Ici 0) :=
        (((continuousOn_const.mul (ContinuousOn.fst hx.continuousOn)).add continuousOn_const).add
          continuousOn_const).neg
      have hc_lin : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ ↦ (x τ).2) (g u • (x u).2)
          (Ici 0) u := fun u hu ↦ (hasDerivWithinAt_coords_Ici hx hu).2.congr_deriv
            (by simp only [cDot_apply, heT0', g, smul_eq_mul]; ring)
      have heq := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici hg_cont
        hc_lin (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT₁0)
      have hc_pos : 0 < (x T₁).2 := by
        rw [heq, hx.apply_zero, smul_eq_mul]; exact mul_pos (Real.exp_pos _) hc₀_pos
      exact ⟨T₁, le_rfl, mem_firstQuadrant_iff.mpr ⟨by linarith [(hT₁ T₁ le_rfl).2], hc_pos.le⟩⟩
    · have hc_d : ∀ t ∈ Ici T₁, HasDerivWithinAt (fun u ↦ (x u).2) (r.cDot (x t).1 (x t).2)
          (Ici T₁) t := fun t ht ↦
        ((hasDerivWithinAt_coords_Ici hx (hT₁0.trans ht)).2).mono (Ici_subset_Ici.mpr hT₁0)
      obtain ⟨T₂, hT₂, hc_ge0⟩ := eventually_ge_of_deriv_ge_pos (L := 0) (mul_pos hk1 heT) hc_d
        fun t ht hle ↦ by
          have hs1 : 1 ≤ (x t).1 := (hT₁ t ht).2; rw [cDot_apply]
          have := mul_le_mul_of_nonneg_left (show r.eT ≤ r.eT - (x t).2 by linarith) hk1.le
          nlinarith [mul_pos hk1 heT]
      exact ⟨T₂, hT₂, mem_firstQuadrant_iff.mpr ⟨by linarith [(hT₁ T₂ hT₂).2], hc_ge0 T₂ le_rfl⟩⟩
  have hshift : ODE.IsGlobalForwardODESol r.field univ (x T₂) (fun u ↦ x (u + T₂)) := by
    simpa [zero_add] using hx.shift (hT₁0.trans hT₂)
  obtain ⟨_, hc_sh, hP1_sh⟩ :=
    r.tendsto_equatorP1_of_supercritical_firstQuadrant hr hgen hcap hxT₂ hshift
  have hsub_top : Tendsto (fun t : ℝ ↦ t - T₂) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  exact ⟨x, hx, hs_top, (hc_sh.comp hsub_top).congr (fun t ↦ by simp [sub_add_cancel]),
    (hP1_sh.comp hsub_top).congr (fun t ↦ by simp [sub_add_cancel])⟩

lemma tendsto_neg_equatorP3_of_nwTrap {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ σ : ℝ, HasDerivAt γ (r.sphereField (γ σ)) σ) (hS : ∀ σ : ℝ, γ σ ∈ poincareSphere)
    (hpos2 : ∀ σ : ℝ, 0 < γ σ 2) (hs0 : (centralProj (γ 0)).1 < r.stationaryPt.1)
    (hc0 : r.stationaryPt.2 < (centralProj (γ 0)).2) :
    (∀ σ ≥ 0, γ σ 0 < 0 ∧ 0 < γ σ 1) ∧ Tendsto γ atTop (𝓝 (-equatorP3)) := by
  obtain ⟨hk1, hk2, _, _, hs_neg, hc_gt, _, hb2_le, _, _, hc_id⟩ :=
    supercritical_saddle_data hr hgen hcap
  obtain ⟨_, heT_nn, _, _, _⟩ := isNonneg_iff.mp hr
  set s₁ := (centralProj (γ 0)).1; set c₂ := (centralProj (γ 0)).2
  have hc₂_gt_eT : r.eT < c₂ := hc_gt.trans hc0
  have hc₂_pos : 0 < c₂ := heT_nn.trans_lt hc₂_gt_eT
  have hs₁_neg : 0 < -s₁ := neg_pos.mpr (hs0.trans hs_neg)
  let y : ℝ → ℝ × ℝ := fun σ ↦ centralProj (γ σ)
  have hy_d : ∀ σ : ℝ, HasDerivAt y ((γ σ 2) • r.field (y σ)) σ := fun σ ↦
    (r.hasDerivWithinAt_centralProj_of_sphereField (fun s _ ↦ hS s) (fun s _ ↦ (hpos2 s).ne')
      (fun s _ ↦ (hγ s).hasDerivWithinAt) (mem_univ σ)).hasDerivAt univ_mem
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun s ↦ (hγ s).continuousAt
  have hnw : ∀ σ ≥ 0, (y σ).1 ≤ s₁ ∧ c₂ ≤ (y σ).2 := fun σ hσ ↦
    mem_nwTrap_of_scaled hr hgen hcap hs0.le hc0.le
      (((EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp hγ_cont).continuousOn)
      (fun u _ ↦ (hpos2 u).le)
      (continuous_iff_continuousAt.mpr (fun u ↦ (hy_d u).continuousAt) |>.continuousOn)
      (fun u _ ↦ hy_d u) ⟨le_rfl, le_rfl⟩ σ ⟨hσ, le_rfl⟩
  have hsign : ∀ σ ≥ 0, γ σ 0 < 0 ∧ 0 < γ σ 1 := fun σ hσ ↦ by
    have h := hnw σ hσ; dsimp [y] at h; rw [centralProj_fst, centralProj_snd] at h
    have hlt0 : γ σ 0 / γ σ 2 < 0 := h.1.trans_lt (hs0.trans hs_neg)
    have hgt0 : 0 < γ σ 1 / γ σ 2 := hc₂_pos.trans_le h.2
    rw [div_lt_iff₀ (hpos2 σ), zero_mul] at hlt0; rw [lt_div_iff₀ (hpos2 σ), zero_mul] at hgt0
    exact ⟨hlt0, hgt0⟩
  have hy2_d : ∀ σ ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ (y s).2) (γ σ 2 * r.cDot (y σ).1 (y σ).2) (Ici 0) σ :=
    fun σ _ ↦ (hasDerivAt_scaled_coords (w := fun s ↦ γ s 2) (hy_d σ)).2.hasDerivWithinAt
  let K_c : ℝ := r.k1 * (c₂ - r.eT) * ((r.stationaryPt.1 - s₁) / (-s₁))
  have hK_c : 0 < K_c :=
    mul_pos (mul_pos hk1 (sub_pos.mpr hc₂_gt_eT)) (div_pos (sub_pos.mpr hs0) hs₁_neg)
  have hcDot_lb : ∀ σ ≥ 0, K_c * (-(y σ).1) ≤ r.cDot (y σ).1 (y σ).2 := fun σ hσ ↦ by
    obtain ⟨hys, hyc⟩ := hnw σ hσ; rw [hc_id]
    have h1 : 0 ≤ -(r.k1 * r.stationaryPt.1 + r.km1 + r.k2) * ((y σ).2 - r.stationaryPt.2) :=
      mul_nonneg (by linarith) (by linarith)
    have hs_rat : (r.stationaryPt.1 - s₁) / (-s₁) * (-(y σ).1) ≤ r.stationaryPt.1 - (y σ).1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hs₁_neg]; nlinarith
    have h2 := mul_le_mul (show c₂ - r.eT ≤ (y σ).2 - r.eT by linarith) hs_rat
      (mul_nonneg (div_pos (sub_pos.mpr hs0) hs₁_neg).le (by linarith)) (by linarith)
    dsimp [K_c]; linarith [mul_le_mul_of_nonneg_left h2 hk1.le]
  have hc_top : Tendsto (fun s ↦ (y s).2) atTop atTop := tendsto_atTop.mpr fun B ↦ by
    let M : ℝ := max B 1; let R : ℝ := Real.sqrt (1 + M ^ 2 + s₁ ^ 2) / (-s₁)
    have hR : 0 < R := div_pos (Real.sqrt_pos.mpr (by positivity)) hs₁_neg
    obtain ⟨T₁, _, hge⟩ := eventually_ge_of_deriv_ge_pos (L := M) (div_pos hK_c hR) hy2_d
      fun s hs hyM ↦ by
        obtain ⟨hys, hyc⟩ := hnw s hs; have hys_pos : 0 < -(y s).1 := by linarith
        have hγ2_eq : γ s 2 = 1 / Real.sqrt (1 + (y s).1 ^ 2 + (y s).2 ^ 2) := by
          simpa [y] using congrArg (fun X : EuclideanSpace ℝ (Fin 3) ↦ X 2)
            (liftUpperHemisphere_centralProj (hS s) (hpos2 s)).symm
        have hrad_le : 1 + (y s).1 ^ 2 + (y s).2 ^ 2 ≤ (R * (-(y s).1)) ^ 2 := by
          have hc_sq : (y s).2 ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith) hyM
          have hs_sq : s₁ ^ 2 ≤ (y s).1 ^ 2 := by nlinarith
          have hmul : s₁ ^ 2 * (1 + (y s).1 ^ 2 + (y s).2 ^ 2) ≤
              (1 + M ^ 2 + s₁ ^ 2) * (y s).1 ^ 2 := by
            nlinarith [mul_le_mul_of_nonneg_left hc_sq (sq_nonneg s₁),
              mul_le_mul_of_nonneg_left hs_sq (by positivity : 0 ≤ 1 + M ^ 2)]
          refine ((le_div_iff₀ (sq_pos_of_pos hs₁_neg)).mpr
            (by simpa [mul_comm] using hmul)).trans_eq ?_
          dsimp [R]; rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
        have hsqrt_le : Real.sqrt (1 + (y s).1 ^ 2 + (y s).2 ^ 2) ≤ R * (-(y s).1) :=
          (Real.sqrt_le_sqrt hrad_le).trans_eq (Real.sqrt_sq (mul_pos hR hys_pos).le)
        have hγ2_ge : 1 / (R * (-(y s).1)) ≤ γ s 2 :=
          hγ2_eq ▸ one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
        have hm := mul_le_mul hγ2_ge (hcDot_lb s hs) (mul_pos hK_c hys_pos).le (hpos2 s).le
        have hne_ys : (y s).1 ≠ 0 := by linarith
        exact (by field_simp [hR.ne', hys_pos.ne', hne_ys] :
          K_c / R = 1 / (R * -(y s).1) * (K_c * -(y s).1)).trans_le hm
    exact eventually_atTop.mpr ⟨T₁, fun s hs ↦ (le_max_left B 1).trans (hge s hs)⟩
  have hsum_d : ∀ σ ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ (y s).1 + (y s).2)
      (γ σ 2 * (r.k0 - r.k2 * (y σ).2)) (Ici 0) σ := fun σ _ ↦ by
    obtain ⟨hsd, hcd⟩ := hasDerivAt_scaled_coords (w := fun s ↦ γ s 2) (hy_d σ)
    exact ((hsd.add hcd).congr_deriv (by rw [← mul_add, r.sDot_add_cDot])).hasDerivWithinAt
  have hgap : 0 < r.k2 * c₂ - r.k0 := by
    have h := hc0; rw [stationaryPt_snd, div_lt_iff₀ hk2] at h; linarith
  have hsum_anti : AntitoneOn (fun s ↦ (y s).1 + (y s).2) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s hs ↦ (hsum_d s hs).continuousWithinAt)
      (fun s hs ↦ (hsum_d s (interior_subset hs)).mono interior_subset) fun s hs ↦
        mul_nonpos_of_nonneg_of_nonpos (hpos2 s).le
          (by linarith [mul_le_mul_of_nonneg_left (hnw s (interior_subset hs)).2 hk2.le])
  have hs_bot : Tendsto (fun s ↦ (y s).1) atTop atBot :=
    tendsto_atBot_mono' atTop (eventually_ge_atTop 0 |>.mono fun s hs ↦
      show (y s).1 ≤ (y 0).1 + (y 0).2 + -(y s).2 by linarith [hsum_anti le_rfl hs hs])
      (tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp hc_top))
  have hsc_lim : Tendsto (fun s ↦ (y s).1 / (y s).2) atTop (𝓝 (-1)) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · let ε : ℝ := (-1 - a) / 2; have hε : 0 < ε := by dsimp [ε]; linarith
      let α₀ : ℝ := r.k1 * ((c₂ - r.eT) / c₂)
      have hα₀ : 0 < α₀ := mul_pos hk1 (div_pos (sub_pos.mpr hc₂_gt_eT) hc₂_pos)
      let D : ℝ := 2 * r.k2 / (α₀ * ε) + 1; have hD : 0 < D := by dsimp [D]; positivity
      let K_S : ℝ := α₀ * D; have hK_S : 0 < K_S := mul_pos hα₀ hD
      have hk2_lt : r.k2 / K_S < ε := by
        rw [div_lt_iff₀ hK_S]
        have : α₀ * ε * D = 2 * r.k2 + α₀ * ε := by
          dsimp [D]; field_simp [(mul_pos hα₀ hε).ne']
        dsimp [K_S]; linarith [mul_pos hα₀ hε, hk2]
      obtain ⟨σ₀, hσ₀⟩ := eventually_atTop.mp <|
        (eventually_ge_atTop 0).and (hs_bot.eventually_le_atBot (r.stationaryPt.1 - D))
      have hσ₀0 : 0 ≤ σ₀ := (hσ₀ σ₀ le_rfl).1
      let Φ : ℝ → ℝ := fun s ↦ (y s).1 + (y s).2 + (r.k2 / K_S) * (y s).2
      have hΦ_d : ∀ s ∈ Ici σ₀, HasDerivWithinAt Φ (γ s 2 * (r.k0 - r.k2 * (y s).2 +
          (r.k2 / K_S) * r.cDot (y s).1 (y s).2)) (Ici σ₀) s := fun s hs ↦
        (((hsum_d s (hσ₀0.trans hs)).add ((hy2_d s (hσ₀0.trans hs)).const_mul
          (r.k2 / K_S))).mono (Ici_subset_Ici.mpr hσ₀0)).congr_deriv (by ring)
      have hΦ_mono : MonotoneOn Φ (Ici σ₀) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici σ₀)
          (fun s hs ↦ (hΦ_d s hs).continuousWithinAt)
          (fun s hs ↦ (hΦ_d s (interior_subset hs)).mono interior_subset) fun s hs ↦ by
            have hs' : σ₀ ≤ s := interior_subset hs; obtain ⟨_, hyc⟩ := hnw s (hσ₀0.trans hs')
            have hce : (c₂ - r.eT) / c₂ * (y s).2 ≤ (y s).2 - r.eT := by
              rw [div_mul_eq_mul_div, div_le_iff₀ hc₂_pos]; nlinarith
            have hc_ge : K_S * (y s).2 ≤ r.cDot (y s).1 (y s).2 := by
              rw [hc_id]
              have h1 := mul_nonneg (by linarith : 0 ≤ -(r.k1 * r.stationaryPt.1 + r.km1 + r.k2))
                (show 0 ≤ (y s).2 - r.stationaryPt.2 by linarith)
              have h2 := mul_le_mul hce (show D ≤ r.stationaryPt.1 - (y s).1 by
                linarith [(hσ₀ s hs').2]) hD.le (by linarith)
              dsimp [K_S, α₀]; linarith [mul_le_mul_of_nonneg_left h2 hk1.le]
            have hm := mul_le_mul_of_nonneg_left hc_ge (div_nonneg hk2.le hK_S.le)
            rw [← mul_assoc, div_mul_cancel₀ _ hK_S.ne'] at hm
            exact mul_nonneg (hpos2 s).le (by linarith)
      have hlim : Tendsto (fun s ↦ Φ σ₀ / (y s).2 - (1 + r.k2 / K_S)) atTop
          (𝓝 (-(1 + r.k2 / K_S))) := by
        simpa using (tendsto_const_nhds.div_atTop hc_top).sub_const (1 + r.k2 / K_S)
      filter_upwards [eventually_ge_atTop σ₀, hlim.eventually (Ioi_mem_nhds
        (show a < -(1 + r.k2 / K_S) by dsimp [ε] at hk2_lt; linarith))] with s hs hgt
      have hyc_pos : 0 < (y s).2 := hc₂_pos.trans_le (hnw s (hσ₀0.trans hs)).2
      have h1 := hΦ_mono le_rfl hs hs
      have h2 : Φ σ₀ - (1 + r.k2 / K_S) * (y s).2 ≤ (y s).1 := by dsimp [Φ] at h1 ⊢; linarith
      have hdiv := (div_le_div_iff_of_pos_right hyc_pos).mpr h2
      rw [sub_div, mul_div_cancel_right₀ _ hyc_pos.ne'] at hdiv; exact hgt.trans_le hdiv
    · have hlim : Tendsto (fun s ↦ ((y 0).1 + (y 0).2) / (y s).2 - 1) atTop (𝓝 (-1)) := by
        simpa using (tendsto_const_nhds.div_atTop hc_top).sub_const 1
      filter_upwards [eventually_ge_atTop 0, hlim.eventually (Iio_mem_nhds hb)] with s hs hlt
      have hyc_pos : 0 < (y s).2 := hc₂_pos.trans_le (hnw s hs).2
      have hdiv := (div_le_div_iff_of_pos_right hyc_pos).mpr (hsum_anti le_rfl hs hs)
      rw [add_div, div_self hyc_pos.ne'] at hdiv; linarith
  have hcs_lim : Tendsto (fun s ↦ (y s).2 / (y s).1) atTop (𝓝 (-1)) := by
    simpa using (hsc_lim.inv₀ (by norm_num)).congr fun s ↦ inv_div (y s).1 (y s).2
  exact ⟨hsign, (tendsto_liftUpperHemisphere_neg_equatorP3_of hs_bot hcs_lim).congr'
    (eventually_ge_atTop 0 |>.mono fun s _ ↦ liftUpperHemisphere_centralProj (hS s) (hpos2 s))⟩


end ReactionRates

end Papers.arxiv_2101_05532
