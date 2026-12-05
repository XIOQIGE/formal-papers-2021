module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru-Han Chen, Longguang Li, Jian Zhang,
   Wenyi Zhang, Jing Zhou, "On the Capacity of MISO Optical Intensity Channels With Per-Antenna
   Intensity Constraints", arXiv:2111.11637, https://arxiv.org/abs/2111.11637, DOI:
   https://doi.org/10.1109/tit.2022.3150856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_11637.Prelims
public import TauCeti.Analysis.Convex.LogConcave

import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Log-Concave Probability Densities and Closure Under Positive Linear Combinations

This module provides foundational results for log-concave probability densities on `ℝ`:
finiteness and uniform boundedness of log-concave probability densities, the total positivity of
order 2 (`TP₂`) inequality for log-concave shift kernels, and closure of `[0, 1]`-supported
log-concave densities under positive linear combinations of independent random variables (via
Prékopa–Leindler).

## Main declarations

* `logConcave_ne_top_of_lintegral_eq_one`: log-concave density integrating to `1` is everywhere
  finite
* `logConcave_bddAbove_of_lintegral_eq_one`: log-concave density integrating to `1` is uniformly
  bounded above
* `logConcave_tp2`: `TP₂` cross-product inequality `(q(s₁ - hk x₂) * q(s₂ - hk x₁)) ≤ ...`
* `pi_linearComb_has_logConcave_density`: linear combinations `∑ j, c_j X_j` (`c_j > 0`) of
  independent log-concave random variables admit a log-concave probability density

## Source correspondence

* Supports Section IV-A, Remark `decomp2` (`eq:decomp2`, `revised_version_black.tex:755-763`)
-/

public section

namespace Papers.arxiv_2111_11637

open MeasureTheory Set
open scoped ENNReal

/-- A measurable log-concave function `q : ℝ → ℝ≥0∞` integrating to `1` cannot take the value
`⊤` anywhere. -/
theorem logConcave_ne_top_of_lintegral_eq_one {q : ℝ → ℝ≥0∞} (hq_meas : Measurable q)
    (hq_lc : TauCeti.LogConcave q) (hq_one : ∫⁻ y, q y = 1) (y₀ : ℝ) : q y₀ ≠ ⊤ := by
  intro htop
  have hpos : ∃ y₁ : ℝ, y₁ ≠ y₀ ∧ 0 < q y₁ := by
    by_contra hnone
    push Not at hnone
    have hae : ∀ᵐ y ∂volume, q y = 0 := by
      have hsing : (volume : Measure ℝ) {y₀} = 0 := measure_singleton y₀
      filter_upwards [compl_mem_ae_iff.mpr hsing] with y hy
      exact le_zero_iff.mp (hnone y hy)
    have hzero : ∫⁻ y, q y = 0 := lintegral_eq_zero_iff hq_meas |>.mpr hae
    rw [hzero] at hq_one
    exact zero_ne_one hq_one
  rcases hpos with ⟨y₁, hyne, hy₁_pos⟩
  have hsub : ∀ y ∈ openSegment ℝ y₀ y₁, q y = ⊤ := fun y hy ↦ by
    rcases hy with ⟨a, b, ha, hb, hab, rfl⟩
    have h1 : (q y₀) ^ a = ⊤ := by
      rw [htop]
      exact ENNReal.top_rpow_of_pos ha
    have h2 : (q y₁) ^ b ≠ 0 := by
      intro hz
      rw [ENNReal.rpow_eq_zero_iff] at hz
      rcases hz with ⟨h0, _⟩ | ⟨_, hneg⟩
      · exact hy₁_pos.ne' h0
      · exact hneg.not_ge hb.le
    have hmul : (q y₀) ^ a * (q y₁) ^ b = ⊤ := by
      rw [h1]
      exact ENNReal.top_mul h2
    exact top_unique (hmul ▸ hq_lc.rpow_mul_rpow_le ha.le hb.le hab)
  have hop_meas : MeasurableSet (openSegment ℝ y₀ y₁) := by
    rcases lt_or_gt_of_ne hyne with hlt | hgt
    · rw [openSegment_symm, openSegment_eq_Ioo hlt]; exact measurableSet_Ioo
    · rw [openSegment_eq_Ioo hgt]; exact measurableSet_Ioo
  have hop_pos : 0 < volume (openSegment ℝ y₀ y₁) := by
    rcases lt_or_gt_of_ne hyne with hlt | hgt
    · rw [openSegment_symm, openSegment_eq_Ioo hlt, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
    · rw [openSegment_eq_Ioo hgt, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hgt)
  have hge : ∫⁻ y, q y ≥ ∫⁻ y in openSegment ℝ y₀ y₁, q y :=
    setLIntegral_le_lintegral _ _
  have htop_int : ∫⁻ y in openSegment ℝ y₀ y₁, q y = ⊤ := by
    rw [setLIntegral_congr_fun hop_meas (fun y hy ↦ hsub y hy), setLIntegral_const,
      ENNReal.top_mul hop_pos.ne']
  rw [htop_int, hq_one] at hge
  exact absurd hge (not_le_of_gt ENNReal.one_lt_top)

/-- A measurable log-concave function `q : ℝ → ℝ≥0∞` integrating to `1` is uniformly bounded
above by a positive finite constant. -/
theorem logConcave_bddAbove_of_lintegral_eq_one {q : ℝ → ℝ≥0∞} (hq_meas : Measurable q)
    (hq_lc : TauCeti.LogConcave q) (hq_one : ∫⁻ y, q y = 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, q y ≤ ENNReal.ofReal M := by
  have hne_top : ∀ y, q y ≠ ⊤ := logConcave_ne_top_of_lintegral_eq_one hq_meas hq_lc hq_one
  by_cases hle1 : ∀ y : ℝ, q y ≤ 1
  · refine ⟨1, one_pos, fun y ↦ ?_⟩
    simpa only [ENNReal.ofReal_one] using hle1 y
  · have hex_pos : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < volume {y : ℝ | ENNReal.ofReal ε ≤ q y} := by
      have hsupp_pos : 0 < volume {y : ℝ | 0 < q y} := by
        by_contra hz
        have hzero : volume {y : ℝ | q y ≠ 0} = 0 := by
          simpa only [← pos_iff_ne_zero, not_lt, le_zero_iff] using hz
        have hae : ∀ᵐ y ∂volume, q y = 0 := ae_iff.mpr (by simpa using hzero)
        have hi : ∫⁻ y, q y = 0 := (lintegral_eq_zero_iff hq_meas).mpr hae
        rw [hi] at hq_one
        exact zero_ne_one hq_one
      have hunion : {y : ℝ | 0 < q y} =
          ⋃ m : ℕ, {y : ℝ | ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ q y} := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro hy
          have htoReal : 0 < (q y).toReal := ENNReal.toReal_pos hy.ne' (hne_top y)
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt htoReal
          refine ⟨m, ?_⟩
          have hle : ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ ENNReal.ofReal (q y).toReal :=
            ENNReal.ofReal_le_ofReal hm.le
          rwa [ENNReal.ofReal_toReal (hne_top y)] at hle
        · rintro ⟨m, hm⟩
          exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hm
      rw [hunion] at hsupp_pos
      have hex_m : ∃ m : ℕ, 0 < volume {y : ℝ | ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ q y} := by
        by_contra hnone
        push Not at hnone
        have hzero : ∀ m : ℕ, volume {y : ℝ | ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ q y} = 0 :=
          fun m ↦ le_zero_iff.mp (hnone m)
        have hsum : volume (⋃ m : ℕ, {y : ℝ | ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ q y}) ≤ 0 :=
          (measure_iUnion_le _).trans (tsum_eq_zero_iff.mpr (fun m ↦ by
            simpa only [one_div] using hzero m)).le
        exact hsupp_pos.not_ge hsum
      rcases hex_m with ⟨m, hm⟩
      refine ⟨1 / ((m : ℝ) + 1), by positivity, ?_, hm⟩
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    rcases hex_pos with ⟨ε, hε0, _, hvol_pos⟩
    let S : Set ℝ := {y : ℝ | ENNReal.ofReal ε ≤ q y}
    have hS_meas : MeasurableSet S := measurableSet_le measurable_const hq_meas
    have hS_conv : Convex ℝ S := hq_lc.convex_ge (ENNReal.ofReal ε)
    have hS_fin : volume S ≤ ENNReal.ofReal (1 / ε) := by
      have hmark : ENNReal.ofReal ε * volume S ≤ ∫⁻ y, q y := by
        have h1 : ∀ y, S.indicator (fun _ ↦ ENNReal.ofReal ε) y ≤ q y := fun y ↦ by
          by_cases hy : y ∈ S
          · rw [Set.indicator_of_mem hy]
            exact hy
          · simp [hy]
        calc ENNReal.ofReal ε * volume S = ∫⁻ _ in S, ENNReal.ofReal ε :=
              (setLIntegral_const _ _).symm
          _ = ∫⁻ y, S.indicator (fun _ ↦ ENNReal.ofReal ε) y :=
              (lintegral_indicator hS_meas _).symm
          _ ≤ ∫⁻ y, q y := lintegral_mono h1
      rw [hq_one] at hmark
      have hε_pos : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε0
      have hle_div : volume S ≤ 1 / ENNReal.ofReal ε :=
        (ENNReal.le_div_iff_mul_le (Or.inl hε_pos.ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
          (by simpa [mul_comm] using hmark)
      simpa only [one_div, ENNReal.ofReal_inv_of_pos hε0] using hle_div
    have hS_ne_vol : ∃ a b : ℝ, a < b ∧ Set.Icc a b ⊆ S := by
      have hord : S.OrdConnected := hS_conv.ordConnected
      have hdiam : ∃ a b : ℝ, a ∈ S ∧ b ∈ S ∧ a < b := by
        by_contra hno
        push Not at hno
        have hsub : S.Subsingleton := fun x hx y hy ↦ by
          rcases lt_trichotomy x y with hxy | rfl | hyx
          · exact absurd hxy (hno x y hx hy).not_gt
          · rfl
          · exact absurd hyx (hno y x hy hx).not_gt
        have hvol0 : volume S = 0 := hsub.measure_zero volume
        exact hvol_pos.ne' hvol0
      rcases hdiam with ⟨a, b, ha, hb, hab⟩
      exact ⟨a, b, hab, hord.out ha hb⟩
    rcases hS_ne_vol with ⟨a, b, hab, hab_sub⟩
    have hS_bdd : ∃ A B : ℝ, S ⊆ Set.Icc A B := by
      have hlen : ∀ x ∈ S, ∀ y ∈ S, |y - x| ≤ 1 / ε := fun x hx y hy ↦ by
        rcases le_total x y with hxy | hyx
        · have hsub : Set.Icc x y ⊆ S := hS_conv.ordConnected.out hx hy
          have hm : volume (Set.Icc x y) ≤ ENNReal.ofReal (1 / ε) :=
            (measure_mono hsub).trans hS_fin
          rw [Real.volume_Icc] at hm
          have hle := ENNReal.ofReal_le_ofReal_iff (by positivity) |>.mp hm
          rwa [abs_of_nonneg (sub_nonneg.mpr hxy)]
        · have hsub : Set.Icc y x ⊆ S := hS_conv.ordConnected.out hy hx
          have hm : volume (Set.Icc y x) ≤ ENNReal.ofReal (1 / ε) :=
            (measure_mono hsub).trans hS_fin
          rw [Real.volume_Icc] at hm
          have hle := ENNReal.ofReal_le_ofReal_iff (by positivity) |>.mp hm
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)]
          exact hle
      refine ⟨a - 1 / ε, a + 1 / ε, fun y hy ↦ ?_⟩
      have hdiff := hlen a (hab_sub ⟨le_rfl, hab.le⟩) y hy
      rw [abs_le] at hdiff
      exact ⟨by linarith, by linarith⟩
    rcases hS_bdd with ⟨A, B, hAB_sub⟩
    have hA_le_a : A ≤ a := (hAB_sub (hab_sub ⟨le_rfl, hab.le⟩)).1
    have hb_le_B : b ≤ B := (hAB_sub (hab_sub ⟨hab.le, le_rfl⟩)).2
    let L : ℝ → ℝ := fun y ↦ Real.log ((q y).toReal / ε)
    have hL_nn : ∀ y ∈ S, 0 ≤ L y := fun y hy ↦ by
      apply Real.log_nonneg
      rw [le_div_iff₀ hε0, one_mul]
      have hle := ENNReal.toReal_mono (hne_top y) hy
      rwa [ENNReal.toReal_ofReal hε0.le] at hle
    have hL_conc : ∀ x y : ℝ, x ∈ S → y ∈ S → ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 →
        u * L x + v * L y ≤ L (u * x + v * y) := fun x y hx hy u v hu hv huv ↦ by
      have hqx_pos : 0 < (q x).toReal := by linarith [ENNReal.toReal_mono (hne_top x) hx,
        show (ENNReal.ofReal ε).toReal = ε from ENNReal.toReal_ofReal hε0.le]
      have hqy_pos : 0 < (q y).toReal := by linarith [ENNReal.toReal_mono (hne_top y) hy,
        show (ENNReal.ofReal ε).toReal = ε from ENNReal.toReal_ofReal hε0.le]
      have hmem : u * x + v * y ∈ S := hS_conv hx hy hu hv huv
      have hqxy_pos : 0 < (q (u * x + v * y)).toReal := by
        linarith [ENNReal.toReal_mono (hne_top _) hmem,
          show (ENNReal.ofReal ε).toReal = ε from ENNReal.toReal_ofReal hε0.le]
      have hlc := hq_lc.rpow_mul_rpow_le hu hv huv (x := x) (y := y)
      have hlc_real : (q x).toReal ^ u * (q y).toReal ^ v ≤ (q (u * x + v * y)).toReal := by
        have h1 : ((q x) ^ u * (q y) ^ v).toReal = (q x).toReal ^ u * (q y).toReal ^ v := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_rpow]
        rw [← h1]
        exact ENNReal.toReal_mono (hne_top _) hlc
      have hdiv : ((q x).toReal / ε) ^ u * ((q y).toReal / ε) ^ v ≤
          (q (u * x + v * y)).toReal / ε := by
        rw [Real.div_rpow hqx_pos.le hε0.le, Real.div_rpow hqy_pos.le hε0.le]
        have hmul_ε : ε ^ u * ε ^ v = ε := by
          rw [← Real.rpow_add hε0, huv, Real.rpow_one]
        calc (q x).toReal ^ u / ε ^ u * ((q y).toReal ^ v / ε ^ v)
            = ((q x).toReal ^ u * (q y).toReal ^ v) / (ε ^ u * ε ^ v) := by ring
          _ = ((q x).toReal ^ u * (q y).toReal ^ v) / ε := by rw [hmul_ε]
          _ ≤ (q (u * x + v * y)).toReal / ε := div_le_div_of_nonneg_right hlc_real hε0.le
      have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos (div_pos hqx_pos hε0) u)
        (Real.rpow_pos_of_pos (div_pos hqy_pos hε0) v)) hdiv
      rw [Real.log_mul (Real.rpow_pos_of_pos (div_pos hqx_pos hε0) u).ne'
        (Real.rpow_pos_of_pos (div_pos hqy_pos hε0) v).ne',
        Real.log_rpow (div_pos hqx_pos hε0), Real.log_rpow (div_pos hqy_pos hε0)] at hlog
      simpa only [L, smul_eq_mul] using hlog
    let m : ℝ := (a + b) / 2
    have ha_m : a < m := by dsimp [m]; linarith
    have hm_b : m < b := by dsimp [m]; linarith
    have hm_S : m ∈ S := hab_sub ⟨ha_m.le, hm_b.le⟩
    have ha_S : a ∈ S := hab_sub ⟨le_rfl, hab.le⟩
    have hb_S : b ∈ S := hab_sub ⟨hab.le, le_rfl⟩
    let C : ℝ := max ((b - A) / (b - a) * L a) (max ((B - a) / (b - a) * L b) (2 * L m))
    have hC_nn : 0 ≤ C := le_max_of_le_right (le_max_of_le_right
      (mul_nonneg zero_le_two (hL_nn m hm_S)))
    refine ⟨ε * Real.exp C, mul_pos hε0 (Real.exp_pos C), fun y ↦ ?_⟩
    by_cases hyS : y ∈ S
    · have hLy : L y ≤ C := by
        rcases le_or_gt y a with hya | hay
        · have hyA : A ≤ y := (hAB_sub hyS).1
          let v : ℝ := (a - y) / (b - y)
          let u : ℝ := (b - a) / (b - y)
          have hby : 0 < b - y := by linarith
          have hu : 0 ≤ u := div_nonneg (sub_pos.mpr hab).le hby.le
          have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hya) hby.le
          have huv : u + v = 1 := by dsimp [u, v]; field_simp [hby.ne']; ring
          have hcomb : u * y + v * b = a := by
            dsimp [u, v]; field_simp [hby.ne']; ring
          have hineq := hL_conc y b hyS hb_S u v hu hv huv
          rw [hcomb] at hineq
          have hu_pos : 0 < u := div_pos (sub_pos.mpr hab) hby
          have hu_ge : (b - a) / (b - A) ≤ u := by
            dsimp [u]
            exact div_le_div_of_nonneg_left (sub_pos.mpr hab).le hby (by linarith)
          have hLb : 0 ≤ v * L b := mul_nonneg hv (hL_nn b hb_S)
          have h1 : L y ≤ L a / u := (le_div_iff₀ hu_pos).mpr (by linarith)
          have h2 : L a / u ≤ (b - A) / (b - a) * L a := by
            rw [div_eq_mul_inv, mul_comm (L a)]
            refine mul_le_mul_of_nonneg_right ?_ (hL_nn a ha_S)
            have hba_pos : 0 < b - a := sub_pos.mpr hab
            rw [inv_le_iff_one_le_mul₀ hu_pos]
            calc (1 : ℝ) = ((b - A) / (b - a)) * ((b - a) / (b - A)) := by
                  field_simp [hba_pos.ne', (show 0 < b - A by linarith).ne']
              _ ≤ ((b - A) / (b - a)) * u :=
                  mul_le_mul_of_nonneg_left hu_ge
                    (div_nonneg (sub_nonneg.mpr (by linarith)) hba_pos.le)
          exact (h1.trans h2).trans (le_max_left _ _)
        · rcases le_or_gt b y with hby | hyb
          · have hyB : y ≤ B := (hAB_sub hyS).2
            let u : ℝ := (y - b) / (y - a)
            let v : ℝ := (b - a) / (y - a)
            have hya_pos : 0 < y - a := by linarith
            have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hby) hya_pos.le
            have hv : 0 ≤ v := div_nonneg (sub_pos.mpr hab).le hya_pos.le
            have huv : u + v = 1 := by dsimp [u, v]; field_simp [hya_pos.ne']; ring
            have hcomb : u * a + v * y = b := by
              dsimp [u, v]; field_simp [hya_pos.ne']; ring
            have hineq := hL_conc a y ha_S hyS u v hu hv huv
            rw [hcomb] at hineq
            have hv_pos : 0 < v := div_pos (sub_pos.mpr hab) hya_pos
            have hv_ge : (b - a) / (B - a) ≤ v := by
              dsimp [v]
              exact div_le_div_of_nonneg_left (sub_pos.mpr hab).le hya_pos (by linarith)
            have hLa : 0 ≤ u * L a := mul_nonneg hu (hL_nn a ha_S)
            have h1 : L y ≤ L b / v := (le_div_iff₀ hv_pos).mpr (by linarith)
            have h2 : L b / v ≤ (B - a) / (b - a) * L b := by
              rw [div_eq_mul_inv, mul_comm (L b)]
              refine mul_le_mul_of_nonneg_right ?_ (hL_nn b hb_S)
              have hba_pos : 0 < b - a := sub_pos.mpr hab
              rw [inv_le_iff_one_le_mul₀ hv_pos]
              calc (1 : ℝ) = ((B - a) / (b - a)) * ((b - a) / (B - a)) := by
                    field_simp [hba_pos.ne', (show 0 < B - a by linarith).ne']
                _ ≤ ((B - a) / (b - a)) * v :=
                    mul_le_mul_of_nonneg_left hv_ge
                      (div_nonneg (sub_nonneg.mpr (by linarith)) hba_pos.le)
            exact (h1.trans h2).trans (le_max_of_le_right (le_max_left _ _))
          · rcases le_or_gt y m with hym | hmy
            · let u : ℝ := (b - m) / (b - y)
              let v : ℝ := (m - y) / (b - y)
              have hby_pos : 0 < b - y := sub_pos.mpr hyb
              have hu : 0 ≤ u := div_nonneg (sub_pos.mpr hm_b).le hby_pos.le
              have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hym) hby_pos.le
              have huv : u + v = 1 := by dsimp [u, v]; field_simp [hby_pos.ne']; ring
              have hcomb : u * y + v * b = m := by
                dsimp [u, v]; field_simp [hby_pos.ne']; ring
              have hineq := hL_conc y b hyS hb_S u v hu hv huv
              rw [hcomb] at hineq
              have hu_ge : (1 / 2 : ℝ) ≤ u := by
                dsimp [u, m]
                rw [le_div_iff₀ hby_pos]
                linarith [hay]
              have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu_ge
              have hLb : 0 ≤ v * L b := mul_nonneg hv (hL_nn b hb_S)
              have h1 : L y ≤ L m / u := (le_div_iff₀ hu_pos).mpr (by linarith)
              have h2 : L m / u ≤ 2 * L m := by
                rw [div_eq_mul_inv, mul_comm (L m)]
                refine mul_le_mul_of_nonneg_right ?_ (hL_nn m hm_S)
                rw [inv_le_iff_one_le_mul₀ hu_pos]
                linarith
              exact (h1.trans h2).trans (le_max_of_le_right (le_max_right _ _))
            · let u : ℝ := (y - m) / (y - a)
              let v : ℝ := (m - a) / (y - a)
              have hya_pos : 0 < y - a := by linarith
              have hu : 0 ≤ u := div_nonneg (sub_pos.mpr hmy).le hya_pos.le
              have hv : 0 ≤ v := div_nonneg (sub_pos.mpr ha_m).le hya_pos.le
              have huv : u + v = 1 := by dsimp [u, v]; field_simp [hya_pos.ne']; ring
              have hcomb : u * a + v * y = m := by
                dsimp [u, v]; field_simp [hya_pos.ne']; ring
              have hineq := hL_conc a y ha_S hyS u v hu hv huv
              rw [hcomb] at hineq
              have hv_ge : (1 / 2 : ℝ) ≤ v := by
                dsimp [v, m]
                rw [le_div_iff₀ hya_pos]
                linarith [hyb]
              have hv_pos : 0 < v := lt_of_lt_of_le (by norm_num) hv_ge
              have hLa : 0 ≤ u * L a := mul_nonneg hu (hL_nn a ha_S)
              have h1 : L y ≤ L m / v := (le_div_iff₀ hv_pos).mpr (by linarith)
              have h2 : L m / v ≤ 2 * L m := by
                rw [div_eq_mul_inv, mul_comm (L m)]
                refine mul_le_mul_of_nonneg_right ?_ (hL_nn m hm_S)
                rw [inv_le_iff_one_le_mul₀ hv_pos]
                linarith
              exact (h1.trans h2).trans (le_max_of_le_right (le_max_right _ _))
      have hqy_pos : 0 < (q y).toReal := by
        linarith [ENNReal.toReal_mono (hne_top y) hyS,
          show (ENNReal.ofReal ε).toReal = ε from ENNReal.toReal_ofReal hε0.le]
      have hexp := Real.exp_le_exp.mpr hLy
      rw [show L y = Real.log ((q y).toReal / ε) from rfl,
        Real.exp_log (div_pos hqy_pos hε0), div_le_iff₀ hε0] at hexp
      have hof : ENNReal.ofReal (q y).toReal ≤ ENNReal.ofReal (ε * Real.exp C) :=
        ENNReal.ofReal_le_ofReal (by linarith)
      rwa [ENNReal.ofReal_toReal (hne_top y)] at hof
    · have hq_lt : q y < ENNReal.ofReal ε := lt_of_not_ge hyS
      exact hq_lt.le.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hε0.le
        (Real.one_le_exp hC_nn)))

/-- Total positivity of order 2 (`TP₂`) for a finite log-concave kernel `(s, x) ↦ q(s - hk x)`
when `0 ≤ hk`. -/
theorem logConcave_tp2 {q : ℝ → ℝ≥0∞} (hq_lc : TauCeti.LogConcave q)
    (hq_fin : ∀ y, q y ≠ ⊤) {hk : ℝ} (hhk : 0 ≤ hk) {x₁ x₂ s₁ s₂ : ℝ}
    (hx : x₁ ≤ x₂) (hs : s₁ ≤ s₂) :
    (q (s₁ - hk * x₂)).toReal * (q (s₂ - hk * x₁)).toReal ≤
      (q (s₁ - hk * x₁)).toReal * (q (s₂ - hk * x₂)).toReal := by
  let a : ℝ := s₁ - hk * x₂
  let b : ℝ := s₂ - hk * x₁
  let u : ℝ := s₁ - hk * x₁
  let v : ℝ := s₂ - hk * x₂
  have hau : a ≤ u := by dsimp [a, u]; linarith [mul_le_mul_of_nonneg_left hx hhk]
  have hub : u ≤ b := by dsimp [u, b]; linarith
  have hav : a ≤ v := by dsimp [a, v]; linarith
  have hvb : v ≤ b := by dsimp [v, b]; linarith [mul_le_mul_of_nonneg_left hx hhk]
  rcases eq_or_lt_of_le (hau.trans hub) with hab | hab
  · have hua : u = a := le_antisymm (hub.trans_eq hab.symm) hau
    have hva : v = a := le_antisymm (hvb.trans_eq hab.symm) hav
    have hba : b = a := hab.symm
    change (q a).toReal * (q b).toReal ≤ (q u).toReal * (q v).toReal
    rw [hua, hva, hba]
  · let θ : ℝ := (u - a) / (b - a)
    have hba : 0 < b - a := sub_pos.mpr hab
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hau) hba.le
    have hθ1 : θ ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hub a)
    have hu_eq : (1 - θ) * a + θ * b = u := by
      dsimp [θ]; field_simp [hba.ne']; ring
    have hv_eq : θ * a + (1 - θ) * b = v := by
      have huv : a + b = u + v := by dsimp [a, b, u, v]; ring
      linarith
    have h1 := ENNReal.toReal_mono (hq_fin u) (by
      simpa only [smul_eq_mul, hu_eq] using
        hq_lc.rpow_mul_rpow_le (sub_nonneg.mpr hθ1) hθ0 (by ring) (x := a) (y := b))
    have h2 := ENNReal.toReal_mono (hq_fin v) (by
      simpa only [smul_eq_mul, hv_eq] using
        hq_lc.rpow_mul_rpow_le hθ0 (sub_nonneg.mpr hθ1) (by ring) (x := a) (y := b))
    simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at h1 h2
    have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hqa : 0 ≤ (q a).toReal := ENNReal.toReal_nonneg
    have hqb : 0 ≤ (q b).toReal := ENNReal.toReal_nonneg
    have hlhs : (q a).toReal ^ (1 - θ) * (q b).toReal ^ θ *
        ((q a).toReal ^ θ * (q b).toReal ^ (1 - θ)) = (q a).toReal * (q b).toReal := by
      have ha_eq : (q a).toReal ^ (1 - θ) * (q a).toReal ^ θ = (q a).toReal := by
        rcases eq_or_lt_of_le hqa with ha0 | ha_pos
        · rw [← ha0]
          by_cases h0 : 1 - θ = 0 <;> by_cases h1' : θ = 0
          · linarith
          · simp [h1']
          · simp [h0]
          · simp [Real.zero_rpow h0, Real.zero_rpow h1']
        · rw [← Real.rpow_add ha_pos, sub_add_cancel, Real.rpow_one]
      have hb_eq : (q b).toReal ^ θ * (q b).toReal ^ (1 - θ) = (q b).toReal := by
        rcases eq_or_lt_of_le hqb with hb0 | hb_pos
        · rw [← hb0]
          by_cases h0 : 1 - θ = 0 <;> by_cases h1' : θ = 0
          · linarith
          · simp [h1']
          · simp [h0]
          · simp [Real.zero_rpow h0, Real.zero_rpow h1']
        · rw [← Real.rpow_add hb_pos, add_sub_cancel, Real.rpow_one]
      calc (q a).toReal ^ (1 - θ) * (q b).toReal ^ θ *
            ((q a).toReal ^ θ * (q b).toReal ^ (1 - θ))
          = ((q a).toReal ^ (1 - θ) * (q a).toReal ^ θ) *
              ((q b).toReal ^ θ * (q b).toReal ^ (1 - θ)) := by ring
        _ = (q a).toReal * (q b).toReal := by rw [ha_eq, hb_eq]
    simpa only [hlhs] using hmul

/-- A measure with density `ENNReal.ofReal ∘ f` vanishing outside `[0, 1]` is concentrated on
`[0, 1]` almost everywhere. -/
theorem withDensity_ofReal_ae_Icc {f : ℝ → ℝ}
    (hf_supp : ∀ x ∉ Set.Icc (0 : ℝ) 1, f x = 0) :
    ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)), x ∈ Set.Icc (0 : ℝ) 1 := by
  have hc : {x : ℝ | x ∉ Set.Icc (0 : ℝ) 1} = (Set.Icc (0 : ℝ) 1)ᶜ := rfl
  rw [ae_iff, hc, withDensity_apply _ measurableSet_Icc.compl,
    setLIntegral_congr_fun measurableSet_Icc.compl
      (fun x hx ↦ by rw [hf_supp x hx, ENNReal.ofReal_zero]),
    lintegral_zero]

/-- A real function whose Lebesgue integral equals `1` is integrable. -/
theorem integrable_of_integral_eq_one {f : ℝ → ℝ} (hf_int : ∫ x, f x = 1) :
    Integrable f volume := by
  by_contra hni
  rw [integral_undef hni] at hf_int
  exact zero_ne_one hf_int

private lemma lintegral_ofReal_eq_one {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∫ x, f x = 1) :
    ∫⁻ x, ENNReal.ofReal (f x) = 1 := by
  have hf_integ := integrable_of_integral_eq_one hf_int
  rw [← ofReal_integral_eq_lintegral_ofReal hf_integ (ae_of_all _ hf_nn), hf_int,
    ENNReal.ofReal_one]

/-- A nonnegative real density integrating to `1` defines a probability measure via
`volume.withDensity (ENNReal.ofReal ∘ f)`. -/
theorem isProbabilityMeasure_withDensity_ofReal {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∫ x, f x = 1) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact lintegral_ofReal_eq_one hf_nn hf_int

private lemma withDensity_smul_eq (a : ℝ≥0∞) {q : ℝ → ℝ≥0∞} (hq : Measurable q) :
    (a • (volume : Measure ℝ)).withDensity q = volume.withDensity (fun y ↦ a * q y) := by
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_smul, lintegral_smul_measure,
    smul_eq_mul, ← lintegral_const_mul _ hq]

private lemma scale_withDensity_eq {c : ℝ} (hc : 0 < c) {q : ℝ → ℝ≥0∞} (hq : Measurable q)
    (hq_lc : TauCeti.LogConcave q) [IsProbabilityMeasure (volume.withDensity q)] :
    let qs : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal c⁻¹ * q (c⁻¹ * y)
    Measurable qs ∧ TauCeti.LogConcave qs ∧ ∫⁻ y, qs y = 1 ∧
      (volume.withDensity q).map (fun x ↦ c * x) = volume.withDensity qs := by
  intro qs
  have hqs_meas : Measurable qs :=
    measurable_const.mul (hq.comp (measurable_const.mul measurable_id))
  have hqs_lc : TauCeti.LogConcave qs := by
    let L : ℝ →ₗ[ℝ] ℝ := c⁻¹ • LinearMap.id
    have hcomp : (fun y ↦ q (c⁻¹ * y)) = q ∘ L := by
      ext y; simp [L, smul_eq_mul]
    change TauCeti.LogConcave ((fun _ ↦ ENNReal.ofReal c⁻¹) * fun y ↦ q (c⁻¹ * y))
    rw [hcomp]
    exact (TauCeti.logConcave_const _).mul (hq_lc.comp_linearMap L)
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv
  have hmap : (volume.withDensity q).map (fun x ↦ c * x) = volume.withDensity qs := by
    have he_fn : (e : ℝ → ℝ) = fun x ↦ c * x := rfl
    have he_symm : (e.symm : ℝ → ℝ) = fun y ↦ c⁻¹ * y := by
      ext y; simp [e]
    rw [← he_fn, MeasurableEquiv.map_withDensity, show (e : ℝ → ℝ) = fun x ↦ c * x from rfl,
      Real.map_volume_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc)]
    simpa only [he_symm, Function.comp_def] using withDensity_smul_eq (ENNReal.ofReal c⁻¹)
      (by fun_prop : Measurable fun y ↦ q (c⁻¹ * y))
  have hqs_one : ∫⁻ y, qs y = 1 := by
    have h1 := congrArg (fun m : Measure ℝ ↦ m Set.univ) hmap
    rw [Measure.map_apply (by fun_prop : Measurable fun x : ℝ ↦ c * x) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ] at h1
    exact h1.symm
  exact ⟨hqs_meas, hqs_lc, hqs_one, hmap⟩

private lemma conv_withDensity_eq {q₁ q₂ : ℝ → ℝ≥0∞} (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (hq₁_lc : TauCeti.LogConcave q₁) (hq₂_lc : TauCeti.LogConcave q₂)
    [IsProbabilityMeasure (volume.withDensity q₁)]
    [IsProbabilityMeasure (volume.withDensity q₂)] :
    let qc : ℝ → ℝ≥0∞ := fun y ↦ ∫⁻ z, q₁ (y - z) * q₂ z ∂volume
    Measurable qc ∧ TauCeti.LogConcave qc ∧ ∫⁻ y, qc y = 1 ∧
      ((volume.withDensity q₁).prod (volume.withDensity q₂)).map (fun p : ℝ × ℝ ↦ p.1 + p.2) =
        volume.withDensity qc := by
  intro qc
  have hprod_meas : Measurable (fun p : ℝ × ℝ ↦ q₁ (p.1 - p.2) * q₂ p.2) :=
    (hq₁.comp (measurable_fst.sub measurable_snd)).mul (hq₂.comp measurable_snd)
  have hqc_meas : Measurable qc := hprod_meas.lintegral_prod_right'
  have hqc_lc : TauCeti.LogConcave qc := by
    let L₁ : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ
    let L₂ : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ
    have heq : (fun p : ℝ × ℝ ↦ q₁ (p.1 - p.2) * q₂ p.2) = (q₁ ∘ L₁) * (q₂ ∘ L₂) := by
      ext p; rfl
    have hlc : TauCeti.LogConcave (fun p : ℝ × ℝ ↦ q₁ (p.1 - p.2) * q₂ p.2) := by
      rw [heq]
      exact (hq₁_lc.comp_linearMap L₁).mul (hq₂_lc.comp_linearMap L₂)
    exact hlc.lintegral_prod_right (fun _ h0 h1 ↦ TauCeti.Real.hasPrekopaLeindler_volume h0 h1)
      hprod_meas
  have hmap : ((volume.withDensity q₁).prod (volume.withDensity q₂)).map
      (fun p : ℝ × ℝ ↦ p.1 + p.2) = volume.withDensity qc := by
    ext s hs
    have hadd_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
    rw [Measure.map_apply hadd_meas hs,
      Measure.prod_apply_symm (hadd_meas hs), withDensity_apply _ hs]
    have hinner : ∀ x₂ : ℝ, (volume.withDensity q₁) ((fun x₁ ↦ (x₁, x₂)) ⁻¹'
        ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s)) =
        ∫⁻ y, s.indicator (fun y ↦ q₁ (y - x₂)) y ∂volume := fun x₂ ↦ by
      have hm : MeasurableSet ((fun x₁ ↦ x₁ + x₂) ⁻¹' s) :=
        (measurable_id.add_const x₂) hs
      change (volume.withDensity q₁) ((fun x₁ ↦ x₁ + x₂) ⁻¹' s) = _
      rw [withDensity_apply _ hm, ← lintegral_indicator hm]
      have hind : ∀ x₁ : ℝ, ((fun x₁ ↦ x₁ + x₂) ⁻¹' s).indicator q₁ x₁ =
          s.indicator (fun y ↦ q₁ (y - x₂)) (x₁ + x₂) := fun x₁ ↦ by
        by_cases hx : x₁ + x₂ ∈ s <;> simp [hx, add_sub_cancel_right]
      simp_rw [hind]
      exact (measurePreserving_add_right volume x₂).lintegral_comp
        (Measurable.indicator (by fun_prop) hs)
    simp_rw [hinner]
    have houter_meas : Measurable (fun x₂ ↦ ∫⁻ y, s.indicator (fun y ↦ q₁ (y - x₂)) y ∂volume) :=
      (Measurable.indicator (hq₁.comp (measurable_snd.sub measurable_fst))
        (measurable_snd hs)).lintegral_prod_right'
    rw [lintegral_withDensity_eq_lintegral_mul _ hq₂ houter_meas]
    simp only [Pi.mul_apply]
    have hmul_in : ∀ x₂ : ℝ, q₂ x₂ * (∫⁻ y, s.indicator (fun y ↦ q₁ (y - x₂)) y ∂volume) =
        ∫⁻ y, s.indicator (fun y ↦ q₁ (y - x₂) * q₂ x₂) y ∂volume := fun x₂ ↦ by
      rw [← lintegral_const_mul _ (Measurable.indicator (by fun_prop) hs)]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ s
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_comm]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
    simp_rw [hmul_in]
    have hswap_meas : Measurable (Function.uncurry fun x₂ y : ℝ ↦
        s.indicator (fun y ↦ q₁ (y - x₂) * q₂ x₂) y) :=
      Measurable.indicator ((hq₁.comp (measurable_snd.sub measurable_fst)).mul
        (hq₂.comp measurable_fst)) (measurable_snd hs)
    rw [lintegral_lintegral_swap hswap_meas.aemeasurable]
    calc ∫⁻ y, ∫⁻ x₂, s.indicator (fun y ↦ q₁ (y - x₂) * q₂ x₂) y ∂volume ∂volume
        = ∫⁻ y, s.indicator (fun y ↦ ∫⁻ x₂, q₁ (y - x₂) * q₂ x₂ ∂volume) y ∂volume := by
          refine lintegral_congr fun y ↦ ?_
          by_cases hy : y ∈ s
          · simp_rw [Set.indicator_of_mem hy]
          · simp_rw [Set.indicator_of_notMem hy]
            rw [lintegral_zero]
      _ = ∫⁻ y in s, qc y ∂volume := lintegral_indicator hs qc
  have hqc_one : ∫⁻ y, qc y = 1 := by
    have h1 := congrArg (fun m : Measure ℝ ↦ m Set.univ) hmap
    rw [Measure.map_apply (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ] at h1
    exact h1.symm
  exact ⟨hqc_meas, hqc_lc, hqc_one, hmap⟩

/-- A strictly positive linear combination `∑ j, c_j X_j` of independent random variables with
log-concave densities `p_j` admits a measurable log-concave probability density `q` integrating to
`1`. -/
theorem pi_linearComb_has_logConcave_density :
    ∀ {r : ℕ} (c : Fin (r + 1) → ℝ) (_hc : ∀ j, 0 < c j) (p : Fin (r + 1) → ℝ → ℝ)
      (_hp_meas : ∀ j, Measurable (p j)) (_hp_nn : ∀ j x, 0 ≤ p j x)
      (_hp_int : ∀ j, ∫ x, p j x = 1)
      (_hp_lc : ∀ j, TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (p j x))),
      ∃ q : ℝ → ℝ≥0∞, Measurable q ∧ TauCeti.LogConcave q ∧ ∫⁻ y, q y = 1 ∧
        (Measure.pi fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p j x)).map
          (fun x ↦ ∑ j, c j * x j) = volume.withDensity q
  | 0, c, hc, p, hp_meas, hp_nn, hp_int, hp_lc => by
    let ν : Fin 1 → Measure ℝ := fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p j x)
    have hprob : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦
      isProbabilityMeasure_withDensity_ofReal (hp_nn j) (hp_int j)
    have hproj : (Measure.pi ν).map (fun x : Fin 1 → ℝ ↦ x 0) = ν 0 := by
      ext s hs
      rw [Measure.map_apply (measurable_pi_apply 0) hs]
      have hpre : (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' s = Set.pi Set.univ (fun _ ↦ s) := by
        ext x; simp [Fin.forall_fin_one]
      rw [hpre, Measure.pi_pi]
      simp
    have hsum_eq : (fun x : Fin 1 → ℝ ↦ ∑ j, c j * x j) = (fun y ↦ c 0 * y) ∘
        (fun x : Fin 1 → ℝ ↦ x 0) := by
      ext x; simp
    have h0_meas : Measurable (fun x ↦ ENNReal.ofReal (p 0 x)) :=
      ENNReal.measurable_ofReal.comp (hp_meas 0)
    have hsc := scale_withDensity_eq (hc 0) h0_meas (hp_lc 0)
    refine ⟨fun y ↦ ENNReal.ofReal (c 0)⁻¹ * ENNReal.ofReal (p 0 ((c 0)⁻¹ * y)),
      hsc.1, hsc.2.1, hsc.2.2.1, ?_⟩
    change (Measure.pi ν).map (fun x ↦ ∑ j, c j * x j) = _
    rw [hsum_eq, ← Measure.map_map (by fun_prop : Measurable fun y : ℝ ↦ c 0 * y)
      (measurable_pi_apply 0), hproj]
    exact hsc.2.2.2
  | r + 1, c, hc, p, hp_meas, hp_nn, hp_int, hp_lc => by
    let ν : Fin (r + 1 + 1) → Measure ℝ :=
      fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p j x)
    have hprob : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦
      isProbabilityMeasure_withDensity_ofReal (hp_nn j) (hp_int j)
    have h0_meas : Measurable (fun x ↦ ENNReal.ofReal (p 0 x)) :=
      ENNReal.measurable_ofReal.comp (hp_meas 0)
    have hsc := scale_withDensity_eq (hc 0) h0_meas (hp_lc 0)
    obtain ⟨q₂, hq₂m, hq₂lc, hq₂one, hq₂map⟩ :=
      pi_linearComb_has_logConcave_density (fun j ↦ c j.succ) (fun j ↦ hc j.succ)
        (fun j ↦ p j.succ) (fun j ↦ hp_meas j.succ) (fun j ↦ hp_nn j.succ)
        (fun j ↦ hp_int j.succ) (fun j ↦ hp_lc j.succ)
    let q₁ : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (c 0)⁻¹ * ENNReal.ofReal (p 0 ((c 0)⁻¹ * y))
    have hp1 : IsProbabilityMeasure (volume.withDensity q₁) := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      exact hsc.2.2.1⟩
    have hp2 : IsProbabilityMeasure (volume.withDensity q₂) := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hq₂one]⟩
    have hcv := conv_withDensity_eq (q₁ := q₁) (q₂ := q₂) hsc.1 hq₂m hsc.2.1 hq₂lc
    let qc : ℝ → ℝ≥0∞ := fun y ↦ ∫⁻ z, q₁ (y - z) * q₂ z ∂volume
    refine ⟨qc, hcv.1, hcv.2.1, hcv.2.2.1, ?_⟩
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1 + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e (Measure.pi ν) ((ν 0).prod (Measure.pi (fun j ↦ ν j.succ))) :=
      measurePreserving_piFinSuccAbove ν 0
    let φ₁ : ℝ → ℝ := fun y ↦ c 0 * y
    let φ₂ : (Fin (r + 1) → ℝ) → ℝ := fun z ↦ ∑ j : Fin (r + 1), c j.succ * z j
    have hφ₁ : Measurable φ₁ := measurable_const.mul measurable_id
    have hφ₂ : Measurable φ₂ :=
      Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
    have hcomp : (fun x : Fin (r + 1 + 1) → ℝ ↦ ∑ j, c j * x j) =
        ((fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ (Prod.map φ₁ φ₂)) ∘ e := by
      ext x
      change ∑ j : Fin (r + 1 + 1), c j * x j =
        c 0 * x 0 + ∑ j : Fin (r + 1), c j.succ * x j.succ
      exact Fin.sum_univ_succ fun j ↦ c j * x j
    have hadd_m : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2 := by fun_prop
    have h2 : (Measure.pi (fun j ↦ ν j.succ)).map φ₂ = volume.withDensity q₂ := hq₂map
    have hprod_map : ((ν 0).prod (Measure.pi fun j ↦ ν j.succ)).map (Prod.map φ₁ φ₂) =
        ((ν 0).map φ₁).prod ((Measure.pi fun j ↦ ν j.succ).map φ₂) := by
      rw [Measure.map_prod_map (ν 0) (Measure.pi fun j ↦ ν j.succ) hφ₁ hφ₂]
    calc (Measure.pi ν).map (fun x ↦ ∑ j, c j * x j)
        = (Measure.pi ν).map (((fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ Prod.map φ₁ φ₂) ∘ e) := by
          rw [hcomp]
      _ = ((Measure.pi ν).map e).map ((fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ Prod.map φ₁ φ₂) :=
          (Measure.map_map (hadd_m.comp (hφ₁.prodMap hφ₂)) e.measurable).symm
      _ = ((ν 0).prod (Measure.pi fun j ↦ ν j.succ)).map
            ((fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ Prod.map φ₁ φ₂) := by rw [hmp.map_eq]
      _ = (((ν 0).prod (Measure.pi fun j ↦ ν j.succ)).map (Prod.map φ₁ φ₂)).map
            (fun p : ℝ × ℝ ↦ p.1 + p.2) :=
          (Measure.map_map hadd_m (hφ₁.prodMap hφ₂)).symm
      _ = (((ν 0).map φ₁).prod ((Measure.pi fun j ↦ ν j.succ).map φ₂)).map
            (fun p : ℝ × ℝ ↦ p.1 + p.2) := by rw [hprod_map]
      _ = ((volume.withDensity q₁).prod (volume.withDensity q₂)).map
            (fun p : ℝ × ℝ ↦ p.1 + p.2) := by rw [hsc.2.2.2, h2]
      _ = volume.withDensity qc := hcv.2.2.2

end Papers.arxiv_2111_11637

end
