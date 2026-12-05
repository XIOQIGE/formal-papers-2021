module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Ignacio Huerta, Gonzalo
   Robledo, "An application of a nonuniform global stability problem to the study of
   parametrized polynomial automorphisms", arXiv:2108.06416 (v8),
   https://arxiv.org/abs/2108.06416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06416.Defs
public import Papers.arxiv_2108_06416.Injectivity
public import Papers.arxiv_2108_06416.NarrowingChannelField

import PaperLib.Analysis.ODE.GlobalRay
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Papers.arxiv_2108_06416.DimensionRunawayCounterexample
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Narrowing-Channel Counterexample to Shift Forward Completeness (`arXiv:2108.06416v8`)

Formalizes the verification that the `C¹` planar narrowing-channel vector field
`narrowingChannelField` satisfies `(G1)`, `(G2)`, and `(G3*)`, while its shifted-difference ODE at
`x₀ = (0, 1)` from `z₀ = (4, 0)` blows up in finite time `log (4 / 3)`, refuting
`IsShiftForwardComplete narrowingChannelField` and showing that `(G1)` fails for
`shiftDiffField narrowingChannelField x₀`.

## Main declarations

* `Papers.«arxiv-2108.06416».satisfiesG1_narrowingChannelField`,
  `Papers.«arxiv-2108.06416».satisfiesG2_narrowingChannelField`,
  `Papers.«arxiv-2108.06416».satisfiesG3Star_narrowingChannelField`,
  `Papers.«arxiv-2108.06416».not_isShiftForwardComplete_narrowingChannelField`,
  `Papers.«arxiv-2108.06416».satisfiesG1_G2_G3Star_not_isShiftForwardComplete_counterexample`:
  planar narrowing-channel counterexample showing `(G1)`, `(G2)`, and `(G3*)` do not force
  `IsShiftForwardComplete`.

## Source correspondence

* `main.tex` (`arXiv:2108.06416v8`):
  Section 3, Theorem 1 (`\label{inyectividad}`, `\label{auxiliar-G}`, lines 832–866).

## Formalization Notes

* Theorem 1 (`\label{inyectividad}`, `main.tex:832–866`) invokes **B-NUMYC** on each
  shifted-difference system `z' = f(t, z + x) - f(t, x)` (`\label{auxiliar-G}`,
  `main.tex:851–854`) by asserting that `(G1)`, `(G2)`, and `(G3*)` pass from `f` to every
  shift `shiftDiffField f x`.
* While `(G2)` (`satisfiesG2_shiftDiffField`) and `(G3*)` (`satisfiesG3Star_shiftDiffField`)
  transfer unconditionally, global forward existence on `[t₀, +∞)` does not:
  `not_isShiftForwardComplete_narrowingChannelField` shows that for the smooth planar field
  `narrowingChannelField` satisfying `(G1)`, `(G2)`, and `(G3*)`, the shifted-difference ODE
  at `x₀ = (0, 1)` from `z₀ = (4, 0)` blows up in finite time `log (4 / 3)`, refuting
  `IsShiftForwardComplete narrowingChannelField` and `(G1)` for `shiftDiffField`
  (`satisfiesG1_G2_G3Star_not_isShiftForwardComplete_counterexample`).
-/

public section

namespace Papers.arxiv_2108_06416

open Filter Function MeasureTheory Set
open scoped NNReal Topology

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "Op " n:arg => EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)

section NarrowingChannelCounterexample

private lemma norm_euc_single {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 i

private lemma abs_apply_le_norm {n : ℕ} (x : Euc n) (i : Fin n) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma norm_euc2_le (x : Euc 2) : ‖x‖ ≤ |x 0| + |x 1| := by
  let e₀ : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : Euc 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hx : x = x 0 • e₀ + x 1 • e₁ := by
    ext i; fin_cases i <;> simp [e₀, e₁]
  calc ‖x‖
    _ = ‖x 0 • e₀ + x 1 • e₁‖ := by rw [← hx]
    _ ≤ ‖x 0 • e₀‖ + ‖x 1 • e₁‖ := norm_add_le _ _
    _ = |x 0| + |x 1| := by
        rw [norm_smul, norm_smul, norm_euc_single 0, norm_euc_single 1,
          Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one]

private lemma exists_forwardSol_narrowingChannelField {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (x₀ : Euc 2) :
    ∃ x : ℝ → Euc 2, IsForwardSol narrowingChannelField t₀ x₀ x := by
  let M : ℝ := max (2 * |x₀ 0|) 10
  have hM10 : 10 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := by linarith
  have hx0_M : |x₀ 0| ≤ M / 2 := by linarith [le_max_left (2 * |x₀ 0|) 10]
  let R : ℝ := 2 * M + |x₀ 1| + 2
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  let f_tr : ℝ → Euc 2 → Euc 2 :=
    fun s y ↦ narrowingChannelField (t₀ + s) (TauCeti.radialRetraction R y)
  have hf_cont : ∀ u : Euc 2, ContinuousOn (fun s ↦ f_tr s u) (Ici 0) := fun u ↦
    (continuous_uncurry_narrowingChannelField.comp
      ((continuous_const.add continuous_id).prodMk continuous_const)).continuousOn
  let K_lip : ℝ := 2 * narrowingChannelJacBound R
  have hf_lip : ∀ s ∈ Ici 0, ∀ u v : Euc 2, ‖f_tr s u - f_tr s v‖ ≤ K_lip * ‖u - v‖ := by
    intro s hs u v
    have hts : 0 ≤ t₀ + s := add_nonneg ht₀ hs
    have hu_mem : TauCeti.radialRetraction R u ∈ Metric.closedBall (0 : Euc 2) R :=
      TauCeti.radialRetraction_mem_closedBall hR_pos.le u
    have hv_mem : TauCeti.radialRetraction R v ∈ Metric.closedBall (0 : Euc 2) R :=
      TauCeti.radialRetraction_mem_closedBall hR_pos.le v
    have hlip_ball : ‖narrowingChannelField (t₀ + s) (TauCeti.radialRetraction R u) -
        narrowingChannelField (t₀ + s) (TauCeti.radialRetraction R v)‖ ≤
        narrowingChannelJacBound R *
          ‖TauCeti.radialRetraction R u - TauCeti.radialRetraction R v‖ :=
      (convex_closedBall (0 : Euc 2) R).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hasFDerivAt_narrowingChannelField (t₀ + s) z).differentiableAt)
        (fun z hz ↦ by
          rw [fderiv_narrowingChannelField]
          exact norm_narrowingChannelJac_le hR_pos.le hts (by simpa [dist_zero_right] using hz))
        hv_mem hu_mem
    have hret_lip : ‖TauCeti.radialRetraction R u - TauCeti.radialRetraction R v‖ ≤
        2 * ‖u - v‖ := by
      simpa [dist_eq_norm] using (TauCeti.lipschitzWith_radialRetraction hR_pos.le).dist_le_mul u v
    calc ‖f_tr s u - f_tr s v‖
      _ ≤ narrowingChannelJacBound R * (2 * ‖u - v‖) :=
          hlip_ball.trans (mul_le_mul_of_nonneg_left hret_lip
            (narrowingChannelJacBound_nonneg hR_pos.le))
      _ = K_lip * ‖u - v‖ := by dsimp only [K_lip]; ring
  obtain ⟨y, hy⟩ := ODE.exists_isGlobalODESolutionIci (L := fun _ ↦ K_lip) continuousOn_const
    hf_cont hf_lip x₀
  have hy1_le : ∀ s ≥ 0, |y s 1| ≤ |x₀ 1| := by
    let c₁ : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let V : ℝ → ℝ := fun s ↦ (y s 1) ^ 2
    let V' : ℝ → ℝ := fun s ↦ -2 * min 1 (R / ‖y s‖) * (y s 1) ^ 2
    have hV_cont : ContinuousOn V (Ici 0) :=
      (continuous_pow 2).comp_continuousOn (c₁.continuous.comp_continuousOn hy.continuousOn)
    have hVd : ∀ s ∈ Ici 0, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦ by
      have hy1_d : HasDerivWithinAt (fun r ↦ y r 1) (f_tr s (y s) 1) (Ici s) s :=
        c₁.hasFDerivAt.comp_hasDerivWithinAt s
          ((hy.hasDerivWithinAt hs).mono (Ici_subset_Ici.mpr hs))
      refine (hy1_d.pow 2).congr_deriv ?_
      have hf1 : f_tr s (y s) 1 = -(min 1 (R / ‖y s‖) * y s 1) := by
        dsimp only [f_tr]
        rw [narrowingChannelField_apply_one, TauCeti.radialRetraction_def, PiLp.smul_apply,
          smul_eq_mul]
      rw [hf1]; dsimp only [V']; ring
    have hdec : ∀ s ∈ Ici 0, V s ≤ (x₀ 1) ^ 2 + 1 → V' s ≤ 0 := fun s _ _ ↦ by
      have hmin : 0 ≤ min 1 (R / ‖y s‖) :=
        le_min zero_le_one (div_nonneg hR_pos.le (norm_nonneg _))
      dsimp only [V']; nlinarith [sq_nonneg (y s 1)]
    have hanti := (ODE.antitoneOn_of_hasDerivWithinAt_nonpos_below_barrier hV_cont hVd
      (by dsimp only [V]; rw [hy.apply_zero]; linarith) hdec).2
    intro s hs
    have hle_sq : (y s 1) ^ 2 ≤ (x₀ 1) ^ 2 := by
      simpa only [V, hy.apply_zero] using hanti le_rfl hs hs
    exact sq_le_sq.mp hle_sq
  have hy0_lt : ∀ s ≥ 0, |y s 0| < 2 * M := by
    by_contra hnot
    push Not at hnot
    obtain ⟨s_bad, hs_bad0, hs_bad_ge⟩ := hnot
    let S₀ : Set ℝ := Icc 0 s_bad ∩ (fun s ↦ |y s 0|) ⁻¹' Ici (2 * M)
    have hc_y0 : ContinuousOn (fun s ↦ |y s 0|) (Icc 0 s_bad) :=
      continuous_abs.comp_continuousOn
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
          (hy.continuousOn_Icc s_bad))
    have hS₀_closed : IsClosed S₀ :=
      hc_y0.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS₀_bdd : BddBelow S₀ := ⟨0, fun _ h ↦ h.1.1⟩
    let t_hit : ℝ := sInf S₀
    have ht_hit_mem : t_hit ∈ S₀ :=
      hS₀_closed.csInf_mem ⟨s_bad, ⟨hs_bad0, le_rfl⟩, hs_bad_ge⟩ hS₀_bdd
    have ht_hit_pos : 0 < t_hit := by
      by_contra h0
      have h0eq : t_hit = 0 := le_antisymm (not_lt.mp h0) ht_hit_mem.1.1
      have h2M : 2 * M ≤ |y 0 0| := h0eq ▸ ht_hit_mem.2
      rw [hy.apply_zero] at h2M
      linarith
    have hy0_lt_before : ∀ s ∈ Ico 0 t_hit, |y s 0| < 2 * M := fun s hs ↦ by
      by_contra hs_ge
      exact (csInf_le hS₀_bdd ⟨⟨hs.1, hs.2.le.trans ht_hit_mem.1.2⟩, not_lt.mp hs_ge⟩).not_gt
        hs.2
    have hy0_eq_hit : |y t_hit 0| = 2 * M := by
      refine le_antisymm ?_ ht_hit_mem.2
      have hlim : Tendsto (fun s ↦ |y s 0|) (𝓝[<] t_hit) (𝓝 |y t_hit 0|) := by
        have hcw := (continuous_abs.comp_continuousOn
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
            (hy.continuousOn_Icc t_hit))).continuousWithinAt ⟨ht_hit_pos.le, le_rfl⟩
        exact hcw.tendsto.mono_left (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [Ioo_mem_nhdsLT ht_hit_pos] with s hs; exact ⟨hs.1.le, hs.2.le⟩))
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT ht_hit_pos] with s hs
      exact (hy0_lt_before s ⟨hs.1.le, hs.2⟩).le
    have hy_norm_lt_R : ∀ s ∈ Icc 0 t_hit, ‖y s‖ < R := fun s hs ↦ by
      have hs0 : |y s 0| ≤ 2 * M := by
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · exact hy0_eq_hit.le
        · exact (hy0_lt_before s ⟨hs.1, hlt⟩).le
      calc ‖y s‖
        _ ≤ |y s 0| + |y s 1| := norm_euc2_le (y s)
        _ ≤ 2 * M + |x₀ 1| := add_le_add hs0 (hy1_le s hs.1)
        _ < R := by dsimp only [R]; linarith
    have hy_deriv_Ioo : ∀ s ∈ Ioo 0 t_hit,
        HasDerivAt y (narrowingChannelField (t₀ + s) (y s)) s := fun s hs ↦ by
      have hret : TauCeti.radialRetraction R (y s) = y s :=
        TauCeti.radialRetraction_of_norm_le (hy_norm_lt_R s ⟨hs.1.le, hs.2.le⟩).le
      simpa only [f_tr, hret] using hy.hasDerivAt hs.1
    have hy0_cont_Icc : ContinuousOn (fun s ↦ y s 0) (Icc 0 t_hit) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (hy.continuousOn_Icc t_hit)
    have hy1_cont_Icc : ContinuousOn (fun s ↦ y s 1) (Icc 0 t_hit) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
        (hy.continuousOn_Icc t_hit)
    have hy0_deriv_Ioo : ∀ s ∈ Ioo 0 t_hit,
        HasDerivAt (fun r ↦ y r 0) (narrowingChannelField (t₀ + s) (y s) 0) s := fun s hs ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt s (hy_deriv_Ioo s hs)
    have hy1_deriv_Ioo : ∀ s ∈ Ioo 0 t_hit, HasDerivAt (fun r ↦ y r 1) (-(y s 1)) s :=
      fun s hs ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt s
          (hy_deriv_Ioo s hs)).congr_deriv (narrowingChannelField_apply_one _ _)
    have hy_hit_pos : y t_hit 0 = 2 * M := by
      rcases eq_or_eq_neg_of_abs_eq hy0_eq_hit with hpos | hneg
      · exact hpos
      · exfalso
        let S_neg : Set ℝ := Icc 0 t_hit ∩ (fun s ↦ y s 0) ⁻¹' Ici (-M)
        have hSn_closed : IsClosed S_neg :=
          hy0_cont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        have h0_in : (0 : ℝ) ∈ S_neg := by
          refine ⟨⟨le_rfl, ht_hit_pos.le⟩, ?_⟩
          change -M ≤ y 0 0; rw [hy.apply_zero]; linarith [(abs_le.mp hx0_M).1]
        have hSn_bdd : BddAbove S_neg := ⟨t_hit, fun _ h ↦ h.1.2⟩
        let t₁ : ℝ := sSup S_neg
        have ht₁_mem : t₁ ∈ S_neg := hSn_closed.csSup_mem ⟨0, h0_in⟩ hSn_bdd
        have ht₁_lt : t₁ < t_hit := lt_of_le_of_ne ht₁_mem.1.2 fun heq ↦ by
          have hmem : -M ≤ y t₁ 0 := ht₁_mem.2
          rw [heq, hneg] at hmem; linarith
        have hy0_lt_M : ∀ s ∈ Ioc t₁ t_hit, y s 0 < -M := fun s hs ↦ by
          by_contra hs_ge
          exact (le_csSup hSn_bdd ⟨⟨ht₁_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hs_ge⟩).not_gt
            hs.1
        have hy_t₁_eq : y t₁ 0 = -M := by
          refine le_antisymm ?_ ht₁_mem.2
          have hlim : Tendsto (fun s ↦ y s 0) (𝓝[>] t₁) (𝓝 (y t₁ 0)) := by
            have hcw :=
              (hy0_cont_Icc.mono (Icc_subset_Icc_left ht₁_mem.1.1)).continuousWithinAt
                ⟨le_rfl, ht₁_lt.le⟩
            exact hcw.tendsto.mono_left (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
              (by filter_upwards [Ioo_mem_nhdsGT ht₁_lt] with s hs; exact ⟨hs.1.le, hs.2.le⟩))
          refine le_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsGT ht₁_lt] with s hs
          exact (hy0_lt_M s ⟨hs.1, hs.2.le⟩).le
        have hsub_Icc : Icc t₁ t_hit ⊆ Icc 0 t_hit := Icc_subset_Icc_left ht₁_mem.1.1
        have hmvt := (convex_Icc t₁ t_hit).mul_sub_le_image_sub_of_le_deriv
          (hy0_cont_Icc.mono hsub_Icc)
          (fun s hs ↦ (hy0_deriv_Ioo s (by
            rw [interior_Icc] at hs
            exact ⟨ht₁_mem.1.1.trans_lt hs.1, hs.2⟩)).differentiableAt.differentiableWithinAt)
          (C := M)
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            have hs0 : s ∈ Ioo 0 t_hit := ⟨ht₁_mem.1.1.trans_lt hs.1, hs.2⟩
            rw [(hy0_deriv_Ioo s hs0).deriv, narrowingChannelField_apply_zero]
            have hneg_s : y s 0 < -M := hy0_lt_M s ⟨hs.1, hs.2.le⟩
            have heta_arg : Real.exp (-(t₀ + s)) * y s 0 ≤ 1 :=
              (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith)).trans zero_le_one
            rw [narrowingChannelEta_of_le_one heta_arg]
            linarith)
          t₁ ⟨le_rfl, ht₁_lt.le⟩ t_hit ⟨ht₁_lt.le, le_rfl⟩ ht₁_lt.le
        rw [hneg, hy_t₁_eq] at hmvt
        nlinarith
    let S_pos : Set ℝ := Icc 0 t_hit ∩ (fun s ↦ y s 0) ⁻¹' Iic M
    have hSp_closed : IsClosed S_pos :=
      hy0_cont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have h0_pos : (0 : ℝ) ∈ S_pos := by
      refine ⟨⟨le_rfl, ht_hit_pos.le⟩, ?_⟩
      change y 0 0 ≤ M; rw [hy.apply_zero]; linarith [(abs_le.mp hx0_M).2]
    have hSp_bdd : BddAbove S_pos := ⟨t_hit, fun _ h ↦ h.1.2⟩
    let t_enter : ℝ := sSup S_pos
    have ht_enter_mem : t_enter ∈ S_pos := hSp_closed.csSup_mem ⟨0, h0_pos⟩ hSp_bdd
    have ht_enter_lt : t_enter < t_hit := lt_of_le_of_ne ht_enter_mem.1.2 fun heq ↦ by
      have hmem : y t_enter 0 ≤ M := ht_enter_mem.2
      rw [heq, hy_hit_pos] at hmem; linarith
    have hy0_gt_M : ∀ s ∈ Ioc t_enter t_hit, M < y s 0 := fun s hs ↦ by
      by_contra hs_le
      exact (le_csSup hSp_bdd ⟨⟨ht_enter_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hs_le⟩).not_gt
        hs.1
    have hy_enter_eq : y t_enter 0 = M := by
      refine le_antisymm ht_enter_mem.2 ?_
      have hlim : Tendsto (fun s ↦ y s 0) (𝓝[>] t_enter) (𝓝 (y t_enter 0)) := by
        have hcw :=
          (hy0_cont_Icc.mono (Icc_subset_Icc_left ht_enter_mem.1.1)).continuousWithinAt
            ⟨le_rfl, ht_enter_lt.le⟩
        exact hcw.tendsto.mono_left (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [Ioo_mem_nhdsGT ht_enter_lt] with s hs; exact ⟨hs.1.le, hs.2.le⟩))
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT ht_enter_lt] with s hs
      exact (hy0_gt_M s ⟨hs.1, hs.2.le⟩).le
    have hy0_ge_M_Icc : ∀ s ∈ Icc t_enter t_hit, M ≤ y s 0 := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · exact hy_enter_eq.ge
      · exact (hy0_gt_M s ⟨hlt, hs.2⟩).le
    have hq_cont : ContinuousOn (fun s ↦ ((1 + (y s 0) ^ 4) * (y s 1 - 1)) ^ 2)
        (Icc t_enter t_hit) :=
      (((continuousOn_const.add ((hy0_cont_Icc.mono (Icc_subset_Icc_left ht_enter_mem.1.1)).pow
        4)).mul ((hy1_cont_Icc.mono (Icc_subset_Icc_left ht_enter_mem.1.1)).sub
          continuousOn_const)).pow 2)
    have hkill_psi : ∀ s ∈ Icc t_enter t_hit, 2 / M ^ 4 ≤ |y s 1 - 1| →
        2 < ((1 + (y s 0) ^ 4) * (y s 1 - 1)) ^ 2 := fun s hs hy1_far ↦ by
      have hM4_pos : 0 < M ^ 4 := by positivity
      have hy0_pow : M ^ 4 ≤ (y s 0) ^ 4 := pow_le_pow_left₀ hM_pos.le (hy0_ge_M_Icc s hs) 4
      have harg : 2 < |(1 + (y s 0) ^ 4) * (y s 1 - 1)| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        calc (2 : ℝ) = M ^ 4 * (2 / M ^ 4) := by field_simp [hM4_pos.ne']
          _ < (1 + M ^ 4) * (2 / M ^ 4) := by
              have : 0 < 2 / M ^ 4 := by positivity
              nlinarith
          _ ≤ (1 + (y s 0) ^ 4) * |y s 1 - 1| := by gcongr
      have hsq : 4 < ((1 + (y s 0) ^ 4) * (y s 1 - 1)) ^ 2 := by
        rw [← sq_abs]
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ < |(1 + (y s 0) ^ 4) * (y s 1 - 1)| ^ 2 := sq_lt_sq' (by linarith) harg
      linarith
    have hdec_sub : ∀ a b : ℝ, t_enter ≤ a → a < b → b ≤ t_hit →
        (∀ s ∈ Icc a b, 2 ≤ ((1 + (y s 0) ^ 4) * (y s 1 - 1)) ^ 2) →
        y b 0 - y a 0 ≤ -M * (b - a) := fun a b ha hab hb hq2 ↦ by
      have hsub : Icc a b ⊆ Icc t_enter t_hit := Icc_subset_Icc ha hb
      refine (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
        (hy0_cont_Icc.mono (hsub.trans (Icc_subset_Icc_left ht_enter_mem.1.1)))
        (fun s hs ↦ (hy0_deriv_Ioo s (by
          rw [interior_Icc] at hs
          exact ⟨ht_enter_mem.1.1.trans_lt (lt_of_le_of_lt ha hs.1),
            hs.2.trans_le hb⟩)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hs_mem : s ∈ Icc a b := ⟨hs.1.le, hs.2.le⟩
          have hs0 : s ∈ Ioo 0 t_hit :=
            ⟨ht_enter_mem.1.1.trans_lt (lt_of_le_of_lt ha hs.1), hs.2.trans_le hb⟩
          rw [(hy0_deriv_Ioo s hs0).deriv, narrowingChannelField_apply_zero,
            narrowingChannelPsi_of_two_le_sq (hq2 s hs_mem), mul_zero, add_zero]
          linarith [hy0_ge_M_Icc s (hsub hs_mem)])
        a ⟨le_rfl, hab.le⟩ b ⟨hab.le, le_rfl⟩ hab.le
    have hy1_enter_close : |y t_enter 1 - 1| < 2 / M ^ 4 := by
      by_contra hfar
      have hgt2 := hkill_psi t_enter ⟨le_rfl, ht_enter_lt.le⟩ (not_lt.mp hfar)
      obtain ⟨U, hU_open, htU, hU_sub⟩ := mem_nhdsWithin.mp
        ((hq_cont.continuousWithinAt ⟨le_rfl, ht_enter_lt.le⟩).eventually (Ioi_mem_nhds hgt2))
      obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hU_open t_enter htU
      let δ : ℝ := min (δ₀ / 2) (t_hit - t_enter)
      have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (sub_pos.mpr ht_enter_lt)
      have hsub := hdec_sub t_enter (t_enter + δ) le_rfl (by linarith)
        (by linarith [min_le_right (δ₀ / 2) (t_hit - t_enter)]) fun s hs ↦ by
          have hs_U : s ∈ U := hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
            linarith [hs.2, min_le_left (δ₀ / 2) (t_hit - t_enter)])
          exact (hU_sub ⟨hs_U, hs.1,
            hs.2.trans (by linarith [min_le_right (δ₀ / 2) (t_hit - t_enter)])⟩).le
      have hgt_M := hy0_gt_M (t_enter + δ)
        ⟨by linarith, by linarith [min_le_right (δ₀ / 2) (t_hit - t_enter)]⟩
      rw [hy_enter_eq] at hsub
      nlinarith
    have hy1_hit_close : |y t_hit 1 - 1| < 2 / M ^ 4 := by
      by_contra hfar
      have hgt2 := hkill_psi t_hit ⟨ht_enter_lt.le, le_rfl⟩ (not_lt.mp hfar)
      obtain ⟨U, hU_open, htU, hU_sub⟩ := mem_nhdsWithin.mp
        ((hq_cont.continuousWithinAt ⟨ht_enter_lt.le, le_rfl⟩).eventually (Ioi_mem_nhds hgt2))
      obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hU_open t_hit htU
      let δ : ℝ := min (δ₀ / 2) (t_hit - t_enter)
      have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (sub_pos.mpr ht_enter_lt)
      have hsub := hdec_sub (t_hit - δ) t_hit
        (by linarith [min_le_right (δ₀ / 2) (t_hit - t_enter)]) (by linarith) le_rfl fun s hs ↦ by
          have hs_U : s ∈ U := hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
            linarith [hs.1, min_le_left (δ₀ / 2) (t_hit - t_enter)])
          exact (hU_sub ⟨hs_U,
            (by linarith [hs.1, min_le_right (δ₀ / 2) (t_hit - t_enter)]), hs.2⟩).le
      have hlt_2M : y (t_hit - δ) 0 < 2 * M := (le_abs_self _).trans_lt
        (hy0_lt_before (t_hit - δ)
          ⟨ht_enter_mem.1.1.trans (by linarith [min_le_right (δ₀ / 2) (t_hit - t_enter)]),
            by linarith⟩)
      rw [hy_hit_pos] at hsub
      nlinarith
    have hy1_formula : ∀ s ∈ Icc 0 t_hit, y s 1 = x₀ 1 * Real.exp (-s) := by
      let g : ℝ → ℝ := fun s ↦ Real.exp s * y s 1
      have hg_cont : ContinuousOn g (Icc 0 t_hit) :=
        Real.continuous_exp.continuousOn.mul hy1_cont_Icc
      have hg_deriv : ∀ s ∈ interior (Icc 0 t_hit), HasDerivAt g 0 s := fun s hs ↦ by
        rw [interior_Icc] at hs
        refine ((Real.hasDerivAt_exp s).mul (hy1_deriv_Ioo s hs)).congr_deriv ?_
        ring
      have hg_le : ∀ s ∈ Icc 0 t_hit, g s ≤ g 0 := fun s hs ↦ by
        have h := (convex_Icc 0 t_hit).image_sub_le_mul_sub_of_deriv_le hg_cont
          (fun r hr ↦ (hg_deriv r hr).differentiableAt.differentiableWithinAt)
          (fun r hr ↦ by rw [(hg_deriv r hr).deriv])
          0 ⟨le_rfl, ht_hit_pos.le⟩ s hs hs.1
        linarith
      have hg_ge : ∀ s ∈ Icc 0 t_hit, g 0 ≤ g s := fun s hs ↦ by
        have h := (convex_Icc 0 t_hit).mul_sub_le_image_sub_of_le_deriv hg_cont
          (fun r hr ↦ (hg_deriv r hr).differentiableAt.differentiableWithinAt)
          (fun r hr ↦ by rw [(hg_deriv r hr).deriv])
          0 ⟨le_rfl, ht_hit_pos.le⟩ s hs hs.1
        linarith
      intro s hs
      have hgs : g s = g 0 := le_antisymm (hg_le s hs) (hg_ge s hs)
      dsimp only [g] at hgs
      rw [Real.exp_zero, one_mul, hy.apply_zero] at hgs
      calc y s 1
        _ = Real.exp (-s) * (Real.exp s * y s 1) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ = Real.exp (-s) * x₀ 1 := by rw [hgs]
        _ = x₀ 1 * Real.exp (-s) := mul_comm _ _
    have hy1_hit_half : 1 / 2 < y t_hit 1 := by
      have h1 := (abs_lt.mp hy1_hit_close).1
      have hM4 : 2 / M ^ 4 ≤ 2 / 10 ^ 4 := by gcongr
      norm_num at hM4
      linarith
    have hy1_enter_gt_hit : (t_hit - t_enter) / 2 ≤ y t_enter 1 - y t_hit 1 := by
      have h_enter : y t_enter 1 = x₀ 1 * Real.exp (-t_enter) :=
        hy1_formula t_enter ht_enter_mem.1
      have h_hit : y t_hit 1 = x₀ 1 * Real.exp (-t_hit) :=
        hy1_formula t_hit ⟨ht_hit_pos.le, le_rfl⟩
      have hrel : y t_enter 1 = Real.exp (t_hit - t_enter) * y t_hit 1 := by
        rw [h_enter, h_hit]
        calc x₀ 1 * Real.exp (-t_enter)
          _ = x₀ 1 * (Real.exp (t_hit - t_enter) * Real.exp (-t_hit)) := by
              rw [← Real.exp_add]; congr 2; ring
          _ = Real.exp (t_hit - t_enter) * (x₀ 1 * Real.exp (-t_hit)) := by ring
      have hexp := Real.add_one_le_exp (t_hit - t_enter)
      rw [hrel]
      nlinarith
    have hdt_upper : t_hit - t_enter < 8 / M ^ 4 := by
      have hdiff : y t_enter 1 - y t_hit 1 < 4 / M ^ 4 := by
        have he := (abs_lt.mp hy1_enter_close).2
        have hh := (abs_lt.mp hy1_hit_close).1
        calc y t_enter 1 - y t_hit 1
          _ < (1 + 2 / M ^ 4) - (1 - 2 / M ^ 4) := by linarith
          _ = 4 / M ^ 4 := by ring
      calc t_hit - t_enter
        _ = 2 * ((t_hit - t_enter) / 2) := by ring
        _ ≤ 2 * (y t_enter 1 - y t_hit 1) := by linarith
        _ < 2 * (4 / M ^ 4) := by linarith
        _ = 8 / M ^ 4 := by ring
    have hdt_lower : M ≤ 4 * M ^ 2 * (t_hit - t_enter) := by
      have hsub : Icc t_enter t_hit ⊆ Icc 0 t_hit := Icc_subset_Icc_left ht_enter_mem.1.1
      have hmvt := (convex_Icc t_enter t_hit).image_sub_le_mul_sub_of_deriv_le
        (hy0_cont_Icc.mono hsub)
        (fun s hs ↦ (hy0_deriv_Ioo s (by
          rw [interior_Icc] at hs
          exact ⟨ht_enter_mem.1.1.trans_lt hs.1, hs.2⟩)).differentiableAt.differentiableWithinAt)
        (C := 4 * M ^ 2)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hs_Icc : s ∈ Icc t_enter t_hit := ⟨hs.1.le, hs.2.le⟩
          have hs0 : s ∈ Ioo 0 t_hit := ⟨ht_enter_mem.1.1.trans_lt hs.1, hs.2⟩
          rw [(hy0_deriv_Ioo s hs0).deriv, narrowingChannelField_apply_zero]
          have hy0_pos : 0 ≤ y s 0 := hM_pos.le.trans (hy0_ge_M_Icc s hs_Icc)
          have hy0_2M : y s 0 ≤ 2 * M := by
            rcases eq_or_lt_of_le hs.2.le with rfl | hlt
            · exact hy_hit_pos.le
            · exact (le_abs_self _).trans (hy0_lt_before s ⟨hs0.1.le, hlt⟩).le
          have hsq_2M : (y s 0) ^ 2 ≤ 4 * M ^ 2 := by nlinarith
          have heta1 := narrowingChannelEta_le_one (Real.exp (-(t₀ + s)) * y s 0)
          have hpsi0 := narrowingChannelPsi_nonneg ((1 + (y s 0) ^ 4) * (y s 1 - 1))
          have hpsi1 := narrowingChannelPsi_le_one ((1 + (y s 0) ^ 4) * (y s 1 - 1))
          have hprod : narrowingChannelEta (Real.exp (-(t₀ + s)) * y s 0) *
              narrowingChannelPsi ((1 + (y s 0) ^ 4) * (y s 1 - 1)) ≤ 1 := by
            calc narrowingChannelEta _ * narrowingChannelPsi _
              _ ≤ 1 * 1 := mul_le_mul heta1 hpsi1 hpsi0 zero_le_one
              _ = 1 := mul_one 1
          have hterm : (y s 0) ^ 2 *
              narrowingChannelEta (Real.exp (-(t₀ + s)) * y s 0) *
                narrowingChannelPsi ((1 + (y s 0) ^ 4) * (y s 1 - 1)) ≤ 4 * M ^ 2 := by
            rw [mul_assoc]
            calc (y s 0) ^ 2 * (narrowingChannelEta _ * narrowingChannelPsi _)
              _ ≤ (y s 0) ^ 2 * 1 := mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
              _ ≤ 4 * M ^ 2 := by linarith
          linarith)
        t_enter ⟨le_rfl, ht_enter_lt.le⟩ t_hit ⟨ht_enter_lt.le, le_rfl⟩ ht_enter_lt.le
      rw [hy_hit_pos, hy_enter_eq] at hmvt
      linarith
    have hM4_pos : 0 < M ^ 4 := by positivity
    have hcontra : M < 4 * M ^ 2 * (8 / M ^ 4) :=
      lt_of_le_of_lt hdt_lower (mul_lt_mul_of_pos_left hdt_upper (by positivity))
    have hM3_lt : M ^ 3 < 32 := by
      have hmul := mul_lt_mul_of_pos_right hcontra (by positivity : 0 < M ^ 2)
      have h1 : 4 * M ^ 2 * (8 / M ^ 4) * M ^ 2 = 32 := by field_simp [hM_pos.ne']; ring
      nlinarith
    have hM3_ge : 1000 ≤ M ^ 3 := by
      have : (10 : ℝ) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by norm_num) hM10 3
      norm_num at this; exact this
    linarith
  let x : ℝ → Euc 2 := fun t ↦ y (t - t₀)
  refine ⟨x, isForwardSol_iff.mpr ⟨by simp [x, hy.apply_zero], fun t ht ↦ ?_⟩⟩
  have hs : t - t₀ ∈ Ici (0 : ℝ) := sub_nonneg.mpr ht
  have hnorm_lt : ‖y (t - t₀)‖ < R := by
    calc ‖y (t - t₀)‖
      _ ≤ |y (t - t₀) 0| + |y (t - t₀) 1| := norm_euc2_le _
      _ ≤ 2 * M + |x₀ 1| := add_le_add (hy0_lt (t - t₀) hs).le (hy1_le (t - t₀) hs)
      _ < R := by dsimp only [R]; linarith
  have hret : TauCeti.radialRetraction R (y (t - t₀)) = y (t - t₀) :=
    TauCeti.radialRetraction_of_norm_le hnorm_lt.le
  have hmaps : MapsTo (fun u : ℝ ↦ u - t₀) (Ici t₀) (Ici 0) := fun u hu ↦ sub_nonneg.mpr hu
  have hcomp := ((hy.hasDerivWithinAt hs).scomp t
    ((hasDerivAt_id t).sub_const t₀).hasDerivWithinAt hmaps).congr_deriv (one_smul ℝ _)
  refine hcomp.congr_deriv ?_
  dsimp only [f_tr, x]
  rw [hret, add_sub_cancel]

/-- `narrowingChannelField` satisfies `(G1)`. -/
theorem satisfiesG1_narrowingChannelField : SatisfiesG1 narrowingChannelField := by
  rw [satisfiesG1_iff]
  refine ⟨continuous_uncurry_narrowingChannelField.continuousOn, fun t _ ↦ ?_,
    continuous_narrowingChannelJac.continuousOn.congr fun p _ ↦
      fderiv_narrowingChannelField p.1 p.2,
    fun t₀ ht₀ x₀ ↦ exists_forwardSol_narrowingChannelField ht₀ x₀⟩
  exact contDiff_one_iff_hasFDerivAt.mpr
    ⟨_, continuous_narrowingChannelJac.comp (continuous_const.prodMk continuous_id),
      hasFDerivAt_narrowingChannelField t⟩

/-- `narrowingChannelField` satisfies `(G2)`. -/
theorem satisfiesG2_narrowingChannelField : SatisfiesG2 narrowingChannelField :=
  satisfiesG2_iff.mpr fun _ _ ↦ by
    rw [narrowingChannelField_def]
    simp

/-- `narrowingChannelField` satisfies `(G3*)`: along every bounded piecewise continuous curve
`ω`, `fderiv` equals `-id` for `t ≥ log (max 1 (B + 1))`. -/
theorem satisfiesG3Star_narrowingChannelField : SatisfiesG3Star narrowingChannelField := by
  rw [satisfiesG3Star_iff]
  intro ω hω
  let A : ℝ → Op 2 := fun t ↦ fderiv ℝ (narrowingChannelField t) (ω t)
  have hA_loc : LocallyIntegrableOn A (Ici 0) volume :=
    satisfiesG1_narrowingChannelField.locallyIntegrableOn_fderiv_comp
      hω.isPiecewiseContinuousOnIci
  obtain ⟨_, B, hB⟩ := isBoundedPiecewiseContinuous_iff.mp hω
  let B' : ℝ := max 1 (max B 0 + 1)
  have hB'1 : 1 ≤ B' := le_max_left _ _
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one hB'1
  let T : ℝ := Real.log B'
  have hT0 : 0 ≤ T := Real.log_nonneg hB'1
  refine nonuniformSpectrum_subset_Iio_zero_of_eq_neg_id_tail hA_loc hT0
    (narrowingChannelJacBound_nonneg (le_max_right B 0))
    (fun τ hτ ↦ by
      change ‖fderiv ℝ (narrowingChannelField τ) (ω τ)‖ ≤ narrowingChannelJacBound (max B 0)
      rw [fderiv_narrowingChannelField]
      exact norm_narrowingChannelJac_le (le_max_right B 0) hτ.1
        ((hB τ hτ.1).trans (le_max_left B 0)))
    fun τ hτ ↦ ?_
  have hτ0 : 0 ≤ τ := hT0.trans hτ
  have hexp_le : B' ≤ Real.exp τ := by
    rw [← Real.exp_log hB'_pos]; exact Real.exp_le_exp.mpr hτ
  have hω_le : ω τ 0 ≤ B' := by
    calc ω τ 0
      _ ≤ |ω τ 0| := le_abs_self _
      _ ≤ ‖ω τ‖ := abs_apply_le_norm (ω τ) 0
      _ ≤ B := hB τ hτ0
      _ ≤ B' := (le_max_left B 0).trans ((by linarith : max B 0 ≤ max B 0 + 1).trans
          (le_max_right _ _))
  have hs_le : Real.exp (-τ) * ω τ 0 ≤ 1 := by
    calc Real.exp (-τ) * ω τ 0
      _ ≤ Real.exp (-τ) * B' := mul_le_mul_of_nonneg_left hω_le (Real.exp_nonneg _)
      _ ≤ Real.exp (-τ) * Real.exp τ := mul_le_mul_of_nonneg_left hexp_le (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  change fderiv ℝ (narrowingChannelField τ) (ω τ) = _
  rw [fderiv_narrowingChannelField, narrowingChannelJac_of_le_one hs_le]

/-- At shift `x₀ = (0, 1)` and initial state `z₀ = (4, 0)` at `t₀ = 0`, the shifted-difference
system of `narrowingChannelField` blows up in finite time `log (4 / 3)`, so
`IsShiftForwardComplete narrowingChannelField` fails. -/
theorem not_isShiftForwardComplete_narrowingChannelField :
    ¬ IsShiftForwardComplete narrowingChannelField := by
  intro hfc
  let e₀ : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : Euc 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let x₀ : Euc 2 := e₁
  let z₀ : Euc 2 := (4 : ℝ) • e₀
  obtain ⟨z, hz⟩ := isShiftForwardComplete_iff.mp hfc x₀ 0 le_rfl z₀
  let T_blow : ℝ := Real.log (4 / 3)
  have hT_pos : 0 < T_blow := Real.log_pos (by norm_num)
  let w₀ : ℝ → ℝ := fun t ↦ (1 - (3 / 4 : ℝ) * Real.exp t)⁻¹
  let w : ℝ → Euc 2 := fun t ↦ w₀ t • e₀
  have hg_pos : ∀ t < T_blow, 0 < 1 - (3 / 4 : ℝ) * Real.exp t := fun t ht ↦ by
    have hexp_lt : Real.exp t < 4 / 3 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)]
      exact Real.exp_lt_exp.mpr ht
    linarith
  have hw_init : w 0 = z₀ := by
    have hw0_zero : w₀ 0 = 4 := by dsimp only [w₀]; norm_num
    dsimp only [w, z₀]; rw [hw0_zero]
  have hw_deriv : ∀ t ∈ Ico 0 T_blow,
      HasDerivAt w (shiftDiffField narrowingChannelField x₀ t (w t)) t := fun t ht ↦ by
    have hgt : 0 < 1 - (3 / 4 : ℝ) * Real.exp t := hg_pos t ht.2
    have hd_g : HasDerivAt (fun s : ℝ ↦ 1 - (3 / 4 : ℝ) * Real.exp s)
        (-(3 / 4 : ℝ) * Real.exp t) t := by
      refine ((hasDerivAt_const t (1 : ℝ)).sub
        ((Real.hasDerivAt_exp t).const_mul (3 / 4 : ℝ))).congr_deriv ?_
      ring
    have hd_w0 : HasDerivAt w₀ (-w₀ t + (w₀ t) ^ 2) t := by
      refine (hd_g.inv hgt.ne').congr_deriv ?_
      dsimp only [w₀]
      field_simp [hgt.ne']
      ring
    have hexp_ge1 : 1 ≤ Real.exp t := Real.one_le_exp ht.1
    have hprod_le : Real.exp t * (1 - (3 / 4 : ℝ) * Real.exp t) ≤ 1 / 4 := by
      have hsq : 0 ≤ (3 * Real.exp t - 1) * (Real.exp t - 1) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hprod_pos : 0 < Real.exp t * (1 - (3 / 4 : ℝ) * Real.exp t) :=
      mul_pos (Real.exp_pos t) hgt
    have heta_ge2 : 2 ≤ Real.exp (-t) * w₀ t := by
      have heq : Real.exp (-t) * w₀ t =
          (Real.exp t * (1 - (3 / 4 : ℝ) * Real.exp t))⁻¹ := by
        dsimp only [w₀]; rw [Real.exp_neg, mul_inv, mul_comm (Real.exp t)⁻¹]
      rw [heq]
      have hinv := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 1 / 4) hprod_pos).mpr hprod_le
      have h4 : (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
      linarith
    have hfield : shiftDiffField narrowingChannelField x₀ t (w t) =
        (-w₀ t + (w₀ t) ^ 2) • e₀ := by
      ext i
      fin_cases i
      · have hw0 : (w t + x₀) 0 = w₀ t := by simp [w, x₀, e₀, e₁]
        have hw1 : (w t + x₀) 1 = 1 := by simp [w, x₀, e₀, e₁]
        have hx00 : x₀ 0 = 0 := by simp [x₀, e₁]
        have hx01 : x₀ 1 = 1 := by simp [x₀, e₁]
        change (shiftDiffField narrowingChannelField x₀ t (w t)) 0 =
          ((-w₀ t + (w₀ t) ^ 2) • e₀) 0
        rw [shiftDiffField_apply, PiLp.sub_apply, narrowingChannelField_apply_zero,
          narrowingChannelField_apply_zero, hw0, hw1, hx00, hx01]
        simp only [sub_self, mul_zero, narrowingChannelPsi_zero,
          narrowingChannelEta_of_two_le heta_ge2, mul_one, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, neg_zero, zero_mul, add_zero, sub_zero,
          PiLp.smul_apply, smul_eq_mul, e₀]
        simp
      · change (shiftDiffField narrowingChannelField x₀ t (w t)) 1 =
          ((-w₀ t + (w₀ t) ^ 2) • e₀) 1
        simp [shiftDiffField_apply, narrowingChannelField_apply_one, w, x₀, e₀, e₁]
    rw [hfield]
    exact hd_w0.smul_const e₀
  have hz_eq_w : ∀ τ ∈ Ico 0 T_blow, z τ = w τ := fun τ hτ ↦ by
    have hz_c : ContinuousOn z (Icc 0 τ) := hz.continuousOn.mono Icc_subset_Ici_self
    have hw_c : ContinuousOn w (Icc 0 τ) := fun s hs ↦
      (hw_deriv s ⟨hs.1, hs.2.trans_lt hτ.2⟩).continuousAt.continuousWithinAt
    obtain ⟨Rz, hRz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_c
    obtain ⟨Rw, hRw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_c
    let R : ℝ := max (max Rz Rw) 0 + ‖x₀‖
    have hR0 : 0 ≤ R := by dsimp only [R]; positivity
    let B_set : Set (Euc 2) := Metric.closedBall 0 (max (max Rz Rw) 0)
    let Klip : ℝ≥0 := Real.toNNReal (narrowingChannelJacBound R)
    have hlip : ∀ s ∈ Ico 0 τ, LipschitzOnWith Klip (shiftDiffField narrowingChannelField x₀ s)
        B_set := fun s hs ↦ by
      refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun u _ ↦ ?_) (fun u hu ↦ ?_)
        (convex_closedBall (0 : Euc 2) (max (max Rz Rw) 0))
      · have hfn : shiftDiffField narrowingChannelField x₀ s =
            fun y ↦ narrowingChannelField s (y + x₀) - narrowingChannelField s x₀ := by
          ext y i; simp [shiftDiffField_apply]
        rw [hfn]
        exact (((hasFDerivAt_narrowingChannelField s (u + x₀)).comp u
          ((hasFDerivAt_id u).add_const x₀)).sub_const _).differentiableAt
      · rw [← NNReal.coe_le_coe, coe_nnNorm,
          Real.coe_toNNReal _ (narrowingChannelJacBound_nonneg hR0), fderiv_shiftDiffField,
          fderiv_narrowingChannelField]
        have hu_norm : ‖u‖ ≤ max (max Rz Rw) 0 := by
          simpa [B_set, Metric.mem_closedBall, dist_zero_right] using hu
        exact norm_narrowingChannelJac_le hR0 hs.1 ((norm_add_le u x₀).trans (by linarith))
    have hz_mem : ∀ s ∈ Ico 0 τ, z s ∈ B_set := fun s hs ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hRz s ⟨hs.1, hs.2.le⟩).trans ((le_max_left Rz Rw).trans (le_max_left _ 0))
    have hw_mem : ∀ s ∈ Ico 0 τ, w s ∈ B_set := fun s hs ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hRw s ⟨hs.1, hs.2.le⟩).trans ((le_max_right Rz Rw).trans (le_max_left _ 0))
    have hdist := dist_le_of_trajectories_ODE_of_mem (δ := 0) hlip
      hz_c (fun s hs ↦ (hz.hasDerivWithinAt hs.1).mono (Ici_subset_Ici.mpr hs.1)) hz_mem
      hw_c (fun s hs ↦ (hw_deriv s ⟨hs.1, hs.2.trans hτ.2⟩).hasDerivWithinAt) hw_mem
      (by rw [hz.initial, hw_init, dist_self]) τ ⟨hτ.1, le_rfl⟩
    rw [zero_mul] at hdist
    exact dist_le_zero.mp hdist
  have hz_cont_T : ContinuousAt (fun t ↦ z t 0) T_blow :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.comp
      ((hz.hasDerivWithinAt hT_pos.le).continuousWithinAt.continuousAt (Ici_mem_nhds hT_pos))
  have hz_lim_finite : Tendsto (fun t ↦ z t 0) (𝓝[<] T_blow) (𝓝 (z T_blow 0)) :=
    hz_cont_T.tendsto.mono_left nhdsWithin_le_nhds
  have hw_lim_top : Tendsto w₀ (𝓝[<] T_blow) atTop := by
    have hg_cont : Continuous fun t : ℝ ↦ 1 - (3 / 4 : ℝ) * Real.exp t :=
      continuous_const.sub (continuous_const.mul Real.continuous_exp)
    have hg_T : 1 - (3 / 4 : ℝ) * Real.exp T_blow = 0 := by
      dsimp only [T_blow]; rw [Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)]; norm_num
    have hg_nhds :
        Tendsto (fun t : ℝ ↦ 1 - (3 / 4 : ℝ) * Real.exp t) (𝓝[<] T_blow) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hg_T ▸ hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t (ht : t < T_blow) ↦ hg_pos t ht)
    exact tendsto_inv_nhdsGT_zero.comp hg_nhds
  have hz_lim_top : Tendsto (fun t ↦ z t 0) (𝓝[<] T_blow) atTop := by
    refine hw_lim_top.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht
    have hzw := congrArg (fun v : Euc 2 ↦ v 0) (hz_eq_w t ⟨ht.1.le, ht.2⟩)
    simpa [w, e₀] using hzw.symm
  exact not_tendsto_nhds_of_tendsto_atTop hz_lim_top (z T_blow 0) hz_lim_finite

/-- `narrowingChannelField` satisfies `(G1)`, `(G2)`, and `(G3*)`, yet is not
shift-forward-complete and admits a shift `x₀` whose shifted-difference field fails `(G1)`. -/
theorem satisfiesG1_G2_G3Star_not_isShiftForwardComplete_counterexample :
    SatisfiesG1 narrowingChannelField ∧
      SatisfiesG2 narrowingChannelField ∧
      SatisfiesG3Star narrowingChannelField ∧
      ¬ IsShiftForwardComplete narrowingChannelField ∧
      ∃ x₀ : Euc 2, ¬ SatisfiesG1 (shiftDiffField narrowingChannelField x₀) := by
  refine ⟨satisfiesG1_narrowingChannelField, satisfiesG2_narrowingChannelField,
    satisfiesG3Star_narrowingChannelField, not_isShiftForwardComplete_narrowingChannelField, ?_⟩
  by_contra hnot
  push Not at hnot
  exact not_isShiftForwardComplete_narrowingChannelField
    (isShiftForwardComplete_iff.mpr fun x ↦ (satisfiesG1_iff.mp (hnot x)).2.2.2)

end NarrowingChannelCounterexample

end Papers.arxiv_2108_06416
