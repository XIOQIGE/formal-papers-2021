module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caterina Balzotti, Mirko D'Ovidio, Anna
   Chiara Lai, Paola Loreti, "Effects of fractional derivatives in epidemic models",
   arXiv:2107.02877, https://arxiv.org/abs/2107.02877. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02877.CaputoVolterra

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Caputo SIS Model: Differential Equivalence and Theorem 1 Existence

Volterra-to-Caputo fractional differential equivalence for absolutely continuous solutions and
Theorem 1 (global existence on $[0, \infty)$ when $0 < \beta \le \gamma$, and local existence on
$[0, T]$ at the explicit target horizon $T$ when $0 < \gamma < \beta$) in Caterina Balzotti, Mirko
D'Ovidio, Anna Chiara Lai, and Paola Loreti, *Effects of fractional derivatives in epidemic models*
(`arXiv:2107.02877`, 2021), formalized under standard Lean axioms.

## Main declarations

- `isCaputoSISSolOn_of_volterra`, `isCaputoSISSolIci_of_volterra`: every nonnegative Volterra SIS
  solution with $S + I > 0$ satisfies the Caputo kernel integrability (or differentiability at
  order $1$) guard and solves the mixed-order Caputo SIS differential equations on $(0, T)$ and
  $(0, \infty)$.
- `theorem1_local_existence`: local positive Volterra and Caputo differential solution on $[0, T]$
  at the explicit target horizon $T > 0$ satisfying
  `caputoBoundG T α₁ α₂ = localTimeTestTarget β γ S₀ I₀` when $0 < \gamma < \beta$.
- `theorem1_global_volterra`, `theorem1_global_existence`: global positive Volterra and Caputo
  differential solution on $[0, \infty)$ when $0 < \beta \le \gamma$.
- `theorem1_benchmark_witness`: non-vacuity benchmark verifying joint satisfiability of the
  Theorem 1 hypotheses in both parameter regimes.

## Source correspondence

* `fract_SIS_BDLL.tex`:
  - Section `\label{s21}`, `\eqref{soldef}` and Theorem 1:
    `isCaputoSISSolOn_of_volterra`, `isCaputoSISSolIci_of_volterra`, `theorem1_local_existence`,
    `theorem1_global_volterra`, `theorem1_global_existence`.

## Formalization notes

None recorded in this module; the $\Gamma(\alpha_i + 1)$ denominator correction in `\eqref{Test}`
(`caputoBoundG`) is documented in `CaputoInvariance`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2107_02877

/-! ### 1. Interior Derivative Bounds and Continuity of the Caputo Derivative -/

private lemma abs_deriv_le_of_lipschitzOn_Ioo {u : ℝ → ℝ} {a b K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y : ℝ, a < x → x < y → y < b → |u y - u x| ≤ K * (y - x)) :
    ∀ s ∈ Ioo a b, |deriv u s| ≤ K := by
  intro s hs
  by_cases hdiff : DifferentiableAt ℝ u s
  · have hlim : Tendsto (fun y : ℝ ↦ ‖slope u s y‖) (𝓝[≠] s) (𝓝 |deriv u s|) :=
      (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).norm
    refine le_of_tendsto hlim ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hs.1 hs.2),
      self_mem_nhdsWithin] with y hy hne
    rw [Real.norm_eq_abs, slope_def_field, abs_div]
    rcases lt_or_gt_of_ne hne with hys | hsy
    · rw [abs_of_neg (sub_neg.mpr hys), neg_sub, abs_sub_comm]
      exact (div_le_iff₀ (sub_pos.mpr hys)).mpr (hlip y s hy.1 hys hs.2)
    · rw [abs_of_pos (sub_pos.mpr hsy)]
      exact (div_le_iff₀ (sub_pos.mpr hsy)).mpr (by linarith [hlip s y hs.1 hsy hy.2])
  · rw [deriv_zero_of_not_differentiableAt hdiff, abs_zero]; exact hK

private lemma riemannLiouvilleIntegrable_and_continuousOn_of_ac_deriv_bound {α T : ℝ}
    {u : ℝ → ℝ} (hα : α ∈ Ioo 0 1) (hT : 0 < T) (hu_ac : AbsolutelyContinuousOnInterval u 0 T)
    (hderiv_bd : ∀ a b : ℝ, 0 < a → a < b → b < T → ∃ K ≥ 0, ∀ s ∈ Ioo a b, |deriv u s| ≤ K) :
    (∀ x ∈ Ioo 0 T, RiemannLiouvilleIntegrable (1 - α) 0 (deriv u) x) ∧
      ContinuousOn (caputoDeriv α 0 u) (Ioo 0 T) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hint_deriv : IntegrableOn (deriv u) (Ioo 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp hu_ac.intervalIntegrable_deriv
  have hlocal : ∀ δ b₁ : ℝ, 0 < δ → δ < b₁ → b₁ < T →
      (∀ x ∈ Ioo δ b₁, RiemannLiouvilleIntegrable (1 - α) 0 (deriv u) x) ∧
        ∀ x₀ ∈ Ioo δ b₁, ContinuousAt (caputoDeriv α 0 u) x₀ := by
    intro δ b₁ hδ hδb hbT
    obtain ⟨K, hK_nn, hK⟩ := hderiv_bd δ b₁ hδ hδb hbT
    let F : ℝ → ℝ → ℝ := fun x s ↦ ((x - s) ^ (-α) / Real.Gamma (1 - α)) * deriv u s
    let v₁ : ℝ → ℝ := fun x ↦ ∫ s in Ioo 0 δ, F x s
    let v₂ : ℝ → ℝ := fun x ↦ ∫ s in Ioo δ x, F x s
    have hint1 : ∀ x ∈ Ioo δ b₁, IntegrableOn (F x) (Ioo 0 δ) := fun x hx ↦ by
      have hsub : Ioo 0 δ ⊆ Ioo 0 T := Ioo_subset_Ioo_right (hδb.trans hbT).le
      have hdu : IntegrableOn (deriv u) (Ioo 0 δ) := hint_deriv.mono_set hsub
      have hmeas : AEStronglyMeasurable (F x) (volume.restrict (Ioo 0 δ)) :=
        ((ContinuousOn.rpow_const (s := Ioo 0 δ) ((continuousOn_const (c := x)).sub continuousOn_id)
          fun (s : ℝ) (hs : s ∈ Ioo 0 δ) ↦
            Or.inl (sub_ne_zero.mpr
              (ne_of_gt (by simp only [id_eq] at *; linarith [hs.2, hx.1])))).div_const _
          |>.aestronglyMeasurable measurableSet_Ioo).mul hdu.aestronglyMeasurable
      refine (hdu.abs.const_mul ((x - δ) ^ (-α) / Real.Gamma (1 - α))).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hpow := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hx.1)
        (by linarith [hs.2] : x - δ ≤ x - s) (by linarith [hα.1] : -α ≤ 0)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith [hs.2, hx.1]) _) hG1.le)]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow hG1.le) (abs_nonneg _)
    have hint2 : ∀ x ∈ Ioo δ b₁, IntegrableOn (F x) (Ioo δ x) := fun x hx ↦ by
      have hsub : Ioo δ x ⊆ Ioo 0 T := Ioo_subset_Ioo hδ.le (hx.2.le.trans hbT.le)
      have hdu : IntegrableOn (deriv u) (Ioo δ x) := hint_deriv.mono_set hsub
      have hpow : IntegrableOn (fun s ↦ (x - s) ^ (-α) / Real.Gamma (1 - α)) (Ioo δ x) := by
        simpa [riemannLiouvilleIntegrable_iff, smul_eq_mul, show (1 - α - 1 : ℝ) = -α by ring]
          using ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) (a := δ) (x := x) h1α
            (continuousOn_const (c := (1 : ℝ)))
      have hmeas : AEStronglyMeasurable (F x) (volume.restrict (Ioo δ x)) :=
        hpow.aestronglyMeasurable.mul hdu.aestronglyMeasurable
      refine (hpow.const_mul K).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hG1.le)]
      calc ((x - s) ^ (-α) / Real.Gamma (1 - α)) * |deriv u s|
          ≤ ((x - s) ^ (-α) / Real.Gamma (1 - α)) * K :=
            mul_le_mul_of_nonneg_left (hK s ⟨hs.1, hs.2.trans hx.2⟩)
              (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hG1.le)
        _ = _ := by ring
    have heq_split : ∀ x ∈ Ioo δ b₁,
        RiemannLiouvilleIntegrable (1 - α) 0 (deriv u) x ∧ caputoDeriv α 0 u x = v₁ x + v₂ x := by
      intro x hx
      have hi1 := hint1 x hx
      have hi2_ico : IntegrableOn (F x) (Ico δ x) := (hint2 x hx).congr_set_ae Ioo_ae_eq_Ico.symm
      have hi_all : IntegrableOn (F x) (Ioo 0 x) := by
        rw [← Ioo_union_Ico_eq_Ioo hδ hx.1.le]; exact hi1.union hi2_ico
      refine ⟨by simpa [riemannLiouvilleIntegrable_iff, F, smul_eq_mul,
        show (1 - α - 1 : ℝ) = -α by ring] using hi_all, ?_⟩
      rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
      have hcongr : ∫ s in Ioo 0 x, ((x - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv u s =
          ∫ s in Ioo 0 x, F x s :=
        setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
          simp [F, smul_eq_mul, show (1 - α - 1 : ℝ) = -α by ring]
      rw [hcongr, ← Ioo_union_Ico_eq_Ioo hδ hx.1.le,
        setIntegral_union
          (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 δ) (h2 : _ ∈ Ico δ x) ↦ absurd h1.2 h2.1.not_gt)
          measurableSet_Ico hi1 hi2_ico]
      congr 1
      exact setIntegral_congr_set Ioo_ae_eq_Ico.symm
    refine ⟨fun x hx ↦ (heq_split x hx).1, fun x₀ hx₀ ↦ ?_⟩
    let a : ℝ := (δ + x₀) / 2
    let b₂ : ℝ := (x₀ + b₁) / 2
    have hδa : δ < a := by dsimp [a]; linarith [hx₀.1]
    have hax₀ : a < x₀ := by dsimp [a]; linarith [hx₀.1]
    have hx₀b₂ : x₀ < b₂ := by dsimp [b₂]; linarith [hx₀.2]
    have hb₂b₁ : b₂ < b₁ := by dsimp [b₂]; linarith [hx₀.2]
    have hsub_ab₂ : Icc a b₂ ⊆ Ioo δ b₁ := fun x hx ↦
      ⟨hδa.trans_le hx.1, hx.2.trans_lt hb₂b₁⟩
    have hv₁_cont : ContinuousOn v₁ (Icc a b₂) := by
      let L₁ : ℝ := (α * (a - δ) ^ (-α - 1) / Real.Gamma (1 - α)) * ∫ s in Ioo 0 δ, |deriv u s|
      have hL₁_nn : 0 ≤ L₁ :=
        mul_nonneg (div_nonneg (mul_nonneg hα.1.le (Real.rpow_nonneg (by linarith) _)) hG1.le)
          (integral_nonneg fun _ ↦ abs_nonneg _)
      have hdu_abs : IntegrableOn (fun s ↦ |deriv u s|) (Ioo 0 δ) :=
        (hint_deriv.mono_set (Ioo_subset_Ioo_right (hδb.trans hbT).le)).abs
      have hv₁_lip : ∀ x y : ℝ, x ∈ Icc a b₂ → y ∈ Icc a b₂ → x < y →
          |v₁ y - v₁ x| ≤ L₁ * (y - x) := fun x y hx hy hxy ↦ by
        have hx' : x ∈ Ioo δ b₁ := hsub_ab₂ hx
        have hy' : y ∈ Ioo δ b₁ := hsub_ab₂ hy
        rw [← integral_sub (hint1 y hy') (hint1 x hx'), ← Real.norm_eq_abs]
        have hdom : IntegrableOn
            (fun s ↦ (α * (a - δ) ^ (-α - 1) / Real.Gamma (1 - α) * (y - x)) * |deriv u s|)
            (Ioo 0 δ) := hdu_abs.const_mul _
        refine (norm_integral_le_of_norm_le hdom ?_).trans_eq ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hxs_pos : 0 < x - s := by linarith [hx'.1, hs.2]
          have hys_gt : x - s < y - s := by linarith
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-α))
            (fun t ↦ (-α) * t ^ (-α - 1)) hys_gt
            (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
              Or.inl (hxs_pos.trans_le ht.1).ne')
            fun t ht ↦ by
              simpa using (hasDerivAt_id' t).rpow_const (p := -α) (Or.inl (hxs_pos.trans ht.1).ne')
          have hc_ge : a - δ ≤ c := by linarith [hx.1, hs.2, hc.1]
          have hpow_le : c ^ (-α - 1) ≤ (a - δ) ^ (-α - 1) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) hc_ge (by linarith [hα.1])
          have hdiff_rpow : |(y - s) ^ (-α) - (x - s) ^ (-α)| ≤
              α * (a - δ) ^ (-α - 1) * (y - x) := by
            have h1 : (y - s) ^ (-α) - (x - s) ^ (-α) = (-α) * c ^ (-α - 1) * (y - x) := by
              rw [hslope]; field_simp [(sub_pos.mpr hys_gt).ne']; ring
            rw [h1, abs_mul, abs_mul, abs_neg, abs_of_pos hα.1,
              abs_of_nonneg (Real.rpow_nonneg (by linarith) _), abs_of_pos (sub_pos.mpr hxy)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le hα.1.le) (sub_pos.mpr hxy).le
          have hsub_eq : F y s - F x s =
              (((y - s) ^ (-α) - (x - s) ^ (-α)) / Real.Gamma (1 - α)) * deriv u s := by
            dsimp [F]; ring
          rw [Real.norm_eq_abs, hsub_eq, abs_mul, abs_div, abs_of_pos hG1]
          exact mul_le_mul_of_nonneg_right
            ((div_le_div_of_nonneg_right hdiff_rpow hG1.le).trans_eq (by ring)) (abs_nonneg _)
        · rw [integral_const_mul]; dsimp [L₁]; ring
      rw [Metric.continuousOn_iff]
      intro x hx ε hε
      refine ⟨ε / (L₁ + 1), div_pos hε (by linarith), fun y hy hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · calc |v₁ y - v₁ x| ≤ L₁ * (y - x) := hv₁_lip x y hx hy hxy
          _ ≤ (L₁ + 1) * |y - x| := by
              rw [abs_of_pos (sub_pos.mpr hxy)]; nlinarith [sub_pos.mpr hxy]
          _ < (L₁ + 1) * (ε / (L₁ + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
          _ = ε := mul_div_cancel₀ ε (by linarith)
      · simpa using hε
      · rw [abs_sub_comm (v₁ y) (v₁ x)]
        calc |v₁ x - v₁ y| ≤ L₁ * (x - y) := hv₁_lip y x hy hx hyx
          _ ≤ (L₁ + 1) * |y - x| := by
              rw [abs_sub_comm y x, abs_of_pos (sub_pos.mpr hyx)]; nlinarith [sub_pos.mpr hyx]
          _ < (L₁ + 1) * (ε / (L₁ + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
          _ = ε := mul_div_cancel₀ ε (by linarith)
    have hv₂_holder : ∀ x y : ℝ, x ∈ Icc a b₂ → y ∈ Icc a b₂ → x < y →
        |v₂ y - v₂ x| ≤ (2 * K / Real.Gamma (2 - α)) * (y - x) ^ (1 - α) := by
      intro x y hx hy hxy
      have hx' : x ∈ Ioo δ b₁ := hsub_ab₂ hx
      have hy' : y ∈ Ioo δ b₁ := hsub_ab₂ hy
      have hi_y := hint2 y hy'
      have hi_x := hint2 x hx'
      have hi_y_ico : IntegrableOn (F y) (Ico x y) :=
        (hi_y.mono_set (Ioo_subset_Ioo_left hx'.1.le)).congr_set_ae Ioo_ae_eq_Ico.symm
      have hi_y_split : ∫ s in Ioo δ y, F y s =
          (∫ s in Ioo δ x, F y s) + ∫ s in Ioo x y, F y s := by
        rw [← Ioo_union_Ico_eq_Ioo hx'.1 hxy.le,
          setIntegral_union
            (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo δ x) (h2 : _ ∈ Ico x y) ↦
              absurd h1.2 h2.1.not_gt)
            measurableSet_Ico (hi_y.mono_set (Ioo_subset_Ioo_right hxy.le)) hi_y_ico]
        congr 1
        exact setIntegral_congr_set Ioo_ae_eq_Ico.symm
      have hdiff_eq : v₂ y - v₂ x =
          (∫ s in Ioo δ x, (F y s - F x s)) + ∫ s in Ioo x y, F y s := by
        dsimp [v₂]
        rw [hi_y_split, add_sub_right_comm,
          ← integral_sub (hi_y.mono_set (Ioo_subset_Ioo_right hxy.le)) hi_x]
      have hpart1 : |∫ s in Ioo δ x, (F y s - F x s)| ≤
          (K / Real.Gamma (2 - α)) * (y - x) ^ (1 - α) := by
        have hp1 : IntegrableOn (fun s ↦ (x - s) ^ (-α) / Real.Gamma (1 - α)) (Ioo δ x) := by
          simpa [riemannLiouvilleIntegrable_iff, smul_eq_mul, show (1 - α - 1 : ℝ) = -α by ring]
            using ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) (a := δ) (x := x) h1α
              (continuousOn_const (c := (1 : ℝ)))
        have hp2 : IntegrableOn (fun s ↦ (y - s) ^ (-α) / Real.Gamma (1 - α)) (Ioo δ x) :=
          (by
            simpa [riemannLiouvilleIntegrable_iff, smul_eq_mul,
              show (1 - α - 1 : ℝ) = -α by ring]
              using ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) (a := δ) (x := y) h1α
                (continuousOn_const (c := (1 : ℝ))) :
            IntegrableOn (fun s ↦ (y - s) ^ (-α) / Real.Gamma (1 - α)) (Ioo δ y)).mono_set
            (Ioo_subset_Ioo_right hxy.le)
        have hdom : IntegrableOn
            (fun s ↦ K * (((x - s) ^ (-α) - (y - s) ^ (-α)) / Real.Gamma (1 - α))) (Ioo δ x) :=
          ((hp1.sub hp2).congr_fun
            (fun s _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioo).const_mul K
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le hdom ?_).trans ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hpow_le : (y - s) ^ (-α) ≤ (x - s) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2) (by linarith) (by linarith [hα.1])
          have hsub_eq : F y s - F x s =
              (-(((x - s) ^ (-α) - (y - s) ^ (-α)) / Real.Gamma (1 - α))) * deriv u s := by
            dsimp [F]; ring
          rw [Real.norm_eq_abs, hsub_eq, abs_mul, abs_neg,
            abs_of_nonneg (div_nonneg (sub_nonneg.mpr hpow_le) hG1.le)]
          exact (mul_le_mul_of_nonneg_left (hK s ⟨hs.1, hs.2.trans hx'.2⟩)
            (div_nonneg (sub_nonneg.mpr hpow_le) hG1.le)).trans_eq (by ring)
        · rw [integral_const_mul]
          have hev_x : ∫ s in Ioo δ x, (x - s) ^ (-α) / Real.Gamma (1 - α) =
              (x - δ) ^ (1 - α) / Real.Gamma (2 - α) := by
            have hc := riemannLiouvilleIntegral_const (E := ℝ) (a := δ) (x := x) h1α hx'.1.le 1
            simpa [riemannLiouvilleIntegral_def, show (1 - α - 1 : ℝ) = -α by ring,
              show 1 - α + 1 = 2 - α by ring] using hc
          have hev_y : ∫ s in Ioo δ x, (y - s) ^ (-α) / Real.Gamma (1 - α) =
              ((y - δ) ^ (1 - α) - (y - x) ^ (1 - α)) / Real.Gamma (2 - α) := by
            have hy_all : ∫ s in Ioo δ y, (y - s) ^ (-α) / Real.Gamma (1 - α) =
                (y - δ) ^ (1 - α) / Real.Gamma (2 - α) := by
              have hc := riemannLiouvilleIntegral_const (E := ℝ) (a := δ) (x := y) h1α hy'.1.le 1
              simpa [riemannLiouvilleIntegral_def, show (1 - α - 1 : ℝ) = -α by ring,
                show 1 - α + 1 = 2 - α by ring] using hc
            have hy_tail : ∫ s in Ioo x y, (y - s) ^ (-α) / Real.Gamma (1 - α) =
                (y - x) ^ (1 - α) / Real.Gamma (2 - α) := by
              have hc := riemannLiouvilleIntegral_const (E := ℝ) (a := x) (x := y) h1α hxy.le 1
              simpa [riemannLiouvilleIntegral_def, show (1 - α - 1 : ℝ) = -α by ring,
                show 1 - α + 1 = 2 - α by ring] using hc
            have hint_y_all :
                IntegrableOn (fun s ↦ (y - s) ^ (-α) / Real.Gamma (1 - α)) (Ioo δ y) := by
              simpa [riemannLiouvilleIntegrable_iff, smul_eq_mul,
                show (1 - α - 1 : ℝ) = -α by ring]
                using ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) (a := δ) (x := y) h1α
                  (continuousOn_const (c := (1 : ℝ)))
            have hint_y_ico :
                IntegrableOn (fun s ↦ (y - s) ^ (-α) / Real.Gamma (1 - α)) (Ico x y) :=
              (hint_y_all.mono_set (Ioo_subset_Ioo_left hx'.1.le)).congr_set_ae Ioo_ae_eq_Ico.symm
            have hsp : ∫ s in Ioo δ y, (y - s) ^ (-α) / Real.Gamma (1 - α) =
                (∫ s in Ioo δ x, (y - s) ^ (-α) / Real.Gamma (1 - α)) +
                  ∫ s in Ioo x y, (y - s) ^ (-α) / Real.Gamma (1 - α) := by
              rw [← Ioo_union_Ico_eq_Ioo hx'.1 hxy.le,
                setIntegral_union
                  (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo δ x) (h2 : _ ∈ Ico x y) ↦
                    absurd h1.2 h2.1.not_gt)
                  measurableSet_Ico (hint_y_all.mono_set (Ioo_subset_Ioo_right hxy.le)) hint_y_ico]
              congr 1
              exact setIntegral_congr_set Ioo_ae_eq_Ico.symm
            linarith [show ((y - δ) ^ (1 - α) - (y - x) ^ (1 - α)) / Real.Gamma (2 - α) =
              (y - δ) ^ (1 - α) / Real.Gamma (2 - α) -
                (y - x) ^ (1 - α) / Real.Gamma (2 - α) by ring]
          have hsub_int : ∫ s in Ioo δ x, ((x - s) ^ (-α) - (y - s) ^ (-α)) / Real.Gamma (1 - α) =
              (∫ s in Ioo δ x, (x - s) ^ (-α) / Real.Gamma (1 - α)) -
                ∫ s in Ioo δ x, (y - s) ^ (-α) / Real.Gamma (1 - α) := by
            rw [← integral_sub hp1 hp2]
            exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
          rw [hsub_int, hev_x, hev_y]
          have hpow_mono : (x - δ) ^ (1 - α) ≤ (y - δ) ^ (1 - α) :=
            Real.rpow_le_rpow (by linarith [hx'.1]) (by linarith) h1α.le
          have hle_diff : ((x - δ) ^ (1 - α) / Real.Gamma (2 - α)) -
              ((y - δ) ^ (1 - α) - (y - x) ^ (1 - α)) / Real.Gamma (2 - α) ≤
              (y - x) ^ (1 - α) / Real.Gamma (2 - α) := by
            rw [sub_div, sub_sub_eq_add_sub, add_sub_assoc]
            have hnonpos : (x - δ) ^ (1 - α) / Real.Gamma (2 - α) -
                (y - δ) ^ (1 - α) / Real.Gamma (2 - α) ≤ 0 := by
              rw [← sub_div]
              exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpow_mono) hG2.le
            linarith
          calc K * ((x - δ) ^ (1 - α) / Real.Gamma (2 - α) -
                ((y - δ) ^ (1 - α) - (y - x) ^ (1 - α)) / Real.Gamma (2 - α))
              ≤ K * ((y - x) ^ (1 - α) / Real.Gamma (2 - α)) :=
                mul_le_mul_of_nonneg_left hle_diff hK_nn
            _ = (K / Real.Gamma (2 - α)) * (y - x) ^ (1 - α) := by ring
      have hpart2 : |∫ s in Ioo x y, F y s| ≤
          (K / Real.Gamma (2 - α)) * (y - x) ^ (1 - α) := by
        have hdom : IntegrableOn
            (fun s ↦ K * ((y - s) ^ (-α) / Real.Gamma (1 - α))) (Ioo x y) := by
          unfold IntegrableOn
          simpa [riemannLiouvilleIntegrable_iff, smul_eq_mul, show (1 - α - 1 : ℝ) = -α by ring]
            using (ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) (a := x) (x := y) h1α
              (continuousOn_const (c := (1 : ℝ)))).const_mul K
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le hdom ?_).trans_eq ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hG1.le)]
          exact (mul_le_mul_of_nonneg_left
            (hK s ⟨hx'.1.trans hs.1, hs.2.trans hy'.2⟩)
            (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hG1.le)).trans_eq (by ring)
        · rw [integral_const_mul]
          have hc := riemannLiouvilleIntegral_const (E := ℝ) (a := x) (x := y) h1α hxy.le 1
          have hev : ∫ s in Ioo x y, (y - s) ^ (-α) / Real.Gamma (1 - α) =
              (y - x) ^ (1 - α) / Real.Gamma (2 - α) := by
            simpa [riemannLiouvilleIntegral_def, show (1 - α - 1 : ℝ) = -α by ring,
              show 1 - α + 1 = 2 - α by ring] using hc
          rw [hev]; ring
      rw [hdiff_eq]
      calc |(∫ s in Ioo δ x, (F y s - F x s)) + ∫ s in Ioo x y, F y s|
          ≤ |∫ s in Ioo δ x, (F y s - F x s)| + |∫ s in Ioo x y, F y s| := abs_add_le _ _
        _ ≤ (K / Real.Gamma (2 - α)) * (y - x) ^ (1 - α) +
              (K / Real.Gamma (2 - α)) * (y - x) ^ (1 - α) := add_le_add hpart1 hpart2
        _ = (2 * K / Real.Gamma (2 - α)) * (y - x) ^ (1 - α) := by ring
    have hv₂_cont : ContinuousOn v₂ (Icc a b₂) := by
      let C₂ : ℝ := 2 * K / Real.Gamma (2 - α)
      have hC₂_nn : 0 ≤ C₂ := by positivity
      rw [Metric.continuousOn_iff]
      intro x hx ε hε
      have ht_zero : Tendsto (fun d : ℝ ↦ (C₂ + 1) * d ^ (1 - α)) (𝓝 0) (𝓝 0) := by
        have hc : ContinuousAt (fun d : ℝ ↦ (C₂ + 1) * d ^ (1 - α)) 0 :=
          continuousAt_const.mul ((Real.continuous_rpow_const h1α.le).continuousAt)
        simpa [Real.zero_rpow h1α.ne'] using hc.tendsto
      obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhds_nhds.mp ht_zero ε hε
      refine ⟨r, hr_pos, fun y hy hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · have hpos : 0 < y - x := sub_pos.mpr hxy
        rw [abs_of_pos hpos] at hdist
        have hr1 := hr (by rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; exact hdist)
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hpos.le _))] at hr1
        calc |v₂ y - v₂ x| ≤ C₂ * (y - x) ^ (1 - α) := hv₂_holder x y hx hy hxy
          _ ≤ (C₂ + 1) * (y - x) ^ (1 - α) := by nlinarith [Real.rpow_nonneg hpos.le (1 - α)]
          _ < ε := hr1
      · simpa using hε
      · have hpos : 0 < x - y := sub_pos.mpr hyx
        rw [abs_sub_comm, abs_of_pos hpos] at hdist
        have hr1 := hr (by rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; exact hdist)
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hpos.le _))] at hr1
        rw [abs_sub_comm (v₂ y) (v₂ x)]
        calc |v₂ x - v₂ y| ≤ C₂ * (x - y) ^ (1 - α) := hv₂_holder y x hy hx hyx
          _ ≤ (C₂ + 1) * (x - y) ^ (1 - α) := by nlinarith [Real.rpow_nonneg hpos.le (1 - α)]
          _ < ε := hr1
    have hsum_cont : ContinuousAt (fun x ↦ v₁ x + v₂ x) x₀ :=
      ((hv₁_cont.add hv₂_cont).continuousAt (Icc_mem_nhds hax₀ hx₀b₂))
    refine hsum_cont.congr ?_
    filter_upwards [Ioo_mem_nhds (hδa.trans hax₀) (hx₀b₂.trans hb₂b₁)] with x hx
    exact (heq_split x hx).2.symm
  refine ⟨fun x hx ↦ ?_, fun x₀ hx₀ ↦ ?_⟩
  · exact ((hlocal (x / 2) ((x + T) / 2) (by linarith [hx.1]) (by linarith [hx.1, hx.2])
      (by linarith [hx.2])).1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  · exact ((hlocal (x₀ / 2) ((x₀ + T) / 2) (by linarith [hx₀.1]) (by linarith [hx₀.1, hx₀.2])
      (by linarith [hx₀.2])).2 x₀ ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩).continuousWithinAt

/-! ### 2. Fractional Fubini Composition and Volterra-to-Caputo Equivalence -/

private lemma beta_kernel_integrableOn_and_integral {α s x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hsx : s < x) :
    IntegrableOn
        (fun t ↦ ((x - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (-α) / Real.Gamma (1 - α)))
        (Ioo s x) ∧
      (∫ t in Ioo s x,
        ((x - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (-α) / Real.Gamma (1 - α))) = 1 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  let m : ℝ := (s + x) / 2
  have hsm : s < m := by dsimp [m]; linarith
  have hmx : m < x := by dsimp [m]; linarith
  have hint_left : IntegrableOn
      (fun t ↦ ((x - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (-α) / Real.Gamma (1 - α)))
      (Ioo s m) := by
    have hp0 : IntegrableOn (fun u ↦ (m - u) ^ (-α) / Real.Gamma (1 - α)) (Ioo s m) := by
      simpa [riemannLiouvilleIntegrable_iff, smul_eq_mul, show (1 - α - 1 : ℝ) = -α by ring]
        using ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) (a := s) (x := m) h1α
          (continuousOn_const (c := (1 : ℝ)))
    have hp : IntegrableOn (fun t ↦ (t - s) ^ (-α) / Real.Gamma (1 - α)) (Ioo s m) := by
      have hmp : MeasurePreserving (fun t : ℝ ↦ (s + m) - t) volume volume :=
        Measure.measurePreserving_sub_left volume (s + m)
      have hpre : ((fun t : ℝ ↦ (s + m) - t) ⁻¹' Ioo s m) = Ioo s m := by
        ext t; simp only [mem_preimage, mem_Ioo]
        constructor <;> intro h <;> constructor <;> linarith
      have hcomp := (hmp.integrableOn_comp_preimage
        (MeasurableEquiv.subLeft (s + m)).measurableEmbedding).mpr hp0
      rw [hpre] at hcomp
      exact hcomp.congr_fun
        (fun t _ ↦ by simp only [Function.comp_apply]; rw [show m - (s + m - t) = t - s by ring])
        measurableSet_Ioo
    have hmeas : AEStronglyMeasurable
        (fun t ↦ ((x - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (-α) / Real.Gamma (1 - α)))
        (volume.restrict (Ioo s m)) :=
      ((ContinuousOn.rpow_const (s := Ioo s m) ((continuousOn_const (c := x)).sub continuousOn_id)
        fun (t : ℝ) (ht : t ∈ Ioo s m) ↦
          Or.inl (sub_ne_zero.mpr
            (ne_of_gt (by simp only [id_eq] at *; linarith [ht.2])))).div_const _
        |>.aestronglyMeasurable measurableSet_Ioo).mul hp.aestronglyMeasurable
    refine (hp.const_mul ((x - m) ^ (α - 1) / Real.Gamma α)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hpow := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hmx) (by linarith [ht.2] : x - m ≤ x - t)
      (by linarith [hα1] : α - 1 ≤ 0)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _) hGα.le),
      abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.1.le) _) hG1α.le)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow hGα.le)
      (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.1.le) _) hG1α.le)
  have hint_right : IntegrableOn
      (fun t ↦ ((x - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (-α) / Real.Gamma (1 - α)))
      (Ioo m x) := by
    have hp : IntegrableOn (fun t ↦ (x - t) ^ (α - 1) / Real.Gamma α) (Ioo m x) := by
      simpa [riemannLiouvilleIntegrable_iff, smul_eq_mul]
        using ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) (a := m) (x := x) hα0
          (continuousOn_const (c := (1 : ℝ)))
    have hmeas : AEStronglyMeasurable
        (fun t ↦ ((x - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (-α) / Real.Gamma (1 - α)))
        (volume.restrict (Ioo m x)) :=
      hp.aestronglyMeasurable.mul
        ((ContinuousOn.rpow_const (s := Ioo m x) (continuousOn_id.sub (continuousOn_const (c := s)))
          fun (t : ℝ) (ht : t ∈ Ioo m x) ↦
            Or.inl (sub_ne_zero.mpr
              (ne_of_gt (by simp only [id_eq] at *; linarith [ht.1])))).div_const _
          |>.aestronglyMeasurable measurableSet_Ioo)
    refine (hp.const_mul ((m - s) ^ (-α) / Real.Gamma (1 - α))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hpow := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hsm) (by linarith [ht.1] : m - s ≤ t - s)
      (by linarith [hα0] : -α ≤ 0)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hGα.le),
      abs_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _) hG1α.le)]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow hG1α.le)
      (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hGα.le)).trans_eq (by ring)
  have hint_all : IntegrableOn
      (fun t ↦ ((x - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (-α) / Real.Gamma (1 - α)))
      (Ioo s x) := by
    rw [← Ioo_union_Ico_eq_Ioo hsm hmx.le]
    exact hint_left.union (hint_right.congr_set_ae Ioo_ae_eq_Ico.symm)
  refine ⟨hint_all, ?_⟩
  have hrl := riemannLiouvilleIntegral_sub_rpow (α := α) (β := -α) (a := s) (x := x)
    hα0 (by linarith) hsx
  have h1 : riemannLiouvilleIntegral α s (fun t ↦ (t - s) ^ (-α)) x = Real.Gamma (1 - α) := by
    rw [hrl, show -α + 1 = 1 - α by ring, show α + -α + 1 = 1 by ring, Real.Gamma_one, div_one,
      show α + -α = 0 by ring, Real.rpow_zero, mul_one]
  have hpull : (∫ t in Ioo s x,
      ((x - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (-α) / Real.Gamma (1 - α))) =
      (Real.Gamma (1 - α))⁻¹ * riemannLiouvilleIntegral α s (fun t ↦ (t - s) ^ (-α)) x := by
    rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [smul_eq_mul]; ring
  rw [hpull, h1, inv_mul_cancel₀ hG1α.ne']

private lemma riemannLiouvilleIntegral_comp_one_sub_of_integrableOn {α x : ℝ} {h : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) (hh : IntegrableOn h (Ioo 0 x)) :
    IntegrableOn (riemannLiouvilleIntegral (1 - α) 0 h) (Ioo 0 x) ∧
      riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral (1 - α) 0 h) x =
        ∫ s in Ioo 0 x, h s := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
  let K : ℝ × ℝ → ℝ := S.indicator fun p ↦
    ((x - p.1) ^ (α - 1) / Real.Gamma α) * ((p.1 - p.2) ^ (-α) / Real.Gamma (1 - α)) * h p.2
  have hK_meas : AEStronglyMeasurable K (volume.restrict (Ioo 0 x ×ˢ Ioo 0 x)) := by
    rw [aestronglyMeasurable_indicator_iff hS_meas, Measure.restrict_restrict hS_meas]
    have hpow1 : ContinuousOn (fun p : ℝ × ℝ ↦ (x - p.1) ^ (α - 1) / Real.Gamma α)
        (Ioo 0 x ×ˢ Ioo 0 x) :=
      (ContinuousOn.rpow_const (s := Ioo 0 x ×ˢ Ioo 0 x)
        (continuousOn_const.sub continuousOn_fst)
        fun (p : ℝ × ℝ) (hp : p ∈ Ioo 0 x ×ˢ Ioo 0 x) ↦
          Or.inl (sub_ne_zero.mpr hp.1.2.ne')).div_const _
    have hpow2 : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (-α) / Real.Gamma (1 - α))
        (S ∩ (Ioo 0 x ×ˢ Ioo 0 x)) :=
      (ContinuousOn.rpow_const (s := S ∩ (Ioo 0 x ×ˢ Ioo 0 x))
        (continuousOn_fst.sub continuousOn_snd)
        fun (p : ℝ × ℝ) (hp : p ∈ S ∩ (Ioo 0 x ×ˢ Ioo 0 x)) ↦
          Or.inl (sub_ne_zero.mpr (ne_of_gt hp.1))).div_const _
    have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (x - p.1) ^ (α - 1) / Real.Gamma α)
        (volume.restrict (Ioo 0 x ×ˢ Ioo 0 x)) :=
      hpow1.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
    have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (-α) / Real.Gamma (1 - α))
        (volume.restrict (S ∩ (Ioo 0 x ×ˢ Ioo 0 x))) :=
      hpow2.aestronglyMeasurable (hS_meas.inter (measurableSet_Ioo.prod measurableSet_Ioo))
    have hm3 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ h p.2)
        (volume.restrict (Ioo 0 x ×ˢ Ioo 0 x)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hh.aestronglyMeasurable.comp_snd
    exact ((hm1.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).mul hm2).mul
      (hm3.mono_measure (Measure.restrict_mono inter_subset_right le_rfl))
  have hinner_s : ∀ s ∈ Ioo 0 x,
      IntegrableOn (fun t ↦ K (t, s)) (Ioo 0 x) ∧
        (∫ t in Ioo 0 x, K (t, s)) = h s ∧
        (∫ t in Ioo 0 x, ‖K (t, s)‖) = |h s| := by
    intro s hs
    have hsub : Ioo s x ⊆ Ioo 0 x := Ioo_subset_Ioo_left hs.1.le
    obtain ⟨hker_int, hker_eval⟩ := beta_kernel_integrableOn_and_integral hα0 hα1 hs.2
    have heq_ind : EqOn (fun t ↦ K (t, s))
        ((Ioo s x).indicator fun t ↦
          (((x - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (-α) / Real.Gamma (1 - α))) * h s)
        (Ioo 0 x) := by
      intro t ht
      by_cases hst : s < t
      · simp [K, S, hst, indicator_of_mem (show t ∈ Ioo s x from ⟨hst, ht.2⟩)]
      · simp [K, S, hst]
    have hint_t : IntegrableOn (fun t ↦ K (t, s)) (Ioo 0 x) := by
      have hind : IntegrableOn
          ((Ioo s x).indicator fun t ↦
            (((x - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (-α) / Real.Gamma (1 - α))) * h s)
          (Ioo 0 x) := by
        rw [integrableOn_indicator_iff (measurableSet_Ioo (a := s) (b := x)).nullMeasurableSet,
          inter_eq_left.mpr hsub]
        exact hker_int.mul_const (h s)
      exact hind.congr_fun (fun t ht ↦ (heq_ind ht).symm) measurableSet_Ioo
    have heval_t : (∫ t in Ioo 0 x, K (t, s)) = h s := by
      rw [setIntegral_congr_fun measurableSet_Ioo heq_ind, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset hsub, integral_mul_const, hker_eval, one_mul]
    have hnorm_ind : EqOn (fun t ↦ ‖K (t, s)‖)
        ((Ioo s x).indicator fun t ↦
          (((x - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (-α) / Real.Gamma (1 - α))) * |h s|)
        (Ioo 0 x) := by
      intro t ht
      have hKts : K (t, s) = (Ioo s x).indicator (fun t ↦
          (((x - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (-α) / Real.Gamma (1 - α))) * h s) t :=
        heq_ind ht
      dsimp only
      rw [hKts]
      by_cases hst : t ∈ Ioo s x
      · simp only [indicator_of_mem hst, Real.norm_eq_abs, abs_mul]
        rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hst.2.le) _) hGα.le),
          abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hst.1.le) _) hG1α.le)]
      · simp [indicator_of_notMem hst]
    have hnorm_t : (∫ t in Ioo 0 x, ‖K (t, s)‖) = |h s| := by
      rw [setIntegral_congr_fun measurableSet_Ioo hnorm_ind, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset hsub, integral_mul_const, hker_eval, one_mul]
    exact ⟨hint_t, heval_t, hnorm_t⟩
  have hprod_meas :
      (volume.restrict (Ioo 0 x ×ˢ Ioo 0 x) : Measure (ℝ × ℝ)) =
        (volume.restrict (Ioo 0 x)).prod (volume.restrict (Ioo 0 x)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hK_swap_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.swap)
      (volume.restrict (Ioo 0 x ×ˢ Ioo 0 x)) := by
    have hswap : Measure.map Prod.swap (volume.restrict (Ioo 0 x ×ˢ Ioo 0 x)) =
        volume.restrict (Ioo 0 x ×ˢ Ioo 0 x) := by
      rw [hprod_meas, Measure.prod_swap]
    have hK_map : AEStronglyMeasurable K
        (Measure.map Prod.swap (volume.restrict (Ioo 0 x ×ˢ Ioo 0 x))) := by
      rwa [hswap]
    exact hK_map.comp_measurable measurable_swap
  have hK_swap_int : IntegrableOn (fun p : ℝ × ℝ ↦ K p.swap) (Ioo 0 x ×ˢ Ioo 0 x) := by
    have hm := hK_swap_meas
    unfold IntegrableOn
    rw [hprod_meas] at hm ⊢
    rw [integrable_prod_iff hm]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (hinner_s s hs).1
    · exact IntegrableOn.congr_fun hh.abs
        (fun s hs ↦ ((hinner_s s hs).2.2).symm) measurableSet_Ioo
  have hK_int : IntegrableOn K (Ioo 0 x ×ˢ Ioo 0 x) := by
    have h := hK_swap_int
    unfold IntegrableOn at h ⊢
    rw [hprod_meas] at h ⊢
    simpa [Function.comp_def, Prod.swap_swap] using h.swap
  have hprod_t : Integrable (fun t ↦ ∫ s in Ioo 0 x, ‖K (t, s)‖) (volume.restrict (Ioo 0 x)) := by
    have h1 := hK_int
    have h2 := hK_meas
    unfold IntegrableOn at h1
    rw [hprod_meas] at h1 h2
    exact ((integrable_prod_iff h2).mp h1).2
  have hinner_t : ∀ t ∈ Ioo 0 x,
      (∫ s in Ioo 0 x, K (t, s)) =
        ((x - t) ^ (α - 1) / Real.Gamma α) * riemannLiouvilleIntegral (1 - α) 0 h t := by
    intro t ht
    have hsub : Ioo 0 t ⊆ Ioo 0 x := Ioo_subset_Ioo_right ht.2.le
    have heq_ind : EqOn (fun s ↦ K (t, s))
        ((Ioo 0 t).indicator fun s ↦
          ((x - t) ^ (α - 1) / Real.Gamma α) *
            (((t - s) ^ (-α) / Real.Gamma (1 - α)) * h s))
        (Ioo 0 x) := by
      intro s hs
      by_cases hst : s < t
      · simp only [K, S, mem_ofPred_eq, hst, indicator_of_mem,
          show s ∈ Ioo 0 t from ⟨hs.1, hst⟩]
        ring
      · simp [K, S, hst]
    rw [setIntegral_congr_fun measurableSet_Ioo heq_ind, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset hsub, integral_const_mul, riemannLiouvilleIntegral_def]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    simp [smul_eq_mul, show (1 - α - 1 : ℝ) = -α by ring]
  have hrl_meas : AEStronglyMeasurable (riemannLiouvilleIntegral (1 - α) 0 h)
      (volume.restrict (Ioo 0 x)) := by
    have h2 := hK_meas
    rw [hprod_meas] at h2
    have hm : AEStronglyMeasurable
        (fun t ↦ ((x - t) ^ (α - 1) / Real.Gamma α) * riemannLiouvilleIntegral (1 - α) 0 h t)
        (volume.restrict (Ioo 0 x)) :=
      h2.integral_prod_right'.congr
        (by
          rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
          exact Eventually.of_forall fun t ht ↦ hinner_t t ht)
    have hinv_meas : AEStronglyMeasurable
        (fun t ↦ (((x - t) ^ (α - 1) / Real.Gamma α))⁻¹) (volume.restrict (Ioo 0 x)) :=
      ((ContinuousOn.rpow_const (s := Ioo 0 x)
        ((continuousOn_const (c := x)).sub continuousOn_id)
        fun (t : ℝ) (ht : t ∈ Ioo 0 x) ↦ Or.inl (sub_ne_zero.mpr ht.2.ne')).div_const _).inv₀
        (fun t ht ↦ div_ne_zero (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _).ne' hGα.ne')
        |>.aestronglyMeasurable measurableSet_Ioo
    refine (hinv_meas.mul hm).congr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun t ht ↦ ?_
    have hne : (x - t) ^ (α - 1) / Real.Gamma α ≠ 0 :=
      div_ne_zero (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _).ne' hGα.ne'
    change (((x - t) ^ (α - 1) / Real.Gamma α)⁻¹ *
        (((x - t) ^ (α - 1) / Real.Gamma α) * riemannLiouvilleIntegral (1 - α) 0 h t)) =
      riemannLiouvilleIntegral (1 - α) 0 h t
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hrl_int : IntegrableOn (riemannLiouvilleIntegral (1 - α) 0 h) (Ioo 0 x) := by
    let c₀ : ℝ := x ^ (α - 1) / Real.Gamma α
    have hc₀_pos : 0 < c₀ := div_pos (Real.rpow_pos_of_pos hx _) hGα
    refine ((hprod_t.const_mul c₀⁻¹).mono' hrl_meas ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hsub : Ioo 0 t ⊆ Ioo 0 x := Ioo_subset_Ioo_right ht.2.le
    have hnorm_t : (∫ s in Ioo 0 x, ‖K (t, s)‖) =
        ((x - t) ^ (α - 1) / Real.Gamma α) *
          ∫ s in Ioo 0 t, ((t - s) ^ (-α) / Real.Gamma (1 - α)) * |h s| := by
      have heq_n : EqOn (fun s ↦ ‖K (t, s)‖)
          ((Ioo 0 t).indicator fun s ↦
            ((x - t) ^ (α - 1) / Real.Gamma α) *
              (((t - s) ^ (-α) / Real.Gamma (1 - α)) * |h s|))
          (Ioo 0 x) := by
        intro s hs
        by_cases hst : s < t
        · simp only [K, S, mem_ofPred_eq, hst, indicator_of_mem,
            show s ∈ Ioo 0 t from ⟨hs.1, hst⟩, Real.norm_eq_abs, abs_mul]
          rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hGα.le),
            abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hst.le) _) hG1α.le)]
          ring
        · simp [K, S, hst]
      rw [setIntegral_congr_fun measurableSet_Ioo heq_n, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset hsub, integral_const_mul]
    have hrl_abs : |riemannLiouvilleIntegral (1 - α) 0 h t| ≤
        ∫ s in Ioo 0 t, ((t - s) ^ (-α) / Real.Gamma (1 - α)) * |h s| := by
      rw [riemannLiouvilleIntegral_def, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [Real.norm_eq_abs, smul_eq_mul, abs_mul,
        abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hG1α.le),
        show 1 - α - 1 = -α by ring]
    have hc₀_le : c₀ ≤ (x - t) ^ (α - 1) / Real.Gamma α :=
      div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht.2) (by linarith [ht.1]) (by linarith [hα1]))
        hGα.le
    have hnonneg_s : 0 ≤ ∫ s in Ioo 0 t, ((t - s) ^ (-α) / Real.Gamma (1 - α)) * |h s| :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) hG1α.le) (abs_nonneg _)
    rw [Real.norm_eq_abs, hnorm_t]
    calc |riemannLiouvilleIntegral (1 - α) 0 h t|
        ≤ ∫ s in Ioo 0 t, ((t - s) ^ (-α) / Real.Gamma (1 - α)) * |h s| := hrl_abs
      _ = c₀⁻¹ * (c₀ * ∫ s in Ioo 0 t, ((t - s) ^ (-α) / Real.Gamma (1 - α)) * |h s|) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc₀_pos.ne', one_mul]
      _ ≤ c₀⁻¹ * (((x - t) ^ (α - 1) / Real.Gamma α) *
            ∫ s in Ioo 0 t, ((t - s) ^ (-α) / Real.Gamma (1 - α)) * |h s|) := by gcongr
  refine ⟨hrl_int, ?_⟩
  have hlhs : riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral (1 - α) 0 h) x =
      ∫ t in Ioo 0 x, ∫ s in Ioo 0 x, K (t, s) := by
    rw [riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [hinner_t t ht, smul_eq_mul]
  have hrhs : (∫ s in Ioo 0 x, ∫ t in Ioo 0 x, K (t, s)) = ∫ s in Ioo 0 x, h s :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ (hinner_s s hs).2.1
  rw [hlhs, ← setIntegral_prod K hK_int, ← setIntegral_prod_swap,
    setIntegral_prod (fun p : ℝ × ℝ ↦ K p.swap) hK_swap_int]
  exact hrhs

private lemma hasDerivAt_setIntegral_Ioo_of_continuousOn {a b x : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun y ↦ ∫ t in Ioo a y, f t) (f x) x := by
  let fext : ℝ → ℝ := fun t ↦ f (max a (min b t))
  have hmaps : ∀ t : ℝ, max a (min b t) ∈ Icc a b := fun t ↦
    ⟨le_max_left _ _, max_le (hx.1.le.trans hx.2.le) (min_le_left _ _)⟩
  have hfext : Continuous fext :=
    hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmaps
  have hfext_eq : EqOn fext f (Icc a b) := fun t ht ↦ by
    dsimp [fext]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hderiv : HasDerivAt (fun y ↦ ∫ t in a..y, fext t) (fext x) x :=
    intervalIntegral.integral_hasDerivAt_right (hfext.intervalIntegrable a x)
      hfext.aestronglyMeasurable.stronglyMeasurableAtFilter hfext.continuousAt
  rw [hfext_eq (Ioo_subset_Icc_self hx)] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
    (hfext_eq ⟨ht.1.le, ht.2.le.trans hy.2.le⟩).symm

private lemma caputoDeriv_eq_of_volterra_eq {α T : ℝ} {u g : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hT : 0 < T) (hu_ac : AbsolutelyContinuousOnInterval u 0 T)
    (hg_cont : ContinuousOn g (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, u t = u 0 + riemannLiouvilleIntegral α 0 g t)
    (hderiv_bd : ∀ a b : ℝ, 0 < a → a < b → b < T → ∃ K ≥ 0, ∀ s ∈ Ioo a b, |deriv u s| ≤ K) :
    ∀ x ∈ Ioo 0 T, caputoDeriv α 0 u x = g x := by
  have h1α : 1 - α ∈ Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hint_deriv : IntegrableOn (deriv u) (Ioo 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp hu_ac.intervalIntegrable_deriv
  have hcap_cont : ContinuousOn (caputoDeriv α 0 u) (Ioo 0 T) :=
    (riemannLiouvilleIntegrable_and_continuousOn_of_ac_deriv_bound hα hT hu_ac hderiv_bd).2
  have hcap_eq : caputoDeriv α 0 u = riemannLiouvilleIntegral (1 - α) 0 (deriv u) :=
    funext fun z ↦ caputoDeriv_def α 0 u z
  have hrl_eq : ∀ z ∈ Ioo 0 T,
      riemannLiouvilleIntegral α 0 (caputoDeriv α 0 u) z = riemannLiouvilleIntegral α 0 g z := by
    intro z hz
    have hdu_z : IntegrableOn (deriv u) (Ioo 0 z) :=
      hint_deriv.mono_set (Ioo_subset_Ioo_right hz.2.le)
    have h1z := riemannLiouvilleIntegral_comp_one_sub_of_integrableOn hα.1 hα.2 hz.1 hdu_z
    have hftc : (∫ s in Ioo 0 z, deriv u s) = u z - u 0 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.1.le]
      exact (hu_ac.mono (by
        rw [uIcc_of_le hT.le, uIcc_of_le hz.1.le]
        exact Icc_subset_Icc_right hz.2.le)).integral_deriv_eq_sub
    calc riemannLiouvilleIntegral α 0 (caputoDeriv α 0 u) z
        = riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral (1 - α) 0 (deriv u)) z := by
            rw [hcap_eq]
      _ = ∫ s in Ioo 0 z, deriv u s := h1z.2
      _ = u z - u 0 := hftc
      _ = riemannLiouvilleIntegral α 0 g z := by linarith [heq z (Ioo_subset_Icc_self hz)]
  have hprim : ∀ y ∈ Ioo 0 T, ∫ t in Ioo 0 y, caputoDeriv α 0 u t = ∫ t in Ioo 0 y, g t := by
    intro y hy
    have hdu_y : IntegrableOn (deriv u) (Ioo 0 y) :=
      hint_deriv.mono_set (Ioo_subset_Ioo_right hy.2.le)
    have h1 := riemannLiouvilleIntegral_comp_one_sub_of_integrableOn hα.1 hα.2 hy.1 hdu_y
    have hcap_y : IntegrableOn (caputoDeriv α 0 u) (Ioo 0 y) := by
      rw [hcap_eq]
      exact h1.1
    have h2 := riemannLiouvilleIntegral_comp_one_sub_of_integrableOn h1α.1 h1α.2 hy.1 hcap_y
    rw [show 1 - (1 - α) = α by ring] at h2
    have hrl_g : riemannLiouvilleIntegral (1 - α) 0 (riemannLiouvilleIntegral α 0 g) y =
        ∫ t in Ioo 0 y, g t := by
      rw [riemannLiouvilleIntegral_riemannLiouvilleIntegral h1α.1 hα.1
        (hg_cont.mono (Icc_subset_Icc_right hy.2.le)) (right_mem_Icc.mpr hy.1.le),
        sub_add_cancel, riemannLiouvilleIntegral_one]
    calc ∫ t in Ioo 0 y, caputoDeriv α 0 u t
        = riemannLiouvilleIntegral (1 - α) 0 (riemannLiouvilleIntegral α 0 (caputoDeriv α 0 u)) y :=
            h2.2.symm
      _ = riemannLiouvilleIntegral (1 - α) 0 (riemannLiouvilleIntegral α 0 g) y :=
            riemannLiouvilleIntegral_congr fun z hz ↦ hrl_eq z ⟨hz.1, hz.2.trans hy.2⟩
      _ = ∫ t in Ioo 0 y, g t := hrl_g
  intro x hx
  let δ : ℝ := x / 2
  let b₁ : ℝ := (x + T) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [hx.1]
  have hδx : δ < x := by dsimp [δ]; linarith [hx.1]
  have hxb₁ : x < b₁ := by dsimp [b₁]; linarith [hx.2]
  have hb₁T : b₁ < T := by dsimp [b₁]; linarith [hx.2]
  have hsub : Icc δ b₁ ⊆ Ioo 0 T := fun t ht ↦ ⟨hδ.trans_le ht.1, ht.2.trans_lt hb₁T⟩
  have hcap_int : IntegrableOn (caputoDeriv α 0 u) (Ioo 0 b₁) := by
    have hdu_b₁ : IntegrableOn (deriv u) (Ioo 0 b₁) :=
      hint_deriv.mono_set (Ioo_subset_Ioo_right hb₁T.le)
    rw [hcap_eq]
    exact (riemannLiouvilleIntegral_comp_one_sub_of_integrableOn hα.1 hα.2
      (hδ.trans hδx |>.trans hxb₁) hdu_b₁).1
  have hg_int : IntegrableOn g (Ioo 0 b₁) :=
    (hg_cont.mono (Icc_subset_Icc_right hb₁T.le)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hdiff_eq : EqOn (fun y ↦ ∫ t in Ioo δ y, caputoDeriv α 0 u t)
      (fun y ↦ ∫ t in Ioo δ y, g t) (Ioo δ b₁) := by
    intro y hy
    have h1 : (∫ t in Ioo 0 y, caputoDeriv α 0 u t) =
        (∫ t in Ioo 0 δ, caputoDeriv α 0 u t) + ∫ t in Ioo δ y, caputoDeriv α 0 u t := by
      rw [← Ioo_union_Ico_eq_Ioo hδ hy.1.le,
        setIntegral_union
          (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 δ) (h2 : _ ∈ Ico δ y) ↦ absurd h1.2 h2.1.not_gt)
          measurableSet_Ico (hcap_int.mono_set (Ioo_subset_Ioo_right (hδx.trans hxb₁).le))
          ((hcap_int.mono_set (Ioo_subset_Ioo hδ.le hy.2.le)).congr_set_ae Ioo_ae_eq_Ico.symm)]
      congr 1
      exact setIntegral_congr_set Ioo_ae_eq_Ico.symm
    have h2 : (∫ t in Ioo 0 y, g t) =
        (∫ t in Ioo 0 δ, g t) + ∫ t in Ioo δ y, g t := by
      rw [← Ioo_union_Ico_eq_Ioo hδ hy.1.le,
        setIntegral_union
          (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 δ) (h2 : _ ∈ Ico δ y) ↦ absurd h1.2 h2.1.not_gt)
          measurableSet_Ico (hg_int.mono_set (Ioo_subset_Ioo_right (hδx.trans hxb₁).le))
          ((hg_int.mono_set (Ioo_subset_Ioo hδ.le hy.2.le)).congr_set_ae Ioo_ae_eq_Ico.symm)]
      congr 1
      exact setIntegral_congr_set Ioo_ae_eq_Ico.symm
    have hp_y := hprim y ⟨hδ.trans hy.1, hy.2.trans hb₁T⟩
    have hp_δ := hprim δ ⟨hδ, hδx.trans (hxb₁.trans hb₁T)⟩
    linarith
  have hd1 := hasDerivAt_setIntegral_Ioo_of_continuousOn (hcap_cont.mono hsub) ⟨hδx, hxb₁⟩
  have hd2 := hasDerivAt_setIntegral_Ioo_of_continuousOn
    (hg_cont.mono (Icc_subset_Icc (hδ.le) hb₁T.le)) ⟨hδx, hxb₁⟩
  exact (hd1.congr_of_eventuallyEq
    (Eventually.mono (Ioo_mem_nhds hδx hxb₁) fun y hy ↦ (hdiff_eq hy).symm)).unique hd2

private lemma hasDerivAt_of_volterra_one_eq {T : ℝ} {u g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, u t = u 0 + riemannLiouvilleIntegral 1 0 g t) :
    ∀ x ∈ Ioo 0 T, HasDerivAt u (g x) x := by
  intro x hx
  have hd := hasDerivAt_setIntegral_Ioo_of_continuousOn hg_cont hx
  refine (hd.const_add (u 0)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [heq y (Ioo_subset_Icc_self hy), riemannLiouvilleIntegral_one]

/-- Every nonnegative Volterra SIS solution on $[0, T]$ with $S + I > 0$ satisfies the Caputo
kernel integrability (or differentiability at order $1$) guard and solves the mixed-order Caputo
SIS differential equations on $(0, T)$. -/
theorem isCaputoSISSolOn_of_volterra {α₁ α₂ β γ S₀ I₀ T : ℝ} {S I : ℝ → ℝ}
    (hα₁ : α₁ ∈ Ioc 0 1) (hα₂ : α₂ ∈ Ioc 0 1) (hT : 0 ≤ T)
    (hpos : ∀ t ∈ Icc 0 T, 0 ≤ S t ∧ 0 ≤ I t ∧ 0 < S t + I t)
    (hsol : IsCaputoSISVolterraSolOn α₁ α₂ β γ S₀ I₀ T S I) :
    IsCaputoSISSolOn α₁ α₂ β γ S₀ I₀ T S I := by
  refine ⟨hsol.1, hsol.2.1, hsol.2.2.1, hsol.2.2.2.1, ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le hT with rfl | hT_pos
    · intro t ht; simp at ht
    · have hcx : ContinuousOn S (Icc 0 T) := hsol.1.continuousOn.mono Icc_subset_uIcc
      have hcy : ContinuousOn I (Icc 0 T) := hsol.2.1.continuousOn.mono Icc_subset_uIcc
      have hg_cont : ContinuousOn (fun s ↦ sisField β γ (S s) (I s)) (Icc 0 T) :=
        (continuousOn_sisField β γ).comp (hcx.prodMk hcy) fun s hs ↦ (hpos s hs).2.2
      rcases eq_or_lt_of_le hα₁.2 with rfl | hα₁_lt
      · intro t ht
        simp only [↓reduceIte]
        exact (hasDerivAt_of_volterra_one_eq hg_cont
          (fun s hs ↦ by
            rw [hsol.2.2.1]
            simpa [caputoStepX_def] using (hsol.2.2.2.2 s hs).1) t ht).differentiableAt
      · obtain ⟨C, hC_nn, hshift⟩ :=
          caputoSISVolterra_shift_bound hα₁ hα₂ hT_pos hcx hcy hpos hsol.2.2.2.2
        let μ := min α₁ α₂
        have hμ : 0 < μ := lt_min hα₁.1 hα₂.1
        have hμ1 : μ ≤ 1 := (min_le_left _ _).trans hα₁.2
        have hderiv_bd : ∀ a b : ℝ, 0 < a → a < b → b < T →
            ∃ K ≥ 0, ∀ s ∈ Ioo a b, |deriv S s| ≤ K := by
          intro a b ha hab hbT
          refine ⟨C * a ^ (μ - 1), mul_nonneg hC_nn (Real.rpow_nonneg ha.le _), ?_⟩
          refine abs_deriv_le_of_lipschitzOn_Ioo
            (mul_nonneg hC_nn (Real.rpow_nonneg ha.le _)) fun x y hax hxy hyb ↦ ?_
          have h1 := hshift x (y - x) (ha.trans hax) (sub_pos.mpr hxy)
            (by linarith [hyb, hbT])
          have hpow := Real.rpow_le_rpow_of_nonpos ha hax.le
            (by linarith [hμ1] : μ - 1 ≤ 0)
          rw [add_sub_cancel] at h1
          have hS_le : |S y - S x| ≤ C * x ^ (μ - 1) * (y - x) := by
            linarith [abs_nonneg (I y - I x)]
          calc |S y - S x| ≤ C * x ^ (μ - 1) * (y - x) := hS_le
            _ ≤ C * a ^ (μ - 1) * (y - x) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow hC_nn) (sub_pos.mpr hxy).le
        have hguard := (riemannLiouvilleIntegrable_and_continuousOn_of_ac_deriv_bound
          ⟨hα₁.1, hα₁_lt⟩ hT_pos hsol.1 hderiv_bd).1
        intro t ht
        simp only [hα₁_lt.ne, ↓reduceIte]
        exact hguard t ht
  · rcases eq_or_lt_of_le hT with rfl | hT_pos
    · intro t ht; simp at ht
    · have hcx : ContinuousOn S (Icc 0 T) := hsol.1.continuousOn.mono Icc_subset_uIcc
      have hcy : ContinuousOn I (Icc 0 T) := hsol.2.1.continuousOn.mono Icc_subset_uIcc
      have hg_cont : ContinuousOn (fun s ↦ -sisField β γ (S s) (I s)) (Icc 0 T) :=
        ((continuousOn_sisField β γ).comp (hcx.prodMk hcy) fun s hs ↦ (hpos s hs).2.2).neg
      rcases eq_or_lt_of_le hα₂.2 with rfl | hα₂_lt
      · intro t ht
        simp only [↓reduceIte]
        refine (hasDerivAt_of_volterra_one_eq hg_cont (fun s hs ↦ ?_) t ht).differentiableAt
        have hI := (hsol.2.2.2.2 s hs).2
        rw [caputoStepY_def] at hI
        have hrl_neg : riemannLiouvilleIntegral 1 0 (fun s ↦ -sisField β γ (S s) (I s)) s =
            -riemannLiouvilleIntegral 1 0 (fun s ↦ sisField β γ (S s) (I s)) s :=
          riemannLiouvilleIntegral_neg 1 0 (fun s ↦ sisField β γ (S s) (I s)) s
        rw [hsol.2.2.2.1, hrl_neg]; linarith
      · obtain ⟨C, hC_nn, hshift⟩ :=
          caputoSISVolterra_shift_bound hα₁ hα₂ hT_pos hcx hcy hpos hsol.2.2.2.2
        let μ := min α₁ α₂
        have hμ : 0 < μ := lt_min hα₁.1 hα₂.1
        have hμ1 : μ ≤ 1 := (min_le_left _ _).trans hα₁.2
        have hderiv_bd : ∀ a b : ℝ, 0 < a → a < b → b < T →
            ∃ K ≥ 0, ∀ s ∈ Ioo a b, |deriv I s| ≤ K := by
          intro a b ha hab hbT
          refine ⟨C * a ^ (μ - 1), mul_nonneg hC_nn (Real.rpow_nonneg ha.le _), ?_⟩
          refine abs_deriv_le_of_lipschitzOn_Ioo
            (mul_nonneg hC_nn (Real.rpow_nonneg ha.le _)) fun x y hax hxy hyb ↦ ?_
          have h1 := hshift x (y - x) (ha.trans hax) (sub_pos.mpr hxy)
            (by linarith [hyb, hbT])
          have hpow := Real.rpow_le_rpow_of_nonpos ha hax.le
            (by linarith [hμ1] : μ - 1 ≤ 0)
          rw [add_sub_cancel] at h1
          have hI_le : |I y - I x| ≤ C * x ^ (μ - 1) * (y - x) := by
            linarith [abs_nonneg (S y - S x)]
          calc |I y - I x| ≤ C * x ^ (μ - 1) * (y - x) := hI_le
            _ ≤ C * a ^ (μ - 1) * (y - x) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow hC_nn) (sub_pos.mpr hxy).le
        have hguard := (riemannLiouvilleIntegrable_and_continuousOn_of_ac_deriv_bound
          ⟨hα₂.1, hα₂_lt⟩ hT_pos hsol.2.1 hderiv_bd).1
        intro t ht
        simp only [hα₂_lt.ne, ↓reduceIte]
        exact hguard t ht
  · rcases eq_or_lt_of_le hT with rfl | hT_pos
    · intro t ht; simp at ht
    · have hcx : ContinuousOn S (Icc 0 T) := hsol.1.continuousOn.mono Icc_subset_uIcc
      have hcy : ContinuousOn I (Icc 0 T) := hsol.2.1.continuousOn.mono Icc_subset_uIcc
      have hg_cont : ContinuousOn (fun s ↦ sisField β γ (S s) (I s)) (Icc 0 T) :=
        (continuousOn_sisField β γ).comp (hcx.prodMk hcy) fun s hs ↦ (hpos s hs).2.2
      obtain ⟨C, hC_nn, hshift⟩ :=
        caputoSISVolterra_shift_bound hα₁ hα₂ hT_pos hcx hcy hpos hsol.2.2.2.2
      let μ := min α₁ α₂
      have hμ : 0 < μ := lt_min hα₁.1 hα₂.1
      have hμ1 : μ ≤ 1 := (min_le_left _ _).trans hα₁.2
      have hderiv_S : ∀ a b : ℝ, 0 < a → a < b → b < T →
          ∃ K ≥ 0, ∀ s ∈ Ioo a b, |deriv S s| ≤ K := by
        intro a b ha hab hbT
        refine ⟨C * a ^ (μ - 1), mul_nonneg hC_nn (Real.rpow_nonneg ha.le _), ?_⟩
        refine abs_deriv_le_of_lipschitzOn_Ioo
          (mul_nonneg hC_nn (Real.rpow_nonneg ha.le _)) fun x y hax hxy hyb ↦ ?_
        have h1 := hshift x (y - x) (ha.trans hax) (sub_pos.mpr hxy) (by linarith [hyb, hbT])
        have hpow := Real.rpow_le_rpow_of_nonpos ha hax.le
          (by linarith [hμ1] : μ - 1 ≤ 0)
        rw [add_sub_cancel] at h1
        calc |S y - S x| ≤ C * x ^ (μ - 1) * (y - x) := by linarith [abs_nonneg (I y - I x)]
          _ ≤ C * a ^ (μ - 1) * (y - x) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow hC_nn) (sub_pos.mpr hxy).le
      have hderiv_I : ∀ a b : ℝ, 0 < a → a < b → b < T →
          ∃ K ≥ 0, ∀ s ∈ Ioo a b, |deriv I s| ≤ K := by
        intro a b ha hab hbT
        refine ⟨C * a ^ (μ - 1), mul_nonneg hC_nn (Real.rpow_nonneg ha.le _), ?_⟩
        refine abs_deriv_le_of_lipschitzOn_Ioo
          (mul_nonneg hC_nn (Real.rpow_nonneg ha.le _)) fun x y hax hxy hyb ↦ ?_
        have h1 := hshift x (y - x) (ha.trans hax) (sub_pos.mpr hxy) (by linarith [hyb, hbT])
        have hpow := Real.rpow_le_rpow_of_nonpos ha hax.le
          (by linarith [hμ1] : μ - 1 ≤ 0)
        rw [add_sub_cancel] at h1
        calc |I y - I x| ≤ C * x ^ (μ - 1) * (y - x) := by linarith [abs_nonneg (S y - S x)]
          _ ≤ C * a ^ (μ - 1) * (y - x) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow hC_nn) (sub_pos.mpr hxy).le
      intro t ht
      refine ⟨?_, ?_⟩
      · rcases eq_or_lt_of_le hα₁.2 with rfl | hα₁_lt
        · rw [fracOrderDeriv_one]
          exact (hasDerivAt_of_volterra_one_eq hg_cont
            (fun s hs ↦ by
              rw [hsol.2.2.1]; simpa [caputoStepX_def] using (hsol.2.2.2.2 s hs).1) t ht).deriv
        · rw [fracOrderDeriv_of_ne_one hα₁_lt.ne]
          exact caputoDeriv_eq_of_volterra_eq ⟨hα₁.1, hα₁_lt⟩ hT_pos hsol.1 hg_cont
            (fun s hs ↦ by
              rw [hsol.2.2.1]; simpa [caputoStepX_def] using (hsol.2.2.2.2 s hs).1)
            hderiv_S t ht
      · rcases eq_or_lt_of_le hα₂.2 with rfl | hα₂_lt
        · rw [fracOrderDeriv_one]
          refine (hasDerivAt_of_volterra_one_eq hg_cont.neg (fun s hs ↦ ?_) t ht).deriv
          have hI := (hsol.2.2.2.2 s hs).2
          rw [caputoStepY_def] at hI
          have hrl_neg : riemannLiouvilleIntegral 1 0 (-fun s ↦ sisField β γ (S s) (I s)) s =
              -riemannLiouvilleIntegral 1 0 (fun s ↦ sisField β γ (S s) (I s)) s :=
            riemannLiouvilleIntegral_neg 1 0 (fun s ↦ sisField β γ (S s) (I s)) s
          rw [hsol.2.2.2.1, hrl_neg]; linarith
        · rw [fracOrderDeriv_of_ne_one hα₂_lt.ne]
          refine caputoDeriv_eq_of_volterra_eq ⟨hα₂.1, hα₂_lt⟩ hT_pos hsol.2.1 hg_cont.neg
            (fun s hs ↦ ?_) hderiv_I t ht
          have hI := (hsol.2.2.2.2 s hs).2
          rw [caputoStepY_def] at hI
          have hrl_neg : riemannLiouvilleIntegral α₂ 0 (-fun s ↦ sisField β γ (S s) (I s)) s =
              -riemannLiouvilleIntegral α₂ 0 (fun s ↦ sisField β γ (S s) (I s)) s :=
            riemannLiouvilleIntegral_neg α₂ 0 (fun s ↦ sisField β γ (S s) (I s)) s
          rw [hsol.2.2.2.1, hrl_neg]; linarith

/-- Every global nonnegative Volterra SIS solution on $[0, \infty)$ with $S + I > 0$ satisfies the
Caputo kernel integrability (or differentiability at order $1$) guard and solves the mixed-order
Caputo SIS differential equations on $(0, \infty)$. -/
theorem isCaputoSISSolIci_of_volterra {α₁ α₂ β γ S₀ I₀ : ℝ} {S I : ℝ → ℝ}
    (hα₁ : α₁ ∈ Ioc 0 1) (hα₂ : α₂ ∈ Ioc 0 1)
    (hpos : ∀ t ∈ Ici 0, 0 ≤ S t ∧ 0 ≤ I t ∧ 0 < S t + I t)
    (hsol : IsCaputoSISVolterraSolIci α₁ α₂ β γ S₀ I₀ S I) :
    IsCaputoSISSolIci α₁ α₂ β γ S₀ I₀ S I := by
  rw [isCaputoSISSolIci_iff_forall]
  intro T hT
  exact isCaputoSISSolOn_of_volterra hα₁ hα₂ hT (fun t ht ↦ hpos t ht.1)
    (isCaputoSISVolterraSolIci_iff_forall.mp hsol T hT)

/-! ### 3. Theorem 1: Local and Global Existence of Positive Solutions -/

/-- **Theorem 1 (Local existence for $\beta > \gamma$)**: when $\alpha_1, \alpha_2 \in (0, 1]$,
$0 < \gamma < \beta$, and $S_0, I_0 > 0$, there exists $T > 0$ satisfying the explicit target
$G(T; \alpha_1, \alpha_2) = \mathrm{localTimeTestTarget}\,\beta\,\gamma\,S_0\,I_0$, and for every
such $T > 0$ the mixed-order Caputo SIS system admits a unique positive solution $(S, I)$ on
$[0, T]$ with $(S(t), I(t)) \in Q_{S_0, I_0}$. -/
theorem theorem1_local_existence {α₁ α₂ β γ S₀ I₀ T : ℝ}
    (hα₁ : α₁ ∈ Ioc 0 1) (hα₂ : α₂ ∈ Ioc 0 1) (hγ : 0 < γ) (hγβ : γ < β)
    (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) (hT : 0 < T)
    (hTeq : caputoBoundG T α₁ α₂ = localTimeTestTarget β γ S₀ I₀) :
    ∃ S I : ℝ → ℝ,
      (∀ t ∈ Icc 0 T, (S t, I t) ∈ localBox S₀ I₀ (localEpsilon S₀ I₀)) ∧
      (∀ t ∈ Icc 0 T, 0 < S t ∧ 0 < I t) ∧
      IsCaputoSISVolterraSolOn α₁ α₂ β γ S₀ I₀ T S I ∧
      IsCaputoSISSolOn α₁ α₂ β γ S₀ I₀ T S I := by
  have hβ : 0 < β := hγ.trans hγβ
  let ε := localEpsilon S₀ I₀
  let P := localBox S₀ I₀ ε
  let clampX : ℝ → ℝ := fun x ↦ max (S₀ / 2) (min ((3 / 2) * S₀) x)
  let clampY : ℝ → ℝ := fun y ↦ max (I₀ / 2) (min ((3 / 2) * I₀) y)
  let F : ℝ × ℝ → ℝ := fun p ↦ sisField β γ (clampX p.1) (clampY p.2)
  have hclampX_bd : ∀ x, S₀ / 2 ≤ clampX x ∧ clampX x ≤ (3 / 2) * S₀ := fun x ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclampY_bd : ∀ y, I₀ / 2 ≤ clampY y ∧ clampY y ≤ (3 / 2) * I₀ := fun y ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclampX_lip : ∀ x₁ x₂, |clampX x₁ - clampX x₂| ≤ |x₁ - x₂| := fun x₁ x₂ ↦ by
    dsimp [clampX]
    exact (abs_max_sub_max_le_max _ _ _ _).trans
      (max_le (by simp) (abs_min_sub_min_le_max _ _ _ _ |>.trans (max_le (by simp) le_rfl)))
  have hclampY_lip : ∀ y₁ y₂, |clampY y₁ - clampY y₂| ≤ |y₁ - y₂| := fun y₁ y₂ ↦ by
    dsimp [clampY]
    exact (abs_max_sub_max_le_max _ _ _ _).trans
      (max_le (by simp) (abs_min_sub_min_le_max _ _ _ _ |>.trans (max_le (by simp) le_rfl)))
  have hclampX_cont : Continuous clampX :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclampY_cont : Continuous clampY :=
    continuous_const.max (continuous_const.min continuous_id)
  have hF_cont : Continuous F := by
    change Continuous ((fun p : ℝ × ℝ ↦ sisField β γ p.1 p.2) ∘
      fun p : ℝ × ℝ ↦ (clampX p.1, clampY p.2))
    refine (continuousOn_sisField_pos β γ).comp_continuous
      ((hclampX_cont.comp continuous_fst).prodMk (hclampY_cont.comp continuous_snd)) fun p ↦ ?_
    exact ⟨lt_of_lt_of_le (half_pos hS₀) (hclampX_bd p.1).1,
      lt_of_lt_of_le (half_pos hI₀) (hclampY_bd p.2).1⟩
  have hF_lip : ∀ p q : ℝ × ℝ, |F p - F q| ≤ (β + γ) * (|p.1 - q.1| + |p.2 - q.2|) := by
    intro p q
    have hx₁ : 0 < clampX p.1 := lt_of_lt_of_le (half_pos hS₀) (hclampX_bd p.1).1
    have hy₁ : 0 < clampY p.2 := lt_of_lt_of_le (half_pos hI₀) (hclampY_bd p.2).1
    have hx₂ : 0 < clampX q.1 := lt_of_lt_of_le (half_pos hS₀) (hclampX_bd q.1).1
    have hy₂ : 0 < clampY q.2 := lt_of_lt_of_le (half_pos hI₀) (hclampY_bd q.2).1
    have h1 := abs_sisField_sub_sisField_le β γ hx₁.le hy₁.le (add_pos hx₁ hy₁)
      hx₂.le hy₂.le (add_pos hx₂ hy₂)
    rw [abs_of_pos hβ, abs_of_pos hγ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (add_le_add (hclampX_lip p.1 q.1) (hclampY_lip p.2 q.2)) (by linarith))
  have hF_eq_on_P : ∀ p ∈ P, F p = sisField β γ p.1 p.2 := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := mem_localBox_iff.mp hp
    have hε_mul : ε * I₀ ≤ S₀ / 2 := localEpsilon_mul_le hI₀
    have hε_half : ε ≤ 1 / 2 := localEpsilon_le_half S₀ I₀
    have hx_lo : S₀ / 2 ≤ p.1 := by linarith
    have hx_hi : p.1 ≤ (3 / 2) * S₀ := by linarith
    have hy_lo : I₀ / 2 ≤ p.2 := by nlinarith
    have hy_hi : p.2 ≤ (3 / 2) * I₀ := by nlinarith
    dsimp [F, clampX, clampY]
    rw [min_eq_right hx_hi, max_eq_right hx_lo, min_eq_right hy_hi, max_eq_right hy_lo]
  have hP_step : ∀ x y : ℝ → ℝ, ContinuousOn x (Icc 0 T) → ContinuousOn y (Icc 0 T) →
      (∀ t ∈ Icc 0 T, (x t, y t) ∈ P) →
      ∀ t ∈ Icc 0 T,
        (S₀ + riemannLiouvilleIntegral α₁ 0 (fun s ↦ F (x s, y s)) t,
         I₀ - riemannLiouvilleIntegral α₂ 0 (fun s ↦ F (x s, y s)) t) ∈ P := by
    intro x y hcx hcy hbox t ht
    have hinv := lemma2_invariance_at_testTime hα₁ hα₂ hγ hγβ hS₀ hI₀ hTeq hcx hcy hbox t ht
    have hc1 : riemannLiouvilleIntegral α₁ 0 (fun s ↦ F (x s, y s)) t =
        riemannLiouvilleIntegral α₁ 0 (fun s ↦ sisField β γ (x s) (y s)) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦
        hF_eq_on_P (x s, y s) (hbox s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    have hc2 : riemannLiouvilleIntegral α₂ 0 (fun s ↦ F (x s, y s)) t =
        riemannLiouvilleIntegral α₂ 0 (fun s ↦ sisField β γ (x s) (y s)) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦
        hF_eq_on_P (x s, y s) (hbox s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    simpa [caputoStepX_def, caputoStepY_def, hc1, hc2] using hinv
  obtain ⟨S, I, hcx, hcy, hS0, hI0, hP_mem, hvol_F⟩ :=
    exists_volterra_fixedPt_of_lipschitz (S₀ := S₀) (I₀ := I₀) hα₁.1 hα₂.1 hT.le hF_cont
      (by linarith) hF_lip (isCompact_localBox S₀ I₀ ε).isClosed
      (init_mem_localBox (localEpsilon_pos hS₀ hI₀).le hI₀.le) hP_step
  have hpos : ∀ t ∈ Icc 0 T, 0 < S t ∧ 0 < I t := fun t ht ↦
    ⟨localBox_pos_fst (localEpsilon_mul_lt hS₀ hI₀) (hP_mem t ht),
     localBox_pos_snd hI₀ (localEpsilon_lt_one S₀ I₀) (hP_mem t ht)⟩
  have hvol_eq : ∀ t ∈ Icc 0 T,
      S t = caputoStepX α₁ β γ S₀ S I t ∧ I t = caputoStepY α₂ β γ I₀ S I t := by
    intro t ht
    have hc1 : riemannLiouvilleIntegral α₁ 0 (fun s ↦ F (S s, I s)) t =
        riemannLiouvilleIntegral α₁ 0 (fun s ↦ sisField β γ (S s) (I s)) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦
        hF_eq_on_P (S s, I s) (hP_mem s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    have hc2 : riemannLiouvilleIntegral α₂ 0 (fun s ↦ F (S s, I s)) t =
        riemannLiouvilleIntegral α₂ 0 (fun s ↦ sisField β γ (S s) (I s)) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦
        hF_eq_on_P (S s, I s) (hP_mem s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    refine ⟨?_, ?_⟩
    · rw [(hvol_F t ht).1, caputoStepX_def, hc1]
    · rw [(hvol_F t ht).2, caputoStepY_def, hc2]
  have hvol := caputoSISVolterraSolOn_of_continuous hα₁ hα₂ hT.le hcx hcy
    (fun t ht ↦ ⟨(hpos t ht).1.le, (hpos t ht).2.le, add_pos (hpos t ht).1 (hpos t ht).2⟩)
    hS0 hI0 hvol_eq
  have hcap := isCaputoSISSolOn_of_volterra hα₁ hα₂ hT.le
    (fun t ht ↦ ⟨(hpos t ht).1.le, (hpos t ht).2.le, add_pos (hpos t ht).1 (hpos t ht).2⟩)
    hvol
  exact ⟨S, I, hP_mem, hpos, hvol, hcap⟩

private lemma exists_positive_volterraSolOn_of_le {α₁ α₂ β γ S₀ I₀ T : ℝ}
    (hα₁ : α₁ ∈ Ioc 0 1) (hα₂ : α₂ ∈ Ioc 0 1) (hβ : 0 < β) (hβγ : β ≤ γ)
    (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) (hT : 0 < T) :
    ∃ S I : ℝ → ℝ,
      (∀ t ∈ Icc 0 T, 0 < S t ∧ 0 < I t) ∧
      IsCaputoSISVolterraSolOn α₁ α₂ β γ S₀ I₀ T S I := by
  have hγ : 0 < γ := hβ.trans_le hβγ
  let clampX : ℝ → ℝ := fun x ↦ max S₀ x
  let clampY : ℝ → ℝ := fun y ↦ max 0 y
  let F : ℝ × ℝ → ℝ := fun p ↦ sisField β γ (clampX p.1) (clampY p.2)
  have hclampX_lip : ∀ x₁ x₂, |clampX x₁ - clampX x₂| ≤ |x₁ - x₂| := fun x₁ x₂ ↦
    (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) le_rfl)
  have hclampY_lip : ∀ y₁ y₂, |clampY y₁ - clampY y₂| ≤ |y₁ - y₂| := fun y₁ y₂ ↦
    (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) le_rfl)
  have hF_cont : Continuous F := by
    change Continuous ((fun p : ℝ × ℝ ↦ sisField β γ p.1 p.2) ∘
      fun p : ℝ × ℝ ↦ (clampX p.1, clampY p.2))
    refine (continuousOn_sisField β γ).comp_continuous
      (((continuous_const.max continuous_id).comp continuous_fst).prodMk
        ((continuous_const.max continuous_id).comp continuous_snd))
      fun p ↦ add_pos_of_pos_of_nonneg (lt_of_lt_of_le hS₀ (le_max_left _ _)) (le_max_left _ _)
  have hF_lip : ∀ p q : ℝ × ℝ, |F p - F q| ≤ (β + γ) * (|p.1 - q.1| + |p.2 - q.2|) := by
    intro p q
    have hx₁ : 0 < clampX p.1 := lt_of_lt_of_le hS₀ (le_max_left _ _)
    have hy₁ : 0 ≤ clampY p.2 := le_max_left _ _
    have hx₂ : 0 < clampX q.1 := lt_of_lt_of_le hS₀ (le_max_left _ _)
    have hy₂ : 0 ≤ clampY q.2 := le_max_left _ _
    have h1 := abs_sisField_sub_sisField_le β γ hx₁.le hy₁ (add_pos_of_pos_of_nonneg hx₁ hy₁)
      hx₂.le hy₂ (add_pos_of_pos_of_nonneg hx₂ hy₂)
    rw [abs_of_pos hβ, abs_of_pos hγ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (add_le_add (hclampX_lip p.1 q.1) (hclampY_lip p.2 q.2)) (by linarith))
  have hF_nonneg : ∀ p : ℝ × ℝ, 0 ≤ F p := by
    intro p
    rcases eq_or_lt_of_le (le_max_left (0 : ℝ) p.2) with h0 | hy_pos
    · dsimp [F, clampY]; rw [← h0, sisField_def, mul_zero]
    · exact (sisField_pos hβ hβγ (lt_of_lt_of_le hS₀ (le_max_left _ _)) hy_pos).le
  have hF_le : ∀ p : ℝ × ℝ, F p ≤ γ * clampY p.2 := fun p ↦
    sisField_le_mul hβ.le (le_trans hS₀.le (le_max_left _ _)) (le_max_left _ _)
  obtain ⟨S, I, hcx, hcy, hS0, hI0, -, hvol_F⟩ :=
    exists_volterra_fixedPt_of_lipschitz (S₀ := S₀) (I₀ := I₀) hα₁.1 hα₂.1 hT.le hF_cont
      (by linarith) hF_lip isClosed_univ (mem_univ _) fun _ _ _ _ _ _ _ ↦ mem_univ _
  have hS_ge : ∀ t ∈ Icc 0 T, S₀ ≤ S t := fun t ht ↦ by
    have hnn : 0 ≤ riemannLiouvilleIntegral α₁ 0 (fun s ↦ F (S s, I s)) t :=
      riemannLiouvilleIntegral_nonneg hα₁.1 fun s _ ↦ hF_nonneg _
    linarith [(hvol_F t ht).1]
  have hI_pos : ∀ t ∈ Icc 0 T, 0 < I t := by
    by_contra! hnot
    obtain ⟨t₁, ht₁, hIt₁⟩ := hnot
    let Z : Set ℝ := Icc 0 T ∩ I ⁻¹' Iic 0
    have hZ_closed : IsClosed Z := hcy.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hZ_ne : Z.Nonempty := ⟨t₁, ht₁, hIt₁⟩
    have hZ_bdd : BddBelow Z := ⟨0, fun t ht ↦ ht.1.1⟩
    let tstar : ℝ := sInf Z
    have htstar_mem : tstar ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
    have htstar_pos : 0 < tstar := by
      refine lt_of_le_of_ne htstar_mem.1.1 ?_
      rintro h0
      have hI0' := htstar_mem.2
      simp only [mem_preimage, mem_Iic, ← h0, hI0] at hI0'
      linarith
    have hI_pos_before : ∀ s ∈ Ico 0 tstar, 0 < I s := by
      intro s hs
      by_contra! hle
      have hsZ : s ∈ Z := ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩, hle⟩
      exact not_lt_of_ge (csInf_le hZ_bdd hsZ) hs.2
    obtain ⟨δ, hδ_pos, hδ_bd⟩ := exists_globalInvTime hα₁ hα₂ hγ
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1)
    have hG2 : 0 < Real.Gamma (α₂ + 1) := Real.Gamma_pos_of_pos (by linarith [hα₂.1])
    have hγ_δ : γ * (δ ^ α₂ / Real.Gamma (α₂ + 1)) ≤ 1 / 3 := by
      have h1 : δ ^ α₂ / Real.Gamma (α₂ + 1) ≤ caputoBoundG δ α₁ α₂ :=
        div_gamma_le_caputoBoundG_right δ α₁ α₂
      have h2 : caputoBoundG δ α₁ α₂ * γ ≤ 1 / 3 := by linarith
      nlinarith
    let t₀ : ℝ := max 0 (tstar - δ)
    have ht₀_nn : 0 ≤ t₀ := le_max_left _ _
    have ht₀_lt : t₀ < tstar := max_lt htstar_pos (by linarith)
    have htstar_sub : tstar - t₀ ≤ δ := by
      have : tstar - δ ≤ t₀ := le_max_right _ _
      linarith
    have hsub_t₀ : Icc t₀ tstar ⊆ Icc 0 T := Icc_subset_Icc ht₀_nn htstar_mem.1.2
    obtain ⟨tmax, htmax_mem, htmax_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨t₀, le_rfl, ht₀_lt.le⟩ (hcy.mono hsub_t₀)
    let M : ℝ := I tmax
    have hM_pos : 0 < M := lt_of_lt_of_le (hI_pos_before t₀ ⟨ht₀_nn, ht₀_lt⟩)
      (htmax_max ⟨le_rfl, ht₀_lt.le⟩)
    have htmax_lt : tmax < tstar := by
      refine lt_of_le_of_ne htmax_mem.2 ?_
      rintro rfl
      have hle0 : M ≤ 0 := htstar_mem.2
      linarith
    have htmax_nn : 0 ≤ tmax := ht₀_nn.trans htmax_mem.1
    have hF_cont_Icc : ContinuousOn (fun s ↦ F (S s, I s)) (Icc 0 T) :=
      hF_cont.comp_continuousOn (hcx.prodMk hcy)
    have hint_tstar : IntegrableOn
        (fun s ↦ ((tstar - s) ^ (α₂ - 1) / Real.Gamma α₂) * F (S s, I s)) (Ioo 0 tstar) := by
      simpa [riemannLiouvilleIntegrable_iff, smul_eq_mul] using
        ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) (a := 0) (x := tstar) hα₂.1
          (hF_cont_Icc.mono (Icc_subset_Icc_right htstar_mem.1.2))
    have hdiff_I : M ≤ riemannLiouvilleIntegral α₂ 0 (fun s ↦ F (S s, I s)) tstar -
        riemannLiouvilleIntegral α₂ 0 (fun s ↦ F (S s, I s)) tmax := by
      have h1 := (hvol_F tmax (hsub_t₀ htmax_mem)).2
      have h2 := (hvol_F tstar htstar_mem.1).2
      have hle0 : I tstar ≤ 0 := htstar_mem.2
      dsimp [M]; linarith
    have hsplit_rl : riemannLiouvilleIntegral α₂ 0 (fun s ↦ F (S s, I s)) tstar -
        riemannLiouvilleIntegral α₂ 0 (fun s ↦ F (S s, I s)) tmax ≤
        riemannLiouvilleIntegral α₂ tmax (fun s ↦ F (S s, I s)) tstar := by
      rcases eq_or_lt_of_le htmax_nn with h0 | htmax_pos
      · rw [← h0, riemannLiouvilleIntegral_same, sub_zero]
      · have h_ico : IntegrableOn
            (fun s ↦ ((tstar - s) ^ (α₂ - 1) / Real.Gamma α₂) * F (S s, I s))
            (Ico tmax tstar) :=
          (hint_tstar.mono_set (Ioo_subset_Ioo_left htmax_pos.le)).congr_set_ae Ioo_ae_eq_Ico.symm
        have h_left : IntegrableOn
            (fun s ↦ ((tstar - s) ^ (α₂ - 1) / Real.Gamma α₂) * F (S s, I s)) (Ioo 0 tmax) :=
          hint_tstar.mono_set (Ioo_subset_Ioo_right htmax_lt.le)
        have h_tmax_int : IntegrableOn
            (fun s ↦ ((tmax - s) ^ (α₂ - 1) / Real.Gamma α₂) * F (S s, I s)) (Ioo 0 tmax) := by
          simpa [riemannLiouvilleIntegrable_iff, smul_eq_mul] using
            ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) (a := 0) (x := tmax) hα₂.1
              (hF_cont_Icc.mono (Icc_subset_Icc_right (hsub_t₀ htmax_mem).2))
        have hGα₂ : 0 < Real.Gamma α₂ := Real.Gamma_pos_of_pos hα₂.1
        have h_left_le : (∫ s in Ioo 0 tmax,
              ((tstar - s) ^ (α₂ - 1) / Real.Gamma α₂) * F (S s, I s)) ≤
            ∫ s in Ioo 0 tmax, ((tmax - s) ^ (α₂ - 1) / Real.Gamma α₂) * F (S s, I s) := by
          refine setIntegral_mono_on h_left h_tmax_int measurableSet_Ioo fun s hs ↦ ?_
          have hpow := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2)
            (by linarith [htmax_lt] : tmax - s ≤ tstar - s) (sub_nonpos.mpr hα₂.2)
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow hGα₂.le) (hF_nonneg _)
        rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
          riemannLiouvilleIntegral_def]
        have hc1 : ∫ s in Ioo 0 tstar, ((tstar - s) ^ (α₂ - 1) / Real.Gamma α₂) • F (S s, I s) =
            (∫ s in Ioo 0 tmax, ((tstar - s) ^ (α₂ - 1) / Real.Gamma α₂) * F (S s, I s)) +
              ∫ s in Ioo tmax tstar, ((tstar - s) ^ (α₂ - 1) / Real.Gamma α₂) * F (S s, I s) := by
          have hc0 : ∫ s in Ioo 0 tstar, ((tstar - s) ^ (α₂ - 1) / Real.Gamma α₂) • F (S s, I s) =
              ∫ s in Ioo 0 tstar, ((tstar - s) ^ (α₂ - 1) / Real.Gamma α₂) * F (S s, I s) :=
            setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ smul_eq_mul _ _
          rw [hc0, ← Ioo_union_Ico_eq_Ioo htmax_pos htmax_lt.le,
            setIntegral_union
              (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 tmax)
                (h2 : _ ∈ Ico tmax tstar) ↦ absurd h1.2 h2.1.not_gt)
              measurableSet_Ico h_left h_ico]
          congr 1
          exact setIntegral_congr_set Ioo_ae_eq_Ico.symm
        have hc2 : ∫ s in Ioo 0 tmax, ((tmax - s) ^ (α₂ - 1) / Real.Gamma α₂) • F (S s, I s) =
            ∫ s in Ioo 0 tmax, ((tmax - s) ^ (α₂ - 1) / Real.Gamma α₂) * F (S s, I s) :=
          setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ smul_eq_mul _ _
        have hc3 : ∫ s in Ioo tmax tstar, ((tstar - s) ^ (α₂ - 1) / Real.Gamma α₂) • F (S s, I s) =
            ∫ s in Ioo tmax tstar, ((tstar - s) ^ (α₂ - 1) / Real.Gamma α₂) * F (S s, I s) :=
          setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ smul_eq_mul _ _
        rw [hc1, hc2, hc3]; linarith
    have htail_bd : riemannLiouvilleIntegral α₂ tmax (fun s ↦ F (S s, I s)) tstar ≤
        (1 / 3) * M := by
      have hbd := norm_riemannLiouvilleIntegral_le (E := ℝ) hα₂.1 htmax_lt.le
        (f := fun s ↦ F (S s, I s)) (M := γ * M) fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg _)]
        have hs_mem : s ∈ Icc t₀ tstar := ⟨htmax_mem.1.trans hs.1.le, hs.2.le⟩
        have hIs : clampY (I s) ≤ M := max_le hM_pos.le (htmax_max hs_mem)
        exact (hF_le _).trans (mul_le_mul_of_nonneg_left hIs hγ.le)
      rw [Real.norm_eq_abs, abs_of_nonneg (riemannLiouvilleIntegral_nonneg hα₂.1
        fun _ _ ↦ hF_nonneg _)] at hbd
      have hpow_le : (tstar - tmax) ^ α₂ ≤ δ ^ α₂ :=
        Real.rpow_le_rpow (sub_nonneg.mpr htmax_lt.le) (by linarith [htmax_mem.1]) hα₂.1.le
      calc riemannLiouvilleIntegral α₂ tmax (fun s ↦ F (S s, I s)) tstar
          ≤ γ * M * (tstar - tmax) ^ α₂ / Real.Gamma (α₂ + 1) := hbd
        _ ≤ γ * M * δ ^ α₂ / Real.Gamma (α₂ + 1) := by gcongr
        _ = M * (γ * (δ ^ α₂ / Real.Gamma (α₂ + 1))) := by ring
        _ ≤ M * (1 / 3) := mul_le_mul_of_nonneg_left hγ_δ hM_pos.le
        _ = (1 / 3) * M := by ring
    linarith
  have hvol_eq : ∀ t ∈ Icc 0 T,
      S t = caputoStepX α₁ β γ S₀ S I t ∧ I t = caputoStepY α₂ β γ I₀ S I t := by
    intro t ht
    have hF_eq : EqOn (fun s ↦ F (S s, I s)) (fun s ↦ sisField β γ (S s) (I s)) (Icc 0 T) := by
      intro s hs
      dsimp [F, clampX, clampY]
      rw [max_eq_right (hS_ge s hs), max_eq_right (hI_pos s hs).le]
    have hc1 : riemannLiouvilleIntegral α₁ 0 (fun s ↦ F (S s, I s)) t =
        riemannLiouvilleIntegral α₁ 0 (fun s ↦ sisField β γ (S s) (I s)) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦ hF_eq ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hc2 : riemannLiouvilleIntegral α₂ 0 (fun s ↦ F (S s, I s)) t =
        riemannLiouvilleIntegral α₂ 0 (fun s ↦ sisField β γ (S s) (I s)) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦ hF_eq ⟨hs.1.le, hs.2.le.trans ht.2⟩
    refine ⟨?_, ?_⟩
    · rw [(hvol_F t ht).1, caputoStepX_def, hc1]
    · rw [(hvol_F t ht).2, caputoStepY_def, hc2]
  refine ⟨S, I, fun t ht ↦ ⟨lt_of_lt_of_le hS₀ (hS_ge t ht), hI_pos t ht⟩, ?_⟩
  exact caputoSISVolterraSolOn_of_continuous hα₁ hα₂ hT.le hcx hcy
    (fun t ht ↦ ⟨(lt_of_lt_of_le hS₀ (hS_ge t ht)).le, (hI_pos t ht).le,
      add_pos (lt_of_lt_of_le hS₀ (hS_ge t ht)) (hI_pos t ht)⟩)
    hS0 hI0 hvol_eq

/-- **Theorem 1 (Global Volterra existence for $\beta \le \gamma$)**: when
$\alpha_1, \alpha_2 \in (0, 1]$, $0 < \beta \le \gamma$, and $S_0, I_0 > 0$, there exists a global
positive Volterra SIS solution $(S, I)$ on $[0, \infty)$. -/
theorem theorem1_global_volterra {α₁ α₂ β γ S₀ I₀ : ℝ}
    (hα₁ : α₁ ∈ Ioc 0 1) (hα₂ : α₂ ∈ Ioc 0 1) (hβ : 0 < β) (hβγ : β ≤ γ)
    (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) :
    ∃ S I : ℝ → ℝ,
      (∀ t ∈ Ici 0, 0 < S t ∧ 0 < I t) ∧
      IsCaputoSISVolterraSolIci α₁ α₂ β γ S₀ I₀ S I := by
  classical
  have hex : ∀ T > 0, ∃ p : (ℝ → ℝ) × (ℝ → ℝ),
      (∀ t ∈ Icc 0 T, 0 < p.1 t ∧ 0 < p.2 t) ∧
      IsCaputoSISVolterraSolOn α₁ α₂ β γ S₀ I₀ T p.1 p.2 := fun T hT ↦ by
    obtain ⟨S, I, hpos, hvol⟩ :=
      exists_positive_volterraSolOn_of_le hα₁ hα₂ hβ hβγ hS₀ hI₀ hT
    exact ⟨(S, I), hpos, hvol⟩
  let solT : ∀ T : ℝ, 0 < T → (ℝ → ℝ) × (ℝ → ℝ) := fun T hT ↦ (hex T hT).choose
  have hsolT_pos : ∀ {T : ℝ} (hT : 0 < T), ∀ t ∈ Icc 0 T,
      0 < (solT T hT).1 t ∧ 0 < (solT T hT).2 t := fun hT ↦ (hex _ hT).choose_spec.1
  have hsolT_vol : ∀ {T : ℝ} (hT : 0 < T),
      IsCaputoSISVolterraSolOn α₁ α₂ β γ S₀ I₀ T (solT T hT).1 (solT T hT).2 :=
    fun hT ↦ (hex _ hT).choose_spec.2
  have hcompat : ∀ {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂), T₁ ≤ T₂ →
      ∀ t ∈ Icc 0 T₁,
        (solT T₁ hT₁).1 t = (solT T₂ hT₂).1 t ∧ (solT T₁ hT₁).2 t = (solT T₂ hT₂).2 t := by
    intro T₁ T₂ hT₁ hT₂ h12
    have hvol₂ := hsolT_vol hT₂
    have hsub : Icc 0 T₁ ⊆ Icc 0 T₂ := Icc_subset_Icc_right h12
    have hres : IsCaputoSISVolterraSolOn α₁ α₂ β γ S₀ I₀ T₁ (solT T₂ hT₂).1 (solT T₂ hT₂).2 :=
      ⟨hvol₂.1.mono (by rw [uIcc_of_le hT₁.le, uIcc_of_le hT₂.le]; exact hsub),
       hvol₂.2.1.mono (by rw [uIcc_of_le hT₁.le, uIcc_of_le hT₂.le]; exact hsub),
       hvol₂.2.2.1, hvol₂.2.2.2.1, fun t ht ↦ hvol₂.2.2.2.2 t (hsub ht)⟩
    have huniq := caputoSISVolterraSolOn_unique hα₁.1 hα₂.1 hT₁.le
      (fun t ht ↦ ⟨(hsolT_pos hT₁ t ht).1.le, (hsolT_pos hT₁ t ht).2.le,
        add_pos (hsolT_pos hT₁ t ht).1 (hsolT_pos hT₁ t ht).2⟩)
      (fun t ht ↦ ⟨(hsolT_pos hT₂ t (hsub ht)).1.le, (hsolT_pos hT₂ t (hsub ht)).2.le,
        add_pos (hsolT_pos hT₂ t (hsub ht)).1 (hsolT_pos hT₂ t (hsub ht)).2⟩)
      (hsolT_vol hT₁) hres
    exact fun t ht ↦ ⟨huniq.1 ht, huniq.2 ht⟩
  let S : ℝ → ℝ := fun t ↦ if ht : 0 ≤ t then (solT (t + 1) (by linarith)).1 t else S₀
  let I : ℝ → ℝ := fun t ↦ if ht : 0 ≤ t then (solT (t + 1) (by linarith)).2 t else I₀
  have hagree : ∀ {T : ℝ} (hT : 0 ≤ T), ∀ t ∈ Icc 0 T,
      S t = (solT (T + 1) (by linarith)).1 t ∧ I t = (solT (T + 1) (by linarith)).2 t := by
    intro T hT t ht
    simp only [S, I, ht.1, ↓reduceDIte]
    exact hcompat (hT₁ := by linarith [ht.1]) (hT₂ := by linarith) (by linarith [ht.2])
      t ⟨ht.1, by linarith⟩
  refine ⟨S, I, fun t ht ↦ ?_, ?_⟩
  · have ht0 : 0 ≤ t := ht
    have ha := hagree ht0 t ⟨ht0, le_rfl⟩
    rw [ha.1, ha.2]
    exact hsolT_pos (by linarith) t ⟨ht0, by linarith⟩
  · rw [isCaputoSISVolterraSolIci_iff_forall]
    intro T hT
    have hvolT := hsolT_vol (show 0 < T + 1 by linarith)
    have hsub : Icc 0 T ⊆ Icc 0 (T + 1) := Icc_subset_Icc_right (by linarith)
    refine ⟨(hvolT.1.mono (by rw [uIcc_of_le hT, uIcc_of_le (by linarith)]; exact hsub)).congr
        (fun t ht ↦ (hagree hT t (by rwa [uIcc_of_le hT] at ht)).1.symm),
      (hvolT.2.1.mono (by rw [uIcc_of_le hT, uIcc_of_le (by linarith)]; exact hsub)).congr
        (fun t ht ↦ (hagree hT t (by rwa [uIcc_of_le hT] at ht)).2.symm),
      ?_, ?_, ?_⟩
    · rw [(hagree hT 0 ⟨le_rfl, hT⟩).1, hvolT.2.2.1]
    · rw [(hagree hT 0 ⟨le_rfl, hT⟩).2, hvolT.2.2.2.1]
    · intro t ht
      have ha := hagree hT t ht
      rw [ha.1, ha.2]
      obtain ⟨hx, hy⟩ := hvolT.2.2.2.2 t (hsub ht)
      refine ⟨hx.trans ?_, hy.trans ?_⟩
      · rw [caputoStepX_def, caputoStepX_def]
        congr 1
        exact riemannLiouvilleIntegral_congr fun s hs ↦ by
          have has := hagree hT s ⟨hs.1.le, hs.2.le.trans ht.2⟩
          rw [has.1, has.2]
      · rw [caputoStepY_def, caputoStepY_def]
        congr 1
        exact riemannLiouvilleIntegral_congr fun s hs ↦ by
          have has := hagree hT s ⟨hs.1.le, hs.2.le.trans ht.2⟩
          rw [has.1, has.2]

/-- **Theorem 1 (Global existence for $\beta \le \gamma$)**: when
$\alpha_1, \alpha_2 \in (0, 1]$, $0 < \beta \le \gamma$, and $S_0, I_0 > 0$, there exists a global
positive solution $(S, I)$ on $[0, \infty)$ solving both the Volterra system and the mixed-order
Caputo SIS differential equations on $(0, \infty)$. -/
theorem theorem1_global_existence {α₁ α₂ β γ S₀ I₀ : ℝ}
    (hα₁ : α₁ ∈ Ioc 0 1) (hα₂ : α₂ ∈ Ioc 0 1) (hβ : 0 < β) (hβγ : β ≤ γ)
    (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) :
    ∃ S I : ℝ → ℝ,
      (∀ t ∈ Ici 0, 0 < S t ∧ 0 < I t) ∧
      IsCaputoSISVolterraSolIci α₁ α₂ β γ S₀ I₀ S I ∧
      IsCaputoSISSolIci α₁ α₂ β γ S₀ I₀ S I := by
  obtain ⟨S, I, hpos, hvol⟩ := theorem1_global_volterra hα₁ hα₂ hβ hβγ hS₀ hI₀
  exact ⟨S, I, hpos, hvol, isCaputoSISSolIci_of_volterra hα₁ hα₂
    (fun t ht ↦ ⟨(hpos t ht).1.le, (hpos t ht).2.le, add_pos (hpos t ht).1 (hpos t ht).2⟩)
    hvol⟩

/-- Non-vacuity benchmark for Theorem 1: verifies joint satisfiability of the hypotheses and
existence of positive Volterra and Caputo differential solutions in both the global regime
($\alpha_1 = 1/2, \alpha_2 = 3/4, \beta = 1/5 \le \gamma = 1/2, S_0 = 8, I_0 = 2$) and the local
regime ($\alpha_1 = 1/2, \alpha_2 = 3/4, \beta = 7/10 > \gamma = 1/5, S_0 = 8, I_0 = 2$). -/
theorem theorem1_benchmark_witness :
    (∃ S I : ℝ → ℝ,
      (∀ t ∈ Ici 0, 0 < S t ∧ 0 < I t) ∧
      IsCaputoSISSolIci (1 / 2) (3 / 4) (1 / 5) (1 / 2) 8 2 S I) ∧
    (∃ T > 0, ∃ S I : ℝ → ℝ,
      (∀ t ∈ Icc 0 T, 0 < S t ∧ 0 < I t) ∧
      IsCaputoSISSolOn (1 / 2) (3 / 4) (7 / 10) (1 / 5) 8 2 T S I) := by
  have hα₁ : (1 / 2 : ℝ) ∈ Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hα₂ : (3 / 4 : ℝ) ∈ Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨S, I, hpos, _, hcap⟩ :=
      theorem1_global_existence (β := 1 / 5) (γ := 1 / 2) (S₀ := 8) (I₀ := 2)
        hα₁ hα₂ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨S, I, hpos, hcap⟩
  · obtain ⟨T, hT, hTeq⟩ :=
      exists_localTime_eq_Test (β := 7 / 10) (γ := 1 / 5) (S₀ := 8) (I₀ := 2)
        hα₁ hα₂ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨S, I, _, hpos, _, hcap⟩ :=
      theorem1_local_existence (β := 7 / 10) (γ := 1 / 5) (S₀ := 8) (I₀ := 2)
        hα₁ hα₂ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hT hTeq
    exact ⟨T, hT, S, I, hpos, hcap⟩

end Papers.arxiv_2107_02877
