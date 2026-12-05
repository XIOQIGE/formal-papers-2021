module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Mehlitz, Gerd Wachsmuth,
   "Subdifferentiation of Nonconvex Sparsity-Promoting Functionals on Lebesgue Spaces",
   arXiv:2107.09340v1, https://arxiv.org/abs/2107.09340, DOI: https://doi.org/10.1137/21m1435173.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.Atomless
public import Papers.arxiv_2107_09340.SlowlyDecreasing

import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fréchet Subdifferential of $q_{s,0}$ for $s \in [1, \infty)$

Formalization of §3.1 ("The case $p = 0$: Fréchet subdifferential") of Patrick Mehlitz and Gerd
Wachsmuth, *Subdifferentiation of nonconvex sparsity-promoting functionals on Lebesgue spaces*
(`SubdifferentialsSparsity.tex`, `arXiv:2107.09340v1`,
lines 932–1274), on general finite measure spaces, invoking `[IsAtomless μ]` solely for the $s = 1$
impossibility and characterization results where positive-measure sets are split.

## Main declarations

- `ae_eq_zero_of_mem_lpFrechetSubdiff_zero`, `lpFrechetSubdiff_sparsityFunctional_zero_subset`.
- `zero_mem_lpFrechetSubdiff_sparsityFunctional_zero_of_isSlowlyDecreasing`,
  `zero_mem_lpFrechetSubdiff_sparsityFunctional_zero_of_zero`,
  `lpFrechetSubdiff_sparsityFunctional_one_zero_eq_empty_of_ne_zero`,
  `isSlowlyDecreasing_of_nonempty_lpFrechetSubdiff_zero`,
  `nonempty_lpFrechetSubdiff_sparsityFunctional_zero_iff`.
- `lpFrechetSubdiff_sparsityFunctional_one_zero`.
- `lpFrechetSubdiff_sparsityFunctional_zero`.
- `eq_zero_and_fderiv_eq_zero_of_isLocalMin_add_sparsityFunctional_one_zero`,
  `ae_eq_zero_and_isSlowlyDecreasing_of_isLocalMin_add_sparsityFunctional_zero`.

## Source correspondence

- Lemma 3.1: `ae_eq_zero_of_mem_lpFrechetSubdiff_zero`,
  `lpFrechetSubdiff_sparsityFunctional_zero_subset`.
- Lemma 3.2:
  `zero_mem_lpFrechetSubdiff_sparsityFunctional_zero_of_isSlowlyDecreasing`,
  `zero_mem_lpFrechetSubdiff_sparsityFunctional_zero_of_zero`,
  `lpFrechetSubdiff_sparsityFunctional_one_zero_eq_empty_of_ne_zero`,
  `isSlowlyDecreasing_of_nonempty_lpFrechetSubdiff_zero`,
  `nonempty_lpFrechetSubdiff_sparsityFunctional_zero_iff`.
- Theorem 3.3: `lpFrechetSubdiff_sparsityFunctional_one_zero`.
- Theorem 3.5: `lpFrechetSubdiff_sparsityFunctional_zero`.
- Remark 3.4:
  `eq_zero_and_fderiv_eq_zero_of_isLocalMin_add_sparsityFunctional_one_zero`.
- Remark 3.6:
  `ae_eq_zero_and_isSlowlyDecreasing_of_isLocalMin_add_sparsityFunctional_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_09340

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma exists_seq_lt_of_not_mem_lpFrechetSubdiff {μ : Measure Ω} {s r : ℝ≥0∞}
    [Fact (1 ≤ s)] {φ : Lp ℝ s μ → ℝ} {uBar : Lp ℝ s μ} {η : Lp ℝ r μ}
    (hnot : η ∉ lpFrechetSubdiff μ r φ uBar) :
    ∃ ε > (0 : ℝ), ∃ h : ℕ → Lp ℝ s μ, (∀ k, h k ≠ 0) ∧ Tendsto h atTop (𝓝 0) ∧
      ∀ k, φ (uBar + h k) - φ uBar - ∫ x, η x * h k x ∂μ < -(ε * ‖h k‖) := by
  rw [mem_lpFrechetSubdiff_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hnot_ev⟩ := hnot
  have hstep : ∀ k : ℕ, ∃ u : Lp ℝ s μ, dist u uBar < 1 / ((k : ℝ) + 1) ∧
      φ u < φ uBar + ∫ x, η x * (u - uBar) x ∂μ - ε * ‖u - uBar‖ := fun k ↦ by
    obtain ⟨u, hu_lt, hu_ball⟩ :=
      (hnot_ev.and_eventually (Metric.ball_mem_nhds uBar (by positivity :
        (0 : ℝ) < 1 / ((k : ℝ) + 1)))).exists
    exact ⟨u, Metric.mem_ball.1 hu_ball, hu_lt⟩
  choose u hu_dist hu_lt using hstep
  let h : ℕ → Lp ℝ s μ := fun k ↦ u k - uBar
  have hh_ne : ∀ k, h k ≠ 0 := fun k hk0 ↦ by
    have hu_eq : u k = uBar := sub_eq_zero.1 hk0
    have hint0 : ∫ x, η x * (0 : Lp ℝ s μ) x ∂μ = 0 := integral_eq_zero_of_ae
      ((Lp.coeFn_zero ℝ s μ).mono fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, mul_zero])
    have hlt := hu_lt k
    rw [hu_eq, sub_self, hint0, norm_zero, mul_zero, add_zero, sub_zero] at hlt
    exact lt_irrefl _ hlt
  have hnorm_lim : Tendsto (fun k ↦ ‖h k‖) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ norm_nonneg _)
      (fun k ↦ (by simpa [h, dist_eq_norm] using (hu_dist k).le : ‖h k‖ ≤ 1 / ((k : ℝ) + 1)))
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨ε, hε, h, hh_ne, tendsto_zero_iff_norm_tendsto_zero.2 hnorm_lim, fun k ↦ ?_⟩
  have hlt := hu_lt k
  have hadd : uBar + h k = u k := by dsimp [h]; abel
  rw [hadd]
  dsimp only [h] at *
  linarith

private lemma exists_subset_measureReal_pos_tendsto_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    [IsAtomless μ] {S : Set Ω} (hS_m : MeasurableSet S) (hS_pos : 0 < μ S) :
    ∃ A : ℕ → Set Ω, (∀ k, MeasurableSet (A k)) ∧ (∀ k, A k ⊆ S) ∧
      (∀ k, 0 < μ.real (A k)) ∧ Tendsto (fun k ↦ μ.real (A k)) atTop (𝓝 0) := by
  have hc : 0 < μ.real S := ENNReal.toReal_pos hS_pos.ne' (measure_ne_top μ S)
  have hstep : ∀ k : ℕ, ∃ B, MeasurableSet B ∧ B ⊆ S ∧
      μ B = ENNReal.ofReal (μ.real S * (1 / ((k : ℝ) + 1))) := fun k ↦ by
    refine IsAtomless.exists_subset_measure_eq hS_m ?_
    have hle1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hmul : μ.real S * (1 / ((k : ℝ) + 1)) ≤ μ.real S := mul_le_of_le_one_right hc.le hle1
    calc ENNReal.ofReal (μ.real S * (1 / ((k : ℝ) + 1)))
        ≤ ENNReal.ofReal (μ.real S) := ENNReal.ofReal_le_ofReal hmul
      _ = μ S := by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ S)]
  choose A hA_m hA_sub hA_eq using hstep
  have hA_real : ∀ k, μ.real (A k) = μ.real S * (1 / ((k : ℝ) + 1)) := fun k ↦ by
    rw [measureReal_def, hA_eq k, ENNReal.toReal_ofReal (by positivity)]
  have hlim : Tendsto (fun k : ℕ ↦ μ.real S * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := μ.real S)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨A, hA_m, hA_sub, fun k ↦ ?_, hlim.congr fun k ↦ (hA_real k).symm⟩
  rw [hA_real k]
  positivity

private lemma eventually_measureReal_add_eq_zero_le_mul_norm {μ : Measure Ω} [IsFiniteMeasure μ]
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ∞) {uBar : Lp ℝ s μ} (hSD : IsSlowlyDecreasing μ uBar)
    {u : Ω → ℝ} (hu_m : Measurable u) (hu_ae : uBar =ᵐ[μ] u)
    {h : ℕ → Lp ℝ s μ} (hh_ne : ∀ k, h k ≠ 0) (hh_lim : Tendsto h atTop (𝓝 0))
    {hf : ℕ → Ω → ℝ} (hhf_m : ∀ k, Measurable (hf k)) (hhf_ae : ∀ k, h k =ᵐ[μ] hf k)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, μ.real {x | u x ≠ 0 ∧ u x + hf k x = 0} ≤ δ * ‖h k‖ := by
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  obtain ⟨φ, hφ_mono, hφ⟩ := extraction_of_frequently_atTop hnot
  let A : ℕ → Set Ω := fun k ↦ {x | u x ≠ 0 ∧ u x + hf (φ k) x = 0}
  have hA_m : ∀ k, MeasurableSet (A k) := fun k ↦
    (hu_m (measurableSet_singleton 0).compl).inter
      ((hu_m.add (hhf_m (φ k))) (measurableSet_singleton 0))
  have hA_pos : ∀ k, 0 < μ.real (A k) := fun k ↦
    lt_of_le_of_lt (mul_nonneg hδ.le (norm_nonneg _)) (lt_of_not_ge (hφ k))
  have hA_ae : ∀ k, ∀ᵐ x ∂μ, x ∈ A k → uBar x ≠ 0 := fun k ↦
    hu_ae.mono fun x hux hxA ↦ by rw [hux]; exact hxA.1
  have hnorm_le : ∀ k, setLpNorm μ s.toReal (A k) uBar ≤ ‖h (φ k)‖ := fun k ↦ by
    have hnorm_ae : ∀ᵐ x ∂μ.restrict (A k), ‖uBar x‖ = ‖h (φ k) x‖ := by
      rw [ae_restrict_iff' (hA_m k)]
      filter_upwards [hu_ae, hhf_ae (φ k)] with x hux hhx hxA
      have heq : u x = -hf (φ k) x := eq_neg_iff_add_eq_zero.2 hxA.2
      rw [hux, hhx, heq, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    calc setLpNorm μ s.toReal (A k) uBar
        = (eLpNorm uBar s (μ.restrict (A k))).toReal :=
          setLpNorm_toReal_eq_eLpNorm_restrict hs_top (A k) uBar
      _ = (eLpNorm (h (φ k)) s (μ.restrict (A k))).toReal := by
          rw [eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable uBar).restrict
            (Lp.aestronglyMeasurable (h (φ k))).restrict hnorm_ae]
      _ ≤ (eLpNorm (h (φ k)) s μ).toReal :=
          ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
            (eLpNorm_mono_measure _ Measure.restrict_le_self)
      _ = ‖h (φ k)‖ := (Lp.norm_def _).symm
  have hs_pos : 0 < s.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ s)).ne' hs_top
  have hpows_lim : Tendsto (fun k ↦ ‖h (φ k)‖ ^ s.toReal) atTop (𝓝 0) := by
    have hnorm_lim : Tendsto (fun k ↦ ‖h (φ k)‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, norm_zero] using (hh_lim.comp hφ_mono.tendsto_atTop).norm
    have hc : ContinuousAt (fun t : ℝ ↦ t ^ s.toReal) 0 :=
      (continuous_id.rpow_const fun _ ↦ Or.inr hs_pos.le).continuousAt
    have hcomp := hc.tendsto.comp hnorm_lim
    rwa [Real.zero_rpow hs_pos.ne'] at hcomp
  have hA_lim : Tendsto (fun k ↦ μ.real (A k)) atTop (𝓝 0) := by
    let S : ℕ → Set Ω := fun n ↦ {x | u x ≠ 0 ∧ |u x| < 1 / ((n : ℝ) + 1)}
    have hS_m : ∀ n, MeasurableSet (S n) := fun n ↦
      (hu_m (measurableSet_singleton 0).compl).inter
        (measurableSet_lt (continuous_abs.measurable.comp hu_m) measurable_const)
    have hS_anti : Antitone S := fun a b hab x hx ↦
      ⟨hx.1, hx.2.trans_le (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hab 1))⟩
    have hS_empty : ⋂ n, S n = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx ↦ ?_
      rw [mem_iInter] at hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) (abs_pos.2 (hx 0).1)
      exact (hx n).2.not_gt hn
    have hS_lim : Tendsto (fun n ↦ μ.real (S n)) atTop (𝓝 0) := by
      have h_enn : Tendsto (fun n ↦ μ (S n)) atTop (𝓝 0) := by
        have ht := tendsto_measure_iInter_atTop (fun n ↦ (hS_m n).nullMeasurableSet)
          hS_anti ⟨0, measure_ne_top μ _⟩
        rwa [hS_empty, measure_empty] at ht
      have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h_enn
      rwa [ENNReal.toReal_zero] at hcomp
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hS_lim (η / 2) (half_pos hη)
    have hSN_lt : μ.real (S N) < η / 2 := by
      have hd := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd
    let c : ℝ := 1 / ((N : ℝ) + 1)
    have hc_pos : 0 < c := by positivity
    have hcs_pos : 0 < c ^ s.toReal := Real.rpow_pos_of_pos hc_pos _
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hpows_lim ((η / 2) * c ^ s.toReal) (by positivity)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hpow_lt : ‖h (φ k)‖ ^ s.toReal < (η / 2) * c ^ s.toReal := by
      have hd := hK k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hd
    let T : Set Ω := A k ∩ {x | c ≤ |u x|}
    have hT_m : MeasurableSet T := (hA_m k).inter
      (measurableSet_le measurable_const (continuous_abs.measurable.comp hu_m))
    have hT_int : c ^ s.toReal * μ.real T ≤ ∫ x in T, |uBar x| ^ s.toReal ∂μ := by
      have hmono : ∫ _ in T, c ^ s.toReal ∂μ ≤ ∫ x in T, |uBar x| ^ s.toReal ∂μ := by
        refine integral_mono_ae integrableOn_const
          (integrableOn_abs_rpow_lp hs_top hs_pos le_rfl T uBar) ?_
        rw [EventuallyLE, ae_restrict_iff' hT_m]
        filter_upwards [hu_ae] with x hux hxT
        rw [hux]
        exact Real.rpow_le_rpow hc_pos.le hxT.2 hs_pos.le
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    have hT_sub : ∫ x in T, |uBar x| ^ s.toReal ∂μ ≤ ∫ x in A k, |uBar x| ^ s.toReal ∂μ :=
      setIntegral_mono_set (integrableOn_abs_rpow_lp hs_top hs_pos le_rfl (A k) uBar)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        inter_subset_left.eventuallySubset
    have hAk_pow : ∫ x in A k, |uBar x| ^ s.toReal ∂μ ≤ ‖h (φ k)‖ ^ s.toReal := by
      have heq : ∫ x in A k, |uBar x| ^ s.toReal ∂μ =
          setLpNorm μ s.toReal (A k) uBar ^ s.toReal := by
        rw [setLpNorm_def,
          ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          one_div_mul_cancel hs_pos.ne', Real.rpow_one]
      rw [heq]
      exact Real.rpow_le_rpow (setLpNorm_nonneg _ _ _ _) (hnorm_le k) hs_pos.le
    have hT_lt : μ.real T < η / 2 := lt_of_mul_lt_mul_left
      ((hT_int.trans (hT_sub.trans hAk_pow)).trans_lt (hpow_lt.trans_eq (mul_comm _ _)))
      hcs_pos.le
    have hcov : A k ⊆ T ∪ S N := fun x hx ↦ (le_or_gt c |u x|).imp
      (fun hle ↦ ⟨hx, hle⟩) (fun hlt ↦ ⟨hx.1, hlt⟩)
    have hAk_lt : μ.real (A k) < η :=
      ((measureReal_mono hcov).trans (measureReal_union_le T (S N))).trans_lt (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact hAk_lt
  have hSD_lim := isSlowlyDecreasing_iff_ae.1 hSD A hA_m hA_ae hA_pos hA_lim
  have hge_δ : ∀ k, δ ≤ μ.real (A k) / setLpNorm μ s.toReal (A k) uBar := fun k ↦ by
    have hpos_set : 0 < setLpNorm μ s.toReal (A k) uBar :=
      setLpNorm_pos_of_ae_ne_zero hs_top (hA_m k)
        (ENNReal.toReal_pos_iff.1 (hA_pos k)).1 (hA_ae k)
    exact ((lt_div_iff₀ (norm_pos_iff.2 (hh_ne (φ k)))).2 (lt_of_not_ge (hφ k))).le.trans
      (div_le_div_of_nonneg_left (hA_pos k).le hpos_set (hnorm_le k))
  have hle0 : δ ≤ 0 := ge_of_tendsto' hSD_lim hge_δ
  linarith

private lemma exists_nat_measure_ne_zero_of_pos_subset_iUnion {μ : Measure Ω} {S : Set Ω}
    {T : ℕ → Set Ω} (hS : 0 < μ S) (hcov : S ⊆ ⋃ n, T n) : ∃ n, μ (T n) ≠ 0 := by
  by_contra hall; push Not at hall; exact hS.ne' (measure_mono_null hcov (measure_iUnion_null hall))

private lemma measure_ne_zero_pos_of_ne_zero {μ : Measure Ω} {r : ℝ≥0∞} {v : Lp ℝ r μ}
    (hv : v ≠ 0) {g : Ω → ℝ} (hg_ae : v =ᵐ[μ] g) : 0 < μ {x | g x ≠ 0} := by
  refine pos_iff_ne_zero.2 fun hnull ↦ hv (Lp.ext ?_)
  filter_upwards [hg_ae, Lp.coeFn_zero ℝ r μ, measure_eq_zero_iff_ae_notMem.1 hnull]
    with x hgx h0x hnot
  rw [h0x, hgx]; by_contra hmem; exact hnot hmem

private lemma sparsityFunctional_zero_sub_indicator_neg {μ : Measure Ω} [IsFiniteMeasure μ]
    {s : ℝ≥0∞} {uBar hLp : Lp ℝ s μ} {B : Set Ω} (hB_m : MeasurableSet B)
    (hh_ae : hLp =ᵐ[μ] fun x ↦ -B.indicator uBar x) (hB_ne : ∀ᵐ x ∂μ, x ∈ B → uBar x ≠ 0) :
    sparsityFunctional μ 0 (uBar + hLp) - sparsityFunctional μ 0 uBar = -μ.real B := by
  rw [sparsityFunctional_zero, sparsityFunctional_zero,
    ← integral_sub (integrable_l0Indicator_lp _) (integrable_l0Indicator_lp _)]
  have hcongr : (fun x ↦ l0Indicator ((uBar + hLp) x) - l0Indicator (uBar x)) =ᵐ[μ]
      fun x ↦ B.indicator (fun _ ↦ (-1 : ℝ)) x := by
    filter_upwards [Lp.coeFn_add uBar hLp, hh_ae, hB_ne] with x hadd hhx hne
    rw [hadd, Pi.add_apply, hhx]
    by_cases hxB : x ∈ B
    · simp [hxB, l0Indicator_zero, l0Indicator_of_ne_zero (hne hxB)]
    · simp [hxB]
  rw [integral_congr_ae hcongr, integral_indicator_const (-1 : ℝ) hB_m, smul_eq_mul, mul_neg_one]

private lemma abs_sign_ite (y : ℝ) : |if 0 ≤ y then (1 : ℝ) else -1| = 1 := by
  split_ifs <;> norm_num

private lemma mul_sign_ite (y : ℝ) : y * (if 0 ≤ y then (1 : ℝ) else -1) = |y| := by
  split_ifs with h0 <;> [rw [mul_one, abs_of_nonneg h0]; rw [mul_neg_one, abs_of_neg (not_le.1 h0)]]

private lemma eventually_measureReal_sub_setIntegral_ge {μ : Measure Ω} [IsFiniteMeasure μ]
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs1 : 1 < s) [r.HolderConjugate s] {η : Lp ℝ r μ} {g : Ω → ℝ}
    (hg_m : Measurable g) (hg_ae : η =ᵐ[μ] g) {h : ℕ → Lp ℝ s μ} (hh_lim : Tendsto h atTop (𝓝 0))
    {hf : ℕ → Ω → ℝ} (hhf_ae : ∀ k, h k =ᵐ[μ] hf k) {B : ℕ → Set Ω} {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, -(ε / 2) * ‖h k‖ ≤ μ.real (B k) - ∫ x in B k, g x * hf k x ∂μ := by
  have : Fact (1 ≤ r) := ⟨ENNReal.HolderConjugate.one_le r s⟩
  by_contra hnot_D1
  rw [Filter.not_eventually] at hnot_D1
  obtain ⟨φ, hφ_mono, hφ⟩ := extraction_of_frequently_atTop hnot_D1
  have hholder : ∀ k, |∫ x in B (φ k), g x * hf (φ k) x ∂μ| ≤
      (eLpNorm g r (μ.restrict (B (φ k)))).toReal * ‖h (φ k)‖ := fun k ↦ by
    have h_enorm : ‖∫ x in B (φ k), g x * hf (φ k) x ∂μ‖ₑ ≤
        eLpNorm g r (μ.restrict (B (φ k))) * ‖h (φ k)‖ₑ := by
      calc ‖∫ x in B (φ k), g x * hf (φ k) x ∂μ‖ₑ
          ≤ eLpNorm g r (μ.restrict (B (φ k))) *
              eLpNorm (hf (φ k)) s (μ.restrict (B (φ k))) := TauCeti.enorm_integral_mul_le
        _ ≤ eLpNorm g r (μ.restrict (B (φ k))) * eLpNorm (hf (φ k)) s μ := by
            gcongr; exact Measure.restrict_le_self
        _ = eLpNorm g r (μ.restrict (B (φ k))) * ‖h (φ k)‖ₑ := by
            rw [Lp.eNorm_def, eLpNorm_congr_ae (hhf_ae (φ k))]
    have hg_fin : eLpNorm g r (μ.restrict (B (φ k))) ≠ ∞ :=
      ((eLpNorm_mono_measure g Measure.restrict_le_self).trans_lt
        (((Lp.memLp η).ae_eq hg_ae).eLpNorm_lt_top)).ne
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top hg_fin eNorm_ne_top) h_enorm
    rwa [ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs] at htr
  have hg_le_norm : ∀ k, (eLpNorm g r (μ.restrict (B (φ k)))).toReal ≤ ‖η‖ := fun k ↦ by
    rw [Lp.norm_def, eLpNorm_congr_ae hg_ae]
    exact ENNReal.toReal_mono ((Lp.memLp η).ae_eq hg_ae).eLpNorm_ne_top
      (eLpNorm_mono_measure g Measure.restrict_le_self)
  have hB_le : ∀ k, μ.real (B (φ k)) ≤ ‖η‖ * ‖h (φ k)‖ := fun k ↦ by
    have hφk := lt_of_not_ge (hφ k)
    rw [neg_mul] at hφk
    have h1 : μ.real (B (φ k)) ≤ ∫ x in B (φ k), g x * hf (φ k) x ∂μ - (ε / 2) * ‖h (φ k)‖ := by
      linarith
    have h2 : ∫ x in B (φ k), g x * hf (φ k) x ∂μ ≤
        (eLpNorm g r (μ.restrict (B (φ k)))).toReal * ‖h (φ k)‖ :=
      (le_abs_self _).trans (hholder k)
    have h3 : (eLpNorm g r (μ.restrict (B (φ k)))).toReal * ‖h (φ k)‖ ≤ ‖η‖ * ‖h (φ k)‖ :=
      mul_le_mul_of_nonneg_right (hg_le_norm k) (norm_nonneg _)
    linarith [mul_nonneg (half_pos hε).le (norm_nonneg (h (φ k)))]
  have hnorm_lim : Tendsto (fun k ↦ ‖h (φ k)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, norm_zero] using (hh_lim.comp hφ_mono.tendsto_atTop).norm
  have hB_real_lim : Tendsto (fun k ↦ μ.real (B (φ k))) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun k ↦ ‖η‖ * ‖h (φ k)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hnorm_lim
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) hB_le hrhs
  have hB_lim : Tendsto (fun k ↦ μ (B (φ k))) atTop (𝓝 0) := by
    have h_enn := (ENNReal.continuous_ofReal.tendsto 0).comp hB_real_lim
    rw [ENNReal.ofReal_zero] at h_enn
    refine h_enn.congr fun k ↦ ?_
    simp [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ (B (φ k)))]
  have hr_lt : r < ∞ := (ENNReal.HolderConjugate.lt_top_iff_one_lt r s).2 hs1
  have hr_top : r ≠ ∞ := hr_lt.ne
  have hr0 : r ≠ 0 := ENNReal.HolderConjugate.ne_zero r s
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hg_int : Integrable (fun x ↦ |g x| ^ r.toReal) μ := by
    simpa only [Real.norm_eq_abs] using
      ((Lp.memLp η).ae_eq hg_ae).integrable_norm_rpow hr0 hr_top
  have hint_g_lim : Tendsto (fun k ↦ ∫ x in B (φ k), |g x| ^ r.toReal ∂μ) atTop (𝓝 0) :=
    hg_int.tendsto_setIntegral_nhds_zero hB_lim
  have heLp_g_lim :
      Tendsto (fun k ↦ (eLpNorm g r (μ.restrict (B (φ k)))).toReal) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ t ^ (r.toReal)⁻¹) 0 :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (inv_nonneg.2 hr_pos.le)).continuousAt
    have hcomp := hc.tendsto.comp hint_g_lim
    rw [Real.zero_rpow (inv_ne_zero hr_pos.ne')] at hcomp
    refine hcomp.congr fun k ↦ ?_
    dsimp only [Function.comp_def]
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal hr0 hr_top hg_m.aestronglyMeasurable]
    simp only [Real.norm_eq_abs]
  have hge_half : ∀ k, ε / 2 ≤ (eLpNorm g r (μ.restrict (B (φ k)))).toReal := fun k ↦ by
    have h1 : -(eLpNorm g r (μ.restrict (B (φ k)))).toReal * ‖h (φ k)‖ ≤
        μ.real (B (φ k)) - ∫ x in B (φ k), g x * hf (φ k) x ∂μ := by
      have h2 : ∫ x in B (φ k), g x * hf (φ k) x ∂μ ≤
          (eLpNorm g r (μ.restrict (B (φ k)))).toReal * ‖h (φ k)‖ :=
        (le_abs_self _).trans (hholder k)
      linarith [measureReal_nonneg (μ := μ) (s := B (φ k))]
    have hφk := lt_of_not_ge (hφ k)
    rw [neg_mul] at hφk
    have hlt_mul : (ε / 2) * ‖h (φ k)‖ <
        (eLpNorm g r (μ.restrict (B (φ k)))).toReal * ‖h (φ k)‖ := by linarith
    exact (lt_of_mul_lt_mul_right hlt_mul (norm_nonneg _)).le
  have hle0 : ε / 2 ≤ 0 := ge_of_tendsto' heLp_g_lim hge_half
  linarith

end Helpers

section UpperBound

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Any Fréchet subgradient `η ∈ lpFrechetSubdiff μ r (sparsityFunctional μ 0) uBar` vanishes
a.e. on `{x | uBar x ≠ 0}` (`1 ≤ s < ∞`, Hölder conjugate `r`). -/
theorem ae_eq_zero_of_mem_lpFrechetSubdiff_zero {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ∞)
    [r.HolderConjugate s] {uBar : Lp ℝ s μ} {η : Lp ℝ r μ}
    (hη : η ∈ lpFrechetSubdiff μ r (sparsityFunctional μ 0) uBar) :
    ∀ᵐ x ∂μ, uBar x ≠ 0 → η x = 0 := by
  classical
  by_contra hnot
  let u := (Lp.aestronglyMeasurable uBar).mk uBar
  let g := (Lp.aestronglyMeasurable η).mk η
  have hu_ae : uBar =ᵐ[μ] u := (Lp.aestronglyMeasurable uBar).ae_eq_mk
  have hg_ae : η =ᵐ[μ] g := (Lp.aestronglyMeasurable η).ae_eq_mk
  have hu_m : Measurable u := (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
  have hg_m : Measurable g := (Lp.aestronglyMeasurable η).stronglyMeasurable_mk.measurable
  have hpos_ne : 0 < μ {x | u x ≠ 0 ∧ g x ≠ 0} := by
    refine pos_iff_ne_zero.2 fun hnull ↦ hnot ?_
    filter_upwards [hu_ae, hg_ae, measure_eq_zero_iff_ae_notMem.1 hnull] with x hux hgx hnot_mem
      hne
    by_contra hne_η
    exact hnot_mem ⟨hux ▸ hne, hgx ▸ hne_η⟩
  have hcov : {x | u x ≠ 0 ∧ g x ≠ 0} ⊆
      ⋃ n : ℕ, {x | u x ≠ 0 ∧ 1 / ((n : ℝ) + 1) ≤ |g x|} := fun x ⟨hxu, hxg⟩ ↦ by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) (abs_pos.2 hxg)
    exact mem_iUnion.2 ⟨n, hxu, hn.le⟩
  obtain ⟨n, hn_ne⟩ := exists_nat_measure_ne_zero_of_pos_subset_iUnion hpos_ne hcov
  let ρ : ℝ := 1 / ((n : ℝ) + 1)
  have hρ : 0 < ρ := by positivity
  let Ω' : Set Ω := {x | u x ≠ 0 ∧ ρ ≤ |g x|}
  have hΩ'_m : MeasurableSet Ω' := (hu_m (measurableSet_singleton 0).compl).inter
    (measurableSet_le measurable_const (continuous_abs.measurable.comp hg_m))
  have hΩ'_pos : 0 < μ Ω' := pos_iff_ne_zero.2 hn_ne
  let σ : Ω → ℝ := fun x ↦ if 0 ≤ g x then 1 else -1
  have hσ_abs : ∀ x, |σ x| = 1 := fun x ↦ abs_sign_ite (g x)
  have hσ_mul : ∀ x, g x * σ x = |g x| := fun x ↦ mul_sign_ite (g x)
  have hσ_m : Measurable σ :=
    Measurable.ite (measurableSet_le measurable_const hg_m) measurable_const measurable_const
  let hfun : Ω → ℝ := Ω'.indicator fun x ↦ (1 / 2 : ℝ) * |u x| * σ x
  have hfun_m : Measurable hfun :=
    ((measurable_const.mul (continuous_abs.measurable.comp hu_m)).mul hσ_m).indicator hΩ'_m
  have hfun_le : ∀ x, ‖hfun x‖ ≤ ‖u x‖ := fun x ↦ by
    by_cases hxΩ : x ∈ Ω'
    · simp only [hfun, Set.indicator_of_mem hxΩ, Real.norm_eq_abs, abs_mul, abs_abs, hσ_abs,
        mul_one, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
      linarith [abs_nonneg (u x)]
    · simp [hfun, Set.indicator_of_notMem hxΩ]
  have hfun_mem : MemLp hfun s μ :=
    ((Lp.memLp uBar).ae_eq hu_ae).mono hfun_m.aestronglyMeasurable (Eventually.of_forall hfun_le)
  let hLp : Lp ℝ s μ := hfun_mem.toLp hfun
  have hhLp_ae : hLp =ᵐ[μ] hfun := MemLp.coeFn_toLp hfun_mem
  have hnorm_hLp : ‖hLp‖ = (1 / 2 : ℝ) * setLpNorm μ s.toReal Ω' uBar := by
    have hnorm_ae : ∀ᵐ x ∂μ, ‖hLp x‖ = ‖Ω'.indicator (fun y ↦ (1 / 2 : ℝ) • uBar y) x‖ := by
      filter_upwards [hhLp_ae, hu_ae] with x hx hux
      rw [hx]
      by_cases hxΩ : x ∈ Ω'
      · simp only [hfun, Set.indicator_of_mem hxΩ, Real.norm_eq_abs, abs_mul, abs_abs, smul_eq_mul,
          hux, hσ_abs, mul_one]
      · simp [hfun, Set.indicator_of_notMem hxΩ]
    have haesm : AEStronglyMeasurable (Ω'.indicator (fun y ↦ (1 / 2 : ℝ) • uBar y)) μ :=
      ((Lp.aestronglyMeasurable uBar).const_smul (1 / 2 : ℝ)).indicator hΩ'_m
    rw [Lp.norm_def, eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable hLp) haesm hnorm_ae,
      eLpNorm_indicator_eq_eLpNorm_restrict hΩ'_m.nullMeasurableSet]
    change (eLpNorm ((1 / 2 : ℝ) • ⇑uBar) s (μ.restrict Ω')).toReal = _
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      ← setLpNorm_toReal_eq_eLpNorm_restrict hs_top Ω' uBar]
  have hset_pos : 0 < setLpNorm μ s.toReal Ω' uBar :=
    setLpNorm_pos_of_ae_ne_zero hs_top hΩ'_m hΩ'_pos (hu_ae.mono fun x hux hxΩ ↦ hux.symm ▸ hxΩ.1)
  have hnorm_pos : 0 < ‖hLp‖ := by rw [hnorm_hLp]; positivity
  let c : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let h : ℕ → Lp ℝ s μ := fun k ↦ c k • hLp
  have hh_norm : ∀ k, ‖h k‖ = c k * ‖hLp‖ := fun k ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by dsimp [c]; positivity)]
  have hh_lim : Tendsto h atTop (𝓝 0) := by
    simpa only [zero_smul] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const hLp
  have hq_eq : ∀ k, sparsityFunctional μ 0 (uBar + h k) = sparsityFunctional μ 0 uBar := fun k ↦ by
    rw [sparsityFunctional_zero, sparsityFunctional_zero]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add uBar (h k), Lp.coeFn_smul (c k) hLp, hhLp_ae, hu_ae]
      with x hadd hsmul hfx hux
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hfx, smul_eq_mul, hux]
    by_cases hxΩ : x ∈ Ω'
    · have hck_le : c k ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hsmall : |c k * hfun x| < |u x| := by
        simp only [hfun, Set.indicator_of_mem hxΩ, abs_mul, abs_abs, hσ_abs, mul_one,
          abs_of_pos (by dsimp [c]; positivity : 0 < c k),
          abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
        have hupos : 0 < |u x| := abs_pos.2 hxΩ.1
        calc c k * (1 / 2 * |u x|) ≤ 1 * (1 / 2 * |u x|) :=
              mul_le_mul_of_nonneg_right hck_le (by positivity)
          _ < |u x| := by linarith
      have hsum_ne : u x + c k * hfun x ≠ 0 := fun hsum0 ↦ by
        have habs : |u x| = |c k * hfun x| := by rw [eq_neg_iff_add_eq_zero.2 hsum0, abs_neg]
        linarith
      rw [l0Indicator_of_ne_zero hsum_ne, l0Indicator_of_ne_zero hxΩ.1]
    · simp [hfun, Set.indicator_of_notMem hxΩ]
  let I : ℝ := (1 / 2 : ℝ) * ∫ x in Ω', |g x| * |u x| ∂μ
  have hpair_eq : ∀ k, ∫ x, η x * h k x ∂μ = c k * I := fun k ↦ by
    have hcongr : (fun x ↦ η x * h k x) =ᵐ[μ]
        fun x ↦ c k * ((1 / 2 : ℝ) * Ω'.indicator (fun y ↦ |g y| * |u y|) x) := by
      filter_upwards [Lp.coeFn_smul (c k) hLp, hhLp_ae, hg_ae] with x hsmul hfx hgx
      rw [hsmul, Pi.smul_apply, hfx, smul_eq_mul, hgx]
      by_cases hxΩ : x ∈ Ω'
      · simp only [hfun, Set.indicator_of_mem hxΩ]
        calc g x * (c k * ((1 / 2 : ℝ) * |u x| * σ x))
            = c k * ((1 / 2 : ℝ) * ((g x * σ x) * |u x|)) := by ring
          _ = c k * ((1 / 2 : ℝ) * (|g x| * |u x|)) := by rw [hσ_mul]
      · simp [hfun, Set.indicator_of_notMem hxΩ]
    rw [integral_congr_ae hcongr, integral_const_mul, integral_const_mul, integral_indicator hΩ'_m]
  have hu_int : Integrable (fun x ↦ |u x|) μ :=
    (((Lp.memLp uBar).ae_eq hu_ae).integrable (Fact.out : 1 ≤ s)).norm
  have hgu_int : Integrable (fun x ↦ |g x| * |u x|) μ := by
    simpa only [Real.norm_eq_abs, Pi.mul_def] using
      (((Lp.memLp η).ae_eq hg_ae).norm).integrable_mul (((Lp.memLp uBar).ae_eq hu_ae).norm)
  have hu_pos : 0 < ∫ x in Ω', |u x| ∂μ := by
    have hnonneg : 0 ≤ ∫ x in Ω', |u x| ∂μ := setIntegral_nonneg hΩ'_m fun _ _ ↦ abs_nonneg _
    refine lt_of_le_of_ne hnonneg fun heq0 ↦ ?_
    have hae0 : ∀ᵐ x ∂μ.restrict Ω', |u x| = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
        hu_int.integrableOn).1 heq0.symm
    have hnull : ∀ᵐ x ∂μ, x ∉ Ω' := ((ae_restrict_iff' hΩ'_m).1 hae0).mono fun x hx hxΩ ↦
      hxΩ.1 (abs_eq_zero.1 (hx hxΩ))
    exact hΩ'_pos.ne' (measure_eq_zero_iff_ae_notMem.2 hnull)
  have hI_pos : 0 < I := by
    have hmono : ∫ x in Ω', ρ * |u x| ∂μ ≤ ∫ x in Ω', |g x| * |u x| ∂μ := by
      refine integral_mono_ae (hu_int.integrableOn.const_mul ρ) hgu_int.integrableOn ?_
      rw [EventuallyLE, ae_restrict_iff' hΩ'_m]
      exact Eventually.of_forall fun x hxΩ ↦ mul_le_mul_of_nonneg_right hxΩ.2 (abs_nonneg _)
    rw [integral_const_mul] at hmono
    have hpos : 0 < ∫ x in Ω', |g x| * |u x| ∂μ := lt_of_lt_of_le (mul_pos hρ hu_pos) hmono
    dsimp [I]; positivity
  let ε : ℝ := I / (2 * ‖hLp‖)
  have hε : 0 < ε := by positivity
  have hadd_lim : Tendsto (fun k ↦ uBar + h k) atTop (𝓝 uBar) := by
    simpa only [add_zero] using tendsto_const_nhds.add hh_lim
  obtain ⟨k, hk⟩ := (hadd_lim.eventually (mem_lpFrechetSubdiff_iff.1 hη ε hε)).exists
  rw [add_sub_cancel_left, hq_eq k, hpair_eq k, hh_norm k] at hk
  have hck_pos : 0 < c k := by dsimp [c]; positivity
  have hcancel : ε * (c k * ‖hLp‖) = c k * (I / 2) := by dsimp [ε]; field_simp [hnorm_pos.ne']
  rw [hcancel] at hk
  have hhalf : c k * I - c k * (I / 2) = c k * (I / 2) := by ring
  linarith [mul_pos hck_pos (half_pos hI_pos)]

/-- Upper bound on the Fréchet subdifferential of `sparsityFunctional μ 0` for `1 ≤ s < ∞`. -/
theorem lpFrechetSubdiff_sparsityFunctional_zero_subset {s r : ℝ≥0∞} [Fact (1 ≤ s)]
    (hs_top : s ≠ ∞) [r.HolderConjugate s] (uBar : Lp ℝ s μ) :
    lpFrechetSubdiff μ r (sparsityFunctional μ 0) uBar ⊆
      {η : Lp ℝ r μ | ∀ᵐ x ∂μ, uBar x ≠ 0 → η x = 0} :=
  fun _ hη ↦ ae_eq_zero_of_mem_lpFrechetSubdiff_zero hs_top hη

end UpperBound

section Nonemptiness

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On a finite measure space with `1 ≤ s < ∞`, if `uBar : Lp ℝ s μ` is order-`s` slowly
decreasing, then `0 : Lp ℝ r μ` belongs to `lpFrechetSubdiff μ r (sparsityFunctional μ 0) uBar`. -/
theorem zero_mem_lpFrechetSubdiff_sparsityFunctional_zero_of_isSlowlyDecreasing {μ : Measure Ω}
    [IsFiniteMeasure μ] {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ∞) {uBar : Lp ℝ s μ}
    (hSD : IsSlowlyDecreasing μ uBar) :
    (0 : Lp ℝ r μ) ∈ lpFrechetSubdiff μ r (sparsityFunctional μ 0) uBar := by
  by_contra hnot
  obtain ⟨ε, hε, h, hh_ne, hh_lim, hlt⟩ := exists_seq_lt_of_not_mem_lpFrechetSubdiff hnot
  let u := (Lp.aestronglyMeasurable uBar).mk uBar
  have hu_ae : uBar =ᵐ[μ] u := (Lp.aestronglyMeasurable uBar).ae_eq_mk
  have hu_m : Measurable u := (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
  let hf : ℕ → Ω → ℝ := fun k ↦ (Lp.aestronglyMeasurable (h k)).mk (h k)
  have hhf_ae : ∀ k, h k =ᵐ[μ] hf k := fun k ↦ (Lp.aestronglyMeasurable (h k)).ae_eq_mk
  have hhf_m : ∀ k, Measurable (hf k) :=
    fun k ↦ (Lp.aestronglyMeasurable (h k)).stronglyMeasurable_mk.measurable
  have hev := eventually_measureReal_add_eq_zero_le_mul_norm hs_top hSD hu_m hu_ae hh_ne hh_lim
    hhf_m hhf_ae (half_pos hε)
  obtain ⟨k, hk_le⟩ := hev.exists
  let Ωk : Set Ω := {x | u x ≠ 0 ∧ u x + hf k x = 0}
  have hΩk_m : MeasurableSet Ωk := (hu_m (measurableSet_singleton 0).compl).inter
    ((hu_m.add (hhf_m k)) (measurableSet_singleton 0))
  have hint_pair : ∫ x, (0 : Lp ℝ r μ) x * h k x ∂μ = 0 := integral_eq_zero_of_ae
    ((Lp.coeFn_zero ℝ r μ).mono fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, zero_mul])
  have hdiff_ge :
      -μ.real Ωk ≤ sparsityFunctional μ 0 (uBar + h k) - sparsityFunctional μ 0 uBar := by
    have hneg_eq : -μ.real Ωk = ∫ x, Ωk.indicator (fun _ ↦ (-1 : ℝ)) x ∂μ := by
      rw [integral_indicator_const (-1 : ℝ) hΩk_m, smul_eq_mul, mul_neg_one]
    rw [hneg_eq, sparsityFunctional_zero, sparsityFunctional_zero,
      ← integral_sub (integrable_l0Indicator_lp _) (integrable_l0Indicator_lp _)]
    refine integral_mono_ae ((integrable_const (-1 : ℝ)).indicator hΩk_m)
      ((integrable_l0Indicator_lp _).sub (integrable_l0Indicator_lp _)) ?_
    filter_upwards [Lp.coeFn_add uBar (h k), hu_ae, hhf_ae k] with x hadd hux hhx
    rw [hadd, Pi.add_apply, hux, hhx]
    by_cases hxu : u x = 0
    · have hnot_mem : x ∉ Ωk := fun hmem ↦ hmem.1 hxu
      rw [Set.indicator_of_notMem hnot_mem, hxu, l0Indicator_zero, sub_zero]
      exact l0Indicator_nonneg _
    · by_cases hsum : u x + hf k x = 0
      · have hmem : x ∈ Ωk := ⟨hxu, hsum⟩
        rw [Set.indicator_of_mem hmem, hsum, l0Indicator_zero, l0Indicator_of_ne_zero hxu]
        norm_num
      · have hnot_mem : x ∉ Ωk := fun hmem ↦ hsum hmem.2
        rw [Set.indicator_of_notMem hnot_mem, l0Indicator_of_ne_zero hsum,
          l0Indicator_of_ne_zero hxu, sub_self]
  have hlt_k := hlt k
  rw [hint_pair, sub_zero] at hlt_k
  have hnorm_pos : 0 < ‖h k‖ := norm_pos_iff.2 (hh_ne k)
  have hhalf : ε * ‖h k‖ = 2 * ((ε / 2) * ‖h k‖) := by ring
  linarith [mul_pos (half_pos hε) hnorm_pos]

/-- At `0 : Lp ℝ s μ`, `0 : Lp ℝ r μ` always belongs to
`lpFrechetSubdiff μ r (sparsityFunctional μ 0) 0`. -/
theorem zero_mem_lpFrechetSubdiff_sparsityFunctional_zero_of_zero {μ : Measure Ω} {s r : ℝ≥0∞}
    [Fact (1 ≤ s)] :
    (0 : Lp ℝ r μ) ∈ lpFrechetSubdiff μ r (sparsityFunctional μ 0) (0 : Lp ℝ s μ) := by
  rw [mem_lpFrechetSubdiff_iff]
  intro ε hε
  refine Eventually.of_forall fun u ↦ ?_
  have hint0 : ∫ x, (0 : Lp ℝ r μ) x * (u - 0) x ∂μ = 0 := integral_eq_zero_of_ae
    ((Lp.coeFn_zero ℝ r μ).mono fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, zero_mul])
  rw [sparsityFunctional_apply_zero μ le_rfl, hint0, zero_add, zero_sub]
  exact (neg_nonpos.2 (mul_nonneg hε.le (norm_nonneg _))).trans (sparsityFunctional_nonneg μ 0 u)

/-- On an atomless finite measure space, the Fréchet subdifferential of `sparsityFunctional μ 0` on
`Lp ℝ 1 μ` is empty at every nonzero `uBar ≠ 0`. -/
theorem lpFrechetSubdiff_sparsityFunctional_one_zero_eq_empty_of_ne_zero {μ : Measure Ω}
    [IsFiniteMeasure μ] [IsAtomless μ] {uBar : Lp ℝ 1 μ} (hu : uBar ≠ 0) :
    lpFrechetSubdiff μ ∞ (sparsityFunctional μ 0) uBar = ∅ := by
  refine eq_empty_of_forall_notMem fun η hη ↦ ?_
  have hη_zero := ae_eq_zero_of_mem_lpFrechetSubdiff_zero ENNReal.one_ne_top hη
  let u := (Lp.aestronglyMeasurable uBar).mk uBar
  have hu_ae : uBar =ᵐ[μ] u := (Lp.aestronglyMeasurable uBar).ae_eq_mk
  have hu_m : Measurable u := (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
  have hu_pos : 0 < μ {x | u x ≠ 0} := measure_ne_zero_pos_of_ne_zero hu hu_ae
  have hcov : {x | u x ≠ 0} ⊆ ⋃ n : ℕ, {x | 0 < |u x| ∧ |u x| ≤ (n : ℝ) + 1} := fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt |u x|
    exact mem_iUnion.2 ⟨n, abs_pos.2 hx, by linarith⟩
  obtain ⟨n, hn_ne⟩ := exists_nat_measure_ne_zero_of_pos_subset_iUnion hu_pos hcov
  let ρ : ℝ := (n : ℝ) + 1
  have hρ : 0 < ρ := by positivity
  let Ω' : Set Ω := {x | 0 < |u x| ∧ |u x| ≤ ρ}
  have hΩ'_m : MeasurableSet Ω' :=
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hu_m)).inter
      (measurableSet_le (continuous_abs.measurable.comp hu_m) measurable_const)
  obtain ⟨A, hA_m, hA_sub, hA_pos, hA_lim⟩ :=
    exists_subset_measureReal_pos_tendsto_zero hΩ'_m (pos_iff_ne_zero.2 hn_ne)
  have hmem : ∀ k, MemLp (fun x ↦ -(A k).indicator u x) 1 μ := fun k ↦
    (((Lp.memLp uBar).ae_eq hu_ae).indicator (hA_m k).nullMeasurableSet).neg
  let h : ℕ → Lp ℝ 1 μ := fun k ↦ (hmem k).toLp (fun x ↦ -(A k).indicator u x)
  have hh_ae : ∀ k, h k =ᵐ[μ] fun x ↦ -(A k).indicator u x := fun k ↦ MemLp.coeFn_toLp (hmem k)
  have hh_norm_le : ∀ k, ‖h k‖ ≤ ρ * μ.real (A k) := fun k ↦ by
    rw [L1.norm_eq_integral_norm]
    have hcongr : (fun x ↦ ‖h k x‖) =ᵐ[μ] fun x ↦ (A k).indicator (fun y ↦ |u y|) x := by
      filter_upwards [hh_ae k] with x hx
      rw [hx, Real.norm_eq_abs, abs_neg]
      by_cases hxA : x ∈ A k <;> simp [hxA]
    rw [integral_congr_ae hcongr, integral_indicator (hA_m k)]
    have hu_int : IntegrableOn (fun y ↦ |u y|) (A k) μ :=
      (((Lp.memLp uBar).ae_eq hu_ae).integrable le_rfl).norm.integrableOn
    have hmono : ∫ y in A k, |u y| ∂μ ≤ ∫ _ in A k, ρ ∂μ := by
      refine integral_mono_ae hu_int integrableOn_const ?_
      rw [EventuallyLE, ae_restrict_iff' (hA_m k)]
      exact Eventually.of_forall fun y hyA ↦ (hA_sub k hyA).2
    simpa only [setIntegral_const, smul_eq_mul, mul_comm] using hmono
  have hh_lim : Tendsto h atTop (𝓝 0) := by
    have hrhs_lim : Tendsto (fun k ↦ ρ * μ.real (A k)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hA_lim
    exact tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (fun k ↦ norm_nonneg _) hh_norm_le hrhs_lim)
  have hpair0 : ∀ k, ∫ x, η x * h k x ∂μ = 0 := fun k ↦ by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hh_ae k, hu_ae, hη_zero] with x hhx hux hηx
    rw [hhx]
    by_cases hxA : x ∈ A k
    · rw [hηx (by rw [hux]; exact abs_pos.1 (hA_sub k hxA).1), zero_mul]; rfl
    · simp [hxA]
  have hq_diff : ∀ k, sparsityFunctional μ 0 (uBar + h k) - sparsityFunctional μ 0 uBar =
      -μ.real (A k) := fun k ↦ by
    refine sparsityFunctional_zero_sub_indicator_neg (hA_m k) ?_ ?_
    · filter_upwards [hh_ae k, hu_ae] with x hhx hux
      rw [hhx]
      by_cases hxA : x ∈ A k <;> simp [hxA, hux]
    · exact hu_ae.mono fun x hux hxA ↦ by rw [hux]; exact abs_pos.1 (hA_sub k hxA).1
  let ε : ℝ := 1 / (2 * ρ)
  have hε : 0 < ε := by positivity
  have hadd_lim : Tendsto (fun k ↦ uBar + h k) atTop (𝓝 uBar) := by
    simpa only [add_zero] using tendsto_const_nhds.add hh_lim
  obtain ⟨k, hk⟩ := (hadd_lim.eventually (mem_lpFrechetSubdiff_iff.1 hη ε hε)).exists
  rw [add_sub_cancel_left, hpair0 k] at hk
  have hsub : μ.real (A k) ≤ ε * ‖h k‖ := by linarith [hq_diff k]
  have hle_half : μ.real (A k) ≤ (1 / 2 : ℝ) * μ.real (A k) := by
    calc μ.real (A k) ≤ ε * ‖h k‖ := hsub
      _ ≤ ε * (ρ * μ.real (A k)) := mul_le_mul_of_nonneg_left (hh_norm_le k) hε.le
      _ = (1 / 2 : ℝ) * μ.real (A k) := by dsimp [ε]; field_simp [hρ.ne']
  linarith [hA_pos k]

/-- On a finite measure space with `1 ≤ s < ∞` and Hölder conjugate `r` (without assuming
`[IsAtomless μ]`), nonemptiness of `lpFrechetSubdiff μ r (sparsityFunctional μ 0) uBar` implies
`IsSlowlyDecreasing μ uBar`. -/
theorem isSlowlyDecreasing_of_nonempty_lpFrechetSubdiff_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ∞) [r.HolderConjugate s] {uBar : Lp ℝ s μ}
    (hne : (lpFrechetSubdiff μ r (sparsityFunctional μ 0) uBar).Nonempty) :
    IsSlowlyDecreasing μ uBar := by
  obtain ⟨η, hη⟩ := hne
  have hη_zero := ae_eq_zero_of_mem_lpFrechetSubdiff_zero hs_top hη
  by_contra hnot
  rw [isSlowlyDecreasing_iff] at hnot
  push Not at hnot
  obtain ⟨A, hA_m, hA_sub, hA_pos, hA_lim, hnot_tendsto⟩ := hnot
  rw [Metric.tendsto_atTop] at hnot_tendsto
  push Not at hnot_tendsto
  obtain ⟨β, hβ, hfreq⟩ := hnot_tendsto
  obtain ⟨φ, hφ_mono, hφ⟩ := extraction_of_frequently_atTop (Filter.frequently_atTop.2 hfreq)
  let B : ℕ → Set Ω := fun k ↦ A (φ k)
  have hmem : ∀ k, MemLp (fun x ↦ -(B k).indicator uBar x) s μ := fun k ↦
    ((Lp.memLp uBar).indicator (hA_m (φ k)).nullMeasurableSet).neg
  let h : ℕ → Lp ℝ s μ := fun k ↦ (hmem k).toLp (fun x ↦ -(B k).indicator uBar x)
  have hh_ae : ∀ k, h k =ᵐ[μ] fun x ↦ -(B k).indicator uBar x := fun k ↦ MemLp.coeFn_toLp (hmem k)
  have hh_norm : ∀ k, ‖h k‖ = setLpNorm μ s.toReal (B k) uBar := fun k ↦ by
    have hnorm_ae : ∀ᵐ x ∂μ, ‖h k x‖ = ‖(B k).indicator uBar x‖ :=
      (hh_ae k).mono fun x hx ↦ by simp [hx]
    have haesm : AEStronglyMeasurable ((B k).indicator uBar) μ :=
      (Lp.aestronglyMeasurable uBar).indicator (hA_m (φ k))
    rw [Lp.norm_def, eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (h k)) haesm hnorm_ae,
      eLpNorm_indicator_eq_eLpNorm_restrict (hA_m (φ k)).nullMeasurableSet,
      ← setLpNorm_toReal_eq_eLpNorm_restrict hs_top (B k) uBar]
  have hh_pos : ∀ k, 0 < ‖h k‖ := fun k ↦ by
    rw [hh_norm k]
    exact setLpNorm_pos_of_ae_ne_zero hs_top (hA_m (φ k))
      (ENNReal.toReal_pos_iff.1 (hA_pos (φ k))).1
      (Eventually.of_forall fun _ hx ↦ hA_sub (φ k) hx)
  have hratio_ge : ∀ k, β ≤ μ.real (B k) / ‖h k‖ := fun k ↦ by
    have h1 := hφ k
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hA_pos (φ k)).le
      (setLpNorm_nonneg _ _ _ _))] at h1
    change β ≤ μ.real (B k) / setLpNorm μ s.toReal (B k) uBar at h1
    rwa [← hh_norm k] at h1
  have hh_lim : Tendsto h atTop (𝓝 0) := by
    have hle_div : ∀ k, ‖h k‖ ≤ μ.real (B k) / β := fun k ↦
      (le_div_iff₀ hβ).2 (by rw [mul_comm]; exact (le_div_iff₀ (hh_pos k)).1 (hratio_ge k))
    have hrhs_lim : Tendsto (fun k ↦ μ.real (B k) / β) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_div] using
        (hA_lim.comp hφ_mono.tendsto_atTop).div_const β
    exact tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (fun k ↦ norm_nonneg _) hle_div hrhs_lim)
  have hpair0 : ∀ k, ∫ x, η x * h k x ∂μ = 0 := fun k ↦ by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hh_ae k, hη_zero] with x hhx hηx
    rw [hhx]
    by_cases hxB : x ∈ B k
    · rw [hηx (hA_sub (φ k) hxB), zero_mul]; rfl
    · simp [hxB]
  have hq_diff : ∀ k, sparsityFunctional μ 0 (uBar + h k) - sparsityFunctional μ 0 uBar =
      -μ.real (B k) := fun k ↦
    sparsityFunctional_zero_sub_indicator_neg (hA_m (φ k)) (hh_ae k)
      (Eventually.of_forall fun _ hxB ↦ hA_sub (φ k) hxB)
  let ε : ℝ := β / 2
  have hε : 0 < ε := half_pos hβ
  have hadd_lim : Tendsto (fun k ↦ uBar + h k) atTop (𝓝 uBar) := by
    simpa only [add_zero] using tendsto_const_nhds.add hh_lim
  obtain ⟨k, hk⟩ := (hadd_lim.eventually (mem_lpFrechetSubdiff_iff.1 hη ε hε)).exists
  rw [add_sub_cancel_left, hpair0 k] at hk
  dsimp only [ε] at hk
  have hle_mul : μ.real (B k) ≤ (β / 2) * ‖h k‖ := by linarith [hq_diff k]
  have hle_ratio : μ.real (B k) / ‖h k‖ ≤ β / 2 := (div_le_iff₀ (hh_pos k)).2 hle_mul
  linarith [hratio_ge k]

/-- On an atomless finite measure space with `1 ≤ s < ∞` and Hölder conjugate `r`, the Fréchet
subdifferential of `sparsityFunctional μ 0` at `uBar : Lp ℝ s μ` is nonempty if and only if either
`uBar = 0` or `1 < s ∧ IsSlowlyDecreasing μ uBar`. -/
theorem nonempty_lpFrechetSubdiff_sparsityFunctional_zero_iff {μ : Measure Ω} [IsFiniteMeasure μ]
    [IsAtomless μ] {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ∞) [r.HolderConjugate s]
    (uBar : Lp ℝ s μ) :
    (lpFrechetSubdiff μ r (sparsityFunctional μ 0) uBar).Nonempty ↔
      uBar = 0 ∨ (1 < s ∧ IsSlowlyDecreasing μ uBar) := by
  refine ⟨fun hne ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_lt_of_le (Fact.out : 1 ≤ s) with hs1 | hs_gt
    · obtain rfl : s = 1 := hs1.symm
      obtain rfl : r = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one r 1).2 rfl
      refine Or.inl (by_contra fun hu ↦ ?_)
      rw [lpFrechetSubdiff_sparsityFunctional_one_zero_eq_empty_of_ne_zero hu] at hne
      exact not_nonempty_empty hne
    · exact Or.inr ⟨hs_gt, isSlowlyDecreasing_of_nonempty_lpFrechetSubdiff_zero hs_top hne⟩
  · rcases h with rfl | ⟨_, hSD⟩
    · exact ⟨0, zero_mem_lpFrechetSubdiff_sparsityFunctional_zero_of_zero⟩
    · exact ⟨0, zero_mem_lpFrechetSubdiff_sparsityFunctional_zero_of_isSlowlyDecreasing hs_top hSD⟩

end Nonemptiness

section Characterizations

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Complete characterization of the Fréchet subdifferential of `sparsityFunctional μ 0` on
`Lp ℝ 1 μ` over an atomless finite measure space: it equals `{0}` at `0` and `∅` elsewhere. -/
theorem lpFrechetSubdiff_sparsityFunctional_one_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    [IsAtomless μ] (uBar : Lp ℝ 1 μ) :
    lpFrechetSubdiff μ ∞ (sparsityFunctional μ 0) uBar =
      @ite _ (uBar = 0) (Classical.propDecidable _) {0} ∅ := by
  classical
  by_cases hu : uBar = 0
  · rw [ite_eq_left hu]
    subst hu
    refine Subset.antisymm (fun η hη ↦ ?_) fun η hη ↦ ?_
    · rw [mem_singleton_iff]
      by_contra hη0
      let g := (Lp.aestronglyMeasurable η).mk η
      have hg_ae : η =ᵐ[μ] g := (Lp.aestronglyMeasurable η).ae_eq_mk
      have hg_m : Measurable g := (Lp.aestronglyMeasurable η).stronglyMeasurable_mk.measurable
      have hg_pos : 0 < μ {x | g x ≠ 0} := measure_ne_zero_pos_of_ne_zero hη0 hg_ae
      have hcov : {x | g x ≠ 0} ⊆ ⋃ n : ℕ, {x | 1 / ((n : ℝ) + 1) ≤ |g x|} := fun x hx ↦ by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) (abs_pos.2 hx)
        exact mem_iUnion.2 ⟨n, hn.le⟩
      obtain ⟨n, hn_ne⟩ := exists_nat_measure_ne_zero_of_pos_subset_iUnion hg_pos hcov
      let ρ : ℝ := 1 / ((n : ℝ) + 1)
      have hρ : 0 < ρ := by positivity
      let Ω' : Set Ω := {x | ρ ≤ |g x|}
      have hΩ'_m : MeasurableSet Ω' :=
        measurableSet_le measurable_const (continuous_abs.measurable.comp hg_m)
      obtain ⟨A, hA_m, hA_sub, hA_pos, hA_lim⟩ :=
        exists_subset_measureReal_pos_tendsto_zero hΩ'_m (pos_iff_ne_zero.2 hn_ne)
      let σ : Ω → ℝ := fun x ↦ if 0 ≤ g x then 1 else -1
      have hσ_abs : ∀ x, |σ x| = 1 := fun x ↦ abs_sign_ite (g x)
      have hσ_mul : ∀ x, g x * σ x = |g x| := fun x ↦ mul_sign_ite (g x)
      have hσ_m : Measurable σ :=
        Measurable.ite (measurableSet_le measurable_const hg_m) measurable_const measurable_const
      let hfun : ℕ → Ω → ℝ := fun k ↦ (A k).indicator fun x ↦ (2 / ρ) * σ x
      have hfun_m : ∀ k, Measurable (hfun k) :=
        fun k ↦ (measurable_const.mul hσ_m).indicator (hA_m k)
      have hmem : ∀ k, MemLp (hfun k) 1 μ := fun k ↦ by
        refine (memLp_const (2 / ρ)).mono (hfun_m k).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        by_cases hxA : x ∈ A k
        · simp [hfun, hxA, hσ_abs, Real.norm_eq_abs]
        · dsimp only [hfun]; rw [Set.indicator_of_notMem hxA, norm_zero]; exact norm_nonneg _
      let h : ℕ → Lp ℝ 1 μ := fun k ↦ (hmem k).toLp (hfun k)
      have hh_ae : ∀ k, h k =ᵐ[μ] hfun k := fun k ↦ MemLp.coeFn_toLp (hmem k)
      have hh_norm : ∀ k, ‖h k‖ = (2 / ρ) * μ.real (A k) := fun k ↦ by
        rw [L1.norm_eq_integral_norm]
        have hcongr : (fun x ↦ ‖h k x‖) =ᵐ[μ] fun x ↦ (A k).indicator (fun _ ↦ 2 / ρ) x := by
          filter_upwards [hh_ae k] with x hx
          rw [hx, Real.norm_eq_abs]
          by_cases hxA : x ∈ A k
          · simp [hfun, hxA, hσ_abs, abs_of_pos (by positivity : 0 < 2 / ρ)]
          · simp [hfun, hxA]
        rw [integral_congr_ae hcongr, integral_indicator_const (2 / ρ) (hA_m k), smul_eq_mul,
          mul_comm]
      have hh_lim : Tendsto h atTop (𝓝 0) := by
        have hrhs_lim : Tendsto (fun k ↦ (2 / ρ) * μ.real (A k)) atTop (𝓝 0) := by
          simpa only [mul_zero] using tendsto_const_nhds.mul hA_lim
        exact tendsto_zero_iff_norm_tendsto_zero.2 (hrhs_lim.congr fun k ↦ (hh_norm k).symm)
      have hq_val : ∀ k, sparsityFunctional μ 0 (h k) = μ.real (A k) := fun k ↦ by
        rw [sparsityFunctional_zero]
        have hcongr : (fun x ↦ l0Indicator (h k x)) =ᵐ[μ]
            fun x ↦ (A k).indicator (fun _ ↦ (1 : ℝ)) x := by
          filter_upwards [hh_ae k] with x hx
          rw [hx]
          by_cases hxA : x ∈ A k
          · have hσ_ne : σ x ≠ 0 := fun h0 ↦ by simpa [h0] using hσ_abs x
            have hne : hfun k x ≠ 0 := by
              dsimp [hfun]; rw [Set.indicator_of_mem hxA]; exact mul_ne_zero (by positivity) hσ_ne
            rw [Set.indicator_of_mem hxA, l0Indicator_of_ne_zero hne]
          · simp [hfun, hxA]
        rw [integral_congr_ae hcongr, integral_indicator_const (1 : ℝ) (hA_m k), smul_eq_mul,
          mul_one]
      have hg_int : Integrable (fun x ↦ |g x|) μ :=
        (((Lp.memLp η).ae_eq hg_ae).integrable le_top).norm
      have hpair_ge : ∀ k, 2 * μ.real (A k) ≤ ∫ x, η x * h k x ∂μ := fun k ↦ by
        have hcongr : (fun x ↦ η x * h k x) =ᵐ[μ]
            fun x ↦ (2 / ρ) * (A k).indicator (fun y ↦ |g y|) x := by
          filter_upwards [hh_ae k, hg_ae] with x hhx hgx
          rw [hhx, hgx]
          by_cases hxA : x ∈ A k
          · simp only [hfun, Set.indicator_of_mem hxA]
            calc g x * ((2 / ρ) * σ x) = (2 / ρ) * (g x * σ x) := by ring
              _ = (2 / ρ) * |g x| := by rw [hσ_mul]
          · simp [hfun, hxA]
        rw [integral_congr_ae hcongr, integral_const_mul, integral_indicator (hA_m k)]
        have hmono : ∫ x in A k, ρ ∂μ ≤ ∫ x in A k, |g x| ∂μ := by
          refine integral_mono_ae integrableOn_const hg_int.integrableOn ?_
          rw [EventuallyLE, ae_restrict_iff' (hA_m k)]
          exact Eventually.of_forall fun x hxA ↦ hA_sub k hxA
        rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
        calc 2 * μ.real (A k) = (2 / ρ) * (ρ * μ.real (A k)) := by field_simp [hρ.ne']
          _ ≤ (2 / ρ) * ∫ x in A k, |g x| ∂μ :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
      let ε : ℝ := ρ / 4
      have hε : 0 < ε := by positivity
      have hadd_lim : Tendsto (fun k ↦ (0 : Lp ℝ 1 μ) + h k) atTop (𝓝 0) := by
        simpa only [zero_add] using hh_lim
      obtain ⟨k, hk⟩ := (hadd_lim.eventually (mem_lpFrechetSubdiff_iff.1 hη ε hε)).exists
      rw [sparsityFunctional_apply_zero μ le_rfl, zero_add, zero_add, sub_zero] at hk
      have hε_mul : ε * ‖h k‖ = (1 / 2 : ℝ) * μ.real (A k) := by
        rw [hh_norm k]; dsimp [ε]; field_simp [hρ.ne']; ring
      have h1 := hpair_ge k
      rw [hq_val k, hε_mul] at hk
      linarith [hA_pos k]
    · rw [mem_singleton_iff.1 hη]; exact zero_mem_lpFrechetSubdiff_sparsityFunctional_zero_of_zero
  · rw [ite_eq_right hu]; exact lpFrechetSubdiff_sparsityFunctional_one_zero_eq_empty_of_ne_zero hu

/-- Complete characterization of the Fréchet subdifferential of `sparsityFunctional μ 0` on
`Lp ℝ s μ` (`1 < s < ∞`, Hölder conjugate `r`) over an arbitrary finite measure space (without
`[IsAtomless μ]`). -/
theorem lpFrechetSubdiff_sparsityFunctional_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs1 : 1 < s) (hs_top : s ≠ ∞) [r.HolderConjugate s]
    (uBar : Lp ℝ s μ) :
    lpFrechetSubdiff μ r (sparsityFunctional μ 0) uBar =
      @ite _ (IsSlowlyDecreasing μ uBar) (Classical.propDecidable _)
        {η : Lp ℝ r μ | ∀ᵐ x ∂μ, uBar x ≠ 0 → η x = 0} ∅ := by
  by_cases hSD : IsSlowlyDecreasing μ uBar
  · rw [ite_eq_left hSD]
    refine Subset.antisymm (lpFrechetSubdiff_sparsityFunctional_zero_subset hs_top uBar)
      fun η hη_zero ↦ ?_
    by_contra hnot
    obtain ⟨ε, hε, h, hh_ne, hh_lim, hlt⟩ := exists_seq_lt_of_not_mem_lpFrechetSubdiff hnot
    let u := (Lp.aestronglyMeasurable uBar).mk uBar
    let g := (Lp.aestronglyMeasurable η).mk η
    let hf : ℕ → Ω → ℝ := fun k ↦ (Lp.aestronglyMeasurable (h k)).mk (h k)
    have hu_ae : uBar =ᵐ[μ] u := (Lp.aestronglyMeasurable uBar).ae_eq_mk
    have hg_ae : η =ᵐ[μ] g := (Lp.aestronglyMeasurable η).ae_eq_mk
    have hhf_ae : ∀ k, h k =ᵐ[μ] hf k := fun k ↦ (Lp.aestronglyMeasurable (h k)).ae_eq_mk
    have hu_m : Measurable u := (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
    have hg_m : Measurable g := (Lp.aestronglyMeasurable η).stronglyMeasurable_mk.measurable
    have hhf_m : ∀ k, Measurable (hf k) :=
      fun k ↦ (Lp.aestronglyMeasurable (h k)).stronglyMeasurable_mk.measurable
    let B : ℕ → Set Ω := fun k ↦ {x | u x = 0 ∧ hf k x ≠ 0}
    let Ωk : ℕ → Set Ω := fun k ↦ {x | u x ≠ 0 ∧ u x + hf k x = 0}
    have hB_m : ∀ k, MeasurableSet (B k) := fun k ↦
      (hu_m (measurableSet_singleton 0)).inter (hhf_m k (measurableSet_singleton 0).compl)
    have hΩk_m : ∀ k, MeasurableSet (Ωk k) := fun k ↦
      (hu_m (measurableSet_singleton 0).compl).inter
        ((hu_m.add (hhf_m k)) (measurableSet_singleton 0))
    have hdecomp : ∀ k,
        sparsityFunctional μ 0 (uBar + h k) - sparsityFunctional μ 0 uBar - ∫ x, η x * h k x ∂μ =
          μ.real (B k) - ∫ x in B k, g x * hf k x ∂μ - μ.real (Ωk k) := fun k ↦ by
      have hint_sub1 : Integrable (fun x ↦ l0Indicator ((uBar + h k) x) - l0Indicator (uBar x)) μ :=
        (integrable_l0Indicator_lp _).sub (integrable_l0Indicator_lp _)
      have hint_prod : Integrable (fun x ↦ η x * h k x) μ :=
        (Lp.memLp η).integrable_mul (Lp.memLp (h k))
      have hint_B1 : Integrable (fun x ↦ (B k).indicator (fun _ ↦ (1 : ℝ)) x) μ :=
        (integrable_const (1 : ℝ)).indicator (hB_m k)
      have hint_Bg : Integrable (fun x ↦ (B k).indicator (fun y ↦ g y * hf k y) x) μ :=
        (((Lp.memLp η).ae_eq hg_ae).integrable_mul
          ((Lp.memLp (h k)).ae_eq (hhf_ae k))).indicator (hB_m k)
      have hint_Ω1 : Integrable (fun x ↦ (Ωk k).indicator (fun _ ↦ (1 : ℝ)) x) μ :=
        (integrable_const (1 : ℝ)).indicator (hΩk_m k)
      have hcongr :
          (fun x ↦ l0Indicator ((uBar + h k) x) - l0Indicator (uBar x) - η x * h k x) =ᵐ[μ]
            fun x ↦ (B k).indicator (fun _ ↦ (1 : ℝ)) x -
              (B k).indicator (fun y ↦ g y * hf k y) x -
              (Ωk k).indicator (fun _ ↦ (1 : ℝ)) x := by
        filter_upwards [Lp.coeFn_add uBar (h k), hu_ae, hg_ae, hhf_ae k, hη_zero]
          with x hadd hux hgx hhx hηx
        rw [hadd, Pi.add_apply, hux, hgx, hhx]
        by_cases hxu : u x = 0
        · have hnotΩ : x ∉ Ωk k := fun hmem ↦ hmem.1 hxu
          by_cases hxh : hf k x = 0
          · have hnotB : x ∉ B k := fun hmem ↦ hmem.2 hxh
            simp [hxu, hxh, hnotΩ, hnotB, l0Indicator_zero]
          · have hmemB : x ∈ B k := ⟨hxu, hxh⟩
            simp [hxu, hnotΩ, hmemB, l0Indicator_zero, l0Indicator_of_ne_zero hxh]
        · have hnotB : x ∉ B k := fun hmem ↦ hxu hmem.1
          have hg0 : g x = 0 := by rw [← hgx]; exact hηx (hux.symm ▸ hxu)
          by_cases hsum : u x + hf k x = 0
          · have hmemΩ : x ∈ Ωk k := ⟨hxu, hsum⟩
            simp [hnotB, hg0, hsum, hmemΩ, l0Indicator_zero, l0Indicator_of_ne_zero hxu]
          · have hnotΩ : x ∉ Ωk k := fun hmem ↦ hsum hmem.2
            simp [hnotB, hg0, hnotΩ, l0Indicator_of_ne_zero hsum, l0Indicator_of_ne_zero hxu]
      rw [sparsityFunctional_zero, sparsityFunctional_zero,
        ← integral_sub (integrable_l0Indicator_lp _) (integrable_l0Indicator_lp _),
        ← integral_sub hint_sub1 hint_prod, integral_congr_ae hcongr]
      have h1 := integral_sub (hint_B1.sub hint_Bg) hint_Ω1
      have h2 := integral_sub hint_B1 hint_Bg
      simp only [Pi.sub_apply, integral_indicator_const (1 : ℝ) (hB_m k),
        integral_indicator_const (1 : ℝ) (hΩk_m k), smul_eq_mul, mul_one,
        integral_indicator (hB_m k)] at h1 h2
      linarith
    have hev_D2 : ∀ᶠ k in atTop, μ.real (Ωk k) ≤ (ε / 2) * ‖h k‖ :=
      eventually_measureReal_add_eq_zero_le_mul_norm hs_top hSD hu_m hu_ae hh_ne hh_lim
        hhf_m hhf_ae (half_pos hε)
    have hev_D1 : ∀ᶠ k in atTop,
        -(ε / 2) * ‖h k‖ ≤ μ.real (B k) - ∫ x in B k, g x * hf k x ∂μ :=
      eventually_measureReal_sub_setIntegral_ge hs1 hg_m hg_ae hh_lim hhf_ae hε
    obtain ⟨k, hk1, hk2⟩ := (hev_D1.and hev_D2).exists
    rw [neg_mul] at hk1
    have hlt_k := hlt k
    rw [hdecomp k] at hlt_k
    have hhalf : ε * ‖h k‖ = (ε / 2) * ‖h k‖ + (ε / 2) * ‖h k‖ := by ring
    linarith
  · rw [ite_eq_right hSD]
    exact eq_empty_of_forall_notMem fun η hη ↦
      hSD (isSlowlyDecreasing_of_nonempty_lpFrechetSubdiff_zero hs_top ⟨η, hη⟩)

end Characterizations

section Minimization

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Necessary optimality condition for minimizing `f + sparsityFunctional μ 0` on `Lp ℝ 1 μ`
over an atomless finite measure space: any local minimizer equals `0` and `f' = 0`. -/
theorem eq_zero_and_fderiv_eq_zero_of_isLocalMin_add_sparsityFunctional_one_zero {μ : Measure Ω}
    [IsFiniteMeasure μ] [IsAtomless μ] {f : Lp ℝ 1 μ → ℝ} {f' : StrongDual ℝ (Lp ℝ 1 μ)}
    {uBar : Lp ℝ 1 μ} (hmin : IsLocalMin (fun u ↦ f u + sparsityFunctional μ 0 u) uBar)
    (hf : HasFDerivAt f f' uBar) : uBar = 0 ∧ f' = 0 := by
  have hmem := neg_symm_fderiv_mem_lpFrechetSubdiff_of_isLocalMin (r := ∞) (s := 1)
    ENNReal.one_ne_top hmin hf
  rw [lpFrechetSubdiff_sparsityFunctional_one_zero uBar] at hmem
  by_cases hu : uBar = 0
  · refine ⟨hu, ?_⟩
    rw [ite_eq_left hu, mem_singleton_iff, neg_eq_zero] at hmem
    have h1 := congrArg (lpDualEquiv μ ∞ 1 ENNReal.one_ne_top) hmem
    simpa only [LinearIsometryEquiv.apply_symm_apply, map_zero] using h1
  · rw [ite_eq_right hu] at hmem; exact False.elim hmem

/-- Necessary optimality condition for minimizing `f + sparsityFunctional μ 0` on `Lp ℝ s μ`
(`1 < s < ∞`, Hölder conjugate `r`) over a finite measure space: the $L^r(\mu)$ representative of
`f'` vanishes a.e. on `{uBar ≠ 0}` and `uBar` is order-`s` slowly decreasing. -/
theorem ae_eq_zero_and_isSlowlyDecreasing_of_isLocalMin_add_sparsityFunctional_zero {μ : Measure Ω}
    [IsFiniteMeasure μ] {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs1 : 1 < s) (hs_top : s ≠ ∞)
    [Fact (1 ≤ r)] [r.HolderConjugate s] {f : Lp ℝ s μ → ℝ} {f' : StrongDual ℝ (Lp ℝ s μ)}
    {uBar : Lp ℝ s μ} (hmin : IsLocalMin (fun u ↦ f u + sparsityFunctional μ 0 u) uBar)
    (hf : HasFDerivAt f f' uBar) :
    (∀ᵐ x ∂μ, uBar x ≠ 0 → (lpDualEquiv μ r s hs_top).symm f' x = 0) ∧
      IsSlowlyDecreasing μ uBar := by
  have hmem := neg_symm_fderiv_mem_lpFrechetSubdiff_of_isLocalMin (r := r) hs_top hmin hf
  rw [lpFrechetSubdiff_sparsityFunctional_zero hs1 hs_top uBar] at hmem
  by_cases hSD : IsSlowlyDecreasing μ uBar
  · rw [ite_eq_left hSD] at hmem
    refine ⟨?_, hSD⟩
    filter_upwards [hmem, Lp.coeFn_neg ((lpDualEquiv μ r s hs_top).symm f')] with x hx hneg hne
    have h1 := hx hne; rw [hneg, Pi.neg_apply, neg_eq_zero] at h1; exact h1
  · rw [ite_eq_right hSD] at hmem; exact False.elim hmem

end Minimization

end Papers.arxiv_2107_09340
