module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Imomov, A. Meyliyev, "On application of
   slowly varying functions with remainder in the theory of Markov branching processes with mean
   one and infinite variance", arXiv:2108.12180, https://arxiv.org/abs/2108.12180, DOI:
   https://doi.org/10.37863/umzh.v73i8.684. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12180.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Remainder Converse and Lemmas 2–3 for Critical Markov Branching Processes

This module formalizes the converse remainder bound `(1.11)`, Lemma 2
(`\label{MyLem:2}`, `(2.1)`, `(2.2)`, `(2.6)`, `(3.1)`), and Lemma 3 (`\label{MyLem:3}`, `(2.7)`,
`(2.9)`) of Imomov and Meyliyev (`arXiv:2108.12180`).

## Main declarations

- `Papers.arxiv_2108_12180.HasRemainderRepresentation.svLogSlope_isBigO_svRemainder`: converse
  remainder bound `(1.11)`, $\varepsilon(x) = \mathcal{O}(\varrho(x))$ as $x \to \infty$.
- `Papers.arxiv_2108_12180.HasRemainderRepresentation.one_div_lambdaFn_sub`,
  `Papers.arxiv_2108_12180.HasRemainderRepresentation.one_div_lambdaFn_mbpSurvivalProb`,
  `Papers.arxiv_2108_12180.HasRemainderRepresentation.tendsto_secondOrderDrift_div`,
  `Papers.arxiv_2108_12180.HasRemainderRepresentation.tendsto_secondOrderSurvivalDrift_div`,
  `Papers.arxiv_2108_12180.HasRemainderRepresentation.secondOrderDrift_asymptotic_of_delta_eq`,
  `Papers.arxiv_2108_12180.HasRemainderRepresentation.one_div_lambdaFn_asymptotic_of_delta_eq`:
  Lemma 2 (`\label{MyLem:2}`, `(2.1)`, `(2.2)`, `(2.6)`, `(3.1)`).
- `Papers.arxiv_2108_12180.HasRemainderRepresentation.deriv_L_isBigO_of_delta_eq`,
  `Papers.arxiv_2108_12180.HasRemainderRepresentation.L_one_div_sub_mul_asymptotic`: Lemma 3
  (`\label{MyLem:3}`, `(2.7)`, `(2.9)`).

## Source correspondence

- `main.tex`: `(1.11)`, Lemma 2
  (`\label{MyLem:2}`, `(2.1)`, `(2.2)`, `(2.6)`), `(3.1)`, and Lemma 3 (`\label{MyLem:3}`,
  `(2.7)`, `(2.9)`).

## Formalization notes

None in this module; see `Papers/arxiv_2108_12180/README.md` (`## Formalization Notes`) for
Theorems 1, 2, and 4.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2108_12180

/-! ### Shared interval-integrability and survival-PGF helpers -/

private lemma HasRemainderRepresentation.intervalIntegrable_const_mul_svLogSlope_div
    {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ} (h : HasRemainderRepresentation a ν L δ)
    (c : ℝ) {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    IntervalIntegrable (fun t : ℝ ↦ c * svLogSlope δ t / t) volume x y := by
  have hcont : ContinuousOn (fun t : ℝ ↦ c * svLogSlope δ t / t) (Ici (1 : ℝ)) :=
    (continuousOn_const.mul h.continuousOn_svLogSlope).div continuousOn_id fun t ht ↦
      (zero_lt_one.trans_le (mem_Ici.mp ht)).ne'
  exact (hcont.mono fun t ht ↦ (le_min hx hy).trans (mem_Icc.mp ht).1).intervalIntegrable

private lemma intervalIntegrable_const_div_id (c : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (fun t : ℝ ↦ c / t) volume x y := by
  have hcont : ContinuousOn (fun t : ℝ ↦ c / t) (Ici (min x y)) :=
    continuousOn_const.div continuousOn_id fun t ht ↦
      ((lt_min hx hy).trans_le (mem_Ici.mp ht)).ne'
  exact (hcont.mono fun t ht ↦ (mem_Icc.mp ht).1).intervalIntegrable

private lemma mbpSurvivalPGF_mem_Ioc {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) {u : ℝ} (hu : 0 ≤ u) :
    mbpSurvivalPGF P u s ∈ Ioc (0 : ℝ) 1 :=
  ⟨hP.mbpSurvivalPGF_pos hu hs,
    (hP.mbpSurvivalPGF_le_one_sub hcrit hu ⟨hs.1, hs.2.le⟩).trans (by linarith [hs.1])⟩

private lemma continuousOn_mbpSurvivalPGF {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ContinuousOn (fun u : ℝ ↦ mbpSurvivalPGF P u s) (Ici (0 : ℝ)) := fun u hu ↦
  (hP.hasDerivWithinAt_mbpSurvivalPGF_Ici hu
    (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)).continuousWithinAt

/-! ### 1. Converse Remainder Estimate `(1.11)` -/

section RemainderConverse

private lemma half_abs_le_abs_exp_sub_one {y : ℝ} (hy : |y| ≤ 1 / 2) :
    (1 / 2 : ℝ) * |y| ≤ |Real.exp y - 1| := by
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hy0))]
    linarith [Real.add_one_le_exp y]
  · rw [abs_of_neg hy0] at hy ⊢
    have hexp_lt : Real.exp y < 1 := Real.exp_lt_one_iff.mpr hy0
    rw [abs_of_neg (sub_neg.mpr hexp_lt), neg_sub]
    have h1 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
    have hpos : 0 < 1 - y := by linarith
    have hinv : Real.exp y ≤ (1 - y)⁻¹ := by
      rw [show Real.exp y = (Real.exp (-y))⁻¹ by rw [Real.exp_neg, inv_inv]]
      exact inv_anti₀ hpos h1
    have hsub : -y / (1 - y) ≤ 1 - Real.exp y := by
      have : 1 - (1 - y)⁻¹ = -y / (1 - y) := by field_simp [hpos.ne']; ring
      linarith
    have hden : 1 - y ≤ 3 / 2 := by linarith
    have hlow : (1 / 2 : ℝ) * (-y) ≤ -y / (1 - y) := by
      rw [le_div_iff₀ hpos]
      nlinarith
    linarith

private lemma HasRemainderRepresentation.svLogSlope_integral_lower {a : ℕ → ℝ} {ν : ℝ}
    {L δ : ℝ → ℝ} (h : HasRemainderRepresentation a ν L δ) {c εx u v : ℝ}
    (hc : 0 < c) (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (huv : u ≤ v)
    (hdom : ∀ t ∈ Icc u v, c * εx ^ 2 ≤ εx * svLogSlope δ t) :
    c * Real.log (v / u) * εx ^ 2 ≤ |εx * ∫ t in u..v, svLogSlope δ t / t| := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  have hv0 : 0 < v := zero_lt_one.trans_le hv1
  have h_int_eq : εx * ∫ t in u..v, svLogSlope δ t / t =
      ∫ t in u..v, εx * svLogSlope δ t / t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [h_int_eq]
  have hmono := intervalIntegral.integral_mono_on huv
    (intervalIntegrable_const_div_id (c * εx ^ 2) hu0 hv0)
    (h.intervalIntegrable_const_mul_svLogSlope_div εx hu1 hv1) fun t ht ↦
      div_le_div_of_nonneg_right (hdom t ht) (hu0.trans_le ht.1).le
  have h_eval : ∫ t in u..v, c * εx ^ 2 / t = c * Real.log (v / u) * εx ^ 2 := by
    have h1 : (fun t : ℝ ↦ c * εx ^ 2 / t) = fun t : ℝ ↦ (c * εx ^ 2) * t⁻¹ := by
      ext t; ring
    rw [h1, intervalIntegral.integral_const_mul, integral_inv_of_pos hu0 hv0,
      Real.log_div hv0.ne' hu0.ne']
    ring
  have hnonneg : 0 ≤ ∫ t in u..v, εx * svLogSlope δ t / t := by
    have : 0 ≤ c * Real.log (v / u) * εx ^ 2 :=
      mul_nonneg (mul_nonneg hc.le (Real.log_nonneg ((one_le_div hu0).mpr huv))) (sq_nonneg _)
    linarith
  rw [h_eval] at hmono
  rw [abs_of_nonneg hnonneg]
  exact hmono

/-- Converse remainder estimate `(1.11)`: when
$\varepsilon(t) = -\delta(1/t)$ has uniform lower comparability
$c\,\varepsilon(x)^2 \le \varepsilon(x)\varepsilon(t)$ on
$[\min(x, \lambda x), \max(x, \lambda x)]$ for large $x$, we have
$\varepsilon(x) = \mathcal{O}(\varrho(x))$ as $x \to \infty$. -/
theorem HasRemainderRepresentation.svLogSlope_isBigO_svRemainder {a : ℕ → ℝ} {ν : ℝ}
    {L δ : ℝ → ℝ} (h : HasRemainderRepresentation a ν L δ) {lam c : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≠ 1) (hc : 0 < c)
    (hdom : ∀ᶠ x : ℝ in atTop, ∀ t ∈ uIcc x (lam * x),
      c * (svLogSlope δ x) ^ 2 ≤ svLogSlope δ x * svLogSlope δ t) :
    svLogSlope δ =O[atTop] svRemainder L lam := by
  have hlog_ne : Real.log lam ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hlam0 hlam1
  have hlog_pos : 0 < |Real.log lam| := abs_pos.mpr hlog_ne
  let C : ℝ := 2 / (c * |Real.log lam|)
  have hC0 : 0 ≤ C := by positivity
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  have hint_small : ∀ᶠ x : ℝ in atTop, |∫ t in x..(lam * x), svLogSlope δ t / t| ≤ 1 / 2 := by
    have hzero : Tendsto (fun x : ℝ ↦ ∫ t in x..(lam * x), svLogSlope δ t / t) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      let m : ℝ := min 1 lam
      have hm : 0 < m := lt_min zero_lt_one hlam0
      let M : ℝ := |lam - 1| + 1
      have hM : 0 < M := by positivity
      obtain ⟨U, hU⟩ := Metric.tendsto_atTop.mp h.tendsto_svLogSlope_atTop
        (η * m / M) (by positivity)
      refine ⟨max 1 (max (1 / lam) (U / m)), fun x hx ↦ ?_⟩
      have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
      have hx0 : 0 < x := zero_lt_one.trans_le hx1
      have hU_le : U ≤ m * x := by
        rw [mul_comm]
        exact (div_le_iff₀ hm).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hx)
      have hbound : ∀ t ∈ uIoc x (lam * x), ‖svLogSlope δ t / t‖ ≤ (η * m / M) / (m * x) := by
        intro t ht
        have ht_mem : t ∈ uIcc x (lam * x) := uIoc_subset_uIcc ht
        have ht_ge : m * x ≤ t := by
          rcases le_or_gt 1 lam with h1 | h1
          · rw [uIcc_of_le (le_mul_of_one_le_left hx0.le h1)] at ht_mem
            have : m ≤ 1 := min_le_left _ _
            nlinarith [ht_mem.1]
          · rw [uIcc_of_ge (mul_le_of_le_one_left hx0.le h1.le)] at ht_mem
            have : m ≤ lam := min_le_right _ _
            nlinarith [ht_mem.1]
        have ht0 : 0 < t := (mul_pos hm hx0).trans_le ht_ge
        rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0]
        have hεt : |svLogSlope δ t| ≤ η * m / M := by
          have hd := hU t (hU_le.trans ht_ge)
          rw [Real.dist_eq, sub_zero] at hd
          exact hd.le
        exact div_le_div₀ (by positivity) hεt (mul_pos hm hx0) ht_ge
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      rw [Real.norm_eq_abs, show lam * x - x = (lam - 1) * x by ring,
        abs_mul, abs_of_pos hx0] at hnorm
      have hcalc : (η * m / M) / (m * x) * (|lam - 1| * x) = η * (|lam - 1| / M) := by
        field_simp [hm.ne', hx0.ne', hM.ne']
      rw [hcalc] at hnorm
      have hlt : η * (|lam - 1| / M) < η := by
        have hdiv1 : |lam - 1| / M < 1 := (div_lt_one hM).mpr (by dsimp only [M]; linarith)
        nlinarith
      rw [Real.dist_eq, sub_zero]
      exact hnorm.trans_lt hlt
    exact hzero.eventually (by
      have : Metric.closedBall (0 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
        Metric.closedBall_mem_nhds 0 (by norm_num)
      filter_upwards [this] with y hy
      rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hy)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (1 / lam),
    hint_small, hdom] with x hx1 hxlam hsmall hxdom
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hlamx1 : 1 ≤ lam * x := by
    have := (div_le_iff₀' hlam0).mp hxlam
    linarith
  have h_lower : c * |Real.log lam| * |svLogSlope δ x| ≤
      |∫ t in x..(lam * x), svLogSlope δ t / t| := by
    by_cases hε0 : svLogSlope δ x = 0
    · simp [hε0]
    · have habs_pos : 0 < |svLogSlope δ x| := abs_pos.mpr hε0
      suffices hsq : c * |Real.log lam| * (svLogSlope δ x) ^ 2 ≤
          |svLogSlope δ x| * |∫ t in x..(lam * x), svLogSlope δ t / t| by
        have hsq' : (c * |Real.log lam| * |svLogSlope δ x|) * |svLogSlope δ x| ≤
            (|∫ t in x..(lam * x), svLogSlope δ t / t|) * |svLogSlope δ x| := by
          rw [← sq_abs, sq] at hsq
          linarith [mul_comm |svLogSlope δ x| |∫ t in x..(lam * x), svLogSlope δ t / t|]
        exact le_of_mul_le_mul_right hsq' habs_pos
      rcases lt_or_gt_of_ne hlam1 with hlt1 | hgt1
      · have hle_x : lam * x ≤ x := mul_le_of_le_one_left hx0.le hlt1.le
        have hlog_neg : Real.log lam < 0 := Real.log_neg hlam0 hlt1
        have hdiv : x / (lam * x) = lam⁻¹ := by field_simp [hx0.ne', hlam0.ne']
        have hlog_eq : Real.log (x / (lam * x)) = |Real.log lam| := by
          rw [hdiv, Real.log_inv, abs_of_neg hlog_neg]
        rw [← hlog_eq, intervalIntegral.integral_symm, abs_neg, ← abs_mul]
        exact h.svLogSlope_integral_lower hc hlamx1 hx1 hle_x fun t ht ↦
          hxdom t (uIcc_of_ge hle_x ▸ ht)
      · have hge_x : x ≤ lam * x := le_mul_of_one_le_left hx0.le hgt1.le
        have hdiv : lam * x / x = lam := by field_simp [hx0.ne']
        have hlog_eq : Real.log (lam * x / x) = |Real.log lam| := by
          rw [hdiv, abs_of_pos (Real.log_pos hgt1)]
        rw [← hlog_eq, ← abs_mul]
        exact h.svLogSlope_integral_lower hc hx1 hlamx1 hge_x fun t ht ↦
          hxdom t (uIcc_of_le hge_x ▸ ht)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, h.svRemainder_eq_exp_integral hx1 hlamx1]
  have hexp := half_abs_le_abs_exp_sub_one hsmall
  have hcl : 0 < c * |Real.log lam| := mul_pos hc hlog_pos
  dsimp only [C]
  rw [div_mul_eq_mul_div, le_div_iff₀ hcl]
  linarith [mul_comm (c * |Real.log lam|) |svLogSlope δ x|]

end RemainderConverse

/-! ### 2. Lemma 2: Exact Differential Identity `(2.1)` and Drift Asymptotics `(2.2)`, `(2.6)` -/

section LemmaTwo

private lemma continuousOn_const_div_linear {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν) (k : ℝ) :
    ContinuousOn (fun u : ℝ ↦ k * (c / (c * ν * u + 1))) (Ici (0 : ℝ)) :=
  continuousOn_const.mul (continuousOn_const.div
    ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
    fun u hu ↦ by have := mem_Ici.mp hu; positivity)

/-- Lemma 2, first part `(2.1)`: under the Basic assumptions,
$\frac{1}{\Lambda(R(t; s))} - \frac{1}{\Lambda(1 - s)} = \nu t + \mho(t; s)$
for all $t \ge 0$ and $s \in [0, 1)$. -/
theorem HasRemainderRepresentation.one_div_lambdaFn_sub {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    {ν : ℝ} {L δ : ℝ → ℝ} (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) (h : HasRemainderRepresentation a ν L δ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : s ∈ Ico (0 : ℝ) 1) :
    1 / lambdaFn ν L (mbpSurvivalPGF P t s) - 1 / lambdaFn ν L (1 - s) =
      ν * t + secondOrderDrift P δ t s := by
  let g : ℝ → ℝ := fun u ↦ 1 / lambdaFn ν L (mbpSurvivalPGF P u s)
  have hR_mem : ∀ u ≥ 0, mbpSurvivalPGF P u s ∈ Ioc (0 : ℝ) 1 := fun u hu ↦
    mbpSurvivalPGF_mem_Ioc hP hcrit hs hu
  have hR_cont : ContinuousOn (fun u : ℝ ↦ mbpSurvivalPGF P u s) (Icc 0 t) :=
    (continuousOn_mbpSurvivalPGF hP hs).mono Icc_subset_Ici_self
  have hg_cont : ContinuousOn g (Icc 0 t) := by
    refine continuousOn_const.div (h.continuousOn_lambdaFn.comp hR_cont fun u hu ↦
      hR_mem u hu.1) fun u hu ↦ ?_
    exact h.lambdaFn_ne_zero (hR_mem u hu.1).1 (hR_mem u hu.1).2
  have hg_deriv : ∀ u ∈ Ioo 0 t, HasDerivAt g (ν + δ (mbpSurvivalPGF P u s)) u := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hRu0 : 0 < mbpSurvivalPGF P u s := (hR_mem u hu0.le).1
    have hRu1 : mbpSurvivalPGF P u s ≤ 1 := (hR_mem u hu0.le).2
    have hLu_pos : 0 < lambdaFn ν L (mbpSurvivalPGF P u s) := h.lambdaFn_pos hRu0 hRu1
    have hR_u : HasDerivAt (fun v : ℝ ↦ mbpSurvivalPGF P v s)
        (-infinitesimalPGF a (1 - mbpSurvivalPGF P u s)) u :=
      (hP.hasDerivWithinAt_mbpSurvivalPGF_Ici hu0.le
        (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)).hasDerivAt (Ici_mem_nhds hu0)
    have hL_u := (h.hasDerivAt_lambdaFn (mbpSurvivalPGF P u s) ⟨hRu0, hRu1⟩).comp u hR_u
    have hinv_u : HasDerivAt g
        (-((lambdaFn ν L (mbpSurvivalPGF P u s) * (ν + δ (mbpSurvivalPGF P u s)) /
          mbpSurvivalPGF P u s) * (-infinitesimalPGF a (1 - mbpSurvivalPGF P u s))) /
          (lambdaFn ν L (mbpSurvivalPGF P u s)) ^ 2) u :=
      (hL_u.inv hLu_pos.ne').congr_of_eventuallyEq (Eventually.of_forall fun v ↦ by simp [g])
    refine hinv_u.congr_deriv ?_
    rw [h.infinitesimalPGF_one_sub hRu0 hRu1]
    field_simp [hRu0.ne', hLu_pos.ne']
  have hint_cont : ContinuousOn (fun u : ℝ ↦ ν + δ (mbpSurvivalPGF P u s)) (Icc 0 t) :=
    continuousOn_const.add (h.continuousOn_delta.comp hR_cont fun u hu ↦ hR_mem u hu.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont hg_deriv
    (uIcc_of_le ht ▸ hint_cont).intervalIntegrable
  dsimp only [g] at hftc
  rw [hP.mbpSurvivalPGF_zero_time s] at hftc
  rw [← hftc, secondOrderDrift_def, intervalIntegral.integral_add
    (intervalIntegrable_const (c := ν))
    ((uIcc_of_le ht ▸ (h.continuousOn_delta.comp hR_cont fun u hu ↦
      hR_mem u hu.1)).intervalIntegrable),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]

/-- Equation `(3.1)`: $1 / \Lambda(q(t)) = \nu t + 1 / a_0 + \mho(t)$ for all $t \ge 0$. -/
theorem HasRemainderRepresentation.one_div_lambdaFn_mbpSurvivalProb {P : ℝ → ℕ → Measure ℕ}
    {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ} (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) (h : HasRemainderRepresentation a ν L δ)
    {t : ℝ} (ht : 0 ≤ t) :
    1 / lambdaFn ν L (mbpSurvivalProb P t) =
      ν * t + 1 / a 0 + secondOrderSurvivalDrift P δ t := by
  have h1 := h.one_div_lambdaFn_sub hP hcrit ht ⟨le_rfl, zero_lt_one⟩
  rw [← mbpSurvivalProb_def, sub_zero, h.lambdaFn_one, ← secondOrderSurvivalDrift_def] at h1
  linarith

private lemma tendsto_integral_div_of_tendsto_zero {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici (0 : ℝ))) (hf_lim : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ (∫ u in (0 : ℝ)..t, f u) / t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hf_lim (ε / 2) (half_pos hε)
  let T : ℝ := max 0 T₀
  have hT_nonneg : 0 ≤ T := le_max_left 0 T₀
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
    (hf_cont.norm.mono (Icc_subset_Ici_self))).bddAbove
  let M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  refine ⟨max (T + 1) (2 * (M' * T + 1) / ε), fun t ht ↦ ?_⟩
  have ht_T1 : T + 1 ≤ t := (le_max_left _ _).trans ht
  have ht_T : T ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hi1 : IntervalIntegrable f volume 0 T :=
    (hf_cont.mono (uIcc_of_le hT_nonneg ▸ Icc_subset_Ici_self)).intervalIntegrable
  have hi2 : IntervalIntegrable f volume T t :=
    (hf_cont.mono (uIcc_of_le ht_T ▸ fun u hu ↦ hT_nonneg.trans hu.1)).intervalIntegrable
  have hsplit : ∫ u in (0 : ℝ)..t, f u = (∫ u in (0 : ℝ)..T, f u) + ∫ u in T..t, f u :=
    (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hnorm1 : ‖∫ u in (0 : ℝ)..T, f u‖ ≤ M' * |T - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (C := M')
      (a := 0) (b := T) (f := f) fun u hu ↦ ?_
    rw [uIoc_of_le hT_nonneg] at hu
    exact (hM (mem_image_of_mem _ ⟨hu.1.le, hu.2⟩)).trans (le_max_left M 0)
  rw [sub_zero, abs_of_nonneg hT_nonneg] at hnorm1
  have hnorm2 : ‖∫ u in T..t, f u‖ ≤ (ε / 2) * (t - T) := by
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
      (a := T) (b := t) (f := f) fun u hu ↦ by
        rw [uIoc_of_le ht_T] at hu
        have hd := hT₀ u ((le_max_right 0 T₀).trans hu.1.le)
        rw [Real.dist_eq, sub_zero] at hd
        exact hd.le
    rwa [abs_of_nonneg (sub_nonneg.mpr ht_T)] at h2
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht0, div_lt_iff₀ ht0, ← Real.norm_eq_abs, hsplit]
  have habs : ‖(∫ u in (0 : ℝ)..T, f u) + ∫ u in T..t, f u‖ ≤ M' * T + (ε / 2) * t := by
    have htri := norm_add_le (∫ u in (0 : ℝ)..T, f u) (∫ u in T..t, f u)
    nlinarith
  have hMT : M' * T < (ε / 2) * t := by
    have hle : 2 * (M' * T + 1) / ε ≤ t := (le_max_right _ _).trans ht
    have hmul : 2 * (M' * T + 1) ≤ ε * t := by have := (div_le_iff₀ hε).mp hle; linarith
    linarith
  linarith

/-- Sublinear growth $\mho(t; s) = o(t)$ as $t \to \infty$. -/
theorem HasRemainderRepresentation.tendsto_secondOrderDrift_div {P : ℝ → ℕ → Measure ℕ}
    {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ} (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) (h : HasRemainderRepresentation a ν L δ)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun t : ℝ ↦ secondOrderDrift P δ t s / t) atTop (𝓝 0) := by
  have hf_cont : ContinuousOn (fun u : ℝ ↦ δ (mbpSurvivalPGF P u s)) (Ici (0 : ℝ)) :=
    h.continuousOn_delta.comp (continuousOn_mbpSurvivalPGF hP hs) fun u hu ↦
      mbpSurvivalPGF_mem_Ioc hP hcrit hs hu
  have hR_lim : Tendsto (fun u : ℝ ↦ mbpSurvivalPGF P u s) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hP.tendsto_mbpSurvivalPGF_atTop hcrit hs, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    exact (mbpSurvivalPGF_mem_Ioc hP hcrit hs hu).1
  exact tendsto_integral_div_of_tendsto_zero hf_cont (h.tendsto_delta_nhdsGT_zero.comp hR_lim)

/-- Sublinear growth $\mho(t) = o(t)$ as $t \to \infty$. -/
theorem HasRemainderRepresentation.tendsto_secondOrderSurvivalDrift_div {P : ℝ → ℕ → Measure ℕ}
    {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ} (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) (h : HasRemainderRepresentation a ν L δ) :
    Tendsto (fun t : ℝ ↦ secondOrderSurvivalDrift P δ t / t) atTop (𝓝 0) :=
  h.tendsto_secondOrderDrift_div hP hcrit ⟨le_rfl, zero_lt_one⟩

/-- Equation `(2.6)`: when $\delta = \Lambda$,
$\mho(t; s) = \frac{1}{\nu}\ln(\Lambda(1 - s)\nu t + 1) + o(\ln(\Lambda(1 - s)\nu t + 1))$
as $t \to \infty$. -/
theorem HasRemainderRepresentation.secondOrderDrift_asymptotic_of_delta_eq
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    (fun t : ℝ ↦ secondOrderDrift P δ t s -
      (1 / ν) * Real.log (lambdaFn ν L (1 - s) * ν * t + 1)) =o[atTop]
      fun t : ℝ ↦ Real.log (lambdaFn ν L (1 - s) * ν * t + 1) := by
  have hν0 : 0 < ν := h.nu_pos
  have hc0 : 0 < lambdaFn ν L (1 - s) := h.lambdaFn_pos (sub_pos.mpr hs.2) (by linarith [hs.1])
  let c : ℝ := lambdaFn ν L (1 - s)
  have hc_ne : c ≠ 0 := hc0.ne'
  let νt : ℝ → ℝ := fun t ↦ c * ν * t + 1
  have hR_mem : ∀ u ≥ 0, mbpSurvivalPGF P u s ∈ Ioc (0 : ℝ) 1 := fun u hu ↦
    mbpSurvivalPGF_mem_Ioc hP hcrit hs hu
  have hR_cont := continuousOn_mbpSurvivalPGF hP hs
  have hlin_cont : ∀ k : ℝ, ContinuousOn (fun u : ℝ ↦ k * (c / νt u)) (Ici (0 : ℝ)) :=
    continuousOn_const_div_linear hc0 hν0
  have hratio : Tendsto (fun t : ℝ ↦ lambdaFn ν L (mbpSurvivalPGF P t s) / (c / νt t))
      atTop (𝓝 1) := by
    have hcoeff : Tendsto (fun t : ℝ ↦ c * t / νt t) atTop (𝓝 (1 / ν)) := by
      have h1 : Tendsto (fun t : ℝ ↦ (1 / ν) * (1 - (νt t)⁻¹)) atTop (𝓝 ((1 / ν) * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub
          (tendsto_inv_atTop_zero.comp
            ((tendsto_id.const_mul_atTop (mul_pos hc0 hν0)).atTop_add tendsto_const_nhds)))
      rw [sub_zero, mul_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      have hpos1 : 0 < c * ν * t + 1 := by positivity
      dsimp only [νt]
      rw [inv_eq_one_div, one_sub_div hpos1.ne']
      field_simp [hν0.ne']
      ring
    have hlim_den : Tendsto (fun t : ℝ ↦ 1 + (c * t / νt t) * (secondOrderDrift P δ t s / t))
        atTop (𝓝 (1 + (1 / ν) * 0)) :=
      tendsto_const_nhds.add (hcoeff.mul (h.tendsto_secondOrderDrift_div hP hcrit hs))
    rw [mul_zero, add_zero] at hlim_den
    have hinv := hlim_den.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h1 := h.one_div_lambdaFn_sub hP hcrit ht.le hs
    have hL_pos : 0 < lambdaFn ν L (mbpSurvivalPGF P t s) :=
      h.lambdaFn_pos (hR_mem t ht.le).1 (hR_mem t ht.le).2
    have hνt_pos : 0 < νt t := by dsimp only [νt]; positivity
    have hinv_eq : 1 / lambdaFn ν L (mbpSurvivalPGF P t s) =
        νt t / c + secondOrderDrift P δ t s := by
      dsimp only [νt, c]
      have : (lambdaFn ν L (1 - s) * ν * t + 1) / lambdaFn ν L (1 - s) =
          ν * t + 1 / lambdaFn ν L (1 - s) := by field_simp [hc0.ne']
      linarith
    have h2 : 1 + (c * t / νt t) * (secondOrderDrift P δ t s / t) =
        (c / νt t) * (νt t / c + secondOrderDrift P δ t s) := by
      field_simp [ht.ne', hc_ne, hνt_pos.ne']
    rw [h2, ← hinv_eq]
    field_simp [hL_pos.ne', hc_ne, hνt_pos.ne']
  have hlog_int : ∀ t ≥ 0, ∫ u in (0 : ℝ)..t, c / νt u = (1 / ν) * Real.log (νt t) := by
    intro t ht
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun z : ℝ ↦ (1 / ν) * Real.log (νt z)) (c / νt u) u := by
      intro u hu
      rw [uIcc_of_le ht] at hu
      have hνu : 0 < νt u := by dsimp only [νt]; have := hu.1; positivity
      have hd1 : HasDerivAt νt (c * ν) u := by
        simpa [νt] using ((hasDerivAt_id u).const_mul (c * ν)).add_const (1 : ℝ)
      refine ((hd1.log hνu.ne').const_mul (1 / ν)).congr_deriv ?_
      dsimp only [νt]
      have hposu : 0 < c * ν * u + 1 := hνu
      field_simp [hν0.ne', hposu.ne']
    have hcont : ContinuousOn (fun u : ℝ ↦ c / νt u) (uIcc (0 : ℝ) t) := by
      simpa using (hlin_cont 1).mono (uIcc_of_le ht ▸ Icc_subset_Ici_self)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have h0 : νt 0 = 1 := by dsimp only [νt]; ring
    rw [h0, Real.log_one, mul_zero, sub_zero] at hftc
    exact hftc
  have hlog_top : Tendsto (fun t : ℝ ↦ Real.log (νt t)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_id.const_mul_atTop (mul_pos hc0 hν0)).atTop_add tendsto_const_nhds)
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hratio (ε * ν / 2) (by positivity)
  let T : ℝ := max 0 T₀
  have hT0' : 0 ≤ T := le_max_left 0 T₀
  let diffFn : ℝ → ℝ := fun u ↦ |lambdaFn ν L (mbpSurvivalPGF P u s) - c / νt u|
  have hdiff_cont : ContinuousOn diffFn (Ici (0 : ℝ)) := by
    refine ((h.continuousOn_lambdaFn.comp hR_cont fun u hu ↦ hR_mem u hu).sub ?_).norm
    simpa using hlin_cont 1
  let C₀ : ℝ := ∫ u in (0 : ℝ)..T, diffFn u
  have hC₀_nonneg : 0 ≤ C₀ :=
    intervalIntegral.integral_nonneg hT0' fun u _ ↦ abs_nonneg _
  have hlog_large : ∀ᶠ t : ℝ in atTop,
      2 * C₀ / ε ≤ Real.log (νt t) ∧ 1 ≤ Real.log (νt t) :=
    (hlog_top.eventually_ge_atTop (2 * C₀ / ε)).and (hlog_top.eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop T, hlog_large] with t ht ⟨hlog_C₀, hlog_1⟩
  have ht0 : 0 ≤ t := hT0'.trans ht
  have heq_drift : secondOrderDrift P δ t s =
      ∫ u in (0 : ℝ)..t, lambdaFn ν L (mbpSurvivalPGF P u s) := by
    rw [secondOrderDrift_def]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le ht0] at hu
    exact hδ _ (hR_mem u hu.1)
  have hlam_int : IntervalIntegrable
      (fun u : ℝ ↦ lambdaFn ν L (mbpSurvivalPGF P u s)) volume 0 t :=
    ((h.continuousOn_lambdaFn.comp hR_cont fun u hu ↦ hR_mem u hu).mono
      (uIcc_of_le ht0 ▸ Icc_subset_Ici_self)).intervalIntegrable
  have hc_int : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun u : ℝ ↦ c / νt u) volume a b := by
    intro a b ha hb
    have hsub : uIcc a b ⊆ Ici (0 : ℝ) := fun u hu ↦ (le_min ha hb).trans (mem_Icc.mp hu).1
    simpa using ((hlin_cont 1).mono hsub).intervalIntegrable
  rw [heq_drift, ← hlog_int t ht0, ← intervalIntegral.integral_sub hlam_int (hc_int 0 t le_rfl ht0)]
  have hi1 : IntervalIntegrable diffFn volume 0 T :=
    (hdiff_cont.mono (uIcc_of_le hT0' ▸ Icc_subset_Ici_self)).intervalIntegrable
  have hi2 : IntervalIntegrable diffFn volume T t :=
    (hdiff_cont.mono (uIcc_of_le ht ▸ fun u hu ↦ hT0'.trans hu.1)).intervalIntegrable
  have hi3 : IntervalIntegrable (fun u : ℝ ↦ (ε * ν / 2) * (c / νt u)) volume T t :=
    ((hlin_cont (ε * ν / 2)).mono (uIcc_of_le ht ▸ fun u hu ↦ hT0'.trans hu.1)).intervalIntegrable
  have htail : ∫ u in T..t, diffFn u ≤ ∫ u in T..t, (ε * ν / 2) * (c / νt u) := by
    refine intervalIntegral.integral_mono_on ht hi2 hi3 fun u hu ↦ ?_
    have hνu : 0 < νt u := by dsimp only [νt]; have := hT0'.trans hu.1; positivity
    have hd := hT₀ u ((le_max_right 0 T₀).trans hu.1)
    rw [Real.dist_eq] at hd
    dsimp only [diffFn]
    have hdiv_eq : lambdaFn ν L (mbpSurvivalPGF P u s) / (c / νt u) - 1 =
        (lambdaFn ν L (mbpSurvivalPGF P u s) - c / νt u) / (c / νt u) := by
      field_simp [hc_ne, hνu.ne']
    rw [hdiv_eq, abs_div, abs_of_pos (div_pos hc0 hνu), div_lt_iff₀ (div_pos hc0 hνu)] at hd
    exact hd.le
  have htail_le : ∫ u in T..t, (ε * ν / 2) * (c / νt u) ≤
      (ε * ν / 2) * ((1 / ν) * Real.log (νt t)) := by
    rw [intervalIntegral.integral_const_mul, ← hlog_int t ht0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc_int 0 T le_rfl hT0') (hc_int T t hT0' ht0)]
    have hnonneg : 0 ≤ ∫ u in (0 : ℝ)..T, c / νt u :=
      intervalIntegral.integral_nonneg hT0' fun u hu ↦ by dsimp only [νt]; have := hu.1; positivity
    linarith
  have hnorm_le : ‖∫ u in (0 : ℝ)..t, (lambdaFn ν L (mbpSurvivalPGF P u s) - c / νt u)‖ ≤
      C₀ + (ε / 2) * Real.log (νt t) := by
    calc ‖∫ u in (0 : ℝ)..t, (lambdaFn ν L (mbpSurvivalPGF P u s) - c / νt u)‖
        ≤ ∫ u in (0 : ℝ)..t, diffFn u :=
          intervalIntegral.norm_integral_le_integral_norm ht0
      _ = C₀ + ∫ u in T..t, diffFn u :=
          (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      _ ≤ C₀ + (ε * ν / 2) * ((1 / ν) * Real.log (νt t)) := by linarith
      _ = C₀ + (ε / 2) * Real.log (νt t) := by field_simp [hν0.ne']
  have hC₀_le : C₀ ≤ (ε / 2) * Real.log (νt t) := by
    have := (div_le_iff₀ hε).mp hlog_C₀
    linarith
  change |∫ u in (0 : ℝ)..t, (lambdaFn ν L (mbpSurvivalPGF P u s) - c / νt u)| ≤
    ε * ‖Real.log (νt t)‖
  rw [← Real.norm_eq_abs (∫ u in (0 : ℝ)..t, _), Real.norm_eq_abs (Real.log (νt t)),
    abs_of_pos (zero_lt_one.trans_le hlog_1)]
  linarith

/-- Lemma 2, second part `(2.2)`: when $\delta = \Lambda$,
$\frac{1}{\Lambda(R(t; s))} - \frac{1}{\Lambda(1 - s)} =
\nu t + \frac{1}{\nu}\ln(\Lambda(1 - s)\nu t + 1) + o(\ln(\Lambda(1 - s)\nu t + 1))$
as $t \to \infty$. -/
theorem HasRemainderRepresentation.one_div_lambdaFn_asymptotic_of_delta_eq
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} {ν : ℝ} {L δ : ℝ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    (fun t : ℝ ↦ 1 / lambdaFn ν L (mbpSurvivalPGF P t s) - 1 / lambdaFn ν L (1 - s) -
      (ν * t + (1 / ν) * Real.log (lambdaFn ν L (1 - s) * ν * t + 1))) =o[atTop]
      fun t : ℝ ↦ Real.log (lambdaFn ν L (1 - s) * ν * t + 1) := by
  refine (h.secondOrderDrift_asymptotic_of_delta_eq hP hcrit hδ hs).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [h.one_div_lambdaFn_sub hP hcrit ht hs]
  ring

end LemmaTwo

/-! ### 3. Lemma 3: Asymptotic Change-of-Scale Estimate `(2.7)` -/

section LemmaThree

private lemma L_mul_svLogSlope_div_eq {ν : ℝ} {L δ : ℝ → ℝ}
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) {u : ℝ} (hu : 1 ≤ u) :
    L u * svLogSlope δ u / u = -((L u) ^ 2 / u ^ (1 + ν)) := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have h1u : 1 / u ∈ Ioc (0 : ℝ) 1 := ⟨one_div_pos.mpr hu0, (div_le_one hu0).mpr hu⟩
  rw [svLogSlope_def, hδ (1 / u) h1u, lambdaFn_def, one_div_one_div, one_div,
    Real.inv_rpow hu0.le]
  have hpow : u ^ (1 + ν) = u ^ ν * u := by
    rw [Real.rpow_add hu0, Real.rpow_one, mul_comm]
  rw [hpow]
  field_simp [hu0.ne']

/-- Equation `(2.9)`: under Basic assumptions and `(1.12)` ($\delta = \Lambda$),
$\mathcal{L}'(u) = \mathcal{L}(u) \frac{\varepsilon(u)}{u} =
\mathcal{O}\!\left(\frac{\mathcal{L}^2(u)}{u^{1 + \nu}}\right)$ as $u \to \infty$. -/
theorem HasRemainderRepresentation.deriv_L_isBigO_of_delta_eq {a : ℕ → ℝ} {ν : ℝ}
    {L δ : ℝ → ℝ} (_h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y) :
    (fun u : ℝ ↦ L u * svLogSlope δ u / u) =O[atTop] fun u : ℝ ↦ (L u) ^ 2 / u ^ (1 + ν) := by
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  rw [L_mul_svLogSlope_div_eq hδ hu, Real.norm_eq_abs, abs_neg, one_mul, Real.norm_eq_abs]

/-- Lemma 3 `(2.7)`: under Basic assumptions and `(1.12)` ($\delta = \Lambda$),
if $\phi(y) = y - y K(y)$ with $K(y) \to 0$ as $y \downarrow 0$, then
$\mathcal{L}(1 / \phi(y)) / \mathcal{L}(1 / y) - 1 = \mathcal{O}(\Lambda(y))$
as $y \downarrow 0$. -/
theorem HasRemainderRepresentation.L_one_div_sub_mul_asymptotic {a : ℕ → ℝ} {ν : ℝ}
    {L δ K : ℝ → ℝ} (h : HasRemainderRepresentation a ν L δ)
    (hδ : ∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn ν L y)
    (hK : Tendsto K (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    (fun y : ℝ ↦ L (1 / (y - y * K y)) / L (1 / y) - 1) =O[𝓝[>] (0 : ℝ)] lambdaFn ν L := by
  let C : ℝ := (3 / 2 : ℝ) ^ (1 + ν) * (Real.exp (3 / 2)) ^ 2
  have hC0 : 0 ≤ C := by positivity
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  have hinv : Tendsto (fun y : ℝ ↦ 1 / y) (𝓝[>] (0 : ℝ)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have hε_small : ∀ᶠ x : ℝ in atTop, |svLogSlope δ x| ≤ 1 := by
    have h1 := h.tendsto_svLogSlope_atTop.eventually
      (Metric.closedBall_mem_nhds 0 zero_lt_one)
    filter_upwards [h1] with x hx
    rwa [Real.dist_eq, sub_zero] at hx
  have hK_small : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), |K y| ≤ 1 / 2 := by
    have h1 := hK.eventually (Metric.closedBall_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [h1] with y hy
    rwa [Real.dist_eq, sub_zero] at hy
  filter_upwards [eventually_mem_nhdsWithin, hinv.eventually_ge_atTop (2 : ℝ),
    hinv.eventually (eventually_ge_atTop (3 : ℝ) |>.and
      (by
        obtain ⟨U, hU⟩ := eventually_atTop.mp hε_small
        filter_upwards [eventually_ge_atTop ((3 / 2 : ℝ) * max 1 U)] with x hx
        exact fun t ht ↦ hU t (by
          have h1 : max 1 U ≤ (2 / 3 : ℝ) * x := by linarith
          exact (le_max_right 1 U).trans (h1.trans ht)))),
    hK_small] with y hy0 hx2 ⟨_, hε_on⟩ hKy
  have hy_pos : 0 < y := hy0
  let x : ℝ := 1 / y
  have hx_pos : 0 < x := one_div_pos.mpr hy_pos
  have hx_ge2 : 2 ≤ x := hx2
  have hx_ge1 : 1 ≤ x := by linarith
  have hk_abs : |K y| ≤ 1 / 2 := hKy
  have h1k_ge : 1 / 2 ≤ 1 - K y := by linarith [(abs_le.mp hk_abs).2]
  have h1k_le : 1 - K y ≤ 3 / 2 := by linarith [(abs_le.mp hk_abs).1]
  have h1k_pos : 0 < 1 - K y := by linarith
  let x' : ℝ := x / (1 - K y)
  have hx'_eq : 1 / (y - y * K y) = x' := by
    dsimp only [x', x]
    have : y - y * K y = y * (1 - K y) := by ring
    rw [this]
    field_simp [hy_pos.ne', h1k_pos.ne']
  have hx'_low : (2 / 3 : ℝ) * x ≤ x' := by
    dsimp only [x']
    rw [le_div_iff₀ h1k_pos]
    nlinarith
  have hx'_high : x' ≤ 2 * x := by
    dsimp only [x']
    rw [div_le_iff₀ h1k_pos]
    nlinarith
  have hx'_ge1 : 1 ≤ x' := by linarith
  have hLx_pos : 0 < L x := h.L_pos x hx_ge1
  have h_mvt : ∃ u ∈ uIcc x x',
      L x' - L x = (L u * svLogSlope δ u / u) * (x' - x) := by
    rcases lt_trichotomy x x' with hlt | heq | hgt
    · have hcont : ContinuousOn L (Icc x x') :=
        h.continuousOn_L.mono fun u hu ↦ hx_ge1.trans hu.1
      have hderiv : ∀ u ∈ Ioo x x', HasDerivAt L (L u * svLogSlope δ u / u) u := fun u hu ↦
        h.hasDerivAt_L (hx_ge1.trans hu.1.le)
      obtain ⟨u, hu, hslope⟩ := exists_hasDerivAt_eq_slope L _ hlt hcont hderiv
      refine ⟨u, uIcc_of_le hlt.le ▸ Ioo_subset_Icc_self hu, ?_⟩
      have hne : x' - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
      exact (div_eq_iff hne).mp hslope.symm
    · exact ⟨x, left_mem_uIcc, by simp [heq]⟩
    · have hcont : ContinuousOn L (Icc x' x) :=
        h.continuousOn_L.mono fun u hu ↦ hx'_ge1.trans hu.1
      have hderiv : ∀ u ∈ Ioo x' x, HasDerivAt L (L u * svLogSlope δ u / u) u := fun u hu ↦
        h.hasDerivAt_L (hx'_ge1.trans hu.1.le)
      obtain ⟨u, hu, hslope⟩ := exists_hasDerivAt_eq_slope L _ hgt hcont hderiv
      refine ⟨u, uIcc_of_ge hgt.le ▸ Ioo_subset_Icc_self hu, ?_⟩
      have hne : x - x' ≠ 0 := sub_ne_zero.mpr hgt.ne'
      have h1 := (div_eq_iff hne).mp hslope.symm
      linarith
  obtain ⟨u, hu_mem, hL_diff⟩ := h_mvt
  have hu_low : (2 / 3 : ℝ) * x ≤ u := by
    have hmin : (2 / 3 : ℝ) * x ≤ min x x' := le_min (by linarith) hx'_low
    exact hmin.trans hu_mem.1
  have hu_high : u ≤ 2 * x := by
    have hmax : max x x' ≤ 2 * x := max_le (by linarith) hx'_high
    exact hu_mem.2.trans hmax
  have hu_ge1 : 1 ≤ u := by linarith
  have hu_pos : 0 < u := zero_lt_one.trans_le hu_ge1
  have hLu_le : L u ≤ Real.exp (3 / 2) * L x := by
    rw [h.L_eq_a_zero_mul_exp_integral hu_ge1, h.L_eq_a_zero_mul_exp_integral hx_ge1]
    have ha0 : 0 < a 0 := h.a_zero_pos
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ svLogSlope δ t / t) volume 1 x := by
      simpa using h.intervalIntegrable_const_mul_svLogSlope_div 1 le_rfl hx_ge1
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ svLogSlope δ t / t) volume x u := by
      simpa using h.intervalIntegrable_const_mul_svLogSlope_div 1 hx_ge1 hu_ge1
    have hsplit : (∫ t in (1 : ℝ)..u, svLogSlope δ t / t) =
        (∫ t in (1 : ℝ)..x, svLogSlope δ t / t) + ∫ t in x..u, svLogSlope δ t / t :=
      (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    rw [hsplit, Real.exp_add]
    have hint_le : ∫ t in x..u, svLogSlope δ t / t ≤ 3 / 2 := by
      refine (le_abs_self _).trans ?_
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := x) (b := u) (C := 1 / ((2 / 3 : ℝ) * x))
        (f := fun t : ℝ ↦ svLogSlope δ t / t) fun t ht ↦ by
          have ht_mem := uIoc_subset_uIcc ht
          have ht_ge : (2 / 3 : ℝ) * x ≤ t := (le_min (by linarith) hu_low).trans ht_mem.1
          have ht_pos : 0 < t := (by positivity : 0 < (2 / 3 : ℝ) * x).trans_le ht_ge
          rw [Real.norm_eq_abs, abs_div, abs_of_pos ht_pos]
          exact div_le_div₀ zero_le_one (hε_on t ht_ge) (by positivity) ht_ge
      rw [Real.norm_eq_abs] at hnorm
      have hux_abs : |u - x| ≤ x := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |∫ t in x..u, svLogSlope δ t / t|
          ≤ 1 / ((2 / 3 : ℝ) * x) * |u - x| := hnorm
        _ ≤ 1 / ((2 / 3 : ℝ) * x) * x :=
            mul_le_mul_of_nonneg_left hux_abs (by positivity)
        _ = 3 / 2 := by field_simp [hx_pos.ne']
    have hexp_le := Real.exp_le_exp.mpr hint_le
    calc a 0 * (Real.exp (∫ t in (1 : ℝ)..x, svLogSlope δ t / t) *
            Real.exp (∫ t in x..u, svLogSlope δ t / t))
        ≤ a 0 * (Real.exp (∫ t in (1 : ℝ)..x, svLogSlope δ t / t) * Real.exp (3 / 2)) := by
          gcongr
      _ = Real.exp (3 / 2) * (a 0 * Real.exp (∫ t in (1 : ℝ)..x, svLogSlope δ t / t)) := by ring
  have hderiv_abs : |L u * svLogSlope δ u / u| ≤
      (3 / 2 : ℝ) ^ (1 + ν) * (Real.exp (3 / 2) * L x) ^ 2 / x ^ (1 + ν) := by
    rw [L_mul_svLogSlope_div_eq hδ hu_ge1, abs_neg, abs_div, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
    have hu_pow_ge : ((2 / 3 : ℝ) * x) ^ (1 + ν) ≤ u ^ (1 + ν) :=
      Real.rpow_le_rpow (by positivity) hu_low (by linarith [h.nu_pos])
    rw [Real.mul_rpow (by norm_num) hx_pos.le] at hu_pow_ge
    have hLu_sq : (L u) ^ 2 ≤ (Real.exp (3 / 2) * L x) ^ 2 :=
      pow_le_pow_left₀ (h.L_pos u hu_ge1).le hLu_le 2
    have h1 : (L u) ^ 2 / u ^ (1 + ν) ≤
        (Real.exp (3 / 2) * L x) ^ 2 / ((2 / 3 : ℝ) ^ (1 + ν) * x ^ (1 + ν)) :=
      div_le_div₀ (sq_nonneg _) hLu_sq
        (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hx_pos _))
        hu_pow_ge
    have h2 : (Real.exp (3 / 2) * L x) ^ 2 / ((2 / 3 : ℝ) ^ (1 + ν) * x ^ (1 + ν)) =
        (3 / 2 : ℝ) ^ (1 + ν) * (Real.exp (3 / 2) * L x) ^ 2 / x ^ (1 + ν) := by
      rw [div_mul_eq_div_div, div_eq_mul_inv _ ((2 / 3 : ℝ) ^ (1 + ν)),
        ← Real.inv_rpow (by norm_num)]
      norm_num; ring
    linarith
  have hx'_sub_abs : |x' - x| ≤ x := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy_le1 : y ≤ 1 := by
    rw [← inv_inv y]
    exact inv_le_one_of_one_le₀ (by simpa [x, one_div] using hx_ge1)
  have hlam_pos : 0 < lambdaFn ν L y := h.lambdaFn_pos hy_pos hy_le1
  rw [hx'_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlam_pos]
  have hdiv_eq : L x' / L x - 1 = (L x' - L x) / L x := by
    field_simp [hLx_pos.ne']
  rw [hdiv_eq, abs_div, abs_of_pos hLx_pos, hL_diff, abs_mul, div_le_iff₀ hLx_pos]
  have hlam_mul : lambdaFn ν L y * L x = (L x) ^ 2 / x ^ ν := by
    rw [lambdaFn_def, show (1 : ℝ) / y = x from rfl,
      show y = x⁻¹ by dsimp only [x]; rw [one_div, inv_inv], Real.inv_rpow hx_pos.le]
    field_simp [(Real.rpow_pos_of_pos hx_pos ν).ne']
  rw [mul_assoc C, hlam_mul]
  calc |L u * svLogSlope δ u / u| * |x' - x|
      ≤ ((3 / 2 : ℝ) ^ (1 + ν) * (Real.exp (3 / 2) * L x) ^ 2 / x ^ (1 + ν)) * x :=
        mul_le_mul hderiv_abs hx'_sub_abs (abs_nonneg _) (by positivity)
    _ = C * ((L x) ^ 2 / x ^ ν) := by
        dsimp only [C]
        rw [Real.rpow_add hx_pos, Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos hx_pos ν).ne', hx_pos.ne']

end LemmaThree

end Papers.arxiv_2108_12180

end
