/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Kitamura, Katsuaki Morisawa,
   Hiroyuki Takamura, "The lifespan of classical solutions of semilinear wave equations with
   spatial weights and compactly supported data in one space dimension", arXiv:2103.08156,
   https://arxiv.org/abs/2103.08156, DOI: https://doi.org/10.1016/j.jde.2021.10.062. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08156.Defs
public import Papers.arxiv_2103_08156.WeightedScales

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Weighted A Priori Duhamel Estimates for 1D Semilinear Wave Equations

Weighted `L^∞` a priori estimates for the linear and nonlinear Duhamel operators `L_a` on the
forward light cone `{(t, x) ∈ [0, T] × ℝ | |x| ≤ t + R}` under zero total initial velocity
`∫ x, g x = 0`, establishing Propositions 3.1 and 3.2 of Kitamura–Morisawa–Takamura
(arXiv:2103.08156) uniformly in `T ≥ 0` and `U` for every `p > 1`, `a ∈ ℝ`, and `R ≥ 1`.

## Main declarations

* `Papers.arxiv_2103_08156.exists_pos_weightedSupNorm_duhamelWeightOp_dAlembert_pow_le`
* `Papers.arxiv_2103_08156.exists_pos_weightedSupNorm_duhamelWeightOp_dAlembert_mul_le`
* `Papers.arxiv_2103_08156.exists_pos_weightedSupNorm_duhamelWeightOp_dAlembert_rpow_le`
* `Papers.arxiv_2103_08156.exists_pos_weightedSupNorm_duhamelWeightOp_rpow_le`

## Source correspondence

* `main.tex`:
  - Section 3 (``, ``):
    `exists_pos_weightedSupNorm_duhamelWeightOp_dAlembert_pow_le`,
    `exists_pos_weightedSupNorm_duhamelWeightOp_dAlembert_mul_le`,
    `exists_pos_weightedSupNorm_duhamelWeightOp_dAlembert_rpow_le`.
  - Section 3 (``, ``):
    `exists_pos_weightedSupNorm_duhamelWeightOp_rpow_le`.

## Formalization Notes

* In `main.tex` (Proof of Proposition `\ref{prop:apriori_0}`, line
  789), `(x, t) ∈ D_{Ext} ∪ D_{Ori}` omits the interior region `D_{Int}` where `R ≤ t - |x|` and
  `[-R, R] × [R, t - |x|]` still contributes; the full estimate holds on `D_{Int}` as well.
* In `main.tex` (Proof of Proposition `\ref{prop:apriori}`, lines
  1062 and 1075 for `I_{13}`), `w(-y, s)^{-p}` is evaluated using `α` instead of `β` despite
  `y = (α - β) / 2 ≤ 0` giving `s + |y| = β`; evaluating at `β` yields the same bound for all
  `a ≤ 0` (including `a < -1`).
-/

public section
noncomputable section

namespace Papers.arxiv_2103_08156

open Function Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### Elementary weight, continuity, and 1D characteristic integral helpers -/

private lemma continuous_dAlembert {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (Function.uncurry (TauCeti.PDE.dAlembert f g)) := by
  have heq : Function.uncurry (TauCeti.PDE.dAlembert f g) =
      fun q : ℝ × ℝ ↦
        (2 : ℝ)⁻¹ • (f (q.2 + q.1) + ∫ y in (0 : ℝ)..(q.2 + q.1), g y) +
          (2 : ℝ)⁻¹ • (f (q.2 - q.1) - ∫ y in (0 : ℝ)..(q.2 - q.1), g y) := by
    ext ⟨t, x⟩; exact TauCeti.PDE.dAlembert_eq_add hg t x
  have hG : Continuous fun z : ℝ ↦ ∫ y in (0 : ℝ)..z, g y :=
    continuous_iff_continuousAt.mpr fun z ↦
      (hg.integral_hasStrictDerivAt 0 z).hasDerivAt.continuousAt
  rw [heq]
  exact (((hf.comp (continuous_snd.add continuous_fst)).add
    (hG.comp (continuous_snd.add continuous_fst))).const_smul (2 : ℝ)⁻¹).add
    (((hf.comp (continuous_snd.sub continuous_fst)).sub
      (hG.comp (continuous_snd.sub continuous_fst))).const_smul (2 : ℝ)⁻¹)

private lemma eq_zero_of_le_abs_of_continuousOn {T R : ℝ} {U : ℝ → ℝ → ℝ}
    (hU : ContinuousOn (Function.uncurry U) (Icc 0 T ×ˢ univ))
    (hsupp : ∀ s ∈ Icc 0 T, ∀ y : ℝ, s + R < |y| → U s y = 0)
    {s : ℝ} (hs : s ∈ Icc 0 T) {y : ℝ} (hy : s + R ≤ |y|) : U s y = 0 := by
  rcases lt_or_eq_of_le hy with hlt | heq
  · exact hsupp s hs y hlt
  · have hUs : Continuous (U s) := continuous_iff_continuousAt.mpr fun z ↦
      (hU.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ _ ↦ ⟨hs, mem_univ _⟩).continuousAt univ_mem
    let sgn : ℝ := if 0 ≤ y then 1 else -1
    have htend : Tendsto (fun n : ℕ ↦ U s (y + sgn / ((n : ℝ) + 1))) atTop (𝓝 (U s y)) := by
      refine hUs.continuousAt.tendsto.comp ?_
      have hinv : Tendsto (fun n : ℕ ↦ sgn / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := sgn)).mul tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds (x := y)).add hinv
    have hzero : ∀ n : ℕ, U s (y + sgn / ((n : ℝ) + 1)) = 0 := fun n ↦ by
      refine hsupp s hs _ ?_
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      dsimp only [sgn]; split_ifs with hy0
      · rw [abs_of_nonneg hy0] at heq; rw [one_div, abs_of_pos (by linarith)]; linarith
      · have hy_neg : y < 0 := lt_of_not_ge hy0
        rw [abs_of_neg hy_neg] at heq; rw [neg_div, one_div, abs_of_neg (by linarith)]; linarith
    simp_rw [hzero] at htend
    exact (tendsto_const_nhds_iff.mp htend).symm

private lemma weightFn_le_one {a R t r : ℝ} (hR : 1 ≤ R) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    weightFn a R t r ≤ 1 := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [weightFn_of_lt ha]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) ha.le
  · rw [weightFn_of_zero rfl]
    have hlog : 1 ≤ Real.log (t + r + 3 * R) := by
      simpa [Real.log_exp] using
        Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans (by linarith))
    exact inv_le_one_of_one_le₀ hlog
  · rw [weightFn_of_gt ha]

private lemma inv_weightFn_mono_sum {a R t₁ r₁ t₂ r₂ : ℝ} (hR : 1 ≤ R) (ht₁ : 0 ≤ t₁)
    (hr₁ : 0 ≤ r₁) (ht₂ : 0 ≤ t₂) (hr₂ : 0 ≤ r₂) (hle : t₁ + r₁ ≤ t₂ + r₂) :
    (weightFn a R t₁ r₁)⁻¹ ≤ (weightFn a R t₂ r₂)⁻¹ :=
  inv_anti₀ (weightFn_pos hR ht₂ hr₂) (weightFn_antitone_sum hR ht₁ hr₁ hle)

private lemma one_le_log_add_three_mul {R z : ℝ} (hR : 1 ≤ R) (hz : 0 ≤ z) :
    1 ≤ Real.log (z + 3 * R) := by
  simpa [Real.log_exp] using
    Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans (by linarith))

private lemma log_add_three_mul_le_two_mul {R T z : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) (hz0 : 0 ≤ z)
    (hz : z ≤ 2 * T + 3 * R) :
    Real.log (z + 3 * R) ≤ 2 * Real.log (T + 3 * R) := by
  have h1 : z + 3 * R ≤ 2 * (T + 3 * R) := by linarith
  have h2 : (2 : ℝ) ≤ T + 3 * R := by linarith
  calc Real.log (z + 3 * R) ≤ Real.log ((T + 3 * R) ^ 2) :=
        Real.log_le_log (by linarith) (by nlinarith)
    _ = 2 * Real.log (T + 3 * R) := by rw [Real.log_pow]; norm_num

private lemma rpow_neg_mul_le_two_mul {a R T z q : ℝ} (ha : a < 0) (hR : 1 ≤ R) (hT : 0 ≤ T)
    (hq : 0 ≤ q) (hz0 : 0 < z) (hz : z ≤ 2 * (T + 2 * R)) :
    z ^ (-q * a) ≤ 2 ^ (-q * a) * (T + 2 * R) ^ (-q * a) := by
  rw [← Real.mul_rpow (by positivity) (by linarith : 0 ≤ T + 2 * R)]
  exact Real.rpow_le_rpow hz0.le hz (by nlinarith [hq, ha])

private lemma hasDerivAt_one_add_sub_div_two_rpow {a c z : ℝ} (ha : a ≠ 0)
    (hpos : 0 < 1 + (z - c) / 2) :
    HasDerivAt (fun w : ℝ ↦ (2 / (-a)) * (1 + (w - c) / 2) ^ (-a))
      ((1 + (z - c) / 2) ^ (-(1 + a))) z := by
  have hlin : HasDerivAt (fun w : ℝ ↦ 1 + (w - c) / 2) (1 / 2 : ℝ) z := by
    simpa using (((hasDerivAt_id z).sub_const c).div_const 2).const_add (1 : ℝ)
  have hpow := (hlin.rpow_const (p := -a) (Or.inl hpos.ne')).const_mul (2 / (-a))
  refine hpow.congr_deriv ?_
  have hexp : (-a : ℝ) - 1 = -(1 + a) := by ring
  rw [hexp]; field_simp [ha]

private lemma integral_one_add_sub_div_two_rpow_of_lt {a : ℝ} (ha : a < 0) (c A B M : ℝ)
    (hcA : c ≤ A) (hAB : A ≤ B) (hBM : 1 + (B - c) / 2 ≤ M) :
    (∫ z in A..B, (1 + (z - c) / 2) ^ (-(1 + a))) ≤ (2 / (-a)) * M ^ (-a) := by
  have hbase : ∀ z ∈ uIcc A B, 1 ≤ 1 + (z - c) / 2 := fun z hz ↦ by
    rw [uIcc_of_le hAB] at hz; linarith [hz.1]
  have hcont : ContinuousOn (fun z : ℝ ↦ (1 + (z - c) / 2) ^ (-(1 + a))) (uIcc A B) :=
    (by fun_prop : ContinuousOn (fun z : ℝ ↦ 1 + (z - c) / 2) (uIcc A B)).rpow_const
      fun z hz ↦ Or.inl (by linarith [hbase z hz])
  have hd : ∀ z ∈ uIcc A B, _ := fun z hz ↦
    hasDerivAt_one_add_sub_div_two_rpow ha.ne (lt_of_lt_of_le zero_lt_one (hbase z hz))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  have hA0 : 0 ≤ (1 + (A - c) / 2) ^ (-a) :=
    Real.rpow_nonneg (by linarith [hbase A left_mem_uIcc]) _
  have hBM_pow : (1 + (B - c) / 2) ^ (-a) ≤ M ^ (-a) :=
    Real.rpow_le_rpow (by linarith [hbase B right_mem_uIcc]) hBM (by linarith)
  nlinarith [div_pos (zero_lt_two' ℝ) (neg_pos.mpr ha)]

private lemma integral_one_add_sub_div_two_rpow_of_zero (c A B M : ℝ)
    (hcA : c ≤ A) (hAB : A ≤ B) (hBM : 1 + (B - c) / 2 ≤ M) :
    (∫ z in A..B, (1 + (z - c) / 2) ^ (-(1 + (0 : ℝ)))) ≤ 2 * Real.log M := by
  have hbase : ∀ z ∈ uIcc A B, 1 ≤ 1 + (z - c) / 2 := fun z hz ↦ by
    rw [uIcc_of_le hAB] at hz; linarith [hz.1]
  have hcont : ContinuousOn (fun z : ℝ ↦ (1 + (z - c) / 2) ^ (-(1 + (0 : ℝ)))) (uIcc A B) :=
    (by fun_prop : ContinuousOn (fun z : ℝ ↦ 1 + (z - c) / 2) (uIcc A B)).rpow_const
      fun z hz ↦ Or.inl (by linarith [hbase z hz])
  have hd : ∀ z ∈ uIcc A B,
      HasDerivAt (fun w : ℝ ↦ 2 * Real.log (1 + (w - c) / 2))
        ((1 + (z - c) / 2) ^ (-(1 + (0 : ℝ)))) z := fun z hz ↦ by
    have hpos : 0 < 1 + (z - c) / 2 := lt_of_lt_of_le zero_lt_one (hbase z hz)
    have hlin : HasDerivAt (fun w : ℝ ↦ 1 + (w - c) / 2) (1 / 2 : ℝ) z := by
      simpa using (((hasDerivAt_id z).sub_const c).div_const 2).const_add (1 : ℝ)
    refine ((hlin.log hpos.ne').const_mul (2 : ℝ)).congr_deriv ?_
    rw [add_zero, Real.rpow_neg_one, inv_eq_one_div]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  have hA_log : 0 ≤ Real.log (1 + (A - c) / 2) := Real.log_nonneg (hbase A left_mem_uIcc)
  have hBM_log : Real.log (1 + (B - c) / 2) ≤ Real.log M :=
    Real.log_le_log (by linarith [hbase B right_mem_uIcc]) hBM
  linarith

private lemma integral_one_add_sub_div_two_rpow_of_gt {a : ℝ} (ha : 0 < a) (c A B : ℝ)
    (hcA : c ≤ A) (hAB : A ≤ B) :
    (∫ z in A..B, (1 + (z - c) / 2) ^ (-(1 + a))) ≤ 2 / a := by
  have hbase : ∀ z ∈ uIcc A B, 1 ≤ 1 + (z - c) / 2 := fun z hz ↦ by
    rw [uIcc_of_le hAB] at hz; linarith [hz.1]
  have hcont : ContinuousOn (fun z : ℝ ↦ (1 + (z - c) / 2) ^ (-(1 + a))) (uIcc A B) :=
    (by fun_prop : ContinuousOn (fun z : ℝ ↦ 1 + (z - c) / 2) (uIcc A B)).rpow_const
      fun z hz ↦ Or.inl (by linarith [hbase z hz])
  have hd : ∀ z ∈ uIcc A B, _ := fun z hz ↦
    hasDerivAt_one_add_sub_div_two_rpow ha.ne' (lt_of_lt_of_le zero_lt_one (hbase z hz))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  have hA_le : (1 + (A - c) / 2) ^ (-a) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hbase A left_mem_uIcc) (by linarith)
  have hB0 : 0 ≤ (1 + (B - c) / 2) ^ (-a) :=
    Real.rpow_nonneg (by linarith [hbase B right_mem_uIcc]) _
  have hneg : (2 / (-a)) * (1 + (B - c) / 2) ^ (-a) - (2 / (-a)) * (1 + (A - c) / 2) ^ (-a) =
      (2 / a) * ((1 + (A - c) / 2) ^ (-a) - (1 + (B - c) / 2) ^ (-a)) := by ring
  rw [hneg]
  nlinarith [div_pos (zero_lt_two' ℝ) ha]

private lemma integral_one_add_sub_div_two_rpow_symm_eq (a c A B : ℝ) :
    (∫ z in A..B, (1 + (c - z) / 2) ^ (-(1 + a))) =
      ∫ u in (c - B)..(c - A), (1 + (u - 0) / 2) ^ (-(1 + a)) := by
  simpa [sub_zero] using intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ (1 + (u - 0) / 2) ^ (-(1 + a))) c (a := A) (b := B)

/-! ### Clamped null-coordinate kernel and characteristic domain splitting -/

private def nullKernel (a T : ℝ) (v : ℝ → ℝ → ℝ) (α β : ℝ) : ℝ :=
  v (min (max ((α + β) / 2) 0) T) ((α - β) / 2) / (1 + ((α - β) / 2) ^ 2) ^ ((1 + a) / 2)

private lemma continuous_nullKernel {a T : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ)) (hT : 0 ≤ T) :
    Continuous (Function.uncurry (nullKernel a T v)) := by
  have hmap : Continuous (fun q : ℝ × ℝ ↦ (min (max ((q.1 + q.2) / 2) 0) T, (q.1 - q.2) / 2)) :=
    (((continuous_fst.add continuous_snd).div_const 2).max continuous_const |>.min
      continuous_const).prodMk ((continuous_fst.sub continuous_snd).div_const 2)
  have hnum : Continuous (fun q : ℝ × ℝ ↦ v (min (max ((q.1 + q.2) / 2) 0) T) ((q.1 - q.2) / 2)) :=
    continuousOn_univ.mp <| hv.comp hmap.continuousOn fun q _ ↦
      ⟨⟨le_min (le_max_right _ _) hT, min_le_right _ _⟩, mem_univ _⟩
  have hden : Continuous (fun q : ℝ × ℝ ↦ (1 + ((q.1 - q.2) / 2) ^ 2) ^ ((1 + a) / 2)) :=
    (by fun_prop : Continuous (fun q : ℝ × ℝ ↦ 1 + ((q.1 - q.2) / 2) ^ 2)).rpow_const
      fun _ ↦ Or.inl (by positivity)
  exact hnum.div hden fun _ ↦ (Real.rpow_pos_of_pos (by positivity) _).ne'

private lemma nullKernel_nonneg {a T : ℝ} {v : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hv_nn : ∀ s ∈ Icc 0 T, ∀ y : ℝ, 0 ≤ v s y) (α β : ℝ) :
    0 ≤ nullKernel a T v α β := by
  dsimp only [nullKernel]
  refine div_nonneg (hv_nn _ ⟨le_min (le_max_right _ _) hT, min_le_right _ _⟩ _) (by positivity)

private lemma intervalIntegrable_nullKernel_const {a T : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ)) (hT : 0 ≤ T) (c b₁ b₂ : ℝ) :
    IntervalIntegrable (fun β ↦ ∫ α in (-β)..c, nullKernel a T v α β) volume b₁ b₂ := by
  let G := continuous_nullKernel (a := a) hv hT
  let A : ℝ := min (-max b₁ b₂) c
  let B : ℝ := max (-min b₁ b₂) c
  refine (intervalIntegral.continuousOn_integral_of_continuousOn (A := A) (B := B)
    G.continuousOn continuousOn_neg continuousOn_const (fun β hβ ↦ ?_)
    (fun _ _ ↦ ⟨min_le_right _ _, le_max_right _ _⟩)).intervalIntegrable
  exact ⟨(min_le_left _ _).trans (by linarith [hβ.2]),
    (by linarith [hβ.1] : -β ≤ -min b₁ b₂).trans (le_max_left _ _)⟩

private lemma intervalIntegrable_nullKernel_rect {a T : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ)) (hT : 0 ≤ T)
    (a₁ a₂ b₁ b₂ : ℝ) :
    IntervalIntegrable (fun β ↦ ∫ α in a₁..a₂, nullKernel a T v α β) volume b₁ b₂ :=
  (intervalIntegral.continuousOn_integral_of_continuousOn (A := min a₁ a₂) (B := max a₁ a₂)
    (continuous_nullKernel hv hT).continuousOn continuousOn_const continuousOn_const
    (fun _ _ ↦ ⟨min_le_left _ _, le_max_left _ _⟩)
    (fun _ _ ↦ ⟨min_le_right _ _, le_max_right _ _⟩)).intervalIntegrable

private lemma intervalIntegral_eq_zero_of_forall {f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ z ∈ uIcc a b, f z = 0) : ∫ z in a..b, f z = 0 :=
  (intervalIntegral.integral_congr h).trans intervalIntegral.integral_zero

private lemma duhamelWeightOp_null_split {a R T : ℝ} (hR : 0 ≤ R) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hv_nn : ∀ s ∈ Icc 0 T, ∀ y : ℝ, 0 ≤ v s y)
    (hv_supp : ∀ s ∈ Icc 0 T, ∀ y : ℝ, s + R ≤ |y| → v s y = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ≤ t + R) :
    (t + x ≤ R →
      duhamelWeightOp a v t x =
        (4 : ℝ)⁻¹ * ∫ β in (-(t + x))..(t - x), ∫ α in (-β)..(t + x),
          nullKernel a T v α β) ∧
    (R < t + x → t - x ≤ R →
      duhamelWeightOp a v t x ≤
        (4 : ℝ)⁻¹ * ((∫ β in (-R)..R, ∫ α in (-β)..R, nullKernel a T v α β) +
          (∫ β in (-R)..R, ∫ α in R..(t + x), nullKernel a T v α β))) ∧
    (R < t + x → R < t - x →
      duhamelWeightOp a v t x ≤
        (4 : ℝ)⁻¹ * ((∫ β in (-R)..R, ∫ α in (-β)..R, nullKernel a T v α β) +
          (∫ β in (-R)..R, ∫ α in R..(t + x), nullKernel a T v α β) +
          (∫ β in R..(t - x), ∫ α in (-R)..R, nullKernel a T v α β) +
          (∫ β in R..(t - x), ∫ α in R..(t + x), nullKernel a T v α β))) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hG : Continuous (Function.uncurry (nullKernel a T v)) := continuous_nullKernel hv_cont hT
  have hG_slice : ∀ β : ℝ, Continuous (fun α ↦ nullKernel a T v α β) :=
    fun β ↦ hG.comp (continuous_id.prodMk continuous_const)
  have hv_t : ContinuousOn (Function.uncurry v) (Icc 0 t ×ˢ univ) :=
    hv_cont.mono fun q hq ↦ ⟨⟨hq.1.1, hq.1.2.trans ht.2⟩, hq.2⟩
  have heq : duhamelWeightOp a v t x =
      (4 : ℝ)⁻¹ * ∫ β in (-(t + x))..(t - x), ∫ α in (-β)..(t + x), nullKernel a T v α β := by
    rw [duhamelWeightOp_eq_nullIntegral ht.1 x hv_t]
    congr 1
    refine intervalIntegral.integral_congr fun β hβ ↦ ?_
    rw [uIcc_of_le (by linarith [ht.1])] at hβ
    refine intervalIntegral.integral_congr fun α hα ↦ ?_
    rw [uIcc_of_le (by linarith [hβ.1])] at hα
    dsimp only [nullKernel]
    rw [max_eq_left (by linarith [hα.1]), min_eq_left (by linarith [hβ.2, hα.2, ht.2])]
  have hbeta_R_zero : R < t + x →
      (∫ β in (-(t + x))..(-R), ∫ α in (-β)..(t + x), nullKernel a T v α β) = 0 := by
    intro hR_lt
    refine intervalIntegral_eq_zero_of_forall fun β hβ ↦ ?_
    rw [uIcc_of_le (by linarith [hR_lt])] at hβ
    refine intervalIntegral_eq_zero_of_forall fun α hα ↦ ?_
    rw [uIcc_of_le (by linarith [hβ.1])] at hα
    have hs_mem : (α + β) / 2 ∈ Icc 0 T :=
      ⟨by linarith [hα.1], by linarith [hα.2, hβ.2, ht.2, hx]⟩
    have hy_ge : (α + β) / 2 + R ≤ |(α - β) / 2| :=
      le_trans (by linarith [hβ.2]) (le_abs_self _)
    dsimp only [nullKernel]
    rw [max_eq_left hs_mem.1, min_eq_left hs_mem.2, hv_supp _ hs_mem _ hy_ge, zero_div]
  have hsplit_main : R < t + x →
      (∫ β in (-(t + x))..(t - x), ∫ α in (-β)..(t + x), nullKernel a T v α β) =
        ∫ β in (-R)..(t - x), ∫ α in (-β)..(t + x), nullKernel a T v α β := by
    intro hR_lt
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_nullKernel_const hv_cont hT (t + x) (-(t + x)) (-R))
      (intervalIntegrable_nullKernel_const hv_cont hT (t + x) (-R) (t - x)),
      hbeta_R_zero hR_lt, zero_add]
  have hstrip_mid : R < t + x → ∀ {b : ℝ}, -R ≤ b → b ≤ R →
      (∫ β in (-R)..b, ∫ α in (-β)..(t + x), nullKernel a T v α β) ≤
        (∫ β in (-R)..R, ∫ α in (-β)..R, nullKernel a T v α β) +
          (∫ β in (-R)..R, ∫ α in R..(t + x), nullKernel a T v α β) := by
    intro hR_lt b hb1 hb2
    have hsplit_alpha : ∀ β ∈ Icc (-R) R,
        (∫ α in (-β)..(t + x), nullKernel a T v α β) =
          (∫ α in (-β)..R, nullKernel a T v α β) +
            (∫ α in R..(t + x), nullKernel a T v α β) := fun β _ ↦
      (intervalIntegral.integral_add_adjacent_intervals
        ((hG_slice β).intervalIntegrable (-β) R)
        ((hG_slice β).intervalIntegrable R (t + x))).symm
    have hle_b : (∫ β in (-R)..b, ∫ α in (-β)..(t + x), nullKernel a T v α β) ≤
        ∫ β in (-R)..R, ∫ α in (-β)..(t + x), nullKernel a T v α β := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_nullKernel_const hv_cont hT (t + x) (-R) b)
        (intervalIntegrable_nullKernel_const hv_cont hT (t + x) b R)]
      have hrem : 0 ≤ ∫ β in b..R, ∫ α in (-β)..(t + x), nullKernel a T v α β :=
        intervalIntegral.integral_nonneg hb2 fun β hβ ↦
          intervalIntegral.integral_nonneg (by linarith [hb1, hβ.1, hR_lt]) fun α _ ↦
            nullKernel_nonneg hT hv_nn α β
      linarith
    have heq_sum : (∫ β in (-R)..R, ∫ α in (-β)..(t + x), nullKernel a T v α β) =
        (∫ β in (-R)..R, ∫ α in (-β)..R, nullKernel a T v α β) +
          (∫ β in (-R)..R, ∫ α in R..(t + x), nullKernel a T v α β) := by
      rw [← intervalIntegral.integral_add
        (intervalIntegrable_nullKernel_const hv_cont hT R (-R) R)
        (intervalIntegrable_nullKernel_rect hv_cont hT R (t + x) (-R) R)]
      refine intervalIntegral.integral_congr fun β hβ ↦ ?_
      rw [uIcc_of_le (by linarith [hb1, hb2])] at hβ
      exact hsplit_alpha β hβ
    exact hle_b.trans_eq heq_sum
  refine ⟨fun _ ↦ heq, fun hR_lt htx_le ↦ ?_, fun hR_lt hR_tx ↦ ?_⟩
  · rw [heq, hsplit_main hR_lt]
    exact mul_le_mul_of_nonneg_left (hstrip_mid hR_lt (by linarith) htx_le) (by positivity)
  · rw [heq, hsplit_main hR_lt, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_nullKernel_const hv_cont hT (t + x) (-R) R)
      (intervalIntegrable_nullKernel_const hv_cont hT (t + x) R (t - x))]
    have hupper : (∫ β in R..(t - x), ∫ α in (-β)..(t + x), nullKernel a T v α β) =
        (∫ β in R..(t - x), ∫ α in (-R)..R, nullKernel a T v α β) +
          (∫ β in R..(t - x), ∫ α in R..(t + x), nullKernel a T v α β) := by
      rw [← intervalIntegral.integral_add
        (intervalIntegrable_nullKernel_rect hv_cont hT (-R) R R (t - x))
        (intervalIntegrable_nullKernel_rect hv_cont hT R (t + x) R (t - x))]
      refine intervalIntegral.integral_congr fun β hβ ↦ ?_
      rw [uIcc_of_le hR_tx.le] at hβ
      have h1 : (∫ α in (-β)..(-R), nullKernel a T v α β) = 0 := by
        refine intervalIntegral_eq_zero_of_forall fun α hα ↦ ?_
        rw [uIcc_of_le (by linarith [hβ.1])] at hα
        have hs_mem : (α + β) / 2 ∈ Icc 0 T :=
          ⟨by linarith [hα.1], by linarith [hα.2, hβ.2, ht.2, hR_lt, hR]⟩
        have hy_ge : (α + β) / 2 + R ≤ |(α - β) / 2| :=
          le_trans (by linarith [hα.2]) (neg_le_abs _)
        dsimp only [nullKernel]
        rw [max_eq_left hs_mem.1, min_eq_left hs_mem.2, hv_supp _ hs_mem _ hy_ge, zero_div]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hG_slice β).intervalIntegrable (-β) (-R))
        ((hG_slice β).intervalIntegrable (-R) (t + x)), h1, zero_add,
        ← intervalIntegral.integral_add_adjacent_intervals
        ((hG_slice β).intervalIntegrable (-R) R)
        ((hG_slice β).intervalIntegrable R (t + x))]
    have hmid1 := hstrip_mid hR_lt (by linarith [hR]) le_rfl
    have hsum := add_le_add_right hmid1
      (∫ β in R..(t - x), ∫ α in (-R)..R, nullKernel a T v α β +
        ∫ β in R..(t - x), ∫ α in R..(t + x), nullKernel a T v α β)
    rw [hupper]
    have h4 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 4⁻¹)
    linarith

/-! ### Power-growth gauge `dPow` and estimates on the four null regions -/

private def dPow (a R T q : ℝ) : ℝ :=
  if a < 0 then (T + 2 * R) ^ (-q * a)
  else if a = 0 then (Real.log (T + 3 * R)) ^ q
  else 1

private lemma dPow_of_lt {a : ℝ} (ha : a < 0) (R T q : ℝ) :
    dPow a R T q = (T + 2 * R) ^ (-q * a) := by
  simp [dPow, ha]

private lemma dPow_of_zero {a : ℝ} (ha : a = 0) (R T q : ℝ) :
    dPow a R T q = (Real.log (T + 3 * R)) ^ q := by
  simp [dPow, ha]

private lemma dPow_of_gt {a : ℝ} (ha : 0 < a) (R T q : ℝ) :
    dPow a R T q = 1 := by
  simp [dPow, not_lt_of_gt ha, ha.ne']

private lemma one_le_dPow {a R T q : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) (hq : 0 ≤ q) :
    1 ≤ dPow a R T q := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [dPow_of_lt ha]; exact Real.one_le_rpow (by linarith) (by nlinarith [hq, ha])
  · rw [dPow_of_zero rfl]; exact Real.one_le_rpow (one_le_log_add_three_mul hR hT) hq
  · rw [dPow_of_gt ha]

private lemma dPow_zero_right (a R T : ℝ) : dPow a R T 0 = 1 := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [dPow_of_lt ha, neg_zero, zero_mul, Real.rpow_zero]
  · rw [dPow_of_zero rfl, Real.rpow_zero]
  · rw [dPow_of_gt ha]

private lemma dPow_one_right (a R T : ℝ) : dPow a R T 1 = factorD a R T := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [dPow_of_lt ha, factorD_of_lt ha]; simp
  · rw [dPow_of_zero rfl, factorD_of_zero rfl, Real.rpow_one]
  · rw [dPow_of_gt ha, factorD_of_gt ha]

private lemma dPow_le_factorE {p a R T : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) :
    dPow a R T p ≤ factorE p a R T := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [dPow_of_lt ha, factorE_of_lt ha]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  · rw [dPow_of_zero rfl, factorE_of_zero rfl]
    have hlog_nn : 0 ≤ (Real.log (T + 3 * R)) ^ p :=
      Real.rpow_nonneg (zero_le_one.trans (one_le_log_add_three_mul hR hT)) _
    nlinarith
  · rw [dPow_of_gt ha, factorE_of_gt ha]; linarith

private lemma nullKernel_le_spatial_bound {a R T A q : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T)
    (hA : 0 ≤ A) (hq : 0 ≤ q) {v : ℝ → ℝ → ℝ}
    (hv_supp : ∀ s ∈ Icc 0 T, ∀ y : ℝ, s + R ≤ |y| → v s y = 0)
    (hv_bound : ∀ s ∈ Icc 0 T, ∀ y : ℝ, |y| ≤ s + R →
      v s y ≤ A * (weightFn a R s |y|)⁻¹ ^ q)
    {α β : ℝ} (hαβ : 0 ≤ α + β) :
    nullKernel a T v α β ≤
      A * (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) *
        (weightFn a R (max α β) 0)⁻¹ ^ q * (1 + |α - β| / 2) ^ (-(1 + a)) := by
  let s' : ℝ := min (max ((α + β) / 2) 0) T
  let y : ℝ := (α - β) / 2
  have hs'_mem : s' ∈ Icc 0 T := ⟨le_min (le_max_right _ _) hT, min_le_right _ _⟩
  have hs'_le : s' ≤ (α + β) / 2 := (min_le_left _ _).trans (le_of_eq (max_eq_left (by linarith)))
  have hsum_le : s' + |y| ≤ max α β + 0 := by
    have hmax : (α + β) / 2 + |(α - β) / 2| = max α β := by
      rcases le_total α β with h | h
      · rw [abs_of_nonpos (by linarith), max_eq_right h]; ring
      · rw [abs_of_nonneg (by linarith), max_eq_left h]; ring
    linarith
  have hmax_nn : 0 ≤ max α β := by
    rcases le_total α β with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hw_max_nn : 0 ≤ (weightFn a R (max α β) 0)⁻¹ ^ q :=
    Real.rpow_nonneg (inv_nonneg.mpr (weightFn_pos (a := a) hR hmax_nn le_rfl).le) _
  have hv_le : v s' y ≤ A * (weightFn a R (max α β) 0)⁻¹ ^ q := by
    by_cases hy : |y| ≤ s' + R
    · have hw_mono : (weightFn a R s' |y|)⁻¹ ≤ (weightFn a R (max α β) 0)⁻¹ :=
        inv_weightFn_mono_sum hR hs'_mem.1 (abs_nonneg y) hmax_nn le_rfl hsum_le
      have hpow : (weightFn a R s' |y|)⁻¹ ^ q ≤ (weightFn a R (max α β) 0)⁻¹ ^ q :=
        Real.rpow_le_rpow (inv_nonneg.mpr (weightFn_pos hR hs'_mem.1 (abs_nonneg y)).le)
          hw_mono hq
      exact (hv_bound s' hs'_mem y hy).trans (mul_le_mul_of_nonneg_left hpow hA)
    · push Not at hy
      rw [hv_supp s' hs'_mem y hy.le]
      exact mul_nonneg hA hw_max_nn
  have hsp : ((1 + y ^ 2) ^ ((1 + a) / 2))⁻¹ ≤
      (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) * (1 + |α - β| / 2) ^ (-(1 + a)) := by
    calc ((1 + y ^ 2) ^ ((1 + a) / 2))⁻¹
        = spatialWeight a y := (spatialWeight_def a y).symm
      _ ≤ (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) / (1 + |y|) ^ (1 + a) :=
          spatialWeight_le_rpow_one_add_abs a y
      _ = (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) * (1 + |α - β| / 2) ^ (-(1 + a)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity)]; simp [y, abs_div]
  dsimp only [nullKernel]
  rw [div_eq_mul_inv]
  have hsp' := mul_le_mul hv_le hsp (by positivity) (mul_nonneg hA hw_max_nn)
  exact hsp'.trans_eq (by ring)

private def boxConst (a R q : ℝ) : ℝ :=
  R ^ 2 * ((weightFn a R R 0)⁻¹ ^ q *
    ((Real.sqrt 2) ^ max (0 : ℝ) (1 + a) * max 1 ((1 + R) ^ (-(1 + a)))))

private lemma boxConst_pos {a R : ℝ} (hR : 1 ≤ R) (q : ℝ) : 0 < boxConst a R q := by
  dsimp only [boxConst]
  have hw := inv_pos.mpr (weightFn_pos (a := a) hR (by linarith : 0 ≤ R) le_rfl)
  have hs := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr zero_lt_two) (max (0 : ℝ) (1 + a))
  have hm : 0 < max 1 ((1 + R) ^ (-(1 + a))) := zero_lt_one.trans_le (le_max_left _ _)
  positivity

private lemma nullKernel_box_le {a R T A q : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T)
    (hA : 0 ≤ A) (hq : 0 ≤ q) {v : ℝ → ℝ → ℝ}
    (hv_supp : ∀ s ∈ Icc 0 T, ∀ y : ℝ, s + R ≤ |y| → v s y = 0)
    (hv_bound : ∀ s ∈ Icc 0 T, ∀ y : ℝ, |y| ≤ s + R →
      v s y ≤ A * (weightFn a R s |y|)⁻¹ ^ q)
    {α β : ℝ} (hαβ : 0 ≤ α + β) (hα : α ∈ Icc (-R) R) (hβ : β ∈ Icc (-R) R) :
    nullKernel a T v α β ≤
      A * ((weightFn a R R 0)⁻¹ ^ q *
        ((Real.sqrt 2) ^ max (0 : ℝ) (1 + a) * max 1 ((1 + R) ^ (-(1 + a))))) := by
  have hk := nullKernel_le_spatial_bound hR hT hA hq hv_supp hv_bound hαβ
  have hmax_le : max α β ≤ R := max_le hα.2 hβ.2
  have hmax_nn : 0 ≤ max α β := by
    rcases le_total α β with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hw_le : (weightFn a R (max α β) 0)⁻¹ ^ q ≤ (weightFn a R R 0)⁻¹ ^ q :=
    Real.rpow_le_rpow (inv_nonneg.mpr (weightFn_pos hR hmax_nn le_rfl).le)
      (inv_weightFn_mono_sum hR hmax_nn le_rfl (by linarith) le_rfl (by linarith)) hq
  have hy_abs : |α - β| / 2 ≤ R := by
    rw [div_le_iff₀ (by positivity), abs_le]; constructor <;> linarith [hα.1, hα.2, hβ.1, hβ.2]
  have hsp_le : (1 + |α - β| / 2) ^ (-(1 + a)) ≤ max 1 ((1 + R) ^ (-(1 + a))) := by
    rcases le_or_gt (-(1 + a)) 0 with hexp | hexp
    · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg (α - β)]) hexp).trans
        (le_max_left _ _)
    · exact (Real.rpow_le_rpow (by positivity) (by linarith) hexp.le).trans (le_max_right _ _)
  have hs2_nn : 0 ≤ (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) :=
    Real.rpow_nonneg (Real.sqrt_nonneg 2) _
  have hw_R_nn : 0 ≤ (weightFn a R R 0)⁻¹ ^ q :=
    Real.rpow_nonneg (inv_nonneg.mpr (weightFn_pos (a := a) hR (by linarith) le_rfl).le) _
  have h1 : A * (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) * (weightFn a R (max α β) 0)⁻¹ ^ q ≤
      A * (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) * (weightFn a R R 0)⁻¹ ^ q :=
    mul_le_mul_of_nonneg_left hw_le (mul_nonneg hA hs2_nn)
  have h2 := mul_le_mul h1 hsp_le (Real.rpow_nonneg (by positivity) _)
    (mul_nonneg (mul_nonneg hA hs2_nn) hw_R_nn)
  refine hk.trans (h2.trans_eq ?_)
  ring

private lemma box_integral_le {a R T A q : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T)
    (hA : 0 ≤ A) (hq : 0 ≤ q) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hv_supp : ∀ s ∈ Icc 0 T, ∀ y : ℝ, s + R ≤ |y| → v s y = 0)
    (hv_bound : ∀ s ∈ Icc 0 T, ∀ y : ℝ, |y| ≤ s + R →
      v s y ≤ A * (weightFn a R s |y|)⁻¹ ^ q)
    {b₁ b₂ c : ℝ} (hb₁ : -R ≤ b₁) (hb : b₁ ≤ b₂) (hb₂ : b₂ ≤ R) (hc : c ≤ R)
    (hcb : ∀ β ∈ Icc b₁ b₂, -β ≤ c) :
    (4 : ℝ)⁻¹ * ∫ β in b₁..b₂, ∫ α in (-β)..c, nullKernel a T v α β ≤
      boxConst a R q * A := by
  let M₀ : ℝ := A * ((weightFn a R R 0)⁻¹ ^ q *
    ((Real.sqrt 2) ^ max (0 : ℝ) (1 + a) * max 1 ((1 + R) ^ (-(1 + a)))))
  have hw_R_nn : 0 ≤ (weightFn a R R 0)⁻¹ ^ q :=
    Real.rpow_nonneg (inv_nonneg.mpr (weightFn_pos (a := a) hR (by linarith) le_rfl).le) _
  have hs2_nn : 0 ≤ (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) :=
    Real.rpow_nonneg (Real.sqrt_nonneg 2) _
  have hm_nn : 0 ≤ max (1 : ℝ) ((1 + R) ^ (-(1 + a))) := zero_le_one.trans (le_max_left _ _)
  have hM₀ : 0 ≤ M₀ := mul_nonneg hA (mul_nonneg hw_R_nn (mul_nonneg hs2_nn hm_nn))
  have hG := continuous_nullKernel (a := a) hv_cont hT
  have hinner : ∀ β ∈ Icc b₁ b₂,
      (∫ α in (-β)..c, nullKernel a T v α β) ≤ (2 * R) * M₀ := fun β hβ ↦ by
    have hc_mem : -β ≤ c := hcb β hβ
    have hle : ∀ α ∈ Icc (-β) c, nullKernel a T v α β ≤ M₀ := fun α hα ↦
      nullKernel_box_le hR hT hA hq hv_supp hv_bound (by linarith [hα.1])
        ⟨by linarith [hβ.2, hb₂, hα.1], hα.2.trans hc⟩
        ⟨hb₁.trans hβ.1, hβ.2.trans hb₂⟩
    have hint := intervalIntegral.integral_mono_on hc_mem
      ((hG.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume)) hle
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    have hlen : c - -β ≤ 2 * R := by linarith [hβ.2.trans hb₂, hc]
    exact hint.trans (mul_le_mul_of_nonneg_right hlen hM₀)
  have houter : (∫ β in b₁..b₂, ∫ α in (-β)..c, nullKernel a T v α β) ≤
      (2 * R) * ((2 * R) * M₀) := by
    have hint := intervalIntegral.integral_mono_on hb
      (intervalIntegrable_nullKernel_const hv_cont hT c b₁ b₂)
      intervalIntegrable_const hinner
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    have hlen : b₂ - b₁ ≤ 2 * R := by linarith
    exact hint.trans (mul_le_mul_of_nonneg_right hlen (mul_nonneg (by positivity) hM₀))
  calc (4 : ℝ)⁻¹ * ∫ β in b₁..b₂, ∫ α in (-β)..c, nullKernel a T v α β
      ≤ (4 : ℝ)⁻¹ * ((2 * R) * ((2 * R) * M₀)) := mul_le_mul_of_nonneg_left houter (by positivity)
    _ = boxConst a R q * A := by dsimp only [boxConst, M₀]; ring

private def stripConst (a R q : ℝ) : ℝ :=
  if a < 0 then 2 ^ (-q * a) * R * (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) / (-a)
  else if a = 0 then 2 ^ q * R * (Real.sqrt 2) ^ max (0 : ℝ) (1 + a)
  else R * (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) / a

private lemma stripConst_of_lt {a : ℝ} (ha : a < 0) (R q : ℝ) :
    stripConst a R q = 2 ^ (-q * a) * R * (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) / (-a) := by
  simp [stripConst, ha]

private lemma stripConst_of_zero {a : ℝ} (ha : a = 0) (R q : ℝ) :
    stripConst a R q = 2 ^ q * R * (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) := by
  simp [stripConst, ha]

private lemma stripConst_of_gt {a : ℝ} (ha : 0 < a) (R q : ℝ) :
    stripConst a R q = R * (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) / a := by
  simp [stripConst, not_lt_of_gt ha, ha.ne']

private lemma stripConst_pos {a R : ℝ} (hR : 1 ≤ R) (q : ℝ) : 0 < stripConst a R q := by
  have hs2 : 0 < (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) :=
    Real.rpow_pos_of_pos (Real.sqrt_pos.mpr zero_lt_two) _
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [stripConst_of_lt ha]; exact div_pos (by positivity) (neg_pos.mpr ha)
  · rw [stripConst_of_zero rfl]; positivity
  · rw [stripConst_of_gt ha]; positivity

private lemma integral_rect_le_of_inner_le {a T : ℝ} {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ)) (hT : 0 ≤ T)
    {a₁ a₂ b₁ b₂ C : ℝ} (hb : b₁ ≤ b₂)
    (hinner : ∀ β ∈ Icc b₁ b₂, (∫ α in a₁..a₂, nullKernel a T v α β) ≤ C) :
    (∫ β in b₁..b₂, ∫ α in a₁..a₂, nullKernel a T v α β) ≤ (b₂ - b₁) * C := by
  have hint := intervalIntegral.integral_mono_on hb
    (intervalIntegrable_nullKernel_rect hv_cont hT a₁ a₂ b₁ b₂)
    intervalIntegrable_const hinner
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  exact hint

private lemma weightFn_mul_null_of_lt {a R T t x q A M_len B : ℝ} (ha : a < 0)
    (hR : 1 ≤ R) (hT : 0 ≤ T) (hq : 0 ≤ q) (hA : 0 ≤ A) (ht : t ∈ Icc 0 T) (hx0 : 0 ≤ x)
    (hM_len : 0 ≤ M_len) (hB0 : 0 < B) (hB : B ≤ 2 * (T + 2 * R)) {L : ℝ}
    (hL : L ≤ M_len * (A * (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) * B ^ (-q * a) *
      ((2 / (-a)) * (t + x + 3 * R) ^ (-a)))) :
    weightFn a R t x * ((4 : ℝ)⁻¹ * L) ≤
      (M_len / 2) * (2 ^ (-q * a) * (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) / (-a)) * A *
        (T + 2 * R) ^ (-q * a) := by
  let K : ℝ := (Real.sqrt 2) ^ max (0 : ℝ) (1 + a)
  have hK : 0 ≤ K := Real.rpow_nonneg (Real.sqrt_nonneg 2) _
  have hbase : 0 < t + x + 3 * R := by linarith [ht.1, hx0, hR]
  have hcancel : (t + x + 3 * R) ^ a * (t + x + 3 * R) ^ (-a) = 1 := by
    rw [← Real.rpow_add hbase, add_neg_cancel, Real.rpow_zero]
  have hpow_T := rpow_neg_mul_le_two_mul ha hR hT hq hB0 hB
  rw [weightFn_of_lt ha]
  have hmul : (t + x + 3 * R) ^ a * ((4 : ℝ)⁻¹ * L) ≤
      (t + x + 3 * R) ^ a * ((4 : ℝ)⁻¹ * (M_len * (A * K * B ^ (-q * a) *
        ((2 / (-a)) * (t + x + 3 * R) ^ (-a))))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL (by positivity))
      (Real.rpow_nonneg hbase.le a)
  refine hmul.trans ?_
  have hre : (t + x + 3 * R) ^ a * ((4 : ℝ)⁻¹ * (M_len * (A * K * B ^ (-q * a) *
        ((2 / (-a)) * (t + x + 3 * R) ^ (-a))))) =
      ((t + x + 3 * R) ^ a * (t + x + 3 * R) ^ (-a)) *
        (((M_len / 2) * K / (-a)) * A * B ^ (-q * a)) := by ring
  rw [hre, hcancel, one_mul]
  have hna : 0 ≤ (M_len / 2) * K / (-a) * A :=
    mul_nonneg (div_nonneg (mul_nonneg (by linarith) hK) (by linarith : 0 ≤ -a)) hA
  exact (mul_le_mul_of_nonneg_left hpow_T hna).trans_eq (by dsimp only [K]; ring)

private lemma weightFn_mul_null_of_zero {R T t x q A M_len B : ℝ} (hR : 1 ≤ R)
    (hT : 0 ≤ T) (hq : 0 ≤ q) (hA : 0 ≤ A) (ht : t ∈ Icc 0 T) (hx0 : 0 ≤ x)
    (hM_len : 0 ≤ M_len) (hB0 : 1 ≤ B) (hB : B ≤ 2 * (T + 3 * R)) {L : ℝ}
    (hL : L ≤ M_len * (A * (Real.sqrt 2) ^ max (0 : ℝ) (1 + (0 : ℝ)) *
      (Real.log B) ^ q * (2 * Real.log (t + x + 3 * R)))) :
    weightFn 0 R t x * ((4 : ℝ)⁻¹ * L) ≤
      (M_len / 2) * (2 ^ q * (Real.sqrt 2) ^ max (0 : ℝ) (1 + (0 : ℝ))) * A *
        (Real.log (T + 3 * R)) ^ q := by
  let K : ℝ := (Real.sqrt 2) ^ max (0 : ℝ) (1 + (0 : ℝ))
  have hK : 0 ≤ K := Real.rpow_nonneg (Real.sqrt_nonneg 2) _
  have htx_nn : 0 ≤ t + x := by linarith [ht.1, hx0]
  have hlog_pos : 0 < Real.log (t + x + 3 * R) :=
    lt_of_lt_of_le zero_lt_one (one_le_log_add_three_mul hR htx_nn)
  have hcancel : (Real.log (t + x + 3 * R))⁻¹ * Real.log (t + x + 3 * R) = 1 :=
    inv_mul_cancel₀ hlog_pos.ne'
  have hlog_T : Real.log B ≤ 2 * Real.log (T + 3 * R) := by
    have h2 : (2 : ℝ) ≤ T + 3 * R := by linarith
    calc Real.log B ≤ Real.log ((T + 3 * R) ^ 2) :=
          Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * Real.log (T + 3 * R) := by rw [Real.log_pow]; norm_num
  have hpow_T : (Real.log B) ^ q ≤ 2 ^ q * (Real.log (T + 3 * R)) ^ q := by
    rw [← Real.mul_rpow (by positivity) (zero_le_one.trans (one_le_log_add_three_mul hR hT))]
    exact Real.rpow_le_rpow (Real.log_nonneg hB0) hlog_T hq
  rw [weightFn_of_zero rfl]
  have hmul : (Real.log (t + x + 3 * R))⁻¹ * ((4 : ℝ)⁻¹ * L) ≤
      (Real.log (t + x + 3 * R))⁻¹ * ((4 : ℝ)⁻¹ * (M_len * (A * K *
        (Real.log B) ^ q * (2 * Real.log (t + x + 3 * R))))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL (by positivity))
      (inv_nonneg.mpr hlog_pos.le)
  refine hmul.trans ?_
  have hre : (Real.log (t + x + 3 * R))⁻¹ * ((4 : ℝ)⁻¹ * (M_len * (A * K *
        (Real.log B) ^ q * (2 * Real.log (t + x + 3 * R))))) =
      ((Real.log (t + x + 3 * R))⁻¹ * Real.log (t + x + 3 * R)) *
        ((M_len / 2) * K * A * (Real.log B) ^ q) := by ring
  rw [hre, hcancel, one_mul]
  have hKA : 0 ≤ (M_len / 2) * K * A := mul_nonneg (mul_nonneg (by linarith) hK) hA
  exact (mul_le_mul_of_nonneg_left hpow_T hKA).trans_eq (by dsimp only [K]; ring)

private lemma strip1_integral_le {a R T A q t x : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T)
    (hA : 0 ≤ A) (hq : 0 ≤ q) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hv_supp : ∀ s ∈ Icc 0 T, ∀ y : ℝ, s + R ≤ |y| → v s y = 0)
    (hv_bound : ∀ s ∈ Icc 0 T, ∀ y : ℝ, |y| ≤ s + R →
      v s y ≤ A * (weightFn a R s |y|)⁻¹ ^ q)
    (ht : t ∈ Icc 0 T) (hx0 : 0 ≤ x) (hx : x ≤ t + R) (hR_lt : R < t + x) :
    weightFn a R t x *
        ((4 : ℝ)⁻¹ * ∫ β in (-R)..R, ∫ α in R..(t + x), nullKernel a T v α β) ≤
      stripConst a R q * A * dPow a R T q := by
  have hG := continuous_nullKernel (a := a) hv_cont hT
  let K_a : ℝ := (Real.sqrt 2) ^ max (0 : ℝ) (1 + a)
  have hKa : 0 ≤ K_a := Real.rpow_nonneg (Real.sqrt_nonneg 2) _
  have htx_nn : 0 ≤ t + x := by linarith [ht.1, hx0]
  have hw_tx_nn : 0 ≤ (weightFn a R (t + x) 0)⁻¹ ^ q :=
    Real.rpow_nonneg (inv_nonneg.mpr (weightFn_pos (a := a) hR htx_nn le_rfl).le) _
  have hinner_base : ∀ β ∈ Icc (-R) R,
      (∫ α in R..(t + x), nullKernel a T v α β) ≤
        A * K_a * (weightFn a R (t + x) 0)⁻¹ ^ q *
          ∫ α in R..(t + x), (1 + (α - β) / 2) ^ (-(1 + a)) := fun β hβ ↦ by
    have hpt : ∀ α ∈ Icc R (t + x),
        nullKernel a T v α β ≤
          A * K_a * (weightFn a R (t + x) 0)⁻¹ ^ q * (1 + (α - β) / 2) ^ (-(1 + a)) := by
      intro α hα
      have hk := nullKernel_le_spatial_bound (α := α) (β := β)
        hR hT hA hq hv_supp hv_bound (by linarith [hβ.1, hα.1])
      have hα_nn : 0 ≤ α := (by linarith [hR] : 0 ≤ R).trans hα.1
      have hw_le : (weightFn a R (max α β) 0)⁻¹ ^ q ≤ (weightFn a R (t + x) 0)⁻¹ ^ q := by
        rw [max_eq_left (hβ.2.trans hα.1)]
        exact Real.rpow_le_rpow (inv_nonneg.mpr (weightFn_pos hR hα_nn le_rfl).le)
          (inv_weightFn_mono_sum hR hα_nn le_rfl htx_nn le_rfl (by linarith [hα.2])) hq
      have h1 : A * K_a * (weightFn a R (max α β) 0)⁻¹ ^ q ≤
          A * K_a * (weightFn a R (t + x) 0)⁻¹ ^ q :=
        mul_le_mul_of_nonneg_left hw_le (mul_nonneg hA hKa)
      have h2 : A * K_a * (weightFn a R (max α β) 0)⁻¹ ^ q * (1 + |α - β| / 2) ^ (-(1 + a)) ≤
          A * K_a * (weightFn a R (t + x) 0)⁻¹ ^ q * (1 + |α - β| / 2) ^ (-(1 + a)) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by positivity) _)
      rw [abs_of_nonneg (by linarith [hβ.2, hα.1])] at hk h2
      exact hk.trans h2
    have hpos_b : ∀ α ∈ Icc R (t + x), 0 < 1 + (α - β) / 2 := fun _ hα ↦ by linarith [hα.1, hβ.2]
    have hc_base : ContinuousOn (fun α ↦ (1 + (α - β) / 2) ^ (-(1 + a))) (Icc R (t + x)) :=
      (by fun_prop : ContinuousOn (fun α ↦ 1 + (α - β) / 2) (Icc R (t + x))).rpow_const
        fun α hα ↦ Or.inl (hpos_b α hα).ne'
    have hcm : ContinuousOn
        (fun α ↦ (A * K_a * (weightFn a R (t + x) 0)⁻¹ ^ q) *
          (1 + (α - β) / 2) ^ (-(1 + a))) (Icc R (t + x)) :=
      continuousOn_const.mul hc_base
    have hint := intervalIntegral.integral_mono_on hR_lt.le
      ((hG.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      (hcm.intervalIntegrable_of_Icc (μ := volume) hR_lt.le) hpt
    rw [intervalIntegral.integral_const_mul] at hint
    exact hint
  have hbm : ∀ β ∈ Icc (-R) R, 1 + (t + x - β) / 2 ≤ t + x + 3 * R := fun β hβ ↦ by
    linarith [hβ.1, hR, ht.1, hx0]
  have hconst_nn : 0 ≤ A * K_a * (weightFn a R (t + x) 0)⁻¹ ^ q :=
    mul_nonneg (mul_nonneg hA hKa) hw_tx_nn
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hL := integral_rect_le_of_inner_le hv_cont hT (a₁ := R) (a₂ := t + x) (b₁ := -R)
        (b₂ := R) (by linarith) fun β hβ ↦ by
      have h1 := (hinner_base β hβ).trans (mul_le_mul_of_nonneg_left
        (integral_one_add_sub_div_two_rpow_of_lt ha β R (t + x) (t + x + 3 * R)
          hβ.2 hR_lt.le (hbm β hβ)) hconst_nn)
      have hbase : 0 ≤ t + x + 3 * R := by linarith [ht.1, hx0, hR]
      rw [weightFn_of_lt ha, add_zero, ← Real.rpow_neg hbase, ← Real.rpow_mul hbase,
        mul_comm (-a) q, show q * -a = -q * a by ring] at h1
      exact h1
    rw [show R - -R = 2 * R by ring] at hL
    have hW := weightFn_mul_null_of_lt ha hR hT hq hA ht hx0 (by linarith : 0 ≤ 2 * R)
      (by linarith [ht.1, hx0, hR]) (by linarith [ht.2, hx]) hL
    rw [stripConst_of_lt ha, dPow_of_lt ha]
    exact hW.trans_eq (by ring)
  · have hL := integral_rect_le_of_inner_le hv_cont hT (a₁ := R) (a₂ := t + x) (b₁ := -R)
        (b₂ := R) (by linarith) fun β hβ ↦ by
      have h1 := (hinner_base β hβ).trans (mul_le_mul_of_nonneg_left
        (integral_one_add_sub_div_two_rpow_of_zero β R (t + x) (t + x + 3 * R)
          hβ.2 hR_lt.le (hbm β hβ)) hconst_nn)
      simpa [weightFn_of_zero rfl, add_zero] using h1
    rw [show R - -R = 2 * R by ring] at hL
    have hW := weightFn_mul_null_of_zero hR hT hq hA ht hx0 (by linarith : 0 ≤ 2 * R)
      (by linarith [ht.1, hx0, hR]) (by linarith [ht.2, hx]) hL
    rw [stripConst_of_zero rfl, dPow_of_zero rfl]
    exact hW.trans_eq (by ring)
  · have hL := integral_rect_le_of_inner_le hv_cont hT (a₁ := R) (a₂ := t + x) (b₁ := -R)
        (b₂ := R) (by linarith) fun β hβ ↦ by
      have h1 := (hinner_base β hβ).trans (mul_le_mul_of_nonneg_left
        (integral_one_add_sub_div_two_rpow_of_gt ha β R (t + x) hβ.2 hR_lt.le) hconst_nn)
      simpa [weightFn_of_gt ha] using h1
    rw [show R - -R = 2 * R by ring] at hL
    rw [weightFn_of_gt ha, one_mul, stripConst_of_gt ha, dPow_of_gt ha, mul_one]
    exact (mul_le_mul_of_nonneg_left hL (by positivity)).trans_eq (by ring)

private lemma strip2_integral_le {a R T A q t x : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T)
    (hA : 0 ≤ A) (hq : 0 ≤ q) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hv_supp : ∀ s ∈ Icc 0 T, ∀ y : ℝ, s + R ≤ |y| → v s y = 0)
    (hv_bound : ∀ s ∈ Icc 0 T, ∀ y : ℝ, |y| ≤ s + R →
      v s y ≤ A * (weightFn a R s |y|)⁻¹ ^ q)
    (ht : t ∈ Icc 0 T) (hx0 : 0 ≤ x) (hR_tx : R < t - x) :
    weightFn a R t x *
        ((4 : ℝ)⁻¹ * ∫ β in R..(t - x), ∫ α in (-R)..R, nullKernel a T v α β) ≤
      stripConst a R q * A * dPow a R T q := by
  have hG := continuous_nullKernel (a := a) hv_cont hT
  let K_a : ℝ := (Real.sqrt 2) ^ max (0 : ℝ) (1 + a)
  have hKa : 0 ≤ K_a := Real.rpow_nonneg (Real.sqrt_nonneg 2) _
  let c : ℝ := if -1 ≤ a then R else -R
  have hc_le : c ≤ R := by dsimp only [c]; split_ifs <;> linarith
  have hbm : 1 + (t - x - c) / 2 ≤ t + x + 3 * R := by
    dsimp only [c]; split_ifs <;> linarith [ht.1, hx0, hR]
  have hw_T_nn : 0 ≤ (weightFn a R T 0)⁻¹ ^ q :=
    Real.rpow_nonneg (inv_nonneg.mpr (weightFn_pos (a := a) hR hT le_rfl).le) _
  have hinner_bd : ∀ β ∈ Icc R (t - x),
      (∫ α in (-R)..R, nullKernel a T v α β) ≤
        (2 * R) * (A * K_a * (weightFn a R T 0)⁻¹ ^ q * (1 + (β - c) / 2) ^ (-(1 + a))) := by
    intro β hβ
    have hpt : ∀ α ∈ Icc (-R) R,
        nullKernel a T v α β ≤
          A * K_a * (weightFn a R T 0)⁻¹ ^ q * (1 + (β - c) / 2) ^ (-(1 + a)) := by
      intro α hα
      have hk := nullKernel_le_spatial_bound (α := α) (β := β)
        hR hT hA hq hv_supp hv_bound (by linarith [hα.1, hβ.1])
      have hβ_nn : 0 ≤ β := (by linarith [hR] : 0 ≤ R).trans hβ.1
      have hw_le : (weightFn a R (max α β) 0)⁻¹ ^ q ≤ (weightFn a R T 0)⁻¹ ^ q := by
        rw [max_eq_right (hα.2.trans hβ.1)]
        exact Real.rpow_le_rpow (inv_nonneg.mpr (weightFn_pos hR hβ_nn le_rfl).le)
          (inv_weightFn_mono_sum hR hβ_nn le_rfl hT le_rfl (by linarith [hβ.2, ht.2])) hq
      have hsp : (1 + |α - β| / 2) ^ (-(1 + a)) ≤ (1 + (β - c) / 2) ^ (-(1 + a)) := by
        rw [abs_of_nonpos (by linarith [hα.2, hβ.1]), neg_sub]
        dsimp only [c]; split_ifs with ha1
        · exact Real.rpow_le_rpow_of_nonpos (by linarith [hβ.1]) (by linarith [hα.2])
            (by linarith)
        · exact Real.rpow_le_rpow (by linarith [hα.2, hβ.1]) (by linarith [hα.1]) (by linarith)
      have h1 : A * K_a * (weightFn a R (max α β) 0)⁻¹ ^ q ≤
          A * K_a * (weightFn a R T 0)⁻¹ ^ q :=
        mul_le_mul_of_nonneg_left hw_le (mul_nonneg hA hKa)
      have h2 : A * K_a * (weightFn a R (max α β) 0)⁻¹ ^ q * (1 + |α - β| / 2) ^ (-(1 + a)) ≤
          A * K_a * (weightFn a R T 0)⁻¹ ^ q * (1 + (β - c) / 2) ^ (-(1 + a)) :=
        mul_le_mul h1 hsp (Real.rpow_nonneg (by positivity) _)
          (mul_nonneg (mul_nonneg hA hKa) hw_T_nn)
      exact hk.trans h2
    have hint := intervalIntegral.integral_mono_on (by linarith)
      ((hG.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, show R - -R = 2 * R by ring] at hint
    exact hint
  have houter_base : (∫ β in R..(t - x), ∫ α in (-R)..R, nullKernel a T v α β) ≤
      (2 * R) * (A * K_a * (weightFn a R T 0)⁻¹ ^ q *
        ∫ β in R..(t - x), (1 + (β - c) / 2) ^ (-(1 + a))) := by
    have hc_pos : ∀ β ∈ Icc R (t - x), 0 < 1 + (β - c) / 2 := fun β hβ ↦ by
      linarith [hβ.1, hc_le]
    have hbc : ContinuousOn (fun β ↦ (1 + (β - c) / 2) ^ (-(1 + a))) (Icc R (t - x)) :=
      (by fun_prop : ContinuousOn (fun β ↦ 1 + (β - c) / 2) (Icc R (t - x))).rpow_const
        fun β hβ ↦ Or.inl (hc_pos β hβ).ne'
    have hcm : ContinuousOn
        (fun β ↦ (2 * R * A * K_a * (weightFn a R T 0)⁻¹ ^ q) *
          (1 + (β - c) / 2) ^ (-(1 + a))) (Icc R (t - x)) :=
      continuousOn_const.mul hbc
    have hint := intervalIntegral.integral_mono_on hR_tx.le
      (intervalIntegrable_nullKernel_rect hv_cont hT (-R) R R (t - x))
      (hcm.intervalIntegrable_of_Icc hR_tx.le)
      fun β hβ ↦ (hinner_bd β hβ).trans_eq (by ring)
    rw [intervalIntegral.integral_const_mul] at hint
    exact hint.trans_eq (by ring)
  have hpre_nn : 0 ≤ (2 * R) * (A * K_a * (weightFn a R T 0)⁻¹ ^ q) := by positivity
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hI := integral_one_add_sub_div_two_rpow_of_lt ha c R (t - x) (t + x + 3 * R)
      hc_le hR_tx.le hbm
    have hL := houter_base.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hI (mul_nonneg (mul_nonneg hA hKa) hw_T_nn))
      (by linarith : 0 ≤ 2 * R))
    have hT_pos : 0 < T + 3 * R := by linarith
    rw [weightFn_of_lt ha, add_zero, ← Real.rpow_neg hT_pos.le, ← Real.rpow_mul hT_pos.le,
      show (-a) * q = -q * a by ring] at hL
    have hW := weightFn_mul_null_of_lt ha hR hT hq hA ht hx0 (by linarith : 0 ≤ 2 * R)
      hT_pos (by linarith [ht.2, hR_tx]) (hL.trans_eq (by ring))
    rw [stripConst_of_lt ha, dPow_of_lt ha]
    exact hW.trans_eq (by ring)
  · have hI := integral_one_add_sub_div_two_rpow_of_zero c R (t - x) (t + x + 3 * R)
      hc_le hR_tx.le hbm
    have hL := houter_base.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hI (mul_nonneg (mul_nonneg hA hKa) hw_T_nn))
      (by linarith : 0 ≤ 2 * R))
    simp only [weightFn_of_zero rfl, add_zero, inv_inv] at hL
    have hW := weightFn_mul_null_of_zero (B := T + 3 * R) hR hT hq hA ht hx0
      (by linarith : 0 ≤ 2 * R) (by linarith) (by linarith) (hL.trans_eq (by ring))
    rw [stripConst_of_zero rfl, dPow_of_zero rfl]
    exact hW.trans_eq (by ring)
  · have hI := integral_one_add_sub_div_two_rpow_of_gt ha c R (t - x) hc_le hR_tx.le
    have hL := houter_base.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hI (mul_nonneg (mul_nonneg hA hKa) hw_T_nn))
      (by linarith : 0 ≤ 2 * R))
    rw [weightFn_of_gt ha, inv_one, Real.one_rpow, mul_one] at hL
    rw [weightFn_of_gt ha, one_mul, stripConst_of_gt ha, dPow_of_gt ha, mul_one]
    exact (mul_le_mul_of_nonneg_left hL (by positivity)).trans_eq (by ring)

private def interiorConst (p a : ℝ) : ℝ :=
  if a < 0 then 2 ^ (-p * a) * (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) / (-a)
  else if a = 0 then 2 ^ p * (Real.sqrt 2) ^ max (0 : ℝ) (1 + a)
  else (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) / a

private lemma interiorConst_of_lt {a : ℝ} (ha : a < 0) (p : ℝ) :
    interiorConst p a = 2 ^ (-p * a) * (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) / (-a) := by
  simp [interiorConst, ha]

private lemma interiorConst_of_zero {a : ℝ} (ha : a = 0) (p : ℝ) :
    interiorConst p a = 2 ^ p * (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) := by
  simp [interiorConst, ha]

private lemma interiorConst_of_gt {a : ℝ} (ha : 0 < a) (p : ℝ) :
    interiorConst p a = (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) / a := by
  simp [interiorConst, not_lt_of_gt ha, ha.ne']

private lemma interiorConst_pos (p a : ℝ) : 0 < interiorConst p a := by
  have hs2 : 0 < (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) :=
    Real.rpow_pos_of_pos (Real.sqrt_pos.mpr zero_lt_two) _
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [interiorConst_of_lt ha]; exact div_pos (by positivity) (neg_pos.mpr ha)
  · rw [interiorConst_of_zero rfl]; positivity
  · rw [interiorConst_of_gt ha]; positivity

private lemma strip3_inner_le {p a R T A t x β : ℝ} (hp : 0 ≤ p) (hR : 1 ≤ R) (hT : 0 ≤ T)
    (hA : 0 ≤ A) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hv_supp : ∀ s ∈ Icc 0 T, ∀ y : ℝ, s + R ≤ |y| → v s y = 0)
    (hv_bound : ∀ s ∈ Icc 0 T, ∀ y : ℝ, |y| ≤ s + R →
      v s y ≤ A * (weightFn a R s |y|)⁻¹ ^ p)
    (ht : t ∈ Icc 0 T) (hx0 : 0 ≤ x) (hβ : β ∈ Icc R (t - x)) :
    (∫ α in R..(t + x), nullKernel a T v α β) ≤
      A * (Real.sqrt 2) ^ max (0 : ℝ) (1 + a) * (weightFn a R (t + x) 0)⁻¹ ^ p *
        ((∫ u in (0 : ℝ)..(β - R), (1 + (u - 0) / 2) ^ (-(1 + a))) +
          (∫ α in β..(t + x), (1 + (α - β) / 2) ^ (-(1 + a)))) := by
  have hG := continuous_nullKernel (a := a) hv_cont hT
  let K_a : ℝ := (Real.sqrt 2) ^ max (0 : ℝ) (1 + a)
  have hKa : 0 ≤ K_a := Real.rpow_nonneg (Real.sqrt_nonneg 2) _
  have htx_nn : 0 ≤ t + x := by linarith [ht.1, hx0]
  have hpt : ∀ α ∈ Icc R (t + x),
      nullKernel a T v α β ≤
        A * K_a * (weightFn a R (t + x) 0)⁻¹ ^ p * (1 + |α - β| / 2) ^ (-(1 + a)) := by
    intro α hα
    have hk := nullKernel_le_spatial_bound (α := α) (β := β)
      hR hT hA hp hv_supp hv_bound (by linarith [hα.1, hβ.1])
    have hmax_nn : 0 ≤ max α β := le_trans (by linarith [hR]) (le_max_of_le_left hα.1)
    have hmax_le : max α β ≤ t + x := max_le hα.2 (by linarith [hβ.2, hx0])
    have hw_le : (weightFn a R (max α β) 0)⁻¹ ^ p ≤ (weightFn a R (t + x) 0)⁻¹ ^ p :=
      Real.rpow_le_rpow (inv_nonneg.mpr (weightFn_pos hR hmax_nn le_rfl).le)
        (inv_weightFn_mono_sum hR hmax_nn le_rfl htx_nn le_rfl (by linarith)) hp
    have h1 : A * K_a * (weightFn a R (max α β) 0)⁻¹ ^ p ≤
        A * K_a * (weightFn a R (t + x) 0)⁻¹ ^ p :=
      mul_le_mul_of_nonneg_left hw_le (mul_nonneg hA hKa)
    have h2 : A * K_a * (weightFn a R (max α β) 0)⁻¹ ^ p * (1 + |α - β| / 2) ^ (-(1 + a)) ≤
        A * K_a * (weightFn a R (t + x) 0)⁻¹ ^ p * (1 + |α - β| / 2) ^ (-(1 + a)) :=
      mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by positivity) _)
    exact hk.trans h2
  have hGβ : Continuous (fun α ↦ nullKernel a T v α β) :=
    hG.comp (continuous_id.prodMk continuous_const)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hGβ.intervalIntegrable R β) (hGβ.intervalIntegrable β (t + x))]
  have hc1 : ContinuousOn (fun α ↦ (1 + (β - α) / 2) ^ (-(1 + a))) (Icc R β) :=
    (by fun_prop : ContinuousOn (fun α ↦ 1 + (β - α) / 2) (Icc R β)).rpow_const
      fun α hα ↦ Or.inl (by linarith [hα.2] : 0 < 1 + (β - α) / 2).ne'
  have hc2 : ContinuousOn (fun α ↦ (1 + (α - β) / 2) ^ (-(1 + a))) (Icc β (t + x)) :=
    (by fun_prop : ContinuousOn (fun α ↦ 1 + (α - β) / 2) (Icc β (t + x))).rpow_const
      fun α hα ↦ Or.inl (by linarith [hα.1] : 0 < 1 + (α - β) / 2).ne'
  have hcm1 : ContinuousOn
      (fun α ↦ (A * K_a * (weightFn a R (t + x) 0)⁻¹ ^ p) *
        (1 + (β - α) / 2) ^ (-(1 + a))) (Icc R β) :=
    continuousOn_const.mul hc1
  have hcm2 : ContinuousOn
      (fun α ↦ (A * K_a * (weightFn a R (t + x) 0)⁻¹ ^ p) *
        (1 + (α - β) / 2) ^ (-(1 + a))) (Icc β (t + x)) :=
    continuousOn_const.mul hc2
  have hI1 := intervalIntegral.integral_mono_on hβ.1 (hGβ.intervalIntegrable R β)
    (hcm1.intervalIntegrable_of_Icc (μ := volume) hβ.1) fun α hα ↦ by
      have h := hpt α ⟨hα.1, hα.2.trans (by linarith [hβ.2, hx0])⟩
      rwa [abs_of_nonpos (by linarith [hα.2]), neg_sub] at h
  have hI2 := intervalIntegral.integral_mono_on (by linarith [hβ.2, hx0])
    (hGβ.intervalIntegrable β (t + x))
    (hcm2.intervalIntegrable_of_Icc (μ := volume) (by linarith [hβ.2, hx0]))
    fun α hα ↦ by
      have h := hpt α ⟨hβ.1.trans hα.1, hα.2⟩
      rwa [abs_of_nonneg (by linarith [hα.1])] at h
  rw [intervalIntegral.integral_const_mul] at hI1 hI2
  rw [integral_one_add_sub_div_two_rpow_symm_eq a β R β, sub_self] at hI1
  linarith [mul_add (A * K_a * (weightFn a R (t + x) 0)⁻¹ ^ p)
    (∫ u in (0 : ℝ)..(β - R), (1 + (u - 0) / 2) ^ (-(1 + a)))
    (∫ α in β..(t + x), (1 + (α - β) / 2) ^ (-(1 + a)))]

private lemma strip3_integral_le {p a R T A t x : ℝ} (hp : 0 ≤ p) (hR : 1 ≤ R) (hT : 0 ≤ T)
    (hA : 0 ≤ A) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hv_supp : ∀ s ∈ Icc 0 T, ∀ y : ℝ, s + R ≤ |y| → v s y = 0)
    (hv_bound : ∀ s ∈ Icc 0 T, ∀ y : ℝ, |y| ≤ s + R →
      v s y ≤ A * (weightFn a R s |y|)⁻¹ ^ p)
    (ht : t ∈ Icc 0 T) (hx0 : 0 ≤ x) (hR_tx : R < t - x) :
    weightFn a R t x *
        ((4 : ℝ)⁻¹ * ∫ β in R..(t - x), ∫ α in R..(t + x), nullKernel a T v α β) ≤
      interiorConst p a * A * factorE p a R T := by
  let K_a : ℝ := (Real.sqrt 2) ^ max (0 : ℝ) (1 + a)
  have hKa : 0 ≤ K_a := Real.rpow_nonneg (Real.sqrt_nonneg 2) _
  have htx_nn : 0 ≤ t + x := by linarith [ht.1, hx0]
  have hw_tx_nn : 0 ≤ (weightFn a R (t + x) 0)⁻¹ ^ p :=
    Real.rpow_nonneg (inv_nonneg.mpr (weightFn_pos (a := a) hR htx_nn le_rfl).le) _
  have hpre_nn : 0 ≤ A * K_a * (weightFn a R (t + x) 0)⁻¹ ^ p :=
    mul_nonneg (mul_nonneg hA hKa) hw_tx_nn
  have hb_symm : ∀ β ∈ Icc R (t - x), 1 + (β - R - 0) / 2 ≤ t + x + 3 * R := fun β hβ ↦ by
    linarith [hβ.2, hx0, hR, ht.1]
  have hb_fwd : ∀ β ∈ Icc R (t - x), 1 + (t + x - β) / 2 ≤ t + x + 3 * R := fun β hβ ↦ by
    linarith [hβ.1, hx0, hR, ht.1]
  have htx_len : t - x - R ≤ T + R := by linarith [ht.2, hx0, hR]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hL := integral_rect_le_of_inner_le hv_cont hT (a₁ := R) (a₂ := t + x) (b₁ := R)
        (b₂ := t - x)
        (C := A * K_a * (t + x + 3 * R) ^ (-p * a) * (2 * (2 / (-a) * (t + x + 3 * R) ^ (-a))))
        hR_tx.le fun β hβ ↦ by
      have h1 := integral_one_add_sub_div_two_rpow_of_lt ha 0 0 (β - R) (t + x + 3 * R)
        le_rfl (by linarith [hβ.1]) (hb_symm β hβ)
      have h2 := integral_one_add_sub_div_two_rpow_of_lt ha β β (t + x) (t + x + 3 * R)
        le_rfl (by linarith [hβ.2, hx0]) (hb_fwd β hβ)
      have h3 := (strip3_inner_le hp hR hT hA hv_cont hv_supp hv_bound ht hx0 hβ).trans
        (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hpre_nn)
      have hbase : 0 ≤ t + x + 3 * R := by linarith [ht.1, hx0, hR]
      rw [weightFn_of_lt ha, add_zero, ← Real.rpow_neg hbase, ← Real.rpow_mul hbase,
        show -a * p = -p * a by ring] at h3
      exact h3.trans_eq (by dsimp only [K_a]; ring)
    have hW := weightFn_mul_null_of_lt (B := t + x + 3 * R) ha hR hT hp hA ht hx0
      (by linarith [hR_tx] : 0 ≤ 2 * (t - x - R))
      (by linarith [ht.1, hx0, hR]) (by linarith [ht.2, hR_tx]) (hL.trans_eq (by ring))
    have hprod : (t - x - R) * (T + 2 * R) ^ (-p * a) ≤ (T + 2 * R) ^ (1 - p * a) := by
      have h1 : (t - x - R) * (T + 2 * R) ^ (-p * a) ≤
          (T + 2 * R) * (T + 2 * R) ^ (-p * a) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)
      refine h1.trans_eq ?_
      rw [show (1 - p * a : ℝ) = 1 + (-p * a) by ring, Real.rpow_add (by linarith), Real.rpow_one]
    rw [interiorConst_of_lt ha, factorE_of_lt ha]
    have hC_nn : 0 ≤ 2 ^ (-p * a) * K_a / (-a) * A :=
      mul_nonneg (div_nonneg (mul_nonneg (by positivity) hKa) (by linarith : 0 ≤ -a)) hA
    calc weightFn a R t x * ((4 : ℝ)⁻¹ * ∫ β in R..(t - x), ∫ α in R..(t + x), nullKernel a T v α β)
        ≤ (2 * (t - x - R) / 2) * (2 ^ (-p * a) * K_a / (-a)) * A * (T + 2 * R) ^ (-p * a) := hW
      _ = (2 ^ (-p * a) * K_a / (-a) * A) * ((t - x - R) * (T + 2 * R) ^ (-p * a)) := by ring
      _ ≤ (2 ^ (-p * a) * K_a / (-a) * A) * (T + 2 * R) ^ (1 - p * a) :=
          mul_le_mul_of_nonneg_left hprod hC_nn
      _ = 2 ^ (-p * a) * K_a / (-a) * A * (T + 2 * R) ^ (1 - p * a) := by ring
  · have hL := integral_rect_le_of_inner_le hv_cont hT (a₁ := R) (a₂ := t + x) (b₁ := R)
        (b₂ := t - x)
        (C := A * K_a * (Real.log (t + x + 3 * R)) ^ p * (2 * (2 * Real.log (t + x + 3 * R))))
        hR_tx.le fun β hβ ↦ by
      have h1 := integral_one_add_sub_div_two_rpow_of_zero 0 0 (β - R) (t + x + 3 * R)
        le_rfl (by linarith [hβ.1]) (hb_symm β hβ)
      have h2 := integral_one_add_sub_div_two_rpow_of_zero β β (t + x) (t + x + 3 * R)
        le_rfl (by linarith [hβ.2, hx0]) (hb_fwd β hβ)
      have h3 := (strip3_inner_le hp hR hT hA hv_cont hv_supp hv_bound ht hx0 hβ).trans
        (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hpre_nn)
      simp only [weightFn_of_zero rfl, add_zero, inv_inv] at h3
      exact h3.trans_eq (by simp only [K_a, add_zero]; ring)
    have hW := weightFn_mul_null_of_zero (B := t + x + 3 * R) hR hT hp hA ht hx0
      (by linarith [hR_tx] : 0 ≤ 2 * (t - x - R))
      (by linarith [ht.1, hx0, hR]) (by linarith [ht.2, hR_tx]) (hL.trans_eq (by ring))
    rw [interiorConst_of_zero rfl, factorE_of_zero rfl]
    have hC_nn : 0 ≤ 2 ^ p * K_a * A := mul_nonneg (mul_nonneg (by positivity) hKa) hA
    have hlog_nn : 0 ≤ (Real.log (T + 3 * R)) ^ p :=
      Real.rpow_nonneg (zero_le_one.trans (one_le_log_add_three_mul hR hT)) _
    calc weightFn 0 R t x * ((4 : ℝ)⁻¹ * ∫ β in R..(t - x), ∫ α in R..(t + x), nullKernel 0 T v α β)
        ≤ (2 * (t - x - R) / 2) * (2 ^ p * K_a) * A * (Real.log (T + 3 * R)) ^ p := hW
      _ = (2 ^ p * K_a * A) * ((t - x - R) * (Real.log (T + 3 * R)) ^ p) := by ring
      _ ≤ (2 ^ p * K_a * A) * ((T + R) * (Real.log (T + 3 * R)) ^ p) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htx_len hlog_nn) hC_nn
      _ = 2 ^ p * K_a * A * ((T + R) * (Real.log (T + 3 * R)) ^ p) := by ring
  · have hL := integral_rect_le_of_inner_le hv_cont hT (a₁ := R) (a₂ := t + x) (b₁ := R)
        (b₂ := t - x) hR_tx.le fun β hβ ↦ by
      have h1 := integral_one_add_sub_div_two_rpow_of_gt ha 0 0 (β - R) le_rfl (by linarith [hβ.1])
      have h2 := integral_one_add_sub_div_two_rpow_of_gt ha β β (t + x) le_rfl
        (by linarith [hβ.2, hx0])
      have h3 := (strip3_inner_le hp hR hT hA hv_cont hv_supp hv_bound ht hx0 hβ).trans
        (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hpre_nn)
      simpa [weightFn_of_gt ha] using h3
    rw [weightFn_of_gt ha, one_mul, interiorConst_of_gt ha, factorE_of_gt ha]
    have h1 := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 4⁻¹)
    refine h1.trans ?_
    have hre : (4 : ℝ)⁻¹ * ((t - x - R) * (A * K_a * (2 / a + 2 / a))) =
        (K_a / a * A) * (t - x - R) := by ring
    rw [hre]
    exact (mul_le_mul_of_nonneg_left htx_len (mul_nonneg (div_nonneg hKa ha.le) hA)).trans_eq
      (by ring)

private lemma strip3_integral_eq_zero {a R T t x : ℝ} (hR : 1 ≤ R)
    {v : ℝ → ℝ → ℝ} (hv_huy : ∀ s ∈ Icc 0 T, ∀ y : ℝ, R + |y| ≤ s → v s y = 0)
    (ht : t ∈ Icc 0 T) (hx0 : 0 ≤ x) (hR_tx : R < t - x) :
    (∫ β in R..(t - x), ∫ α in R..(t + x), nullKernel a T v α β) = 0 := by
  refine intervalIntegral_eq_zero_of_forall fun β hβ ↦ ?_
  rw [uIcc_of_le hR_tx.le] at hβ
  refine intervalIntegral_eq_zero_of_forall fun α hα ↦ ?_
  rw [uIcc_of_le (by linarith [hβ.2, hx0])] at hα
  have hs_mem : (α + β) / 2 ∈ Icc 0 T :=
    ⟨by linarith [hα.1, hβ.1, hR], by linarith [hα.2, hβ.2, ht.2]⟩
  have hy_le : R + |(α - β) / 2| ≤ (α + β) / 2 := by
    have habs : |(α - β) / 2| ≤ (α + β) / 2 - R :=
      abs_le.mpr ⟨by linarith [hα.1, hβ.1], by linarith [hα.1, hβ.1]⟩
    linarith
  dsimp only [nullKernel]
  rw [max_eq_left hs_mem.1, min_eq_left hs_mem.2, hv_huy _ hs_mem _ hy_le, zero_div]

/-! ### Unified weighted `L^∞` Duhamel bounds (Propositions 3.1 and 3.2) -/

private lemma weightedSupNorm_duhamelWeightOp_core
    {a R T A q G C₃ : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) (hA : 0 ≤ A) (hq : 0 ≤ q)
    (hdG : dPow a R T q ≤ G) (hC₃ : 0 ≤ C₃)
    {P : (ℝ → ℝ → ℝ) → Prop} {v : ℝ → ℝ → ℝ} (hPv : P v)
    (hP_neg : ∀ w, P w → P (fun s y ↦ w s (-y)))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hv_nn : ∀ s ∈ Icc 0 T, ∀ y : ℝ, 0 ≤ v s y)
    (hv_supp : ∀ s ∈ Icc 0 T, ∀ y : ℝ, s + R < |y| → v s y = 0)
    (hv_bound : ∀ s ∈ Icc 0 T, ∀ y : ℝ, |y| ≤ s + R →
      v s y ≤ A * (weightFn a R s |y|)⁻¹ ^ q)
    (hS3 : ∀ {w : ℝ → ℝ → ℝ} {t y : ℝ}, P w →
      ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ univ) →
      (∀ s ∈ Icc 0 T, ∀ y : ℝ, s + R ≤ |y| → w s y = 0) →
      (∀ s ∈ Icc 0 T, ∀ y : ℝ, |y| ≤ s + R → w s y ≤ A * (weightFn a R s |y|)⁻¹ ^ q) →
      t ∈ Icc 0 T → 0 ≤ y → y ≤ t + R → R < t - y →
      weightFn a R t y * ((4 : ℝ)⁻¹ * ∫ β in R..(t - y), ∫ α in R..(t + y),
        nullKernel a T w α β) ≤ C₃ * A * G) :
    weightedSupNorm a R T (duhamelWeightOp a v) ≤
      (boxConst a R q + 2 * stripConst a R q + C₃) * A * G := by
  have hv_supp_le : ∀ s ∈ Icc 0 T, ∀ y : ℝ, s + R ≤ |y| → v s y = 0 :=
    fun s hs y hy ↦ eq_zero_of_le_abs_of_continuousOn hv_cont hv_supp hs hy
  have hd_ge : 1 ≤ dPow a R T q := one_le_dPow hR hT hq
  have hG_ge : 1 ≤ G := hd_ge.trans hdG
  let M : ℝ := (boxConst a R q + 2 * stripConst a R q + C₃) * A * G
  have hM_nn : 0 ≤ M := by
    have hb := (boxConst_pos (a := a) hR q).le
    have hs := (stripConst_pos (a := a) hR q).le
    have hg := zero_le_one.trans hG_ge
    positivity
  refine weightedSupNorm_le_of_forall_le hT fun t ht x ↦ ?_
  have hbox_M : ∀ {t' x'}, t' ∈ Icc 0 T → 0 ≤ x' →
      weightFn a R t' x' * (boxConst a R q * A) ≤ boxConst a R q * A * G := by
    intro t' x' ht' hx'
    have h1 : weightFn a R t' x' * (boxConst a R q * A) ≤ 1 * (boxConst a R q * A) :=
      mul_le_mul_of_nonneg_right (weightFn_le_one hR ht'.1 hx')
        (mul_nonneg (boxConst_pos hR q).le hA)
    rw [one_mul] at h1
    exact h1.trans (le_mul_of_one_le_right (mul_nonneg (boxConst_pos hR q).le hA) hG_ge)
  have hpos_x : ∀ {w : ℝ → ℝ → ℝ}, P w →
      ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ univ) →
      (∀ s ∈ Icc 0 T, ∀ y : ℝ, 0 ≤ w s y) →
      (∀ s ∈ Icc 0 T, ∀ y : ℝ, s + R ≤ |y| → w s y = 0) →
      (∀ s ∈ Icc 0 T, ∀ y : ℝ, |y| ≤ s + R → w s y ≤ A * (weightFn a R s |y|)⁻¹ ^ q) →
      ∀ {y : ℝ}, 0 ≤ y → y ≤ t + R →
      weightFn a R t y * duhamelWeightOp a w t y ≤ M := by
    intro w hPw hw_c hw_nn' hw_s hw_b y hy0 hy_le
    obtain ⟨h_ori, h_ext, h_int⟩ := duhamelWeightOp_null_split (by linarith : 0 ≤ R)
      hw_c hw_nn' hw_s ht hy_le
    have hw_pos : 0 ≤ weightFn a R t y := (weightFn_pos hR ht.1 hy0).le
    have hs_G : stripConst a R q * A * dPow a R T q ≤ stripConst a R q * A * G :=
      mul_le_mul_of_nonneg_left hdG (mul_nonneg (stripConst_pos hR q).le hA)
    have hs_nn : 0 ≤ stripConst a R q * A * G :=
      mul_nonneg (mul_nonneg (stripConst_pos hR q).le hA) (zero_le_one.trans hG_ge)
    have hc3_nn : 0 ≤ C₃ * A * G :=
      mul_nonneg (mul_nonneg hC₃ hA) (zero_le_one.trans hG_ge)
    rcases le_or_gt (t + y) R with hori | hR_lt
    · rw [h_ori hori]
      have hB := box_integral_le (a := a) hR hT hA hq hw_c hw_s hw_b
        (b₁ := -(t + y)) (b₂ := t - y) (c := t + y)
        (by linarith) (by linarith [ht.1]) (by linarith) hori fun β hβ ↦ by linarith [hβ.1]
      have h1 := (mul_le_mul_of_nonneg_left hB hw_pos).trans (hbox_M ht hy0)
      linarith
    · rcases le_or_gt (t - y) R with hext | hint
      · have hB := box_integral_le (a := a) hR hT hA hq hw_c hw_s hw_b
          (b₁ := -R) (b₂ := R) (c := R)
          (le_refl (-R)) (by linarith [hR]) (le_refl R) (le_refl R) fun β hβ ↦ by linarith [hβ.1]
        have hS1 := (strip1_integral_le hR hT hA hq hw_c hw_s hw_b ht hy0 hy_le hR_lt).trans hs_G
        have hsplit := mul_le_mul_of_nonneg_left (h_ext hR_lt hext) hw_pos
        rw [mul_add, mul_add] at hsplit
        have hB' := (mul_le_mul_of_nonneg_left hB hw_pos).trans (hbox_M ht hy0)
        linarith
      · have hB := box_integral_le (a := a) hR hT hA hq hw_c hw_s hw_b
          (b₁ := -R) (b₂ := R) (c := R)
          (le_refl (-R)) (by linarith [hR]) (le_refl R) (le_refl R) fun β hβ ↦ by linarith [hβ.1]
        have hS1 := (strip1_integral_le hR hT hA hq hw_c hw_s hw_b ht hy0 hy_le hR_lt).trans hs_G
        have hS2 := (strip2_integral_le hR hT hA hq hw_c hw_s hw_b ht hy0 hint).trans hs_G
        have hS3 := hS3 hPw hw_c hw_s hw_b ht hy0 hy_le hint
        have hsplit := mul_le_mul_of_nonneg_left (h_int hR_lt hint) hw_pos
        rw [mul_add, mul_add, mul_add, mul_add] at hsplit
        have hB' := (mul_le_mul_of_nonneg_left hB hw_pos).trans (hbox_M ht hy0)
        linarith
  by_cases hcone : t + R < |x|
  · rw [duhamelWeightOp_eq_zero_of_lt_abs ht.1 hcone
      fun s hs y hy ↦ hv_supp s ⟨hs.1, hs.2.trans ht.2⟩ y hy, abs_zero, mul_zero]
    exact hM_nn
  · push Not at hcone
    have hnn : 0 ≤ duhamelWeightOp a v t x :=
      duhamelWeightOp_nonneg ht.1 fun s hs y _ ↦ hv_nn s ⟨hs.1, hs.2.trans ht.2⟩ y
    rw [abs_of_nonneg hnn]
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hcone ⊢
      exact hpos_x hPv hv_cont hv_nn hv_supp_le hv_bound hx0 hcone
    · let v' : ℝ → ℝ → ℝ := fun s y ↦ v s (-y)
      have hv'_c : ContinuousOn (Function.uncurry v') (Icc 0 T ×ˢ univ) :=
        hv_cont.comp (continuous_fst.prodMk continuous_snd.neg).continuousOn
          fun _ hp ↦ ⟨hp.1, mem_univ _⟩
      have hv'_s : ∀ s ∈ Icc 0 T, ∀ y : ℝ, s + R ≤ |y| → v' s y = 0 := fun s hs y hy ↦
        hv_supp_le s hs (-y) (by simpa using hy)
      have hv'_b : ∀ s ∈ Icc 0 T, ∀ y : ℝ, |y| ≤ s + R →
          v' s y ≤ A * (weightFn a R s |y|)⁻¹ ^ q := fun s hs y hy ↦ by
        simpa [v'] using hv_bound s hs (-y) (by simpa using hy)
      rw [abs_of_neg hx0, show duhamelWeightOp a v t x = duhamelWeightOp a v' t (-x) by
        simpa [v'] using (duhamelWeightOp_neg_space a v t (-x)).symm]
      exact hpos_x (hP_neg v hPv) hv'_c (fun s hs y ↦ hv_nn s hs (-y)) hv'_s hv'_b
        (by linarith) (by rwa [abs_of_neg hx0] at hcone)

private lemma weightedSupNorm_duhamelWeightOp_le_of_huygens
    {a R T A q : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) (hA : 0 ≤ A) (hq : 0 ≤ q) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hv_nn : ∀ s ∈ Icc 0 T, ∀ y : ℝ, 0 ≤ v s y)
    (hv_supp : ∀ s ∈ Icc 0 T, ∀ y : ℝ, s + R < |y| → v s y = 0)
    (hv_huy : ∀ s ∈ Icc 0 T, ∀ y : ℝ, R + |y| ≤ s → v s y = 0)
    (hv_bound : ∀ s ∈ Icc 0 T, ∀ y : ℝ, |y| ≤ s + R →
      v s y ≤ A * (weightFn a R s |y|)⁻¹ ^ q) :
    weightedSupNorm a R T (duhamelWeightOp a v) ≤
      (boxConst a R q + 2 * stripConst a R q) * A * dPow a R T q := by
  have hres := weightedSupNorm_duhamelWeightOp_core (a := a) hR hT hA hq le_rfl le_rfl
    (P := fun w ↦ ∀ s ∈ Icc 0 T, ∀ y : ℝ, R + |y| ≤ s → w s y = 0)
    hv_huy (fun w hw s hs y hy ↦ hw s hs (-y) (by simpa using hy))
    hv_cont hv_nn hv_supp hv_bound
    fun hw _ _ _ ht hy0 _ hint ↦ by
      rw [strip3_integral_eq_zero hR hw ht hy0 hint]; simp
  simpa using hres

private lemma weightedSupNorm_duhamelWeightOp_le {p a R T A : ℝ} (hp : 0 ≤ p) (hR : 1 ≤ R)
    (hT : 0 ≤ T) (hA : 0 ≤ A) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hv_nn : ∀ s ∈ Icc 0 T, ∀ y : ℝ, 0 ≤ v s y)
    (hv_supp : ∀ s ∈ Icc 0 T, ∀ y : ℝ, s + R < |y| → v s y = 0)
    (hv_bound : ∀ s ∈ Icc 0 T, ∀ y : ℝ, |y| ≤ s + R →
      v s y ≤ A * (weightFn a R s |y|)⁻¹ ^ p) :
    weightedSupNorm a R T (duhamelWeightOp a v) ≤
      (boxConst a R p + 2 * stripConst a R p + interiorConst p a) * A * factorE p a R T := by
  exact weightedSupNorm_duhamelWeightOp_core (a := a) hR hT hA hp (dPow_le_factorE hR hT)
    (interiorConst_pos p a).le (P := fun _ ↦ True) trivial (fun _ _ ↦ trivial)
    hv_cont hv_nn hv_supp hv_bound
    fun _ hw_c hw_s hw_b ht hy0 _ hint ↦
      strip3_integral_le hp hR hT hA hw_c hw_s hw_b ht hy0 hint

/-! ### Main a priori weighted Duhamel estimates (Propositions 3.1 and 3.2) -/

/-- **Linear a priori estimate (`m = 0` case)**: for `1 < p`, `a : ℝ`, `1 ≤ R`, and continuous
initial data `(f, g)` supported in `[-R, R]` with `∫ g = 0`, the weighted supremum norm of
`duhamelWeightOp a (|dAlembert f g| ^ p)` on `[0, T] × ℝ` is bounded uniformly in `T ≥ 0`. -/
theorem exists_pos_weightedSupNorm_duhamelWeightOp_dAlembert_pow_le
    {p : ℝ} (hp : 1 < p) (a : ℝ) {R : ℝ} (hR : 1 ≤ R) {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (hg_zero : ∫ x : ℝ, g x = 0) :
    ∃ M > 0, ∀ T ≥ 0,
      weightedSupNorm a R T
        (duhamelWeightOp a (fun s y ↦ |TauCeti.PDE.dAlembert f g s y| ^ p)) ≤ M := by
  obtain ⟨Cfg, hCfg_pos, hCfg⟩ := exists_pos_abs_dAlembert_le hf_cont hg_cont hf_supp hg_supp
  let M : ℝ := (boxConst a R 0 + 2 * stripConst a R 0) * Cfg ^ p
  have hM_pos : 0 < M :=
    mul_pos (add_pos (boxConst_pos hR 0) (mul_pos two_pos (stripConst_pos hR 0)))
      (Real.rpow_pos_of_pos hCfg_pos p)
  refine ⟨M, hM_pos, fun T hT ↦ ?_⟩
  have hcont : ContinuousOn
      (Function.uncurry fun s y ↦ |TauCeti.PDE.dAlembert f g s y| ^ p) (Icc 0 T ×ˢ univ) :=
    ((continuous_dAlembert hf_cont hg_cont).abs.rpow_const
      fun _ ↦ Or.inr (by linarith)).continuousOn
  have hres := weightedSupNorm_duhamelWeightOp_le_of_huygens (a := a) hR hT
    (Real.rpow_pos_of_pos hCfg_pos p).le le_rfl hcont
    (fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (fun s hs y hy ↦ by
      rw [dAlembert_eq_zero_of_huygens (by linarith) hf_cont hf_supp hg_supp hg_zero hs.1
        (Or.inl hy), abs_zero, Real.zero_rpow (by linarith)])
    (fun s hs y hy ↦ by
      rw [dAlembert_eq_zero_of_huygens (by linarith) hf_cont hf_supp hg_supp hg_zero hs.1
        (Or.inr hy), abs_zero, Real.zero_rpow (by linarith)])
    (fun s hs y _ ↦ by
      simpa using Real.rpow_le_rpow (abs_nonneg _) (hCfg s hs.1 y) (by linarith))
  simpa [dPow_zero_right, mul_one, M] using hres

/-- **Linear a priori estimate (`m = 1` case)**: for `1 < p`, `a : ℝ`, `1 ≤ R`, and continuous
initial data `(f, g)` supported in `[-R, R]` with `∫ g = 0`, there exists `M > 0` independent of
`T` and `U` such that `‖L_a(|dAlembert f g| ^ (p - 1) * |U|)‖ ≤ M * (‖U‖ * factorD a R T)` for all
continuous cone-supported `U` on `[0, T] × ℝ`. -/
theorem exists_pos_weightedSupNorm_duhamelWeightOp_dAlembert_mul_le
    {p : ℝ} (hp : 1 < p) (a : ℝ) {R : ℝ} (hR : 1 ≤ R) {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (hg_zero : ∫ x : ℝ, g x = 0) :
    ∃ M > 0, ∀ T ≥ 0, ∀ U : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry U) (Set.Icc 0 T ×ˢ Set.univ) →
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, t + R < |x| → U t x = 0) →
      weightedSupNorm a R T
          (duhamelWeightOp a (fun s y ↦ |TauCeti.PDE.dAlembert f g s y| ^ (p - 1) * |U s y|)) ≤
        M * (weightedSupNorm a R T U * factorD a R T) := by
  obtain ⟨Cfg, hCfg_pos, hCfg⟩ := exists_pos_abs_dAlembert_le hf_cont hg_cont hf_supp hg_supp
  let M : ℝ := (boxConst a R 1 + 2 * stripConst a R 1) * Cfg ^ (p - 1)
  have hM_pos : 0 < M :=
    mul_pos (add_pos (boxConst_pos hR 1) (mul_pos two_pos (stripConst_pos hR 1)))
      (Real.rpow_pos_of_pos hCfg_pos (p - 1))
  refine ⟨M, hM_pos, fun T hT U hU hU_supp ↦ ?_⟩
  have hcont : ContinuousOn
      (Function.uncurry fun s y ↦ |TauCeti.PDE.dAlembert f g s y| ^ (p - 1) * |U s y|)
      (Icc 0 T ×ˢ univ) := by
    have h1 : Continuous (fun q : ℝ × ℝ ↦ |TauCeti.PDE.dAlembert f g q.1 q.2| ^ (p - 1)) :=
      (continuous_dAlembert hf_cont hg_cont).abs.rpow_const fun _ ↦ Or.inr (by linarith)
    exact h1.continuousOn.mul hU.abs
  have hA_nn : 0 ≤ Cfg ^ (p - 1) * weightedSupNorm a R T U :=
    mul_nonneg (Real.rpow_nonneg hCfg_pos.le _) (weightedSupNorm_nonneg hT hR U)
  have hres := weightedSupNorm_duhamelWeightOp_le_of_huygens (a := a) hR hT hA_nn zero_le_one hcont
    (fun _ _ _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
    (fun s hs y hy ↦ by
      rw [dAlembert_eq_zero_of_huygens (by linarith) hf_cont hf_supp hg_supp hg_zero hs.1
        (Or.inl hy), abs_zero, Real.zero_rpow (by linarith), zero_mul])
    (fun s hs y hy ↦ by
      rw [dAlembert_eq_zero_of_huygens (by linarith) hf_cont hf_supp hg_supp hg_zero hs.1
        (Or.inr hy), abs_zero, Real.zero_rpow (by linarith), zero_mul])
    (fun s hs y _ ↦ by
      have h1 : |TauCeti.PDE.dAlembert f g s y| ^ (p - 1) ≤ Cfg ^ (p - 1) :=
        Real.rpow_le_rpow (abs_nonneg _) (hCfg s hs.1 y) (by linarith)
      have h2 := abs_le_weightedSupNorm_mul_inv (a := a) hR hU hU_supp hs y
      rw [Real.rpow_one]
      calc |TauCeti.PDE.dAlembert f g s y| ^ (p - 1) * |U s y|
          ≤ Cfg ^ (p - 1) * (weightedSupNorm a R T U * (weightFn a R s |y|)⁻¹) :=
            mul_le_mul h1 h2 (abs_nonneg _) (Real.rpow_nonneg hCfg_pos.le _)
        _ = Cfg ^ (p - 1) * weightedSupNorm a R T U * (weightFn a R s |y|)⁻¹ := by ring)
  rw [dPow_one_right] at hres
  exact hres.trans_eq (by dsimp only [M]; ring)

/-- **Combined linear a priori estimate (`m ∈ {0, 1}`)**: for `1 < p`, `a : ℝ`, `1 ≤ R`,
continuous data `(f, g)` supported in `[-R, R]` with `∫ g = 0`, and `m = 0 ∨ m = 1`, there exists
`M > 0` independent of `T` and `U` such that
`‖L_a(|dAlembert f g| ^ (p - m) * |U| ^ m)‖ ≤ M * (‖U‖ * factorD a R T) ^ m`. -/
theorem exists_pos_weightedSupNorm_duhamelWeightOp_dAlembert_rpow_le
    {p : ℝ} (hp : 1 < p) (a : ℝ) {R : ℝ} (hR : 1 ≤ R) {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (hg_zero : ∫ x : ℝ, g x = 0) {m : ℝ} (hm : m = 0 ∨ m = 1) :
    ∃ M > 0, ∀ T ≥ 0, ∀ U : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry U) (Set.Icc 0 T ×ˢ Set.univ) →
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, t + R < |x| → U t x = 0) →
      weightedSupNorm a R T
          (duhamelWeightOp a
            (fun s y ↦ |TauCeti.PDE.dAlembert f g s y| ^ (p - m) * |U s y| ^ m)) ≤
        M * (weightedSupNorm a R T U * factorD a R T) ^ m := by
  rcases hm with rfl | rfl
  · obtain ⟨M, hM_pos, hM⟩ :=
      exists_pos_weightedSupNorm_duhamelWeightOp_dAlembert_pow_le hp a hR
        hf_cont hg_cont hf_supp hg_supp hg_zero
    refine ⟨M, hM_pos, fun T hT U _ _ ↦ ?_⟩
    simpa [Real.rpow_zero] using hM T hT
  · obtain ⟨M, hM_pos, hM⟩ :=
      exists_pos_weightedSupNorm_duhamelWeightOp_dAlembert_mul_le hp a hR
        hf_cont hg_cont hf_supp hg_supp hg_zero
    refine ⟨M, hM_pos, fun T hT U hU hU_supp ↦ ?_⟩
    simpa [Real.rpow_one] using hM T hT U hU hU_supp

/-- **Nonlinear a priori estimate**: for `1 < p`, `a : ℝ`, and `1 ≤ R`, there exists `C > 0`
independent of `T` and `U` such that
`‖L_a(|U| ^ p)‖ ≤ C * ‖U‖ ^ p * factorE p a R T` for every continuous cone-supported `U` on
`[0, T] × ℝ`. -/
theorem exists_pos_weightedSupNorm_duhamelWeightOp_rpow_le
    {p : ℝ} (hp : 1 < p) (a : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C > 0, ∀ T ≥ 0, ∀ U : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry U) (Set.Icc 0 T ×ˢ Set.univ) →
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, t + R < |x| → U t x = 0) →
      weightedSupNorm a R T (duhamelWeightOp a (fun s y ↦ |U s y| ^ p)) ≤
        C * (weightedSupNorm a R T U) ^ p * factorE p a R T := by
  let C : ℝ := boxConst a R p + 2 * stripConst a R p + interiorConst p a
  have hC_pos : 0 < C :=
    add_pos (add_pos (boxConst_pos hR p) (mul_pos two_pos (stripConst_pos hR p)))
      (interiorConst_pos p a)
  refine ⟨C, hC_pos, fun T hT U hU hU_supp ↦ ?_⟩
  have hcont : ContinuousOn (Function.uncurry fun s y ↦ |U s y| ^ p) (Icc 0 T ×ˢ univ) :=
    hU.abs.rpow_const fun _ _ ↦ Or.inr (by linarith)
  have hnorm_nn : 0 ≤ weightedSupNorm a R T U := weightedSupNorm_nonneg hT hR U
  have hres := weightedSupNorm_duhamelWeightOp_le (a := a) (by linarith : 0 ≤ p) hR hT
    (Real.rpow_nonneg hnorm_nn p) hcont
    (fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (fun s hs y hy ↦ by rw [hU_supp s hs y hy, abs_zero, Real.zero_rpow (by linarith)])
    (fun s hs y _ ↦ by
      have h1 := Real.rpow_le_rpow (abs_nonneg _)
        (abs_le_weightedSupNorm_mul_inv (a := a) hR hU hU_supp hs y) (by linarith : 0 ≤ p)
      rwa [Real.mul_rpow hnorm_nn
        (inv_nonneg.mpr (weightFn_pos (a := a) hR hs.1 (abs_nonneg y)).le)] at h1)
  exact hres

end Papers.arxiv_2103_08156
