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

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.InnerProductSpace.NormPow
import Papers.arxiv_2103_08156.LowerBoundNonZero
import Papers.arxiv_2103_08156.UpperBoundNonZero
import Papers.arxiv_2103_08156.UpperBoundZero
import Papers.arxiv_2103_08156.WeightedEstimates

/-!
# Lifespan Lower Bound for Zero Total Initial Velocity and Two-Sided Sharp Synthesis

Sharp lower bound on the classical lifespan of solutions to the 1D weighted semilinear wave Cauchy
problem `(∂_t² - ∂_x²) u(t, x) = |u(t, x)| ^ p / (1 + x ^ 2) ^ ((1 + a) / 2)` on `[0, T) × ℝ` with
compactly supported initial data `(ε * f, ε * g)` satisfying the zero-mean velocity condition
`∫ x, g x = 0` (`p > 1`, `a ∈ ℝ`, `R ≥ 1`, `ε > 0`, `f ∈ C²(ℝ)`, `g ∈ C¹(ℝ)`), together with the
unified two-sided sharp lifespan estimates for both `0 < ∫ x, g x` and `∫ x, g x = 0` (`g ≡ 0`)
and explicit smooth compactly supported bump-function witnesses on `ℝ`.

## Main declarations

* `Papers.arxiv_2103_08156.exists_classicalSol_at_lifespanZeroBound`
* `Papers.arxiv_2103_08156.exists_classicalSol_lowerBound_zero`
* `Papers.arxiv_2103_08156.exists_twoSided_lifespan_nonZero`
* `Papers.arxiv_2103_08156.exists_twoSided_lifespan_zero`
* `Papers.arxiv_2103_08156.exists_smoothBump_twoSided_lifespan_nonZero`
* `Papers.arxiv_2103_08156.exists_smoothBump_twoSided_lifespan_zero`

## Source correspondence

* `main.tex`:
  - Section 2 (``, ``, ``)
    and Section 3 (``, ``, ``,
    ``): `exists_classicalSol_at_lifespanZeroBound`,
    `exists_classicalSol_lowerBound_zero`.
  - Section 1 (``, ``):
    `exists_twoSided_lifespan_nonZero`, `exists_twoSided_lifespan_zero`,
    `exists_smoothBump_twoSided_lifespan_nonZero`, `exists_smoothBump_twoSided_lifespan_zero`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_08156

open Function Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### Section 1: Elementary real power and difference inequalities -/

private lemma rpow_abs_add_le {p : ℝ} (hp : 0 ≤ p) (A B : ℝ) :
    |A + B| ^ p ≤ 2 ^ p * (|A| ^ p + |B| ^ p) := by
  have hsum : |A + B| ≤ 2 * max |A| |B| :=
    (abs_add_le A B).trans (by linarith [le_max_left |A| |B|, le_max_right |A| |B|])
  have hpow : |A + B| ^ p ≤ 2 ^ p * (max |A| |B|) ^ p :=
    (Real.rpow_le_rpow (abs_nonneg _) hsum hp).trans_eq
      (Real.mul_rpow zero_le_two ((abs_nonneg A).trans (le_max_left _ _)))
  have hmax : (max |A| |B|) ^ p ≤ |A| ^ p + |B| ^ p := by
    rcases le_total |A| |B| with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg A) p]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg B) p]
  exact hpow.trans (mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg zero_le_two p))

private lemma rpow_add_three_le {q : ℝ} (hq : 0 ≤ q) {a₁ a₂ a₃ : ℝ}
    (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂) (h₃ : 0 ≤ a₃) :
    (a₁ + a₂ + a₃) ^ q ≤ 3 ^ q * (a₁ ^ q + a₂ ^ q + a₃ ^ q) := by
  let m : ℝ := max (max a₁ a₂) a₃
  have hsum : a₁ + a₂ + a₃ ≤ 3 * m := by
    linarith [(le_max_left a₁ a₂).trans (le_max_left _ a₃),
      (le_max_right a₁ a₂).trans (le_max_left _ a₃), le_max_right (max a₁ a₂) a₃]
  have hpow : (a₁ + a₂ + a₃) ^ q ≤ 3 ^ q * m ^ q :=
    (Real.rpow_le_rpow (by positivity) hsum hq).trans_eq
      (Real.mul_rpow (by positivity) (h₁.trans ((le_max_left a₁ a₂).trans (le_max_left _ _))))
  have hmax : m ^ q ≤ a₁ ^ q + a₂ ^ q + a₃ ^ q := by
    dsimp [m]; rcases le_total (max a₁ a₂) a₃ with h3 | h12
    · rw [max_eq_right h3]; linarith [Real.rpow_nonneg h₁ q, Real.rpow_nonneg h₂ q]
    · rw [max_eq_left h12]; rcases le_total a₁ a₂ with h2 | h1
      · rw [max_eq_right h2]; linarith [Real.rpow_nonneg h₁ q, Real.rpow_nonneg h₃ q]
      · rw [max_eq_left h1]; linarith [Real.rpow_nonneg h₂ q, Real.rpow_nonneg h₃ q]
  exact hpow.trans (mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by positivity) q))

private lemma abs_rpow_sub_abs_rpow_le {p K : ℝ} (hp : 1 < p) {A B : ℝ}
    (hA : |A| ≤ K) (hB : |B| ≤ K) :
    |(|A| ^ p) - |B| ^ p| ≤ p * K ^ (p - 1) * |A - B| := by
  have hK : 0 ≤ K := (abs_nonneg A).trans hA
  have hderiv : ∀ x ∈ uIcc B A,
      HasDerivWithinAt (fun z : ℝ ↦ |z| ^ p) (p * |x| ^ (p - 2) * x) (uIcc B A) x :=
    fun x _ ↦ (hasDerivAt_abs_rpow x hp).hasDerivWithinAt
  have hbd : ∀ x ∈ uIcc B A, ‖p * |x| ^ (p - 2) * x‖ ≤ p * K ^ (p - 1) := fun x hx ↦ by
    have hxK : |x| ≤ K := abs_le.mpr <|
      (convex_Icc (-K) K).ordConnected.uIcc_subset (abs_le.mp hB) (abs_le.mp hA) hx
    by_cases hx0 : x = 0
    · subst hx0; rw [mul_zero, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hK _)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ p),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), mul_assoc,
        ← Real.rpow_add_one (abs_pos.mpr hx0).ne' (p - 2), show (p - 2) + 1 = p - 1 by ring]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg x) hxK (sub_nonneg.mpr hp.le)) (by positivity)
  simpa only [Real.norm_eq_abs] using (convex_uIcc B A).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbd left_mem_uIcc right_mem_uIcc

private lemma abs_rpow_sub_abs_rpow_three_le {p ε : ℝ} (hp : 1 < p) (hε : 0 ≤ ε) (u₁ u₂ z : ℝ) :
    |(|u₁ + ε * z| ^ p) - |u₂ + ε * z| ^ p| ≤
      3 ^ (p - 1) * p *
        (|u₁| ^ (p - 1) + |u₂| ^ (p - 1) + ε ^ (p - 1) * |z| ^ (p - 1)) * |u₁ - u₂| := by
  let K : ℝ := |u₁| + |u₂| + ε * |z|
  have hεz : |ε * z| = ε * |z| := by rw [abs_mul, abs_of_nonneg hε]
  have hlip := abs_rpow_sub_abs_rpow_le (K := K) hp
    ((abs_add_le u₁ (ε * z)).trans (by dsimp [K]; rw [hεz]; linarith [abs_nonneg u₂]))
    ((abs_add_le u₂ (ε * z)).trans (by dsimp [K]; rw [hεz]; linarith [abs_nonneg u₁]))
  rw [show (u₁ + ε * z) - (u₂ + ε * z) = u₁ - u₂ by ring] at hlip
  have hK_pow : K ^ (p - 1) ≤
      3 ^ (p - 1) * (|u₁| ^ (p - 1) + |u₂| ^ (p - 1) + ε ^ (p - 1) * |z| ^ (p - 1)) := by
    simpa [Real.mul_rpow hε (abs_nonneg z)] using rpow_add_three_le (sub_nonneg.mpr hp.le)
      (abs_nonneg u₁) (abs_nonneg u₂) (mul_nonneg hε (abs_nonneg z))
  exact hlip.trans <| (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hK_pow (by linarith)) (abs_nonneg _)).trans_eq (by ring)

/-! ### Section 2: Weighted Hölder-Duhamel and Picard operator estimates -/

private def IsConeContinuous (R T : ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry U) (Icc 0 T ×ˢ univ) ∧
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, t + R < |x| → U t x = 0

private lemma continuousOn_uncurry_add {U V : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hU : ContinuousOn (Function.uncurry U) S) (hV : ContinuousOn (Function.uncurry V) S) :
    ContinuousOn (Function.uncurry (U + V)) S :=
  (hU.add hV).congr fun _ _ ↦ rfl

private lemma continuousOn_uncurry_sub {U V : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hU : ContinuousOn (Function.uncurry U) S) (hV : ContinuousOn (Function.uncurry V) S) :
    ContinuousOn (Function.uncurry (U - V)) S :=
  (hU.sub hV).congr fun _ _ ↦ rfl

private lemma continuousOn_uncurry_abs {U : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hU : ContinuousOn (Function.uncurry U) S) :
    ContinuousOn (Function.uncurry fun s y ↦ |U s y|) S :=
  hU.abs.congr fun _ _ ↦ rfl

private lemma IsConeContinuous.add {R T : ℝ} {U V : ℝ → ℝ → ℝ}
    (hU : IsConeContinuous R T U) (hV : IsConeContinuous R T V) :
    IsConeContinuous R T (U + V) :=
  ⟨continuousOn_uncurry_add hU.1 hV.1, fun t ht x hx ↦ by simp [hU.2 t ht x hx, hV.2 t ht x hx]⟩

private lemma IsConeContinuous.sub {R T : ℝ} {U V : ℝ → ℝ → ℝ}
    (hU : IsConeContinuous R T U) (hV : IsConeContinuous R T V) :
    IsConeContinuous R T (U - V) :=
  ⟨continuousOn_uncurry_sub hU.1 hV.1, fun t ht x hx ↦ by simp [hU.2 t ht x hx, hV.2 t ht x hx]⟩

private lemma IsConeContinuous.const_mul {R T : ℝ} (c : ℝ) {U : ℝ → ℝ → ℝ}
    (hU : IsConeContinuous R T U) : IsConeContinuous R T (fun t x ↦ c * U t x) :=
  ⟨continuousOn_const.mul hU.1, fun t ht x hx ↦ by dsimp; rw [hU.2 t ht x hx, mul_zero]⟩

private lemma weightedSupNorm_duhamelWeightOp_rpow_mul_le {p a R T C : ℝ} (hp : 1 < p)
    (hR : 1 ≤ R) (hT : 0 ≤ T) (hC_nn : 0 ≤ C)
    (hC_nl : ∀ U : ℝ → ℝ → ℝ, IsConeContinuous R T U →
      weightedSupNorm a R T (duhamelWeightOp a (fun s y ↦ |U s y| ^ p)) ≤
        C * (weightedSupNorm a R T U) ^ p * factorE p a R T)
    {V W : ℝ → ℝ → ℝ} (hV : IsConeContinuous R T V) (hW : IsConeContinuous R T W) :
    weightedSupNorm a R T (duhamelWeightOp a (fun s y ↦ |V s y| ^ (p - 1) * |W s y|)) ≤
      C * ((weightedSupNorm a R T V) ^ (p - 1) * weightedSupNorm a R T W) *
        factorE p a R T := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let θ : ℝ := (p - 1) / p
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hp) hp0
  have hθ₁ : θ ≤ 1 := (div_le_one hp0).mpr (by linarith)
  have hθ_mul : θ * p = p - 1 := div_mul_cancel₀ (p - 1) hp0.ne'
  have h1θ_mul : (1 - θ) * p = 1 := by dsimp [θ]; field_simp [hp0.ne']; ring
  let Z : ℝ → ℝ → ℝ := fun s y ↦ |V s y| ^ θ * |W s y| ^ (1 - θ)
  have hZ : IsConeContinuous R T Z :=
    ⟨((Real.continuous_rpow_const hθ_pos.le).comp_continuousOn hV.1.abs).mul
      ((Real.continuous_rpow_const (sub_nonneg.mpr hθ₁)).comp_continuousOn hW.1.abs),
      fun t ht x hx ↦ by dsimp [Z]; rw [hV.2 t ht x hx, abs_zero, Real.zero_rpow hθ_pos.ne',
        zero_mul]⟩
  have hZ_pow : (fun s y ↦ |Z s y| ^ p) = fun s y ↦ |V s y| ^ (p - 1) * |W s y| := by
    ext s y; dsimp [Z]
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _)),
      Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _), hθ_mul, h1θ_mul,
      Real.rpow_one]
  rw [← hZ_pow]
  have hV_nn : 0 ≤ weightedSupNorm a R T V := weightedSupNorm_nonneg hT hR V
  have hW_nn : 0 ≤ weightedSupNorm a R T W := weightedSupNorm_nonneg hT hR W
  have hZ_norm_pow : (weightedSupNorm a R T Z) ^ p ≤
      (weightedSupNorm a R T V) ^ (p - 1) * weightedSupNorm a R T W := by
    refine (Real.rpow_le_rpow (weightedSupNorm_nonneg hT hR Z)
      (holder_weightedSupNorm hR hT hθ_pos.le hθ₁ hV.1 hV.2 hW.1 hW.2) hp0.le).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hV_nn _) (Real.rpow_nonneg hW_nn _),
      ← Real.rpow_mul hV_nn, ← Real.rpow_mul hW_nn, hθ_mul, h1θ_mul, Real.rpow_one]
  exact (hC_nl Z hZ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hZ_norm_pow hC_nn) (factorE_pos hR hT).le)

private lemma duhamelWeightOp_cone_props (a R : ℝ) {T : ℝ} (hT : 0 ≤ T) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hv_supp : ∀ s ∈ Icc 0 T, ∀ y : ℝ, s + R < |y| → v s y = 0) :
    IsConeContinuous R T (duhamelWeightOp a v) :=
  ⟨continuousOn_duhamelWeightOp hT hv_cont, fun _ ht _ hx ↦
    duhamelWeightOp_eq_zero_of_lt_abs ht.1 hx fun s hs y hy ↦
      hv_supp s ⟨hs.1, hs.2.trans ht.2⟩ y hy⟩

private lemma weightedSupNorm_duhamel_linear_comb2 (a : ℝ) {R T : ℝ} (hR : 1 ≤ R)
    (hT : 0 ≤ T) (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (U : ℝ → ℝ → ℝ) {F₁ F₂ : ℝ → ℝ → ℝ}
    (hF₁ : IsConeContinuous R T F₁) (hF₂ : IsConeContinuous R T F₂)
    (hle : ∀ t ∈ Icc 0 T, ∀ x : ℝ, |U t x| ≤ c₁ * F₁ t x + c₂ * F₂ t x) :
    weightedSupNorm a R T U ≤
      c₁ * weightedSupNorm a R T F₁ + c₂ * weightedSupNorm a R T F₂ := by
  have hG₁ := hF₁.const_mul c₁
  have hG₂ := hF₂.const_mul c₂
  have hG₁₂ := hG₁.add hG₂
  have hmono : weightedSupNorm a R T U ≤ weightedSupNorm a R T ((fun t x ↦ c₁ * F₁ t x) +
      (fun t x ↦ c₂ * F₂ t x)) :=
    weightedSupNorm_mono hR hT hG₁₂.1 hG₁₂.2 fun t ht x ↦
      (hle t ht x).trans (le_abs_self (c₁ * F₁ t x + c₂ * F₂ t x))
  have hm₁ := weightedSupNorm_const_mul_le (a := a) hR hT c₁ hF₁.1 hF₁.2
  have hm₂ := weightedSupNorm_const_mul_le (a := a) hR hT c₂ hF₂.1 hF₂.2
  rw [abs_of_nonneg hc₁] at hm₁; rw [abs_of_nonneg hc₂] at hm₂
  exact hmono.trans ((weightedSupNorm_add_le hR hT hG₁.1 hG₁.2 hG₂.1 hG₂.2).trans
    (add_le_add hm₁ hm₂))

private lemma duhamelWeightOp_le_linear_comb2 (a : ℝ) {T c₁ c₂ : ℝ} {v w₁ w₂ : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hw₁ : ContinuousOn (Function.uncurry w₁) (Icc 0 T ×ˢ univ))
    (hw₂ : ContinuousOn (Function.uncurry w₂) (Icc 0 T ×ˢ univ))
    (hle : ∀ s ∈ Icc 0 T, ∀ y : ℝ, v s y ≤ c₁ * w₁ s y + c₂ * w₂ s y)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    duhamelWeightOp a v t x ≤
      c₁ * duhamelWeightOp a w₁ t x + c₂ * duhamelWeightOp a w₂ t x := by
  have hrectIcc : Icc 0 t ×ˢ Icc (x - t) (x + t) ⊆ Icc 0 T ×ˢ univ :=
    fun q hq ↦ ⟨⟨hq.1.1, hq.1.2.trans ht.2⟩, mem_univ _⟩
  have hrectU : uIcc 0 t ×ˢ Icc (x - |t|) (x + |t|) ⊆ Icc 0 T ×ˢ univ := by
    rw [uIcc_of_le ht.1]; exact fun q hq ↦ ⟨⟨hq.1.1, hq.1.2.trans ht.2⟩, mem_univ _⟩
  have hm₁ : ContinuousOn (Function.uncurry fun s y ↦ c₁ * w₁ s y) (Icc 0 T ×ˢ univ) :=
    continuousOn_const.mul hw₁
  have hm₂ : ContinuousOn (Function.uncurry fun s y ↦ c₂ * w₂ s y) (Icc 0 T ×ˢ univ) :=
    continuousOn_const.mul hw₂
  have hmono := duhamelWeightOp_mono (a := a) ht.1 (hv.mono hrectIcc)
    ((continuousOn_uncurry_add hm₁ hm₂).mono hrectIcc) fun s hs y _ ↦
      hle s ⟨hs.1, hs.2.trans ht.2⟩ y
  rwa [duhamelWeightOp_add (hm₁.mono hrectU) (hm₂.mono hrectU),
    duhamelWeightOp_smul, duhamelWeightOp_smul] at hmono

private lemma picard_zero_step {p a R T ε M C : ℝ} (hp : 1 < p) (hR : 1 ≤ R)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Icc (-R) R) (hg_supp : tsupport g ⊆ Icc (-R) R)
    (hg_zero : ∫ x : ℝ, g x = 0) (hT : 0 ≤ T) (hε : 0 < ε) (hM : 0 < M) (hC : 0 < C)
    (hM₀ : weightedSupNorm a R T
      (duhamelWeightOp a (fun s y ↦ |TauCeti.PDE.dAlembert f g s y| ^ p)) ≤ M)
    (hC_nl : ∀ U : ℝ → ℝ → ℝ, IsConeContinuous R T U →
      weightedSupNorm a R T (duhamelWeightOp a (fun s y ↦ |U s y| ^ p)) ≤
        C * (weightedSupNorm a R T U) ^ p * factorE p a R T)
    (hconv1 : 2 ^ (p ^ 2 + p) * C * M ^ (p - 1) * ε ^ (p * (p - 1)) * factorE p a R T ≤ 1)
    {V : ℝ → ℝ → ℝ} (hV : IsConeContinuous R T V)
    (hV_bd : weightedSupNorm a R T V ≤ 2 ^ (p + 1) * M * ε ^ p) :
    let ΦV := duhamelWeightOp a (fun s y ↦ |V s y + ε * TauCeti.PDE.dAlembert f g s y| ^ p)
    IsConeContinuous R T ΦV ∧ weightedSupNorm a R T ΦV ≤ 2 ^ (p + 1) * M * ε ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let u0 : ℝ → ℝ → ℝ := TauCeti.PDE.dAlembert f g
  have hu0_cont : Continuous (Function.uncurry u0) :=
    (TauCeti.PDE.contDiff_dAlembert hf hg).continuous
  have hu0_supp : ∀ s : ℝ, 0 ≤ s → ∀ y : ℝ, s + R < |y| → u0 s y = 0 :=
    fun s hs y hy ↦ dAlembert_eq_zero_of_huygens (by linarith) hf.continuous hf_supp hg_supp
      hg_zero hs (Or.inl hy)
  let W_sum : ℝ → ℝ → ℝ := fun s y ↦ |V s y + ε * u0 s y| ^ p
  have hWsum_c : ContinuousOn (Function.uncurry W_sum) (Icc 0 T ×ˢ univ) :=
    (Real.continuous_rpow_const hp0.le).comp_continuousOn
      (hV.1.add (continuous_const.mul hu0_cont).continuousOn).abs
  refine ⟨duhamelWeightOp_cone_props a R hT hWsum_c fun s hs y hy ↦ by
    change |V s y + ε * u0 s y| ^ p = 0
    rw [hV.2 s hs y hy, hu0_supp s hs.1 y hy, mul_zero, add_zero, abs_zero,
      Real.zero_rpow hp0.ne'], ?_⟩
  let wV : ℝ → ℝ → ℝ := fun s y ↦ |V s y| ^ p
  let w0 : ℝ → ℝ → ℝ := fun s y ↦ |u0 s y| ^ p
  have hwV_c : ContinuousOn (Function.uncurry wV) (Icc 0 T ×ˢ univ) :=
    (Real.continuous_rpow_const hp0.le).comp_continuousOn hV.1.abs
  have hw0_c : ContinuousOn (Function.uncurry w0) (Icc 0 T ×ˢ univ) :=
    ((Real.continuous_rpow_const hp0.le).comp hu0_cont.abs).continuousOn
  have hF₁ := duhamelWeightOp_cone_props a R hT hwV_c fun s hs y hy ↦ by
    dsimp [wV]; rw [hV.2 s hs y hy, abs_zero, Real.zero_rpow hp0.ne']
  have hF₀ := duhamelWeightOp_cone_props a R hT hw0_c fun s hs y hy ↦ by
    dsimp [w0]; rw [hu0_supp s hs.1 y hy, abs_zero, Real.zero_rpow hp0.ne']
  have hstep1 := weightedSupNorm_duhamel_linear_comb2 a hR hT (2 ^ p) (2 ^ p * ε ^ p)
    (by positivity) (by positivity) (duhamelWeightOp a W_sum) hF₁ hF₀ fun t ht x ↦ by
      rw [abs_of_nonneg (duhamelWeightOp_nonneg ht.1 fun _ _ _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) p)]
      exact duhamelWeightOp_le_linear_comb2 a hWsum_c hwV_c hw0_c (fun s _ y ↦ by
        dsimp [W_sum, wV, w0]
        refine (rpow_abs_add_le hp0.le (V s y) (ε * u0 s y)).trans_eq ?_
        rw [abs_mul, abs_of_pos hε, Real.mul_rpow hε.le (abs_nonneg _)]; ring) ht x
  have hF₁_le : weightedSupNorm a R T (duhamelWeightOp a wV) ≤
      C * (2 ^ (p + 1) * M * ε ^ p) ^ p * factorE p a R T :=
    (hC_nl V hV).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (weightedSupNorm_nonneg hT hR V) hV_bd hp0.le) hC.le)
      (factorE_pos hR hT).le)
  have halg : 2 ^ p * (C * (2 ^ (p + 1) * M * ε ^ p) ^ p * factorE p a R T) =
      (2 ^ (p ^ 2 + p) * C * M ^ (p - 1) * ε ^ (p * (p - 1)) * factorE p a R T) *
        (2 ^ p * M * ε ^ p) := by
    have h2_pow : (2 : ℝ) ^ p * ((2 : ℝ) ^ (p + 1)) ^ p =
        (2 : ℝ) ^ (p ^ 2 + p) * (2 : ℝ) ^ p := by
      rw [← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 1; ring
    have hM_pow : M ^ p = M ^ (p - 1) * M := by
      nth_rw 1 [show p = (p - 1) + 1 by ring]; exact Real.rpow_add_one hM.ne' (p - 1)
    have hε_pow : (ε ^ p) ^ p = ε ^ (p * (p - 1)) * ε ^ p := by
      rw [← Real.rpow_mul hε.le, ← Real.rpow_add hε]; congr 1; ring
    rw [Real.mul_rpow (mul_nonneg (by positivity) hM.le) (Real.rpow_nonneg hε.le p),
      Real.mul_rpow (by positivity) hM.le, hM_pow, hε_pow,
      show 2 ^ p * (C * ((2 ^ (p + 1)) ^ p * (M ^ (p - 1) * M) *
          (ε ^ (p * (p - 1)) * ε ^ p)) * factorE p a R T) =
        (2 ^ p * (2 ^ (p + 1)) ^ p) * C * M ^ (p - 1) * M *
          ε ^ (p * (p - 1)) * ε ^ p * factorE p a R T by ring, h2_pow]
    ring
  refine hstep1.trans ((add_le_add (mul_le_mul_of_nonneg_left hF₁_le (by positivity))
    (mul_le_mul_of_nonneg_left hM₀ (by positivity))).trans ?_)
  rw [halg]
  exact (add_le_add_left (mul_le_mul_of_nonneg_right hconv1 (by positivity)) _).trans_eq
    (by rw [Real.rpow_add_one two_pos.ne' p]; ring)

private lemma picard_zero_contraction {p a R T ε M C : ℝ} (hp : 1 < p) (hR : 1 ≤ R)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hT : 0 ≤ T) (hε : 0 < ε) (hC : 0 < C)
    (hM₁ : ∀ U : ℝ → ℝ → ℝ, IsConeContinuous R T U →
      weightedSupNorm a R T
        (duhamelWeightOp a (fun s y ↦ |TauCeti.PDE.dAlembert f g s y| ^ (p - 1) * |U s y|)) ≤
        M * (weightedSupNorm a R T U * factorD a R T))
    (hC_nl : ∀ U : ℝ → ℝ → ℝ, IsConeContinuous R T U →
      weightedSupNorm a R T (duhamelWeightOp a (fun s y ↦ |U s y| ^ p)) ≤
        C * (weightedSupNorm a R T U) ^ p * factorE p a R T)
    (hconv2 :
      3 ^ (p - 1) * p * C * 2 * (2 ^ (p + 1) * M * ε ^ p) ^ (p - 1) * factorE p a R T +
        3 ^ (p - 1) * p * M * ε ^ (p - 1) * factorD a R T ≤ 1 / 2)
    {V₁ V₂ : ℝ → ℝ → ℝ} (hV₁ : IsConeContinuous R T V₁)
    (hV₁_bd : weightedSupNorm a R T V₁ ≤ 2 ^ (p + 1) * M * ε ^ p)
    (hV₂ : IsConeContinuous R T V₂)
    (hV₂_bd : weightedSupNorm a R T V₂ ≤ 2 ^ (p + 1) * M * ε ^ p) :
    weightedSupNorm a R T
        (duhamelWeightOp a (fun s y ↦ |V₁ s y + ε * TauCeti.PDE.dAlembert f g s y| ^ p) -
          duhamelWeightOp a (fun s y ↦ |V₂ s y + ε * TauCeti.PDE.dAlembert f g s y| ^ p)) ≤
      (1 / 2) * weightedSupNorm a R T (V₁ - V₂) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  let S : Set (ℝ × ℝ) := Icc 0 T ×ˢ univ
  let u0 : ℝ → ℝ → ℝ := TauCeti.PDE.dAlembert f g
  have hu0_cont : Continuous (Function.uncurry u0) :=
    (TauCeti.PDE.contDiff_dAlembert hf hg).continuous
  let W : ℝ → ℝ → ℝ := V₁ - V₂
  have hW : IsConeContinuous R T W := hV₁.sub hV₂
  let P₁ : ℝ → ℝ → ℝ := fun s y ↦ |V₁ s y + ε * u0 s y| ^ p
  let P₂ : ℝ → ℝ → ℝ := fun s y ↦ |V₂ s y + ε * u0 s y| ^ p
  have hP₁_c : ContinuousOn (Function.uncurry P₁) S :=
    (Real.continuous_rpow_const hp0.le).comp_continuousOn
      (hV₁.1.add (continuous_const.mul hu0_cont).continuousOn).abs
  have hP₂_c : ContinuousOn (Function.uncurry P₂) S :=
    (Real.continuous_rpow_const hp0.le).comp_continuousOn
      (hV₂.1.add (continuous_const.mul hu0_cont).continuousOn).abs
  let q₁ : ℝ → ℝ → ℝ := fun s y ↦ |V₁ s y| ^ (p - 1) * |W s y|
  let q₂ : ℝ → ℝ → ℝ := fun s y ↦ |V₂ s y| ^ (p - 1) * |W s y|
  let q₃ : ℝ → ℝ → ℝ := fun s y ↦ |u0 s y| ^ (p - 1) * |W s y|
  have hq₁_c : ContinuousOn (Function.uncurry q₁) S :=
    ((Real.continuous_rpow_const hp1).comp_continuousOn hV₁.1.abs).mul hW.1.abs
  have hq₂_c : ContinuousOn (Function.uncurry q₂) S :=
    ((Real.continuous_rpow_const hp1).comp_continuousOn hV₂.1.abs).mul hW.1.abs
  have hq₃_c : ContinuousOn (Function.uncurry q₃) S :=
    (((Real.continuous_rpow_const hp1).comp hu0_cont.abs).continuousOn).mul hW.1.abs
  have hG₁ := duhamelWeightOp_cone_props a R hT hq₁_c fun s hs y hy ↦ by
    dsimp [q₁]; rw [hW.2 s hs y hy, abs_zero, mul_zero]
  have hG₂ := duhamelWeightOp_cone_props a R hT hq₂_c fun s hs y hy ↦ by
    dsimp [q₂]; rw [hW.2 s hs y hy, abs_zero, mul_zero]
  have hG₃ := duhamelWeightOp_cone_props a R hT hq₃_c fun s hs y hy ↦ by
    dsimp [q₃]; rw [hW.2 s hs y hy, abs_zero, mul_zero]
  let k₁ : ℝ := 3 ^ (p - 1) * p
  let k₂ : ℝ := 3 ^ (p - 1) * p * ε ^ (p - 1)
  have hstep := weightedSupNorm_duhamel_linear_comb2 a hR hT k₁ k₂ (by positivity) (by positivity)
    (duhamelWeightOp a P₁ - duhamelWeightOp a P₂) (hG₁.add hG₂) hG₃ fun t ht x ↦ by
      have hrectIcc : Icc 0 t ×ˢ Icc (x - t) (x + t) ⊆ S :=
        fun q hq ↦ ⟨⟨hq.1.1, hq.1.2.trans ht.2⟩, mem_univ _⟩
      have hrectU : uIcc 0 t ×ˢ Icc (x - |t|) (x + |t|) ⊆ S := by
        rw [uIcc_of_le ht.1]; exact fun q hq ↦ ⟨⟨hq.1.1, hq.1.2.trans ht.2⟩, mem_univ _⟩
      change |duhamelWeightOp a P₁ t x - duhamelWeightOp a P₂ t x| ≤
        k₁ * (duhamelWeightOp a q₁ t x + duhamelWeightOp a q₂ t x) + k₂ * duhamelWeightOp a q₃ t x
      rw [← duhamelWeightOp_add (hq₁_c.mono hrectU) (hq₂_c.mono hrectU),
        ← duhamelWeightOp_sub (hP₁_c.mono hrectU) (hP₂_c.mono hrectU)]
      have hsubP_c : ContinuousOn (Function.uncurry (P₁ - P₂)) S :=
        continuousOn_uncurry_sub hP₁_c hP₂_c
      exact (abs_duhamelWeightOp_le_duhamelWeightOp_abs ht.1 (hsubP_c.mono hrectIcc)).trans <|
        duhamelWeightOp_le_linear_comb2 a (continuousOn_uncurry_abs hsubP_c)
          (continuousOn_uncurry_add hq₁_c hq₂_c) hq₃_c
          (fun s _ y ↦ (abs_rpow_sub_abs_rpow_three_le hp hε.le (V₁ s y) (V₂ s y)
            (u0 s y)).trans_eq (by dsimp [q₁, q₂, q₃, W, k₁, k₂]; ring)) ht x
  have hW_nn : 0 ≤ weightedSupNorm a R T W := weightedSupNorm_nonneg hT hR W
  let B_rad : ℝ := 2 ^ (p + 1) * M * ε ^ p
  have hq_bd : ∀ {V : ℝ → ℝ → ℝ}, IsConeContinuous R T V → weightedSupNorm a R T V ≤ B_rad →
      weightedSupNorm a R T (duhamelWeightOp a fun s y ↦ |V s y| ^ (p - 1) * |W s y|) ≤
        C * (B_rad ^ (p - 1) * weightedSupNorm a R T W) * factorE p a R T :=
    fun hVc hVb ↦ (weightedSupNorm_duhamelWeightOp_rpow_mul_le hp hR hT hC.le hC_nl
      hVc hW).trans <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (weightedSupNorm_nonneg hT hR _) hVb hp1)
          hW_nn) hC.le) (factorE_pos hR hT).le
  refine hstep.trans ((add_le_add
    (mul_le_mul_of_nonneg_left ((weightedSupNorm_add_le hR hT hG₁.1 hG₁.2 hG₂.1 hG₂.2).trans
      (add_le_add (hq_bd hV₁ hV₁_bd) (hq_bd hV₂ hV₂_bd))) (by positivity))
    (mul_le_mul_of_nonneg_left (hM₁ W hW) (by positivity))).trans ?_)
  exact (le_of_eq (by dsimp [k₁, k₂]; ring)).trans (mul_le_mul_of_nonneg_right hconv2 hW_nn)

/-! ### Section 3: Simultaneous convergence parameter selection across all `a ∈ ℝ` -/

private lemma le_mul_rpow_neg_of_le {A B μ ε : ℝ} (hA : 0 < A) (hB : 0 < B) (hμ : 0 < μ)
    (hε : 0 < ε) (hle : ε ≤ (A / B) ^ (1 / μ)) : B ≤ A * ε ^ (-μ) := by
  have hpow : ε ^ μ ≤ A / B := by
    refine (Real.rpow_le_rpow hε.le hle hμ.le).trans_eq ?_
    rw [← Real.rpow_mul (div_pos hA hB).le, one_div_mul_cancel hμ.ne', Real.rpow_one]
  rw [Real.rpow_neg hε.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hε μ)]
  calc B * ε ^ μ ≤ B * (A / B) := mul_le_mul_of_nonneg_left hpow hB.le
    _ = A := mul_div_cancel₀ A hB.ne'

private lemma mul_rpow_le_one_of_le {K δ ε : ℝ} (hK : 0 < K) (hδ : 0 < δ) (hε : 0 < ε)
    (hle : ε ≤ (1 / K) ^ (1 / δ)) : K * ε ^ δ ≤ 1 := by
  have hpow : ε ^ δ ≤ 1 / K := by
    refine (Real.rpow_le_rpow hε.le hle hδ.le).trans_eq ?_
    rw [← Real.rpow_mul (div_pos one_pos hK).le, one_div_mul_cancel hδ.ne', Real.rpow_one]
  calc K * ε ^ δ ≤ K * (1 / K) := mul_le_mul_of_nonneg_left hpow hK.le
    _ = 1 := mul_one_div_cancel hK.ne'

private lemma mul_rpow_mul_le_one {K r ε F : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (hF : F ≤ (1 / K) * ε ^ (-r)) : K * (ε ^ r * F) ≤ 1 := by
  calc K * (ε ^ r * F)
      ≤ K * (ε ^ r * ((1 / K) * ε ^ (-r))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF (by positivity)) hK.le
    _ = (K * (1 / K)) * (ε ^ r * ε ^ (-r)) := by ring
    _ = 1 := by
        rw [mul_one_div_cancel hK.ne', ← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero, one_mul]

private lemma exists_zero_gauge_params {p : ℝ} (hp : 1 < p) (a : ℝ) {R K_E K_D : ℝ}
    (hR : 1 ≤ R) (hKE : 0 < K_E) (hKD : 0 < K_D) :
    ∃ ε₂ > 0, ∃ c > 0, ∀ ε, 0 < ε → ε ≤ ε₂ →
      R ≤ lifespanZeroBound p a c ε ∧
      K_E * (ε ^ (p * (p - 1)) * factorE p a R (lifespanZeroBound p a c ε)) ≤ 1 ∧
      K_D * (ε ^ (p - 1) * factorD a R (lifespanZeroBound p a c ε)) ≤ 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hR_pos : 0 < R := by linarith
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have h1pa : 0 < 1 - p * a := by nlinarith
    let A_c : ℝ := 1 / (K_E * 3 ^ (1 - p * a))
    have hAc : 0 < A_c := div_pos one_pos (mul_pos hKE (Real.rpow_pos_of_pos (by norm_num) _))
    let c : ℝ := A_c ^ (1 / (1 - p * a))
    have hc : 0 < c := Real.rpow_pos_of_pos hAc _
    have hc_pow : c ^ (1 - p * a) = A_c := by
      dsimp [c]; rw [← Real.rpow_mul hAc.le, one_div_mul_cancel h1pa.ne', Real.rpow_one]
    let μ : ℝ := p * (p - 1) / (1 - p * a)
    have hμ : 0 < μ := div_pos (mul_pos hp0 hp1) h1pa
    let δ : ℝ := (p - 1) / (1 - p * a)
    let B_D : ℝ := K_D * (3 * c) ^ (-a)
    have hBD : 0 < B_D := mul_pos hKD (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨min ((c / R) ^ (1 / μ)) ((1 / B_D) ^ (1 / δ)),
      lt_min (Real.rpow_pos_of_pos (div_pos hc hR_pos) _)
        (Real.rpow_pos_of_pos (div_pos one_pos hBD) _), c, hc, fun ε hε hε_le ↦ ?_⟩
    let T : ℝ := lifespanZeroBound p a c ε
    have hT_eq : T = c * ε ^ (-μ) := by
      dsimp [T, μ]; rw [lifespanZeroBound_of_lt ha, neg_mul, neg_div]
    have hRT : R ≤ T :=
      hT_eq ▸ le_mul_rpow_neg_of_le hc hR_pos hμ hε (hε_le.trans (min_le_left _ _))
    refine ⟨hRT, ?_, ?_⟩
    · change K_E * (ε ^ (p * (p - 1)) * factorE p a R T) ≤ 1; rw [factorE_of_lt ha]
      refine mul_rpow_mul_le_one hKE hε ?_
      have hE_le : (T + 2 * R) ^ (1 - p * a) ≤ 3 ^ (1 - p * a) * T ^ (1 - p * a) := by
        rw [← Real.mul_rpow (by norm_num) (hR_pos.trans_le hRT).le]
        exact Real.rpow_le_rpow (by linarith) (by linarith) h1pa.le
      refine hE_le.trans_eq ?_
      rw [hT_eq, Real.mul_rpow hc.le (Real.rpow_pos_of_pos hε _).le, ← Real.rpow_mul hε.le, hc_pow,
        show (-μ) * (1 - p * a) = -(p * (p - 1)) by dsimp [μ]; field_simp [h1pa.ne'] ]
      dsimp [A_c]
      field_simp [hKE.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (1 - p * a)).ne']
    · change K_D * (ε ^ (p - 1) * factorD a R T) ≤ 1; rw [factorD_of_lt ha]
      have hD_le : (T + 2 * R) ^ (-a) ≤ (3 * c) ^ (-a) * ε ^ ((-μ) * (-a)) :=
        (Real.rpow_le_rpow (by linarith) (by linarith : T + 2 * R ≤ 3 * T)
          (by linarith)).trans_eq (by
            rw [hT_eq, ← mul_assoc, Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hε _).le,
              ← Real.rpow_mul hε.le])
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD_le (by positivity))
        hKD.le).trans ?_
      rw [show K_D * (ε ^ (p - 1) * ((3 * c) ^ (-a) * ε ^ ((-μ) * (-a)))) =
          B_D * (ε ^ (p - 1) * ε ^ ((-μ) * (-a))) by dsimp [B_D]; ring, ← Real.rpow_add hε,
        show (p - 1) + (-μ) * (-a) = δ by dsimp [μ, δ]; field_simp [h1pa.ne']; ring]
      exact mul_rpow_le_one_of_le hBD (div_pos hp1 h1pa) hε (hε_le.trans (min_le_right _ _))
  · let c : ℝ := 1 / (2 ^ (p + 1) * K_E)
    have hc : 0 < c := div_pos one_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) hKE)
    let κ : ℝ := 1 / (2 * K_D)
    obtain ⟨ξ₀, hξ₀_pos, hξ₀⟩ := Real.exists_pos_forall_le_invMulLogPow_and_le_exp_sub_two
      hp0 hc (div_pos one_pos (mul_pos two_pos hKD)) R
    refine ⟨(1 / ξ₀) ^ (1 / (p - 1)), Real.rpow_pos_of_pos (div_pos one_pos hξ₀_pos) _, c, hc,
      fun ε hε hε_le ↦ ?_⟩
    let ξ : ℝ := ε ^ (-(p - 1))
    obtain ⟨hR_le_ξ, hT_exp⟩ := hξ₀ ξ
      (by simpa [ξ] using le_mul_rpow_neg_of_le one_pos hξ₀_pos hp1 hε hε_le)
    have hξ_pow : c * ξ ^ p = c * ε ^ (-p * (p - 1)) := by
      dsimp [ξ]; rw [← Real.rpow_mul hε.le]; congr 2; ring
    let T : ℝ := lifespanZeroBound p 0 c ε
    have hT_eq : T = Real.invMulLogPow p (c * ξ ^ p) := by
      dsimp [T]; rw [lifespanZeroBound_of_zero rfl, hξ_pow]
    have hRT : R ≤ T := hT_eq ▸ hR_le_ξ
    have hlog_2T : Real.log (T + 3 * R) ≤ 2 * Real.log (2 + T) := by
      have h1 := Real.log_le_log (by linarith)
        (by nlinarith [sq_nonneg T] : T + 3 * R ≤ (2 + T) ^ 2)
      rwa [Real.log_pow, Nat.cast_two] at h1
    refine ⟨hRT, ?_, ?_⟩
    · change K_E * (ε ^ (p * (p - 1)) * factorE p 0 R T) ≤ 1; rw [factorE_of_zero rfl]
      refine mul_rpow_mul_le_one hKE hε ?_
      have hlog_pow : (Real.log (T + 3 * R)) ^ p ≤ 2 ^ p * (Real.log (2 + T)) ^ p :=
        (Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog_2T hp0.le).trans_eq
          (Real.mul_rpow zero_le_two (Real.log_nonneg (by linarith)))
      refine (mul_le_mul (by linarith : T + R ≤ 2 * T) hlog_pow
        (Real.rpow_nonneg (Real.log_nonneg (by linarith)) p) (by linarith)).trans_eq ?_
      rw [show (2 * T) * (2 ^ p * (Real.log (2 + T)) ^ p) = 2 ^ (p + 1) * Real.mulLogPow p T by
          rw [Real.mulLogPow_def, Real.rpow_add_one two_pos.ne' p]; ring,
        hT_eq, hξ_pow,
        Real.mulLogPow_invMulLogPow hp0.le (mul_pos hc (Real.rpow_pos_of_pos hε _)).le, neg_mul]
      dsimp [c]; field_simp [(Real.rpow_pos_of_pos two_pos (p + 1)).ne', hKE.ne']
    · change K_D * (ε ^ (p - 1) * factorD 0 R T) ≤ 1; rw [factorD_of_zero rfl]
      have h2T_exp : 2 + T ≤ Real.exp (κ * ξ) := by rw [hT_eq]; dsimp [κ]; linarith
      have hlog_κ : Real.log (2 + T) ≤ κ * ξ := by
        simpa [Real.log_exp] using Real.log_le_log (by linarith) h2T_exp
      exact mul_rpow_mul_le_one hKD hε <| hlog_2T.trans
        ((mul_le_mul_of_nonneg_left hlog_κ zero_le_two).trans_eq
          (by dsimp [κ, ξ]; field_simp [hKD.ne']))
  · let c : ℝ := 1 / (2 * K_E)
    have hc : 0 < c := div_pos one_pos (mul_pos two_pos hKE)
    let μ : ℝ := p * (p - 1)
    have hμ : 0 < μ := mul_pos hp0 hp1
    refine ⟨min ((c / R) ^ (1 / μ)) ((1 / K_D) ^ (1 / (p - 1))),
      lt_min (Real.rpow_pos_of_pos (div_pos hc hR_pos) _)
        (Real.rpow_pos_of_pos (div_pos one_pos hKD) _), c, hc, fun ε hε hε_le ↦ ?_⟩
    let T : ℝ := lifespanZeroBound p a c ε
    have hT_eq : T = c * ε ^ (-μ) := by dsimp [T, μ]; rw [lifespanZeroBound_of_gt ha, neg_mul]
    have hRT : R ≤ T :=
      hT_eq ▸ le_mul_rpow_neg_of_le hc hR_pos hμ hε (hε_le.trans (min_le_left _ _))
    refine ⟨hRT, ?_, ?_⟩
    · change K_E * (ε ^ (p * (p - 1)) * factorE p a R T) ≤ 1; rw [factorE_of_gt ha]
      refine mul_rpow_mul_le_one hKE hε ((by linarith : T + R ≤ 2 * T).trans_eq ?_)
      rw [hT_eq]; dsimp [c, μ]; field_simp [hKE.ne']
    · change K_D * (ε ^ (p - 1) * factorD a R T) ≤ 1; rw [factorD_of_gt ha, mul_one]
      exact mul_rpow_le_one_of_le hKD hp1 hε (hε_le.trans (min_le_right _ _))

private lemma exists_picard_zero_params {p : ℝ} (hp : 1 < p) (a : ℝ) {R M C : ℝ}
    (hR : 1 ≤ R) (hM : 0 < M) (hC : 0 < C) :
    ∃ ε₂ > 0, ∃ c > 0, ∀ ε, 0 < ε → ε ≤ ε₂ →
      let T := lifespanZeroBound p a c ε
      R ≤ T ∧
      2 ^ (p ^ 2 + p) * C * M ^ (p - 1) * ε ^ (p * (p - 1)) * factorE p a R T ≤ 1 ∧
      3 ^ (p - 1) * p * C * 2 * (2 ^ (p + 1) * M * ε ^ p) ^ (p - 1) * factorE p a R T +
        3 ^ (p - 1) * p * M * ε ^ (p - 1) * factorD a R T ≤ 1 / 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let K_E1 : ℝ := 2 ^ (p ^ 2 + p) * C * M ^ (p - 1)
  let K_E2 : ℝ := 4 * (2 ^ (p ^ 2) * 3 ^ (p - 1) * p * C * M ^ (p - 1))
  have hKE_pos : 0 < max K_E1 K_E2 := (by positivity : 0 < K_E1).trans_le (le_max_left _ _)
  let K_D : ℝ := 4 * (3 ^ (p - 1) * p * M)
  obtain ⟨ε₂, hε₂, c, hc, hparams⟩ :=
    exists_zero_gauge_params hp a hR hKE_pos (by positivity : 0 < K_D)
  refine ⟨ε₂, hε₂, c, hc, fun ε hε hε_le ↦ ?_⟩
  obtain ⟨hRT, hE, hD⟩ := hparams ε hε hε_le
  let T : ℝ := lifespanZeroBound p a c ε
  have hεE_nn : 0 ≤ ε ^ (p * (p - 1)) * factorE p a R T :=
    mul_nonneg (Real.rpow_nonneg hε.le _) (factorE_pos hR (by linarith)).le
  have hconv1 : K_E1 * (ε ^ (p * (p - 1)) * factorE p a R T) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hεE_nn).trans hE
  have hpow : 2 * (2 ^ (p + 1) * M * ε ^ p) ^ (p - 1) =
      2 ^ (p ^ 2) * M ^ (p - 1) * ε ^ (p * (p - 1)) := by
    rw [Real.mul_rpow (mul_nonneg (by positivity) hM.le) (Real.rpow_nonneg hε.le p),
      Real.mul_rpow (by positivity) hM.le, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hε.le]
    have h2 : 2 * (2 : ℝ) ^ ((p + 1) * (p - 1)) = 2 ^ (p ^ 2) := by
      nth_rw 1 [← Real.rpow_one 2, ← Real.rpow_add two_pos]; congr 1; ring
    rw [← mul_assoc, ← mul_assoc, h2]
  have h4 : K_E2 * (ε ^ (p * (p - 1)) * factorE p a R T) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hεE_nn).trans hE
  have hre1 : 3 ^ (p - 1) * p * C * 2 * (2 ^ (p + 1) * M * ε ^ p) ^ (p - 1) * factorE p a R T =
      (1 / 4) * (K_E2 * (ε ^ (p * (p - 1)) * factorE p a R T)) := by
    rw [show 3 ^ (p - 1) * p * C * 2 * (2 ^ (p + 1) * M * ε ^ p) ^ (p - 1) =
      3 ^ (p - 1) * p * C * (2 * (2 ^ (p + 1) * M * ε ^ p) ^ (p - 1)) by ring, hpow]
    dsimp [K_E2]; ring
  have hre2 : 3 ^ (p - 1) * p * M * ε ^ (p - 1) * factorD a R T =
      (1 / 4) * (K_D * (ε ^ (p - 1) * factorD a R T)) := by dsimp [K_D]; ring
  refine ⟨hRT, by simpa [K_E1, T, mul_assoc] using hconv1, ?_⟩
  change 3 ^ (p - 1) * p * C * 2 * (2 ^ (p + 1) * M * ε ^ p) ^ (p - 1) * factorE p a R T +
    3 ^ (p - 1) * p * M * ε ^ (p - 1) * factorD a R T ≤ 1 / 2
  rw [hre1, hre2]; linarith

/-! ### Section 4: Weighted-norm contraction fixed point and zero-mean lower bound -/

private lemma abs_le_div_of_weightedSupNorm {a R T c_w : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T)
    (hc_w : 0 < c_w)
    (hw_lb : ∀ t ∈ Icc 0 T, ∀ x : ℝ, |x| ≤ T + R → c_w ≤ weightFn a R t |x|)
    {W : ℝ → ℝ → ℝ} (hW : IsConeContinuous R T W) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    |W t x| ≤ weightedSupNorm a R T W / c_w := by
  by_cases hx : |x| ≤ T + R
  · rw [le_div_iff₀ hc_w, mul_comm]
    exact (mul_le_mul_of_nonneg_right (hw_lb t ht x hx) (abs_nonneg _)).trans
      (mul_abs_le_weightedSupNorm hR hW.1 hW.2 ht x)
  · push Not at hx
    rw [hW.2 t ht x (by linarith [ht.2]), abs_zero]
    exact div_nonneg (weightedSupNorm_nonneg hT hR W) hc_w.le

private lemma exists_uniform_limit_of_weighted_geom {a R T B_rad : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T)
    {U : ℕ → ℝ → ℝ → ℝ} (hU0 : U 0 = 0)
    (hU_prop : ∀ n : ℕ, IsConeContinuous R T (U n) ∧ weightedSupNorm a R T (U n) ≤ B_rad)
    (hU_diff : ∀ n : ℕ, weightedSupNorm a R T (U (n + 1) - U n) ≤ B_rad * (1 / 2 : ℝ) ^ n) :
    ∃ U_lim : ℝ → ℝ → ℝ,
      TendstoUniformlyOn (fun N q ↦ U N q.1 q.2) (Function.uncurry U_lim) atTop
        (Icc 0 T ×ˢ univ) ∧
      IsConeContinuous R T U_lim ∧ weightedSupNorm a R T U_lim ≤ B_rad := by
  let S : Set (ℝ × ℝ) := Icc 0 T ×ˢ univ
  obtain ⟨c_w, hc_w, hw_lb⟩ := exists_pos_le_weightFn_on_cone (a := a) hR hT
  have hU_diff_pt : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      |U (n + 1) t x - U n t x| ≤ (B_rad / c_w) * (1 / 2 : ℝ) ^ n := fun n t ht x ↦
    (abs_le_div_of_weightedSupNorm hR hT hc_w hw_lb ((hU_prop (n + 1)).1.sub (hU_prop n).1)
      ht x).trans ((div_le_div_of_nonneg_right (hU_diff n) hc_w.le).trans_eq
        (mul_div_right_comm _ _ _))
  let ΔU : ℕ → ℝ × ℝ → ℝ := fun n q ↦ U (n + 1) q.1 q.2 - U n q.1 q.2
  let U_lim : ℝ → ℝ → ℝ := fun t x ↦ ∑' n : ℕ, ΔU n (t, x)
  have hsum_eq : ∀ N : ℕ, ∀ q : ℝ × ℝ, ∑ n ∈ Finset.range N, ΔU n q = U N q.1 q.2 :=
    fun N q ↦ by simpa [ΔU, hU0] using Finset.sum_range_sub (fun n ↦ U n q.1 q.2) N
  have hu_sum : Summable (fun n : ℕ ↦ (B_rad / c_w) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (B_rad / c_w)
  have hUnif : TendstoUniformlyOn (fun N q ↦ U N q.1 q.2) (Function.uncurry U_lim) atTop S := by
    have ht := tendstoUniformlyOn_tsum_nat hu_sum (f := ΔU) (s := S) fun n q hq ↦ by
      simpa [Real.norm_eq_abs, ΔU] using hU_diff_pt n q.1 hq.1 q.2
    rwa [show (fun N q ↦ ∑ n ∈ Finset.range N, ΔU n q) = fun N q ↦ U N q.1 q.2 from
        funext₂ hsum_eq,
      show (fun q ↦ ∑' n : ℕ, ΔU n q) = Function.uncurry U_lim from rfl] at ht
  refine ⟨U_lim, hUnif,
    ⟨hUnif.continuousOn (Frequently.of_forall fun n ↦ (hU_prop n).1.1), fun t ht x hx ↦ ?_⟩,
    weightedSupNorm_le_of_forall_le hT fun t ht x ↦ ?_⟩
  · have hpt : Tendsto (fun N ↦ U N t x) atTop (𝓝 (U_lim t x)) :=
      hUnif.tendsto_at (x := (t, x)) ⟨ht, mem_univ x⟩
    rw [show (fun N ↦ U N t x) = fun _ ↦ 0 from funext fun n ↦ (hU_prop n).1.2 t ht x hx] at hpt
    exact (tendsto_const_nhds_iff.mp hpt).symm
  · have hpt : Tendsto (fun N ↦ weightFn a R t |x| * |U N t x|) atTop
        (𝓝 (weightFn a R t |x| * |U_lim t x|)) :=
      tendsto_const_nhds.mul
        ((continuous_abs.tendsto _).comp (hUnif.tendsto_at (x := (t, x)) ⟨ht, mem_univ x⟩))
    exact le_of_tendsto hpt (Eventually.of_forall fun N ↦
      (mul_abs_le_weightedSupNorm hR (hU_prop N).1.1 (hU_prop N).1.2 ht x).trans (hU_prop N).2)

private lemma picard_zero_fixedPoint_sol {p a R T_max ε M C : ℝ} (hp : 1 < p) (hR : 1 ≤ R)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Icc (-R) R) (hg_supp : tsupport g ⊆ Icc (-R) R)
    (hg_zero : ∫ x : ℝ, g x = 0) (hRT : R ≤ T_max) (hε : 0 < ε) (hM : 0 < M) (hC : 0 < C)
    (hM₀ : weightedSupNorm a R T_max
      (duhamelWeightOp a (fun s y ↦ |TauCeti.PDE.dAlembert f g s y| ^ p)) ≤ M)
    (hM₁ : ∀ U : ℝ → ℝ → ℝ, IsConeContinuous R T_max U →
      weightedSupNorm a R T_max
        (duhamelWeightOp a (fun s y ↦ |TauCeti.PDE.dAlembert f g s y| ^ (p - 1) * |U s y|)) ≤
        M * (weightedSupNorm a R T_max U * factorD a R T_max))
    (hC_nl : ∀ U : ℝ → ℝ → ℝ, IsConeContinuous R T_max U →
      weightedSupNorm a R T_max (duhamelWeightOp a (fun s y ↦ |U s y| ^ p)) ≤
        C * (weightedSupNorm a R T_max U) ^ p * factorE p a R T_max)
    (hconv1 : 2 ^ (p ^ 2 + p) * C * M ^ (p - 1) * ε ^ (p * (p - 1)) * factorE p a R T_max ≤ 1)
    (hconv2 :
      3 ^ (p - 1) * p * C * 2 * (2 ^ (p + 1) * M * ε ^ p) ^ (p - 1) * factorE p a R T_max +
        3 ^ (p - 1) * p * M * ε ^ (p - 1) * factorD a R T_max ≤ 1 / 2) :
    ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f g T_max u := by
  have hT_pos : 0 < T_max := by linarith
  have hT0 : 0 ≤ T_max := hT_pos.le
  let u0 : ℝ → ℝ → ℝ := TauCeti.PDE.dAlembert f g
  let Φ : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) := fun V ↦
    duhamelWeightOp a (fun s y ↦ |V s y + ε * u0 s y| ^ p)
  let U : ℕ → ℝ → ℝ → ℝ := Nat.rec 0 fun _ prev ↦ Φ prev
  let B_rad : ℝ := 2 ^ (p + 1) * M * ε ^ p
  have hB_pos : 0 < B_rad := by positivity
  have hU_prop :
      ∀ n : ℕ, IsConeContinuous R T_max (U n) ∧ weightedSupNorm a R T_max (U n) ≤ B_rad := by
    intro n; induction n with
    | zero => exact ⟨⟨continuousOn_const, fun _ _ _ _ ↦ rfl⟩, by simp [U, hT0, hB_pos.le]⟩
    | succ n ih =>
      exact picard_zero_step hp hR hf hg hf_supp hg_supp hg_zero hT0 hε hM hC hM₀ hC_nl hconv1
        ih.1 ih.2
  have hU_diff_norm : ∀ n : ℕ,
      weightedSupNorm a R T_max (U (n + 1) - U n) ≤ B_rad * (1 / 2 : ℝ) ^ n := by
    intro n; induction n with
    | zero =>
      have hsub : U (0 + 1) - U 0 = U 1 := sub_zero (U 1)
      rw [hsub, pow_zero, mul_one]; exact (hU_prop 1).2
    | succ n ih =>
      exact (picard_zero_contraction hp hR hf hg hT0 hε hC hM₁ hC_nl hconv2
        (hU_prop (n + 1)).1 (hU_prop (n + 1)).2 (hU_prop n).1 (hU_prop n).2).trans
        ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq (by rw [pow_succ']; ring))
  obtain ⟨U_lim, hUnif, hUlim, hUlim_bd⟩ :=
    exists_uniform_limit_of_weighted_geom hR hT0 rfl hU_prop hU_diff_norm
  obtain ⟨c_w, hc_w, hw_lb⟩ := exists_pos_le_weightFn_on_cone (a := a) hR hT0
  let W₀ : ℝ := weightFn a R 0 0
  have hW₀_pos : 0 < W₀ := weightFn_pos hR le_rfl le_rfl
  have hΦlim := picard_zero_step hp hR hf hg hf_supp hg_supp hg_zero hT0 hε hM hC hM₀ hC_nl
    hconv1 hUlim hUlim_bd
  have hUlim_fp : ∀ t ∈ Icc 0 T_max, ∀ x : ℝ, U_lim t x = Φ U_lim t x := by
    intro t ht x
    rw [← sub_eq_zero, ← abs_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) (abs_nonneg _)
    let δ : ℝ := min (η / 2) (η * c_w / W₀)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hUnif δ
      (lt_min (half_pos hη) (div_pos (mul_pos hη hc_w) hW₀_pos)))
    have hN_norm : weightedSupNorm a R T_max (U N - U_lim) ≤ W₀ * δ :=
      weightedSupNorm_le_of_forall_le hT0 fun s hs y ↦ by
        have hw_le := weightFn_antitone_sum (a := a) hR le_rfl le_rfl
          (by linarith [hs.1, abs_nonneg y] : 0 + 0 ≤ s + |y|)
        have hd := (hN N le_rfl (s, y) ⟨hs, mem_univ y⟩).le
        rw [Real.dist_eq, abs_sub_comm] at hd
        exact mul_le_mul hw_le hd (abs_nonneg _) hW₀_pos.le
    have h1 : weightedSupNorm a R T_max (U (N + 1) - Φ U_lim) ≤ (1 / 2) * (W₀ * δ) :=
      (picard_zero_contraction hp hR hf hg hT0 hε hC hM₁ hC_nl hconv2
        (hU_prop N).1 (hU_prop N).2 hUlim hUlim_bd).trans
        (mul_le_mul_of_nonneg_left hN_norm (by positivity))
    have hΦ_diff : |U (N + 1) t x - Φ U_lim t x| ≤ η / 2 :=
      (abs_le_div_of_weightedSupNorm hR hT0 hc_w hw_lb ((hU_prop (N + 1)).1.sub hΦlim.1)
        ht x).trans <| (div_le_div_of_nonneg_right h1 hc_w.le).trans <|
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hW₀_pos.le) (by positivity))
          hc_w.le).trans_eq (by field_simp [hW₀_pos.ne', hc_w.ne'])
    have hN1 : |U_lim t x - U (N + 1) t x| ≤ η / 2 := by
      have hd := (hN (N + 1) (Nat.le_succ N) (t, x) ⟨ht, mem_univ x⟩).le
      rw [Real.dist_eq] at hd; exact hd.trans (min_le_left _ _)
    exact (abs_sub_le _ _ _).trans ((add_le_add hN1 hΦ_diff).trans_eq (by ring))
  let u : ℝ → ℝ → ℝ := fun t x ↦ ε * u0 t x + U_lim t x
  refine ⟨u, (isWeightedWaveIntegralSol_iff.mpr ⟨hT_pos, ?_, ?_⟩).isWeightedWaveClassicalSol
    hp hf hg⟩
  · exact ((continuous_const.mul
      (TauCeti.PDE.contDiff_dAlembert hf hg).continuous).continuousOn.add hUlim.1).mono
      fun q hq ↦ ⟨Ico_subset_Icc_self hq.1, hq.2⟩
  · intro t ht x
    dsimp only [u]; rw [hUlim_fp t (Ico_subset_Icc_self ht) x]
    exact congrArg _ (duhamelWeightOp_congr fun _ _ _ _ ↦ by rw [add_comm])

/-- **Existence of a classical solution up to `lifespanZeroBound` under zero-mean velocity**: for
`1 < p`, `a : ℝ`, `1 ≤ R`, `f ∈ C²(ℝ)`, and `g ∈ C¹(ℝ)` supported in `[-R, R]` with
`∫ x, g x = 0`, there exist `ε₂ > 0` and `c > 0` (independent of `ε`) such that for every
`0 < ε ≤ ε₂`, the weighted semilinear wave Cauchy problem admits a classical `C²` solution on
`[0, lifespanZeroBound p a c ε) × ℝ`. -/
theorem exists_classicalSol_at_lifespanZeroBound
    {p : ℝ} (hp : 1 < p) (a : ℝ) {R : ℝ} (hR : 1 ≤ R) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (hg_zero : ∫ x : ℝ, g x = 0) :
    ∃ ε₂ > 0, ∃ c > 0, ∀ ε, 0 < ε → ε ≤ ε₂ →
      ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f g (lifespanZeroBound p a c ε) u := by
  obtain ⟨M₀, hM₀_pos, hM₀_est⟩ := exists_pos_weightedSupNorm_duhamelWeightOp_dAlembert_pow_le
    hp a hR hf.continuous hg.continuous hf_supp hg_supp hg_zero
  obtain ⟨M₁, _, hM₁_est⟩ := exists_pos_weightedSupNorm_duhamelWeightOp_dAlembert_mul_le
    hp a hR hf.continuous hg.continuous hf_supp hg_supp hg_zero
  obtain ⟨C, hC_pos, hC_est⟩ := exists_pos_weightedSupNorm_duhamelWeightOp_rpow_le hp a hR
  let M : ℝ := max M₀ M₁
  have hM_pos : 0 < M := hM₀_pos.trans_le (le_max_left _ _)
  obtain ⟨ε₂, hε₂, c, hc, hparams⟩ := exists_picard_zero_params hp a hR hM_pos hC_pos
  refine ⟨ε₂, hε₂, c, hc, fun ε hε hε_le ↦ ?_⟩
  obtain ⟨hRT, hconv1, hconv2⟩ := hparams ε hε hε_le
  have hT0 : 0 ≤ lifespanZeroBound p a c ε := by linarith
  exact picard_zero_fixedPoint_sol hp hR hf hg hf_supp hg_supp hg_zero hRT hε hM_pos hC_pos
    ((hM₀_est _ hT0).trans (le_max_left _ _))
    (fun U hU ↦ (hM₁_est _ hT0 U hU.1 hU.2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (weightedSupNorm_nonneg hT0 hR U) (factorD_pos hR hT0).le)))
    (fun U hU ↦ hC_est _ hT0 U hU.1 hU.2) hconv1 hconv2

/-- **Lower bound on the classical lifespan under zero total initial velocity**: for `1 < p`,
`a : ℝ`, `1 ≤ R`, `f ∈ C²(ℝ)`, and `g ∈ C¹(ℝ)` supported in `[-R, R]` with `∫ x, g x = 0`, there
exist `ε₂ > 0` and `c > 0` (independent of `ε`) such that for all `0 < ε ≤ ε₂` and all
`0 < T ≤ lifespanZeroBound p a c ε`, the weighted semilinear wave Cauchy problem admits a classical
`C²` solution on `[0, T) × ℝ`. -/
theorem exists_classicalSol_lowerBound_zero
    {p : ℝ} (hp : 1 < p) (a : ℝ) {R : ℝ} (hR : 1 ≤ R) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (hg_zero : ∫ x : ℝ, g x = 0) :
    ∃ ε₂ > 0, ∃ c > 0, ∀ ε, 0 < ε → ε ≤ ε₂ → ∀ T, 0 < T → T ≤ lifespanZeroBound p a c ε →
      ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f g T u := by
  obtain ⟨ε₂, hε₂, c, hc, hsol⟩ :=
    exists_classicalSol_at_lifespanZeroBound hp a hR hf hg hf_supp hg_supp hg_zero
  refine ⟨ε₂, hε₂, c, hc, fun ε hε hε_le T hT hT_le ↦ ?_⟩
  obtain ⟨u, hu⟩ := hsol ε hε hε_le
  exact ⟨u, hu.mono hT hT_le⟩

/-! ### Section 5: Two-sided sharp lifespan estimates and smooth bump witnesses -/

private lemma combine_twoSided_lifespan {L : ℝ → ℝ → ℝ} {P : ℝ → ℝ → Prop}
    (hL_pos : ∀ {c ε}, 0 < c → 0 < ε → 0 < L c ε)
    (hL_mono : ∀ {c₁ c₂ ε}, 0 ≤ c₁ → c₁ ≤ c₂ → 0 < ε → L c₁ ε ≤ L c₂ ε)
    (hlow_ex : ∃ ε₁ > 0, ∃ c₁ > 0, ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ T, 0 < T → T ≤ L c₁ ε → P ε T)
    (hup_ex : ∃ ε₃ > 0, ∃ C₂ > 0, ∀ ε, 0 < ε → ε ≤ ε₃ → ∀ T, L C₂ ε ≤ T → ¬ P ε T) :
    ∃ ε₀ > 0, ∃ c₁ > 0, ∃ C₂ > 0, c₁ < C₂ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
      (∀ T, 0 < T → T ≤ L c₁ ε → P ε T) ∧ (∀ T, L C₂ ε ≤ T → ¬ P ε T) := by
  obtain ⟨ε₁, hε₁, c₁, hc₁, hlow⟩ := hlow_ex
  obtain ⟨ε₃, hε₃, C₂, hC₂, hup⟩ := hup_ex
  let ε₀ : ℝ := min ε₁ ε₃
  have hε₀ : 0 < ε₀ := lt_min hε₁ hε₃
  have hlt : c₁ < C₂ := by
    by_contra hge; push Not at hge
    exact hup ε₀ hε₀ (min_le_right _ _) (L C₂ ε₀) le_rfl
      (hlow ε₀ hε₀ (min_le_left _ _) (L C₂ ε₀) (hL_pos hC₂ hε₀) (hL_mono hC₂.le hge hε₀))
  exact ⟨ε₀, hε₀, c₁, hc₁, C₂, hC₂, hlt, fun ε hε hε_le ↦
    ⟨hlow ε hε (hε_le.trans (min_le_left _ _)), hup ε hε (hε_le.trans (min_le_right _ _))⟩⟩

/-- **Two-sided sharp classical lifespan estimate for positive total initial velocity**: for
`1 < p`, `a : ℝ`, `1 ≤ R`, `f ∈ C²(ℝ)`, and `g ∈ C¹(ℝ)` supported in `[-R, R]` with
`0 < ∫ x, g x`, there exist `ε₀ > 0` and `0 < c₁ < C₂` such that for all `0 < ε ≤ ε₀`, a classical
`C²` solution exists on `[0, T) × ℝ` whenever `0 < T ≤ lifespanNonZeroBound p a c₁ ε` and no
classical `C²` solution exists on `[0, T) × ℝ` whenever `lifespanNonZeroBound p a C₂ ε ≤ T`. -/
theorem exists_twoSided_lifespan_nonZero
    {p : ℝ} (hp : 1 < p) (a : ℝ) {R : ℝ} (hR : 1 ≤ R) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (hg_pos : 0 < ∫ x : ℝ, g x) :
    ∃ ε₀ > 0, ∃ c₁ > 0, ∃ C₂ > 0, c₁ < C₂ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
      (∀ T, 0 < T → T ≤ lifespanNonZeroBound p a c₁ ε →
        ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f g T u) ∧
      (∀ T, lifespanNonZeroBound p a C₂ ε ≤ T →
        ¬ ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f g T u) :=
  combine_twoSided_lifespan (fun hc hε ↦ lifespanNonZeroBound_pos hc hε)
    (fun hc₁ hle hε ↦ lifespanNonZeroBound_mono_const hc₁ hle hε)
    (exists_classicalSol_lowerBound_nonZero hp a hR hf hg hf_supp hg_supp)
    (not_exists_classicalSol_upperBound_nonZero hp a hR hf.continuous hf_supp hg_supp hg_pos)

/-- **Two-sided sharp classical lifespan estimate for zero initial velocity**: for `1 < p`, `a : ℝ`,
`1 ≤ R`, `f ∈ C²(ℝ)`, and `g ∈ C¹(ℝ)` supported in `[-R, R]` with `f ≥ 0`, `f ≢ 0`, and `g ≡ 0`,
there exist `ε₀ > 0` and `0 < c₁ < C₂` such that for all `0 < ε ≤ ε₀`, a classical `C²` solution
exists on `[0, T) × ℝ` whenever `0 < T ≤ lifespanZeroBound p a c₁ ε` and no classical `C²` solution
exists on `[0, T) × ℝ` whenever `lifespanZeroBound p a C₂ ε ≤ T`. -/
theorem exists_twoSided_lifespan_zero
    {p : ℝ} (hp : 1 < p) (a : ℝ) {R : ℝ} (hR : 1 ≤ R) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ f x) (hf_ne : ∃ x : ℝ, f x ≠ 0) (hg_zero : ∀ x : ℝ, g x = 0) :
    ∃ ε₀ > 0, ∃ c₁ > 0, ∃ C₂ > 0, c₁ < C₂ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
      (∀ T, 0 < T → T ≤ lifespanZeroBound p a c₁ ε →
        ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f g T u) ∧
      (∀ T, lifespanZeroBound p a C₂ ε ≤ T →
        ¬ ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f g T u) :=
  combine_twoSided_lifespan (fun hc hε ↦ lifespanZeroBound_pos (zero_lt_one.trans hp).le hc hε)
    (fun hc₁ hle hε ↦ lifespanZeroBound_mono_const (zero_lt_one.trans hp).le hc₁ hle hε)
    (exists_classicalSol_lowerBound_zero hp a hR hf hg hf_supp hg_supp (by simp [hg_zero]))
    (not_exists_classicalSol_upperBound_zero hp a hR hf.continuous hf_supp hf_nonneg hf_ne hg_zero)

private lemma unitBump_props :
    let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
    ContDiff ℝ (⊤ : ℕ∞) b ∧ tsupport (b : ℝ → ℝ) ⊆ Set.Icc (-1) 1 ∧
      (∀ x : ℝ, 0 ≤ b x) ∧ (∃ x : ℝ, b x ≠ 0) ∧ 0 < ∫ x : ℝ, b x := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb_supp : tsupport (b : ℝ → ℝ) ⊆ Set.Icc (-1) 1 := fun x hx ↦ by
    rw [b.tsupport_eq, Metric.mem_closedBall, Real.dist_0_eq_abs] at hx; exact abs_le.mp hx
  have hb_ne : ∃ x : ℝ, b x ≠ 0 := ⟨0, by
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [b]; norm_num))]
    exact one_ne_zero⟩
  exact ⟨b.contDiff, hb_supp, b.nonneg', hb_ne, b.integral_pos⟩

/-- **Smooth compactly supported bump witness for the nonzero-mean two-sided lifespan**: for every
`1 < p` and `a : ℝ`, there exist smooth (`C^∞`) initial data `(f, g)` supported in `[-1, 1]` with
`0 < ∫ x, g x` satisfying the two-sided sharp lifespan estimate at scale `lifespanNonZeroBound`. -/
theorem exists_smoothBump_twoSided_lifespan_nonZero {p : ℝ} (hp : 1 < p) (a : ℝ) :
    ∃ f g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
      tsupport f ⊆ Set.Icc (-1) 1 ∧ tsupport g ⊆ Set.Icc (-1) 1 ∧
      0 < (∫ x : ℝ, g x) ∧
      ∃ ε₀ > 0, ∃ c₁ > 0, ∃ C₂ > 0, c₁ < C₂ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
        (∀ T, 0 < T → T ≤ lifespanNonZeroBound p a c₁ ε →
          ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f g T u) ∧
        (∀ T, lifespanNonZeroBound p a C₂ ε ≤ T →
          ¬ ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f g T u) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨hb_smooth, hb_supp, _, _, hb_int⟩ := unitBump_props
  exact ⟨b, b, hb_smooth, hb_smooth, hb_supp, hb_supp, hb_int,
    exists_twoSided_lifespan_nonZero hp a le_rfl b.contDiff b.contDiff hb_supp hb_supp hb_int⟩

/-- **Smooth compactly supported bump witness for the zero-velocity two-sided lifespan**: for every
`1 < p` and `a : ℝ`, there exist smooth (`C^∞`) initial data `(f, g)` supported in `[-1, 1]` with
`f ≥ 0`, `f ≢ 0`, and `g ≡ 0` satisfying the two-sided sharp lifespan estimate at scale
`lifespanZeroBound`. -/
theorem exists_smoothBump_twoSided_lifespan_zero {p : ℝ} (hp : 1 < p) (a : ℝ) :
    ∃ f g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
      tsupport f ⊆ Set.Icc (-1) 1 ∧ tsupport g ⊆ Set.Icc (-1) 1 ∧
      (∀ x : ℝ, 0 ≤ f x) ∧ (∃ x : ℝ, f x ≠ 0) ∧ (∀ x : ℝ, g x = 0) ∧
      ∃ ε₀ > 0, ∃ c₁ > 0, ∃ C₂ > 0, c₁ < C₂ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
        (∀ T, 0 < T → T ≤ lifespanZeroBound p a c₁ ε →
          ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f g T u) ∧
        (∀ T, lifespanZeroBound p a C₂ ε ≤ T →
          ¬ ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f g T u) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨hb_smooth, hb_supp, hb_nn, hb_ne, _⟩ := unitBump_props
  exact ⟨b, fun _ ↦ 0, hb_smooth, contDiff_const, hb_supp, by simp, hb_nn, hb_ne, fun _ ↦ rfl,
    exists_twoSided_lifespan_zero hp a le_rfl b.contDiff contDiff_const hb_supp (by simp)
      hb_nn hb_ne (fun _ ↦ rfl)⟩

end Papers.arxiv_2103_08156
