module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Ahbli, "Closed-form expressions,
   generating function and Mehler-Heine type formula for the associated Meixner polynomials and
   some applications", arXiv:2103.08367 (v1), https://arxiv.org/abs/2103.08367. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.AssociatedMeixner
public import PaperLib.Analysis.OrthogonalPolynomials.MeixnerGenerating
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.AppellF1
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Papers.arxiv_2103_08367.ClosedForm
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.AppellF1Transform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Generating Functions for Associated Meixner Polynomials

Formalization of Section 2.1 generating functions of Khalid Ahbli, *Closed-form expressions,
generating function and Mehler-Heine type formula for the associated Meixner polynomials and some
applications* (`arXiv:2103.08367v1`, lines 174–235), under standard Lean axioms:

1. **First Appell `F₁` generating function (`Theorem 2.2`, `\eqref{gen2_AMP}` and
   `\eqref{gener2_MPP}`)**: analytic continuation from the small disk to the star-convex domain
   `‖t‖ < 1 ∧ ‖c * t‖ < 1 ∧ ‖t * (1 - c) / (1 - c * t)‖ < 1`, automatic satisfaction for
   `0 < c ≤ 1`, counterexample for `c > 1` (`c = 2, t = 9/20`), and errata + repaired ordinary
   generating function for `\eqref{gener2_MPP}` (missing `(β)_n` factor and `c < 1` domain).
2. **Second Appell `F₁` generating function (`\eqref{gen_AMP}`), `c = 1` specialization `(2.10)`,
   `γ = 0` exponential specialization `\eqref{gener_MPP}`, and Euler integral representation
   `\eqref{int_repr_gener_AMP}`**.
3. **Corollary 2.1 (`(2.13)` and `\eqref{gen_MP}`, `(2.14)`)**: bilinear Meixner expansion,
   weighted Meixner generating function away from nonpositive integer `γ`, `n = 0`-repaired
   version valid at `γ = 0`, errata at `γ = -1` and `‖t‖ ≥ 1`, and joint non-vacuity witness.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08367

open Filter Finset Hypergeometric Polynomial
open scoped Nat Topology NNReal ENNReal

/-! ### Private Domain, Analyticity, and Series Helpers -/

section Helpers

private lemma ascPochhammer_eval_ne_zero_forall {a : ℂ} (ha : ∀ k : ℕ, a + (k : ℂ) ≠ 0)
    (n : ℕ) : (ascPochhammer ℂ n).eval a ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, h0⟩
  exact ha k (by linear_combination h0)

private lemma continuous_ascPochhammer_eval_add (a : ℂ) (n : ℕ) :
    Continuous (fun z : ℂ ↦ (ascPochhammer ℂ n).eval (z + a)) := by
  induction n with
  | zero => simp [continuous_const]
  | succ k ih =>
    simp only [ascPochhammer_succ_eval]
    exact ih.mul (by fun_prop)

private lemma appellF1_first_zero (b₁ b₂ c x y : ℂ) : appellF1 0 b₁ b₂ c x y = 1 := by
  rw [appellF1_eq_tsum_prod, tsum_eq_single (0, 0)]
  · simp [ordinaryHypergeometricCoefficient]
  · rintro ⟨m, n⟩ hne
    have hmn : m + n ≠ 0 := fun h ↦ hne (Prod.ext (by omega) (by omega))
    simp [appellF1Coeff_apply, ascPochhammer_ne_zero_eval_zero ℂ hmn]

private lemma eq_zero_of_hasSum_pow_zero {R : ℝ} (hR : 0 < R) {d : ℕ → ℂ}
    (hd : ∀ z : ℂ, ‖z‖ < R → HasSum (fun n : ℕ ↦ d n * z ^ n) 0) (n : ℕ) : d n = 0 := by
  have hit := Complex.iteratedDeriv_powerSeries hR n hd (z := 0) (by simpa)
  have h0 : iteratedDeriv n (fun _ : ℂ ↦ (0 : ℂ)) 0 = 0 := by cases n <;> simp
  rw [tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk]), zero_add, Nat.descFactorial_self,
    pow_zero, mul_one, h0] at hit
  exact (mul_eq_zero.mp hit.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

private lemma summable_norm_of_hasSum_ball {R : ℝ} (hR : 0 < R) {c : ℕ → ℂ} {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ < R → HasSum (fun n : ℕ ↦ c n * w ^ n) (g w))
    {t : ℂ} (ht : ‖t‖ < R) : Summable (fun n : ℕ ↦ ‖c n * t ^ n‖) := by
  let r : ℝ := (‖t‖ + R) / 2
  have htr : ‖t‖ < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg t) htr
  have hr_norm : ‖(r : ℂ)‖ < R := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hrR
  have htend : Tendsto (fun n : ℕ ↦ ‖c n * (r : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa using (hg r hr_norm).summable.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  let B : ℝ := 1 + ∑ k ∈ range N, ‖c k * (r : ℂ) ^ k‖
  have hB : ∀ n : ℕ, ‖c n * (r : ℂ) ^ n‖ ≤ B := fun n ↦ by
    have hnn : 0 ≤ ∑ k ∈ range N, ‖c k * (r : ℂ) ^ k‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
    by_cases hn : n < N
    · exact (single_le_sum (f := fun k ↦ ‖c k * (r : ℂ) ^ k‖)
        (fun _ _ ↦ norm_nonneg _) (mem_range.mpr hn)).trans (by dsimp [B]; linarith)
    · have h1 : ‖c n * (r : ℂ) ^ n‖ < 1 := by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN n (not_lt.mp hn)
      dsimp [B]; linarith
  refine ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg t) hr0.le)
    ((div_lt_one hr0).mpr htr)).mul_left B).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_pow]
  have hcr : ‖c n‖ * r ^ n ≤ B := by
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le] using hB n
  calc ‖c n‖ * ‖t‖ ^ n = ‖c n‖ * (r * (‖t‖ / r)) ^ n := by
        rw [mul_div_cancel₀ _ hr0.ne']
    _ = (‖c n‖ * r ^ n) * (‖t‖ / r) ^ n := by rw [mul_pow]; ring
    _ ≤ B * (‖t‖ / r) ^ n := mul_le_mul_of_nonneg_right hcr (by positivity)

private lemma mobius_norm_mul_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (z : ℂ) {u : ℂ}
    (hu : ‖u‖ < 1) : ‖(t : ℂ) * z / (1 - (t : ℂ) * u)‖ ≤ ‖z / (1 - u)‖ := by
  have htu : ‖(t : ℂ) * u‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
    exact (mul_le_of_le_one_left (norm_nonneg u) ht1).trans_lt hu
  have h1u : 0 < ‖1 - u‖ := by
    linarith [norm_sub_norm_le (1 : ℂ) u, (norm_one : ‖(1 : ℂ)‖ = 1)]
  have h1tu : 0 < ‖1 - (t : ℂ) * u‖ := by
    linarith [norm_sub_norm_le (1 : ℂ) ((t : ℂ) * u), (norm_one : ‖(1 : ℂ)‖ = 1)]
  have hden : t * ‖1 - u‖ ≤ ‖1 - (t : ℂ) * u‖ := by
    rw [← sq_le_sq₀ (mul_nonneg ht0 h1u.le) h1tu.le, mul_pow,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hre : u.re < 1 := lt_of_le_of_lt (Complex.re_le_norm u) hu
    have hpos : 0 ≤ (1 - t) * (1 + t - 2 * t * u.re) :=
      mul_nonneg (sub_nonneg.mpr ht1) (by nlinarith)
    linarith
  rw [norm_div, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0,
    div_le_div_iff₀ h1tu h1u]
  calc t * ‖z‖ * ‖1 - u‖ = ‖z‖ * (t * ‖1 - u‖) := by ring
    _ ≤ ‖z‖ * ‖1 - (t : ℂ) * u‖ := mul_le_mul_of_nonneg_left hden (norm_nonneg z)

private lemma isOpen_assocMeixner_gf_domain (c : ℂ) :
    IsOpen {w : ℂ | ‖w‖ < 1 ∧ ‖c * w‖ < 1 ∧ ‖w * (1 - c) / (1 - c * w)‖ < 1} := by
  let S : Set ℂ := {w : ℂ | ‖w‖ < 1 ∧ ‖c * w‖ < 1}
  have hS : IsOpen S := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (continuous_const.mul continuous_id).norm continuous_const)
  have hcont : ContinuousOn (fun w : ℂ ↦ w * (1 - c) / (1 - c * w)) S := fun w hw ↦ by
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_id.mul continuousAt_const).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) ?_
    intro h0
    have hcw : c * w = 1 := (sub_eq_zero.mp h0).symm
    have h1 : ‖c * w‖ = 1 := by rw [hcw, norm_one]
    linarith [hw.2]
  have heq : {w : ℂ | ‖w‖ < 1 ∧ ‖c * w‖ < 1 ∧ ‖w * (1 - c) / (1 - c * w)‖ < 1} =
      S ∩ (fun w : ℂ ↦ w * (1 - c) / (1 - c * w)) ⁻¹' Metric.ball 0 1 := by
    ext w
    simp [S, Metric.mem_ball, dist_zero_right, and_assoc]
  rw [heq]
  exact hcont.isOpen_inter_preimage hS Metric.isOpen_ball

private lemma starConvex_assocMeixner_gf_domain (c : ℂ) :
    StarConvex ℝ (0 : ℂ) {w : ℂ | ‖w‖ < 1 ∧ ‖c * w‖ < 1 ∧ ‖w * (1 - c) / (1 - c * w)‖ < 1} := by
  intro w ⟨hw1, hcw1, hmob⟩ a b ha hb hab
  have hb1 : b ≤ 1 := by linarith
  simp only [smul_zero, zero_add, Complex.real_smul, Set.mem_ofPred_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb]
    exact (mul_le_of_le_one_left (norm_nonneg w) hb1).trans_lt hw1
  · rw [show c * ((b : ℂ) * w) = (b : ℂ) * (c * w) by ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hb]
    exact (mul_le_of_le_one_left (norm_nonneg (c * w)) hb1).trans_lt hcw1
  · rw [show (b : ℂ) * w * (1 - c) / (1 - c * ((b : ℂ) * w)) =
        (b : ℂ) * (w * (1 - c)) / (1 - (b : ℂ) * (c * w)) by ring]
    exact (mobius_norm_mul_le hb hb1 (w * (1 - c)) hcw1).trans_lt hmob

private lemma natCast_mul_rpow_sub_one_le {R R' : ℝ} (hR : 0 < R) (hRR' : R < R') (k : ℕ) :
    (k : ℝ) * R ^ (k - 1) ≤ (R' - R)⁻¹ * R' ^ k := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero, mul_one, inv_nonneg]
    linarith
  | succ m =>
    have hsub : 0 < R' - R := sub_pos.mpr hRR'
    have hx : (-2 : ℝ) ≤ (R' - R) / R := by linarith [div_pos hsub hR]
    have hbern := one_add_mul_le_pow hx (m + 1)
    have hadd : 1 + (R' - R) / R = R' / R := by field_simp [hR.ne']; ring
    rw [hadd, div_pow] at hbern
    have hmul := mul_le_mul_of_nonneg_right hbern (pow_pos hR (m + 1)).le
    have hpow_eq : ((m + 1 : ℕ) : ℝ) * ((R' - R) / R) * R ^ (m + 1) =
        (R' - R) * (((m + 1 : ℕ) : ℝ) * R ^ m) := by
      rw [pow_succ]; field_simp [hR.ne']
    have hdiv_eq : R' ^ (m + 1) / R ^ (m + 1) * R ^ (m + 1) = R' ^ (m + 1) :=
      div_mul_cancel₀ _ (pow_ne_zero (m + 1) hR.ne')
    rw [add_mul, one_mul, hpow_eq, hdiv_eq] at hmul
    have hle : (R' - R) * (((m + 1 : ℕ) : ℝ) * R ^ m) ≤ R' ^ (m + 1) := by
      linarith [pow_pos hR (m + 1)]
    rw [Nat.add_sub_cancel, ← div_eq_inv_mul, le_div_iff₀' hsub]
    exact hle

private lemma analyticOnNhd_appellF1_comp (a b₁ b₂ c : ℂ) {U : Set ℂ} (hU : IsOpen U)
    {f₁ f₂ : ℂ → ℂ} (hf₁ : AnalyticOnNhd ℂ f₁ U) (hf₂ : AnalyticOnNhd ℂ f₂ U)
    (h1 : ∀ w ∈ U, ‖f₁ w‖ < 1) (h2 : ∀ w ∈ U, ‖f₂ w‖ < 1) :
    AnalyticOnNhd ℂ (fun w ↦ appellF1 a b₁ b₂ c (f₁ w) (f₂ w)) U := by
  refine DifferentiableOn.analyticOnNhd (fun w₀ hw₀ ↦ ?_) hU
  have ha₁ : AnalyticAt ℂ f₁ w₀ := hf₁ w₀ hw₀
  have ha₂ : AnalyticAt ℂ f₂ w₀ := hf₂ w₀ hw₀
  let R₁ : ℝ := (2 * ‖f₁ w₀‖ + 1) / 3
  let R₁' : ℝ := (‖f₁ w₀‖ + 2) / 3
  let R₂ : ℝ := (2 * ‖f₂ w₀‖ + 1) / 3
  let R₂' : ℝ := (‖f₂ w₀‖ + 2) / 3
  have hw₀1 : ‖f₁ w₀‖ < 1 := h1 w₀ hw₀
  have hw₀2 : ‖f₂ w₀‖ < 1 := h2 w₀ hw₀
  have hR₁_pos : 0 < R₁ := by dsimp [R₁]; linarith [norm_nonneg (f₁ w₀)]
  have hR₂_pos : 0 < R₂ := by dsimp [R₂]; linarith [norm_nonneg (f₂ w₀)]
  have hR₁_lt : R₁ < R₁' := by dsimp [R₁, R₁']; linarith
  have hR₂_lt : R₂ < R₂' := by dsimp [R₂, R₂']; linarith
  have hR₁'_lt : R₁' < 1 := by dsimp [R₁']; linarith
  have hR₂'_lt : R₂' < 1 := by dsimp [R₂']; linarith
  let M₁ : ℝ := ‖deriv f₁ w₀‖ + 1
  let M₂ : ℝ := ‖deriv f₂ w₀‖ + 1
  have hU_nhds : ∀ᶠ w in 𝓝 w₀, w ∈ U := hU.mem_nhds hw₀
  have hev : ∀ᶠ w in 𝓝 w₀, w ∈ U ∧ ‖f₁ w‖ < R₁ ∧ ‖f₂ w‖ < R₂ ∧
      HasDerivAt f₁ (deriv f₁ w) w ∧ HasDerivAt f₂ (deriv f₂ w) w ∧
      ‖deriv f₁ w‖ ≤ M₁ ∧ ‖deriv f₂ w‖ ≤ M₂ :=
    hU_nhds.and (((ha₁.continuousAt.norm).eventually
      (gt_mem_nhds (by dsimp [R₁]; linarith))).and (((ha₂.continuousAt.norm).eventually
      (gt_mem_nhds (by dsimp [R₂]; linarith))).and
      ((ha₁.eventually_analyticAt.mono fun w hw ↦ hw.differentiableAt.hasDerivAt).and
      ((ha₂.eventually_analyticAt.mono fun w hw ↦ hw.differentiableAt.hasDerivAt).and
      (((ha₁.deriv.continuousAt.norm).eventually (ge_mem_nhds (by dsimp [M₁]; linarith))).and
      ((ha₂.deriv.continuousAt.norm).eventually (ge_mem_nhds (by dsimp [M₂]; linarith))))))))
  obtain ⟨r, hr0, hball⟩ := Metric.mem_nhds_iff.mp hev
  let g : ℕ × ℕ → ℂ → ℂ := fun p w ↦ appellF1Coeff a b₁ b₂ c p.1 p.2 * f₁ w ^ p.1 * f₂ w ^ p.2
  let g' : ℕ × ℕ → ℂ → ℂ := fun p w ↦ appellF1Coeff a b₁ b₂ c p.1 p.2 *
    ((p.1 : ℂ) * f₁ w ^ (p.1 - 1) * deriv f₁ w * f₂ w ^ p.2 +
      f₁ w ^ p.1 * ((p.2 : ℂ) * f₂ w ^ (p.2 - 1) * deriv f₂ w))
  let K : ℝ := (R₁' - R₁)⁻¹ * M₁ + (R₂' - R₂)⁻¹ * M₂
  let u : ℕ × ℕ → ℝ := fun p ↦
    K * ‖appellF1Coeff a b₁ b₂ c p.1 p.2 * (R₁' : ℂ) ^ p.1 * (R₂' : ℂ) ^ p.2‖
  have hu : Summable u := by
    refine (summable_norm_appellF1Term a b₁ b₂ c ?_ ?_).mul_left K
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hR₁'_lt
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hR₂'_lt
  have hg : ∀ p w, w ∈ Metric.ball w₀ r → HasDerivAt (g p) (g' p w) w := fun p w hw ↦ by
    obtain ⟨_, _, _, hd₁, hd₂, _, _⟩ := hball hw
    refine (((hasDerivAt_pow p.1 (f₁ w)).comp w hd₁).const_mul _).mul
      ((hasDerivAt_pow p.2 (f₂ w)).comp w hd₂) |>.congr_deriv ?_
    dsimp only [g', Function.comp_def]; ring
  have hg' : ∀ p w, w ∈ Metric.ball w₀ r → ‖g' p w‖ ≤ u p := fun ⟨m, n⟩ w hw ↦ by
    obtain ⟨_, hf₁w, hf₂w, _, _, hm₁, hm₂⟩ := hball hw
    have hb₁ := natCast_mul_rpow_sub_one_le hR₁_pos hR₁_lt m
    have hb₂ := natCast_mul_rpow_sub_one_le hR₂_pos hR₂_lt n
    have hp₁ : ‖f₁ w‖ ^ m ≤ R₁' ^ m := pow_le_pow_left₀ (norm_nonneg _) (hf₁w.le.trans hR₁_lt.le) m
    have hp₂ : ‖f₂ w‖ ^ n ≤ R₂' ^ n := pow_le_pow_left₀ (norm_nonneg _) (hf₂w.le.trans hR₂_lt.le) n
    have htri : ‖(m : ℂ) * f₁ w ^ (m - 1) * deriv f₁ w * f₂ w ^ n +
        f₁ w ^ m * ((n : ℂ) * f₂ w ^ (n - 1) * deriv f₂ w)‖ ≤ K * (R₁' ^ m * R₂' ^ n) := by
      calc ‖(m : ℂ) * f₁ w ^ (m - 1) * deriv f₁ w * f₂ w ^ n +
            f₁ w ^ m * ((n : ℂ) * f₂ w ^ (n - 1) * deriv f₂ w)‖
          ≤ ‖(m : ℂ) * f₁ w ^ (m - 1) * deriv f₁ w * f₂ w ^ n‖ +
              ‖f₁ w ^ m * ((n : ℂ) * f₂ w ^ (n - 1) * deriv f₂ w)‖ := norm_add_le _ _
        _ = (m : ℝ) * ‖f₁ w‖ ^ (m - 1) * ‖deriv f₁ w‖ * ‖f₂ w‖ ^ n +
              ‖f₁ w‖ ^ m * ((n : ℝ) * ‖f₂ w‖ ^ (n - 1) * ‖deriv f₂ w‖) := by
            simp only [norm_mul, norm_pow, Complex.norm_natCast]
        _ ≤ ((m : ℝ) * R₁ ^ (m - 1) * M₁) * R₂' ^ n +
              R₁' ^ m * ((n : ℝ) * R₂ ^ (n - 1) * M₂) := by
            have h1' : (m : ℝ) * ‖f₁ w‖ ^ (m - 1) ≤ (m : ℝ) * R₁ ^ (m - 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hf₁w.le _)
                (Nat.cast_nonneg _)
            have h2' : (n : ℝ) * ‖f₂ w‖ ^ (n - 1) ≤ (n : ℝ) * R₂ ^ (n - 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hf₂w.le _)
                (Nat.cast_nonneg _)
            gcongr
        _ ≤ ((R₁' - R₁)⁻¹ * R₁' ^ m * M₁) * R₂' ^ n +
              R₁' ^ m * ((R₂' - R₂)⁻¹ * R₂' ^ n * M₂) := by
            have hM₁ : 0 ≤ M₁ := by dsimp [M₁]; positivity
            have hM₂ : 0 ≤ M₂ := by dsimp [M₂]; positivity
            gcongr
        _ = K * (R₁' ^ m * R₂' ^ n) := by dsimp [K]; ring
    dsimp only [g', u]
    rw [norm_mul]
    calc ‖appellF1Coeff a b₁ b₂ c m n‖ *
          ‖(m : ℂ) * f₁ w ^ (m - 1) * deriv f₁ w * f₂ w ^ n +
            f₁ w ^ m * ((n : ℂ) * f₂ w ^ (n - 1) * deriv f₂ w)‖
        ≤ ‖appellF1Coeff a b₁ b₂ c m n‖ * (K * (R₁' ^ m * R₂' ^ n)) :=
          mul_le_mul_of_nonneg_left htri (norm_nonneg _)
      _ = K * ‖appellF1Coeff a b₁ b₂ c m n * (R₁' : ℂ) ^ m * (R₂' : ℂ) ^ n‖ := by
          simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity :
            0 ≤ R₁'), Real.norm_of_nonneg (by positivity : 0 ≤ R₂')]
          ring
  have hg0 : Summable (fun p ↦ g p w₀) :=
    (summable_norm_appellF1Term a b₁ b₂ c hw₀1 hw₀2).of_norm
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball w₀ r).isPreconnected hg hg' (Metric.mem_ball_self hr0) hg0
    (Metric.mem_ball_self hr0)
  have hev_eq : (fun w ↦ ∑' p, g p w) =ᶠ[𝓝 w₀] (fun w ↦ appellF1 a b₁ b₂ c (f₁ w) (f₂ w)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0)] with w hw
    obtain ⟨hwU, _, _, _, _, _, _⟩ := hball hw
    exact (hasSum_appellF1 a b₁ b₂ c (h1 w hwU) (h2 w hwU)).tsum_eq
  exact (hd.congr_of_eventuallyEq hev_eq.symm).differentiableAt.differentiableWithinAt

private lemma exists_le_mul_pow_of_step {f : ℕ → ℝ} (r : ℝ) (hr : 1 ≤ r)
    (hf : ∀ n, 0 ≤ f n) (K : ℕ) (hstep : ∀ N, K ≤ N → f (N + 1) ≤ r * f N) :
    ∃ C > 0, ∀ N : ℕ, f N ≤ C * r ^ N := by
  let C : ℝ := 1 + ∑ k ∈ range (K + 1), f k
  have hsum_nn : 0 ≤ ∑ k ∈ range (K + 1), f k := sum_nonneg fun k _ ↦ hf k
  refine ⟨C, by dsimp [C]; linarith, fun N ↦ ?_⟩
  induction N with
  | zero =>
    have hle : f 0 ≤ ∑ k ∈ range (K + 1), f k :=
      single_le_sum (f := f) (fun k _ ↦ hf k) (mem_range.mpr (Nat.zero_lt_succ K))
    dsimp [C]; linarith [pow_zero r]
  | succ N ih =>
    by_cases hNK : N + 1 ≤ K
    · have hle : f (N + 1) ≤ ∑ k ∈ range (K + 1), f k :=
        single_le_sum (f := f) (fun k _ ↦ hf k) (mem_range.mpr (Nat.lt_succ_of_le hNK))
      have hpow : (1 : ℝ) ≤ r ^ (N + 1) := one_le_pow₀ hr
      dsimp [C]; nlinarith
    · calc f (N + 1) ≤ r * f N := hstep N (by omega)
        _ ≤ r * (C * r ^ N) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = C * r ^ (N + 1) := by rw [pow_succ]; ring

private lemma exists_norm_assocMeixner_div_ascPochhammer_le (β : ℂ) {c : ℂ} (hc : c ≠ 0)
    (γ x : ℂ) (hγβ : ∀ k : ℕ, γ + β + (k : ℂ) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ,
      ‖c ^ n / (ascPochhammer ℂ n).eval (γ + β) * (assocMeixner β c γ n).eval x‖ ≤
        C * (max 1 ‖c‖ + ε) ^ n := by
  let w : ℕ → ℂ := fun n ↦
    c ^ n / (ascPochhammer ℂ n).eval (γ + β) * (assocMeixner β c γ n).eval x
  let d : ℕ → ℂ := fun n ↦ w (n + 1) - w n
  let M : ℝ := max 1 ‖c‖
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMc : ‖c‖ ≤ M := le_max_right _ _
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let Φ : ℕ → ℝ := fun n ↦ max ‖w n‖ (δ⁻¹ * ‖d n‖)
  have hΦ_nn : ∀ n, 0 ≤ Φ n := fun n ↦ le_max_of_le_left (norm_nonneg _)
  have hw_le : ∀ n, ‖w n‖ ≤ Φ n := fun n ↦ le_max_left _ _
  have hd_le : ∀ n, δ⁻¹ * ‖d n‖ ≤ Φ n := fun n ↦ le_max_right _ _
  let B₁ : ℝ := ‖c * β‖
  let B₂ : ℝ := ‖(c - 1) * (x + β)‖
  let A : ℝ := max (2 * ‖γ + β‖ + 1)
    (max (4 * B₁ / ε) (2 * (2 + ε) * B₂ / (ε * δ)))
  obtain ⟨K, hK⟩ := exists_nat_gt A
  have hstep : ∀ m, K ≤ m → Φ (m + 1) ≤ (M + ε) * Φ m := by
    intro m hm
    have hm_ge : A < (m : ℝ) + 1 := by
      have : (K : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    have hA1 : 2 * ‖γ + β‖ + 1 < (m : ℝ) + 1 := (le_max_left _ _).trans_lt hm_ge
    have hA2 : 4 * B₁ / ε < (m : ℝ) + 1 :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hm_ge
    have hA3 : 2 * (2 + ε) * B₂ / (ε * δ) < (m : ℝ) + 1 :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hm_ge
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hden_lb : ((m : ℝ) + 1) / 2 ≤ ‖(m : ℂ) + 1 + γ + β‖ := by
      have htri := norm_sub_norm_le (((m + 1 : ℕ) : ℂ)) (-(γ + β))
      rw [sub_neg_eq_add, norm_neg, Complex.norm_natCast,
        show ((m + 1 : ℕ) : ℂ) + (γ + β) = (m : ℂ) + 1 + γ + β by push_cast; ring] at htri
      push_cast at htri
      linarith
    have hden_pos : 0 < ‖(m : ℂ) + 1 + γ + β‖ := by linarith
    have hden_ne : (m : ℂ) + 1 + γ + β ≠ 0 := norm_pos_iff.mp hden_pos
    have hrec_M := eval_assocMeixner_add_two β hc γ x m
    have hrec_d : ((m : ℂ) + 1 + γ + β) * d (m + 1) =
        c * ((m : ℂ) + 1 + γ) * d m + (c - 1) * (x + β) * w (m + 1) := by
      dsimp only [d, w]
      have hsp1 : (ascPochhammer ℂ (m + 1)).eval (γ + β) =
          (ascPochhammer ℂ m).eval (γ + β) * ((m : ℂ) + γ + β) := by
        rw [ascPochhammer_succ_eval]; ring
      have hsp2 : (ascPochhammer ℂ (m + 2)).eval (γ + β) =
          (ascPochhammer ℂ (m + 1)).eval (γ + β) * ((m : ℂ) + 1 + γ + β) := by
        rw [ascPochhammer_succ_eval]; push_cast; ring
      have hpm0 : (ascPochhammer ℂ m).eval (γ + β) ≠ 0 :=
        ascPochhammer_eval_ne_zero_forall hγβ m
      have hpm' : (m : ℂ) + γ + β ≠ 0 := fun h0 ↦ hγβ m (by linear_combination h0)
      rw [hsp2, hsp1]
      field_simp [hpm0, hden_ne, hpm']
      have hcp2 : c ^ (m + 2) = c ^ m * c * c := by rw [pow_succ, pow_succ]
      have hcp1 : c ^ (m + 1) = c ^ m * c := by rw [pow_succ]
      rw [hcp2, hcp1]
      linear_combination c ^ (m + 1) * hrec_M
    have hw_succ : ‖w (m + 1)‖ ≤ (1 + δ) * Φ m := by
      calc ‖w (m + 1)‖ = ‖w m + d m‖ := by dsimp [d]; ring_nf
        _ ≤ ‖w m‖ + ‖d m‖ := norm_add_le _ _
        _ = ‖w m‖ + δ * (δ⁻¹ * ‖d m‖) := by rw [mul_inv_cancel_left₀ hδ.ne']
        _ ≤ Φ m + δ * Φ m := add_le_add (hw_le m) (mul_le_mul_of_nonneg_left (hd_le m) hδ.le)
        _ = (1 + δ) * Φ m := by ring
    have hc1_le : ‖c * ((m : ℂ) + 1 + γ) / ((m : ℂ) + 1 + γ + β)‖ ≤ M + ε / 2 := by
      have hsplit : c * ((m : ℂ) + 1 + γ) / ((m : ℂ) + 1 + γ + β) =
          c - (c * β) / ((m : ℂ) + 1 + γ + β) := by
        field_simp [hden_ne]; ring
      rw [hsplit]
      have hdiv : B₁ / ‖(m : ℂ) + 1 + γ + β‖ ≤ ε / 2 := by
        have h1 : B₁ / ‖(m : ℂ) + 1 + γ + β‖ ≤ B₁ / (((m : ℝ) + 1) / 2) := by
          by_cases hB : B₁ = 0
          · simp [hB]
          · exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden_lb
        have h2 : B₁ / (((m : ℝ) + 1) / 2) ≤ ε / 2 := by
          rw [div_div_eq_mul_div, div_le_div_iff₀ hm1_pos zero_lt_two]
          have hlt := (div_lt_iff₀ hε).mp hA2
          linarith
        exact h1.trans h2
      calc ‖c - (c * β) / ((m : ℂ) + 1 + γ + β)‖
          ≤ ‖c‖ + ‖(c * β) / ((m : ℂ) + 1 + γ + β)‖ := norm_sub_le _ _
        _ = ‖c‖ + B₁ / ‖(m : ℂ) + 1 + γ + β‖ := by rw [norm_div]
        _ ≤ M + ε / 2 := add_le_add hMc hdiv
    have hc2_le : δ⁻¹ * ‖(c - 1) * (x + β) / ((m : ℂ) + 1 + γ + β)‖ ≤ ε / (2 * (1 + δ)) := by
      rw [norm_div]
      have h1 : B₂ / ‖(m : ℂ) + 1 + γ + β‖ ≤ B₂ / (((m : ℝ) + 1) / 2) := by
        by_cases hB : B₂ = 0
        · simp [hB]
        · exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden_lb
      have h2 : δ⁻¹ * (B₂ / (((m : ℝ) + 1) / 2)) ≤ ε / (2 * (1 + δ)) := by
        have hlt : 2 * (2 + ε) * B₂ < ((m : ℝ) + 1) * (ε * δ) :=
          (div_lt_iff₀ (mul_pos hε hδ)).mp hA3
        have hδ2 : 2 * (1 + δ) = 2 + ε := by dsimp [δ]; ring
        have hrew : δ⁻¹ * (B₂ / (((m : ℝ) + 1) / 2)) = (2 * B₂) / (((m : ℝ) + 1) * δ) := by
          field_simp [hδ.ne', hm1_pos.ne']
        rw [hδ2, hrew, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδ.le)).trans h2
    have hd_succ : δ⁻¹ * ‖d (m + 1)‖ ≤ (M + ε) * Φ m := by
      have hd_eq : d (m + 1) =
          (c * ((m : ℂ) + 1 + γ) / ((m : ℂ) + 1 + γ + β)) * d m +
            ((c - 1) * (x + β) / ((m : ℂ) + 1 + γ + β)) * w (m + 1) := by
        rw [← mul_div_right_comm, ← mul_div_right_comm, ← add_div, eq_div_iff hden_ne]
        linear_combination hrec_d
      calc δ⁻¹ * ‖d (m + 1)‖
          ≤ δ⁻¹ * (‖(c * ((m : ℂ) + 1 + γ) / ((m : ℂ) + 1 + γ + β)) * d m‖ +
              ‖((c - 1) * (x + β) / ((m : ℂ) + 1 + γ + β)) * w (m + 1)‖) := by
            rw [hd_eq]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hδ.le)
        _ = ‖c * ((m : ℂ) + 1 + γ) / ((m : ℂ) + 1 + γ + β)‖ * (δ⁻¹ * ‖d m‖) +
              (δ⁻¹ * ‖(c - 1) * (x + β) / ((m : ℂ) + 1 + γ + β)‖) * ‖w (m + 1)‖ := by
            rw [norm_mul, norm_mul]; ring
        _ ≤ (M + ε / 2) * Φ m + (ε / (2 * (1 + δ))) * ((1 + δ) * Φ m) :=
            add_le_add (mul_le_mul hc1_le (hd_le m) (by positivity) (by positivity))
              (mul_le_mul hc2_le hw_succ (by positivity) (by positivity))
        _ = (M + ε) * Φ m := by
            have h1δ : (1 + δ) ≠ 0 := by positivity
            field_simp [h1δ]; ring
    exact max_le (hw_succ.trans (mul_le_mul_of_nonneg_right (by dsimp [δ]; linarith) (hΦ_nn m)))
      hd_succ
  obtain ⟨C, hC0, hC_le⟩ := exists_le_mul_pow_of_step (M + ε) (by linarith) hΦ_nn K hstep
  exact ⟨C, hC0, fun n ↦ (hw_le n).trans (hC_le n)⟩

private lemma summable_assocMeixner_gf (β : ℂ) {c : ℂ} (hc : c ≠ 0) (γ x : ℂ)
    (hγβ : ∀ k : ℕ, γ + β + (k : ℂ) ≠ 0) {t : ℂ} (ht : ‖t‖ < 1) (hct : ‖c * t‖ < 1) :
    Summable (fun n : ℕ ↦
      ‖c ^ n / (ascPochhammer ℂ n).eval (γ + β) * (assocMeixner β c γ n).eval x * t ^ n‖) := by
  let M : ℝ := max 1 ‖c‖
  have hMt : M * ‖t‖ < 1 := by
    rw [max_mul_of_nonneg _ _ (norm_nonneg t), one_mul, ← norm_mul]
    exact max_lt ht hct
  let ε : ℝ := if t = 0 then 1 else (‖t‖⁻¹ - M) / 2
  have hε : 0 < ε := by
    by_cases ht0 : t = 0
    · simp [ε, ht0]
    · have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
      have hM_lt : M < ‖t‖⁻¹ := by
        rw [inv_eq_one_div, lt_div_iff₀ ht_pos]; exact hMt
      simp only [ε, ht0, ↓reduceIte]; linarith
  obtain ⟨C, _, hC⟩ := exists_norm_assocMeixner_div_ascPochhammer_le β hc γ x hγβ hε
  have hq : (M + ε) * ‖t‖ < 1 := by
    by_cases ht0 : t = 0
    · simp [ht0]
    · have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
      simp only [ε, ht0, ↓reduceIte]
      calc (M + (‖t‖⁻¹ - M) / 2) * ‖t‖ = (M * ‖t‖ + 1) / 2 := by field_simp [ht_pos.ne']; ring
        _ < 1 := by linarith
  refine ((summable_geometric_of_lt_one (by positivity) hq).mul_left C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC n) (pow_nonneg (norm_nonneg t) n)

private lemma hasSum_shift_one {g : ℕ → ℂ} {z S : ℂ} (hg : HasSum (fun n : ℕ ↦ g n * z ^ n) S) :
    HasSum (fun n : ℕ ↦ (if n = 0 then 0 else g (n - 1)) * z ^ n) (z * S) := by
  rw [← hasSum_nat_add_iff' 1, sum_range_one]
  simpa using (hg.mul_left z).congr_fun fun m ↦ by rw [pow_succ]; ring

private lemma hasDerivAt_appellF1_succ_diag (a b₁ b₂ : ℂ) {c : ℂ} (hc : c ≠ 0)
    (ha : ∀ k : ℕ, (a + 1) + (k : ℂ) ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) (hcz : ‖c * z‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ appellF1 a b₁ b₂ (a + 1) (c * w) w)
        (deriv (fun w : ℂ ↦ appellF1 a b₁ b₂ (a + 1) (c * w) w) z) z ∧
      z * deriv (fun w : ℂ ↦ appellF1 a b₁ b₂ (a + 1) (c * w) w) z +
        a * appellF1 a b₁ b₂ (a + 1) (c * z) z =
        a * (1 - c * z) ^ (-b₁) * (1 - z) ^ (-b₂) := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hzc : ‖z‖ < ‖c‖⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ hc_pos, mul_comm, ← norm_mul]; exact hcz
  let R₀ : ℝ := min 1 ‖c‖⁻¹
  have hzR₀ : ‖z‖ < R₀ := lt_min hz hzc
  let R : ℝ := (‖z‖ + R₀) / 2
  have hzR : ‖z‖ < R := by dsimp [R]; linarith
  have hRR₀ : R < R₀ := by dsimp [R]; linarith
  have hR0 : 0 < R := lt_of_le_of_lt (norm_nonneg z) hzR
  have hcR : ‖c‖ * R < 1 := by
    have h1 : R < ‖c‖⁻¹ := hRR₀.trans_le (min_le_right _ _)
    rw [inv_eq_one_div, lt_div_iff₀ hc_pos, mul_comm] at h1
    exact h1
  have h1R : ‖(1 : ℂ)‖ * R < 1 := by
    rw [norm_one, one_mul]; exact hRR₀.trans_le (min_le_left _ _)
  simpa only [one_mul] using hasDerivAt_t_mul_appellF1_succ a b₁ b₂ c 1 ha hR0 hcR h1R hzR

private lemma eventually_nhdsWithin_all_add_ne_zero (c : ℂ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ k : ℕ, c + (ε : ℂ) + k ≠ 0 := by
  let K := ⌈‖c‖⌉₊ + 1
  let δk : ℕ → ℝ := fun k ↦ if c.re + k < 0 then -(c.re + k) else 1
  have hδ : 0 < min 1 ((range K).inf' ⟨0, mem_range.mpr (by positivity)⟩ δk) :=
    lt_min zero_lt_one ((Finset.lt_inf'_iff _).mpr fun k _ ↦ by dsimp [δk]; split_ifs <;> linarith)
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with ε hε (hε0 : 0 < ε) k h0
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε0.le] at hε
  have hre : c.re + ε + k = 0 := by simpa using congrArg Complex.re h0
  by_cases hk : k < K
  · have h1 := hε.trans_le ((min_le_right _ _).trans (Finset.inf'_le _ (mem_range.mpr hk)))
    dsimp only [δk] at h1; split_ifs at h1 <;> linarith
  · have hK : (K : ℝ) ≤ k := Nat.cast_le.mpr (not_lt.mp hk); push_cast [K] at hK
    linarith [(neg_le_abs c.re).trans ((Complex.abs_re_le_norm c).trans (Nat.le_ceil ‖c‖))]

private lemma continuous_eval_assocMeixner (β c x : ℂ) (n : ℕ) :
    Continuous (fun γ : ℂ ↦ (assocMeixner β c γ n).eval x) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [continuous_const]
    | 1 =>
      simp only [assocMeixner_one, eval_mul, eval_C, eval_add, eval_X]
      fun_prop
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hrew : (fun γ : ℂ ↦ (assocMeixner β c γ (k + 2)).eval x) = fun γ : ℂ ↦
          c⁻¹ * (((c - 1) * x + (c + 1) * ((k : ℂ) + 1 + γ) + β * c) *
            (assocMeixner β c γ (k + 1)).eval x -
            ((k : ℂ) + 1 + γ) * ((k : ℂ) + γ + β) * (assocMeixner β c γ k).eval x) := by
        ext γ
        rw [assocMeixner_def]
        dsimp only
        simp only [eval_mul, eval_C, eval_sub, eval_add, eval_X, add_assoc]
      rw [hrew]
      fun_prop

end Helpers

/-! ### Section 1: Theorem 2.2 (`\eqref{gen2_AMP}` and `\eqref{gener2_MPP}`) and Errata -/

section Theorem22

/-- **Theorem 2.2 (`\eqref{gen2_AMP}`, `main.tex:176-179`)**:
for `c ≠ 0`, `γ + β + k ≠ 0` (`∀ k : ℕ`), and `t : ℂ` in the star-convex domain
`‖t‖ < 1 ∧ ‖c * t‖ < 1 ∧ ‖t * (1 - c) / (1 - c * t)‖ < 1`,
`∑' n, (c * t) ^ n / (γ + β)_n * M_n(x; β, c, γ) =
  (1 - c * t)⁻¹ * F₁(1, γ, -x; γ + β; t, t (1 - c) / (1 - c t))`. -/
theorem hasSum_assocMeixner_appellF1 (β c γ x : ℂ) (hc : c ≠ 0)
    (hγβ : ∀ k : ℕ, γ + β + (k : ℂ) ≠ 0) {t : ℂ}
    (ht : ‖t‖ < 1) (hct : ‖c * t‖ < 1) (htw : ‖t * (1 - c) / (1 - c * t)‖ < 1) :
    HasSum (fun n : ℕ ↦ (c * t) ^ n / (ascPochhammer ℂ n).eval (γ + β) *
        (assocMeixner β c γ n).eval x)
      ((1 - c * t)⁻¹ * appellF1 1 γ (-x) (γ + β) t (t * (1 - c) / (1 - c * t))) := by
  have hsum : Summable (fun n : ℕ ↦
      c ^ n / (ascPochhammer ℂ n).eval (γ + β) * (assocMeixner β c γ n).eval x * t ^ n) :=
    (summable_assocMeixner_gf β hc γ x hγβ ht hct).of_norm
  let U : Set ℂ := {w : ℂ | ‖w‖ < 1 ∧ ‖c * w‖ < 1 ∧ ‖w * (1 - c) / (1 - c * w)‖ < 1}
  have hU_open : IsOpen U := isOpen_assocMeixner_gf_domain c
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ
    (fun n : ℕ ↦ c ^ n / (ascPochhammer ℂ n).eval (γ + β) * (assocMeixner β c γ n).eval x)
  let f : ℂ → ℂ := fun w ↦
    ∑' n : ℕ, c ^ n / (ascPochhammer ℂ n).eval (γ + β) * (assocMeixner β c γ n).eval x * w ^ n
  let g : ℂ → ℂ := fun w ↦
    (1 - c * w)⁻¹ * appellF1 1 γ (-x) (γ + β) w (w * (1 - c) / (1 - c * w))
  have hp_sum : p.sum = f := by
    ext w
    simp only [FormalMultilinearSeries.sum, p, f, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  have hf_ana : AnalyticOnNhd ℂ f U := by
    rw [← hp_sum]
    intro w ⟨hw1, hcw1, _⟩
    let M : ℝ := max 1 ‖c‖
    have hMw : M * ‖w‖ < 1 := by
      rw [max_mul_of_nonneg _ _ (norm_nonneg w), one_mul, ← norm_mul]
      exact max_lt hw1 hcw1
    let r : ℝ≥0 := ⟨(‖w‖ + M⁻¹) / 2, by positivity⟩
    have hr_val : (r : ℝ) = (‖w‖ + M⁻¹) / 2 := rfl
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hw_lt_M : ‖w‖ < M⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ hM_pos, mul_comm]; exact hMw
    have hw_lt_r : ‖w‖ < (r : ℝ) := by rw [hr_val]; linarith
    have hr_lt_M : (r : ℝ) < M⁻¹ := by rw [hr_val]; linarith
    have hMr : M * (r : ℝ) < 1 := by
      rw [inv_eq_one_div, lt_div_iff₀ hM_pos, mul_comm] at hr_lt_M; exact hr_lt_M
    have hr1 : (r : ℝ) < 1 := by
      have h1M : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
      linarith
    have hr_norm : ‖(r : ℂ)‖ = (r : ℝ) := by simp
    have hcr1 : ‖c * (r : ℂ)‖ < 1 := by
      rw [norm_mul, hr_norm]
      exact (mul_le_mul_of_nonneg_right (le_max_right _ _) r.2).trans_lt hMr
    have hsum_r : Summable (fun n : ℕ ↦ ‖p n‖ * (r : ℝ) ^ n) := by
      refine (summable_assocMeixner_gf β hc γ x hγβ
        (by rw [hr_norm]; exact hr1) hcr1).congr fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, hr_norm]
    have hrad : (r : ℝ≥0∞) ≤ p.radius := p.le_radius_of_summable_norm hsum_r
    have hrad_pos : 0 < p.radius :=
      lt_of_lt_of_le (ENNReal.coe_pos.mpr (NNReal.coe_pos.mp
        (lt_of_le_of_lt (norm_nonneg w) hw_lt_r))) hrad
    have hw_ball : w ∈ Metric.eball (0 : ℂ) p.radius := by
      refine Metric.eball_subset_eball hrad ?_
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact (ENNReal.ofReal_lt_coe_iff (norm_nonneg w)).mpr hw_lt_r
    exact (p.hasFPowerSeriesOnBall hrad_pos).analyticOnNhd w hw_ball
  have hg_ana : AnalyticOnNhd ℂ g U := by
    have h1cw : AnalyticOnNhd ℂ (fun w : ℂ ↦ (1 - c * w)⁻¹) U :=
      DifferentiableOn.analyticOnNhd (fun w hw ↦
        ((differentiableAt_const 1).sub ((differentiableAt_const c).mul differentiableAt_id)).inv
          (sub_ne_zero.mpr fun h ↦ by
            have hcw : c * w = 1 := (show (1 : ℂ) = c * w from h).symm
            have h1 : ‖c * w‖ = 1 := by rw [hcw, norm_one]
            linarith [hw.2.1]) |>.differentiableWithinAt) hU_open
    have hmob_ana : AnalyticOnNhd ℂ (fun w : ℂ ↦ w * (1 - c) / (1 - c * w)) U :=
      DifferentiableOn.analyticOnNhd (fun w hw ↦
        (differentiableAt_id.mul (differentiableAt_const (1 - c))).div
          ((differentiableAt_const 1).sub ((differentiableAt_const c).mul differentiableAt_id))
          (sub_ne_zero.mpr fun h ↦ by
            have hcw : c * w = 1 := (show (1 : ℂ) = c * w from h).symm
            have h1 : ‖c * w‖ = 1 := by rw [hcw, norm_one]
            linarith [hw.2.1]) |>.differentiableWithinAt) hU_open
    have hf1_ana := analyticOnNhd_appellF1_comp 1 γ (-x) (γ + β) hU_open
      (fun _ _ ↦ analyticAt_id) hmob_ana (fun _ hw ↦ hw.1) (fun _ hw ↦ hw.2.2)
    exact h1cw.mul hf1_ana
  have h0 : (0 : ℂ) ∈ U := by dsimp [U]; norm_num
  have hU_pre : IsPreconnected U :=
    ((starConvex_assocMeixner_gf_domain c).isPathConnected h0).isConnected.isPreconnected
  have hev : f =ᶠ[𝓝 (0 : ℂ)] g := by
    let δ : ℝ := min (1 / 4) (min (1 / (4 * (‖c‖ + 1))) (1 / (4 * (‖1 - c‖ + 1))))
    have hδ : 0 < δ := by positivity
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hs := (hasSum_assocMeixner_appellF1_small β c γ x hc hγβ hw).tsum_eq
    dsimp only [f, g]
    rw [← hs]
    refine tsum_congr fun n ↦ ?_
    rw [mul_pow]; ring
  have hfg : f t = g t :=
    hf_ana.eqOn_of_preconnected_of_eventuallyEq hg_ana hU_pre h0 hev ⟨ht, hct, htw⟩
  have hs : HasSum (fun n : ℕ ↦ c ^ n / (ascPochhammer ℂ n).eval (γ + β) *
      (assocMeixner β c γ n).eval x * t ^ n) (g t) := by
    have hts := hsum.hasSum
    change HasSum _ (f t) at hts
    rwa [hfg] at hts
  refine hs.congr_fun fun n ↦ ?_
  rw [mul_pow]; ring

/-- **Theorem 2.2 (`\eqref{gen2_AMP}`) for `0 < c ≤ 1`**: on `0 < c ≤ 1` and `‖t‖ < 1`
(which coincides with `‖t‖ < min 1 c⁻¹`), both `‖c * t‖ < 1` and
`‖t * (1 - c) / (1 - c * t)‖ < 1` hold automatically. -/
theorem hasSum_assocMeixner_appellF1_of_Ioc (β : ℂ) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (γ x : ℂ) (hγβ : ∀ k : ℕ, γ + β + (k : ℂ) ≠ 0) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ ↦ ((c : ℂ) * t) ^ n / (ascPochhammer ℂ n).eval (γ + β) *
        (assocMeixner β (c : ℂ) γ n).eval x)
      ((1 - (c : ℂ) * t)⁻¹ *
        appellF1 1 γ (-x) (γ + β) t (t * (1 - (c : ℂ)) / (1 - (c : ℂ) * t))) := by
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
  have hct : ‖(c : ℂ) * t‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
    exact (mul_le_of_le_one_left (norm_nonneg t) hc1).trans_lt ht
  have hmob : ‖t * (1 - (c : ℂ)) / (1 - (c : ℂ) * t)‖ < 1 := by
    have h1ct_lb : 1 - c * ‖t‖ ≤ ‖1 - (c : ℂ) * t‖ := by
      have h := norm_sub_norm_le (1 : ℂ) ((c : ℂ) * t)
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le] at h
      exact h
    have h1ct_pos : 0 < ‖1 - (c : ℂ) * t‖ := by
      have : 0 < 1 - c * ‖t‖ := by nlinarith [norm_nonneg t]
      linarith
    have hnum_lt : ‖t‖ * (1 - c) < 1 - c * ‖t‖ := by linarith
    have h1c_norm : ‖(1 : ℂ) - (c : ℂ)‖ = 1 - c := by
      rw [show (1 : ℂ) - (c : ℂ) = (((1 - c : ℝ) : ℂ)) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hc1)]
    rw [norm_div, norm_mul, h1c_norm, div_lt_one h1ct_pos]
    exact hnum_lt.trans_le h1ct_lb
  exact hasSum_assocMeixner_appellF1 β (c : ℂ) γ x hc_ne hγβ ht hct hmob

/-- **Erratum (`\eqref{gen2_AMP}`, `main.tex:179`)**: the claimed domain `|t| < min {1, c⁻¹}` is
insufficient when `c > 1`. At `c = 2, β = 1, γ = 1, x = -1, t = 9 / 20`, we have `0 < c`,
`‖t‖ < min 1 c⁻¹`, and the LHS generating series is `Summable`, yet the `appellF1` double series at
`(t, t * (1 - c) / (1 - c * t)) = (9 / 20, -9 / 2)` diverges (`¬ Summable`). -/
theorem erratum_gen2_AMP_domain_c_gt_one :
    (0 : ℝ) < 2 ∧ ‖(9 / 20 : ℂ)‖ < min 1 (2 : ℝ)⁻¹ ∧
      Summable (fun n : ℕ ↦ ((2 : ℂ) * (9 / 20)) ^ n / (ascPochhammer ℂ n).eval (1 + 1) *
        (assocMeixner 1 2 1 n).eval (-1)) ∧
      ¬ Summable (fun p : ℕ × ℕ ↦
        appellF1Coeff 1 1 (-(-1 : ℂ)) (1 + 1) p.1 p.2 *
          (9 / 20 : ℂ) ^ p.1 * ((9 / 20 : ℂ) * (1 - 2) / (1 - 2 * (9 / 20))) ^ p.2) := by
  refine ⟨by norm_num, by norm_num, ?_, fun hs ↦ ?_⟩
  · have hsum := summable_assocMeixner_gf 1 (by norm_num : (2 : ℂ) ≠ 0) 1 (-1)
      (fun k ↦ by exact_mod_cast (by positivity : (0 : ℝ) < 1 + 1 + k).ne')
      (by norm_num : ‖(9 / 20 : ℂ)‖ < 1) (by norm_num : ‖(2 : ℂ) * (9 / 20)‖ < 1)
    exact hsum.of_norm.congr fun n ↦ by rw [mul_pow]; ring
  · have ht0 := (hs.comp_injective (Prod.mk_right_injective 0)).tendsto_atTop_zero.norm
    simp only [Function.comp_apply, norm_zero] at ht0
    have hpow_le : ∀ n : ℕ, (n : ℝ) + 1 ≤ (9 / 2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => norm_num
      | succ k ih =>
        rw [pow_succ]
        have h1 : (1 : ℝ) ≤ (9 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        push_cast
        linarith
    have hge : ∀ n : ℕ, (1 : ℝ) ≤ ‖appellF1Coeff 1 1 (-(-1 : ℂ)) (1 + 1) 0 n *
        (9 / 20 : ℂ) ^ 0 * ((9 / 20 : ℂ) * (1 - 2) / (1 - 2 * (9 / 20))) ^ n‖ := by
      intro n
      have hn1 : (ascPochhammer ℂ n).eval (2 : ℂ) = ((n + 1)! : ℂ) := by
        have h1 : (X + 1 : ℂ[X]) = Polynomial.map (algebraMap ℕ ℂ) (X + 1) := by simp
        have h2 := congrArg (eval (1 : ℂ)) (ascPochhammer_succ_left ℂ n)
        rw [eval_mul, eval_X, h1, ascPochhammer_eval_comp] at h2
        simpa [one_add_one_eq_two] using h2.symm
      have hcoef : appellF1Coeff 1 1 (-(-1 : ℂ)) (1 + 1) 0 n = ((n + 1 : ℕ) : ℂ)⁻¹ := by
        rw [appellF1Coeff_zero_left, ordinaryHypergeometricCoefficient]
        simp only [neg_neg, one_add_one_eq_two, ascPochhammer_eval_one, hn1, Nat.factorial_succ,
          Nat.cast_mul]
        field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero,
          Nat.cast_ne_zero.mpr n.succ_ne_zero]
      have harg : (9 / 20 : ℂ) * (1 - 2) / (1 - 2 * (9 / 20)) = -9 / 2 := by norm_num
      rw [hcoef, harg, pow_zero, mul_one, norm_mul, norm_inv, Complex.norm_natCast, norm_pow,
        show ‖(-9 / 2 : ℂ)‖ = (9 / 2 : ℝ) by norm_num, inv_mul_eq_div,
        one_le_div (by positivity)]
      simpa [Nat.cast_add, Nat.cast_one] using hpow_le n
    linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds ht0 hge]

/-- **Erratum (`\eqref{gener2_MPP}`, `main.tex:181-187`) — missing `(β)_n` denominator**:
the paper omits `1 / (β)_n` in `\eqref{gener2_MPP}`. At `β = 2, c = 2, x = 0, t = 1 / 4`, we
have `0 < c`, `‖t‖ < min 1 c⁻¹`, and `‖t * (1 - c) / (c * (1 - t))‖ < 1`, yet the unscaled
series `∑ M_n(0; 2, 2) (1/4)^n = ∑ (n + 1)! (1/4)^n` diverges (`¬ HasSum`). -/
theorem erratum_gener2_MPP_missing_pochhammer :
    (0 : ℝ) < 2 ∧ ‖(1 / 4 : ℂ)‖ < min 1 (2 : ℝ)⁻¹ ∧
      ‖(1 / 4 : ℂ) * (1 - 2) / (2 * (1 - 1 / 4))‖ < 1 ∧
      ¬ HasSum (fun n : ℕ ↦ (meixner (2 : ℂ) 2 n).eval 0 * (1 / 4 : ℂ) ^ n)
        ((1 - (1 / 4 : ℂ))⁻¹ *
          ordinaryHypergeometric 1 (-(0 : ℂ)) 2 ((1 / 4 : ℂ) * (1 - 2) / (2 * (1 - 1 / 4)))) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun hs ↦ ?_⟩
  have ht0 := hs.summable.tendsto_atTop_zero.norm
  simp only [norm_zero] at ht0
  have hge : ∀ k : ℕ, (1 : ℝ) ≤
      ‖(meixner (2 : ℂ) 2 (k + 6)).eval 0 * (1 / 4 : ℂ) ^ (k + 6)‖ := by
    intro k
    induction k with
    | zero =>
      rw [zero_add, eval_zero_meixner]
      have h6 : (ascPochhammer ℂ 6).eval (2 : ℂ) = 5040 := by
        simp [ascPochhammer_succ_eval]; norm_num
      rw [h6]
      norm_num
    | succ m ih =>
      rw [eval_zero_meixner] at ih ⊢
      rw [show m + 1 + 6 = (m + 6) + 1 by omega, ascPochhammer_succ_eval, pow_succ (1 / 4 : ℂ)]
      have hstep : (4 : ℝ) ≤ ‖(2 : ℂ) + ((m + 6 : ℕ) : ℂ)‖ := by
        have : (2 : ℂ) + ((m + 6 : ℕ) : ℂ) = (((m + 8 : ℕ) : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact_mod_cast (by omega : 4 ≤ m + 8)
      have hge1 : (1 : ℝ) ≤ ‖(2 : ℂ) + ((m + 6 : ℕ) : ℂ)‖ * (1 / 4 : ℝ) := by linarith
      calc (1 : ℝ) ≤ ‖(ascPochhammer ℂ (m + 6)).eval 2 * (1 / 4 : ℂ) ^ (m + 6)‖ := ih
        _ = ‖(ascPochhammer ℂ (m + 6)).eval 2‖ * ‖(1 / 4 : ℂ) ^ (m + 6)‖ := norm_mul _ _
        _ ≤ ‖(ascPochhammer ℂ (m + 6)).eval 2‖ * ‖(1 / 4 : ℂ) ^ (m + 6)‖ *
              (‖(2 : ℂ) + ((m + 6 : ℕ) : ℂ)‖ * (1 / 4 : ℝ)) :=
            le_mul_of_one_le_right (by positivity) hge1
        _ = ‖(ascPochhammer ℂ (m + 6)).eval 2 * ((2 : ℂ) + ↑(m + 6)) *
              ((1 / 4 : ℂ) ^ (m + 6) * (1 / 4))‖ := by
            simp only [norm_mul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]; ring
  have ht_shift := ht0.comp (tendsto_add_atTop_nat 6)
  linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds ht_shift hge]

/-- **Erratum (`\eqref{gener2_MPP}`, `main.tex:181-187`) — `c < 1` domain**:
even after restoring the missing `(β)_n` denominator, the `|t| < min {1, c⁻¹}` condition fails
when `0 < c < 1`: at `β = 1, c = 1 / 3, x = -1, t = 3 / 4`, we have `0 < c` and
`‖t‖ < min 1 c⁻¹`, yet `t * (1 - c) / (c * (1 - t)) = 6` and the `₂F₁` series diverges
(`¬ Summable`). -/
theorem erratum_gener2_MPP_domain_c_lt_one :
    (0 : ℝ) < 1 / 3 ∧ ‖(3 / 4 : ℂ)‖ < min 1 (1 / 3 : ℝ)⁻¹ ∧
      ¬ Summable (fun n : ℕ ↦ ordinaryHypergeometricCoefficient (1 : ℂ) (-(-1 : ℂ)) 1 n *
        ((3 / 4 : ℂ) * (1 - 1 / 3) / ((1 / 3) * (1 - 3 / 4))) ^ n) := by
  refine ⟨by norm_num, by norm_num, fun hs ↦ ?_⟩
  have ht0 := hs.tendsto_atTop_zero.norm
  simp only [norm_zero] at ht0
  have hge : ∀ n : ℕ, (1 : ℝ) ≤
      ‖ordinaryHypergeometricCoefficient (1 : ℂ) (-(-1 : ℂ)) 1 n *
        ((3 / 4 : ℂ) * (1 - 1 / 3) / ((1 / 3) * (1 - 3 / 4))) ^ n‖ := by
    intro n
    have hcoef : ordinaryHypergeometricCoefficient (1 : ℂ) (-(-1 : ℂ)) 1 n = 1 := by
      rw [ordinaryHypergeometricCoefficient]
      simp only [neg_neg, ascPochhammer_eval_one]
      field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]
    have harg : (3 / 4 : ℂ) * (1 - 1 / 3) / ((1 / 3) * (1 - 3 / 4)) = 6 := by norm_num
    rw [hcoef, harg, one_mul, norm_pow, show ‖(6 : ℂ)‖ = (6 : ℝ) by norm_num]
    exact one_le_pow₀ (by norm_num)
  linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds ht0 hge]

/-- **Repaired ordinary generating function (`\eqref{gener2_MPP}`)**: restoring the missing
`1 / (β)_n` denominator and the exact convergence domain `‖t‖ < 1`, `‖t / c‖ < 1`,
`‖t * (1 - c) / (c * (1 - t))‖ < 1` yields the true identity from
`Polynomial.hasSum_meixner_ordinary_gf`. -/
theorem hasSum_meixner_ordinary_gf_repaired (β : ℂ) {c : ℂ} (hc : c ≠ 0) (x t : ℂ)
    (hβ : ∀ k : ℕ, β + (k : ℂ) ≠ 0)
    (ht : ‖t‖ < 1) (htc : ‖t / c‖ < 1) (htw : ‖t * (1 - c) / (c * (1 - t))‖ < 1) :
    HasSum (fun n : ℕ ↦ (meixner β c n).eval x / (ascPochhammer ℂ n).eval β * t ^ n)
      ((1 - t)⁻¹ * ordinaryHypergeometric 1 (-x) β (t * (1 - c) / (c * (1 - t)))) :=
  Polynomial.hasSum_meixner_ordinary_gf β hc x t hβ ht htc htw

end Theorem22

/-! ### Section 2: Second Generating Function (`\eqref{gen_AMP}`), `c =
  1` Case, `\eqref{gener_MPP}`, and Integral Form -/

section SecondGF

/-- **Second Appell `F₁` generating function (`\eqref{gen_AMP}`, `main.tex:191-193`)**:
for `c ≠ 0`, `γ + 1 + k ≠ 0` (`∀ k : ℕ`), `‖t‖ < 1`, and `‖c * t‖ < 1`,
`∑' n, (c * t) ^ n / (γ + 1)_n * M_n(x; β, c, γ) =
  (1 - c * t) ^ (-β - x) * (1 - t) ^ x * F₁(γ, 1 - β - x, 1 + x; γ + 1; c * t, t)`. -/
theorem hasSum_assocMeixner_appellF1_second (β : ℂ) {c : ℂ} (hc : c ≠ 0) (γ x : ℂ)
    (hγ : ∀ k : ℕ, γ + 1 + (k : ℂ) ≠ 0) {t : ℂ} (ht : ‖t‖ < 1) (hct : ‖c * t‖ < 1) :
    HasSum (fun n : ℕ ↦ (c * t) ^ n / (ascPochhammer ℂ n).eval (γ + 1) *
        (assocMeixner β c γ n).eval x)
      ((1 - c * t) ^ (-β - x) * (1 - t) ^ x *
        appellF1 γ (1 - β - x) (1 + x) (γ + 1) (c * t) t) := by
  let R₀ : ℝ := min 1 ‖c‖⁻¹
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hR₀ : 0 < R₀ := lt_min zero_lt_one (inv_pos.mpr hc_pos)
  have hball_bounds : ∀ z : ℂ, ‖z‖ < R₀ → ‖z‖ < 1 ∧ ‖c * z‖ < 1 := fun z hz ↦
    ⟨hz.trans_le (min_le_left _ _), by
      rw [norm_mul, mul_comm, ← lt_div_iff₀ hc_pos, ← inv_eq_one_div]
      exact hz.trans_le (min_le_right _ _)⟩
  let F : ℂ → ℂ := fun z ↦ appellF1 γ (1 - β - x) (1 + x) (γ + 1) (c * z) z
  let G : ℂ → ℂ := fun z ↦ (1 - c * z) ^ (-β - x) * (1 - z) ^ x * F z
  have hG_ode : ∀ z : ℂ, ‖z‖ < R₀ → HasDerivAt G (deriv G z) z ∧
      z * (1 - c * z) * (1 - z) * deriv G z +
        (γ - ((c - 1) * x + (c + 1) * γ + β * c) * z + c * (γ + β) * z ^ 2) * G z = γ :=
    fun z hz ↦ by
    obtain ⟨hz1, hcz1⟩ := hball_bounds z hz
    have hzs := Complex.slitPlane_one_sub_of_norm_lt_one hz1
    have hczs := Complex.slitPlane_one_sub_of_norm_lt_one hcz1
    have h1z := Complex.slitPlane_ne_zero hzs
    have h1cz := Complex.slitPlane_ne_zero hczs
    obtain ⟨hdF, hF_ode⟩ := hasDerivAt_appellF1_succ_diag γ (1 - β - x) (1 + x) hc hγ hz1 hcz1
    have hdG : HasDerivAt G
        (((-β - x) * (1 - c * z) ^ (-β - x - 1) * -(c * 1) * (1 - z) ^ x +
          (1 - c * z) ^ (-β - x) * (x * (1 - z) ^ (x - 1) * -1)) * F z +
          (1 - c * z) ^ (-β - x) * (1 - z) ^ x * deriv F z) z :=
      ((((hasDerivAt_id' z).const_mul c).const_sub 1).cpow_const (c := -β - x) hczs).mul
        (((hasDerivAt_id' z).const_sub 1).cpow_const (c := x) hzs) |>.mul hdF
    refine ⟨hdG.congr_deriv hdG.deriv.symm, ?_⟩
    rw [hdG.deriv]
    have hpow1 : (1 - c * z) * (1 - c * z) ^ (-β - x - 1) = (1 - c * z) ^ (-β - x) := by
      nth_rw 1 [← Complex.cpow_one (1 - c * z)]
      rw [← Complex.cpow_add _ _ h1cz]; congr 1; ring
    have hpow2 : (1 - z) * (1 - z) ^ (x - 1) = (1 - z) ^ x := by
      nth_rw 1 [← Complex.cpow_one (1 - z)]
      rw [← Complex.cpow_add _ _ h1z]; congr 1; ring
    have hinv1 : (1 - c * z) * (1 - c * z) ^ (-β - x) *
        (1 - c * z) ^ (-(1 - β - x)) = 1 := by
      nth_rw 1 [← Complex.cpow_one (1 - c * z)]
      rw [← Complex.cpow_add _ _ h1cz, ← Complex.cpow_add _ _ h1cz,
        show (1 : ℂ) + (-β - x) + -(1 - β - x) = 0 by ring, Complex.cpow_zero]
    have hinv2 : (1 - z) * (1 - z) ^ x * (1 - z) ^ (-(1 + x)) = 1 := by
      nth_rw 1 [← Complex.cpow_one (1 - z)]
      rw [← Complex.cpow_add _ _ h1z, ← Complex.cpow_add _ _ h1z,
        show (1 : ℂ) + x + -(1 + x) = 0 by ring, Complex.cpow_zero]
    have hF' : z * deriv F z = γ * (1 - c * z) ^ (-(1 - β - x)) * (1 - z) ^ (-(1 + x)) -
        γ * F z := by linear_combination hF_ode
    dsimp only [G]
    linear_combination
      (c * (β + x) * z * (1 - z) * (1 - z) ^ x * F z) * hpow1 +
      (-x * z * (1 - c * z) * (1 - c * z) ^ (-β - x) * F z) * hpow2 +
      ((1 - c * z) * (1 - z) * (1 - c * z) ^ (-β - x) * (1 - z) ^ x) * hF' +
      (γ * ((1 - z) * (1 - z) ^ x * (1 - z) ^ (-(1 + x)))) * hinv1 +
      γ * hinv2
  have mem_b {z : ℂ} : z ∈ Metric.ball (0 : ℂ) R₀ ↔ ‖z‖ < R₀ := by simp [dist_zero_right]
  let w : ℕ → ℂ := fun n ↦ (n ! : ℂ)⁻¹ * iteratedDeriv n G 0
  have hG_series : ∀ z : ℂ, ‖z‖ < R₀ → HasSum (fun n : ℕ ↦ w n * z ^ n) (G z) := fun z hz ↦
    (Complex.hasSum_taylorSeries_on_ball (fun z hz ↦ (hG_ode z
      (mem_b.mp hz)).1.differentiableAt.differentiableWithinAt) (mem_b.mpr hz)).congr_fun
      fun n ↦ by simp only [sub_zero, smul_eq_mul, w]; ring
  have hw0 : w 0 = 1 := by simp [w, G, F, Complex.one_cpow]
  let A : ℂ := (c - 1) * x + (c + 1) * γ + β * c
  let B : ℂ := c * (γ + β)
  let H : ℂ → ℂ := fun z ↦
    z * (1 - (c + 1) * z + c * z ^ 2) * deriv G z + (γ - A * z + B * z ^ 2) * G z
  let h_coeff : ℕ → ℂ := fun n ↦ ((n : ℂ) + γ) * w n -
    (if n = 0 then 0 else ((c + 1) * ((n : ℂ) - 1) + A) * w (n - 1)) +
    (if n < 2 then 0 else (c * ((n : ℂ) - 2) + B) * w (n - 2))
  have hH_series : ∀ z : ℂ, ‖z‖ < R₀ → HasSum (fun n : ℕ ↦ h_coeff n * z ^ n) (H z) :=
    fun z hz ↦ by
    have hG0 := hG_series z hz
    have hθ := Complex.hasSum_eulerThetaOp_ball hR₀ hG_series hz
    have hθ1 := hasSum_shift_one hθ
    have hG1 := hasSum_shift_one hG0
    convert (((hθ.sub (hθ1.mul_left (c + 1))).add ((hasSum_shift_one hθ1).mul_left c)).add
      (((hG0.mul_left γ).sub (hG1.mul_left A)).add
        ((hasSum_shift_one hG1).mul_left B))).congr_fun fun n ↦ ?_ using 1
    · dsimp only [H]; ring
    · rcases n with _ | _ | k <;> dsimp only [h_coeff] <;> simp <;> ring
  have hh0 : ∀ m : ℕ, h_coeff (m + 1) = 0 := fun m ↦ by
    have hit := Complex.iteratedDeriv_powerSeries hR₀ (m + 1) hH_series (z := 0) (by simpa)
    have hH_eq : H =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ γ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR₀)] with z hz
      have hode := (hG_ode z (mem_b.mp hz)).2
      dsimp only [H, A, B]; linear_combination hode
    rw [tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk]), hH_eq.iteratedDeriv_eq (m + 1),
      iteratedDeriv_const, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)] at hit
    simpa [Nat.factorial_ne_zero] using hit.symm
  let p : ℕ → ℂ := fun n ↦ c⁻¹ ^ n * (ascPochhammer ℂ n).eval (γ + 1)
  let u : ℕ → ℂ := fun n ↦ p n * w n
  have hpm : ∀ m : ℕ, c * p (m + 1) = p m * ((m : ℂ) + 1 + γ) := fun m ↦ by
    dsimp only [p]
    rw [pow_succ', ascPochhammer_succ_eval]
    field_simp [hc]; ring
  have hu_rec : ∀ m : ℕ, c * u (m + 1) - ((c - 1) * x + (c + 1) * ((m : ℂ) + γ) + β * c) * u m +
      (if m = 0 then 0 else ((m : ℂ) + γ) * ((m : ℂ) + γ + β - 1) * u (m - 1)) = 0 := by
    intro m
    have h0 := hh0 m
    rcases m with _ | k
    · simp only [h_coeff, u, p, zero_add, Nat.one_ne_zero, ↓reduceIte, Nat.reduceLT, Nat.cast_one,
        sub_self, mul_zero, add_zero, pow_zero, ascPochhammer_zero, eval_one, mul_one,
        Nat.cast_zero, A] at h0 ⊢
      linear_combination h0 + w 1 * (by simpa [p] using hpm 0 : c * p 1 = 1 + γ)
    · have hpm1 : c * p (k + 2) = p (k + 1) * ((k : ℂ) + 2 + γ) := by
        rw [hpm (k + 1)]; push_cast; ring
      simp only [h_coeff, u, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        show ¬(k + 1 + 1 < 2) by omega, A, B] at h0 ⊢
      have h0' : ((k : ℂ) + 2 + γ) * w (k + 2) -
          ((c + 1) * ((k : ℂ) + 1) + ((c - 1) * x + (c + 1) * γ + β * c)) * w (k + 1) +
          (c * (k : ℂ) + c * (γ + β)) * w k = 0 := by
        push_cast at h0
        linear_combination h0
      push_cast
      linear_combination p (k + 1) * h0' + w (k + 2) * hpm1 - ((k : ℂ) + γ + β) * w k * hpm k
  have htR₀ : ‖t‖ < R₀ := lt_min ht (by
    rw [inv_eq_one_div, lt_div_iff₀ hc_pos, mul_comm, ← norm_mul]; exact hct)
  refine (hG_series t htR₀).congr_fun fun n ↦ ?_
  have hun : u n = (assocMeixner β c γ n).eval x := by
    simpa [u, p, hw0] using eq_mul_eval_assocMeixner_of_recurrence β hc γ x u hu_rec n
  rw [← hun]
  dsimp only [u, p]
  rw [inv_pow, mul_pow]
  field_simp [pow_ne_zero n hc, ascPochhammer_eval_ne_zero_forall hγ n]

/-- **Specialization of `\eqref{gen_AMP}` at `c = 1` (`(2.10)`, `main.tex:204-216`)**:
for `γ + 1 + k ≠ 0`, `γ + β + k ≠ 0` (`∀ k : ℕ`), and `‖t‖ < 1`,
`∑' n, ((γ + β)_n / n!) * ₃F₂(-n, γ + β - 1, γ; γ + β, γ + 1 | 1) * t ^ n =
  (1 - t) ^ (-β) * ₂F₁(2 - β, γ; γ + 1 | t)`. -/
theorem hasSum_assocMeixner_c_one_gf (β γ : ℂ) (hγ : ∀ k : ℕ, γ + 1 + (k : ℂ) ≠ 0)
    (hγβ : ∀ k : ℕ, γ + β + (k : ℂ) ≠ 0) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum
      (fun n : ℕ ↦ (ascPochhammer ℂ n).eval (γ + β) / (n ! : ℂ) *
        Hypergeometric.terminatingGeneralized n ![-(n : ℂ), γ + β - 1, γ] ![γ + β, γ + 1] 1 *
        t ^ n)
      ((1 - t) ^ (-β) * ordinaryHypergeometric (2 - β) γ (γ + 1) t) := by
  have hbase := hasSum_assocMeixner_appellF1_second β one_ne_zero γ 0 hγ ht (by simpa using ht)
  have hrhs : (1 - (1 : ℂ) * t) ^ (-β - (0 : ℂ)) * (1 - t) ^ (0 : ℂ) *
      appellF1 γ (1 - β - (0 : ℂ)) (1 + (0 : ℂ)) (γ + 1) ((1 : ℂ) * t) t =
      (1 - t) ^ (-β) * ordinaryHypergeometric (2 - β) γ (γ + 1) t := by
    simp only [one_mul, sub_zero, add_zero, Complex.cpow_zero, mul_one]
    rw [appellF1_diag γ (1 - β) 1 (γ + 1) ht, show (1 - β) + 1 = 2 - β by ring,
      ordinaryHypergeometric_symm γ (2 - β) (γ + 1) t]
  rw [hrhs] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  have hcf := eval_assocMeixner_eq_closedForm_poleFree β 1 γ 0 n one_ne_zero
    (fun k _ ↦ hγ k) (fun k _ ↦ hγβ k)
  rw [inv_one, one_pow, one_mul, sub_self, sum_eq_single 0 (fun k _ hk ↦ by
    rw [zero_pow hk, zero_mul, zero_mul]) (fun h0 ↦ absurd
    (mem_range.mpr (Nat.zero_lt_succ n)) h0)] at hcf
  simp only [pow_zero, ascPochhammer_zero, eval_one, mul_one, one_mul, div_one, Nat.sub_zero,
    Nat.cast_zero, zero_sub, add_zero] at hcf
  have h3f2 : Hypergeometric.terminatingGeneralized n
      ![-(n : ℂ), γ + β - 1, γ] ![γ + β, γ + 1] 1 =
      ∑ j ∈ range (n + 1), ((ascPochhammer ℂ j).eval (-(n : ℂ)) *
        (ascPochhammer ℂ j).eval (γ + β - 1) * (ascPochhammer ℂ j).eval γ) /
        ((j ! : ℂ) * (ascPochhammer ℂ j).eval (γ + β) * (ascPochhammer ℂ j).eval (γ + 1)) := by
    rw [Hypergeometric.terminatingGeneralized_def]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_pow, mul_one]
    ring
  rw [← h3f2] at hcf
  rw [hcf, one_mul]
  have hgn : (ascPochhammer ℂ n).eval (γ + 1) ≠ 0 := ascPochhammer_eval_ne_zero_forall hγ n
  field_simp [hgn, Nat.cast_ne_zero.mpr n.factorial_ne_zero]

/-- **Exponential generating function for classical Meixner polynomials (`\eqref{gener_MPP}`,
`main.tex:219-220`)**: specializing `\eqref{gen_AMP}` at `γ = 0` gives
`∑' n, (c * t) ^ n / n! * M_n(x; β, c) = (1 - c * t) ^ (-β - x) * (1 - t) ^ x`. -/
theorem hasSum_meixner_exp_gf_paper (β : ℂ) {c : ℂ} (hc : c ≠ 0) (x t : ℂ)
    (ht : ‖t‖ < 1) (hct : ‖c * t‖ < 1) :
    HasSum (fun n : ℕ ↦ (c * t) ^ n / (n ! : ℂ) * (meixner β c n).eval x)
      ((1 - c * t) ^ (-β - x) * (1 - t) ^ x) := by
  have h0 : ∀ k : ℕ, (0 : ℂ) + 1 + (k : ℂ) ≠ 0 := fun k ↦ by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + k).ne'
  have hbase := hasSum_assocMeixner_appellF1_second β hc 0 x h0 ht hct
  rw [appellF1_first_zero, mul_one] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  rw [zero_add, ascPochhammer_eval_one, assocMeixner_zero_param β hc n]

/-- **Integral representation of the generating function (`\eqref{int_repr_gener_AMP}`,
`main.tex:223-225`)**: for `c ≠ 0`, `0 < γ.re`, `‖t‖ < 1`, and `‖c * t‖ < 1`,
`∑' n, (c * t) ^ n / (γ + 1)_n * M_n(x; β, c, γ) =
  γ * (1 - c * t) ^ (-β - x) * (1 - t) ^ x *
    ∫ u in (0 : ℝ)..1, u ^ (γ - 1) * (1 - c * t * u) ^ (x + β - 1) * (1 - t * u) ^ (-x - 1)`. -/
theorem hasSum_assocMeixner_gf_integral (β : ℂ) {c : ℂ} (hc : c ≠ 0) {γ : ℂ}
    (hγ : 0 < γ.re) (x t : ℂ) (ht : ‖t‖ < 1) (hct : ‖c * t‖ < 1) :
    HasSum (fun n : ℕ ↦ (c * t) ^ n / (ascPochhammer ℂ n).eval (γ + 1) *
        (assocMeixner β c γ n).eval x)
      (γ * (1 - c * t) ^ (-β - x) * (1 - t) ^ x *
        ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (γ - 1) *
          (1 - c * t * (u : ℂ)) ^ (x + β - 1) * (1 - t * (u : ℂ)) ^ (-x - 1)) := by
  have hγ1 : ∀ k : ℕ, γ + 1 + (k : ℂ) ≠ 0 := fun k h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hbase := hasSum_assocMeixner_appellF1_second β hc γ x hγ1 ht hct
  rw [appellF1_eq_integral_succ hγ (1 - β - x) (1 + x) hct ht] at hbase
  convert hbase using 1
  simp only [show -(1 - β - x) = x + β - 1 by ring, show -(1 + x) = -x - 1 by ring]
  ring

end SecondGF

/-! ### Section 3: Corollary 2.1 (`(2.13)`, `\eqref{gen_MP}`), Repair, Errata, and Witness -/

section Corollary21

/-- **Repaired weighted Meixner generating function (`\eqref{gen_MP}` with `n = 0` split)**:
valid for all `γ : ℂ` with `∀ k : ℕ, γ + 1 + k ≠ 0` (including `γ = 0`), replacing the `n = 0`
term `γ / (0 + γ)` by `1`. -/
theorem hasSum_meixner_weighted_gf_repaired (β : ℂ) {c : ℂ} (hc : c ≠ 0) (γ : ℂ)
    (hγ : ∀ k : ℕ, γ + 1 + (k : ℂ) ≠ 0) (x t : ℂ) (ht : ‖t‖ < 1) (hct : ‖c * t‖ < 1) :
    HasSum
      (fun n : ℕ ↦ if n = 0 then (1 : ℂ) else
        γ * (c * t) ^ n / (((n : ℂ) + γ) * (n ! : ℂ)) * (meixner β c n).eval x)
      (appellF1 γ (x + β) (-x) (γ + 1) (c * t) t) := by
  let R₀ : ℝ := min 1 ‖c‖⁻¹
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hR₀ : 0 < R₀ := lt_min zero_lt_one (inv_pos.mpr hc_pos)
  have hball_bounds : ∀ z : ℂ, ‖z‖ < R₀ → ‖z‖ < 1 ∧ ‖c * z‖ < 1 := fun z hz ↦
    ⟨hz.trans_le (min_le_left _ _), by
      rw [norm_mul, mul_comm, ← lt_div_iff₀ hc_pos, ← inv_eq_one_div]
      exact hz.trans_le (min_le_right _ _)⟩
  let H : ℂ → ℂ := fun z ↦ appellF1 γ (x + β) (-x) (γ + 1) (c * z) z
  have mem_b {z : ℂ} : z ∈ Metric.ball (0 : ℂ) R₀ ↔ ‖z‖ < R₀ := by simp [dist_zero_right]
  let h : ℕ → ℂ := fun n ↦ (n ! : ℂ)⁻¹ * iteratedDeriv n H 0
  have hH_series : ∀ z : ℂ, ‖z‖ < R₀ → HasSum (fun n : ℕ ↦ h n * z ^ n) (H z) := fun z hz ↦
    (Complex.hasSum_taylorSeries_on_ball (fun w hw ↦ by
      obtain ⟨hw1, hcw1⟩ := hball_bounds w (mem_b.mp hw)
      exact (hasDerivAt_appellF1_succ_diag γ (x + β) (-x) hc hγ hw1
        hcw1).1.differentiableAt.differentiableWithinAt) (mem_b.mpr hz)).congr_fun
      fun n ↦ by simp only [sub_zero, smul_eq_mul, h]; ring
  have hh0 : h 0 = 1 := by simp [h, H]
  have hdiff_zero : ∀ z : ℂ, ‖z‖ < R₀ → HasSum (fun n : ℕ ↦
      (((n : ℂ) + γ) * h n - γ * c ^ n / (n ! : ℂ) * (meixner β c n).eval x) * z ^ n) 0 := by
    intro z hz
    obtain ⟨hz1, hcz1⟩ := hball_bounds z hz
    have hode := (hasDerivAt_appellF1_succ_diag γ (x + β) (-x) hc hγ hz1 hcz1).2
    rw [show -(x + β) = -β - x by ring, neg_neg] at hode
    have h1 : HasSum (fun n : ℕ ↦ ((n : ℂ) + γ) * h n * z ^ n) (z * deriv H z + γ * H z) :=
      ((Complex.hasSum_eulerThetaOp_ball hR₀ hH_series hz).add
        ((hH_series z hz).mul_left γ)).congr_fun fun _ ↦ by ring
    have h2 : HasSum (fun n : ℕ ↦ (γ * c ^ n / (n ! : ℂ) * (meixner β c n).eval x) * z ^ n)
        (γ * ((1 - c * z) ^ (-β - x) * (1 - z) ^ x)) := by
      refine ((Polynomial.hasSum_meixner_exp_gf β hc x z hz1 hcz1).mul_left γ).congr_fun
        fun n ↦ ?_
      rw [mul_pow]; ring
    rw [hode] at h1
    have hsub := h1.sub h2
    have hsub0 : γ * (1 - c * z) ^ (-β - x) * (1 - z) ^ x -
        γ * ((1 - c * z) ^ (-β - x) * (1 - z) ^ x) = 0 := by ring
    rw [hsub0] at hsub
    exact hsub.congr_fun fun _ ↦ by ring
  have hcoeff : ∀ n : ℕ, ((n : ℂ) + γ) * h n =
      γ * c ^ n / (n ! : ℂ) * (meixner β c n).eval x := fun n ↦
    sub_eq_zero.mp (eq_zero_of_hasSum_pow_zero hR₀ hdiff_zero n)
  have htR₀ : ‖t‖ < R₀ := lt_min ht (by
    rw [inv_eq_one_div, lt_div_iff₀ hc_pos, mul_comm, ← norm_mul]; exact hct)
  refine (hH_series t htR₀).congr_fun fun n ↦ ?_
  cases n with
  | zero => simp [hh0]
  | succ m =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    have hne : ((m + 1 : ℕ) : ℂ) + γ ≠ 0 := fun h0 ↦ by
      apply hγ m
      rw [Nat.cast_add, Nat.cast_one] at h0
      linear_combination h0
    have hm := hcoeff (m + 1)
    have hhm : h (m + 1) =
        γ * c ^ (m + 1) / ((((m + 1 : ℕ) : ℂ) + γ) * ((m + 1)! : ℂ)) *
          (meixner β c (m + 1)).eval x := by
      rw [mul_comm (((m + 1 : ℕ) : ℂ) + γ) (h (m + 1)), ← eq_div_iff hne] at hm
      rw [hm]
      field_simp
    rw [hhm, mul_pow]
    simp only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- **Weighted Meixner generating function (`\eqref{gen_MP}`, `main.tex:233`)**:
for `c ≠ 0`, `γ + k ≠ 0` (`∀ k : ℕ`), `‖t‖ < 1`, and `‖c * t‖ < 1`,
`∑' n, (γ * (c * t) ^ n / ((n + γ) * n!)) * M_n(x; β, c) =
  F₁(γ, x + β, -x; γ + 1; c * t, t)`. -/
theorem hasSum_meixner_weighted_gf (β : ℂ) {c : ℂ} (hc : c ≠ 0) (γ : ℂ)
    (hγ : ∀ k : ℕ, γ + (k : ℂ) ≠ 0) (x t : ℂ) (ht : ‖t‖ < 1) (hct : ‖c * t‖ < 1) :
    HasSum
      (fun n : ℕ ↦ γ * (c * t) ^ n / (((n : ℂ) + γ) * (n ! : ℂ)) * (meixner β c n).eval x)
      (appellF1 γ (x + β) (-x) (γ + 1) (c * t) t) := by
  have hγ₁ : ∀ k : ℕ, γ + 1 + (k : ℂ) ≠ 0 := fun k h0 ↦
    hγ (k + 1) (by push_cast; linear_combination h0)
  refine (hasSum_meixner_weighted_gf_repaired β hc γ hγ₁ x t ht hct).congr_fun fun n ↦ ?_
  cases n with
  | zero =>
    have hγ0 : γ ≠ 0 := by simpa using hγ 0
    simp [hγ0]
  | succ m => simp

private lemma continuousAt_range_sum {α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (n : ℕ) (f : ℕ → α → E) (x : α)
    (hf : ∀ k ∈ range n, ContinuousAt (f k) x) :
    ContinuousAt (fun y ↦ ∑ k ∈ range n, f k y) x := by
  induction n with
  | zero => simp [continuousAt_const]
  | succ m ih =>
    simp_rw [sum_range_succ]
    exact (ih fun k hk ↦ hf k (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hk)))).add
      (hf m (mem_range.mpr (Nat.lt_succ_self m)))

/-- **Corollary 2.1 bilinear identity (`(2.13)`, `main.tex:228-230`)**:
for `c ≠ 0`, `γ + k ≠ 0` (`∀ k ≤ n`),
`(n! / (γ + 1)_n) * M_n(x; β, c, γ) =
  ∑ k ≤ n, C(n, k) * (γ / (k + γ)) * M_{n - k}(x; β, c) * M_k(-x - 1; 2 - β, c)`. -/
theorem eval_assocMeixner_eq_sum_meixner (β : ℂ) {c : ℂ} (hc : c ≠ 0) (γ x : ℂ) (n : ℕ)
    (hγ : ∀ k ≤ n, γ + (k : ℂ) ≠ 0) :
    (n ! : ℂ) / (ascPochhammer ℂ n).eval (γ + 1) * (assocMeixner β c γ n).eval x =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) * (γ / ((k : ℂ) + γ)) *
          (meixner β c (n - k)).eval x * (meixner (2 - β) c k).eval (-x - 1) := by
  have hbase : ∀ γ' : ℂ, (∀ k : ℕ, γ' + (k : ℂ) ≠ 0) →
      (n ! : ℂ) / (ascPochhammer ℂ n).eval (γ' + 1) * (assocMeixner β c γ' n).eval x =
        ∑ k ∈ range (n + 1),
          (n.choose k : ℂ) * (γ' / ((k : ℂ) + γ')) *
            (meixner β c (n - k)).eval x * (meixner (2 - β) c k).eval (-x - 1) := by
    intro γ' hγ'
    have hγ'₁ : ∀ k : ℕ, γ' + 1 + (k : ℂ) ≠ 0 := fun k h0 ↦
      hγ' (k + 1) (by push_cast; linear_combination h0)
    let R₀ : ℝ := min 1 ‖c‖⁻¹
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hR₀ : 0 < R₀ := lt_min zero_lt_one (inv_pos.mpr hc_pos)
    have hball : ∀ z : ℂ, ‖z‖ < R₀ → ‖z‖ < 1 ∧ ‖c * z‖ < 1 := fun z hz ↦
      ⟨hz.trans_le (min_le_left _ _), by
        rw [norm_mul, mul_comm, ← lt_div_iff₀ hc_pos, ← inv_eq_one_div]
        exact hz.trans_le (min_le_right _ _)⟩
    let a : ℕ → ℂ := fun k ↦
      γ' * c ^ k / (((k : ℂ) + γ') * (k ! : ℂ)) * (meixner (2 - β) c k).eval (-x - 1)
    let b : ℕ → ℂ := fun m ↦ c ^ m / (m ! : ℂ) * (meixner β c m).eval x
    have ha_sum : ∀ z : ℂ, ‖z‖ < R₀ →
        HasSum (fun k ↦ a k * z ^ k) (appellF1 γ' (1 - β - x) (1 + x) (γ' + 1) (c * z) z) :=
      fun z hz ↦ by
      obtain ⟨hz1, hcz1⟩ := hball z hz
      have hs := hasSum_meixner_weighted_gf (2 - β) hc γ' hγ' (-x - 1) z hz1 hcz1
      rw [show -x - 1 + (2 - β) = 1 - β - x by ring, show -(-x - 1) = 1 + x by ring] at hs
      exact hs.congr_fun fun k ↦ by dsimp only [a]; rw [mul_pow]; ring
    have hb_sum : ∀ z : ℂ, ‖z‖ < R₀ →
        HasSum (fun m ↦ b m * z ^ m) ((1 - c * z) ^ (-β - x) * (1 - z) ^ x) :=
      fun z hz ↦ by
      obtain ⟨hz1, hcz1⟩ := hball z hz
      exact (Polynomial.hasSum_meixner_exp_gf β hc x z hz1 hcz1).congr_fun fun m ↦ by
        dsimp only [b]; rw [mul_pow]; ring
    have hdiff : ∀ z : ℂ, ‖z‖ < R₀ → HasSum (fun m : ℕ ↦
        (c ^ m / (ascPochhammer ℂ m).eval (γ' + 1) * (assocMeixner β c γ' m).eval x -
          ∑ k ∈ range (m + 1), a k * b (m - k)) * z ^ m) 0 := by
      intro z hz
      obtain ⟨hz1, hcz1⟩ := hball z hz
      have hgf := (hasSum_assocMeixner_appellF1_second β hc γ' x hγ'₁ hz1 hcz1).congr_fun
        fun m ↦ by rw [mul_pow]
      have ha_norm := summable_norm_of_hasSum_ball hR₀ ha_sum hz
      have hb_norm := summable_norm_of_hasSum_ball hR₀ hb_sum hz
      have hprod := hasSum_sum_range_mul_of_summable_norm ha_norm hb_norm
      have hprod_sum : (∑' k, a k * z ^ k) * (∑' m, b m * z ^ m) =
          (1 - c * z) ^ (-β - x) * (1 - z) ^ x *
            appellF1 γ' (1 - β - x) (1 + x) (γ' + 1) (c * z) z := by
        rw [(ha_sum z hz).tsum_eq, (hb_sum z hz).tsum_eq, mul_comm]
      rw [hprod_sum] at hprod
      have hprod' : HasSum (fun m : ℕ ↦ (∑ k ∈ range (m + 1), a k * b (m - k)) * z ^ m)
          ((1 - c * z) ^ (-β - x) * (1 - z) ^ x *
            appellF1 γ' (1 - β - x) (1 + x) (γ' + 1) (c * z) z) := by
        refine hprod.congr_fun fun m ↦ ?_
        rw [sum_mul]
        refine sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have hpow : z ^ m = z ^ k * z ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hkm]
        rw [hpow]; ring
      have hsub := hgf.sub hprod'
      rw [sub_self] at hsub
      exact hsub.congr_fun fun _ ↦ by ring
    have hcoeff := sub_eq_zero.mp (eq_zero_of_hasSum_pow_zero hR₀ hdiff n)
    have hcn : c ^ n ≠ 0 := pow_ne_zero n hc
    have hgn : (ascPochhammer ℂ n).eval (γ' + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_forall hγ'₁ n
    have hmul := congrArg (fun z : ℂ ↦ (n ! : ℂ) / c ^ n * z) hcoeff
    rw [mul_sum] at hmul
    calc (n ! : ℂ) / (ascPochhammer ℂ n).eval (γ' + 1) * (assocMeixner β c γ' n).eval x
        = (n ! : ℂ) / c ^ n *
            (c ^ n / (ascPochhammer ℂ n).eval (γ' + 1) * (assocMeixner β c γ' n).eval x) := by
          field_simp [hcn, hgn]
      _ = ∑ k ∈ range (n + 1), (n ! : ℂ) / c ^ n * (a k * b (n - k)) := hmul
      _ = _ := by
          refine sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
          have hch : (n.choose k : ℂ) * (k ! : ℂ) * ((n - k)! : ℂ) = (n ! : ℂ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
          have hpow : c ^ k * c ^ (n - k) = c ^ n := by rw [← pow_add, Nat.add_sub_cancel' hkn]
          have hkγ : (k : ℂ) + γ' ≠ 0 := fun h0 ↦ hγ' k (by linear_combination h0)
          dsimp only [a, b]
          field_simp [hcn, hkγ, Nat.cast_ne_zero.mpr k.factorial_ne_zero,
            Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero]
          rw [← hch, ← hpow]; ring
  have hgn : (ascPochhammer ℂ n).eval (γ + 1) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, hk, h0⟩
    exact hγ (k + 1) (by omega) (by push_cast; linear_combination h0)
  let path : ℝ → ℂ := fun ε ↦ γ + (ε : ℂ)
  have hpath : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 γ) := by
    simpa [path] using
      ((by fun_prop : Continuous path).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have htend_lhs : Tendsto (fun ε : ℝ ↦
      (n ! : ℂ) / (ascPochhammer ℂ n).eval (path ε + 1) * (assocMeixner β c (path ε) n).eval x)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((n ! : ℂ) / (ascPochhammer ℂ n).eval (γ + 1) * (assocMeixner β c γ n).eval x)) :=
    (tendsto_const_nhds.div
      ((continuous_ascPochhammer_eval_add 1 n).continuousAt.tendsto.comp hpath) hgn).mul
      ((continuous_eval_assocMeixner β c x n).continuousAt.tendsto.comp hpath)
  have htend_rhs : Tendsto (fun ε : ℝ ↦ ∑ k ∈ range (n + 1),
      (n.choose k : ℂ) * (path ε / ((k : ℂ) + path ε)) *
        (meixner β c (n - k)).eval x * (meixner (2 - β) c k).eval (-x - 1))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ k ∈ range (n + 1), (n.choose k : ℂ) * (γ / ((k : ℂ) + γ)) *
        (meixner β c (n - k)).eval x * (meixner (2 - β) c k).eval (-x - 1))) := by
    have hcont_sum : ContinuousAt (fun z : ℂ ↦ ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) * (z / ((k : ℂ) + z)) *
          (meixner β c (n - k)).eval x * (meixner (2 - β) c k).eval (-x - 1)) γ := by
      refine continuousAt_range_sum (n + 1) _ γ fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hkγ : (k : ℂ) + γ ≠ 0 := fun h0 ↦ hγ k hkn (by linear_combination h0)
      exact (((continuousAt_const.mul (continuousAt_id.div
        (continuousAt_const.add continuousAt_id) hkγ)).mul continuousAt_const).mul
        continuousAt_const)
    exact hcont_sum.tendsto.comp hpath
  refine tendsto_nhds_unique (htend_lhs.congr' ?_) htend_rhs
  filter_upwards [eventually_nhdsWithin_all_add_ne_zero γ] with ε hε
  exact hbase (path ε) hε

/-- **Erratum (`\eqref{gen_MP}`, `main.tex:232-234`) — pole at `γ = -1`**:
the paper's parenthetical `(γ arbitrary)` fails at negative integer `γ` (for instance `γ = -1`):
at `γ = -1, β = 1, c = 2, x = 0, t = 1 / 4`, we have `‖t‖ < ‖c‖⁻¹`, yet the `n = 1` LHS
denominator `1 + (-1) = 0` vanishes with nonzero numerator
`(-1) * (2 * (1/4))^1 * M_1(0; 1, 2) ≠ 0`, and in `F₁` the denominator
`(ascPochhammer ℂ 1).eval (-1 + 1) = 0` vanishes with nonzero numerator `(-1) * (0 + 1) ≠ 0`. -/
theorem erratum_gen_MP_pole_at_neg_one :
    ‖(1 / 4 : ℂ)‖ < ‖(2 : ℂ)‖⁻¹ ∧
      ((1 : ℂ) + (-1)) = 0 ∧
      (-1 : ℂ) * ((2 : ℂ) * (1 / 4)) ^ 1 * (meixner 1 2 1).eval 0 ≠ 0 ∧
      (ascPochhammer ℂ 1).eval ((-1 : ℂ) + 1) = 0 ∧
      (-1 : ℂ) * ((0 : ℂ) + 1) ≠ 0 := by
  refine ⟨by norm_num, by norm_num, ?_, by simp [ascPochhammer_one], by norm_num⟩
  rw [eval_zero_meixner]
  simp [ascPochhammer_one]

private lemma meixner_one_half_neg_one (n : ℕ) :
    (meixner (1 : ℂ) (1 / 2) n).eval (-1) = (2 : ℂ) ^ n * (n ! : ℂ) := by
  rw [eval_meixner]
  have h12 : 1 - (1 / 2 : ℂ)⁻¹ = -1 := by norm_num
  rw [h12]
  have hterm : ∀ k ∈ range (n + 1),
      (n.choose k : ℂ) * (-1 : ℂ) ^ k * (-1 : ℂ) ^ k *
        (ascPochhammer ℂ (n - k)).eval (1 + (k : ℂ)) * (ascPochhammer ℂ k).eval (-(-1 : ℂ)) =
      (n.choose k : ℂ) * (n ! : ℂ) := fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hsp : (ascPochhammer ℂ k).eval (1 : ℂ) *
        (ascPochhammer ℂ (n - k)).eval (1 + (k : ℂ)) = (ascPochhammer ℂ n).eval 1 := by
      have h := congrArg (eval (1 : ℂ)) (ascPochhammer_mul ℂ k (n - k))
      rw [Nat.add_sub_of_le hkn, eval_mul, eval_comp, eval_add, eval_X, eval_natCast] at h
      exact h
    have hneg : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
    calc (n.choose k : ℂ) * (-1 : ℂ) ^ k * (-1 : ℂ) ^ k *
            (ascPochhammer ℂ (n - k)).eval (1 + (k : ℂ)) * (ascPochhammer ℂ k).eval (-(-1 : ℂ))
        = (n.choose k : ℂ) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) *
            ((ascPochhammer ℂ k).eval 1 * (ascPochhammer ℂ (n - k)).eval (1 + (k : ℂ))) := by
          rw [neg_neg]; ring
      _ = (n.choose k : ℂ) * 1 * (n ! : ℂ) := by rw [hneg, hsp, ascPochhammer_eval_one]
      _ = (n.choose k : ℂ) * (n ! : ℂ) := by rw [mul_one]
  rw [sum_congr rfl hterm, ← sum_mul]
  have hbin : (∑ k ∈ range (n + 1), (n.choose k : ℂ)) = (2 : ℂ) ^ n := by
    simpa [one_add_one_eq_two] using (add_pow (1 : ℂ) 1 n).symm
  rw [hbin]

/-- **Erratum (`\eqref{gen_MP}`, `main.tex:233`) — omitted `|t| < 1` condition**:
the paper states only `|t| < |c|^{-1}`, omitting `|t| < 1`. When `c = 1 / 2, β = 1, γ = 1, x = -1`,
and `t = 3 / 2`, we have `1 ≤ ‖t‖` and `‖t‖ < ‖c‖⁻¹`, yet the LHS series reduces to
`∑ (3 / 2)^n / (n + 1)` and diverges (`¬ Summable`). -/
theorem erratum_gen_MP_not_summable_of_norm_ge_one :
    1 ≤ ‖(3 / 2 : ℂ)‖ ∧ ‖(3 / 2 : ℂ)‖ < ‖(1 / 2 : ℂ)‖⁻¹ ∧
      ¬ Summable (fun n : ℕ ↦
        (1 : ℂ) * ((1 / 2 : ℂ) * (3 / 2)) ^ n / (((n : ℂ) + 1) * (n ! : ℂ)) *
          (meixner 1 (1 / 2) n).eval (-1)) := by
  refine ⟨by norm_num, by norm_num, fun hs ↦ ?_⟩
  have ht0 := hs.tendsto_atTop_zero.norm
  simp only [norm_zero] at ht0
  have hge : ∀ m : ℕ, (1 : ℝ) ≤
      ‖(1 : ℂ) * ((1 / 2 : ℂ) * (3 / 2)) ^ (m + 4) /
        ((((m + 4 : ℕ) : ℂ) + 1) * ((m + 4)! : ℂ)) *
        (meixner 1 (1 / 2) (m + 4)).eval (-1)‖ := by
    intro m
    have heq : ∀ n : ℕ,
        (1 : ℂ) * ((1 / 2 : ℂ) * (3 / 2)) ^ n / (((n : ℂ) + 1) * (n ! : ℂ)) *
          (meixner 1 (1 / 2) n).eval (-1) =
        (3 / 2 : ℂ) ^ n / ((n : ℂ) + 1) := fun n ↦ by
      rw [meixner_one_half_neg_one]
      have hhalf : ((1 / 2 : ℂ) * 2) ^ n = 1 := by norm_num
      have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
      calc (1 : ℂ) * ((1 / 2 : ℂ) * (3 / 2)) ^ n / (((n : ℂ) + 1) * (n ! : ℂ)) *
              ((2 : ℂ) ^ n * (n ! : ℂ))
          = ((1 / 2 : ℂ) * 2) ^ n * (3 / 2 : ℂ) ^ n / ((n : ℂ) + 1) *
              ((n ! : ℂ) / (n ! : ℂ)) := by
            rw [mul_pow, mul_pow]
            field_simp [hfac, hn1]
        _ = (3 / 2 : ℂ) ^ n / ((n : ℂ) + 1) := by
            rw [hhalf, one_mul, div_self hfac, mul_one]
    rw [heq (m + 4)]
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [norm_div, norm_pow, show ‖(3 / 2 : ℂ)‖ = (3 / 2 : ℝ) by norm_num,
        show (((k + 1 + 4 : ℕ) : ℂ) + 1) = (((k + 6 : ℕ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [norm_div, norm_pow, show ‖(3 / 2 : ℂ)‖ = (3 / 2 : ℝ) by norm_num,
        show (((k + 4 : ℕ) : ℂ) + 1) = (((k + 5 : ℕ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)] at ih
      rw [pow_succ, one_le_div (by positivity)]
      rw [one_le_div (by positivity)] at ih
      push_cast at ih ⊢
      linarith
  have ht_shift := ht0.comp (tendsto_add_atTop_nat 4)
  linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds ht_shift hge]

/-- **Concrete joint non-vacuity witness** on `(c = 1/2, β = 2, γ = 1, x = 3, t = 1/4)`,
simultaneously witnessing the hypotheses and conclusions of Theorem 2.2, `\eqref{gen_AMP}`,
Corollary 2.1 `(2.13)`, and `\eqref{gen_MP}` (`(2.14)`). -/
theorem generatingFunctions_nonvacuity :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧ (0 : ℝ) < (1 : ℂ).re ∧
      (∀ k : ℕ, (1 : ℂ) + 1 + (k : ℂ) ≠ 0) ∧
      (∀ k : ℕ, (1 : ℂ) + 2 + (k : ℂ) ≠ 0) ∧
      (∀ k : ℕ, (1 : ℂ) + (k : ℂ) ≠ 0) ∧
      ‖(1 / 4 : ℂ)‖ < 1 ∧ ‖(1 / 2 : ℂ) * (1 / 4)‖ < 1 ∧
      ‖(1 / 4 : ℂ) * (1 - 1 / 2) / (1 - (1 / 2 : ℂ) * (1 / 4))‖ < 1 ∧
      HasSum (fun n : ℕ ↦ ((1 / 2 : ℂ) * (1 / 4)) ^ n / (ascPochhammer ℂ n).eval (1 + 2) *
          (assocMeixner 2 (1 / 2) 1 n).eval 3)
        ((1 - (1 / 2 : ℂ) * (1 / 4))⁻¹ *
          appellF1 1 1 (-3) (1 + 2) (1 / 4)
            ((1 / 4 : ℂ) * (1 - 1 / 2) / (1 - (1 / 2 : ℂ) * (1 / 4)))) ∧
      HasSum (fun n : ℕ ↦ ((1 / 2 : ℂ) * (1 / 4)) ^ n / (ascPochhammer ℂ n).eval (1 + 1) *
          (assocMeixner 2 (1 / 2) 1 n).eval 3)
        ((1 - (1 / 2 : ℂ) * (1 / 4)) ^ (-(2 : ℂ) - 3) * (1 - (1 / 4 : ℂ)) ^ (3 : ℂ) *
          appellF1 1 (1 - 2 - 3) (1 + 3) (1 + 1) ((1 / 2 : ℂ) * (1 / 4)) (1 / 4)) ∧
      (2 ! : ℂ) / (ascPochhammer ℂ 2).eval (1 + 1) * (assocMeixner 2 (1 / 2) 1 2).eval 3 =
        ∑ k ∈ range (2 + 1),
          ((2 : ℕ).choose k : ℂ) * ((1 : ℂ) / ((k : ℂ) + 1)) *
            (meixner 2 (1 / 2) (2 - k)).eval 3 *
            (meixner (2 - 2) (1 / 2) k).eval (-3 - 1) ∧
      HasSum (fun n : ℕ ↦ (1 : ℂ) * ((1 / 2 : ℂ) * (1 / 4)) ^ n /
          (((n : ℂ) + 1) * (n ! : ℂ)) * (meixner 2 (1 / 2) n).eval 3)
        (appellF1 1 (3 + 2) (-3) (1 + 1) ((1 / 2 : ℂ) * (1 / 4)) (1 / 4)) := by
  have h1 : ∀ k : ℕ, (1 : ℂ) + 1 + (k : ℂ) ≠ 0 := fun k ↦ by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + 1 + k).ne'
  have h2 : ∀ k : ℕ, (1 : ℂ) + 2 + (k : ℂ) ≠ 0 := fun k ↦ by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + 2 + k).ne'
  have h3 : ∀ k : ℕ, (1 : ℂ) + (k : ℂ) ≠ 0 := fun k ↦ by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + k).ne'
  refine ⟨by norm_num, by norm_num, by norm_num, h1, h2, h3, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_, ?_⟩
  · simpa using hasSum_assocMeixner_appellF1_of_Ioc 2 (c := 1 / 2) (by norm_num) (by norm_num)
      1 3 h2 (by norm_num : ‖(1 / 4 : ℂ)‖ < 1)
  · exact hasSum_assocMeixner_appellF1_second 2 (by norm_num) 1 3 h1 (by norm_num) (by norm_num)
  · exact eval_assocMeixner_eq_sum_meixner 2 (by norm_num) 1 3 2 fun k _ ↦ h3 k
  · exact hasSum_meixner_weighted_gf 2 (by norm_num) 1 h3 3 (1 / 4) (by norm_num) (by norm_num)

end Corollary21

end Papers.arxiv_2103_08367

end
