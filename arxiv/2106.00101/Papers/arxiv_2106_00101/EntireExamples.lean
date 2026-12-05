module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachid Bellaama, Benharrat Belaïdi, "Lower
   Bound Estimates of the Order of Meromorphic Solutions to Non-Homogeneous Linear
   Differential-Difference Equations", arXiv:2106.00101, https://arxiv.org/abs/2106.00101.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.Defs
public import Papers.arxiv_2106_00101.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases
import Papers.arxiv_2106_00101.EntireDiffDiff

/-!
# Entire-Coefficient Examples for Linear Differential-Difference Equations

Complete formalization of Examples `4.1` (Cases `1`–`4`) and `4.2` (Cases `1`–`3`) from Section 4
of Bellaama and Belaïdi (`main.tex`, `arXiv:2106.00101v1`) under
standard Lean axioms.

Each case defines the concrete shift vector, entire coefficient matrix, right-hand side, and
explicit entire solution `f(z) = exp(π^2 z^2)` or `g(z) = exp(2π i z^2)`, computes the exact
`nevanlinnaOrder`, `lowerOrder`, `maxModType`, and `maxModLowerType` invariants stated in
`main.tex`, and invokes `theorem_1_1_nonhomogeneous`, `theorem_1_1_homogeneous`, and `theorem_C`
directly to certify joint non-vacuity and sharpness across all hypothesis regimes.

## Main declarations

All declarations live in `namespace Papers.arxiv_2106_00101`:
* `example41Shifts`, `example41Sol`, `example41RHS12`, `example41RHS34`, `example41Case1Coeff`,
  `example41Case2Coeff`, `example41Case3Coeff`, `example41Case4Coeff`: shift, solution, right-hand
  side, and coefficient definitions for Example `4.1`.
* `example_4_1_case_1`, `example_4_1_case_2`, `example_4_1_case_3`, `example_4_1_case_4`:
  verification of all four non-homogeneous entire-coefficient regimes of Example `4.1` via
  `theorem_1_1_nonhomogeneous`.
* `example42Shifts`, `example42Sol`, `example42Case1Coeff`, `example42Case2Coeff`,
  `example42Case3Coeff`: shift, solution, and coefficient definitions for Example `4.2`.
* `example_4_2_case_1`, `example_4_2_case_2`, `example_4_2_case_3`: verification of all three
  homogeneous entire-coefficient regimes of Example `4.2` via `theorem_1_1_homogeneous` and
  `theorem_C`.

## Source correspondence

* `main.tex`:
  - Example `4.1`, Eq. `(4.1)`, Cases `1`–`4` (lines 1298–1394):
    `example_4_1_case_1`, `example_4_1_case_2`, `example_4_1_case_3`, `example_4_1_case_4`
  - Example `4.2`, Eq. `(4.2)`, Cases `1`–`3` (lines 1397–1456):
    `example_4_2_case_1`, `example_4_2_case_2`, `example_4_2_case_3`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_00101

open Asymptotics Complex Filter Metric Real Set Topology ValueDistribution
open scoped ENNReal

/-! ### Internal Polynomial, Exponential, and Maximum-Modulus Sandwich Helpers -/

private lemma diff_mat23 {a00 a01 a02 a10 a11 : ℂ → ℂ} (h00 : Differentiable ℂ a00)
    (h01 : Differentiable ℂ a01) (h02 : Differentiable ℂ a02) (h10 : Differentiable ℂ a10)
    (h11 : Differentiable ℂ a11) (i : Fin 2) (j : Fin 3) :
    Differentiable ℂ ((![![a00, a01, a02], ![a10, a11, (0 : ℂ → ℂ)]] :
      Fin 2 → Fin 3 → ℂ → ℂ) i j) := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact h00 | ⟨0, _⟩, ⟨1, _⟩ => exact h01 | ⟨0, _⟩, ⟨2, _⟩ => exact h02
  | ⟨1, _⟩, ⟨0, _⟩ => exact h10 | ⟨1, _⟩, ⟨1, _⟩ => exact h11
  | ⟨1, _⟩, ⟨2, _⟩ => exact differentiable_const 0

private lemma diff_mat32 {a00 a11 a20 : ℂ → ℂ} (h00 : Differentiable ℂ a00)
    (h11 : Differentiable ℂ a11) (h20 : Differentiable ℂ a20) (i : Fin 3) (j : Fin 2) :
    Differentiable ℂ ((![![a00, (0 : ℂ → ℂ)], ![(0 : ℂ → ℂ), a11], ![a20, (0 : ℂ → ℂ)]] :
      Fin 3 → Fin 2 → ℂ → ℂ) i j) := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact h00 | ⟨0, _⟩, ⟨1, _⟩ => exact differentiable_const 0
  | ⟨1, _⟩, ⟨0, _⟩ => exact differentiable_const 0 | ⟨1, _⟩, ⟨1, _⟩ => exact h11
  | ⟨2, _⟩, ⟨0, _⟩ => exact h20 | ⟨2, _⟩, ⟨1, _⟩ => exact differentiable_const 0

private lemma not_codiscrete_zero_of_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {z₀ : ℂ} (hz₀ : f z₀ ≠ 0) : ¬ (f =ᶠ[codiscrete ℂ] 0) := fun hcod ↦ by
  have h1 : ∀ᶠ z in 𝓝[≠] z₀, f z = 0 := mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod z₀
  have h2 : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 :=
    (hf.continuous.continuousAt.eventually_ne hz₀).filter_mono nhdsWithin_le_nhds
  rcases (h1.and h2).exists with ⟨_, hz1, hz2⟩; exact hz2 hz1

private lemma quad_eval_eq (a b c : ℂ) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2).eval =
      fun z : ℂ ↦ a + b * z + c * z ^ 2 := by ext z; simp

private lemma nevanlinnaOrder_quad (a b c : ℂ) :
    nevanlinnaOrder (fun z : ℂ ↦ a + b * z + c * z ^ 2) = 0 := by
  rw [← quad_eval_eq]; exact nevanlinnaOrder_polynomial_eval _

private lemma lowerOrder_quad (a b c : ℂ) :
    lowerOrder (fun z : ℂ ↦ a + b * z + c * z ^ 2) = 0 := by
  rw [← quad_eval_eq]; exact lowerOrder_polynomial_eval _

private lemma neg_cexp_sq_growth :
    lowerOrder (fun z : ℂ ↦ -Complex.exp (z ^ 2)) = 2 ∧
      maxModLowerType (fun z : ℂ ↦ -Complex.exp (z ^ 2)) = 1 := by
  let g : ℂ → ℂ := fun z ↦ Complex.exp ((1 : ℂ) * z ^ 2)
  have hg : Differentiable ℂ g := by dsimp [g]; fun_prop
  have hord : maxModLowerOrder (-g) = maxModLowerOrder g := by
    simp [maxModLowerOrder_def, maxMod_neg]
  rw [show (fun z : ℂ ↦ -Complex.exp (z ^ 2)) = -g by ext z; simp [g],
    ← maxModLowerOrder_eq_lowerOrder hg.neg, hord,
    show maxModLowerType (-g) = maxModLowerType g by simp [maxModLowerType_def, hord, maxMod_neg]]
  exact ⟨by simpa [g] using
      maxModLowerOrder_cexp_mul_pow (a := (1 : ℂ)) one_ne_zero (by omega : 1 ≤ 2),
    by simpa [g] using maxModLowerType_cexp_mul_pow (a := (1 : ℂ)) one_ne_zero (by omega : 1 ≤ 2)⟩

private lemma isLittleO_maxMod_const_pow (c : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    (fun r : ℝ ↦ maxMod (fun _ : ℂ ↦ c) r) =o[atTop] fun r : ℝ ↦ r ^ k := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · exact (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (Nat.one_le_iff_ne_zero.mp hk))).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun r hr ↦ by dsimp only; rw [maxMod_const c hr])
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr h0
    exact absurd h0 (pow_ne_zero k hr.ne')

private lemma isLittleO_maxMod_linear_sq (b c : ℂ) :
    (fun r : ℝ ↦ maxMod (fun z : ℂ ↦ b * z + c) r) =o[atTop] fun r : ℝ ↦ r ^ 2 := by
  let L : ℂ → ℂ := fun z ↦ b * z + c
  have hL : Continuous L := by dsimp [L]; fun_prop
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine squeeze_zero' (eventually_ge_atTop (1 : ℝ) |>.mono fun r _ ↦
        div_nonneg (maxMod_nonneg L r) (sq_nonneg r)) ?_
      ((tendsto_const_nhds (x := ‖b‖ + ‖c‖)).div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    obtain ⟨z, hz, hzeq⟩ := exists_mem_sphere_norm_eq_maxMod hL (zero_le_one.trans hr)
    have hzr : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    have hbd : maxMod L r ≤ (‖b‖ + ‖c‖) * r := by
      rw [← hzeq]; dsimp [L]
      exact (by simpa [norm_mul, hzr] using norm_add_le (b * z) c : ‖b * z + c‖ ≤ ‖b‖ * r + ‖c‖)
        |>.trans (add_le_add_right (le_mul_of_one_le_right (norm_nonneg c) hr) _)
        |>.trans_eq (by ring)
    exact (div_le_div_of_nonneg_right hbd (sq_nonneg r)).trans_eq
      (by dsimp only [id_eq]; rw [sq, mul_div_mul_right _ _ (zero_lt_one.trans_le hr).ne'])
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr h0
    exact absurd h0 (pow_ne_zero 2 hr.ne')

private lemma cexp_linear_growth {a : ℂ} (ha : a ≠ 0) (c : ℂ) :
    nevanlinnaOrder (fun z : ℂ ↦ Complex.exp (a * z + c)) = 1 ∧
      lowerOrder (fun z : ℂ ↦ Complex.exp (a * z + c)) = 1 ∧
      maxModType (fun z : ℂ ↦ Complex.exp (a * z + c)) = ENNReal.ofReal ‖a‖ ∧
      maxModLowerType (fun z : ℂ ↦ Complex.exp (a * z + c)) = ENNReal.ofReal ‖a‖ := by
  have hd : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (a * z + c)) := by fun_prop
  have ho := isLittleO_maxMod_const_pow c le_rfl
  rw [← maxModOrder_eq_nevanlinnaOrder hd, ← maxModLowerOrder_eq_lowerOrder hd,
    show (fun z : ℂ ↦ Complex.exp (a * z + c)) = fun z ↦ Complex.exp (a * z ^ 1 + c) by
      ext z; simp]
  exact ⟨by simpa using maxModOrder_cexp_mul_pow_add ha le_rfl continuous_const ho,
    by simpa using maxModLowerOrder_cexp_mul_pow_add ha le_rfl continuous_const ho,
    maxModType_cexp_mul_pow_add ha le_rfl continuous_const ho,
    maxModLowerType_cexp_mul_pow_add ha le_rfl continuous_const ho⟩

private lemma cexp_quad_growth {a : ℂ} (ha : a ≠ 0) (b c : ℂ) :
    nevanlinnaOrder (fun z : ℂ ↦ Complex.exp (a * z ^ 2 + b * z + c)) = 2 ∧
      lowerOrder (fun z : ℂ ↦ Complex.exp (a * z ^ 2 + b * z + c)) = 2 ∧
      maxModType (fun z : ℂ ↦ Complex.exp (a * z ^ 2 + b * z + c)) = ENNReal.ofReal ‖a‖ ∧
      maxModLowerType (fun z : ℂ ↦ Complex.exp (a * z ^ 2 + b * z + c)) = ENNReal.ofReal ‖a‖ := by
  have hd : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (a * z ^ 2 + b * z + c)) := by fun_prop
  have hc : Continuous (fun z : ℂ ↦ b * z + c) := by fun_prop
  have ho := isLittleO_maxMod_linear_sq b c
  rw [← maxModOrder_eq_nevanlinnaOrder hd, ← maxModLowerOrder_eq_lowerOrder hd,
    show (fun z : ℂ ↦ Complex.exp (a * z ^ 2 + b * z + c)) =
      fun z ↦ Complex.exp (a * z ^ 2 + (b * z + c)) by ext z; ring_nf]
  exact ⟨by simpa using maxModOrder_cexp_mul_pow_add ha (by omega : 1 ≤ 2) hc ho,
    by simpa using maxModLowerOrder_cexp_mul_pow_add ha (by omega : 1 ≤ 2) hc ho,
    maxModType_cexp_mul_pow_add ha (by omega : 1 ≤ 2) hc ho,
    maxModLowerType_cexp_mul_pow_add ha (by omega : 1 ≤ 2) hc ho⟩

private lemma tendsto_posLog_mul_pow_div_log_aux {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ ↦ Real.posLog (c * r ^ k) / Real.log r) atTop (𝓝 (k : ℝ)) := by
  have hkne : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  have hlim : Tendsto (fun r : ℝ ↦ Real.log c / Real.log r + (k : ℝ)) atTop (𝓝 (k : ℝ)) := by
    simpa using ((tendsto_const_nhds (x := Real.log c)).div_atTop Real.tendsto_log_atTop).add
      tendsto_const_nhds
  refine hlim.congr' ((eventually_gt_atTop (1 : ℝ)).and
    (((tendsto_pow_atTop hkne).const_mul_atTop hc).eventually_ge_atTop 1) |>.mono
    fun r ⟨hr1, h1⟩ ↦ ?_)
  dsimp only
  rw [Real.posLog_apply, max_eq_right (Real.log_nonneg h1),
    Real.log_mul hc.ne' (pow_pos (zero_lt_one.trans hr1) k).ne', Real.log_pow, add_div,
    mul_div_assoc, div_self (Real.log_pos hr1).ne', mul_one]

private lemma growth_of_maxMod_sandwich {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {k : ℕ} (hk : 1 ≤ k) {τ c₁ C₂ : ℝ} (hτ : 0 < τ) (hc₁ : 0 < c₁) (hC₂ : 0 < C₂)
    (hsand : ∀ᶠ r : ℝ in atTop,
      c₁ * Real.exp (τ * r ^ k) ≤ maxMod f r ∧ maxMod f r ≤ C₂ * r * Real.exp (τ * r ^ k)) :
    lowerOrder f = k ∧ maxModLowerType f = ENNReal.ofReal τ := by
  have hkne : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  have hlog_pow : Tendsto (fun r : ℝ ↦ Real.log r / r ^ k) atTop (𝓝 0) :=
    squeeze_zero' (eventually_ge_atTop (1 : ℝ) |>.mono fun r hr ↦
      div_nonneg (Real.log_nonneg hr) (pow_nonneg (zero_le_one.trans hr) k))
      (eventually_ge_atTop (1 : ℝ) |>.mono fun r hr ↦
        div_le_div_of_nonneg_left (Real.log_nonneg hr) (zero_lt_one.trans_le hr)
          (le_self_pow₀ hr hkne))
      (by simpa using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero)
  have hlo_lim : Tendsto (fun r : ℝ ↦ Real.log c₁ / r ^ k + τ) atTop (𝓝 τ) := by
    simpa using ((tendsto_const_nhds (x := Real.log c₁)).div_atTop (tendsto_pow_atTop hkne)).add
      tendsto_const_nhds
  have hhi_lim : Tendsto (fun r : ℝ ↦ Real.log C₂ / r ^ k + Real.log r / r ^ k + τ)
      atTop (𝓝 τ) := by
    simpa using (((tendsto_const_nhds (x := Real.log C₂)).div_atTop
      (tendsto_pow_atTop hkne)).add hlog_pow).add tendsto_const_nhds
  have hev1 : ∀ᶠ r : ℝ in atTop, 1 ≤ c₁ * Real.exp (τ * r ^ k) :=
    ((Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop hkne).const_mul_atTop hτ)).const_mul_atTop
      hc₁).eventually_ge_atTop 1
  have hdiv : Tendsto (fun r : ℝ ↦ Real.posLog (maxMod f r) / r ^ k) atTop (𝓝 τ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ), hev1, hsand] with r hr1 h1 ⟨hlo, _⟩
      have hrk : 0 < r ^ k := pow_pos (zero_lt_one.trans hr1) k
      rw [Real.posLog_apply, max_eq_right (Real.log_nonneg (h1.trans hlo))]
      have hle := Real.log_le_log (zero_lt_one.trans_le h1) hlo
      rw [Real.log_mul hc₁.ne' (Real.exp_pos _).ne', Real.log_exp] at hle
      exact (by rw [add_div, mul_div_cancel_right₀ _ hrk.ne'] :
        Real.log c₁ / r ^ k + τ = _).trans_le (div_le_div_of_nonneg_right hle hrk.le)
    · filter_upwards [eventually_gt_atTop (1 : ℝ), hev1, hsand] with r hr1 h1 ⟨hlo, hhi⟩
      have hr0 : 0 < r := zero_lt_one.trans hr1
      have hrk : 0 < r ^ k := pow_pos hr0 k
      rw [Real.posLog_apply, max_eq_right (Real.log_nonneg (h1.trans hlo))]
      have hle := Real.log_le_log (zero_lt_one.trans_le (h1.trans hlo)) hhi
      rw [Real.log_mul (mul_pos hC₂ hr0).ne' (Real.exp_pos _).ne',
        Real.log_mul hC₂.ne' hr0.ne', Real.log_exp] at hle
      exact (div_le_div_of_nonneg_right hle hrk.le).trans_eq
        (by rw [add_div, add_div, mul_div_cancel_right₀ _ hrk.ne'])
  have hord_lim : Tendsto (fun r : ℝ ↦ Real.posLog (Real.posLog (maxMod f r)) / Real.log r)
      atTop (𝓝 (k : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_posLog_mul_pow_div_log_aux hk (half_pos hτ))
      (tendsto_posLog_mul_pow_div_log_aux hk (mul_pos two_pos hτ)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ),
        hdiv.eventually (Ici_mem_nhds (by linarith : τ / 2 < τ))] with r hr1 hr_ge
      have h1 := mul_le_mul_of_nonneg_right hr_ge (pow_nonneg (zero_lt_one.trans hr1).le k)
      rw [div_mul_cancel₀ _ (pow_ne_zero k (zero_lt_one.trans hr1).ne')] at h1
      exact div_le_div_of_nonneg_right
        (Real.posLog_le_posLog (neg_one_lt_zero.le.trans (by positivity)) h1)
        (Real.log_pos hr1).le
    · filter_upwards [eventually_gt_atTop (1 : ℝ),
        hdiv.eventually (Iic_mem_nhds (by linarith : τ < 2 * τ))] with r hr1 hr_le
      have h1 := mul_le_mul_of_nonneg_right hr_le (pow_nonneg (zero_lt_one.trans hr1).le k)
      rw [div_mul_cancel₀ _ (pow_ne_zero k (zero_lt_one.trans hr1).ne')] at h1
      exact div_le_div_of_nonneg_right (Real.posLog_le_posLog
        (neg_one_lt_zero.le.trans Real.posLog_nonneg) h1) (Real.log_pos hr1).le
  have hmlord : maxModLowerOrder f = k := by
    rw [maxModLowerOrder_def]
    simpa [Function.comp_def] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hord_lim).liminf_eq
  rw [← maxModLowerOrder_eq_lowerOrder hf,
    maxModLowerType_eq_of_pos_of_lt_top (hmlord ▸ by exact_mod_cast hk)
      (hmlord ▸ ENNReal.natCast_lt_top k),
    hmlord, ENNReal.toReal_natCast]
  exact ⟨rfl, by simpa [Function.comp_def, Real.rpow_natCast] using
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdiv).liminf_eq⟩

private lemma example41_A01_growth :
    let h : ℂ → ℂ := fun z ↦ 2 * (Real.pi : ℂ) ^ 2 * (z + 1) *
      Complex.exp (2 * (Real.pi : ℂ) ^ 2 * z + (Real.pi : ℂ) ^ 2)
    nevanlinnaOrder h = 1 ∧ lowerOrder h = 1 := by
  intro h
  let e : ℂ → ℂ := fun z ↦ Complex.exp ((2 * (Real.pi : ℂ) ^ 2) * z + (Real.pi : ℂ) ^ 2)
  let p : ℂ → ℂ := fun z ↦ 2 * (Real.pi : ℂ) ^ 2 + (2 * (Real.pi : ℂ) ^ 2) * z + 0 * z ^ 2
  have he_m : Meromorphic e :=
    fun z ↦ ((by dsimp [e]; fun_prop : Differentiable ℂ e).analyticAt z).meromorphicAt
  have hp_d : Differentiable ℂ p := by dsimp [p]; fun_prop
  have hp_m : Meromorphic p := fun z ↦ (hp_d.analyticAt z).meromorphicAt
  have ha : (2 * (Real.pi : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hg := cexp_linear_growth ha ((Real.pi : ℂ) ^ 2)
  have he_ord : nevanlinnaOrder e = 1 := hg.1
  have he_lord : lowerOrder e = 1 := hg.2.1
  have hp_ord : nevanlinnaOrder p = 0 := nevanlinnaOrder_quad _ _ _
  have hp_ne := not_codiscrete_zero_of_ne_zero hp_d (z₀ := 0) (by simp [p, ha])
  rw [show h = e * p by ext z; dsimp [h, e, p]; ring]
  exact ⟨(nevanlinnaOrder_mul_eq_left_of_lt he_m hp_m (by simp [hp_ord, he_ord]) hp_ne).trans
      he_ord,
    (lowerOrder_mul_eq_left_of_nevanlinnaOrder_lt he_m hp_m (by simp [hp_ord, he_lord])
      hp_ne).trans he_lord⟩

private lemma example41_sum_growth {a : ℝ} (ha : 1 < a) :
    let h : ℂ → ℂ := fun z ↦ 2 * (Real.pi : ℂ) ^ 2 * (z + 1) * Complex.exp (z ^ 2) +
      Complex.exp (-((a : ℂ) * z ^ 2) - (Real.pi : ℂ) ^ 2)
    lowerOrder h = 2 ∧ maxModLowerType h = ENNReal.ofReal a := by
  intro h
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hd : Differentiable ℂ h := by dsimp [h]; fun_prop
  let C₀ : ℝ := 8 * Real.pi ^ 2 * Real.exp (Real.pi ^ 2)
  have hev_dom : ∀ᶠ r : ℝ in atTop, C₀ * r ≤ Real.exp ((a - 1) * r ^ 2) := by
    have hsmall := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop (sub_pos.mpr ha))).eventually
        (Iio_mem_nhds (div_pos (sub_pos.mpr ha) (by positivity : 0 < C₀)))
    filter_upwards [eventually_ge_atTop (1 : ℝ), hsmall] with r hr1 hlt
    dsimp only [Function.comp_def, id_eq] at hlt
    have h1 : C₀ * r * Real.exp (-((a - 1) * r)) ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_left hlt.le (by positivity : 0 ≤ C₀ / (a - 1))
      rwa [show C₀ / (a - 1) * (((a - 1) * r) ^ 1 * Real.exp (-((a - 1) * r))) =
          C₀ * r * Real.exp (-((a - 1) * r)) by field_simp [sub_ne_zero.mpr ha.ne'],
        show C₀ / (a - 1) * ((a - 1) / C₀) = 1 by
          field_simp [sub_ne_zero.mpr ha.ne', (by positivity : C₀ ≠ 0)]] at h2
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((a - 1) * r)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
    exact hmul.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hr1 (by omega)) (sub_pos.mpr ha).le))
  have hc₁ : 0 < 1 / 2 * Real.exp (-Real.pi ^ 2) := by positivity
  have hC₂ : 0 < 2 * Real.exp (-Real.pi ^ 2) := by positivity
  refine growth_of_maxMod_sandwich hd (by omega : 1 ≤ 2) ha0 hc₁ hC₂ ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), hev_dom] with r hr1 hdom
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  have hg2_bd : ∀ z : ℂ, ‖z‖ = r → ‖2 * (Real.pi : ℂ) ^ 2 * (z + 1) * Complex.exp (z ^ 2)‖ ≤
      (1 / 2 * Real.exp (-Real.pi ^ 2)) * Real.exp (a * r ^ 2) := fun z hzr ↦ by
    have hz1 : ‖z + 1‖ ≤ 2 * r :=
      (by simpa [hzr] using norm_add_le z 1 : ‖z + 1‖ ≤ r + 1).trans (by linarith)
    have hre : (z ^ 2).re ≤ r ^ 2 := by
      have h1 := Complex.re_le_norm (z ^ 2); rwa [norm_pow, hzr] at h1
    have hm := mul_le_mul_of_nonneg_right hdom (mul_nonneg hc₁.le (Real.exp_pos (r ^ 2)).le)
    have hexp0 : Real.exp (Real.pi ^ 2) * Real.exp (-Real.pi ^ 2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [show C₀ * r * (1 / 2 * Real.exp (-Real.pi ^ 2) * Real.exp (r ^ 2)) =
        4 * Real.pi ^ 2 * r * Real.exp (r ^ 2) by
          dsimp [C₀]; linear_combination 4 * Real.pi ^ 2 * r * Real.exp (r ^ 2) * hexp0,
      show Real.exp ((a - 1) * r ^ 2) * (1 / 2 * Real.exp (-Real.pi ^ 2) * Real.exp (r ^ 2)) =
        (1 / 2 * Real.exp (-Real.pi ^ 2)) * Real.exp (a * r ^ 2) by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring] at hm
    rw [norm_mul, norm_mul, show (2 * (Real.pi : ℂ) ^ 2 : ℂ) = ((2 * Real.pi ^ 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp]
    exact (by gcongr : 2 * Real.pi ^ 2 * ‖z + 1‖ * Real.exp (z ^ 2).re ≤
      2 * Real.pi ^ 2 * (2 * r) * Real.exp (r ^ 2)).trans_eq (by ring) |>.trans hm
  constructor
  · let z₀ : ℂ := (r : ℂ) * Complex.I
    have hzr₀ : ‖z₀‖ = r := by simp [z₀, abs_of_nonneg hr0]
    have hg1_eq : ‖Complex.exp (-((a : ℂ) * z₀ ^ 2) - (Real.pi : ℂ) ^ 2)‖ =
        Real.exp (-Real.pi ^ 2) * Real.exp (a * r ^ 2) := by
      rw [show (-((a : ℂ) * z₀ ^ 2) - (Real.pi : ℂ) ^ 2 : ℂ) =
          ((-Real.pi ^ 2 + a * r ^ 2 : ℝ) : ℂ) by
            dsimp [z₀]; rw [mul_pow, Complex.I_sq]; push_cast; ring,
        Complex.norm_exp, Complex.ofReal_re, Real.exp_add]
    have htri := norm_sub_norm_le (Complex.exp (-((a : ℂ) * z₀ ^ 2) - (Real.pi : ℂ) ^ 2))
      (-(2 * (Real.pi : ℂ) ^ 2 * (z₀ + 1) * Complex.exp (z₀ ^ 2)))
    rw [norm_neg, ← show h z₀ = Complex.exp (-((a : ℂ) * z₀ ^ 2) - (Real.pi : ℂ) ^ 2) -
        -(2 * (Real.pi : ℂ) ^ 2 * (z₀ + 1) * Complex.exp (z₀ ^ 2)) by dsimp [h]; ring] at htri
    have hb2 := hg2_bd z₀ hzr₀
    exact (by linarith : (1 / 2 * Real.exp (-Real.pi ^ 2)) * Real.exp (a * r ^ 2) ≤ ‖h z₀‖).trans
      (norm_le_maxMod_of_mem_sphere hd.continuous (mem_sphere_zero_iff_norm.mpr hzr₀))
  · obtain ⟨z, hz, hzeq⟩ := exists_mem_sphere_norm_eq_maxMod hd.continuous hr0
    have hzr : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    rw [← hzeq]
    have hg1_bd : ‖Complex.exp (-((a : ℂ) * z ^ 2) - (Real.pi : ℂ) ^ 2)‖ ≤
        Real.exp (-Real.pi ^ 2) * Real.exp (a * r ^ 2) := by
      rw [Complex.norm_exp, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h1 := Complex.re_le_norm (-((a : ℂ) * z ^ 2))
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le, norm_pow, hzr] at h1
      rw [Complex.sub_re, show ((Real.pi : ℂ) ^ 2).re = Real.pi ^ 2 by norm_cast]; linarith
    have hb2 := hg2_bd z hzr
    have hexp_pos : 0 < Real.exp (-Real.pi ^ 2) * Real.exp (a * r ^ 2) := by positivity
    exact ((norm_add_le _ _).trans (by linarith : _ ≤
      (2 * Real.exp (-Real.pi ^ 2)) * Real.exp (a * r ^ 2))).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC₂.le hr1) (Real.exp_pos _).le)

private lemma example42_A20_growth {d M : ℝ} (hd0 : 0 ≤ d) (hM : 0 < M) (hdM : d ≤ 2 * M) :
    let h : ℂ → ℂ := fun z ↦ (4 * (Real.pi : ℂ) * Complex.I * (1 - z) -
      Complex.exp ((d : ℂ) * (Real.pi : ℂ) * Complex.I * z)) *
        Complex.exp (-(M : ℂ) * (Real.pi : ℂ) * Complex.I * z)
    lowerOrder h = 1 ∧ maxModLowerType h = ENNReal.ofReal (M * Real.pi) := by
  intro h
  have hd : Differentiable ℂ h := by dsimp [h]; fun_prop
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  suffices hsand : ∀ᶠ r : ℝ in atTop, 1 * Real.exp (M * Real.pi * r ^ 1) ≤ maxMod h r ∧
      maxMod h r ≤ (8 * Real.pi + 1) * r * Real.exp (M * Real.pi * r ^ 1) by
    simpa using growth_of_maxMod_sandwich hd le_rfl (mul_pos hM Real.pi_pos) zero_lt_one
      (by positivity : 0 < 8 * Real.pi + 1) hsand
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  constructor
  · let z₀ : ℂ := (r : ℂ) * Complex.I
    have hzr₀ : ‖z₀‖ = r := by simp [z₀, abs_of_nonneg hr0]
    have hlin : 12 ≤ ‖4 * (Real.pi : ℂ) * Complex.I * (1 - z₀)‖ := by
      have hre : (4 * (Real.pi : ℂ) * Complex.I * (1 - z₀)).re = 4 * Real.pi * r := by
        rw [show 4 * (Real.pi : ℂ) * Complex.I * (1 - z₀) =
            ((4 * Real.pi * r : ℝ) : ℂ) + ((4 * Real.pi : ℝ) : ℂ) * Complex.I by
          dsimp [z₀]
          rw [show 4 * (Real.pi : ℂ) * Complex.I * (1 - (r : ℂ) * Complex.I) =
              -4 * (Real.pi : ℂ) * (r : ℂ) * Complex.I ^ 2 +
                4 * (Real.pi : ℂ) * Complex.I by ring,
            Complex.I_sq]
          push_cast; ring]; simp
      have h1 : 4 * Real.pi * r ≤ ‖4 * (Real.pi : ℂ) * Complex.I * (1 - z₀)‖ := by
        rw [← hre]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
      nlinarith
    have hexp_d : ‖Complex.exp ((d : ℂ) * (Real.pi : ℂ) * Complex.I * z₀)‖ ≤ 1 := by
      rw [show (d : ℂ) * (Real.pi : ℂ) * Complex.I * z₀ = ((-(d * Real.pi * r) : ℝ) : ℂ) by
          dsimp [z₀]
          rw [show (d : ℂ) * (Real.pi : ℂ) * Complex.I * ((r : ℂ) * Complex.I) =
              (d : ℂ) * (Real.pi : ℂ) * (r : ℂ) * Complex.I ^ 2 by ring, Complex.I_sq]
          push_cast; ring, Complex.norm_exp, Complex.ofReal_re]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hexp_M : ‖Complex.exp (-(M : ℂ) * (Real.pi : ℂ) * Complex.I * z₀)‖ =
        Real.exp (M * Real.pi * r) := by
      rw [show -(M : ℂ) * (Real.pi : ℂ) * Complex.I * z₀ = ((M * Real.pi * r : ℝ) : ℂ) by
          dsimp [z₀]
          rw [show -(M : ℂ) * (Real.pi : ℂ) * Complex.I * ((r : ℂ) * Complex.I) =
              -(M : ℂ) * (Real.pi : ℂ) * (r : ℂ) * Complex.I ^ 2 by ring, Complex.I_sq]
          push_cast; ring, Complex.norm_exp, Complex.ofReal_re]
    have htri := norm_sub_norm_le (4 * (Real.pi : ℂ) * Complex.I * (1 - z₀))
      (Complex.exp ((d : ℂ) * (Real.pi : ℂ) * Complex.I * z₀))
    rw [pow_one]
    exact (show 1 * Real.exp (M * Real.pi * r) ≤ ‖h z₀‖ by
      dsimp [h]; rw [norm_mul, hexp_M]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans
        (norm_le_maxMod_of_mem_sphere hd.continuous (mem_sphere_zero_iff_norm.mpr hzr₀))
  · obtain ⟨z, hz, hzeq⟩ := exists_mem_sphere_norm_eq_maxMod hd.continuous hr0
    have hzr : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    rw [← hzeq, pow_one, show h z = 4 * (Real.pi : ℂ) * Complex.I * (1 - z) *
        Complex.exp (-(M : ℂ) * (Real.pi : ℂ) * Complex.I * z) -
          Complex.exp (((d - M : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I * z) by
      dsimp [h]; rw [sub_mul, ← Complex.exp_add]; congr 2; push_cast; ring]
    have ht1 : ‖4 * (Real.pi : ℂ) * Complex.I * (1 - z) *
        Complex.exp (-(M : ℂ) * (Real.pi : ℂ) * Complex.I * z)‖ ≤
          8 * Real.pi * r * Real.exp (M * Real.pi * r) := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_exp]
      have hz1 : ‖1 - z‖ ≤ 2 * r :=
        (by simpa [hzr] using norm_sub_le (1 : ℂ) z : ‖1 - z‖ ≤ 1 + r).trans (by linarith)
      have hre : (-(M : ℂ) * (Real.pi : ℂ) * Complex.I * z).re ≤ M * Real.pi * r := by
        simpa [norm_mul, Real.norm_of_nonneg hM.le, Real.norm_of_nonneg Real.pi_pos.le, hzr] using
          Complex.re_le_norm (-(M : ℂ) * (Real.pi : ℂ) * Complex.I * z)
      exact (by gcongr : 4 * Real.pi * ‖1 - z‖ * Real.exp _ ≤
        4 * Real.pi * (2 * r) * Real.exp (M * Real.pi * r)).trans_eq (by ring)
    have ht2 : ‖Complex.exp (((d - M : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I * z)‖ ≤
        Real.exp (M * Real.pi * r) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      have h1 : (((d - M : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I * z).re ≤ |d - M| * Real.pi * r :=
        (Complex.re_le_norm _).trans_eq (by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, hzr])
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) Real.pi_pos.le) hr0)
    exact ((norm_sub_le _ _).trans (add_le_add ht1
      (ht2.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith : 1 ≤ 1 * r))))).trans_eq
        (by ring)

/-! ### Non-Homogeneous Entire-Coefficient Configurations -/

/-- Shift vector `![0, 1]` for the two-point second-order differential-difference equations. -/
def example41Shifts : Fin 2 → ℂ := ![0, 1]

/-- Function-level unfolding of `example41Shifts`. -/
theorem example41Shifts_def : example41Shifts = ![0, 1] := by rfl

/-- Pointwise evaluation of `example41Shifts`. -/
@[simp, grind =]
theorem example41Shifts_apply (i : Fin 2) : example41Shifts i = (![0, 1] : Fin 2 → ℂ) i := by rfl

/-- Injectivity of `example41Shifts`. -/
theorem injective_example41Shifts : Function.Injective example41Shifts := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Common entire solution `f(z) = exp(π^2 z^2)` for the four non-homogeneous configurations. -/
noncomputable def example41Sol (z : ℂ) : ℂ := Complex.exp ((Real.pi : ℂ) ^ 2 * z ^ 2)

/-- Function-level unfolding of `example41Sol`. -/
theorem example41Sol_def :
    example41Sol = fun z ↦ Complex.exp ((Real.pi : ℂ) ^ 2 * z ^ 2) := by rfl

/-- Pointwise evaluation of `example41Sol`. -/
@[simp, grind =]
theorem example41Sol_apply (z : ℂ) :
    example41Sol z = Complex.exp ((Real.pi : ℂ) ^ 2 * z ^ 2) := by rfl

/-- Entirety of `example41Sol`. -/
theorem differentiable_example41Sol : Differentiable ℂ example41Sol := by
  rw [example41Sol_def]; fun_prop

/-- Exact Nevanlinna order `nevanlinnaOrder example41Sol = 2`. -/
theorem nevanlinnaOrder_example41Sol : nevanlinnaOrder example41Sol = 2 := by
  rw [example41Sol_def]
  simp [nevanlinnaOrder_cexp_mul_pow (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]

/-- Right-hand side `F(z) = exp(2π^2 z)` for the first and second non-homogeneous
configurations. -/
noncomputable def example41RHS12 (z : ℂ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) ^ 2 * z)

/-- Function-level unfolding of `example41RHS12`. -/
theorem example41RHS12_def :
    example41RHS12 = fun z ↦ Complex.exp (2 * (Real.pi : ℂ) ^ 2 * z) := by rfl

/-- Pointwise evaluation of `example41RHS12`. -/
@[simp, grind =]
theorem example41RHS12_apply (z : ℂ) :
    example41RHS12 z = Complex.exp (2 * (Real.pi : ℂ) ^ 2 * z) := by rfl

/-- Right-hand side `F(z) = exp((1/5) π^2 z^2 + 2π^2 z)` for the third and fourth non-homogeneous
configurations. -/
noncomputable def example41RHS34 (z : ℂ) : ℂ :=
  Complex.exp ((1 / 5 : ℂ) * (Real.pi : ℂ) ^ 2 * z ^ 2 + 2 * (Real.pi : ℂ) ^ 2 * z)

/-- Function-level unfolding of `example41RHS34`. -/
theorem example41RHS34_def : example41RHS34 = fun z ↦
    Complex.exp ((1 / 5 : ℂ) * (Real.pi : ℂ) ^ 2 * z ^ 2 + 2 * (Real.pi : ℂ) ^ 2 * z) := by rfl

/-- Pointwise evaluation of `example41RHS34`. -/
@[simp, grind =]
theorem example41RHS34_apply (z : ℂ) : example41RHS34 z =
    Complex.exp ((1 / 5 : ℂ) * (Real.pi : ℂ) ^ 2 * z ^ 2 + 2 * (Real.pi : ℂ) ^ 2 * z) := by rfl

private lemma deriv_example41Sol (z : ℂ) :
    deriv example41Sol z = 2 * (Real.pi : ℂ) ^ 2 * z * example41Sol z := by
  have hd := ((HasDerivAt.fun_pow (hasDerivAt_id' z) 2).const_mul ((Real.pi : ℂ) ^ 2)).cexp
  rw [example41Sol_def, hd.deriv]; dsimp only; ring

private lemma iteratedDeriv_two_example41Sol (z : ℂ) :
    iteratedDeriv 2 example41Sol z =
      (2 * (Real.pi : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 4 * z ^ 2) * example41Sol z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext deriv_example41Sol]
  have hd1 := (hasDerivAt_id' z).const_mul (2 * (Real.pi : ℂ) ^ 2)
  have hd2 : HasDerivAt example41Sol (2 * (Real.pi : ℂ) ^ 2 * z * example41Sol z) z := by
    rw [← deriv_example41Sol z]; exact (differentiable_example41Sol z).hasDerivAt
  exact (hd1.mul hd2).deriv.trans (by ring)

private lemma linDiffDiffEval_example41 {A : Fin 2 → Fin 3 → ℂ → ℂ} (hA12 : A 1 2 = 0) (z : ℂ) :
    linDiffDiffEval 1 2 A example41Shifts example41Sol z =
      (A 0 0 z + A 0 1 z * (2 * (Real.pi : ℂ) ^ 2 * z) +
          A 0 2 z * (2 * (Real.pi : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 4 * z ^ 2) +
          (A 1 0 z + A 1 1 z * (2 * (Real.pi : ℂ) ^ 2 * (z + 1))) *
            Complex.exp (2 * (Real.pi : ℂ) ^ 2 * z + (Real.pi : ℂ) ^ 2)) * example41Sol z := by
  have hsh : ∀ w : ℂ, example41Sol (w + 1) =
      Complex.exp (2 * (Real.pi : ℂ) ^ 2 * w + (Real.pi : ℂ) ^ 2) * example41Sol w := fun w ↦ by
    simp only [example41Sol_apply, ← Complex.exp_add]; congr 1; ring
  rw [linDiffDiffEval_apply, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [example41Shifts_apply, Matrix.cons_val, add_zero, Fin.val_zero, Fin.val_one,
    Fin.val_two, iteratedDeriv_zero, iteratedDeriv_one, deriv_example41Sol,
    iteratedDeriv_two_example41Sol, hsh, hA12, Pi.zero_apply, zero_mul]
  ring

private lemma example41RHS12_props :
    Differentiable ℂ example41RHS12 ∧ example41RHS12 ≠ 0 ∧
      nevanlinnaOrder example41RHS12 = 1 := by
  have ha : (2 * (Real.pi : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  exact ⟨by rw [example41RHS12_def]; fun_prop, fun h0 ↦ Complex.exp_ne_zero _ (congr_fun h0 0),
    by rw [show example41RHS12 = fun z ↦ Complex.exp ((2 * (Real.pi : ℂ) ^ 2) * z + 0) by
      ext z; simp]; exact (cexp_linear_growth ha 0).1⟩

private lemma example41RHS34_props :
    Differentiable ℂ example41RHS34 ∧ example41RHS34 ≠ 0 ∧ nevanlinnaOrder example41RHS34 = 2 ∧
      maxModType example41RHS34 = ENNReal.ofReal (Real.pi ^ 2 / 5) := by
  have ha : ((Real.pi ^ 2 / 5 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have heq : example41RHS34 = fun z ↦
      Complex.exp (((Real.pi ^ 2 / 5 : ℝ) : ℂ) * z ^ 2 + (2 * (Real.pi : ℂ) ^ 2) * z + 0) := by
    ext z; simp; ring_nf
  have hg := cexp_quad_growth ha (2 * (Real.pi : ℂ) ^ 2) 0
  refine ⟨by rw [example41RHS34_def]; fun_prop, fun h0 ↦ Complex.exp_ne_zero _ (congr_fun h0 0),
    by rw [heq]; exact hg.1, ?_⟩
  rw [heq, hg.2.2.1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Coefficient matrix for the first non-homogeneous entire-coefficient configuration. -/
noncomputable def example41Case1Coeff : Fin 2 → Fin 3 → ℂ → ℂ :=
  ![![fun z ↦ (Real.pi : ℂ) ^ 2 + 2 * (Real.pi : ℂ) ^ 4 * z ^ 2,
      fun z ↦ 2 * (Real.pi : ℂ) ^ 2 * (z + 1) *
        Complex.exp (2 * (Real.pi : ℂ) ^ 2 * z + (Real.pi : ℂ) ^ 2), fun _ ↦ -(1 / 2 : ℂ)],
    ![fun z ↦ Complex.exp (-(Real.pi : ℂ) ^ 2 * z ^ 2 - (Real.pi : ℂ) ^ 2),
      fun z ↦ -2 * (Real.pi : ℂ) ^ 2 * z, (0 : ℂ → ℂ)]]

/-- Function-level unfolding of `example41Case1Coeff`. -/
theorem example41Case1Coeff_def : example41Case1Coeff =
    ![![fun z ↦ (Real.pi : ℂ) ^ 2 + 2 * (Real.pi : ℂ) ^ 4 * z ^ 2,
        fun z ↦ 2 * (Real.pi : ℂ) ^ 2 * (z + 1) *
          Complex.exp (2 * (Real.pi : ℂ) ^ 2 * z + (Real.pi : ℂ) ^ 2), fun _ ↦ -(1 / 2 : ℂ)],
      ![fun z ↦ Complex.exp (-(Real.pi : ℂ) ^ 2 * z ^ 2 - (Real.pi : ℂ) ^ 2),
        fun z ↦ -2 * (Real.pi : ℂ) ^ 2 * z, (0 : ℂ → ℂ)]] := by rfl

/-- Pointwise evaluation of `example41Case1Coeff`. -/
@[simp, grind =]
theorem example41Case1Coeff_apply (i : Fin 2) (j : Fin 3) (z : ℂ) : example41Case1Coeff i j z =
    (![![fun z ↦ (Real.pi : ℂ) ^ 2 + 2 * (Real.pi : ℂ) ^ 4 * z ^ 2,
         fun z ↦ 2 * (Real.pi : ℂ) ^ 2 * (z + 1) *
           Complex.exp (2 * (Real.pi : ℂ) ^ 2 * z + (Real.pi : ℂ) ^ 2), fun _ ↦ -(1 / 2 : ℂ)],
       ![fun z ↦ Complex.exp (-(Real.pi : ℂ) ^ 2 * z ^ 2 - (Real.pi : ℂ) ^ 2),
         fun z ↦ -2 * (Real.pi : ℂ) ^ 2 * z, (0 : ℂ → ℂ)]] :
      Fin 2 → Fin 3 → ℂ → ℂ) i j z := by rfl

/-- First non-homogeneous entire-coefficient configuration (`(l, 0) = (1, 0)`, `(k, p) = (1, 1)`),
where `lowerOrder (A 1 0) = 2` strictly exceeds all other orders and `example41Sol` achieves the
sharp order lower bound `2`. -/
theorem example_4_1_case_1 :
    IsMeroDiffDiffSolution 1 2 example41Case1Coeff example41Shifts example41RHS12 example41Sol ∧
      lowerOrder (example41Case1Coeff 1 0) = 2 ∧ lowerOrder (example41Case1Coeff 1 1) = 0 ∧
      nevanlinnaOrder example41RHS12 = 1 ∧ nevanlinnaOrder (example41Case1Coeff 0 1) = 1 ∧
      nevanlinnaOrder (example41Case1Coeff 0 0) = 0 ∧
      nevanlinnaOrder (example41Case1Coeff 0 2) = 0 ∧
      nevanlinnaOrder (example41Case1Coeff 1 2) = 0 ∧ nevanlinnaOrder example41Sol = 2 ∧
      (∀ f : ℂ → ℂ,
        IsMeroDiffDiffSolution 1 2 example41Case1Coeff example41Shifts example41RHS12 f →
          lowerOrder (example41Case1Coeff 1 0) ≤ nevanlinnaOrder f) ∧
      lowerOrder (example41Case1Coeff 1 0) ≤ nevanlinnaOrder example41Sol := by
  have hsol : IsMeroDiffDiffSolution 1 2 example41Case1Coeff example41Shifts example41RHS12
      example41Sol := by
    refine IsMeroDiffDiffSolution.of_differentiable_forall differentiable_example41Sol fun z ↦ ?_
    rw [linDiffDiffEval_example41 (by ext w; simp) z]
    simp only [example41Case1Coeff_apply, example41RHS12_apply, example41Sol_apply,
      Matrix.cons_val]
    have hexp : Complex.exp (-(Real.pi : ℂ) ^ 2 * z ^ 2 - (Real.pi : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) ^ 2 * z + (Real.pi : ℂ) ^ 2) *
          Complex.exp ((Real.pi : ℂ) ^ 2 * z ^ 2) = Complex.exp (2 * (Real.pi : ℂ) ^ 2 * z) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    linear_combination hexp
  have hA10 : lowerOrder (example41Case1Coeff 1 0) = 2 := by
    rw [show example41Case1Coeff 1 0 =
        fun z ↦ Complex.exp ((-(Real.pi : ℂ) ^ 2) * z ^ 2 + 0 * z + (-(Real.pi : ℂ) ^ 2)) by
      ext z; simp; ring_nf]
    exact (cexp_quad_growth (neg_ne_zero.mpr (pow_ne_zero 2
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) 0 (-(Real.pi : ℂ) ^ 2)).2.1
  have hA11 : lowerOrder (example41Case1Coeff 1 1) = 0 := by
    rw [show example41Case1Coeff 1 1 = fun z ↦ 0 + (-2 * (Real.pi : ℂ) ^ 2) * z + 0 * z ^ 2 by
      ext z; simp]; exact lowerOrder_quad _ _ _
  obtain ⟨hF_diff, hF_ne, hF_ord⟩ := example41RHS12_props
  have hA01 : nevanlinnaOrder (example41Case1Coeff 0 1) = 1 := example41_A01_growth.1
  have hA00 : nevanlinnaOrder (example41Case1Coeff 0 0) = 0 := by
    rw [show example41Case1Coeff 0 0 =
      fun z ↦ (Real.pi : ℂ) ^ 2 + 0 * z + (2 * (Real.pi : ℂ) ^ 4) * z ^ 2 by ext z; simp]
    exact nevanlinnaOrder_quad _ _ _
  have hA02 : nevanlinnaOrder (example41Case1Coeff 0 2) = 0 := by
    rw [show example41Case1Coeff 0 2 = fun _ ↦ -(1 / 2 : ℂ) by ext z; simp]
    exact nevanlinnaOrder_const _
  have hA12 : nevanlinnaOrder (example41Case1Coeff 1 2) = 0 := by
    rw [show example41Case1Coeff 1 2 = fun _ ↦ (0 : ℂ) by ext z; simp]
    exact nevanlinnaOrder_const 0
  have hA_diff : ∀ i j, Differentiable ℂ (example41Case1Coeff i j) := fun i j ↦ by
    rw [example41Case1Coeff_def]
    exact diff_mat23 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) i j
  have hall : ∀ f : ℂ → ℂ,
      IsMeroDiffDiffSolution 1 2 example41Case1Coeff example41Shifts example41RHS12 f →
        lowerOrder (example41Case1Coeff 1 0) ≤ nevanlinnaOrder f := fun _ hf ↦
    theorem_1_1_nonhomogeneous (k := 1) (l := 1) (p := 1) injective_example41Shifts hA_diff
      hF_diff (by simp [hA10]) (by simp [hA10]) (by simp [hA11, hA10]) (by simp [hF_ord, hA10])
      (fun i j h1 h2 ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun h ↦ by simp [hA10, hA11] at h) (fun h ↦ by simp [hF_ord, hA10] at h)
      (fun i j h1 h2 h3 ↦ by fin_cases i <;> fin_cases j <;> simp_all) hF_ne hf
  exact ⟨hsol, hA10, hA11, hF_ord, hA01, hA00, hA02, hA12, nevanlinnaOrder_example41Sol,
    hall, hall example41Sol hsol⟩

/-- Coefficient matrix for the second non-homogeneous entire-coefficient configuration. -/
noncomputable def example41Case2Coeff : Fin 2 → Fin 3 → ℂ → ℂ :=
  ![![fun _ ↦ 2 * (Real.pi : ℂ) ^ 2, fun z ↦ 2 * (Real.pi : ℂ) ^ 2 * z, fun _ ↦ -1],
    ![fun z ↦ 2 * (Real.pi : ℂ) ^ 2 * (z + 1) * Complex.exp (z ^ 2) +
        Complex.exp (-(Real.pi : ℂ) ^ 2 * z ^ 2 - (Real.pi : ℂ) ^ 2),
      fun z ↦ -Complex.exp (z ^ 2), (0 : ℂ → ℂ)]]

/-- Function-level unfolding of `example41Case2Coeff`. -/
theorem example41Case2Coeff_def : example41Case2Coeff =
    ![![fun _ ↦ 2 * (Real.pi : ℂ) ^ 2, fun z ↦ 2 * (Real.pi : ℂ) ^ 2 * z, fun _ ↦ -1],
      ![fun z ↦ 2 * (Real.pi : ℂ) ^ 2 * (z + 1) * Complex.exp (z ^ 2) +
          Complex.exp (-(Real.pi : ℂ) ^ 2 * z ^ 2 - (Real.pi : ℂ) ^ 2),
        fun z ↦ -Complex.exp (z ^ 2), (0 : ℂ → ℂ)]] := by rfl

/-- Pointwise evaluation of `example41Case2Coeff`. -/
@[simp, grind =]
theorem example41Case2Coeff_apply (i : Fin 2) (j : Fin 3) (z : ℂ) : example41Case2Coeff i j z =
    (![![fun _ ↦ 2 * (Real.pi : ℂ) ^ 2, fun z ↦ 2 * (Real.pi : ℂ) ^ 2 * z, fun _ ↦ -1],
       ![fun z ↦ 2 * (Real.pi : ℂ) ^ 2 * (z + 1) * Complex.exp (z ^ 2) +
           Complex.exp (-(Real.pi : ℂ) ^ 2 * z ^ 2 - (Real.pi : ℂ) ^ 2),
         fun z ↦ -Complex.exp (z ^ 2), (0 : ℂ → ℂ)]] :
      Fin 2 → Fin 3 → ℂ → ℂ) i j z := by rfl

/-- Second non-homogeneous entire-coefficient configuration (`(l, 0) = (1, 0)`,
`(k, p) = (1, 1)`), where `lowerOrder (A 1 0) = lowerOrder (A 1 1) = 2` and
`maxModLowerType (A 1 1) = 1 < π^2 = maxModLowerType (A 1 0)`. -/
theorem example_4_1_case_2 :
    IsMeroDiffDiffSolution 1 2 example41Case2Coeff example41Shifts example41RHS12 example41Sol ∧
      lowerOrder (example41Case2Coeff 1 0) = 2 ∧ lowerOrder (example41Case2Coeff 1 1) = 2 ∧
      nevanlinnaOrder example41RHS12 = 1 ∧ nevanlinnaOrder (example41Case2Coeff 0 0) = 0 ∧
      nevanlinnaOrder (example41Case2Coeff 0 1) = 0 ∧
      nevanlinnaOrder (example41Case2Coeff 0 2) = 0 ∧
      nevanlinnaOrder (example41Case2Coeff 1 2) = 0 ∧
      maxModLowerType (example41Case2Coeff 1 0) = ENNReal.ofReal (Real.pi ^ 2) ∧
      maxModLowerType (example41Case2Coeff 1 1) = 1 ∧
      maxModLowerType (example41Case2Coeff 1 1) < maxModLowerType (example41Case2Coeff 1 0) ∧
      nevanlinnaOrder example41Sol = 2 ∧
      (∀ f : ℂ → ℂ,
        IsMeroDiffDiffSolution 1 2 example41Case2Coeff example41Shifts example41RHS12 f →
          lowerOrder (example41Case2Coeff 1 0) ≤ nevanlinnaOrder f) ∧
      lowerOrder (example41Case2Coeff 1 0) ≤ nevanlinnaOrder example41Sol := by
  have hsol : IsMeroDiffDiffSolution 1 2 example41Case2Coeff example41Shifts example41RHS12
      example41Sol := by
    refine IsMeroDiffDiffSolution.of_differentiable_forall differentiable_example41Sol fun z ↦ ?_
    rw [linDiffDiffEval_example41 (by ext w; simp) z]
    simp only [example41Case2Coeff_apply, example41RHS12_apply, example41Sol_apply,
      Matrix.cons_val]
    have hexp : Complex.exp (-(Real.pi : ℂ) ^ 2 * z ^ 2 - (Real.pi : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) ^ 2 * z + (Real.pi : ℂ) ^ 2) *
          Complex.exp ((Real.pi : ℂ) ^ 2 * z ^ 2) = Complex.exp (2 * (Real.pi : ℂ) ^ 2 * z) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    linear_combination hexp
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hA10_g := example41_sum_growth (a := Real.pi ^ 2) (by nlinarith)
  have hA10_eq : example41Case2Coeff 1 0 = fun z ↦
      2 * (Real.pi : ℂ) ^ 2 * (z + 1) * Complex.exp (z ^ 2) +
        Complex.exp (-(((Real.pi ^ 2 : ℝ) : ℂ) * z ^ 2) - (Real.pi : ℂ) ^ 2) := by ext z; simp
  have hA10 : lowerOrder (example41Case2Coeff 1 0) = 2 := by rw [hA10_eq]; exact hA10_g.1
  have hA10_t : maxModLowerType (example41Case2Coeff 1 0) = ENNReal.ofReal (Real.pi ^ 2) := by
    rw [hA10_eq]; exact hA10_g.2
  have hA11_eq : example41Case2Coeff 1 1 = fun z ↦ -Complex.exp (z ^ 2) := by ext z; simp
  have hA11 : lowerOrder (example41Case2Coeff 1 1) = 2 := by
    rw [hA11_eq]; exact neg_cexp_sq_growth.1
  have hA11_t : maxModLowerType (example41Case2Coeff 1 1) = 1 := by
    rw [hA11_eq]; exact neg_cexp_sq_growth.2
  have ht_lt : maxModLowerType (example41Case2Coeff 1 1) <
      maxModLowerType (example41Case2Coeff 1 0) := by
    rw [hA11_t, hA10_t, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith)
  obtain ⟨hF_diff, hF_ne, hF_ord⟩ := example41RHS12_props
  have hA00 : nevanlinnaOrder (example41Case2Coeff 0 0) = 0 := nevanlinnaOrder_const _
  have hA01 : nevanlinnaOrder (example41Case2Coeff 0 1) = 0 := by
    rw [show example41Case2Coeff 0 1 = fun z ↦ 0 + (2 * (Real.pi : ℂ) ^ 2) * z + 0 * z ^ 2 by
      ext z; simp]; exact nevanlinnaOrder_quad _ _ _
  have hA02 : nevanlinnaOrder (example41Case2Coeff 0 2) = 0 := by
    rw [show example41Case2Coeff 0 2 = fun _ ↦ (-1 : ℂ) by ext z; simp]
    exact nevanlinnaOrder_const _
  have hA12 : nevanlinnaOrder (example41Case2Coeff 1 2) = 0 := by
    rw [show example41Case2Coeff 1 2 = fun _ ↦ (0 : ℂ) by ext z; simp]
    exact nevanlinnaOrder_const 0
  have hA_diff : ∀ i j, Differentiable ℂ (example41Case2Coeff i j) := fun i j ↦ by
    rw [example41Case2Coeff_def]
    exact diff_mat23 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) i j
  have hall : ∀ f : ℂ → ℂ,
      IsMeroDiffDiffSolution 1 2 example41Case2Coeff example41Shifts example41RHS12 f →
        lowerOrder (example41Case2Coeff 1 0) ≤ nevanlinnaOrder f := fun _ hf ↦
    theorem_1_1_nonhomogeneous (k := 1) (l := 1) (p := 1) injective_example41Shifts hA_diff
      hF_diff (by simp [hA10]) (by simp [hA10]) (by simp [hA11, hA10]) (by simp [hF_ord, hA10])
      (fun i j h1 h2 ↦ by fin_cases i <;> fin_cases j <;> simp_all) (fun _ ↦ ht_lt)
      (fun h ↦ by simp [hF_ord, hA10] at h)
      (fun i j h1 h2 h3 ↦ by fin_cases i <;> fin_cases j <;> simp_all) hF_ne hf
  exact ⟨hsol, hA10, hA11, hF_ord, hA00, hA01, hA02, hA12, hA10_t, hA11_t, ht_lt,
    nevanlinnaOrder_example41Sol, hall, hall example41Sol hsol⟩

/-- Coefficient matrix for the third non-homogeneous entire-coefficient configuration. -/
noncomputable def example41Case3Coeff : Fin 2 → Fin 3 → ℂ → ℂ :=
  ![![fun z ↦ (Real.pi : ℂ) ^ 2 + 2 * (Real.pi : ℂ) ^ 4 * z ^ 2,
      fun z ↦ 2 * (Real.pi : ℂ) ^ 2 * (z + 1) *
        Complex.exp (2 * (Real.pi : ℂ) ^ 2 * z + (Real.pi : ℂ) ^ 2), fun _ ↦ -(1 / 2 : ℂ)],
    ![fun z ↦ Complex.exp (-(4 / 5 : ℂ) * (Real.pi : ℂ) ^ 2 * z ^ 2 - (Real.pi : ℂ) ^ 2),
      fun z ↦ -2 * (Real.pi : ℂ) ^ 2 * z, (0 : ℂ → ℂ)]]

/-- Function-level unfolding of `example41Case3Coeff`. -/
theorem example41Case3Coeff_def : example41Case3Coeff =
    ![![fun z ↦ (Real.pi : ℂ) ^ 2 + 2 * (Real.pi : ℂ) ^ 4 * z ^ 2,
        fun z ↦ 2 * (Real.pi : ℂ) ^ 2 * (z + 1) *
          Complex.exp (2 * (Real.pi : ℂ) ^ 2 * z + (Real.pi : ℂ) ^ 2), fun _ ↦ -(1 / 2 : ℂ)],
      ![fun z ↦ Complex.exp (-(4 / 5 : ℂ) * (Real.pi : ℂ) ^ 2 * z ^ 2 - (Real.pi : ℂ) ^ 2),
        fun z ↦ -2 * (Real.pi : ℂ) ^ 2 * z, (0 : ℂ → ℂ)]] := by rfl

/-- Pointwise evaluation of `example41Case3Coeff`. -/
@[simp, grind =]
theorem example41Case3Coeff_apply (i : Fin 2) (j : Fin 3) (z : ℂ) : example41Case3Coeff i j z =
    (![![fun z ↦ (Real.pi : ℂ) ^ 2 + 2 * (Real.pi : ℂ) ^ 4 * z ^ 2,
         fun z ↦ 2 * (Real.pi : ℂ) ^ 2 * (z + 1) *
           Complex.exp (2 * (Real.pi : ℂ) ^ 2 * z + (Real.pi : ℂ) ^ 2), fun _ ↦ -(1 / 2 : ℂ)],
       ![fun z ↦ Complex.exp (-(4 / 5 : ℂ) * (Real.pi : ℂ) ^ 2 * z ^ 2 - (Real.pi : ℂ) ^ 2),
         fun z ↦ -2 * (Real.pi : ℂ) ^ 2 * z, (0 : ℂ → ℂ)]] :
      Fin 2 → Fin 3 → ℂ → ℂ) i j z := by rfl

/-- Third non-homogeneous entire-coefficient configuration (`(l, 0) = (1, 0)`,
`(k, p) = (0, 1)`), where `lowerOrder (A 1 0) = nevanlinnaOrder F = 2 > 1 = lowerOrder (A 0 1)`
and `maxModType F = π^2 / 5 < 4 π^2 / 5 = maxModLowerType (A 1 0)`. -/
theorem example_4_1_case_3 :
    IsMeroDiffDiffSolution 1 2 example41Case3Coeff example41Shifts example41RHS34 example41Sol ∧
      lowerOrder (example41Case3Coeff 1 0) = 2 ∧ lowerOrder (example41Case3Coeff 0 1) = 1 ∧
      nevanlinnaOrder example41RHS34 = 2 ∧ nevanlinnaOrder (example41Case3Coeff 0 0) = 0 ∧
      nevanlinnaOrder (example41Case3Coeff 1 1) = 0 ∧
      nevanlinnaOrder (example41Case3Coeff 0 2) = 0 ∧
      nevanlinnaOrder (example41Case3Coeff 1 2) = 0 ∧
      maxModLowerType (example41Case3Coeff 1 0) = ENNReal.ofReal (4 * Real.pi ^ 2 / 5) ∧
      maxModType example41RHS34 = ENNReal.ofReal (Real.pi ^ 2 / 5) ∧
      maxModType example41RHS34 < maxModLowerType (example41Case3Coeff 1 0) ∧
      nevanlinnaOrder example41Sol = 2 ∧
      (∀ f : ℂ → ℂ,
        IsMeroDiffDiffSolution 1 2 example41Case3Coeff example41Shifts example41RHS34 f →
          lowerOrder (example41Case3Coeff 1 0) ≤ nevanlinnaOrder f) ∧
      lowerOrder (example41Case3Coeff 1 0) ≤ nevanlinnaOrder example41Sol := by
  have hsol : IsMeroDiffDiffSolution 1 2 example41Case3Coeff example41Shifts example41RHS34
      example41Sol := by
    refine IsMeroDiffDiffSolution.of_differentiable_forall differentiable_example41Sol fun z ↦ ?_
    rw [linDiffDiffEval_example41 (by ext w; simp) z]
    simp only [example41Case3Coeff_apply, example41RHS34_apply, example41Sol_apply,
      Matrix.cons_val]
    have hexp : Complex.exp (-(4 / 5 : ℂ) * (Real.pi : ℂ) ^ 2 * z ^ 2 - (Real.pi : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) ^ 2 * z + (Real.pi : ℂ) ^ 2) *
          Complex.exp ((Real.pi : ℂ) ^ 2 * z ^ 2) =
            Complex.exp ((1 / 5 : ℂ) * (Real.pi : ℂ) ^ 2 * z ^ 2 +
              2 * (Real.pi : ℂ) ^ 2 * z) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    linear_combination hexp
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have ha10_ne : ((-(4 * Real.pi ^ 2 / 5) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (by positivity))
  have hA10_eq : example41Case3Coeff 1 0 = fun z ↦
      Complex.exp (((-(4 * Real.pi ^ 2 / 5) : ℝ) : ℂ) * z ^ 2 + 0 * z +
        (-(Real.pi : ℂ) ^ 2)) := by ext z; simp; ring_nf
  have hA10_g := cexp_quad_growth ha10_ne 0 (-(Real.pi : ℂ) ^ 2)
  have hA10 : lowerOrder (example41Case3Coeff 1 0) = 2 := by rw [hA10_eq]; exact hA10_g.2.1
  have hA10_t : maxModLowerType (example41Case3Coeff 1 0) =
      ENNReal.ofReal (4 * Real.pi ^ 2 / 5) := by
    rw [hA10_eq, hA10_g.2.2.2, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity)]
  have hA01 : lowerOrder (example41Case3Coeff 0 1) = 1 := example41_A01_growth.2
  obtain ⟨hF_diff, hF_ne, hF_ord, hF_t⟩ := example41RHS34_props
  have ht_lt : maxModType example41RHS34 < maxModLowerType (example41Case3Coeff 1 0) := by
    rw [hF_t, hA10_t]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [pow_pos hpi_pos 2])
  have hA00 : nevanlinnaOrder (example41Case3Coeff 0 0) = 0 := by
    rw [show example41Case3Coeff 0 0 =
      fun z ↦ (Real.pi : ℂ) ^ 2 + 0 * z + (2 * (Real.pi : ℂ) ^ 4) * z ^ 2 by ext z; simp]
    exact nevanlinnaOrder_quad _ _ _
  have hA11 : nevanlinnaOrder (example41Case3Coeff 1 1) = 0 := by
    rw [show example41Case3Coeff 1 1 = fun z ↦ 0 + (-2 * (Real.pi : ℂ) ^ 2) * z + 0 * z ^ 2 by
      ext z; simp]; exact nevanlinnaOrder_quad _ _ _
  have hA02 : nevanlinnaOrder (example41Case3Coeff 0 2) = 0 := by
    rw [show example41Case3Coeff 0 2 = fun _ ↦ -(1 / 2 : ℂ) by ext z; simp]
    exact nevanlinnaOrder_const _
  have hA12 : nevanlinnaOrder (example41Case3Coeff 1 2) = 0 := by
    rw [show example41Case3Coeff 1 2 = fun _ ↦ (0 : ℂ) by ext z; simp]
    exact nevanlinnaOrder_const 0
  have hA_diff : ∀ i j, Differentiable ℂ (example41Case3Coeff i j) := fun i j ↦ by
    rw [example41Case3Coeff_def]
    exact diff_mat23 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) i j
  have hall : ∀ f : ℂ → ℂ,
      IsMeroDiffDiffSolution 1 2 example41Case3Coeff example41Shifts example41RHS34 f →
        lowerOrder (example41Case3Coeff 1 0) ≤ nevanlinnaOrder f := fun _ hf ↦
    theorem_1_1_nonhomogeneous (k := 0) (l := 1) (p := 1) injective_example41Shifts hA_diff
      hF_diff (by simp [hA10]) (by simp [hA10]) (by simp [hA01, hA10]) (by simp [hF_ord, hA10])
      (fun i j h1 h2 ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun h ↦ by simp [hA10, hA01] at h) (fun _ ↦ ht_lt)
      (fun i j h1 h2 h3 ↦ by fin_cases i <;> fin_cases j <;> simp_all) hF_ne hf
  exact ⟨hsol, hA10, hA01, hF_ord, hA00, hA11, hA02, hA12, hA10_t, hF_t, ht_lt,
    nevanlinnaOrder_example41Sol, hall, hall example41Sol hsol⟩

/-- Coefficient matrix for the fourth non-homogeneous entire-coefficient configuration. -/
noncomputable def example41Case4Coeff : Fin 2 → Fin 3 → ℂ → ℂ :=
  ![![fun _ ↦ 2 * (Real.pi : ℂ) ^ 2, fun z ↦ 2 * (Real.pi : ℂ) ^ 2 * z, fun _ ↦ -1],
    ![fun z ↦ 2 * (Real.pi : ℂ) ^ 2 * (z + 1) * Complex.exp (z ^ 2) +
        Complex.exp (-(4 / 5 : ℂ) * (Real.pi : ℂ) ^ 2 * z ^ 2 - (Real.pi : ℂ) ^ 2),
      fun z ↦ -Complex.exp (z ^ 2), (0 : ℂ → ℂ)]]

/-- Function-level unfolding of `example41Case4Coeff`. -/
theorem example41Case4Coeff_def : example41Case4Coeff =
    ![![fun _ ↦ 2 * (Real.pi : ℂ) ^ 2, fun z ↦ 2 * (Real.pi : ℂ) ^ 2 * z, fun _ ↦ -1],
      ![fun z ↦ 2 * (Real.pi : ℂ) ^ 2 * (z + 1) * Complex.exp (z ^ 2) +
          Complex.exp (-(4 / 5 : ℂ) * (Real.pi : ℂ) ^ 2 * z ^ 2 - (Real.pi : ℂ) ^ 2),
        fun z ↦ -Complex.exp (z ^ 2), (0 : ℂ → ℂ)]] := by rfl

/-- Pointwise evaluation of `example41Case4Coeff`. -/
@[simp, grind =]
theorem example41Case4Coeff_apply (i : Fin 2) (j : Fin 3) (z : ℂ) : example41Case4Coeff i j z =
    (![![fun _ ↦ 2 * (Real.pi : ℂ) ^ 2, fun z ↦ 2 * (Real.pi : ℂ) ^ 2 * z, fun _ ↦ -1],
       ![fun z ↦ 2 * (Real.pi : ℂ) ^ 2 * (z + 1) * Complex.exp (z ^ 2) +
           Complex.exp (-(4 / 5 : ℂ) * (Real.pi : ℂ) ^ 2 * z ^ 2 - (Real.pi : ℂ) ^ 2),
         fun z ↦ -Complex.exp (z ^ 2), (0 : ℂ → ℂ)]] :
      Fin 2 → Fin 3 → ℂ → ℂ) i j z := by rfl

/-- Fourth non-homogeneous entire-coefficient configuration (`(l, 0) = (1, 0)`,
`(k, p) = (1, 1)`), where `lowerOrder (A 1 0) = lowerOrder (A 1 1) = nevanlinnaOrder F = 2` and
`max (maxModType F) (maxModLowerType (A 1 1)) = π^2 / 5 < 4 π^2 / 5 = maxModLowerType (A 1 0)`. -/
theorem example_4_1_case_4 :
    IsMeroDiffDiffSolution 1 2 example41Case4Coeff example41Shifts example41RHS34 example41Sol ∧
      lowerOrder (example41Case4Coeff 1 0) = 2 ∧ lowerOrder (example41Case4Coeff 1 1) = 2 ∧
      nevanlinnaOrder example41RHS34 = 2 ∧ nevanlinnaOrder (example41Case4Coeff 0 0) = 0 ∧
      nevanlinnaOrder (example41Case4Coeff 0 1) = 0 ∧
      nevanlinnaOrder (example41Case4Coeff 0 2) = 0 ∧
      nevanlinnaOrder (example41Case4Coeff 1 2) = 0 ∧
      maxModLowerType (example41Case4Coeff 1 0) = ENNReal.ofReal (4 * Real.pi ^ 2 / 5) ∧
      maxModLowerType (example41Case4Coeff 1 1) = 1 ∧
      maxModType example41RHS34 = ENNReal.ofReal (Real.pi ^ 2 / 5) ∧
      max (maxModType example41RHS34) (maxModLowerType (example41Case4Coeff 1 1)) =
        ENNReal.ofReal (Real.pi ^ 2 / 5) ∧
      max (maxModType example41RHS34) (maxModLowerType (example41Case4Coeff 1 1)) <
        maxModLowerType (example41Case4Coeff 1 0) ∧
      nevanlinnaOrder example41Sol = 2 ∧
      (∀ f : ℂ → ℂ,
        IsMeroDiffDiffSolution 1 2 example41Case4Coeff example41Shifts example41RHS34 f →
          lowerOrder (example41Case4Coeff 1 0) ≤ nevanlinnaOrder f) ∧
      lowerOrder (example41Case4Coeff 1 0) ≤ nevanlinnaOrder example41Sol := by
  have hsol : IsMeroDiffDiffSolution 1 2 example41Case4Coeff example41Shifts example41RHS34
      example41Sol := by
    refine IsMeroDiffDiffSolution.of_differentiable_forall differentiable_example41Sol fun z ↦ ?_
    rw [linDiffDiffEval_example41 (by ext w; simp) z]
    simp only [example41Case4Coeff_apply, example41RHS34_apply, example41Sol_apply,
      Matrix.cons_val]
    have hexp : Complex.exp (-(4 / 5 : ℂ) * (Real.pi : ℂ) ^ 2 * z ^ 2 - (Real.pi : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) ^ 2 * z + (Real.pi : ℂ) ^ 2) *
          Complex.exp ((Real.pi : ℂ) ^ 2 * z ^ 2) =
            Complex.exp ((1 / 5 : ℂ) * (Real.pi : ℂ) ^ 2 * z ^ 2 +
              2 * (Real.pi : ℂ) ^ 2 * z) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    linear_combination hexp
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hA10_g := example41_sum_growth (a := 4 * Real.pi ^ 2 / 5) (by nlinarith)
  have hA10_eq : example41Case4Coeff 1 0 = fun z ↦
      2 * (Real.pi : ℂ) ^ 2 * (z + 1) * Complex.exp (z ^ 2) +
        Complex.exp (-(((4 * Real.pi ^ 2 / 5 : ℝ) : ℂ) * z ^ 2) - (Real.pi : ℂ) ^ 2) := by
    ext z; simp; ring_nf
  have hA10 : lowerOrder (example41Case4Coeff 1 0) = 2 := by rw [hA10_eq]; exact hA10_g.1
  have hA10_t : maxModLowerType (example41Case4Coeff 1 0) =
      ENNReal.ofReal (4 * Real.pi ^ 2 / 5) := by rw [hA10_eq]; exact hA10_g.2
  have hA11_eq : example41Case4Coeff 1 1 = fun z ↦ -Complex.exp (z ^ 2) := by ext z; simp
  have hA11 : lowerOrder (example41Case4Coeff 1 1) = 2 := by
    rw [hA11_eq]; exact neg_cexp_sq_growth.1
  have hA11_t : maxModLowerType (example41Case4Coeff 1 1) = 1 := by
    rw [hA11_eq]; exact neg_cexp_sq_growth.2
  obtain ⟨hF_diff, hF_ne, hF_ord, hF_t⟩ := example41RHS34_props
  have hmax_eq : max (maxModType example41RHS34) (maxModLowerType (example41Case4Coeff 1 1)) =
      ENNReal.ofReal (Real.pi ^ 2 / 5) := by
    rw [hF_t, hA11_t, ← ENNReal.ofReal_one]
    exact max_eq_left (ENNReal.ofReal_le_ofReal (by nlinarith))
  have hmax_lt : max (maxModType example41RHS34) (maxModLowerType (example41Case4Coeff 1 1)) <
      maxModLowerType (example41Case4Coeff 1 0) := by
    rw [hmax_eq, hA10_t]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith)
  have hA00 : nevanlinnaOrder (example41Case4Coeff 0 0) = 0 := nevanlinnaOrder_const _
  have hA01 : nevanlinnaOrder (example41Case4Coeff 0 1) = 0 := by
    rw [show example41Case4Coeff 0 1 = fun z ↦ 0 + (2 * (Real.pi : ℂ) ^ 2) * z + 0 * z ^ 2 by
      ext z; simp]; exact nevanlinnaOrder_quad _ _ _
  have hA02 : nevanlinnaOrder (example41Case4Coeff 0 2) = 0 := by
    rw [show example41Case4Coeff 0 2 = fun _ ↦ (-1 : ℂ) by ext z; simp]
    exact nevanlinnaOrder_const _
  have hA12 : nevanlinnaOrder (example41Case4Coeff 1 2) = 0 := by
    rw [show example41Case4Coeff 1 2 = fun _ ↦ (0 : ℂ) by ext z; simp]
    exact nevanlinnaOrder_const 0
  have hA_diff : ∀ i j, Differentiable ℂ (example41Case4Coeff i j) := fun i j ↦ by
    rw [example41Case4Coeff_def]
    exact diff_mat23 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) i j
  have hall : ∀ f : ℂ → ℂ,
      IsMeroDiffDiffSolution 1 2 example41Case4Coeff example41Shifts example41RHS34 f →
        lowerOrder (example41Case4Coeff 1 0) ≤ nevanlinnaOrder f := fun _ hf ↦
    theorem_1_1_nonhomogeneous (k := 1) (l := 1) (p := 1) injective_example41Shifts hA_diff
      hF_diff (by simp [hA10]) (by simp [hA10]) (by simp [hA11, hA10]) (by simp [hF_ord, hA10])
      (fun i j h1 h2 ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun _ ↦ (le_max_right _ _).trans_lt hmax_lt)
      (fun _ ↦ (le_max_left _ _).trans_lt hmax_lt)
      (fun i j h1 h2 h3 ↦ by fin_cases i <;> fin_cases j <;> simp_all) hF_ne hf
  exact ⟨hsol, hA10, hA11, hF_ord, hA00, hA01, hA02, hA12, hA10_t, hA11_t, hF_t, hmax_eq,
    hmax_lt, nevanlinnaOrder_example41Sol, hall, hall example41Sol hsol⟩

/-! ### Homogeneous Entire-Coefficient Configurations -/

/-- Shift vector `![0, -1, 3]` for the three-point first-order homogeneous equations. -/
def example42Shifts : Fin 3 → ℂ := ![0, -1, 3]

/-- Function-level unfolding of `example42Shifts`. -/
theorem example42Shifts_def : example42Shifts = ![0, -1, 3] := by rfl

/-- Pointwise evaluation of `example42Shifts`. -/
@[simp, grind =]
theorem example42Shifts_apply (i : Fin 3) :
    example42Shifts i = (![0, -1, 3] : Fin 3 → ℂ) i := by rfl

/-- Injectivity of `example42Shifts`. -/
theorem injective_example42Shifts : Function.Injective example42Shifts := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij

/-- Common entire solution `g(z) = exp(2π i z^2)` for the three homogeneous configurations. -/
noncomputable def example42Sol (z : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z ^ 2)

/-- Function-level unfolding of `example42Sol`. -/
theorem example42Sol_def :
    example42Sol = fun z ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z ^ 2) := by rfl

/-- Pointwise evaluation of `example42Sol`. -/
@[simp, grind =]
theorem example42Sol_apply (z : ℂ) :
    example42Sol z = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z ^ 2) := by rfl

/-- Entirety of `example42Sol`. -/
theorem differentiable_example42Sol : Differentiable ℂ example42Sol := by
  rw [example42Sol_def]; fun_prop

/-- Non-vanishing of `example42Sol` modulo `Filter.codiscrete ℂ`. -/
theorem not_codiscrete_zero_example42Sol : ¬ (example42Sol =ᶠ[codiscrete ℂ] 0) :=
  not_codiscrete_zero_of_ne_zero differentiable_example42Sol (z₀ := 0) (by simp)

/-- Exact Nevanlinna order `nevanlinnaOrder example42Sol = 2`. -/
theorem nevanlinnaOrder_example42Sol : nevanlinnaOrder example42Sol = 2 := by
  rw [example42Sol_def]
  have ha : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  simp [nevanlinnaOrder_cexp_mul_pow ha]

private lemma deriv_example42Sol (z : ℂ) :
    deriv example42Sol z = 4 * (Real.pi : ℂ) * Complex.I * z * example42Sol z := by
  have hd := ((HasDerivAt.fun_pow (hasDerivAt_id' z) 2).const_mul
    (2 * (Real.pi : ℂ) * Complex.I)).cexp
  rw [example42Sol_def, hd.deriv]; dsimp only; ring

private lemma linDiffDiffEval_example42 {A : Fin 3 → Fin 2 → ℂ → ℂ}
    (h01 : A 0 1 = 0) (h10 : A 1 0 = 0) (h21 : A 2 1 = 0) (z : ℂ) :
    linDiffDiffEval 2 1 A example42Shifts example42Sol z =
      (A 0 0 z + A 1 1 z * (4 * (Real.pi : ℂ) * Complex.I * (z - 1)) *
          Complex.exp (-4 * (Real.pi : ℂ) * Complex.I * z) +
        A 2 0 z * Complex.exp (12 * (Real.pi : ℂ) * Complex.I * z)) * example42Sol z := by
  have hsub1 : ∀ w : ℂ, example42Sol (w + -1) =
      Complex.exp (-4 * (Real.pi : ℂ) * Complex.I * w) * example42Sol w := fun w ↦ by
    simp only [example42Sol_apply]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (w + -1) ^ 2 =
        (-4 * (Real.pi : ℂ) * Complex.I * w + 2 * (Real.pi : ℂ) * Complex.I * w ^ 2) +
          2 * (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.exp_add]
  have hadd3 : ∀ w : ℂ, example42Sol (w + 3) =
      Complex.exp (12 * (Real.pi : ℂ) * Complex.I * w) * example42Sol w := fun w ↦ by
    simp only [example42Sol_apply]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (w + 3) ^ 2 =
        (12 * (Real.pi : ℂ) * Complex.I * w + 2 * (Real.pi : ℂ) * Complex.I * w ^ 2) +
          (9 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one,
      Complex.exp_add]
  rw [linDiffDiffEval_apply, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [example42Shifts_apply, Matrix.cons_val, add_zero, Fin.val_zero, Fin.val_one,
    iteratedDeriv_zero, iteratedDeriv_one, deriv_example42Sol, hsub1, hadd3, h01, h10, h21,
    Pi.zero_apply, zero_mul]
  ring

private lemma cexp_two_pi_I_growth (s : ℝ) (hs : |s| = 2) :
    nevanlinnaOrder (fun z : ℂ ↦ Complex.exp ((s : ℂ) * (Real.pi : ℂ) * Complex.I * z)) = 1 ∧
      lowerOrder (fun z : ℂ ↦ Complex.exp ((s : ℂ) * (Real.pi : ℂ) * Complex.I * z)) = 1 ∧
      maxModType (fun z : ℂ ↦ Complex.exp ((s : ℂ) * (Real.pi : ℂ) * Complex.I * z)) =
        ENNReal.ofReal (2 * Real.pi) ∧
      maxModLowerType (fun z : ℂ ↦ Complex.exp ((s : ℂ) * (Real.pi : ℂ) * Complex.I * z)) =
        ENNReal.ofReal (2 * Real.pi) := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have ha : ((s : ℂ) * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs0)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hnorm : ‖(s : ℂ) * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hs, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [show (fun z : ℂ ↦ Complex.exp ((s : ℂ) * (Real.pi : ℂ) * Complex.I * z)) =
      fun z ↦ Complex.exp (((s : ℂ) * (Real.pi : ℂ) * Complex.I) * z + 0) by ext z; simp, ← hnorm]
  exact cexp_linear_growth ha 0

private lemma example42_apply_thms {A : Fin 3 → Fin 2 → ℂ → ℂ}
    (hA_diff : ∀ i j, Differentiable ℂ (A i j)) (hA20 : lowerOrder (A 2 0) = 1)
    (hA11 : lowerOrder (A 1 1) ≤ 1) (hA00 : nevanlinnaOrder (A 0 0) ≤ 1)
    (hA01 : nevanlinnaOrder (A 0 1) = 0) (hA10 : nevanlinnaOrder (A 1 0) = 0)
    (hA21 : nevanlinnaOrder (A 2 1) = 0)
    (h2 : lowerOrder (A 2 0) = lowerOrder (A 1 1) →
      maxModLowerType (A 1 1) < maxModLowerType (A 2 0))
    (h00_t : nevanlinnaOrder (A 0 0) = 1 → maxModType (A 0 0) < maxModLowerType (A 2 0))
    (hsol : IsMeroDiffDiffSolution 2 1 A example42Shifts 0 example42Sol) :
    (∀ g : ℂ → ℂ, IsMeroDiffDiffSolution 2 1 A example42Shifts 0 g →
      ¬ (g =ᶠ[codiscrete ℂ] 0) → lowerOrder (A 2 0) + 1 ≤ nevanlinnaOrder g) ∧
      lowerOrder (A 2 0) + 1 ≤ nevanlinnaOrder example42Sol := by
  have h1_ij : ∀ i j, (i, j) ≠ (2, 0) → (i, j) ≠ (1, 1) →
      nevanlinnaOrder (A i j) ≤ lowerOrder (A 2 0) := fun i j hne1 hne2 ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have h3_ij : ∀ i j, (i, j) ≠ (2, 0) → (i, j) ≠ (1, 1) →
      nevanlinnaOrder (A i j) = lowerOrder (A 2 0) →
        maxModType (A i j) < maxModLowerType (A 2 0) := fun i j hne1 hne2 heq ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  exact ⟨fun _ hg hg0 ↦ theorem_1_1_homogeneous (k := 1) (l := 2) (p := 1)
      injective_example42Shifts hA_diff (by simp [hA20]) (by simp [hA20])
      (hA11.trans_eq hA20.symm) h1_ij h2 h3_ij hg hg0,
    theorem_C (a := 1) (l := 2) (b := 1) injective_example42Shifts hA_diff (by simp [hA20])
      (by simp [hA20]) (hA11.trans_eq hA20.symm) h1_ij h2 h3_ij hsol
      not_codiscrete_zero_example42Sol⟩

/-- Coefficient matrix for the first homogeneous entire-coefficient configuration. -/
noncomputable def example42Case1Coeff : Fin 3 → Fin 2 → ℂ → ℂ :=
  ![![fun _ ↦ 1, (0 : ℂ → ℂ)], ![(0 : ℂ → ℂ), fun _ ↦ 1],
    ![fun z ↦ (4 * (Real.pi : ℂ) * Complex.I * (1 - z) -
        Complex.exp (4 * (Real.pi : ℂ) * Complex.I * z)) *
          Complex.exp (-16 * (Real.pi : ℂ) * Complex.I * z), (0 : ℂ → ℂ)]]

/-- Function-level unfolding of `example42Case1Coeff`. -/
theorem example42Case1Coeff_def : example42Case1Coeff =
    ![![fun _ ↦ 1, (0 : ℂ → ℂ)], ![(0 : ℂ → ℂ), fun _ ↦ 1],
      ![fun z ↦ (4 * (Real.pi : ℂ) * Complex.I * (1 - z) -
          Complex.exp (4 * (Real.pi : ℂ) * Complex.I * z)) *
            Complex.exp (-16 * (Real.pi : ℂ) * Complex.I * z), (0 : ℂ → ℂ)]] := by rfl

/-- Pointwise evaluation of `example42Case1Coeff`. -/
@[simp, grind =]
theorem example42Case1Coeff_apply (i : Fin 3) (j : Fin 2) (z : ℂ) : example42Case1Coeff i j z =
    (![![fun _ ↦ 1, (0 : ℂ → ℂ)], ![(0 : ℂ → ℂ), fun _ ↦ 1],
       ![fun z ↦ (4 * (Real.pi : ℂ) * Complex.I * (1 - z) -
           Complex.exp (4 * (Real.pi : ℂ) * Complex.I * z)) *
             Complex.exp (-16 * (Real.pi : ℂ) * Complex.I * z), (0 : ℂ → ℂ)]] :
      Fin 3 → Fin 2 → ℂ → ℂ) i j z := by rfl

/-- First homogeneous entire-coefficient configuration (`(l, 0) = (2, 0)`, `(k, p) = (1, 1)`),
where `lowerOrder (A 2 0) = 1` strictly exceeds all other orders and `example42Sol` achieves the
sharp order lower bound `lowerOrder (A 2 0) + 1 = 2`. -/
theorem example_4_2_case_1 :
    IsMeroDiffDiffSolution 2 1 example42Case1Coeff example42Shifts 0 example42Sol ∧
      ¬ (example42Sol =ᶠ[codiscrete ℂ] 0) ∧ lowerOrder (example42Case1Coeff 2 0) = 1 ∧
      lowerOrder (example42Case1Coeff 1 1) = 0 ∧ nevanlinnaOrder (example42Case1Coeff 0 0) = 0 ∧
      nevanlinnaOrder (example42Case1Coeff 0 1) = 0 ∧
      nevanlinnaOrder (example42Case1Coeff 1 0) = 0 ∧
      nevanlinnaOrder (example42Case1Coeff 2 1) = 0 ∧ nevanlinnaOrder example42Sol = 2 ∧
      (∀ g : ℂ → ℂ, IsMeroDiffDiffSolution 2 1 example42Case1Coeff example42Shifts 0 g →
        ¬ (g =ᶠ[codiscrete ℂ] 0) →
          lowerOrder (example42Case1Coeff 2 0) + 1 ≤ nevanlinnaOrder g) ∧
      lowerOrder (example42Case1Coeff 2 0) + 1 ≤ nevanlinnaOrder example42Sol := by
  have hsol : IsMeroDiffDiffSolution 2 1 example42Case1Coeff example42Shifts 0 example42Sol := by
    refine IsMeroDiffDiffSolution.of_differentiable_forall differentiable_example42Sol fun z ↦ ?_
    rw [linDiffDiffEval_example42 (by ext w; simp) (by ext w; simp) (by ext w; simp) z,
      Pi.zero_apply]
    simp only [example42Case1Coeff_apply, Matrix.cons_val]
    have hexp1 : Complex.exp (-16 * (Real.pi : ℂ) * Complex.I * z) *
        Complex.exp (12 * (Real.pi : ℂ) * Complex.I * z) =
          Complex.exp (-4 * (Real.pi : ℂ) * Complex.I * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hexp2 : Complex.exp (4 * (Real.pi : ℂ) * Complex.I * z) *
        Complex.exp (-4 * (Real.pi : ℂ) * Complex.I * z) = 1 := by
      rw [← Complex.exp_add, show 4 * (Real.pi : ℂ) * Complex.I * z +
        -4 * (Real.pi : ℂ) * Complex.I * z = 0 by ring, Complex.exp_zero]
    linear_combination ((4 * (Real.pi : ℂ) * Complex.I * (1 - z) -
        Complex.exp (4 * (Real.pi : ℂ) * Complex.I * z)) * example42Sol z) * hexp1 -
      example42Sol z * hexp2
  have hA20 : lowerOrder (example42Case1Coeff 2 0) = 1 := by
    rw [show example42Case1Coeff 2 0 = fun z ↦ (4 * (Real.pi : ℂ) * Complex.I * (1 - z) -
      Complex.exp (((4 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I * z)) *
        Complex.exp (-((16 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I * z) by ext z; simp]
    exact (example42_A20_growth (d := 4) (M := 16) (by norm_num) (by norm_num) (by norm_num)).1
  have hA11 : lowerOrder (example42Case1Coeff 1 1) = 0 := lowerOrder_const 1
  have hA00 : nevanlinnaOrder (example42Case1Coeff 0 0) = 0 := nevanlinnaOrder_const 1
  have hA01 : nevanlinnaOrder (example42Case1Coeff 0 1) = 0 := nevanlinnaOrder_const 0
  have hA10 : nevanlinnaOrder (example42Case1Coeff 1 0) = 0 := nevanlinnaOrder_const 0
  have hA21 : nevanlinnaOrder (example42Case1Coeff 2 1) = 0 := by
    rw [show example42Case1Coeff 2 1 = fun _ ↦ (0 : ℂ) by ext z; simp]
    exact nevanlinnaOrder_const 0
  have hA_diff : ∀ i j, Differentiable ℂ (example42Case1Coeff i j) := fun i j ↦ by
    rw [example42Case1Coeff_def]
    exact diff_mat32 (by fun_prop) (by fun_prop) (by fun_prop) i j
  obtain ⟨hall, hthmC⟩ := example42_apply_thms hA_diff hA20 (by simp [hA11]) (by simp [hA00])
    hA01 hA10 hA21 (fun h ↦ by simp [hA20, hA11] at h) (fun h ↦ by simp [hA00] at h) hsol
  exact ⟨hsol, not_codiscrete_zero_example42Sol, hA20, hA11, hA00, hA01, hA10, hA21,
    nevanlinnaOrder_example42Sol, hall, hthmC⟩

/-- Coefficient matrix for the second homogeneous entire-coefficient configuration. -/
noncomputable def example42Case2Coeff : Fin 3 → Fin 2 → ℂ → ℂ :=
  ![![fun _ ↦ 1, (0 : ℂ → ℂ)],
    ![(0 : ℂ → ℂ), fun z ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)],
    ![fun z ↦ (4 * (Real.pi : ℂ) * Complex.I * (1 - z) -
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)) *
          Complex.exp (-14 * (Real.pi : ℂ) * Complex.I * z), (0 : ℂ → ℂ)]]

/-- Function-level unfolding of `example42Case2Coeff`. -/
theorem example42Case2Coeff_def : example42Case2Coeff =
    ![![fun _ ↦ 1, (0 : ℂ → ℂ)],
      ![(0 : ℂ → ℂ), fun z ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)],
      ![fun z ↦ (4 * (Real.pi : ℂ) * Complex.I * (1 - z) -
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)) *
            Complex.exp (-14 * (Real.pi : ℂ) * Complex.I * z), (0 : ℂ → ℂ)]] := by rfl

/-- Pointwise evaluation of `example42Case2Coeff`. -/
@[simp, grind =]
theorem example42Case2Coeff_apply (i : Fin 3) (j : Fin 2) (z : ℂ) : example42Case2Coeff i j z =
    (![![fun _ ↦ 1, (0 : ℂ → ℂ)],
       ![(0 : ℂ → ℂ), fun z ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)],
       ![fun z ↦ (4 * (Real.pi : ℂ) * Complex.I * (1 - z) -
           Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)) *
             Complex.exp (-14 * (Real.pi : ℂ) * Complex.I * z), (0 : ℂ → ℂ)]] :
      Fin 3 → Fin 2 → ℂ → ℂ) i j z := by rfl

/-- Second homogeneous entire-coefficient configuration (`(l, 0) = (2, 0)`, `(k, p) = (1, 1)`),
where `lowerOrder (A 2 0) = lowerOrder (A 1 1) = 1` and
`maxModLowerType (A 1 1) = 2π < 14π = maxModLowerType (A 2 0)`. -/
theorem example_4_2_case_2 :
    IsMeroDiffDiffSolution 2 1 example42Case2Coeff example42Shifts 0 example42Sol ∧
      ¬ (example42Sol =ᶠ[codiscrete ℂ] 0) ∧ lowerOrder (example42Case2Coeff 2 0) = 1 ∧
      lowerOrder (example42Case2Coeff 1 1) = 1 ∧ nevanlinnaOrder (example42Case2Coeff 0 0) = 0 ∧
      nevanlinnaOrder (example42Case2Coeff 0 1) = 0 ∧
      nevanlinnaOrder (example42Case2Coeff 1 0) = 0 ∧
      nevanlinnaOrder (example42Case2Coeff 2 1) = 0 ∧
      maxModLowerType (example42Case2Coeff 2 0) = ENNReal.ofReal (14 * Real.pi) ∧
      maxModLowerType (example42Case2Coeff 1 1) = ENNReal.ofReal (2 * Real.pi) ∧
      maxModLowerType (example42Case2Coeff 1 1) < maxModLowerType (example42Case2Coeff 2 0) ∧
      nevanlinnaOrder example42Sol = 2 ∧
      (∀ g : ℂ → ℂ, IsMeroDiffDiffSolution 2 1 example42Case2Coeff example42Shifts 0 g →
        ¬ (g =ᶠ[codiscrete ℂ] 0) →
          lowerOrder (example42Case2Coeff 2 0) + 1 ≤ nevanlinnaOrder g) ∧
      lowerOrder (example42Case2Coeff 2 0) + 1 ≤ nevanlinnaOrder example42Sol := by
  have hsol : IsMeroDiffDiffSolution 2 1 example42Case2Coeff example42Shifts 0 example42Sol := by
    refine IsMeroDiffDiffSolution.of_differentiable_forall differentiable_example42Sol fun z ↦ ?_
    rw [linDiffDiffEval_example42 (by ext w; simp) (by ext w; simp) (by ext w; simp) z,
      Pi.zero_apply]
    simp only [example42Case2Coeff_apply, Matrix.cons_val]
    have hexp1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) *
        Complex.exp (-4 * (Real.pi : ℂ) * Complex.I * z) =
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hexp2 : Complex.exp (-14 * (Real.pi : ℂ) * Complex.I * z) *
        Complex.exp (12 * (Real.pi : ℂ) * Complex.I * z) =
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hexp3 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z) = 1 := by
      rw [← Complex.exp_add, show 2 * (Real.pi : ℂ) * Complex.I * z +
        -2 * (Real.pi : ℂ) * Complex.I * z = 0 by ring, Complex.exp_zero]
    linear_combination (4 * (Real.pi : ℂ) * Complex.I * (z - 1) * example42Sol z) * hexp1 +
      ((4 * (Real.pi : ℂ) * Complex.I * (1 - z) -
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)) * example42Sol z) * hexp2 -
      example42Sol z * hexp3
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hA20_eq : example42Case2Coeff 2 0 = fun z ↦
      (4 * (Real.pi : ℂ) * Complex.I * (1 - z) -
        Complex.exp (((2 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I * z)) *
          Complex.exp (-((14 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I * z) := by ext z; simp
  have hA20_g := example42_A20_growth (d := 2) (M := 14) (by norm_num) (by norm_num) (by norm_num)
  have hA20 : lowerOrder (example42Case2Coeff 2 0) = 1 := by rw [hA20_eq]; exact hA20_g.1
  have hA20_t : maxModLowerType (example42Case2Coeff 2 0) = ENNReal.ofReal (14 * Real.pi) := by
    rw [hA20_eq]; exact hA20_g.2
  have hA11_eq : example42Case2Coeff 1 1 =
      fun z ↦ Complex.exp (((2 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I * z) := by ext z; simp
  have hA11_g := cexp_two_pi_I_growth 2 (by norm_num)
  have hA11 : lowerOrder (example42Case2Coeff 1 1) = 1 := by rw [hA11_eq]; exact hA11_g.2.1
  have hA11_t : maxModLowerType (example42Case2Coeff 1 1) = ENNReal.ofReal (2 * Real.pi) := by
    rw [hA11_eq]; exact hA11_g.2.2.2
  have ht_lt : maxModLowerType (example42Case2Coeff 1 1) <
      maxModLowerType (example42Case2Coeff 2 0) := by
    rw [hA11_t, hA20_t]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have hA00 : nevanlinnaOrder (example42Case2Coeff 0 0) = 0 := nevanlinnaOrder_const 1
  have hA01 : nevanlinnaOrder (example42Case2Coeff 0 1) = 0 := nevanlinnaOrder_const 0
  have hA10 : nevanlinnaOrder (example42Case2Coeff 1 0) = 0 := nevanlinnaOrder_const 0
  have hA21 : nevanlinnaOrder (example42Case2Coeff 2 1) = 0 := by
    rw [show example42Case2Coeff 2 1 = fun _ ↦ (0 : ℂ) by ext z; simp]
    exact nevanlinnaOrder_const 0
  have hA_diff : ∀ i j, Differentiable ℂ (example42Case2Coeff i j) := fun i j ↦ by
    rw [example42Case2Coeff_def]
    exact diff_mat32 (by fun_prop) (by fun_prop) (by fun_prop) i j
  obtain ⟨hall, hthmC⟩ := example42_apply_thms hA_diff hA20 (by simp [hA11]) (by simp [hA00])
    hA01 hA10 hA21 (fun _ ↦ ht_lt) (fun h ↦ by simp [hA00] at h) hsol
  exact ⟨hsol, not_codiscrete_zero_example42Sol, hA20, hA11, hA00, hA01, hA10, hA21,
    hA20_t, hA11_t, ht_lt, nevanlinnaOrder_example42Sol, hall, hthmC⟩

/-- Coefficient matrix for the third homogeneous entire-coefficient configuration. -/
noncomputable def example42Case3Coeff : Fin 3 → Fin 2 → ℂ → ℂ :=
  ![![fun z ↦ Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z), (0 : ℂ → ℂ)],
    ![(0 : ℂ → ℂ), fun z ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)],
    ![fun z ↦ (4 * (Real.pi : ℂ) * Complex.I * (1 - z) - 1) *
        Complex.exp (-14 * (Real.pi : ℂ) * Complex.I * z), (0 : ℂ → ℂ)]]

/-- Function-level unfolding of `example42Case3Coeff`. -/
theorem example42Case3Coeff_def : example42Case3Coeff =
    ![![fun z ↦ Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z), (0 : ℂ → ℂ)],
      ![(0 : ℂ → ℂ), fun z ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)],
      ![fun z ↦ (4 * (Real.pi : ℂ) * Complex.I * (1 - z) - 1) *
          Complex.exp (-14 * (Real.pi : ℂ) * Complex.I * z), (0 : ℂ → ℂ)]] := by rfl

/-- Pointwise evaluation of `example42Case3Coeff`. -/
@[simp, grind =]
theorem example42Case3Coeff_apply (i : Fin 3) (j : Fin 2) (z : ℂ) : example42Case3Coeff i j z =
    (![![fun z ↦ Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z), (0 : ℂ → ℂ)],
       ![(0 : ℂ → ℂ), fun z ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)],
       ![fun z ↦ (4 * (Real.pi : ℂ) * Complex.I * (1 - z) - 1) *
           Complex.exp (-14 * (Real.pi : ℂ) * Complex.I * z), (0 : ℂ → ℂ)]] :
      Fin 3 → Fin 2 → ℂ → ℂ) i j z := by rfl

/-- Third homogeneous entire-coefficient configuration (`(l, 0) = (2, 0)`, `(k, p) = (1, 1)`),
where `lowerOrder (A 2 0) = lowerOrder (A 1 1) = nevanlinnaOrder (A 0 0) = 1` and
`max (maxModType (A 0 0)) (maxModLowerType (A 1 1)) = 2π < 14π = maxModLowerType (A 2 0)`. -/
theorem example_4_2_case_3 :
    IsMeroDiffDiffSolution 2 1 example42Case3Coeff example42Shifts 0 example42Sol ∧
      ¬ (example42Sol =ᶠ[codiscrete ℂ] 0) ∧ lowerOrder (example42Case3Coeff 2 0) = 1 ∧
      lowerOrder (example42Case3Coeff 1 1) = 1 ∧ nevanlinnaOrder (example42Case3Coeff 0 0) = 1 ∧
      nevanlinnaOrder (example42Case3Coeff 0 1) = 0 ∧
      nevanlinnaOrder (example42Case3Coeff 1 0) = 0 ∧
      nevanlinnaOrder (example42Case3Coeff 2 1) = 0 ∧
      maxModLowerType (example42Case3Coeff 2 0) = ENNReal.ofReal (14 * Real.pi) ∧
      maxModType (example42Case3Coeff 0 0) = ENNReal.ofReal (2 * Real.pi) ∧
      maxModLowerType (example42Case3Coeff 1 1) = ENNReal.ofReal (2 * Real.pi) ∧
      max (maxModType (example42Case3Coeff 0 0)) (maxModLowerType (example42Case3Coeff 1 1)) =
        ENNReal.ofReal (2 * Real.pi) ∧
      max (maxModType (example42Case3Coeff 0 0)) (maxModLowerType (example42Case3Coeff 1 1)) <
        maxModLowerType (example42Case3Coeff 2 0) ∧
      nevanlinnaOrder example42Sol = 2 ∧
      (∀ g : ℂ → ℂ, IsMeroDiffDiffSolution 2 1 example42Case3Coeff example42Shifts 0 g →
        ¬ (g =ᶠ[codiscrete ℂ] 0) →
          lowerOrder (example42Case3Coeff 2 0) + 1 ≤ nevanlinnaOrder g) ∧
      lowerOrder (example42Case3Coeff 2 0) + 1 ≤ nevanlinnaOrder example42Sol := by
  have hsol : IsMeroDiffDiffSolution 2 1 example42Case3Coeff example42Shifts 0 example42Sol := by
    refine IsMeroDiffDiffSolution.of_differentiable_forall differentiable_example42Sol fun z ↦ ?_
    rw [linDiffDiffEval_example42 (by ext w; simp) (by ext w; simp) (by ext w; simp) z,
      Pi.zero_apply]
    simp only [example42Case3Coeff_apply, Matrix.cons_val]
    have hexp1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) *
        Complex.exp (-4 * (Real.pi : ℂ) * Complex.I * z) =
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hexp2 : Complex.exp (-14 * (Real.pi : ℂ) * Complex.I * z) *
        Complex.exp (12 * (Real.pi : ℂ) * Complex.I * z) =
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination (4 * (Real.pi : ℂ) * Complex.I * (z - 1) * example42Sol z) * hexp1 +
      ((4 * (Real.pi : ℂ) * Complex.I * (1 - z) - 1) * example42Sol z) * hexp2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hA20_eq : example42Case3Coeff 2 0 = fun z ↦
      (4 * (Real.pi : ℂ) * Complex.I * (1 - z) -
        Complex.exp (((0 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I * z)) *
          Complex.exp (-((14 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I * z) := by ext z; simp
  have hA20_g := example42_A20_growth (d := 0) (M := 14) (by norm_num) (by norm_num) (by norm_num)
  have hA20 : lowerOrder (example42Case3Coeff 2 0) = 1 := by rw [hA20_eq]; exact hA20_g.1
  have hA20_t : maxModLowerType (example42Case3Coeff 2 0) = ENNReal.ofReal (14 * Real.pi) := by
    rw [hA20_eq]; exact hA20_g.2
  have hA11_eq : example42Case3Coeff 1 1 =
      fun z ↦ Complex.exp (((2 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I * z) := by ext z; simp
  have hA11_g := cexp_two_pi_I_growth 2 (by norm_num)
  have hA11 : lowerOrder (example42Case3Coeff 1 1) = 1 := by rw [hA11_eq]; exact hA11_g.2.1
  have hA11_t : maxModLowerType (example42Case3Coeff 1 1) = ENNReal.ofReal (2 * Real.pi) := by
    rw [hA11_eq]; exact hA11_g.2.2.2
  have hA00_eq : example42Case3Coeff 0 0 =
      fun z ↦ Complex.exp (((-2 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I * z) := by ext z; simp
  have hA00_g := cexp_two_pi_I_growth (-2) (by norm_num)
  have hA00 : nevanlinnaOrder (example42Case3Coeff 0 0) = 1 := by rw [hA00_eq]; exact hA00_g.1
  have hA00_t : maxModType (example42Case3Coeff 0 0) = ENNReal.ofReal (2 * Real.pi) := by
    rw [hA00_eq]; exact hA00_g.2.2.1
  have hmax_eq : max (maxModType (example42Case3Coeff 0 0))
      (maxModLowerType (example42Case3Coeff 1 1)) = ENNReal.ofReal (2 * Real.pi) := by
    rw [hA00_t, hA11_t, max_self]
  have hmax_lt : max (maxModType (example42Case3Coeff 0 0))
      (maxModLowerType (example42Case3Coeff 1 1)) <
        maxModLowerType (example42Case3Coeff 2 0) := by
    rw [hmax_eq, hA20_t]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have hA01 : nevanlinnaOrder (example42Case3Coeff 0 1) = 0 := nevanlinnaOrder_const 0
  have hA10 : nevanlinnaOrder (example42Case3Coeff 1 0) = 0 := nevanlinnaOrder_const 0
  have hA21 : nevanlinnaOrder (example42Case3Coeff 2 1) = 0 := by
    rw [show example42Case3Coeff 2 1 = fun _ ↦ (0 : ℂ) by ext z; simp]
    exact nevanlinnaOrder_const 0
  have hA_diff : ∀ i j, Differentiable ℂ (example42Case3Coeff i j) := fun i j ↦ by
    rw [example42Case3Coeff_def]
    exact diff_mat32 (by fun_prop) (by fun_prop) (by fun_prop) i j
  obtain ⟨hall, hthmC⟩ := example42_apply_thms hA_diff hA20 (by simp [hA11]) (by simp [hA00])
    hA01 hA10 hA21 (fun _ ↦ (le_max_right _ _).trans_lt hmax_lt)
    (fun _ ↦ (le_max_left _ _).trans_lt hmax_lt) hsol
  exact ⟨hsol, not_codiscrete_zero_example42Sol, hA20, hA11, hA00, hA01, hA10, hA21,
    hA20_t, hA00_t, hA11_t, hmax_eq, hmax_lt, nevanlinnaOrder_example42Sol, hall, hthmC⟩

end Papers.arxiv_2106_00101
