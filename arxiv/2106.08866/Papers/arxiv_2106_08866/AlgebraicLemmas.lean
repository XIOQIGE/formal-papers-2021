module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasilii V. Kurta, "A Liouville comparison
   principle for solutions of semilinear elliptic second-order partial differential
   inequalities", arXiv:2106.08866 (v1), https://arxiv.org/abs/2106.08866. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Basic

/-!
# Algebraic, Analytic, and Radial Operator Lemmas for `arXiv:2106.08866v1`

Elementary algebraic inequalities for the signed power nonlinearity `|x| ^ (q - 1) * x`,
monotone ball-integral annulus vanishing and `ENNReal` `liminf` extraction lemmas, and explicit
radial power calculations for the weighted divergence operator
`L_σ u(x) = ∑ i, ∂_i ((1 + ‖x‖ ^ 2) ^ (-σ / 2) ∂_i u(x))` on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

* `Papers.arxiv_2106_08866.signedRpow` and `Papers.arxiv_2106_08866.strictMono_signedRpow`:
  signed power map `x ↦ |x| ^ (q - 1) * x` and its strict monotonicity for `q > 0`.
* `Papers.arxiv_2106_08866.two_pow_one_sub_mul_abs_sub_rpow_le_signedRpow_sub_mul`:
  coercivity inequality
  `(2 : ℝ) ^ (1 - q) * |u - v| ^ (q + 1) ≤ (signedRpow q u - signedRpow q v) * (u - v)`
  for `q ≥ 1`.
* `Papers.arxiv_2106_08866.tendsto_sub_div_two_atTop_of_monotone_of_seq_bounded`:
  convergence and dyadic annulus vanishing for monotone functions bounded along `R k / 2`.
* `Papers.arxiv_2106_08866.exists_seq_tendsto_of_liminf_lt_top`:
  extraction of a diverging sequence realizing a finite `ENNReal` `liminf`.
* `Papers.arxiv_2106_08866.weightCoeff`, `Papers.arxiv_2106_08866.radialPow`, and
  `Papers.arxiv_2106_08866.sum_fderiv_weightCoeff_mul_fderiv_radialPow`:
  smoothness and exact divergence identity for radial power functions.
* `Papers.arxiv_2106_08866.example2_ineq`, `Papers.arxiv_2106_08866.example4_ineq`,
  `Papers.arxiv_2106_08866.example5_ineq`, and `Papers.arxiv_2106_08866.example7_ineq`:
  pointwise differential inequalities for the sharpness examples.

## Source correspondence

* `main.tex` (`arXiv:2106.08866v1`):
  * Inequality `(37)` — `two_pow_one_sub_mul_abs_sub_rpow_le_signedRpow_sub_mul`
  * Proofs of Theorems `\ref{thm1}`, `\ref{thm3}`, `\ref{thm5}` —
    `tendsto_sub_div_two_atTop_of_monotone_of_seq_bounded`, `exists_seq_tendsto_of_liminf_lt_top`
  * Examples 1–7 (`(14)` and unnumbered radial solution displays) — `weightCoeff`, `radialPow`,
    `sum_fderiv_weightCoeff_mul_fderiv_radialPow`,
    `example2_ineq`, `example4_ineq`, `example5_ineq`, `example7_ineq`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Matrix Set TopologicalSpace
open scoped ContDiff ENNReal Matrix.Norms.Frobenius NNReal Topology

namespace Papers.arxiv_2106_08866

/-! ### Signed power nonlinearity `|x| ^ (q - 1) * x` -/

/-- The signed power map `x ↦ |x| ^ (q - 1) * x`, vanishing at `0` for every real `q`. -/
def signedRpow (q x : ℝ) : ℝ := |x| ^ (q - 1) * x

theorem signedRpow_def (q x : ℝ) : signedRpow q x = |x| ^ (q - 1) * x := rfl

@[simp]
theorem signedRpow_zero (q : ℝ) : signedRpow q 0 = 0 := by
  simp [signedRpow]

/-- For strictly positive `x`, `signedRpow q x` equals `x ^ q` for every real `q`. -/
theorem signedRpow_of_pos (q : ℝ) {x : ℝ} (hx : 0 < x) : signedRpow q x = x ^ q := by
  rw [signedRpow, abs_of_pos hx, ← Real.rpow_add_one hx.ne', sub_add_cancel]

/-- For nonnegative `x` and nonzero `q`, `signedRpow q x` equals `x ^ q`. -/
theorem signedRpow_of_nonneg {q : ℝ} (hq : q ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    signedRpow q x = x ^ q := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow hq]
  · exact signedRpow_of_pos q hx_pos

/-- For strictly negative `x`, `signedRpow q x` equals `-(-x) ^ q` for every real `q`. -/
theorem signedRpow_of_neg (q : ℝ) {x : ℝ} (hx : x < 0) : signedRpow q x = -(-x) ^ q := by
  have hx' : 0 < -x := neg_pos.mpr hx
  rw [signedRpow, abs_of_neg hx,
    show (-x) ^ (q - 1) * x = -((-x) ^ (q - 1) * (-x)) by ring,
    ← Real.rpow_add_one hx'.ne', sub_add_cancel]

/-- For nonpositive `x` and nonzero `q`, `signedRpow q x` equals `-(-x) ^ q`. -/
theorem signedRpow_of_nonpos {q : ℝ} (hq : q ≠ 0) {x : ℝ} (hx : x ≤ 0) :
    signedRpow q x = -(-x) ^ q := by
  rcases eq_or_lt_of_le hx with rfl | hx_neg
  · simp [Real.zero_rpow hq]
  · exact signedRpow_of_neg q hx_neg

@[simp]
theorem signedRpow_neg (q x : ℝ) : signedRpow q (-x) = -signedRpow q x := by
  simp only [signedRpow, abs_neg]
  ring

@[simp]
theorem signedRpow_one (x : ℝ) : signedRpow 1 x = x := by
  simp [signedRpow]

/-- Nonnegativity of `signedRpow q x` for `0 ≤ x`. -/
theorem signedRpow_nonneg {q x : ℝ} (hx : 0 ≤ x) : 0 ≤ signedRpow q x :=
  mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _) hx

/-- Strict negativity of `signedRpow q x` for `x < 0`. -/
theorem signedRpow_neg_of_neg {q x : ℝ} (hx : x < 0) : signedRpow q x < 0 := by
  rw [signedRpow_of_neg q hx, neg_lt_zero]
  exact Real.rpow_pos_of_pos (neg_pos.mpr hx) q

/-- For `q > 0`, `signedRpow q` is strictly increasing on `ℝ`. -/
theorem strictMono_signedRpow {q : ℝ} (hq : 0 < q) : StrictMono (signedRpow q) := by
  intro u v huv
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rcases lt_trichotomy v 0 with hv | rfl | hv
    · rw [signedRpow_of_neg q hu, signedRpow_of_neg q hv, neg_lt_neg_iff]
      exact Real.rpow_lt_rpow (neg_pos.mpr hv).le (neg_lt_neg huv) hq
    · rw [signedRpow_zero]
      exact signedRpow_neg_of_neg hu
    · exact (signedRpow_neg_of_neg hu).trans_le (signedRpow_nonneg hv.le)
  · rw [signedRpow_zero, signedRpow_of_pos q huv]
    exact Real.rpow_pos_of_pos huv q
  · rw [signedRpow_of_pos q hu, signedRpow_of_pos q (hu.trans huv)]
    exact Real.rpow_lt_rpow hu.le huv hq

/-- For `q > 0`, `signedRpow q` is monotone nondecreasing on `ℝ`. -/
theorem monotone_signedRpow {q : ℝ} (hq : 0 < q) : Monotone (signedRpow q) :=
  (strictMono_signedRpow hq).monotone

/-- For `q > 0`, `signedRpow q` is injective. -/
theorem signedRpow_eq_iff {q : ℝ} (hq : 0 < q) (u v : ℝ) :
    signedRpow q u = signedRpow q v ↔ u = v :=
  (strictMono_signedRpow hq).injective.eq_iff

/-- Absolute value of `signedRpow q x` for nonzero `q`. -/
theorem abs_signedRpow {q : ℝ} (hq : q ≠ 0) (x : ℝ) : |signedRpow q x| = |x| ^ q := by
  rcases le_or_gt 0 x with hx | hx
  · rw [signedRpow_of_nonneg hq hx, abs_of_nonneg hx, abs_of_nonneg (Real.rpow_nonneg hx q)]
  · rw [signedRpow_of_neg q hx, abs_neg, abs_of_neg hx,
      abs_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hx) q)]

/-- For `q > 0`, `signedRpow q` is continuous on `ℝ`. -/
theorem continuous_signedRpow {q : ℝ} (hq : 0 < q) : Continuous (signedRpow q) := by
  have h_eq : signedRpow q = fun x : ℝ ↦ if 0 ≤ x then x ^ q else -(-x) ^ q := by
    ext x
    split_ifs with hx
    · exact signedRpow_of_nonneg hq.ne' hx
    · exact signedRpow_of_neg q (not_le.mp hx)
  rw [h_eq]
  refine Continuous.if_le ?_ ?_ continuous_const continuous_id ?_
  · exact Real.continuous_rpow_const hq.le
  · exact ((Real.continuous_rpow_const hq.le).comp continuous_neg).neg
  · intro x hx
    simp [← hx, Real.zero_rpow hq.ne']

private lemma sub_rpow_le_rpow_sub_of_nonneg {q u v : ℝ} (hq : 1 ≤ q)
    (hv : 0 ≤ v) (hvu : v ≤ u) : (u - v) ^ q ≤ u ^ q - v ^ q := by
  rcases eq_or_lt_of_le (hv.trans hvu) with hu0 | hu
  · have hv0 : v = 0 := by linarith
    have hq0 : q ≠ 0 := by linarith
    subst hu0 hv0
    simp [Real.zero_rpow hq0]
  · have h_sub : (u - v) ^ q / u ^ q ≤ (u - v) / u := by
      rw [← Real.div_rpow (sub_nonneg.mpr hvu) hu.le]
      exact Real.rpow_le_self_of_le_one
        (div_nonneg (sub_nonneg.mpr hvu) hu.le)
        (div_le_one_of_le₀ (by linarith) hu.le) hq
    have h_v : v ^ q / u ^ q ≤ v / u := by
      rw [← Real.div_rpow hv hu.le]
      exact Real.rpow_le_self_of_le_one
        (div_nonneg hv hu.le) (div_le_one_of_le₀ hvu hu.le) hq
    have huq : 0 < u ^ q := Real.rpow_pos_of_pos hu q
    have h_sum : ((u - v) ^ q + v ^ q) / u ^ q ≤ 1 := by
      rw [add_div]
      linarith [show (u - v) / u + v / u = 1 by field_simp; ring]
    linarith [(div_le_one huq).mp h_sum]

private lemma two_pow_one_sub_mul_add_rpow_le {q a b : ℝ} (hq : 1 ≤ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (2 : ℝ) ^ (1 - q) * (a + b) ^ q ≤ a ^ q + b ^ q := by
  have hconv := (convexOn_rpow hq).2 ha hb
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  dsimp only at hconv
  have h_lhs : ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) ^ q = (2 : ℝ) ^ (-q) * (a + b) ^ q := by
    rw [show (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = (2 : ℝ)⁻¹ * (a + b) by
      simp only [smul_eq_mul]; ring,
      Real.mul_rpow (by norm_num) (add_nonneg ha hb),
      Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
  rw [h_lhs] at hconv
  have h_pow : (2 : ℝ) ^ (1 - q) = 2 * (2 : ℝ) ^ (-q) := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
  rw [h_pow, mul_assoc]
  have h_rhs : (1 / 2 : ℝ) • a ^ q + (1 / 2 : ℝ) • b ^ q = (a ^ q + b ^ q) / 2 := by
    simp only [smul_eq_mul]; ring
  linarith

/-- One-sided lower bound for differences of `signedRpow q` when `q ≥ 1` and `v ≤ u`. -/
theorem two_pow_one_sub_mul_sub_rpow_le_signedRpow_sub {q : ℝ} (hq : 1 ≤ q)
    {u v : ℝ} (hvu : v ≤ u) :
    (2 : ℝ) ^ (1 - q) * (u - v) ^ q ≤ signedRpow q u - signedRpow q v := by
  have hq0 : q ≠ 0 := by linarith
  have h2_le : (2 : ℝ) ^ (1 - q) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  rcases le_or_gt 0 v with hv | hv
  · rw [signedRpow_of_nonneg hq0 (hv.trans hvu), signedRpow_of_nonneg hq0 hv]
    exact (mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg (sub_nonneg.mpr hvu) q)).trans
      (by simpa using sub_rpow_le_rpow_sub_of_nonneg hq hv hvu)
  · rcases le_or_gt u 0 with hu | hu
    · rw [signedRpow_of_nonpos hq0 hu, signedRpow_of_neg q hv]
      have h_eq : -(-u) ^ q - -(-v) ^ q = (-v) ^ q - (-u) ^ q := by ring
      rw [h_eq, show u - v = -v - -u by ring]
      exact (mul_le_mul_of_nonneg_right h2_le
        (Real.rpow_nonneg (sub_nonneg.mpr (neg_le_neg hvu)) q)).trans
        (by simpa using sub_rpow_le_rpow_sub_of_nonneg hq (neg_nonneg.mpr hu) (neg_le_neg hvu))
    · rw [signedRpow_of_pos q hu, signedRpow_of_neg q hv,
        show u ^ q - -(-v) ^ q = u ^ q + (-v) ^ q by ring, show u - v = u + -v by ring]
      exact two_pow_one_sub_mul_add_rpow_le hq hu.le (neg_pos.mpr hv).le

private lemma two_pow_one_sub_mul_sub_rpow_add_one_le {q : ℝ} (hq : 1 ≤ q)
    {u v : ℝ} (hvu : v ≤ u) :
    (2 : ℝ) ^ (1 - q) * (u - v) ^ (q + 1) ≤ (signedRpow q u - signedRpow q v) * (u - v) := by
  rcases eq_or_lt_of_le hvu with rfl | h_lt
  · simp [show q + 1 ≠ 0 by linarith]
  · have h_pos : 0 < u - v := sub_pos.mpr h_lt
    rw [Real.rpow_add_one h_pos.ne', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (two_pow_one_sub_mul_sub_rpow_le_signedRpow_sub hq hvu) h_pos.le

/-- Algebraic coercivity inequality for `signedRpow q` when `q ≥ 1`. -/
theorem two_pow_one_sub_mul_abs_sub_rpow_le_signedRpow_sub_mul {q : ℝ} (hq : 1 ≤ q)
    (u v : ℝ) :
    (2 : ℝ) ^ (1 - q) * |u - v| ^ (q + 1) ≤ (signedRpow q u - signedRpow q v) * (u - v) := by
  rcases le_total v u with hvu | huv
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact two_pow_one_sub_mul_sub_rpow_add_one_le hq hvu
  · rw [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv),
      show (signedRpow q u - signedRpow q v) * (u - v) =
        (signedRpow q v - signedRpow q u) * (v - u) by ring]
    exact two_pow_one_sub_mul_sub_rpow_add_one_le hq huv

/-! ### Monotone ball-integral annulus vanishing and `ENNReal` `liminf` extraction -/

/-- A function monotone nondecreasing on `(0, ∞)` and bounded above along `R k / 2` for a
diverging sequence `R k > 0` is bounded above by the same constant on all of `(0, ∞)`. -/
theorem le_of_monotoneOn_Ioi_of_seq_bounded {H : ℝ → ℝ} (hH : MonotoneOn H (Set.Ioi 0))
    {R : ℕ → ℝ} (hR_pos : ∀ k, 0 < R k) (hR_top : Tendsto R atTop atTop)
    {M : ℝ} (hM : ∀ k, H (R k / 2) ≤ M) {r : ℝ} (hr : 0 < r) : H r ≤ M := by
  have h_half_top : Tendsto (fun k ↦ R k / 2) atTop atTop :=
    hR_top.atTop_div_const zero_lt_two
  obtain ⟨k, hk⟩ := eventually_atTop.mp (tendsto_atTop.mp h_half_top r)
  exact (hH hr (half_pos (hR_pos k)) (hk k le_rfl)).trans (hM k)

/-- A function monotone nondecreasing on `(0, ∞)` and bounded above along `R k / 2` converges
as `r → ∞` to a finite limit `L ≤ M`. -/
theorem exists_tendsto_atTop_le_of_monotoneOn_of_seq_bounded
    {H : ℝ → ℝ} (hH : MonotoneOn H (Set.Ioi 0))
    {R : ℕ → ℝ} (hR_pos : ∀ k, 0 < R k) (hR_top : Tendsto R atTop atTop)
    {M : ℝ} (hM : ∀ k, H (R k / 2) ≤ M) :
    ∃ L ≤ M, Tendsto H atTop (𝓝 L) := by
  have h_le : ∀ r > 0, H r ≤ M := fun r hr ↦
    le_of_monotoneOn_Ioi_of_seq_bounded hH hR_pos hR_top hM hr
  have hS_ne : (H '' Set.Ioi 0).Nonempty := ⟨H 1, 1, zero_lt_one, rfl⟩
  have hS_bdd : BddAbove (H '' Set.Ioi 0) :=
    ⟨M, fun _ ⟨r, hr, h_eq⟩ ↦ h_eq ▸ h_le r hr⟩
  refine ⟨sSup (H '' Set.Ioi 0), csSup_le hS_ne fun _ ⟨r, hr, h_eq⟩ ↦ h_eq ▸ h_le r hr, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, ⟨r₀, hr₀, rfl⟩, hy⟩ :=
    exists_lt_of_lt_csSup hS_ne (sub_lt_self (sSup (H '' Set.Ioi 0)) hε)
  refine ⟨r₀, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le hr₀ hr
  have h1 : H r₀ ≤ H r := hH hr₀ hr_pos hr
  have h2 : H r ≤ sSup (H '' Set.Ioi 0) := le_csSup hS_bdd ⟨r, hr_pos, rfl⟩
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h2)]
  linarith

/-- If `H : ℝ → ℝ` is monotone nondecreasing on `(0, ∞)` and `H (R k / 2)` is bounded above along
a diverging sequence `R k > 0`, then `H` converges at `∞` and `H (R k) - H (R k / 2) → 0`. -/
theorem tendsto_sub_div_two_atTop_of_monotone_of_seq_bounded
    {H : ℝ → ℝ} (hH : MonotoneOn H (Set.Ioi 0))
    {R : ℕ → ℝ} (hR_pos : ∀ k, 0 < R k) (hR_top : Tendsto R atTop atTop)
    (hM : ∃ M : ℝ, ∀ k, H (R k / 2) ≤ M) :
    (∃ L : ℝ, Tendsto H atTop (𝓝 L)) ∧
      Tendsto (fun k ↦ H (R k) - H (R k / 2)) atTop (𝓝 0) := by
  obtain ⟨M, hM'⟩ := hM
  obtain ⟨L, -, hL⟩ := exists_tendsto_atTop_le_of_monotoneOn_of_seq_bounded hH hR_pos hR_top hM'
  refine ⟨⟨L, hL⟩, ?_⟩
  have h_sub := (hL.comp hR_top).sub (hL.comp (hR_top.atTop_div_const zero_lt_two))
  simpa only [Function.comp_def, sub_self] using h_sub

private def liminfApproxSeq (f : ℝ → ℝ≥0∞) (Γ : ℝ)
    (h_step : ∀ (M ε : ℝ), 2 ≤ M → 0 < ε → ∃ x : ℝ, M + 1 ≤ x ∧ |(f x).toReal - Γ| < ε) :
    ℕ → {x : ℝ // 2 < x}
  | 0 => ⟨Classical.choose (h_step 2 1 le_rfl zero_lt_one),
      by linarith [(Classical.choose_spec (h_step 2 1 le_rfl zero_lt_one)).1]⟩
  | k + 1 =>
      let prev := liminfApproxSeq f Γ h_step k
      ⟨Classical.choose (h_step prev.1 (1 / ((k : ℝ) + 2)) prev.2.le (by positivity)),
        by linarith [prev.2, (Classical.choose_spec
          (h_step prev.1 (1 / ((k : ℝ) + 2)) prev.2.le (by positivity))).1]⟩

/-- Given `f : ℝ → ℝ≥0∞` with `Filter.liminf f atTop < ⊤` and `f R < ⊤` for `R > 2`, there exist
`Γ ≥ 0` and a strictly increasing sequence `R k > 2` diverging to `+∞` such that
`(f (R k)).toReal → Γ`. -/
theorem exists_seq_tendsto_of_liminf_lt_top
    {f : ℝ → ℝ≥0∞} (hlim : Filter.liminf f atTop < ⊤) (hfin : ∀ R > 2, f R < ⊤) :
    ∃ (Γ : ℝ) (R : ℕ → ℝ), 0 ≤ Γ ∧ StrictMono R ∧ (∀ k, 2 < R k) ∧
      Tendsto R atTop atTop ∧ Tendsto (fun k ↦ (f (R k)).toReal) atTop (𝓝 Γ) := by
  set ℓ := Filter.liminf f atTop
  set Γ := ℓ.toReal
  have hΓ : 0 ≤ Γ := ENNReal.toReal_nonneg
  have h_ofReal : ENNReal.ofReal Γ = ℓ := ENNReal.ofReal_toReal hlim.ne
  have h_cobdd : Filter.IsCoboundedUnder (fun x1 x2 : ℝ≥0∞ ↦ x2 ≤ x1) atTop f :=
    ⟨⊤, fun _ _ ↦ le_top⟩
  have h_bdd : Filter.IsBoundedUnder (fun x1 x2 : ℝ≥0∞ ↦ x1 ≥ x2) atTop f :=
    ⟨0, Filter.Eventually.of_forall fun _ ↦ bot_le⟩
  have h_step : ∀ (M ε : ℝ), 2 ≤ M → 0 < ε →
      ∃ x : ℝ, M + 1 ≤ x ∧ |(f x).toReal - Γ| < ε := by
    intro M ε hM hε
    have h_lt_b : ℓ < ENNReal.ofReal (Γ + ε) := by
      rw [← h_ofReal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have h_freq : ∃ᶠ x in atTop, f x < ENNReal.ofReal (Γ + ε) :=
      Filter.frequently_lt_of_liminf_lt h_cobdd h_lt_b
    have h_upper_of : ∀ x : ℝ, 2 < x → f x < ENNReal.ofReal (Γ + ε) →
        (f x).toReal < Γ + ε := fun x hx2 hxb ↦
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp
        ((ENNReal.ofReal_toReal (hfin x hx2).ne).symm ▸ hxb)
    rcases eq_or_lt_of_le hΓ with hΓ0 | hΓ_pos
    · obtain ⟨x, hxM, hxb⟩ := Filter.frequently_atTop.mp h_freq (M + 1)
      have h_upper := h_upper_of x (by linarith) hxb
      refine ⟨x, hxM, abs_lt.mpr ⟨?_, by linarith⟩⟩
      linarith [ENNReal.toReal_nonneg (a := f x)]
    · have ha_lt : ENNReal.ofReal (max 0 (Γ - ε)) < ℓ := by
        rw [← h_ofReal]
        exact (ENNReal.ofReal_lt_ofReal_iff hΓ_pos).mpr (max_lt hΓ_pos (by linarith))
      have h_ev : ∀ᶠ x in atTop, ENNReal.ofReal (max 0 (Γ - ε)) < f x :=
        Filter.eventually_lt_of_lt_liminf ha_lt h_bdd
      obtain ⟨x, hxM, hxb, hax⟩ :=
        Filter.frequently_atTop.mp (h_freq.and_eventually h_ev) (M + 1)
      have hx2 : 2 < x := by linarith
      have h_upper := h_upper_of x hx2 hxb
      have hfx_pos : 0 < (f x).toReal :=
        ENNReal.toReal_pos (bot_le.trans_lt hax).ne' (hfin x hx2).ne
      have h_lower : max 0 (Γ - ε) < (f x).toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hfx_pos).mp
          ((ENNReal.ofReal_toReal (hfin x hx2).ne).symm ▸ hax)
      exact ⟨x, hxM, abs_lt.mpr ⟨by linarith [le_max_right 0 (Γ - ε)], by linarith⟩⟩
  let P := liminfApproxSeq f Γ h_step
  let R : ℕ → ℝ := fun k ↦ (P k).1
  have hR_gt : ∀ k, 2 < R k := fun k ↦ (P k).2
  have hR_succ : ∀ k, R k + 1 ≤ R (k + 1) := fun k ↦
    (Classical.choose_spec (h_step (P k).1 (1 / ((k : ℝ) + 2)) (P k).2.le (by positivity))).1
  have hR_mono : StrictMono R :=
    strictMono_nat_of_lt_succ fun k ↦ by linarith [hR_succ k]
  have hR_ge_nat : ∀ k : ℕ, (k : ℝ) ≤ R k := by
    intro k
    induction k with
    | zero =>
      rw [Nat.cast_zero]
      linarith [hR_gt 0]
    | succ k ih =>
      push_cast
      linarith [hR_succ k]
  have hR_top : Tendsto R atTop atTop :=
    tendsto_atTop_mono hR_ge_nat tendsto_natCast_atTop_atTop
  have hR_err : ∀ k : ℕ, |(f (R k)).toReal - Γ| < 1 / ((k : ℝ) + 1) := by
    intro k
    cases k with
    | zero =>
      simpa [R, P, liminfApproxSeq] using
        (Classical.choose_spec (h_step 2 1 le_rfl zero_lt_one)).2
    | succ k =>
      have h := (Classical.choose_spec
        (h_step (P k).1 (1 / ((k : ℝ) + 2)) (P k).2.le (by positivity))).2
      push_cast
      simpa only [R, P, liminfApproxSeq,
        show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring] using h
  refine ⟨Γ, R, hΓ, hR_mono, hR_gt, hR_top, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  refine (hR_err k).trans_le ?_
  have hk_cast : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
  exact (one_div_le_one_div_of_le (by positivity) hk_cast).trans hN.le

/-! ### Radial power operator calculation for Examples 1–7 -/

/-- Diffusion coefficient matrix `a(x) = (1 + ‖x‖ ^ 2) ^ (-σ / 2) I_n` on
`EuclideanSpace ℝ (Fin n)`. -/
def weightCoeff {n : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((1 + ‖x‖ ^ 2) ^ (-σ / 2)) • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem weightCoeff_def {n : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    weightCoeff σ x = ((1 + ‖x‖ ^ 2) ^ (-σ / 2)) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  rfl

@[simp]
theorem weightCoeff_apply {n : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    weightCoeff σ x i j = if i = j then (1 + ‖x‖ ^ 2) ^ (-σ / 2) else 0 := by
  simp only [weightCoeff, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Symmetry of `weightCoeff σ x`. -/
theorem weightCoeff_symm {n : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (weightCoeff σ x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, weightCoeff_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- Nonnegative definiteness of the quadratic form associated with `weightCoeff σ x`. -/
theorem weightCoeff_nonneg_quad {n : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ξ : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, weightCoeff σ x i j * ξ i * ξ j := by
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  rw [weightCoeff_apply]
  split_ifs with hij
  · subst hij
    rw [mul_assoc]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (mul_self_nonneg (ξ i))
  · simp

/-- Squared Frobenius norm of `weightCoeff σ x`:
`‖weightCoeff σ x‖ ^ 2 = n * (1 + ‖x‖ ^ 2) ^ (-σ)`. -/
theorem norm_sq_weightCoeff {n : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖weightCoeff σ x‖ ^ 2 = (n : ℝ) * (1 + ‖x‖ ^ 2) ^ (-σ) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have h_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖weightCoeff σ x i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have h_sqrt : (√(∑ i : Fin n, ∑ j : Fin n, ‖weightCoeff σ x i j‖ ^ (2 : ℝ))) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, ‖weightCoeff σ x i j‖ ^ (2 : ℝ) :=
    Real.sq_sqrt h_nonneg
  rw [h_sqrt]
  have h_row : ∀ i : Fin n,
      (∑ j : Fin n, ‖weightCoeff σ x i j‖ ^ (2 : ℝ)) = (1 + ‖x‖ ^ 2) ^ (-σ) := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp only [weightCoeff_apply, ↓reduceIte]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), ← Real.rpow_mul (by positivity)]
      ring_nf
    · intro j _ hji
      simp [weightCoeff_apply, hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [h_row, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Annulus decay bound for the squared Frobenius norm of `weightCoeff σ x` on
`R / 2 ≤ ‖x‖ ≤ R` (`R ≥ 1`). -/
theorem norm_sq_weightCoeff_le_on_annulus {n : ℕ} (σ : ℝ) {R : ℝ} (hR : 1 ≤ R)
    {x : EuclideanSpace ℝ (Fin n)} (hx_lo : R / 2 ≤ ‖x‖) (hx_hi : ‖x‖ ≤ R) :
    ‖weightCoeff σ x‖ ^ 2 ≤ (n : ℝ) * max ((4 : ℝ) ^ σ) ((2 : ℝ) ^ (-σ)) * R ^ (-2 * σ) := by
  rw [norm_sq_weightCoeff, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  have hR_pos : 0 < R := by linarith
  have hx_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  rcases le_or_gt 0 σ with hσ | hσ
  · have h_base : R ^ 2 / 4 ≤ 1 + ‖x‖ ^ 2 := by
      have h1 : (R / 2) ^ 2 ≤ ‖x‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg x]) hx_lo
      linarith
    have h_rpow : (1 + ‖x‖ ^ 2) ^ (-σ) ≤ (R ^ 2 / 4) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h_base (by linarith)
    have h_eq : (R ^ 2 / 4) ^ (-σ) = (4 : ℝ) ^ σ * R ^ (-2 * σ) := by
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
        div_inv_eq_mul, ← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
      ring_nf
    rw [h_eq] at h_rpow
    exact h_rpow.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have h_base : 1 + ‖x‖ ^ 2 ≤ 2 * R ^ 2 := by
      have h1 : ‖x‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hx_hi
      have h2 : (1 : ℝ) ≤ R ^ 2 := by nlinarith
      linarith
    have h_rpow : (1 + ‖x‖ ^ 2) ^ (-σ) ≤ (2 * R ^ 2) ^ (-σ) :=
      Real.rpow_le_rpow hx_pos.le h_base (by linarith)
    have h_eq : (2 * R ^ 2) ^ (-σ) = (2 : ℝ) ^ (-σ) * R ^ (-2 * σ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
      ring_nf
    rw [h_eq] at h_rpow
    exact h_rpow.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Smoothness (`C^∞`) of the diffusion coefficient matrix `weightCoeff σ`. -/
theorem contDiff_weightCoeff {n : ℕ} (σ : ℝ) :
    ContDiff ℝ ∞ (weightCoeff (n := n) σ) := by
  have h_base : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ) + ‖x‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have h_rpow : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖ ^ 2) ^ (-σ / 2)) :=
    ContDiff.rpow_const_of_ne h_base fun _ ↦ by positivity
  exact ContDiff.smul h_rpow contDiff_const

/-- Radial power function `x ↦ (1 + ‖x‖ ^ 2) ^ β` on `EuclideanSpace ℝ (Fin n)`. -/
def radialPow {n : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ β

theorem radialPow_def {n : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    radialPow β x = (1 + ‖x‖ ^ 2) ^ β := rfl

@[simp]
theorem radialPow_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : radialPow 0 x = 1 := by
  simp [radialPow]

/-- Positivity of `radialPow β x` everywhere on `EuclideanSpace ℝ (Fin n)`. -/
theorem radialPow_pos {n : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 < radialPow β x :=
  Real.rpow_pos_of_pos (by positivity) β

/-- Smoothness (`C^∞`) of the radial power function `radialPow β`. -/
theorem contDiff_radialPow {n : ℕ} (β : ℝ) :
    ContDiff ℝ ∞ (radialPow (n := n) β) :=
  ContDiff.rpow_const_of_ne (contDiff_const.add (contDiff_norm_sq ℝ)) fun _ ↦ by positivity

private lemma hasFDerivAt_radialPow {n : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (radialPow β)
      ((1 + ‖x‖ ^ 2) ^ (β - 1) • ((2 * β) • innerSL ℝ x)) x := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).rpow_const (p := β)
    (Or.inl (by positivity))
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖y‖ ^ 2) ^ β) _ x
  convert h using 1
  ext v
  simp [nsmul_eq_mul]
  ring

/-- Directional derivative of `radialPow β` along the `i`-th standard basis vector. -/
theorem fderiv_radialPow_single {n : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fderiv ℝ (radialPow β) x (EuclideanSpace.single i 1) =
      2 * β * (1 + ‖x‖ ^ 2) ^ (β - 1) * x i := by
  rw [(hasFDerivAt_radialPow β x).fderiv]
  simp [EuclideanSpace.inner_single_right]
  ring_nf

/-- Divergence-form weighted elliptic operator
`L_σ u(x) = ∑ i, ∂_i ((1 + ‖x‖ ^ 2) ^ (-σ / 2) ∂_i u(x))` on `EuclideanSpace ℝ (Fin n)`. -/
def weightedLaplacian {n : ℕ} (σ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n,
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖y‖ ^ 2) ^ (-σ / 2) * fderiv ℝ u y (EuclideanSpace.single i 1))
      x (EuclideanSpace.single i 1)

theorem weightedLaplacian_def {n : ℕ} (σ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    weightedLaplacian σ u x =
      ∑ i : Fin n,
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
          (1 + ‖y‖ ^ 2) ^ (-σ / 2) * fderiv ℝ u y (EuclideanSpace.single i 1))
          x (EuclideanSpace.single i 1) :=
  rfl

/-- Equivalence between `weightedLaplacian σ u x` and the full double sum over `weightCoeff σ`. -/
theorem weightedLaplacian_eq_matrix_sum {n : ℕ} (σ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    weightedLaplacian σ u x =
      ∑ i : Fin n, ∑ j : Fin n,
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
          weightCoeff σ y i j * fderiv ℝ u y (EuclideanSpace.single i 1))
          x (EuclideanSpace.single j 1) := by
  rw [weightedLaplacian_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp only [weightCoeff_apply, ↓reduceIte]
  · intro j _ hji
    simp only [weightCoeff_apply, hji.symm, ↓reduceIte, zero_mul]
    simp
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma differentiableAt_weight_mul_fderiv {n : ℕ} (σ : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖y‖ ^ 2) ^ (-σ / 2) * fderiv ℝ u y (EuclideanSpace.single i 1)) x := by
  have hw : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖y‖ ^ 2) ^ (-σ / 2)) x :=
    ((contDiff_radialPow (-σ / 2)).contDiffAt.differentiableAt (by simp)).comp x differentiableAt_id
  have hdf : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ u y (EuclideanSpace.single i 1)) x := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
    exact (h1.contDiffAt.differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (EuclideanSpace.single i (1 : ℝ)))
  exact hw.mul hdf

/-- Additivity of `weightedLaplacian σ` on `C²` functions. -/
theorem weightedLaplacian_add {n : ℕ} (σ : ℝ) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin n)) :
    weightedLaplacian σ (fun y ↦ u y + v y) x =
      weightedLaplacian σ u x + weightedLaplacian σ v x := by
  simp only [weightedLaplacian_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let f₁ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ (1 + ‖y‖ ^ 2) ^ (-σ / 2) * fderiv ℝ u y (EuclideanSpace.single i 1)
  let f₂ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ (1 + ‖y‖ ^ 2) ^ (-σ / 2) * fderiv ℝ v y (EuclideanSpace.single i 1)
  have h_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖y‖ ^ 2) ^ (-σ / 2) * fderiv ℝ (fun z ↦ u z + v z) y (EuclideanSpace.single i 1)) =
      f₁ + f₂ := by
    ext y
    have h_add : fderiv ℝ (u + v) y = fderiv ℝ u y + fderiv ℝ v y :=
      fderiv_add (hu.contDiffAt.differentiableAt (by norm_num))
        (hv.contDiffAt.differentiableAt (by norm_num))
    change (1 + ‖y‖ ^ 2) ^ (-σ / 2) * fderiv ℝ (u + v) y (EuclideanSpace.single i 1) = f₁ y + f₂ y
    rw [h_add, add_apply]
    simp only [f₁, f₂, mul_add]
  rw [h_eq, fderiv_add (differentiableAt_weight_mul_fderiv σ hu x i)
    (differentiableAt_weight_mul_fderiv σ hv x i), add_apply]

/-- Scalar homogeneity of `weightedLaplacian σ` on `C²` functions. -/
theorem weightedLaplacian_const_mul {n : ℕ} (σ c : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin n)) :
    weightedLaplacian σ (fun y ↦ c * u y) x = c * weightedLaplacian σ u x := by
  simp only [weightedLaplacian_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖y‖ ^ 2) ^ (-σ / 2) * fderiv ℝ (fun z ↦ c * u z) y (EuclideanSpace.single i 1)) =
      fun y ↦ c * ((1 + ‖y‖ ^ 2) ^ (-σ / 2) * fderiv ℝ u y (EuclideanSpace.single i 1)) := by
    ext y
    have h_smul : fderiv ℝ (fun z ↦ c * u z) y = c • fderiv ℝ u y :=
      fderiv_const_mul (hu.contDiffAt.differentiableAt (by norm_num)) c
    rw [h_smul, smul_apply, smul_eq_mul]
    ring
  rw [h_eq, fderiv_const_mul (differentiableAt_weight_mul_fderiv σ hu x i) c,
    smul_apply, smul_eq_mul]

/-- Exact divergence identity for `L_σ(radialPow β)` on `EuclideanSpace ℝ (Fin n)`. -/
theorem sum_fderiv_weightCoeff_mul_fderiv_radialPow
    (n : ℕ) (σ β : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖y‖ ^ 2) ^ (-σ / 2) *
        fderiv ℝ (radialPow β) y (EuclideanSpace.single i 1))
      x (EuclideanSpace.single i 1) =
    2 * β * (1 + ‖x‖ ^ 2) ^ (β - σ / 2 - 2) *
      (((n : ℝ) - σ + 2 * β - 2) * (1 + ‖x‖ ^ 2) + (σ - 2 * β + 2)) := by
  set γ : ℝ := β - σ / 2 - 1
  have h_term : ∀ i : Fin n,
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
        (1 + ‖y‖ ^ 2) ^ (-σ / 2) * fderiv ℝ (radialPow β) y (EuclideanSpace.single i 1))
        x (EuclideanSpace.single i 1) =
      2 * β * (2 * γ * (1 + ‖x‖ ^ 2) ^ (γ - 1) * x i ^ 2 + (1 + ‖x‖ ^ 2) ^ γ) := by
    intro i
    let coord : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i 1)
    have hcoord_apply : ∀ y : EuclideanSpace ℝ (Fin n), coord y = y i := fun y ↦ by
      simp [coord, EuclideanSpace.inner_single_left]
    have h_fn : (fun y : EuclideanSpace ℝ (Fin n) ↦
        (1 + ‖y‖ ^ 2) ^ (-σ / 2) * fderiv ℝ (radialPow β) y (EuclideanSpace.single i 1)) =
        fun y ↦ (2 * β) * (radialPow γ y * coord y) := by
      ext y
      rw [fderiv_radialPow_single, hcoord_apply, radialPow_def]
      have h_pow : (1 + ‖y‖ ^ 2) ^ (-σ / 2) * (1 + ‖y‖ ^ 2) ^ (β - 1) =
          (1 + ‖y‖ ^ 2) ^ γ := by
        rw [← Real.rpow_add (by positivity)]
        simp only [γ]
        ring_nf
      calc (1 + ‖y‖ ^ 2) ^ (-σ / 2) * (2 * β * (1 + ‖y‖ ^ 2) ^ (β - 1) * y i)
          = 2 * β * ((1 + ‖y‖ ^ 2) ^ (-σ / 2) * (1 + ‖y‖ ^ 2) ^ (β - 1) * y i) := by ring
        _ = 2 * β * ((1 + ‖y‖ ^ 2) ^ γ * y i) := by rw [h_pow]
    have h_mul : HasFDerivAt (fun y ↦ radialPow γ y * coord y)
        (radialPow γ x • coord + coord x •
          ((1 + ‖x‖ ^ 2) ^ (γ - 1) • ((2 * γ) • innerSL ℝ x))) x :=
      (hasFDerivAt_radialPow γ x).mul coord.hasFDerivAt
    have h_scaled := h_mul.const_mul (2 * β)
    rw [h_fn, h_scaled.fderiv]
    simp [hcoord_apply, EuclideanSpace.inner_single_right, radialPow_def]
    ring_nf
  simp_rw [h_term, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_norm_sq : ∑ i : Fin n, x i ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [h_norm_sq]
  have hx_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have h_pow_gamma : (1 + ‖x‖ ^ 2) ^ γ = (1 + ‖x‖ ^ 2) ^ (γ - 1) * (1 + ‖x‖ ^ 2) := by
    rw [← Real.rpow_add_one hx_pos.ne', sub_add_cancel]
  have h_pow_exp : (1 + ‖x‖ ^ 2) ^ (γ - 1) = (1 + ‖x‖ ^ 2) ^ (β - σ / 2 - 2) := by
    simp only [γ]
    ring_nf
  rw [h_pow_gamma, h_pow_exp]
  simp only [γ]
  ring

/-- Operator form of the radial power divergence identity. -/
theorem weightedLaplacian_radialPow (n : ℕ) (σ β : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    weightedLaplacian σ (radialPow β) x =
      2 * β * (1 + ‖x‖ ^ 2) ^ (β - σ / 2 - 2) *
        (((n : ℝ) - σ + 2 * β - 2) * (1 + ‖x‖ ^ 2) + (σ - 2 * β + 2)) :=
  sum_fderiv_weightCoeff_mul_fderiv_radialPow n σ β x

private lemma weightedLaplacian_radialPow_neg_le {n : ℕ} {σ μ : ℝ}
    (hμ_pos : 0 < μ) (h_inner : 0 ≤ σ + 2 * μ + 2)
    (x : EuclideanSpace ℝ (Fin n)) :
    weightedLaplacian σ (radialPow (-μ)) x ≤
      -2 * μ * ((n : ℝ) - σ - 2 * μ - 2) * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 1) := by
  rw [weightedLaplacian_radialPow]
  have hx_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have h_split : (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 2) *
      (((n : ℝ) - σ + 2 * (-μ) - 2) * (1 + ‖x‖ ^ 2) + (σ - 2 * (-μ) + 2)) =
      ((n : ℝ) - σ - 2 * μ - 2) * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 1) +
        (σ + 2 * μ + 2) * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 2) := by
    have h_p1 : (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 2) * (1 + ‖x‖ ^ 2) =
        (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 1) := by
      rw [← Real.rpow_add_one hx_pos.ne']
      ring_nf
    calc (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 2) *
          (((n : ℝ) - σ + 2 * (-μ) - 2) * (1 + ‖x‖ ^ 2) + (σ - 2 * (-μ) + 2))
        = ((n : ℝ) - σ - 2 * μ - 2) * ((1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 2) * (1 + ‖x‖ ^ 2)) +
            (σ + 2 * μ + 2) * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 2) := by ring
      _ = _ := by rw [h_p1]
  rw [mul_assoc, h_split]
  have h_rem : 0 ≤ (σ + 2 * μ + 2) * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 2) :=
    mul_nonneg h_inner (Real.rpow_nonneg hx_pos.le _)
  nlinarith

private lemma add_rpow_sub_rpow_le {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hb : 0 ≤ b) : (a + b) ^ q - a ^ q ≤ q * a ^ (q - 1) * b := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  · have hab : a < a + b := lt_add_of_pos_right a hb_pos
    have h_cont : ContinuousOn (fun t : ℝ ↦ t ^ q) (Set.Icc a (a + b)) := fun t ht ↦
      (Real.continuousAt_rpow_const t q (Or.inl (ha.trans_le ht.1).ne')).continuousWithinAt
    have h_deriv : ∀ t ∈ Set.Ioo a (a + b), HasDerivAt (fun t : ℝ ↦ t ^ q) (q * t ^ (q - 1)) t :=
      fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans ht.1).ne')
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q)
      (fun t : ℝ ↦ q * t ^ (q - 1)) hab h_cont h_deriv
    have h_slope : (a + b) ^ q - a ^ q = q * c ^ (q - 1) * b := by
      have h_sub : (a + b) - a = b := by ring
      rw [h_sub] at hc_eq
      field_simp [hb_pos.ne'] at hc_eq ⊢
      linarith
    rw [h_slope]
    have h_pow : c ^ (q - 1) ≤ a ^ (q - 1) :=
      Real.rpow_le_rpow_of_nonpos ha hc.1.le (by linarith)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h_pow hq0.le) hb

/-- Pointwise differential inequality for Example 2 (`n ≥ 2`, `0 < q < 1`, `σ < n - 2`,
`0 < μ < (n - 2 - σ) / 2`): there exists `α > 0` such that
`L_σ(u)(x) + u(x)^q ≤ L_σ(v)(x) + v(x)^q` everywhere on `EuclideanSpace ℝ (Fin n)`. -/
theorem example2_ineq {n : ℕ} (hn : 2 ≤ n) {q σ μ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hμ0 : 0 < μ) (hμ1 : μ < ((n : ℝ) - 2 - σ) / 2) :
    ∃ α > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      weightedLaplacian σ
        (fun y ↦ α * radialPow ((2 + σ) / (2 * (1 - q))) y + radialPow (-μ) y) x +
        (α * radialPow ((2 + σ) / (2 * (1 - q))) x + radialPow (-μ) x) ^ q ≤
      weightedLaplacian σ
        (fun y ↦ α * radialPow ((2 + σ) / (2 * (1 - q))) y) x +
        (α * radialPow ((2 + σ) / (2 * (1 - q))) x) ^ q := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h_gap_pos : 0 < (n : ℝ) - σ - 2 * μ - 2 := by linarith
  set c₀ : ℝ := min ((n : ℝ) - σ - 2 * μ - 2) (n : ℝ)
  have hc₀_pos : 0 < c₀ := lt_min h_gap_pos hn_pos
  set C : ℝ := 2 * μ * c₀
  have hC_pos : 0 < C := mul_pos (mul_pos two_pos hμ0) hc₀_pos
  set γ : ℝ := (2 + σ) / (2 * (1 - q))
  have hq_sub_neg : q - 1 < 0 := sub_neg.mpr hq1
  set α : ℝ := (C / q) ^ (1 / (q - 1))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (div_pos hC_pos hq0) _
  refine ⟨α, hα_pos, fun x ↦ ?_⟩
  have h_lin : weightedLaplacian σ (fun y ↦ α * radialPow γ y + radialPow (-μ) y) x =
      weightedLaplacian σ (fun y ↦ α * radialPow γ y) x +
        weightedLaplacian σ (radialPow (-μ)) x :=
    weightedLaplacian_add σ
      ((contDiff_const.mul (contDiff_radialPow γ)).of_le (by norm_num))
      ((contDiff_radialPow (-μ)).of_le (by norm_num)) x
  rw [h_lin]
  have hx_ge_one : 1 ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg ‖x‖)
  have hx_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have h_bracket : c₀ * (1 + ‖x‖ ^ 2) ≤
      ((n : ℝ) - σ + 2 * (-μ) - 2) * (1 + ‖x‖ ^ 2) + (σ - 2 * (-μ) + 2) := by
    rcases le_or_gt 0 (σ + 2 * μ + 2) with h_sign | h_sign
    · have h1 : c₀ * (1 + ‖x‖ ^ 2) ≤ ((n : ℝ) - σ - 2 * μ - 2) * (1 + ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hx_pos.le
      linarith
    · have h1 : c₀ * (1 + ‖x‖ ^ 2) ≤ (n : ℝ) * (1 + ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hx_pos.le
      have h2 : 0 ≤ -(σ + 2 * μ + 2) * ((1 + ‖x‖ ^ 2) - 1) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr hx_ge_one)
      linarith
  have h_lap_neg : weightedLaplacian σ (radialPow (-μ)) x ≤
      -C * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 1) := by
    rw [weightedLaplacian_radialPow]
    have h_p1 : (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 2) * (1 + ‖x‖ ^ 2) =
        (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 1) := by
      rw [← Real.rpow_add_one hx_pos.ne']
      ring_nf
    have h_mul : 2 * (-μ) * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 2) *
        (((n : ℝ) - σ + 2 * (-μ) - 2) * (1 + ‖x‖ ^ 2) + (σ - 2 * (-μ) + 2)) ≤
        2 * (-μ) * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 2) * (c₀ * (1 + ‖x‖ ^ 2)) :=
      mul_le_mul_of_nonpos_left h_bracket
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hx_pos.le _))
    calc 2 * (-μ) * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 2) *
          (((n : ℝ) - σ + 2 * (-μ) - 2) * (1 + ‖x‖ ^ 2) + (σ - 2 * (-μ) + 2))
        ≤ 2 * (-μ) * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 2) * (c₀ * (1 + ‖x‖ ^ 2)) := h_mul
      _ = -C * ((1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 2) * (1 + ‖x‖ ^ 2)) := by
          simp only [C]; ring
      _ = -C * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 1) := by rw [h_p1]
  have h_rpow_diff : (α * radialPow γ x + radialPow (-μ) x) ^ q -
      (α * radialPow γ x) ^ q ≤ C * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 1) := by
    have ha_pos : 0 < α * radialPow γ x := mul_pos hα_pos (radialPow_pos γ x)
    have hb_nonneg : 0 ≤ radialPow (-μ) x := (radialPow_pos (-μ) x).le
    have h_mvt := add_rpow_sub_rpow_le hq0 hq1 ha_pos hb_nonneg
    have h_αq : α ^ (q - 1) = C / q := by
      rw [← Real.rpow_mul (div_pos hC_pos hq0).le,
        one_div_mul_cancel hq_sub_neg.ne, Real.rpow_one]
    have h_exp : γ * (q - 1) + (-μ) = -μ - σ / 2 - 1 := by
      have h1mq : 1 - q ≠ 0 := by linarith
      simp only [γ]
      field_simp [h1mq]
      ring
    have h_pow_eq : (α * radialPow γ x) ^ (q - 1) * radialPow (-μ) x =
        (C / q) * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 1) := by
      rw [Real.mul_rpow hα_pos.le (radialPow_pos γ x).le, h_αq, radialPow_def, radialPow_def,
        ← Real.rpow_mul hx_pos.le, mul_assoc, ← Real.rpow_add hx_pos, h_exp]
    calc (α * radialPow γ x + radialPow (-μ) x) ^ q - (α * radialPow γ x) ^ q
        ≤ q * ((α * radialPow γ x) ^ (q - 1) * radialPow (-μ) x) := by
          simpa only [mul_assoc] using h_mvt
      _ = q * ((C / q) * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 1)) := by rw [h_pow_eq]
      _ = C * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 1) := by
          field_simp [hq0.ne']
  linarith

private lemma alpha_pow_solution_le_zero {n : ℕ} {q σ μ : ℝ}
    (hq : 1 < q) (hμ_pos : 0 < μ) (h_inner : 0 ≤ σ + 2 * μ + 2)
    (h_gap : 0 < (n : ℝ) - σ - 2 * μ - 2) (h_exp : -q * μ ≤ -μ - σ / 2 - 1) :
    ∃ α > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      weightedLaplacian σ (fun y ↦ α * radialPow (-μ) y) x +
        (α * radialPow (-μ) x) ^ q ≤ 0 := by
  set C : ℝ := 2 * μ * ((n : ℝ) - σ - 2 * μ - 2)
  have hC_pos : 0 < C := mul_pos (mul_pos two_pos hμ_pos) h_gap
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
  set α : ℝ := C ^ (1 / (q - 1))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hC_pos _
  refine ⟨α, hα_pos, fun x ↦ ?_⟩
  rw [weightedLaplacian_const_mul σ α ((contDiff_radialPow (-μ)).of_le (by norm_num)) x]
  have hx_ge_one : 1 ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg ‖x‖)
  have hx_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have h_lap : α * weightedLaplacian σ (radialPow (-μ)) x ≤
      -α * C * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 1) := by
    have h1 := mul_le_mul_of_nonneg_left
      (weightedLaplacian_radialPow_neg_le hμ_pos h_inner x) hα_pos.le
    simpa only [C, neg_mul, mul_neg, mul_assoc] using h1
  have h_αq : α ^ q = α * C := by
    have h_sub : α ^ (q - 1) = C := by
      rw [← Real.rpow_mul hC_pos.le, one_div_mul_cancel hq1_pos.ne', Real.rpow_one]
    rw [show q = (q - 1) + 1 by ring, Real.rpow_add_one hα_pos.ne', h_sub, mul_comm]
  have h_rpow : (1 + ‖x‖ ^ 2) ^ (-q * μ) ≤ (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 1) :=
    Real.rpow_le_rpow_of_exponent_le hx_ge_one h_exp
  have h_term2 : (α * radialPow (-μ) x) ^ q ≤ α * C * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 1) := by
    rw [radialPow_def, Real.mul_rpow hα_pos.le (Real.rpow_nonneg hx_pos.le _), h_αq,
      ← Real.rpow_mul hx_pos.le, show -μ * q = -q * μ by ring]
    exact mul_le_mul_of_nonneg_left h_rpow (mul_pos hα_pos hC_pos).le
  linarith

/-- Pointwise differential inequality for Example 4 (`1 < q`, `σ ≤ -2`,
`-(σ + 2) / 2 < μ < (n - σ - 2) / 2`): there exists `α > 0` such that
`L_σ(u)(x) + u(x)^q ≤ 0` everywhere on `EuclideanSpace ℝ (Fin n)`. -/
theorem example4_ineq {n : ℕ} {q σ μ : ℝ}
    (hq : 1 < q) (hσ : σ ≤ -2)
    (hμ1 : -(σ + 2) / 2 < μ) (hμ2 : μ < ((n : ℝ) - σ - 2) / 2) :
    ∃ α > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      weightedLaplacian σ (fun y ↦ α * radialPow (-μ) y) x +
        (α * radialPow (-μ) x) ^ q ≤ 0 := by
  have hμ_pos : 0 < μ := by linarith
  have h_inner : 0 ≤ σ + 2 * μ + 2 := by linarith
  have h_gap : 0 < (n : ℝ) - σ - 2 * μ - 2 := by linarith
  have h_exp : -q * μ ≤ -μ - σ / 2 - 1 := by
    have hqμ : μ ≤ q * μ := le_mul_of_one_le_left hμ_pos.le hq.le
    linarith
  exact alpha_pow_solution_le_zero hq hμ_pos h_inner h_gap h_exp

/-- Pointwise differential inequality for Example 5 (`1 < q`, `n - 2 > σ > -2`,
`q > n / (n - σ - 2)`, `(σ + 2) / (2 * (q - 1)) ≤ μ < (n - 2 - σ) / 2`): there exists
`α > 0` such that `L_σ(u)(x) + u(x)^q ≤ 0` everywhere on `EuclideanSpace ℝ (Fin n)`. -/
theorem example5_ineq {n : ℕ} {q σ μ : ℝ}
    (hq : 1 < q) (hσ1 : -2 < σ)
    (hμ1 : (σ + 2) / (2 * (q - 1)) ≤ μ) (hμ2 : μ < ((n : ℝ) - 2 - σ) / 2) :
    ∃ α > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      weightedLaplacian σ (fun y ↦ α * radialPow (-μ) y) x +
        (α * radialPow (-μ) x) ^ q ≤ 0 := by
  have hσ_pos : 0 < σ + 2 := by linarith
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
  have hμ_pos : 0 < μ := by
    have h_pos : 0 < (σ + 2) / (2 * (q - 1)) := by positivity
    exact h_pos.trans_le hμ1
  have h_inner : 0 ≤ σ + 2 * μ + 2 := by linarith
  have h_gap : 0 < (n : ℝ) - σ - 2 * μ - 2 := by linarith
  have h_mul : σ + 2 ≤ μ * (2 * (q - 1)) := (div_le_iff₀ (by positivity)).mp hμ1
  have h_exp : -q * μ ≤ -μ - σ / 2 - 1 := by linarith
  exact alpha_pow_solution_le_zero hq hμ_pos h_inner h_gap h_exp

/-- Pointwise differential inequality for Example 7 (`q = 1`), first branch
(`σ ≤ -2 - 1 / n`, `1 / (2 * n) ≤ μ ≤ -(σ + 2) / 2`). -/
theorem example7_ineq_branch1 {n : ℕ} (hn : 2 ≤ n) {σ μ : ℝ}
    (hσ : σ ≤ -2 - 1 / (n : ℝ))
    (hμ1 : 1 / (2 * (n : ℝ)) ≤ μ) (hμ2 : μ ≤ -(σ + 2) / 2) :
    ∀ x : EuclideanSpace ℝ (Fin n),
      weightedLaplacian σ (radialPow (-μ)) x + radialPow (-μ) x ≤ 0 := by
  intro x
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (2 * (n : ℝ))) hμ1
  have h2nμ : 1 ≤ 2 * (n : ℝ) * μ := by
    rw [div_le_iff₀ (by positivity)] at hμ1
    linarith
  have h_inner_nonpos : σ + 2 * μ + 2 ≤ 0 := by linarith
  have hσ2 : σ ≤ -2 := by
    have h1n : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith only [hσ, h1n]
  rw [weightedLaplacian_radialPow, radialPow_def]
  have hx_ge_one : 1 ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg ‖x‖)
  have hx_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have h_bracket : (n : ℝ) * (1 + ‖x‖ ^ 2) ≤
      ((n : ℝ) - σ + 2 * (-μ) - 2) * (1 + ‖x‖ ^ 2) + (σ - 2 * (-μ) + 2) := by
    have h_rem : 0 ≤ -(σ + 2 * μ + 2) * ((1 + ‖x‖ ^ 2) - 1) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hx_ge_one)
    linarith
  have h_p1 : (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 2) * (1 + ‖x‖ ^ 2) =
      (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 1) := by
    rw [← Real.rpow_add_one hx_pos.ne']
    ring_nf
  have h_lap : 2 * (-μ) * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 2) *
      (((n : ℝ) - σ + 2 * (-μ) - 2) * (1 + ‖x‖ ^ 2) + (σ - 2 * (-μ) + 2)) ≤
      -((2 * (n : ℝ) * μ) * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 1)) := by
    have h_mul := mul_le_mul_of_nonpos_left h_bracket
      (mul_nonpos_of_nonpos_of_nonneg (by linarith : 2 * (-μ) ≤ 0)
        (Real.rpow_nonneg hx_pos.le (-μ - σ / 2 - 2)))
    calc 2 * (-μ) * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 2) *
          (((n : ℝ) - σ + 2 * (-μ) - 2) * (1 + ‖x‖ ^ 2) + (σ - 2 * (-μ) + 2))
        ≤ 2 * (-μ) * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 2) * ((n : ℝ) * (1 + ‖x‖ ^ 2)) := h_mul
      _ = -((2 * (n : ℝ) * μ) *
            ((1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 2) * (1 + ‖x‖ ^ 2))) := by ring
      _ = -((2 * (n : ℝ) * μ) * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 1)) := by rw [h_p1]
  have h_rpow_ge : (1 + ‖x‖ ^ 2) ^ (-μ) ≤ (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 1) :=
    Real.rpow_le_rpow_of_exponent_le hx_ge_one (by linarith)
  have h_prod : (1 + ‖x‖ ^ 2) ^ (-μ) ≤
      (2 * (n : ℝ) * μ) * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 1) :=
    h_rpow_ge.trans (le_mul_of_one_le_left (Real.rpow_nonneg hx_pos.le (-μ - σ / 2 - 1)) h2nμ)
  linarith

/-- Pointwise differential inequality for Example 7 (`q = 1`), second branch
(`-2 - 1 / n < σ ≤ -2` and `μ` between the quadratic roots). -/
theorem example7_ineq_branch2 {n : ℕ} (hn : 2 ≤ n) {σ μ : ℝ}
    (hσ1 : -2 - 1 / (n : ℝ) < σ) (hσ2 : σ ≤ -2)
    (hμ1 : ((n : ℝ) - σ - 2 - Real.sqrt (((n : ℝ) - σ - 2) ^ 2 - 4)) / 4 ≤ μ)
    (hμ2 : μ ≤ ((n : ℝ) - σ - 2 + Real.sqrt (((n : ℝ) - σ - 2) ^ 2 - 4)) / 4) :
    ∀ x : EuclideanSpace ℝ (Fin n),
      weightedLaplacian σ (radialPow (-μ)) x + radialPow (-μ) x ≤ 0 := by
  intro x
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  set t : ℝ := -(σ + 2)
  have ht_nonneg : 0 ≤ t := by linarith
  have hnt_lt : (n : ℝ) * t < 1 := by
    have ht_lt : t < 1 / (n : ℝ) := by linarith
    rwa [lt_div_iff₀ hn_pos, mul_comm] at ht_lt
  have hnt_diff_pos : 0 < (n : ℝ) - t := by
    have h1 : t < 1 / (n : ℝ) := (lt_div_iff₀ hn_pos).mpr (by linarith)
    have h2 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hn_pos.le
    linarith
  have h_disc_lt : ((n : ℝ) + t) ^ 2 - 4 < ((n : ℝ) - t) ^ 2 := by nlinarith
  have h_sqrt_lt : Real.sqrt (((n : ℝ) + t) ^ 2 - 4) < (n : ℝ) - t :=
    Real.sqrt_lt' hnt_diff_pos |>.mpr h_disc_lt
  have hμ_gt : t / 2 < μ := by
    have h1 : ((n : ℝ) + t - Real.sqrt (((n : ℝ) + t) ^ 2 - 4)) / 4 ≤ μ := by
      simpa only [t, show (n : ℝ) - σ - 2 = (n : ℝ) + t by ring] using hμ1
    linarith
  have hμ_pos : 0 < μ := lt_of_le_of_lt (by positivity) hμ_gt
  have h_inner_nonneg : 0 ≤ σ + 2 * μ + 2 := by
    have h1 : t < 2 * μ := by linarith
    linarith
  have h_sq_le : (4 * μ - ((n : ℝ) + t)) ^ 2 ≤ ((n : ℝ) + t) ^ 2 - 4 := by
    set S : ℝ := Real.sqrt (((n : ℝ) + t) ^ 2 - 4)
    have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
    have h_abs : |4 * μ - ((n : ℝ) + t)| ≤ S := by
      have h1 : (n : ℝ) + t - S ≤ 4 * μ := by
        have : ((n : ℝ) + t - S) / 4 ≤ μ := by
          simpa only [S, t, show (n : ℝ) - σ - 2 = (n : ℝ) + t by ring] using hμ1
        linarith
      have h2 : 4 * μ ≤ (n : ℝ) + t + S := by
        have : μ ≤ ((n : ℝ) + t + S) / 4 := by
          simpa only [S, t, show (n : ℝ) - σ - 2 = (n : ℝ) + t by ring] using hμ2
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h_sq1 : (4 * μ - ((n : ℝ) + t)) ^ 2 ≤ S ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (4 * μ - ((n : ℝ) + t))]) h_abs
    have h_disc_nonneg : 0 ≤ ((n : ℝ) + t) ^ 2 - 4 := by nlinarith
    rwa [Real.sq_sqrt h_disc_nonneg] at h_sq1
  have h_quad_ge : 1 ≤ 2 * μ * ((n : ℝ) - σ - 2 * μ - 2) := by
    have h_eq : (n : ℝ) - σ - 2 * μ - 2 = (n : ℝ) + t - 2 * μ := by simp only [t]; ring
    rw [h_eq]
    nlinarith
  have h_lap := weightedLaplacian_radialPow_neg_le hμ_pos h_inner_nonneg x
  have hx_ge_one : 1 ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg ‖x‖)
  have hx_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have h_rpow_ge : (1 + ‖x‖ ^ 2) ^ (-μ) ≤ (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 1) :=
    Real.rpow_le_rpow_of_exponent_le hx_ge_one (by linarith)
  have h_prod : (1 + ‖x‖ ^ 2) ^ (-μ) ≤
      2 * μ * ((n : ℝ) - σ - 2 * μ - 2) * (1 + ‖x‖ ^ 2) ^ (-μ - σ / 2 - 1) :=
    h_rpow_ge.trans (le_mul_of_one_le_left (Real.rpow_nonneg hx_pos.le _) h_quad_ge)
  rw [radialPow_def]
  linarith

/-- Unified pointwise differential inequality for Example 7 (`q = 1`, `σ ≤ -2`). -/
theorem example7_ineq {n : ℕ} (hn : 2 ≤ n) {σ μ : ℝ} (hσ : σ ≤ -2)
    (hμ : (σ ≤ -2 - 1 / (n : ℝ) ∧ 1 / (2 * (n : ℝ)) ≤ μ ∧ μ ≤ -(σ + 2) / 2) ∨
      (-2 - 1 / (n : ℝ) < σ ∧
        ((n : ℝ) - σ - 2 - Real.sqrt (((n : ℝ) - σ - 2) ^ 2 - 4)) / 4 ≤ μ ∧
        μ ≤ ((n : ℝ) - σ - 2 + Real.sqrt (((n : ℝ) - σ - 2) ^ 2 - 4)) / 4)) :
    ∀ x : EuclideanSpace ℝ (Fin n),
      weightedLaplacian σ (radialPow (-μ)) x + radialPow (-μ) x ≤ 0 := by
  rcases hμ with ⟨hσ1, hμ1, hμ2⟩ | ⟨hσ1, hμ1, hμ2⟩
  · exact example7_ineq_branch1 hn hσ1 hμ1 hμ2
  · exact example7_ineq_branch2 hn hσ1 hσ hμ1 hμ2

end Papers.arxiv_2106_08866
