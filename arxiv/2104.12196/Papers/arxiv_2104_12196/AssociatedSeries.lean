module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Labib Haddad, "Des crit\`eres de
   transcendance inspir\'es par un texte de kolberg dat\'e de 1962. II", arXiv:2104.12196,
   https://arxiv.org/abs/2104.12196. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertWSeries
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Papers.arxiv_2104_12196.AssociatedSeq

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Complex Cayley Tree Series, Kolberg Domain, and Analytic Associated-Series Bridge

This module formalizes the analytic theory of associated power series for Labib Haddad's
`arXiv:2104.12196` (`main.tex`, lines 195–213 and 227–288):

1. **Complex Cayley tree function**: $T(x) = \sum_{m=1}^{\infty} \frac{m^{m-1}}{m!} x^m$
   convergent and analytic on the open disk $|x| < e^{-1}$, satisfying $\|T(x)\| < 1$,
   $T(x) e^{-T(x)} = x$, $x T'(x) = T(x) / (1 - T(x))$, and $T(x) = 0 \iff x = 0$.
2. **Kolberg domain and branch inversion**: the open star-convex preconnected domain
   `kolbergDomain` $= \{t \in \mathbb{C} : \|t\| < 1,\ \|t e^{-t}\| < e^{-1}\}$, satisfying
   $T(t e^{-t}) = t$ on `kolbergDomain` and $(t e^{-t})^y = t^y e^{-y t}$ for $\|t\| < 1$.
3. **Analytic associated-series theorem**: equating
   $\sum_{n=0}^{\infty} u_n \frac{(t e^{-t})^n}{n!} = G(t)$ on `kolbergDomain` and
   $\sum_{n=0}^{\infty} u_n \frac{x^n}{n!} = G(T(x))$ for $\|x\| < e^{-1}$.

## Main declarations

* `Papers.arxiv_2104_12196.treeSeriesTerm`, `Papers.arxiv_2104_12196.treeSeries`:
  complex Cayley tree series on $\|x\| < e^{-1}$.
* `Papers.arxiv_2104_12196.norm_treeSeries_lt_one`,
  `Papers.arxiv_2104_12196.analyticOnNhd_treeSeries`,
  `Papers.arxiv_2104_12196.treeSeries_mul_exp_neg`,
  `Papers.arxiv_2104_12196.treeSeries_eq_zero_iff`,
  `Papers.arxiv_2104_12196.hasDerivAt_treeSeries`,
  `Papers.arxiv_2104_12196.mul_deriv_treeSeries`: analyticity, functional equation, and
  differential equation of $T(x)$ on $\|x\| < e^{-1}$.
* `Papers.arxiv_2104_12196.kolbergDomain`, `Papers.arxiv_2104_12196.isOpen_kolbergDomain`,
  `Papers.arxiv_2104_12196.starConvex_kolbergDomain`,
  `Papers.arxiv_2104_12196.isPreconnected_kolbergDomain`,
  `Papers.arxiv_2104_12196.treeSeries_mem_kolbergDomain`,
  `Papers.arxiv_2104_12196.treeSeries_mul_exp_neg_eq_self`,
  `Papers.arxiv_2104_12196.cpow_mul_exp_neg`: domain geometry, left inverse $T(t e^{-t}) = t$,
  and complex-power branch identity $(t e^{-t})^y = t^y e^{-y t}$.
* `Papers.arxiv_2104_12196.analyticOnNhd_tsum_of_summable_norm`,
  `Papers.arxiv_2104_12196.summable_egf_div_factorial`,
  `Papers.arxiv_2104_12196.analyticOnNhd_tsum_egf`,
  `Papers.arxiv_2104_12196.tsum_egf_mul_exp_neg_eq_of_associated`,
  `Papers.arxiv_2104_12196.tsum_egf_eq_apply_treeSeries`,
  `Papers.arxiv_2104_12196.tsum_egf_treeSeries_witness`: analytic associated-series bridge and
  Cayley tree witness.

## Source correspondence

* `main.tex`, Section *La notion de série associée*
  (lines 195–213) and Section *Les quatuors* (lines 227–234):
  `treeSeries`, `kolbergDomain`, `treeSeries_mul_exp_neg`, `treeSeries_mul_exp_neg_eq_self`,
  `cpow_mul_exp_neg`, `mul_deriv_treeSeries`, `tsum_egf_mul_exp_neg_eq_of_associated`,
  `tsum_egf_eq_apply_treeSeries`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2104_12196

@[expose] public section

noncomputable section

open Finset Filter
open scoped Nat Topology

section ComplexTreeSeries

/-- The $m$-th term of the complex Cayley tree series: $0$ for $m = 0$ and
$\frac{m^{m-1}}{m!} x^m$ for $m \ge 1$. -/
def treeSeriesTerm (m : ℕ) (x : ℂ) : ℂ :=
  if m = 0 then 0 else ((m : ℂ) ^ (m - 1) / (m.factorial : ℂ)) * x ^ m

/-- Definitional unfolding of `treeSeriesTerm`. -/
theorem treeSeriesTerm_def (m : ℕ) (x : ℂ) :
    treeSeriesTerm m x =
      if m = 0 then 0 else ((m : ℂ) ^ (m - 1) / (m.factorial : ℂ)) * x ^ m := by rfl

/-- The complex Cayley tree function $T(x) = \sum_{m=1}^{\infty} \frac{m^{m-1}}{m!} x^m$,
convergent on the open disk $\|x\| < e^{-1}$. -/
def treeSeries (x : ℂ) : ℂ :=
  ∑' m : ℕ, treeSeriesTerm m x

/-- Definitional unfolding of `treeSeries`. -/
theorem treeSeries_def (x : ℂ) : treeSeries x = ∑' m : ℕ, treeSeriesTerm m x := by rfl

@[simp, grind =]
theorem treeSeriesTerm_zero (x : ℂ) : treeSeriesTerm 0 x = 0 := by
  simp [treeSeriesTerm_def]

@[simp, grind =]
theorem treeSeriesTerm_at_zero (m : ℕ) : treeSeriesTerm m 0 = 0 := by
  rw [treeSeriesTerm_def]
  split_ifs with hm
  · rfl
  · simp [hm]

theorem treeSeriesTerm_of_ne_zero {m : ℕ} (hm : m ≠ 0) (x : ℂ) :
    treeSeriesTerm m x = ((m : ℂ) ^ (m - 1) / (m.factorial : ℂ)) * x ^ m := by
  rw [treeSeriesTerm_def, ite_eq_right hm]

theorem treeSeriesTerm_succ (m : ℕ) (x : ℂ) :
    treeSeriesTerm (m + 1) x = (((m : ℂ) + 1) ^ m / ((m + 1).factorial : ℂ)) * x ^ (m + 1) := by
  rw [treeSeriesTerm_of_ne_zero (Nat.add_one_ne_zero m), Nat.add_sub_cancel]
  push_cast
  rfl

@[simp, grind =]
theorem treeSeries_zero : treeSeries 0 = 0 := by
  simp [treeSeries_def]

/-- Norm identity relating `treeSeriesTerm` and `Real.treeSeriesTerm`. -/
theorem norm_treeSeriesTerm (m : ℕ) (x : ℂ) :
    ‖treeSeriesTerm m x‖ = Real.treeSeriesTerm m ‖x‖ := by
  cases m with
  | zero => simp
  | succ k =>
    rw [treeSeriesTerm_of_ne_zero (Nat.add_one_ne_zero k),
      Real.treeSeriesTerm_of_ne_zero (Nat.add_one_ne_zero k),
      norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast]

/-- Compatibility of `Real.treeSeriesTerm` with `treeSeriesTerm` under coercion `ℝ → ℂ`. -/
theorem ofReal_treeSeriesTerm (m : ℕ) (x : ℝ) :
    (Real.treeSeriesTerm m x : ℂ) = treeSeriesTerm m (x : ℂ) := by
  cases m with
  | zero => simp
  | succ k =>
    rw [Real.treeSeriesTerm_of_ne_zero (Nat.add_one_ne_zero k),
      treeSeriesTerm_of_ne_zero (Nat.add_one_ne_zero k)]
    push_cast
    rfl

/-- Compatibility of the real Cayley tree series with `treeSeries` under coercion `ℝ → ℂ`. -/
theorem ofReal_treeSeries (x : ℝ) :
    ((∑' m : ℕ, Real.treeSeriesTerm m x : ℝ) : ℂ) = treeSeries (x : ℂ) := by
  rw [Complex.ofReal_tsum, treeSeries_def]
  exact tsum_congr fun m ↦ ofReal_treeSeriesTerm m x

/-- Summability of `treeSeriesTerm m x` for `‖x‖ < Real.exp (-1)`. -/
theorem summable_treeSeriesTerm {x : ℂ} (hx : ‖x‖ < Real.exp (-1)) :
    Summable fun m : ℕ ↦ treeSeriesTerm m x := by
  refine Summable.of_norm ?_
  simp_rw [norm_treeSeriesTerm]
  exact Real.summable_treeSeriesTerm (by simpa [abs_of_nonneg (norm_nonneg x)] using hx)

/-- Strict unit-disk bound `‖treeSeries x‖ < 1` for `‖x‖ < Real.exp (-1)`. -/
theorem norm_treeSeries_lt_one {x : ℂ} (hx : ‖x‖ < Real.exp (-1)) :
    ‖treeSeries x‖ < 1 := by
  have hnorm : Summable fun m : ℕ ↦ ‖treeSeriesTerm m x‖ := by
    simp_rw [norm_treeSeriesTerm]
    exact Real.summable_treeSeriesTerm (by simpa [abs_of_nonneg (norm_nonneg x)] using hx)
  calc
    ‖treeSeries x‖ ≤ ∑' m : ℕ, ‖treeSeriesTerm m x‖ := norm_tsum_le_tsum_norm hnorm
    _ = ∑' m : ℕ, Real.treeSeriesTerm m ‖x‖ := tsum_congr fun m ↦ norm_treeSeriesTerm m x
    _ < 1 := Real.tsum_treeSeriesTerm_lt_one (by simpa [abs_of_nonneg (norm_nonneg x)] using hx)

/-- `treeSeries x ≠ 1` on the disk `‖x‖ < Real.exp (-1)`. -/
theorem treeSeries_ne_one {x : ℂ} (hx : ‖x‖ < Real.exp (-1)) :
    treeSeries x ≠ 1 := by
  intro h
  have hlt := norm_treeSeries_lt_one hx
  rw [h, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Analyticity on an open disk `Metric.ball 0 R` of any complex power series whose coefficients
`c : ℕ → ℂ` satisfy absolute summability `Summable (fun n ↦ ‖c n‖ * r ^ n)` for all
`0 ≤ r < R`. -/
theorem analyticOnNhd_tsum_of_summable_norm {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ∀ r : ℝ, 0 ≤ r → r < R → Summable fun n : ℕ ↦ ‖c n‖ * r ^ n) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n) (Metric.ball 0 R) := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : ENNReal.ofReal R ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_lt : (r : ℝ) < R := by
      rw [ENNReal.ofReal_eq_coe_nnreal hR.le, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at hr
      exact hr
    refine FormalMultilinearSeries.le_radius_of_summable_norm p ?_
    simpa [p, FormalMultilinearSeries.ofScalars_norm] using hc r r.coe_nonneg hr_lt
  have hp : HasFPowerSeriesOnBall p.sum p 0 p.radius :=
    p.hasFPowerSeriesOnBall (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hR) hrad)
  have hsub : Metric.ball (0 : ℂ) R ⊆ Metric.eball (0 : ℂ) p.radius := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hz) hrad
  have han : AnalyticOnNhd ℂ p.sum (Metric.ball 0 R) := hp.analyticOnNhd.mono hsub
  refine han.congr Metric.isOpen_ball fun z _ ↦ ?_
  rw [FormalMultilinearSeries.sum]
  exact tsum_congr fun n ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- Analyticity of `treeSeries` on the open disk `Metric.ball 0 (Real.exp (-1))`. -/
theorem analyticOnNhd_treeSeries :
    AnalyticOnNhd ℂ treeSeries (Metric.ball 0 (Real.exp (-1))) := by
  let c : ℕ → ℂ := fun m ↦ if m = 0 then 0 else (m : ℂ) ^ (m - 1) / (m.factorial : ℂ)
  have heq : (fun z : ℂ ↦ ∑' m : ℕ, c m * z ^ m) = treeSeries := by
    ext z
    rw [treeSeries_def]
    refine tsum_congr fun m ↦ ?_
    cases m with
    | zero => simp [c]
    | succ k => simp [c, treeSeriesTerm_of_ne_zero (Nat.add_one_ne_zero k)]
  rw [← heq]
  refine analyticOnNhd_tsum_of_summable_norm (Real.exp_pos (-1)) fun r hr0 hr ↦ ?_
  have hsum := Real.summable_treeSeriesTerm (x := r) (by simpa [abs_of_nonneg hr0] using hr)
  refine hsum.congr fun m ↦ ?_
  cases m with
  | zero => simp [c]
  | succ k =>
    rw [Real.treeSeriesTerm_of_ne_zero (Nat.add_one_ne_zero k)]
    simp only [c, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, norm_div, norm_pow,
      Complex.norm_natCast]

/-- Functional equation $T(x) e^{-T(x)} = x$ for `treeSeries` on
`‖x‖ < Real.exp (-1)`, obtained by analytic continuation from the real Cayley identity. -/
theorem treeSeries_mul_exp_neg {x : ℂ} (hx : ‖x‖ < Real.exp (-1)) :
    treeSeries x * Complex.exp (-treeSeries x) = x := by
  let f : ℂ → ℂ := fun z ↦ treeSeries z * Complex.exp (-treeSeries z)
  have hf : AnalyticOnNhd ℂ f (Metric.ball 0 (Real.exp (-1))) :=
    analyticOnNhd_treeSeries.mul analyticOnNhd_treeSeries.neg.cexp
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = z := by
    rw [Filter.frequently_iff]
    intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hs
    set r : ℝ := min (ε / 2) (Real.exp (-1) / 2)
    have hr0 : 0 < r := lt_min (half_pos hε) (half_pos (Real.exp_pos (-1)))
    have hr_lt : r < Real.exp (-1) := (min_le_right _ _).trans_lt (half_lt_self (Real.exp_pos (-1)))
    have hmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) ε ∩ ({(0 : ℂ)}ᶜ) := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
      · exact Set.mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr hr0.ne')
    refine ⟨(r : ℂ), hball hmem, ?_⟩
    have hreal := Real.tsum_treeSeriesTerm_mul_exp_neg (by rwa [abs_of_nonneg hr0.le])
    have hrealC := congrArg ((↑) : ℝ → ℂ) hreal
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, ofReal_treeSeries] at hrealC
    exact hrealC
  refine hf.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_id
    (convex_ball (0 : ℂ) (Real.exp (-1))).isPreconnected
    (Metric.mem_ball_self (Real.exp_pos (-1))) hfreq ?_
  rwa [Metric.mem_ball, dist_zero_right]

/-- Uniqueness at zero: `treeSeries x = 0 ↔ x = 0` for `‖x‖ < Real.exp (-1)`. -/
theorem treeSeries_eq_zero_iff {x : ℂ} (hx : ‖x‖ < Real.exp (-1)) :
    treeSeries x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [← treeSeries_mul_exp_neg hx, h, zero_mul]
  · rintro rfl
    exact treeSeries_zero

/-- Nonvanishing away from zero: `treeSeries x ≠ 0` when `x ≠ 0` and
`‖x‖ < Real.exp (-1)`. -/
theorem treeSeries_ne_zero {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ < Real.exp (-1)) :
    treeSeries x ≠ 0 :=
  (treeSeries_eq_zero_iff hx).not.mpr hx0

/-- Complex differentiability of `treeSeries` at every point of `Metric.ball 0 (Real.exp (-1))`. -/
theorem hasDerivAt_treeSeries {x : ℂ} (hx : ‖x‖ < Real.exp (-1)) :
    HasDerivAt treeSeries (deriv treeSeries x) x := by
  have hmem : x ∈ Metric.ball (0 : ℂ) (Real.exp (-1)) := by
    simpa [Metric.mem_ball, dist_zero_right] using hx
  exact (analyticOnNhd_treeSeries x hmem).differentiableAt.hasDerivAt

/-- Differential identity `(1 - T(x)) e^{-T(x)} T'(x) = 1` on `‖x‖ < Real.exp (-1)`. -/
theorem one_sub_treeSeries_mul_exp_neg_mul_deriv {x : ℂ} (hx : ‖x‖ < Real.exp (-1)) :
    (1 - treeSeries x) * Complex.exp (-treeSeries x) * deriv treeSeries x = 1 := by
  have hBall : ∀ᶠ z in 𝓝 x, treeSeries z * Complex.exp (-treeSeries z) = z := by
    have hxball : x ∈ Metric.ball (0 : ℂ) (Real.exp (-1)) := by
      simpa [Metric.mem_ball, dist_zero_right] using hx
    filter_upwards [Metric.isOpen_ball.mem_nhds hxball] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact treeSeries_mul_exp_neg hz
  have hT := hasDerivAt_treeSeries hx
  have hLHS : HasDerivAt (fun z ↦ treeSeries z * Complex.exp (-treeSeries z))
      (deriv treeSeries x * Complex.exp (-treeSeries x) +
        treeSeries x * (Complex.exp (-treeSeries x) * (-deriv treeSeries x))) x :=
    hT.mul (hT.neg.cexp)
  have hId : HasDerivAt (fun z : ℂ ↦ z)
      (deriv treeSeries x * Complex.exp (-treeSeries x) +
        treeSeries x * (Complex.exp (-treeSeries x) * (-deriv treeSeries x))) x :=
    hLHS.congr_of_eventuallyEq (hBall.mono fun _ hz ↦ hz.symm)
  have h1 : deriv treeSeries x * Complex.exp (-treeSeries x) +
      treeSeries x * (Complex.exp (-treeSeries x) * (-deriv treeSeries x)) = 1 := by
    simpa using hId.deriv.symm
  linear_combination h1

/-- `deriv treeSeries x ≠ 0` on `‖x‖ < Real.exp (-1)`. -/
theorem deriv_treeSeries_ne_zero {x : ℂ} (hx : ‖x‖ < Real.exp (-1)) :
    deriv treeSeries x ≠ 0 := by
  intro h0
  have h := one_sub_treeSeries_mul_exp_neg_mul_deriv hx
  rw [h0, mul_zero] at h
  exact zero_ne_one h

/-- Fundamental ODE of the complex Cayley tree function:
$x T'(x) = \frac{T(x)}{1 - T(x)}$ for $\|x\| < e^{-1}$. -/
theorem mul_deriv_treeSeries {x : ℂ} (hx : ‖x‖ < Real.exp (-1)) :
    x * deriv treeSeries x = treeSeries x / (1 - treeSeries x) := by
  have h1 : 1 - treeSeries x ≠ 0 := sub_ne_zero.mpr (treeSeries_ne_one hx).symm
  rw [eq_div_iff h1]
  have hid := one_sub_treeSeries_mul_exp_neg_mul_deriv hx
  have hfn := treeSeries_mul_exp_neg hx
  calc
    x * deriv treeSeries x * (1 - treeSeries x)
        = (treeSeries x * Complex.exp (-treeSeries x)) * deriv treeSeries x *
            (1 - treeSeries x) := by rw [hfn]
    _ = treeSeries x * ((1 - treeSeries x) * Complex.exp (-treeSeries x) *
            deriv treeSeries x) := by ring
    _ = treeSeries x := by rw [hid, mul_one]

end ComplexTreeSeries

section AnalyticAssociatedSeries

/-- The Kolberg domain $\{t \in \mathbb{C} : \|t\| < 1 \text{ and } \|t e^{-t}\| < e^{-1}\}$. -/
def kolbergDomain : Set ℂ :=
  {t : ℂ | ‖t‖ < 1 ∧ ‖t * Complex.exp (-t)‖ < Real.exp (-1)}

/-- Membership characterization for `kolbergDomain`. -/
@[simp]
theorem mem_kolbergDomain_iff {t : ℂ} :
    t ∈ kolbergDomain ↔ ‖t‖ < 1 ∧ ‖t * Complex.exp (-t)‖ < Real.exp (-1) := Iff.rfl

/-- Inclusion of `kolbergDomain` into the open unit disk `Metric.ball 0 1`. -/
theorem kolbergDomain_subset_ball_one : kolbergDomain ⊆ Metric.ball 0 1 := fun _ ht ↦
  Metric.mem_ball.mpr (by simpa [dist_zero_right] using ht.1)

/-- `kolbergDomain` is open in `ℂ`. -/
theorem isOpen_kolbergDomain : IsOpen kolbergDomain := by
  have h1 : IsOpen {t : ℂ | ‖t‖ < 1} := isOpen_lt continuous_norm continuous_const
  have h2 : IsOpen {t : ℂ | ‖t * Complex.exp (-t)‖ < Real.exp (-1)} :=
    isOpen_lt (continuous_id.mul (Complex.continuous_exp.comp continuous_neg)).norm continuous_const
  exact h1.inter h2

/-- `0` belongs to `kolbergDomain`. -/
theorem zero_mem_kolbergDomain : (0 : ℂ) ∈ kolbergDomain := by
  rw [mem_kolbergDomain_iff]
  simp only [norm_zero, zero_mul, zero_lt_one, Real.exp_pos, and_self]

/-- `kolbergDomain` is star-convex at `0` over `ℝ`. -/
theorem starConvex_kolbergDomain : StarConvex ℝ (0 : ℂ) kolbergDomain := by
  rw [starConvex_zero_iff]
  intro t ht b hb0 hb1
  rw [mem_kolbergDomain_iff, Complex.real_smul]
  refine ⟨?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb0]
    nlinarith [ht.1, norm_nonneg t]
  · have hre : t.re ≤ 1 :=
      (le_abs_self t.re).trans ((Complex.abs_re_le_norm t).trans ht.1.le)
    have hexp_b : b ≤ Real.exp (b - 1) := by
      linarith [Real.add_one_le_exp (b - 1)]
    have hexp_re : Real.exp ((1 - b) * t.re) ≤ Real.exp (1 - b) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hfactor : b * Real.exp ((1 - b) * t.re) ≤ 1 := by
      calc
        b * Real.exp ((1 - b) * t.re)
            ≤ Real.exp (b - 1) * Real.exp (1 - b) :=
              mul_le_mul hexp_b hexp_re (Real.exp_pos _).le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, show (b - 1) + (1 - b) = 0 by ring, Real.exp_zero]
    have hnorm_b :
        ‖(b : ℂ) * t * Complex.exp (-((b : ℂ) * t))‖ =
          ‖t * Complex.exp (-t)‖ * (b * Real.exp ((1 - b) * t.re)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb0, Complex.norm_exp,
        norm_mul, Complex.norm_exp]
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      calc
        b * ‖t‖ * Real.exp (-(b * t.re))
            = ‖t‖ * (b * (Real.exp (-t.re) * Real.exp ((1 - b) * t.re))) := by
              rw [← Real.exp_add, show -t.re + (1 - b) * t.re = -(b * t.re) by ring]
              ring
        _ = ‖t‖ * Real.exp (-t.re) * (b * Real.exp ((1 - b) * t.re)) := by ring
    rw [hnorm_b]
    exact (mul_le_mul_of_nonneg_left hfactor (norm_nonneg _)).trans_lt (by simpa using ht.2)

/-- `kolbergDomain` is preconnected. -/
theorem isPreconnected_kolbergDomain : IsPreconnected kolbergDomain :=
  (starConvex_kolbergDomain.isPathConnected zero_mem_kolbergDomain).isConnected.isPreconnected

/-- For `‖x‖ < Real.exp (-1)`, `treeSeries x` lies in `kolbergDomain`. -/
theorem treeSeries_mem_kolbergDomain {x : ℂ} (hx : ‖x‖ < Real.exp (-1)) :
    treeSeries x ∈ kolbergDomain :=
  ⟨norm_treeSeries_lt_one hx, by rwa [treeSeries_mul_exp_neg hx]⟩

/-- Left inverse identity on `kolbergDomain`: $T(t e^{-t}) = t$ for all
$t \in \mathrm{kolbergDomain}$. -/
theorem treeSeries_mul_exp_neg_eq_self {t : ℂ} (ht : t ∈ kolbergDomain) :
    treeSeries (t * Complex.exp (-t)) = t := by
  have hcomp :
      AnalyticOnNhd ℂ (fun z : ℂ ↦ treeSeries (z * Complex.exp (-z))) kolbergDomain := by
    intro z hz
    have hmap : z * Complex.exp (-z) ∈ Metric.ball (0 : ℂ) (Real.exp (-1)) := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hz.2
    have hinner : AnalyticAt ℂ (fun w : ℂ ↦ w * Complex.exp (-w)) z := by fun_prop
    exact AnalyticAt.comp (g := treeSeries) (f := fun w : ℂ ↦ w * Complex.exp (-w))
      (analyticOnNhd_treeSeries _ hmap) hinner
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), treeSeries (z * Complex.exp (-z)) = z := by
    rw [Filter.frequently_iff]
    intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hs
    set r : ℝ := min (ε / 2) (Real.exp (-2) / 2)
    have hr0 : 0 < r := lt_min (half_pos hε) (half_pos (Real.exp_pos (-2)))
    have hr_lt2 : r < Real.exp (-2) :=
      (min_le_right _ _).trans_lt (half_lt_self (Real.exp_pos (-2)))
    have hr_lt1 : r < 1 := by
      have he2 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      exact hr_lt2.trans he2
    have hmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) ε ∩ ({(0 : ℂ)}ᶜ) := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
      · exact Set.mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr hr0.ne')
    refine ⟨(r : ℂ), hball hmem, ?_⟩
    have hexp_abs : |r * Real.exp (-r)| < Real.exp (-1) := by
      have hpos : 0 ≤ r * Real.exp (-r) := mul_nonneg hr0.le (Real.exp_pos _).le
      rw [abs_of_nonneg hpos]
      have hexp_le : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have he21 : Real.exp (-2) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
      calc
        r * Real.exp (-r) ≤ r * 1 := mul_le_mul_of_nonneg_left hexp_le hr0.le
        _ = r := mul_one r
        _ < Real.exp (-2) := hr_lt2
        _ < Real.exp (-1) := he21
    have htree := congrArg ((↑) : ℝ → ℂ) (Real.tsum_treeSeriesTerm hexp_abs)
    rw [ofReal_treeSeries] at htree
    have hw : Real.lambertW (-(r * Real.exp (-r))) = -r := by
      rw [show -(r * Real.exp (-r)) = (-r) * Real.exp (-r) by ring]
      exact Real.lambertW_mul_exp_self (by linarith)
    rw [hw, neg_neg] at htree
    simpa [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg] using htree
  exact hcomp.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_id
    isPreconnected_kolbergDomain zero_mem_kolbergDomain hfreq ht

/-- Complex power branch law on the open unit disk: for every `t : ℂ` with `‖t‖ < 1` and every
`y : ℂ`, $(t e^{-t})^y = t^y e^{-y t}$. -/
theorem cpow_mul_exp_neg {t : ℂ} (ht : ‖t‖ < 1) (y : ℂ) :
    (t * Complex.exp (-t)) ^ y = t ^ y * Complex.exp (-y * t) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · have him_abs : |(-t).im| < Real.pi := by
      rw [Complex.neg_im, abs_neg]
      exact (Complex.abs_im_le_norm t).trans_lt (ht.trans (by linarith [Real.pi_gt_three]))
    have him_ioc : (-t).im ∈ Set.Ioc (-Real.pi) Real.pi := abs_lt.mp him_abs |>.imp id le_of_lt
    have hlog_exp : Complex.log (Complex.exp (-t)) = -t :=
      Complex.log_exp him_ioc.1 him_ioc.2
    have harg_exp : Complex.arg (Complex.exp (-t)) = -t.im := by
      rw [← Complex.log_im, hlog_exp, Complex.neg_im]
    have harg_sum : t.arg + Complex.arg (Complex.exp (-t)) = t.arg - ‖t‖ * Real.sin t.arg := by
      rw [harg_exp, Complex.norm_mul_sin_arg, sub_eq_add_neg]
    have hioc : t.arg + Complex.arg (Complex.exp (-t)) ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [harg_sum]
      set θ : ℝ := t.arg
      set r : ℝ := ‖t‖
      have hr0 : 0 ≤ r := norm_nonneg t
      have hθ_gt : -Real.pi < θ := Complex.neg_pi_lt_arg t
      have hθ_le : θ ≤ Real.pi := Complex.arg_le_pi t
      rcases le_total 0 θ with hθ | hθ
      · have hsin0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ hθ_le
        have hsin_le : Real.sin θ ≤ θ := Real.sin_le hθ
        have hr_sin_le : r * Real.sin θ ≤ θ :=
          (mul_le_of_le_one_left hsin0 ht.le).trans hsin_le
        refine ⟨?_, ?_⟩
        · linarith [mul_nonneg hr0 hsin0, Real.pi_pos]
        · linarith [mul_nonneg hr0 hsin0]
      · have hneg_nonneg : 0 ≤ -θ := neg_nonneg.mpr hθ
        have hneg_le_pi : -θ ≤ Real.pi := by linarith
        have hsin0 : 0 ≤ -Real.sin θ := by
          rw [← Real.sin_neg]
          exact Real.sin_nonneg_of_nonneg_of_le_pi hneg_nonneg hneg_le_pi
        have hsin_le : -Real.sin θ ≤ -θ := by
          rw [← Real.sin_neg]
          exact Real.sin_le hneg_nonneg
        have hr_sin_le : r * (-Real.sin θ) ≤ -θ :=
          (mul_le_of_le_one_left hsin0 ht.le).trans hsin_le
        refine ⟨?_, ?_⟩
        · linarith [mul_nonneg hr0 hsin0]
        · linarith [Real.pi_pos]
    have hlog_mul : Complex.log (t * Complex.exp (-t)) = Complex.log t - t := by
      rw [(Complex.log_mul_eq_add_log_iff ht0 (Complex.exp_ne_zero (-t))).mpr hioc, hlog_exp,
        sub_eq_add_neg]
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ht0 (Complex.exp_ne_zero (-t))),
      Complex.cpow_def_of_ne_zero ht0, hlog_mul, ← Complex.exp_add]
    congr 1
    ring

/-- Complex power branch law evaluated at `t = treeSeries x`: for `‖x‖ < Real.exp (-1)` and
any `y : ℂ`, $x^y = T(x)^y e^{-y T(x)}$. -/
theorem cpow_treeSeries {x : ℂ} (hx : ‖x‖ < Real.exp (-1)) (y : ℂ) :
    x ^ y = treeSeries x ^ y * Complex.exp (-y * treeSeries x) := by
  have h := cpow_mul_exp_neg (norm_treeSeries_lt_one hx) y
  rwa [treeSeries_mul_exp_neg hx] at h

/-- Absolute summability of the EGF of `u` on the open disk `‖z‖ < Real.exp (-1)`. -/
theorem summable_egf_div_factorial {u : ℕ → ℂ}
    (hu : ∀ r : ℝ, 0 ≤ r → r < Real.exp (-1) →
      Summable fun n : ℕ ↦ ‖u n‖ * r ^ n / (n.factorial : ℝ))
    {z : ℂ} (hz : ‖z‖ < Real.exp (-1)) :
    Summable fun n : ℕ ↦ u n * z ^ n / (n.factorial : ℂ) := by
  refine Summable.of_norm ?_
  have hsum := hu ‖z‖ (norm_nonneg z) hz
  simpa [norm_div, norm_mul, norm_pow, Complex.norm_natCast] using hsum

/-- Analyticity of the EGF $z \mapsto \sum_{n=0}^{\infty} u_n \frac{z^n}{n!}$ on
`Metric.ball 0 (Real.exp (-1))`. -/
theorem analyticOnNhd_tsum_egf {u : ℕ → ℂ}
    (hu : ∀ r : ℝ, 0 ≤ r → r < Real.exp (-1) →
      Summable fun n : ℕ ↦ ‖u n‖ * r ^ n / (n.factorial : ℝ)) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑' n : ℕ, u n * z ^ n / (n.factorial : ℂ))
      (Metric.ball 0 (Real.exp (-1))) := by
  have heq : (fun z : ℂ ↦ ∑' n : ℕ, (u n / (n.factorial : ℂ)) * z ^ n) =
      fun z : ℂ ↦ ∑' n : ℕ, u n * z ^ n / (n.factorial : ℂ) := by
    ext z
    exact tsum_congr fun n ↦ by ring
  rw [← heq]
  refine analyticOnNhd_tsum_of_summable_norm (Real.exp_pos (-1)) fun r hr0 hr ↦ ?_
  refine (hu r hr0 hr).congr fun n ↦ ?_
  rw [norm_div, Complex.norm_natCast, div_mul_eq_mul_div]

private lemma tsum_egf_mul_exp_neg_eq_local {u v : ℕ → ℂ} {G : ℂ → ℂ} {δ : ℝ}
    (huv : u = associatedToOrigSeq v)
    (hu : ∀ r : ℝ, 0 ≤ r → r < Real.exp (-1) →
      Summable fun n : ℕ ↦ ‖u n‖ * r ^ n / (n.factorial : ℝ))
    (hGsum : ∀ t : ℂ, ‖t‖ < δ → HasSum (fun k : ℕ ↦ v k * t ^ k / (k.factorial : ℂ)) (G t))
    {t : ℂ} (ht1 : ‖t‖ < δ) (ht2 : ‖t‖ < 1) (ht3 : ‖t‖ < Real.exp (-2)) :
    ∑' n : ℕ, u n * (t * Complex.exp (-t)) ^ n / (n.factorial : ℂ) = G t := by
  have hv : v = origToAssociatedSeq u := associatedToOrigSeq_eq_iff.mp huv
  let a : ℕ × ℕ → ℂ := fun p ↦
    u p.1 * (t ^ p.1 / (p.1.factorial : ℂ)) *
      (((-(p.1 : ℂ) * t) ^ p.2) / (p.2.factorial : ℂ))
  have ha_row : ∀ n : ℕ,
      HasSum (fun j : ℕ ↦ a (n, j))
        (u n * (t * Complex.exp (-t)) ^ n / (n.factorial : ℂ)) := by
    intro n
    have hexp : HasSum (fun j : ℕ ↦ (-(n : ℂ) * t) ^ j / (j.factorial : ℂ))
        (Complex.exp (-(n : ℂ) * t)) :=
      Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp (-(n : ℂ) * t)
    have hmul := hexp.mul_left (u n * (t ^ n / (n.factorial : ℂ)))
    convert hmul using 1
    rw [mul_pow, ← Complex.exp_nat_mul]
    ring_nf
  have ha_norm_row : ∀ n : ℕ,
      HasSum (fun j : ℕ ↦ ‖a (n, j)‖)
        (‖u n‖ * (‖t‖ * Real.exp ‖t‖) ^ n / (n.factorial : ℝ)) := by
    intro n
    have hexp : HasSum (fun j : ℕ ↦ ((n : ℝ) * ‖t‖) ^ j / (j.factorial : ℝ))
        (Real.exp ((n : ℝ) * ‖t‖)) :=
      Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp ((n : ℝ) * ‖t‖)
    have hmul := hexp.mul_left (‖u n‖ * (‖t‖ ^ n / (n.factorial : ℝ)))
    have hcongr : (fun j : ℕ ↦ ‖u n‖ * (‖t‖ ^ n / (n.factorial : ℝ)) *
        (((n : ℝ) * ‖t‖) ^ j / (j.factorial : ℝ))) = fun j : ℕ ↦ ‖a (n, j)‖ := by
      ext j
      simp only [a, norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast]
    rw [hcongr] at hmul
    convert hmul using 1
    rw [mul_pow, ← Real.exp_nat_mul]
    ring
  have hr_lt : ‖t‖ * Real.exp ‖t‖ < Real.exp (-1) := by
    have hexp_lt : Real.exp ‖t‖ < Real.exp 1 := Real.exp_lt_exp.mpr ht2
    calc
      ‖t‖ * Real.exp ‖t‖ < Real.exp (-2) * Real.exp 1 :=
        mul_lt_mul'' ht3 hexp_lt (norm_nonneg t) (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  have houter : Summable fun n : ℕ ↦ ∑' j : ℕ, ‖a (n, j)‖ := by
    have htsum : (fun n : ℕ ↦ ∑' j : ℕ, ‖a (n, j)‖) =
        fun n : ℕ ↦ ‖u n‖ * (‖t‖ * Real.exp ‖t‖) ^ n / (n.factorial : ℝ) :=
      funext fun n ↦ (ha_norm_row n).tsum_eq
    rw [htsum]
    exact hu (‖t‖ * Real.exp ‖t‖) (mul_nonneg (norm_nonneg t) (Real.exp_pos _).le) hr_lt
  have ha_norm_sum : Summable fun p : ℕ × ℕ ↦ ‖a p‖ :=
    (summable_prod_of_nonneg (fun p ↦ norm_nonneg (a p))).mpr
      ⟨fun n ↦ (ha_norm_row n).summable, houter⟩
  have ha_sum : Summable a := ha_norm_sum.of_norm
  have hprod1 :
      ∑' p : ℕ × ℕ, a p = ∑' n : ℕ, u n * (t * Complex.exp (-t)) ^ n / (n.factorial : ℂ) := by
    rw [ha_sum.tsum_prod' fun n ↦ (ha_row n).summable]
    exact tsum_congr fun n ↦ (ha_row n).tsum_eq
  have hsigma_sum :
      Summable fun x : Σ k : ℕ, Finset.antidiagonal k ↦ a (x.2 : ℕ × ℕ) :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr ha_sum
  have hprod2 :
      ∑' p : ℕ × ℕ, a p = ∑' k : ℕ, ∑ kl ∈ Finset.antidiagonal k, a kl := by
    rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq a]
    simp only [Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [hsigma_sum.tsum_sigma' (fun k ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun k ↦ ?_
    rw [tsum_fintype (L := .unconditional _)]
    exact Finset.sum_finset_coe a (Finset.antidiagonal k)
  have hanti : ∀ k : ℕ, ∑ kl ∈ Finset.antidiagonal k, a kl =
      v k * t ^ k / (k.factorial : ℂ) := by
    intro k
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun m j ↦ a (m, j))]
    rcases k with _ | k'
    · simp [a, hv]
    · set K : ℕ := k' + 1
      rw [sum_range_succ', Nat.sub_zero, show a (0, K) = 0 by simp [a], add_zero]
      have hreidx :
          ∑ m ∈ range K, a (m + 1, K - (m + 1)) =
            ∑ m ∈ Icc 1 K, a (m, K - m) :=
        sum_nbij' (· + 1) (· - 1)
          (fun x hx ↦ mem_Icc.mpr ⟨Nat.le_add_left 1 x, Nat.succ_le_of_lt (mem_range.mp hx)⟩)
          (fun m hm ↦ mem_range.mpr (by have := mem_Icc.mp hm; omega))
          (fun x _ ↦ Nat.add_sub_cancel x 1)
          (fun m hm ↦ Nat.sub_add_cancel (mem_Icc.mp hm).1)
          fun _ _ ↦ rfl
      rw [hreidx, hv, origToAssociatedSeq_of_ne_zero u (Nat.add_one_ne_zero k'),
        sum_mul, sum_div]
      refine sum_congr rfl fun m hm ↦ ?_
      have hmle : m ≤ K := (mem_Icc.mp hm).2
      have hfac := Nat.choose_mul_factorial_mul_factorial hmle
      have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hkm0 : ((K - m).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (K - m))
      have hK0 : (K.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
      have hfacC : ((k' + 1).choose m : ℂ) * (m.factorial : ℂ) * ((K - m).factorial : ℂ) =
          (K.factorial : ℂ) := by
        change (K.choose m : ℂ) * (m.factorial : ℂ) * ((K - m).factorial : ℂ) = (K.factorial : ℂ)
        exact_mod_cast hfac
      have hdiv : ((m.factorial : ℂ) * ((K - m).factorial : ℂ))⁻¹ =
          ((k' + 1).choose m : ℂ) / (K.factorial : ℂ) := by
        rw [eq_div_iff hK0, inv_mul_eq_iff_eq_mul₀ (mul_ne_zero hm0 hkm0)]
        linear_combination -hfacC
      have htpow : t ^ m * t ^ (K - m) = t ^ K := by
        rw [← pow_add, Nat.add_sub_of_le hmle]
      dsimp only [a]
      rw [mul_pow]
      calc
        u m * (t ^ m / (m.factorial : ℂ)) *
            ((-(m : ℂ)) ^ (K - m) * t ^ (K - m) / ((K - m).factorial : ℂ))
            = u m * (-(m : ℂ)) ^ (K - m) * (t ^ m * t ^ (K - m)) *
                ((m.factorial : ℂ) * ((K - m).factorial : ℂ))⁻¹ := by ring
        _ = u m * (-(m : ℂ)) ^ (K - m) * t ^ K *
              (((k' + 1).choose m : ℂ) / (K.factorial : ℂ)) := by rw [htpow, hdiv]
        _ = ((k' + 1).choose m : ℂ) * (-(m : ℂ)) ^ (k' + 1 - m) * u m *
              t ^ (k' + 1) / ((k' + 1).factorial : ℂ) := by
              dsimp only [K]
              ring
  rw [← hprod1, hprod2]
  simp_rw [hanti]
  exact (hGsum t ht1).tsum_eq

/-- **Analytic Associated-Series Theorem (Kolberg domain form)**: if
$u = \mathrm{associatedToOrigSeq}(v)$ has EGF absolutely convergent on $|z| < e^{-1}$, $G$ is
analytic on `kolbergDomain`, and $G(t) = \sum_{k=0}^{\infty} v_k \frac{t^k}{k!}$ near $t = 0$,
then $\sum_{n=0}^{\infty} u_n \frac{(t e^{-t})^n}{n!} = G(t)$ for every
$t \in \mathrm{kolbergDomain}$. -/
theorem tsum_egf_mul_exp_neg_eq_of_associated {u v : ℕ → ℂ} {G : ℂ → ℂ}
    (huv : u = associatedToOrigSeq v)
    (hu : ∀ r : ℝ, 0 ≤ r → r < Real.exp (-1) →
      Summable fun n : ℕ ↦ ‖u n‖ * r ^ n / (n.factorial : ℝ))
    (hG : AnalyticOnNhd ℂ G kolbergDomain)
    (hGsum : ∃ δ > 0, ∀ t : ℂ, ‖t‖ < δ →
      HasSum (fun k : ℕ ↦ v k * t ^ k / (k.factorial : ℂ)) (G t))
    {t : ℂ} (ht : t ∈ kolbergDomain) :
    ∑' n : ℕ, u n * (t * Complex.exp (-t)) ^ n / (n.factorial : ℂ) = G t := by
  obtain ⟨δ, hδ, hGsum'⟩ := hGsum
  let H : ℂ → ℂ := fun z ↦ ∑' n : ℕ, u n * z ^ n / (n.factorial : ℂ)
  have hH : AnalyticOnNhd ℂ H (Metric.ball 0 (Real.exp (-1))) := analyticOnNhd_tsum_egf hu
  have hcomp : AnalyticOnNhd ℂ (fun z : ℂ ↦ H (z * Complex.exp (-z))) kolbergDomain := by
    intro z hz
    have hmap : z * Complex.exp (-z) ∈ Metric.ball (0 : ℂ) (Real.exp (-1)) := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hz.2
    have hinner : AnalyticAt ℂ (fun w : ℂ ↦ w * Complex.exp (-w)) z := by fun_prop
    exact AnalyticAt.comp (g := H) (f := fun w : ℂ ↦ w * Complex.exp (-w)) (hH _ hmap) hinner
  set ε : ℝ := min (min δ 1) (Real.exp (-2))
  have hε : 0 < ε := lt_min (lt_min hδ zero_lt_one) (Real.exp_pos (-2))
  have hev : (fun z : ℂ ↦ H (z * Complex.exp (-z))) =ᶠ[𝓝 (0 : ℂ)] G := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hε) fun z hz ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact tsum_egf_mul_exp_neg_eq_local huv hu hGsum'
      (hz.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (hz.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      (hz.trans_le (min_le_right _ _))
  exact hcomp.eqOn_of_preconnected_of_eventuallyEq hG isPreconnected_kolbergDomain
    zero_mem_kolbergDomain hev ht

/-- **Analytic Associated-Series Evaluation**: under the hypotheses of
`tsum_egf_mul_exp_neg_eq_of_associated`, for every $x \in \mathbb{C}$ with
$\|x\| < e^{-1}$, $\sum_{n=0}^{\infty} u_n \frac{x^n}{n!} = G(T(x))$. -/
theorem tsum_egf_eq_apply_treeSeries {u v : ℕ → ℂ} {G : ℂ → ℂ}
    (huv : u = associatedToOrigSeq v)
    (hu : ∀ r : ℝ, 0 ≤ r → r < Real.exp (-1) →
      Summable fun n : ℕ ↦ ‖u n‖ * r ^ n / (n.factorial : ℝ))
    (hG : AnalyticOnNhd ℂ G kolbergDomain)
    (hGsum : ∃ δ > 0, ∀ t : ℂ, ‖t‖ < δ →
      HasSum (fun k : ℕ ↦ v k * t ^ k / (k.factorial : ℂ)) (G t))
    {x : ℂ} (hx : ‖x‖ < Real.exp (-1)) :
    ∑' n : ℕ, u n * x ^ n / (n.factorial : ℂ) = G (treeSeries x) := by
  have h := tsum_egf_mul_exp_neg_eq_of_associated huv hu hG hGsum (treeSeries_mem_kolbergDomain hx)
  rwa [treeSeries_mul_exp_neg hx] at h

/-- Non-vacuity witness for `tsum_egf_eq_apply_treeSeries`: applying the theorem to
$v_k = \delta_{k,1}$ and $G(t) = t$ recovers the Cayley tree series
$\sum_{n=1}^{\infty} n^{n-1} \frac{x^n}{n!} = T(x)$ for $\|x\| < e^{-1}$. -/
theorem tsum_egf_treeSeries_witness {x : ℂ} (hx : ‖x‖ < Real.exp (-1)) :
    ∑' n : ℕ, (if n = 0 then (0 : ℂ) else (n : ℂ) ^ (n - 1)) * x ^ n / (n.factorial : ℂ) =
      treeSeries x := by
  let v : ℕ → ℂ := fun k ↦ if k = 1 then 1 else 0
  let u : ℕ → ℂ := associatedToOrigSeq v
  have hu_eq : ∀ n : ℕ, u n = if n = 0 then 0 else (n : ℂ) ^ (n - 1) :=
    associatedToOrigSeq_single_one
  have hu_sum : ∀ r : ℝ, 0 ≤ r → r < Real.exp (-1) →
      Summable fun n : ℕ ↦ ‖u n‖ * r ^ n / (n.factorial : ℝ) := by
    intro r hr0 hr
    refine (Real.summable_treeSeriesTerm (x := r) (by simpa [abs_of_nonneg hr0] using hr)).congr
      fun n ↦ ?_
    cases n with
    | zero => simp [hu_eq]
    | succ k =>
      rw [Real.treeSeriesTerm_of_ne_zero (Nat.add_one_ne_zero k), hu_eq]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, norm_pow,
        Complex.norm_natCast]
      ring
  have hGsum : ∃ δ > 0, ∀ t : ℂ, ‖t‖ < δ →
      HasSum (fun k : ℕ ↦ v k * t ^ k / (k.factorial : ℂ)) t := by
    refine ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
    convert hasSum_ite_eq (1 : ℕ) t using 1
    ext k
    by_cases hk : k = 1 <;> simp [v, hk]
  have hev := tsum_egf_eq_apply_treeSeries (u := u) (v := v) (G := id) rfl hu_sum
    analyticOnNhd_id hGsum hx
  simpa only [hu_eq, id_eq] using hev

end AnalyticAssociatedSeries

end

end

end Papers.arxiv_2104_12196
