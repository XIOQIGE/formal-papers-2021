module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Carruth, Maximilian F. Eggl, Charles
   Fefferman, Clarence W. Rowley, Melanie Weber, "Controlling unknown linear dynamics with
   bounded multiplicative regret", arXiv:2109.06350, https://arxiv.org/abs/2109.06350, DOI:
   https://doi.org/10.4171/rmi/1377. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06350.Model

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Process.StochasticInterval

/-!
# Classical LQR Riccati Verification

Formalization of the finite-horizon linear-quadratic regulator (LQR) baseline for
`arXiv:2109.06350` (Jacob Carruth, Maximilian F. Eggl, Charles Fefferman, Clarence W. Rowley,
Melanie Weber, *"Controlling Unknown Linear Dynamics with Bounded Multiplicative Regret"*):

1. **Closed-form Riccati functions (`sinh`/`cosh` representation)**: frequency $\omega(a) =
   \sqrt{a^2 + 1}$, strictly positive denominator $D(t) = \omega \cosh((T - t)\omega) -
   a \sinh((T - t)\omega)$, Riccati feedback gain $p(t; a) = \sinh((T - t)\omega) / D(t)$,
   value intercept $r(t; a) = a(T - t) - \ln\omega + \ln D(t)$, and optimal expected cost
   $S_{\mathrm{opt}}(a) = r(0; a) = \int_0^T p(t; a)\,dt$, together with exact ODEs,
   positivity, continuity, and strict monotonicity in $a$ for $T > 0$.
2. **Optimal causal feedback strategy and LQR verification**: feedback law $\sigma_{\mathrm{opt}}$,
   closed-form pathwise state and control processes via the integrating factor $D(t)$, pathwise
   existence and uniqueness, admissibility and $L^2((0,T] \times \Omega)$ integrability on any
   continuous filtered Brownian space, and the Itô-formula completion-of-squares verification
   theorem showing $\mathbb{E}[\int_0^T (q^2 + u^2)\,dt] \ge S_{\mathrm{opt}}(a)$ with equality
   for $\sigma_{\mathrm{opt}}$.

## Main declarations

* `Papers.arxiv_2109_06350.riccatiOmega`, `Papers.arxiv_2109_06350.riccatiDenom`,
  `Papers.arxiv_2109_06350.riccatiP`, `Papers.arxiv_2109_06350.riccatiR`,
  `Papers.arxiv_2109_06350.optCost`
* `Papers.arxiv_2109_06350.strictMono_optCost`, `Papers.arxiv_2109_06350.optCost_pos`
* `Papers.arxiv_2109_06350.sigmaOpt`, `Papers.arxiv_2109_06350.optStatePath`,
  `Papers.arxiv_2109_06350.optCtrlPath`, `Papers.arxiv_2109_06350.optStateProcess`,
  `Papers.arxiv_2109_06350.optCtrlProcess`
* `Papers.arxiv_2109_06350.isAdmissibleControlPair_optProcess`,
  `Papers.arxiv_2109_06350.ofReal_optCost_le_expectedCostENN`,
  `Papers.arxiv_2109_06350.optCost_le_expectedCost`,
  `Papers.arxiv_2109_06350.expectedCost_optProcess_eq`

## Source correspondence

* `bounded_regret.tex`:
  * Section 1.1 (``): `sigmaOpt`, `optCost`.
  * Section 7 (``, ``--``): `riccatiP`,
    `riccatiR`, `optCost`, `strictMono_optCost`, `optCost_le_expectedCost`,
    `expectedCost_optProcess_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2109_06350

/-! ### 1. Riccati Functions and Optimal Cost Closed Forms -/

section RiccatiFunctions

/-- Riccati characteristic frequency $\omega(a) = \sqrt{a^2 + 1}$. -/
def riccatiOmega (a : ℝ) : ℝ := √(a ^ 2 + 1)

/-- Definitional unfolding of `riccatiOmega`. -/
theorem riccatiOmega_def (a : ℝ) : riccatiOmega a = √(a ^ 2 + 1) := rfl

/-- Square identity `riccatiOmega a ^ 2 = a ^ 2 + 1`. -/
@[simp, grind =]
theorem riccatiOmega_sq (a : ℝ) : riccatiOmega a ^ 2 = a ^ 2 + 1 :=
  Real.sq_sqrt (by positivity)

/-- Strict positivity of `riccatiOmega a`. -/
theorem riccatiOmega_pos (a : ℝ) : 0 < riccatiOmega a := by rw [riccatiOmega_def]; positivity

/-- Lower bound `1 ≤ riccatiOmega a`. -/
theorem one_le_riccatiOmega (a : ℝ) : 1 ≤ riccatiOmega a := by
  rw [riccatiOmega_def, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg a, Real.sqrt_one])

/-- Strict inequality `|a| < riccatiOmega a`. -/
theorem abs_lt_riccatiOmega (a : ℝ) : |a| < riccatiOmega a := by
  have hsq : |a| ^ 2 < riccatiOmega a ^ 2 := by rw [sq_abs, riccatiOmega_sq]; linarith
  nlinarith [riccatiOmega_pos a, abs_nonneg a]

/-- Factorization `(riccatiOmega a + a) * (riccatiOmega a - a) = 1`. -/
theorem riccatiOmega_add_mul_sub (a : ℝ) :
    (riccatiOmega a + a) * (riccatiOmega a - a) = 1 := by
  nlinarith [riccatiOmega_sq a]

/-- Continuity of `riccatiOmega`. -/
theorem continuous_riccatiOmega : Continuous riccatiOmega :=
  ((continuous_id'.pow 2).add continuous_const).sqrt

/-- Derivative of `riccatiOmega` at `a`. -/
theorem hasDerivAt_riccatiOmega (a : ℝ) :
    HasDerivAt riccatiOmega (a / riccatiOmega a) a := by
  have hbase : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * a) a := by
    simpa using ((hasDerivAt_pow 2 a).add_const 1)
  refine (hbase.sqrt (by positivity)).congr_deriv ?_
  rw [← riccatiOmega_def]
  have hpos := (riccatiOmega_pos a).ne'
  field_simp

/-- Real-time Riccati integrating-factor denominator
$D(u) = \omega \cosh((T - u)\omega) - a \sinh((T - u)\omega)$ on `u : ℝ`. -/
def riccatiDenomReal (T : ℝ≥0) (a u : ℝ) : ℝ :=
  riccatiOmega a * Real.cosh (((T : ℝ) - u) * riccatiOmega a) -
    a * Real.sinh (((T : ℝ) - u) * riccatiOmega a)

/-- Nonnegative-time Riccati integrating-factor denominator `riccatiDenom`. -/
def riccatiDenom (T : ℝ≥0) (a : ℝ) (t : ℝ≥0) : ℝ := riccatiDenomReal T a (t : ℝ)

/-- Definitional unfolding of `riccatiDenomReal`. -/
theorem riccatiDenomReal_def (T : ℝ≥0) (a u : ℝ) :
    riccatiDenomReal T a u =
      riccatiOmega a * Real.cosh (((T : ℝ) - u) * riccatiOmega a) -
        a * Real.sinh (((T : ℝ) - u) * riccatiOmega a) := rfl

/-- Definitional unfolding of `riccatiDenom`. -/
theorem riccatiDenom_def (T : ℝ≥0) (a : ℝ) (t : ℝ≥0) :
    riccatiDenom T a t =
      riccatiOmega a * Real.cosh (((T : ℝ) - t) * riccatiOmega a) -
        a * Real.sinh (((T : ℝ) - t) * riccatiOmega a) := rfl

/-- Coercion compatibility `riccatiDenomReal T a t = riccatiDenom T a t`. -/
theorem riccatiDenomReal_coe (T : ℝ≥0) (a : ℝ) (t : ℝ≥0) :
    riccatiDenomReal T a t = riccatiDenom T a t := rfl

private theorem abs_sinh_lt_cosh (x : ℝ) : |Real.sinh x| < Real.cosh x := by
  have h1 := Real.cosh_sq_sub_sinh_sq x
  have hc := Real.cosh_pos x
  have hsq : |Real.sinh x| ^ 2 < Real.cosh x ^ 2 := by rw [sq_abs]; linarith
  nlinarith [abs_nonneg (Real.sinh x)]

/-- Lower bound `riccatiOmega a - |a| ≤ riccatiDenomReal T a u` for all `u : ℝ`. -/
theorem riccatiOmega_sub_abs_le_riccatiDenomReal (T : ℝ≥0) (a u : ℝ) :
    riccatiOmega a - |a| ≤ riccatiDenomReal T a u := by
  rw [riccatiDenomReal_def]
  set x := ((T : ℝ) - u) * riccatiOmega a
  have hsinh : a * Real.sinh x ≤ |a| * Real.cosh x :=
    (le_abs_self _).trans <| (abs_mul a (Real.sinh x)).symm ▸
      mul_le_mul_of_nonneg_left (abs_sinh_lt_cosh x).le (abs_nonneg a)
  have hsub : 0 ≤ riccatiOmega a - |a| := sub_nonneg.mpr (abs_lt_riccatiOmega a).le
  calc riccatiOmega a - |a|
      ≤ (riccatiOmega a - |a|) * Real.cosh x := le_mul_of_one_le_right hsub (Real.one_le_cosh x)
    _ = riccatiOmega a * Real.cosh x - |a| * Real.cosh x := by ring
    _ ≤ riccatiOmega a * Real.cosh x - a * Real.sinh x := by linarith

/-- Strict positivity of `riccatiDenomReal T a u` for all `u : ℝ`. -/
theorem riccatiDenomReal_pos (T : ℝ≥0) (a u : ℝ) : 0 < riccatiDenomReal T a u :=
  lt_of_lt_of_le (sub_pos.mpr (abs_lt_riccatiOmega a))
    (riccatiOmega_sub_abs_le_riccatiDenomReal T a u)

/-- Strict positivity of `riccatiDenom T a t` for all `t : ℝ≥0`. -/
theorem riccatiDenom_pos (T : ℝ≥0) (a : ℝ) (t : ℝ≥0) : 0 < riccatiDenom T a t :=
  riccatiDenomReal_pos T a t

/-- Value of `riccatiDenom` at terminal time `T`. -/
@[simp, grind =]
theorem riccatiDenom_T (T : ℝ≥0) (a : ℝ) : riccatiDenom T a T = riccatiOmega a := by
  simp [riccatiDenom_def]

/-- Value of `riccatiDenomReal` at terminal time `T`. -/
@[simp, grind =]
theorem riccatiDenomReal_T (T : ℝ≥0) (a : ℝ) : riccatiDenomReal T a (T : ℝ) = riccatiOmega a := by
  simp [riccatiDenomReal_def]

/-- Continuity of `riccatiDenomReal T a`. -/
theorem continuous_riccatiDenomReal (T : ℝ≥0) (a : ℝ) : Continuous (riccatiDenomReal T a) := by
  unfold riccatiDenomReal; fun_prop

/-- Continuity of `riccatiDenom T a`. -/
theorem continuous_riccatiDenom (T : ℝ≥0) (a : ℝ) : Continuous (riccatiDenom T a) :=
  (continuous_riccatiDenomReal T a).comp NNReal.continuous_coe

/-- Real-time Riccati feedback gain $p(u; a) = \sinh((T - u)\omega) / D(u)$ on `u : ℝ`. -/
def riccatiPReal (T : ℝ≥0) (a u : ℝ) : ℝ :=
  Real.sinh (((T : ℝ) - u) * riccatiOmega a) / riccatiDenomReal T a u

/-- Nonnegative-time Riccati feedback gain `riccatiP`. -/
def riccatiP (T : ℝ≥0) (a : ℝ) (t : ℝ≥0) : ℝ := riccatiPReal T a (t : ℝ)

/-- Definitional unfolding of `riccatiPReal`. -/
theorem riccatiPReal_def (T : ℝ≥0) (a u : ℝ) :
    riccatiPReal T a u =
      Real.sinh (((T : ℝ) - u) * riccatiOmega a) / riccatiDenomReal T a u := rfl

/-- Definitional unfolding of `riccatiP`. -/
theorem riccatiP_def (T : ℝ≥0) (a : ℝ) (t : ℝ≥0) :
    riccatiP T a t =
      Real.sinh (((T : ℝ) - t) * riccatiOmega a) / riccatiDenom T a t := rfl

/-- Coercion compatibility `riccatiPReal T a t = riccatiP T a t`. -/
theorem riccatiPReal_coe (T : ℝ≥0) (a : ℝ) (t : ℝ≥0) :
    riccatiPReal T a t = riccatiP T a t := rfl

/-- Terminal boundary condition `riccatiP T a T = 0`. -/
@[simp, grind =]
theorem riccatiP_T (T : ℝ≥0) (a : ℝ) : riccatiP T a T = 0 := by simp [riccatiP_def]

/-- Terminal boundary condition `riccatiPReal T a T = 0`. -/
@[simp, grind =]
theorem riccatiPReal_T (T : ℝ≥0) (a : ℝ) : riccatiPReal T a (T : ℝ) = 0 := by
  simp [riccatiPReal_def]

/-- Nonnegativity of `riccatiP T a t` for `t ≤ T`. -/
theorem riccatiP_nonneg {T : ℝ≥0} (a : ℝ) {t : ℝ≥0} (ht : t ≤ T) : 0 ≤ riccatiP T a t := by
  rw [riccatiP_def]
  have harg : 0 ≤ ((T : ℝ) - t) * riccatiOmega a :=
    mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht)) (riccatiOmega_pos a).le
  exact div_nonneg (Real.sinh_nonneg_iff.mpr harg) (riccatiDenom_pos T a t).le

/-- Strict positivity of `riccatiP T a t` for `t < T`. -/
theorem riccatiP_pos {T : ℝ≥0} (a : ℝ) {t : ℝ≥0} (ht : t < T) : 0 < riccatiP T a t := by
  rw [riccatiP_def]
  have harg : 0 < ((T : ℝ) - t) * riccatiOmega a :=
    mul_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr ht)) (riccatiOmega_pos a)
  exact div_pos (Real.sinh_pos_iff.mpr harg) (riccatiDenom_pos T a t)

/-- Continuity of `riccatiPReal T a`. -/
theorem continuous_riccatiPReal (T : ℝ≥0) (a : ℝ) : Continuous (riccatiPReal T a) := by
  unfold riccatiPReal
  exact (Real.continuous_sinh.comp ((continuous_const.sub continuous_id').mul
    continuous_const)).div (continuous_riccatiDenomReal T a)
    fun u ↦ (riccatiDenomReal_pos T a u).ne'

/-- Continuity of `riccatiP T a`. -/
theorem continuous_riccatiP (T : ℝ≥0) (a : ℝ) : Continuous (riccatiP T a) :=
  (continuous_riccatiPReal T a).comp NNReal.continuous_coe

/-- Derivative identity for `riccatiDenomReal`: $D'(u) = (a - p(u)) D(u)$. -/
theorem hasDerivAt_riccatiDenomReal (T : ℝ≥0) (a u : ℝ) :
    HasDerivAt (riccatiDenomReal T a)
      ((a - riccatiPReal T a u) * riccatiDenomReal T a u) u := by
  set ω := riccatiOmega a
  have hθ : HasDerivAt (fun x : ℝ ↦ ((T : ℝ) - x) * ω) (-ω) u := by
    simpa only [neg_mul, one_mul] using (((hasDerivAt_id' u).const_sub (T : ℝ)).mul_const ω)
  have hcosh := ((Real.hasDerivAt_cosh _).comp u hθ).const_mul ω
  have hsinh := ((Real.hasDerivAt_sinh _).comp u hθ).const_mul a
  refine (hcosh.sub hsinh).congr_deriv ?_
  have hden_ne : riccatiDenomReal T a u ≠ 0 := (riccatiDenomReal_pos T a u).ne'
  have hω2 := riccatiOmega_sq a
  rw [riccatiPReal_def]
  have hsub_mul : (a - Real.sinh (((T : ℝ) - u) * ω) / riccatiDenomReal T a u) *
      riccatiDenomReal T a u = a * riccatiDenomReal T a u - Real.sinh (((T : ℝ) - u) * ω) := by
    rw [sub_mul, div_mul_cancel₀ _ hden_ne]
  rw [hsub_mul, riccatiDenomReal_def]
  linear_combination -Real.sinh (((T : ℝ) - u) * ω) * hω2

/-- Derivative identity for `riccatiPReal`: $p'(u) = -(\omega^2 / D(u)^2)$. -/
theorem hasDerivAt_riccatiPReal_sq (T : ℝ≥0) (a u : ℝ) :
    HasDerivAt (riccatiPReal T a)
      (-(riccatiOmega a ^ 2 / riccatiDenomReal T a u ^ 2)) u := by
  set ω := riccatiOmega a
  set θ := ((T : ℝ) - u) * ω
  have hθ : HasDerivAt (fun x : ℝ ↦ ((T : ℝ) - x) * ω) (-ω) u := by
    simpa only [neg_mul, one_mul] using (((hasDerivAt_id' u).const_sub (T : ℝ)).mul_const ω)
  have hDne := (riccatiDenomReal_pos T a u).ne'
  refine (((Real.hasDerivAt_sinh _).comp u hθ).div
    (hasDerivAt_riccatiDenomReal T a u) hDne).congr_deriv ?_
  dsimp only [Function.comp_apply]
  have hden_eq : (a - riccatiPReal T a u) * riccatiDenomReal T a u =
      a * riccatiDenomReal T a u - Real.sinh θ := by
    rw [riccatiPReal_def, sub_mul, div_mul_cancel₀ _ hDne]
  rw [hden_eq]
  have hid := Real.cosh_sq_sub_sinh_sq θ
  have hω2 := riccatiOmega_sq a
  have hnum_eq :
      Real.cosh θ * (-ω) * riccatiDenomReal T a u -
        Real.sinh θ * (a * riccatiDenomReal T a u - Real.sinh θ) = -(ω ^ 2) := by
    rw [riccatiDenomReal_def]
    calc Real.cosh θ * (-ω) * (ω * Real.cosh θ - a * Real.sinh θ) -
          Real.sinh θ * (a * (ω * Real.cosh θ - a * Real.sinh θ) - Real.sinh θ)
        = -(ω ^ 2) * Real.cosh θ ^ 2 + (a ^ 2 + 1) * Real.sinh θ ^ 2 := by ring
      _ = -(ω ^ 2) * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) := by rw [← hω2]; ring
      _ = -(ω ^ 2) := by rw [hid]; ring
  change (Real.cosh θ * (-ω) * riccatiDenomReal T a u -
      Real.sinh θ * (a * riccatiDenomReal T a u - Real.sinh θ)) /
      riccatiDenomReal T a u ^ 2 = -(ω ^ 2 / riccatiDenomReal T a u ^ 2)
  rw [hnum_eq, neg_div]

/-- Riccati differential equation for `riccatiPReal`: $p'(u) = -(2 a p(u) - p(u)^2 + 1)$. -/
theorem hasDerivAt_riccatiPReal (T : ℝ≥0) (a u : ℝ) :
    HasDerivAt (riccatiPReal T a)
      (-(2 * a * riccatiPReal T a u - riccatiPReal T a u ^ 2 + 1)) u := by
  refine (hasDerivAt_riccatiPReal_sq T a u).congr_deriv ?_
  set ω := riccatiOmega a
  set θ := ((T : ℝ) - u) * ω
  have hDne := (riccatiDenomReal_pos T a u).ne'
  have hid := Real.cosh_sq_sub_sinh_sq θ
  have hω2 := riccatiOmega_sq a
  rw [riccatiPReal_def]
  field_simp [hDne]
  rw [riccatiDenomReal_def]
  calc -(ω ^ 2)
      = -(ω ^ 2) * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) := by rw [hid]; ring
    _ = -(ω ^ 2 * Real.cosh θ ^ 2 - (a ^ 2 + 1) * Real.sinh θ ^ 2) := by rw [hω2]; ring
    _ = -(Real.sinh θ * ((ω * Real.cosh θ - a * Real.sinh θ) * 2 * a - Real.sinh θ) +
          (ω * Real.cosh θ - a * Real.sinh θ) ^ 2) := by ring

/-- Algebraic Riccati identity: $\omega^2 / D(t)^2 = 2 a p(t) + 1 - p(t)^2$. -/
theorem riccatiOmega_sq_div_denom_sq (T : ℝ≥0) (a : ℝ) (t : ℝ≥0) :
    riccatiOmega a ^ 2 / riccatiDenom T a t ^ 2 =
      2 * a * riccatiP T a t + 1 - riccatiP T a t ^ 2 := by
  have h1 := (hasDerivAt_riccatiPReal_sq T a t).unique (hasDerivAt_riccatiPReal T a t)
  rw [riccatiDenomReal_coe, riccatiPReal_coe] at h1
  linarith

/-- Real-time Riccati value intercept $r(u; a) = a(T - u) - \ln\omega + \ln D(u)$ on `u : ℝ`. -/
def riccatiRReal (T : ℝ≥0) (a u : ℝ) : ℝ :=
  a * ((T : ℝ) - u) - Real.log (riccatiOmega a) + Real.log (riccatiDenomReal T a u)

/-- Nonnegative-time Riccati value intercept `riccatiR`. -/
def riccatiR (T : ℝ≥0) (a : ℝ) (t : ℝ≥0) : ℝ := riccatiRReal T a (t : ℝ)

/-- Definitional unfolding of `riccatiRReal`. -/
theorem riccatiRReal_def (T : ℝ≥0) (a u : ℝ) :
    riccatiRReal T a u =
      a * ((T : ℝ) - u) - Real.log (riccatiOmega a) + Real.log (riccatiDenomReal T a u) := rfl

/-- Definitional unfolding of `riccatiR`. -/
theorem riccatiR_def (T : ℝ≥0) (a : ℝ) (t : ℝ≥0) :
    riccatiR T a t =
      a * ((T : ℝ) - t) - Real.log (riccatiOmega a) + Real.log (riccatiDenom T a t) := rfl

/-- Terminal boundary condition `riccatiR T a T = 0`. -/
@[simp, grind =]
theorem riccatiR_T (T : ℝ≥0) (a : ℝ) : riccatiR T a T = 0 := by simp [riccatiR_def]

/-- Terminal boundary condition `riccatiRReal T a T = 0`. -/
@[simp, grind =]
theorem riccatiRReal_T (T : ℝ≥0) (a : ℝ) : riccatiRReal T a (T : ℝ) = 0 := by
  simp [riccatiRReal_def]

/-- Derivative identity for `riccatiRReal`: $r'(u) = -p(u)$. -/
theorem hasDerivAt_riccatiRReal (T : ℝ≥0) (a u : ℝ) :
    HasDerivAt (riccatiRReal T a) (-riccatiPReal T a u) u := by
  have hlin : HasDerivAt (fun x : ℝ ↦ a * ((T : ℝ) - x) - Real.log (riccatiOmega a)) (-a) u := by
    simpa using ((((hasDerivAt_id' u).const_sub (T : ℝ)).const_mul a).sub_const
      (Real.log (riccatiOmega a)))
  have hlog := (hasDerivAt_riccatiDenomReal T a u).log (riccatiDenomReal_pos T a u).ne'
  refine (hlin.add hlog).congr_deriv ?_
  rw [mul_div_cancel_right₀ _ (riccatiDenomReal_pos T a u).ne']
  ring

/-- Optimal finite-horizon LQR expected cost $S_{\mathrm{opt}}(a) = r(0; a)$. -/
def optCost (T : ℝ≥0) (a : ℝ) : ℝ := riccatiR T a 0

/-- Definitional unfolding of `optCost`. -/
theorem optCost_def (T : ℝ≥0) (a : ℝ) : optCost T a = riccatiR T a 0 := rfl

/-- Closed-form expansion of `optCost T a`. -/
theorem optCost_eq (T : ℝ≥0) (a : ℝ) :
    optCost T a = a * (T : ℝ) - Real.log (riccatiOmega a) + Real.log (riccatiDenom T a 0) := by
  simp [optCost_def, riccatiR_def]

/-- Integral representation $S_{\mathrm{opt}}(a) = \int_0^T p(s; a)\,ds$ (interval integral). -/
theorem optCost_eq_intervalIntegral_riccatiP (T : ℝ≥0) (a : ℝ) :
    optCost T a = ∫ s in (0 : ℝ)..(T : ℝ), riccatiP T a s.toNNReal := by
  have hftc : ∫ s in (0 : ℝ)..(T : ℝ), riccatiPReal T a s =
      (-riccatiRReal T a (T : ℝ)) - (-riccatiRReal T a 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ by simpa only [neg_neg] using (hasDerivAt_riccatiRReal T a u).neg)
      ((continuous_riccatiPReal T a).intervalIntegrable 0 (T : ℝ))
  have hcongr : ∫ s in (0 : ℝ)..(T : ℝ), riccatiPReal T a s =
      ∫ s in (0 : ℝ)..(T : ℝ), riccatiP T a s.toNNReal :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le T.coe_nonneg] at hs
      rw [← riccatiPReal_coe, Real.coe_toNNReal s hs.1]
  rw [← hcongr, hftc, riccatiRReal_T, neg_zero, zero_sub, neg_neg]
  rfl

/-- Integral representation $S_{\mathrm{opt}}(a) = \int_{(0,T]} p(s; a)\,ds$. -/
theorem optCost_eq_integral_riccatiP (T : ℝ≥0) (a : ℝ) :
    optCost T a = ∫ s in Ioc 0 T, riccatiP T a s ∂nnvolume := by
  rw [optCost_eq_intervalIntegral_riccatiP,
    intervalIntegral.integral_of_le T.coe_nonneg, ← map_coe_timeMeasure T,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp only [Real.toNNReal_coe, timeMeasure_def, ← nnvolume_def]

/-- Nonnegativity of `optCost T a`. -/
theorem optCost_nonneg (T : ℝ≥0) (a : ℝ) : 0 ≤ optCost T a := by
  rw [optCost_eq_intervalIntegral_riccatiP]
  refine intervalIntegral.integral_nonneg T.coe_nonneg fun s hs ↦
    riccatiP_nonneg a (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]; exact hs.2)

/-- Strict positivity of `optCost T a` when `0 < T`. -/
theorem optCost_pos {T : ℝ≥0} (hT : 0 < T) (a : ℝ) : 0 < optCost T a := by
  rw [optCost_eq_intervalIntegral_riccatiP]
  refine intervalIntegral.integral_pos (NNReal.coe_pos.mpr hT)
    ((continuous_riccatiP T a).comp continuous_real_toNNReal).continuousOn
    (fun s hs ↦ riccatiP_nonneg a
      (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1.le]; exact hs.2))
    ⟨0, ⟨le_rfl, (NNReal.coe_pos.mpr hT).le⟩, by simpa using riccatiP_pos a hT⟩

/-- Continuity of `optCost T` in the parameter `a`. -/
theorem continuous_optCost (T : ℝ≥0) : Continuous (optCost T) := by
  have hD : Continuous (fun a : ℝ ↦ riccatiDenom T a 0) := by
    unfold riccatiDenom riccatiDenomReal
    have hω := continuous_riccatiOmega
    exact (hω.mul (Real.continuous_cosh.comp (continuous_const.mul hω))).sub
      (continuous_id'.mul (Real.continuous_sinh.comp (continuous_const.mul hω)))
  have heq : optCost T = fun a : ℝ ↦
      a * (T : ℝ) - Real.log (riccatiOmega a) + Real.log (riccatiDenom T a 0) :=
    funext (optCost_eq T)
  rw [heq]
  exact ((continuous_id'.mul continuous_const).sub
    (continuous_riccatiOmega.log fun a ↦ (riccatiOmega_pos a).ne')).add
    (hD.log fun a ↦ (riccatiDenom_pos T a 0).ne')

/-- Exact derivative of `optCost T` with respect to `a`. -/
theorem hasDerivAt_optCost (T : ℝ≥0) (a : ℝ) :
    HasDerivAt (optCost T)
      (((T : ℝ) * riccatiOmega a * Real.cosh ((T : ℝ) * riccatiOmega a) -
        Real.sinh ((T : ℝ) * riccatiOmega a)) /
        (riccatiOmega a ^ 2 * riccatiDenom T a 0)) a := by
  set ω := riccatiOmega a
  set ω' := a / ω
  set D := riccatiDenom T a 0
  have hω : HasDerivAt riccatiOmega ω' a := hasDerivAt_riccatiOmega a
  have hTω := hω.const_mul (T : ℝ)
  have hcosh := hω.mul ((Real.hasDerivAt_cosh _).comp a hTω)
  have hsinh := (hasDerivAt_id' a).mul ((Real.hasDerivAt_sinh _).comp a hTω)
  have hD_fun : (fun x : ℝ ↦ riccatiDenom T x 0) =
      fun x : ℝ ↦ riccatiOmega x * Real.cosh ((T : ℝ) * riccatiOmega x) -
        x * Real.sinh ((T : ℝ) * riccatiOmega x) := by
    ext x; simp [riccatiDenom_def]
  set D' := (ω' * Real.cosh ((T : ℝ) * ω) + ω * (Real.sinh ((T : ℝ) * ω) * ((T : ℝ) * ω'))) -
    (1 * Real.sinh ((T : ℝ) * ω) + a * (Real.cosh ((T : ℝ) * ω) * ((T : ℝ) * ω')))
  have hD_deriv : HasDerivAt (fun x : ℝ ↦ riccatiDenom T x 0) D' a := by
    rw [hD_fun]; exact hcosh.sub hsinh
  have hopt_fun : optCost T = fun x : ℝ ↦
      x * (T : ℝ) - Real.log (riccatiOmega x) + Real.log (riccatiDenom T x 0) :=
    funext (optCost_eq T)
  rw [hopt_fun]
  have hlin : HasDerivAt (fun x : ℝ ↦ x * (T : ℝ)) (1 * (T : ℝ)) a :=
    (hasDerivAt_id' a).mul_const (T : ℝ)
  have hlogω := hω.log (riccatiOmega_pos a).ne'
  have hlogD := hD_deriv.log (riccatiDenom_pos T a 0).ne'
  refine ((hlin.sub hlogω).add hlogD).congr_deriv ?_
  have hω_ne : ω ≠ 0 := (riccatiOmega_pos a).ne'
  have hD_eq : D = ω * Real.cosh ((T : ℝ) * ω) - a * Real.sinh ((T : ℝ) * ω) := by
    simp [D, riccatiDenom_def, ω]
  have hD_ne : D ≠ 0 := (riccatiDenom_pos T a 0).ne'
  have hω2 := riccatiOmega_sq a
  have hnum_lhs : 1 * (T : ℝ) - ω' / ω + D' / D =
      ((T : ℝ) * ω * Real.cosh ((T : ℝ) * ω) - Real.sinh ((T : ℝ) * ω)) / (ω ^ 2 * D) := by
    dsimp only [D', ω']
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hω_ne) hD_ne)]
    have hdiv : (1 * (T : ℝ) - (a / ω) / ω +
        ((a / ω * Real.cosh ((T : ℝ) * ω) +
          ω * (Real.sinh ((T : ℝ) * ω) * ((T : ℝ) * (a / ω)))) -
          (1 * Real.sinh ((T : ℝ) * ω) +
            a * (Real.cosh ((T : ℝ) * ω) * ((T : ℝ) * (a / ω))))) / D) *
        (ω ^ 2 * D) =
        ((1 * (T : ℝ) * ω ^ 2 - a) * D +
          (a * ω * Real.cosh ((T : ℝ) * ω) + ω ^ 2 * (Real.sinh ((T : ℝ) * ω) * ((T : ℝ) * a)) -
            (ω ^ 2 * Real.sinh ((T : ℝ) * ω) +
              a * (Real.cosh ((T : ℝ) * ω) * ((T : ℝ) * a) * ω)))) := by
      field_simp [hω_ne, hD_ne]
    rw [hdiv, hD_eq]
    linear_combination ((T : ℝ) * ω * Real.cosh ((T : ℝ) * ω) - Real.sinh ((T : ℝ) * ω)) * hω2
  exact hnum_lhs

private theorem mul_cosh_sub_sinh_pos {x : ℝ} (hx : 0 < x) :
    0 < x * Real.cosh x - Real.sinh x := by
  let f : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hcont : ContinuousOn f (Ici 0) :=
    ((continuous_id'.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
  have hderiv : ∀ t ∈ interior (Ici (0 : ℝ)), 0 < deriv f t := fun t ht ↦ by
    rw [interior_Ici, mem_Ioi] at ht
    have hd : HasDerivAt f (t * Real.sinh t) t :=
      (((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub
        (Real.hasDerivAt_sinh t)).congr_deriv (by ring)
    rw [hd.deriv]
    exact mul_pos ht (Real.sinh_pos_iff.mpr ht)
  have hmono := strictMonoOn_of_deriv_pos (convex_Ici 0) hcont hderiv
  simpa [f] using hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show x ∈ Ici 0 from hx.le) hx

/-- Strict monotonicity of `optCost T` in `a` whenever `0 < T`. -/
theorem strictMono_optCost {T : ℝ≥0} (hT : 0 < T) : StrictMono (optCost T) := by
  refine strictMono_of_deriv_pos fun a ↦ ?_
  rw [(hasDerivAt_optCost T a).deriv]
  exact div_pos
    (mul_cosh_sub_sinh_pos (mul_pos (NNReal.coe_pos.mpr hT) (riccatiOmega_pos a)))
    (mul_pos (pow_pos (riccatiOmega_pos a) 2) (riccatiDenom_pos T a 0))

end RiccatiFunctions

/-! ### 2. Optimal Causal Strategy, Pathwise Solution, and LQR Verification -/

section OptimalStrategyAndVerification

/-- Optimal causal LQR feedback strategy $\sigma_{\mathrm{opt}}(a)$ prescribing
$u(t) = -p(t; a)\,q(t)$. -/
def sigmaOpt (T : ℝ≥0) (a : ℝ) : CausalStrategy where
  control t q := -riccatiP T a t * q t
  causal t _ _ h := by simp [h t le_rfl]

/-- Evaluation of `sigmaOpt`. -/
@[simp, grind =]
theorem sigmaOpt_control (T : ℝ≥0) (a : ℝ) (t : ℝ≥0) (q : ℝ≥0 → ℝ) :
    (sigmaOpt T a).control t q = -riccatiP T a t * q t := rfl

/-- Closed-form optimal pathwise state trajectory driven by `w : ℝ≥0 → ℝ`:
$$q(t) = w(t) + D(t) \int_0^t \frac{a - p(s; a)}{D(s)}\,w(s)\,ds.$$ -/
def optStatePath (T : ℝ≥0) (a : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  w t + riccatiDenom T a t *
    ∫ s in (0 : ℝ)..(t : ℝ),
      ((a - riccatiP T a s.toNNReal) / riccatiDenom T a s.toNNReal) * w s.toNNReal

/-- Definitional unfolding of `optStatePath`. -/
theorem optStatePath_def (T : ℝ≥0) (a : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) :
    optStatePath T a w t =
      w t + riccatiDenom T a t *
        ∫ s in (0 : ℝ)..(t : ℝ),
          ((a - riccatiP T a s.toNNReal) / riccatiDenom T a s.toNNReal) * w s.toNNReal := rfl

/-- Closed-form optimal pathwise control trajectory `u(t) = -p(t; a) q(t)`. -/
def optCtrlPath (T : ℝ≥0) (a : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  -riccatiP T a t * optStatePath T a w t

/-- Definitional unfolding of `optCtrlPath`. -/
theorem optCtrlPath_def (T : ℝ≥0) (a : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) :
    optCtrlPath T a w t = -riccatiP T a t * optStatePath T a w t := rfl

/-- Initial value `optStatePath T a w 0 = w 0`. -/
@[simp, grind =]
theorem optStatePath_zero (T : ℝ≥0) (a : ℝ) (w : ℝ≥0 → ℝ) :
    optStatePath T a w 0 = w 0 := by simp [optStatePath_def]

/-- Pathwise compatibility of `(optStatePath, optCtrlPath)` with `sigmaOpt`. -/
theorem optCtrlPath_eq_sigmaOpt (T : ℝ≥0) (a : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) :
    optCtrlPath T a w t = (sigmaOpt T a).control t (optStatePath T a w) := rfl

/-- Sample-path continuity of `optStatePath T a w` for any continuous driving path `w`. -/
theorem continuous_optStatePath (T : ℝ≥0) (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    Continuous (optStatePath T a w) := by
  have hk : Continuous fun s : ℝ ↦
      ((a - riccatiP T a s.toNNReal) / riccatiDenom T a s.toNNReal) * w s.toNNReal :=
    ((continuous_const.sub ((continuous_riccatiP T a).comp continuous_real_toNNReal)).div
      ((continuous_riccatiDenom T a).comp continuous_real_toNNReal)
      fun s ↦ (riccatiDenom_pos T a s.toNNReal).ne').mul (hw.comp continuous_real_toNNReal)
  have hint := intervalIntegral.continuous_primitive (μ := volume)
    (fun x y ↦ hk.intervalIntegrable x y) 0
  unfold optStatePath
  exact hw.add ((continuous_riccatiDenom T a).mul (hint.comp NNReal.continuous_coe))

/-- Sample-path continuity of `optCtrlPath T a w` for any continuous driving path `w`. -/
theorem continuous_optCtrlPath (T : ℝ≥0) (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    Continuous (optCtrlPath T a w) :=
  (continuous_riccatiP T a).neg.mul (continuous_optStatePath T a hw)

private lemma integral_Ioc_nnvolume_eq_intervalIntegral {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    (∫ s in Ioc 0 t, f s ∂nnvolume) = ∫ s in (0 : ℝ)..(t : ℝ), f s.toNNReal := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← map_coe_timeMeasure t,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp only [Real.toNNReal_coe, timeMeasure_def, ← nnvolume_def]

private lemma integral_Ioc_sub_nnvolume_eq_intervalIntegral {f : ℝ≥0 → ℝ}
    {s T : ℝ≥0} (hs : s ≤ T) :
    (∫ t in Ioc s T, f t ∂nnvolume) = ∫ t in (s : ℝ)..(T : ℝ), f t.toNNReal := by
  have hres : nnvolume.restrict (Ioc s T) = (timeMeasure T).restrict (Ioc s T) := by
    rw [timeMeasure_def, ← nnvolume_def, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_left zero_le)]
  have hmap : ((timeMeasure T).restrict (Ioc s T)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (s : ℝ) (T : ℝ)) := by
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (s : ℝ) (T : ℝ) = Ioc s T := by
      ext x; simp [NNReal.coe_lt_coe, NNReal.coe_le_coe]
    rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
      map_coe_timeMeasure T, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_left s.coe_nonneg)]
  rw [hres, intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hs), ← hmap,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp only [Real.toNNReal_coe]

private lemma timeMeasure_le_of_le {t T : ℝ≥0} (ht : t ≤ T) :
    timeMeasure t ≤ timeMeasure T :=
  Measure.le_iff.mpr fun A _ ↦ by
    rw [timeMeasure_def, timeMeasure_def, Measure.restrict_apply' measurableSet_Ioc,
      Measure.restrict_apply' measurableSet_Ioc]
    exact measure_mono (Set.inter_subset_inter_right A (Ioc_subset_Ioc_right ht))

private lemma ae_mem_Ioc_timeMeasure_prod {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0)
    (P : Measure Ω) :
    ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ∈ Ioc 0 T := by
  rw [timeMeasure_def]
  exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)

/-- Pathwise SDE solvability for `(optStatePath, optCtrlPath)` along any continuous path `w`
with `w 0 = 0`. -/
theorem solvesPathwiseLinearControlSDE_optPath (T : ℝ≥0) (a : ℝ) {w : ℝ≥0 → ℝ}
    (hw : Continuous w) (hw0 : w 0 = 0) :
    SolvesPathwiseLinearControlSDE a (optCtrlPath T a w) w (optStatePath T a w) := by
  rw [solvesPathwiseLinearControlSDE_iff]
  have hq_cont := continuous_optStatePath T a hw
  have hu_cont := continuous_optCtrlPath T a hw
  refine ⟨hq_cont, by simp [hw0], fun t ↦ ?_, fun t ↦ ?_⟩
  · have hcont_real : Continuous fun s : ℝ ↦
        a * optStatePath T a w s.toNNReal + optCtrlPath T a w s.toNNReal :=
      (continuous_const.mul (hq_cont.comp continuous_real_toNNReal)).add
        (hu_cont.comp continuous_real_toNNReal)
    have hint_real : IntegrableOn (fun s : ℝ ↦
        a * optStatePath T a w s.toNNReal + optCtrlPath T a w s.toNNReal)
        (Ioc 0 (t : ℝ)) volume := hcont_real.integrableOn_Ioc
    have hint_congr : Integrable (fun s : ℝ ↦
        (fun s' : ℝ≥0 ↦ a * optStatePath T a w s' + optCtrlPath T a w s') s.toNNReal)
        ((timeMeasure t).map ((↑) : ℝ≥0 → ℝ)) := by
      rw [map_coe_timeMeasure t]
      exact hint_real.congr_fun
        (fun s hs ↦ by simp only [Real.toNNReal_of_nonneg hs.1.le]) measurableSet_Ioc
    have hcomp : (fun s : ℝ≥0 ↦ a * optStatePath T a w s + optCtrlPath T a w s) =
        (fun s : ℝ ↦
          (fun s' : ℝ≥0 ↦ a * optStatePath T a w s' + optCtrlPath T a w s') s.toNNReal) ∘
          ((↑) : ℝ≥0 → ℝ) := by ext s; simp [Real.toNNReal_coe]
    have hint_tm : Integrable (fun s : ℝ≥0 ↦ a * optStatePath T a w s + optCtrlPath T a w s)
        (timeMeasure t) := by
      rw [hcomp]
      exact NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mp hint_congr
    simpa only [IntegrableOn, nnvolume_def, ← timeMeasure_def] using hint_tm
  · rw [integral_Ioc_nnvolume_eq_intervalIntegral]
    let k : ℝ → ℝ := fun s ↦
      ((a - riccatiP T a s.toNNReal) / riccatiDenom T a s.toNNReal) * w s.toNNReal
    have hk_cont : Continuous k :=
      ((continuous_const.sub ((continuous_riccatiP T a).comp continuous_real_toNNReal)).div
        ((continuous_riccatiDenom T a).comp continuous_real_toNNReal)
        fun s ↦ (riccatiDenom_pos T a s.toNNReal).ne').mul (hw.comp continuous_real_toNNReal)
    let h : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, k s
    let g : ℝ → ℝ := fun r ↦ riccatiDenomReal T a r * h r
    have hg_deriv (r : ℝ) (hr : 0 ≤ r) :
        HasDerivAt g ((a - riccatiP T a r.toNNReal) * optStatePath T a w r.toNNReal) r := by
      have hmul := (hasDerivAt_riccatiDenomReal T a r).mul
        ((hk_cont.integral_hasStrictDerivAt 0 r).hasDerivAt)
      have hcoe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr
      have hD_eq : riccatiDenom T a r.toNNReal = riccatiDenomReal T a r := by
        rw [← riccatiDenomReal_coe, hcoe]
      have hp_eq : riccatiP T a r.toNNReal = riccatiPReal T a r := by
        rw [← riccatiPReal_coe, hcoe]
      refine hmul.congr_deriv ?_
      have hq_eq : optStatePath T a w r.toNNReal = g r + w r.toNNReal := by
        rw [optStatePath_def, hcoe]; dsimp only [g, h, k]; rw [← riccatiDenomReal_coe, hcoe]; ring
      rw [hq_eq, hp_eq]; dsimp only [k]
      rw [hD_eq, hp_eq, ← mul_assoc, mul_div_cancel₀ _ (riccatiDenomReal_pos T a r).ne']
      dsimp only [g]; ring
    have hg'_cont : Continuous fun r : ℝ ↦
        a * optStatePath T a w r.toNNReal + optCtrlPath T a w r.toNNReal :=
      (continuous_const.mul (hq_cont.comp continuous_real_toNNReal)).add
        (hu_cont.comp continuous_real_toNNReal)
    have hftc : ∫ s in (0 : ℝ)..(t : ℝ),
        (a * optStatePath T a w s.toNNReal + optCtrlPath T a w s.toNNReal) = g (t : ℝ) - g 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr ↦ ?_)
        (hg'_cont.intervalIntegrable 0 (t : ℝ))
      rw [uIcc_of_le t.coe_nonneg] at hr
      have hrew : a * optStatePath T a w r.toNNReal + optCtrlPath T a w r.toNNReal =
          (a - riccatiP T a r.toNNReal) * optStatePath T a w r.toNNReal := by
        rw [optCtrlPath_def]; ring
      rw [hrew]; exact hg_deriv r hr.1
    have hg0 : g 0 = 0 := by simp [g, h]
    have hgt : g (t : ℝ) + w t = optStatePath T a w t := by
      rw [optStatePath_def]; dsimp only [g, h, k]; rw [riccatiDenomReal_coe]; ring
    linarith

/-- Pathwise uniqueness for the closed-loop Riccati SDE: any continuous path `q`
satisfying `q(t) = ∫_{(0,t]} (a - p(s)) q(s) ds + w(t)` equals `optStatePath T a w t`. -/
theorem eq_optStatePath_of_solves (T : ℝ≥0) (a : ℝ) {w q : ℝ≥0 → ℝ}
    (hw : Continuous w) (hq : Continuous q)
    (heq : ∀ t : ℝ≥0,
      q t = (∫ s in Ioc 0 t, ((a - riccatiP T a s) * q s) ∂nnvolume) + w t)
    (t : ℝ≥0) : q t = optStatePath T a w t := by
  let m : ℝ → ℝ := fun s ↦ (a - riccatiP T a s.toNNReal) * q s.toNNReal
  have hm_cont : Continuous m :=
    (continuous_const.sub ((continuous_riccatiP T a).comp continuous_real_toNNReal)).mul
      (hq.comp continuous_real_toNNReal)
  let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, m s
  let φ : ℝ → ℝ := fun r ↦ I r / riccatiDenomReal T a r
  have hI_eq (r : ℝ) (hr : 0 ≤ r) : I r = q r.toNNReal - w r.toNNReal := by
    have hr_eq := heq r.toNNReal
    rw [integral_Ioc_nnvolume_eq_intervalIntegral, Real.coe_toNNReal r hr] at hr_eq
    dsimp only [I, m]; linarith
  have hφ_deriv (r : ℝ) (hr : 0 ≤ r) :
      HasDerivAt φ
        (((a - riccatiP T a r.toNNReal) / riccatiDenom T a r.toNNReal) * w r.toNNReal) r := by
    have hD_ne := (riccatiDenomReal_pos T a r).ne'
    refine (((hm_cont.integral_hasStrictDerivAt 0 r).hasDerivAt).div
      (hasDerivAt_riccatiDenomReal T a r) hD_ne).congr_deriv ?_
    have hcoe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr
    have hp_eq : riccatiP T a r.toNNReal = riccatiPReal T a r := by rw [← riccatiPReal_coe, hcoe]
    have hD_eq : riccatiDenom T a r.toNNReal = riccatiDenomReal T a r := by
      rw [← riccatiDenomReal_coe, hcoe]
    have hqI : q r.toNNReal - I r = w r.toNNReal := by linarith [hI_eq r hr]
    dsimp only [m]; rw [hp_eq, hD_eq]
    calc ((a - riccatiPReal T a r) * q r.toNNReal * riccatiDenomReal T a r -
            I r * ((a - riccatiPReal T a r) * riccatiDenomReal T a r)) /
            riccatiDenomReal T a r ^ 2
        = ((a - riccatiPReal T a r) / riccatiDenomReal T a r) * (q r.toNNReal - I r) := by
            field_simp [hD_ne]
      _ = ((a - riccatiPReal T a r) / riccatiDenomReal T a r) * w r.toNNReal := by rw [hqI]
  have hk_cont : Continuous fun s : ℝ ↦
      ((a - riccatiP T a s.toNNReal) / riccatiDenom T a s.toNNReal) * w s.toNNReal :=
    ((continuous_const.sub ((continuous_riccatiP T a).comp continuous_real_toNNReal)).div
      ((continuous_riccatiDenom T a).comp continuous_real_toNNReal)
      fun s ↦ (riccatiDenom_pos T a s.toNNReal).ne').mul (hw.comp continuous_real_toNNReal)
  have hftc : ∫ s in (0 : ℝ)..(t : ℝ),
      ((a - riccatiP T a s.toNNReal) / riccatiDenom T a s.toNNReal) * w s.toNNReal =
      φ (t : ℝ) - φ 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr ↦ ?_)
      (hk_cont.intervalIntegrable 0 (t : ℝ))
    rw [uIcc_of_le t.coe_nonneg] at hr; exact hφ_deriv r hr.1
  have hφ0 : φ 0 = 0 := by simp [φ, I]
  have hIt : I (t : ℝ) = q t - w t := by
    simpa [Real.toNNReal_coe] using hI_eq (t : ℝ) t.coe_nonneg
  rw [hφ0, sub_zero] at hftc
  have hqt : q t - w t = riccatiDenom T a t *
      ∫ s in (0 : ℝ)..(t : ℝ),
        ((a - riccatiP T a s.toNNReal) / riccatiDenom T a s.toNNReal) * w s.toNNReal := by
    rw [hftc, ← hIt]; dsimp only [φ]; rw [riccatiDenomReal_coe]
    field_simp [(riccatiDenom_pos T a t).ne']
  rw [optStatePath_def]; linarith

/-- Optimal LQR state process lifted pathwise from driving Brownian motion `W`. -/
def optStateProcess {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  optStatePath T a (fun s ↦ W s ω) t

/-- Optimal LQR control process lifted pathwise from driving Brownian motion `W`. -/
def optCtrlProcess {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  optCtrlPath T a (fun s ↦ W s ω) t

/-- Definitional unfolding of `optStateProcess`. -/
theorem optStateProcess_def {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    optStateProcess T a W t ω = optStatePath T a (fun s ↦ W s ω) t := rfl

/-- Definitional unfolding of `optCtrlProcess`. -/
theorem optCtrlProcess_def {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    optCtrlProcess T a W t ω = optCtrlPath T a (fun s ↦ W s ω) t := rfl

/-- `(optStateProcess, optCtrlProcess)` implements the optimal feedback strategy `sigmaOpt`. -/
theorem implementsCausalStrategy_optProcess {Ω : Type*} (T : ℝ≥0) (a : ℝ)
    (W : ℝ≥0 → Ω → ℝ) :
    ImplementsCausalStrategy (sigmaOpt T a) (optStateProcess T a W) (optCtrlProcess T a W) :=
  fun _ _ ↦ rfl

private lemma riemann_sum_tendsto_intervalIntegral {f : ℝ → ℝ} (hf : Continuous f)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦
        ∑ j ∈ Finset.range (n + 1), (t / (n + 1 : ℝ)) * f ((j : ℝ) * (t / (n + 1 : ℝ))))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, f s)) := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  rw [Metric.tendsto_nhds]; intro ε hε
  have huc : UniformContinuousOn f (Icc 0 t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * t)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (t / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  let Δ : ℝ := t / (n + 1 : ℝ)
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  have hΔ_pos : 0 < Δ := div_pos ht_pos hn_pos
  have hΔ_lt : Δ < δ := by
    dsimp only [Δ]; rw [div_lt_iff₀ hn_pos]
    have hN' : t / δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast (hn.trans (Nat.le_succ n)))
    rw [div_lt_iff₀ hδ_pos] at hN'; linarith
  let pts : ℕ → ℝ := fun j ↦ (j : ℝ) * Δ
  have hptsn : pts (n + 1) = t := by
    dsimp only [pts, Δ]; push_cast; field_simp [hn_pos.ne']
  have hsplit : ∫ s in (0 : ℝ)..t, f s =
      ∑ j ∈ Finset.range (n + 1), ∫ s in pts j..pts (j + 1), f s := by
    rw [← show pts 0 = 0 by simp [pts], ← hptsn]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (fun j _ ↦ hf.intervalIntegrable (pts j) (pts (j + 1)))).symm
  have hsum_eq : ∑ j ∈ Finset.range (n + 1), Δ * f (pts j) =
      ∑ j ∈ Finset.range (n + 1), ∫ _ in pts j..pts (j + 1), f (pts j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [intervalIntegral.integral_const,
        show pts (j + 1) - pts j = Δ by dsimp only [pts]; push_cast; ring, smul_eq_mul]
  rw [Real.dist_eq, hsum_eq, hsplit, ← Finset.sum_sub_distrib]
  have habs : |∑ j ∈ Finset.range (n + 1),
      ((∫ _ in pts j..pts (j + 1), f (pts j)) - ∫ s in pts j..pts (j + 1), f s)| ≤
      ∑ _ ∈ Finset.range (n + 1), Δ * (ε / (2 * t)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hle : pts j ≤ pts (j + 1) := by
      dsimp only [pts]; gcongr; exact Nat.cast_le.mpr (Nat.le_succ j)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := pts j) (b := pts (j + 1))
      (C := ε / (2 * t)) (f := fun s ↦ f (pts j) - f s) fun s hs ↦ by
      rw [uIoc_of_le hle] at hs
      have hpts_j_mem : pts j ∈ Icc 0 t :=
        ⟨mul_nonneg (Nat.cast_nonneg _) hΔ_pos.le, by
          rw [← hptsn]; dsimp only [pts]
          exact mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (hj_le.trans (Nat.le_succ n))) hΔ_pos.le⟩
      have hs_mem : s ∈ Icc 0 t :=
        ⟨(mul_nonneg (Nat.cast_nonneg _) hΔ_pos.le).trans hs.1.le,
          hs.2.trans (by
            rw [← hptsn]; dsimp only [pts]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_succ hj_le))
              hΔ_pos.le)⟩
      have hdist : dist (pts j) s < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.1.le), neg_sub]
        have hstep : pts (j + 1) - pts j = Δ := by dsimp only [pts]; push_cast; ring
        linarith [sub_le_sub_right hs.2 (pts j)]
      exact (hδ (pts j) hpts_j_mem s hs_mem hdist).le
    rw [Real.norm_eq_abs,
      show |pts (j + 1) - pts j| = Δ by
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]; dsimp only [pts]; push_cast; ring,
      mul_comm] at hnorm
    exact hnorm
  have htot : ∑ _ ∈ Finset.range (n + 1), Δ * (ε / (2 * t)) = ε / 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [Δ]; push_cast; field_simp [hn_pos.ne', ht_pos.ne']
  linarith

private lemma stronglyAdapted_optStateProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (a : ℝ) :
    StronglyAdapted ℱ (optStateProcess T a W) := by
  intro t
  let k : ℝ → ℝ := fun s ↦ (a - riccatiP T a s.toNNReal) / riccatiDenom T a s.toNNReal
  have hk_cont : Continuous k :=
    ((continuous_const.sub ((continuous_riccatiP T a).comp continuous_real_toNNReal) :
      Continuous fun s : ℝ ↦ a - riccatiP T a s.toNNReal)).div
      ((continuous_riccatiDenom T a).comp continuous_real_toNNReal)
      fun s ↦ (riccatiDenom_pos T a s.toNNReal).ne'
  let S_n (n : ℕ) (ω : Ω) : ℝ :=
    ∑ j ∈ Finset.range (n + 1),
      ((t : ℝ) / (n + 1 : ℝ)) * k ((j : ℝ) * ((t : ℝ) / (n + 1 : ℝ))) *
        W (min t (((j : ℝ) * ((t : ℝ) / (n + 1 : ℝ))).toNNReal)) ω
  have hS_meas (n : ℕ) : StronglyMeasurable[ℱ t] (S_n n) := by
    let g (j : ℕ) (ω : Ω) : ℝ :=
      ((t : ℝ) / (n + 1 : ℝ)) * k ((j : ℝ) * ((t : ℝ) / (n + 1 : ℝ))) *
        W (min t (((j : ℝ) * ((t : ℝ) / (n + 1 : ℝ))).toNNReal)) ω
    have hS_eq : S_n n = ∑ j ∈ Finset.range (n + 1), g j := by ext ω; simp [S_n, g]
    rw [hS_eq]
    exact Finset.stronglyMeasurable_sum _ fun j _ ↦
      ((hW.adapted _).stronglyMeasurable.mono (ℱ.mono (min_le_left _ _))).const_mul _
  have hS_lim (ω : Ω) : Tendsto (fun n ↦ S_n n ω) atTop
      (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), k s * W s.toNNReal ω)) := by
    refine (riemann_sum_tendsto_intervalIntegral
      (hk_cont.mul ((hc ω).comp continuous_real_toNNReal)) t.coe_nonneg).congr fun n ↦
        Finset.sum_congr rfl fun j hj ↦ ?_
    have hs_le : ((j : ℝ) * ((t : ℝ) / (n + 1 : ℝ))).toNNReal ≤ t := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
      have h1 : (j : ℝ) / (n + 1 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (Finset.mem_range.mp hj).le
      calc (j : ℝ) * ((t : ℝ) / (n + 1 : ℝ)) = ((j : ℝ) / (n + 1 : ℝ)) * (t : ℝ) := by ring
        _ ≤ 1 * (t : ℝ) := mul_le_mul_of_nonneg_right h1 t.coe_nonneg
        _ = t := one_mul _
    dsimp only [Function.comp_apply, Pi.mul_apply]
    rw [min_eq_right hs_le]
    ring
  have hint_sm : StronglyMeasurable[ℱ t]
      (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), k s * W s.toNNReal ω) :=
    stronglyMeasurable_of_tendsto atTop hS_meas (tendsto_pi_nhds.mpr hS_lim)
  exact (hW.adapted t).stronglyMeasurable.add (hint_sm.const_mul (riccatiDenom T a t))

/-- Admissibility of `(optStateProcess T a W, optCtrlProcess T a W)` on any continuous
filtered Brownian space `(ℱ, W, P)` with `W 0 = 0`. -/
theorem isAdmissibleControlPair_optProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW0 : ∀ ω, W 0 ω = 0) (T : ℝ≥0) (a : ℝ) :
    IsAdmissibleControlPair ℱ W P a (optStateProcess T a W) (optCtrlProcess T a W) := by
  have hq_sa := stronglyAdapted_optStateProcess hW hc T a
  have hq_cont (ω : Ω) := continuous_optStatePath T a (hc ω)
  have hu_sa : StronglyAdapted ℱ (optCtrlProcess T a W) := fun t ↦ by
    change StronglyMeasurable[ℱ t] (fun ω ↦ -riccatiP T a t * optStateProcess T a W t ω)
    exact (hq_sa t).const_mul (-riccatiP T a t)
  have hu_cont (ω : Ω) := continuous_optCtrlPath T a (hc ω)
  have hsol (ω : Ω) := solvesPathwiseLinearControlSDE_optPath T a (hc ω) (hW0 ω)
  refine ⟨hW, .of_forall hc, .of_forall hW0,
    hq_sa.isStronglyPredictable_of_continuous hq_cont,
    hu_sa.isStronglyPredictable_of_continuous hu_cont,
    .of_forall hq_cont, .of_forall fun ω ↦ (hsol ω).2.1,
    .of_forall fun ω ↦ (hsol ω).2.2.1, .of_forall fun ω ↦ (hsol ω).2.2.2⟩

private lemma riccatiDenom_le_on_Icc (T : ℝ≥0) (a : ℝ) {t : ℝ≥0} (ht : t ≤ T) :
    riccatiDenom T a t ≤
      riccatiOmega a * Real.cosh ((T : ℝ) * riccatiOmega a) +
        |a| * Real.sinh ((T : ℝ) * riccatiOmega a) := by
  rw [riccatiDenom_def]
  have hθ0 : 0 ≤ ((T : ℝ) - t) * riccatiOmega a :=
    mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht)) (riccatiOmega_pos a).le
  have hθT : ((T : ℝ) - t) * riccatiOmega a ≤ (T : ℝ) * riccatiOmega a :=
    mul_le_mul_of_nonneg_right (by linarith [t.coe_nonneg]) (riccatiOmega_pos a).le
  have hcosh : Real.cosh (((T : ℝ) - t) * riccatiOmega a) ≤
      Real.cosh ((T : ℝ) * riccatiOmega a) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg hθ0,
      abs_of_nonneg (mul_nonneg T.coe_nonneg (riccatiOmega_pos a).le)]
    exact hθT
  have hsinh : |Real.sinh (((T : ℝ) - t) * riccatiOmega a)| ≤
      Real.sinh ((T : ℝ) * riccatiOmega a) := by
    rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hθ0)]; exact Real.sinh_le_sinh.mpr hθT
  have hterm : -(a * Real.sinh (((T : ℝ) - t) * riccatiOmega a)) ≤
      |a| * Real.sinh ((T : ℝ) * riccatiOmega a) :=
    (neg_le_abs _).trans <| (abs_mul a _).symm ▸
      mul_le_mul_of_nonneg_left hsinh (abs_nonneg a)
  linarith [mul_le_mul_of_nonneg_left hcosh (riccatiOmega_pos a).le]

private lemma riccatiP_le_inv (T : ℝ≥0) (a : ℝ) {t : ℝ≥0} (_ht : t ≤ T) :
    riccatiP T a t ≤ 1 / (riccatiOmega a - |a|) := by
  have hω_sub : 0 < riccatiOmega a - |a| := sub_pos.mpr (abs_lt_riccatiOmega a)
  rw [riccatiP_def, div_le_div_iff₀ (riccatiDenom_pos T a t) hω_sub, one_mul]
  set x := ((T : ℝ) - t) * riccatiOmega a
  have hD : (riccatiOmega a - |a|) * Real.cosh x ≤ riccatiDenom T a t := by
    rw [riccatiDenom_def]
    have h1 : a * Real.sinh x ≤ |a| * Real.cosh x :=
      (le_abs_self _).trans <| (abs_mul a (Real.sinh x)).symm ▸
        mul_le_mul_of_nonneg_left (abs_sinh_lt_cosh x).le (abs_nonneg a)
    linarith [show (riccatiOmega a - |a|) * Real.cosh x =
      riccatiOmega a * Real.cosh x - |a| * Real.cosh x by ring]
  have hsinh_le : Real.sinh x ≤ Real.cosh x := (abs_sinh_lt_cosh x).le.trans' (le_abs_self _)
  exact (mul_le_mul_of_nonneg_right hsinh_le hω_sub.le).trans
    ((mul_comm _ _).trans_le hD)

private lemma memLp_sSup_abs_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) :
    MemLp (fun ω ↦ sSup ((fun s ↦ |W s ω|) '' Icc 0 T)) 2 P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h1_bi : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  refine (hW.memLp_sSup_abs_itoIntegral (.of_forall hc) h1_bi T).ae_eq
    ((hW.itoIntegral_one_indist (.of_forall hc)).mono fun ω hω ↦ ?_)
  dsimp only; congr 1; ext y; simp only [mem_image]
  exact ⟨fun ⟨s, hs, hy⟩ ↦ ⟨s, hs, by simpa [hω s] using hy⟩,
    fun ⟨s, hs, hy⟩ ↦ ⟨s, hs, by simpa [hω s] using hy⟩⟩

/-- Square-integrability `MemLp` in `L²((timeMeasure T).prod P)` for `optStateProcess`. -/
theorem memLp_optStateProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW0 : ∀ ω, W 0 ω = 0) (T : ℝ≥0) (a : ℝ) :
    MemLp (Function.uncurry (optStateProcess T a W)) 2 ((timeMeasure T).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hadm := isAdmissibleControlPair_optProcess hW hc hW0 T a
  have hmeas : AEStronglyMeasurable (Function.uncurry (optStateProcess T a W))
      ((timeMeasure T).prod P) :=
    (hadm.isStronglyPredictable_q.mono ℱ.predictable_le_prod).aestronglyMeasurable
  let ω₀ := riccatiOmega a
  let C_D := ω₀ * Real.cosh ((T : ℝ) * ω₀) + |a| * Real.sinh ((T : ℝ) * ω₀)
  let C_k := (|a| + 1 / (ω₀ - |a|)) / (ω₀ - |a|)
  let C := 1 + C_D * (T : ℝ) * C_k
  let M (ω : Ω) : ℝ := sSup ((fun s ↦ |W s ω|) '' Icc 0 T)
  have hM_lp : MemLp (fun p : ℝ≥0 × Ω ↦ C * M p.2) 2 ((timeMeasure T).prod P) :=
    ((memLp_sSup_abs_brownian hW hc T).const_mul C).comp_snd (timeMeasure T)
  refine hM_lp.mono hmeas ((ae_mem_Ioc_timeMeasure_prod T P).mono fun ⟨t, ω⟩ ht ↦ ?_)
  have hω_sub : 0 < ω₀ - |a| := sub_pos.mpr (abs_lt_riccatiOmega a)
  have hbdd (s : ℝ≥0) (hs : s ≤ T) : |W s ω| ≤ M ω :=
    le_csSup (isCompact_Icc.image (hc ω).abs).bddAbove ⟨s, ⟨bot_le, hs⟩, rfl⟩
  have hint_le : |∫ s in (0 : ℝ)..(t : ℝ),
      ((a - riccatiP T a s.toNNReal) / riccatiDenom T a s.toNNReal) * W s.toNNReal ω| ≤
      (T : ℝ) * C_k * M ω := by
    refine (intervalIntegral.abs_integral_le_integral_abs t.coe_nonneg).trans ?_
    have hcont_abs : Continuous fun s : ℝ ↦
        |((a - riccatiP T a s.toNNReal) / riccatiDenom T a s.toNNReal) * W s.toNNReal ω| :=
      (((continuous_const.sub ((continuous_riccatiP T a).comp continuous_real_toNNReal)).div
        ((continuous_riccatiDenom T a).comp continuous_real_toNNReal)
        fun s ↦ (riccatiDenom_pos T a s.toNNReal).ne').mul
        ((hc ω).comp continuous_real_toNNReal)).abs
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (b := (t : ℝ))
      (f := fun s : ℝ ↦
        |((a - riccatiP T a s.toNNReal) / riccatiDenom T a s.toNNReal) * W s.toNNReal ω|)
      (g := fun _ : ℝ ↦ C_k * M ω) t.coe_nonneg
      (hcont_abs.intervalIntegrable 0 (t : ℝ)) (continuous_const.intervalIntegrable 0 (t : ℝ))
      fun s hs ↦ ?_
    · refine hmono.trans ?_
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      calc (t : ℝ) * (C_k * M ω) ≤ (T : ℝ) * (C_k * M ω) :=
            mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht.2)
              (mul_nonneg (div_nonneg (by positivity) hω_sub.le)
                (le_trans (abs_nonneg _) (hbdd 0 bot_le)))
        _ = (T : ℝ) * C_k * M ω := by ring
    · have hs_le : s.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]
        exact hs.2.trans (NNReal.coe_le_coe.mpr ht.2)
      rw [abs_mul]
      refine mul_le_mul ?_ (hbdd s.toNNReal hs_le) (abs_nonneg _) (by positivity)
      rw [abs_div, abs_of_pos (riccatiDenom_pos T a s.toNNReal)]
      refine div_le_div₀ (by positivity) ?_ hω_sub
        ((riccatiOmega_sub_abs_le_riccatiDenomReal T a s.toNNReal).trans_eq
          (riccatiDenomReal_coe T a s.toNNReal))
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (riccatiP_nonneg a hs_le)]
      linarith [riccatiP_le_inv T a hs_le]
  have hD_le := riccatiDenom_le_on_Icc T a ht.2
  have hD_nn : 0 ≤ riccatiDenom T a t := (riccatiDenom_pos T a t).le
  have hval : |optStateProcess T a W t ω| ≤ C * M ω := by
    rw [optStateProcess_def, optStatePath_def]
    calc |W t ω + riccatiDenom T a t *
            ∫ s in (0 : ℝ)..(t : ℝ),
              ((a - riccatiP T a s.toNNReal) / riccatiDenom T a s.toNNReal) * W s.toNNReal ω|
        ≤ |W t ω| + riccatiDenom T a t * |∫ s in (0 : ℝ)..(t : ℝ),
            ((a - riccatiP T a s.toNNReal) / riccatiDenom T a s.toNNReal) * W s.toNNReal ω| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg hD_nn])
      _ ≤ M ω + C_D * ((T : ℝ) * C_k * M ω) :=
          add_le_add (hbdd t ht.2) (mul_le_mul hD_le hint_le (abs_nonneg _) (hD_nn.trans hD_le))
      _ = C * M ω := by dsimp only [C]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Function.uncurry_apply_pair]
  exact hval.trans (le_abs_self _)

/-- Square-integrability `MemLp` in `L²((timeMeasure T).prod P)` for `optCtrlProcess`. -/
theorem memLp_optCtrlProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW0 : ∀ ω, W 0 ω = 0) (T : ℝ≥0) (a : ℝ) :
    MemLp (Function.uncurry (optCtrlProcess T a W)) 2 ((timeMeasure T).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hadm := isAdmissibleControlPair_optProcess hW hc hW0 T a
  have hmeas : AEStronglyMeasurable (Function.uncurry (optCtrlProcess T a W))
      ((timeMeasure T).prod P) :=
    (hadm.isStronglyPredictable_u.mono ℱ.predictable_le_prod).aestronglyMeasurable
  let C_p := 1 / (riccatiOmega a - |a|)
  have hC_p : 0 < C_p := one_div_pos.mpr (sub_pos.mpr (abs_lt_riccatiOmega a))
  refine ((memLp_optStateProcess hW hc hW0 T a).const_mul C_p).mono hmeas
    ((ae_mem_Ioc_timeMeasure_prod T P).mono fun ⟨t, ω⟩ ht ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Function.uncurry_apply_pair,
    Function.uncurry_apply_pair, optCtrlProcess_def, optCtrlPath_def, optStateProcess_def,
    abs_mul, abs_neg, abs_of_nonneg (riccatiP_nonneg a ht.2), abs_mul, abs_of_nonneg hC_p.le]
  exact mul_le_mul_of_nonneg_right (riccatiP_le_inv T a ht.2) (abs_nonneg _)

private lemma brownianIntegrable_ite_le_two_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] (T : ℝ≥0) {q : ℝ≥0 → Ω → ℝ}
    (hq_pred : IsStronglyPredictable ℱ q)
    (hq_lp : MemLp (Function.uncurry q) 2 ((timeMeasure T).prod P)) :
    BrownianIntegrable ℱ P (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then
      2 * q s ω else 0) := by
  have hpred : IsStronglyPredictable ℱ
      (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then 2 * q s ω else 0) :=
    (hq_pred.const_mul 2).ite_le (isStoppingTime_const ℱ T)
  refine ⟨hpred, fun S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  refine (memLp_two_iff_integrable_sq
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable).mpr ?_
  have hres_le : (timeMeasure S).restrict (Ioc 0 T) ≤ timeMeasure T := by
    rw [timeMeasure_restrict]; exact timeMeasure_le_of_le (min_le_left _ _)
  have hint_res : Integrable (fun p : ℝ≥0 × Ω ↦ (2 * q p.1 p.2) ^ 2)
      (((timeMeasure S).restrict (Ioc 0 T)).prod P) :=
    (hq_lp.const_mul 2).integrable_sq.mono_measure (Measure.prod_mono hres_le le_rfl)
  have heq_ind : (fun p : ℝ≥0 × Ω ↦
      (if (p.1 : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then 2 * q p.1 p.2 else 0) ^ 2) =ᵐ[
        (timeMeasure S).prod P]
      (Ioc 0 T ×ˢ (univ : Set Ω)).indicator (fun p : ℝ≥0 × Ω ↦ (2 * q p.1 p.2) ^ 2) := by
    filter_upwards [ae_mem_Ioc_timeMeasure_prod S P] with ⟨s, ω⟩ hs
    by_cases hst : s ≤ T
    · rw [ite_eq_left (WithTop.coe_le_coe.mpr hst),
        indicator_of_mem (show (s, ω) ∈ Ioc 0 T ×ˢ univ from ⟨⟨hs.1, hst⟩, trivial⟩)]
    · rw [ite_eq_right (fun h ↦ hst (WithTop.coe_le_coe.mp h)),
        zero_pow two_ne_zero,
        indicator_of_notMem (show (s, ω) ∉ Ioc 0 T ×ˢ univ from fun hmem ↦ hst hmem.1.2)]
  have hint_ind : Integrable
      ((Ioc 0 T ×ˢ (univ : Set Ω)).indicator (fun p : ℝ≥0 × Ω ↦ (2 * q p.1 p.2) ^ 2))
      ((timeMeasure S).prod P) := by
    have hprod_eq : ((timeMeasure S).restrict (Ioc 0 T)).prod P =
        ((timeMeasure S).prod P).restrict (Ioc 0 T ×ˢ univ) := by
      rw [← Measure.restrict_univ (μ := P), Measure.prod_restrict, Measure.restrict_univ]
    rw [hprod_eq] at hint_res
    exact (integrable_indicator_iff (measurableSet_Ioc.prod MeasurableSet.univ)).mpr hint_res
  exact hint_ind.congr heq_ind.symm

/-- Exact completion-of-squares identity for any finite-cost admissible control pair `(q, u)`
on `[0, T]`:
$$\mathbb{E}\!\left[\int_0^T (q^2 + u^2)\,ds\right]
  = S_{\mathrm{opt}}(a) + \mathbb{E}\!\left[\int_0^T (u + p\,q)^2\,ds\right].$$ -/
theorem expectedCost_eq_optCost_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {T : ℝ≥0} {a : ℝ}
    {q u : ℝ≥0 → Ω → ℝ} (h : IsAdmissibleControlPair ℱ W P a q u)
    (hfin : expectedCostENN T q u P < ⊤) :
    expectedCost T q u P = optCost T a +
      ∫ p : ℝ≥0 × Ω, (u p.1 p.2 + riccatiP T a p.1 * q p.1 p.2) ^ 2
        ∂((timeMeasure T).prod P) := by
  have := (h.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hq_lp, hu_lp⟩ :=
    (expectedCostENN_lt_top_iff_memLp h.isStronglyPredictable_q h.isStronglyPredictable_u).mp hfin
  have hIto := h.isItoProcess
  have hF : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) := by
    simpa only [id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
    ext x; simp [pow_one, mul_comm]
  have hd2 : deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by
    rw [hd1]; ext x; simp
  have hcomp := hIto.comp_contDiff hF
  have hW := hIto.isFilteredPreBrownian
  let H_diff : ℝ≥0 → Ω → ℝ := fun s ω ↦ 2 * q s ω
  let HT : ℝ≥0 → Ω → ℝ := fun s ω ↦
    if (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then 2 * q s ω else 0
  have hHT_bi := brownianIntegrable_ite_le_two_mul T h.isStronglyPredictable_q hq_lp
  have hloc_diff : LocallyBrownianIntegrable ℱ P H_diff := by
    simpa only [H_diff, hd1, mul_one, Pi.one_apply] using hcomp.locallyBrownianIntegrable_diff
  have hstop_ind := hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist
    h.ae_continuous_W hloc_diff (isStoppingTime_const ℱ T) hHT_bi
  let f : ℝ≥0 → Ω → ℝ := fun s ω ↦ 2 * a * q s ω ^ 2 + 2 * q s ω * u s ω + 1
  have hf_int : Integrable (Function.uncurry f) ((timeMeasure T).prod P) := by
    have hf_eq : Function.uncurry f = fun p : ℝ≥0 × Ω ↦
        2 * a * (Function.uncurry q p) ^ 2 + 2 * (Function.uncurry q p * Function.uncurry u p) +
          1 := by ext ⟨s, ω⟩; simp only [Function.uncurry_apply_pair, f]; ring
    rw [hf_eq]
    exact ((hq_lp.integrable_sq.const_mul (2 * a)).add
      ((hq_lp.integrable_mul hu_lp).const_mul 2)).add (integrable_const 1)
  have hmoment (t : ℝ≥0) (ht : t ≤ T) :
      ∫ ω, q t ω ^ 2 ∂P = ∫ p : ℝ≥0 × Ω, Function.uncurry f p ∂((timeMeasure t).prod P) := by
    have hf_int_t := hf_int.mono_measure (Measure.prod_mono (timeMeasure_le_of_le ht) le_rfl)
    have hInt_omega : Integrable (fun ω ↦ ∫ s in Ioc 0 t, f s ω ∂nnvolume) P := by
      simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry_apply_pair] using
        hf_int_t.integral_prod_right
    have hIto_t : Integrable (hW.itoIntegral HT t) P :=
      (hW.memLp_itoIntegral h.ae_continuous_W hHT_bi t).integrable one_le_two
    have hae_q2 : (fun ω ↦ q t ω ^ 2) =ᵐ[P]
        fun ω ↦ (∫ s in Ioc 0 t, f s ω ∂nnvolume) + hW.itoIntegral HT t ω := by
      filter_upwards [h.ae_zero_q, hcomp.eq_indist.ae_eq_eval t, hstop_ind.ae_eq_eval t]
        with ω hq0 hce hs
      have hce' : q t ω ^ 2 = q 0 ω ^ 2 +
          (∫ s in Ioc 0 t, (deriv (fun x ↦ x ^ 2) (q s ω) * (a * q s ω + u s ω) +
            1 / 2 * deriv (deriv (fun x ↦ x ^ 2)) (q s ω) * 1 ^ 2) ∂nnvolume) +
          hW.localItoIntegral (fun s ω' ↦ deriv (fun x ↦ x ^ 2) (q s ω') * 1) t ω := by
        simpa only [Pi.one_apply] using hce
      have hs' : hW.localItoIntegral H_diff t ω = hW.itoIntegral HT t ω := by
        have hs0 : stoppedProcess (hW.localItoIntegral H_diff) (fun _ ↦ (T : WithTop ℝ≥0)) t ω =
            hW.itoIntegral HT t ω := hs
        rwa [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0))
          (WithTop.coe_le_coe.mpr ht)] at hs0
      have hf_eq : (fun s ↦ deriv (fun x ↦ x ^ 2) (q s ω) * (a * q s ω + u s ω) +
          1 / 2 * deriv (deriv (fun x ↦ x ^ 2)) (q s ω) * 1 ^ 2) = fun s ↦ f s ω := by
        ext s; rw [hd2, hd1]; dsimp only [f]; ring
      have hloc_eq : hW.localItoIntegral (fun s ω' ↦ deriv (fun x ↦ x ^ 2) (q s ω') * 1) t ω =
          hW.localItoIntegral H_diff t ω := by simp only [hd1, mul_one, H_diff]
      rw [hq0, zero_pow two_ne_zero, zero_add, hf_eq, hloc_eq] at hce'
      exact hce'.trans (by rw [hs'])
    rw [integral_congr_ae hae_q2, integral_add hInt_omega hIto_t,
      hW.integral_itoIntegral_eq_zero h.ae_continuous_W hHT_bi t, add_zero,
      integral_prod_symm (Function.uncurry f) hf_int_t]
    simp only [timeMeasure_def, ← nnvolume_def, Function.uncurry_apply_pair]
  let φ : ℝ≥0 → ℝ := fun t ↦ riccatiOmega a ^ 2 / riccatiDenom T a t ^ 2
  have hφ_cont : Continuous φ :=
    continuous_const.div ((continuous_riccatiDenom T a).pow 2)
      fun t ↦ pow_ne_zero 2 (riccatiDenom_pos T a t).ne'
  have hφ_nonneg (t : ℝ≥0) : 0 ≤ φ t := by dsimp only [φ]; positivity
  have hφ_le (t : ℝ≥0) : φ t ≤ riccatiOmega a ^ 2 / (riccatiOmega a - |a|) ^ 2 := by
    dsimp only [φ]
    have hω_sub : 0 < riccatiOmega a - |a| := sub_pos.mpr (abs_lt_riccatiOmega a)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hω_sub 2)
      (pow_le_pow_left₀ hω_sub.le (riccatiOmega_sub_abs_le_riccatiDenomReal T a t) 2)
  have hφ_int_Ioc (s : ℝ≥0) (hs : s ≤ T) :
      (∫ t in Ioc s T, φ t ∂nnvolume) = riccatiP T a s := by
    rw [integral_Ioc_sub_nnvolume_eq_intervalIntegral hs]
    have hftc : ∫ t in (s : ℝ)..(T : ℝ),
        (riccatiOmega a ^ 2 / riccatiDenomReal T a t ^ 2) =
        (-riccatiPReal T a (T : ℝ)) - (-riccatiPReal T a (s : ℝ)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u ↦ -riccatiPReal T a u)
        (f' := fun u ↦ riccatiOmega a ^ 2 / riccatiDenomReal T a u ^ 2)
        (fun u _ ↦ by
          have hd := (hasDerivAt_riccatiPReal_sq T a u).neg
          rw [neg_neg] at hd
          exact hd)
        ((Continuous.div continuous_const ((continuous_riccatiDenomReal T a).pow 2)
          (fun u ↦ pow_ne_zero 2 (riccatiDenomReal_pos T a u).ne')).intervalIntegrable _ _)
    have hcongr : ∫ t in (s : ℝ)..(T : ℝ), φ t.toNNReal =
        ∫ t in (s : ℝ)..(T : ℝ), (riccatiOmega a ^ 2 / riccatiDenomReal T a t ^ 2) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (NNReal.coe_le_coe.mpr hs)] at ht
        dsimp only [φ]
        rw [← riccatiDenomReal_coe, Real.coe_toNNReal t (s.coe_nonneg.trans ht.1)]
    rw [hcongr, hftc, riccatiPReal_T, riccatiPReal_coe, neg_zero, zero_sub, neg_neg]
  let g : ℝ≥0 → ℝ := fun s ↦ ∫ ω, f s ω ∂P
  have hg_int : Integrable g (timeMeasure T) := hf_int.integral_prod_left
  have hmoment_g (t : ℝ≥0) (ht : t ≤ T) :
      ∫ ω, q t ω ^ 2 ∂P = ∫ s in Ioc 0 t, g s ∂nnvolume := by
    rw [hmoment t ht,
      integral_prod (Function.uncurry f)
        (hf_int.mono_measure (Measure.prod_mono (timeMeasure_le_of_le ht) le_rfl)),
      timeMeasure_def, ← nnvolume_def]
    rfl
  let M_φ := riccatiOmega a ^ 2 / (riccatiOmega a - |a|) ^ 2
  have hM_φ : 0 ≤ M_φ := by positivity
  let F : ℝ≥0 × ℝ≥0 → ℝ := fun p ↦ if p.2 ≤ p.1 then φ p.1 * g p.2 else 0
  have hF_aes : AEStronglyMeasurable F ((timeMeasure T).prod (timeMeasure T)) :=
    ((hφ_cont.measurable.comp measurable_fst).aestronglyMeasurable.mul
      (hg_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).indicator
      (isClosed_le continuous_snd continuous_fst).measurableSet |>.congr (.of_forall fun ⟨t, s⟩ ↦ by
        by_cases hst : s ≤ t <;> simp [F, hst])
  have hF_int : Integrable F ((timeMeasure T).prod (timeMeasure T)) := by
    refine ((integrable_const M_φ).mul_prod hg_int.norm).mono' hF_aes (.of_forall fun ⟨t, s⟩ ↦ ?_)
    dsimp only [F]; split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nonneg t)]
      exact mul_le_mul_of_nonneg_right (hφ_le t) (abs_nonneg _)
    · rw [norm_zero]; exact mul_nonneg hM_φ (norm_nonneg _)
  have hLHS_int : Integrable (fun p : ℝ≥0 × Ω ↦ φ p.1 * q p.1 p.2 ^ 2)
      ((timeMeasure T).prod P) := by
    refine (hq_lp.integrable_sq.const_mul M_φ).mono'
      (((hφ_cont.measurable.comp measurable_fst).aestronglyMeasurable).mul
        hq_lp.integrable_sq.aestronglyMeasurable) (.of_forall fun ⟨t, ω⟩ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nonneg t), abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hφ_le t) (sq_nonneg _)
  have hae_time : ∀ᵐ t : ℝ≥0 ∂(timeMeasure T), t ∈ Ioc 0 T := by
    rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
  have hF_lhs : ∫ p, F p ∂((timeMeasure T).prod (timeMeasure T)) =
      ∫ p : ℝ≥0 × Ω, φ p.1 * q p.1 p.2 ^ 2 ∂((timeMeasure T).prod P) := by
    rw [integral_prod F hF_int, integral_prod (fun p : ℝ≥0 × Ω ↦ φ p.1 * q p.1 p.2 ^ 2) hLHS_int]
    refine integral_congr_ae (hae_time.mono fun t ht ↦ ?_)
    dsimp only
    have h2 : (fun s : ℝ≥0 ↦ F (t, s)) = (Iic t).indicator (fun s ↦ φ t * g s) := by
      ext s; by_cases hst : s ≤ t <;> simp [F, hst]
    rw [h2, integral_indicator measurableSet_Iic, timeMeasure_def, ← nnvolume_def,
      Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le ht.2,
      integral_const_mul, ← hmoment_g t ht.2, integral_const_mul]
  have hRHS_int : Integrable (fun p : ℝ≥0 × Ω ↦ riccatiP T a p.1 * f p.1 p.2)
      ((timeMeasure T).prod P) := by
    let M_p := 1 / (riccatiOmega a - |a|)
    refine (hf_int.norm.const_mul M_p).mono'
      ((((continuous_riccatiP T a).measurable.comp measurable_fst).aestronglyMeasurable).mul
        hf_int.aestronglyMeasurable) ((ae_mem_Ioc_timeMeasure_prod T P).mono fun ⟨t, ω⟩ ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (riccatiP_nonneg a ht.2)]
    exact mul_le_mul_of_nonneg_right (riccatiP_le_inv T a ht.2) (abs_nonneg _)
  have hF_rhs : ∫ p, F p ∂((timeMeasure T).prod (timeMeasure T)) =
      ∫ p : ℝ≥0 × Ω, riccatiP T a p.1 * f p.1 p.2 ∂((timeMeasure T).prod P) := by
    rw [integral_prod_symm F hF_int,
      integral_prod (fun p : ℝ≥0 × Ω ↦ riccatiP T a p.1 * f p.1 p.2) hRHS_int]
    refine integral_congr_ae (hae_time.mono fun s hs ↦ ?_)
    dsimp only
    have hind_eq : (fun t : ℝ≥0 ↦ F (t, s)) = (Ici s).indicator (fun t ↦ φ t * g s) := by
      ext t; by_cases hst : s ≤ t <;> simp [F, hst]
    have hIci_ae : (Ici s).indicator (fun t ↦ φ t * g s) =ᵐ[timeMeasure T]
        (Ioi s).indicator (fun t ↦ φ t * g s) := by
      have hnull : timeMeasure T {s} = 0 := by
        rw [timeMeasure_def]
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (by
          rw [← nnvolume_def, nnvolume_apply, Set.image_singleton, Real.volume_singleton]))
          bot_le
      filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
      by_cases hts : t = s
      · exact absurd hts ht
      · by_cases hle : s ≤ t
        · have hlt : s < t := lt_of_le_of_ne hle (Ne.symm hts)
          rw [indicator_of_mem (mem_Ici.mpr hle), indicator_of_mem (mem_Ioi.mpr hlt)]
        · rw [indicator_of_notMem (show t ∉ Ici s from hle),
            indicator_of_notMem (show t ∉ Ioi s from fun hlt ↦ hle (mem_Ioi.mp hlt).le)]
    have hinter : Ioi s ∩ Ioc 0 T = Ioc s T := by
      ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]; constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, hs.1.trans h1, h2⟩
    have hinner : ∫ t, F (t, s) ∂(timeMeasure T) = riccatiP T a s * g s := by
      rw [hind_eq, integral_congr_ae hIci_ae, integral_indicator measurableSet_Ioi,
        timeMeasure_def, ← nnvolume_def, Measure.restrict_restrict measurableSet_Ioi,
        hinter, integral_mul_const, hφ_int_Ioc s hs.2]
    rw [hinner]; dsimp only [g]; rw [integral_const_mul]
  have hdiff_zero : ∫ p : ℝ≥0 × Ω,
      (φ p.1 * q p.1 p.2 ^ 2 - riccatiP T a p.1 * f p.1 p.2) ∂((timeMeasure T).prod P) = 0 := by
    rw [integral_sub hLHS_int hRHS_int, ← hF_lhs, ← hF_rhs, sub_self]
  have hp_int : Integrable (fun p : ℝ≥0 × Ω ↦ riccatiP T a p.1) ((timeMeasure T).prod P) := by
    let M_p := 1 / (riccatiOmega a - |a|)
    exact ((integrable_const M_p).mono' (continuous_riccatiP T a).measurable.aestronglyMeasurable
      (hae_time.mono fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (riccatiP_nonneg a ht.2)]
        exact riccatiP_le_inv T a ht.2)).comp_fst P
  have hrem_int : Integrable (fun p : ℝ≥0 × Ω ↦ (u p.1 p.2 + riccatiP T a p.1 * q p.1 p.2) ^ 2)
      ((timeMeasure T).prod P) := by
    let M_p := 1 / (riccatiOmega a - |a|)
    have hqu_lp : MemLp (fun p : ℝ≥0 × Ω ↦ riccatiP T a p.1 * q p.1 p.2) 2
        ((timeMeasure T).prod P) :=
      (hq_lp.const_mul M_p).mono
        ((((continuous_riccatiP T a).measurable.comp measurable_fst).aestronglyMeasurable).mul
          hq_lp.aestronglyMeasurable) ((ae_mem_Ioc_timeMeasure_prod T P).mono fun ⟨t, ω⟩ ht ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (riccatiP_nonneg a ht.2),
          abs_of_nonneg (one_div_nonneg.mpr (sub_pos.mpr (abs_lt_riccatiOmega a)).le)]
        exact mul_le_mul_of_nonneg_right (riccatiP_le_inv T a ht.2) (abs_nonneg _))
    exact (hu_lp.add hqu_lp).integrable_sq
  have hcost_eq := expectedCost_eq_integral_prod h.isStronglyPredictable_q
    h.isStronglyPredictable_u hq_lp hu_lp
  have hopt_eq : optCost T a =
      ∫ p : ℝ≥0 × Ω, riccatiP T a p.1 ∂((timeMeasure T).prod P) := by
    rw [optCost_eq_integral_riccatiP, integral_prod _ hp_int]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, timeMeasure_def, ← nnvolume_def]
  have halg : ∫ p : ℝ≥0 × Ω,
      ((q p.1 p.2 ^ 2 + u p.1 p.2 ^ 2) -
        (riccatiP T a p.1 + (u p.1 p.2 + riccatiP T a p.1 * q p.1 p.2) ^ 2))
      ∂((timeMeasure T).prod P) = 0 := by
    rw [← hdiff_zero]
    refine integral_congr_ae (.of_forall fun ⟨t, ω⟩ ↦ ?_)
    dsimp only [f, φ]; rw [riccatiOmega_sq_div_denom_sq T a t]; ring
  have hcost_int : Integrable (fun p : ℝ≥0 × Ω ↦ q p.1 p.2 ^ 2 + u p.1 p.2 ^ 2)
      ((timeMeasure T).prod P) :=
    hq_lp.integrable_sq.add hu_lp.integrable_sq
  have hint_rhs : Integrable (fun p : ℝ≥0 × Ω ↦
      riccatiP T a p.1 + (u p.1 p.2 + riccatiP T a p.1 * q p.1 p.2) ^ 2)
      ((timeMeasure T).prod P) := hp_int.add hrem_int
  rw [integral_sub hcost_int hint_rhs, integral_add hp_int hrem_int] at halg
  linarith

/-- Lower bound `optCost T a ≤ expectedCost T q u P` for any finite-cost admissible pair. -/
theorem optCost_le_expectedCost {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {T : ℝ≥0} {a : ℝ}
    {q u : ℝ≥0 → Ω → ℝ} (h : IsAdmissibleControlPair ℱ W P a q u)
    (hfin : expectedCostENN T q u P < ⊤) :
    optCost T a ≤ expectedCost T q u P := by
  rw [expectedCost_eq_optCost_add h hfin]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Universal `ℝ≥0∞` LQR optimality bound: `ENNReal.ofReal (optCost T a) ≤ expectedCostENN T q u P`
for every admissible control pair `(q, u)`. -/
theorem ofReal_optCost_le_expectedCostENN {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {T : ℝ≥0} {a : ℝ}
    {q u : ℝ≥0 → Ω → ℝ} (h : IsAdmissibleControlPair ℱ W P a q u) :
    ENNReal.ofReal (optCost T a) ≤ expectedCostENN T q u P := by
  by_cases hfin : expectedCostENN T q u P < ⊤
  · rw [← ENNReal.ofReal_toReal hfin.ne, ← expectedCost_def]
    exact ENNReal.ofReal_le_ofReal (optCost_le_expectedCost h hfin)
  · rw [not_lt, top_le_iff] at hfin; rw [hfin]; exact le_top

/-- Exact optimality: `(optStateProcess T a W, optCtrlProcess T a W)` achieves `optCost T a`. -/
theorem expectedCost_optProcess_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW0 : ∀ ω, W 0 ω = 0) (T : ℝ≥0) (a : ℝ) :
    expectedCost T (optStateProcess T a W) (optCtrlProcess T a W) P = optCost T a := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hadm := isAdmissibleControlPair_optProcess hW hc hW0 T a
  have hfin : expectedCostENN T (optStateProcess T a W) (optCtrlProcess T a W) P < ⊤ :=
    (expectedCostENN_lt_top_iff_memLp hadm.isStronglyPredictable_q
      hadm.isStronglyPredictable_u).mpr
      ⟨memLp_optStateProcess hW hc hW0 T a, memLp_optCtrlProcess hW hc hW0 T a⟩
  rw [expectedCost_eq_optCost_add hadm hfin]
  have hzero : (fun p : ℝ≥0 × Ω ↦
      (optCtrlProcess T a W p.1 p.2 + riccatiP T a p.1 * optStateProcess T a W p.1 p.2) ^ 2) =
      fun _ ↦ (0 : ℝ) := by
    ext ⟨t, ω⟩; simp [optCtrlProcess_def, optCtrlPath_def, optStateProcess_def]
  rw [hzero, integral_zero, add_zero]

/-- Extended-nonnegative exact optimality for `(optStateProcess T a W, optCtrlProcess T a W)`. -/
theorem expectedCostENN_optProcess_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ ω, Continuous (fun t ↦ W t ω))
    (hW0 : ∀ ω, W 0 ω = 0) (T : ℝ≥0) (a : ℝ) :
    expectedCostENN T (optStateProcess T a W) (optCtrlProcess T a W) P =
      ENNReal.ofReal (optCost T a) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hadm := isAdmissibleControlPair_optProcess hW hc hW0 T a
  have hfin : expectedCostENN T (optStateProcess T a W) (optCtrlProcess T a W) P < ⊤ :=
    (expectedCostENN_lt_top_iff_memLp hadm.isStronglyPredictable_q
      hadm.isStronglyPredictable_u).mpr
      ⟨memLp_optStateProcess hW hc hW0 T a, memLp_optCtrlProcess hW hc hW0 T a⟩
  rw [← expectedCost_optProcess_eq hW hc hW0 T a, expectedCost_def, ENNReal.ofReal_toReal hfin.ne]

end OptimalStrategyAndVerification

end Papers.arxiv_2109_06350

end
