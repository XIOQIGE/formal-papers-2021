module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Richards, Edgar Dobriban, Patrick
   Rebeschini, "Comparing Classes of Estimators: When does Gradient Descent Beat Ridge
   Regression in Linear Models?", arXiv:2108.11872, https://arxiv.org/abs/2108.11872. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_11872.Setup

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Individual Class Excess Risk Bounds for Gradient Descent

Formalization of the excess risk bounds for finite classes of fixed-stepsize gradient descent
estimators in both the fine and coarse discretization regimes, together with the continuous
matching iteration count function $t^{\star}(u)$ and sharp logarithmic inequalities.

## Main declarations

- `Papers.arxiv_2108_11872.optIterCount`: continuous gradient descent iteration count
  $t^{\star}(u) = \log(1 + u / \lambda_{\star}) / (-\log(1 - \eta u))$ (with continuous
  extension $(\eta \lambda_{\star})^{-1}$ at $u = 0$).
- `Papers.arxiv_2108_11872.gdErrorFun`: spectral error profile $G^{\mathrm{GD}}(s)$ for
  gradient descent in the fine discretization regime.
- `Papers.arxiv_2108_11872.coarseGDErrorFun`: spectral error profile
  $G^{\mathrm{Coarse\ GD}}(s)$ for gradient descent in the coarse discretization regime.
- `Papers.arxiv_2108_11872.excessRisk_gdShrinker`: exact spectral excess risk identity for the
  $t$-step gradient descent shrinker.
- `Papers.arxiv_2108_11872.rpow_optIterCount_eq`: matching shrinker identity
  $(1 - \eta u)^{t^{\star}(u)} = \lambda_{\star} / (\lambda_{\star} + u)$.
- `Papers.arxiv_2108_11872.inv_sqrt_le_log_one_add_div`,
  `Papers.arxiv_2108_11872.log_one_add_div_le_inv_sqrt`: two-sided square-root bounds for
  $\log(1 + x) / x$ on $(0, \infty)$.
- `Papers.arxiv_2108_11872.optIterCount_antitoneOn`,
  `Papers.arxiv_2108_11872.optIterCount_sub_le`: monotonicity and discretization-limit bound for
  $t^{\star}(u)$.
- `Papers.arxiv_2108_11872.gd_fine_discretization_upper`,
  `Papers.arxiv_2108_11872.gd_fine_discretization_lower`: upper and lower excess risk bounds for
  gradient descent in the fine discretization regime.
- `Papers.arxiv_2108_11872.gd_coarse_discretization_upper`: upper excess risk bound for gradient
  descent in the coarse discretization regime.

## Source correspondence

- Fine-discretization error function and upper/lower excess risk bounds: Section 2.1.2 and
  Appendix B.7.1.
- Coarse-discretization error function and upper excess risk bound: Appendix A.5.2 and
  Appendix B.7.2.
- Matching iteration count $t^{\star}(u)$ and discretization limit bound: Appendix B.7 and
  Appendix B.7.3.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2108_11872

/-! ### Matching Iteration Count, Spectral Error Functions, and GD Excess Risk -/

section DefinitionsAndIdentities

/-- Continuous gradient descent iteration count
$t^{\star}(u) = \log(1 + u / \lambda_{\star}) / (-\log(1 - \eta u))$ matching the ridge
shrinkage factor at eigenvalue $u$, extended continuously at $u = 0$ by
$(\eta \lambda_{\star})^{-1}$. -/
def optIterCount (lamStar η u : ℝ) : ℝ :=
  if u = 0 then (η * lamStar)⁻¹ else Real.log (1 + u / lamStar) / (-Real.log (1 - η * u))

theorem optIterCount_def (lamStar η u : ℝ) :
    optIterCount lamStar η u =
      if u = 0 then (η * lamStar)⁻¹
      else Real.log (1 + u / lamStar) / (-Real.log (1 - η * u)) :=
  rfl

@[grind =]
theorem optIterCount_apply (lamStar η u : ℝ) :
    optIterCount lamStar η u =
      if u = 0 then (η * lamStar)⁻¹
      else Real.log (1 + u / lamStar) / (-Real.log (1 - η * u)) :=
  rfl

@[simp]
theorem optIterCount_zero (lamStar η : ℝ) :
    optIterCount lamStar η 0 = (η * lamStar)⁻¹ := by
  rw [optIterCount]
  split_ifs with h
  · rfl
  · exact False.elim (h rfl)

theorem optIterCount_of_ne_zero {lamStar η u : ℝ} (hu : u ≠ 0) :
    optIterCount lamStar η u = Real.log (1 + u / lamStar) / (-Real.log (1 - η * u)) := by
  rw [optIterCount]
  split_ifs with h
  · exact False.elim (hu h)
  · rfl

/-- Spectral error profile $G^{\mathrm{GD}}(s)$ governing the excess risk of gradient descent
in the fine discretization regime. -/
def gdErrorFun (lamStar η s : ℝ) : ℝ :=
  if lamStar < s then lamStar / s ^ 2
  else if η * lamStar ^ 2 < s then s ^ 3 / lamStar ^ 4
  else η ^ 2 * s

theorem gdErrorFun_def (lamStar η s : ℝ) :
    gdErrorFun lamStar η s =
      if lamStar < s then lamStar / s ^ 2
      else if η * lamStar ^ 2 < s then s ^ 3 / lamStar ^ 4
      else η ^ 2 * s :=
  rfl

@[grind =]
theorem gdErrorFun_apply (lamStar η s : ℝ) :
    gdErrorFun lamStar η s =
      if lamStar < s then lamStar / s ^ 2
      else if η * lamStar ^ 2 < s then s ^ 3 / lamStar ^ 4
      else η ^ 2 * s :=
  rfl

@[simp]
theorem gdErrorFun_zero {lamStar η : ℝ} (hlam : 0 < lamStar) (hη : 0 ≤ η) :
    gdErrorFun lamStar η 0 = 0 := by
  rw [gdErrorFun]
  have h1 : 0 ≤ η * lamStar ^ 2 := by positivity
  split_ifs <;> linarith

/-- Piecewise evaluation of `gdErrorFun` ordered from lower to upper spectral intervals when
$\eta \lambda_{\star}^2 \le \lambda_{\star}$. -/
theorem gdErrorFun_eq_piecewise_of_le {lamStar η s : ℝ}
    (hηlam : η * lamStar ^ 2 ≤ lamStar) :
    gdErrorFun lamStar η s =
      if s ≤ η * lamStar ^ 2 then η ^ 2 * s
      else if s ≤ lamStar then s ^ 3 / lamStar ^ 4
      else lamStar / s ^ 2 := by
  rw [gdErrorFun]
  split_ifs <;> linarith

theorem gdErrorFun_of_gt {lamStar η s : ℝ} (hs : lamStar < s) :
    gdErrorFun lamStar η s = lamStar / s ^ 2 := by
  rw [gdErrorFun]
  split_ifs
  rfl

theorem gdErrorFun_of_Ioc {lamStar η s : ℝ} (hs1 : η * lamStar ^ 2 < s) (hs2 : s ≤ lamStar) :
    gdErrorFun lamStar η s = s ^ 3 / lamStar ^ 4 := by
  rw [gdErrorFun]
  have hnot : ¬ lamStar < s := not_lt.mpr hs2
  split_ifs
  rfl

theorem gdErrorFun_of_le {lamStar η s : ℝ} (hηlam : η * lamStar ^ 2 ≤ lamStar)
    (hs : s ≤ η * lamStar ^ 2) :
    gdErrorFun lamStar η s = η ^ 2 * s := by
  rw [gdErrorFun_eq_piecewise_of_le hηlam]
  split_ifs
  rfl

/-- Spectral error profile $G^{\mathrm{Coarse\ GD}}(s)$ governing the excess risk of gradient
descent in the coarse discretization regime. -/
def coarseGDErrorFun (lamStar η : ℝ) (t : ℕ) (s : ℝ) : ℝ :=
  if (lamStar * (η * (t : ℝ)) ^ 2)⁻¹ < s then lamStar / s ^ 2
  else if (η * (t : ℝ))⁻¹ < s then (lamStar * (η * (t : ℝ) * s) ^ 4)⁻¹
  else if lamStar < s then lamStar⁻¹
  else s / lamStar ^ 2

theorem coarseGDErrorFun_def (lamStar η : ℝ) (t : ℕ) (s : ℝ) :
    coarseGDErrorFun lamStar η t s =
      if (lamStar * (η * (t : ℝ)) ^ 2)⁻¹ < s then lamStar / s ^ 2
      else if (η * (t : ℝ))⁻¹ < s then (lamStar * (η * (t : ℝ) * s) ^ 4)⁻¹
      else if lamStar < s then lamStar⁻¹
      else s / lamStar ^ 2 :=
  rfl

@[grind =]
theorem coarseGDErrorFun_apply (lamStar η : ℝ) (t : ℕ) (s : ℝ) :
    coarseGDErrorFun lamStar η t s =
      if (lamStar * (η * (t : ℝ)) ^ 2)⁻¹ < s then lamStar / s ^ 2
      else if (η * (t : ℝ))⁻¹ < s then (lamStar * (η * (t : ℝ) * s) ^ 4)⁻¹
      else if lamStar < s then lamStar⁻¹
      else s / lamStar ^ 2 :=
  rfl

@[simp]
theorem coarseGDErrorFun_zero {lamStar η : ℝ} (hlam : 0 < lamStar) (hη : 0 ≤ η) (t : ℕ) :
    coarseGDErrorFun lamStar η t 0 = 0 := by
  rw [coarseGDErrorFun]
  have h1 : 0 ≤ (lamStar * (η * (t : ℝ)) ^ 2)⁻¹ := by positivity
  have h2 : 0 ≤ (η * (t : ℝ))⁻¹ := by positivity
  split_ifs <;> first | linarith | exact zero_div _

/-- Exact spectral excess risk formula for the `t`-step gradient descent shrinker with stepsize
`η`. -/
theorem excessRisk_gdShrinker {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω)
    (η : ℝ) (t : ℕ) :
    M.excessRisk (M.spectralShrinker (gdShrinker η t)) =
      (M.ψ * M.optLam / d) * ∑ i : Fin M.sampleCov.rank,
        (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
          ((1 - η * M.posEigenvalues i) ^ t -
            M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 := by
  rw [M.excessRisk_spectralShrinker (gdShrinker η t)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (gdShrinker η t (M.posEigenvalues i)) (M.posEigenvalues i),
    one_sub_mul_gdShrinker]

/-- Fundamental matching property of the continuous iteration count:
$(1 - \eta u)^{t^{\star}(u)} = \lambda_{\star} / (\lambda_{\star} + u)$ for
$0 < u < \eta^{-1}$. -/
theorem rpow_optIterCount_eq {lamStar η u : ℝ} (hlam : 0 < lamStar) (hη : 0 < η)
    (hu : 0 < u) (hηu : η * u < 1) :
    (1 - η * u) ^ optIterCount lamStar η u = lamStar / (lamStar + u) := by
  rw [optIterCount_of_ne_zero hu.ne']
  have h1m_pos : 0 < 1 - η * u := sub_pos.mpr hηu
  have h1m_lt : 1 - η * u < 1 := sub_lt_self 1 (mul_pos hη hu)
  have hlog_neg : Real.log (1 - η * u) < 0 := Real.log_neg h1m_pos h1m_lt
  have h1p_pos : 0 < 1 + u / lamStar := by positivity
  rw [Real.rpow_def_of_pos h1m_pos]
  have hexp : Real.log (1 - η * u) *
      (Real.log (1 + u / lamStar) / (-Real.log (1 - η * u))) =
      Real.log ((1 + u / lamStar)⁻¹) := by
    rw [Real.log_inv, div_neg, mul_neg, mul_div_cancel₀ _ hlog_neg.ne]
  rw [hexp, Real.exp_log (inv_pos.mpr h1p_pos)]
  field_simp

end DefinitionsAndIdentities

/-! ### Scalar Logarithm Inequalities and Monotonicity of `optIterCount` -/

section AnalyticInequalities

private lemma mul_lt_one_of_lt_inv {a b : ℝ} (ha : 0 < a) (hb : b < a⁻¹) : a * b < 1 := by
  calc
    a * b < a * a⁻¹ := mul_lt_mul_of_pos_left hb ha
    _ = 1 := mul_inv_cancel₀ ha.ne'

private lemma mul_le_one_of_le_inv {a b : ℝ} (ha : 0 < a) (hb : b ≤ a⁻¹) : a * b ≤ 1 := by
  calc
    a * b ≤ a * a⁻¹ := mul_le_mul_of_nonneg_left hb ha.le
    _ = 1 := mul_inv_cancel₀ ha.ne'

private lemma lt_inv_of_mul_lt_one {a b : ℝ} (ha : 0 < a) (hab : a * b < 1) : b < a⁻¹ := by
  calc
    b = a⁻¹ * (a * b) := by field_simp
    _ < a⁻¹ * 1 := mul_lt_mul_of_pos_left hab (inv_pos.mpr ha)
    _ = a⁻¹ := mul_one _

private lemma sq_le_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  simpa only [sq] using mul_self_le_mul_self ha hab

private lemma three_mul_two_add_div_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    3 * x * (2 + x) / (6 + 6 * x + x ^ 2) ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - (6 * t + 3 * t ^ 2) / (6 + 6 * t + t ^ 2)
  let g' : ℝ → ℝ := fun t =>
    1 / (1 + t) - ((6 + 6 * t) * (6 + 6 * t + t ^ 2) -
      (6 * t + 3 * t ^ 2) * (6 + 2 * t)) / (6 + 6 * t + t ^ 2) ^ 2
  have h1p : Continuous fun t : ℝ => 1 + t := by fun_prop
  have hnum_c : Continuous fun t : ℝ => 6 * t + 3 * t ^ 2 := by fun_prop
  have hden_c : Continuous fun t : ℝ => 6 + 6 * t + t ^ 2 := by fun_prop
  have hcont : ContinuousOn g (Set.Ici 0) := by
    refine ContinuousOn.sub ?_ ?_
    · exact h1p.continuousOn.log fun t ht => ne_of_gt (by linarith [Set.mem_Ici.mp ht])
    · exact hnum_c.continuousOn.div hden_c.continuousOn fun t ht =>
        ne_of_gt (by nlinarith [Set.mem_Ici.mp ht])
  have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt g (g' t) (interior (Set.Ici (0 : ℝ))) t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hid : HasDerivAt (fun z : ℝ => z) 1 t := hasDerivAt_id' t
    have hlog : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + t)) t :=
      (hid.const_add 1).log (by linarith)
    have hpow2 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * t) t := by
      convert hasDerivAt_pow 2 t using 1
      ring
    have hnum : HasDerivAt (fun z : ℝ => 6 * z + 3 * z ^ 2) (6 + 6 * t) t := by
      have h3sq : HasDerivAt (fun z : ℝ => 3 * z ^ 2) (6 * t) t := by
        convert hpow2.const_mul 3 using 1
        ring
      convert (hid.const_mul 6).add h3sq using 1
      ring
    have hden : HasDerivAt (fun z : ℝ => 6 + 6 * z + z ^ 2) (6 + 2 * t) t := by
      convert ((hid.const_mul 6).const_add 6).add hpow2 using 1
      ring
    exact (hlog.sub (hnum.div hden (by positivity))).hasDerivWithinAt
  have hnonneg : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ g' t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have heq : g' t = t ^ 4 / ((1 + t) * (6 + 6 * t + t ^ 2) ^ 2) := by
      dsimp [g']
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_eq_div_iff (by positivity) (by positivity)]
      ring
    rw [heq]
    positivity
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont hderiv hnonneg
  have h0x : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp [g] at h0x
  simp only [add_zero, Real.log_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, sub_zero] at h0x
  have hnum_eq : 3 * x * (2 + x) = 6 * x + 3 * x ^ 2 := by ring
  rw [hnum_eq]
  linarith

/-- Lower square-root bound for $\log(1 + x) / x$: for $x > 0$,
$(1 + x + x^2 / 6)^{-1/2} \le \log(1 + x) / x$. -/
theorem inv_sqrt_le_log_one_add_div {x : ℝ} (hx : 0 < x) :
    (Real.sqrt (1 + x + x ^ 2 / 6))⁻¹ ≤ Real.log (1 + x) / x := by
  have hden_pos : 0 < 6 + 6 * x + x ^ 2 := by positivity
  have hlog_lb := three_mul_two_add_div_le_log_one_add hx.le
  have hrat_le : 3 * (2 + x) / (6 + 6 * x + x ^ 2) ≤ Real.log (1 + x) / x := by
    rw [div_le_div_iff₀ hden_pos hx]
    rw [div_le_iff₀ hden_pos] at hlog_lb
    linarith
  have hrad_pos : 0 < 1 + x + x ^ 2 / 6 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + x + x ^ 2 / 6) := Real.sqrt_pos.mpr hrad_pos
  have hrat_pos : 0 < 3 * (2 + x) / (6 + 6 * x + x ^ 2) := by positivity
  have hinv_eq : (1 + x + x ^ 2 / 6)⁻¹ = 6 / (6 + 6 * x + x ^ 2) := by
    rw [inv_eq_one_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hsq_le : ((Real.sqrt (1 + x + x ^ 2 / 6))⁻¹) ^ 2 ≤
      (3 * (2 + x) / (6 + 6 * x + x ^ 2)) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt hrad_pos.le, hinv_eq]
    have hdiff : (3 * (2 + x) / (6 + 6 * x + x ^ 2)) ^ 2 - 6 / (6 + 6 * x + x ^ 2) =
        3 * x ^ 2 / (6 + 6 * x + x ^ 2) ^ 2 := by
      rw [div_pow, div_sub_div _ _ (by positivity) (by positivity),
        div_eq_div_iff (by positivity) (by positivity)]
      ring
    linarith [show 0 ≤ 3 * x ^ 2 / (6 + 6 * x + x ^ 2) ^ 2 by positivity]
  have hinv_le : (Real.sqrt (1 + x + x ^ 2 / 6))⁻¹ ≤ 3 * (2 + x) / (6 + 6 * x + x ^ 2) := by
    nlinarith [inv_pos.mpr hsqrt_pos]
  exact hinv_le.trans hrat_le

private lemma two_mul_log_le_self_sub_inv {t : ℝ} (ht : 1 ≤ t) :
    2 * Real.log t ≤ t - t⁻¹ := by
  let k : ℝ → ℝ := fun z => z - z⁻¹ - 2 * Real.log z
  let k' : ℝ → ℝ := fun z => 1 - (-1 / z ^ 2) - 2 * (1 / z)
  have hid_c : Continuous fun z : ℝ => z := by fun_prop
  have hcont : ContinuousOn k (Set.Ici 1) := by
    refine ContinuousOn.sub (ContinuousOn.sub hid_c.continuousOn ?_) ?_
    · exact hid_c.continuousOn.inv₀ fun z hz => ne_of_gt (by linarith [Set.mem_Ici.mp hz])
    · exact continuousOn_const.mul (hid_c.continuousOn.log fun z hz =>
        ne_of_gt (by linarith [Set.mem_Ici.mp hz]))
  have hderiv : ∀ z ∈ interior (Set.Ici (1 : ℝ)),
      HasDerivWithinAt k (k' z) (interior (Set.Ici (1 : ℝ))) z := by
    intro z hz
    rw [interior_Ici] at hz
    have hz1 : 1 < z := Set.mem_Ioi.mp hz
    have hid : HasDerivAt (fun y : ℝ => y) 1 z := hasDerivAt_id' z
    have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-1 / z ^ 2) z := by
      convert hid.inv (by linarith) using 1
    have hlog : HasDerivAt (fun y : ℝ => 2 * Real.log y) (2 * (1 / z)) z := by
      convert (hid.log (by linarith)).const_mul 2 using 1
    exact ((hid.sub hinv).sub hlog).hasDerivWithinAt
  have hnonneg : ∀ z ∈ interior (Set.Ici (1 : ℝ)), 0 ≤ k' z := by
    intro z hz
    rw [interior_Ici] at hz
    have hz0 : z ≠ 0 := by linarith [Set.mem_Ioi.mp hz]
    have hsq : k' z = (1 - z⁻¹) ^ 2 := by
      dsimp [k']
      field_simp
      ring
    rw [hsq]
    exact sq_nonneg _
  have hmono : MonotoneOn k (Set.Ici 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1) hcont hderiv hnonneg
  have h1t : k 1 ≤ k t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  dsimp [k] at h1t
  simp only [inv_one, sub_self, Real.log_one, mul_zero] at h1t
  linarith

/-- Upper square-root bound for $\log(1 + x) / x$: for $x > 0$,
$\log(1 + x) / x \le (1 + x)^{-1/2}$. -/
theorem log_one_add_div_le_inv_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log (1 + x) / x ≤ (Real.sqrt (1 + x))⁻¹ := by
  let t : ℝ := Real.sqrt (1 + x)
  have ht1 : 1 ≤ t := Real.one_le_sqrt.mpr (by linarith)
  have ht_pos : 0 < t := by linarith
  have htsq : t ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have hlog_eq : Real.log (1 + x) = 2 * Real.log t := by
    rw [← htsq, Real.log_pow]
    norm_num
  have h2log : 2 * Real.log t ≤ t - t⁻¹ := two_mul_log_le_self_sub_inv ht1
  have hsub_eq : t - t⁻¹ = x * t⁻¹ := by
    have h1 : t ^ 2 - 1 = x := by linarith
    field_simp
    linarith
  have hle : 2 * Real.log t ≤ x * t⁻¹ := h2log.trans_eq hsub_eq
  rw [hlog_eq, div_le_iff₀ hx]
  change 2 * Real.log t ≤ t⁻¹ * x
  linarith

/-- Upper bound $t^{\star}(u) \le (\eta \lambda_{\star})^{-1}$ for $u \in [0, \eta^{-1})$. -/
theorem optIterCount_le_inv {lamStar η u : ℝ} (hlam : 0 < lamStar) (hη : 0 < η)
    (hu0 : 0 ≤ u) (hu1 : u < η⁻¹) :
    optIterCount lamStar η u ≤ (η * lamStar)⁻¹ := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · rw [optIterCount_zero]
  · rw [optIterCount_of_ne_zero hu_pos.ne']
    have hηu_pos : 0 < η * u := mul_pos hη hu_pos
    have hηu_lt : η * u < 1 := mul_lt_one_of_lt_inv hη hu1
    have h1m_pos : 0 < 1 - η * u := sub_pos.mpr hηu_lt
    have h1p_pos : 0 < 1 + u / lamStar := by positivity
    have hnum_le : Real.log (1 + u / lamStar) ≤ u / lamStar := by
      linarith [Real.log_le_sub_one_of_pos h1p_pos]
    have hden_le : η * u ≤ -Real.log (1 - η * u) := by
      linarith [Real.log_le_sub_one_of_pos h1m_pos]
    have hdiv : Real.log (1 + u / lamStar) / (-Real.log (1 - η * u)) ≤
        (u / lamStar) / (η * u) :=
      div_le_div₀ (by positivity) hnum_le hηu_pos hden_le
    have hsimp : (u / lamStar) / (η * u) = (η * lamStar)⁻¹ := by
      field_simp
    exact hdiv.trans_eq hsimp

/-- Monotonicity of $t^{\star}(u)$: for $\lambda_{\star} > 0$ and $\eta > 0$, $u \mapsto
t^{\star}(u)$ is antitone on $[0, \eta^{-1})$. -/
theorem optIterCount_antitoneOn {lamStar η : ℝ} (hlam : 0 < lamStar) (hη : 0 < η) :
    AntitoneOn (optIterCount lamStar η) (Set.Ico 0 η⁻¹) := by
  let f : ℝ → ℝ := fun u => Real.log (1 + u / lamStar) / (-Real.log (1 - η * u))
  let f' : ℝ → ℝ := fun u =>
    (((1 / lamStar) / (1 + u / lamStar)) * (-Real.log (1 - η * u)) -
      Real.log (1 + u / lamStar) * (η / (1 - η * u))) / (-Real.log (1 - η * u)) ^ 2
  have hden_pos : ∀ u ∈ Set.Ioo (0 : ℝ) η⁻¹, 0 < -Real.log (1 - η * u) := by
    intro u hu
    have hηu_pos : 0 < η * u := mul_pos hη hu.1
    have hηu_lt : η * u < 1 := mul_lt_one_of_lt_inv hη hu.2
    linarith [Real.log_neg (sub_pos.mpr hηu_lt) (sub_lt_self 1 hηu_pos)]
  have h1p_c : Continuous fun u : ℝ => 1 + u / lamStar := by fun_prop
  have h1m_c : Continuous fun u : ℝ => 1 - η * u := by fun_prop
  have hcont : ContinuousOn f (Set.Ioo 0 η⁻¹) := by
    refine ContinuousOn.div ?_ ?_ fun u hu => (hden_pos u hu).ne'
    · exact h1p_c.continuousOn.log fun u hu => ne_of_gt (by linarith [div_pos hu.1 hlam])
    · refine ContinuousOn.neg (h1m_c.continuousOn.log fun u hu => ?_)
      exact ne_of_gt (sub_pos.mpr (mul_lt_one_of_lt_inv hη hu.2))
  have hderiv : ∀ u ∈ interior (Set.Ioo (0 : ℝ) η⁻¹),
      HasDerivWithinAt f (f' u) (interior (Set.Ioo (0 : ℝ) η⁻¹)) u := by
    intro u hu
    rw [interior_Ioo] at hu
    have hηu_lt : η * u < 1 := mul_lt_one_of_lt_inv hη hu.2
    have h1m_pos : 0 < 1 - η * u := sub_pos.mpr hηu_lt
    have h1p_pos : 0 < 1 + u / lamStar := by positivity [hu.1]
    have hid : HasDerivAt (fun z : ℝ => z) 1 u := hasDerivAt_id' u
    have hnum : HasDerivAt (fun z : ℝ => Real.log (1 + z / lamStar))
        ((1 / lamStar) / (1 + u / lamStar)) u := by
      have hlin : HasDerivAt (fun z : ℝ => 1 + z / lamStar) (1 / lamStar) u := by
        convert (hid.div_const lamStar).const_add 1 using 1
      exact hlin.log h1p_pos.ne'
    have hden : HasDerivAt (fun z : ℝ => -Real.log (1 - η * z))
        (η / (1 - η * u)) u := by
      have hlin : HasDerivAt (fun z : ℝ => 1 - η * z) (-η) u := by
        convert (hid.const_mul η).const_sub 1 using 1
        ring
      have hlog := (hlin.log h1m_pos.ne').neg
      have hrw : -(-η / (1 - η * u)) = η / (1 - η * u) := by ring
      rwa [hrw] at hlog
    exact (hnum.div hden (hden_pos u hu).ne').hasDerivWithinAt
  have hnonpos : ∀ u ∈ interior (Set.Ioo (0 : ℝ) η⁻¹), f' u ≤ 0 := by
    intro u hu
    rw [interior_Ioo] at hu
    have hu0 : 0 < u := hu.1
    have hηu_lt : η * u < 1 := mul_lt_one_of_lt_inv hη hu.2
    have h1m_pos : 0 < 1 - η * u := sub_pos.mpr hηu_lt
    have h1p_pos : 0 < 1 + u / lamStar := by positivity
    have hL2 : -Real.log (1 - η * u) ≤ (η * u) / (1 - η * u) := by
      have h1 := Real.one_sub_inv_le_log_of_pos h1m_pos
      have h2 : (1 - η * u)⁻¹ - 1 = (η * u) / (1 - η * u) := by
        field_simp
        ring
      linarith
    have hL1 : u / (lamStar + u) ≤ Real.log (1 + u / lamStar) := by
      have h1 := Real.one_sub_inv_le_log_of_pos h1p_pos
      have h2 : 1 - (1 + u / lamStar)⁻¹ = u / (lamStar + u) := by
        field_simp
        ring
      linarith
    have hcoef_eq : (1 / lamStar) / (1 + u / lamStar) = (lamStar + u)⁻¹ := by
      field_simp
    have hmid : (lamStar + u)⁻¹ * ((η * u) / (1 - η * u)) =
        (u / (lamStar + u)) * (η / (1 - η * u)) := by
      ring
    have hstep1 : ((1 / lamStar) / (1 + u / lamStar)) * (-Real.log (1 - η * u)) ≤
        (lamStar + u)⁻¹ * ((η * u) / (1 - η * u)) := by
      rw [hcoef_eq]
      exact mul_le_mul_of_nonneg_left hL2 (inv_nonneg.mpr (by positivity))
    have hstep2 : (u / (lamStar + u)) * (η / (1 - η * u)) ≤
        Real.log (1 + u / lamStar) * (η / (1 - η * u)) :=
      mul_le_mul_of_nonneg_right hL1 (by positivity)
    have hnum_nonpos :
        ((1 / lamStar) / (1 + u / lamStar)) * (-Real.log (1 - η * u)) -
          Real.log (1 + u / lamStar) * (η / (1 - η * u)) ≤ 0 := by
      linarith
    exact div_nonpos_of_nonpos_of_nonneg hnum_nonpos (sq_nonneg _)
  have hf_anti : AntitoneOn f (Set.Ioo 0 η⁻¹) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 η⁻¹) hcont hderiv hnonpos
  intro s hs u hu hsu
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [optIterCount_zero]
    exact optIterCount_le_inv hlam hη hu.1 hu.2
  · have hu_pos : 0 < u := lt_of_lt_of_le hs_pos hsu
    rw [optIterCount_of_ne_zero hu_pos.ne', optIterCount_of_ne_zero hs_pos.ne']
    exact hf_anti ⟨hs_pos, hs.2⟩ ⟨hu_pos, hu.2⟩ hsu

/-! ### Discretization Limit Bound (`prop:IterationsLimit`) -/

private lemma sub_sq_div_two_le_log_one_add {y : ℝ} (hy : 0 ≤ y) :
    y - y ^ 2 / 2 ≤ Real.log (1 + y) := by
  let m : ℝ → ℝ := fun z => Real.log (1 + z) - (z - z ^ 2 / 2)
  let m' : ℝ → ℝ := fun z => 1 / (1 + z) - (1 - z)
  have h1p : Continuous fun z : ℝ => 1 + z := by fun_prop
  have hcont : ContinuousOn m (Set.Ici 0) := by
    refine ContinuousOn.sub ?_ (by fun_prop)
    exact h1p.continuousOn.log fun z hz => ne_of_gt (by linarith [Set.mem_Ici.mp hz])
  have hderiv : ∀ z ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt m (m' z) (interior (Set.Ici (0 : ℝ))) z := by
    intro z hz
    rw [interior_Ici] at hz
    have hz0 : 0 < z := Set.mem_Ioi.mp hz
    have hid : HasDerivAt (fun t : ℝ => t) 1 z := hasDerivAt_id' z
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + z)) z :=
      (hid.const_add 1).log (by linarith)
    have hpol : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - z) z := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2 / 2) z z := by
        convert (hasDerivAt_pow 2 z).div_const 2 using 1
        ring
      exact hid.sub hp
    exact (hlog.sub hpol).hasDerivWithinAt
  have hnonneg : ∀ z ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ m' z := by
    intro z hz
    rw [interior_Ici] at hz
    have hz0 : 0 < z := Set.mem_Ioi.mp hz
    have heq : m' z = z ^ 2 / (1 + z) := by
      dsimp [m']
      field_simp
      ring
    rw [heq]
    positivity
  have hmono : MonotoneOn m (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont hderiv hnonneg
  have h0y : m 0 ≤ m y := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  dsimp [m] at h0y
  simp only [add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero] at h0y
  linarith

private lemma neg_log_one_sub_le_div_sqrt {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    -Real.log (1 - z) ≤ z / Real.sqrt (1 - z) := by
  have h1z_pos : 0 < 1 - z := sub_pos.mpr hz1
  have hsqrt_pos : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.mpr h1z_pos
  have hsqrt_le : Real.sqrt (1 - z) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have ht_ge : 1 ≤ (Real.sqrt (1 - z))⁻¹ := (one_le_inv₀ hsqrt_pos).mpr hsqrt_le
  have h2log := two_mul_log_le_self_sub_inv ht_ge
  have hlhs : 2 * Real.log (Real.sqrt (1 - z))⁻¹ = -Real.log (1 - z) := by
    rw [Real.log_inv, mul_neg]
    congr 1
    have hsq : Real.sqrt (1 - z) ^ 2 = 1 - z := Real.sq_sqrt h1z_pos.le
    conv_rhs => rw [← hsq, Real.log_pow]
    norm_num
  have hrhs : (Real.sqrt (1 - z))⁻¹ - ((Real.sqrt (1 - z))⁻¹)⁻¹ = z / Real.sqrt (1 - z) := by
    rw [inv_inv]
    have hsq : Real.sqrt (1 - z) ^ 2 = 1 - z := Real.sq_sqrt h1z_pos.le
    field_simp
    linarith
  linarith

/-- Discretization limit bound on the matching gradient descent iteration count: for
$u \in [0, \lambda_{\star}]$ with $\eta u < 1$,
$(\eta \lambda_{\star})^{-1} - t^{\star}(u) \le
\frac{u}{\lambda_{\star}}\left(1 + \frac{1}{2 \eta \lambda_{\star}}\right)$. -/
theorem optIterCount_sub_le {lamStar η u : ℝ} (hlam : 0 < lamStar) (hη : 0 < η)
    (hu0 : 0 ≤ u) (hul : u ≤ lamStar) (hηu : η * u < 1) :
    (η * lamStar)⁻¹ - optIterCount lamStar η u ≤
      (u / lamStar) * (1 + (2 * η * lamStar)⁻¹) := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp
  · rw [optIterCount_of_ne_zero hu_pos.ne']
    have h1m_pos : 0 < 1 - η * u := sub_pos.mpr hηu
    have h1m_lt : 1 - η * u < 1 := sub_lt_self 1 (mul_pos hη hu_pos)
    have hden_pos : 0 < -Real.log (1 - η * u) :=
      neg_pos.mpr (Real.log_neg h1m_pos h1m_lt)
    have hnum_lb : (u / lamStar) * (1 - u / (2 * lamStar)) ≤ Real.log (1 + u / lamStar) := by
      have h1 := sub_sq_div_two_le_log_one_add (div_nonneg hu_pos.le hlam.le)
      have h2 : (u / lamStar) * (1 - u / (2 * lamStar)) =
          u / lamStar - (u / lamStar) ^ 2 / 2 := by
        ring
      linarith
    have hden_ub : -Real.log (1 - η * u) ≤ (η * u) / Real.sqrt (1 - η * u) :=
      neg_log_one_sub_le_div_sqrt (mul_pos hη hu_pos).le hηu
    have hsqrt_pos : 0 < Real.sqrt (1 - η * u) := Real.sqrt_pos.mpr h1m_pos
    have hinv_den : Real.sqrt (1 - η * u) / (η * u) ≤ (-Real.log (1 - η * u))⁻¹ := by
      have h := inv_anti₀ hden_pos hden_ub
      rwa [inv_div] at h
    have hfactor_nonneg : 0 ≤ (u / lamStar) * (1 - u / (2 * lamStar)) := by
      have h1 : u / (2 * lamStar) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact mul_nonneg (div_nonneg hu_pos.le hlam.le) (by linarith)
    have hquot_lb : (u / lamStar) * (1 - u / (2 * lamStar)) *
        (Real.sqrt (1 - η * u) / (η * u)) ≤
        Real.log (1 + u / lamStar) / (-Real.log (1 - η * u)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hnum_lb hinv_den (by positivity)
        (hfactor_nonneg.trans hnum_lb)
    have hsqrt_lb : 1 - η * u ≤ Real.sqrt (1 - η * u) := by
      have hsq : (1 - η * u) ^ 2 ≤ 1 - η * u := by nlinarith
      calc
        1 - η * u = Real.sqrt ((1 - η * u) ^ 2) := (Real.sqrt_sq h1m_pos.le).symm
        _ ≤ Real.sqrt (1 - η * u) := Real.sqrt_le_sqrt hsq
    have hlin_lb : (η * lamStar)⁻¹ - (u / lamStar) * (1 + (2 * η * lamStar)⁻¹) ≤
        (u / lamStar) * (1 - u / (2 * lamStar)) * (Real.sqrt (1 - η * u) / (η * u)) := by
      have h1 : (u / lamStar) * (1 - u / (2 * lamStar)) * ((1 - η * u) / (η * u)) ≤
          (u / lamStar) * (1 - u / (2 * lamStar)) * (Real.sqrt (1 - η * u) / (η * u)) := by
        refine mul_le_mul_of_nonneg_left ?_ hfactor_nonneg
        exact div_le_div_of_nonneg_right hsqrt_lb (mul_pos hη hu_pos).le
      have h2 : (u / lamStar) * (1 - u / (2 * lamStar)) * ((1 - η * u) / (η * u)) =
          (η * lamStar)⁻¹ - (u / lamStar) * (1 + (2 * η * lamStar)⁻¹) +
            u ^ 2 / (2 * lamStar ^ 2) := by
        field_simp
        ring
      have h3 : 0 ≤ u ^ 2 / (2 * lamStar ^ 2) := by positivity
      linarith
    linarith

end AnalyticInequalities

/-! ### Fine and Coarse Discretization Excess Risk Bounds for Gradient Descent -/

section RiskBounds

private lemma bernoulli_ge_one {x r : ℝ} (hx1 : x ≤ 1) (hr : 1 ≤ r) :
    1 - r * x ≤ (1 - x) ^ r := by
  have h := one_add_mul_self_le_rpow_one_add (s := -x) (by linarith) hr
  have h1 : 1 + r * (-x) = 1 - r * x := by ring
  have h2 : 1 + (-x) = 1 - x := by ring
  rwa [h1, h2] at h

private lemma bernoulli_le_one {x r : ℝ} (hx1 : x ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - x) ^ r ≤ 1 - r * x := by
  have h := rpow_one_add_le_one_add_mul_self (s := -x) (by linarith) hr0 hr1
  have h1 : 1 + r * (-x) = 1 - r * x := by ring
  have h2 : 1 + (-x) = 1 - x := by ring
  rwa [h1, h2] at h

private lemma gd_fine_term_upper {lam η s : ℝ} {t₀ : ℕ}
    (hlam : 0 < lam) (hη : 0 < η) (hs0 : 0 < s)
    (hηlam : η * lam ≤ 1) (hηs : η * s ≤ 1)
    (ht1 : 1 ≤ t₀) (ht_ge : (η * lam)⁻¹ ≤ t₀) (ht_lt : (t₀ : ℝ) < (η * lam)⁻¹ + 1) :
    (lam⁻¹ + s⁻¹) * ((1 - η * s) ^ t₀ - lam / (lam + s)) ^ 2 ≤
      18 * gdErrorFun lam η s := by
  rcases eq_or_lt_of_le hηs with hηs_eq | hηs_lt
  · have hpow0 : (1 - η * s) ^ t₀ = 0 := by
      rw [hηs_eq, sub_self, zero_pow (by omega)]
    rw [hpow0, zero_sub, neg_sq]
    have hterm : (lam⁻¹ + s⁻¹) * (lam / (lam + s)) ^ 2 ≤ lam / s ^ 2 := by
      have hid : (lam⁻¹ + s⁻¹) * (lam / (lam + s)) ^ 2 = lam / (s * (lam + s)) := by
        field_simp
        ring
      rw [hid]
      exact div_le_div_of_nonneg_left hlam.le (by positivity)
        (by nlinarith : s ^ 2 ≤ s * (lam + s))
    have herr : lam / s ^ 2 ≤ 18 * gdErrorFun lam η s := by
      rcases lt_or_ge lam s with hls | hsl
      · rw [gdErrorFun_of_gt hls]
        linarith [show 0 ≤ lam / s ^ 2 by positivity]
      · have hls_eq : s = lam := by
          have h1 : η * lam ≤ η * s := hηlam.trans_eq hηs_eq.symm
          linarith [(mul_le_mul_iff_right₀ hη).mp h1]
        subst hls_eq
        have hηlam2 : η * s ^ 2 ≤ s := by
          have : η * s ^ 2 = (η * s) * s := by ring
          rw [this, hηs_eq, one_mul]
        have hs_le : s ≤ η * s ^ 2 := by
          have : η * s ^ 2 = (η * s) * s := by ring
          rw [this, hηs_eq, one_mul]
        rw [gdErrorFun_of_le hηlam2 hs_le]
        have heq : η ^ 2 * s = s / s ^ 2 := by
          have h1 : η * s = 1 := hηs_eq
          field_simp
          nlinarith
        rw [heq]
        linarith [show 0 ≤ s / s ^ 2 by positivity]
    exact hterm.trans herr
  · have hs_inv : s < η⁻¹ := lt_inv_of_mul_lt_one hη hηs_lt
    have htstar_le : optIterCount lam η s ≤ (t₀ : ℝ) := by
      have hanti := optIterCount_antitoneOn hlam hη
        ⟨le_rfl, inv_pos.mpr hη⟩ ⟨hs0.le, hs_inv⟩ hs0.le
      rw [optIterCount_zero] at hanti
      exact hanti.trans ht_ge
    have h1m_pos : 0 < 1 - η * s := sub_pos.mpr hηs_lt
    have h1m_le : 1 - η * s ≤ 1 := sub_le_self 1 (mul_pos hη hs0).le
    have hpow_le : (1 - η * s) ^ t₀ ≤ lam / (lam + s) := by
      rw [← Real.rpow_natCast (1 - η * s) t₀, ← rpow_optIterCount_eq hlam hη hs0 hηs_lt]
      exact Real.rpow_le_rpow_of_exponent_ge h1m_pos h1m_le htstar_le
    have hpow_nn : 0 ≤ (1 - η * s) ^ t₀ := pow_nonneg h1m_pos.le t₀
    rcases lt_or_ge lam s with hls | hsl
    · have hsq_le : ((1 - η * s) ^ t₀ - lam / (lam + s)) ^ 2 ≤ (lam / (lam + s)) ^ 2 := by
        have h1 : -(lam / (lam + s)) ≤ (1 - η * s) ^ t₀ - lam / (lam + s) := by linarith
        have h2 : (1 - η * s) ^ t₀ - lam / (lam + s) ≤ lam / (lam + s) := by
          linarith [show 0 ≤ lam / (lam + s) by positivity]
        exact sq_le_sq' h1 h2
      have hterm : (lam⁻¹ + s⁻¹) * ((1 - η * s) ^ t₀ - lam / (lam + s)) ^ 2 ≤ lam / s ^ 2 := by
        calc
          (lam⁻¹ + s⁻¹) * ((1 - η * s) ^ t₀ - lam / (lam + s)) ^ 2
            ≤ (lam⁻¹ + s⁻¹) * (lam / (lam + s)) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_le (by positivity)
          _ = lam / (s * (lam + s)) := by field_simp; ring
          _ ≤ lam / s ^ 2 :=
              div_le_div_of_nonneg_left hlam.le (by positivity) (by nlinarith)
      rw [gdErrorFun_of_gt hls]
      linarith [show 0 ≤ lam / s ^ 2 by positivity]
    · have hdiff_eq : lam / (lam + s) - (1 - η * s) ^ t₀ =
          (lam / (lam + s)) * (1 - (1 - η * s) ^ ((t₀ : ℝ) - optIterCount lam η s)) := by
        rw [← rpow_optIterCount_eq hlam hη hs0 hηs_lt, ← Real.rpow_natCast (1 - η * s) t₀]
        have hadd : (1 - η * s) ^ optIterCount lam η s *
            (1 - η * s) ^ ((t₀ : ℝ) - optIterCount lam η s) =
            (1 - η * s) ^ (t₀ : ℝ) := by
          rw [← Real.rpow_add h1m_pos, add_sub_cancel]
        linarith
      have hexp_ub : (t₀ : ℝ) - optIterCount lam η s ≤ 1 + (3 / 2 : ℝ) * (s / (η * lam ^ 2)) := by
        have hsub := optIterCount_sub_le hlam hη hs0.le hsl hηs_lt
        have hslam : s / lam ≤ s / (η * lam ^ 2) := by
          have heq : s / lam = (η * lam) * (s / (η * lam ^ 2)) := by
            field_simp
          rw [heq]
          exact mul_le_of_le_one_left (by positivity) hηlam
        have hhalf : (s / lam) * (2 * η * lam)⁻¹ = (1 / 2 : ℝ) * (s / (η * lam ^ 2)) := by
          field_simp
        have hmul : (s / lam) * (1 + (2 * η * lam)⁻¹) =
            s / lam + (s / lam) * (2 * η * lam)⁻¹ := by ring
        linarith
      set r : ℝ := 1 + (3 / 2 : ℝ) * (s / (η * lam ^ 2))
      have hr1 : 1 ≤ r := by
        dsimp [r]
        linarith [show 0 ≤ (3 / 2 : ℝ) * (s / (η * lam ^ 2)) by positivity]
      have hrpow_lb : 1 - r * (η * s) ≤ (1 - η * s) ^ ((t₀ : ℝ) - optIterCount lam η s) := by
        have h1 : 1 - r * (η * s) ≤ (1 - η * s) ^ r :=
          bernoulli_ge_one hηs_lt.le hr1
        have h2 : (1 - η * s) ^ r ≤ (1 - η * s) ^ ((t₀ : ℝ) - optIterCount lam η s) :=
          Real.rpow_le_rpow_of_exponent_ge h1m_pos h1m_le hexp_ub
        exact h1.trans h2
      have h1m_rpow_nn : 0 ≤ 1 - (1 - η * s) ^ ((t₀ : ℝ) - optIterCount lam η s) := by
        have h1 : (1 - η * s) ^ ((t₀ : ℝ) - optIterCount lam η s) ≤ 1 :=
          Real.rpow_le_one h1m_pos.le h1m_le (sub_nonneg.mpr htstar_le)
        linarith
      have hlam_div_le : lam / (lam + s) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) (by positivity)
      have hdiff_ub1 : lam / (lam + s) - (1 - η * s) ^ t₀ ≤ r * (η * s) := by
        rw [hdiff_eq]
        calc
          (lam / (lam + s)) * (1 - (1 - η * s) ^ ((t₀ : ℝ) - optIterCount lam η s))
            ≤ 1 * (1 - (1 - η * s) ^ ((t₀ : ℝ) - optIterCount lam η s)) :=
              mul_le_mul_of_nonneg_right hlam_div_le h1m_rpow_nn
          _ = 1 - (1 - η * s) ^ ((t₀ : ℝ) - optIterCount lam η s) := one_mul _
          _ ≤ r * (η * s) := by linarith
      have hr_prod : r * (η * s) = η * s + (3 / 2 : ℝ) * (s / lam) ^ 2 := by
        dsimp [r]
        field_simp
      set m : ℝ := max (η * s) ((s / lam) ^ 2)
      have hm1 : η * s ≤ m := le_max_left _ _
      have hm2 : (s / lam) ^ 2 ≤ m := le_max_right _ _
      have hdiff_ub2 : lam / (lam + s) - (1 - η * s) ^ t₀ ≤ 3 * m := by
        linarith
      have hdiff_nn : 0 ≤ lam / (lam + s) - (1 - η * s) ^ t₀ := sub_nonneg.mpr hpow_le
      have hsq_ub : ((1 - η * s) ^ t₀ - lam / (lam + s)) ^ 2 ≤ 9 * m ^ 2 := by
        have heq : ((1 - η * s) ^ t₀ - lam / (lam + s)) ^ 2 =
            (lam / (lam + s) - (1 - η * s) ^ t₀) ^ 2 := by ring
        have h9 : (3 * m) ^ 2 = 9 * m ^ 2 := by ring
        rw [heq, ← h9]
        exact sq_le_sq_of_nonneg hdiff_nn hdiff_ub2
      have hinv_sum : lam⁻¹ + s⁻¹ ≤ 2 / s := by
        have h1 : lam⁻¹ ≤ s⁻¹ := inv_anti₀ hs0 hsl
        have h2 : s⁻¹ + s⁻¹ = 2 / s := by ring
        linarith
      have hterm_ub : (lam⁻¹ + s⁻¹) * ((1 - η * s) ^ t₀ - lam / (lam + s)) ^ 2 ≤
          18 * (m ^ 2 / s) := by
        calc
          (lam⁻¹ + s⁻¹) * ((1 - η * s) ^ t₀ - lam / (lam + s)) ^ 2
            ≤ (2 / s) * (9 * m ^ 2) :=
              mul_le_mul hinv_sum hsq_ub (sq_nonneg _) (by positivity)
          _ = 18 * (m ^ 2 / s) := by ring
      have hm_eq : m ^ 2 / s = gdErrorFun lam η s := by
        have hηlam2 : η * lam ^ 2 ≤ lam := by
          have : η * lam ^ 2 = (η * lam) * lam := by ring
          rw [this]
          exact mul_le_of_le_one_left hlam.le hηlam
        rcases lt_or_ge (η * lam ^ 2) s with hgt | hle
        · rw [gdErrorFun_of_Ioc hgt hsl]
          have hm_val : m = (s / lam) ^ 2 := by
            refine max_eq_right ?_
            have hdiff : (s / lam) ^ 2 - η * s = s * (s - η * lam ^ 2) / lam ^ 2 := by
              field_simp
            linarith [show 0 ≤ s * (s - η * lam ^ 2) / lam ^ 2 by positivity]
          rw [hm_val]
          field_simp
        · rw [gdErrorFun_of_le hηlam2 hle]
          have hm_val : m = η * s := by
            refine max_eq_left ?_
            have hdiff : η * s - (s / lam) ^ 2 = s * (η * lam ^ 2 - s) / lam ^ 2 := by
              field_simp
            linarith [show 0 ≤ s * (η * lam ^ 2 - s) / lam ^ 2 by positivity]
          rw [hm_val]
          field_simp
      rwa [hm_eq] at hterm_ub

/-- Upper bound on the best-in-class excess risk of gradient descent in the fine discretization
regime $t \ge \lceil 1 / (\eta \lambda_{\star}) \rceil$:
$\mathcal{E}(\mathcal{C}^{\mathrm{GD}}(\eta, t)) \le
18 \psi \lambda_{\star} \int G^{\mathrm{GD}}(s) \, d\widehat{H}(s)$. -/
theorem gd_fine_discretization_upper {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω)
    {η : ℝ} {t : ℕ}
    (hη0 : 0 < η)
    (hη1 : η ≤ (max (M.eigenvalues ⟨0, NeZero.pos d⟩) M.optLam)⁻¹)
    (ht : Nat.ceil (η * M.optLam)⁻¹ ≤ t) :
    M.classExcessRisk (gdGrid η t) ≤
      18 * M.ψ * M.optLam *
        ∫ s, gdErrorFun M.optLam η s ∂(M.spectralMeasure : Measure ℝ) := by
  have hlam : 0 < M.optLam := M.optLam_pos
  have hmax_pos : 0 < max (M.eigenvalues ⟨0, NeZero.pos d⟩) M.optLam :=
    lt_of_lt_of_le hlam (le_max_right _ _)
  have hinv_le : max (M.eigenvalues ⟨0, NeZero.pos d⟩) M.optLam ≤ η⁻¹ :=
    le_inv_of_le_inv₀ hη0 hη1
  have hηlam : η * M.optLam ≤ 1 :=
    mul_le_one_of_le_inv hη0 ((le_max_right _ _).trans hinv_le)
  let t₀ : ℕ := Nat.ceil (η * M.optLam)⁻¹
  have ht0_pos : 1 ≤ t₀ := Nat.ceil_pos.mpr (inv_pos.mpr (mul_pos hη0 hlam))
  have ht0_le : t₀ ≤ t := ht
  have hmem : gdShrinker η t₀ ∈ gdGrid η t := by
    change gdShrinker η t₀ ∈ @Finset.image ℕ (ℝ → ℝ) (Classical.decEq _)
      (fun j : ℕ => gdShrinker η (j + 1)) (Finset.range t)
    rw [@Finset.mem_image ℕ (ℝ → ℝ) (Classical.decEq _)]
    refine ⟨t₀ - 1, Finset.mem_range.mpr (by omega), ?_⟩
    have hsub : t₀ - 1 + 1 = t₀ := Nat.sub_add_cancel ht0_pos
    rw [hsub]
  have hgrid_ne : (gdGrid η t).Nonempty := ⟨gdShrinker η t₀, hmem⟩
  have hclass_le : M.classExcessRisk (gdGrid η t) ≤
      M.excessRisk (M.spectralShrinker (gdShrinker η t₀)) := by
    rw [M.classExcessRisk_eq_min' (gdGrid η t) hgrid_ne]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
  have hint : ∫ s, gdErrorFun M.optLam η s ∂(M.spectralMeasure : Measure ℝ) =
      (d : ℝ)⁻¹ * ∑ i : Fin M.sampleCov.rank, gdErrorFun M.optLam η (M.posEigenvalues i) :=
    M.integral_spectralMeasure_of_zero_eq_zero (gdErrorFun_zero hlam hη0.le)
  rw [excessRisk_gdShrinker] at hclass_le
  rw [hint]
  have hsum_le :
      ∑ i : Fin M.sampleCov.rank,
        (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
          ((1 - η * M.posEigenvalues i) ^ t₀ -
            M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 ≤
      ∑ i : Fin M.sampleCov.rank, 18 * gdErrorFun M.optLam η (M.posEigenvalues i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hsi_pos : 0 < M.posEigenvalues i := M.posEigenvalues_pos i
    have hsi_le : M.posEigenvalues i ≤ M.eigenvalues ⟨0, NeZero.pos d⟩ :=
      M.eigenvalues_antitone (Fin.zero_le _)
    have hηsi : η * M.posEigenvalues i ≤ 1 :=
      mul_le_one_of_le_inv hη0 (hsi_le.trans ((le_max_left _ _).trans hinv_le))
    have ht_ge : (η * M.optLam)⁻¹ ≤ (t₀ : ℝ) := Nat.le_ceil _
    have ht_lt : (t₀ : ℝ) < (η * M.optLam)⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
    exact gd_fine_term_upper hlam hη0 hsi_pos hηlam hηsi ht0_pos ht_ge ht_lt
  have hψ : 0 < M.ψ := M.hψ
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hcoef_nn : 0 ≤ M.ψ * M.optLam / d := by positivity
  calc
    M.classExcessRisk (gdGrid η t)
      ≤ (M.ψ * M.optLam / d) * ∑ i : Fin M.sampleCov.rank,
          (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
            ((1 - η * M.posEigenvalues i) ^ t₀ -
              M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 := hclass_le
    _ ≤ (M.ψ * M.optLam / d) *
          ∑ i : Fin M.sampleCov.rank, 18 * gdErrorFun M.optLam η (M.posEigenvalues i) :=
        mul_le_mul_of_nonneg_left hsum_le hcoef_nn
    _ = 18 * M.ψ * M.optLam *
          ((d : ℝ)⁻¹ * ∑ i : Fin M.sampleCov.rank, gdErrorFun M.optLam η (M.posEigenvalues i)) := by
        rw [← Finset.mul_sum]
        ring

private lemma gd_fine_term_lower {lam η κ s : ℝ} {j : ℕ} {ℓ : ℤ}
    (hlam : 0 < lam) (hη : 0 < η) (hηlam : η * lam ≤ 1)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hdiv : (η * lam)⁻¹ = (ℓ : ℝ) + κ)
    (hs_mem : s ∈ Set.Ioc 0 (η * lam ^ 2 * κ / 4)) :
    (1 / 16 : ℝ) * (min (1 - κ) κ) ^ 2 * gdErrorFun lam η s ≤
      (lam⁻¹ + s⁻¹) * ((1 - η * s) ^ j - lam / (lam + s)) ^ 2 := by
  have hs0 : 0 < s := hs_mem.1
  have hs_ub : s ≤ η * lam ^ 2 * κ / 4 := hs_mem.2
  have hs_le_ηlam2 : s ≤ η * lam ^ 2 := by
    have h1 : κ / 4 ≤ 1 := by linarith
    have h2 : η * lam ^ 2 * κ / 4 = (η * lam ^ 2) * (κ / 4) := by ring
    nlinarith [show 0 ≤ η * lam ^ 2 by positivity]
  have hηlam2_le : η * lam ^ 2 ≤ lam := by
    have h1 : η * lam ^ 2 = (η * lam) * lam := by ring
    nlinarith
  have hs_le_lam : s ≤ lam := hs_le_ηlam2.trans hηlam2_le
  have herr_eq : gdErrorFun lam η s = η ^ 2 * s := gdErrorFun_of_le hηlam2_le hs_le_ηlam2
  have hηs_pos : 0 < η * s := mul_pos hη hs0
  have hηs_lt : η * s < 1 := by
    have h1 : η * s ≤ η * lam := mul_le_mul_of_nonneg_left hs_le_lam hη.le
    have h2 : η * lam < 1 := by
      by_contra hge
      push Not at hge
      have h1_eq : η * lam = 1 := le_antisymm hηlam hge
      rw [h1_eq, inv_one] at hdiv
      have hℓ_lt_r : (ℓ : ℝ) < ((1 : ℤ) : ℝ) := by
        norm_num
        linarith
      have hℓ_gt_r : (0 : ℝ) < (ℓ : ℝ) := by linarith
      have hℓ_lt : ℓ < (1 : ℤ) := Int.cast_lt.mp hℓ_lt_r
      have hℓ_gt : (0 : ℤ) < ℓ := Int.cast_pos.mp hℓ_gt_r
      omega
    exact h1.trans_lt h2
  have h1m_pos : 0 < 1 - η * s := sub_pos.mpr hηs_lt
  have h1m_le : 1 - η * s ≤ 1 := sub_le_self 1 hηs_pos.le
  have hs_inv : s < η⁻¹ := lt_inv_of_mul_lt_one hη hηs_lt
  have hℓ_pos : (0 : ℤ) < ℓ := by
    have h1 : 1 ≤ (η * lam)⁻¹ := one_le_inv₀ (mul_pos hη hlam) |>.mpr hηlam
    have h2 : (0 : ℝ) < (ℓ : ℝ) := by linarith
    exact Int.cast_pos.mp h2
  let ℓ₀ : ℕ := ℓ.toNat
  have hℓ₀_cast : (ℓ₀ : ℝ) = (ℓ : ℝ) := by
    dsimp [ℓ₀]
    exact_mod_cast Int.toNat_of_nonneg hℓ_pos.le
  have hlam_div_lb : (1 / 2 : ℝ) ≤ lam / (lam + s) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hinv_sum_lb : s⁻¹ ≤ lam⁻¹ + s⁻¹ := le_add_of_nonneg_left (inv_nonneg.mpr hlam.le)
  rcases le_or_gt (ℓ₀ + 1) j with hjl | hjl
  · have hj_lb : (η * lam)⁻¹ + (1 - κ) ≤ (j : ℝ) := by
      have h1 : (ℓ₀ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjl
      linarith
    have htstar_le : optIterCount lam η s ≤ (η * lam)⁻¹ := by
      have h := optIterCount_antitoneOn hlam hη ⟨le_rfl, inv_pos.mpr hη⟩ ⟨hs0.le, hs_inv⟩ hs0.le
      rwa [optIterCount_zero] at h
    have hexp_ge : 1 - κ ≤ (j : ℝ) - optIterCount lam η s := by linarith
    have hrpow_ub : (1 - η * s) ^ ((j : ℝ) - optIterCount lam η s) ≤
        1 - (1 - κ) * (η * s) := by
      have h1 : (1 - η * s) ^ ((j : ℝ) - optIterCount lam η s) ≤ (1 - η * s) ^ (1 - κ) :=
        Real.rpow_le_rpow_of_exponent_ge h1m_pos h1m_le hexp_ge
      have h2 : (1 - η * s) ^ (1 - κ) ≤ 1 - (1 - κ) * (η * s) :=
        bernoulli_le_one hηs_lt.le (by linarith) (by linarith)
      exact h1.trans h2
    have hdiff_lb : (1 / 2 : ℝ) * ((1 - κ) * (η * s)) ≤
        lam / (lam + s) - (1 - η * s) ^ j := by
      have hdiff_eq : lam / (lam + s) - (1 - η * s) ^ j =
          (lam / (lam + s)) * (1 - (1 - η * s) ^ ((j : ℝ) - optIterCount lam η s)) := by
        rw [← rpow_optIterCount_eq hlam hη hs0 hηs_lt, ← Real.rpow_natCast (1 - η * s) j]
        have hadd : (1 - η * s) ^ optIterCount lam η s *
            (1 - η * s) ^ ((j : ℝ) - optIterCount lam η s) =
            (1 - η * s) ^ (j : ℝ) := by
          rw [← Real.rpow_add h1m_pos, add_sub_cancel]
        linarith
      rw [hdiff_eq]
      have hfac_lb : (1 - κ) * (η * s) ≤
          1 - (1 - η * s) ^ ((j : ℝ) - optIterCount lam η s) := by linarith
      exact mul_le_mul hlam_div_lb hfac_lb (by positivity) (by positivity)
    have hsq_lb : (1 / 4 : ℝ) * (1 - κ) ^ 2 * (η ^ 2 * s ^ 2) ≤
        ((1 - η * s) ^ j - lam / (lam + s)) ^ 2 := by
      have heq : ((1 - η * s) ^ j - lam / (lam + s)) ^ 2 =
          (lam / (lam + s) - (1 - η * s) ^ j) ^ 2 := by ring
      have hsq_lhs : ((1 / 2 : ℝ) * ((1 - κ) * (η * s))) ^ 2 =
          (1 / 4 : ℝ) * (1 - κ) ^ 2 * (η ^ 2 * s ^ 2) := by ring
      rw [heq, ← hsq_lhs]
      exact sq_le_sq_of_nonneg (by positivity) hdiff_lb
    have hterm_lb : (1 / 4 : ℝ) * (1 - κ) ^ 2 * (η ^ 2 * s) ≤
        (lam⁻¹ + s⁻¹) * ((1 - η * s) ^ j - lam / (lam + s)) ^ 2 := by
      calc
        (1 / 4 : ℝ) * (1 - κ) ^ 2 * (η ^ 2 * s)
          = s⁻¹ * ((1 / 4 : ℝ) * (1 - κ) ^ 2 * (η ^ 2 * s ^ 2)) := by field_simp
        _ ≤ (lam⁻¹ + s⁻¹) * ((1 - η * s) ^ j - lam / (lam + s)) ^ 2 :=
            mul_le_mul hinv_sum_lb hsq_lb (by positivity) (by positivity)
    have hmin_le : (1 / 16 : ℝ) * (min (1 - κ) κ) ^ 2 ≤ (1 / 4 : ℝ) * (1 - κ) ^ 2 := by
      have hsq : (min (1 - κ) κ) ^ 2 ≤ (1 - κ) ^ 2 :=
        sq_le_sq_of_nonneg (le_min (by linarith) hκ0.le) (min_le_left _ _)
      calc
        (1 / 16 : ℝ) * (min (1 - κ) κ) ^ 2 ≤ (1 / 16 : ℝ) * (1 - κ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ ≤ (1 / 4 : ℝ) * (1 - κ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    rw [herr_eq]
    exact mul_le_mul_of_nonneg_right hmin_le (by positivity) |>.trans hterm_lb
  · have hj_le : (j : ℝ) ≤ (η * lam)⁻¹ - κ := by
      have h1 : j ≤ ℓ₀ := Nat.lt_succ_iff.mp hjl
      have h2 : (j : ℝ) ≤ (ℓ₀ : ℝ) := by exact_mod_cast h1
      linarith
    have htstar_lb : (η * lam)⁻¹ - κ / 2 ≤ optIterCount lam η s := by
      have hsub := optIterCount_sub_le hlam hη hs0.le hs_le_lam hηs_lt
      have hbound : (s / lam) * (1 + (2 * η * lam)⁻¹) ≤ κ / 2 := by
        have hid : (s / lam) * (1 + (2 * η * lam)⁻¹) =
            (s / (η * lam ^ 2)) * (η * lam + 1 / 2) := by
          field_simp
        rw [hid]
        have h1 : s / (η * lam ^ 2) ≤ κ / 4 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        have h2 : η * lam + 1 / 2 ≤ 2 := by linarith
        have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith
      linarith
    have hexp_ge : κ / 2 ≤ optIterCount lam η s - (j : ℝ) := by linarith
    have hrpow_ub : (1 - η * s) ^ (optIterCount lam η s - (j : ℝ)) ≤
        1 - (κ / 2) * (η * s) := by
      have h1 : (1 - η * s) ^ (optIterCount lam η s - (j : ℝ)) ≤ (1 - η * s) ^ (κ / 2) :=
        Real.rpow_le_rpow_of_exponent_ge h1m_pos h1m_le hexp_ge
      have h2 : (1 - η * s) ^ (κ / 2) ≤ 1 - (κ / 2) * (η * s) :=
        bernoulli_le_one hηs_lt.le (by positivity) (by linarith)
      exact h1.trans h2
    have hj_rpow_lb : (1 / 2 : ℝ) ≤ (1 - η * s) ^ (j : ℝ) := by
      have h1 : lam / (lam + s) ≤ (1 - η * s) ^ (j : ℝ) := by
        rw [← rpow_optIterCount_eq hlam hη hs0 hηs_lt]
        exact Real.rpow_le_rpow_of_exponent_ge h1m_pos h1m_le (by linarith)
      exact hlam_div_lb.trans h1
    have hdiff_lb : (1 / 4 : ℝ) * κ * (η * s) ≤ (1 - η * s) ^ j - lam / (lam + s) := by
      have hdiff_eq : (1 - η * s) ^ j - lam / (lam + s) =
          (1 - η * s) ^ (j : ℝ) * (1 - (1 - η * s) ^ (optIterCount lam η s - (j : ℝ))) := by
        rw [← rpow_optIterCount_eq hlam hη hs0 hηs_lt, ← Real.rpow_natCast (1 - η * s) j]
        have hadd : (1 - η * s) ^ (j : ℝ) * (1 - η * s) ^ (optIterCount lam η s - (j : ℝ)) =
            (1 - η * s) ^ optIterCount lam η s := by
          rw [← Real.rpow_add h1m_pos, add_sub_cancel]
        linarith
      rw [hdiff_eq]
      have hfac_lb : (κ / 2) * (η * s) ≤
          1 - (1 - η * s) ^ (optIterCount lam η s - (j : ℝ)) := by linarith
      have hmul := mul_le_mul hj_rpow_lb hfac_lb (by positivity) (by positivity)
      linarith
    have hsq_lb : (1 / 16 : ℝ) * κ ^ 2 * (η ^ 2 * s ^ 2) ≤
        ((1 - η * s) ^ j - lam / (lam + s)) ^ 2 := by
      have hsq_lhs : ((1 / 4 : ℝ) * κ * (η * s)) ^ 2 =
          (1 / 16 : ℝ) * κ ^ 2 * (η ^ 2 * s ^ 2) := by ring
      rw [← hsq_lhs]
      exact sq_le_sq_of_nonneg (by positivity) hdiff_lb
    have hterm_lb : (1 / 16 : ℝ) * κ ^ 2 * (η ^ 2 * s) ≤
        (lam⁻¹ + s⁻¹) * ((1 - η * s) ^ j - lam / (lam + s)) ^ 2 := by
      calc
        (1 / 16 : ℝ) * κ ^ 2 * (η ^ 2 * s)
          = s⁻¹ * ((1 / 16 : ℝ) * κ ^ 2 * (η ^ 2 * s ^ 2)) := by field_simp
        _ ≤ (lam⁻¹ + s⁻¹) * ((1 - η * s) ^ j - lam / (lam + s)) ^ 2 :=
            mul_le_mul hinv_sum_lb hsq_lb (by positivity) (by positivity)
    have hmin_le : (1 / 16 : ℝ) * (min (1 - κ) κ) ^ 2 ≤ (1 / 16 : ℝ) * κ ^ 2 := by
      have hsq : (min (1 - κ) κ) ^ 2 ≤ κ ^ 2 :=
        sq_le_sq_of_nonneg (le_min (by linarith) hκ0.le) (min_le_right _ _)
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    rw [herr_eq]
    exact mul_le_mul_of_nonneg_right hmin_le (by positivity) |>.trans hterm_lb

/-- Lower bound on the best-in-class excess risk of gradient descent in the fine discretization
regime when $(\eta \lambda_{\star})^{-1} = \ell + \kappa$ with $\ell \in \mathbb{Z}$ and
$\kappa \in (0, 1)$:
$\frac{1}{16} \min\{1 - \kappa, \kappa\}^2 \psi \lambda_{\star}
\int_{(0, \eta \lambda_{\star}^2 \kappa / 4]} G^{\mathrm{GD}}(s) \, d\widehat{H}(s) \le
\mathcal{E}(\mathcal{C}^{\mathrm{GD}}(\eta, t))$ for all $t \ge 1$. -/
theorem gd_fine_discretization_lower {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω)
    {η κ : ℝ} {t : ℕ} {ℓ : ℤ}
    (hη0 : 0 < η)
    (hη1 : η ≤ (max (M.eigenvalues ⟨0, NeZero.pos d⟩) M.optLam)⁻¹)
    (ht : 1 ≤ t)
    (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hdiv : (η * M.optLam)⁻¹ = (ℓ : ℝ) + κ) :
    (1 / 16 : ℝ) * (min (1 - κ) κ) ^ 2 * M.ψ * M.optLam *
      ∫ s in Set.Ioc 0 (η * M.optLam ^ 2 * κ / 4),
        gdErrorFun M.optLam η s ∂(M.spectralMeasure : Measure ℝ) ≤
      M.classExcessRisk (gdGrid η t) := by
  have hlam : 0 < M.optLam := M.optLam_pos
  have hinv_le : max (M.eigenvalues ⟨0, NeZero.pos d⟩) M.optLam ≤ η⁻¹ :=
    le_inv_of_le_inv₀ hη0 hη1
  have hηlam : η * M.optLam ≤ 1 :=
    mul_le_one_of_le_inv hη0 ((le_max_right _ _).trans hinv_le)
  let A : Set ℝ := Set.Ioc 0 (η * M.optLam ^ 2 * κ / 4)
  have hind : ∫ s in A, gdErrorFun M.optLam η s ∂(M.spectralMeasure : Measure ℝ) =
      (d : ℝ)⁻¹ * ∑ i : Fin M.sampleCov.rank,
        A.indicator (gdErrorFun M.optLam η) (M.posEigenvalues i) := by
    rw [← integral_indicator measurableSet_Ioc]
    refine M.integral_spectralMeasure_of_zero_eq_zero ?_
    exact Set.indicator_of_notMem (Set.notMem_Ioc_of_le le_rfl) _
  rw [hind, M.le_classExcessRisk_iff (gdGrid η t) (gdGrid_nonempty η ht)]
  intro Φ hΦ
  change Φ ∈ @Finset.image ℕ (ℝ → ℝ) (Classical.decEq _)
    (fun j : ℕ => gdShrinker η (j + 1)) (Finset.range t) at hΦ
  rw [@Finset.mem_image ℕ (ℝ → ℝ) (Classical.decEq _)] at hΦ
  obtain ⟨j₀, _, rfl⟩ := hΦ
  rw [excessRisk_gdShrinker]
  have hsum_le :
      ∑ i : Fin M.sampleCov.rank,
        (1 / 16 : ℝ) * (min (1 - κ) κ) ^ 2 *
          A.indicator (gdErrorFun M.optLam η) (M.posEigenvalues i) ≤
      ∑ i : Fin M.sampleCov.rank,
        (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
          ((1 - η * M.posEigenvalues i) ^ (j₀ + 1) -
            M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hsi_pos : 0 < M.posEigenvalues i := M.posEigenvalues_pos i
    by_cases hmem : M.posEigenvalues i ∈ A
    · rw [Set.indicator_of_mem hmem]
      exact gd_fine_term_lower hlam hη0 hηlam hκ0 hκ1 hdiv hmem
    · rw [Set.indicator_of_notMem hmem, mul_zero]
      positivity
  have hψ : 0 < M.ψ := M.hψ
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hcoef_nn : 0 ≤ M.ψ * M.optLam / d := by positivity
  calc
    (1 / 16 : ℝ) * (min (1 - κ) κ) ^ 2 * M.ψ * M.optLam *
        ((d : ℝ)⁻¹ * ∑ i : Fin M.sampleCov.rank,
          A.indicator (gdErrorFun M.optLam η) (M.posEigenvalues i))
      = (M.ψ * M.optLam / d) * ∑ i : Fin M.sampleCov.rank,
          (1 / 16 : ℝ) * (min (1 - κ) κ) ^ 2 *
            A.indicator (gdErrorFun M.optLam η) (M.posEigenvalues i) := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ (M.ψ * M.optLam / d) * ∑ i : Fin M.sampleCov.rank,
          (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
            ((1 - η * M.posEigenvalues i) ^ (j₀ + 1) -
              M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_le hcoef_nn

private lemma coarseGDErrorFun_nonneg {lam : ℝ} (hlam : 0 < lam) (η : ℝ)
    (t : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ coarseGDErrorFun lam η t s := by
  rw [coarseGDErrorFun]
  split_ifs <;> positivity

private lemma gd_coarse_term_upper {lam η s : ℝ} {t : ℕ}
    (hlam : 0 < lam) (hη : 0 < η) (hs0 : 0 < s) (hηs : η * s ≤ 1)
    (ht1 : 1 ≤ t) (ht2 : (t : ℝ) ≤ (1 - η * lam) / (2 * η * lam)) :
    (lam⁻¹ + s⁻¹) * ((1 - η * s) ^ t - lam / (lam + s)) ^ 2 ≤
      2 * coarseGDErrorFun lam η t s := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have h2ηlamt : 2 * η * lam * (t : ℝ) ≤ 1 - η * lam := by
    rw [le_div_iff₀ (by positivity)] at ht2
    linarith
  have hηlam_pos : 0 < η * lam := mul_pos hη hlam
  have hηlamt_lt : η * lam * (t : ℝ) < 1 / 2 := by
    nlinarith [show (1 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht1]
  have hηlam_lt : η * lam < 1 := by
    nlinarith [show (1 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht1]
  let u : ℝ := (lam * (η * (t : ℝ)) ^ 2)⁻¹
  have hu_pos : 0 < u := by positivity
  have hlam_lt_inv : lam < (η * (t : ℝ))⁻¹ :=
    lt_inv_of_mul_lt_one (by positivity) (by linarith)
  have hinv_lt_u : (η * (t : ℝ))⁻¹ < u := by
    dsimp [u]
    rw [inv_lt_inv₀ (by positivity) (by positivity)]
    have heq : lam * (η * (t : ℝ)) ^ 2 = (η * lam * (t : ℝ)) * (η * (t : ℝ)) := by ring
    rw [heq]
    exact mul_lt_of_lt_one_left (by positivity) (by linarith)
  rw [coarseGDErrorFun]
  split_ifs with h1 h2 h3
  · have hpow_le : (1 - η * s) ^ t ≤ lam / (lam + s) := by
      rcases eq_or_lt_of_le hηs with hηs_eq | hηs_lt
      · rw [hηs_eq, sub_self, zero_pow (by omega)]
        positivity
      · have hs_inv : s < η⁻¹ := lt_inv_of_mul_lt_one hη hηs_lt
        have hu_lt_inv : u < η⁻¹ := h1.trans hs_inv
        have hηu_lt : η * u < 1 := mul_lt_one_of_lt_inv hη hu_lt_inv
        have h1mu_pos : 0 < 1 - η * u := sub_pos.mpr hηu_lt
        have htstar_u_le : optIterCount lam η u ≤ (t : ℝ) := by
          rw [optIterCount_of_ne_zero hu_pos.ne']
          have hnum : Real.log (1 + u / lam) ≤ (u / lam) / Real.sqrt (1 + u / lam) := by
            have h := log_one_add_div_le_inv_sqrt (div_pos hu_pos hlam)
            rw [div_le_iff₀ (div_pos hu_pos hlam)] at h
            calc
              Real.log (1 + u / lam) ≤ (Real.sqrt (1 + u / lam))⁻¹ * (u / lam) := h
              _ = (u / lam) / Real.sqrt (1 + u / lam) := by ring
          have hden : η * u ≤ -Real.log (1 - η * u) := by
            linarith [Real.log_le_sub_one_of_pos h1mu_pos]
          have hdiv : Real.log (1 + u / lam) / (-Real.log (1 - η * u)) ≤
              ((u / lam) / Real.sqrt (1 + u / lam)) / (η * u) :=
            div_le_div₀ (by positivity) hnum (mul_pos hη hu_pos) hden
          have hsqrt_lb : Real.sqrt (u / lam) ≤ Real.sqrt (1 + u / lam) :=
            Real.sqrt_le_sqrt (by linarith)
          have halg : ((u / lam) / Real.sqrt (1 + u / lam)) / (η * u) ≤ (t : ℝ) := by
            have h1' : ((u / lam) / Real.sqrt (1 + u / lam)) / (η * u) ≤
                ((u / lam) / Real.sqrt (u / lam)) / (η * u) := by
              refine div_le_div_of_nonneg_right ?_ (mul_pos hη hu_pos).le
              exact div_le_div_of_nonneg_left (by positivity)
                (Real.sqrt_pos.mpr (div_pos hu_pos hlam)) hsqrt_lb
            have h2' : (((u / lam) / Real.sqrt (u / lam)) / (η * u)) ^ 2 = (t : ℝ) ^ 2 := by
              rw [div_pow, div_pow, Real.sq_sqrt (div_pos hu_pos hlam).le]
              dsimp [u]
              field_simp
            have hlhs_nn : 0 ≤ ((u / lam) / Real.sqrt (u / lam)) / (η * u) := by positivity
            have hsq : (((u / lam) / Real.sqrt (u / lam)) / (η * u)) ≤ (t : ℝ) := by
              nlinarith
            exact h1'.trans hsq
          exact hdiv.trans halg
        have htstar_s_le : optIterCount lam η s ≤ (t : ℝ) := by
          have hanti := optIterCount_antitoneOn hlam hη
            ⟨hu_pos.le, hu_lt_inv⟩ ⟨hs0.le, hs_inv⟩ h1.le
          exact hanti.trans htstar_u_le
        have h1ms_pos : 0 < 1 - η * s := sub_pos.mpr hηs_lt
        rw [← Real.rpow_natCast (1 - η * s) t, ← rpow_optIterCount_eq hlam hη hs0 hηs_lt]
        exact Real.rpow_le_rpow_of_exponent_ge h1ms_pos (sub_le_self 1 (mul_pos hη hs0).le)
          htstar_s_le
    have hpow_nn : 0 ≤ (1 - η * s) ^ t := pow_nonneg (sub_nonneg.mpr hηs) t
    have hsq_le : ((1 - η * s) ^ t - lam / (lam + s)) ^ 2 ≤ (lam / (lam + s)) ^ 2 := by
      have h1 : -(lam / (lam + s)) ≤ (1 - η * s) ^ t - lam / (lam + s) := by linarith
      have h2 : (1 - η * s) ^ t - lam / (lam + s) ≤ lam / (lam + s) := by
        linarith [show 0 ≤ lam / (lam + s) by positivity]
      exact sq_le_sq' h1 h2
    calc
      (lam⁻¹ + s⁻¹) * ((1 - η * s) ^ t - lam / (lam + s)) ^ 2
        ≤ (lam⁻¹ + s⁻¹) * (lam / (lam + s)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = lam / (s * (lam + s)) := by field_simp; ring
      _ ≤ lam / s ^ 2 :=
          div_le_div_of_nonneg_left hlam.le (by positivity) (by nlinarith)
      _ ≤ 2 * (lam / s ^ 2) := by
          linarith [show 0 ≤ lam / s ^ 2 by positivity]
  · have hs_le_u : s ≤ u := not_lt.mp h1
    have hlam_lt_s : lam < s := hlam_lt_inv.trans h2
    let M₀ : ℝ := (lam * u) / (lam * u + s ^ 2)
    have hM₀_pos : 0 < M₀ := by positivity
    have hlam_div_le : lam / (lam + s) ≤ M₀ := by
      dsimp [M₀]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hlam hs0]
    have hpow_le : (1 - η * s) ^ t ≤ M₀ := by
      rcases eq_or_lt_of_le hηs with hηs_eq | hηs_lt
      · rw [hηs_eq, sub_self, zero_pow (by omega)]
        exact hM₀_pos.le
      · have h1ms_pos : 0 < 1 - η * s := sub_pos.mpr hηs_lt
        have hx_pos : 0 < s ^ 2 / (lam * u) := by positivity
        have hlog1 : Real.log (1 + s ^ 2 / (lam * u)) ≤ s * (η * (t : ℝ)) := by
          have ha := log_one_add_div_le_inv_sqrt hx_pos
          have hb : Real.sqrt (s ^ 2 / (lam * u)) ≤ Real.sqrt (1 + s ^ 2 / (lam * u)) :=
            Real.sqrt_le_sqrt (by linarith)
          have hc : (Real.sqrt (1 + s ^ 2 / (lam * u)))⁻¹ ≤
              (Real.sqrt (s ^ 2 / (lam * u)))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr hx_pos) hb
          have hd : Real.log (1 + s ^ 2 / (lam * u)) ≤
              (Real.sqrt (s ^ 2 / (lam * u)))⁻¹ * (s ^ 2 / (lam * u)) := by
            rw [div_le_iff₀ hx_pos] at ha
            exact ha.trans (mul_le_mul_of_nonneg_right hc hx_pos.le)
          have he : ((Real.sqrt (s ^ 2 / (lam * u)))⁻¹ * (s ^ 2 / (lam * u))) ^ 2 =
              (s * (η * (t : ℝ))) ^ 2 := by
            rw [mul_pow, inv_pow, Real.sq_sqrt hx_pos.le]
            dsimp [u]
            field_simp
          have hlhs_nn : 0 ≤ (Real.sqrt (s ^ 2 / (lam * u)))⁻¹ * (s ^ 2 / (lam * u)) := by
            positivity
          have hrhs_nn : 0 ≤ s * (η * (t : ℝ)) := by positivity
          nlinarith
        have hlog2 : η * s ≤ -Real.log (1 - η * s) := by
          linarith [Real.log_le_sub_one_of_pos h1ms_pos]
        have hlog_cmp : (t : ℝ) * Real.log (1 - η * s) ≤
            -Real.log (1 + s ^ 2 / (lam * u)) := by
          nlinarith
        rw [← Real.rpow_natCast (1 - η * s) t, Real.rpow_def_of_pos h1ms_pos, mul_comm]
        have hexp := Real.exp_le_exp.mpr hlog_cmp
        rw [← Real.log_inv, Real.exp_log (inv_pos.mpr (by positivity))] at hexp
        have hM₀_eq : (1 + s ^ 2 / (lam * u))⁻¹ = M₀ := by
          dsimp [M₀]
          field_simp
        rwa [hM₀_eq] at hexp
    have hpow_nn : 0 ≤ (1 - η * s) ^ t := pow_nonneg (sub_nonneg.mpr hηs) t
    have hlam_div_nn : 0 ≤ lam / (lam + s) := by positivity
    have hsq_le : ((1 - η * s) ^ t - lam / (lam + s)) ^ 2 ≤ M₀ ^ 2 := by
      exact sq_le_sq' (by linarith) (by linarith)
    have hM₀_sq_le : M₀ ^ 2 ≤ (lam * (η * (t : ℝ) * s) ^ 4)⁻¹ * lam := by
      have h1 : M₀ ≤ (lam * u) / s ^ 2 := by
        dsimp [M₀]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by linarith [mul_pos hlam hu_pos])
      have h2 : M₀ ^ 2 ≤ ((lam * u) / s ^ 2) ^ 2 :=
        sq_le_sq_of_nonneg hM₀_pos.le h1
      have h3 : ((lam * u) / s ^ 2) ^ 2 = (lam * (η * (t : ℝ) * s) ^ 4)⁻¹ * lam := by
        dsimp [u]
        field_simp
      exact h2.trans_eq h3
    have hinv_sum : lam⁻¹ + s⁻¹ ≤ 2 * lam⁻¹ := by
      have h1 : s⁻¹ ≤ lam⁻¹ := inv_anti₀ hlam hlam_lt_s.le
      linarith
    calc
      (lam⁻¹ + s⁻¹) * ((1 - η * s) ^ t - lam / (lam + s)) ^ 2
        ≤ (2 * lam⁻¹) * ((lam * (η * (t : ℝ) * s) ^ 4)⁻¹ * lam) :=
          mul_le_mul hinv_sum (hsq_le.trans hM₀_sq_le) (sq_nonneg _) (by positivity)
      _ = 2 * (lam * (η * (t : ℝ) * s) ^ 4)⁻¹ := by
          field_simp
  · have hpow_nn : 0 ≤ (1 - η * s) ^ t := pow_nonneg (sub_nonneg.mpr hηs) t
    have hpow_le : (1 - η * s) ^ t ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hηs) (sub_le_self 1 (by positivity))
    have hlam_div_nn : 0 ≤ lam / (lam + s) := by positivity
    have hlam_div_le : lam / (lam + s) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by positivity)
    have hsq_le : ((1 - η * s) ^ t - lam / (lam + s)) ^ 2 ≤ 1 ^ 2 :=
      sq_le_sq' (by linarith) (by linarith)
    have hinv_sum : lam⁻¹ + s⁻¹ ≤ 2 * lam⁻¹ := by
      have h1 : s⁻¹ ≤ lam⁻¹ := inv_anti₀ hlam h3.le
      linarith
    calc
      (lam⁻¹ + s⁻¹) * ((1 - η * s) ^ t - lam / (lam + s)) ^ 2
        ≤ (2 * lam⁻¹) * 1 := mul_le_mul hinv_sum (by linarith) (sq_nonneg _) (by positivity)
      _ = 2 * lam⁻¹ := mul_one _
  · have hs_le_lam : s ≤ lam := not_lt.mp h3
    have hs_lt_inv : s < (η * (t : ℝ))⁻¹ := hs_le_lam.trans_lt hlam_lt_inv
    have hηts_lt : η * (t : ℝ) * s < 1 :=
      mul_lt_one_of_lt_inv (by positivity) hs_lt_inv
    have hηs_lt : η * s < 1 := by
      have h1 : η * s ≤ η * (t : ℝ) * s := by
        have : η * (t : ℝ) * s = (t : ℝ) * (η * s) := by ring
        rw [this]
        exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast ht1)
      exact h1.trans_lt hηts_lt
    have h1ms_pos : 0 < 1 - η * s := sub_pos.mpr hηs_lt
    have ht_le_tstar : (t : ℝ) ≤ optIterCount lam η s := by
      rw [optIterCount_of_ne_zero hs0.ne']
      have hnum_lb : s / (lam + s) ≤ Real.log (1 + s / lam) := by
        have h1 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + s / lam)
        have h2 : 1 - (1 + s / lam)⁻¹ = s / (lam + s) := by
          field_simp
          ring
        linarith
      have hden_ub : -Real.log (1 - η * s) ≤ (η * s) / (1 - η * s) := by
        have h1 := Real.one_sub_inv_le_log_of_pos h1ms_pos
        have h2 : (1 - η * s)⁻¹ - 1 = (η * s) / (1 - η * s) := by
          field_simp
          ring
        linarith
      have h1ms_lb : 1 - η * lam ≤ 1 - η * s := by
        nlinarith
      have hlam_s_ub : lam + s ≤ 2 * lam := by linarith
      have hdiv_lb : (1 - η * lam) / (2 * η * lam) ≤
          Real.log (1 + s / lam) / (-Real.log (1 - η * s)) := by
        have hstep1 : (1 - η * lam) / (2 * η * lam) ≤ (1 - η * s) / (η * (lam + s)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_pos hη hlam]
        have hstep2 : (1 - η * s) / (η * (lam + s)) =
            (s / (lam + s)) / ((η * s) / (1 - η * s)) := by
          field_simp
        have hstep3 : (s / (lam + s)) / ((η * s) / (1 - η * s)) ≤
            Real.log (1 + s / lam) / (-Real.log (1 - η * s)) := by
          have h1m_neg : 1 - η * s < 1 := sub_lt_self 1 (mul_pos hη hs0)
          have hden_pos : 0 < -Real.log (1 - η * s) := neg_pos.mpr (Real.log_neg h1ms_pos h1m_neg)
          have hlog_nn : 0 ≤ Real.log (1 + s / lam) :=
            Real.log_nonneg (by linarith [div_pos hs0 hlam])
          exact div_le_div₀ hlog_nn hnum_lb hden_pos hden_ub
        exact hstep1.trans (hstep2.symm ▸ hstep3)
      exact ht2.trans hdiv_lb
    have hpow_lb : lam / (lam + s) ≤ (1 - η * s) ^ t := by
      rw [← Real.rpow_natCast (1 - η * s) t, ← rpow_optIterCount_eq hlam hη hs0 hηs_lt]
      exact Real.rpow_le_rpow_of_exponent_ge h1ms_pos (sub_le_self 1 (by positivity)) ht_le_tstar
    have hpow_le : (1 - η * s) ^ t ≤ 1 :=
      pow_le_one₀ h1ms_pos.le (sub_le_self 1 (by positivity))
    have hdiff_nn : 0 ≤ (1 - η * s) ^ t - lam / (lam + s) := sub_nonneg.mpr hpow_lb
    have hdiff_ub : (1 - η * s) ^ t - lam / (lam + s) ≤ s / (lam + s) := by
      have h1 : 1 - lam / (lam + s) = s / (lam + s) := by
        field_simp
        ring
      linarith
    have hsq_le : ((1 - η * s) ^ t - lam / (lam + s)) ^ 2 ≤ (s / (lam + s)) ^ 2 :=
      sq_le_sq_of_nonneg hdiff_nn hdiff_ub
    calc
      (lam⁻¹ + s⁻¹) * ((1 - η * s) ^ t - lam / (lam + s)) ^ 2
        ≤ (lam⁻¹ + s⁻¹) * (s / (lam + s)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = s / (lam * (lam + s)) := by field_simp; ring
      _ ≤ s / lam ^ 2 :=
          div_le_div_of_nonneg_left hs0.le (by positivity) (by nlinarith)
      _ ≤ 2 * (s / lam ^ 2) := by
          linarith [show 0 ≤ s / lam ^ 2 by positivity]

/-- Upper bound on the best-in-class excess risk of gradient descent in the coarse discretization
regime $t \le \frac{1 - \eta \lambda_{\star}}{2 \eta \lambda_{\star}}$:
$\mathcal{E}(\mathcal{C}^{\mathrm{GD}}(\eta, t)) \le
2 \psi \lambda_{\star} \int G^{\mathrm{Coarse\ GD}}(s) \, d\widehat{H}(s)$. -/
theorem gd_coarse_discretization_upper {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω)
    {η : ℝ} {t : ℕ}
    (hη0 : 0 < η)
    (hη1 : η ≤ (max (M.eigenvalues ⟨0, NeZero.pos d⟩) M.optLam)⁻¹)
    (ht : (t : ℝ) ≤ (1 - η * M.optLam) / (2 * η * M.optLam)) :
    M.classExcessRisk (gdGrid η t) ≤
      2 * M.ψ * M.optLam *
        ∫ s, coarseGDErrorFun M.optLam η t s ∂(M.spectralMeasure : Measure ℝ) := by
  have hlam : 0 < M.optLam := M.optLam_pos
  have hint : ∫ s, coarseGDErrorFun M.optLam η t s ∂(M.spectralMeasure : Measure ℝ) =
      (d : ℝ)⁻¹ * ∑ i : Fin M.sampleCov.rank,
        coarseGDErrorFun M.optLam η t (M.posEigenvalues i) :=
    M.integral_spectralMeasure_of_zero_eq_zero (coarseGDErrorFun_zero hlam hη0.le t)
  rw [hint]
  have hψ : 0 < M.ψ := M.hψ
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · have hgrid0 : gdGrid η 0 = ∅ := rfl
    have hclass0 : M.classExcessRisk (gdGrid η 0) = 0 := by
      rw [hgrid0]
      change sInf (((∅ : Finset (ℝ → ℝ)) : Set (ℝ → ℝ)).image
        fun Φ => M.excessRisk (M.spectralShrinker Φ)) = 0
      rw [Finset.coe_empty, Set.image_empty, Real.sInf_empty]
    rw [hclass0]
    have hsum_nn : 0 ≤ ∑ i : Fin M.sampleCov.rank,
        coarseGDErrorFun M.optLam η 0 (M.posEigenvalues i) :=
      Finset.sum_nonneg fun i _ =>
        coarseGDErrorFun_nonneg hlam η 0 (M.posEigenvalues_pos i).le
    positivity
  · have hmem : gdShrinker η t ∈ gdGrid η t := by
      change gdShrinker η t ∈ @Finset.image ℕ (ℝ → ℝ) (Classical.decEq _)
        (fun j : ℕ => gdShrinker η (j + 1)) (Finset.range t)
      rw [@Finset.mem_image ℕ (ℝ → ℝ) (Classical.decEq _)]
      refine ⟨t - 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_add_cancel ht_pos]
    have hclass_le : M.classExcessRisk (gdGrid η t) ≤
        M.excessRisk (M.spectralShrinker (gdShrinker η t)) := by
      rw [M.classExcessRisk_eq_min' (gdGrid η t) ⟨gdShrinker η t, hmem⟩]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
    rw [excessRisk_gdShrinker] at hclass_le
    have hinv_le : max (M.eigenvalues ⟨0, NeZero.pos d⟩) M.optLam ≤ η⁻¹ :=
      le_inv_of_le_inv₀ hη0 hη1
    have hsum_le :
        ∑ i : Fin M.sampleCov.rank,
          (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
            ((1 - η * M.posEigenvalues i) ^ t -
              M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 ≤
        ∑ i : Fin M.sampleCov.rank,
          2 * coarseGDErrorFun M.optLam η t (M.posEigenvalues i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hsi_pos : 0 < M.posEigenvalues i := M.posEigenvalues_pos i
      have hsi_le : M.posEigenvalues i ≤ M.eigenvalues ⟨0, NeZero.pos d⟩ :=
        M.eigenvalues_antitone (Fin.zero_le _)
      have hηsi : η * M.posEigenvalues i ≤ 1 :=
        mul_le_one_of_le_inv hη0 (hsi_le.trans ((le_max_left _ _).trans hinv_le))
      exact gd_coarse_term_upper hlam hη0 hsi_pos hηsi ht_pos ht
    have hcoef_nn : 0 ≤ M.ψ * M.optLam / d := by positivity
    calc
      M.classExcessRisk (gdGrid η t)
        ≤ (M.ψ * M.optLam / d) * ∑ i : Fin M.sampleCov.rank,
            (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
              ((1 - η * M.posEigenvalues i) ^ t -
                M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 := hclass_le
      _ ≤ (M.ψ * M.optLam / d) * ∑ i : Fin M.sampleCov.rank,
            2 * coarseGDErrorFun M.optLam η t (M.posEigenvalues i) :=
          mul_le_mul_of_nonneg_left hsum_le hcoef_nn
      _ = 2 * M.ψ * M.optLam *
            ((d : ℝ)⁻¹ * ∑ i : Fin M.sampleCov.rank,
              coarseGDErrorFun M.optLam η t (M.posEigenvalues i)) := by
          rw [← Finset.mul_sum]
          ring

end RiskBounds

end Papers.arxiv_2108_11872
