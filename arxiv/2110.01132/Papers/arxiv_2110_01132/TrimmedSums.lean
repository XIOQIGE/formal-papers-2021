module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, Krishna B. Athreya,
   "Extrema of Luroth Digits and a zeta function limit relation", arXiv:2110.01132,
   https://arxiv.org/abs/2110.01132. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2110_01132.LurothMap
public import Papers.arxiv_2110_01132.MoriTrimmedLaw

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trimmed Sums, Lambert $W$ Calculus, and Mori's Strong Law for Lüroth Digits

Formalization of Section 3b and Theorem 2 (`theorem:trimmed`) of Athreya and Athreya,
*Extrema of Luroth Digits and a zeta function limit relation* (`arXiv:2110.01132v1`), proved
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`megatheorem` declarations or external axioms:

1. **Scaling function `A(x) = x log x`, inverse `B(x)`, and Lambert `W` calculus**:
   `lurothScale`, `lurothInvScale`, inverse identities on `[0, ∞)` and `[1, ∞)`, regularity
   and doubling estimates for Mori's theorem, derivative formulas
   `B'(x) = 1 / (W(x) + 1)` and `(B^2)'(x) = 2x / (W(x)(W(x) + 1))`, and two-term Lambert `W`
   asymptotics.
2. **Mori tail integral `J_2 < ∞`, centering `c_k → 1`, and Theorem 2**:
   tail function `lurothTailFn`, Stieltjes series `lurothMoriJ2` with sharp bound
   `lurothMoriJ2 ≤ (W(1)^(-2) - 1) + 2 / W(1)`, `integrableOn_luroth_mori`, harmonic-sum
   asymptotics `c_k → 1`, and the almost-sure trimmed strong law
   `(S_k - M_k) / (k log k) → 1`.
3. **Section 3b intermediate-display errata disproofs and sharp repairs**:
   - Missing factor of `2` in `(B^2)'(x)` (`erratum_deriv_lurothInvScale_sq_ne`).
   - Finite truncation and missing `[0, 1)` contribution in the `J_2` display
     (`erratum_lurothMoriJ2_ne_truncated`, `erratum_lurothMoriJ2_truncated_lt`).
   - Failure of `J_2 ≤ 2 / W(1)` (`erratum_lurothMoriJ2_gt_two_div_lambertW`) alongside the
     sharp bound `lurothMoriJ2_le`.
-/

public section

namespace Papers.arxiv_2110_01132

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

noncomputable section

/-! ### 1. Scaling Function `A(x) = x log x`, Inverse `B(x)`, and Lambert `W` Calculus -/

section ScalingAndLambertW

/-- The scaling function `A(x) = x * Real.log x` used in Theorem 2. -/
def lurothScale (x : ℝ) : ℝ :=
  x * Real.log x

/-- Definitional unfolding of `lurothScale`. -/
theorem lurothScale_def : lurothScale = fun x : ℝ ↦ x * Real.log x := by rfl

/-- Pointwise evaluation of `lurothScale`. -/
@[simp, grind =]
theorem lurothScale_apply (x : ℝ) : lurothScale x = x * Real.log x := by rfl

private lemma lurothScale_eq_mulLog (x : ℝ) : lurothScale x = Real.mulLog x := by
  rw [lurothScale_apply, Real.mulLog_apply]

/-- For `1 < x`, `lurothScale x > 0`. -/
theorem lurothScale_pos {x : ℝ} (hx : 1 < x) : 0 < lurothScale x := by
  rw [lurothScale_apply]
  exact mul_pos (zero_lt_one.trans hx) (Real.log_pos hx)

/-- `lurothScale` is strictly increasing on `[1, ∞)`. -/
theorem lurothScale_strictMonoOn : StrictMonoOn lurothScale (Set.Ici (1 : ℝ)) := by
  simpa only [lurothScale_def, ← Real.mulLog_def] using Real.strictMonoOn_mulLog

/-- `lurothScale` is monotone on `[1, ∞)`. -/
theorem lurothScale_monoOn : MonotoneOn lurothScale (Set.Ici (1 : ℝ)) :=
  lurothScale_strictMonoOn.monotoneOn

/-- `lurothScale x → +∞` as `x → +∞`. -/
theorem tendsto_lurothScale_atTop : Filter.Tendsto lurothScale Filter.atTop Filter.atTop := by
  rw [lurothScale_def]
  exact Filter.tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop

/-- Regularity condition for Mori's theorem: `t ↦ lurothScale t * t ^ (-(1 / (3 / 2)))` is
monotone on `[2, ∞)`. -/
theorem lurothScale_reg_monoOn :
    MonotoneOn (fun t : ℝ ↦ lurothScale t * t ^ (-(1 / (3 / 2 : ℝ)))) (Set.Ici (2 : ℝ)) := by
  have hpow : MonotoneOn (fun t : ℝ ↦ t ^ (1 / 3 : ℝ)) (Set.Ici (2 : ℝ)) := fun _ ha _ _ hab ↦
    Real.rpow_le_rpow (by linarith [Set.mem_Ici.mp ha]) hab (by norm_num)
  have hlog : MonotoneOn Real.log (Set.Ici (2 : ℝ)) := fun _ ha _ _ hab ↦
    Real.log_le_log (by linarith [Set.mem_Ici.mp ha]) hab
  have hmul : MonotoneOn (fun t : ℝ ↦ t ^ (1 / 3 : ℝ) * Real.log t) (Set.Ici (2 : ℝ)) :=
    hpow.mul hlog (fun _ ht ↦ Real.rpow_nonneg (by linarith [Set.mem_Ici.mp ht]) _)
      (fun _ ht ↦ Real.log_nonneg (by linarith [Set.mem_Ici.mp ht]))
  refine hmul.congr fun t ht ↦ ?_
  have ht_pos : 0 < t := by linarith [Set.mem_Ici.mp ht]
  symm; rw [lurothScale_apply, mul_right_comm]; congr 1
  calc t * t ^ (-(1 / (3 / 2 : ℝ))) = t ^ (1 : ℝ) * t ^ (-2 / 3 : ℝ) := by
        rw [Real.rpow_one]; norm_num
    _ = t ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add ht_pos]; norm_num

/-- Doubling estimate `lurothScale (2 * t) ≤ 4 * lurothScale t` for all `2 ≤ t`. -/
theorem lurothScale_double_le {t : ℝ} (ht : 2 ≤ t) :
    lurothScale (2 * t) ≤ 4 * lurothScale t := by
  have ht_pos : 0 < t := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ Real.log t := Real.log_le_log zero_lt_two ht
  rw [lurothScale_apply, lurothScale_apply, Real.log_mul two_ne_zero ht_pos.ne']; nlinarith

/-- Inverse scaling function `B(x)`, extending `Real.invMulLog x = x / W_0(x)` continuously
to `B(0) = 1`. -/
def lurothInvScale (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.invMulLog x

/-- Definitional unfolding of `lurothInvScale`. -/
theorem lurothInvScale_def :
    lurothInvScale = fun x : ℝ ↦ if x = 0 then 1 else Real.invMulLog x := by rfl

/-- Pointwise evaluation of `lurothInvScale`. -/
theorem lurothInvScale_apply (x : ℝ) :
    lurothInvScale x = if x = 0 then 1 else Real.invMulLog x := by rfl

/-- Value at `0`: `lurothInvScale 0 = 1`. -/
@[simp, grind =]
theorem lurothInvScale_zero : lurothInvScale 0 = 1 := by simp [lurothInvScale_apply]

/-- Exponential representation `lurothInvScale x = Real.exp (Real.lambertW x)` for `0 ≤ x`. -/
theorem lurothInvScale_eq_exp_lambertW {x : ℝ} (hx : 0 ≤ x) :
    lurothInvScale x = Real.exp (Real.lambertW x) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · rw [lurothInvScale_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx_pos.ne',
      Real.invMulLog_eq_exp_lambertW hx_pos]

/-- Quotient representation `lurothInvScale x = x / Real.lambertW x` for `0 < x`. -/
theorem lurothInvScale_eq_div_lambertW {x : ℝ} (hx : 0 < x) :
    lurothInvScale x = x / Real.lambertW x := by
  rw [lurothInvScale_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx.ne', Real.invMulLog_apply]

/-- Positivity of `lurothInvScale x` for `0 ≤ x`. -/
theorem lurothInvScale_pos {x : ℝ} (hx : 0 ≤ x) : 0 < lurothInvScale x := by
  rw [lurothInvScale_eq_exp_lambertW hx]; exact Real.exp_pos _

/-- Lower bound `1 ≤ lurothInvScale x` for `0 ≤ x`. -/
theorem one_le_lurothInvScale {x : ℝ} (hx : 0 ≤ x) : 1 ≤ lurothInvScale x := by
  rw [lurothInvScale_eq_exp_lambertW hx, Real.one_le_exp_iff]; exact Real.lambertW_nonneg hx

/-- `lurothInvScale` is strictly increasing on `[0, ∞)`. -/
theorem lurothInvScale_strictMonoOn : StrictMonoOn lurothInvScale (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  rw [lurothInvScale_eq_exp_lambertW hx, lurothInvScale_eq_exp_lambertW hy, Real.exp_lt_exp]
  have hneg : -Real.exp (-1) ≤ 0 := (neg_lt_zero.mpr (Real.exp_pos (-1))).le
  exact Real.lambertW_strictMonoOn (hneg.trans hx) (hneg.trans hy) hxy

/-- `lurothInvScale` is monotone on `[0, ∞)`. -/
theorem lurothInvScale_monoOn : MonotoneOn lurothInvScale (Set.Ici (0 : ℝ)) :=
  lurothInvScale_strictMonoOn.monotoneOn

/-- `lurothInvScale` is continuous on `[0, ∞)`. -/
theorem continuousOn_lurothInvScale : ContinuousOn lurothInvScale (Set.Ici (0 : ℝ)) := by
  have hsub : Set.Ici (0 : ℝ) ⊆ Set.Ici (-Real.exp (-1)) :=
    Set.Ici_subset_Ici.mpr (neg_lt_zero.mpr (Real.exp_pos (-1))).le
  exact (Real.continuous_exp.comp_continuousOn (Real.continuousOn_lambertW.mono hsub)).congr
    fun _ hx ↦ lurothInvScale_eq_exp_lambertW hx

/-- `lurothInvScale x → +∞` as `x → +∞`. -/
theorem tendsto_lurothInvScale_atTop :
    Filter.Tendsto lurothInvScale Filter.atTop Filter.atTop := by
  refine (Real.tendsto_exp_atTop.comp Real.tendsto_lambertW_atTop).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
  exact (lurothInvScale_eq_exp_lambertW hx).symm

/-- Right-inverse identity `lurothScale (lurothInvScale x) = x` for all `0 ≤ x`. -/
theorem lurothScale_lurothInvScale {x : ℝ} (hx : 0 ≤ x) :
    lurothScale (lurothInvScale x) = x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · rw [lurothScale_eq_mulLog, lurothInvScale_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hx_pos.ne', Real.mulLog_invMulLog hx_pos]

/-- Left-inverse identity `lurothInvScale (lurothScale t) = t` for all `1 ≤ t`. -/
theorem lurothInvScale_lurothScale {t : ℝ} (ht : 1 ≤ t) :
    lurothInvScale (lurothScale t) = t := by
  rcases ht.eq_or_lt with rfl | ht_gt
  · simp
  · have hpos : 0 < lurothScale t := lurothScale_pos ht_gt
    rw [lurothInvScale_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne',
      lurothScale_eq_mulLog, Real.invMulLog_mulLog ht_gt]

/-- Derivative of `lurothInvScale` at `x > 0`: `B'(x) = 1 / (W_0(x) + 1)`. -/
theorem hasDerivAt_lurothInvScale {x : ℝ} (hx : 0 < x) :
    HasDerivAt lurothInvScale (1 / (Real.lambertW x + 1)) x := by
  have hx_branch : -Real.exp (-1) < x := lt_trans (neg_lt_zero.mpr (Real.exp_pos (-1))) hx
  have hW_pos : 0 < Real.lambertW x := Real.lambertW_pos hx
  have hW1 : Real.lambertW x + 1 ≠ 0 := by linarith
  have hexp := HasDerivAt.exp (Real.hasDerivAt_lambertW hx_branch)
  have hval : Real.exp (Real.lambertW x) *
      (Real.exp (-Real.lambertW x) / (1 + Real.lambertW x)) = 1 / (Real.lambertW x + 1) := by
    rw [Real.exp_neg]; field_simp [Real.exp_ne_zero _, hW1]; ring
  rw [hval] at hexp
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact lurothInvScale_eq_exp_lambertW ht.le

/-- Pointwise derivative `deriv lurothInvScale x = 1 / (Real.lambertW x + 1)` for `x > 0`. -/
theorem deriv_lurothInvScale {x : ℝ} (hx : 0 < x) :
    deriv lurothInvScale x = 1 / (Real.lambertW x + 1) :=
  (hasDerivAt_lurothInvScale hx).deriv

/-- Derivative of `B(x)^2` at `x > 0`:
`(lurothInvScale ^ 2)'(x) = 2 * x / (Real.lambertW x * (Real.lambertW x + 1))`. -/
theorem hasDerivAt_lurothInvScale_sq {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ lurothInvScale t ^ 2)
      (2 * x / (Real.lambertW x * (Real.lambertW x + 1))) x := by
  have hW_pos : 0 < Real.lambertW x := Real.lambertW_pos hx
  have hW1 : Real.lambertW x + 1 ≠ 0 := by linarith
  have hsq := (hasDerivAt_lurothInvScale hx).pow 2
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hsq
  convert hsq using 1
  rw [lurothInvScale_eq_div_lambertW hx]; field_simp [hW_pos.ne', hW1]

/-- Pointwise derivative of `lurothInvScale ^ 2` for `x > 0`. -/
theorem deriv_lurothInvScale_sq {x : ℝ} (hx : 0 < x) :
    deriv (fun t : ℝ ↦ lurothInvScale t ^ 2) x =
      2 * x / (Real.lambertW x * (Real.lambertW x + 1)) :=
  (hasDerivAt_lurothInvScale_sq hx).deriv

/-- Two-term asymptotic expansion `W_0(x) - (log x - log (log x)) → 0` as `x → +∞`. -/
theorem tendsto_lambertW_asymptotic :
    Filter.Tendsto (fun x : ℝ ↦ Real.lambertW x - (Real.log x - Real.log (Real.log x)))
      Filter.atTop (𝓝 0) :=
  Real.tendsto_lambertW_sub_log_add_log_log_atTop

end ScalingAndLambertW

/-! ### 2. Mori Integral `J_2`, Antiderivative `2 / W(1)`, Centering `c_k → 1`, and Theorem 2 -/

section MoriAndTrimmedLaw

/-- Tail probability function `F(x) = 1 / (⌊x⌋₊ + 1)` of the Lüroth distribution. -/
def lurothTailFn (x : ℝ) : ℝ :=
  1 / ((⌊x⌋₊ : ℝ) + 1)

/-- Definitional unfolding of `lurothTailFn`. -/
theorem lurothTailFn_def : lurothTailFn = fun x : ℝ ↦ 1 / ((⌊x⌋₊ : ℝ) + 1) := by rfl

/-- Pointwise evaluation of `lurothTailFn`. -/
@[simp, grind =]
theorem lurothTailFn_apply (x : ℝ) : lurothTailFn x = 1 / ((⌊x⌋₊ : ℝ) + 1) := by rfl

/-- For `0 ≤ x`, `lurothTailFn x` equals `lurothMeasure.real {n : ℕ | x < (n : ℝ)}`. -/
theorem lurothTailFn_eq_measureReal {x : ℝ} (hx : 0 ≤ x) :
    lurothTailFn x = lurothMeasure.real {n : ℕ | x < (n : ℝ)} :=
  (lurothMeasure_real_gt hx).symm

/-- Summand of the Stieltjes representation of Mori's integral `J_2` on `[n - 1, n]`. -/
def lurothMoriJ2Term (n : ℕ) : ℝ :=
  (1 / (n : ℝ) ^ 2) * (lurothInvScale n ^ 2 - lurothInvScale (n - 1 : ℕ) ^ 2)

/-- Definitional unfolding of `lurothMoriJ2Term`. -/
theorem lurothMoriJ2Term_def :
    lurothMoriJ2Term = fun n : ℕ ↦
      (1 / (n : ℝ) ^ 2) * (lurothInvScale n ^ 2 - lurothInvScale (n - 1 : ℕ) ^ 2) := by rfl

/-- Pointwise evaluation of `lurothMoriJ2Term`. -/
@[simp, grind =]
theorem lurothMoriJ2Term_apply (n : ℕ) :
    lurothMoriJ2Term n =
      (1 / (n : ℝ) ^ 2) * (lurothInvScale n ^ 2 - lurothInvScale (n - 1 : ℕ) ^ 2) := by rfl

/-- The `[0, 1)` contribution to `lurothMoriJ2`:
`lurothMoriJ2Term 1 = Real.lambertW 1 ^ (-2 : ℤ) - 1`. -/
theorem lurothMoriJ2Term_one :
    lurothMoriJ2Term 1 = Real.lambertW 1 ^ (-2 : ℤ) - 1 := by
  rw [lurothMoriJ2Term_apply, Nat.cast_one, one_pow, div_one, one_mul, Nat.sub_self,
    Nat.cast_zero, lurothInvScale_zero, one_pow, lurothInvScale_eq_div_lambertW zero_lt_one,
    one_div, inv_pow, ← zpow_natCast, zpow_neg]
  norm_cast

private lemma lurothMoriJ2Term_pos {n : ℕ} (hn : 1 ≤ n) : 0 < lurothMoriJ2Term n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlt_cast : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast Nat.sub_lt hn zero_lt_one
  have hB_lt : lurothInvScale ((n - 1 : ℕ) : ℝ) < lurothInvScale (n : ℝ) :=
    lurothInvScale_strictMonoOn (Set.mem_Ici.mpr (Nat.cast_nonneg _))
      (Set.mem_Ici.mpr (Nat.cast_nonneg _)) hlt_cast
  have hB_pos : 0 < lurothInvScale ((n - 1 : ℕ) : ℝ) := lurothInvScale_pos (Nat.cast_nonneg _)
  rw [lurothMoriJ2Term_apply]
  exact mul_pos (by positivity) (by nlinarith)

/-- Mori's integral `J_2 = ∫_0^∞ F(x)^2 dB^2(x)` expressed as a series over `n ≥ 1`. -/
def lurothMoriJ2 : ℝ :=
  ∑' n : ℕ, lurothMoriJ2Term (n + 1)

/-- Definitional unfolding of `lurothMoriJ2`. -/
theorem lurothMoriJ2_def : lurothMoriJ2 = ∑' n : ℕ, lurothMoriJ2Term (n + 1) := by rfl

private lemma antideriv_lambertW_spec {a : ℝ} (ha : 0 < a) :
    ContinuousWithinAt (fun x : ℝ ↦ -2 / Real.lambertW x) (Set.Ici a) a ∧
      (∀ x ∈ Set.Ioi a, HasDerivAt (fun t : ℝ ↦ -2 / Real.lambertW t)
        (2 / (x * Real.lambertW x * (Real.lambertW x + 1))) x) ∧
      (∀ x ∈ Set.Ioi a, 0 ≤ 2 / (x * Real.lambertW x * (Real.lambertW x + 1))) ∧
      Filter.Tendsto (fun x : ℝ ↦ -2 / Real.lambertW x) Filter.atTop (𝓝 0) := by
  have ha_br : -Real.exp (-1) < a := lt_trans (neg_lt_zero.mpr (Real.exp_pos (-1))) ha
  refine ⟨(continuousAt_const.div (Real.continuousAt_lambertW ha_br)
    (Real.lambertW_pos ha).ne').continuousWithinAt, ?_, ?_,
    tendsto_const_nhds.div_atTop Real.tendsto_lambertW_atTop⟩
  · intro x hx
    have hx_pos : 0 < x := lt_trans ha (Set.mem_Ioi.mp hx)
    have hWx_pos : 0 < Real.lambertW x := Real.lambertW_pos hx_pos
    have hWx1 : Real.lambertW x + 1 ≠ 0 := by linarith
    have hmul := ((Real.hasDerivAt_lambertW_of_ne_zero
      (lt_trans (neg_lt_zero.mpr (Real.exp_pos (-1))) hx_pos) hx_pos.ne').inv
      hWx_pos.ne').const_mul (-2 : ℝ)
    convert hmul using 1
    · ext t; simp [div_eq_mul_inv]
    · field_simp [hx_pos.ne', hWx_pos.ne', hWx1]; ring
  · intro x hx
    have hx_pos : 0 < x := lt_trans ha (Set.mem_Ioi.mp hx)
    have hWx_pos : 0 < Real.lambertW x := Real.lambertW_pos hx_pos
    positivity

/-- Integrability of `x ↦ 2 / (x * W_0(x) * (W_0(x) + 1))` on `(a, ∞)` for `0 < a`. -/
theorem integrableOn_one_div_lambertW_antideriv {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ 2 / (x * Real.lambertW x * (Real.lambertW x + 1))) (Set.Ioi a) volume :=
  let h := antideriv_lambertW_spec ha
  integrableOn_Ioi_deriv_of_nonneg h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Exact improper integral `∫ x in Ioi a, 2 / (x * W_0(x) * (W_0(x) + 1)) = 2 / W_0(a)` for
`0 < a`. -/
theorem integral_one_div_lambertW_antideriv {a : ℝ} (ha : 0 < a) :
    ∫ x in Set.Ioi a, 2 / (x * Real.lambertW x * (Real.lambertW x + 1)) =
      2 / Real.lambertW a := by
  let h := antideriv_lambertW_spec ha
  rw [integral_Ioi_of_hasDerivAt_of_nonneg h.1 h.2.1 h.2.2.1 h.2.2.2, zero_sub, neg_div, neg_neg]

/-- Specialization at `a = 1`:
`∫ x in Ioi 1, 2 / (x * W_0(x) * (W_0(x) + 1)) = 2 / W_0(1)`. -/
theorem integral_one_div_lambertW_antideriv_one :
    ∫ x in Set.Ioi (1 : ℝ), 2 / (x * Real.lambertW x * (Real.lambertW x + 1)) =
      2 / Real.lambertW 1 :=
  integral_one_div_lambertW_antideriv zero_lt_one

private lemma lurothMoriJ2Term_succ_le_integral (k : ℕ) (hk : 1 ≤ k) :
    lurothMoriJ2Term (k + 1) ≤
      ∫ x in Set.Ioc (k : ℝ) ((k : ℝ) + 1),
        2 / (x * Real.lambertW x * (Real.lambertW x + 1)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_le : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hI_int : IntegrableOn (fun x : ℝ ↦ 2 / (x * Real.lambertW x * (Real.lambertW x + 1)))
      (Set.Ioc (k : ℝ) ((k : ℝ) + 1)) volume :=
    (integrableOn_one_div_lambertW_antideriv zero_lt_one).mono_set
      (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by exact_mod_cast hk)))
  have hderiv_int : IntervalIntegrable
      (fun x : ℝ ↦ 2 * x / (Real.lambertW x * (Real.lambertW x + 1))) volume k ((k : ℝ) + 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    have hsub : Set.uIcc (k : ℝ) ((k : ℝ) + 1) ⊆ Set.Ici (-Real.exp (-1)) := by
      rw [Set.uIcc_of_le hk_le]; intro x hx
      exact (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans (le_trans hk_pos.le hx.1)
    refine (continuousOn_const.mul continuousOn_id).div
      ((Real.continuousOn_lambertW.mono hsub).mul
        ((Real.continuousOn_lambertW.mono hsub).add continuousOn_const)) fun x hx ↦ ?_
    rw [Set.uIcc_of_le hk_le] at hx
    have hW : 0 < Real.lambertW x := Real.lambertW_pos (lt_of_lt_of_le hk_pos hx.1)
    positivity
  have hftc : lurothInvScale ((k + 1 : ℕ) : ℝ) ^ 2 - lurothInvScale (k : ℝ) ^ 2 =
      ∫ x in Set.Ioc (k : ℝ) ((k : ℝ) + 1),
        2 * x / (Real.lambertW x * (Real.lambertW x + 1)) := by
    rw [← intervalIntegral.integral_of_le hk_le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ by
        rw [Set.uIcc_of_le hk_le] at hx
        exact hasDerivAt_lurothInvScale_sq (lt_of_lt_of_le hk_pos hx.1)) hderiv_int]
    push_cast; rfl
  have hscaled : lurothMoriJ2Term (k + 1) = ∫ x in Set.Ioc (k : ℝ) ((k : ℝ) + 1),
      (1 / ((k + 1 : ℕ) : ℝ) ^ 2) * (2 * x / (Real.lambertW x * (Real.lambertW x + 1))) := by
    rw [integral_const_mul, ← hftc, lurothMoriJ2Term_apply, Nat.add_sub_cancel]
  rw [hscaled]
  refine setIntegral_mono_on
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hk_le).mp hderiv_int).const_mul _)
    hI_int measurableSet_Ioc fun x hx ↦ ?_
  have hx_pos : 0 < x := lt_trans hk_pos hx.1
  have hWx_pos : 0 < Real.lambertW x := Real.lambertW_pos hx_pos
  have hWx1 : Real.lambertW x + 1 ≠ 0 := by linarith
  have h1_le : 1 / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / x ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hx_pos)
      (pow_le_pow_left₀ hx_pos.le (by push_cast; exact hx.2) 2)
  calc (1 / ((k + 1 : ℕ) : ℝ) ^ 2) * (2 * x / (Real.lambertW x * (Real.lambertW x + 1)))
      ≤ (1 / x ^ 2) * (2 * x / (Real.lambertW x * (Real.lambertW x + 1))) :=
        mul_le_mul_of_nonneg_right h1_le (by positivity)
    _ = 2 / (x * Real.lambertW x * (Real.lambertW x + 1)) := by
        field_simp [hx_pos.ne', hWx_pos.ne', hWx1]

private lemma sum_lurothMoriJ2Term_tail_le (N : ℕ) :
    ∑ k ∈ Finset.range N, lurothMoriJ2Term (k + 2) ≤ 2 / Real.lambertW 1 := by
  let f : ℝ → ℝ := fun x ↦ 2 / (x * Real.lambertW x * (Real.lambertW x + 1))
  have hf_int : IntegrableOn f (Set.Ioi (1 : ℝ)) volume :=
    integrableOn_one_div_lambertW_antideriv zero_lt_one
  have hadj : ∀ k : ℕ, IntervalIntegrable f volume ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) :=
    fun k ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)).mpr
      (hf_int.mono_set (Set.Ioc_subset_Ioi_self.trans
        (Set.Ioi_subset_Ioi (by exact_mod_cast Nat.succ_pos k))))
  have hsum_eq : ∑ k ∈ Finset.range N,
      ∫ x in Set.Ioc ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) + 1), f x =
      ∫ x in Set.Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ), f x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) (n := N) (fun k _ ↦ hadj k)
    rw [show (((0 + 1 : ℕ) : ℝ)) = 1 by norm_num,
      intervalIntegral.integral_of_le (by exact_mod_cast Nat.succ_pos N)] at h
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h
    rw [← intervalIntegral.integral_of_le (by push_cast; linarith)]; push_cast; rfl
  have hmono_set : ∫ x in Set.Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ), f x ≤
      ∫ x in Set.Ioi (1 : ℝ), f x := by
    refine setIntegral_mono_set hf_int ?_ Set.Ioc_subset_Ioi_self.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have hWx_pos : 0 < Real.lambertW x := Real.lambertW_pos hx_pos
    dsimp [f]; positivity
  calc ∑ k ∈ Finset.range N, lurothMoriJ2Term (k + 2)
      ≤ ∑ k ∈ Finset.range N,
          ∫ x in Set.Ioc ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) + 1), f x :=
        Finset.sum_le_sum fun k _ ↦ lurothMoriJ2Term_succ_le_integral (k + 1) (Nat.succ_pos k)
    _ = ∫ x in Set.Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ), f x := hsum_eq
    _ ≤ ∫ x in Set.Ioi (1 : ℝ), f x := hmono_set
    _ = 2 / Real.lambertW 1 := integral_one_div_lambertW_antideriv_one

private lemma summable_lurothMoriJ2Term_tail :
    Summable (fun k : ℕ ↦ lurothMoriJ2Term (k + 2)) :=
  summable_of_sum_range_le (fun k ↦ (lurothMoriJ2Term_pos (by omega : 1 ≤ k + 2)).le)
    sum_lurothMoriJ2Term_tail_le

/-- Summability of `n ↦ lurothMoriJ2Term (n + 1)`. -/
theorem summable_lurothMoriJ2Term_succ :
    Summable (fun n : ℕ ↦ lurothMoriJ2Term (n + 1)) :=
  (summable_nat_add_iff 1).mp summable_lurothMoriJ2Term_tail

/-- Summability of `lurothMoriJ2Term`. -/
theorem summable_lurothMoriJ2Term : Summable lurothMoriJ2Term :=
  (summable_nat_add_iff 1).mp summable_lurothMoriJ2Term_succ

/-- Sharp upper bound proving finiteness of Mori's integral `J_2`:
`lurothMoriJ2 ≤ (Real.lambertW 1 ^ (-2 : ℤ) - 1) + 2 / Real.lambertW 1`. -/
theorem lurothMoriJ2_le :
    lurothMoriJ2 ≤ (Real.lambertW 1 ^ (-2 : ℤ) - 1) + 2 / Real.lambertW 1 := by
  rw [lurothMoriJ2_def, summable_lurothMoriJ2Term_succ.tsum_eq_zero_add, zero_add,
    lurothMoriJ2Term_one]
  exact add_le_add le_rfl
    (summable_lurothMoriJ2Term_tail.tsum_le_of_sum_range_le sum_lurothMoriJ2Term_tail_le)

/-- Mori `J_2` integrability condition on `[2, ∞)` for any i.i.d. Lüroth sequence. -/
theorem integrableOn_luroth_mori {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℕ} (hX : ProbabilityTheory.IsIIDSample X lurothMeasure μ) (i : ℕ) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t * (μ.real {ω | lurothScale t < (X i ω : ℝ)}) ^ 2)
      (Set.Ici (2 : ℝ)) volume := by
  let y₀ : ℝ := lurothScale 2
  have hy₀_pos : 0 < y₀ := lurothScale_pos one_lt_two
  let g : ℝ → ℝ := fun x ↦ 1 / x
  let B' : ℝ → ℝ := fun x ↦ 1 / (Real.lambertW x + 1)
  have hbound : ∀ x ∈ Set.Ioi y₀, μ.real {ω | x < (X i ω : ℝ)} ≤ g x := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hy₀_pos hx
    have hmap : μ.real {ω | x < (X i ω : ℝ)} = lurothMeasure.real {n : ℕ | x < (n : ℝ)} := by
      change μ.real (X i ⁻¹' {n : ℕ | x < (n : ℝ)}) = _
      rw [measureReal_def, ← Measure.map_apply (hX.measurable i) .of_discrete, hX.map_eq i,
        measureReal_def]
    rw [hmap, lurothMeasure_real_gt hx_pos.le]
    exact one_div_le_one_div_of_le hx_pos (Nat.lt_floor_add_one x).le
  have hg_int : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ g x ^ 2 * (2 * lurothInvScale x * B' x)) (Set.Ici y₀) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine (integrableOn_one_div_lambertW_antideriv hy₀_pos).congr_fun (fun x hx ↦ ?_)
      measurableSet_Ioi
    have hx_pos : 0 < x := lt_trans hy₀_pos hx
    have hWx_pos : 0 < Real.lambertW x := Real.lambertW_pos hx_pos
    have hWx1 : Real.lambertW x + 1 ≠ 0 := by linarith
    dsimp only [g, B']; rw [lurothInvScale_eq_div_lambertW hx_pos]
    field_simp [hx_pos.ne', hWx_pos.ne', hWx1]
  exact integrableOn_mori_of_deriv_changeOfVars (lurothInvScale_pos hy₀_pos.le).le
    (lurothInvScale_lurothScale (by norm_num)).le
    (continuousOn_lurothInvScale.mono (Set.Ici_subset_Ici.mpr hy₀_pos.le))
    (fun x hx ↦ hasDerivAt_lurothInvScale (lt_trans hy₀_pos hx))
    (lurothInvScale_monoOn.mono (Set.Ici_subset_Ici.mpr hy₀_pos.le))
    tendsto_lurothInvScale_atTop
    (fun x hx ↦ lurothScale_lurothInvScale (lt_trans hy₀_pos hx).le) hbound hg_int

/-- Mori's conditional centering sequence `c_k` specialized to `lurothScale`. -/
def lurothCondMean {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℕ) (μ : Measure Ω)
    (k : ℕ) : ℝ :=
  moriCondMean (fun i ω ↦ (X i ω : ℝ)) lurothScale μ k

/-- Definitional unfolding of `lurothCondMean`. -/
theorem lurothCondMean_def {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℕ) (μ : Measure Ω) :
    lurothCondMean X μ = fun k ↦ moriCondMean (fun i ω ↦ (X i ω : ℝ)) lurothScale μ k := by rfl

/-- Pointwise evaluation of `lurothCondMean`. -/
@[simp, grind =]
theorem lurothCondMean_apply {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℕ) (μ : Measure Ω)
    (k : ℕ) :
    lurothCondMean X μ k = moriCondMean (fun i ω ↦ (X i ω : ℝ)) lurothScale μ k := by rfl

/-- Mori's truncated centering sequence specialized to `lurothScale`. -/
def lurothTruncMean {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℕ) (μ : Measure Ω)
    (k : ℕ) : ℝ :=
  moriTruncMean (fun i ω ↦ (X i ω : ℝ)) lurothScale μ k

/-- Definitional unfolding of `lurothTruncMean`. -/
theorem lurothTruncMean_def {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℕ) (μ : Measure Ω) :
    lurothTruncMean X μ = fun k ↦ moriTruncMean (fun i ω ↦ (X i ω : ℝ)) lurothScale μ k := by rfl

/-- Pointwise evaluation of `lurothTruncMean`. -/
@[simp, grind =]
theorem lurothTruncMean_apply {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℕ) (μ : Measure Ω)
    (k : ℕ) :
    lurothTruncMean X μ k = moriTruncMean (fun i ω ↦ (X i ω : ℝ)) lurothScale μ k := by rfl

private lemma sum_range_lurothMeasure_mul_natCast (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1), lurothMeasure.real {n} * (n : ℝ) =
      (harmonic (m + 1) : ℝ) - 1 := by
  induction m with
  | zero => simp [measureReal_def, lurothMeasure_singleton_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, lurothMeasure_real_singleton (Nat.succ_pos m),
      harmonic_succ (m + 1)]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp [hm1, hm2]; ring

private lemma integral_lurothMeasure_of_range (m : ℕ) (f : ℕ → ℝ)
    (hsupp : ∀ n, m + 1 ≤ n → f n = 0) (heq : ∀ n ≤ m, f n = (n : ℝ)) :
    ∫ n : ℕ, f n ∂lurothMeasure = (harmonic (m + 1) : ℝ) - 1 := by
  let s : Finset ℕ := Finset.range (m + 1)
  have hf_bd : ∀ n : ℕ, ‖f n‖ ≤ (m : ℝ) := fun n ↦ by
    by_cases hn : n ≤ m
    · rw [heq n hn, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hn
    · rw [hsupp n (by omega), norm_zero]; exact Nat.cast_nonneg m
  have hf_int : Integrable f lurothMeasure :=
    Integrable.of_bound (.of_discrete) m (Eventually.of_forall hf_bd)
  rw [integral_countable hf_int, tsum_eq_sum (s := s)]
  · have hcongr : ∑ n ∈ s, lurothMeasure.real {n} • f n =
        ∑ n ∈ Finset.range (m + 1), lurothMeasure.real {n} * (n : ℝ) :=
      Finset.sum_congr rfl fun n hn ↦ by
        rw [heq n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), smul_eq_mul]
    exact hcongr.trans (sum_range_lurothMeasure_mul_natCast m)
  · intro n hn
    have hge : m + 1 ≤ n := by simpa [s, Finset.mem_range] using hn
    simp [hsupp n hge]

private lemma integral_luroth_trunc_lt {M : ℝ} (hM : 0 < M) :
    ∫ n : ℕ, (if (n : ℝ) < M then (n : ℝ) else 0) ∂lurothMeasure = (harmonic ⌈M⌉₊ : ℝ) - 1 := by
  have hceil : 1 ≤ ⌈M⌉₊ := Nat.ceil_pos.mpr hM
  rcases hceil_eq : ⌈M⌉₊ with _ | m
  · omega
  · refine integral_lurothMeasure_of_range m _ (fun n hn ↦ ?_) (fun n hn ↦ ?_)
    · have hnot : ¬ (n : ℝ) < M := by rw [← Nat.lt_ceil, hceil_eq]; omega
      simp [hnot]
    · have hlt : (n : ℝ) < M := Nat.lt_ceil.mp (by omega)
      simp [hlt]

private lemma integral_luroth_trunc_le {M : ℝ} (hM : 0 ≤ M) :
    ∫ n : ℕ, (if (n : ℝ) ≤ M then (n : ℝ) else 0) ∂lurothMeasure =
      (harmonic (⌊M⌋₊ + 1) : ℝ) - 1 := by
  refine integral_lurothMeasure_of_range ⌊M⌋₊ _ (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · have hnot : ¬ (n : ℝ) ≤ M := fun h ↦ absurd (Nat.le_floor h) (by omega)
    simp [hnot]
  · simp [(Nat.le_floor_iff hM).mp hn]

private lemma tendsto_harmonic_sub_one_div_log_of_bounds {N : ℕ → ℕ}
    (hN_lo : ∀ᶠ k : ℕ in Filter.atTop, lurothScale (k : ℝ) ≤ (N k : ℝ))
    (hN_hi : ∀ᶠ k : ℕ in Filter.atTop, (N k : ℝ) ≤ lurothScale (k : ℝ) + 1) :
    Filter.Tendsto (fun k : ℕ ↦ ((harmonic (N k) : ℝ) - 1) / Real.log k)
      Filter.atTop (𝓝 1) := by
  have hlog_nat : Filter.Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_div :
      Filter.Tendsto (fun k : ℕ ↦ Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ))
        Filter.atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog_nat
  have hlow_lim : Filter.Tendsto
      (fun k : ℕ ↦ 1 + (Real.log (Real.log (k : ℝ)) - 1) / Real.log (k : ℝ))
      Filter.atTop (𝓝 1) := by
    simpa [sub_div] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (hloglog_div.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog_nat))
  have hhigh_lim : Filter.Tendsto
      (fun k : ℕ ↦ 1 + (Real.log 2 + Real.log (Real.log (k : ℝ))) / Real.log (k : ℝ))
      Filter.atTop (𝓝 1) := by
    simpa [add_div] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (((tendsto_const_nhds (x := Real.log 2)).div_atTop hlog_nat).add hloglog_div)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [hN_lo, Filter.eventually_ge_atTop 3] with k hk_lo hk
    have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
    have hlow_eq : 1 + (Real.log (Real.log (k : ℝ)) - 1) / Real.log (k : ℝ) =
        (Real.log (lurothScale (k : ℝ)) - 1) / Real.log (k : ℝ) := by
      rw [lurothScale_apply, Real.log_mul hk_pos.ne' hlog_pos.ne']
      field_simp [hlog_pos.ne']; ring
    rw [hlow_eq]
    refine div_le_div_of_nonneg_right ?_ hlog_pos.le
    have hlog_le : Real.log (lurothScale (k : ℝ)) ≤ Real.log ((N k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (lurothScale_pos hk_gt1) (by push_cast; linarith)
    linarith [log_add_one_le_harmonic (N k)]
  · filter_upwards [hN_lo, hN_hi, Filter.eventually_ge_atTop 3] with k hk_lo hk_hi hk
    have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hlog_ge1 : 1 ≤ Real.log (k : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1)
        ((Real.exp_one_lt_d9.trans (by norm_num)).le.trans hk_ge3)
    have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
    have hA_ge3 : 3 ≤ lurothScale (k : ℝ) := by rw [lurothScale_apply]; nlinarith
    have hNk_pos : (0 : ℝ) < (N k : ℝ) := lt_of_lt_of_le (by linarith) hk_lo
    have hlog_ub : Real.log (N k : ℝ) ≤
        Real.log 2 + Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) := by
      calc Real.log (N k : ℝ) ≤ Real.log (lurothScale (k : ℝ) + 1) :=
            Real.log_le_log hNk_pos hk_hi
        _ ≤ Real.log (2 * lurothScale (k : ℝ)) := Real.log_le_log (by linarith) (by linarith)
        _ = Real.log 2 + Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) := by
            rw [lurothScale_apply, Real.log_mul two_ne_zero (mul_pos hk_pos hlog_pos).ne',
              Real.log_mul hk_pos.ne' hlog_pos.ne', add_assoc]
    have hhigh_eq : 1 + (Real.log 2 + Real.log (Real.log (k : ℝ))) / Real.log (k : ℝ) =
        (Real.log 2 + Real.log (k : ℝ) + Real.log (Real.log (k : ℝ))) / Real.log (k : ℝ) := by
      field_simp [hlog_pos.ne']; ring
    rw [hhigh_eq]
    exact div_le_div_of_nonneg_right (by linarith [harmonic_le_one_add_log (N k)]) hlog_pos.le

/-- Asymptotic convergence `moriTruncMean → 1` for the non-strict truncated expectation. -/
theorem tendsto_lurothTruncMean_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℕ} (hX : ProbabilityTheory.IsIIDSample X lurothMeasure μ) :
    Filter.Tendsto (fun k : ℕ ↦ moriTruncMean (fun i ω ↦ (X i ω : ℝ)) lurothScale μ k)
      Filter.atTop (𝓝 1) := by
  have htend := tendsto_harmonic_sub_one_div_log_of_bounds
    (N := fun k ↦ ⌊lurothScale (k : ℝ)⌋₊ + 1)
    (Eventually.of_forall fun k ↦ by push_cast; exact (Nat.lt_floor_add_one _).le)
    (by
      filter_upwards [Filter.eventually_ge_atTop 3] with k hk
      have hA := (lurothScale_pos (by exact_mod_cast (by omega : 1 < k) : (1 : ℝ) < k)).le
      rw [Nat.cast_add, Nat.cast_one]; linarith [Nat.floor_le hA])
  refine htend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with k hk
  have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hA_pos : 0 < lurothScale (k : ℝ) := lurothScale_pos (by linarith)
  let ψ : ℕ → ℝ := fun n ↦ if (n : ℝ) ≤ lurothScale (k : ℝ) then (n : ℝ) else 0
  have hint_eq : ∫ ω, ψ (X 0 ω) ∂μ = ∫ n : ℕ, ψ n ∂lurothMeasure := by
    rw [← hX.map_eq 0, integral_map (hX.measurable 0).aemeasurable .of_discrete]
  rw [moriTruncMean_apply]; change _ = _; rw [show (∫ ω, _ ∂μ) = ∫ ω, ψ (X 0 ω) ∂μ from rfl,
    hint_eq, integral_luroth_trunc_le hA_pos.le, lurothScale_apply]
  have hlog_ne : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  field_simp [(by linarith : (0 : ℝ) < k).ne', hlog_ne]

/-- Asymptotic convergence `moriTruncMeanLt → 1` for the strict truncated expectation. -/
theorem tendsto_lurothTruncMeanLt_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℕ} (hX : ProbabilityTheory.IsIIDSample X lurothMeasure μ) :
    Filter.Tendsto (fun k : ℕ ↦ moriTruncMeanLt (fun i ω ↦ (X i ω : ℝ)) lurothScale μ k)
      Filter.atTop (𝓝 1) := by
  have htend := tendsto_harmonic_sub_one_div_log_of_bounds (N := fun k ↦ ⌈lurothScale (k : ℝ)⌉₊)
    (Eventually.of_forall fun k ↦ Nat.le_ceil _)
    (by
      filter_upwards [Filter.eventually_ge_atTop 3] with k hk
      have hA := (lurothScale_pos (by exact_mod_cast (by omega : 1 < k) : (1 : ℝ) < k)).le
      exact (Nat.ceil_lt_add_one hA).le)
  refine htend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with k hk
  have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hA_pos : 0 < lurothScale (k : ℝ) := lurothScale_pos (by linarith)
  let ψ : ℕ → ℝ := fun n ↦ if (n : ℝ) < lurothScale (k : ℝ) then (n : ℝ) else 0
  have hint_eq : ∫ ω, ψ (X 0 ω) ∂μ = ∫ n : ℕ, ψ n ∂lurothMeasure := by
    rw [← hX.map_eq 0, integral_map (hX.measurable 0).aemeasurable .of_discrete]
  rw [moriTruncMeanLt_apply]; change _ = _; rw [show (∫ ω, _ ∂μ) = ∫ ω, ψ (X 0 ω) ∂μ from rfl,
    hint_eq, integral_luroth_trunc_lt hA_pos, lurothScale_apply]
  have hlog_ne : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  field_simp [(by linarith : (0 : ℝ) < k).ne', hlog_ne]

/-- Asymptotic convergence `c_k → 1` for Mori's conditional centering sequence
`lurothCondMean`. -/
theorem tendsto_lurothCondMean_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℕ} (hX : ProbabilityTheory.IsIIDSample X lurothMeasure μ) :
    Filter.Tendsto (fun k : ℕ ↦ moriCondMean (fun i ω ↦ (X i ω : ℝ)) lurothScale μ k)
      Filter.atTop (𝓝 1) := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure_left
  have hprob_tend :
      Filter.Tendsto (fun k : ℕ ↦ μ.real {ω | (X 0 ω : ℝ) < lurothScale (k : ℝ)})
        Filter.atTop (𝓝 1) := by
    have hsub : Filter.Tendsto (fun k : ℕ ↦ 1 - 1 / (⌈lurothScale (k : ℝ)⌉₊ : ℝ))
        Filter.atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_atTop_mono (fun k ↦ Nat.le_ceil _)
            (tendsto_lurothScale_atTop.comp tendsto_natCast_atTop_atTop)))
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with k hk
    have hA_pos : 0 < lurothScale (k : ℝ) :=
      lurothScale_pos (by exact_mod_cast (by omega : 1 < k))
    have hset : {ω | (X 0 ω : ℝ) < lurothScale (k : ℝ)} =
        X 0 ⁻¹' {n : ℕ | (n : ℝ) < lurothScale (k : ℝ)} := rfl
    have hmeas_lt : MeasurableSet {ω | (X 0 ω : ℝ) < lurothScale (k : ℝ)} :=
      hset ▸ (hX.measurable 0) .of_discrete
    have hcompl : {ω | (X 0 ω : ℝ) < lurothScale (k : ℝ)}ᶜ =
        X 0 ⁻¹' Set.Ici ⌈lurothScale (k : ℝ)⌉₊ := by ext ω; simp [not_lt, Nat.ceil_le]
    have hpc := probReal_compl_eq_one_sub (μ := μ) hmeas_lt
    rw [hcompl, measureReal_def, ← Measure.map_apply (hX.measurable 0) .of_discrete, hX.map_eq 0,
      ← measureReal_def, lurothMeasure_real_Ici (Nat.ceil_pos.mpr hA_pos)] at hpc
    linarith
  have hdiv : Filter.Tendsto (fun k : ℕ ↦
      moriTruncMeanLt (fun i ω ↦ (X i ω : ℝ)) lurothScale μ k /
        μ.real {ω | (X 0 ω : ℝ) < lurothScale (k : ℝ)}) Filter.atTop (𝓝 (1 / 1)) :=
    (tendsto_lurothTruncMeanLt_one hX).div hprob_tend one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr fun k ↦ ?_
  rw [moriCondMean_apply, moriTruncMeanLt_apply]; ring

/-- **Theorem 2 (`theorem:trimmed`)**: For any i.i.d. Lüroth sequence `(X_i)` on `(Ω, μ)`,
almost surely `(S_k - M_k) / (k log k) → 1` as `k → ∞`. -/
theorem ae_tendsto_trimmedSampleSum_div_mul_log {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℕ} (hX : ProbabilityTheory.IsIIDSample X lurothMeasure μ) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun k : ℕ ↦ (sampleSum X k ω - (sampleMax X k ω : ℝ)) / ((k : ℝ) * Real.log k))
      Filter.atTop (𝓝 1) := by
  let XR : ℕ → Ω → ℝ := fun i ω ↦ (X i ω : ℝ)
  have hXR : ProbabilityTheory.IsIIDSample XR (Measure.map Nat.cast lurothMeasure) μ :=
    hX.comp_measurable measurable_from_top
  have hmori := tendsto_trimmedSum_sub_moriCondMean_ae hXR
    (Eventually.of_forall fun ω ↦ Nat.cast_nonneg (X 0 ω)) (x₀ := 2) (α := 3 / 2) (K := 4)
    (by norm_num) (by norm_num) (by norm_num) (fun _ ht ↦ lurothScale_pos (by linarith))
    (lurothScale_monoOn.mono (Set.Ici_subset_Ici.mpr (by norm_num)))
    tendsto_lurothScale_atTop lurothScale_reg_monoOn
    (fun _ ht ↦ lurothScale_double_le ht) (integrableOn_luroth_mori hX 0)
  have hck := tendsto_lurothCondMean_one hX
  filter_upwards [hmori] with ω hω
  have hadd := hω.add hck
  rw [zero_add] at hadd
  refine hadd.congr fun k ↦ ?_
  rw [partialSumReal_apply, ← sampleSum_apply, partialMaxReal_natCast, Finset.sup_apply,
    ← sampleMax_apply, lurothScale_apply]
  change (sampleSum X k ω - (sampleMax X k ω : ℝ)) / ((k : ℝ) * Real.log k) -
      moriCondMean XR lurothScale μ k + moriCondMean XR lurothScale μ k = _
  ring

/-- Specialization of Theorem 2 (`theorem:trimmed`) to the Lüroth digit sequence `lurothDigitSeq`
on `((0, 1], lurothUnitMeasure)`. -/
theorem ae_tendsto_lurothDigitSeq_trimmedSampleSum_div_mul_log :
    ∀ᵐ x ∂lurothUnitMeasure, Filter.Tendsto
      (fun k : ℕ ↦
        (sampleSum lurothDigitSeq k x - (sampleMax lurothDigitSeq k x : ℝ)) /
          ((k : ℝ) * Real.log k))
      Filter.atTop (𝓝 1) :=
  ae_tendsto_trimmedSampleSum_div_mul_log isIIDSample_lurothDigitSeq

end MoriAndTrimmedLaw

/-! ### 3. Section 3b Errata Disproofs and Sharp Repairs -/

section Section3bErrata

/-- **Section 3b Erratum 1 (missing factor of `2` in `(B^2)'(x)`)**:
for every `x > 0`, `2 * B(x) * B'(x) ≠ x / (W(x) * (W(x) + 1))`; the sharp repair is
`2 * x / (W(x) * (W(x) + 1))` (`hasDerivAt_lurothInvScale_sq`). -/
theorem erratum_deriv_lurothInvScale_sq_ne {x : ℝ} (hx : 0 < x) :
    2 * lurothInvScale x * deriv lurothInvScale x ≠
      x / (Real.lambertW x * (Real.lambertW x + 1)) := by
  have hW_pos : 0 < Real.lambertW x := Real.lambertW_pos hx
  have hW1 : Real.lambertW x + 1 ≠ 0 := by linarith
  rw [lurothInvScale_eq_div_lambertW hx, deriv_lurothInvScale hx]
  have heq : 2 * (x / Real.lambertW x) * (1 / (Real.lambertW x + 1)) =
      2 * (x / (Real.lambertW x * (Real.lambertW x + 1))) := by field_simp [hW_pos.ne', hW1]
  rw [heq]
  linarith [show 0 < x / (Real.lambertW x * (Real.lambertW x + 1)) by positivity]

/-- **Section 3b Erratum 2 (strict inequality under truncation and missing `[0, 1)` atom)**:
for every `N : ℕ`, `∑ n ∈ Finset.Icc 2 N, lurothMoriJ2Term n < lurothMoriJ2`. -/
theorem erratum_lurothMoriJ2_truncated_lt (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, lurothMoriJ2Term n < lurothMoriJ2 := by
  have himg : Finset.Icc 2 N ⊆ (Finset.range (N + 1)).image (· + 2) := fun n hn ↦ by
    rcases Finset.mem_Icc.mp hn with ⟨hn2, hnN⟩
    exact Finset.mem_image.mpr ⟨n - 2, Finset.mem_range.mpr (by omega), by omega⟩
  have hsub : ∑ n ∈ Finset.Icc 2 N, lurothMoriJ2Term n ≤
      ∑ n ∈ Finset.range (N + 1), lurothMoriJ2Term (n + 2) := by
    calc ∑ n ∈ Finset.Icc 2 N, lurothMoriJ2Term n
        ≤ ∑ n ∈ (Finset.range (N + 1)).image (· + 2), lurothMoriJ2Term n :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun n hn _ ↦ by
            obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hn
            exact (lurothMoriJ2Term_pos (by omega : 1 ≤ m + 2)).le
      _ = ∑ n ∈ Finset.range (N + 1), lurothMoriJ2Term (n + 2) :=
          Finset.sum_image fun _ _ _ _ h ↦ by omega
  have htail_le := summable_lurothMoriJ2Term_tail.sum_le_tsum (Finset.range (N + 1))
    fun k _ ↦ (lurothMoriJ2Term_pos (by omega : 1 ≤ k + 2)).le
  rw [lurothMoriJ2_def, summable_lurothMoriJ2Term_succ.tsum_eq_zero_add, zero_add]
  linarith [lurothMoriJ2Term_pos le_rfl]

/-- **Section 3b Erratum 2 (`≠` form)**:
for every `N : ℕ`, `lurothMoriJ2 ≠ ∑ n ∈ Finset.Icc 2 N, lurothMoriJ2Term n`. -/
theorem erratum_lurothMoriJ2_ne_truncated (N : ℕ) :
    lurothMoriJ2 ≠ ∑ n ∈ Finset.Icc 2 N, lurothMoriJ2Term n :=
  (erratum_lurothMoriJ2_truncated_lt N).ne'

private lemma le_lambertW_one_of_bound {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (h : w * ((∑ m ∈ Finset.range 6, w ^ m / m.factorial) + w ^ 6 * 7 / (720 * 6)) ≤ 1) :
    w ≤ Real.lambertW 1 := by
  rw [Real.le_lambertW_iff (by linarith [Real.exp_pos (-1)]) (by linarith)]
  have hexp := Real.exp_bound' hw0 hw1 (n := 6) (by norm_num)
  norm_num [Nat.factorial] at hexp
  have hmul := mul_le_mul_of_nonneg_left (show Real.exp w ≤
    (∑ m ∈ Finset.range 6, w ^ m / m.factorial) + w ^ 6 * 7 / (720 * 6) by
    convert hexp using 1; ring) hw0
  exact hmul.trans h

private lemma lambertW_le_of_taylor7 {n : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (h : (n : ℝ) ≤ u * (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 +
      u ^ 5 / 120 + u ^ 6 / 720)) :
    Real.lambertW (n : ℝ) ≤ u := by
  rw [Real.lambertW_le_iff (by linarith [Real.exp_pos (-1)]) (by linarith)]
  have hpoly : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 =
      ∑ m ∈ Finset.range 7, u ^ m / m.factorial := by
    simp [Finset.sum_range_succ, Nat.factorial]
  exact h.trans (mul_le_mul_of_nonneg_left (hpoly ▸ Real.sum_le_exp_of_nonneg hu 7) hu)

private lemma sum_range_lurothMoriJ2Term_eq (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1), lurothMoriJ2Term (n + 1) =
      -1 + (∑ n ∈ Finset.range m,
          (1 / ((n + 1 : ℕ) : ℝ) ^ 2 - 1 / ((n + 2 : ℕ) : ℝ) ^ 2) *
            lurothInvScale (n + 1) ^ 2) +
        (1 / ((m + 1 : ℕ) : ℝ) ^ 2) * lurothInvScale (m + 1) ^ 2 := by
  induction m with
  | zero => simp [lurothMoriJ2Term_apply]; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, lurothMoriJ2Term_apply,
      Nat.add_sub_cancel]
    push_cast; ring

private def moriUpperW8 : Fin 8 → ℝ
  | 0 => 709 / 1250 | 1 => 853 / 1000 | 2 => 21 / 20 | 3 => 1203 / 1000
  | 4 => 1327 / 1000 | 5 => 1433 / 1000 | 6 => 61 / 40 | 7 => 1607 / 1000

private lemma lambertW_succ_le_moriUpperW8 (i : Fin 8) :
    Real.lambertW ((i.1 + 1 : ℕ) : ℝ) ≤ moriUpperW8 i := by
  fin_cases i <;>
    refine lambertW_le_of_taylor7 (by norm_num [moriUpperW8]) (by norm_num [moriUpperW8])

/-- **Section 3b Erratum 3 (failure of `J_2 ≤ 2 / W(1)`)**:
`2 / Real.lambertW 1 < lurothMoriJ2`, disproving the inequality `J_2 ≤ 2 / W(1)` from omitting
the `[0, 1)` term `W(1)^(-2) - 1`. -/
theorem erratum_lurothMoriJ2_gt_two_div_lambertW :
    2 / Real.lambertW 1 < lurothMoriJ2 := by
  have hw_low : (5671 / 10000 : ℝ) ≤ Real.lambertW 1 := le_lambertW_one_of_bound (by norm_num)
    (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
  have h2W := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hw_low
  have hinv_sq_lb (i : Fin 8) :
      (((i.1 + 1 : ℕ) : ℝ) / moriUpperW8 i) ^ 2 ≤ lurothInvScale ((i.1 + 1 : ℕ) : ℝ) ^ 2 := by
    have hn_pos : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by positivity
    refine pow_le_pow_left₀ (by fin_cases i <;> norm_num [moriUpperW8]) ?_ 2
    rw [lurothInvScale_eq_div_lambertW hn_pos]
    exact div_le_div_of_nonneg_left hn_pos.le (Real.lambertW_pos hn_pos)
      (lambertW_succ_le_moriUpperW8 i)
  have hsum8_lt : ∑ n ∈ Finset.range 8, lurothMoriJ2Term (n + 1) < lurothMoriJ2 := by
    have hle9 := summable_lurothMoriJ2Term_succ.sum_le_tsum (Finset.range 9) fun n _ ↦
      (lurothMoriJ2Term_pos (Nat.succ_pos n)).le
    rw [Finset.sum_range_succ] at hle9
    rw [lurothMoriJ2_def]; linarith [lurothMoriJ2Term_pos (by omega : 1 ≤ 9)]
  let L : ℝ := -1 + (∑ i : Fin 7,
      (1 / ((i.1 + 1 : ℕ) : ℝ) ^ 2 - 1 / ((i.1 + 2 : ℕ) : ℝ) ^ 2) *
        (((i.1 + 1 : ℕ) : ℝ) / moriUpperW8 ⟨i.1, by omega⟩) ^ 2) +
      (1 / ((8 : ℕ) : ℝ) ^ 2) * (((8 : ℕ) : ℝ) / moriUpperW8 ⟨7, by omega⟩) ^ 2
  have hcoeff_lb : L ≤ ∑ n ∈ Finset.range 8, lurothMoriJ2Term (n + 1) := by
    rw [sum_range_lurothMoriJ2Term_eq 7, ← Fin.sum_univ_eq_sum_range _ 7]
    refine add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_))
      (mul_le_mul_of_nonneg_left (by convert hinv_sq_lb ⟨7, by omega⟩ using 2; norm_num)
        (by positivity))
    refine mul_le_mul_of_nonneg_left (by simpa using hinv_sq_lb ⟨i.1, by omega⟩) ?_
    have h1 : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by positivity
    have h2 : ((i.1 + 1 : ℕ) : ℝ) ≤ ((i.1 + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    linarith [one_div_le_one_div_of_le (sq_pos_of_pos h1) (pow_le_pow_left₀ h1.le h2 2)]
  have hnum : (2 / (5671 / 10000 : ℝ)) < L := by
    dsimp [L]; simp [Fin.sum_univ_succ, moriUpperW8]; norm_num
  linarith [h2W, hcoeff_lb, hnum, hsum8_lt]

end Section3bErrata

end

end Papers.arxiv_2110_01132
