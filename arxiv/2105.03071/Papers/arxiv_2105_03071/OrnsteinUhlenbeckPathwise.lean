module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piergiacomo Sabino, "Normal Tempered Stable Processes and the Pricing of Energy Derivatives",
arXiv:2105.03071 (v1), https://arxiv.org/abs/2105.03071. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.LevyProcess.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Pathwise Lévy-Driven Ornstein–Uhlenbeck Processes (`arXiv:2105.03071`)

Pathwise definitions, regularity, integral SDE and uniqueness, Markov skeleton identities, and
Riemann-sum path approximations for Lévy-driven Ornstein–Uhlenbeck processes from Section 2.3 of
Piergiacomo Sabino, *Normal Tempered Stable Processes and the Pricing
of Energy Derivatives* (`arXiv:2105.03071v1`, <https://arxiv.org/abs/2105.03071>).

## Main declarations

* `Papers.arxiv_2105_03071.ouIntegralProcess`, `Papers.arxiv_2105_03071.ouIntegralProcess_def`,
  `Papers.arxiv_2105_03071.ouIntegralProcess_zero`, `Papers.arxiv_2105_03071.ouProcess`,
  `Papers.arxiv_2105_03071.ouProcess_def`, `Papers.arxiv_2105_03071.ouProcess_zero`,
  `Papers.arxiv_2105_03071.ouIncrement`, `Papers.arxiv_2105_03071.ouIncrement_def`,
  `Papers.arxiv_2105_03071.ouIncrement_self`,
  `Papers.arxiv_2105_03071.intervalIntegrable_exp_mul_of_isCadlag`,
  `Papers.arxiv_2105_03071.isCadlag_ouIntegralProcess`,
  `Papers.arxiv_2105_03071.isCadlag_ouProcess`,
  `Papers.arxiv_2105_03071.ouProcess_sub_eq_neg_mul_integral`,
  `Papers.arxiv_2105_03071.eq_ouProcess_of_integral_eq`,
  `Papers.arxiv_2105_03071.ouIntegralProcess_add`,
  `Papers.arxiv_2105_03071.ouProcess_eq_exp_mul_add_ouIncrement`.
* Shared pathwise approximation helpers (`Papers.arxiv_2105_03071.ouIncrement_zero_left`,
  `Papers.arxiv_2105_03071.neg_mul_sub_le_abs_mul`,
  `Papers.arxiv_2105_03071.integral_mul_exp_neg_mul_sub`,
  `Papers.arxiv_2105_03071.sum_filter_le_sub`, `Papers.arxiv_2105_03071.ouRightApprox`,
  `Papers.arxiv_2105_03071.measurable_ouRightApprox`, `Papers.arxiv_2105_03071.linGrid`,
  `Papers.arxiv_2105_03071.coe_linGrid`, `Papers.arxiv_2105_03071.monotone_linGrid`,
  `Papers.arxiv_2105_03071.floor_grid_mem_Icc`,
  `Papers.arxiv_2105_03071.integral_Ioc_step_partition`,
  `Papers.arxiv_2105_03071.tendsto_ceilGrid`,
  `Papers.arxiv_2105_03071.tendsto_ouRightApprox_ouIncrement`,
  `Papers.arxiv_2105_03071.tendsto_ouRightApprox_ouIntegralProcess`) used downstream in
  `Papers.arxiv_2105_03071.OrnsteinUhlenbeck`.

## Source correspondence

`arXiv:2105.03071v1` (`Sabino_NCTS.tex`, Section 2.3 `\label{sub:sec:ou:ts}`, lines 363–420):
`\label{eq:genOU_sde}`, `\label{eq:sol:OU}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2105_03071

section PathwiseOU

variable {Ω : Type*}

/-- Pathwise stochastic convolution integral
`Z_L(t, ω) = L(t, ω) - b * ∫_0^t exp(-b * (t - s)) * L(s, ω) ds` defined via integration by parts
for any càdlàg driving path `L(·, ω)`. -/
def ouIntegralProcess (b : ℝ) (L : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  L t ω - b * ∫ s in (0 : ℝ)..t, Real.exp (-b * (t - s)) * L s ω

/-- Definitional expansion of `Papers.arxiv_2105_03071.ouIntegralProcess`. -/
theorem ouIntegralProcess_def (b : ℝ) (L : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    ouIntegralProcess b L t ω =
      L t ω - b * ∫ s in (0 : ℝ)..t, Real.exp (-b * (t - s)) * L s ω := rfl

/-- At `t = 0`, `ouIntegralProcess` vanishes whenever `L 0 ω = 0`. -/
@[simp, grind =]
theorem ouIntegralProcess_zero (b : ℝ) {L : ℝ → Ω → ℝ} {ω : Ω} (hL0 : L 0 ω = 0) :
    ouIntegralProcess b L 0 ω = 0 := by simp [ouIntegralProcess_def, hL0]

/-- Pathwise Lévy-driven Ornstein–Uhlenbeck process
`X(t, ω) = X₀(ω) * exp(-b * t) + ouIntegralProcess b L t ω`. -/
def ouProcess (b : ℝ) (X₀ : Ω → ℝ) (L : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  X₀ ω * Real.exp (-b * t) + ouIntegralProcess b L t ω

/-- Definitional expansion of `Papers.arxiv_2105_03071.ouProcess`. -/
theorem ouProcess_def (b : ℝ) (X₀ : Ω → ℝ) (L : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    ouProcess b X₀ L t ω = X₀ ω * Real.exp (-b * t) + ouIntegralProcess b L t ω := rfl

/-- At `t = 0`, `ouProcess` equals `X₀ ω` whenever `L 0 ω = 0`. -/
@[simp, grind =]
theorem ouProcess_zero (b : ℝ) (X₀ : Ω → ℝ) {L : ℝ → Ω → ℝ} {ω : Ω} (hL0 : L 0 ω = 0) :
    ouProcess b X₀ L 0 ω = X₀ ω := by simp [ouProcess_def, hL0]

/-- Pathwise Ornstein–Uhlenbeck innovation over `[s, t]`, given by
`(L(t, ω) - L(s, ω)) - b * ∫_s^t exp(-b * (t - r)) * (L(r, ω) - L(s, ω)) dr`. -/
def ouIncrement (b : ℝ) (L : ℝ → Ω → ℝ) (s t : ℝ) (ω : Ω) : ℝ :=
  (L t ω - L s ω) - b * ∫ r in s..t, Real.exp (-b * (t - r)) * (L r ω - L s ω)

/-- Definitional expansion of `Papers.arxiv_2105_03071.ouIncrement`. -/
theorem ouIncrement_def (b : ℝ) (L : ℝ → Ω → ℝ) (s t : ℝ) (ω : Ω) :
    ouIncrement b L s t ω =
      (L t ω - L s ω) - b * ∫ r in s..t, Real.exp (-b * (t - r)) * (L r ω - L s ω) := rfl

/-- Over a degenerate interval `[s, s]`, `ouIncrement` vanishes identically. -/
@[simp, grind =]
theorem ouIncrement_self (b : ℝ) (L : ℝ → Ω → ℝ) (s : ℝ) (ω : Ω) :
    ouIncrement b L s s ω = 0 := by simp [ouIncrement_def]

/-- At left endpoint `s = 0`, `ouIncrement` agrees with `ouIntegralProcess` when `L 0 ω = 0`. -/
lemma ouIncrement_zero_left (b : ℝ) {L : ℝ → Ω → ℝ} {ω : Ω} (hL0 : L 0 ω = 0) (t : ℝ) :
    ouIncrement b L 0 t ω = ouIntegralProcess b L t ω := by
  simp [ouIncrement_def, ouIntegralProcess_def, hL0]

/-- Bound `-b * (x - y) ≤ |b| * M` whenever `|x - y| ≤ M`. -/
lemma neg_mul_sub_le_abs_mul (b x y M : ℝ) (h : |x - y| ≤ M) : -b * (x - y) ≤ |b| * M :=
  (le_abs_self _).trans ((by rw [abs_mul, abs_neg] : |-b * (x - y)| = |b| * |x - y|).trans_le
    (mul_le_mul_of_nonneg_left h (abs_nonneg b)))

private lemma exists_abs_le_on_Icc_of_isCadlag {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, |f t| ≤ C := by
  obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hf isCompact_Icc).subset_closedBall 0
  exact ⟨max C 0, le_max_right C 0, fun t ht ↦
    (by simpa [Real.dist_eq] using hC ⟨t, ht, rfl⟩ : |f t| ≤ C).trans (le_max_left C 0)⟩

private lemma measurable_of_isRightContinuous {f : ℝ≥0 → ℝ} (hf : IsRightContinuous f) :
    Measurable f := by
  let g (n : ℕ) (t : ℝ≥0) : ℝ≥0 := ((Nat.floor ((t : ℝ) * (n + 1)) + 1 : ℕ) : ℝ≥0) / (n + 1)
  refine measurable_of_tendsto_metrizable (f := fun n t ↦ f (g n t)) (fun n ↦
    (measurable_of_countable (fun k : ℕ ↦ f (((k + 1 : ℕ) : ℝ≥0) / (n + 1)))).comp
      (Measurable.nat_floor (NNReal.continuous_coe.measurable.mul_const ((n : ℝ) + 1))))
    (tendsto_pi_nhds.mpr fun t ↦ ?_)
  have hm (n : ℕ) : (t : ℝ) < (g n t : ℝ) ∧ (g n t : ℝ) ≤ (t : ℝ) + 1 / (n + 1) := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    dsimp only [g]; push_cast
    exact ⟨(lt_div_iff₀ hn).mpr (Nat.lt_floor_add_one _), by
      rw [add_div]; exact add_le_add_left ((div_le_iff₀ hn).mpr
        (Nat.floor_le (mul_nonneg t.coe_nonneg hn.le))) _⟩
  refine (hf t).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_,
    .of_forall fun n ↦ NNReal.coe_lt_coe.mp (hm n).1⟩)
  rw [← NNReal.tendsto_coe]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    (fun n ↦ (hm n).1.le) (fun n ↦ (hm n).2)

private lemma intervalIntegrable_exp_mul_toNNReal (b : ℝ) {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    (t a c : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ Real.exp (-b * (t - s)) * f s.toNNReal) volume a c := by
  let R : ℝ≥0 := ⟨max |a| |c|, by positivity⟩
  obtain ⟨C, _, hC⟩ := exists_abs_le_on_Icc_of_isCadlag hf R
  have hm : Measurable (fun s : ℝ ↦ Real.exp (-b * (t - s)) * f s.toNNReal) :=
    (by fun_prop : Measurable fun s : ℝ ↦ Real.exp (-b * (t - s))).mul
      ((measurable_of_isRightContinuous hf.isRightContinuous).comp measurable_real_toNNReal)
  rw [intervalIntegrable_iff]
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
    (C := Real.exp (|b| * (|t| + (R : ℝ))) * C)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  have hmin : -(max |a| |c|) ≤ min a c :=
    le_min (by linarith [neg_abs_le a, le_max_left |a| |c|])
      (by linarith [neg_abs_le c, le_max_right |a| |c|])
  have hmax : max a c ≤ max |a| |c| :=
    max_le ((le_abs_self a).trans (le_max_left _ _)) ((le_abs_self c).trans (le_max_right _ _))
  have hs_abs : |s| ≤ (R : ℝ) := abs_le.mpr ⟨hmin.trans hs.1.le, hs.2.trans hmax⟩
  have hsR : s.toNNReal ∈ Icc 0 R := ⟨bot_le, by
    rw [← NNReal.coe_le_coe]; exact Real.toNNReal_le_iff_le_coe.mpr ((le_abs_self s).trans hs_abs)⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.mpr (neg_mul_sub_le_abs_mul b t s (|t| + R)
    ((abs_sub t s).trans (by gcongr)))) (hC s.toNNReal hsR) (abs_nonneg _) (Real.exp_nonneg _)

private lemma intervalIntegrable_exp_mul_of_le (b : ℝ) {L : ℝ → Ω → ℝ} {ω : Ω}
    (hf : IsCadlag (fun u : ℝ≥0 ↦ L (u : ℝ) ω)) (t : ℝ) {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) :
    IntervalIntegrable (fun s ↦ Real.exp (-b * (t - s)) * L s ω) volume a c := by
  rw [intervalIntegrable_iff, uIoc_of_le hac]
  have h := intervalIntegrable_iff.mp (intervalIntegrable_exp_mul_toNNReal b hf t a c)
  rw [uIoc_of_le hac] at h
  exact h.congr_fun (fun s hs ↦ by simp [Real.coe_toNNReal s (ha.trans hs.1.le)]) measurableSet_Ioc

/-- For any càdlàg path `L(·, ω)` on `ℝ≥0` and `0 ≤ t`, the discounted path
`s ↦ exp(-b * (t - s)) * L(s, ω)` is interval-integrable on `0..t`. -/
theorem intervalIntegrable_exp_mul_of_isCadlag (b : ℝ) {L : ℝ → Ω → ℝ} {ω : Ω}
    (hf : IsCadlag (fun u : ℝ≥0 ↦ L (u : ℝ) ω)) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ Real.exp (-b * (t - s)) * L s ω) volume 0 t :=
  intervalIntegrable_exp_mul_of_le b hf t le_rfl ht

private lemma continuous_ouIntegral_conv (b : ℝ) {L : ℝ → Ω → ℝ} {ω : Ω}
    (hf : IsCadlag (fun u : ℝ≥0 ↦ L (u : ℝ) ω)) :
    Continuous fun u : ℝ ↦ Real.exp (-b * u) *
      ∫ s in (0 : ℝ)..u, Real.exp (b * s) * L (s.toNNReal : ℝ) ω := by
  have hprim : Continuous fun u : ℝ ↦
      ∫ s in (0 : ℝ)..u, Real.exp (b * s) * L (s.toNNReal : ℝ) ω :=
    intervalIntegral.continuous_primitive (fun a c ↦ by
      rw [intervalIntegrable_iff]
      exact (intervalIntegrable_iff.mp (intervalIntegrable_exp_mul_toNNReal b hf 0 a c)).congr_fun
        (fun s _ ↦ by dsimp only; congr 1; congr 1; ring) measurableSet_uIoc) 0
  fun_prop

private lemma ouIntegralProcess_eq_conv_toNNReal (b : ℝ) (L : ℝ → Ω → ℝ) (ω : Ω) (u : ℝ≥0) :
    ouIntegralProcess b L (u : ℝ) ω =
      L (u : ℝ) ω - b * (Real.exp (-b * (u : ℝ)) *
        ∫ s in (0 : ℝ)..(u : ℝ), Real.exp (b * s) * L (s.toNNReal : ℝ) ω) := by
  rw [ouIntegralProcess_def]; congr 2; rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le u.coe_nonneg] at hs
  rw [Real.coe_toNNReal s hs.1,
    show Real.exp (-b * ((u : ℝ) - s)) = Real.exp (-b * (u : ℝ)) * Real.exp (b * s) by
      rw [← Real.exp_add]; congr 1; ring, mul_assoc]

/-- Sample paths of `ouIntegralProcess b L` on `ℝ≥0` are càdlàg whenever `L(·, ω)` is càdlàg. -/
theorem isCadlag_ouIntegralProcess (b : ℝ) {L : ℝ → Ω → ℝ} {ω : Ω}
    (hf : IsCadlag (fun u : ℝ≥0 ↦ L (u : ℝ) ω)) :
    IsCadlag (fun u : ℝ≥0 ↦ ouIntegralProcess b L (u : ℝ) ω) := by
  rw [show (fun u : ℝ≥0 ↦ ouIntegralProcess b L (u : ℝ) ω) =
      fun u : ℝ≥0 ↦ L (u : ℝ) ω - b * (Real.exp (-b * (u : ℝ)) *
        ∫ s in (0 : ℝ)..(u : ℝ), Real.exp (b * s) * L (s.toNNReal : ℝ) ω) from
    funext (ouIntegralProcess_eq_conv_toNNReal b L ω)]
  exact hf.sub (Continuous.const_smul ((continuous_ouIntegral_conv b hf).comp NNReal.continuous_coe)
    b).isCadlag

/-- Sample paths of `ouProcess b X₀ L` on `ℝ≥0` are càdlàg whenever `L(·, ω)` is càdlàg. -/
theorem isCadlag_ouProcess (b : ℝ) (X₀ : Ω → ℝ) {L : ℝ → Ω → ℝ} {ω : Ω}
    (hf : IsCadlag (fun u : ℝ≥0 ↦ L (u : ℝ) ω)) :
    IsCadlag (fun u : ℝ≥0 ↦ ouProcess b X₀ L (u : ℝ) ω) :=
  ((by fun_prop : Continuous fun u : ℝ≥0 ↦ X₀ ω * Real.exp (-b * (u : ℝ))).isCadlag).add
    (isCadlag_ouIntegralProcess b hf)

/-- Exact integral of `b * exp(-b * (c - r))` over `r ∈ a..c`. -/
lemma integral_mul_exp_neg_mul_sub (b a c : ℝ) :
    (∫ r in a..c, b * Real.exp (-b * (c - r))) = 1 - Real.exp (-b * (c - a)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ Real.exp (-b * (c - x)))
    (fun r _ ↦ (((hasDerivAt_id' r).const_sub c).const_mul (-b)).exp.congr_deriv (by ring))
    ((by fun_prop : Continuous fun x : ℝ ↦ b * Real.exp (-b * (c - x))).intervalIntegrable a c)]
  simp

private lemma integral_mul_exp_neg_mul_sub_left (b r t : ℝ) :
    (∫ s in r..t, b * Real.exp (-b * (s - r))) = 1 - Real.exp (-b * (t - r)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ -Real.exp (-b * (x - r)))
    (fun s _ ↦ (((hasDerivAt_id' s).sub_const r).const_mul (-b)).exp.neg.congr_deriv (by ring))
    ((by fun_prop : Continuous fun x : ℝ ↦ b * Real.exp (-b * (x - r))).intervalIntegrable r t)]
  simp; ring

private lemma setIntegral_Ioc_split {f : ℝ → ℝ} {a x b : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    (h1 : IntegrableOn f (Ioc a x)) (h2 : IntegrableOn f (Ioc x b)) :
    (∫ r in Ioc a b, f r) = (∫ r in Ioc a x, f r) + ∫ r in Ioc x b, f r := by
  rw [← Ioc_union_Ioc_eq_Ioc hax hxb, setIntegral_union
    (disjoint_left.mpr fun _ (hr1 : _ ∈ Ioc a x) (hr2 : _ ∈ Ioc x b) ↦ not_lt_of_ge hr1.2 hr2.1)
    measurableSet_Ioc h1 h2]

private lemma integrableOn_and_setIntegral_eq_zero {f : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, f x = 0) : IntegrableOn f s ∧ (∫ x in s, f x) = 0 :=
  ⟨integrableOn_zero.congr_fun (fun x hx ↦ (hf x hx).symm) hs,
    setIntegral_eq_zero_of_forall_eq_zero hf⟩

private lemma fubini_ou_double_integral (b : ℝ) {L : ℝ → Ω → ℝ} {ω : Ω}
    (hf : IsCadlag (fun u : ℝ≥0 ↦ L (u : ℝ) ω)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, b * ∫ r in (0 : ℝ)..s, Real.exp (-b * (s - r)) * L r ω) =
      ∫ r in (0 : ℝ)..t, (1 - Real.exp (-b * (t - r))) * L r ω := by
  let F : ℝ → ℝ → ℝ := fun s r ↦
    if r ≤ s then b * Real.exp (-b * (s - r)) * L (r.toNNReal : ℝ) ω else 0
  let R : ℝ≥0 := ⟨t, ht⟩
  obtain ⟨C, _, hC⟩ := exists_abs_le_on_Icc_of_isCadlag hf R
  have hmeas_F : Measurable F.uncurry := by
    have hg : Measurable (fun p : ℝ × ℝ ↦
        b * Real.exp (-b * (p.1 - p.2)) * L (p.2.toNNReal : ℝ) ω) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ b * Real.exp (-b * (p.1 - p.2))).mul
        (((measurable_of_isRightContinuous hf.isRightContinuous).comp
          measurable_real_toNNReal).comp measurable_snd)
    rw [show F.uncurry = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator
        (fun p : ℝ × ℝ ↦ b * Real.exp (-b * (p.1 - p.2)) * L (p.2.toNNReal : ℝ) ω) from
      by ext ⟨s, r⟩; by_cases hrs : r ≤ s <;> simp [F, hrs]]
    exact hg.indicator (isClosed_le continuous_snd continuous_fst).measurableSet
  have hint_prod : IntegrableOn F.uncurry (uIoc 0 t ×ˢ uIoc 0 t) := by
    rw [uIoc_of_le ht, IntegrableOn, Measure.volume_eq_prod ℝ ℝ]
    have hlt_top : (volume.prod volume) (Ioc 0 t ×ˢ Ioc 0 t) < ⊤ := by
      rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
    refine (integrableOn_const (hs := hlt_top.ne)
      (C := |b| * Real.exp (|b| * t) * C)).mono' hmeas_F.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with ⟨s, r⟩ ⟨hs, hr⟩
    dsimp only [Function.uncurry, F]; split_ifs with hrs
    · have hrR : r.toNNReal ∈ Icc 0 R := ⟨bot_le, by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1.le]; exact hr.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_mul_sub_le_abs_mul b s r t (abs_le.mpr ⟨by linarith [hs.1, hr.2],
          by linarith [hs.2, hr.1]⟩))) (abs_nonneg b)) (hC r.toNNReal hrR)
        (abs_nonneg _) (by positivity)
    · simp only [norm_zero]; positivity
  have hlhs : (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..t, F s r) =
      ∫ s in (0 : ℝ)..t, b * ∫ r in (0 : ℝ)..s, Real.exp (-b * (s - r)) * L r ω := by
    simp_rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have h1 : IntegrableOn (fun r ↦ F s r) (Ioc 0 s) := by
      have hb := intervalIntegrable_iff.mp
        ((intervalIntegrable_exp_mul_of_isCadlag b hf hs.1.le).const_mul b)
      rw [uIoc_of_le hs.1.le] at hb
      exact hb.congr_fun (fun r hr ↦ by
        dsimp only [F]; split_ifs with h
        · rw [Real.coe_toNNReal r hr.1.le]; ring
        · exact absurd hr.2 h) measurableSet_Ioc
    obtain ⟨h2, hzero⟩ := integrableOn_and_setIntegral_eq_zero measurableSet_Ioc
      (f := fun r ↦ F s r) fun r hr ↦ by
        dsimp only [F]; split_ifs with h
        · exact absurd h (not_le.mpr hr.1)
        · rfl
    rw [setIntegral_Ioc_split hs.1.le hs.2 h1 h2, hzero, add_zero,
      intervalIntegral.integral_of_le hs.1.le, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      dsimp only [F]; split_ifs with h
      · rw [Real.coe_toNNReal r hr.1.le]; ring
      · exact absurd hr.2 h
  have hrhs : (∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..t, F s r) =
      ∫ r in (0 : ℝ)..t, (1 - Real.exp (-b * (t - r))) * L r ω := by
    simp_rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    obtain ⟨h1_oo, hzero⟩ := integrableOn_and_setIntegral_eq_zero measurableSet_Ioo
      (f := fun s ↦ F s r) fun s hs ↦ by
        dsimp only [F]; split_ifs with h
        · exact absurd h (not_le.mpr hs.2)
        · rfl
    have h2 : IntegrableOn (fun s ↦ F s r) (Ioc r t) :=
      ((by fun_prop : Continuous fun s : ℝ ↦
        (b * Real.exp (-b * (s - r))) * L (r.toNNReal : ℝ) ω).integrableOn_Ioc).congr_fun
        (fun s hs ↦ by
          dsimp only [F]; split_ifs with h
          · rfl
          · exact absurd hs.1.le h) measurableSet_Ioc
    have hcongr : (∫ s in r..t, F s r) = ∫ s in r..t, (b * Real.exp (-b * (s - r))) * L r ω :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hr.2] at hs; dsimp only [F]; split_ifs with h
        · rw [Real.coe_toNNReal r hr.1.le]
        · exact absurd hs.1 h
    rw [setIntegral_Ioc_split hr.1.le hr.2 (h1_oo.congr_set_ae Ioo_ae_eq_Ioc.symm) h2,
      integral_Ioc_eq_integral_Ioo, hzero, zero_add, ← intervalIntegral.integral_of_le hr.2,
      hcongr, intervalIntegral.integral_mul_const, integral_mul_exp_neg_mul_sub_left b r t]
  rw [← hlhs, intervalIntegral_intervalIntegral_swap, hrhs]
  exact hint_prod

/-- Exact pathwise integral SDE satisfied by `ouProcess b X₀ L` for any càdlàg path `L(·, ω)`:
`ouProcess b X₀ L t ω - X₀ ω = (-b * ∫ s in 0..t, ouProcess b X₀ L s ω) + L t ω`. -/
theorem ouProcess_sub_eq_neg_mul_integral (b : ℝ) (X₀ : Ω → ℝ) {L : ℝ → Ω → ℝ} {ω : Ω}
    (hf : IsCadlag (fun u : ℝ≥0 ↦ L (u : ℝ) ω)) {t : ℝ} (ht : 0 ≤ t) :
    ouProcess b X₀ L t ω - X₀ ω = (-b * ∫ s in (0 : ℝ)..t, ouProcess b X₀ L s ω) + L t ω := by
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ X₀ ω * Real.exp (-b * s)) volume 0 t :=
    (by fun_prop : Continuous fun s : ℝ ↦ X₀ ω * Real.exp (-b * s)).intervalIntegrable 0 t
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ L s ω) volume 0 t := by
    simpa using intervalIntegrable_exp_mul_of_isCadlag 0 hf ht
  have hint3 : IntervalIntegrable
      (fun s : ℝ ↦ b * ∫ r in (0 : ℝ)..s, Real.exp (-b * (s - r)) * L r ω) volume 0 t := by
    rw [intervalIntegrable_iff, uIoc_of_le ht]
    have hc := intervalIntegrable_iff.mp
      ((Continuous.const_smul (continuous_ouIntegral_conv b hf) b).intervalIntegrable
        (μ := volume) 0 t)
    rw [uIoc_of_le ht] at hc
    refine hc.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    change b * (Real.exp (-b * s) * _) = _
    congr 1
    rw [← intervalIntegral.integral_const_mul (μ := volume) (a := (0 : ℝ)) (b := s)
      (r := Real.exp (-b * s))]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hs.1.le] at hr
    rw [Real.coe_toNNReal r hr.1, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  have h_ou_int : (∫ s in (0 : ℝ)..t, ouProcess b X₀ L s ω) =
      (∫ s in (0 : ℝ)..t, X₀ ω * Real.exp (-b * s)) + ((∫ s in (0 : ℝ)..t, L s ω) -
        ∫ s in (0 : ℝ)..t, b * ∫ r in (0 : ℝ)..s, Real.exp (-b * (s - r)) * L r ω) := by
    simp_rw [ouProcess_def, ouIntegralProcess_def]
    rw [intervalIntegral.integral_add hint1 (hint2.sub hint3),
      intervalIntegral.integral_sub hint2 hint3]
  have h_exp_int : -b * (∫ s in (0 : ℝ)..t, X₀ ω * Real.exp (-b * s)) =
      X₀ ω * (Real.exp (-b * t) - 1) := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ X₀ ω * Real.exp (-b * x))
        (fun s _ ↦ (((hasDerivAt_id' s).const_mul (-b)).exp.const_mul (X₀ ω)).congr_deriv
          (by ring))
        ((by fun_prop : Continuous fun x : ℝ ↦ -b * (X₀ ω * Real.exp (-b * x))).intervalIntegrable
          0 t)]
    simp [mul_sub]
  have h_jump_int : (∫ s in (0 : ℝ)..t, L s ω) -
      (∫ s in (0 : ℝ)..t, b * ∫ r in (0 : ℝ)..s, Real.exp (-b * (s - r)) * L r ω) =
      ∫ r in (0 : ℝ)..t, Real.exp (-b * (t - r)) * L r ω := by
    have hrew : (fun r : ℝ ↦ (1 - Real.exp (-b * (t - r))) * L r ω) =
        fun r ↦ L r ω - Real.exp (-b * (t - r)) * L r ω := funext fun r ↦ by ring
    rw [fubini_ou_double_integral b hf ht, hrew, ← intervalIntegral.integral_sub hint2
      (hint2.sub (intervalIntegrable_exp_mul_of_isCadlag b hf ht))]
    exact intervalIntegral.integral_congr fun r _ ↦ by ring
  rw [h_ou_int, mul_add, h_exp_int, h_jump_int, ouProcess_def, ouIntegralProcess_def]; ring

/-- Pathwise uniqueness for the linear integral Langevin equation driven by a càdlàg path:
any locally interval-integrable solution `Y` on `[0, ∞)` agrees with `ouProcess b (fun _ ↦ x₀) L`.
-/
theorem eq_ouProcess_of_integral_eq (b x₀ : ℝ) {L : ℝ → Ω → ℝ} {ω : Ω}
    (hf : IsCadlag (fun u : ℝ≥0 ↦ L (u : ℝ) ω)) {Y : ℝ → ℝ}
    (hY_int : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable Y volume 0 t)
    (hY_eq : ∀ t : ℝ, 0 ≤ t → Y t - x₀ = (-b * ∫ s in (0 : ℝ)..t, Y s) + L t ω) :
    ∀ t : ℝ, 0 ≤ t → Y t = ouProcess b (fun _ ↦ x₀) L t ω := by
  let X : ℝ → ℝ := fun s ↦ ouProcess b (fun _ ↦ x₀) L s ω
  let D : ℝ → ℝ := fun s ↦ if 0 ≤ s then Y s - X s else 0
  have hD_int : ∀ a c : ℝ, IntervalIntegrable D volume a c := fun a c ↦ by
    let M : ℝ := max (max a c) 0
    have hM0 : 0 ≤ M := le_max_right _ _
    have hX_int : IntervalIntegrable X volume 0 M := by
      simpa [X] using
        intervalIntegrable_exp_mul_of_isCadlag 0 (isCadlag_ouProcess b (fun _ ↦ x₀) hf) hM0
    have h_pos : IntegrableOn D (Ioc 0 M) := by
      have hsub := intervalIntegrable_iff.mp ((hY_int M hM0).sub hX_int)
      rw [uIoc_of_le hM0] at hsub
      exact hsub.congr_fun (fun s hs ↦ by simp only [D, hs.1.le, ↓reduceIte]) measurableSet_Ioc
    have h_neg : IntegrableOn D (Iic 0) :=
      (integrableOn_zero.congr_fun (fun s hs ↦ by simp only [D, not_le.mpr hs, ↓reduceIte])
        measurableSet_Iio).congr_set_ae Iio_ae_eq_Iic.symm
    rw [intervalIntegrable_iff]
    exact (by rw [← Iic_union_Ioc_eq_Iic hM0]; exact h_neg.union h_pos :
      IntegrableOn D (Iic M)).mono_set
        (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr (le_max_left _ _)))
  have hD_eq : ∀ r : ℝ, D r = -b * ∫ s in (0 : ℝ)..r, D s := fun r ↦ by
    rcases le_or_gt 0 r with hr | hr
    · have hX_int : IntervalIntegrable X volume 0 r := by
        simpa [X] using
          intervalIntegrable_exp_mul_of_isCadlag 0 (isCadlag_ouProcess b (fun _ ↦ x₀) hf) hr
      have hint_eq : (∫ s in (0 : ℝ)..r, D s) = ∫ s in (0 : ℝ)..r, (Y s - X s) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hr] at hs; simp only [D, hs.1, ↓reduceIte]
      rw [hint_eq, intervalIntegral.integral_sub (hY_int r hr) hX_int]
      simp only [D, hr, ↓reduceIte, X]
      linarith [hY_eq r hr, ouProcess_sub_eq_neg_mul_integral b (fun _ ↦ x₀) hf hr]
    · simp only [D, not_le.mpr hr, ↓reduceIte]
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hr.le,
        integral_Ioc_eq_integral_Ioo, setIntegral_eq_zero_of_forall_eq_zero
          (fun s hs ↦ by simp only [not_le.mpr hs.2, ↓reduceIte]), neg_zero, mul_zero]
  let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, D s
  have hD_cont : Continuous D := by
    rw [show D = fun r ↦ -b * I r from funext hD_eq]
    exact continuous_const.mul (intervalIntegral.continuous_primitive (fun a c ↦ hD_int a c) 0)
  have hI_deriv : ∀ r : ℝ, HasDerivAt I (D r) r := fun r ↦
    (intervalIntegral.integral_hasStrictDerivAt_right (hD_int 0 r)
      (hD_cont.stronglyMeasurableAtFilter volume _) hD_cont.continuousAt).hasDerivAt
  have hG_const := is_const_of_deriv_eq_zero
    (fun r ↦ (((hasDerivAt_id' r).const_mul b).exp.mul (hI_deriv r)).differentiableAt)
    (fun r ↦ (((hasDerivAt_id' r).const_mul b).exp.mul (hI_deriv r)).congr_deriv
      (by rw [hD_eq r]; dsimp [I]; ring) |>.deriv)
  intro t ht
  have hIt : I t = 0 := (mul_eq_zero.mp ((hG_const t 0).trans (by simp [I]))).resolve_left
    (Real.exp_pos _).ne'
  have hDt : D t = 0 := by rw [hD_eq t]; dsimp [I] at hIt; rw [hIt, mul_zero]
  simp only [D, ht, ↓reduceIte] at hDt
  exact sub_eq_zero.mp hDt

/-- Markovian skeleton decomposition of `ouIntegralProcess`: for `0 ≤ s ≤ t`,
`ouIntegralProcess b L t ω = exp(-b * (t - s)) * ouIntegralProcess b L s ω + ouIncrement b L s t ω`.
-/
theorem ouIntegralProcess_add (b : ℝ) {L : ℝ → Ω → ℝ} {ω : Ω}
    (hf : IsCadlag (fun u : ℝ≥0 ↦ L (u : ℝ) ω)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ouIntegralProcess b L t ω =
      Real.exp (-b * (t - s)) * ouIntegralProcess b L s ω + ouIncrement b L s t ω := by
  have hint_0s := intervalIntegrable_exp_mul_of_le b hf t le_rfl hs
  have hint_st := intervalIntegrable_exp_mul_of_le b hf t hs hst
  have hint_const : IntervalIntegrable (fun r : ℝ ↦ Real.exp (-b * (t - r)) * L s ω) volume s t :=
    (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-b * (t - r)) * L s ω).intervalIntegrable s t
  have hfirst : (∫ r in (0 : ℝ)..s, Real.exp (-b * (t - r)) * L r ω) =
      Real.exp (-b * (t - s)) * ∫ r in (0 : ℝ)..s, Real.exp (-b * (s - r)) * L r ω := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ ↦ by
      rw [show Real.exp (-b * (t - r)) = Real.exp (-b * (t - s)) * Real.exp (-b * (s - r)) by
        rw [← Real.exp_add]; congr 1; ring, mul_assoc]
  have hsecond : (∫ r in s..t, Real.exp (-b * (t - r)) * L r ω) =
      (∫ r in s..t, Real.exp (-b * (t - r)) * (L r ω - L s ω)) +
        ∫ r in s..t, Real.exp (-b * (t - r)) * L s ω := by
    rw [intervalIntegral.integral_congr (f := fun r ↦ Real.exp (-b * (t - r)) * L r ω)
        (g := fun r ↦ (Real.exp (-b * (t - r)) * L r ω - Real.exp (-b * (t - r)) * L s ω) +
          Real.exp (-b * (t - r)) * L s ω) (fun r _ ↦ by ring),
      intervalIntegral.integral_add (hint_st.sub hint_const) hint_const,
      intervalIntegral.integral_congr (fun r _ ↦ (mul_sub _ _ _).symm)]
  have hthird : b * (∫ r in s..t, Real.exp (-b * (t - r)) * L s ω) =
      (1 - Real.exp (-b * (t - s))) * L s ω := by
    rw [intervalIntegral.integral_mul_const, ← mul_assoc, ← intervalIntegral.integral_const_mul,
      integral_mul_exp_neg_mul_sub b s t]
  rw [ouIntegralProcess_def, ouIntegralProcess_def, ouIncrement_def,
    ← intervalIntegral.integral_add_adjacent_intervals hint_0s hint_st, hfirst, hsecond]
  linear_combination -hthird

/-- Exact Markov transition identity for `ouProcess`: for `0 ≤ s ≤ t`,
`ouProcess b X₀ L t ω = exp(-b * (t - s)) * ouProcess b X₀ L s ω + ouIncrement b L s t ω`. -/
theorem ouProcess_eq_exp_mul_add_ouIncrement (b : ℝ) (X₀ : Ω → ℝ) {L : ℝ → Ω → ℝ} {ω : Ω}
    (hf : IsCadlag (fun u : ℝ≥0 ↦ L (u : ℝ) ω)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ouProcess b X₀ L t ω =
      Real.exp (-b * (t - s)) * ouProcess b X₀ L s ω + ouIncrement b L s t ω := by
  rw [ouProcess_def, ouProcess_def, ouIntegralProcess_add b hf hs hst,
    show Real.exp (-b * t) = Real.exp (-b * (t - s)) * Real.exp (-b * s) by
      rw [← Real.exp_add]; congr 1; ring]
  ring

/-- Telescoping sum of increments along a grid `g` up to index `k`. -/
lemma sum_filter_le_sub (g : ℕ → ℝ≥0) (L : ℝ → Ω → ℝ) (ω : Ω) (n : ℕ) (k : Fin (n + 1)) :
    (∑ j ∈ Finset.univ.filter (· ≤ k), (L (g ((j : ℕ) + 1) : ℝ) ω - L (g (j : ℕ) : ℝ) ω)) =
      L (g ((k : ℕ) + 1) : ℝ) ω - L (g 0 : ℝ) ω := by
  have hsum : (∑ j ∈ Finset.univ.filter (· ≤ k),
      (L (g ((j : ℕ) + 1) : ℝ) ω - L (g (j : ℕ) : ℝ) ω)) =
      ∑ m ∈ Finset.Ico 0 ((k : ℕ) + 1), (L (g (m + 1) : ℝ) ω - L (g m : ℝ) ω) := by
    refine Finset.sum_bij (fun j _ ↦ (j : ℕ))
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨Nat.zero_le _, Nat.lt_succ_of_le
        (Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp hj).2)⟩)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
    have hm' := Finset.mem_Ico.mp hm
    exact ⟨⟨m, hm'.2.trans_le (Nat.succ_le_of_lt k.2)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.le_iff_val_le_val.mp (Nat.lt_succ_iff.mp hm'.2)⟩, rfl⟩
  rw [hsum, Nat.Ico_zero_eq_range, Finset.sum_range_sub (fun m ↦ L (g m : ℝ) ω)]

/-- Right-endpoint Riemann approximation of the Ornstein–Uhlenbeck convolution functional. -/
noncomputable def ouRightApprox (b T : ℝ) (n : ℕ) (y : Fin (n + 1) → ℝ) : ℝ :=
  y (Fin.last n) - b * ∑ k : Fin (n + 1),
    (T / ((n : ℝ) + 1)) * Real.exp (-b * (T - ((k : ℝ) + 1) * T / ((n : ℝ) + 1))) * y k

/-- Definitional expansion of `Papers.arxiv_2105_03071.ouRightApprox`. -/
lemma ouRightApprox_def (b T : ℝ) (n : ℕ) (y : Fin (n + 1) → ℝ) :
    ouRightApprox b T n y = y (Fin.last n) - b * ∑ k : Fin (n + 1),
      (T / ((n : ℝ) + 1)) * Real.exp (-b * (T - ((k : ℝ) + 1) * T / ((n : ℝ) + 1))) * y k := rfl

/-- Measurability of `Papers.arxiv_2105_03071.ouRightApprox` in the sampled path values. -/
lemma measurable_ouRightApprox (b T : ℝ) (n : ℕ) : Measurable (ouRightApprox b T n) :=
  (measurable_pi_apply (Fin.last n)).sub (measurable_const.mul
    (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)))

/-- Uniform `n + 1`-step partition grid on `[s, s + T]` in `ℝ≥0`. -/
noncomputable def linGrid (s T : ℝ) (hs : 0 ≤ s) (hT : 0 ≤ T) (n k : ℕ) : ℝ≥0 :=
  ⟨s + (k : ℝ) * T / ((n : ℝ) + 1), by positivity⟩

/-- Real coercion of `Papers.arxiv_2105_03071.linGrid`. -/
lemma coe_linGrid (s T : ℝ) (hs : 0 ≤ s) (hT : 0 ≤ T) (n k : ℕ) :
    (linGrid s T hs hT n k : ℝ) = s + (k : ℝ) * T / ((n : ℝ) + 1) := rfl

/-- Monotonicity of `Papers.arxiv_2105_03071.linGrid` in the grid index `k`. -/
lemma monotone_linGrid (s T : ℝ) (hs : 0 ≤ s) (hT : 0 ≤ T) (n : ℕ) :
    Monotone (linGrid s T hs hT n) := fun _ _ hij ↦ by
  rw [← NNReal.coe_le_coe, coe_linGrid, coe_linGrid]; gcongr

/-- Membership of the ceiling-grid point for `u ∈ (0, T]` in `[0, 2 * T]`. -/
lemma floor_grid_mem_Icc {T u : ℝ} (hT : 0 < T) (hu : u ∈ Ioc 0 T) (n : ℕ) :
    ((Nat.floor (u * ((n : ℝ) + 1) / T) : ℕ) + 1 : ℝ) * T / ((n : ℝ) + 1) ∈ Icc 0 (2 * T) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨by positivity, (div_le_iff₀ hn1).mpr ?_⟩
  have hfl_le : (Nat.floor (u * ((n : ℝ) + 1) / T) : ℝ) ≤ (n : ℝ) + 1 :=
    (Nat.floor_le (div_nonneg (mul_nonneg hu.1.le hn1.le) hT.le)).trans
      ((div_le_iff₀ hT).mpr (by nlinarith [hu.2]))
  nlinarith

/-- Integral of a uniform step function on `Ioc 0 T` equals the Riemann sum over `Fin (n + 1)`. -/
lemma integral_Ioc_step_partition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 < T) (n : ℕ) (F : ℕ → E) :
    (∫ u in Ioc 0 T, F (Nat.floor (u * ((n : ℝ) + 1) / T))) =
      ∑ k : Fin (n + 1), (T / ((n : ℝ) + 1)) • F k := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let pt (k : ℕ) : ℝ := (k : ℝ) * T / ((n : ℝ) + 1)
  have hpt_mono : Monotone pt := fun _ _ hij ↦ by dsimp [pt]; gcongr
  have hcongr (k : ℕ) : EqOn (fun u : ℝ ↦ F (Nat.floor (u * ((n : ℝ) + 1) / T)))
      (fun _ ↦ F k) (Ioo (pt k) (pt (k + 1))) := fun u hu ↦ by
    dsimp only; congr 1
    have hu0 : 0 ≤ u := (div_nonneg (mul_nonneg (Nat.cast_nonneg k) hT.le) hn1.le).trans hu.1.le
    rw [Nat.floor_eq_iff (div_nonneg (mul_nonneg hu0 hn1.le) hT.le)]
    simp only [pt] at hu; push_cast at hu
    exact ⟨(le_div_iff₀ hT).mpr ((div_lt_iff₀ hn1).mp hu.1).le,
      (div_lt_iff₀ hT).mpr ((lt_div_iff₀ hn1).mp hu.2)⟩
  have hint_piece (k : ℕ) :
      IntervalIntegrable (fun u : ℝ ↦ F (Nat.floor (u * ((n : ℝ) + 1) / T))) volume
        (pt k) (pt (k + 1)) := by
    rw [intervalIntegrable_iff, uIoc_of_le (hpt_mono (Nat.le_succ k))]
    exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).congr_fun (hcongr k).symm
      measurableSet_Ioo |>.congr_set_ae Ioo_ae_eq_Ioc.symm
  have h0T : (∫ u in (0 : ℝ)..T, F (Nat.floor (u * ((n : ℝ) + 1) / T))) =
      ∫ u in pt 0..pt (n + 1), F (Nat.floor (u * ((n : ℝ) + 1) / T)) := by
    rw [show (0 : ℝ) = pt 0 by simp [pt], show T = pt (n + 1) by
      simp only [pt, Nat.cast_add, Nat.cast_one]; field_simp]
  rw [← intervalIntegral.integral_of_le hT.le, h0T,
    ← intervalIntegral.sum_integral_adjacent_intervals (fun k _ ↦ hint_piece k),
    Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  split_ifs
  · rw [intervalIntegral.integral_of_le (hpt_mono (Nat.le_succ k)),
      integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo (hcongr k),
      setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hpt_mono (Nat.le_succ k))),
      show pt (k + 1) - pt k = T / ((n : ℝ) + 1) by
        simp only [pt, Nat.cast_add, Nat.cast_one]; ring]
  · exact absurd (Finset.mem_range.mp hk) ‹_›

/-- Convergence of the right-endpoint grid approximation to `u ≥ 0`. -/
lemma tendsto_ceilGrid {T u : ℝ} (hT : 0 < T) (hu0 : 0 ≤ u) :
    Tendsto (fun n : ℕ ↦
      ((Nat.floor (u * ((n : ℝ) + 1) / T) : ℕ) + 1 : ℝ) * T / ((n : ℝ) + 1))
      atTop (𝓝 u) := by
  have hn1 (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlim_rhs : Tendsto (fun n : ℕ ↦ u + T * (1 / ((n : ℝ) + 1))) atTop (𝓝 u) := by
    simpa using (tendsto_const_nhds (x := u)).add
      ((tendsto_const_nhds (x := T)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
    (fun n ↦ (le_div_iff₀ (hn1 n)).mpr <| by
      have hlt := Nat.lt_floor_add_one (u * ((n : ℝ) + 1) / T)
      rw [div_lt_iff₀ hT] at hlt; linarith)
    (fun n ↦ (div_le_iff₀ (hn1 n)).mpr <| by
      have hle' : (Nat.floor (u * ((n : ℝ) + 1) / T) : ℝ) * T ≤ u * ((n : ℝ) + 1) :=
        (le_div_iff₀ hT).mp (Nat.floor_le (by positivity))
      have hmul : (u + T * (1 / ((n : ℝ) + 1))) * ((n : ℝ) + 1) = u * ((n : ℝ) + 1) + T := by
        field_simp [(hn1 n).ne']
      linarith)

private lemma tendsto_ouRightApprox_of_isCadlag (b : ℝ) {w : ℝ≥0 → ℝ} (hw : IsCadlag w)
    {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n : ℕ ↦ ouRightApprox b T n
        (fun k ↦ w ⟨((k : ℝ) + 1) * T / ((n : ℝ) + 1), by positivity⟩))
      atTop (𝓝 (w ⟨T, hT.le⟩ -
        b * ∫ u in (0 : ℝ)..T, Real.exp (-b * (T - u)) * w u.toNNReal)) := by
  have hlast (n : ℕ) : w ⟨((Fin.last n : ℝ) + 1) * T / ((n : ℝ) + 1), by positivity⟩ =
      w ⟨T, hT.le⟩ := by congr 1; ext; simp only [Fin.val_last]; field_simp
  let R : ℝ≥0 := ⟨2 * T, by positivity⟩
  obtain ⟨C, _, hC⟩ := exists_abs_le_on_Icc_of_isCadlag hw R
  let g (n : ℕ) (u : ℝ) : ℝ :=
    Real.exp (-b * (T - ((Nat.floor (u * ((n : ℝ) + 1) / T) : ℕ) + 1 : ℝ) * T / ((n : ℝ) + 1))) *
      w ⟨((Nat.floor (u * ((n : ℝ) + 1) / T) : ℕ) + 1 : ℝ) * T / ((n : ℝ) + 1), by positivity⟩
  have hsum_eq (n : ℕ) : (∑ k : Fin (n + 1),
      (T / ((n : ℝ) + 1)) * Real.exp (-b * (T - ((k : ℝ) + 1) * T / ((n : ℝ) + 1))) *
        w ⟨((k : ℝ) + 1) * T / ((n : ℝ) + 1), by positivity⟩) = ∫ u in Ioc 0 T, g n u := by
    rw [integral_Ioc_step_partition hT n
      (fun k ↦ Real.exp (-b * (T - ((k : ℝ) + 1) * T / ((n : ℝ) + 1))) *
        w ⟨((k : ℝ) + 1) * T / ((n : ℝ) + 1), by positivity⟩)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul]; ring
  have hg_meas (n : ℕ) : AEStronglyMeasurable (g n) (volume.restrict (Ioc 0 T)) :=
    ((measurable_of_countable (fun k : ℕ ↦
      Real.exp (-b * (T - ((k : ℝ) + 1) * T / ((n : ℝ) + 1))) *
        w ⟨((k : ℝ) + 1) * T / ((n : ℝ) + 1), by positivity⟩)).comp
      (Measurable.nat_floor (by fun_prop))).aestronglyMeasurable
  have hg_bound (n : ℕ) : ∀ᵐ u ∂(volume.restrict (Ioc 0 T)),
      ‖g n u‖ ≤ Real.exp (|b| * (2 * T)) * C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hpt := floor_grid_mem_Icc hT hu n
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (neg_mul_sub_le_abs_mul b T _ (2 * T)
      (abs_le.mpr ⟨by linarith [hpt.2, hT], by linarith [hpt.1, hT]⟩)))
      (hC _ ⟨bot_le, show (⟨_, _⟩ : ℝ≥0) ≤ R from hpt.2⟩) (abs_nonneg _) (Real.exp_nonneg _)
  have hg_lim : ∀ᵐ u ∂(volume.restrict (Ioc 0 T)),
      Tendsto (fun n ↦ g n u) atTop (𝓝 (Real.exp (-b * (T - u)) * w u.toNNReal)) := by
    rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
    refine measure_mono_null (fun u hu ↦ ?_) (measure_singleton T)
    rw [mem_singleton_iff]; by_contra hne
    exact hu fun ⟨hu0, _⟩ ↦ by
      let pt (n : ℕ) : ℝ≥0 :=
        ⟨((Nat.floor (u * ((n : ℝ) + 1) / T) : ℕ) + 1 : ℝ) * T / ((n : ℝ) + 1), by positivity⟩
      have hpt_lim : Tendsto pt atTop (𝓝[>] u.toNNReal) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n ↦ ?_⟩
        · rw [← NNReal.tendsto_coe, Real.coe_toNNReal u hu0.le]; exact tendsto_ceilGrid hT hu0.le
        · change u.toNNReal < pt n
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u hu0.le]
          exact (lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
            (by have hlt := Nat.lt_floor_add_one (u * ((n : ℝ) + 1) / T)
                rw [div_lt_iff₀ hT] at hlt; linarith)
      exact (Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_ceilGrid hT hu0.le)))).mul
        ((hw.isRightContinuous u.toNNReal).tendsto.comp hpt_lim)
  have hdct := tendsto_integral_of_dominated_convergence
    (fun _ ↦ Real.exp (|b| * (2 * T)) * C) hg_meas
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hg_bound hg_lim
  rw [← intervalIntegral.integral_of_le hT.le] at hdct
  simp_rw [ouRightApprox, hlast, hsum_eq]
  exact tendsto_const_nhds.sub (hdct.const_mul b)

/-- Convergence of `ouRightApprox` on `[s, t]` to `ouIncrement b L s t ω` for càdlàg `L`. -/
lemma tendsto_ouRightApprox_ouIncrement (b : ℝ) {L : ℝ → Ω → ℝ} {ω : Ω}
    (hf : IsCadlag (fun u : ℝ≥0 ↦ L (u : ℝ) ω)) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    Tendsto (fun n : ℕ ↦ ouRightApprox b (t - s) n
        (fun k ↦ L (s + ((k : ℝ) + 1) * (t - s) / ((n : ℝ) + 1)) ω - L s ω))
      atTop (𝓝 (ouIncrement b L s t ω)) := by
  let w : ℝ≥0 → ℝ := fun u ↦ L (s + (u : ℝ)) ω - L s ω
  have hw : IsCadlag w := by
    let f_add : ℝ≥0 → ℝ≥0 := fun u ↦ ⟨s, hs⟩ + u
    have hf_add : Continuous f_add := continuous_const.add continuous_id
    have hst_mono : StrictMono f_add := fun u v huv ↦ add_lt_add_right huv _
    exact (IsCadlag.mk (fun u ↦ (hf.isRightContinuous (f_add u)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hf_add.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun v hv ↦ mem_Ioi.mpr (hst_mono hv)⟩))
      (fun u ↦ let ⟨l, hl⟩ := hf.tendsto_nhdsLT (f_add u)
        ⟨l, hl.comp (tendsto_nhdsWithin_iff.mpr
          ⟨hf_add.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun v hv ↦ mem_Iio.mpr (hst_mono hv)⟩)⟩)).sub
      IsCadlag.const
  have heq : (w ⟨t - s, sub_nonneg.mpr hst.le⟩ -
      b * ∫ u in (0 : ℝ)..(t - s), Real.exp (-b * ((t - s) - u)) * w u.toNNReal) =
      ouIncrement b L s t ω := by
    rw [ouIncrement_def]; dsimp only [w]
    change L (s + (t - s)) ω - L s ω - _ = _
    rw [add_sub_cancel]; congr 2
    have h1 : (∫ u in (0 : ℝ)..(t - s), Real.exp (-b * ((t - s) - u)) *
        (L (s + (u.toNNReal : ℝ)) ω - L s ω)) =
        ∫ u in (0 : ℝ)..(t - s), Real.exp (-b * (t - (u + s))) * (L (u + s) ω - L s ω) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le (sub_nonneg.mpr hst.le)] at hu
      rw [Real.coe_toNNReal u hu.1, show (t - s) - u = t - (u + s) by ring, add_comm s u]
    rw [h1, intervalIntegral.integral_comp_add_right
      (f := fun r ↦ Real.exp (-b * (t - r)) * (L r ω - L s ω)) s, zero_add, sub_add_cancel]
  exact heq ▸ tendsto_ouRightApprox_of_isCadlag b hw (sub_pos.mpr hst)

/-- Convergence of `ouRightApprox` on `[0, t]` to `ouIntegralProcess b L t ω` for càdlàg `L`. -/
lemma tendsto_ouRightApprox_ouIntegralProcess (b : ℝ) {L : ℝ → Ω → ℝ} {ω : Ω}
    (hf : IsCadlag (fun u : ℝ≥0 ↦ L (u : ℝ) ω)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ ouRightApprox b t n
        (fun k ↦ L (((k : ℝ) + 1) * t / ((n : ℝ) + 1)) ω))
      atTop (𝓝 (ouIntegralProcess b L t ω)) := by
  have heq : (L (⟨t, ht.le⟩ : ℝ≥0) ω -
      b * ∫ u in (0 : ℝ)..t, Real.exp (-b * (t - u)) * L (u.toNNReal : ℝ) ω) =
      ouIntegralProcess b L t ω := by
    rw [ouIntegralProcess_def]; congr 2
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le ht.le] at hu; rw [Real.coe_toNNReal u hu.1]
  exact heq ▸ tendsto_ouRightApprox_of_isCadlag b hf ht

end PathwiseOU

end Papers.arxiv_2105_03071
