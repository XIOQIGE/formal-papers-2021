module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Miȩkisz, Marek Bodnar, "Evolution of
   populations with strategy-dependent time delays", arXiv:2102.03823 (v1),
   https://arxiv.org/abs/2102.03823, DOI: https://doi.org/10.1103/PhysRevE.103.012414. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03823.NonDelayed
public import Papers.arxiv_2102_03823.SnowdriftSmallTauC

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Snowdrift Example 1 with Strategy-Dependent Time Delays

Formalization of Section III.B, Example 1 ("Snowdrift-type games", lines 363–408, Figure 2) of
Jacek Miȩkisz and Marek Bodnar, *"Evolution of populations with strategy-dependent time delays"*
(`arXiv:2102.03823v1`), covering the classical Snowdrift matrix
$U_2 = \begin{pmatrix} 4 & 3 \\ 5 & 0 \end{pmatrix}$ (`snowdriftMatrix1`).

## Main contents

* **Panel C ($\tau_C = 2\tau, \tau_D = \tau$)**: `snowdrift1AsympFreq ∈ (0.366, 0.367)`
  (`snowdrift1AsympFreq_mem_Ioo_tight`, `abs_snowdrift1AsympFreq_sub_lt`), unique root in
  `(snowdrift1AsympFreq, 3 / 4)`, strict decrease in $\tau$, and $\tau \to \infty$ limit
  `tendsto_root_stationaryFun_snowdriftMatrix1_two_mul_self`.
* **Panel A ($\tau_C = \tau, \tau_D = 2\tau$)**:
  `snowdrift1TwoMulRightCritTau := (5 / 11) * Real.log (5 / 4)`, iff uniqueness
  (`existsUnique_root_stationaryFun_snowdriftMatrix1_self_two_mul_iff`), strict increase in $\tau$,
  and limits as $\tau \to 0^+$ ($3 / 4$) and $\tau \to (\tau^*)^-$ ($1$).
* **Panel B ($\tau_D = 2$), $\tau_D = 0$, and general $(\tau_C, \tau_D)$**:
  `snowdrift1CritTauCAtTwo ∈ (8/5, 7/4)`, general `snowdrift1CritTauC τD` above
  `snowdrift1CritTauD0 = (1/3) * log (5/4)` solving Eq. (A.5), exact existence-and-uniqueness
  classifications (`existsUnique_interior_root_stationaryFun_snowdriftMatrix1_of_lt_iff`,
  `existsUnique_root_stationaryFun_snowdriftMatrix1_of_gt`), global strict decrease in $\tau_C$
  (`interiorStationary_snowdriftMatrix1_strictAnti_in_tauC`) and global strict increase in
  $\tau_D$ (`interiorStationary_snowdriftMatrix1_strictMono_in_tauD`), $\tau_C \to +\infty$ limit
  $1 / 5$, and $\tau_D = 0$ limits.
* **Erratum disproof and non-vacuity**: `snowdriftMatrix1_mixedNashFreq_stable_erratum` linking
  `NonDelayed` and `witness_snowdriftExample1_nonvacuous`.

## Formalization Notes

* Line 386 and Fig. 2A caption (line 404) call $x^* = 0.75$ an "unstable interior stationary
  state", whereas `strategyProfile (3 / 4)` is the unique ESS, globally asymptotically stable on
  $(0, 1)$, and Lyapunov stable while $0, 1$ are unstable
  (`snowdriftMatrix1_mixedNashFreq_stable_erratum`).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2102_03823

private lemma continuousOn_snowdrift1 (τC τD : ℝ) :
    ContinuousOn (stationaryFun snowdriftMatrix1 τC τD) (Ioi 0) :=
  continuousOn_stationaryFun_of_pos
    (fun _ hx ↦ by rw [payoffC_snowdriftMatrix1]; linarith [mem_Ioi.mp hx])
    (fun _ hx ↦ by rw [payoffD_snowdriftMatrix1]; linarith [mem_Ioi.mp hx])

private lemma continuousOn_snowdrift1_one_tauC {τD a b : ℝ} (hb : b < τD) :
    ContinuousOn (fun τC ↦ stationaryFun snowdriftMatrix1 τC τD 1) (Icc a b) := by
  have hsub : ContinuousOn (fun τC : ℝ ↦ τC - τD) (Icc a b) :=
    (continuous_id.sub continuous_const).continuousOn
  have hne : ∀ τC ∈ Icc a b, τC - τD ≠ 0 := fun _ h ↦ by linarith [h.2]
  have hcont' : ContinuousOn (fun τC : ℝ ↦ (1 / (τC - τD)) * Real.log (4 / 5) + 1 -
      (5 : ℝ) ^ (τC / (τC - τD)) / (4 : ℝ) ^ (τD / (τC - τD))) (Icc a b) :=
    (((continuousOn_const.div hsub hne).mul continuousOn_const).add continuousOn_const).sub
      ((continuousOn_const.rpow (continuousOn_id.div hsub hne)
        (fun _ _ ↦ Or.inl (by norm_num))).div
        (continuousOn_const.rpow (continuousOn_const.div hsub hne)
          (fun _ _ ↦ Or.inl (by norm_num)))
        (fun _ _ ↦ (Real.rpow_pos_of_pos (by norm_num) _).ne'))
  refine hcont'.congr fun τC _ ↦ ?_
  rw [stationaryFun_def, payoffC_snowdriftMatrix1, payoffD_snowdriftMatrix1]; norm_num

private lemma stationaryFun_self_two_mul_of_pos {U : Matrix (Fin 2) (Fin 2) ℝ} {τ x : ℝ}
    (hτ : τ ≠ 0) (hC : 0 < payoffC U x) (hD : 0 < payoffD U x) :
    stationaryFun U τ (2 * τ) x =
      (1 / τ) * Real.log (payoffD U x / payoffC U x) + 1 - (payoffC U x) ^ 2 / payoffD U x := by
  have hlog : Real.log (payoffC U x / payoffD U x) = -Real.log (payoffD U x / payoffC U x) := by
    rw [← Real.log_inv, inv_div]
  have hΔ : τ - 2 * τ = -τ := by ring
  rw [stationaryFun_def, hlog, show τ / (τ - 2 * τ) = -1 by rw [hΔ, div_neg, div_self hτ],
    show 2 * τ / (τ - 2 * τ) = -2 by rw [hΔ, div_neg, mul_div_cancel_right₀ 2 hτ],
    hΔ, Real.rpow_neg_one, Real.rpow_neg hC.le, Real.rpow_two, div_inv_eq_mul, one_div]
  field_simp [hτ, hD.ne']

private lemma sqrt_bounds {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ^ 2 < c)
    (h2 : c < b ^ 2) : a < Real.sqrt c ∧ Real.sqrt c < b :=
  ⟨by rw [← Real.sqrt_sq ha]; exact Real.sqrt_lt_sqrt (sq_nonneg a) h1,
   by rw [← Real.sqrt_sq hb]; exact Real.sqrt_lt_sqrt ((sq_nonneg a).trans h1.le) h2⟩

private lemma pos_quad_eq_zero_iff {A B C x : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C)
    (hx : 0 < x) :
    A * x ^ 2 - B * x - C = 0 ↔ x = (B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A) := by
  set r := B ^ 2 + 4 * A * C; have hr : 0 < r := by positivity
  constructor
  · intro h
    have hsq : (2 * A * x - B) ^ 2 = Real.sqrt r ^ 2 := by
      rw [Real.sq_sqrt hr.le]
      calc (2 * A * x - B) ^ 2 = 4 * A * (A * x ^ 2 - B * x - C) + r := by simp only [r]; ring
        _ = r := by rw [h]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
    · exact (eq_div_iff (by positivity)).mpr (by linarith)
    · have hlt : B < Real.sqrt r := by
        rw [← Real.sqrt_sq hB]; exact Real.sqrt_lt_sqrt (sq_nonneg B) (by simp only [r]; nlinarith)
      nlinarith
  · intro h; rw [h]
    calc A * ((B + Real.sqrt r) / (2 * A)) ^ 2 - B * ((B + Real.sqrt r) / (2 * A)) - C
        = (Real.sqrt r ^ 2 - r) / (4 * A) := by simp only [r]; field_simp [hA.ne']; ring
      _ = 0 := by rw [Real.sq_sqrt hr.le, sub_self, zero_div]

private lemma existsUnique_root_anti {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hcont : ContinuousOn f (Ioi 0)) (hanti : StrictAntiOn f (Ioi 0))
    (hfa : 0 < f a) (hfb : f b < 0) :
    ∃! x : ℝ, x ∈ Ioi 0 ∧ f x = 0 ∧ x ∈ Ioo a b := by
  obtain ⟨x, hxIoo, hfx⟩ := intermediate_value_Ioo' hab.le
    (hcont.mono (fun _ (hx : _ ∈ Icc a b) ↦ ha.trans_le hx.1)) ⟨hfb, hfa⟩
  have hx0 : 0 < x := ha.trans hxIoo.1
  exact ⟨x, ⟨hx0, hfx, hxIoo⟩, fun y ⟨hy0, hfy, _⟩ ↦ hanti.injOn hy0 hx0 (hfy.trans hfx.symm)⟩

private lemma tendsto_root_of_strictAnti {F : Filter ℝ} {f : ℝ → ℝ → ℝ} {x : ℝ → ℝ} {L U : ℝ}
    (hLU : L < U) (hL0 : 0 ≤ L) (hanti : ∀ᶠ t in F, StrictAntiOn (f t) (Ioi 0))
    (hroot : ∀ᶠ t in F, 0 < x t ∧ f t (x t) = 0 ∧ L < x t)
    (hneg : ∀ y ∈ Ioo L U, ∀ᶠ t in F, f t y < 0) : Tendsto x F (𝓝 L) := by
  refine tendsto_order.2 ⟨fun a ha ↦ hroot.mono fun _ ht ↦ ha.trans ht.2.2, fun b hb ↦ ?_⟩
  set y : ℝ := min ((L + U) / 2) ((L + b) / 2)
  have hy : y ∈ Ioo L U :=
    ⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  filter_upwards [hanti, hroot, hneg y hy] with t ha ⟨hx0, _, _⟩ hfy
  have hx_lt_y : x t < y := by
    by_contra hle; push Not at hle
    linarith [ha.antitoneOn (lt_of_le_of_lt hL0 hy.1) hx0 hle]
  exact hx_lt_y.trans (lt_of_le_of_lt (min_le_right _ _) (by linarith))

private lemma tendsto_root_two_mul_self_log {f : ℝ → ℝ → ℝ} {x : ℝ → ℝ} {L U : ℝ}
    {Llog R : ℝ → ℝ} (hLU : L < U) (hL0 : 0 ≤ L)
    (hf : ∀ τ ≠ 0, ∀ y, f τ y = (1 / τ) * Llog y + 1 - R y)
    (hanti : ∀ τ > 0, StrictAntiOn (f τ) (Ioi 0))
    (hroot : ∀ᶠ τ in atTop, 0 < x τ ∧ f τ (x τ) = 0 ∧ L < x τ)
    (hR : ∀ y ∈ Ioo L U, 1 < R y) : Tendsto x atTop (𝓝 L) := by
  refine tendsto_root_of_strictAnti hLU hL0 ((eventually_gt_atTop 0).mono fun _ ↦ hanti _)
    hroot fun y hy ↦ ?_
  have hd : 0 < R y - 1 := sub_pos.mpr (hR y hy)
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (Llog y / (R y - 1))] with τ hτ0 hτC
  rw [hf τ hτ0.ne' y, one_div]
  have h1 : τ⁻¹ * Llog y < R y - 1 := by
    rw [inv_mul_lt_iff₀ hτ0]; linarith [(div_lt_iff₀ hd).mp hτC]
  linarith

private lemma div_log_add_neg_of_lt {τ₁ τ₂ L R : ℝ} (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ < τ₂)
    (hL : 0 < L) (h0 : (1 / τ₁) * L + 1 - R = 0) : (1 / τ₂) * L + 1 - R < 0 := by
  linarith [mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt hτ₁ hτ₁₂) hL]

private lemma snowdrift1_strictAnti_of_gt {τC τD : ℝ} (hτD : 0 ≤ τD) (hτ : τD < τC) :
    StrictAntiOn (stationaryFun snowdriftMatrix1 τC τD) (Ioi 0) := by
  have hΔ : 0 < τC - τD := sub_pos.mpr hτ
  have hexp : τC / (τC - τD) = 1 + τD / (τC - τD) := by field_simp [hΔ.ne']; ring
  intro x hx y hy hxy; rw [mem_Ioi] at hx hy
  have hCx : 0 < x + 3 := by linarith
  have hCy : 0 < y + 3 := by linarith
  have hDx : 0 < 5 * x := by positivity
  have hDy : 0 < 5 * y := by positivity
  have hfrac : (y + 3) / (5 * y) < (x + 3) / (5 * x) := by rw [div_lt_div_iff₀ hDy hDx]; nlinarith
  have ht1 := mul_lt_mul_of_pos_left
    (Real.log_lt_log (div_pos hCy hDy) hfrac) (one_div_pos.mpr hΔ)
  have hpow_eq : ∀ z : ℝ, 0 < z → (5 * z) ^ (τC / (τC - τD)) / (z + 3) ^ (τD / (τC - τD)) =
      (5 * z) * ((5 * z) / (z + 3)) ^ (τD / (τC - τD)) := fun z hz ↦ by
    have hz5 : 0 < 5 * z := by positivity
    rw [hexp, Real.rpow_add hz5, Real.rpow_one, Real.div_rpow hz5.le (by linarith)]; ring
  have hpow_le := Real.rpow_le_rpow (div_pos hDx hCx).le
    (by rw [div_lt_div_iff₀ hCx hCy]; nlinarith : (5 * x) / (x + 3) < (5 * y) / (y + 3)).le
    (div_nonneg hτD hΔ.le)
  have ht2 : (5 * x) * ((5 * x) / (x + 3)) ^ (τD / (τC - τD)) <
      (5 * y) * ((5 * y) / (y + 3)) ^ (τD / (τC - τD)) :=
    (mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos (div_pos hDx hCx) _)).trans_le
      (mul_le_mul_of_nonneg_left hpow_le hDy.le)
  simp only [stationaryFun_def, payoffC_snowdriftMatrix1, payoffD_snowdriftMatrix1]
  rw [hpow_eq x hx, hpow_eq y hy]; linarith

private lemma snowdrift1_three_quarters {τC τD : ℝ} (hτ : τC ≠ τD) :
    stationaryFun snowdriftMatrix1 τC τD (3 / 4) = -11 / 4 := by
  have hΔ : τC - τD ≠ 0 := sub_ne_zero.mpr hτ
  rw [stationaryFun_def, payoffC_snowdriftMatrix1, payoffD_snowdriftMatrix1,
    show ((3 / 4 : ℝ) + 3) / (5 * (3 / 4)) = 1 by norm_num, Real.log_one, mul_zero, zero_add,
    show (5 * (3 / 4 : ℝ)) = 15 / 4 by norm_num, show ((3 / 4 : ℝ) + 3) = 15 / 4 by norm_num,
    ← Real.rpow_sub (by norm_num : (0 : ℝ) < 15 / 4),
    show τC / (τC - τD) - τD / (τC - τD) = 1 by field_simp [hΔ], Real.rpow_one]
  norm_num

/-! ### 1. Panel C ($\tau_C = 2\tau, \tau_D = \tau$) -/

/-- Closed-form `stationaryFun snowdriftMatrix1 (2 * τ) τ x` for $\tau \neq 0$. -/
theorem stationaryFun_snowdriftMatrix1_two_mul_self {τ x : ℝ} (hτ : τ ≠ 0) :
    stationaryFun snowdriftMatrix1 (2 * τ) τ x =
      (1 / τ) * Real.log ((x + 3) / (5 * x)) + 1 - 25 * x ^ 2 / (x + 3) := by
  rw [stationaryFun_def, payoffC_snowdriftMatrix1, payoffD_snowdriftMatrix1,
    show 2 * τ - τ = τ by ring, mul_div_cancel_right₀ 2 hτ, div_self hτ,
    Real.rpow_two, Real.rpow_one]
  ring

/-- `stationaryFun snowdriftMatrix1 (2 * τ) τ` is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_stationaryFun_snowdriftMatrix1_two_mul_self {τ : ℝ} (hτ : 0 < τ) :
    StrictAntiOn (stationaryFun snowdriftMatrix1 (2 * τ) τ) (Ioi 0) :=
  snowdrift1_strictAnti_of_gt hτ.le (by linarith)

/-- Asymptotic interior frequency $(1 + \sqrt{301}) / 50$ for $\tau_C = 2\tau, \tau_D = \tau$. -/
def snowdrift1AsympFreq : ℝ := (1 + Real.sqrt 301) / 50

/-- Definitional unfolding of `snowdrift1AsympFreq`. -/
theorem snowdrift1AsympFreq_def : snowdrift1AsympFreq = (1 + Real.sqrt 301) / 50 := by rfl

/-- Tight rational enclosure `snowdrift1AsympFreq ∈ (0.366, 0.367)`. -/
theorem snowdrift1AsympFreq_mem_Ioo_tight :
    snowdrift1AsympFreq ∈ Ioo (366 / 1000) (367 / 1000) := by
  obtain ⟨h1, h2⟩ := sqrt_bounds (a := 173 / 10) (b := 347 / 20) (c := 301)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [snowdrift1AsympFreq_def, mem_Ioo]; constructor <;> linarith

/-- Rational enclosure `snowdrift1AsympFreq ∈ (0.36, 0.37)`. -/
theorem snowdrift1AsympFreq_mem_Ioo : snowdrift1AsympFreq ∈ Ioo (36 / 100) (37 / 100) :=
  ⟨by linarith [snowdrift1AsympFreq_mem_Ioo_tight.1],
    by linarith [snowdrift1AsympFreq_mem_Ioo_tight.2]⟩

/-- Two-decimal rounding accuracy `|snowdrift1AsympFreq - 0.37| < 0.005`. -/
theorem abs_snowdrift1AsympFreq_sub_lt : |snowdrift1AsympFreq - 37 / 100| < 1 / 200 :=
  abs_lt.mpr ⟨by linarith [snowdrift1AsympFreq_mem_Ioo_tight.1],
    by linarith [snowdrift1AsympFreq_mem_Ioo_tight.2]⟩

/-- Positivity of `snowdrift1AsympFreq`. -/
theorem snowdrift1AsympFreq_pos : 0 < snowdrift1AsympFreq := by
  linarith [snowdrift1AsympFreq_mem_Ioo.1]

/-- For $x > 0$, $25 x^2 - x - 3 = 0$ iff $x = \mathrm{snowdrift1AsympFreq}$. -/
theorem snowdrift1_asymp_quad_eq_zero_iff {x : ℝ} (hx : 0 < x) :
    25 * x ^ 2 - x - 3 = 0 ↔ x = snowdrift1AsympFreq := by
  have h := pos_quad_eq_zero_iff (A := 25) (B := 1) (C := 3)
    (by norm_num) (by norm_num) (by norm_num) hx
  rw [one_mul] at h; rw [h, snowdrift1AsympFreq_def]; norm_num

/-- Quadratic equation $25 \cdot \mathrm{snowdrift1AsympFreq}^2 - \mathrm{snowdrift1AsympFreq} -
3 = 0$. -/
theorem snowdrift1AsympFreq_quad_eq_zero :
    25 * snowdrift1AsympFreq ^ 2 - snowdrift1AsympFreq - 3 = 0 :=
  (snowdrift1_asymp_quad_eq_zero_iff snowdrift1AsympFreq_pos).mpr rfl

/-- For $x > 0$, $1 - \frac{25 x^2}{x + 3} = 0$ iff $x = \mathrm{snowdrift1AsympFreq}$. -/
theorem snowdrift1_one_sub_div_eq_zero_iff_eq_snowdrift1AsympFreq {x : ℝ} (hx : 0 < x) :
    1 - 25 * x ^ 2 / (x + 3) = 0 ↔ x = snowdrift1AsympFreq := by
  rw [sub_eq_zero, eq_div_iff (show x + 3 ≠ 0 by linarith),
    ← snowdrift1_asymp_quad_eq_zero_iff hx]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For every $\tau > 0$, `0 < stationaryFun snowdriftMatrix1 (2 * τ) τ snowdrift1AsympFreq`. -/
theorem stationaryFun_snowdriftMatrix1_two_mul_self_snowdrift1AsympFreq_pos {τ : ℝ} (hτ : 0 < τ) :
    0 < stationaryFun snowdriftMatrix1 (2 * τ) τ snowdrift1AsympFreq := by
  rw [stationaryFun_snowdriftMatrix1_two_mul_self hτ.ne']
  have hq := (snowdrift1_one_sub_div_eq_zero_iff_eq_snowdrift1AsympFreq
    snowdrift1AsympFreq_pos).mpr rfl
  have hr : 1 < (snowdrift1AsympFreq + 3) / (5 * snowdrift1AsympFreq) :=
    (one_lt_div (by linarith [snowdrift1AsympFreq_pos])).mpr
      (by linarith [snowdrift1AsympFreq_mem_Ioo.2])
  linarith [mul_pos (one_div_pos.mpr hτ) (Real.log_pos hr)]

/-- For every $\tau \neq 0$, `stationaryFun snowdriftMatrix1 (2 * τ) τ (3 / 4) = -11 / 4`. -/
theorem stationaryFun_snowdriftMatrix1_two_mul_self_three_quarters {τ : ℝ} (hτ : τ ≠ 0) :
    stationaryFun snowdriftMatrix1 (2 * τ) τ (3 / 4) = -11 / 4 :=
  snowdrift1_three_quarters (fun h ↦ hτ (by linarith))

/-- Continuity of `stationaryFun snowdriftMatrix1 (2 * τ) τ` on $(0, \infty)$. -/
theorem continuousOn_stationaryFun_snowdriftMatrix1_two_mul_self {τ : ℝ} (_hτ : τ ≠ 0) :
    ContinuousOn (stationaryFun snowdriftMatrix1 (2 * τ) τ) (Ioi 0) :=
  continuousOn_snowdrift1 (2 * τ) τ

/-- Unique positive root of `stationaryFun snowdriftMatrix1 (2 * τ) τ`, in
$(\mathrm{snowdrift1AsympFreq}, 3 / 4)$. -/
theorem existsUnique_root_stationaryFun_snowdriftMatrix1_two_mul_self {τ : ℝ} (hτ : 0 < τ) :
    ∃! x : ℝ, x ∈ Ioi 0 ∧ stationaryFun snowdriftMatrix1 (2 * τ) τ x = 0 ∧
      x ∈ Ioo snowdrift1AsympFreq (3 / 4) :=
  existsUnique_root_anti snowdrift1AsympFreq_pos (by linarith [snowdrift1AsympFreq_mem_Ioo.2])
    (continuousOn_snowdrift1 (2 * τ) τ)
    (strictAntiOn_stationaryFun_snowdriftMatrix1_two_mul_self hτ)
    (stationaryFun_snowdriftMatrix1_two_mul_self_snowdrift1AsympFreq_pos hτ)
    (by rw [stationaryFun_snowdriftMatrix1_two_mul_self_three_quarters hτ.ne']; norm_num)

/-- Any positive root of `stationaryFun snowdriftMatrix1 (2 * τ) τ` lies in
$(\mathrm{snowdrift1AsympFreq}, 3 / 4)$. -/
theorem root_stationaryFun_snowdriftMatrix1_two_mul_self_mem_Ioo {τ x : ℝ} (hτ : 0 < τ)
    (hx : 0 < x) (hfx : stationaryFun snowdriftMatrix1 (2 * τ) τ x = 0) :
    x ∈ Ioo snowdrift1AsympFreq (3 / 4) := by
  obtain ⟨x₀, ⟨hx₀, hfx₀, _⟩, _⟩ :=
    existsUnique_root_stationaryFun_snowdriftMatrix1_two_mul_self hτ
  rwa [(strictAntiOn_stationaryFun_snowdriftMatrix1_two_mul_self hτ).injOn hx hx₀
    (hfx.trans hfx₀.symm)]

/-- Positive roots of `stationaryFun snowdriftMatrix1 (2 * τ) τ` decrease strictly in $\tau > 0$. -/
theorem root_stationaryFun_snowdriftMatrix1_two_mul_self_strictAnti
    {τ₁ τ₂ x₁ x₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ < τ₂) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hfx₁ : stationaryFun snowdriftMatrix1 (2 * τ₁) τ₁ x₁ = 0)
    (hfx₂ : stationaryFun snowdriftMatrix1 (2 * τ₂) τ₂ x₂ = 0) : x₂ < x₁ := by
  have hτ₂ := hτ₁.trans hτ₁₂
  have hr : 1 < (x₁ + 3) / (5 * x₁) := (one_lt_div (by positivity)).mpr
    (by linarith [(root_stationaryFun_snowdriftMatrix1_two_mul_self_mem_Ioo hτ₁ hx₁ hfx₁).2])
  rw [stationaryFun_snowdriftMatrix1_two_mul_self hτ₁.ne'] at hfx₁
  have hneg : stationaryFun snowdriftMatrix1 (2 * τ₂) τ₂ x₁ < 0 := by
    rw [stationaryFun_snowdriftMatrix1_two_mul_self hτ₂.ne']
    exact div_log_add_neg_of_lt hτ₁ hτ₁₂ (Real.log_pos hr) hfx₁
  by_contra hle; push Not at hle
  linarith [(strictAntiOn_stationaryFun_snowdriftMatrix1_two_mul_self hτ₂).antitoneOn hx₁ hx₂ hle]

/-- As $\tau \to +\infty$, positive root selections along $\tau_C = 2\tau, \tau_D = \tau$
converge to `snowdrift1AsympFreq`. -/
theorem tendsto_root_stationaryFun_snowdriftMatrix1_two_mul_self {x : ℝ → ℝ}
    (hx : ∀ᶠ τ in atTop, 0 < x τ ∧ stationaryFun snowdriftMatrix1 (2 * τ) τ (x τ) = 0) :
    Tendsto x atTop (𝓝 snowdrift1AsympFreq) := by
  refine tendsto_root_two_mul_self_log
    (f := fun τ y ↦ stationaryFun snowdriftMatrix1 (2 * τ) τ y) (U := 3 / 4)
    (by linarith [snowdrift1AsympFreq_mem_Ioo.2]) snowdrift1AsympFreq_pos.le
    (fun _ hτ _ ↦ stationaryFun_snowdriftMatrix1_two_mul_self hτ)
    (fun _ h ↦ strictAntiOn_stationaryFun_snowdriftMatrix1_two_mul_self h) ?_ fun y hy ↦ ?_
  · filter_upwards [eventually_gt_atTop 0, hx] with τ hτ ⟨hx0, hfx⟩
    exact ⟨hx0, hfx, (root_stationaryFun_snowdriftMatrix1_two_mul_self_mem_Ioo hτ hx0 hfx).1⟩
  · have hprod : 0 < (y - snowdrift1AsympFreq) * (25 * (y + snowdrift1AsympFreq) - 1) :=
      mul_pos (sub_pos.mpr hy.1) (by linarith [hy.1, snowdrift1AsympFreq_mem_Ioo.1])
    rw [lt_div_iff₀ (by linarith [snowdrift1AsympFreq_pos.trans hy.1])]
    linarith [snowdrift1AsympFreq_quad_eq_zero]

/-! ### 2. Panel A ($\tau_C = \tau, \tau_D = 2\tau$) -/

/-- Closed-form `stationaryFun snowdriftMatrix1 τ (2 * τ) x` for $\tau \neq 0, x > 0$. -/
theorem stationaryFun_snowdriftMatrix1_self_two_mul {τ x : ℝ} (hτ : τ ≠ 0) (hx : 0 < x) :
    stationaryFun snowdriftMatrix1 τ (2 * τ) x =
      (1 / τ) * Real.log ((5 * x) / (x + 3)) + 1 - (x + 3) ^ 2 / (5 * x) := by
  have hC : 0 < payoffC snowdriftMatrix1 x := by rw [payoffC_snowdriftMatrix1]; linarith
  have hD : 0 < payoffD snowdriftMatrix1 x := by rw [payoffD_snowdriftMatrix1]; positivity
  simpa [payoffC_snowdriftMatrix1, payoffD_snowdriftMatrix1] using
    stationaryFun_self_two_mul_of_pos hτ hC hD

/-- Continuity of `stationaryFun snowdriftMatrix1 τ (2 * τ)` on $(0, \infty)$. -/
theorem continuousOn_stationaryFun_snowdriftMatrix1_self_two_mul (τ : ℝ) :
    ContinuousOn (stationaryFun snowdriftMatrix1 τ (2 * τ)) (Ioi 0) :=
  continuousOn_snowdrift1 τ (2 * τ)

/-- For $\tau > 0$, `stationaryFun snowdriftMatrix1 τ (2 * τ)` increases strictly on $(0, 1]$. -/
theorem strictMonoOn_stationaryFun_snowdriftMatrix1_self_two_mul {τ : ℝ} (hτ : 0 < τ) :
    StrictMonoOn (stationaryFun snowdriftMatrix1 τ (2 * τ)) (Ioc 0 1) := by
  intro x hx y hy hxy
  rw [stationaryFun_snowdriftMatrix1_self_two_mul hτ.ne' hx.1,
    stationaryFun_snowdriftMatrix1_self_two_mul hτ.ne' hy.1]
  have hfrac : (5 * x) / (x + 3) < (5 * y) / (y + 3) := by
    rw [div_lt_div_iff₀ (by linarith [hx.1]) (by linarith [hy.1])]; nlinarith
  have ht1 := mul_lt_mul_of_pos_left
    (Real.log_lt_log (div_pos (by linarith [hx.1]) (by linarith [hx.1])) hfrac)
    (one_div_pos.mpr hτ)
  have ht2 : (y + 3) ^ 2 / (5 * y) < (x + 3) ^ 2 / (5 * x) := by
    rw [div_lt_div_iff₀ (by linarith [hy.1]) (by linarith [hx.1])]
    nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 5) (sub_pos.mpr hxy))
      (by nlinarith [hx.1, hy.2] : 0 < 9 - x * y)]
  linarith

/-- For every $\tau \neq 0$, `stationaryFun snowdriftMatrix1 τ (2 * τ) (3 / 4) = -11 / 4`. -/
theorem stationaryFun_snowdriftMatrix1_self_two_mul_three_quarters {τ : ℝ} (hτ : τ ≠ 0) :
    stationaryFun snowdriftMatrix1 τ (2 * τ) (3 / 4) = -11 / 4 :=
  snowdrift1_three_quarters (fun h ↦ hτ (by linarith))

/-- Value `stationaryFun snowdriftMatrix1 τ (2 * τ) 1 = (1 / τ) * Real.log (5 / 4) - 11 / 5`. -/
theorem stationaryFun_snowdriftMatrix1_self_two_mul_one {τ : ℝ} (hτ : τ ≠ 0) :
    stationaryFun snowdriftMatrix1 τ (2 * τ) 1 = (1 / τ) * Real.log (5 / 4) - 11 / 5 := by
  rw [stationaryFun_snowdriftMatrix1_self_two_mul hτ one_pos]; norm_num; ring

/-- Critical delay threshold $\tau^* = \frac{5}{11}\ln\frac{5}{4}$ for
$\tau_C = \tau, \tau_D = 2\tau$. -/
def snowdrift1TwoMulRightCritTau : ℝ := (5 / 11) * Real.log (5 / 4)

/-- Definitional unfolding of `snowdrift1TwoMulRightCritTau`. -/
theorem snowdrift1TwoMulRightCritTau_def :
    snowdrift1TwoMulRightCritTau = (5 / 11) * Real.log (5 / 4) := by rfl

/-- Positivity of `snowdrift1TwoMulRightCritTau`. -/
theorem snowdrift1TwoMulRightCritTau_pos : 0 < snowdrift1TwoMulRightCritTau :=
  mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- Rational enclosure `snowdrift1TwoMulRightCritTau ∈ (0.10, 0.11)`. -/
theorem snowdrift1TwoMulRightCritTau_mem_Ioo :
    snowdrift1TwoMulRightCritTau ∈ Ioo (1 / 10) (11 / 100) := by
  have hlog : Real.log (5 / 4 : ℝ) = Real.log 5 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [snowdrift1TwoMulRightCritTau_def, mem_Ioo, hlog]
  constructor <;> linarith [Real.log_five_gt_d9, Real.log_five_lt_d9, Real.log_two_gt_d9,
    Real.log_two_lt_d9]

/-- For $\tau > 0$, `0 < stationaryFun snowdriftMatrix1 τ (2 * τ) 1` iff
$\tau < \mathrm{snowdrift1TwoMulRightCritTau}$. -/
theorem stationaryFun_snowdriftMatrix1_self_two_mul_one_pos_iff {τ : ℝ} (hτ : 0 < τ) :
    0 < stationaryFun snowdriftMatrix1 τ (2 * τ) 1 ↔ τ < snowdrift1TwoMulRightCritTau := by
  rw [stationaryFun_snowdriftMatrix1_self_two_mul_one hτ.ne', snowdrift1TwoMulRightCritTau_def,
    sub_pos, one_div, inv_mul_eq_div, lt_div_iff₀ hτ]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $\tau \ge \mathrm{snowdrift1TwoMulRightCritTau}$,
`stationaryFun snowdriftMatrix1 τ (2 * τ) x < 0` on $(0, 1)$. -/
theorem stationaryFun_snowdriftMatrix1_self_two_mul_neg_of_ge {τ x : ℝ}
    (hτ : snowdrift1TwoMulRightCritTau ≤ τ) (hx : x ∈ Ioo 0 1) :
    stationaryFun snowdriftMatrix1 τ (2 * τ) x < 0 := by
  have hτ_pos := snowdrift1TwoMulRightCritTau_pos.trans_le hτ
  have hF1 := not_lt.mp ((stationaryFun_snowdriftMatrix1_self_two_mul_one_pos_iff hτ_pos).not.mpr
    (not_lt.mpr hτ))
  exact ((strictMonoOn_stationaryFun_snowdriftMatrix1_self_two_mul hτ_pos)
    ⟨hx.1, hx.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hx.2).trans_le hF1

/-- For $\tau > \mathrm{snowdrift1TwoMulRightCritTau}$,
`stationaryFun snowdriftMatrix1 τ (2 * τ) x < 0` on $(0, 1]$. -/
theorem stationaryFun_snowdriftMatrix1_self_two_mul_neg_Ioc_of_gt {τ x : ℝ}
    (hτ : snowdrift1TwoMulRightCritTau < τ) (hx : x ∈ Ioc 0 1) :
    stationaryFun snowdriftMatrix1 τ (2 * τ) x < 0 := by
  have hτ_pos := snowdrift1TwoMulRightCritTau_pos.trans hτ
  rw [snowdrift1TwoMulRightCritTau_def] at hτ
  have hF1 : stationaryFun snowdriftMatrix1 τ (2 * τ) 1 < 0 := by
    rw [stationaryFun_snowdriftMatrix1_self_two_mul_one hτ_pos.ne', sub_lt_zero, one_div,
      inv_mul_lt_iff₀ hτ_pos]; linarith
  exact ((strictMonoOn_stationaryFun_snowdriftMatrix1_self_two_mul hτ_pos).monotoneOn
    hx ⟨zero_lt_one, le_rfl⟩ hx.2).trans_lt hF1

/-- Any interior root of `stationaryFun snowdriftMatrix1 τ (2 * τ)` lies in $(3 / 4, 1)$. -/
theorem root_stationaryFun_snowdriftMatrix1_self_two_mul_mem_Ioo {τ x : ℝ} (hτ : 0 < τ)
    (hx : x ∈ Ioo 0 1) (hfx : stationaryFun snowdriftMatrix1 τ (2 * τ) x = 0) :
    x ∈ Ioo (3 / 4) 1 := by
  refine ⟨?_, hx.2⟩
  by_contra hle; push Not at hle
  have h34 := stationaryFun_snowdriftMatrix1_self_two_mul_three_quarters hτ.ne'
  linarith [(strictMonoOn_stationaryFun_snowdriftMatrix1_self_two_mul hτ).monotoneOn
    ⟨hx.1, hx.2.le⟩ ⟨by norm_num, by norm_num⟩ hle]

/-- Exact threshold characterization along $\tau_C = \tau, \tau_D = 2\tau$ ($\tau > 0$): a unique
root in $(0, 1)$ exists iff $\tau < \mathrm{snowdrift1TwoMulRightCritTau}$. -/
theorem existsUnique_root_stationaryFun_snowdriftMatrix1_self_two_mul_iff {τ : ℝ} (hτ : 0 < τ) :
    (∃! x : ℝ, x ∈ Ioo 0 1 ∧ stationaryFun snowdriftMatrix1 τ (2 * τ) x = 0) ↔
      τ < snowdrift1TwoMulRightCritTau := by
  constructor
  · rintro ⟨x, ⟨hx, hfx⟩, _⟩; by_contra hge; push Not at hge
    exact (stationaryFun_snowdriftMatrix1_self_two_mul_neg_of_ge hge hx).ne hfx
  · intro hlt
    have hfa : stationaryFun snowdriftMatrix1 τ (2 * τ) (3 / 4) < 0 := by
      rw [stationaryFun_snowdriftMatrix1_self_two_mul_three_quarters hτ.ne']; norm_num
    obtain ⟨x, hxIoo, hfx⟩ := intermediate_value_Ioo (by norm_num : (3 / 4 : ℝ) ≤ 1)
      ((continuousOn_snowdrift1 τ (2 * τ)).mono
        (fun _ (hx : _ ∈ Icc (3 / 4 : ℝ) 1) ↦ lt_of_lt_of_le (by norm_num) hx.1))
      ⟨hfa, (stationaryFun_snowdriftMatrix1_self_two_mul_one_pos_iff hτ).mpr hlt⟩
    have hx_mem : x ∈ Ioo 0 1 := ⟨lt_trans (by norm_num) hxIoo.1, hxIoo.2⟩
    exact ⟨x, ⟨hx_mem, hfx⟩, fun y ⟨hy, hfy⟩ ↦
      (strictMonoOn_stationaryFun_snowdriftMatrix1_self_two_mul hτ).injOn
        ⟨hy.1, hy.2.le⟩ ⟨hx_mem.1, hx_mem.2.le⟩ (hfy.trans hfx.symm)⟩

/-- Along $\tau_C = \tau, \tau_D = 2\tau$, interior roots increase strictly in $\tau > 0$. -/
theorem root_stationaryFun_snowdriftMatrix1_self_two_mul_strictMono
    {τ₁ τ₂ x₁ x₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ < τ₂) (hx₁ : x₁ ∈ Ioo 0 1) (hx₂ : x₂ ∈ Ioo 0 1)
    (hfx₁ : stationaryFun snowdriftMatrix1 τ₁ (2 * τ₁) x₁ = 0)
    (hfx₂ : stationaryFun snowdriftMatrix1 τ₂ (2 * τ₂) x₂ = 0) : x₁ < x₂ := by
  have hτ₂ := hτ₁.trans hτ₁₂
  have hr : 1 < (5 * x₁) / (x₁ + 3) := (one_lt_div (by linarith [hx₁.1])).mpr
    (by linarith [(root_stationaryFun_snowdriftMatrix1_self_two_mul_mem_Ioo hτ₁ hx₁ hfx₁).1])
  rw [stationaryFun_snowdriftMatrix1_self_two_mul hτ₁.ne' hx₁.1] at hfx₁
  have hneg : stationaryFun snowdriftMatrix1 τ₂ (2 * τ₂) x₁ < 0 := by
    rw [stationaryFun_snowdriftMatrix1_self_two_mul hτ₂.ne' hx₁.1]
    exact div_log_add_neg_of_lt hτ₁ hτ₁₂ (Real.log_pos hr) hfx₁
  by_contra hle; push Not at hle
  linarith [(strictMonoOn_stationaryFun_snowdriftMatrix1_self_two_mul hτ₂).monotoneOn
    ⟨hx₂.1, hx₂.2.le⟩ ⟨hx₁.1, hx₁.2.le⟩ hle]

/-- As $\tau \to 0^+$, interior roots along $\tau_C = \tau, \tau_D = 2\tau$ converge to
$3 / 4$. -/
theorem tendsto_root_stationaryFun_snowdriftMatrix1_self_two_mul_zero {x : ℝ → ℝ}
    (hx : ∀ᶠ τ in 𝓝[>] 0, x τ ∈ Ioo 0 1 ∧ stationaryFun snowdriftMatrix1 τ (2 * τ) (x τ) = 0) :
    Tendsto x (𝓝[>] 0) (𝓝 (3 / 4)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_mem_nhdsWithin, hx] with τ hτ ⟨hxτ, hfx⟩
    exact ha.trans (root_stationaryFun_snowdriftMatrix1_self_two_mul_mem_Ioo hτ hxτ hfx).1
  · set y : ℝ := min 1 ((3 / 4 + b) / 2)
    have hy_gt : 3 / 4 < y := lt_min (by norm_num) (by linarith)
    have hy_pos : 0 < y := lt_trans (by norm_num) hy_gt
    have hr : 1 < (5 * y) / (y + 3) := (one_lt_div (by linarith : 0 < y + 3)).mpr (by linarith)
    have htend : Tendsto (fun τ : ℝ ↦ τ⁻¹ * Real.log ((5 * y) / (y + 3)) +
        (1 - (y + 3) ^ 2 / (5 * y))) (𝓝[>] 0) atTop :=
      (tendsto_inv_nhdsGT_zero.atTop_mul_const (Real.log_pos hr)).atTop_add tendsto_const_nhds
    filter_upwards [eventually_mem_nhdsWithin, hx,
      htend.eventually (eventually_gt_atTop 0)] with τ hτ ⟨hxτ, _⟩ hfy_pos
    have hfy : 0 < stationaryFun snowdriftMatrix1 τ (2 * τ) y := by
      rw [stationaryFun_snowdriftMatrix1_self_two_mul (mem_Ioi.mp hτ).ne' hy_pos, one_div]
      linarith
    have hx_lt_y : x τ < y := by
      by_contra hge; push Not at hge
      linarith [(strictMonoOn_stationaryFun_snowdriftMatrix1_self_two_mul hτ).monotoneOn
        ⟨hy_pos, min_le_left _ _⟩ ⟨hxτ.1, hxτ.2.le⟩ hge]
    exact hx_lt_y.trans (lt_of_le_of_lt (min_le_right _ _) (by linarith))

/-- As $\tau \to (\tau^*)^-$, interior roots along $\tau_C = \tau, \tau_D = 2\tau$ converge
to $1$. -/
theorem tendsto_root_stationaryFun_snowdriftMatrix1_self_two_mul_crit {x : ℝ → ℝ}
    (hx : ∀ᶠ τ in 𝓝[<] snowdrift1TwoMulRightCritTau,
      x τ ∈ Ioo 0 1 ∧ stationaryFun snowdriftMatrix1 τ (2 * τ) (x τ) = 0) :
    Tendsto x (𝓝[<] snowdrift1TwoMulRightCritTau) (𝓝 1) := by
  set τc := snowdrift1TwoMulRightCritTau; have hτc := snowdrift1TwoMulRightCritTau_pos
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun _ hb ↦ hx.mono fun _ hτ ↦ hτ.1.2.trans hb⟩
  set y : ℝ := max (3 / 4) ((a + 1) / 2)
  have hy_lt1 : y < 1 := max_lt (by norm_num) (by linarith)
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hFy_c : (1 / τc) * Real.log ((5 * y) / (y + 3)) + 1 - (y + 3) ^ 2 / (5 * y) < 0 := by
    have hF1 : stationaryFun snowdriftMatrix1 τc (2 * τc) 1 = 0 := by
      rw [stationaryFun_snowdriftMatrix1_self_two_mul_one hτc.ne', snowdrift1TwoMulRightCritTau_def]
      field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 5 / 4)).ne']; ring
    rw [← stationaryFun_snowdriftMatrix1_self_two_mul hτc.ne' hy_pos]
    linarith [(strictMonoOn_stationaryFun_snowdriftMatrix1_self_two_mul hτc)
      ⟨hy_pos, hy_lt1.le⟩ ⟨zero_lt_one, le_rfl⟩ hy_lt1]
  have hcont : ContinuousAt
      (fun τ ↦ (1 / τ) * Real.log ((5 * y) / (y + 3)) + 1 - (y + 3) ^ 2 / (5 * y)) τc :=
    (((continuousAt_const.div continuousAt_id hτc.ne').mul continuousAt_const).add
      continuousAt_const).sub continuousAt_const
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hτc), hx,
    (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (eventually_lt_nhds hFy_c)] with τ hτp ⟨hxτ, _⟩ hfy_neg
  rw [← stationaryFun_snowdriftMatrix1_self_two_mul (mem_Ioi.mp hτp).ne' hy_pos] at hfy_neg
  have hy_lt_x : y < x τ := by
    by_contra hle; push Not at hle
    linarith [(strictMonoOn_stationaryFun_snowdriftMatrix1_self_two_mul hτp).monotoneOn
      ⟨hxτ.1, hxτ.2.le⟩ ⟨hy_pos, hy_lt1.le⟩ hle]
  exact lt_trans (lt_of_lt_of_le (by linarith) (le_max_right _ _)) hy_lt_x

/-! ### 3. Panel B ($\tau_D = 2$), general $(\tau_C, \tau_D)$, and $\tau_D = 0$ -/

/-- Algebraic form of `stationaryFun snowdriftMatrix1 τC τD x` when $\tau_C < \tau_D, x > 0$. -/
theorem stationaryFun_snowdriftMatrix1_lt_eq {τC τD x : ℝ} (hτ : τC < τD) (hx : 0 < x) :
    stationaryFun snowdriftMatrix1 τC τD x =
      (1 / (τD - τC)) * Real.log ((5 * x) / (x + 3)) + 1 -
        (x + 3) * ((x + 3) / (5 * x)) ^ (τC / (τD - τC)) := by
  have hΔ : 0 < τD - τC := sub_pos.mpr hτ
  have hΔ' : τC - τD ≠ 0 := sub_ne_zero.mpr hτ.ne
  have hC : 0 < x + 3 := by linarith
  have hD : 0 < 5 * x := by positivity
  have hlog : (1 / (τC - τD)) * Real.log ((x + 3) / (5 * x)) =
      (1 / (τD - τC)) * Real.log ((5 * x) / (x + 3)) := by
    rw [← inv_div (5 * x) (x + 3), Real.log_inv]; field_simp [hΔ', hΔ.ne']; ring
  have hpow : (5 * x) ^ (τC / (τC - τD)) / (x + 3) ^ (τD / (τC - τD)) =
      (x + 3) * ((x + 3) / (5 * x)) ^ (τC / (τD - τC)) := by
    rw [show τC / (τC - τD) = -(τC / (τD - τC)) by field_simp [hΔ', hΔ.ne']; ring,
      show τD / (τC - τD) = -((τC / (τD - τC)) + 1) by field_simp [hΔ', hΔ.ne']; ring,
      Real.rpow_neg hD.le, Real.rpow_neg hC.le, div_inv_eq_mul, Real.rpow_add_one hC.ne',
      Real.div_rpow hC.le hD.le]
    field_simp [(Real.rpow_pos_of_pos hD _).ne']
  rw [stationaryFun_def, payoffC_snowdriftMatrix1, payoffD_snowdriftMatrix1, hlog, hpow]

/-- For $0 \le \tau_C < \tau_D$, `stationaryFun snowdriftMatrix1 τC τD x ≤ -2` on $(0, 3 / 4]$. -/
theorem stationaryFun_snowdriftMatrix1_lt_le_neg_two {τC τD x : ℝ}
    (hτC : 0 ≤ τC) (hτ : τC < τD) (hx : x ∈ Ioc 0 (3 / 4)) :
    stationaryFun snowdriftMatrix1 τC τD x ≤ -2 := by
  have hΔ : 0 < τD - τC := sub_pos.mpr hτ
  have hC : 0 < x + 3 := by linarith [hx.1]
  have hD : 0 < 5 * x := by have := hx.1; positivity
  rw [stationaryFun_snowdriftMatrix1_lt_eq hτ hx.1]
  have ht1 := mul_nonpos_of_nonneg_of_nonpos (one_div_pos.mpr hΔ).le
    (Real.log_nonpos (div_pos hD hC).le ((div_le_one hC).mpr (by linarith [hx.2])))
  have hpow : 1 ≤ ((x + 3) / (5 * x)) ^ (τC / (τD - τC)) :=
    Real.one_le_rpow ((one_le_div hD).mpr (by linarith [hx.2])) (div_nonneg hτC hΔ.le)
  nlinarith [hx.1]

/-- For $\tau_D > 0, x > 3 / 4$, $\tau_C \mapsto F(\tau_C, \tau_D, x)$ increases strictly on
$(-\infty, \tau_D)$. -/
theorem strictMonoOn_tauC_stationaryFun_snowdriftMatrix1_of_gt {τD x : ℝ}
    (hτD : 0 < τD) (hx : 3 / 4 < x) :
    StrictMonoOn (fun τC ↦ stationaryFun snowdriftMatrix1 τC τD x) (Iio τD) := by
  have hx0 : 0 < x := lt_trans (by norm_num) hx
  have hC : 0 < x + 3 := by linarith
  have hD : 0 < 5 * x := by positivity
  intro τ₁ hτ₁ τ₂ hτ₂ hτ₁₂; rw [mem_Iio] at hτ₁ hτ₂; dsimp only
  rw [stationaryFun_snowdriftMatrix1_lt_eq hτ₁ hx0, stationaryFun_snowdriftMatrix1_lt_eq hτ₂ hx0]
  have hΔ₁ : 0 < τD - τ₁ := sub_pos.mpr hτ₁
  have hΔ₂ : 0 < τD - τ₂ := sub_pos.mpr hτ₂
  have ht1 := mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt hΔ₂ (sub_lt_sub_left hτ₁₂ τD))
    (Real.log_pos ((one_lt_div hC).mpr (by linarith : x + 3 < 5 * x)))
  have hexp : τ₁ / (τD - τ₁) < τ₂ / (τD - τ₂) := by
    rw [div_lt_div_iff₀ hΔ₁ hΔ₂]; nlinarith [mul_pos hτD (sub_pos.mpr hτ₁₂)]
  have hpow := Real.rpow_lt_rpow_of_exponent_gt (div_pos hC hD)
    ((div_lt_one hD).mpr (by linarith)) hexp
  linarith [mul_lt_mul_of_pos_left hpow hC]

/-- For $0 \le \tau_C < \tau_D$ with either $\tau_D \le 3 / 4$ or $\tau_D / 4 \le \tau_C$,
`stationaryFun snowdriftMatrix1 τC τD` increases strictly on $[3 / 4, 1]$. -/
theorem strictMonoOn_stationaryFun_snowdriftMatrix1_lt_Icc {τC τD : ℝ}
    (hτC : 0 ≤ τC) (hτ : τC < τD) (hreg : τD ≤ 3 / 4 ∨ τD / 4 ≤ τC) :
    StrictMonoOn (stationaryFun snowdriftMatrix1 τC τD) (Icc (3 / 4) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (3 / 4) 1)
    ((continuousOn_snowdrift1 τC τD).mono (fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx.1))
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx0 : 0 < x := lt_trans (by norm_num) hx.1
  have hC : 0 < payoffC snowdriftMatrix1 x := by rw [payoffC_snowdriftMatrix1]; linarith
  have hD : 0 < payoffD snowdriftMatrix1 x := by rw [payoffD_snowdriftMatrix1]; positivity
  rw [(hasDerivAt_stationaryFun hτ.ne hC hD).deriv]
  simp only [snowdriftMatrix1_zero_zero, snowdriftMatrix1_one_one, snowdriftMatrix1_zero_one,
    snowdriftMatrix1_one_zero, payoffC_snowdriftMatrix1, payoffD_snowdriftMatrix1]
  refine mul_pos_of_neg_of_neg (one_div_neg.mpr (sub_neg.mpr hτ)) ?_
  have hx3 : x + 3 ≠ 0 := by linarith
  have hterm1 : ((4 : ℝ) * 0 - 3 * 5) / ((x + 3) * (5 * x)) = -(3 / (x * (x + 3))) := by
    field_simp [hx0.ne', hx3]; ring
  rcases hreg with hτD_le | hτC_ge
  · have hτD_pos : 0 < τD := hτC.trans_lt hτ
    have hr_gt : 1 < 5 * x / (x + 3) := (one_lt_div (by linarith)).mpr (by linarith [hx.1])
    have hr_pos : 0 < 5 * x / (x + 3) := zero_lt_one.trans hr_gt
    have hmul_rpow : (5 * x / (x + 3)) * (5 * x / (x + 3)) ^ (τD / (τC - τD)) =
        (5 * x / (x + 3)) ^ (-(τC / (τD - τC))) := by
      nth_rw 1 [← Real.rpow_one (5 * x / (x + 3))]
      rw [← Real.rpow_add hr_pos]
      congr 1; field_simp [(sub_ne_zero.mpr hτ.ne), (sub_ne_zero.mpr hτ.ne')]; ring
    have hrpow_le : (5 * x / (x + 3)) ^ (-(τC / (τD - τC))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hr_gt.le
        (neg_nonpos.mpr (div_nonneg hτC (sub_pos.mpr hτ).le))
    have hτC_nonpos : (-5 * τC) * (5 * x / (x + 3)) ^ (τD / (τC - τD)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hr_pos.le _)
    have h34_lt : (3 / 4 : ℝ) < 3 / (x * (x + 3)) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith [hx.1, hx.2]
    have hsplit : (τC * (0 - 5) + τD * (4 - 3) * (5 * x / (x + 3))) *
        (5 * x / (x + 3)) ^ (τD / (τC - τD)) =
        (-5 * τC) * (5 * x / (x + 3)) ^ (τD / (τC - τD)) +
          τD * ((5 * x / (x + 3)) * (5 * x / (x + 3)) ^ (τD / (τC - τD))) := by ring
    rw [hterm1, hsplit, hmul_rpow]
    nlinarith
  · have ht1 : ((4 : ℝ) * 0 - 3 * 5) / ((x + 3) * (5 * x)) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (by positivity)
    have hfrac : (5 * x) / (x + 3) ≤ 5 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith [hx.2]
    have ht2 := mul_nonpos_of_nonpos_of_nonneg
      (by nlinarith [show 0 < τD from hτC.trans_lt hτ] :
        τC * (0 - 5) + τD * (4 - 3) * ((5 * x) / (x + 3)) ≤ 0)
      (by positivity : 0 ≤ ((5 * x) / (x + 3)) ^ (τD / (τC - τD)))
    linarith

/-- For $\tau_D > 3 / 4$, `stationaryFun snowdriftMatrix1 (τD / 4) τD 1 < 0`. -/
theorem stationaryFun_snowdriftMatrix1_quarter_one_neg {τD : ℝ} (hτD : 3 / 4 < τD) :
    stationaryFun snowdriftMatrix1 (τD / 4) τD 1 < 0 := by
  have hlt : τD / 4 < τD := by linarith
  rw [stationaryFun_snowdriftMatrix1_lt_eq hlt one_pos]
  have hlog : Real.log ((5 * (1 : ℝ)) / (1 + 3)) ≤ 1 / 4 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 * 1 / (1 + 3) by norm_num)
    linarith
  have hexp : (τD / 4) / (τD - τD / 4) = 1 / 3 := by
    field_simp [hτD.ne']; ring
  have hpow : (1 / 2 : ℝ) < ((1 + 3 : ℝ) / (5 * 1)) ^ ((τD / 4) / (τD - τD / 4)) := by
    rw [hexp]
    have h18 : (1 / 2 : ℝ) = ((1 / 8 : ℝ) ^ (1 / 3 : ℝ)) := by
      rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h18]
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have hcoef : 1 / (τD - τD / 4) < 16 / 9 := by
    rw [show τD - τD / 4 = 3 * τD / 4 by ring, one_div_div,
      div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hln_nonneg : 0 ≤ Real.log ((5 * (1 : ℝ)) / (1 + 3)) := Real.log_nonneg (by norm_num)
  have hterm1 : (1 / (τD - τD / 4)) * Real.log ((5 * (1 : ℝ)) / (1 + 3)) < 4 / 9 := by
    calc (1 / (τD - τD / 4)) * Real.log ((5 * (1 : ℝ)) / (1 + 3))
        ≤ (1 / (τD - τD / 4)) * (1 / 4) :=
          mul_le_mul_of_nonneg_left hlog (one_div_pos.mpr (sub_pos.mpr hlt)).le
      _ < (16 / 9) * (1 / 4) := by linarith
      _ = 4 / 9 := by norm_num
  linarith

/-- For $\tau_D > 3 / 4$ and $0 \le \tau_C \le \tau_D / 4$, `stationaryFun snowdriftMatrix1 τC τD x
< 0` on $(0, 1]$. -/
theorem stationaryFun_snowdriftMatrix1_neg_of_le_quarter {τC τD x : ℝ}
    (hτD : 3 / 4 < τD) (hτC0 : 0 ≤ τC) (hτC : τC ≤ τD / 4) (hx : x ∈ Ioc 0 1) :
    stationaryFun snowdriftMatrix1 τC τD x < 0 := by
  have hτD0 : 0 < τD := lt_trans (by norm_num) hτD
  have hτ : τC < τD := by linarith
  rcases le_or_gt x (3 / 4) with hx_le | hx_gt
  · exact (stationaryFun_snowdriftMatrix1_lt_le_neg_two hτC0 hτ ⟨hx.1, hx_le⟩).trans_lt
      (by norm_num)
  · have hτ_mono := (strictMonoOn_tauC_stationaryFun_snowdriftMatrix1_of_gt hτD0 hx_gt).monotoneOn
      hτ (by linarith : τD / 4 < τD) hτC
    have hx_mono := (strictMonoOn_stationaryFun_snowdriftMatrix1_lt_Icc (by linarith : 0 ≤ τD / 4)
      (by linarith) (Or.inr le_rfl)).monotoneOn ⟨hx_gt.le, hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2
    exact (hτ_mono.trans hx_mono).trans_lt (stationaryFun_snowdriftMatrix1_quarter_one_neg hτD)

/-- Any interior root of `stationaryFun snowdriftMatrix1 τC τD` with $0 \le \tau_C < \tau_D$ lies
in $(3 / 4, 1)$. -/
theorem root_stationaryFun_snowdriftMatrix1_mem_Ioo_of_lt {τC τD x : ℝ}
    (hτC : 0 ≤ τC) (hτ : τC < τD) (hx : x ∈ Ioo 0 1)
    (hfx : stationaryFun snowdriftMatrix1 τC τD x = 0) : x ∈ Ioo (3 / 4) 1 := by
  refine ⟨?_, hx.2⟩
  by_contra hle; push Not at hle
  linarith [stationaryFun_snowdriftMatrix1_lt_le_neg_two hτC hτ ⟨hx.1, hle⟩]

/-- General-$(\tau_C, \tau_D)$ criterion for $0 \le \tau_C < \tau_D$: a unique interior stationary
root in $(0, 1)$ exists iff $0 < F(\tau_C, \tau_D, 1)$. -/
theorem existsUnique_interior_root_stationaryFun_snowdriftMatrix1_of_lt_iff
    {τC τD : ℝ} (hτC : 0 ≤ τC) (hτ : τC < τD) :
    (∃! x : ℝ, x ∈ Ioo 0 1 ∧ stationaryFun snowdriftMatrix1 τC τD x = 0) ↔
      0 < stationaryFun snowdriftMatrix1 τC τD 1 := by
  have hreg_of_pos : ∀ {z : ℝ}, z ∈ Ioc (3 / 4) 1 →
      0 ≤ stationaryFun snowdriftMatrix1 τC τD z → τD ≤ 3 / 4 ∨ τD / 4 ≤ τC := by
    intro z hz hFz
    by_contra hnot; push Not at hnot
    linarith [stationaryFun_snowdriftMatrix1_neg_of_le_quarter hnot.1 hτC hnot.2.le
      ⟨lt_trans (by norm_num) hz.1, hz.2⟩]
  constructor
  · rintro ⟨x, ⟨hx, hfx⟩, _⟩
    have hx34 := root_stationaryFun_snowdriftMatrix1_mem_Ioo_of_lt hτC hτ hx hfx
    have hmono := strictMonoOn_stationaryFun_snowdriftMatrix1_lt_Icc hτC hτ
      (hreg_of_pos ⟨hx34.1, hx34.2.le⟩ hfx.ge)
    linarith [hmono ⟨hx34.1.le, hx34.2.le⟩ ⟨by norm_num, le_rfl⟩ hx34.2]
  · intro hF1
    have hmono := strictMonoOn_stationaryFun_snowdriftMatrix1_lt_Icc hτC hτ
      (hreg_of_pos ⟨by norm_num, le_rfl⟩ hF1.le)
    have hfa : stationaryFun snowdriftMatrix1 τC τD (3 / 4) < 0 := by
      rw [snowdrift1_three_quarters hτ.ne]; norm_num
    obtain ⟨x, hxIoo, hfx⟩ := intermediate_value_Ioo (by norm_num : (3 / 4 : ℝ) ≤ 1)
      ((continuousOn_snowdrift1 τC τD).mono
        (fun _ (hx : _ ∈ Icc (3 / 4 : ℝ) 1) ↦ lt_of_lt_of_le (by norm_num) hx.1)) ⟨hfa, hF1⟩
    have hx_mem : x ∈ Ioo 0 1 := ⟨lt_trans (by norm_num) hxIoo.1, hxIoo.2⟩
    refine ⟨x, ⟨hx_mem, hfx⟩, fun y ⟨hy, hfy⟩ ↦ ?_⟩
    have hy34 := root_stationaryFun_snowdriftMatrix1_mem_Ioo_of_lt hτC hτ hy hfy
    exact hmono.injOn ⟨hy34.1.le, hy34.2.le⟩ ⟨hxIoo.1.le, hxIoo.2.le⟩ (hfy.trans hfx.symm)

/-- For $\tau_D = 2$ and $\tau_C \in [1 / 2, 2)$, `stationaryFun snowdriftMatrix1 τC 2` increases
strictly on $[3 / 4, 1]$ (and on $(0, 1]$). -/
theorem strictMonoOn_stationaryFun_snowdriftMatrix1_two_Ioc {τC : ℝ}
    (hlo : 1 / 2 ≤ τC) (hhi : τC < 2) :
    StrictMonoOn (stationaryFun snowdriftMatrix1 τC 2) (Ioc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 1)
    ((continuousOn_snowdrift1 τC 2).mono (fun _ hx ↦ hx.1)) fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  have hC : 0 < payoffC snowdriftMatrix1 x := by rw [payoffC_snowdriftMatrix1]; linarith [hx.1]
  have hD : 0 < payoffD snowdriftMatrix1 x := by rw [payoffD_snowdriftMatrix1]; linarith [hx.1]
  rw [(hasDerivAt_stationaryFun hhi.ne hC hD).deriv]
  simp only [snowdriftMatrix1_zero_zero, snowdriftMatrix1_one_one, snowdriftMatrix1_zero_one,
    snowdriftMatrix1_one_zero, payoffC_snowdriftMatrix1, payoffD_snowdriftMatrix1]
  have hx0 : 0 < x := hx.1
  have ht1 : ((4 : ℝ) * 0 - 3 * 5) / ((x + 3) * (5 * x)) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hfrac : (5 * x) / (x + 3) ≤ 5 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith [hx.2]
  have ht2 := mul_nonpos_of_nonpos_of_nonneg (by linarith : τC * (0 - 5) +
    2 * (4 - 3) * ((5 * x) / (x + 3)) ≤ 0)
    (by positivity : 0 ≤ ((5 * x) / (x + 3)) ^ ((2 : ℝ) / (τC - 2)))
  exact mul_pos_of_neg_of_neg (one_div_neg.mpr (sub_neg.mpr hhi)) (by linarith)

/-- At $\tau_D = 2$ and $\tau_C = 8 / 5$, `stationaryFun snowdriftMatrix1 (8 / 5) 2 1 < 0`. -/
theorem stationaryFun_snowdriftMatrix1_two_one_lt_zero_at :
    stationaryFun snowdriftMatrix1 (8 / 5) 2 1 < 0 := by
  rw [stationaryFun_snowdriftMatrix1_lt_eq (by norm_num) one_pos]
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 * 1 / (1 + 3) by norm_num)
  have hpow : ((1 + 3 : ℝ) / (5 * 1)) ^ ((8 / 5 : ℝ) / (2 - 8 / 5)) = 256 / 625 := by
    rw [show (8 / 5 : ℝ) / (2 - 8 / 5) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  rw [hpow]; norm_num at hlog ⊢; linarith

/-- At $\tau_D = 2$ and $\tau_C = 7 / 4$, `0 < stationaryFun snowdriftMatrix1 (7 / 4) 2 1`. -/
theorem stationaryFun_snowdriftMatrix1_two_one_pos_at :
    0 < stationaryFun snowdriftMatrix1 (7 / 4) 2 1 := by
  rw [stationaryFun_snowdriftMatrix1_lt_eq (by norm_num) one_pos]
  have hlog : 0 < Real.log ((5 * (1 : ℝ)) / (1 + 3)) := Real.log_pos (by norm_num)
  have hpow : ((1 + 3 : ℝ) / (5 * 1)) ^ ((7 / 4 : ℝ) / (2 - 7 / 4)) = 16384 / 78125 := by
    rw [show (7 / 4 : ℝ) / (2 - 7 / 4) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  rw [hpow]; norm_num at hlog ⊢; linarith

/-- Unique existence of $\tau_C^*(2) \in (8 / 5, 7 / 4)$ solving $F(\tau_C, 2, 1) = 0$. -/
theorem existsUnique_snowdrift1CritTauCAtTwo :
    ∃! τC : ℝ, τC ∈ Iio 2 ∧ stationaryFun snowdriftMatrix1 τC 2 1 = 0 ∧
      τC ∈ Ioo (8 / 5) (7 / 4) := by
  have hcont := continuousOn_snowdrift1_one_tauC (τD := 2) (a := 8 / 5) (b := 7 / 4) (by norm_num)
  obtain ⟨τC, hτC, hF⟩ := intermediate_value_Ioo (by norm_num : (8 / 5 : ℝ) ≤ 7 / 4) hcont
    ⟨stationaryFun_snowdriftMatrix1_two_one_lt_zero_at,
      stationaryFun_snowdriftMatrix1_two_one_pos_at⟩
  have hlt2 : τC ∈ Iio 2 := mem_Iio.mpr (by linarith [hτC.2])
  exact ⟨τC, ⟨hlt2, hF, hτC⟩, fun y ⟨hy_lt2, hFy, _⟩ ↦
    (strictMonoOn_tauC_stationaryFun_snowdriftMatrix1_of_gt (by norm_num)
      (by norm_num : (3 / 4 : ℝ) < 1)).injOn hy_lt2 hlt2 (hFy.trans hF.symm)⟩

/-- Critical cooperation delay $\tau_C^*(2) \in (8 / 5, 7 / 4)$ at $\tau_D = 2$. -/
def snowdrift1CritTauCAtTwo : ℝ := (existsUnique_snowdrift1CritTauCAtTwo).choose

/-- Definitional characterization of `snowdrift1CritTauCAtTwo`. -/
theorem snowdrift1CritTauCAtTwo_def :
    snowdrift1CritTauCAtTwo = (existsUnique_snowdrift1CritTauCAtTwo).choose := by rfl

/-- Rational enclosure `snowdrift1CritTauCAtTwo ∈ (8 / 5, 7 / 4)`. -/
theorem snowdrift1CritTauCAtTwo_mem_Ioo : snowdrift1CritTauCAtTwo ∈ Ioo (8 / 5) (7 / 4) :=
  (existsUnique_snowdrift1CritTauCAtTwo).choose_spec.1.2.2

/-- Defining equation `stationaryFun snowdriftMatrix1 snowdrift1CritTauCAtTwo 2 1 = 0`. -/
theorem stationaryFun_snowdriftMatrix1_critTauCAtTwo_one :
    stationaryFun snowdriftMatrix1 snowdrift1CritTauCAtTwo 2 1 = 0 :=
  (existsUnique_snowdrift1CritTauCAtTwo).choose_spec.1.2.1

/-- Strict upper bound `snowdrift1CritTauCAtTwo < 2`. -/
theorem snowdrift1CritTauCAtTwo_lt_two : snowdrift1CritTauCAtTwo < 2 := by
  linarith [snowdrift1CritTauCAtTwo_mem_Ioo.2]

/-- Positivity bound `0 < snowdrift1CritTauCAtTwo`. -/
theorem snowdrift1CritTauCAtTwo_pos : 0 < snowdrift1CritTauCAtTwo := by
  linarith [snowdrift1CritTauCAtTwo_mem_Ioo.1]

/-- Implicit Equation (A.5) relation satisfied by `snowdrift1CritTauCAtTwo`. -/
theorem snowdrift1CritTauCAtTwo_eq_implicit :
    snowdrift1CritTauCAtTwo = -((2 - snowdrift1CritTauCAtTwo) *
      Real.log (Real.log (snowdriftMatrix1 1 0 / snowdriftMatrix1 0 0) /
        (4 * (2 - snowdrift1CritTauCAtTwo)) + 1 / snowdriftMatrix1 0 0)) /
      Real.log (snowdriftMatrix1 1 0 / snowdriftMatrix1 0 0) :=
  (stationaryFun_snowdriftMatrix1_one_eq_zero_iff_tauC snowdrift1CritTauCAtTwo_lt_two).mp
    stationaryFun_snowdriftMatrix1_critTauCAtTwo_one

/-- For $\tau_D = 2$ and $0 \le \tau_C \le \mathrm{snowdrift1CritTauCAtTwo}$,
`stationaryFun snowdriftMatrix1 τC 2 x < 0` on $(0, 1)$. -/
theorem stationaryFun_snowdriftMatrix1_two_neg_of_le_crit {τC x : ℝ}
    (hτC0 : 0 ≤ τC) (hτC_le : τC ≤ snowdrift1CritTauCAtTwo) (hx : x ∈ Ioo 0 1) :
    stationaryFun snowdriftMatrix1 τC 2 x < 0 := by
  have hτC_lt2 := hτC_le.trans_lt snowdrift1CritTauCAtTwo_lt_two
  rcases le_or_gt x (3 / 4) with hx_le | hx_gt
  · exact (stationaryFun_snowdriftMatrix1_lt_le_neg_two hτC0 hτC_lt2 ⟨hx.1, hx_le⟩).trans_lt
      (by norm_num)
  · have hτ_mono := (strictMonoOn_tauC_stationaryFun_snowdriftMatrix1_of_gt (τD := 2)
      (by norm_num) hx_gt).monotoneOn hτC_lt2 snowdrift1CritTauCAtTwo_lt_two hτC_le
    have hx_mono := strictMonoOn_stationaryFun_snowdriftMatrix1_two_Ioc
      (by linarith [snowdrift1CritTauCAtTwo_mem_Ioo.1]) snowdrift1CritTauCAtTwo_lt_two
      ⟨hx.1, hx.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hx.2
    rw [stationaryFun_snowdriftMatrix1_critTauCAtTwo_one] at hx_mono
    exact hτ_mono.trans_lt hx_mono

/-- For $\tau_D = 2$ and $\mathrm{snowdrift1CritTauCAtTwo} < \tau_C < 2$, unique root in
$(3 / 4, 1)$. -/
theorem existsUnique_root_stationaryFun_snowdriftMatrix1_two_of_gt_crit {τC : ℝ}
    (hlo : snowdrift1CritTauCAtTwo < τC) (hhi : τC < 2) :
    ∃! x : ℝ, x ∈ Ioo 0 1 ∧ stationaryFun snowdriftMatrix1 τC 2 x = 0 ∧
      x ∈ Ioo (3 / 4) 1 := by
  have hfa : stationaryFun snowdriftMatrix1 τC 2 (3 / 4) < 0 :=
    (stationaryFun_snowdriftMatrix1_lt_le_neg_two (snowdrift1CritTauCAtTwo_pos.trans hlo).le
      hhi ⟨by norm_num, le_rfl⟩).trans_lt (by norm_num)
  have hfb : 0 < stationaryFun snowdriftMatrix1 τC 2 1 := by
    have hlt := (strictMonoOn_tauC_stationaryFun_snowdriftMatrix1_of_gt (τD := 2)
      (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)) snowdrift1CritTauCAtTwo_lt_two hhi hlo
    dsimp only at hlt; rwa [stationaryFun_snowdriftMatrix1_critTauCAtTwo_one] at hlt
  obtain ⟨x, hxIoo, hfx⟩ := intermediate_value_Ioo (by norm_num : (3 / 4 : ℝ) ≤ 1)
    ((continuousOn_snowdrift1 τC 2).mono
      (fun _ (hx : _ ∈ Icc (3 / 4 : ℝ) 1) ↦ lt_of_lt_of_le (by norm_num) hx.1)) ⟨hfa, hfb⟩
  have hx_mem : x ∈ Ioo 0 1 := ⟨lt_trans (by norm_num) hxIoo.1, hxIoo.2⟩
  exact ⟨x, ⟨hx_mem, hfx, hxIoo⟩, fun y ⟨hy, hfy, _⟩ ↦
    (strictMonoOn_stationaryFun_snowdriftMatrix1_two_Ioc
      (by linarith [snowdrift1CritTauCAtTwo_mem_Ioo.1]) hhi).injOn
      ⟨hy.1, hy.2.le⟩ ⟨hx_mem.1, hx_mem.2.le⟩ (hfy.trans hfx.symm)⟩

/-- For $\tau_D = 2$, roots in $(3 / 4, 1)$ decrease strictly in
$\tau_C \in (\mathrm{snowdrift1CritTauCAtTwo}, 2)$. -/
theorem root_stationaryFun_snowdriftMatrix1_two_strictAnti_lt_two
    {τ₁ τ₂ x₁ x₂ : ℝ} (hτ₁ : snowdrift1CritTauCAtTwo < τ₁) (hτ₁₂ : τ₁ < τ₂) (hτ₂ : τ₂ < 2)
    (hx₁ : x₁ ∈ Ioo 0 1) (hx₂ : x₂ ∈ Ioo 0 1)
    (hfx₁ : stationaryFun snowdriftMatrix1 τ₁ 2 x₁ = 0)
    (hfx₂ : stationaryFun snowdriftMatrix1 τ₂ 2 x₂ = 0) : x₂ < x₁ := by
  have hx₁_gt : 3 / 4 < x₁ := by
    by_contra hle; push Not at hle
    have := stationaryFun_snowdriftMatrix1_lt_le_neg_two
      (snowdrift1CritTauCAtTwo_pos.trans hτ₁).le (hτ₁₂.trans hτ₂) ⟨hx₁.1, hle⟩
    linarith
  have hlt := (strictMonoOn_tauC_stationaryFun_snowdriftMatrix1_of_gt (τD := 2)
    (by norm_num) hx₁_gt) (hτ₁₂.trans hτ₂) hτ₂ hτ₁₂
  dsimp only at hlt
  have hmono := strictMonoOn_stationaryFun_snowdriftMatrix1_two_Ioc
    (by linarith [snowdrift1CritTauCAtTwo_mem_Ioo.1, hτ₁₂]) hτ₂
  by_contra hle; push Not at hle
  linarith [hmono.monotoneOn ⟨hx₁.1, hx₁.2.le⟩ ⟨hx₂.1, hx₂.2.le⟩ hle]

/-- At equal delays $\tau_C = \tau_D$, the unique interior balance point is $x^* = 3 / 4$. -/
theorem isInteriorStationaryPair_snowdriftMatrix1_same_delay_iff (τ xBar μ : ℝ) :
    IsInteriorStationaryPair snowdriftMatrix1 τ τ xBar μ ↔ xBar = 3 / 4 := by
  rw [isInteriorStationaryPair_same_delay_iff_eq_mixedNashFreq
    (by simp) (by simp; norm_num), mixedNashFreq_snowdriftMatrix1]

/-- For $0 \le \tau_D < \tau_C$, `stationaryFun snowdriftMatrix1 τC τD` decreases strictly on
$(0, \infty)$. -/
theorem strictAntiOn_stationaryFun_snowdriftMatrix1_of_gt {τC τD : ℝ}
    (hτD : 0 ≤ τD) (hτ : τD < τC) :
    StrictAntiOn (stationaryFun snowdriftMatrix1 τC τD) (Ioi 0) :=
  snowdrift1_strictAnti_of_gt hτD hτ

/-- For every $\tau_C \neq \tau_D$, `stationaryFun snowdriftMatrix1 τC τD (3 / 4) = -11 / 4`. -/
theorem stationaryFun_snowdriftMatrix1_three_quarters_of_ne {τC τD : ℝ} (hτ : τC ≠ τD) :
    stationaryFun snowdriftMatrix1 τC τD (3 / 4) = -11 / 4 :=
  snowdrift1_three_quarters hτ

/-- For $0 \le \tau_D < \tau_C$, `stationaryFun snowdriftMatrix1 τC τD` has a unique positive root,
in $(1 / 5, 3 / 4)$. -/
theorem existsUnique_root_stationaryFun_snowdriftMatrix1_of_gt {τC τD : ℝ}
    (hτD : 0 ≤ τD) (hτ : τD < τC) :
    ∃! x : ℝ, x ∈ Ioi 0 ∧ stationaryFun snowdriftMatrix1 τC τD x = 0 ∧
      x ∈ Ioo (1 / 5) (3 / 4) := by
  have hΔ : 0 < τC - τD := sub_pos.mpr hτ
  have hfa : 0 < stationaryFun snowdriftMatrix1 τC τD (1 / 5) := by
    rw [stationaryFun_def, payoffC_snowdriftMatrix1, payoffD_snowdriftMatrix1,
      show (1 / 5 : ℝ) + 3 = 16 / 5 by norm_num, show 5 * (1 / 5 : ℝ) = 1 by norm_num,
      div_one, Real.one_rpow]
    have hlog := mul_pos (one_div_pos.mpr hΔ) (Real.log_pos (by norm_num : (1 : ℝ) < 16 / 5))
    have hpow : 1 / (16 / 5 : ℝ) ^ (τD / (τC - τD)) ≤ 1 :=
      div_le_one_of_le₀ (Real.one_le_rpow (by norm_num) (div_nonneg hτD hΔ.le)) (by positivity)
    linarith
  exact existsUnique_root_anti (by norm_num) (by norm_num) (continuousOn_snowdrift1 τC τD)
    (strictAntiOn_stationaryFun_snowdriftMatrix1_of_gt hτD hτ) hfa
    (by rw [stationaryFun_snowdriftMatrix1_three_quarters_of_ne hτ.ne']; norm_num)

/-- Any positive root of `stationaryFun snowdriftMatrix1 τC τD` with $0 \le \tau_D < \tau_C$ lies
in $(1 / 5, 3 / 4)$. -/
theorem root_stationaryFun_snowdriftMatrix1_mem_Ioo_of_gt {τC τD x : ℝ}
    (hτD : 0 ≤ τD) (hτ : τD < τC) (hx : 0 < x)
    (hfx : stationaryFun snowdriftMatrix1 τC τD x = 0) : x ∈ Ioo (1 / 5) (3 / 4) := by
  obtain ⟨x₀, ⟨hx₀, hfx₀, _⟩, _⟩ :=
    existsUnique_root_stationaryFun_snowdriftMatrix1_of_gt hτD hτ
  rwa [(strictAntiOn_stationaryFun_snowdriftMatrix1_of_gt hτD hτ).injOn hx hx₀
    (hfx.trans hfx₀.symm)]

/-- For $\tau_D \ge 0$, the unique root of `stationaryFun snowdriftMatrix1 τC τD` decreases strictly
in $\tau_C > \tau_D$. -/
theorem root_stationaryFun_snowdriftMatrix1_strictAnti_of_gt {τD τ₁ τ₂ x₁ x₂ : ℝ}
    (hτD : 0 ≤ τD) (hτ₁ : τD < τ₁) (hτ₁₂ : τ₁ < τ₂) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hfx₁ : stationaryFun snowdriftMatrix1 τ₁ τD x₁ = 0)
    (hfx₂ : stationaryFun snowdriftMatrix1 τ₂ τD x₂ = 0) : x₂ < x₁ := by
  have hτ₂ := hτ₁.trans hτ₁₂
  have hx₁_mem := root_stationaryFun_snowdriftMatrix1_mem_Ioo_of_gt hτD hτ₁ hx₁ hfx₁
  have hΔ₁ : 0 < τ₁ - τD := sub_pos.mpr hτ₁
  have hC : 0 < x₁ + 3 := by linarith
  have hD : 0 < 5 * x₁ := by positivity
  have hr : 1 < (x₁ + 3) / (5 * x₁) := (one_lt_div hD).mpr (by linarith [hx₁_mem.2])
  have ht1 := mul_lt_mul_of_pos_right
    (one_div_lt_one_div_of_lt hΔ₁ (by linarith : τ₁ - τD < τ₂ - τD)) (Real.log_pos hr)
  have hpow_eq : ∀ τ : ℝ, τD < τ → (5 * x₁) ^ (τ / (τ - τD)) / (x₁ + 3) ^ (τD / (τ - τD)) =
      (5 * x₁) * ((5 * x₁) / (x₁ + 3)) ^ (τD / (τ - τD)) := fun τ hτ ↦ by
    rw [show τ / (τ - τD) = 1 + τD / (τ - τD) by field_simp [(sub_pos.mpr hτ).ne']; ring,
      Real.rpow_add hD, Real.rpow_one, Real.div_rpow hD.le hC.le]; ring
  have hpow_le : ((5 * x₁) / (x₁ + 3)) ^ (τD / (τ₁ - τD)) ≤
      ((5 * x₁) / (x₁ + 3)) ^ (τD / (τ₂ - τD)) := by
    rcases eq_or_lt_of_le hτD with rfl | hτD_pos
    · simp
    · exact (Real.rpow_lt_rpow_of_exponent_gt (div_pos hD hC)
        ((div_lt_one hC).mpr (by linarith [hx₁_mem.2]))
        (div_lt_div_of_pos_left hτD_pos hΔ₁ (by linarith))).le
  have hfx₁_at_τ₂ : stationaryFun snowdriftMatrix1 τ₂ τD x₁ < 0 := by
    rw [stationaryFun_def, payoffC_snowdriftMatrix1, payoffD_snowdriftMatrix1, hpow_eq τ₂ hτ₂]
    rw [stationaryFun_def, payoffC_snowdriftMatrix1, payoffD_snowdriftMatrix1, hpow_eq τ₁ hτ₁]
      at hfx₁
    nlinarith
  by_contra hle; push Not at hle
  linarith [(strictAntiOn_stationaryFun_snowdriftMatrix1_of_gt hτD hτ₂).antitoneOn hx₁ hx₂ hle]

/-- For $\tau_D > 0$, positive roots of `stationaryFun snowdriftMatrix1 τC τD` decrease strictly in
$\tau_C \in [0, \tau_D)$. -/
theorem root_stationaryFun_snowdriftMatrix1_strictAnti_of_lt {τD τ₁ τ₂ x₁ x₂ : ℝ}
    (hτD : 0 < τD) (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ < τ₂) (hτ₂ : τ₂ < τD)
    (hx₁ : x₁ ∈ Ioo 0 1) (hx₂ : x₂ ∈ Ioo 0 1)
    (hfx₁ : stationaryFun snowdriftMatrix1 τ₁ τD x₁ = 0)
    (hfx₂ : stationaryFun snowdriftMatrix1 τ₂ τD x₂ = 0) : x₂ < x₁ := by
  have hx₁34 := root_stationaryFun_snowdriftMatrix1_mem_Ioo_of_lt hτ₁ (hτ₁₂.trans hτ₂) hx₁ hfx₁
  have hx₂34 := root_stationaryFun_snowdriftMatrix1_mem_Ioo_of_lt (hτ₁.trans hτ₁₂.le) hτ₂ hx₂ hfx₂
  have hF2_pos : 0 < stationaryFun snowdriftMatrix1 τ₂ τD x₁ := by
    have hlt := (strictMonoOn_tauC_stationaryFun_snowdriftMatrix1_of_gt hτD hx₁34.1)
      (hτ₁₂.trans hτ₂) hτ₂ hτ₁₂
    dsimp only at hlt; linarith
  have hreg : τD ≤ 3 / 4 ∨ τD / 4 ≤ τ₂ := by
    by_contra hnot; push Not at hnot
    linarith [stationaryFun_snowdriftMatrix1_neg_of_le_quarter hnot.1 (hτ₁.trans hτ₁₂.le)
      hnot.2.le ⟨hx₂.1, hx₂.2.le⟩]
  have hmono := strictMonoOn_stationaryFun_snowdriftMatrix1_lt_Icc (hτ₁.trans hτ₁₂.le) hτ₂ hreg
  by_contra hle; push Not at hle
  linarith [hmono.monotoneOn ⟨hx₁34.1.le, hx₁34.2.le⟩ ⟨hx₂34.1.le, hx₂34.2.le⟩ hle]

/-- Global strict decrease in $\tau_C$ for any fixed $\tau_D \ge 0$ along roots of
`stationaryFun snowdriftMatrix1 τC τD` (lines 390–391). -/
theorem root_stationaryFun_snowdriftMatrix1_strictAnti_in_tauC {τD τ₁ τ₂ x₁ x₂ : ℝ}
    (hτD : 0 ≤ τD) (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ < τ₂) (h₁ : τ₁ ≠ τD) (h₂ : τ₂ ≠ τD)
    (hx₁ : x₁ ∈ Ioo 0 1) (hx₂ : x₂ ∈ Ioo 0 1)
    (hfx₁ : stationaryFun snowdriftMatrix1 τ₁ τD x₁ = 0)
    (hfx₂ : stationaryFun snowdriftMatrix1 τ₂ τD x₂ = 0) : x₂ < x₁ := by
  rcases h₁.lt_or_gt with h1lt | h1gt
  · rcases h₂.lt_or_gt with h2lt | h2gt
    · exact root_stationaryFun_snowdriftMatrix1_strictAnti_of_lt (hτ₁.trans_lt h1lt) hτ₁ hτ₁₂ h2lt
        hx₁ hx₂ hfx₁ hfx₂
    · have h1 := root_stationaryFun_snowdriftMatrix1_mem_Ioo_of_lt hτ₁ h1lt hx₁ hfx₁
      have h2 := root_stationaryFun_snowdriftMatrix1_mem_Ioo_of_gt hτD h2gt hx₂.1 hfx₂
      exact h2.2.trans h1.1
  · exact root_stationaryFun_snowdriftMatrix1_strictAnti_of_gt hτD h1gt hτ₁₂ hx₁.1 hx₂.1 hfx₁ hfx₂

/-- Global strict decrease in $\tau_C$ for any fixed $\tau_D \ge 0$ across all interior stationary
pairs `(IsInteriorStationaryPair ∧ IsStationaryPopEigenvalue)` (including equal delays $\tau_C =
\tau_D$, lines 390–391). -/
theorem interiorStationary_snowdriftMatrix1_strictAnti_in_tauC
    {τD τ₁ τ₂ x₁ x₂ μ₁ μ₂ : ℝ} (hτD : 0 ≤ τD) (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ < τ₂)
    (hx₁ : x₁ ∈ Ioo 0 1) (hx₂ : x₂ ∈ Ioo 0 1)
    (hs₁ : IsInteriorStationaryPair snowdriftMatrix1 τ₁ τD x₁ μ₁ ∧
      IsStationaryPopEigenvalue snowdriftMatrix1 τ₁ τD x₁ μ₁)
    (hs₂ : IsInteriorStationaryPair snowdriftMatrix1 τ₂ τD x₂ μ₂ ∧
      IsStationaryPopEigenvalue snowdriftMatrix1 τ₂ τD x₂ μ₂) : x₂ < x₁ := by
  have hC₁ := payoffC_snowdriftMatrix1_pos ⟨hx₁.1.le, hx₁.2.le⟩
  have hD₁ := payoffD_snowdriftMatrix1_pos hx₁
  have hC₂ := payoffC_snowdriftMatrix1_pos ⟨hx₂.1.le, hx₂.2.le⟩
  have hD₂ := payoffD_snowdriftMatrix1_pos hx₂
  rcases eq_or_ne τ₁ τD with rfl | h1
  · have hx1_eq : x₁ = 3 / 4 :=
      (isInteriorStationaryPair_snowdriftMatrix1_same_delay_iff τ₁ x₁ μ₁).mp hs₁.1
    have hF2 : stationaryFun snowdriftMatrix1 τ₂ τ₁ x₂ = 0 :=
      ((isInteriorStationaryPair_and_isStationaryPopEigenvalue_iff hτ₁₂.ne' hC₂ hD₂).mp hs₂).2
    rw [hx1_eq]
    exact (root_stationaryFun_snowdriftMatrix1_mem_Ioo_of_gt hτD hτ₁₂ hx₂.1 hF2).2
  · have hF1 : stationaryFun snowdriftMatrix1 τ₁ τD x₁ = 0 :=
      ((isInteriorStationaryPair_and_isStationaryPopEigenvalue_iff h1 hC₁ hD₁).mp hs₁).2
    rcases eq_or_ne τ₂ τD with rfl | h2
    · have h1lt : τ₁ < τ₂ := lt_of_le_of_ne hτ₁₂.le h1
      have hx2_eq : x₂ = 3 / 4 :=
        (isInteriorStationaryPair_snowdriftMatrix1_same_delay_iff τ₂ x₂ μ₂).mp hs₂.1
      rw [hx2_eq]
      exact (root_stationaryFun_snowdriftMatrix1_mem_Ioo_of_lt hτ₁ h1lt hx₁ hF1).1
    · have hF2 : stationaryFun snowdriftMatrix1 τ₂ τD x₂ = 0 :=
        ((isInteriorStationaryPair_and_isStationaryPopEigenvalue_iff h2 hC₂ hD₂).mp hs₂).2
      exact root_stationaryFun_snowdriftMatrix1_strictAnti_in_tauC hτD hτ₁ hτ₁₂ h1 h2
        hx₁ hx₂ hF1 hF2

private lemma snowdrift1_strictMono_tauD_of_gt {τC τ₁ τ₂ x₁ x₂ : ℝ}
    (hτC : 0 < τC) (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ < τ₂) (hτ₂ : τ₂ < τC) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hfx₁ : stationaryFun snowdriftMatrix1 τC τ₁ x₁ = 0)
    (hfx₂ : stationaryFun snowdriftMatrix1 τC τ₂ x₂ = 0) : x₁ < x₂ := by
  have hx₁_mem := root_stationaryFun_snowdriftMatrix1_mem_Ioo_of_gt hτ₁ (hτ₁₂.trans hτ₂) hx₁ hfx₁
  have hC : 0 < x₁ + 3 := by linarith
  have hD : 0 < 5 * x₁ := by positivity
  have ht1 := mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt (sub_pos.mpr hτ₂)
    (sub_lt_sub_left hτ₁₂ τC))
    (Real.log_pos ((one_lt_div hD).mpr (by linarith [hx₁_mem.2] : 5 * x₁ < x₁ + 3)))
  have hpow_eq : ∀ τ : ℝ, τ < τC → (5 * x₁) ^ (τC / (τC - τ)) / (x₁ + 3) ^ (τ / (τC - τ)) =
      (5 * x₁) * ((5 * x₁) / (x₁ + 3)) ^ (τ / (τC - τ)) := fun τ hτ ↦ by
    rw [show τC / (τC - τ) = 1 + τ / (τC - τ) by field_simp [(sub_pos.mpr hτ).ne']; ring,
      Real.rpow_add hD, Real.rpow_one, Real.div_rpow hD.le hC.le]; ring
  have hexp : τ₁ / (τC - τ₁) < τ₂ / (τC - τ₂) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr (hτ₁₂.trans hτ₂)) (sub_pos.mpr hτ₂)]
    nlinarith [mul_pos hτC (sub_pos.mpr hτ₁₂)]
  have hpow_lt := Real.rpow_lt_rpow_of_exponent_gt (div_pos hD hC)
    ((div_lt_one hC).mpr (by linarith [hx₁_mem.2])) hexp
  have hfx₁_at_τ₂ : 0 < stationaryFun snowdriftMatrix1 τC τ₂ x₁ := by
    rw [stationaryFun_def, payoffC_snowdriftMatrix1, payoffD_snowdriftMatrix1, hpow_eq τ₂ hτ₂]
    rw [stationaryFun_def, payoffC_snowdriftMatrix1, payoffD_snowdriftMatrix1,
      hpow_eq τ₁ (hτ₁₂.trans hτ₂)] at hfx₁; nlinarith
  by_contra hle; push Not at hle
  linarith [(strictAntiOn_stationaryFun_snowdriftMatrix1_of_gt
    (hτ₁.trans hτ₁₂.le) hτ₂).antitoneOn hx₂ hx₁ hle]

private lemma snowdrift1_strictMono_tauD_of_lt {τC τ₁ τ₂ x₁ x₂ : ℝ}
    (hτC : 0 ≤ τC) (hτ₁ : τC < τ₁) (hτ₁₂ : τ₁ < τ₂) (hx₁ : x₁ ∈ Ioo 0 1) (hx₂ : x₂ ∈ Ioo 0 1)
    (hfx₁ : stationaryFun snowdriftMatrix1 τC τ₁ x₁ = 0)
    (hfx₂ : stationaryFun snowdriftMatrix1 τC τ₂ x₂ = 0) : x₁ < x₂ := by
  have hτ₂ := hτ₁.trans hτ₁₂; have hΔ₁ : 0 < τ₁ - τC := sub_pos.mpr hτ₁
  have hx₁34 := root_stationaryFun_snowdriftMatrix1_mem_Ioo_of_lt hτC hτ₁ hx₁ hfx₁
  have hx₂34 := root_stationaryFun_snowdriftMatrix1_mem_Ioo_of_lt hτC hτ₂ hx₂ hfx₂
  have hC : 0 < x₁ + 3 := by linarith [hx₁.1]
  have hD : 0 < 5 * x₁ := by have := hx₁.1; positivity
  have ht1 := mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt hΔ₁ (sub_lt_sub_right hτ₁₂ τC))
    (Real.log_pos ((one_lt_div hC).mpr (by linarith [hx₁34.1] : x₁ + 3 < 5 * x₁)))
  have hpow_le : ((x₁ + 3) / (5 * x₁)) ^ (τC / (τ₁ - τC)) ≤
      ((x₁ + 3) / (5 * x₁)) ^ (τC / (τ₂ - τC)) := by
    rcases eq_or_lt_of_le hτC with rfl | hτC_pos
    · simp
    · exact (Real.rpow_lt_rpow_of_exponent_gt (div_pos hC hD) ((div_lt_one hD).mpr
        (by linarith [hx₁34.1])) (div_lt_div_of_pos_left hτC_pos hΔ₁
        (sub_lt_sub_right hτ₁₂ τC))).le
  have hF2_neg : stationaryFun snowdriftMatrix1 τC τ₂ x₁ < 0 := by
    rw [stationaryFun_snowdriftMatrix1_lt_eq hτ₂ hx₁.1]
    rw [stationaryFun_snowdriftMatrix1_lt_eq hτ₁ hx₁.1] at hfx₁; nlinarith
  have hreg : τ₂ ≤ 3 / 4 ∨ τ₂ / 4 ≤ τC := by
    by_contra hnot; push Not at hnot
    linarith [stationaryFun_snowdriftMatrix1_neg_of_le_quarter hnot.1 hτC hnot.2.le
      ⟨hx₂.1, hx₂.2.le⟩]
  by_contra hle; push Not at hle
  linarith [(strictMonoOn_stationaryFun_snowdriftMatrix1_lt_Icc hτC hτ₂ hreg).monotoneOn
    ⟨hx₂34.1.le, hx₂34.2.le⟩ ⟨hx₁34.1.le, hx₁34.2.le⟩ hle]

/-- Global strict increase in $\tau_D$ for any fixed $\tau_C \ge 0$ along roots of
`stationaryFun snowdriftMatrix1 τC τD` (line 528). -/
theorem root_stationaryFun_snowdriftMatrix1_strictMono_in_tauD {τC τ₁ τ₂ x₁ x₂ : ℝ}
    (hτC : 0 ≤ τC) (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ < τ₂) (h₁ : τ₁ ≠ τC) (h₂ : τ₂ ≠ τC)
    (hx₁ : x₁ ∈ Ioo 0 1) (hx₂ : x₂ ∈ Ioo 0 1)
    (hfx₁ : stationaryFun snowdriftMatrix1 τC τ₁ x₁ = 0)
    (hfx₂ : stationaryFun snowdriftMatrix1 τC τ₂ x₂ = 0) : x₁ < x₂ := by
  rcases h₁.lt_or_gt with h1lt | h1gt
  · rcases h₂.lt_or_gt with h2lt | h2gt
    · exact snowdrift1_strictMono_tauD_of_gt (hτ₁.trans_lt h1lt) hτ₁ hτ₁₂ h2lt
        hx₁.1 hx₂.1 hfx₁ hfx₂
    · exact (root_stationaryFun_snowdriftMatrix1_mem_Ioo_of_gt hτ₁ h1lt hx₁.1 hfx₁).2.trans
        (root_stationaryFun_snowdriftMatrix1_mem_Ioo_of_lt hτC h2gt hx₂ hfx₂).1
  · exact snowdrift1_strictMono_tauD_of_lt hτC h1gt hτ₁₂ hx₁ hx₂ hfx₁ hfx₂

/-- Global strict increase in $\tau_D$ for any fixed $\tau_C \ge 0$ across all interior stationary
pairs `(IsInteriorStationaryPair ∧ IsStationaryPopEigenvalue)` (including equal delays $\tau_C =
\tau_D$, line 528). -/
theorem interiorStationary_snowdriftMatrix1_strictMono_in_tauD
    {τC τ₁ τ₂ x₁ x₂ μ₁ μ₂ : ℝ} (hτC : 0 ≤ τC) (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ < τ₂)
    (hx₁ : x₁ ∈ Ioo 0 1) (hx₂ : x₂ ∈ Ioo 0 1)
    (hs₁ : IsInteriorStationaryPair snowdriftMatrix1 τC τ₁ x₁ μ₁ ∧
      IsStationaryPopEigenvalue snowdriftMatrix1 τC τ₁ x₁ μ₁)
    (hs₂ : IsInteriorStationaryPair snowdriftMatrix1 τC τ₂ x₂ μ₂ ∧
      IsStationaryPopEigenvalue snowdriftMatrix1 τC τ₂ x₂ μ₂) : x₁ < x₂ := by
  have hC₂ := payoffC_snowdriftMatrix1_pos ⟨hx₂.1.le, hx₂.2.le⟩
  have hD₂ := payoffD_snowdriftMatrix1_pos hx₂
  rcases eq_or_ne τ₁ τC with rfl | h1
  · rw [(isInteriorStationaryPair_snowdriftMatrix1_same_delay_iff τ₁ x₁ μ₁).mp hs₁.1]
    exact (root_stationaryFun_snowdriftMatrix1_mem_Ioo_of_lt hτC hτ₁₂ hx₂
      ((isInteriorStationaryPair_and_isStationaryPopEigenvalue_iff hτ₁₂.ne hC₂ hD₂).mp hs₂).2).1
  · have hF1 := ((isInteriorStationaryPair_and_isStationaryPopEigenvalue_iff h1.symm
      (payoffC_snowdriftMatrix1_pos ⟨hx₁.1.le, hx₁.2.le⟩)
      (payoffD_snowdriftMatrix1_pos hx₁)).mp hs₁).2
    rcases eq_or_ne τ₂ τC with rfl | h2
    · rw [(isInteriorStationaryPair_snowdriftMatrix1_same_delay_iff τ₂ x₂ μ₂).mp hs₂.1]
      exact (root_stationaryFun_snowdriftMatrix1_mem_Ioo_of_gt hτ₁
        (lt_of_le_of_ne hτ₁₂.le h1) hx₁.1 hF1).2
    · exact root_stationaryFun_snowdriftMatrix1_strictMono_in_tauD hτC hτ₁ hτ₁₂ h1 h2 hx₁ hx₂ hF1
        ((isInteriorStationaryPair_and_isStationaryPopEigenvalue_iff h2.symm hC₂ hD₂).mp hs₂).2

/-- For fixed $\tau_D$ and $x > 0$, `stationaryFun snowdriftMatrix1 τC τD x → 1 - 5x` as
$\tau_C \to +\infty$. -/
theorem tendsto_stationaryFun_snowdriftMatrix1_atTop_tauC (τD : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun τC ↦ stationaryFun snowdriftMatrix1 τC τD x) atTop (𝓝 (1 - 5 * x)) := by
  have hx3 : 0 < x + 3 := by linarith
  have h5x : 0 < 5 * x := by positivity
  have hinv : Tendsto (fun τC : ℝ ↦ 1 / (τC - τD)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def, sub_eq_add_neg] using
      tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -τD)))
  have hexpD : Tendsto (fun τC : ℝ ↦ τD / (τC - τD)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
  have hexpC : Tendsto (fun τC : ℝ ↦ τC / (τC - τD)) atTop (𝓝 1) :=
    (by simpa using tendsto_const_nhds.add hexpD :
      Tendsto (fun τC : ℝ ↦ 1 + τD / (τC - τD)) atTop (𝓝 1)).congr'
      ((eventually_gt_atTop τD).mono fun _ h ↦ by field_simp [sub_ne_zero.mpr h.ne']; ring)
  have hrpowC : Tendsto (fun τC ↦ (5 * x) ^ (τC / (τC - τD))) atTop (𝓝 (5 * x)) := by
    simpa [Function.comp_def] using (Real.continuousAt_const_rpow h5x.ne').tendsto.comp hexpC
  have hrpowD : Tendsto (fun τC ↦ (x + 3) ^ (τD / (τC - τD))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuousAt_const_rpow hx3.ne').tendsto.comp hexpD
  refine (by simpa using ((hinv.mul_const (Real.log ((x + 3) / (5 * x)))).add
    tendsto_const_nhds).sub (hrpowC.div hrpowD one_ne_zero) :
    Tendsto (fun τC : ℝ ↦ (1 / (τC - τD)) * Real.log ((x + 3) / (5 * x)) + 1 -
      (5 * x) ^ (τC / (τC - τD)) / (x + 3) ^ (τD / (τC - τD))) atTop
      (𝓝 (1 - 5 * x))).congr fun _ ↦ ?_
  rw [stationaryFun_def, payoffC_snowdriftMatrix1, payoffD_snowdriftMatrix1]

/-- For $\tau_D \ge 0$, positive root selections converge to $1 / 5 = 0.2$ as
$\tau_C \to +\infty$. -/
theorem tendsto_root_stationaryFun_snowdriftMatrix1_atTop_tauC {τD : ℝ} (hτD : 0 ≤ τD)
    {x : ℝ → ℝ}
    (hx : ∀ᶠ τC in atTop, 0 < x τC ∧ stationaryFun snowdriftMatrix1 τC τD (x τC) = 0) :
    Tendsto x atTop (𝓝 (1 / 5)) := by
  refine tendsto_root_of_strictAnti (U := 3 / 4) (by norm_num) (by norm_num)
    ((eventually_gt_atTop τD).mono fun _ ↦ strictAntiOn_stationaryFun_snowdriftMatrix1_of_gt hτD)
    ?_ (fun y hy ↦ (tendsto_stationaryFun_snowdriftMatrix1_atTop_tauC τD
      (by linarith [hy.1])).eventually (eventually_lt_nhds (by linarith [hy.1])))
  filter_upwards [eventually_gt_atTop τD, hx] with τC hτ ⟨hx0, hfx⟩
  exact ⟨hx0, hfx, (root_stationaryFun_snowdriftMatrix1_mem_Ioo_of_gt hτD hτ hx0 hfx).1⟩

/-- Closed form of `stationaryFun snowdriftMatrix1 τC 0 x` for $\tau_C \neq 0$. -/
theorem stationaryFun_snowdriftMatrix1_zero_right {τC : ℝ} (hτC : τC ≠ 0) (x : ℝ) :
    stationaryFun snowdriftMatrix1 τC 0 x =
      (1 / τC) * Real.log ((x + 3) / (5 * x)) + 1 - 5 * x := by
  rw [stationaryFun_def, payoffC_snowdriftMatrix1, payoffD_snowdriftMatrix1, sub_zero,
    div_self hτC, zero_div, Real.rpow_one, Real.rpow_zero, div_one]

/-- For $\tau_C > 0$, `stationaryFun snowdriftMatrix1 τC 0` decreases strictly on $(0, \infty)$. -/
theorem strictAntiOn_stationaryFun_snowdriftMatrix1_zero_right {τC : ℝ} (hτC : 0 < τC) :
    StrictAntiOn (stationaryFun snowdriftMatrix1 τC 0) (Ioi 0) :=
  strictAntiOn_stationaryFun_snowdriftMatrix1_of_gt le_rfl hτC

/-- For $\tau_C > 0$, `stationaryFun snowdriftMatrix1 τC 0` has a unique positive root, in
$(1 / 5, 3 / 4)$. -/
theorem existsUnique_root_stationaryFun_snowdriftMatrix1_zero_right {τC : ℝ} (hτC : 0 < τC) :
    ∃! x : ℝ, x ∈ Ioi 0 ∧ stationaryFun snowdriftMatrix1 τC 0 x = 0 ∧
      x ∈ Ioo (1 / 5) (3 / 4) :=
  existsUnique_root_stationaryFun_snowdriftMatrix1_of_gt le_rfl hτC

/-- For $\tau_D = 0$, as $\tau_C \to 0^+$, positive root selections converge to $3 / 4$. -/
theorem tendsto_root_stationaryFun_snowdriftMatrix1_zero_right_zero {x : ℝ → ℝ}
    (hx : ∀ᶠ τC in 𝓝[>] 0, 0 < x τC ∧ stationaryFun snowdriftMatrix1 τC 0 (x τC) = 0) :
    Tendsto x (𝓝[>] 0) (𝓝 (3 / 4)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · set y : ℝ := max (1 / 5) ((a + 3 / 4) / 2)
    have hy_lt : y < 3 / 4 := max_lt (by norm_num) (by linarith)
    have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hr : 1 < (y + 3) / (5 * y) := (one_lt_div (by positivity)).mpr (by linarith)
    have htend : Tendsto (fun τC : ℝ ↦ τC⁻¹ * Real.log ((y + 3) / (5 * y)) + (1 - 5 * y))
        (𝓝[>] 0) atTop :=
      (tendsto_inv_nhdsGT_zero.atTop_mul_const (Real.log_pos hr)).atTop_add tendsto_const_nhds
    filter_upwards [eventually_mem_nhdsWithin, hx,
      htend.eventually (eventually_gt_atTop 0)] with τC hτ ⟨hx0, _⟩ hfy_pos
    have hfy : 0 < stationaryFun snowdriftMatrix1 τC 0 y := by
      rw [stationaryFun_snowdriftMatrix1_zero_right (mem_Ioi.mp hτ).ne', one_div]; linarith
    have hy_lt_x : y < x τC := by
      by_contra hle; push Not at hle
      linarith [(strictAntiOn_stationaryFun_snowdriftMatrix1_zero_right hτ).antitoneOn
        hx0 hy_pos hle]
    exact lt_trans (lt_of_lt_of_le (by linarith) (le_max_right _ _)) hy_lt_x
  · filter_upwards [eventually_mem_nhdsWithin, hx] with τC hτ ⟨hx0, hfx⟩
    exact lt_trans (root_stationaryFun_snowdriftMatrix1_mem_Ioo_of_gt le_rfl hτ hx0 hfx).2 hb

/-- Critical defection delay $\tau_D^* = \frac{1}{3} \ln\frac{5}{4}$ at $\tau_C = 0$. -/
def snowdrift1CritTauD0 : ℝ := (1 / 3) * Real.log (5 / 4)

/-- Definitional unfolding of `snowdrift1CritTauD0`. -/
theorem snowdrift1CritTauD0_def : snowdrift1CritTauD0 = (1 / 3) * Real.log (5 / 4) := by rfl

/-- Positivity of `snowdrift1CritTauD0`. -/
theorem snowdrift1CritTauD0_pos : 0 < snowdrift1CritTauD0 :=
  mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- Evaluation `stationaryFun snowdriftMatrix1 0 τD 1 = (1 / τD) * Real.log (5 / 4) - 3`. -/
theorem stationaryFun_snowdriftMatrix1_zero_left_one {τD : ℝ} (hτD : τD ≠ 0) :
    stationaryFun snowdriftMatrix1 0 τD 1 = (1 / τD) * Real.log (5 / 4) - 3 := by
  rw [stationaryFun_def, payoffC_snowdriftMatrix1, payoffD_snowdriftMatrix1,
    show ((1 : ℝ) + 3) / (5 * 1) = (5 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv,
    show (0 : ℝ) / (0 - τD) = 0 by simp,
    show τD / (0 - τD) = -1 by rw [zero_sub, div_neg, div_self hτD],
    Real.rpow_zero, show ((1 : ℝ) + 3) ^ (-1 : ℝ) = 1 / 4 by norm_num [Real.rpow_neg_one]]
  ring

/-- For $\tau_D > 0$, `stationaryFun snowdriftMatrix1 0 τD 1 = 0` iff
$\tau_D = \mathrm{snowdrift1CritTauD0}$. -/
theorem stationaryFun_snowdriftMatrix1_zero_left_one_eq_zero_iff {τD : ℝ} (hτD : 0 < τD) :
    stationaryFun snowdriftMatrix1 0 τD 1 = 0 ↔ τD = snowdrift1CritTauD0 := by
  rw [stationaryFun_snowdriftMatrix1_zero_left_one hτD.ne', snowdrift1CritTauD0_def,
    sub_eq_zero, one_div, inv_mul_eq_iff_eq_mul₀ hτD.ne']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $\tau_D > 0$, `stationaryFun snowdriftMatrix1 0 τD 1 < 0` iff
$\mathrm{snowdrift1CritTauD0} < \tau_D$. -/
theorem stationaryFun_snowdriftMatrix1_zero_left_one_lt_zero_iff {τD : ℝ} (hτD : 0 < τD) :
    stationaryFun snowdriftMatrix1 0 τD 1 < 0 ↔ snowdrift1CritTauD0 < τD := by
  rw [stationaryFun_snowdriftMatrix1_zero_left_one hτD.ne', snowdrift1CritTauD0_def,
    sub_lt_zero, one_div, inv_mul_lt_iff₀ hτD]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $0 < \tau_D \le \mathrm{snowdrift1CritTauD0}$ and any $\tau_C \in (0, \tau_D)$, a unique
interior stationary root exists in $(0, 1)$. -/
theorem existsUnique_interior_root_stationaryFun_snowdriftMatrix1_of_le_critTauD0
    {τC τD : ℝ} (hτC : 0 < τC) (hτ : τC < τD) (hτD : τD ≤ snowdrift1CritTauD0) :
    ∃! x : ℝ, x ∈ Ioo 0 1 ∧ stationaryFun snowdriftMatrix1 τC τD x = 0 := by
  have hτD0 : 0 < τD := hτC.trans hτ
  have hF0_nonneg : 0 ≤ stationaryFun snowdriftMatrix1 0 τD 1 :=
    not_lt.mp ((stationaryFun_snowdriftMatrix1_zero_left_one_lt_zero_iff hτD0).not.mpr
      (not_lt.mpr hτD))
  have hlt := (strictMonoOn_tauC_stationaryFun_snowdriftMatrix1_of_gt hτD0
    (by norm_num : (3 / 4 : ℝ) < 1)) hτD0 hτ hτC
  dsimp only at hlt
  exact (existsUnique_interior_root_stationaryFun_snowdriftMatrix1_of_lt_iff hτC.le hτ).mpr
    (hF0_nonneg.trans_lt hlt)

/-- For $\tau_D > \mathrm{snowdrift1CritTauD0}$, unique existence of $\tau_C^*(\tau_D) \in
(0, \tau_D)$ solving $F(\tau_C, \tau_D, 1) = 0$ (lines 391–393). -/
theorem existsUnique_snowdrift1CritTauC {τD : ℝ} (hτD : snowdrift1CritTauD0 < τD) :
    ∃! τC : ℝ, τC ∈ Ioo 0 τD ∧ stationaryFun snowdriftMatrix1 τC τD 1 = 0 := by
  have hτD0 : 0 < τD := snowdrift1CritTauD0_pos.trans hτD
  have hF0 : stationaryFun snowdriftMatrix1 0 τD 1 < 0 :=
    (stationaryFun_snowdriftMatrix1_zero_left_one_lt_zero_iff hτD0).mpr hτD
  set δ : ℝ := min (τD / 2) (Real.log (5 / 4) / 4) / 2
  have hlog : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  have hδ0 : 0 < δ := by positivity
  have hδ_le_τD : δ ≤ τD / 4 := by
    have h := min_le_left (τD / 2) (Real.log (5 / 4) / 4)
    dsimp [δ]; linarith
  have hδ_lt_τD : δ < τD := by linarith
  have hδ_le_log : δ ≤ Real.log (5 / 4) / 8 := by
    have h := min_le_right (τD / 2) (Real.log (5 / 4) / 4)
    dsimp [δ]; linarith
  set τhi : ℝ := τD - δ
  have hτhi_pos : 0 < τhi := sub_pos.mpr hδ_lt_τD
  have hτhi_lt : τhi < τD := sub_lt_self τD hδ0
  have hF_hi : 0 < stationaryFun snowdriftMatrix1 τhi τD 1 := by
    rw [stationaryFun_snowdriftMatrix1_lt_eq hτhi_lt one_pos]
    have hΔ : τD - τhi = δ := by simp [τhi]
    have hterm1 : 8 ≤ (1 / (τD - τhi)) * Real.log ((5 * (1 : ℝ)) / (1 + 3)) := by
      rw [hΔ, show (5 * (1 : ℝ)) / (1 + 3) = 5 / 4 by norm_num, one_div_mul_eq_div,
        le_div_iff₀ hδ0]
      linarith
    have hpow : ((1 + 3 : ℝ) / (5 * 1)) ^ (τhi / (τD - τhi)) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (div_nonneg hτhi_pos.le (sub_pos.mpr hτhi_lt).le)
    linarith
  have hcont := continuousOn_snowdrift1_one_tauC (τD := τD) (a := 0) (b := τhi) hτhi_lt
  obtain ⟨τC, hτC, hF⟩ := intermediate_value_Ioo hτhi_pos.le hcont ⟨hF0, hF_hi⟩
  exact ⟨τC, ⟨⟨hτC.1, hτC.2.trans hτhi_lt⟩, hF⟩, fun y ⟨hy, hFy⟩ ↦
    (strictMonoOn_tauC_stationaryFun_snowdriftMatrix1_of_gt hτD0
      (by norm_num : (3 / 4 : ℝ) < 1)).injOn hy.2 (hτC.2.trans hτhi_lt) (hFy.trans hF.symm)⟩

/-- Critical cooperation delay $\tau_C^*(\tau_D)$ for $\tau_D > \mathrm{snowdrift1CritTauD0}$
(0 otherwise). -/
def snowdrift1CritTauC (τD : ℝ) : ℝ :=
  if h : snowdrift1CritTauD0 < τD then (existsUnique_snowdrift1CritTauC h).choose else 0

/-- Interval membership `snowdrift1CritTauC τD ∈ Ioo 0 τD` when
$\mathrm{snowdrift1CritTauD0} < \tau_D$. -/
theorem snowdrift1CritTauC_mem_Ioo {τD : ℝ} (hτD : snowdrift1CritTauD0 < τD) :
    snowdrift1CritTauC τD ∈ Ioo 0 τD := by
  simp only [snowdrift1CritTauC, hτD, ↓reduceDIte]
  exact (existsUnique_snowdrift1CritTauC hτD).choose_spec.1.1

/-- Defining equation `stationaryFun snowdriftMatrix1 (snowdrift1CritTauC τD) τD 1 = 0` when
$\mathrm{snowdrift1CritTauD0} < \tau_D$. -/
theorem stationaryFun_snowdriftMatrix1_critTauC_one {τD : ℝ} (hτD : snowdrift1CritTauD0 < τD) :
    stationaryFun snowdriftMatrix1 (snowdrift1CritTauC τD) τD 1 = 0 := by
  simp only [snowdrift1CritTauC, hτD, ↓reduceDIte]
  exact (existsUnique_snowdrift1CritTauC hτD).choose_spec.1.2

/-- Specialization `snowdrift1CritTauC 2 = snowdrift1CritTauCAtTwo`. -/
theorem snowdrift1CritTauC_two : snowdrift1CritTauC 2 = snowdrift1CritTauCAtTwo := by
  have hlt : snowdrift1CritTauD0 < 2 := by
    rw [snowdrift1CritTauD0_def]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)]
  exact (existsUnique_snowdrift1CritTauC hlt).unique
    ⟨snowdrift1CritTauC_mem_Ioo hlt, stationaryFun_snowdriftMatrix1_critTauC_one hlt⟩
    ⟨⟨snowdrift1CritTauCAtTwo_pos, snowdrift1CritTauCAtTwo_lt_two⟩,
      stationaryFun_snowdriftMatrix1_critTauCAtTwo_one⟩

/-- Implicit Equation (A.5) relation satisfied by `snowdrift1CritTauC τD` when
$\mathrm{snowdrift1CritTauD0} < \tau_D$ (lines 392–393). -/
theorem snowdrift1CritTauC_eq_implicit {τD : ℝ} (hτD : snowdrift1CritTauD0 < τD) :
    snowdrift1CritTauC τD = -((τD - snowdrift1CritTauC τD) *
      Real.log (Real.log (snowdriftMatrix1 1 0 / snowdriftMatrix1 0 0) /
        (4 * (τD - snowdrift1CritTauC τD)) + 1 / snowdriftMatrix1 0 0)) /
      Real.log (snowdriftMatrix1 1 0 / snowdriftMatrix1 0 0) :=
  (stationaryFun_snowdriftMatrix1_one_eq_zero_iff_tauC (snowdrift1CritTauC_mem_Ioo hτD).2).mp
    (stationaryFun_snowdriftMatrix1_critTauC_one hτD)

/-- For $\tau_D > \mathrm{snowdrift1CritTauD0}$ and $0 \le \tau_C \le \mathrm{snowdrift1CritTauC}\
\tau_D$, `stationaryFun snowdriftMatrix1 τC τD x < 0` on $(0, 1)$ (no interior stationary state,
lines 391–392). -/
theorem stationaryFun_snowdriftMatrix1_neg_of_le_critTauC {τC τD x : ℝ}
    (hτD : snowdrift1CritTauD0 < τD) (hτC0 : 0 ≤ τC) (hτC_le : τC ≤ snowdrift1CritTauC τD)
    (hx : x ∈ Ioo 0 1) : stationaryFun snowdriftMatrix1 τC τD x < 0 := by
  have hτD0 : 0 < τD := snowdrift1CritTauD0_pos.trans hτD
  have hcrit := snowdrift1CritTauC_mem_Ioo hτD
  have hτC_lt : τC < τD := hτC_le.trans_lt hcrit.2
  rcases le_or_gt x (3 / 4) with hx_le | hx_gt
  · exact (stationaryFun_snowdriftMatrix1_lt_le_neg_two hτC0 hτC_lt ⟨hx.1, hx_le⟩).trans_lt
      (by norm_num)
  · have hτ_mono := (strictMonoOn_tauC_stationaryFun_snowdriftMatrix1_of_gt hτD0 hx_gt).monotoneOn
      hτC_lt hcrit.2 hτC_le
    have hreg : τD ≤ 3 / 4 ∨ τD / 4 ≤ snowdrift1CritTauC τD := by
      by_contra hnot; push Not at hnot
      linarith [stationaryFun_snowdriftMatrix1_neg_of_le_quarter hnot.1 hcrit.1.le hnot.2.le
        ⟨zero_lt_one, le_rfl⟩, stationaryFun_snowdriftMatrix1_critTauC_one hτD]
    have hx_mono := (strictMonoOn_stationaryFun_snowdriftMatrix1_lt_Icc hcrit.1.le hcrit.2 hreg)
      ⟨hx_gt.le, hx.2.le⟩ ⟨by norm_num, le_rfl⟩ hx.2
    rw [stationaryFun_snowdriftMatrix1_critTauC_one hτD] at hx_mono
    exact hτ_mono.trans_lt hx_mono

/-- Exact critical threshold above $\mathrm{snowdrift1CritTauD0}$: for
$\mathrm{snowdrift1CritTauD0} < \tau_D$ and $0 \le \tau_C < \tau_D$, a unique interior stationary
root exists iff $\mathrm{snowdrift1CritTauC}\ \tau_D < \tau_C$ (lines 391–393). -/
theorem existsUnique_interior_root_stationaryFun_snowdriftMatrix1_of_lt_crit_iff
    {τC τD : ℝ} (hτD : snowdrift1CritTauD0 < τD) (hτC : 0 ≤ τC) (hτ : τC < τD) :
    (∃! x : ℝ, x ∈ Ioo 0 1 ∧ stationaryFun snowdriftMatrix1 τC τD x = 0) ↔
      snowdrift1CritTauC τD < τC := by
  have hτD0 : 0 < τD := snowdrift1CritTauD0_pos.trans hτD
  have hcrit := snowdrift1CritTauC_mem_Ioo hτD
  rw [existsUnique_interior_root_stationaryFun_snowdriftMatrix1_of_lt_iff hτC hτ]
  have hmono := strictMonoOn_tauC_stationaryFun_snowdriftMatrix1_of_gt hτD0
    (by norm_num : (3 / 4 : ℝ) < 1)
  have hFcrit := stationaryFun_snowdriftMatrix1_critTauC_one hτD
  constructor
  · intro hpos; by_contra hle; push Not at hle
    linarith [hmono.monotoneOn hτ hcrit.2 hle]
  · intro hgt
    have hlt := hmono hcrit.2 hτ hgt
    dsimp only at hlt; linarith

/-! ### 4. Figure 2 caption / Section III.B erratum disproof and non-vacuity witness -/

/-- Disproof of the Section III.B and Figure 2A caption calling $x^* = 3 / 4$ "unstable":
`strategyProfile (3 / 4)` is the unique ESS, symmetric Nash/replicator equilibrium, globally
asymptotically stable on $(0, 1)$, and Lyapunov stable while $0$ and $1$ are unstable. -/
theorem snowdriftMatrix1_mixedNashFreq_stable_erratum :
    GameTheory.IsEvolutionarilyStableOn (GameTheory.simplexSet (Fin 2))
        (fun y z ↦ dotProduct y (snowdriftMatrix1.mulVec z)) (strategyProfile (3 / 4)) ∧
      (∀ z, GameTheory.IsEvolutionarilyStableOn (GameTheory.simplexSet (Fin 2))
        (fun y w ↦ dotProduct y (snowdriftMatrix1.mulVec w)) z →
        z = strategyProfile (3 / 4)) ∧
      GameTheory.IsNashEquilibriumOn (fun _ ↦ GameTheory.simplexSet (Fin 2))
        (GameTheory.twoPlayerSymmGame (fun y w ↦ dotProduct y (snowdriftMatrix1.mulVec w)))
        (fun _ ↦ strategyProfile (3 / 4)) ∧
      GameTheory.IsReplicatorEquilibrium snowdriftMatrix1 (strategyProfile (3 / 4)) ∧
      (∀ x₀ x, x₀ ∈ Ioo 0 1 → IsNonDelayedReplicatorSol snowdriftMatrix1 x₀ x →
        Tendsto x atTop (𝓝 (3 / 4))) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ (x₀ : ℝ) (x : ℝ → ℝ), |x₀ - 3 / 4| < δ →
        IsNonDelayedReplicatorSol snowdriftMatrix1 x₀ x → ∀ t ≥ 0, |x t - 3 / 4| < ε) ∧
      (∃ ε > 0, ∀ δ > 0, ∃ (x₀ : ℝ) (x : ℝ → ℝ) (t : ℝ), 0 ≤ x₀ ∧ x₀ < δ ∧
        IsNonDelayedReplicatorSol snowdriftMatrix1 x₀ x ∧ 0 ≤ t ∧ ε ≤ |x t - 0|) ∧
      (∃ ε > 0, ∀ δ > 0, ∃ (x₀ : ℝ) (x : ℝ → ℝ) (t : ℝ), x₀ ≤ 1 ∧ 1 - x₀ < δ ∧
        IsNonDelayedReplicatorSol snowdriftMatrix1 x₀ x ∧ 0 ≤ t ∧ ε ≤ |x t - 1|) := by
  have hdb : snowdriftMatrix1 1 1 < snowdriftMatrix1 0 1 := by simp
  have hac : snowdriftMatrix1 0 0 < snowdriftMatrix1 1 0 := by simp; norm_num
  have hm := mixedNashFreq_snowdriftMatrix1
  exact ⟨by simpa [hm] using isEvolutionarilyStableOn_snowdrift_mixedNashFreq hdb hac,
    fun z hz ↦ by simpa [hm] using (isEvolutionarilyStableOn_snowdrift_iff_eq hdb hac z).mp hz,
    by simpa [hm] using isNashEquilibriumOn_snowdrift_mixedNashFreq hdb hac,
    by simpa [hm] using isReplicatorEquilibrium_snowdrift_mixedNashFreq hdb hac,
    fun x₀ x hx₀ hs ↦ by simpa [hm] using hs.tendsto_mixedNashFreq_of_snowdrift hdb hac hx₀,
    by simpa [hm] using lyapunovStable_mixedNashFreq_of_snowdrift hdb hac,
    not_lyapunovStable_zero_of_snowdrift hdb hac, not_lyapunovStable_one_of_snowdrift hdb hac⟩

private lemma witness_pack1 {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hτ : τC ≠ τD) (hC : 0 < payoffC U x) (hD : 0 < payoffD U x)
    (hF : stationaryFun U τC τD x = 0)
    (heig : 0 < (1 / (τC - τD)) * Real.log (payoffC U x / payoffD U x)) :
    ∃ xBar ∈ Ioo (0 : ℝ) 1, stationaryFun U τC τD xBar = 0 ∧
      0 < payoffC U xBar ∧ 0 < payoffD U xBar ∧ 0 < stationaryEigenvalue U τC τD xBar ∧
      IsDelayedReplicatorSol U τC τD (fun _ ↦ xBar)
        (fun t ↦ Real.exp (stationaryEigenvalue U τC τD xBar * t)) (fun _ ↦ xBar)
        (fun t ↦ Real.exp (stationaryEigenvalue U τC τD xBar * t)) := by
  rw [← stationaryEigenvalue_def] at heig
  exact ⟨x, hx, hF, hC, hD, heig, by
    simpa [one_mul] using isDelayedReplicatorSol_stationary (p₀ := 1) hτ hC hD one_ne_zero hF⟩

/-- Standing-hypothesis non-vacuity witness for Example 1 (`snowdriftMatrix1`), inhabiting both
delay orderings $(\tau_C, \tau_D) = (2, 1)$ and $(1 / 20, 1 / 10)$ with interior stationary
states, positive eigenvalues, exact `IsDelayedReplicatorSol` solutions, and `strategyProfile (3 /
4)` ESS. -/
theorem witness_snowdriftExample1_nonvacuous :
    (∃ xBar ∈ Ioo (0 : ℝ) 1, stationaryFun snowdriftMatrix1 2 1 xBar = 0 ∧
      0 < payoffC snowdriftMatrix1 xBar ∧ 0 < payoffD snowdriftMatrix1 xBar ∧
      0 < stationaryEigenvalue snowdriftMatrix1 2 1 xBar ∧
      IsDelayedReplicatorSol snowdriftMatrix1 2 1 (fun _ ↦ xBar)
        (fun t ↦ Real.exp (stationaryEigenvalue snowdriftMatrix1 2 1 xBar * t)) (fun _ ↦ xBar)
        (fun t ↦ Real.exp (stationaryEigenvalue snowdriftMatrix1 2 1 xBar * t))) ∧
    (∃ xBar ∈ Ioo (0 : ℝ) 1, stationaryFun snowdriftMatrix1 (1 / 20) (1 / 10) xBar = 0 ∧
      0 < payoffC snowdriftMatrix1 xBar ∧ 0 < payoffD snowdriftMatrix1 xBar ∧
      0 < stationaryEigenvalue snowdriftMatrix1 (1 / 20) (1 / 10) xBar ∧
      IsDelayedReplicatorSol snowdriftMatrix1 (1 / 20) (1 / 10) (fun _ ↦ xBar)
        (fun t ↦ Real.exp (stationaryEigenvalue snowdriftMatrix1 (1 / 20) (1 / 10) xBar * t))
        (fun _ ↦ xBar)
        (fun t ↦ Real.exp (stationaryEigenvalue snowdriftMatrix1 (1 / 20) (1 / 10) xBar * t))) ∧
    GameTheory.IsEvolutionarilyStableOn (GameTheory.simplexSet (Fin 2))
      (fun y z ↦ dotProduct y (snowdriftMatrix1.mulVec z)) (strategyProfile (3 / 4)) := by
  refine ⟨?_, ?_, snowdriftMatrix1_mixedNashFreq_stable_erratum.1⟩
  · obtain ⟨x, ⟨hxp, hF, hm⟩, _⟩ :=
      existsUnique_root_stationaryFun_snowdriftMatrix1_two_mul_self (τ := 1) one_pos
    have hx : x ∈ Ioo 0 1 := ⟨mem_Ioi.mp hxp, lt_trans hm.2 (by norm_num)⟩
    have hD := payoffD_snowdriftMatrix1_pos hx
    exact witness_pack1 hx (by norm_num) (payoffC_snowdriftMatrix1_pos ⟨hx.1.le, hx.2.le⟩) hD
      (by norm_num at hF; exact hF) (mul_pos (by norm_num) (Real.log_pos ((one_lt_div hD).mpr
        (by rw [payoffC_snowdriftMatrix1, payoffD_snowdriftMatrix1]; linarith [hm.2]))))
  · obtain ⟨x, ⟨hx, hF⟩, _⟩ := (existsUnique_root_stationaryFun_snowdriftMatrix1_self_two_mul_iff
      (τ := 1 / 20) (by norm_num)).mpr (by linarith [snowdrift1TwoMulRightCritTau_mem_Ioo.1])
    have hm := root_stationaryFun_snowdriftMatrix1_self_two_mul_mem_Ioo (τ := 1 / 20)
      (by norm_num) hx hF
    have hC := payoffC_snowdriftMatrix1_pos ⟨hx.1.le, hx.2.le⟩
    have hD := payoffD_snowdriftMatrix1_pos hx
    exact witness_pack1 hx (by norm_num) hC hD (by norm_num at hF; exact hF)
      (mul_pos_of_neg_of_neg (by norm_num) (Real.log_neg (div_pos hC hD) ((div_lt_one hD).mpr
        (by rw [payoffC_snowdriftMatrix1, payoffD_snowdriftMatrix1]; linarith [hm.1]))))

end Papers.arxiv_2102_03823

end

end
