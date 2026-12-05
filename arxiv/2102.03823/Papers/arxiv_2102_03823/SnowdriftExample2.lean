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
public import Papers.arxiv_2102_03823.SnowdriftAppendix

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Snowdrift Example 2 with Strategy-Dependent Time Delays

Formalization of Section III.B, Example 2 ("Snowdrift-type games", lines 411–442, Figure 3) of
Jacek Miȩkisz and Marek Bodnar, *"Evolution of populations with strategy-dependent time delays"*
(`arXiv:2102.03823v1`), covering the second Snowdrift payoff matrix
$U_3 = \begin{pmatrix} 2 & 0.5 \\ 2.95 & 0 \end{pmatrix}$ (`snowdriftMatrix2`).

## Main contents

* **Non-delayed stability (line 421)**: `snowdriftMatrix2_mixedNashFreq_stable` showing
  `strategyProfile (10 / 29)` is the unique ESS, symmetric Nash/replicator equilibrium, and globally
  asymptotically stable on $(0, 1)$, while $0$ and $1$ are unstable.
* **Panel B ($\tau_C = 2\tau, \tau_D = \tau$)**: `snowdrift2AsympFreq ∈ (0.3408, 0.341)`
  (`snowdrift2AsympFreq_mem_Ioo_tight`, `abs_snowdrift2AsympFreq_sub_lt`), unique root in
  `(snowdrift2AsympFreq, 10 / 29)`, tight enclosure `(0.3408, 10 / 29) ⊂ [0.34, 0.345]`,
  strict decrease in $\tau$, $\tau \to +\infty$ convergence to `snowdrift2AsympFreq`, and the
  asymptotic upper bound $\bar x < 0.341$ for $\tau \ge 20$
  (`root_stationaryFun_snowdriftMatrix2_two_mul_self_lt_of_ge`).
* **Panel A ($\tau_C = \tau, \tau_D = 2\tau$) fold bifurcation**: `snowdrift2SolveTau`,
  `snowdrift2CritTauStar ∈ (1, 1.2)`, `snowdrift2FoldTauStarStar ∈ (2.7, 3.6)`
  (`snowdrift2FoldTauStarStar_gt`, `snowdrift2FoldTauStarStar_lt`), unimodality on `[10 / 29, 1]`
  (`stationaryFun_snowdriftMatrix2_self_two_mul_unimodal`), exact interior-root uniqueness at
  both thresholds (`existsUnique_root_stationaryFun_snowdriftMatrix2_self_two_mul_at_crit`,
  `existsUnique_root_stationaryFun_snowdriftMatrix2_self_two_mul_at_fold`), and the three-regime
  root trichotomy (1 root for $0 < \tau < \tau^*$, exact 2 roots for $\tau^* < \tau < \tau^{**}$,
  0 roots for $\tau^{**} < \tau$).
* **Non-vacuity witness**: `witness_snowdriftExample2_nonvacuous`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2102_03823

private lemma continuousOn_snowdrift2 (τC τD : ℝ) :
    ContinuousOn (stationaryFun snowdriftMatrix2 τC τD) (Ioi 0) :=
  continuousOn_stationaryFun_of_pos
    (fun _ hx ↦ by rw [payoffC_snowdriftMatrix2]; linarith [mem_Ioi.mp hx])
    (fun _ hx ↦ by rw [payoffD_snowdriftMatrix2]; linarith [mem_Ioi.mp hx])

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

/-! ### 1. Non-delayed stability (line 421) -/

/-- Non-delayed stability of `snowdriftMatrix2` (line 421): `strategyProfile (10 / 29)` is the
unique ESS, symmetric Nash/replicator equilibrium, globally asymptotically stable on $(0, 1)$, and
Lyapunov stable while $0$ and $1$ are unstable. -/
theorem snowdriftMatrix2_mixedNashFreq_stable :
    GameTheory.IsEvolutionarilyStableOn (GameTheory.simplexSet (Fin 2))
        (fun y z ↦ dotProduct y (snowdriftMatrix2.mulVec z)) (strategyProfile (10 / 29)) ∧
      (∀ z, GameTheory.IsEvolutionarilyStableOn (GameTheory.simplexSet (Fin 2))
        (fun y w ↦ dotProduct y (snowdriftMatrix2.mulVec w)) z →
        z = strategyProfile (10 / 29)) ∧
      GameTheory.IsNashEquilibriumOn (fun _ ↦ GameTheory.simplexSet (Fin 2))
        (GameTheory.twoPlayerSymmGame (fun y w ↦ dotProduct y (snowdriftMatrix2.mulVec w)))
        (fun _ ↦ strategyProfile (10 / 29)) ∧
      GameTheory.IsReplicatorEquilibrium snowdriftMatrix2 (strategyProfile (10 / 29)) ∧
      (∀ x₀ x, x₀ ∈ Ioo 0 1 → IsNonDelayedReplicatorSol snowdriftMatrix2 x₀ x →
        Tendsto x atTop (𝓝 (10 / 29))) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ (x₀ : ℝ) (x : ℝ → ℝ), |x₀ - 10 / 29| < δ →
        IsNonDelayedReplicatorSol snowdriftMatrix2 x₀ x → ∀ t ≥ 0, |x t - 10 / 29| < ε) ∧
      (∃ ε > 0, ∀ δ > 0, ∃ (x₀ : ℝ) (x : ℝ → ℝ) (t : ℝ), 0 ≤ x₀ ∧ x₀ < δ ∧
        IsNonDelayedReplicatorSol snowdriftMatrix2 x₀ x ∧ 0 ≤ t ∧ ε ≤ |x t - 0|) ∧
      (∃ ε > 0, ∀ δ > 0, ∃ (x₀ : ℝ) (x : ℝ → ℝ) (t : ℝ), x₀ ≤ 1 ∧ 1 - x₀ < δ ∧
        IsNonDelayedReplicatorSol snowdriftMatrix2 x₀ x ∧ 0 ≤ t ∧ ε ≤ |x t - 1|) := by
  have hdb : snowdriftMatrix2 1 1 < snowdriftMatrix2 0 1 := by simp
  have hac : snowdriftMatrix2 0 0 < snowdriftMatrix2 1 0 := by simp; norm_num
  have hm := mixedNashFreq_snowdriftMatrix2
  exact ⟨by simpa [hm] using isEvolutionarilyStableOn_snowdrift_mixedNashFreq hdb hac,
    fun z hz ↦ by simpa [hm] using (isEvolutionarilyStableOn_snowdrift_iff_eq hdb hac z).mp hz,
    by simpa [hm] using isNashEquilibriumOn_snowdrift_mixedNashFreq hdb hac,
    by simpa [hm] using isReplicatorEquilibrium_snowdrift_mixedNashFreq hdb hac,
    fun x₀ x hx₀ hs ↦ by simpa [hm] using hs.tendsto_mixedNashFreq_of_snowdrift hdb hac hx₀,
    by simpa [hm] using lyapunovStable_mixedNashFreq_of_snowdrift hdb hac,
    not_lyapunovStable_zero_of_snowdrift hdb hac, not_lyapunovStable_one_of_snowdrift hdb hac⟩

/-! ### 2. Panel B ($\tau_C = 2\tau, \tau_D = \tau$) and tight bounds -/

/-- Mixed Nash frequency $x^* = 10 / 29$ of `snowdriftMatrix2` lies in $(0.344, 0.345)$. -/
theorem mixedNashFreq_snowdriftMatrix2_mem_Ioo :
    mixedNashFreq snowdriftMatrix2 ∈ Ioo (344 / 1000) (345 / 1000) := by
  rw [mixedNashFreq_snowdriftMatrix2, mem_Ioo]; norm_num

/-- Closed-form `stationaryFun snowdriftMatrix2 (2 * τ) τ x` for $\tau \neq 0$. -/
theorem stationaryFun_snowdriftMatrix2_two_mul_self {τ : ℝ} (hτ : τ ≠ 0) (x : ℝ) :
    stationaryFun snowdriftMatrix2 (2 * τ) τ x =
      (1 / τ) * Real.log (((3 / 2) * x + 1 / 2) / ((59 / 20) * x)) + 1 -
        ((59 / 20) * x) ^ 2 / ((3 / 2) * x + 1 / 2) := by
  rw [stationaryFun_def, payoffC_snowdriftMatrix2, payoffD_snowdriftMatrix2,
    show 2 * τ - τ = τ by ring, mul_div_cancel_right₀ 2 hτ, div_self hτ,
    Real.rpow_two, Real.rpow_one]

/-- `stationaryFun snowdriftMatrix2 (2 * τ) τ` is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_stationaryFun_snowdriftMatrix2_two_mul_self {τ : ℝ} (hτ : 0 < τ) :
    StrictAntiOn (stationaryFun snowdriftMatrix2 (2 * τ) τ) (Ioi 0) := by
  intro x hx y hy hxy; rw [mem_Ioi] at hx hy
  rw [stationaryFun_snowdriftMatrix2_two_mul_self hτ.ne',
    stationaryFun_snowdriftMatrix2_two_mul_self hτ.ne']
  have hfrac : ((3 / 2) * y + 1 / 2) / ((59 / 20) * y) <
      ((3 / 2) * x + 1 / 2) / ((59 / 20) * x) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have ht1 := mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) hfrac) (one_div_pos.mpr hτ)
  have ht2 : ((59 / 20) * x) ^ 2 / ((3 / 2) * x + 1 / 2) <
      ((59 / 20) * y) ^ 2 / ((3 / 2) * y + 1 / 2) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos (mul_pos (by positivity : 0 < (59 / 20 : ℝ) ^ 2) (sub_pos.mpr hxy))
      (by positivity : 0 < (3 / 2) * x * y + (1 / 2) * (x + y))]
  linarith

/-- Asymptotic interior frequency for Example 2 along $\tau_C = 2\tau, \tau_D = \tau$, the
positive root of $(2.95 x)^2 - 1.5 x - 0.5 = 0$. -/
def snowdrift2AsympFreq : ℝ :=
  (3 / 2 + Real.sqrt ((3 / 2) ^ 2 + 2 * (59 / 20) ^ 2)) / (2 * (59 / 20) ^ 2)

/-- Definitional unfolding of `snowdrift2AsympFreq`. -/
theorem snowdrift2AsympFreq_def : snowdrift2AsympFreq =
    (3 / 2 + Real.sqrt ((3 / 2) ^ 2 + 2 * (59 / 20) ^ 2)) / (2 * (59 / 20) ^ 2) := by rfl

/-- Tight rational enclosure `snowdrift2AsympFreq ∈ (0.3408, 0.341)`. -/
theorem snowdrift2AsympFreq_mem_Ioo_tight :
    snowdrift2AsympFreq ∈ Ioo (3408 / 10000) (341 / 1000) := by
  obtain ⟨h1, h2⟩ := sqrt_bounds (a := 4433 / 1000) (b := 4434 / 1000) (c := 7862 / 400)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [snowdrift2AsympFreq_def, mem_Ioo,
    show ((3 / 2 : ℝ) ^ 2 + 2 * (59 / 20) ^ 2) = 7862 / 400 by norm_num,
    show (2 * (59 / 20 : ℝ) ^ 2) = 3481 / 200 by norm_num]
  constructor <;> linarith

/-- Rational enclosure `snowdrift2AsympFreq ∈ (0.340, 0.342)`. -/
theorem snowdrift2AsympFreq_mem_Ioo : snowdrift2AsympFreq ∈ Ioo (340 / 1000) (342 / 1000) :=
  ⟨by linarith [snowdrift2AsympFreq_mem_Ioo_tight.1],
    by linarith [snowdrift2AsympFreq_mem_Ioo_tight.2]⟩

/-- Three-decimal rounding accuracy `|snowdrift2AsympFreq - 0.341| < 0.001`. -/
theorem abs_snowdrift2AsympFreq_sub_lt : |snowdrift2AsympFreq - 341 / 1000| < 1 / 1000 :=
  abs_lt.mpr ⟨by linarith [snowdrift2AsympFreq_mem_Ioo_tight.1],
    by linarith [snowdrift2AsympFreq_mem_Ioo_tight.2]⟩

/-- Positivity of `snowdrift2AsympFreq`. -/
theorem snowdrift2AsympFreq_pos : 0 < snowdrift2AsympFreq := by
  linarith [snowdrift2AsympFreq_mem_Ioo.1]

/-- For $x > 0$, $(\frac{59}{20} x)^2 - \frac{3}{2} x - \frac{1}{2} = 0$ iff
$x = \mathrm{snowdrift2AsympFreq}$. -/
theorem snowdrift2_asymp_quad_eq_zero_iff {x : ℝ} (hx : 0 < x) :
    ((59 / 20) * x) ^ 2 - (3 / 2) * x - 1 / 2 = 0 ↔ x = snowdrift2AsympFreq := by
  rw [show ((59 / 20) * x) ^ 2 - (3 / 2) * x - 1 / 2 =
      (59 / 20) ^ 2 * x ^ 2 - (3 / 2) * x - 1 / 2 by ring,
    pos_quad_eq_zero_iff (A := (59 / 20) ^ 2) (B := 3 / 2) (C := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num) hx, snowdrift2AsympFreq_def]
  ring_nf

/-- Quadratic equation $(\frac{59}{20} \cdot \mathrm{snowdrift2AsympFreq})^2 -
\frac{3}{2} \cdot \mathrm{snowdrift2AsympFreq} - \frac{1}{2} = 0$. -/
theorem snowdrift2AsympFreq_quad_eq_zero :
    ((59 / 20) * snowdrift2AsympFreq) ^ 2 - (3 / 2) * snowdrift2AsympFreq - 1 / 2 = 0 :=
  (snowdrift2_asymp_quad_eq_zero_iff snowdrift2AsympFreq_pos).mpr rfl

/-- For $x > 0$, $1 - \frac{(\frac{59}{20} x)^2}{\frac{3}{2} x + \frac{1}{2}} = 0$ iff
$x = \mathrm{snowdrift2AsympFreq}$. -/
theorem snowdrift2_one_sub_div_eq_zero_iff_eq_snowdrift2AsympFreq {x : ℝ} (hx : 0 < x) :
    1 - ((59 / 20) * x) ^ 2 / ((3 / 2) * x + 1 / 2) = 0 ↔ x = snowdrift2AsympFreq := by
  rw [sub_eq_zero, eq_div_iff (show (3 / 2) * x + 1 / 2 ≠ 0 by linarith),
    ← snowdrift2_asymp_quad_eq_zero_iff hx]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For every $\tau > 0$, `0 < stationaryFun snowdriftMatrix2 (2 * τ) τ snowdrift2AsympFreq`. -/
theorem stationaryFun_snowdriftMatrix2_two_mul_self_snowdrift2AsympFreq_pos {τ : ℝ} (hτ : 0 < τ) :
    0 < stationaryFun snowdriftMatrix2 (2 * τ) τ snowdrift2AsympFreq := by
  rw [stationaryFun_snowdriftMatrix2_two_mul_self hτ.ne']
  have hq := (snowdrift2_one_sub_div_eq_zero_iff_eq_snowdrift2AsympFreq
    snowdrift2AsympFreq_pos).mpr rfl
  have hr : 1 < ((3 / 2) * snowdrift2AsympFreq + 1 / 2) / ((59 / 20) * snowdrift2AsympFreq) :=
    (one_lt_div (by linarith [snowdrift2AsympFreq_pos])).mpr
      (by linarith [snowdrift2AsympFreq_mem_Ioo.2])
  linarith [mul_pos (one_div_pos.mpr hτ) (Real.log_pos hr)]

/-- For every $\tau \neq 0$, `stationaryFun snowdriftMatrix2 (2 * τ) τ (10 / 29) = -1 / 58`. -/
theorem stationaryFun_snowdriftMatrix2_two_mul_self_ten_twentyNinths {τ : ℝ} (hτ : τ ≠ 0) :
    stationaryFun snowdriftMatrix2 (2 * τ) τ (10 / 29) = -1 / 58 := by
  rw [stationaryFun_snowdriftMatrix2_two_mul_self hτ,
    show ((3 / 2 : ℝ) * (10 / 29) + 1 / 2) / ((59 / 20) * (10 / 29)) = 1 by norm_num,
    Real.log_one]; norm_num

/-- Continuity of `stationaryFun snowdriftMatrix2 (2 * τ) τ` on $(0, \infty)$. -/
theorem continuousOn_stationaryFun_snowdriftMatrix2_two_mul_self {τ : ℝ} (_hτ : τ ≠ 0) :
    ContinuousOn (stationaryFun snowdriftMatrix2 (2 * τ) τ) (Ioi 0) :=
  continuousOn_snowdrift2 (2 * τ) τ

/-- Unique positive root of `stationaryFun snowdriftMatrix2 (2 * τ) τ`, in
$(\mathrm{snowdrift2AsympFreq}, 10 / 29)$. -/
theorem existsUnique_root_stationaryFun_snowdriftMatrix2_two_mul_self {τ : ℝ} (hτ : 0 < τ) :
    ∃! x : ℝ, x ∈ Ioi 0 ∧ stationaryFun snowdriftMatrix2 (2 * τ) τ x = 0 ∧
      x ∈ Ioo snowdrift2AsympFreq (10 / 29) :=
  existsUnique_root_anti snowdrift2AsympFreq_pos (by linarith [snowdrift2AsympFreq_mem_Ioo.2])
    (continuousOn_snowdrift2 (2 * τ) τ)
    (strictAntiOn_stationaryFun_snowdriftMatrix2_two_mul_self hτ)
    (stationaryFun_snowdriftMatrix2_two_mul_self_snowdrift2AsympFreq_pos hτ)
    (by rw [stationaryFun_snowdriftMatrix2_two_mul_self_ten_twentyNinths hτ.ne']; norm_num)

/-- Any positive root of `stationaryFun snowdriftMatrix2 (2 * τ) τ` lies in
$(\mathrm{snowdrift2AsympFreq}, 10 / 29)$. -/
theorem root_stationaryFun_snowdriftMatrix2_two_mul_self_mem_Ioo {τ x : ℝ} (hτ : 0 < τ)
    (hx : 0 < x) (hfx : stationaryFun snowdriftMatrix2 (2 * τ) τ x = 0) :
    x ∈ Ioo snowdrift2AsympFreq (10 / 29) := by
  obtain ⟨x₀, ⟨hx₀, hfx₀, _⟩, _⟩ :=
    existsUnique_root_stationaryFun_snowdriftMatrix2_two_mul_self hτ
  rwa [(strictAntiOn_stationaryFun_snowdriftMatrix2_two_mul_self hτ).injOn hx hx₀
    (hfx.trans hfx₀.symm)]

/-- Tight Panel B enclosure: positive roots lie in $(0.3408, 10 / 29) \subset [0.34, 0.345]$. -/
theorem root_stationaryFun_snowdriftMatrix2_two_mul_self_mem_Ioo_panelB
    {τ x : ℝ} (hτ : 0 < τ) (hx : 0 < x)
    (hfx : stationaryFun snowdriftMatrix2 (2 * τ) τ x = 0) :
    x ∈ Ioo (3408 / 10000) (10 / 29) ∧ x ∈ Icc (34 / 100) (345 / 1000) := by
  have h1 := root_stationaryFun_snowdriftMatrix2_two_mul_self_mem_Ioo hτ hx hfx
  have h2 := snowdrift2AsympFreq_mem_Ioo_tight
  exact ⟨⟨h2.1.trans h1.1, h1.2⟩, ⟨by linarith [h1.1, h2.1], (h1.2.trans (by norm_num)).le⟩⟩

/-- Asymptotic upper bound for large $\tau$: for all $\tau \ge 20$, the unique positive root
along $\tau_C = 2\tau, \tau_D = \tau$ satisfies $\bar x < 0.341$. -/
theorem root_stationaryFun_snowdriftMatrix2_two_mul_self_lt_of_ge
    {τ x : ℝ} (hτ : 20 ≤ τ) (hx : 0 < x)
    (hfx : stationaryFun snowdriftMatrix2 (2 * τ) τ x = 0) :
    x < 341 / 1000 := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by norm_num) hτ
  have hlog_lt : Real.log (((3 / 2 : ℝ) * (341 / 1000) + 1 / 2) /
      ((59 / 20) * (341 / 1000))) < 6 / 1000 := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < ((3 / 2 : ℝ) * (341 / 1000) + 1 / 2) / ((59 / 20) * (341 / 1000)) by
        norm_num)
    linarith
  have hF_neg : stationaryFun snowdriftMatrix2 (2 * τ) τ (341 / 1000) < 0 := by
    rw [stationaryFun_snowdriftMatrix2_two_mul_self hτ_pos.ne']
    have hinv : 1 / τ ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) hτ
    have hlog_nonneg : 0 ≤ Real.log (((3 / 2 : ℝ) * (341 / 1000) + 1 / 2) /
        ((59 / 20) * (341 / 1000))) := Real.log_nonneg (by norm_num)
    have hterm1 : (1 / τ) * Real.log (((3 / 2 : ℝ) * (341 / 1000) + 1 / 2) /
        ((59 / 20) * (341 / 1000))) < 3 / 10000 := by
      nlinarith
    have hterm2 : (1 : ℝ) - ((59 / 20 : ℝ) * (341 / 1000)) ^ 2 /
        ((3 / 2) * (341 / 1000) + 1 / 2) < -4 / 10000 := by norm_num
    linarith
  by_contra hle; push Not at hle
  linarith [(strictAntiOn_stationaryFun_snowdriftMatrix2_two_mul_self hτ_pos).antitoneOn
    (by norm_num : (0 : ℝ) < 341 / 1000) hx hle]

/-- Positive roots of `stationaryFun snowdriftMatrix2 (2 * τ) τ` decrease strictly in $\tau > 0$. -/
theorem root_stationaryFun_snowdriftMatrix2_strictAnti
    {τ₁ τ₂ x₁ x₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ < τ₂) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hfx₁ : stationaryFun snowdriftMatrix2 (2 * τ₁) τ₁ x₁ = 0)
    (hfx₂ : stationaryFun snowdriftMatrix2 (2 * τ₂) τ₂ x₂ = 0) : x₂ < x₁ := by
  have hτ₂ := hτ₁.trans hτ₁₂
  have hr : 1 < ((3 / 2) * x₁ + 1 / 2) / ((59 / 20) * x₁) := (one_lt_div (by positivity)).mpr
    (by linarith [(root_stationaryFun_snowdriftMatrix2_two_mul_self_mem_Ioo hτ₁ hx₁ hfx₁).2])
  rw [stationaryFun_snowdriftMatrix2_two_mul_self hτ₁.ne'] at hfx₁
  have hneg : stationaryFun snowdriftMatrix2 (2 * τ₂) τ₂ x₁ < 0 := by
    rw [stationaryFun_snowdriftMatrix2_two_mul_self hτ₂.ne']
    exact div_log_add_neg_of_lt hτ₁ hτ₁₂ (Real.log_pos hr) hfx₁
  by_contra hle; push Not at hle
  linarith [(strictAntiOn_stationaryFun_snowdriftMatrix2_two_mul_self hτ₂).antitoneOn hx₁ hx₂ hle]

/-- As $\tau \to +\infty$, positive root selections along $\tau_C = 2\tau, \tau_D = \tau$
converge to `snowdrift2AsympFreq`. -/
theorem tendsto_root_stationaryFun_snowdriftMatrix2_two_mul_self {x : ℝ → ℝ}
    (hx : ∀ᶠ τ in atTop, 0 < x τ ∧ stationaryFun snowdriftMatrix2 (2 * τ) τ (x τ) = 0) :
    Tendsto x atTop (𝓝 snowdrift2AsympFreq) := by
  refine tendsto_root_two_mul_self_log
    (f := fun τ y ↦ stationaryFun snowdriftMatrix2 (2 * τ) τ y) (U := 10 / 29)
    (by linarith [snowdrift2AsympFreq_mem_Ioo.2]) snowdrift2AsympFreq_pos.le
    (fun _ hτ y ↦ stationaryFun_snowdriftMatrix2_two_mul_self hτ y)
    (fun _ h ↦ strictAntiOn_stationaryFun_snowdriftMatrix2_two_mul_self h) ?_ fun y hy ↦ ?_
  · filter_upwards [eventually_gt_atTop 0, hx] with τ hτ ⟨hx0, hfx⟩
    exact ⟨hx0, hfx, (root_stationaryFun_snowdriftMatrix2_two_mul_self_mem_Ioo hτ hx0 hfx).1⟩
  · have hprod : 0 < (y - snowdrift2AsympFreq) *
        ((59 / 20) ^ 2 * (y + snowdrift2AsympFreq) - 3 / 2) :=
      mul_pos (sub_pos.mpr hy.1) (by linarith [hy.1, snowdrift2AsympFreq_mem_Ioo.1])
    rw [lt_div_iff₀ (by linarith [snowdrift2AsympFreq_pos.trans hy.1])]
    linarith [snowdrift2AsympFreq_quad_eq_zero]

/-! ### 3. Panel A ($\tau_C = \tau, \tau_D = 2\tau$) Fold Bifurcation -/

/-- Closed-form `stationaryFun snowdriftMatrix2 τ (2 * τ) x` for $\tau \neq 0, x > 0$. -/
theorem stationaryFun_snowdriftMatrix2_self_two_mul {τ x : ℝ} (hτ : τ ≠ 0) (hx : 0 < x) :
    stationaryFun snowdriftMatrix2 τ (2 * τ) x =
      (1 / τ) * Real.log (((59 / 20) * x) / ((3 / 2) * x + 1 / 2)) + 1 -
        ((3 / 2) * x + 1 / 2) ^ 2 / ((59 / 20) * x) := by
  have hC : 0 < payoffC snowdriftMatrix2 x := by rw [payoffC_snowdriftMatrix2]; linarith
  have hD : 0 < payoffD snowdriftMatrix2 x := by rw [payoffD_snowdriftMatrix2]; positivity
  simpa [payoffC_snowdriftMatrix2, payoffD_snowdriftMatrix2] using
    stationaryFun_self_two_mul_of_pos hτ hC hD

/-- Continuity of `stationaryFun snowdriftMatrix2 τ (2 * τ)` on $(0, \infty)$. -/
theorem continuousOn_stationaryFun_snowdriftMatrix2_self_two_mul (τ : ℝ) :
    ContinuousOn (stationaryFun snowdriftMatrix2 τ (2 * τ)) (Ioi 0) :=
  continuousOn_snowdrift2 τ (2 * τ)

private lemma snowdrift2_denom_pos (x : ℝ) : 0 < ((3 / 2) * x + 1 / 2) ^ 2 - (59 / 20) * x := by
  linarith [sq_nonneg ((3 / 2) * x - 29 / 60),
    show ((3 / 2) * x + 1 / 2) ^ 2 - (59 / 20) * x = ((3 / 2) * x - 29 / 60) ^ 2 + 59 / 3600
      by ring]

/-- For $\tau > 0$ and $x \in (0, 10 / 29]$, `stationaryFun snowdriftMatrix2 τ (2 * τ) x < 0`. -/
theorem stationaryFun_snowdriftMatrix2_self_two_mul_neg_of_mem_Ioc {τ x : ℝ}
    (hτ : 0 < τ) (hx : x ∈ Ioc 0 (10 / 29)) :
    stationaryFun snowdriftMatrix2 τ (2 * τ) x < 0 := by
  have hC : 0 < (3 / 2) * x + 1 / 2 := by linarith [hx.1]
  have hD : 0 < (59 / 20) * x := by have := hx.1; positivity
  rw [stationaryFun_snowdriftMatrix2_self_two_mul hτ.ne' hx.1]
  have ht1 := mul_nonpos_of_nonneg_of_nonpos (one_div_pos.mpr hτ).le
    (Real.log_nonpos (div_pos hD hC).le ((div_le_one hC).mpr (by linarith [hx.2])))
  have hgt : 1 < ((3 / 2) * x + 1 / 2) ^ 2 / ((59 / 20) * x) := by
    rw [one_lt_div hD]; linarith [snowdrift2_denom_pos x]
  linarith

/-- For every $\tau \neq 0$, `stationaryFun snowdriftMatrix2 τ (2 * τ) (10 / 29) = -1 / 58`. -/
theorem stationaryFun_snowdriftMatrix2_self_two_mul_ten_twentyNinths {τ : ℝ} (hτ : τ ≠ 0) :
    stationaryFun snowdriftMatrix2 τ (2 * τ) (10 / 29) = -1 / 58 := by
  rw [stationaryFun_snowdriftMatrix2_self_two_mul hτ (by norm_num),
    show ((59 / 20 : ℝ) * (10 / 29)) / ((3 / 2) * (10 / 29) + 1 / 2) = 1 by norm_num,
    Real.log_one]; norm_num

/-- Delay $\tau(x)$ solving `stationaryFun snowdriftMatrix2 τ (2 * τ) x = 0` for $x > 0$. -/
def snowdrift2SolveTau (x : ℝ) : ℝ :=
  ((59 / 20) * x) * Real.log (((59 / 20) * x) / ((3 / 2) * x + 1 / 2)) /
    (((3 / 2) * x + 1 / 2) ^ 2 - (59 / 20) * x)

/-- Definitional unfolding of `snowdrift2SolveTau`. -/
theorem snowdrift2SolveTau_def (x : ℝ) :
    snowdrift2SolveTau x = ((59 / 20) * x) * Real.log (((59 / 20) * x) / ((3 / 2) * x + 1 / 2)) /
      (((3 / 2) * x + 1 / 2) ^ 2 - (59 / 20) * x) := by rfl

/-- Continuity of `snowdrift2SolveTau` on $(0, \infty)$. -/
theorem continuousOn_snowdrift2SolveTau : ContinuousOn snowdrift2SolveTau (Ioi 0) := by
  have hC : ContinuousOn (fun x : ℝ ↦ (3 / 2) * x + 1 / 2) (Ioi 0) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  have hD : ContinuousOn (fun x : ℝ ↦ (59 / 20) * x) (Ioi 0) :=
    (continuous_const.mul continuous_id).continuousOn
  have hlog := Real.continuousOn_log.comp (hD.div hC (fun x hx ↦ by linarith [mem_Ioi.mp hx]))
    fun x hx ↦ mem_compl_singleton_iff.mpr
      (div_pos (mul_pos (by norm_num) (mem_Ioi.mp hx)) (by linarith [mem_Ioi.mp hx])).ne'
  exact ((hD.mul hlog).div ((hC.pow 2).sub hD) fun x _ ↦ (snowdrift2_denom_pos x).ne').congr
    fun x _ ↦ (snowdrift2SolveTau_def x).symm

/-- Value `snowdrift2SolveTau (10 / 29) = 0`. -/
theorem snowdrift2SolveTau_ten_twentyNinths : snowdrift2SolveTau (10 / 29) = 0 := by
  rw [snowdrift2SolveTau_def,
    show ((59 / 20 : ℝ) * (10 / 29)) / ((3 / 2) * (10 / 29) + 1 / 2) = 1 by norm_num,
    Real.log_one, mul_zero, zero_div]

private lemma stationaryFun_snowdriftMatrix2_self_two_mul_eq_factor {τ x : ℝ}
    (hτ : 0 < τ) (hx : 0 < x) :
    stationaryFun snowdriftMatrix2 τ (2 * τ) x =
      ((((3 / 2) * x + 1 / 2) ^ 2 - (59 / 20) * x) / (((59 / 20) * x) * τ)) *
        (snowdrift2SolveTau x - τ) := by
  rw [stationaryFun_snowdriftMatrix2_self_two_mul hτ.ne' hx, snowdrift2SolveTau_def]
  set A := ((3 / 2) * x + 1 / 2) ^ 2 - (59 / 20) * x; set B := (59 / 20) * x
  have hA : A ≠ 0 := (snowdrift2_denom_pos x).ne'; have hB : B ≠ 0 := by positivity
  rw [show ((3 / 2) * x + 1 / 2) ^ 2 = A + B by simp only [A, B]; ring]
  field_simp [hτ.ne', hA, hB]; ring

/-- For $\tau, x > 0$, `stationaryFun snowdriftMatrix2 τ (2 * τ) x = 0` iff
$\tau = \mathrm{snowdrift2SolveTau}\ x$. -/
theorem stationaryFun_snowdriftMatrix2_self_two_mul_eq_zero_iff {τ x : ℝ}
    (hτ : 0 < τ) (hx : 0 < x) :
    stationaryFun snowdriftMatrix2 τ (2 * τ) x = 0 ↔ τ = snowdrift2SolveTau x := by
  rw [stationaryFun_snowdriftMatrix2_self_two_mul_eq_factor hτ hx, mul_eq_zero,
    or_iff_right (div_pos (snowdrift2_denom_pos x) (mul_pos (mul_pos (by norm_num) hx) hτ)).ne',
    sub_eq_zero, eq_comm]

/-- For $\tau, x > 0$, `0 < stationaryFun snowdriftMatrix2 τ (2 * τ) x` iff
$\tau < \mathrm{snowdrift2SolveTau}\ x$. -/
theorem stationaryFun_snowdriftMatrix2_self_two_mul_pos_iff {τ x : ℝ}
    (hτ : 0 < τ) (hx : 0 < x) :
    0 < stationaryFun snowdriftMatrix2 τ (2 * τ) x ↔ τ < snowdrift2SolveTau x := by
  rw [stationaryFun_snowdriftMatrix2_self_two_mul_eq_factor hτ hx, mul_pos_iff_of_pos_left
    (div_pos (snowdrift2_denom_pos x) (mul_pos (mul_pos (by norm_num) hx) hτ)), sub_pos]

/-- For $\tau, x > 0$, `stationaryFun snowdriftMatrix2 τ (2 * τ) x < 0` iff
$\mathrm{snowdrift2SolveTau}\ x < \tau$. -/
theorem stationaryFun_snowdriftMatrix2_self_two_mul_lt_zero_iff {τ x : ℝ}
    (hτ : 0 < τ) (hx : 0 < x) :
    stationaryFun snowdriftMatrix2 τ (2 * τ) x < 0 ↔ snowdrift2SolveTau x < τ := by
  rw [stationaryFun_snowdriftMatrix2_self_two_mul_eq_factor hτ hx]
  have hfac := div_pos (snowdrift2_denom_pos x)
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 59 / 20) hx) hτ)
  exact ⟨fun h ↦ sub_lt_zero.mp (by nlinarith),
    fun h ↦ mul_neg_of_pos_of_neg hfac (sub_lt_zero.mpr h)⟩

/-- Lower threshold $\tau^* = \frac{59}{21} \ln\frac{59}{40} = \mathrm{snowdrift2SolveTau}\ 1$. -/
def snowdrift2CritTauStar : ℝ := (59 / 21) * Real.log (59 / 40)

/-- Definitional unfolding of `snowdrift2CritTauStar`. -/
theorem snowdrift2CritTauStar_def : snowdrift2CritTauStar = (59 / 21) * Real.log (59 / 40) := by rfl

/-- Boundary evaluation `snowdrift2SolveTau 1 = snowdrift2CritTauStar`. -/
theorem snowdrift2SolveTau_one : snowdrift2SolveTau 1 = snowdrift2CritTauStar := by
  rw [snowdrift2SolveTau_def, snowdrift2CritTauStar_def]; norm_num; ring

/-- Rational enclosure `snowdrift2CritTauStar ∈ (1, 1.2)`. -/
theorem snowdrift2CritTauStar_mem_Ioo : snowdrift2CritTauStar ∈ Ioo 1 (12 / 10) := by
  have hz := Real.abs_log_sub_add_sum_range_le (x := (19 / 59 : ℝ)) (by norm_num) 4
  have hlog_eq : Real.log (59 / 40 : ℝ) = -Real.log (1 - 19 / 59) := by
    rw [show (1 - 19 / 59 : ℝ) = (59 / 40 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
  norm_num [Finset.sum_range_succ] at hz; rw [abs_le] at hz
  rw [snowdrift2CritTauStar_def, hlog_eq, mem_Ioo]; constructor <;> linarith [hz.1, hz.2]

/-- Positivity of `snowdrift2CritTauStar`. -/
theorem snowdrift2CritTauStar_pos : 0 < snowdrift2CritTauStar := by
  linarith [snowdrift2CritTauStar_mem_Ioo.1]

/-- Upper fold threshold $\tau^{**} = \sup_{x \in [10/29, 1]} \tau(x)$ along
$\tau_C = \tau, \tau_D = 2\tau$. -/
def snowdrift2FoldTauStarStar : ℝ := sSup (snowdrift2SolveTau '' Icc (10 / 29) 1)

/-- Definitional unfolding of `snowdrift2FoldTauStarStar`. -/
theorem snowdrift2FoldTauStarStar_def :
    snowdrift2FoldTauStarStar = sSup (snowdrift2SolveTau '' Icc (10 / 29) 1) := by rfl

/-- Boundedness from above of `snowdrift2SolveTau '' Icc (10 / 29) 1`. -/
theorem bddAbove_snowdrift2SolveTau_image : BddAbove (snowdrift2SolveTau '' Icc (10 / 29) 1) :=
  (isCompact_Icc.image_of_continuousOn (continuousOn_snowdrift2SolveTau.mono
    (fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx.1))).bddAbove

/-- Evaluation `snowdrift2SolveTau (1 / 2) = (118 / 7) * Real.log (59 / 50)`. -/
theorem snowdrift2SolveTau_half : snowdrift2SolveTau (1 / 2) = (118 / 7) * Real.log (59 / 50) := by
  rw [snowdrift2SolveTau_def]; norm_num; ring

/-- Lower bound `27 / 10 < snowdrift2FoldTauStarStar`. -/
theorem snowdrift2FoldTauStarStar_gt : 27 / 10 < snowdrift2FoldTauStarStar := by
  have hz := Real.abs_log_sub_add_sum_range_le (x := (9 / 59 : ℝ)) (by norm_num) 3
  have hlog_eq : Real.log (59 / 50 : ℝ) = -Real.log (1 - 9 / 59) := by
    rw [show (1 - 9 / 59 : ℝ) = (59 / 50 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
  norm_num [Finset.sum_range_succ] at hz; rw [abs_le] at hz
  have hhalf_gt : (27 / 10 : ℝ) < snowdrift2SolveTau (1 / 2) := by
    rw [snowdrift2SolveTau_half, hlog_eq]; linarith [hz.2]
  exact hhalf_gt.trans_le (le_csSup bddAbove_snowdrift2SolveTau_image
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩)

/-- Strict separation `snowdrift2CritTauStar < snowdrift2FoldTauStarStar`. -/
theorem snowdrift2CritTauStar_lt_foldTauStarStar :
    snowdrift2CritTauStar < snowdrift2FoldTauStarStar :=
  lt_trans snowdrift2CritTauStar_mem_Ioo.2 (by linarith [snowdrift2FoldTauStarStar_gt])

private def snowdrift2DerivAux (x : ℝ) : ℝ := (3 * x + 1) ^ 2 * (3 * x - 1) / x

private lemma snowdrift2DerivAux_eq {x : ℝ} (hx : x ≠ 0) :
    snowdrift2DerivAux x = 27 * x ^ 2 + 9 * x - 3 - 1 / x := by
  rw [snowdrift2DerivAux]; field_simp [hx]; ring

private lemma continuousOn_snowdrift2DerivAux : ContinuousOn snowdrift2DerivAux (Ioi 0) :=
  (((continuous_const.mul continuous_id).add continuous_const).pow 2 |>.mul
    ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn.div
    continuousOn_id (fun _ hx ↦ (mem_Ioi.mp hx).ne')

private lemma strictMonoOn_snowdrift2DerivAux : StrictMonoOn snowdrift2DerivAux (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) continuousOn_snowdrift2DerivAux fun x hx ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hx
  have hd : HasDerivAt (fun y : ℝ ↦ 27 * y ^ 2 + 9 * y - 3 - 1 / y)
      (54 * x + 9 + 1 / x ^ 2) x := by
    have h1 := ((hasDerivAt_pow 2 x).const_mul (27 : ℝ)).add ((hasDerivAt_id x).const_mul (9 : ℝ))
    convert (h1.sub_const 3).sub (hasDerivAt_inv hx.ne') using 1
    · ext y; simp [one_div]
    · ring
  rw [(hd.congr_of_eventuallyEq
    ((eventually_ne_nhds hx.ne').mono fun _ hy ↦ snowdrift2DerivAux_eq hy)).deriv]
  positivity

private lemma hasDerivAt_stationaryFun_snowdriftMatrix2_self_two_mul {τ x : ℝ}
    (hτ : τ ≠ 0) (hx : 0 < x) :
    HasDerivAt (stationaryFun snowdriftMatrix2 τ (2 * τ))
      ((1 / (τ * x * (3 * x + 1))) * (1 - (5 * τ / 59) * snowdrift2DerivAux x)) x := by
  have hx3 : 0 < (3 : ℝ) * x + 1 := by linarith
  have hC : 0 < payoffC snowdriftMatrix2 x := by rw [payoffC_snowdriftMatrix2]; linarith
  have hD : 0 < payoffD snowdriftMatrix2 x := by rw [payoffD_snowdriftMatrix2]; positivity
  refine (hasDerivAt_stationaryFun (fun h ↦ hτ (by linarith)) hC hD).congr_deriv ?_
  simp only [snowdriftMatrix2_zero_zero, snowdriftMatrix2_one_one, snowdriftMatrix2_zero_one,
    snowdriftMatrix2_one_zero, payoffC_snowdriftMatrix2, payoffD_snowdriftMatrix2]
  have hpow : ((59 / 20) * x / ((3 / 2) * x + 1 / 2)) ^ (2 * τ / (τ - 2 * τ)) =
      ((3 * x + 1) ^ 2 * 100) / (59 ^ 2 * x ^ 2) := by
    rw [show 2 * τ / (τ - 2 * τ) = -2 by
      rw [show τ - 2 * τ = -τ by ring, div_neg, mul_div_cancel_right₀ 2 hτ],
      Real.rpow_neg (div_pos (by positivity) (by linarith)).le, Real.rpow_two, div_pow, inv_div]
    field_simp [hx.ne']; ring
  rw [hpow, snowdrift2DerivAux]; field_simp [hτ, hx.ne', hx3.ne']; ring

/-- Unimodality of `stationaryFun snowdriftMatrix2 τ (2 * τ)` on $[10 / 29, 1]$ ($\tau > 0$). -/
theorem stationaryFun_snowdriftMatrix2_self_two_mul_unimodal {τ : ℝ} (hτ : 0 < τ) :
    (τ ≤ 59 / 160 → StrictMonoOn (stationaryFun snowdriftMatrix2 τ (2 * τ)) (Icc (10 / 29) 1)) ∧
      (59 / 160 < τ → τ < 1682 / 59 → ∃ xc ∈ Ioo (10 / 29) 1,
        StrictMonoOn (stationaryFun snowdriftMatrix2 τ (2 * τ)) (Icc (10 / 29) xc) ∧
        StrictAntiOn (stationaryFun snowdriftMatrix2 τ (2 * τ)) (Icc xc 1)) ∧
      (1682 / 59 ≤ τ →
        StrictAntiOn (stationaryFun snowdriftMatrix2 τ (2 * τ)) (Icc (10 / 29) 1)) := by
  have hsub : Icc (10 / 29 : ℝ) 1 ⊆ Ioi 0 := fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx.1
  have hcont := (continuousOn_snowdrift2 τ (2 * τ)).mono hsub
  have hpos : ∀ {x : ℝ}, 0 < x → snowdrift2DerivAux x < 59 / (5 * τ) →
      0 < deriv (stationaryFun snowdriftMatrix2 τ (2 * τ)) x := fun hx hlt ↦ by
    rw [(hasDerivAt_stationaryFun_snowdriftMatrix2_self_two_mul hτ.ne' hx).deriv]
    exact mul_pos (by positivity)
      (sub_pos.mpr (by linarith [(lt_div_iff₀ (by positivity)).mp hlt]))
  have hneg : ∀ {x : ℝ}, 0 < x → 59 / (5 * τ) < snowdrift2DerivAux x →
      deriv (stationaryFun snowdriftMatrix2 τ (2 * τ)) x < 0 := fun hx hlt ↦ by
    rw [(hasDerivAt_stationaryFun_snowdriftMatrix2_self_two_mul hτ.ne' hx).deriv]
    exact mul_neg_of_pos_of_neg (by positivity)
      (sub_lt_zero.mpr (by linarith [(div_lt_iff₀ (by positivity)).mp hlt]))
  have ha : snowdrift2DerivAux (10 / 29) = 3481 / 8410 := by rw [snowdrift2DerivAux]; norm_num
  have hb : snowdrift2DerivAux 1 = 32 := by rw [snowdrift2DerivAux]; norm_num
  refine ⟨fun hτ_le ↦ strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun x hx ↦ ?_,
    fun hτ_lo hτ_hi ↦ ?_,
    fun hτ_ge ↦ strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont fun x hx ↦ ?_⟩
  · rw [interior_Icc] at hx
    have hlt := strictMonoOn_snowdrift2DerivAux (lt_trans (by norm_num) hx.1) one_pos hx.2
    have hbd : 32 ≤ 59 / (5 * τ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact hpos (lt_trans (by norm_num) hx.1) (by linarith [hb, hlt, hbd])
  · set g : ℝ → ℝ := fun x ↦ 59 / (5 * τ) - snowdrift2DerivAux x
    have hg_cont : ContinuousOn g (Icc (10 / 29) 1) :=
      continuousOn_const.sub (continuousOn_snowdrift2DerivAux.mono hsub)
    obtain ⟨xc, hxc, hgxc⟩ := intermediate_value_Ioo' (by norm_num : (10 / 29 : ℝ) ≤ 1) hg_cont
      ⟨by dsimp [g]; rw [hb, sub_neg, div_lt_iff₀ (by positivity)]; linarith,
        by dsimp [g]; rw [ha, sub_pos, lt_div_iff₀ (by positivity)]; linarith⟩
    have hxc_val : snowdrift2DerivAux xc = 59 / (5 * τ) := by dsimp [g] at hgxc; linarith
    refine ⟨xc, hxc,
      strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcont.mono (Icc_subset_Icc_right hxc.2.le))
        fun x hx ↦ ?_,
      strictAntiOn_of_deriv_neg (convex_Icc _ _) (hcont.mono (Icc_subset_Icc_left hxc.1.le))
        fun x hx ↦ ?_⟩
    · rw [interior_Icc] at hx; have hx0 : 0 < x := lt_trans (by norm_num) hx.1
      have hsm := strictMonoOn_snowdrift2DerivAux hx0 (lt_trans (by norm_num) hxc.1) hx.2
      exact hpos hx0 (by linarith [hsm, hxc_val])
    · rw [interior_Icc] at hx; have hx0 : 0 < x := lt_trans (lt_trans (by norm_num) hxc.1) hx.1
      have hsm := strictMonoOn_snowdrift2DerivAux (lt_trans (by norm_num) hxc.1) hx0 hx.1
      exact hneg hx0 (by linarith [hsm, hxc_val])
  · rw [interior_Icc] at hx; have hx0 : 0 < x := lt_trans (by norm_num) hx.1
    have hbd : 59 / (5 * τ) ≤ 3481 / 8410 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hsm := strictMonoOn_snowdrift2DerivAux (by norm_num : (0 : ℝ) < 10 / 29) hx0 hx.1
    exact hneg hx0 (by linarith [ha, hsm, hbd])

private lemma exists_isMaxOn_snowdrift2SolveTau :
    ∃ xm ∈ Icc (10 / 29 : ℝ) 1, snowdrift2FoldTauStarStar = snowdrift2SolveTau xm := by
  obtain ⟨xm, hxm, hmax⟩ := (isCompact_Icc (a := (10 / 29 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨1, by norm_num, le_rfl⟩
    (continuousOn_snowdrift2SolveTau.mono (fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx.1))
  refine ⟨xm, hxm, le_antisymm ?_ ?_⟩
  · exact csSup_le ⟨snowdrift2SolveTau xm, xm, hxm, rfl⟩
      (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy)
  · exact le_csSup bddAbove_snowdrift2SolveTau_image ⟨xm, hxm, rfl⟩

/-- Explicit upper bound `snowdrift2FoldTauStarStar < 36 / 10` (`3.6`). -/
theorem snowdrift2FoldTauStarStar_lt : snowdrift2FoldTauStarStar < 36 / 10 := by
  have hτ : (0 : ℝ) < 36 / 10 := by norm_num
  have hsub : Icc (10 / 29 : ℝ) 1 ⊆ Ioi 0 := fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx.1
  have hcont := (continuousOn_snowdrift2 (36 / 10) (2 * (36 / 10))).mono hsub
  have h_mid : ∀ x ∈ Icc (42 / 100 : ℝ) (43 / 100),
      stationaryFun snowdriftMatrix2 (36 / 10) (2 * (36 / 10)) x < 0 := fun x hx ↦ by
    have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    rw [stationaryFun_snowdriftMatrix2_self_two_mul hτ.ne' hx0]
    have hC : 0 < (3 / 2) * x + 1 / 2 := by linarith
    have hD : 0 < (59 / 20) * x := by positivity
    have hratio : ((59 / 20) * x) / ((3 / 2) * x + 1 / 2) ≤ 2537 / 2290 := by
      rw [div_le_iff₀ hC]; linarith [hx.2]
    have hlog : Real.log (((59 / 20) * x) / ((3 / 2) * x + 1 / 2)) ≤ 247 / 2290 := by
      have h1 := Real.log_le_log (div_pos hD hC) hratio
      have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2537 / 2290)
      linarith
    have hquad : (12769 / 12390 : ℝ) ≤ ((3 / 2) * x + 1 / 2) ^ 2 / ((59 / 20) * x) := by
      rw [le_div_iff₀ hD]
      have hid : ((3 / 2) * x + 1 / 2) ^ 2 - (12769 / 12390) * ((59 / 20) * x) =
          (1 / 4) * (x - 21 / 50) * (9 * x - 50 / 21) := by ring
      have hpos : 0 ≤ (1 / 4 : ℝ) * (x - 21 / 50) * (9 * x - 50 / 21) :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith [hx.1])) (by linarith [hx.1])
      linarith
    linarith
  have hmono : StrictMonoOn (stationaryFun snowdriftMatrix2 (36 / 10) (2 * (36 / 10)))
      (Icc (10 / 29) (42 / 100)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hcont.mono (Icc_subset_Icc_right (by norm_num))) fun x hx ↦ ?_
    rw [interior_Icc] at hx; have hx0 : 0 < x := lt_trans (by norm_num) hx.1
    rw [(hasDerivAt_stationaryFun_snowdriftMatrix2_self_two_mul hτ.ne' hx0).deriv]
    have hlt := strictMonoOn_snowdrift2DerivAux hx0 (by norm_num : (0 : ℝ) < 42 / 100) hx.2
    have h42 : snowdrift2DerivAux (42 / 100) < 59 / (5 * (36 / 10)) := by
      rw [snowdrift2DerivAux]; norm_num
    have hmul := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 5 * (36 / 10))).mp (hlt.trans h42)
    exact mul_pos (by positivity) (sub_pos.mpr (by linarith))
  have hanti : StrictAntiOn (stationaryFun snowdriftMatrix2 (36 / 10) (2 * (36 / 10)))
      (Icc (43 / 100) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hcont.mono (Icc_subset_Icc_left (by norm_num))) fun x hx ↦ ?_
    rw [interior_Icc] at hx; have hx0 : 0 < x := lt_trans (by norm_num) hx.1
    rw [(hasDerivAt_stationaryFun_snowdriftMatrix2_self_two_mul hτ.ne' hx0).deriv]
    have hlt := strictMonoOn_snowdrift2DerivAux (by norm_num : (0 : ℝ) < 43 / 100) hx0 hx.1
    have h43 : 59 / (5 * (36 / 10)) < snowdrift2DerivAux (43 / 100) := by
      rw [snowdrift2DerivAux]; norm_num
    have hmul := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 5 * (36 / 10))).mp (h43.trans hlt)
    exact mul_neg_of_pos_of_neg (by positivity) (sub_lt_zero.mpr (by linarith))
  obtain ⟨xm, hxm, hmax_eq⟩ := exists_isMaxOn_snowdrift2SolveTau
  have hF_neg : stationaryFun snowdriftMatrix2 (36 / 10) (2 * (36 / 10)) xm < 0 := by
    rcases le_total xm (42 / 100) with hx1 | hx1
    · exact (hmono.monotoneOn ⟨hxm.1, hx1⟩ ⟨by norm_num, le_rfl⟩ hx1).trans_lt
        (h_mid _ ⟨le_rfl, by norm_num⟩)
    · rcases le_total xm (43 / 100) with hx2 | hx2
      · exact h_mid xm ⟨hx1, hx2⟩
      · exact (hanti.antitoneOn ⟨le_rfl, by norm_num⟩ ⟨hx2, hxm.2⟩ hx2).trans_lt
          (h_mid _ ⟨by norm_num, le_rfl⟩)
  rw [hmax_eq]
  exact (stationaryFun_snowdriftMatrix2_self_two_mul_lt_zero_iff hτ
    (lt_of_lt_of_le (by norm_num) hxm.1)).mp hF_neg

private lemma snowdrift2_rolle_derivAux {τ y₁ y₂ : ℝ} (hτ : 0 < τ)
    (hy₁ : y₁ ∈ Ioo (10 / 29) 1) (hy₁₂ : y₁ < y₂)
    (hF : stationaryFun snowdriftMatrix2 τ (2 * τ) y₁ =
      stationaryFun snowdriftMatrix2 τ (2 * τ) y₂) :
    ∃ s ∈ Ioo y₁ y₂, snowdrift2DerivAux s = 59 / (5 * τ) := by
  obtain ⟨s, hs, hds⟩ := exists_deriv_eq_zero hy₁₂ ((continuousOn_snowdrift2 τ (2 * τ)).mono
    (fun _ (hz : _ ∈ Icc y₁ y₂) ↦ lt_trans (by norm_num) (hy₁.1.trans_le hz.1))) hF
  have hs0 : 0 < s := lt_trans (by norm_num) (hy₁.1.trans hs.1)
  have hderiv := (hasDerivAt_stationaryFun_snowdriftMatrix2_self_two_mul hτ.ne' hs0).deriv
  rw [hds] at hderiv
  have hzero := (mul_eq_zero.mp hderiv.symm).resolve_left
    (by positivity : 1 / (τ * s * (3 * s + 1)) ≠ 0)
  exact ⟨s, hs, (eq_div_iff (by positivity)).mpr (by linarith)⟩

private lemma snowdrift2_no_three_roots {τ a b c : ℝ} (hτ : 0 < τ)
    (ha : a ∈ Ioo (10 / 29) 1) (hc : c ∈ Ioo (10 / 29) 1) (hab : a < b) (hbc : b < c)
    (hFa : stationaryFun snowdriftMatrix2 τ (2 * τ) a = 0)
    (hFb : stationaryFun snowdriftMatrix2 τ (2 * τ) b = 0)
    (hFc : stationaryFun snowdriftMatrix2 τ (2 * τ) c = 0) : False := by
  obtain ⟨s₁, hs₁, _⟩ := snowdrift2_rolle_derivAux hτ ha hab (hFa.trans hFb.symm)
  obtain ⟨s₂, hs₂, _⟩ := snowdrift2_rolle_derivAux hτ ⟨ha.1.trans hab, hbc.trans hc.2⟩ hbc
    (hFb.trans hFc.symm)
  linarith [strictMonoOn_snowdrift2DerivAux (lt_trans (by norm_num) (ha.1.trans hs₁.1))
    (lt_trans (by norm_num) (ha.1.trans (hab.trans hs₂.1))) (hs₁.2.trans hs₂.1)]

/-- **Example 2 Panel A Trichotomy, Regime 1 ($0 < \tau < \tau^*$)**: unique root in $(0, 1)$. -/
theorem existsUnique_root_stationaryFun_snowdriftMatrix2_self_two_mul_of_lt {τ : ℝ}
    (hτ0 : 0 < τ) (hτ_lt : τ < snowdrift2CritTauStar) :
    ∃! x : ℝ, x ∈ Ioo 0 1 ∧ stationaryFun snowdriftMatrix2 τ (2 * τ) x = 0 := by
  have hfa : stationaryFun snowdriftMatrix2 τ (2 * τ) (10 / 29) < 0 := by
    rw [stationaryFun_snowdriftMatrix2_self_two_mul_ten_twentyNinths hτ0.ne']; norm_num
  have hfb : 0 < stationaryFun snowdriftMatrix2 τ (2 * τ) 1 := by
    rwa [stationaryFun_snowdriftMatrix2_self_two_mul_pos_iff hτ0 one_pos, snowdrift2SolveTau_one]
  obtain ⟨x, hxIoo, hfx⟩ := intermediate_value_Ioo (by norm_num : (10 / 29 : ℝ) ≤ 1)
    ((continuousOn_snowdrift2 τ (2 * τ)).mono
      (fun _ (hx : _ ∈ Icc (10 / 29 : ℝ) 1) ↦ lt_of_lt_of_le (by norm_num) hx.1)) ⟨hfa, hfb⟩
  have huni := stationaryFun_snowdriftMatrix2_self_two_mul_unimodal hτ0
  have hgt : ∀ z ∈ Ioo 0 1, stationaryFun snowdriftMatrix2 τ (2 * τ) z = 0 → 10 / 29 < z :=
    fun z hz hF ↦ Classical.byContradiction fun hle ↦
      (stationaryFun_snowdriftMatrix2_self_two_mul_neg_of_mem_Ioc hτ0
        ⟨hz.1, not_lt.mp hle⟩).ne hF
  refine ⟨x, ⟨⟨lt_trans (by norm_num) hxIoo.1, hxIoo.2⟩, hfx⟩, fun y ⟨hy, hfy⟩ ↦ ?_⟩
  rcases le_or_gt τ (59 / 160) with hle | hgtτ
  · exact (huni.1 hle).injOn ⟨(hgt y hy hfy).le, hy.2.le⟩ ⟨hxIoo.1.le, hxIoo.2.le⟩
      (hfy.trans hfx.symm)
  · obtain ⟨xc, hxc, hmono, hanti⟩ := huni.2.1 hgtτ
      (hτ_lt.trans (snowdrift2CritTauStar_mem_Ioo.2.trans (by norm_num)))
    have hxc_le : ∀ z ∈ Ioo 0 1, stationaryFun snowdriftMatrix2 τ (2 * τ) z = 0 → z ≤ xc :=
      fun z hz hF ↦ Classical.byContradiction fun h ↦ by
        have := hanti.antitoneOn ⟨(not_le.mp h).le, hz.2.le⟩ ⟨hxc.2.le, le_rfl⟩ hz.2.le
        linarith
    exact hmono.injOn ⟨(hgt y hy hfy).le, hxc_le y hy hfy⟩
      ⟨hxIoo.1.le, hxc_le x ⟨lt_trans (by norm_num) hxIoo.1, hxIoo.2⟩ hfx⟩
      (hfy.trans hfx.symm)

/-- **Example 2 Panel A threshold ($\tau = \tau^*$)**: `1` is a boundary root of
`stationaryFun snowdriftMatrix2 snowdrift2CritTauStar (2 * snowdrift2CritTauStar)` and there is a
unique interior root in `(0, 1)`. -/
theorem existsUnique_root_stationaryFun_snowdriftMatrix2_self_two_mul_at_crit :
    stationaryFun snowdriftMatrix2 snowdrift2CritTauStar (2 * snowdrift2CritTauStar) 1 = 0 ∧
      ∃! x : ℝ, x ∈ Ioo 0 1 ∧
        stationaryFun snowdriftMatrix2 snowdrift2CritTauStar (2 * snowdrift2CritTauStar) x = 0 := by
  have hτ0 : 0 < snowdrift2CritTauStar := snowdrift2CritTauStar_pos
  have hF1 :
      stationaryFun snowdriftMatrix2 snowdrift2CritTauStar (2 * snowdrift2CritTauStar) 1 = 0 :=
    (stationaryFun_snowdriftMatrix2_self_two_mul_eq_zero_iff hτ0 one_pos).mpr
      snowdrift2SolveTau_one.symm
  refine ⟨hF1, ?_⟩
  obtain ⟨xc, hxc, hmono, hanti⟩ :=
    (stationaryFun_snowdriftMatrix2_self_two_mul_unimodal hτ0).2.1
      (by linarith [snowdrift2CritTauStar_mem_Ioo.1])
      (snowdrift2CritTauStar_mem_Ioo.2.trans (by norm_num))
  have hF_a : stationaryFun snowdriftMatrix2 snowdrift2CritTauStar
      (2 * snowdrift2CritTauStar) (10 / 29) < 0 := by
    rw [stationaryFun_snowdriftMatrix2_self_two_mul_ten_twentyNinths hτ0.ne']; norm_num
  have hF_xc : 0 < stationaryFun snowdriftMatrix2 snowdrift2CritTauStar
      (2 * snowdrift2CritTauStar) xc := by
    linarith [hanti ⟨le_rfl, hxc.2.le⟩ ⟨hxc.2.le, le_rfl⟩ hxc.2]
  have hcont := (continuousOn_snowdrift2 snowdrift2CritTauStar
    (2 * snowdrift2CritTauStar)).mono
    (fun _ (hx : _ ∈ Icc (10 / 29 : ℝ) xc) ↦ lt_of_lt_of_le (by norm_num) hx.1)
  obtain ⟨x, hx, hFx⟩ := intermediate_value_Ioo hxc.1.le hcont ⟨hF_a, hF_xc⟩
  have hgt : ∀ z ∈ Ioo 0 1, stationaryFun snowdriftMatrix2 snowdrift2CritTauStar
      (2 * snowdrift2CritTauStar) z = 0 → 10 / 29 < z :=
    fun z hz hF ↦ Classical.byContradiction fun hle ↦
      (stationaryFun_snowdriftMatrix2_self_two_mul_neg_of_mem_Ioc hτ0
        ⟨hz.1, not_lt.mp hle⟩).ne hF
  have hle_xc : ∀ z ∈ Ioo 0 1, stationaryFun snowdriftMatrix2 snowdrift2CritTauStar
      (2 * snowdrift2CritTauStar) z = 0 → z ≤ xc :=
    fun z hz hF ↦ Classical.byContradiction fun h ↦ by
      have hlt := hanti ⟨(not_le.mp h).le, hz.2.le⟩ ⟨hxc.2.le, le_rfl⟩ hz.2
      linarith
  exact ⟨x, ⟨⟨lt_trans (by norm_num) hx.1, hx.2.trans hxc.2⟩, hFx⟩, fun y ⟨hy, hFy⟩ ↦
    hmono.injOn ⟨(hgt y hy hFy).le, hle_xc y hy hFy⟩ ⟨hx.1.le, hx.2.le⟩ (hFy.trans hFx.symm)⟩

/-- **Example 2 Panel A Trichotomy, Regime 2 ($\tau^* < \tau < \tau^{**}$)**: exact two roots in
$(10 / 29, 1)$. -/
theorem exists_exact_two_roots_stationaryFun_snowdriftMatrix2_self_two_mul {τ : ℝ}
    (hlo : snowdrift2CritTauStar < τ) (hhi : τ < snowdrift2FoldTauStarStar) :
    ∃ x₁ x₂ : ℝ, x₁ ∈ Ioo (10 / 29) x₂ ∧ x₂ ∈ Ioo x₁ 1 ∧
      stationaryFun snowdriftMatrix2 τ (2 * τ) x₁ = 0 ∧
      stationaryFun snowdriftMatrix2 τ (2 * τ) x₂ = 0 ∧
      ∀ y ∈ Ioo 0 1, stationaryFun snowdriftMatrix2 τ (2 * τ) y = 0 → y = x₁ ∨ y = x₂ := by
  have hτ_pos := snowdrift2CritTauStar_pos.trans hlo
  obtain ⟨_, ⟨xm, hxm_mem, rfl⟩, hxm_gt⟩ := (lt_csSup_iff bddAbove_snowdrift2SolveTau_image
    ⟨snowdrift2SolveTau 1, 1, ⟨by norm_num, le_rfl⟩, rfl⟩).mp hhi
  have hxm_Ioo : xm ∈ Ioo (10 / 29) 1 :=
    ⟨lt_of_le_of_ne hxm_mem.1 fun h ↦ by
        rw [← h, snowdrift2SolveTau_ten_twentyNinths] at hxm_gt; linarith,
      lt_of_le_of_ne hxm_mem.2 fun h ↦ by rw [h, snowdrift2SolveTau_one] at hxm_gt; linarith⟩
  have hF_xm := (stationaryFun_snowdriftMatrix2_self_two_mul_pos_iff hτ_pos
    (lt_trans (by norm_num) hxm_Ioo.1)).mpr hxm_gt
  have hF_a : stationaryFun snowdriftMatrix2 τ (2 * τ) (10 / 29) < 0 := by
    rw [stationaryFun_snowdriftMatrix2_self_two_mul_ten_twentyNinths hτ_pos.ne']; norm_num
  have hF_b : stationaryFun snowdriftMatrix2 τ (2 * τ) 1 < 0 := by
    rwa [stationaryFun_snowdriftMatrix2_self_two_mul_lt_zero_iff hτ_pos one_pos,
      snowdrift2SolveTau_one]
  have hcont := (continuousOn_snowdrift2 τ (2 * τ)).mono
    (fun _ (hx : _ ∈ Icc (10 / 29 : ℝ) 1) ↦ lt_of_lt_of_le (by norm_num) hx.1)
  obtain ⟨x₁, hx₁, hFx₁⟩ := intermediate_value_Ioo hxm_Ioo.1.le
    (hcont.mono (Icc_subset_Icc_right hxm_Ioo.2.le)) ⟨hF_a, hF_xm⟩
  obtain ⟨x₂, hx₂, hFx₂⟩ := intermediate_value_Ioo' hxm_Ioo.2.le
    (hcont.mono (Icc_subset_Icc_left hxm_Ioo.1.le)) ⟨hF_b, hF_xm⟩
  have hx₁_Ioo : x₁ ∈ Ioo (10 / 29) 1 := ⟨hx₁.1, hx₁.2.trans hxm_Ioo.2⟩
  have hx₂_Ioo : x₂ ∈ Ioo (10 / 29) 1 := ⟨hxm_Ioo.1.trans hx₂.1, hx₂.2⟩
  have h12 : x₁ < x₂ := hx₁.2.trans hx₂.1
  refine ⟨x₁, x₂, ⟨hx₁.1, h12⟩, ⟨h12, hx₂.2⟩, hFx₁, hFx₂, fun y hy hFy ↦ ?_⟩
  have hy_gt : 10 / 29 < y := Classical.byContradiction fun hle ↦
    (stationaryFun_snowdriftMatrix2_self_two_mul_neg_of_mem_Ioc hτ_pos
      ⟨hy.1, not_lt.mp hle⟩).ne hFy
  by_contra hne_y; push Not at hne_y
  rcases lt_or_gt_of_ne hne_y.1 with hy1 | h1y
  · exact snowdrift2_no_three_roots hτ_pos ⟨hy_gt, hy.2⟩ hx₂_Ioo hy1 h12 hFy hFx₁ hFx₂
  · rcases lt_or_gt_of_ne hne_y.2 with hy2 | h2y
    · exact snowdrift2_no_three_roots hτ_pos hx₁_Ioo hx₂_Ioo h1y hy2 hFx₁ hFy hFx₂
    · exact snowdrift2_no_three_roots hτ_pos hx₁_Ioo ⟨hy_gt, hy.2⟩ h12 h2y hFx₁ hFx₂ hFy

/-- **Example 2 Panel A Trichotomy, Regime 3 ($\tau^{**} < \tau$)**: $F(x) < 0$ on $(0, 1)$. -/
theorem stationaryFun_snowdriftMatrix2_self_two_mul_neg_of_gt_fold {τ x : ℝ}
    (hτ : snowdrift2FoldTauStarStar < τ) (hx : x ∈ Ioo 0 1) :
    stationaryFun snowdriftMatrix2 τ (2 * τ) x < 0 := by
  have hτ_pos : 0 < τ := lt_trans (lt_trans (by norm_num) snowdrift2FoldTauStarStar_gt) hτ
  rcases le_or_gt x (10 / 29) with hx_le | hx_gt
  · exact stationaryFun_snowdriftMatrix2_self_two_mul_neg_of_mem_Ioc hτ_pos ⟨hx.1, hx_le⟩
  · exact (stationaryFun_snowdriftMatrix2_self_two_mul_lt_zero_iff hτ_pos hx.1).mpr
      ((le_csSup bddAbove_snowdrift2SolveTau_image ⟨x, ⟨hx_gt.le, hx.2.le⟩, rfl⟩).trans_lt hτ)

/-- **Example 2 Panel A fold threshold ($\tau = \tau^{**}$)**: unique interior root in `(0, 1)`,
at which `stationaryFun snowdriftMatrix2 snowdrift2FoldTauStarStar (2 * snowdrift2FoldTauStarStar)`
attains its global maximum `0` on `(0, 1)`. -/
theorem existsUnique_root_stationaryFun_snowdriftMatrix2_self_two_mul_at_fold :
    (∃! x : ℝ, x ∈ Ioo 0 1 ∧
        stationaryFun snowdriftMatrix2 snowdrift2FoldTauStarStar
          (2 * snowdrift2FoldTauStarStar) x = 0) ∧
      ∀ y ∈ Ioo 0 1, stationaryFun snowdriftMatrix2 snowdrift2FoldTauStarStar
        (2 * snowdrift2FoldTauStarStar) y ≤ 0 := by
  have hτ0 : 0 < snowdrift2FoldTauStarStar := by linarith [snowdrift2FoldTauStarStar_gt]
  have hle : ∀ y ∈ Ioo (0 : ℝ) 1, stationaryFun snowdriftMatrix2 snowdrift2FoldTauStarStar
      (2 * snowdrift2FoldTauStarStar) y ≤ 0 := fun y hy ↦ by
    rcases le_or_gt y (10 / 29) with hy_le | hy_gt
    · exact (stationaryFun_snowdriftMatrix2_self_two_mul_neg_of_mem_Ioc hτ0 ⟨hy.1, hy_le⟩).le
    · rw [← not_lt, stationaryFun_snowdriftMatrix2_self_two_mul_pos_iff hτ0 hy.1]
      exact not_lt.mpr (le_csSup bddAbove_snowdrift2SolveTau_image ⟨y, ⟨hy_gt.le, hy.2.le⟩, rfl⟩)
  obtain ⟨xm, hxm, hmax_eq⟩ := exists_isMaxOn_snowdrift2SolveTau
  have hxm_ne1 : xm ≠ 10 / 29 := fun h ↦ by
    rw [h, snowdrift2SolveTau_ten_twentyNinths] at hmax_eq
    linarith [snowdrift2FoldTauStarStar_gt]
  have hxm_ne2 : xm ≠ 1 := fun h ↦ by
    rw [h, snowdrift2SolveTau_one] at hmax_eq
    linarith [snowdrift2FoldTauStarStar_gt, snowdrift2CritTauStar_mem_Ioo.2]
  have hxm_Ioo : xm ∈ Ioo (10 / 29) 1 :=
    ⟨lt_of_le_of_ne hxm.1 hxm_ne1.symm, lt_of_le_of_ne hxm.2 hxm_ne2⟩
  have hF_xm : stationaryFun snowdriftMatrix2 snowdrift2FoldTauStarStar
      (2 * snowdrift2FoldTauStarStar) xm = 0 :=
    (stationaryFun_snowdriftMatrix2_self_two_mul_eq_zero_iff hτ0
      (lt_trans (by norm_num) hxm_Ioo.1)).mpr hmax_eq
  obtain ⟨xc, hxc, hmono, hanti⟩ :=
    (stationaryFun_snowdriftMatrix2_self_two_mul_unimodal hτ0).2.1
      (by linarith [snowdrift2FoldTauStarStar_gt])
      (snowdrift2FoldTauStarStar_lt.trans (by norm_num))
  have hroot_eq_xc : ∀ z ∈ Ioo 0 1, stationaryFun snowdriftMatrix2 snowdrift2FoldTauStarStar
      (2 * snowdrift2FoldTauStarStar) z = 0 → z = xc := fun z hz hFz ↦ by
    have hz_gt : 10 / 29 < z := Classical.byContradiction fun hle' ↦
      (stationaryFun_snowdriftMatrix2_self_two_mul_neg_of_mem_Ioc hτ0
        ⟨hz.1, not_lt.mp hle'⟩).ne hFz
    have hxc0 : stationaryFun snowdriftMatrix2 snowdrift2FoldTauStarStar
        (2 * snowdrift2FoldTauStarStar) xc ≤ 0 :=
      hle xc ⟨lt_trans (by norm_num) hxc.1, hxc.2⟩
    rcases lt_trichotomy z xc with hlt | rfl | hgt
    · linarith [hmono ⟨hz_gt.le, hlt.le⟩ ⟨hxc.1.le, le_rfl⟩ hlt]
    · rfl
    · linarith [hanti ⟨le_rfl, hxc.2.le⟩ ⟨hgt.le, hz.2.le⟩ hgt]
  exact ⟨⟨xm, ⟨⟨lt_trans (by norm_num) hxm_Ioo.1, hxm_Ioo.2⟩, hF_xm⟩, fun y ⟨hy, hFy⟩ ↦
    (hroot_eq_xc y hy hFy).trans
      (hroot_eq_xc xm ⟨lt_trans (by norm_num) hxm_Ioo.1, hxm_Ioo.2⟩ hF_xm).symm⟩, hle⟩

/-! ### 4. Standing-hypothesis non-vacuity witness -/

private lemma witness_pack2 {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD x : ℝ}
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

/-- Standing-hypothesis non-vacuity witness for Example 2 (`snowdriftMatrix2`), inhabiting both
delay orderings $(\tau_C, \tau_D) = (2, 1)$ and $(1 / 2, 1)$ with interior stationary states,
positive eigenvalues, exact `IsDelayedReplicatorSol` solutions, and `strategyProfile (10 / 29)`
ESS. -/
theorem witness_snowdriftExample2_nonvacuous :
    (∃ xBar ∈ Ioo (0 : ℝ) 1, stationaryFun snowdriftMatrix2 2 1 xBar = 0 ∧
      0 < payoffC snowdriftMatrix2 xBar ∧ 0 < payoffD snowdriftMatrix2 xBar ∧
      0 < stationaryEigenvalue snowdriftMatrix2 2 1 xBar ∧
      IsDelayedReplicatorSol snowdriftMatrix2 2 1 (fun _ ↦ xBar)
        (fun t ↦ Real.exp (stationaryEigenvalue snowdriftMatrix2 2 1 xBar * t)) (fun _ ↦ xBar)
        (fun t ↦ Real.exp (stationaryEigenvalue snowdriftMatrix2 2 1 xBar * t))) ∧
    (∃ xBar ∈ Ioo (0 : ℝ) 1, stationaryFun snowdriftMatrix2 (1 / 2) 1 xBar = 0 ∧
      0 < payoffC snowdriftMatrix2 xBar ∧ 0 < payoffD snowdriftMatrix2 xBar ∧
      0 < stationaryEigenvalue snowdriftMatrix2 (1 / 2) 1 xBar ∧
      IsDelayedReplicatorSol snowdriftMatrix2 (1 / 2) 1 (fun _ ↦ xBar)
        (fun t ↦ Real.exp (stationaryEigenvalue snowdriftMatrix2 (1 / 2) 1 xBar * t))
        (fun _ ↦ xBar)
        (fun t ↦ Real.exp (stationaryEigenvalue snowdriftMatrix2 (1 / 2) 1 xBar * t))) ∧
    GameTheory.IsEvolutionarilyStableOn (GameTheory.simplexSet (Fin 2))
      (fun y z ↦ dotProduct y (snowdriftMatrix2.mulVec z)) (strategyProfile (10 / 29)) := by
  refine ⟨?_, ?_, snowdriftMatrix2_mixedNashFreq_stable.1⟩
  · obtain ⟨x, ⟨hxp, hF, hm⟩, _⟩ :=
      existsUnique_root_stationaryFun_snowdriftMatrix2_two_mul_self (τ := 1) one_pos
    have hx : x ∈ Ioo 0 1 := ⟨mem_Ioi.mp hxp, lt_trans hm.2 (by norm_num)⟩
    have hD := payoffD_snowdriftMatrix2_pos hx
    exact witness_pack2 hx (by norm_num) (payoffC_snowdriftMatrix2_pos ⟨hx.1.le, hx.2.le⟩) hD
      (by norm_num at hF; exact hF) (mul_pos (by norm_num) (Real.log_pos ((one_lt_div hD).mpr
        (by rw [payoffC_snowdriftMatrix2, payoffD_snowdriftMatrix2]; linarith [hm.2]))))
  · obtain ⟨x, ⟨hx, hF⟩, _⟩ := existsUnique_root_stationaryFun_snowdriftMatrix2_self_two_mul_of_lt
      (τ := 1 / 2) (by norm_num) (by linarith [snowdrift2CritTauStar_mem_Ioo.1])
    have hgt : 10 / 29 < x := Classical.byContradiction fun h ↦
      (stationaryFun_snowdriftMatrix2_self_two_mul_neg_of_mem_Ioc (τ := 1 / 2) (by norm_num)
        ⟨hx.1, not_lt.mp h⟩).ne hF
    have hC := payoffC_snowdriftMatrix2_pos ⟨hx.1.le, hx.2.le⟩
    have hD := payoffD_snowdriftMatrix2_pos hx
    exact witness_pack2 hx (by norm_num) hC hD (by norm_num at hF; exact hF)
      (mul_pos_of_neg_of_neg (by norm_num) (Real.log_neg (div_pos hC hD) ((div_lt_one hD).mpr
        (by rw [payoffC_snowdriftMatrix2, payoffD_snowdriftMatrix2]; linarith))))

end Papers.arxiv_2102_03823

end

end
