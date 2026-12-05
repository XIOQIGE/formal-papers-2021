module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piergiacomo Sabino, "Normal Tempered Stable Processes and the Pricing of Energy Derivatives",
arXiv:2105.03071 (v1), https://arxiv.org/abs/2105.03071. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2105_03071.SymmetricOUNTSDecomposition

import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Exact Simulation Recursion and Multi-Step Joint Law for OU-SNTS Processes

Formalization of Section 3.1 (`\label{sub:sec:ou:sncts:alg}`, lines 668–697, Equation
`\label{eq:ou:ncts:recursion}` and Algorithm `\label{alg:sim:ou:sncts}`) of Piergiacomo Sabino,
*Normal Tempered Stable Processes and the Pricing of Energy Derivatives* (`arXiv:2105.03071v1`,
<https://arxiv.org/abs/2105.03071>), under standard Lean axioms (see
`Papers/arxiv_2105_03071/SymmetricOUNTSApproximations.lean` for the small-step jump intensity
asymptotics and Approximations 1 and 2 small-step consistency versus finite-step bias from
Sections 3.1–3.2):

1. **Exact Markov skeleton recursion and Equation (25) discrepancy witness**: one-step update
   `ouSNTSSimStep`, multi-step grid recursion `ouSNTSSkeleton`, pathwise grid identity
   `ouSNTSProcess_eq_ouSNTSSkeleton`, stationary innovation law
   `identDistrib_ouSNTS_step_innovation`, state-innovation independence
   `indepFun_ouSNTSProcess_step_innovation`, and refutation of the literal unshifted recursion
   $N(t_m) = a_m N(t_{m-1}) + Z_Y(t_{m-1})$ printed in `\label{eq:ou:ncts:recursion}`
   (`exists_charFun_unshifted_recursion_ne_ouSNTSProcess`,
   `map_unshifted_recursion_ne_map_ouSNTSProcess`).
2. **Multi-step grid innovation independence and exact skeleton joint law**: mutual independence of
   grid innovations `iIndepFun_ouIncrement_grid` and `iIndepFun_ouSNTS_step_innovations`, and
   multi-step joint distributional equivalence `identDistrib_ouSNTSProcess_eq_ouSNTSSkeleton`.

## Main declarations

* `Papers.arxiv_2105_03071.ouSNTSSimStep`, `Papers.arxiv_2105_03071.ouSNTSSimStep_def`,
  `Papers.arxiv_2105_03071.ouSNTSSimStep_zero_dt`, `Papers.arxiv_2105_03071.ouSNTSSkeleton`,
  `Papers.arxiv_2105_03071.ouSNTSSkeleton_def`, `Papers.arxiv_2105_03071.ouSNTSSkeleton_zero`,
  `Papers.arxiv_2105_03071.ouSNTSSkeleton_succ`,
  `Papers.arxiv_2105_03071.ouSNTSProcess_step_eq`,
  `Papers.arxiv_2105_03071.ouSNTSProcess_eq_ouSNTSSkeleton`,
  `Papers.arxiv_2105_03071.identDistrib_ouSNTS_step_innovation`,
  `Papers.arxiv_2105_03071.indepFun_ouSNTSProcess_step_innovation`,
  `Papers.arxiv_2105_03071.exists_charFun_unshifted_recursion_ne_ouSNTSProcess`,
  `Papers.arxiv_2105_03071.map_unshifted_recursion_ne_map_ouSNTSProcess`.
* `Papers.arxiv_2105_03071.iIndepFun_ouIncrement_grid`,
  `Papers.arxiv_2105_03071.iIndepFun_ouSNTS_step_innovations`,
  `Papers.arxiv_2105_03071.identDistrib_ouSNTSProcess_eq_ouSNTSSkeleton`.

## Source correspondence

* `Sabino_NCTS.tex` (Section 3.1 `\label{sub:sec:ou:sncts:alg}`,
  lines 668–697, `\label{eq:ou:ncts:recursion}` and Algorithm `\label{alg:sim:ou:sncts}`):
  `ouSNTSSimStep`, `ouSNTSSkeleton`, `ouSNTSProcess_step_eq`, `ouSNTSProcess_eq_ouSNTSSkeleton`,
  `identDistrib_ouSNTS_step_innovation`, `indepFun_ouSNTSProcess_step_innovation`,
  `iIndepFun_ouIncrement_grid`, `iIndepFun_ouSNTS_step_innovations`,
  `identDistrib_ouSNTSProcess_eq_ouSNTSSkeleton`,
  `exists_charFun_unshifted_recursion_ne_ouSNTSProcess`,
  `map_unshifted_recursion_ne_map_ouSNTSProcess`.
* See `Papers/arxiv_2105_03071/SymmetricOUNTSApproximations.lean` for Section 3.1 (lines 704–715)
  and Section 3.2 (lines 777–781) jump intensity asymptotics and Approximations 1 and 2.

## Formalization Notes

* In `Sabino_NCTS.tex` (`\label{eq:ou:ncts:recursion}`, line 672), the sequential recursion is
  printed as $N(t_m) = a_m N(t_{m-1}) + Z_Y(t_{m-1})$ rather than
  $N(t_m) = a_m N(t_{m-1}) + Z_m$ with independent innovation
  $Z_m = \int_{t_{m-1}}^{t_m} e^{-b(t_m - s)}\,dY(s) \stackrel{d}{=} Z_Y(t_m - t_{m-1})$ (as
  implemented in Algorithm `\label{alg:sim:ou:sncts}`, modulo its line 693 $\sigma$-omission and
  line 694 subscript $a_i$ typo): on any uniform grid $t_0 = 0, t_1 = \Delta t, t_2 = 2\Delta t$
  ($\Delta t > 0, b > 0, \sigma \ne 0$), $a_2 N(\Delta t) + Z_Y(\Delta t)$ has a strictly different
  characteristic function and law from $N(2\Delta t)$
  (`exists_charFun_unshifted_recursion_ne_ouSNTSProcess`,
  `map_unshifted_recursion_ne_map_ouSNTSProcess`; see `Papers/arxiv_2105_03071/README.md`
  `## Formalization Notes`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2105_03071

/-! ### 1. Exact Multi-Step Skeleton Recursion and Equation (25) Discrepancy Witness -/

section SkeletonRecursion

/-- Exact sequential simulation step $N(t_m) = e^{-b \Delta t} N(t_{m-1}) + z_m$
(`Algorithm \ref{alg:sim:ou:sncts}`). -/
def ouSNTSSimStep (b dt prev z : ℝ) : ℝ :=
  Real.exp (-b * dt) * prev + z

/-- Defining equation for `ouSNTSSimStep`. -/
theorem ouSNTSSimStep_def (b dt prev z : ℝ) :
    ouSNTSSimStep b dt prev z = Real.exp (-b * dt) * prev + z := by rfl

/-- Evaluation of `ouSNTSSimStep` at zero time step. -/
@[simp, grind =] theorem ouSNTSSimStep_zero_dt (b prev z : ℝ) :
    ouSNTSSimStep b 0 prev z = prev + z := by
  simp [ouSNTSSimStep_def]

/-- Multi-step sequential skeleton recursion on a time grid `t : ℕ → ℝ` driven by step innovations
`z : ℕ → ℝ`, starting from `n₀` at step `0` (Algorithm `\label{alg:sim:ou:sncts}`). -/
def ouSNTSSkeleton (b n₀ : ℝ) (t z : ℕ → ℝ) : ℕ → ℝ
  | 0 => n₀
  | m + 1 => ouSNTSSimStep b (t (m + 1) - t m) (ouSNTSSkeleton b n₀ t z m) (z m)

/-- Defining equation for `ouSNTSSkeleton`. -/
theorem ouSNTSSkeleton_def (b n₀ : ℝ) (t z : ℕ → ℝ) (m : ℕ) :
    ouSNTSSkeleton b n₀ t z m =
      match m with
      | 0 => n₀
      | k + 1 => ouSNTSSimStep b (t (k + 1) - t k) (ouSNTSSkeleton b n₀ t z k) (z k) := by
  cases m <;> rfl

/-- Initial value of `ouSNTSSkeleton` at grid index `0`. -/
@[simp, grind =] theorem ouSNTSSkeleton_zero (b n₀ : ℝ) (t z : ℕ → ℝ) :
    ouSNTSSkeleton b n₀ t z 0 = n₀ := by rfl

/-- Recursive step of `ouSNTSSkeleton` at grid index `m + 1`. -/
@[simp, grind =] theorem ouSNTSSkeleton_succ (b n₀ : ℝ) (t z : ℕ → ℝ) (m : ℕ) :
    ouSNTSSkeleton b n₀ t z (m + 1) =
      ouSNTSSimStep b (t (m + 1) - t m) (ouSNTSSkeleton b n₀ t z m) (z m) := by rfl

/-- Exact one-step Markov transition for `ouSNTSProcess`: for $0 \le s \le t$,
$N(t) = \mathrm{ouSNTSSimStep}\,b\,(t - s)\,(N(s))\,(\mathrm{ouIncrement}\,b\,Y\,s\,t)$. -/
theorem ouSNTSProcess_step_eq (b σ α ν : ℝ)
    (N₀ : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ)
    {ω : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)}
    (hY : IsCadlag (fun u : ℝ≥0 ↦ ntsProcess 0 σ α ν (u : ℝ) ω))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ouSNTSProcess b σ α ν N₀ t ω =
      ouSNTSSimStep b (t - s) (ouSNTSProcess b σ α ν N₀ s ω)
        (ouIncrement b (ntsProcess 0 σ α ν) s t ω) := by
  rw [ouSNTSProcess_def, ouSNTSSimStep_def]
  exact ouProcess_eq_exp_mul_add_ouIncrement b N₀ hY hs hst

/-- **Exact multi-step grid skeleton identity**: for any monotone grid `t : ℕ → ℝ` with
`0 ≤ t 0` and càdlàg driving path `hY`, `ouSNTSProcess` along `t` coincides pathwise with
`ouSNTSSkeleton` driven by the Ornstein–Uhlenbeck increments on `[t k, t (k + 1)]`. -/
theorem ouSNTSProcess_eq_ouSNTSSkeleton (b σ α ν : ℝ)
    (N₀ : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ)
    {ω : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)}
    (hY : IsCadlag (fun u : ℝ≥0 ↦ ntsProcess 0 σ α ν (u : ℝ) ω))
    {t : ℕ → ℝ} (ht0 : 0 ≤ t 0) (ht : Monotone t) (m : ℕ) :
    ouSNTSProcess b σ α ν N₀ (t m) ω =
      ouSNTSSkeleton b (ouSNTSProcess b σ α ν N₀ (t 0) ω) t
        (fun k ↦ ouIncrement b (ntsProcess 0 σ α ν) (t k) (t (k + 1)) ω) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [ouSNTSSkeleton_succ, ← ih]
      exact ouSNTSProcess_step_eq b σ α ν N₀ hY
        (ht0.trans (ht (Nat.zero_le m))) (ht (Nat.le_succ m))

/-- Stationary law of the step innovation: for $0 \le s \le t$,
`ouIncrement b (ntsProcess 0 σ α ν) s t` has the same distribution under `ntsLaw α ν` as
`ouSNTSIntegral b σ α ν (t - s)`. -/
theorem identDistrib_ouSNTS_step_innovation (b σ : ℝ) {α ν s t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (hs : 0 ≤ s) (hst : s ≤ t) :
    IdentDistrib (ouIncrement b (ntsProcess 0 σ α ν) s t)
      (ouSNTSIntegral b σ α ν (t - s)) (ntsLaw α ν) (ntsLaw α ν) := by
  rw [ouSNTSIntegral_def]
  exact identDistrib_ouIncrement b (isLevyProcess_ntsProcess 0 σ hα0 hα1 hν) hs hst

/-- Independence of the current OU-SNTS state `ouSNTSProcess b σ α ν N₀ s` and the step innovation
`ouIncrement b (ntsProcess 0 σ α ν) s t` when `N₀` is independent of the driving SNTS process. -/
theorem indepFun_ouSNTSProcess_step_innovation (b σ : ℝ) {α ν s t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν)
    {N₀ : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ} (hN₀ : Measurable N₀)
    (hind₀ : IndepFun N₀ (fun ω (u : ℝ≥0) ↦ ntsProcess 0 σ α ν (u : ℝ) ω) (ntsLaw α ν))
    (hs : 0 ≤ s) (hst : s ≤ t) :
    IndepFun (ouSNTSProcess b σ α ν N₀ s)
      (ouIncrement b (ntsProcess 0 σ α ν) s t) (ntsLaw α ν) := by
  rw [ouSNTSProcess_def]
  exact indepFun_ouProcess_ouIncrement b (isLevyProcess_ntsProcess 0 σ hα0 hα1 hν) hN₀ hind₀ hs hst

private lemma rpow_one_add_sub_one_bounds {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) :
    α * (1 + x) ^ (α - 1) * x ≤ (1 + x) ^ α - 1 ∧ (1 + x) ^ α - 1 ≤ α * x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [Real.one_rpow]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ (1 + y) ^ α)
      (fun y : ℝ ↦ α * (1 + y) ^ (α - 1)) hx_pos
      (fun y hy ↦ (Real.continuousAt_rpow_const _ α
        (Or.inl (by linarith [hy.1]))).comp (by fun_prop) |>.continuousWithinAt)
      (fun y hy ↦ by
        have hy_pos : 0 < 1 + y := by linarith [hy.1]
        simpa using ((hasDerivAt_id y).const_add 1).rpow_const (p := α) (Or.inl hy_pos.ne'))
    simp only [add_zero, Real.one_rpow, sub_zero] at hslope
    have heq : (1 + x) ^ α - 1 = α * (1 + c) ^ (α - 1) * x :=
      ((eq_div_iff hx_pos.ne').mp hslope).symm
    have hlo : (1 + x) ^ (α - 1) ≤ (1 + c) ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hc.1]) (by linarith [hc.2]) (by linarith)
    have hhi : (1 + c) ^ (α - 1) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [hc.1]) (by linarith)
    rw [heq]
    exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hα0.le) hx_pos.le,
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hα0.le hhi) hx_pos.le⟩

private lemma integral_exp_neg_two_mul {b T : ℝ} (hb : 0 < b) :
    (∫ r in (0 : ℝ)..T, Real.exp (-(2 * b) * r)) = (1 - Real.exp (-2 * b * T)) / (2 * b) := by
  have hd : ∀ r ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun u : ℝ ↦ -Real.exp (-(2 * b) * u) / (2 * b))
        (Real.exp (-(2 * b) * r)) r := by
    intro r _
    have h1 := (((hasDerivAt_id r).const_mul (-(2 * b))).exp.neg).div_const (2 * b)
    exact h1.congr_deriv (by dsimp only [id_eq]; field_simp [hb.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-(2 * b) * r)).intervalIntegrable 0 T)]
  simp only [mul_zero, Real.exp_zero, show -(2 * b) * T = -2 * b * T by ring]
  ring

private lemma measurable_ouSNTSIntegral_nonneg (b σ : ℝ) {α ν t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t) :
    Measurable (ouSNTSIntegral b σ α ν t) := by
  rw [ouSNTSIntegral_def]
  exact measurable_ouIntegralProcess b (isLevyProcess_ntsProcess 0 σ hα0 hα1 hν) ht

/-- **Erratum witness for Equation `\label{eq:ou:ncts:recursion}` (line 672)**: on a uniform grid
$t_0 = 0, t_1 = \Delta t, t_2 = 2\Delta t$ ($\Delta t > 0$) with $N_0 = 0$, $b > 0$, and
$\sigma \ne 0$, the literal formula $e^{-b \Delta t} N(\Delta t) + Z_Y(\Delta t)$ printed in
`\label{eq:ou:ncts:recursion}` fails to match the characteristic function of $N(2\Delta t)$. -/
theorem exists_charFun_unshifted_recursion_ne_ouSNTSProcess {b σ α ν dt : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (hb : 0 < b) (hdt : 0 < dt) (hσ : σ ≠ 0) :
    ∃ u : ℝ,
      charFun (Measure.map (fun ω ↦
        Real.exp (-b * dt) * ouSNTSProcess b σ α ν (fun _ ↦ 0) dt ω +
          ouSNTSIntegral b σ α ν dt ω) (ntsLaw α ν)) u ≠
      charFun (Measure.map (ouSNTSProcess b σ α ν (fun _ ↦ 0) (2 * dt)) (ntsLaw α ν)) u := by
  by_contra h_all
  push Not at h_all
  have h1α : 0 < 1 - α := by linarith
  have hQ := isSubordinatorLevyMeasure_ntsSubordinatorMeasure hα0 hα1 hν
  have hsub := hasZeroDriftSubordinatorLaw_prmSubordinator hQ
  let κ : ℝ := Real.exp (-b * dt) + 1
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  let C : ℝ := ν * σ ^ 2 / (2 * (1 - α))
  have hC_pos : 0 < C := div_pos (mul_pos hν (sq_pos_of_ne_zero hσ)) (by positivity)
  have hproc0 : ∀ s : ℝ, ouSNTSProcess b σ α ν (fun _ ↦ 0) s = ouSNTSIntegral b σ α ν s := by
    intro s; ext ω; simp [ouSNTSProcess_def, ouProcess_def, ouSNTSIntegral_def]
  have hcomb : (fun ω ↦ Real.exp (-b * dt) * ouSNTSProcess b σ α ν (fun _ ↦ 0) dt ω +
      ouSNTSIntegral b σ α ν dt ω) = fun ω ↦ κ * ouSNTSIntegral b σ α ν dt ω := by
    ext ω; rw [hproc0 dt]; dsimp [κ]; ring
  have hint_eq : ∀ u : ℝ,
      (∫ r in (0 : ℝ)..dt, ((1 + C * κ ^ 2 * u ^ 2 * Real.exp (-(2 * b) * r)) ^ α - 1)) =
        ∫ r in (0 : ℝ)..(2 * dt), ((1 + C * u ^ 2 * Real.exp (-(2 * b) * r)) ^ α - 1) := by
    intro u
    have hu := h_all u
    have hm1 : Measurable (ouSNTSIntegral b σ α ν dt) :=
      measurable_ouSNTSIntegral_nonneg b σ hα0 hα1 hν hdt.le
    have hm2 : Measurable (ouSNTSIntegral b σ α ν (2 * dt)) :=
      measurable_ouSNTSIntegral_nonneg b σ hα0 hα1 hν (by positivity)
    rw [hcomb, hproc0 (2 * dt), charFun_apply_real,
      integral_map (hm1.const_mul κ).aemeasurable (by fun_prop),
      charFun_apply_real, integral_map hm2.aemeasurable (by fun_prop)] at hu
    simp_rw [show ∀ x : ℝ, (u : ℂ) * ((κ * x : ℝ) : ℂ) * Complex.I =
        Complex.I * ((κ * u : ℝ) : ℂ) * (x : ℂ) by intro x; push_cast; ring,
      show ∀ x : ℝ, (u : ℂ) * (x : ℂ) * Complex.I = Complex.I * (u : ℂ) * (x : ℂ) by
        intro x; ring] at hu
    rw [charFun_ouSNTSIntegral_eq_laplace_subordinator_ou hb σ hα0 hα1 hν hdt.le (κ * u),
      charFun_ouSNTSIntegral_eq_laplace_subordinator_ou hb σ hα0 hα1 hν (by positivity) u,
      laplace_ouIntegralProcess_subordinator (by positivity : 0 < 2 * b) hsub hdt.le
        (by positivity),
      laplace_ouIntegralProcess_subordinator (by positivity : 0 < 2 * b) hsub (by positivity)
        (by positivity)] at hu
    have hreal := neg_inj.mp (Real.exp_injective (Complex.ofReal_injective hu))
    have hrew : ∀ (T a : ℝ), 0 ≤ a →
        (∫ r in (0 : ℝ)..T, ∫ x in Set.Ioi (0 : ℝ),
          (1 - Real.exp (-(a * Real.exp (-(2 * b) * r)) * x)) ∂(ntsSubordinatorMeasure α ν)) =
        ((1 - α) / (α * ν)) *
          ∫ r in (0 : ℝ)..T, ((1 + (ν * a / (1 - α)) * Real.exp (-(2 * b) * r)) ^ α - 1) := by
      intro T a ha
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [ntsSubordinator_laplace_exponent hα0 hα1 hν (by positivity)]
      congr 2; congr 1; ring
    rw [hrew dt _ (by positivity), hrew (2 * dt) _ (by positivity)] at hreal
    have hcoef_ne : ((1 - α) / (α * ν)) ≠ 0 := by positivity
    have hcancel := mul_left_cancel₀ hcoef_ne hreal
    have hc1 : ν * (σ ^ 2 * (κ * u) ^ 2 / 2) / (1 - α) = C * κ ^ 2 * u ^ 2 := by
      dsimp [C]; field_simp [h1α.ne']
    have hc2 : ν * (σ ^ 2 * u ^ 2 / 2) / (1 - α) = C * u ^ 2 := by
      dsimp [C]; field_simp [h1α.ne']
    simpa only [hc1, hc2] using hcancel
  have hineq : ∀ u : ℝ, 0 < u →
      (1 + C * κ ^ 2 * u ^ 2) ^ (α - 1) * (κ ^ 2 * (1 - Real.exp (-2 * b * dt))) ≤
        1 - Real.exp (-2 * b * (2 * dt)) := by
    intro u hu
    have hcont_exp : Continuous (fun r : ℝ ↦ Real.exp (-(2 * b) * r)) := by fun_prop
    have hlo_int : α * (1 + C * κ ^ 2 * u ^ 2) ^ (α - 1) * C * κ ^ 2 * u ^ 2 *
        ((1 - Real.exp (-2 * b * dt)) / (2 * b)) ≤
        ∫ r in (0 : ℝ)..dt, ((1 + C * κ ^ 2 * u ^ 2 * Real.exp (-(2 * b) * r)) ^ α - 1) := by
      rw [← integral_exp_neg_two_mul hb, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hdt.le
        ((hcont_exp.const_mul _).intervalIntegrable 0 dt)
        (Continuous.intervalIntegrable (by
          refine Continuous.sub (Continuous.rpow_const (by fun_prop) fun r ↦ Or.inl ?_)
            continuous_const
          positivity) 0 dt) fun r hr ↦ ?_
      have hexp1 : Real.exp (-(2 * b) * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hr.1])
      have hpow_le : (1 + C * κ ^ 2 * u ^ 2) ^ (α - 1) ≤
          (1 + C * κ ^ 2 * u ^ 2 * Real.exp (-(2 * b) * r)) ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity)
          ((add_le_add_iff_left 1).mpr (mul_le_of_le_one_right (by positivity) hexp1))
          (by linarith)
      have hbnd := (rpow_one_add_sub_one_bounds hα0 hα1
        (show 0 ≤ C * κ ^ 2 * u ^ 2 * Real.exp (-(2 * b) * r) by positivity)).1
      calc α * (1 + C * κ ^ 2 * u ^ 2) ^ (α - 1) * C * κ ^ 2 * u ^ 2 * Real.exp (-(2 * b) * r)
        _ = α * (1 + C * κ ^ 2 * u ^ 2) ^ (α - 1) *
              (C * κ ^ 2 * u ^ 2 * Real.exp (-(2 * b) * r)) := by ring
        _ ≤ α * (1 + C * κ ^ 2 * u ^ 2 * Real.exp (-(2 * b) * r)) ^ (α - 1) *
              (C * κ ^ 2 * u ^ 2 * Real.exp (-(2 * b) * r)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hα0.le) (by positivity)
        _ ≤ (1 + C * κ ^ 2 * u ^ 2 * Real.exp (-(2 * b) * r)) ^ α - 1 := hbnd
    have hhi_int : (∫ r in (0 : ℝ)..(2 * dt),
        ((1 + C * u ^ 2 * Real.exp (-(2 * b) * r)) ^ α - 1)) ≤
        α * C * u ^ 2 * ((1 - Real.exp (-2 * b * (2 * dt))) / (2 * b)) := by
      rw [← integral_exp_neg_two_mul hb, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by positivity)
        (Continuous.intervalIntegrable (by
          refine Continuous.sub (Continuous.rpow_const (by fun_prop) fun r ↦ Or.inl ?_)
            continuous_const
          positivity) 0 (2 * dt))
        ((hcont_exp.const_mul _).intervalIntegrable 0 (2 * dt)) fun r _ ↦ ?_
      simpa [mul_assoc] using (rpow_one_add_sub_one_bounds hα0 hα1
        (show 0 ≤ C * u ^ 2 * Real.exp (-(2 * b) * r) by positivity)).2
    have hcomb_ineq : α * (1 + C * κ ^ 2 * u ^ 2) ^ (α - 1) * C * κ ^ 2 * u ^ 2 *
        ((1 - Real.exp (-2 * b * dt)) / (2 * b)) ≤
        α * C * u ^ 2 * ((1 - Real.exp (-2 * b * (2 * dt))) / (2 * b)) :=
      hlo_int.trans ((hint_eq u).trans_le hhi_int)
    have hfac_pos : 0 < α * C * u ^ 2 / (2 * b) := by positivity
    nlinarith [show α * (1 + C * κ ^ 2 * u ^ 2) ^ (α - 1) * C * κ ^ 2 * u ^ 2 *
        ((1 - Real.exp (-2 * b * dt)) / (2 * b)) =
      (α * C * u ^ 2 / (2 * b)) *
        ((1 + C * κ ^ 2 * u ^ 2) ^ (α - 1) * (κ ^ 2 * (1 - Real.exp (-2 * b * dt)))) by ring,
      show α * C * u ^ 2 * ((1 - Real.exp (-2 * b * (2 * dt))) / (2 * b)) =
        (α * C * u ^ 2 / (2 * b)) * (1 - Real.exp (-2 * b * (2 * dt))) by ring]
  have hlim : Tendsto (fun u : ℝ ↦
      (1 + C * κ ^ 2 * u ^ 2) ^ (α - 1) * (κ ^ 2 * (1 - Real.exp (-2 * b * dt)))) (𝓝[>] 0)
      (𝓝 (κ ^ 2 * (1 - Real.exp (-2 * b * dt)))) := by
    have hcont : ContinuousAt (fun u : ℝ ↦
        (1 + C * κ ^ 2 * u ^ 2) ^ (α - 1) * (κ ^ 2 * (1 - Real.exp (-2 * b * dt)))) 0 :=
      ((Real.continuousAt_rpow_const _ (α - 1) (Or.inl (by positivity))).comp
        (by fun_prop)).mul continuousAt_const
    simpa [Real.one_rpow] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hle_lim : κ ^ 2 * (1 - Real.exp (-2 * b * dt)) ≤ 1 - Real.exp (-2 * b * (2 * dt)) :=
    le_of_tendsto hlim (eventually_nhdsWithin_of_forall hineq)
  let q : ℝ := Real.exp (-b * dt)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hq2 : Real.exp (-2 * b * dt) = q ^ 2 := by
    dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hq4 : Real.exp (-2 * b * (2 * dt)) = q ^ 4 := by
    dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hκ_eq : κ = q + 1 := rfl
  rw [hκ_eq, hq2, hq4] at hle_lim
  have hpos_diff : 0 < (q + 1) ^ 2 * (1 - q ^ 2) - (1 - q ^ 4) := by
    have hsq1 : 0 < 1 - q ^ 2 := by nlinarith
    calc 0 < 2 * q * (1 - q ^ 2) := by positivity
      _ = (q + 1) ^ 2 * (1 - q ^ 2) - (1 - q ^ 4) := by ring
  linarith

/-- **Distributional erratum witness for Equation `\label{eq:ou:ncts:recursion}` (line 672)**:
under `ntsLaw α ν` with $N_0 = 0$, $b > 0$, $\Delta t > 0$, and $\sigma \ne 0$, the law of
$e^{-b \Delta t} N(\Delta t) + Z_Y(\Delta t)$ is strictly distinct from that of $N(2\Delta t)$. -/
theorem map_unshifted_recursion_ne_map_ouSNTSProcess {b σ α ν dt : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (hb : 0 < b) (hdt : 0 < dt) (hσ : σ ≠ 0) :
    Measure.map (fun ω ↦
      Real.exp (-b * dt) * ouSNTSProcess b σ α ν (fun _ ↦ 0) dt ω +
        ouSNTSIntegral b σ α ν dt ω) (ntsLaw α ν) ≠
    Measure.map (ouSNTSProcess b σ α ν (fun _ ↦ 0) (2 * dt)) (ntsLaw α ν) := by
  intro heq
  obtain ⟨u, hu⟩ := exists_charFun_unshifted_recursion_ne_ouSNTSProcess hα0 hα1 hν hb hdt hσ
  exact hu (congr_arg (fun μ ↦ charFun μ u) heq)

end SkeletonRecursion

/-! ### 2. Multi-Step Grid Innovation Independence and Exact Skeleton Joint Law -/

section MultiStepJointLaw

private lemma charFun_toLp_pi {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι]
    {X : ι → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) (ξ : PiLp 2 (fun _ : ι ↦ ℝ)) :
    charFun (P.map (fun ω ↦ WithLp.toLp 2 (fun i ↦ X i ω))) ξ =
      ∫ ω, Complex.exp (((∑ i : ι, ξ i * X i ω : ℝ) : ℂ) * Complex.I) ∂P := by
  have hm : Measurable (fun ω ↦ WithLp.toLp 2 (fun i ↦ X i ω)) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp (Measurable.of_eval hXm)
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ congr_arg Complex.exp ?_)
  have hinner : inner ℝ (WithLp.toLp 2 (fun i ↦ X i ω)) ξ = ∑ i : ι, ξ i * X i ω := by
    simp [PiLp.inner_apply]
  rw [hinner]

private lemma tendsto_integral_cexp_mul_I {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℕ → Ω → ℝ} {F₀ : Ω → ℝ}
    (hFm : ∀ n, Measurable (F n)) (hFlim : ∀ ω, Tendsto (fun n ↦ F n ω) atTop (𝓝 (F₀ ω))) :
    Tendsto (fun n ↦ ∫ ω, Complex.exp (((F n ω : ℝ) : ℂ) * Complex.I) ∂P) atTop
      (𝓝 (∫ ω, Complex.exp (((F₀ ω : ℝ) : ℂ) * Complex.I) ∂P)) :=
  tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp (hFm n)).mul
        measurable_const)).aestronglyMeasurable)
    (integrable_const 1)
    (fun n ↦ ae_of_all _ fun ω ↦ (Complex.norm_exp_ofReal_mul_I (F n ω)).le)
    (ae_of_all _ fun ω ↦ Complex.continuous_exp.continuousAt.tendsto.comp
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hFlim ω)).mul tendsto_const_nhds))

private lemma iIndepFun_of_tendsto {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Finite ι] {W : ℕ → ι → Ω → ℝ} {Z : ι → Ω → ℝ}
    (hWm : ∀ n i, Measurable (W n i)) (hZm : ∀ i, Measurable (Z i))
    (hW_ind : ∀ n, iIndepFun (W n) P)
    (hW_lim : ∀ i ω, Tendsto (fun n ↦ W n i ω) atTop (𝓝 (Z i ω))) :
    iIndepFun Z P := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [iIndepFun_iff_charFun_pi fun i ↦ (hZm i).aemeasurable]
  intro ξ
  have hlhs := (tendsto_integral_cexp_mul_I (P := P)
    (fun n ↦ Finset.measurable_sum Finset.univ fun i _ ↦ (hWm n i).const_mul (ξ i))
    (fun ω ↦ tendsto_finsetSum Finset.univ fun i _ ↦ (hW_lim i ω).const_mul (ξ i))).congr
    fun n ↦ (charFun_toLp_pi (hWm n) ξ).symm
  have hrhs_i (i : ι) :
      Tendsto (fun n ↦ charFun (P.map (W n i)) (ξ i)) atTop (𝓝 (charFun (P.map (Z i)) (ξ i))) := by
    have heq_char (F : Ω → ℝ) (hFm : Measurable F) :
        ∫ ω, Complex.exp (((ξ i * F ω : ℝ) : ℂ) * Complex.I) ∂P = charFun (P.map F) (ξ i) := by
      rw [charFun_apply_real, integral_map hFm.aemeasurable (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ congr_arg Complex.exp (by push_cast; ring))
    rw [← heq_char (Z i) (hZm i)]
    exact (tendsto_integral_cexp_mul_I (P := P) (fun n ↦ (hWm n i).const_mul (ξ i))
      (fun ω ↦ (hW_lim i ω).const_mul (ξ i))).congr fun n ↦ heq_char (W n i) (hWm n i)
  have hrhs := tendsto_finsetProd Finset.univ fun i _ ↦ hrhs_i i
  have heq_n : (fun n ↦ charFun (P.map (fun ω ↦ WithLp.toLp 2 (fun i ↦ W n i ω))) ξ) =
      fun n ↦ ∏ i : ι, charFun (P.map (W n i)) (ξ i) :=
    funext fun n ↦ (iIndepFun_iff_charFun_pi fun i ↦ (hWm n i).aemeasurable).mp (hW_ind n) ξ
  rw [heq_n] at hlhs
  rw [charFun_toLp_pi hZm ξ]
  exact tendsto_nhds_unique hlhs hrhs

private lemma iIndepFun_block {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M K : ℕ} {Δ : Fin (M * K) → Ω → ℝ}
    (hΔ_ind : iIndepFun Δ P) (hΔ_meas : ∀ i, Measurable (Δ i))
    {Φ : Fin M → (Fin K → ℝ) → ℝ} (hΦ_meas : ∀ k, Measurable (Φ k)) :
    iIndepFun (fun (k : Fin M) (ω : Ω) ↦
      Φ k (fun j : Fin K ↦ Δ ⟨(k : ℕ) * K + (j : ℕ), by
        have hk := k.2; have hj := j.2; nlinarith⟩ ω)) P := by
  induction M with
  | zero =>
      rw [iIndepFun_iff_charFun_pi fun k ↦ Fin.elim0 k]
      intro ξ
      rw [charFun_toLp_pi fun k ↦ Fin.elim0 k]
      simp [Finset.univ_eq_empty]
  | succ M ih =>
      let W (k : Fin (M + 1)) (ω : Ω) : ℝ :=
        Φ k (fun j : Fin K ↦ Δ ⟨(k : ℕ) * K + (j : ℕ), by
          have hk := k.2; have hj := j.2; nlinarith⟩ ω)
      have hW_meas (k : Fin (M + 1)) : Measurable (W k) :=
        (hΦ_meas k).comp (Measurable.of_eval fun j ↦ hΔ_meas _)
      let Δ' : Fin (M * K) → Ω → ℝ := fun i ↦ Δ ⟨(i : ℕ), by have := i.2; nlinarith⟩
      have hΔ'_ind : iIndepFun Δ' P := hΔ_ind.precomp fun i j hij ↦ Fin.ext (Fin.mk.inj hij)
      have hind_init : iIndepFun (fun k : Fin M ↦ W k.castSucc) P :=
        ih hΔ'_ind (fun i ↦ hΔ_meas _) (fun k ↦ hΦ_meas k.castSucc)
      let S : Finset (Fin ((M + 1) * K)) := Finset.univ.filter (fun i ↦ (i : ℕ) < M * K)
      let T : Finset (Fin ((M + 1) * K)) := Finset.univ.filter (fun i ↦ M * K ≤ (i : ℕ))
      have hST : Disjoint S T := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h2 h1
      let φ : (S → ℝ) → (Fin M → ℝ) := fun v k ↦ Φ k.castSucc (fun j : Fin K ↦
        v ⟨⟨(k : ℕ) * K + (j : ℕ), by have hk := k.2; have hj := j.2; nlinarith⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hk := k.2; have hj := j.2; nlinarith⟩⟩)
      let ψ : (T → ℝ) → ℝ := fun v ↦ Φ (Fin.last M) (fun j : Fin K ↦
        v ⟨⟨M * K + (j : ℕ), by have hj := j.2; nlinarith⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩⟩)
      have hφ : Measurable φ := Measurable.of_eval fun k ↦ (hΦ_meas k.castSucc).comp
        (Measurable.of_eval fun j ↦ measurable_pi_apply _)
      have hψ : Measurable ψ := (hΦ_meas (Fin.last M)).comp
        (Measurable.of_eval fun j ↦ measurable_pi_apply _)
      have hind_last : IndepFun (fun ω (k : Fin M) ↦ W k.castSucc ω) (W (Fin.last M)) P :=
        (hΔ_ind.indepFun_finset S T hST hΔ_meas).comp hφ hψ
      rw [iIndepFun_iff_charFun_pi fun k ↦ (hW_meas k).aemeasurable]
      intro ξ
      rw [charFun_toLp_pi hW_meas ξ]
      have hf1 : Measurable (fun ω ↦
          Complex.exp (((∑ k : Fin M, ξ k.castSucc * W k.castSucc ω : ℝ) : ℂ) * Complex.I)) :=
        by fun_prop
      have hf2 : Measurable (fun ω ↦
          Complex.exp (((ξ (Fin.last M) * W (Fin.last M) ω : ℝ) : ℂ) * Complex.I)) :=
        by fun_prop
      let g₁ : (Fin M → ℝ) → ℂ := fun v ↦
        Complex.exp (((∑ k : Fin M, ξ k.castSucc * v k : ℝ) : ℂ) * Complex.I)
      let g₂ : ℝ → ℂ := fun x ↦
        Complex.exp (((ξ (Fin.last M) * x : ℝ) : ℂ) * Complex.I)
      have hg₁ : Measurable g₁ := by
        refine Complex.continuous_exp.measurable.comp ?_
        refine (Complex.continuous_ofReal.measurable.comp ?_).mul measurable_const
        exact Finset.measurable_sum Finset.univ fun k _ ↦ (measurable_pi_apply k).const_mul _
      have hg₂ : Measurable g₂ := by fun_prop
      have hind_exp : IndepFun
          (fun ω ↦ Complex.exp (((∑ k : Fin M, ξ k.castSucc * W k.castSucc ω : ℝ) : ℂ) *
            Complex.I))
          (fun ω ↦ Complex.exp (((ξ (Fin.last M) * W (Fin.last M) ω : ℝ) : ℂ) * Complex.I)) P :=
        hind_last.comp hg₁ hg₂
      have hsplit_sum : (fun ω ↦ Complex.exp (((∑ k : Fin (M + 1), ξ k * W k ω : ℝ) : ℂ) *
          Complex.I)) =
          fun ω ↦
            Complex.exp (((∑ k : Fin M, ξ k.castSucc * W k.castSucc ω : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((ξ (Fin.last M) * W (Fin.last M) ω : ℝ) : ℂ) * Complex.I) := by
        ext ω; rw [Fin.sum_univ_castSucc, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hsplit_sum, hind_exp.integral_fun_mul_eq_mul_integral hf1.aestronglyMeasurable
        hf2.aestronglyMeasurable]
      let ξ' : PiLp 2 (fun _ : Fin M ↦ ℝ) := WithLp.toLp 2 (fun k ↦ ξ k.castSucc)
      have hinit_cf := (iIndepFun_iff_charFun_pi fun k ↦ (hW_meas k.castSucc).aemeasurable).mp
        hind_init ξ'
      rw [charFun_toLp_pi (P := P) (X := fun k : Fin M ↦ W k.castSucc)
        (fun k ↦ hW_meas k.castSucc) ξ'] at hinit_cf
      have hlast_cf : (∫ ω, Complex.exp (((ξ (Fin.last M) * W (Fin.last M) ω : ℝ) : ℂ) *
          Complex.I) ∂P) = charFun (P.map (W (Fin.last M))) (ξ (Fin.last M)) := by
        rw [charFun_apply_real, integral_map (hW_meas (Fin.last M)).aemeasurable (by fun_prop)]
        exact integral_congr_ae (ae_of_all _ fun ω ↦ congr_arg Complex.exp (by push_cast; ring))
      rw [hinit_cf, hlast_cf, Fin.prod_univ_castSucc]

private def ouGridStepApprox {Ω : Type*} (b : ℝ) (L : ℝ → Ω → ℝ) (s t : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ouRightApprox b (t - s) n
    (fun j ↦ L (s + ((j : ℝ) + 1) * (t - s) / ((n : ℝ) + 1)) ω - L s ω)

private lemma measurable_ouGridStepApprox {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (b : ℝ) {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (n : ℕ) : Measurable (ouGridStepApprox b L s t n) :=
  (measurable_ouRightApprox b (t - s) n).comp
    (Measurable.of_eval fun _ ↦
      (hL.measurable_eval (add_nonneg hs (by have := sub_nonneg.mpr hst; positivity))).sub
        (hL.measurable_eval hs))

private lemma tendsto_ouGridStepApprox {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (b : ℝ)
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ω : Ω) :
    Tendsto (fun n ↦ ouGridStepApprox b L s t n ω) atTop (𝓝 (ouIncrement b L s t ω)) := by
  rcases hst.eq_or_lt with rfl | h_lt
  · have hW0 : ∀ n, ouGridStepApprox b L s s n ω = 0 := fun n ↦ by
      unfold ouGridStepApprox; rw [ouRightApprox_def]; simp
    simp only [ouIncrement_self, hW0, tendsto_const_nhds]
  · exact tendsto_ouRightApprox_ouIncrement b (hL.isCadlag ω) hs h_lt

/-- **Mutual independence of Ornstein–Uhlenbeck innovations over disjoint grid intervals**: for any
càdlàg Lévy process `L`, `b : ℝ`, and monotone grid `t : Fin (M + 1) → ℝ` with `0 ≤ t 0`, the
increments `ouIncrement b L (t k.castSucc) (t k.succ)` (`k : Fin M`) are mutually independent under
`P`. -/
theorem iIndepFun_ouIncrement_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (b : ℝ) {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {M : ℕ}
    {t : Fin (M + 1) → ℝ} (ht0 : 0 ≤ t 0) (ht : Monotone t) :
    iIndepFun (fun k : Fin M ↦ ouIncrement b L (t k.castSucc) (t k.succ)) P := by
  have hP := hL.isProbabilityMeasure
  let Δt (k : Fin M) : ℝ := t k.succ - t k.castSucc
  have hΔt_nn (k : Fin M) : 0 ≤ Δt k := sub_nonneg.mpr (ht (Fin.castSucc_le_succ k))
  have ht_nn (i : Fin (M + 1)) : 0 ≤ t i := ht0.trans (ht (Fin.zero_le i))
  let τ (n m : ℕ) : ℝ≥0 :=
    if h : m / (n + 1) < M then
      linGrid (t (⟨m / (n + 1), h⟩ : Fin M).castSucc) (Δt ⟨m / (n + 1), h⟩) (ht_nn _) (hΔt_nn _)
        n (m % (n + 1))
    else NNReal.mk (t (Fin.last M)) (ht_nn (Fin.last M))
  have hτ_le_last (n m : ℕ) : (τ n m : ℝ) ≤ t (Fin.last M) := by
    dsimp only [τ]; split_ifs with h
    · rw [coe_linGrid]
      have hrem : ((m % (n + 1) : ℕ) : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast (Nat.mod_lt m (Nat.succ_pos n)).le
      calc t (⟨m / (n + 1), h⟩ : Fin M).castSucc +
              ((m % (n + 1) : ℕ) : ℝ) * Δt ⟨m / (n + 1), h⟩ / ((n : ℝ) + 1)
        _ = t (⟨m / (n + 1), h⟩ : Fin M).castSucc +
              (((m % (n + 1) : ℕ) : ℝ) / ((n : ℝ) + 1)) * Δt ⟨m / (n + 1), h⟩ := by ring
        _ ≤ t (⟨m / (n + 1), h⟩ : Fin M).castSucc + 1 * Δt ⟨m / (n + 1), h⟩ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hrem (hΔt_nn _))
        _ = t (⟨m / (n + 1), h⟩ : Fin M).succ := by dsimp [Δt]; ring
        _ ≤ t (Fin.last M) := ht (Fin.le_last _)
    · exact le_rfl
  have hτ_mono (n : ℕ) : Monotone (τ n) := fun m₁ m₂ hm ↦ by
    by_cases h₂ : m₂ / (n + 1) < M
    · have hq_le : m₁ / (n + 1) ≤ m₂ / (n + 1) := Nat.div_le_div_right hm
      have h₁ : m₁ / (n + 1) < M := lt_of_le_of_lt hq_le h₂
      rcases hq_le.eq_or_lt with hq_eq | hq_lt
      · simp only [τ, h₁, h₂, ↓reduceDIte]
        have hrem_le : m₁ % (n + 1) ≤ m₂ % (n + 1) := by
          have hd1 := Nat.div_add_mod m₁ (n + 1)
          have hd2 := Nat.div_add_mod m₂ (n + 1)
          rw [hq_eq] at hd1
          linarith
        have hk_eq : (⟨m₁ / (n + 1), h₁⟩ : Fin M) = ⟨m₂ / (n + 1), h₂⟩ := Fin.ext hq_eq
        rw [← NNReal.coe_le_coe, coe_linGrid, coe_linGrid, hk_eq]
        gcongr
        exact hΔt_nn _
      · rw [← NNReal.coe_le_coe]
        have h1_le : (τ n m₁ : ℝ) ≤ t (⟨m₁ / (n + 1), h₁⟩ : Fin M).succ := by
          dsimp only [τ]; rw [dite_eq_left h₁, coe_linGrid]
          have hrem : ((m₁ % (n + 1) : ℕ) : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact_mod_cast (Nat.mod_lt m₁ (Nat.succ_pos n)).le
          calc t (⟨m₁ / (n + 1), h₁⟩ : Fin M).castSucc +
                  ((m₁ % (n + 1) : ℕ) : ℝ) * Δt ⟨m₁ / (n + 1), h₁⟩ / ((n : ℝ) + 1)
            _ = t (⟨m₁ / (n + 1), h₁⟩ : Fin M).castSucc +
                  (((m₁ % (n + 1) : ℕ) : ℝ) / ((n : ℝ) + 1)) * Δt ⟨m₁ / (n + 1), h₁⟩ := by ring
            _ ≤ t (⟨m₁ / (n + 1), h₁⟩ : Fin M).castSucc + 1 * Δt ⟨m₁ / (n + 1), h₁⟩ :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right hrem (hΔt_nn _))
            _ = t (⟨m₁ / (n + 1), h₁⟩ : Fin M).succ := by dsimp [Δt]; ring
        have h2_ge : t (⟨m₂ / (n + 1), h₂⟩ : Fin M).castSucc ≤ (τ n m₂ : ℝ) := by
          dsimp only [τ]; rw [dite_eq_left h₂, coe_linGrid]
          exact le_add_of_nonneg_right
            (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hΔt_nn _)) (by positivity))
        have hgrid_le :
            t (⟨m₁ / (n + 1), h₁⟩ : Fin M).succ ≤ t (⟨m₂ / (n + 1), h₂⟩ : Fin M).castSucc :=
          ht (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hq_lt))
        exact h1_le.trans (hgrid_le.trans h2_ge)
    · rw [← NNReal.coe_le_coe]
      have h2_eq : (τ n m₂ : ℝ) = t (Fin.last M) := by dsimp only [τ]; rw [dite_eq_right h₂]; rfl
      rw [h2_eq]; exact hτ_le_last n m₁
  have hτ_block (n : ℕ) (k : Fin M) (j : ℕ) (hj : j ≤ n + 1) :
      (τ n ((k : ℕ) * (n + 1) + j) : ℝ) = t k.castSucc + (j : ℝ) * Δt k / ((n : ℝ) + 1) := by
    rcases hj.eq_or_lt with rfl | hj_lt
    · have hmul : (k : ℕ) * (n + 1) + (n + 1) = ((k : ℕ) + 1) * (n + 1) := by ring
      have hdiv : ((k : ℕ) * (n + 1) + (n + 1)) / (n + 1) = (k : ℕ) + 1 := by
        rw [hmul, Nat.mul_div_cancel _ (Nat.succ_pos n)]
      have hmod : ((k : ℕ) * (n + 1) + (n + 1)) % (n + 1) = 0 := by
        rw [hmul, Nat.mul_mod_left]
      have hrhs_eq : t k.castSucc + ((n + 1 : ℕ) : ℝ) * Δt k / ((n : ℝ) + 1) = t k.succ := by
        push_cast; dsimp [Δt]; field_simp; ring
      rw [hrhs_eq]
      by_cases hk1 : (k : ℕ) + 1 < M
      · dsimp only [τ]; rw [dite_eq_left (by rw [hdiv]; exact hk1), coe_linGrid]
        rw [hmod]
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
        congr 1
        exact Fin.ext hdiv
      · dsimp only [τ]; rw [dite_eq_right (by rw [hdiv]; exact hk1)]
        exact congr_arg t (Fin.ext (by have := k.2; simp only [Fin.val_last, Fin.val_succ]; omega))
    · have hdiv : ((k : ℕ) * (n + 1) + j) / (n + 1) = (k : ℕ) := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos n), Nat.div_eq_of_lt hj_lt,
          zero_add]
      have hmod : ((k : ℕ) * (n + 1) + j) % (n + 1) = j := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj_lt]
      dsimp only [τ]; rw [dite_eq_left (by rw [hdiv]; exact k.2), coe_linGrid]
      have hk_eq : (⟨((k : ℕ) * (n + 1) + j) / (n + 1), by rw [hdiv]; exact k.2⟩ : Fin M) = k :=
        Fin.ext hdiv
      rw [hk_eq, hmod]
  let Δ (n : ℕ) (i : Fin (M * (n + 1))) (ω : Ω) : ℝ :=
    L (τ n ((i : ℕ) + 1) : ℝ) ω - L (τ n (i : ℕ) : ℝ) ω
  let Φ (n : ℕ) (k : Fin M) (v : Fin (n + 1) → ℝ) : ℝ :=
    ouRightApprox b (Δt k) n (fun j ↦ ∑ m ∈ Finset.univ.filter (· ≤ j), v m)
  have hW_eq (n : ℕ) (k : Fin M) (ω : Ω) :
      ouGridStepApprox b L (t k.castSucc) (t k.succ) n ω = Φ n k (fun j : Fin (n + 1) ↦
        Δ n ⟨(k : ℕ) * (n + 1) + (j : ℕ), by
          have hk := k.2; have hj := j.2; nlinarith⟩ ω) := by
    dsimp only [ouGridStepApprox, Δt, Φ]; congr 1; ext j
    let g_k (r : ℕ) : ℝ≥0 := τ n ((k : ℕ) * (n + 1) + r)
    have hsum := sum_filter_le_sub g_k L ω n j
    have h0 : (g_k 0 : ℝ) = t k.castSucc := by
      dsimp only [g_k]; rw [hτ_block n k 0 (Nat.zero_le _)]; simp
    have hj1 : (g_k ((j : ℕ) + 1) : ℝ) = t k.castSucc + ((j : ℝ) + 1) * Δt k / ((n : ℝ) + 1) := by
      dsimp only [g_k]; rw [hτ_block n k ((j : ℕ) + 1) (Nat.succ_le_of_lt j.2)]; push_cast; rfl
    rw [h0, hj1] at hsum
    exact hsum.symm
  have hW_ind (n : ℕ) : iIndepFun (fun k : Fin M ↦
      ouGridStepApprox b L (t k.castSucc) (t k.succ) n) P := by
    have hΔ_ind := hL.hasIndepIncrements (M * (n + 1)) (fun i : Fin (M * (n + 1) + 1) ↦ τ n i)
      (fun _ _ hij ↦ hτ_mono n hij)
    have hblk := iIndepFun_block (Φ := Φ n) hΔ_ind
      (fun i ↦ (hL.measurable_eval (τ n _).2).sub (hL.measurable_eval (τ n _).2))
      (fun k ↦ (measurable_ouRightApprox b (Δt k) n).comp
        (Measurable.of_eval fun j ↦
          Finset.measurable_sum (Finset.univ.filter (· ≤ j)) fun m _ ↦ measurable_pi_apply m))
    have hfun :
        (fun k : Fin M ↦ ouGridStepApprox b L (t k.castSucc) (t k.succ) n) =
        fun (k : Fin M) (ω : Ω) ↦ Φ n k (fun j : Fin (n + 1) ↦
          Δ n ⟨(k : ℕ) * (n + 1) + (j : ℕ), by
            have hk := k.2; have hj := j.2; nlinarith⟩ ω) := by
      ext k ω
      exact hW_eq n k ω
    rw [hfun]
    exact hblk
  refine iIndepFun_of_tendsto
    (fun n k ↦ measurable_ouGridStepApprox b hL (ht_nn _) (ht (Fin.castSucc_le_succ k)) n)
    (fun k ↦ measurable_ouIncrement b hL (ht_nn _) (ht (Fin.castSucc_le_succ k)))
    hW_ind
    (fun k ω ↦ tendsto_ouGridStepApprox b hL (ht_nn _) (ht (Fin.castSucc_le_succ k)) ω)

/-- **Mutual independence of OU-SNTS grid innovations**: for $0 < \alpha < 1$, $\nu > 0$,
$b, \sigma \in \mathbb{R}$, and any monotone grid `t : Fin (M + 1) → ℝ` with `0 ≤ t 0`, the step
innovations `ouIncrement b (ntsProcess 0 σ α ν) (t k.castSucc) (t k.succ)` (`k : Fin M`) are
mutually independent under `ntsLaw α ν`. -/
theorem iIndepFun_ouSNTS_step_innovations (b σ : ℝ) {α ν : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) {M : ℕ}
    {t : Fin (M + 1) → ℝ} (ht0 : 0 ≤ t 0) (ht : Monotone t) :
    iIndepFun (fun k : Fin M ↦
      ouIncrement b (ntsProcess 0 σ α ν) (t k.castSucc) (t k.succ)) (ntsLaw α ν) :=
  iIndepFun_ouIncrement_grid b (isLevyProcess_ntsProcess 0 σ hα0 hα1 hν) ht0 ht

private lemma iIndepFun_option {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : ℕ} {N₀ : Ω → ℝ} {Z : Fin M → Ω → ℝ}
    (hN₀ : Measurable N₀) (hZ : ∀ k, Measurable (Z k))
    (hind_N₀Z : IndepFun N₀ (fun ω (k : Fin M) ↦ Z k ω) P) (hind_Z : iIndepFun Z P) :
    iIndepFun (fun i : Option (Fin M) ↦ Option.elim i N₀ Z) P := by
  have hm_opt : ∀ i : Option (Fin M), Measurable (Option.elim i N₀ Z) := by
    intro i; cases i with | none => exact hN₀ | some k => exact hZ k
  rw [iIndepFun_iff_charFun_pi fun i ↦ (hm_opt i).aemeasurable]
  intro ξ
  rw [charFun_toLp_pi hm_opt ξ]
  have hf1 : Measurable (fun ω ↦ Complex.exp (((ξ none * N₀ ω : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  have hf2 : Measurable (fun ω ↦
      Complex.exp (((∑ k : Fin M, ξ (some k) * Z k ω : ℝ) : ℂ) * Complex.I)) := by fun_prop
  let g₁ : ℝ → ℂ := fun x ↦ Complex.exp (((ξ none * x : ℝ) : ℂ) * Complex.I)
  let g₂ : (Fin M → ℝ) → ℂ := fun v ↦
    Complex.exp (((∑ k : Fin M, ξ (some k) * v k : ℝ) : ℂ) * Complex.I)
  have hg₁ : Measurable g₁ := by fun_prop
  have hg₂ : Measurable g₂ := by
    refine Complex.continuous_exp.measurable.comp ?_
    refine (Complex.continuous_ofReal.measurable.comp ?_).mul measurable_const
    exact Finset.measurable_sum Finset.univ fun k _ ↦ (measurable_pi_apply k).const_mul _
  have hind_exp : IndepFun
      (fun ω ↦ Complex.exp (((ξ none * N₀ ω : ℝ) : ℂ) * Complex.I))
      (fun ω ↦ Complex.exp (((∑ k : Fin M, ξ (some k) * Z k ω : ℝ) : ℂ) * Complex.I)) P :=
    hind_N₀Z.comp hg₁ hg₂
  have hsplit : (fun ω ↦
      Complex.exp (((∑ i : Option (Fin M), ξ i * Option.elim i N₀ Z ω : ℝ) : ℂ) * Complex.I)) =
      fun ω ↦ Complex.exp (((ξ none * N₀ ω : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((∑ k : Fin M, ξ (some k) * Z k ω : ℝ) : ℂ) * Complex.I) := by
    ext ω
    rw [Fintype.sum_option, ← Complex.exp_add]
    congr 1
    simp only [Option.elim_none, Option.elim_some]
    push_cast
    ring
  rw [hsplit, hind_exp.integral_fun_mul_eq_mul_integral hf1.aestronglyMeasurable
    hf2.aestronglyMeasurable, Fintype.prod_option]
  simp only [Option.elim_none, Option.elim_some]
  congr 1
  · rw [charFun_apply_real, integral_map hN₀.aemeasurable (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ congr_arg Complex.exp (by push_cast; ring))
  · let ξ' : PiLp 2 (fun _ : Fin M ↦ ℝ) := WithLp.toLp 2 (fun k ↦ ξ (some k))
    have hZ_cf := (iIndepFun_iff_charFun_pi fun k ↦ (hZ k).aemeasurable).mp hind_Z ξ'
    rw [charFun_toLp_pi hZ ξ'] at hZ_cf
    exact hZ_cf

private lemma indepFun_init_ouIncrement_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (b : ℝ) {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {N₀ : Ω → ℝ} (hN₀ : Measurable N₀)
    (hind₀ : IndepFun N₀ (fun ω (u : ℝ≥0) ↦ L (u : ℝ) ω) P) {M : ℕ}
    {t : Fin (M + 1) → ℝ} (ht0 : 0 ≤ t 0) (ht : Monotone t) :
    IndepFun N₀ (fun ω (k : Fin M) ↦ ouIncrement b L (t k.castSucc) (t k.succ) ω) P := by
  have hP := hL.isProbabilityMeasure
  have ht_nn (i : Fin (M + 1)) : 0 ≤ t i := ht0.trans (ht (Fin.zero_le i))
  let W (n : ℕ) (k : Fin M) (ω : Ω) : ℝ := ouGridStepApprox b L (t k.castSucc) (t k.succ) n ω
  have hW_meas (n : ℕ) (k : Fin M) : Measurable (W n k) :=
    measurable_ouGridStepApprox b hL (ht_nn _) (ht (Fin.castSucc_le_succ k)) n
  have hZ_meas (k : Fin M) : Measurable (ouIncrement b L (t k.castSucc) (t k.succ)) :=
    measurable_ouIncrement b hL (ht_nn _) (ht (Fin.castSucc_le_succ k))
  have hind_n (n : ℕ) : IndepFun N₀ (fun ω (k : Fin M) ↦ W n k ω) P := by
    let Ψ (w : ℝ≥0 → ℝ) (k : Fin M) : ℝ :=
      ouRightApprox b (t k.succ - t k.castSucc) n
        (fun j ↦ w ⟨t k.castSucc + ((j : ℝ) + 1) * (t k.succ - t k.castSucc) / ((n : ℝ) + 1),
          by have := sub_nonneg.mpr (ht (Fin.castSucc_le_succ k)); have := ht_nn k.castSucc
             positivity⟩ - w ⟨t k.castSucc, ht_nn _⟩)
    have hΨ_meas : Measurable Ψ :=
      Measurable.of_eval fun k ↦ (measurable_ouRightApprox b _ n).comp
        (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).sub (measurable_pi_apply _))
    exact hind₀.comp measurable_id hΨ_meas
  let WVec (n : ℕ) (ω : Ω) : PiLp 2 (fun _ : Fin M ↦ ℝ) := WithLp.toLp 2 (fun k ↦ W n k ω)
  let ZVec (ω : Ω) : PiLp 2 (fun _ : Fin M ↦ ℝ) :=
    WithLp.toLp 2 (fun k ↦ ouIncrement b L (t k.castSucc) (t k.succ) ω)
  have hWVec_meas (n : ℕ) : Measurable (WVec n) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin M ↦ ℝ)).measurable.comp (Measurable.of_eval (hW_meas n))
  have hZVec_meas : Measurable ZVec :=
    (PiLp.continuous_toLp 2 (fun _ : Fin M ↦ ℝ)).measurable.comp (Measurable.of_eval hZ_meas)
  have hind_n_vec (n : ℕ) : IndepFun N₀ (WVec n) P :=
    (hind_n n).comp measurable_id (PiLp.continuous_toLp 2 (fun _ : Fin M ↦ ℝ)).measurable
  suffices hind_ZVec : IndepFun N₀ ZVec P from
    hind_ZVec.comp measurable_id (PiLp.continuous_ofLp 2 (fun _ : Fin M ↦ ℝ)).measurable
  rw [indepFun_iff_charFun_prod hN₀.aemeasurable hZVec_meas.aemeasurable]
  intro ξ
  let u : ℝ := ξ.ofLp.1
  let v : PiLp 2 (fun _ : Fin M ↦ ℝ) := ξ.ofLp.2
  have hjoint_eq (F : Fin M → Ω → ℝ) (hFm : ∀ k, Measurable (F k)) :
      charFun (P.map (fun ω ↦ WithLp.toLp 2 (N₀ ω, WithLp.toLp 2 (fun k ↦ F k ω)))) ξ =
        ∫ ω, Complex.exp (((u * N₀ ω + ∑ k : Fin M, v k * F k ω : ℝ) : ℂ) * Complex.I) ∂P := by
    have hm_pair :
        Measurable (fun ω ↦ WithLp.toLp 2 (N₀ ω, WithLp.toLp 2 (fun k ↦ F k ω))) :=
      (WithLp.prod_continuous_toLp 2 ℝ (PiLp 2 (fun _ : Fin M ↦ ℝ))).measurable.comp
        (hN₀.prodMk ((PiLp.continuous_toLp 2 (fun _ : Fin M ↦ ℝ)).measurable.comp
          (Measurable.of_eval hFm)))
    rw [charFun_apply, integral_map hm_pair.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ congr_arg Complex.exp ?_)
    have hinner : inner ℝ (WithLp.toLp 2 (N₀ ω, WithLp.toLp 2 (fun k ↦ F k ω))) ξ =
        u * N₀ ω + ∑ k : Fin M, v k * F k ω := by
      simp [WithLp.prod_inner_apply, PiLp.inner_apply, u, v]
    rw [hinner]
  have hlim_lhs := ((tendsto_integral_cexp_mul_I (P := P)
    (fun n ↦ (hN₀.const_mul u).add
      (Finset.measurable_sum Finset.univ fun k _ ↦ (hW_meas n k).const_mul (v k)))
    (fun ω ↦ tendsto_const_nhds.add
      (tendsto_finsetSum Finset.univ fun k _ ↦
        (tendsto_ouGridStepApprox b hL (ht_nn _) (ht (Fin.castSucc_le_succ k)) ω).const_mul
          (v k)))).congr
    fun n ↦ (hjoint_eq (W n) (hW_meas n)).symm)
  have hfactor (n : ℕ) :
      charFun (P.map (fun ω ↦ WithLp.toLp 2 (N₀ ω, WithLp.toLp 2 (fun k ↦ W n k ω)))) ξ =
        charFun (P.map N₀) u * charFun (P.map (WVec n)) v :=
    (indepFun_iff_charFun_prod hN₀.aemeasurable (hWVec_meas n).aemeasurable).mp
      (hind_n_vec n) ξ
  simp_rw [hfactor] at hlim_lhs
  have hlim_v :
      Tendsto (fun n ↦ charFun (P.map (WVec n)) v) atTop (𝓝 (charFun (P.map ZVec) v)) := by
    rw [charFun_toLp_pi (P := P) hZ_meas v]
    exact (tendsto_integral_cexp_mul_I (P := P)
      (fun n ↦ Finset.measurable_sum Finset.univ fun k _ ↦ (hW_meas n k).const_mul (v k))
      (fun ω ↦ tendsto_finsetSum Finset.univ fun k _ ↦
        (tendsto_ouGridStepApprox b hL (ht_nn _) (ht (Fin.castSucc_le_succ k)) ω).const_mul
          (v k))).congr
      fun n ↦ (charFun_toLp_pi (P := P) (hW_meas n) v).symm
  rw [hjoint_eq _ hZ_meas]
  exact tendsto_nhds_unique hlim_lhs (tendsto_const_nhds.mul hlim_v)

/-- **Exact finite-dimensional joint distribution of the sequential OU-SNTS skeleton**
(Algorithm `\label{alg:sim:ou:sncts}`, lines 682–695): if $t_0 = 0 \le t_1 \le \cdots \le t_M$
and $(N_0', Z_0', \dots, Z_{M-1}')$ are mutually independent under $P'$ with $N_0' \stackrel{d}{=}
N_0$
and $Z_k' \stackrel{d}{=} Z_Y(t_{k+1} - t_k)$, then $(N(t_0), \dots, N(t_M))$ under `ntsLaw α ν`
has the exact same joint distribution (`IdentDistrib`) as the recursive skeleton
`ouSNTSSkeleton b N₀' t (Z')` under $P'$. -/
theorem identDistrib_ouSNTSProcess_eq_ouSNTSSkeleton {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} (b σ : ℝ) {α ν : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν)
    {N₀ : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ} (hN₀ : Measurable N₀)
    (hind₀ : IndepFun N₀ (fun ω (u : ℝ≥0) ↦ ntsProcess 0 σ α ν (u : ℝ) ω) (ntsLaw α ν))
    {M : ℕ} {t : Fin (M + 1) → ℝ} (ht0 : t 0 = 0) (ht : Monotone t)
    {N₀' : Ω' → ℝ} {Z' : Fin M → Ω' → ℝ}
    (hind' : iIndepFun (fun i : Option (Fin M) ↦ Option.elim i N₀' Z') P')
    (hN₀_id : IdentDistrib N₀ N₀' (ntsLaw α ν) P')
    (hZ'_law : ∀ k : Fin M,
      HasLaw (Z' k) (Measure.map (ouSNTSIntegral b σ α ν (t k.succ - t k.castSucc))
        (ntsLaw α ν)) P') :
    IdentDistrib (fun ω (m : Fin (M + 1)) ↦ ouSNTSProcess b σ α ν N₀ (t m) ω)
      (fun ω' (m : Fin (M + 1)) ↦
        ouSNTSSkeleton b (N₀' ω')
          (fun i ↦ if h : i ≤ M then t ⟨i, by omega⟩ else t ⟨M, by omega⟩)
          (fun i ↦ if h : i < M then Z' ⟨i, h⟩ ω' else 0) m)
      (ntsLaw α ν) P' := by
  have hL := isLevyProcess_ntsProcess 0 σ hα0 hα1 hν
  have ht0_nn : 0 ≤ t 0 := by rw [ht0]
  let Z (k : Fin M) : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ :=
    ouIncrement b (ntsProcess 0 σ α ν) (t k.castSucc) (t k.succ)
  have hZ_meas (k : Fin M) : Measurable (Z k) :=
    measurable_ouIncrement b hL (ht0_nn.trans (ht (Fin.zero_le _))) (ht (Fin.castSucc_le_succ k))
  have hind_Z : iIndepFun Z (ntsLaw α ν) :=
    iIndepFun_ouSNTS_step_innovations b σ hα0 hα1 hν ht0_nn ht
  have hind_N₀Z : IndepFun N₀ (fun ω (k : Fin M) ↦ Z k ω) (ntsLaw α ν) :=
    indepFun_init_ouIncrement_grid b hL hN₀ hind₀ ht0_nn ht
  have hind_X : iIndepFun (fun i : Option (Fin M) ↦ Option.elim i N₀ Z) (ntsLaw α ν) :=
    iIndepFun_option hN₀ hZ_meas hind_N₀Z hind_Z
  have hcoord_id : ∀ i : Option (Fin M),
      IdentDistrib (Option.elim i N₀ Z) (Option.elim i N₀' Z') (ntsLaw α ν) P' := by
    intro i; cases i with
    | none => exact hN₀_id
    | some k =>
        have hid_step := identDistrib_ouSNTS_step_innovation b σ hα0 hα1 hν
          (ht0_nn.trans (ht (Fin.zero_le _))) (ht (Fin.castSucc_le_succ k))
        exact ⟨(hZ_meas k).aemeasurable, (hZ'_law k).aemeasurable,
          hid_step.map_eq.trans (hZ'_law k).map_eq.symm⟩
  have hpi_id := IdentDistrib.pi hcoord_id hind_X hind'
  let tExt (i : ℕ) : ℝ := if h : i ≤ M then t ⟨i, by omega⟩ else t ⟨M, by omega⟩
  let skelMap (v : Option (Fin M) → ℝ) (m : Fin (M + 1)) : ℝ :=
    ouSNTSSkeleton b (v none) tExt (fun i ↦ if h : i < M then v (some ⟨i, h⟩) else 0) m
  have hskel_step_meas (k : ℕ) :
      Measurable (fun v : Option (Fin M) → ℝ ↦
        ouSNTSSkeleton b (v none) tExt (fun i ↦ if h : i < M then v (some ⟨i, h⟩) else 0) k) := by
    induction k with
    | zero => exact measurable_pi_apply none
    | succ k ih =>
        simp only [ouSNTSSkeleton_succ, ouSNTSSimStep_def]
        refine (measurable_const.mul ih).add ?_
        by_cases hk : k < M
        · simp only [hk, ↓reduceDIte]; exact measurable_pi_apply (some (⟨k, hk⟩ : Fin M))
        · simp only [hk, ↓reduceDIte]; exact measurable_const
  have hskel_meas : Measurable skelMap := Measurable.of_eval fun m ↦ hskel_step_meas m
  have hlhs_eq : (skelMap ∘ fun ω (i : Option (Fin M)) ↦ Option.elim i N₀ Z ω) =
      fun ω (m : Fin (M + 1)) ↦ ouSNTSProcess b σ α ν N₀ (t m) ω := by
    ext ω m
    dsimp only [Function.comp_apply, skelMap]
    have htExt_mono : Monotone tExt := fun i j hij ↦ by
      dsimp only [tExt]; split_ifs with hi hj hj
      · exact ht (Fin.le_iff_val_le_val.mpr hij)
      · exact ht (Fin.le_last _)
      · omega
      · exact le_rfl
    have htExt0 : 0 ≤ tExt 0 := by
      have h0 : tExt 0 = t 0 := by dsimp only [tExt]; rw [dite_eq_left (Nat.zero_le M)]; rfl
      rw [h0]; exact ht0_nn
    have hproc_skel := ouSNTSProcess_eq_ouSNTSSkeleton b σ α ν N₀ (hL.isCadlag ω) htExt0
      htExt_mono (m : ℕ)
    have htm : tExt (m : ℕ) = t m := by
      dsimp only [tExt]; rw [dite_eq_left (Nat.le_of_lt_succ m.2)]
    have ht0_val : ouSNTSProcess b σ α ν N₀ (tExt 0) ω = N₀ ω := by
      have h0 : tExt 0 = 0 := by
        dsimp only [tExt]; rw [dite_eq_left (Nat.zero_le M)]; exact ht0
      rw [h0, ouSNTSProcess_def, ouProcess_zero b N₀ (hL.zero_apply ω)]
    rw [htm, ht0_val] at hproc_skel
    rw [hproc_skel]
    have hskel_congr : ∀ k ≤ M,
        ouSNTSSkeleton b (N₀ ω) tExt
          (fun i ↦ if h : i < M then Z ⟨i, h⟩ ω else 0) k =
        ouSNTSSkeleton b (N₀ ω) tExt
          (fun i ↦ ouIncrement b (ntsProcess 0 σ α ν) (tExt i) (tExt (i + 1)) ω) k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
          simp only [ouSNTSSkeleton_succ]
          rw [ih (Nat.le_of_succ_le hk)]
          have hkM : k < M := Nat.lt_of_succ_le hk
          have ht_k : tExt k = t ⟨k, by omega⟩ := by
            dsimp only [tExt]; rw [dite_eq_left (by omega)]
          have ht_k1 : tExt (k + 1) = t ⟨k + 1, by omega⟩ := by
            dsimp only [tExt]; rw [dite_eq_left (by omega)]
          simp only [hkM, ↓reduceDIte, ht_k, ht_k1, Z]
          rfl
    exact hskel_congr (m : ℕ) (Nat.le_of_lt_succ m.2)
  have hcomp := hpi_id.comp hskel_meas
  rwa [hlhs_eq] at hcomp

end MultiStepJointLaw

end Papers.arxiv_2105_03071
