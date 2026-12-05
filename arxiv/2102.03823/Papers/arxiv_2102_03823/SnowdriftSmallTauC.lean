module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jacek Miȩkisz and Marek Bodnar,
"Evolution of populations with strategy-dependent time delays", arXiv:2102.03823 (v1),
https://arxiv.org/abs/2102.03823, published in Phys. Rev. E 103, 012414 (2021),
https://doi.org/10.1103/PhysRevE.103.012414. Original paper copyright (c) 2021 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2102_03823.SnowdriftAppendix

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Appendix A (Section 5): Small-$\tau_C$ Analysis for Snowdrift Games with $d = 0$

This module formalizes Section 5 of Appendix A (lines 729–801) of Jacek Miȩkisz and Marek
Bodnar, *"Evolution of populations with strategy-dependent time delays"* (`arXiv:2102.03823v1`),
analyzing Snowdrift games with $0 < b < a < c$ and $d = 0$ in the regime where $\tau_C$ is small
relative to $\tau_D$: Proposition A.9 (``), Remark A.10 (``)
extended uniformly to all $\tau_C \in [0, \delta)$, and Equation (A.5) (``).

## Main declarations

* `Papers.arxiv_2102_03823.stationaryFunZeroTauC`,
  `Papers.arxiv_2102_03823.stationaryFun_zero_tauC_eq`,
  `Papers.arxiv_2102_03823.hasDerivAt_stationaryFunZeroTauC`,
  `Papers.arxiv_2102_03823.continuousOn_stationaryFunZeroTauC_Ioi`,
  `Papers.arxiv_2102_03823.snowdriftZeroTauCMaximizer`,
  `Papers.arxiv_2102_03823.strictMonoOn_stationaryFunZeroTauC_of_le`,
  `Papers.arxiv_2102_03823.snowdriftZeroTauCMaximizer_mem_Ioo`,
  `Papers.arxiv_2102_03823.stationaryFunZeroTauC_le_maximizer`: limiting function $F_0$ at
  $\tau_C = 0$ and its concavity/maximizer properties (proof of Proposition A.9).
* `Papers.arxiv_2102_03823.stationaryFunZeroTauC_neg_of_prop_smalltauA_a`,
  `Papers.arxiv_2102_03823.exists_no_interior_root_stationaryFun_of_prop_smalltauA_a`,
  `Papers.arxiv_2102_03823.counterexample_prop_smalltauA_b`,
  `Papers.arxiv_2102_03823.exists_no_interior_root_stationaryFun_of_maximizer_neg`:
  Proposition A.9 (``), counterexample to branch (b), and repaired
  branch (b).
* `Papers.arxiv_2102_03823.strictMonoOn_stationaryFun_of_le_smallTauC`,
  `Papers.arxiv_2102_03823.existsUnique_interior_root_stationaryFun_of_le_smallTauC`,
  `Papers.arxiv_2102_03823.exists_two_interior_roots_stationaryFun_of_gt_one_at`,
  `Papers.arxiv_2102_03823.exists_two_interior_roots_stationaryFun_of_gt_one`,
  `Papers.arxiv_2102_03823.existsUnique_interior_root_stationaryFun_of_le_one`,
  `Papers.arxiv_2102_03823.counterexample_rem_d0_a_lt_one`,
  `Papers.arxiv_2102_03823.existsUnique_interior_root_stationaryFunZeroTauC`: Remark A.10
  (``) upgraded to all $\tau_C \in [0, \delta)$ and counterexample to the
  reversed $a < 1$ claim on line 793.
* `Papers.arxiv_2102_03823.stationaryFun_one_eq_zero_iff_tauC`,
  `Papers.arxiv_2102_03823.stationaryFun_snowdriftMatrix1_one_eq_zero_iff_tauC`,
  `Papers.arxiv_2102_03823.counterexample_tauAstar_hardcoded_four`,
  `Papers.arxiv_2102_03823.counterexample_below_tauAstar_two_roots`: Equation (A.5)
  (``), counterexample to its hardcoded $4$, and counterexample to the line 800
  claim on `snowdriftMatrix2`.

## Source correspondence

* Proposition A.9 (``, lines 730–788):
  `stationaryFunZeroTauC`, `stationaryFun_zero_tauC_eq`, `hasDerivAt_stationaryFunZeroTauC`,
  `continuousOn_stationaryFunZeroTauC_Ioi`, `snowdriftZeroTauCMaximizer`,
  `strictMonoOn_stationaryFunZeroTauC_of_le`, `snowdriftZeroTauCMaximizer_mem_Ioo`,
  `stationaryFunZeroTauC_le_maximizer`, `stationaryFunZeroTauC_neg_of_prop_smalltauA_a`,
  `exists_no_interior_root_stationaryFun_of_prop_smalltauA_a`,
  `counterexample_prop_smalltauA_b`,
  `exists_no_interior_root_stationaryFun_of_maximizer_neg`.
* Remark A.10 (``, lines 789–794):
  `existsUnique_interior_root_stationaryFunZeroTauC`, `strictMonoOn_stationaryFun_of_le_smallTauC`,
  `existsUnique_interior_root_stationaryFun_of_le_smallTauC`,
  `exists_two_interior_roots_stationaryFun_of_gt_one_at`,
  `exists_two_interior_roots_stationaryFun_of_gt_one`,
  `existsUnique_interior_root_stationaryFun_of_le_one`, `counterexample_rem_d0_a_lt_one`.
* Equation (A.5) (``, lines 796–801):
  `stationaryFun_one_eq_zero_iff_tauC`,
  `stationaryFun_snowdriftMatrix1_one_eq_zero_iff_tauC`,
  `counterexample_tauAstar_hardcoded_four`, `counterexample_below_tauAstar_two_roots`.

## Formalization Notes

* **Proposition A.9(b) (lines 735–788)**: In the proof of branch (b), the authors omit $a - b$
  inside $\tilde c = c / (a - b)$ and infer $F_0(x_{\max}) < 0$ for all
  $\tau_D > b / (a(a - b))$ with $b > 1$ from the $\tau_D \to \infty$ limit $1 - b < 0$,
  ignoring that $F_0(x_{\max}) \to \infty$ as $c \to \infty$ (`counterexample_prop_smalltauA_b`).
  The repaired statement assumes $F_0(x_{\max}) < 0$
  (`exists_no_interior_root_stationaryFun_of_maximizer_neg`).
* **Remark A.10 (line 793)**: When $\tau_D > b / (a(a - b))$ and $b < 1$, the concluding
  sentence writes "if $a < 1$ for a sufficiently large $\tau_D$, then there exist two stationary
  states $\bar x \in (0, 1)$." In fact, $a \le 1$ gives $F_0(1) > 0$ and a unique interior root
  for every $\tau_D > 0$ and all sufficiently small $\tau_C \ge 0$
  (`existsUnique_interior_root_stationaryFun_of_le_one`, `counterexample_rem_d0_a_lt_one`); the
  two-root regime occurs for $a > 1$ and sufficiently large $\tau_D$
  (`exists_two_interior_roots_stationaryFun_of_gt_one`).
* **Equation (A.5) (``, line 798) and line 800**: Equation (A.5) prints $4$ in
  the denominator $\ln(c / a) / (4(\tau_D^* - \tau_C^*))$ (the entry $a = 4$ of
  `snowdriftMatrix1`) instead of $a$ (`counterexample_tauAstar_hardcoded_four`). Moreover, line
  800 asserts that no interior stationary state exists when $\tau_C < \tau_C^*(\tau_D)$, whereas
  for `snowdriftMatrix2` at $\tau_D = 2$ and $\tau_C = 0 < \tau_C^*(2)$ there exist two distinct
  interior stationary states (`counterexample_below_tauAstar_two_roots`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_03823

open Filter Set
open scoped Topology

/-! ### 1. Limiting function $F_0$ and maximizer analysis (Proposition A.9) -/

/-- Limiting stationary state function
$F_0(x) = \frac{1}{\tau_D} \ln\left(\frac{c x}{a x + b(1 - x)}\right) + 1 - (a x + b(1 - x))$
at $\tau_C = 0$ when $d = 0$ (proof of Proposition A.9, line 745). -/
def stationaryFunZeroTauC (U : Matrix (Fin 2) (Fin 2) ℝ) (τD x : ℝ) : ℝ :=
  (1 / τD) * Real.log (U 1 0 * x / (U 0 0 * x + U 0 1 * (1 - x))) + 1 -
    (U 0 0 * x + U 0 1 * (1 - x))

/-- Definitional unfolding of `stationaryFunZeroTauC`. -/
theorem stationaryFunZeroTauC_def (U : Matrix (Fin 2) (Fin 2) ℝ) (τD x : ℝ) :
    stationaryFunZeroTauC U τD x =
      (1 / τD) * Real.log (U 1 0 * x / (U 0 0 * x + U 0 1 * (1 - x))) + 1 -
        (U 0 0 * x + U 0 1 * (1 - x)) := by rfl

/-- Coincidence of `stationaryFun U 0 τD x` with `stationaryFunZeroTauC U τD x` when $d = 0$. -/
theorem stationaryFun_zero_tauC_eq {U : Matrix (Fin 2) (Fin 2) ℝ} {τD x : ℝ}
    (hd : U 1 1 = 0) (hτD : τD ≠ 0) :
    stationaryFun U 0 τD x = stationaryFunZeroTauC U τD x := by
  have hD : payoffD U x = U 1 0 * x := by rw [payoffD_def, hd, zero_mul, add_zero]
  rw [stationaryFun_def, stationaryFunZeroTauC_def, hD, ← payoffC_def, zero_sub, zero_div,
    Real.rpow_zero, div_neg_self hτD, Real.rpow_neg_one, div_inv_eq_mul, one_mul]
  have hlog : Real.log (payoffC U x / (U 1 0 * x)) = -Real.log (U 1 0 * x / payoffC U x) := by
    rw [← Real.log_inv, inv_div]
  rw [hlog]
  ring

/-- Derivative of `stationaryFunZeroTauC U τD` on $(0, \infty)$ (Proposition A.9, line 749). -/
theorem hasDerivAt_stationaryFunZeroTauC {U : Matrix (Fin 2) (Fin 2) ℝ} {τD x : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (hac : U 0 0 < U 1 0) (hx : 0 < x) :
    HasDerivAt (stationaryFunZeroTauC U τD)
      ((U 0 1 / τD) * (1 / (x * ((U 0 0 - U 0 1) * x + U 0 1))) - (U 0 0 - U 0 1)) x := by
  have hc : 0 < U 1 0 := (hb.trans hab).trans hac
  have hC_pos : 0 < payoffC U x := by
    rw [payoffC_eq_sub_mul_add]; exact add_pos (mul_pos (sub_pos.mpr hab) hx) hb
  have hDerivCx : HasDerivAt (fun y ↦ U 1 0 * y) (U 1 0) x := by
    simpa using (hasDerivAt_id x).const_mul (U 1 0)
  have hDerivC := hasDerivAt_payoffC U x
  have hDerivLog := (hDerivCx.div hDerivC hC_pos.ne').log (div_pos (mul_pos hc hx) hC_pos).ne'
  have hfn : stationaryFunZeroTauC U τD = fun y ↦
      (1 / τD) * Real.log (U 1 0 * y / payoffC U y) + 1 - payoffC U y := by
    ext y; simp only [stationaryFunZeroTauC_def, payoffC_def]
  rw [hfn]
  convert ((hDerivLog.const_mul (1 / τD)).add_const 1).sub hDerivC using 1
  dsimp only [Pi.div_apply]
  have hC_pos' : 0 < (U 0 0 - U 0 1) * x + U 0 1 := by rwa [← payoffC_eq_sub_mul_add]
  rw [payoffC_eq_sub_mul_add]
  field_simp [hC_pos'.ne', hx.ne', hc.ne']
  ring

/-- Continuity of `stationaryFunZeroTauC U τD` on $(0, \infty)$ for $0 < b < a < c$. -/
theorem continuousOn_stationaryFunZeroTauC_Ioi {U : Matrix (Fin 2) (Fin 2) ℝ} {τD : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (hac : U 0 0 < U 1 0) :
    ContinuousOn (stationaryFunZeroTauC U τD) (Set.Ioi 0) := by
  have hc : 0 < U 1 0 := (hb.trans hab).trans hac
  have hC_cont : ContinuousOn (payoffC U) (Set.Ioi 0) := (continuous_payoffC U).continuousOn
  have hcx_cont : ContinuousOn (fun x ↦ U 1 0 * x) (Set.Ioi 0) :=
    (continuous_const.mul continuous_id).continuousOn
  have hC_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < payoffC U x := by
    intro x hx; rw [payoffC_eq_sub_mul_add]; exact add_pos (mul_pos (sub_pos.mpr hab) hx) hb
  have hdiv_cont := hcx_cont.div hC_cont (fun x hx ↦ (hC_pos x hx).ne')
  have hlog_cont := hdiv_cont.log (fun x hx ↦ (div_pos (mul_pos hc hx) (hC_pos x hx)).ne')
  have hfn : stationaryFunZeroTauC U τD = fun x ↦
      (1 / τD) * Real.log (U 1 0 * x / payoffC U x) + 1 - payoffC U x := by
    ext x; simp only [stationaryFunZeroTauC_def, payoffC_def]
  rw [hfn]
  exact ((continuousOn_const.mul hlog_cont).add continuousOn_const).sub hC_cont

/-- Maximizer $x_{\max} = \frac{b}{2(a - b)} \left(\sqrt{1 + \frac{4}{b \tau_D}} - 1\right)$
of `stationaryFunZeroTauC U τD` when $\tau_D > \frac{b}{a(a - b)}$ (line 757). -/
def snowdriftZeroTauCMaximizer (U : Matrix (Fin 2) (Fin 2) ℝ) (τD : ℝ) : ℝ :=
  (U 0 1 / (2 * (U 0 0 - U 0 1))) * (Real.sqrt (1 + 4 / (U 0 1 * τD)) - 1)

/-- Definitional unfolding of `snowdriftZeroTauCMaximizer`. -/
theorem snowdriftZeroTauCMaximizer_def (U : Matrix (Fin 2) (Fin 2) ℝ) (τD : ℝ) :
    snowdriftZeroTauCMaximizer U τD =
      (U 0 1 / (2 * (U 0 0 - U 0 1))) * (Real.sqrt (1 + 4 / (U 0 1 * τD)) - 1) := by rfl

private lemma snowdriftZeroTauCMaximizer_pos {U : Matrix (Fin 2) (Fin 2) ℝ} {τD : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (hτD : 0 < τD) :
    0 < snowdriftZeroTauCMaximizer U τD := by
  rw [snowdriftZeroTauCMaximizer_def]
  have h1 : (1 : ℝ) < Real.sqrt (1 + 4 / (U 0 1 * τD)) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < _ := Real.sqrt_lt_sqrt zero_le_one
        (lt_add_of_pos_right 1 (div_pos (by norm_num) (mul_pos hb hτD)))
  exact mul_pos (div_pos hb (mul_pos (by norm_num) (sub_pos.mpr hab))) (sub_pos.mpr h1)

private lemma snowdriftZeroTauCMaximizer_quad_eq {U : Matrix (Fin 2) (Fin 2) ℝ} {τD : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (hτD : 0 < τD) :
    let xMax := snowdriftZeroTauCMaximizer U τD
    xMax * ((U 0 0 - U 0 1) * xMax + U 0 1) = U 0 1 / (τD * (U 0 0 - U 0 1)) := by
  dsimp only
  rw [snowdriftZeroTauCMaximizer_def]
  set s := Real.sqrt (1 + 4 / (U 0 1 * τD))
  have hs_sq : s ^ 2 = 1 + 4 / (U 0 1 * τD) := Real.sq_sqrt (by positivity)
  have hab_ne : U 0 0 - U 0 1 ≠ 0 := (sub_pos.mpr hab).ne'
  calc (U 0 1 / (2 * (U 0 0 - U 0 1))) * (s - 1) *
        ((U 0 0 - U 0 1) * ((U 0 1 / (2 * (U 0 0 - U 0 1))) * (s - 1)) + U 0 1)
      = (U 0 1 ^ 2 / (4 * (U 0 0 - U 0 1))) * (s ^ 2 - 1) := by field_simp [hab_ne]; ring
    _ = (U 0 1 ^ 2 / (4 * (U 0 0 - U 0 1))) * (4 / (U 0 1 * τD)) := by rw [hs_sq]; ring
    _ = U 0 1 / (τD * (U 0 0 - U 0 1)) := by field_simp [hab_ne, hb.ne', hτD.ne']

private lemma quad_strictMonoOn_Ici {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) :
    StrictMonoOn (fun x ↦ x * ((U 0 0 - U 0 1) * x + U 0 1)) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hsub : 0 < U 0 0 - U 0 1 := sub_pos.mpr hab
  have hlin : (U 0 0 - U 0 1) * x + U 0 1 < (U 0 0 - U 0 1) * y + U 0 1 := by
    linarith [mul_lt_mul_of_pos_left hxy hsub]
  exact mul_lt_mul'' hxy hlin hx (by linarith [mul_nonneg hsub.le hx])

private lemma deriv_stationaryFunZeroTauC_pos_of_quad_lt
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τD x : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (hac : U 0 0 < U 1 0) (hτD : 0 < τD) (hx : 0 < x)
    (hq : x * ((U 0 0 - U 0 1) * x + U 0 1) < U 0 1 / (τD * (U 0 0 - U 0 1))) :
    0 < deriv (stationaryFunZeroTauC U τD) x := by
  have hsub : 0 < U 0 0 - U 0 1 := sub_pos.mpr hab
  have hq_pos : 0 < x * ((U 0 0 - U 0 1) * x + U 0 1) := mul_pos hx (add_pos (mul_pos hsub hx) hb)
  rw [(hasDerivAt_stationaryFunZeroTauC hb hab hac hx).deriv, sub_pos, mul_one_div,
    div_div, lt_div_iff₀ (mul_pos hτD hq_pos)]
  linarith [(lt_div_iff₀ (mul_pos hτD hsub)).mp hq]

private lemma deriv_stationaryFunZeroTauC_neg_of_quad_gt
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τD x : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (hac : U 0 0 < U 1 0) (hτD : 0 < τD) (hx : 0 < x)
    (hq : U 0 1 / (τD * (U 0 0 - U 0 1)) < x * ((U 0 0 - U 0 1) * x + U 0 1)) :
    deriv (stationaryFunZeroTauC U τD) x < 0 := by
  have hsub : 0 < U 0 0 - U 0 1 := sub_pos.mpr hab
  have hq_pos : 0 < x * ((U 0 0 - U 0 1) * x + U 0 1) := mul_pos hx (add_pos (mul_pos hsub hx) hb)
  rw [(hasDerivAt_stationaryFunZeroTauC hb hab hac hx).deriv, sub_lt_zero, mul_one_div,
    div_div, div_lt_iff₀ (mul_pos hτD hq_pos)]
  linarith [(div_lt_iff₀ (mul_pos hτD hsub)).mp hq]

/-- **Proposition A.9, Case 1 (line 754)**: Strict monotonicity of `stationaryFunZeroTauC U τD` on
$(0, 1]$ when $0 < \tau_D \le \frac{b}{a(a - b)}$. -/
theorem strictMonoOn_stationaryFunZeroTauC_of_le {U : Matrix (Fin 2) (Fin 2) ℝ} {τD : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (hac : U 0 0 < U 1 0)
    (hτD : 0 < τD) (hle : τD ≤ U 0 1 / (U 0 0 * (U 0 0 - U 0 1))) :
    StrictMonoOn (stationaryFunZeroTauC U τD) (Set.Ioc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 1)
    ((continuousOn_stationaryFunZeroTauC_Ioi hb hab hac).mono Set.Ioc_subset_Ioi_self)
    fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  have ha : 0 < U 0 0 := hb.trans hab
  have hsub : 0 < U 0 0 - U 0 1 := sub_pos.mpr hab
  have hq_lt : x * ((U 0 0 - U 0 1) * x + U 0 1) < U 0 0 := by
    calc x * ((U 0 0 - U 0 1) * x + U 0 1)
        < 1 * ((U 0 0 - U 0 1) * 1 + U 0 1) :=
          quad_strictMonoOn_Ici hb hab hx.1.le zero_le_one hx.2
      _ = U 0 0 := by ring
  have hle' : U 0 0 ≤ U 0 1 / (τD * (U 0 0 - U 0 1)) := by
    rw [le_div_iff₀ (mul_pos hτD hsub)]
    linarith [(le_div_iff₀ (mul_pos ha hsub)).mp hle]
  exact deriv_stationaryFunZeroTauC_pos_of_quad_lt hb hab hac hτD hx.1 (hq_lt.trans_le hle')

/-- **Proposition A.9, Case 2 (lines 755–758)**: `snowdriftZeroTauCMaximizer U τD ∈ (0, 1)` when
$\tau_D > \frac{b}{a(a - b)}$. -/
theorem snowdriftZeroTauCMaximizer_mem_Ioo {U : Matrix (Fin 2) (Fin 2) ℝ} {τD : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0)
    (hlt : U 0 1 / (U 0 0 * (U 0 0 - U 0 1)) < τD) :
    snowdriftZeroTauCMaximizer U τD ∈ Set.Ioo 0 1 := by
  have ha : 0 < U 0 0 := hb.trans hab
  have hsub : 0 < U 0 0 - U 0 1 := sub_pos.mpr hab
  have hτD : 0 < τD := (div_pos hb (mul_pos ha hsub)).trans hlt
  have hpos := snowdriftZeroTauCMaximizer_pos hb hab hτD
  refine ⟨hpos, ?_⟩
  by_contra hge
  push Not at hge
  have hq_ge : U 0 0 ≤ snowdriftZeroTauCMaximizer U τD *
      ((U 0 0 - U 0 1) * snowdriftZeroTauCMaximizer U τD + U 0 1) := by
    calc U 0 0 = 1 * ((U 0 0 - U 0 1) * 1 + U 0 1) := by ring
      _ ≤ _ := (quad_strictMonoOn_Ici hb hab).monotoneOn zero_le_one hpos.le hge
  rw [snowdriftZeroTauCMaximizer_quad_eq hb hab hτD] at hq_ge
  linarith [(le_div_iff₀ (mul_pos hτD hsub)).mp hq_ge, (div_lt_iff₀ (mul_pos ha hsub)).mp hlt]

/-- **Proposition A.9, Case 2 (lines 755–758)**: Global maximum of `stationaryFunZeroTauC U τD`
over $(0, 1]$ at `snowdriftZeroTauCMaximizer U τD` when $\tau_D > \frac{b}{a(a - b)}$. -/
theorem stationaryFunZeroTauC_le_maximizer {U : Matrix (Fin 2) (Fin 2) ℝ} {τD : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (hac : U 0 0 < U 1 0)
    (hlt : U 0 1 / (U 0 0 * (U 0 0 - U 0 1)) < τD) {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    stationaryFunZeroTauC U τD x ≤
      stationaryFunZeroTauC U τD (snowdriftZeroTauCMaximizer U τD) := by
  have hτD : 0 < τD := (div_pos hb (mul_pos (hb.trans hab) (sub_pos.mpr hab))).trans hlt
  set xMax := snowdriftZeroTauCMaximizer U τD
  have hxMax : xMax ∈ Set.Ioo 0 1 := snowdriftZeroTauCMaximizer_mem_Ioo hb hab hlt
  have hquad_xMax := snowdriftZeroTauCMaximizer_quad_eq hb hab hτD
  rcases le_total x xMax with hle | hge
  · have hmono : StrictMonoOn (stationaryFunZeroTauC U τD) (Set.Ioc 0 xMax) :=
      strictMonoOn_of_deriv_pos (convex_Ioc 0 xMax)
        ((continuousOn_stationaryFunZeroTauC_Ioi hb hab hac).mono Set.Ioc_subset_Ioi_self)
        fun y hy ↦ by
          rw [interior_Ioc] at hy
          exact deriv_stationaryFunZeroTauC_pos_of_quad_lt hb hab hac hτD hy.1
            (hquad_xMax ▸ quad_strictMonoOn_Ici hb hab hy.1.le hxMax.1.le hy.2)
    exact hmono.monotoneOn ⟨hx.1, hle⟩ ⟨hxMax.1, le_rfl⟩ hle
  · have hanti : StrictAntiOn (stationaryFunZeroTauC U τD) (Set.Icc xMax 1) :=
      strictAntiOn_of_deriv_neg (convex_Icc xMax 1)
        ((continuousOn_stationaryFunZeroTauC_Ioi hb hab hac).mono
          (fun y hy ↦ hxMax.1.trans_le hy.1)) fun y hy ↦ by
          rw [interior_Icc] at hy
          exact deriv_stationaryFunZeroTauC_neg_of_quad_gt hb hab hac hτD (hxMax.1.trans hy.1)
            (hquad_xMax ▸ quad_strictMonoOn_Ici hb hab hxMax.1.le (hxMax.1.trans hy.1).le hy.1)
    exact hanti.antitoneOn ⟨le_rfl, hxMax.2.le⟩ ⟨hge, hx.2⟩ hge

private lemma rpow_div_rpow_eq_mul_div_rpow {p q τC τD : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hτ : τC < τD) :
    q ^ (τC / (τC - τD)) / p ^ (τD / (τC - τD)) = p * (p / q) ^ (τC / (τD - τC)) := by
  have hΔ : 0 < τD - τC := sub_pos.mpr hτ
  have hexpC : τC / (τC - τD) = -(τC / (τD - τC)) := by
    rw [← neg_div_neg_eq, neg_sub]; ring
  have hexpD : τD / (τC - τD) = -((τC / (τD - τC)) + 1) := by
    field_simp [hΔ.ne', sub_ne_zero.mpr hτ.ne]; ring
  rw [hexpC, hexpD, Real.rpow_neg hq.le, Real.rpow_neg hp.le, div_inv_eq_mul,
    Real.rpow_add_one hp.ne', Real.div_rpow hp.le hq.le]
  field_simp [(Real.rpow_pos_of_pos hq _).ne']

private lemma stationaryFun_le_stationaryFunZeroTauC_add
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD x : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (hac : U 0 0 < U 1 0) (hd : U 1 1 = 0)
    (hτC0 : 0 ≤ τC) (hτ : τC < τD) (hx : x ∈ Set.Ioc 0 1) :
    stationaryFun U τC τD x ≤
      stationaryFunZeroTauC U τD x +
        ((1 / (τD - τC) - 1 / τD) * Real.log (U 1 0 / U 0 1) +
          U 0 0 * (1 - (U 0 1 / U 1 0) ^ (τC / (τD - τC)))) := by
  have ha : 0 < U 0 0 := hb.trans hab
  have hc : 0 < U 1 0 := ha.trans hac
  have hΔ : 0 < τD - τC := sub_pos.mpr hτ
  have hD : payoffD U x = U 1 0 * x := by rw [payoffD_def, hd, zero_mul, add_zero]
  have hC_ge : U 0 1 ≤ payoffC U x := by
    rw [payoffC_eq_sub_mul_add]; linarith [mul_nonneg (sub_pos.mpr hab).le hx.1.le]
  have hC_le : payoffC U x ≤ U 0 0 := by
    rw [payoffC_eq_sub_mul_add]; linarith [mul_le_mul_of_nonneg_left hx.2 (sub_pos.mpr hab).le]
  have hC_pos : 0 < payoffC U x := hb.trans_le hC_ge
  have hcx_pos : 0 < U 1 0 * x := mul_pos hc hx.1
  have hcx_le : U 1 0 * x ≤ U 1 0 := by
    calc U 1 0 * x ≤ U 1 0 * 1 := mul_le_mul_of_nonneg_left hx.2 hc.le
      _ = U 1 0 := mul_one (U 1 0)
  have hlog_eq : (1 / (τC - τD)) * Real.log (payoffC U x / (U 1 0 * x)) =
      (1 / (τD - τC)) * Real.log (U 1 0 * x / payoffC U x) := by
    have h1 : Real.log (payoffC U x / (U 1 0 * x)) = -Real.log (U 1 0 * x / payoffC U x) := by
      rw [← Real.log_inv, inv_div]
    rw [h1, show τC - τD = -(τD - τC) by ring, div_neg]
    ring
  have hlog_le := Real.log_le_log (div_pos hcx_pos hC_pos) (div_le_div₀ hc.le hcx_le hb hC_ge)
  have hterm1 : (1 / (τD - τC) - 1 / τD) * Real.log (U 1 0 * x / payoffC U x) ≤
      (1 / (τD - τC) - 1 / τD) * Real.log (U 1 0 / U 0 1) :=
    mul_le_mul_of_nonneg_left hlog_le
      (sub_nonneg.mpr (one_div_le_one_div_of_le hΔ (by linarith)))
  have hrpow_ge := Real.rpow_le_rpow (div_nonneg hb.le hc.le)
    (div_le_div₀ hC_pos.le hC_ge hcx_pos hcx_le) (div_nonneg hτC0 hΔ.le)
  have hrpow_le_one := Real.rpow_le_one (div_nonneg hb.le hc.le)
    ((div_le_one hc).mpr (hab.trans hac).le) (div_nonneg hτC0 hΔ.le)
  have hterm2 :
      payoffC U x - (U 1 0 * x) ^ (τC / (τC - τD)) / (payoffC U x) ^ (τD / (τC - τD)) ≤
        U 0 0 * (1 - (U 0 1 / U 1 0) ^ (τC / (τD - τC))) := by
    rw [rpow_div_rpow_eq_mul_div_rpow hC_pos hcx_pos hτ]
    calc payoffC U x - payoffC U x * (payoffC U x / (U 1 0 * x)) ^ (τC / (τD - τC))
        = payoffC U x * (1 - (payoffC U x / (U 1 0 * x)) ^ (τC / (τD - τC))) := by ring
      _ ≤ payoffC U x * (1 - (U 0 1 / U 1 0) ^ (τC / (τD - τC))) :=
          mul_le_mul_of_nonneg_left (by linarith) hC_pos.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hC_le (sub_nonneg.mpr hrpow_le_one)
  rw [stationaryFun_def, stationaryFunZeroTauC_def, hD, ← payoffC_def, hlog_eq]
  linarith

private lemma exists_stationaryFun_neg_of_stationaryFunZeroTauC_le_neg
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τD M : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (hac : U 0 0 < U 1 0) (hd : U 1 1 = 0)
    (hτD : 0 < τD) (hM : M < 0)
    (hF0 : ∀ x ∈ Set.Ioc 0 1, stationaryFunZeroTauC U τD x ≤ M) :
    ∃ δ ∈ Set.Ioo 0 τD, ∀ τC ∈ Set.Ico 0 δ, ∀ x ∈ Set.Ioc 0 1,
      stationaryFun U τC τD x < 0 := by
  have hc : 0 < U 1 0 := (hb.trans hab).trans hac
  set g : ℝ → ℝ := fun τC ↦
    (1 / (τD - τC) - 1 / τD) * Real.log (U 1 0 / U 0 1) +
      U 0 0 * (1 - (U 0 1 / U 1 0) ^ (τC / (τD - τC)))
  have hg0 : g 0 = 0 := by simp [g]
  have hsub_cont : ContinuousAt (fun τC : ℝ ↦ τD - τC) 0 :=
    continuousAt_const.sub continuousAt_id
  have hsub0 : τD - (0 : ℝ) ≠ 0 := by simpa using hτD.ne'
  have hrpow_cont : ContinuousAt (fun τC : ℝ ↦ (U 0 1 / U 1 0) ^ (τC / (τD - τC))) 0 :=
    continuousAt_const.rpow (continuousAt_id.div hsub_cont hsub0) (Or.inl (div_pos hb hc).ne')
  have hg_cont : ContinuousAt g 0 :=
    (((continuousAt_const.div hsub_cont hsub0).sub continuousAt_const).mul
      continuousAt_const).add (continuousAt_const.mul (continuousAt_const.sub hrpow_cont))
  have hmem : g ⁻¹' Set.Iio (-M) ∈ 𝓝 (0 : ℝ) :=
    hg_cont.preimage_mem_nhds (Iio_mem_nhds (by rw [hg0]; linarith))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  set δ := min ε (τD / 2)
  have hδ_pos : 0 < δ := lt_min hε (half_pos hτD)
  have hδ_lt : δ < τD := (min_le_right _ _).trans_lt (half_lt_self hτD)
  refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, fun τC hτC x hx ↦ ?_⟩
  have hτC_lt_ε : dist τC 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hτC.1]
    exact hτC.2.trans_le (min_le_left _ _)
  have hg_lt : g τC < -M := hball hτC_lt_ε
  have hle :=
    stationaryFun_le_stationaryFunZeroTauC_add hb hab hac hd hτC.1 (hτC.2.trans hδ_lt) hx
  linarith [hF0 x hx]

/-- **Proposition A.9(a) (``, limit $\tau_C = 0$)**. -/
theorem stationaryFunZeroTauC_neg_of_prop_smalltauA_a {U : Matrix (Fin 2) (Fin 2) ℝ} {τD : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (hac : U 0 0 < U 1 0)
    (hτD : 0 < τD) (hle : τD ≤ U 0 1 / (U 0 0 * (U 0 0 - U 0 1)))
    (ha1 : 1 < U 0 0) (hτD_gt : Real.log (U 1 0 / U 0 0) / (U 0 0 - 1) < τD)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    stationaryFunZeroTauC U τD x < 0 := by
  have hmono := strictMonoOn_stationaryFunZeroTauC_of_le hb hab hac hτD hle
  have hF1 : stationaryFunZeroTauC U τD 1 < 0 := by
    rw [stationaryFunZeroTauC_def]
    simp only [mul_one, sub_self, mul_zero, add_zero]
    have h1 := (div_lt_iff₀ (sub_pos.mpr ha1)).mp hτD_gt
    have h2 : (1 / τD) * Real.log (U 1 0 / U 0 0) < U 0 0 - 1 := by
      rw [one_div_mul_eq_div, div_lt_iff₀ hτD]; linarith
    linarith
  exact (hmono.monotoneOn hx ⟨zero_lt_one, le_rfl⟩ hx.2).trans_lt hF1

/-- **Proposition A.9(a) (``, small $\tau_C \ge 0$)**. -/
theorem exists_no_interior_root_stationaryFun_of_prop_smalltauA_a
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τD : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (hac : U 0 0 < U 1 0) (hd : U 1 1 = 0)
    (hτD : 0 < τD) (hle : τD ≤ U 0 1 / (U 0 0 * (U 0 0 - U 0 1)))
    (ha1 : 1 < U 0 0) (hτD_gt : Real.log (U 1 0 / U 0 0) / (U 0 0 - 1) < τD) :
    ∃ δ ∈ Set.Ioo 0 τD, ∀ τC ∈ Set.Ico 0 δ, ∀ x ∈ Set.Ioo 0 1,
      stationaryFun U τC τD x < 0 ∧ stationaryFun U τC τD x ≠ 0 := by
  have hmono := strictMonoOn_stationaryFunZeroTauC_of_le hb hab hac hτD hle
  have hF1 := stationaryFunZeroTauC_neg_of_prop_smalltauA_a hb hab hac hτD hle ha1 hτD_gt
    ⟨zero_lt_one, le_rfl⟩
  obtain ⟨δ, hδ, hneg⟩ :=
    exists_stationaryFun_neg_of_stationaryFunZeroTauC_le_neg hb hab hac hd hτD hF1
      (fun x hx ↦ hmono.monotoneOn hx ⟨zero_lt_one, le_rfl⟩ hx.2)
  exact ⟨δ, hδ, fun τC hτC x hx ↦
    ⟨hneg τC hτC x ⟨hx.1, hx.2.le⟩, (hneg τC hτC x ⟨hx.1, hx.2.le⟩).ne⟩⟩

/-- Counterexample to Proposition A.9(b) (``): for
$U = \begin{pmatrix} 3 & 2 \\ 100 & 0 \end{pmatrix}$ and $\tau_D = 1$, all hypotheses of
Proposition A.9(b) hold, yet for every $\tau_C \in [0, 1/2]$ there exists $\bar x \in (0, 1)$
with $F(\bar x) = 0$. -/
theorem counterexample_prop_smalltauA_b :
    let U : Matrix (Fin 2) (Fin 2) ℝ := twoPlayerMatrix 3 2 100 0
    0 < U 0 1 ∧ U 0 1 < U 0 0 ∧ U 0 0 < U 1 0 ∧ U 1 1 = 0 ∧
      U 0 1 / (U 0 0 * (U 0 0 - U 0 1)) < 1 ∧ 1 < U 0 1 ∧
      ∀ τC ∈ Set.Icc (0 : ℝ) (1 / 2),
        ∃ xBar ∈ Set.Ioo 0 1, stationaryFun U τC 1 xBar = 0 := by
  dsimp only
  refine ⟨by simp, by simp; norm_num, by simp; norm_num, by simp, by simp; norm_num, by simp,
    fun τC hτC ↦ ?_⟩
  set U : Matrix (Fin 2) (Fin 2) ℝ := twoPlayerMatrix 3 2 100 0
  have hΔ : 0 < 1 - τC := by linarith [hτC.2]
  have hτ_lt : τC < 1 := by linarith [hτC.2]
  have hF_low : stationaryFun U τC 1 (1 / 100) < 0 := by
    rw [stationaryFun_def]
    have hpC : payoffC U (1 / 100) = 201 / 100 := by
      rw [payoffC_twoPlayerMatrix]; norm_num
    have hpD : payoffD U (1 / 100) = 1 := by
      rw [payoffD_twoPlayerMatrix]; norm_num
    rw [hpC, hpD, div_one, Real.one_rpow]
    have hterm1 : (1 / (τC - 1)) * Real.log (201 / 100) < 0 :=
      mul_neg_of_neg_of_pos (one_div_neg.mpr (by linarith [hτC.2])) (Real.log_pos (by norm_num))
    have hpow : (1 : ℝ) < 1 / (201 / 100 : ℝ) ^ (1 / (τC - 1)) := by
      rw [one_div ((201 / 100 : ℝ) ^ _), ← Real.rpow_neg (by norm_num),
        show -(1 / (τC - 1)) = 1 / (1 - τC) by field_simp [hΔ.ne', sub_ne_zero.mpr hτ_lt.ne]; ring]
      exact Real.one_lt_rpow (by norm_num) (one_div_pos.mpr hΔ)
    linarith
  have hF_high : 0 < stationaryFun U τC 1 (1 / 2) := by
    rw [stationaryFun_def]
    set p : ℝ := 5 / 2
    have hp_pos : 0 < p := by dsimp [p]; norm_num
    have hpC : payoffC U (1 / 2) = p := by
      rw [payoffC_twoPlayerMatrix]; dsimp [p]; norm_num
    have hpD : payoffD U (1 / 2) = 50 := by
      rw [payoffD_twoPlayerMatrix]; norm_num
    rw [hpC, hpD, show p / 50 = (20 : ℝ)⁻¹ by dsimp [p]; norm_num, Real.log_inv]
    have he2_lt : Real.exp 2 < 20 := by
      have h_half : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
        linarith [Real.add_one_lt_exp (x := -1 / 2) (by norm_num)]
      have he_half : Real.exp (1 / 2) < 2 := by
        have hmul := mul_lt_mul_of_pos_right h_half (Real.exp_pos (1 / 2))
        rw [← Real.exp_add] at hmul; norm_num at hmul; linarith
      have he1 : Real.exp 1 < 4 := by
        rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by ring, Real.exp_add]; nlinarith [Real.exp_pos (1 / 2)]
      rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have hlog20 : 2 < Real.log 20 := by
      rw [← Real.log_exp 2]; exact Real.log_lt_log (Real.exp_pos 2) he2_lt
    have hterm1 : 2 < (1 / (τC - 1)) * -Real.log 20 := by
      rw [show (1 / (τC - 1)) * -Real.log 20 = Real.log 20 / (1 - τC) by
        rw [show τC - 1 = -(1 - τC) by ring, div_neg]; ring]
      have h1 : Real.log 20 ≤ Real.log 20 / (1 - τC) := by
        rw [le_div_iff₀ hΔ]; nlinarith [hτC.1]
      linarith
    have hpow_le : (50 : ℝ) ^ (τC / (τC - 1)) / p ^ (1 / (τC - 1)) ≤ p := by
      rw [rpow_div_rpow_eq_mul_div_rpow hp_pos (by norm_num) hτ_lt]
      have hr : (p / 50) ^ (τC / (1 - τC)) ≤ 1 :=
        Real.rpow_le_one (by dsimp [p]; norm_num) (by dsimp [p]; norm_num) (div_nonneg hτC.1 hΔ.le)
      nlinarith [hp_pos]
    dsimp [p] at hpow_le
    linarith
  have hcont : ContinuousOn (stationaryFun U τC 1) (Set.Icc (1 / 100) (1 / 2)) :=
    continuousOn_stationaryFun_of_pos
      (fun x hx ↦ by rw [payoffC_twoPlayerMatrix]; linarith [hx.1, hx.2])
      (fun x hx ↦ by rw [payoffD_twoPlayerMatrix]; linarith [hx.1])
  obtain ⟨xBar, hxBar, hFxBar⟩ :=
    intermediate_value_Ioo (by norm_num : (1 / 100 : ℝ) ≤ 1 / 2) hcont ⟨hF_low, hF_high⟩
  exact ⟨xBar, ⟨by linarith [hxBar.1], by linarith [hxBar.2]⟩, hFxBar⟩

/-- **Repaired Proposition A.9(b) (``)**: Assuming
`stationaryFunZeroTauC U τD (snowdriftZeroTauCMaximizer U τD) < 0` guarantees no interior root
for sufficiently small $\tau_C \ge 0$. -/
theorem exists_no_interior_root_stationaryFun_of_maximizer_neg
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τD : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (hac : U 0 0 < U 1 0) (hd : U 1 1 = 0)
    (hlt : U 0 1 / (U 0 0 * (U 0 0 - U 0 1)) < τD)
    (hmax : stationaryFunZeroTauC U τD (snowdriftZeroTauCMaximizer U τD) < 0) :
    ∃ δ ∈ Set.Ioo 0 τD, ∀ τC ∈ Set.Ico 0 δ, ∀ x ∈ Set.Ioo 0 1,
      stationaryFun U τC τD x < 0 ∧ stationaryFun U τC τD x ≠ 0 := by
  have hτD : 0 < τD := (div_pos hb (mul_pos (hb.trans hab) (sub_pos.mpr hab))).trans hlt
  obtain ⟨δ, hδ, hneg⟩ :=
    exists_stationaryFun_neg_of_stationaryFunZeroTauC_le_neg hb hab hac hd hτD hmax
      (fun x hx ↦ stationaryFunZeroTauC_le_maximizer hb hab hac hlt hx)
  exact ⟨δ, hδ, fun τC hτC x hx ↦
    ⟨hneg τC hτC x ⟨hx.1, hx.2.le⟩, (hneg τC hτC x ⟨hx.1, hx.2.le⟩).ne⟩⟩

/-! ### 2. Remark A.10: Small-$\tau_C$ existence, uniqueness, and two-root upgrades -/

private lemma continuousAt_stationaryFun_tauC_zero
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τD x : ℝ}
    (hτD : τD ≠ 0) (hC : 0 < payoffC U x) (hD : 0 < payoffD U x) :
    ContinuousAt (fun τC ↦ stationaryFun U τC τD x) 0 := by
  have hsub : ContinuousAt (fun τC : ℝ ↦ τC - τD) 0 := continuousAt_id.sub continuousAt_const
  have hsub0 : (0 : ℝ) - τD ≠ 0 := by simpa using hτD
  have h1 : ContinuousAt (fun τC : ℝ ↦
      (1 / (τC - τD)) * Real.log (payoffC U x / payoffD U x) + 1) 0 :=
    ((continuousAt_const.div hsub hsub0).mul continuousAt_const).add continuousAt_const
  have hpD : ContinuousAt (fun τC : ℝ ↦ (payoffD U x) ^ (τC / (τC - τD))) 0 :=
    continuousAt_const.rpow (continuousAt_id.div hsub hsub0) (Or.inl hD.ne')
  have hpC : ContinuousAt (fun τC : ℝ ↦ (payoffC U x) ^ (τD / (τC - τD))) 0 :=
    continuousAt_const.rpow (continuousAt_const.div hsub hsub0) (Or.inl hC.ne')
  have hpowC0 : (payoffC U x) ^ (τD / ((0 : ℝ) - τD)) ≠ 0 := (Real.rpow_pos_of_pos hC _).ne'
  have hrew : (fun τC ↦ stationaryFun U τC τD x) = fun τC ↦
      (1 / (τC - τD)) * Real.log (payoffC U x / payoffD U x) + 1 -
        (payoffD U x) ^ (τC / (τC - τD)) / (payoffC U x) ^ (τD / (τC - τD)) := by
    ext τC; exact stationaryFun_def U τC τD x
  rw [hrew]
  exact h1.sub (hpD.div hpC hpowC0)

private lemma exists_pos_stationaryFun_pos_of_zero
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τD x b_lim : ℝ}
    (hb_lim : 0 < b_lim) (hτD : τD ≠ 0) (hC : 0 < payoffC U x) (hD : 0 < payoffD U x)
    (hpos : 0 < stationaryFun U 0 τD x) :
    ∃ δ ∈ Set.Ioo 0 b_lim, ∀ τC ∈ Set.Ico 0 δ, 0 < stationaryFun U τC τD x := by
  have hmem := (continuousAt_stationaryFun_tauC_zero hτD hC hD).preimage_mem_nhds
    (Ioi_mem_nhds hpos)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  set δ := min ε (b_lim / 2)
  refine ⟨δ, ⟨lt_min hε (half_pos hb_lim), (min_le_right _ _).trans_lt (half_lt_self hb_lim)⟩,
    fun τC hτC ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hτC.1]
  exact hτC.2.trans_le (min_le_left _ _)

private lemma exists_pos_stationaryFun_neg_of_zero
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τD x b_lim : ℝ}
    (hb_lim : 0 < b_lim) (hτD : τD ≠ 0) (hC : 0 < payoffC U x) (hD : 0 < payoffD U x)
    (hneg : stationaryFun U 0 τD x < 0) :
    ∃ δ ∈ Set.Ioo 0 b_lim, ∀ τC ∈ Set.Ico 0 δ, stationaryFun U τC τD x < 0 := by
  have hmem := (continuousAt_stationaryFun_tauC_zero hτD hC hD).preimage_mem_nhds
    (Iio_mem_nhds hneg)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  set δ := min ε (b_lim / 2)
  refine ⟨δ, ⟨lt_min hε (half_pos hb_lim), (min_le_right _ _).trans_lt (half_lt_self hb_lim)⟩,
    fun τC hτC ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hτC.1]
  exact hτC.2.trans_le (min_le_left _ _)

private lemma exists_small_neg_stationaryFunZeroTauC
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τD x_hi : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (hac : U 0 0 < U 1 0) (hτD : 0 < τD)
    (hx_hi : 0 < x_hi) :
    ∃ x₀ ∈ Set.Ioo 0 x_hi, stationaryFunZeroTauC U τD x₀ < 0 := by
  have hc : 0 < U 1 0 := (hb.trans hab).trans hac
  set x₀ := min (x_hi / 2) ((U 0 1 / U 1 0) * Real.exp (-τD))
  have hx₀_pos : 0 < x₀ :=
    lt_min (half_pos hx_hi) (mul_pos (div_pos hb hc) (Real.exp_pos (-τD)))
  have hx₀_lt : x₀ < x_hi := (min_le_left _ _).trans_lt (half_lt_self hx_hi)
  refine ⟨x₀, ⟨hx₀_pos, hx₀_lt⟩, ?_⟩
  rw [stationaryFunZeroTauC_def]
  have hC_gt : U 0 1 < U 0 0 * x₀ + U 0 1 * (1 - x₀) := by
    rw [show U 0 0 * x₀ + U 0 1 * (1 - x₀) = (U 0 0 - U 0 1) * x₀ + U 0 1 by ring]
    linarith [mul_pos (sub_pos.mpr hab) hx₀_pos]
  have hcx_le : U 1 0 * x₀ ≤ U 0 1 * Real.exp (-τD) := by
    calc U 1 0 * x₀ ≤ U 1 0 * ((U 0 1 / U 1 0) * Real.exp (-τD)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
      _ = U 0 1 * Real.exp (-τD) := by field_simp [hc.ne']
  have hdiv_lt : U 1 0 * x₀ / (U 0 0 * x₀ + U 0 1 * (1 - x₀)) < Real.exp (-τD) := by
    rw [div_lt_iff₀ (hb.trans hC_gt)]
    nlinarith [Real.exp_pos (-τD), hC_gt, hcx_le]
  have hlog_lt : Real.log (U 1 0 * x₀ / (U 0 0 * x₀ + U 0 1 * (1 - x₀))) < -τD := by
    rw [← Real.log_exp (-τD)]
    exact Real.log_lt_log (div_pos (mul_pos hc hx₀_pos) (hb.trans hC_gt)) hdiv_lt
  have hterm1 : (1 / τD) * Real.log (U 1 0 * x₀ / (U 0 0 * x₀ + U 0 1 * (1 - x₀))) < -1 := by
    rw [one_div_mul_eq_div, div_lt_iff₀ hτD]; linarith
  linarith [hb.trans hC_gt]

/-- **Remark A.10 (``)**: Unique zero of `stationaryFun U 0 τD` (and
`stationaryFunZeroTauC U τD`) in $(0, 1)$ when $0 < b < a < c$, $d = 0$,
$0 < \tau_D \le \frac{b}{a(a - b)}$, and ($a \le 1$ or $\tau_D < \frac{\ln(c / a)}{a - 1}$). -/
theorem existsUnique_interior_root_stationaryFunZeroTauC
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τD : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (hac : U 0 0 < U 1 0) (hd : U 1 1 = 0)
    (hτD : 0 < τD) (hle : τD ≤ U 0 1 / (U 0 0 * (U 0 0 - U 0 1)))
    (hcond : U 0 0 ≤ 1 ∨ τD < Real.log (U 1 0 / U 0 0) / (U 0 0 - 1)) :
    ∃! xBar, xBar ∈ Set.Ioo 0 1 ∧
      stationaryFunZeroTauC U τD xBar = 0 ∧ stationaryFun U 0 τD xBar = 0 := by
  have ha : 0 < U 0 0 := hb.trans hab
  have hmono := strictMonoOn_stationaryFunZeroTauC_of_le hb hab hac hτD hle
  have hF1 : 0 < stationaryFunZeroTauC U τD 1 := by
    rw [stationaryFunZeroTauC_def]
    simp only [mul_one, sub_self, mul_zero, add_zero]
    have hlog_pos : 0 < Real.log (U 1 0 / U 0 0) := Real.log_pos ((one_lt_div ha).mpr hac)
    rcases le_or_gt (U 0 0) 1 with ha1 | ha1
    · linarith [mul_pos (one_div_pos.mpr hτD) hlog_pos]
    · rcases hcond with ha1' | hτD_lt
      · linarith
      · have h1 := (lt_div_iff₀ (sub_pos.mpr ha1)).mp hτD_lt
        have h2 : U 0 0 - 1 < (1 / τD) * Real.log (U 1 0 / U 0 0) := by
          rw [one_div_mul_eq_div, lt_div_iff₀ hτD]; linarith
        linarith
  obtain ⟨x₁, hx₁, hFx₁⟩ := exists_small_neg_stationaryFunZeroTauC hb hab hac hτD zero_lt_one
  have hcont : ContinuousOn (stationaryFunZeroTauC U τD) (Set.Icc x₁ 1) :=
    (continuousOn_stationaryFunZeroTauC_Ioi hb hab hac).mono (fun y hy ↦ hx₁.1.trans_le hy.1)
  obtain ⟨xBar, hxBar, hFxBar⟩ := intermediate_value_Ioo hx₁.2.le hcont ⟨hFx₁, hF1⟩
  have hxBar_Ioo : xBar ∈ Set.Ioo 0 1 := ⟨hx₁.1.trans hxBar.1, hxBar.2⟩
  refine ⟨xBar, ⟨hxBar_Ioo, hFxBar, (stationaryFun_zero_tauC_eq hd hτD.ne').trans hFxBar⟩,
    fun y ⟨hy, hFy, _⟩ ↦ ?_⟩
  exact hmono.injOn ⟨hy.1, hy.2.le⟩ ⟨hxBar_Ioo.1, hxBar_Ioo.2.le⟩ (hFy.trans hFxBar.symm)

/-- **Remark A.10 (``, Case 1 monotonicity)**: For $0 < b < a < c$, $d = 0$, and
$0 < \tau_D \le \frac{b}{a(a - b)}$, `stationaryFun U τC τD` is strictly increasing on $(0, 1]$
for all $\tau_C \in [0, \tau_D / 2)$. -/
theorem strictMonoOn_stationaryFun_of_le_smallTauC
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (hac : U 0 0 < U 1 0) (hd : U 1 1 = 0)
    (hτD : 0 < τD) (hle : τD ≤ U 0 1 / (U 0 0 * (U 0 0 - U 0 1)))
    (hτC : τC ∈ Set.Ico 0 (τD / 2)) :
    StrictMonoOn (stationaryFun U τC τD) (Set.Ioc 0 1) := by
  rcases eq_or_lt_of_le hτC.1 with rfl | hτC_pos
  · have hmono0 := strictMonoOn_stationaryFunZeroTauC_of_le hb hab hac hτD hle
    intro x hx y hy hxy
    rw [stationaryFun_zero_tauC_eq hd hτD.ne', stationaryFun_zero_tauC_eq hd hτD.ne']
    exact hmono0 hx hy hxy
  · have ha : 0 < U 0 0 := hb.trans hab
    have hc : 0 < U 1 0 := ha.trans hac
    have hτC_lt : τC < τD := hτC.2.trans (half_lt_self hτD)
    have hcont : ContinuousOn (stationaryFun U τC τD) (Set.Ioc 0 1) :=
      continuousOn_stationaryFun_of_pos
        (fun _ hx ↦ payoffC_pos_of_a_pos_Ioc ha hb.le hx)
        (fun _ hx ↦ payoffD_pos_of_c_pos_Ioc hc (by rw [hd]) hx)
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 1) hcont fun x hx ↦ ?_
    rw [interior_Ioc] at hx
    have hC_pos : 0 < payoffC U x := payoffC_pos_of_a_pos ha hb.le hx
    have hC_lt : payoffC U x < U 0 0 := by
      rw [payoffC_eq_sub_mul_add]; linarith [mul_lt_mul_of_pos_left hx.2 (sub_pos.mpr hab)]
    have hD_pos : 0 < payoffD U x := payoffD_pos_of_c_pos hc (by rw [hd]) hx
    have hD_eq : payoffD U x = U 1 0 * x := by rw [payoffD_def, hd, zero_mul, add_zero]
    have hΔ : 0 < τD - τC := sub_pos.mpr hτC_lt
    set p : ℝ := τC / (τD - τC)
    have hp_pos : 0 < p := div_pos hτC_pos hΔ
    have hp_lt : p < 1 := by
      rw [div_lt_one hΔ]; linarith [hτC.2]
    set r : ℝ := payoffC U x / (U 1 0 * x)
    have hr_pos : 0 < r := div_pos hC_pos (mul_pos hc hx.1)
    have hr_lt : r < 1 / x := by
      rw [div_lt_div_iff₀ (mul_pos hc hx.1) hx.1]
      nlinarith [hC_lt.trans hac, hx.1]
    have hr_pow_lt : r ^ p < 1 / x := by
      calc r ^ p ≤ (1 / x) ^ p := Real.rpow_le_rpow hr_pos.le hr_lt.le hp_pos.le
        _ < (1 / x) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt ((one_lt_div hx.1).mpr hx.2) hp_lt
        _ = 1 / x := Real.rpow_one (1 / x)
    have hτD_le : τD * (U 0 0 - U 0 1) ≤ U 0 1 / U 0 0 := by
      have h1 := (le_div_iff₀ (mul_pos ha (sub_pos.mpr hab))).mp hle
      rw [le_div_iff₀ ha]; linarith
    have hbd1 : τD * (U 0 0 - U 0 1) * r ^ p < U 0 1 / (x * payoffC U x) := by
      calc τD * (U 0 0 - U 0 1) * r ^ p
          ≤ (U 0 1 / U 0 0) * r ^ p :=
            mul_le_mul_of_nonneg_right hτD_le (Real.rpow_nonneg hr_pos.le p)
        _ < (U 0 1 / U 0 0) * (1 / x) :=
            mul_lt_mul_of_pos_left hr_pow_lt (div_pos hb ha)
        _ = U 0 1 / (x * U 0 0) := by ring
        _ < U 0 1 / (x * payoffC U x) :=
            div_lt_div_of_pos_left hb (mul_pos hx.1 hC_pos) (mul_lt_mul_of_pos_left hC_lt hx.1)
    have hpow_rew1 : (U 1 0 * x / payoffC U x) ^ (τD / (τC - τD)) = r ^ (1 + p) := by
      rw [show τD / (τC - τD) = -(1 + p) by
            dsimp [p]; field_simp [hΔ.ne', sub_ne_zero.mpr hτC_lt.ne]; ring,
        Real.rpow_neg (div_nonneg (mul_pos hc hx.1).le hC_pos.le),
        ← Real.inv_rpow (div_nonneg (mul_pos hc hx.1).le hC_pos.le), inv_div]
    have hpow_rew2 : (U 1 0 * x / payoffC U x) * r ^ (1 + p) = r ^ p := by
      rw [Real.rpow_add hr_pos, Real.rpow_one]
      dsimp [r]
      field_simp [hc.ne', hx.1.ne', hC_pos.ne']
    have hinner_eq :
        (U 0 0 * U 1 1 - U 0 1 * U 1 0) / (payoffC U x * payoffD U x) +
          (τC * (U 1 1 - U 1 0) + τD * (U 0 0 - U 0 1) * (payoffD U x / payoffC U x)) *
            (payoffD U x / payoffC U x) ^ (τD / (τC - τD)) =
          τD * (U 0 0 - U 0 1) * r ^ p -
            (U 0 1 / (x * payoffC U x) + τC * U 1 0 * r ^ (1 + p)) := by
      rw [hd, hD_eq, hpow_rew1]
      calc (U 0 0 * 0 - U 0 1 * U 1 0) / (payoffC U x * (U 1 0 * x)) +
            (τC * (0 - U 1 0) + τD * (U 0 0 - U 0 1) * (U 1 0 * x / payoffC U x)) * r ^ (1 + p)
          = -(U 0 1 / (x * payoffC U x)) - τC * U 1 0 * r ^ (1 + p) +
              τD * (U 0 0 - U 0 1) * ((U 1 0 * x / payoffC U x) * r ^ (1 + p)) := by
            field_simp [hc.ne', hx.1.ne', hC_pos.ne']; ring
        _ = τD * (U 0 0 - U 0 1) * r ^ p -
              (U 0 1 / (x * payoffC U x) + τC * U 1 0 * r ^ (1 + p)) := by
            rw [hpow_rew2]; ring
    rw [(hasDerivAt_stationaryFun hτC_lt.ne hC_pos hD_pos).deriv, hinner_eq]
    have hpos_extra : 0 < τC * U 1 0 * r ^ (1 + p) :=
      mul_pos (mul_pos hτC_pos hc) (Real.rpow_pos_of_pos hr_pos _)
    exact mul_pos_of_neg_of_neg (one_div_neg.mpr (sub_neg.mpr hτC_lt)) (by linarith)

/-- **Remark A.10 (``, Case 1 small-$\tau_C$ upgrade)**: For $0 < b < a < c$,
$d = 0$, $0 < \tau_D \le \frac{b}{a(a - b)}$, and either $a \le 1$ or
$\tau_D < \frac{\ln(c / a)}{a - 1}$, there exists $\delta \in (0, \tau_D / 2)$ such that for every
$\tau_C \in [0, \delta)$, `stationaryFun U τC τD` has a unique interior root $\bar x \in (0, 1)$.
-/
theorem existsUnique_interior_root_stationaryFun_of_le_smallTauC
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τD : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (hac : U 0 0 < U 1 0) (hd : U 1 1 = 0)
    (hτD : 0 < τD) (hle : τD ≤ U 0 1 / (U 0 0 * (U 0 0 - U 0 1)))
    (hcond : U 0 0 ≤ 1 ∨ τD < Real.log (U 1 0 / U 0 0) / (U 0 0 - 1)) :
    ∃ δ ∈ Set.Ioo 0 (τD / 2), ∀ τC ∈ Set.Ico 0 δ,
      ∃! xBar, xBar ∈ Set.Ioo 0 1 ∧ stationaryFun U τC τD xBar = 0 := by
  have ha : 0 < U 0 0 := hb.trans hab
  have hc : 0 < U 1 0 := ha.trans hac
  obtain ⟨x₁, hx₁, hFx₁_0⟩ := exists_small_neg_stationaryFunZeroTauC hb hab hac hτD zero_lt_one
  have hFx₁_neg0 : stationaryFun U 0 τD x₁ < 0 := by
    rwa [stationaryFun_zero_tauC_eq hd hτD.ne']
  have hF1_pos0 : 0 < stationaryFun U 0 τD 1 := by
    rw [stationaryFun_zero_tauC_eq hd hτD.ne', stationaryFunZeroTauC_def]
    simp only [mul_one, sub_self, mul_zero, add_zero]
    have hlog_pos : 0 < Real.log (U 1 0 / U 0 0) := Real.log_pos ((one_lt_div ha).mpr hac)
    rcases le_or_gt (U 0 0) 1 with ha1 | ha1
    · linarith [mul_pos (one_div_pos.mpr hτD) hlog_pos]
    · rcases hcond with ha1' | hτD_lt
      · linarith
      · have h1 := (lt_div_iff₀ (sub_pos.mpr ha1)).mp hτD_lt
        have h2 : U 0 0 - 1 < (1 / τD) * Real.log (U 1 0 / U 0 0) := by
          rw [one_div_mul_eq_div, lt_div_iff₀ hτD]; linarith
        linarith
  have hCx₁ : 0 < payoffC U x₁ := payoffC_pos_of_a_pos ha hb.le hx₁
  have hDx₁ : 0 < payoffD U x₁ := payoffD_pos_of_c_pos hc (by rw [hd]) hx₁
  have hC1 : 0 < payoffC U 1 := by simpa using ha
  have hD1 : 0 < payoffD U 1 := by simpa using hc
  obtain ⟨δ₁, hδ₁, hneg₁⟩ := exists_pos_stationaryFun_neg_of_zero
    (half_pos hτD) hτD.ne' hCx₁ hDx₁ hFx₁_neg0
  obtain ⟨δ₂, hδ₂, hpos₁⟩ := exists_pos_stationaryFun_pos_of_zero
    (half_pos hτD) hτD.ne' hC1 hD1 hF1_pos0
  set δ := min δ₁ δ₂
  refine ⟨δ, ⟨lt_min hδ₁.1 hδ₂.1, (min_le_left _ _).trans_lt hδ₁.2⟩, fun τC hτC ↦ ?_⟩
  have hτC_half : τC ∈ Set.Ico 0 (τD / 2) :=
    ⟨hτC.1, hτC.2.trans ((min_le_left _ _).trans_lt hδ₁.2)⟩
  have hmono := strictMonoOn_stationaryFun_of_le_smallTauC hb hab hac hd hτD hle hτC_half
  have hneg_x₁ := hneg₁ τC ⟨hτC.1, hτC.2.trans_le (min_le_left _ _)⟩
  have hpos_1 := hpos₁ τC ⟨hτC.1, hτC.2.trans_le (min_le_right _ _)⟩
  have hcont : ContinuousOn (stationaryFun U τC τD) (Set.Icc x₁ 1) :=
    continuousOn_stationaryFun_of_pos
      (fun y hy ↦ payoffC_pos_of_a_pos_Ioc ha hb.le ⟨hx₁.1.trans_le hy.1, hy.2⟩)
      (fun y hy ↦ payoffD_pos_of_c_pos_Ioc hc (by rw [hd]) ⟨hx₁.1.trans_le hy.1, hy.2⟩)
  obtain ⟨xBar, hxBar, hFxBar⟩ := intermediate_value_Ioo hx₁.2.le hcont ⟨hneg_x₁, hpos_1⟩
  have hxBar_Ioo : xBar ∈ Set.Ioo 0 1 := ⟨hx₁.1.trans hxBar.1, hxBar.2⟩
  refine ⟨xBar, ⟨hxBar_Ioo, hFxBar⟩, fun y ⟨hy, hFy⟩ ↦ ?_⟩
  exact hmono.injOn ⟨hy.1, hy.2.le⟩ ⟨hxBar_Ioo.1, hxBar_Ioo.2.le⟩ (hFy.trans hFxBar.symm)

private def smallTauCDerivFactor (U : Matrix (Fin 2) (Fin 2) ℝ) (τC τD x : ℝ) : ℝ :=
  let p := τC / (τD - τC)
  U 0 1 + τC * (U 1 0) ^ (-p) * x ^ (-p) * (payoffC U x) ^ (2 + p) -
    τD * (U 0 0 - U 0 1) * (U 1 0) ^ (-p) * x ^ (1 - p) * (payoffC U x) ^ (1 + p)

private lemma hasDerivAt_stationaryFun_eq_smallTauCDerivFactor
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD x : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (hac : U 0 0 < U 1 0) (hd : U 1 1 = 0)
    (hτD : 0 < τD) (hτC0 : 0 ≤ τC) (hτC_lt : τC < τD) (hx : 0 < x) :
    HasDerivAt (stationaryFun U τC τD)
      ((1 / ((τD - τC) * x * payoffC U x)) * smallTauCDerivFactor U τC τD x) x := by
  have ha : 0 < U 0 0 := hb.trans hab
  have hc : 0 < U 1 0 := ha.trans hac
  have hC_pos : 0 < payoffC U x := by
    rw [payoffC_eq_sub_mul_add]; exact add_pos (mul_pos (sub_pos.mpr hab) hx) hb
  rcases eq_or_lt_of_le hτC0 with rfl | hτC_pos
  · have hfn : stationaryFun U 0 τD = stationaryFunZeroTauC U τD :=
      funext (fun y ↦ stationaryFun_zero_tauC_eq hd hτD.ne')
    rw [hfn]
    convert hasDerivAt_stationaryFunZeroTauC hb hab hac hx using 1
    dsimp only [smallTauCDerivFactor]
    simp only [zero_div, neg_zero, Real.rpow_zero, sub_zero, add_zero, Real.rpow_one, zero_mul,
      mul_one, payoffC_eq_sub_mul_add]
    have hC_ne : (U 0 0 - U 0 1) * x + U 0 1 ≠ 0 := by
      rw [← payoffC_eq_sub_mul_add]; exact hC_pos.ne'
    field_simp [hτD.ne', hx.ne', hC_ne]
  · have hD_pos : 0 < payoffD U x := by
      rw [payoffD_def, hd, zero_mul, add_zero]; exact mul_pos hc hx
    have hD_eq : payoffD U x = U 1 0 * x := by rw [payoffD_def, hd, zero_mul, add_zero]
    have hΔ : 0 < τD - τC := sub_pos.mpr hτC_lt
    convert hasDerivAt_stationaryFun hτC_lt.ne hC_pos hD_pos using 1
    set p : ℝ := τC / (τD - τC)
    dsimp only [smallTauCDerivFactor]
    change (1 / ((τD - τC) * x * payoffC U x)) *
        (U 0 1 + τC * (U 1 0) ^ (-p) * x ^ (-p) * (payoffC U x) ^ (2 + p) -
          τD * (U 0 0 - U 0 1) * (U 1 0) ^ (-p) * x ^ (1 - p) * (payoffC U x) ^ (1 + p)) =
      (1 / (τC - τD)) *
        ((U 0 0 * U 1 1 - U 0 1 * U 1 0) / (payoffC U x * payoffD U x) +
          (τC * (U 1 1 - U 1 0) + τD * (U 0 0 - U 0 1) * (payoffD U x / payoffC U x)) *
            (payoffD U x / payoffC U x) ^ (τD / (τC - τD)))
    rw [hd, hD_eq]
    have hexp : τD / (τC - τD) = -(1 + p) := by
      dsimp [p]; field_simp [hΔ.ne', sub_ne_zero.mpr hτC_lt.ne]; ring
    have hpow_base : (U 1 0 * x / payoffC U x) ^ (-(1 + p)) =
        (payoffC U x) ^ (1 + p) / ((U 1 0) ^ (1 + p) * x ^ (1 + p)) := by
      rw [Real.rpow_neg (div_nonneg (mul_pos hc hx).le hC_pos.le),
        ← Real.inv_rpow (div_nonneg (mul_pos hc hx).le hC_pos.le), inv_div,
        Real.div_rpow hC_pos.le (mul_pos hc hx).le, Real.mul_rpow hc.le hx.le]
    rw [hexp, hpow_base, Real.rpow_add hc, Real.rpow_add hx, Real.rpow_one,
      show (2 : ℝ) + p = 1 + (1 + p) by ring, Real.rpow_add hC_pos, Real.rpow_one,
      show (1 : ℝ) - p = 1 + (-p) by ring, Real.rpow_add hx, Real.rpow_one,
      Real.rpow_neg hc.le, Real.rpow_neg hx.le]
    have hc_p : (U 1 0) ^ p ≠ 0 := (Real.rpow_pos_of_pos hc p).ne'
    have hx_p : x ^ p ≠ 0 := (Real.rpow_pos_of_pos hx p).ne'
    have hC_p : (payoffC U x) ^ (1 + p) ≠ 0 := (Real.rpow_pos_of_pos hC_pos (1 + p)).ne'
    field_simp [hΔ.ne', sub_ne_zero.mpr hτC_lt.ne, hc.ne', hx.ne', hC_pos.ne', hc_p, hx_p, hC_p]
    ring

private lemma strictAntiOn_smallTauCDerivFactor
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (hac : U 0 0 < U 1 0)
    (hτD : 0 < τD) (hτC0 : 0 ≤ τC) (hτC_lt : τC < τD / 4) :
    StrictAntiOn (smallTauCDerivFactor U τC τD) (Set.Ioc 0 1) := by
  have ha : 0 < U 0 0 := hb.trans hab
  have hc : 0 < U 1 0 := ha.trans hac
  have hτC_lt_D : τC < τD := hτC_lt.trans (by linarith)
  have hΔ : 0 < τD - τC := sub_pos.mpr hτC_lt_D
  set p : ℝ := τC / (τD - τC)
  have hC_pos : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < payoffC U x :=
    fun _ hx ↦ payoffC_pos_of_a_pos_Ioc ha hb.le hx
  have hcont : ContinuousOn (smallTauCDerivFactor U τC τD) (Set.Ioc 0 1) := by
    have hfn : smallTauCDerivFactor U τC τD = fun x ↦
        U 0 1 + τC * (U 1 0) ^ (-p) * x ^ (-p) * (payoffC U x) ^ (2 + p) -
          τD * (U 0 0 - U 0 1) * (U 1 0) ^ (-p) * x ^ (1 - p) * (payoffC U x) ^ (1 + p) := rfl
    rw [hfn]
    have hx_np : ContinuousOn (fun x : ℝ ↦ x ^ (-p)) (Set.Ioc 0 1) :=
      continuousOn_id.rpow_const (fun x hx ↦ Or.inl hx.1.ne')
    have hx_1p : ContinuousOn (fun x : ℝ ↦ x ^ (1 - p)) (Set.Ioc 0 1) :=
      continuousOn_id.rpow_const (fun x hx ↦ Or.inl hx.1.ne')
    have hC_2p : ContinuousOn (fun x : ℝ ↦ (payoffC U x) ^ (2 + p)) (Set.Ioc 0 1) :=
      (continuous_payoffC U).continuousOn.rpow_const (fun x hx ↦ Or.inl (hC_pos x hx).ne')
    have hC_1p : ContinuousOn (fun x : ℝ ↦ (payoffC U x) ^ (1 + p)) (Set.Ioc 0 1) :=
      (continuous_payoffC U).continuousOn.rpow_const (fun x hx ↦ Or.inl (hC_pos x hx).ne')
    exact (continuousOn_const.add
      (((continuousOn_const.mul hx_np).mul hC_2p))).sub
      ((continuousOn_const.mul hx_1p).mul hC_1p)
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) hcont fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  have hCx : 0 < payoffC U x := hC_pos x ⟨hx.1, hx.2.le⟩
  have hdx_np : HasDerivAt (fun y : ℝ ↦ y ^ (-p)) (-p * x ^ (-p - 1)) x := by
    simpa using Real.hasDerivAt_rpow_const (p := -p) (Or.inl hx.1.ne')
  have hdx_1p : HasDerivAt (fun y : ℝ ↦ y ^ (1 - p)) ((1 - p) * x ^ (1 - p - 1)) x := by
    simpa using Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hx.1.ne')
  have hdC_2p : HasDerivAt (fun y : ℝ ↦ (payoffC U y) ^ (2 + p))
      ((U 0 0 - U 0 1) * (2 + p) * (payoffC U x) ^ (2 + p - 1)) x :=
    (hasDerivAt_payoffC U x).rpow_const (p := 2 + p) (Or.inl hCx.ne')
  have hdC_1p : HasDerivAt (fun y : ℝ ↦ (payoffC U y) ^ (1 + p))
      ((U 0 0 - U 0 1) * (1 + p) * (payoffC U x) ^ (1 + p - 1)) x :=
    (hasDerivAt_payoffC U x).rpow_const (p := 1 + p) (Or.inl hCx.ne')
  have hd1 := (hdx_np.mul hdC_2p).const_mul (τC * (U 1 0) ^ (-p))
  have hd2 := (hdx_1p.mul hdC_1p).const_mul (τD * (U 0 0 - U 0 1) * (U 1 0) ^ (-p))
  have hd_all : HasDerivAt (smallTauCDerivFactor U τC τD)
      ((τC * (U 1 0) ^ (-p)) *
        ((-p * x ^ (-p - 1)) * (payoffC U x) ^ (2 + p) +
          x ^ (-p) * ((2 + p) * (payoffC U x) ^ (2 + p - 1) * (U 0 0 - U 0 1))) -
       (τD * (U 0 0 - U 0 1) * (U 1 0) ^ (-p)) *
        (((1 - p) * x ^ (1 - p - 1)) * (payoffC U x) ^ (1 + p) +
          x ^ (1 - p) * ((1 + p) * (payoffC U x) ^ (1 + p - 1) * (U 0 0 - U 0 1)))) x := by
    have hfn : smallTauCDerivFactor U τC τD = fun y ↦
        U 0 1 + (τC * (U 1 0) ^ (-p)) * (y ^ (-p) * (payoffC U y) ^ (2 + p)) -
          (τD * (U 0 0 - U 0 1) * (U 1 0) ^ (-p)) *
            (y ^ (1 - p) * (payoffC U y) ^ (1 + p)) := by
      ext y; dsimp only [smallTauCDerivFactor]; ring
    rw [hfn]
    convert ((hasDerivAt_const x (U 0 1)).add hd1).sub hd2 using 1
    ring
  rw [hd_all.deriv]
  rw [show (2 : ℝ) + p - 1 = 1 + p by ring, show (1 : ℝ) - p - 1 = -p by ring,
    show (1 : ℝ) + p - 1 = p by ring]
  have hp0 : 0 ≤ p := div_nonneg hτC0 hΔ.le
  have hp_lt : p < 1 / 3 := by
    rw [div_lt_div_iff₀ hΔ (by norm_num)]; linarith [hτC_lt]
  have hcoeff : τC * (2 + p) < τD * (1 - p) := by
    have h1 : τC * (2 + p) < (τD / 4) * (7 / 3) := by nlinarith
    have h2 : (2 / 3 : ℝ) * τD < τD * (1 - p) := by nlinarith
    linarith
  have hterm_neg :
      (τC * (U 1 0) ^ (-p)) * ((-p * x ^ (-p - 1)) * (payoffC U x) ^ (2 + p)) ≤ 0 := by
    have h1 : 0 ≤ τC * (U 1 0) ^ (-p) := mul_nonneg hτC0 (Real.rpow_nonneg hc.le _)
    have h2 : (-p * x ^ (-p - 1)) * (payoffC U x) ^ (2 + p) ≤ 0 := by
      have : 0 ≤ x ^ (-p - 1) * (payoffC U x) ^ (2 + p) :=
        mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg hCx.le _)
      nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  have hterm_pos : 0 < (τD * (U 0 0 - U 0 1) * (U 1 0) ^ (-p)) *
      (x ^ (1 - p) * ((1 + p) * (payoffC U x) ^ p * (U 0 0 - U 0 1))) := by
    have hc_pow : 0 < (U 1 0) ^ (-p) := Real.rpow_pos_of_pos hc _
    have hx_pow : 0 < x ^ (1 - p) := Real.rpow_pos_of_pos hx.1 _
    have hC_pow : 0 < (payoffC U x) ^ p := Real.rpow_pos_of_pos hCx _
    have hsub : 0 < U 0 0 - U 0 1 := sub_pos.mpr hab
    have h1p : 0 < 1 + p := by linarith
    positivity
  have hcommon : 0 < (U 0 0 - U 0 1) * (U 1 0) ^ (-p) * x ^ (-p) * (payoffC U x) ^ (1 + p) := by
    have hsub : 0 < U 0 0 - U 0 1 := sub_pos.mpr hab
    have hc_pow : 0 < (U 1 0) ^ (-p) := Real.rpow_pos_of_pos hc _
    have hx_pow : 0 < x ^ (-p) := Real.rpow_pos_of_pos hx.1 _
    have hC_pow : 0 < (payoffC U x) ^ (1 + p) := Real.rpow_pos_of_pos hCx _
    positivity
  have hdiff_neg : (τC * (2 + p) - τD * (1 - p)) *
      ((U 0 0 - U 0 1) * (U 1 0) ^ (-p) * x ^ (-p) * (payoffC U x) ^ (1 + p)) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hcoeff) hcommon
  linarith

private lemma stationaryFun_continuousOn_Ioc_zero_d
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (hac : U 0 0 < U 1 0) (hd : U 1 1 = 0) :
    ContinuousOn (stationaryFun U τC τD) (Set.Ioc 0 1) :=
  continuousOn_stationaryFun_of_pos
    (fun _ hx ↦ payoffC_pos_of_a_pos_Ioc (hb.trans hab) hb.le hx)
    (fun _ hx ↦ payoffD_pos_of_c_pos_Ioc ((hb.trans hab).trans hac) (by rw [hd]) hx)

private lemma eq_of_roots_of_smallTauCDerivFactor_one_pos
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (hac : U 0 0 < U 1 0) (hd : U 1 1 = 0)
    (hτD : 0 < τD) (hτC0 : 0 ≤ τC) (hτC_lt : τC < τD / 4)
    (hF1 : 0 < stationaryFun U τC τD 1)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1)
    (hFr₁ : stationaryFun U τC τD r₁ = 0) (hFr₂ : stationaryFun U τC τD r₂ = 0) :
    r₁ = r₂ := by
  by_contra hne
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · exact this hr₂ hr₁ hFr₂ hFr₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hτC_lt_D : τC < τD := hτC_lt.trans (by linarith)
  have hcont := stationaryFun_continuousOn_Ioc_zero_d hb hab hac hd (τC := τC) (τD := τD)
  have hdiff₂ : DifferentiableOn ℝ (stationaryFun U τC τD) (Set.Ioo r₂ 1) :=
    fun y hy ↦ (hasDerivAt_stationaryFun_eq_smallTauCDerivFactor hb hab hac hd hτD hτC0 hτC_lt_D
      (hr₂.1.trans hy.1)).differentiableAt.differentiableWithinAt
  obtain ⟨s₁, hs₁, hds₁⟩ := exists_deriv_eq_zero hlt
    (hcont.mono (fun _ hy ↦ ⟨hr₁.1.trans_le hy.1, hy.2.trans hr₂.2.le⟩))
    (hFr₁.trans hFr₂.symm)
  obtain ⟨s₂, hs₂, hds₂⟩ := exists_deriv_eq_slope (stationaryFun U τC τD) hr₂.2
    (hcont.mono (fun _ hy ↦ ⟨hr₂.1.trans_le hy.1, hy.2⟩)) hdiff₂
  have hs₁_pos : 0 < s₁ := hr₁.1.trans hs₁.1
  have hs₂_pos : 0 < s₂ := hr₂.1.trans hs₂.1
  have hCs₁ : 0 < payoffC U s₁ :=
    payoffC_pos_of_a_pos (hb.trans hab) hb.le ⟨hs₁_pos, hs₁.2.trans hr₂.2⟩
  have hCs₂ : 0 < payoffC U s₂ :=
    payoffC_pos_of_a_pos (hb.trans hab) hb.le ⟨hs₂_pos, hs₂.2⟩
  have hg₁ : smallTauCDerivFactor U τC τD s₁ = 0 := by
    have hderiv := (hasDerivAt_stationaryFun_eq_smallTauCDerivFactor hb hab hac hd hτD hτC0 hτC_lt_D
      hs₁_pos).deriv
    rw [hds₁] at hderiv
    have hfac : (1 / ((τD - τC) * s₁ * payoffC U s₁)) ≠ 0 :=
      one_div_ne_zero (mul_ne_zero (mul_ne_zero (sub_pos.mpr hτC_lt_D).ne' hs₁_pos.ne') hCs₁.ne')
    exact (mul_eq_zero.mp hderiv.symm).resolve_left hfac
  have hg₂ : 0 < smallTauCDerivFactor U τC τD s₂ := by
    have hderiv := (hasDerivAt_stationaryFun_eq_smallTauCDerivFactor hb hab hac hd hτD hτC0 hτC_lt_D
      hs₂_pos).deriv
    have hslope_pos : 0 < (stationaryFun U τC τD 1 - stationaryFun U τC τD r₂) / (1 - r₂) := by
      rw [hFr₂, sub_zero]; exact div_pos hF1 (sub_pos.mpr hr₂.2)
    rw [← hds₂] at hslope_pos
    rw [hderiv] at hslope_pos
    have hfac_pos : 0 < 1 / ((τD - τC) * s₂ * payoffC U s₂) :=
      one_div_pos.mpr (mul_pos (mul_pos (sub_pos.mpr hτC_lt_D) hs₂_pos) hCs₂)
    exact pos_of_mul_pos_right hslope_pos hfac_pos.le
  have hanti := strictAntiOn_smallTauCDerivFactor hb hab hac hτD hτC0 hτC_lt
  have hlt_s := hanti ⟨hs₁_pos, (hs₁.2.trans hr₂.2).le⟩ ⟨hs₂_pos, hs₂.2.le⟩
    (hs₁.2.trans hs₂.1)
  linarith

private lemma at_most_two_roots_of_smallTauCDerivFactor
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (hac : U 0 0 < U 1 0) (hd : U 1 1 = 0)
    (hτD : 0 < τD) (hτC0 : 0 ≤ τC) (hτC_lt : τC < τD / 4)
    {r₁ r₂ r : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1)
    (h12 : r₁ < r₂)
    (hFr₁ : stationaryFun U τC τD r₁ = 0) (hFr₂ : stationaryFun U τC τD r₂ = 0)
    (hFr : stationaryFun U τC τD r = 0) :
    r = r₁ ∨ r = r₂ := by
  by_contra hne
  push Not at hne
  have hτC_lt_D : τC < τD := hτC_lt.trans (by linarith)
  have hcont := stationaryFun_continuousOn_Ioc_zero_d hb hab hac hd (τC := τC) (τD := τD)
  have hanti := strictAntiOn_smallTauCDerivFactor hb hab hac hτD hτC0 hτC_lt
  have hrolle : ∀ {y₁ y₂ : ℝ}, y₁ ∈ Set.Ioo 0 1 → y₂ ∈ Set.Ioo 0 1 → y₁ < y₂ →
      stationaryFun U τC τD y₁ = 0 → stationaryFun U τC τD y₂ = 0 →
      ∃ s ∈ Set.Ioo y₁ y₂, smallTauCDerivFactor U τC τD s = 0 := by
    intro y₁ y₂ hy₁ hy₂ hy₁₂ hFy₁ hFy₂
    obtain ⟨s, hs, hds⟩ := exists_deriv_eq_zero hy₁₂
      (hcont.mono (fun _ hz ↦ ⟨hy₁.1.trans_le hz.1, hz.2.trans hy₂.2.le⟩))
      (hFy₁.trans hFy₂.symm)
    have hs_pos : 0 < s := hy₁.1.trans hs.1
    have hCs : 0 < payoffC U s :=
      payoffC_pos_of_a_pos (hb.trans hab) hb.le ⟨hs_pos, hs.2.trans hy₂.2⟩
    have hderiv := (hasDerivAt_stationaryFun_eq_smallTauCDerivFactor hb hab hac hd hτD hτC0 hτC_lt_D
      hs_pos).deriv
    rw [hds] at hderiv
    have hfac : (1 / ((τD - τC) * s * payoffC U s)) ≠ 0 :=
      one_div_ne_zero (mul_ne_zero (mul_ne_zero (sub_pos.mpr hτC_lt_D).ne' hs_pos.ne') hCs.ne')
    exact ⟨s, hs, (mul_eq_zero.mp hderiv.symm).resolve_left hfac⟩
  rcases lt_or_gt_of_ne hne.1 with hlt₁ | hgt₁
  · obtain ⟨s₁, hs₁, hgs₁⟩ := hrolle hr hr₁ hlt₁ hFr hFr₁
    obtain ⟨s₂, hs₂, hgs₂⟩ := hrolle hr₁ hr₂ h12 hFr₁ hFr₂
    have hlt_s := hanti ⟨hr.1.trans hs₁.1, (hs₁.2.trans hr₁.2).le⟩
      ⟨hr₁.1.trans hs₂.1, (hs₂.2.trans hr₂.2).le⟩ (hs₁.2.trans hs₂.1)
    linarith
  · rcases lt_or_gt_of_ne hne.2 with hlt₂ | hgt₂
    · obtain ⟨s₁, hs₁, hgs₁⟩ := hrolle hr₁ hr hgt₁ hFr₁ hFr
      obtain ⟨s₂, hs₂, hgs₂⟩ := hrolle hr hr₂ hlt₂ hFr hFr₂
      have hlt_s := hanti ⟨hr₁.1.trans hs₁.1, (hs₁.2.trans hr.2).le⟩
        ⟨hr.1.trans hs₂.1, (hs₂.2.trans hr₂.2).le⟩ (hs₁.2.trans hs₂.1)
      linarith
    · obtain ⟨s₁, hs₁, hgs₁⟩ := hrolle hr₁ hr₂ h12 hFr₁ hFr₂
      obtain ⟨s₂, hs₂, hgs₂⟩ := hrolle hr₂ hr hgt₂ hFr₂ hFr
      have hlt_s := hanti ⟨hr₁.1.trans hs₁.1, (hs₁.2.trans hr₂.2).le⟩
        ⟨hr₂.1.trans hs₂.1, (hs₂.2.trans hr.2).le⟩ (hs₁.2.trans hs₂.1)
      linarith

/-- **Remark A.10 (``, Case 2 with $a > 1$ and explicit intermediate point)**:
For $0 < b < a < c$, $d = 0$, $a > 1$, $\tau_D > \max\left(\frac{b}{a(a - b)},
\frac{\ln(c / a)}{a - 1}\right)$, and an intermediate point $x_1 \in (0, 1)$ with
$F_0(x_1) > 0$, there exists $\delta \in (0, \tau_D / 4)$ such that for every
$\tau_C \in [0, \delta)$, `stationaryFun U τC τD` has **exactly two** roots in $(0, 1)$. -/
theorem exists_two_interior_roots_stationaryFun_of_gt_one_at
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τD x₁ : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (hac : U 0 0 < U 1 0) (hd : U 1 1 = 0)
    (ha1 : 1 < U 0 0)
    (hτD_gt : max (U 0 1 / (U 0 0 * (U 0 0 - U 0 1)))
      (Real.log (U 1 0 / U 0 0) / (U 0 0 - 1)) < τD)
    (hx₁ : x₁ ∈ Set.Ioo 0 1) (hFx₁_pos : 0 < stationaryFunZeroTauC U τD x₁) :
    ∃ δ ∈ Set.Ioo 0 (τD / 4), ∀ τC ∈ Set.Ico 0 δ,
      ∃ r₁ ∈ Set.Ioo 0 1, ∃ r₂ ∈ Set.Ioo 0 1, r₁ < r₂ ∧
        stationaryFun U τC τD r₁ = 0 ∧ stationaryFun U τC τD r₂ = 0 ∧
        ∀ r ∈ Set.Ioo 0 1, stationaryFun U τC τD r = 0 → r = r₁ ∨ r = r₂ := by
  have ha : 0 < U 0 0 := hb.trans hab
  have hc : 0 < U 1 0 := ha.trans hac
  have hτD : 0 < τD := lt_of_le_of_lt
    (le_trans (div_nonneg hb.le (mul_nonneg ha.le (sub_pos.mpr hab).le)) (le_max_left _ _))
    hτD_gt
  have hτD_log : Real.log (U 1 0 / U 0 0) / (U 0 0 - 1) < τD :=
    (le_max_right _ _).trans_lt hτD_gt
  obtain ⟨x₀, hx₀, hFx₀_neg⟩ := exists_small_neg_stationaryFunZeroTauC hb hab hac hτD hx₁.1
  have hFx₀_neg0 : stationaryFun U 0 τD x₀ < 0 := by
    rwa [stationaryFun_zero_tauC_eq hd hτD.ne']
  have hFx₁_pos0 : 0 < stationaryFun U 0 τD x₁ := by
    rwa [stationaryFun_zero_tauC_eq hd hτD.ne']
  have hF1_neg0 : stationaryFun U 0 τD 1 < 0 := by
    rw [stationaryFun_zero_tauC_eq hd hτD.ne', stationaryFunZeroTauC_def]
    simp only [mul_one, sub_self, mul_zero, add_zero]
    have h1 := (div_lt_iff₀ (sub_pos.mpr ha1)).mp hτD_log
    have h2 : (1 / τD) * Real.log (U 1 0 / U 0 0) < U 0 0 - 1 := by
      rw [one_div_mul_eq_div, div_lt_iff₀ hτD]; linarith
    linarith
  have hx₀_Ioo : x₀ ∈ Set.Ioo 0 1 := ⟨hx₀.1, hx₀.2.trans hx₁.2⟩
  have hCx₀ : 0 < payoffC U x₀ := payoffC_pos_of_a_pos ha hb.le hx₀_Ioo
  have hDx₀ : 0 < payoffD U x₀ := payoffD_pos_of_c_pos hc (by rw [hd]) hx₀_Ioo
  have hCx₁ : 0 < payoffC U x₁ := payoffC_pos_of_a_pos ha hb.le hx₁
  have hDx₁ : 0 < payoffD U x₁ := payoffD_pos_of_c_pos hc (by rw [hd]) hx₁
  have hC1 : 0 < payoffC U 1 := by simpa using ha
  have hD1 : 0 < payoffD U 1 := by simpa using hc
  have hquarter : 0 < τD / 4 := by linarith
  obtain ⟨δ₀, hδ₀, hneg₀⟩ :=
    exists_pos_stationaryFun_neg_of_zero hquarter hτD.ne' hCx₀ hDx₀ hFx₀_neg0
  obtain ⟨δ₁, hδ₁, hpos₁⟩ :=
    exists_pos_stationaryFun_pos_of_zero hquarter hτD.ne' hCx₁ hDx₁ hFx₁_pos0
  obtain ⟨δ₂, hδ₂, hneg₂⟩ :=
    exists_pos_stationaryFun_neg_of_zero hquarter hτD.ne' hC1 hD1 hF1_neg0
  set δ := min δ₀ (min δ₁ δ₂)
  refine ⟨δ, ⟨lt_min hδ₀.1 (lt_min hδ₁.1 hδ₂.1), (min_le_left _ _).trans_lt hδ₀.2⟩,
    fun τC hτC ↦ ?_⟩
  have hτC_lt : τC < τD / 4 := hτC.2.trans ((min_le_left _ _).trans_lt hδ₀.2)
  have hFx₀ := hneg₀ τC ⟨hτC.1, hτC.2.trans_le (min_le_left _ _)⟩
  have hFx₁ := hpos₁ τC ⟨hτC.1, hτC.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hF1 := hneg₂ τC ⟨hτC.1, hτC.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hcont := stationaryFun_continuousOn_Ioc_zero_d hb hab hac hd (τC := τC) (τD := τD)
  obtain ⟨r₁, hr₁, hFr₁⟩ := intermediate_value_Ioo hx₀.2.le
    (hcont.mono (fun _ hy ↦ ⟨hx₀.1.trans_le hy.1, hy.2.trans hx₁.2.le⟩)) ⟨hFx₀, hFx₁⟩
  obtain ⟨r₂, hr₂, hFr₂⟩ := intermediate_value_Ioo' hx₁.2.le
    (hcont.mono (fun _ hy ↦ ⟨hx₁.1.trans_le hy.1, hy.2⟩)) ⟨hF1, hFx₁⟩
  have hr₁_Ioo : r₁ ∈ Set.Ioo 0 1 := ⟨hx₀.1.trans hr₁.1, hr₁.2.trans hx₁.2⟩
  have hr₂_Ioo : r₂ ∈ Set.Ioo 0 1 := ⟨hx₁.1.trans hr₂.1, hr₂.2⟩
  exact ⟨r₁, hr₁_Ioo, r₂, hr₂_Ioo, hr₁.2.trans hr₂.1, hFr₁, hFr₂, fun r hr hFr ↦
    at_most_two_roots_of_smallTauCDerivFactor hb hab hac hd hτD hτC.1 hτC_lt
      hr₁_Ioo hr₂_Ioo hr (hr₁.2.trans hr₂.1) hFr₁ hFr₂ hFr⟩

/-- **Remark A.10 (``, Case 2 with $a > 1$ and $b < 1$, asymptotic version)**:
For $0 < b < 1 < a < c$ and $d = 0$, for every sufficiently large $\tau_D$ there exists
$\delta \in (0, \tau_D / 4)$ such that for all $\tau_C \in [0, \delta)$, `stationaryFun U τC τD`
has **exactly two** roots in $(0, 1)$. -/
theorem exists_two_interior_roots_stationaryFun_of_gt_one
    {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hb : 0 < U 0 1) (hb1 : U 0 1 < 1) (ha1 : 1 < U 0 0) (hac : U 0 0 < U 1 0) (hd : U 1 1 = 0) :
    ∃ T > max (U 0 1 / (U 0 0 * (U 0 0 - U 0 1)))
        (Real.log (U 1 0 / U 0 0) / (U 0 0 - 1)),
      ∀ τD ≥ T, ∃ δ ∈ Set.Ioo 0 (τD / 4), ∀ τC ∈ Set.Ico 0 δ,
        ∃ r₁ ∈ Set.Ioo 0 1, ∃ r₂ ∈ Set.Ioo 0 1, r₁ < r₂ ∧
          stationaryFun U τC τD r₁ = 0 ∧ stationaryFun U τC τD r₂ = 0 ∧
          ∀ r ∈ Set.Ioo 0 1, stationaryFun U τC τD r = 0 → r = r₁ ∨ r = r₂ := by
  have hab : U 0 1 < U 0 0 := hb1.trans ha1
  have hc : 0 < U 1 0 := (hb.trans hab).trans hac
  set x₁ := min (1 / 2 : ℝ) ((1 - U 0 1) / (2 * (U 0 0 - U 0 1)))
  have hx₁_pos : 0 < x₁ :=
    lt_min (by norm_num) (div_pos (sub_pos.mpr hb1) (mul_pos (by norm_num) (sub_pos.mpr hab)))
  have hx₁_lt : x₁ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hCx₁_lt : payoffC U x₁ < 1 := by
    rw [payoffC_eq_sub_mul_add]
    have hle := mul_le_mul_of_nonneg_left
      (min_le_right (1 / 2 : ℝ) ((1 - U 0 1) / (2 * (U 0 0 - U 0 1)))) (sub_pos.mpr hab).le
    have h2 : (U 0 0 - U 0 1) * ((1 - U 0 1) / (2 * (U 0 0 - U 0 1))) = (1 - U 0 1) / 2 := by
      field_simp [(sub_pos.mpr hab).ne']
    linarith
  have hCx₁_pos : 0 < payoffC U x₁ := payoffC_pos_of_a_pos (hb.trans hab) hb.le ⟨hx₁_pos, hx₁_lt⟩
  set L := Real.log (U 1 0 * x₁ / payoffC U x₁)
  set M := 1 - payoffC U x₁
  have hM : 0 < M := sub_pos.mpr hCx₁_lt
  set T₀ := max (U 0 1 / (U 0 0 * (U 0 0 - U 0 1))) (Real.log (U 1 0 / U 0 0) / (U 0 0 - 1))
  set T := max T₀ (max 0 ((-L) / M)) + 1
  refine ⟨T, by linarith [le_max_left T₀ (max 0 ((-L) / M))], fun τD hτD ↦ ?_⟩
  have hτD_T₀ : T₀ < τD := by linarith [le_max_left T₀ (max 0 ((-L) / M))]
  have hτD_pos : 0 < τD := by
    linarith [le_max_right T₀ (max 0 ((-L) / M)), le_max_left 0 ((-L) / M)]
  have hτD_LM : (-L) / M < τD := by
    linarith [le_max_right T₀ (max 0 ((-L) / M)), le_max_right 0 ((-L) / M)]
  have hFx₁ : 0 < stationaryFunZeroTauC U τD x₁ := by
    rw [stationaryFunZeroTauC_def, ← payoffC_def, add_sub_assoc]
    have h1 : -M < (1 / τD) * L := by
      have h2 := (div_lt_iff₀ hM).mp hτD_LM
      rw [one_div_mul_eq_div, lt_div_iff₀ hτD_pos]
      linarith
    dsimp only [L, M] at h1
    linarith
  exact exists_two_interior_roots_stationaryFun_of_gt_one_at hb hab hac hd ha1 hτD_T₀
    ⟨hx₁_pos, hx₁_lt⟩ hFx₁

/-- **Remark A.10 (``, $a \le 1$ unique-root theorem)**: For $0 < b < a \le 1$,
$a < c$, $d = 0$, and every $\tau_D > 0$, there exists $\delta \in (0, \tau_D / 4)$ such that for
all $\tau_C \in [0, \delta)$, `stationaryFun U τC τD` has a **unique** root in $(0, 1)$. -/
theorem existsUnique_interior_root_stationaryFun_of_le_one
    {U : Matrix (Fin 2) (Fin 2) ℝ} {τD : ℝ}
    (hb : 0 < U 0 1) (hab : U 0 1 < U 0 0) (ha1 : U 0 0 ≤ 1) (hac : U 0 0 < U 1 0)
    (hd : U 1 1 = 0) (hτD : 0 < τD) :
    ∃ δ ∈ Set.Ioo 0 (τD / 4), ∀ τC ∈ Set.Ico 0 δ,
      ∃! xBar, xBar ∈ Set.Ioo 0 1 ∧ stationaryFun U τC τD xBar = 0 := by
  have ha : 0 < U 0 0 := hb.trans hab
  have hc : 0 < U 1 0 := ha.trans hac
  obtain ⟨x₀, hx₀, hFx₀_neg⟩ := exists_small_neg_stationaryFunZeroTauC hb hab hac hτD zero_lt_one
  have hFx₀_neg0 : stationaryFun U 0 τD x₀ < 0 := by
    rwa [stationaryFun_zero_tauC_eq hd hτD.ne']
  have hF1_pos0 : 0 < stationaryFun U 0 τD 1 := by
    rw [stationaryFun_zero_tauC_eq hd hτD.ne', stationaryFunZeroTauC_def]
    simp only [mul_one, sub_self, mul_zero, add_zero]
    have hlog_pos : 0 < Real.log (U 1 0 / U 0 0) := Real.log_pos ((one_lt_div ha).mpr hac)
    linarith [mul_pos (one_div_pos.mpr hτD) hlog_pos]
  have hCx₀ : 0 < payoffC U x₀ := payoffC_pos_of_a_pos ha hb.le hx₀
  have hDx₀ : 0 < payoffD U x₀ := payoffD_pos_of_c_pos hc (by rw [hd]) hx₀
  have hC1 : 0 < payoffC U 1 := by simpa using ha
  have hD1 : 0 < payoffD U 1 := by simpa using hc
  have hquarter : 0 < τD / 4 := by linarith
  obtain ⟨δ₀, hδ₀, hneg₀⟩ :=
    exists_pos_stationaryFun_neg_of_zero hquarter hτD.ne' hCx₀ hDx₀ hFx₀_neg0
  obtain ⟨δ₁, hδ₁, hpos₁⟩ :=
    exists_pos_stationaryFun_pos_of_zero hquarter hτD.ne' hC1 hD1 hF1_pos0
  set δ := min δ₀ δ₁
  refine ⟨δ, ⟨lt_min hδ₀.1 hδ₁.1, (min_le_left _ _).trans_lt hδ₀.2⟩, fun τC hτC ↦ ?_⟩
  have hτC_lt : τC < τD / 4 := hτC.2.trans ((min_le_left _ _).trans_lt hδ₀.2)
  have hFx₀ := hneg₀ τC ⟨hτC.1, hτC.2.trans_le (min_le_left _ _)⟩
  have hF1 := hpos₁ τC ⟨hτC.1, hτC.2.trans_le (min_le_right _ _)⟩
  have hcont := stationaryFun_continuousOn_Ioc_zero_d hb hab hac hd (τC := τC) (τD := τD)
  obtain ⟨xBar, hxBar, hFxBar⟩ := intermediate_value_Ioo hx₀.2.le
    (hcont.mono (fun _ hy ↦ ⟨hx₀.1.trans_le hy.1, hy.2⟩)) ⟨hFx₀, hF1⟩
  have hxBar_Ioo : xBar ∈ Set.Ioo 0 1 := ⟨hx₀.1.trans hxBar.1, hxBar.2⟩
  refine ⟨xBar, ⟨hxBar_Ioo, hFxBar⟩, fun y ⟨hy, hFy⟩ ↦ ?_⟩
  exact eq_of_roots_of_smallTauCDerivFactor_one_pos hb hab hac hd hτD hτC.1 hτC_lt
    hF1 hy hxBar_Ioo hFy hFxBar

/-- Disproof of the reversed $a < 1$ claim in Remark A.10 (line 793): for
$U = \begin{pmatrix} 3/4 & 1/2 \\ 2 & 0 \end{pmatrix}$, all conditions of Remark A.10 with
$a < 1$ and $b < 1$ hold ($b / (a(a - b)) = 8 / 3 < 3$), yet for *every* $\tau_D > 0$,
`stationaryFunZeroTauC U τD` has a unique root in $(0, 1)$ and there exists
$\delta \in (0, \tau_D / 4)$ such that `stationaryFun U τC τD` has a unique root in $(0, 1)$ for
all $\tau_C \in [0, \delta)$. -/
theorem counterexample_rem_d0_a_lt_one :
    let U : Matrix (Fin 2) (Fin 2) ℝ := twoPlayerMatrix (3 / 4) (1 / 2) 2 0
    0 < U 0 1 ∧ U 0 1 < U 0 0 ∧ U 0 0 < U 1 0 ∧ U 1 1 = 0 ∧ U 0 0 < 1 ∧ U 0 1 < 1 ∧
      U 0 1 / (U 0 0 * (U 0 0 - U 0 1)) = 8 / 3 ∧ (8 / 3 : ℝ) < 3 ∧
      ∀ τD : ℝ, 0 < τD →
        (∃! xBar, xBar ∈ Set.Ioo 0 1 ∧ stationaryFunZeroTauC U τD xBar = 0 ∧
          stationaryFun U 0 τD xBar = 0) ∧
        (∃ δ ∈ Set.Ioo 0 (τD / 4), ∀ τC ∈ Set.Ico 0 δ,
          ∃! xBar, xBar ∈ Set.Ioo 0 1 ∧ stationaryFun U τC τD xBar = 0) := by
  dsimp only
  set U : Matrix (Fin 2) (Fin 2) ℝ := twoPlayerMatrix (3 / 4) (1 / 2) 2 0
  have hb : 0 < U 0 1 := by simp [U]
  have hab : U 0 1 < U 0 0 := by simp [U]; norm_num
  have hac : U 0 0 < U 1 0 := by simp [U]; norm_num
  have hd : U 1 1 = 0 := by simp [U]
  have ha1 : U 0 0 ≤ 1 := by simp [U]; norm_num
  refine ⟨hb, hab, hac, hd, by simp [U]; norm_num, by simp [U]; norm_num,
    by simp [U]; norm_num, by norm_num, fun τD hτD ↦ ?_⟩
  obtain ⟨δ, hδ, huniq⟩ := existsUnique_interior_root_stationaryFun_of_le_one
    hb hab ha1 hac hd hτD
  obtain ⟨xBar, hxBar, huniq0⟩ := huniq 0 ⟨le_rfl, hδ.1⟩
  refine ⟨⟨xBar, ⟨hxBar.1, (stationaryFun_zero_tauC_eq hd hτD.ne').symm.trans hxBar.2,
    hxBar.2⟩, fun y ⟨hy, _, hFy⟩ ↦ huniq0 y ⟨hy, hFy⟩⟩, δ, hδ, huniq⟩

/-! ### 3. Equation (A.5) (``) and line 800 multi-root erratum -/

/-- **Equation (A.5) (``, line 798)**: Equivalence of $F(1) = 0$ with the implicit
critical delay relation for $\tau_C < \tau_D$. -/
theorem stationaryFun_one_eq_zero_iff_tauC {U : Matrix (Fin 2) (Fin 2) ℝ} {τC τD : ℝ}
    (ha : 0 < U 0 0) (hac : U 0 0 < U 1 0) (hτ : τC < τD)
    (harg : 0 < Real.log (U 1 0 / U 0 0) / (U 0 0 * (τD - τC)) + 1 / U 0 0) :
    stationaryFun U τC τD 1 = 0 ↔
      τC = -((τD - τC) *
        Real.log (Real.log (U 1 0 / U 0 0) / (U 0 0 * (τD - τC)) + 1 / U 0 0)) /
        Real.log (U 1 0 / U 0 0) := by
  have hc : 0 < U 1 0 := ha.trans hac
  have hΔ : 0 < τD - τC := sub_pos.mpr hτ
  have hΔ_ne : τD - τC ≠ 0 := hΔ.ne'
  have hca_pos : 0 < U 1 0 / U 0 0 := div_pos hc ha
  have hlog_pos : 0 < Real.log (U 1 0 / U 0 0) := Real.log_pos ((one_lt_div ha).mpr hac)
  rw [stationaryFun_def, payoffC_one, payoffD_one]
  have hlog_rew : (1 / (τC - τD)) * Real.log (U 0 0 / U 1 0) =
      Real.log (U 1 0 / U 0 0) / (τD - τC) := by
    have h1 : Real.log (U 0 0 / U 1 0) = -Real.log (U 1 0 / U 0 0) := by
      rw [← Real.log_inv, inv_div]
    rw [h1, show τC - τD = -(τD - τC) by ring, div_neg]
    ring
  have hpow_rew : U 1 0 ^ (τC / (τC - τD)) / U 0 0 ^ (τD / (τC - τD)) =
      U 0 0 * (U 1 0 / U 0 0) ^ (-τC / (τD - τC)) := by
    rw [rpow_div_rpow_eq_mul_div_rpow ha hc hτ, neg_div, Real.rpow_neg hca_pos.le,
      ← Real.inv_rpow hca_pos.le, inv_div]
  rw [hlog_rew, hpow_rew]
  set R := Real.log (U 1 0 / U 0 0) / (U 0 0 * (τD - τC)) + 1 / U 0 0
  have hstep1 : Real.log (U 1 0 / U 0 0) / (τD - τC) + 1 -
      U 0 0 * (U 1 0 / U 0 0) ^ (-τC / (τD - τC)) = 0 ↔
      (U 1 0 / U 0 0) ^ (-τC / (τD - τC)) = R := by
    have hR : Real.log (U 1 0 / U 0 0) / (τD - τC) + 1 = U 0 0 * R := by
      dsimp [R]; field_simp [ha.ne', hΔ_ne]
    rw [hR]
    exact ⟨fun h ↦ mul_left_cancel₀ ha.ne' (by linarith), fun h ↦ by rw [h, sub_self]⟩
  rw [hstep1]
  have hrpow_pos : 0 < (U 1 0 / U 0 0) ^ (-τC / (τD - τC)) := Real.rpow_pos_of_pos hca_pos _
  have hstep2 : (U 1 0 / U 0 0) ^ (-τC / (τD - τC)) = R ↔
      (-τC / (τD - τC)) * Real.log (U 1 0 / U 0 0) = Real.log R :=
    ⟨fun h ↦ by have hlog := congrArg Real.log h; rwa [Real.log_rpow hca_pos] at hlog,
      fun h ↦ by rw [← Real.exp_log hrpow_pos, ← Real.exp_log harg, Real.log_rpow hca_pos, h]⟩
  rw [hstep2]
  constructor <;> intro h <;> { field_simp [hΔ_ne, hlog_pos.ne'] at h ⊢; linarith }

/-- Specialization of `stationaryFun_one_eq_zero_iff_tauC` to `snowdriftMatrix1`
($U_2 = \begin{pmatrix} 4 & 3 \\ 5 & 0 \end{pmatrix}$, with $a = 4$ and $c = 5$,
Equation (A.5)). -/
theorem stationaryFun_snowdriftMatrix1_one_eq_zero_iff_tauC {τC τD : ℝ} (hτ : τC < τD) :
    stationaryFun snowdriftMatrix1 τC τD 1 = 0 ↔
      τC = -((τD - τC) *
        Real.log (Real.log (snowdriftMatrix1 1 0 / snowdriftMatrix1 0 0) /
          (4 * (τD - τC)) + 1 / snowdriftMatrix1 0 0)) /
        Real.log (snowdriftMatrix1 1 0 / snowdriftMatrix1 0 0) := by
  have ha : 0 < snowdriftMatrix1 0 0 := by simp
  have hac : snowdriftMatrix1 0 0 < snowdriftMatrix1 1 0 := by simp; norm_num
  have hlog_pos : 0 < Real.log (snowdriftMatrix1 1 0 / snowdriftMatrix1 0 0) :=
    Real.log_pos (by simp; norm_num)
  have harg : 0 < Real.log (snowdriftMatrix1 1 0 / snowdriftMatrix1 0 0) /
      (snowdriftMatrix1 0 0 * (τD - τC)) + 1 / snowdriftMatrix1 0 0 :=
    add_pos (div_pos hlog_pos (mul_pos ha (sub_pos.mpr hτ))) (one_div_pos.mpr ha)
  simpa using stationaryFun_one_eq_zero_iff_tauC ha hac hτ harg

private lemma exists_tauC_crit_snowdriftMatrix2_two :
    ∃ τC_crit ∈ Set.Ioo (0 : ℝ) (3 / 2),
      stationaryFun snowdriftMatrix2 τC_crit 2 1 = 0 := by
  have hF0 : stationaryFun snowdriftMatrix2 0 2 1 < 0 := by
    rw [stationaryFun_zero_tauC_eq (by simp) (by norm_num), stationaryFunZeroTauC_def]
    simp only [snowdriftMatrix2_one_zero, snowdriftMatrix2_zero_zero, snowdriftMatrix2_zero_one,
      mul_one, sub_self, mul_zero, add_zero]
    have hlog_lt : Real.log ((59 / 20 : ℝ) / 2) < 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (by norm_num)
        (by linarith [Real.add_one_lt_exp (x := 1) one_ne_zero])
    linarith
  have hF_three_halves : 0 < stationaryFun snowdriftMatrix2 (3 / 2) 2 1 := by
    rw [stationaryFun_def, payoffC_one, payoffD_one]
    simp only [snowdriftMatrix2_zero_zero, snowdriftMatrix2_one_zero]
    have hlog_pos : 0 < Real.log ((59 / 20 : ℝ) / 2) := Real.log_pos (by norm_num)
    have hlog_rew : (1 / ((3 / 2 : ℝ) - 2)) * Real.log (2 / (59 / 20)) =
        2 * Real.log ((59 / 20 : ℝ) / 2) := by
      have h1 : Real.log (2 / (59 / 20 : ℝ)) = -Real.log ((59 / 20 : ℝ) / 2) := by
        rw [← Real.log_inv, inv_div]
      rw [h1, show (3 / 2 : ℝ) - 2 = -(1 / 2) by ring]
      ring
    have hpow_rew : (59 / 20 : ℝ) ^ ((3 / 2 : ℝ) / ((3 / 2 : ℝ) - 2)) /
        (2 : ℝ) ^ ((2 : ℝ) / ((3 / 2 : ℝ) - 2)) = 16 * (20 / 59 : ℝ) ^ 3 := by
      rw [show (3 / 2 : ℝ) / ((3 / 2 : ℝ) - 2) = -3 by norm_num,
        show (2 : ℝ) / ((3 / 2 : ℝ) - 2) = -4 by norm_num,
        Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), inv_div,
        Real.rpow_neg (by norm_num), div_inv_eq_mul,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [hlog_rew, hpow_rew]
    linarith [hlog_pos, show (16 * (20 / 59 : ℝ) ^ 3) < 1 by norm_num]
  have hcont : ContinuousOn (fun τC ↦ stationaryFun snowdriftMatrix2 τC 2 1)
      (Set.Icc 0 (3 / 2)) := by
    have hfn : (fun τC ↦ stationaryFun snowdriftMatrix2 τC 2 1) = fun τC ↦
        (1 / (τC - 2)) * Real.log (2 / (59 / 20)) + 1 -
          (59 / 20 : ℝ) ^ (τC / (τC - 2)) / (2 : ℝ) ^ (2 / (τC - 2)) := by
      ext τC
      rw [stationaryFun_def, payoffC_one, payoffD_one]
      simp only [snowdriftMatrix2_zero_zero, snowdriftMatrix2_one_zero]
    rw [hfn]
    have hsub : ContinuousOn (fun τC : ℝ ↦ τC - 2) (Set.Icc 0 (3 / 2)) :=
      (continuous_id.sub continuous_const).continuousOn
    have hsub_ne : ∀ τC ∈ Set.Icc (0 : ℝ) (3 / 2), τC - 2 ≠ 0 := fun τC hτC ↦ by linarith [hτC.2]
    have h1 : ContinuousOn (fun τC : ℝ ↦ (1 / (τC - 2)) * Real.log (2 / (59 / 20)) + 1)
        (Set.Icc 0 (3 / 2)) :=
      ((continuousOn_const.div hsub hsub_ne).mul continuousOn_const).add continuousOn_const
    have hpD : ContinuousOn (fun τC : ℝ ↦ (59 / 20 : ℝ) ^ (τC / (τC - 2)))
        (Set.Icc 0 (3 / 2)) :=
      continuousOn_const.rpow (continuousOn_id.div hsub hsub_ne) (fun _ _ ↦ Or.inl (by norm_num))
    have hpC : ContinuousOn (fun τC : ℝ ↦ (2 : ℝ) ^ (2 / (τC - 2)))
        (Set.Icc 0 (3 / 2)) :=
      continuousOn_const.rpow (continuousOn_const.div hsub hsub_ne) (fun _ _ ↦ Or.inl (by norm_num))
    exact h1.sub (hpD.div hpC (fun τC _ ↦ (Real.rpow_pos_of_pos (by norm_num) _).ne'))
  exact intermediate_value_Ioo (by norm_num) hcont ⟨hF0, hF_three_halves⟩

/-- Counterexample showing that the hardcoded constant $4$ in Equation (A.5) (``,
line 798) fails for `snowdriftMatrix2` ($a = 2$, $c = 59 / 20$): there exists
$\tau_C^* \in (0, 3 / 2)$ solving $F(1) = 0$ at $\tau_D = 2$, and for every $\tau_C < 2$
solving $F(1) = 0$, replacing $a = 2$ by $4$ breaks the equation. -/
theorem counterexample_tauAstar_hardcoded_four :
    (∃ τC_crit ∈ Set.Ioo (0 : ℝ) (3 / 2), stationaryFun snowdriftMatrix2 τC_crit 2 1 = 0) ∧
      ∀ τC < (2 : ℝ), stationaryFun snowdriftMatrix2 τC 2 1 = 0 →
        τC ≠ -((2 - τC) *
          Real.log (Real.log (snowdriftMatrix2 1 0 / snowdriftMatrix2 0 0) /
            (4 * (2 - τC)) + 1 / snowdriftMatrix2 0 0)) /
          Real.log (snowdriftMatrix2 1 0 / snowdriftMatrix2 0 0) := by
  refine ⟨exists_tauC_crit_snowdriftMatrix2_two, fun τC hτ hF1 ↦ ?_⟩
  have ha : 0 < snowdriftMatrix2 0 0 := by simp
  have hac : snowdriftMatrix2 0 0 < snowdriftMatrix2 1 0 := by simp; norm_num
  have hlog_pos : 0 < Real.log (snowdriftMatrix2 1 0 / snowdriftMatrix2 0 0) :=
    Real.log_pos (by simp; norm_num)
  have hΔ : 0 < 2 - τC := sub_pos.mpr hτ
  have harg2 : 0 < Real.log (snowdriftMatrix2 1 0 / snowdriftMatrix2 0 0) /
      (snowdriftMatrix2 0 0 * (2 - τC)) + 1 / snowdriftMatrix2 0 0 :=
    add_pos (div_pos hlog_pos (mul_pos ha hΔ)) (one_div_pos.mpr ha)
  have harg4 : 0 < Real.log (snowdriftMatrix2 1 0 / snowdriftMatrix2 0 0) /
      (4 * (2 - τC)) + 1 / snowdriftMatrix2 0 0 :=
    add_pos (div_pos hlog_pos (mul_pos (by norm_num) hΔ)) (one_div_pos.mpr ha)
  have htrue := (stationaryFun_one_eq_zero_iff_tauC ha hac hτ harg2).mp hF1
  have hlt_arg : Real.log (snowdriftMatrix2 1 0 / snowdriftMatrix2 0 0) / (4 * (2 - τC)) +
      1 / snowdriftMatrix2 0 0 <
      Real.log (snowdriftMatrix2 1 0 / snowdriftMatrix2 0 0) / (snowdriftMatrix2 0 0 * (2 - τC)) +
      1 / snowdriftMatrix2 0 0 := by
    have hmul : snowdriftMatrix2 0 0 * (2 - τC) < 4 * (2 - τC) := by
      simp only [snowdriftMatrix2_zero_zero]; linarith
    linarith [div_lt_div_of_pos_left hlog_pos (mul_pos ha hΔ) hmul]
  have hlog_lt := Real.log_lt_log harg4 hlt_arg
  have hneg_lt : -((2 - τC) *
      Real.log (Real.log (snowdriftMatrix2 1 0 / snowdriftMatrix2 0 0) /
        (snowdriftMatrix2 0 0 * (2 - τC)) + 1 / snowdriftMatrix2 0 0)) /
      Real.log (snowdriftMatrix2 1 0 / snowdriftMatrix2 0 0) <
      -((2 - τC) *
        Real.log (Real.log (snowdriftMatrix2 1 0 / snowdriftMatrix2 0 0) /
          (4 * (2 - τC)) + 1 / snowdriftMatrix2 0 0)) /
        Real.log (snowdriftMatrix2 1 0 / snowdriftMatrix2 0 0) := by
    apply div_lt_div_of_pos_right _ hlog_pos
    nlinarith [hΔ]
  linarith

/-- Disproof of the line 800 claim ("for $\tau_C < \tau_C^*$ there exists no interior stationary
state"): for `snowdriftMatrix2` at $\tau_D = 2$, the critical threshold $\tau_C^*(2)$ satisfies
$\tau_C^*(2) \in (0, 3 / 2)$, yet at $\tau_C = 0 < \tau_C^*(2)$ we have $F_0(1 / 100) < 0$,
$F_0(1 / 5) > 0$, and $F_0(1) < 0$, yielding **two distinct** interior stationary states in
$(0, 1)$. -/
theorem counterexample_below_tauAstar_two_roots :
    stationaryFunZeroTauC snowdriftMatrix2 2 (1 / 100) < 0 ∧
      0 < stationaryFunZeroTauC snowdriftMatrix2 2 (1 / 5) ∧
      stationaryFunZeroTauC snowdriftMatrix2 2 1 < 0 ∧
      (∃ x₁ ∈ Set.Ioo (1 / 100 : ℝ) (1 / 5), ∃ x₂ ∈ Set.Ioo (1 / 5 : ℝ) 1,
        x₁ < x₂ ∧ x₁ ∈ Set.Ioo 0 1 ∧ x₂ ∈ Set.Ioo 0 1 ∧
        stationaryFun snowdriftMatrix2 0 2 x₁ = 0 ∧
        stationaryFun snowdriftMatrix2 0 2 x₂ = 0) ∧
      ∃ τC_crit ∈ Set.Ioo (0 : ℝ) (3 / 2),
        stationaryFun snowdriftMatrix2 τC_crit 2 1 = 0 := by
  have hF_low : stationaryFunZeroTauC snowdriftMatrix2 2 (1 / 100) < 0 := by
    rw [stationaryFunZeroTauC_def]
    simp only [snowdriftMatrix2_one_zero, snowdriftMatrix2_zero_zero, snowdriftMatrix2_zero_one]
    have h_half : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
      linarith [Real.add_one_lt_exp (x := -1 / 2) (by norm_num)]
    have he_half : Real.exp (1 / 2) < 2 := by
      have hmul := mul_lt_mul_of_pos_right h_half (Real.exp_pos (1 / 2))
      rw [← Real.exp_add] at hmul; norm_num at hmul; linarith
    have he1 : Real.exp 1 < 4 := by
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by ring, Real.exp_add]; nlinarith [Real.exp_pos (1 / 2)]
    have h_exp_neg1 : (1 / 4 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) he1
    have hratio : (59 / 20 : ℝ) * (1 / 100) / (2 * (1 / 100) + 1 / 2 * (1 - 1 / 100)) =
        59 / 1030 := by norm_num
    have hlog_lt : Real.log (59 / 1030 : ℝ) < -1 := by
      rw [← Real.log_exp (-1)]
      exact Real.log_lt_log (by norm_num) (by linarith)
    rw [hratio]
    linarith
  have hF_mid : 0 < stationaryFunZeroTauC snowdriftMatrix2 2 (1 / 5) := by
    rw [stationaryFunZeroTauC_def]
    simp only [snowdriftMatrix2_one_zero, snowdriftMatrix2_zero_zero, snowdriftMatrix2_zero_one]
    have hexp_lt : Real.exp (-2 / 5) < 5 / 7 := by
      have h25 : (7 / 5 : ℝ) < Real.exp (2 / 5) := by
        linarith [Real.add_one_lt_exp (x := 2 / 5) (by norm_num)]
      rw [show (-2 : ℝ) / 5 = -(2 / 5) by ring, Real.exp_neg,
        show (5 / 7 : ℝ) = (7 / 5 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by norm_num) h25
    have hratio : (59 / 20 : ℝ) * (1 / 5) / (2 * (1 / 5) + 1 / 2 * (1 - 1 / 5)) = 59 / 80 := by
      norm_num
    have hlog_gt : -2 / 5 < Real.log (59 / 80 : ℝ) := by
      rw [← Real.log_exp (-2 / 5)]
      exact Real.log_lt_log (Real.exp_pos _) (by linarith)
    rw [hratio]
    linarith
  have hF_one : stationaryFunZeroTauC snowdriftMatrix2 2 1 < 0 := by
    rw [stationaryFunZeroTauC_def]
    simp only [snowdriftMatrix2_one_zero, snowdriftMatrix2_zero_zero, snowdriftMatrix2_zero_one,
      mul_one, sub_self, mul_zero, add_zero]
    have hlog_lt : Real.log ((59 / 20 : ℝ) / 2) < 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (by norm_num)
        (by linarith [Real.add_one_lt_exp (x := 1) one_ne_zero])
    linarith
  have hcont : ContinuousOn (stationaryFunZeroTauC snowdriftMatrix2 2) (Set.Ioi 0) :=
    continuousOn_stationaryFunZeroTauC_Ioi (by simp) (by simp; norm_num)
      (by simp; norm_num)
  obtain ⟨x₁, hx₁, hFx₁⟩ := intermediate_value_Ioo (by norm_num : (1 / 100 : ℝ) ≤ 1 / 5)
    (hcont.mono (fun _ hy ↦ lt_of_lt_of_le (by norm_num) hy.1)) ⟨hF_low, hF_mid⟩
  obtain ⟨x₂, hx₂, hFx₂⟩ := intermediate_value_Ioo' (by norm_num : (1 / 5 : ℝ) ≤ 1)
    (hcont.mono (fun _ hy ↦ lt_of_lt_of_le (by norm_num) hy.1)) ⟨hF_one, hF_mid⟩
  have hFx₁' : stationaryFun snowdriftMatrix2 0 2 x₁ = 0 :=
    (stationaryFun_zero_tauC_eq (by simp) (by norm_num)).trans hFx₁
  have hFx₂' : stationaryFun snowdriftMatrix2 0 2 x₂ = 0 :=
    (stationaryFun_zero_tauC_eq (by simp) (by norm_num)).trans hFx₂
  exact ⟨hF_low, hF_mid, hF_one,
    ⟨x₁, hx₁, x₂, hx₂, hx₁.2.trans hx₂.1,
      ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩,
      ⟨by linarith [hx₂.1], hx₂.2⟩,
      hFx₁', hFx₂'⟩,
    exists_tauC_crit_snowdriftMatrix2_two⟩

end Papers.arxiv_2102_03823

end

end
