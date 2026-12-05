module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedy Attouch, Aïcha Balhag, Zaki Chbani,
   and Hassan Riahi, "Damped inertial dynamics with vanishing Tikhonov regularization: strong
   asymptotic convergence towards the minimum norm solution", arXiv:2108.00203v1 (2021),
   https://arxiv.org/abs/2108.00203 (J. Differential Equations, 2022, DOI
   https://doi.org/10.1016/j.jde.2021.12.005). Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md. -/

public import Papers.arxiv_2108_00203.StandingAssumptions

import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Analysis.Real.DiniIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tikhonov Trajectory Regularity and Non-Differentiable Lyapunov Energy Bound

Formalization of Lemma `\label{lem1}` (lines 530–564), a counterexample and repaired regularity
statements for Lemma `\label{lem1}` (ii), and Theorem `\label{strong-conv-thm-b}`
(`\eqref{Lyap-basic1}`, lines 571–593) from Attouch, Balhag, Chbani, and Riahi
(`arXiv:2108.00203v1`):

1. **Envelope value derivative (Lemma `\label{lem1}` (i))**:
   `Papers.arxiv_2108_00203.hasDerivWithinAt_trigsPhi_trigsTikhonovPoint` establishes
   `\frac{d}{dt} \varphi_t(x_{\varepsilon(t)}) = \frac{1}{2} \dot{\varepsilon}(t)`
   `\|x_{\varepsilon(t)}\|^2` within `[t_0, +\infty)` via the Moreau–Tikhonov value identity
   `Papers.arxiv_2108_00203.trigsPhi_trigsTikhonovPoint_eq_tikhonovValue`.
2. **Repaired Tikhonov curve estimates (Lemma `\label{lem1}` (ii))**:
   - `Papers.arxiv_2108_00203.norm_trigsTikhonovPoint_sub_le` establishes the everywhere
     difference bound
     `\|x_{\varepsilon(s)} - x_{\varepsilon(t)}\| \le |\varepsilon(s) - \varepsilon(t)| /`
     `\varepsilon(t) \cdot \|x_{\varepsilon(s)}\| \le |\varepsilon(s) - \varepsilon(t)| /`
     `\varepsilon(t) \cdot \|x^*\|` without assuming differentiability of
     `t \mapsto x_{\varepsilon(t)}`.
   - `Papers.arxiv_2108_00203.norm_derivWithin_trigsTikhonovPoint_sq_le_inner` and
     `Papers.arxiv_2108_00203.norm_derivWithin_trigsTikhonovPoint_le` establish the conditional
     derivative bounds whenever `t \mapsto x_{\varepsilon(t)}` admits a derivative within
     `[t_0, +\infty)` at `t`.
3. **Counterexample to literal Lemma `\label{lem1}` (ii)**:
   `Papers.arxiv_2108_00203.kinkConvexFun` and
   `Papers.arxiv_2108_00203.lem1_ii_counterexample_not_differentiableAt` construct an explicit
   `C¹`
   convex objective on `\mathbb{R}` with globally Lipschitz gradient and schedule
   `\varepsilon(t) = 2 / t` satisfying both `(\mathcal{H}_0)` and `(\mathcal{H}_1)` on
   `[1, +\infty)`, whose Tikhonov trajectory has left derivative `1 / 8` and right derivative
   `1 / 12` at `t = 2` and therefore fails to be differentiable at `t = 2`.
4. **Main Lyapunov energy estimate (Theorem `\label{strong-conv-thm-b}`)**:
   `Papers.arxiv_2108_00203.trigs_lyapunov_bound` proves `\eqref{Lyap-basic1}` in full generality
   on
   arbitrary real Hilbert spaces without assuming differentiability of
   `t \mapsto x_{\varepsilon(t)}`, using the Muratori–Savaré upper right Dini integral inequality
   (`Real.sub_le_intervalIntegral_of_upperRightDini_le`) and a frozen-basepoint velocity split.

## Main declarations

* `Papers.arxiv_2108_00203.trigsPhi_trigsTikhonovPoint_eq_tikhonovValue`,
  `Papers.arxiv_2108_00203.hasDerivWithinAt_trigsPhi_trigsTikhonovPoint`.
* `Papers.arxiv_2108_00203.norm_trigsTikhonovPoint_sub_le`,
  `Papers.arxiv_2108_00203.norm_derivWithin_trigsTikhonovPoint_sq_le_inner`,
  `Papers.arxiv_2108_00203.norm_derivWithin_trigsTikhonovPoint_le`.
* `Papers.arxiv_2108_00203.kinkConvexFun`, `Papers.arxiv_2108_00203.kinkConvexFun_def`,
  `Papers.arxiv_2108_00203.kinkConvexFun_apply`, `Papers.arxiv_2108_00203.kinkConvexFun_grad`,
  `Papers.arxiv_2108_00203.isConvexC1Min_kinkConvexFun`,
  `Papers.arxiv_2108_00203.isLipschitzOnBounded_grad_kinkConvexFun`,
  `Papers.arxiv_2108_00203.isTikhonovSchedule_two_div`,
  `Papers.arxiv_2108_00203.isControlledDecayH1_two_div`,
  `Papers.arxiv_2108_00203.trigsTikhonovPoint_kinkConvexFun_Icc`,
  `Papers.arxiv_2108_00203.trigsTikhonovPoint_kinkConvexFun_Ici`,
  `Papers.arxiv_2108_00203.lem1_ii_counterexample_not_differentiableAt`.
* `Papers.arxiv_2108_00203.trigs_lyapunov_bound`.

## Source correspondence

* `ABCR_Strong_Tikhonov_July_30_2021-JDE.tex`:
  - Lemma `\label{lem1}` (i) (lines 530–552):
    `Papers.arxiv_2108_00203.hasDerivWithinAt_trigsPhi_trigsTikhonovPoint`.
  - Lemma `\label{lem1}` (ii) repaired forms (lines 534–536, 553–564):
    `Papers.arxiv_2108_00203.norm_trigsTikhonovPoint_sub_le`,
    `Papers.arxiv_2108_00203.norm_derivWithin_trigsTikhonovPoint_sq_le_inner`,
    `Papers.arxiv_2108_00203.norm_derivWithin_trigsTikhonovPoint_le`.
  - Theorem `\label{strong-conv-thm-b}` (`\eqref{Lyap-basic1}`, lines 571–593, 596–786):
    `Papers.arxiv_2108_00203.trigs_lyapunov_bound`.

## Formalization Notes

* `ABCR_Strong_Tikhonov_July_30_2021-JDE.tex` (arXiv:2108.00203v1, Section 2, Lemma `\label{lem1}`
  (ii), lines 534–536 and 553–564; used in lines 605, 681–685 of the proof of Theorem
  `\label{strong-conv-thm-b}`):
  - **Statement discrepancy**: Lemma `\label{lem1}` (ii) implicitly assumes and writes
    `\frac{d}{dt}(x_{\varepsilon(t)})` at every `t \ge t_0` under `(\mathcal{H}_0)`, passing
    `h \to 0` in difference quotients without verifying differentiability of
    `t \mapsto x_{\varepsilon(t)}`. However, even when `f \in C^1(\mathbb{R})` is convex with
    globally Lipschitz gradient and `\varepsilon(t) = 2 / t` satisfies both `(\mathcal{H}_0)` and
    `(\mathcal{H}_1)` on `[1, +\infty)`, the Tikhonov curve `x_{\varepsilon(t)}` can have a corner
    (`kinkConvexFun` has left derivative `1 / 8` and right derivative `1 / 12` at `t = 2`, hence is
    not differentiable at `t = 2`; `lem1_ii_counterexample_not_differentiableAt`). Notice that
    even for `C¹` strictly convex `f` on `\mathbb{R}`, `f'` need only be locally Lipschitz rather
    than everywhere differentiable, so
    `x_{\varepsilon(t)} = (f' + \varepsilon(t)\mathrm{id})^{-1}(0)` is locally Lipschitz
    (`norm_trigsTikhonovPoint_sub_le`) rather than everywhere differentiable.
  - **Formalization repair**: Lemma `\label{lem1}` (ii) is formalized as an everywhere
    non-differentiable difference bound (`norm_trigsTikhonovPoint_sub_le`) together with
    conditional derivative bounds at points of differentiability
    (`norm_derivWithin_trigsTikhonovPoint_sq_le_inner`,
    `norm_derivWithin_trigsTikhonovPoint_le`). Theorem `\label{strong-conv-thm-b}`
    (`trigs_lyapunov_bound`) nevertheless remains true verbatim as stated and is proved without
    assuming differentiability of `t \mapsto x_{\varepsilon(t)}` via the upper right Dini
    derivative (`Real.sub_le_intervalIntegral_of_upperRightDini_le`).
-/

public noncomputable section

open Filter Set Topology
open scoped Interval RealInnerProductSpace

namespace Papers.arxiv_2108_00203

/-! ### Envelope Value Derivative and Tikhonov Curve Estimates -/

section Lemma1

private lemma isProper_and_epigraph_of_convex_continuous {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f) (hcont : Continuous f) :
    TauCeti.IsProper (fun x ↦ (f x : EReal)) ∧
      Convex ℝ {p : H × ℝ | ((f p.1 : ℝ) : EReal) ≤ p.2} ∧
      LowerSemicontinuous (fun x ↦ (f x : EReal)) := by
  refine ⟨TauCeti.isProper_coe f, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_,
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous⟩
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hcomb := hconv.2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at hcomb
  linarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- When `f` is convex and continuous and `0 < ε t`, evaluating `trigsPhi f ε t` at the
Tikhonov point `trigsTikhonovPoint f ε t` equals `ConvexTikhonov.tikhonovValue (fun x ↦ (f x :
EReal))`
at `ε t`. -/
theorem trigsPhi_trigsTikhonovPoint_eq_tikhonovValue {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hcont : Continuous f) {ε : ℝ → ℝ} {t : ℝ} (hε : 0 < ε t) :
    trigsPhi f ε t (trigsTikhonovPoint f ε t) =
      ConvexTikhonov.tikhonovValue (fun x ↦ (f x : EReal)) (ε t) := by
  obtain ⟨hprop, hepi, hlsc⟩ := isProper_and_epigraph_of_convex_continuous hconv hcont
  rw [trigsPhi_apply, trigsTikhonovPoint_apply,
    ConvexTikhonov.tikhonovValue_eq_toReal_add_half_mul_norm_sq hprop hepi hlsc hε,
    EReal.toReal_coe]

/-- For any globally convex continuous objective `f : H → ℝ` and Tikhonov schedule
`IsTikhonovSchedule ε t₀`, the regularized minimal value
`s ↦ trigsPhi f ε s (trigsTikhonovPoint f ε s)` is differentiable within `[t₀, +∞)` at every
`t ≥ t₀` with derivative `(1 / 2) * derivWithin ε (Set.Ici t₀) t * ‖trigsTikhonovPoint f ε t‖ ^ 2`.
-/
theorem hasDerivWithinAt_trigsPhi_trigsTikhonovPoint {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hcont : Continuous f) {ε : ℝ → ℝ} {t₀ t : ℝ} (hε : IsTikhonovSchedule ε t₀)
    (ht : t₀ ≤ t) :
    HasDerivWithinAt (fun s ↦ trigsPhi f ε s (trigsTikhonovPoint f ε s))
      (1 / 2 * derivWithin ε (Set.Ici t₀) t * ‖trigsTikhonovPoint f ε t‖ ^ 2) (Set.Ici t₀) t := by
  obtain ⟨hprop, hepi, hlsc⟩ := isProper_and_epigraph_of_convex_continuous hconv hcont
  have hcomp := ConvexTikhonov.hasDerivWithinAt_tikhonovValue_comp hprop hepi hlsc
    (hε.hasDerivWithinAt ht) (hε.pos ht)
  rw [← trigsTikhonovPoint_apply] at hcomp
  exact hcomp.congr (fun s hs ↦ trigsPhi_trigsTikhonovPoint_eq_tikhonovValue hconv hcont
    (hε.pos hs)) (trigsPhi_trigsTikhonovPoint_eq_tikhonovValue hconv hcont (hε.pos ht))

/-- Everywhere difference bound along the Tikhonov curve: without assuming differentiability of
`t ↦ trigsTikhonovPoint f ε t`, for any `s ≥ t₀` and `t ≥ t₀`,
`‖x_{\varepsilon(s)} - x_{\varepsilon(t)}‖ ≤ |\varepsilon(s) - \varepsilon(t)| / \varepsilon(t) *`
`‖x_{\varepsilon(s)}‖ ≤ |\varepsilon(s) - \varepsilon(t)| / \varepsilon(t) * \|x^*\|`. -/
theorem norm_trigsTikhonovPoint_sub_le {f : H → ℝ} (hf : IsConvexC1Min f)
    {ε : ℝ → ℝ} {t₀ s t : ℝ} (hε : IsTikhonovSchedule ε t₀) (hs : t₀ ≤ s) (ht : t₀ ≤ t) :
    ‖trigsTikhonovPoint f ε s - trigsTikhonovPoint f ε t‖ ≤
        |ε s - ε t| / ε t * ‖trigsTikhonovPoint f ε s‖ ∧
      ‖trigsTikhonovPoint f ε s - trigsTikhonovPoint f ε t‖ ≤
        |ε s - ε t| / ε t * ‖trigsMinNorm f‖ := by
  have h1 : ‖trigsTikhonovPoint f ε s - trigsTikhonovPoint f ε t‖ ≤
      |ε s - ε t| / ε t * ‖trigsTikhonovPoint f ε s‖ := by
    simpa only [trigsTikhonovPoint_apply] using
      ConvexTikhonov.norm_tikhonovPoint_sub_le hf.isProper hf.convex_epigraph hf.lowerSemicontinuous
        (hε.pos ht) (hε.pos hs)
  have hnorm : ‖trigsTikhonovPoint f ε s‖ ≤ ‖trigsMinNorm f‖ :=
    norm_trigsTikhonovPoint_le_norm_trigsMinNorm hf (hε.pos hs)
  have hcoeff : 0 ≤ |ε s - ε t| / ε t := div_nonneg (abs_nonneg _) (hε.pos ht).le
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left hnorm hcoeff)⟩

/-- Conditional inner-product derivative bound along the Tikhonov curve: whenever
`t ↦ trigsTikhonovPoint f ε t` admits a derivative `w` within `[t₀, +∞)` at `t ≥ t₀`,
`‖w‖ ^ 2 ≤ -(derivWithin ε (Set.Ici t₀) t / ε t) * ⟪w, trigsTikhonovPoint f ε t⟫`. -/
theorem norm_derivWithin_trigsTikhonovPoint_sq_le_inner {f : H → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hcont : Continuous f) {ε : ℝ → ℝ} {t₀ t : ℝ} {w : H}
    (hε : IsTikhonovSchedule ε t₀) (ht : t₀ ≤ t)
    (hw : HasDerivWithinAt (trigsTikhonovPoint f ε) w (Set.Ici t₀) t) :
    ‖w‖ ^ 2 ≤ -(derivWithin ε (Set.Ici t₀) t / ε t) * ⟪w, trigsTikhonovPoint f ε t⟫ := by
  obtain ⟨hprop, hepi, hlsc⟩ := isProper_and_epigraph_of_convex_continuous hconv hcont
  have hacc : AccPt t (𝓟 (Set.Ici t₀)) := (uniqueDiffOn_Ici t₀ t ht).accPt
  have hw' : HasDerivWithinAt (fun r ↦ ConvexTikhonov.tikhonovPoint (fun x ↦ (f x : EReal)) (ε r))
      w (Set.Ici t₀) t := by
    simpa only [trigsTikhonovPoint_def] using hw
  have hbound := ConvexTikhonov.norm_deriv_tikhonovPoint_comp_sq_le_inner hprop hepi hlsc hacc
    (hε.hasDerivWithinAt ht) (hε.pos ht) hw'
  rw [← trigsTikhonovPoint_apply, real_inner_comm] at hbound
  have hdiv : ‖w‖ ^ 2 ≤ (-derivWithin ε (Set.Ici t₀) t * ⟪w, trigsTikhonovPoint f ε t⟫) / ε t :=
    (le_div_iff₀ (hε.pos ht)).2 (by linarith)
  simpa only [neg_div, div_mul_eq_mul_div, neg_mul] using hdiv

/-- Conditional norm derivative bound along the Tikhonov curve: whenever
`t ↦ trigsTikhonovPoint f ε t` admits a derivative `w` within `[t₀, +∞)` at `t ≥ t₀`,
`‖w‖ ≤ -(derivWithin ε (Set.Ici t₀) t / ε t) * ‖trigsTikhonovPoint f ε t‖`. -/
theorem norm_derivWithin_trigsTikhonovPoint_le {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hcont : Continuous f) {ε : ℝ → ℝ} {t₀ t : ℝ} {w : H} (hε : IsTikhonovSchedule ε t₀)
    (ht : t₀ ≤ t) (hw : HasDerivWithinAt (trigsTikhonovPoint f ε) w (Set.Ici t₀) t) :
    ‖w‖ ≤ -(derivWithin ε (Set.Ici t₀) t / ε t) * ‖trigsTikhonovPoint f ε t‖ := by
  obtain ⟨hprop, hepi, hlsc⟩ := isProper_and_epigraph_of_convex_continuous hconv hcont
  have hacc : AccPt t (𝓟 (Set.Ici t₀)) := (uniqueDiffOn_Ici t₀ t ht).accPt
  have hw' : HasDerivWithinAt (fun r ↦ ConvexTikhonov.tikhonovPoint (fun x ↦ (f x : EReal)) (ε r))
      w (Set.Ici t₀) t := by
    simpa only [trigsTikhonovPoint_def] using hw
  have hbound := ConvexTikhonov.norm_deriv_tikhonovPoint_comp_le hprop hepi hlsc hacc
    (hε.hasDerivWithinAt ht) (hε.pos ht) hw'
  rw [← trigsTikhonovPoint_apply, abs_of_nonpos (hε.derivWithin_nonpos ht)] at hbound
  simpa only [neg_div] using hbound

end Lemma1

/-! ### Non-Differentiability Counterexample Along a Tikhonov Curve -/

section Counterexample

/-- Piecewise quadratic `C¹` convex function on `ℝ` whose gradient has a corner at `x = 1 / 2`
(slope changes from `1` to `2`), producing a corner at `t = 2` in `x_{\varepsilon(t)}` along
`\varepsilon(t) = 2 / t`. -/
@[expose] def kinkConvexFun (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then (x - 1) ^ 2 / 2
  else if x ≤ 3 / 4 then (x - 3 / 4) ^ 2 + 1 / 16
  else (x - 3 / 4) ^ 2 / 2 + 1 / 16

/-- Function-level defining formula for `Papers.arxiv_2108_00203.kinkConvexFun`. -/
theorem kinkConvexFun_def :
    kinkConvexFun = fun x : ℝ ↦
      if x ≤ 1 / 2 then (x - 1) ^ 2 / 2
      else if x ≤ 3 / 4 then (x - 3 / 4) ^ 2 + 1 / 16
      else (x - 3 / 4) ^ 2 / 2 + 1 / 16 :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2108_00203.kinkConvexFun`. -/
@[simp, grind =]
theorem kinkConvexFun_apply (x : ℝ) :
    kinkConvexFun x =
      if x ≤ 1 / 2 then (x - 1) ^ 2 / 2
      else if x ≤ 3 / 4 then (x - 3 / 4) ^ 2 + 1 / 16
      else (x - 3 / 4) ^ 2 / 2 + 1 / 16 :=
  rfl

private noncomputable def kinkGradVal (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then x - 1 else if x ≤ 3 / 4 then 2 * x - 3 / 2 else x - 3 / 4

private lemma hasDerivAt_p1 (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2 / 2) (x - 1) x := by
  have h := ((hasDerivAt_pow 2 (x - 1)).comp x ((hasDerivAt_id x).sub_const 1)).div_const 2
  exact h.congr_deriv (by norm_num)

private lemma hasDerivAt_p2 (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y - 3 / 4) ^ 2 + 1 / 16) (2 * x - 3 / 2) x := by
  have h := ((hasDerivAt_pow 2 (x - 3 / 4)).comp x ((hasDerivAt_id x).sub_const (3 / 4))).add_const
    (1 / 16)
  exact h.congr_deriv (by norm_num; ring)

private lemma hasDerivAt_p3 (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y - 3 / 4) ^ 2 / 2 + 1 / 16) (x - 3 / 4) x := by
  have h := (((hasDerivAt_pow 2 (x - 3 / 4)).comp x
    ((hasDerivAt_id x).sub_const (3 / 4))).div_const 2).add_const (1 / 16)
  exact h.congr_deriv (by norm_num)

private lemma hasDerivAt_of_Iio_Ioi {f : ℝ → ℝ} {f' x : ℝ}
    (hL : HasDerivWithinAt f f' (Set.Iio x) x) (hR : HasDerivWithinAt f f' (Set.Ioi x) x) :
    HasDerivAt f f' x := by
  have hL' : Tendsto (slope f x) (𝓝[<] x) (𝓝 f') :=
    (hasDerivWithinAt_iff_tendsto_slope' (fun h : x ∈ Set.Iio x ↦ lt_irrefl x h)).mp hL
  have hR' : Tendsto (slope f x) (𝓝[>] x) (𝓝 f') :=
    (hasDerivWithinAt_iff_tendsto_slope' (fun h : x ∈ Set.Ioi x ↦ lt_irrefl x h)).mp hR
  have hnhds : 𝓝[≠] x = 𝓝[<] x ⊔ 𝓝[>] x := by
    rw [← Iio_union_Ioi, nhdsWithin_union]
  rw [hasDerivAt_iff_tendsto_slope, hnhds]
  exact hL'.sup hR'

private lemma hasDerivAt_kinkConvexFun (x : ℝ) :
    HasDerivAt kinkConvexFun (kinkGradVal x) x := by
  rcases lt_trichotomy x (1 / 2) with hx1 | rfl | hx1
  · have hev : kinkConvexFun =ᶠ[𝓝 x] fun y ↦ (y - 1) ^ 2 / 2 := by
      filter_upwards [Iio_mem_nhds hx1] with y (hy : y < 1 / 2)
      simp only [kinkConvexFun_apply]
      split_ifs <;> linarith
    have hg : kinkGradVal x = x - 1 := by
      dsimp only [kinkGradVal]
      split_ifs <;> linarith
    rw [hg]
    exact (hasDerivAt_p1 x).congr_of_eventuallyEq hev
  · have hL : HasDerivWithinAt kinkConvexFun (1 / 2 - 1) (Set.Iio (1 / 2)) (1 / 2) := by
      refine (hasDerivAt_p1 (1 / 2)).hasDerivWithinAt.congr (fun y hy ↦ ?_) (by simp)
      simp only [kinkConvexFun_apply]
      split_ifs <;> linarith [Set.mem_Iio.mp hy]
    have hR : HasDerivWithinAt kinkConvexFun (1 / 2 - 1) (Set.Ioi (1 / 2)) (1 / 2) := by
      have hev : kinkConvexFun =ᶠ[𝓝[>] (1 / 2 : ℝ)] fun y ↦ (y - 3 / 4) ^ 2 + 1 / 16 := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with y hy
        simp only [kinkConvexFun_apply]
        split_ifs <;> linarith [hy.1, hy.2]
      have h0 : kinkConvexFun (1 / 2) = (1 / 2 - 3 / 4) ^ 2 + 1 / 16 := by
        simp only [kinkConvexFun_apply]
        split_ifs <;> linarith
      have hp := (hasDerivAt_p2 (1 / 2)).hasDerivWithinAt (s := Set.Ioi (1 / 2))
      rw [show (2 * (1 / 2 : ℝ) - 3 / 2 : ℝ) = 1 / 2 - 1 by norm_num] at hp
      exact hp.congr_of_eventuallyEq hev h0
    have hg : kinkGradVal (1 / 2) = 1 / 2 - 1 := by
      dsimp only [kinkGradVal]
      split_ifs <;> linarith
    rw [hg]
    exact hasDerivAt_of_Iio_Ioi hL hR
  · rcases lt_trichotomy x (3 / 4) with hx2 | rfl | hx2
    · have hev : kinkConvexFun =ᶠ[𝓝 x] fun y ↦ (y - 3 / 4) ^ 2 + 1 / 16 := by
        filter_upwards [Ioo_mem_nhds hx1 hx2] with y hy
        simp only [kinkConvexFun_apply]
        split_ifs <;> linarith [hy.1, hy.2]
      have hg : kinkGradVal x = 2 * x - 3 / 2 := by
        dsimp only [kinkGradVal]
        split_ifs <;> linarith
      rw [hg]
      exact (hasDerivAt_p2 x).congr_of_eventuallyEq hev
    · have hL : HasDerivWithinAt kinkConvexFun (3 / 4 - 3 / 4) (Set.Iio (3 / 4)) (3 / 4) := by
        have hev : kinkConvexFun =ᶠ[𝓝[<] (3 / 4 : ℝ)] fun y ↦ (y - 3 / 4) ^ 2 + 1 / 16 := by
          filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with y hy
          simp only [kinkConvexFun_apply]
          split_ifs <;> linarith [hy.1, hy.2]
        have h0 : kinkConvexFun (3 / 4) = (3 / 4 - 3 / 4) ^ 2 + 1 / 16 := by
          simp only [kinkConvexFun_apply]
          split_ifs <;> linarith
        have hp := (hasDerivAt_p2 (3 / 4)).hasDerivWithinAt (s := Set.Iio (3 / 4))
        rw [show (2 * (3 / 4 : ℝ) - 3 / 2 : ℝ) = 3 / 4 - 3 / 4 by norm_num] at hp
        exact hp.congr_of_eventuallyEq hev h0
      have hR : HasDerivWithinAt kinkConvexFun (3 / 4 - 3 / 4) (Set.Ioi (3 / 4)) (3 / 4) := by
        have hev : kinkConvexFun =ᶠ[𝓝[>] (3 / 4 : ℝ)] fun y ↦ (y - 3 / 4) ^ 2 / 2 + 1 / 16 := by
          filter_upwards [self_mem_nhdsWithin] with y (hy : (3 / 4 : ℝ) < y)
          simp only [kinkConvexFun_apply]
          split_ifs <;> linarith
        have h0 : kinkConvexFun (3 / 4) = (3 / 4 - 3 / 4) ^ 2 / 2 + 1 / 16 := by
          simp only [kinkConvexFun_apply]
          split_ifs <;> linarith
        exact (hasDerivAt_p3 (3 / 4)).hasDerivWithinAt.congr_of_eventuallyEq hev h0
      have hg : kinkGradVal (3 / 4) = 3 / 4 - 3 / 4 := by
        dsimp only [kinkGradVal]
        split_ifs <;> linarith
      rw [hg]
      exact hasDerivAt_of_Iio_Ioi hL hR
    · have hev : kinkConvexFun =ᶠ[𝓝 x] fun y ↦ (y - 3 / 4) ^ 2 / 2 + 1 / 16 := by
        filter_upwards [Ioi_mem_nhds hx2] with y (hy : 3 / 4 < y)
        simp only [kinkConvexFun_apply]
        split_ifs <;> linarith
      have hg : kinkGradVal x = x - 3 / 4 := by
        dsimp only [kinkGradVal]
        split_ifs <;> linarith
      rw [hg]
      exact (hasDerivAt_p3 x).congr_of_eventuallyEq hev

private lemma kinkGradVal_eq_pieces (x : ℝ) :
    kinkGradVal x = (x - 3 / 4) + (min (max x (1 / 2)) (3 / 4) - 3 / 4) := by
  dsimp only [kinkGradVal]
  split_ifs with h1 h2
  · rw [max_eq_right h1, min_eq_left (by norm_num)]; ring
  · rw [max_eq_left (le_of_not_ge h1), min_eq_left h2]; ring
  · rw [max_eq_left (by linarith : (1 / 2 : ℝ) ≤ x), min_eq_right (le_of_not_ge h2)]; ring

private lemma monotone_kinkGradVal : Monotone kinkGradVal := by
  intro x y hxy
  rw [kinkGradVal_eq_pieces, kinkGradVal_eq_pieces]
  have h1 : x - 3 / 4 ≤ y - 3 / 4 := by linarith
  have h2 : min (max x (1 / 2)) (3 / 4) ≤ min (max y (1 / 2)) (3 / 4) :=
    min_le_min (max_le_max hxy le_rfl) le_rfl
  linarith

private lemma continuous_kinkGradVal : Continuous kinkGradVal := by
  have hfun : kinkGradVal = fun x : ℝ ↦
      (x - 3 / 4) + (min (max x (1 / 2)) (3 / 4) - 3 / 4) :=
    funext kinkGradVal_eq_pieces
  rw [hfun]
  fun_prop

/-- Explicit piecewise formula for `gradient kinkConvexFun`. -/
theorem kinkConvexFun_grad (x : ℝ) :
    gradient kinkConvexFun x =
      if x ≤ 1 / 2 then x - 1 else if x ≤ 3 / 4 then 2 * x - 3 / 2 else x - 3 / 4 := by
  exact (hasDerivAt_kinkConvexFun x).hasGradientAt'.gradient

/-- `kinkConvexFun` satisfies all standing objective hypotheses `IsConvexC1Min` on `ℝ`. -/
theorem isConvexC1Min_kinkConvexFun : IsConvexC1Min kinkConvexFun := by
  have hdiff : Differentiable ℝ kinkConvexFun :=
    fun x ↦ (hasDerivAt_kinkConvexFun x).differentiableAt
  have hderiv : deriv kinkConvexFun = kinkGradVal :=
    funext fun x ↦ (hasDerivAt_kinkConvexFun x).deriv
  have hmono : Monotone (deriv kinkConvexFun) := by
    rw [hderiv]
    exact monotone_kinkGradVal
  have hconv : ConvexOn ℝ Set.univ kinkConvexFun := hmono.convexOn_univ_of_deriv hdiff
  have hc1 : ContDiff ℝ 1 kinkConvexFun :=
    contDiff_one_iff_deriv.mpr ⟨hdiff, hderiv ▸ continuous_kinkGradVal⟩
  have hmin : (3 / 4 : ℝ) ∈ ConvexTikhonov.argminSet (fun x ↦ (kinkConvexFun x : EReal)) := by
    rw [ConvexTikhonov.mem_argminSet_coe_iff, isMinOn_univ_iff]
    intro y
    have h34 : kinkConvexFun (3 / 4) = 1 / 16 := by
      simp only [kinkConvexFun_apply]
      split_ifs <;> linarith
    rw [h34]
    simp only [kinkConvexFun_apply]
    split_ifs <;> nlinarith
  exact isConvexC1Min_iff.mpr ⟨hconv, hc1, ⟨3 / 4, hmin⟩⟩

/-- `gradient kinkConvexFun` is globally `2`-Lipschitz, hence satisfies `IsLipschitzOnBounded`. -/
theorem isLipschitzOnBounded_grad_kinkConvexFun :
    IsLipschitzOnBounded (gradient kinkConvexFun) := by
  refine isLipschitzOnBounded_iff.mpr fun _ ↦ ⟨2, by norm_num, fun x _ y _ ↦ ?_⟩
  rw [kinkConvexFun_grad x, kinkConvexFun_grad y, Real.norm_eq_abs, Real.norm_eq_abs]
  change |kinkGradVal x - kinkGradVal y| ≤ 2 * |x - y|
  rw [kinkGradVal_eq_pieces x, kinkGradVal_eq_pieces y]
  have hclamp : |min (max x (1 / 2)) (3 / 4) - min (max y (1 / 2)) (3 / 4)| ≤ |x - y| := by
    rcases le_total x y with hxy | hyx
    · have hmono : min (max x (1 / 2)) (3 / 4) ≤ min (max y (1 / 2)) (3 / 4) :=
        min_le_min (max_le_max hxy le_rfl) le_rfl
      rw [abs_of_nonpos (sub_nonpos.mpr hmono), abs_of_nonpos (sub_nonpos.mpr hxy)]
      simp only [min_def, max_def]
      split_ifs <;> linarith
    · have hmono : min (max y (1 / 2)) (3 / 4) ≤ min (max x (1 / 2)) (3 / 4) :=
        min_le_min (max_le_max hyx le_rfl) le_rfl
      rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hyx)]
      simp only [min_def, max_def]
      split_ifs <;> linarith
  have htri := abs_add_le ((x - 3 / 4) - (y - 3 / 4))
    (min (max x (1 / 2)) (3 / 4) - min (max y (1 / 2)) (3 / 4))
  have hid : ((x - 3 / 4) - (y - 3 / 4)) +
      (min (max x (1 / 2)) (3 / 4) - min (max y (1 / 2)) (3 / 4)) =
      ((x - 3 / 4) + (min (max x (1 / 2)) (3 / 4) - 3 / 4)) -
        ((y - 3 / 4) + (min (max y (1 / 2)) (3 / 4) - 3 / 4)) := by ring
  rw [hid] at htri
  have hx_sub : |(x - 3 / 4) - (y - 3 / 4)| = |x - y| := by
    rw [show (x - 3 / 4) - (y - 3 / 4) = x - y by ring]
  linarith

/-- The schedule `\varepsilon(t) = 2 / t` on `[1, +\infty)` satisfies `IsTikhonovSchedule`. -/
theorem isTikhonovSchedule_two_div : IsTikhonovSchedule (fun t : ℝ ↦ 2 / t) 1 := by
  refine isTikhonovSchedule_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    exact div_pos two_pos (by linarith)
  · intro x hx y _ hxy
    exact div_le_div_of_nonneg_left zero_le_two (by linarith [Set.mem_Ici.mp hx]) hxy
  · exact contDiffOn_const.div contDiffOn_id fun x hx ↦ by linarith [Set.mem_Ici.mp hx]
  · exact tendsto_const_nhds.div_atTop tendsto_id

/-- With `\delta = 3 / 2`, `\lambda = 1`, `a = 8`, `c = 3`, and `t_1 = 1`, `\varepsilon(t) = 2 / t`
satisfies the strengthened controlled-decay condition `(\mathcal{H}_1)` on `[1, +\infty)`. -/
theorem isControlledDecayH1_two_div :
    IsControlledDecayH1 (3 / 2) 1 8 3 (fun t : ℝ ↦ 2 / t) 1 1 := by
  refine isControlledDecayH1_iff.mpr ⟨by norm_num, by norm_num, by norm_num, le_rfl,
    isTikhonovSchedule_two_div, ?_, ?_⟩
  · simp only [show (3 / 2 : ℝ) ≤ 2 - 1 / 3 by norm_num, ↓reduceIte]
    norm_num
  · intro t ht
    have ht_pos : 0 < t := by linarith
    have hcongr : EqOn (fun s : ℝ ↦ (Real.sqrt (2 / s))⁻¹)
        (fun s : ℝ ↦ (Real.sqrt 2)⁻¹ * Real.sqrt s) (Set.Ici 1) := by
      intro s hs
      have hs_pos : 0 < s := by linarith [Set.mem_Ici.mp hs]
      dsimp only
      rw [Real.sqrt_div zero_le_two, inv_div, div_eq_mul_inv, mul_comm]
    have hsqrt : HasDerivAt (fun s : ℝ ↦ (Real.sqrt 2)⁻¹ * Real.sqrt s)
        ((Real.sqrt 2)⁻¹ * (2 * Real.sqrt t)⁻¹) t := by
      simpa only [one_div] using (Real.hasDerivAt_sqrt ht_pos.ne').const_mul (Real.sqrt 2)⁻¹
    have hdw : derivWithin (fun s : ℝ ↦ (Real.sqrt (2 / s))⁻¹) (Set.Ici 1) t =
        (Real.sqrt 2)⁻¹ * (2 * Real.sqrt t)⁻¹ :=
      ((hsqrt.hasDerivWithinAt (s := Set.Ici 1)).congr hcongr (hcongr ht)).derivWithin
        (uniqueDiffOn_Ici 1 t ht)
    rw [hdw]
    have hmin : min (2 * (1 : ℝ) - 3 / 2) (3 / 2 - (8 + 1) / 8 * 1) = 3 / 8 := by norm_num
    rw [hmin]
    have hsqrt_t : 1 ≤ Real.sqrt t := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hinv_t : (2 * Real.sqrt t)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ zero_lt_two (by linarith)
    have hprod_le : (Real.sqrt 2)⁻¹ * (2 * Real.sqrt t)⁻¹ ≤ (Real.sqrt 2)⁻¹ * (1 / 2) :=
      mul_le_mul_of_nonneg_left hinv_t (inv_nonneg.mpr hsqrt2_pos.le)
    have hsq_lt : (Real.sqrt 2)⁻¹ * (1 / 2) ≤ 3 / 8 := by
      have hsq : ((Real.sqrt 2)⁻¹ * (1 / 2)) ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt zero_le_two]
        norm_num
      exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
    exact hprod_le.trans hsq_lt

/-- Exact formula for `trigsTikhonovPoint kinkConvexFun (fun s ↦ 2 / s) t` on `t ∈ [1, 2]`. -/
theorem trigsTikhonovPoint_kinkConvexFun_Icc {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    trigsTikhonovPoint kinkConvexFun (fun s ↦ 2 / s) t = t / (t + 2) := by
  have ht_pos : 0 < t := by linarith
  have hε_pos : 0 < 2 / t := div_pos two_pos ht_pos
  have hf := isConvexC1Min_kinkConvexFun
  symm
  rw [trigsTikhonovPoint_apply]
  refine ConvexTikhonov.eq_tikhonovPoint_of_grad_add_smul_eq_zero hf.convexOn
    (fun z ↦ hf.hasGradientAt z) hε_pos ?_
  have hbranch : t / (t + 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) zero_lt_two]
    linarith
  rw [kinkConvexFun_grad]
  simp only [hbranch, ↓reduceIte, smul_eq_mul]
  field_simp [ht_pos.ne', (by linarith : t + 2 ≠ 0)]
  ring

/-- Exact formula for `trigsTikhonovPoint kinkConvexFun (fun s ↦ 2 / s) t` on `t ≥ 2`. -/
theorem trigsTikhonovPoint_kinkConvexFun_Ici {t : ℝ} (ht2 : 2 ≤ t) :
    trigsTikhonovPoint kinkConvexFun (fun s ↦ 2 / s) t = 3 * t / (4 * (t + 1)) := by
  have ht_pos : 0 < t := by linarith
  have hε_pos : 0 < 2 / t := div_pos two_pos ht_pos
  have hf := isConvexC1Min_kinkConvexFun
  symm
  rw [trigsTikhonovPoint_apply]
  refine ConvexTikhonov.eq_tikhonovPoint_of_grad_add_smul_eq_zero hf.convexOn
    (fun z ↦ hf.hasGradientAt z) hε_pos ?_
  rcases eq_or_lt_of_le ht2 with rfl | hgt
  · rw [kinkConvexFun_grad]
    simp only [show (3 * (2 : ℝ) / (4 * (2 + 1)) ≤ 1 / 2) by norm_num, ↓reduceIte, smul_eq_mul]
    norm_num
  · have h1 : ¬ (3 * t / (4 * (t + 1)) ≤ 1 / 2) := by
      rw [not_le, div_lt_div_iff₀ zero_lt_two (by linarith)]
      linarith
    have h2 : 3 * t / (4 * (t + 1)) ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    rw [kinkConvexFun_grad]
    simp only [h1, ↓reduceIte, h2, smul_eq_mul]
    field_simp [ht_pos.ne', (by linarith : t + 1 ≠ 0)]
    ring

/-- Counterexample showing that a Tikhonov curve under `(\mathcal{H}_0)` and `(\mathcal{H}_1)`
need not be everywhere differentiable: `kinkConvexFun` and `\varepsilon(t) = 2 / t` satisfy every
hypothesis of `(\mathcal{H}_0)` and `(\mathcal{H}_1)` on `[1, +\infty)`, yet
`trigsTikhonovPoint kinkConvexFun (fun s ↦ 2 / s)` has left derivative `1 / 8` and right
derivative `1 / 12` at `t = 2`, and therefore fails to be differentiable at `t = 2`. -/
theorem lem1_ii_counterexample_not_differentiableAt :
    IsConvexC1Min kinkConvexFun ∧
      IsLipschitzOnBounded (gradient kinkConvexFun) ∧
      IsTikhonovSchedule (fun t ↦ 2 / t) 1 ∧
      IsControlledDecayH1 (3 / 2) 1 8 3 (fun t ↦ 2 / t) 1 1 ∧
      (∀ t ∈ Set.Icc (1 : ℝ) 2,
        trigsTikhonovPoint kinkConvexFun (fun s ↦ 2 / s) t = t / (t + 2)) ∧
      (∀ t ≥ (2 : ℝ),
        trigsTikhonovPoint kinkConvexFun (fun s ↦ 2 / s) t = 3 * t / (4 * (t + 1))) ∧
      HasDerivWithinAt (trigsTikhonovPoint kinkConvexFun (fun s ↦ 2 / s)) (1 / 8)
        (Set.Iio 2) 2 ∧
      HasDerivWithinAt (trigsTikhonovPoint kinkConvexFun (fun s ↦ 2 / s)) (1 / 12)
        (Set.Ioi 2) 2 ∧
      ¬ DifferentiableAt ℝ (trigsTikhonovPoint kinkConvexFun (fun s ↦ 2 / s)) 2 := by
  set φ : ℝ → ℝ := trigsTikhonovPoint kinkConvexFun (fun s ↦ 2 / s)
  have hIcc : ∀ t ∈ Set.Icc (1 : ℝ) 2, φ t = t / (t + 2) :=
    fun t ht ↦ trigsTikhonovPoint_kinkConvexFun_Icc ht.1 ht.2
  have hIci : ∀ t ≥ (2 : ℝ), φ t = 3 * t / (4 * (t + 1)) :=
    fun t ht ↦ trigsTikhonovPoint_kinkConvexFun_Ici ht
  have hleft : HasDerivWithinAt φ (1 / 8) (Set.Iio 2) 2 := by
    have hnum : HasDerivAt (fun t : ℝ ↦ t) 1 (2 : ℝ) := hasDerivAt_id (2 : ℝ)
    have hden : HasDerivAt (fun t : ℝ ↦ t + 2) 1 (2 : ℝ) := (hasDerivAt_id (2 : ℝ)).add_const 2
    have hd : HasDerivAt (fun t : ℝ ↦ t / (t + 2))
        ((1 * (2 + 2) - 2 * 1) / (2 + 2) ^ 2) (2 : ℝ) :=
      HasDerivAt.fun_div hnum hden (by norm_num)
    have hev : φ =ᶠ[𝓝[<] 2] fun t : ℝ ↦ t / (t + 2) := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2)] with t ht
      exact hIcc t ⟨ht.1.le, ht.2.le⟩
    have h0 : φ 2 = (2 : ℝ) / (2 + 2) := hIcc 2 ⟨by norm_num, le_rfl⟩
    rw [show ((1 * (2 + 2) - 2 * 1) / (2 + 2) ^ 2 : ℝ) = 1 / 8 by norm_num] at hd
    exact hd.hasDerivWithinAt.congr_of_eventuallyEq hev h0
  have hright : HasDerivWithinAt φ (1 / 12) (Set.Ioi 2) 2 := by
    have hd : HasDerivAt (fun t : ℝ ↦ 3 * t / (4 * (t + 1)))
        ((3 * (4 * (2 + 1)) - 3 * 2 * 4) / (4 * (2 + 1)) ^ 2) (2 : ℝ) := by
      have hnum : HasDerivAt (fun t : ℝ ↦ 3 * t) 3 (2 : ℝ) := by
        simpa using (hasDerivAt_id (2 : ℝ)).const_mul (3 : ℝ)
      have hden : HasDerivAt (fun t : ℝ ↦ 4 * (t + 1)) 4 (2 : ℝ) := by
        simpa using ((hasDerivAt_id (2 : ℝ)).add_const (1 : ℝ)).const_mul (4 : ℝ)
      exact HasDerivAt.fun_div hnum hden (by norm_num)
    have hev : φ =ᶠ[𝓝[>] 2] fun t : ℝ ↦ 3 * t / (4 * (t + 1)) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : (2 : ℝ) < t)
      exact hIci t ht.le
    have h0 : φ 2 = 3 * 2 / (4 * (2 + 1)) := hIci 2 le_rfl
    rw [show ((3 * (4 * (2 + 1)) - 3 * 2 * 4) / (4 * (2 + 1)) ^ 2 : ℝ) = 1 / 12 by
      norm_num] at hd
    exact hd.hasDerivWithinAt.congr_of_eventuallyEq hev h0
  have hndiff : ¬ DifferentiableAt ℝ φ 2 := by
    intro hdiff
    have hL : derivWithin φ (Set.Iio 2) 2 = 1 / 8 :=
      hleft.derivWithin (uniqueDiffWithinAt_Iio 2)
    have hR : derivWithin φ (Set.Ioi 2) 2 = 1 / 12 :=
      hright.derivWithin (uniqueDiffWithinAt_Ioi 2)
    have heqL : derivWithin φ (Set.Iio 2) 2 = deriv φ 2 :=
      hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 2)
    have heqR : derivWithin φ (Set.Ioi 2) 2 = deriv φ 2 :=
      hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 2)
    linarith
  exact ⟨isConvexC1Min_kinkConvexFun, isLipschitzOnBounded_grad_kinkConvexFun,
    isTikhonovSchedule_two_div, isControlledDecayH1_two_div, hIcc, hIci, hleft, hright, hndiff⟩

end Counterexample

/-! ### Main Lyapunov Energy Bound -/

section LyapunovBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma young_ineq_inner {α : ℝ} (hα : 0 < α) (u y : H) :
    -⟪u, y⟫ ≤ 1 / (2 * α) * ‖u‖ ^ 2 + α / 2 * ‖y‖ ^ 2 := by
  have hcs : |⟪u, y⟫| ≤ ‖u‖ * ‖y‖ := abs_real_inner_le_norm u y
  have hneg : -⟪u, y⟫ ≤ ‖u‖ * ‖y‖ := (neg_le_abs _).trans hcs
  have hsq : 0 ≤ (‖u‖ / Real.sqrt α - Real.sqrt α * ‖y‖) ^ 2 := sq_nonneg _
  have hsne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hid : (‖u‖ / Real.sqrt α - Real.sqrt α * ‖y‖) ^ 2 =
      ‖u‖ ^ 2 / α - 2 * (‖u‖ * ‖y‖) + α * ‖y‖ ^ 2 := by
    field_simp [hsne, hα.ne']
    rw [Real.sq_sqrt hα.le]
    ring
  have h1 : 2 * (‖u‖ * ‖y‖) ≤ ‖u‖ ^ 2 / α + α * ‖y‖ ^ 2 := by linarith
  have h2 : 1 / (2 * α) * ‖u‖ ^ 2 + α / 2 * ‖y‖ ^ 2 =
      (‖u‖ ^ 2 / α + α * ‖y‖ ^ 2) / 2 := by
    field_simp [hα.ne']
  linarith

variable [CompleteSpace H]

private lemma toDual_eq_innerSL (v : H) :
    InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by
  ext w
  simp

private lemma continuousOn_trigs_lyapunovEnergy {f : H → ℝ} (hf : IsConvexC1Min f)
    {ε : ℝ → ℝ} {t₀ : ℝ} (hε : IsTikhonovSchedule ε t₀) (lam : ℝ)
    {δ : ℝ} {x x' x'' : ℝ → H} (hsol : IsTrigsSol f ε δ x x' x'' t₀) :
    ContinuousOn
      (lyapunovEnergy f ε (fun s ↦ lam * Real.sqrt (ε s)) x x') (Set.Ici t₀) := by
  have hphi_x : ContinuousOn (fun s ↦ trigsPhi f ε s (x s)) (Set.Ici t₀) := by
    simp_rw [trigsPhi_apply]
    exact (hf.continuous.comp_continuousOn hsol.continuousOn).add
      ((hε.continuousOn.div_const 2).mul (hsol.continuousOn.norm.pow 2))
  have hxtik : ContinuousOn (trigsTikhonovPoint f ε) (Set.Ici t₀) := by
    have hc := (ConvexTikhonov.continuousOn_tikhonovPoint hf.isProper hf.convex_epigraph
      hf.lowerSemicontinuous).comp hε.continuousOn (fun s hs ↦ hε.pos hs)
    simpa only [trigsTikhonovPoint_def, Function.comp_def] using hc
  have hphi_tik : ContinuousOn (fun s ↦ trigsPhi f ε s (trigsTikhonovPoint f ε s))
      (Set.Ici t₀) :=
    fun s hs ↦ (hasDerivWithinAt_trigsPhi_trigsTikhonovPoint hf.convexOn hf.continuous hε
      hs).continuousWithinAt
  have htau : ContinuousOn (fun s ↦ lam * Real.sqrt (ε s)) (Set.Ici t₀) :=
    continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hε.continuousOn)
  have hv : ContinuousOn (fun s ↦
      (lam * Real.sqrt (ε s)) • (x s - trigsTikhonovPoint f ε s) + x' s) (Set.Ici t₀) :=
    (htau.smul (hsol.continuousOn.sub hxtik)).add hsol.continuousOn'
  have hE_eq : (fun s ↦ lyapunovEnergy f ε (fun u ↦ lam * Real.sqrt (ε u)) x x' s) =
      fun s ↦ (trigsPhi f ε s (x s) - trigsPhi f ε s (trigsTikhonovPoint f ε s)) +
        (1 / 2 : ℝ) * ‖(lam * Real.sqrt (ε s)) • (x s - trigsTikhonovPoint f ε s) + x' s‖ ^ 2 := by
    ext s
    rw [lyapunovEnergy_apply, lyapunovVelocity_apply]
  rw [show lyapunovEnergy f ε (fun s ↦ lam * Real.sqrt (ε s)) x x' =
      fun s ↦ (trigsPhi f ε s (x s) - trigsPhi f ε s (trigsTikhonovPoint f ε s)) +
        (1 / 2 : ℝ) * ‖(lam * Real.sqrt (ε s)) • (x s - trigsTikhonovPoint f ε s) + x' s‖ ^ 2 from
      hE_eq]
  exact (hphi_x.sub hphi_tik).add (continuousOn_const.mul (hv.norm.pow 2))

private lemma continuousOn_lyapRhsIntegrand {δ lam a c : ℝ} {ε : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hε : IsTikhonovSchedule ε t₀) (ht₀₁ : t₀ ≤ t₁) (cStar : ℝ) :
    ContinuousOn
      (fun s ↦ (cStar / 2) *
        ((lam * c + a) * lam * (derivWithin ε (Set.Ici t₀) s) ^ 2 / (ε s) ^ (3 / 2 : ℝ) -
          derivWithin ε (Set.Ici t₀) s) *
        dampingFactor δ lam ε t₀ t₁ s)
      (Set.Ici t₀) := by
  have hεp : ContinuousOn (derivWithin ε (Set.Ici t₀)) (Set.Ici t₀) :=
    hε.continuousOn_derivWithin
  have hrpow : ContinuousOn (fun s ↦ (ε s) ^ (3 / 2 : ℝ)) (Set.Ici t₀) :=
    hε.continuousOn.rpow_const (fun s hs ↦ Or.inl (hε.pos hs).ne')
  have hdiv : ContinuousOn
      (fun s ↦ (lam * c + a) * lam * (derivWithin ε (Set.Ici t₀) s) ^ 2 / (ε s) ^ (3 / 2 : ℝ))
      (Set.Ici t₀) :=
    (continuousOn_const.mul (hεp.pow 2)).div hrpow
      fun s hs ↦ (Real.rpow_pos_of_pos (hε.pos hs) _).ne'
  have hγ : ContinuousOn (dampingFactor δ lam ε t₀ t₁) (Set.Ici t₀) :=
    fun s hs ↦ (hasDerivWithinAt_dampingFactor hε ht₀₁ hs).continuousWithinAt
  exact (continuousOn_const.mul (hdiv.sub hεp)).mul hγ

private lemma hasDerivWithinAt_trigsPhi_sol {f : H → ℝ} (hf : IsConvexC1Min f)
    {ε : ℝ → ℝ} {δ t₀ t : ℝ} (hε : IsTikhonovSchedule ε t₀) {x x' x'' : ℝ → H}
    (hsol : IsTrigsSol f ε δ x x' x'' t₀) (ht : t₀ ≤ t) :
    HasDerivWithinAt (fun s ↦ trigsPhi f ε s (x s))
      (⟪gradient f (x t) + ε t • x t, x' t⟫ + derivWithin ε (Set.Ici t₀) t / 2 * ‖x t‖ ^ 2)
      (Set.Ici t₀) t := by
  have hx := hsol.hasDerivWithinAt ht
  have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ H (gradient f (x t))) (x t) :=
    (hf.hasGradientAt (x t)).hasFDerivAt
  have hfx : HasDerivWithinAt (fun s ↦ f (x s)) ⟪gradient f (x t), x' t⟫ (Set.Ici t₀) t := by
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hfd.comp_hasDerivWithinAt t hx
  have hε₂ : HasDerivWithinAt (fun s ↦ ε s / 2)
      (derivWithin ε (Set.Ici t₀) t / 2) (Set.Ici t₀) t :=
    (hε.hasDerivWithinAt ht).div_const 2
  have hquad : HasDerivWithinAt (fun s ↦ ε s / 2 * ‖x s‖ ^ 2)
      (derivWithin ε (Set.Ici t₀) t / 2 * ‖x t‖ ^ 2 + ε t * ⟪x t, x' t⟫) (Set.Ici t₀) t := by
    have hmul := hε₂.fun_mul hx.norm_sq
    convert hmul using 1
    ring
  have hsum := hfx.fun_add hquad
  have hgrad : ⟪gradient f (x t), x' t⟫ +
      (derivWithin ε (Set.Ici t₀) t / 2 * ‖x t‖ ^ 2 + ε t * ⟪x t, x' t⟫) =
      ⟪gradient f (x t) + ε t • x t, x' t⟫ + derivWithin ε (Set.Ici t₀) t / 2 * ‖x t‖ ^ 2 := by
    rw [inner_add_left, real_inner_smul_left]
    ring
  simpa only [trigsPhi_apply, hgrad] using hsum

private lemma hasDerivWithinAt_fixedTikhonovVelocity {f : H → ℝ}
    {ε : ℝ → ℝ} {δ lam t₀ t : ℝ} (hε : IsTikhonovSchedule ε t₀) {x x' x'' : ℝ → H}
    (hsol : IsTrigsSol f ε δ x x' x'' t₀) (ht : t₀ ≤ t) :
    let τ : ℝ → ℝ := fun s ↦ lam * Real.sqrt (ε s)
    let τ' : ℝ := lam * (derivWithin ε (Set.Ici t₀) t / (2 * Real.sqrt (ε t)))
    let w : ℝ → H := fun s ↦ τ s • (x s - trigsTikhonovPoint f ε t) + x' s
    HasDerivWithinAt w
      (τ' • (x t - trigsTikhonovPoint f ε t) + (τ t - δ * Real.sqrt (ε t)) • x' t -
        (gradient f (x t) + ε t • x t))
      (Set.Ici t₀) t := by
  intro τ τ' w
  have hτ : HasDerivWithinAt τ τ' (Set.Ici t₀) t :=
    ((hε.hasDerivWithinAt ht).sqrt (hε.pos ht).ne').const_mul lam
  have hx : HasDerivWithinAt (fun s ↦ x s - trigsTikhonovPoint f ε t)
      (x' t) (Set.Ici t₀) t :=
    (hsol.hasDerivWithinAt ht).sub_const _
  have hw_raw := (hτ.fun_smul hx).fun_add (hsol.hasDerivWithinAt' ht)
  have hode := hsol.ode_eq ht
  have hw_eq : τ t • x' t + τ' • (x t - trigsTikhonovPoint f ε t) + x'' t =
      τ' • (x t - trigsTikhonovPoint f ε t) + (τ t - δ * Real.sqrt (ε t)) • x' t -
        (gradient f (x t) + ε t • x t) := by
    have hxpp : x'' t = -(δ * Real.sqrt (ε t)) • x' t - (gradient f (x t) + ε t • x t) := by
      calc x'' t
          = (x'' t + (δ * Real.sqrt (ε t)) • x' t + gradient f (x t) + ε t • x t) -
              ((δ * Real.sqrt (ε t)) • x' t + (gradient f (x t) + ε t • x t)) := by module
        _ = -(δ * Real.sqrt (ε t)) • x' t - (gradient f (x t) + ε t • x t) := by
            rw [hode, zero_sub]
            module
    rw [hxpp]
    module
  simpa only [hw_eq] using hw_raw

private lemma lyap_pointwise_collapse {f : H → ℝ} (hf : IsConvexC1Min f)
    {δ lam a c : ℝ} {ε : ℝ → ℝ} {t₀ t₁ t : ℝ} (hH1 : IsControlledDecayH1 δ lam a c ε t₀ t₁)
    {x x' : ℝ → H} (ht : t₁ ≤ t) :
    let ε' := derivWithin ε (Set.Ici t₀) t
    let τ := lam * Real.sqrt (ε t)
    let τ' := lam * (ε' / (2 * Real.sqrt (ε t)))
    let μ := dampingRate δ lam ε t₀ t
    let xε := trigsTikhonovPoint f ε t
    let d := x t - xε
    let v := τ • d + x' t
    let w' := τ' • d + (τ - δ * Real.sqrt (ε t)) • x' t - (gradient f (x t) + ε t • x t)
    let E := lyapunovEnergy f ε (fun s ↦ lam * Real.sqrt (ε s)) x x' t
    μ * E + (⟪gradient f (x t) + ε t • x t, x' t⟫ + ε' / 2 * ‖x t‖ ^ 2) -
      1 / 2 * ε' * ‖xε‖ ^ 2 + ⟪v, w'⟫ + τ / (2 * a) * ‖x' t‖ ^ 2 +
      τ ^ 3 / (2 * (c * lam)) * ‖d‖ ^ 2 +
      (c * lam + a) * τ / 2 * (ε' / ε t * ‖trigsMinNorm f‖) ^ 2 ≤
      ‖trigsMinNorm f‖ ^ 2 / 2 * ((lam * c + a) * lam * ε' ^ 2 / (ε t) ^ (3 / 2 : ℝ) - ε') := by
  intro ε' τ τ' μ xε d v w' E
  have hε := hH1.schedule
  have ht₀ := hH1.le_start.trans ht
  have hε_pos : 0 < ε t := hε.pos ht₀
  have hsqrt_pos : 0 < Real.sqrt (ε t) := Real.sqrt_pos.mpr hε_pos
  have hε'_nonpos : ε' ≤ 0 := hε.derivWithin_nonpos ht₀
  have hδ : 0 < δ := hH1.pos_delta
  have ha : 1 < a := hH1.one_lt_a
  have hc : 1 < c := hH1.one_lt_c
  obtain ⟨hlo, _, _⟩ := hH1.lambda_range
  have hlam : 0 < lam := by linarith
  have hτ_pos : 0 < τ := mul_pos hlam hsqrt_pos
  have hfd : HasFDerivAt (trigsPhi f ε t) (innerSL ℝ (gradient f (x t) + ε t • x t)) (x t) := by
    simpa only [toDual_eq_innerSL] using
      (hasGradientAt_trigsPhi ε t (hf.differentiable (x t))).hasFDerivAt
  have hsc_raw := (strongConvexOn_trigsPhi hf.convexOn ε t).add_inner_add_half_le_of_hasFDerivAt
    (g := fun y ↦ gradient f y + ε t • y) hfd xε
  have hrev : xε - x t = -d := by dsimp only [d]; abel
  rw [hrev, inner_neg_right, norm_neg] at hsc_raw
  have hA0 : -τ * ⟪gradient f (x t) + ε t • x t, d⟫ ≤
      -τ * (trigsPhi f ε t (x t) - trigsPhi f ε t xε) - τ * ε t / 2 * ‖d‖ ^ 2 := by
    have h1 : -⟪gradient f (x t) + ε t • x t, d⟫ ≤
        -(trigsPhi f ε t (x t) - trigsPhi f ε t xε) - ε t / 2 * ‖d‖ ^ 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hτ_pos.le
    linarith
  have hvw_exp : ⟪v, w'⟫ =
      τ' * τ * ‖d‖ ^ 2 + (τ' + τ ^ 2 - δ * τ * Real.sqrt (ε t)) * ⟪d, x' t⟫ +
        (τ - δ * Real.sqrt (ε t)) * ‖x' t‖ ^ 2 - τ * ⟪gradient f (x t) + ε t • x t, d⟫ -
        ⟪gradient f (x t) + ε t • x t, x' t⟫ := by
    have hcomm : ⟪x' t, d⟫ = ⟪d, x' t⟫ := real_inner_comm _ _
    have hinner1 : ⟪d, τ' • d + (τ - δ * Real.sqrt (ε t)) • x' t -
          (gradient f (x t) + ε t • x t)⟫ =
        τ' * ‖d‖ ^ 2 + (τ - δ * Real.sqrt (ε t)) * ⟪d, x' t⟫ -
          ⟪gradient f (x t) + ε t • x t, d⟫ := by
      rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm d (gradient f (x t) + ε t • x t)]
    have hinner2 : ⟪x' t, τ' • d + (τ - δ * Real.sqrt (ε t)) • x' t -
          (gradient f (x t) + ε t • x t)⟫ =
        τ' * ⟪d, x' t⟫ + (τ - δ * Real.sqrt (ε t)) * ‖x' t‖ ^ 2 -
          ⟪gradient f (x t) + ε t • x t, x' t⟫ := by
      rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hcomm, real_inner_comm (x' t) (gradient f (x t) + ε t • x t)]
    dsimp only [v, w']
    rw [inner_add_left, real_inner_smul_left, hinner1, hinner2]
    ring
  have hv_norm : ‖v‖ ^ 2 = τ ^ 2 * ‖d‖ ^ 2 + 2 * τ * ⟪d, x' t⟫ + ‖x' t‖ ^ 2 := by
    dsimp only [v]
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hτ_pos.le, real_inner_smul_left, mul_pow]
    ring
  have hE_exp : E = (trigsPhi f ε t (x t) - trigsPhi f ε t xε) +
      (1 / 2 : ℝ) * (τ ^ 2 * ‖d‖ ^ 2 + 2 * τ * ⟪d, x' t⟫ + ‖x' t‖ ^ 2) := by
    dsimp only [E]
    rw [lyapunovEnergy_apply, lyapunovVelocity_apply]
    change (trigsPhi f ε t (x t) - trigsPhi f ε t xε) + (1 / 2 : ℝ) * ‖v‖ ^ 2 = _
    rw [hv_norm]
  have hsqrt_sq : Real.sqrt (ε t) ^ 2 = ε t := Real.sq_sqrt hε_pos.le
  have hμ_cancel : τ' + τ ^ 2 - δ * τ * Real.sqrt (ε t) + μ * τ = 0 := by
    dsimp only [τ', τ, μ]
    rw [dampingRate_apply]
    field_simp [hsqrt_pos.ne', hε_pos.ne']
    have hs3 : Real.sqrt (ε t) ^ 3 = Real.sqrt (ε t) * ε t := by
      rw [pow_succ', hsqrt_sq]
    rw [hs3, hsqrt_sq]
    ring
  have hpow32 : (ε t) ^ (3 / 2 : ℝ) = Real.sqrt (ε t) * ε t := by
    have h32 : (3 / 2 : ℝ) = 1 / 2 + 1 := by ring
    rw [h32, Real.rpow_add' hε_pos.le (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
  have hderiv_inv : derivWithin (fun s ↦ (Real.sqrt (ε s))⁻¹) (Set.Ici t₀) t =
      -ε' / (2 * (ε t) ^ (3 / 2 : ℝ)) :=
    hε.derivWithin_inv_sqrt ht₀
  have hH1_bound := hH1.derivWithin_inv_sqrt_le ht
  rw [hderiv_inv] at hH1_bound
  have hA_le : -ε' + 2 * (δ - 2 * lam) * (ε t) ^ (3 / 2 : ℝ) ≤ 0 := by
    have h1 : -ε' / (2 * (ε t) ^ (3 / 2 : ℝ)) ≤ 2 * lam - δ := hH1_bound.trans (min_le_left _ _)
    have h32_pos : 0 < 2 * (ε t) ^ (3 / 2 : ℝ) :=
      mul_pos two_pos (Real.rpow_pos_of_pos hε_pos _)
    have h2 : -ε' ≤ (2 * lam - δ) * (2 * (ε t) ^ (3 / 2 : ℝ)) := (div_le_iff₀ h32_pos).1 h1
    linarith
  have hB_le : 2 * ((1 + 1 / a) * lam - δ) * (ε t) ^ (3 / 2 : ℝ) - ε' ≤ 0 := by
    have h1 : -ε' / (2 * (ε t) ^ (3 / 2 : ℝ)) ≤ δ - (a + 1) / a * lam :=
      hH1_bound.trans (min_le_right _ _)
    have h32_pos : 0 < 2 * (ε t) ^ (3 / 2 : ℝ) :=
      mul_pos two_pos (Real.rpow_pos_of_pos hε_pos _)
    have h2 : -ε' ≤ (δ - (a + 1) / a * lam) * (2 * (ε t) ^ (3 / 2 : ℝ)) :=
      (div_le_iff₀ h32_pos).1 h1
    have ha0 : a ≠ 0 := (by linarith : 0 < a).ne'
    have heq : 2 * ((1 + 1 / a) * lam - δ) = -(2 * (δ - (a + 1) / a * lam)) := by
      field_simp [ha0]
      ring
    linarith [show 2 * ((1 + 1 / a) * lam - δ) * (ε t) ^ (3 / 2 : ℝ) =
      -(2 * (δ - (a + 1) / a * lam) * (ε t) ^ (3 / 2 : ℝ)) by rw [heq]; ring]
  have hC_le : lam * ε' + 2 * ((δ + 1 / c) * lam - lam ^ 2 - 1) * (ε t) ^ (3 / 2 : ℝ) ≤ 0 := by
    have h1 : lam * ε' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam.le hε'_nonpos
    have h2 : ((δ + 1 / c) * lam - lam ^ 2 - 1) * (ε t) ^ (3 / 2 : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hH1.quad_nonpos (Real.rpow_nonneg hε_pos.le _)
    linarith
  have hgap_nn : 0 ≤ trigsPhi f ε t (x t) - trigsPhi f ε t xε :=
    sub_nonneg.mpr (isMinOn_trigsPhi_trigsTikhonovPoint hf.convexOn hf.continuous hε_pos
      (Set.mem_univ (x t)))
  have hterm_gap : (μ - τ) * (trigsPhi f ε t (x t) - trigsPhi f ε t xε) ≤ 0 := by
    have hcoeff : μ - τ = (-ε' + 2 * (δ - 2 * lam) * (ε t) ^ (3 / 2 : ℝ)) / (2 * ε t) := by
      dsimp only [μ, τ]
      rw [dampingRate_apply, hpow32]
      field_simp [hε_pos.ne']
      ring
    rw [hcoeff]
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg hA_le (by positivity)) hgap_nn
  have hterm_vel : ((1 + 1 / (2 * a)) * τ - δ * Real.sqrt (ε t) + μ / 2) * ‖x' t‖ ^ 2 ≤ 0 := by
    have ha0 : a ≠ 0 := (by linarith : 0 < a).ne'
    have hcoeff : (1 + 1 / (2 * a)) * τ - δ * Real.sqrt (ε t) + μ / 2 =
        (2 * ((1 + 1 / a) * lam - δ) * (ε t) ^ (3 / 2 : ℝ) - ε') / (4 * ε t) := by
      dsimp only [τ, μ]
      rw [dampingRate_apply, hpow32]
      field_simp [ha0, hε_pos.ne']
      ring
    rw [hcoeff]
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg hB_le (by positivity)) (sq_nonneg _)
  have hterm_dist : (τ' * τ - τ * ε t / 2 + τ ^ 3 / (2 * (c * lam)) + μ * τ ^ 2 / 2) *
      ‖d‖ ^ 2 ≤ 0 := by
    have hc0 : c ≠ 0 := (by linarith : 0 < c).ne'
    have hcoeff : τ' * τ - τ * ε t / 2 + τ ^ 3 / (2 * (c * lam)) + μ * τ ^ 2 / 2 =
        lam / 4 * (lam * ε' + 2 * ((δ + 1 / c) * lam - lam ^ 2 - 1) * (ε t) ^ (3 / 2 : ℝ)) := by
      dsimp only [τ', τ, μ]
      rw [dampingRate_apply, hpow32]
      field_simp [hsqrt_pos.ne', hε_pos.ne', hlam.ne', hc0]
      have hs3 : Real.sqrt (ε t) ^ 3 = Real.sqrt (ε t) * ε t := by
        rw [pow_succ', hsqrt_sq]
      rw [hs3, hsqrt_sq]
      ring
    rw [hcoeff]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hC_le) (sq_nonneg _)
  have hterm_x : ε' / 2 * ‖x t‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hnorm_xε : ‖xε‖ ≤ ‖trigsMinNorm f‖ :=
    norm_trigsTikhonovPoint_le_norm_trigsMinNorm hf hε_pos
  have hsq_xε : ‖xε‖ ^ 2 ≤ ‖trigsMinNorm f‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_xε 2
  have hterm_xstar1 : -1 / 2 * ε' * ‖xε‖ ^ 2 ≤ -1 / 2 * ε' * ‖trigsMinNorm f‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hsq_xε (by linarith)
  have hterm_xstar2 : (c * lam + a) * τ / 2 * (ε' / ε t * ‖trigsMinNorm f‖) ^ 2 =
      ‖trigsMinNorm f‖ ^ 2 / 2 * ((lam * c + a) * lam * ε' ^ 2 / (ε t) ^ (3 / 2 : ℝ)) := by
    dsimp only [τ]
    rw [hpow32]
    field_simp [hsqrt_pos.ne', hε_pos.ne']
    rw [hsqrt_sq]
    ring
  have halg : μ * E + (⟪gradient f (x t) + ε t • x t, x' t⟫ + ε' / 2 * ‖x t‖ ^ 2) -
      1 / 2 * ε' * ‖xε‖ ^ 2 + ⟪v, w'⟫ + τ / (2 * a) * ‖x' t‖ ^ 2 +
      τ ^ 3 / (2 * (c * lam)) * ‖d‖ ^ 2 =
      (μ - τ) * (trigsPhi f ε t (x t) - trigsPhi f ε t xε) +
        ((1 + 1 / (2 * a)) * τ - δ * Real.sqrt (ε t) + μ / 2) * ‖x' t‖ ^ 2 +
        (τ' * τ + τ ^ 3 / (2 * (c * lam)) + μ * τ ^ 2 / 2) * ‖d‖ ^ 2 +
        ε' / 2 * ‖x t‖ ^ 2 + (-1 / 2 * ε' * ‖xε‖ ^ 2) +
        (τ * (trigsPhi f ε t (x t) - trigsPhi f ε t xε) -
          τ * ⟪gradient f (x t) + ε t • x t, d⟫) +
        (τ' + τ ^ 2 - δ * τ * Real.sqrt (ε t) + μ * τ) * ⟪d, x' t⟫ := by
    rw [hvw_exp, hE_exp]
    ring
  have hcomb : μ * E + (⟪gradient f (x t) + ε t • x t, x' t⟫ + ε' / 2 * ‖x t‖ ^ 2) -
      1 / 2 * ε' * ‖xε‖ ^ 2 + ⟪v, w'⟫ + τ / (2 * a) * ‖x' t‖ ^ 2 +
      τ ^ 3 / (2 * (c * lam)) * ‖d‖ ^ 2 ≤
      (μ - τ) * (trigsPhi f ε t (x t) - trigsPhi f ε t xε) +
        ((1 + 1 / (2 * a)) * τ - δ * Real.sqrt (ε t) + μ / 2) * ‖x' t‖ ^ 2 +
        (τ' * τ - τ * ε t / 2 + τ ^ 3 / (2 * (c * lam)) + μ * τ ^ 2 / 2) * ‖d‖ ^ 2 +
        ε' / 2 * ‖x t‖ ^ 2 + (-1 / 2 * ε' * ‖xε‖ ^ 2) := by
    rw [halg, hμ_cancel, zero_mul, add_zero]
    linarith [hA0]
  linarith [hterm_gap, hterm_vel, hterm_dist, hterm_x, hterm_xstar1, hterm_xstar2]

private lemma slope_dampingFactor_mul_lyapunovEnergy_le {f : H → ℝ} (hf : IsConvexC1Min f)
    {δ lam a c : ℝ} {ε : ℝ → ℝ} {t₀ t₁ t s : ℝ} (hH1 : IsControlledDecayH1 δ lam a c ε t₀ t₁)
    {x x' : ℝ → H} (ht : t₁ ≤ t) (hs : t < s) :
    let τ : ℝ → ℝ := fun u ↦ lam * Real.sqrt (ε u)
    let γ : ℝ → ℝ := dampingFactor δ lam ε t₀ t₁
    let xε : H := trigsTikhonovPoint f ε t
    let E : ℝ → ℝ := lyapunovEnergy f ε τ x x'
    let v : ℝ → H := lyapunovVelocity f ε τ x x'
    let w : ℝ → H := fun u ↦ τ u • (x u - xε) + x' u
    slope (fun u ↦ γ u * E u) t s ≤
      slope γ t s * E s + γ t * (
        slope (fun u ↦ trigsPhi f ε u (x u)) t s -
        slope (fun u ↦ trigsPhi f ε u (trigsTikhonovPoint f ε u)) t s +
        ⟪v t, slope w t s⟫ +
        τ t / (2 * a) * ‖x' t‖ ^ 2 +
        (τ t) ^ 3 / (2 * (c * lam)) * ‖x t - xε‖ ^ 2 +
        (c * lam + a) * τ t / 2 * (slope ε t s * (‖trigsMinNorm f‖ / ε t)) ^ 2 +
        |τ t - τ s| * ‖v t‖ * (|slope ε t s| * (‖trigsMinNorm f‖ / ε t)) +
        (s - t) * (‖slope w t s‖ ^ 2 +
          (τ s) ^ 2 * (slope ε t s * (‖trigsMinNorm f‖ / ε t)) ^ 2)) := by
  intro τ γ xε E v w
  have hε := hH1.schedule
  have ht₀ := hH1.le_start.trans ht
  have hs₀ : t₀ ≤ s := ht₀.trans hs.le
  have hst : 0 < s - t := sub_pos.mpr hs
  have hε_pos : 0 < ε t := hε.pos ht₀
  have hsqrt_pos : 0 < Real.sqrt (ε t) := Real.sqrt_pos.mpr hε_pos
  have ha : 1 < a := hH1.one_lt_a
  have hc : 1 < c := hH1.one_lt_c
  have hlam : 0 < lam := by linarith [hH1.lambda_range.1, hH1.pos_delta]
  have hτ_pos : 0 < τ t := mul_pos hlam hsqrt_pos
  have hb_pos : 0 < c * lam := mul_pos (by linarith) hlam
  have hγ_pos : 0 < γ t := dampingFactor_pos δ lam ε t₀ t₁ t
  have hF_split : slope (fun u ↦ γ u * E u) t s = slope γ t s * E s + γ t * slope E t s := by
    simp only [slope_def_field]
    field_simp [hst.ne']
    ring
  have hvs_sub : v s - v t = (w s - w t) - τ s • (trigsTikhonovPoint f ε s - xε) := by
    simp only [v, lyapunovVelocity_apply, w, xε]
    module
  have hv_sq : (1 / 2 : ℝ) * (‖v s‖ ^ 2 - ‖v t‖ ^ 2) =
      ⟪v t, w s - w t⟫ - τ s * ⟪v t, trigsTikhonovPoint f ε s - xε⟫ +
        (1 / 2 : ℝ) * ‖v s - v t‖ ^ 2 := by
    have hid1 : ‖v s‖ ^ 2 - ‖v t‖ ^ 2 = 2 * ⟪v t, v s - v t⟫ + ‖v s - v t‖ ^ 2 := by
      have h := norm_add_sq_real (v t) (v s - v t)
      rw [add_sub_cancel] at h
      linarith
    rw [hid1, hvs_sub, inner_sub_right, real_inner_smul_right]
    ring
  have hE_split : slope E t s =
      slope (fun u ↦ trigsPhi f ε u (x u)) t s -
      slope (fun u ↦ trigsPhi f ε u (trigsTikhonovPoint f ε u)) t s +
      ⟪v t, slope w t s⟫ -
      τ s * ⟪v t, slope (trigsTikhonovPoint f ε) t s⟫ +
      (1 / 2 : ℝ) * (‖v s - v t‖ ^ 2 / (s - t)) := by
    have hinner_w : ⟪v t, slope w t s⟫ = (s - t)⁻¹ * ⟪v t, w s - w t⟫ := by
      rw [slope_def_module, real_inner_smul_right]
    have hinner_x : ⟪v t, slope (trigsTikhonovPoint f ε) t s⟫ =
        (s - t)⁻¹ * ⟪v t, trigsTikhonovPoint f ε s - xε⟫ := by
      rw [slope_def_module, real_inner_smul_right]
    simp only [slope_def_field, E, lyapunovEnergy_apply, hinner_w, hinner_x, xε]
    have hnum : (trigsPhi f ε s (x s) - trigsPhi f ε s (trigsTikhonovPoint f ε s)) +
          1 / 2 * ‖v s‖ ^ 2 -
          ((trigsPhi f ε t (x t) - trigsPhi f ε t (trigsTikhonovPoint f ε t)) +
            1 / 2 * ‖v t‖ ^ 2) =
        (trigsPhi f ε s (x s) - trigsPhi f ε t (x t)) -
          (trigsPhi f ε s (trigsTikhonovPoint f ε s) -
            trigsPhi f ε t (trigsTikhonovPoint f ε t)) +
          1 / 2 * (‖v s‖ ^ 2 - ‖v t‖ ^ 2) := by ring
    rw [hnum, hv_sq]
    dsimp only [xε]
    field_simp [hst.ne']
    ring
  have hΔ_bound : ‖slope (trigsTikhonovPoint f ε) t s‖ ≤
      |slope ε t s| * (‖trigsMinNorm f‖ / ε t) := by
    have hdiff := (norm_trigsTikhonovPoint_sub_le hf hε hs₀ ht₀).2
    rw [slope_def_module, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst.le)]
    have hslope_abs : |slope ε t s| = (s - t)⁻¹ * |ε s - ε t| := by
      rw [slope_def_field, abs_div, abs_of_pos hst, div_eq_inv_mul]
    rw [hslope_abs]
    calc (s - t)⁻¹ * ‖trigsTikhonovPoint f ε s - trigsTikhonovPoint f ε t‖
        ≤ (s - t)⁻¹ * (|ε s - ε t| / ε t * ‖trigsMinNorm f‖) :=
          mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hst.le)
      _ = (s - t)⁻¹ * |ε s - ε t| * (‖trigsMinNorm f‖ / ε t) := by ring
  have hyoung1 : -τ t * ⟪x' t, slope (trigsTikhonovPoint f ε) t s⟫ ≤
      τ t / (2 * a) * ‖x' t‖ ^ 2 +
        a * τ t / 2 * ‖slope (trigsTikhonovPoint f ε) t s‖ ^ 2 := by
    have hy := young_ineq_inner (by linarith : 0 < a) (x' t) (slope (trigsTikhonovPoint f ε) t s)
    have h1 := mul_le_mul_of_nonneg_left hy hτ_pos.le
    have hL : τ t * -⟪x' t, slope (trigsTikhonovPoint f ε) t s⟫ =
        -τ t * ⟪x' t, slope (trigsTikhonovPoint f ε) t s⟫ := by ring
    have hR : τ t * (1 / (2 * a) * ‖x' t‖ ^ 2 +
          a / 2 * ‖slope (trigsTikhonovPoint f ε) t s‖ ^ 2) =
        τ t / (2 * a) * ‖x' t‖ ^ 2 +
          a * τ t / 2 * ‖slope (trigsTikhonovPoint f ε) t s‖ ^ 2 := by ring
    linarith
  have hyoung2 : -(τ t) ^ 2 * ⟪x t - xε, slope (trigsTikhonovPoint f ε) t s⟫ ≤
      (τ t) ^ 3 / (2 * (c * lam)) * ‖x t - xε‖ ^ 2 +
        c * lam * τ t / 2 * ‖slope (trigsTikhonovPoint f ε) t s‖ ^ 2 := by
    have hα : 0 < c * lam / τ t := div_pos hb_pos hτ_pos
    have hy := young_ineq_inner hα (x t - xε) (slope (trigsTikhonovPoint f ε) t s)
    have h1 := mul_le_mul_of_nonneg_left hy (sq_nonneg (τ t))
    have hL : (τ t) ^ 2 * -⟪x t - xε, slope (trigsTikhonovPoint f ε) t s⟫ =
        -(τ t) ^ 2 * ⟪x t - xε, slope (trigsTikhonovPoint f ε) t s⟫ := by ring
    have hR : (τ t) ^ 2 * (1 / (2 * (c * lam / τ t)) * ‖x t - xε‖ ^ 2 +
          c * lam / τ t / 2 * ‖slope (trigsTikhonovPoint f ε) t s‖ ^ 2) =
        (τ t) ^ 3 / (2 * (c * lam)) * ‖x t - xε‖ ^ 2 +
          c * lam * τ t / 2 * ‖slope (trigsTikhonovPoint f ε) t s‖ ^ 2 := by
      field_simp [hb_pos.ne', hτ_pos.ne']
    linarith
  have hrem1 : (τ t - τ s) * ⟪v t, slope (trigsTikhonovPoint f ε) t s⟫ ≤
      |τ t - τ s| * ‖v t‖ * (|slope ε t s| * (‖trigsMinNorm f‖ / ε t)) := by
    have h1 : (τ t - τ s) * ⟪v t, slope (trigsTikhonovPoint f ε) t s⟫ ≤
        |τ t - τ s| * |⟪v t, slope (trigsTikhonovPoint f ε) t s⟫| := by
      rw [← abs_mul]
      exact le_abs_self _
    have h2 : |⟪v t, slope (trigsTikhonovPoint f ε) t s⟫| ≤
        ‖v t‖ * ‖slope (trigsTikhonovPoint f ε) t s‖ := abs_real_inner_le_norm _ _
    calc (τ t - τ s) * ⟪v t, slope (trigsTikhonovPoint f ε) t s⟫
        ≤ |τ t - τ s| * (‖v t‖ * ‖slope (trigsTikhonovPoint f ε) t s‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _ ≤ |τ t - τ s| * (‖v t‖ * (|slope ε t s| * (‖trigsMinNorm f‖ / ε t))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hΔ_bound (norm_nonneg _)) (abs_nonneg _)
      _ = |τ t - τ s| * ‖v t‖ * (|slope ε t s| * (‖trigsMinNorm f‖ / ε t)) := by ring
  have h4_bound : -τ s * ⟪v t, slope (trigsTikhonovPoint f ε) t s⟫ ≤
      τ t / (2 * a) * ‖x' t‖ ^ 2 +
      (τ t) ^ 3 / (2 * (c * lam)) * ‖x t - xε‖ ^ 2 +
      (c * lam + a) * τ t / 2 * (slope ε t s * (‖trigsMinNorm f‖ / ε t)) ^ 2 +
      |τ t - τ s| * ‖v t‖ * (|slope ε t s| * (‖trigsMinNorm f‖ / ε t)) := by
    have hsplit : -τ s * ⟪v t, slope (trigsTikhonovPoint f ε) t s⟫ =
        -(τ t) ^ 2 * ⟪x t - xε, slope (trigsTikhonovPoint f ε) t s⟫ +
        (-τ t * ⟪x' t, slope (trigsTikhonovPoint f ε) t s⟫) +
        (τ t - τ s) * ⟪v t, slope (trigsTikhonovPoint f ε) t s⟫ := by
      dsimp only [v, lyapunovVelocity_apply, xε]
      rw [inner_add_left, real_inner_smul_left]
      ring
    have hΔ_sq : ‖slope (trigsTikhonovPoint f ε) t s‖ ^ 2 ≤
        (slope ε t s * (‖trigsMinNorm f‖ / ε t)) ^ 2 := by
      have h1 : ‖slope (trigsTikhonovPoint f ε) t s‖ ^ 2 ≤
          (|slope ε t s| * (‖trigsMinNorm f‖ / ε t)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hΔ_bound 2
      rwa [mul_pow, sq_abs, ← mul_pow] at h1
    have hcoeff_nn : 0 ≤ (c * lam + a) * τ t / 2 := by positivity
    have hsum_Δ : a * τ t / 2 * ‖slope (trigsTikhonovPoint f ε) t s‖ ^ 2 +
          c * lam * τ t / 2 * ‖slope (trigsTikhonovPoint f ε) t s‖ ^ 2 ≤
        (c * lam + a) * τ t / 2 * (slope ε t s * (‖trigsMinNorm f‖ / ε t)) ^ 2 := by
      have hid : a * τ t / 2 * ‖slope (trigsTikhonovPoint f ε) t s‖ ^ 2 +
            c * lam * τ t / 2 * ‖slope (trigsTikhonovPoint f ε) t s‖ ^ 2 =
          (c * lam + a) * τ t / 2 * ‖slope (trigsTikhonovPoint f ε) t s‖ ^ 2 := by ring
      rw [hid]
      exact mul_le_mul_of_nonneg_left hΔ_sq hcoeff_nn
    linarith
  have h5_bound : (1 / 2 : ℝ) * (‖v s - v t‖ ^ 2 / (s - t)) ≤
      (s - t) * (‖slope w t s‖ ^ 2 +
        (τ s) ^ 2 * (slope ε t s * (‖trigsMinNorm f‖ / ε t)) ^ 2) := by
    have hnorm_vs : ‖v s - v t‖ ≤
        (s - t) * (‖slope w t s‖ + |τ s| * ‖slope (trigsTikhonovPoint f ε) t s‖) := by
      have hinv : (s - t) • slope w t s = w s - w t := by
        rw [slope_def_module, smul_smul, mul_inv_cancel₀ hst.ne', one_smul]
      have hinv2 : (s - t) • slope (trigsTikhonovPoint f ε) t s =
          trigsTikhonovPoint f ε s - xε := by
        rw [slope_def_module, smul_smul, mul_inv_cancel₀ hst.ne', one_smul]
      have heq_sub : v s - v t =
          (s - t) • (slope w t s - τ s • slope (trigsTikhonovPoint f ε) t s) := by
        rw [smul_sub, smul_smul, mul_comm (s - t) (τ s), ← smul_smul, hinv, hinv2]
        exact hvs_sub
      rw [heq_sub, norm_smul, Real.norm_of_nonneg hst.le]
      refine mul_le_mul_of_nonneg_left ?_ hst.le
      calc ‖slope w t s - τ s • slope (trigsTikhonovPoint f ε) t s‖
          ≤ ‖slope w t s‖ + ‖τ s • slope (trigsTikhonovPoint f ε) t s‖ := norm_sub_le _ _
        _ = ‖slope w t s‖ + |τ s| * ‖slope (trigsTikhonovPoint f ε) t s‖ := by
            rw [norm_smul, Real.norm_eq_abs]
    have hsq_vs : ‖v s - v t‖ ^ 2 ≤
        2 * (s - t) ^ 2 * (‖slope w t s‖ ^ 2 +
          (τ s) ^ 2 * (slope ε t s * (‖trigsMinNorm f‖ / ε t)) ^ 2) := by
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_vs 2
      have h2ab : (‖slope w t s‖ + |τ s| * ‖slope (trigsTikhonovPoint f ε) t s‖) ^ 2 ≤
          2 * (‖slope w t s‖ ^ 2 + (|τ s| * ‖slope (trigsTikhonovPoint f ε) t s‖) ^ 2) := by
        nlinarith [sq_nonneg (‖slope w t s‖ - |τ s| * ‖slope (trigsTikhonovPoint f ε) t s‖)]
      have hΔ_sq2 : (|τ s| * ‖slope (trigsTikhonovPoint f ε) t s‖) ^ 2 ≤
          (τ s) ^ 2 * (slope ε t s * (‖trigsMinNorm f‖ / ε t)) ^ 2 := by
        rw [mul_pow, sq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hΔ_bound 2
        rwa [mul_pow, sq_abs, ← mul_pow] at h1
      have hcomb : (‖slope w t s‖ + |τ s| * ‖slope (trigsTikhonovPoint f ε) t s‖) ^ 2 ≤
          2 * (‖slope w t s‖ ^ 2 +
            (τ s) ^ 2 * (slope ε t s * (‖trigsMinNorm f‖ / ε t)) ^ 2) := by
        linarith [h2ab, hΔ_sq2]
      calc ‖v s - v t‖ ^ 2
          ≤ ((s - t) * (‖slope w t s‖ + |τ s| * ‖slope (trigsTikhonovPoint f ε) t s‖)) ^ 2 :=
            hsq1
        _ = (s - t) ^ 2 *
            (‖slope w t s‖ + |τ s| * ‖slope (trigsTikhonovPoint f ε) t s‖) ^ 2 :=
            mul_pow _ _ _
        _ ≤ (s - t) ^ 2 * (2 * (‖slope w t s‖ ^ 2 +
            (τ s) ^ 2 * (slope ε t s * (‖trigsMinNorm f‖ / ε t)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcomb (sq_nonneg _)
        _ = 2 * (s - t) ^ 2 * (‖slope w t s‖ ^ 2 +
            (τ s) ^ 2 * (slope ε t s * (‖trigsMinNorm f‖ / ε t)) ^ 2) := by ring
    have hdiv := div_le_div_of_nonneg_right hsq_vs hst.le
    have hrhs_eq : 2 * (s - t) ^ 2 * (‖slope w t s‖ ^ 2 +
          (τ s) ^ 2 * (slope ε t s * (‖trigsMinNorm f‖ / ε t)) ^ 2) / (s - t) =
        2 * ((s - t) * (‖slope w t s‖ ^ 2 +
          (τ s) ^ 2 * (slope ε t s * (‖trigsMinNorm f‖ / ε t)) ^ 2)) := by
      field_simp [hst.ne']
    rw [hrhs_eq] at hdiv
    linarith
  have hE_le : slope E t s ≤
      slope (fun u ↦ trigsPhi f ε u (x u)) t s -
      slope (fun u ↦ trigsPhi f ε u (trigsTikhonovPoint f ε u)) t s +
      ⟪v t, slope w t s⟫ +
      τ t / (2 * a) * ‖x' t‖ ^ 2 +
      (τ t) ^ 3 / (2 * (c * lam)) * ‖x t - xε‖ ^ 2 +
      (c * lam + a) * τ t / 2 * (slope ε t s * (‖trigsMinNorm f‖ / ε t)) ^ 2 +
      |τ t - τ s| * ‖v t‖ * (|slope ε t s| * (‖trigsMinNorm f‖ / ε t)) +
      (s - t) * (‖slope w t s‖ ^ 2 +
        (τ s) ^ 2 * (slope ε t s * (‖trigsMinNorm f‖ / ε t)) ^ 2) := by
    rw [hE_split]
    linarith [h4_bound, h5_bound]
  rw [hF_split]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hE_le hγ_pos.le) _

private lemma upperRightDini_dampingFactor_mul_lyapunovEnergy_le {f : H → ℝ}
    (hf : IsConvexC1Min f) {δ lam a c : ℝ} {ε : ℝ → ℝ} {t₀ t₁ t : ℝ}
    (hH1 : IsControlledDecayH1 δ lam a c ε t₀ t₁) {x x' x'' : ℝ → H}
    (hsol : IsTrigsSol f ε δ x x' x'' t₀) (ht : t₁ ≤ t) :
    let τ : ℝ → ℝ := fun s ↦ lam * Real.sqrt (ε s)
    let γ : ℝ → ℝ := dampingFactor δ lam ε t₀ t₁
    let F : ℝ → ℝ := fun s ↦ γ s * lyapunovEnergy f ε τ x x' s
    let G : ℝ → ℝ := fun s ↦ (‖trigsMinNorm f‖ ^ 2 / 2) *
      ((lam * c + a) * lam * (derivWithin ε (Set.Ici t₀) s) ^ 2 / (ε s) ^ (3 / 2 : ℝ) -
        derivWithin ε (Set.Ici t₀) s) * γ s
    Real.upperRightDini F t ≤ (G t : EReal) := by
  intro τ γ F G
  have hε := hH1.schedule
  have ht₀₁ := hH1.le_start
  have ht₀ := ht₀₁.trans ht
  have hε_pos : 0 < ε t := hε.pos ht₀
  have hsqrt_pos : 0 < Real.sqrt (ε t) := Real.sqrt_pos.mpr hε_pos
  have ha : 1 < a := hH1.one_lt_a
  have hc : 1 < c := hH1.one_lt_c
  have hlam : 0 < lam := by linarith [hH1.lambda_range.1, hH1.pos_delta]
  have hγ_pos : 0 < γ t := dampingFactor_pos δ lam ε t₀ t₁ t
  set ε' := derivWithin ε (Set.Ici t₀) t
  set τ' := lam * (ε' / (2 * Real.sqrt (ε t)))
  set μ := dampingRate δ lam ε t₀ t
  set xε := trigsTikhonovPoint f ε t
  set E : ℝ → ℝ := lyapunovEnergy f ε τ x x'
  set v : ℝ → H := lyapunovVelocity f ε τ x x'
  set w : ℝ → H := fun s ↦ τ s • (x s - xε) + x' s
  set w' : H := τ' • (x t - xε) + (τ t - δ * Real.sqrt (ε t)) • x' t -
    (gradient f (x t) + ε t • x t)
  set ψ : ℝ → ℝ := fun s ↦
    slope γ t s * E s + γ t * (
      slope (fun u ↦ trigsPhi f ε u (x u)) t s -
      slope (fun u ↦ trigsPhi f ε u (trigsTikhonovPoint f ε u)) t s +
      ⟪v t, slope w t s⟫ +
      τ t / (2 * a) * ‖x' t‖ ^ 2 +
      (τ t) ^ 3 / (2 * (c * lam)) * ‖x t - xε‖ ^ 2 +
      (c * lam + a) * τ t / 2 * (slope ε t s * (‖trigsMinNorm f‖ / ε t)) ^ 2 +
      |τ t - τ s| * ‖v t‖ * (|slope ε t s| * (‖trigsMinNorm f‖ / ε t)) +
      (s - t) * (‖slope w t s‖ ^ 2 +
        (τ s) ^ 2 * (slope ε t s * (‖trigsMinNorm f‖ / ε t)) ^ 2))
  have hIoi_sub : Set.Ioi t ⊆ Set.Ici t₀ := fun _ hs ↦ ht₀.trans hs.le
  have hγ_deriv : HasDerivWithinAt γ (γ t * μ) (Set.Ici t₀) t :=
    hasDerivWithinAt_dampingFactor hε ht₀₁ ht₀
  have hγ_slope : Tendsto (slope γ t) (𝓝[>] t) (𝓝 (γ t * μ)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (fun h : t ∈ Set.Ioi t ↦ lt_irrefl t h)).mp
      (hγ_deriv.mono hIoi_sub)
  have hE_cont : Tendsto E (𝓝[>] t) (𝓝 (E t)) :=
    ((continuousOn_trigs_lyapunovEnergy hf hε lam hsol t ht₀).mono hIoi_sub).tendsto
  have hphi_sol_slope : Tendsto (slope (fun u ↦ trigsPhi f ε u (x u)) t) (𝓝[>] t)
      (𝓝 (⟪gradient f (x t) + ε t • x t, x' t⟫ + ε' / 2 * ‖x t‖ ^ 2)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (fun h : t ∈ Set.Ioi t ↦ lt_irrefl t h)).mp
      ((hasDerivWithinAt_trigsPhi_sol hf hε hsol ht₀).mono hIoi_sub)
  have hphi_tik_slope : Tendsto (slope (fun u ↦ trigsPhi f ε u (trigsTikhonovPoint f ε u)) t)
      (𝓝[>] t) (𝓝 (1 / 2 * ε' * ‖xε‖ ^ 2)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (fun h : t ∈ Set.Ioi t ↦ lt_irrefl t h)).mp
      ((hasDerivWithinAt_trigsPhi_trigsTikhonovPoint hf.convexOn hf.continuous hε ht₀).mono
        hIoi_sub)
  have hw_deriv : HasDerivWithinAt w w' (Set.Ici t₀) t :=
    hasDerivWithinAt_fixedTikhonovVelocity hε hsol ht₀
  have hw_slope : Tendsto (slope w t) (𝓝[>] t) (𝓝 w') :=
    (hasDerivWithinAt_iff_tendsto_slope' (fun h : t ∈ Set.Ioi t ↦ lt_irrefl t h)).mp
      (hw_deriv.mono hIoi_sub)
  have hε_slope : Tendsto (slope ε t) (𝓝[>] t) (𝓝 ε') :=
    (hasDerivWithinAt_iff_tendsto_slope' (fun h : t ∈ Set.Ioi t ↦ lt_irrefl t h)).mp
      ((hε.hasDerivWithinAt ht₀).mono hIoi_sub)
  have hτ_deriv : HasDerivWithinAt τ τ' (Set.Ici t₀) t :=
    ((hε.hasDerivWithinAt ht₀).sqrt hε_pos.ne').const_mul lam
  have hτ_cont : Tendsto τ (𝓝[>] t) (𝓝 (τ t)) :=
    (hτ_deriv.continuousWithinAt.mono hIoi_sub).tendsto
  have hst_zero : Tendsto (fun s : ℝ ↦ s - t) (𝓝[>] t) (𝓝 0) := by
    have hcont : ContinuousWithinAt (fun s : ℝ ↦ s - t) (Set.Ioi t) t := by fun_prop
    simpa only [sub_self] using hcont.tendsto
  set L : ℝ := γ t * μ * E t + γ t * (
    (⟪gradient f (x t) + ε t • x t, x' t⟫ + ε' / 2 * ‖x t‖ ^ 2) -
    1 / 2 * ε' * ‖xε‖ ^ 2 +
    ⟪v t, w'⟫ +
    τ t / (2 * a) * ‖x' t‖ ^ 2 +
    (τ t) ^ 3 / (2 * (c * lam)) * ‖x t - xε‖ ^ 2 +
    (c * lam + a) * τ t / 2 * (ε' * (‖trigsMinNorm f‖ / ε t)) ^ 2 +
    0 + 0)
  have hψ_lim : Tendsto ψ (𝓝[>] t) (𝓝 L) := by
    have h1 : Tendsto (fun s ↦ slope γ t s * E s) (𝓝[>] t) (𝓝 (γ t * μ * E t)) :=
      hγ_slope.mul hE_cont
    have h2 : Tendsto (fun s ↦ slope (fun u ↦ trigsPhi f ε u (x u)) t s -
        slope (fun u ↦ trigsPhi f ε u (trigsTikhonovPoint f ε u)) t s) (𝓝[>] t)
        (𝓝 ((⟪gradient f (x t) + ε t • x t, x' t⟫ + ε' / 2 * ‖x t‖ ^ 2) -
          1 / 2 * ε' * ‖xε‖ ^ 2)) :=
      hphi_sol_slope.sub hphi_tik_slope
    have h3 : Tendsto (fun s ↦ ⟪v t, slope w t s⟫) (𝓝[>] t) (𝓝 ⟪v t, w'⟫) :=
      (tendsto_const_nhds (x := v t)).inner hw_slope
    have h4 : Tendsto (fun s ↦
        (c * lam + a) * τ t / 2 * (slope ε t s * (‖trigsMinNorm f‖ / ε t)) ^ 2)
        (𝓝[>] t)
        (𝓝 ((c * lam + a) * τ t / 2 * (ε' * (‖trigsMinNorm f‖ / ε t)) ^ 2)) :=
      (tendsto_const_nhds (x := (c * lam + a) * τ t / 2)).mul
        ((hε_slope.mul (tendsto_const_nhds (x := ‖trigsMinNorm f‖ / ε t))).pow 2)
    have h5 : Tendsto (fun s ↦ |τ t - τ s| * ‖v t‖ * (|slope ε t s| * (‖trigsMinNorm f‖ / ε t)))
        (𝓝[>] t) (𝓝 0) := by
      have hsub0 : Tendsto (fun s ↦ |τ t - τ s|) (𝓝[>] t) (𝓝 0) := by
        simpa only [sub_self, abs_zero] using ((tendsto_const_nhds (x := τ t)).sub hτ_cont).abs
      simpa only [zero_mul] using
        (hsub0.mul (tendsto_const_nhds (x := ‖v t‖))).mul
          (hε_slope.abs.mul (tendsto_const_nhds (x := ‖trigsMinNorm f‖ / ε t)))
    have h6 : Tendsto (fun s ↦ (s - t) * (‖slope w t s‖ ^ 2 +
        (τ s) ^ 2 * (slope ε t s * (‖trigsMinNorm f‖ / ε t)) ^ 2)) (𝓝[>] t) (𝓝 0) := by
      have hfac := (hw_slope.norm.pow 2).add
        ((hτ_cont.pow 2).mul
          ((hε_slope.mul (tendsto_const_nhds (x := ‖trigsMinNorm f‖ / ε t))).pow 2))
      simpa only [zero_mul] using hst_zero.mul hfac
    have hinner := (((((h2.add h3).add
      (tendsto_const_nhds (x := τ t / (2 * a) * ‖x' t‖ ^ 2))).add
      (tendsto_const_nhds (x := (τ t) ^ 3 / (2 * (c * lam)) * ‖x t - xε‖ ^ 2))).add h4).add
      h5).add h6
    exact h1.add ((tendsto_const_nhds (x := γ t)).mul hinner)
  have hL_le : L ≤ G t := by
    have hcol := lyap_pointwise_collapse hf hH1 (x := x) (x' := x') ht
    have hmul_eq : (ε' * (‖trigsMinNorm f‖ / ε t)) ^ 2 =
        (ε' / ε t * ‖trigsMinNorm f‖) ^ 2 := by
      congr 1; ring
    dsimp only [L, G]
    rw [hmul_eq, add_zero, add_zero]
    have hmul : γ t * (μ * E t +
        (⟪gradient f (x t) + ε t • x t, x' t⟫ + ε' / 2 * ‖x t‖ ^ 2) -
        1 / 2 * ε' * ‖xε‖ ^ 2 + ⟪v t, w'⟫ + τ t / (2 * a) * ‖x' t‖ ^ 2 +
        (τ t) ^ 3 / (2 * (c * lam)) * ‖x t - xε‖ ^ 2 +
        (c * lam + a) * τ t / 2 * (ε' / ε t * ‖trigsMinNorm f‖) ^ 2) ≤
        γ t * (‖trigsMinNorm f‖ ^ 2 / 2 *
          ((lam * c + a) * lam * ε' ^ 2 / (ε t) ^ (3 / 2 : ℝ) - ε')) :=
      mul_le_mul_of_nonneg_left hcol hγ_pos.le
    linarith
  have hev : ∀ᶠ s in 𝓝[>] t, ((slope F t s : ℝ) : EReal) ≤ ((ψ s : ℝ) : EReal) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    rw [EReal.coe_le_coe_iff]
    exact slope_dampingFactor_mul_lyapunovEnergy_le hf hH1 ht hs
  have hlimsup := Filter.limsup_le_limsup hev (by isBoundedDefault) (by isBoundedDefault)
  have hψ_ereal : Tendsto (fun s ↦ (ψ s : EReal)) (𝓝[>] t) (𝓝 (L : EReal)) :=
    EReal.tendsto_coe.mpr hψ_lim
  rw [Real.upperRightDini_def]
  exact hlimsup.trans_eq hψ_ereal.limsup_eq |>.trans (EReal.coe_le_coe_iff.mpr hL_le)

/-- Main Lyapunov energy bound for `(TRIGS)`: under standing assumptions `IsConvexC1Min f`,
strengthened controlled decay `(\mathcal{H}_1)` (`IsControlledDecayH1 δ lam a c ε t₀ t₁`), and a
`(TRIGS)` solution trajectory `IsTrigsSol f ε δ x x' x'' t₀`, for
`\tau(s) = \lambda \sqrt{\varepsilon(s)}` and every `t \ge t₁`, the Lyapunov energy satisfies
`E(t) \le \frac{\|x^*\|^2}{2 \gamma(t)} \int_{t_1}^t \left((\lambda c + a)\lambda`
`\frac{\dot{\varepsilon}(s)^2}{\varepsilon(s)^{3/2}} - \dot{\varepsilon}(s)\right) \gamma(s)\,ds`
`+ \frac{\gamma(t_1) E(t_1)}{\gamma(t)}`
without assuming differentiability of the Tikhonov curve `s \mapsto x_{\varepsilon(s)}`. -/
theorem trigs_lyapunov_bound {f : H → ℝ} (hf : IsConvexC1Min f)
    {δ lam a c : ℝ} {ε : ℝ → ℝ} {t₀ t₁ : ℝ} (hH1 : IsControlledDecayH1 δ lam a c ε t₀ t₁)
    {x x' x'' : ℝ → H} (hsol : IsTrigsSol f ε δ x x' x'' t₀) {t : ℝ} (ht : t₁ ≤ t) :
    lyapunovEnergy f ε (fun s ↦ lam * Real.sqrt (ε s)) x x' t ≤
      lyapEnergyRhs δ lam a c ε t₀ t₁ (‖trigsMinNorm f‖ ^ 2)
        (lyapunovEnergy f ε (fun s ↦ lam * Real.sqrt (ε s)) x x' t₁) t := by
  have hε := hH1.schedule
  have ht₀₁ := hH1.le_start
  let τ : ℝ → ℝ := fun s ↦ lam * Real.sqrt (ε s)
  let γ : ℝ → ℝ := dampingFactor δ lam ε t₀ t₁
  let F : ℝ → ℝ := fun s ↦ γ s * lyapunovEnergy f ε τ x x' s
  let G : ℝ → ℝ := fun s ↦ (‖trigsMinNorm f‖ ^ 2 / 2) *
    ((lam * c + a) * lam * (derivWithin ε (Set.Ici t₀) s) ^ 2 / (ε s) ^ (3 / 2 : ℝ) -
      derivWithin ε (Set.Ici t₀) s) * γ s
  have hsub : Set.Icc t₁ t ⊆ Set.Ici t₀ := fun _ hs ↦ ht₀₁.trans hs.1
  have hγ_cont : ContinuousOn γ (Set.Ici t₀) :=
    fun s hs ↦ (hasDerivWithinAt_dampingFactor hε ht₀₁ hs).continuousWithinAt
  have hF_cont : ContinuousOn F (Set.Icc t₁ t) :=
    (hγ_cont.mul (continuousOn_trigs_lyapunovEnergy hf hε lam hsol)).mono hsub
  have hG_cont : ContinuousOn G (Set.Icc t₁ t) :=
    (continuousOn_lyapRhsIntegrand hε ht₀₁ (‖trigsMinNorm f‖ ^ 2)).mono hsub
  have hint : IntervalIntegrable G MeasureTheory.volume t₁ t :=
    (hG_cont.mono (by rw [Set.uIcc_of_le ht])).intervalIntegrable
  have hdini : ∀ s ∈ Set.Ico t₁ t, Real.upperRightDini F s ≤ (G s : EReal) :=
    fun s hs ↦ upperRightDini_dampingFactor_mul_lyapunovEnergy_le hf hH1 hsol hs.1
  have hms := Real.sub_le_intervalIntegral_of_upperRightDini_le ht hF_cont.lowerSemicontinuousOn
    hG_cont.upperSemicontinuousOn hint hdini
  have hG_eq : ∫ s in t₁..t, G s = (‖trigsMinNorm f‖ ^ 2 / 2) *
      ∫ s in t₁..t,
        ((lam * c + a) * lam * (derivWithin ε (Set.Ici t₀) s) ^ 2 / (ε s) ^ (3 / 2 : ℝ) -
          derivWithin ε (Set.Ici t₀) s) * γ s := by
    have heq : (fun s ↦ G s) = fun s ↦ (‖trigsMinNorm f‖ ^ 2 / 2) *
        (((lam * c + a) * lam * (derivWithin ε (Set.Ici t₀) s) ^ 2 / (ε s) ^ (3 / 2 : ℝ) -
          derivWithin ε (Set.Ici t₀) s) * γ s) := by
      ext s; dsimp only [G]; ring
    rw [heq, intervalIntegral.integral_const_mul]
  have hγt_pos : 0 < γ t := dampingFactor_pos δ lam ε t₀ t₁ t
  have hle : γ t * lyapunovEnergy f ε τ x x' t ≤
      (‖trigsMinNorm f‖ ^ 2 / 2) *
        (∫ s in t₁..t,
          ((lam * c + a) * lam * (derivWithin ε (Set.Ici t₀) s) ^ 2 / (ε s) ^ (3 / 2 : ℝ) -
            derivWithin ε (Set.Ici t₀) s) * γ s) +
        γ t₁ * lyapunovEnergy f ε τ x x' t₁ := by
    dsimp only [F] at hms
    linarith
  have hdiv := div_le_div_of_nonneg_right hle hγt_pos.le
  rw [mul_div_cancel_left₀ _ hγt_pos.ne', add_div] at hdiv
  simpa only [lyapEnergyRhs_def, τ, γ] using hdiv

end LyapunovBound

end Papers.arxiv_2108_00203

end
