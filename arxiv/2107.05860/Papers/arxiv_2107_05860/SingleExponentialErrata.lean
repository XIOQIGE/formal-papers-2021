module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Aceto, Paolo Novati, "Exponentially
   convergent trapezoidal rules to approximate fractional powers of operators", arXiv:2107.05860
   (v1), https://arxiv.org/abs/2107.05860, DOI: https://doi.org/10.1007/s10915-022-01837-4.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_05860.SingleExponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3 Errata Counterexamples at $d = \pi/2$

This module formalizes compiling counterexamples refuting the literal $d = \pi/2$ claims in
Section 3 of Lidia Aceto and Paolo Novati, *"Exponentially convergent trapezoidal rules to
approximate fractional powers of operators"* (`arXiv:2107.05860v1`), under standard Lean axioms.

Because the single-exponential integrand $g_{\lambda,\psi_{\mathrm{SE}}}(z) =
e^{2\alpha z}(1 + e^{2z}\lambda)^{-1}$ has simple poles on the boundary $\mathrm{Im}\,z = \pm\pi/2$
at $x_k = -\frac{1}{2}\log\lambda - i(2k+1)\frac{\pi}{2}$, the paper's literal $d = \pi/2$
estimates fail at five points:

* `not_forall_seDenomBound_L385`: refutes the unguarded denominator bound (L385) at $\lambda = 1$,
  $x = 0$, $\eta = 3\pi/8$.
* `not_forall_seIntegrandBound_st_L394`: refutes `` (L394) at $\lambda = 1$, $x = 0$,
  $\eta = 3\pi/8$ for every $\alpha \in \mathbb{R}$.
* `not_memHardyStrip_seIntegrandComplex_pi_div_two`: proves
  $g_{\lambda,\psi_{\mathrm{SE}}} \notin B(\mathcal{D}_{\pi/2})$ for every $\alpha \in (0, 1)$
  and $\lambda > 0$ (refuting L403–408 and L414).
* `not_forall_seTruncError_trexp_L434`: proves $\mathcal{E}_{1,1,\pi}(g_{1,\psi_{\mathrm{SE}}}) =
  \pi / \cosh\pi > 6 e^{-\pi}$ at $\alpha = 1/2$, $\lambda = 1$, $d = \pi/2$, $h = \pi$,
  $M = N = 1$ (refuting ``, L434).
* `not_forall_seOperatorError_stima_L465`: proves $E_{1,1,\pi}(\mathcal{L}) \ge 2 / \cosh\pi >
  \frac{12}{\pi} e^{-\pi\sqrt{3/2}}$ on both `benchmarkOp` (``) and `unboundedSeqOp`
  at $\alpha = 1/2$, $h = \pi$, $M = N = 1$, $n = 3$ (refuting ``, L465).

## Source correspondence

* `Aceto_Novati_ArXiv2021.tex` L385, L394 (``), L403–414, L434 (``),
  L465 (``).

## Formalization Notes

Every theorem in this module is a formal counterexample to the corresponding compiled $d = \pi/2$
statement in `Aceto_Novati_ArXiv2021.tex`. Repaired valid bounds on every substrip $0 < d < \pi/2$
(and exact literal bounds on $0 < d \le \pi/4$) are proved in
`Papers.arxiv_2107_05860.SingleExponential`.
-/

public section

namespace Papers.arxiv_2107_05860

open Complex Filter MeasureTheory Quadrature Set
open scoped Topology

/-! ### Counterexamples 1 & 2: denominator bound (L385) and integrand bound (``, L394) -/

/-- At $\lambda = 1$, $x = 0$, $\eta = 3\pi/8$, we have $|\eta| < \pi/2$ yet
$\|(1 + e^{2(0 + i\eta)} \cdot 1)^{-1}\| > 1 = e^{-2 \cdot 0}$. -/
theorem seDenomBound_L385_counterexample :
    |3 * Real.pi / 8| < Real.pi / 2 ∧
      Real.exp (-2 * 0) <
        ‖(1 + Complex.exp (2 * ((0 : ℂ) + ((3 * Real.pi / 8 : ℝ) : ℂ) * I)) * (1 : ℂ))⁻¹‖ := by
  refine ⟨?_, ?_⟩
  · rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos]
  · have heq : (1 : ℂ) + Complex.exp (2 * ((0 : ℂ) + ((3 * Real.pi / 8 : ℝ) : ℂ) * I)) *
        (1 : ℂ) = (1 : ℂ) + ((1 : ℝ) : ℂ) * Complex.exp (2 * ((3 * Real.pi / 8 : ℝ) : ℂ) * I) := by
      simp [mul_assoc]
    rw [heq, norm_inv, mul_zero, Real.exp_zero]
    have hsq := norm_one_add_mul_exp_two_mul_I_sq_cos_two 1 (3 * Real.pi / 8)
    have hcos : Real.cos (2 * (3 * Real.pi / 8)) = -(Real.sqrt 2 / 2) := by
      rw [show 2 * (3 * Real.pi / 8) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four]
    rw [hcos] at hsq
    set N := ‖(1 : ℂ) + ((1 : ℝ) : ℂ) * Complex.exp (2 * ((3 * Real.pi / 8 : ℝ) : ℂ) * I)‖
    have hN_sq : N ^ 2 = 2 - Real.sqrt 2 := by linarith
    have hsqrt2_gt : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hN_pos : 0 < N := by
      by_contra hle; push Not at hle
      have hN0 : N = 0 := le_antisymm hle (norm_nonneg _)
      rw [hN0] at hN_sq; norm_num at hN_sq; linarith
    have hN_lt_one : N < 1 := by nlinarith [norm_nonneg N]
    exact one_lt_inv_iff₀.mpr ⟨hN_pos, hN_lt_one⟩

/-- Refutation of the literal denominator bound (L385) on $|\eta| < \pi/2$. -/
theorem not_forall_seDenomBound_L385 :
    ¬ (∀ lam x η : ℝ, 1 ≤ lam → |η| < Real.pi / 2 →
        ‖(1 + Complex.exp (2 * ((x : ℂ) + (η : ℂ) * I)) * (lam : ℂ))⁻¹‖ ≤
          if x < 0 then 1 else Real.exp (-2 * x)) := by
  intro hall
  have h := hall 1 0 (3 * Real.pi / 8) le_rfl seDenomBound_L385_counterexample.1
  rw [ite_eq_right (lt_irrefl (0 : ℝ)), Complex.ofReal_zero, Complex.ofReal_one] at h
  linarith [seDenomBound_L385_counterexample.2]

/-- At $\lambda = 1$, $x = 0$, $\eta = 3\pi/8$, we have
$1 < \|g_{1,\psi_{\mathrm{SE}}}(0 + i \cdot 3\pi/8)\|$ for every $\alpha \in \mathbb{R}$. -/
theorem seIntegrandBound_st_L394_counterexample (α : ℝ) :
    1 < ‖seIntegrandComplex α 1 ((0 : ℂ) + ((3 * Real.pi / 8 : ℝ) : ℂ) * I)‖ := by
  rw [seIntegrandComplex_apply, norm_mul, Complex.norm_exp,
    show (2 * (α : ℂ) * ((0 : ℂ) + ((3 * Real.pi / 8 : ℝ) : ℂ) * I)).re = 0 by simp,
    Real.exp_zero, one_mul, Complex.ofReal_one]
  simpa only [mul_zero, Real.exp_zero] using seDenomBound_L385_counterexample.2

/-- Refutation of the literal integrand bound `` (L394) on $|\eta| < \pi/2$ for every
$\alpha \in \mathbb{R}$. -/
theorem not_forall_seIntegrandBound_st_L394 (α : ℝ) :
    ¬ (∀ lam x η : ℝ, 1 ≤ lam → |η| < Real.pi / 2 →
        ‖seIntegrandComplex α lam ((x : ℂ) + (η : ℂ) * I)‖ ≤
          if x < 0 then Real.exp (2 * α * x) else Real.exp (-2 * (1 - α) * x)) := by
  intro hall
  have h := hall 1 0 (3 * Real.pi / 8) le_rfl seDenomBound_L385_counterexample.1
  rw [ite_eq_right (lt_irrefl (0 : ℝ)), mul_zero, Real.exp_zero, Complex.ofReal_zero] at h
  linarith [seIntegrandBound_st_L394_counterexample α]

/-! ### Counterexample 3: $g_{\lambda,\psi_{\mathrm{SE}}} \notin B(\mathcal{D}_{\pi/2})$ -/

private lemma seDenom_norm_le_near_pole {lam t δ : ℝ} (hlam : 0 < lam)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    let x₀ : ℝ := -(1 / 2) * Real.log lam
    let η : ℝ := Real.pi / 2 - δ
    ‖(1 : ℂ) + Complex.exp (2 * (((x₀ + t : ℝ) : ℂ) + (η : ℂ) * I)) * (lam : ℂ)‖ ≤
      4 * (t + δ) := by
  intro x₀ η
  have hmul : (1 : ℂ) + Complex.exp (2 * (((x₀ + t : ℝ) : ℂ) + (η : ℂ) * I)) * (lam : ℂ) =
      (1 : ℂ) + ((Real.exp (2 * t) : ℝ) : ℂ) * Complex.exp (2 * (η : ℂ) * I) := by
    have hreal : Real.exp (2 * (x₀ + t)) * lam = Real.exp (2 * t) := by
      dsimp [x₀]
      rw [show 2 * (-(1 / 2) * Real.log lam + t) = -Real.log lam + 2 * t by ring, Real.exp_add,
        Real.exp_neg, Real.exp_log hlam, mul_right_comm, inv_mul_cancel₀ hlam.ne', one_mul]
    rw [mul_add, Complex.exp_add,
      show (2 : ℂ) * ((x₀ + t : ℝ) : ℂ) = ((2 * (x₀ + t) : ℝ) : ℂ) by push_cast; ring,
      show (2 : ℂ) * ((η : ℂ) * I) = 2 * (η : ℂ) * I by ring, ← Complex.ofReal_exp,
      mul_right_comm, ← Complex.ofReal_mul, hreal]
  rw [hmul]
  have hcos : Real.cos η = Real.sin δ := Real.cos_pi_div_two_sub δ
  have hsin_nn : 0 ≤ Real.sin δ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hδ0.le (by linarith [Real.pi_gt_three])
  have hsin_le : Real.sin δ ≤ δ := Real.sin_le hδ0.le
  have h1m2t : (1 / 2 : ℝ) ≤ 1 - 2 * t := by linarith
  have hexp_neg : 1 - 2 * t ≤ Real.exp (-(2 * t)) := by linarith [Real.add_one_le_exp (-(2 * t))]
  have hexp_le_inv : Real.exp (2 * t) ≤ (1 - 2 * t)⁻¹ := by
    rw [show Real.exp (2 * t) = (Real.exp (-(2 * t)))⁻¹ by rw [Real.exp_neg, inv_inv]]
    exact inv_anti₀ (by linarith) hexp_neg
  have hexp_le_two : Real.exp (2 * t) ≤ 2 :=
    hexp_le_inv.trans ((inv_anti₀ (by norm_num) h1m2t).trans_eq (by norm_num))
  have hexp_sub_le : Real.exp (2 * t) - 1 ≤ 4 * t := by
    have hdiff : (1 - 2 * t)⁻¹ - 1 = 2 * t / (1 - 2 * t) := by
      have hne : 1 - 2 * t ≠ 0 := by linarith
      field_simp [hne]; ring
    have hdiv : 2 * t / (1 - 2 * t) ≤ 4 * t := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hexp_ge_one : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  have hsq_le : ‖(1 : ℂ) + ((Real.exp (2 * t) : ℝ) : ℂ) * Complex.exp (2 * (η : ℂ) * I)‖ ^ 2 ≤
      (4 * (t + δ)) ^ 2 := by
    rw [norm_one_add_mul_exp_two_mul_I_sq, hcos]
    have h1 : (1 - Real.exp (2 * t)) ^ 2 ≤ (4 * t) ^ 2 := by nlinarith
    have h2 : Real.sin δ ^ 2 ≤ δ ^ 2 := by nlinarith
    have h3 : 4 * Real.exp (2 * t) * Real.sin δ ^ 2 ≤ 8 * δ ^ 2 := by nlinarith [sq_nonneg δ]
    nlinarith
  nlinarith [norm_nonneg ((1 : ℂ) + ((Real.exp (2 * t) : ℝ) : ℂ) *
    Complex.exp (2 * (η : ℂ) * I))]

/-- Refutation of L403–408 and L414: for every $\alpha \in (0, 1)$ and $\lambda > 0$, the SE
integrand does **not** belong to $B(\mathcal{D}_{\pi/2})$ because its horizontal $L^1$ norm
diverges logarithmically as $\eta \to (\pi/2)^-$ due to the simple pole at
$-\frac{1}{2}\log\lambda + i\frac{\pi}{2}$. -/
theorem not_memHardyStrip_seIntegrandComplex_pi_div_two {α lam : ℝ}
    (hα0 : 0 < α) (_hα1 : α < 1) (hlam : 0 < lam) :
    ¬ MemHardyStrip (seIntegrandComplex α lam) (Real.pi / 2) := by
  intro hf
  let B : ℝ := hardyStripNorm (seIntegrandComplex α lam) (Real.pi / 2)
  let x₀ : ℝ := -(1 / 2) * Real.log lam
  let c₀ : ℝ := Real.exp (2 * α * x₀) / 4
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let δ : ℝ := min (1 / 8 : ℝ) ((1 / 4 : ℝ) * Real.exp (-(max B 0 / c₀ + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_eighth : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_le_exp : δ ≤ (1 / 4 : ℝ) * Real.exp (-(max B 0 / c₀ + 1)) := min_le_right _ _
  let η : ℝ := Real.pi / 2 - δ
  have hη_pos : 0 < η := by dsimp [η]; linarith [Real.pi_gt_three]
  have hη_abs : |η| < Real.pi / 2 := by
    rw [abs_of_pos hη_pos]; dsimp [η]; linarith
  have hint_all : Integrable (fun x : ℝ ↦ seIntegrandComplex α lam ((x : ℂ) + (η : ℂ) * I)) :=
    hf.integrable_horiz hη_abs
  have hB : (∫ x : ℝ, ‖seIntegrandComplex α lam ((x : ℂ) + (η : ℂ) * I)‖) ≤ B :=
    hf.integral_norm_horiz_le hη_abs
  have hpt : ∀ t ∈ Icc (0 : ℝ) (1 / 4),
      c₀ * (t + δ)⁻¹ ≤ ‖seIntegrandComplex α lam (((x₀ + t : ℝ) : ℂ) + (η : ℂ) * I)‖ := by
    intro t ht
    rw [seIntegrandComplex_apply, norm_mul, norm_inv, Complex.norm_exp,
      show (2 * (α : ℂ) * (((x₀ + t : ℝ) : ℂ) + (η : ℂ) * I)).re = 2 * α * (x₀ + t) by simp]
    have hnum : Real.exp (2 * α * x₀) ≤ Real.exp (2 * α * (x₀ + t)) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.1])
    have hden_le :
        ‖(1 : ℂ) + Complex.exp (2 * (((x₀ + t : ℝ) : ℂ) + (η : ℂ) * I)) * (lam : ℂ)‖ ≤
          4 * (t + δ) :=
      seDenom_norm_le_near_pole hlam ht.1 ht.2 hδ_pos (by linarith)
    have hden_pos :
        0 < ‖(1 : ℂ) + Complex.exp (2 * (((x₀ + t : ℝ) : ℂ) + (η : ℂ) * I)) * (lam : ℂ)‖ := by
      refine norm_pos_iff.mpr (one_add_exp_mul_ne_zero_of_mem_openStrip hlam ?_)
      rw [mem_openStrip_iff]; simpa using hη_abs
    have hinv_le : (4 * (t + δ))⁻¹ ≤
        ‖(1 : ℂ) + Complex.exp (2 * (((x₀ + t : ℝ) : ℂ) + (η : ℂ) * I)) * (lam : ℂ)‖⁻¹ :=
      inv_anti₀ hden_pos hden_le
    calc c₀ * (t + δ)⁻¹ = Real.exp (2 * α * x₀) * (4 * (t + δ))⁻¹ := by
          dsimp [c₀]; rw [mul_inv]; ring
      _ ≤ Real.exp (2 * α * (x₀ + t)) *
            ‖(1 : ℂ) + Complex.exp (2 * (((x₀ + t : ℝ) : ℂ) + (η : ℂ) * I)) * (lam : ℂ)‖⁻¹ :=
          mul_le_mul hnum hinv_le (inv_nonneg.mpr (by linarith [ht.1])) (Real.exp_pos _).le
  have hlog_int : ∫ t in (0 : ℝ)..(1 / 4), c₀ * (t + δ)⁻¹ =
      c₀ * (Real.log (1 / 4 + δ) - Real.log δ) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) (1 / 4),
        HasDerivAt (fun s : ℝ ↦ Real.log (s + δ)) (t + δ)⁻¹ t := fun t ht ↦ by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at ht
      have hpos : t + δ ≠ 0 := by linarith [ht.1]
      simpa using ((hasDerivAt_id t).add_const δ).log hpos
    have hcont : ContinuousOn (fun t : ℝ ↦ (t + δ)⁻¹) (uIcc (0 : ℝ) (1 / 4)) := by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      exact (continuousOn_id.add continuousOn_const).inv₀ fun t ht ↦ by
        dsimp only [Pi.add_apply, id_eq]; linarith [ht.1]
    simpa [zero_add] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable)
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ c₀ * (t + δ)⁻¹) volume 0 (1 / 4) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact continuousOn_const.mul
      ((continuousOn_id.add continuousOn_const).inv₀ fun t ht ↦ by
        dsimp only [Pi.add_apply, id_eq]; linarith [ht.1])
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ ‖seIntegrandComplex α lam (((x₀ + t : ℝ) : ℂ) + (η : ℂ) * I)‖)
      volume 0 (1 / 4) :=
    (hint_all.norm.comp_add_left x₀).intervalIntegrable
  have hchain : c₀ * (Real.log (1 / 4 + δ) - Real.log δ) ≤ B := by
    calc c₀ * (Real.log (1 / 4 + δ) - Real.log δ)
        = ∫ t in (0 : ℝ)..(1 / 4), c₀ * (t + δ)⁻¹ := hlog_int.symm
      _ ≤ ∫ t in (0 : ℝ)..(1 / 4),
            ‖seIntegrandComplex α lam (((x₀ + t : ℝ) : ℂ) + (η : ℂ) * I)‖ :=
          intervalIntegral.integral_mono_on (by norm_num) hint_lhs hint_rhs hpt
      _ = ∫ x in (x₀ + 0)..(x₀ + 1 / 4),
            ‖seIntegrandComplex α lam ((x : ℂ) + (η : ℂ) * I)‖ :=
          intervalIntegral.integral_comp_add_left
            (fun x : ℝ ↦ ‖seIntegrandComplex α lam ((x : ℂ) + (η : ℂ) * I)‖) x₀
      _ = ∫ x in Ioc x₀ (x₀ + 1 / 4),
            ‖seIntegrandComplex α lam ((x : ℂ) + (η : ℂ) * I)‖ := by
          rw [add_zero, intervalIntegral.integral_of_le (by linarith)]
      _ ≤ ∫ x : ℝ, ‖seIntegrandComplex α lam ((x : ℂ) + (η : ℂ) * I)‖ :=
          MeasureTheory.setIntegral_le_integral hint_all.norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
      _ ≤ B := hB
  have hlog_ge : max B 0 / c₀ + 1 ≤ Real.log (1 / 4 + δ) - Real.log δ := by
    rw [← Real.log_div (by positivity) hδ_pos.ne']
    have hdiv_ge : Real.exp (max B 0 / c₀ + 1) ≤ (1 / 4 + δ) / δ := by
      have h1 : Real.exp (max B 0 / c₀ + 1) * δ ≤ 1 / 4 := by
        have hmul := mul_le_mul_of_nonneg_left hδ_le_exp (Real.exp_pos (max B 0 / c₀ + 1)).le
        have hcan : Real.exp (max B 0 / c₀ + 1) *
            ((1 / 4 : ℝ) * Real.exp (-(max B 0 / c₀ + 1))) = 1 / 4 := by
          rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        linarith
      rw [le_div_iff₀ hδ_pos]; linarith
    calc max B 0 / c₀ + 1 = Real.log (Real.exp (max B 0 / c₀ + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log ((1 / 4 + δ) / δ) := Real.log_le_log (Real.exp_pos _) hdiv_ge
  have hcontrad : max B 0 + c₀ ≤ B := by
    have hmul := mul_le_mul_of_nonneg_left hlog_ge hc₀.le
    have heq : c₀ * (max B 0 / c₀ + 1) = max B 0 + c₀ := by field_simp [hc₀.ne']
    linarith
  linarith [le_max_left B 0]

/-! ### Counterexamples 4 & 5: `` (L434) and `` (L465) at $d = \pi/2$ -/

/-- Exact identity $g_{1,\psi_{\mathrm{SE}}}(x) = (2\cosh x)^{-1}$ at $\alpha = 1/2$,
$\lambda = 1$. -/
theorem seIntegrand_half_one (x : ℝ) :
    seIntegrand (1 / 2) 1 x = (2 * Real.cosh x)⁻¹ := by
  rw [seIntegrand_apply, mul_one, show 2 * (1 / 2 : ℝ) * x = x by ring, Real.cosh_eq]
  have h1 : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have h2 : 1 + Real.exp (2 * x) ≠ 0 := by positivity
  have h3 : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  rw [show 2 * ((Real.exp x + Real.exp (-x)) / 2) = Real.exp x + Real.exp (-x) by ring]
  have hpow : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have hneg : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  rw [hpow, hneg]
  field_simp [h1, h2, h3]
  ring

/-- Exact integral $\int_{\mathbb{R}} g_{1,\psi_{\mathrm{SE}}}(x)\,\mathrm{d}x = \pi/2$ at
$\alpha = 1/2$, $\lambda = 1$. -/
theorem integral_seIntegrand_half_one :
    ∫ x : ℝ, seIntegrand (1 / 2) 1 x = Real.pi / 2 := by
  have hint := integral_seIntegrand (α := 1 / 2) (lam := 1) (by norm_num) (by norm_num) zero_lt_one
  rw [show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one,
    Real.one_rpow] at hint
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi] at hint ⊢; linarith

/-- Exact quadrature error $\mathcal{E}_{1,1,\pi}(g_{1,\psi_{\mathrm{SE}}}) = \pi / \cosh\pi$ at
$\alpha = 1/2$, $\lambda = 1$, $M = N = 1$, $h = \pi$. -/
theorem quadError_seIntegrand_half_one_pi :
    quadError 1 1 Real.pi (seIntegrand (1 / 2) 1) = Real.pi / Real.cosh Real.pi := by
  rw [quadError_def, integral_seIntegrand_half_one, sincQuadTrunc_def]
  have hIcc : Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, neg_mul, one_mul, zero_mul,
    seIntegrand_half_one, Real.cosh_neg, Real.cosh_zero, mul_one]
  have hcosh : 0 < Real.cosh Real.pi := Real.cosh_pos Real.pi
  rw [show Real.pi / 2 - Real.pi * ((2 * Real.cosh Real.pi)⁻¹ + (2⁻¹ +
      (2 * Real.cosh Real.pi)⁻¹)) = -(Real.pi / Real.cosh Real.pi) by
        field_simp [hcosh.ne']; ring,
    abs_neg, abs_of_pos (div_pos Real.pi_pos hcosh)]

private lemma three_mul_one_add_exp_neg_two_pi_lt_pi :
    3 * (1 + Real.exp (-2 * Real.pi)) < Real.pi := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * Real.pi by positivity) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at hsum
  have hexp_ge : (61 : ℝ) ≤ Real.exp (2 * Real.pi) := by
    have h2pi : (6 : ℝ) ≤ 2 * Real.pi := by linarith
    have h2 : (36 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith
    have h3 : (216 : ℝ) ≤ (2 * Real.pi) ^ 3 := by nlinarith
    nlinarith
  have hexp_neg_le : Real.exp (-2 * Real.pi) ≤ 1 / 61 := by
    rw [show -2 * Real.pi = -(2 * Real.pi) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hexp_ge
  linarith

/-- At $\alpha = 1/2$, $\lambda = 1$, $d = \pi/2$, $h = \pi$, $M = N = 1$, we have
$h \le 2\pi d$ yet $\mathcal{E}_{1,1,\pi}(g_{1,\psi_{\mathrm{SE}}}) = \pi/\cosh\pi > 6 e^{-\pi}$,
strictly exceeding the right-hand side of `` (L434). -/
theorem seTruncError_trexp_L434_counterexample :
    Real.pi ≤ 2 * Real.pi * (Real.pi / 2) ∧
      6 * Real.exp (-Real.pi) < quadError 1 1 Real.pi (seIntegrand (1 / 2) 1) := by
  refine ⟨by nlinarith [Real.pi_gt_three], ?_⟩
  rw [quadError_seIntegrand_half_one_pi, lt_div_iff₀ (Real.cosh_pos Real.pi), Real.cosh_eq]
  have hmul : 6 * Real.exp (-Real.pi) * ((Real.exp Real.pi + Real.exp (-Real.pi)) / 2) =
      3 * (1 + Real.exp (-2 * Real.pi)) := by
    have h1 : Real.exp (-Real.pi) * Real.exp Real.pi = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : Real.exp (-Real.pi) * Real.exp (-Real.pi) = Real.exp (-2 * Real.pi) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  rw [hmul]; exact three_mul_one_add_exp_neg_two_pi_lt_pi

/-- Refutation of the literal truncated error inequality `` (L434) at $d = \pi/2$. -/
theorem not_forall_seTruncError_trexp_L434 :
    ¬ (∀ α lam h : ℝ, ∀ M N : ℕ, 0 < α → α < 1 → 1 ≤ lam → 1 ≤ M → 1 ≤ N → 0 < h →
        h ≤ 2 * Real.pi * (Real.pi / 2) →
        quadError M N h (seIntegrand α lam) ≤
          (1 / (α * (1 - α))) * Real.exp (-2 * Real.pi * (Real.pi / 2) / h) +
            (1 / (2 * α)) * Real.exp (-2 * α * M * h) +
            (1 / (2 * (1 - α))) * Real.exp (-2 * (1 - α) * N * h)) := by
  intro hall
  have h := hall (1 / 2) 1 Real.pi 1 1 (by norm_num) (by norm_num) le_rfl le_rfl le_rfl
    Real.pi_pos seTruncError_trexp_L434_counterexample.1
  have hrhs : (1 / ((1 / 2 : ℝ) * (1 - 1 / 2))) *
      Real.exp (-2 * Real.pi * (Real.pi / 2) / Real.pi) +
      (1 / (2 * (1 / 2))) * Real.exp (-2 * (1 / 2) * (1 : ℕ) * Real.pi) +
      (1 / (2 * (1 - 1 / 2))) * Real.exp (-2 * (1 - 1 / 2) * (1 : ℕ) * Real.pi) =
      6 * Real.exp (-Real.pi) := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    rw [show -2 * Real.pi * (Real.pi / 2) / Real.pi = -Real.pi by field_simp [hpi]]
    push_cast; ring_nf
  rw [hrhs] at h; linarith [seTruncError_trexp_L434_counterexample.2]

/-- Exact scalar fractional-power error $E_{1,1,\pi}(1) = 2 / \cosh\pi$ at $\alpha = 1/2$,
$M = N = 1$, $h = \pi$. -/
theorem scalarFracError_seIntegrand_half_one_pi :
    scalarFracError (1 / 2) 1 1 Real.pi (seIntegrand (1 / 2) 1) 1 = 2 / Real.cosh Real.pi := by
  rw [scalarFracError_seIntegrand (by norm_num) (by norm_num) zero_lt_one,
    quadError_seIntegrand_half_one_pi, show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring,
    Real.sin_pi_div_two]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]

/-- Strict violation of the `` (L465) scalar bound at $\alpha = 1/2$, $h = \pi$,
$M = N = 1$ ($n = 3$): $\frac{12}{\pi} e^{-\pi\sqrt{3/2}} < 2 / \cosh\pi = E_{1,1,\pi}(1)$. -/
theorem seOperatorError_stima_L465_scalar_gt :
    (12 / Real.pi) * Real.exp (-Real.pi * Real.sqrt (3 / 2)) <
      scalarFracError (1 / 2) 1 1 Real.pi (seIntegrand (1 / 2) 1) 1 := by
  rw [scalarFracError_seIntegrand_half_one_pi]
  have hsqrt : (1 : ℝ) < Real.sqrt (3 / 2) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hexp_lt : Real.exp (-Real.pi * Real.sqrt (3 / 2)) < Real.exp (-Real.pi) :=
    Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
  have h1 : (12 / Real.pi) * Real.exp (-Real.pi * Real.sqrt (3 / 2)) <
      (12 / Real.pi) * Real.exp (-Real.pi) :=
    mul_lt_mul_of_pos_left hexp_lt (by positivity)
  have h2 : (12 / Real.pi) * Real.exp (-Real.pi) < 2 / Real.cosh Real.pi := by
    have htrexp := seTruncError_trexp_L434_counterexample.2
    rw [quadError_seIntegrand_half_one_pi] at htrexp
    have hmul := mul_lt_mul_of_pos_left htrexp (show 0 < 2 / Real.pi by positivity)
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hL : (2 / Real.pi) * (6 * Real.exp (-Real.pi)) = (12 / Real.pi) * Real.exp (-Real.pi) := by
      ring
    have hR : (2 / Real.pi) * (Real.pi / Real.cosh Real.pi) = 2 / Real.cosh Real.pi := by
      field_simp [hpi]
    linarith
  exact h1.trans h2

/-- Strict violation of `` (L465) on `benchmarkOp` (``, L476) at
$\alpha = 1/2$, $h = \pi$, $M = N = 1$ ($n = 3$). -/
theorem seOperatorError_stima_L465_benchmarkOp_gt :
    (12 / Real.pi) * Real.exp (-Real.pi * Real.sqrt (3 / 2)) <
      opFracError benchmarkOp isSelfAdjoint_benchmarkOp hasLowerBound_benchmarkOp
        (1 / 2) 1 1 Real.pi seTransform := by
  have hv_norm : ‖(⟨EuclideanSpace.single (0 : Fin 100) (1 : ℂ),
      mem_benchmarkOp_domain _⟩ : benchmarkOp.domain).1‖ = 1 := by
    change ‖EuclideanSpace.single (0 : Fin 100) (1 : ℂ)‖ = 1
    rw [EuclideanSpace.single, PiLp.norm_single]; simp
  have hle := scalarFracError_le_opFracError_of_eigenvector isSelfAdjoint_benchmarkOp
    hasLowerBound_benchmarkOp (by norm_num : (0 : ℝ) ≤ 1 / 2) 1 1 Real.pi seTransform
    hv_norm le_rfl benchmarkOp_single_zero
  rw [show transformedIntegrand (scalarResolventIntegrand (1 / 2) 1) seTransform =
      seIntegrand (1 / 2) 1 from funext (transformedIntegrand_seTransform (1 / 2) 1)] at hle
  exact seOperatorError_stima_L465_scalar_gt.trans_le hle

/-- Strict violation of `` (L465) on `unboundedSeqOp` at $\alpha = 1/2$, $h = \pi$,
$M = N = 1$ ($n = 3$). -/
theorem seOperatorError_stima_L465_unboundedSeqOp_gt :
    (12 / Real.pi) * Real.exp (-Real.pi * Real.sqrt (3 / 2)) <
      opFracError unboundedSeqOp isSelfAdjoint_unboundedSeqOp hasLowerBound_unboundedSeqOp
        (1 / 2) 1 1 Real.pi seTransform := by
  obtain ⟨h0_mem, h0_eig⟩ := unboundedSeqOp_eigenbasis 0
  have hv_norm : ‖(⟨lpStdHilbertBasis 0, h0_mem⟩ : unboundedSeqOp.domain).1‖ = 1 := by
    exact lpStdHilbertBasis.orthonormal.norm_eq_one 0
  have h0_eig' : unboundedSeqOp ⟨lpStdHilbertBasis 0, h0_mem⟩ = (1 : ℂ) • lpStdHilbertBasis 0 := by
    simpa using h0_eig
  have hle := scalarFracError_le_opFracError_of_eigenvector isSelfAdjoint_unboundedSeqOp
    hasLowerBound_unboundedSeqOp (by norm_num : (0 : ℝ) ≤ 1 / 2) 1 1 Real.pi seTransform
    hv_norm le_rfl h0_eig'
  rw [show transformedIntegrand (scalarResolventIntegrand (1 / 2) 1) seTransform =
      seIntegrand (1 / 2) 1 from funext (transformedIntegrand_seTransform (1 / 2) 1)] at hle
  exact seOperatorError_stima_L465_scalar_gt.trans_le hle

/-- Refutation of the literal operator error bound `` (L465) with balanced node counts
$M = \lceil \pi(\pi/2)/(\alpha h^2) \rceil$, $N = \lceil \pi(\pi/2)/((1-\alpha) h^2) \rceil$,
$n = M + N + 1$ on the paper's own benchmark operator `benchmarkOp` (``). -/
theorem not_forall_seOperatorError_stima_L465 :
    ¬ (∀ α h : ℝ, 0 < α → α < 1 → 0 < h → h ≤ Real.pi ^ 2 →
        let M := Nat.ceil (Real.pi * (Real.pi / 2) / (α * h ^ 2))
        let N := Nat.ceil (Real.pi * (Real.pi / 2) / ((1 - α) * h ^ 2))
        opFracError benchmarkOp isSelfAdjoint_benchmarkOp hasLowerBound_benchmarkOp α M N h
            seTransform ≤
          (Real.sin (α * Real.pi) / Real.pi) * (3 / (α * (1 - α))) *
            Real.exp (-Real.pi * Real.sqrt (2 * α * (1 - α)) * Real.sqrt (M + N + 1 : ℝ))) := by
  intro hall
  have h := hall (1 / 2) Real.pi (by norm_num) (by norm_num) Real.pi_pos
    (by nlinarith [Real.pi_gt_three])
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hM : Nat.ceil (Real.pi * (Real.pi / 2) / ((1 / 2 : ℝ) * Real.pi ^ 2)) = 1 := by
    rw [show Real.pi * (Real.pi / 2) / ((1 / 2 : ℝ) * Real.pi ^ 2) = 1 by field_simp [hpi]]
    exact Nat.ceil_one
  have hN : Nat.ceil (Real.pi * (Real.pi / 2) / ((1 - 1 / 2 : ℝ) * Real.pi ^ 2)) = 1 := by
    rw [show Real.pi * (Real.pi / 2) / ((1 - 1 / 2 : ℝ) * Real.pi ^ 2) = 1 by
      field_simp [hpi]; ring]
    exact Nat.ceil_one
  dsimp only at h
  rw [hM, hN] at h
  have hrhs : (Real.sin ((1 / 2 : ℝ) * Real.pi) / Real.pi) * (3 / ((1 / 2 : ℝ) * (1 - 1 / 2))) *
      Real.exp (-Real.pi * Real.sqrt (2 * (1 / 2) * (1 - 1 / 2)) *
        Real.sqrt ((1 : ℕ) + (1 : ℕ) + 1 : ℝ)) =
      (12 / Real.pi) * Real.exp (-Real.pi * Real.sqrt (3 / 2)) := by
    rw [show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have harg : Real.sqrt (2 * (1 / 2 : ℝ) * (1 - 1 / 2)) *
        Real.sqrt ((1 : ℕ) + (1 : ℕ) + 1 : ℝ) = Real.sqrt (3 / 2) := by
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; norm_num
    rw [show -Real.pi * Real.sqrt (2 * (1 / 2 : ℝ) * (1 - 1 / 2)) *
        Real.sqrt ((1 : ℕ) + (1 : ℕ) + 1 : ℝ) =
        -Real.pi * (Real.sqrt (2 * (1 / 2 : ℝ) * (1 - 1 / 2)) *
          Real.sqrt ((1 : ℕ) + (1 : ℕ) + 1 : ℝ)) by ring, harg]
    ring
  rw [hrhs] at h; linarith [seOperatorError_stima_L465_benchmarkOp_gt]

end Papers.arxiv_2107_05860
