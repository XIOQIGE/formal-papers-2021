module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Al Amin, Soo Young Shin, "Performance
   Evaluation of Cooperative NOMA-based Improved Hybrid SWIPT Protocol", arXiv:2106.10799 (v1),
   https://arxiv.org/abs/2106.10799. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10799.ErgodicUser1
public import Papers.arxiv_2106_10799.ErgodicUser2
public import Papers.arxiv_2106_10799.EnergyEfficiency

/-!
# Performance Comparison and Asymptotic Analysis for CNOMA-IHS

Formalizes closed-form ergodic sum capacity (ESC), parametric sensitivity laws, high-SNR
multiplexing-gain comparison against 6-slot OMA-IHS and conventional TS-SWIPT, and EE asymptotic
decay theorems for CNOMA-IHS (`arXiv:2106.10799v1`), under standard Lean axioms.

## Main declarations

* `ergodicSumCapPaper`, `ergodicSumCapPaper_pos`, `eiTailDiff`, `eiTailDiff_eq_paperFirstTerm_core`,
  `eiTailDiff_pos`, `eiTailDiff_strictAntiOn`.
* Sensitivity: `ergodicCapUE1Paper_strictMonoOn_snr`, `ergodicCapUE2Paper_strictMonoOn_snr`,
  `ergodicSumCapPaper_strictMonoOn_snr`, `expectedSumCap_strictMonoOn_snr`,
  `ergodicCapUE1Paper_strictAntiOn_dist`, `ergodicCapUE2Paper_strictAntiOn_dist`,
  `ergodicSumCapPaper_strictAntiOn_dist`, `instCapX1_strictMonoOn_tsRatio`,
  `instCapX2_strictAntiOn_tsRatio`, `instCapX4_strictAntiOn_tsRatio`,
  `ergodicSumCapPaper_affine_tsRatio`, `ergodicSumCapPaper_strictMonoOn_tsRatio_iff`,
  `convTsSumCap`, `convTsSumCap_strictAntiOn`, `exists_tsRatio_cnomaIhs_gt_convTs`,
  `ergodicCapUE1Paper_strictAntiOn_psRatio`, `ergodicCapUE2Paper_strictAntiOn_psRatio`,
  `ergodicSumCapPaper_strictAntiOn_psRatio`, `instCapX3_monoOn_ehEff`,
  `expectedSumCap_monoOn_ehEff`.
* Asymptotics & OMA/EE: `tendsto_eiTail_div_log_atTop`, `tendsto_eiTailDiff_nhdsGT_zero`,
  `tendsto_ergodicSumCapPaper_div_logb_atTop`, `expectedCapX1_gt_oma_of_one_sixth_lt`,
  `expectedSumCapOmaPhys_le_upperBound`, `tendsto_omaUpperBound_div_logb_atTop`,
  `eventually_cnoma_gt_omaUpperBound_atTop`, `tendsto_energyEfficiency_atTop_snr`,
  `tendsto_energyEfficiency_nhdsLT_one`.

## Source correspondence & formalization notes

* Sec. 2.3, Eq. (35) & Secs. 3.1–3.2 (Figs. 3–9): closed-form ESC, parametric sweeps, multiplexing
  gains $(2 + \theta) / 3$ vs. $2 / 3$, OMA-IHS / TS-SWIPT comparisons, and EE asymptotics.
* Notes: `ergodicSumCapPaper` omits $\eta$ and sets $\beta = 0$ in $x_2$; physical ESC increases
  with $\eta > 0$ (`expectedSumCap_monoOn_ehEff`), and `sinrX2Phase1Phys` ≤ $p_N / (\beta^2 p_F)$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2106_10799

/-! ### Section 1: Closed-Form Ergodic Sum Capacity and Tail-Difference Monotonicity -/

/-- Closed-form CNOMA-IHS ergodic sum capacity $C_1^{\mathrm{erg}} + C_2^{\mathrm{erg}}$. -/
noncomputable def ergodicSumCapPaper (θ δ «λS1» «λS2» «λ12» ρ pN : ℝ) : ℝ :=
  ergodicCapUE1Paper θ δ «λS1» ρ pN + ergodicCapUE2Paper θ δ «λS1» «λS2» «λ12» ρ pN

/-- Definitional equation for `ergodicSumCapPaper`. -/
theorem ergodicSumCapPaper_def (θ δ «λS1» «λS2» «λ12» ρ pN : ℝ) :
    ergodicSumCapPaper θ δ «λS1» «λS2» «λ12» ρ pN =
      ergodicCapUE1Paper θ δ «λS1» ρ pN + ergodicCapUE2Paper θ δ «λS1» «λS2» «λ12» ρ pN := rfl

/-- Simplification rule for `ergodicSumCapPaper`. -/
@[simp, grind =] theorem ergodicSumCapPaper_apply (θ δ «λS1» «λS2» «λ12» ρ pN : ℝ) :
    ergodicSumCapPaper θ δ «λS1» «λS2» «λ12» ρ pN =
      ergodicCapUE1Paper θ δ «λS1» ρ pN + ergodicCapUE2Paper θ δ «λS1» «λS2» «λ12» ρ pN := rfl

private lemma ergodicCapUE1Paper_pos {θ δ «λS1» ρ pN : ℝ} (hθ : θ < 1) (hδ : δ < 1)
    (hS1 : 0 < «λS1») (hρ : 0 < ρ) (hpN : 0 < pN) :
    0 < ergodicCapUE1Paper θ δ «λS1» ρ pN := by
  rw [ergodicCapUE1Paper_apply]
  have hpref : 0 < (1 - θ) / (3 * Real.log 2) :=
    div_pos (sub_pos.mpr hθ) (mul_pos (by norm_num) (Real.log_pos one_lt_two))
  exact add_pos (mul_pos hpref (eiTail_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr hδ)
    hS1) hρ) hpN))) (mul_pos hpref (eiTail_pos (mul_pos (mul_pos hS1 hρ) hpN)))

/-- Strict positivity of `ergodicSumCapPaper` in the standard parameter regime. -/
theorem ergodicSumCapPaper_pos {θ δ «λS1» «λS2» «λ12» ρ pN : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hδ : δ < 1) (hS1 : 0 < «λS1») (hS2 : 0 < «λS2») (h12 : 0 < «λ12») (hρ : 0 < ρ)
    (hpN0 : 0 < pN) (hpN1 : pN < 1) : 0 < ergodicSumCapPaper θ δ «λS1» «λS2» «λ12» ρ pN := by
  rw [ergodicSumCapPaper_apply, ergodicCapUE2Paper_apply, paperSecondTermUE2_apply, ← eiTail_apply]
  linarith [ergodicCapUE1Paper_pos hθ1 hδ hS1 hρ hpN0,
    paperFirstTermUE2_pos hθ1 hδ hS1 h12 hρ hpN0 hpN1,
    mul_nonneg (div_nonneg hθ0 (Real.log_pos one_lt_two).le) (eiTail_pos (mul_pos hS2 hρ)).le]

/-- Exponential-integral tail difference $\mathrm{eiTail}(1 / x) - \mathrm{eiTail}(p_N / x)$. -/
noncomputable def eiTailDiff (x pN : ℝ) : ℝ := eiTail (1 / x) - eiTail (pN / x)

/-- Definitional equation for `eiTailDiff`. -/
theorem eiTailDiff_def (x pN : ℝ) : eiTailDiff x pN = eiTail (1 / x) - eiTail (pN / x) := rfl

/-- Simplification rule for `eiTailDiff`. -/
@[simp, grind =]
theorem eiTailDiff_apply (x pN : ℝ) : eiTailDiff x pN = eiTail (1 / x) - eiTail (pN / x) := rfl

/-- Explicit exponential-integral representation of `eiTailDiff x pN` for $x, p_N > 0$. -/
theorem eiTailDiff_eq_paperFirstTerm_core {x pN : ℝ} (hx : 0 < x) (hpN : 0 < pN) :
    eiTailDiff x pN = -Real.cauchyExpIntegral (-x) * Real.exp x +
      Real.cauchyExpIntegral (-(x / pN)) * Real.exp (x / pN) := by
  rw [eiTailDiff_apply, eiTail_apply, eiTail_apply, show -1 / (1 / x) = -x by field_simp [hx.ne'],
    one_div_one_div x, show -1 / (pN / x) = -(x / pN) by field_simp [hx.ne', hpN.ne'],
    one_div_div pN x]; ring

private lemma paperFirstTermUE2_eq_eiTailDiff {θ δ «λS1» «λ12» ρ pN : ℝ} (hδ : δ < 1)
    (hS1 : 0 < «λS1») (h12 : 0 < «λ12») (hρ : 0 < ρ) (hpN : 0 < pN) :
    paperFirstTermUE2 θ δ «λS1» «λ12» ρ pN = ((1 - θ) / (3 * Real.log 2)) *
      eiTailDiff (1 / («λS1» * ρ * (1 - δ)) + 1 / («λ12» * ρ)) pN := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ; set x := 1 / («λS1» * ρ * (1 - δ)) + 1 / («λ12» * ρ)
  have hx : 0 < x := add_pos (div_pos one_pos (mul_pos (mul_pos hS1 hρ) h1δ))
    (div_pos one_pos (mul_pos h12 hρ))
  rw [eiTailDiff_eq_paperFirstTerm_core hx hpN, paperFirstTermUE2_apply,
    show x / pN = 1 / («λS1» * ρ * pN * (1 - δ)) + 1 / («λ12» * ρ * pN) by
      dsimp only [x]; field_simp [hS1.ne', h12.ne', hρ.ne', h1δ.ne', hpN.ne']]

/-- Strict positivity of `eiTailDiff x pN` for $x > 0$ and $0 < p_N < 1$. -/
theorem eiTailDiff_pos {x pN : ℝ} (hx : 0 < x) (hpN0 : 0 < pN) (hpN1 : pN < 1) :
    0 < eiTailDiff x pN := by
  rw [eiTailDiff_apply, sub_pos]
  exact eiTail_strictMonoOn (div_pos hpN0 hx) (one_div_pos.mpr hx) (div_lt_div_of_pos_right hpN1 hx)

private lemma cauchyExpIntegral_neg_mul_exp_eq_integral {y : ℝ} (hy : 0 < y) :
    -Real.cauchyExpIntegral (-y) * Real.exp y =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) / (u + y) := by
  rw [Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 hy, neg_neg, Real.expIntegralE1_apply]
  have hshift : ∫ s in Set.Ioi y, Real.exp (-s) / s =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u + y)) / (u + y) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self
        (fun u ↦ (Set.Ioi y).indicator (fun s : ℝ ↦ Real.exp (-s) / s) u) y]
    refine integral_congr_ae (ae_of_all volume fun u ↦ ?_)
    by_cases hu : 0 < u <;> simp [hu, (by constructor <;> intro h <;> linarith : y < u + y ↔ 0 < u)]
  rw [hshift, ← integral_mul_const]; refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [div_mul_eq_mul_div, ← Real.exp_add, show -(u + y) + y = -u by ring]

private lemma integrableOn_exp_neg_div_linear {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) / (a * u + b)) (Set.Ioi 0) := by
  have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi 0) := by
    simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  refine (hexp.div_const b).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hden : b ≤ a * u + b := by nlinarith
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (hb.trans_le hden).le)]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hb hden

private lemma hasDerivAt_cauchyExpIntegral_neg_mul_exp {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ -Real.cauchyExpIntegral (-t) * Real.exp t)
      (-1 / y + (-Real.cauchyExpIntegral (-y) * Real.exp y)) y := by
  have hd_ei := ((Real.hasDerivAt_cauchyExpIntegral (neg_ne_zero.mpr hy.ne')).comp y
    (hasDerivAt_neg y)).neg
  refine (hd_ei.mul (Real.hasDerivAt_exp y)).congr_deriv ?_
  calc -((Real.exp (-y) / (-y)) * (-1)) * Real.exp y + (-Real.cauchyExpIntegral (-y)) * Real.exp y
    _ = -(Real.exp (-y) * Real.exp y) / y + (-Real.cauchyExpIntegral (-y) * Real.exp y) := by
        field_simp [hy.ne']
    _ = -1 / y + (-Real.cauchyExpIntegral (-y) * Real.exp y) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Strict antitonicity of $x \mapsto \mathrm{eiTailDiff}(x, p_N)$ on $(0, \infty)$. -/
theorem eiTailDiff_strictAntiOn {pN : ℝ} (hpN0 : 0 < pN) (hpN1 : pN < 1) :
    StrictAntiOn (fun x ↦ eiTailDiff x pN) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun y ↦ -Real.cauchyExpIntegral (-y) * Real.exp y
  let f : ℝ → ℝ := fun x ↦ g x - g (x / pN)
  have hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (g x - (1 / pN) * g (x / pN)) x := by
    intro x (hx : 0 < x)
    refine ((hasDerivAt_cauchyExpIntegral_neg_mul_exp hx).sub
      ((hasDerivAt_cauchyExpIntegral_neg_mul_exp (div_pos hx hpN0)).comp x
        ((hasDerivAt_id x).div_const pN))).congr_deriv ?_
    dsimp only [g]; field_simp [hx.ne', hpN0.ne']; ring
  have hf_anti : StrictAntiOn f (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ioi] at hx; have hx0 : 0 < x := hx; rw [(hf_deriv x hx0).deriv, sub_neg]
    have hg1 : g x = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) / (1 * u + x) := by
      simp only [one_mul]; exact cauchyExpIntegral_neg_mul_exp_eq_integral hx0
    have hg2 : (1 / pN) * g (x / pN) = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) / (pN * u + x) := by
      dsimp only [g]
      rw [cauchyExpIntegral_neg_mul_exp_eq_integral (div_pos hx0 hpN0), ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_; field_simp [hpN0.ne']
    rw [hg1, hg2, ← sub_pos, ← integral_sub (integrableOn_exp_neg_div_linear hpN0.le hx0)
      (integrableOn_exp_neg_div_linear zero_le_one hx0), integral_pos_iff_support_of_nonneg_ae]
    · have hsup : Set.Ioi (0 : ℝ) ⊆ Function.support
          (fun u ↦ Real.exp (-u) / (pN * u + x) - Real.exp (-u) / (1 * u + x)) := by
        intro u (hu : 0 < u); simp only [Function.mem_support, ne_eq, sub_eq_zero]
        exact (div_lt_div_of_pos_left (Real.exp_pos _) (by positivity) (by nlinarith)).ne'
      have hnull : NullMeasurableSet (Function.support fun u : ℝ ↦
          Real.exp (-u) / (pN * u + x) - Real.exp (-u) / (1 * u + x))
          (volume.restrict (Set.Ioi (0 : ℝ))) :=
        ((measurableSet_singleton 0).compl.preimage (by fun_prop)).nullMeasurableSet
      rw [Measure.restrict_apply₀ hnull, Set.inter_eq_right.mpr hsup, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      exact sub_nonneg.mpr
        (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by nlinarith))
    · exact (integrableOn_exp_neg_div_linear hpN0.le hx0).sub
        (integrableOn_exp_neg_div_linear zero_le_one hx0)
  intro x₁ hx₁ x₂ hx₂ hlt; dsimp only
  rw [eiTailDiff_eq_paperFirstTerm_core hx₁ hpN0, eiTailDiff_eq_paperFirstTerm_core hx₂ hpN0]
  convert hf_anti hx₁ hx₂ hlt using 1 <;> ring

/-! ### Section 2: Parametric Sensitivity Analysis -/

private lemma ergodicCapUE1Paper_lt_of_arg_lt {θ δ₁ δ₂ «λS1₁» «λS1₂» ρ pN : ℝ} (hθ : θ < 1)
    (h1δ₁ : 0 < 1 - δ₁) (h1δ₂ : 0 < 1 - δ₂) (hS1₁ : 0 < «λS1₁») (hS1₂ : 0 < «λS1₂») (hρ : 0 < ρ)
    (hpN : 0 < pN) (hlt1 : (1 - δ₁) * «λS1₁» * ρ * pN < (1 - δ₂) * «λS1₂» * ρ * pN)
    (hle2 : «λS1₁» * ρ * pN ≤ «λS1₂» * ρ * pN) :
    ergodicCapUE1Paper θ δ₁ «λS1₁» ρ pN < ergodicCapUE1Paper θ δ₂ «λS1₂» ρ pN := by
  simp only [ergodicCapUE1Paper_apply]
  have hpref : 0 < (1 - θ) / (3 * Real.log 2) :=
    div_pos (sub_pos.mpr hθ) (mul_pos (by norm_num) (Real.log_pos one_lt_two))
  linarith [mul_lt_mul_of_pos_left (eiTail_strictMonoOn
      (mul_pos (mul_pos (mul_pos h1δ₁ hS1₁) hρ) hpN)
      (mul_pos (mul_pos (mul_pos h1δ₂ hS1₂) hρ) hpN) hlt1) hpref,
    mul_le_mul_of_nonneg_left (eiTail_strictMonoOn.monotoneOn
      (mul_pos (mul_pos hS1₁ hρ) hpN) (mul_pos (mul_pos hS1₂ hρ) hpN) hle2) hpref.le]

private lemma paperFirstTermUE2_lt_of_inv_lt {θ δ₁ δ₂ «λS1₁» «λS1₂» «λ12» ρ₁ ρ₂ pN : ℝ}
    (hθ : θ < 1) (hδ₁ : δ₁ < 1) (hδ₂ : δ₂ < 1) (hS1₁ : 0 < «λS1₁») (hS1₂ : 0 < «λS1₂»)
    (h12 : 0 < «λ12») (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hpN0 : 0 < pN) (hpN1 : pN < 1)
    (hlt : 1 / («λS1₂» * ρ₂ * (1 - δ₂)) + 1 / («λ12» * ρ₂) <
      1 / («λS1₁» * ρ₁ * (1 - δ₁)) + 1 / («λ12» * ρ₁)) :
    paperFirstTermUE2 θ δ₁ «λS1₁» «λ12» ρ₁ pN < paperFirstTermUE2 θ δ₂ «λS1₂» «λ12» ρ₂ pN := by
  rw [paperFirstTermUE2_eq_eiTailDiff hδ₁ hS1₁ h12 hρ₁ hpN0,
    paperFirstTermUE2_eq_eiTailDiff hδ₂ hS1₂ h12 hρ₂ hpN0]
  have h1δ₂ : 0 < 1 - δ₂ := sub_pos.mpr hδ₂
  have hx₂ : 0 < 1 / («λS1₂» * ρ₂ * (1 - δ₂)) + 1 / («λ12» * ρ₂) := by positivity
  exact mul_lt_mul_of_pos_left (eiTailDiff_strictAntiOn hpN0 hpN1 hx₂ (hx₂.trans hlt) hlt)
    (div_pos (sub_pos.mpr hθ) (mul_pos (by norm_num) (Real.log_pos one_lt_two)))

/-- Strict monotonicity of `ergodicCapUE1Paper` with respect to SNR $\rho > 0$. -/
theorem ergodicCapUE1Paper_strictMonoOn_snr {θ δ «λS1» pN : ℝ} (hθ : θ < 1) (hδ : δ < 1)
    (hS1 : 0 < «λS1») (hpN : 0 < pN) :
    StrictMonoOn (fun ρ ↦ ergodicCapUE1Paper θ δ «λS1» ρ pN) (Set.Ioi 0) := by
  intro ρ₁ (hρ₁ : 0 < ρ₁) ρ₂ (hρ₂ : 0 < ρ₂) hlt; have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  simpa [mul_assoc, mul_left_comm, mul_comm] using ergodicCapUE1Paper_lt_of_arg_lt hθ h1δ h1δ
    (mul_pos hS1 hρ₁) (mul_pos hS1 hρ₂) one_pos hpN
    (by nlinarith [mul_pos (mul_pos h1δ hS1) hpN]) (by nlinarith [mul_pos hS1 hpN])

/-- Strict monotonicity of `ergodicCapUE2Paper` with respect to SNR $\rho > 0$. -/
theorem ergodicCapUE2Paper_strictMonoOn_snr {θ δ «λS1» «λS2» «λ12» pN : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hδ : δ < 1) (hS1 : 0 < «λS1») (hS2 : 0 < «λS2») (h12 : 0 < «λ12»)
    (hpN0 : 0 < pN) (hpN1 : pN < 1) :
    StrictMonoOn (fun ρ ↦ ergodicCapUE2Paper θ δ «λS1» «λS2» «λ12» ρ pN) (Set.Ioi 0) := by
  intro ρ₁ (hρ₁ : 0 < ρ₁) ρ₂ (hρ₂ : 0 < ρ₂) hlt; have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have hinv_lt : 1 / («λS1» * ρ₂ * (1 - δ)) + 1 / («λ12» * ρ₂) <
      1 / («λS1» * ρ₁ * (1 - δ)) + 1 / («λ12» * ρ₁) := add_lt_add
    (div_lt_div_of_pos_left one_pos (mul_pos (mul_pos hS1 hρ₁) h1δ)
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hS1) h1δ))
    (div_lt_div_of_pos_left one_pos (mul_pos h12 hρ₁) (mul_lt_mul_of_pos_left hlt h12))
  simp only [ergodicCapUE2Paper_apply, paperSecondTermUE2_apply, ← eiTail_apply]
  exact add_lt_add_of_lt_of_le
    (paperFirstTermUE2_lt_of_inv_lt hθ1 hδ hδ hS1 hS1 h12 hρ₁ hρ₂ hpN0 hpN1 hinv_lt)
    (mul_le_mul_of_nonneg_left ((eiTail_strictMonoOn (mul_pos hS2 hρ₁) (mul_pos hS2 hρ₂)
      (mul_lt_mul_of_pos_left hlt hS2)).le) (div_nonneg hθ0 (Real.log_pos one_lt_two).le))

/-- Strict monotonicity of `ergodicSumCapPaper` with respect to SNR $\rho > 0$. -/
theorem ergodicSumCapPaper_strictMonoOn_snr {θ δ «λS1» «λS2» «λ12» pN : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hδ : δ < 1) (hS1 : 0 < «λS1») (hS2 : 0 < «λS2») (h12 : 0 < «λ12»)
    (hpN0 : 0 < pN) (hpN1 : pN < 1) :
    StrictMonoOn (fun ρ ↦ ergodicSumCapPaper θ δ «λS1» «λS2» «λ12» ρ pN) (Set.Ioi 0) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt; simp only [ergodicSumCapPaper_apply]
  exact add_lt_add (ergodicCapUE1Paper_strictMonoOn_snr hθ1 hδ hS1 hpN0 hρ₁ hρ₂ hlt)
    (ergodicCapUE2Paper_strictMonoOn_snr hθ0 hθ1 hδ hS1 hS2 h12 hpN0 hpN1 hρ₁ hρ₂ hlt)

private lemma aestronglyMeasurable_of_triple_normSq {Ω : Type*} [MeasurableSpace Ω]
    (ch : RayleighRelayChannel Ω) {P : Measure Ω} [hch : IsRayleighRelayChannel ch P]
    {f : Ω → ℝ} {g : ℝ × ℝ × ℝ → ℝ} (hg : Measurable g)
    (hfg : ∀ ω, f ω = g (‖ch.hS1 ω‖ ^ 2, ‖ch.hS2 ω‖ ^ 2, ‖ch.h12 ω‖ ^ 2)) :
    AEStronglyMeasurable f P :=
  (hg.comp_aemeasurable (hch.hS1_law.aemeasurable.prodMk
    (hch.hS2_law.aemeasurable.prodMk hch.h12_law.aemeasurable))).aestronglyMeasurable.congr
    (ae_of_all P fun ω ↦ (hfg ω).symm)

private lemma integrable_physicalSumCap {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P]
    {θ δ η β ρ pN pF : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hpN : 0 < pN) (hpF : 0 < pF) :
    Integrable (fun ω ↦ instCapX1 θ ρ (ch.hS2 ω) +
      instCapX2 θ (sinrX2Phase1Phys δ β ρ pN pF (ch.hS1 ω)) +
      instCapX3 θ (sinrX3ToX2Paper δ β ρ pN pF (ch.hS1 ω)) (sinrX3Phase1 ρ pN pF (ch.hS2 ω))
        (sinrX3Phase2 η ρ θ δ (ch.hS1 ω) (ch.h12 ω)) + instCapX4 θ pN ρ (ch.hS1 ω)) P := by
  have hprob := hch.indep.iIndep.isProbabilityMeasure
  have hx1 : Integrable (fun ω ↦ instCapX1 θ ρ (ch.hS2 ω)) P :=
    (integrable_logb_two_one_add_mul_of_hasLaw_exp
      (inv_pos.mpr hch.«λS2_pos») hρ hch.hS2_law).const_mul θ
  have hx2 := integrable_instCapX2_phys (P := P) (β := β) ch θ hδ1 hρ hpN.le hpF.le
  have hx3 : Integrable (fun ω ↦ instCapX3 θ (sinrX3ToX2Paper δ β ρ pN pF (ch.hS1 ω))
      (sinrX3Phase1 ρ pN pF (ch.hS2 ω)) (sinrX3Phase2 η ρ θ δ (ch.hS1 ω) (ch.h12 ω))) P := by
    refine Integrable.of_bound (aestronglyMeasurable_of_triple_normSq ch
      (g := fun z : ℝ × ℝ × ℝ ↦ ((1 - θ) / 3) * Real.logb 2 (1 + min
        (((1 - δ) * ρ * z.1 * pF) / (β ^ 2 * (1 - δ) * ρ * z.1 * pN + 1))
        (min ((ρ * z.2.1 * pF) / (ρ * z.2.1 * pN + 1))
          (z.2.2 * (η * ρ * z.1 * (3 * θ / (1 - θ) + δ))))))
      (((Real.measurable_log.comp (by fun_prop)).div_const (Real.log 2)).const_mul _)
      fun ω ↦ by simp only [instCapX3_apply, sinrX3ToX2Paper_apply, sinrX3Phase1_apply,
        sinrX3Phase2_apply, relayPower_apply])
      (((1 - θ) / 3) * Real.logb 2 (1 + pF / pN)) (ae_of_all P fun ω ↦ ?_)
    have h1 := sinrX3ToX2Paper_nonneg hδ1 hρ hpN.le hpF.le β (ch.hS1 ω)
    have h2 := sinrX3Phase1_nonneg hρ hpN.le hpF.le (ch.hS2 ω)
    have h3 := sinrX3Phase2_nonneg hη hρ hθ0 hθ1.le hδ0 (ch.hS1 ω) (ch.h12 ω)
    rw [Real.norm_of_nonneg (instCapX3_nonneg hθ1.le h1 h2 h3), instCapX3_apply]
    refine mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num)
      (by linarith [le_min h1 (le_min h2 h3)]) ?_) (by linarith)
    exact add_le_add_right (((min_le_right (sinrX3ToX2Paper δ β ρ pN pF (ch.hS1 ω)) _).trans
      (min_le_left _ _)).trans (sinrX3Phase1_lt_ratio hρ hpN hpF (ch.hS2 ω)).le) 1
  exact ((hx1.add hx2).add hx3).add (integrable_instCapX4 ch θ hpN.le hρ)

private lemma rational_sinr_monoOn {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    MonotoneOn (fun ρ : ℝ ↦ (a * ρ * b * c) / (d * a * ρ * b * e + 1)) (Set.Ioi 0) := by
  intro ρ₁ (hρ₁ : 0 < ρ₁) ρ₂ (hρ₂ : 0 < ρ₂) hle
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle ha) hb) hc
  linarith [show (a * ρ₁ * b * c) * (d * a * ρ₂ * b * e) =
    (a * ρ₂ * b * c) * (d * a * ρ₁ * b * e) by ring]

private lemma rational_sinr_strictMonoOn {a b c d e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    StrictMonoOn (fun ρ : ℝ ↦ (a * ρ * b * c) / (d * a * ρ * b * e + 1)) (Set.Ioi 0) := by
  intro ρ₁ (hρ₁ : 0 < ρ₁) ρ₂ (hρ₂ : 0 < ρ₂) hlt
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt ha) hb) hc
  linarith [show (a * ρ₁ * b * c) * (d * a * ρ₂ * b * e) =
    (a * ρ₂ * b * c) * (d * a * ρ₁ * b * e) by ring]

private lemma instCapX3_le_of_le {θ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} (hθ : θ ≤ 1) (ha0 : 0 ≤ a₁)
    (hb0 : 0 ≤ b₁) (hc0 : 0 ≤ c₁) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    instCapX3 θ a₁ b₁ c₁ ≤ instCapX3 θ a₂ b₂ c₂ := by
  have hmin_nn : 0 ≤ min a₁ (min b₁ c₁) := le_min ha0 (le_min hb0 hc0)
  simp only [instCapX3_apply]
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) (by linarith)
    (add_le_add le_rfl (min_le_min ha (min_le_min hb hc)))) (by linarith)

/-- Strict monotonicity of the true physical ergodic sum capacity $\mathbb{E}[C_{x_1} + C_{x_2} +
C_{x_3} + C_{x_4}]$ with respect to transmit SNR $\rho > 0$ over any Rayleigh relay channel. -/
theorem expectedSumCap_strictMonoOn_snr {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P]
    {θ δ η β pN pF : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hη : 0 ≤ η) (hpN : 0 < pN) (hpF : 0 < pF) : StrictMonoOn (fun ρ ↦ ∫ ω,
      (instCapX1 θ ρ (ch.hS2 ω) + instCapX2 θ (sinrX2Phase1Phys δ β ρ pN pF (ch.hS1 ω)) +
      instCapX3 θ (sinrX3ToX2Paper δ β ρ pN pF (ch.hS1 ω)) (sinrX3Phase1 ρ pN pF (ch.hS2 ω))
      (sinrX3Phase2 η ρ θ δ (ch.hS1 ω) (ch.h12 ω)) + instCapX4 θ pN ρ (ch.hS1 ω)) ∂P)
      (Set.Ioi 0) := by
  intro ρ₁ (hρ₁ : 0 < ρ₁) ρ₂ (hρ₂ : 0 < ρ₂) hlt
  have hprob := hch.indep.iIndep.isProbabilityMeasure
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1; have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hf1 := integrable_physicalSumCap (ch := ch) (P := P) (β := β) hθ0 hθ1 hδ0 hδ1.le hη
    hρ₁.le hpN hpF
  have hf2 := integrable_physicalSumCap (ch := ch) (P := P) (β := β) hθ0 hθ1 hδ0 hδ1.le hη
    hρ₂.le hpN hpF
  have hae_lt : ∀ᵐ ω ∂P, instCapX1 θ ρ₁ (ch.hS2 ω) +
      instCapX2 θ (sinrX2Phase1Phys δ β ρ₁ pN pF (ch.hS1 ω)) +
      instCapX3 θ (sinrX3ToX2Paper δ β ρ₁ pN pF (ch.hS1 ω)) (sinrX3Phase1 ρ₁ pN pF (ch.hS2 ω))
        (sinrX3Phase2 η ρ₁ θ δ (ch.hS1 ω) (ch.h12 ω)) + instCapX4 θ pN ρ₁ (ch.hS1 ω) <
      instCapX1 θ ρ₂ (ch.hS2 ω) + instCapX2 θ (sinrX2Phase1Phys δ β ρ₂ pN pF (ch.hS1 ω)) +
      instCapX3 θ (sinrX3ToX2Paper δ β ρ₂ pN pF (ch.hS1 ω)) (sinrX3Phase1 ρ₂ pN pF (ch.hS2 ω))
        (sinrX3Phase2 η ρ₂ θ δ (ch.hS1 ω) (ch.h12 ω)) + instCapX4 θ pN ρ₂ (ch.hS1 ω) := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hch.hS1_law] with ω hω
    have h1 : instCapX1 θ ρ₁ (ch.hS2 ω) ≤ instCapX1 θ ρ₂ (ch.hS2 ω) := by
      simp only [instCapX1_apply, sinrX1Phase1_apply]
      exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) (by positivity)
        (by nlinarith [sq_nonneg ‖ch.hS2 ω‖])) hθ0
    have h2 : instCapX2 θ (sinrX2Phase1Phys δ β ρ₁ pN pF (ch.hS1 ω)) <
        instCapX2 θ (sinrX2Phase1Phys δ β ρ₂ pN pF (ch.hS1 ω)) := by
      have hx2_nn := sinrX2Phase1Phys_nonneg hδ1.le hρ₁.le hpN.le hpF.le β (ch.hS1 ω)
      simp only [instCapX2_apply, Real.logb]
      refine mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (Real.log_lt_log (by linarith)
        (add_lt_add_of_le_of_lt le_rfl ?_)) (Real.log_pos one_lt_two)) (by linarith)
      exact rational_sinr_strictMonoOn h1δ hω hpN (sq_nonneg β) hpF.le hρ₁ hρ₂ hlt
    have h3 : instCapX3 θ (sinrX3ToX2Paper δ β ρ₁ pN pF (ch.hS1 ω))
          (sinrX3Phase1 ρ₁ pN pF (ch.hS2 ω)) (sinrX3Phase2 η ρ₁ θ δ (ch.hS1 ω) (ch.h12 ω)) ≤
        instCapX3 θ (sinrX3ToX2Paper δ β ρ₂ pN pF (ch.hS1 ω))
          (sinrX3Phase1 ρ₂ pN pF (ch.hS2 ω)) (sinrX3Phase2 η ρ₂ θ δ (ch.hS1 ω) (ch.h12 ω)) := by
      refine instCapX3_le_of_le hθ1.le
        (sinrX3ToX2Paper_nonneg hδ1.le hρ₁.le hpN.le hpF.le β (ch.hS1 ω))
        (sinrX3Phase1_nonneg hρ₁.le hpN.le hpF.le (ch.hS2 ω))
        (sinrX3Phase2_nonneg hη hρ₁.le hθ0 hθ1.le hδ0 (ch.hS1 ω) (ch.h12 ω))
        (rational_sinr_monoOn h1δ.le (sq_nonneg _) hpF.le (sq_nonneg β) hpN.le hρ₁ hρ₂ hlt.le)
        ?_ ?_
      · simpa only [sinrX3Phase1_apply, one_mul] using rational_sinr_monoOn zero_le_one
          (sq_nonneg ‖ch.hS2 ω‖) hpF.le zero_le_one hpN.le hρ₁ hρ₂ hlt.le
      · simp only [sinrX3Phase2_apply, relayPower_apply]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlt.le hη) (sq_nonneg _)) (by positivity)) (sq_nonneg _)
    have h4 : instCapX4 θ pN ρ₁ (ch.hS1 ω) < instCapX4 θ pN ρ₂ (ch.hS1 ω) := by
      simp only [instCapX4_apply, sinrX4Phase2_apply, Real.logb]
      exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (Real.log_lt_log (by positivity)
        (by nlinarith [mul_pos hpN hω])) (Real.log_pos one_lt_two)) (by linarith)
    linarith
  have hle := hae_lt.mono fun _ h ↦ h.le
  refine (integral_mono_ae hf1 hf2 hle).lt_of_ne fun heq ↦ ?_
  exact (hae_lt.and ((integral_eq_iff_of_ae_le hf1 hf2 hle).mp heq)).exists.elim
    fun _ ⟨h1, h2⟩ ↦ h1.ne h2

/-- Strict antitonicity of `ergodicCapUE1Paper` in normalized distance $d_{S,1} > 0$. -/
theorem ergodicCapUE1Paper_strictAntiOn_dist {θ δ v ρ pN : ℝ} (hθ : θ < 1) (hδ : δ < 1) (hv : 0 < v)
    (hρ : 0 < ρ) (hpN : 0 < pN) :
    StrictAntiOn (fun dS1 ↦ ergodicCapUE1Paper θ δ (pathLossVariance dS1 v) ρ pN) (Set.Ioi 0) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  have hlam_lt := pathLossVariance_lt_of_lt hd₁ hlt hv; have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  exact ergodicCapUE1Paper_lt_of_arg_lt hθ h1δ h1δ (pathLossVariance_pos hd₂ v)
    (pathLossVariance_pos hd₁ v) hρ hpN
    (by nlinarith [mul_pos (mul_pos h1δ hρ) hpN]) (by nlinarith [mul_pos hρ hpN])

/-- Strict antitonicity of `ergodicCapUE2Paper` in normalized distance $d_{S,1} > 0$. -/
theorem ergodicCapUE2Paper_strictAntiOn_dist {θ δ v «λS2» «λ12» ρ pN : ℝ} (hθ : θ < 1) (hδ : δ < 1)
    (hv : 0 < v) (h12 : 0 < «λ12») (hρ : 0 < ρ) (hpN0 : 0 < pN) (hpN1 : pN < 1) :
    StrictAntiOn (fun dS1 ↦ ergodicCapUE2Paper θ δ (pathLossVariance dS1 v) «λS2» «λ12» ρ pN)
      (Set.Ioi 0) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  have hlam_lt := pathLossVariance_lt_of_lt hd₁ hlt hv; have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have hlam1_pos := pathLossVariance_pos hd₁ v; have hlam2_pos := pathLossVariance_pos hd₂ v
  have hinv_lt : 1 / (pathLossVariance d₁ v * ρ * (1 - δ)) + 1 / («λ12» * ρ) <
      1 / (pathLossVariance d₂ v * ρ * (1 - δ)) + 1 / («λ12» * ρ) :=
    add_lt_add_of_lt_of_le (div_lt_div_of_pos_left one_pos (by positivity)
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlam_lt hρ) h1δ)) le_rfl
  simp only [ergodicCapUE2Paper_apply]
  linarith [paperFirstTermUE2_lt_of_inv_lt hθ hδ hδ hlam2_pos hlam1_pos h12 hρ hρ hpN0 hpN1 hinv_lt]

/-- Strict antitonicity of `ergodicSumCapPaper` in normalized distance $d_{S,1} > 0$. -/
theorem ergodicSumCapPaper_strictAntiOn_dist {θ δ v «λS2» «λ12» ρ pN : ℝ} (hθ : θ < 1) (hδ : δ < 1)
    (hv : 0 < v) (h12 : 0 < «λ12») (hρ : 0 < ρ) (hpN0 : 0 < pN) (hpN1 : pN < 1) :
    StrictAntiOn (fun dS1 ↦ ergodicSumCapPaper θ δ (pathLossVariance dS1 v) «λS2» «λ12» ρ pN)
      (Set.Ioi 0) := by
  intro d₁ hd₁ d₂ hd₂ hlt; simp only [ergodicSumCapPaper_apply]
  exact add_lt_add (ergodicCapUE1Paper_strictAntiOn_dist hθ hδ hv hρ hpN0 hd₁ hd₂ hlt)
    (ergodicCapUE2Paper_strictAntiOn_dist hθ hδ hv h12 hρ hpN0 hpN1 hd₁ hd₂ hlt)

/-- Strict monotonicity of `instCapX1` in time-switching $\theta \in (0, 1)$. -/
theorem instCapX1_strictMonoOn_tsRatio {ρ : ℝ} {hS2 : ℂ} (hρ : 0 < ρ) (hh : hS2 ≠ 0) :
    StrictMonoOn (fun θ ↦ instCapX1 θ ρ hS2) (Set.Ioo 0 1) := by
  intro θ₁ _ θ₂ _ hlt; simp only [instCapX1_apply, sinrX1Phase1_apply]
  exact mul_lt_mul_of_pos_right hlt
    (Real.logb_pos (by norm_num) (by linarith [mul_pos hρ (sq_pos_of_pos (norm_pos_iff.mpr hh))]))

/-- Strict antitonicity of `instCapX2` in time-switching $\theta \in (0, 1)$. -/
theorem instCapX2_strictAntiOn_tsRatio {γx2 : ℝ} (hγ : 0 < γx2) :
    StrictAntiOn (fun θ ↦ instCapX2 θ γx2) (Set.Ioo 0 1) := by
  intro θ₁ _ θ₂ _ hlt; simp only [instCapX2_apply]
  exact mul_lt_mul_of_pos_right (by linarith) (Real.logb_pos (by norm_num) (by linarith))

/-- Strict antitonicity of `instCapX4` in time-switching $\theta \in (0, 1)$. -/
theorem instCapX4_strictAntiOn_tsRatio {pN ρ : ℝ} {hS1 : ℂ} (hpN : 0 < pN) (hρ : 0 < ρ)
    (hh : hS1 ≠ 0) : StrictAntiOn (fun θ ↦ instCapX4 θ pN ρ hS1) (Set.Ioo 0 1) := by
  intro θ₁ _ θ₂ _ hlt; simp only [instCapX4_apply, sinrX4Phase2_apply]
  exact mul_lt_mul_of_pos_right (by linarith) (Real.logb_pos (by norm_num)
    (by linarith [mul_pos (mul_pos hpN (sq_pos_of_pos (norm_pos_iff.mpr hh))) hρ]))

/-- Affine dependence of `ergodicSumCapPaper` on $\theta$:
$C_{\mathrm{sum}}^{\mathrm{erg}}(\theta) = (1 - \theta) C_{\mathrm{sum}}^{\mathrm{erg}}(0) + \theta
C_{\mathrm{sum}}^{\mathrm{erg}}(1)$. -/
theorem ergodicSumCapPaper_affine_tsRatio (θ δ «λS1» «λS2» «λ12» ρ pN : ℝ) :
    ergodicSumCapPaper θ δ «λS1» «λS2» «λ12» ρ pN =
      (1 - θ) * ergodicSumCapPaper 0 δ «λS1» «λS2» «λ12» ρ pN +
        θ * ergodicSumCapPaper 1 δ «λS1» «λS2» «λ12» ρ pN := by
  simp only [ergodicSumCapPaper_apply, ergodicCapUE1Paper_apply, ergodicCapUE2Paper_apply,
    paperFirstTermUE2_apply, paperSecondTermUE2_apply]; ring

/-- `ergodicSumCapPaper` is strictly increasing on $(0, 1)$ iff its $\theta = 1$ endpoint value
exceeds its $\theta = 0$ endpoint value. -/
theorem ergodicSumCapPaper_strictMonoOn_tsRatio_iff (δ «λS1» «λS2» «λ12» ρ pN : ℝ) :
    StrictMonoOn (fun θ ↦ ergodicSumCapPaper θ δ «λS1» «λS2» «λ12» ρ pN) (Set.Ioo 0 1) ↔
      ergodicSumCapPaper 0 δ «λS1» «λS2» «λ12» ρ pN <
        ergodicSumCapPaper 1 δ «λS1» «λS2» «λ12» ρ pN := by
  set c₀ := ergodicSumCapPaper 0 δ «λS1» «λS2» «λ12» ρ pN
  set c₁ := ergodicSumCapPaper 1 δ «λS1» «λS2» «λ12» ρ pN
  have hdiff : ∀ θ₁ θ₂ : ℝ, ergodicSumCapPaper θ₂ δ «λS1» «λS2» «λ12» ρ pN -
      ergodicSumCapPaper θ₁ δ «λS1» «λS2» «λ12» ρ pN = (θ₂ - θ₁) * (c₁ - c₀) := fun θ₁ θ₂ ↦ by
    rw [ergodicSumCapPaper_affine_tsRatio θ₂, ergodicSumCapPaper_affine_tsRatio θ₁]
    dsimp only [c₀, c₁]; ring
  refine ⟨fun hmono ↦ ?_, fun hlt θ₁ _ θ₂ _ hθ ↦ ?_⟩
  · have hlt := hmono (⟨by norm_num, by norm_num⟩ : (1 / 4 : ℝ) ∈ Set.Ioo 0 1)
      (⟨by norm_num, by norm_num⟩ : (3 / 4 : ℝ) ∈ Set.Ioo 0 1) (by norm_num)
    linarith [show (0 : ℝ) < ((3 / 4 : ℝ) - 1 / 4) * (c₁ - c₀) by
      rw [← hdiff (1 / 4) (3 / 4)]; linarith]
  · rw [← sub_pos, hdiff θ₁ θ₂]; exact mul_pos (sub_pos.mpr hθ) (sub_pos.mpr hlt)

/-- Conventional TS-SWIPT ergodic sum capacity scaling $(1 - \theta) C_{\mathrm{base}}$. -/
def convTsSumCap (θ baseCap : ℝ) : ℝ := (1 - θ) * baseCap

/-- Definitional equation for `convTsSumCap`. -/
theorem convTsSumCap_def (θ baseCap : ℝ) : convTsSumCap θ baseCap = (1 - θ) * baseCap := rfl

/-- Simplification rule for `convTsSumCap`. -/
@[simp, grind =]
theorem convTsSumCap_apply (θ baseCap : ℝ) : convTsSumCap θ baseCap = (1 - θ) * baseCap := rfl

/-- Strict antitonicity of `convTsSumCap` in $\theta \in (0, 1)$ when $C_{\mathrm{base}} > 0$. -/
theorem convTsSumCap_strictAntiOn {baseCap : ℝ} (hbase : 0 < baseCap) :
    StrictAntiOn (fun θ ↦ convTsSumCap θ baseCap) (Set.Ioo 0 1) := by
  intro θ₁ _ θ₂ _ hlt; simp only [convTsSumCap_apply]
  exact mul_lt_mul_of_pos_right (by linarith) hbase

/-- For any positive channel/power parameters and any baseline $C_{\mathrm{base}} \in \mathbb{R}$,
some $\theta \in (0, 1)$ gives strict CNOMA-IHS superiority over conventional TS-SWIPT. -/
theorem exists_tsRatio_cnomaIhs_gt_convTs {δ «λS1» «λS2» «λ12» ρ pN : ℝ} (hδ : δ < 1)
    (hS1 : 0 < «λS1») (hS2 : 0 < «λS2») (h12 : 0 < «λ12») (hρ : 0 < ρ) (hpN0 : 0 < pN)
    (hpN1 : pN < 1) (baseCap : ℝ) : ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      convTsSumCap θ baseCap < ergodicSumCapPaper θ δ «λS1» «λS2» «λ12» ρ pN := by
  set c₁ : ℝ := paperSecondTermUE2 1 «λS2» ρ
  have hc₁ : 0 < c₁ := by
    dsimp only [c₁]; rw [paperSecondTermUE2_apply, ← eiTail_apply]
    exact mul_pos (div_pos one_pos (Real.log_pos one_lt_two)) (eiTail_pos (mul_pos hS2 hρ))
  set M : ℝ := |baseCap|; have hM : 0 ≤ M := abs_nonneg baseCap
  have hden : 0 < M + c₁ := by linarith
  set θ : ℝ := (M + c₁ / 2) / (M + c₁); have hθ1 : θ < 1 := (div_lt_one hden).mpr (by linarith)
  refine ⟨θ, ⟨div_pos (by linarith) hden, hθ1⟩, ?_⟩
  have h1θ : 1 - θ = (c₁ / 2) / (M + c₁) := by dsimp only [θ]; field_simp [hden.ne']; ring
  have hconv_lt : convTsSumCap θ baseCap < c₁ / 2 :=
    (mul_le_mul_of_nonneg_left (le_abs_self baseCap) (sub_pos.mpr hθ1).le).trans_lt
      (by rw [h1θ, div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith)
  have hhalf : (1 / 2 : ℝ) ≤ θ := (le_div_iff₀ hden).mpr (by linarith)
  have hθc₁ : c₁ / 2 ≤ θ * c₁ := (mul_le_mul_of_nonneg_right hhalf hc₁.le).trans_eq' (by ring)
  have hcnoma_gt : θ * c₁ < ergodicSumCapPaper θ δ «λS1» «λS2» «λ12» ρ pN := by
    rw [ergodicSumCapPaper_apply, ergodicCapUE2Paper_apply]
    have h3 : paperSecondTermUE2 θ «λS2» ρ = θ * c₁ := by simp [c₁]; ring
    linarith [ergodicCapUE1Paper_pos hθ1 hδ hS1 hρ hpN0,
      paperFirstTermUE2_pos hθ1 hδ hS1 h12 hρ hpN0 hpN1]
  exact hconv_lt.trans (hθc₁.trans_lt hcnoma_gt)

/-- Strict antitonicity of `ergodicCapUE1Paper` in power-splitting $\delta \in (0, 1)$. -/
theorem ergodicCapUE1Paper_strictAntiOn_psRatio {θ «λS1» ρ pN : ℝ} (hθ : θ < 1) (hS1 : 0 < «λS1»)
    (hρ : 0 < ρ) (hpN : 0 < pN) :
    StrictAntiOn (fun δ ↦ ergodicCapUE1Paper θ δ «λS1» ρ pN) (Set.Ioo 0 1) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  exact ergodicCapUE1Paper_lt_of_arg_lt hθ (sub_pos.mpr hδ₂.2) (sub_pos.mpr hδ₁.2) hS1 hS1
    hρ hpN (by nlinarith [mul_pos (mul_pos hS1 hρ) hpN]) le_rfl

/-- Strict antitonicity of `ergodicCapUE2Paper` in power-splitting $\delta \in (0, 1)$. -/
theorem ergodicCapUE2Paper_strictAntiOn_psRatio {θ «λS1» «λS2» «λ12» ρ pN : ℝ} (hθ : θ < 1)
    (hS1 : 0 < «λS1») (h12 : 0 < «λ12») (hρ : 0 < ρ) (hpN0 : 0 < pN) (hpN1 : pN < 1) :
    StrictAntiOn (fun δ ↦ ergodicCapUE2Paper θ δ «λS1» «λS2» «λ12» ρ pN) (Set.Ioo 0 1) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  have h1δ₁ : 0 < 1 - δ₁ := sub_pos.mpr hδ₁.2; have h1δ₂ : 0 < 1 - δ₂ := sub_pos.mpr hδ₂.2
  have hinv_lt : 1 / («λS1» * ρ * (1 - δ₁)) + 1 / («λ12» * ρ) <
      1 / («λS1» * ρ * (1 - δ₂)) + 1 / («λ12» * ρ) :=
    add_lt_add_of_lt_of_le (div_lt_div_of_pos_left one_pos (by positivity)
      (mul_lt_mul_of_pos_left (show 1 - δ₂ < 1 - δ₁ by linarith) (mul_pos hS1 hρ))) le_rfl
  simp only [ergodicCapUE2Paper_apply]
  linarith [paperFirstTermUE2_lt_of_inv_lt hθ hδ₂.2 hδ₁.2 hS1 hS1 h12 hρ hρ hpN0 hpN1 hinv_lt]

/-- Strict antitonicity of `ergodicSumCapPaper` in power-splitting $\delta \in (0, 1)$. -/
theorem ergodicSumCapPaper_strictAntiOn_psRatio {θ «λS1» «λS2» «λ12» ρ pN : ℝ} (hθ : θ < 1)
    (hS1 : 0 < «λS1») (h12 : 0 < «λ12») (hρ : 0 < ρ) (hpN0 : 0 < pN) (hpN1 : pN < 1) :
    StrictAntiOn (fun δ ↦ ergodicSumCapPaper θ δ «λS1» «λS2» «λ12» ρ pN) (Set.Ioo 0 1) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt; simp only [ergodicSumCapPaper_apply]
  exact add_lt_add (ergodicCapUE1Paper_strictAntiOn_psRatio hθ hS1 hρ hpN0 hδ₁ hδ₂ hlt)
    (ergodicCapUE2Paper_strictAntiOn_psRatio hθ hS1 h12 hρ hpN0 hpN1 hδ₁ hδ₂ hlt)

/-- Monotone nondecreasing dependence of `instCapX3` on EH efficiency $\eta > 0$. -/
theorem instCapX3_monoOn_ehEff {θ δ β ρ pN pF : ℝ} {hS1 hS2 h12 : ℂ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hρ : 0 ≤ ρ) (hpN : 0 ≤ pN) (hpF : 0 ≤ pF) :
    MonotoneOn (fun η ↦ instCapX3 θ (sinrX3ToX2Paper δ β ρ pN pF hS1)
      (sinrX3Phase1 ρ pN pF hS2) (sinrX3Phase2 η ρ θ δ hS1 h12)) (Set.Ioi 0) := by
  intro η₁ (hη₁ : 0 < η₁) η₂ _ hle
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1; have h3θ : 0 ≤ 3 * θ / (1 - θ) + δ := by positivity
  refine instCapX3_le_of_le hθ1.le (sinrX3ToX2Paper_nonneg hδ1 hρ hpN hpF β hS1)
    (sinrX3Phase1_nonneg hρ hpN hpF hS2)
    (sinrX3Phase2_nonneg hη₁.le hρ hθ0 hθ1.le hδ0 hS1 h12) le_rfl le_rfl ?_
  simp only [sinrX3Phase2_apply, relayPower_apply]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hρ) (sq_nonneg _)) h3θ)
    (sq_nonneg _)

/-- Monotone nondecreasing dependence of physical expected sum capacity on $\eta > 0$. -/
theorem expectedSumCap_monoOn_ehEff {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [IsRayleighRelayChannel ch P]
    {θ δ β ρ pN pF : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hρ : 0 ≤ ρ) (hpN : 0 < pN) (hpF : 0 < pF) : MonotoneOn (fun η ↦ ∫ ω,
      (instCapX1 θ ρ (ch.hS2 ω) + instCapX2 θ (sinrX2Phase1Phys δ β ρ pN pF (ch.hS1 ω)) +
      instCapX3 θ (sinrX3ToX2Paper δ β ρ pN pF (ch.hS1 ω)) (sinrX3Phase1 ρ pN pF (ch.hS2 ω))
      (sinrX3Phase2 η ρ θ δ (ch.hS1 ω) (ch.h12 ω)) + instCapX4 θ pN ρ (ch.hS1 ω)) ∂P)
      (Set.Ioi 0) := by
  intro η₁ (hη₁ : 0 < η₁) η₂ (hη₂ : 0 < η₂) hle
  refine integral_mono
    (integrable_physicalSumCap (ch := ch) (P := P) (β := β) hθ0 hθ1 hδ0 hδ1 hη₁.le hρ hpN hpF)
    (integrable_physicalSumCap (ch := ch) (P := P) (β := β) hθ0 hθ1 hδ0 hδ1 hη₂.le hρ hpN hpF)
    fun ω ↦ ?_
  linarith [instCapX3_monoOn_ehEff (β := β) (hS1 := ch.hS1 ω) (hS2 := ch.hS2 ω)
    (h12 := ch.h12 ω) hθ0 hθ1 hδ0 hδ1 hρ hpN.le hpF.le hη₁ hη₂ hle]

/-! ### Section 3: High-SNR Multiplexing Gain, OMA-IHS Comparison, and EE Asymptotics -/

private lemma tendsto_expIntegralSeries_nhds_zero :
    Tendsto Real.expIntegralSeries (𝓝 0) (𝓝 0) := by
  simpa [Real.expIntegralSeries_zero] using
    Real.differentiable_expIntegralSeries.continuous.continuousAt.tendsto (x := (0 : ℝ))

private lemma tendsto_log_div_id_atTop :
    Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp Real.tendsto_log_atTop
  refine h1.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with u (hu : 0 < u)
  simp only [Function.comp_def, pow_one, Real.exp_neg, Real.exp_log hu, div_eq_mul_inv, mul_comm]

/-- High-argument asymptotic $\lim_{x \to \infty} \mathrm{eiTail}(x) / \ln x = 1$. -/
theorem tendsto_eiTail_div_log_atTop :
    Filter.Tendsto (fun x : ℝ ↦ eiTail x / Real.log x) Filter.atTop (nhds 1) := by
  have hinv : Tendsto (fun x : ℝ ↦ 1 / x) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (1 / x)) atTop (𝓝 1) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp hinv; rwa [Real.exp_zero] at h
  have hser : Tendsto (fun x : ℝ ↦ Real.expIntegralSeries (-(1 / x))) atTop (𝓝 0) :=
    tendsto_expIntegralSeries_nhds_zero.comp (by simpa using hinv.neg)
  have hdiv : Tendsto (fun x : ℝ ↦
      (Real.eulerMascheroniConstant + Real.expIntegralSeries (-(1 / x))) / Real.log x)
      atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := Real.eulerMascheroniConstant)).add hser).div_atTop
      Real.tendsto_log_atTop
  have hsub := hexp.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv)
  simp only [sub_zero, mul_one] at hsub; refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x (hx : 1 < x)
  have hx0 : 0 < x := zero_lt_one.trans hx
  rw [eiTail_eq_expIntegralE1_mul hx0, Real.expIntegralE1_eq_series (one_div_pos.mpr hx0),
    one_div, Real.log_inv]; field_simp [(Real.log_pos hx).ne']; ring

/-- Right-hand limit $\lim_{x \to 0^+} \mathrm{eiTailDiff}(x, p_N) = -\ln p_N$. -/
theorem tendsto_eiTailDiff_nhdsGT_zero {pN : ℝ} (hpN0 : 0 < pN) :
    Filter.Tendsto (fun x : ℝ ↦ eiTailDiff x pN)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Real.log pN)) := by
  have hslope1 : Tendsto (fun x : ℝ ↦ (Real.exp x - 1) / x) (𝓝[>] 0) (𝓝 1) := by
    simpa [slope_def_field, Real.exp_zero, div_eq_mul_inv, mul_comm] using
      (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
  have hslope2 : Tendsto (fun x : ℝ ↦ (Real.exp (x / pN) - 1) / x) (𝓝[>] 0) (𝓝 (1 / pN)) := by
    simpa [slope_def_field, Real.exp_zero, div_eq_mul_inv, mul_comm] using
      ((hasDerivAt_id (0 : ℝ)).div_const pN).exp.tendsto_slope_zero_right
  have hmul_log : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_log_div_id_atTop.comp tendsto_inv_nhdsGT_zero).neg
    rw [neg_zero] at h; refine h.congr' ?_; filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [Function.comp_def, Real.log_inv]; field_simp [hx.ne']
  have hdiv0 : Tendsto (fun x : ℝ ↦ x / pN) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [id_eq, zero_div] using
      ((continuous_id.div_const pN).continuousAt.tendsto (x := (0 : ℝ))).mono_left
        nhdsWithin_le_nhds
  have hexp1 : Tendsto Real.exp (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hexp2 : Tendsto (fun x : ℝ ↦ Real.exp (x / pN)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp hdiv0; rwa [Real.exp_zero] at h
  have hneg0 : Tendsto (fun x : ℝ ↦ -x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hser1 : Tendsto (fun x : ℝ ↦ Real.expIntegralSeries (-x)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_expIntegralSeries_nhds_zero.comp hneg0
  have hser2 : Tendsto (fun x : ℝ ↦ Real.expIntegralSeries (-(x / pN))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_expIntegralSeries_nhds_zero.comp (by simpa only [neg_zero] using hdiv0.neg)
  have hlim := (((hslope2.sub hslope1).mul hmul_log).sub
    (hexp2.mul (tendsto_const_nhds (x := Real.log pN)))).add
    ((hexp2.mul ((tendsto_const_nhds (x := Real.eulerMascheroniConstant)).add hser2)).sub
      (hexp1.mul ((tendsto_const_nhds (x := Real.eulerMascheroniConstant)).add hser1)))
  rw [show ((1 / pN - 1) * 0 - 1 * Real.log pN) +
      (1 * (Real.eulerMascheroniConstant + 0) - 1 * (Real.eulerMascheroniConstant + 0)) =
      -Real.log pN by ring] at hlim
  refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have hxpN : 0 < x / pN := div_pos hx hpN0
  rw [eiTailDiff_eq_paperFirstTerm_core hx hpN0, Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 hx,
    Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 hxpN, Real.expIntegralE1_eq_series hx,
    Real.expIntegralE1_eq_series hxpN, Real.log_div hx.ne' hpN0.ne']; field_simp [hx.ne']; ring

private lemma tendsto_eiTail_const_mul_div_logb_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ρ : ℝ ↦ eiTail (c * ρ) / Real.logb 2 ρ) atTop (𝓝 (Real.log 2)) := by
  have h1 : Tendsto (fun ρ : ℝ ↦ eiTail (c * ρ) / Real.log (c * ρ)) atTop (𝓝 1) :=
    tendsto_eiTail_div_log_atTop.comp (tendsto_id.const_mul_atTop hc)
  have h2 : Tendsto (fun ρ : ℝ ↦ Real.log c / Real.log ρ + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
  have hlim := (tendsto_const_nhds (x := Real.log 2)).mul (h1.mul h2)
  simp only [mul_one, zero_add] at hlim; refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 (1 / c))] with ρ hρ
  have hρ1 : 1 < ρ := (le_max_left 1 (1 / c)).trans_lt hρ; have hρ0 : 0 < ρ := zero_lt_one.trans hρ1
  have hcρ1 : 1 < c * ρ := by
    calc (1 : ℝ) = c * (1 / c) := by field_simp [hc.ne']
      _ < c * ρ := mul_lt_mul_of_pos_left ((le_max_right 1 (1 / c)).trans_lt hρ) hc
  have hlogcρ : Real.log c + Real.log ρ ≠ 0 := by
    rw [← Real.log_mul hc.ne' hρ0.ne']; exact (Real.log_pos hcρ1).ne'
  rw [Real.logb, Real.log_mul hc.ne' hρ0.ne']; field_simp [(Real.log_pos hρ1).ne', hlogcρ]

/-- High-SNR multiplexing gain $(2 + \theta) / 3$ of `ergodicSumCapPaper`. -/
theorem tendsto_ergodicSumCapPaper_div_logb_atTop (θ : ℝ) {δ «λS1» «λS2» «λ12» pN : ℝ}
    (hδ : δ < 1) (hS1 : 0 < «λS1») (hS2 : 0 < «λS2») (h12 : 0 < «λ12») (hpN0 : 0 < pN) :
    Filter.Tendsto
      (fun ρ : ℝ ↦ ergodicSumCapPaper θ δ «λS1» «λS2» «λ12» ρ pN / Real.logb 2 ρ)
      Filter.atTop (nhds ((2 + θ) / 3)) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have ht1 := tendsto_eiTail_const_mul_div_logb_atTop (c := (1 - δ) * «λS1» * pN) (by positivity)
  have ht2 := tendsto_eiTail_const_mul_div_logb_atTop (c := «λS1» * pN) (by positivity)
  have ht4 := tendsto_eiTail_const_mul_div_logb_atTop hS2
  set A : ℝ := 1 / («λS1» * (1 - δ)) + 1 / «λ12»; have hA : 0 < A := by positivity
  have hA_nhds : Tendsto (fun ρ : ℝ ↦ A / ρ) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_const_nhds.div_atTop tendsto_id,
      (eventually_gt_atTop (0 : ℝ)).mono fun _ hρ ↦ div_pos hA hρ⟩
  have hlogb_inv : Tendsto (fun ρ : ℝ ↦ (Real.logb 2 ρ)⁻¹) atTop (𝓝 0) := by
    simpa [Real.logb, div_eq_mul_inv] using (tendsto_const_nhds (x := Real.log 2)).mul
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  have ht3 : Tendsto (fun ρ : ℝ ↦ eiTailDiff (A / ρ) pN / Real.logb 2 ρ) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_eiTailDiff_nhdsGT_zero hpN0).comp hA_nhds).mul hlogb_inv
  have hcomb := (((ht1.const_mul ((1 - θ) / (3 * Real.log 2))).add
    (ht2.const_mul ((1 - θ) / (3 * Real.log 2)))).add
    (ht3.const_mul ((1 - θ) / (3 * Real.log 2)))).add (ht4.const_mul (θ / Real.log 2))
  rw [show ((1 - θ) / (3 * Real.log 2)) * Real.log 2 +
      ((1 - θ) / (3 * Real.log 2)) * Real.log 2 +
      ((1 - θ) / (3 * Real.log 2)) * 0 + (θ / Real.log 2) * Real.log 2 = (2 + θ) / 3 by
      field_simp [hlog2]; ring] at hcomb
  refine hcomb.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ (hρ : 0 < ρ)
  rw [ergodicSumCapPaper_apply, ergodicCapUE1Paper_apply, ergodicCapUE2Paper_apply,
    paperFirstTermUE2_eq_eiTailDiff hδ hS1 h12 hρ hpN0, paperSecondTermUE2_apply, ← eiTail_apply,
    show 1 / («λS1» * ρ * (1 - δ)) + 1 / («λ12» * ρ) = A / ρ by
      dsimp only [A]; field_simp [hS1.ne', h12.ne', hρ.ne', h1δ.ne'],
    show (1 - δ) * «λS1» * ρ * pN = ((1 - δ) * «λS1» * pN) * ρ by ring,
    show «λS1» * ρ * pN = («λS1» * pN) * ρ by ring]; ring

/-- CNOMA-IHS $\mathbb{E}[C_{x_1}]$ exceeds 6-slot OMA-IHS when $\theta > 1 / 6$ and $\rho > 0$. -/
theorem expectedCapX1_gt_oma_of_one_sixth_lt {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P] {θ ρ : ℝ}
    (hθ : 1 / 6 < θ) (hρ : 0 < ρ) :
    ergodicCapX1OmaPhys ch.«λS2» ρ < ∫ ω, instCapX1 θ ρ (ch.hS2 ω) ∂P := by
  rw [expectedCapX1_eq hρ, paperSecondTermUE2_apply, ergodicCapX1OmaPhys_apply, ← eiTail_apply,
    show eiTail (ch.«λS2» * ρ) / (6 * Real.log 2) =
      ((1 / 6 : ℝ) / Real.log 2) * eiTail (ch.«λS2» * ρ) by ring]
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hθ (Real.log_pos one_lt_two))
    (eiTail_pos (mul_pos hch.«λS2_pos» hρ))

private lemma instCapX3Oma_le_instCapX1Oma {η δ ρ hS1 hS2 h12 : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hρ : 0 ≤ ρ) (hh1 : 0 ≤ hS1) (hh2 : 0 ≤ hS2) (hh3 : 0 ≤ h12) :
    (1 / 6 : ℝ) * Real.logb 2 (1 + min (ρ * hS2) (h12 * (η * ρ * hS1 * (1 + δ)))) ≤
      (1 / 6 : ℝ) * Real.logb 2 (1 + ρ * hS2) := by
  have h1δ : 0 ≤ 1 + δ := by linarith
  have hmin_nn : 0 ≤ min (ρ * hS2) (h12 * (η * ρ * hS1 * (1 + δ))) :=
    le_min (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) (by linarith)
    (by linarith [min_le_left (ρ * hS2) (h12 * (η * ρ * hS1 * (1 + δ)))])) (by norm_num)

private lemma integral_add₃ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g h : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hh : Integrable h P) :
    ∫ ω, (f ω + g ω + h ω) ∂P = (∫ ω, f ω ∂P + ∫ ω, g ω ∂P) + ∫ ω, h ω ∂P := by
  rw [integral_add (f := fun ω ↦ f ω + g ω) (g := h) (hf.add hg) hh,
    integral_add (f := f) (g := g) hf hg]

/-- Upper bound on the true physical 6-slot OMA-IHS expected sum capacity by its closed-form
exponential-integral benchmark `ergodicCap1OmaPhys δ λS1 ρ + 2 * ergodicCapX1OmaPhys λS2 ρ`. -/
theorem expectedSumCapOmaPhys_le_upperBound {Ω : Type*} [MeasurableSpace Ω]
    {ch : RayleighRelayChannel Ω} {P : Measure Ω} [hch : IsRayleighRelayChannel ch P] {η δ ρ : ℝ}
    (hη : 0 ≤ η) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hρ : 0 < ρ) : ∫ ω,
      (instCapX1Oma (sinrX1OmaPhys ρ (ch.hS2 ω)) + instCapX2Oma (sinrX2OmaPhys δ ρ (ch.hS1 ω)) +
      instCapX3Oma (sinrX3OmaPhys ρ (ch.hS2 ω)) (sinrX3HatOmaPhys η ρ δ (ch.hS1 ω)
      (ch.h12 ω)) + instCapX4Oma (sinrX4OmaPhys ρ (ch.hS1 ω)))
      ∂P ≤ ergodicCap1OmaPhys δ ch.«λS1» ρ + 2 * ergodicCapX1OmaPhys ch.«λS2» ρ := by
  have hprob := hch.indep.iIndep.isProbabilityMeasure
  have hint1 := integrable_instCapX1OmaPhys (ch := ch) (P := P) hρ
  have hint2 := integrable_instCapX2OmaPhys (ch := ch) (P := P) hδ1 hρ
  have hint4 := integrable_instCapX4OmaPhys (ch := ch) (P := P) hρ
  have hle_pt : ∀ ω, instCapX1Oma (sinrX1OmaPhys ρ (ch.hS2 ω)) +
      instCapX2Oma (sinrX2OmaPhys δ ρ (ch.hS1 ω)) +
      instCapX3Oma (sinrX3OmaPhys ρ (ch.hS2 ω)) (sinrX3HatOmaPhys η ρ δ (ch.hS1 ω) (ch.h12 ω)) +
      instCapX4Oma (sinrX4OmaPhys ρ (ch.hS1 ω)) ≤
      2 * instCapX1Oma (sinrX1OmaPhys ρ (ch.hS2 ω)) + instCapX2Oma (sinrX2OmaPhys δ ρ (ch.hS1 ω)) +
        instCapX4Oma (sinrX4OmaPhys ρ (ch.hS1 ω)) := fun ω ↦ by
    have hx3 := instCapX3Oma_le_instCapX1Oma hη hδ0 hρ.le
      (sq_nonneg ‖ch.hS1 ω‖) (sq_nonneg ‖ch.hS2 ω‖) (sq_nonneg ‖ch.h12 ω‖)
    simp only [instCapX3Oma_apply, instCapX1Oma_apply, sinrX3OmaPhys_apply, sinrX1OmaPhys_apply,
      sinrX3HatOmaPhys_apply, relayPowerOmaPhys_apply]; linarith
  have hint3 : Integrable (fun ω ↦ instCapX3Oma (sinrX3OmaPhys ρ (ch.hS2 ω))
      (sinrX3HatOmaPhys η ρ δ (ch.hS1 ω) (ch.h12 ω))) P := by
    refine hint1.mono' (aestronglyMeasurable_of_triple_normSq ch
      (g := fun z : ℝ × ℝ × ℝ ↦
        (1 / 6 : ℝ) * Real.logb 2 (1 + min (ρ * z.2.1) (z.2.2 * (η * ρ * z.1 * (1 + δ)))))
      (((Real.measurable_log.comp (by fun_prop)).div_const (Real.log 2)).const_mul _)
      fun ω ↦ by simp only [instCapX3Oma_apply, sinrX3OmaPhys_apply, sinrX3HatOmaPhys_apply,
        relayPowerOmaPhys_apply]) (ae_of_all P fun ω ↦ ?_)
    have hmin_nn : 0 ≤ min (ρ * ‖ch.hS2 ω‖ ^ 2)
        (‖ch.h12 ω‖ ^ 2 * (η * ρ * ‖ch.hS1 ω‖ ^ 2 * (1 + δ))) :=
      le_min (by positivity) (by positivity)
    simp only [instCapX3Oma_apply, instCapX1Oma_apply, sinrX3OmaPhys_apply, sinrX1OmaPhys_apply,
      sinrX3HatOmaPhys_apply, relayPowerOmaPhys_apply]
    rw [Real.norm_of_nonneg
      (mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (by linarith)))]
    exact instCapX3Oma_le_instCapX1Oma hη hδ0 hρ.le
      (sq_nonneg ‖ch.hS1 ω‖) (sq_nonneg ‖ch.hS2 ω‖) (sq_nonneg ‖ch.h12 ω‖)
  have hsum_eq : ∫ ω, (2 * instCapX1Oma (sinrX1OmaPhys ρ (ch.hS2 ω)) +
      instCapX2Oma (sinrX2OmaPhys δ ρ (ch.hS1 ω)) +
      instCapX4Oma (sinrX4OmaPhys ρ (ch.hS1 ω))) ∂P =
      ergodicCap1OmaPhys δ ch.«λS1» ρ + 2 * ergodicCapX1OmaPhys ch.«λS2» ρ := by
    rw [integral_add₃ (hint1.const_mul 2) hint2 hint4, integral_const_mul,
      expectedCapX1OmaPhys_eq hρ, expectedCapX2OmaPhys_eq hδ1 hρ, expectedCapX4OmaPhys_eq hρ,
      ergodicCap1OmaPhys_apply]; ring
  exact (integral_mono (((hint1.add hint2).add hint3).add hint4)
    (((hint1.const_mul 2).add hint2).add hint4) hle_pt).trans_eq hsum_eq

/-- High-SNR multiplexing gain $2 / 3$ of the 6-slot OMA-IHS upper bound. -/
theorem tendsto_omaUpperBound_div_logb_atTop {δ «λS1» «λS2» : ℝ} (hδ : δ < 1) (hS1 : 0 < «λS1»)
    (hS2 : 0 < «λS2») : Filter.Tendsto
      (fun ρ : ℝ ↦ (ergodicCap1OmaPhys δ «λS1» ρ + 2 * ergodicCapX1OmaPhys «λS2» ρ) / Real.logb 2 ρ)
      Filter.atTop (nhds (2 / 3)) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have ht1 := tendsto_eiTail_const_mul_div_logb_atTop (mul_pos h1δ hS1)
  have ht2 := tendsto_eiTail_const_mul_div_logb_atTop hS1
  have ht3 := tendsto_eiTail_const_mul_div_logb_atTop hS2
  have hcomb := ((ht1.const_mul (1 / (6 * Real.log 2))).add
    (ht2.const_mul (1 / (6 * Real.log 2)))).add (ht3.const_mul (1 / (3 * Real.log 2)))
  rw [show (1 / (6 * Real.log 2)) * Real.log 2 + (1 / (6 * Real.log 2)) * Real.log 2 +
      (1 / (3 * Real.log 2)) * Real.log 2 = (2 / 3 : ℝ) by field_simp [hlog2]; ring] at hcomb
  refine hcomb.congr fun ρ ↦ ?_
  simp only [ergodicCap1OmaPhys_apply, ergodicCapX2OmaPhys_apply, ergodicCapX4OmaPhys_apply,
    ergodicCapX1OmaPhys_apply, ← eiTail_apply]; ring

/-- CNOMA-IHS `ergodicSumCapPaper` strictly dominates the 6-slot OMA-IHS bound at high SNR. -/
theorem eventually_cnoma_gt_omaUpperBound_atTop {θ δ «λS1» «λS2» «λ12» pN : ℝ} (hθ0 : 0 < θ)
    (hδ : δ < 1) (hS1 : 0 < «λS1») (hS2 : 0 < «λS2») (h12 : 0 < «λ12») (hpN0 : 0 < pN) :
    ∀ᶠ ρ in Filter.atTop, ergodicCap1OmaPhys δ «λS1» ρ + 2 * ergodicCapX1OmaPhys «λS2» ρ <
      ergodicSumCapPaper θ δ «λS1» «λS2» «λ12» ρ pN := by
  have hdiff : Tendsto
      (fun ρ : ℝ ↦
        (ergodicSumCapPaper θ δ «λS1» «λS2» «λ12» ρ pN -
          (ergodicCap1OmaPhys δ «λS1» ρ + 2 * ergodicCapX1OmaPhys «λS2» ρ)) / Real.logb 2 ρ)
      atTop (𝓝 ((2 + θ) / 3 - 2 / 3)) :=
    ((tendsto_ergodicSumCapPaper_div_logb_atTop θ hδ hS1 hS2 h12 hpN0).sub
      (tendsto_omaUpperBound_div_logb_atTop hδ hS1 hS2)).congr fun ρ ↦ by ring
  filter_upwards [(tendsto_order.1 hdiff).1 0 (by linarith), eventually_gt_atTop (1 : ℝ)]
    with ρ hratio hρ1
  have hnum := (div_pos_iff_of_pos_right (Real.logb_pos (by norm_num) hρ1)).mp hratio; linarith

private lemma tendsto_eiTail_const_mul_div_atTop (c : ℝ) :
    Tendsto (fun ρ : ℝ ↦ eiTail (c * ρ) / ρ) atTop (𝓝 0) := by
  have hlog_mul_div : ∀ a : ℝ, 0 < a → Tendsto (fun ρ : ℝ ↦ Real.log (a * ρ) / ρ) atTop (𝓝 0) :=
    fun a ha ↦ by
      have h : Tendsto (fun ρ : ℝ ↦ Real.log a / ρ + Real.log ρ / ρ) atTop (𝓝 (0 + 0)) :=
        (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_log_div_id_atTop
      rw [zero_add] at h; refine h.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      rw [Real.log_mul ha.ne' hρ.ne', add_div]
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · set a : ℝ := -c; have ha : 0 < a := neg_pos.mpr hc
    have hinv : Tendsto (fun ρ : ℝ ↦ 1 / (a * ρ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop ha)
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝 0) (𝓝 1) := by
      have h := (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto (x := (0 : ℝ))
      change Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝 0) (𝓝 (Real.exp (-0))) at h
      rwa [neg_zero, Real.exp_zero] at h
    have hlim := (hexp0.comp hinv).mul ((hlog_mul_div a ha).sub
      (((tendsto_const_nhds (x := Real.eulerMascheroniConstant)).add
        (tendsto_expIntegralSeries_nhds_zero.comp hinv)).div_atTop tendsto_id))
    simp only [sub_self, mul_zero] at hlim; refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    have hinv_pos : 0 < 1 / (a * ρ) := one_div_pos.mpr (mul_pos ha hρ)
    rw [eiTail_apply, show -1 / (c * ρ) = 1 / (a * ρ) by dsimp only [a]; ring,
      show 1 / (c * ρ) = -(1 / (a * ρ)) by dsimp only [a]; ring,
      Real.cauchyExpIntegral_of_ne_zero hinv_pos.ne', abs_of_pos hinv_pos, one_div, Real.log_inv]
    simp only [Function.comp_def, id_eq, one_div]; ring
  · simp only [zero_mul, eiTail_apply, div_zero, neg_zero, Real.cauchyExpIntegral_zero,
      Real.exp_zero, mul_one, zero_div, tendsto_const_nhds]
  · have h1 : Tendsto (fun ρ : ℝ ↦ eiTail (c * ρ) / Real.log (c * ρ)) atTop (𝓝 1) :=
      tendsto_eiTail_div_log_atTop.comp (tendsto_id.const_mul_atTop hc)
    have hlim := h1.mul (hlog_mul_div c hc); rw [one_mul] at hlim; refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 / c)] with ρ hρ
    have hcρ : 1 < c * ρ := by
      calc (1 : ℝ) = c * (1 / c) := by field_simp [hc.ne']
        _ < c * ρ := mul_lt_mul_of_pos_left hρ hc
    field_simp [(Real.log_pos hcρ).ne']

private lemma eiTail_div_mul_eq (x A ρ : ℝ) (hρ : ρ ≠ 0) :
    eiTail ((x / A) * ρ) =
      -Real.cauchyExpIntegral (-(A / (ρ * x))) * Real.exp (A / (ρ * x)) := by
  by_cases hA : A = 0; · simp [hA, eiTail_apply]
  by_cases hx : x = 0; · simp [hx, eiTail_apply]
  rw [eiTail_apply, show -1 / ((x / A) * ρ) = -(A / (ρ * x)) by field_simp [hA, hx, hρ],
    show 1 / ((x / A) * ρ) = A / (ρ * x) by field_simp [hA, hx, hρ]]

/-- High-SNR energy-efficiency decay $\lim_{\rho \to \infty} \mathrm{EE}(\rho) = 0$. -/
theorem tendsto_energyEfficiency_atTop_snr (θ δ «λS1» «λS2» «λ12» : ℝ) {σ2 P1 pN : ℝ}
    (hσ2 : 0 < σ2) (hP1 : 0 ≤ P1) (hpN : 0 ≤ pN) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        energyEfficiency (ergodicSumCapPaper θ δ «λS1» «λS2» «λ12» ρ pN) (ρ * σ2) P1 pN)
      Filter.atTop (nhds 0) := by
  set A : ℝ := 1 / («λS1» * (1 - δ)) + 1 / «λ12»
  have hnum : Tendsto (fun ρ : ℝ ↦ ergodicSumCapPaper θ δ «λS1» «λS2» «λ12» ρ pN / ρ)
      atTop (𝓝 0) := by
    have hcomb := ((((tendsto_eiTail_const_mul_div_atTop ((1 - δ) * «λS1» * pN)).const_mul
        ((1 - θ) / (3 * Real.log 2))).add
      ((tendsto_eiTail_const_mul_div_atTop («λS1» * pN)).const_mul
        ((1 - θ) / (3 * Real.log 2)))).add
      (((tendsto_eiTail_const_mul_div_atTop (1 / A)).sub
        (tendsto_eiTail_const_mul_div_atTop (pN / A))).const_mul
        ((1 - θ) / (3 * Real.log 2)))).add
      ((tendsto_eiTail_const_mul_div_atTop «λS2»).const_mul (θ / Real.log 2))
    simp only [mul_zero, sub_zero, add_zero] at hcomb; refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ (hρ : 0 < ρ)
    have harg1 : A / (ρ * 1) = 1 / («λS1» * ρ * (1 - δ)) + 1 / («λ12» * ρ) := by
      dsimp only [A]; rw [mul_one, add_div, div_div, div_div]; ring
    have harg2 : A / (ρ * pN) = 1 / («λS1» * ρ * pN * (1 - δ)) + 1 / («λ12» * ρ * pN) := by
      dsimp only [A]; rw [add_div, div_div, div_div]; ring
    have heipN : -eiTail ((pN / A) * ρ) =
        Real.cauchyExpIntegral (-(A / (ρ * pN))) * Real.exp (A / (ρ * pN)) := by
      rw [eiTail_div_mul_eq pN A ρ hρ.ne']; ring
    rw [ergodicSumCapPaper_apply, ergodicCapUE1Paper_apply, ergodicCapUE2Paper_apply,
      paperFirstTermUE2_apply, paperSecondTermUE2_apply, ← eiTail_apply,
      ← harg1, ← harg2, ← eiTail_div_mul_eq 1 A ρ hρ.ne', ← heipN,
      show (1 - δ) * «λS1» * ρ * pN = ((1 - δ) * «λS1» * pN) * ρ by ring,
      show «λS1» * ρ * pN = («λS1» * pN) * ρ by ring]; ring
  have hmaj := (tendsto_const_nhds (x := 1 / (2 * σ2))).mul hnum.norm
  simp only [norm_zero, mul_zero] at hmaj; refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ (hρ : 0 < ρ)
  rw [energyEfficiency_apply, Real.norm_eq_abs, abs_div]
  have hden : 2 * ρ * σ2 ≤ |2 * (ρ * σ2) + P1 + pN| := by
    rw [abs_of_pos (by linarith [mul_pos hρ hσ2])]; linarith
  refine (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden).trans_eq ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hρ]; ring

/-- Time-switching boundary EE decay as $\theta \to 1^-$ when $\eta > 0$, $\rho > 0$,
$h_{S,1} \neq 0$, $P > 0$, $p_N \ge 0$, $\delta \ge 0$, and $C_{\mathrm{sum}}$ is bounded on
$(0, 1)$. -/
theorem tendsto_energyEfficiency_nhdsLT_one {η ρ : ℝ} {hS1 : ℂ} {P pN δ : ℝ} (hη : 0 < η)
    (hρ : 0 < ρ) (hh : hS1 ≠ 0) (hP : 0 < P) (hpN : 0 ≤ pN) (hδ : 0 ≤ δ) {Csum : ℝ → ℝ}
    (hCsum : ∃ M : ℝ, ∀ θ ∈ Set.Ioo (0 : ℝ) 1, |Csum θ| ≤ M) :
    Filter.Tendsto (fun θ : ℝ ↦ energyEfficiency (Csum θ) P (relayPower η ρ θ δ hS1) pN)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  obtain ⟨M, hM⟩ := hCsum; have hhsq : 0 < ‖hS1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  set c : ℝ := η * ρ * ‖hS1‖ ^ 2; have hc : 0 < c := by positivity
  have hlim : Tendsto (fun θ : ℝ ↦ (M / (3 * c)) * ((1 - θ) / θ)) (𝓝[<] 1)
      (𝓝 ((M / (3 * c)) * ((1 - 1) / 1))) :=
    (by fun_prop (disch := norm_num) :
      ContinuousAt (fun θ : ℝ ↦ (M / (3 * c)) * ((1 - θ) / θ)) 1).tendsto.mono_left
      nhdsWithin_le_nhds
  rw [sub_self, zero_div, mul_zero] at hlim; refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with θ hθ
  have hθ0 : 0 < θ := hθ.1; have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hMθ : |Csum θ| ≤ M := hM θ hθ; have hM0 : 0 ≤ M := (abs_nonneg (Csum θ)).trans hMθ
  have hrelay_ge : c * (3 * θ / (1 - θ)) ≤ relayPower η ρ θ δ hS1 := by
    rw [relayPower_apply]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ) hc.le).trans_eq (by ring)
  have hden_pos : 0 < c * (3 * θ / (1 - θ)) := by positivity
  have hden_le : c * (3 * θ / (1 - θ)) ≤ 2 * P + relayPower η ρ θ δ hS1 + pN := by linarith
  rw [energyEfficiency_apply, Real.norm_eq_abs, abs_div, abs_of_pos (hden_pos.trans_le hden_le)]
  refine (div_le_div₀ hM0 hMθ hden_pos hden_le).trans_eq ?_; field_simp [hc.ne', hθ0.ne', h1θ.ne']

end Papers.arxiv_2106_10799
