module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Tuan Nguyen, Nguyen Anh Tuan, Chao
   Yang, "Global well-posedness for fractional Sobolev-Galpern type equations",
   arXiv:2108.07681, https://arxiv.org/abs/2108.07681, DOI:
   https://doi.org/10.3934/dcds.2021206. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.FoxWright.Wright
public import PaperLib.Analysis.FoxWright.Subordination
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import PaperLib.Analysis.FoxWright.Residue
import PaperLib.Analysis.MellinTransform.Strip
import PaperLib.Analysis.SpecialFunctions.AiryAsymptotics
import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Analysis.FractionalCalculus.PrabhakarOperator
import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall

/-!
# Special Functions, M-Wright Analysis, Integral Transforms, and Fractional Grönwall

Formalization of the special-function preliminaries and analytical lemmas from
Nguyen–Tuan–Yang (`arXiv:2108.07681v1`):

- **Beta and Gamma functions** (Definition 5.5): `betaFun`, `gammaFun`, and their equivalences
  with `ProbabilityTheory.beta` and `Real.Gamma`.
- **M-Wright function, alternating-sign disproof, and Mainardi identities** (Definition 5.1,
  Laplace identity, Lemma 5.2): literal series `paperMWrightLiteral`, explicit disproof of
  nonnegativity and the Laplace identity at $\alpha = 1/3$ when $(-r)^k$ is replaced by $r^k$,
  identification `Real.mainardi α = Real.wrightSubordKernel α (1 - α)` on $(0, \infty)$ via
  Mellin uniqueness, and true Laplace transform and fractional moments of `Real.mainardi`.
- **Mittag-Leffler sectorial decay, derivatives, and Caputo Laplace transform** (Lemmas 2.2–2.4).
- **Weighted exponential-beta decay limit** (Lemma 3.1).
- **Fractional Grönwall inequality in $L^\infty(0, T]$** (Lemma 5.4).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2108_07681

open Filter MeasureTheory Set
open scoped ENNReal Nat Real Topology

/-! ### Definition 5.5: Beta and Gamma Functions -/

/-- Euler's Beta function defined by $\beta(p, q) = \int_0^1 (1 - z)^{p - 1} z^{q - 1} \, dz$. -/
def betaFun (p q : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, (1 - z) ^ (p - 1) * z ^ (q - 1)

/-- Definitional unfolding of `betaFun`. -/
theorem betaFun_def (p q : ℝ) :
    betaFun p q = ∫ z in (0 : ℝ)..1, (1 - z) ^ (p - 1) * z ^ (q - 1) :=
  betaFun.eq_1 p q

/-- Identification of `betaFun p q` with `ProbabilityTheory.beta p q` for $p, q > 0$. -/
theorem betaFun_eq_beta {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    betaFun p q = ProbabilityTheory.beta p q := by
  rw [betaFun_def]
  have hcomm : (fun z : ℝ ↦ (1 - z) ^ (p - 1) * z ^ (q - 1)) =
      fun z : ℝ ↦ z ^ (q - 1) * (1 - z) ^ (p - 1) := by
    ext z; ring
  rw [hcomm, TauCeti.integral_rpow_mul_one_sub_rpow hq hp, ProbabilityTheory.beta_comm]

/-- Gamma ratio formula $\beta(p, q) = \Gamma(p)\Gamma(q)/\Gamma(p + q)$ for $p, q > 0$. -/
theorem betaFun_eq_gamma_div {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    betaFun p q = Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) := by
  rw [betaFun_eq_beta hp hq, ProbabilityTheory.beta]

/-- Euler's Gamma function defined by $\Gamma(p) = \int_0^\infty z^{p - 1} e^{-z} \, dz$. -/
def gammaFun (p : ℝ) : ℝ :=
  ∫ z in Set.Ioi (0 : ℝ), z ^ (p - 1) * Real.exp (-z)

/-- Definitional unfolding of `gammaFun`. -/
theorem gammaFun_def (p : ℝ) :
    gammaFun p = ∫ z in Set.Ioi (0 : ℝ), z ^ (p - 1) * Real.exp (-z) :=
  gammaFun.eq_1 p

/-- Identification of `gammaFun p` with `Real.Gamma p` for $p > 0$. -/
theorem gammaFun_eq_Gamma {p : ℝ} (hp : 0 < p) : gammaFun p = Real.Gamma p := by
  rw [gammaFun_def, Real.Gamma_eq_integral hp]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring

/-! ### Definition 5.1, Literal Disproof at α = 1/3, and True Mainardi Identities -/

/-- Literal series written in Definition 5.1 of the source paper,
$\sum_{k=0}^\infty \frac{r^k}{k! \Gamma(-\alpha k + 1 - \alpha)}$, which omits the alternating
sign $(-1)^k$ and therefore equals $M_\alpha(-r)$ rather than $M_\alpha(r)$. -/
def paperMWrightLiteral (α r : ℝ) : ℝ :=
  ∑' k : ℕ, r ^ k / ((k.factorial : ℝ) * Real.Gamma (-α * k + 1 - α))

/-- Definitional unfolding of `paperMWrightLiteral`. -/
theorem paperMWrightLiteral_def (α r : ℝ) :
    paperMWrightLiteral α r =
      ∑' k : ℕ, r ^ k / ((k.factorial : ℝ) * Real.Gamma (-α * k + 1 - α)) :=
  paperMWrightLiteral.eq_1 α r

/-- `paperMWrightLiteral α r` equals the Wright function `Real.wright (-α) (1 - α) r`. -/
theorem paperMWrightLiteral_eq_wright (α r : ℝ) :
    paperMWrightLiteral α r = Real.wright (-α) (1 - α) r := by
  rw [paperMWrightLiteral_def, Real.wright_def]
  congr 1; ext k; ring_nf

/-- `paperMWrightLiteral α r` equals `Real.mainardi α (-r)`. -/
theorem paperMWrightLiteral_eq_mainardi_neg (α r : ℝ) :
    paperMWrightLiteral α r = Real.mainardi α (-r) := by
  rw [paperMWrightLiteral_eq_wright, Real.mainardi_def, neg_neg]

private lemma exists_airyAi_neg_lt_zero : ∃ x < (0 : ℝ), Real.airyAi x < 0 := by
  set a : ℝ := Real.airyAiNegZero 1
  have ha_pos : 0 < a := Real.airyAiNegZero_pos le_rfl
  have ha_zero : Real.airyAi (-a) = 0 := Real.airyAi_neg_airyAiNegZero le_rfl
  have hderiv_ne : deriv Real.airyAi (-a) ≠ 0 :=
    Real.deriv_airyAi_neg_airyAiNegZero_ne_zero le_rfl
  have hslope : Tendsto (slope Real.airyAi (-a)) (𝓝[≠] (-a)) (𝓝 (deriv Real.airyAi (-a))) :=
    hasDerivAt_iff_tendsto_slope.mp (Real.differentiable_airyAi (-a)).hasDerivAt
  rcases lt_or_gt_of_ne hderiv_ne with hneg | hpos
  · have hev : ∀ᶠ x in 𝓝[>] (-a), slope Real.airyAi (-a) x < 0 :=
      (hslope.mono_left (nhdsGT_le_nhdsNE (-a))).eventually (eventually_lt_nhds hneg)
    have hIoo : Set.Ioo (-a) 0 ∈ 𝓝[>] (-a) := Ioo_mem_nhdsGT (neg_lt_zero.mpr ha_pos)
    obtain ⟨x, hx_slope, hx_mem⟩ := (hev.and hIoo).exists
    rw [slope_def_field, ha_zero, sub_zero, div_lt_iff₀ (sub_pos.mpr hx_mem.1), zero_mul]
      at hx_slope
    exact ⟨x, hx_mem.2, hx_slope⟩
  · have hev : ∀ᶠ x in 𝓝[<] (-a), 0 < slope Real.airyAi (-a) x :=
      (hslope.mono_left (nhdsLT_le_nhdsNE (-a))).eventually (eventually_gt_nhds hpos)
    have hIoo : Set.Ioo (-a - 1) (-a) ∈ 𝓝[<] (-a) := Ioo_mem_nhdsLT (by linarith)
    obtain ⟨x, hx_slope, hx_mem⟩ := (hev.and hIoo).exists
    have hsub : x - (-a) < 0 := sub_neg.mpr hx_mem.2
    rw [slope_def_field, ha_zero, sub_zero] at hx_slope
    have hfx : Real.airyAi x < 0 := by
      by_contra! hge
      exact (div_nonpos_of_nonneg_of_nonpos hge hsub.le).not_gt hx_slope
    exact ⟨x, hx_mem.2.trans (neg_lt_zero.mpr ha_pos), hfx⟩

/-- Explicit disproof of nonnegativity for `paperMWrightLiteral (1 / 3)` on $(0, \infty)$:
using $M_{1/3}(-r) = 3^{2/3} \mathrm{Ai}(-3^{-1/3} r)$, `paperMWrightLiteral (1 / 3)` takes
strictly negative values on $(0, \infty)$. -/
theorem disproof_paperMWrightLiteral_neg_at_one_third :
    ∃ r > 0, paperMWrightLiteral (1 / 3) r < 0 := by
  obtain ⟨x, hx_neg, hx_ai⟩ := exists_airyAi_neg_lt_zero
  refine ⟨(3 : ℝ) ^ (1 / 3 : ℝ) * (-x), mul_pos (by positivity) (neg_pos.mpr hx_neg), ?_⟩
  rw [paperMWrightLiteral_eq_mainardi_neg, Real.mainardi_one_third]
  have harg : (3 : ℝ) ^ (-1 / 3 : ℝ) * -((3 : ℝ) ^ (1 / 3 : ℝ) * -x) = x := by
    have h3 : (3 : ℝ) ^ (-1 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), show (-1 / 3 : ℝ) + 1 / 3 = 0 by norm_num,
        Real.rpow_zero]
    calc (3 : ℝ) ^ (-1 / 3 : ℝ) * -((3 : ℝ) ^ (1 / 3 : ℝ) * -x)
        = ((3 : ℝ) ^ (-1 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ)) * x := by ring
      _ = x := by rw [h3, one_mul]
  rw [harg]
  exact mul_neg_of_pos_of_neg (by positivity) hx_ai

/-- Disproof of the Laplace transform identity (L287) at $\alpha = 1/3$ for the literal series
`paperMWrightLiteral (1 / 3)` lacking the alternating sign. -/
theorem disproof_paperMWrightLiteral_laplace_one_third :
    ¬ (∀ z ≥ (0 : ℝ), Real.mittagLeffler (1 / 3) 1 (-z) =
      ∫ r in Set.Ioi (0 : ℝ), Real.exp (-z * r) * paperMWrightLiteral (1 / 3) r) := by
  intro h
  have hf_cont : ContinuousOn (paperMWrightLiteral (1 / 3)) (Set.Ioi 0) := by
    have hcont : Continuous (paperMWrightLiteral (1 / 3)) :=
      ((Real.continuous_mainardi (by norm_num : (1 / 3 : ℝ) < 1)).comp continuous_neg).congr
        fun r ↦ (paperMWrightLiteral_eq_mainardi_neg (1 / 3) r).symm
    exact hcont.continuousOn
  have hg_cont : ContinuousOn (Real.wrightSubordKernel (1 / 3) (1 - 1 / 3)) (Set.Ioi 0) :=
    Real.continuousOn_wrightSubordKernel (1 / 3) (1 - 1 / 3)
  have hg_int : IntegrableOn
      (fun r : ℝ ↦ Real.exp (-(1 * r)) * Real.wrightSubordKernel (1 / 3) (1 - 1 / 3) r)
      (Set.Ioi 0) := by
    simpa only [neg_mul, one_mul] using
      Real.integrableOn_exp_neg_mul_wrightSubordKernel (α := 1 / 3) (μ := 1 - 1 / 3) (s := 1)
        (by norm_num) (by norm_num) (by norm_num) zero_le_one
  have hml_pos : 0 < Real.mittagLeffler (1 / 3) 1 (-1) := by
    have h2 := Real.integral_exp_neg_mul_wrightSubordKernel (α := 1 / 3) (μ := 1 - 1 / 3) (s := 1)
      (by norm_num) (by norm_num) (by norm_num) zero_le_one
    rw [show (1 / 3 : ℝ) + (1 - 1 / 3) = 1 by norm_num] at h2
    simp only [neg_mul, one_mul] at h2
    rw [← h2]
    have hg_nn' : ∀ᵐ r ∂volume.restrict (Set.Ioi (0 : ℝ)),
        0 ≤ Real.exp (-r) * Real.wrightSubordKernel (1 / 3) (1 - 1 / 3) r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      exact mul_nonneg (Real.exp_pos _).le
        (Real.wrightSubordKernel_pos (by norm_num) (by norm_num) (by norm_num) hr).le
    have hg_int' : Integrable
        (fun r : ℝ ↦ Real.exp (-r) * Real.wrightSubordKernel (1 / 3) (1 - 1 / 3) r)
        (volume.restrict (Set.Ioi 0)) := by
      change IntegrableOn _ (Set.Ioi 0) volume
      simpa only [one_mul] using hg_int
    rw [integral_pos_iff_support_of_nonneg_ae hg_nn' hg_int']
    have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support
        (fun r : ℝ ↦ Real.exp (-r) * Real.wrightSubordKernel (1 / 3) (1 - 1 / 3) r) := by
      intro r (hr : 0 < r)
      exact mul_ne_zero (Real.exp_pos _).ne'
        (Real.wrightSubordKernel_pos (by norm_num) (by norm_num) (by norm_num) hr).ne'
    have hpos_vol : (0 : ℝ≥0∞) < volume.restrict (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ)) := by
      rw [Measure.restrict_apply measurableSet_Ioi, Set.inter_self, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    exact hpos_vol.trans_le (measure_mono hsub)
  have hf_int : IntegrableOn
      (fun r : ℝ ↦ Real.exp (-(1 * r)) * paperMWrightLiteral (1 / 3) r) (Set.Ioi 0) := by
    by_contra hnot
    have h1 := h 1 (by norm_num)
    simp only [neg_mul] at h1
    rw [integral_undef hnot] at h1
    linarith
  have hlap : ∀ s ≥ (1 : ℝ),
      ∫ r in Set.Ioi (0 : ℝ), Real.exp (-(s * r)) * paperMWrightLiteral (1 / 3) r =
        ∫ r in Set.Ioi (0 : ℝ),
          Real.exp (-(s * r)) * Real.wrightSubordKernel (1 / 3) (1 - 1 / 3) r := by
    intro s hs
    have hs0 : 0 ≤ s := zero_le_one.trans hs
    have h1 := (h s hs0).symm
    have h2 := Real.integral_exp_neg_mul_wrightSubordKernel (α := 1 / 3) (μ := 1 - 1 / 3) (s := s)
      (by norm_num) (by norm_num) (by norm_num) hs0
    rw [show (1 / 3 : ℝ) + (1 - 1 / 3) = 1 by norm_num] at h2
    simpa only [neg_mul] using h1.trans h2.symm
  have heq := eq_of_laplace_eq_of_continuousOn hf_cont hg_cont hf_int hg_int hlap
  obtain ⟨r, hr_pos, hr_neg⟩ := disproof_paperMWrightLiteral_neg_at_one_third
  have hpos := Real.wrightSubordKernel_pos (α := 1 / 3) (μ := 1 - 1 / 3) (x := r)
    (by norm_num) (by norm_num) (by norm_num) hr_pos
  rw [heq hr_pos] at hr_neg
  linarith

/-- Identification of the true Mainardi $M$-Wright function `Real.mainardi α` with the positive
subordination kernel `Real.wrightSubordKernel α (1 - α)` on $(0, \infty)$ for $0 < \alpha < 1$,
proved via Mellin uniqueness on the vertical line $\mathrm{Re}(z) = 1$. -/
theorem mainardi_eq_wrightSubordKernel {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    Real.mainardi α x = Real.wrightSubordKernel α (1 - α) x := by
  have hM_eq : EqOn (fun t : ℝ ↦ (Real.mainardi α t : ℂ))
      (fun t : ℝ ↦ (Real.foxH1110 (1 - α) α 0 1 t : ℂ)) (Set.Ioi 0) := fun t ht ↦ by
    dsimp only; rw [Real.foxH1110_mainardi hα0 hα1 ht]
  have hf_mellin : ∀ z : ℂ, 0 < z.re →
      HasMellin (fun t : ℝ ↦ (Real.mainardi α t : ℂ)) z
        (Complex.Gamma z / Complex.Gamma (α * z + (1 - α : ℂ))) := by
    intro z hz
    have hH := Real.hasMellin_foxH1110 (a₁ := 1 - α) (A₁ := α) (b₁ := 0) (B₁ := 1)
      hα0 hα1 (by simpa using hz)
    have hconv : MellinConvergent (fun t : ℝ ↦ (Real.mainardi α t : ℂ)) z :=
      hH.1.congr_fun (fun t ht ↦ by simp only [hM_eq ht]) measurableSet_Ioi
    have hval : mellin (fun t : ℝ ↦ (Real.mainardi α t : ℂ)) z =
        Complex.Gamma z / Complex.Gamma (α * z + (1 - α : ℂ)) := by
      have hm : mellin (fun t : ℝ ↦ (Real.mainardi α t : ℂ)) z =
          mellin (fun t : ℝ ↦ (Real.foxH1110 (1 - α) α 0 1 t : ℂ)) z :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp only [hM_eq ht]
      rw [hm, hH.2, Complex.foxHKernel_apply]
      push_cast; ring_nf
    exact ⟨hconv, hval⟩
  have hf_conv : MellinConvergent (fun t : ℝ ↦ (Real.mainardi α t : ℂ)) (1 : ℝ) :=
    (hf_mellin 1 (by simp)).1
  have hg_conv : MellinConvergent (fun t : ℝ ↦ (Real.wrightSubordKernel α (1 - α) t : ℂ))
      (1 : ℝ) :=
    (Real.hasMellin_wrightSubordKernel hα0 hα1 (sub_pos.mpr hα1) (z := 1) (by simp)).1
  have hfc : ContinuousOn (fun t : ℝ ↦ (Real.mainardi α t : ℂ)) (Set.Ioi 0) :=
    (Complex.continuous_ofReal.comp (Real.continuous_mainardi hα1)).continuousOn
  have hgc : ContinuousOn (fun t : ℝ ↦ (Real.wrightSubordKernel α (1 - α) t : ℂ)) (Set.Ioi 0) :=
    Complex.continuous_ofReal.continuousOn.comp
      (Real.continuousOn_wrightSubordKernel α (1 - α)) (mapsTo_univ _ _)
  have heq_vert : ∀ y : ℝ,
      mellin (fun t : ℝ ↦ (Real.mainardi α t : ℂ)) ((1 : ℝ) + y * Complex.I) =
        mellin (fun t : ℝ ↦ (Real.wrightSubordKernel α (1 - α) t : ℂ))
          ((1 : ℝ) + y * Complex.I) := by
    intro y
    have hre : 0 < (((1 : ℝ) : ℂ) + y * Complex.I).re := by simp
    have h1 := (hf_mellin ((1 : ℝ) + y * Complex.I) hre).2
    have h2 := (Real.hasMellin_wrightSubordKernel hα0 hα1 (sub_pos.mpr hα1) hre).2
    rw [h1, h2]
    congr 2; push_cast; ring
  have heq := MeasureTheory.eqOn_Ioi_of_mellin_vertical_eq hf_conv hg_conv hfc hgc heq_vert hx
  exact Complex.ofReal_injective heq

/-- Nonnegativity of `Real.mainardi α x` on $[0, \infty)$ for $0 < \alpha < 1$. -/
theorem mainardi_nonneg {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 ≤ x) :
    0 ≤ Real.mainardi α x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [Real.mainardi_zero]; exact inv_nonneg.mpr (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).le
  · rw [mainardi_eq_wrightSubordKernel hα0 hα1 hx_pos]
    exact Real.wrightSubordKernel_nonneg α (1 - α) x

/-- Laplace transform identity (L287) for the true Mainardi $M$-Wright function:
$E_\alpha(-z) = \int_0^\infty e^{-z r} M_\alpha(r) \, dr$ for $0 < \alpha < 1$ and $z \ge 0$. -/
theorem mittagLeffler_eq_laplace_mainardi {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 ≤ z) :
    Real.mittagLeffler α 1 (-z) =
      ∫ r in Set.Ioi (0 : ℝ), Real.exp (-z * r) * Real.mainardi α r := by
  have hcongr : (∫ r in Set.Ioi (0 : ℝ), Real.exp (-z * r) * Real.mainardi α r) =
      ∫ r in Set.Ioi (0 : ℝ), Real.exp (-z * r) * Real.wrightSubordKernel α (1 - α) r :=
    setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
      rw [mainardi_eq_wrightSubordKernel hα0 hα1 hr]
  rw [hcongr, Real.integral_exp_neg_mul_wrightSubordKernel hα0 hα1 (sub_pos.mpr hα1) hz,
    add_sub_cancel]

/-- Lemma 5.2 (M-Wright moments): for $0 < \alpha < 1$ and $\mu > -1$,
$r \mapsto r^\mu M_\alpha(r)$ is integrable on $(0, \infty)$ with integral
$\Gamma(1 + \mu) / \Gamma(1 + \alpha \mu)$. -/
theorem mWright_moment {α μ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hμ : -1 < μ) :
    IntegrableOn (fun r : ℝ ↦ r ^ μ * Real.mainardi α r) (Set.Ioi 0) ∧
      ∫ r in Set.Ioi (0 : ℝ), r ^ μ * Real.mainardi α r =
        Real.Gamma (1 + μ) / Real.Gamma (1 + α * μ) := by
  have hint := Real.integrableOn_rpow_mul_wrightSubordKernel hα0 hα1 (sub_pos.mpr hα1) hμ
  have hval := Real.integral_rpow_mul_wrightSubordKernel hα0 hα1 (sub_pos.mpr hα1) hμ
  have hcongr_eq : EqOn (fun r : ℝ ↦ r ^ μ * Real.wrightSubordKernel α (1 - α) r)
      (fun r : ℝ ↦ r ^ μ * Real.mainardi α r) (Set.Ioi 0) := fun r hr ↦ by
    dsimp only; rw [mainardi_eq_wrightSubordKernel hα0 hα1 hr]
  refine ⟨hint.congr_fun hcongr_eq measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr ↦ (hcongr_eq hr).symm), hval]
  rw [show μ + 1 = 1 + μ by ring, show α * (1 + μ) + (1 - α) = 1 + α * μ by ring]

/-! ### Lemmas 2.2, 2.3, 2.4: Mittag-Leffler Bounds, Derivatives, and Caputo Laplace -/

/-- Lemma 2.2 (Podlubny Theorem 1.6): uniform sectorial decay bound
$\|E_{\alpha, \beta}(z)\| \le M / (1 + \|z\|)$ for $0 < \alpha < 1$, $\beta \in \mathbb{R}$, and
$\lambda \le |\arg(z)| \le \pi$ with $\pi \alpha / 2 < \lambda < \pi$. -/
theorem mittagLeffler_complex_sectorial_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (β : ℝ)
    {lam : ℝ} (hlam1 : Real.pi * α / 2 < lam) (_hlam2 : lam < Real.pi) :
    ∃ M > 0, ∀ z : ℂ, lam ≤ |Complex.arg z| →
      ‖Complex.mittagLeffler (α : ℂ) (β : ℂ) z‖ ≤ M / (1 + ‖z‖) := by
  let r : ℝ := min lam ((Real.pi * α / 2 + Real.pi * α) / 2)
  have hr1 : Real.pi * α / 2 < r :=
    lt_min hlam1 (by nlinarith [Real.pi_pos])
  have hr2 : r < min Real.pi (Real.pi * α) := by
    have hlt_pi_a : (Real.pi * α / 2 + Real.pi * α) / 2 < Real.pi * α := by
      nlinarith [Real.pi_pos]
    have ha_pi : Real.pi * α < Real.pi := by nlinarith [Real.pi_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (lt_min (hlt_pi_a.trans ha_pi) hlt_pi_a)
  obtain ⟨M, hM, hbd⟩ := Complex.exists_norm_mittagLeffler_le_div_one_add_norm hα0 (β : ℂ) hr1 hr2
  exact ⟨M, hM, fun z hz ↦ hbd z ((min_le_left _ _).trans hz)⟩

/-- Real negative-axis decay bound $|E_{\alpha, \beta}(-x)| \le M / (1 + x)$ for $0 < \alpha < 2$
and $x \ge 0$. -/
theorem mittagLeffler_neg_abs_le {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (β : ℝ) :
    ∃ M > 0, ∀ x : ℝ, 0 ≤ x → |Real.mittagLeffler α β (-x)| ≤ M / (1 + x) :=
  Real.exists_abs_mittagLeffler_neg_le_div_one_add hα0 hα2 β

/-- Nonnegativity $0 \le E_{\alpha, \beta}(-x)$ for $0 < \alpha \le 1$, $\alpha \le \beta$, and
$x \ge 0$. -/
theorem mittagLeffler_alpha_neg_nonneg {α β x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hαβ : α ≤ β) (hx : 0 ≤ x) : 0 ≤ Real.mittagLeffler α β (-x) :=
  Real.mittagLeffler_neg_nonneg_of_le hα0 hα1 hαβ hx

/-- Lemma 2.3 (part 1): derivative of $\tau \mapsto E_\alpha(-a \tau^\alpha)$ on $(0, \infty)$. -/
theorem hasDerivAt_mittagLefflerOne_neg_rpow {α t a : ℝ} (hα0 : 0 < α) (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ ↦ Real.mittagLefflerOne α (-a * τ ^ α))
      (-a * t ^ (α - 1) * Real.mittagLeffler α α (-a * t ^ α)) t :=
  Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (-a) ht

/-- Lemma 2.3 (part 2): derivative of $\tau \mapsto \tau^{\alpha - 1} E_{\alpha, \alpha}(-a
\tau^\alpha)$ on $(0, \infty)$. -/
theorem hasDerivAt_rpow_mul_mittagLeffler_neg_rpow {α t a : ℝ} (hα0 : 0 < α) (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ ↦ τ ^ (α - 1) * Real.mittagLeffler α α (-a * τ ^ α))
      (t ^ (α - 2) * Real.mittagLeffler α (α - 1) (-a * t ^ α)) t := by
  simpa only [Real.prabhakar_one_gamma] using
    Real.hasDerivAt_rpow_mul_prabhakar hα0 α 1 (-a) ht

private lemma tendsto_setIntegral_Ioi_nhdsGT_zero {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioi (0 : ℝ))) :
    Tendsto (fun ε : ℝ ↦ ∫ x in Set.Ioi ε, g x) (𝓝[>] 0) (𝓝 (∫ x in Set.Ioi (0 : ℝ), g x)) := by
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := fun ε x ↦ (Set.Ioi ε).indicator g x)
    (fun x ↦ ‖g x‖) (Eventually.of_forall fun _ ↦ hg.1.indicator measurableSet_Ioi)
    (Eventually.of_forall fun ε ↦ Eventually.of_forall fun x ↦ by
      by_cases h : x ∈ Set.Ioi ε <;> simp [h]) hg.norm ?_).congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hε.le)])
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  exact tendsto_const_nhds.congr' (by
    filter_upwards [Ioo_mem_nhdsGT hx] with ε hε using
      (indicator_of_mem (hε.2 : x ∈ Set.Ioi ε) g).symm)

private lemma realLaplaceTransform_deriv {s : ℝ} {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_diff : DifferentiableOn ℝ w (Set.Ioi 0))
    (hw_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * w t) (Set.Ioi 0))
    (hdw_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * deriv w t) (Set.Ioi 0)) :
    LaplaceTransform.realLaplaceTransform (deriv w) s =
      s * LaplaceTransform.realLaplaceTransform w s - w 0 := by
  let e : ℝ → ℝ := fun t ↦ Real.exp (-s * t)
  let g : ℝ → ℝ := fun t ↦ e t * w t
  let g' : ℝ → ℝ := fun t ↦ -s * g t + e t * deriv w t
  have hg'_int : IntegrableOn g' (Set.Ioi 0) := (hw_int.const_mul (-s)).add hdw_int
  have hg_deriv : ∀ t > 0, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hd1 : HasDerivAt e (-s * e t) t :=
      ((hasDerivAt_id t).const_mul (-s)).exp.congr_deriv (by simp [e]; ring)
    have hd2 : HasDerivAt w (deriv w t) t :=
      (hw_diff.differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
    exact (hd1.mul hd2).congr_deriv (by dsimp only [g, g']; ring)
  have hg_ftc : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      ∫ t in a..b, g' t = g b - g a := fun {a b} ha hab ↦ by
    have hI : IntervalIntegrable g' volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        (hg'_int.mono_set fun _ hx ↦ ha.trans hx.1)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hg_deriv t (lt_of_lt_of_le ha (uIcc_of_le hab ▸ ht).1)) hI
  have hlim_L : ∃ L : ℝ, Tendsto g atTop (𝓝 L) := by
    refine ⟨g 1 + ∫ t in Set.Ioi (1 : ℝ), g' t, ?_⟩
    have htend := intervalIntegral_tendsto_integral_Ioi (1 : ℝ)
      (hg'_int.mono_set (Ioi_subset_Ioi zero_le_one)) tendsto_id
    refine (htend.const_add (g 1)).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    simp only [id_eq]; rw [hg_ftc zero_lt_one hR]; ring
  obtain ⟨L, hL⟩ := hlim_L
  have hL0 : L = 0 := by
    by_contra hne
    have hpos : 0 < |L| / 2 := by positivity
    obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp hL) (|L| / 2) hpos
    let R₁ : ℝ := max R₀ 1
    have hR₁ : 1 ≤ R₁ := le_max_right R₀ 1
    let M : ℝ := ∫ t in Set.Ioi (0 : ℝ), ‖g t‖
    have hM_nonneg : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
    obtain ⟨R₂, hR₂⟩ := exists_gt (R₁ + 2 * M / |L| + 1)
    have hR₁₂ : R₁ ≤ R₂ := by linarith [div_nonneg (by positivity : 0 ≤ 2 * M) (abs_nonneg L)]
    have hconst : ∫ t in R₁..R₂, |L| / 2 ≤ ∫ t in R₁..R₂, ‖g t‖ := by
      refine intervalIntegral.integral_mono_on hR₁₂ intervalIntegrable_const ?_ fun t ht ↦ ?_
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR₁₂).mpr
          (hw_int.mono_set (Ioc_subset_Ioi_self.trans
            (Ioi_subset_Ioi (zero_le_one.trans hR₁)))).norm
      · have hdist := hR₀ t ((le_max_left R₀ 1).trans ht.1)
        rw [Real.dist_eq] at hdist
        rw [Real.norm_eq_abs]
        have htri : |L| - |g t| ≤ |g t - L| := (abs_sub_abs_le_abs_sub L (g t)).trans_eq
          (abs_sub_comm L (g t))
        linarith
    have hle_M : ∫ t in R₁..R₂, ‖g t‖ ≤ M := by
      rw [intervalIntegral.integral_of_le hR₁₂]
      exact setIntegral_mono_set hw_int.norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (zero_le_one.trans hR₁))).eventuallySubset
    rw [intervalIntegral.integral_const, smul_eq_mul] at hconst
    have hcontra : (R₂ - R₁) * (|L| / 2) ≤ M := hconst.trans hle_M
    have hgt : M < (R₂ - R₁) * (|L| / 2) := by
      have : 2 * M / |L| < R₂ - R₁ := by linarith
      calc M = (2 * M / |L|) * (|L| / 2) := by field_simp [hne]
        _ < (R₂ - R₁) * (|L| / 2) := mul_lt_mul_of_pos_right this hpos
    linarith
  have htop : Tendsto g atTop (𝓝 0) := hL0 ▸ hL
  have hε_eq : ∀ ε > 0, (∫ t in Set.Ioi ε, e t * deriv w t) =
      s * (∫ t in Set.Ioi ε, g t) - g ε := fun ε hε ↦ by
    have hR : ∀ R, ε ≤ R → (∫ t in ε..R, e t * deriv w t) =
        s * (∫ t in ε..R, g t) + g R - g ε := fun R hεR ↦ by
      have hI : ∀ {k : ℝ → ℝ}, IntegrableOn k (Set.Ioi 0) → IntervalIntegrable k volume ε R :=
        fun hk ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hεR).mpr
          (hk.mono_set fun _ hx ↦ hε.trans hx.1)
      have h1 := hg_ftc hε hεR
      rw [intervalIntegral.integral_add ((hI hw_int).const_mul (-s)) (hI hdw_int),
        intervalIntegral.integral_const_mul] at h1
      linear_combination h1
    simpa only [add_zero] using tendsto_nhds_unique
      ((intervalIntegral_tendsto_integral_Ioi ε (hdw_int.mono_set (Ioi_subset_Ioi hε.le))
        tendsto_id).congr'
          (by filter_upwards [eventually_ge_atTop ε] with R hR_ge using hR R hR_ge))
      ((((intervalIntegral_tendsto_integral_Ioi ε (hw_int.mono_set (Ioi_subset_Ioi hε.le))
        tendsto_id).const_mul s).add htop).sub (tendsto_const_nhds (x := g ε)))
  have hw0 : Tendsto w (𝓝[>] 0) (𝓝 (w 0)) :=
    (hw_cont 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have he0 : Tendsto e (𝓝[>] 0) (𝓝 1) := by
    simpa [e] using ((by fun_prop : Continuous e).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  rw [LaplaceTransform.realLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def]
  simpa only [one_mul] using tendsto_nhds_unique
    ((tendsto_setIntegral_Ioi_nhdsGT_zero hdw_int).congr'
      (by filter_upwards [self_mem_nhdsWithin] with ε hε using hε_eq ε hε))
    (((tendsto_setIntegral_Ioi_nhdsGT_zero hw_int).const_mul s).sub (he0.mul hw0))

/-- Lemma 2.4: Laplace transform of the Caputo fractional derivative of order $\alpha \in (0, 1)$,
$\mathcal{L}_{\mathbb{R}}\{D_t^\alpha w\}(s) =
s^\alpha \mathcal{L}_{\mathbb{R}}\{w\}(s) - s^{\alpha - 1} w(0)$. -/
theorem realLaplaceTransform_caputoDeriv {α s : ℝ} {w : ℝ → ℝ} (_hα0 : 0 < α) (hα1 : α < 1)
    (hs : 0 < s) (hw_cont : ContinuousOn w (Set.Ici 0))
    (hw_diff : DifferentiableOn ℝ w (Set.Ioi 0))
    (hw_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * w t) (Set.Ioi 0))
    (hdw_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * deriv w t) (Set.Ioi 0)) :
    LaplaceTransform.realLaplaceTransform (MeasureTheory.caputoDeriv α 0 w) s =
      s ^ α * LaplaceTransform.realLaplaceTransform w s - s ^ (α - 1) * w 0 := by
  have hcap : MeasureTheory.caputoDeriv α 0 w =
      MeasureTheory.prabhakarIntegral 1 (1 - α) 0 0 0 (deriv w) := by
    ext t
    rw [MeasureTheory.caputoDeriv_def, MeasureTheory.prabhakarIntegral_zero_gamma]
  rw [hcap, LaplaceTransform.realLaplaceTransform_prabhakarIntegral one_pos (sub_pos.mpr hα1) hs
      (by simpa using hs) hdw_int,
    realLaplaceTransform_deriv hw_cont hw_diff hw_int hdw_int]
  simp only [zero_mul, sub_zero, neg_zero, Real.rpow_zero, mul_one, neg_sub]
  have hs_pow : s ^ (α - 1) * s = s ^ α := by
    rw [← Real.rpow_add_one hs.ne' (α - 1), sub_add_cancel]
  calc s ^ (α - 1) * (s * LaplaceTransform.realLaplaceTransform w s - w 0)
      = (s ^ (α - 1) * s) * LaplaceTransform.realLaplaceTransform w s - s ^ (α - 1) * w 0 := by
        ring
    _ = s ^ α * LaplaceTransform.realLaplaceTransform w s - s ^ (α - 1) * w 0 := by
        rw [hs_pow]

/-! ### Lemma 3.1: Weighted Exponential-Beta Decay Limit -/

private lemma exp_neg_le_factorial_mul_rpow_neg {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    Real.exp (-x) ≤ ((Nat.floor p + 1).factorial : ℝ) * x ^ (-p) := by
  let k : ℕ := Nat.floor p + 1
  have hk_ge : p ≤ (k : ℝ) := by dsimp only [k]; push_cast; exact (Nat.lt_floor_add_one p).le
  have hk_pos : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hx_pow_le : x ^ p ≤ (k.factorial : ℝ) * Real.exp x := by
    rcases le_or_gt x 1 with hx1 | hx1
    · calc x ^ p ≤ 1 := Real.rpow_le_one hx.le hx1 hp.le
        _ ≤ 1 * 1 := one_mul 1 |>.ge
        _ ≤ (k.factorial : ℝ) * Real.exp x := mul_le_mul hk_pos (Real.one_le_exp hx.le)
            zero_le_one (by positivity)
    · have hexp_k : x ^ k / (k.factorial : ℝ) ≤ Real.exp x :=
        Real.pow_div_factorial_le_exp x hx.le k
      have hxk : x ^ k ≤ (k.factorial : ℝ) * Real.exp x := by
        rwa [div_le_iff₀ (by positivity), mul_comm] at hexp_k
      calc x ^ p ≤ x ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hk_ge
        _ = x ^ k := Real.rpow_natCast x k
        _ ≤ (k.factorial : ℝ) * Real.exp x := hxk
  rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, Real.exp_neg, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos x) (Real.rpow_pos_of_pos hx p)]
  linarith

private lemma weighted_beta_integrand_bound {h m n T : ℝ} (hh : 0 < h) (hm : -1 < m) (hn : -1 < n)
    (hT : 0 < T) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧ ∀ μ > 0, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      0 ≤ t ^ h * ∫ s in (0 : ℝ)..1, s ^ m * (1 - s) ^ n * Real.exp (-μ * t * (1 - s)) ∧
      t ^ h * ∫ s in (0 : ℝ)..1, s ^ m * (1 - s) ^ n * Real.exp (-μ * t * (1 - s)) ≤
        C * μ ^ (-p) := by
  let p : ℝ := min h (n + 1) / 2
  have hp_pos : 0 < p := div_pos (lt_min hh (by linarith)) two_pos
  have hp_h : p < h := by
    dsimp only [p]
    linarith [min_le_left h (n + 1)]
  have hp_n : p < n + 1 := by
    dsimp only [p]
    linarith [min_le_right h (n + 1)]
  let k : ℕ := Nat.floor p + 1
  let B : ℝ := ProbabilityTheory.beta (m + 1) (n - p + 1)
  have hB_pos : 0 < B := ProbabilityTheory.beta_pos (by linarith) (by linarith)
  let C : ℝ := (k.factorial : ℝ) * T ^ (h - p) * B
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨p, C, hp_pos, hC_pos, fun μ hμ t ht ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  have htT : t ≤ T := ht.2
  have hI_beta_left : IntervalIntegrable (fun s : ℝ ↦ s ^ m * (1 - s) ^ n) volume 0 1 := by
    simpa only [add_sub_cancel_right] using
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := m + 1) (b := n + 1)
        (by linarith) (by linarith) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hI_lhs : IntervalIntegrable
      (fun s : ℝ ↦ s ^ m * (1 - s) ^ n * Real.exp (-μ * t * (1 - s))) volume 0 1 :=
    hI_beta_left.mul_continuousOn (by fun_prop)
  have hI_beta_right : IntervalIntegrable (fun s : ℝ ↦ s ^ m * (1 - s) ^ (n - p)) volume 0 1 := by
    simpa only [add_sub_cancel_right] using
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := m + 1) (b := n - p + 1)
        (by linarith) (by linarith) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hnonneg_int :
      0 ≤ ∫ s in (0 : ℝ)..1, s ^ m * (1 - s) ^ n * Real.exp (-μ * t * (1 - s)) := by
    refine intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ ?_
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.1 _)
      (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)) (Real.exp_pos _).le
  refine ⟨mul_nonneg (Real.rpow_nonneg ht0.le h) hnonneg_int, ?_⟩
  have hIO_lhs : IntegrableOn
      (fun s : ℝ ↦ s ^ m * (1 - s) ^ n * Real.exp (-μ * t * (1 - s))) (Set.Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hI_lhs
  have hIO_rhs : IntegrableOn
      (fun s : ℝ ↦ ((k.factorial : ℝ) * μ ^ (-p) * t ^ (-p)) * (s ^ m * (1 - s) ^ (n - p)))
      (Set.Ioo 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hI_beta_right).const_mul _
  have hmono_Ioo :
      (∫ s in Set.Ioo (0 : ℝ) 1, s ^ m * (1 - s) ^ n * Real.exp (-μ * t * (1 - s))) ≤
        ∫ s in Set.Ioo (0 : ℝ) 1,
          ((k.factorial : ℝ) * μ ^ (-p) * t ^ (-p)) * (s ^ m * (1 - s) ^ (n - p)) := by
    refine setIntegral_mono_on hIO_lhs hIO_rhs measurableSet_Ioo fun s hs ↦ ?_
    have hs0 : 0 < s := hs.1
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hx : 0 < μ * t * (1 - s) := by positivity
    have hexp := exp_neg_le_factorial_mul_rpow_neg hp_pos hx
    rw [show -μ * t * (1 - s) = -(μ * t * (1 - s)) by ring]
    have hpow : (μ * t * (1 - s)) ^ (-p) = μ ^ (-p) * t ^ (-p) * (1 - s) ^ (-p) := by
      rw [Real.mul_rpow (mul_nonneg hμ.le ht0.le) h1s.le, Real.mul_rpow hμ.le ht0.le]
    have hn_p : (1 - s) ^ n * (1 - s) ^ (-p) = (1 - s) ^ (n - p) := by
      rw [← Real.rpow_add h1s, ← sub_eq_add_neg]
    calc s ^ m * (1 - s) ^ n * Real.exp (-(μ * t * (1 - s)))
        ≤ s ^ m * (1 - s) ^ n * ((k.factorial : ℝ) * (μ * t * (1 - s)) ^ (-p)) := by
          gcongr
      _ = ((k.factorial : ℝ) * μ ^ (-p) * t ^ (-p)) * (s ^ m * (1 - s) ^ n * (1 - s) ^ (-p)) := by
          rw [hpow]; ring
      _ = ((k.factorial : ℝ) * μ ^ (-p) * t ^ (-p)) * (s ^ m * (1 - s) ^ (n - p)) := by
          rw [mul_assoc (s ^ m), hn_p]
  have hL_eq : (∫ s in (0 : ℝ)..1, s ^ m * (1 - s) ^ n * Real.exp (-μ * t * (1 - s))) =
      ∫ s in Set.Ioo (0 : ℝ) 1, s ^ m * (1 - s) ^ n * Real.exp (-μ * t * (1 - s)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hR_eq : (∫ s in Set.Ioo (0 : ℝ) 1,
        ((k.factorial : ℝ) * μ ^ (-p) * t ^ (-p)) * (s ^ m * (1 - s) ^ (n - p))) =
      ((k.factorial : ℝ) * μ ^ (-p) * t ^ (-p)) * B := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    congr 1
    simpa only [add_sub_cancel_right] using
      TauCeti.integral_rpow_mul_one_sub_rpow (a := m + 1) (b := n - p + 1)
        (by linarith) (by linarith)
  rw [hL_eq]
  calc t ^ h * ∫ s in Set.Ioo (0 : ℝ) 1, s ^ m * (1 - s) ^ n * Real.exp (-μ * t * (1 - s))
      ≤ t ^ h * (((k.factorial : ℝ) * μ ^ (-p) * t ^ (-p)) * B) :=
        mul_le_mul_of_nonneg_left (hmono_Ioo.trans_eq hR_eq) (Real.rpow_nonneg ht0.le h)
    _ = (k.factorial : ℝ) * (t ^ h * t ^ (-p)) * B * μ ^ (-p) := by ring
    _ = (k.factorial : ℝ) * t ^ (h - p) * B * μ ^ (-p) := by
        rw [← Real.rpow_add ht0, ← sub_eq_add_neg]
    _ ≤ C * μ ^ (-p) := by
        have htp : t ^ (h - p) ≤ T ^ (h - p) := Real.rpow_le_rpow ht0.le htT (by linarith)
        dsimp only [C]
        gcongr

/-- Lemma 3.1 (uniform supremum form): for $h, T > 0$ and $m, n > -1$,
$\lim_{\mu \to \infty} \sup_{t \in (0, T]} t^h \int_0^1 s^m (1 - s)^n e^{-\mu t (1 - s)} \, ds
= 0$. -/
theorem weighted_beta_decay_uniform {h m n T : ℝ} (hh : 0 < h) (hm : -1 < m) (hn : -1 < n)
    (hT : 0 < T) :
    Filter.Tendsto (fun μ : ℝ ↦
      ⨆ t ∈ Set.Ioc (0 : ℝ) T,
        t ^ h * ∫ s in (0 : ℝ)..1, s ^ m * (1 - s) ^ n * Real.exp (-μ * t * (1 - s)))
      Filter.atTop (nhds 0) := by
  obtain ⟨p, C, hp, hC, hbd⟩ := weighted_beta_integrand_bound hh hm hn hT
  let F : ℝ → ℝ → ℝ := fun μ t ↦
    t ^ h * ∫ s in (0 : ℝ)..1, s ^ m * (1 - s) ^ n * Real.exp (-μ * t * (1 - s))
  have hlim : Tendsto (fun μ : ℝ ↦ C * μ ^ (-p)) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hp).const_mul C
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
    have hT_mem : T ∈ Set.Ioc (0 : ℝ) T := ⟨hT, le_rfl⟩
    have hbdd : BddAbove (Set.range fun t : ℝ ↦ ⨆ (_ : t ∈ Set.Ioc (0 : ℝ) T), F μ t) := by
      refine ⟨C * μ ^ (-p), ?_⟩
      rintro _ ⟨t, rfl⟩
      exact Real.iSup_le (fun ht ↦ (hbd μ hμ t ht).2)
        (mul_nonneg hC.le (Real.rpow_nonneg hμ.le _))
    have hle_T : F μ T ≤ ⨆ (_ : T ∈ Set.Ioc (0 : ℝ) T), F μ T := by simp [hT_mem]
    exact (hbd μ hμ T hT_mem).1.trans (hle_T.trans (le_ciSup hbdd T))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
    refine Real.iSup_le (fun t ↦ Real.iSup_le (fun ht ↦ (hbd μ hμ t ht).2)
      (mul_nonneg hC.le (Real.rpow_nonneg hμ.le _)))
      (mul_nonneg hC.le (Real.rpow_nonneg hμ.le _))

/-- Lemma 3.1 (pointwise uniform $\varepsilon$–$\mu_0$ form). -/
theorem weighted_beta_decay_pointwise {h m n T : ℝ} (hh : 0 < h) (hm : -1 < m) (hn : -1 < n)
    (hT : 0 < T) :
    ∀ ε > 0, ∃ μ₀ > 0, ∀ μ ≥ μ₀, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      t ^ h * ∫ s in (0 : ℝ)..1, s ^ m * (1 - s) ^ n * Real.exp (-μ * t * (1 - s)) < ε := by
  intro ε hε
  obtain ⟨p, C, hp, hC, hbd⟩ := weighted_beta_integrand_bound hh hm hn hT
  have hlim : Tendsto (fun μ : ℝ ↦ C * μ ^ (-p)) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hp).const_mul C
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨max M 1, by positivity, fun μ hμ t ht ↦ ?_⟩
  have hμ_pos : 0 < μ := by linarith [le_max_right M 1]
  have hdist := hM μ ((le_max_left M 1).trans hμ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hμ_pos.le _))]
    at hdist
  exact (hbd μ hμ_pos t ht).2.trans_lt hdist

/-- Lemma 3.1 (`Weighted_Limit`, paper wrapper including $-1 < m + n$). -/
theorem lemma3_1_weighted_limit {h m n T : ℝ} (hh : 0 < h) (hm : -1 < m) (hn : -1 < n)
    (_hmn : -1 < m + n) (hT : 0 < T) :
    Filter.Tendsto (fun μ : ℝ ↦
      ⨆ t ∈ Set.Ioc (0 : ℝ) T,
        t ^ h * ∫ s in (0 : ℝ)..1, s ^ m * (1 - s) ^ n * Real.exp (-μ * t * (1 - s)))
      Filter.atTop (nhds 0) :=
  weighted_beta_decay_uniform hh hm hn hT

/-! ### Lemma 5.4: Fractional Grönwall Inequality in L^∞(0, T] -/

/-- Lemma 5.4 (Fractional Grönwall inequality): if $w \in L^\infty(0, T]$ satisfies
$w(t) \le m + n \int_0^t (t - \tau)^{\alpha - 1} w(\tau) \, d\tau$ for all $t \in (0, T]$ with
$0 < \alpha < 1$ and $m, n, T > 0$, then $w(t) \le m E_\alpha(n \Gamma(\alpha) t^\alpha)$ for all
$t \in (0, T]$. -/
theorem fractional_gronwall_linfty {α m n T : ℝ} {w : ℝ → ℝ} (hα0 : 0 < α) (_hα1 : α < 1)
    (hm : 0 < m) (hn : 0 < n) (hT : 0 < T)
    (hw_mem : MeasureTheory.MemLp w ∞ (MeasureTheory.volume.restrict (Set.Ioc 0 T)))
    (hineq : ∀ t ∈ Set.Ioc 0 T,
      w t ≤ m + n * ∫ tau in (0 : ℝ)..t, (t - tau) ^ (α - 1) * w tau) :
    ∀ t ∈ Set.Ioc 0 T, w t ≤ m * Real.mittagLeffler α 1 (n * Real.Gamma α * t ^ α) := by
  let u : ℝ → ℝ := fun s ↦ max (w s) 0
  have hfin : (volume.restrict (Set.Ioc (0 : ℝ) T)) Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact measure_Ioc_lt_top
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) := ⟨hfin⟩
  have hw_int : IntegrableOn w (Set.Ioc 0 T) := hw_mem.integrable le_top
  have hu_int : IntervalIntegrable u volume 0 T := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr ?_
    have hmeas : AEStronglyMeasurable u (volume.restrict (Set.Ioc 0 T)) :=
      hw_mem.aestronglyMeasurable.sup aestronglyMeasurable_const
    refine MeasureTheory.Integrable.mono hw_int hmeas (Eventually.of_forall fun s ↦ ?_)
    dsimp only [u]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hw_ess : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T), ‖w s‖ ≤ (eLpNorm w ∞
      (volume.restrict (Set.Ioc 0 T))).toReal := by
    have hne : eLpNorm w ∞ (volume.restrict (Set.Ioc 0 T)) ≠ ⊤ := hw_mem.eLpNorm_lt_top.ne
    filter_upwards [ae_le_eLpNormEssSup (f := w)
      (μ := volume.restrict (Set.Ioc 0 T))] with s hs
    rw [← eLpNorm_exponent_top hw_mem.aestronglyMeasurable] at hs
    rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs] at hs
    exact (ENNReal.ofReal_le_iff_le_toReal hne).mp hs
  let M : ℝ := (eLpNorm w ∞ (volume.restrict (Set.Ioc 0 T))).toReal
  have hkern_int : ∀ r ∈ Set.Ioc (0 : ℝ) T,
      IntervalIntegrable (fun tau ↦ (r - tau) ^ (α - 1) * w tau) volume 0 r ∧
      IntervalIntegrable (fun tau ↦ (r - tau) ^ (α - 1) * u tau) volume 0 r := by
    intro r hr
    have hr_pos : 0 < r := hr.1
    have hker : IntervalIntegrable (fun tau ↦ (r - tau) ^ (α - 1)) volume 0 r := by
      have hk := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
        (p := 0) (q := r) (α := 0) (β := α - 1) (by norm_num) (by linarith)
      refine hk.congr fun tau htau ↦ ?_
      rw [uIoc_of_le hr_pos.le] at htau
      rw [sub_zero, abs_of_pos htau.1, Real.rpow_zero, one_mul,
        abs_of_nonpos (sub_nonpos.mpr htau.2), neg_sub]
    have hker_Ioc : IntegrableOn (fun tau ↦ M * ‖(r - tau) ^ (α - 1)‖) (Set.Ioc 0 r) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr_pos.le).mp hker).norm.const_mul M
    have hw_sub_ess : ∀ᵐ tau ∂volume.restrict (Set.Ioc 0 r), ‖w tau‖ ≤ M :=
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hr.2) hw_ess
    have hw_meas_r : AEStronglyMeasurable w (volume.restrict (Set.Ioc 0 r)) :=
      hw_mem.aestronglyMeasurable.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hr.2)
        le_rfl)
    have hker_meas : AEStronglyMeasurable (fun tau ↦ (r - tau) ^ (α - 1))
        (volume.restrict (Set.Ioc 0 r)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr_pos.le).mp hker).1
    have hprod_w : IntervalIntegrable (fun tau ↦ (r - tau) ^ (α - 1) * w tau) volume 0 r := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr_pos.le]
      refine hker_Ioc.mono' (hker_meas.mul hw_meas_r) ?_
      filter_upwards [hw_sub_ess] with tau htau
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right htau (norm_nonneg _)
    have hprod_u : IntervalIntegrable (fun tau ↦ (r - tau) ^ (α - 1) * u tau) volume 0 r := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr_pos.le]
      refine MeasureTheory.Integrable.mono
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr_pos.le).mp hprod_w)
        (hker_meas.mul (hw_meas_r.sup aestronglyMeasurable_const))
        (Eventually.of_forall fun tau ↦ ?_)
      dsimp only [u]
      rw [norm_mul, norm_mul, Real.norm_eq_abs (max (w tau) 0), Real.norm_eq_abs (w tau),
        abs_of_nonneg (le_max_right (w tau) 0)]
      exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (norm_nonneg _)
    exact ⟨hprod_w, hprod_u⟩
  have hstep : ∀ r ∈ Set.Ioc (0 : ℝ) T,
      u r ≤ m * r ^ ((1 : ℝ) - 1) + n * ∫ tau in (0 : ℝ)..r, (r - tau) ^ (α - 1) * u tau := by
    intro r hr
    have h1 : m * r ^ ((1 : ℝ) - 1) = m := by simp
    rw [h1]
    have hint_nn : 0 ≤ ∫ tau in (0 : ℝ)..r, (r - tau) ^ (α - 1) * u tau :=
      intervalIntegral.integral_nonneg hr.1.le fun tau htau ↦
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr htau.2) _) (le_max_right _ _)
    have hint_le : ∫ tau in (0 : ℝ)..r, (r - tau) ^ (α - 1) * w tau ≤
        ∫ tau in (0 : ℝ)..r, (r - tau) ^ (α - 1) * u tau :=
      intervalIntegral.integral_mono_on hr.1.le (hkern_int r hr).1 (hkern_int r hr).2
        fun tau htau ↦ mul_le_mul_of_nonneg_left (le_max_left _ _)
          (Real.rpow_nonneg (sub_nonneg.mpr htau.2) _)
    exact max_le ((hineq r hr).trans (by gcongr)) (by positivity)
  intro t ht
  have hgron := MeasureTheory.fractional_gronwall_rpow_mittagLeffler hα0 one_pos hm.le
    (fun s _ ↦ le_max_right _ _) hu_int (fun _ _ ↦ hn.le) monotoneOn_const hstep ht le_rfl
  simp only [Real.Gamma_one, mul_one, sub_self, Real.rpow_zero] at hgron
  exact (le_max_left (w t) 0).trans hgron

end Papers.arxiv_2108_07681
