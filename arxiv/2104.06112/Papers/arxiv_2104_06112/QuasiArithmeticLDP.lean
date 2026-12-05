module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Bahadur efficiency of the maximum likelihood estimator and one-step estimator for
   quasi-arithmetic means of the Cauchy distribution", arXiv:2104.06112 (v2),
   https://arxiv.org/abs/2104.06112, DOI: https://doi.org/10.1007/s10463-021-00818-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.MultivariateCramer
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2104_06112.BenchmarkGenerators
public import TauCeti.Probability.LargeDeviations.Contraction
public import TauCeti.Probability.Moments.SubExponential

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Complex.Conformal.Biholomorph
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Sub-Gaussian Tail Bounds and Large Deviations for Cauchy Quasi-Arithmetic Means

This module formalizes Section 2 (Theorems 2.1 and 2.2) and Section 6.1 (lines 468–485) of
`arXiv:2104.06112v2` under standard Lean axioms:

* **Theorem 2.1 (`quasiArithEstimator_subgaussian_tail`)**: Uniform sub-Gaussian quadratic tail
  bound `P(‖Y_n - θ‖ > ε) ≤ c₁ exp(-c₂ n ε²)` for `n ≥ 2` and `ε ∈ (0, Im θ)` under
  `IsQuasiArithmeticGenerator α U f` and `HasExpMoment θ f`.
* **Sample-mean LDP (`hasLDP_sampleGenMean`) and Legendre rate (`quasiArithSampleRate`,
  `quasiArithRate`)**: Multivariate Cramér LDP on `ℂ` with explicit Legendre supremum formula.
* **Repaired Theorem 2.2 on `ℍ` (`hasLDP_quasiArithEstimator_uhp`,
  `isGoodRateFunction_quasiArithRate_uhp`)**: Full `ℍ`-valued large deviation principle and good
  rate function whenever `quasiArithSampleRate θ f` is `∞` outside `f(ℍ)`, together with the
  general outward-normal dominated-convergence criterion
  `quasiArithSampleRate_eq_top_of_supporting_halfspace`.

## Main declarations

* `Papers.«arxiv-2104.06112».quasiArithEstimator_subgaussian_tail`
* `Papers.«arxiv-2104.06112».quasiArithSampleRate`
* `Papers.«arxiv-2104.06112».quasiArithRate`
* `Papers.«arxiv-2104.06112».hasLDP_sampleGenMean`
* `Papers.«arxiv-2104.06112».isGoodRateFunction_quasiArithRate_uhp`
* `Papers.«arxiv-2104.06112».hasLDP_quasiArithEstimator_uhp`
* `Papers.«arxiv-2104.06112».quasiArithSampleRate_eq_top_of_supporting_halfspace`

## Source correspondence

* Section 2 (`2-LDP-GM-revision.tex`, lines 157–176) & Section 6.1 (lines 468–485):
  `quasiArithEstimator_subgaussian_tail` (`\label{LDP-chernoff}`), `quasiArithSampleRate`,
  `quasiArithRate`, `hasLDP_quasiArithEstimator_uhp`.

## Formalization notes

* Formalizes the mathematically repaired Theorem 2.2 on `ℍ`; see `QuasiArithmeticErrata.lean` and
  `README.md#formalization-notes` for unconditional benchmark LDPs and compiling counterexamples to
  the printed
  expectation-variable typo on line 173 (Erratum 1a) and boundary-generator non-compactness on `ℍ`
  at line 175 (Erratum 1b) in `arXiv:2104.06112v2`.
-/

public section

namespace Papers.arxiv_2104_06112

open MeasureTheory ProbabilityTheory Complex UpperHalfPlane Filter Topology Set
open TauCeti.Probability
open scoped ENNReal NNReal Real InnerProductSpace

/-! ### 1. Sub-exponential MGF lemma and Theorem 2.1 (`quasiArithEstimator_subgaussian_tail`) -/

private theorem exp_le_one_add_add_sq_mul_exp_abs (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 * Real.exp |u| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (u : ℂ) 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Complex.norm_real,
    Real.norm_eq_abs] at h
  rw [show (1 : ℂ) + (u : ℂ) = ((1 + u : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  linarith [(le_abs_self (Real.exp u - (1 + u))).trans h]

private theorem hasSubexponentialMGF_of_dom_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {lam M₀ : ℝ} (hlam : 0 < lam)
    (hM₀ : 0 ≤ M₀) (hint_Y : Integrable Y P) (hmean : P[Y] = 0)
    (hint_exp : Integrable (fun ω ↦ Real.exp (lam * |Y ω|)) P)
    (hM_le : P[fun ω ↦ Real.exp (lam * |Y ω|)] ≤ M₀) :
    HasSubexponentialMGF Y (max (4 / lam) (4 * Real.sqrt M₀ / lam)) P := by
  let K : ℝ := max (4 / lam) (4 * Real.sqrt M₀ / lam)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity : 0 < 4 / lam) (le_max_left _ _)
  have hY_meas : AEStronglyMeasurable Y P := hint_Y.aestronglyMeasurable
  have hint_t : ∀ t : ℝ, |t| ≤ K⁻¹ → Integrable (fun ω ↦ Real.exp (t * Y ω)) P := fun t ht ↦ by
    have ht_le : |t| ≤ lam / 4 :=
      ht.trans ((inv_anti₀ (by positivity) (le_max_left _ _)).trans_eq (by field_simp [hlam.ne']))
    refine hint_exp.mono'
      (Real.continuous_exp.measurable.comp_aemeasurable (hY_meas.aemeasurable.const_mul t)
        ).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ((le_abs_self (t * Y ω)).trans ?_)
    rw [abs_mul]; nlinarith [abs_nonneg (Y ω)]
  refine ⟨hK_pos, hint_Y, fun t ht ↦ by simpa [hmean] using hint_t t ht, fun t ht ↦ ?_⟩
  simp only [hmean, sub_zero, mgf]
  have ht_le : |t| ≤ lam / 4 :=
    ht.trans ((inv_anti₀ (by positivity) (le_max_left _ _)).trans_eq (by field_simp [hlam.ne']))
  have hquad_dom : ∀ ω : Ω,
      (t * Y ω) ^ 2 * Real.exp |t * Y ω| ≤ (8 * t ^ 2 / lam ^ 2) * Real.exp (lam * |Y ω|) := by
    intro ω
    have hsq_exp : (lam / 2 * |Y ω|) ^ 2 / 2 ≤ Real.exp (lam / 2 * |Y ω|) :=
      (le_trans (by linarith [mul_nonneg (by positivity : 0 ≤ lam / 2) (abs_nonneg (Y ω))])
        (Real.quadratic_le_exp_of_nonneg (by positivity)))
    have h1 : Y ω ^ 2 ≤ (8 / lam ^ 2) * Real.exp (lam / 2 * |Y ω|) := by
      rw [mul_pow, sq_abs] at hsq_exp
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hlam)]; nlinarith
    have h2 : Real.exp |t * Y ω| ≤ Real.exp (lam / 2 * |Y ω|) := by
      rw [abs_mul]; exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (Y ω)])
    calc (t * Y ω) ^ 2 * Real.exp |t * Y ω|
      _ = t ^ 2 * (Y ω ^ 2 * Real.exp |t * Y ω|) := by ring
      _ ≤ t ^ 2 * ((8 / lam ^ 2 * Real.exp (lam / 2 * |Y ω|)) * Real.exp (lam / 2 * |Y ω|)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)) (sq_nonneg t)
      _ = (8 * t ^ 2 / lam ^ 2) * (Real.exp (lam / 2 * |Y ω|) * Real.exp (lam / 2 * |Y ω|)) := by
          ring
      _ = (8 * t ^ 2 / lam ^ 2) * Real.exp (lam * |Y ω|) := by
          rw [← Real.exp_add]; congr 2; ring
  have hint_quad : Integrable (fun ω ↦ (t * Y ω) ^ 2 * Real.exp |t * Y ω|) P :=
    (hint_exp.const_mul (8 * t ^ 2 / lam ^ 2)).mono'
      (((hY_meas.const_mul t).pow 2).mul
        (Real.continuous_exp.measurable.comp_aemeasurable
          (hY_meas.const_mul t).norm.aemeasurable).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hquad_dom ω)
  have hint_1t : Integrable (fun ω ↦ 1 + t * Y ω) P :=
    (integrable_const (1 : ℝ)).add (hint_Y.const_mul t)
  have hle_int : (∫ ω, Real.exp (t * Y ω) ∂P) ≤
      ∫ ω, (1 + t * Y ω) + (t * Y ω) ^ 2 * Real.exp |t * Y ω| ∂P :=
    integral_mono_ae (hint_t t ht) (hint_1t.add hint_quad)
      (ae_of_all _ fun ω ↦ exp_le_one_add_add_sq_mul_exp_abs (t * Y ω))
  rw [integral_add hint_1t hint_quad,
    integral_add (integrable_const (1 : ℝ)) (hint_Y.const_mul t), integral_const, probReal_univ,
    smul_eq_mul, mul_one, integral_const_mul, hmean, mul_zero, add_zero] at hle_int
  have hquad_int : (∫ ω, (t * Y ω) ^ 2 * Real.exp |t * Y ω| ∂P) ≤ K ^ 2 * t ^ 2 := by
    have hmono := integral_mono_ae hint_quad (hint_exp.const_mul (8 * t ^ 2 / lam ^ 2))
      (ae_of_all _ hquad_dom)
    rw [integral_const_mul] at hmono
    have hK_sq : 16 * M₀ / lam ^ 2 ≤ K ^ 2 := by
      have hsq := mul_self_le_mul_self (by positivity) (le_max_right (4 / lam)
        (4 * Real.sqrt M₀ / lam))
      rwa [← sq, ← sq, div_pow, mul_pow, Real.sq_sqrt hM₀,
        show (4 : ℝ) ^ 2 = 16 by norm_num] at hsq
    have h8_le_16 : (8 * t ^ 2 / lam ^ 2) * P[fun ω ↦ Real.exp (lam * |Y ω|)] ≤
        (16 * M₀ / lam ^ 2) * t ^ 2 := by
      have hpos : 0 < lam ^ 2 := sq_pos_of_pos hlam
      have h1 := mul_le_mul_of_nonneg_left hM_le (show 0 ≤ 8 * t ^ 2 / lam ^ 2 by positivity)
      refine h1.trans ?_
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpos]
      nlinarith [sq_nonneg t]
    exact hmono.trans (h8_le_16.trans (mul_le_mul_of_nonneg_right hK_sq (sq_nonneg t)))
  exact (hle_int.trans (add_le_add_right hquad_int 1)).trans
    (by linarith [Real.add_one_le_exp (K ^ 2 * t ^ 2)])

private theorem exists_global_inv_lipschitz_lower {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ) :
    ∃ c₃ > 0, ∀ ε ∈ Ioo 0 θ.im, ∀ w ∈ f '' closedUHPSlit α,
      ε < ‖genInv U f w - (θ : ℂ)‖ → c₃ * ε < ‖w - f (θ : ℂ)‖ := by
  have hθU : (θ : ℂ) ∈ U := hf.coe_mem_domain θ
  have hd_pos : 0 < ‖deriv f (θ : ℂ)‖ := norm_pos_iff.mpr (hf.deriv_ne_zero hθU)
  have hlim := Metric.tendsto_nhds.mp
    (hf.hasDerivAt_genInv hθU).hasFDerivAt.isLittleO.tendsto_div_nhds_zero
    ((1 / 2 : ℝ) * ‖deriv f (θ : ℂ)‖⁻¹) (by positivity)
  rcases Metric.eventually_nhds_iff.mp hlim with ⟨δ₁, hδ₁, hball⟩
  let c₃ : ℝ := min (‖deriv f (θ : ℂ)‖ / 4) (δ₁ / (2 * θ.im))
  have hc₃ : 0 < c₃ := lt_min (by positivity) (div_pos hδ₁ (mul_pos two_pos θ.im_pos))
  refine ⟨c₃, hc₃, fun ε hε w _ hgt ↦ ?_⟩
  by_cases hw_ball : ‖w - f (θ : ℂ)‖ < δ₁
  · rcases eq_or_ne w (f (θ : ℂ)) with rfl | hw_ne
    · rw [genInv_apply_image hf.injOn hθU, sub_self, norm_zero] at hgt; linarith [hε.1]
    · have hw_pos : 0 < ‖w - f (θ : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne)
      have hsmall := hball (y := w) (by simpa [dist_eq_norm] using hw_ball)
      rw [dist_zero_right, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
        genInv_apply_image hf.injOn hθU, norm_div] at hsmall
      have hrem : ‖genInv U f w - (θ : ℂ) - (w - f (θ : ℂ)) * (deriv f (θ : ℂ))⁻¹‖ ≤
          (1 / 2 : ℝ) * ‖deriv f (θ : ℂ)‖⁻¹ * ‖w - f (θ : ℂ)‖ :=
        ((div_lt_iff₀ hw_pos).mp hsmall).le
      have htri := norm_add_le
        (genInv U f w - (θ : ℂ) - (w - f (θ : ℂ)) * (deriv f (θ : ℂ))⁻¹)
        ((w - f (θ : ℂ)) * (deriv f (θ : ℂ))⁻¹)
      rw [sub_add_cancel, norm_mul, norm_inv] at htri
      have hle_inv : ‖genInv U f w - (θ : ℂ)‖ ≤
          (3 / 2 : ℝ) * ‖deriv f (θ : ℂ)‖⁻¹ * ‖w - f (θ : ℂ)‖ := by linarith
      have hlt' : ‖deriv f (θ : ℂ)‖ * ε < (3 / 2 : ℝ) * ‖w - f (θ : ℂ)‖ :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_left hgt hd_pos)
          ((mul_le_mul_of_nonneg_left hle_inv hd_pos.le).trans_eq (by field_simp [hd_pos.ne']))
      have hc₃_le : c₃ ≤ ‖deriv f (θ : ℂ)‖ / 4 := min_le_left _ _
      nlinarith [hε.1]
  · push Not at hw_ball
    have hc₃_le : c₃ ≤ δ₁ / (2 * θ.im) := min_le_right _ _
    have h1 : c₃ * ε ≤ (δ₁ / (2 * θ.im)) * ε := mul_le_mul_of_nonneg_right hc₃_le hε.1.le
    have h2 : (δ₁ / (2 * θ.im)) * ε < δ₁ / 2 :=
      (mul_lt_mul_of_pos_left hε.2 (div_pos hδ₁ (mul_pos two_pos θ.im_pos))).trans_eq
        (by field_simp [θ.im_pos.ne'])
    linarith

/-- **Theorem 2.1 (`\label{LDP-chernoff}`, lines 157–163, 468–485)**: for any quasi-arithmetic
generator `f` satisfying `HasExpMoment θ f`, the quasi-arithmetic mean estimator `Y_n`
concentrates around `θ` at a uniform sub-Gaussian quadratic exponential rate over `n ≥ 2` and
`ε ∈ (0, Im θ)`. -/
theorem quasiArithEstimator_subgaussian_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) {θ : ℍ} (hexp : HasExpMoment θ f)
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ 2, ∀ ε ∈ Ioo 0 θ.im,
      P.real {ω | ε < ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖} ≤
        c₁ * Real.exp (-c₂ * (n : ℝ) * ε ^ 2) := by
  obtain ⟨c₃, hc₃, hinv_lip⟩ := exists_global_inv_lipschitz_lower hf θ
  rcases hasExpMoment_iff.mp hexp with ⟨lam, hlam, hint_lam⟩
  have hf_meas : Measurable (fun x : ℝ ↦ f (x : ℂ)) := hf.measurable_ofReal
  have hf_int_cauchy : Integrable (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP θ) :=
    hexp.integrable hf_meas.aestronglyMeasurable
  have hf_mean_cauchy : ∫ x : ℝ, f (x : ℂ) ∂cauchyUHP θ = f (θ : ℂ) := hexp.integral_eq hf
  let domF : ℝ → ℝ := fun x ↦ Real.exp ((lam / 2) * (‖f (x : ℂ)‖ + ‖f (θ : ℂ)‖))
  have hdom_meas : Measurable domF :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (hf_meas.norm.add_const _))
  have hdom_int : Integrable domF (cauchyUHP θ) := by
    have heq : domF = fun x : ℝ ↦
        Real.exp ((lam / 2) * ‖f (θ : ℂ)‖) * Real.exp ((lam / 2) * ‖f (x : ℂ)‖) := by
      ext x; dsimp only [domF]; rw [← Real.exp_add]; ring_nf
    rw [heq]
    refine Integrable.const_mul (hint_lam.mono'
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul hf_meas.norm)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)) _
    change ‖Real.exp ((lam / 2) * ‖f (x : ℂ)‖)‖ ≤ Real.exp (lam * ‖f (x : ℂ)‖)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by nlinarith [norm_nonneg (f (x : ℂ))])
  let M₀ : ℝ := ∫ x : ℝ, domF x ∂cauchyUHP θ
  have hM₀ : 0 ≤ M₀ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let K : ℝ := max (4 / (lam / 2)) (4 * Real.sqrt M₀ / (lam / 2))
  have hK : 0 < K := lt_of_lt_of_le (by positivity : 0 < 4 / (lam / 2)) (le_max_left _ _)
  let gRe : ℝ → ℝ := fun x ↦ (f (x : ℂ)).re - (f (θ : ℂ)).re
  let gIm : ℝ → ℝ := fun x ↦ (f (x : ℂ)).im - (f (θ : ℂ)).im
  have hgRe_meas : Measurable gRe := (Complex.continuous_re.measurable.comp hf_meas).sub_const _
  have hgIm_meas : Measurable gIm := (Complex.continuous_im.measurable.comp hf_meas).sub_const _
  have hsub_coord : ∀ (g : ℝ → ℝ), Measurable g →
      (∀ x : ℝ, |g x| ≤ ‖f (x : ℂ)‖ + ‖f (θ : ℂ)‖) → (∫ x : ℝ, g x ∂cauchyUHP θ = 0) →
      ∀ j : ℕ, HasSubexponentialMGF (fun ω ↦ g (X j ω)) K P ∧ P[fun ω ↦ g (X j ω)] = 0 := by
    intro g hg_meas hg_bd hg_zero j
    have hint_g : Integrable g (cauchyUHP θ) :=
      (hf_int_cauchy.norm.add (integrable_const ‖f (θ : ℂ)‖)).mono' hg_meas.aestronglyMeasurable
        (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hg_bd x))
    have hmean_j : P[fun ω ↦ g (X j ω)] = 0 :=
      ((hlaw j).integral_comp hg_meas.aestronglyMeasurable).trans hg_zero
    have hexp_g_meas : Measurable (fun x : ℝ ↦ Real.exp ((lam / 2) * |g x|)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul hg_meas.norm)
    have hexp_g_int : Integrable (fun x : ℝ ↦ Real.exp ((lam / 2) * |g x|)) (cauchyUHP θ) :=
      hdom_int.mono' hexp_g_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        change ‖Real.exp ((lam / 2) * |g x|)‖ ≤ domF x
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hg_bd x) (by positivity)))
    have hM_le : P[fun ω ↦ Real.exp ((lam / 2) * |g (X j ω)|)] ≤ M₀ := by
      rw [show (fun ω ↦ Real.exp ((lam / 2) * |g (X j ω)|)) =
          (fun x : ℝ ↦ Real.exp ((lam / 2) * |g x|)) ∘ X j from rfl,
        (hlaw j).integral_comp hexp_g_meas.aestronglyMeasurable]
      exact integral_mono hexp_g_int hdom_int fun x ↦
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hg_bd x) (by positivity))
    exact ⟨hasSubexponentialMGF_of_dom_exp (by positivity) hM₀
      ((hlaw j).integrable_fun_comp hint_g) hmean_j
      ((hlaw j).integrable_fun_comp hexp_g_int) hM_le, hmean_j⟩
  have hgRe_zero : ∫ x : ℝ, gRe x ∂cauchyUHP θ = 0 := by
    have hint_re : Integrable (fun x : ℝ ↦ (f (x : ℂ)).re) (cauchyUHP θ) :=
      Complex.reCLM.integrable_comp hf_int_cauchy
    dsimp only [gRe]
    rw [integral_sub hint_re (integrable_const _),
      show (∫ x : ℝ, (f (x : ℂ)).re ∂cauchyUHP θ) = (∫ x : ℝ, f (x : ℂ) ∂cauchyUHP θ).re from
        Complex.reCLM.integral_comp_comm hf_int_cauchy,
      hf_mean_cauchy, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hgIm_zero : ∫ x : ℝ, gIm x ∂cauchyUHP θ = 0 := by
    have hint_im : Integrable (fun x : ℝ ↦ (f (x : ℂ)).im) (cauchyUHP θ) :=
      Complex.imCLM.integrable_comp hf_int_cauchy
    dsimp only [gIm]
    rw [integral_sub hint_im (integrable_const _),
      show (∫ x : ℝ, (f (x : ℂ)).im ∂cauchyUHP θ) = (∫ x : ℝ, f (x : ℂ) ∂cauchyUHP θ).im from
        Complex.imCLM.integral_comp_comm hf_int_cauchy,
      hf_mean_cauchy, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hRe_sub := hsub_coord gRe hgRe_meas (fun x ↦
    (Complex.abs_re_le_norm (f (x : ℂ) - f (θ : ℂ))).trans (norm_sub_le _ _)) hgRe_zero
  have hIm_sub := hsub_coord gIm hgIm_meas (fun x ↦
    (Complex.abs_im_le_norm (f (x : ℂ) - f (θ : ℂ))).trans (norm_sub_le _ _)) hgIm_zero
  let c₂ : ℝ := c₃ ^ 2 / (16 * (K ^ 2 + K * c₃ * θ.im / 2))
  have hc₂ : 0 < c₂ := by have := θ.im_pos; positivity
  refine ⟨4, by norm_num, c₂, hc₂, fun n hn ε hε ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have hae_ne : ∀ᵐ ω ∂P, ∀ j : Fin n, (X j ω : ℂ) ≠ α :=
    ae_forall_ofReal_ne_of_hasLaw (fun j : Fin n ↦ hlaw j) α
  let E_good : Set Ω := {ω | ∀ j : Fin n, (X j ω : ℂ) ≠ α}
  have hcompl_null : P E_goodᶜ = 0 := by rwa [ae_iff] at hae_ne
  let t : ℝ := (n : ℝ) * (c₃ * ε / 2)
  have ht_pos : 0 < t := by have := hε.1; positivity
  let ARe : Set Ω := {ω | t ≤ |∑ j ∈ Finset.range n, gRe (X j ω)|}
  let AIm : Set Ω := {ω | t ≤ |∑ j ∈ Finset.range n, gIm (X j ω)|}
  have hsub_event : {ω | ε < ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖} ⊆
      ARe ∪ AIm ∪ E_goodᶜ := by
    intro ω hω
    by_cases hgood : ω ∈ E_good
    · left
      have hmem := sampleGenMean_mem_image_closedUHPSlit hf hn_pos (x := fun j : Fin n ↦ X j ω)
        hgood
      have hgt_mean : c₃ * ε < ‖sampleGenMean f (fun j : Fin n ↦ X j ω) - f (θ : ℂ)‖ :=
        hinv_lip ε hε _ hmem (by simpa [quasiArithEstimator_apply, sampleGenMean_apply] using hω)
      have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hn_ne_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      have hsum_diff : sampleGenMean f (fun j : Fin n ↦ X j ω) - f (θ : ℂ) =
          (n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, (f (X j ω : ℂ) - f (θ : ℂ)) := by
        rw [sampleGenMean_apply, Fin.sum_univ_eq_sum_range (fun j ↦ f (X j ω : ℂ)) n,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hn_ne_c]
      rw [hsum_diff, norm_mul, norm_inv, Complex.norm_natCast, lt_inv_mul_iff₀ hn_pos_r]
        at hgt_mean
      have hre_im := lt_of_lt_of_le hgt_mean (Complex.norm_le_abs_re_add_abs_im _)
      have hre_sum : (∑ j ∈ Finset.range n, (f (X j ω : ℂ) - f (θ : ℂ))).re =
          ∑ j ∈ Finset.range n, gRe (X j ω) := by simp [gRe]
      have him_sum : (∑ j ∈ Finset.range n, (f (X j ω : ℂ) - f (θ : ℂ))).im =
          ∑ j ∈ Finset.range n, gIm (X j ω) := by simp [gIm]
      rw [hre_sum, him_sum] at hre_im
      by_contra hnot
      rw [mem_union, not_or] at hnot
      have h1 : |∑ j ∈ Finset.range n, gRe (X j ω)| < t := not_le.mp hnot.1
      have h2 : |∑ j ∈ Finset.range n, gIm (X j ω)| < t := not_le.mp hnot.2
      dsimp only [t] at h1 h2; linarith
    · exact Or.inr hgood
  have hP_le : P.real {ω | ε < ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖} ≤
      P.real ARe + P.real AIm := by
    have h1 : P.real {ω | ε < ‖quasiArithEstimator U f X n ω - (θ : ℂ)‖} ≤
        P.real (ARe ∪ AIm ∪ E_goodᶜ) := measureReal_mono hsub_event
    have h2 : P.real (ARe ∪ AIm ∪ E_goodᶜ) ≤ P.real (ARe ∪ AIm) + P.real E_goodᶜ :=
      measureReal_union_le _ _
    have h3 : P.real E_goodᶜ = 0 := by simp [Measure.real, hcompl_null]
    linarith [measureReal_union_le (μ := P) ARe AIm]
  have hind_Re : iIndepFun (fun j ω ↦ gRe (X j ω)) P :=
    hind.comp (fun _ ↦ gRe) (fun _ ↦ hgRe_meas)
  have hind_Im : iIndepFun (fun j ω ↦ gIm (X j ω)) P :=
    hind.comp (fun _ ↦ gIm) (fun _ ↦ hgIm_meas)
  have hbern_Re := hind_Re.measureReal_abs_sum_ge_le_of_hasSubexponentialMGF
    (s := Finset.range n) hK (fun j _ ↦ (hRe_sub j).1) (fun j _ ↦ (hRe_sub j).2) ht_pos
  have hbern_Im := hind_Im.measureReal_abs_sum_ge_le_of_hasSubexponentialMGF
    (s := Finset.range n) hK (fun j _ ↦ (hIm_sub j).1) (fun j _ ↦ (hIm_sub j).2) ht_pos
  rw [Finset.card_range] at hbern_Re hbern_Im
  have hexp_bound : Real.exp (-t ^ 2 / (4 * ((n : ℝ) * K ^ 2 + K * t))) ≤
      Real.exp (-c₂ * (n : ℝ) * ε ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hden_le : 4 * ((n : ℝ) * K ^ 2 + K * t) ≤
        4 * (n : ℝ) * (K ^ 2 + K * c₃ * θ.im / 2) := by
      dsimp only [t]
      have hε_lt : ε ≤ θ.im := hε.2.le
      nlinarith [mul_le_mul_of_nonneg_left hε_lt (show 0 ≤ (n : ℝ) * K * c₃ by positivity)]
    have hdiv_ge : t ^ 2 / (4 * (n : ℝ) * (K ^ 2 + K * c₃ * θ.im / 2)) ≤
        t ^ 2 / (4 * ((n : ℝ) * K ^ 2 + K * t)) :=
      div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) hden_le
    have hdiv_eq : t ^ 2 / (4 * (n : ℝ) * (K ^ 2 + K * c₃ * θ.im / 2)) =
        c₂ * (n : ℝ) * ε ^ 2 := by
      dsimp only [t, c₂]
      have hden2 : (K ^ 2 + K * c₃ * θ.im / 2) ≠ 0 := by have := θ.im_pos; positivity
      field_simp [hn_pos_r.ne', hden2]; ring
    rw [neg_div, neg_mul, neg_mul]
    exact neg_le_neg (hdiv_eq.symm.trans_le hdiv_ge)
  linarith

/-! ### 2. Multivariate Cramér rate `quasiArithSampleRate`, `quasiArithRate`, and LDP on `ℂ` -/

/-- Pushforward measure of `x ↦ complexEquivEuclidean (f x)` under `cauchyUHP θ`. -/
noncomputable def generatorPushMeasure (θ : ℍ) (f : ℂ → ℂ) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  (cauchyUHP θ).map (fun x : ℝ ↦ complexEquivEuclidean (f (x : ℂ)))

theorem generatorPushMeasure_def (θ : ℍ) (f : ℂ → ℂ) :
    generatorPushMeasure θ f =
      (cauchyUHP θ).map (fun x : ℝ ↦ complexEquivEuclidean (f (x : ℂ))) := by rfl

/-- Multivariate Cramér rate function on `ℂ` for the sample average `n⁻¹ ∑_{j < n} f(X_j)`. -/
noncomputable def quasiArithSampleRate (θ : ℍ) (f : ℂ → ℂ) (w : ℂ) : ℝ≥0∞ :=
  mvCramerRate (generatorPushMeasure θ f) (complexEquivEuclidean w)

theorem quasiArithSampleRate_def (θ : ℍ) (f : ℂ → ℂ) :
    quasiArithSampleRate θ f =
      fun w : ℂ ↦ mvCramerRate (generatorPushMeasure θ f) (complexEquivEuclidean w) := by rfl

@[simp]
theorem quasiArithSampleRate_apply (θ : ℍ) (f : ℂ → ℂ) (w : ℂ) :
    quasiArithSampleRate θ f w =
      mvCramerRate (generatorPushMeasure θ f) (complexEquivEuclidean w) := by rfl

/-- Repaired rate function `I(z) = I_S(f(z))` for the quasi-arithmetic mean estimator `Y_n`
(Theorem 2.2, lines 170–175). -/
noncomputable def quasiArithRate (θ : ℍ) (f : ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  quasiArithSampleRate θ f (f z)

theorem quasiArithRate_def (θ : ℍ) (f : ℂ → ℂ) :
    quasiArithRate θ f = fun z : ℂ ↦ quasiArithSampleRate θ f (f z) := by rfl

@[simp]
theorem quasiArithRate_apply (θ : ℍ) (f : ℂ → ℂ) (z : ℂ) :
    quasiArithRate θ f z = quasiArithSampleRate θ f (f z) := by rfl

private theorem inner_complexEquivEuclidean (v : EuclideanSpace ℝ (Fin 2)) (w : ℂ) :
    ⟪v, complexEquivEuclidean w⟫_ℝ = v 0 * w.re + v 1 * w.im := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private noncomputable def pairToEuclid (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  complexEquivEuclidean ((a : ℂ) + (b : ℂ) * Complex.I)

@[simp]
private theorem pairToEuclid_zero (a b : ℝ) : pairToEuclid a b 0 = a := by
  simp [pairToEuclid]

@[simp]
private theorem pairToEuclid_one (a b : ℝ) : pairToEuclid a b 1 = b := by
  simp [pairToEuclid]

private theorem pairToEuclid_surj (v : EuclideanSpace ℝ (Fin 2)) :
    pairToEuclid (v 0) (v 1) = v := by
  rw [pairToEuclid, ← complexEquivEuclidean_symm_apply v,
    ContinuousLinearEquiv.apply_symm_apply]

private theorem isProbabilityMeasure_generatorPushMeasure (θ : ℍ) {f : ℂ → ℂ}
    (hf : Measurable (fun x : ℝ ↦ f (x : ℂ))) :
    IsProbabilityMeasure (generatorPushMeasure θ f) :=
  (Measure.isProbabilityMeasure_map_iff
    (complexEquivEuclidean.continuous.measurable.comp hf).aemeasurable).mpr inferInstance

private theorem mem_mvIntegrableExpSet_generatorPushMeasure_iff {θ : ℍ} {f : ℂ → ℂ}
    (hf : Measurable (fun x : ℝ ↦ f (x : ℂ))) (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ mvIntegrableExpSet (generatorPushMeasure θ f) ↔
      Integrable (fun x : ℝ ↦ Real.exp (v 0 * (f (x : ℂ)).re + v 1 * (f (x : ℂ)).im))
        (cauchyUHP θ) := by
  have hmeas_push : Measurable (fun x : ℝ ↦ complexEquivEuclidean (f (x : ℂ))) :=
    complexEquivEuclidean.continuous.measurable.comp hf
  rw [mem_mvIntegrableExpSet_iff, generatorPushMeasure_def,
    integrable_map_measure (by fun_prop) hmeas_push.aemeasurable]
  exact integrable_congr (ae_of_all _ fun x ↦ by
    dsimp only [Function.comp_apply]; rw [inner_complexEquivEuclidean])

private theorem mvCgf_generatorPushMeasure_eq {θ : ℍ} {f : ℂ → ℂ}
    (hf : Measurable (fun x : ℝ ↦ f (x : ℂ))) (v : EuclideanSpace ℝ (Fin 2)) :
    mvCgf (generatorPushMeasure θ f) v =
      Real.log (∫ x : ℝ, Real.exp (v 0 * (f (x : ℂ)).re + v 1 * (f (x : ℂ)).im)
        ∂cauchyUHP θ) := by
  have hmeas_push : Measurable (fun x : ℝ ↦ complexEquivEuclidean (f (x : ℂ))) :=
    complexEquivEuclidean.continuous.measurable.comp hf
  rw [mvCgf_def, generatorPushMeasure_def,
    integral_map hmeas_push.aemeasurable (by fun_prop)]
  simp_rw [inner_complexEquivEuclidean]

/-- Explicit Legendre supremum formula for `quasiArithSampleRate θ f w` over exponentially
integrable dual parameters `(a, b) ∈ ℝ²`. -/
theorem quasiArithSampleRate_eq_iSup {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ) (w : ℂ) :
    quasiArithSampleRate θ f w =
      ⨆ (a : ℝ) (b : ℝ)
        (_ : Integrable (fun x : ℝ ↦ Real.exp (a * (f (x : ℂ)).re + b * (f (x : ℂ)).im))
          (cauchyUHP θ)),
        ENNReal.ofReal (a * w.re + b * w.im -
          Real.log (∫ x : ℝ, Real.exp (a * (f (x : ℂ)).re + b * (f (x : ℂ)).im)
            ∂cauchyUHP θ)) := by
  have hf_meas := hf.measurable_ofReal
  rw [quasiArithSampleRate_apply, mvCramerRate_def]
  refine le_antisymm (sSup_le ?_) (iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hint ↦ ?_)
  · rintro _ ⟨v, hv, rfl⟩
    dsimp only
    have hint : Integrable (fun x : ℝ ↦ Real.exp (v 0 * (f (x : ℂ)).re + v 1 * (f (x : ℂ)).im))
        (cauchyUHP θ) := (mem_mvIntegrableExpSet_generatorPushMeasure_iff hf_meas v).mp hv
    rw [inner_complexEquivEuclidean, mvCgf_generatorPushMeasure_eq hf_meas]
    exact le_iSup_of_le (v 0) (le_iSup_of_le (v 1) (le_iSup_of_le hint le_rfl))
  · have hv : pairToEuclid a b ∈ mvIntegrableExpSet (generatorPushMeasure θ f) := by
      rw [mem_mvIntegrableExpSet_generatorPushMeasure_iff hf_meas]; simpa using hint
    refine le_sSup ⟨pairToEuclid a b, hv, ?_⟩
    dsimp only
    rw [inner_complexEquivEuclidean, mvCgf_generatorPushMeasure_eq hf_meas]; simp

/-- Unconstrained Legendre supremum formula for `quasiArithSampleRate θ f w` when all linear
exponential moments are integrable (e.g. bounded generators `cayleyGen` and `shiftedInvGen`). -/
theorem quasiArithSampleRate_eq_iSup_univ {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ)
    (hall : ∀ a b : ℝ,
      Integrable (fun x : ℝ ↦ Real.exp (a * (f (x : ℂ)).re + b * (f (x : ℂ)).im)) (cauchyUHP θ))
    (w : ℂ) :
    quasiArithSampleRate θ f w =
      ⨆ (a : ℝ) (b : ℝ),
        ENNReal.ofReal (a * w.re + b * w.im -
          Real.log (∫ x : ℝ, Real.exp (a * (f (x : ℂ)).re + b * (f (x : ℂ)).im)
            ∂cauchyUHP θ)) := by
  rw [quasiArithSampleRate_eq_iSup hf θ w]
  refine iSup_congr fun a ↦ iSup_congr fun b ↦ ?_
  simp [hall a b]

/-- Pointwise Fenchel–Legendre lower bound on `quasiArithSampleRate θ f w`. -/
theorem le_quasiArithSampleRate_of_integrable {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ) (w : ℂ) {a b : ℝ}
    (hint : Integrable (fun x : ℝ ↦ Real.exp (a * (f (x : ℂ)).re + b * (f (x : ℂ)).im))
      (cauchyUHP θ)) :
    ENNReal.ofReal (a * w.re + b * w.im -
      Real.log (∫ x : ℝ, Real.exp (a * (f (x : ℂ)).re + b * (f (x : ℂ)).im) ∂cauchyUHP θ)) ≤
      quasiArithSampleRate θ f w := by
  rw [quasiArithSampleRate_eq_iSup hf θ w]
  exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hint le_rfl))

private theorem zero_mem_interior_mvIntegrableExpSet_generatorPushMeasure
    {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α U f)
    {θ : ℍ} (hexp : HasExpMoment θ f) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      interior (mvIntegrableExpSet (generatorPushMeasure θ f)) := by
  rcases hasExpMoment_iff.mp hexp with ⟨lam, hlam, hint_lam⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨lam / 2, by positivity, fun v hv ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hv
  rw [mem_mvIntegrableExpSet_generatorPushMeasure_iff hf.measurable_ofReal]
  have hf_meas := hf.measurable_ofReal
  refine hint_lam.mono'
    (Real.continuous_exp.measurable.comp
      (((Complex.continuous_re.measurable.comp hf_meas).const_mul (v 0)).add
        ((Complex.continuous_im.measurable.comp hf_meas).const_mul (v 1)))).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  change ‖Real.exp (v 0 * (f (x : ℂ)).re + v 1 * (f (x : ℂ)).im)‖ ≤ Real.exp (lam * ‖f (x : ℂ)‖)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  have hcs : v 0 * (f (x : ℂ)).re + v 1 * (f (x : ℂ)).im ≤ ‖v‖ * ‖f (x : ℂ)‖ := by
    rw [← inner_complexEquivEuclidean, ← norm_complexEquivEuclidean (f (x : ℂ))]
    exact real_inner_le_norm v _
  exact hcs.trans (mul_le_mul_of_nonneg_right (hv.le.trans (by linarith)) (norm_nonneg _))

/-- Under `HasExpMoment θ f`, `quasiArithSampleRate θ f` is a good rate function on `ℂ`. -/
theorem isGoodRateFunction_quasiArithSampleRate {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) {θ : ℍ} (hexp : HasExpMoment θ f) :
    IsGoodRateFunction (quasiArithSampleRate θ f) := by
  have hgood := isGoodRateFunction_mvCramerRate
    (zero_mem_interior_mvIntegrableExpSet_generatorPushMeasure hf hexp)
  refine ⟨hgood.lowerSemicontinuous.comp complexEquivEuclidean.continuous, fun r hr ↦ ?_⟩
  have himg : {w : ℂ | quasiArithSampleRate θ f w ≤ r} =
      complexEquivEuclidean.symm '' {v | mvCramerRate (generatorPushMeasure θ f) v ≤ r} := by
    ext w; simp only [mem_ofPred_eq, quasiArithSampleRate_apply, mem_image]
    exact ⟨fun hw ↦ ⟨complexEquivEuclidean w, hw,
      complexEquivEuclidean.symm_apply_apply w⟩,
      fun ⟨v, hv, hEq⟩ ↦ by rwa [← hEq, complexEquivEuclidean.apply_symm_apply]⟩
  rw [himg]
  exact (hgood.isCompact_sublevel r hr).image complexEquivEuclidean.symm.continuous

/-- Under `HasExpMoment θ f`, `quasiArithSampleRate θ f w = 0 ↔ w = f θ`. -/
theorem quasiArithSampleRate_eq_zero_iff {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) {θ : ℍ} (hexp : HasExpMoment θ f) (w : ℂ) :
    quasiArithSampleRate θ f w = 0 ↔ w = f (θ : ℂ) := by
  have hprob := isProbabilityMeasure_generatorPushMeasure θ hf.measurable_ofReal
  have h0 := zero_mem_interior_mvIntegrableExpSet_generatorPushMeasure hf hexp
  rw [quasiArithSampleRate_apply, mvCramerRate_eq_zero_iff h0]
  have hpush_meas : Measurable (fun x : ℝ ↦ complexEquivEuclidean (f (x : ℂ))) :=
    complexEquivEuclidean.continuous.measurable.comp hf.measurable_ofReal
  have hint_f : Integrable (fun x : ℝ ↦ f (x : ℂ)) (cauchyUHP θ) :=
    hexp.integrable hf.measurable_ofReal.aestronglyMeasurable
  have hint_eq : (∫ y, y ∂generatorPushMeasure θ f) = complexEquivEuclidean (f (θ : ℂ)) := by
    rw [generatorPushMeasure_def]
    have hmap := integral_map hpush_meas.aemeasurable
      (aestronglyMeasurable_id
        (μ := (cauchyUHP θ).map (fun x : ℝ ↦ complexEquivEuclidean (f (x : ℂ)))))
    dsimp only [id_eq] at hmap
    exact hmap.trans
      ((complexEquivEuclidean.toContinuousLinearMap.integral_comp_comm hint_f).trans
        (congrArg complexEquivEuclidean (hexp.integral_eq hf)))
  rw [hint_eq]
  exact complexEquivEuclidean.injective.eq_iff

private theorem map_sampleGenMean_eq_push {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) {θ : ℍ}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) (n : ℕ) :
    P.map (fun ω ↦ sampleGenMean f (fun j : Fin (n + 1) ↦ X j ω)) =
      ((Measure.pi fun _ : Fin (n + 1) ↦ generatorPushMeasure θ f).map
        (mvSampleMean n)).map complexEquivEuclidean.symm := by
  have hf_meas := hf.measurable_ofReal
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ complexEquivEuclidean (f (x : ℂ))
  have hg_meas : Measurable g := complexEquivEuclidean.continuous.measurable.comp hf_meas
  have hind_g : iIndepFun (fun j : Fin (n + 1) ↦ fun ω ↦ g (X j ω)) P :=
    (hind.precomp Fin.val_injective).comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hlaw_g : ∀ j : Fin (n + 1), HasLaw (fun ω ↦ g (X j ω)) (generatorPushMeasure θ f) P :=
    fun j ↦ ⟨(hg_meas.comp_aemeasurable (hlaw j).aemeasurable), by
      rw [generatorPushMeasure_def, show (fun ω ↦ g (X j ω)) = g ∘ X j from rfl,
        ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable (hlaw j).aemeasurable,
        (hlaw j).map_eq]⟩
  have hpi : HasLaw (fun ω (j : Fin (n + 1)) ↦ g (X j ω))
      (Measure.pi fun _ : Fin (n + 1) ↦ generatorPushMeasure θ f) P := hind_g.hasLaw_pi hlaw_g
  rw [← hpi.map_eq,
    AEMeasurable.map_map_of_aemeasurable (measurable_mvSampleMean n).aemeasurable
      hpi.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable complexEquivEuclidean.symm.continuous.aemeasurable
      ((measurable_mvSampleMean n).comp_aemeasurable hpi.aemeasurable)]
  refine Measure.map_congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Function.comp_apply, g]
  rw [mvSampleMean_def, map_smul, map_sum]
  simp only [ContinuousLinearEquiv.symm_apply_apply, sampleGenMean_apply, Complex.real_smul,
    Nat.cast_add, Nat.cast_one, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one]

private theorem contractedRate_symm_mvCramerRate (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    contractedRate complexEquivEuclidean.symm (mvCramerRate μ) =
      fun w : ℂ ↦ mvCramerRate μ (complexEquivEuclidean w) := by
  ext w
  rw [contractedRate_apply]
  have hpre : (complexEquivEuclidean.symm : EuclideanSpace ℝ (Fin 2) → ℂ) ⁻¹' {w} =
      {complexEquivEuclidean w} := by
    ext v; simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, complexEquivEuclidean.apply_symm_apply],
      fun h ↦ by rw [h, complexEquivEuclidean.symm_apply_apply]⟩
  rw [hpre, iInf_singleton]

/-- Multivariate Cramér large deviation principle on `ℂ` for the empirical generator averages
`sampleGenMean f (X_0, …, X_n)` under `HasExpMoment θ f`. -/
theorem hasLDP_sampleGenMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) {θ : ℍ} (hexp : HasExpMoment θ f)
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ P.map (fun ω ↦ sampleGenMean f (fun j : Fin (n + 1) ↦ X j ω)))
      (quasiArithSampleRate θ f) := by
  have hprob := isProbabilityMeasure_generatorPushMeasure θ hf.measurable_ofReal
  have h0 := zero_mem_interior_mvIntegrableExpSet_generatorPushMeasure hf hexp
  have hmv := (hasLDP_mvEmpiricalMean h0).map (isGoodRateFunction_mvCramerRate h0)
    complexEquivEuclidean.symm.continuous
  rw [contractedRate_symm_mvCramerRate, ← quasiArithSampleRate_def] at hmv
  simpa only [map_sampleGenMean_eq_push hf hind hlaw] using hmv

/-! ### 3. Repaired Theorem 2.2 on `ℍ` under the boundary-infinite-rate condition -/

/-- Characterization of `Set.range UpperHalfPlane.coe` as `{z : ℂ | 0 < z.im}`. -/
theorem range_upperHalfPlane_coe :
    Set.range (UpperHalfPlane.coe : ℍ → ℂ) = {z : ℂ | 0 < z.im} := by
  ext z; simp only [mem_range, mem_ofPred_eq]
  exact ⟨fun ⟨τ, hτ⟩ ↦ hτ ▸ τ.im_pos, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩

/-- `sampleGenMean f` is `P`-a.e. measurable when each coordinate `X j` is `P`-a.e. measurable. -/
theorem aemeasurable_sampleGenMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α U f)
    {X : ℕ → Ω → ℝ} (hX : ∀ j, AEMeasurable (X j) P) (n : ℕ) :
    AEMeasurable (fun ω ↦ sampleGenMean f (fun j : Fin n ↦ X j ω)) P := by
  have hsum := Finset.aemeasurable_sum (s := (Finset.univ : Finset (Fin n))) fun j _ ↦
    hf.measurable_ofReal.comp_aemeasurable (hX j.1)
  have hsum' : AEMeasurable (fun ω ↦ ∑ j : Fin n, f (X j.1 ω : ℂ)) P :=
    hsum.congr (ae_of_all _ fun ω ↦ by simp [Function.comp_apply])
  exact (hsum'.const_mul ((n : ℂ)⁻¹)).congr (ae_of_all _ fun ω ↦ (sampleGenMean_apply _ _).symm)

/-- `quasiArithEstimator U f X n` is `P`-a.e. measurable when each `X j` is `P`-a.e.
measurable. -/
theorem aemeasurable_quasiArithEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α U f)
    {X : ℕ → Ω → ℝ} (hX : ∀ j, AEMeasurable (X j) P) (n : ℕ) :
    AEMeasurable (quasiArithEstimator U f X n) P := by
  have hmean_meas := aemeasurable_sampleGenMean hf hX n
  have hgen_meas : Measurable (genInv U f) := by
    classical
    have hopen : IsOpen (f '' U) := hf.isOpen_image
    have hcont : ContinuousOn (genInv U f) (f '' U) := hf.continuousOn_genInv
    intro B hB
    have h1 : MeasurableSet ((f '' U) ∩ genInv U f ⁻¹' B) :=
      ((hcont.measurable_piecewise (g := fun _ ↦ (0 : ℂ)) continuousOn_const
        hopen.measurableSet hB).inter hopen.measurableSet).congr
        (Set.ext fun w ↦ by by_cases hw : w ∈ f '' U <;> simp [hw])
    have h2 : MeasurableSet ((f '' U)ᶜ ∩ genInv U f ⁻¹' B) := by
      by_cases h0 : (0 : ℂ) ∈ B
      · convert hopen.measurableSet.compl using 1
        ext w; simp only [mem_inter_iff, mem_compl_iff, mem_preimage, and_iff_left_iff_imp]
        intro hw; rw [genInv_of_not_mem_image hw]; exact h0
      · convert MeasurableSet.empty using 1
        ext w; simp only [mem_inter_iff, mem_compl_iff, mem_preimage, mem_empty_iff_false,
          iff_false, not_and]
        intro hw; rw [genInv_of_not_mem_image hw]; exact h0
    have hEq : genInv U f ⁻¹' B =
        ((f '' U) ∩ genInv U f ⁻¹' B) ∪ ((f '' U)ᶜ ∩ genInv U f ⁻¹' B) := by
      ext w; by_cases hw : w ∈ f '' U <;> simp [hw]
    rw [hEq]; exact h1.union h2
  have hcomp := hgen_meas.comp_aemeasurable hmean_meas
  exact hcomp.congr (ae_of_all _ fun ω ↦ by
    dsimp only [Function.comp_apply]; rw [quasiArithEstimator_apply, sampleGenMean_apply])

/-- Borel measurability of `UpperHalfPlane.ofComplex : ℂ → ℍ`. -/
theorem measurable_upperHalfPlane_ofComplex :
    Measurable (UpperHalfPlane.ofComplex : ℂ → ℍ) := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hcont : ContinuousOn (UpperHalfPlane.ofComplex : ℂ → ℍ) {z : ℂ | 0 < z.im} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.mpr ?_
    exact continuous_subtype_val.congr fun z ↦
      (congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos z.2)).symm
  let z_def : ℍ := Classical.choice inferInstance
  intro B hB
  have h1 : MeasurableSet ({z : ℂ | 0 < z.im} ∩ UpperHalfPlane.ofComplex ⁻¹' B) :=
    ((hcont.measurable_piecewise (g := fun _ ↦ z_def) continuousOn_const
      hopen.measurableSet hB).inter hopen.measurableSet).congr
      (Set.ext fun w ↦ by by_cases hw : 0 < w.im <;> simp [hw])
  have h2 : MeasurableSet ({z : ℂ | 0 < z.im}ᶜ ∩ UpperHalfPlane.ofComplex ⁻¹' B) := by
    by_cases h0 : z_def ∈ B
    · convert hopen.measurableSet.compl using 1
      ext w; simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_lt, mem_preimage,
        and_iff_left_iff_imp]
      intro hw; rw [UpperHalfPlane.ofComplex_apply_of_im_nonpos hw]; exact h0
    · convert MeasurableSet.empty using 1
      ext w; simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_lt, mem_preimage,
        mem_empty_iff_false, iff_false, not_and]
      intro hw; rw [UpperHalfPlane.ofComplex_apply_of_im_nonpos hw]; exact h0
  have hEq : UpperHalfPlane.ofComplex ⁻¹' B =
      ({z : ℂ | 0 < z.im} ∩ UpperHalfPlane.ofComplex ⁻¹' B) ∪
        ({z : ℂ | 0 < z.im}ᶜ ∩ UpperHalfPlane.ofComplex ⁻¹' B) := by
    ext w; by_cases hw : 0 < w.im <;> simp [hw]
  rw [hEq]; exact h1.union h2

/-- Repaired Theorem 2.2 good-rate-function property on `ℍ`: whenever `quasiArithSampleRate θ f`
equals `∞` outside `f(ℍ)`, `z ↦ quasiArithRate θ f (z : ℂ)` is a good rate function on `ℍ`. -/
theorem isGoodRateFunction_quasiArithRate_uhp {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) {θ : ℍ} (hexp : HasExpMoment θ f)
    (hbdd : ∀ w : ℂ, w ∉ f '' Set.range (UpperHalfPlane.coe : ℍ → ℂ) →
      quasiArithSampleRate θ f w = ∞) :
    IsGoodRateFunction (fun z : ℍ ↦ quasiArithRate θ f (z : ℂ)) := by
  have hgood_C := isGoodRateFunction_quasiArithSampleRate hf hexp
  have hf_cont_uhp : Continuous (fun z : ℍ ↦ f (z : ℂ)) :=
    hf.continuousOn.comp_continuous UpperHalfPlane.continuous_coe hf.coe_mem_domain
  refine ⟨hgood_C.lowerSemicontinuous.comp hf_cont_uhp, fun r hr ↦ ?_⟩
  let U₀ : Set ℂ := Set.range (UpperHalfPlane.coe : ℍ → ℂ)
  let V₀ : Set ℂ := f '' U₀
  have hU₀_open : IsOpen U₀ := UpperHalfPlane.isOpenEmbedding_coe.isOpen_range
  have hU₀_sub : U₀ ⊆ U := by rintro _ ⟨τ, rfl⟩; exact hf.coe_mem_domain τ
  have hbij : BijOn f U₀ V₀ := ⟨mapsTo_image f U₀, hf.injOn.mono hU₀_sub, surjOn_image f U₀⟩
  let e_U₀ : U₀ ≃ₜ V₀ := DifferentiableOn.toHomeomorphOfBijOn (hf.differentiableOn.mono hU₀_sub)
    hU₀_open hbij
  let e_H : ℍ ≃ₜ U₀ :=
    { toFun := fun τ ↦ ⟨(τ : ℂ), ⟨τ, rfl⟩⟩
      invFun := fun u ↦ UpperHalfPlane.ofComplex (u : ℂ)
      left_inv := fun τ ↦ UpperHalfPlane.ofComplex_apply τ
      right_inv := fun u ↦ by
        rcases u with ⟨_, ⟨τ, rfl⟩⟩
        ext; exact congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply τ)
      continuous_toFun := UpperHalfPlane.continuous_coe.subtype_mk _
      continuous_invFun := by
        refine UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.mpr ?_
        refine continuous_subtype_val.congr fun u ↦ ?_
        rcases u with ⟨_, ⟨τ, rfl⟩⟩
        exact (congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply τ)).symm }
  have hK_C : IsCompact {w : ℂ | quasiArithSampleRate θ f w ≤ r} :=
    hgood_C.isCompact_sublevel r hr
  have hsub_V₀ : {w : ℂ | quasiArithSampleRate θ f w ≤ r} ⊆ V₀ := fun w hw ↦ by
    by_contra hnot
    exact hr (top_unique (hbdd w hnot ▸ hw))
  have hK_V₀ : IsCompact {w : V₀ | quasiArithSampleRate θ f (w : ℂ) ≤ r} := by
    rw [Subtype.isCompact_iff]
    convert hK_C using 1
    ext w; simp only [mem_image, Subtype.exists, mem_ofPred_eq]
    exact ⟨fun ⟨_, _, hw, hEq⟩ ↦ hEq ▸ hw, fun hw ↦ ⟨w, hsub_V₀ hw, hw, rfl⟩⟩
  have heU_apply : ∀ u : U₀, ((e_U₀ u : V₀) : ℂ) = f (u : ℂ) :=
    DifferentiableOn.toHomeomorphOfBijOn_apply (hf.differentiableOn.mono hU₀_sub) hU₀_open hbij
  have heH_apply : ∀ τ : ℍ, ((e_H τ : U₀) : ℂ) = (τ : ℂ) := fun _ ↦ rfl
  have himg : {z : ℍ | quasiArithRate θ f (z : ℂ) ≤ r} =
      (e_H.symm ∘ e_U₀.symm) '' {w : V₀ | quasiArithSampleRate θ f (w : ℂ) ≤ r} := by
    ext z
    simp only [mem_ofPred_eq, quasiArithRate_apply, mem_image, Function.comp_apply,
      Subtype.exists]
    constructor
    · intro hz
      have hz_U₀ : (z : ℂ) ∈ U₀ := ⟨z, rfl⟩
      have hfz_V₀ : f (z : ℂ) ∈ V₀ := ⟨(z : ℂ), hz_U₀, rfl⟩
      refine ⟨f (z : ℂ), hfz_V₀, hz, ?_⟩
      have heU : e_U₀.symm ⟨f (z : ℂ), hfz_V₀⟩ = ⟨(z : ℂ), hz_U₀⟩ :=
        e_U₀.injective ((e_U₀.apply_symm_apply _).trans
          (Subtype.ext (heU_apply ⟨(z : ℂ), hz_U₀⟩).symm))
      have heH : e_H.symm ⟨(z : ℂ), hz_U₀⟩ = z :=
        e_H.injective ((e_H.apply_symm_apply _).trans (Subtype.ext (heH_apply z).symm))
      rw [heU, heH]
    · rintro ⟨w, hwV₀, hwr, rfl⟩
      rcases hwV₀ with ⟨_, ⟨τ, rfl⟩, rfl⟩
      have hτ_U₀ : (τ : ℂ) ∈ U₀ := ⟨τ, rfl⟩
      have heU : e_U₀.symm ⟨f (τ : ℂ), ⟨(τ : ℂ), hτ_U₀, rfl⟩⟩ = ⟨(τ : ℂ), hτ_U₀⟩ :=
        e_U₀.injective ((e_U₀.apply_symm_apply _).trans
          (Subtype.ext (heU_apply ⟨(τ : ℂ), hτ_U₀⟩).symm))
      have heH : e_H.symm ⟨(τ : ℂ), hτ_U₀⟩ = τ :=
        e_H.injective ((e_H.apply_symm_apply _).trans (Subtype.ext (heH_apply τ).symm))
      rw [heU, heH]; exact hwr
  rw [himg]
  exact hK_V₀.image (e_H.symm.continuous.comp e_U₀.symm.continuous)

private theorem liminf_shift_one_speed (g : ℕ → ℝ≥0∞) :
    liminf (fun i : ℕ ↦ (((((i : ℝ≥0) + 2)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (g (i + 1)))
        atTop =
      liminf (fun i : ℕ ↦ (((((i : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (g i))
        atTop := by
  let h : ℕ → EReal := fun k ↦ (((((k : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (g k)
  have hEq : (fun i : ℕ ↦ (((((i : ℝ≥0) + 2)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (g (i + 1))) =
      fun i : ℕ ↦ h (i + 1) := by
    ext i; dsimp only [h]; push_cast; ring_nf
  rw [hEq]
  exact Filter.liminf_nat_add h 1

private theorem limsup_shift_one_speed (g : ℕ → ℝ≥0∞) :
    limsup (fun i : ℕ ↦ (((((i : ℝ≥0) + 2)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (g (i + 1)))
        atTop =
      limsup (fun i : ℕ ↦ (((((i : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (g i))
        atTop := by
  let h : ℕ → EReal := fun k ↦ (((((k : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (g k)
  have hEq : (fun i : ℕ ↦ (((((i : ℝ≥0) + 2)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (g (i + 1))) =
      fun i : ℕ ↦ h (i + 1) := by
    ext i; dsimp only [h]; push_cast; ring_nf
  rw [hEq]
  exact Filter.limsup_nat_add h 1

/-- **Repaired Theorem 2.2 on `ℍ` (lines 170–176)**: for any quasi-arithmetic generator `f`
satisfying `HasExpMoment θ f` whose sample Cramér rate `quasiArithSampleRate θ f` is `∞` outside
`f(ℍ)`, the `ℍ`-lifted quasi-arithmetic estimators
`UpperHalfPlane.ofComplex (quasiArithEstimator U f X (n + 2) ω)` satisfy the large deviation
principle on `ℍ` at speed `(n + 2)⁻¹` with good rate function `z ↦ quasiArithRate θ f (z : ℂ)`. -/
theorem hasLDP_quasiArithEstimator_uhp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) {θ : ℍ} (hexp : HasExpMoment θ f)
    (hbdd : ∀ w : ℂ, w ∉ f '' Set.range (UpperHalfPlane.coe : ℍ → ℂ) →
      quasiArithSampleRate θ f w = ∞)
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 2 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ P.map (fun ω ↦
        UpperHalfPlane.ofComplex (quasiArithEstimator U f X (n + 2) ω)))
      (fun z : ℍ ↦ quasiArithRate θ f (z : ℂ)) := by
  have hgood := isGoodRateFunction_quasiArithRate_uhp hf hexp hbdd
  have hldp_S := hasLDP_sampleGenMean hf hexp hind hlaw
  let U₀ : Set ℂ := Set.range (UpperHalfPlane.coe : ℍ → ℂ)
  let V₀ : Set ℂ := f '' U₀
  have hU₀_sub : U₀ ⊆ U := by rintro _ ⟨τ, rfl⟩; exact hf.coe_mem_domain τ
  have hV₀_open : IsOpen V₀ :=
    hf.isOpen_image_of_subset UpperHalfPlane.isOpenEmbedding_coe.isOpen_range hU₀_sub
  have hae_meas_Y : ∀ m : ℕ,
      AEMeasurable (fun ω ↦ UpperHalfPlane.ofComplex (quasiArithEstimator U f X m ω)) P :=
    fun m ↦ measurable_upperHalfPlane_ofComplex.comp_aemeasurable
      (aemeasurable_quasiArithEstimator hf (fun j ↦ (hlaw j).aemeasurable) m)
  have hae_meas_S : ∀ m : ℕ,
      AEMeasurable (fun ω ↦ sampleGenMean f (fun j : Fin m ↦ X j ω)) P :=
    fun m ↦ aemeasurable_sampleGenMean hf (fun j ↦ (hlaw j).aemeasurable) m
  refine ⟨hgood.lowerSemicontinuous, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · let G_C : Set ℂ := f '' (UpperHalfPlane.coe '' G)
    have hG_C_open : IsOpen G_C :=
      hf.isOpen_image_of_subset (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap G hG)
        ((image_subset_range _ _).trans hU₀_sub)
    have hlow := hldp_S.lower_bound G_C hG_C_open
    have hshift := liminf_shift_one_speed
      (fun m : ℕ ↦ (P.map (fun ω ↦ sampleGenMean f (fun j : Fin (m + 1) ↦ X j ω))) G_C)
    rw [← hshift] at hlow
    have hinf_eq : (⨅ w ∈ G_C, quasiArithSampleRate θ f w) =
        ⨅ z ∈ G, quasiArithRate θ f (z : ℂ) := by
      refine le_antisymm ?_ ?_
      · refine le_iInf₂ fun z hzG ↦ ?_
        exact iInf₂_le (f (z : ℂ)) ⟨(z : ℂ), ⟨z, hzG, rfl⟩, rfl⟩
      · refine le_iInf₂ fun w hw ↦ ?_
        rcases hw with ⟨_, ⟨z, hzG, rfl⟩, rfl⟩
        exact iInf₂_le z hzG
    rw [hinf_eq] at hlow
    refine hlow.trans (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_))
    have hspeed_nn : (0 : EReal) ≤ ((((n : ℝ≥0) + 2)⁻¹ : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (by positivity)
    refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_) hspeed_nn
    rw [Measure.map_apply_of_aemeasurable (hae_meas_S (n + 2)) hG_C_open.measurableSet,
      Measure.map_apply_of_aemeasurable (hae_meas_Y (n + 2)) hG.measurableSet]
    refine measure_mono fun ω hω ↦ ?_
    rcases hω with ⟨_, ⟨z, hzG, rfl⟩, hfz⟩
    dsimp only at hfz
    change UpperHalfPlane.ofComplex (quasiArithEstimator U f X (n + 2) ω) ∈ G
    rw [quasiArithEstimator_apply, ← sampleGenMean_apply, ← hfz,
      genInv_apply_image hf.injOn (hf.coe_mem_domain z), UpperHalfPlane.ofComplex_apply]
    exact hzG
  · let F_C : Set ℂ := (f '' (UpperHalfPlane.coe '' F)) ∪ V₀ᶜ
    have hF_C_compl : F_Cᶜ = f '' (UpperHalfPlane.coe '' Fᶜ) := by
      ext w
      constructor
      · intro hw
        simp only [F_C, V₀, U₀, mem_compl_iff, mem_union, not_or, Classical.not_not] at hw
        rcases hw.2 with ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨(z : ℂ), ⟨z, fun hzF ↦ hw.1 ⟨(z : ℂ), ⟨z, hzF, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, hzFc, rfl⟩, rfl⟩
        simp only [F_C, V₀, U₀, mem_compl_iff, mem_union, not_or]
        refine ⟨?_, fun hnot ↦ hnot ⟨(z : ℂ), ⟨z, rfl⟩, rfl⟩⟩
        rintro ⟨_, ⟨z', hz'F, rfl⟩, hEq⟩
        exact hzFc (UpperHalfPlane.coe_injective
          (hf.injOn (hf.coe_mem_domain z') (hf.coe_mem_domain z) hEq) ▸ hz'F)
    have hF_C_closed : IsClosed F_C := by
      rw [← isOpen_compl_iff, hF_C_compl]
      exact hf.isOpen_image_of_subset
        (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap Fᶜ hF.isOpen_compl)
        ((image_subset_range _ _).trans hU₀_sub)
    have hupp := hldp_S.upper_bound F_C hF_C_closed
    have hshift := limsup_shift_one_speed
      (fun m : ℕ ↦ (P.map (fun ω ↦ sampleGenMean f (fun j : Fin (m + 1) ↦ X j ω))) F_C)
    rw [← hshift] at hupp
    have hinf_eq : (⨅ w ∈ F_C, quasiArithSampleRate θ f w) =
        ⨅ z ∈ F, quasiArithRate θ f (z : ℂ) := by
      refine le_antisymm (le_iInf₂ fun z hzF ↦
        iInf₂_le (f (z : ℂ)) (Or.inl ⟨(z : ℂ), ⟨z, hzF, rfl⟩, rfl⟩))
        (le_iInf₂ fun w hw ↦ ?_)
      rcases hw with ⟨_, ⟨z, hzF, rfl⟩, rfl⟩ | hw_compl
      · exact iInf₂_le z hzF
      · rw [hbdd w hw_compl]; exact le_top
    rw [hinf_eq] at hupp
    refine (limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)).trans hupp
    have hspeed_nn : (0 : EReal) ≤ ((((n : ℝ≥0) + 2)⁻¹ : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (by positivity)
    refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_) hspeed_nn
    rw [Measure.map_apply_of_aemeasurable (hae_meas_Y (n + 2)) hF.measurableSet,
      Measure.map_apply_of_aemeasurable (hae_meas_S (n + 2)) hF_C_closed.measurableSet]
    have hae_ne : ∀ᵐ ω ∂P, ∀ j : Fin (n + 2), (X j ω : ℂ) ≠ α :=
      ae_forall_ofReal_ne_of_hasLaw (fun j : Fin (n + 2) ↦ hlaw j) α
    have hnull : P {ω | ¬ ∀ j : Fin (n + 2), (X j ω : ℂ) ≠ α} = 0 := by rwa [ae_iff] at hae_ne
    calc P ((fun ω ↦ UpperHalfPlane.ofComplex (quasiArithEstimator U f X (n + 2) ω)) ⁻¹' F)
      _ ≤ P (((fun ω ↦ sampleGenMean f (fun j : Fin (n + 2) ↦ X j ω)) ⁻¹' F_C) ∪
            {ω | ¬ ∀ j : Fin (n + 2), (X j ω : ℂ) ≠ α}) := by
          refine measure_mono fun ω hω ↦ ?_
          by_cases hgood_ω : ∀ j : Fin (n + 2), (X j ω : ℂ) ≠ α
          · left
            by_cases hmem_V₀ : sampleGenMean f (fun j : Fin (n + 2) ↦ X j ω) ∈ V₀
            · rcases hmem_V₀ with ⟨_, ⟨z, rfl⟩, hfz⟩
              change sampleGenMean f (fun j : Fin (n + 2) ↦ X j ω) ∈ F_C
              refine Or.inl ⟨(z : ℂ), ⟨z, ?_, rfl⟩, hfz⟩
              have hEq : UpperHalfPlane.ofComplex (quasiArithEstimator U f X (n + 2) ω) = z := by
                rw [quasiArithEstimator_apply, ← sampleGenMean_apply, ← hfz,
                  genInv_apply_image hf.injOn (hf.coe_mem_domain z),
                  UpperHalfPlane.ofComplex_apply]
              rwa [← hEq]
            · exact Or.inr hmem_V₀
          · exact Or.inr hgood_ω
      _ ≤ P ((fun ω ↦ sampleGenMean f (fun j : Fin (n + 2) ↦ X j ω)) ⁻¹' F_C) +
            P {ω | ¬ ∀ j : Fin (n + 2), (X j ω : ℂ) ≠ α} := measure_union_le _ _
      _ = P ((fun ω ↦ sampleGenMean f (fun j : Fin (n + 2) ↦ X j ω)) ⁻¹' F_C) := by
          rw [hnull, add_zero]

/-! ### 4. Supporting-halfspace dominated-convergence engine -/

private theorem ae_ne_zero_one_of_indep_cauchyUHP {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {θ : ℍ} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    ∀ᵐ ω ∂P, X 0 ω ≠ X 1 ω := by
  have hind01 : IndepFun (X 0) (X 1) P := hind.indepFun zero_ne_one
  have hprod : HasLaw (fun ω ↦ (X 0 ω, X 1 ω)) ((cauchyUHP θ).prod (cauchyUHP θ)) P :=
    hind01.hasLaw_prod (hlaw 0) (hlaw 1)
  have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    isClosed_eq continuous_fst continuous_snd |>.measurableSet
  have hnull : P {ω | X 0 ω = X 1 ω} = 0 := by
    rw [hprod.measure_eq hdiag_meas, Measure.prod_apply hdiag_meas]
    simp_rw [show ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} from fun x ↦ by
      ext y; simp [eq_comm], cauchyUHP_singleton θ, lintegral_zero]
  rwa [ae_iff, show {ω | ¬ X 0 ω ≠ X 1 ω} = {ω | X 0 ω = X 1 ω} by ext; simp]

private theorem tendsto_integral_exp_neg_atTop_zero {θ : ℍ} {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_pos : ∀ᵐ x ∂cauchyUHP θ, 0 < g x) :
    Tendsto (fun t : ℝ ↦ ∫ x : ℝ, Real.exp (-t * g x) ∂cauchyUHP θ) atTop (𝓝 0) := by
  have hdct : Tendsto (fun t : ℝ ↦ ∫ x : ℝ,
      (Ici (0 : ℝ)).indicator (fun s ↦ Real.exp (-s * g x)) t ∂cauchyUHP θ)
      atTop (𝓝 (∫ _x : ℝ, (0 : ℝ) ∂cauchyUHP θ)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun t ↦ by
        by_cases ht : 0 ≤ t
        · simp only [Set.indicator_of_mem (mem_Ici.mpr ht)]
          exact (Real.continuous_exp.measurable.comp
            (hg_meas.const_mul (-t))).aestronglyMeasurable
        · have hnot : t ∉ Ici (0 : ℝ) := by rwa [mem_Ici]
          simp only [Set.indicator_of_notMem hnot]
          exact aestronglyMeasurable_const)
      (Eventually.of_forall fun t ↦ ?_) (integrable_const 1) ?_
    · filter_upwards [hg_pos] with x hx
      by_cases ht : 0 ≤ t
      · rw [Set.indicator_of_mem (mem_Ici.mpr ht), Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      · have hnot : t ∉ Ici (0 : ℝ) := by rwa [mem_Ici]
        rw [Set.indicator_of_notMem hnot, norm_zero]
        exact zero_le_one
    · filter_upwards [hg_pos] with x hx
      refine (Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.atBot_mul_const hx tendsto_neg_atTop_atBot)).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Set.indicator_of_mem (mem_Ici.mpr ht)]
      rfl
  rw [integral_zero] at hdct
  refine hdct.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  exact integral_congr_ae (ae_of_all _ fun x ↦ Set.indicator_of_mem (mem_Ici.mpr ht) _)

private theorem rate_eq_top_of_supporting_halfspace {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) {θ : ℍ} {w : ℂ} {u₀ u₁ : ℝ}
    (hsupp : ∀ᵐ x : ℝ ∂cauchyUHP θ, u₀ * (f (x : ℂ)).re + u₁ * (f (x : ℂ)).im <
      u₀ * w.re + u₁ * w.im)
    (hint : ∀ t : ℝ, 0 ≤ t →
      Integrable (fun x : ℝ ↦ Real.exp ((t * u₀) * (f (x : ℂ)).re + (t * u₁) * (f (x : ℂ)).im))
        (cauchyUHP θ)) :
    quasiArithSampleRate θ f w = ∞ := by
  refine top_unique (le_of_forall_lt fun c hc ↦ ?_)
  lift c to ℝ≥0 using hc.ne_top
  let g : ℝ → ℝ := fun x ↦ (u₀ * w.re + u₁ * w.im) - (u₀ * (f (x : ℂ)).re + u₁ * (f (x : ℂ)).im)
  have hf_meas := hf.measurable_ofReal
  have hg_meas : Measurable g :=
    measurable_const.sub (((Complex.continuous_re.measurable.comp hf_meas).const_mul u₀).add
      ((Complex.continuous_im.measurable.comp hf_meas).const_mul u₁))
  have hg_pos : ∀ᵐ x ∂cauchyUHP θ, 0 < g x := hsupp.mono fun x hx ↦ sub_pos.mpr hx
  have htend := tendsto_integral_exp_neg_atTop_zero (θ := θ) hg_meas hg_pos
  have hev := htend.eventually (gt_mem_nhds (Real.exp_pos (-((c : ℝ) + 1))))
  rcases (hev.and (Filter.eventually_ge_atTop (0 : ℝ))).exists with ⟨t, hlt_exp, ht0⟩
  have hint_neg : Integrable (fun x : ℝ ↦ Real.exp (-t * g x)) (cauchyUHP θ) := by
    refine (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.measurable.comp (hg_meas.const_mul (-t))).aestronglyMeasurable ?_
    filter_upwards [hg_pos] with x hx
    change ‖Real.exp (-t * g x)‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hint_pos : 0 < ∫ x : ℝ, Real.exp (-t * g x) ∂cauchyUHP θ :=
    integral_exp_pos hint_neg
  have hlog_lt : Real.log (∫ x : ℝ, Real.exp (-t * g x) ∂cauchyUHP θ) < -((c : ℝ) + 1) :=
    (Real.log_lt_iff_lt_exp hint_pos).mpr hlt_exp
  have hrewrite : ∫ x : ℝ, Real.exp (-t * g x) ∂cauchyUHP θ =
      Real.exp (-(t * (u₀ * w.re + u₁ * w.im))) *
        ∫ x : ℝ, Real.exp ((t * u₀) * (f (x : ℂ)).re + (t * u₁) * (f (x : ℂ)).im)
          ∂cauchyUHP θ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← Real.exp_add]; congr 1; dsimp only [g]; ring
  have hint_t := hint t ht0
  have hI_pos : 0 < ∫ x : ℝ,
      Real.exp ((t * u₀) * (f (x : ℂ)).re + (t * u₁) * (f (x : ℂ)).im) ∂cauchyUHP θ :=
    integral_exp_pos hint_t
  rw [hrewrite, Real.log_mul (Real.exp_pos _).ne' hI_pos.ne', Real.log_exp] at hlog_lt
  have hleg := le_quasiArithSampleRate_of_integrable hf θ w hint_t
  refine lt_of_lt_of_le ?_ hleg
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr (by linarith)

/-- Outward-normal dominated-convergence criterion forcing `quasiArithSampleRate θ f w = ∞`:
whenever there exists `(u₀, u₁) ∈ ℝ²` such that `u₀ Re(f x) + u₁ Im(f x) < u₀ Re w + u₁ Im w` for
`cauchyUHP θ`-a.e. `x ∈ ℝ` and `exp((t u₀) Re(f x) + (t u₁) Im(f x))` is `cauchyUHP θ`-integrable
for every `t ≥ 0`, the sample Cramér rate at `w` is `∞`. -/
theorem quasiArithSampleRate_eq_top_of_supporting_halfspace {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) {θ : ℍ} {w : ℂ} {u₀ u₁ : ℝ}
    (hsupp : ∀ᵐ x : ℝ ∂cauchyUHP θ, u₀ * (f (x : ℂ)).re + u₁ * (f (x : ℂ)).im <
      u₀ * w.re + u₁ * w.im)
    (hint : ∀ t : ℝ, 0 ≤ t →
      Integrable (fun x : ℝ ↦ Real.exp ((t * u₀) * (f (x : ℂ)).re + (t * u₁) * (f (x : ℂ)).im))
        (cauchyUHP θ)) :
    quasiArithSampleRate θ f w = ∞ :=
  rate_eq_top_of_supporting_halfspace hf hsupp hint

/-- Linear exponential integrability under `cauchyUHP θ` for any generator uniformly bounded on
`ℝ`. -/
theorem integrable_exp_linear_of_norm_le {α : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α U f) (θ : ℍ) {C : ℝ} (hC : ∀ x : ℝ, ‖f (x : ℂ)‖ ≤ C)
    (a b : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (a * (f (x : ℂ)).re + b * (f (x : ℂ)).im))
      (cauchyUHP θ) := by
  have hf_meas := hf.measurable_ofReal
  refine (integrable_const (Real.exp ((|a| + |b|) * C))).mono'
    (Real.continuous_exp.measurable.comp
      (((Complex.continuous_re.measurable.comp hf_meas).const_mul a).add
        ((Complex.continuous_im.measurable.comp hf_meas).const_mul b))).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  change ‖Real.exp (a * (f (x : ℂ)).re + b * (f (x : ℂ)).im)‖ ≤ Real.exp ((|a| + |b|) * C)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  have hre : a * (f (x : ℂ)).re ≤ |a| * C :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hC x)) (abs_nonneg a)))
  have him : b * (f (x : ℂ)).im ≤ |b| * C :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hC x)) (abs_nonneg b)))
  linarith

/-- Independent `cauchyUHP θ` observations almost surely have distinct first two coordinates. -/
theorem ae_first_two_ne_of_indep_cauchyUHP {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {θ : ℍ} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyUHP θ) P) :
    ∀ᵐ ω ∂P, X 0 ω ≠ X 1 ω :=
  ae_ne_zero_one_of_indep_cauchyUHP hind hlaw

end Papers.arxiv_2104_06112
