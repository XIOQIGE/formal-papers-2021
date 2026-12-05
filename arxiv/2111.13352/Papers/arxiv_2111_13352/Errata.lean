module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwok-Kun Kwong, "A unified approach to
   higher order discrete and smooth isoperimetric inequalities", arXiv:2111.13352,
   https://arxiv.org/abs/2111.13352, DOI: https://doi.org/10.1112/mtk.12238. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Green.Examples.CurveArea.SignedArea

import TauCeti.Analysis.Fourier.AreaEnergy
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
public import Papers.arxiv_2111_13352.DiscreteWirtinger

/-!
# Positive-Integer Convention Checks and Domain Boundary Examples

Lean 4 boundary checks under standard axioms for `arXiv:2111.13352v2` (*A unified approach to
higher order discrete and smooth isoperimetric inequalities*, `main.tex`):

1. **Positive-integer (`ℕ = {1, 2, ...}`) convention checks**: throughout `main.tex`, `m ∈ ℕ` and
   "natural number" mean positive integers (`1 ≤ m`, and `2 ≤ m` for even `m` in Corollary 2).
   In Lean 4 (`0 : ℕ`), these lower bounds are made explicit; this module records `m = 0`
   boundary checks showing why `m = 0` is excluded:
   - `not_propStab_discrete_two_m_zero` (Proposition 4);
   - `not_smoothThm_ineq_m_zero` and `not_propHigher_equality_m_zero` (Theorem 1 / Theorem 5 /
     Proposition 6);
   - `not_chernoff_m_zero_circle_equality_iff` (Theorem 6);
   - `not_remark_coeffSZero_neg_even_m_zero`, `not_thmDiscreteHigher_eq_iff_m_zero`, and
     `not_corDiscreteHigher_even_m_zero` (Theorem 4 / Remark 1 / Corollary 2).
2. **Domain & convexity necessity (and v1-preprint history)**:
   - `not_propStab_continuous_one` falsifies the continuous-domain copy-paste typo from the v1
     preprint of Proposition 4 (already corrected to discrete vectors in v2 `main.tex`).
   - `exists_smooth_simple_closed_not_convex` (`peanutCurve`) exhibits a smooth, $2\pi$-periodic,
     simple, regular non-convex curve, illustrating why v2 Theorem 6's convexity hypothesis is
     essential for the global normal-angle support-function parametrization.
===

## Main declarations

- Erratum 1: `Papers.«arxiv-2111.13352».IsoperimetricErrata.wirePolyQ`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.wirePolyQ_def`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.l2NormSq`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.l2NormSq_def`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.PropStabContinuousIneq`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.propStabContinuousIneq_def`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.propStabContinuousIneq_counterexample_lt`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.not_propStab_continuous_one`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.not_propStab_discrete_two_m_zero`.
- Erratum 2: `Papers.«arxiv-2111.13352».IsoperimetricErrata.erratumTangent`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.erratumTangent_def`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.erratumCurve`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.erratumCurve_def`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.smoothWirePolyP`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.smoothWirePolyP_def`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.smoothWirePolyS`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.smoothWirePolyS_def`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.smoothThmRHS`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.smoothThmRHS_def`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.erratumCurve_props`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.erratumCurve_wirtinger_pos`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.erratumCurve_signedArea_pos`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.not_smoothThm_ineq_m_zero`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.not_propHigher_equality_m_zero`.
- Erratum 3: `Papers.«arxiv-2111.13352».IsoperimetricErrata.generalizedWidth`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.generalizedWidth_def`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.chernoffShiftOp`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.chernoffShiftOp_def`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.algArea`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.algArea_def`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.algMixedArea`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.algMixedArea_def`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.chernoffEvenRHS`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.chernoffEvenRHS_def`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.chernoffEvenRHS_two_zero_const_one`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.not_chernoff_m_zero_circle_equality_iff`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.peanutCurve`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.peanutCurve_def`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.peanutCurve_contDiff`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.peanutCurve_periodic`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.peanutCurve_injOn`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.peanutCurve_deriv_ne_zero`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.peanutCurve_signedCurvature_pi_div_two_neg`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.exists_smooth_simple_closed_not_convex`.
- Erratum 4: `Papers.«arxiv-2111.13352».IsoperimetricErrata.not_remark_coeffSZero_neg_even_m_zero`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.not_thmDiscreteHigher_eq_iff_m_zero`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.not_corDiscreteHigher_even_m_zero`.

## Source correspondence

- Proposition 4 (`\label{prop stab}`): `PropStabContinuousIneq`,
  `not_propStab_continuous_one` (v1-preprint check), `not_propStab_discrete_two_m_zero`.
- Section 5 (Theorem 4 `\label{thm discrete higher}`, Remark 1, Corollary 2):
  `not_remark_coeffSZero_neg_even_m_zero`, `not_thmDiscreteHigher_eq_iff_m_zero`,
  `not_corDiscreteHigher_even_m_zero`.
- Proposition 6 (`\label{prop higher}`): `not_propHigher_equality_m_zero`.
- Theorem 1 & Theorem 5 (`\label{smooth thm}`): `smoothThmRHS`, `erratumCurve`,
  `not_smoothThm_ineq_m_zero`.
- Theorem 6 (`\label{Chernoff}`): `chernoffEvenRHS`, `peanutCurve`,
  `not_chernoff_m_zero_circle_equality_iff`, `exists_smooth_simple_closed_not_convex`.
-/

@[expose] public section

open MeasureTheory Set Complex intervalIntegral
open scoped Real Interval ContDiff Topology

namespace Papers.arxiv_2111_13352.IsoperimetricErrata

private lemma hasDerivAt_exp_I_mul (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * t)) t :=
  (HasDerivAt.cexp (by simpa using
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I)).congr_deriv (by ring)

/-! ### Erratum 1: Continuous vs. discrete domain in higher-order Wirtinger stability -/

/-- Discrete Wirtinger polynomial $Q_m(x) = \prod_{j=1}^m (x - 4 \sin^2(j\pi/k))$. -/
noncomputable def wirePolyQ (k m : ℕ) : Polynomial ℝ :=
  ∏ j ∈ Finset.Icc 1 m, (Polynomial.X - Polynomial.C (4 * Real.sin ((j : ℝ) * Real.pi / k) ^ 2))

/-- Definitional unfolding of `IsoperimetricErrata.wirePolyQ`. -/
theorem wirePolyQ_def (k m : ℕ) :
    wirePolyQ k m = ∏ j ∈ Finset.Icc 1 m,
      (Polynomial.X - Polynomial.C (4 * Real.sin ((j : ℝ) * Real.pi / k) ^ 2)) := rfl

/-- Squared $L^2$ norm $\int_0^{2\pi} \|f(t)\|^2\,dt$ on $[0, 2\pi]$. -/
noncomputable def l2NormSq (f : ℝ → ℂ) : ℝ := ∫ t in (0 : ℝ)..(2 * Real.pi), ‖f t‖ ^ 2

/-- Definitional unfolding of `IsoperimetricErrata.l2NormSq`. -/
theorem l2NormSq_def (f : ℝ → ℂ) : l2NormSq f = ∫ t in (0 : ℝ)..(2 * Real.pi), ‖f t‖ ^ 2 := rfl

/-- Verbatim first $L^2$ stability inequality on a function `z : ℝ → ℂ`. -/
def PropStabContinuousIneq (k m : ℕ) (z : ℝ → ℂ) : Prop :=
  ∑ l ∈ Finset.range (m + 1), (wirePolyQ k m).coeff l * l2NormSq (iteratedDeriv l z) ≤
    (4 * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi / k) ^ 2)⁻¹ *
      ∑ l ∈ Finset.range (m + 1), (wirePolyQ k m).coeff l * l2NormSq (iteratedDeriv (l + 1) z)

/-- Definitional unfolding of `IsoperimetricErrata.PropStabContinuousIneq`. -/
theorem propStabContinuousIneq_def (k m : ℕ) (z : ℝ → ℂ) :
    PropStabContinuousIneq k m z =
      (∑ l ∈ Finset.range (m + 1), (wirePolyQ k m).coeff l * l2NormSq (iteratedDeriv l z) ≤
        (4 * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi / k) ^ 2)⁻¹ *
          ∑ l ∈ Finset.range (m + 1),
            (wirePolyQ k m).coeff l * l2NormSq (iteratedDeriv (l + 1) z)) := rfl

private lemma iteratedDeriv_exp_I_mul (l : ℕ) (t : ℝ) :
    iteratedDeriv l (fun s : ℝ ↦ Complex.exp (Complex.I * s)) t =
      Complex.I ^ l * Complex.exp (Complex.I * t) := by
  induction l generalizing t with
  | zero => simp
  | succ l ih =>
    rw [iteratedDeriv_succ']
    have hfun : deriv (fun s : ℝ ↦ Complex.exp (Complex.I * s)) =
        fun s : ℝ ↦ Complex.I * Complex.exp (Complex.I * s) :=
      funext fun s ↦ (hasDerivAt_exp_I_mul s).deriv
    have hcd : ContDiffAt ℝ l (fun s : ℝ ↦ Complex.exp (Complex.I * s)) t :=
      (Complex.contDiff_exp.comp
        (contDiff_const.mul Complex.ofRealCLM.contDiff)).contDiffAt.of_le le_top
    have hlin : iteratedDeriv l (fun s : ℝ ↦ Complex.I * Complex.exp (Complex.I * s)) t =
        Complex.I * iteratedDeriv l (fun s : ℝ ↦ Complex.exp (Complex.I * s)) t := by
      simpa only [Pi.smul_def, smul_eq_mul] using iteratedDeriv_const_smul (n := l) hcd Complex.I
    rw [hfun, hlin, ih t, pow_succ']; ring

private lemma l2NormSq_exp_I_mul (l : ℕ) :
    l2NormSq (iteratedDeriv l (fun s : ℝ ↦ Complex.exp (Complex.I * s))) = 2 * Real.pi := by
  rw [l2NormSq_def]
  have hn : ∀ t : ℝ, ‖iteratedDeriv l (fun s : ℝ ↦ Complex.exp (Complex.I * s)) t‖ ^ 2 = 1 :=
    fun t ↦ by
      rw [iteratedDeriv_exp_I_mul, norm_mul, norm_pow, norm_I, one_pow, one_mul,
        show Complex.I * (t : ℂ) = ((t : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_pow]
  simp_rw [hn]; simp

/-- Strict counterexample at `k = 10`, `m = 1`, `z(t) = exp(i t)`: `RHS < LHS` in
`PropStabContinuousIneq`. -/
theorem propStabContinuousIneq_counterexample_lt :
    (4 * Real.sin (((1 + 1 : ℕ) : ℝ) * Real.pi / 10) ^ 2)⁻¹ *
        ∑ l ∈ Finset.range (1 + 1), (wirePolyQ 10 1).coeff l *
          l2NormSq (iteratedDeriv (l + 1) (fun t : ℝ ↦ Complex.exp (Complex.I * t))) <
      ∑ l ∈ Finset.range (1 + 1), (wirePolyQ 10 1).coeff l *
        l2NormSq (iteratedDeriv l (fun t : ℝ ↦ Complex.exp (Complex.I * t))) := by
  have hq : wirePolyQ 10 1 = Polynomial.X - Polynomial.C (4 * Real.sin (Real.pi / 10) ^ 2) := by
    rw [wirePolyQ_def]; simp
  have hsum_val : ∀ k_off : ℕ, (∑ l ∈ Finset.range (1 + 1), (wirePolyQ 10 1).coeff l *
        l2NormSq (iteratedDeriv (l + k_off) (fun t : ℝ ↦ Complex.exp (Complex.I * t)))) =
      (1 - 4 * Real.sin (Real.pi / 10) ^ 2) * (2 * Real.pi) := fun k_off ↦ by
    simp_rw [l2NormSq_exp_I_mul, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, hq, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num; ring
  have h0 : (∑ l ∈ Finset.range (1 + 1), (wirePolyQ 10 1).coeff l *
      l2NormSq (iteratedDeriv l (fun t : ℝ ↦ Complex.exp (Complex.I * t)))) =
      (1 - 4 * Real.sin (Real.pi / 10) ^ 2) * (2 * Real.pi) := by
    simpa only [add_zero] using hsum_val 0
  rw [h0, hsum_val 1]; have hpi := Real.pi_pos
  have hs10p : 0 < Real.sin (Real.pi / 10) := by
    simpa [Real.sin_zero] using Real.strictMonoOn_sin
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith : 0 < Real.pi / 10)
  have hs10 : Real.sin (Real.pi / 10) < 1 / 2 := by
    simpa [Real.sin_pi_div_six] using Real.strictMonoOn_sin ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith : Real.pi / 10 < Real.pi / 6)
  have hs5 : 1 / 2 < Real.sin (Real.pi / 5) := by
    simpa [Real.sin_pi_div_six] using Real.strictMonoOn_sin ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith : Real.pi / 6 < Real.pi / 5)
  have hlhs : 0 < (1 - 4 * Real.sin (Real.pi / 10) ^ 2) * (2 * Real.pi) := by
    have := pow_lt_pow_left₀ hs10 hs10p.le (by norm_num : 2 ≠ 0); nlinarith
  have hden : 1 < 4 * Real.sin (((1 + 1 : ℕ) : ℝ) * Real.pi / 10) ^ 2 := by
    rw [show (((1 + 1 : ℕ) : ℝ) * Real.pi / 10) = Real.pi / 5 by push_cast; ring]
    have := pow_lt_pow_left₀ hs5 (by norm_num) (by norm_num : 2 ≠ 0); linarith
  nlinarith [inv_lt_one_of_one_lt₀ hden]

/-- Refutation of the continuous $L^2$ stability inequality `PropStabContinuousIneq` for
$k = 10$, $m = 1$, $z(t) = e^{it}$. -/
theorem not_propStab_continuous_one :
    ¬ (∀ (k m : ℕ), 3 ≤ k → m ≤ k / 2 - 1 → ∀ z : ℝ → ℂ,
      Function.Periodic z (2 * Real.pi) → ContDiff ℝ (m + 1) z →
      (∫ t in (0 : ℝ)..(2 * Real.pi), z t) = 0 → PropStabContinuousIneq k m z) := by
  intro hall
  have hc : ContDiff ℝ ((1 : ℕ) + 1) (fun t : ℝ ↦ Complex.exp (Complex.I * t)) :=
    (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).of_le le_top
  have hper : Function.Periodic (fun t : ℝ ↦ Complex.exp (Complex.I * t)) (2 * Real.pi) :=
    fun t ↦ by
      dsimp only
      rw [Complex.ofReal_add, mul_add, Complex.exp_add,
        show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I, mul_one]
  have hmean : (∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * t)) = 0 := by
    rw [integral_exp_mul_complex Complex.I_ne_zero, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by
        push_cast; ring, Complex.exp_two_pi_mul_I, sub_self, zero_div]
  have hineq := hall 10 1 (by norm_num) (by norm_num) _ hper hc hmean
  rw [propStabContinuousIneq_def] at hineq; linarith [propStabContinuousIneq_counterexample_lt]

/-- Refutation of the discrete $S_m$-stability inequality at `m = 0` when `S_{0,0} = 1`: on
`Fin 4`, `z j = (-1)^j` sums to zero and attains `LHS = RHS` yet is not in `span {R₁, R₃}`. -/
theorem not_propStab_discrete_two_m_zero :
    let z : Fin 4 → ℂ := fun j ↦ (-1 : ℂ) ^ (j : ℕ)
    let tauDiff : Fin 4 → ℂ := fun j ↦ z ⟨(j.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ - z j
    let s0 : ℝ := 1
    let lhs := s0 * ((∑ j : Fin 4, ‖tauDiff j‖ ^ 2) -
      4 * Real.sin (Real.pi / 4) ^ 2 * ∑ j : Fin 4, ‖z j‖ ^ 2)
    let rhs := (4 * Real.sin (((0 + 1 : ℕ) : ℝ) * Real.pi / 4) ^ 2)⁻¹ *
      (4 * Real.sin (Real.pi / 4) ^ 2 * s0 *
        ((∑ j : Fin 4, ‖tauDiff j‖ ^ 2) -
          4 * Real.sin (Real.pi / 4) ^ 2 * ∑ j : Fin 4, ‖z j‖ ^ 2))
    (∑ j : Fin 4, z j = 0) ∧ lhs = rhs ∧
      ¬ (∃ a b : ℂ, ∀ j : Fin 4, z j =
        a * Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / 4) +
          b * Complex.exp (2 * Real.pi * Complex.I * (3 : ℕ) * (j : ℕ) / 4)) := by
  intro z tauDiff s0 lhs rhs
  refine ⟨by simp [z, Fin.sum_univ_four]; norm_num, ?_, ?_⟩
  · have hsin_pos : 0 < 4 * Real.sin (Real.pi / 4) ^ 2 := by rw [Real.sin_pi_div_four]; positivity
    dsimp only [lhs, rhs]
    rw [show (((0 + 1 : ℕ) : ℝ) * Real.pi / 4) = Real.pi / 4 by norm_num]
    field_simp [hsin_pos.ne']
  · rintro ⟨a, b, hab⟩
    have h0 := hab 0; have h2 := hab 2
    simp only [z, Fin.val_zero, pow_zero, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero,
      mul_one, Fin.val_two] at h0 h2
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (2 : ℕ) / 4) = -1 := by
      rw [show (2 : ℂ) * Real.pi * Complex.I * (2 : ℕ) / 4 = Real.pi * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I]
    have h3 : Complex.exp (2 * Real.pi * Complex.I * (3 : ℕ) * (2 : ℕ) / 4) = -1 := by
      rw [show (2 : ℂ) * Real.pi * Complex.I * (3 : ℕ) * (2 : ℕ) / 4 =
          Real.pi * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I, mul_one]
    rw [h1, h3] at h2
    have hs : (1 : ℂ) + (-1 : ℂ) ^ 2 = (a + b) + (a * -1 + b * -1) := by linear_combination h0 + h2
    ring_nf at hs; norm_num at hs

/-! ### Erratum 2: Omission of `1 ≤ m` and free index in smooth isoperimetric inequality -/

/-- Unit tangent field $T(t) = \exp(i(t + \frac{1}{10}\sin(2t)))$ of `erratumCurve`. -/
noncomputable def erratumTangent (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t + (1 / 10 : ℝ) * Real.sin (2 * t)))

/-- Definitional unfolding of `IsoperimetricErrata.erratumTangent`. -/
theorem erratumTangent_def (t : ℝ) :
    erratumTangent t = Complex.exp (Complex.I * (t + (1 / 10 : ℝ) * Real.sin (2 * t))) := rfl

/-- Smooth unit-speed zero-mean counter-clockwise simple closed non-circular plane curve
$z_0(s) = \int_0^s T(t)\,dt - \frac{1}{2\pi}\int_0^{2\pi} \int_0^u T(t)\,dt\,du$. -/
noncomputable def erratumCurve (s : ℝ) : ℂ := (∫ t in (0 : ℝ)..s, erratumTangent t) -
  (2 * Real.pi)⁻¹ • ∫ u in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..u, erratumTangent t

/-- Definitional unfolding of `IsoperimetricErrata.erratumCurve`. -/
theorem erratumCurve_def (s : ℝ) : erratumCurve s = (∫ t in (0 : ℝ)..s, erratumTangent t) -
    (2 * Real.pi)⁻¹ • ∫ u in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..u, erratumTangent t := rfl

/-- Polynomial $P_m(t) = \prod_{j=2}^m (t - j^2)$. -/
noncomputable def smoothWirePolyP (m : ℕ) : Polynomial ℝ :=
  ∏ j ∈ Finset.Icc 2 m, (Polynomial.X - Polynomial.C ((j : ℝ) ^ 2))

/-- Definitional unfolding of `IsoperimetricErrata.smoothWirePolyP`. -/
theorem smoothWirePolyP_def (m : ℕ) :
    smoothWirePolyP m = ∏ j ∈ Finset.Icc 2 m, (Polynomial.X - Polynomial.C ((j : ℝ) ^ 2)) := rfl

/-- Polynomial $S_m(t) = (P_m(t) - P_m(1)) / (t - 1) = \sum_{l=1}^{m-1} s_{m,l} t^{l-1}$. -/
noncomputable def smoothWirePolyS (m : ℕ) : Polynomial ℝ :=
  (smoothWirePolyP m - Polynomial.C ((smoothWirePolyP m).eval 1)) /ₘ (Polynomial.X - Polynomial.C 1)

/-- Definitional unfolding of `IsoperimetricErrata.smoothWirePolyS`. -/
theorem smoothWirePolyS_def (m : ℕ) : smoothWirePolyS m =
    (smoothWirePolyP m - Polynomial.C ((smoothWirePolyP m).eval 1)) /ₘ
      (Polynomial.X - Polynomial.C 1) := rfl

/-- Verbatim right-hand side of the smooth higher-order isoperimetric inequality. -/
noncomputable def smoothThmRHS (m : ℕ) (L F : ℝ) (z : ℝ → ℂ) : ℝ :=
  (∑ l ∈ Finset.Icc 1 (m - 1),
    (smoothWirePolyS m).coeff (l - 1) * (L / (2 * Real.pi)) ^ (2 * l - 1) *
      ∫ s in (0 : ℝ)..L,
        ‖iteratedDeriv (l - 1) (fun u ↦ z u + ((L / (2 * Real.pi)) ^ 2 : ℂ) *
          iteratedDeriv 2 z u) s‖ ^ 2) -
    ((-1 : ℝ) ^ m / 2) * (Nat.factorial (m - 1) : ℝ) * (Nat.factorial (m + 1) : ℝ) *
      ((1 / Real.pi) * (L ^ 2 - 4 * Real.pi * F) -
        (2 * Real.pi / L) *
          ∫ s in (0 : ℝ)..L,
            ‖z s - ((L / (2 * Real.pi) : ℝ) : ℂ) * (-Complex.I * deriv z s)‖ ^ 2)

/-- Definitional unfolding of `IsoperimetricErrata.smoothThmRHS`. -/
theorem smoothThmRHS_def (m : ℕ) (L F : ℝ) (z : ℝ → ℂ) :
    smoothThmRHS m L F z =
      (∑ l ∈ Finset.Icc 1 (m - 1),
        (smoothWirePolyS m).coeff (l - 1) * (L / (2 * Real.pi)) ^ (2 * l - 1) *
          ∫ s in (0 : ℝ)..L,
            ‖iteratedDeriv (l - 1) (fun u ↦ z u + ((L / (2 * Real.pi)) ^ 2 : ℂ) *
              iteratedDeriv 2 z u) s‖ ^ 2) -
        ((-1 : ℝ) ^ m / 2) * (Nat.factorial (m - 1) : ℝ) * (Nat.factorial (m + 1) : ℝ) *
          ((1 / Real.pi) * (L ^ 2 - 4 * Real.pi * F) -
            (2 * Real.pi / L) *
              ∫ s in (0 : ℝ)..L,
                ‖z s - ((L / (2 * Real.pi) : ℝ) : ℂ) * (-Complex.I * deriv z s)‖ ^ 2) := rfl

private noncomputable def erratumAngle (t : ℝ) : ℝ := t + (1 / 10 : ℝ) * Real.sin (2 * t)

private lemma erratumAngle_contDiff : ContDiff ℝ ⊤ erratumAngle :=
  contDiff_id.add (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

private lemma erratumTangent_contDiff : ContDiff ℝ ⊤ erratumTangent :=
  Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))))

private lemma erratumTangent_norm (t : ℝ) : ‖erratumTangent t‖ = 1 := by
  rw [erratumTangent_def,
    show Complex.I * ((t : ℂ) + ((1 / 10 : ℝ) : ℂ) * (Real.sin (2 * t) : ℂ)) =
      ((t + (1 / 10 : ℝ) * Real.sin (2 * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma erratumAngle_add_pi (t : ℝ) :
    erratumAngle (t + Real.pi) = erratumAngle t + Real.pi := by
  simp only [erratumAngle, show 2 * (t + Real.pi) = 2 * t + 2 * Real.pi by ring,
    Real.sin_add_two_pi]; ring

private lemma erratumTangent_add_pi (t : ℝ) : erratumTangent (t + Real.pi) = -erratumTangent t := by
  simp only [erratumTangent_def]
  have hpi : Complex.I * ((t : ℂ) + (Real.pi : ℂ) + ((1 / 10 : ℝ) : ℂ) * (Real.sin (2 * t) : ℂ)) =
      Complex.I * ((t : ℂ) + ((1 / 10 : ℝ) : ℂ) * (Real.sin (2 * t) : ℂ)) +
        Real.pi * Complex.I := by ring
  rw [show 2 * (t + Real.pi) = 2 * t + 2 * Real.pi by ring, Real.sin_add_two_pi,
    Complex.ofReal_add, hpi, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

private lemma erratumTangent_periodic : Function.Periodic erratumTangent (2 * Real.pi) := fun t ↦ by
  rw [show t + 2 * Real.pi = (t + Real.pi) + Real.pi by ring,
    erratumTangent_add_pi, erratumTangent_add_pi, neg_neg]

private lemma integral_erratumTangent_two_pi :
    (∫ t in (0 : ℝ)..(2 * Real.pi), erratumTangent t) = 0 := by
  have hc := erratumTangent_contDiff.continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 Real.pi) (hc.intervalIntegrable Real.pi (2 * Real.pi))]
  have hsh : (∫ t in Real.pi..(2 * Real.pi), erratumTangent t) =
      ∫ t in (0 : ℝ)..Real.pi, erratumTangent (t + Real.pi) := by
    rw [intervalIntegral.integral_comp_add_right, zero_add,
      show Real.pi + Real.pi = 2 * Real.pi by ring]
  rw [hsh]; simp_rw [erratumTangent_add_pi, intervalIntegral.integral_neg, add_neg_cancel]

private lemma hasDerivAt_erratumCurve (s : ℝ) : HasDerivAt erratumCurve (erratumTangent s) s :=
  (intervalIntegral.integral_hasDerivAt_right
    (erratumTangent_contDiff.continuous.intervalIntegrable 0 s)
    (erratumTangent_contDiff.continuous.stronglyMeasurableAtFilter volume (𝓝 s))
    erratumTangent_contDiff.continuous.continuousAt).sub_const _

private lemma deriv_erratumCurve : deriv erratumCurve = erratumTangent :=
  funext fun s ↦ (hasDerivAt_erratumCurve s).deriv

private lemma erratumAngle_strictMono : StrictMono erratumAngle := by
  apply strictMono_of_deriv_pos; intro t
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t :=
    ((hasDerivAt_id' t).const_mul (2 : ℝ)).congr_deriv (by ring)
  have hd : HasDerivAt erratumAngle (1 + (1 / 5 : ℝ) * Real.cos (2 * t)) t :=
    ((hasDerivAt_id' t).add (((Real.hasDerivAt_sin (2 * t)).comp t h2).const_mul
      (1 / 10 : ℝ))).congr_deriv (by ring)
  rw [hd.deriv]; linarith [Real.neg_one_le_cos (2 * t)]

private lemma integral_erratumTangent_ne_zero {a b : ℝ} (hab : a < b)
    (hangle : erratumAngle b - erratumAngle a ≤ Real.pi) :
    (∫ t in a..b, erratumTangent t) ≠ 0 := by
  intro hzero
  set α : ℝ := (erratumAngle a + erratumAngle b) / 2
  have hint := erratumTangent_contDiff.continuous.intervalIntegrable (μ := volume) a b
  have hcm := intervalIntegral.integral_const_mul (Complex.exp (-Complex.I * α)) erratumTangent
    (a := a) (b := b) (μ := volume)
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm
    (f := fun t : ℝ ↦ Complex.exp (-Complex.I * α) * erratumTangent t)
    (a := a) (b := b) (hint.const_mul _)
  have hrot : (Complex.exp (-Complex.I * α) * ∫ t in a..b, erratumTangent t).re =
      ∫ t in a..b, Real.cos (erratumAngle t - α) := by
    rw [← hcm]
    change Complex.reCLM (∫ t in a..b, Complex.exp (-Complex.I * α) * erratumTangent t) = _
    rw [← hcomm]
    congr 1; ext t
    simp only [Complex.reCLM_apply, erratumTangent_def, ← Complex.exp_add]
    rw [show -Complex.I * (α : ℂ) +
        Complex.I * ((t : ℂ) + ((1 / 10 : ℝ) : ℂ) * (Real.sin (2 * t) : ℂ)) =
        ((erratumAngle t - α : ℝ) : ℂ) * Complex.I by dsimp [erratumAngle]; push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  rw [hzero, mul_zero, Complex.zero_re] at hrot
  have hnn : ∀ t ∈ Set.Ioc a b, 0 ≤ Real.cos (erratumAngle t - α) := fun t ht ↦
    Real.cos_nonneg_of_mem_Icc
      ⟨by dsimp [α]; linarith [erratumAngle_strictMono.monotone ht.1.le],
       by dsimp [α]; linarith [erratumAngle_strictMono.monotone ht.2]⟩
  have hc : Continuous (fun t ↦ Real.cos (erratumAngle t - α)) :=
    Real.continuous_cos.comp (erratumAngle_contDiff.continuous.sub continuous_const)
  have hpos := intervalIntegral.integral_pos hab hc.continuousOn hnn
    ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, Real.cos_pos_of_mem_Ioo
      ⟨by dsimp [α]; linarith [erratumAngle_strictMono (by linarith : a < (a + b) / 2)],
       by dsimp [α]; linarith [erratumAngle_strictMono (by linarith : (a + b) / 2 < b)]⟩⟩
  linarith

private lemma erratumCurve_lt_ne {a b : ℝ} (ha : a ∈ Set.Ico 0 (2 * Real.pi))
    (hb : b ∈ Set.Ico 0 (2 * Real.pi)) (hab : a < b) : erratumCurve a ≠ erratumCurve b := by
  intro heq
  have hsub : (∫ t in a..b, erratumTangent t) = 0 := by
    have h1 := intervalIntegral.integral_interval_sub_left
      (erratumTangent_contDiff.continuous.intervalIntegrable (μ := volume) 0 b)
      (erratumTangent_contDiff.continuous.intervalIntegrable (μ := volume) 0 a)
    have heq' : (∫ t in (0 : ℝ)..b, erratumTangent t) -
        (∫ t in (0 : ℝ)..a, erratumTangent t) = 0 := by
      have := congrArg (· + ((2 * Real.pi)⁻¹ •
        ∫ u in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..u, erratumTangent t)) heq
      simp only [erratumCurve_def, sub_add_cancel] at this
      rw [this, sub_self]
    rw [h1] at heq'; exact heq'
  rcases le_or_gt (erratumAngle b - erratumAngle a) Real.pi with hle | hgt
  · exact integral_erratumTangent_ne_zero hab hle hsub
  · have hper_int : (∫ t in a..(a + 2 * Real.pi), erratumTangent t) = 0 := by
      rw [erratumTangent_periodic.intervalIntegral_add_eq a 0, zero_add,
        integral_erratumTangent_two_pi]
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (erratumTangent_contDiff.continuous.intervalIntegrable a b)
      (erratumTangent_contDiff.continuous.intervalIntegrable b (a + 2 * Real.pi))
    rw [hsub, zero_add, hper_int] at hadd
    exact integral_erratumTangent_ne_zero (by linarith [ha.1, hb.2])
      (by rw [show a + 2 * Real.pi = (a + Real.pi) + Real.pi by ring, erratumAngle_add_pi,
        erratumAngle_add_pi]; linarith) hadd

/-- `erratumCurve` is $C^\infty$, $2\pi$-periodic, injective on $[0, 2\pi)$, unit-speed, and
zero-mean on $[0, 2\pi]$. -/
theorem erratumCurve_props :
    ContDiff ℝ ∞ erratumCurve ∧ Function.Periodic erratumCurve (2 * Real.pi) ∧
      Set.InjOn erratumCurve (Set.Ico 0 (2 * Real.pi)) ∧ (∀ s, ‖deriv erratumCurve s‖ = 1) ∧
      (∫ s in (0 : ℝ)..(2 * Real.pi), erratumCurve s) = 0 := by
  have hd := deriv_erratumCurve
  have hcd : ContDiff ℝ ∞ erratumCurve :=
    contDiff_infty_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_erratumCurve s).differentiableAt,
      by rw [hd]; exact erratumTangent_contDiff.of_le le_top⟩
  have hper : Function.Periodic erratumCurve (2 * Real.pi) := fun s ↦ by
    simp only [erratumCurve_def, sub_left_inj]
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (erratumTangent_contDiff.continuous.intervalIntegrable 0 s)
      (erratumTangent_contDiff.continuous.intervalIntegrable s (s + 2 * Real.pi))
    have hpi : (∫ t in s..(s + 2 * Real.pi), erratumTangent t) = 0 := by
      rw [erratumTangent_periodic.intervalIntegral_add_eq s 0, zero_add,
        integral_erratumTangent_two_pi]
    rw [hpi, add_zero] at hadd; exact hadd.symm
  have hinj : Set.InjOn erratumCurve (Set.Ico 0 (2 * Real.pi)) := fun a ha b hb heq ↦ by
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact absurd heq (erratumCurve_lt_ne ha hb hab)
    · rfl
    · exact absurd heq.symm (erratumCurve_lt_ne hb ha hba)
  have hmean : (∫ s in (0 : ℝ)..(2 * Real.pi), erratumCurve s) = 0 := by
    have hcr : Continuous (fun s ↦ ∫ t in (0 : ℝ)..s, erratumTangent t) :=
      (hcd.continuous.add continuous_const).congr fun s ↦ by
        dsimp only [Pi.add_apply]; rw [erratumCurve_def, sub_add_cancel]
    simp_rw [erratumCurve_def]
    rw [intervalIntegral.integral_sub (hcr.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero]
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    simp only [real_smul, Complex.ofReal_inv]
    rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul, sub_self]
  exact ⟨hcd, hper, hinj, fun s ↦ by rw [hd]; exact erratumTangent_norm s, hmean⟩

private lemma erratumCurve_AC : AbsolutelyContinuousOnInterval erratumCurve 0 (2 * Real.pi) :=
  (erratumCurve_props.1.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval

private lemma erratumCurve_closed : erratumCurve 0 = erratumCurve (2 * Real.pi) := by
  simpa using (erratumCurve_props.2.1 0).symm

private lemma erratumCurve_hda : ∀ᵐ t, t ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
    HasDerivAt erratumCurve (deriv erratumCurve t) t := Filter.Eventually.of_forall fun t _ ↦ by
  rw [(hasDerivAt_erratumCurve t).deriv]; exact hasDerivAt_erratumCurve t

private lemma erratumTangent_cont : Continuous (deriv erratumCurve) := by
  rw [deriv_erratumCurve]; exact erratumTangent_contDiff.continuous

private lemma erratumCurve_memLp :
    MemLp erratumCurve 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) ∧
      MemLp (deriv erratumCurve) 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
  have hs : Set.Ioc (0 : ℝ) (2 * Real.pi) ⊆ [[(0 : ℝ), 2 * Real.pi]] := by
    rw [Set.uIcc_of_le Real.two_pi_pos.le]; exact Set.Ioc_subset_Icc_self
  exact ⟨(erratumCurve_props.1.continuous.continuousOn.memLp_top_restrict_of_subset_isCompact
    isCompact_uIcc measurableSet_Ioc hs).mono_exponent le_top,
    (erratumTangent_cont.continuousOn.memLp_top_restrict_of_subset_isCompact isCompact_uIcc
      measurableSet_Ioc hs).mono_exponent le_top⟩

private lemma erratumCurve_fourier_rel (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos erratumTangent n =
      (Complex.I * n) * fourierCoeffOn Real.two_pi_pos erratumCurve n := by
  have h := TauCeti.fourierCoeffOn_ae_derivative_of_eq_endpoints Real.two_pi_pos erratumCurve_AC
    (Filter.Eventually.of_forall fun t _ ↦ hasDerivAt_erratumCurve t) erratumCurve_closed n
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [h, smul_eq_mul]; simp only [Complex.ofReal_zero, sub_zero]
  congr 1; field_simp [h2pi]; push_cast; ring

private lemma erratumTangent_fourier_re (n : ℤ) :
    (fourierCoeffOn Real.two_pi_pos erratumTangent n).re =
      (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.reCLM (fourier (-n) (x : AddCircle (2 * Real.pi)) • erratumTangent x) := by
  rw [fourierCoeffOn_eq_integral, sub_zero, real_smul, Complex.re_ofReal_mul]
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm
    (f := fun x : ℝ ↦ fourier (-n) (x : AddCircle (2 * Real.pi)) • erratumTangent x)
    (a := 0) (b := 2 * Real.pi) ((((fourier (-n)).continuous.comp
      (AddCircle.continuous_mk' _)).smul erratumTangent_contDiff.continuous).intervalIntegrable
      (μ := volume) _ _)
  rw [hcomm]; rfl

private lemma erratumTangent_c1_re :
    (199 / 200 : ℝ) ≤ (fourierCoeffOn Real.two_pi_pos erratumTangent 1).re := by
  rw [erratumTangent_fourier_re 1]
  have hre : ∀ t : ℝ,
      Complex.reCLM (fourier (-1 : ℤ) (t : AddCircle (2 * Real.pi)) • erratumTangent t) =
        Real.cos ((1 / 10 : ℝ) * Real.sin (2 * t)) := fun t ↦ by
    simp only [Complex.reCLM_apply, smul_eq_mul, fourier_coe_apply, erratumTangent_def,
      Int.cast_neg, Int.cast_one, ← Complex.exp_add]
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    rw [show 2 * ↑Real.pi * Complex.I * -1 * ↑t / ↑(2 * Real.pi) +
        Complex.I * (↑t + ↑(1 / 10 : ℝ) * ↑(Real.sin (2 * t))) =
        (((1 / 10 : ℝ) * Real.sin (2 * t) : ℝ) : ℂ) * Complex.I by
      push_cast; field_simp [h2pi]; ring, Complex.exp_ofReal_mul_I_re]
  simp_rw [hre]
  have hc_lo : IntervalIntegrable (fun _ : ℝ ↦ (199 / 200 : ℝ)) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hc_hi : IntervalIntegrable (fun t : ℝ ↦ Real.cos ((1 / 10 : ℝ) * Real.sin (2 * t)))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint := intervalIntegral.integral_mono_on Real.two_pi_pos.le hc_lo hc_hi fun t _ ↦ by
    have := Real.one_sub_sq_div_two_le_cos (x := (1 / 10 : ℝ) * Real.sin (2 * t))
    nlinarith [Real.sin_sq_le_one (2 * t)]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  have h2pi_pos := Real.two_pi_pos
  calc
    (199 / 200 : ℝ) = (1 / (2 * Real.pi)) * ((2 * Real.pi) * (199 / 200)) := by
      field_simp [h2pi_pos.ne']
    _ ≤ _ := by gcongr

private lemma integral_cos_nat_mul_two_pi (k : ℕ) (hk : k ≠ 0) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * t)) = 0 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s : ℝ ↦ Real.sin (k * s) / k) (Real.cos (k * t)) t := fun t _ ↦ by
    have hk2 : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * s) (k : ℝ) t :=
      ((hasDerivAt_id' t).const_mul (k : ℝ)).congr_deriv (by ring)
    refine (((Real.hasDerivAt_sin (k * t)).comp t hk2).div_const (k : ℝ)).congr_deriv ?_
    field_simp [Nat.cast_ne_zero.mpr hk]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi]
  simp

private lemma erratumTangent_c3_re :
    (89 / 2000 : ℝ) ≤ (fourierCoeffOn Real.two_pi_pos erratumTangent 3).re := by
  rw [erratumTangent_fourier_re 3]
  have hre : ∀ t : ℝ,
      Complex.reCLM (fourier (-3 : ℤ) (t : AddCircle (2 * Real.pi)) • erratumTangent t) =
        Real.cos (2 * t) * Real.cos ((1 / 10 : ℝ) * Real.sin (2 * t)) +
          Real.sin (2 * t) * Real.sin ((1 / 10 : ℝ) * Real.sin (2 * t)) := fun t ↦ by
    simp only [Complex.reCLM_apply, smul_eq_mul, fourier_coe_apply, erratumTangent_def,
      Int.cast_neg, Int.cast_ofNat, ← Complex.exp_add]
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    rw [show 2 * ↑Real.pi * Complex.I * -3 * ↑t / ↑(2 * Real.pi) +
        Complex.I * (↑t + ↑(1 / 10 : ℝ) * ↑(Real.sin (2 * t))) =
        ((-(2 * t - (1 / 10 : ℝ) * Real.sin (2 * t)) : ℝ) : ℂ) * Complex.I by
      push_cast; field_simp [h2pi]; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_sub]
  simp_rw [hre]
  have hlow : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      Real.cos (2 * t) + (1 / 10 : ℝ) * Real.sin (2 * t) ^ 2 - 11 / 2000 ≤
        Real.cos (2 * t) * Real.cos ((1 / 10 : ℝ) * Real.sin (2 * t)) +
          Real.sin (2 * t) * Real.sin ((1 / 10 : ℝ) * Real.sin (2 * t)) := fun t _ ↦ by
    set u : ℝ := (1 / 10 : ℝ) * Real.sin (2 * t)
    have hu_abs : |u| ≤ 1 / 10 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
      linarith [Real.abs_sin_le_one (2 * t)]
    have hcos_err : |Real.cos u - 1| ≤ 1 / 200 := by
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one u)), neg_sub]
      have := Real.one_sub_sq_div_two_le_cos (x := u)
      have hsq : u ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos] using hu_abs)
      linarith
    have hsin_err : |Real.sin u - u| ≤ 1 / 2000 := by
      have hc : ∀ v : ℝ, 0 ≤ v → v ≤ 1 / 10 → |Real.sin v - v| ≤ 1 / 2000 := fun v hv0 hv1 ↦ by
        rcases hv0.eq_or_lt with rfl | hvp
        · norm_num
        · rw [abs_of_nonpos (sub_nonpos.mpr (Real.sin_le hv0)), neg_sub]
          linarith [Real.sin_gt_sub_cube hvp, pow_le_pow_left₀ hv0 hv1 3]
      rcases le_total 0 u with hu0 | hu0
      · exact hc u hu0 (le_of_abs_le hu_abs)
      · rw [show Real.sin u - u = -((-Real.sin u) - (-u)) by ring, abs_neg, ← Real.sin_neg]
        exact hc (-u) (neg_nonneg.mpr hu0) (by linarith [neg_le_abs u, hu_abs])
    have h1 := mul_le_mul (Real.abs_cos_le_one (2 * t)) hcos_err (abs_nonneg _) zero_le_one
    have h2 := mul_le_mul (Real.abs_sin_le_one (2 * t)) hsin_err (abs_nonneg _) zero_le_one
    rw [← abs_mul] at h1 h2
    have h1' := neg_abs_le (Real.cos (2 * t) * (Real.cos u - 1))
    have h2' := neg_abs_le (Real.sin (2 * t) * (Real.sin u - u))
    have hu_mul : Real.sin (2 * t) * u = (1 / 10 : ℝ) * Real.sin (2 * t) ^ 2 := by dsimp [u]; ring
    linarith
  have hc_lo : IntervalIntegrable (fun t : ℝ ↦ Real.cos (2 * t) +
      (1 / 10 : ℝ) * Real.sin (2 * t) ^ 2 - 11 / 2000) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hc_hi : IntervalIntegrable (fun t : ℝ ↦
      Real.cos (2 * t) * Real.cos ((1 / 10 : ℝ) * Real.sin (2 * t)) +
        Real.sin (2 * t) * Real.sin ((1 / 10 : ℝ) * Real.sin (2 * t))) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint := intervalIntegral.integral_mono_on Real.two_pi_pos.le hc_lo hc_hi hlow
  have hsin2_sq : (∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin (2 * t) ^ 2) = Real.pi := by
    simp_rw [show ∀ t : ℝ, Real.sin (2 * t) ^ 2 = 1 / 2 - Real.cos ((4 : ℕ) * t) / 2 from fun t ↦ by
      rw [Real.sin_sq_eq_half_sub]; push_cast; ring]
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (by apply Continuous.intervalIntegrable; fun_prop)]
    simp_rw [intervalIntegral.integral_div]
    rw [integral_cos_nat_mul_two_pi 4 (by decide), zero_div, sub_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hlow_int : (∫ t in (0 : ℝ)..(2 * Real.pi), (Real.cos (2 * t) +
      (1 / 10 : ℝ) * Real.sin (2 * t) ^ 2 - 11 / 2000)) = (89 / 1000 : ℝ) * Real.pi := by
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      show (fun t : ℝ ↦ Real.cos (2 * t)) = fun t ↦ Real.cos ((2 : ℕ) * t) by simp,
      integral_cos_nat_mul_two_pi 2 (by decide), zero_add, intervalIntegral.integral_const_mul,
      hsin2_sq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  rw [hlow_int] at hint
  have h2pi_pos := Real.two_pi_pos
  calc (89 / 2000 : ℝ) = (1 / (2 * Real.pi)) * ((89 / 1000 : ℝ) * Real.pi) := by
        field_simp [h2pi_pos.ne']; norm_num
    _ ≤ _ := by gcongr

/-- Positive Wirtinger deficit for `erratumCurve`:
$0 < \int_0^{2\pi} (\|z_0'(t)\|^2 - \|z_0(t)\|^2)\,dt$. -/
theorem erratumCurve_wirtinger_pos :
    0 < ∫ t in (0 : ℝ)..(2 * Real.pi), (‖deriv erratumCurve t‖ ^ 2 - ‖erratumCurve t‖ ^ 2) := by
  have hp := erratumCurve_props
  have hdiff := (TauCeti.hasSum_sq_frequency_mul_sq_fourierCoeffOn Real.two_pi_pos erratumCurve_AC
    erratumCurve_hda erratumCurve_closed erratumCurve_memLp.2).sub
    (hasSum_sq_fourierCoeffOn Real.two_pi_pos erratumCurve_memLp.1)
  have ht : ∀ n : ℤ,
      ((2 * Real.pi * (n : ℝ) / (2 * Real.pi - 0)) ^ 2 *
          ‖fourierCoeffOn Real.two_pi_pos erratumCurve n‖ ^ 2 -
        ‖fourierCoeffOn Real.two_pi_pos erratumCurve n‖ ^ 2) =
      ((n : ℝ) ^ 2 - 1) * ‖fourierCoeffOn Real.two_pi_pos erratumCurve n‖ ^ 2 := fun n ↦ by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'; field_simp [h2pi]; ring
  simp_rw [ht] at hdiff
  have hc0 : fourierCoeffOn Real.two_pi_pos erratumCurve 0 = 0 := by
    rw [fourierCoeffOn_eq_integral]; simp [hp.2.2.2.2]
  have hnn : ∀ n : ℤ, 0 ≤ ((n : ℝ) ^ 2 - 1) * ‖fourierCoeffOn Real.two_pi_pos erratumCurve n‖ ^ 2 :=
    fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [hc0]
      · have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
          have ha := Int.one_le_abs hn
          exact_mod_cast (by nlinarith [sq_abs n] : (1 : ℤ) ≤ n ^ 2)
        exact mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg _)
  have h3 := (hdiff.summable.le_tsum (3 : ℤ) fun n _ ↦ hnn n).trans_eq hdiff.tsum_eq
  have hc3 : (89 / 2000 : ℝ) ≤ 3 * ‖fourierCoeffOn Real.two_pi_pos erratumCurve 3‖ := by
    have hrel : ‖fourierCoeffOn Real.two_pi_pos erratumTangent 3‖ =
        3 * ‖fourierCoeffOn Real.two_pi_pos erratumCurve 3‖ := by
      rw [erratumCurve_fourier_rel 3, norm_mul, norm_mul, norm_I, one_mul]; norm_num
    linarith [erratumTangent_c3_re.trans (Complex.re_le_norm _)]
  have hpos3 : 0 < (((3 : ℤ) : ℝ) ^ 2 - 1) *
      ‖fourierCoeffOn Real.two_pi_pos erratumCurve 3‖ ^ 2 := by
    have : 0 < ‖fourierCoeffOn Real.two_pi_pos erratumCurve 3‖ := by linarith
    positivity
  have hi_dz : IntervalIntegrable (fun t ↦ ‖deriv erratumCurve t‖ ^ 2) volume 0 (2 * Real.pi) :=
    (erratumTangent_cont.norm.pow 2).intervalIntegrable _ _
  have hi_z : IntervalIntegrable (fun t ↦ ‖erratumCurve t‖ ^ 2) volume 0 (2 * Real.pi) :=
    (hp.1.continuous.norm.pow 2).intervalIntegrable _ _
  rw [sub_zero, smul_eq_mul, ← mul_sub, ← intervalIntegral.integral_sub hi_dz hi_z] at h3
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr Real.two_pi_pos)).mp (hpos3.trans_le h3)

/-- Positive signed area of `erratumCurve` (counter-clockwise orientation). -/
theorem erratumCurve_signedArea_pos :
    0 < TauCeti.signedArea erratumCurve 0 (2 * Real.pi) := by
  have hA := (TauCeti.hasSum_mul_sq_fourierCoeffOn_signedArea Real.two_pi_pos erratumCurve_AC
    erratumCurve_hda erratumCurve_closed erratumCurve_memLp.2).mul_left Real.pi⁻¹
  have hT_L2 : MemLp erratumTangent 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    rw [← deriv_erratumCurve]; exact erratumCurve_memLp.2
  have hPT := hasSum_sq_fourierCoeffOn Real.two_pi_pos hT_L2
  have hPT_val : (2 * Real.pi - 0)⁻¹ • ∫ x in (0 : ℝ)..(2 * Real.pi), ‖erratumTangent x‖ ^ 2 = 1 :=
    by simp_rw [erratumTangent_norm]; simp; field_simp [Real.pi_ne_zero]
  rw [hPT_val] at hPT
  have hsum := hA.add hPT
  have hrel : ∀ n : ℤ, ‖fourierCoeffOn Real.two_pi_pos erratumTangent n‖ ^ 2 =
      (n : ℝ) ^ 2 * ‖fourierCoeffOn Real.two_pi_pos erratumCurve n‖ ^ 2 := fun n ↦ by
    rw [erratumCurve_fourier_rel n, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_intCast,
      mul_pow, sq_abs]
  have ht : ∀ n : ℤ,
      Real.pi⁻¹ * (Real.pi * n * ‖fourierCoeffOn Real.two_pi_pos erratumCurve n‖ ^ 2) +
        ‖fourierCoeffOn Real.two_pi_pos erratumTangent n‖ ^ 2 =
      ((n : ℝ) + (n : ℝ) ^ 2) * ‖fourierCoeffOn Real.two_pi_pos erratumCurve n‖ ^ 2 := fun n ↦ by
    rw [hrel n, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]; ring
  simp_rw [ht] at hsum
  have hnn : ∀ n : ℤ, (if n = 1 then 2 * ‖fourierCoeffOn Real.two_pi_pos erratumTangent 1‖ ^ 2
      else 0) ≤ ((n : ℝ) + (n : ℝ) ^ 2) * ‖fourierCoeffOn Real.two_pi_pos erratumCurve n‖ ^ 2 :=
    fun n ↦ by
      split_ifs with hn
      · subst hn; rw [hrel 1]; norm_num
      · exact mul_nonneg (by exact_mod_cast (by nlinarith : (0 : ℤ) ≤ n + n ^ 2)) (sq_nonneg _)
  have hle := hasSum_le hnn (hasSum_ite_eq 1 _) hsum
  have hc1 : (199 / 200 : ℝ) ≤ ‖fourierCoeffOn Real.two_pi_pos erratumTangent 1‖ :=
    erratumTangent_c1_re.trans (Complex.re_le_norm _)
  have hc1_sq : (99 / 100 : ℝ) < ‖fourierCoeffOn Real.two_pi_pos erratumTangent 1‖ ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) hc1 2; linarith
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr Real.pi_pos)).mp (by linarith)

/-- Refutation of the smooth higher-order isoperimetric inequality at `m = 0`:
`smoothThmRHS 0 (2 * π) F erratumCurve < 0` and `erratumCurve` is non-circular. -/
theorem not_smoothThm_ineq_m_zero :
    let F := TauCeti.signedArea erratumCurve 0 (2 * Real.pi)
    smoothThmRHS 0 (2 * Real.pi) F erratumCurve < 0 ∧
      ¬ (0 ≤ smoothThmRHS 0 (2 * Real.pi) F erratumCurve) ∧
      ¬ (∃ b : ℂ, ∀ t, erratumCurve t = b * Complex.exp (Complex.I * t)) := by
  intro F
  have hp := erratumCurve_props; have hc_dz := erratumTangent_cont
  have hi1 : IntervalIntegrable (fun s ↦ ‖erratumCurve s‖ ^ 2) volume 0 (2 * Real.pi) :=
    (hp.1.continuous.norm.pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun s ↦ ‖deriv erratumCurve s‖ ^ 2) volume 0 (2 * Real.pi) :=
    (hc_dz.norm.pow 2).intervalIntegrable _ _
  have hpt : ∀ s : ℝ, ‖erratumCurve s - (((2 * Real.pi / (2 * Real.pi) : ℝ) : ℂ) *
      (-Complex.I * deriv erratumCurve s))‖ ^ 2 =
      ‖erratumCurve s‖ ^ 2 + ‖deriv erratumCurve s‖ ^ 2 - 2 * ((erratumCurve s).re *
        (deriv erratumCurve s).im - (erratumCurve s).im * (deriv erratumCurve s).re) := fun s ↦ by
    have hre_im : (-Complex.I * deriv erratumCurve s).re = (deriv erratumCurve s).im ∧
        (-Complex.I * deriv erratumCurve s).im = -(deriv erratumCurve s).re := by simp
    rw [div_self Real.two_pi_pos.ne', Complex.ofReal_one, one_mul]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      hre_im.1, hre_im.2]; ring
  have hndz : (∫ s in (0 : ℝ)..(2 * Real.pi), ‖deriv erratumCurve s‖ ^ 2) = 2 * Real.pi := by
    simp_rw [hp.2.2.2.1]; simp
  have harea : (∫ s in (0 : ℝ)..(2 * Real.pi), ((erratumCurve s).re * (deriv erratumCurve s).im -
      (erratumCurve s).im * (deriv erratumCurve s).re)) = 2 * F := by
    dsimp [F]; rw [TauCeti.signedArea_def]; ring
  have hint_norm : (∫ s in (0 : ℝ)..(2 * Real.pi), ‖erratumCurve s - (((2 * Real.pi /
      (2 * Real.pi) : ℝ) : ℂ) * (-Complex.I * deriv erratumCurve s))‖ ^ 2) =
      (∫ s in (0 : ℝ)..(2 * Real.pi), ‖erratumCurve s‖ ^ 2) +
        (∫ s in (0 : ℝ)..(2 * Real.pi), ‖deriv erratumCurve s‖ ^ 2) - 4 * F := by
    have hi3 : IntervalIntegrable (fun s ↦ 2 * ((erratumCurve s).re * (deriv erratumCurve s).im -
        (erratumCurve s).im * (deriv erratumCurve s).re)) volume 0 (2 * Real.pi) :=
      (((Complex.continuous_re.comp hp.1.continuous).mul (Complex.continuous_im.comp hc_dz)).sub
        ((Complex.continuous_im.comp hp.1.continuous).mul
          (Complex.continuous_re.comp hc_dz))).const_mul 2 |>.intervalIntegrable _ _
    calc (∫ s in (0 : ℝ)..(2 * Real.pi), ‖erratumCurve s - (((2 * Real.pi /
          (2 * Real.pi) : ℝ) : ℂ) * (-Complex.I * deriv erratumCurve s))‖ ^ 2)
        = ∫ s in (0 : ℝ)..(2 * Real.pi), (‖erratumCurve s‖ ^ 2 + ‖deriv erratumCurve s‖ ^ 2 -
            2 * ((erratumCurve s).re * (deriv erratumCurve s).im -
              (erratumCurve s).im * (deriv erratumCurve s).re)) :=
          intervalIntegral.integral_congr fun s _ ↦ hpt s
      _ = _ := by rw [intervalIntegral.integral_sub (hi1.add hi2) hi3,
          intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, harea]; ring
  have hrhs : smoothThmRHS 0 (2 * Real.pi) F erratumCurve = -(1 / 2 : ℝ) *
      ∫ t in (0 : ℝ)..(2 * Real.pi), (‖deriv erratumCurve t‖ ^ 2 - ‖erratumCurve t‖ ^ 2) := by
    rw [smoothThmRHS_def, show (Finset.Icc (1 : ℕ) (0 - 1)) = ∅ by decide, Finset.sum_empty,
      zero_sub]
    have hint1 : (∫ s in (0 : ℝ)..(2 * Real.pi), ‖erratumCurve s -
        ((1 : ℝ) : ℂ) * (-Complex.I * deriv erratumCurve s)‖ ^ 2) =
        (∫ s in (0 : ℝ)..(2 * Real.pi), ‖erratumCurve s‖ ^ 2) +
          (∫ s in (0 : ℝ)..(2 * Real.pi), ‖deriv erratumCurve s‖ ^ 2) - 4 * F := by
      simpa only [div_self Real.two_pi_pos.ne'] using hint_norm
    rw [div_self Real.two_pi_pos.ne', one_mul, hint1, hndz,
      intervalIntegral.integral_sub hi2 hi1, hndz]
    simp only [pow_zero, Nat.zero_sub, Nat.factorial_zero, zero_add, Nat.factorial_one,
      Nat.cast_one, mul_one]; field_simp [Real.pi_ne_zero]; ring
  have hlt : smoothThmRHS 0 (2 * Real.pi) F erratumCurve < 0 := by
    rw [hrhs]; linarith [erratumCurve_wirtinger_pos]
  refine ⟨hlt, not_le_of_gt hlt, ?_⟩; rintro ⟨b, hb⟩
  have hdz : ∀ t, deriv erratumCurve t = b * Complex.I * Complex.exp (Complex.I * t) := fun t ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ b * Complex.exp (Complex.I * (s : ℂ)))
        (b * Complex.I * Complex.exp (Complex.I * t)) t := by
      simpa only [mul_assoc] using ((hasDerivAt_exp_I_mul t).const_mul b)
    rw [show erratumCurve = fun s : ℝ ↦ b * Complex.exp (Complex.I * (s : ℂ)) from funext hb,
      hd.deriv]
  have hzero : (∫ t in (0 : ℝ)..(2 * Real.pi),
      (‖deriv erratumCurve t‖ ^ 2 - ‖erratumCurve t‖ ^ 2)) = 0 := by
    have hpt0 : ∀ t : ℝ, ‖deriv erratumCurve t‖ ^ 2 - ‖erratumCurve t‖ ^ 2 = 0 := fun t ↦ by
      rw [hdz t, hb t, norm_mul, norm_mul, norm_I, mul_one, ← norm_mul, sub_self]
    simp_rw [hpt0]; simp
  linarith [erratumCurve_wirtinger_pos]

/-- Refutation of the smooth higher-order Wirtinger equality characterization at `m = 0`:
$z(t) = e^{it}$ satisfies $0 = \int_0^{2\pi} (|z'|^2 - |z|^2)\,dt$ yet is not a sum over
$1 \le |n| \le 0$. -/
theorem not_propHigher_equality_m_zero :
    let z : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * t)
    (∏ j ∈ Finset.Icc (2 : ℕ) 0, ((1 : ℝ) - (j : ℝ) ^ 2)) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), (‖deriv z t‖ ^ 2 - ‖z t‖ ^ 2) = 0 ∧
      ¬ (∃ a : ℤ → ℂ, ∀ t : ℝ, z t = ∑ n ∈ (Finset.Icc (-0 : ℤ) 0).filter (· ≠ 0),
        a n * Complex.exp (Complex.I * n * t)) := by
  intro z; refine ⟨?_, ?_⟩
  · have hpt : ∀ t : ℝ, ‖deriv z t‖ ^ 2 - ‖z t‖ ^ 2 = 0 := fun t ↦ by
      rw [(hasDerivAt_exp_I_mul t).deriv]; simp [z]
    simp_rw [hpt]; simp
  · rintro ⟨a, ha⟩; have h0 := ha 0
    rw [show (Finset.Icc (-0 : ℤ) 0).filter (· ≠ 0) = ∅ by decide, Finset.sum_empty] at h0
    simp [z] at h0

/-! ### Erratum 3: Omission of `1 ≤ m` and convexity in higher-order Chernoff inequality -/

/-- Generalized width function $w_k(\theta) = \sum_{j=0}^{k-1} h(\theta + 2j\pi / k)$. -/
noncomputable def generalizedWidth (k : ℕ) (h : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, h (θ + 2 * (j : ℝ) * Real.pi / k)

/-- Definitional unfolding of `IsoperimetricErrata.generalizedWidth`. -/
theorem generalizedWidth_def (k : ℕ) (h : ℝ → ℝ) (θ : ℝ) :
    generalizedWidth k h θ = ∑ j ∈ Finset.range k, h (θ + 2 * (j : ℝ) * Real.pi / k) := rfl

/-- Generalized Chernoff shift operator
$T_k[h](\theta) = \frac{1}{k}\sum_{j=1}^k h(\theta + (2j - 1)\pi / k)$. -/
noncomputable def chernoffShiftOp (k : ℕ) (h : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 k, h (θ + (2 * (j : ℝ) - 1) * Real.pi / k)

/-- Definitional unfolding of `IsoperimetricErrata.chernoffShiftOp`. -/
theorem chernoffShiftOp_def (k : ℕ) (h : ℝ → ℝ) (θ : ℝ) : chernoffShiftOp k h θ =
    (k : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 k, h (θ + (2 * (j : ℝ) - 1) * Real.pi / k) := rfl

/-- Algebraic area functional $F[\beta] = \frac{1}{2}\int_0^{2\pi} (h^2 - (h')^2)\,d\theta$. -/
noncomputable def algArea (h : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (h θ ^ 2 - deriv h θ ^ 2)

/-- Definitional unfolding of `IsoperimetricErrata.algArea`. -/
theorem algArea_def (h : ℝ → ℝ) :
    algArea h = (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (h θ ^ 2 - deriv h θ ^ 2) := rfl

/-- Algebraic mixed area functional
$F[\beta_1, \beta_2] = \frac{1}{2}\int_0^{2\pi} (h_1 h_2 - h_1' h_2')\,d\theta$. -/
noncomputable def algMixedArea (h₁ h₂ : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (h₁ θ * h₂ θ - deriv h₁ θ * deriv h₂ θ)

/-- Definitional unfolding of `IsoperimetricErrata.algMixedArea`. -/
theorem algMixedArea_def (h₁ h₂ : ℝ → ℝ) : algMixedArea h₁ h₂ =
    (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (h₁ θ * h₂ θ - deriv h₁ θ * deriv h₂ θ) := rfl

/-- Verbatim even-$m$ right-hand side of the generalized Chernoff isoperimetric inequality. -/
noncomputable def chernoffEvenRHS (k m : ℕ) (h : ℝ → ℝ) : ℝ :=
  (∑ r ∈ Finset.range m,
    (Nat.choose (m - 1) r : ℝ) * (-1 : ℝ) ^ r * algArea (iteratedDeriv r h)) +
  (2 * (k : ℝ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi / k), generalizedWidth k h θ ^ 2 +
  (∑ j ∈ (Finset.Icc 1 (m - 1)).filter Even, (Nat.choose m j : ℝ) * ∑ r ∈ Finset.range m,
    (-1 : ℝ) ^ r * (Nat.choose (m - 1 - j) r : ℝ) * algMixedArea (iteratedDeriv r h)
      (iteratedDeriv r (chernoffShiftOp k (chernoffShiftOp k h)))) -
  (∑ j ∈ (Finset.Icc 1 (m - 1)).filter Odd, (Nat.choose m j : ℝ) * ∑ r ∈ Finset.range m,
    (-1 : ℝ) ^ r * (Nat.choose (m - 1 - j) r : ℝ) * algMixedArea (iteratedDeriv r h)
      (iteratedDeriv r (chernoffShiftOp k h)))

/-- Definitional unfolding of `IsoperimetricErrata.chernoffEvenRHS`. -/
theorem chernoffEvenRHS_def (k m : ℕ) (h : ℝ → ℝ) : chernoffEvenRHS k m h =
    (∑ r ∈ Finset.range m,
      (Nat.choose (m - 1) r : ℝ) * (-1 : ℝ) ^ r * algArea (iteratedDeriv r h)) +
    (2 * (k : ℝ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi / k), generalizedWidth k h θ ^ 2 +
    (∑ j ∈ (Finset.Icc 1 (m - 1)).filter Even, (Nat.choose m j : ℝ) * ∑ r ∈ Finset.range m,
      (-1 : ℝ) ^ r * (Nat.choose (m - 1 - j) r : ℝ) * algMixedArea (iteratedDeriv r h)
        (iteratedDeriv r (chernoffShiftOp k (chernoffShiftOp k h)))) -
    (∑ j ∈ (Finset.Icc 1 (m - 1)).filter Odd, (Nat.choose m j : ℝ) * ∑ r ∈ Finset.range m,
      (-1 : ℝ) ^ r * (Nat.choose (m - 1 - j) r : ℝ) * algMixedArea (iteratedDeriv r h)
        (iteratedDeriv r (chernoffShiftOp k h))) := rfl

/-- Exact evaluation at `m = 0`, `k = 2`, `h ≡ 1` (unit circle): `chernoffEvenRHS = π`. -/
theorem chernoffEvenRHS_two_zero_const_one :
    chernoffEvenRHS 2 0 (fun _ ↦ (1 : ℝ)) = Real.pi := by
  rw [chernoffEvenRHS_def, show (Finset.Icc (1 : ℕ) (0 - 1)).filter Even = ∅ by decide,
    show (Finset.Icc (1 : ℕ) (0 - 1)).filter Odd = ∅ by decide,
    Finset.range_zero, Finset.sum_empty, zero_add, Finset.sum_empty, Finset.sum_empty]
  simp only [add_zero, sub_zero]
  have hw : ∀ θ : ℝ, generalizedWidth 2 (fun _ ↦ (1 : ℝ)) θ = 2 := fun θ ↦ by
    rw [generalizedWidth_def, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  simp_rw [hw]; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; norm_num; ring

/-- Refutation of the circle equality biconditional in the generalized Chernoff isoperimetric
inequality when `1 ≤ m` is omitted: the unit circle (`h ≡ 1`) satisfies `h > 0`, `2π`-periodicity,
smoothness, and `h'' + h = 1 > 0`, yet `chernoffEvenRHS 2 0 (fun _ ↦ 1) = π > 0`. -/
theorem not_chernoff_m_zero_circle_equality_iff :
    (∀ θ, (0 : ℝ) < (fun _ : ℝ ↦ (1 : ℝ)) θ) ∧ Function.Periodic (fun _ : ℝ ↦ (1 : ℝ))
      (2 * Real.pi) ∧ ContDiff ℝ ⊤ (fun _ : ℝ ↦ (1 : ℝ)) ∧
      (∀ θ, 0 < deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) θ + 1) ∧
      0 < chernoffEvenRHS 2 0 (fun _ ↦ (1 : ℝ)) ∧
      chernoffEvenRHS 2 0 (fun _ ↦ (1 : ℝ)) ≠ 0 :=
  ⟨fun _ ↦ zero_lt_one, fun _ ↦ rfl, contDiff_const, fun _ ↦ by simp,
    by rw [chernoffEvenRHS_two_zero_const_one]; exact Real.pi_pos,
    by rw [chernoffEvenRHS_two_zero_const_one]; exact Real.pi_ne_zero⟩

/-- Smooth regular simple closed non-convex peanut curve
$\gamma(t) = (1 + \frac{1}{2}\cos(2t)) e^{it}$ in $\mathbb{C}$. -/
noncomputable def peanutCurve (t : ℝ) : ℂ :=
  ((1 + (1 / 2 : ℝ) * Real.cos (2 * t) : ℝ) : ℂ) * Complex.exp (Complex.I * t)

/-- Definitional unfolding of `IsoperimetricErrata.peanutCurve`. -/
theorem peanutCurve_def (t : ℝ) : peanutCurve t =
    ((1 + (1 / 2 : ℝ) * Real.cos (2 * t) : ℝ) : ℂ) * Complex.exp (Complex.I * t) := rfl

private lemma peanutRadius_pos (t : ℝ) : (1 / 2 : ℝ) ≤ 1 + (1 / 2 : ℝ) * Real.cos (2 * t) := by
  linarith [Real.neg_one_le_cos (2 * t)]

private lemma hasDerivAt_peanutRadius (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 + (1 / 2 : ℝ) * Real.cos (2 * s)) (-Real.sin (2 * t)) t := by
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t :=
    ((hasDerivAt_id' t).const_mul (2 : ℝ)).congr_deriv (by ring)
  exact ((hasDerivAt_const t (1 : ℝ)).add
    (((Real.hasDerivAt_cos (2 * t)).comp t h2).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)

private lemma hasDerivAt_peanutCurve (t : ℝ) : HasDerivAt peanutCurve
    ((((-Real.sin (2 * t) : ℝ) : ℂ) +
        Complex.I * ((1 + (1 / 2 : ℝ) * Real.cos (2 * t) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * t)) t := by
  refine (((hasDerivAt_peanutRadius t).ofReal_comp).mul (hasDerivAt_exp_I_mul t)).congr_deriv ?_
  push_cast; ring

private lemma hasDerivAt_deriv_peanutCurve (t : ℝ) :
    HasDerivAt (deriv peanutCurve)
      ((((-2 * Real.cos (2 * t) - (1 + (1 / 2 : ℝ) * Real.cos (2 * t)) : ℝ) : ℂ) +
          2 * Complex.I * ((-Real.sin (2 * t) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * t)) t := by
  rw [show deriv peanutCurve = fun s ↦ ((((-Real.sin (2 * s) : ℝ) : ℂ) +
      Complex.I * ((1 + (1 / 2 : ℝ) * Real.cos (2 * s) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * s)) from funext fun s ↦ (hasDerivAt_peanutCurve s).deriv]
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t :=
    ((hasDerivAt_id' t).const_mul (2 : ℝ)).congr_deriv (by ring)
  have hdr := (((Real.hasDerivAt_sin (2 * t)).comp t h2).neg).congr_deriv
    (by ring : -(Real.cos (2 * t) * 2) = -2 * Real.cos (2 * t)) |>.ofReal_comp
  have hr := (hasDerivAt_peanutRadius t).ofReal_comp.const_mul Complex.I
  refine ((hdr.add hr).mul (hasDerivAt_exp_I_mul t)).congr_deriv ?_
  simp only [Pi.add_apply, Pi.neg_apply, Function.comp_apply]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- `peanutCurve` is smooth ($C^\omega$, hence $C^\infty$). -/
theorem peanutCurve_contDiff : ContDiff ℝ ⊤ peanutCurve :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))))).mul
    (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))

/-- `peanutCurve` is $2\pi$-periodic. -/
theorem peanutCurve_periodic : Function.Periodic peanutCurve (2 * Real.pi) := fun t ↦ by
  simp only [peanutCurve_def]
  have hcos : Real.cos (2 * (t + 2 * Real.pi)) = Real.cos (2 * t) := by
    rw [show 2 * (t + 2 * Real.pi) = (2 * t + 2 * Real.pi) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi]
  have hexp : Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * t) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add,
      show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, mul_one]
  rw [hcos, hexp]

/-- `peanutCurve` is injective on `[0, 2π)` (simple closed curve). -/
theorem peanutCurve_injOn : Set.InjOn peanutCurve (Set.Ico 0 (2 * Real.pi)) := by
  intro s hs t ht heq
  have hnorm : ‖peanutCurve s‖ = ‖peanutCurve t‖ := congrArg norm heq
  have hnorm_eq : ∀ u : ℝ, ‖peanutCurve u‖ = 1 + (1 / 2 : ℝ) * Real.cos (2 * u) := fun u ↦ by
    rw [peanutCurve_def, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [peanutRadius_pos u]),
      show Complex.I * (u : ℂ) = ((u : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hnorm_eq s, hnorm_eq t] at hnorm
  have hr_ne : ((1 + (1 / 2 : ℝ) * Real.cos (2 * s) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [peanutRadius_pos s])
  have hexp : Complex.exp (Complex.I * s) = Complex.exp (Complex.I * t) :=
    mul_left_cancel₀ hr_ne (by simpa only [peanutCurve_def, ← hnorm] using heq)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hlhs : (-Complex.I * (Complex.I * (s : ℂ))).re = s := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, Complex.ofReal_re]
  have hrhs : (-Complex.I * (Complex.I * (t : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I))).re =
      t + (k : ℝ) * (2 * Real.pi) := by
    calc (-Complex.I * (Complex.I * (t : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I))).re
        = (-(Complex.I * Complex.I) * ((t : ℂ) + 2 * (Real.pi : ℂ) * (k : ℂ))).re := by
          congr 1; ring
      _ = ((t + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ).re := by
          rw [Complex.I_mul_I]; congr 1; push_cast; ring
      _ = t + (k : ℝ) * (2 * Real.pi) := Complex.ofReal_re _
  have hre : s = t + (k : ℝ) * (2 * Real.pi) := by
    rw [← hlhs, ← hrhs]; exact congrArg (fun z : ℂ ↦ (-Complex.I * z).re) hk
  have hk0 : k = 0 := by
    by_contra hk_ne
    rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
      nlinarith [hs.1, ht.2, Real.pi_pos]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hk_pos
      nlinarith [hs.2, ht.1, Real.pi_pos]
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hre; exact hre

/-- `peanutCurve` is regular everywhere (`deriv peanutCurve t ≠ 0` for all `t`). -/
theorem peanutCurve_deriv_ne_zero (t : ℝ) : deriv peanutCurve t ≠ 0 := by
  rw [(hasDerivAt_peanutCurve t).deriv]
  refine mul_ne_zero (fun h0 ↦ ?_) (Complex.exp_ne_zero _)
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add, Complex.zero_im] at him
  linarith [peanutRadius_pos t]

/-- `peanutCurve` has strictly negative signed turning curvature at $t = \pi / 2$. -/
theorem peanutCurve_signedCurvature_pi_div_two_neg :
    (deriv peanutCurve (Real.pi / 2)).re * (deriv (deriv peanutCurve) (Real.pi / 2)).im -
      (deriv peanutCurve (Real.pi / 2)).im * (deriv (deriv peanutCurve) (Real.pi / 2)).re < 0 := by
  have hd1 := (hasDerivAt_peanutCurve (Real.pi / 2)).deriv
  have hd2 := (hasDerivAt_deriv_peanutCurve (Real.pi / 2)).deriv
  have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [hd1, hd2, hexp, show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, Real.cos_pi]
  norm_num

/-- Non-convexity counterexample for smooth simple closed plane curves: `peanutCurve` is smooth,
$2\pi$-periodic, simple, and regular, yet has strictly negative turning curvature at $\pi / 2$. -/
theorem exists_smooth_simple_closed_not_convex :
    ∃ γ : ℝ → ℂ, ContDiff ℝ ⊤ γ ∧ Function.Periodic γ (2 * Real.pi) ∧
      Set.InjOn γ (Set.Ico 0 (2 * Real.pi)) ∧ (∀ t, deriv γ t ≠ 0) ∧
      (deriv γ (Real.pi / 2)).re * (deriv (deriv γ) (Real.pi / 2)).im -
        (deriv γ (Real.pi / 2)).im * (deriv (deriv γ) (Real.pi / 2)).re < 0 :=
  ⟨peanutCurve, peanutCurve_contDiff, peanutCurve_periodic, peanutCurve_injOn,
    peanutCurve_deriv_ne_zero, peanutCurve_signedCurvature_pi_div_two_neg⟩

/-! ### Erratum 4: Omission of `1 ≤ m` (`2 ≤ m`) in Section 5 (`m = 0`) -/

private lemma two_mul_I_mul_sin_pi_div_four_mul_exp :
    2 * Complex.I * Real.sin (Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4) =
      Complex.I - 1 := by
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ) / 4) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show Complex.I * (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
  rw [hexp, Real.sin_pi_div_four]
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  calc
    2 * Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
        (((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I)
      = ((Real.sqrt 2 : ℂ) ^ 2 / 2) * (Complex.I + Complex.I ^ 2) := by push_cast; ring
    _ = (2 / 2) * (Complex.I + -1) := by rw [hsq, Complex.I_sq]
    _ = Complex.I - 1 := by ring

/-- Refutation of the negative sign claim for `S_{m,0}` at even `m = 0`, `k = 4`: `0` is even and
`0 ≤ 4 / 2`, yet $S_{0,0} = 4^{-1} \prod_{j=2}^0 (\sin^2(\pi/4) - \sin^2(j\pi/4)) = 1/4 > 0$. -/
theorem not_remark_coeffSZero_neg_even_m_zero :
    Even (0 : ℕ) ∧ 0 ≤ 4 / 2 ∧
      (4 : ℝ) ^ ((0 : ℤ) - 1) *
          ∏ j ∈ Finset.Icc (2 : ℕ) 0,
            (Real.sin (Real.pi / 4) ^ 2 - Real.sin ((j : ℝ) * Real.pi / 4) ^ 2) =
        1 / 4 ∧
      0 < (4 : ℝ) ^ ((0 : ℤ) - 1) *
        ∏ j ∈ Finset.Icc (2 : ℕ) 0,
          (Real.sin (Real.pi / 4) ^ 2 - Real.sin ((j : ℝ) * Real.pi / 4) ^ 2) := by
  have hval :
      (4 : ℝ) ^ ((0 : ℤ) - 1) *
          ∏ j ∈ Finset.Icc (2 : ℕ) 0,
            (Real.sin (Real.pi / 4) ^ 2 - Real.sin ((j : ℝ) * Real.pi / 4) ^ 2) =
        1 / 4 := by
    rw [Finset.Icc_eq_empty (by decide), Finset.prod_empty]
    norm_num
  exact ⟨⟨0, rfl⟩, by decide, hval, by rw [hval]; norm_num⟩

/-- Refutation of the discrete higher-order isoperimetric equality characterization at `m = 0`:
on `Fin 4`, $z_j = i^j$ satisfies `0 ≤ 4 / 2` and zero sum, attains equality for every
`s₀ : ℝ`, yet has `fourierCoeff 4 z ⟨1, _⟩ = 1 ≠ 0` (`0 < 1 < 4 - 0`). -/
theorem not_thmDiscreteHigher_eq_iff_m_zero :
    let z : Fin 4 → ℂ := fun j ↦ Complex.I ^ (j : ℕ)
    0 ≤ 4 / 2 ∧ ∑ j : Fin 4, z j = 0 ∧
      (∀ s₀ : ℝ,
        2 * s₀ * Real.cos (Real.pi / 4) ^ 2 *
            (DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z) -
              4 * Real.tan (Real.pi / 4) *
                (-(1 / 2 : ℝ) * (DiscreteFourier.finInner z (DiscreteFourier.cycDiff z)).im)) -
          s₀ * DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z -
            (2 * Complex.I * Real.sin (Real.pi / 4) *
              Complex.exp (Complex.I * Real.pi / 4)) • z) +
          ∑ l ∈ Finset.Icc 1 (0 - 1), DiscreteFourier.coeffS 4 0 l *
            DiscreteFourier.finL2Sq (DiscreteFourier.iterCycDiff (l - 1)
              (DiscreteFourier.cycShiftRight (DiscreteFourier.iterCycDiff 2 z) +
                (4 * Real.sin (Real.pi / 4) ^ 2 : ℂ) • z)) = 0) ∧
      0 < 1 ∧ 1 < 4 - 0 ∧
      DiscreteFourier.fourierCoeff 4 z ⟨1, by decide⟩ = 1 ∧
      DiscreteFourier.fourierCoeff 4 z ⟨1, by decide⟩ ≠ 0 := by
  intro z
  have homega1 : DiscreteFourier.omega 4 1 = Complex.I := by
    rw [DiscreteFourier.omega_apply,
      show (2 : ℂ) * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hz_reg : z = DiscreteFourier.regularKgon 4 1 := by
    ext j
    rw [DiscreteFourier.regularKgon_apply, one_mul, DiscreteFourier.omega_apply,
      show (2 : ℂ) * Real.pi * Complex.I * ((j : ℕ) : ℂ) / ((4 : ℕ) : ℂ) =
        (j : ℕ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [z]
  have hcyc : DiscreteFourier.cycDiff z = (Complex.I - 1) • z := by
    rw [hz_reg, DiscreteFourier.cycDiff_regularKgon, homega1]
  have hz_l2 : DiscreteFourier.finL2Sq z = 4 := by
    rw [DiscreteFourier.finL2Sq_apply, Fin.sum_univ_four]
    simp [z]
    norm_num
  have hS_P : DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z) = 8 := by
    have hn : ‖Complex.I - 1‖ ^ 2 = 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      norm_num
    rw [hcyc, DiscreteFourier.finL2Sq_smul, hz_l2, hn]
    norm_num
  have hF_P :
      -(1 / 2 : ℝ) * (DiscreteFourier.finInner z (DiscreteFourier.cycDiff z)).im = 2 := by
    have hzz : DiscreteFourier.finInner z z = 4 := by
      rw [← DiscreteFourier.finL2Sq_eq_finInner, hz_l2]
      norm_num
    rw [hcyc, DiscreteFourier.finInner_smul_right, hzz]
    simp
    norm_num
  have hreg : DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z -
      (2 * Complex.I * Real.sin (Real.pi / 4) *
        Complex.exp (Complex.I * Real.pi / 4)) • z) = 0 := by
    rw [hcyc, two_mul_I_mul_sin_pi_div_four_mul_exp, sub_self, DiscreteFourier.finL2Sq_eq_zero_iff]
  have hhigh : ∑ l ∈ Finset.Icc 1 (0 - 1), DiscreteFourier.coeffS 4 0 l *
      DiscreteFourier.finL2Sq (DiscreteFourier.iterCycDiff (l - 1)
        (DiscreteFourier.cycShiftRight (DiscreteFourier.iterCycDiff 2 z) +
          (4 * Real.sin (Real.pi / 4) ^ 2 : ℂ) • z)) = 0 := by
    rw [show Finset.Icc (1 : ℕ) (0 - 1) = ∅ by decide, Finset.sum_empty]
  have hfc : DiscreteFourier.fourierCoeff 4 z ⟨1, by decide⟩ = 1 := by
    rw [hz_reg]
    simpa using DiscreteFourier.fourierCoeff_regularKgon (by decide : 1 ≤ 4) (1 : Fin 4)
      ⟨1, by decide⟩
  refine ⟨by decide, ?_, ?_, by decide, by decide, hfc, by rw [hfc]; exact one_ne_zero⟩
  · simp [z, Fin.sum_univ_four, pow_succ]
  · intro s₀
    rw [hS_P, hF_P, Real.tan_pi_div_four, hreg, hhigh]
    ring

/-- Refutation of the even-`m` polygonal perimeter upper bound when `2 ≤ m` (`1 ≤ m`) is omitted:
on `Fin 4`, $z_j = (-1)^j$ satisfies `Even 0`, `0 ≤ 4 / 2`, and zero sum, yet the RHS `32`
is strictly less than the LHS `64`. -/
theorem not_corDiscreteHigher_even_m_zero :
    let z : Fin 4 → ℂ := fun j ↦ (-1 : ℂ) ^ (j : ℕ)
    Even (0 : ℕ) ∧ 0 ≤ 4 / 2 ∧ ∑ j : Fin 4, z j = 0 ∧
      4 * DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z -
        (2 * Complex.I * Real.sin (Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) • z) <
      2 * Real.cos (Real.pi / 4) ^ 2 *
        ((∑ j : Fin 4, ‖DiscreteFourier.cycDiff z j‖) ^ 2 -
          4 * (4 : ℝ) * Real.tan (Real.pi / 4) *
            (-(1 / 2 : ℝ) * (DiscreteFourier.finInner z (DiscreteFourier.cycDiff z)).im)) := by
  intro z
  have homega2 : DiscreteFourier.omega 4 2 = -1 := by
    rw [DiscreteFourier.omega_apply,
      show (2 : ℂ) * Real.pi * Complex.I * ((2 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) =
        Real.pi * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  have hz_reg : z = DiscreteFourier.regularKgon 4 2 := by
    ext j
    rw [DiscreteFourier.regularKgon_apply, DiscreteFourier.omega_apply,
      show (2 : ℂ) * Real.pi * Complex.I * ((2 * j.1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) =
        (j : ℕ) * (Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hcyc : DiscreteFourier.cycDiff z = (-2 : ℂ) • z := by
    rw [hz_reg, DiscreteFourier.cycDiff_regularKgon, homega2]
    norm_num
  have hz_l2 : DiscreteFourier.finL2Sq z = 4 := by
    rw [DiscreteFourier.finL2Sq_apply, Fin.sum_univ_four]
    simp [z]
    norm_num
  have hrhs : 4 * DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z -
      (2 * Complex.I * Real.sin (Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) • z) =
      32 := by
    have hn : ‖(-1 - Complex.I : ℂ)‖ ^ 2 = 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      norm_num
    rw [hcyc, two_mul_I_mul_sin_pi_div_four_mul_exp, ← sub_smul,
      show (-2 : ℂ) - (Complex.I - 1) = -1 - Complex.I by ring,
      DiscreteFourier.finL2Sq_smul, hz_l2, hn]
    norm_num
  have hlhs : 2 * Real.cos (Real.pi / 4) ^ 2 *
      ((∑ j : Fin 4, ‖DiscreteFourier.cycDiff z j‖) ^ 2 -
        4 * (4 : ℝ) * Real.tan (Real.pi / 4) *
          (-(1 / 2 : ℝ) * (DiscreteFourier.finInner z (DiscreteFourier.cycDiff z)).im)) =
      64 := by
    have hL : ∑ j : Fin 4, ‖DiscreteFourier.cycDiff z j‖ = 8 := by
      rw [hcyc, Fin.sum_univ_four]
      simp [z]
      norm_num
    have hF : (DiscreteFourier.finInner z (DiscreteFourier.cycDiff z)).im = 0 := by
      have hzz : DiscreteFourier.finInner z z = 4 := by
        rw [← DiscreteFourier.finL2Sq_eq_finInner, hz_l2]
        norm_num
      rw [hcyc, DiscreteFourier.finInner_smul_right, hzz]
      simp
    rw [hL, hF, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨⟨0, rfl⟩, by decide, ?_, ?_⟩
  · simp [z, Fin.sum_univ_four]
    norm_num
  · rw [hrhs, hlhs]
    norm_num

end Papers.arxiv_2111_13352.IsoperimetricErrata
