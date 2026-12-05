module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser,
   "Asymptotic expansion of Fourier coefficients of reciprocals of Eisenstein series",
   arXiv:2101.07309, https://arxiv.org/abs/2101.07309, DOI:
   https://doi.org/10.1007/s11139-022-00563-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07309.Defs
public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.RingTheory.PowerSeries.Radius

import PaperLib.Analysis.Complex.PolarAsymptotics.Basic
import PaperLib.NumberTheory.ModularForms.EisensteinZeros.SpecialValues
import TauCeti.Analysis.Contour.Residue.Quotient

/-!
# Reciprocals of Eisenstein Series of Weight $k \equiv 2 \pmod{4}$

Formalization of Theorem 1, Corollary 1, and Section 3.1 of
Bernhard Heim and Markus Neuhauser, *Asymptotic expansion of Fourier coefficients of reciprocals
of Eisenstein series* (`arXiv:2101.07309`).

For $k \ge 2$ with $k \equiv 2 \pmod 4$, Euler's positivity $B_k > 0$ and the convolution
recurrence imply $\beta_k(n) > 0$ for all $n \ge 0$. For $k \ge 4$ with $k \equiv 2 \pmod 4$,
$q_i = e^{-2\pi}$ is the unique minimal-modulus (and simple) zero of $\mathrm{E}_k(q)$ in the
open unit $q$-disc, giving convergence radius $q_i$, residue $q_i / \Theta(\mathrm{E}_k)(q_i)$,
asymptotic $\beta_k(n) \sim -\Theta(\mathrm{E}_k)(q_i)^{-1}\,q_i^{-n}$, and ratio limits
$\beta_k(n)/\beta_k(n+1) \to q_i$, $\beta_6(n)/\beta_{10}(n) \to E_4(i)$,
$\beta_{10}(n)/\beta_{14}(n) \to E_4(i)$, and $\beta_{4\ell - 2}(n)/\beta_{4\ell + 2}(n)$, all
proved under standard Lean axioms.

## Main declarations

(All declarations live inside `namespace Papers.arxiv_2101_07309`.)

* **Positivity & nonvanishing** ($k \ge 2$, $k \equiv 2 \pmod 4$):
  `eisensteinRecipReal_pos_of_mod_four_eq_two`, `eisensteinRecipReal_ne_zero_of_mod_four_eq_two`,
  `eisensteinRecipCoeff_ne_zero_of_mod_four_eq_two`.
* **Simple minimal zero at $q_i = e^{-2\pi}$**:
  `cuspFunction_E_at_qI_of_mod_four_eq_two`,
  `deriv_cuspFunction_E_at_qI_ne_zero_of_mod_four_eq_two`,
  `thetaComplex_cuspFunction_E_at_qI_ne_zero_of_mod_four_eq_two`,
  `thetaComplex_cuspFunction_E_at_qI_eq_ofReal_re`,
  `thetaComplex_cuspFunction_E_at_qI_re_ne_zero`, `residue_inv_cuspFunction_E_at_qI`.
* **Convergence radius, $q$-expansion & asymptotic expansion**:
  `eisensteinRecipSeries_radius_of_mod_four_eq_two`,
  `hasSum_eisensteinRecipCoeff_of_mod_four_eq_two`,
  `tendsto_eisensteinRecipCoeff_mul_qI_pow_add_inv_theta`,
  `tendsto_eisensteinRecipReal_mul_qI_pow_add_inv_theta`,
  `tendsto_eisensteinRecipCoeff_asymptotic_of_mod_four_eq_two`,
  `tendsto_eisensteinRecipReal_asymptotic_of_mod_four_eq_two`, `th1`.
* **Successive and cross-weight coefficient ratios**:
  `cor1_coeff_ratio_succ`, `cor1_ratio_succ`, `tendsto_eisensteinRecipCoeff_div_of_mod_four_eq_two`,
  `tendsto_eisensteinRecipReal_div_of_mod_four_eq_two`, `cor1_extract_six_ten`,
  `cor1_extract_six_ten_gamma`, `cor1_extract_six_ten_real`, `cor1_extract_six_ten_real_gamma`,
  `cor1_extract_ten_fourteen`, `cor1_extract_ten_fourteen_gamma`, `cor1_extract_ten_fourteen_real`,
  `cor1_extract_ten_fourteen_real_gamma`, `cor1_general_ratio`, `cor1_general_real_ratio`.

## Source correspondence

* Section 2 & Section 3.1:
  * Theorem 1: `eisensteinRecipSeries_radius_of_mod_four_eq_two`,
    `hasSum_eisensteinRecipCoeff_of_mod_four_eq_two`,
    `tendsto_eisensteinRecipCoeff_mul_qI_pow_add_inv_theta`,
    `tendsto_eisensteinRecipReal_mul_qI_pow_add_inv_theta`,
    `tendsto_eisensteinRecipCoeff_asymptotic_of_mod_four_eq_two`,
    `tendsto_eisensteinRecipReal_asymptotic_of_mod_four_eq_two`, `th1`.
  * Corollary 1:
    `cor1_coeff_ratio_succ`, `cor1_ratio_succ`, `cor1_extract_six_ten`,
    `cor1_extract_six_ten_gamma`, `cor1_extract_six_ten_real`, `cor1_extract_six_ten_real_gamma`,
    `cor1_extract_ten_fourteen`, `cor1_extract_ten_fourteen_gamma`,
    `cor1_extract_ten_fourteen_real`, `cor1_extract_ten_fourteen_real_gamma`.
  * Section 3.1 general cross-weight ratio (`\beta_{4\ell-2}(n)/\beta_{4\ell+2}(n)`):
    `tendsto_eisensteinRecipCoeff_div_of_mod_four_eq_two`,
    `tendsto_eisensteinRecipReal_div_of_mod_four_eq_two`, `cor1_general_ratio`,
    `cor1_general_real_ratio`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex EisensteinSeries Filter Metric ModularForm ModularGroup Set Topology UpperHalfPlane
open scoped ArithmeticFunction.sigma ComplexConjugate ENNReal PowerSeries Real

namespace Papers.arxiv_2101_07309

/-! ### 1. Strict Positivity of $\beta_k(n)$ for $k \equiv 2 \pmod{4}$ -/

/-- For every $k \ge 2$ with $k \equiv 2 \pmod 4$ and every $n \in \mathbb{N}$, the real
reciprocal Eisenstein coefficient $\beta_k(n)$ is strictly positive. -/
theorem eisensteinRecipReal_pos_of_mod_four_eq_two {k : ℕ} (hk : 2 ≤ k) (hk4 : k % 4 = 2)
    (n : ℕ) : 0 < eisensteinRecipReal k n := by
  have hk2 : Even k := ⟨k / 2, by omega⟩
  have hk_eq : k = 4 * (k / 4) + 2 := by omega
  have hBk_pos : 0 < (bernoulli k : ℝ) := by
    rw [hk_eq]
    exact_mod_cast Bernoulli.four_mul_add_two_pos (k / 4)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · rw [eisensteinRecipReal_zero hk hk2]; exact zero_lt_one
    · rw [eisensteinRecipReal_rec hk hk2 (Nat.pos_of_ne_zero hn)]
      refine Finset.sum_pos (fun j hj ↦ ?_)
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hn⟩⟩
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
      have hih : 0 < eisensteinRecipReal k (n - j) := ih (n - j) (by omega)
      have hsig_nat : 0 < ArithmeticFunction.sigma (k - 1) j := by
        rw [ArithmeticFunction.sigma_apply]
        have h1 : 1 ^ (k - 1) ≤ ∑ d ∈ j.divisors, d ^ (k - 1) :=
          Finset.single_le_sum (f := fun d : ℕ ↦ d ^ (k - 1)) (fun _ _ ↦ Nat.zero_le _)
            (Nat.one_mem_divisors.mpr (by omega : j ≠ 0))
        exact Nat.lt_of_lt_of_le Nat.zero_lt_one (by simpa only [one_pow] using h1)
      have hsig : (0 : ℝ) < (ArithmeticFunction.sigma (k - 1) j : ℝ) := Nat.cast_pos.mpr hsig_nat
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      positivity

/-- For every $k \ge 2$ with $k \equiv 2 \pmod 4$ and every $n \in \mathbb{N}$,
`eisensteinRecipReal k n ≠ 0`. -/
theorem eisensteinRecipReal_ne_zero_of_mod_four_eq_two {k : ℕ} (hk : 2 ≤ k) (hk4 : k % 4 = 2)
    (n : ℕ) : eisensteinRecipReal k n ≠ 0 :=
  (eisensteinRecipReal_pos_of_mod_four_eq_two hk hk4 n).ne'

/-- For every $k \ge 2$ with $k \equiv 2 \pmod 4$ and every $n \in \mathbb{N}$,
`eisensteinRecipCoeff k n ≠ 0`. -/
theorem eisensteinRecipCoeff_ne_zero_of_mod_four_eq_two {k : ℕ} (hk : 2 ≤ k) (hk4 : k % 4 = 2)
    (n : ℕ) : eisensteinRecipCoeff k n ≠ 0 := by
  have hk2 : Even k := ⟨k / 2, by omega⟩
  rw [← eisensteinRecipCoeff_eq_ofReal hk hk2 n]
  exact Complex.ofReal_ne_zero.mpr (eisensteinRecipReal_ne_zero_of_mod_four_eq_two hk hk4 n)

/-! ### 2. Simple Minimal Zero at $q_i = e^{-2\pi}$ and Residue of $1 / \mathrm{E}_k$ -/

private lemma even_of_mod_four_eq_two {k : ℕ} (hk4 : k % 4 = 2) : Even k :=
  ⟨k / 2, by omega⟩

private lemma qI_mem_ball_zero_one :
    (Real.exp (-2 * Real.pi) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [← UpperHalfPlane.qParam_I, Metric.mem_ball, dist_zero_right]
  exact Function.Periodic.norm_qParam_lt_one one_pos UpperHalfPlane.I.im_pos

private lemma norm_qI : ‖(Real.exp (-2 * Real.pi) : ℂ)‖ = Real.exp (-2 * Real.pi) := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- For every $k \ge 4$ with $k \equiv 2 \pmod 4$, $\mathrm{E}_k(q_i) = 0$ at $q_i = e^{-2\pi}$. -/
theorem cuspFunction_E_at_qI_of_mod_four_eq_two {k : ℕ} (hk : 4 ≤ k) (hk4 : k % 4 = 2) :
    cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) (Real.exp (-2 * Real.pi)) = 0 := by
  have hk2 := even_of_mod_four_eq_two hk4
  rw [← UpperHalfPlane.qParam_I,
    SlashInvariantFormClass.eq_cuspFunction (E (by omega : 3 ≤ k)) UpperHalfPlane.I
      one_mem_strictPeriods_SL one_ne_zero,
    ← eisensteinMaxImZero_eq_I hk hk2 hk4]
  exact E_eisensteinMaxImZero hk hk2

/-- For every $k \ge 4$ with $k \equiv 2 \pmod 4$, $q_i = e^{-2\pi}$ is a simple zero of
$\mathrm{E}_k(q)$: $\frac{d}{dq}\mathrm{E}_k(q_i) \neq 0$. -/
theorem deriv_cuspFunction_E_at_qI_ne_zero_of_mod_four_eq_two {k : ℕ} (hk : 4 ≤ k)
    (hk4 : k % 4 = 2) :
    deriv (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) (Real.exp (-2 * Real.pi)) ≠ 0 := by
  have hk2 := even_of_mod_four_eq_two hk4
  have h := (deriv_cuspFunction_E_qParam_eisensteinMaxImZero_ne_zero_iff hk hk2).mpr
    (by omega : k ≠ 8)
  rwa [eisensteinMaxImZero_eq_I hk hk2 hk4, UpperHalfPlane.qParam_I] at h

/-- For every $k \ge 4$ with $k \equiv 2 \pmod 4$, $\Theta(\mathrm{E}_k)(e^{-2\pi}) \neq 0$. -/
theorem thetaComplex_cuspFunction_E_at_qI_ne_zero_of_mod_four_eq_two {k : ℕ} (hk : 4 ≤ k)
    (hk4 : k % 4 = 2) :
    thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) (Real.exp (-2 * Real.pi)) ≠ 0 := by
  have hk2 := even_of_mod_four_eq_two hk4
  have h := (thetaComplex_cuspFunction_E_qParam_eisensteinMaxImZero_ne_zero_iff hk hk2).mpr
    (by omega : k ≠ 8)
  rwa [eisensteinMaxImZero_eq_I hk hk2 hk4, UpperHalfPlane.qParam_I] at h

/-- For every $k \ge 4$ with $k \equiv 2 \pmod 4$, $\Theta(\mathrm{E}_k)(e^{-2\pi})$ is real. -/
theorem thetaComplex_cuspFunction_E_at_qI_eq_ofReal_re {k : ℕ} (hk : 4 ≤ k) (hk4 : k % 4 = 2) :
    ((thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))))
        (Real.exp (-2 * Real.pi))).re : ℂ) =
      thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) (Real.exp (-2 * Real.pi)) := by
  have hk2 := even_of_mod_four_eq_two hk4
  have hconj := thetaComplex_cuspFunction_E_conj (by omega : 3 ≤ k) hk2 qI_mem_ball_zero_one
  rw [Complex.star_def, Complex.conj_ofReal] at hconj
  have him : (thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))))
      (Real.exp (-2 * Real.pi))).im = 0 := by
    have h := congrArg Complex.im hconj.symm
    rw [Complex.conj_im] at h; linarith
  exact Complex.ext rfl him.symm

/-- Nonvanishing of the real value $\mathrm{Re}\,\Theta(\mathrm{E}_k)(e^{-2\pi})$ for
$k \ge 4$, $k \equiv 2 \pmod 4$. -/
theorem thetaComplex_cuspFunction_E_at_qI_re_ne_zero {k : ℕ} (hk : 4 ≤ k) (hk4 : k % 4 = 2) :
    (thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))))
        (Real.exp (-2 * Real.pi))).re ≠ 0 := fun h0 ↦
  thetaComplex_cuspFunction_E_at_qI_ne_zero_of_mod_four_eq_two hk hk4 <| by
    rw [← thetaComplex_cuspFunction_E_at_qI_eq_ofReal_re hk hk4, h0, Complex.ofReal_zero]

/-- Residue of $1 / \mathrm{E}_k(q)$ at the simple pole $q_i = e^{-2\pi}$:
$\mathrm{res}_{q_i}(1/\mathrm{E}_k) = 1 / \mathrm{E}_k'(q_i) = q_i / \Theta(\mathrm{E}_k)(q_i)$. -/
theorem residue_inv_cuspFunction_E_at_qI {k : ℕ} (hk : 4 ≤ k) (hk4 : k % 4 = 2) :
    TauCeti.Contour.residue
        (fun q ↦ (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹) (Real.exp (-2 * Real.pi)) =
      (Real.exp (-2 * Real.pi) : ℂ) /
        thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) (Real.exp (-2 * Real.pi)) := by
  have hF_an := analyticOnNhd_cuspFunction_E (by omega : 3 ≤ k) _ qI_mem_ball_zero_one
  have hres := TauCeti.Contour.residue_inv_of_zero_deriv_ne_zero hF_an
    (cuspFunction_E_at_qI_of_mod_four_eq_two hk hk4)
    (deriv_cuspFunction_E_at_qI_ne_zero_of_mod_four_eq_two hk hk4)
  rw [hres, thetaComplex_apply]
  have hq0 : (Real.exp (-2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hd0 := deriv_cuspFunction_E_at_qI_ne_zero_of_mod_four_eq_two hk hk4
  field_simp [hq0, hd0]

private lemma exists_simplePole_data_of_mod_four_eq_two {k : ℕ} (hk : 4 ≤ k) (hk4 : k % 4 = 2) :
    ∃ R : ℝ, ‖(Real.exp (-2 * Real.pi) : ℂ)‖ < R ∧ R ≤ 1 ∧
      DifferentiableOn ℂ (fun q ↦ (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹)
        (Metric.ball (0 : ℂ) R \ {↑(Real.exp (-2 * Real.pi))}) ∧
      MeromorphicAt (fun q ↦ (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹)
        (Real.exp (-2 * Real.pi)) ∧
      meromorphicOrderAt (fun q ↦ (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹)
        (Real.exp (-2 * Real.pi)) = -1 := by
  have hk2 := even_of_mod_four_eq_two hk4
  obtain ⟨R, hR_gt, hR_le, hR_zeros⟩ := exists_ball_zero_cuspFunction_E_subset_sphere hk hk2
  rw [eisensteinMaxImZero_eq_I hk hk2 hk4, UpperHalfPlane.qParam_I] at hR_gt hR_zeros
  have hF_an : AnalyticOnNhd ℂ (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) (Metric.ball 0 R) :=
    (analyticOnNhd_cuspFunction_E (by omega)).mono (Metric.ball_subset_ball hR_le)
  have hF_ne : ∀ z ∈ Metric.ball (0 : ℂ) R \ {↑(Real.exp (-2 * Real.pi))},
      cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) z ≠ 0 := fun z hz hFz ↦ by
    have hnorm_eq := hR_zeros z hz.1 hFz
    rw [← UpperHalfPlane.qParam_I, ← eisensteinMaxImZero_eq_I hk hk2 hk4] at hnorm_eq
    have hq_eq := (norm_qParam_eisensteinMaxImZero_eq_iff_of_mod_four_eq_two hk hk2 hk4
      (Metric.ball_subset_ball hR_le hz.1) hFz).mp hnorm_eq
    exact hz.2 (by simpa only [Set.mem_singleton_iff] using hq_eq)
  have hf_diff : DifferentiableOn ℂ (fun q ↦ (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹)
      (Metric.ball (0 : ℂ) R \ {↑(Real.exp (-2 * Real.pi))}) := fun z hz ↦
    ((hF_an z hz.1).inv (hF_ne z hz)).differentiableAt.differentiableWithinAt
  have hmero := Complex.meromorphicOrderAt_inv_pow_eq_neg
    (analyticOnNhd_cuspFunction_E (by omega : 3 ≤ k) _ qI_mem_ball_zero_one)
    (cuspFunction_E_at_qI_of_mod_four_eq_two hk hk4)
    (deriv_cuspFunction_E_at_qI_ne_zero_of_mod_four_eq_two hk hk4) 1
  exact ⟨R, hR_gt, hR_le, hf_diff, by simpa only [pow_one] using hmero.1, by simpa using hmero.2⟩

private lemma singlePole_asymptotics_of_mod_four_eq_two {k : ℕ} (hk : 4 ≤ k)
    (hk4 : k % 4 = 2) :
    (eisensteinRecipSeries k).radius = ENNReal.ofReal (Real.exp (-2 * Real.pi)) ∧
      (∀ {q : ℂ}, q ∈ Metric.ball (0 : ℂ) (Real.exp (-2 * Real.pi)) →
        HasSum (fun n ↦ eisensteinRecipCoeff k n * q ^ n)
          (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹) ∧
      Tendsto (fun n : ℕ ↦ eisensteinRecipCoeff k n / eisensteinRecipCoeff k (n + 1))
        atTop (𝓝 (Real.exp (-2 * Real.pi) : ℂ)) ∧
      Tendsto (fun n : ℕ ↦
          eisensteinRecipCoeff k n * (Real.exp (-2 * Real.pi) : ℂ) ^ (n + 1) +
            TauCeti.Contour.residue
              (fun q ↦ (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹)
              (Real.exp (-2 * Real.pi)))
        atTop (𝓝 0) := by
  have hk2 := even_of_mod_four_eq_two hk4
  obtain ⟨R, hR_gt, _, hf_diff, hm_mero, hm_ord⟩ :=
    exists_simplePole_data_of_mod_four_eq_two hk hk4
  have hqI_pos : 0 < ‖(Real.exp (-2 * Real.pi) : ℂ)‖ := by rw [norm_qI]; exact Real.exp_pos _
  have hsp := Complex.singlePole_asymptotics hqI_pos hR_gt hf_diff hm_mero
    (by simpa using hm_ord) le_rfl
  have htc := Complex.tendsto_taylorCoeff_simplePole hqI_pos hR_gt hf_diff hm_mero hm_ord
  have hser : eisensteinRecipSeries k = PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ *
      iteratedDeriv n (fun q ↦ (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹) 0 := by
    simpa only [pow_one] using eisensteinRecipSeries_pow_eq_taylorMk (by omega : 3 ≤ k) hk2 1
  have hcoeff (n : ℕ) : (PowerSeries.mk fun m ↦ (m.factorial : ℂ)⁻¹ *
      iteratedDeriv m (fun q ↦ (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹) 0).coeff n =
      eisensteinRecipCoeff k n := by
    rw [← hser, eisensteinRecipCoeff_def]
  refine ⟨by simpa only [← hser, norm_qI] using hsp.1, fun {q} hq ↦ ?_,
    by simpa only [hcoeff] using hsp.2.2.2.2, by simpa only [hcoeff] using htc.1⟩
  have hq' : q ∈ Metric.ball (0 : ℂ) ‖(Real.exp (-2 * Real.pi) : ℂ)‖ := by
    simpa only [norm_qI] using hq
  simpa only [hcoeff] using hsp.2.1 hq'

/-! ### 3. Convergence Radius, Asymptotics, and Coefficient Ratios for $k \equiv 2 \pmod{4}$ -/

/-- For $k \ge 4$ with $k \equiv 2 \pmod 4$, the reciprocal Eisenstein series
$\mathrm{E}_k(q)^{-1} = \sum_{n=0}^\infty \beta_k(n)\,q^n$ has radius of convergence
$q_i = e^{-2\pi}$. -/
theorem eisensteinRecipSeries_radius_of_mod_four_eq_two {k : ℕ} (hk : 4 ≤ k) (hk4 : k % 4 = 2) :
    (eisensteinRecipSeries k).radius = ENNReal.ofReal (Real.exp (-2 * Real.pi)) :=
  (singlePole_asymptotics_of_mod_four_eq_two hk hk4).1

/-- For $k \ge 4$ with $k \equiv 2 \pmod 4$, $\sum_{n=0}^\infty \beta_k(n)\,q^n =
\mathrm{E}_k(q)^{-1}$ for all $|q| < e^{-2\pi}$. -/
theorem hasSum_eisensteinRecipCoeff_of_mod_four_eq_two {k : ℕ} (hk : 4 ≤ k) (hk4 : k % 4 = 2)
    {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) (Real.exp (-2 * Real.pi))) :
    HasSum (fun n ↦ eisensteinRecipCoeff k n * q ^ n)
      (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹ :=
  (singlePole_asymptotics_of_mod_four_eq_two hk hk4).2.1 hq

/-- For $k \ge 4$ with $k \equiv 2 \pmod 4$,
$\beta_k(n)\,q_i^n + \Theta(\mathrm{E}_k)(q_i)^{-1} \to 0$ as $n \to \infty$. -/
theorem tendsto_eisensteinRecipCoeff_mul_qI_pow_add_inv_theta {k : ℕ} (hk : 4 ≤ k)
    (hk4 : k % 4 = 2) :
    Tendsto (fun n : ℕ ↦
        eisensteinRecipCoeff k n * (Real.exp (-2 * Real.pi) : ℂ) ^ n +
          (thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))))
            (Real.exp (-2 * Real.pi)))⁻¹)
      atTop (𝓝 0) := by
  have hlim := (singlePole_asymptotics_of_mod_four_eq_two hk hk4).2.2.2
  rw [residue_inv_cuspFunction_E_at_qI hk hk4] at hlim
  have hq0 : (Real.exp (-2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hdiv := hlim.div_const (Real.exp (-2 * Real.pi) : ℂ)
  rw [zero_div] at hdiv
  refine hdiv.congr fun n ↦ ?_
  rw [pow_succ, add_div, div_eq_mul_inv]
  field_simp [hq0]

/-- Real zero-sequence form: for $k \ge 4$ with $k \equiv 2 \pmod 4$,
$\beta_k(n)\,q_i^n + \Theta(\mathrm{E}_k)(q_i)^{-1} \to 0$ in $\mathbb{R}$. -/
theorem tendsto_eisensteinRecipReal_mul_qI_pow_add_inv_theta {k : ℕ} (hk : 4 ≤ k)
    (hk4 : k % 4 = 2) :
    Tendsto (fun n : ℕ ↦
        eisensteinRecipReal k n * Real.exp (-2 * Real.pi) ^ n +
          ((thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))))
            (Real.exp (-2 * Real.pi))).re)⁻¹)
      atTop (𝓝 0) := by
  have hk2 := even_of_mod_four_eq_two hk4
  have hlim := (Complex.continuous_re.tendsto 0).comp
    (tendsto_eisensteinRecipCoeff_mul_qI_pow_add_inv_theta hk hk4)
  rw [Complex.zero_re] at hlim
  refine hlim.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← eisensteinRecipCoeff_eq_ofReal (by omega) hk2 n,
    ← thetaComplex_cuspFunction_E_at_qI_eq_ofReal_re hk hk4]
  norm_cast

/-- Asymptotic formula: for $k \ge 4$ with $k \equiv 2 \pmod 4$,
$\beta_k(n) \sim -\Theta(\mathrm{E}_k)(q_i)^{-1}\,q_i^{-n}$ as $n \to \infty$. -/
theorem tendsto_eisensteinRecipCoeff_asymptotic_of_mod_four_eq_two {k : ℕ} (hk : 4 ≤ k)
    (hk4 : k % 4 = 2) :
    Tendsto (fun n : ℕ ↦
        eisensteinRecipCoeff k n /
          (-(thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))))
            (Real.exp (-2 * Real.pi)))⁻¹ *
            (Real.exp (-2 * Real.pi) : ℂ) ^ (-(n : ℤ))))
      atTop (𝓝 1) := by
  let θ := thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) (Real.exp (-2 * Real.pi))
  have hθ0 : θ ≠ 0 := thetaComplex_cuspFunction_E_at_qI_ne_zero_of_mod_four_eq_two hk hk4
  have hq0 : (Real.exp (-2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hlim :=
    ((tendsto_eisensteinRecipCoeff_mul_qI_pow_add_inv_theta hk hk4).div_const (-(θ⁻¹))).add_const
      (1 : ℂ)
  rw [zero_div, zero_add] at hlim
  refine hlim.congr fun n ↦ ?_
  have halg (a t q : ℂ) (ht : t ≠ 0) (hq : q ≠ 0) :
      (a * q ^ n + t⁻¹) / -(t⁻¹) + 1 = a / (-(t⁻¹) * q ^ (-(n : ℤ))) := by
    rw [zpow_neg, zpow_natCast]
    field_simp [ht, hq]
    ring
  exact halg (eisensteinRecipCoeff k n) θ (Real.exp (-2 * Real.pi)) hθ0 hq0

/-- Real asymptotic formula: for $k \ge 4$ with $k \equiv 2 \pmod 4$,
$\beta_k(n) \sim -\Theta(\mathrm{E}_k)(q_i)^{-1}\,q_i^{-n}$ in $\mathbb{R}$. -/
theorem tendsto_eisensteinRecipReal_asymptotic_of_mod_four_eq_two {k : ℕ} (hk : 4 ≤ k)
    (hk4 : k % 4 = 2) :
    Tendsto (fun n : ℕ ↦
        eisensteinRecipReal k n /
          (-((thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))))
            (Real.exp (-2 * Real.pi))).re)⁻¹ *
            Real.exp (-2 * Real.pi) ^ (-(n : ℤ))))
      atTop (𝓝 1) := by
  have hk2 := even_of_mod_four_eq_two hk4
  have hlim := (Complex.continuous_re.tendsto 1).comp
    (tendsto_eisensteinRecipCoeff_asymptotic_of_mod_four_eq_two hk hk4)
  rw [Complex.one_re] at hlim
  refine hlim.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← eisensteinRecipCoeff_eq_ofReal (by omega) hk2 n,
    ← thetaComplex_cuspFunction_E_at_qI_eq_ofReal_re hk hk4]
  norm_cast

/-- Combined convergence radius, $q$-expansion, nonvanishing, and asymptotic expansion for
every integer $k \ge 4$ with $k \equiv 2 \pmod 4$:
1. $1 / \mathrm{E}_k$ has $q$-expansion $\sum_{n=0}^\infty \beta_k(n)\,q^n$ of radius
   $q_i = e^{-2\pi}$;
2. $\beta_k(n) \neq 0$ for all $n \in \mathbb{N}$;
3. $\beta_k(n) \sim -\Theta(\mathrm{E}_k)(q_i)^{-1}\,q_i^{-n}$ as $n \to \infty$. -/
theorem th1 {k : ℕ} (hk : 4 ≤ k) (hk4 : k % 4 = 2) :
    (eisensteinRecipSeries k).radius = ENNReal.ofReal (Real.exp (-2 * Real.pi)) ∧
      (∀ q ∈ Metric.ball (0 : ℂ) (Real.exp (-2 * Real.pi)),
        HasSum (fun n ↦ eisensteinRecipCoeff k n * q ^ n)
          (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹) ∧
      (∀ n : ℕ, eisensteinRecipCoeff k n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦
          eisensteinRecipCoeff k n /
            (-(thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))))
              (Real.exp (-2 * Real.pi)))⁻¹ *
              (Real.exp (-2 * Real.pi) : ℂ) ^ (-(n : ℤ))))
        atTop (𝓝 1) :=
  ⟨eisensteinRecipSeries_radius_of_mod_four_eq_two hk hk4,
    fun _ hq ↦ hasSum_eisensteinRecipCoeff_of_mod_four_eq_two hk hk4 hq,
    fun n ↦ eisensteinRecipCoeff_ne_zero_of_mod_four_eq_two (by omega) hk4 n,
    tendsto_eisensteinRecipCoeff_asymptotic_of_mod_four_eq_two hk hk4⟩

/-! ### 4. Successive and Cross-Weight Coefficient Ratios -/

/-- Complex successive coefficient ratio limit: for $k \ge 4$ with $k \equiv 2 \pmod 4$,
$\lim_{n \to \infty} \beta_k(n) / \beta_k(n + 1) = q_i = e^{-2\pi}$. -/
theorem cor1_coeff_ratio_succ {k : ℕ} (hk : 4 ≤ k) (hk4 : k % 4 = 2) :
    Tendsto (fun n : ℕ ↦ eisensteinRecipCoeff k n / eisensteinRecipCoeff k (n + 1))
      atTop (𝓝 (Real.exp (-2 * Real.pi) : ℂ)) :=
  (singlePole_asymptotics_of_mod_four_eq_two hk hk4).2.2.1

/-- Real successive coefficient ratio limit: for $k \ge 4$ with $k \equiv 2 \pmod 4$,
$\lim_{n \to \infty} \beta_k(n) / \beta_k(n + 1) = q_i = e^{-2\pi}$ in $\mathbb{R}$. -/
theorem cor1_ratio_succ {k : ℕ} (hk : 4 ≤ k) (hk4 : k % 4 = 2) :
    Tendsto (fun n : ℕ ↦ eisensteinRecipReal k n / eisensteinRecipReal k (n + 1))
      atTop (𝓝 (Real.exp (-2 * Real.pi))) := by
  have hk2 := even_of_mod_four_eq_two hk4
  have hlim := (Complex.continuous_re.tendsto (Real.exp (-2 * Real.pi) : ℂ)).comp
    (cor1_coeff_ratio_succ hk hk4)
  rw [Complex.ofReal_re] at hlim
  refine hlim.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← eisensteinRecipCoeff_eq_ofReal (by omega) hk2 n,
    ← eisensteinRecipCoeff_eq_ofReal (by omega) hk2 (n + 1)]
  norm_cast

/-- General two-weight ratio limit: for $k_1, k_2 \ge 4$ with
$k_1 \equiv k_2 \equiv 2 \pmod 4$,
$\lim_{n \to \infty} \beta_{k_1}(n) / \beta_{k_2}(n) =
\Theta(\mathrm{E}_{k_2})(q_i) / \Theta(\mathrm{E}_{k_1})(q_i)$. -/
theorem tendsto_eisensteinRecipCoeff_div_of_mod_four_eq_two {k₁ k₂ : ℕ} (hk₁ : 4 ≤ k₁)
    (hk₁4 : k₁ % 4 = 2) (hk₂ : 4 ≤ k₂) (hk₂4 : k₂ % 4 = 2) :
    Tendsto (fun n : ℕ ↦ eisensteinRecipCoeff k₁ n / eisensteinRecipCoeff k₂ n)
      atTop
      (𝓝 (thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k₂)))) (Real.exp (-2 * Real.pi)) /
        thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k₁)))) (Real.exp (-2 * Real.pi)))) := by
  let θ₁ := thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k₁)))) (Real.exp (-2 * Real.pi))
  let θ₂ := thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k₂)))) (Real.exp (-2 * Real.pi))
  have hθ₁ : θ₁ ≠ 0 := thetaComplex_cuspFunction_E_at_qI_ne_zero_of_mod_four_eq_two hk₁ hk₁4
  have hθ₂ : θ₂ ≠ 0 := thetaComplex_cuspFunction_E_at_qI_ne_zero_of_mod_four_eq_two hk₂ hk₂4
  have h1 : Tendsto (fun n : ℕ ↦ eisensteinRecipCoeff k₁ n * (Real.exp (-2 * Real.pi) : ℂ) ^ n)
      atTop (𝓝 (-(θ₁⁻¹))) := by
    simpa only [θ₁, add_sub_cancel_right, zero_sub] using
      (tendsto_eisensteinRecipCoeff_mul_qI_pow_add_inv_theta hk₁ hk₁4).sub_const (θ₁⁻¹)
  have h2 : Tendsto (fun n : ℕ ↦ eisensteinRecipCoeff k₂ n * (Real.exp (-2 * Real.pi) : ℂ) ^ n)
      atTop (𝓝 (-(θ₂⁻¹))) := by
    simpa only [θ₂, add_sub_cancel_right, zero_sub] using
      (tendsto_eisensteinRecipCoeff_mul_qI_pow_add_inv_theta hk₂ hk₂4).sub_const (θ₂⁻¹)
  have hdiv := h1.div h2 (neg_ne_zero.mpr (inv_ne_zero hθ₂))
  have hlim_eq : -(θ₁⁻¹) / -(θ₂⁻¹) = θ₂ / θ₁ := by field_simp [hθ₁, hθ₂]
  rw [hlim_eq] at hdiv
  have hq0 : (Real.exp (-2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  refine hdiv.congr fun n ↦ ?_
  dsimp only [Pi.div_apply]
  have hqn : (Real.exp (-2 * Real.pi) : ℂ) ^ n ≠ 0 := pow_ne_zero n hq0
  field_simp [hqn]

private lemma tendsto_re_of_tendsto_coeff_div {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hk₁2 : Even k₁)
    (hk₂ : 2 ≤ k₂) (hk₂2 : Even k₂) {z : ℂ}
    (h : Tendsto (fun n : ℕ ↦ eisensteinRecipCoeff k₁ n / eisensteinRecipCoeff k₂ n)
      atTop (𝓝 z)) :
    Tendsto (fun n : ℕ ↦ eisensteinRecipReal k₁ n / eisensteinRecipReal k₂ n)
      atTop (𝓝 z.re) :=
  ((Complex.continuous_re.tendsto z).comp h).congr fun n ↦ by
    dsimp only [Function.comp_apply]
    rw [← eisensteinRecipCoeff_eq_ofReal hk₁ hk₁2 n, ← eisensteinRecipCoeff_eq_ofReal hk₂ hk₂2 n]
    norm_cast

/-- Real two-weight ratio limit: for $k_1, k_2 \ge 4$ with
$k_1 \equiv k_2 \equiv 2 \pmod 4$,
$\lim_{n \to \infty} \beta_{k_1}(n) / \beta_{k_2}(n) =
\mathrm{Re}(\Theta(\mathrm{E}_{k_2})(q_i)) / \mathrm{Re}(\Theta(\mathrm{E}_{k_1})(q_i))$. -/
theorem tendsto_eisensteinRecipReal_div_of_mod_four_eq_two {k₁ k₂ : ℕ} (hk₁ : 4 ≤ k₁)
    (hk₁4 : k₁ % 4 = 2) (hk₂ : 4 ≤ k₂) (hk₂4 : k₂ % 4 = 2) :
    Tendsto (fun n : ℕ ↦ eisensteinRecipReal k₁ n / eisensteinRecipReal k₂ n)
      atTop
      (𝓝 ((thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k₂))))
          (Real.exp (-2 * Real.pi))).re /
        (thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k₁))))
          (Real.exp (-2 * Real.pi))).re)) := by
  have h := tendsto_re_of_tendsto_coeff_div (by omega) (even_of_mod_four_eq_two hk₁4) (by omega)
    (even_of_mod_four_eq_two hk₂4)
    (tendsto_eisensteinRecipCoeff_div_of_mod_four_eq_two hk₁ hk₁4 hk₂ hk₂4)
  have hre :
      (thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k₂)))) (Real.exp (-2 * Real.pi)) /
        thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k₁)))) (Real.exp (-2 * Real.pi))).re =
        (thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k₂))))
          (Real.exp (-2 * Real.pi))).re /
        (thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k₁))))
          (Real.exp (-2 * Real.pi))).re := by
    rw [← thetaComplex_cuspFunction_E_at_qI_eq_ofReal_re hk₁ hk₁4,
      ← thetaComplex_cuspFunction_E_at_qI_eq_ofReal_re hk₂ hk₂4]
    norm_cast
  simpa only [hre] using h

/-- Extraction of $E_4(i)$ from weights $6$ and $10$:
$\lim_{n \to \infty} \beta_6(n) / \beta_{10}(n) = E_4(i)$. -/
theorem cor1_extract_six_ten :
    Tendsto (fun n : ℕ ↦ eisensteinRecipCoeff 6 n / eisensteinRecipCoeff 10 n)
      atTop (𝓝 (E₄ UpperHalfPlane.I)) := by
  have h := tendsto_eisensteinRecipCoeff_div_of_mod_four_eq_two
    (k₁ := 6) (by norm_num) (by norm_num) (k₂ := 10) (by norm_num) (by norm_num)
  have hlim :
      thetaComplex (cuspFunction 1 (⇑(E (by norm_num : 3 ≤ 10)))) (Real.exp (-2 * Real.pi)) /
        thetaComplex (cuspFunction 1 (⇑E₆)) (Real.exp (-2 * Real.pi)) = E₄ UpperHalfPlane.I := by
    rw [thetaComplex_E₁₀_at_qI, thetaComplex_E₆_at_qI]
    have hE4 : E₄ UpperHalfPlane.I ≠ 0 := E₄_I_ne_zero
    field_simp [hE4]
  simpa only [hlim] using h

/-- Gamma formula extraction from weights $6$ and $10$:
$\lim_{n \to \infty} \beta_6(n) / \beta_{10}(n) = 3\,\Gamma(1/4)^8 / (2\pi)^6$. -/
theorem cor1_extract_six_ten_gamma :
    Tendsto (fun n : ℕ ↦ eisensteinRecipCoeff 6 n / eisensteinRecipCoeff 10 n)
      atTop (𝓝 ((3 * Real.Gamma (1 / 4) ^ 8 / (2 * Real.pi) ^ 6 : ℝ) : ℂ)) := by
  rw [← E₄_I_eq_Gamma_one_fourth]; exact cor1_extract_six_ten

/-- Real extraction of $\mathrm{Re}(E_4(i))$ from weights $6$ and $10$:
$\lim_{n \to \infty} \beta_6(n) / \beta_{10}(n) = \mathrm{Re}(E_4(i))$ in $\mathbb{R}$. -/
theorem cor1_extract_six_ten_real :
    Tendsto (fun n : ℕ ↦ eisensteinRecipReal 6 n / eisensteinRecipReal 10 n)
      atTop (𝓝 (E₄ UpperHalfPlane.I).re) :=
  tendsto_re_of_tendsto_coeff_div (by norm_num) (by decide) (by norm_num) (by decide)
    cor1_extract_six_ten

/-- Real Gamma formula extraction from weights $6$ and $10$:
$\lim_{n \to \infty} \beta_6(n) / \beta_{10}(n) = 3\,\Gamma(1/4)^8 / (2\pi)^6$ in $\mathbb{R}$. -/
theorem cor1_extract_six_ten_real_gamma :
    Tendsto (fun n : ℕ ↦ eisensteinRecipReal 6 n / eisensteinRecipReal 10 n)
      atTop (𝓝 (3 * Real.Gamma (1 / 4) ^ 8 / (2 * Real.pi) ^ 6)) := by
  have hre : (E₄ UpperHalfPlane.I).re = 3 * Real.Gamma (1 / 4) ^ 8 / (2 * Real.pi) ^ 6 := by
    rw [E₄_I_eq_Gamma_one_fourth, Complex.ofReal_re]
  rw [← hre]; exact cor1_extract_six_ten_real

/-- Extraction of $E_4(i)$ from weights $10$ and $14$:
$\lim_{n \to \infty} \beta_{10}(n) / \beta_{14}(n) = E_4(i)$. -/
theorem cor1_extract_ten_fourteen :
    Tendsto (fun n : ℕ ↦ eisensteinRecipCoeff 10 n / eisensteinRecipCoeff 14 n)
      atTop (𝓝 (E₄ UpperHalfPlane.I)) := by
  have h := tendsto_eisensteinRecipCoeff_div_of_mod_four_eq_two
    (k₁ := 10) (by norm_num) (by norm_num) (k₂ := 14) (by norm_num) (by norm_num)
  have hlim :
      thetaComplex (cuspFunction 1 (⇑(E (by norm_num : 3 ≤ 14)))) (Real.exp (-2 * Real.pi)) /
        thetaComplex (cuspFunction 1 (⇑(E (by norm_num : 3 ≤ 10)))) (Real.exp (-2 * Real.pi)) =
        E₄ UpperHalfPlane.I := by
    rw [thetaComplex_E₁₄_at_qI, thetaComplex_E₁₀_at_qI]
    have hE4 : E₄ UpperHalfPlane.I ≠ 0 := E₄_I_ne_zero
    field_simp [hE4]
  simpa only [hlim] using h

/-- Gamma formula extraction from weights $10$ and $14$:
$\lim_{n \to \infty} \beta_{10}(n) / \beta_{14}(n) = 3\,\Gamma(1/4)^8 / (2\pi)^6$. -/
theorem cor1_extract_ten_fourteen_gamma :
    Tendsto (fun n : ℕ ↦ eisensteinRecipCoeff 10 n / eisensteinRecipCoeff 14 n)
      atTop (𝓝 ((3 * Real.Gamma (1 / 4) ^ 8 / (2 * Real.pi) ^ 6 : ℝ) : ℂ)) := by
  rw [← E₄_I_eq_Gamma_one_fourth]; exact cor1_extract_ten_fourteen

/-- Real extraction of $\mathrm{Re}(E_4(i))$ from weights $10$ and $14$:
$\lim_{n \to \infty} \beta_{10}(n) / \beta_{14}(n) = \mathrm{Re}(E_4(i))$ in $\mathbb{R}$. -/
theorem cor1_extract_ten_fourteen_real :
    Tendsto (fun n : ℕ ↦ eisensteinRecipReal 10 n / eisensteinRecipReal 14 n)
      atTop (𝓝 (E₄ UpperHalfPlane.I).re) :=
  tendsto_re_of_tendsto_coeff_div (by norm_num) (by decide) (by norm_num) (by decide)
    cor1_extract_ten_fourteen

/-- Real Gamma formula extraction from weights $10$ and $14$:
$\lim_{n \to \infty} \beta_{10}(n) / \beta_{14}(n) = 3\,\Gamma(1/4)^8 / (2\pi)^6$
in $\mathbb{R}$. -/
theorem cor1_extract_ten_fourteen_real_gamma :
    Tendsto (fun n : ℕ ↦ eisensteinRecipReal 10 n / eisensteinRecipReal 14 n)
      atTop (𝓝 (3 * Real.Gamma (1 / 4) ^ 8 / (2 * Real.pi) ^ 6)) := by
  have hre : (E₄ UpperHalfPlane.I).re = 3 * Real.Gamma (1 / 4) ^ 8 / (2 * Real.pi) ^ 6 := by
    rw [E₄_I_eq_Gamma_one_fourth, Complex.ofReal_re]
  rw [← hre]; exact cor1_extract_ten_fourteen_real

/-- For every integer $\ell \ge 2$, the limit as $n \to \infty$ of
$\beta_{4\ell - 2}(n) / \beta_{4\ell + 2}(n)$ exists and equals
$\Theta(\mathrm{E}_{4\ell + 2})(q_i) / \Theta(\mathrm{E}_{4\ell - 2})(q_i)$. -/
theorem cor1_general_ratio {l : ℕ} (hl : 2 ≤ l) :
    Tendsto (fun n : ℕ ↦ eisensteinRecipCoeff (4 * l - 2) n / eisensteinRecipCoeff (4 * l + 2) n)
      atTop
      (𝓝 (thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ 4 * l + 2))))
          (Real.exp (-2 * Real.pi)) /
        thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ 4 * l - 2))))
          (Real.exp (-2 * Real.pi)))) :=
  tendsto_eisensteinRecipCoeff_div_of_mod_four_eq_two
    (by omega) (by omega) (by omega) (by omega)

/-- For every integer $\ell \ge 2$, the limit as $n \to \infty$ of
$\beta_{4\ell - 2}(n) / \beta_{4\ell + 2}(n)$ in $\mathbb{R}$ exists and equals
$\mathrm{Re}\,\Theta(\mathrm{E}_{4\ell + 2})(q_i) /
\mathrm{Re}\,\Theta(\mathrm{E}_{4\ell - 2})(q_i)$. -/
theorem cor1_general_real_ratio {l : ℕ} (hl : 2 ≤ l) :
    Tendsto (fun n : ℕ ↦ eisensteinRecipReal (4 * l - 2) n / eisensteinRecipReal (4 * l + 2) n)
      atTop
      (𝓝 ((thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ 4 * l + 2))))
          (Real.exp (-2 * Real.pi))).re /
        (thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ 4 * l - 2))))
          (Real.exp (-2 * Real.pi))).re)) :=
  tendsto_eisensteinRecipReal_div_of_mod_four_eq_two
    (by omega) (by omega) (by omega) (by omega)

end Papers.arxiv_2101_07309

end
