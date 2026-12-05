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

public import PaperLib.NumberTheory.ModularForms.EisensteinZeros.MinimalZero
public import Papers.arxiv_2101_07309.Defs
public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.RingTheory.PowerSeries.Radius

import PaperLib.Analysis.Complex.PolarAsymptotics.Basic
import PaperLib.Analysis.Complex.PolarAsymptotics.SignVariations
import PaperLib.NumberTheory.ModularForms.EisensteinZeros.SpecialValues
import TauCeti.Analysis.Contour.Residue.Quotient

/-!
# Reciprocals of Eisenstein Series of Weight $k \ge 12$, $k \equiv 0 \pmod{4}$

Formalization of the two-pole asymptotic theory for reciprocals of level-one Eisenstein series
$\mathrm{E}_k(q)^{-1} = \sum_{n=0}^{\infty} \beta_k(n)\,q^n$ when $k \ge 12$ and $k \equiv 0
\pmod{4}$ from Bernhard Heim and Markus Neuhauser, *Asymptotic expansion of Fourier coefficients
of reciprocals of Eisenstein series* (`arXiv:2101.07309`), proved under standard Lean axioms.

For $k \ge 12$ with $4 \mid k$, the maximal-imaginary-part zero $z_k = x_k + i y_k$ of $E_k$ lies
strictly on the open unit-circle arc `stdFdArc \ {I, rhoFD}` ($0 < x_k < 1/2$), producing two
distinct conjugate simple minimal-modulus zeros $q_{z_k}$ and $\overline{q_{z_k}}$ of
$\mathrm{E}_k(q)$ on `Metric.sphere 0 ‖q_{z_k}‖`. Consequently:

1. $1 / \mathrm{E}_k$ has $q$-expansion convergence radius $|q_{z_k}|$, converges to
   $\mathrm{E}_k(q)^{-1}$ on `Metric.ball 0 ‖q_{z_k}‖`, and its coefficients satisfy the bounded
   oscillatory zero-sequence asymptotic
   $\beta_k(n)\,q_{z_k}^n + \Theta(\mathrm{E}_k)(q_{z_k})^{-1} +
   \Theta(\mathrm{E}_k)(\overline{q_{z_k}})^{-1}(q_{z_k}/\overline{q_{z_k}})^n \to 0$.
2. Along a strictly increasing subsequence $(n_t)_{t \ge 0}$ with $n_t \ge 1$, $\beta_k(n_t)$ is
   asymptotic to $-2\,\mathrm{Re}\bigl(q_{z_k}^{-n_t}/\Theta(\mathrm{E}_k)(q_{z_k})\bigr)$.
3. By the Pólya–Szegő conjugate-pole theorems, the sign-variation density $A_k(n)/n$ converges to
   $2 x_k$, the nonzero coefficient count $B_k(n)$ satisfies
   $\limsup_{n\to\infty} n/B_k(n) \le 2$, and by Kohnen's angle bound
   $\lim_{\ell\to\infty}\lim_{n\to\infty} A_{4\ell}(n)/n = 0$.

## Main declarations

(All declarations live inside `namespace Papers.arxiv_2101_07309`.)

* **Minimal-zero geometry & residues**: `qParam_eisensteinMaxImZero_eq_polar`,
  `qParam_eisensteinMaxImZero_ne_star`, `residue_inv_cuspFunction_E_at_qParam`,
  `residue_inv_cuspFunction_E_at_star_qParam`.
* **Radius, series convergence & oscillatory zero sequence**:
  `eisensteinRecipSeries_radius_of_twelve_le`, `hasSum_eisensteinRecipCoeff_of_twelve_le`,
  `tendsto_eisensteinRecipCoeff_twoPoles_zero`, `th4_radius_hasSum_zero_seq`,
  `oscillation_term_bounded`.
* **Subsequence asymptotics**: `neg_qParam_zpow_mul_oscillation_eq`,
  `th5_subsequence_asymptotics`, `th5_subsequence_asymptotics_re`.
* **Sign-variation and nonzero density**: `th6_signChange_density`, `th6_nonzeroCoeff_limsup`,
  `th6_signChange_and_nonzero_density`, `cor3_signChange_density_tendsto_zero`.
* **Low-index sanity check**: `eisensteinRecipReal_one_neg_of_twelve_le`.

## Source correspondence

* Section 2:
  * Theorem 4: `eisensteinRecipSeries_radius_of_twelve_le`,
    `hasSum_eisensteinRecipCoeff_of_twelve_le`, `tendsto_eisensteinRecipCoeff_twoPoles_zero`,
    `th4_radius_hasSum_zero_seq`.
  * Bounded oscillation equation: `oscillation_term_bounded`.
  * Theorem 5: `neg_qParam_zpow_mul_oscillation_eq`,
    `th5_subsequence_asymptotics`, `th5_subsequence_asymptotics_re`.
  * Theorem 6 (`\label{angle}`, parts a and b): `th6_signChange_density`,
    `th6_nonzeroCoeff_limsup`, `th6_signChange_and_nonzero_density`.
  * Corollary 3: `cor3_signChange_density_tendsto_zero`.
* Section 3.4–3.5: proofs of `\label{th4}`, and
  `\label{cor:0}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex EisensteinSeries Filter Metric ModularForm ModularGroup Set Topology UpperHalfPlane
open scoped ArithmeticFunction.sigma ComplexConjugate ENNReal PowerSeries Real

namespace Papers.arxiv_2101_07309

/-! ### 1. Polar Form, Distinctness, and Simple-Pole Residues -/

private lemma even_of_mod_four_eq_zero {k : ℕ} (hk4 : k % 4 = 0) : Even k :=
  ⟨k / 2, by omega⟩

private lemma eisensteinMaxImZero_norm_and_re {k : ℕ} (hk : 12 ≤ k) (hk4 : k % 4 = 0) :
    let z := eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩
    ‖(z : ℂ)‖ = 1 ∧ 0 < z.re ∧ z.re < 1 / 2 := by
  intro z
  have hk2 : Even k := even_of_mod_four_eq_zero hk4
  have hz := eisensteinMaxImZero_mem_stdFdArc_sdiff hk hk2 hk4
  have harc := ModularGroup.mem_stdFdArc_iff.mp hz.1
  have hns : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h1 : Complex.normSq (z : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, harc.1, one_pow]
    rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h1
    linarith
  have hre_pos : 0 < z.re := by
    refine lt_of_le_of_ne harc.2.1 fun h0 ↦ hz.2 (Or.inl ?_)
    have him_sq : z.im ^ 2 = 1 := by rw [← h0] at hns; linarith
    have him : z.im = 1 := by nlinarith [z.im_pos]
    dsimp only [z] at h0 him
    exact UpperHalfPlane.ext_re_im (by rw [← h0, UpperHalfPlane.I_re])
      (by rw [him, UpperHalfPlane.I_im])
  have hre_lt : z.re < 1 / 2 := by
    refine lt_of_le_of_ne harc.2.2 fun hhalf ↦ hz.2 (Or.inr ?_)
    have him_sq : z.im ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
      rw [hhalf] at hns
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    have him : z.im = Real.sqrt 3 / 2 := by
      nlinarith [z.im_pos, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
    exact UpperHalfPlane.ext_re_im (by rw [hhalf, UpperHalfPlane.rhoFD_re])
      (by rw [him, UpperHalfPlane.rhoFD_im])
  exact ⟨harc.1, hre_pos, hre_lt⟩

/-- Polar representation of the minimal-modulus zero
$q(z_k) = \|q(z_k)\|\,e^{2\pi i\,\mathrm{Re}(z_k)}$ with angle $0 < 2\pi\,\mathrm{Re}(z_k) < \pi$
for every $k \ge 12$ with $4 \mid k$. -/
theorem qParam_eisensteinMaxImZero_eq_polar {k : ℕ} (hk : 12 ≤ k) (hk4 : k % 4 = 0) :
    Function.Periodic.qParam 1
        (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ) =
      (‖Function.Periodic.qParam 1
        (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ)‖ : ℂ) *
        Complex.exp (Complex.I *
          ((2 * Real.pi *
            (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩).re : ℝ) : ℂ)) ∧
    0 < 2 * Real.pi *
      (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩).re ∧
    2 * Real.pi *
      (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩).re < Real.pi := by
  let z := eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩
  obtain ⟨_, hre_pos, hre_lt⟩ := eisensteinMaxImZero_norm_and_re hk hk4
  refine ⟨?_, by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) =
        ((-2 * Real.pi * z.im : ℝ) : ℂ) +
          Complex.I * ((2 * Real.pi * z.re : ℝ) : ℂ) := by
    rw [← UpperHalfPlane.re_add_im z]
    push_cast
    linear_combination (2 * Real.pi * z.im : ℂ) * Complex.I_sq
  have hnorm :
      ‖Function.Periodic.qParam 1 (z : ℂ)‖ = Real.exp (-2 * Real.pi * z.im) := by
    rw [Function.Periodic.norm_qParam, UpperHalfPlane.coe_im, div_one]
  conv_lhs =>
    rw [Function.Periodic.qParam, Complex.ofReal_one, div_one, harg, Complex.exp_add]
  dsimp only [z] at hnorm ⊢
  rw [hnorm, Complex.ofReal_exp]

/-- Distinctness of $q(z_k)$ and $\overline{q(z_k)}$ for every $k \ge 12$ with $4 \mid k$. -/
theorem qParam_eisensteinMaxImZero_ne_star {k : ℕ} (hk : 12 ≤ k) (hk4 : k % 4 = 0) :
    Function.Periodic.qParam 1
        (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ) ≠
      star (Function.Periodic.qParam 1
        (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ)) := by
  let z := eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩
  let q_k := Function.Periodic.qParam 1 (z : ℂ)
  obtain ⟨hq_polar, hα0, hαπ⟩ := qParam_eisensteinMaxImZero_eq_polar hk hk4
  have hq_im_pos : 0 < q_k.im := by
    change 0 < (Function.Periodic.qParam 1 (z : ℂ)).im
    rw [hq_polar, mul_comm Complex.I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    have hnorm_pos : 0 < ‖q_k‖ := norm_pos_iff.mpr (Function.Periodic.qParam_ne_zero _)
    exact mul_pos hnorm_pos (Real.sin_pos_of_pos_of_lt_pi hα0 hαπ)
  intro h
  have him := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma qParam_eisensteinMaxImZero_mem_ball {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) :
    Function.Periodic.qParam 1 (eisensteinMaxImZero hk hk2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  simpa only [Nat.cast_one] using UpperHalfPlane.norm_qParam_lt_one 1 (eisensteinMaxImZero hk hk2)

private lemma star_qParam_eisensteinMaxImZero_mem_ball {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) :
    star (Function.Periodic.qParam 1 (eisensteinMaxImZero hk hk2 : ℂ)) ∈
      Metric.ball (0 : ℂ) 1 := by
  simpa only [Metric.mem_ball, dist_zero_right, norm_star] using
    qParam_eisensteinMaxImZero_mem_ball hk hk2

private lemma cuspFunction_E_qParam_eisensteinMaxImZero {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) :
    cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))
        (Function.Periodic.qParam 1 (eisensteinMaxImZero hk hk2 : ℂ)) = 0 := by
  rw [SlashInvariantFormClass.eq_cuspFunction (E (by omega : 3 ≤ k))
      (eisensteinMaxImZero hk hk2) one_mem_strictPeriods_SL one_ne_zero,
    E_eisensteinMaxImZero hk hk2]

/-- Residue of $1 / \mathrm{E}_k(q)$ at the minimal-modulus zero $q(z_k)$ for $k \ge 12$,
$4 \mid k$: $\mathrm{res}_{q(z_k)}(\mathrm{E}_k^{-1}) = q(z_k) / \Theta(\mathrm{E}_k)(q(z_k))$. -/
theorem residue_inv_cuspFunction_E_at_qParam {k : ℕ} (hk : 12 ≤ k) (hk4 : k % 4 = 0) :
    let q_k := Function.Periodic.qParam 1
      (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ)
    TauCeti.Contour.residue (fun q ↦ (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹) q_k =
      q_k / thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) q_k := by
  intro q_k
  have hk2 : Even k := even_of_mod_four_eq_zero hk4
  have hF_an : AnalyticAt ℂ (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) q_k :=
    analyticOnNhd_cuspFunction_E (by omega : 3 ≤ k) q_k
      (qParam_eisensteinMaxImZero_mem_ball (by omega : 4 ≤ k) hk2)
  have hF0 : cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q_k = 0 :=
    cuspFunction_E_qParam_eisensteinMaxImZero (by omega : 4 ≤ k) hk2
  have hd0 : deriv (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) q_k ≠ 0 :=
    (deriv_cuspFunction_E_qParam_eisensteinMaxImZero_ne_zero_iff (by omega : 4 ≤ k) hk2).mpr
      (by omega : k ≠ 8)
  rw [TauCeti.Contour.residue_inv_of_zero_deriv_ne_zero hF_an hF0 hd0, thetaComplex_apply]
  have hq0 : q_k ≠ 0 := Function.Periodic.qParam_ne_zero _
  field_simp [hq0, hd0]

/-- Residue of $1 / \mathrm{E}_k(q)$ at the conjugate minimal-modulus zero $\overline{q(z_k)}$
for $k \ge 12$, $4 \mid k$:
$\mathrm{res}_{\overline{q(z_k)}}(\mathrm{E}_k^{-1}) =
\overline{q(z_k)} / \Theta(\mathrm{E}_k)(\overline{q(z_k)})$. -/
theorem residue_inv_cuspFunction_E_at_star_qParam {k : ℕ} (hk : 12 ≤ k) (hk4 : k % 4 = 0) :
    let sq_k := star (Function.Periodic.qParam 1
      (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ))
    TauCeti.Contour.residue (fun q ↦ (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹) sq_k =
      sq_k / thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) sq_k := by
  intro sq_k
  have hk2 : Even k := even_of_mod_four_eq_zero hk4
  have hF_an : AnalyticAt ℂ (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) sq_k :=
    analyticOnNhd_cuspFunction_E (by omega : 3 ≤ k) sq_k
      (star_qParam_eisensteinMaxImZero_mem_ball (by omega : 4 ≤ k) hk2)
  have hF0 : cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) sq_k = 0 :=
    cuspFunction_E_star_qParam_eisensteinMaxImZero (by omega : 4 ≤ k) hk2
  have hd0 : deriv (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) sq_k ≠ 0 :=
    deriv_cuspFunction_E_star_qParam_eisensteinMaxImZero_ne_zero hk hk2 hk4
  rw [TauCeti.Contour.residue_inv_of_zero_deriv_ne_zero hF_an hF0 hd0, thetaComplex_apply]
  have hq0 : sq_k ≠ 0 := star_ne_zero.mpr (Function.Periodic.qParam_ne_zero _)
  field_simp [hq0, hd0]

/-! ### 2. Two-Pole Radius, $q$-Expansion, and Oscillatory Zero Sequence -/

private lemma twoPoles_data_of_twelve_le {k : ℕ} (hk : 12 ≤ k) (hk4 : k % 4 = 0) :
    let hk2 : Even k := even_of_mod_four_eq_zero hk4
    let q_k := Function.Periodic.qParam 1 (eisensteinMaxImZero (by omega : 4 ≤ k) hk2 : ℂ)
    let f : ℂ → ℂ := fun q ↦ (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹
    ∃ R : ℝ,
      0 < ‖q_k‖ ∧ ‖q_k‖ < R ∧ R ≤ 1 ∧ ‖star q_k‖ = ‖q_k‖ ∧ q_k ≠ star q_k ∧
      DifferentiableOn ℂ f (Metric.ball 0 R \ {q_k, star q_k}) ∧
      meromorphicOrderAt f q_k = -1 ∧ meromorphicOrderAt f (star q_k) = -1 := by
  intro hk2 q_k f
  obtain ⟨R, hR_gt, hR_le, hR_zeros⟩ :=
    exists_ball_zero_cuspFunction_E_subset_sphere (by omega : 4 ≤ k) hk2
  have hF_an : AnalyticOnNhd ℂ (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) (Metric.ball 0 R) :=
    (analyticOnNhd_cuspFunction_E (by omega : 3 ≤ k)).mono (Metric.ball_subset_ball hR_le)
  have hF_ne : ∀ z ∈ Metric.ball (0 : ℂ) R \ {q_k, star q_k},
      cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) z ≠ 0 := fun z hz hFz ↦ by
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hR_le hz.1
    have hnorm := hR_zeros z hz.1 hFz
    have hmem := (norm_qParam_eisensteinMaxImZero_eq_iff_of_twelve_le hk hk2 hk4 hz1 hFz).mp hnorm
    exact hz.2 hmem
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 R \ {q_k, star q_k}) := fun z hz ↦
    ((hF_an z hz.1).inv (hF_ne z hz)).differentiableAt.differentiableWithinAt
  have hm1 := (Complex.meromorphicOrderAt_inv_pow_eq_neg
    (analyticOnNhd_cuspFunction_E (by omega : 3 ≤ k) q_k
      (qParam_eisensteinMaxImZero_mem_ball (by omega : 4 ≤ k) hk2))
    (cuspFunction_E_qParam_eisensteinMaxImZero (by omega : 4 ≤ k) hk2)
    ((deriv_cuspFunction_E_qParam_eisensteinMaxImZero_ne_zero_iff (by omega : 4 ≤ k) hk2).mpr
      (by omega : k ≠ 8)) 1).2
  have hm2 := (Complex.meromorphicOrderAt_inv_pow_eq_neg
    (analyticOnNhd_cuspFunction_E (by omega : 3 ≤ k) (star q_k)
      (star_qParam_eisensteinMaxImZero_mem_ball (by omega : 4 ≤ k) hk2))
    (cuspFunction_E_star_qParam_eisensteinMaxImZero (by omega : 4 ≤ k) hk2)
    (deriv_cuspFunction_E_star_qParam_eisensteinMaxImZero_ne_zero hk hk2 hk4) 1).2
  exact ⟨R, norm_pos_iff.mpr (Function.Periodic.qParam_ne_zero _), hR_gt, hR_le, norm_star q_k,
    qParam_eisensteinMaxImZero_ne_star hk hk4, hf_diff,
    by simpa using hm1, by simpa using hm2⟩

private lemma eisensteinRecipSeries_eq_taylorMk {k : ℕ} (hk : 12 ≤ k) (hk4 : k % 4 = 0) :
    eisensteinRecipSeries k =
      PowerSeries.mk fun n ↦
        (n.factorial : ℂ)⁻¹ *
          iteratedDeriv n (fun q ↦ (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹) 0 := by
  have hk2 := even_of_mod_four_eq_zero hk4
  simpa only [pow_one] using eisensteinRecipSeries_pow_eq_taylorMk (by omega : 3 ≤ k) hk2 1

private lemma residue_inv_cuspFunction_E_at_qParam_div {k : ℕ} (hk : 12 ≤ k) (hk4 : k % 4 = 0) :
    let q_k := Function.Periodic.qParam 1
      (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ)
    TauCeti.Contour.residue (fun q ↦ (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹) q_k /
        q_k =
      (thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) q_k)⁻¹ := by
  intro q_k
  have hres :
      TauCeti.Contour.residue (fun q ↦ (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹) q_k =
        q_k / thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) q_k :=
    residue_inv_cuspFunction_E_at_qParam hk hk4
  rw [hres, div_div, mul_comm _ q_k, div_mul_cancel_left₀ (Function.Periodic.qParam_ne_zero _)]

private lemma residue_inv_cuspFunction_E_at_star_qParam_div {k : ℕ} (hk : 12 ≤ k)
    (hk4 : k % 4 = 0) :
    let sq_k := star (Function.Periodic.qParam 1
      (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ))
    TauCeti.Contour.residue (fun q ↦ (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹) sq_k /
        sq_k =
      (thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) sq_k)⁻¹ := by
  intro sq_k
  have hres :
      TauCeti.Contour.residue (fun q ↦ (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹) sq_k =
        sq_k / thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) sq_k :=
    residue_inv_cuspFunction_E_at_star_qParam hk hk4
  rw [hres, div_div, mul_comm _ sq_k,
    div_mul_cancel_left₀ (star_ne_zero.mpr (Function.Periodic.qParam_ne_zero _))]

private lemma twoPoles_asymptotics_of_twelve_le {k : ℕ} (hk : 12 ≤ k) (hk4 : k % 4 = 0) :
    let q_k := Function.Periodic.qParam 1
      (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ)
    (eisensteinRecipSeries k).radius = ENNReal.ofReal ‖q_k‖ ∧
      (∀ {q : ℂ}, q ∈ Metric.ball (0 : ℂ) ‖q_k‖ →
        HasSum (fun n ↦ eisensteinRecipCoeff k n * q ^ n)
          (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹) ∧
      Tendsto (fun n : ℕ ↦
          eisensteinRecipCoeff k n * q_k ^ n +
            (thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) q_k)⁻¹ +
            (thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) (star q_k))⁻¹ *
              (q_k / star q_k) ^ n)
        atTop (𝓝 0) := by
  intro q_k
  obtain ⟨R, hq_pos, hqR, _, hsn, hne, hf_diff, hm1, hm2⟩ := twoPoles_data_of_twelve_le hk hk4
  obtain ⟨hrad, hsum, htend⟩ :=
    Complex.twoPoles_radius_hasSum_asymptotics hq_pos hqR hsn hne hf_diff hm1 hm2
  have hser := eisensteinRecipSeries_eq_taylorMk hk hk4
  have hcoeff : ∀ n,
      (PowerSeries.mk fun m ↦ (m.factorial : ℂ)⁻¹ *
        iteratedDeriv m (fun q ↦ (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹) 0).coeff n =
        eisensteinRecipCoeff k n := fun n ↦ by
    rw [← hser, eisensteinRecipCoeff_def]
  refine ⟨by rwa [← hser] at hrad, fun {q} hq ↦ (hsum hq).congr_fun fun n ↦ by rw [hcoeff n],
    ?_⟩
  have hr1 :
      TauCeti.Contour.residue (fun q ↦ (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹) q_k /
          q_k =
        (thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) q_k)⁻¹ :=
    residue_inv_cuspFunction_E_at_qParam_div hk hk4
  have hr2 :
      TauCeti.Contour.residue (fun q ↦ (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹)
          (star q_k) / star q_k =
        (thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) (star q_k))⁻¹ :=
    residue_inv_cuspFunction_E_at_star_qParam_div hk hk4
  refine htend.congr fun n ↦ ?_
  rw [hcoeff n, hr1, hr2]

/-- Convergence radius of $\mathrm{E}_k(q)^{-1}$ equals $\|q(z_k)\|$ when $k \ge 12$ and
$4 \mid k$. -/
theorem eisensteinRecipSeries_radius_of_twelve_le {k : ℕ} (hk : 12 ≤ k) (hk4 : k % 4 = 0) :
    (eisensteinRecipSeries k).radius =
      ENNReal.ofReal
        ‖Function.Periodic.qParam 1
          (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ)‖ :=
  (twoPoles_asymptotics_of_twelve_le hk hk4).1

/-- Convergent $q$-expansion $\sum_{n=0}^{\infty} \beta_k(n)\,q^n = \mathrm{E}_k(q)^{-1}$ on
the open disc `Metric.ball 0 ‖q(z_k)‖` for $k \ge 12$, $4 \mid k$. -/
theorem hasSum_eisensteinRecipCoeff_of_twelve_le {k : ℕ} (hk : 12 ≤ k) (hk4 : k % 4 = 0)
    {q : ℂ}
    (hq : q ∈
      Metric.ball (0 : ℂ)
        ‖Function.Periodic.qParam 1
          (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ)‖) :
    HasSum (fun n ↦ eisensteinRecipCoeff k n * q ^ n)
      (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹ :=
  (twoPoles_asymptotics_of_twelve_le hk hk4).2.1 hq

/-- Oscillatory zero-sequence asymptotic for $\beta_k(n)\,q(z_k)^n$ when $k \ge 12$ and
$4 \mid k$. -/
theorem tendsto_eisensteinRecipCoeff_twoPoles_zero {k : ℕ} (hk : 12 ≤ k) (hk4 : k % 4 = 0) :
    let q_k := Function.Periodic.qParam 1
      (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ)
    Tendsto (fun n : ℕ ↦
        eisensteinRecipCoeff k n * q_k ^ n +
          (thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) q_k)⁻¹ +
          (thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) (star q_k))⁻¹ *
            (q_k / star q_k) ^ n)
      atTop (𝓝 0) :=
  (twoPoles_asymptotics_of_twelve_le hk hk4).2.2

/-- Combined convergence radius, $q$-expansion identity on `Metric.ball 0 ‖q(z_k)‖`, and
oscillatory zero-sequence asymptotic for $1 / \mathrm{E}_k(q)$ when $k \ge 12$ and $4 \mid k$. -/
theorem th4_radius_hasSum_zero_seq {k : ℕ} (hk : 12 ≤ k) (hk4 : k % 4 = 0) :
    (eisensteinRecipSeries k).radius =
        ENNReal.ofReal
          ‖Function.Periodic.qParam 1
            (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ)‖ ∧
      (∀ q ∈
          Metric.ball (0 : ℂ)
            ‖Function.Periodic.qParam 1
              (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ)‖,
        HasSum (fun n ↦ eisensteinRecipCoeff k n * q ^ n)
          (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) q)⁻¹) ∧
      Tendsto (fun n : ℕ ↦
          eisensteinRecipCoeff k n *
            (Function.Periodic.qParam 1
              (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ)) ^ n +
            (thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))))
              (Function.Periodic.qParam 1
                (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ)))⁻¹ +
            (thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))))
              (star (Function.Periodic.qParam 1
                (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ))))⁻¹ *
              (Function.Periodic.qParam 1
                (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ) /
                star (Function.Periodic.qParam 1
                  (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ))) ^ n)
        atTop (𝓝 0) :=
  ⟨eisensteinRecipSeries_radius_of_twelve_le hk hk4,
    fun _ hq ↦ hasSum_eisensteinRecipCoeff_of_twelve_le hk hk4 hq,
    tendsto_eisensteinRecipCoeff_twoPoles_zero hk hk4⟩

/-- Uniform boundedness of the conjugate-pole oscillatory expression
$\Theta(\mathrm{E}_k)(q(z_k))^{-1} +
\Theta(\mathrm{E}_k)(\overline{q(z_k)})^{-1}\bigl(q(z_k)/\overline{q(z_k)}\bigr)^n$
for $k \ge 12$ and $4 \mid k$. -/
theorem oscillation_term_bounded {k : ℕ} (hk : 12 ≤ k) (hk4 : k % 4 = 0) :
    let q_k := Function.Periodic.qParam 1
      (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ)
    ∃ M : ℝ, ∀ n : ℕ,
      ‖(thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) q_k)⁻¹ +
          (thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))) (star q_k))⁻¹ *
            (q_k / star q_k) ^ n‖ ≤ M := by
  intro q_k
  let F := cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))
  refine ⟨‖(thetaComplex F q_k)⁻¹‖ + ‖(thetaComplex F (star q_k))⁻¹‖, fun n ↦ ?_⟩
  have hunit : ‖q_k / star q_k‖ = 1 := by
    rw [norm_div, norm_star, div_self (norm_ne_zero_iff.mpr (Function.Periodic.qParam_ne_zero _))]
  calc
    ‖(thetaComplex F q_k)⁻¹ + (thetaComplex F (star q_k))⁻¹ * (q_k / star q_k) ^ n‖
        ≤ ‖(thetaComplex F q_k)⁻¹‖ + ‖(thetaComplex F (star q_k))⁻¹ * (q_k / star q_k) ^ n‖ :=
      norm_add_le _ _
    _ = ‖(thetaComplex F q_k)⁻¹‖ + ‖(thetaComplex F (star q_k))⁻¹‖ * 1 ^ n := by
      rw [norm_mul, norm_pow, hunit]
    _ = ‖(thetaComplex F q_k)⁻¹‖ + ‖(thetaComplex F (star q_k))⁻¹‖ := by simp

/-! ### 3. Subsequence Asymptotics -/

/-- Real-part simplification of the conjugate-pole oscillatory asymptotic term for every $n \in
\mathbb{N}$:
$-q(z_k)^{-n}\bigl(\Theta(\mathrm{E}_k)(q(z_k))^{-1} +
\Theta(\mathrm{E}_k)(\overline{q(z_k)})^{-1}(q(z_k)/\overline{q(z_k)})^n\bigr) =
-2\,\mathrm{Re}\bigl(q(z_k)^{-n}/\Theta(\mathrm{E}_k)(q(z_k))\bigr)$. -/
theorem neg_qParam_zpow_mul_oscillation_eq {k : ℕ} (hk : 12 ≤ k) (hk4 : k % 4 = 0) (n : ℕ) :
    let q_k := Function.Periodic.qParam 1
      (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ);
    let F := cuspFunction 1 (⇑(E (by omega : 3 ≤ k)));
    -q_k ^ (-(n : ℤ)) *
        ((thetaComplex F q_k)⁻¹ + (thetaComplex F (star q_k))⁻¹ * (q_k / star q_k) ^ n) =
      ((-2 * (q_k ^ (-(n : ℤ)) / thetaComplex F q_k).re : ℝ) : ℂ) := by
  intro q_k F
  have hk2 : Even k := even_of_mod_four_eq_zero hk4
  have hconj : thetaComplex F (star q_k) = star (thetaComplex F q_k) :=
    thetaComplex_cuspFunction_E_conj (by omega : 3 ≤ k) hk2
      (qParam_eisensteinMaxImZero_mem_ball (by omega : 4 ≤ k) hk2)
  have hq0 : q_k ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hpow_ne : q_k ^ n ≠ 0 := pow_ne_zero n hq0
  have hterm1 :
      q_k ^ (-(n : ℤ)) * (thetaComplex F q_k)⁻¹ = q_k ^ (-(n : ℤ)) / thetaComplex F q_k :=
    (div_eq_mul_inv _ _).symm
  have hterm2 :
      q_k ^ (-(n : ℤ)) * ((thetaComplex F (star q_k))⁻¹ * (q_k / star q_k) ^ n) =
        star (q_k ^ (-(n : ℤ)) / thetaComplex F q_k) := by
    rw [hconj, div_pow, zpow_neg, zpow_natCast, star_div₀, star_inv₀, star_pow]
    calc
      (q_k ^ n)⁻¹ * ((star (thetaComplex F q_k))⁻¹ * (q_k ^ n / star q_k ^ n)) =
          ((q_k ^ n)⁻¹ * q_k ^ n) * (star q_k ^ n)⁻¹ * (star (thetaComplex F q_k))⁻¹ := by
        ring
      _ = (star q_k ^ n)⁻¹ / star (thetaComplex F q_k) := by
        rw [inv_mul_cancel₀ hpow_ne, one_mul, div_eq_mul_inv]
  have hsum :
      q_k ^ (-(n : ℤ)) *
          ((thetaComplex F q_k)⁻¹ + (thetaComplex F (star q_k))⁻¹ * (q_k / star q_k) ^ n) =
        ((2 * (q_k ^ (-(n : ℤ)) / thetaComplex F q_k).re : ℝ) : ℂ) := by
    rw [mul_add, hterm1, hterm2, Complex.star_def, Complex.add_conj]
  calc
    -q_k ^ (-(n : ℤ)) *
        ((thetaComplex F q_k)⁻¹ + (thetaComplex F (star q_k))⁻¹ * (q_k / star q_k) ^ n)
        = -(q_k ^ (-(n : ℤ)) *
          ((thetaComplex F q_k)⁻¹ + (thetaComplex F (star q_k))⁻¹ * (q_k / star q_k) ^ n)) := by
      ring
    _ = -((2 * (q_k ^ (-(n : ℤ)) / thetaComplex F q_k).re : ℝ) : ℂ) := by rw [hsum]
    _ = ((-2 * (q_k ^ (-(n : ℤ)) / thetaComplex F q_k).re : ℝ) : ℂ) := by
      push_cast
      ring

/-- Subsequence asymptotic ratio theorem for $k \ge 12$, $4 \mid k$: there exists a strictly
increasing sequence $\varphi : \mathbb{N} \to \mathbb{N}$ with $\varphi(t) \ge 1$ such that the
ratio of $\beta_k(\varphi(t))$ to the oscillatory main term converges to $1$. -/
theorem th5_subsequence_asymptotics {k : ℕ} (hk : 12 ≤ k) (hk4 : k % 4 = 0) :
    let q_k := Function.Periodic.qParam 1
      (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ)
    let F := cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ t : ℕ, 1 ≤ φ t) ∧
      Tendsto (fun t : ℕ ↦
          eisensteinRecipCoeff k (φ t) /
            (-q_k ^ (-(φ t : ℤ)) *
              ((thetaComplex F q_k)⁻¹ + (thetaComplex F (star q_k))⁻¹ *
                (q_k / star q_k) ^ (φ t))))
        atTop (𝓝 1) := by
  intro q_k F
  obtain ⟨R, hq_pos, hqR, _, hsn, hne, hf_diff, hm1, hm2⟩ := twoPoles_data_of_twelve_le hk hk4
  obtain ⟨φ₀, hφ₀_mono, hφ₀_lim⟩ :=
    Complex.exists_strictMono_tendsto_taylorCoeff_div_twoPoles hq_pos hqR hsn hne hf_diff hm1 hm2
  refine ⟨fun t ↦ φ₀ (t + 1), fun a b hab ↦ hφ₀_mono (Nat.add_lt_add_right hab 1),
    fun t ↦ (Nat.succ_le_succ (Nat.zero_le t)).trans (hφ₀_mono.id_le (t + 1)), ?_⟩
  have hr1 :
      TauCeti.Contour.residue (fun q ↦ (F q)⁻¹) q_k / q_k = (thetaComplex F q_k)⁻¹ :=
    residue_inv_cuspFunction_E_at_qParam_div hk hk4
  have hr2 :
      TauCeti.Contour.residue (fun q ↦ (F q)⁻¹) (star q_k) / star q_k =
        (thetaComplex F (star q_k))⁻¹ :=
    residue_inv_cuspFunction_E_at_star_qParam_div hk hk4
  refine (hφ₀_lim.comp (tendsto_add_atTop_nat 1)).congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← eisensteinRecipSeries_eq_taylorMk hk hk4, ← eisensteinRecipCoeff_def, hr1, hr2]

/-- Real-part subsequence asymptotic ratio theorem for $k \ge 12$, $4 \mid k$, in both complex
and real form: the ratio
$\beta_k(\varphi(t)) / \bigl(-2\,\mathrm{Re}(q(z_k)^{-\varphi(t)} /
\Theta(\mathrm{E}_k)(q(z_k)))\bigr)$ converges to $1$. -/
theorem th5_subsequence_asymptotics_re {k : ℕ} (hk : 12 ≤ k) (hk4 : k % 4 = 0) :
    let q_k := Function.Periodic.qParam 1
      (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ)
    let F := cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ t : ℕ, 1 ≤ φ t) ∧
      Tendsto (fun t : ℕ ↦
          eisensteinRecipCoeff k (φ t) /
            ((-2 * (q_k ^ (-(φ t : ℤ)) / thetaComplex F q_k).re : ℝ) : ℂ))
        atTop (𝓝 1) ∧
      Tendsto (fun t : ℕ ↦
          eisensteinRecipReal k (φ t) /
            (-2 * (q_k ^ (-(φ t : ℤ)) / thetaComplex F q_k).re))
        atTop (𝓝 1) := by
  intro q_k F
  have hk2 : Even k := even_of_mod_four_eq_zero hk4
  obtain ⟨φ, hmono, hge1, hlim⟩ := th5_subsequence_asymptotics hk hk4
  have hlim_c :
      Tendsto (fun t : ℕ ↦
          eisensteinRecipCoeff k (φ t) /
            ((-2 * (q_k ^ (-(φ t : ℤ)) / thetaComplex F q_k).re : ℝ) : ℂ))
        atTop (𝓝 1) :=
    hlim.congr fun t ↦ by rw [neg_qParam_zpow_mul_oscillation_eq hk hk4 (φ t)]
  refine ⟨φ, hmono, hge1, hlim_c, ?_⟩
  have hlim_r := (Complex.continuous_re.tendsto 1).comp hlim_c
  rw [Complex.one_re] at hlim_r
  refine hlim_r.congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← eisensteinRecipCoeff_eq_ofReal (by omega : 2 ≤ k) hk2 (φ t), ← Complex.ofReal_div,
    Complex.ofReal_re]

/-! ### 4. Sign-Variation Density, Nonzero Density, and Vanishing Limit -/

private lemma signVariations_and_limsup_of_twelve_le {k : ℕ} (hk : 12 ≤ k) (hk4 : k % 4 = 0) :
    Tendsto (fun n : ℕ ↦ (signChangeCount k n : ℝ) / (n : ℝ)) atTop
        (𝓝 (2 * (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩).re)) ∧
      (∀ᶠ n : ℕ in atTop, 0 < nonzeroCoeffCount k n) ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ (n : ℝ) / (nonzeroCoeffCount k n : ℝ)) ∧
      Filter.limsup (fun n : ℕ ↦ (n : ℝ) / (nonzeroCoeffCount k n : ℝ)) atTop ≤ 2 := by
  have hk2 : Even k := even_of_mod_four_eq_zero hk4
  let z := eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩
  let q_k := Function.Periodic.qParam 1 (z : ℂ)
  let F := cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))
  let f : ℂ → ℂ := fun q ↦ (F q)⁻¹
  obtain ⟨R, hq_pos, hqR, hR_le, _, _, hf_diff, hm1, hm2⟩ := twoPoles_data_of_twelve_le hk hk4
  obtain ⟨hq_polar, hα0, hαπ⟩ := qParam_eisensteinMaxImZero_eq_polar hk hk4
  have hq_polar' :
      q_k = (‖q_k‖ : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * z.re : ℝ) : ℂ)) :=
    hq_polar
  have hf_diff' : DifferentiableOn ℂ f (Metric.ball 0 R \ {q_k, star q_k}) := hf_diff
  have hm1' : meromorphicOrderAt f q_k = -1 := hm1
  have hm2' : meromorphicOrderAt f (star q_k) = -1 := hm2
  have hf_conj :
      ∀ w ∈ Metric.ball (0 : ℂ) R \ {q_k, star q_k}, f (star w) = star (f w) := fun w hw ↦ by
    dsimp only [f, F]
    rw [cuspFunction_E_conj (by omega : 3 ≤ k) hk2 (Metric.ball_subset_ball hR_le hw.1),
      star_inv₀]
  rw [hq_polar'] at hf_diff' hm1' hm2' hf_conj
  have hpol := Complex.signVariations_and_limsup_of_conjugate_poles (r := ‖q_k‖)
    (α := 2 * Real.pi * z.re) (R := R) hq_pos hqR hα0 hαπ hf_diff' hm1' hm2' hf_conj
  have ha_eq :
      (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0).re) = eisensteinRecipReal k := by
    ext n
    have hcoeff : (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 = eisensteinRecipCoeff k n := by
      have hser := congrArg (PowerSeries.coeff n) (eisensteinRecipSeries_eq_taylorMk hk hk4).symm
      simpa only [PowerSeries.coeff_mk, ← eisensteinRecipCoeff_def] using hser
    rw [hcoeff, eisensteinRecipReal_def]
  have hlim_eq : 2 * Real.pi * z.re / Real.pi = 2 * z.re := by
    field_simp [Real.pi_ne_zero]
  have hcount :
      ∀ n : ℕ,
        nonzeroCoeffCount k n =
          ((Finset.range n).filter fun m ↦
            ((m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0).re ≠ 0).card := fun n ↦ by
    rw [nonzeroCoeffCount_def]
    simp_rw [congrFun ha_eq]
  refine ⟨?_, ?_⟩
  · simpa only [signChangeCount_def, ha_eq, hlim_eq] using hpol.2.1
  · simpa only [← hcount] using hpol.2.2

/-- Sign-variation density limit for $k \ge 12$ with $4 \mid k$:
$\lim_{n \to \infty} A_k(n) / n = 2\,\mathrm{Re}(z_k)$. -/
theorem th6_signChange_density {k : ℕ} (hk : 12 ≤ k) (hk4 : k % 4 = 0) :
    Tendsto (fun n : ℕ ↦ (signChangeCount k n : ℝ) / (n : ℝ)) atTop
      (𝓝 (2 * (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩).re)) :=
  (signVariations_and_limsup_of_twelve_le hk hk4).1

/-- Nonzero reciprocal coefficient density for $k \ge 12$ with $4 \mid k$: eventually $B_k(n) > 0$,
$n / B_k(n)$ is eventually bounded above, and $\limsup_{n \to \infty} n / B_k(n) \le 2$. -/
theorem th6_nonzeroCoeff_limsup {k : ℕ} (hk : 12 ≤ k) (hk4 : k % 4 = 0) :
    (∀ᶠ n : ℕ in atTop, 0 < nonzeroCoeffCount k n) ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ (n : ℝ) / (nonzeroCoeffCount k n : ℝ)) ∧
      Filter.limsup (fun n : ℕ ↦ (n : ℝ) / (nonzeroCoeffCount k n : ℝ)) atTop ≤ 2 :=
  (signVariations_and_limsup_of_twelve_le hk hk4).2

/-- Combined sign-variation density and nonzero-coefficient density for $k \ge 12$ with
$4 \mid k$. -/
theorem th6_signChange_and_nonzero_density {k : ℕ} (hk : 12 ≤ k) (hk4 : k % 4 = 0) :
    Tendsto (fun n : ℕ ↦ (signChangeCount k n : ℝ) / (n : ℝ)) atTop
        (𝓝 (2 * (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩).re)) ∧
      (∀ᶠ n : ℕ in atTop, 0 < nonzeroCoeffCount k n) ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ (n : ℝ) / (nonzeroCoeffCount k n : ℝ)) ∧
      Filter.limsup (fun n : ℕ ↦ (n : ℝ) / (nonzeroCoeffCount k n : ℝ)) atTop ≤ 2 :=
  ⟨th6_signChange_density hk hk4, th6_nonzeroCoeff_limsup hk hk4⟩

/-- Vanishing of the asymptotic sign-change density as weight $4\ell \to \infty$:
$\lim_{\ell \to \infty} \lim_{n \to \infty} A_{4\ell}(n) / n = 0$. -/
theorem cor3_signChange_density_tendsto_zero :
    Tendsto
      (fun l : ℕ ↦ Filter.limUnder atTop (fun n : ℕ ↦ (signChangeCount (4 * l) n : ℝ) / (n : ℝ)))
      atTop (𝓝 0) := by
  let g : ℕ → ℝ := fun l ↦
    Filter.limUnder atTop (fun n : ℕ ↦ (signChangeCount (4 * l) n : ℝ) / (n : ℝ))
  have hbound : ∀ l : ℕ, 3 ≤ l → 0 ≤ g l ∧ g l ≤ Real.pi / ((l / 3 : ℕ) : ℝ) := fun l hl ↦ by
    have hk : 12 ≤ 4 * l := by omega
    have hk4 : (4 * l) % 4 = 0 := by omega
    have hk2 : Even (4 * l) := even_of_mod_four_eq_zero hk4
    have hlim_eq :
        g l = 2 * (eisensteinMaxImZero (by omega : 4 ≤ 4 * l) ⟨(4 * l) / 2, by omega⟩).re :=
      (th6_signChange_density hk hk4).limUnder_eq
    obtain ⟨φ, hφ_lo, hφ_hi, hexp⟩ := kohnen_eisensteinMaxImZero_angle hk hk2 hk4
    have hN_eq : 4 * l / 12 = l / 3 := by omega
    rw [hN_eq] at hφ_lo
    have hN_pos : (0 : ℝ) < ((l / 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hφ_nonneg : 0 ≤ φ := by
      have h1 : (1 : ℝ) ≤ ((l / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ l / 3)
      have hdiv : 0 ≤ (((l / 3 : ℕ) : ℝ) - 1) / ((l / 3 : ℕ) : ℝ) :=
        div_nonneg (by linarith) hN_pos.le
      linarith
    have hz_re :
        (eisensteinMaxImZero (by omega : 4 ≤ 4 * l) ⟨(4 * l) / 2, by omega⟩).re =
          Real.cos (Real.pi / 2 * φ) := by
      rw [← UpperHalfPlane.coe_re, hexp]
      rw [show (Real.pi : ℂ) / 2 * Complex.I * (φ : ℂ) =
          ((Real.pi / 2 * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
    have harg_nonneg : 0 ≤ Real.pi / 2 * φ := mul_nonneg (by positivity) hφ_nonneg
    have harg_le : Real.pi / 2 * φ ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hcos_nonneg : 0 ≤ Real.cos (Real.pi / 2 * φ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], harg_le⟩
    have hcos_le : Real.cos (Real.pi / 2 * φ) ≤ Real.pi / 2 * (1 - φ) := by
      rw [← Real.sin_pi_div_two_sub, show Real.pi / 2 - Real.pi / 2 * φ =
          Real.pi / 2 * (1 - φ) by ring]
      exact Real.sin_le (by nlinarith [Real.pi_pos])
    have hone_sub : 1 - φ ≤ 1 / ((l / 3 : ℕ) : ℝ) := by
      have hid : 1 - (((l / 3 : ℕ) : ℝ) - 1) / ((l / 3 : ℕ) : ℝ) = 1 / ((l / 3 : ℕ) : ℝ) := by
        field_simp [hN_pos.ne']
        ring
      linarith
    rw [hlim_eq, hz_re]
    refine ⟨mul_nonneg (by norm_num) hcos_nonneg, ?_⟩
    calc
      2 * Real.cos (Real.pi / 2 * φ) ≤ 2 * (Real.pi / 2 * (1 - φ)) := by linarith
      _ ≤ 2 * (Real.pi / 2 * (1 / ((l / 3 : ℕ) : ℝ))) := by
        nlinarith [Real.pi_pos]
      _ = Real.pi / ((l / 3 : ℕ) : ℝ) := by ring
  have hdiv_atTop : Tendsto (fun l : ℕ ↦ l / 3) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨3 * b, fun l hl ↦ by omega⟩
  have hhi : Tendsto (fun l : ℕ ↦ Real.pi / ((l / 3 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hdiv_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (Filter.eventually_atTop.mpr ⟨3, fun l hl ↦ (hbound l hl).1⟩)
    (Filter.eventually_atTop.mpr ⟨3, fun l hl ↦ (hbound l hl).2⟩)

/-! ### 5. Low-Index Sign-Change Sanity Check -/

/-- For every $k \ge 12$ with $4 \mid k$, the first reciprocal Fourier coefficient $\beta_k(1) =
2k / B_k$ is strictly negative, yielding $A_k(1) = 1$ and $B_k(2) = 2$. -/
theorem eisensteinRecipReal_one_neg_of_twelve_le {k : ℕ} (hk : 12 ≤ k) (hk4 : k % 4 = 0) :
    eisensteinRecipReal k 1 < 0 ∧ signChangeCount k 1 = 1 ∧ nonzeroCoeffCount k 2 = 2 := by
  have hk2 : Even k := even_of_mod_four_eq_zero hk4
  have hrec : eisensteinRecipReal k 1 = 2 * (k : ℝ) / (bernoulli k : ℝ) := by
    rw [eisensteinRecipReal_rec (by omega : 2 ≤ k) hk2 le_rfl]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
      eisensteinRecipReal_zero (by omega : 2 ≤ k) hk2, ArithmeticFunction.sigma_one,
      Nat.cast_one, mul_one]
  have hBk_neg : (bernoulli k : ℝ) < 0 := by
    rw [show k = 4 * (k / 4) by omega]
    exact_mod_cast Bernoulli.four_mul_neg (k / 4) (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h1_neg : eisensteinRecipReal k 1 < 0 := by
    rw [hrec]
    exact div_neg_of_pos_of_neg (by positivity) hBk_neg
  have hsc : signChangeCount k 1 = 1 := by
    rw [signChangeCount_def, ← List.signVariations_map_sign, List.range_succ, List.range_one]
    simp only [List.map_append, List.map_cons, List.map_nil,
      eisensteinRecipReal_zero (by omega : 2 ≤ k) hk2, sign_one, sign_neg h1_neg]
    decide
  have hnz : nonzeroCoeffCount k 2 = 2 := by
    rw [nonzeroCoeffCount_def]
    have hset : (Finset.range 2).filter (fun m ↦ eisensteinRecipReal k m ≠ 0) = {0, 1} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hm, _⟩
        omega
      · rintro (rfl | rfl)
        · exact ⟨by omega, by
            rw [eisensteinRecipReal_zero (by omega : 2 ≤ k) hk2]
            exact one_ne_zero⟩
        · exact ⟨by omega, h1_neg.ne⟩
    rw [hset]
    decide
  exact ⟨h1_neg, hsc, hnz⟩

end Papers.arxiv_2101_07309

end
