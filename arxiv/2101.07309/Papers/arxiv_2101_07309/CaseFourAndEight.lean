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
public import PaperLib.NumberTheory.ModularForms.EisensteinZeros.MinimalZero
public import TauCeti.Analysis.Contour.Residue.PrincipalPart
public import TauCeti.RingTheory.PowerSeries.Radius

import PaperLib.Analysis.Complex.PolarAsymptotics.Basic
import PaperLib.NumberTheory.ModularForms.EisensteinZeros.SpecialValues
import TauCeti.Analysis.Contour.Residue.Quotient

/-!
# Reciprocals of $E_4$ and $E_8$, Low-Weight Identities, and Maximal-Height Zeros

Formalization of Proposition 1, Remark,
Theorem 3, Proposition 3, and Corollary 2
from Bernhard Heim and Markus Neuhauser, *Asymptotic expansion of Fourier coefficients of
reciprocals of Eisenstein series* (`arXiv:2101.07309`). All results are proved under standard
Lean axioms.

## Main declarations

(All declarations live inside `namespace Papers.arxiv_2101_07309`.)

* **Proposition 1**: `prop1_beta4_power_radius_hasSum`,
  `prop1_beta4_power_ratio` — radius of convergence $e^{-\pi\sqrt{3}}$, convergent $q$-expansion
  of $\mathrm{E}_4(q)^{-m}$ on `Metric.ball 0 (Real.exp (-Real.pi * Real.sqrt 3))`, and
  coefficient ratio limit $\beta_{4,m}(n) / \beta_{4,m}(n+1) \to q_\rho = -e^{-\pi\sqrt{3}}$ for
  every $m \ge 1$.
* **Remark**: `remark_identities`,
  `meromorphicOrderAt_cuspFunction_E₄_inv_pow`, `remark_principal_part`,
  `remark_residue_E4_inv_qRho` — low-weight polynomial identities $E_8 = E_4^2$,
  $E_{10} = E_4 E_6$, $E_{14} = E_4^2 E_6$, exact degree-$m$ principal part of $\mathrm{E}_4^{-m}$
  at $q_\rho$ with top coefficient $\mathrm{res}_{q_\rho}(\mathrm{E}_4^{-1})^m$, and residue
  evaluation $\mathrm{res}_{q_\rho}(\mathrm{E}_4^{-1}) = -3 q_\rho / \mathrm{E}_6(q_\rho)$.
* **Theorem 3**: `th3_beta4_integrality`, `th3_beta4_ne_zero`,
  `th3_beta4_asymptotics` — integrality and strict sign alternation
  $(-1)^n \beta_4(n) \in 240\,\mathbb{N}_{\ge 1}$ for $n \ge 1$ ($\beta_4(n) \neq 0$ for all $n$),
  and asymptotic formula $\beta_4(n) \sim -\Theta(\mathrm{E}_4)(q_\rho)^{-1} q_\rho^{-n}$ with
  $\Theta(\mathrm{E}_4)(q_\rho) = -\mathrm{E}_6(q_\rho)/3 \neq 0$.
* **Proposition 3 & Corollary 2**:
  `prop3_eisenstein_max_im_zeros`, `cor2_kohnen_angle` — location and simplicity classification of
  the maximal-height zero $z_k$ of $E_k$ in `ModularGroup.stdFd` and Kohnen's angle bound
  $z_k = e^{\pi i \varphi / 2}$ with $(N-1)/N < \varphi < 1$.

## Source correspondence

* Section 2:
  * Proposition 1 (`\label{prop1}`, equation (13)) and Section 3.1 proof:
    `prop1_beta4_power_radius_hasSum`, `prop1_beta4_power_ratio`.
  * Remark (`\label{identities,principal}`, equations (14)–(15)):
    `remark_identities`, `remark_principal_part`, `remark_residue_E4_inv_qRho`.
  * Theorem 3 (`\label{th3}`, equation (16)) and Section 3.3 proof:
    `th3_beta4_integrality`, `th3_beta4_ne_zero`, `th3_beta4_asymptotics`.
  * Proposition 3 (`\label{prop3}`, equation (17)): `prop3_eisenstein_max_im_zeros`.
  * Corollary 2: `cor2_kohnen_angle`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex EisensteinSeries Filter Metric ModularForm ModularGroup Set Topology UpperHalfPlane
open scoped ArithmeticFunction.sigma PowerSeries Real

namespace Papers.arxiv_2101_07309

private lemma neg_exp_neg_pi_sqrt_three_mem_ball :
    (-Real.exp (-Real.pi * Real.sqrt 3) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [← UpperHalfPlane.qParam_rhoFD, Metric.mem_ball, dist_zero_right]
  exact Function.Periodic.norm_qParam_lt_one one_pos UpperHalfPlane.rhoFD.im_pos

private lemma analyticAt_cuspFunction_E₄_qRho :
    AnalyticAt ℂ (cuspFunction 1 (⇑E₄)) (-Real.exp (-Real.pi * Real.sqrt 3)) :=
  analyticOnNhd_cuspFunction_E (by norm_num : 3 ≤ 4) _ neg_exp_neg_pi_sqrt_three_mem_ball

private lemma deriv_cuspFunction_E₄_qRho_ne_zero :
    deriv (cuspFunction 1 (⇑E₄)) (-Real.exp (-Real.pi * Real.sqrt 3)) ≠ 0 :=
  E₄_minimal_qZero_unique.2.2.1

private lemma cuspFunction_E₄_ball_data :
    ∃ R : ℝ,
      ‖(-Real.exp (-Real.pi * Real.sqrt 3) : ℂ)‖ < R ∧
      R ≤ 1 ∧
      AnalyticOnNhd ℂ (cuspFunction 1 (⇑E₄)) (Metric.ball 0 R) ∧
      cuspFunction 1 (⇑E₄) 0 ≠ 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R \ {(-Real.exp (-Real.pi * Real.sqrt 3) : ℂ)},
        cuspFunction 1 (⇑E₄) z ≠ 0) := by
  let q_ρ : ℂ := -Real.exp (-Real.pi * Real.sqrt 3)
  obtain ⟨R, hR_gt, hR_le, hR_sphere⟩ :=
    exists_ball_zero_cuspFunction_E_subset_sphere (by norm_num : 4 ≤ 4) (by decide)
  have hnorm_q :
      ‖Function.Periodic.qParam 1 (eisensteinMaxImZero (by norm_num : 4 ≤ 4) (by decide) : ℂ)‖ =
        ‖q_ρ‖ := by
    rw [eisensteinMaxImZero_four, UpperHalfPlane.qParam_rhoFD]
  have hqR : ‖q_ρ‖ < R := hnorm_q ▸ hR_gt
  have han : AnalyticOnNhd ℂ (cuspFunction 1 (⇑E₄)) (Metric.ball 0 R) :=
    (analyticOnNhd_cuspFunction_E (by norm_num : 3 ≤ 4)).mono (Metric.ball_subset_ball hR_le)
  have hg0 : cuspFunction 1 (⇑E₄) 0 ≠ 0 := by
    rw [cuspFunction_E_zero (by norm_num : 3 ≤ 4) (by decide)]
    exact one_ne_zero
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) R \ {q_ρ}, cuspFunction 1 (⇑E₄) z ≠ 0 := by
    rintro z ⟨hzR, hz_ne⟩ hz0
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hR_le hzR
    have hnorm := hR_sphere z hzR hz0
    have hz_eq := (norm_qParam_eisensteinMaxImZero_eq_iff_of_four_or_eight
      (by norm_num : 4 ≤ 4) (by decide) (Or.inl rfl) hz1 hz0).mp hnorm
    exact hz_ne hz_eq
  exact ⟨R, hqR, hR_le, han, hg0, hne⟩

/-! ### 1. Powers of $\mathrm{E}_4^{-1}$ -/

/-- For every $m \ge 1$, the formal power series
$\mathrm{E}_4(q)^{-m} = \sum_{n \ge 0} \beta_{4,m}(n)\,q^n$ has radius of convergence
$e^{-\pi\sqrt{3}}$ and converges to $(\mathrm{E}_4(q))^{-m}$ on the open disc
$|q| < e^{-\pi\sqrt{3}}$. -/
theorem prop1_beta4_power_radius_hasSum {m : ℕ} (hm : 1 ≤ m) :
    (eisensteinRecipSeries 4 ^ m).radius = ENNReal.ofReal (Real.exp (-Real.pi * Real.sqrt 3)) ∧
      ∀ {q : ℂ}, q ∈ Metric.ball (0 : ℂ) (Real.exp (-Real.pi * Real.sqrt 3)) →
        HasSum (fun n : ℕ ↦ beta4PowerCoeff m n * q ^ n)
          ((cuspFunction 1 (⇑E₄) q)⁻¹ ^ m) := by
  let q_ρ : ℂ := -Real.exp (-Real.pi * Real.sqrt 3)
  let r₀ : ℝ := Real.exp (-Real.pi * Real.sqrt 3)
  let g : ℂ → ℂ := cuspFunction 1 (⇑E₄)
  let G : ℂ⟦X⟧ := PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0
  obtain ⟨R, hqR, hR_le, han, hg0, hne⟩ := cuspFunction_E₄_ball_data
  have hnorm_qρ : ‖q_ρ‖ = r₀ := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hq_pos : 0 < ‖q_ρ‖ := by
    rw [hnorm_qρ]
    exact Real.exp_pos _
  have hG_eq : eisensteinRecipSeries 4 ^ m = (G⁻¹) ^ m := by
    rw [eisensteinRecipSeries_def, eisensteinQSeries_eq_taylorMk (by norm_num : 3 ≤ 4)]
  have hsp := Complex.tendsto_taylorCoeff_inv_pow_simpleZero hq_pos hqR han hg0
    cuspFunction_E₄_at_qRho deriv_cuspFunction_E₄_qRho_ne_zero hne hm
  have hr₀_pos : 0 < r₀ := Real.exp_pos _
  have hr₀_R : r₀ ≤ R := (hnorm_qρ ▸ hqR).le
  have hnonvan : ∀ z ∈ Metric.ball (0 : ℂ) r₀, g z ≠ 0 := fun z hz ↦ by
    have hz_ball1 : z ∈ Metric.ball (0 : ℂ) 1 :=
      Metric.ball_subset_ball (hr₀_R.trans hR_le) hz
    intro hz0
    have hge := E₄_minimal_qZero_unique.1 z hz_ball1 hz0
    have hlt : ‖z‖ < r₀ := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    exact hlt.not_ge hge
  have hbridge := (PowerSeries.inv_pow_taylor_bridge (hq_pos.trans hqR) han hg0 m).2
    hr₀_pos hr₀_R hnonvan
  refine ⟨?_, fun {q} hq ↦ ?_⟩
  · rw [hG_eq, hsp.1, hnorm_qρ]
  · simpa only [beta4PowerCoeff_def, hG_eq] using hbridge.2 hq

/-- For every $m \ge 1$, the Fourier coefficients $\beta_{4,m}(n)$ of $\mathrm{E}_4(q)^{-m}$ satisfy
$\lim_{n \to \infty} \beta_{4,m}(n) / \beta_{4,m}(n + 1) = q_\rho = -e^{-\pi\sqrt{3}}$. -/
theorem prop1_beta4_power_ratio {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ beta4PowerCoeff m n / beta4PowerCoeff m (n + 1)) atTop
      (𝓝 (-Real.exp (-Real.pi * Real.sqrt 3) : ℂ)) := by
  let q_ρ : ℂ := -Real.exp (-Real.pi * Real.sqrt 3)
  let g : ℂ → ℂ := cuspFunction 1 (⇑E₄)
  let G : ℂ⟦X⟧ := PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0
  obtain ⟨R, hqR, _, han, hg0, hne⟩ := cuspFunction_E₄_ball_data
  have hq_pos : 0 < ‖q_ρ‖ := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_pos _
  have hG_eq : eisensteinRecipSeries 4 ^ m = (G⁻¹) ^ m := by
    rw [eisensteinRecipSeries_def, eisensteinQSeries_eq_taylorMk (by norm_num : 3 ≤ 4)]
  have hsp := Complex.tendsto_taylorCoeff_inv_pow_simpleZero hq_pos hqR han hg0
    cuspFunction_E₄_at_qRho deriv_cuspFunction_E₄_qRho_ne_zero hne hm
  simpa only [beta4PowerCoeff_def, hG_eq] using hsp.2.2

/-! ### 2. Weight Identities and Principal Part -/

/-- Low-weight Eisenstein identities $E_8 = E_4^2$, $E_{10} = E_4 E_6$, and $E_{14} = E_4^2 E_6$,
both on $\mathbb{H}$ and as cusp functions on $\mathbb{C}$. -/
theorem remark_identities :
    ((⇑(E (by norm_num : 3 ≤ 8)) : ℍ → ℂ) = ⇑E₄ ^ 2 ∧
      (⇑(E (by norm_num : 3 ≤ 10)) : ℍ → ℂ) = ⇑E₄ * ⇑E₆ ∧
      (⇑(E (by norm_num : 3 ≤ 14)) : ℍ → ℂ) = ⇑E₄ ^ 2 * ⇑E₆) ∧
    (cuspFunction 1 (⇑(E (by norm_num : 3 ≤ 8))) = fun q ↦ cuspFunction 1 (⇑E₄) q ^ 2) ∧
    (cuspFunction 1 (⇑(E (by norm_num : 3 ≤ 10))) =
      fun q ↦ cuspFunction 1 (⇑E₄) q * cuspFunction 1 (⇑E₆) q) ∧
    (cuspFunction 1 (⇑(E (by norm_num : 3 ≤ 14))) =
      fun q ↦ cuspFunction 1 (⇑E₄) q ^ 2 * cuspFunction 1 (⇑E₆) q) :=
  ⟨⟨funext E_eight_eq_E₄_sq, funext E_ten_eq_E₄_mul_E₆, funext E_fourteen_eq_E₄_sq_mul_E₆⟩,
    funext cuspFunction_E_eight, funext cuspFunction_E_ten, funext cuspFunction_E_fourteen⟩

/-- Meromorphicity and exact order `-m` of `q ↦ (E_4(q))⁻¹ ^ m` at
`q_ρ = -e^{-π√3}` for every `m : ℕ`. -/
theorem meromorphicOrderAt_cuspFunction_E₄_inv_pow (m : ℕ) :
    MeromorphicAt (fun q : ℂ ↦ (cuspFunction 1 (⇑E₄) q)⁻¹ ^ m)
        (-Real.exp (-Real.pi * Real.sqrt 3)) ∧
      meromorphicOrderAt (fun q : ℂ ↦ (cuspFunction 1 (⇑E₄) q)⁻¹ ^ m)
        (-Real.exp (-Real.pi * Real.sqrt 3)) = -(m : ℤ) :=
  Complex.meromorphicOrderAt_inv_pow_eq_neg analyticAt_cuspFunction_E₄_qRho
    cuspFunction_E₄_at_qRho deriv_cuspFunction_E₄_qRho_ne_zero m

/-- For $m \ge 1$, the principal part $P$ of $\mathrm{E}_4(q)^{-m}$ at the pole
$q_\rho = -e^{-\pi\sqrt{3}}$ has degree $m$ and leading coefficient
$\lambda_{m,m} = \bigl(\mathrm{res}_{q_\rho}(\mathrm{E}_4^{-1})\bigr)^m$. -/
theorem remark_principal_part {m : ℕ} (hm : 1 ≤ m) :
    let q_ρ : ℂ := -Real.exp (-Real.pi * Real.sqrt 3)
    let hm_mero := (meromorphicOrderAt_cuspFunction_E₄_inv_pow m).1
    let P := TauCeti.meromorphicGerms.principalPart
      (TauCeti.meromorphicGerms.mk (fun q : ℂ ↦ (cuspFunction 1 (⇑E₄) q)⁻¹ ^ m) hm_mero)
    P.natDegree = m ∧
      P.coeff m =
        (TauCeti.Contour.residue (fun q : ℂ ↦ (cuspFunction 1 (⇑E₄) q)⁻¹) q_ρ) ^ m := by
  intro q_ρ hm_mero P
  have hord := (meromorphicOrderAt_cuspFunction_E₄_inv_pow m).2
  have hdeg := (Complex.natDegree_principalPart_eq_of_meromorphicOrderAt hm_mero hord hm).1
  have hcoeff := Complex.coeff_principalPart_inv_pow_eq_residue_pow
    analyticAt_cuspFunction_E₄_qRho cuspFunction_E₄_at_qRho deriv_cuspFunction_E₄_qRho_ne_zero hm
  exact ⟨hdeg, hcoeff⟩

/-- Residue of $\mathrm{E}_4(q)^{-1}$ at $q_\rho = -e^{-\pi\sqrt{3}}$ is
$\mathrm{res}_{q_\rho}(\mathrm{E}_4^{-1}) = -3 q_\rho / \mathrm{E}_6(q_\rho)$. -/
theorem remark_residue_E4_inv_qRho :
    TauCeti.Contour.residue (fun q : ℂ ↦ (cuspFunction 1 (⇑E₄) q)⁻¹)
        (-Real.exp (-Real.pi * Real.sqrt 3)) =
      -3 * (-Real.exp (-Real.pi * Real.sqrt 3) : ℂ) /
        cuspFunction 1 (⇑E₆) (-Real.exp (-Real.pi * Real.sqrt 3)) := by
  let q_ρ : ℂ := -Real.exp (-Real.pi * Real.sqrt 3)
  change TauCeti.Contour.residue (fun q : ℂ ↦ (cuspFunction 1 (⇑E₄) q)⁻¹) q_ρ =
    -3 * q_ρ / cuspFunction 1 (⇑E₆) q_ρ
  have hq_ne : q_ρ ≠ 0 := by
    dsimp [q_ρ]
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  have hd_ne : deriv (cuspFunction 1 (⇑E₄)) q_ρ ≠ 0 := deriv_cuspFunction_E₄_qRho_ne_zero
  have htheta : q_ρ * deriv (cuspFunction 1 (⇑E₄)) q_ρ = -cuspFunction 1 (⇑E₆) q_ρ / 3 := by
    rw [← thetaComplex_apply]
    exact thetaComplex_E₄_at_qRho
  rw [TauCeti.Contour.residue_inv_of_zero_deriv_ne_zero analyticAt_cuspFunction_E₄_qRho
    cuspFunction_E₄_at_qRho hd_ne]
  have hd_eq : deriv (cuspFunction 1 (⇑E₄)) q_ρ = -cuspFunction 1 (⇑E₆) q_ρ / (3 * q_ρ) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hq_ne)]
    linear_combination 3 * htheta
  rw [hd_eq, inv_div]
  ring

/-! ### 3. Theorem 3: Weight-$4$ Integrality, Sign Alternation, and Asymptotics -/

private lemma bernoulli_four : bernoulli 4 = -1 / 30 := by decide +kernel

private def b4 : ℕ → ℤ
  | 0 => 1
  | n + 1 => 240 * ∑ j ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ j * (ArithmeticFunction.sigma 3 (j + 1) : ℤ) * b4 (n - j)

private lemma b4_eq (n : ℕ) : (b4 n : ℝ) = (-1 : ℝ) ^ n * eisensteinRecipReal 4 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp [b4, eisensteinRecipReal_zero (by norm_num : 2 ≤ 4) (by decide)]
    · have hrec := eisensteinRecipReal_rec (by norm_num : 2 ≤ 4) (by decide) (Nat.succ_pos n)
      have hIcc : Finset.Icc 1 (n + 1) =
          (Finset.range (n + 1)).map ⟨(· + 1), Nat.succ_injective⟩ := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨a, ha, h⟩ ↦ by omega⟩
      rw [hrec, hIcc, Finset.sum_map, Finset.mul_sum]
      simp only [b4, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_pow, Int.cast_neg,
        Int.cast_one, Int.cast_natCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hsub : n + 1 - (j + 1) = n - j := by omega
      have hih := ih (n - j) (by omega)
      have hβ : eisensteinRecipReal 4 (n - j) = (-1 : ℝ) ^ (n - j) * (b4 (n - j) : ℝ) := by
        rw [hih, ← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _), one_mul]
      have hsign : -((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n - j)) = (-1 : ℝ) ^ j := by
        have h1 : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n - j) = (-1 : ℝ) ^ (2 * (n - j) + j + 1) := by
          rw [← pow_add]
          congr 1
          omega
        rw [h1, pow_add, pow_add, pow_mul]
        norm_num
      simp only [Function.Embedding.coeFn_mk, hsub, bernoulli_four, Rat.cast_div, Rat.cast_neg,
        Rat.cast_one, Rat.cast_ofNat]
      rw [hβ]
      have hB : (2 * ((4 : ℕ) : ℝ) / ((-1 : ℝ) / 30) : ℝ) = -240 := by norm_num
      rw [hB]
      change (240 : ℝ) * ((-1 : ℝ) ^ j * (ArithmeticFunction.sigma 3 (j + 1) : ℝ) *
          (b4 (n - j) : ℝ)) =
        (-1 : ℝ) ^ (n + 1) * (-240 * (ArithmeticFunction.sigma 3 (j + 1) : ℝ) *
          ((-1 : ℝ) ^ (n - j) * (b4 (n - j) : ℝ)))
      calc
        (240 : ℝ) * ((-1 : ℝ) ^ j * (ArithmeticFunction.sigma 3 (j + 1) : ℝ) * (b4 (n - j) : ℝ))
          = (240 : ℝ) * (-((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n - j))) *
              (ArithmeticFunction.sigma 3 (j + 1) : ℝ) * (b4 (n - j) : ℝ) := by
            rw [hsign]; ring
        _ = (-1 : ℝ) ^ (n + 1) * (-240 * (ArithmeticFunction.sigma 3 (j + 1) : ℝ) *
              ((-1 : ℝ) ^ (n - j) * (b4 (n - j) : ℝ))) := by ring

private lemma sigma_three_le_pow_four (j : ℕ) : ArithmeticFunction.sigma 3 j ≤ j ^ 4 := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
    rw [ArithmeticFunction.sigma_apply]
    have hle : ∑ d ∈ j.divisors, d ^ 3 ≤ ∑ _d ∈ j.divisors, j ^ 3 :=
      Finset.sum_le_sum fun d hd ↦
        Nat.pow_le_pow_left (Nat.le_of_dvd hjpos (Nat.dvd_of_mem_divisors hd)) 3
    have hsub : j.divisors ⊆ Finset.Icc 1 j := fun d hd ↦ Finset.mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hjpos (Nat.dvd_of_mem_divisors hd)⟩
    have hcard : j.divisors.card ≤ j := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
    calc
      ∑ d ∈ j.divisors, d ^ 3 ≤ j.divisors.card * j ^ 3 := by simpa using hle
      _ ≤ j * j ^ 3 := Nat.mul_le_mul_right (j ^ 3) hcard
      _ = j ^ 4 := by ring

private lemma succ_two_pow_four_le (t : ℕ) : (t + 2) ^ 4 ≤ 16 * 10 ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    have hstep : (t + 3) ^ 4 ≤ 10 * (t + 2) ^ 4 := by
      have hid :
          (t + 3) ^ 4 + (9 * t ^ 4 + 68 * t ^ 3 + 186 * t ^ 2 + 212 * t + 79) =
            10 * (t + 2) ^ 4 := by
        ring
      omega
    calc
      (t + 1 + 2) ^ 4 = (t + 3) ^ 4 := by ring
      _ ≤ 10 * (t + 2) ^ 4 := hstep
      _ ≤ 10 * (16 * 10 ^ t) := Nat.mul_le_mul_left 10 ih
      _ = 16 * 10 ^ (t + 1) := by ring

private lemma b4_growth (n : ℕ) : 1 ≤ b4 n ∧ (1 ≤ n → 200 * b4 (n - 1) ≤ b4 n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp [b4]
    · rcases n with _ | m
      · refine ⟨?_, fun _ ↦ ?_⟩ <;> norm_num [b4, ArithmeticFunction.sigma_one]
      · set n := m + 1
        have hdecay : ∀ j ≤ n, (200 : ℤ) ^ j * b4 (n - j) ≤ b4 n := by
          intro j hj
          induction j with
          | zero => simp
          | succ j ihj =>
            have hstep := (ih (n - j) (by omega)).2 (by omega)
            have hmul : 200 ^ j * (200 * b4 (n - j - 1)) ≤ 200 ^ j * b4 (n - j) :=
              Int.mul_le_mul_of_nonneg_left hstep (by positivity)
            have hid : n - (j + 1) = n - j - 1 := by omega
            have hpow : (200 : ℤ) ^ (j + 1) * b4 (n - (j + 1)) =
                200 ^ j * (200 * b4 (n - j - 1)) := by
              rw [hid, pow_succ]
              ring
            rw [hpow]
            exact hmul.trans (ihj (by omega))
        have hsplit :
            ∑ j ∈ Finset.range (n + 1),
                (-1 : ℤ) ^ j * (ArithmeticFunction.sigma 3 (j + 1) : ℤ) * b4 (n - j) =
              b4 n + ∑ j ∈ Finset.range n,
                (-1 : ℤ) ^ (j + 1) * (ArithmeticFunction.sigma 3 (j + 2) : ℤ) *
                  b4 (n - (j + 1)) := by
          rw [Finset.sum_range_succ']
          simp only [pow_zero, one_mul, Nat.sub_zero, zero_add, ArithmeticFunction.sigma_one,
            Nat.cast_one, mul_one, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show 1 + (j + 1) = j + 2 by omega]
        let tailQ : ℚ := ∑ j ∈ Finset.range n,
          (-1 : ℚ) ^ (j + 1) * (ArithmeticFunction.sigma 3 (j + 2) : ℚ) *
            (b4 (n - (j + 1)) : ℚ)
        have hbn_nn : (0 : ℚ) ≤ (b4 n : ℚ) := by
          have h1 := (ih n (by omega)).1
          exact_mod_cast (by omega : (0 : ℤ) ≤ b4 n)
        have hterm_bound : ∀ j ∈ Finset.range n,
            -(2 / 25 : ℚ) * (1 / 20 : ℚ) ^ j * (b4 n : ℚ) ≤
              (-1 : ℚ) ^ (j + 1) * (ArithmeticFunction.sigma 3 (j + 2) : ℚ) *
                (b4 (n - (j + 1)) : ℚ) := fun j hj ↦ by
          have hj_lt : j < n := Finset.mem_range.mp hj
          have hb_nn : (0 : ℚ) ≤ (b4 (n - (j + 1)) : ℚ) := by
            have h1 := (ih (n - (j + 1)) (by omega)).1
            exact_mod_cast (by omega : (0 : ℤ) ≤ b4 (n - (j + 1)))
          have hsig : (ArithmeticFunction.sigma 3 (j + 2) : ℚ) ≤ 16 * 10 ^ j := by
            exact_mod_cast (sigma_three_le_pow_four (j + 2)).trans (succ_two_pow_four_le j)
          have hb_le : (b4 (n - (j + 1)) : ℚ) ≤ (b4 n : ℚ) / 200 ^ (j + 1) := by
            rw [le_div_iff₀ (by positivity)]
            have hdQ : (200 : ℚ) ^ (j + 1) * (b4 (n - (j + 1)) : ℚ) ≤ (b4 n : ℚ) := by
              exact_mod_cast hdecay (j + 1) (by omega)
            linarith
          have hprod : (ArithmeticFunction.sigma 3 (j + 2) : ℚ) * (b4 (n - (j + 1)) : ℚ) ≤
              (2 / 25 : ℚ) * (1 / 20 : ℚ) ^ j * (b4 n : ℚ) := by
            calc
              (ArithmeticFunction.sigma 3 (j + 2) : ℚ) * (b4 (n - (j + 1)) : ℚ)
                ≤ (16 * 10 ^ j : ℚ) * ((b4 n : ℚ) / 200 ^ (j + 1)) :=
                    mul_le_mul hsig hb_le hb_nn (by positivity)
              _ = (2 / 25 : ℚ) * (1 / 20 : ℚ) ^ j * (b4 n : ℚ) := by
                    rw [show (200 : ℚ) ^ (j + 1) = 200 * (20 * 10) ^ j by
                        rw [pow_succ']; norm_num,
                      mul_pow, one_div_pow]
                    field_simp
                    ring
          have hneg : -((ArithmeticFunction.sigma 3 (j + 2) : ℚ) * (b4 (n - (j + 1)) : ℚ)) ≤
              (-1 : ℚ) ^ (j + 1) * (ArithmeticFunction.sigma 3 (j + 2) : ℚ) *
                (b4 (n - (j + 1)) : ℚ) := by
            rcases Nat.even_or_odd (j + 1) with he | ho
            · rw [he.neg_one_pow, one_mul]
              nlinarith [mul_nonneg (show (0 : ℚ) ≤ (ArithmeticFunction.sigma 3 (j + 2) : ℚ)
                by positivity) hb_nn]
            · rw [ho.neg_one_pow, neg_one_mul]
              linarith
          linarith
        have hgeom_sum : ∑ j ∈ Finset.range n, (1 / 20 : ℚ) ^ j ≤ 20 / 19 := by
          have hmul : (∑ j ∈ Finset.range n, (1 / 20 : ℚ) ^ j) * (1 - 1 / 20) =
              1 - (1 / 20 : ℚ) ^ n := by
            rw [Finset.sum_mul]
            have hid : ∀ j, (1 / 20 : ℚ) ^ j * (1 - 1 / 20) =
                (1 / 20 : ℚ) ^ j - (1 / 20 : ℚ) ^ (j + 1) := fun j ↦ by
              rw [pow_succ]
              ring
            simp_rw [hid]
            simpa only [pow_zero] using Finset.sum_range_sub' (fun j ↦ (1 / 20 : ℚ) ^ j) n
          have hle1 : (∑ j ∈ Finset.range n, (1 / 20 : ℚ) ^ j) * (19 / 20) ≤ 1 := by
            have hpow_nn : (0 : ℚ) ≤ (1 / 20 : ℚ) ^ n := by positivity
            linarith
          linarith
        have htail_ge : -(8 / 95 : ℚ) * (b4 n : ℚ) ≤ tailQ := by
          have h1 := Finset.sum_le_sum hterm_bound
          have h2 : ∑ j ∈ Finset.range n, -(2 / 25 : ℚ) * (1 / 20 : ℚ) ^ j * (b4 n : ℚ) =
              -(2 / 25 : ℚ) * (∑ j ∈ Finset.range n, (1 / 20 : ℚ) ^ j) * (b4 n : ℚ) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
          rw [h2] at h1
          have h3 : -(8 / 95 : ℚ) * (b4 n : ℚ) ≤
              -(2 / 25 : ℚ) * (∑ j ∈ Finset.range n, (1 / 20 : ℚ) ^ j) * (b4 n : ℚ) := by
            nlinarith [hgeom_sum, hbn_nn]
          exact h3.trans h1
        have hb4_succ_ge : (200 : ℚ) * (b4 n : ℚ) ≤ (b4 (n + 1) : ℚ) := by
          have hb_eqQ : (b4 (n + 1) : ℚ) = 240 * ((b4 n : ℚ) + tailQ) := by
            have hz := congrArg (Int.cast (R := ℚ)) (show b4 (n + 1) =
              240 * (b4 n + ∑ j ∈ Finset.range n,
                (-1 : ℤ) ^ (j + 1) * (ArithmeticFunction.sigma 3 (j + 2) : ℤ) *
                  b4 (n - (j + 1))) by rw [b4, hsplit])
            dsimp [tailQ]
            push_cast at hz ⊢
            exact hz
          rw [hb_eqQ]
          linarith [htail_ge]
        have hstepZ : 200 * b4 n ≤ b4 (n + 1) := by exact_mod_cast hb4_succ_ge
        have h1Z : 1 ≤ b4 (n + 1) := by
          have := (ih n (by omega)).1
          omega
        exact ⟨h1Z, fun _ ↦ by simpa only [Nat.add_sub_cancel] using hstepZ⟩

/-- Integrality and strict sign alternation of $\beta_4(n)$: for every $n \ge 1$,
$(-1)^n \beta_4(n) = 240\,m$ for some positive integer $m \ge 1$. -/
theorem th3_beta4_integrality {n : ℕ} (hn : 1 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ (-1 : ℝ) ^ n * eisensteinRecipReal 4 n = 240 * (m : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let m₀ : ℤ := ∑ j ∈ Finset.range (k + 1),
    (-1 : ℤ) ^ j * (ArithmeticFunction.sigma 3 (j + 1) : ℤ) * b4 (k - j)
  have hb_mul : b4 (k + 1) = 240 * m₀ := by rw [b4]
  have hb_pos : 1 ≤ b4 (k + 1) := (b4_growth (k + 1)).1
  have hm₀_pos : 1 ≤ m₀ := by nlinarith
  refine ⟨m₀.toNat, by omega, ?_⟩
  rw [← b4_eq (k + 1), hb_mul]
  have hm_cast : (m₀.toNat : ℝ) = (m₀ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m₀)
  rw [hm_cast]
  push_cast
  ring

/-- Nonvanishing of weight-$4$ reciprocal Eisenstein coefficients: $\beta_4(n) \neq 0$ for all
$n \in \mathbb{N}$. -/
theorem th3_beta4_ne_zero (n : ℕ) : eisensteinRecipReal 4 n ≠ 0 := by
  rcases n with _ | n
  · rw [eisensteinRecipReal_zero (by norm_num : 2 ≤ 4) (by decide)]
    exact one_ne_zero
  · obtain ⟨m, hm, heq⟩ := th3_beta4_integrality (Nat.succ_pos n)
    intro h0
    rw [h0, mul_zero] at heq
    have hm_pos : (0 : ℝ) < 240 * (m : ℝ) := by positivity
    linarith

/-- Weight-$4$ asymptotic expansion: $\Theta(\mathrm{E}_4)(q_\rho) = -\mathrm{E}_6(q_\rho)/3 \neq 0$
and $\beta_4(n) / \bigl(-\Theta(\mathrm{E}_4)(q_\rho)^{-1}\, q_\rho^{-n}\bigr) \to 1$ as
$n \to \infty$. -/
theorem th3_beta4_asymptotics :
    thetaComplex (cuspFunction 1 (⇑E₄)) (-Real.exp (-Real.pi * Real.sqrt 3)) =
        -cuspFunction 1 (⇑E₆) (-Real.exp (-Real.pi * Real.sqrt 3)) / 3 ∧
      thetaComplex (cuspFunction 1 (⇑E₄)) (-Real.exp (-Real.pi * Real.sqrt 3)) ≠ 0 ∧
      Tendsto (fun n : ℕ ↦
          eisensteinRecipCoeff 4 n /
            (-(thetaComplex (cuspFunction 1 (⇑E₄))
                (-Real.exp (-Real.pi * Real.sqrt 3)))⁻¹ *
              (-Real.exp (-Real.pi * Real.sqrt 3) : ℂ) ^ (-(n : ℤ))))
        atTop (𝓝 1) := by
  let q_ρ : ℂ := -Real.exp (-Real.pi * Real.sqrt 3)
  let f : ℂ → ℂ := fun q ↦ (cuspFunction 1 (⇑E₄) q)⁻¹
  obtain ⟨R, hqR, _, han, hg0, hne⟩ := cuspFunction_E₄_ball_data
  have hq_ne : q_ρ ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  have hq_pos : 0 < ‖q_ρ‖ := norm_pos_iff.mpr hq_ne
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 R \ {q_ρ}) := fun z hz ↦
    ((han z hz.1).inv (hne z hz)).differentiableAt.differentiableWithinAt
  have hmero := meromorphicOrderAt_cuspFunction_E₄_inv_pow 1
  have hmero1 : MeromorphicAt f q_ρ := by simpa only [pow_one] using hmero.1
  have hord1 : meromorphicOrderAt f q_ρ = -1 := by simpa [f, q_ρ] using hmero.2
  have hsp := Complex.tendsto_taylorCoeff_simplePole hq_pos hqR hf_diff hmero1 hord1
  have htheta_ne : thetaComplex (cuspFunction 1 (⇑E₄)) q_ρ ≠ 0 := by
    have h := (thetaComplex_cuspFunction_E_qParam_eisensteinMaxImZero_ne_zero_iff
      (by norm_num : 4 ≤ 4) (by decide)).mpr (by norm_num)
    rwa [eisensteinMaxImZero_four, UpperHalfPlane.qParam_rhoFD] at h
  have hF_eq :
      (PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) =
        eisensteinRecipSeries 4 := by
    have hpow := eisensteinRecipSeries_pow_eq_taylorMk (by norm_num : 3 ≤ 4) (by decide) 1
    simpa only [pow_one] using hpow.symm
  have hres_eq : TauCeti.Contour.residue f q_ρ =
      q_ρ / thetaComplex (cuspFunction 1 (⇑E₄)) q_ρ := by
    change TauCeti.Contour.residue (fun q : ℂ ↦ (cuspFunction 1 (⇑E₄) q)⁻¹) q_ρ =
      q_ρ / thetaComplex (cuspFunction 1 (⇑E₄)) q_ρ
    rw [remark_residue_E4_inv_qRho, thetaComplex_E₄_at_qRho]
    have hE6_ne : cuspFunction 1 (⇑E₆) q_ρ ≠ 0 := cuspFunction_E₆_qRho_ne_zero
    change -3 * q_ρ / cuspFunction 1 (⇑E₆) q_ρ = q_ρ / (-cuspFunction 1 (⇑E₆) q_ρ / 3)
    field_simp [hE6_ne]
  refine ⟨thetaComplex_E₄_at_qRho, htheta_ne, hsp.2.congr fun n ↦ ?_⟩
  rw [hF_eq, ← eisensteinRecipCoeff_def, hres_eq]
  change eisensteinRecipCoeff 4 n /
      (-(q_ρ / thetaComplex (cuspFunction 1 (⇑E₄)) q_ρ) * q_ρ ^ (-((n : ℤ) + 1))) =
    eisensteinRecipCoeff 4 n /
      (-(thetaComplex (cuspFunction 1 (⇑E₄)) q_ρ)⁻¹ * q_ρ ^ (-(n : ℤ)))
  have hpow : q_ρ ^ (-((n : ℤ) + 1)) = q_ρ⁻¹ * q_ρ ^ (-(n : ℤ)) := by
    rw [show -((n : ℤ) + 1) = -1 + -(n : ℤ) by ring, zpow_add₀ hq_ne, zpow_neg_one]
  have hden : -(q_ρ / thetaComplex (cuspFunction 1 (⇑E₄)) q_ρ) *
        (q_ρ⁻¹ * q_ρ ^ (-(n : ℤ))) =
      -(thetaComplex (cuspFunction 1 (⇑E₄)) q_ρ)⁻¹ * q_ρ ^ (-(n : ℤ)) := by
    field_simp [hq_ne, htheta_ne]
  rw [hpow, hden]

/-! ### 4. Maximal-Imaginary-Part Zeros and Kohnen's Angle Bound -/

/-- Characterization of the maximal-imaginary-part zero `eisensteinMaxImZero` of $E_k$ in
`ModularGroup.stdFd` for all even $k \ge 4$: $z_4 = z_8 = \rho + 1$ (`UpperHalfPlane.rhoFD`),
$z_k = i$ for $k \equiv 2 \pmod 4$, $z_k \in \mathrm{stdFdArc} \setminus \{i, \rho + 1\}$ for
$k \ge 12$ with $4 \mid k$, every zero of $E_k$ in `ModularGroup.stdFd` lies on
`ModularGroup.stdFdArc`, and $z_k$ is simple if and only if $k \neq 8$. -/
theorem prop3_eisenstein_max_im_zeros {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) :
    (k = 4 → eisensteinMaxImZero hk hk2 = UpperHalfPlane.rhoFD) ∧
      (k = 8 → eisensteinMaxImZero hk hk2 = UpperHalfPlane.rhoFD) ∧
      (k % 4 = 2 → eisensteinMaxImZero hk hk2 = UpperHalfPlane.I) ∧
      (12 ≤ k → k % 4 = 0 →
        eisensteinMaxImZero hk hk2 ∈
          ModularGroup.stdFdArc \ {UpperHalfPlane.I, UpperHalfPlane.rhoFD}) ∧
      (∀ w ∈ ModularGroup.stdFd, E (by omega : 3 ≤ k) w = 0 → w ∈ ModularGroup.stdFdArc) ∧
      (TauCeti.orderOfVanishingAt (⇑(E (by omega : 3 ≤ k))) (eisensteinMaxImZero hk hk2) = 1 ↔
        k ≠ 8) :=
  ⟨by rintro rfl; exact eisensteinMaxImZero_four,
    by rintro rfl; exact eisensteinMaxImZero_eight,
    eisensteinMaxImZero_eq_I hk hk2,
    fun hk12 hk4 ↦ eisensteinMaxImZero_mem_stdFdArc_sdiff hk12 hk2 hk4,
    fun _ hw hw0 ↦ E_zero_mem_stdFdArc hk hk2 hw hw0,
    orderOfVanishingAt_eisensteinMaxImZero_eq_one_iff hk hk2⟩

/-- Kohnen's angle bound: for $k \ge 12$ with $k \equiv 0 \pmod 4$ written as $k = 12 N + s$
with $s \in \{0, 4, 8\}$, the maximal-height zero of $E_k$ satisfies
$z_k = e^{\frac{1}{2}\pi i \varphi}$ for some $\varphi \in \bigl(\frac{N - 1}{N}, 1\bigr)$. -/
theorem cor2_kohnen_angle {k N s : ℕ} (hk : 12 ≤ k) (hk4 : k % 4 = 0)
    (hs : s ∈ ({0, 4, 8} : Finset ℕ)) (hdecomp : k = 12 * N + s) :
    ∃ φ : ℝ, (((N : ℝ) - 1) / (N : ℝ) < φ ∧ φ < 1) ∧
      (eisensteinMaxImZero (by omega : 4 ≤ k) ⟨k / 2, by omega⟩ : ℂ) =
        Complex.exp (Real.pi / 2 * Complex.I * (φ : ℂ)) := by
  have hN : N = k / 12 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    omega
  have hk2 : Even k := ⟨k / 2, by omega⟩
  obtain ⟨φ, hlo, hhi, hexp⟩ := kohnen_eisensteinMaxImZero_angle hk hk2 hk4
  exact ⟨φ, ⟨hN ▸ hlo, hhi⟩, hexp⟩

end Papers.arxiv_2101_07309

end
