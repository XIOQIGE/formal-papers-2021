module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Xinyue Pei, Yingyang Chen, Miaowen Wen, Hua Yu, Erdal Panayirci, H. Vincent Poor,
"Next-Generation Multiple Access Based on NOMA with Power Level Modulation",
arXiv:2107.12668 (v1), https://arxiv.org/abs/2107.12668.
Original paper copyright (c) 2021 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2107_12668.PairwiseError
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Union-Bound and Near-User Rayleigh Fading BER Analysis for PS-NOMA

This module formalizes the union-bound bit error ratio (BER) and symbol error ratio (SER)
expressions and the second-stage successive interference cancellation (SIC) $M_A$-PAM Rayleigh
fading BER analysis of Section III-B.1–2 (Equations (30)–(31) and (35)–(44)) of X. Pei, Y. Chen,
M. Wen, H. Yu, E. Panayirci, and H. V. Poor, *"Next-Generation Multiple Access Based on NOMA with
Power Level Modulation"*, `arXiv:2107.12668v1`, under standard Lean axioms.

Building on `Papers.arxiv_2107_12668.PairwiseError` and `ProbabilityTheory.gaussianQ`, we
define the near-user interference-averaged Rayleigh PEP `avgPairwisePep`, the far-user union-bound
BER $P_B$ (`approxBerB`), and the near-user first-stage joint-detection SER $P_A^{s_B}$
(`approxSerAB`). For the second stage of SIC at $U_A$, we establish the exponential pushforward
law of the instantaneous receive SNR $\gamma_A$, derive the Rayleigh-averaged $M_A$-PAM factors
$\mathcal{G}(i)$ and $\mathcal{Q}(i)$ both directly and via Fubini interchange of Craig's
integral, prove the PDF-level and channel-measure-level $M_A$-PAM bit error expectations, define
the overall near-user BER $P_A$ (`approxBerA`), and prove that equal-amplitude power allocation
across $N = 2$ power levels strictly minimizes the average second-stage $2$-PAM Rayleigh BER at
$U_A$ (`avg_levelPamBerA_two_const_lt_of_ne`).

## Main declarations

* `Papers.arxiv_2107_12668.avgPairwisePep`, `Papers.arxiv_2107_12668.approxBerB`,
  `Papers.arxiv_2107_12668.approxSerAB`, `Papers.arxiv_2107_12668.approxBerB_const_one`:
  interference-averaged Rayleigh PEP, far-user union-bound BER $P_B$, and near-user first-stage
  SER $P_A^{s_B}$.
* `Papers.arxiv_2107_12668.nearUserSnr`,
  `Papers.arxiv_2107_12668.alphaA_two_one_sq_eq_neg`,
  `Papers.arxiv_2107_12668.alphaA_two_one_sq_ne_norm_sq`,
  `Papers.arxiv_2107_12668.map_nearUserSnr_complexGaussian1D`,
  `Papers.arxiv_2107_12668.nearUserSnrPDF`,
  `Papers.arxiv_2107_12668.nearUserSnrPDF_eq_rayleighChannelSqPDF`:
  instantaneous near-user SNR $\gamma_A$, its `expMeasure` pushforward law under
  `complexGaussian1D 0 βA`, its exponential PDF $p_{\gamma_A}$, and disproof of the
  un-absoluted square $\alpha_A(l)^2$.
* `Papers.arxiv_2107_12668.pamRayleighFactorG`,
  `Papers.arxiv_2107_12668.pamRayleighFactorQ`,
  `Papers.arxiv_2107_12668.integral_gaussianQ_nearUserSnrPDF`,
  `Papers.arxiv_2107_12668.double_integral_craig_nearUserSnrPDF_eq_pamRayleighFactorQ`:
  Rayleigh PAM factors $\mathcal{G}(i)$ and $\mathcal{Q}(i)$, single-integral Laplace evaluation,
  and double-integral evaluation via Craig's representation.
* `Papers.arxiv_2107_12668.pamBitTermCount`, `Papers.arxiv_2107_12668.pamBitWeight`,
  `Papers.arxiv_2107_12668.pamBitWeightLiteral`,
  `Papers.arxiv_2107_12668.condPamBitBerA`, `Papers.arxiv_2107_12668.condPamBitBerALiteral`,
  `Papers.arxiv_2107_12668.condPamBitBerALiteral_eight_two_ne`,
  `Papers.arxiv_2107_12668.condPamBitBerALiteral_denom_four_two_two_zero_ne`,
  `Papers.arxiv_2107_12668.rayleighPamBitBerA`,
  `Papers.arxiv_2107_12668.integral_condPamBitBerA_nearUserSnrPDF`,
  `Papers.arxiv_2107_12668.integral_condPamBitBerA_complexGaussian1D`,
  `Papers.arxiv_2107_12668.levelPamBerA`, `Papers.arxiv_2107_12668.approxBerA`:
  Gray-code $M_A$-PAM bit weights (repaired to Cho–Yoon [29]), literal-vs-repaired agreements for
  $M_A \in \{2, 4\}$ and $M_A = 8$ / $M \ne M_A$ counterexamples, Rayleigh-averaged bit error
  probabilities, per-level BER $P_{\mathrm{bit}}^A(l)$, and overall near-user BER $P_A$.
* `Papers.arxiv_2107_12668.avg_levelPamBerA_two_const_lt_of_ne`,
  `Papers.arxiv_2107_12668.avg_levelPamBerA_two_const_le`:
  strict optimality of equal-power allocation across $N = 2$ power levels for the average
  second-stage $2$-PAM Rayleigh BER at $U_A$.

## Source correspondence

* Section III-B.1, Equation (30) and Section III-B.2, Equations (31) and (35)
  (`xypei_noma_sm_jsac.tex`, lines 405–410, 446–454, 470–473):
  `avgPairwisePep`, `approxBerB`, `approxSerAB`, `approxBerB_const_one`, `approxBerA`.
* Section III-B.2, Equations (36)–(44) (`xypei_noma_sm_jsac.tex`, lines 474–514):
  `nearUserSnr`, `map_nearUserSnr_complexGaussian1D`, `nearUserSnrPDF`,
  `pamRayleighFactorG`, `pamRayleighFactorQ`, `integral_gaussianQ_nearUserSnrPDF`,
  `double_integral_craig_nearUserSnrPDF_eq_pamRayleighFactorQ`, `pamBitTermCount`,
  `pamBitWeight`, `pamBitWeightLiteral`, `condPamBitBerA`, `condPamBitBerALiteral`,
  `condPamBitBerALiteral_eight_two_ne`, `condPamBitBerA_eq_craig_sum`, `rayleighPamBitBerA`,
  `integral_condPamBitBerA_nearUserSnrPDF`,
  `integral_condPamBitBerA_complexGaussian1D`, `levelPamBerA`.
* Section III-C, Corollary 1 prose discussion on near-user equal-amplitude power allocation
  (`xypei_noma_sm_jsac.tex`, lines 582–592):
  `avg_levelPamBerA_two_const_lt_of_ne`, `avg_levelPamBerA_two_const_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_12668

open MeasureTheory ProbabilityTheory Filter Set Complex TauCeti InformationTheory
open scoped BigOperators ComplexOrder Topology NNReal ENNReal

/-! ### Union-Bound BER and First-Stage SER -/

/-- The Rayleigh-fading pairwise error probability
$\Pr(\mathcal{S}_B^R(i) \to \mathcal{S}_B^R(j))$ averaged uniformly over all $M_A$ equally likely
near-user symbols $k_A \in \mathrm{Fin}\,M_A$ at the transmitted power level
$i.1 \in \mathrm{Fin}\,N$. -/
def avgPairwisePep {N M_A M_B : ℕ} (pA : Fin N → ℝ) (β N0 : ℝ)
    (i j : Fin N × Fin M_B) : ℝ :=
  (M_A : ℝ)⁻¹ * ∑ kA : Fin M_A,
    rayleighPep β
      (equivalentNoiseVar N0 (nearUserComponent pA kA i.1) (jointSymbolDiffB pA i.1 i.2 j.1 j.2))

/-- Unfolding formula for `avgPairwisePep`. -/
theorem avgPairwisePep_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (β N0 : ℝ)
    (i j : Fin N × Fin M_B) :
    avgPairwisePep (M_A := M_A) pA β N0 i j =
      (M_A : ℝ)⁻¹ * ∑ kA : Fin M_A,
        rayleighPep β (equivalentNoiseVar N0 (nearUserComponent pA kA i.1)
          (jointSymbolDiffB pA i.1 i.2 j.1 j.2)) := (rfl)

/-- The union-bound approximate bit error ratio $P_B$ for joint detection of $s_B$ and the power
level at the far user $U_B$, parameterized by the pairwise bit-error count matrix
$P_{ij,B}^{\mathrm{bit}}$ (`bitDist`). -/
def approxBerB {N M_A M_B : ℕ} (pA : Fin N → ℝ) (βB N0 : ℝ)
    (bitDist : (Fin N × Fin M_B) → (Fin N × Fin M_B) → ℝ) : ℝ :=
  ((N : ℝ) * (M_B : ℝ) * Real.logb 2 ((N : ℝ) * (M_B : ℝ)))⁻¹ *
    ∑ i : Fin N × Fin M_B, ∑ j ∈ Finset.univ.erase i,
      avgPairwisePep (M_A := M_A) pA βB N0 i j * bitDist i j

/-- Unfolding formula for `approxBerB`. -/
theorem approxBerB_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (βB N0 : ℝ)
    (bitDist : (Fin N × Fin M_B) → (Fin N × Fin M_B) → ℝ) :
    approxBerB (M_A := M_A) pA βB N0 bitDist =
      ((N : ℝ) * (M_B : ℝ) * Real.logb 2 ((N : ℝ) * (M_B : ℝ)))⁻¹ *
        ∑ i : Fin N × Fin M_B, ∑ j ∈ Finset.univ.erase i,
          avgPairwisePep (M_A := M_A) pA βB N0 i j * bitDist i j := (rfl)

/-- The union-bound approximate symbol error ratio $P_A^{s_B}$ for first-stage joint detection of
$s_B$ and the power level at the near user $U_A$. -/
def approxSerAB {N M_A M_B : ℕ} (pA : Fin N → ℝ) (βA N0 : ℝ) : ℝ :=
  ((N : ℝ) * (M_B : ℝ))⁻¹ *
    ∑ i : Fin N × Fin M_B, ∑ j ∈ Finset.univ.erase i,
      avgPairwisePep (M_A := M_A) pA βA N0 i j

/-- Unfolding formula for `approxSerAB`. -/
theorem approxSerAB_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (βA N0 : ℝ) :
    approxSerAB (M_A := M_A) (M_B := M_B) pA βA N0 =
      ((N : ℝ) * (M_B : ℝ))⁻¹ *
        ∑ i : Fin N × Fin M_B, ∑ j ∈ Finset.univ.erase i,
          avgPairwisePep (M_A := M_A) pA βA N0 i j := (rfl)

/-- When the pairwise bit-distance weight is identically $1$, `approxBerB` equals `approxSerAB`
divided by $\log_2(N M_B)$. -/
theorem approxBerB_const_one {N M_A M_B : ℕ} (pA : Fin N → ℝ) (β N0 : ℝ) :
    approxBerB (M_A := M_A) (M_B := M_B) pA β N0 (fun _ _ ↦ 1) =
      (Real.logb 2 ((N : ℝ) * (M_B : ℝ)))⁻¹ *
        approxSerAB (M_A := M_A) (M_B := M_B) pA β N0 := by
  rw [approxBerB_def, approxSerAB_def]; simp only [mul_one, mul_inv_rev]; ring

/-! ### Instantaneous Near-User SNR and Rayleigh-Averaged PAM Factors -/

/-- The instantaneous receive signal-to-noise ratio
$\gamma_A = |\alpha_A(l)|^2 |h_A|^2 / N_0$ at the near user $U_A$ for power level $l$ after
successful successive interference cancellation of $s_B$. -/
def nearUserSnr {N : ℕ} (pA : Fin N → ℝ) (N0 : ℝ) (l : Fin N) (hA : ℂ) : ℝ :=
  ‖alphaA pA l‖ ^ 2 * ‖hA‖ ^ 2 / N0

/-- Unfolding formula for `nearUserSnr`. -/
theorem nearUserSnr_def {N : ℕ} (pA : Fin N → ℝ) (N0 : ℝ) (l : Fin N) (hA : ℂ) :
    nearUserSnr pA N0 l hA = ‖alphaA pA l‖ ^ 2 * ‖hA‖ ^ 2 / N0 := (rfl)

/-- For $p_A(l) \ge 0$, the instantaneous near-user SNR simplifies to
$\gamma_A = p_A(l)|h_A|^2 / N_0$. -/
theorem nearUserSnr_eq_of_nonneg {N : ℕ} {pA : Fin N → ℝ} {l : Fin N}
    (hp : 0 ≤ pA l) (N0 : ℝ) (hA : ℂ) :
    nearUserSnr pA N0 l hA = pA l * ‖hA‖ ^ 2 / N0 := by
  rw [nearUserSnr_def, norm_sq_alphaA hp]

/-- For $N = 2$ at the second power level $l = 1$ ($\theta_1 = \pi / 2$) with $p_A(1) \ge 0$,
squaring $\alpha_A(1)$ without absolute value gives $\alpha_A(1)^2 = -p_A(1) \le 0$. -/
theorem alphaA_two_one_sq_eq_neg {pA : Fin 2 → ℝ} (hp : 0 ≤ pA 1) :
    alphaA pA 1 ^ 2 = -((pA 1 : ℝ) : ℂ) := by
  rw [alphaA_eq, phaseRotationFactor_two_one, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt hp]
  ring

/-- For $N = 2$ and $p_A(1) > 0$, $\alpha_A(1)^2$ disagrees with $|\alpha_A(1)|^2$. -/
theorem alphaA_two_one_sq_ne_norm_sq {pA : Fin 2 → ℝ} (hp : 0 < pA 1) :
    alphaA pA 1 ^ 2 ≠ ((‖alphaA pA 1‖ ^ 2 : ℝ) : ℂ) := by
  rw [alphaA_two_one_sq_eq_neg hp.le, norm_sq_alphaA hp.le]
  intro h
  have hr := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.ofReal_re] at hr
  linarith

/-- Under a proper complex Gaussian channel $h_A \sim \mathcal{N}_c(0, \beta_A)$ with
$p_A(l) > 0$, $\beta_A > 0$, and $N_0 > 0$, the instantaneous near-user receive SNR
`nearUserSnr pA N0 l` follows `expMeasure (N0 / (‖alphaA pA l‖ ^ 2 * βA))`. -/
theorem map_nearUserSnr_complexGaussian1D {N : ℕ} {pA : Fin N → ℝ} {βA N0 : ℝ}
    {l : Fin N} (hp : 0 < pA l) (hβA : 0 < βA) (hN0 : 0 < N0) :
    (complexGaussian1D 0 βA).map (nearUserSnr pA N0 l) =
      ProbabilityTheory.expMeasure (N0 / (‖alphaA pA l‖ ^ 2 * βA)) := by
  have hα : 0 < ‖alphaA pA l‖ ^ 2 := by rw [norm_sq_alphaA hp.le]; exact hp
  have hcomp : nearUserSnr pA N0 l =
      (fun x : ℝ ↦ (‖alphaA pA l‖ ^ 2 / N0) * x) ∘ (fun hA : ℂ ↦ ‖hA‖ ^ 2) := by
    funext hA; rw [Function.comp_apply, nearUserSnr_def]; ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_norm_sq_complexGaussian1D_eq_expMeasure hβA,
    TauCeti.Probability.expMeasure_map_const_mul (div_pos hα hN0)]
  congr 1; field_simp [hβA.ne', hN0.ne', hα.ne']

/-- The exponential probability density function
$p_{\gamma_A}(\gamma) = \frac{N_0}{|\alpha_A(l)|^2 \beta_A}
\exp\left(-\frac{N_0 \gamma}{|\alpha_A(l)|^2 \beta_A}\right)\mathbf{1}_{[0, \infty)}(\gamma)$
of the near-user receive SNR $\gamma_A$ at power level $l$ under Rayleigh fading
$h_A \sim \mathcal{N}_c(0, \beta_A)$. -/
def nearUserSnrPDF {N : ℕ} (pA : Fin N → ℝ) (βA N0 : ℝ) (l : Fin N) (γ : ℝ) : ℝ :=
  if 0 ≤ γ then
    (N0 / (‖alphaA pA l‖ ^ 2 * βA)) * Real.exp (-N0 * γ / (‖alphaA pA l‖ ^ 2 * βA))
  else 0

/-- Unfolding formula for `nearUserSnrPDF`. -/
theorem nearUserSnrPDF_def {N : ℕ} (pA : Fin N → ℝ) (βA N0 : ℝ) (l : Fin N) (γ : ℝ) :
    nearUserSnrPDF pA βA N0 l γ =
      if 0 ≤ γ then
        (N0 / (‖alphaA pA l‖ ^ 2 * βA)) * Real.exp (-N0 * γ / (‖alphaA pA l‖ ^ 2 * βA))
      else 0 := (rfl)

/-- Evaluation of `nearUserSnrPDF` on $[0, \infty)$. -/
@[simp]
theorem nearUserSnrPDF_of_nonneg {N : ℕ} (pA : Fin N → ℝ) (βA N0 : ℝ) (l : Fin N)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    nearUserSnrPDF pA βA N0 l γ =
      (N0 / (‖alphaA pA l‖ ^ 2 * βA)) * Real.exp (-N0 * γ / (‖alphaA pA l‖ ^ 2 * βA)) := by
  rw [nearUserSnrPDF_def, ite_eq_left_iff.mpr fun h ↦ absurd hγ h]

/-- Evaluation of `nearUserSnrPDF` on $(-\infty, 0)$. -/
@[simp]
theorem nearUserSnrPDF_of_neg {N : ℕ} (pA : Fin N → ℝ) (βA N0 : ℝ) (l : Fin N)
    {γ : ℝ} (hγ : γ < 0) :
    nearUserSnrPDF pA βA N0 l γ = 0 := by
  rw [nearUserSnrPDF_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hγ)]

private lemma measurable_nearUserSnrPDF {N : ℕ} (pA : Fin N → ℝ) (βA N0 : ℝ) (l : Fin N) :
    Measurable (nearUserSnrPDF pA βA N0 l) := by
  rw [funext (nearUserSnrPDF_def pA βA N0 l)]
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

/-- `nearUserSnrPDF` is an exponential density `rayleighChannelSqPDF` with mean SNR
$\bar{\gamma}_A(l) = |\alpha_A(l)|^2 \beta_A / N_0$. -/
theorem nearUserSnrPDF_eq_rayleighChannelSqPDF {N : ℕ} (pA : Fin N → ℝ) (βA N0 : ℝ)
    (l : Fin N) (γ : ℝ) :
    nearUserSnrPDF pA βA N0 l γ =
      rayleighChannelSqPDF (‖alphaA pA l‖ ^ 2 * βA / N0) γ := by
  by_cases hγ : 0 ≤ γ
  · rw [nearUserSnrPDF_of_nonneg pA βA N0 l hγ, rayleighChannelSqPDF_of_nonneg hγ, inv_div]
    congr 2; rw [div_div_eq_mul_div]; ring
  · rw [nearUserSnrPDF_of_neg pA βA N0 l (not_le.mp hγ),
      rayleighChannelSqPDF_of_neg (not_le.mp hγ)]

/-- The Rayleigh-fading factor
$\mathcal{G}(i) = \sqrt{\frac{|\alpha_A(l)|^2 \beta_A ((2i + 1)d_A)^2}
{N_0 + |\alpha_A(l)|^2 \beta_A ((2i + 1)d_A)^2}}$
for the $i$-th distance harmonic of $M_A$-PAM demodulation at power level $l$. -/
def pamRayleighFactorG {N : ℕ} (M_A : ℕ) (pA : Fin N → ℝ) (βA N0 : ℝ)
    (l : Fin N) (i : ℕ) : ℝ :=
  Real.sqrt
    (‖alphaA pA l‖ ^ 2 * βA * ((2 * (i : ℝ) + 1) * pamSpacing M_A) ^ 2 /
      (N0 + ‖alphaA pA l‖ ^ 2 * βA * ((2 * (i : ℝ) + 1) * pamSpacing M_A) ^ 2))

/-- Unfolding formula for `pamRayleighFactorG`. -/
theorem pamRayleighFactorG_def {N : ℕ} (M_A : ℕ) (pA : Fin N → ℝ) (βA N0 : ℝ)
    (l : Fin N) (i : ℕ) :
    pamRayleighFactorG M_A pA βA N0 l i =
      Real.sqrt
        (‖alphaA pA l‖ ^ 2 * βA * ((2 * (i : ℝ) + 1) * pamSpacing M_A) ^ 2 /
          (N0 + ‖alphaA pA l‖ ^ 2 * βA * ((2 * (i : ℝ) + 1) * pamSpacing M_A) ^ 2)) := (rfl)

/-- The Rayleigh-averaged $Q$-function value $\mathcal{Q}(i) = (1 - \mathcal{G}(i)) / 2$ for the
$i$-th distance harmonic of $M_A$-PAM demodulation at power level $l$. -/
def pamRayleighFactorQ {N : ℕ} (M_A : ℕ) (pA : Fin N → ℝ) (βA N0 : ℝ)
    (l : Fin N) (i : ℕ) : ℝ :=
  (1 - pamRayleighFactorG M_A pA βA N0 l i) / 2

/-- Unfolding formula for `pamRayleighFactorQ`. -/
theorem pamRayleighFactorQ_def {N : ℕ} (M_A : ℕ) (pA : Fin N → ℝ) (βA N0 : ℝ)
    (l : Fin N) (i : ℕ) :
    pamRayleighFactorQ M_A pA βA N0 l i = (1 - pamRayleighFactorG M_A pA βA N0 l i) / 2 := (rfl)

/-- For $M_A \ge 2$, $p_A(l) > 0$, $\beta_A > 0$, and $N_0 > 0$, averaging
$Q((2i + 1)d_A\sqrt{2\gamma_A})$ against `nearUserSnrPDF pA βA N0 l` over $(0, \infty)$ yields
$\mathcal{Q}(i) = (1 - \mathcal{G}(i)) / 2$. -/
theorem integral_gaussianQ_nearUserSnrPDF {N M_A : ℕ} {pA : Fin N → ℝ} {βA N0 : ℝ}
    {l : Fin N} (hMA : 2 ≤ M_A) (hp : 0 < pA l) (hβA : 0 < βA) (hN0 : 0 < N0) (i : ℕ) :
    (∫ γ in Set.Ioi (0 : ℝ),
      gaussianQ ((2 * (i : ℝ) + 1) * pamSpacing M_A * Real.sqrt (2 * γ)) *
        nearUserSnrPDF pA βA N0 l γ) =
      pamRayleighFactorQ M_A pA βA N0 l i := by
  let c : ℝ := (2 * (i : ℝ) + 1) * pamSpacing M_A
  let βγ : ℝ := ‖alphaA pA l‖ ^ 2 * βA / N0
  have hc : 0 < c := mul_pos (by positivity) (pamSpacing_pos hMA)
  have ha : 0 < 2 * c ^ 2 := by positivity
  have hα : 0 < ‖alphaA pA l‖ ^ 2 := by rw [norm_sq_alphaA hp.le]; exact hp
  have hβγ : 0 < βγ := div_pos (mul_pos hα hβA) hN0
  have hcongr :
      EqOn
        (fun γ : ℝ ↦
          gaussianQ ((2 * (i : ℝ) + 1) * pamSpacing M_A * Real.sqrt (2 * γ)) *
            nearUserSnrPDF pA βA N0 l γ)
        (fun γ : ℝ ↦
          gaussianQ (Real.sqrt ((2 * c ^ 2) * γ)) * (βγ⁻¹ * Real.exp (-γ / βγ)))
        (Set.Ioi (0 : ℝ)) := fun γ hγ ↦ by
    dsimp only
    have hsqrt : c * Real.sqrt (2 * γ) = Real.sqrt ((2 * c ^ 2) * γ) := by
      conv_lhs => rw [← Real.sqrt_sq hc.le]
      rw [← Real.sqrt_mul (sq_nonneg c)]; congr 1; ring
    rw [nearUserSnrPDF_eq_rayleighChannelSqPDF, rayleighChannelSqPDF_of_nonneg hγ.le]
    dsimp [c, βγ] at hsqrt ⊢; rw [hsqrt]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_gaussianQ_sqrt_mul_exp ha hβγ, pamRayleighFactorQ_def, pamRayleighFactorG_def]
  congr 3; dsimp [c, βγ]
  have hden1 : 2 * ((2 * (i : ℝ) + 1) * pamSpacing M_A) ^ 2 *
      (‖alphaA pA l‖ ^ 2 * βA / N0) + 2 ≠ 0 := by positivity
  have hden2 :
      N0 + ‖alphaA pA l‖ ^ 2 * βA * ((2 * (i : ℝ) + 1) * pamSpacing M_A) ^ 2 ≠ 0 := by
    positivity
  field_simp [hN0.ne', hden1, hden2]; ring

private lemma integrableOn_nearUserSnrPDF {N : ℕ} {pA : Fin N → ℝ} {βA N0 : ℝ}
    {l : Fin N} (hp : 0 < pA l) (hβA : 0 < βA) (hN0 : 0 < N0) :
    IntegrableOn (nearUserSnrPDF pA βA N0 l) (Set.Ioi (0 : ℝ)) := by
  have hα : 0 < ‖alphaA pA l‖ ^ 2 := by rw [norm_sq_alphaA hp.le]; exact hp
  let r : ℝ := N0 / (‖alphaA pA l‖ ^ 2 * βA)
  have hr : 0 < r := div_pos hN0 (mul_pos hα hβA)
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (ProbabilityTheory.expMeasure r) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure hr 0
  have hexp : IntegrableOn (fun γ : ℝ ↦ (r * Real.exp (-(r * γ))) • (1 : ℝ)) (Set.Ioi 0) :=
    (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr _).mp h1
  refine hexp.congr_fun (fun γ hγ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [smul_eq_mul, mul_one, nearUserSnrPDF_of_nonneg pA βA N0 l hγ.le]
  dsimp [r]; congr 2; ring

/-- Double-integral evaluation of $\mathcal{Q}(i)$ via Craig's representation: for $M_A \ge 2$,
$p_A(l) > 0$, $\beta_A > 0$, and $N_0 > 0$,
$\frac{1}{\pi}\int_0^{\pi/2}\int_0^\infty
\exp\left(-\frac{((2i + 1)d_A)^2 \gamma}{\sin^2\psi}\right) p_{\gamma_A}(\gamma)\,d\gamma\,d\psi =
\mathcal{Q}(i)$. -/
theorem double_integral_craig_nearUserSnrPDF_eq_pamRayleighFactorQ {N M_A : ℕ} {pA : Fin N → ℝ}
    {βA N0 : ℝ} {l : Fin N} (hMA : 2 ≤ M_A) (hp : 0 < pA l) (hβA : 0 < βA) (hN0 : 0 < N0)
    (i : ℕ) :
    (Real.pi⁻¹ * ∫ ψ in Set.Ioo 0 (Real.pi / 2),
      ∫ γ in Set.Ioi (0 : ℝ),
        Real.exp (-(((2 * (i : ℝ) + 1) * pamSpacing M_A) ^ 2 * γ) / Real.sin ψ ^ 2) *
          nearUserSnrPDF pA βA N0 l γ) =
      pamRayleighFactorQ M_A pA βA N0 l i := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioo 0 (Real.pi / 2))
  let μ₂ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hμ₁ : IsFiniteMeasure μ₁ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let F : ℝ → ℝ → ℝ := fun ψ γ ↦
    Real.exp (-(((2 * (i : ℝ) + 1) * pamSpacing M_A) ^ 2 * γ) / Real.sin ψ ^ 2) *
      nearUserSnrPDF pA βA N0 l γ
  have hmeas_F : Measurable (Function.uncurry F) :=
    Measurable.mul (by fun_prop) ((measurable_nearUserSnrPDF pA βA N0 l).comp measurable_snd)
  have hint_F : Integrable (Function.uncurry F) (μ₁.prod μ₂) := by
    refine ((integrable_const (1 : ℝ)).mul_prod (integrableOn_nearUserSnrPDF hp hβA hN0)).mono'
      hmeas_F.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp [Function.uncurry, F]
    by_cases hγ : 0 ≤ z.2
    · have hpdf : 0 ≤ nearUserSnrPDF pA βA N0 l z.2 := by
        rw [nearUserSnrPDF_of_nonneg pA βA N0 l hγ]; positivity
      have hexp :
          Real.exp (-(((2 * (i : ℝ) + 1) * pamSpacing M_A) ^ 2 * z.2) / Real.sin z.1 ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
      rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hpdf)]
      exact mul_le_mul_of_nonneg_right hexp hpdf
    · simp [nearUserSnrPDF_of_neg pA βA N0 l (not_le.mp hγ)]
  change Real.pi⁻¹ * (∫ ψ, (∫ γ, F ψ γ ∂μ₂) ∂μ₁) = _
  rw [MeasureTheory.integral_integral_swap hint_F, ← MeasureTheory.integral_const_mul]
  have hcongr :
      EqOn (fun γ : ℝ ↦ Real.pi⁻¹ * ∫ ψ, F ψ γ ∂μ₁)
        (fun γ : ℝ ↦
          gaussianQ ((2 * (i : ℝ) + 1) * pamSpacing M_A * Real.sqrt (2 * γ)) *
            nearUserSnrPDF pA βA N0 l γ)
        (Set.Ioi (0 : ℝ)) := fun γ hγ ↦ by
    dsimp only [F, μ₁]
    have hd : 0 ≤ (2 * (i : ℝ) + 1) * pamSpacing M_A * Real.sqrt (2 * γ) :=
      mul_nonneg (mul_nonneg (by positivity) (pamSpacing_pos hMA).le) (Real.sqrt_nonneg _)
    rw [MeasureTheory.integral_mul_const, ← mul_assoc, gaussianQ_eq_craig_integral hd]; congr 2
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun ψ _ ↦ ?_
    congr 1; have h2γ : 0 ≤ 2 * γ := by linarith [hγ.le]
    simp only [mul_pow, Real.sq_sqrt h2γ]; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr]
  exact integral_gaussianQ_nearUserSnrPDF hMA hp hβA hN0 i

private lemma integrableOn_gaussianQ_nearUserSnrPDF {N M_A : ℕ} {pA : Fin N → ℝ} {βA N0 : ℝ}
    {l : Fin N} (_hMA : 2 ≤ M_A) (hp : 0 < pA l) (hβA : 0 < βA) (hN0 : 0 < N0) (i : ℕ) :
    IntegrableOn
      (fun γ : ℝ ↦
        gaussianQ ((2 * (i : ℝ) + 1) * pamSpacing M_A * Real.sqrt (2 * γ)) *
          nearUserSnrPDF pA βA N0 l γ)
      (Set.Ioi (0 : ℝ)) := by
  refine (integrableOn_nearUserSnrPDF hp hβA hN0).mono'
    ((Measurable.mul (by fun_prop)
      (measurable_nearUserSnrPDF pA βA N0 l)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ hγ
  have hpdf : 0 ≤ nearUserSnrPDF pA βA N0 l γ := by
    rw [nearUserSnrPDF_of_nonneg pA βA N0 l hγ.le]; positivity
  rw [Real.norm_of_nonneg (mul_nonneg (gaussianQ_nonneg _) hpdf)]
  exact mul_le_of_le_one_left hpdf (gaussianQ_le_one _)

/-! ### Gray-Code $M_A$-PAM Bit Error Probabilities and Equal-Power Optimality -/

/-- Number of summation terms $\lfloor(1 - 2^{-m_A}) M_A\rfloor$ in the $M_A$-PAM bit error
probability expansion for bit position $m_A$. -/
def pamBitTermCount (M_A mA : ℕ) : ℕ := ⌊(1 - (2 : ℝ) ^ (-(mA : ℤ))) * (M_A : ℝ)⌋₊

/-- Unfolding formula for `pamBitTermCount`. -/
theorem pamBitTermCount_def (M_A mA : ℕ) :
    pamBitTermCount M_A mA = ⌊(1 - (2 : ℝ) ^ (-(mA : ℤ))) * (M_A : ℝ)⌋₊ := (rfl)

/-- For $2$-PAM ($M_A = 2$) and bit position $m_A = 1$, there is $1$ term ($i = 0$) in the sum. -/
@[simp]
theorem pamBitTermCount_two_one : pamBitTermCount 2 1 = 1 := by
  rw [pamBitTermCount_def]; norm_num

/-- Combinatorial Gray-code weight
$(-1)^{\lfloor i \cdot 2^{m_A - 1} / M_A \rfloor}\left(2^{m_A - 1} -
\left\lfloor\frac{i \cdot 2^{m_A - 1}}{M_A} + \frac{1}{2}\right\rfloor\right)$
of the $i$-th distance harmonic for the $m_A$-th bit of $M_A$-PAM (Cho–Yoon [29], Eq. (13)). -/
def pamBitWeight (M_A mA i : ℕ) : ℝ :=
  (-1 : ℝ) ^ ⌊(i : ℝ) * (2 : ℝ) ^ ((mA : ℤ) - 1) / (M_A : ℝ)⌋ *
    ((2 : ℝ) ^ ((mA : ℤ) - 1) -
      (⌊(i : ℝ) * (2 : ℝ) ^ ((mA : ℤ) - 1) / (M_A : ℝ) + 1 / 2⌋ : ℝ))

/-- Unfolding formula for `pamBitWeight`. -/
theorem pamBitWeight_def (M_A mA i : ℕ) :
    pamBitWeight M_A mA i =
      (-1 : ℝ) ^ ⌊(i : ℝ) * (2 : ℝ) ^ ((mA : ℤ) - 1) / (M_A : ℝ)⌋ *
        ((2 : ℝ) ^ ((mA : ℤ) - 1) -
          (⌊(i : ℝ) * (2 : ℝ) ^ ((mA : ℤ) - 1) / (M_A : ℝ) + 1 / 2⌋ : ℝ)) := (rfl)

/-- For $i = 0$ and $m_A = 1$, the PAM bit weight equals $1$ for any constellation size $M_A$. -/
@[simp]
theorem pamBitWeight_one_zero (M_A : ℕ) : pamBitWeight M_A 1 0 = 1 := by
  rw [pamBitWeight_def]; norm_num

/-- Literal Gray-code bit weight printed in Equations (37), (39), and (43)
(`xypei_noma_sm_jsac.tex`, lines 481, 490–491, 508), with misprinted sign exponent
$2^{m_A} - 1$ (instead of $2^{m_A - 1}$) and printed second floor denominator $M$ (instead of
$M_A$). -/
def pamBitWeightLiteral (M_A M mA i : ℕ) : ℝ :=
  (-1 : ℝ) ^ ⌊(i : ℝ) * ((2 : ℝ) ^ mA - 1) / (M_A : ℝ)⌋ *
    ((2 : ℝ) ^ ((mA : ℤ) - 1) -
      (⌊(i : ℝ) * (2 : ℝ) ^ ((mA : ℤ) - 1) / (M : ℝ) + 1 / 2⌋ : ℝ))

/-- Unfolding formula for `pamBitWeightLiteral`. -/
theorem pamBitWeightLiteral_def (M_A M mA i : ℕ) :
    pamBitWeightLiteral M_A M mA i =
      (-1 : ℝ) ^ ⌊(i : ℝ) * ((2 : ℝ) ^ mA - 1) / (M_A : ℝ)⌋ *
        ((2 : ℝ) ^ ((mA : ℤ) - 1) -
          (⌊(i : ℝ) * (2 : ℝ) ^ ((mA : ℤ) - 1) / (M : ℝ) + 1 / 2⌋ : ℝ)) := (rfl)

/-- The conditional bit error probability $P_{\mathrm{bit}}^A(l \mid m_A, \gamma_A)$ for the
$m_A$-th bit of $M_A$-PAM at power level $l$ given instantaneous receive SNR $\gamma_A$. -/
def condPamBitBerA (M_A mA : ℕ) (γ : ℝ) : ℝ :=
  (2 / (M_A : ℝ)) *
    ∑ i ∈ Finset.range (pamBitTermCount M_A mA),
      pamBitWeight M_A mA i *
        gaussianQ ((2 * (i : ℝ) + 1) * pamSpacing M_A * Real.sqrt (2 * γ))

/-- Unfolding formula for `condPamBitBerA`. -/
theorem condPamBitBerA_def (M_A mA : ℕ) (γ : ℝ) :
    condPamBitBerA M_A mA γ =
      (2 / (M_A : ℝ)) *
        ∑ i ∈ Finset.range (pamBitTermCount M_A mA),
          pamBitWeight M_A mA i *
            gaussianQ ((2 * (i : ℝ) + 1) * pamSpacing M_A * Real.sqrt (2 * γ)) := (rfl)

/-- Literal conditional bit error probability printed in Equation (37) (`\label{PAbit_m}`)
using `pamBitWeightLiteral`. -/
def condPamBitBerALiteral (M_A M mA : ℕ) (γ : ℝ) : ℝ :=
  (2 / (M_A : ℝ)) *
    ∑ i ∈ Finset.range (pamBitTermCount M_A mA),
      pamBitWeightLiteral M_A M mA i *
        gaussianQ ((2 * (i : ℝ) + 1) * pamSpacing M_A * Real.sqrt (2 * γ))

/-- Unfolding formula for `condPamBitBerALiteral`. -/
theorem condPamBitBerALiteral_def (M_A M mA : ℕ) (γ : ℝ) :
    condPamBitBerALiteral M_A M mA γ =
      (2 / (M_A : ℝ)) *
        ∑ i ∈ Finset.range (pamBitTermCount M_A mA),
          pamBitWeightLiteral M_A M mA i *
            gaussianQ ((2 * (i : ℝ) + 1) * pamSpacing M_A * Real.sqrt (2 * γ)) := (rfl)

private lemma pamBitWeight_eval {M_A mA i : ℕ} (a b : ℤ) {v : ℝ}
    (ha : (a : ℝ) ≤ (i : ℝ) * (2 : ℝ) ^ ((mA : ℤ) - 1) / (M_A : ℝ) ∧
      (i : ℝ) * (2 : ℝ) ^ ((mA : ℤ) - 1) / (M_A : ℝ) < (a : ℝ) + 1)
    (hb : (b : ℝ) ≤ (i : ℝ) * (2 : ℝ) ^ ((mA : ℤ) - 1) / (M_A : ℝ) + 1 / 2 ∧
      (i : ℝ) * (2 : ℝ) ^ ((mA : ℤ) - 1) / (M_A : ℝ) + 1 / 2 < (b : ℝ) + 1)
    (hv : (-1 : ℝ) ^ a * ((2 : ℝ) ^ ((mA : ℤ) - 1) - (b : ℝ)) = v) :
    pamBitWeight M_A mA i = v := by
  rw [pamBitWeight_def, Int.floor_eq_iff.mpr ha, Int.floor_eq_iff.mpr hb, hv]

private lemma pamBitWeightLiteral_eval {M_A M mA i : ℕ} (a b : ℤ) {v : ℝ}
    (ha : (a : ℝ) ≤ (i : ℝ) * ((2 : ℝ) ^ mA - 1) / (M_A : ℝ) ∧
      (i : ℝ) * ((2 : ℝ) ^ mA - 1) / (M_A : ℝ) < (a : ℝ) + 1)
    (hb : (b : ℝ) ≤ (i : ℝ) * (2 : ℝ) ^ ((mA : ℤ) - 1) / (M : ℝ) + 1 / 2 ∧
      (i : ℝ) * (2 : ℝ) ^ ((mA : ℤ) - 1) / (M : ℝ) + 1 / 2 < (b : ℝ) + 1)
    (hv : (-1 : ℝ) ^ a * ((2 : ℝ) ^ ((mA : ℤ) - 1) - (b : ℝ)) = v) :
    pamBitWeightLiteral M_A M mA i = v := by
  rw [pamBitWeightLiteral_def, Int.floor_eq_iff.mpr ha, Int.floor_eq_iff.mpr hb, hv]

/-- For $2$-PAM ($M_A = 2$, $m_A = 1$), setting $M = M_A = 2$ makes the literal conditional BER
agree with `condPamBitBerA 2 1 γ`. -/
theorem condPamBitBerALiteral_two_one (γ : ℝ) :
    condPamBitBerALiteral 2 2 1 γ = condPamBitBerA 2 1 γ := by
  rw [condPamBitBerALiteral_def, condPamBitBerA_def, pamBitTermCount_two_one]
  simp only [Finset.sum_range_one, pamBitWeight_one_zero]
  have hw : pamBitWeightLiteral 2 2 1 0 = 1 := by rw [pamBitWeightLiteral_def]; norm_num
  rw [hw]

/-- For $4$-PAM ($M_A = 4$, $m_A \in \{1, 2\}$) with $M = M_A = 4$, the literal weight
`pamBitWeightLiteral 4 4 mA i` agrees with `pamBitWeight 4 mA i` for all terms in the sum, so
`condPamBitBerALiteral 4 4 mA γ = condPamBitBerA 4 mA γ`. -/
theorem condPamBitBerALiteral_four_eq {mA : ℕ} (hm : mA = 1 ∨ mA = 2) (γ : ℝ) :
    condPamBitBerALiteral 4 4 mA γ = condPamBitBerA 4 mA γ := by
  rw [condPamBitBerALiteral_def, condPamBitBerA_def]
  rcases hm with rfl | rfl
  · have htc : pamBitTermCount 4 1 = 2 := by
      rw [pamBitTermCount_def, Nat.floor_eq_iff (by norm_num)]; norm_num
    simp only [htc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 : pamBitWeightLiteral 4 4 1 0 = pamBitWeight 4 1 0 := by
      rw [pamBitWeightLiteral_def, pamBitWeight_def]; norm_num
    have h1l : pamBitWeightLiteral 4 4 1 1 = 1 :=
      pamBitWeightLiteral_eval 0 0 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        (by norm_num)
    have h1r : pamBitWeight 4 1 1 = 1 :=
      pamBitWeight_eval 0 0 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    rw [h0, h1l, h1r]
  · have htc : pamBitTermCount 4 2 = 3 := by
      rw [pamBitTermCount_def, Nat.floor_eq_iff (by norm_num)]; norm_num
    simp only [htc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 : pamBitWeightLiteral 4 4 2 0 = pamBitWeight 4 2 0 := by
      rw [pamBitWeightLiteral_def, pamBitWeight_def]; norm_num
    have h1l : pamBitWeightLiteral 4 4 2 1 = 1 :=
      pamBitWeightLiteral_eval 0 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        (by norm_num)
    have h1r : pamBitWeight 4 2 1 = 1 :=
      pamBitWeight_eval 0 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    have h2l : pamBitWeightLiteral 4 4 2 2 = -1 :=
      pamBitWeightLiteral_eval 1 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        (by norm_num)
    have h2r : pamBitWeight 4 2 2 = -1 :=
      pamBitWeight_eval 1 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    rw [h0, h1l, h1r, h2l, h2r]

/-- Disproof of the printed denominator $M$ (when $M \ne M_A$) in Equations (37), (39), and
(43): for $M_A = 4, M = 2, m_A = 2, i = 2$, `pamBitWeightLiteral 4 2 2 2 = 0 ≠ -1 =
pamBitWeight 4 2 2`. -/
theorem pamBitWeightLiteral_denom_four_two_two :
    pamBitWeightLiteral 4 2 2 2 = 0 ∧ pamBitWeight 4 2 2 = -1 ∧
      pamBitWeightLiteral 4 2 2 2 ≠ pamBitWeight 4 2 2 := by
  have hl : pamBitWeightLiteral 4 2 2 2 = 0 :=
    pamBitWeightLiteral_eval 1 2 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  have hr : pamBitWeight 4 2 2 = -1 :=
    pamBitWeight_eval 1 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  exact ⟨hl, hr, by rw [hl, hr]; norm_num⟩

/-- At $M_A = 4, M = 2, m_A = 2, \gamma = 0$, substituting $M = 2 \ne M_A = 4$ in Equations (37),
(39), and (43) gives conditional BER $3/4 \ne 1/2$. -/
theorem condPamBitBerALiteral_denom_four_two_two_zero_ne :
    condPamBitBerALiteral 4 2 2 0 = 3 / 4 ∧ condPamBitBerA 4 2 0 = 1 / 2 ∧
      condPamBitBerALiteral 4 2 2 0 ≠ condPamBitBerA 4 2 0 := by
  have htc : pamBitTermCount 4 2 = 3 := by
    rw [pamBitTermCount_def, Nat.floor_eq_iff (by norm_num)]; norm_num
  have hq : ∀ c : ℝ, gaussianQ (c * Real.sqrt (2 * 0)) = 1 / 2 := fun c ↦ by
    simp [gaussianQ_zero]
  have hl0 : pamBitWeightLiteral 4 2 2 0 = 2 := by rw [pamBitWeightLiteral_def]; norm_num
  have hl1 : pamBitWeightLiteral 4 2 2 1 = 1 :=
    pamBitWeightLiteral_eval 0 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  have hr0 : pamBitWeight 4 2 0 = 2 := by rw [pamBitWeight_def]; norm_num
  have hr1 : pamBitWeight 4 2 1 = 1 :=
    pamBitWeight_eval 0 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have h1 : condPamBitBerALiteral 4 2 2 0 = 3 / 4 := by
    rw [condPamBitBerALiteral_def, htc, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [hq, hl0, hl1, pamBitWeightLiteral_denom_four_two_two.1]; norm_num
  have h2 : condPamBitBerA 4 2 0 = 1 / 2 := by
    rw [condPamBitBerA_def, htc, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [hq, hr0, hr1, pamBitWeightLiteral_denom_four_two_two.2.1]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- For $8$-PAM ($M_A = 8$), the literal sign exponent $2^{m_A} - 1$ flips the sign of
$(m_A = 2, i = 3)$ and $(m_A = 3, i \in \{3, 4\})$ relative to Cho–Yoon [29, Eq. (13)]. -/
theorem pamBitWeightLiteral_eight_sign_flips :
    pamBitWeight 8 2 3 = 1 ∧ pamBitWeightLiteral 8 8 2 3 = -1 ∧
      pamBitWeight 8 3 3 = -2 ∧ pamBitWeightLiteral 8 8 3 3 = 2 ∧
      pamBitWeight 8 3 4 = 2 ∧ pamBitWeightLiteral 8 8 3 4 = -2 := by
  have h2_3 : pamBitWeight 8 2 3 = 1 :=
    pamBitWeight_eval 0 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hl2_3 : pamBitWeightLiteral 8 8 2 3 = -1 :=
    pamBitWeightLiteral_eval 1 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  have h3_3 : pamBitWeight 8 3 3 = -2 :=
    pamBitWeight_eval 1 2 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hl3_3 : pamBitWeightLiteral 8 8 3 3 = 2 :=
    pamBitWeightLiteral_eval 2 2 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  have h3_4 : pamBitWeight 8 3 4 = 2 :=
    pamBitWeight_eval 2 2 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hl3_4 : pamBitWeightLiteral 8 8 3 4 = -2 :=
    pamBitWeightLiteral_eval 3 2 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  exact ⟨h2_3, hl2_3, h3_3, hl3_3, h3_4, hl3_4⟩

/-- For $8$-PAM ($M_A = 8$), the repaired Cho–Yoon [29] bit BER equals $1/2$ at zero SNR
($\gamma = 0$) for bits $m_A = 2$ and $m_A = 3$, whereas the literal formula from Equation (37)
yields $1/4$ at $m_A = 2, \gamma = 0$ and strictly underestimates the true BER for every
$\gamma \in \mathbb{R}$. -/
theorem condPamBitBerALiteral_eight_two_ne (γ : ℝ) :
    condPamBitBerA 8 2 0 = 1 / 2 ∧ condPamBitBerA 8 3 0 = 1 / 2 ∧
      condPamBitBerALiteral 8 8 2 0 = 1 / 4 ∧
      condPamBitBerALiteral 8 8 2 γ < condPamBitBerA 8 2 γ ∧
      condPamBitBerALiteral 8 8 2 γ ≠ condPamBitBerA 8 2 γ := by
  have htc2 : pamBitTermCount 8 2 = 6 := by
    rw [pamBitTermCount_def, Nat.floor_eq_iff (by norm_num)]; norm_num
  have htc3 : pamBitTermCount 8 3 = 7 := by
    rw [pamBitTermCount_def, Nat.floor_eq_iff (by norm_num)]; norm_num
  have h2_0 : pamBitWeight 8 2 0 = 2 := by rw [pamBitWeight_def]; norm_num
  have hl2_0 : pamBitWeightLiteral 8 8 2 0 = 2 := by rw [pamBitWeightLiteral_def]; norm_num
  have h2_1 : pamBitWeight 8 2 1 = 2 :=
    pamBitWeight_eval 0 0 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hl2_1 : pamBitWeightLiteral 8 8 2 1 = 2 :=
    pamBitWeightLiteral_eval 0 0 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  have h2_2 : pamBitWeight 8 2 2 = 1 :=
    pamBitWeight_eval 0 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hl2_2 : pamBitWeightLiteral 8 8 2 2 = 1 :=
    pamBitWeightLiteral_eval 0 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  have h2_4 : pamBitWeight 8 2 4 = -1 :=
    pamBitWeight_eval 1 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hl2_4 : pamBitWeightLiteral 8 8 2 4 = -1 :=
    pamBitWeightLiteral_eval 1 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  have h2_5 : pamBitWeight 8 2 5 = -1 :=
    pamBitWeight_eval 1 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hl2_5 : pamBitWeightLiteral 8 8 2 5 = -1 :=
    pamBitWeightLiteral_eval 1 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  have hdiff (x : ℝ) :
      condPamBitBerA 8 2 x - condPamBitBerALiteral 8 8 2 x =
        (1 / 2) * gaussianQ (7 * pamSpacing 8 * Real.sqrt (2 * x)) := by
    rw [condPamBitBerA_def, condPamBitBerALiteral_def, htc2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [h2_0, hl2_0, h2_1, hl2_1, h2_2, hl2_2, h2_4, hl2_4, h2_5, hl2_5,
      pamBitWeightLiteral_eight_sign_flips.1, pamBitWeightLiteral_eight_sign_flips.2.1]
    norm_num; ring
  have hlt : condPamBitBerALiteral 8 8 2 γ < condPamBitBerA 8 2 γ := by
    have hqpos : 0 < (1 / 2) * gaussianQ (7 * pamSpacing 8 * Real.sqrt (2 * γ)) :=
      mul_pos (by norm_num) (gaussianQ_pos _)
    linarith [hdiff γ]
  have hq0 : ∀ c : ℝ, gaussianQ (c * Real.sqrt (2 * 0)) = 1 / 2 := fun c ↦ by
    simp [gaussianQ_zero]
  have hc82 : condPamBitBerA 8 2 0 = 1 / 2 := by
    rw [condPamBitBerA_def, htc2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hq0,
      h2_0, h2_1, h2_2, pamBitWeightLiteral_eight_sign_flips.1, h2_4, h2_5]
    norm_num
  have hcl82 : condPamBitBerALiteral 8 8 2 0 = 1 / 4 := by
    have h0 := hdiff 0
    simp only [mul_zero, Real.sqrt_zero, gaussianQ_zero, hc82] at h0
    linarith
  have h3_0 : pamBitWeight 8 3 0 = 4 := by rw [pamBitWeight_def]; norm_num
  have h3_1 : pamBitWeight 8 3 1 = 3 :=
    pamBitWeight_eval 0 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have h3_2 : pamBitWeight 8 3 2 = -3 :=
    pamBitWeight_eval 1 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have h3_5 : pamBitWeight 8 3 5 = 1 :=
    pamBitWeight_eval 2 3 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have h3_6 : pamBitWeight 8 3 6 = -1 :=
    pamBitWeight_eval 3 3 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hc83 : condPamBitBerA 8 3 0 = 1 / 2 := by
    rw [condPamBitBerA_def, htc3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hq0, h3_0, h3_1, h3_2,
      pamBitWeightLiteral_eight_sign_flips.2.2.1, pamBitWeightLiteral_eight_sign_flips.2.2.2.2.1,
      h3_5, h3_6]
    norm_num
  exact ⟨hc82, hc83, hcl82, hlt, hlt.ne⟩

/-- For $2$-PAM ($M_A = 2$, $m_A = 1$), the conditional bit error probability reduces to
$Q(\sqrt{2\gamma_A})$. -/
@[simp]
theorem condPamBitBerA_two_one (γ : ℝ) :
    condPamBitBerA 2 1 γ = gaussianQ (Real.sqrt (2 * γ)) := by
  rw [condPamBitBerA_def, pamBitTermCount_two_one, Finset.sum_range_one, pamBitWeight_one_zero,
    pamSpacing_two]; norm_num

/-- For $M_A \ge 2$ and $\gamma \ge 0$, substituting Craig's integral representation rewrites
`condPamBitBerA` in terms of $\mathcal{Q}(i \mid \gamma)$. -/
theorem condPamBitBerA_eq_craig_sum {M_A : ℕ} (hMA : 2 ≤ M_A) (mA : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    condPamBitBerA M_A mA γ =
      (2 / (M_A : ℝ)) *
        ∑ i ∈ Finset.range (pamBitTermCount M_A mA),
          pamBitWeight M_A mA i *
            (Real.pi⁻¹ * ∫ ψ in Set.Ioo 0 (Real.pi / 2),
              Real.exp (-(((2 * (i : ℝ) + 1) * pamSpacing M_A) ^ 2 * γ) / Real.sin ψ ^ 2)) := by
  rw [condPamBitBerA_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hx : 0 ≤ (2 * (i : ℝ) + 1) * pamSpacing M_A * Real.sqrt (2 * γ) :=
    mul_nonneg (mul_nonneg (by positivity) (pamSpacing_pos hMA).le) (Real.sqrt_nonneg _)
  rw [gaussianQ_eq_craig_integral hx]; congr 2
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun ψ _ ↦ ?_
  congr 1; have h2γ : 0 ≤ 2 * γ := by linarith
  simp only [mul_pow, Real.sq_sqrt h2γ]; ring

/-- The Rayleigh-averaged bit error probability $P_{\mathrm{bit}}^A(l \mid m_A)$ for the $m_A$-th
bit of $M_A$-PAM at power level $l$ over $h_A \sim \mathcal{N}_c(0, \beta_A)$. -/
def rayleighPamBitBerA {N : ℕ} (M_A : ℕ) (pA : Fin N → ℝ) (βA N0 : ℝ)
    (l : Fin N) (mA : ℕ) : ℝ :=
  (2 / (M_A : ℝ)) *
    ∑ i ∈ Finset.range (pamBitTermCount M_A mA),
      pamBitWeight M_A mA i * pamRayleighFactorQ M_A pA βA N0 l i

/-- Unfolding formula for `rayleighPamBitBerA`. -/
theorem rayleighPamBitBerA_def {N : ℕ} (M_A : ℕ) (pA : Fin N → ℝ) (βA N0 : ℝ)
    (l : Fin N) (mA : ℕ) :
    rayleighPamBitBerA M_A pA βA N0 l mA =
      (2 / (M_A : ℝ)) *
        ∑ i ∈ Finset.range (pamBitTermCount M_A mA),
          pamBitWeight M_A mA i * pamRayleighFactorQ M_A pA βA N0 l i := (rfl)

/-- For $2$-PAM ($M_A = 2$, $m_A = 1$), `rayleighPamBitBerA` reduces to
$\mathcal{Q}(0) = \frac{1}{2}\left(1 - \sqrt{\frac{|\alpha_A(l)|^2 \beta_A}
{N_0 + |\alpha_A(l)|^2 \beta_A}}\right)$. -/
@[simp]
theorem rayleighPamBitBerA_two_one {N : ℕ} (pA : Fin N → ℝ) (βA N0 : ℝ) (l : Fin N) :
    rayleighPamBitBerA 2 pA βA N0 l 1 = pamRayleighFactorQ 2 pA βA N0 l 0 := by
  rw [rayleighPamBitBerA_def, pamBitTermCount_two_one, Finset.sum_range_one,
    pamBitWeight_one_zero]; ring

/-- For $M_A \ge 2$, $p_A(l) > 0$, $\beta_A > 0$, and $N_0 > 0$, statistically averaging
`condPamBitBerA M_A mA` against `nearUserSnrPDF pA βA N0 l` over $(0, \infty)$ yields
`rayleighPamBitBerA M_A pA βA N0 l mA`. -/
theorem integral_condPamBitBerA_nearUserSnrPDF {N M_A : ℕ} {pA : Fin N → ℝ} {βA N0 : ℝ}
    {l : Fin N} (hMA : 2 ≤ M_A) (hp : 0 < pA l) (hβA : 0 < βA) (hN0 : 0 < N0) (mA : ℕ) :
    (∫ γ in Set.Ioi (0 : ℝ), condPamBitBerA M_A mA γ * nearUserSnrPDF pA βA N0 l γ) =
      rayleighPamBitBerA M_A pA βA N0 l mA := by
  let term (i : ℕ) (γ : ℝ) : ℝ :=
    pamBitWeight M_A mA i *
      (gaussianQ ((2 * (i : ℝ) + 1) * pamSpacing M_A * Real.sqrt (2 * γ)) *
        nearUserSnrPDF pA βA N0 l γ)
  have hint_term (i : ℕ) : IntegrableOn (term i) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_gaussianQ_nearUserSnrPDF hMA hp hβA hN0 i).const_mul _
  have hsum (n : ℕ) :
      IntegrableOn (fun γ : ℝ ↦ ∑ i ∈ Finset.range n, term i γ) (Set.Ioi (0 : ℝ)) ∧
        (∫ γ in Set.Ioi (0 : ℝ), ∑ i ∈ Finset.range n, term i γ) =
          ∑ i ∈ Finset.range n, pamBitWeight M_A mA i * pamRayleighFactorQ M_A pA βA N0 l i := by
    induction n with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      refine ⟨ih.1.add (hint_term k), ?_⟩
      rw [integral_add ih.1 (hint_term k), ih.2, integral_const_mul,
        integral_gaussianQ_nearUserSnrPDF hMA hp hβA hN0 k]
  have hexp (γ : ℝ) :
      condPamBitBerA M_A mA γ * nearUserSnrPDF pA βA N0 l γ =
        (2 / (M_A : ℝ)) * ∑ i ∈ Finset.range (pamBitTermCount M_A mA), term i γ := by
    rw [condPamBitBerA_def, mul_assoc, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by dsimp [term]; ring)
  simp_rw [hexp, rayleighPamBitBerA_def]
  rw [integral_const_mul, (hsum (pamBitTermCount M_A mA)).2]

/-- Measure-level near-user PAM bit error expectation: for $M_A \ge 2$, $p_A(l) > 0$,
$\beta_A > 0$, and $N_0 > 0$, integrating `condPamBitBerA M_A mA (nearUserSnr pA N0 l hA)` against
$h_A \sim \mathcal{N}_c(0, \beta_A)$ yields `rayleighPamBitBerA M_A pA βA N0 l mA`. -/
theorem integral_condPamBitBerA_complexGaussian1D {N M_A : ℕ} {pA : Fin N → ℝ}
    {βA N0 : ℝ} {l : Fin N} (hMA : 2 ≤ M_A) (hp : 0 < pA l) (hβA : 0 < βA) (hN0 : 0 < N0)
    (mA : ℕ) :
    (∫ hA : ℂ, condPamBitBerA M_A mA (nearUserSnr pA N0 l hA)
        ∂complexGaussian1D 0 βA) =
      rayleighPamBitBerA M_A pA βA N0 l mA := by
  have hα : 0 < ‖alphaA pA l‖ ^ 2 := by rw [norm_sq_alphaA hp.le]; exact hp
  have hr : 0 < N0 / (‖alphaA pA l‖ ^ 2 * βA) := div_pos hN0 (mul_pos hα hβA)
  have hcont : Continuous (condPamBitBerA M_A mA) := by
    rw [funext (condPamBitBerA_def M_A mA)]; fun_prop
  have hmeas_snr : Measurable (nearUserSnr pA N0 l) := by
    rw [funext (nearUserSnr_def pA N0 l)]; fun_prop
  rw [← MeasureTheory.integral_map hmeas_snr.aemeasurable hcont.aestronglyMeasurable,
    map_nearUserSnr_complexGaussian1D hp hβA hN0,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
  have hcongr :
      EqOn
        (fun γ : ℝ ↦
          (N0 / (‖alphaA pA l‖ ^ 2 * βA) *
            Real.exp (-(N0 / (‖alphaA pA l‖ ^ 2 * βA) * γ))) • condPamBitBerA M_A mA γ)
        (fun γ : ℝ ↦ condPamBitBerA M_A mA γ * nearUserSnrPDF pA βA N0 l γ)
        (Set.Ioi (0 : ℝ)) := fun γ hγ ↦ by
    dsimp only; rw [smul_eq_mul, nearUserSnrPDF_of_nonneg pA βA N0 l hγ.le]; ring_nf
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_condPamBitBerA_nearUserSnrPDF hMA hp hβA hN0 mA]

/-- The Rayleigh-fading $M_A$-PAM bit error probability
$P_{\mathrm{bit}}^A(l) = \frac{1}{\log_2(M_A)} \sum_{m_A = 1}^{\log_2(M_A)}
P_{\mathrm{bit}}^A(l \mid m_A)$ at power level $l$. -/
def levelPamBerA {N : ℕ} (M_A : ℕ) (pA : Fin N → ℝ) (βA N0 : ℝ) (l : Fin N) : ℝ :=
  (Nat.log 2 M_A : ℝ)⁻¹ *
    ∑ mA ∈ Finset.Icc 1 (Nat.log 2 M_A), rayleighPamBitBerA M_A pA βA N0 l mA

/-- Unfolding formula for `levelPamBerA`. -/
theorem levelPamBerA_def {N : ℕ} (M_A : ℕ) (pA : Fin N → ℝ) (βA N0 : ℝ) (l : Fin N) :
    levelPamBerA M_A pA βA N0 l =
      (Nat.log 2 M_A : ℝ)⁻¹ *
        ∑ mA ∈ Finset.Icc 1 (Nat.log 2 M_A), rayleighPamBitBerA M_A pA βA N0 l mA := (rfl)

/-- For $2$-PAM ($M_A = 2$), `levelPamBerA` equals `pamRayleighFactorQ 2 pA βA N0 l 0`. -/
@[simp]
theorem levelPamBerA_two {N : ℕ} (pA : Fin N → ℝ) (βA N0 : ℝ) (l : Fin N) :
    levelPamBerA 2 pA βA N0 l = pamRayleighFactorQ 2 pA βA N0 l 0 := by
  have hlog : Nat.log 2 2 = 1 := by decide
  rw [levelPamBerA_def, hlog, Finset.Icc_self, Finset.sum_singleton, rayleighPamBitBerA_two_one]
  norm_num

/-- For $2$-PAM ($M_A = 2$) with $p_A(l) \ge 0$, $\beta_A \ge 0$, and $N_0 > 0$, `levelPamBerA`
equals $\frac{1}{2}\left(1 - \sqrt{\frac{u_l}{1 + u_l}}\right)$ where
$u_l = p_A(l)\beta_A / N_0$. -/
theorem levelPamBerA_two_eq_of_nonneg {N : ℕ} {pA : Fin N → ℝ} {βA N0 : ℝ} {l : Fin N}
    (hp : 0 ≤ pA l) (hβA : 0 ≤ βA) (hN0 : 0 < N0) :
    levelPamBerA 2 pA βA N0 l =
      (1 - Real.sqrt ((pA l * βA / N0) / (1 + pA l * βA / N0))) / 2 := by
  rw [levelPamBerA_two, pamRayleighFactorQ_def, pamRayleighFactorG_def,
    norm_sq_alphaA hp, pamSpacing_two]; congr 2; congr 1
  have hden1 : N0 + pA l * βA * ((2 * (0 : ℝ) + 1) * 1) ^ 2 ≠ 0 := by positivity
  have hden2 : 1 + pA l * βA / N0 ≠ 0 := by positivity
  field_simp [hN0.ne', hden1, hden2]; ring

/-- The overall approximate bit error ratio
$P_A \approx (1 - P_A^{s_B})\left(\frac{1}{N}\sum_{l=1}^N P_{\mathrm{bit}}^A(l)\right) +
\frac{P_A^{s_B}}{2}$ at the near user $U_A$. -/
def approxBerA {N M_A M_B : ℕ} (pA : Fin N → ℝ) (βA N0 : ℝ) : ℝ :=
  (1 - approxSerAB (M_A := M_A) (M_B := M_B) pA βA N0) *
    ((N : ℝ)⁻¹ * ∑ l : Fin N, levelPamBerA M_A pA βA N0 l) +
    approxSerAB (M_A := M_A) (M_B := M_B) pA βA N0 / 2

/-- Unfolding formula for `approxBerA`. -/
theorem approxBerA_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (βA N0 : ℝ) :
    approxBerA (M_A := M_A) (M_B := M_B) pA βA N0 =
      (1 - approxSerAB (M_A := M_A) (M_B := M_B) pA βA N0) *
        ((N : ℝ)⁻¹ * ∑ l : Fin N, levelPamBerA M_A pA βA N0 l) +
        approxSerAB (M_A := M_A) (M_B := M_B) pA βA N0 / 2 := (rfl)

/-- Strict equal-power Rayleigh BER optimality for $U_A$: for $N = 2$, $M_A = 2$, $\beta_A > 0$,
$N_0 > 0$, $p_A(0) \ge 0$, $p_A(1) \ge 0$, and $p_A(0) \ne p_A(1)$, replacing $p_A$ by the
equal-power profile $l \mapsto (p_A(0) + p_A(1)) / 2$ strictly decreases the average second-stage
Rayleigh BER across the two power levels. -/
theorem avg_levelPamBerA_two_const_lt_of_ne {pA : Fin 2 → ℝ} {βA N0 : ℝ}
    (hβA : 0 < βA) (hN0 : 0 < N0) (hp0 : 0 ≤ pA 0) (hp1 : 0 ≤ pA 1) (hne : pA 0 ≠ pA 1) :
    (2 : ℝ)⁻¹ * ∑ l : Fin 2, levelPamBerA 2 (fun _ : Fin 2 ↦ (pA 0 + pA 1) / 2) βA N0 l <
      (2 : ℝ)⁻¹ * ∑ l : Fin 2, levelPamBerA 2 pA βA N0 l := by
  let u0 : ℝ := pA 0 * βA / N0
  let u1 : ℝ := pA 1 * βA / N0
  let um : ℝ := (u0 + u1) / 2
  have hu0 : 0 ≤ u0 := by positivity
  have hu1 : 0 ≤ u1 := by positivity
  have hpm : 0 ≤ (pA 0 + pA 1) / 2 := by linarith
  have hum_eq : (pA 0 + pA 1) / 2 * βA / N0 = um := by dsimp [um, u0, u1]; ring
  have hu_ne : u0 ≠ u1 := fun h ↦ hne (mul_right_cancel₀ hβA.ne' ((div_left_inj₀ hN0.ne').mp h))
  rw [Fin.sum_univ_two, Fin.sum_univ_two,
    levelPamBerA_two_eq_of_nonneg (pA := fun _ : Fin 2 ↦ (pA 0 + pA 1) / 2) (l := 0)
      hpm hβA.le hN0,
    levelPamBerA_two_eq_of_nonneg (pA := fun _ : Fin 2 ↦ (pA 0 + pA 1) / 2) (l := 1)
      hpm hβA.le hN0,
    levelPamBerA_two_eq_of_nonneg hp0 hβA.le hN0, levelPamBerA_two_eq_of_nonneg hp1 hβA.le hN0,
    hum_eq]
  change (2 : ℝ)⁻¹ * ((1 - Real.sqrt (um / (1 + um))) / 2 +
      (1 - Real.sqrt (um / (1 + um))) / 2) <
    (2 : ℝ)⁻¹ * ((1 - Real.sqrt (u0 / (1 + u0))) / 2 + (1 - Real.sqrt (u1 / (1 + u1))) / 2)
  let a : ℝ := u0 / (1 + u0)
  let b : ℝ := u1 / (1 + u1)
  let c : ℝ := um / (1 + um)
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hc : 0 ≤ c := by positivity
  have hcs : ((Real.sqrt a + Real.sqrt b) / 2) ^ 2 ≤ (a + b) / 2 := by
    have hsq_a : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
    have hsq_b : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
  have hconc : (a + b) / 2 < c := by
    have hd0 : 0 < 1 + u0 := by linarith
    have hd1 : 0 < 1 + u1 := by linarith
    have hdm : 0 < 2 + u0 + u1 := by linarith
    have hdiff : c - (a + b) / 2 =
        (u0 - u1) ^ 2 / (2 * (2 + u0 + u1) * (1 + u0) * (1 + u1)) := by
      dsimp [a, b, c, um]; field_simp [hd0.ne', hd1.ne', hdm.ne']; ring
    have hnum : 0 < (u0 - u1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hu_ne)
    have hpos : 0 < (u0 - u1) ^ 2 / (2 * (2 + u0 + u1) * (1 + u0) * (1 + u1)) := by positivity
    linarith
  have hsqrt_lt : (Real.sqrt a + Real.sqrt b) / 2 < Real.sqrt c := by
    have hsq_lt : ((Real.sqrt a + Real.sqrt b) / 2) ^ 2 < Real.sqrt c ^ 2 := by
      rw [Real.sq_sqrt hc]; exact hcs.trans_lt hconc
    nlinarith [Real.sqrt_nonneg c]
  dsimp [a, b, c] at hsqrt_lt; linarith

/-- For $N = 2$, $M_A = 2$, $\beta_A \ge 0$, $N_0 > 0$, and $p_A(0), p_A(1) \ge 0$, replacing
$p_A$ by the equal-power profile $l \mapsto (p_A(0) + p_A(1)) / 2$ does not increase the average
second-stage Rayleigh BER at $U_A$. -/
theorem avg_levelPamBerA_two_const_le {pA : Fin 2 → ℝ} {βA N0 : ℝ}
    (hβA : 0 ≤ βA) (hN0 : 0 < N0) (hp0 : 0 ≤ pA 0) (hp1 : 0 ≤ pA 1) :
    (2 : ℝ)⁻¹ * ∑ l : Fin 2, levelPamBerA 2 (fun _ : Fin 2 ↦ (pA 0 + pA 1) / 2) βA N0 l ≤
      (2 : ℝ)⁻¹ * ∑ l : Fin 2, levelPamBerA 2 pA βA N0 l := by
  by_cases hne : pA 0 = pA 1
  · have heq : (fun _ : Fin 2 ↦ (pA 0 + pA 1) / 2) = pA := by
      ext l; fin_cases l <;> simp [hne]
    rw [heq]
  · rcases eq_or_lt_of_le hβA with rfl | hβ_pos
    · have hpm : 0 ≤ (pA 0 + pA 1) / 2 := by linarith
      rw [Fin.sum_univ_two, Fin.sum_univ_two,
        levelPamBerA_two_eq_of_nonneg (pA := fun _ : Fin 2 ↦ (pA 0 + pA 1) / 2) (l := 0)
          hpm le_rfl hN0,
        levelPamBerA_two_eq_of_nonneg (pA := fun _ : Fin 2 ↦ (pA 0 + pA 1) / 2) (l := 1)
          hpm le_rfl hN0,
        levelPamBerA_two_eq_of_nonneg hp0 le_rfl hN0,
        levelPamBerA_two_eq_of_nonneg hp1 le_rfl hN0]
      simp
    · exact (avg_levelPamBerA_two_const_lt_of_ne hβ_pos hN0 hp0 hp1 hne).le

end Papers.arxiv_2107_12668
