module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. K. Boahen, T. Katsekpor, K.
   Doku-Amponsah, "Large deviations for spatial telecommunication systems: The boolean
   model", arXiv:2108.11820v1, https://arxiv.org/abs/2108.11820. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.LargeDeviations.PoissonSanov
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2108_11820.Model

import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import all Papers.arxiv_2108_11820.Model

/-!
# Empirical Marked Measure Asymptotics, Marginal LDP, and Errata Disproofs

This module formalizes Section 3 (and Proposition 2.2) of
A. K. Boahen, T. Katsekpor, and K. Doku-Amponsah,
*Large deviations for spatial telecommunication systems: The boolean model* (`arXiv:2108.11820`):

1. **Finite-partition relative entropy** (`cellRelativeEntropy`):
   $H_{\mathrm{cell}}(\eta, \nu) = \sum_{j=1}^n \nu_j \, \mathrm{klFun}(\eta_j / \nu_j)
   = \sum_{j=1}^n [\eta_j \log(\eta_j / \nu_j) + \nu_j - \eta_j]$, with nonnegativity and
   zero-locus characterization.
2. **Poisson cell probability bounds** (`poissonCellProb`, `log_poissonCellProb_bounds`,
   Proposition `\label{lem:first}`): upper and lower bounds on the log-probability of realizing
   target cell counts $k_j$ under perturbed Poisson cell intensities
   $m_j \in [\lambda \nu_j - \varepsilon, \lambda \nu_j + \varepsilon]$.
3. **Stirling asymptotic bounds** (`log_factorial_le_stirling`,
   `log_poissonCellProb_stirling_bounds`, `tendsto_stirlingError_div_zero`,
   Lemma `\label{thm:First}`): two-sided Stirling expansion
   $-\lambda H_{\mathrm{cell}}(\eta, \nu) - \gamma_{\mathrm{hi}}(\lambda) \le
   \log \mathbb{P}(\text{cell counts} = \lambda \eta) \le
   -\lambda H_{\mathrm{cell}}(\eta, \nu) - \gamma_{\mathrm{lo}}(\lambda)$
   with $\gamma_{\mathrm{lo}}(\lambda) / \lambda \to 0$ and
   $\gamma_{\mathrm{hi}}(\lambda) / \lambda \to 0$ as $\lambda \to \infty$.
4. **Bennett Poisson total-count concentration** (`poissonCount_gt_two_mul_le`,
   `tendsto_poissonCount_le_two_mul`, Lemma `\label{lem:LDP1c}`): exponential decay of
   $\mathbb{P}(|I| > 2\lambda)$ and asymptotic probability-$1$ convergence
   $\mathbb{P}(|I| \le 2\lambda) \to 1$ when $\mathbb{E}|I| / \lambda \to c < 2$.
5. **Bridge to `PoissonSanov`** (`empiricalMarkFiniteMeasure_eq_empiricalFiniteMeasureOfTuple`,
   `poissonConfigSampleLaw_eq_poissonTupleSampleLaw`,
   `map_empiricalMarkFiniteMeasure_poissonConfigSampleLaw`,
   `fst_jointBooleanNetworkLaw_eq_poissonEmpiricalLaw`): exact identification of the first
   marginal of `jointBooleanNetworkLaw` and the pushforward of `poissonConfigSampleLaw` with
   `poissonEmpiricalLaw (Real.toNNReal lam⁻¹) Λ`.
6. **Full marginal LDP for $L_1^o$** (`hasLDP_fst_jointBooleanNetworkLaw`,
   `hasLDP_fst_jointBooleanNetworkLaw_nat`,
   `hasLDP_fst_jointBooleanNetworkLaw_real_of_continuousOn`,
   `hasLDP_fst_jointBooleanNetworkLaw_markSpace*`, Lemma `\label{thm:main1}`): full large
   deviation principle on Polish Borel spaces `Z` and `MarkSpace d D` with good rate function
   $\omega \mapsto D_{\mathrm{KL}}(\omega \,\|\, \nu)$ across filter, sequential, and continuous
   $\lambda \to \infty$ parameterizations.
7. **Sharpness and source discrepancy disproofs** (`poissonMeasure_compl_le_two_mul_pos`,
   `not_ae_le_two_mul_poissonMeasure`, `fst_jointBooleanNetworkLaw_mass_gt_two_pos`,
   `not_hasLDP_fst_jointBooleanNetworkLaw_mass_one`,
   `not_hasLDP_fst_jointBooleanNetworkLaw_markSpace_mass_one`,
   `not_hasLDP_fst_jointBooleanNetworkLaw_ballTen_mass_one`): counterexamples showing that
   $|I| \le 2\lambda$ fails almost surely for finite $\lambda$ and that restricting the marginal
   rate function in `\label{thm:main1}` to total mass $\|\omega\| = 1$ fails `HasLDP` whenever
   $\nu \neq 0$.

## Main declarations

- `Papers.arxiv_2108_11820.cellRelativeEntropy`,
  `Papers.arxiv_2108_11820.cellRelativeEntropy_nonneg`,
  `Papers.arxiv_2108_11820.cellRelativeEntropy_eq_zero_iff`
- `Papers.arxiv_2108_11820.poissonCellProb`,
  `Papers.arxiv_2108_11820.log_poissonCellProb_bounds`
- `Papers.arxiv_2108_11820.log_poissonCellProb_stirling_bounds`,
  `Papers.arxiv_2108_11820.tendsto_stirlingError_div_zero`
- `Papers.arxiv_2108_11820.poissonCount_gt_two_mul_le`,
  `Papers.arxiv_2108_11820.tendsto_poissonCount_le_two_mul`
- `Papers.arxiv_2108_11820.map_empiricalMarkFiniteMeasure_poissonConfigSampleLaw`,
  `Papers.arxiv_2108_11820.fst_jointBooleanNetworkLaw_eq_poissonEmpiricalLaw`
- `Papers.arxiv_2108_11820.hasLDP_fst_jointBooleanNetworkLaw`,
  `Papers.arxiv_2108_11820.hasLDP_fst_jointBooleanNetworkLaw_nat`,
  `Papers.arxiv_2108_11820.hasLDP_fst_jointBooleanNetworkLaw_real_of_continuousOn`,
  `Papers.arxiv_2108_11820.hasLDP_fst_jointBooleanNetworkLaw_markSpace`,
  `Papers.arxiv_2108_11820.hasLDP_fst_jointBooleanNetworkLaw_markSpace_nat`,
  `Papers.arxiv_2108_11820.hasLDP_fst_jointBooleanNetworkLaw_markSpace_real_of_continuousOn`
- `Papers.arxiv_2108_11820.poissonMeasure_compl_le_two_mul_pos`,
  `Papers.arxiv_2108_11820.not_ae_le_two_mul_poissonMeasure`,
  `Papers.arxiv_2108_11820.fst_jointBooleanNetworkLaw_mass_gt_two_pos`,
  `Papers.arxiv_2108_11820.not_hasLDP_fst_jointBooleanNetworkLaw_mass_one`,
  `Papers.arxiv_2108_11820.not_hasLDP_fst_jointBooleanNetworkLaw_markSpace_mass_one`,
  `Papers.arxiv_2108_11820.not_hasLDP_fst_jointBooleanNetworkLaw_ballTen_mass_one`

## Source correspondence

- `main.tex`:
  - Proposition (`\label{lem:first}`, `main.tex:384-393`): `poissonCellProb`,
    `log_poissonCellProb_bounds`.
  - Lemma (`\label{thm:First}`, `main.tex:451-513`): `cellRelativeEntropy`,
    `log_poissonCellProb_stirling_bounds`, `tendsto_stirlingError_div_zero`.
  - Lemma (`\label{lem:LDP1c}`, `main.tex:515-532`): `poissonCount_gt_two_mul_le`,
    `tendsto_poissonCount_le_two_mul`, and disproofs of the finite-$\lambda$ a.s. wording.
  - Lemma (`\label{thm:main1}`, `main.tex:534-544`): `hasLDP_fst_jointBooleanNetworkLaw*`,
    `not_hasLDP_fst_jointBooleanNetworkLaw_*_mass_one`.

## Formalization Notes

- `Lemma \label{lem:LDP1c}` (`main.tex:518`) infers $|I| \le 2\lambda$ almost surely for large
  $\lambda$ from $\lim_{\lambda \to \infty} \mathbb{P}(|I| \le 2\lambda) = 1$; in fact every
  Poisson count distribution with mean $m > 0$ assigns strictly positive probability to integers
  $k > 2\lambda$ (`poissonMeasure_compl_le_two_mul_pos`, `not_ae_le_two_mul_poissonMeasure`,
  `fst_jointBooleanNetworkLaw_mass_gt_two_pos`).
- `Lemma \label{thm:main1}` (`main.tex:539`) restricts the rate function $I_1(\omega)$ for $L_1^o$
  to measures satisfying $\|\omega\| = 1$; because $L_1^o$ is a scaled Poisson empirical measure
  rather than a normalized empirical measure, the true rate function is the unnormalized
  relative entropy $\omega \mapsto D_{\mathrm{KL}}(\omega \,\|\, \nu)$ on `FiniteMeasure`, and the
  mass-`1` restriction fails `HasLDP` whenever $\nu \neq 0$
  (`not_hasLDP_fst_jointBooleanNetworkLaw_mass_one`,
  `not_hasLDP_fst_jointBooleanNetworkLaw_ballTen_mass_one`).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
  Topology
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2108_11820

/-! ### 1. Finite-partition relative entropy -/

section CellEntropy

/-- Relative entropy
$H_{\mathrm{cell}}(\eta, \nu) = \sum_{j=1}^n \nu_j \, \mathrm{klFun}(\eta_j / \nu_j)$
between finite-partition weight vectors $\eta, \nu \in \mathbb{R}^n$. -/
def cellRelativeEntropy {n : ℕ} (eta nu : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, nu j * klFun (eta j / nu j)

/-- Definitional expansion of `cellRelativeEntropy`. -/
theorem cellRelativeEntropy_def {n : ℕ} (eta nu : Fin n → ℝ) :
    cellRelativeEntropy eta nu = ∑ j : Fin n, nu j * klFun (eta j / nu j) := by rfl

/-- Explicit logarithmic expansion of `cellRelativeEntropy` when every reference cell has
positive mass $\nu_j > 0$. -/
theorem cellRelativeEntropy_eq_sum_log {n : ℕ} {eta nu : Fin n → ℝ} (hnu : ∀ j, 0 < nu j) :
    cellRelativeEntropy eta nu =
      ∑ j : Fin n, (eta j * Real.log (eta j / nu j) + nu j - eta j) := by
  rw [cellRelativeEntropy_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hne : nu j ≠ 0 := (hnu j).ne'
  rw [klFun_apply]
  field_simp [hne]

/-- Nonnegativity of `cellRelativeEntropy` for nonnegative cell weights. -/
theorem cellRelativeEntropy_nonneg {n : ℕ} {eta nu : Fin n → ℝ}
    (heta : ∀ j, 0 ≤ eta j) (hnu : ∀ j, 0 ≤ nu j) :
    0 ≤ cellRelativeEntropy eta nu := by
  rw [cellRelativeEntropy_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (hnu j) (klFun_nonneg (div_nonneg (heta j) (hnu j)))

/-- `cellRelativeEntropy` vanishes iff $\eta_j = \nu_j$ on every cell with $\nu_j > 0$. -/
theorem cellRelativeEntropy_eq_zero_iff {n : ℕ} {eta nu : Fin n → ℝ}
    (heta : ∀ j, 0 ≤ eta j) (hnu : ∀ j, 0 ≤ nu j) :
    cellRelativeEntropy eta nu = 0 ↔ ∀ j, nu j = 0 ∨ eta j = nu j := by
  rw [cellRelativeEntropy_def, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
    mul_nonneg (hnu j) (klFun_nonneg (div_nonneg (heta j) (hnu j))))]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ ?_⟩
  · have hj := h j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hj with h0 | hkl
    · exact Or.inl h0
    · right
      have hdiv : eta j / nu j = 1 :=
        (klFun_eq_zero_iff (div_nonneg (heta j) (hnu j))).mp hkl
      by_cases hnu0 : nu j = 0
      · simp [hnu0] at hdiv
      · exact (div_eq_one_iff_eq hnu0).mp hdiv
  · rcases h j with h0 | heq
    · simp [h0]
    · by_cases hnu0 : nu j = 0
      · simp [hnu0]
      · simp [heq, div_self hnu0, klFun_one]

end CellEntropy

/-! ### 2. Poisson cell probability bounds (Proposition `\label{lem:first}`) -/

section PoissonCellBounds

/-- Joint Poisson probability $\prod_{j : \mathrm{Fin}\, n} e^{-m_j} m_j^{k_j} / k_j!$ of
realizing cell counts $k_j$ under independent cell intensities $m_j$. -/
def poissonCellProb {n : ℕ} (m : Fin n → ℝ) (k : Fin n → ℕ) : ℝ :=
  ∏ j : Fin n, Real.exp (-m j) * (m j) ^ (k j) / (k j)!

/-- Definitional expansion of `poissonCellProb`. -/
theorem poissonCellProb_def {n : ℕ} (m : Fin n → ℝ) (k : Fin n → ℕ) :
    poissonCellProb m k = ∏ j : Fin n, Real.exp (-m j) * (m j) ^ (k j) / (k j)! := by rfl

/-- Positivity of `poissonCellProb` when all cell intensities $m_j > 0$. -/
theorem poissonCellProb_pos {n : ℕ} {m : Fin n → ℝ} (hm : ∀ j, 0 < m j) (k : Fin n → ℕ) :
    0 < poissonCellProb m k := by
  rw [poissonCellProb_def]
  refine Finset.prod_pos fun j _ ↦ ?_
  have hmj := hm j
  positivity

/-- Logarithm of `poissonCellProb` as a sum over partition cells. -/
theorem log_poissonCellProb_eq_sum {n : ℕ} {m : Fin n → ℝ} (hm : ∀ j, 0 < m j) (k : Fin n → ℕ) :
    Real.log (poissonCellProb m k) =
      ∑ j : Fin n, (-m j + (k j : ℝ) * Real.log (m j) - Real.log ((k j)!)) := by
  rw [poissonCellProb_def, Real.log_prod (fun j _ ↦ by have hmj := hm j; positivity)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmj := hm j
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow]

/-- **Proposition (`\label{lem:first}`, Section 2.1)**: if each Poisson cell intensity $m_j$
satisfies $a_j - \varepsilon \le m_j \le a_j + \varepsilon$ with $0 < a_j - \varepsilon$, then
$\log \mathbb{P}(\text{counts} = k)$ is sandwiched between the perturbed Poisson log-probabilities.
-/
theorem log_poissonCellProb_bounds {n : ℕ} {m a : Fin n → ℝ} {eps : ℝ}
    (hlo_pos : ∀ j, 0 < a j - eps)
    (hlo : ∀ j, a j - eps ≤ m j)
    (hhi : ∀ j, m j ≤ a j + eps)
    (k : Fin n → ℕ) :
    ∑ j : Fin n, Real.log (Real.exp (-(a j + eps)) * (a j - eps) ^ (k j) / (k j)!) ≤
      Real.log (poissonCellProb m k) ∧
    Real.log (poissonCellProb m k) ≤
      ∑ j : Fin n, Real.log (Real.exp (-(a j - eps)) * (a j + eps) ^ (k j) / (k j)!) := by
  have hm_pos : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (hlo_pos j) (hlo j)
  have hhi_pos : ∀ j, 0 < a j + eps := fun j ↦ lt_of_lt_of_le (hm_pos j) (hhi j)
  rw [poissonCellProb_def, Real.log_prod (fun j _ ↦ by have hmj := hm_pos j; positivity)]
  refine ⟨Finset.sum_le_sum fun j _ ↦ ?_, Finset.sum_le_sum fun j _ ↦ ?_⟩
  · have h1 := hlo_pos j
    have h2 := hm_pos j
    have h3 := hhi_pos j
    refine Real.log_le_log (by positivity) ?_
    gcongr
    · linarith [hhi j]
    · exact hlo j
  · have h1 := hlo_pos j
    have h2 := hm_pos j
    have h3 := hhi_pos j
    refine Real.log_le_log (by positivity) ?_
    gcongr
    · linarith [hlo j]
    · exact hhi j

end PoissonCellBounds

/-! ### 3. Stirling asymptotic bounds (Lemma `\label{thm:First}`) -/

section StirlingAsymptotics

/-- Telescoping Robbins remainder bound on `log (stirlingSeq (m + 1))`. -/
private lemma log_stirlingSeq_sub_le (m N : ℕ) :
    Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 1 + N)) ≤
      1 / (12 * ((m : ℝ) + 1)) - 1 / (12 * ((m : ℝ) + 1 + (N : ℝ))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hd := Stirling.log_stirlingSeq_sdiff_le (m + 1 + N)
    have hidx : m + 1 + N + 1 = m + 1 + (N + 1) := by omega
    rw [hidx] at hd
    have hc1 : ((m + 1 + N : ℕ) : ℝ) = (m : ℝ) + 1 + (N : ℝ) := by push_cast; ring
    have hc2 : ((m + 1 + N : ℕ) : ℝ) + 1 = (m : ℝ) + 1 + ((N : ℝ) + 1) := by push_cast; ring
    have ha : 0 < (m : ℝ) + 1 + (N : ℝ) := by positivity
    have hb : 0 < (m : ℝ) + 1 + ((N : ℝ) + 1) := by positivity
    have htele : 1 / (12 * ((m + 1 + N : ℕ) : ℝ) * (((m + 1 + N : ℕ) : ℝ) + 1)) =
        1 / (12 * ((m : ℝ) + 1 + (N : ℝ))) - 1 / (12 * ((m : ℝ) + 1 + ((N : ℝ) + 1))) := by
      rw [hc2, hc1]
      field_simp [ha.ne', hb.ne']
      ring
    have hcastN : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    rw [hcastN]
    linarith

/-- Robbins' remainder bound on `log (stirlingSeq (m + 1))`:
`log (stirlingSeq (m + 1)) ≤ log (√π) + 1 / (12 * (m + 1))`. -/
private lemma log_stirlingSeq_succ_le (m : ℕ) :
    Real.log (Stirling.stirlingSeq (m + 1)) ≤
      Real.log (Real.sqrt Real.pi) + 1 / (12 * ((m : ℝ) + 1)) := by
  have hstep : ∀ N : ℕ,
      Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 1 + N)) ≤
        1 / (12 * ((m : ℝ) + 1)) := fun N ↦ by
    have hpos : 0 ≤ 1 / (12 * ((m : ℝ) + 1 + (N : ℝ))) := by positivity
    linarith [log_stirlingSeq_sub_le m N]
  have htend : Tendsto (fun N : ℕ ↦ Real.log (Stirling.stirlingSeq (m + 1 + N)))
      atTop (𝓝 (Real.log (Real.sqrt Real.pi))) := by
    have hshift : Tendsto (fun N : ℕ ↦ Stirling.stirlingSeq (m + 1 + N))
        atTop (𝓝 (Real.sqrt Real.pi)) := by
      have h1 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat (m + 1))
      refine h1.congr fun N ↦ by simp [Nat.add_comm]
    exact (Real.continuousAt_log (by positivity)).tendsto.comp hshift
  have hlim : Tendsto (fun N : ℕ ↦
      Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 1 + N)))
      atTop (𝓝 (Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Real.sqrt Real.pi))) :=
    tendsto_const_nhds.sub htend
  have hbound := le_of_tendsto_of_tendsto' hlim tendsto_const_nhds hstep
  linarith

/-- Robbins' logarithmic factorial upper bound for positive integers $k \ge 1$:
$\log(k!) \le k \log k - k + \frac{1}{2}\log k + \frac{1}{2}\log(2\pi) + \frac{1}{12 k}$. -/
theorem log_factorial_le_stirling {k : ℕ} (hk : k ≠ 0) :
    Real.log (k !) ≤ (k : ℝ) * Real.log k - (k : ℝ) + Real.log k / 2 +
      Real.log (2 * Real.pi) / 2 + 1 / (12 * (k : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hlog := Stirling.log_stirlingSeq_formula (m + 1)
  have hst := log_stirlingSeq_succ_le m
  have hk_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hlog_div : Real.log (((m + 1 : ℕ) : ℝ) / Real.exp 1) =
      Real.log (m + 1 : ℕ) - 1 := by
    rw [Real.log_div hk_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have hlog_two : Real.log (2 * ((m + 1 : ℕ) : ℝ)) =
      Real.log 2 + Real.log (m + 1 : ℕ) :=
    Real.log_mul two_ne_zero hk_pos.ne'
  have hlog_sqrt : Real.log (Real.sqrt Real.pi) = Real.log Real.pi / 2 :=
    Real.log_sqrt Real.pi_pos.le
  have hlog_2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul two_ne_zero Real.pi_pos.ne'
  rw [hlog, hlog_div, hlog_two] at hst
  rw [hlog_sqrt, hcast] at hst
  rw [hlog_2pi, hcast]
  linarith

/-- **Lemma (`\label{thm:First}`, Section 3)**: for $\lambda > 0$, positive reference cell
masses $\nu_j > 0$, positive target cell masses $\eta_j > 0$, and integer cell counts
$k_j = \lambda \eta_j$,
$$-\lambda H_{\mathrm{cell}}(\eta, \nu) - \gamma_{\mathrm{hi}}(\lambda) \le
\log \mathbb{P}(\text{counts} = k) \le
-\lambda H_{\mathrm{cell}}(\eta, \nu) - \gamma_{\mathrm{lo}}(\lambda)$$
where $\gamma_{\mathrm{lo}}(\lambda) = \sum_j \frac{\log(\lambda \eta_j) + \log(2\pi)}{2}$ and
$\gamma_{\mathrm{hi}}(\lambda) = \gamma_{\mathrm{lo}}(\lambda) +
\sum_j \frac{1}{12 \lambda \eta_j}$. -/
theorem log_poissonCellProb_stirling_bounds {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {eta nu : Fin n → ℝ} (heta : ∀ j, 0 < eta j) (hnu : ∀ j, 0 < nu j)
    {k : Fin n → ℕ} (hk : ∀ j, (k j : ℝ) = lam * eta j) :
    -lam * cellRelativeEntropy eta nu -
      ∑ j : Fin n, ((Real.log (lam * eta j) + Real.log (2 * Real.pi)) / 2 +
        1 / (12 * (lam * eta j))) ≤
      Real.log (poissonCellProb (fun j ↦ lam * nu j) k) ∧
    Real.log (poissonCellProb (fun j ↦ lam * nu j) k) ≤
      -lam * cellRelativeEntropy eta nu -
        ∑ j : Fin n, (Real.log (lam * eta j) + Real.log (2 * Real.pi)) / 2 := by
  have hm : ∀ j, 0 < lam * nu j := fun j ↦ mul_pos hlam (hnu j)
  have hk_ne : ∀ j, k j ≠ 0 := fun j h0 ↦ by
    have h1 := hk j
    rw [h0, Nat.cast_zero] at h1
    linarith [mul_pos hlam (heta j)]
  rw [log_poissonCellProb_eq_sum hm k, cellRelativeEntropy_eq_sum_log hnu]
  have hcell_id : ∀ j : Fin n,
      -(lam * nu j) + (k j : ℝ) * Real.log (lam * nu j) -
        ((k j : ℝ) * Real.log (k j) - (k j : ℝ) + Real.log (k j) / 2 +
          Real.log (2 * Real.pi) / 2) =
      -lam * (eta j * Real.log (eta j / nu j) + nu j - eta j) -
        (Real.log (lam * eta j) + Real.log (2 * Real.pi)) / 2 := by
    intro j
    have hkj : (k j : ℝ) = lam * eta j := hk j
    have hetaj : 0 < eta j := heta j
    have hnuj : 0 < nu j := hnu j
    rw [hkj, Real.log_mul hlam.ne' hnuj.ne', Real.log_mul hlam.ne' hetaj.ne',
      Real.log_div hetaj.ne' hnuj.ne']
    ring
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_le_sum fun j _ ↦ ?_, Finset.sum_le_sum fun j _ ↦ ?_⟩
  · have hub := log_factorial_le_stirling (hk_ne j)
    have hid := hcell_id j
    have hkj : (k j : ℝ) = lam * eta j := hk j
    rw [hkj] at hub hid
    rw [hkj]
    linarith
  · have hlb := Stirling.le_log_factorial_stirling (hk_ne j)
    have hid := hcell_id j
    linarith

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ j ∈ s, Tendsto (f j) atTop (𝓝 0)) :
    Tendsto (fun x ↦ ∑ j ∈ s, f j x) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Both Stirling error terms satisfy $\gamma(\lambda) / \lambda \to 0$ as $\lambda \to \infty$
(`Lemma \label{thm:First}`). -/
theorem tendsto_stirlingError_div_zero {n : ℕ} {eta : Fin n → ℝ} (heta : ∀ j, 0 < eta j) :
    Tendsto (fun lam : ℝ ↦
      (∑ j : Fin n, (Real.log (lam * eta j) + Real.log (2 * Real.pi)) / 2) / lam)
      atTop (𝓝 0) ∧
    Tendsto (fun lam : ℝ ↦
      (∑ j : Fin n, ((Real.log (lam * eta j) + Real.log (2 * Real.pi)) / 2 +
        1 / (12 * (lam * eta j)))) / lam)
      atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun lam : ℝ ↦ Real.log lam / lam) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hcell_lo : ∀ j : Fin n,
      Tendsto (fun lam : ℝ ↦ ((Real.log (lam * eta j) + Real.log (2 * Real.pi)) / 2) / lam)
        atTop (𝓝 0) := by
    intro j
    have hetaj := heta j
    have h1 : Tendsto (fun lam : ℝ ↦
        (Real.log lam / lam + (Real.log (eta j) + Real.log (2 * Real.pi)) / lam) / 2)
        atTop (𝓝 0) := by
      have hc : Tendsto (fun _ : ℝ ↦ Real.log (eta j) + Real.log (2 * Real.pi))
          atTop (𝓝 (Real.log (eta j) + Real.log (2 * Real.pi))) := tendsto_const_nhds
      simpa using (hlog_div.add (hc.div_atTop tendsto_id)).div_const 2
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [Real.log_mul hlam.ne' hetaj.ne']
    ring
  have hlo : Tendsto (fun lam : ℝ ↦
      (∑ j : Fin n, (Real.log (lam * eta j) + Real.log (2 * Real.pi)) / 2) / lam)
      atTop (𝓝 0) := by
    have hs := tendsto_finset_sum_zero (Finset.univ : Finset (Fin n)) (fun j _ ↦ hcell_lo j)
    refine hs.congr fun lam ↦ by rw [Finset.sum_div]
  refine ⟨hlo, ?_⟩
  have hinv : Tendsto (fun lam : ℝ ↦
      (∑ j : Fin n, 1 / (12 * (lam * eta j))) / lam) atTop (𝓝 0) := by
    have hcell_inv : ∀ j : Fin n,
        Tendsto (fun lam : ℝ ↦ (1 / (12 * (lam * eta j))) / lam) atTop (𝓝 0) := by
      intro j
      have hetaj := heta j
      have hc : Tendsto (fun _ : ℝ ↦ (1 : ℝ) / (12 * eta j))
          atTop (𝓝 (1 / (12 * eta j))) := tendsto_const_nhds
      have h0 : Tendsto (fun lam : ℝ ↦ (1 / (12 * eta j)) / lam / lam) atTop (𝓝 0) := by
        simpa using (hc.div_atTop tendsto_id).div_atTop tendsto_id
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      field_simp [hlam.ne', hetaj.ne']
    have hs := tendsto_finset_sum_zero (Finset.univ : Finset (Fin n)) (fun j _ ↦ hcell_inv j)
    refine hs.congr fun lam ↦ by rw [Finset.sum_div]
  have hsum := hlo.add hinv
  rw [add_zero] at hsum
  refine hsum.congr fun lam ↦ ?_
  rw [← add_div, ← Finset.sum_add_distrib]

end StirlingAsymptotics

/-! ### 4. Bennett Poisson total-count tail bound (Lemma `\label{lem:LDP1c}`) -/

section PoissonTotalCount

/-- **Bennett Poisson point-count tail bound**: for a Poisson random variable with mean
$m > 0$ satisfying $m \le 2\lambda$,
$\mathbb{P}(|I| \ge 2\lambda) \le \exp(-m \cdot \mathrm{bennettRate}((2\lambda - m) / m))$. -/
theorem poissonCount_gt_two_mul_le {m : ℝ≥0} (hm : 0 < m) {lam : ℝ} (hmlam : (m : ℝ) ≤ 2 * lam) :
    (poissonMeasure m).real {k : ℕ | 2 * lam ≤ (k : ℝ)} ≤
      Real.exp (-(m : ℝ) * bennettRate ((2 * lam - (m : ℝ)) / (m : ℝ))) := by
  have heq : {k : ℕ | 2 * lam ≤ (k : ℝ)} =
      {k : ℕ | 2 * lam - (m : ℝ) ≤ (k : ℝ) - (m : ℝ)} := by
    ext k
    simp only [mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact poissonMeasure_real_sub_ge_le hm (by linarith)

/-- **Lemma (`\label{lem:LDP1c}`, Section 3)**: if the expected Poisson point count $m(\lambda) > 0$
satisfies $m(\lambda) / \lambda \to c$ with $c < 2$ (e.g. $c = 1$), then
$\lim_{\lambda \to \infty} \mathbb{P}(|I| \le 2\lambda) = 1$. -/
theorem tendsto_poissonCount_le_two_mul {m : ℝ → ℝ≥0} {c : ℝ}
    (hm_pos : ∀ᶠ lam in atTop, 0 < m lam)
    (hm_lim : Tendsto (fun lam ↦ (m lam : ℝ) / lam) atTop (𝓝 c))
    (hc : c < 2) :
    Tendsto (fun lam ↦ (poissonMeasure (m lam)).real {k : ℕ | (k : ℝ) ≤ 2 * lam})
      atTop (𝓝 1) := by
  let c' : ℝ := (c + 2) / 2
  have hc_lt : c < c' := by dsimp only [c']; linarith
  have hc'_lt : c' < 2 := by dsimp only [c']; linarith
  have h_compl : Tendsto (fun lam ↦ (poissonMeasure (m lam)).real {k : ℕ | 2 * lam < (k : ℝ)})
      atTop (𝓝 0) := by
    by_cases hc'_pos : 0 < c'
    · let u₀ : ℝ := (2 - c') / c'
      have hu₀ : 0 < u₀ := div_pos (by linarith) hc'_pos
      have hr₀ : 0 < bennettRate u₀ := bennettRate_pos hu₀
      have h_exp0 : Tendsto (fun lam : ℝ ↦ Real.exp (-((c' * bennettRate u₀) * lam)))
          atTop (𝓝 0) := by
        have hpos : 0 < c' * bennettRate u₀ := by positivity
        have hlin : Tendsto (fun lam : ℝ ↦ -((c' * bennettRate u₀) * lam)) atTop atBot :=
          Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hpos)
        exact Real.tendsto_exp_atBot.comp hlin
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_exp0
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      filter_upwards [hm_pos, eventually_gt_atTop (0 : ℝ),
        hm_lim.eventually (eventually_lt_nhds hc_lt)] with lam hmp hlam hratio
      have hm_le : (m lam : ℝ) ≤ c' * lam := ((div_lt_iff₀ hlam).mp hratio).le
      have hsub : {k : ℕ | 2 * lam < (k : ℝ)} ⊆ {k : ℕ | 2 * lam ≤ (k : ℝ)} :=
        fun _ hk ↦ le_of_lt (show 2 * lam < _ from hk)
      have heq2 : {k : ℕ | 2 * lam ≤ (k : ℝ)} =
          {k : ℕ | 2 * lam - (m lam : ℝ) ≤ (k : ℝ) - (m lam : ℝ)} := by
        ext k; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
      have h_markov : (poissonMeasure (m lam)).real {k : ℕ | 2 * lam ≤ (k : ℝ)} ≤
          Real.exp (-((c' * bennettRate u₀) * lam)) := by
        calc (poissonMeasure (m lam)).real {k : ℕ | 2 * lam ≤ (k : ℝ)}
            ≤ Real.exp (-Real.log (1 + u₀) * (2 * lam - (m lam : ℝ))) *
                mgf (fun k : ℕ ↦ (k : ℝ) - (m lam : ℝ)) (poissonMeasure (m lam))
                  (Real.log (1 + u₀)) := by
              rw [heq2]
              exact measure_ge_le_exp_mul_mgf _ (Real.log_nonneg (by linarith))
                (integrable_exp_mul_sub_poissonMeasure _ _)
          _ = Real.exp (-Real.log (1 + u₀) * (2 * lam - (m lam : ℝ)) +
                (m lam : ℝ) * bennettPhi (Real.log (1 + u₀))) := by
              rw [mgf_sub_poissonMeasure, ← Real.exp_add]
          _ ≤ Real.exp (-((c' * bennettRate u₀) * lam)) := by
              refine Real.exp_le_exp.mpr ?_
              have hphi : bennettPhi (Real.log (1 + u₀)) = u₀ - Real.log (1 + u₀) := by
                rw [bennettPhi_def, Real.exp_log (by linarith)]
                ring
              rw [hphi, bennettRate_def]
              have h1 : (m lam : ℝ) * u₀ ≤ (c' * lam) * u₀ :=
                mul_le_mul_of_nonneg_right hm_le hu₀.le
              have h2 : c' * u₀ = 2 - c' := by
                dsimp only [u₀]; field_simp [hc'_pos.ne']
              have h_alg : -Real.log (1 + u₀) * (2 * lam - (m lam : ℝ)) +
                  (m lam : ℝ) * (u₀ - Real.log (1 + u₀)) =
                  -(c' * ((1 + u₀) * Real.log (1 + u₀) - u₀) * lam) +
                    ((m lam : ℝ) * u₀ - (c' * lam) * u₀) := by
                linear_combination lam * Real.log (1 + u₀) * h2
              linarith
      exact (measureReal_mono hsub).trans h_markov
    · push Not at hc'_pos
      have h_exp0 : Tendsto (fun lam : ℝ ↦ Real.exp (-((bennettRate 1) * lam))) atTop (𝓝 0) := by
        have hlin : Tendsto (fun lam : ℝ ↦ -((bennettRate 1) * lam)) atTop atBot :=
          Filter.tendsto_neg_atTop_atBot.comp
            (tendsto_id.const_mul_atTop (bennettRate_pos zero_lt_one))
        exact Real.tendsto_exp_atBot.comp hlin
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_exp0
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      filter_upwards [hm_pos, eventually_gt_atTop (0 : ℝ),
        hm_lim.eventually (eventually_lt_nhds hc_lt)] with lam hmp hlam hratio
      have hm_le : (m lam : ℝ) ≤ c' * lam := ((div_lt_iff₀ hlam).mp hratio).le
      have hm_nonpos : (m lam : ℝ) ≤ 0 :=
        hm_le.trans (mul_nonpos_of_nonpos_of_nonneg hc'_pos hlam.le)
      exfalso
      linarith [NNReal.coe_pos.mpr hmp]
  have h_one : Tendsto (fun lam ↦ 1 - (poissonMeasure (m lam)).real {k : ℕ | 2 * lam < (k : ℝ)})
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h_compl
  refine h_one.congr' ?_
  filter_upwards with lam
  have hcompl_eq : {k : ℕ | (k : ℝ) ≤ 2 * lam}ᶜ = {k : ℕ | 2 * lam < (k : ℝ)} := by
    ext k; simp [not_le]
  have hsum := measureReal_compl (μ := poissonMeasure (m lam))
    (s := {k : ℕ | (k : ℝ) ≤ 2 * lam})
    (measurableSet_le measurable_from_top measurable_const)
  rw [hcompl_eq, probReal_univ] at hsum
  linarith

end PoissonTotalCount

/-! ### 5. Bridge between `Model` and `PoissonSanov` -/

section ModelPoissonBridge

variable {Z : Type*} [MeasurableSpace Z]

private lemma ofReal_eq_coe_toNNReal (x : ℝ) :
    ENNReal.ofReal x = ((Real.toNNReal x : ℝ≥0) : ℝ≥0∞) := by
  rcases le_or_gt 0 x with h | h
  · conv_lhs => rw [← Real.coe_toNNReal x h]
    rw [ENNReal.ofReal_coe_nnreal]
  · rw [ENNReal.ofReal_of_nonpos h.le, Real.toNNReal_of_nonpos h.le, ENNReal.coe_zero]

private lemma nonempty_of_finiteMeasure_ne_zero' {Λ : FiniteMeasure Z} (hΛ : Λ ≠ 0) :
    Nonempty Z := by
  by_contra hempty
  have _ : IsEmpty Z := not_nonempty_iff.mp hempty
  refine hΛ (FiniteMeasure.eq_of_forall_toMeasure_apply_eq _ _ fun s _ ↦ ?_)
  rw [Set.eq_empty_of_isEmpty s]
  simp

private lemma jointBooleanNetworkLaw_zero (lam : ℝ)
    {p : Z → Z → ℝ} (hp : Measurable (Function.uncurry p)) :
    jointBooleanNetworkLaw lam (0 : FiniteMeasure Z) hp = Measure.dirac (0, 0) := by
  change (let _ := Classical.propDecidable ((0 : FiniteMeasure Z) = 0);
    if hΛ : (0 : FiniteMeasure Z) = 0 then Measure.dirac (0, 0)
    else have _ : Nonempty Z := nonempty_of_finiteMeasure_ne_zero' hΛ
      jointBooleanSampleLaw lam (0 : FiniteMeasure Z).mass
        ((0 : FiniteMeasure Z).normalize : Measure Z) hp) = Measure.dirac (0, 0)
  dsimp only
  split_ifs with h'
  · rfl
  · exact absurd rfl h'

private lemma jointBooleanNetworkLaw_ne_zero (lam : ℝ) {Λ : FiniteMeasure Z} (hΛ : Λ ≠ 0)
    [Nonempty Z] {p : Z → Z → ℝ} (hp : Measurable (Function.uncurry p)) :
    jointBooleanNetworkLaw lam Λ hp =
      jointBooleanSampleLaw lam Λ.mass (Λ.normalize : Measure Z) hp := by
  change (let _ := Classical.propDecidable (Λ = 0);
    if hΛ' : Λ = 0 then Measure.dirac (0, 0)
    else have _ : Nonempty Z := nonempty_of_finiteMeasure_ne_zero' hΛ'
      jointBooleanSampleLaw lam Λ.mass (Λ.normalize : Measure Z) hp) = _
  dsimp only
  split_ifs with h'
  · exact absurd h' hΛ
  · rfl

/-- `Real.toNNReal lam⁻¹` coincides unconditionally with `invSpeedReal lam`. -/
theorem toNNReal_inv_eq_invSpeedReal (lam : ℝ) :
    Real.toNNReal lam⁻¹ = invSpeedReal lam := by
  rw [Real.toNNReal_inv, invSpeedReal_def]

/-- `empiricalMarkFiniteMeasure` coincides with `empiricalFiniteMeasureOfTuple` at scale
`Real.toNNReal lam⁻¹`. -/
theorem empiricalMarkFiniteMeasure_eq_empiricalFiniteMeasureOfTuple
    (lam : ℝ) (k : ℕ) (z : ℕ → Z) :
    empiricalMarkFiniteMeasure lam k z =
      empiricalFiniteMeasureOfTuple (Real.toNNReal lam⁻¹) k z := by
  apply FiniteMeasure.toMeasure_injective
  rw [empiricalMarkFiniteMeasure_toMeasure, empiricalFiniteMeasureOfTuple_toMeasure,
    ofReal_eq_coe_toNNReal]

/-- `poissonConfigSampleLaw` equals `poissonTupleSampleLaw`. -/
theorem poissonConfigSampleLaw_eq_poissonTupleSampleLaw (r : ℝ≥0) (Q : Measure Z) :
    poissonConfigSampleLaw r Q = poissonTupleSampleLaw r Q := by
  rw [poissonTupleSampleLaw_def]
  rfl

/-- Pushforward of `poissonConfigSampleLaw r Q` along `empiricalMarkFiniteMeasure` equals
`poissonEmpiricalLaw (Real.toNNReal lam⁻¹) (r • Q.toProbabilityMeasure.toFiniteMeasure)`. -/
theorem map_empiricalMarkFiniteMeasure_poissonConfigSampleLaw (lam : ℝ) (r : ℝ≥0)
    (Q : Measure Z) [IsProbabilityMeasure Q] :
    (poissonConfigSampleLaw r Q).map
        (fun cfg : ℕ × (ℕ → Z) ↦ empiricalMarkFiniteMeasure lam cfg.1 cfg.2) =
      poissonEmpiricalLaw (Real.toNNReal lam⁻¹)
        (r • Q.toProbabilityMeasure.toFiniteMeasure) := by
  simp_rw [empiricalMarkFiniteMeasure_eq_empiricalFiniteMeasureOfTuple]
  rw [poissonConfigSampleLaw_eq_poissonTupleSampleLaw,
    poissonEmpiricalLaw_eq_map_poissonTupleSampleLaw]

/-- The first marginal of `jointBooleanNetworkLaw lam Λ hp` coincides with
`poissonEmpiricalLaw (Real.toNNReal lam⁻¹) Λ`. -/
theorem fst_jointBooleanNetworkLaw_eq_poissonEmpiricalLaw (lam : ℝ) (Λ : FiniteMeasure Z)
    {p : Z → Z → ℝ} (hp : Measurable (Function.uncurry p)) :
    (jointBooleanNetworkLaw lam Λ hp).fst =
      poissonEmpiricalLaw (Real.toNNReal lam⁻¹) Λ := by
  rcases eq_or_ne Λ 0 with rfl | hΛ
  · rw [jointBooleanNetworkLaw_zero, Measure.fst, Measure.map_dirac' measurable_fst,
      poissonEmpiricalLaw_zero_right]
  · have _ : Nonempty Z := nonempty_of_finiteMeasure_ne_zero' hΛ
    rw [jointBooleanNetworkLaw_ne_zero lam hΛ hp, fst_jointBooleanSampleLaw,
      map_empiricalMarkFiniteMeasure_poissonConfigSampleLaw]
    have hΛ_eq :
        Λ.mass • (Λ.normalize : Measure Z).toProbabilityMeasure.toFiniteMeasure = Λ := by
      apply FiniteMeasure.toMeasure_injective
      rw [FiniteMeasure.toMeasure_smul,
        ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
        Measure.coe_toProbabilityMeasure, FiniteMeasure.toMeasure_normalize_eq_of_ne_zero Λ hΛ,
        smul_smul, mul_inv_cancel₀ (Λ.mass_ne_zero_iff.2 hΛ), one_smul]
    rw [hΛ_eq]

end ModelPoissonBridge

/-! ### 6. Full marginal LDP for $L_1^o$ (Lemma `\label{thm:main1}`) -/

section MarginalLDP

private lemma tendsto_toNNReal_inv_zero {ι : Type*} {l : Filter ι} {lam : ι → ℝ}
    (hlam : Tendsto lam l atTop) :
    Tendsto (fun i ↦ Real.toNNReal (lam i)⁻¹) l (𝓝 0) := by
  simp_rw [toNNReal_inv_eq_invSpeedReal]
  exact tendsto_invSpeedReal_zero.comp hlam

private lemma eventually_toNNReal_inv_pos {ι : Type*} {l : Filter ι} {lam : ι → ℝ}
    (hlam : Tendsto lam l atTop) :
    ∀ᶠ i in l, 0 < Real.toNNReal (lam i)⁻¹ := by
  simp_rw [toNNReal_inv_eq_invSpeedReal]
  exact hlam.eventually eventually_invSpeedReal_pos

private lemma smul_prod_smul_finiteMeasure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a b : ℝ≥0) (μ : FiniteMeasure α) (ν : FiniteMeasure β) :
    (a • μ).prod (b • ν) = (a * b) • (μ.prod ν) := by
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_prod, FiniteMeasure.toMeasure_smul,
    FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_smul,
    FiniteMeasure.toMeasure_prod, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]

private lemma toFiniteMeasure_prod_eq_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β) :
    μ.toFiniteMeasure.prod ν.toFiniteMeasure = (μ.prod ν).toFiniteMeasure := by
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    ProbabilityMeasure.toMeasure_prod]

private lemma prod_eq_mass_mul_smul_normalize {α β : Type*} [Nonempty α] [Nonempty β]
    [MeasurableSpace α] [MeasurableSpace β] (μ : FiniteMeasure α) (ν : FiniteMeasure β) :
    μ.prod ν = (μ.mass * ν.mass) • (μ.normalize.prod ν.normalize).toFiniteMeasure := by
  by_cases hμ : μ = 0
  · simp [hμ, FiniteMeasure.zero_prod]
  by_cases hν : ν = 0
  · simp [hν, FiniteMeasure.prod_zero]
  have hμ_eq : μ = μ.mass • μ.normalize.toFiniteMeasure := by
    rw [FiniteMeasure.normalize_eq_inv_mass_smul_of_ne_zero μ hμ, smul_smul,
      mul_inv_cancel₀ (μ.mass_ne_zero_iff.2 hμ), one_smul]
  have hν_eq : ν = ν.mass • ν.normalize.toFiniteMeasure := by
    rw [FiniteMeasure.normalize_eq_inv_mass_smul_of_ne_zero ν hν, smul_smul,
      mul_inv_cancel₀ (ν.mass_ne_zero_iff.2 hν), one_smul]
  conv_lhs => rw [hμ_eq, hν_eq]
  rw [smul_prod_smul_finiteMeasure, toFiniteMeasure_prod_eq_prod]

private lemma continuous_finiteMeasure_prod {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [MeasurableSpace α] [MeasurableSpace β] [SecondCountableTopology α]
    [SecondCountableTopology β] [TopologicalSpace.PseudoMetrizableSpace α]
    [TopologicalSpace.PseudoMetrizableSpace β] [OpensMeasurableSpace α]
    [OpensMeasurableSpace β] :
    Continuous (fun p : FiniteMeasure α × FiniteMeasure β ↦ p.1.prod p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨μ, ν⟩
  by_cases hμ : μ = 0
  · subst hμ
    rw [ContinuousAt, FiniteMeasure.zero_prod]
    refine FiniteMeasure.tendsto_zero_of_tendsto_zero_mass ?_
    simp_rw [FiniteMeasure.mass_prod]
    have h1 : Tendsto (fun p : FiniteMeasure α × FiniteMeasure β ↦ p.1.mass)
        (𝓝 (0, ν)) (𝓝 0) := by
      rw [← FiniteMeasure.zero_mass (Ω := α)]
      exact FiniteMeasure.continuous_mass.continuousAt.comp continuousAt_fst
    have h2 : Tendsto (fun p : FiniteMeasure α × FiniteMeasure β ↦ p.2.mass)
        (𝓝 (0, ν)) (𝓝 ν.mass) :=
      (FiniteMeasure.continuous_mass.comp continuous_snd).continuousAt
    simpa using h1.mul h2
  by_cases hν : ν = 0
  · subst hν
    rw [ContinuousAt, FiniteMeasure.prod_zero]
    refine FiniteMeasure.tendsto_zero_of_tendsto_zero_mass ?_
    simp_rw [FiniteMeasure.mass_prod]
    have h1 : Tendsto (fun p : FiniteMeasure α × FiniteMeasure β ↦ p.1.mass)
        (𝓝 (μ, 0)) (𝓝 μ.mass) :=
      (FiniteMeasure.continuous_mass.comp continuous_fst).continuousAt
    have h2 : Tendsto (fun p : FiniteMeasure α × FiniteMeasure β ↦ p.2.mass)
        (𝓝 (μ, 0)) (𝓝 0) := by
      rw [← FiniteMeasure.zero_mass (Ω := β)]
      exact FiniteMeasure.continuous_mass.continuousAt.comp continuousAt_snd
    simpa using h1.mul h2
  have _ : Nonempty α := nonempty_of_finiteMeasure_ne_zero' hμ
  have _ : Nonempty β := nonempty_of_finiteMeasure_ne_zero' hν
  rw [ContinuousAt]
  simp_rw [prod_eq_mass_mul_smul_normalize]
  have hm1 : Tendsto (fun p : FiniteMeasure α × FiniteMeasure β ↦ p.1.mass)
      (𝓝 (μ, ν)) (𝓝 μ.mass) :=
    (FiniteMeasure.continuous_mass.comp continuous_fst).continuousAt
  have hm2 : Tendsto (fun p : FiniteMeasure α × FiniteMeasure β ↦ p.2.mass)
      (𝓝 (μ, ν)) (𝓝 ν.mass) :=
    (FiniteMeasure.continuous_mass.comp continuous_snd).continuousAt
  have hn1 : Tendsto (fun p : FiniteMeasure α × FiniteMeasure β ↦ p.1.normalize)
      (𝓝 (μ, ν)) (𝓝 μ.normalize) :=
    FiniteMeasure.tendsto_normalize_of_tendsto continuous_fst.continuousAt hμ
  have hn2 : Tendsto (fun p : FiniteMeasure α × FiniteMeasure β ↦ p.2.normalize)
      (𝓝 (μ, ν)) (𝓝 ν.normalize) :=
    FiniteMeasure.tendsto_normalize_of_tendsto continuous_snd.continuousAt hν
  have hprob : Tendsto (fun p : FiniteMeasure α × FiniteMeasure β ↦
      (p.1.normalize.prod p.2.normalize).toFiniteMeasure)
      (𝓝 (μ, ν)) (𝓝 (μ.normalize.prod ν.normalize).toFiniteMeasure) :=
    ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp
      (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hn1.prodMk_nhds hn2))
  exact (hm1.mul hm2).smul hprob

private lemma invSpeedReal_smul_prod_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {v : ℝ} (hv : 0 < v) (μ : FiniteMeasure α) (ν : FiniteMeasure β) :
    Real.toNNReal v⁻¹ • (μ.prod ν) =
      (Real.toNNReal (v ^ (-3 : ℝ)) • μ).prod (Real.toNNReal (v ^ (2 : ℝ)) • ν) := by
  rw [smul_prod_smul_finiteMeasure, ← Real.toNNReal_mul (by positivity),
    ← Real.rpow_add hv, show (-3 : ℝ) + 2 = -1 by norm_num, Real.rpow_neg_one]

private lemma isTightMeasureSet_prod_of_tendsto {α β ι : Type*} {l : Filter ι}
    [TopologicalSpace α] [TopologicalSpace β] [MeasurableSpace α] [MeasurableSpace β]
    [OpensMeasurableSpace α] [OpensMeasurableSpace β]
    {a : ι → FiniteMeasure α} {b : ι → FiniteMeasure β} {μ : FiniteMeasure α}
    {ν : FiniteMeasure β} (ha : Tendsto a l (𝓝 μ)) (hb : Tendsto b l (𝓝 ν))
    (hta : ∃ S₁ ∈ l, IsTightMeasureSet {((a i : FiniteMeasure α) : Measure α) | i ∈ S₁})
    (htb : ∃ S₂ ∈ l, IsTightMeasureSet {((b i : FiniteMeasure β) : Measure β) | i ∈ S₂}) :
    ∃ S ∈ l, IsTightMeasureSet
      {(((a i).prod (b i) : FiniteMeasure (α × β)) : Measure (α × β)) | i ∈ S} := by
  obtain ⟨S₁, hS₁, htight₁⟩ := hta
  obtain ⟨S₂, hS₂, htight₂⟩ := htb
  let M₁ : ℝ≥0 := μ.mass + 1
  let M₂ : ℝ≥0 := ν.mass + 1
  have hM₁_nn : 0 < M₁ := zero_lt_one.trans_le le_add_self
  have hM₂_nn : 0 < M₂ := zero_lt_one.trans_le le_add_self
  have hM₁_pos : (0 : ℝ≥0∞) < M₁ := ENNReal.coe_pos.2 hM₁_nn
  have hM₂_pos : (0 : ℝ≥0∞) < M₂ := ENNReal.coe_pos.2 hM₂_nn
  have hm₁ : ∀ᶠ i in l, (a i).mass ≤ M₁ :=
    (FiniteMeasure.continuous_mass.continuousAt.tendsto.comp ha).eventually
      (Iic_mem_nhds (lt_add_of_pos_right μ.mass zero_lt_one))
  have hm₂ : ∀ᶠ i in l, (b i).mass ≤ M₂ :=
    (FiniteMeasure.continuous_mass.continuousAt.tendsto.comp hb).eventually
      (Iic_mem_nhds (lt_add_of_pos_right ν.mass zero_lt_one))
  let S : Set ι := S₁ ∩ S₂ ∩ {i | (a i).mass ≤ M₁} ∩ {i | (b i).mass ≤ M₂}
  refine ⟨S, Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hS₁ hS₂) hm₁) hm₂, ?_⟩
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hε_top
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  let δ₁ : ℝ≥0∞ := (ε / 2) / M₂
  let δ₂ : ℝ≥0∞ := (ε / 2) / M₁
  have hδ₁ : 0 < δ₁ := ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' ENNReal.coe_ne_top
  have hδ₂ : 0 < δ₂ := ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' ENNReal.coe_ne_top
  obtain ⟨K₁, hK₁_comp, hK₁_le⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight₁ δ₁ hδ₁
  obtain ⟨K₂, hK₂_comp, hK₂_le⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight₂ δ₂ hδ₂
  refine ⟨K₁ ×ˢ K₂, hK₁_comp.prod hK₂_comp, ?_⟩
  rintro _ ⟨i, ⟨⟨⟨hi₁, hi₂⟩, hma⟩, hmb⟩, rfl⟩
  have hcompl : (K₁ ×ˢ K₂)ᶜ = K₁ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ K₂ᶜ := by
    ext ⟨x, y⟩; simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_union, Set.mem_univ,
      and_true, true_and, not_and_or]
  have hbm : (b i : Measure β) Set.univ ≤ (M₂ : ℝ≥0∞) := by
    rw [← (b i).ennreal_mass]; exact ENNReal.coe_le_coe.2 hmb
  have ham : (a i : Measure α) Set.univ ≤ (M₁ : ℝ≥0∞) := by
    rw [← (a i).ennreal_mass]; exact ENNReal.coe_le_coe.2 hma
  rw [FiniteMeasure.toMeasure_prod, hcompl]
  calc ((a i : Measure α).prod (b i : Measure β))
        (K₁ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ K₂ᶜ)
      ≤ (a i : Measure α).prod (b i : Measure β) (K₁ᶜ ×ˢ Set.univ) +
          (a i : Measure α).prod (b i : Measure β) (Set.univ ×ˢ K₂ᶜ) :=
        measure_union_le _ _
    _ = (a i : Measure α) K₁ᶜ * (b i : Measure β) Set.univ +
          (a i : Measure α) Set.univ * (b i : Measure β) K₂ᶜ := by
        rw [Measure.prod_prod, Measure.prod_prod]
    _ ≤ δ₁ * M₂ + M₁ * δ₂ :=
        add_le_add (mul_le_mul' (hK₁_le _ ⟨i, hi₁, rfl⟩) hbm)
          (mul_le_mul' ham (hK₂_le _ ⟨i, hi₂, rfl⟩))
    _ = ε / 2 + ε / 2 := by
        rw [ENNReal.div_mul_cancel hM₂_pos.ne' ENNReal.coe_ne_top,
          mul_comm (M₁ : ℝ≥0∞) δ₂, ENNReal.div_mul_cancel hM₁_pos.ne' ENNReal.coe_ne_top]
    _ = ε := ENNReal.add_halves ε

section GeneralPolish

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- **Lemma (`\label{thm:main1}`, Poisson configuration sample version)**: for a Polish Borel
mark space `Z`, the empirical mark measures `(poissonConfigSampleLaw (r i) (Q i)).map ...` obey
the full LDP at speed `Real.toNNReal (lam i)⁻¹` with good rate function `ω ↦ klDiv ω ν`. -/
theorem hasLDP_map_empiricalMarkFiniteMeasure_poissonConfigSampleLaw
    {ι : Type*} {l : Filter ι} {lam : ι → ℝ} (hlam : Tendsto lam l atTop)
    {r : ι → ℝ≥0} {Q : ι → Measure Z} [∀ i, IsProbabilityMeasure (Q i)]
    {ν : FiniteMeasure Z}
    (hΛ : Tendsto (fun i ↦
      Real.toNNReal (lam i)⁻¹ • (r i • (Q i).toProbabilityMeasure.toFiniteMeasure)) l (𝓝 ν))
    (htight : ∃ S ∈ l, IsTightMeasureSet
      {((Real.toNNReal (lam i)⁻¹ • (r i • (Q i).toProbabilityMeasure.toFiniteMeasure) :
        FiniteMeasure Z) : Measure Z) | i ∈ S}) :
    HasLDP l (fun i ↦ Real.toNNReal (lam i)⁻¹)
      (fun i ↦ (poissonConfigSampleLaw (r i) (Q i)).map
        (fun cfg : ℕ × (ℕ → Z) ↦ empiricalMarkFiniteMeasure (lam i) cfg.1 cfg.2))
      (fun ω : FiniteMeasure Z ↦ klDiv (ω : Measure Z) (ν : Measure Z)) := by
  simp_rw [map_empiricalMarkFiniteMeasure_poissonConfigSampleLaw]
  exact hasLDP_poissonEmpiricalLaw (tendsto_toNNReal_inv_zero hlam)
    (eventually_toNNReal_inv_pos hlam) hΛ htight

/-- **Lemma (`\label{thm:main1}`, general filter version)**: on any Polish Borel space `Z`, the
first marginal `(jointBooleanNetworkLaw (lam i) (Λ i) hp).fst` (i.e., $L_1^o$) obeys the full LDP
at inverse speed `Real.toNNReal (lam i)⁻¹` with rate function `ω ↦ klDiv ω ν`. -/
theorem hasLDP_fst_jointBooleanNetworkLaw {ι : Type*} {l : Filter ι} {lam : ι → ℝ}
    (hlam : Tendsto lam l atTop) {Λ : ι → FiniteMeasure Z} {ν : FiniteMeasure Z}
    (hΛ : Tendsto (fun i ↦ Real.toNNReal (lam i)⁻¹ • Λ i) l (𝓝 ν))
    (htight : ∃ S ∈ l, IsTightMeasureSet
      {((Real.toNNReal (lam i)⁻¹ • Λ i : FiniteMeasure Z) : Measure Z) | i ∈ S})
    {p : Z → Z → ℝ} (hp : Measurable (Function.uncurry p)) :
    HasLDP l (fun i ↦ Real.toNNReal (lam i)⁻¹)
      (fun i ↦ (jointBooleanNetworkLaw (lam i) (Λ i) hp).fst)
      (fun ω : FiniteMeasure Z ↦ klDiv (ω : Measure Z) (ν : Measure Z)) := by
  simp_rw [fst_jointBooleanNetworkLaw_eq_poissonEmpiricalLaw]
  exact hasLDP_poissonEmpiricalLaw (tendsto_toNNReal_inv_zero hlam)
    (eventually_toNNReal_inv_pos hlam) hΛ htight

/-- **Lemma (`\label{thm:main1}`, sequential `ℕ`-indexed version)**: uniform tightness of the
scaled intensity measures follows automatically from weak convergence in `FiniteMeasure Z`. -/
theorem hasLDP_fst_jointBooleanNetworkLaw_nat {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop)
    {Λ : ℕ → FiniteMeasure Z} {ν : FiniteMeasure Z}
    (hΛ : Tendsto (fun n ↦ Real.toNNReal (lam n)⁻¹ • Λ n) atTop (𝓝 ν))
    {p : Z → Z → ℝ} (hp : Measurable (Function.uncurry p)) :
    HasLDP atTop (fun n ↦ Real.toNNReal (lam n)⁻¹)
      (fun n ↦ (jointBooleanNetworkLaw (lam n) (Λ n) hp).fst)
      (fun ω : FiniteMeasure Z ↦ klDiv (ω : Measure Z) (ν : Measure Z)) := by
  simp_rw [fst_jointBooleanNetworkLaw_eq_poissonEmpiricalLaw]
  exact hasLDP_poissonEmpiricalLaw_nat (tendsto_toNNReal_inv_zero hlam)
    (eventually_toNNReal_inv_pos hlam) hΛ

/-- **Lemma (`\label{thm:main1}`, continuous-parameter `ℝ`-indexed version)**: on a Polish Borel
space `Z`, if `lam ↦ invSpeedReal lam • Λ lam` is continuous on `[M, ∞)` and converges weakly to
`ν`, then `(jointBooleanNetworkLaw lam (Λ lam) hp).fst` obeys the full LDP at speed
`invSpeedReal` with rate function `ω ↦ klDiv ω ν`. -/
theorem hasLDP_fst_jointBooleanNetworkLaw_real_of_continuousOn
    {Λ : ℝ → FiniteMeasure Z} {ν : FiniteMeasure Z}
    (hΛ : Tendsto (fun lam : ℝ ↦ invSpeedReal lam • Λ lam) atTop (𝓝 ν))
    {M : ℝ} (hcont : ContinuousOn (fun lam : ℝ ↦ invSpeedReal lam • Λ lam) (Ici M))
    {p : Z → Z → ℝ} (hp : Measurable (Function.uncurry p)) :
    HasLDP atTop invSpeedReal
      (fun lam : ℝ ↦ (jointBooleanNetworkLaw lam (Λ lam) hp).fst)
      (fun ω : FiniteMeasure Z ↦ klDiv (ω : Measure Z) (ν : Measure Z)) := by
  simp_rw [fst_jointBooleanNetworkLaw_eq_poissonEmpiricalLaw, toNNReal_inv_eq_invSpeedReal]
  exact hasLDP_poissonEmpiricalLaw_real_of_continuousOn tendsto_invSpeedReal_zero
    eventually_invSpeedReal_pos hΛ hcont

end GeneralPolish

section MarkSpaceLDP

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}

/-- **Lemma (`\label{thm:main1}`, `MarkSpace d D` filter version)**: under the Boolean critical
scaling $\lambda^{-3} \mu_\lambda \to \mu$ and $\lambda^2 Q_\lambda \to Q$ with uniform
tightness on some `S₁, S₂ ∈ l`, the empirical mark measure $L_1^o$ obeys the full LDP on
`FiniteMeasure (MarkSpace d D)` with rate function `ω ↦ klDiv ω (mu.prod q)`. -/
theorem hasLDP_fst_jointBooleanNetworkLaw_markSpace {ι : Type*} {l : Filter ι} {lam : ι → ℝ}
    (hlam : Tendsto lam l atTop)
    {muLam : ι → FiniteMeasure (EuclideanSpace ℝ (Fin d))}
    {qLam : ι → FiniteMeasure (CoverageBall D)}
    {mu : FiniteMeasure (EuclideanSpace ℝ (Fin d))} {q : FiniteMeasure (CoverageBall D)}
    (hmu : Tendsto (fun i ↦ Real.toNNReal ((lam i) ^ (-3 : ℝ)) • muLam i) l (𝓝 mu))
    (hq : Tendsto (fun i ↦ Real.toNNReal ((lam i) ^ (2 : ℝ)) • qLam i) l (𝓝 q))
    (hmu_tight : ∃ S₁ ∈ l, IsTightMeasureSet
      {((Real.toNNReal ((lam i) ^ (-3 : ℝ)) • muLam i :
        FiniteMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d))) | i ∈ S₁})
    (hq_tight : ∃ S₂ ∈ l, IsTightMeasureSet
      {((Real.toNNReal ((lam i) ^ (2 : ℝ)) • qLam i :
        FiniteMeasure (CoverageBall D)) : Measure (CoverageBall D)) | i ∈ S₂})
    {p : MarkSpace d D → MarkSpace d D → ℝ} (hp : Measurable (Function.uncurry p)) :
    HasLDP l (fun i ↦ Real.toNNReal (lam i)⁻¹)
      (fun i ↦ (jointBooleanNetworkLaw (lam i) ((muLam i).prod (qLam i)) hp).fst)
      (fun ω : FiniteMeasure (MarkSpace d D) ↦
        klDiv (ω : Measure (MarkSpace d D))
          ((mu.prod q : FiniteMeasure (MarkSpace d D)) : Measure (MarkSpace d D))) := by
  have hev : ∀ᶠ i in l, Real.toNNReal (lam i)⁻¹ • ((muLam i).prod (qLam i)) =
      (Real.toNNReal ((lam i) ^ (-3 : ℝ)) • muLam i).prod
        (Real.toNNReal ((lam i) ^ (2 : ℝ)) • qLam i) := by
    filter_upwards [hlam.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
    exact invSpeedReal_smul_prod_eq hi (muLam i) (qLam i)
  have hprod_lim : Tendsto
      (fun i ↦ Real.toNNReal (lam i)⁻¹ • ((muLam i).prod (qLam i))) l (𝓝 (mu.prod q)) := by
    refine (continuous_finiteMeasure_prod.continuousAt.tendsto.comp
      (hmu.prodMk_nhds hq)).congr' ?_
    filter_upwards [hev] with i hi
    exact hi.symm
  obtain ⟨S₀, hS₀, htight₀⟩ := isTightMeasureSet_prod_of_tendsto hmu hq hmu_tight hq_tight
  have hS : S₀ ∩ {i | Real.toNNReal (lam i)⁻¹ • ((muLam i).prod (qLam i)) =
      (Real.toNNReal ((lam i) ^ (-3 : ℝ)) • muLam i).prod
        (Real.toNNReal ((lam i) ^ (2 : ℝ)) • qLam i)} ∈ l := Filter.inter_mem hS₀ hev
  refine hasLDP_fst_jointBooleanNetworkLaw hlam hprod_lim ⟨_, hS, ?_⟩ hp
  refine htight₀.subset ?_
  rintro _ ⟨i, ⟨hi₀, hi_eq⟩, rfl⟩
  exact ⟨i, hi₀, by rw [← hi_eq]⟩

/-- **Lemma (`\label{thm:main1}`, `MarkSpace d D` sequential version)**: for `ℕ`-indexed
critical scalings $\lambda_n^{-3} \mu_n \to \mu$ and $\lambda_n^2 Q_n \to Q$, no separate
tightness assumption is needed. -/
theorem hasLDP_fst_jointBooleanNetworkLaw_markSpace_nat {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop atTop)
    {muLam : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin d))}
    {qLam : ℕ → FiniteMeasure (CoverageBall D)}
    {mu : FiniteMeasure (EuclideanSpace ℝ (Fin d))} {q : FiniteMeasure (CoverageBall D)}
    (hmu : Tendsto (fun n ↦ Real.toNNReal ((lam n) ^ (-3 : ℝ)) • muLam n) atTop (𝓝 mu))
    (hq : Tendsto (fun n ↦ Real.toNNReal ((lam n) ^ (2 : ℝ)) • qLam n) atTop (𝓝 q))
    {p : MarkSpace d D → MarkSpace d D → ℝ} (hp : Measurable (Function.uncurry p)) :
    HasLDP atTop (fun n ↦ Real.toNNReal (lam n)⁻¹)
      (fun n ↦ (jointBooleanNetworkLaw (lam n) ((muLam n).prod (qLam n)) hp).fst)
      (fun ω : FiniteMeasure (MarkSpace d D) ↦
        klDiv (ω : Measure (MarkSpace d D))
          ((mu.prod q : FiniteMeasure (MarkSpace d D)) : Measure (MarkSpace d D))) := by
  have hev : ∀ᶠ n in atTop, Real.toNNReal (lam n)⁻¹ • ((muLam n).prod (qLam n)) =
      (Real.toNNReal ((lam n) ^ (-3 : ℝ)) • muLam n).prod
        (Real.toNNReal ((lam n) ^ (2 : ℝ)) • qLam n) := by
    filter_upwards [hlam.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    exact invSpeedReal_smul_prod_eq hn (muLam n) (qLam n)
  have hprod_lim : Tendsto
      (fun n ↦ Real.toNNReal (lam n)⁻¹ • ((muLam n).prod (qLam n))) atTop (𝓝 (mu.prod q)) := by
    refine (continuous_finiteMeasure_prod.continuousAt.tendsto.comp
      (hmu.prodMk_nhds hq)).congr' ?_
    filter_upwards [hev] with n hn
    exact hn.symm
  exact hasLDP_fst_jointBooleanNetworkLaw_nat hlam hprod_lim hp

/-- **Lemma (`\label{thm:main1}`, `MarkSpace d D` continuous-parameter `ℝ` version)**: under
weak convergence and `ContinuousOn` of `lam ↦ Real.toNNReal (lam ^ (-3 : ℝ)) • muLam lam` and
`lam ↦ Real.toNNReal (lam ^ (2 : ℝ)) • qLam lam` on `[M, ∞)`, $L_1^o$ obeys the full LDP at
speed `invSpeedReal` with rate function `ω ↦ klDiv ω (mu.prod q)`. -/
theorem hasLDP_fst_jointBooleanNetworkLaw_markSpace_real_of_continuousOn
    {muLam : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin d))}
    {qLam : ℝ → FiniteMeasure (CoverageBall D)}
    {mu : FiniteMeasure (EuclideanSpace ℝ (Fin d))} {q : FiniteMeasure (CoverageBall D)}
    (hmu : Tendsto (fun lam : ℝ ↦ Real.toNNReal (lam ^ (-3 : ℝ)) • muLam lam) atTop (𝓝 mu))
    (hq : Tendsto (fun lam : ℝ ↦ Real.toNNReal (lam ^ (2 : ℝ)) • qLam lam) atTop (𝓝 q))
    {M : ℝ}
    (hmu_cont : ContinuousOn (fun lam : ℝ ↦ Real.toNNReal (lam ^ (-3 : ℝ)) • muLam lam) (Ici M))
    (hq_cont : ContinuousOn (fun lam : ℝ ↦ Real.toNNReal (lam ^ (2 : ℝ)) • qLam lam) (Ici M))
    {p : MarkSpace d D → MarkSpace d D → ℝ} (hp : Measurable (Function.uncurry p)) :
    HasLDP atTop invSpeedReal
      (fun lam : ℝ ↦ (jointBooleanNetworkLaw lam ((muLam lam).prod (qLam lam)) hp).fst)
      (fun ω : FiniteMeasure (MarkSpace d D) ↦
        klDiv (ω : Measure (MarkSpace d D))
          ((mu.prod q : FiniteMeasure (MarkSpace d D)) : Measure (MarkSpace d D))) := by
  let M' : ℝ := max M 1
  have hsub : Ici M' ⊆ Ici M := Ici_subset_Ici.2 (le_max_left M 1)
  have hev : ∀ᶠ lam : ℝ in atTop,
      invSpeedReal lam • ((muLam lam).prod (qLam lam)) =
        (Real.toNNReal (lam ^ (-3 : ℝ)) • muLam lam).prod
          (Real.toNNReal (lam ^ (2 : ℝ)) • qLam lam) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [← toNNReal_inv_eq_invSpeedReal]
    exact invSpeedReal_smul_prod_eq hlam (muLam lam) (qLam lam)
  have hprod_lim : Tendsto
      (fun lam : ℝ ↦ invSpeedReal lam • ((muLam lam).prod (qLam lam))) atTop (𝓝 (mu.prod q)) := by
    refine (continuous_finiteMeasure_prod.continuousAt.tendsto.comp
      (hmu.prodMk_nhds hq)).congr' ?_
    filter_upwards [hev] with lam hlam
    exact hlam.symm
  have hprod_cont : ContinuousOn
      (fun lam : ℝ ↦ (Real.toNNReal (lam ^ (-3 : ℝ)) • muLam lam).prod
        (Real.toNNReal (lam ^ (2 : ℝ)) • qLam lam)) (Ici M') :=
    continuous_finiteMeasure_prod.comp_continuousOn
      ((hmu_cont.mono hsub).prodMk (hq_cont.mono hsub))
  have hcont : ContinuousOn
      (fun lam : ℝ ↦ invSpeedReal lam • ((muLam lam).prod (qLam lam))) (Ici M') := by
    refine hprod_cont.congr fun lam hlam ↦ ?_
    have hpos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_right M 1).trans hlam)
    rw [← toNNReal_inv_eq_invSpeedReal]
    exact invSpeedReal_smul_prod_eq hpos (muLam lam) (qLam lam)
  exact hasLDP_fst_jointBooleanNetworkLaw_real_of_continuousOn hprod_lim hcont hp

end MarkSpaceLDP

end MarginalLDP

/-! ### 7. Sharpness and source discrepancy disproofs -/

section ErrataDisproofs

/-- **Disproof of the almost-sure claim in `Lemma \label{lem:LDP1c}`**: for every Poisson mean
`m > 0` and every `lam : ℝ`, the complement `{k : ℕ | (k : ℝ) ≤ 2 * lam}ᶜ` has strictly
positive `poissonMeasure m`-measure. -/
theorem poissonMeasure_compl_le_two_mul_pos {m : ℝ≥0} (hm : 0 < m) (lam : ℝ) :
    0 < (poissonMeasure m) {k : ℕ | (k : ℝ) ≤ 2 * lam}ᶜ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * lam)
  have hk_mem : k ∈ {n : ℕ | (n : ℝ) ≤ 2 * lam}ᶜ := by simpa [Set.mem_compl_iff] using hk
  have hpos_real : 0 < (poissonMeasure m).real {k} := poissonMeasure_real_singleton_pos k hm
  have hpos_sing : 0 < (poissonMeasure m) {k} := (ENNReal.toReal_pos_iff.1 hpos_real).1
  exact hpos_sing.trans_le (measure_mono (Set.singleton_subset_iff.2 hk_mem))

/-- **Disproof of the almost-sure claim in `Lemma \label{lem:LDP1c}` (a.e. form)**: for every
`m > 0` and `lam : ℝ`, `{k : ℕ | (k : ℝ) ≤ 2 * lam}` has `poissonMeasure m`-measure strictly
less than `1`, so `k ≤ 2 * lam` does not hold `poissonMeasure m`-almost surely. -/
theorem not_ae_le_two_mul_poissonMeasure {m : ℝ≥0} (hm : 0 < m) (lam : ℝ) :
    (poissonMeasure m) {k : ℕ | (k : ℝ) ≤ 2 * lam} < 1 ∧
      ¬ (∀ᵐ (k : ℕ) ∂(poissonMeasure m), (k : ℝ) ≤ 2 * lam) := by
  have hcompl_pos := poissonMeasure_compl_le_two_mul_pos hm lam
  have hcompl_ne : (poissonMeasure m) {k : ℕ | (k : ℝ) ≤ 2 * lam}ᶜ ≠ 0 := hcompl_pos.ne'
  have hlt : (poissonMeasure m) {k : ℕ | (k : ℝ) ≤ 2 * lam} < 1 := by
    have hs : MeasurableSet {k : ℕ | (k : ℝ) ≤ 2 * lam} :=
      measurableSet_le measurable_from_top measurable_const
    have hadd := measure_add_measure_compl (μ := poissonMeasure m) hs
    rw [measure_univ] at hadd
    have hadd' : (poissonMeasure m) {k : ℕ | (k : ℝ) ≤ 2 * lam} <
        (poissonMeasure m) {k : ℕ | (k : ℝ) ≤ 2 * lam} +
          (poissonMeasure m) {k : ℕ | (k : ℝ) ≤ 2 * lam}ᶜ :=
      ENNReal.lt_add_right (measure_ne_top _ _) hcompl_ne
    rwa [hadd] at hadd'
  refine ⟨hlt, fun hae ↦ ?_⟩
  rw [ae_iff] at hae
  exact hcompl_ne hae

/-- **Boolean-network disproof of `Lemma \label{lem:LDP1c}`**: for any nonzero finite intensity
`Λ ≠ 0` and any `lam > 0`, the scaled empirical mark mass `ω.mass = |I| / lam` exceeds `2` with
strictly positive probability under `(jointBooleanNetworkLaw lam Λ hp).fst`. -/
theorem fst_jointBooleanNetworkLaw_mass_gt_two_pos {Z : Type*} [MeasurableSpace Z]
    {lam : ℝ} (hlam : 0 < lam) {Λ : FiniteMeasure Z} (hΛ : Λ ≠ 0)
    {p : Z → Z → ℝ} (hp : Measurable (Function.uncurry p)) :
    0 < (jointBooleanNetworkLaw lam Λ hp).fst {ω : FiniteMeasure Z | 2 < ω.mass} ∧
      ¬ (∀ᵐ ω ∂(jointBooleanNetworkLaw lam Λ hp).fst, ω.mass ≤ 2) := by
  have _ : Nonempty Z := nonempty_of_finiteMeasure_ne_zero' hΛ
  have hm_pos : 0 < Λ.mass := pos_iff_ne_zero.2 (Λ.mass_ne_zero_iff.2 hΛ)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * lam)
  have hmass_gt : (2 : ℝ≥0) < Real.toNNReal lam⁻¹ * (k : ℝ≥0) := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_natCast,
      Real.coe_toNNReal _ (inv_nonneg.2 hlam.le), NNReal.coe_ofNat]
    exact (lt_inv_mul_iff₀ hlam).2 (by linarith)
  have hmeas_gt : MeasurableSet {ω : FiniteMeasure Z | (2 : ℝ≥0) < ω.mass} :=
    measurableSet_lt measurable_const
      ((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe |>.ennreal_toNNReal)
  have hpre : ({k} : Set ℕ) ×ˢ Set.univ ⊆
      (fun cfg : ℕ × (ℕ → Z) ↦ empiricalFiniteMeasureOfTuple (Real.toNNReal lam⁻¹) cfg.1 cfg.2) ⁻¹'
        {ω : FiniteMeasure Z | (2 : ℝ≥0) < ω.mass} := by
    rintro ⟨n, z⟩ ⟨hn, _⟩
    rw [Set.mem_singleton_iff] at hn
    dsimp only at hn
    change (2 : ℝ≥0) < (empiricalFiniteMeasureOfTuple (Real.toNNReal lam⁻¹) n z).mass
    rwa [hn, empiricalFiniteMeasureOfTuple_mass]
  have hpos_k : 0 < (poissonMeasure Λ.mass) {k} := by
    have hpr := poissonMeasure_real_singleton_pos k hm_pos
    exact (ENNReal.toReal_pos_iff.1 hpr).1
  have _ : IsProbabilityMeasure (Λ.mass⁻¹ • (Λ : Measure Z)) := by
    rw [← FiniteMeasure.toMeasure_normalize_eq_of_ne_zero Λ hΛ]
    infer_instance
  have hpos_law :
      0 < (jointBooleanNetworkLaw lam Λ hp).fst {ω : FiniteMeasure Z | 2 < ω.mass} := by
    rw [fst_jointBooleanNetworkLaw_eq_poissonEmpiricalLaw, poissonEmpiricalLaw_of_ne_zero _ hΛ,
      Measure.map_apply (measurable_empiricalFiniteMeasureOfTuple _) hmeas_gt]
    calc 0 < (poissonMeasure Λ.mass) {k} := hpos_k
      _ = (poissonMeasure Λ.mass) {k} *
            (Measure.infinitePi fun _ : ℕ ↦ (Λ.mass⁻¹ • (Λ : Measure Z))) Set.univ := by
          rw [measure_univ, mul_one]
      _ = (poissonTupleSampleLaw Λ.mass (Λ.mass⁻¹ • (Λ : Measure Z)))
            (({k} : Set ℕ) ×ˢ Set.univ) := by
          rw [poissonTupleSampleLaw_def, Measure.prod_prod]
      _ ≤ (poissonTupleSampleLaw Λ.mass (Λ.mass⁻¹ • (Λ : Measure Z)))
            ((fun cfg : ℕ × (ℕ → Z) ↦
              empiricalFiniteMeasureOfTuple (Real.toNNReal lam⁻¹) cfg.1 cfg.2) ⁻¹'
              {ω : FiniteMeasure Z | 2 < ω.mass}) := measure_mono hpre
  refine ⟨hpos_law, fun hae ↦ ?_⟩
  rw [ae_iff] at hae
  have heq : {ω : FiniteMeasure Z | ¬ ω.mass ≤ 2} = {ω : FiniteMeasure Z | 2 < ω.mass} := by
    ext ω; simp [not_le]
  rw [heq] at hae
  exact hpos_law.ne' hae

/-- **Disproof of the mass-`1` rate restriction in `Lemma \label{thm:main1}` (general Polish
Borel `Z`)**: whenever the limiting intensity measure `ν` is nonzero, restricting the rate
function to `ω univ = 1` fails `HasLDP` for `(jointBooleanNetworkLaw (lam i) (Λ i) hp).fst`. -/
theorem not_hasLDP_fst_jointBooleanNetworkLaw_mass_one {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] {ι : Type*} {l : Filter ι} [l.NeBot]
    {lam : ι → ℝ} (hlam : Tendsto lam l atTop) {Λ : ι → FiniteMeasure Z} {ν : FiniteMeasure Z}
    (hΛ : Tendsto (fun i ↦ Real.toNNReal (lam i)⁻¹ • Λ i) l (𝓝 ν)) (hν : ν ≠ 0)
    {p : Z → Z → ℝ} (hp : Measurable (Function.uncurry p)) :
    ¬ HasLDP l (fun i ↦ Real.toNNReal (lam i)⁻¹)
      (fun i ↦ (jointBooleanNetworkLaw (lam i) (Λ i) hp).fst)
      (fun ω : FiniteMeasure Z ↦
        if (ω : Measure Z) univ = 1 then klDiv (ω : Measure Z) (ν : Measure Z) else ∞) := by
  simp_rw [fst_jointBooleanNetworkLaw_eq_poissonEmpiricalLaw]
  exact not_hasLDP_poissonEmpiricalLaw_mass_one (tendsto_toNNReal_inv_zero hlam)
    (eventually_toNNReal_inv_pos hlam) hΛ hν

/-- **Disproof of the mass-`1` rate restriction in `Lemma \label{thm:main1}` (`MarkSpace d D`)**:
for any nonzero limiting spatial intensity `mu ≠ 0` and coverage distribution `q ≠ 0`,
restricting the marginal rate function for $L_1^o$ to `ω univ = 1` fails `HasLDP`. -/
theorem not_hasLDP_fst_jointBooleanNetworkLaw_markSpace_mass_one {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {ι : Type*} {l : Filter ι} [l.NeBot] {lam : ι → ℝ}
    (hlam : Tendsto lam l atTop) {muLam : ι → FiniteMeasure (EuclideanSpace ℝ (Fin d))}
    {qLam : ι → FiniteMeasure (CoverageBall D)}
    {mu : FiniteMeasure (EuclideanSpace ℝ (Fin d))} {q : FiniteMeasure (CoverageBall D)}
    (hmu : Tendsto (fun i ↦ Real.toNNReal ((lam i) ^ (-3 : ℝ)) • muLam i) l (𝓝 mu))
    (hq : Tendsto (fun i ↦ Real.toNNReal ((lam i) ^ (2 : ℝ)) • qLam i) l (𝓝 q))
    (hmu_ne : mu ≠ 0) (hq_ne : q ≠ 0)
    {p : MarkSpace d D → MarkSpace d D → ℝ} (hp : Measurable (Function.uncurry p)) :
    ¬ HasLDP l (fun i ↦ Real.toNNReal (lam i)⁻¹)
      (fun i ↦ (jointBooleanNetworkLaw (lam i) ((muLam i).prod (qLam i)) hp).fst)
      (fun ω : FiniteMeasure (MarkSpace d D) ↦
        if (ω : Measure (MarkSpace d D)) univ = 1 then
          klDiv (ω : Measure (MarkSpace d D))
            ((mu.prod q : FiniteMeasure (MarkSpace d D)) : Measure (MarkSpace d D))
        else ∞) := by
  have hev : ∀ᶠ i in l, Real.toNNReal (lam i)⁻¹ • ((muLam i).prod (qLam i)) =
      (Real.toNNReal ((lam i) ^ (-3 : ℝ)) • muLam i).prod
        (Real.toNNReal ((lam i) ^ (2 : ℝ)) • qLam i) := by
    filter_upwards [hlam.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
    exact invSpeedReal_smul_prod_eq hi (muLam i) (qLam i)
  have hprod_lim : Tendsto
      (fun i ↦ Real.toNNReal (lam i)⁻¹ • ((muLam i).prod (qLam i))) l (𝓝 (mu.prod q)) := by
    refine (continuous_finiteMeasure_prod.continuousAt.tendsto.comp
      (hmu.prodMk_nhds hq)).congr' ?_
    filter_upwards [hev] with i hi
    exact hi.symm
  have hprod_ne : mu.prod q ≠ 0 := by
    rw [← FiniteMeasure.mass_ne_zero_iff, FiniteMeasure.mass_prod]
    exact mul_ne_zero (mu.mass_ne_zero_iff.2 hmu_ne) (q.mass_ne_zero_iff.2 hq_ne)
  exact not_hasLDP_fst_jointBooleanNetworkLaw_mass_one hlam hprod_lim hprod_ne hp

/-- Concrete finite spatial intensity measure on $\mathbb{R}^3$ given by Lebesgue volume
restricted to the open unit ball $B(0, 1)$. -/
def unitBallSpatialMeasure3D : FiniteMeasure (EuclideanSpace ℝ (Fin 3)) :=
  ⟨volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1),
    ⟨by rw [Measure.restrict_apply_univ, volume_ball_fin_three_eq 0 zero_le_one]
        exact ENNReal.ofReal_lt_top⟩⟩

/-- Coercion of `unitBallSpatialMeasure3D` to `Measure`. -/
@[simp]
theorem unitBallSpatialMeasure3D_toMeasure :
    (unitBallSpatialMeasure3D : Measure (EuclideanSpace ℝ (Fin 3))) =
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by rfl

/-- `unitBallSpatialMeasure3D` is nonzero. -/
theorem unitBallSpatialMeasure3D_ne_zero : unitBallSpatialMeasure3D ≠ 0 := by
  intro h0
  have hmass : (unitBallSpatialMeasure3D : Measure (EuclideanSpace ℝ (Fin 3))) Set.univ = 0 := by
    simp [h0]
  rw [unitBallSpatialMeasure3D_toMeasure, Measure.restrict_apply_univ,
    volume_ball_fin_three_eq 0 zero_le_one] at hmass
  have hpos : (0 : ℝ) < 4 / 3 * Real.pi * (1 : ℝ) ^ 3 := by positivity
  exact (ENNReal.ofReal_pos.2 hpos).ne' hmass

/-- Concrete unit-radius coverage ball $B(0, 1) \subseteq B(0, 10)$ in $\mathbb{R}^3$. -/
def centerUnitCoverageBall3D :
    CoverageBall (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10) :=
  ⟨0, 1, by norm_num, zero_lt_one, fun y hy ↦ by
    rw [Metric.mem_ball] at hy ⊢; linarith⟩

/-- Center of `centerUnitCoverageBall3D`. -/
@[simp]
theorem centerUnitCoverageBall3D_center : centerUnitCoverageBall3D.center = 0 := by rfl

/-- Radius of `centerUnitCoverageBall3D`. -/
@[simp]
theorem centerUnitCoverageBall3D_radius : centerUnitCoverageBall3D.radius = 1 := by rfl

/-- Concrete 3D Boolean connection probability kernel induced by Lebesgue volume and radius
weights on `MarkSpace 3 D`. -/
def booleanConnProb3D {D : Set (EuclideanSpace ℝ (Fin 3))}
    (z₁ z₂ : MarkSpace 3 D) : ℝ :=
  connectionProb (fun S ↦ volume S) (fun b ↦ ENNReal.ofReal b.radius) z₁.2 z₂.2

/-- Unapplied definitional expansion of `booleanConnProb3D`. -/
theorem booleanConnProb3D_def {D : Set (EuclideanSpace ℝ (Fin 3))} :
    (booleanConnProb3D (D := D)) =
      fun z₁ z₂ ↦ connectionProb (fun S ↦ volume S) (fun b ↦ ENNReal.ofReal b.radius) z₁.2 z₂.2 :=
  by rfl

/-- Coordinate evaluation of `booleanConnProb3D`. -/
@[simp, grind =]
theorem booleanConnProb3D_apply {D : Set (EuclideanSpace ℝ (Fin 3))}
    (z₁ z₂ : MarkSpace 3 D) :
    booleanConnProb3D z₁ z₂ =
      connectionProb (fun S ↦ volume S) (fun b ↦ ENNReal.ofReal b.radius) z₁.2 z₂.2 :=
  by rfl

/-- Joint Borel measurability of `booleanConnProb3D`. -/
theorem measurable_booleanConnProb3D {D : Set (EuclideanSpace ℝ (Fin 3))} :
    Measurable (Function.uncurry (booleanConnProb3D (D := D))) := by
  change Measurable ((fun p : CoverageBall D × CoverageBall D ↦
      connectionProb (fun S ↦ volume S) (fun b ↦ ENNReal.ofReal b.radius) p.1 p.2) ∘
    Prod.map Prod.snd Prod.snd)
  exact (measurable_connectionProb volume
    (ENNReal.measurable_ofReal.comp CoverageBall.continuous_radius.measurable)).comp
    (measurable_snd.prodMap measurable_snd)

private lemma continuousOn_toNNReal_rpow_smul {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] {p q : ℝ} (hpq : p + q = 0)
    (μ : FiniteMeasure α) :
    ContinuousOn (fun lam : ℝ ↦
      Real.toNNReal (lam ^ p) • (Real.toNNReal (lam ^ q) • μ)) (Ici 1) := by
  have heq : EqOn (fun lam : ℝ ↦ Real.toNNReal (lam ^ p) • (Real.toNNReal (lam ^ q) • μ))
      (fun _ ↦ μ) (Ici 1) := fun lam hlam ↦ by
    dsimp only
    have hpos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
    rw [smul_smul, ← Real.toNNReal_mul (by positivity), ← Real.rpow_add hpos,
      hpq, Real.rpow_zero, Real.toNNReal_one, one_smul]
  exact continuousOn_const.congr heq

private lemma tendsto_toNNReal_rpow_smul {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] {p q : ℝ} (hpq : p + q = 0)
    (μ : FiniteMeasure α) :
    Tendsto (fun lam : ℝ ↦
      Real.toNNReal (lam ^ p) • (Real.toNNReal (lam ^ q) • μ)) atTop (𝓝 μ) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [smul_smul, ← Real.toNNReal_mul (by positivity), ← Real.rpow_add hlam,
    hpq, Real.rpow_zero, Real.toNNReal_one, one_smul]

/-- **Concrete `MarkSpace 3 (Metric.ball 0 10)` positive LDP witness (`Lemma \label{thm:main1}`)**:
under the scaled 3D spatial Lebesgue intensity and Dirac coverage measure on `Metric.ball 0 10`,
`(jointBooleanNetworkLaw ...).fst` satisfies the full LDP at speed `invSpeedReal` with the
unnormalized Kullback–Leibler rate function `klDiv`. -/
theorem hasLDP_fst_jointBooleanNetworkLaw_ballTen_witness :
    HasLDP atTop invSpeedReal
      (fun lam : ℝ ↦ (jointBooleanNetworkLaw lam
        ((Real.toNNReal (lam ^ (3 : ℝ)) • unitBallSpatialMeasure3D).prod
          (Real.toNNReal (lam ^ (-2 : ℝ)) •
            (Measure.dirac centerUnitCoverageBall3D).toProbabilityMeasure.toFiniteMeasure))
        measurable_booleanConnProb3D).fst)
      (fun ω : FiniteMeasure (MarkSpace 3 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10)) ↦
        klDiv (ω : Measure (MarkSpace 3 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10)))
          ((unitBallSpatialMeasure3D.prod
            (Measure.dirac centerUnitCoverageBall3D).toProbabilityMeasure.toFiniteMeasure :
            FiniteMeasure (MarkSpace 3 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10))) :
            Measure (MarkSpace 3 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10)))) := by
  let q₀ := (Measure.dirac centerUnitCoverageBall3D).toProbabilityMeasure.toFiniteMeasure
  refine hasLDP_fst_jointBooleanNetworkLaw_markSpace_real_of_continuousOn
    (mu := unitBallSpatialMeasure3D) (q := q₀) (M := 1) ?_ ?_ ?_ ?_
    measurable_booleanConnProb3D
  · exact tendsto_toNNReal_rpow_smul (by norm_num : (-3 : ℝ) + 3 = 0) unitBallSpatialMeasure3D
  · exact tendsto_toNNReal_rpow_smul (by norm_num : (2 : ℝ) + (-2) = 0) q₀
  · exact continuousOn_toNNReal_rpow_smul (by norm_num : (-3 : ℝ) + 3 = 0) unitBallSpatialMeasure3D
  · exact continuousOn_toNNReal_rpow_smul (by norm_num : (2 : ℝ) + (-2) = 0) q₀

/-- **Concrete `MarkSpace 3 (Metric.ball 0 10)` disproof of `Lemma \label{thm:main1}`**:
restricting the rate function to `ω univ = 1` fails `HasLDP` for the scaled 3D spatial Boolean
network on `Metric.ball 0 10`. -/
theorem not_hasLDP_fst_jointBooleanNetworkLaw_ballTen_mass_one :
    ¬ HasLDP atTop invSpeedReal
      (fun lam : ℝ ↦ (jointBooleanNetworkLaw lam
        ((Real.toNNReal (lam ^ (3 : ℝ)) • unitBallSpatialMeasure3D).prod
          (Real.toNNReal (lam ^ (-2 : ℝ)) •
            (Measure.dirac centerUnitCoverageBall3D).toProbabilityMeasure.toFiniteMeasure))
        measurable_booleanConnProb3D).fst)
      (fun ω : FiniteMeasure (MarkSpace 3 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10)) ↦
        if (ω : Measure (MarkSpace 3 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10))) univ = 1 then
          klDiv (ω : Measure (MarkSpace 3 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10)))
            ((unitBallSpatialMeasure3D.prod
              (Measure.dirac centerUnitCoverageBall3D).toProbabilityMeasure.toFiniteMeasure :
              FiniteMeasure (MarkSpace 3 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10))) :
              Measure (MarkSpace 3 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10)))
        else ∞) := by
  let q₀ := (Measure.dirac centerUnitCoverageBall3D).toProbabilityMeasure.toFiniteMeasure
  have hq₀_ne : q₀ ≠ 0 := ProbabilityMeasure.toFiniteMeasure_ne_zero _
  have h := not_hasLDP_fst_jointBooleanNetworkLaw_markSpace_mass_one
    (l := (atTop : Filter ℝ)) tendsto_id
    (tendsto_toNNReal_rpow_smul (by norm_num : (-3 : ℝ) + 3 = 0) unitBallSpatialMeasure3D)
    (tendsto_toNNReal_rpow_smul (by norm_num : (2 : ℝ) + (-2) = 0) q₀)
    unitBallSpatialMeasure3D_ne_zero hq₀_ne measurable_booleanConnProb3D
  simp only [id_eq, toNNReal_inv_eq_invSpeedReal] at h
  exact h

end ErrataDisproofs

end Papers.arxiv_2108_11820
