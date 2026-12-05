module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luca Notarnicola, Gabor Wiese, "The Hidden Lattice Problem", arXiv:2111.05436 (v1),
https://arxiv.org/abs/2111.05436. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Heuristic Analysis of Hidden Lattice Algorithms

This file formalizes the heuristic parameter analysis and comparison of the two lattice reduction
algorithms for the Hidden Lattice Problem (HLP). Writing $\log_2$ for the base-$2$ logarithm
(`Real.logb 2`), we define the arithmetic invariant $\Delta$
(`Papers.«arxiv-2111.05436».inverseDensity`), whose reciprocal $\Delta^{-1}$ generalizes knapsack
density to the HLP, together with the dimension-and-reduction threshold functions
$\Delta_{\mathrm{I}}$ (`Papers.«arxiv-2111.05436».deltaI`) and $\Delta_{\mathrm{II}}$
(`Papers.«arxiv-2111.05436».deltaII`). We prove the exact algebraic equivalences between the
modulus-power heuristic bounds, the logarithmic modulus bounds, and the unified inequality
$\Delta > \Delta_*$, establish the large-ambient-dimension limit of $\Delta$ and $\Delta^{-1}$ as
$m \to +\infty$ for $r = 1$, and prove the linear and polynomial asymptotic growth bounds
$\Delta_{\mathrm{I}}(n, \ell n, \iota) = O(n)$,
$\Delta_{\mathrm{II}}(n, \ell n, \iota, \theta) = O(n)$,
$\Delta_{\mathrm{I}}(n, n^\ell, \iota) = O(n^\ell)$, and
$\Delta_{\mathrm{II}}(n, n^\ell, \iota, \theta) = O(n^\ell)$ for $\ell > 1$.

## Main declarations

* `Papers.«arxiv-2111.05436».inverseDensity`: the logarithmic gap invariant
  $\Delta = \log_2(N^{r/n} / \mu^{m/(m-n)})$, together with
  `Papers.«arxiv-2111.05436».inverseDensity_def` and `Papers.«arxiv-2111.05436».inverseDensity_eq`.
* `Papers.«arxiv-2111.05436».deltaI`: the heuristic threshold
  $\Delta_{\mathrm{I}}(n, m, \iota) = m \log_2 \iota + \frac{1}{2} \log_2 (m - n)$, together with
  `Papers.«arxiv-2111.05436».deltaI_def`.
* `Papers.«arxiv-2111.05436».deltaII`: the direct heuristic threshold
  $\Delta_{\mathrm{II}}(n, m, \iota, \theta) = \frac{m^2}{m - n} \log_2 \iota +
  \frac{m}{m - n} \log_2(\theta \sqrt{n} / \sqrt{m})$, together with
  `Papers.«arxiv-2111.05436».deltaII_def`.
* `Papers.«arxiv-2111.05436».heuristic_rpow_algo1_iff_logb`,
  `Papers.«arxiv-2111.05436».heuristic_logb_algo1_iff_deltaI_lt_inverseDensity`,
  `Papers.«arxiv-2111.05436».heuristic_rpow_algo1_iff_deltaI_lt_inverseDensity`: exact equivalences
  between $N^{r/n} > \iota^m (m - n)^{1/2} \mu^{m/(m-n)}$, the base-$2$ logarithmic lower bound on
  $N$, and $\Delta > \Delta_{\mathrm{I}}(n, m, \iota)$.
* `Papers.«arxiv-2111.05436».heuristic_rpow_algo2_iff_logb`,
  `Papers.«arxiv-2111.05436».heuristic_logb_algo2_iff_deltaII_lt_inverseDensity`,
  `Papers.«arxiv-2111.05436».heuristic_rpow_algo2_iff_deltaII_lt_inverseDensity`: exact equivalences
  between the direct threshold bound, the base-$2$ logarithmic lower bound on $N$, and
  $\Delta > \Delta_{\mathrm{II}}(n, m, \iota, \theta)$.
* `Papers.«arxiv-2111.05436».tendsto_inverseDensity_one_atTop`,
  `Papers.«arxiv-2111.05436».tendsto_inv_inverseDensity_one_atTop`,
  `Papers.«arxiv-2111.05436».inv_logb_rpow_div_eq`: limit of $\Delta$ and of the HLP density
  $\Delta^{-1}$ as $m \to +\infty$ when $r = 1$.
* `Papers.«arxiv-2111.05436».isBigO_deltaI_linear`,
  `Papers.«arxiv-2111.05436».isBigO_deltaII_linear`: linear growth bounds
  $\Delta_{\mathrm{I}}(n, \ell n, \iota) = O(n)$ and
  $\Delta_{\mathrm{II}}(n, \ell n, \iota, \theta) = O(n)$ for $\ell > 1$.
* `Papers.«arxiv-2111.05436».isBigO_deltaI_rpow`,
  `Papers.«arxiv-2111.05436».isBigO_deltaII_rpow`: polynomial growth bounds
  $\Delta_{\mathrm{I}}(n, n^\ell, \iota) = O(n^\ell)$ and
  $\Delta_{\mathrm{II}}(n, n^\ell, \iota, \theta) = O(n^\ell)$ for $\ell > 1$.

## Source correspondence

Corresponds to `arXiv:2111.05436v1` (`hidden_lattice.tex`, `\label{s:heuristic}`):

* `\label{eq:heuristic_Nrn_Algo1}`, `\label{eq:logN_Algo1}`:
  `Papers.«arxiv-2111.05436».heuristic_rpow_algo1_iff_logb`,
  `Papers.«arxiv-2111.05436».heuristic_logb_algo1_iff_deltaI_lt_inverseDensity`,
  `Papers.«arxiv-2111.05436».heuristic_rpow_algo1_iff_deltaI_lt_inverseDensity`.
* `\label{eq:heuristic_logN_Algo2_without_prop}`:
  `Papers.«arxiv-2111.05436».heuristic_rpow_algo2_iff_logb`,
  `Papers.«arxiv-2111.05436».heuristic_logb_algo2_iff_deltaII_lt_inverseDensity`,
  `Papers.«arxiv-2111.05436».heuristic_rpow_algo2_iff_deltaII_lt_inverseDensity`.
* `\label{eq:inverse_density}`: `Papers.«arxiv-2111.05436».inverseDensity`,
  `Papers.«arxiv-2111.05436».inverseDensity_eq`.
* `\label{eq:Delta_I}`: `Papers.«arxiv-2111.05436».deltaI`.
* `\label{eq:Delta_II}`: `Papers.«arxiv-2111.05436».deltaII`.
* `\label{rem:density}`: `Papers.«arxiv-2111.05436».tendsto_inverseDensity_one_atTop`,
  `Papers.«arxiv-2111.05436».tendsto_inv_inverseDensity_one_atTop`,
  `Papers.«arxiv-2111.05436».inv_logb_rpow_div_eq`.
* `\label{prop:asymptotic_params}`: `Papers.«arxiv-2111.05436».isBigO_deltaI_linear`,
  `Papers.«arxiv-2111.05436».isBigO_deltaII_linear`,
  `Papers.«arxiv-2111.05436».isBigO_deltaI_rpow`,
  `Papers.«arxiv-2111.05436».isBigO_deltaII_rpow`.

## Formalization notes

None.
-/

public section

open Filter Asymptotics
open scoped Topology

namespace Papers.arxiv_2111_05436

/-! ### Arithmetic invariant and heuristic threshold functions -/

/-- The logarithmic inverse-density invariant
$\Delta = \log_2\bigl(N^{r / n} / \mu^{m / (m - n)}\bigr)$ measuring the arithmetic gap between the
modulus $N$ and the hidden basis norm bound $\mu$ in the Hidden Lattice Problem. -/
noncomputable def inverseDensity (r n m N μ : ℝ) : ℝ :=
  Real.logb 2 (N ^ (r / n) / μ ^ (m / (m - n)))

lemma inverseDensity_def (r n m N μ : ℝ) :
    inverseDensity r n m N μ = Real.logb 2 (N ^ (r / n) / μ ^ (m / (m - n))) := by
  rfl

/-- Algebraic expansion of `Papers.«arxiv-2111.05436».inverseDensity` into a linear combination of
$\log_2 N$ and $\log_2 \mu$ for positive modulus $N > 0$ and basis norm bound $\mu > 0$. -/
theorem inverseDensity_eq {r n m N μ : ℝ} (hN : 0 < N) (hμ : 0 < μ) :
    inverseDensity r n m N μ =
      (r / n) * Real.logb 2 N - (m / (m - n)) * Real.logb 2 μ := by
  rw [inverseDensity_def, Real.logb_div (Real.rpow_pos_of_pos hN _).ne'
    (Real.rpow_pos_of_pos hμ _).ne', Real.logb_rpow_eq_mul_logb_of_pos hN,
    Real.logb_rpow_eq_mul_logb_of_pos hμ]

@[simp, grind =]
lemma inverseDensity_one_modulus (r n m : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    inverseDensity r n m 1 μ = -(m / (m - n)) * Real.logb 2 μ := by
  rw [inverseDensity_eq zero_lt_one hμ]
  simp

@[simp, grind =]
lemma inverseDensity_one_bound (r n m : ℝ) {N : ℝ} (hN : 0 < N) :
    inverseDensity r n m N 1 = (r / n) * Real.logb 2 N := by
  rw [inverseDensity_eq hN zero_lt_one]
  simp

/-- The heuristic threshold function
$\Delta_{\mathrm{I}}(n, m, \iota) = m \log_2 \iota + \frac{1}{2} \log_2(m - n)$ associated with
orthogonal-lattice reduction on the modular orthogonal lattice. -/
noncomputable def deltaI (n m ι : ℝ) : ℝ :=
  m * Real.logb 2 ι + (1 / 2) * Real.logb 2 (m - n)

lemma deltaI_def (n m ι : ℝ) :
    deltaI n m ι = m * Real.logb 2 ι + (1 / 2) * Real.logb 2 (m - n) := by
  rfl

@[simp, grind =]
lemma deltaI_one_right (n m : ℝ) : deltaI n m 1 = (1 / 2) * Real.logb 2 (m - n) := by
  simp [deltaI_def]

/-- The direct heuristic threshold function
$\Delta_{\mathrm{II}}(n, m, \iota, \theta) = \frac{m^2}{m - n} \log_2 \iota +
\frac{m}{m - n} \log_2(\theta \sqrt{n} / \sqrt{m})$ associated with direct lattice reduction on
the modular lattice with gap parameter $\theta$. -/
noncomputable def deltaII (n m ι θ : ℝ) : ℝ :=
  (m ^ 2 / (m - n)) * Real.logb 2 ι +
    (m / (m - n)) * Real.logb 2 (θ * Real.sqrt n / Real.sqrt m)

lemma deltaII_def (n m ι θ : ℝ) :
    deltaII n m ι θ =
      (m ^ 2 / (m - n)) * Real.logb 2 ι +
        (m / (m - n)) * Real.logb 2 (θ * Real.sqrt n / Real.sqrt m) := by
  rfl

@[simp, grind =]
lemma deltaII_one_iota (n m θ : ℝ) :
    deltaII n m 1 θ = (m / (m - n)) * Real.logb 2 (θ * Real.sqrt n / Real.sqrt m) := by
  simp [deltaII_def]

/-! ### Exact equivalences of the heuristic modulus conditions -/

/-- Equivalence between the power inequality $N^{r/n} > \iota^m (m - n)^{1/2} \mu^{m/(m-n)}$ and
the base-$2$ logarithmic lower bound on $N$ for positive parameters with $n < m$. -/
theorem heuristic_rpow_algo1_iff_logb {r n m N μ ι : ℝ}
    (hr : 0 < r) (hn : 0 < n) (hnm : n < m) (hN : 0 < N) (hμ : 0 < μ) (hι : 0 < ι) :
    ι ^ m * (m - n) ^ (1 / 2 : ℝ) * μ ^ (m / (m - n)) < N ^ (r / n) ↔
      m * n / (r * (m - n)) * Real.logb 2 μ + m * n / r * Real.logb 2 ι +
        n / (2 * r) * Real.logb 2 (m - n) < Real.logb 2 N := by
  have hsub : 0 < m - n := sub_pos.mpr hnm
  have htwo : (1 : ℝ) < 2 := one_lt_two
  have hlhs_pos : 0 < ι ^ m * (m - n) ^ (1 / 2 : ℝ) * μ ^ (m / (m - n)) := by positivity
  have hrhs_pos : 0 < N ^ (r / n) := Real.rpow_pos_of_pos hN _
  rw [← Real.logb_lt_logb_iff htwo hlhs_pos hrhs_pos,
    Real.logb_rpow_eq_mul_logb_of_pos hN,
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos hι,
    Real.logb_rpow_eq_mul_logb_of_pos hsub,
    Real.logb_rpow_eq_mul_logb_of_pos hμ]
  have hr_ne : r ≠ 0 := hr.ne'
  have hn_ne : n ≠ 0 := hn.ne'
  have hsub_ne : m - n ≠ 0 := hsub.ne'
  have hrn_pos : 0 < r / n := div_pos hr hn
  rw [← div_lt_iff₀' hrn_pos]
  have h_alg :
      (m * Real.logb 2 ι + 1 / 2 * Real.logb 2 (m - n) + m / (m - n) * Real.logb 2 μ) / (r / n) =
        m * n / (r * (m - n)) * Real.logb 2 μ + m * n / r * Real.logb 2 ι +
          n / (2 * r) * Real.logb 2 (m - n) := by
    field_simp
    ring
  rw [h_alg]

/-- Equivalence between the base-$2$ logarithmic lower bound on $N$ and the inverse-density
threshold condition $\Delta_{\mathrm{I}}(n, m, \iota) < \Delta$ for positive parameters with
$n < m$. -/
theorem heuristic_logb_algo1_iff_deltaI_lt_inverseDensity {r n m N μ ι : ℝ}
    (hr : 0 < r) (hn : 0 < n) (hnm : n < m) (hN : 0 < N) (hμ : 0 < μ) :
    m * n / (r * (m - n)) * Real.logb 2 μ + m * n / r * Real.logb 2 ι +
        n / (2 * r) * Real.logb 2 (m - n) < Real.logb 2 N ↔
      deltaI n m ι < inverseDensity r n m N μ := by
  have hsub : 0 < m - n := sub_pos.mpr hnm
  have hr_ne : r ≠ 0 := hr.ne'
  have hn_ne : n ≠ 0 := hn.ne'
  have hsub_ne : m - n ≠ 0 := hsub.ne'
  have hnr_pos : 0 < n / r := div_pos hn hr
  rw [inverseDensity_eq hN hμ, deltaI_def]
  have h_eq :
      m * n / (r * (m - n)) * Real.logb 2 μ + m * n / r * Real.logb 2 ι +
          n / (2 * r) * Real.logb 2 (m - n) =
        (n / r) *
          ((m * Real.logb 2 ι + 1 / 2 * Real.logb 2 (m - n)) +
            m / (m - n) * Real.logb 2 μ) := by
    field_simp
    ring
  have h_rhs : Real.logb 2 N = (n / r) * (r / n * Real.logb 2 N) := by
    field_simp
  conv_lhs => rw [h_eq, h_rhs]
  rw [mul_lt_mul_iff_right₀ hnr_pos, lt_sub_iff_add_lt]

/-- Direct equivalence between the power inequality $N^{r/n} > \iota^m (m - n)^{1/2} \mu^{m/(m-n)}$
and the inverse-density condition $\Delta_{\mathrm{I}}(n, m, \iota) < \Delta$. -/
theorem heuristic_rpow_algo1_iff_deltaI_lt_inverseDensity {r n m N μ ι : ℝ}
    (hr : 0 < r) (hn : 0 < n) (hnm : n < m) (hN : 0 < N) (hμ : 0 < μ) (hι : 0 < ι) :
    ι ^ m * (m - n) ^ (1 / 2 : ℝ) * μ ^ (m / (m - n)) < N ^ (r / n) ↔
      deltaI n m ι < inverseDensity r n m N μ :=
  (heuristic_rpow_algo1_iff_logb hr hn hnm hN hμ hι).trans
    (heuristic_logb_algo1_iff_deltaI_lt_inverseDensity hr hn hnm hN hμ)

/-- Equivalence between the direct gap inequality
$\theta \iota^m \sqrt{n} \mu N^{1 - r/n} < \sqrt{m} N^{1 - r/m}$ (after cancelling the common
asymptotic Hermite prefactor $(2\pi e)^{-1/2}$ from $\sqrt{\gamma_n}$ and $\sqrt{\gamma_m}$) and
the base-$2$ logarithmic lower bound on $N$ for positive parameters with $n < m$. -/
theorem heuristic_rpow_algo2_iff_logb {r n m N μ ι θ : ℝ}
    (hr : 0 < r) (hn : 0 < n) (hnm : n < m) (hN : 0 < N) (hμ : 0 < μ) (hι : 0 < ι)
    (hθ : 0 < θ) :
    θ * ι ^ m * Real.sqrt n * μ * N ^ (1 - r / n) < Real.sqrt m * N ^ (1 - r / m) ↔
      m * n / (r * (m - n)) * Real.logb 2 μ +
          m / (m - n) * (m * n / r) * Real.logb 2 ι +
          m * n / (r * (m - n)) * Real.logb 2 (θ * Real.sqrt n / Real.sqrt m) <
        Real.logb 2 N := by
  have hm : 0 < m := hn.trans hnm
  have hsub : 0 < m - n := sub_pos.mpr hnm
  have htwo : (1 : ℝ) < 2 := one_lt_two
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hsqm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hlhs_pos : 0 < θ * ι ^ m * Real.sqrt n * μ * N ^ (1 - r / n) := by positivity
  have hrhs_pos : 0 < Real.sqrt m * N ^ (1 - r / m) := by positivity
  rw [← Real.logb_lt_logb_iff htwo hlhs_pos hrhs_pos,
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos hι,
    Real.logb_rpow_eq_mul_logb_of_pos hN,
    Real.logb_rpow_eq_mul_logb_of_pos hN,
    Real.logb_div (mul_pos hθ hsqn).ne' hsqm.ne',
    Real.logb_mul hθ.ne' hsqn.ne']
  have hr_ne : r ≠ 0 := hr.ne'
  have hn_ne : n ≠ 0 := hn.ne'
  have hm_ne : m ≠ 0 := hm.ne'
  have hsub_ne : m - n ≠ 0 := hsub.ne'
  have hcoef_pos : 0 < r * (m - n) / (m * n) := by positivity
  have h_sub_iff :
      Real.logb 2 θ + m * Real.logb 2 ι + Real.logb 2 (Real.sqrt n) + Real.logb 2 μ +
          (1 - r / n) * Real.logb 2 N <
        Real.logb 2 (Real.sqrt m) + (1 - r / m) * Real.logb 2 N ↔
      (Real.logb 2 μ + m * Real.logb 2 ι +
          (Real.logb 2 θ + Real.logb 2 (Real.sqrt n) - Real.logb 2 (Real.sqrt m))) <
        (r * (m - n) / (m * n)) * Real.logb 2 N := by
    have h_diff :
        (1 - r / m) * Real.logb 2 N - (1 - r / n) * Real.logb 2 N =
          (r * (m - n) / (m * n)) * Real.logb 2 N := by
      field_simp
      ring
    constructor <;> intro h
    · linarith
    · linarith
  rw [h_sub_iff, ← div_lt_iff₀' hcoef_pos]
  have h_alg :
      (Real.logb 2 μ + m * Real.logb 2 ι +
          (Real.logb 2 θ + Real.logb 2 (Real.sqrt n) - Real.logb 2 (Real.sqrt m))) /
          (r * (m - n) / (m * n)) =
        m * n / (r * (m - n)) * Real.logb 2 μ +
          m / (m - n) * (m * n / r) * Real.logb 2 ι +
          m * n / (r * (m - n)) *
            (Real.logb 2 θ + Real.logb 2 (Real.sqrt n) - Real.logb 2 (Real.sqrt m)) := by
    field_simp
  rw [h_alg]

/-- Equivalence between the direct base-$2$ logarithmic lower bound on $N$ and the inverse-density
threshold condition $\Delta_{\mathrm{II}}(n, m, \iota, \theta) < \Delta$ for positive parameters
with $n < m$. -/
theorem heuristic_logb_algo2_iff_deltaII_lt_inverseDensity {r n m N μ ι θ : ℝ}
    (hr : 0 < r) (hn : 0 < n) (hnm : n < m) (hN : 0 < N) (hμ : 0 < μ) :
    m * n / (r * (m - n)) * Real.logb 2 μ +
        m / (m - n) * (m * n / r) * Real.logb 2 ι +
        m * n / (r * (m - n)) * Real.logb 2 (θ * Real.sqrt n / Real.sqrt m) <
      Real.logb 2 N ↔
      deltaII n m ι θ < inverseDensity r n m N μ := by
  have hsub : 0 < m - n := sub_pos.mpr hnm
  have hr_ne : r ≠ 0 := hr.ne'
  have hn_ne : n ≠ 0 := hn.ne'
  have hsub_ne : m - n ≠ 0 := hsub.ne'
  have hnr_pos : 0 < n / r := div_pos hn hr
  rw [inverseDensity_eq hN hμ, deltaII_def]
  have h_eq :
      m * n / (r * (m - n)) * Real.logb 2 μ +
          m / (m - n) * (m * n / r) * Real.logb 2 ι +
          m * n / (r * (m - n)) * Real.logb 2 (θ * Real.sqrt n / Real.sqrt m) =
        (n / r) *
          ((m ^ 2 / (m - n) * Real.logb 2 ι +
              m / (m - n) * Real.logb 2 (θ * Real.sqrt n / Real.sqrt m)) +
            m / (m - n) * Real.logb 2 μ) := by
    field_simp
    ring
  have h_rhs : Real.logb 2 N = (n / r) * (r / n * Real.logb 2 N) := by
    field_simp
  conv_lhs => rw [h_eq, h_rhs]
  rw [mul_lt_mul_iff_right₀ hnr_pos, lt_sub_iff_add_lt]

/-- Direct equivalence between the direct gap inequality
$\theta \iota^m \sqrt{n} \mu N^{1 - r/n} < \sqrt{m} N^{1 - r/m}$ and the inverse-density condition
$\Delta_{\mathrm{II}}(n, m, \iota, \theta) < \Delta$. -/
theorem heuristic_rpow_algo2_iff_deltaII_lt_inverseDensity {r n m N μ ι θ : ℝ}
    (hr : 0 < r) (hn : 0 < n) (hnm : n < m) (hN : 0 < N) (hμ : 0 < μ) (hι : 0 < ι)
    (hθ : 0 < θ) :
    θ * ι ^ m * Real.sqrt n * μ * N ^ (1 - r / n) < Real.sqrt m * N ^ (1 - r / m) ↔
      deltaII n m ι θ < inverseDensity r n m N μ :=
  (heuristic_rpow_algo2_iff_logb hr hn hnm hN hμ hι hθ).trans
    (heuristic_logb_algo2_iff_deltaII_lt_inverseDensity hr hn hnm hN hμ)

/-! ### Asymptotic density limit as $m \to +\infty$ -/

private lemma tendsto_div_sub_const_atTop (n : ℝ) :
    Tendsto (fun m : ℝ ↦ m / (m - n)) atTop (𝓝 1) := by
  have h_inv : Tendsto (fun m : ℝ ↦ n * m⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul n
  have h_sub : Tendsto (fun m : ℝ ↦ 1 - n * m⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h_inv
  have h_div : Tendsto (fun m : ℝ ↦ (1 - n * m⁻¹)⁻¹) atTop (𝓝 1) := by
    simpa using h_sub.inv₀ one_ne_zero
  refine h_div.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 n)] with m hm
  have hm0 : m ≠ 0 := (lt_of_le_of_lt (le_max_left 0 n) hm).ne'
  field_simp

/-- As the ambient dimension $m \to +\infty$ with $r = 1$ and fixed $N > 0$, $\mu > 0$, the
inverse-density invariant $\Delta = \log_2(N^{1/n} / \mu^{m/(m-n)})$ converges to
$\log_2(N^{1/n} / \mu)$. -/
theorem tendsto_inverseDensity_one_atTop (n : ℝ) {N μ : ℝ} (hN : 0 < N) (hμ : 0 < μ) :
    Tendsto (fun m : ℝ ↦ inverseDensity 1 n m N μ) atTop
      (𝓝 (Real.logb 2 (N ^ (1 / n) / μ))) := by
  have h_rpow : Tendsto (fun m : ℝ ↦ μ ^ (m / (m - n))) atTop (𝓝 (μ ^ (1 : ℝ))) :=
    (Real.continuousAt_const_rpow hμ.ne').tendsto.comp (tendsto_div_sub_const_atTop n)
  rw [Real.rpow_one] at h_rpow
  have h_quot : Tendsto (fun m : ℝ ↦ N ^ (1 / n) / μ ^ (m / (m - n))) atTop
      (𝓝 (N ^ (1 / n) / μ)) :=
    tendsto_const_nhds.div h_rpow hμ.ne'
  have h_ne : N ^ (1 / n) / μ ≠ 0 := div_ne_zero (Real.rpow_pos_of_pos hN _).ne' hμ.ne'
  exact h_quot.logb h_ne

/-- Algebraic identity $1 / \log_2(N^{1/n} / \mu) = n / \log_2(N / \mu^n)$ relating the limiting
HLP density for $r = 1$ to the classical hidden subset sum density expression. -/
theorem inv_logb_rpow_div_eq {n N μ : ℝ} (hn : 0 < n) (hN : 0 < N) (hμ : 0 < μ) :
    (Real.logb 2 (N ^ (1 / n) / μ))⁻¹ = n / Real.logb 2 (N / μ ^ n) := by
  have hn_ne : n ≠ 0 := hn.ne'
  rw [Real.logb_div (Real.rpow_pos_of_pos hN _).ne' hμ.ne',
    Real.logb_rpow_eq_mul_logb_of_pos hN,
    Real.logb_div hN.ne' (Real.rpow_pos_of_pos hμ _).ne',
    Real.logb_rpow_eq_mul_logb_of_pos hμ]
  have h_denom : 1 / n * Real.logb 2 N - Real.logb 2 μ =
      (Real.logb 2 N - n * Real.logb 2 μ) / n := by
    field_simp
  rw [h_denom, inv_div]

/-- As $m \to +\infty$ with $r = 1$ and $0 < \mu < N^{1/n}$ (or more generally
$\mu \neq N^{1/n}$), the HLP density $\Delta^{-1}$ converges to
$1 / \log_2(N^{1/n} / \mu) = n / \log_2(N / \mu^n)$. -/
theorem tendsto_inv_inverseDensity_one_atTop {n N μ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hgap : μ < N ^ (1 / n)) :
    Tendsto (fun m : ℝ ↦ (inverseDensity 1 n m N μ)⁻¹) atTop
      (𝓝 ((Real.logb 2 (N ^ (1 / n) / μ))⁻¹)) := by
  have h_one_lt : 1 < N ^ (1 / n) / μ := (one_lt_div hμ).mpr hgap
  have h_log_pos : 0 < Real.logb 2 (N ^ (1 / n) / μ) := Real.logb_pos one_lt_two h_one_lt
  exact (tendsto_inverseDensity_one_atTop n hN hμ).inv₀ h_log_pos.ne'

/-! ### Asymptotic parameter growth bounds -/

private lemma isLittleO_logb_rpow_atTop {b r : ℝ} (hr : 0 < r) :
    Real.logb b =o[atTop] (fun x : ℝ ↦ x ^ r) :=
  (Real.isBigO_logb_log.mono le_top).trans_isLittleO (isLittleO_log_rpow_atTop hr)

private lemma isBigO_logb_const_mul_natCast_id (c : ℝ) :
    (fun n : ℕ ↦ Real.logb 2 (c * (n : ℝ))) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have h1 : (fun x : ℝ ↦ Real.logb 2 (c * x)) =O[atTop] Real.log :=
    Real.isBigO_logb_const_mul_log_atTop c
  have h2 : Real.log =o[atTop] (fun x : ℝ ↦ x) := by
    simpa using isLittleO_log_rpow_atTop zero_lt_one
  exact (h1.trans h2.isBigO).comp_tendsto tendsto_natCast_atTop_atTop

/-- When $m = \ell n$ with $\ell > 1$, the first heuristic threshold satisfies
$\Delta_{\mathrm{I}}(n, \ell n, \iota) = O(n)$ as $n \to \infty$. -/
theorem isBigO_deltaI_linear {ℓ : ℝ} (hℓ : 1 < ℓ) (ι : ℝ) :
    (fun n : ℕ ↦ deltaI n (ℓ * n) ι) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have h_term1 : (fun n : ℕ ↦ (ℓ * (n : ℝ)) * Real.logb 2 ι) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    have h_eq : (fun n : ℕ ↦ (ℓ * (n : ℝ)) * Real.logb 2 ι) =
        fun n : ℕ ↦ (ℓ * Real.logb 2 ι) * (n : ℝ) := by
      ext n; ring
    rw [h_eq]
    exact (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).const_mul_left _
  have h_term2 :
      (fun n : ℕ ↦ (1 / 2 : ℝ) * Real.logb 2 (ℓ * (n : ℝ) - (n : ℝ))) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ)) := by
    have h_eq : (fun n : ℕ ↦ (1 / 2 : ℝ) * Real.logb 2 (ℓ * (n : ℝ) - (n : ℝ))) =
        fun n : ℕ ↦ (1 / 2 : ℝ) * Real.logb 2 ((ℓ - 1) * (n : ℝ)) := by
      ext n; congr 2; ring
    rw [h_eq]
    have hℓ_sub : 0 < ℓ - 1 := sub_pos.mpr hℓ
    exact (isBigO_logb_const_mul_natCast_id (ℓ - 1)).const_mul_left (1 / 2)
  simpa only [deltaI_def] using h_term1.add h_term2

/-- When $m = \ell n$ with $\ell > 1$, the second heuristic threshold satisfies
$\Delta_{\mathrm{II}}(n, \ell n, \iota, \theta) = O(n)$ as $n \to \infty$. -/
theorem isBigO_deltaII_linear {ℓ : ℝ} (hℓ : 1 < ℓ) (ι θ : ℝ) :
    (fun n : ℕ ↦ deltaII n (ℓ * n) ι θ) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have hℓ_pos : 0 < ℓ := zero_lt_one.trans hℓ
  have hℓ_sub : 0 < ℓ - 1 := sub_pos.mpr hℓ
  have h_ev : (fun n : ℕ ↦ deltaII n (ℓ * n) ι θ) =ᶠ[atTop]
      fun n : ℕ ↦
        (ℓ ^ 2 / (ℓ - 1) * Real.logb 2 ι) * (n : ℝ) +
          (ℓ / (ℓ - 1) * Real.logb 2 (θ / Real.sqrt ℓ)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hsqn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hℓ_sub_ne : ℓ - 1 ≠ 0 := hℓ_sub.ne'
    rw [deltaII_def, Real.sqrt_mul hℓ_pos.le]
    have h_quot : (ℓ * (n : ℝ)) ^ 2 / (ℓ * (n : ℝ) - (n : ℝ)) =
        (ℓ ^ 2 / (ℓ - 1)) * (n : ℝ) := by
      field_simp
    have h_quot2 : (ℓ * (n : ℝ)) / (ℓ * (n : ℝ) - (n : ℝ)) = ℓ / (ℓ - 1) := by
      field_simp
    have h_sq : θ * Real.sqrt n / (Real.sqrt ℓ * Real.sqrt n) = θ / Real.sqrt ℓ := by
      field_simp
    rw [h_quot, h_quot2, h_sq]
    ring
  refine IsBigO.congr' ?_ h_ev.symm EventuallyEq.rfl
  have h_lin :
      (fun n : ℕ ↦ (ℓ ^ 2 / (ℓ - 1) * Real.logb 2 ι) * (n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ)) :=
    (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).const_mul_left _
  have h_const :
      (fun _ : ℕ ↦ ℓ / (ℓ - 1) * Real.logb 2 (θ / Real.sqrt ℓ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ)) := by
    refine isBigO_iff.mpr ⟨|ℓ / (ℓ - 1) * Real.logb 2 (θ / Real.sqrt ℓ)| + 1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (zero_le_one.trans hn1)]
    nlinarith [abs_nonneg (ℓ / (ℓ - 1) * Real.logb 2 (θ / Real.sqrt ℓ))]
  exact h_lin.add h_const

private lemma tendsto_natCast_rpow_sub_atTop {ℓ : ℝ} (hℓ : 1 < ℓ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ℓ - (n : ℝ)) atTop atTop := by
  have h_sub_pos : 0 < ℓ - 1 := sub_pos.mpr hℓ
  have h_rpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (ℓ - 1) - 1) atTop atTop :=
    Filter.Tendsto.atTop_add
      ((tendsto_rpow_atTop h_sub_pos).comp tendsto_natCast_atTop_atTop) tendsto_const_nhds
  have h_prod : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) ^ (ℓ - 1) - 1)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ h_rpow
  refine h_prod.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [mul_sub, mul_one, ← Real.rpow_one_add' hn_pos.le (by linarith)]
  ring_nf

private lemma eventually_le_half_rpow_sub {ℓ : ℝ} (hℓ : 1 < ℓ) :
    ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) * (n : ℝ) ^ ℓ ≤ (n : ℝ) ^ ℓ - (n : ℝ) := by
  have h_sub_pos : 0 < ℓ - 1 := sub_pos.mpr hℓ
  have h_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (ℓ - 1)) atTop atTop :=
    (tendsto_rpow_atTop h_sub_pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, h_tendsto.eventually_ge_atTop 2] with n hn hpow
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_split : (n : ℝ) ^ ℓ = (n : ℝ) * (n : ℝ) ^ (ℓ - 1) := by
    rw [← Real.rpow_one_add' hn_pos.le (by linarith)]
    ring_nf
  nlinarith

/-- When $m = n^\ell$ with $\ell > 1$, the first heuristic threshold satisfies
$\Delta_{\mathrm{I}}(n, n^\ell, \iota) = O(n^\ell)$ as $n \to \infty$. -/
theorem isBigO_deltaI_rpow {ℓ : ℝ} (hℓ : 1 < ℓ) (ι : ℝ) :
    (fun n : ℕ ↦ deltaI n ((n : ℝ) ^ ℓ) ι) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ ℓ) := by
  have h_term1 :
      (fun n : ℕ ↦ (n : ℝ) ^ ℓ * Real.logb 2 ι) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ ℓ) := by
    have h_eq : (fun n : ℕ ↦ (n : ℝ) ^ ℓ * Real.logb 2 ι) =
        fun n : ℕ ↦ Real.logb 2 ι * (n : ℝ) ^ ℓ := by
      ext n; ring
    rw [h_eq]
    exact (isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ ℓ) atTop).const_mul_left _
  have h_log_o :
      (fun n : ℕ ↦ Real.logb 2 ((n : ℝ) ^ ℓ - (n : ℝ))) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ℓ - (n : ℝ)) := by
    have ho : Real.logb 2 =o[atTop] (fun x : ℝ ↦ x) := by
      simpa using isLittleO_logb_rpow_atTop zero_lt_one
    exact ho.isBigO.comp_tendsto (tendsto_natCast_rpow_sub_atTop hℓ)
  have h_sub_le :
      (fun n : ℕ ↦ (n : ℝ) ^ ℓ - (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ ℓ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_le_half_rpow_sub hℓ, eventually_gt_atTop 0] with n hhalf hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hrpow_pos : 0 < (n : ℝ) ^ ℓ := Real.rpow_pos_of_pos hn_pos _
    have hsub_nonneg : 0 ≤ (n : ℝ) ^ ℓ - (n : ℝ) := by linarith
    rw [one_mul, Real.norm_of_nonneg hsub_nonneg, Real.norm_of_nonneg hrpow_pos.le]
    linarith
  have h_term2 :
      (fun n : ℕ ↦ (1 / 2 : ℝ) * Real.logb 2 ((n : ℝ) ^ ℓ - (n : ℝ))) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ℓ) :=
    (h_log_o.trans h_sub_le).const_mul_left (1 / 2)
  simpa only [deltaI_def] using h_term1.add h_term2

/-- When $m = n^\ell$ with $\ell > 1$, the second heuristic threshold satisfies
$\Delta_{\mathrm{II}}(n, n^\ell, \iota, \theta) = O(n^\ell)$ as $n \to \infty$. -/
theorem isBigO_deltaII_rpow {ℓ : ℝ} (hℓ : 1 < ℓ) (ι θ : ℝ) :
    (fun n : ℕ ↦ deltaII n ((n : ℝ) ^ ℓ) ι θ) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ ℓ) := by
  have hℓ_pos : 0 < ℓ := zero_lt_one.trans hℓ
  have h_ratio_bound :
      (fun n : ℕ ↦ (n : ℝ) ^ ℓ / ((n : ℝ) ^ ℓ - (n : ℝ))) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_le_half_rpow_sub hℓ, eventually_gt_atTop 0] with n hhalf hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hrpow_pos : 0 < (n : ℝ) ^ ℓ := Real.rpow_pos_of_pos hn_pos _
    have hsub_pos : 0 < (n : ℝ) ^ ℓ - (n : ℝ) := by linarith
    rw [Real.norm_of_nonneg (div_pos hrpow_pos hsub_pos).le, norm_one, mul_one,
      div_le_iff₀ hsub_pos]
    linarith
  have h_term1 :
      (fun n : ℕ ↦ ((n : ℝ) ^ ℓ) ^ 2 / ((n : ℝ) ^ ℓ - (n : ℝ)) * Real.logb 2 ι) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ℓ) := by
    have h_rewrite :
        (fun n : ℕ ↦ ((n : ℝ) ^ ℓ) ^ 2 / ((n : ℝ) ^ ℓ - (n : ℝ)) * Real.logb 2 ι) =
          fun n : ℕ ↦
            Real.logb 2 ι *
              (((n : ℝ) ^ ℓ / ((n : ℝ) ^ ℓ - (n : ℝ))) * (n : ℝ) ^ ℓ) := by
      ext n; ring
    rw [h_rewrite]
    have h_prod := h_ratio_bound.mul (isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ ℓ) atTop)
    simp only [one_mul] at h_prod
    exact h_prod.const_mul_left (Real.logb 2 ι)
  have h_log_arg :
      (fun n : ℕ ↦ Real.logb 2 (θ * Real.sqrt n / Real.sqrt ((n : ℝ) ^ ℓ))) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ℓ) := by
    rcases eq_or_ne θ 0 with rfl | hθ
    · simp only [zero_mul, zero_div, Real.logb_zero, isBigO_zero]
    · have h_ev :
          (fun n : ℕ ↦ Real.logb 2 (θ * Real.sqrt n / Real.sqrt ((n : ℝ) ^ ℓ))) =ᶠ[atTop]
            fun n : ℕ ↦ Real.logb 2 θ + ((1 - ℓ) / 2) * Real.logb 2 (n : ℝ) := by
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hsq_eq : Real.sqrt n / Real.sqrt ((n : ℝ) ^ ℓ) = (n : ℝ) ^ ((1 - ℓ) / 2) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_sub hn_pos]
          congr 1
          ring
        rw [mul_div_assoc, hsq_eq,
          Real.logb_mul hθ (Real.rpow_pos_of_pos hn_pos _).ne',
          Real.logb_rpow_eq_mul_logb_of_pos hn_pos]
      refine IsBigO.congr' ?_ h_ev.symm EventuallyEq.rfl
      have h_const : (fun _ : ℕ ↦ Real.logb 2 θ) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ ℓ) := by
        refine IsBigO.of_bound (|Real.logb 2 θ| + 1) ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
        have hrpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ℓ := Real.one_le_rpow hn1 hℓ_pos.le
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (zero_le_one.trans hrpow1)]
        nlinarith [abs_nonneg (Real.logb 2 θ)]
      have h_log_n :
          (fun n : ℕ ↦ ((1 - ℓ) / 2) * Real.logb 2 (n : ℝ)) =O[atTop]
            (fun n : ℕ ↦ (n : ℝ) ^ ℓ) :=
        ((isLittleO_logb_rpow_atTop hℓ_pos).isBigO.comp_tendsto
          tendsto_natCast_atTop_atTop).const_mul_left _
      exact h_const.add h_log_n
  have h_term2 :
      (fun n : ℕ ↦
          ((n : ℝ) ^ ℓ / ((n : ℝ) ^ ℓ - (n : ℝ))) *
            Real.logb 2 (θ * Real.sqrt n / Real.sqrt ((n : ℝ) ^ ℓ))) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ℓ) := by
    simpa only [one_mul] using h_ratio_bound.mul h_log_arg
  simpa only [deltaII_def] using h_term1.add h_term2

end Papers.arxiv_2111_05436

end
