module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roya Paridar, Nader Mokari, Eduard
   Jorswieck, Mohammad Reza Javan, "On the Reception Process of Molecular Communication-Based
   Drug Delivery", arXiv:2112.12485 (v1), https://arxiv.org/abs/2112.12485. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2112_12485.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# $M/M/1/1$ and $M/M/N_r/N_m$ Queuing Model, Finite Capacity, and Small-$\Delta t$ Asymptotics

Formalization of Sections III.A, III.B.2, III.B.4, III.C, and Appendix A of Paridar, Mokari,
Jorswieck, and Javan (`arXiv:2112.12485v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_12485.mm11_detailed_balance`,
  `Papers.arxiv_2112_12485.mm11_stationary_sum_one`,
  `Papers.arxiv_2112_12485.mm11_stationary_unique`,
  `Papers.arxiv_2112_12485.mm11_flow_conservation`,
  `Papers.arxiv_2112_12485.rejectionProb_eq_one_sub_unbinding_div`,
  `Papers.arxiv_2112_12485.rejectionRate_quadratic_iff`,
  `Papers.arxiv_2112_12485.rejectionRate_unique_nonneg`: balance, flow conservation, and
  unique nonnegative quadratic root $\gamma$ of the $M/M/1/1$ system.
- `Papers.arxiv_2112_12485.mmNrNmUnbindingRate_eq_of_le`,
  `Papers.arxiv_2112_12485.mmNrNmUnbindingRate_eq_of_gt`,
  `Papers.arxiv_2112_12485.mmNrNmRejectionRate_eq_of_le`,
  `Papers.arxiv_2112_12485.mmNrNmRejectionRate_eq_of_gt`,
  `Papers.arxiv_2112_12485.mmNrNmUnbindingRate_mono_state`,
  `Papers.arxiv_2112_12485.mmNrNmUnbindingRate_mono_receptors`,
  `Papers.arxiv_2112_12485.mmNrNmRejectionRate_mono_state`,
  `Papers.arxiv_2112_12485.mmNrNmRejectionRate_mono_receptors`,
  `Papers.arxiv_2112_12485.mmNrNmRejectionRate_const_below_threshold`: closed-form
  triangular-sum formulas and monotonicity/threshold properties in $i$ and $N_r$.
- `Papers.arxiv_2112_12485.mmNrNmBirthDeathWeight`,
  `Papers.arxiv_2112_12485.mmNrNmStationaryDist`,
  `Papers.arxiv_2112_12485.mmNrNmStationaryDist_detailed_balance`,
  `Papers.arxiv_2112_12485.mmNrNmStationaryDist_sum_one`,
  `Papers.arxiv_2112_12485.mmNrNmStationaryDist_pos`: normalized stationary distribution on
  $\{0, \dots, N_m\}$.
- `Papers.arxiv_2112_12485.receptionCapacity_volume_le`,
  `Papers.arxiv_2112_12485.tendsto_binomial_pmf_poisson`: spherical-shell packing bound and
  Binomial-to-Poisson arrival limit.
- `Papers.arxiv_2112_12485.integral_exponentialPDFReal_Ioc`,
  `Papers.arxiv_2112_12485.tendsto_exponential_cdf_little_o`,
  `Papers.arxiv_2112_12485.tendsto_multi_receptor_unbinding_little_o`: Appendix A small-$\Delta t$
  exponential unbinding Taylor asymptotics.

## Source correspondence

Compiled source `Queuing_theory.tex` (`arXiv:2112.12485v1`):
- Section III.B.2, Eqs. `\eqref{eq:relation}`–`\eqref{eq:gammaaaa}`.
- Section III.A, III.B.4 & III.C, Eqs. `\eqref{eq:prob-density}`, `\eqref{eq:params1}`,
  `\eqref{eq:params2}`, `\eqref{eq:binom}`, `\eqref{eq:num_molecule}`, plus Fig. 10 behaviors.
- Appendix A, Eqs. `\eqref{eq:1}`–`\eqref{eq:4}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_12485

open Filter MeasureTheory Topology

/-! ### Section III.B.2: $M/M/1/1$ Balance, Rejection Probability, and Rejection Rate -/

/-- Detailed balance (`\eqref{eq:single_relation}`) in the $M/M/1/1$ queuing model:
$\lambda P_0 = (\mu + \gamma) P_1$. -/
theorem mm11_detailed_balance (lam mu gamma : ℝ) :
    lam * mm11StationaryZero lam mu gamma = (mu + gamma) * mm11StationaryOne lam mu gamma := by
  simp only [mm11StationaryZero_apply, mm11StationaryOne_apply]
  ring

/-- Probability normalization (`\eqref{eq:sum_rule}`) in the $M/M/1/1$ queuing model:
$P_0 + P_1 = 1$ whenever $\mu + \gamma + \lambda \ne 0$. -/
theorem mm11_stationary_sum_one {lam mu gamma : ℝ} (h : mu + gamma + lam ≠ 0) :
    mm11StationaryZero lam mu gamma + mm11StationaryOne lam mu gamma = 1 := by
  simp only [mm11StationaryZero_apply, mm11StationaryOne_apply]
  rw [← add_div, div_self h]

/-- Nonnegativity of the empty-system steady-state probability $P_0 \ge 0$ for
$\lambda, \mu, \gamma \ge 0$. -/
theorem mm11StationaryZero_nonneg {lam mu gamma : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hgamma : 0 ≤ gamma) :
    0 ≤ mm11StationaryZero lam mu gamma := by
  rw [mm11StationaryZero_apply]
  exact div_nonneg (by linarith) (by linarith)

/-- Nonnegativity of the occupied-system steady-state probability $P_1 \ge 0$ for
$\lambda, \mu, \gamma \ge 0$. -/
theorem mm11StationaryOne_nonneg {lam mu gamma : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hgamma : 0 ≤ gamma) :
    0 ≤ mm11StationaryOne lam mu gamma := by
  rw [mm11StationaryOne_apply]
  exact div_nonneg hlam (by linarith)

/-- Uniqueness of the $M/M/1/1$ stationary distribution
(`\eqref{eq:single_relation}`–`\eqref{eq:P0single}`): any pair $(P_0, P_1)$ solving
$\lambda P_0 = (\mu + \gamma) P_1$ and $P_0 + P_1 = 1$ equals
$(\frac{\mu + \gamma}{\mu + \gamma + \lambda}, \frac{\lambda}{\mu + \gamma + \lambda})$. -/
theorem mm11_stationary_unique {lam mu gamma P₀ P₁ : ℝ}
    (hsum_ne : mu + gamma + lam ≠ 0)
    (hbal : lam * P₀ = (mu + gamma) * P₁)
    (hsum : P₀ + P₁ = 1) :
    P₀ = mm11StationaryZero lam mu gamma ∧ P₁ = mm11StationaryOne lam mu gamma := by
  simp only [mm11StationaryZero_apply, mm11StationaryOne_apply]
  constructor
  · have hmul : P₀ * (mu + gamma + lam) = mu + gamma := by
      linear_combination (mu + gamma) * hsum + hbal
    exact eq_div_of_mul_eq hsum_ne hmul
  · have hmul : P₁ * (mu + gamma + lam) = lam := by
      linear_combination lam * hsum - hbal
    exact eq_div_of_mul_eq hsum_ne hmul

/-- Steady-state flow conservation (`\eqref{eq:equalizing}`):
$\mu (1 - P_0) = \lambda (1 - P_{\mathrm{rej}})$. -/
theorem mm11_flow_conservation {lam mu gamma : ℝ} (h : mu + gamma + lam ≠ 0) :
    mu * (1 - mm11StationaryZero lam mu gamma) = lam * (1 - rejectionProb lam mu gamma) := by
  simp only [mm11StationaryZero_apply, rejectionProb_apply]
  field_simp
  ring

/-- Expression of the rejection probability (`\eqref{eq:p_rej}` to `\eqref{eq:p_rej2}`):
$1 - \frac{\mu(1 - P_0)}{\lambda} = P_{\mathrm{rej}} =
\frac{\gamma + \lambda}{\mu + \gamma + \lambda}$. -/
theorem rejectionProb_eq_one_sub_unbinding_div {lam mu gamma : ℝ}
    (hlam : lam ≠ 0) (h : mu + gamma + lam ≠ 0) :
    1 - mu * (1 - mm11StationaryZero lam mu gamma) / lam = rejectionProb lam mu gamma := by
  simp only [mm11StationaryZero_apply, rejectionProb_apply]
  field_simp
  ring

/-- Equivalence of the self-consistency relation $\gamma = \lambda P_{\mathrm{rej}}$
(`\eqref{eq:gamma_final}`) with the quadratic equation $\gamma^2 + \mu\gamma - \lambda^2 = 0$
(`\eqref{eq:quadratic}`) for $\lambda, \gamma \ge 0$ and $\mu > 0$. -/
theorem rejectionRate_quadratic_iff {lam mu gamma : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hgamma : 0 ≤ gamma) :
    gamma = lam * rejectionProb lam mu gamma ↔ gamma ^ 2 + mu * gamma - lam ^ 2 = 0 := by
  have hd : mu + gamma + lam ≠ 0 := by linarith
  rw [rejectionProb_apply, ← mul_div_assoc, eq_div_iff hd]
  constructor <;> intro h <;> linear_combination h

/-- Nonnegativity of the closed-form rejection rate $\gamma \ge 0$ for $\mu \ge 0$. -/
theorem rejectionRate_nonneg {lam mu : ℝ} (hmu : 0 ≤ mu) :
    0 ≤ rejectionRate lam mu := by
  rw [rejectionRate_apply]
  have hsq : mu ≤ Real.sqrt (mu ^ 2 + 4 * lam ^ 2) := by
    calc
      mu = Real.sqrt (mu ^ 2) := (Real.sqrt_sq hmu).symm
      _ ≤ Real.sqrt (mu ^ 2 + 4 * lam ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg lam])
  linarith

/-- Strict positivity of the closed-form rejection rate $\gamma > 0$ for $\lambda > 0$ and
$\mu \ge 0$. -/
theorem rejectionRate_pos {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) :
    0 < rejectionRate lam mu := by
  rw [rejectionRate_apply]
  have hsq : mu < Real.sqrt (mu ^ 2 + 4 * lam ^ 2) := by
    calc
      mu = Real.sqrt (mu ^ 2) := (Real.sqrt_sq hmu).symm
      _ < Real.sqrt (mu ^ 2 + 4 * lam ^ 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg mu) (by linarith [sq_pos_of_pos hlam])
  linarith

/-- Unique nonnegative solution (`\eqref{eq:gammaaaa}`): for $\lambda, \gamma \ge 0$ and $\mu > 0$,
$\gamma = \lambda P_{\mathrm{rej}}$ holds if and only if
$\gamma = \frac{1}{2}\left(\sqrt{\mu^2 + 4\lambda^2} - \mu\right)$. -/
theorem rejectionRate_unique_nonneg {lam mu gamma : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hgamma : 0 ≤ gamma) :
    gamma = lam * rejectionProb lam mu gamma ↔ gamma = rejectionRate lam mu := by
  rw [rejectionRate_quadratic_iff hlam hmu hgamma, rejectionRate_apply]
  have hdisc : Real.sqrt (mu ^ 2 + 4 * lam ^ 2) ^ 2 = mu ^ 2 + 4 * lam ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hfac : 4 * (gamma ^ 2 + mu * gamma - lam ^ 2) =
      (2 * gamma + mu - Real.sqrt (mu ^ 2 + 4 * lam ^ 2)) *
        (2 * gamma + mu + Real.sqrt (mu ^ 2 + 4 * lam ^ 2)) := by
    calc
      4 * (gamma ^ 2 + mu * gamma - lam ^ 2)
        = (2 * gamma + mu) ^ 2 - (mu ^ 2 + 4 * lam ^ 2) := by ring
      _ = (2 * gamma + mu) ^ 2 - Real.sqrt (mu ^ 2 + 4 * lam ^ 2) ^ 2 := by rw [hdisc]
      _ = (2 * gamma + mu - Real.sqrt (mu ^ 2 + 4 * lam ^ 2)) *
            (2 * gamma + mu + Real.sqrt (mu ^ 2 + 4 * lam ^ 2)) := by ring
  have hpos : 0 < 2 * gamma + mu + Real.sqrt (mu ^ 2 + 4 * lam ^ 2) := by
    linarith [Real.sqrt_nonneg (mu ^ 2 + 4 * lam ^ 2)]
  constructor
  · intro hq
    have hprod : (2 * gamma + mu - Real.sqrt (mu ^ 2 + 4 * lam ^ 2)) *
        (2 * gamma + mu + Real.sqrt (mu ^ 2 + 4 * lam ^ 2)) = 0 := by
      rw [← hfac, hq, mul_zero]
    have hdiff : 2 * gamma + mu - Real.sqrt (mu ^ 2 + 4 * lam ^ 2) = 0 :=
      (mul_eq_zero.mp hprod).resolve_right hpos.ne'
    linarith
  · intro heq
    have hdiff : 2 * gamma + mu - Real.sqrt (mu ^ 2 + 4 * lam ^ 2) = 0 := by linarith
    have hprod : 4 * (gamma ^ 2 + mu * gamma - lam ^ 2) = 0 := by
      rw [hfac, hdiff, zero_mul]
    linarith

/-! ### Section III.A, III.B.4 & III.C: $M/M/N_r/N_m$ Rates, Stationary Distribution & Capacity -/

private lemma two_mul_sum_range_sub {m i : ℕ} (hm : m ≤ i) :
    2 * ∑ k ∈ Finset.range (m + 1), (i - k) = (m + 1) * (2 * i - m) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih (Nat.le_of_succ_le hm)]
    zify [hm, Nat.le_of_succ_le hm, (by omega : m ≤ 2 * i), (by omega : m + 1 ≤ 2 * i)]
    ring

private lemma sum_range_sub_cast_eq {m i : ℕ} (hm : m ≤ i) :
    (∑ k ∈ Finset.range (m + 1), ((i - k : ℕ) : ℝ)) =
      (((m + 1) * (2 * i - m) : ℕ) : ℝ) / 2 := by
  have hnat : 2 * ∑ k ∈ Finset.range (m + 1), (i - k) = (m + 1) * (2 * i - m) :=
    two_mul_sum_range_sub hm
  have hreal : (2 : ℝ) * ∑ k ∈ Finset.range (m + 1), ((i - k : ℕ) : ℝ) =
      (((m + 1) * (2 * i - m) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Closed-form triangular evaluation of $\mu_i$ (`\eqref{eq:params1}`) when $i \le N_r$:
$\mu_i = \frac{i(i + 1)}{2}\mu$. -/
theorem mmNrNmUnbindingRate_eq_of_le {Nr i : ℕ} (mu : ℝ) (hi : i ≤ Nr) :
    mmNrNmUnbindingRate Nr mu i = ((i * (i + 1) : ℕ) : ℝ) / 2 * mu := by
  rw [mmNrNmUnbindingRate_of_le mu hi, ← Finset.sum_mul, sum_range_sub_cast_eq (le_refl i)]
  have hnat : (i + 1) * (2 * i - i) = i * (i + 1) := by
    have hsub : 2 * i - i = i := by omega
    rw [hsub, mul_comm]
  rw [hnat]

/-- Closed-form triangular evaluation of $\mu_i$ (`\eqref{eq:params1}`) when $N_r < i$:
$\mu_i = \frac{N_r(N_r + 1)}{2}\mu$. -/
theorem mmNrNmUnbindingRate_eq_of_gt {Nr i : ℕ} (mu : ℝ) (hi : Nr < i) :
    mmNrNmUnbindingRate Nr mu i = ((Nr * (Nr + 1) : ℕ) : ℝ) / 2 * mu := by
  rw [mmNrNmUnbindingRate_of_gt mu hi, ← Finset.sum_mul, sum_range_sub_cast_eq (le_refl Nr)]
  have hnat : (Nr + 1) * (2 * Nr - Nr) = Nr * (Nr + 1) := by
    have hsub : 2 * Nr - Nr = Nr := by omega
    rw [hsub, mul_comm]
  rw [hnat]

/-- Closed-form triangular evaluation of $\gamma_i$ (`\eqref{eq:params2}`) when $i \le N_r$:
$\gamma_i = \frac{i(i + 1)}{2}\gamma$. -/
theorem mmNrNmRejectionRate_eq_of_le {Nr i : ℕ} (gamma : ℝ) (hi : i ≤ Nr) :
    mmNrNmRejectionRate Nr gamma i = ((i * (i + 1) : ℕ) : ℝ) / 2 * gamma := by
  rw [mmNrNmRejectionRate_of_le gamma hi, ← Finset.sum_mul, sum_range_sub_cast_eq (le_refl i)]
  have hnat : (i + 1) * (2 * i - i) = i * (i + 1) := by
    have hsub : 2 * i - i = i := by omega
    rw [hsub, mul_comm]
  rw [hnat]

/-- Closed-form evaluation of $\gamma_i$ (`\eqref{eq:params2}`) when $N_r < i$:
$\gamma_i = \frac{(N_r + 1)(2i - N_r)}{2}\gamma$. -/
theorem mmNrNmRejectionRate_eq_of_gt {Nr i : ℕ} (gamma : ℝ) (hi : Nr < i) :
    mmNrNmRejectionRate Nr gamma i = (((Nr + 1) * (2 * i - Nr) : ℕ) : ℝ) / 2 * gamma := by
  rw [mmNrNmRejectionRate_of_gt gamma hi, ← Finset.sum_mul, sum_range_sub_cast_eq (le_of_lt hi)]

private lemma mmNrNmUnbindingRate_eq_min (Nr : ℕ) (mu : ℝ) (i : ℕ) :
    mmNrNmUnbindingRate Nr mu i = ((min i Nr * (min i Nr + 1) : ℕ) : ℝ) / 2 * mu := by
  by_cases hi : i ≤ Nr
  · rw [mmNrNmUnbindingRate_eq_of_le mu hi, Nat.min_eq_left hi]
  · have hlt : Nr < i := Nat.lt_of_not_ge hi
    rw [mmNrNmUnbindingRate_eq_of_gt mu hlt, Nat.min_eq_right (le_of_lt hlt)]

/-- Monotonicity of the unbinding exit rate $\mu_i$ in the molecule occupancy state $i$ for
$\mu \ge 0$. -/
theorem mmNrNmUnbindingRate_mono_state (Nr : ℕ) {mu : ℝ} (hmu : 0 ≤ mu) :
    Monotone (mmNrNmUnbindingRate Nr mu) := by
  intro i j hij
  rw [mmNrNmUnbindingRate_eq_min, mmNrNmUnbindingRate_eq_min]
  have hmin : min i Nr ≤ min j Nr := min_le_min_right Nr hij
  have hnat : min i Nr * (min i Nr + 1) ≤ min j Nr * (min j Nr + 1) :=
    Nat.mul_le_mul hmin (Nat.add_le_add_right hmin 1)
  have hcast : ((min i Nr * (min i Nr + 1) : ℕ) : ℝ) ≤ ((min j Nr * (min j Nr + 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcast (by norm_num)) hmu

/-- Monotonicity of the unbinding exit rate $\mu_i$ in the receptor count $N_r$ for
$\mu \ge 0$. -/
theorem mmNrNmUnbindingRate_mono_receptors {mu : ℝ} (hmu : 0 ≤ mu) (i : ℕ) :
    Monotone (fun Nr ↦ mmNrNmUnbindingRate Nr mu i) := by
  intro Nr₁ Nr₂ hNr
  dsimp only
  rw [mmNrNmUnbindingRate_eq_min, mmNrNmUnbindingRate_eq_min]
  have hmin : min i Nr₁ ≤ min i Nr₂ := min_le_min_left i hNr
  have hnat : min i Nr₁ * (min i Nr₁ + 1) ≤ min i Nr₂ * (min i Nr₂ + 1) :=
    Nat.mul_le_mul hmin (Nat.add_le_add_right hmin 1)
  have hcast : ((min i Nr₁ * (min i Nr₁ + 1) : ℕ) : ℝ) ≤
      ((min i Nr₂ * (min i Nr₂ + 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcast (by norm_num)) hmu

/-- Monotonicity of the rejection exit rate $\gamma_i$ in the molecule occupancy state $i$ for
$\gamma \ge 0$. -/
theorem mmNrNmRejectionRate_mono_state (Nr : ℕ) {gamma : ℝ} (hgamma : 0 ≤ gamma) :
    Monotone (mmNrNmRejectionRate Nr gamma) := by
  intro i j hij
  have hnat : (if i ≤ Nr then i * (i + 1) else (Nr + 1) * (2 * i - Nr)) ≤
      (if j ≤ Nr then j * (j + 1) else (Nr + 1) * (2 * j - Nr)) := by
    split_ifs with hi hj hj
    · exact Nat.mul_le_mul hij (Nat.add_le_add_right hij 1)
    · have h1 : i * (i + 1) ≤ Nr * (Nr + 1) :=
        Nat.mul_le_mul hi (Nat.add_le_add_right hi 1)
      have h2 : Nr * (Nr + 1) ≤ (Nr + 1) * (2 * j - Nr) := by
        rw [mul_comm Nr (Nr + 1)]
        exact Nat.mul_le_mul_left (Nr + 1) (by omega)
      exact le_trans h1 h2
    · omega
    · exact Nat.mul_le_mul_left (Nr + 1) (by omega)
  have heq_i : mmNrNmRejectionRate Nr gamma i =
      (((if i ≤ Nr then i * (i + 1) else (Nr + 1) * (2 * i - Nr)) : ℕ) : ℝ) / 2 * gamma := by
    by_cases hi : i ≤ Nr
    · rw [mmNrNmRejectionRate_eq_of_le gamma hi, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi))]
    · rw [mmNrNmRejectionRate_eq_of_gt gamma (Nat.lt_of_not_ge hi),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hi h))]
  have heq_j : mmNrNmRejectionRate Nr gamma j =
      (((if j ≤ Nr then j * (j + 1) else (Nr + 1) * (2 * j - Nr)) : ℕ) : ℝ) / 2 * gamma := by
    by_cases hj : j ≤ Nr
    · rw [mmNrNmRejectionRate_eq_of_le gamma hj, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hj))]
    · rw [mmNrNmRejectionRate_eq_of_gt gamma (Nat.lt_of_not_ge hj),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hj h))]
  rw [heq_i, heq_j]
  have hcast : (((if i ≤ Nr then i * (i + 1) else (Nr + 1) * (2 * i - Nr)) : ℕ) : ℝ) ≤
      (((if j ≤ Nr then j * (j + 1) else (Nr + 1) * (2 * j - Nr)) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcast (by norm_num)) hgamma

/-- Below the receptor saturation threshold ($i \le N_r$), the state-dependent rejection rate
$\gamma_i$ is independent of the receptor count $N_r$. -/
theorem mmNrNmRejectionRate_const_below_threshold {Nr i : ℕ} (gamma : ℝ) (hi : i ≤ Nr) :
    mmNrNmRejectionRate Nr gamma i = mmNrNmRejectionRate i gamma i := by
  rw [mmNrNmRejectionRate_eq_of_le gamma hi, mmNrNmRejectionRate_eq_of_le gamma (le_refl i)]

/-- Monotonicity of the rejection exit rate $\gamma_i$ in the receptor count $N_r$ for
$\gamma \ge 0$ (Section V.C, Fig. 10(b)). -/
theorem mmNrNmRejectionRate_mono_receptors {gamma : ℝ} (hgamma : 0 ≤ gamma) (i : ℕ) :
    Monotone (fun Nr ↦ mmNrNmRejectionRate Nr gamma i) := by
  intro Nr₁ Nr₂ hNr
  dsimp only
  by_cases hi₁ : i ≤ Nr₁
  · have hi₂ : i ≤ Nr₂ := le_trans hi₁ hNr
    rw [mmNrNmRejectionRate_eq_of_le gamma hi₁, mmNrNmRejectionRate_eq_of_le gamma hi₂]
  · have hlt₁ : Nr₁ < i := Nat.lt_of_not_ge hi₁
    by_cases hi₂ : i ≤ Nr₂
    · rw [mmNrNmRejectionRate_eq_of_gt gamma hlt₁, mmNrNmRejectionRate_eq_of_le gamma hi₂]
      have hnat : (Nr₁ + 1) * (2 * i - Nr₁) ≤ i * (i + 1) := by
        zify [hlt₁.le, (by omega : Nr₁ ≤ 2 * i)]
        nlinarith
      have hcast : (((Nr₁ + 1) * (2 * i - Nr₁) : ℕ) : ℝ) ≤ ((i * (i + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcast (by norm_num)) hgamma
    · have hlt₂ : Nr₂ < i := Nat.lt_of_not_ge hi₂
      rw [mmNrNmRejectionRate_eq_of_gt gamma hlt₁, mmNrNmRejectionRate_eq_of_gt gamma hlt₂]
      have hnat : (Nr₁ + 1) * (2 * i - Nr₁) ≤ (Nr₂ + 1) * (2 * i - Nr₂) := by
        zify [hlt₁.le, hlt₂.le, (by omega : Nr₁ ≤ 2 * i), (by omega : Nr₂ ≤ 2 * i)]
        nlinarith
      have hcast : (((Nr₁ + 1) * (2 * i - Nr₁) : ℕ) : ℝ) ≤
          (((Nr₂ + 1) * (2 * i - Nr₂) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcast (by norm_num)) hgamma

/-- Strict positivity of the total death rate $\lambda_{i, i-1} = \mu_i + \gamma_i > 0$ for
$N_r \ge 1$, $i \ge 1$, and $\mu, \gamma > 0$. -/
theorem mmNrNmDeathRate_pos {Nr i : ℕ} (hNr : 1 ≤ Nr) (hi : 1 ≤ i)
    {mu gamma : ℝ} (hmu : 0 < mu) (hgamma : 0 < gamma) :
    0 < mmNrNmDeathRate Nr mu gamma i := by
  rw [mmNrNmDeathRate_apply]
  have hu_pos : 0 < mmNrNmUnbindingRate Nr mu i := by
    rw [mmNrNmUnbindingRate_eq_min]
    have hmin : 1 ≤ min i Nr := le_min hi hNr
    have hnat : 0 < min i Nr * (min i Nr + 1) := by positivity
    have hcast : (0 : ℝ) < ((min i Nr * (min i Nr + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hnat
    positivity
  have hg_nonneg : 0 ≤ mmNrNmRejectionRate Nr gamma i := by
    by_cases h : i ≤ Nr
    · rw [mmNrNmRejectionRate_eq_of_le gamma h]
      positivity
    · rw [mmNrNmRejectionRate_eq_of_gt gamma (Nat.lt_of_not_ge h)]
      positivity
  linarith

/-- Unnormalized stationary birth-death weight
$w_n = \prod_{k=1}^{n} \frac{\lambda}{\mu_k + \gamma_k}$ for state $n$ in the $M/M/N_r/N_m$
process (`\eqref{eq:prob-density}`). -/
noncomputable def mmNrNmBirthDeathWeight (Nr : ℕ) (lam mu gamma : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
      mmNrNmBirthDeathWeight Nr lam mu gamma n *
        (lam / mmNrNmDeathRate Nr mu gamma (n + 1))

theorem mmNrNmBirthDeathWeight_zero_def (Nr : ℕ) (lam mu gamma : ℝ) :
    mmNrNmBirthDeathWeight Nr lam mu gamma 0 = 1 := by
  rw [mmNrNmBirthDeathWeight]

@[simp]
theorem mmNrNmBirthDeathWeight_zero (Nr : ℕ) (lam mu gamma : ℝ) :
    mmNrNmBirthDeathWeight Nr lam mu gamma 0 = 1 :=
  mmNrNmBirthDeathWeight_zero_def Nr lam mu gamma

theorem mmNrNmBirthDeathWeight_succ_def (Nr : ℕ) (lam mu gamma : ℝ) (n : ℕ) :
    mmNrNmBirthDeathWeight Nr lam mu gamma (n + 1) =
      mmNrNmBirthDeathWeight Nr lam mu gamma n *
        (lam / mmNrNmDeathRate Nr mu gamma (n + 1)) := by
  rw [mmNrNmBirthDeathWeight]

@[simp]
theorem mmNrNmBirthDeathWeight_succ (Nr : ℕ) (lam mu gamma : ℝ) (n : ℕ) :
    mmNrNmBirthDeathWeight Nr lam mu gamma (n + 1) =
      mmNrNmBirthDeathWeight Nr lam mu gamma n *
        (lam / mmNrNmDeathRate Nr mu gamma (n + 1)) :=
  mmNrNmBirthDeathWeight_succ_def Nr lam mu gamma n

private lemma mmNrNmBirthDeathWeight_pos {Nr : ℕ} (hNr : 1 ≤ Nr)
    {lam mu gamma : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hgamma : 0 < gamma) (n : ℕ) :
    0 < mmNrNmBirthDeathWeight Nr lam mu gamma n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mmNrNmBirthDeathWeight_succ]
    exact mul_pos ih (div_pos hlam (mmNrNmDeathRate_pos hNr (Nat.succ_pos n) hmu hgamma))

/-- Normalized steady-state probability $P_n = w_n / \sum_{k=0}^{N_m} w_k$ of occupying state
$n \in \{0, \dots, N_m\}$ in the $M/M/N_r/N_m$ birth-death system (`\eqref{eq:prob-density}`). -/
noncomputable def mmNrNmStationaryDist (Nr Nm : ℕ) (lam mu gamma : ℝ) (n : ℕ) : ℝ :=
  mmNrNmBirthDeathWeight Nr lam mu gamma n /
    ∑ k ∈ Finset.range (Nm + 1), mmNrNmBirthDeathWeight Nr lam mu gamma k

theorem mmNrNmStationaryDist_def (Nr Nm : ℕ) (lam mu gamma : ℝ) (n : ℕ) :
    mmNrNmStationaryDist Nr Nm lam mu gamma n =
      mmNrNmBirthDeathWeight Nr lam mu gamma n /
        ∑ k ∈ Finset.range (Nm + 1), mmNrNmBirthDeathWeight Nr lam mu gamma k := by
  unfold mmNrNmStationaryDist
  rfl

@[simp]
theorem mmNrNmStationaryDist_apply (Nr Nm : ℕ) (lam mu gamma : ℝ) (n : ℕ) :
    mmNrNmStationaryDist Nr Nm lam mu gamma n =
      mmNrNmBirthDeathWeight Nr lam mu gamma n /
        ∑ k ∈ Finset.range (Nm + 1), mmNrNmBirthDeathWeight Nr lam mu gamma k :=
  mmNrNmStationaryDist_def Nr Nm lam mu gamma n

/-- Local detailed balance $\lambda P_n = (\mu_{n+1} + \gamma_{n+1}) P_{n+1}$ for the
$M/M/N_r/N_m$ stationary distribution (`\eqref{eq:prob-density}`). -/
theorem mmNrNmStationaryDist_detailed_balance {Nr Nm : ℕ} (hNr : 1 ≤ Nr)
    {lam mu gamma : ℝ} (hmu : 0 < mu) (hgamma : 0 < gamma) (n : ℕ) :
    lam * mmNrNmStationaryDist Nr Nm lam mu gamma n =
      mmNrNmDeathRate Nr mu gamma (n + 1) *
        mmNrNmStationaryDist Nr Nm lam mu gamma (n + 1) := by
  simp only [mmNrNmStationaryDist_apply, mmNrNmBirthDeathWeight_succ]
  have hd_ne : mmNrNmDeathRate Nr mu gamma (n + 1) ≠ 0 :=
    (mmNrNmDeathRate_pos hNr (Nat.succ_pos n) hmu hgamma).ne'
  calc
    lam * (mmNrNmBirthDeathWeight Nr lam mu gamma n /
        ∑ k ∈ Finset.range (Nm + 1), mmNrNmBirthDeathWeight Nr lam mu gamma k)
      = (lam * mmNrNmBirthDeathWeight Nr lam mu gamma n) /
          ∑ k ∈ Finset.range (Nm + 1), mmNrNmBirthDeathWeight Nr lam mu gamma k := by
          rw [mul_div_assoc]
    _ = (mmNrNmDeathRate Nr mu gamma (n + 1) *
          (mmNrNmBirthDeathWeight Nr lam mu gamma n *
            (lam / mmNrNmDeathRate Nr mu gamma (n + 1)))) /
          ∑ k ∈ Finset.range (Nm + 1), mmNrNmBirthDeathWeight Nr lam mu gamma k := by
          congr 1
          field_simp
    _ = mmNrNmDeathRate Nr mu gamma (n + 1) *
          (mmNrNmBirthDeathWeight Nr lam mu gamma n *
            (lam / mmNrNmDeathRate Nr mu gamma (n + 1)) /
            ∑ k ∈ Finset.range (Nm + 1), mmNrNmBirthDeathWeight Nr lam mu gamma k) := by
          rw [mul_div_assoc]

/-- Normalization $\sum_{n=0}^{N_m} P_n = 1$ of the $M/M/N_r/N_m$ stationary distribution. -/
theorem mmNrNmStationaryDist_sum_one {Nr Nm : ℕ} (hNr : 1 ≤ Nr)
    {lam mu gamma : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hgamma : 0 < gamma) :
    ∑ n ∈ Finset.range (Nm + 1), mmNrNmStationaryDist Nr Nm lam mu gamma n = 1 := by
  simp only [mmNrNmStationaryDist_apply, ← Finset.sum_div]
  have hZ_pos : 0 < ∑ k ∈ Finset.range (Nm + 1), mmNrNmBirthDeathWeight Nr lam mu gamma k :=
    Finset.sum_pos (fun k _ ↦ mmNrNmBirthDeathWeight_pos hNr hlam hmu hgamma k)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos Nm)⟩
  exact div_self hZ_pos.ne'

/-- Strict positivity $P_n > 0$ of every stationary state probability in the $M/M/N_r/N_m$
birth-death system when $N_r \ge 1$ and $\lambda, \mu, \gamma > 0$. -/
theorem mmNrNmStationaryDist_pos {Nr Nm : ℕ} (hNr : 1 ≤ Nr)
    {lam mu gamma : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hgamma : 0 < gamma) (n : ℕ) :
    0 < mmNrNmStationaryDist Nr Nm lam mu gamma n := by
  rw [mmNrNmStationaryDist_apply]
  have hZ_pos : 0 < ∑ k ∈ Finset.range (Nm + 1), mmNrNmBirthDeathWeight Nr lam mu gamma k :=
    Finset.sum_pos (fun k _ ↦ mmNrNmBirthDeathWeight_pos hNr hlam hmu hgamma k)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos Nm)⟩
  exact div_pos (mmNrNmBirthDeathWeight_pos hNr hlam hmu hgamma n) hZ_pos

/-- Spherical-shell volume packing bound (`\eqref{eq:num_molecule}`): the total volume occupied by
$N_m = \lfloor (R_e^3 - R_r^3) / R_a^3 \rfloor$ ligand spheres of radius $R_a$ does not exceed
the reception-space volume $\frac{4\pi}{3}(R_e^3 - R_r^3)$. -/
theorem receptionCapacity_volume_le {Re Rr Ra : ℝ}
    (hRr : 0 ≤ Rr) (hRe : Rr ≤ Re) (hRa : 0 < Ra) :
    (receptionCapacity Re Rr Ra : ℝ) * ((4 * Real.pi / 3) * Ra ^ 3) ≤
      receptionSpaceVolume Re Rr := by
  rw [receptionCapacity_apply, receptionSpaceVolume_apply]
  have hdiff : 0 ≤ Re ^ 3 - Rr ^ 3 := sub_nonneg.mpr (pow_le_pow_left₀ hRr hRe 3)
  have hfl : (⌊(Re ^ 3 - Rr ^ 3) / Ra ^ 3⌋₊ : ℝ) ≤ (Re ^ 3 - Rr ^ 3) / Ra ^ 3 :=
    Nat.floor_le (by positivity)
  have hmul : (⌊(Re ^ 3 - Rr ^ 3) / Ra ^ 3⌋₊ : ℝ) * Ra ^ 3 ≤ Re ^ 3 - Rr ^ 3 :=
    (le_div_iff₀ (by positivity)).mp hfl
  calc
    (⌊(Re ^ 3 - Rr ^ 3) / Ra ^ 3⌋₊ : ℝ) * ((4 * Real.pi / 3) * Ra ^ 3)
      = (4 * Real.pi / 3) * ((⌊(Re ^ 3 - Rr ^ 3) / Ra ^ 3⌋₊ : ℝ) * Ra ^ 3) := by ring
    _ ≤ (4 * Real.pi / 3) * (Re ^ 3 - Rr ^ 3) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)

private lemma tendsto_choose_mul_factorial_div_pow (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.choose k : ℝ) * (Nat.factorial k : ℝ) / (n : ℝ) ^ k)
      atTop (nhds 1) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hev : ∀ᶠ n : ℕ in atTop,
        (n.choose (k + 1) : ℝ) * (Nat.factorial (k + 1) : ℝ) / (n : ℝ) ^ (k + 1) =
          ((n.choose k : ℝ) * (Nat.factorial k : ℝ) / (n : ℝ) ^ k) *
            (1 - (k : ℝ) / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      have h1 : n.choose (k + 1) * Nat.factorial (k + 1) * Nat.factorial (n - (k + 1)) =
          Nat.factorial n :=
        Nat.choose_mul_factorial_mul_factorial hn
      have h2 : n.choose k * Nat.factorial k * Nat.factorial (n - k) = Nat.factorial n :=
        Nat.choose_mul_factorial_mul_factorial (Nat.le_of_succ_le hn)
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have h3 : n.choose (k + 1) * Nat.factorial (k + 1) =
          n.choose k * Nat.factorial k * (n - k) := by
        apply Nat.mul_right_cancel (Nat.factorial_pos (n - (k + 1)))
        calc
          n.choose (k + 1) * Nat.factorial (k + 1) * Nat.factorial (n - (k + 1))
            = Nat.factorial n := h1
          _ = n.choose k * Nat.factorial k * Nat.factorial (n - k) := h2.symm
          _ = n.choose k * Nat.factorial k * ((n - k) * Nat.factorial (n - (k + 1))) := by
            rw [hsub, Nat.factorial_succ]
          _ = n.choose k * Nat.factorial k * (n - k) * Nat.factorial (n - (k + 1)) := by ring
      have hreal : (n.choose (k + 1) : ℝ) * (Nat.factorial (k + 1) : ℝ) =
          (n.choose k : ℝ) * (Nat.factorial k : ℝ) * ((n : ℝ) - (k : ℝ)) := by
        have hcast : ((n.choose (k + 1) * Nat.factorial (k + 1) : ℕ) : ℝ) =
            ((n.choose k * Nat.factorial k * (n - k) : ℕ) : ℝ) := by exact_mod_cast h3
        push_cast [Nat.cast_sub (Nat.le_of_succ_le hn)] at hcast
        exact hcast
      have hn_ne : (n : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        exact this.ne'
      rw [hreal, pow_succ]
      field_simp
    have hlim : Tendsto (fun n : ℕ ↦
        ((n.choose k : ℝ) * (Nat.factorial k : ℝ) / (n : ℝ) ^ k) * (1 - (k : ℝ) / (n : ℝ)))
        atTop (nhds (1 * (1 - 0))) :=
      ih.mul (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
    rw [sub_zero, mul_one] at hlim
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

/-- Binomial-to-Poisson limit (`\eqref{eq:binom}`): for $\lambda \ge 0$ and $k \in \mathbb{N}_0$,
$\lim_{n \to \infty} \binom{n}{k}\left(\frac{\lambda}{n}\right)^k
\left(1 - \frac{\lambda}{n}\right)^{n-k} = \frac{e^{-\lambda}\lambda^k}{k!}$. -/
theorem tendsto_binomial_pmf_poisson {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    Tendsto
      (fun n : ℕ ↦ (n.choose k : ℝ) * (lam / (n : ℝ)) ^ k * (1 - lam / (n : ℝ)) ^ (n - k))
      atTop (nhds ((ProbabilityTheory.poissonMeasure lam.toNNReal).real {k})) := by
  rw [ProbabilityTheory.poissonMeasure_real_singleton, Real.coe_toNNReal lam hlam]
  have hev : ∀ᶠ n : ℕ in atTop,
      (n.choose k : ℝ) * (lam / (n : ℝ)) ^ k * (1 - lam / (n : ℝ)) ^ (n - k) =
        ((n.choose k : ℝ) * (Nat.factorial k : ℝ) / (n : ℝ) ^ k) *
          (lam ^ k / (Nat.factorial k : ℝ)) *
          (1 + (-lam) / (n : ℝ)) ^ n * ((1 - lam / (n : ℝ)) ^ k)⁻¹ := by
    filter_upwards [eventually_ge_atTop (max k (⌊lam⌋₊ + 1))] with n hn
    have hk_le : k ≤ n := le_trans (le_max_left _ _) hn
    have hfl_lt : ⌊lam⌋₊ < n := lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hn)
    have hlam_lt : lam < (n : ℝ) := (Nat.floor_lt hlam).mp hfl_lt
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt hlam hlam_lt
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hk_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hbase_pos : 0 < 1 - lam / (n : ℝ) := sub_pos.mpr ((div_lt_one hn_pos).mpr hlam_lt)
    have hbase_ne : (1 - lam / (n : ℝ)) ^ k ≠ 0 := pow_ne_zero k hbase_pos.ne'
    have hpow_sub : (1 - lam / (n : ℝ)) ^ (n - k) * (1 - lam / (n : ℝ)) ^ k =
        (1 - lam / (n : ℝ)) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    have h1add : 1 + (-lam) / (n : ℝ) = 1 - lam / (n : ℝ) := by ring
    rw [h1add, div_pow]
    calc
      (n.choose k : ℝ) * (lam ^ k / (n : ℝ) ^ k) * (1 - lam / (n : ℝ)) ^ (n - k)
        = ((n.choose k : ℝ) * (Nat.factorial k : ℝ) / (n : ℝ) ^ k) *
            (lam ^ k / (Nat.factorial k : ℝ)) *
            ((1 - lam / (n : ℝ)) ^ (n - k) * (1 - lam / (n : ℝ)) ^ k) *
            ((1 - lam / (n : ℝ)) ^ k)⁻¹ := by
          field_simp
      _ = ((n.choose k : ℝ) * (Nat.factorial k : ℝ) / (n : ℝ) ^ k) *
            (lam ^ k / (Nat.factorial k : ℝ)) *
            (1 - lam / (n : ℝ)) ^ n * ((1 - lam / (n : ℝ)) ^ k)⁻¹ := by
          rw [hpow_sub]
  have h1 := tendsto_choose_mul_factorial_div_pow k
  have h2 : Tendsto (fun _ : ℕ ↦ lam ^ k / (Nat.factorial k : ℝ)) atTop
      (nhds (lam ^ k / (Nat.factorial k : ℝ))) := tendsto_const_nhds
  have h3 : Tendsto (fun n : ℕ ↦ (1 + (-lam) / (n : ℝ)) ^ n) atTop (nhds (Real.exp (-lam))) :=
    Real.tendsto_one_add_div_pow_exp (-lam)
  have h4 : Tendsto (fun n : ℕ ↦ ((1 - lam / (n : ℝ)) ^ k)⁻¹) atTop (nhds (((1 - 0) ^ k)⁻¹)) :=
    ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).pow k).inv₀
      (by norm_num)
  have hprod := ((h1.mul h2).mul h3).mul h4
  have hlim : 1 * (lam ^ k / (Nat.factorial k : ℝ)) * Real.exp (-lam) * ((1 - 0) ^ k)⁻¹ =
      Real.exp (-lam) * lam ^ k / (Nat.factorial k : ℝ) := by
    simp only [sub_zero, one_pow, inv_one, one_mul, mul_one]
    ring
  rw [hlim] at hprod
  exact hprod.congr' (hev.mono fun _ h ↦ h.symm)

/-! ### Appendix A: Small-$\Delta t$ Exponential Unbinding Taylor Asymptotics -/

/-- Exponential-CDF probability over $[0, \Delta t]$ (`\eqref{eq:1}`):
$\int_0^{\Delta t} \mu e^{-\mu t}\,dt = 1 - e^{-\mu \Delta t}$ for $\Delta t \ge 0$. -/
theorem integral_exponentialPDFReal_Ioc (mu : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) :
    ∫ t in Set.Ioc 0 dt, ProbabilityTheory.exponentialPDFReal mu t =
      1 - Real.exp (-mu * dt) := by
  have hcongr : ∫ t in Set.Ioc 0 dt, ProbabilityTheory.exponentialPDFReal mu t =
      ∫ t in (0 : ℝ)..dt, mu * Real.exp (-(mu * t)) := by
    rw [← intervalIntegral.integral_of_le hdt]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hdt] at ht
    rw [ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal]
    simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
    exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht.1))
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun a ↦ -Real.exp (-(mu * a)))
    (fun x _ ↦ ProbabilityTheory.hasDerivAt_neg_exp_mul_exp)
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg)).intervalIntegrable 0 dt)]
  simp only [mul_zero, neg_zero, Real.exp_zero, sub_neg_eq_add, neg_mul]
  ring

/-- First-order small-$\Delta t$ asymptotic (`\eqref{eq:1}`–`\eqref{eq:2}`):
$1 - e^{-\mu \Delta t} = \mu \Delta t + o(\Delta t)$ as $\Delta t \to 0^+$. -/
theorem tendsto_exponential_cdf_little_o (mu : ℝ) :
    Tendsto (fun dt ↦ ((1 - Real.exp (-mu * dt)) - mu * dt) / dt)
      (𝓝[>] 0) (nhds 0) := by
  have hlin : HasDerivAt (fun dt : ℝ ↦ -mu * dt) (-mu) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-mu)
  have hexp : HasDerivAt (fun dt : ℝ ↦ Real.exp (-mu * dt)) (-mu) 0 := by
    change HasDerivAt (Real.exp ∘ fun dt : ℝ ↦ -mu * dt) (-mu) 0
    convert (Real.hasDerivAt_exp (-mu * 0)).comp 0 hlin using 1
    simp
  have hf : HasDerivAt (fun dt : ℝ ↦ 1 - Real.exp (-mu * dt)) mu 0 := by
    have h := hexp.const_sub 1
    convert h using 1
    ring
  have hslope : Tendsto (fun dt : ℝ ↦ (1 - Real.exp (-mu * dt)) / dt) (𝓝[>] 0) (nhds mu) := by
    have hsub := hf.tendsto_slope_zero_right
    simpa only [zero_add, mul_zero, Real.exp_zero, sub_self, sub_zero,
      smul_eq_mul, inv_mul_eq_div] using hsub
  have hev : (fun dt : ℝ ↦ ((1 - Real.exp (-mu * dt)) - mu * dt) / dt) =ᶠ[𝓝[>] 0]
      (fun dt : ℝ ↦ (1 - Real.exp (-mu * dt)) / dt - mu) := by
    filter_upwards [self_mem_nhdsWithin] with dt (hdt : 0 < dt)
    have hdt_ne : dt ≠ 0 := ne_of_gt hdt
    field_simp
  simpa using (hslope.sub tendsto_const_nhds).congr' hev.symm

/-- Multi-receptor small-$\Delta t$ unbinding asymptotic (`\eqref{eq:3}`–`\eqref{eq:4}`):
for $n \in \mathbb{N}_0$ independent active receptors,
$1 - (e^{-\mu \Delta t})^n = n \mu \Delta t + o(\Delta t)$ as $\Delta t \to 0^+$. -/
theorem tendsto_multi_receptor_unbinding_little_o (mu : ℝ) (n : ℕ) :
    Tendsto (fun dt ↦ ((1 - (Real.exp (-mu * dt)) ^ n) - (n : ℝ) * mu * dt) / dt)
      (𝓝[>] 0) (nhds 0) := by
  have hlin : HasDerivAt (fun dt : ℝ ↦ -mu * dt) (-mu) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-mu)
  have hexp : HasDerivAt (fun dt : ℝ ↦ Real.exp (-mu * dt)) (-mu) 0 := by
    change HasDerivAt (Real.exp ∘ fun dt : ℝ ↦ -mu * dt) (-mu) 0
    convert (Real.hasDerivAt_exp (-mu * 0)).comp 0 hlin using 1
    simp
  have hpow : HasDerivAt (fun dt : ℝ ↦ (Real.exp (-mu * dt)) ^ n) (-(n : ℝ) * mu) 0 := by
    convert hexp.pow n using 1
    simp [mul_comm]
  have hf : HasDerivAt (fun dt : ℝ ↦ 1 - (Real.exp (-mu * dt)) ^ n) ((n : ℝ) * mu) 0 := by
    have h := hpow.const_sub 1
    convert h using 1
    ring
  have hslope : Tendsto (fun dt : ℝ ↦ (1 - (Real.exp (-mu * dt)) ^ n) / dt)
      (𝓝[>] 0) (nhds ((n : ℝ) * mu)) := by
    have hsub := hf.tendsto_slope_zero_right
    simpa only [zero_add, mul_zero, Real.exp_zero, one_pow, sub_self, sub_zero,
      smul_eq_mul, inv_mul_eq_div] using hsub
  have hev : (fun dt : ℝ ↦ ((1 - (Real.exp (-mu * dt)) ^ n) - (n : ℝ) * mu * dt) / dt) =ᶠ[𝓝[>] 0]
      (fun dt : ℝ ↦ (1 - (Real.exp (-mu * dt)) ^ n) / dt - (n : ℝ) * mu) := by
    filter_upwards [self_mem_nhdsWithin] with dt (hdt : 0 < dt)
    have hdt_ne : dt ≠ 0 := ne_of_gt hdt
    field_simp
  simpa using (hslope.sub tendsto_const_nhds).congr' hev.symm

end Papers.arxiv_2112_12485
