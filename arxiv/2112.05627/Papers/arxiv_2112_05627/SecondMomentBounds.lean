module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan,
   "Law of Large Numbers for Permanents of Random Constrained Matrices",
   arXiv:2112.05627 (2021-12-10), https://arxiv.org/abs/2112.05627. Original paper
   copyright (c) 2021 Ghurumuruhan Ganesan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2112_05627.ExponentialAsymptotics
public import Papers.arxiv_2112_05627.MomentIdentities

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Second Moment Bounds and Homogeneous Growth Rate for Constrained Permanents

This module proves Proposition 1 of `arXiv:2112.05627`, derives the
constant-$r$ exponential growth rate (`Section 2`, line 435), and provides a canonical
product-measure construction realizing `IsConstrainedRandomMatrix` for arbitrary row counts and
two-point positive entry laws.

## Main declarations

* `Papers.arxiv_2112_05627.firstEntryMean`, `Papers.arxiv_2112_05627.firstEntrySqMean`,
  `Papers.arxiv_2112_05627.rowCountMinNat`, `Papers.arxiv_2112_05627.rowCountMaxNat`: totalized
  wrappers over `n : ℕ` agreeing identically with $\nu$, $\delta$, $r_{\mathrm{low}}$, and
  $r_{\mathrm{up}}$ for every `1 ≤ n`.
* `Papers.arxiv_2112_05627.IsConstrainedRandomMatrix.secondMoment_ratio_bounds_uniform`:
  universal threshold version of Proposition 1.
* `Papers.arxiv_2112_05627.IsConstrainedRandomMatrix.secondMoment_ratio_bounds_eventually`:
  sequence version of Proposition 1.
* `Papers.arxiv_2112_05627.tendsto_alphaUp_const_div_exp_mul` and
  `IsConstrainedRandomMatrix.tendsto_const_rowCount_binary_secondMoment_ratio`:
  homogeneous $0$--$1$ asymptotics (`Section 2`, line 435).
* `Papers.arxiv_2112_05627.twoPointMatrixLaw`,
  `Papers.arxiv_2112_05627.isConstrainedRandomMatrix_twoPoint`: explicit product-measure
  construction of constrained random matrix ensembles.

## Source correspondence

* `perm_bd_fin.tex`:
  - Section 2 (`\label{t_n_sec_lem}`, lines 419--434):
    `IsConstrainedRandomMatrix.secondMoment_ratio_bounds_uniform`,
    `IsConstrainedRandomMatrix.secondMoment_ratio_bounds_eventually`.
  - Section 2 (constant-$r$ $0$--$1$ example, line 435):
    `tendsto_alphaUp_const_div_exp_mul`,
    `IsConstrainedRandomMatrix.tendsto_const_rowCount_binary_secondMoment_ratio`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2112_05627/ErrataCounterexamples.lean`
for the middle expression in line 501 of the proof of Proposition 1. The statement of Proposition 1
itself is proved here unconditionally as stated.
-/

@[expose] public section

namespace Papers.arxiv_2112_05627

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Matrix Topology

section TotalizedHelpers

/-- Entry mean $\nu = \mathbb{E}[Z_{1,1}]$ for `1 ≤ n` (defaulting to `1` at `n = 0` for
`atTop` sequence statements). -/
noncomputable def firstEntryMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (Z : Ω → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if hn : 1 ≤ n then ∫ ω, Z ω ⟨0, hn⟩ ⟨0, hn⟩ ∂P else 1

/-- Definitional unfolding of `Papers.arxiv_2112_05627.firstEntryMean`. -/
theorem firstEntryMean_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (Z : Ω → Matrix (Fin n) (Fin n) ℝ) :
    firstEntryMean P Z = if hn : 1 ≤ n then ∫ ω, Z ω ⟨0, hn⟩ ⟨0, hn⟩ ∂P else 1 :=
  rfl

/-- Evaluation of `firstEntryMean` when `1 ≤ n`. -/
@[simp]
theorem firstEntryMean_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (hn : 1 ≤ n) (Z : Ω → Matrix (Fin n) (Fin n) ℝ) :
    firstEntryMean P Z = ∫ ω, Z ω ⟨0, hn⟩ ⟨0, hn⟩ ∂P := by
  simp [firstEntryMean_def, hn]

/-- Entry second moment $\delta = \mathbb{E}[Z_{1,1}^2]$ for `1 ≤ n` (defaulting to `1` at
`n = 0` for `atTop` sequence statements). -/
noncomputable def firstEntrySqMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (Z : Ω → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if hn : 1 ≤ n then ∫ ω, (Z ω ⟨0, hn⟩ ⟨0, hn⟩) ^ 2 ∂P else 1

/-- Definitional unfolding of `Papers.arxiv_2112_05627.firstEntrySqMean`. -/
theorem firstEntrySqMean_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (Z : Ω → Matrix (Fin n) (Fin n) ℝ) :
    firstEntrySqMean P Z = if hn : 1 ≤ n then ∫ ω, (Z ω ⟨0, hn⟩ ⟨0, hn⟩) ^ 2 ∂P else 1 :=
  rfl

/-- Evaluation of `firstEntrySqMean` when `1 ≤ n`. -/
@[simp]
theorem firstEntrySqMean_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (hn : 1 ≤ n) (Z : Ω → Matrix (Fin n) (Fin n) ℝ) :
    firstEntrySqMean P Z = ∫ ω, (Z ω ⟨0, hn⟩ ⟨0, hn⟩) ^ 2 ∂P := by
  simp [firstEntrySqMean_def, hn]

/-- Minimum row one-count $r_{\mathrm{low}}$ for `1 ≤ n` (defaulting to `0` at `n = 0`). -/
def rowCountMinNat {n : ℕ} (r : Fin n → ℕ) : ℕ :=
  if hn : 1 ≤ n then rowCountMin hn r else 0

/-- Definitional unfolding of `Papers.arxiv_2112_05627.rowCountMinNat`. -/
theorem rowCountMinNat_def {n : ℕ} (r : Fin n → ℕ) :
    rowCountMinNat r = if hn : 1 ≤ n then rowCountMin hn r else 0 :=
  rfl

/-- Evaluation of `rowCountMinNat` when `1 ≤ n`. -/
@[simp]
theorem rowCountMinNat_eq {n : ℕ} (hn : 1 ≤ n) (r : Fin n → ℕ) :
    rowCountMinNat r = rowCountMin hn r := by
  simp [rowCountMinNat_def, hn]

/-- Maximum row one-count $r_{\mathrm{up}}$ for `1 ≤ n` (defaulting to `0` at `n = 0`). -/
def rowCountMaxNat {n : ℕ} (r : Fin n → ℕ) : ℕ :=
  if hn : 1 ≤ n then rowCountMax hn r else 0

/-- Definitional unfolding of `Papers.arxiv_2112_05627.rowCountMaxNat`. -/
theorem rowCountMaxNat_def {n : ℕ} (r : Fin n → ℕ) :
    rowCountMaxNat r = if hn : 1 ≤ n then rowCountMax hn r else 0 :=
  rfl

/-- Evaluation of `rowCountMaxNat` when `1 ≤ n`. -/
@[simp]
theorem rowCountMaxNat_eq {n : ℕ} (hn : 1 ≤ n) (r : Fin n → ℕ) :
    rowCountMaxNat r = rowCountMax hn r := by
  simp [rowCountMaxNat_def, hn]

end TotalizedHelpers

section PropositionOne

namespace IsConstrainedRandomMatrix

universe u

/-- **Proposition 1 (`\label{t_n_sec_lem}`, uniform threshold version)**:
there exists a universal $N_0 \ge 2$ such that for every $n \ge N_0$ and every constrained random
matrix ensemble `(Ω, P, r, X, Z)` satisfying $r_{\mathrm{low}} \ge \frac{6\delta}{\nu^2}$,
$\mathbb{E}[T_n] = \mu_n$ and
\[
  \alpha_{\mathrm{low}} e^{\beta_{\mathrm{low}} - 1}\left(1 - \frac{2e}{n^2}\right)
  \le \frac{\mathbb{E}[T_n^2]}{\mu_n^2}
  \le \alpha_{\mathrm{up}} e^{\beta_{\mathrm{up}} - 1}\left(1 + \frac{2e}{n^2}\right).
\] -/
theorem secondMoment_ratio_bounds_uniform :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ} {X Z : Ω → Matrix (Fin n) (Fin n) ℝ},
      IsConstrainedRandomMatrix P hn r X Z →
      N₀ ≤ n →
      let ν := ∫ ω, Z ω ⟨0, hn⟩ ⟨0, hn⟩ ∂P
      let δ := ∫ ω, (Z ω ⟨0, hn⟩ ⟨0, hn⟩) ^ 2 ∂P
      let rLow := rowCountMin hn r
      let rUp := rowCountMax hn r
      let μ := constrainedMean r ν
      6 * δ / ν ^ 2 ≤ (rLow : ℝ) →
      ∫ ω, (X ω ⊙ Z ω).permanent ∂P = μ ∧
        alphaLow n rLow * Real.exp (betaLow n rLow rUp ν δ - 1) *
            (1 - 2 * Real.exp 1 / (n : ℝ) ^ 2) ≤
          (∫ ω, ((X ω ⊙ Z ω).permanent) ^ 2 ∂P) / μ ^ 2 ∧
        (∫ ω, ((X ω ⊙ Z ω).permanent) ^ 2 ∂P) / μ ^ 2 ≤
          alphaUp n rUp * Real.exp (betaUp n rLow rUp ν δ - 1) *
            (1 + 2 * Real.exp 1 / (n : ℝ) ^ 2) := by
  obtain ⟨N₀, hN₀2, hN₀⟩ := exists_nat_altInvFactorialSum_weighted_bounds
  refine ⟨N₀, hN₀2, ?_⟩
  intro Ω _ P n hn r X Z h hnN₀ ν δ rLow rUp μ h6
  have hn2 : 2 ≤ n := le_trans hN₀2 hnN₀
  have hν_pos : 0 < ν := h.integral_Z_pos
  have hν2_pos : 0 < ν ^ 2 := sq_pos_of_pos hν_pos
  have hδ_ge : ν ^ 2 ≤ δ := h.sq_integral_Z_le_integral_Z_sq
  have hrLow6 : (6 : ℝ) ≤ (rLow : ℝ) := by
    have h1 : (1 : ℝ) ≤ δ / ν ^ 2 := (one_le_div hν2_pos).mpr hδ_ge
    have h2 : (6 : ℝ) ≤ 6 * δ / ν ^ 2 := by
      calc (6 : ℝ) = 6 * 1 := by ring
        _ ≤ 6 * (δ / ν ^ 2) := by gcongr
        _ = 6 * δ / ν ^ 2 := by ring
    exact h2.trans h6
  have hrLow2 : 2 ≤ rLow := by
    have : (2 : ℝ) ≤ (rLow : ℝ) := by linarith
    exact_mod_cast this
  have hle_minmax : rLow ≤ rUp := rowCountMin_le_rowCountMax hn r
  have hrUp_le : rUp ≤ n := rowCountMax_le hn fun i ↦ (h.2.1 i).2
  have hrUp2 : 2 ≤ rUp := le_trans hrLow2 hle_minmax
  have hμ_pos : 0 < μ := constrainedMean_pos hn (fun i ↦ (h.2.1 i).1) hν_pos
  have hμ2_pos : 0 < μ ^ 2 := sq_pos_of_pos hμ_pos
  have hβ_low_1 : (1 / 2 : ℝ) ≤ betaLow n rLow rUp ν δ :=
    half_le_betaLow hn2 hrLow2 hle_minmax hrUp_le hν_pos hδ_ge
  have hβ_low_2 : betaLow n rLow rUp ν δ ≤ (n : ℝ) / 3 :=
    betaLow_le_div_three hn2 hle_minmax hν_pos hδ_ge h6
  have hβ_up_1 : (1 / 2 : ℝ) ≤ betaUp n rLow rUp ν δ :=
    half_le_betaUp hn2 hrLow2 hle_minmax hrUp_le hν_pos hδ_ge
  have hβ_up_2 : betaUp n rLow rUp ν δ ≤ (n : ℝ) / 3 :=
    betaUp_le_div_three hn2 hle_minmax hν_pos hδ_ge h6
  have hw_low := (hN₀ n hnN₀ (betaLow n rLow rUp ν δ) hβ_low_1 hβ_low_2).1
  have hw_up := (hN₀ n hnN₀ (betaUp n rLow rUp ν δ) hβ_up_1 hβ_up_2).2
  have hlow_sum := le_integral_perm_sq hn2 h hrLow2
  have hup_sum := integral_perm_sq_le hn2 h hrLow2
  refine ⟨integral_perm_eq_constrainedMean h, ?_, ?_⟩
  · have hα_nn : 0 ≤ μ ^ 2 * alphaLow n rLow :=
      mul_nonneg hμ2_pos.le (alphaLow_pos hn2 hrLow2).le
    have hmul := mul_le_mul_of_nonneg_left hw_low hα_nn
    have hchain : μ ^ 2 * (alphaLow n rLow * Real.exp (betaLow n rLow rUp ν δ - 1) *
        (1 - 2 * Real.exp 1 / (n : ℝ) ^ 2)) ≤
        ∫ ω, ((X ω ⊙ Z ω).permanent) ^ 2 ∂P := by
      calc μ ^ 2 * (alphaLow n rLow * Real.exp (betaLow n rLow rUp ν δ - 1) *
            (1 - 2 * Real.exp 1 / (n : ℝ) ^ 2))
          = μ ^ 2 * alphaLow n rLow *
              (Real.exp (betaLow n rLow rUp ν δ - 1) * (1 - 2 * Real.exp 1 / (n : ℝ) ^ 2)) := by
            ring
        _ ≤ μ ^ 2 * alphaLow n rLow *
              ∑ k ∈ Finset.range (n + 1),
                (betaLow n rLow rUp ν δ) ^ k / (k.factorial : ℝ) * altInvFactorialSum (n - k) :=
            hmul
        _ ≤ ∫ ω, ((X ω ⊙ Z ω).permanent) ^ 2 ∂P := hlow_sum
    exact (le_div_iff₀' hμ2_pos).mpr hchain
  · have hα_nn : 0 ≤ μ ^ 2 * alphaUp n rUp :=
      mul_nonneg hμ2_pos.le (alphaUp_pos hn2 hrUp2).le
    have hmul := mul_le_mul_of_nonneg_left hw_up hα_nn
    have hchain : ∫ ω, ((X ω ⊙ Z ω).permanent) ^ 2 ∂P ≤
        μ ^ 2 * (alphaUp n rUp * Real.exp (betaUp n rLow rUp ν δ - 1) *
          (1 + 2 * Real.exp 1 / (n : ℝ) ^ 2)) := by
      calc ∫ ω, ((X ω ⊙ Z ω).permanent) ^ 2 ∂P
          ≤ μ ^ 2 * alphaUp n rUp *
              ∑ k ∈ Finset.range (n + 1),
                (betaUp n rLow rUp ν δ) ^ k / (k.factorial : ℝ) * altInvFactorialSum (n - k) :=
            hup_sum
        _ ≤ μ ^ 2 * alphaUp n rUp *
              (Real.exp (betaUp n rLow rUp ν δ - 1) * (1 + 2 * Real.exp 1 / (n : ℝ) ^ 2)) :=
            hmul
        _ = μ ^ 2 * (alphaUp n rUp * Real.exp (betaUp n rLow rUp ν δ - 1) *
              (1 + 2 * Real.exp 1 / (n : ℝ) ^ 2)) := by
            ring
    exact (div_le_iff₀' hμ2_pos).mpr hchain

/-- **Proposition 1 (`\label{t_n_sec_lem}`, ensemble-sequence version)**:
for a sequence of constrained random matrix ensembles eventually satisfying
$r_{\mathrm{low}}(n) \ge \frac{6\delta(n)}{\nu(n)^2}$, we have $\mathbb{E}[T_n] = \mu_n$ and
the two-sided second-moment ratio bounds `(\ref{tn_bds})` for all sufficiently large $n$. -/
theorem secondMoment_ratio_bounds_eventually {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {r : ∀ n, Fin n → ℕ}
    {X Z : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (h_ens : ∀ᶠ n in atTop, ∀ hn : 1 ≤ n, IsConstrainedRandomMatrix (P n) hn (r n) (X n) (Z n))
    (h6 : ∀ᶠ n in atTop,
      6 * firstEntrySqMean (P n) (Z n) / (firstEntryMean (P n) (Z n)) ^ 2 ≤
        (rowCountMinNat (r n) : ℝ)) :
    ∀ᶠ n in atTop,
      let ν := firstEntryMean (P n) (Z n)
      let δ := firstEntrySqMean (P n) (Z n)
      let rLow := rowCountMinNat (r n)
      let rUp := rowCountMaxNat (r n)
      let μ := constrainedMean (r n) ν
      ∫ ω, (X n ω ⊙ Z n ω).permanent ∂(P n) = μ ∧
        alphaLow n rLow * Real.exp (betaLow n rLow rUp ν δ - 1) *
            (1 - 2 * Real.exp 1 / (n : ℝ) ^ 2) ≤
          (∫ ω, ((X n ω ⊙ Z n ω).permanent) ^ 2 ∂(P n)) / μ ^ 2 ∧
        (∫ ω, ((X n ω ⊙ Z n ω).permanent) ^ 2 ∂(P n)) / μ ^ 2 ≤
          alphaUp n rUp * Real.exp (betaUp n rLow rUp ν δ - 1) *
            (1 + 2 * Real.exp 1 / (n : ℝ) ^ 2) := by
  obtain ⟨N₀, _, hN₀⟩ := secondMoment_ratio_bounds_uniform.{u}
  filter_upwards [eventually_ge_atTop (max N₀ 1), h_ens, h6] with n hn h_mat h_6
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have h_6' :
      6 * (∫ ω, (Z n ω ⟨0, hn1⟩ ⟨0, hn1⟩) ^ 2 ∂(P n)) /
          (∫ ω, Z n ω ⟨0, hn1⟩ ⟨0, hn1⟩ ∂(P n)) ^ 2 ≤
        (rowCountMin hn1 (r n) : ℝ) := by
    simpa [firstEntryMean_eq _ hn1, firstEntrySqMean_eq _ hn1, rowCountMinNat_eq hn1] using h_6
  simpa [firstEntryMean_eq _ hn1, firstEntrySqMean_eq _ hn1,
    rowCountMinNat_eq hn1, rowCountMaxNat_eq hn1] using hN₀ hn1 (h_mat hn1) hnN₀ h_6'

end IsConstrainedRandomMatrix

end PropositionOne

section ConstantRowCountExample

/-- Factorization $\alpha_{\mathrm{up}}(n, r_0) = \bigl(\frac{n}{n-1}\bigr)^n (1 - 1/r_0)^n$ for
`1 ≤ r₀` and `2 ≤ n`. -/
theorem alphaUp_const_eq {n r₀ : ℕ} (hr : 1 ≤ r₀) :
    alphaUp n r₀ =
      ((n : ℝ) / ((n : ℝ) - 1)) ^ n * (1 - 1 / (r₀ : ℝ)) ^ n := by
  rw [alphaUp_def, ← mul_pow]
  congr 1
  have hr_ne : (r₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Asymptotic identity $\alpha_{\mathrm{up}}(n, r_0) = e (1 - 1/r_0)^n (1 + o(1))$ for
constant $r_0 \ge 2$ (`Section 2`, line 435). -/
theorem tendsto_alphaUp_const_div_exp_mul {r₀ : ℕ} (hr : 2 ≤ r₀) :
    Tendsto (fun n : ℕ ↦ alphaUp n r₀ / (Real.exp 1 * (1 - 1 / (r₀ : ℝ)) ^ n))
      atTop (𝓝 1) := by
  have hr_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast (by omega : 0 < r₀)
  have hr1_ne : 1 - 1 / (r₀ : ℝ) ≠ 0 := by
    have : 1 / (r₀ : ℝ) < 1 := by
      rw [div_lt_one hr_pos]
      exact_mod_cast (by omega : 1 < r₀)
    linarith
  have hdiv : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) - 1)) ^ n / Real.exp 1)
      atTop (𝓝 (Real.exp 1 / Real.exp 1)) :=
    tendsto_div_sub_one_pow_exp.div_const (Real.exp 1)
  rw [div_self (Real.exp_pos 1).ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n _
  rw [alphaUp_const_eq (by omega : 1 ≤ r₀)]
  have hpow_ne : (1 - 1 / (r₀ : ℝ)) ^ n ≠ 0 := pow_ne_zero n hr1_ne
  exact (mul_div_mul_right _ _ hpow_ne).symm

/-- Exact value $\beta_{\mathrm{up}}(n, r_0, r_0, 1, 1) = \frac{n - 1}{r_0 - 1}$ for `2 ≤ r₀`. -/
theorem betaUp_const_one_eq (n : ℕ) {r₀ : ℕ} (hr : 2 ≤ r₀) :
    betaUp n r₀ r₀ 1 1 = ((n : ℝ) - 1) / ((r₀ : ℝ) - 1) := by
  rw [betaUp_def]
  have hr_ne : (r₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr1_ne : (r₀ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr
    linarith
  field_simp

/-- Exact value $\beta_{\mathrm{low}}(n, r_0, r_0, 1, 1) = \frac{n - 1}{r_0 - 1}$ for `2 ≤ r₀`. -/
theorem betaLow_const_one_eq (n : ℕ) {r₀ : ℕ} (hr : 2 ≤ r₀) :
    betaLow n r₀ r₀ 1 1 = ((n : ℝ) - 1) / ((r₀ : ℝ) - 1) := by
  rw [betaLow_def]
  have hr_ne : (r₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr1_ne : (r₀ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr
    linarith
  field_simp

namespace IsConstrainedRandomMatrix

/-- **Constant-$r$ $0$--$1$ second-moment asymptotic (`Section 2`, line 435)**:
for a constant row count $r_0 \ge 6$ and $Z_{i,j} = 1$ a.s., setting
$\theta := (1 - 1/r_0) e^{1/(r_0 - 1)} > 1$, we have
\[
  \frac{\mathbb{E}[T_n^2] / \mu_n^2}{e^{-1/(r_0 - 1)} \theta^n} \longrightarrow 1
  \qquad (n \to \infty).
\] -/
theorem tendsto_const_rowCount_binary_secondMoment_ratio {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {r : ∀ n, Fin n → ℕ}
    {X Z : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ} {r₀ : ℕ} (hr₀ : 6 ≤ r₀)
    (h_ens : ∀ᶠ n in atTop, ∀ hn : 1 ≤ n, IsConstrainedRandomMatrix (P n) hn (r n) (X n) (Z n))
    (hr_const : ∀ᶠ n in atTop, ∀ i : Fin n, r n i = r₀)
    (hZ_one : ∀ᶠ n in atTop, ∀ i j : Fin n, ∀ᵐ ω ∂(P n), Z n ω i j = 1) :
    let θ : ℝ := (1 - 1 / (r₀ : ℝ)) * Real.exp (1 / ((r₀ : ℝ) - 1))
    Tendsto (fun n : ℕ ↦
      ((∫ ω, ((X n ω ⊙ Z n ω).permanent) ^ 2 ∂(P n)) /
        (constrainedMean (r n) (firstEntryMean (P n) (Z n))) ^ 2) /
      (Real.exp (-(1 / ((r₀ : ℝ) - 1))) * θ ^ n)) atTop (𝓝 1) := by
  intro θ
  have hν_one : ∀ᶠ n in atTop, firstEntryMean (P n) (Z n) = 1 := by
    filter_upwards [eventually_ge_atTop 1, h_ens, hZ_one] with n hn1 hmat hZ
    have hprob : IsProbabilityMeasure (P n) := (hmat hn1).1
    rw [firstEntryMean_eq _ hn1, integral_congr_ae (hZ ⟨0, hn1⟩ ⟨0, hn1⟩), integral_const]
    simp [measureReal_def]
  have hδ_one : ∀ᶠ n in atTop, firstEntrySqMean (P n) (Z n) = 1 := by
    filter_upwards [eventually_ge_atTop 1, h_ens, hZ_one] with n hn1 hmat hZ
    have hprob : IsProbabilityMeasure (P n) := (hmat hn1).1
    have hsq : (fun ω ↦ (Z n ω ⟨0, hn1⟩ ⟨0, hn1⟩) ^ 2) =ᵐ[P n] fun _ ↦ (1 : ℝ) :=
      (hZ ⟨0, hn1⟩ ⟨0, hn1⟩).mono fun _ hω ↦ by simp [hω]
    rw [firstEntrySqMean_eq _ hn1, integral_congr_ae hsq, integral_const]
    simp [measureReal_def]
  have hrMin_eq : ∀ᶠ n in atTop, rowCountMinNat (r n) = r₀ := by
    filter_upwards [eventually_ge_atTop 1, hr_const] with n hn1 hr_n
    rw [rowCountMinNat_eq hn1, show r n = fun _ ↦ r₀ from funext hr_n, rowCountMin_const]
  have hrMax_eq : ∀ᶠ n in atTop, rowCountMaxNat (r n) = r₀ := by
    filter_upwards [eventually_ge_atTop 1, hr_const] with n hn1 hr_n
    rw [rowCountMaxNat_eq hn1, show r n = fun _ ↦ r₀ from funext hr_n, rowCountMax_const]
  have h6 : ∀ᶠ n in atTop,
      6 * firstEntrySqMean (P n) (Z n) / (firstEntryMean (P n) (Z n)) ^ 2 ≤
        (rowCountMinNat (r n) : ℝ) := by
    filter_upwards [hν_one, hδ_one, hrMin_eq] with n hν hδ hmin
    rw [hν, hδ, hmin]
    have : (6 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀
    linarith
  have hbounds := secondMoment_ratio_bounds_eventually h_ens h6
  let denom : ℕ → ℝ := fun n ↦ Real.exp (-(1 / ((r₀ : ℝ) - 1))) * θ ^ n
  let core : ℕ → ℝ := fun n ↦
    (((n : ℝ) * ((r₀ : ℝ) - 1) / ((r₀ : ℝ) * ((n : ℝ) - 1))) ^ n *
      Real.exp (((n : ℝ) - 1) / ((r₀ : ℝ) - 1) - 1)) / denom n
  have hcore_lim : Tendsto core atTop (𝓝 1) :=
    tendsto_const_rowCount_secondMoment_ratio (by omega : 2 ≤ r₀)
  have hinv_sq : Tendsto (fun n : ℕ ↦ 2 * Real.exp 1 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using hpow.const_mul (2 * Real.exp 1)
  have hlow_fac : Tendsto (fun n : ℕ ↦ 1 - 2 * Real.exp 1 / (n : ℝ) ^ 2) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv_sq
  have hup_fac : Tendsto (fun n : ℕ ↦ 1 + 2 * Real.exp 1 / (n : ℝ) ^ 2) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hinv_sq
  have hlow_lim : Tendsto (fun n : ℕ ↦ core n * (1 - 2 * Real.exp 1 / (n : ℝ) ^ 2))
      atTop (𝓝 1) := by
    simpa using hcore_lim.mul hlow_fac
  have hup_lim : Tendsto (fun n : ℕ ↦ core n * (1 + 2 * Real.exp 1 / (n : ℝ) ^ 2))
      atTop (𝓝 1) := by
    simpa using hcore_lim.mul hup_fac
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, hbounds, hν_one, hδ_one, hrMin_eq, hrMax_eq] with
      n _ hbd hν hδ hmin hmax
    have hdenom_pos : 0 < denom n := by
      have hθ_pos : 0 < θ := by
        dsimp [θ]
        exact lt_trans zero_lt_one (one_lt_one_sub_inv_mul_exp (by omega))
      dsimp [denom]
      positivity
    have hlow_in := hbd.2.1
    rw [hν, hδ, hmin, hmax, alphaLow_def, betaLow_const_one_eq n (by omega)] at hlow_in
    dsimp [core]
    rw [hν, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hlow_in hdenom_pos.le
  · filter_upwards [eventually_ge_atTop 2, hbounds, hν_one, hδ_one, hrMin_eq, hrMax_eq] with
      n _ hbd hν hδ hmin hmax
    have hdenom_pos : 0 < denom n := by
      have hθ_pos : 0 < θ := by
        dsimp [θ]
        exact lt_trans zero_lt_one (one_lt_one_sub_inv_mul_exp (by omega))
      dsimp [denom]
      positivity
    have hup_in := hbd.2.2
    rw [hν, hδ, hmin, hmax, alphaUp_def, betaUp_const_one_eq n (by omega)] at hup_in
    dsimp [core]
    rw [hν, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hup_in hdenom_pos.le

end IsConstrainedRandomMatrix

end ConstantRowCountExample

section TwoPointEnsemble

/-- Canonical product probability measure on
`Matrix (Fin n) (Fin n) ℝ × (Fin n × Fin n → ℝ)` pairing the uniform law on
`constrainedBinaryMatrices n r` with i.i.d. two-point `bernoulliMeasure a b p` entries. -/
noncomputable def twoPointMatrixLaw (n : ℕ) (r : Fin n → ℕ) (a b : ℝ) (p : unitInterval) :
    Measure (Matrix (Fin n) (Fin n) ℝ × (Fin n × Fin n → ℝ)) :=
  (uniformOn (constrainedBinaryMatrices n r)).prod
    (Measure.pi fun _ : Fin n × Fin n ↦ bernoulliMeasure a b p)

/-- Definitional unfolding of `Papers.arxiv_2112_05627.twoPointMatrixLaw`. -/
theorem twoPointMatrixLaw_def (n : ℕ) (r : Fin n → ℕ) (a b : ℝ) (p : unitInterval) :
    twoPointMatrixLaw n r a b p =
      (uniformOn (constrainedBinaryMatrices n r)).prod
        (Measure.pi fun _ : Fin n × Fin n ↦ bernoulliMeasure a b p) :=
  rfl

/-- Canonical binary mask matrix `X` on the product space of `twoPointMatrixLaw`. -/
def twoPointConstrainedX {n : ℕ}
    (ω : Matrix (Fin n) (Fin n) ℝ × (Fin n × Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  ω.1

/-- Definitional unfolding of `Papers.arxiv_2112_05627.twoPointConstrainedX`. -/
theorem twoPointConstrainedX_def {n : ℕ}
    (ω : Matrix (Fin n) (Fin n) ℝ × (Fin n × Fin n → ℝ)) :
    twoPointConstrainedX ω = ω.1 :=
  rfl

/-- Canonical i.i.d. entry matrix `Z` on the product space of `twoPointMatrixLaw`. -/
def twoPointConstrainedZ {n : ℕ}
    (ω : Matrix (Fin n) (Fin n) ℝ × (Fin n × Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ω.2 (i, j)

/-- Definitional unfolding of `Papers.arxiv_2112_05627.twoPointConstrainedZ`. -/
theorem twoPointConstrainedZ_def {n : ℕ}
    (ω : Matrix (Fin n) (Fin n) ℝ × (Fin n × Fin n → ℝ)) :
    twoPointConstrainedZ ω = Matrix.of fun i j ↦ ω.2 (i, j) :=
  rfl

private lemma hasLaw_twoPointConstrainedZ_entry {n : ℕ} (r : Fin n → ℕ)
    (hr : ∀ i : Fin n, r i ≤ n) (a b : ℝ) (p : unitInterval) (i j : Fin n) :
    HasLaw (fun ω ↦ twoPointConstrainedZ ω i j) (bernoulliMeasure a b p)
      (twoPointMatrixLaw n r a b p) := by
  have hP1 : IsProbabilityMeasure (uniformOn (constrainedBinaryMatrices n r)) :=
    isProbabilityMeasure_uniformOn_constrainedBinaryMatrices hr
  have hP2 : IsProbabilityMeasure
      (Measure.pi fun _ : Fin n × Fin n ↦ bernoulliMeasure a b p) := inferInstance
  have hm : Measurable (fun ω : Matrix (Fin n) (Fin n) ℝ × (Fin n × Fin n → ℝ) ↦
      twoPointConstrainedZ ω i j) :=
    (measurable_pi_apply (i, j)).comp measurable_snd
  refine ⟨hm.aemeasurable, ?_⟩
  rw [twoPointMatrixLaw_def]
  have hcomp : (fun ω : Matrix (Fin n) (Fin n) ℝ × (Fin n × Fin n → ℝ) ↦
      twoPointConstrainedZ ω i j) = Function.eval (i, j) ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply (i, j)) measurable_snd,
    measurePreserving_snd.map_eq,
    (measurePreserving_eval (fun _ : Fin n × Fin n ↦ bernoulliMeasure a b p) (i, j)).map_eq]

/-- Explicit realization of `IsConstrainedRandomMatrix` via `twoPointMatrixLaw`. -/
theorem isConstrainedRandomMatrix_twoPoint {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ}
    (hr : ∀ i : Fin n, 1 ≤ r i ∧ r i ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : unitInterval) :
    IsConstrainedRandomMatrix (twoPointMatrixLaw n r a b p) hn r
      twoPointConstrainedX twoPointConstrainedZ := by
  have hr_le : ∀ i : Fin n, r i ≤ n := fun i ↦ (hr i).2
  have hP1 : IsProbabilityMeasure (uniformOn (constrainedBinaryMatrices n r)) :=
    isProbabilityMeasure_uniformOn_constrainedBinaryMatrices hr_le
  have hP2 : IsProbabilityMeasure
      (Measure.pi fun _ : Fin n × Fin n ↦ bernoulliMeasure a b p) := inferInstance
  have hP : IsProbabilityMeasure (twoPointMatrixLaw n r a b p) := by
    rw [twoPointMatrixLaw_def]
    exact @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _ hP1 hP2
  have hX_law : HasLaw twoPointConstrainedX (uniformOn (constrainedBinaryMatrices n r))
      (twoPointMatrixLaw n r a b p) := by
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    rw [twoPointMatrixLaw_def]
    exact measurePreserving_fst.map_eq
  have hXZ_indep : IndepFun twoPointConstrainedX twoPointConstrainedZ
      (twoPointMatrixLaw n r a b p) := by
    rw [twoPointMatrixLaw_def]
    have hmZ : Measurable (fun y : Fin n × Fin n → ℝ ↦ Matrix.of fun i j ↦ y (i, j)) :=
      Measurable.of_eval_matrix _ fun i j ↦ measurable_pi_apply (i, j)
    exact indepFun_prod measurable_id hmZ
  have hZ_meas : ∀ i j : Fin n,
      Measurable (fun ω : Matrix (Fin n) (Fin n) ℝ × (Fin n × Fin n → ℝ) ↦
        twoPointConstrainedZ ω i j) :=
    fun i j ↦ (measurable_pi_apply (i, j)).comp measurable_snd
  have hZ_indep : iIndepFun (fun q : Fin n × Fin n ↦ fun ω ↦ twoPointConstrainedZ ω q.1 q.2)
      (twoPointMatrixLaw n r a b p) := by
    have hZ_eq : (fun q : Fin n × Fin n ↦ fun ω ↦ twoPointConstrainedZ ω q.1 q.2) =
        fun q ω ↦ ω.2 q := rfl
    have hmeas_q : ∀ q : Fin n × Fin n,
        AEMeasurable (fun ω : Matrix (Fin n) (Fin n) ℝ × (Fin n × Fin n → ℝ) ↦ ω.2 q)
          (twoPointMatrixLaw n r a b p) :=
      fun q ↦ ((measurable_pi_apply q).comp measurable_snd).aemeasurable
    rw [hZ_eq, iIndepFun_iff_map_fun_eq_pi_map hmeas_q]
    have hfun : (fun (ω : Matrix (Fin n) (Fin n) ℝ × (Fin n × Fin n → ℝ))
        (q : Fin n × Fin n) ↦ ω.2 q) = Prod.snd := rfl
    rw [hfun]
    conv_lhs => rw [twoPointMatrixLaw_def, measurePreserving_snd.map_eq]
    congr 1
    funext q
    exact (hasLaw_twoPointConstrainedZ_entry r hr_le a b p q.1 q.2).map_eq.symm
  have hZ_id : ∀ i j : Fin n,
      IdentDistrib (fun ω ↦ twoPointConstrainedZ ω i j)
        (fun ω ↦ twoPointConstrainedZ ω ⟨0, hn⟩ ⟨0, hn⟩)
        (twoPointMatrixLaw n r a b p) (twoPointMatrixLaw n r a b p) := fun i j ↦
    ⟨(hZ_meas i j).aemeasurable, (hZ_meas ⟨0, hn⟩ ⟨0, hn⟩).aemeasurable,
      (hasLaw_twoPointConstrainedZ_entry r hr_le a b p i j).map_eq.trans
        (hasLaw_twoPointConstrainedZ_entry r hr_le a b p ⟨0, hn⟩ ⟨0, hn⟩).map_eq.symm⟩
  have hZ_pos : ∀ i j : Fin n,
      ∀ᵐ ω ∂(twoPointMatrixLaw n r a b p), 0 < twoPointConstrainedZ ω i j := by
    intro i j
    rw [ae_iff]
    have hpre : {ω | ¬ 0 < twoPointConstrainedZ ω i j} =
        (fun ω ↦ twoPointConstrainedZ ω i j) ⁻¹' {x : ℝ | ¬ 0 < x} := rfl
    have hmset : MeasurableSet {x : ℝ | ¬ 0 < x} := measurableSet_Ioi.compl
    rw [hpre, ← Measure.map_apply (hZ_meas i j) hmset,
      (hasLaw_twoPointConstrainedZ_entry r hr_le a b p i j).map_eq]
    exact bernoulliMeasure_apply_of_notMem_of_notMem p hmset
      (by simp [ha]) (by simp [hb])
  have hZ_memLp : MemLp (fun ω ↦ twoPointConstrainedZ ω ⟨0, hn⟩ ⟨0, hn⟩) 2
      (twoPointMatrixLaw n r a b p) := by
    refine MemLp.of_bound (hZ_meas ⟨0, hn⟩ ⟨0, hn⟩).aestronglyMeasurable (max a b) ?_
    rw [ae_iff]
    have hpre : {ω | ¬ ‖twoPointConstrainedZ ω ⟨0, hn⟩ ⟨0, hn⟩‖ ≤ max a b} =
        (fun ω ↦ twoPointConstrainedZ ω ⟨0, hn⟩ ⟨0, hn⟩) ⁻¹'
          {x : ℝ | ¬ ‖x‖ ≤ max a b} := rfl
    have hmset : MeasurableSet {x : ℝ | ¬ ‖x‖ ≤ max a b} :=
      (measurableSet_le continuous_norm.measurable measurable_const).compl
    rw [hpre, ← Measure.map_apply (hZ_meas ⟨0, hn⟩ ⟨0, hn⟩) hmset,
      (hasLaw_twoPointConstrainedZ_entry r hr_le a b p ⟨0, hn⟩ ⟨0, hn⟩).map_eq]
    refine bernoulliMeasure_apply_of_notMem_of_notMem p hmset ?_ ?_
    · exact not_not.mpr (by rw [Real.norm_of_nonneg ha.le]; exact le_max_left a b)
    · exact not_not.mpr (by rw [Real.norm_of_nonneg hb.le]; exact le_max_right a b)
  exact ⟨hP, hr, hX_law, hXZ_indep, hZ_indep, hZ_meas, hZ_id, hZ_pos, hZ_memLp⟩

/-- Exact expectation $\nu = p a + (1 - p) b$ for `twoPointConstrainedZ`. -/
theorem integral_twoPointConstrainedZ {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ}
    (hr : ∀ i : Fin n, r i ≤ n) (a b : ℝ) (p : unitInterval) :
    ∫ ω, twoPointConstrainedZ ω ⟨0, hn⟩ ⟨0, hn⟩ ∂(twoPointMatrixLaw n r a b p) =
      (p : ℝ) * a + (1 - (p : ℝ)) * b := by
  have hlaw := hasLaw_twoPointConstrainedZ_entry r hr a b p ⟨0, hn⟩ ⟨0, hn⟩
  rw [hlaw.integral_eq]
  simpa [smul_eq_mul] using integral_bernoulliMeasure a b p (fun x : ℝ ↦ x)

/-- Exact second moment $\delta = p a^2 + (1 - p) b^2$ for `twoPointConstrainedZ`. -/
theorem integral_twoPointConstrainedZ_sq {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ}
    (hr : ∀ i : Fin n, r i ≤ n) (a b : ℝ) (p : unitInterval) :
    ∫ ω, (twoPointConstrainedZ ω ⟨0, hn⟩ ⟨0, hn⟩) ^ 2 ∂(twoPointMatrixLaw n r a b p) =
      (p : ℝ) * a ^ 2 + (1 - (p : ℝ)) * b ^ 2 := by
  have hlaw := hasLaw_twoPointConstrainedZ_entry r hr a b p ⟨0, hn⟩ ⟨0, hn⟩
  have hint_eq := hlaw.integral_comp (continuous_pow 2).measurable.aestronglyMeasurable
  change ∫ ω, (twoPointConstrainedZ ω ⟨0, hn⟩ ⟨0, hn⟩) ^ 2 ∂(twoPointMatrixLaw n r a b p) =
      ∫ x : ℝ, x ^ 2 ∂bernoulliMeasure a b p at hint_eq
  rw [hint_eq]
  simpa [smul_eq_mul] using integral_bernoulliMeasure a b p (fun x : ℝ ↦ x ^ 2)

end TwoPointEnsemble

end Papers.arxiv_2112_05627
