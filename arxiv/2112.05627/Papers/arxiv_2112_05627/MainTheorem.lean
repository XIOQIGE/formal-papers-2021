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

public import Papers.arxiv_2112_05627.SecondMomentBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Weak Law of Large Numbers for Permanents of Random Constrained Matrices

This module proves the main theorem of `arXiv:2112.05627`
and its weak-law-of-large-numbers (convergence in probability) consequence from Section 1 and
Section 3. See
`Papers.arxiv_2112_05627.BinarySpecializations` for the Section 1 $0$--$1$ examples and
van der Waerden bound.

## Main declarations

* `Papers.arxiv_2112_05627.IsConstrainedRandomMatrix.integral_div_constrainedMean_sub_one_sq`:
  variance identity $\mathbb{E}[(T_n / \mu_n - 1)^2] = \mathbb{E}[T_n^2] / \mu_n^2 - 1$.
* `Papers.arxiv_2112_05627.IsConstrainedRandomMatrix.tendsto_L2_perm_div_constrainedMean` and
  `Papers.arxiv_2112_05627.IsConstrainedRandomMatrix.tendsto_secondMoment_div_constrainedMean_sq`:
  main $L^2$-convergence theorem under `(\ref{r_cond})`.
* `Papers.arxiv_2112_05627.IsConstrainedRandomMatrix.tendsto_wlln_perm_div_constrainedMean`:
  weak law of large numbers $\mathbb{P}(|T_n / \mu_n - 1| \ge \varepsilon) \to 0$.

## Source correspondence

* `perm_bd_fin.tex`:
  - Section 1 (`\label{main_thm}`, lines 384--393) and
    Section 3 (`\label{alp_eval}`, lines 540--573), combined
    with `IsConstrainedRandomMatrix.integral_perm_eq_constrainedMean` (`\mathbb{E}T_n = \mu_n`):
    `IsConstrainedRandomMatrix.tendsto_L2_perm_div_constrainedMean`,
    `IsConstrainedRandomMatrix.tendsto_secondMoment_div_constrainedMean_sq`,
    `IsConstrainedRandomMatrix.tendsto_wlln_perm_div_constrainedMean`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2112_05627

open Asymptotics Filter MeasureTheory ProbabilityTheory Finset
open scoped Matrix Topology

namespace IsConstrainedRandomMatrix

section VarianceAndMainTheorem

/-- Normalized permanent `(X ⊙ Z).permanent / μ - 1` squared is integrable. -/
private lemma integrable_div_constrainedMean_sub_one_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ}
    {X Z : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsConstrainedRandomMatrix P hn r X Z) :
    let ν := ∫ ω, Z ω ⟨0, hn⟩ ⟨0, hn⟩ ∂P
    let μ := constrainedMean r ν
    Integrable (fun ω ↦ ((X ω ⊙ Z ω).permanent / μ - 1) ^ 2) P := by
  intro ν μ
  have : IsProbabilityMeasure P := h.1
  have hT_int : Integrable (fun ω ↦ (X ω ⊙ Z ω).permanent) P := h.integrable_perm
  have hT2_int : Integrable (fun ω ↦ ((X ω ⊙ Z ω).permanent) ^ 2) P := h.integrable_perm_sq
  have h1 : Integrable (fun ω ↦ (1 / μ ^ 2) * ((X ω ⊙ Z ω).permanent) ^ 2) P :=
    hT2_int.const_mul (1 / μ ^ 2)
  have h2 : Integrable (fun ω ↦ (2 / μ) * (X ω ⊙ Z ω).permanent) P :=
    hT_int.const_mul (2 / μ)
  have h12 : Integrable (fun ω ↦
      (1 / μ ^ 2) * ((X ω ⊙ Z ω).permanent) ^ 2 - (2 / μ) * (X ω ⊙ Z ω).permanent) P :=
    h1.sub h2
  have heq : (fun ω ↦ ((X ω ⊙ Z ω).permanent / μ - 1) ^ 2) =
      fun ω ↦ ((1 / μ ^ 2) * ((X ω ⊙ Z ω).permanent) ^ 2 -
        (2 / μ) * (X ω ⊙ Z ω).permanent) + 1 := by
    ext ω
    ring
  rw [heq]
  exact h12.add (integrable_const (1 : ℝ))

/-- Exact variance identity:
$\mathbb{E}\bigl[(T_n / \mu_n - 1)^2\bigr] = \frac{\mathbb{E}[T_n^2]}{\mu_n^2} - 1$. -/
theorem integral_div_constrainedMean_sub_one_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ}
    {X Z : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsConstrainedRandomMatrix P hn r X Z) :
    let ν := ∫ ω, Z ω ⟨0, hn⟩ ⟨0, hn⟩ ∂P
    let μ := constrainedMean r ν
    ∫ ω, ((X ω ⊙ Z ω).permanent / μ - 1) ^ 2 ∂P =
      (∫ ω, ((X ω ⊙ Z ω).permanent) ^ 2 ∂P) / μ ^ 2 - 1 := by
  intro ν μ
  have : IsProbabilityMeasure P := h.1
  have hT_int : Integrable (fun ω ↦ (X ω ⊙ Z ω).permanent) P := h.integrable_perm
  have hT2_int : Integrable (fun ω ↦ ((X ω ⊙ Z ω).permanent) ^ 2) P := h.integrable_perm_sq
  have hμ_pos : 0 < μ := constrainedMean_pos hn (fun i ↦ (h.2.1 i).1) h.integral_Z_pos
  have h1 : Integrable (fun ω ↦ (1 / μ ^ 2) * ((X ω ⊙ Z ω).permanent) ^ 2) P :=
    hT2_int.const_mul (1 / μ ^ 2)
  have h2 : Integrable (fun ω ↦ (2 / μ) * (X ω ⊙ Z ω).permanent) P :=
    hT_int.const_mul (2 / μ)
  have h12 : Integrable (fun ω ↦
      (1 / μ ^ 2) * ((X ω ⊙ Z ω).permanent) ^ 2 - (2 / μ) * (X ω ⊙ Z ω).permanent) P :=
    h1.sub h2
  have heq : (fun ω ↦ ((X ω ⊙ Z ω).permanent / μ - 1) ^ 2) =
      fun ω ↦ ((1 / μ ^ 2) * ((X ω ⊙ Z ω).permanent) ^ 2 -
        (2 / μ) * (X ω ⊙ Z ω).permanent) + 1 := by
    ext ω
    ring
  rw [heq, integral_add h12 (integrable_const (1 : ℝ)), integral_sub h1 h2,
    integral_const_mul, integral_const_mul, integral_const, h.integral_perm_eq_constrainedMean]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
  change (1 / μ ^ 2) * (∫ ω, ((X ω ⊙ Z ω).permanent) ^ 2 ∂P) - (2 / μ) * μ + 1 =
    (∫ ω, ((X ω ⊙ Z ω).permanent) ^ 2 ∂P) / μ ^ 2 - 1
  field_simp [hμ_pos.ne']
  ring

private lemma one_le_integral_perm_sq_div_constrainedMean_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ}
    {X Z : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsConstrainedRandomMatrix P hn r X Z) :
    let ν := ∫ ω, Z ω ⟨0, hn⟩ ⟨0, hn⟩ ∂P
    let μ := constrainedMean r ν
    1 ≤ (∫ ω, ((X ω ⊙ Z ω).permanent) ^ 2 ∂P) / μ ^ 2 := by
  intro ν μ
  have hnn : 0 ≤ ∫ ω, ((X ω ⊙ Z ω).permanent / μ - 1) ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [integral_div_constrainedMean_sub_one_sq hn h] at hnn
  linarith

/-- **Second-moment convergence to 1**: under `(\ref{r_cond})`,
$\frac{\mathbb{E}[T_n^2]}{\mu_n^2} \longrightarrow 1$ as $n \to \infty$. -/
theorem tendsto_secondMoment_div_constrainedMean_sq {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {r : ∀ n, Fin n → ℕ}
    {X Z : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (h_ens : ∀ᶠ n in atTop, ∀ hn : 1 ≤ n, IsConstrainedRandomMatrix (P n) hn (r n) (X n) (Z n))
    (h_cond1 : (fun n : ℕ ↦
        firstEntrySqMean (P n) (Z n) /
          ((firstEntryMean (P n) (Z n)) ^ 2 * (rowCountMinNat (r n) : ℝ))) =o[atTop]
      fun n : ℕ ↦ 1 / Real.sqrt n)
    (h_cond2 : (fun n : ℕ ↦
        firstEntrySqMean (P n) (Z n) /
          ((firstEntryMean (P n) (Z n)) ^ 2 * (rowCountMinNat (r n) : ℝ)) -
            1 / (rowCountMaxNat (r n) : ℝ)) =o[atTop]
      fun n : ℕ ↦ 1 / (n : ℝ)) :
    Tendsto (fun n : ℕ ↦
      (∫ ω, ((X n ω ⊙ Z n ω).permanent) ^ 2 ∂(P n)) /
        (constrainedMean (r n) (firstEntryMean (P n) (Z n))) ^ 2)
      atTop (𝓝 1) := by
  let u : ℕ → ℝ := fun n ↦
    firstEntrySqMean (P n) (Z n) /
      ((firstEntryMean (P n) (Z n)) ^ 2 * (rowCountMinNat (r n) : ℝ))
  let rUpR : ℕ → ℝ := fun n ↦ (rowCountMaxNat (r n) : ℝ)
  have hsqrt0 : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hu0 : Tendsto u atTop (𝓝 0) := h_cond1.tendsto_zero_of_tendsto hsqrt0
  have hu_small : ∀ᶠ n in atTop, u n ≤ 1 / 6 := by
    have hev := hu0.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 6))
    filter_upwards [hev] with n hn
    simpa [Metric.mem_ball, Real.dist_eq] using (abs_le.mp hn.le).2
  have h6 : ∀ᶠ n in atTop,
      6 * firstEntrySqMean (P n) (Z n) / (firstEntryMean (P n) (Z n)) ^ 2 ≤
        (rowCountMinNat (r n) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, h_ens, hu_small] with n hn1 hmat hu_n
    have h := hmat hn1
    have hν_pos : 0 < firstEntryMean (P n) (Z n) := by
      simpa [firstEntryMean_eq _ hn1] using h.integral_Z_pos
    have hν2_pos : 0 < (firstEntryMean (P n) (Z n)) ^ 2 := sq_pos_of_pos hν_pos
    have hrMin_pos : 0 < (rowCountMinNat (r n) : ℝ) := by
      rw [rowCountMinNat_eq hn1]
      exact Nat.cast_pos.mpr (rowCountMin_pos hn1 fun i ↦ (h.2.1 i).1)
    have hu' : firstEntrySqMean (P n) (Z n) /
        ((firstEntryMean (P n) (Z n)) ^ 2 * (rowCountMinNat (r n) : ℝ)) ≤ 1 / 6 := hu_n
    have hmul : 6 * firstEntrySqMean (P n) (Z n) ≤
        (firstEntryMean (P n) (Z n)) ^ 2 * (rowCountMinNat (r n) : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hν2_pos hrMin_pos) (by norm_num)] at hu'
      linarith
    exact (div_le_iff₀' hν2_pos).mpr hmul
  have hr2 : ∀ᶠ n in atTop, 2 ≤ rUpR n := by
    filter_upwards [eventually_ge_atTop 1, h_ens, h6] with n hn1 hmat h6_n
    have h := hmat hn1
    have hν_pos : 0 < firstEntryMean (P n) (Z n) := by
      simpa [firstEntryMean_eq _ hn1] using h.integral_Z_pos
    have hδ_ge : (firstEntryMean (P n) (Z n)) ^ 2 ≤ firstEntrySqMean (P n) (Z n) := by
      simpa [firstEntryMean_eq _ hn1, firstEntrySqMean_eq _ hn1] using
        h.sq_integral_Z_le_integral_Z_sq
    have h1 : 1 ≤ firstEntrySqMean (P n) (Z n) / (firstEntryMean (P n) (Z n)) ^ 2 :=
      (one_le_div (sq_pos_of_pos hν_pos)).mpr hδ_ge
    have hr6 : (6 : ℝ) ≤ (rowCountMinNat (r n) : ℝ) := by
      have : (6 : ℝ) ≤ 6 * (firstEntrySqMean (P n) (Z n) /
          (firstEntryMean (P n) (Z n)) ^ 2) := by linarith
      calc (6 : ℝ) ≤ 6 * (firstEntrySqMean (P n) (Z n) /
            (firstEntryMean (P n) (Z n)) ^ 2) := this
        _ = 6 * firstEntrySqMean (P n) (Z n) / (firstEntryMean (P n) (Z n)) ^ 2 := by ring
        _ ≤ (rowCountMinNat (r n) : ℝ) := h6_n
    have hminmax : (rowCountMinNat (r n) : ℝ) ≤ rUpR n := by
      dsimp [rUpR]
      rw [rowCountMinNat_eq hn1, rowCountMaxNat_eq hn1]
      exact_mod_cast rowCountMin_le_rowCountMax hn1 (r n)
    linarith
  have hle : ∀ᶠ n in atTop, 1 / rUpR n ≤ u n := by
    filter_upwards [eventually_ge_atTop 1, h_ens] with n hn1 hmat
    have h := hmat hn1
    have hν_pos : 0 < firstEntryMean (P n) (Z n) := by
      simpa [firstEntryMean_eq _ hn1] using h.integral_Z_pos
    have hν2_pos : 0 < (firstEntryMean (P n) (Z n)) ^ 2 := sq_pos_of_pos hν_pos
    have hδ_ge : (firstEntryMean (P n) (Z n)) ^ 2 ≤ firstEntrySqMean (P n) (Z n) := by
      simpa [firstEntryMean_eq _ hn1, firstEntrySqMean_eq _ hn1] using
        h.sq_integral_Z_le_integral_Z_sq
    have hrMin_pos : 0 < (rowCountMinNat (r n) : ℝ) := by
      rw [rowCountMinNat_eq hn1]
      exact Nat.cast_pos.mpr (rowCountMin_pos hn1 fun i ↦ (h.2.1 i).1)
    have hminmax : (rowCountMinNat (r n) : ℝ) ≤ rUpR n := by
      dsimp [rUpR]
      rw [rowCountMinNat_eq hn1, rowCountMaxNat_eq hn1]
      exact_mod_cast rowCountMin_le_rowCountMax hn1 (r n)
    have hrUp_pos : 0 < rUpR n := lt_of_lt_of_le hrMin_pos hminmax
    dsimp [u]
    rw [div_le_div_iff₀ hrUp_pos (mul_pos hν2_pos hrMin_pos), one_mul]
    exact mul_le_mul hδ_ge hminmax hrMin_pos.le (le_trans hν2_pos.le hδ_ge)
  have hcore := tendsto_one_add_mul_exp_sub_one_pow_one hr2 hle h_cond1 h_cond2
  have hinv_sq : Tendsto (fun n : ℕ ↦ 1 + 2 * Real.exp 1 / (n : ℝ) ^ 2) atTop (𝓝 1) := by
    have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    have h0 : Tendsto (fun n : ℕ ↦ 2 * Real.exp 1 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hpow.const_mul (2 * Real.exp 1)
    simpa using tendsto_const_nhds.add h0
  have hub_lim : Tendsto (fun n : ℕ ↦
      (((n : ℝ) / ((n : ℝ) - 1)) ^ n * Real.exp (-1) *
        (Real.exp (u n * rUpR n / (rUpR n - 1)) * (1 - 1 / rUpR n)) ^ n) *
        (1 + 2 * Real.exp 1 / (n : ℝ) ^ 2)) atTop (𝓝 1) := by
    simpa using hcore.mul hinv_sq
  have hbounds := secondMoment_ratio_bounds_eventually h_ens h6
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, h_ens] with n hn1 hmat
    simpa [firstEntryMean_eq _ hn1] using
      one_le_integral_perm_sq_div_constrainedMean_sq hn1 (hmat hn1)
  · filter_upwards [eventually_ge_atTop 2, h_ens, hbounds, hr2] with n hn2 hmat hbd hr2_n
    have hn1 : 1 ≤ n := le_trans (by omega) hn2
    have h := hmat hn1
    have hν_pos : 0 < firstEntryMean (P n) (Z n) := by
      simpa [firstEntryMean_eq _ hn1] using h.integral_Z_pos
    have hδ_nn : 0 ≤ firstEntrySqMean (P n) (Z n) :=
      le_trans (sq_nonneg _) (by simpa [firstEntryMean_eq _ hn1, firstEntrySqMean_eq _ hn1] using
        h.sq_integral_Z_le_integral_Z_sq)
    have hrUp_pos : 0 < rUpR n := by linarith
    have hrUp1_pos : 0 < rUpR n - 1 := by linarith
    have hrUp_nat2 : 2 ≤ rowCountMaxNat (r n) := by
      have : (2 : ℝ) ≤ (rowCountMaxNat (r n) : ℝ) := hr2_n
      exact_mod_cast this
    have hα_eq : alphaUp n (rowCountMaxNat (r n)) =
        ((n : ℝ) / ((n : ℝ) - 1)) ^ n * (1 - 1 / rUpR n) ^ n := by
      dsimp [rUpR]
      exact alphaUp_const_eq (by omega)
    have hα_nn : 0 ≤ alphaUp n (rowCountMaxNat (r n)) := by
      rw [rowCountMaxNat_eq hn1]
      exact (alphaUp_pos hn2 (by rw [← rowCountMaxNat_eq hn1]; exact hrUp_nat2)).le
    have hβ_le : betaUp n (rowCountMinNat (r n)) (rowCountMaxNat (r n))
          (firstEntryMean (P n) (Z n)) (firstEntrySqMean (P n) (Z n)) ≤
        (n : ℝ) * (u n * rUpR n / (rUpR n - 1)) := by
      rw [betaUp_def]
      have hu_nn : 0 ≤ u n := by
        dsimp [u]
        positivity
      have hn_le : (n : ℝ) - 1 ≤ (n : ℝ) := by linarith
      have hrUp_ne : rUpR n ≠ 0 := hrUp_pos.ne'
      have hrUp1_ne : rUpR n - 1 ≠ 0 := hrUp1_pos.ne'
      have hν_ne : firstEntryMean (P n) (Z n) ≠ 0 := hν_pos.ne'
      have hrMin_pos : 0 < (rowCountMinNat (r n) : ℝ) := by
        rw [rowCountMinNat_eq hn1]
        exact Nat.cast_pos.mpr (rowCountMin_pos hn1 fun i ↦ (h.2.1 i).1)
      have hid : firstEntrySqMean (P n) (Z n) * rUpR n * ((n : ℝ) - 1) /
            ((firstEntryMean (P n) (Z n)) ^ 2 * (rowCountMinNat (r n) : ℝ) * (rUpR n - 1)) =
          ((n : ℝ) - 1) * (u n * rUpR n / (rUpR n - 1)) := by
        dsimp [u]
        field_simp
      rw [show (rowCountMaxNat (r n) : ℝ) = rUpR n from rfl, hid]
      exact mul_le_mul_of_nonneg_right hn_le (by positivity)
    have hexp_le : Real.exp (betaUp n (rowCountMinNat (r n)) (rowCountMaxNat (r n))
          (firstEntryMean (P n) (Z n)) (firstEntrySqMean (P n) (Z n)) - 1) ≤
        Real.exp (-1) * (Real.exp (u n * rUpR n / (rUpR n - 1))) ^ n := by
      rw [sub_eq_add_neg, Real.exp_add, mul_comm _ (Real.exp (-1)), ← Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hβ_le) (Real.exp_pos (-1)).le
    have hprod_le :
        alphaUp n (rowCountMaxNat (r n)) *
            Real.exp (betaUp n (rowCountMinNat (r n)) (rowCountMaxNat (r n))
              (firstEntryMean (P n) (Z n)) (firstEntrySqMean (P n) (Z n)) - 1) ≤
          ((n : ℝ) / ((n : ℝ) - 1)) ^ n * Real.exp (-1) *
            (Real.exp (u n * rUpR n / (rUpR n - 1)) * (1 - 1 / rUpR n)) ^ n := by
      calc alphaUp n (rowCountMaxNat (r n)) *
            Real.exp (betaUp n (rowCountMinNat (r n)) (rowCountMaxNat (r n))
              (firstEntryMean (P n) (Z n)) (firstEntrySqMean (P n) (Z n)) - 1)
          ≤ alphaUp n (rowCountMaxNat (r n)) *
              (Real.exp (-1) * (Real.exp (u n * rUpR n / (rUpR n - 1))) ^ n) :=
            mul_le_mul_of_nonneg_left hexp_le hα_nn
        _ = ((n : ℝ) / ((n : ℝ) - 1)) ^ n * Real.exp (-1) *
              (Real.exp (u n * rUpR n / (rUpR n - 1)) * (1 - 1 / rUpR n)) ^ n := by
            rw [hα_eq, mul_pow]
            ring
    have hfac_nn : 0 ≤ 1 + 2 * Real.exp 1 / (n : ℝ) ^ 2 := by positivity
    exact hbd.2.2.trans (mul_le_mul_of_nonneg_right hprod_le hfac_nn)

/-- **Main Theorem**:
under the asymptotic homogeneity and variance-to-degree hypotheses `(\ref{r_cond})`,
$\mathbb{E}\bigl[(T_n / \mu_n - 1)^2\bigr] \longrightarrow 0$ as $n \to \infty$
(together with $\mathbb{E}[T_n] = \mu_n$ from `integral_perm_eq_constrainedMean`). -/
theorem tendsto_L2_perm_div_constrainedMean {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {r : ∀ n, Fin n → ℕ}
    {X Z : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (h_ens : ∀ᶠ n in atTop, ∀ hn : 1 ≤ n, IsConstrainedRandomMatrix (P n) hn (r n) (X n) (Z n))
    (h_cond1 : (fun n : ℕ ↦
        firstEntrySqMean (P n) (Z n) /
          ((firstEntryMean (P n) (Z n)) ^ 2 * (rowCountMinNat (r n) : ℝ))) =o[atTop]
      fun n : ℕ ↦ 1 / Real.sqrt n)
    (h_cond2 : (fun n : ℕ ↦
        firstEntrySqMean (P n) (Z n) /
          ((firstEntryMean (P n) (Z n)) ^ 2 * (rowCountMinNat (r n) : ℝ)) -
            1 / (rowCountMaxNat (r n) : ℝ)) =o[atTop]
      fun n : ℕ ↦ 1 / (n : ℝ)) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, ((X n ω ⊙ Z n ω).permanent /
        constrainedMean (r n) (firstEntryMean (P n) (Z n)) - 1) ^ 2 ∂(P n))
      atTop (𝓝 0) := by
  have h2 := tendsto_secondMoment_div_constrainedMean_sq h_ens h_cond1 h_cond2
  have hsub : Tendsto (fun n : ℕ ↦
      (∫ ω, ((X n ω ⊙ Z n ω).permanent) ^ 2 ∂(P n)) /
        (constrainedMean (r n) (firstEntryMean (P n) (Z n))) ^ 2 - 1)
      atTop (𝓝 (1 - 1)) :=
    h2.sub tendsto_const_nhds
  rw [sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1, h_ens] with n hn1 hmat
  simpa [firstEntryMean_eq _ hn1] using
    (integral_div_constrainedMean_sub_one_sq hn1 (hmat hn1)).symm

/-- **Weak Law of Large Numbers for Constrained Permanents**:
under `(\ref{r_cond})`, for every $\varepsilon > 0$,
$\mathbb{P}\bigl(|T_n / \mu_n - 1| \ge \varepsilon\bigr) \longrightarrow 0$ as $n \to \infty$. -/
theorem tendsto_wlln_perm_div_constrainedMean {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {r : ∀ n, Fin n → ℕ}
    {X Z : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (h_ens : ∀ᶠ n in atTop, ∀ hn : 1 ≤ n, IsConstrainedRandomMatrix (P n) hn (r n) (X n) (Z n))
    (h_cond1 : (fun n : ℕ ↦
        firstEntrySqMean (P n) (Z n) /
          ((firstEntryMean (P n) (Z n)) ^ 2 * (rowCountMinNat (r n) : ℝ))) =o[atTop]
      fun n : ℕ ↦ 1 / Real.sqrt n)
    (h_cond2 : (fun n : ℕ ↦
        firstEntrySqMean (P n) (Z n) /
          ((firstEntryMean (P n) (Z n)) ^ 2 * (rowCountMinNat (r n) : ℝ)) -
            1 / (rowCountMaxNat (r n) : ℝ)) =o[atTop]
      fun n : ℕ ↦ 1 / (n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (P n).real {ω | ε ≤ |(X n ω ⊙ Z n ω).permanent /
        constrainedMean (r n) (firstEntryMean (P n) (Z n)) - 1|})
      atTop (𝓝 0) := by
  have hL2 := tendsto_L2_perm_div_constrainedMean h_ens h_cond1 h_cond2
  have hub : Tendsto (fun n : ℕ ↦
      (∫ ω, ((X n ω ⊙ Z n ω).permanent /
        constrainedMean (r n) (firstEntryMean (P n) (Z n)) - 1) ^ 2 ∂(P n)) / ε ^ 2)
      atTop (𝓝 (0 / ε ^ 2)) :=
    hL2.div_const (ε ^ 2)
  rw [zero_div] at hub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1, h_ens] with n hn1 hmat
  have h := hmat hn1
  have : IsProbabilityMeasure (P n) := h.1
  let μ := constrainedMean (r n) (firstEntryMean (P n) (Z n))
  let f : Ω n → ℝ := fun ω ↦ ((X n ω ⊙ Z n ω).permanent / μ - 1) ^ 2
  have hf_int : Integrable f (P n) := by
    simpa [f, μ, firstEntryMean_eq _ hn1] using integrable_div_constrainedMean_sub_one_sq hn1 h
  have hsub : {ω | ε ≤ |(X n ω ⊙ Z n ω).permanent / μ - 1|} ⊆ {ω | ε ^ 2 ≤ f ω} := by
    intro ω hω
    dsimp [f]
    rw [← sq_abs ((X n ω ⊙ Z n ω).permanent / μ - 1)]
    exact pow_le_pow_left₀ hε.le hω 2
  have hmono : (P n).real {ω | ε ≤ |(X n ω ⊙ Z n ω).permanent / μ - 1|} ≤
      (P n).real {ω | ε ^ 2 ≤ f ω} :=
    measureReal_mono hsub
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ sq_nonneg ((X n ω ⊙ Z n ω).permanent / μ - 1)) hf_int (ε ^ 2)
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  exact hmono.trans ((le_div_iff₀' hε2).mpr hmarkov)

end VarianceAndMainTheorem

end IsConstrainedRandomMatrix

end Papers.arxiv_2112_05627
