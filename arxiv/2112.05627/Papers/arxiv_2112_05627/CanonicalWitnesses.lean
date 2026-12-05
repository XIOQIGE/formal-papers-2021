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

public import Papers.arxiv_2112_05627.BinarySpecializations

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Canonical Intended-Domain Witnesses and Non-Vacuity Verification

This module constructs genuine, non-degenerate constrained random matrix ensembles on
`twoPointMatrixLaw` and verifies that the hypotheses of the main results in
`Papers.arxiv_2112_05627` are jointly inhabited and strictly non-vacuous:

1. **Inhomogeneous, non-binary two-point witness** (`inhomogTwoPointLaw`): $n \times n$ matrices
   with strictly distinct row one-counts $r_0 < r_1 = \dots = r_{n-1}$ inside the logarithmic
   band $[(\sqrt{n}-1)\log n, (\sqrt{n}+1)\log n]$ and genuinely random equiprobable entries
   $Z_{i,j}^{(n)} \in \{1 + \frac{1}{2(n+1)}, 1 - \frac{1}{2(n+1)}\}$ (satisfying $\nu = 1$
   and $\delta = 1 + \frac{1}{4(n+1)^2} > \nu^2$). We verify every hypothesis of Proposition 1
   (`secondMoment_ratio_bounds_eventually`) and Theorem 1 (`tendsto_L2_perm_div_constrainedMean`,
   `tendsto_wlln_perm_div_constrainedMean`).
2. **Constant-$r$ $0$--$1$ witness** (`constSixBinaryLaw`): $r_i = 6$, $Z_{i,j} = 1$ a.s.,
   satisfying `tendsto_const_rowCount_binary_secondMoment_ratio`.
3. **Homogeneous growing-$r$ $0$--$1$ witness** (`homogSqrtLogBinaryLaw`):
   $r_i = \lceil \sqrt{n} \log n \rceil$, $Z_{i,j} = 1$ a.s., satisfying
   `tendsto_L2_homogeneous_binary` and `tendsto_wlln_homogeneous_binary`.
4. **Deterministic $2$-regular `3 × 3` $0$--$1$ witness** (`circulantTwoBinary`): satisfies
   `constrainedBinaryMatrices_doublyRegular_permanent_ge` with strict inequality
   $\mu_3 = 16/9 < 2 = \mathrm{per}(A)$.

## Main declarations

* `Papers.arxiv_2112_05627.inhomogTwoPointRowCount`,
  `Papers.arxiv_2112_05627.inhomogTwoPointLaw`: inhomogeneous non-binary constrained random
  matrix ensemble.
* `Papers.arxiv_2112_05627.inhomogTwoPoint_prop1_joint_witness` and
  `Papers.arxiv_2112_05627.inhomogTwoPoint_main_thm_joint_witness`: joint satisfiability and
  convergence witnesses for Proposition 1 and Theorem 1.
* `Papers.arxiv_2112_05627.constSixBinary_witness` and
  `Papers.arxiv_2112_05627.homogSqrtLogBinary_witness`: canonical $0$--$1$ ensemble witnesses
  for Section 2 and Section 1 examples.
* `Papers.arxiv_2112_05627.circulantTwoBinary_vdw_witness`: concrete `3 × 3` $2$-regular $0$--$1$
  van der Waerden witness.

## Source correspondence

Supports non-vacuity verification across all main statements of
`perm_bd_fin.tex`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2112_05627

open Asymptotics Filter MeasureTheory ProbabilityTheory Finset
open scoped Matrix Topology

section InhomogeneousTwoPointWitness

/-- Upper two-point entry value $a_n := 1 + \frac{1}{2(n + 1)}$. -/
noncomputable def inhomogTwoPointA (n : ℕ) : ℝ :=
  1 + 1 / (2 * ((n : ℝ) + 1))

/-- Definitional unfolding of `Papers.arxiv_2112_05627.inhomogTwoPointA`. -/
theorem inhomogTwoPointA_def (n : ℕ) :
    inhomogTwoPointA n = 1 + 1 / (2 * ((n : ℝ) + 1)) :=
  rfl

/-- Lower two-point entry value $b_n := 1 - \frac{1}{2(n + 1)}$. -/
noncomputable def inhomogTwoPointB (n : ℕ) : ℝ :=
  1 - 1 / (2 * ((n : ℝ) + 1))

/-- Definitional unfolding of `Papers.arxiv_2112_05627.inhomogTwoPointB`. -/
theorem inhomogTwoPointB_def (n : ℕ) :
    inhomogTwoPointB n = 1 - 1 / (2 * ((n : ℝ) + 1)) :=
  rfl

/-- Equiprobable parameter $p = 1/2$ in `unitInterval`. -/
noncomputable def inhomogTwoPointP : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional unfolding of `Papers.arxiv_2112_05627.inhomogTwoPointP`. -/
theorem inhomogTwoPointP_def :
    inhomogTwoPointP = ⟨1 / 2, by norm_num, by norm_num⟩ :=
  rfl

/-- Inhomogeneous row one-counts placing row `0` at $\lceil (\sqrt{n}-1)\log n \rceil$ and all
other rows at $\lfloor (\sqrt{n}+1)\log n \rfloor$. -/
noncomputable def inhomogTwoPointRowCount (n : ℕ) (i : Fin n) : ℕ :=
  if i.1 = 0 then Nat.ceil ((Real.sqrt n - 1) * Real.log n)
  else Nat.floor ((Real.sqrt n + 1) * Real.log n)

/-- Definitional unfolding of `Papers.arxiv_2112_05627.inhomogTwoPointRowCount`. -/
theorem inhomogTwoPointRowCount_def (n : ℕ) (i : Fin n) :
    inhomogTwoPointRowCount n i =
      if i.1 = 0 then Nat.ceil ((Real.sqrt n - 1) * Real.log n)
      else Nat.floor ((Real.sqrt n + 1) * Real.log n) :=
  rfl

/-- Canonical inhomogeneous non-binary constrained random matrix probability law. -/
noncomputable def inhomogTwoPointLaw (n : ℕ) :
    Measure (Matrix (Fin n) (Fin n) ℝ × (Fin n × Fin n → ℝ)) :=
  twoPointMatrixLaw n (inhomogTwoPointRowCount n)
    (inhomogTwoPointA n) (inhomogTwoPointB n) inhomogTwoPointP

/-- Definitional unfolding of `Papers.arxiv_2112_05627.inhomogTwoPointLaw`. -/
theorem inhomogTwoPointLaw_def (n : ℕ) :
    inhomogTwoPointLaw n =
      twoPointMatrixLaw n (inhomogTwoPointRowCount n)
        (inhomogTwoPointA n) (inhomogTwoPointB n) inhomogTwoPointP :=
  rfl

private lemma inhomogTwoPointA_pos (n : ℕ) : 0 < inhomogTwoPointA n := by
  rw [inhomogTwoPointA_def]
  positivity

private lemma inhomogTwoPointB_pos (n : ℕ) : 0 < inhomogTwoPointB n := by
  rw [inhomogTwoPointB_def]
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

private lemma four_lt_log_of_ge_256 {n : ℕ} (hn : 256 ≤ n) : (4 : ℝ) < Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.lt_log_iff_exp_lt hn_pos]
  have he : Real.exp 1 < 2.7183 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp 4 = Real.exp (((4 : ℕ) : ℝ) * 1) := by norm_num
    _ = (Real.exp 1) ^ 4 := by rw [Real.exp_nat_mul]
    _ ≤ (2.7183 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 4
    _ < (256 : ℝ) := by norm_num
    _ ≤ (n : ℝ) := by exact_mod_cast hn

private lemma sqrt_add_one_mul_log_le_self {n : ℕ} (hn : 256 ≤ n) :
    (Real.sqrt n + 1) * Real.log (n : ℝ) ≤ (n : ℝ) := by
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsqrt_nn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
  have hsqrt_ge16 : (16 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn_nn]
    exact_mod_cast (by omega : 256 ≤ n)
  let t : ℝ := Real.sqrt (Real.sqrt n)
  have ht_ge4 : 4 ≤ t := by
    dsimp [t]
    rw [Real.le_sqrt (by norm_num) hsqrt_nn]
    simpa [show (4 : ℝ) ^ 2 = 16 by norm_num] using hsqrt_ge16
  have ht_pos : 0 < t := by linarith
  have ht2 : t ^ 2 = Real.sqrt n := Real.sq_sqrt hsqrt_nn
  have ht4 : t ^ 4 = (n : ℝ) := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = (Real.sqrt n) ^ 2 := by rw [ht2]
      _ = (n : ℝ) := Real.sq_sqrt hn_nn
  have hlog_eq : Real.log (n : ℝ) = 4 * Real.log t := by
    rw [← ht4, Real.log_pow]
    norm_num
  have hlog_le : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
  have hpoly : (t ^ 2 + 1) * (4 * (t - 1)) ≤ t ^ 4 := by
    have hdiff : t ^ 4 - (t ^ 2 + 1) * (4 * (t - 1)) =
        t ^ 3 * (t - 4) + 4 * t * (t - 1) + 4 := by ring
    have h1 : 0 ≤ t ^ 3 * (t - 4) := mul_nonneg (pow_nonneg ht_pos.le 3) (by linarith)
    have h2 : 0 ≤ 4 * t * (t - 1) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hsq1_nn : 0 ≤ t ^ 2 + 1 := by positivity
  calc (Real.sqrt n + 1) * Real.log (n : ℝ)
      = (t ^ 2 + 1) * (4 * Real.log t) := by rw [ht2, hlog_eq]
    _ ≤ (t ^ 2 + 1) * (4 * (t - 1)) := by gcongr
    _ ≤ t ^ 4 := hpoly
    _ = (n : ℝ) := ht4

/-- Structural bounds and strict row-count inhomogeneity of `inhomogTwoPointRowCount` for
`256 ≤ n`. -/
theorem inhomogTwoPointRowCount_bounds {n : ℕ} (hn : 256 ≤ n) :
    (∀ i : Fin n, 1 ≤ inhomogTwoPointRowCount n i ∧ inhomogTwoPointRowCount n i ≤ n) ∧
      (∀ i : Fin n,
        (Real.sqrt n - 1) * Real.log (n : ℝ) ≤ (inhomogTwoPointRowCount n i : ℝ) ∧
          (inhomogTwoPointRowCount n i : ℝ) ≤ (Real.sqrt n + 1) * Real.log (n : ℝ)) ∧
      inhomogTwoPointRowCount n ⟨0, by omega⟩ < inhomogTwoPointRowCount n ⟨1, by omega⟩ := by
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsqrt_ge16 : (16 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn_nn]
    exact_mod_cast (by omega : 256 ≤ n)
  have hlog_gt4 : (4 : ℝ) < Real.log (n : ℝ) := four_lt_log_of_ge_256 hn
  have hub : (Real.sqrt n + 1) * Real.log (n : ℝ) ≤ (n : ℝ) :=
    sqrt_add_one_mul_log_le_self hn
  have hlow_gt1 : (1 : ℝ) < (Real.sqrt n - 1) * Real.log (n : ℝ) := by
    have h1 : (15 : ℝ) ≤ Real.sqrt n - 1 := by linarith
    nlinarith
  have hlow_nn : 0 ≤ (Real.sqrt n - 1) * Real.log (n : ℝ) := by linarith
  have hup_nn : 0 ≤ (Real.sqrt n + 1) * Real.log (n : ℝ) := by positivity
  have hgap : (Real.sqrt n - 1) * Real.log (n : ℝ) + 2 < (Real.sqrt n + 1) * Real.log (n : ℝ) := by
    nlinarith
  have hceil_lt :
      (Nat.ceil ((Real.sqrt n - 1) * Real.log (n : ℝ)) : ℝ) <
        (Real.sqrt n - 1) * Real.log (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one hlow_nn
  have hfloor_gt :
      (Real.sqrt n + 1) * Real.log (n : ℝ) - 1 <
        (Nat.floor ((Real.sqrt n + 1) * Real.log (n : ℝ)) : ℝ) :=
    Nat.sub_one_lt_floor _
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [inhomogTwoPointRowCount_def]
    split_ifs
    · refine ⟨Nat.one_le_ceil_iff.mpr (by linarith), ?_⟩
      exact Nat.ceil_le.mpr (by linarith)
    · refine ⟨Nat.le_floor (by norm_num; linarith), ?_⟩
      exact Nat.floor_le_of_le hub
  · intro i
    rw [inhomogTwoPointRowCount_def]
    split_ifs
    · refine ⟨Nat.le_ceil _, by linarith⟩
    · refine ⟨by linarith, Nat.floor_le hup_nn⟩
  · rw [inhomogTwoPointRowCount_def, inhomogTwoPointRowCount_def]
    change Nat.ceil ((Real.sqrt n - 1) * Real.log (n : ℝ)) <
      Nat.floor ((Real.sqrt n + 1) * Real.log (n : ℝ))
    have hlt_real :
        (Nat.ceil ((Real.sqrt n - 1) * Real.log (n : ℝ)) : ℝ) <
          (Nat.floor ((Real.sqrt n + 1) * Real.log (n : ℝ)) : ℝ) := by
      linarith
    exact_mod_cast hlt_real

/-- Joint inhabitation of `IsConstrainedRandomMatrix`, strict variance excess `ν^2 < δ`,
and row-count inhomogeneity `rLow < rUp` for `inhomogTwoPointLaw`. -/
theorem inhomogTwoPoint_prop1_joint_witness :
    (∀ᶠ n in atTop, ∀ hn : 1 ≤ n,
      IsConstrainedRandomMatrix (inhomogTwoPointLaw n) hn (inhomogTwoPointRowCount n)
        twoPointConstrainedX twoPointConstrainedZ) ∧
      (∀ᶠ n in atTop,
        firstEntryMean (inhomogTwoPointLaw n) twoPointConstrainedZ = 1 ∧
        firstEntrySqMean (inhomogTwoPointLaw n) twoPointConstrainedZ =
          1 + (1 / (2 * ((n : ℝ) + 1))) ^ 2 ∧
        (firstEntryMean (inhomogTwoPointLaw n) twoPointConstrainedZ) ^ 2 <
          firstEntrySqMean (inhomogTwoPointLaw n) twoPointConstrainedZ ∧
        rowCountMinNat (inhomogTwoPointRowCount n) <
          rowCountMaxNat (inhomogTwoPointRowCount n) ∧
        6 * firstEntrySqMean (inhomogTwoPointLaw n) twoPointConstrainedZ /
            (firstEntryMean (inhomogTwoPointLaw n) twoPointConstrainedZ) ^ 2 ≤
          (rowCountMinNat (inhomogTwoPointRowCount n) : ℝ)) ∧
      ∀ᶠ n in atTop,
        let ν := firstEntryMean (inhomogTwoPointLaw n) twoPointConstrainedZ
        let δ := firstEntrySqMean (inhomogTwoPointLaw n) twoPointConstrainedZ
        let rLow := rowCountMinNat (inhomogTwoPointRowCount n)
        let rUp := rowCountMaxNat (inhomogTwoPointRowCount n)
        let μ := constrainedMean (inhomogTwoPointRowCount n) ν
        ∫ ω, (twoPointConstrainedX ω ⊙ twoPointConstrainedZ ω).permanent
            ∂(inhomogTwoPointLaw n) = μ ∧
          alphaLow n rLow * Real.exp (betaLow n rLow rUp ν δ - 1) *
              (1 - 2 * Real.exp 1 / (n : ℝ) ^ 2) ≤
            (∫ ω, ((twoPointConstrainedX ω ⊙ twoPointConstrainedZ ω).permanent) ^ 2
                ∂(inhomogTwoPointLaw n)) / μ ^ 2 ∧
          (∫ ω, ((twoPointConstrainedX ω ⊙ twoPointConstrainedZ ω).permanent) ^ 2
                ∂(inhomogTwoPointLaw n)) / μ ^ 2 ≤
            alphaUp n rUp * Real.exp (betaUp n rLow rUp ν δ - 1) *
              (1 + 2 * Real.exp 1 / (n : ℝ) ^ 2) := by
  have h_ens : ∀ᶠ n in atTop, ∀ hn : 1 ≤ n,
      IsConstrainedRandomMatrix (inhomogTwoPointLaw n) hn (inhomogTwoPointRowCount n)
        twoPointConstrainedX twoPointConstrainedZ := by
    filter_upwards [eventually_ge_atTop 256] with n hn256 _
    rw [inhomogTwoPointLaw_def]
    exact isConstrainedRandomMatrix_twoPoint (by omega)
      (inhomogTwoPointRowCount_bounds hn256).1
      (inhomogTwoPointA_pos n) (inhomogTwoPointB_pos n) inhomogTwoPointP
  have hν_eq : ∀ᶠ n in atTop,
      firstEntryMean (inhomogTwoPointLaw n) twoPointConstrainedZ = 1 := by
    filter_upwards [eventually_ge_atTop 256] with n hn256
    have hn1 : 1 ≤ n := by omega
    rw [firstEntryMean_eq _ hn1, inhomogTwoPointLaw_def,
      integral_twoPointConstrainedZ hn1
        (fun i ↦ ((inhomogTwoPointRowCount_bounds hn256).1 i).2),
      inhomogTwoPointA_def, inhomogTwoPointB_def, inhomogTwoPointP_def]
    norm_num
    ring
  have hδ_eq : ∀ᶠ n in atTop,
      firstEntrySqMean (inhomogTwoPointLaw n) twoPointConstrainedZ =
        1 + (1 / (2 * ((n : ℝ) + 1))) ^ 2 := by
    filter_upwards [eventually_ge_atTop 256] with n hn256
    have hn1 : 1 ≤ n := by omega
    rw [firstEntrySqMean_eq _ hn1, inhomogTwoPointLaw_def,
      integral_twoPointConstrainedZ_sq hn1
        (fun i ↦ ((inhomogTwoPointRowCount_bounds hn256).1 i).2),
      inhomogTwoPointA_def, inhomogTwoPointB_def, inhomogTwoPointP_def]
    norm_num
    ring
  have h6 : ∀ᶠ n in atTop,
      6 * firstEntrySqMean (inhomogTwoPointLaw n) twoPointConstrainedZ /
          (firstEntryMean (inhomogTwoPointLaw n) twoPointConstrainedZ) ^ 2 ≤
        (rowCountMinNat (inhomogTwoPointRowCount n) : ℝ) := by
    filter_upwards [eventually_ge_atTop 256, hν_eq, hδ_eq] with n hn256 hν hδ
    have hn1 : 1 ≤ n := by omega
    have hlow : (60 : ℝ) < (rowCountMinNat (inhomogTwoPointRowCount n) : ℝ) := by
      obtain ⟨i₀, hi₀⟩ := exists_eq_rowCountMin hn1 (inhomogTwoPointRowCount n)
      rw [rowCountMinNat_eq hn1, ← hi₀]
      have hband := ((inhomogTwoPointRowCount_bounds hn256).2.1 i₀).1
      have hsqrt_ge16 : (16 : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]
        exact_mod_cast hn256
      have hlog_gt4 := four_lt_log_of_ge_256 hn256
      nlinarith
    have hε_le : (1 / (2 * ((n : ℝ) + 1))) ^ 2 ≤ 1 / 4 := by
      have hden : (2 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h1 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hden
      have : (1 / (2 * ((n : ℝ) + 1))) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      linarith
    rw [hν, hδ]
    linarith
  have hmid : ∀ᶠ n in atTop,
      firstEntryMean (inhomogTwoPointLaw n) twoPointConstrainedZ = 1 ∧
      firstEntrySqMean (inhomogTwoPointLaw n) twoPointConstrainedZ =
        1 + (1 / (2 * ((n : ℝ) + 1))) ^ 2 ∧
      (firstEntryMean (inhomogTwoPointLaw n) twoPointConstrainedZ) ^ 2 <
        firstEntrySqMean (inhomogTwoPointLaw n) twoPointConstrainedZ ∧
      rowCountMinNat (inhomogTwoPointRowCount n) <
        rowCountMaxNat (inhomogTwoPointRowCount n) ∧
      6 * firstEntrySqMean (inhomogTwoPointLaw n) twoPointConstrainedZ /
          (firstEntryMean (inhomogTwoPointLaw n) twoPointConstrainedZ) ^ 2 ≤
        (rowCountMinNat (inhomogTwoPointRowCount n) : ℝ) := by
    filter_upwards [eventually_ge_atTop 256, hν_eq, hδ_eq, h6] with n hn256 hν hδ h6_n
    have hn1 : 1 ≤ n := by omega
    have hlt_sq : (firstEntryMean (inhomogTwoPointLaw n) twoPointConstrainedZ) ^ 2 <
        firstEntrySqMean (inhomogTwoPointLaw n) twoPointConstrainedZ := by
      rw [hν, hδ]
      have : 0 < (1 / (2 * ((n : ℝ) + 1))) ^ 2 := by positivity
      linarith
    have hlt_r : rowCountMinNat (inhomogTwoPointRowCount n) <
        rowCountMaxNat (inhomogTwoPointRowCount n) := by
      rw [rowCountMinNat_eq hn1, rowCountMaxNat_eq hn1]
      exact lt_of_le_of_lt (rowCountMin_le hn1 _ ⟨0, by omega⟩)
        (lt_of_lt_of_le (inhomogTwoPointRowCount_bounds hn256).2.2
          (le_rowCountMax hn1 _ ⟨1, by omega⟩))
    exact ⟨hν, hδ, hlt_sq, hlt_r, h6_n⟩
  exact ⟨h_ens, hmid, IsConstrainedRandomMatrix.secondMoment_ratio_bounds_eventually h_ens h6⟩

/-- Joint verification of `(\ref{r_cond})`, $L^2$ convergence, and weak law of
large numbers on the inhomogeneous non-binary ensemble `inhomogTwoPointLaw`. -/
theorem inhomogTwoPoint_main_thm_joint_witness :
    (fun n : ℕ ↦
        firstEntrySqMean (inhomogTwoPointLaw n) twoPointConstrainedZ /
          ((firstEntryMean (inhomogTwoPointLaw n) twoPointConstrainedZ) ^ 2 *
            (rowCountMinNat (inhomogTwoPointRowCount n) : ℝ))) =o[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt n) ∧
    (fun n : ℕ ↦
        firstEntrySqMean (inhomogTwoPointLaw n) twoPointConstrainedZ /
          ((firstEntryMean (inhomogTwoPointLaw n) twoPointConstrainedZ) ^ 2 *
            (rowCountMinNat (inhomogTwoPointRowCount n) : ℝ)) -
            1 / (rowCountMaxNat (inhomogTwoPointRowCount n) : ℝ)) =o[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) ∧
    Tendsto (fun n : ℕ ↦
      ∫ ω, ((twoPointConstrainedX ω ⊙ twoPointConstrainedZ ω).permanent /
        constrainedMean (inhomogTwoPointRowCount n)
          (firstEntryMean (inhomogTwoPointLaw n) twoPointConstrainedZ) - 1) ^ 2
        ∂(inhomogTwoPointLaw n)) atTop (𝓝 0) ∧
    ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun n : ℕ ↦
        (inhomogTwoPointLaw n).real {ω | ε ≤
          |(twoPointConstrainedX ω ⊙ twoPointConstrainedZ ω).permanent /
            constrainedMean (inhomogTwoPointRowCount n)
              (firstEntryMean (inhomogTwoPointLaw n) twoPointConstrainedZ) - 1|})
        atTop (𝓝 0) := by
  have hprop := inhomogTwoPoint_prop1_joint_witness
  have h_ens := hprop.1
  have hr_band : ∀ᶠ n in atTop, ∀ i : Fin n,
      (Real.sqrt n - 1) * Real.log (n : ℝ) ≤ (inhomogTwoPointRowCount n i : ℝ) ∧
        (inhomogTwoPointRowCount n i : ℝ) ≤ (Real.sqrt n + 1) * Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 256] with n hn256
    exact (inhomogTwoPointRowCount_bounds hn256).2.1
  obtain ⟨hband1, hband2⟩ := isLittleO_inv_rowCountMin_of_logBand hr_band
  have hrem_n : (fun n : ℕ ↦
      (1 / (2 * ((n : ℝ) + 1))) ^ 2 / (rowCountMinNat (inhomogTwoPointRowCount n) : ℝ)) =o[atTop]
      fun n : ℕ ↦ 1 / (n : ℝ) := by
    have hbig : (fun n : ℕ ↦
        (1 / (2 * ((n : ℝ) + 1))) ^ 2 / (rowCountMinNat (inhomogTwoPointRowCount n) : ℝ)) =O[atTop]
        fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 256, hprop.2.1] with n hn256 hinfo
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hrMin1 : (1 : ℝ) ≤ (rowCountMinNat (inhomogTwoPointRowCount n) : ℝ) := by
        rw [rowCountMinNat_eq hn1]
        exact_mod_cast rowCountMin_pos hn1 fun i ↦ ((inhomogTwoPointRowCount_bounds hn256).1 i).1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
        abs_of_nonneg (by positivity), one_mul]
      have h1 : (1 / (2 * ((n : ℝ) + 1))) ^ 2 /
          (rowCountMinNat (inhomogTwoPointRowCount n) : ℝ) ≤
          (1 / (2 * ((n : ℝ) + 1))) ^ 2 / 1 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_one hrMin1
      have h2 : (1 / (2 * ((n : ℝ) + 1))) ^ 2 ≤ 1 / (n : ℝ) ^ 2 := by
        have hden : (n : ℝ) ≤ 2 * ((n : ℝ) + 1) := by linarith
        have hinv : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / (n : ℝ) :=
          one_div_le_one_div_of_le hn_pos hden
        simpa [one_div, inv_pow] using pow_le_pow_left₀ (by positivity) hinv 2
      linarith
    have ho : (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) =o[atTop] fun n : ℕ ↦ 1 / (n : ℝ) := by
      rw [Asymptotics.isLittleO_iff_tendsto' (by
        filter_upwards [eventually_ge_atTop 1] with n hn h0
        exfalso
        have hpos : 0 < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hn)
        linarith)]
      have heq : (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) / (1 / (n : ℝ))) =ᶠ[atTop]
          fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        field_simp
      rw [tendsto_congr' heq]
      exact tendsto_one_div_atTop_nhds_zero_nat
    exact hbig.trans_isLittleO ho
  have hrem_sqrt : (fun n : ℕ ↦
      (1 / (2 * ((n : ℝ) + 1))) ^ 2 / (rowCountMinNat (inhomogTwoPointRowCount n) : ℝ)) =o[atTop]
      fun n : ℕ ↦ 1 / Real.sqrt n := by
    have hns : (fun n : ℕ ↦ 1 / (n : ℝ)) =O[atTop] fun n : ℕ ↦ 1 / Real.sqrt n := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hsqrt_le : Real.sqrt n ≤ (n : ℝ) := by
        calc Real.sqrt n ≤ Real.sqrt ((n : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = (n : ℝ) := Real.sqrt_sq (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
        abs_of_nonneg (by positivity), one_mul]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) hsqrt_le
    exact hrem_n.trans_isBigO hns
  have hc1 : (fun n : ℕ ↦
      firstEntrySqMean (inhomogTwoPointLaw n) twoPointConstrainedZ /
        ((firstEntryMean (inhomogTwoPointLaw n) twoPointConstrainedZ) ^ 2 *
          (rowCountMinNat (inhomogTwoPointRowCount n) : ℝ))) =o[atTop]
      fun n : ℕ ↦ 1 / Real.sqrt n := by
    refine (hband1.add hrem_sqrt).congr' ?_ EventuallyEq.rfl
    filter_upwards [hprop.2.1] with n ⟨hν, hδ, _, _, _⟩
    simp [hν, hδ]
    ring
  have hc2 : (fun n : ℕ ↦
      firstEntrySqMean (inhomogTwoPointLaw n) twoPointConstrainedZ /
        ((firstEntryMean (inhomogTwoPointLaw n) twoPointConstrainedZ) ^ 2 *
          (rowCountMinNat (inhomogTwoPointRowCount n) : ℝ)) -
          1 / (rowCountMaxNat (inhomogTwoPointRowCount n) : ℝ)) =o[atTop]
      fun n : ℕ ↦ 1 / (n : ℝ) := by
    refine (hband2.add hrem_n).congr' ?_ EventuallyEq.rfl
    filter_upwards [hprop.2.1] with n ⟨hν, hδ, _, _, _⟩
    simp [hν, hδ]
    ring
  exact ⟨hc1, hc2,
    IsConstrainedRandomMatrix.tendsto_L2_perm_div_constrainedMean h_ens hc1 hc2,
    fun hε ↦ IsConstrainedRandomMatrix.tendsto_wlln_perm_div_constrainedMean h_ens hc1 hc2 hε⟩

end InhomogeneousTwoPointWitness

section BinaryWitnesses

private lemma ae_Z_one_of_twoPointMatrixLaw_one {n : ℕ} (r : Fin n → ℕ)
    (hr : ∀ i : Fin n, r i ≤ n) (p : unitInterval) (i j : Fin n) :
    ∀ᵐ ω ∂(twoPointMatrixLaw n r 1 1 p), twoPointConstrainedZ ω i j = 1 := by
  have hP1 : IsProbabilityMeasure (uniformOn (constrainedBinaryMatrices n r)) :=
    isProbabilityMeasure_uniformOn_constrainedBinaryMatrices hr
  have hP2 : IsProbabilityMeasure
      (Measure.pi fun _ : Fin n × Fin n ↦ bernoulliMeasure (1 : ℝ) 1 p) := inferInstance
  have hm : Measurable (fun ω : Matrix (Fin n) (Fin n) ℝ × (Fin n × Fin n → ℝ) ↦
      twoPointConstrainedZ ω i j) := by
    simp only [twoPointConstrainedZ_def, Matrix.of_apply]
    exact (measurable_pi_apply (i, j)).comp measurable_snd
  rw [ae_iff]
  have hpre : {ω | ¬ twoPointConstrainedZ ω i j = 1} =
      (fun ω ↦ twoPointConstrainedZ ω i j) ⁻¹' {x : ℝ | x ≠ 1} := rfl
  have hmset : MeasurableSet {x : ℝ | x ≠ (1 : ℝ)} := (measurableSet_singleton (1 : ℝ)).compl
  have hmap : Measure.map (fun ω ↦ twoPointConstrainedZ ω i j) (twoPointMatrixLaw n r 1 1 p) =
      bernoulliMeasure (1 : ℝ) 1 p := by
    have hcomp : (fun ω : Matrix (Fin n) (Fin n) ℝ × (Fin n × Fin n → ℝ) ↦
        twoPointConstrainedZ ω i j) = Function.eval (i, j) ∘ Prod.snd := by
      ext ω
      simp [twoPointConstrainedZ_def]
    rw [hcomp, twoPointMatrixLaw_def,
      ← Measure.map_map (measurable_pi_apply (i, j)) measurable_snd,
      measurePreserving_snd.map_eq,
      (measurePreserving_eval (fun _ : Fin n × Fin n ↦ bernoulliMeasure (1 : ℝ) 1 p) (i, j)).map_eq]
  rw [hpre, ← Measure.map_apply hm hmset, hmap, bernoulliMeasure_self_eq_dirac]
  simp

/-- Constant-$r_0 = 6$ $0$--$1$ witness for the Section 2 exponential second-moment growth theorem
`tendsto_const_rowCount_binary_secondMoment_ratio`. -/
theorem constSixBinary_witness :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let P : ∀ n, Measure (Matrix (Fin n) (Fin n) ℝ × (Fin n × Fin n → ℝ)) :=
      fun n ↦ twoPointMatrixLaw n (fun _ ↦ 6) 1 1 p
    let θ : ℝ := (1 - 1 / (6 : ℝ)) * Real.exp (1 / ((6 : ℝ) - 1))
    1 < θ ∧
      Tendsto (fun n : ℕ ↦
        ((∫ ω, ((twoPointConstrainedX ω ⊙ twoPointConstrainedZ ω).permanent) ^ 2 ∂(P n)) /
          (constrainedMean (fun _ : Fin n ↦ 6)
            (firstEntryMean (P n) twoPointConstrainedZ)) ^ 2) /
        (Real.exp (-(1 / ((6 : ℝ) - 1))) * θ ^ n)) atTop (𝓝 1) := by
  intro p P θ
  have h_ens : ∀ᶠ n in atTop, ∀ hn : 1 ≤ n,
      IsConstrainedRandomMatrix (P n) hn (fun _ ↦ 6)
        twoPointConstrainedX twoPointConstrainedZ := by
    filter_upwards [eventually_ge_atTop 6] with n hn6 hn1
    exact isConstrainedRandomMatrix_twoPoint hn1 (fun _ ↦ ⟨by omega, hn6⟩)
      zero_lt_one zero_lt_one p
  have hr_const : ∀ᶠ n in atTop, ∀ i : Fin n, (fun _ : Fin n ↦ 6) i = 6 :=
    Eventually.of_forall fun _ _ ↦ rfl
  have hZ_one : ∀ᶠ n in atTop, ∀ i j : Fin n, ∀ᵐ ω ∂(P n), twoPointConstrainedZ ω i j = 1 := by
    filter_upwards [eventually_ge_atTop 6] with n hn6 i j
    exact ae_Z_one_of_twoPointMatrixLaw_one (fun _ ↦ 6) (fun _ ↦ hn6) p i j
  exact ⟨one_lt_one_sub_inv_mul_exp (by decide),
    IsConstrainedRandomMatrix.tendsto_const_rowCount_binary_secondMoment_ratio
      (by decide : 6 ≤ 6) h_ens hr_const hZ_one⟩

/-- Homogeneous growing-$r_0(n) = \lceil \sqrt{n} \log n \rceil$ $0$--$1$ witness for
`tendsto_L2_homogeneous_binary` and `tendsto_wlln_homogeneous_binary`. -/
theorem homogSqrtLogBinary_witness :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let r₀ : ℕ → ℕ := fun n ↦ Nat.ceil (Real.sqrt n * Real.log n)
    let P : ∀ n, Measure (Matrix (Fin n) (Fin n) ℝ × (Fin n × Fin n → ℝ)) :=
      fun n ↦ twoPointMatrixLaw n (fun _ ↦ r₀ n) 1 1 p
    (∀ᶠ n in atTop, ∀ hn : 1 ≤ n,
      IsConstrainedRandomMatrix (P n) hn (fun _ ↦ r₀ n)
        twoPointConstrainedX twoPointConstrainedZ) ∧
      Tendsto (fun n : ℕ ↦ (r₀ n : ℝ) / Real.sqrt n) atTop atTop ∧
      Tendsto (fun n : ℕ ↦
        ∫ ω, ((twoPointConstrainedX ω ⊙ twoPointConstrainedZ ω).permanent /
          constrainedMean (fun _ : Fin n ↦ r₀ n)
            (firstEntryMean (P n) twoPointConstrainedZ) - 1) ^ 2 ∂(P n))
        atTop (𝓝 0) ∧
      ∀ {ε : ℝ}, 0 < ε →
        Tendsto (fun n : ℕ ↦
          (P n).real {ω | ε ≤
            |(twoPointConstrainedX ω ⊙ twoPointConstrainedZ ω).permanent /
              constrainedMean (fun _ : Fin n ↦ r₀ n)
                (firstEntryMean (P n) twoPointConstrainedZ) - 1|})
          atTop (𝓝 0) := by
  intro p r₀ P
  have h_ens : ∀ᶠ n in atTop, ∀ hn : 1 ≤ n,
      IsConstrainedRandomMatrix (P n) hn (fun _ ↦ r₀ n)
        twoPointConstrainedX twoPointConstrainedZ := by
    filter_upwards [eventually_ge_atTop 256] with n hn256 hn1
    have hlog4 := four_lt_log_of_ge_256 hn256
    have hub := sqrt_add_one_mul_log_le_self hn256
    have hr_ge1 : 1 ≤ r₀ n := by
      dsimp [r₀]
      rw [Nat.one_le_ceil_iff]
      have hsqrt16 : (16 : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]
        exact_mod_cast hn256
      nlinarith
    have hr_le : r₀ n ≤ n := by
      dsimp [r₀]
      rw [Nat.ceil_le]
      have h1 : Real.sqrt n * Real.log (n : ℝ) ≤ (Real.sqrt n + 1) * Real.log (n : ℝ) := by
        nlinarith
      exact h1.trans hub
    exact isConstrainedRandomMatrix_twoPoint hn1 (fun _ ↦ ⟨hr_ge1, hr_le⟩)
      zero_lt_one zero_lt_one p
  have hr_const : ∀ᶠ n in atTop, ∀ i : Fin n, (fun _ : Fin n ↦ r₀ n) i = r₀ n :=
    Eventually.of_forall fun _ _ ↦ rfl
  have hZ_one : ∀ᶠ n in atTop, ∀ i j : Fin n, ∀ᵐ ω ∂(P n), twoPointConstrainedZ ω i j = 1 := by
    filter_upwards [eventually_ge_atTop 256] with n hn256 i j
    have hr_le : ∀ _i : Fin n, r₀ n ≤ n := fun _ ↦ by
      dsimp [r₀]
      rw [Nat.ceil_le]
      have hlog4 := four_lt_log_of_ge_256 hn256
      have h1 : Real.sqrt n * Real.log (n : ℝ) ≤ (Real.sqrt n + 1) * Real.log (n : ℝ) := by
        nlinarith
      exact h1.trans (sqrt_add_one_mul_log_le_self hn256)
    exact ae_Z_one_of_twoPointMatrixLaw_one (fun _ ↦ r₀ n) hr_le p i j
  have h_grow : Tendsto (fun n : ℕ ↦ (r₀ n : ℝ) / Real.sqrt n) atTop atTop := by
    have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' atTop ?_ hlog
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
    have hle : Real.log (n : ℝ) ≤ (r₀ n : ℝ) / Real.sqrt n := by
      rw [le_div_iff₀ hsqrt_pos, mul_comm]
      exact Nat.le_ceil _
    exact hle
  exact ⟨h_ens, h_grow,
    IsConstrainedRandomMatrix.tendsto_L2_homogeneous_binary h_ens hr_const hZ_one h_grow,
    fun hε ↦ IsConstrainedRandomMatrix.tendsto_wlln_homogeneous_binary
      h_ens hr_const hZ_one h_grow hε⟩

/-- Concrete `3 × 3` $2$-regular circulant $0$--$1$ matrix witness verifying the van der Waerden
lower bound `constrainedBinaryMatrices_doublyRegular_permanent_ge` with strict inequality
$\mu_3 = 16/9 < 2 = \mathrm{per}(A)$. -/
theorem circulantTwoBinary_vdw_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j : Fin 3 ↦ if j = i ∨ j = i + 1 then 1 else 0
    A ∈ constrainedBinaryMatrices 3 (fun _ ↦ 2) ∧
      (∀ j : Fin 3, ∑ i : Fin 3, A i j = 2) ∧
      constrainedMean (fun _ : Fin 3 ↦ 2) 1 = 16 / 9 ∧
      A.permanent = 2 ∧
      constrainedMean (fun _ : Fin 3 ↦ 2) 1 < A.permanent := by
  intro A
  have hA_mem : A ∈ constrainedBinaryMatrices 3 (fun _ ↦ 2) := by
    rw [mem_constrainedBinaryMatrices_iff]
    intro i
    rw [mem_rowBinaryVectors_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · dsimp [A]
      split_ifs <;> simp
    · have hfilt : (Finset.univ.filter fun j : Fin 3 ↦ A i j = 1) = {i, i + 1} := by
        ext j
        fin_cases i <;> fin_cases j <;> simp [A]
      have hne : i ≠ i + 1 := by fin_cases i <;> decide
      rw [hfilt, Finset.card_pair hne]
  have hA_col : ∀ j : Fin 3, ∑ i : Fin 3, A i j = 2 := by
    intro j
    rw [Fin.sum_univ_three]
    fin_cases j <;> simp [A] <;> norm_num
  have hμ : constrainedMean (fun _ : Fin 3 ↦ 2) 1 = 16 / 9 := by
    rw [constrainedMean_const_one]
    norm_num [Nat.factorial]
  have hperm : A.permanent = 2 := by
    rw [permanent_eq_sum_permTerm]
    let σ₁ : Equiv.Perm (Fin 3) := 1
    let σ₂ : Equiv.Perm (Fin 3) :=
      ⟨fun i ↦ i + 1, fun i ↦ i - 1, fun i ↦ by simp, fun i ↦ by simp⟩
    have hne : σ₁ ≠ σ₂ := fun h ↦ by
      have := congrArg (fun f : Equiv.Perm (Fin 3) ↦ f 0) h
      simp [σ₁, σ₂] at this
    have hother : ∀ σ : Equiv.Perm (Fin 3), σ ≠ σ₁ → σ ≠ σ₂ → permTerm A σ = 0 := by
      intro σ h1 h2
      have h0 : ∃ i : Fin 3, A i (σ i) = 0 := by
        by_contra! hall
        have hok : ∀ i : Fin 3, σ i = i ∨ σ i = i + 1 := fun i ↦ by
          have hi := hall i
          dsimp [A] at hi
          by_contra hnot
          simp [hnot] at hi
        rcases hok 0 with h00 | h01
        · rcases hok 1 with h11 | h12
          · rcases hok 2 with h22 | h20
            · exact h1 (Equiv.ext fun i ↦ by fin_cases i <;> assumption)
            · have hinj : (2 : Fin 3) = 0 := σ.injective (h20.trans h00.symm)
              exact absurd hinj (by decide)
          · rcases hok 2 with h22 | h20
            · have hinj : (2 : Fin 3) = 1 :=
                σ.injective ((h22.trans (by decide : (2 : Fin 3) = 1 + 1)).trans h12.symm)
              exact absurd hinj (by decide)
            · have hinj : (2 : Fin 3) = 0 :=
                σ.injective ((h20.trans (by decide : (2 + 1 : Fin 3) = 0)).trans h00.symm)
              exact absurd hinj (by decide)
        · rcases hok 1 with h11 | h12
          · have hinj : (1 : Fin 3) = 0 := σ.injective (h11.trans (by simp [h01]))
            exact absurd hinj (by decide)
          · rcases hok 2 with h22 | h20
            · have hinj : (2 : Fin 3) = 1 := σ.injective (h22.trans (by simp [h12]))
              exact absurd hinj (by decide)
            · exact h2 (Equiv.ext fun i ↦ by fin_cases i <;> simp [σ₂, h01, h12, h20])
      obtain ⟨i, hi⟩ := h0
      rw [permTerm_def]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    have hsum : (∑ σ : Equiv.Perm (Fin 3), permTerm A σ) =
        ∑ σ ∈ ({σ₁, σ₂} : Finset (Equiv.Perm (Fin 3))), permTerm A σ := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro σ _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hother σ hnot.1 hnot.2
    rw [hsum, Finset.sum_pair hne]
    have h1val : permTerm A σ₁ = 1 := by
      rw [permTerm_def]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      simp [A, σ₁]
    have h2val : permTerm A σ₂ = 1 := by
      rw [permTerm_def]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      simp [A, σ₂]
    rw [h1val, h2val]
    norm_num
  have hge := constrainedBinaryMatrices_doublyRegular_permanent_ge (n := 3) (r := 2)
    (by decide) hA_mem hA_col
  rw [hμ, hperm] at hge
  exact ⟨hA_mem, hA_col, hμ, hperm, by linarith⟩

end BinaryWitnesses

end Papers.arxiv_2112_05627
