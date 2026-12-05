module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Farah, "Cutoff Phenomenon and
   Limiting Profile of a Random Walk on the Symmetric Group", arXiv:2112.04655 (v1),
   https://arxiv.org/abs/2112.04655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.DominanceKostka
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2112_04655.Defs

import PaperLib.Combinatorics.Enumerative.HardyRamanujan.Asymptotic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

/-!
# Diaconis–Shahshahani Upper Bound for Random Transpositions

Formalization of Section 1 Theorem 1 and Section 3 of Ahmed Farah,
*Cutoff Phenomenon and Limiting Profile of a Random Walk on the Symmetric Group*
(`arXiv:2112.04655v1`), on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2112_04655.randomTranspositions_upper_bound_charRatio`,
  `sq_one_div_add_mul_charRatio_le_one`, `sq_one_div_add_mul_charRatio_indiscrete`: Section 3
  Eq. and spectral bound.
- `Papers.arxiv_2112_04655.example_partition_seven_transpose`: Figure 1 example
  $(3, 2, 1, 1)' = (4, 2, 1) \vdash 7$.
- `Papers.arxiv_2112_04655.charRatio_eq_choose_sub_choose_div`,
  `charRatio_eq_sum_shifted_sq`, and `r_value_*_counterexample`: Eq. and
  Formalization note #3 counterexamples.
- `Papers.arxiv_2112_04655.charRatio_mono_dominates`, `twoRow_dominates_of_rowLen_le`,
  `charRatio_le_twoRow_of_rowLen_le`: Lemma 5 and two-row bound on canonical `Nat.Partition.twoRow`.
- `Papers.arxiv_2112_04655.innerZoneTopPartition`,
  `abs_one_div_add_mul_charRatio_lt_one_third`, `innerZone_sum_lt`: Lemma 6 ($A_1$ bound).
- `Papers.arxiv_2112_04655.factorial_le_exp_mul_log`, `innerZone_bound_le_exp_real`,
  `innerZone_bound_le_exp_cutoffStep`, `card_partition_isEquivalent_hardyRamanujan`,
  `diaconis_shahshahani_cutoff_upper_bound`: Section 3.4 and Section 1 Theorem 1.

## Source correspondence

- `main.tex` (`arXiv:2112.04655v1`): Sec. 1 Thm. 1, Sec. 3 Eq., Sec. 3.1 Fig. 1, Sec. 3.2
  Eq. & Lem. 5, Sec. 3.3 Lem. 6, and Sec. 3.4 Stirling / $A_1$ decay /
  Hardy–Ramanujan.

## Formalization notes

- **Formalization note #3** (`main.tex` Sec. 3.2, Eq. `\label{r-value}`, line 190): extraneous
  factor $2$ in $2 / \binom{n}{2}$, truncated conjugate limit $m$ instead of $\lambda_1$, and
  $+ j(j - 1)$ instead of $- j(j - 1)$, witnessed by `r_value_*_counterexample`; see
  `Papers/arxiv_2112_04655/README.md` (`## Formalization Notes`).
-/

public section

open Asymptotics Filter
open scoped BigOperators Nat

namespace Papers.arxiv_2112_04655

/-! ### 1. Section 3, Eq.: Central Plancherel Bound via `charRatio` -/

/-- Section 3, Eq.: rewriting the normalized Fourier-transform trace sum
in terms of the character ratio `charRatio`. -/
theorem sum_finrank_mul_charRatio_eq {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    have : NeZero n := ⟨by omega⟩
    (1 / 4 : ℝ) * ∑ lam ∈ (Finset.univ : Finset n.Partition).erase (Nat.Partition.indiscrete n),
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) ^ 2 *
          ‖LinearMap.trace ℂ (TauCeti.spechtModuleℂ lam)
              (TauCeti.fourierTransform (fun s ↦ (TauCeti.randomTranspositionDist n s : ℂ))
                (TauCeti.spechtModuleℂ lam).ρ) /
            (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℂ)‖ ^ (2 * k) =
      (1 / 4 : ℝ) * ∑ lam ∈ (Finset.univ : Finset n.Partition).erase (Nat.Partition.indiscrete n),
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) ^ 2 *
          (1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * charRatio lam) ^ (2 * k) := by
  intro
  congr 1
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  congr 1
  have htr : LinearMap.trace ℂ (TauCeti.spechtModuleℂ lam)
        (TauCeti.fourierTransform (fun s ↦ (TauCeti.randomTranspositionDist n s : ℂ))
          (TauCeti.spechtModuleℂ lam).ρ) =
      ∑ s : Equiv.Perm (Fin n),
        (TauCeti.randomTranspositionDist n s : ℂ) * (TauCeti.spechtModuleℂ lam).character s := by
    rw [TauCeti.fourierTransform_def, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, smul_eq_mul]; rfl
  have hs_val : LinearMap.trace ℂ (TauCeti.spechtModuleℂ lam)
        (TauCeti.fourierTransform (fun s ↦ (TauCeti.randomTranspositionDist n s : ℂ))
          (TauCeti.spechtModuleℂ lam).ρ) /
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℂ) =
      ((1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * charRatio lam : ℝ) : ℂ) := by
    rw [htr, TauCeti.sum_randomTranspositionDist_mul_spechtChar hn lam,
      one_div_add_mul_charRatio_eq_multiplier hn lam, Complex.ofReal_ratCast]
  rw [hs_val, Complex.norm_real, Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]

/-- Section 3, Eq.: Diaconis–Shahshahani Plancherel upper bound for the
$k$-step random-transpositions walk written in terms of `charRatio`. -/
theorem randomTranspositions_upper_bound_charRatio {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    have : NeZero n := ⟨by omega⟩
    ProbabilityTheory.tvDistVec
        (TauCeti.groupConvPow (TauCeti.randomTranspositionDist n) k)
        (TauCeti.uniformProb (Equiv.Perm (Fin n))) ^ 2 ≤
      (1 / 4 : ℝ) * ∑ lam ∈ (Finset.univ : Finset n.Partition).erase (Nat.Partition.indiscrete n),
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) ^ 2 *
          (1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * charRatio lam) ^ (2 * k) := by
  intro
  have h := TauCeti.diaconis_shahshahani_randomTranspositions_plancherel hn k
  dsimp only at h
  simp_rw [← one_div_add_mul_charRatio_eq_multiplier hn] at h
  linarith

/-- Elementary spectral bound (Section 3): $(\frac{1}{n} + \frac{n - 1}{n} r(\lambda))^2 \le 1$
for every $n \ge 2$ and $\lambda \vdash n$. -/
theorem sq_one_div_add_mul_charRatio_le_one {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition) :
    (1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * charRatio lam) ^ 2 ≤ 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [one_div_add_mul_charRatio_eq_multiplier hn lam, ← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _)
    (TauCeti.randomTranspositionMultiplier_abs_le lam) 2).trans_eq (one_pow 2)

/-- Tightness of the spectral bound at the trivial representation $\lambda = (n)$ ($n \ge 2$). -/
theorem sq_one_div_add_mul_charRatio_indiscrete {n : ℕ} (hn : 2 ≤ n) :
    (1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * charRatio (Nat.Partition.indiscrete n)) ^ 2 = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [charRatio_indiscrete hn,
    show 1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * 1 = 1 by field_simp [hn0]; ring, one_pow]

/-! ### 2. Section 3.1: Concrete Young-Diagram Transpose Example (Figure 1) -/

/-- Section 3.1 concrete example (Figure 1, `transpose.png`): $\lambda = (3, 2, 1, 1) \vdash 7$
has transpose $\lambda' = (4, 2, 1) \vdash 7$, exchanging $m = 4$ and $\lambda_1 = 3$. -/
theorem example_partition_seven_transpose :
    ∃ lam : (7 : ℕ).Partition,
      lam.parts = ({3, 2, 1, 1} : Multiset ℕ) ∧
        lam.conjugate.parts = ({4, 2, 1} : Multiset ℕ) ∧
        (YoungDiagram.ofPartition lam).colLen 0 = 4 ∧
        (YoungDiagram.ofPartition lam).rowLen 0 = 3 ∧
        (YoungDiagram.ofPartition lam.conjugate).colLen 0 = 3 ∧
        (YoungDiagram.ofPartition lam.conjugate).rowLen 0 = 4 := by
  let lam : (7 : ℕ).Partition :=
    ⟨({3, 2, 1, 1} : Multiset ℕ), fun hi ↦ by simp at hi; omega, by decide⟩
  have hparts : lam.parts = ({3, 2, 1, 1} : Multiset ℕ) := rfl
  have hsort : lam.parts.sort (· ≥ ·) = [3, 2, 1, 1] := by
    rw [hparts, Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
      Multiset.sort_cons _ _ _ (by simp), Multiset.sort_cons _ _ _ (by simp),
      Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]
  have hcol0 : (YoungDiagram.ofPartition lam).colLen 0 = 4 := by
    rw [YoungDiagram.colLen_zero_ofPartition, hparts]; decide
  have hrow0 : (YoungDiagram.ofPartition lam).rowLen 0 = 3 := by
    rw [YoungDiagram.rowLen_ofPartition, hsort]; rfl
  have hconj : lam.conjugate.parts = ({4, 2, 1} : Multiset ℕ) := by
    rw [Nat.Partition.conjugate_parts, YoungDiagram.coe_rowLens, YoungDiagram.colLen_transpose,
      hrow0]
    simp only [YoungDiagram.rowLen_transpose, YoungDiagram.colLen_ofPartition, hparts]; decide
  exact ⟨lam, hparts, hconj, hcol0, hrow0,
    by rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.colLen_transpose, hrow0],
    by rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose, hcol0]⟩

/-! ### 3. Section 3.2, Eq.: Character Ratio Formulas & Formalization note #3 -/

/-- Corrected first Frobenius formula in Section 3.2, Eq.:
$r(\lambda) = \binom{n}{2}^{-1}(\sum_{i=0}^{m-1} \binom{\lambda_i}{2} -
\sum_{j=0}^{\lambda_1-1} \binom{\lambda'_j}{2})$ for $n \ge 2$. -/
theorem charRatio_eq_choose_sub_choose_div {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition) :
    charRatio lam =
      (1 / (n.choose 2 : ℝ)) *
        (∑ i ∈ Finset.range ((YoungDiagram.ofPartition lam).colLen 0),
            (((YoungDiagram.ofPartition lam).rowLen i).choose 2 : ℝ) -
          ∑ j ∈ Finset.range ((YoungDiagram.ofPartition lam).rowLen 0),
            (((YoungDiagram.ofPartition lam).colLen j).choose 2 : ℝ)) := by
  have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hnat : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    have hcast : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := congrArg Nat.cast hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one] at hcast
    linarith
  rw [charRatio_eq_two_mul_contentSum_div hn lam,
    YoungDiagram.contentSum_eq_sum_choose_sub_sum_choose, hch]
  push_cast
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0), hn1]

/-- Corrected second shifted-square formula in Section 3.2, Eq.:
$r(\lambda) = \frac{1}{n(n-1)} \sum_{j=1}^m ((\lambda_j - j)^2 + (\lambda_j - j) - j(j - 1))$. -/
theorem charRatio_eq_sum_shifted_sq {n : ℕ} (hn : 2 ≤ n) (lam : n.Partition) :
    charRatio lam =
      (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ i ∈ Finset.range ((YoungDiagram.ofPartition lam).colLen 0),
          ((((YoungDiagram.ofPartition lam).rowLen i : ℝ) - ((i + 1 : ℕ) : ℝ)) ^ 2 +
            (((YoungDiagram.ofPartition lam).rowLen i : ℝ) - ((i + 1 : ℕ) : ℝ)) -
            ((i + 1 : ℕ) : ℝ) * (i : ℝ)) := by
  rw [charRatio_eq_two_mul_contentSum_div hn lam]
  have h2r : (2 : ℝ) * ((YoungDiagram.ofPartition lam).contentSum : ℝ) =
      ∑ i ∈ Finset.range ((YoungDiagram.ofPartition lam).colLen 0),
        ((YoungDiagram.ofPartition lam).rowLen i : ℝ) *
          (((YoungDiagram.ofPartition lam).rowLen i : ℝ) - 1 - 2 * (i : ℝ)) := by
    exact_mod_cast YoungDiagram.two_mul_contentSum_eq_sum_range
      (μ := YoungDiagram.ofPartition lam) (le_refl _)
  rw [Finset.sum_congr rfl fun i _ ↦ (by push_cast; ring :
    ((((YoungDiagram.ofPartition lam).rowLen i : ℝ) - ((i + 1 : ℕ) : ℝ)) ^ 2 +
      (((YoungDiagram.ofPartition lam).rowLen i : ℝ) - ((i + 1 : ℕ) : ℝ)) -
      ((i + 1 : ℕ) : ℝ) * (i : ℝ)) =
    ((YoungDiagram.ofPartition lam).rowLen i : ℝ) *
      (((YoungDiagram.ofPartition lam).rowLen i : ℝ) - 1 - 2 * (i : ℝ))),
    ← h2r, one_div, inv_mul_eq_div]

/-- **Formalization note #3(a)** counterexample (`main.tex` line 190): the extraneous factor of $2$
in $2 / \binom{n}{2}$ evaluates to $2 \ne 1 = r((3))$ at $n = 3$, $\lambda = (3)$. -/
theorem r_value_factor_two_counterexample :
    (2 / ((3 : ℕ).choose 2 : ℝ)) *
        (∑ i ∈ Finset.range ((YoungDiagram.ofPartition (Nat.Partition.indiscrete 3)).colLen 0),
            (((YoungDiagram.ofPartition (Nat.Partition.indiscrete 3)).rowLen i).choose 2 : ℝ) -
          ∑ j ∈ Finset.range ((YoungDiagram.ofPartition (Nat.Partition.indiscrete 3)).rowLen 0),
            (((YoungDiagram.ofPartition (Nat.Partition.indiscrete 3)).colLen j).choose 2 : ℝ)) =
        2 ∧
      charRatio (Nat.Partition.indiscrete 3) = 1 ∧ (2 : ℝ) ≠ 1 := by
  have htrue := charRatio_eq_choose_sub_choose_div (by omega : 2 ≤ 3) (Nat.Partition.indiscrete 3)
  have h1 : charRatio (Nat.Partition.indiscrete 3) = 1 := charRatio_indiscrete (by omega)
  rw [h1] at htrue
  exact ⟨by rw [show (2 / ((3 : ℕ).choose 2 : ℝ)) = 2 * (1 / ((3 : ℕ).choose 2 : ℝ)) by ring,
    mul_assoc, ← htrue, mul_one], h1, by norm_num⟩

/-- **Formalization note #3(b)** counterexample (`main.tex` line 190): truncating the conjugate sum
to $m = 2$ terms at $n = 6$, $\lambda = (3, 3)$ yields $4 / 15 \ne 1 / 5 = r((3, 3))$. -/
theorem r_value_transpose_limit_counterexample :
    ∃ lam : (6 : ℕ).Partition,
      lam.parts = ({3, 3} : Multiset ℕ) ∧
        (YoungDiagram.ofPartition lam).colLen 0 = 2 ∧
        (YoungDiagram.ofPartition lam).rowLen 0 = 3 ∧
        (1 / ((6 : ℕ).choose 2 : ℝ)) *
          (∑ i ∈ Finset.range ((YoungDiagram.ofPartition lam).colLen 0),
              (((YoungDiagram.ofPartition lam).rowLen i).choose 2 : ℝ) -
            ∑ j ∈ Finset.range ((YoungDiagram.ofPartition lam).colLen 0),
              (((YoungDiagram.ofPartition lam).colLen j).choose 2 : ℝ)) = 4 / 15 ∧
        charRatio lam = 1 / 5 ∧ (4 / 15 : ℝ) ≠ 1 / 5 := by
  let lam : (6 : ℕ).Partition := ⟨({3, 3} : Multiset ℕ), fun hi ↦ by simp at hi; omega, by decide⟩
  have hparts : lam.parts = ({3, 3} : Multiset ℕ) := rfl
  have hsort : lam.parts.sort (· ≥ ·) = [3, 3] := by
    rw [hparts, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp),
      Multiset.sort_singleton]
  have hcol0 : (YoungDiagram.ofPartition lam).colLen 0 = 2 := by
    rw [YoungDiagram.colLen_zero_ofPartition, hparts]; decide
  have hrow : ∀ i < 2, (YoungDiagram.ofPartition lam).rowLen i = 3 := fun i hi ↦ by
    rw [YoungDiagram.rowLen_ofPartition, hsort]; interval_cases i <;> rfl
  have hcol : ∀ j < 3, (YoungDiagram.ofPartition lam).colLen j = 2 := fun j hj ↦ by
    rw [YoungDiagram.colLen_ofPartition, hparts]; interval_cases j <;> decide
  exact ⟨lam, hparts, hcol0, hrow 0 (by omega),
    by simp only [hcol0, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hrow 0 (by omega),
        hrow 1 (by omega), hcol 1 (by omega)]; norm_num [Nat.choose],
    by rw [charRatio_eq_choose_sub_choose_div (by omega : 2 ≤ 6) lam]
       simp only [hcol0, hrow 0 (by omega), Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        hrow 1 (by omega), hcol 1 (by omega), hcol 2 (by omega)]; norm_num [Nat.choose],
    by norm_num⟩

/-- **Formalization note #3(c)** counterexample (`main.tex` line 190): using $+ j(j - 1)$ instead of
$- j(j - 1)$ evaluates to $+1 \ne -1 = r((1, 1))$ at $n = 2$, $\lambda = (1, 1)$. -/
theorem r_value_plus_sign_counterexample :
    (1 / ((2 : ℝ) * ((2 : ℝ) - 1))) *
        ∑ i ∈ Finset.range ((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2)).colLen 0),
          ((((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2)).rowLen i : ℝ) -
              ((i + 1 : ℕ) : ℝ)) ^ 2 +
            (((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2)).rowLen i : ℝ) -
              ((i + 1 : ℕ) : ℝ)) +
            ((i + 1 : ℕ) : ℝ) * (i : ℝ)) = 1 ∧
      charRatio (TauCeti.Nat.Partition.ones 2) = -1 ∧ (1 : ℝ) ≠ -1 := by
  have hparts : (TauCeti.Nat.Partition.ones 2).parts = ({1, 1} : Multiset ℕ) :=
    TauCeti.Nat.Partition.ones_parts 2
  have hsort : (TauCeti.Nat.Partition.ones 2).parts.sort (· ≥ ·) = [1, 1] := by
    rw [hparts, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp),
      Multiset.sort_singleton]
  have hcol0 : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2)).colLen 0 = 2 := by
    rw [YoungDiagram.colLen_zero_ofPartition, hparts]; decide
  have hrow : ∀ i < 2, (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2)).rowLen i = 1 :=
    fun i hi ↦ by rw [YoungDiagram.rowLen_ofPartition, hsort]; interval_cases i <;> rfl
  exact ⟨by simp only [hcol0, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hrow 0 (by omega), hrow 1 (by omega)]; norm_num,
    by rw [charRatio_eq_sum_shifted_sq (by omega : 2 ≤ 2)]
       simp only [hcol0, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        hrow 0 (by omega), hrow 1 (by omega)]; norm_num, by norm_num⟩

/-! ### 4. Section 3.2, Lemma 5: Dominance Monotonicity and Two-Row Upper Bound -/

/-- **Lemma 5** (Section 3.2): if $\mu \trianglelefteq \lambda$ (`lam.Dominates mu`), then
$r(\mu) \le r(\lambda)$ for $n \ge 2$. -/
theorem charRatio_mono_dominates {n : ℕ} (hn : 2 ≤ n) {mu lam : n.Partition}
    (hdom : lam.Dominates mu) : charRatio mu ≤ charRatio lam := by
  rw [charRatio_eq_two_mul_contentSum_div hn mu, charRatio_eq_two_mul_contentSum_div hn lam]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcs : ((YoungDiagram.ofPartition mu).contentSum : ℝ) ≤
      ((YoungDiagram.ofPartition lam).contentSum : ℝ) :=
    Int.cast_le.mpr (YoungDiagram.contentSum_ofPartition_le_of_dominates hdom)
  exact div_le_div_of_nonneg_right (by linarith) (by nlinarith)

private lemma sum_take_one_eq_getD (l : List ℕ) : (l.take 1).sum = l.getD 0 0 := by
  cases l <;> simp

private lemma sum_take_two_eq_getD (l : List ℕ) :
    (l.take 2).sum = l.getD 0 0 + l.getD 1 0 := by
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp

/-- Section 3.2 dominance observation: if $\lambda_1 \le k$ with $n \le 2k$ and $k \le n$, then
the canonical two-row partition `Nat.Partition.twoRow n (n - k)` (i.e. $(k, n - k)$) dominates
$\lambda$. -/
theorem twoRow_dominates_of_rowLen_le {n k : ℕ} (hn : 1 ≤ n) (h2k : n ≤ 2 * k)
    (hk : k ≤ n) {lam : n.Partition} (hrow : (YoungDiagram.ofPartition lam).rowLen 0 ≤ k) :
    (Nat.Partition.twoRow n (n - k) (by omega)).Dominates lam := by
  have hsort : (Nat.Partition.twoRow n (n - k) (by omega)).parts.sort (· ≥ ·) =
      if k = n then [n] else [k, n - k] := by
    rw [Nat.Partition.sort_parts_twoRow]
    by_cases hkn : k = n
    · simp [hkn, show 0 < n by omega]
    · have hpos : 0 < n - k := by omega
      simp [hkn, hpos, Nat.sub_sub_self hk]
  rw [Nat.Partition.dominates_iff]; intro j
  have hle_sum : ((lam.parts.sort (· ≥ ·)).take j).sum ≤ n :=
    ((List.take_sublist _ _).sum_le_sum fun _ _ ↦ Nat.zero_le _).trans_eq
      (Nat.Partition.sum_sort_parts lam)
  rw [hsort]; rcases j with _ | _ | j
  · simp
  · rw [sum_take_one_eq_getD, ← YoungDiagram.rowLen_ofPartition]
    by_cases hkn : k = n <;> simp only [hkn, ite_true, ite_false, List.take, List.sum_cons,
      List.sum_nil] <;> omega
  · by_cases hkn : k = n
    · rw [ite_eq_left hkn]; simpa using hle_sum
    · rw [ite_eq_right hkn]; simpa [Nat.add_sub_of_le hk] using hle_sum

/-- Section 3.2 character-ratio observation: for $n \ge 2$, $n \le 2k$, $k \le n$, and
$\lambda_1 \le k$, we have $r(\lambda) \le r((k, n - k))$. -/
theorem charRatio_le_twoRow_of_rowLen_le {n k : ℕ} (hn : 2 ≤ n) (h2k : n ≤ 2 * k) (hk : k ≤ n)
    {lam : n.Partition} (hrow : (YoungDiagram.ofPartition lam).rowLen 0 ≤ k) :
    charRatio lam ≤ charRatio (Nat.Partition.twoRow n (n - k) (by omega)) :=
  charRatio_mono_dominates hn (twoRow_dominates_of_rowLen_le (by omega) h2k hk hrow)

/-! ### 5. Section 3.3, Lemma 6: Inner-Zone ($A_1$) Character-Ratio and Sum Bound -/

/-- The dominating three-row partition $\lambda^* = (b, b, n - 2b) \vdash n$ ($n \ge 9$,
$b = \lceil n / 3 \rceil = (n + 2) / 3$) used in Lemma 6. -/
def innerZoneTopPartition {n : ℕ} (hn : 9 ≤ n) : n.Partition where
  parts := let b := (n + 2) / 3; ({b, b, n - 2 * b} : Multiset ℕ)
  parts_pos := by
    intro i hi; rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons] at hi
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hi; omega
  parts_sum := by
    rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_cons,
      Multiset.sum_singleton]; omega

/-- Parts multiset of `innerZoneTopPartition`. -/
theorem innerZoneTopPartition_parts {n : ℕ} (hn : 9 ≤ n) :
    (innerZoneTopPartition hn).parts =
      ({(n + 2) / 3, (n + 2) / 3, n - 2 * ((n + 2) / 3)} : Multiset ℕ) := by rfl

private lemma innerZoneTopPartition_sort_parts {n : ℕ} (hn : 9 ≤ n) :
    (innerZoneTopPartition hn).parts.sort (· ≥ ·) =
      [(n + 2) / 3, (n + 2) / 3, n - 2 * ((n + 2) / 3)] := by
  rw [innerZoneTopPartition_parts, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
    Multiset.sort_cons _ _ _ (by simp; omega), Multiset.sort_cons _ _ _ (by simp; omega),
    Multiset.sort_singleton]

/-- Every partition $\lambda \in A_1$ ($n \ge 9$) is dominated by $\lambda^* = (b, b, n - 2b)$. -/
theorem innerZoneTopPartition_dominates {n : ℕ} (hn : 9 ≤ n) {lam : n.Partition}
    (hlam : lam ∈ innerZone n) :
    (innerZoneTopPartition hn).Dominates lam := by
  have hrow0 : 3 * (YoungDiagram.ofPartition lam).rowLen 0 ≤ n := (mem_innerZone_iff.mp hlam).1
  have hrow1 := (YoungDiagram.ofPartition lam).rowLen_anti 0 1 (by omega)
  rw [Nat.Partition.dominates_iff]; intro j
  have hle_sum : ((lam.parts.sort (· ≥ ·)).take j).sum ≤ n :=
    ((List.take_sublist _ _).sum_le_sum fun _ _ ↦ Nat.zero_le _).trans_eq
      (Nat.Partition.sum_sort_parts lam)
  rw [innerZoneTopPartition_sort_parts]; rcases j with _ | _ | _ | j
  · simp
  · rw [sum_take_one_eq_getD, ← YoungDiagram.rowLen_ofPartition]
    dsimp only [List.take, List.sum_cons, List.sum_nil]; omega
  · rw [sum_take_two_eq_getD, ← YoungDiagram.rowLen_ofPartition, ← YoungDiagram.rowLen_ofPartition]
    dsimp only [List.take, List.sum_cons, List.sum_nil]; omega
  · simpa [show (n + 2) / 3 + ((n + 2) / 3 + (n - 2 * ((n + 2) / 3))) = n by omega] using hle_sum

/-- Section 3.3, Lemma 6 exact closed form and upper bound on $r(\lambda^*)$: for $n \ge 9$,
$r(\lambda^*) \le \frac{1}{n - 1}(\frac{n}{3} - 3 + \frac{20}{3n})$. -/
theorem charRatio_innerZoneTopPartition_le {n : ℕ} (hn : 9 ≤ n) :
    charRatio (innerZoneTopPartition hn) ≤
      (1 / ((n : ℝ) - 1)) * ((n : ℝ) / 3 - 3 + 20 / (3 * (n : ℝ))) := by
  set bn : ℕ := (n + 2) / 3
  have hcol0 : (YoungDiagram.ofPartition (innerZoneTopPartition hn)).colLen 0 = 3 := by
    rw [YoungDiagram.colLen_zero_ofPartition, innerZoneTopPartition_parts]; simp
  have hr (i : ℕ) : (YoungDiagram.ofPartition (innerZoneTopPartition hn)).rowLen i =
      ([bn, bn, n - 2 * bn] : List ℕ).getD i 0 := by
    rw [YoungDiagram.rowLen_ofPartition, innerZoneTopPartition_sort_parts]
  rw [charRatio_eq_two_mul_contentSum_div (by omega) (innerZoneTopPartition hn)]
  have h2z := YoungDiagram.two_mul_contentSum_eq_sum_range
    (μ := YoungDiagram.ofPartition (innerZoneTopPartition hn)) (le_of_eq hcol0)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hr, List.getD] at h2z
  set N : ℝ := (bn : ℝ) * ((bn : ℝ) - 1 - 2 * 0) + (bn : ℝ) * ((bn : ℝ) - 1 - 2 * 1) +
    ((n : ℝ) - 2 * (bn : ℝ)) * (((n : ℝ) - 2 * (bn : ℝ)) - 1 - 2 * 2)
  have hcast :
      (2 : ℝ) * ((YoungDiagram.ofPartition (innerZoneTopPartition hn)).contentSum : ℝ) = N := by
    have h1 : (2 : ℝ) * ((YoungDiagram.ofPartition (innerZoneTopPartition hn)).contentSum : ℝ) =
        (bn : ℝ) * ((bn : ℝ) - 1 - 2 * 0) + (bn : ℝ) * ((bn : ℝ) - 1 - 2 * 1) +
          ((n - 2 * bn : ℕ) : ℝ) * (((n - 2 * bn : ℕ) : ℝ) - 1 - 2 * 2) := by exact_mod_cast h2z
    rw [h1, Nat.cast_sub (by omega : 2 * bn ≤ n), Nat.cast_mul, Nat.cast_ofNat]
  rw [hcast]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge9 : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hD : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hn_pos (by linarith)
  have h3ge : (n : ℝ) ≤ 3 * (bn : ℝ) := by
    simpa using (Nat.cast_le (α := ℝ).mpr (by omega : n ≤ 3 * bn))
  have h3le : 3 * (bn : ℝ) ≤ (n : ℝ) + 2 := by
    simpa using (Nat.cast_le (α := ℝ).mpr (by omega : 3 * bn ≤ n + 2))
  have hnum : 3 * N ≤ (n : ℝ) ^ 2 - 9 * (n : ℝ) + 20 := by
    have hid : 3 * N = (n : ℝ) ^ 2 - 9 * (n : ℝ) + 2 * (3 * (bn : ℝ) - (n : ℝ)) ^ 2 +
        6 * (3 * (bn : ℝ) - (n : ℝ)) := by dsimp only [N]; ring
    nlinarith
  rw [show (1 / ((n : ℝ) - 1)) * ((n : ℝ) / 3 - 3 + 20 / (3 * (n : ℝ))) =
    ((n : ℝ) ^ 2 - 9 * (n : ℝ) + 20) / (3 * ((n : ℝ) * ((n : ℝ) - 1))) by
      field_simp [hn_pos.ne', (show (n : ℝ) - 1 ≠ 0 by linarith)]; ring,
    div_le_div_iff₀ hD (by positivity)]
  nlinarith

/-- Section 3.3, Lemma 6 multiplier bound on $\lambda^*$: for $n \ge 9$,
$\frac{1}{n} + \frac{n - 1}{n} r(\lambda^*) \le \frac{1}{3} - \frac{2}{n} + \frac{20}{3n^2}$. -/
theorem one_div_add_mul_charRatio_innerZoneTopPartition_le {n : ℕ} (hn : 9 ≤ n) :
    1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * charRatio (innerZoneTopPartition hn) ≤
      1 / 3 - 2 / (n : ℝ) + 20 / (3 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge9 : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 := mul_le_mul_of_nonneg_left (charRatio_innerZoneTopPartition_le hn)
    (div_nonneg (show (0 : ℝ) ≤ (n : ℝ) - 1 by linarith) hn_pos.le)
  have hsimp : 1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) *
        ((1 / ((n : ℝ) - 1)) * ((n : ℝ) / 3 - 3 + 20 / (3 * (n : ℝ)))) =
      1 / 3 - 2 / (n : ℝ) + 20 / (3 * (n : ℝ) ^ 2) := by
    field_simp [hn_pos.ne', (show (n : ℝ) - 1 ≠ 0 by linarith)]; ring
  linarith

/-- For $1 \le n \le 8$, the inner zone $A_1$ is empty ($n \le \lambda_1 \lambda'_1 \le (n/3)^2$
forces $n \ge 9$). -/
theorem innerZone_eq_empty_of_lt_nine {n : ℕ} (hn1 : 1 ≤ n) (hn9 : n < 9) :
    innerZone n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro lam hlam
  obtain ⟨hrow, hcol⟩ := mem_innerZone_iff.mp hlam
  have hsum := YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition lam) (le_refl _)
  rw [YoungDiagram.card_ofPartition] at hsum
  have hcard : n ≤ (YoungDiagram.ofPartition lam).colLen 0 *
      (YoungDiagram.ofPartition lam).rowLen 0 := by
    simpa [hsum] using Finset.sum_le_sum fun i (_ : i ∈ Finset.range _) ↦
      (YoungDiagram.ofPartition lam).rowLen_anti 0 i (Nat.zero_le i)
  nlinarith

/-- Pointwise inner-zone Fourier multiplier bound (Section 3.3, Lemma 6): for every $n \ge 1$ and
every $\lambda \in A_1$, $|\frac{1}{n} + \frac{n - 1}{n} r(\lambda)| < \frac{1}{3}$. -/
theorem abs_one_div_add_mul_charRatio_lt_one_third {n : ℕ} (hn : 1 ≤ n) {lam : n.Partition}
    (hlam : lam ∈ innerZone n) :
    |1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * charRatio lam| < 1 / 3 := by
  by_cases hn9 : n < 9
  · rw [innerZone_eq_empty_of_lt_nine hn hn9] at hlam; exact absurd hlam (Finset.notMem_empty _)
  · push Not at hn9
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge9 : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn9
    have hcoeff : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := div_nonneg (by linarith) hn_pos.le
    set B : ℝ := (1 / ((n : ℝ) - 1)) * ((n : ℝ) / 3 - 3 + 20 / (3 * (n : ℝ)))
    have hB : ((n : ℝ) - 1) / (n : ℝ) * B = 1 / 3 - 3 / (n : ℝ) + 20 / (3 * (n : ℝ) ^ 2) := by
      dsimp only [B]; field_simp [hn_pos.ne', (show (n : ℝ) - 1 ≠ 0 by linarith)]
    have hup_r : charRatio lam ≤ B :=
      (charRatio_mono_dominates (by omega) (innerZoneTopPartition_dominates hn9 hlam)).trans
        (charRatio_innerZoneTopPartition_le hn9)
    have hlo_r : -B ≤ charRatio lam := by
      have h' : charRatio lam.conjugate ≤ B :=
        (charRatio_mono_dominates (by omega)
          (innerZoneTopPartition_dominates hn9 (conjugate_mem_innerZone_iff.mpr hlam))).trans
          (charRatio_innerZoneTopPartition_le hn9)
      rw [charRatio_conjugate] at h'; linarith
    have hup_m := (mul_le_mul_of_nonneg_left hup_r hcoeff).trans_eq hB
    have hlo_m : -(1 / 3 - 3 / (n : ℝ) + 20 / (3 * (n : ℝ) ^ 2)) ≤
        ((n : ℝ) - 1) / (n : ℝ) * charRatio lam := by
      have := mul_le_mul_of_nonneg_left hlo_r hcoeff; rw [mul_neg, hB] at this; exact this
    have hpos1 : 0 < 2 / (n : ℝ) - 20 / (3 * (n : ℝ) ^ 2) := by
      rw [show 2 / (n : ℝ) - 20 / (3 * (n : ℝ) ^ 2) =
        (6 * (n : ℝ) - 20) / (3 * (n : ℝ) ^ 2) by field_simp [hn_pos.ne']; ring]
      exact div_pos (by linarith) (by positivity)
    have hfrac1 : 1 / (n : ℝ) - 3 / (n : ℝ) = -(2 / (n : ℝ)) := by ring
    have hfrac2 : 1 / (n : ℝ) + 3 / (n : ℝ) = 2 / (n : ℝ) + 2 / (n : ℝ) := by ring
    exact abs_lt.mpr ⟨by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hn_pos], by linarith⟩

/-- **Lemma 6** (Section 3.3): for every $n \ge 1$ and $k \in \mathbb{N}$,
$\sum_{\lambda \in A_1} d_\lambda^2 (\frac{1}{n} + \frac{n - 1}{n} r(\lambda))^{2k} <
(\frac{1}{3})^{2k} n!$. -/
theorem innerZone_sum_lt {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∑ lam ∈ innerZone n,
        (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) ^ 2 *
          (1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * charRatio lam) ^ (2 * k) <
      (1 / 3 : ℝ) ^ (2 * k) * (n ! : ℝ) := by
  let deg : n.Partition → ℝ := fun lam ↦ (Module.finrank ℂ (TauCeti.spechtModuleℂ lam) : ℝ) ^ 2
  have htot : ∑ lam : n.Partition, deg lam = (n ! : ℝ) := by
    have hcast : ∑ lam : n.Partition,
        (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℝ) ^ 2 = (n ! : ℝ) := by
      exact_mod_cast TauCeti.sum_finrank_spechtModule_sq n
    simpa only [deg, TauCeti.finrank_spechtModuleℂ] using hcast
  have hdeg_lt : ∑ lam ∈ innerZone n, deg lam < (n ! : ℝ) := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (t := (Finset.univ : Finset n.Partition).erase (Nat.Partition.indiscrete n)) (f := deg)
      (fun lam hlam ↦ Finset.mem_erase.mpr
        ⟨fun heq ↦ indiscrete_not_mem_innerZone hn (heq ▸ hlam), Finset.mem_univ lam⟩)
      fun _ _ _ ↦ sq_nonneg _
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset n.Partition) deg
      (Finset.mem_univ (Nat.Partition.indiscrete n))
    have htriv : deg (Nat.Partition.indiscrete n) = 1 := by
      dsimp only [deg]
      rw [TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule_indiscrete]; norm_num
    linarith
  have hle : ∑ lam ∈ innerZone n,
        deg lam * (1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * charRatio lam) ^ (2 * k) ≤
      (∑ lam ∈ innerZone n, deg lam) * (1 / 3 : ℝ) ^ (2 * k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun lam hlam ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [pow_mul, ← sq_abs, ← pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_one_div_add_mul_charRatio_lt_one_third hn hlam).le (2 * k)
  linarith [mul_lt_mul_of_pos_right hdeg_lt (by positivity : (0 : ℝ) < (1 / 3 : ℝ) ^ (2 * k))]

/-! ### 6. Section 3.4 & Section 1, Theorem 1: Cutoff Upper Bound -/

private lemma factorial_le_pow_self (n : ℕ) : n ! ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (m + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ m) m))

/-- Coarse Stirling bound (Section 3.4): $n! \le e^{n \log n}$ for every $n \ge 1$. -/
theorem factorial_le_exp_mul_log {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) ≤ Real.exp ((n : ℝ) * Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  calc (n ! : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast factorial_le_pow_self n
    _ = (Real.exp (Real.log (n : ℝ))) ^ n := by rw [Real.exp_log hn_pos]
    _ = Real.exp ((n : ℝ) * Real.log (n : ℝ)) := by rw [← Real.exp_nat_mul]

private lemma innerZone_rpow_mul_exp_lt {n : ℕ} (hn : 4 ≤ n) {c : ℝ} (hc : 0 < c) :
    (1 / 3 : ℝ) ^ ((n : ℝ) * Real.log (n : ℝ) + 2 * c * (n : ℝ)) *
        Real.exp ((n : ℝ) * Real.log (n : ℝ)) < Real.exp (-4 * c) := by
  have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have he_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hinv3_lt : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]; exact he_lt3
  calc _ = (Real.exp 1 / 3) ^ ((n : ℝ) * Real.log (n : ℝ)) * (1 / 3 : ℝ) ^ (2 * c * (n : ℝ)) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 3),
            ← Real.exp_one_rpow ((n : ℝ) * Real.log (n : ℝ)), mul_right_comm,
            ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 3) (Real.exp_pos 1).le]
          congr 2; ring
    _ < 1 * (1 / 3 : ℝ) ^ (2 * c * (n : ℝ)) :=
        mul_lt_mul_of_pos_right (Real.rpow_lt_one (by positivity) (by linarith) (by positivity))
          (Real.rpow_pos_of_pos (by norm_num) _)
    _ = (1 / 3 : ℝ) ^ (2 * c * (n : ℝ)) := one_mul _
    _ < (Real.exp (-1)) ^ (2 * c * (n : ℝ)) :=
        Real.rpow_lt_rpow (by norm_num) hinv3_lt (by positivity)
    _ = Real.exp (-2 * c * (n : ℝ)) := by rw [← Real.exp_mul]; congr 1; ring
    _ < Real.exp (-4 * c) := Real.exp_lt_exp.mpr (by nlinarith)

/-- Section 3.4 $A_1$ decay bound (unfloored exponent):
$(1 / 3)^{n \log n + 2cn} n! < e^{-4c}$ for $n \ge 4$ and $c > 0$. -/
theorem innerZone_bound_le_exp_real {n : ℕ} (hn : 4 ≤ n) {c : ℝ} (hc : 0 < c) :
    (1 / 3 : ℝ) ^ ((n : ℝ) * Real.log (n : ℝ) + 2 * c * (n : ℝ)) * (n ! : ℝ) <
      Real.exp (-4 * c) :=
  (mul_le_mul_of_nonneg_left (factorial_le_exp_mul_log (by omega))
    (Real.rpow_nonneg (by norm_num) _)).trans_lt (innerZone_rpow_mul_exp_lt hn hc)

private lemma nine_mul_factorial_le_pow {n : ℕ} (hn : 5 ≤ n) : 9 * n ! ≤ n ^ n := by
  refine Nat.le_induction (by decide : 9 * (5 : ℕ)! ≤ 5 ^ 5) (fun m _ ih ↦ ?_) n hn
  rw [Nat.factorial_succ, pow_succ']
  exact (show 9 * ((m + 1) * m !) = (m + 1) * (9 * m !) by ring).trans_le
    (Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (Nat.le_succ m) m)))

/-- Section 3.4 $A_1$ decay bound at `cutoffStep`:
$(1 / 3)^{2 \lfloor \frac{1}{2} n \log n + c n \rfloor} n! < e^{-4c}$ for $n \ge 10$, $c > 0$. -/
theorem innerZone_bound_le_exp_cutoffStep {n : ℕ} (hn : 10 ≤ n) {c : ℝ} (hc : 0 < c) :
    (1 / 3 : ℝ) ^ (2 * cutoffStep n c) * (n ! : ℝ) < Real.exp (-4 * c) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow_lt : (1 / 3 : ℝ) ^ (2 * cutoffStep n c) <
      (1 / 3 : ℝ) ^ ((n : ℝ) * Real.log (n : ℝ) + 2 * c * (n : ℝ)) * 9 := by
    have h1 := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 1)
      (by have := lt_cutoffStep_add_one n c; push_cast; linarith :
        (n : ℝ) * Real.log (n : ℝ) + 2 * c * (n : ℝ) - 2 < ((2 * cutoffStep n c : ℕ) : ℝ))
    rw [Real.rpow_natCast, Real.rpow_sub (by norm_num : (0 : ℝ) < 1 / 3),
      show (1 / 3 : ℝ) ^ (2 : ℝ) = 1 / 9 by norm_num] at h1
    linarith
  have h9fact : 9 * (n ! : ℝ) ≤ Real.exp ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hn_pos]
    exact_mod_cast nine_mul_factorial_le_pow (by omega)
  calc (1 / 3 : ℝ) ^ (2 * cutoffStep n c) * (n ! : ℝ)
      < (1 / 3 : ℝ) ^ ((n : ℝ) * Real.log (n : ℝ) + 2 * c * (n : ℝ)) * (9 * (n ! : ℝ)) := by
        linarith [mul_lt_mul_of_pos_right hrpow_lt (Nat.cast_pos.mpr (Nat.factorial_pos n))]
    _ ≤ (1 / 3 : ℝ) ^ ((n : ℝ) * Real.log (n : ℝ) + 2 * c * (n : ℝ)) *
          Real.exp ((n : ℝ) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left h9fact (Real.rpow_nonneg (by norm_num) _)
    _ < Real.exp (-4 * c) := innerZone_rpow_mul_exp_lt (by omega) hc

/-- Section 3.4 Hardy–Ramanujan asymptotic formula:
$p(n) \sim \frac{1}{4 n \sqrt{3}} \exp(\pi \sqrt{2 n / 3})$ as $n \to \infty$. -/
theorem card_partition_isEquivalent_hardyRamanujan :
    (fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : ℝ)) ~[atTop]
      (fun n : ℕ ↦
        (1 / (4 * (n : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3))) :=
  PaperLib.Nat.Partition.isEquivalent_card_partition_hardyRamanujan

/-- Quantitative Diaconis–Shahshahani cutoff upper bound for all $n \ge 2$ and $c \in \mathbb{R}$
at the floored step count $k = \lfloor \frac{1}{2} n \log n + c n \rfloor$. -/
theorem diaconis_shahshahani_cutoff_upper_bound_ge_two :
    ∃ a : ℝ, 0 < a ∧ ∀ (c : ℝ) (n : ℕ) (hn : 2 ≤ n),
      have : NeZero n := ⟨by omega⟩
      ProbabilityTheory.tvDistVec
        (TauCeti.groupConvPow (TauCeti.randomTranspositionDist n) (cutoffStep n c))
        (TauCeti.uniformProb (Equiv.Perm (Fin n))) ≤ a * Real.exp (-2 * c) := by
  obtain ⟨a₀, ha₀, hDS⟩ := TauCeti.diaconis_shahshahani_upper_bound_randomTranspositions
  refine ⟨max (a₀ * Real.exp 1) (Real.exp 1),
    lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _), fun c n hn ↦ ?_⟩
  intro
  by_cases hc : c ≤ 1 / 2
  · exact (ProbabilityTheory.tvDistVec_le_one
        (TauCeti.isProbDist_groupConvPow (TauCeti.isProbDist_randomTranspositionDist n) _)
        TauCeti.isProbDist_uniformProb).trans
      ((by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith) :
        1 ≤ Real.exp 1 * Real.exp (-2 * c)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
  · push Not at hc
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hc' : 0 < c - 1 / (n : ℝ) := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hn_ge2]
    have hk_le : ((n : ℝ) * Real.log (n : ℝ)) / 2 + (c - 1 / (n : ℝ)) * (n : ℝ) ≤
        (cutoffStep n c : ℝ) := by
      have hcn : (c - 1 / (n : ℝ)) * (n : ℝ) = c * (n : ℝ) - 1 := by field_simp [hn_pos.ne']
      linarith [lt_cutoffStep_add_one n c]
    refine (hDS n hn (c - 1 / (n : ℝ)) hc' (cutoffStep n c) hk_le).trans ?_
    rw [show Real.exp (-2 * (c - 1 / (n : ℝ))) = Real.exp (2 / (n : ℝ)) * Real.exp (-2 * c) by
        rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ((div_le_one hn_pos).mpr hn_ge2)) ha₀.le).trans (le_max_left _ _))
      (Real.exp_pos _).le

/-- **Theorem 1** (Section 1; Diaconis and Shahshahani, 1981): there exists
$a > 0$ such that for every $c \in \mathbb{R}$ and $n \ge 10$, with
$k = \lfloor \frac{1}{2} n \log n + c n \rfloor$,
$\|P^{*k} - U\|_{\mathrm{TV}} \le a e^{-2c}$. -/
theorem diaconis_shahshahani_cutoff_upper_bound :
    ∃ a : ℝ, 0 < a ∧ ∀ (c : ℝ) (n : ℕ) (hn : 10 ≤ n),
      have : NeZero n := ⟨by omega⟩
      ProbabilityTheory.tvDistVec
        (TauCeti.groupConvPow (TauCeti.randomTranspositionDist n) (cutoffStep n c))
        (TauCeti.uniformProb (Equiv.Perm (Fin n))) ≤ a * Real.exp (-2 * c) := by
  obtain ⟨a, ha, hbound⟩ := diaconis_shahshahani_cutoff_upper_bound_ge_two
  exact ⟨a, ha, fun c n hn ↦ hbound c n (by omega)⟩

/-- **Theorem 1** (Section 1) stated with an explicit integer-floor hypothesis
$(k : \mathbb{Z}) = \lfloor \frac{1}{2} n \log n + c n \rfloor$ for
$0 \le \frac{1}{2} n \log n + c n$. -/
theorem diaconis_shahshahani_cutoff_upper_bound_intFloor :
    ∃ a : ℝ, 0 < a ∧ ∀ (c : ℝ) (n : ℕ) (hn : 10 ≤ n) (k : ℕ),
      0 ≤ (n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ) →
      (k : ℤ) = ⌊(n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ)⌋ →
      have : NeZero n := ⟨by omega⟩
      ProbabilityTheory.tvDistVec
        (TauCeti.groupConvPow (TauCeti.randomTranspositionDist n) k)
        (TauCeti.uniformProb (Equiv.Perm (Fin n))) ≤ a * Real.exp (-2 * c) := by
  obtain ⟨a, ha, hbound⟩ := diaconis_shahshahani_cutoff_upper_bound
  refine ⟨a, ha, fun c n hn k hk0 hk ↦ ?_⟩
  have hkeq : k = cutoffStep n c := by
    rw [cutoffStep_def]
    exact Int.ofNat.inj (hk.trans (Int.natCast_floor_eq_floor hk0).symm)
  rw [hkeq]
  exact hbound c n hn

end Papers.arxiv_2112_04655
