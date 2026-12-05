module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takao Komatsu, Yuan Zhang, "Weighted
   Sylvester sums on the Frobenius set in more variables", arXiv:2101.04298v3,
   https://arxiv.org/abs/2101.04298, DOI: https://doi.org/10.2206/kyushujm.76.163. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_04298.BernoulliPowerSums
public import Papers.arxiv_2101_04298.WeightedSums
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.NumberTheory.Bernoulli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Numerical Examples and Supplementary Worked Examples

This module formalizes and verifies all concrete numerical examples in Sections 2.1 and 3.1
of Takao Komatsu and Yuan Zhang, *Weighted Sylvester sums on the Frobenius set in more variables*
(`arXiv:2101.04298v3`), under standard Lean axioms, together with supplementary worked examples
(`(3, 8)` from an earlier preprint revision `v1`, and three-variable examples `(6, 9, 10)` and
`(5, 15, 6)`).

## Main declarations

- **Section 2.1, Example 1 (`(5, 17, 19, 23)`, `μ = 2`)**:
  `Papers.«arxiv-2101.04298».numericalGaps_5_17_19_23`,
  `Papers.«arxiv-2101.04298».aperyMin_5_17_19_23`,
  `Papers.«arxiv-2101.04298».example_5_17_19_23_neg_one`,
  `Papers.«arxiv-2101.04298».example_5_17_19_23_two`,
  `Papers.«arxiv-2101.04298».example_5_17_19_23_omega`.
- **Section 2.1, Example 2 (`(3, 11, 17)`, `μ = 1`)**:
  `Papers.«arxiv-2101.04298».numericalGaps_3_11_17`,
  `Papers.«arxiv-2101.04298».aperyMin_3_11_17`,
  `Papers.«arxiv-2101.04298».example_3_11_17_neg_two`.
- **Section 3.1, Example (`(3, 11, 17)`, `1 ≤ μ ≤ 5`)**:
  `Papers.«arxiv-2101.04298».example_3_11_17_powerSums`.
- **Supplementary worked example (`(3, 8)`, `μ = 1`, from `v1`)**:
  `Papers.«arxiv-2101.04298».numericalGaps_3_8`,
  `Papers.«arxiv-2101.04298».erratum_zeta8_candidate_pow_ne_one`,
  `Papers.«arxiv-2101.04298».example_3_8_zeta8_repaired`,
  `Papers.«arxiv-2101.04298».erratum_3_8_zeta8_ne_paper`.
- **Supplementary three-variable examples (`(6, 9, 10)` and `(5, 15, 6)`, `μ = 1`)**:
  `Papers.«arxiv-2101.04298».numericalGaps_6_9_10`,
  `Papers.«arxiv-2101.04298».aperyMin_6_9_10`,
  `Papers.«arxiv-2101.04298».example_6_9_10_two`,
  `Papers.«arxiv-2101.04298».example_6_9_10_neg_inv_sqrt5`,
  `Papers.«arxiv-2101.04298».numericalGaps_5_15_6`,
  `Papers.«arxiv-2101.04298».aperyMin_5_15_6`,
  `Papers.«arxiv-2101.04298».example_5_15_6_neg_one`.

## Source correspondence

Source file: `main.tex` (`arXiv:2101.04298v3`).

- Section 2.1, Example 1 (`(5, 17, 19, 23)`): `numericalGaps_5_17_19_23`,
  `aperyMin_5_17_19_23`, `example_5_17_19_23_neg_one`, `example_5_17_19_23_two`,
  `example_5_17_19_23_omega`.
- Section 2.1, Example 2 (`(3, 11, 17)`): `numericalGaps_3_11_17`,
  `aperyMin_3_11_17`, `example_3_11_17_neg_two`.
- Section 3.1, Example (`(3, 11, 17)`): `example_3_11_17_powerSums`.
- Supplementary worked examples (not present in `arXiv:2101.04298v3`):
  `(3, 8)` (`numericalGaps_3_8`, `erratum_zeta8_candidate_pow_ne_one`,
  `example_3_8_zeta8_repaired`, `erratum_3_8_zeta8_ne_paper`) and three-variable examples
  `(6, 9, 10)` and `(5, 15, 6)` (`numericalGaps_6_9_10`, `aperyMin_6_9_10`,
  `example_6_9_10_two`, `example_6_9_10_neg_inv_sqrt5`, `numericalGaps_5_15_6`,
  `aperyMin_5_15_6`, `example_5_15_6_neg_one`).
-/

@[expose] public section

namespace Papers.arxiv_2101_04298

section Section2_1_Example1

private lemma closure_range_5_17_19_23 :
    AddSubmonoid.closure (Set.range ![5, 17, 19, 23]) =
      AddSubmonoid.closure ({5, 17, 19, 23} : Set ℕ) := by
  congr 1
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  omega

private lemma mem_closure_5_17_19_23_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({5, 17, 19, 23} : Set ℕ) ↔
      n % 5 = 0 ∨ (n % 5 = 1 ∧ 36 ≤ n) ∨ (n % 5 = 2 ∧ 17 ≤ n) ∨
        (n % 5 = 3 ∧ 23 ≤ n) ∨ (n % 5 = 4 ∧ 19 ≤ n) := by
  let S := AddSubmonoid.closure ({5, 17, 19, 23} : Set ℕ)
  constructor
  · intro hn
    induction hn using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl | rfl <;> decide
    | zero => left; decide
    | add x y _ _ ihx ihy => omega
  · intro h
    have h5 : 5 ∈ S := AddSubmonoid.subset_closure (by simp)
    have h17 : 17 ∈ S := AddSubmonoid.subset_closure (by simp)
    have h19 : 19 ∈ S := AddSubmonoid.subset_closure (by simp)
    have h23 : 23 ∈ S := AddSubmonoid.subset_closure (by simp)
    have h36 : 36 ∈ S := S.add_mem h17 h19
    induction n using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · exact S.zero_mem
      · rcases h with h0 | ⟨h1, hge⟩ | ⟨h2, hge⟩ | ⟨h3, hge⟩ | ⟨h4, hge⟩
        · have hm5 : 5 ≤ m := by omega
          have hsub : m - 5 ∈ S := ih (m - 5) (by omega) (by left; omega)
          simpa [Nat.sub_add_cancel hm5] using S.add_mem hsub h5
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · exact h36
          · have hm5 : 5 ≤ m := by omega
            have hsub : m - 5 ∈ S := ih (m - 5) (by omega) (by right; left; omega)
            simpa [Nat.sub_add_cancel hm5] using S.add_mem hsub h5
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · exact h17
          · have hm5 : 5 ≤ m := by omega
            have hsub : m - 5 ∈ S := ih (m - 5) (by omega) (by right; right; left; omega)
            simpa [Nat.sub_add_cancel hm5] using S.add_mem hsub h5
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · exact h23
          · have hm5 : 5 ≤ m := by omega
            have hsub : m - 5 ∈ S := ih (m - 5) (by omega) (by right; right; right; left; omega)
            simpa [Nat.sub_add_cancel hm5] using S.add_mem hsub h5
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · exact h19
          · have hm5 : 5 ≤ m := by omega
            have hsub : m - 5 ∈ S :=
              ih (m - 5) (by omega) (by right; right; right; right; omega)
            simpa [Nat.sub_add_cancel hm5] using S.add_mem hsub h5

private lemma gcd_range_5_17_19_23 : Nat.setGcd (Set.range ![5, 17, 19, 23]) = 1 := by
  have h5 : Nat.setGcd (Set.range ![5, 17, 19, 23]) ∣ 5 :=
    Nat.setGcd_dvd_of_mem ⟨0, rfl⟩
  have h17 : Nat.setGcd (Set.range ![5, 17, 19, 23]) ∣ 17 :=
    Nat.setGcd_dvd_of_mem ⟨1, rfl⟩
  exact Nat.dvd_one.mp (Nat.dvd_gcd h5 h17)

/-- The additive submonoid generated by `{5, 17, 19, 23}` is a numerical semigroup. -/
theorem isNumericalSemigroup_5_17_19_23 :
    (AddSubmonoid.closure ({5, 17, 19, 23} : Set ℕ)).IsNumericalSemigroup := by
  rw [← closure_range_5_17_19_23]
  exact isNumericalSemigroup_closure_range gcd_range_5_17_19_23

/-- Exact set of positive nonrepresentable integers `NR(5, 17, 19, 23)`. -/
theorem numericalGaps_5_17_19_23 :
    (AddSubmonoid.closure ({5, 17, 19, 23} : Set ℕ)).numericalGaps =
      {1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 21, 26, 31} := by
  ext n
  rw [AddSubmonoid.mem_numericalGaps, mem_closure_5_17_19_23_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

private lemma toFinset_numericalGaps_5_17_19_23 :
    isNumericalSemigroup_5_17_19_23.finite_numericalGaps.toFinset =
      {1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 21, 26, 31} := by
  ext n
  simp only [Set.Finite.mem_toFinset, numericalGaps_5_17_19_23, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]

/-- Exact nonzero Apéry residue minima modulo `5` for the numerical semigroup `⟨5, 17, 19, 23⟩`:
`m_1 = 36`, `m_2 = 17`, `m_3 = 23`, and `m_4 = 19`. -/
theorem aperyMin_5_17_19_23 :
    (AddSubmonoid.closure ({5, 17, 19, 23} : Set ℕ)).aperyMin 5 1 = 36 ∧
      (AddSubmonoid.closure ({5, 17, 19, 23} : Set ℕ)).aperyMin 5 2 = 17 ∧
      (AddSubmonoid.closure ({5, 17, 19, 23} : Set ℕ)).aperyMin 5 3 = 23 ∧
      (AddSubmonoid.closure ({5, 17, 19, 23} : Set ℕ)).aperyMin 5 4 = 19 := by
  have hS := isNumericalSemigroup_5_17_19_23
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (AddSubmonoid.aperyMin_eq_iff hS (by decide) 1 36).mpr ⟨⟨?_, by decide⟩, ?_⟩
    · rw [mem_closure_5_17_19_23_iff]; omega
    · rintro s ⟨hs, hsmod⟩
      rw [mem_closure_5_17_19_23_iff] at hs
      have : s % 5 = 1 := hsmod
      omega
  · refine (AddSubmonoid.aperyMin_eq_iff hS (by decide) 2 17).mpr ⟨⟨?_, by decide⟩, ?_⟩
    · exact AddSubmonoid.subset_closure (by simp)
    · rintro s ⟨hs, hsmod⟩
      rw [mem_closure_5_17_19_23_iff] at hs
      have : s % 5 = 2 := hsmod
      omega
  · refine (AddSubmonoid.aperyMin_eq_iff hS (by decide) 3 23).mpr ⟨⟨?_, by decide⟩, ?_⟩
    · exact AddSubmonoid.subset_closure (by simp)
    · rintro s ⟨hs, hsmod⟩
      rw [mem_closure_5_17_19_23_iff] at hs
      have : s % 5 = 3 := hsmod
      omega
  · refine (AddSubmonoid.aperyMin_eq_iff hS (by decide) 4 19).mpr ⟨⟨?_, by decide⟩, ?_⟩
    · exact AddSubmonoid.subset_closure (by simp)
    · rintro s ⟨hs, hsmod⟩
      rw [mem_closure_5_17_19_23_iff] at hs
      have : s % 5 = 4 := hsmod
      omega

/-- Weighted quadratic Sylvester sum `s_2^{(-1)}(5, 17, 19, 23) = -116`, verified via the
quadratic weighted-sum formula. -/
theorem example_5_17_19_23_neg_one :
    (AddSubmonoid.closure ({5, 17, 19, 23} : Set ℕ)).gapWeightedPowerSum 2 (-1 : ℚ) = -116 := by
  let v : Fin 4 → ℕ := ![5, 17, 19, 23]
  have ha : ∀ j : Fin 4, 0 < v j := fun j ↦ by fin_cases j <;> decide
  have hv0 : v 0 = 5 := rfl
  rw [← closure_range_5_17_19_23]
  rw [th_h2 (K := ℚ) ha gcd_range_5_17_19_23 (by norm_num) (by rw [hv0]; norm_num)]
  rw [hv0, closure_range_5_17_19_23]
  have hm0 : (AddSubmonoid.closure ({5, 17, 19, 23} : Set ℕ)).aperyMin 5 0 = 0 :=
    AddSubmonoid.aperyMin_zero_right _ 5
  rcases aperyMin_5_17_19_23 with ⟨hm1, hm2, hm3, hm4⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hm0, hm1, hm2, hm3, hm4]
  norm_num

/-- Direct gap-sum cross-check for `s_2^{(-1)}(5, 17, 19, 23) = -116`. -/
example :
    (AddSubmonoid.closure ({5, 17, 19, 23} : Set ℕ)).gapWeightedPowerSum 2 (-1 : ℚ) = -116 := by
  rw [AddSubmonoid.gapWeightedPowerSum_eq_sum isNumericalSemigroup_5_17_19_23,
    toFinset_numericalGaps_5_17_19_23]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  norm_num

/-- Weighted quadratic Sylvester sum `s_2^{(2)}(5, 17, 19, 23) = 2110129433818`, verified via
the direct gap sum. -/
theorem example_5_17_19_23_two :
    (AddSubmonoid.closure ({5, 17, 19, 23} : Set ℕ)).gapWeightedPowerSum 2 (2 : ℚ) =
      2110129433818 := by
  rw [AddSubmonoid.gapWeightedPowerSum_eq_sum isNumericalSemigroup_5_17_19_23,
    toFinset_numericalGaps_5_17_19_23]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  norm_num

/-- Quadratic weighted-sum formula cross-check for `s_2^{(2)}(5, 17, 19, 23) = 2110129433818`. -/
example :
    (AddSubmonoid.closure ({5, 17, 19, 23} : Set ℕ)).gapWeightedPowerSum 2 (2 : ℚ) =
      2110129433818 := by
  let v : Fin 4 → ℕ := ![5, 17, 19, 23]
  have ha : ∀ j : Fin 4, 0 < v j := fun j ↦ by fin_cases j <;> decide
  have hv0 : v 0 = 5 := rfl
  rw [← closure_range_5_17_19_23]
  rw [th_h2 (K := ℚ) ha gcd_range_5_17_19_23 (by norm_num) (by rw [hv0]; norm_num)]
  rw [hv0, closure_range_5_17_19_23]
  have hm0 : (AddSubmonoid.closure ({5, 17, 19, 23} : Set ℕ)).aperyMin 5 0 = 0 :=
    AddSubmonoid.aperyMin_zero_right _ 5
  rcases aperyMin_5_17_19_23 with ⟨hm1, hm2, hm3, hm4⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hm0, hm1, hm2, hm3, hm4]
  norm_num

private lemma omega_sq_eq :
    ((-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2) ^ 2 =
      -1 - (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2 := by
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  ring_nf
  rw [hs3, Complex.I_sq]
  ring

private lemma omega_cube_eq_one :
    ((-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2) ^ 3 = 1 := by
  set ω : ℂ := (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2
  have h2 : ω ^ 2 = -1 - ω := omega_sq_eq
  calc
    ω ^ 3 = ω * ω ^ 2 := by ring
    _ = ω * (-1 - ω) := by rw [h2]
    _ = -ω - ω ^ 2 := by ring
    _ = -ω - (-1 - ω) := by rw [h2]
    _ = 1 := by ring

private lemma omega_pow_mod_three (n : ℕ) :
    ((-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2) ^ n =
      ((-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2) ^ (n % 3) := by
  have hdiv : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
  conv_lhs => rw [← hdiv, pow_add, pow_mul, omega_cube_eq_one, one_pow, one_mul]

/-- Weighted quadratic Sylvester sum `s_2^{(ω)}(5, 17, 19, 23) = (-443 + 391 √3 i) / 2` for
the primitive cube root of unity `ω = (-1 + √3 i) / 2`. -/
theorem example_5_17_19_23_omega :
    let ω : ℂ := (-1 + Real.sqrt 3 * Complex.I) / 2
    (AddSubmonoid.closure ({5, 17, 19, 23} : Set ℕ)).gapWeightedPowerSum 2 ω =
      (-443 + 391 * Real.sqrt 3 * Complex.I) / 2 := by
  dsimp only
  rw [AddSubmonoid.gapWeightedPowerSum_eq_sum isNumericalSemigroup_5_17_19_23,
    toFinset_numericalGaps_5_17_19_23]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, pow_one]
  rw [omega_pow_mod_three 2, omega_pow_mod_three 3, omega_pow_mod_three 4,
    omega_pow_mod_three 6, omega_pow_mod_three 7, omega_pow_mod_three 8,
    omega_pow_mod_three 9, omega_pow_mod_three 11, omega_pow_mod_three 12,
    omega_pow_mod_three 13, omega_pow_mod_three 14, omega_pow_mod_three 16,
    omega_pow_mod_three 18, omega_pow_mod_three 21, omega_pow_mod_three 26,
    omega_pow_mod_three 31]
  norm_num [omega_sq_eq]
  ring

private lemma th_h2_omega_alg (ω : ℂ) (hω2 : ω ^ 2 = -1 - ω) (hω3 : ω ^ 3 = 1)
    (hω1 : ω - 1 ≠ 0) (hω5 : (-1 - ω - 1 : ℂ) ≠ 0) :
    (-1 - ω - 1)⁻¹ * (1296 + 289 * (-1 - ω) + 529 * (-1 - ω) + 361 * ω) -
        10 * (-1 - ω) / (-1 - ω - 1) ^ 2 *
          (36 + 17 * (-1 - ω) + 23 * (-1 - ω) + 19 * ω) +
        25 * (-1 - ω) * (-1 - ω + 1) / (-1 - ω - 1) ^ 3 *
          (2 + (-1 - ω) + (-1 - ω) + ω) -
        ω * (ω + 1) / (ω - 1) ^ 3 =
      (-443 + 391 * (2 * ω + 1)) / 2 := by
  have hω4 : ω ^ 4 = ω := by
    calc
      ω ^ 4 = ω ^ 3 * ω := by ring
      _ = ω := by rw [hω3, one_mul]
  have hω5' : ω ^ 5 = -1 - ω := by
    calc
      ω ^ 5 = ω ^ 3 * ω ^ 2 := by ring
      _ = -1 - ω := by rw [hω3, one_mul, hω2]
  have hω6 : ω ^ 6 = 1 := by
    calc
      ω ^ 6 = (ω ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hω3, one_pow]
  have hω7 : ω ^ 7 = ω := by
    calc
      ω ^ 7 = ω ^ 6 * ω := by ring
      _ = ω := by rw [hω6, one_mul]
  field_simp [hω5, hω1]
  ring_nf
  rw [hω7, hω6, hω5', hω4, hω3, hω2]
  ring

/-- Quadratic weighted-sum formula cross-check for `s_2^{(ω)}(5, 17, 19, 23)`. -/
example :
    let ω : ℂ := (-1 + Real.sqrt 3 * Complex.I) / 2
    (AddSubmonoid.closure ({5, 17, 19, 23} : Set ℕ)).gapWeightedPowerSum 2 ω =
      (-443 + 391 * Real.sqrt 3 * Complex.I) / 2 := by
  dsimp only
  set ω : ℂ := (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2
  let v : Fin 4 → ℕ := ![5, 17, 19, 23]
  have ha : ∀ j : Fin 4, 0 < v j := fun j ↦ by fin_cases j <;> decide
  have hv0 : v 0 = 5 := rfl
  have hω3 : ω ^ 3 = 1 := omega_cube_eq_one
  have hω2 : ω ^ 2 = -1 - ω := omega_sq_eq
  have hω0 : ω ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hω3
    norm_num at hω3
  have hω1 : ω - 1 ≠ 0 := by
    intro h1
    have hω_eq : ω = 1 := sub_eq_zero.mp h1
    rw [hω_eq] at hω2
    norm_num at hω2
  have hω5 : ω ^ 5 ≠ 1 := by
    intro h5
    have hpow5 : ω ^ 5 = -1 - ω := by
      calc
        ω ^ 5 = ω ^ 3 * ω ^ 2 := by ring
        _ = -1 - ω := by rw [hω3, one_mul, hω2]
    rw [hpow5] at h5
    have hω_eq : ω = -2 := by linear_combination -h5
    rw [hω_eq] at hω3
    norm_num at hω3
  have hω5_sub : ω ^ 5 - 1 ≠ 0 := sub_ne_zero.mpr hω5
  rw [← closure_range_5_17_19_23]
  rw [th_h2 (K := ℂ) ha gcd_range_5_17_19_23 hω0 (by rw [hv0]; exact hω5)]
  rw [hv0, closure_range_5_17_19_23]
  have hm0 : (AddSubmonoid.closure ({5, 17, 19, 23} : Set ℕ)).aperyMin 5 0 = 0 :=
    AddSubmonoid.aperyMin_zero_right _ 5
  rcases aperyMin_5_17_19_23 with ⟨hm1, hm2, hm3, hm4⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hm0, hm1, hm2, hm3, hm4]
  have h36 : ω ^ 36 = 1 := by dsimp [ω]; rw [omega_pow_mod_three]; norm_num
  have h17 : ω ^ 17 = -1 - ω := by dsimp [ω]; rw [omega_pow_mod_three]; norm_num [omega_sq_eq]
  have h23 : ω ^ 23 = -1 - ω := by dsimp [ω]; rw [omega_pow_mod_three]; norm_num [omega_sq_eq]
  have h19 : ω ^ 19 = ω := by dsimp [ω]; rw [omega_pow_mod_three]; norm_num
  have h5 : ω ^ 5 = -1 - ω := by dsimp [ω]; rw [omega_pow_mod_three]; norm_num [omega_sq_eq]
  have hω5_sub' : (-1 - ω - 1 : ℂ) ≠ 0 := by
    rw [← h5]
    exact hω5_sub
  rw [h36, h17, h23, h19, h5]
  norm_num
  have hsqrt3_I : (Real.sqrt 3 : ℂ) * Complex.I = 2 * ω + 1 := by
    dsimp [ω]
    ring
  rw [show 391 * (Real.sqrt 3 : ℂ) * Complex.I = 391 * ((Real.sqrt 3 : ℂ) * Complex.I) by ring,
    hsqrt3_I]
  exact th_h2_omega_alg ω hω2 hω3 hω1 hω5_sub'

end Section2_1_Example1

section Section2_1_Example2

private lemma closure_range_3_11_17 :
    AddSubmonoid.closure (Set.range ![3, 11, 17]) =
      AddSubmonoid.closure ({3, 11, 17} : Set ℕ) := by
  congr 1
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  omega

private lemma mem_closure_3_11_17_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({3, 11, 17} : Set ℕ) ↔
      n % 3 = 0 ∨ (n % 3 = 1 ∧ 22 ≤ n) ∨ (n % 3 = 2 ∧ 11 ≤ n) := by
  let S := AddSubmonoid.closure ({3, 11, 17} : Set ℕ)
  constructor
  · intro hn
    induction hn using AddSubmonoid.closure_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl <;> decide
    | zero => left; decide
    | add x y _ _ ihx ihy => omega
  · intro h
    have h3 : 3 ∈ S := AddSubmonoid.subset_closure (by simp)
    have h11 : 11 ∈ S := AddSubmonoid.subset_closure (by simp)
    have h22 : 22 ∈ S := S.add_mem h11 h11
    induction n using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · exact S.zero_mem
      · rcases h with h0 | ⟨h1, hge⟩ | ⟨h2, hge⟩
        · have hm3 : 3 ≤ m := by omega
          have hsub : m - 3 ∈ S := ih (m - 3) (by omega) (by left; omega)
          simpa [Nat.sub_add_cancel hm3] using S.add_mem hsub h3
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · exact h22
          · have hm3 : 3 ≤ m := by omega
            have hsub : m - 3 ∈ S := ih (m - 3) (by omega) (by right; left; omega)
            simpa [Nat.sub_add_cancel hm3] using S.add_mem hsub h3
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · exact h11
          · have hm3 : 3 ≤ m := by omega
            have hsub : m - 3 ∈ S := ih (m - 3) (by omega) (by right; right; omega)
            simpa [Nat.sub_add_cancel hm3] using S.add_mem hsub h3

private lemma gcd_range_3_11_17 : Nat.setGcd (Set.range ![3, 11, 17]) = 1 := by
  have h3 : Nat.setGcd (Set.range ![3, 11, 17]) ∣ 3 := Nat.setGcd_dvd_of_mem ⟨0, rfl⟩
  have h11 : Nat.setGcd (Set.range ![3, 11, 17]) ∣ 11 := Nat.setGcd_dvd_of_mem ⟨1, rfl⟩
  exact Nat.dvd_one.mp (Nat.dvd_gcd h3 h11)

/-- The additive submonoid generated by `{3, 11, 17}` is a numerical semigroup. -/
theorem isNumericalSemigroup_3_11_17 :
    (AddSubmonoid.closure ({3, 11, 17} : Set ℕ)).IsNumericalSemigroup := by
  rw [← closure_range_3_11_17]
  exact isNumericalSemigroup_closure_range gcd_range_3_11_17

/-- Exact set of positive nonrepresentable integers `NR(3, 11, 17)`. -/
theorem numericalGaps_3_11_17 :
    (AddSubmonoid.closure ({3, 11, 17} : Set ℕ)).numericalGaps =
      {1, 2, 4, 5, 7, 8, 10, 13, 16, 19} := by
  ext n
  rw [AddSubmonoid.mem_numericalGaps, mem_closure_3_11_17_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

private lemma toFinset_numericalGaps_3_11_17 :
    isNumericalSemigroup_3_11_17.finite_numericalGaps.toFinset =
      {1, 2, 4, 5, 7, 8, 10, 13, 16, 19} := by
  ext n
  simp only [Set.Finite.mem_toFinset, numericalGaps_3_11_17, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]

/-- Exact nonzero Apéry residue minima modulo `3` for `⟨3, 11, 17⟩`: `m_1 = 22`, `m_2 = 11`. -/
theorem aperyMin_3_11_17 :
    (AddSubmonoid.closure ({3, 11, 17} : Set ℕ)).aperyMin 3 1 = 22 ∧
      (AddSubmonoid.closure ({3, 11, 17} : Set ℕ)).aperyMin 3 2 = 11 := by
  have hS := isNumericalSemigroup_3_11_17
  refine ⟨?_, ?_⟩
  · refine (AddSubmonoid.aperyMin_eq_iff hS (by decide) 1 22).mpr ⟨⟨?_, by decide⟩, ?_⟩
    · rw [mem_closure_3_11_17_iff]; omega
    · rintro s ⟨hs, hsmod⟩
      rw [mem_closure_3_11_17_iff] at hs
      have : s % 3 = 1 := hsmod
      omega
  · refine (AddSubmonoid.aperyMin_eq_iff hS (by decide) 2 11).mpr ⟨⟨?_, by decide⟩, ?_⟩
    · exact AddSubmonoid.subset_closure (by simp)
    · rintro s ⟨hs, hsmod⟩
      rw [mem_closure_3_11_17_iff] at hs
      have : s % 3 = 2 := hsmod
      omega

/-- Weighted linear Sylvester sum `s^{(-2)}(3, 11, 17) = -9008090`, verified via the linear
weighted-sum formula. -/
theorem example_3_11_17_neg_two :
    (AddSubmonoid.closure ({3, 11, 17} : Set ℕ)).gapWeightedPowerSum 1 (-2 : ℚ) = -9008090 := by
  let v : Fin 3 → ℕ := ![3, 11, 17]
  have ha : ∀ j : Fin 3, 0 < v j := fun j ↦ by fin_cases j <;> decide
  have hv0 : v 0 = 3 := rfl
  rw [← closure_range_3_11_17]
  rw [th1 (K := ℚ) ha gcd_range_3_11_17 (by norm_num) (by rw [hv0]; norm_num)]
  rw [hv0, closure_range_3_11_17]
  have hm0 : (AddSubmonoid.closure ({3, 11, 17} : Set ℕ)).aperyMin 3 0 = 0 :=
    AddSubmonoid.aperyMin_zero_right _ 3
  rcases aperyMin_3_11_17 with ⟨hm1, hm2⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hm0, hm1, hm2]
  norm_num

/-- Direct gap-sum cross-check for `s^{(-2)}(3, 11, 17) = -9008090`. -/
example :
    (AddSubmonoid.closure ({3, 11, 17} : Set ℕ)).gapWeightedPowerSum 1 (-2 : ℚ) = -9008090 := by
  rw [AddSubmonoid.gapWeightedPowerSum_eq_sum isNumericalSemigroup_3_11_17,
    toFinset_numericalGaps_3_11_17]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  norm_num

end Section2_1_Example2

section Section2_1_Example3_And_Erratum

private lemma mem_closure_3_8_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({3, 8} : Set ℕ) ↔
      n % 3 = 0 ∨ (n % 3 = 1 ∧ 16 ≤ n) ∨ (n % 3 = 2 ∧ 8 ≤ n) := by
  let S := AddSubmonoid.closure ({3, 8} : Set ℕ)
  constructor
  · intro hn
    induction hn using AddSubmonoid.closure_induction with
    | mem x hx => rcases hx with rfl | rfl <;> decide
    | zero => left; decide
    | add x y _ _ ihx ihy => omega
  · intro h
    have h3 : 3 ∈ S := AddSubmonoid.subset_closure (by simp)
    have h8 : 8 ∈ S := AddSubmonoid.subset_closure (by simp)
    have h16 : 16 ∈ S := S.add_mem h8 h8
    induction n using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · exact S.zero_mem
      · rcases h with h0 | ⟨h1, hge⟩ | ⟨h2, hge⟩
        · have hm3 : 3 ≤ m := by omega
          have hsub : m - 3 ∈ S := ih (m - 3) (by omega) (by left; omega)
          simpa [Nat.sub_add_cancel hm3] using S.add_mem hsub h3
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · exact h16
          · have hm3 : 3 ≤ m := by omega
            have hsub : m - 3 ∈ S := ih (m - 3) (by omega) (by right; left; omega)
            simpa [Nat.sub_add_cancel hm3] using S.add_mem hsub h3
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · exact h8
          · have hm3 : 3 ≤ m := by omega
            have hsub : m - 3 ∈ S := ih (m - 3) (by omega) (by right; right; omega)
            simpa [Nat.sub_add_cancel hm3] using S.add_mem hsub h3

/-- The additive submonoid generated by `{3, 8}` is a numerical semigroup. -/
theorem isNumericalSemigroup_3_8 :
    (AddSubmonoid.closure ({3, 8} : Set ℕ)).IsNumericalSemigroup :=
  (AddSubmonoid.isNumericalSemigroup_closure_pair_iff 3 8).mpr (by decide)

/-- Exact set of positive nonrepresentable integers `NR(3, 8)`. -/
theorem numericalGaps_3_8 :
    (AddSubmonoid.closure ({3, 8} : Set ℕ)).numericalGaps = {1, 2, 4, 5, 7, 10, 13} := by
  ext n
  rw [AddSubmonoid.mem_numericalGaps, mem_closure_3_8_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

private lemma toFinset_numericalGaps_3_8 :
    isNumericalSemigroup_3_8.finite_numericalGaps.toFinset = {1, 2, 4, 5, 7, 10, 13} := by
  ext n
  simp only [Set.Finite.mem_toFinset, numericalGaps_3_8, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]

/-- Exact eighth power of `(1 + i) / 2` in `ℂ`, equaling `1 / 16`. -/
theorem erratum_zeta8_candidate_pow_eq : ((1 + Complex.I) / 2 : ℂ) ^ 8 = 1 / 16 := by
  have hsq : ((1 + Complex.I) / 2 : ℂ) ^ 2 = Complex.I / 2 := by
    ring_nf
    rw [Complex.I_sq]
    ring
  have h8 : (8 : ℕ) = 2 * 4 := rfl
  rw [h8, pow_mul, hsq]
  ring_nf
  rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]
  norm_num

/-- Disproof of the condition `ζ^8 = 1` for the stated candidate `ζ = (1 + i) / 2`. -/
theorem erratum_zeta8_candidate_pow_ne_one : ((1 + Complex.I) / 2 : ℂ) ^ 8 ≠ 1 := by
  rw [erratum_zeta8_candidate_pow_eq]
  norm_num

private lemma sqrt2_sq_complex : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma sqrt2_ne_zero_complex : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'

private lemma zeta8_sq :
    ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) ^ 2 = Complex.I := by
  have hs2 := sqrt2_sq_complex
  have hs2_ne := sqrt2_ne_zero_complex
  field_simp [hs2_ne]
  rw [hs2]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Repaired evaluation of `s^{(ζ)}(3, 8)` at the primitive eighth root of unity
`ζ = (1 + i) / √2`, verifying `ζ^8 = 1` and `s^{(ζ)}(3, 8) = -(4 + 5 √2) + 12 (1 - √2) i` via the
two-variable `ζ^b = 1` formula. -/
theorem example_3_8_zeta8_repaired :
    let ζ : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)
    ζ ^ 8 = 1 ∧
      (AddSubmonoid.closure ({3, 8} : Set ℕ)).gapWeightedPowerSum 1 ζ =
        -(4 + 5 * (Real.sqrt 2 : ℂ)) + 12 * (1 - (Real.sqrt 2 : ℂ)) * Complex.I := by
  dsimp only
  set ζ : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)
  have hζ2 : ζ ^ 2 = Complex.I := zeta8_sq
  have hζ4 : ζ ^ 4 = -1 := by
    calc
      ζ ^ 4 = (ζ ^ 2) ^ 2 := by ring
      _ = Complex.I ^ 2 := by rw [hζ2]
      _ = -1 := Complex.I_sq
  have hζ8 : ζ ^ 8 = 1 := by
    calc
      ζ ^ 8 = (ζ ^ 4) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hζ4]
      _ = 1 := by norm_num
  have hζ0 : ζ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hζ8
    norm_num at hζ8
  have hζ1 : ζ ≠ 1 := by
    intro h1
    rw [h1, one_pow] at hζ2
    have him := congrArg Complex.im hζ2
    simp at him
  have hζ3 : ζ ^ 3 ≠ 1 := by
    intro h3
    have h6 : (ζ ^ 3) ^ 2 = 1 := by rw [h3, one_pow]
    have h6' : (ζ ^ 3) ^ 2 = -Complex.I := by
      calc
        (ζ ^ 3) ^ 2 = (ζ ^ 2) ^ 3 := by ring
        _ = Complex.I ^ 3 := by rw [hζ2]
        _ = Complex.I ^ 2 * Complex.I := by ring
        _ = -Complex.I := by rw [Complex.I_sq]; ring
    rw [h6'] at h6
    have him := congrArg Complex.im h6
    simp at him
  refine ⟨hζ8, ?_⟩
  rw [weightedSylvesterSum_pair_of_pow_eq_one (K := ℂ) (by decide) (by decide) (by decide)
    hζ0 hζ1 hζ3 hζ8]
  have hζ_sub1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ1
  have hζ_sub3 : ζ ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr hζ3
  have hs2 := sqrt2_sq_complex
  have hs2_ne := sqrt2_ne_zero_complex
  have hs2_eq : (Real.sqrt 2 : ℂ) = ζ - ζ ^ 3 := by
    symm
    calc
      ζ - ζ ^ 3 = ζ * (1 - ζ ^ 2) := by ring
      _ = ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) * (1 - Complex.I) := by rw [hζ2]
      _ = (1 - Complex.I ^ 2) / (Real.sqrt 2 : ℂ) := by ring
      _ = 2 / (Real.sqrt 2 : ℂ) := by rw [Complex.I_sq]; norm_num
      _ = (Real.sqrt 2 : ℂ) := by
        field_simp [hs2_ne]
        exact hs2.symm
  field_simp [hζ_sub1, hζ_sub3]
  rw [← hζ2, hs2_eq]
  have hζ5 : ζ ^ 5 = -ζ := by rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, hζ4]; ring
  have hζ6 : ζ ^ 6 = -ζ ^ 2 := by rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, hζ4]; ring
  have hζ7 : ζ ^ 7 = -ζ ^ 3 := by rw [show (7 : ℕ) = 4 + 3 by rfl, pow_add, hζ4]; ring
  have hζ9 : ζ ^ 9 = ζ := by rw [show (9 : ℕ) = 8 + 1 by rfl, pow_add, hζ8]; ring
  have hζ10 : ζ ^ 10 = ζ ^ 2 := by rw [show (10 : ℕ) = 8 + 2 by rfl, pow_add, hζ8]; ring
  have hζ11 : ζ ^ 11 = ζ ^ 3 := by rw [show (11 : ℕ) = 8 + 3 by rfl, pow_add, hζ8]; ring
  have hζ12 : ζ ^ 12 = -1 := by rw [show (12 : ℕ) = 8 + 4 by rfl, pow_add, hζ8, hζ4]; ring
  have hζ13 : ζ ^ 13 = -ζ := by rw [show (13 : ℕ) = 8 + 5 by rfl, pow_add, hζ8, hζ5]; ring
  ring_nf
  rw [hζ13, hζ12, hζ11, hζ10, hζ9, hζ8, hζ7, hζ6, hζ5, hζ4]
  ring

/-- Direct gap-sum cross-check for `s^{(ζ)}(3, 8) = -(4 + 5 √2) + 12 (1 - √2) i`. -/
example :
    let ζ : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)
    (AddSubmonoid.closure ({3, 8} : Set ℕ)).gapWeightedPowerSum 1 ζ =
      -(4 + 5 * (Real.sqrt 2 : ℂ)) + 12 * (1 - (Real.sqrt 2 : ℂ)) * Complex.I := by
  dsimp only
  set ζ : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)
  have hs2 := sqrt2_sq_complex
  have hs2_ne := sqrt2_ne_zero_complex
  have hζ2 : ζ ^ 2 = Complex.I := zeta8_sq
  have hζ4 : ζ ^ 4 = -1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hζ2, Complex.I_sq]
  have hζ8 : ζ ^ 8 = 1 := by rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, hζ4]; norm_num
  have hζ5 : ζ ^ 5 = -ζ := by rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, hζ4]; ring
  have hζ7 : ζ ^ 7 = -ζ * Complex.I := by
    rw [show (7 : ℕ) = 4 + 2 + 1 by rfl, pow_add, pow_add, hζ4, hζ2]; ring
  have hζ10 : ζ ^ 10 = Complex.I := by
    rw [show (10 : ℕ) = 8 + 2 by rfl, pow_add, hζ8, hζ2, one_mul]
  have hζ13 : ζ ^ 13 = -ζ := by
    rw [show (13 : ℕ) = 8 + 5 by rfl, pow_add, hζ8, hζ5, one_mul]
  rw [AddSubmonoid.gapWeightedPowerSum_eq_sum isNumericalSemigroup_3_8, toFinset_numericalGaps_3_8]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, pow_one]
  rw [hζ2, hζ4, hζ5, hζ7, hζ10, hζ13]
  dsimp [ζ]
  field_simp [hs2_ne]
  ring_nf
  rw [hs2, Complex.I_sq]
  ring

/-- Disproof of the stated sign in `s^{(ζ)}(3, 8)`: even at the true eighth root of unity
`ζ = (1 + i) / √2`, the weighted sum differs from `-(4 + 5 √2) + 12 (1 + √2) i`. -/
theorem erratum_3_8_zeta8_ne_paper :
    let ζ : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)
    (AddSubmonoid.closure ({3, 8} : Set ℕ)).gapWeightedPowerSum 1 ζ ≠
      -(4 + 5 * (Real.sqrt 2 : ℂ)) + 12 * (1 + (Real.sqrt 2 : ℂ)) * Complex.I := by
  dsimp only
  intro h
  rw [example_3_8_zeta8_repaired.2] at h
  have h0 : ((24 * Real.sqrt 2 : ℝ) : ℂ) * Complex.I = 0 := by
    push_cast
    linear_combination -h
  have him := congrArg Complex.im h0
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, Complex.zero_im] at him
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
  linarith

end Section2_1_Example3_And_Erratum

section Section3_1_Example

/-- Unweighted gap power sums `s_μ^{(1)}(3, 11, 17)` for `μ = 1, 2, 3, 4, 5`: `85`, `1045`,
`15205`, `241813`, and `4049725`. -/
theorem example_3_11_17_powerSums :
    (AddSubmonoid.closure ({3, 11, 17} : Set ℕ)).gapPowerSum 1 = 85 ∧
      (AddSubmonoid.closure ({3, 11, 17} : Set ℕ)).gapPowerSum 2 = 1045 ∧
      (AddSubmonoid.closure ({3, 11, 17} : Set ℕ)).gapPowerSum 3 = 15205 ∧
      (AddSubmonoid.closure ({3, 11, 17} : Set ℕ)).gapPowerSum 4 = 241813 ∧
      (AddSubmonoid.closure ({3, 11, 17} : Set ℕ)).gapPowerSum 5 = 4049725 := by
  simp only [AddSubmonoid.gapPowerSum_eq_sum isNumericalSemigroup_3_11_17,
    toFinset_numericalGaps_3_11_17, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  decide

private lemma bernoulli_three : bernoulli 3 = 0 :=
  bernoulli_eq_zero_of_odd (by decide) (by decide)

private lemma bernoulli_four : bernoulli 4 = -1 / 30 := by
  have h := sum_bernoulli 5
  have hc52 : Nat.choose 5 2 = 10 := by decide
  have hc54 : Nat.choose 5 4 = 5 := by decide
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three, Nat.choose_zero_right,
    Nat.choose_one_right, hc52, hc54] at h
  norm_num at h
  linarith

private lemma bernoulli_five : bernoulli 5 = 0 :=
  bernoulli_eq_zero_of_odd (by decide) (by decide)

/-- Bernoulli power-sum formula cross-check (`th_h1`) for `s_μ^{(1)}(3, 11, 17)` at
`μ = 1, 2, 3, 4, 5`. -/
example :
    ((AddSubmonoid.closure ({3, 11, 17} : Set ℕ)).gapPowerSum 1 : ℚ) = 85 ∧
      ((AddSubmonoid.closure ({3, 11, 17} : Set ℕ)).gapPowerSum 2 : ℚ) = 1045 ∧
      ((AddSubmonoid.closure ({3, 11, 17} : Set ℕ)).gapPowerSum 3 : ℚ) = 15205 ∧
      ((AddSubmonoid.closure ({3, 11, 17} : Set ℕ)).gapPowerSum 4 : ℚ) = 241813 ∧
      ((AddSubmonoid.closure ({3, 11, 17} : Set ℕ)).gapPowerSum 5 : ℚ) = 4049725 := by
  let v : Fin 3 → ℕ := ![3, 11, 17]
  have ha : ∀ j : Fin 3, 0 < v j := fun j ↦ by fin_cases j <;> decide
  have hv0 : v 0 = 3 := rfl
  have hIco : Finset.Ico 1 3 = {1, 2} := by decide
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hIcc4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have hIcc5 : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  have hIcc6 : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hc52 : Nat.choose 5 2 = 10 := by decide
  have hc53 : Nat.choose 5 3 = 10 := by decide
  have hc62 : Nat.choose 6 2 = 15 := by decide
  have hc63 : Nat.choose 6 3 = 20 := by decide
  have hc64 : Nat.choose 6 4 = 15 := by decide
  rcases aperyMin_3_11_17 with ⟨hm1, hm2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [← closure_range_3_11_17, th_h1 (K := ℚ) ha gcd_range_3_11_17 _, hv0,
      closure_range_3_11_17, hIco]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hIcc1, hIcc2, hIcc3, hIcc4, hIcc5, hIcc6, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
      Finset.sum_singleton, hm1, hm2]
    norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three, bernoulli_four,
      bernoulli_five, hc42, hc52, hc53, hc62, hc63, hc64]

end Section3_1_Example

section Section4_1_Examples

private lemma closure_range_6_9_10 :
    AddSubmonoid.closure (Set.range ![6, 9, 10]) =
      AddSubmonoid.closure ({6, 9, 10} : Set ℕ) := by
  congr 1
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  omega

private lemma mem_closure_6_9_10_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({6, 9, 10} : Set ℕ) ↔
      n % 6 = 0 ∨ (n % 6 = 1 ∧ 19 ≤ n) ∨ (n % 6 = 2 ∧ 20 ≤ n) ∨
        (n % 6 = 3 ∧ 9 ≤ n) ∨ (n % 6 = 4 ∧ 10 ≤ n) ∨ (n % 6 = 5 ∧ 29 ≤ n) := by
  let S := AddSubmonoid.closure ({6, 9, 10} : Set ℕ)
  constructor
  · intro hn
    induction hn using AddSubmonoid.closure_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl <;> decide
    | zero => left; decide
    | add x y _ _ ihx ihy => omega
  · intro h
    have h6 : 6 ∈ S := AddSubmonoid.subset_closure (by simp)
    have h9 : 9 ∈ S := AddSubmonoid.subset_closure (by simp)
    have h10 : 10 ∈ S := AddSubmonoid.subset_closure (by simp)
    have h19 : 19 ∈ S := S.add_mem h9 h10
    have h20 : 20 ∈ S := S.add_mem h10 h10
    have h29 : 29 ∈ S := S.add_mem h19 h10
    induction n using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · exact S.zero_mem
      · rcases h with h0 | ⟨h1, hge⟩ | ⟨h2, hge⟩ | ⟨h3, hge⟩ | ⟨h4, hge⟩ | ⟨h5, hge⟩
        · have hm6 : 6 ≤ m := by omega
          have hsub : m - 6 ∈ S := ih (m - 6) (by omega) (by left; omega)
          simpa [Nat.sub_add_cancel hm6] using S.add_mem hsub h6
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · exact h19
          · have hm6 : 6 ≤ m := by omega
            have hsub : m - 6 ∈ S := ih (m - 6) (by omega) (by right; left; omega)
            simpa [Nat.sub_add_cancel hm6] using S.add_mem hsub h6
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · exact h20
          · have hm6 : 6 ≤ m := by omega
            have hsub : m - 6 ∈ S := ih (m - 6) (by omega) (by right; right; left; omega)
            simpa [Nat.sub_add_cancel hm6] using S.add_mem hsub h6
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · exact h9
          · have hm6 : 6 ≤ m := by omega
            have hsub : m - 6 ∈ S := ih (m - 6) (by omega) (by right; right; right; left; omega)
            simpa [Nat.sub_add_cancel hm6] using S.add_mem hsub h6
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · exact h10
          · have hm6 : 6 ≤ m := by omega
            have hsub : m - 6 ∈ S :=
              ih (m - 6) (by omega) (by right; right; right; right; left; omega)
            simpa [Nat.sub_add_cancel hm6] using S.add_mem hsub h6
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · exact h29
          · have hm6 : 6 ≤ m := by omega
            have hsub : m - 6 ∈ S :=
              ih (m - 6) (by omega) (by right; right; right; right; right; omega)
            simpa [Nat.sub_add_cancel hm6] using S.add_mem hsub h6

private lemma gcd_range_6_9_10 : Nat.setGcd (Set.range ![6, 9, 10]) = 1 := by
  have h6 : Nat.setGcd (Set.range ![6, 9, 10]) ∣ 6 := Nat.setGcd_dvd_of_mem ⟨0, rfl⟩
  have h9 : Nat.setGcd (Set.range ![6, 9, 10]) ∣ 9 := Nat.setGcd_dvd_of_mem ⟨1, rfl⟩
  have h10 : Nat.setGcd (Set.range ![6, 9, 10]) ∣ 10 := Nat.setGcd_dvd_of_mem ⟨2, rfl⟩
  exact Nat.dvd_one.mp (Nat.dvd_gcd (Nat.dvd_gcd h6 h9) h10)

/-- The additive submonoid generated by `{6, 9, 10}` is a numerical semigroup. -/
theorem isNumericalSemigroup_6_9_10 :
    (AddSubmonoid.closure ({6, 9, 10} : Set ℕ)).IsNumericalSemigroup := by
  rw [← closure_range_6_9_10]
  exact isNumericalSemigroup_closure_range gcd_range_6_9_10

/-- Exact set of positive nonrepresentable integers `NR(6, 9, 10)`. -/
theorem numericalGaps_6_9_10 :
    (AddSubmonoid.closure ({6, 9, 10} : Set ℕ)).numericalGaps =
      {1, 2, 3, 4, 5, 7, 8, 11, 13, 14, 17, 23} := by
  ext n
  rw [AddSubmonoid.mem_numericalGaps, mem_closure_6_9_10_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

private lemma toFinset_numericalGaps_6_9_10 :
    isNumericalSemigroup_6_9_10.finite_numericalGaps.toFinset =
      {1, 2, 3, 4, 5, 7, 8, 11, 13, 14, 17, 23} := by
  ext n
  simp only [Set.Finite.mem_toFinset, numericalGaps_6_9_10, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]

/-- Exact nonzero Apéry residue minima modulo `6` for `⟨6, 9, 10⟩`:
`m_1 = 19`, `m_2 = 20`, `m_3 = 9`, `m_4 = 10`, and `m_5 = 29`. -/
theorem aperyMin_6_9_10 :
    (AddSubmonoid.closure ({6, 9, 10} : Set ℕ)).aperyMin 6 1 = 19 ∧
      (AddSubmonoid.closure ({6, 9, 10} : Set ℕ)).aperyMin 6 2 = 20 ∧
      (AddSubmonoid.closure ({6, 9, 10} : Set ℕ)).aperyMin 6 3 = 9 ∧
      (AddSubmonoid.closure ({6, 9, 10} : Set ℕ)).aperyMin 6 4 = 10 ∧
      (AddSubmonoid.closure ({6, 9, 10} : Set ℕ)).aperyMin 6 5 = 29 := by
  have hS := isNumericalSemigroup_6_9_10
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (AddSubmonoid.aperyMin_eq_iff hS (by decide) 1 19).mpr ⟨⟨?_, by decide⟩, ?_⟩
    · rw [mem_closure_6_9_10_iff]; omega
    · rintro s ⟨hs, hsmod⟩
      rw [mem_closure_6_9_10_iff] at hs
      have : s % 6 = 1 := hsmod
      omega
  · refine (AddSubmonoid.aperyMin_eq_iff hS (by decide) 2 20).mpr ⟨⟨?_, by decide⟩, ?_⟩
    · rw [mem_closure_6_9_10_iff]; omega
    · rintro s ⟨hs, hsmod⟩
      rw [mem_closure_6_9_10_iff] at hs
      have : s % 6 = 2 := hsmod
      omega
  · refine (AddSubmonoid.aperyMin_eq_iff hS (by decide) 3 9).mpr ⟨⟨?_, by decide⟩, ?_⟩
    · exact AddSubmonoid.subset_closure (by simp)
    · rintro s ⟨hs, hsmod⟩
      rw [mem_closure_6_9_10_iff] at hs
      have : s % 6 = 3 := hsmod
      omega
  · refine (AddSubmonoid.aperyMin_eq_iff hS (by decide) 4 10).mpr ⟨⟨?_, by decide⟩, ?_⟩
    · exact AddSubmonoid.subset_closure (by simp)
    · rintro s ⟨hs, hsmod⟩
      rw [mem_closure_6_9_10_iff] at hs
      have : s % 6 = 4 := hsmod
      omega
  · refine (AddSubmonoid.aperyMin_eq_iff hS (by decide) 5 29).mpr ⟨⟨?_, by decide⟩, ?_⟩
    · rw [mem_closure_6_9_10_iff]; omega
    · rintro s ⟨hs, hsmod⟩
      rw [mem_closure_6_9_10_iff] at hs
      have : s % 6 = 5 := hsmod
      omega

/-- Weighted linear Sylvester sum `s^{(2)}(6, 9, 10) = 195527810`, verified via the linear
weighted-sum formula. -/
theorem example_6_9_10_two :
    (AddSubmonoid.closure ({6, 9, 10} : Set ℕ)).gapWeightedPowerSum 1 (2 : ℚ) = 195527810 := by
  let v : Fin 3 → ℕ := ![6, 9, 10]
  have ha : ∀ j : Fin 3, 0 < v j := fun j ↦ by fin_cases j <;> decide
  have hv0 : v 0 = 6 := rfl
  rw [← closure_range_6_9_10]
  rw [th1 (K := ℚ) ha gcd_range_6_9_10 (by norm_num) (by rw [hv0]; norm_num)]
  rw [hv0, closure_range_6_9_10]
  have hm0 : (AddSubmonoid.closure ({6, 9, 10} : Set ℕ)).aperyMin 6 0 = 0 :=
    AddSubmonoid.aperyMin_zero_right _ 6
  rcases aperyMin_6_9_10 with ⟨hm1, hm2, hm3, hm4, hm5⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hm0, hm1, hm2, hm3, hm4, hm5]
  norm_num

/-- Direct gap-sum cross-check for `s^{(2)}(6, 9, 10) = 195527810`. -/
example :
    (AddSubmonoid.closure ({6, 9, 10} : Set ℕ)).gapWeightedPowerSum 1 (2 : ℚ) = 195527810 := by
  rw [AddSubmonoid.gapWeightedPowerSum_eq_sum isNumericalSemigroup_6_9_10,
    toFinset_numericalGaps_6_9_10]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  norm_num

private lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

private lemma sqrt5_ne_zero : Real.sqrt 5 ≠ 0 :=
  (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'

private lemma neg_inv_sqrt5_sq : (-1 / Real.sqrt 5) ^ 2 = 1 / 5 := by
  rw [div_pow, neg_one_sq, sqrt5_sq]

private lemma neg_inv_sqrt5_pow_even (k : ℕ) :
    (-1 / Real.sqrt 5) ^ (2 * k) = (1 / 5 : ℝ) ^ k := by
  rw [pow_mul, neg_inv_sqrt5_sq]

private lemma neg_inv_sqrt5_pow_odd (k : ℕ) :
    (-1 / Real.sqrt 5) ^ (2 * k + 1) = -((1 / 5 : ℝ) ^ k / 5) * Real.sqrt 5 := by
  rw [pow_succ, neg_inv_sqrt5_pow_even]
  field_simp [sqrt5_ne_zero]
  rw [sqrt5_sq]

/-- Weighted linear Sylvester sum `s^{(-1 / √5)}(6, 9, 10)` evaluated in `ℝ`. -/
theorem example_6_9_10_neg_inv_sqrt5 :
    (AddSubmonoid.closure ({6, 9, 10} : Set ℕ)).gapWeightedPowerSum 1 (-1 / Real.sqrt 5) =
      4 * (34971875 - 22709912 * Real.sqrt 5) / 244140625 := by
  rw [AddSubmonoid.gapWeightedPowerSum_eq_sum isNumericalSemigroup_6_9_10,
    toFinset_numericalGaps_6_9_10]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, pow_one]
  have hp1 : (-1 / Real.sqrt 5 : ℝ) = -((1 / 5 : ℝ) ^ 0 / 5) * Real.sqrt 5 := by
    rw [← pow_one (-1 / Real.sqrt 5 : ℝ)]
    simpa using neg_inv_sqrt5_pow_odd 0
  rw [show (-1 / Real.sqrt 5) ^ 2 = (-1 / Real.sqrt 5) ^ (2 * 1) from rfl,
    show (-1 / Real.sqrt 5) ^ 3 = (-1 / Real.sqrt 5) ^ (2 * 1 + 1) from rfl,
    show (-1 / Real.sqrt 5) ^ 4 = (-1 / Real.sqrt 5) ^ (2 * 2) from rfl,
    show (-1 / Real.sqrt 5) ^ 5 = (-1 / Real.sqrt 5) ^ (2 * 2 + 1) from rfl,
    show (-1 / Real.sqrt 5) ^ 7 = (-1 / Real.sqrt 5) ^ (2 * 3 + 1) from rfl,
    show (-1 / Real.sqrt 5) ^ 8 = (-1 / Real.sqrt 5) ^ (2 * 4) from rfl,
    show (-1 / Real.sqrt 5) ^ 11 = (-1 / Real.sqrt 5) ^ (2 * 5 + 1) from rfl,
    show (-1 / Real.sqrt 5) ^ 13 = (-1 / Real.sqrt 5) ^ (2 * 6 + 1) from rfl,
    show (-1 / Real.sqrt 5) ^ 14 = (-1 / Real.sqrt 5) ^ (2 * 7) from rfl,
    show (-1 / Real.sqrt 5) ^ 17 = (-1 / Real.sqrt 5) ^ (2 * 8 + 1) from rfl,
    show (-1 / Real.sqrt 5) ^ 23 = (-1 / Real.sqrt 5) ^ (2 * 11 + 1) from rfl]
  simp_rw [neg_inv_sqrt5_pow_even, neg_inv_sqrt5_pow_odd]
  rw [hp1]
  ring_nf

/-- Linear weighted-sum formula cross-check (`th1`) for `s^{(-1 / √5)}(6, 9, 10)`. -/
example :
    (AddSubmonoid.closure ({6, 9, 10} : Set ℕ)).gapWeightedPowerSum 1 (-1 / Real.sqrt 5) =
      4 * (34971875 - 22709912 * Real.sqrt 5) / 244140625 := by
  let v : Fin 3 → ℕ := ![6, 9, 10]
  have ha : ∀ j : Fin 3, 0 < v j := fun j ↦ by fin_cases j <;> decide
  have hv0 : v 0 = 6 := rfl
  set lam : ℝ := -1 / Real.sqrt 5
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)
  have hlam0 : lam ≠ 0 := by
    dsimp [lam]
    exact div_ne_zero (by norm_num) sqrt5_ne_zero
  have hlam1 : lam ≠ 1 := by
    have hneg : lam < 0 := div_neg_of_neg_of_pos (by norm_num) hs5_pos
    linarith
  have hlam6 : lam ^ 6 = 1 / 125 := by
    calc
      lam ^ 6 = lam ^ (2 * 3) := rfl
      _ = (1 / 5 : ℝ) ^ 3 := neg_inv_sqrt5_pow_even 3
      _ = 1 / 125 := by norm_num
  have hlam6_ne : lam ^ 6 ≠ 1 := by
    rw [hlam6]
    norm_num
  rw [← closure_range_6_9_10]
  rw [th1 (K := ℝ) ha gcd_range_6_9_10 hlam0 (by rw [hv0]; exact hlam6_ne)]
  rw [hv0, closure_range_6_9_10]
  have hm0 : (AddSubmonoid.closure ({6, 9, 10} : Set ℕ)).aperyMin 6 0 = 0 :=
    AddSubmonoid.aperyMin_zero_right _ 6
  rcases aperyMin_6_9_10 with ⟨hm1, hm2, hm3, hm4, hm5⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hm0, hm1, hm2, hm3, hm4, hm5]
  have hlam19 : lam ^ 19 = -((1 / 5 : ℝ) ^ 9 / 5) * Real.sqrt 5 := neg_inv_sqrt5_pow_odd 9
  have hlam20 : lam ^ 20 = (1 / 5 : ℝ) ^ 10 := neg_inv_sqrt5_pow_even 10
  have hlam9 : lam ^ 9 = -((1 / 5 : ℝ) ^ 4 / 5) * Real.sqrt 5 := neg_inv_sqrt5_pow_odd 4
  have hlam10 : lam ^ 10 = (1 / 5 : ℝ) ^ 5 := neg_inv_sqrt5_pow_even 5
  have hlam29 : lam ^ 29 = -((1 / 5 : ℝ) ^ 14 / 5) * Real.sqrt 5 := neg_inv_sqrt5_pow_odd 14
  rw [hlam6, hlam19, hlam20, hlam9, hlam10, hlam29]
  have hlam_sub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  field_simp [hlam_sub]
  dsimp [lam]
  field_simp [sqrt5_ne_zero]
  ring_nf
  rw [show Real.sqrt 5 ^ 2 = 5 from sqrt5_sq]
  rw [show Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 by
    calc
      Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 := by ring
      _ = 5 * Real.sqrt 5 := by rw [sqrt5_sq]]
  ring

private lemma closure_range_5_15_6 :
    AddSubmonoid.closure (Set.range ![5, 15, 6]) =
      AddSubmonoid.closure ({5, 15, 6} : Set ℕ) := by
  congr 1
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  omega

private lemma mem_closure_5_15_6_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({5, 15, 6} : Set ℕ) ↔
      n % 5 = 0 ∨ (n % 5 = 1 ∧ 6 ≤ n) ∨ (n % 5 = 2 ∧ 12 ≤ n) ∨
        (n % 5 = 3 ∧ 18 ≤ n) ∨ (n % 5 = 4 ∧ 24 ≤ n) := by
  let S := AddSubmonoid.closure ({5, 15, 6} : Set ℕ)
  constructor
  · intro hn
    induction hn using AddSubmonoid.closure_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl <;> decide
    | zero => left; decide
    | add x y _ _ ihx ihy => omega
  · intro h
    have h5 : 5 ∈ S := AddSubmonoid.subset_closure (by simp)
    have h6 : 6 ∈ S := AddSubmonoid.subset_closure (by simp)
    have h12 : 12 ∈ S := S.add_mem h6 h6
    have h18 : 18 ∈ S := S.add_mem h12 h6
    have h24 : 24 ∈ S := S.add_mem h18 h6
    induction n using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · exact S.zero_mem
      · rcases h with h0 | ⟨h1, hge⟩ | ⟨h2, hge⟩ | ⟨h3, hge⟩ | ⟨h4, hge⟩
        · have hm5 : 5 ≤ m := by omega
          have hsub : m - 5 ∈ S := ih (m - 5) (by omega) (by left; omega)
          simpa [Nat.sub_add_cancel hm5] using S.add_mem hsub h5
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · exact h6
          · have hm5 : 5 ≤ m := by omega
            have hsub : m - 5 ∈ S := ih (m - 5) (by omega) (by right; left; omega)
            simpa [Nat.sub_add_cancel hm5] using S.add_mem hsub h5
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · exact h12
          · have hm5 : 5 ≤ m := by omega
            have hsub : m - 5 ∈ S := ih (m - 5) (by omega) (by right; right; left; omega)
            simpa [Nat.sub_add_cancel hm5] using S.add_mem hsub h5
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · exact h18
          · have hm5 : 5 ≤ m := by omega
            have hsub : m - 5 ∈ S := ih (m - 5) (by omega) (by right; right; right; left; omega)
            simpa [Nat.sub_add_cancel hm5] using S.add_mem hsub h5
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · exact h24
          · have hm5 : 5 ≤ m := by omega
            have hsub : m - 5 ∈ S :=
              ih (m - 5) (by omega) (by right; right; right; right; omega)
            simpa [Nat.sub_add_cancel hm5] using S.add_mem hsub h5

private lemma gcd_range_5_15_6 : Nat.setGcd (Set.range ![5, 15, 6]) = 1 := by
  have h5 : Nat.setGcd (Set.range ![5, 15, 6]) ∣ 5 := Nat.setGcd_dvd_of_mem ⟨0, rfl⟩
  have h6 : Nat.setGcd (Set.range ![5, 15, 6]) ∣ 6 := Nat.setGcd_dvd_of_mem ⟨2, rfl⟩
  exact Nat.dvd_one.mp (Nat.dvd_gcd h5 h6)

/-- The additive submonoid generated by `{5, 15, 6}` is a numerical semigroup. -/
theorem isNumericalSemigroup_5_15_6 :
    (AddSubmonoid.closure ({5, 15, 6} : Set ℕ)).IsNumericalSemigroup := by
  rw [← closure_range_5_15_6]
  exact isNumericalSemigroup_closure_range gcd_range_5_15_6

/-- Exact set of positive nonrepresentable integers `NR(5, 15, 6)`. -/
theorem numericalGaps_5_15_6 :
    (AddSubmonoid.closure ({5, 15, 6} : Set ℕ)).numericalGaps =
      {1, 2, 3, 4, 7, 8, 9, 13, 14, 19} := by
  ext n
  rw [AddSubmonoid.mem_numericalGaps, mem_closure_5_15_6_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

private lemma toFinset_numericalGaps_5_15_6 :
    isNumericalSemigroup_5_15_6.finite_numericalGaps.toFinset =
      {1, 2, 3, 4, 7, 8, 9, 13, 14, 19} := by
  ext n
  simp only [Set.Finite.mem_toFinset, numericalGaps_5_15_6, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]

/-- Exact nonzero Apéry residue minima modulo `5` for `⟨5, 15, 6⟩`:
`m_1 = 6`, `m_2 = 12`, `m_3 = 18`, and `m_4 = 24`. -/
theorem aperyMin_5_15_6 :
    (AddSubmonoid.closure ({5, 15, 6} : Set ℕ)).aperyMin 5 1 = 6 ∧
      (AddSubmonoid.closure ({5, 15, 6} : Set ℕ)).aperyMin 5 2 = 12 ∧
      (AddSubmonoid.closure ({5, 15, 6} : Set ℕ)).aperyMin 5 3 = 18 ∧
      (AddSubmonoid.closure ({5, 15, 6} : Set ℕ)).aperyMin 5 4 = 24 := by
  have hS := isNumericalSemigroup_5_15_6
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (AddSubmonoid.aperyMin_eq_iff hS (by decide) 1 6).mpr ⟨⟨?_, by decide⟩, ?_⟩
    · exact AddSubmonoid.subset_closure (by simp)
    · rintro s ⟨hs, hsmod⟩
      rw [mem_closure_5_15_6_iff] at hs
      have : s % 5 = 1 := hsmod
      omega
  · refine (AddSubmonoid.aperyMin_eq_iff hS (by decide) 2 12).mpr ⟨⟨?_, by decide⟩, ?_⟩
    · rw [mem_closure_5_15_6_iff]; omega
    · rintro s ⟨hs, hsmod⟩
      rw [mem_closure_5_15_6_iff] at hs
      have : s % 5 = 2 := hsmod
      omega
  · refine (AddSubmonoid.aperyMin_eq_iff hS (by decide) 3 18).mpr ⟨⟨?_, by decide⟩, ?_⟩
    · rw [mem_closure_5_15_6_iff]; omega
    · rintro s ⟨hs, hsmod⟩
      rw [mem_closure_5_15_6_iff] at hs
      have : s % 5 = 3 := hsmod
      omega
  · refine (AddSubmonoid.aperyMin_eq_iff hS (by decide) 4 24).mpr ⟨⟨?_, by decide⟩, ?_⟩
    · rw [mem_closure_5_15_6_iff]; omega
    · rintro s ⟨hs, hsmod⟩
      rw [mem_closure_5_15_6_iff] at hs
      have : s % 5 = 4 := hsmod
      omega

/-- Alternating linear Sylvester sum `s^{(-1)}(5, 15, 6) = -24`, verified via the alternating
odd-modulus formula. -/
theorem example_5_15_6_neg_one :
    (AddSubmonoid.closure ({5, 15, 6} : Set ℕ)).gapWeightedPowerSum 1 (-1 : ℚ) = -24 := by
  let v : Fin 3 → ℕ := ![5, 15, 6]
  have ha : ∀ j : Fin 3, 0 < v j := fun j ↦ by fin_cases j <;> decide
  have hv0 : v 0 = 5 := rfl
  have hIco : Finset.Ico 1 5 = {1, 2, 3, 4} := by decide
  rw [← closure_range_5_15_6, cor1 (K := ℚ) ha gcd_range_5_15_6 (by rw [hv0]; decide), hv0,
    closure_range_5_15_6, hIco]
  rcases aperyMin_5_15_6 with ⟨hm1, hm2, hm3, hm4⟩
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, hm1, hm2, hm3, hm4]
  norm_num

/-- Direct gap-sum cross-check for `s^{(-1)}(5, 15, 6) = -24`. -/
example :
    (AddSubmonoid.closure ({5, 15, 6} : Set ℕ)).gapWeightedPowerSum 1 (-1 : ℚ) = -24 := by
  rw [AddSubmonoid.gapWeightedPowerSum_eq_sum isNumericalSemigroup_5_15_6,
    toFinset_numericalGaps_5_15_6]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  norm_num

end Section4_1_Examples

end Papers.arxiv_2101_04298
