module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Arnal, "Convolution of a symmetric
   log-concave distribution and a symmetric bimodal distribution can have any number of modes",
   arXiv:2102.09293, https://arxiv.org/abs/2102.09293, DOI:
   https://doi.org/10.1016/j.spl.2021.109082. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09293.Defs

/-!
# Convolution of Discrete Symmetric Log-Concave and Bimodal Distributions

This module formalizes Section 3 and the discrete main theorem from Section 1 of Charles Arnal's
paper *Convolution of a symmetric log-concave distribution and a symmetric bimodal distribution
can have any number of modes* (`arXiv:2102.09293`).

For every integer `n ≥ 1`, we construct the symmetric discrete log-concave law
`discreteLogConcavePMF n` (`p_n`), the symmetric discrete bimodal law `discreteBimodalPMF n`
(`q_n`) normalized from the integer staircase `rawBimodalWeight n` (`\tilde{q}_n`) with modes at
`± bimodalPeakPos n`, and the backward finite-difference operator `discreteDiff` (`D`). Using
`D(p_n * q_n) = (D p_n) * q_n` and its two-point telescoping formula, we establish that `p_n * q_n`
has `n` singleton modes at `-n + 1 + 2 * i` (`0 ≤ i < n`), each attaining the global maximum.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2102_09293`:

- **Symmetric discrete log-concave distribution `p_n`**: `discreteLogConcavePMF`,
  `isDiscretePMF_discreteLogConcavePMF`, `even_discreteLogConcavePMF`,
  `isDiscreteLogConcave_discreteLogConcavePMF`, `isDiscreteNModal_discreteLogConcavePMF`,
  `support_discreteLogConcavePMF_finite`.
- **Symmetric discrete bimodal distribution `q_n`**: `bimodalPeakPos`, `rawBimodalWeight`,
  `bimodalNormConst`, `discreteBimodalPMF`, piecewise staircase evaluation lemmas,
  `isDiscretePMF_discreteBimodalPMF`, `even_discreteBimodalPMF`,
  `discreteBimodalPMF_mono_nonneg`, `discreteBimodalPMF_anti_peak`,
  `discreteBimodalPMF_le_peak`, `discreteModes_discreteBimodalPMF`,
  `isDiscreteNModal_discreteBimodalPMF`.
- **Backward finite difference and convolution modes**: `discreteDiff`, `discreteDiff_intConv`,
  `discreteDiff_intConv_discreteLogConcavePMF`, `discreteDiff_intConv_symm`,
  `discreteModes_intConv_discreteLogConcave_bimodal`,
  `isDiscreteNModal_intConv_discreteLogConcave_bimodal`,
  `intConv_discreteLogConcave_bimodal_le_mode`, `intConv_discreteLogConcave_bimodal_lt_peak`,
  `exists_even_discreteLogConcave_and_bimodal_intConv_nModal`.

## Source correspondence

- `Introduction.tex` (``,
  `arXiv:2102.09293`): `exists_even_discreteLogConcave_and_bimodal_intConv_nModal`.
- `DiscreteCase.tex` (``,
  `arXiv:2102.09293`): `discreteLogConcavePMF`, `bimodalPeakPos`, `rawBimodalWeight`,
  `bimodalNormConst`, `discreteBimodalPMF`, `isDiscreteNModal_discreteBimodalPMF`, `discreteDiff`,
  `discreteDiff_intConv`, `discreteDiff_intConv_discreteLogConcavePMF`,
  `discreteModes_intConv_discreteLogConcave_bimodal`,
  `isDiscreteNModal_intConv_discreteLogConcave_bimodal`.
- `Definitions.tex` (``):
  `discreteBimodalPMF_le_peak`, `intConv_discreteLogConcave_bimodal_le_mode`.

## Formalization Notes

None.
-/

public section

open Function PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2102_09293

/-! ### 1. Constructed Discrete Symmetric Log-Concave PMF `p_n` -/

section DiscreteLogConcavePMF

/-- Symmetric discrete log-concave probability mass function `p_n` on `ℤ`: uniform on `{-1, 0, 1}`
for `n ≤ 1`, and uniform on `{-(n - 2), ..., n - 2}` with mass `(2n - 3)⁻¹` for `n ≥ 2`. -/
noncomputable def discreteLogConcavePMF (n : ℕ) (m : ℤ) : ℝ :=
  if n ≤ 1 then (if -1 ≤ m ∧ m ≤ 1 then (3 : ℝ)⁻¹ else 0)
  else (if -((n : ℤ) - 2) ≤ m ∧ m ≤ (n : ℤ) - 2 then (2 * (n : ℝ) - 3)⁻¹ else 0)
theorem discreteLogConcavePMF_def (n : ℕ) (m : ℤ) :
    discreteLogConcavePMF n m =
      if n ≤ 1 then (if -1 ≤ m ∧ m ≤ 1 then (3 : ℝ)⁻¹ else 0)
      else (if -((n : ℤ) - 2) ≤ m ∧ m ≤ (n : ℤ) - 2 then (2 * (n : ℝ) - 3)⁻¹ else 0) := (rfl)
@[simp, grind =] theorem discreteLogConcavePMF_one (m : ℤ) :
    discreteLogConcavePMF 1 m = if -1 ≤ m ∧ m ≤ 1 then (3 : ℝ)⁻¹ else 0 := by
  simp [discreteLogConcavePMF_def]

/-- Evaluation of `discreteLogConcavePMF n` for `2 ≤ n`. -/
theorem discreteLogConcavePMF_of_two_le {n : ℕ} (hn : 2 ≤ n) (m : ℤ) :
    discreteLogConcavePMF n m =
      if -((n : ℤ) - 2) ≤ m ∧ m ≤ (n : ℤ) - 2 then (2 * (n : ℝ) - 3)⁻¹ else 0 := by
  rw [discreteLogConcavePMF_def, ite_eq_right (by omega)]

private lemma discreteLogConcavePMF_eq_uniform {n : ℕ} (hn : 1 ≤ n) :
    ∃ a b : ℤ, a ≤ b ∧ discreteLogConcavePMF n =
      fun m : ℤ ↦ if a ≤ m ∧ m ≤ b then ((b - a + 1 : ℤ) : ℝ)⁻¹ else 0 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact ⟨-1, 1, by omega, funext fun m ↦ by rw [discreteLogConcavePMF_one]; norm_num⟩
  · refine ⟨-((n : ℤ) - 2), (n : ℤ) - 2, by omega, funext fun m ↦ ?_⟩
    rw [discreteLogConcavePMF_of_two_le hn2]
    rw [show ((((n : ℤ) - 2) - -((n : ℤ) - 2) + 1 : ℤ) : ℝ) = 2 * (n : ℝ) - 3 by push_cast; ring]

/-- For `1 ≤ n`, `discreteLogConcavePMF n` is a discrete probability mass function on `ℤ`. -/
theorem isDiscretePMF_discreteLogConcavePMF {n : ℕ} (hn : 1 ≤ n) :
    IsDiscretePMF (discreteLogConcavePMF n) := by
  obtain ⟨a, b, hab, heq⟩ := discreteLogConcavePMF_eq_uniform hn
  exact heq ▸ isDiscretePMF_uniform_Icc hab

/-- Every `discreteLogConcavePMF n` is symmetric about `0` (`Function.Even`). -/
theorem even_discreteLogConcavePMF (n : ℕ) : (discreteLogConcavePMF n).Even := fun m ↦ by
  simp only [discreteLogConcavePMF_def]; split_ifs <;> (first | rfl | omega)

/-- For `1 ≤ n`, `discreteLogConcavePMF n` is discrete log-concave on `ℤ`. -/
theorem isDiscreteLogConcave_discreteLogConcavePMF {n : ℕ} (hn : 1 ≤ n) :
    IsDiscreteLogConcave (discreteLogConcavePMF n) := by
  obtain ⟨a, b, hab, heq⟩ := discreteLogConcavePMF_eq_uniform hn
  exact heq ▸ isDiscreteLogConcave_uniform_Icc hab

/-- For `1 ≤ n`, `discreteLogConcavePMF n` is unimodal (`1`-modal). -/
theorem isDiscreteNModal_discreteLogConcavePMF {n : ℕ} (hn : 1 ≤ n) :
    IsDiscreteNModal 1 (discreteLogConcavePMF n) :=
  (isDiscreteLogConcave_discreteLogConcavePMF hn).isDiscreteNModal_one
    (isDiscretePMF_discreteLogConcavePMF hn)

/-- Every `discreteLogConcavePMF n` has finite support on `ℤ`. -/
theorem support_discreteLogConcavePMF_finite (n : ℕ) :
    (Function.support (discreteLogConcavePMF n)).Finite := by
  by_cases hn : n ≤ 1
  · refine (Set.finite_Icc (-1 : ℤ) 1).subset fun m hm ↦ ?_
    rw [Function.mem_support, discreteLogConcavePMF_def, ite_eq_left hn] at hm
    exact by_contra fun hnot ↦ hm (ite_eq_right hnot)
  · exact (isDiscreteLogConcave_discreteLogConcavePMF (by omega)).support_finite

end DiscreteLogConcavePMF

/-! ### 2. Mode Location `bimodalPeakPos` and Discrete Symmetric Bimodal PMF `q_n` -/

section DiscreteBimodalPMF

/-- Positive mode location of `discreteBimodalPMF n`: `1` for `n ≤ 1`, `n - 1` for even `n ≥ 2`,
and `n - 2` for odd `n ≥ 3`. -/
def bimodalPeakPos (n : ℕ) : ℕ := if n ≤ 1 then 1 else if Even n then n - 1 else n - 2
theorem bimodalPeakPos_def (n : ℕ) :
    bimodalPeakPos n = if n ≤ 1 then 1 else if Even n then n - 1 else n - 2 := (rfl)
@[simp, grind =] theorem bimodalPeakPos_one : bimodalPeakPos 1 = 1 := (rfl)

/-- For even `n ≥ 2`, `bimodalPeakPos n = n - 1`. -/
theorem bimodalPeakPos_even {n : ℕ} (hn : 2 ≤ n) (he : Even n) : bimodalPeakPos n = n - 1 := by
  rw [bimodalPeakPos_def, ite_eq_right (by omega), ite_eq_left he]

/-- For odd `n ≥ 2`, `bimodalPeakPos n = n - 2`. -/
theorem bimodalPeakPos_odd {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) : bimodalPeakPos n = n - 2 := by
  rw [bimodalPeakPos_def, ite_eq_right (by omega), ite_eq_right (Nat.not_even_iff_odd.mpr ho)]

/-- For `1 ≤ n`, `bimodalPeakPos n` is strictly positive. -/
theorem bimodalPeakPos_pos {n : ℕ} (hn : 1 ≤ n) : 0 < bimodalPeakPos n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · decide
  · rcases Nat.even_or_odd n with he | ho
    · rw [bimodalPeakPos_even hn2 he]; omega
    · rw [bimodalPeakPos_odd hn2 ho]; have := Nat.odd_iff.mp ho; omega

/-- Unnormalized symmetric bimodal weight `\tilde{q}_n` on `ℤ`: equal to the indicator of
`{-1, 1}` when `n ≤ 1`, and given for `n ≥ 2` by the symmetric integer staircase of height `n` at
`± bimodalPeakPos n` supported on `{-(2n - 3), ..., 2n - 3}`. -/
def rawBimodalWeight (n : ℕ) (m : ℤ) : ℝ :=
  if n ≤ 1 then (if m = -1 ∨ m = 1 then 1 else 0)
  else
    let a := m.natAbs
    if Even n then
      if a ≤ n - 2 then ((2 * ((a + 1) / 2) + 1 : ℕ) : ℝ)
      else if a ≤ 2 * n - 3 then ((n - 2 * ((a - (n - 1) + 1) / 2) : ℕ) : ℝ) else 0
    else
      if a ≤ n - 3 then ((2 * ((a + 1) / 2) + 1 : ℕ) : ℝ) else if a = n - 2 then (n : ℝ)
      else if a ≤ 2 * n - 3 then ((n - 1 - 2 * ((a - (n - 1)) / 2) : ℕ) : ℝ) else 0
theorem rawBimodalWeight_def (n : ℕ) (m : ℤ) :
    rawBimodalWeight n m =
      if n ≤ 1 then (if m = -1 ∨ m = 1 then 1 else 0)
      else
        let a := m.natAbs
        if Even n then
          if a ≤ n - 2 then ((2 * ((a + 1) / 2) + 1 : ℕ) : ℝ)
          else if a ≤ 2 * n - 3 then ((n - 2 * ((a - (n - 1) + 1) / 2) : ℕ) : ℝ) else 0
        else
          if a ≤ n - 3 then ((2 * ((a + 1) / 2) + 1 : ℕ) : ℝ) else if a = n - 2 then (n : ℝ)
          else if a ≤ 2 * n - 3 then ((n - 1 - 2 * ((a - (n - 1)) / 2) : ℕ) : ℝ) else 0 := (rfl)
@[simp, grind =] theorem rawBimodalWeight_one (m : ℤ) :
    rawBimodalWeight 1 m = if m = -1 ∨ m = 1 then 1 else 0 := by simp [rawBimodalWeight_def]

private def rawBimodalNat (n a : ℕ) : ℕ :=
  if Even n then
    if a ≤ n - 2 then 2 * ((a + 1) / 2) + 1
    else if a ≤ 2 * n - 3 then n - 2 * ((a - (n - 1) + 1) / 2) else 0
  else
    if a ≤ n - 3 then 2 * ((a + 1) / 2) + 1 else if a = n - 2 then n
    else if a ≤ 2 * n - 3 then n - 1 - 2 * ((a - (n - 1)) / 2) else 0

private lemma rawBimodalWeight_eq_natCast {n : ℕ} (hn : 2 ≤ n) (m : ℤ) :
    rawBimodalWeight n m = (rawBimodalNat n m.natAbs : ℝ) := by
  rw [rawBimodalWeight_def, ite_eq_right (by omega)]; dsimp only [rawBimodalNat]; split_ifs <;> simp

private lemma rawBimodalNat_eq_trichotomy {n : ℕ} (hn : 2 ≤ n) (a : ℕ) :
    rawBimodalNat n a =
      if a < bimodalPeakPos n then 2 * ((a + 1) / 2) + 1
      else if a = bimodalPeakPos n then n else 2 * ((2 * n - 1 - a) / 2) := by
  rcases Nat.even_or_odd n with he | ho
  · rw [bimodalPeakPos_even hn he]; dsimp only [rawBimodalNat]; rw [ite_eq_left he]
    have he' : n % 2 = 0 := Nat.even_iff.mp he
    rcases lt_trichotomy a (n - 1) with hlt | rfl | hgt
    · rw [ite_eq_left (by omega), ite_eq_left hlt]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_left rfl]; omega
    · have hL : (if a ≤ n - 2 then 2 * ((a + 1) / 2) + 1
          else if a ≤ 2 * n - 3 then n - 2 * ((a - (n - 1) + 1) / 2) else 0) =
          2 * ((2 * n - 1 - a) / 2) := by
        rw [ite_eq_right (by omega)]
        by_cases ha : a ≤ 2 * n - 3
        · rw [ite_eq_left ha]
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ a)
          rw [show n + d - (n - 1) + 1 = d + 2 by omega,
            show 2 * n - 1 - (n + d) = n - 1 - d by omega]
          obtain ⟨r, rfl⟩ := he; omega
        · rw [ite_eq_right ha]; omega
      rw [hL, ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [bimodalPeakPos_odd hn ho]; dsimp only [rawBimodalNat]
    rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
    have ho' : n % 2 = 1 := Nat.odd_iff.mp ho
    rcases lt_trichotomy a (n - 2) with hlt | rfl | hgt
    · rw [ite_eq_left (by omega), ite_eq_left hlt]
    · rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]
    · have hL : (if a ≤ n - 3 then 2 * ((a + 1) / 2) + 1 else if a = n - 2 then n
          else if a ≤ 2 * n - 3 then n - 1 - 2 * ((a - (n - 1)) / 2) else 0) =
          2 * ((2 * n - 1 - a) / 2) := by
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        by_cases ha : a ≤ 2 * n - 3
        · rw [ite_eq_left ha]
          let u : ℕ := a - (n - 1)
          have hu1 : a - (n - 1) = u := rfl
          rw [hu1, show 2 * n - 1 - a = n - u by omega]; omega
        · rw [ite_eq_right ha]; omega
      rw [hL, ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma bimodalPeakPos_bounds {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ bimodalPeakPos n ∧ n - 2 ≤ bimodalPeakPos n ∧ bimodalPeakPos n ≤ n - 1 := by
  rcases Nat.even_or_odd n with he | ho
  · rw [bimodalPeakPos_even hn he]; omega
  · rw [bimodalPeakPos_odd hn ho]; have := Nat.odd_iff.mp ho; omega

/-- Every `rawBimodalWeight n` is symmetric about `0` (`Function.Even`). -/
theorem even_rawBimodalWeight (n : ℕ) : (rawBimodalWeight n).Even := fun m ↦ by
  by_cases hn : n ≤ 1
  · simp only [rawBimodalWeight_def, ite_eq_left hn]; split_ifs <;> (first | rfl | omega)
  · rw [rawBimodalWeight_eq_natCast (by omega), rawBimodalWeight_eq_natCast (by omega),
      Int.natAbs_neg]

/-- Every value of `rawBimodalWeight n` is nonnegative. -/
theorem rawBimodalWeight_nonneg (n : ℕ) (m : ℤ) : 0 ≤ rawBimodalWeight n m := by
  by_cases hn : n ≤ 1
  · rw [rawBimodalWeight_def, ite_eq_left hn]; split_ifs <;> positivity
  · rw [rawBimodalWeight_eq_natCast (by omega)]; exact Nat.cast_nonneg _

private lemma rawBimodalWeight_of_natAbs_lt {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm : m.natAbs < bimodalPeakPos n) :
    rawBimodalWeight n m = ((2 * ((m.natAbs + 1) / 2) + 1 : ℕ) : ℝ) := by
  rw [rawBimodalWeight_eq_natCast hn, rawBimodalNat_eq_trichotomy hn, ite_eq_left hm]

private lemma rawBimodalWeight_of_natAbs_gt {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm : bimodalPeakPos n < m.natAbs) :
    rawBimodalWeight n m = ((2 * ((2 * n - 1 - m.natAbs) / 2) : ℕ) : ℝ) := by
  rw [rawBimodalWeight_eq_natCast hn, rawBimodalNat_eq_trichotomy hn,
    ite_eq_right (by omega), ite_eq_right (by omega)]

/-- For `2 ≤ n`, `rawBimodalWeight n 0 = 1`. -/
theorem rawBimodalWeight_zero {n : ℕ} (hn : 2 ≤ n) : rawBimodalWeight n 0 = 1 := by
  rw [rawBimodalWeight_of_natAbs_lt hn (by have := (bimodalPeakPos_bounds hn).1; omega)]; norm_num

/-- For `2 ≤ n` and `|m| > 2n - 3`, `rawBimodalWeight n m = 0`. -/
theorem rawBimodalWeight_eq_zero_of_gt {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm : 2 * (n : ℤ) - 3 < |m|) : rawBimodalWeight n m = 0 := by
  rw [Int.abs_eq_natAbs] at hm
  rw [rawBimodalWeight_of_natAbs_gt hn (by have := (bimodalPeakPos_bounds hn).2.2; omega),
    show 2 * ((2 * n - 1 - m.natAbs) / 2) = 0 by omega]; simp

/-- For `2 ≤ n` and `|m| ≤ 2n - 3`, `rawBimodalWeight n m` is strictly positive (`≥ 1`). -/
theorem rawBimodalWeight_pos_of_le {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm : |m| ≤ 2 * (n : ℤ) - 3) : 0 < rawBimodalWeight n m := by
  rw [Int.abs_eq_natAbs] at hm
  rw [rawBimodalWeight_eq_natCast hn, rawBimodalNat_eq_trichotomy hn]
  have hpos : 1 ≤ (if m.natAbs < bimodalPeakPos n then 2 * ((m.natAbs + 1) / 2) + 1
      else if m.natAbs = bimodalPeakPos n then n else 2 * ((2 * n - 1 - m.natAbs) / 2)) := by
    split_ifs
    · omega
    · omega
    · have := Nat.div_pos (a := 2 * n - 1 - m.natAbs) (b := 2) (by omega) (by omega); omega
  exact_mod_cast hpos

/-- Explicit formula `\tilde{q}_n(2k - 1) = 2k + 1` for even `n ≥ 2` and `1 ≤ k ≤ n / 2 - 1`. -/
theorem rawBimodalWeight_even_two_mul_sub_one {n k : ℕ} (hn : 2 ≤ n) (he : Even n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2 - 1) :
    rawBimodalWeight n (2 * (k : ℤ) - 1) = 2 * (k : ℝ) + 1 := by
  have := Nat.even_iff.mp he
  rw [rawBimodalWeight_of_natAbs_lt hn (by rw [bimodalPeakPos_even hn he]; omega),
    show 2 * (((2 * (k : ℤ) - 1).natAbs + 1) / 2) + 1 = 2 * k + 1 by omega]; push_cast; ring

/-- Explicit formula `\tilde{q}_n(2k) = 2k + 1` for even `n ≥ 2` and `1 ≤ k ≤ n / 2 - 1`. -/
theorem rawBimodalWeight_even_two_mul {n k : ℕ} (hn : 2 ≤ n) (he : Even n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2 - 1) :
    rawBimodalWeight n (2 * (k : ℤ)) = 2 * (k : ℝ) + 1 := by
  have := Nat.even_iff.mp he
  rw [rawBimodalWeight_of_natAbs_lt hn (by rw [bimodalPeakPos_even hn he]; omega),
    show 2 * (((2 * (k : ℤ)).natAbs + 1) / 2) + 1 = 2 * k + 1 by omega]; push_cast; ring

/-- Explicit formula `\tilde{q}_n(2n - 2 - 2k) = 2k` for even `n ≥ 2` and `1 ≤ k ≤ n / 2 - 1`. -/
theorem rawBimodalWeight_even_tail_even {n k : ℕ} (hn : 2 ≤ n) (he : Even n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2 - 1) :
    rawBimodalWeight n (2 * (n : ℤ) - 2 - 2 * (k : ℤ)) = 2 * (k : ℝ) := by
  have := Nat.even_iff.mp he
  have ha : (2 * (n : ℤ) - 2 - 2 * (k : ℤ)).natAbs = 2 * n - 2 - 2 * k := by omega
  rw [rawBimodalWeight_of_natAbs_gt hn (by rw [bimodalPeakPos_even hn he]; omega), ha,
    show 2 * n - 1 - (2 * n - 2 - 2 * k) = 2 * k + 1 by omega,
    show 2 * ((2 * k + 1) / 2) = 2 * k by omega]; push_cast; ring

/-- Explicit formula `\tilde{q}_n(2n - 1 - 2k) = 2k` for even `n ≥ 2` and `1 ≤ k ≤ n / 2 - 1`. -/
theorem rawBimodalWeight_even_tail_odd {n k : ℕ} (hn : 2 ≤ n) (he : Even n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2 - 1) :
    rawBimodalWeight n (2 * (n : ℤ) - 1 - 2 * (k : ℤ)) = 2 * (k : ℝ) := by
  have := Nat.even_iff.mp he
  have ha : (2 * (n : ℤ) - 1 - 2 * (k : ℤ)).natAbs = 2 * n - 1 - 2 * k := by omega
  rw [rawBimodalWeight_of_natAbs_gt hn (by rw [bimodalPeakPos_even hn he]; omega), ha,
    show 2 * n - 1 - (2 * n - 1 - 2 * k) = 2 * k by omega,
    show 2 * ((2 * k) / 2) = 2 * k by omega]; push_cast; ring

/-- For `2 ≤ n`, `rawBimodalWeight n (bimodalPeakPos n) = n`. -/
theorem rawBimodalWeight_peak {n : ℕ} (hn : 2 ≤ n) :
    rawBimodalWeight n (bimodalPeakPos n) = n := by
  rw [rawBimodalWeight_eq_natCast hn, Int.natAbs_natCast, rawBimodalNat_eq_trichotomy hn,
    ite_eq_right (by omega), ite_eq_left rfl]

/-- Explicit peak value `\tilde{q}_n(n - 1) = n` for even `n ≥ 2`. -/
theorem rawBimodalWeight_even_peak {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    rawBimodalWeight n ((n : ℤ) - 1) = n := by
  simpa [bimodalPeakPos_even hn he, Nat.cast_sub (by omega : 1 ≤ n)] using rawBimodalWeight_peak hn

/-- Explicit formula `\tilde{q}_n(2k - 1) = 2k + 1` for odd `n ≥ 2` and
`1 ≤ k ≤ (n - 1) / 2 - 1`. -/
theorem rawBimodalWeight_odd_two_mul_sub_one {n k : ℕ} (hn : 2 ≤ n) (ho : Odd n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ (n - 1) / 2 - 1) :
    rawBimodalWeight n (2 * (k : ℤ) - 1) = 2 * (k : ℝ) + 1 := by
  have := Nat.odd_iff.mp ho
  rw [rawBimodalWeight_of_natAbs_lt hn (by rw [bimodalPeakPos_odd hn ho]; omega),
    show 2 * (((2 * (k : ℤ) - 1).natAbs + 1) / 2) + 1 = 2 * k + 1 by omega]; push_cast; ring

/-- Explicit formula `\tilde{q}_n(2k) = 2k + 1` for odd `n ≥ 2` and `1 ≤ k ≤ (n - 1) / 2 - 1`. -/
theorem rawBimodalWeight_odd_two_mul {n k : ℕ} (hn : 2 ≤ n) (ho : Odd n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ (n - 1) / 2 - 1) :
    rawBimodalWeight n (2 * (k : ℤ)) = 2 * (k : ℝ) + 1 := by
  have := Nat.odd_iff.mp ho
  rw [rawBimodalWeight_of_natAbs_lt hn (by rw [bimodalPeakPos_odd hn ho]; omega),
    show 2 * (((2 * (k : ℤ)).natAbs + 1) / 2) + 1 = 2 * k + 1 by omega]; push_cast; ring

/-- Explicit formula `\tilde{q}_n(2n - 2 - 2k) = 2k` for odd `n ≥ 2` and `1 ≤ k ≤ (n - 1) / 2`. -/
theorem rawBimodalWeight_odd_tail_even {n k : ℕ} (hn : 2 ≤ n) (ho : Odd n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ (n - 1) / 2) :
    rawBimodalWeight n (2 * (n : ℤ) - 2 - 2 * (k : ℤ)) = 2 * (k : ℝ) := by
  have := Nat.odd_iff.mp ho
  have ha : (2 * (n : ℤ) - 2 - 2 * (k : ℤ)).natAbs = 2 * n - 2 - 2 * k := by omega
  rw [rawBimodalWeight_of_natAbs_gt hn (by rw [bimodalPeakPos_odd hn ho]; omega), ha,
    show 2 * n - 1 - (2 * n - 2 - 2 * k) = 2 * k + 1 by omega,
    show 2 * ((2 * k + 1) / 2) = 2 * k by omega]; push_cast; ring

/-- Explicit formula `\tilde{q}_n(2n - 1 - 2k) = 2k` for odd `n ≥ 2` and `1 ≤ k ≤ (n - 1) / 2`. -/
theorem rawBimodalWeight_odd_tail_odd {n k : ℕ} (hn : 2 ≤ n) (ho : Odd n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ (n - 1) / 2) :
    rawBimodalWeight n (2 * (n : ℤ) - 1 - 2 * (k : ℤ)) = 2 * (k : ℝ) := by
  have := Nat.odd_iff.mp ho
  have ha : (2 * (n : ℤ) - 1 - 2 * (k : ℤ)).natAbs = 2 * n - 1 - 2 * k := by omega
  rw [rawBimodalWeight_of_natAbs_gt hn (by rw [bimodalPeakPos_odd hn ho]; omega), ha,
    show 2 * n - 1 - (2 * n - 1 - 2 * k) = 2 * k by omega,
    show 2 * ((2 * k) / 2) = 2 * k by omega]; push_cast; ring

/-- Explicit peak value `\tilde{q}_n(n - 2) = n` for odd `n ≥ 2`. -/
theorem rawBimodalWeight_odd_peak {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) :
    rawBimodalWeight n ((n : ℤ) - 2) = n := by
  have := Nat.odd_iff.mp ho
  simpa [bimodalPeakPos_odd hn ho, Nat.cast_sub (by omega : 2 ≤ n)] using rawBimodalWeight_peak hn

private lemma rawBimodalNat_mono_peak {n a b : ℕ} (hn : 2 ≤ n) (hab : a ≤ b)
    (hb : b ≤ bimodalPeakPos n) : rawBimodalNat n a ≤ rawBimodalNat n b := by
  have hp_ub := (bimodalPeakPos_bounds hn).2.2
  rw [rawBimodalNat_eq_trichotomy hn a, rawBimodalNat_eq_trichotomy hn b]; split_ifs <;> omega

private lemma rawBimodalNat_anti_peak {n a b : ℕ} (hn : 2 ≤ n) (ha : bimodalPeakPos n ≤ a)
    (hab : a ≤ b) : rawBimodalNat n b ≤ rawBimodalNat n a := by
  have hp_lb := (bimodalPeakPos_bounds hn).2.1
  have hL : rawBimodalNat n b = if b = bimodalPeakPos n then n else 2 * ((2 * n - 1 - b) / 2) := by
    rw [rawBimodalNat_eq_trichotomy hn b, ite_eq_right (by omega)]
  have hR : rawBimodalNat n a = if a = bimodalPeakPos n then n else 2 * ((2 * n - 1 - a) / 2) := by
    rw [rawBimodalNat_eq_trichotomy hn a, ite_eq_right (by omega)]
  rw [hL, hR]
  by_cases hb_eq : b = bimodalPeakPos n
  · rw [ite_eq_left hb_eq, ite_eq_left (by omega)]
  · rw [ite_eq_right hb_eq]
    by_cases ha_eq : a = bimodalPeakPos n
    · rw [ite_eq_left ha_eq]
      exact le_trans (Nat.mul_le_mul_left 2 (Nat.div_le_div_right (by omega : 2 * n - 1 - b ≤ n)))
        (Nat.mul_div_le n 2)
    · rw [ite_eq_right ha_eq]; exact Nat.mul_le_mul_left 2 (Nat.div_le_div_right (by omega))

private lemma rawBimodalNat_lt_peak_left {n : ℕ} (hn : 2 ≤ n) :
    rawBimodalNat n (bimodalPeakPos n - 1) < rawBimodalNat n (bimodalPeakPos n) := by
  have hp1 := (bimodalPeakPos_bounds hn).1
  rw [rawBimodalNat_eq_trichotomy hn, rawBimodalNat_eq_trichotomy hn, ite_eq_left (by omega),
    ite_eq_right (by omega), ite_eq_left rfl,
    show bimodalPeakPos n - 1 + 1 = bimodalPeakPos n by omega]
  rcases Nat.even_or_odd n with he | ho
  · rw [bimodalPeakPos_even hn he]; have := Nat.even_iff.mp he; omega
  · rw [bimodalPeakPos_odd hn ho]; have := Nat.odd_iff.mp ho; omega

private lemma rawBimodalNat_lt_peak_right {n : ℕ} (hn : 2 ≤ n) :
    rawBimodalNat n (bimodalPeakPos n + 1) < rawBimodalNat n (bimodalPeakPos n) := by
  rw [rawBimodalNat_eq_trichotomy hn, rawBimodalNat_eq_trichotomy hn,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  let v : ℕ := 2 * n - 1 - (bimodalPeakPos n + 1)
  have hv : 2 * n - 1 - (bimodalPeakPos n + 1) = v := rfl
  rw [hv]; rcases Nat.even_or_odd n with he | ho
  · rw [bimodalPeakPos_even hn he] at hv; have := Nat.even_iff.mp he; omega
  · rw [bimodalPeakPos_odd hn ho] at hv; have := Nat.odd_iff.mp ho; omega

/-- Step classification of `rawBimodalWeight n` on `[0, bimodalPeakPos n)`: each unit step either
increases by at least `1` or is a flat step starting at an odd integer. -/
theorem rawBimodalWeight_step_lt_peak {n : ℕ} (hn : 2 ≤ n) {k : ℤ}
    (hk0 : 0 ≤ k) (hkp : k < bimodalPeakPos n) :
    rawBimodalWeight n k + 1 ≤ rawBimodalWeight n (k + 1) ∨
      (rawBimodalWeight n k = rawBimodalWeight n (k + 1) ∧ Odd k) := by
  lift k to ℕ using hk0; rw [Nat.cast_lt] at hkp
  have hp_ub := (bimodalPeakPos_bounds hn).2.2
  rw [rawBimodalWeight_eq_natCast hn, rawBimodalWeight_eq_natCast hn, Int.natAbs_natCast,
    show ((k : ℤ) + 1).natAbs = k + 1 by omega]
  have hnat : rawBimodalNat n k + 1 ≤ rawBimodalNat n (k + 1) ∨
      (rawBimodalNat n k = rawBimodalNat n (k + 1) ∧ k % 2 = 1) := by
    rw [rawBimodalNat_eq_trichotomy hn k, rawBimodalNat_eq_trichotomy hn (k + 1), ite_eq_left hkp]
    split_ifs <;> omega
  rcases hnat with hlt | ⟨heq, hmod⟩
  · left; exact_mod_cast hlt
  · right; exact ⟨by exact_mod_cast heq, Int.odd_iff.mpr (by omega)⟩

/-- Step classification of `rawBimodalWeight n` on `[bimodalPeakPos n, 2n - 3]`: each unit step
either decreases by at least `1` or is a flat step starting at an even integer. -/
theorem rawBimodalWeight_step_ge_peak {n : ℕ} (hn : 2 ≤ n) {k : ℤ}
    (hkp : (bimodalPeakPos n : ℤ) ≤ k) (hk2 : k ≤ 2 * (n : ℤ) - 3) :
    rawBimodalWeight n (k + 1) + 1 ≤ rawBimodalWeight n k ∨
      (rawBimodalWeight n (k + 1) = rawBimodalWeight n k ∧ Even k) := by
  have hk0 : 0 ≤ k := le_trans (Nat.cast_nonneg _) hkp
  lift k to ℕ using hk0; rw [Nat.cast_le] at hkp
  rw [rawBimodalWeight_eq_natCast hn, rawBimodalWeight_eq_natCast hn,
    Int.natAbs_natCast, show ((k : ℤ) + 1).natAbs = k + 1 by omega]
  rcases eq_or_lt_of_le hkp with rfl | hk_gt
  · left; exact_mod_cast rawBimodalNat_lt_peak_right hn
  · rw [rawBimodalNat_eq_trichotomy hn k, rawBimodalNat_eq_trichotomy hn (k + 1),
      ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
    let v : ℕ := 2 * n - 1 - (k + 1)
    have hv1 : 2 * n - 1 - (k + 1) = v := rfl
    rw [hv1, show 2 * n - 1 - k = v + 1 by omega]
    have hnat : 2 * (v / 2) + 1 ≤ 2 * ((v + 1) / 2) ∨
        (2 * (v / 2) = 2 * ((v + 1) / 2) ∧ k % 2 = 0) := by omega
    rcases hnat with hlt | ⟨heq, hmod⟩
    · left; exact_mod_cast hlt
    · right; exact ⟨by exact_mod_cast heq, Int.even_iff.mpr (by omega)⟩

private lemma rawBimodalWeight_eq_zero_outside (n : ℕ) {m : ℤ}
    (hm : m ∉ Finset.Icc (-(2 * (n : ℤ) + 1)) (2 * (n : ℤ) + 1)) :
    rawBimodalWeight n m = 0 := by
  rw [Finset.mem_Icc] at hm
  by_cases hn : n ≤ 1
  · rw [rawBimodalWeight_def, ite_eq_left hn, ite_eq_right (by omega)]
  · refine rawBimodalWeight_eq_zero_of_gt (by omega) ?_
    rw [Int.abs_eq_natAbs]; omega

/-- Every `rawBimodalWeight n` is summable over `ℤ`. -/
theorem summable_rawBimodalWeight (n : ℕ) : Summable (rawBimodalWeight n) :=
  summable_of_ne_finset_zero fun _ hm ↦ rawBimodalWeight_eq_zero_outside n hm

/-- Normalization constant `C_n = ∑_{m ∈ ℤ} \tilde{q}_n(m)` of `discreteBimodalPMF n`. -/
noncomputable def bimodalNormConst (n : ℕ) : ℝ := ∑' m : ℤ, rawBimodalWeight n m
theorem bimodalNormConst_def (n : ℕ) :
    bimodalNormConst n = ∑' m : ℤ, rawBimodalWeight n m := (rfl)

/-- For `2 ≤ n`, the normalization constant `bimodalNormConst n` is strictly positive. -/
theorem bimodalNormConst_pos {n : ℕ} (hn : 2 ≤ n) : 0 < bimodalNormConst n := by
  rw [bimodalNormConst_def, tsum_eq_sum fun m hm ↦ rawBimodalWeight_eq_zero_outside n hm]
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(2 * (n : ℤ) + 1)) (2 * (n : ℤ) + 1) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  linarith [rawBimodalWeight_zero hn,
    Finset.single_le_sum (fun m _ ↦ rawBimodalWeight_nonneg n m) h0]

/-- Symmetric discrete bimodal probability mass function `q_n` on `ℤ`: uniform on `{-1, 1}` for
`n ≤ 1`, and `rawBimodalWeight n m / bimodalNormConst n` for `n ≥ 2`. -/
noncomputable def discreteBimodalPMF (n : ℕ) (m : ℤ) : ℝ :=
  if n ≤ 1 then (if m = -1 ∨ m = 1 then (2 : ℝ)⁻¹ else 0)
  else rawBimodalWeight n m / bimodalNormConst n
theorem discreteBimodalPMF_def (n : ℕ) (m : ℤ) :
    discreteBimodalPMF n m =
      if n ≤ 1 then (if m = -1 ∨ m = 1 then (2 : ℝ)⁻¹ else 0)
      else rawBimodalWeight n m / bimodalNormConst n := (rfl)
@[simp, grind =] theorem discreteBimodalPMF_one (m : ℤ) :
    discreteBimodalPMF 1 m = if m = -1 ∨ m = 1 then (2 : ℝ)⁻¹ else 0 := by
  simp [discreteBimodalPMF_def]

/-- Evaluation of `discreteBimodalPMF n` for `2 ≤ n`. -/
theorem discreteBimodalPMF_of_two_le {n : ℕ} (hn : 2 ≤ n) (m : ℤ) :
    discreteBimodalPMF n m = rawBimodalWeight n m / bimodalNormConst n := by
  rw [discreteBimodalPMF_def, ite_eq_right (by omega)]

/-- For `1 ≤ n`, `discreteBimodalPMF n` is a discrete probability mass function on `ℤ`. -/
theorem isDiscretePMF_discreteBimodalPMF {n : ℕ} (hn : 1 ≤ n) :
    IsDiscretePMF (discreteBimodalPMF n) := by
  rw [isDiscretePMF_iff]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨fun m ↦ by rw [discreteBimodalPMF_one]; split_ifs <;> positivity, ?_⟩
    have hsum : HasSum (discreteBimodalPMF 1)
        (∑ m ∈ ({-1, 1} : Finset ℤ), discreteBimodalPMF 1 m) :=
      hasSum_sum_of_ne_finset_zero fun m hm ↦ by
        rw [Finset.mem_insert, Finset.mem_singleton] at hm
        rw [discreteBimodalPMF_one, ite_eq_right hm]
    have hval : ∑ m ∈ ({-1, 1} : Finset ℤ), discreteBimodalPMF 1 m = 1 := by
      rw [Finset.sum_pair (by omega), discreteBimodalPMF_one, discreteBimodalPMF_one]; norm_num
    exact hval ▸ hsum
  · have hc_pos : 0 < bimodalNormConst n := bimodalNormConst_pos hn2
    have heq : discreteBimodalPMF n = fun m ↦ rawBimodalWeight n m / bimodalNormConst n :=
      funext (discreteBimodalPMF_of_two_le hn2)
    refine ⟨fun m ↦ (discreteBimodalPMF_of_two_le hn2 m).symm ▸
      div_nonneg (rawBimodalWeight_nonneg n m) hc_pos.le, ?_⟩
    rw [heq, ((summable_rawBimodalWeight n).div_const (bimodalNormConst n)).hasSum_iff,
      tsum_div_const, ← bimodalNormConst_def, div_self hc_pos.ne']

/-- Every `discreteBimodalPMF n` is symmetric about `0` (`Function.Even`). -/
theorem even_discreteBimodalPMF (n : ℕ) : (discreteBimodalPMF n).Even := fun m ↦ by
  by_cases hn : n ≤ 1
  · simp only [discreteBimodalPMF_def, ite_eq_left hn]; split_ifs <;> (first | rfl | omega)
  · rw [discreteBimodalPMF_of_two_le (by omega), discreteBimodalPMF_of_two_le (by omega),
      even_rawBimodalWeight n m]

/-- For `2 ≤ n` and `|m| > 2n - 3`, `discreteBimodalPMF n m = 0`. -/
theorem discreteBimodalPMF_eq_zero_of_two_le_gt {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm : 2 * (n : ℤ) - 3 < |m|) : discreteBimodalPMF n m = 0 := by
  rw [discreteBimodalPMF_of_two_le hn, rawBimodalWeight_eq_zero_of_gt hn hm, zero_div]

/-- For `2 ≤ n` and `|m| ≤ 2n - 3`, `discreteBimodalPMF n m` is strictly positive. -/
theorem discreteBimodalPMF_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm : |m| ≤ 2 * (n : ℤ) - 3) : 0 < discreteBimodalPMF n m := by
  rw [discreteBimodalPMF_of_two_le hn]
  exact div_pos (rawBimodalWeight_pos_of_le hn hm) (bimodalNormConst_pos hn)

/-- For `1 ≤ n` and `|m| > 2n`, `discreteBimodalPMF n m = 0`. -/
theorem discreteBimodalPMF_eq_zero_of_gt {n : ℕ} (hn : 1 ≤ n) {m : ℤ}
    (hm : (2 * n : ℤ) < |m|) : discreteBimodalPMF n m = 0 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [discreteBimodalPMF_one, ite_eq_right]; rintro (rfl | rfl) <;> norm_num at hm
  · refine discreteBimodalPMF_eq_zero_of_two_le_gt hn2 ?_; rw [Int.abs_eq_natAbs] at hm ⊢; omega

/-- Every `discreteBimodalPMF n` has finite support on `ℤ`. -/
theorem support_discreteBimodalPMF_finite (n : ℕ) :
    (Function.support (discreteBimodalPMF n)).Finite := by
  refine (Set.finite_Icc (-(2 * (n : ℤ) + 1)) (2 * (n : ℤ) + 1)).subset fun m hm ↦ ?_
  rw [Function.mem_support] at hm
  by_contra hnot; rw [Set.mem_Icc] at hnot
  by_cases hn : n ≤ 1
  · rw [discreteBimodalPMF_def, ite_eq_left hn, ite_eq_right (by omega)] at hm; exact hm rfl
  · refine hm (discreteBimodalPMF_eq_zero_of_gt (by omega) ?_); rw [Int.abs_eq_natAbs]; omega

/-- On `[0, bimodalPeakPos n]`, `discreteBimodalPMF n` is nondecreasing. -/
theorem discreteBimodalPMF_mono_nonneg {n : ℕ} (hn : 1 ≤ n) {i j : ℤ}
    (hi : 0 ≤ i) (hij : i ≤ j) (hj : j ≤ bimodalPeakPos n) :
    discreteBimodalPMF n i ≤ discreteBimodalPMF n j := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [bimodalPeakPos_one] at hj
    by_cases hj1 : j = 1
    · subst hj1; rw [discreteBimodalPMF_one, discreteBimodalPMF_one, ite_eq_left (Or.inr rfl)]
      split_ifs <;> norm_num
    · rw [show i = 0 by omega, show j = 0 by omega]
  · lift j to ℕ using le_trans hi hij; lift i to ℕ using hi
    rw [discreteBimodalPMF_of_two_le hn2, discreteBimodalPMF_of_two_le hn2,
      rawBimodalWeight_eq_natCast hn2, rawBimodalWeight_eq_natCast hn2,
      Int.natAbs_natCast, Int.natAbs_natCast]
    refine div_le_div_of_nonneg_right ?_ (bimodalNormConst_pos hn2).le
    exact_mod_cast rawBimodalNat_mono_peak hn2 (Int.ofNat_le.mp hij) (Int.ofNat_le.mp hj)

/-- On `[bimodalPeakPos n, ∞)`, `discreteBimodalPMF n` is nonincreasing. -/
theorem discreteBimodalPMF_anti_peak {n : ℕ} (hn : 1 ≤ n) {i j : ℤ}
    (hi : (bimodalPeakPos n : ℤ) ≤ i) (hij : i ≤ j) :
    discreteBimodalPMF n j ≤ discreteBimodalPMF n i := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [bimodalPeakPos_one] at hi
    by_cases hi1 : i = 1
    · subst hi1; rw [discreteBimodalPMF_one, discreteBimodalPMF_one, ite_eq_left (Or.inr rfl)]
      split_ifs <;> norm_num
    · rw [discreteBimodalPMF_one, discreteBimodalPMF_one,
        ite_eq_right (by omega), ite_eq_right (by omega)]
  · have hi0 : 0 ≤ i := le_trans (Nat.cast_nonneg _) hi
    lift j to ℕ using le_trans hi0 hij; lift i to ℕ using hi0
    rw [discreteBimodalPMF_of_two_le hn2, discreteBimodalPMF_of_two_le hn2,
      rawBimodalWeight_eq_natCast hn2, rawBimodalWeight_eq_natCast hn2,
      Int.natAbs_natCast, Int.natAbs_natCast]
    refine div_le_div_of_nonneg_right ?_ (bimodalNormConst_pos hn2).le
    exact_mod_cast rawBimodalNat_anti_peak hn2 (Int.ofNat_le.mp hi) (Int.ofNat_le.mp hij)

/-- Every value of `discreteBimodalPMF n` is bounded above by its peak value at
`bimodalPeakPos n`. -/
theorem discreteBimodalPMF_le_peak {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    discreteBimodalPMF n m ≤ discreteBimodalPMF n (bimodalPeakPos n) := by
  have hev : discreteBimodalPMF n |m| = discreteBimodalPMF n m := by
    rcases le_total 0 m with hm | hm
    · rw [abs_of_nonneg hm]
    · rw [abs_of_nonpos hm, even_discreteBimodalPMF n m]
  rw [← hev]
  rcases le_total |m| (bimodalPeakPos n : ℤ) with hle | hge
  · exact discreteBimodalPMF_mono_nonneg hn (abs_nonneg m) hle le_rfl
  · exact discreteBimodalPMF_anti_peak hn le_rfl hge

private lemma discreteBimodalPMF_lt_peak_neighbors {n : ℕ} (hn : 1 ≤ n) :
    discreteBimodalPMF n ((bimodalPeakPos n : ℤ) - 1) <
        discreteBimodalPMF n (bimodalPeakPos n) ∧
      discreteBimodalPMF n ((bimodalPeakPos n : ℤ) + 1) <
        discreteBimodalPMF n (bimodalPeakPos n) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [bimodalPeakPos_one, discreteBimodalPMF_one]
  · have hp_pos : 1 ≤ bimodalPeakPos n := bimodalPeakPos_pos (by omega)
    have hc_pos : 0 < bimodalNormConst n := bimodalNormConst_pos hn2
    simp only [discreteBimodalPMF_of_two_le hn2, rawBimodalWeight_eq_natCast hn2,
      Int.natAbs_natCast,
      show ((bimodalPeakPos n : ℤ) - 1).natAbs = bimodalPeakPos n - 1 by omega,
      show ((bimodalPeakPos n : ℤ) + 1).natAbs = bimodalPeakPos n + 1 by omega]
    exact ⟨div_lt_div_of_pos_right (by exact_mod_cast rawBimodalNat_lt_peak_left hn2) hc_pos,
      div_lt_div_of_pos_right (by exact_mod_cast rawBimodalNat_lt_peak_right hn2) hc_pos⟩

private lemma Icc_eq_singleton_of_plateau {f : ℤ → ℝ} {m x₀ : ℤ} {k : ℕ}
    (hx : x₀ ∈ Set.Icc m (m + k)) (hplat : ∀ j ∈ Set.Icc m (m + k), f j = f m)
    (hL : f (x₀ - 1) < f x₀) (hR : f (x₀ + 1) < f x₀) : Set.Icc m (m + k) = {x₀} := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain rfl : m = x₀ := le_antisymm hx1 (by
    by_contra h; linarith [hplat x₀ ⟨hx1, hx2⟩, hplat (x₀ - 1) ⟨by omega, by omega⟩, hL])
  obtain rfl : k = 0 := by
    by_contra h; linarith [hplat m ⟨hx1, hx2⟩, hplat (m + 1) ⟨by omega, by omega⟩, hR]
  simp

/-- For `1 ≤ n`, the discrete modes of `discreteBimodalPMF n` are precisely the two singletons
`{-(bimodalPeakPos n : ℤ)}` and `{(bimodalPeakPos n : ℤ)}`. -/
theorem discreteModes_discreteBimodalPMF {n : ℕ} (hn : 1 ≤ n) :
    discreteModes (discreteBimodalPMF n) =
      {{-(bimodalPeakPos n : ℤ)}, {(bimodalPeakPos n : ℤ)}} := by
  set q := discreteBimodalPMF n
  set p₀ : ℤ := (bimodalPeakPos n : ℤ)
  have hp₀_pos : 0 < p₀ := Int.natCast_pos.mpr (bimodalPeakPos_pos hn)
  have heven : q.Even := even_discreteBimodalPMF n
  obtain ⟨hlt_l, hlt_r⟩ := discreteBimodalPMF_lt_peak_neighbors hn
  have hlt_nl : q (-p₀ - 1) < q (-p₀) := by
    rw [show -p₀ - 1 = -(p₀ + 1) by ring, heven (p₀ + 1), heven p₀]; exact hlt_r
  have hlt_nr : q (-p₀ + 1) < q (-p₀) := by
    rw [show -p₀ + 1 = -(p₀ - 1) by ring, heven (p₀ - 1), heven p₀]; exact hlt_l
  have hmono_neg : ∀ ⦃i j : ℤ⦄, i ≤ j → j ≤ -p₀ → q i ≤ q j := fun i j hij hj ↦ by
    rw [← heven i, ← heven j]; exact discreteBimodalPMF_anti_peak hn (by omega) (by omega)
  have hanti_neg : ∀ ⦃i j : ℤ⦄, -p₀ ≤ i → i ≤ j → j ≤ 0 → q j ≤ q i := fun i j hi hij hj ↦ by
    rw [← heven i, ← heven j]
    exact discreteBimodalPMF_mono_nonneg hn (by omega) (by omega) (by omega)
  ext s; rw [mem_discreteModes_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rw [isDiscreteMode_iff]; rintro ⟨m, k, rfl, hleft, hplat, hright⟩
    have h1 : ¬ (m + k < -p₀) := fun h ↦ (not_le_of_gt hright) (hmono_neg (by omega) (by omega))
    have h2 : ¬ (-p₀ < m ∧ m ≤ 0) := fun ⟨a, b⟩ ↦
      (not_le_of_gt hleft) (hanti_neg (by omega) (by omega) b)
    have h3 : ¬ (0 ≤ m + k ∧ m + k < p₀) := fun ⟨a, b⟩ ↦
      (not_le_of_gt hright) (discreteBimodalPMF_mono_nonneg hn a (by omega) (by omega))
    have h4 : ¬ (p₀ < m) := fun h ↦
      (not_le_of_gt hleft) (discreteBimodalPMF_anti_peak hn (by omega) (by omega))
    rcases le_or_gt m (-p₀) with hm_le | hm_gt
    · exact Or.inl (Icc_eq_singleton_of_plateau ⟨hm_le, by omega⟩ hplat hlt_nl hlt_nr)
    · exact Or.inr (Icc_eq_singleton_of_plateau ⟨by omega, by omega⟩ hplat hlt_l hlt_r)
  · rintro (rfl | rfl)
    · exact isDiscreteMode_singleton_iff.mpr ⟨hlt_nl, hlt_nr⟩
    · exact isDiscreteMode_singleton_iff.mpr ⟨hlt_l, hlt_r⟩

/-- For `1 ≤ n`, `discreteBimodalPMF n` is bimodal (`2`-modal). -/
theorem isDiscreteNModal_discreteBimodalPMF {n : ℕ} (hn : 1 ≤ n) :
    IsDiscreteNModal 2 (discreteBimodalPMF n) := by
  have hp_pos : 0 < bimodalPeakPos n := bimodalPeakPos_pos hn
  rw [← Finset.card_pair (by omega : -(bimodalPeakPos n : ℤ) ≠ (bimodalPeakPos n : ℤ))]
  refine isDiscreteNModal_of_singletons ?_; rw [discreteModes_discreteBimodalPMF hn]; simp

end DiscreteBimodalPMF

/-! ### 3. Backward Finite Difference `discreteDiff` and Convolution Mode Count -/

section DiscreteDiffAndConvolution

/-- Backward finite-difference operator `(D p)(m) = p(m) - p(m - 1)` on `ℤ → ℝ`. -/
def discreteDiff (p : ℤ → ℝ) (m : ℤ) : ℝ := p m - p (m - 1)
theorem discreteDiff_def (p : ℤ → ℝ) : discreteDiff p = fun m : ℤ ↦ p m - p (m - 1) := (rfl)
@[simp, grind =] theorem discreteDiff_apply (p : ℤ → ℝ) (m : ℤ) :
    discreteDiff p m = p m - p (m - 1) := (rfl)

/-- For an even sequence `p : ℤ → ℝ`, `discreteDiff p m = -discreteDiff p (1 - m)`. -/
theorem discreteDiff_of_even {p : ℤ → ℝ} (hp : p.Even) (m : ℤ) :
    discreteDiff p m = -discreteDiff p (1 - m) := by
  rw [discreteDiff_apply, discreteDiff_apply, show (1 - m) - 1 = -m by omega,
    ← hp m, ← hp (m - 1), show -(m - 1) = 1 - m by omega]; ring

/-- Backward finite difference commutes with discrete convolution on the first factor:
`D(p * q)(m) = ((D p) * q)(m)` for nonnegative summable sequences `p, q : ℤ → ℝ`. -/
theorem discreteDiff_intConv {p q : ℤ → ℝ} (hp : Summable p) (hq : Summable q)
    (hp0 : ∀ k, 0 ≤ p k) (hq0 : ∀ k, 0 ≤ q k) (m : ℤ) :
    discreteDiff (intConv p q) m = intConv (discreteDiff p) q m := by
  have hs1 := summable_mul_sub_of_nonneg hp hq hp0 hq0 m
  have hs2 := summable_mul_sub_of_nonneg hp hq hp0 hq0 (m - 1)
  have hs2' : Summable (fun k : ℤ ↦ p (k - 1) * q (m - k)) :=
    ((Equiv.subRight (1 : ℤ)).summable_iff.mpr hs2).congr fun k ↦ by
      simp only [Function.comp_apply, Equiv.subRight_apply]
      rw [show m - 1 - (k - 1) = m - k by ring]
  have hshift : ∑' k : ℤ, p k * q (m - 1 - k) = ∑' k : ℤ, p (k - 1) * q (m - k) := by
    rw [← (Equiv.subRight (1 : ℤ)).tsum_eq (fun j : ℤ ↦ p j * q (m - 1 - j))]
    refine tsum_congr fun k ↦ ?_
    simp only [Equiv.subRight_apply]; rw [show m - 1 - (k - 1) = m - k by ring]
  rw [discreteDiff_apply, intConv_apply, intConv_apply, intConv_apply, hshift, ← hs1.tsum_sub hs2']
  exact tsum_congr fun k ↦ by rw [discreteDiff_apply, sub_mul]

/-- Backward finite difference of `discreteLogConcavePMF n` (`n ≥ 2`): a positive impulse at
`-(n - 2)` and a negative impulse at `n - 1`. -/
theorem discreteDiff_discreteLogConcavePMF {n : ℕ} (hn : 2 ≤ n) (l : ℤ) :
    discreteDiff (discreteLogConcavePMF n) l =
      if l = -((n : ℤ) - 2) then (2 * (n : ℝ) - 3)⁻¹
      else if l = (n : ℤ) - 1 then -(2 * (n : ℝ) - 3)⁻¹ else 0 := by
  rw [discreteDiff_apply, discreteLogConcavePMF_of_two_le hn, discreteLogConcavePMF_of_two_le hn]
  by_cases hl1 : l = -((n : ℤ) - 2)
  · rw [ite_eq_left hl1, ite_eq_left (by omega), ite_eq_right (by omega), sub_zero]
  · rw [ite_eq_right hl1]
    by_cases hl2 : l = (n : ℤ) - 1
    · rw [ite_eq_left hl2, ite_eq_right (by omega), ite_eq_left (by omega), zero_sub]
    · rw [ite_eq_right hl2]
      by_cases hI : -((n : ℤ) - 2) ≤ l ∧ l ≤ (n : ℤ) - 2
      · rw [ite_eq_left hI, ite_eq_left (by omega), sub_self]
      · rw [ite_eq_right hI, ite_eq_right (by omega), sub_self]

/-- Explicit two-point telescoping formula for `D(p_n * q_n)(m)` when `2 ≤ n`. -/
theorem discreteDiff_intConv_discreteLogConcavePMF {n : ℕ} (hn : 2 ≤ n) (m : ℤ) :
    discreteDiff (intConv (discreteLogConcavePMF n) (discreteBimodalPMF n)) m =
      (discreteBimodalPMF n (m + n - 2) - discreteBimodalPMF n (m - n + 1)) /
        (2 * (n : ℝ) - 3) := by
  have hp := isDiscretePMF_discreteLogConcavePMF (n := n) (by omega)
  have hq := isDiscretePMF_discreteBimodalPMF (n := n) (by omega)
  rw [discreteDiff_intConv hp.summable hq.summable hp.nonneg hq.nonneg, intConv_apply]
  let a : ℤ := -((n : ℤ) - 2)
  let b : ℤ := (n : ℤ) - 1
  have hab : a ≠ b := by omega
  rw [tsum_eq_sum (s := ({a, b} : Finset ℤ)) fun l hl ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    rw [discreteDiff_discreteLogConcavePMF hn, ite_eq_right hl.1, ite_eq_right hl.2, zero_mul]]
  rw [Finset.sum_pair hab, discreteDiff_discreteLogConcavePMF hn,
    discreteDiff_discreteLogConcavePMF hn, ite_eq_left rfl, ite_eq_right hab.symm,
    ite_eq_left rfl, show m - a = m + n - 2 by dsimp [a]; ring,
    show m - b = m - n + 1 by dsimp [b]; ring]; ring

/-- The discrete convolution `intConv (discreteLogConcavePMF n) (discreteBimodalPMF n)` is
symmetric about `0` (`Function.Even`). -/
theorem even_intConv_discreteLogConcave_bimodal (n : ℕ) :
    (intConv (discreteLogConcavePMF n) (discreteBimodalPMF n)).Even :=
  intConv_neg (even_discreteLogConcavePMF n) (even_discreteBimodalPMF n)

/-- Symmetry of the backward finite difference of `p_n * q_n`:
`D(p_n * q_n)(m) = -D(p_n * q_n)(1 - m)`. -/
theorem discreteDiff_intConv_symm (n : ℕ) (m : ℤ) :
    discreteDiff (intConv (discreteLogConcavePMF n) (discreteBimodalPMF n)) m =
      -discreteDiff (intConv (discreteLogConcavePMF n) (discreteBimodalPMF n)) (1 - m) :=
  discreteDiff_of_even (even_intConv_discreteLogConcave_bimodal n) m

/-- For `2 ≤ n` and `m > 3n - 4`, `D(p_n * q_n)(m) = 0`. -/
theorem discreteDiff_intConv_eq_zero_of_gt {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm : 3 * (n : ℤ) - 4 < m) :
    discreteDiff (intConv (discreteLogConcavePMF n) (discreteBimodalPMF n)) m = 0 := by
  rw [discreteDiff_intConv_discreteLogConcavePMF hn,
    discreteBimodalPMF_eq_zero_of_two_le_gt hn (by rw [abs_of_nonneg (by omega)]; omega),
    discreteBimodalPMF_eq_zero_of_two_le_gt hn (by rw [abs_of_nonneg (by omega)]; omega),
    sub_self, zero_div]

/-- For `2 ≤ n` and `n - 1 < m ≤ 3n - 4`, `D(p_n * q_n)(m) < 0`. -/
theorem discreteDiff_intConv_neg_of_Ioc {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm1 : (n : ℤ) - 1 < m) (hm2 : m ≤ 3 * (n : ℤ) - 4) :
    discreteDiff (intConv (discreteLogConcavePMF n) (discreteBimodalPMF n)) m < 0 := by
  rw [discreteDiff_intConv_discreteLogConcavePMF hn,
    discreteBimodalPMF_eq_zero_of_two_le_gt hn (by rw [abs_of_nonneg (by omega)]; omega),
    zero_sub, neg_div]
  have hpos := discreteBimodalPMF_pos_of_two_le hn
    (m := m - n + 1) (by rw [abs_of_nonneg (by omega)]; omega)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact neg_neg_of_pos (div_pos hpos (by linarith))

private lemma rawBimodalWeight_diff_pos_Icc {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ (n : ℤ) - 1) :
    rawBimodalWeight n (m + n - 2) - rawBimodalWeight n (m - n + 1) =
      if Even (m + n - 1) then 1 else -1 := by
  lift m to ℕ using (by omega)
  obtain ⟨_, hp_lb, hp_ub⟩ := bimodalPeakPos_bounds hn
  rw [rawBimodalWeight_eq_natCast hn, rawBimodalWeight_eq_natCast hn,
    show ((m : ℤ) + n - 2).natAbs = m + n - 2 by omega,
    show ((m : ℤ) - n + 1).natAbs = n - 1 - m by omega]
  have hint : (rawBimodalNat n (m + n - 2) : ℤ) - (rawBimodalNat n (n - 1 - m) : ℤ) =
      if ((m : ℤ) + n - 1) % 2 = 0 then 1 else -1 := by
    rw [rawBimodalNat_eq_trichotomy hn (m + n - 2), rawBimodalNat_eq_trichotomy hn (n - 1 - m),
      ite_eq_right (by omega)]
    let u : ℕ := n + 1 - m
    let w : ℕ := n - m
    rw [show 2 * n - 1 - (m + n - 2) = u by omega, show n - 1 - m + 1 = w by omega]
    rcases Nat.even_or_odd n with he | ho
    · rw [bimodalPeakPos_even hn he]; have := Nat.even_iff.mp he; split_ifs <;> omega
    · rw [bimodalPeakPos_odd hn ho]; have := Nat.odd_iff.mp ho; split_ifs <;> omega
  by_cases hE : Even ((m : ℤ) + n - 1)
  · rw [ite_eq_left hE]; rw [ite_eq_left (Int.even_iff.mp hE)] at hint; exact_mod_cast hint
  · rw [ite_eq_right hE]; rw [ite_eq_right (mt Int.even_iff.mpr hE)] at hint; exact_mod_cast hint

/-- Exact unit-alternating formula for `D(p_n * q_n)(m)` on `{-(n - 2), ..., n - 1}` (`2 ≤ n`):
equal to `± ((2n - 3) C_n)⁻¹` according to the parity of `m + n - 1`. -/
theorem discreteDiff_intConv_eq_of_Icc {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm1 : -((n : ℤ) - 2) ≤ m) (hm2 : m ≤ (n : ℤ) - 1) :
    discreteDiff (intConv (discreteLogConcavePMF n) (discreteBimodalPMF n)) m =
      (if Even (m + n - 1) then (1 : ℝ) else -1) / ((2 * (n : ℝ) - 3) * bimodalNormConst n) := by
  have helper : ∀ k : ℤ, 1 ≤ k → k ≤ (n : ℤ) - 1 →
      discreteDiff (intConv (discreteLogConcavePMF n) (discreteBimodalPMF n)) k =
        (if Even (k + n - 1) then (1 : ℝ) else -1) /
          ((2 * (n : ℝ) - 3) * bimodalNormConst n) := fun k hk1 hk2 ↦ by
    rw [discreteDiff_intConv_discreteLogConcavePMF hn, discreteBimodalPMF_of_two_le hn,
      discreteBimodalPMF_of_two_le hn, ← sub_div, rawBimodalWeight_diff_pos_Icc hn hk1 hk2,
      div_div, mul_comm (bimodalNormConst n)]
  rcases le_or_gt 1 m with hm_pos | hm_nonpos
  · exact helper m hm_pos hm2
  · rw [discreteDiff_intConv_symm n m, helper (1 - m) (by omega) (by omega), ← neg_div]
    congr 1
    have hpar : Even (m + n - 1) ↔ ¬ Even ((1 - m) + n - 1) := by
      rw [Int.even_iff, Int.even_iff]; omega
    by_cases hE : Even (m + n - 1)
    · rw [ite_eq_left hE, ite_eq_right (hpar.mp hE), neg_neg]
    · rw [ite_eq_right hE, ite_eq_left (not_not.mp (mt hpar.mpr hE))]

private lemma bimodal_denom_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (2 * (n : ℝ) - 3) * bimodalNormConst n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos (by linarith) (bimodalNormConst_pos hn)

/-- On `{-(n - 2), ..., n - 1}` (`2 ≤ n`), `0 < D(p_n * q_n)(m)` iff `Even (m + n - 1)`. -/
theorem discreteDiff_intConv_pos_iff_of_Icc {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm1 : -((n : ℤ) - 2) ≤ m) (hm2 : m ≤ (n : ℤ) - 1) :
    0 < discreteDiff (intConv (discreteLogConcavePMF n) (discreteBimodalPMF n)) m ↔
      Even (m + n - 1) := by
  rw [discreteDiff_intConv_eq_of_Icc hn hm1 hm2, div_pos_iff_of_pos_right (bimodal_denom_pos hn)]
  split_ifs with hE <;> simp [hE]

/-- On `{-(n - 2), ..., n - 1}` (`2 ≤ n`), `D(p_n * q_n)(m) < 0` iff `Odd (m + n - 1)`. -/
theorem discreteDiff_intConv_neg_iff_of_Icc {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm1 : -((n : ℤ) - 2) ≤ m) (hm2 : m ≤ (n : ℤ) - 1) :
    discreteDiff (intConv (discreteLogConcavePMF n) (discreteBimodalPMF n)) m < 0 ↔
      Odd (m + n - 1) := by
  have hden := bimodal_denom_pos hn
  rw [discreteDiff_intConv_eq_of_Icc hn hm1 hm2, div_neg_iff]
  have hnot : ¬ (0 < (if Even (m + n - 1) then (1 : ℝ) else -1) ∧
      (2 * (n : ℝ) - 3) * bimodalNormConst n < 0) := fun ⟨_, h⟩ ↦ not_lt_of_gt hden h
  simp only [hnot, false_or, hden, and_true, ← Int.not_even_iff_odd]
  split_ifs with hE <;> simp [hE]

/-- For `2 ≤ n` and `-3n + 5 ≤ m ≤ -(n - 1)`, `0 < D(p_n * q_n)(m)`. -/
theorem discreteDiff_intConv_pos_of_Icc_left {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm1 : -3 * (n : ℤ) + 5 ≤ m) (hm2 : m ≤ -((n : ℤ) - 1)) :
    0 < discreteDiff (intConv (discreteLogConcavePMF n) (discreteBimodalPMF n)) m := by
  rw [discreteDiff_intConv_symm n m, neg_pos]
  exact discreteDiff_intConv_neg_of_Ioc hn (by omega) (by omega)

/-- For `2 ≤ n` and `m ≤ -3n + 4`, `D(p_n * q_n)(m) = 0`. -/
theorem discreteDiff_intConv_eq_zero_of_lt {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm : m ≤ -3 * (n : ℤ) + 4) :
    discreteDiff (intConv (discreteLogConcavePMF n) (discreteBimodalPMF n)) m = 0 := by
  rw [discreteDiff_intConv_symm n m, discreteDiff_intConv_eq_zero_of_gt hn (by omega), neg_zero]

private lemma intConv_one_eval (m : ℤ) :
    intConv (discreteLogConcavePMF 1) (discreteBimodalPMF 1) m =
      if m = 0 then (3 : ℝ)⁻¹ else if -2 ≤ m ∧ m ≤ 2 then (6 : ℝ)⁻¹ else 0 := by
  rw [intConv_comm, intConv_apply,
    tsum_eq_sum (s := ({-1, 1} : Finset ℤ)) fun k hk ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [discreteBimodalPMF_one, ite_eq_right (not_or.mpr hk), zero_mul],
    Finset.sum_pair (by omega), discreteBimodalPMF_one, discreteBimodalPMF_one,
    discreteLogConcavePMF_one, discreteLogConcavePMF_one]
  split_ifs <;> (first | (norm_num; done) | omega)

/-- Strict peak-valley inequalities at each of the `n` mode positions
`-n + 2i + 1` (`0 ≤ i < n`) of `p_n * q_n`. -/
theorem intConv_discreteLogConcave_bimodal_lt_peak {n i : ℕ} (hn : 1 ≤ n) (hi : i < n) :
    intConv (discreteLogConcavePMF n) (discreteBimodalPMF n) (-(n : ℤ) + 2 * (i : ℤ)) <
        intConv (discreteLogConcavePMF n) (discreteBimodalPMF n) (-(n : ℤ) + 2 * (i : ℤ) + 1) ∧
      intConv (discreteLogConcavePMF n) (discreteBimodalPMF n) (-(n : ℤ) + 2 * (i : ℤ) + 2) <
        intConv (discreteLogConcavePMF n) (discreteBimodalPMF n)
          (-(n : ℤ) + 2 * (i : ℤ) + 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · obtain rfl : i = 0 := by omega
    simp only [intConv_one_eval]; norm_num
  · set x : ℤ := -(n : ℤ) + 2 * (i : ℤ) + 1
    have hL : 0 < discreteDiff (intConv (discreteLogConcavePMF n) (discreteBimodalPMF n)) x := by
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · exact discreteDiff_intConv_pos_of_Icc_left hn2 (by dsimp [x]; omega) (by dsimp [x]; omega)
      · rw [discreteDiff_intConv_pos_iff_of_Icc hn2 (by dsimp [x]; omega) (by dsimp [x]; omega)]
        exact ⟨i, by dsimp [x]; ring⟩
    have hR :
        discreteDiff (intConv (discreteLogConcavePMF n) (discreteBimodalPMF n)) (x + 1) < 0 := by
      by_cases hi_last : i = n - 1
      · exact discreteDiff_intConv_neg_of_Ioc hn2 (by dsimp [x]; omega) (by dsimp [x]; omega)
      · rw [discreteDiff_intConv_neg_iff_of_Icc hn2 (by dsimp [x]; omega) (by dsimp [x]; omega)]
        exact ⟨i, by dsimp [x]; ring⟩
    rw [discreteDiff_apply] at hL hR
    exact ⟨by rw [show -(n : ℤ) + 2 * (i : ℤ) = x - 1 by dsimp [x]; ring]; linarith, by
      rw [show x + 1 - 1 = x by ring] at hR
      rw [show -(n : ℤ) + 2 * (i : ℤ) + 2 = x + 1 by dsimp [x]; ring]; linarith⟩

/-- For `1 ≤ n`, the discrete modes of `p_n * q_n` are precisely the `n` singletons
`{-n + 1 + 2i}` for `0 ≤ i < n`. -/
theorem discreteModes_intConv_discreteLogConcave_bimodal {n : ℕ} (hn : 1 ≤ n) :
    discreteModes (intConv (discreteLogConcavePMF n) (discreteBimodalPMF n)) =
      (fun i : ℕ ↦ ({(-(n : ℤ) + 1 + 2 * (i : ℤ))} : Set ℤ)) '' (Finset.range n : Set ℕ) := by
  set h := intConv (discreteLogConcavePMF n) (discreteBimodalPMF n)
  ext s; rw [mem_discreteModes_iff, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rw [isDiscreteMode_iff]
    rintro ⟨m, k, rfl, hleft, hplat, hright⟩
    rcases eq_or_lt_of_le hn with rfl | hn2
    · refine ⟨0, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
      have hm_le0 : m ≤ 0 := by
        by_contra hgt; simp only [h, intConv_one_eval] at hleft
        split_ifs at hleft <;> (first | (norm_num at hleft; done) | omega)
      have hmk_ge0 : 0 ≤ m + k := by
        by_contra hlt; simp only [h, intConv_one_eval] at hright
        split_ifs at hright <;> (first | (norm_num at hright; done) | omega)
      have h0L : h ((0 : ℤ) - 1) < h 0 := by simp only [h, intConv_one_eval]; norm_num
      have h0R : h ((0 : ℤ) + 1) < h 0 := by simp only [h, intConv_one_eval]; norm_num
      simpa using (Icc_eq_singleton_of_plateau ⟨hm_le0, hmk_ge0⟩ hplat h0L h0R).symm
    · have hDm_pos : 0 < discreteDiff h m := by rw [discreteDiff_apply]; linarith
      have hDmk_neg : discreteDiff h (m + k + 1) < 0 := by
        rw [discreteDiff_apply, add_sub_cancel_right]; linarith
      have hm_ge : -3 * (n : ℤ) + 5 ≤ m := by_contra fun hlt ↦
        by linarith [discreteDiff_intConv_eq_zero_of_lt hn2 (m := m) (by omega)]
      have hm_le : m ≤ (n : ℤ) - 1 := by
        by_contra hgt
        rcases le_or_gt m (3 * (n : ℤ) - 4) with hle3 | hgt3
        · linarith [discreteDiff_intConv_neg_of_Ioc hn2 (m := m) (by omega) hle3]
        · linarith [discreteDiff_intConv_eq_zero_of_gt hn2 hgt3]
      obtain rfl : k = 0 := by
        by_contra hkne
        have hm1_eq : discreteDiff h (m + 1) = 0 := by
          rw [discreteDiff_apply, add_sub_cancel_right, hplat (m + 1) ⟨by omega, by omega⟩,
            sub_self]
        rcases le_or_gt (m + 1) (-((n : ℤ) - 1)) with hL | hM
        · linarith [discreteDiff_intConv_pos_of_Icc_left hn2 (m := m + 1) (by omega) hL]
        · rcases le_or_gt (m + 1) ((n : ℤ) - 1) with hIcc | hR
          · rcases Int.even_or_odd ((m + 1) + n - 1) with hE | hO
            · linarith [(discreteDiff_intConv_pos_iff_of_Icc hn2 (m := m + 1)
                (by omega) hIcc).mpr hE]
            · linarith [(discreteDiff_intConv_neg_iff_of_Icc hn2 (m := m + 1)
                (by omega) hIcc).mpr hO]
          · linarith [discreteDiff_intConv_neg_of_Ioc hn2 (m := m + 1) (by omega) (by omega)]
      have hm_ge_n : -(n : ℤ) + 1 ≤ m := by
        by_contra hlt
        have hpos1 := discreteDiff_intConv_pos_of_Icc_left hn2 (m := m + 1) (by omega) (by omega)
        simp only [Nat.cast_zero, add_zero] at hDmk_neg; linarith
      rcases eq_or_lt_of_le hm_ge_n with rfl | hm_gt_n
      · exact ⟨0, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by simp⟩
      · obtain ⟨r, hr⟩ := (discreteDiff_intConv_pos_iff_of_Icc hn2 (by omega) hm_le).mp hDm_pos
        lift r to ℕ using (by omega : 0 ≤ r)
        refine ⟨r, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
        rw [show -(n : ℤ) + 1 + 2 * (r : ℤ) = m by omega]; simp
  · rintro ⟨i, hi_mem, rfl⟩
    obtain ⟨hL, hR⟩ := intConv_discreteLogConcave_bimodal_lt_peak hn
      (Finset.mem_range.mp (Finset.mem_coe.mp hi_mem))
    rw [isDiscreteMode_singleton_iff]
    exact ⟨by convert hL using 2 <;> ring, by convert hR using 2 <;> ring⟩

/-- For `1 ≤ n`, the discrete convolution `p_n * q_n` has `n` modes (`IsDiscreteNModal n`). -/
theorem isDiscreteNModal_intConv_discreteLogConcave_bimodal {n : ℕ} (hn : 1 ≤ n) :
    IsDiscreteNModal n (intConv (discreteLogConcavePMF n) (discreteBimodalPMF n)) := by
  have hinj : Function.Injective
      (fun i : ℕ ↦ ({(-(n : ℤ) + 1 + 2 * (i : ℤ))} : Set ℤ)) := fun i j hij ↦ by
    have := Set.singleton_injective hij; omega
  rw [isDiscreteNModal_iff, discreteModes_intConv_discreteLogConcave_bimodal hn,
    hinj.encard_image, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

private lemma intConv_mode_eq_first_mode {n : ℕ} (hn : 2 ≤ n) :
    ∀ i : ℕ, i < n →
      intConv (discreteLogConcavePMF n) (discreteBimodalPMF n) (-(n : ℤ) + 1 + 2 * (i : ℤ)) =
        intConv (discreteLogConcavePMF n) (discreteBimodalPMF n) (-(n : ℤ) + 1)
  | 0, _ => by simp
  | i + 1, hi => by
    let x : ℤ := -(n : ℤ) + 1 + 2 * (i : ℤ)
    have hd1 := discreteDiff_intConv_eq_of_Icc hn (m := x + 1)
      (by dsimp [x]; omega) (by dsimp [x]; omega)
    have hd2 := discreteDiff_intConv_eq_of_Icc hn (m := x + 2)
      (by dsimp [x]; omega) (by dsimp [x]; omega)
    have hO : ¬ Even ((x + 1) + n - 1) := by rw [Int.even_iff]; dsimp [x]; omega
    have hE : Even ((x + 2) + n - 1) := ⟨(i : ℤ) + 1, by dsimp [x]; ring⟩
    rw [ite_eq_right hO, neg_div, discreteDiff_apply, add_sub_cancel_right] at hd1
    rw [ite_eq_left hE, discreteDiff_apply, show x + 2 - 1 = x + 1 by ring] at hd2
    have hstep : intConv (discreteLogConcavePMF n) (discreteBimodalPMF n)
        (-(n : ℤ) + 1 + 2 * ((i + 1 : ℕ) : ℤ)) =
        intConv (discreteLogConcavePMF n) (discreteBimodalPMF n) x := by
      rw [show -(n : ℤ) + 1 + 2 * ((i + 1 : ℕ) : ℤ) = x + 2 by dsimp [x]; omega]
      linarith [hd1, hd2]
    exact hstep.trans (intConv_mode_eq_first_mode hn i (by omega))

private lemma intConv_le_of_nonneg_diff {f : ℤ → ℝ} {b : ℤ}
    (hdiff : ∀ j : ℤ, j ≤ b → 0 ≤ discreteDiff f j) : ∀ d : ℕ, f (b - d) ≤ f b
  | 0 => by simp
  | d + 1 => by
    have hstep := hdiff (b - d) (by omega)
    rw [discreteDiff_apply, show b - (d : ℤ) - 1 = b - ((d + 1 : ℕ) : ℤ) by omega] at hstep
    linarith [intConv_le_of_nonneg_diff hdiff d]

private lemma intConv_le_of_nonpos_diff {f : ℤ → ℝ} {a : ℤ}
    (hdiff : ∀ j : ℤ, a < j → discreteDiff f j ≤ 0) : ∀ d : ℕ, f (a + d) ≤ f a
  | 0 => by simp
  | d + 1 => by
    have hstep := hdiff (a + ((d + 1 : ℕ) : ℤ)) (by omega)
    rw [discreteDiff_apply, show a + ((d + 1 : ℕ) : ℤ) - 1 = a + (d : ℤ) by omega] at hstep
    linarith [intConv_le_of_nonpos_diff hdiff d]

/-- Global-maximum property: every discrete mode `-n + 1 + 2i` (`0 ≤ i < n`) of `p_n * q_n`
attains the global maximum of `p_n * q_n` over all `m : ℤ`. -/
theorem intConv_discreteLogConcave_bimodal_le_mode {n i : ℕ} (hn : 1 ≤ n) (hi : i < n) (m : ℤ) :
    intConv (discreteLogConcavePMF n) (discreteBimodalPMF n) m ≤
      intConv (discreteLogConcavePMF n) (discreteBimodalPMF n) (-(n : ℤ) + 1 + 2 * (i : ℤ)) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · obtain rfl : i = 0 := by omega
    simp only [Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, neg_add_cancel, intConv_one_eval]
    split_ifs <;> norm_num
  · rw [intConv_mode_eq_first_mode hn2 i hi]
    rcases le_or_gt m (-(n : ℤ) + 1) with hm_left | hm_mid
    · rw [show m = -(n : ℤ) + 1 - (((-(n : ℤ) + 1 - m).toNat : ℕ) : ℤ) by omega]
      refine intConv_le_of_nonneg_diff (fun j hj ↦ ?_) _
      rcases le_or_gt j (-3 * (n : ℤ) + 4) with hj0 | hj1
      · exact (discreteDiff_intConv_eq_zero_of_lt hn2 hj0).ge
      · exact (discreteDiff_intConv_pos_of_Icc_left hn2 (by omega) (by omega)).le
    · rcases le_or_gt ((n : ℤ) - 1) m with hm_right | hm_in
      · have hlast := intConv_mode_eq_first_mode hn2 (n - 1) (by omega)
        rw [show -(n : ℤ) + 1 + 2 * ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega] at hlast
        rw [← hlast, show m = (n : ℤ) - 1 + (((m - ((n : ℤ) - 1)).toNat : ℕ) : ℤ) by omega]
        refine intConv_le_of_nonpos_diff (fun j hj ↦ ?_) _
        rcases le_or_gt j (3 * (n : ℤ) - 4) with hj1 | hj0
        · exact (discreteDiff_intConv_neg_of_Ioc hn2 hj hj1).le
        · exact (discreteDiff_intConv_eq_zero_of_gt hn2 hj0).le
      · rcases Int.even_or_odd (m + n - 1) with ⟨r, hr⟩ | ⟨r, hr⟩
        · lift r to ℕ using (by omega : 0 ≤ r)
          rw [show m = -(n : ℤ) + 1 + 2 * (r : ℤ) by omega,
            intConv_mode_eq_first_mode hn2 r (by omega)]
        · lift r to ℕ using (by omega : 0 ≤ r)
          have hlt := (intConv_discreteLogConcave_bimodal_lt_peak (by omega : 1 ≤ n)
            (i := r) (by omega)).2
          have hpeak : -(n : ℤ) + 2 * (r : ℤ) + 1 = -(n : ℤ) + 1 + 2 * (r : ℤ) := by ring
          rw [show m = -(n : ℤ) + 2 * (r : ℤ) + 2 by omega]
          exact hlt.le.trans_eq (hpeak.symm ▸ intConv_mode_eq_first_mode hn2 r (by omega))

end DiscreteDiffAndConvolution

/-! ### 4. Main Discrete Convolution Existence Theorem -/

/-- For every integer `n ≥ 1`, there exist a symmetric discrete log-concave probability mass
function `p` and a symmetric discrete bimodal probability mass function `q` on `ℤ` whose discrete
convolution `intConv p q` has `n` modes. -/
theorem exists_even_discreteLogConcave_and_bimodal_intConv_nModal {n : ℕ} (hn : 1 ≤ n) :
    ∃ p q : ℤ → ℝ,
      IsDiscretePMF p ∧ p.Even ∧ IsDiscreteLogConcave p ∧
      IsDiscretePMF q ∧ q.Even ∧ IsDiscreteNModal 2 q ∧
      IsDiscreteNModal n (intConv p q) :=
  ⟨discreteLogConcavePMF n, discreteBimodalPMF n,
    isDiscretePMF_discreteLogConcavePMF hn, even_discreteLogConcavePMF n,
    isDiscreteLogConcave_discreteLogConcavePMF hn, isDiscretePMF_discreteBimodalPMF hn,
    even_discreteBimodalPMF n, isDiscreteNModal_discreteBimodalPMF hn,
    isDiscreteNModal_intConv_discreteLogConcave_bimodal hn⟩

end Papers.arxiv_2102_09293
