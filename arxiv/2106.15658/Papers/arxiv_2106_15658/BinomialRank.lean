module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Brustenga i Moncusí, Shreedevi K.
   Masuti, "The Waring rank of binary binomial forms", arXiv:2106.15658,
   https://arxiv.org/abs/2106.15658, DOI: https://doi.org/10.2140/pjm.2021.313.327. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15658.Apolarity
public import Papers.arxiv_2106_15658.BinomialApolar
public import Mathlib.LinearAlgebra.Matrix.Rank

import Papers.arxiv_2106_15658.Sylvester
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The Waring Rank of Binary Binomial Forms

Main theorem, comparison with the generic binary Waring rank, and worked examples for binary
binomial and trinomial forms over `ℂ`:
1. **Main theorem (`waringRank_binomial`, `waringRank_binaryBinomial_eq`)**: exact five-case
   formula `binomialWaringRank r s α` for the Waring rank of any binary binomial form
   `a x^r y^{s+α} + b x^{r+α} y^s` (`a b ≠ 0`, `0 ≤ r ≤ s`, `1 ≤ α`), assembled from the
   five-case apolar classification in `BinomialApolar` and Sylvester's algorithm in `Sylvester`,
   together with one-line corollaries for each row of the theorem table and the symmetric
   variable-swap corollary `waringRank_binomial_swap`.
2. **Comparison with generic rank (`genericBinaryRank`)**: concrete families of binary binomial
   forms whose Waring rank is strictly smaller or strictly larger than the generic binary Waring
   rank `⌈(d + 1) / 2⌉`.
3. **Worked binomial examples**: explicit Waring rank and apolar ideal computations for
   `x^α + y^α`, `x^r y^{r+1} + x^{r+1} y^r`, and `a y^{s+α} + x^α y^s`.
4. **Trinomial coefficient-dependence example**: the binary quadratic forms `x^2 + x y + y^2`
   (symmetric matrix rank `2`, Waring rank `2`) and `x^2 + 2 x y + y^2 = (x + y)^2` (Waring
   rank `1`), illustrating that unlike binomials, the Waring rank of a trinomial depends on its
   coefficients.

## Main declarations

- `Papers.arxiv_2106_15658.binomialWaringRank`
- `Papers.arxiv_2106_15658.waringRank_binomial`
- `Papers.arxiv_2106_15658.waringRank_binaryBinomial_eq`
- `Papers.arxiv_2106_15658.waringRank_binomial_swap`
- `Papers.arxiv_2106_15658.genericBinaryRank`
- `Papers.arxiv_2106_15658.waringRank_X_pow_add_Y_pow_lt_genericBinaryRank`
- `Papers.arxiv_2106_15658.genericBinaryRank_lt_waringRank_Y_pow_add_X_mul_Y_pow`
- `Papers.arxiv_2106_15658.waringRank_X_pow_add_Y_pow_one`
- `Papers.arxiv_2106_15658.waringRank_X_pow_add_Y_pow_of_two_le`
- `Papers.arxiv_2106_15658.apolarIdeal_example1`, `Papers.arxiv_2106_15658.waringRank_example1`
- `Papers.arxiv_2106_15658.apolarIdeal_example2_le`,
  `Papers.arxiv_2106_15658.apolarIdeal_example2_gt`,
  `Papers.arxiv_2106_15658.waringRank_example2`
- `Papers.arxiv_2106_15658.trinomialMatrix`, `Papers.arxiv_2106_15658.trinomial_matrix_eq`,
  `Papers.arxiv_2106_15658.trinomial_matrix_rank`,
  `Papers.arxiv_2106_15658.waringRank_trinomial_one`,
  `Papers.arxiv_2106_15658.waringRank_trinomial_two`

## Source correspondence

- Theorem 3.1 (`thm:binomial`): `binomialWaringRank`, `waringRank_binomial`,
  `waringRank_binaryBinomial_eq`, `waringRank_binomial_of_delta_nonpos`,
  `waringRank_binomial_of_eq_of_dvd`, `waringRank_binomial_of_j_eq_delta`,
  `waringRank_binomial_of_j_gt_delta`, `waringRank_binomial_otherwise`,
  `waringRank_binomial_swap`.
- Remark 1 (`Remark:GenSpeRank`): `genericBinaryRank`, `two_mul_genericBinaryRank_ge`,
  `waringRank_X_pow_add_Y_pow_lt_genericBinaryRank`,
  `genericBinaryRank_lt_waringRank_Y_pow_add_X_mul_Y_pow`.
- Example 3.1 (`Examples:thm`): `waringRank_X_pow_add_Y_pow_one`,
  `waringRank_X_pow_add_Y_pow_of_two_le`, `waringRank_X_sq_add_Y_sq`, `apolarIdeal_example1`,
  `waringRank_example1`, `apolarIdeal_example2_le`, `apolarIdeal_example2_gt`,
  `waringRank_example2`, `waringRank_example2_general`.
- Example 3.2 (`Example:Trinomial`): `trinomialMatrix`, `trinomial_matrix_eq`,
  `trinomial_matrix_rank`, `waringRank_trinomial_one`, `waringRank_trinomial_one_eq_rank`,
  `trinomial_two_eq_sq`, `waringRank_trinomial_two`.
-/

public section

namespace Papers.arxiv_2106_15658

open MvPolynomial

/-! ### 1. Main Theorem: Waring Rank of Binary Binomial Forms -/

section MainTheorem

/-- The Waring rank of a complex binary binomial form `a x^r y^{s+α} + b x^{r+α} y^s`
(`0 ≤ r ≤ s`, `1 ≤ α`, `a b ≠ 0`), expressed via the five-row piecewise table in terms of
`j = r % α` and `δ = (r + α : ℤ) - s`. -/
def binomialWaringRank (r s α : ℕ) : ℕ :=
  let j : ℕ := r % α
  let δ : ℤ := (r + α : ℤ) - s
  if δ ≤ 0 then s + 1
  else if j = 0 ∧ r = s ∧ 1 < α then s + 2
  else if (j : ℤ) = δ then s + 1
  else if δ < (j : ℤ) then r + α + 1
  else r + α - j

/-- Definitional expansion of `binomialWaringRank`. -/
theorem binomialWaringRank_def (r s α : ℕ) :
    binomialWaringRank r s α =
      let j : ℕ := r % α
      let δ : ℤ := (r + α : ℤ) - s
      if δ ≤ 0 then s + 1
      else if j = 0 ∧ r = s ∧ 1 < α then s + 2
      else if (j : ℤ) = δ then s + 1
      else if δ < (j : ℤ) then r + α + 1
      else r + α - j := by rfl

/-- **Main Theorem (`\label{thm:binomial}`)**: for any binary binomial form
`F = a x^r y^{s+α} + b x^{r+α} y^s` over `ℂ` with `a ≠ 0`, `b ≠ 0`, `r ≤ s`, `1 ≤ α`,
`r = q * α + j`, and `j < α`, the Waring rank of `F` is given by the five-row piecewise formula
in terms of `j` and `δ = (r + α : ℤ) - s`. -/
theorem waringRank_binomial {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    {r s α q j : ℕ} (hrs : r ≤ s) (hα : 1 ≤ α) (hr : r = q * α + j) (hj : j < α) :
    let δ : ℤ := (r + α : ℤ) - s
    MvPolynomial.waringRank (binaryBinomial ℂ a b r s α) (r + s + α) =
      if δ ≤ 0 then s + 1
      else if j = 0 ∧ r = s ∧ 1 < α then s + 2
      else if (j : ℤ) = δ then s + 1
      else if δ < (j : ℤ) then r + α + 1
      else r + α - j := by
  dsimp only
  rw [waringRank_binaryBinomial_eq_normBinomial ha hb hα]
  have hF : (normBinomial r s α).IsHomogeneous (r + s + α) := isHomogeneous_normBinomial r s α
  have hF0 : normBinomial r s α ≠ 0 := normBinomial_ne_zero hα
  by_cases hδ : (r + α : ℤ) - s ≤ 0
  · rw [ite_eq_left hδ]
    obtain ⟨hmem, hhom, hne, hmin, hnsq⟩ := binomial_case1_apolar hα (by omega : r + α ≤ s)
    have hrk := (waringRank_eq_of_min_apolar hF hF0 hmem hhom hne hmin).2 hnsq
    omega
  · rw [ite_eq_right hδ]
    have hs : s < r + α := by omega
    by_cases h2i : 2 * (j + 1) ≤ r + α - s
    · obtain ⟨hmem, hhom, hne, hmin, hsq_iff⟩ := binomial_case2i_apolar hα hrs hs hr hj h2i
      have hres := waringRank_eq_of_min_apolar hF hF0 hmem hhom hne hmin
      by_cases hrow2 : j = 0 ∧ r = s ∧ 1 < α
      · rw [ite_eq_left hrow2]
        have hrk := hres.1 (hsq_iff.mpr ⟨hrow2.1, hrow2.2.1⟩)
        omega
      · rw [ite_eq_right hrow2, ite_eq_right (by omega), ite_eq_right (by omega)]
        have hnot_jr : ¬ (j = 0 ∧ r = s) := fun ⟨hj0, hrs_eq⟩ ↦ hrow2 ⟨hj0, hrs_eq, by omega⟩
        have hrk := hres.2 (mt hsq_iff.mp hnot_jr)
        omega
    · by_cases h2ii : 2 * j + 1 = r + α - s
      · obtain ⟨hmem, hhom, hne, hmin, hsq⟩ := binomial_case2ii_apolar hα hrs hs hr hj h2ii
        have hrk := (waringRank_eq_of_min_apolar hF hF0 hmem hhom hne hmin).1 hsq
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        omega
      · by_cases h2iii : j + 1 < r + α - s
        · obtain ⟨hmem, hhom, hne, hmin, hsq⟩ :=
            binomial_case2iii_apolar hα hrs hs hr hj (by omega) h2iii
          have hrk := (waringRank_eq_of_min_apolar hF hF0 hmem hhom hne hmin).1 hsq
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          exact hrk
        · obtain ⟨hmem, hhom, hne, hmin, hsq_iff⟩ :=
            binomial_case2iv_apolar hα hrs hs hr hj (by omega)
          have hres := waringRank_eq_of_min_apolar hF hF0 hmem hhom hne hmin
          rw [ite_eq_right (by omega)]
          by_cases hjeq : (j : ℤ) = (r + α : ℤ) - s
          · rw [ite_eq_left hjeq]
            exact hres.1 (hsq_iff.mpr (by omega))
          · rw [ite_eq_right hjeq]
            by_cases hjgt : (r + α : ℤ) - s < (j : ℤ)
            · rw [ite_eq_left hjgt]
              have hrk := hres.2 (mt hsq_iff.mp (by omega))
              omega
            · rw [ite_eq_right hjgt]
              have hrk := hres.1 (hsq_iff.mpr (by omega))
              omega

/-- Compact form of `waringRank_binomial` in terms of `binomialWaringRank r s α`. -/
theorem waringRank_binaryBinomial_eq {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    {r s α : ℕ} (hrs : r ≤ s) (hα : 1 ≤ α) :
    MvPolynomial.waringRank (binaryBinomial ℂ a b r s α) (r + s + α) =
      binomialWaringRank r s α := by
  have hr : r = r / α * α + r % α := by
    rw [mul_comm]
    exact (Nat.div_add_mod r α).symm
  have hj : r % α < α := Nat.mod_lt r (by omega)
  rw [binomialWaringRank_def]
  exact waringRank_binomial ha hb hrs hα hr hj

/-- Row 1 of the binomial Waring rank table (`δ ≤ 0`, i.e., `r + α ≤ s`): rank is `s + 1`. -/
theorem waringRank_binomial_of_delta_nonpos {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    {r s α : ℕ} (hα : 1 ≤ α) (hδ : r + α ≤ s) :
    MvPolynomial.waringRank (binaryBinomial ℂ a b r s α) (r + s + α) = s + 1 := by
  rw [waringRank_binaryBinomial_eq ha hb (by omega) hα, binomialWaringRank_def]
  exact ite_eq_left (by omega)

/-- Row 2 of the binomial Waring rank table (`δ > 0`, `j = 0`, `r = s`, `1 < α`): rank is
`r + 2`. -/
theorem waringRank_binomial_of_eq_of_dvd {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    {r α : ℕ} (hα : 1 < α) (hdvd : α ∣ r) :
    MvPolynomial.waringRank (binaryBinomial ℂ a b r r α) (r + r + α) = r + 2 := by
  rw [waringRank_binaryBinomial_eq ha hb le_rfl (by omega), binomialWaringRank_def]
  have hmod : r % α = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [ite_eq_right (by omega), ite_eq_left ⟨hmod, rfl, hα⟩]

/-- Row 3 of the binomial Waring rank table (`δ > 0`, `j = δ`): rank is `s + 1`. -/
theorem waringRank_binomial_of_j_eq_delta {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    {r s α q j : ℕ} (hrs : r ≤ s) (hα : 1 ≤ α) (hs : s < r + α)
    (hr : r = q * α + j) (hj : j < α) (hjd : j = r + α - s) :
    MvPolynomial.waringRank (binaryBinomial ℂ a b r s α) (r + s + α) = s + 1 := by
  rw [waringRank_binomial ha hb hrs hα hr hj, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]

/-- Row 4 of the binomial Waring rank table (`δ > 0`, `j > δ`): rank is `r + α + 1`. -/
theorem waringRank_binomial_of_j_gt_delta {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    {r s α q j : ℕ} (hrs : r ≤ s) (hα : 1 ≤ α) (hs : s < r + α)
    (hr : r = q * α + j) (hj : j < α) (hjd : r + α - s < j) :
    MvPolynomial.waringRank (binaryBinomial ℂ a b r s α) (r + s + α) = r + α + 1 := by
  rw [waringRank_binomial ha hb hrs hα hr hj, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)]

/-- Row 5 of the binomial Waring rank table (`δ > 0`, `j < δ`, not Row 2): rank is `r + α - j`. -/
theorem waringRank_binomial_otherwise {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    {r s α q j : ℕ} (hrs : r ≤ s) (hα : 1 ≤ α) (hs : s < r + α)
    (hr : r = q * α + j) (hj : j < α)
    (hrow2 : ¬ (j = 0 ∧ r = s ∧ 1 < α)) (hjd : j < r + α - s) :
    MvPolynomial.waringRank (binaryBinomial ℂ a b r s α) (r + s + α) = r + α - j := by
  rw [waringRank_binomial ha hb hrs hα hr hj, ite_eq_right (by omega), ite_eq_right hrow2,
    ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Symmetric corollary when `s ≤ r`, obtained by swapping the two variables `X 0` and `X 1`. -/
theorem waringRank_binomial_swap {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    {r s α : ℕ} (hsr : s ≤ r) (hα : 1 ≤ α) :
    MvPolynomial.waringRank (binaryBinomial ℂ a b r s α) (r + s + α) =
      binomialWaringRank s r α := by
  have hswap : rename (Equiv.swap (0 : Fin 2) 1) (binaryBinomial ℂ a b r s α) =
      binaryBinomial ℂ b a s r α := by
    simp only [binaryBinomial_def, binaryMonomial_def, map_add, map_mul, map_pow, rename_C,
      rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  rw [← waringRank_swap_vars, hswap, show r + s + α = s + r + α by omega]
  exact waringRank_binaryBinomial_eq hb ha hsr hα

end MainTheorem

/-! ### 2. Comparison with the Generic Binary Waring Rank -/

section GenericRankRemark

/-- The generic Waring rank `⌈(d + 1) / 2⌉ = (d + 2) / 2` of a binary form of degree `d`. -/
def genericBinaryRank (d : ℕ) : ℕ := (d + 2) / 2

/-- Definitional expansion of `genericBinaryRank`. -/
theorem genericBinaryRank_def (d : ℕ) : genericBinaryRank d = (d + 2) / 2 := by rfl

/-- `genericBinaryRank d` equals the ceiling `⌈(d + 1) / 2⌉`: it satisfies
`d + 1 ≤ 2 * genericBinaryRank d ≤ d + 2`. -/
theorem two_mul_genericBinaryRank_ge (d : ℕ) :
    d + 1 ≤ 2 * genericBinaryRank d ∧ 2 * genericBinaryRank d ≤ d + 2 := by
  rw [genericBinaryRank_def]
  omega

/-- **Remark (`\label{Remark:GenSpeRank}`, subgeneric case)**: for `d ≥ 4`, the binary binomial
form `X 0 ^ d + X 1 ^ d` has Waring rank `2`, strictly smaller than `genericBinaryRank d`. -/
theorem waringRank_X_pow_add_Y_pow_lt_genericBinaryRank {d : ℕ} (hd : 4 ≤ d) :
    MvPolynomial.waringRank (X 0 ^ d + X 1 ^ d : MvPolynomial (Fin 2) ℂ) d <
      genericBinaryRank d := by
  have heq : (X 0 ^ d + X 1 ^ d : MvPolynomial (Fin 2) ℂ) = binaryBinomial ℂ 1 1 0 0 d := by
    simp only [binaryBinomial_def, binaryMonomial_def, map_one, one_mul, pow_zero, zero_add]
    ring
  have hrk : MvPolynomial.waringRank (X 0 ^ d + X 1 ^ d : MvPolynomial (Fin 2) ℂ) d = 2 := by
    rw [heq]
    simpa only [zero_add] using
      waringRank_binomial_of_eq_of_dvd (a := (1 : ℂ)) (b := 1) one_ne_zero one_ne_zero
        (r := 0) (α := d) (by omega) (dvd_zero d)
  rw [hrk, genericBinaryRank_def]
  omega

/-- **Remark (`\label{Remark:GenSpeRank}`, supergeneric case)**: for `s ≥ 2`, the binary binomial
form `X 1 ^ (s + 1) + X 0 * X 1 ^ s` of degree `s + 1` has Waring rank `s + 1`, strictly larger
than `genericBinaryRank (s + 1)`. -/
theorem genericBinaryRank_lt_waringRank_Y_pow_add_X_mul_Y_pow {s : ℕ} (hs : 2 ≤ s) :
    genericBinaryRank (s + 1) <
      MvPolynomial.waringRank (X 1 ^ (s + 1) + X 0 * X 1 ^ s : MvPolynomial (Fin 2) ℂ) (s + 1) := by
  have heq : (X 1 ^ (s + 1) + X 0 * X 1 ^ s : MvPolynomial (Fin 2) ℂ) =
      binaryBinomial ℂ 1 1 0 s 1 := by
    simp only [binaryBinomial_def, binaryMonomial_def, map_one, one_mul, pow_zero, zero_add,
      pow_one]
  have hrk : MvPolynomial.waringRank
      (X 1 ^ (s + 1) + X 0 * X 1 ^ s : MvPolynomial (Fin 2) ℂ) (s + 1) = s + 1 := by
    rw [heq]
    simpa only [zero_add] using
      waringRank_binomial_of_delta_nonpos (a := (1 : ℂ)) (b := 1) one_ne_zero one_ne_zero
        (r := 0) (s := s) (α := 1) le_rfl (by omega)
  rw [hrk, genericBinaryRank_def]
  omega

end GenericRankRemark

/-! ### 3. Worked Binomial Examples -/

section WorkedExamples

private lemma irreducible_X_zero : Irreducible (X 0 : MvPolynomial (Fin 2) ℂ) := by
  have h : (X 0 : MvPolynomial (Fin 2) ℂ) = linearForm ![1, 0] := by
    simp [linearForm_def, Fin.sum_univ_two]
  rw [h]
  exact linearForm_irreducible (fun h0 ↦ one_ne_zero (congrFun h0 (0 : Fin 2)))

private lemma irreducible_X_one : Irreducible (X 1 : MvPolynomial (Fin 2) ℂ) := by
  have h : (X 1 : MvPolynomial (Fin 2) ℂ) = linearForm ![0, 1] := by
    simp [linearForm_def, Fin.sum_univ_two]
  rw [h]
  exact linearForm_irreducible (fun h0 ↦ one_ne_zero (congrFun h0 (1 : Fin 2)))

/-- **Example (`\label{Examples:thm}`, part (0), `α = 1`)**: `X 0 ^ 1 + X 1 ^ 1` has Waring rank
`1`. -/
theorem waringRank_X_pow_add_Y_pow_one :
    MvPolynomial.waringRank (X 0 ^ 1 + X 1 ^ 1 : MvPolynomial (Fin 2) ℂ) 1 = 1 := by
  have heq : (X 0 ^ 1 + X 1 ^ 1 : MvPolynomial (Fin 2) ℂ) = binaryBinomial ℂ 1 1 0 0 1 := by
    simp only [binaryBinomial_def, binaryMonomial_def, map_one, one_mul, pow_zero, zero_add]
    ring
  rw [heq]
  have h := waringRank_binaryBinomial_eq (a := (1 : ℂ)) (b := 1) one_ne_zero one_ne_zero
    (r := 0) (s := 0) (α := 1) le_rfl le_rfl
  rw [zero_add, zero_add, binomialWaringRank_def] at h
  rw [h]
  norm_num

/-- **Example (`\label{Examples:thm}`, part (0), `α ≥ 2`)**: for every `2 ≤ α`, `X 0 ^ α + X 1 ^ α`
has Waring rank `2`. -/
theorem waringRank_X_pow_add_Y_pow_of_two_le {α : ℕ} (hα : 2 ≤ α) :
    MvPolynomial.waringRank (X 0 ^ α + X 1 ^ α : MvPolynomial (Fin 2) ℂ) α = 2 := by
  have heq : (X 0 ^ α + X 1 ^ α : MvPolynomial (Fin 2) ℂ) = binaryBinomial ℂ 1 1 0 0 α := by
    simp only [binaryBinomial_def, binaryMonomial_def, map_one, one_mul, pow_zero, zero_add]
    ring
  rw [heq]
  simpa only [zero_add] using
    waringRank_binomial_of_eq_of_dvd (a := (1 : ℂ)) (b := 1) one_ne_zero one_ne_zero
      (r := 0) (α := α) (by omega) (dvd_zero α)

/-- Special case `α = 2` of part (0): `X 0 ^ 2 + X 1 ^ 2` has Waring rank `2`. -/
theorem waringRank_X_sq_add_Y_sq :
    MvPolynomial.waringRank (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) 2 = 2 :=
  waringRank_X_pow_add_Y_pow_of_two_le le_rfl

private lemma normBinomial_eq_binaryBinomial_diag (r α : ℕ) :
    normBinomial r r α = binaryBinomial ℂ 1 1 r r α := by
  have hcoeff : normBinomialCoeff r r α = 1 := by
    rw [normBinomialCoeff_def]
    have hmul : (r + α).factorial * r.factorial = r.factorial * (r + α).factorial := mul_comm _ _
    rw [hmul]
    exact div_self (Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _)
      (Nat.factorial_ne_zero _)))
  rw [normBinomial_def, hcoeff]

/-- **Example (`\label{Examples:thm}`, part (1), apolar ideal)**: for `r = s` and `α = 1`, the
apolar ideal of `x^r y^{r+1} + x^{r+1} y^r` is generated by
`g₁ = ∑_{i=0}^{r+1} (-1)^i X^{r+1-i} Y^i` and `g₂ = X^{r+2}`. -/
theorem apolarIdeal_example1 (r : ℕ) :
    apolarIdeal (binaryBinomial ℂ 1 1 r r 1) =
      Ideal.span {altSumPoly (r + 1) (r + 1) 0 1, X 0 ^ (r + 2)} := by
  rw [← normBinomial_eq_binaryBinomial_diag r 1]
  have hF : (normBinomial r r 1).IsHomogeneous (r + r + 1) := isHomogeneous_normBinomial r r 1
  have hF0 : normBinomial r r 1 ≠ 0 := normBinomial_ne_zero le_rfl
  obtain ⟨hg₁_mem, hg₁_hom, hg₁_ne, hmin, _⟩ :=
    binomial_case2iv_apolar (r := r) (s := r) (α := 1) (q := r) (j := 0)
      le_rfl le_rfl (by omega) (by omega) (by omega) (by omega)
  have hg₁_eq : altSumPoly (r + 1) (r + 1 - 0) (0 + 1 - (r + 1 - r)) 1 =
      altSumPoly (r + 1) (r + 1) 0 1 := by
    congr 1; omega
  rw [hg₁_eq] at hg₁_mem hg₁_hom hg₁_ne
  have hmin' : ∀ (h : MvPolynomial (Fin 2) ℂ) (k : ℕ),
      h ∈ apolarIdeal (normBinomial r r 1) → h.IsHomogeneous k → h ≠ 0 →
        r + 1 ≤ h.totalDegree := by
    intro h k hh hhk hh0
    rw [totalDegree_eq_of_isHomogeneous hhk hh0]
    exact hmin h k hh hhk hh0
  have hg₂_mem : (X 0 ^ (r + 2) : MvPolynomial (Fin 2) ℂ) ∈ apolarIdeal (normBinomial r r 1) := by
    rw [mem_apolarIdeal_iff, normBinomial_eq_binaryBinomial_diag, binaryBinomial_def, map_add]
    simp only [map_one, one_mul]
    have hX : (X 0 ^ (r + 2) : MvPolynomial (Fin 2) ℂ) = binaryMonomial ℂ (r + 2) 0 := by
      simp [binaryMonomial_def]
    rw [hX, diffOp_binaryMonomial, diffOp_binaryMonomial,
      fallingFact_of_lt (by omega : r < r + 2), fallingFact_of_lt (by omega : r + 1 < r + 2)]
    simp
  have hg₂_hom : (X 0 ^ (r + 2) : MvPolynomial (Fin 2) ℂ).IsHomogeneous (r + 2) :=
    isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) (r + 2)
  have hg₂_ne : (X 0 ^ (r + 2) : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
    pow_ne_zero _ (X_ne_zero (0 : Fin 2))
  have hnot_dvd : ¬ ((X 0 : MvPolynomial (Fin 2) ℂ) ∣ altSumPoly (r + 1) (r + 1) 0 1) := by
    rintro ⟨q, hq⟩
    have hev := congrArg (eval (![0, 1] : Fin 2 → ℂ)) hq
    rw [altSumPoly_def, map_sum, map_mul, eval_X, Matrix.cons_val_zero, zero_mul,
      Finset.sum_eq_single (r + 1)] at hev
    · simp only [mul_one, Nat.sub_self, zero_add, map_mul, eval_C, eval_binaryMonomial,
        Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, one_pow, mul_one] at hev
      exact pow_ne_zero (r + 1) (neg_ne_zero.mpr (one_ne_zero (α := ℂ))) hev
    · intro i hi hne
      have hi_lt : i < r + 1 := by
        have := Finset.mem_range.mp hi
        omega
      simp only [mul_one, map_mul, eval_C, eval_binaryMonomial, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_pow (by omega : r + 1 - i ≠ 0), zero_mul, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self (r + 1))))
  have hcop : IsRelPrime (altSumPoly (r + 1) (r + 1) 0 1) (X 0 ^ (r + 2)) :=
    ((irreducible_X_zero.isRelPrime_iff_not_dvd.mpr hnot_dvd).pow_left (m := r + 2)).symm
  exact (apolarIdeal_eq_span_pair hF hF0 hg₁_mem hg₁_hom hg₁_ne hmin' hg₂_mem hg₂_hom hg₂_ne hcop
    (by omega)).symm

/-- **Example (`\label{Examples:thm}`, part (1), Waring rank)**: `x^r y^{r+1} + x^{r+1} y^r` has
Waring rank `r + 1`. -/
theorem waringRank_example1 (r : ℕ) :
    MvPolynomial.waringRank (binaryBinomial ℂ 1 1 r r 1) (2 * r + 1) = r + 1 := by
  have hdeg : 2 * r + 1 = r + r + 1 := by omega
  rw [hdeg, waringRank_binaryBinomial_eq (a := (1 : ℂ)) (b := 1) one_ne_zero one_ne_zero
    le_rfl le_rfl, binomialWaringRank_def]
  simp only [Nat.mod_one, Nat.cast_zero]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  omega

/-- **Example (`\label{Examples:thm}`, part (2), apolar ideal for `α ≤ s`)**: for `r = 0`, `1 ≤ α`,
and `α ≤ s`, the apolar ideal of `normBinomial 0 s α` is generated by `X 0 ^ (α + 1)` and
`X 1 ^ (s + 1) - X 0 ^ α * X 1 ^ (s - α + 1)`. -/
theorem apolarIdeal_example2_le {s α : ℕ} (hα : 1 ≤ α) (hαs : α ≤ s) :
    apolarIdeal (normBinomial 0 s α) =
      Ideal.span {X 0 ^ (α + 1), X 1 ^ (s + 1) - X 0 ^ α * X 1 ^ (s - α + 1)} := by
  have hF : (normBinomial 0 s α).IsHomogeneous (0 + s + α) := isHomogeneous_normBinomial 0 s α
  have hF0 : normBinomial 0 s α ≠ 0 := normBinomial_ne_zero hα
  obtain ⟨hg₁_mem, hg₁_hom, hg₁_ne, hmin, _⟩ :=
    binomial_case1_apolar (r := 0) (s := s) (α := α) hα (by omega)
  simp only [zero_add] at hg₁_mem hg₁_hom hg₁_ne hmin
  have hmin' : ∀ (h : MvPolynomial (Fin 2) ℂ) (k : ℕ),
      h ∈ apolarIdeal (normBinomial 0 s α) → h.IsHomogeneous k → h ≠ 0 →
        α + 1 ≤ h.totalDegree := by
    intro h k hh hhk hh0
    rw [totalDegree_eq_of_isHomogeneous hhk hh0]
    exact hmin h k hh hhk hh0
  let g₂ : MvPolynomial (Fin 2) ℂ := X 1 ^ (s + 1) - X 0 ^ α * X 1 ^ (s - α + 1)
  have hg₂_eq : g₂ = -altSumPoly 1 α (s - α + 1) α := by
    rw [altSumPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [g₂, binaryMonomial_def, pow_zero, map_one, one_mul, zero_mul, Nat.sub_zero, add_zero,
      pow_one, map_neg, Nat.sub_self, show s - α + 1 + α = s + 1 by omega]
    ring
  have hg₂_mem : g₂ ∈ apolarIdeal (normBinomial 0 s α) := by
    rw [hg₂_eq]
    exact (apolarIdeal (normBinomial 0 s α)).neg_mem
      (altSumPoly_mem_apolarIdeal (by omega) (by omega) (by omega) (by omega) (by omega))
  have hg₂_hom : g₂.IsHomogeneous (s + 1) := by
    refine (isHomogeneous_X_pow (R := ℂ) (1 : Fin 2) (s + 1)).sub ?_
    convert (isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) α).mul
      (isHomogeneous_X_pow (R := ℂ) (1 : Fin 2) (s - α + 1)) using 1
    omega
  have hg₂_eval : eval (![0, 1] : Fin 2 → ℂ) g₂ = 1 := by
    simp [g₂, zero_pow (by omega : α ≠ 0)]
  have hg₂_ne : g₂ ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hg₂_eval, h0, map_zero])
  have hnot_dvd : ¬ ((X 0 : MvPolynomial (Fin 2) ℂ) ∣ g₂) := by
    rintro ⟨q, hq⟩
    have hev := congrArg (eval (![0, 1] : Fin 2 → ℂ)) hq
    simp [hg₂_eval] at hev
  have hcop : IsRelPrime (X 0 ^ (α + 1) : MvPolynomial (Fin 2) ℂ) g₂ :=
    (irreducible_X_zero.isRelPrime_iff_not_dvd.mpr hnot_dvd).pow_left (m := α + 1)
  exact (apolarIdeal_eq_span_pair hF hF0 hg₁_mem hg₁_hom hg₁_ne hmin' hg₂_mem hg₂_hom hg₂_ne hcop
    (by omega)).symm

/-- **Example (`\label{Examples:thm}`, part (2), apolar ideal for `s < α`)**: for `r = 0`, `0 < s`,
and `s < α`, the apolar ideal of `normBinomial 0 s α` is generated by `X 0 * X 1 ^ (s + 1)` and
`X 0 ^ α - X 1 ^ α`. -/
theorem apolarIdeal_example2_gt {s α : ℕ} (hs : 0 < s) (hsα : s < α) :
    apolarIdeal (normBinomial 0 s α) =
      Ideal.span {X 0 * X 1 ^ (s + 1), X 0 ^ α - X 1 ^ α} := by
  have hα : 1 ≤ α := by omega
  have hF : (normBinomial 0 s α).IsHomogeneous (0 + s + α) := isHomogeneous_normBinomial 0 s α
  have hF0 : normBinomial 0 s α ≠ 0 := normBinomial_ne_zero hα
  let g₁ : MvPolynomial (Fin 2) ℂ := X 0 * X 1 ^ (s + 1)
  let g₂ : MvPolynomial (Fin 2) ℂ := X 0 ^ α - X 1 ^ α
  have hg₁_eq : g₁ = altSumPoly 0 1 (s + 1) α := by
    rw [altSumPoly_def, Finset.sum_range_one]
    simp [g₁, binaryMonomial_def]
  have hg₂_eq : g₂ = altSumPoly 1 α 0 α := by
    rw [altSumPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [g₂, binaryMonomial_def, pow_zero, map_one, one_mul, zero_mul, Nat.sub_zero, add_zero,
      pow_one, map_neg, Nat.sub_self, zero_add]
    ring
  have hg₁_mem : g₁ ∈ apolarIdeal (normBinomial 0 s α) := by
    rw [hg₁_eq]
    exact altSumPoly_mem_apolarIdeal (by omega) (by omega) (by omega) (by omega) (by omega)
  have hg₂_mem : g₂ ∈ apolarIdeal (normBinomial 0 s α) := by
    rw [hg₂_eq]
    exact altSumPoly_mem_apolarIdeal (by omega) (by omega) (by omega) (by omega) (by omega)
  have hg₁_hom : g₁.IsHomogeneous (s + 2) := by
    convert (isHomogeneous_X (R := ℂ) (0 : Fin 2)).mul
      (isHomogeneous_X_pow (R := ℂ) (1 : Fin 2) (s + 1)) using 1
    omega
  have hg₂_hom : g₂.IsHomogeneous α :=
    (isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) α).sub
      (isHomogeneous_X_pow (R := ℂ) (1 : Fin 2) α)
  have hg₁_ne : g₁ ≠ 0 :=
    mul_ne_zero (X_ne_zero (0 : Fin 2)) (pow_ne_zero _ (X_ne_zero (1 : Fin 2)))
  have hg₂_eval01 : eval (![0, 1] : Fin 2 → ℂ) g₂ = -1 := by
    simp [g₂, zero_pow (by omega : α ≠ 0)]
  have hg₂_eval10 : eval (![1, 0] : Fin 2 → ℂ) g₂ = 1 := by
    simp [g₂, zero_pow (by omega : α ≠ 0)]
  have hg₂_ne : g₂ ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hg₂_eval10, h0, map_zero])
  have hcop0 : IsRelPrime (X 0 : MvPolynomial (Fin 2) ℂ) g₂ := by
    refine irreducible_X_zero.isRelPrime_iff_not_dvd.mpr fun ⟨q, hq⟩ ↦ ?_
    have hev := congrArg (eval (![0, 1] : Fin 2 → ℂ)) hq
    simp [hg₂_eval01] at hev
  have hcop1 : IsRelPrime (X 1 : MvPolynomial (Fin 2) ℂ) g₂ := by
    refine irreducible_X_one.isRelPrime_iff_not_dvd.mpr fun ⟨q, hq⟩ ↦ ?_
    have hev := congrArg (eval (![1, 0] : Fin 2 → ℂ)) hq
    simp [hg₂_eval10] at hev
  have hcop : IsRelPrime g₁ g₂ := hcop0.mul_left (hcop1.pow_left (m := s + 1))
  by_cases h2 : s + 2 ≤ α
  · obtain ⟨_, _, _, hmin, _⟩ :=
      binomial_case2i_apolar (r := 0) (s := s) (α := α) (q := 0) (j := 0)
        hα (Nat.zero_le s) (by omega) (by omega) (by omega) (by omega)
    have hmin' : ∀ (h : MvPolynomial (Fin 2) ℂ) (k : ℕ),
        h ∈ apolarIdeal (normBinomial 0 s α) → h.IsHomogeneous k → h ≠ 0 →
          s + 2 ≤ h.totalDegree := by
      intro h k hh hhk hh0
      rw [totalDegree_eq_of_isHomogeneous hhk hh0]
      have := hmin h k hh hhk hh0
      omega
    exact (apolarIdeal_eq_span_pair hF hF0 hg₁_mem hg₁_hom hg₁_ne hmin' hg₂_mem hg₂_hom hg₂_ne hcop
      (by omega)).symm
  · obtain ⟨_, _, _, hmin, _⟩ :=
      binomial_case2iv_apolar (r := 0) (s := s) (α := α) (q := 0) (j := 0)
        hα (Nat.zero_le s) (by omega) (by omega) (by omega) (by omega)
    have hmin' : ∀ (h : MvPolynomial (Fin 2) ℂ) (k : ℕ),
        h ∈ apolarIdeal (normBinomial 0 s α) → h.IsHomogeneous k → h ≠ 0 →
          α ≤ h.totalDegree := by
      intro h k hh hhk hh0
      rw [totalDegree_eq_of_isHomogeneous hhk hh0]
      have := hmin h k hh hhk hh0
      omega
    have hspan := apolarIdeal_eq_span_pair hF hF0 hg₂_mem hg₂_hom hg₂_ne hmin' hg₁_mem hg₁_hom
      hg₁_ne hcop.symm (by omega)
    rw [Set.pair_comm] at hspan
    exact hspan.symm

/-- **Example (`\label{Examples:thm}`, part (2), Waring rank)**: for `r = 0`, `0 < s`, and `1 ≤ α`,
the Waring rank of `normBinomial 0 s α` is `s + 1` if `α ≤ s` and `α` if `s < α`. -/
theorem waringRank_example2 {s α : ℕ} (hs : 0 < s) (hα : 1 ≤ α) :
    MvPolynomial.waringRank (normBinomial 0 s α) (s + α) = if α ≤ s then s + 1 else α := by
  have h := waringRank_binaryBinomial_eq (normBinomialCoeff_ne_zero 0 s α) (one_ne_zero (α := ℂ))
    (Nat.zero_le s) hα
  rw [← normBinomial_def, zero_add, binomialWaringRank_def] at h
  rw [h]
  simp only [Nat.zero_mod, Nat.cast_zero, zero_add]
  by_cases hαs : α ≤ s
  · rw [ite_eq_left (by omega), ite_eq_left hαs]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right hαs, Nat.sub_zero]

/-- General-coefficient form of part (2) for any nonzero `a, b ∈ ℂ`. -/
theorem waringRank_example2_general {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    {s α : ℕ} (hs : 0 < s) (hα : 1 ≤ α) :
    MvPolynomial.waringRank (binaryBinomial ℂ a b 0 s α) (s + α) =
      if α ≤ s then s + 1 else α := by
  have h := waringRank_binaryBinomial_eq_normBinomial ha hb (r := 0) (s := s) hα
  rw [zero_add] at h
  rw [h]
  exact waringRank_example2 hs hα

end WorkedExamples

/-! ### 4. Trinomial Example: Coefficient Dependence of Waring Rank -/

section TrinomialExample

/-- The symmetric `2 × 2` matrix `![![1, 1 / 2], ![1 / 2, 1]]` associated to the quadratic
trinomial `X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2`. -/
noncomputable def trinomialMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![1, 1 / 2], ![1 / 2, 1]]

/-- Definitional expansion of `trinomialMatrix`. -/
theorem trinomialMatrix_def :
    trinomialMatrix = (![![1, 1 / 2], ![1 / 2, 1]] : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

/-- **Example (`\label{Example:Trinomial}`, quadratic form representation)**:
`X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 = ∑ i, ∑ j, C (trinomialMatrix i j) * X i * X j`. -/
theorem trinomial_matrix_eq :
    (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) =
      ∑ i : Fin 2, ∑ j : Fin 2, C (trinomialMatrix i j) * X i * X j := by
  rw [trinomialMatrix_def]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul]
  have hhalf : (C ((1 : ℂ) / 2) + C ((1 : ℂ) / 2) : MvPolynomial (Fin 2) ℂ) = 1 := by
    rw [← map_add]
    norm_num
  calc
    (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) =
        X 0 * X 0 + (C ((1 : ℂ) / 2) + C ((1 : ℂ) / 2)) * (X 0 * X 1) + X 1 * X 1 := by
      rw [hhalf]; ring
    _ = _ := by ring

/-- The determinant of `trinomialMatrix` is `3 / 4 ≠ 0`. -/
theorem trinomial_matrix_det : trinomialMatrix.det = 3 / 4 := by
  rw [Matrix.det_fin_two, trinomialMatrix_def]
  norm_num

/-- **Example (`\label{Example:Trinomial}`, matrix rank)**: `trinomialMatrix` has rank `2`. -/
theorem trinomial_matrix_rank : trinomialMatrix.rank = 2 := by
  have hdet : IsUnit trinomialMatrix.det := by
    rw [trinomial_matrix_det, isUnit_iff_ne_zero]
    norm_num
  have hbij : Function.Bijective trinomialMatrix.mulVecLin := by
    refine ⟨?_, ?_⟩
    · intro u v huv
      have h1 := congrArg (fun w ↦ trinomialMatrix⁻¹.mulVec w) huv
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at h1
      exact h1
    · intro w
      refine ⟨trinomialMatrix⁻¹.mulVec w, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hbij.2, finrank_top, Module.finrank_fin_fun]

/-- **Example (`\label{Example:Trinomial}`, first trinomial)**: the quadratic trinomial
`X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2` has Waring rank `2`. -/
theorem waringRank_trinomial_one :
    MvPolynomial.waringRank (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) 2 = 2 := by
  set F : MvPolynomial (Fin 2) ℂ := X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2
  have hF_hom : F.IsHomogeneous 2 := by
    refine ((isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) 2).add ?_).add
      (isHomogeneous_X_pow (R := ℂ) (1 : Fin 2) 2)
    convert (isHomogeneous_X (R := ℂ) (0 : Fin 2)).mul (isHomogeneous_X (R := ℂ) (1 : Fin 2))
  have hle : MvPolynomial.waringRank F 2 ≤ 2 := by
    refine waringRank_le_of_hasWaringDecomp ?_
    refine ⟨![1, 3 / 4], ![![1, 1 / 2], ![0, 1]], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact fun h0 ↦ one_ne_zero (congrFun h0 (0 : Fin 2))
      · exact fun h0 ↦ one_ne_zero (congrFun h0 (1 : Fin 2))
    · simp only [F, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, linearForm_def,
        map_one, one_mul, map_zero, zero_mul, zero_add]
      have h1 : (C ((1 : ℂ) / 2) + C ((1 : ℂ) / 2) : MvPolynomial (Fin 2) ℂ) = 1 := by
        rw [← map_add]; norm_num
      have h2 : (C ((1 : ℂ) / 2) ^ 2 + C ((3 : ℂ) / 4) : MvPolynomial (Fin 2) ℂ) = 1 := by
        rw [← map_pow, ← map_add]; norm_num
      calc
        (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) =
            X 0 ^ 2 + (C ((1 : ℂ) / 2) + C ((1 : ℂ) / 2)) * (X 0 * X 1) +
              (C ((1 : ℂ) / 2) ^ 2 + C ((3 : ℂ) / 4)) * X 1 ^ 2 := by
          rw [h1, h2]; ring
        _ = _ := by ring
  have hge : 2 ≤ MvPolynomial.waringRank F 2 := by
    rw [le_waringRank_iff hF_hom]
    rintro r ⟨α, v, _, hdecomp⟩
    by_contra hlt
    have hr : r = 0 ∨ r = 1 := by omega
    rcases hr with rfl | rfl
    · simp only [Finset.univ_eq_empty, Finset.sum_empty] at hdecomp
      have hev := congrArg (eval (![1, 0] : Fin 2 → ℂ)) hdecomp
      simp [F] at hev
    · simp only [Fin.sum_univ_one, linearForm_def, Fin.sum_univ_two] at hdecomp
      set c : ℂ := α 0
      set a : ℂ := v 0 0
      set b : ℂ := v 0 1
      have h10 : 1 = c * a ^ 2 := by
        have hev := congrArg (eval (![1, 0] : Fin 2 → ℂ)) hdecomp
        simpa [F, c, a, b] using hev
      have h01 : 1 = c * b ^ 2 := by
        have hev := congrArg (eval (![0, 1] : Fin 2 → ℂ)) hdecomp
        simpa [F, c, a, b] using hev
      have h11 : (3 : ℂ) = c * (a + b) ^ 2 := by
        have hev := congrArg (eval (![1, 1] : Fin 2 → ℂ)) hdecomp
        simp only [F, map_add, map_mul, map_pow, eval_X, eval_C, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_pow, mul_one] at hev
        linear_combination hev
      have h2ab : 2 * (c * a * b) = 1 := by
        linear_combination -h11 + h10 + h01
      have hsq : (2 * (c * a * b)) ^ 2 = 4 := by
        calc
          (2 * (c * a * b)) ^ 2 = 4 * ((c * a ^ 2) * (c * b ^ 2)) := by ring
          _ = 4 * (1 * 1) := by rw [← h10, ← h01]
          _ = 4 := by ring
      rw [h2ab] at hsq
      norm_num at hsq
  exact le_antisymm hle hge

/-- The Waring rank of `X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2` equals the rank of `trinomialMatrix`. -/
theorem waringRank_trinomial_one_eq_rank :
    MvPolynomial.waringRank (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) 2 =
      trinomialMatrix.rank := by
  rw [waringRank_trinomial_one, trinomial_matrix_rank]

/-- **Example (`\label{Example:Trinomial}`, perfect-square trinomial)**:
`X 0 ^ 2 + C 2 * X 0 * X 1 + X 1 ^ 2 = (X 0 + X 1) ^ 2`. -/
theorem trinomial_two_eq_sq :
    (X 0 ^ 2 + C 2 * X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) = (X 0 + X 1) ^ 2 := by
  rw [show (C (2 : ℂ) : MvPolynomial (Fin 2) ℂ) = 2 from map_ofNat C 2]
  ring

/-- **Example (`\label{Example:Trinomial}`, second trinomial)**: the quadratic trinomial
`X 0 ^ 2 + C 2 * X 0 * X 1 + X 1 ^ 2` has Waring rank `1`. -/
theorem waringRank_trinomial_two :
    MvPolynomial.waringRank
        (X 0 ^ 2 + C 2 * X 0 * X 1 + X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) 2 = 1 := by
  set G : MvPolynomial (Fin 2) ℂ := X 0 ^ 2 + C 2 * X 0 * X 1 + X 1 ^ 2
  have hG_hom : G.IsHomogeneous 2 := by
    rw [show G = (X 0 + X 1) ^ 2 from trinomial_two_eq_sq]
    exact ((isHomogeneous_X (R := ℂ) (0 : Fin 2)).add
      (isHomogeneous_X (R := ℂ) (1 : Fin 2))).pow 2
  have hle : MvPolynomial.waringRank G 2 ≤ 1 := by
    refine waringRank_le_of_hasWaringDecomp ?_
    refine ⟨![1], ![![1, 1]], fun i h0 ↦ ?_, ?_⟩
    · fin_cases i
      exact one_ne_zero (congrFun h0 (0 : Fin 2))
    · simp only [Fin.sum_univ_one, Matrix.cons_val_zero, map_one, one_mul, linearForm_def,
        Fin.sum_univ_two, Matrix.cons_val_one]
      exact trinomial_two_eq_sq
  have hge : 1 ≤ MvPolynomial.waringRank G 2 := by
    rw [le_waringRank_iff hG_hom]
    rintro r ⟨α, v, _, hdecomp⟩
    by_contra hlt
    obtain rfl : r = 0 := by omega
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hdecomp
    have hev := congrArg (eval (![1, 0] : Fin 2 → ℂ)) hdecomp
    simp [G] at hev
  exact le_antisymm hle hge

end TrinomialExample

end Papers.arxiv_2106_15658
