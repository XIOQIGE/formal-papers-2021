module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly V. Kocharovsky, Vladimir V.
   Kocharovsky, Vladimir Yu. Martyanov, Sergey V. Tarasov, "Exact recursive calculation of
   circulant permanents: A band of different diagonals inside a uniform matrix",
   arXiv:2109.01740 (v1), https://arxiv.org/abs/2109.01740, DOI:
   https://doi.org/10.3390/e23111423. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01740.MenageThree
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees

import Mathlib.Tactic.Ring

/-!
# Variable Elimination (Remark 3.3), Trivariate Polynomial (Conclusions), and Errata Witnesses

Formalization of Remark 3.3 (eliminating `B_{(n)}` via Eq. (``) to obtain the closed
six-equation 4th-order system for `(A_n, A(*)_n, A_{(n)}, A(*)_{(n)}, B_n, C^{(1)}_n)` when
`7 ≤ n`), Conclusions (trivariate permanental polynomial `` and total degree
`n`), and explicit counterexample witnesses for the typographical slips in `main.tex`.

## Main declarations

* `b3Sum_eq_via_reb`, `reaSum_elim_b3Sum`, `reaSum_star_elim_b3Sum`, `rebSum_elim_b3Sum`,
  `rec_elim_b3Sum`: Remark 3.3 elimination solving Eq. (``) for `B_{(m)}` (`5 ≤ m`)
  in terms of basis permanents `(B, A, A(*))` and substituting into Eqs. (``),
  (``), (``), and (``) (`7 ≤ n`).
* `remark_3_3_rebSum_noneliminating_n7`: counterexample witness at `n = 7, c = (2, 3, 5)` showing
  that Eq. (``) leaves `B_{(4)} = 139 ≠ 0` and `B_{(5)} = 1443 ≠ 0` uneliminated.
* `menageThreePolyCoeff`, `menageThreePolyCoeff_eq_zero_of_lt`, `menageThreePolyCoeff_top`,
  `C3_eq_sum_menageThreePolyCoeff`, `C3_eq_sum_constrained_polyCoeff`, `band3PermPoly`,
  `eval_band3PermPoly`, `band3PermPoly_coeff`, `totalDegree_band3PermPoly`,
  `menageThree_eq_polyCoeff`: trivariate permanental polynomial (``), total
  degree `n`, and constant-term identity `U^3_n = P_{0,0,0}`.
* `circulant_dft_plusSign_counterexample_n3`, `matR_printed_formula_counterexample_n4`:
  explicit witnesses for the typographical slips in Eq. (``, line 79) and Eq.
  (``, line 120).

## Source correspondence

Corresponds to `main.tex`:
* Remark 3.3 (line 525): `b3Sum_eq_via_reb`, `reaSum_elim_b3Sum`, `reaSum_star_elim_b3Sum`,
  `rebSum_elim_b3Sum`, `rec_elim_b3Sum`, `remark_3_3_rebSum_noneliminating_n7`.
* Conclusions Eq. (``, lines 581–595): `menageThreePolyCoeff`,
  `C3_eq_sum_menageThreePolyCoeff`, `C3_eq_sum_constrained_polyCoeff`, `band3PermPoly`,
  `eval_band3PermPoly`, `band3PermPoly_coeff`, `totalDegree_band3PermPoly`,
  `menageThree_eq_polyCoeff`.
* Definition 2 (``, line 79): `circulant_dft_plusSign_counterexample_n3`.
* Definition 5 (``, line 120): `matR_printed_formula_counterexample_n4`.

## Formalization Notes

* Eq. (``, line 79) prints `+2\pi i j(l-1)/n` in `\lambda_l` instead of
  `-2\pi i j(l-1)/n` (`circulant_dft_plusSign_counterexample_n3`).
* Eq. (``, line 120) prints `(1 - c_l^1)` instead of `(1 - \tilde{c}_l^1)`
  (`matR_printed_formula_counterexample_n4`).
* Remark 3.3 (line 525) cites Eq. (``) instead of Eq. (``) for
  solving `B_{(n)}` purely in terms of the basis permanents `(A, A(*), B)`
  (`remark_3_3_rebSum_noneliminating_n7`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2109_01740

/-! ### Remark 3.3: Elimination of `B_{(n)}` via Eq. (``) -/

section Remark33Elimination

private def fastPerm : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n + 1, M =>
    ((List.finRange (n + 1)).map fun j ↦
      let a := M 0 j
      if a = 0 then 0 else a * fastPerm n (minor1 M 0 j)).sum

private lemma sum_univ_eq_list_sum_finRange :
    ∀ {n : ℕ} (f : Fin n → ℤ), (∑ j : Fin n, f j) = ((List.finRange n).map f).sum
  | 0, _ => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_succ, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map,
      sum_univ_eq_list_sum_finRange (fun j ↦ f j.succ)]
    rfl

private lemma perm_eq_fastPerm :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ), perm M = fastPerm n M
  | 0, M => perm_fin_zero M
  | n + 1, M => by
    rw [perm_succ_row_zero, fastPerm, sum_univ_eq_list_sum_finRange]
    congr 1
    refine List.map_congr_left fun j _ ↦ ?_
    dsimp only
    by_cases h : M 0 j = 0
    · simp [h]
    · rw [ite_eq_right h, perm_eq_fastPerm n (minor1 M 0 j)]

private def fastSumColOnes (f : (m : ℕ) → Matrix (Fin m) (Fin m) ℤ) (n : ℕ) : ℤ :=
  ((List.finRange (n - 1)).map fun l ↦ fastPerm (n - 1) (colOnes (f (n - 1)) l)).sum

private lemma sumColOnes_eq_fastSumColOnes (f : (m : ℕ) → Matrix (Fin m) (Fin m) ℤ) (n : ℕ) :
    sumColOnes f n = fastSumColOnes f n := by
  rw [sumColOnes_def, fastSumColOnes, sum_univ_eq_list_sum_finRange]
  congr 1
  refine List.map_congr_left fun l _ ↦ ?_
  exact perm_eq_fastPerm (n - 1) (colOnes (f (n - 1)) l)

/-- Remark 3.3 (solving Eq. (``) for `B_{(m)}`, `5 ≤ m`): expresses `B_{(m)}`
purely in terms of the basis permanents `B`, `A`, and `A(*)`. -/
theorem b3Sum_eq_via_reb {R : Type*} [CommRing R] {m : ℕ} (hm : 5 ≤ m) (c₀ c₁ c₂ : R) :
    B3Sum m c₀ c₁ c₂ =
      B3 m c₀ c₁ c₂ - c₁ * B3 (m - 1) c₀ c₁ c₂ + (1 - c₀) * A3 (m - 1) c₀ c₁ c₂ +
        (1 - c₂) * A3 (m - 1) c₂ c₁ c₀ + (1 - c₀) ^ 2 * A3 (m - 2) c₀ c₁ c₂ +
        (1 - c₂) ^ 2 * A3 (m - 2) c₂ c₁ c₀ - (1 - c₀) * (1 - c₂) * B3 (m - 2) c₀ c₁ c₂ := by
  have h := reb_eq hm c₀ c₁ c₂
  linear_combination -h

/-- Remark 3.3 (`` with `B_{(n-1)}`, `B_{(n-2)}` eliminated via Eq. (``)
for `7 ≤ n`): expresses `A_{(n)}` in the closed six-variable system down to order `n - 4`. -/
theorem reaSum_elim_b3Sum {R : Type*} [CommRing R] {n : ℕ} (hn : 7 ≤ n) (c₀ c₁ c₂ : R) :
    A3Sum n c₀ c₁ c₂ =
      ((n - 3 : ℕ) : R) * C3ColOne (n - 2) c₀ c₁ c₂ + A3ColTwo (n - 2) c₀ c₁ c₂ +
        A3 (n - 1) c₀ c₁ c₂ + 2 * (1 - c₂) * A3Sum (n - 1) c₂ c₁ c₀ +
        (1 - c₁) * (B3 (n - 1) c₀ c₁ c₂ - c₁ * B3 (n - 2) c₀ c₁ c₂ +
          (1 - c₀) * A3 (n - 2) c₀ c₁ c₂ + (1 - c₂) * A3 (n - 2) c₂ c₁ c₀ +
          (1 - c₀) ^ 2 * A3 (n - 3) c₀ c₁ c₂ + (1 - c₂) ^ 2 * A3 (n - 3) c₂ c₁ c₀ -
          (1 - c₀) * (1 - c₂) * B3 (n - 3) c₀ c₁ c₂) +
        (1 - c₀) * A3 (n - 2) c₀ c₁ c₂ + (c₁ + c₂ - 2) * A3 (n - 2) c₂ c₁ c₀ -
        c₂ * (1 - c₂) * A3Sum (n - 2) c₂ c₁ c₀ -
        2 * (1 - c₀) * (1 - c₂) * (B3 (n - 2) c₀ c₁ c₂ - c₁ * B3 (n - 3) c₀ c₁ c₂ +
          (1 - c₀) * A3 (n - 3) c₀ c₁ c₂ + (1 - c₂) * A3 (n - 3) c₂ c₁ c₀ +
          (1 - c₀) ^ 2 * A3 (n - 4) c₀ c₁ c₂ + (1 - c₂) ^ 2 * A3 (n - 4) c₂ c₁ c₀ -
          (1 - c₀) * (1 - c₂) * B3 (n - 4) c₀ c₁ c₂) -
        (2 + c₀ - c₁ - c₂) * (1 - c₂) * A3 (n - 3) c₂ c₁ c₀ +
        (1 - c₀) * (1 - c₂) ^ 2 * A3 (n - 4) c₂ c₁ c₀ := by
  have ha := rea_sum_eq hn c₀ c₁ c₂
  have hb1 := b3Sum_eq_via_reb (by omega : 5 ≤ n - 1) c₀ c₁ c₂
  have hb2 := b3Sum_eq_via_reb (by omega : 5 ≤ n - 2) c₀ c₁ c₂
  rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega] at hb1
  rw [show n - 2 - 1 = n - 3 by omega, show n - 2 - 2 = n - 4 by omega] at hb2
  rw [hb1, hb2] at ha
  exact ha

/-- Remark 3.3 `(*)`-conjugated counterpart (`` with `B_{(n-1)}`, `B_{(n-2)}`
eliminated via Eq. (``) for `7 ≤ n`). -/
theorem reaSum_star_elim_b3Sum {R : Type*} [CommRing R] {n : ℕ} (hn : 7 ≤ n) (c₀ c₁ c₂ : R) :
    A3Sum n c₂ c₁ c₀ =
      ((n - 3 : ℕ) : R) * C3ColOne (n - 2) c₀ c₁ c₂ + A3ColTwo (n - 2) c₂ c₁ c₀ +
        A3 (n - 1) c₂ c₁ c₀ + 2 * (1 - c₀) * A3Sum (n - 1) c₀ c₁ c₂ +
        (1 - c₁) * (B3 (n - 1) c₀ c₁ c₂ - c₁ * B3 (n - 2) c₀ c₁ c₂ +
          (1 - c₂) * A3 (n - 2) c₂ c₁ c₀ + (1 - c₀) * A3 (n - 2) c₀ c₁ c₂ +
          (1 - c₂) ^ 2 * A3 (n - 3) c₂ c₁ c₀ + (1 - c₀) ^ 2 * A3 (n - 3) c₀ c₁ c₂ -
          (1 - c₂) * (1 - c₀) * B3 (n - 3) c₀ c₁ c₂) +
        (1 - c₂) * A3 (n - 2) c₂ c₁ c₀ + (c₁ + c₀ - 2) * A3 (n - 2) c₀ c₁ c₂ -
        c₀ * (1 - c₀) * A3Sum (n - 2) c₀ c₁ c₂ -
        2 * (1 - c₂) * (1 - c₀) * (B3 (n - 2) c₀ c₁ c₂ - c₁ * B3 (n - 3) c₀ c₁ c₂ +
          (1 - c₂) * A3 (n - 3) c₂ c₁ c₀ + (1 - c₀) * A3 (n - 3) c₀ c₁ c₂ +
          (1 - c₂) ^ 2 * A3 (n - 4) c₂ c₁ c₀ + (1 - c₀) ^ 2 * A3 (n - 4) c₀ c₁ c₂ -
          (1 - c₂) * (1 - c₀) * B3 (n - 4) c₀ c₁ c₂) -
        (2 + c₂ - c₁ - c₀) * (1 - c₀) * A3 (n - 3) c₀ c₁ c₂ +
        (1 - c₂) * (1 - c₀) ^ 2 * A3 (n - 4) c₀ c₁ c₂ := by
  have h := reaSum_elim_b3Sum hn c₂ c₁ c₀
  have hc1s := C3ColOne_star (by omega : 3 ≤ n - 1) c₀ c₁ c₂
  rw [show n - 1 - 1 = n - 2 by omega] at hc1s
  rw [hc1s, B3_star (by omega : 3 ≤ n - 1), B3_star (by omega : 3 ≤ n - 2),
    B3_star (by omega : 3 ≤ n - 3), B3_star (by omega : 3 ≤ n - 4)] at h
  exact h

/-- Remark 3.3 (`` with `B_{(n)}`, `B_{(n-2)}` eliminated via Eq. (``)
for `7 ≤ n`): yields the closed 4th-order recurrence for `B_n` with `B_{n-2}` cancelling. -/
theorem rebSum_elim_b3Sum {R : Type*} [CommRing R] {n : ℕ} (hn : 7 ≤ n) (c₀ c₁ c₂ : R) :
    B3 n c₀ c₁ c₂ =
      ((n - 3 : ℕ) : R) * C3ColOne (n - 2) c₀ c₁ c₂ + c₁ * B3 (n - 1) c₀ c₁ c₂ +
        c₁ * (1 - c₀) * (1 - c₂) * B3 (n - 3) c₀ c₁ c₂ +
        (1 - c₀) ^ 2 * (1 - c₂) ^ 2 * B3 (n - 4) c₀ c₁ c₂ +
        (1 - c₀) * A3Sum (n - 1) c₀ c₁ c₂ + (1 - c₂) * A3Sum (n - 1) c₂ c₁ c₀ +
        c₀ * A3 (n - 1) c₀ c₁ c₂ + c₂ * A3 (n - 1) c₂ c₁ c₀ -
        (1 - c₀) ^ 2 * A3 (n - 2) c₀ c₁ c₂ - (1 - c₂) ^ 2 * A3 (n - 2) c₂ c₁ c₀ -
        (1 - c₀) ^ 2 * (2 - c₂) * A3 (n - 3) c₀ c₁ c₂ -
        (1 - c₂) ^ 2 * (2 - c₀) * A3 (n - 3) c₂ c₁ c₀ -
        (1 - c₀) ^ 3 * (1 - c₂) * A3 (n - 4) c₀ c₁ c₂ -
        (1 - c₀) * (1 - c₂) ^ 3 * A3 (n - 4) c₂ c₁ c₀ := by
  have hbs := reb_sum_eq (by omega : 6 ≤ n) c₀ c₁ c₂
  have hb0 := b3Sum_eq_via_reb (by omega : 5 ≤ n) c₀ c₁ c₂
  have hb2 := b3Sum_eq_via_reb (by omega : 5 ≤ n - 2) c₀ c₁ c₂
  rw [show n - 2 - 1 = n - 3 by omega, show n - 2 - 2 = n - 4 by omega] at hb2
  linear_combination hbs - hb0 - (1 - c₀) * (1 - c₂) * hb2

/-- Remark 3.3 (`` with `B_{(n-2)}` eliminated via Eq. (``) for `7 ≤ n`):
yields the closed 4th-order recurrence for `C^{(1)}_{n-1}`. -/
theorem rec_elim_b3Sum {R : Type*} [CommRing R] {n : ℕ} (hn : 7 ≤ n) (c₀ c₁ c₂ : R) :
    C3ColOne (n - 1) c₀ c₁ c₂ =
      ((n - 3 : ℕ) : R) * C3ColOne (n - 2) c₀ c₁ c₂ + A3 (n - 1) c₀ c₁ c₂ +
        A3 (n - 1) c₂ c₁ c₀ + B3 (n - 1) c₀ c₁ c₂ +
        (1 - c₀) * (A3Sum (n - 1) c₀ c₁ c₂ - A3 (n - 1) c₀ c₁ c₂) +
        (1 - c₂) * (A3Sum (n - 1) c₂ c₁ c₀ - A3 (n - 1) c₂ c₁ c₀) -
        (1 - c₀) * (1 - c₂) * (B3 (n - 2) c₀ c₁ c₂ - c₁ * B3 (n - 3) c₀ c₁ c₂ +
          (1 - c₀) * A3 (n - 3) c₀ c₁ c₂ + (1 - c₂) * A3 (n - 3) c₂ c₁ c₀ +
          (1 - c₀) ^ 2 * A3 (n - 4) c₀ c₁ c₂ + (1 - c₂) ^ 2 * A3 (n - 4) c₂ c₁ c₀ -
          (1 - c₀) * (1 - c₂) * B3 (n - 4) c₀ c₁ c₂) -
        (1 - c₀) ^ 2 * (A3 (n - 2) c₀ c₁ c₂ + A3 (n - 3) c₀ c₁ c₂) -
        (1 - c₂) ^ 2 * (A3 (n - 2) c₂ c₁ c₀ + A3 (n - 3) c₂ c₁ c₀) := by
  have hc := rec_eq (by omega : 6 ≤ n) c₀ c₁ c₂
  have hb2 := b3Sum_eq_via_reb (by omega : 5 ≤ n - 2) c₀ c₁ c₂
  rw [show n - 2 - 1 = n - 3 by omega, show n - 2 - 2 = n - 4 by omega] at hb2
  rw [hb2] at hc
  exact hc

/-- Counterexample witness at `n = 7`, `(c₀, c₁, c₂) = (2, 3, 5)` for Remark 3.3 (`main.tex`,
line 525): Eq. (``) does not solve `B_{(n)}` in terms of basis permanents alone,
leaving `B_{(4)} = 139 ≠ 0` and `B_{(5)} = 1443 ≠ 0` (so literal substitution into
`` and `` retains nonzero `B_{(·)}` terms). -/
theorem remark_3_3_rebSum_noneliminating_n7 :
    B3Sum 4 (2 : ℤ) 3 5 = 139 ∧ B3Sum 5 (2 : ℤ) 3 5 = 1443 ∧
      (1 - (3 : ℤ)) * (-(1 - 2) * (1 - 5) * B3Sum 4 2 3 5) ≠ 0 ∧
      -(2 : ℤ) * (1 - 2) * (1 - 5) * B3Sum 5 2 3 5 ≠ 0 ∧
      -(1 - (2 : ℤ)) * (1 - 5) * B3Sum 5 2 3 5 ≠ 0 := by
  have hb4 : B3Sum 4 (2 : ℤ) 3 5 = 139 := by
    rw [B3Sum_def, sumColOnes_eq_fastSumColOnes]
    decide
  have hb5 : B3Sum 5 (2 : ℤ) 3 5 = 1443 := by
    rw [B3Sum_def, sumColOnes_eq_fastSumColOnes]
    decide
  rw [hb4, hb5]
  decide

end Remark33Elimination

/-! ### Conclusions: Trivariate permanental polynomial (``) -/

section TrivariatePolynomial

/-- Coefficient `P_{j₀, j₁, j₂}` of `c₀^{j₀} c₁^{j₁} c₂^{j₂}` in the trivariate permanental
polynomial `C_n(c₀, c₁, c₂)` (``), counting permutations `σ ∈ S_n` hitting the
three band diagonals `(σ(p) - p) mod n = 0, 1, 2` exactly `j₀, j₁, j₂` times. -/
@[expose] def menageThreePolyCoeff (n j₀ j₁ j₂ : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
    (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 0).card = j₀ ∧
    (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 1).card = j₁ ∧
    (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 2).card = j₂).card

theorem menageThreePolyCoeff_def (n j₀ j₁ j₂ : ℕ) :
    menageThreePolyCoeff n j₀ j₁ j₂ =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 0).card = j₀ ∧
        (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 1).card = j₁ ∧
        (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 2).card = j₂).card := rfl

/-- Total degree constraint (``): `P_{j₀, j₁, j₂} = 0` whenever
`n < j₀ + j₁ + j₂`. -/
theorem menageThreePolyCoeff_eq_zero_of_lt {n j₀ j₁ j₂ : ℕ} (h : n < j₀ + j₁ + j₂) :
    menageThreePolyCoeff n j₀ j₁ j₂ = 0 := by
  rw [menageThreePolyCoeff_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ ⟨h0, h1, h2⟩
  let s0 := Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 0
  let s1 := Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 1
  let s2 := Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 2
  have d01 : Disjoint s0 s1 := Finset.disjoint_filter.2 fun _ _ a b ↦ by omega
  have d02 : Disjoint s0 s2 := Finset.disjoint_filter.2 fun _ _ a b ↦ by omega
  have d12 : Disjoint s1 s2 := Finset.disjoint_filter.2 fun _ _ a b ↦ by omega
  have hle : s0.card + s1.card + s2.card ≤ n := by
    rw [← Finset.card_union_of_disjoint d01,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨d02, d12⟩)]
    exact (Finset.card_le_univ _).trans (by simp)
  change s0.card = j₀ at h0
  change s1.card = j₁ at h1
  change s2.card = j₂ at h2
  omega

/-- Leading diagonal coefficient `P_{n, 0, 0} = 1` (witnessed uniquely by `σ = 1`). -/
theorem menageThreePolyCoeff_top (n : ℕ) : menageThreePolyCoeff n n 0 0 = 1 := by
  rw [menageThreePolyCoeff_def, Finset.card_eq_one]
  refine ⟨1, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
  · have hsub : ∀ p : Fin n, ((1 : Equiv.Perm (Fin n)) p - p).1 = 0 := fun p ↦ by
      have : NeZero n := ⟨by have := p.isLt; omega⟩
      simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.filter_true_of_mem fun p _ ↦ hsub p, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.filter_false_of_mem fun p _ ↦ by rw [hsub p]; decide, Finset.card_empty]
    · rw [Finset.filter_false_of_mem fun p _ ↦ by rw [hsub p]; decide, Finset.card_empty]
  · intro σ hσ
    rcases (Finset.mem_filter.1 hσ).2 with ⟨h0, _, _⟩
    have hsub : (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 0) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using h0)
    ext p
    have hmem : p ∈ Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 0 := by
      rw [hsub]; exact Finset.mem_univ p
    have hp : (σ p - p).1 = 0 := (Finset.mem_filter.1 hmem).2
    have : NeZero n := ⟨by have := p.isLt; omega⟩
    exact congrArg Fin.val (sub_eq_zero.1 (Fin.ext hp))

private lemma prod_bandCirc_k3_eq_pow {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R)
    (σ : Equiv.Perm (Fin n)) :
    (∏ p : Fin n, bandCirc (n := n) (diag3Tuple c₀ c₁ c₂) p (σ p)) =
      c₀ ^ (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 0).card *
        c₁ ^ (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 1).card *
        c₂ ^ (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 2).card := by
  let s0 := Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 0
  let s1 := Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 1
  let s2 := Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 2
  have d01 : Disjoint s0 s1 := Finset.disjoint_filter.2 fun _ _ a b ↦ by omega
  have d02 : Disjoint s0 s2 := Finset.disjoint_filter.2 fun _ _ a b ↦ by omega
  have d12 : Disjoint s1 s2 := Finset.disjoint_filter.2 fun _ _ a b ↦ by omega
  have hterm : ∀ p : Fin n,
      bandCirc (n := n) (diag3Tuple c₀ c₁ c₂) p (σ p) =
        if p ∈ s0 then c₀ else if p ∈ s1 then c₁ else if p ∈ s2 then c₂ else 1 := by
    intro p
    simp only [s0, s1, s2, Finset.mem_filter, Finset.mem_univ, true_and, bandCirc_apply,
      bandRow_def]
    by_cases h0 : (σ p - p).1 = 0
    · have hlt : (σ p - p).1 < 3 := by omega
      rw [ite_eq_left h0, dite_eq_left hlt, show (⟨(σ p - p).1, hlt⟩ : Fin 3) = 0 from Fin.ext h0]
      rfl
    · rw [ite_eq_right h0]
      by_cases h1 : (σ p - p).1 = 1
      · have hlt : (σ p - p).1 < 3 := by omega
        rw [ite_eq_left h1, dite_eq_left hlt,
          show (⟨(σ p - p).1, hlt⟩ : Fin 3) = 1 from Fin.ext h1]
        rfl
      · rw [ite_eq_right h1]
        by_cases h2 : (σ p - p).1 = 2
        · have hlt : (σ p - p).1 < 3 := by omega
          rw [ite_eq_left h2, dite_eq_left hlt,
            show (⟨(σ p - p).1, hlt⟩ : Fin 3) = 2 from Fin.ext h2]
          rfl
        · rw [ite_eq_right h2, dite_eq_right (by omega)]
  simp_rw [hterm]
  rw [← Finset.prod_subset (Finset.subset_univ (s0 ∪ s1 ∪ s2)),
    Finset.prod_union (Finset.disjoint_union_left.2 ⟨d02, d12⟩), Finset.prod_union d01]
  · have hp0 : (∏ p ∈ s0, if p ∈ s0 then c₀ else if p ∈ s1 then c₁ else if p ∈ s2 then c₂ else 1) =
        c₀ ^ s0.card := by
      rw [Finset.prod_congr rfl fun p hp ↦ ite_eq_left hp, Finset.prod_const]
    have hp1 : (∏ p ∈ s1, if p ∈ s0 then c₀ else if p ∈ s1 then c₁ else if p ∈ s2 then c₂ else 1) =
        c₁ ^ s1.card := by
      rw [Finset.prod_congr rfl fun p hp ↦ by
        rw [ite_eq_right (Finset.disjoint_right.1 d01 hp), ite_eq_left hp], Finset.prod_const]
    have hp2 : (∏ p ∈ s2, if p ∈ s0 then c₀ else if p ∈ s1 then c₁ else if p ∈ s2 then c₂ else 1) =
        c₂ ^ s2.card := by
      rw [Finset.prod_congr rfl fun p hp ↦ by
        rw [ite_eq_right (Finset.disjoint_right.1 d02 hp),
          ite_eq_right (Finset.disjoint_right.1 d12 hp), ite_eq_left hp], Finset.prod_const]
    rw [hp0, hp1, hp2]
  · intro p _ hp
    simp only [Finset.mem_union, not_or] at hp
    rw [ite_eq_right hp.1.1, ite_eq_right hp.1.2, ite_eq_right hp.2]

/-- Conclusions (``): trivariate polynomial expansion
`C_n(c₀, c₁, c₂) = ∑_{j₀, j₁, j₂ = 0}^n P_{j₀, j₁, j₂} c₀^{j₀} c₁^{j₁} c₂^{j₂}`. -/
theorem C3_eq_sum_menageThreePolyCoeff {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) :
    C3 n c₀ c₁ c₂ =
      ∑ j₀ ∈ Finset.range (n + 1), ∑ j₁ ∈ Finset.range (n + 1), ∑ j₂ ∈ Finset.range (n + 1),
        (menageThreePolyCoeff n j₀ j₁ j₂ : R) * c₀ ^ j₀ * c₁ ^ j₁ * c₂ ^ j₂ := by
  rw [C3_def, perm_eq_sum_perm_row]
  simp_rw [prod_bandCirc_k3_eq_pow]
  let g : Equiv.Perm (Fin n) → ℕ × ℕ × ℕ := fun σ ↦
    ((Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 0).card,
     ((Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 1).card,
      (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 2).card))
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      g σ ∈ Finset.range (n + 1) ×ˢ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)) := by
    intro σ _
    simp only [g, Finset.mem_product, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp)),
      Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp)),
      Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product]
  refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  have hcongr :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ g σ = (j₀, j₁, j₂)),
        c₀ ^ (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 0).card *
          c₁ ^ (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 1).card *
          c₂ ^ (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 2).card) =
        ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ g σ = (j₀, j₁, j₂)),
          c₀ ^ j₀ * c₁ ^ j₁ * c₂ ^ j₂ := by
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hp := (Finset.mem_filter.1 hσ).2
    have h0 : (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 0).card = j₀ :=
      congrArg Prod.fst hp
    have h1 : (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 1).card = j₁ :=
      congrArg (Prod.fst ∘ Prod.snd) hp
    have h2 : (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 2).card = j₂ :=
      congrArg (Prod.snd ∘ Prod.snd) hp
    rw [h0, h1, h2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, menageThreePolyCoeff_def]
  have hfeq :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ g σ = (j₀, j₁, j₂)) =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 0).card = j₀ ∧
          (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 1).card = j₁ ∧
          (Finset.univ.filter fun p : Fin n ↦ (σ p - p).1 = 2).card = j₂) := by
    ext σ; simp [g]
  rw [hfeq]
  ring

/-- Conclusions (``): constrained sum with `j₀ + j₁ + j₂ ≤ n`. -/
theorem C3_eq_sum_constrained_polyCoeff {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) :
    C3 n c₀ c₁ c₂ =
      ∑ j₀ ∈ Finset.range (n + 1), ∑ j₁ ∈ Finset.range (n + 1), ∑ j₂ ∈ Finset.range (n + 1),
        if j₀ + j₁ + j₂ ≤ n then
          (menageThreePolyCoeff n j₀ j₁ j₂ : R) * c₀ ^ j₀ * c₁ ^ j₁ * c₂ ^ j₂
        else 0 := by
  rw [C3_eq_sum_menageThreePolyCoeff]
  refine Finset.sum_congr rfl fun j₀ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
    Finset.sum_congr rfl fun j₂ _ ↦ ?_
  by_cases h : j₀ + j₁ + j₂ ≤ n
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, menageThreePolyCoeff_eq_zero_of_lt (not_le.1 h)]
    simp

/-- Trivariate permanental polynomial `band3PermPoly R n ∈ R[c₀, c₁, c₂]` (``). -/
@[expose] noncomputable def band3PermPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin 3) R :=
  C3 n (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)

theorem band3PermPoly_def (R : Type*) [CommSemiring R] (n : ℕ) :
    band3PermPoly R n = C3 n (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) := rfl

/-- Evaluating `band3PermPoly R n` at `(c₀, c₁, c₂)` recovers `C_n(c₀, c₁, c₂)`. -/
@[simp]
theorem eval_band3PermPoly {R : Type*} [CommSemiring R] (n : ℕ) (c₀ c₁ c₂ : R) :
    MvPolynomial.eval ![c₀, c₁, c₂] (band3PermPoly R n) = C3 n c₀ c₁ c₂ := by
  rw [band3PermPoly_def, C3_eq_sum_menageThreePolyCoeff, C3_eq_sum_menageThreePolyCoeff]
  simp [map_sum, map_mul, map_pow]

/-- Multi-index coefficient `d` of `band3PermPoly R n` equals `P_{d 0, d 1, d 2}` in `R`. -/
theorem band3PermPoly_coeff {R : Type*} [CommSemiring R] (n : ℕ) (d : Fin 3 →₀ ℕ) :
    (band3PermPoly R n).coeff d = (menageThreePolyCoeff n (d 0) (d 1) (d 2) : R) := by
  rw [band3PermPoly_def, C3_eq_sum_menageThreePolyCoeff]
  simp only [MvPolynomial.coeff_sum]
  have hterm : ∀ j₀ j₁ j₂ : ℕ,
      (menageThreePolyCoeff n j₀ j₁ j₂ : MvPolynomial (Fin 3) R) * MvPolynomial.X 0 ^ j₀ *
        MvPolynomial.X 1 ^ j₁ * MvPolynomial.X 2 ^ j₂ =
        MvPolynomial.monomial
          (Finsupp.single 0 j₀ + Finsupp.single 1 j₁ + Finsupp.single 2 j₂)
          (menageThreePolyCoeff n j₀ j₁ j₂ : R) := by
    intro j₀ j₁ j₂
    rw [← MvPolynomial.C_eq_natCast, MvPolynomial.C_mul_X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
  simp_rw [hterm, MvPolynomial.coeff_monomial]
  have heq : ∀ j₀ j₁ j₂ : ℕ,
      (Finsupp.single (0 : Fin 3) j₀ + Finsupp.single 1 j₁ + Finsupp.single 2 j₂ = d) ↔
        (j₀ = d 0 ∧ j₁ = d 1 ∧ j₂ = d 2) := by
    intro j₀ j₁ j₂
    rw [Finsupp.ext_iff]
    constructor
    · intro h
      exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩
    · rintro ⟨rfl, rfl, rfl⟩ i
      fin_cases i <;> simp
  by_cases hlt : d 0 + d 1 + d 2 ≤ n
  · have h0 : d 0 ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
    have h1 : d 1 ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
    have h2 : d 2 ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
    rw [Finset.sum_eq_single (d 0) _ (fun h ↦ absurd h0 h),
      Finset.sum_eq_single (d 1) _ (fun h ↦ absurd h1 h),
      Finset.sum_eq_single (d 2) _ (fun h ↦ absurd h2 h)]
    · rw [ite_eq_left ((heq _ _ _).2 ⟨rfl, rfl, rfl⟩)]
    · intro j₂ _ hj₂; rw [ite_eq_right fun h ↦ hj₂ ((heq _ _ _).1 h).2.2]
    · intro j₁ _ hj₁
      refine Finset.sum_eq_zero fun j₂ _ ↦ ?_
      rw [ite_eq_right fun h ↦ hj₁ ((heq _ _ _).1 h).2.1]
    · intro j₀ _ hj₀
      refine Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ ?_
      rw [ite_eq_right fun h ↦ hj₀ ((heq _ _ _).1 h).1]
  · rw [menageThreePolyCoeff_eq_zero_of_lt (not_le.1 hlt), Nat.cast_zero]
    refine Finset.sum_eq_zero fun j₀ _ ↦ Finset.sum_eq_zero fun j₁ _ ↦
      Finset.sum_eq_zero fun j₂ _ ↦ ?_
    by_cases he :
        Finsupp.single (0 : Fin 3) j₀ + Finsupp.single 1 j₁ + Finsupp.single 2 j₂ = d
    · rcases (heq _ _ _).1 he with ⟨rfl, rfl, rfl⟩
      rw [ite_eq_left he, menageThreePolyCoeff_eq_zero_of_lt (not_le.1 hlt), Nat.cast_zero]
    · rw [ite_eq_right he]

/-- Conclusions (``): over any nontrivial commutative semiring `R`, the trivariate
permanental polynomial has total degree `n`. -/
theorem totalDegree_band3PermPoly (R : Type*) [CommSemiring R] [Nontrivial R] (n : ℕ) :
    (band3PermPoly R n).totalDegree = n := by
  refine le_antisymm ?_ ?_
  · rw [band3PermPoly_def, C3_eq_sum_constrained_polyCoeff]
    refine MvPolynomial.totalDegree_finsetSum_le fun j₀ _ ↦ ?_
    refine MvPolynomial.totalDegree_finsetSum_le fun j₁ _ ↦ ?_
    refine MvPolynomial.totalDegree_finsetSum_le fun j₂ _ ↦ ?_
    by_cases h : j₀ + j₁ + j₂ ≤ n
    · rw [ite_eq_left h]
      have hmon :
          (menageThreePolyCoeff n j₀ j₁ j₂ : MvPolynomial (Fin 3) R) * MvPolynomial.X 0 ^ j₀ *
            MvPolynomial.X 1 ^ j₁ * MvPolynomial.X 2 ^ j₂ =
            MvPolynomial.monomial
              (Finsupp.single 0 j₀ + Finsupp.single 1 j₁ + Finsupp.single 2 j₂)
              (menageThreePolyCoeff n j₀ j₁ j₂ : R) := by
        rw [← MvPolynomial.C_eq_natCast, MvPolynomial.C_mul_X_pow_eq_monomial,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
      rw [hmon]
      refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
      simp [Finsupp.sum_add_index, Finsupp.sum_single_index]
      omega
    · rw [ite_eq_right h, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le n
  · have hmem : Finsupp.single (0 : Fin 3) n ∈ (band3PermPoly R n).support := by
      rw [MvPolynomial.mem_support_iff, band3PermPoly_coeff]
      simp [menageThreePolyCoeff_top]
    have hle := MvPolynomial.le_totalDegree hmem
    have hsum : (Finsupp.single (0 : Fin 3) n).sum (fun _ k ↦ k) = n := by simp
    omega

/-- Remark 3.5 / Conclusions: `U^3_n = P_{0, 0, 0}`, the constant term of the trivariate
permanental polynomial. -/
theorem menageThree_eq_polyCoeff (n : ℕ) : menageThree n = menageThreePolyCoeff n 0 0 0 := by
  rw [menageThree_def, C3_eq_sum_menageThreePolyCoeff, Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro j₂ _ hj₂; simp [Nat.zero_pow (Nat.pos_of_ne_zero hj₂)]
      · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos n)) h
    · intro j₁ _ hj₁
      refine Finset.sum_eq_zero fun j₂ _ ↦ ?_
      simp [Nat.zero_pow (Nat.pos_of_ne_zero hj₁)]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos n)) h
  · intro j₀ _ hj₀
    refine Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ ?_
    simp [Nat.zero_pow (Nat.pos_of_ne_zero hj₀)]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos n)) h

end TrivariatePolynomial

/-! ### Source discrepancy counterexample witnesses for Definitions 2 and 5 -/

section SourceErrataWitnesses

/-- Counterexample witness at `n = 3` for the `+2π i` sign in Eq. (``, line 79):
with `v = ![0, 1, 0]` and `p = 0, q = 1`, `circulant v 0 1 = 1` whereas DFT reconstruction using
`λ⁺_l = ∑_j v_j exp(+2π i j l / 3)` gives `0 ≠ 1`. -/
theorem circulant_dft_plusSign_counterexample_n3 :
    let v : Fin 3 → ℂ := ![0, 1, 0]
    let lamPlus : Fin 3 → ℂ := fun l ↦
      ∑ j : Fin 3, v j * Complex.exp (2 * Real.pi * Complex.I * ((j : ℕ) * (l : ℕ) : ℂ) / (3 : ℂ))
    circulant v 0 1 = 1 ∧
      (1 / (3 : ℂ)) * ∑ l : Fin 3,
        lamPlus l * Complex.exp (2 * Real.pi * Complex.I *
          (((1 - 0 : Fin 3) : ℕ) * (l : ℕ) : ℂ) / (3 : ℂ)) = 0 := by
  intro v lamPlus
  refine ⟨rfl, ?_⟩
  let ζ : ℂ := Complex.exp (4 * Real.pi * Complex.I / 3)
  have hζ3 : ζ ^ 3 = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have harg : ((3 : ℕ) : ℂ) * (4 * (Real.pi : ℂ) * Complex.I / 3) =
        ((2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨k, hk⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hmul : (2 : ℂ) = (3 : ℂ) * (k : ℂ) := by
      have h1' : (2 * (Real.pi : ℂ) * Complex.I) * (2 : ℂ) =
          (2 * (Real.pi : ℂ) * Complex.I) * ((3 : ℂ) * (k : ℂ)) := by
        calc (2 * (Real.pi : ℂ) * Complex.I) * (2 : ℂ)
          = 3 * (4 * (Real.pi : ℂ) * Complex.I / 3) := by ring
          _ = 3 * ((k : ℂ) * (2 * Real.pi * Complex.I)) := by rw [hk]
          _ = (2 * (Real.pi : ℂ) * Complex.I) * ((3 : ℂ) * (k : ℂ)) := by ring
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI) h1'
    have hInt : (2 : ℤ) = 3 * k := by exact_mod_cast hmul
    omega
  have hsum_zero : 1 + ζ + ζ ^ 2 = 0 := by
    have hfac : (ζ - 1) * (1 + ζ + ζ ^ 2) = ζ ^ 3 - 1 := by ring
    rw [hζ3, sub_self] at hfac
    exact (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 hζ_ne)
  have hv0 : v 0 = 0 := rfl
  have hv1 : v 1 = 1 := rfl
  have hv2 : v 2 = 0 := rfl
  have hlam : ∀ l : Fin 3,
      lamPlus l = Complex.exp (2 * Real.pi * Complex.I * ((l : ℕ) : ℂ) / (3 : ℂ)) := by
    intro l
    dsimp [lamPlus]
    rw [Fin.sum_univ_three, hv0, hv1, hv2]
    simp
  have hsub1 : (((1 - 0 : Fin 3) : ℕ) : ℂ) = 1 := by simp
  have hsum : (∑ l : Fin 3,
      lamPlus l * Complex.exp (2 * Real.pi * Complex.I *
        (((1 - 0 : Fin 3) : ℕ) * (l : ℕ) : ℂ) / (3 : ℂ))) = 1 + ζ + ζ ^ 2 := by
    simp_rw [hlam, hsub1]
    rw [Fin.sum_univ_three]
    dsimp [ζ]
    simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_div, Complex.exp_zero, mul_one,
      one_mul]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    · congr 1; ring
    · congr 1; ring
  rw [hsum, hsum_zero, mul_zero]

/-- Counterexample witness at `n = 4` for the typographical `1 - c_l^1` (instead of
`1 - \tilde{c}_l^1`) in Eq. (``, line 120): at `c₀ = 2, c₁ = 3, c₂ = 5` and `(p, q) =
(1, 0)`, the printed formula evaluates to `2` whereas `matR c 1 0 = 1`. -/
theorem matR_printed_formula_counterexample_n4 :
    let c := diag3Tuple (2 : ℤ) 3 5
    shiftedBandCirc (n := 4) (by decide : 1 ≤ 3) c 1 0 + (1 - bandCirc (n := 4) c 1 0) = 2 ∧
      matR (n := 4) c 1 0 = 1 := by
  decide

end SourceErrataWitnesses

end Papers.arxiv_2109_01740
