module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Pletser, "Closed Form Equations
   for Triangular Numbers Multiple of Other Triangular Numbers", arXiv:2102.12392 (v1),
   https://arxiv.org/abs/2102.12392. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12392.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Closed-Form Equations for Rank-`r` Recurrences (`arXiv:2102.12392v1`, Section 2.1)

Characteristic roots, cyclotomic/trigonometric factorizations, closed-form solutions, and
completeness for `u_n = 2 (\kappa + 1) u_{n - r} - u_{n - 2 r} + \kappa` from Section 2.1 of
Vladimir Pletser, *"Closed Form Equations for Triangular Numbers Multiple of Other Triangular
Numbers"* (`arXiv:2102.12392v1`), proved under standard Lean axioms.

## Main declarations

- `charRootAlpha`, `charRootBeta`, `one_lt_charRootAlpha` (`1 < \alpha`), `charRootBeta_lt_one`
  (`\beta < 1`): real principal `r`-th roots (``, ``).
- `charPoly_factorization`, `charPoly_exists_distinct_roots`: factorization (``,
  ``) and `2 r` distinct complex roots (`main.tex:99-100`).
- `odd_pow_sub_pow_eq_sum`, `odd_pow_sub_pow_eq_prod_trig`, `even_pow_sub_pow_eq_sum`,
  `even_pow_sub_pow_eq_prod_trig`: cyclotomic & trigonometric factorizations (``,
  ``).
- `generalOddHomog`, `generalOddComplete`, `generalOddComplete_isRankRecurrence`,
  `exists_generalOddComplete_of_isRankRecurrence`: odd-rank closed form & completeness
  (``).
- `generalEvenHomog`, `generalEvenComplete`, `generalEvenComplete_isRankRecurrence`,
  `exists_generalEvenComplete_of_isRankRecurrence`: even-rank closed form & completeness
  (``).
- `generalEvenHomog_paper`, `generalEvenHomog_paper_underdetermined`,
  `generalEvenHomog_paper_underdetermined_cos`: erratum witness for ``
  (`main.tex:120-122`), where upper limit `\rho` instead of `\rho - 1` leaves `B'''_\rho`
  arbitrary (`\sin(n \pi) = 0`) and duplicates `(-1)^n B'` via `B''_\rho`.
- `particular_const_isRankRecurrence`, `particular_const_unique`: existence and uniqueness of
  `t_p = -1/2` (`main.tex:130-134`).
-/

public section

namespace Papers.arxiv_2102_12392

/-- Principal real characteristic root `\alpha = ((\kappa + 1) + \sqrt{\kappa(\kappa + 2)})^{1/r}`
(``). -/
@[expose] noncomputable def charRootAlpha (r : ℕ) (κ : ℝ) : ℝ :=
  ((κ + 1) + Real.sqrt (κ * (κ + 2))) ^ ((1 : ℝ) / (r : ℝ))

/-- Unfolding lemma for `charRootAlpha`. -/
theorem charRootAlpha_def (r : ℕ) (κ : ℝ) :
    charRootAlpha r κ = ((κ + 1) + Real.sqrt (κ * (κ + 2))) ^ ((1 : ℝ) / (r : ℝ)) :=
  rfl

/-- Principal real characteristic root `\beta = ((\kappa + 1) - \sqrt{\kappa(\kappa + 2)})^{1/r}`
(``). -/
@[expose] noncomputable def charRootBeta (r : ℕ) (κ : ℝ) : ℝ :=
  ((κ + 1) - Real.sqrt (κ * (κ + 2))) ^ ((1 : ℝ) / (r : ℝ))

/-- Unfolding lemma for `charRootBeta`. -/
theorem charRootBeta_def (r : ℕ) (κ : ℝ) :
    charRootBeta r κ = ((κ + 1) - Real.sqrt (κ * (κ + 2))) ^ ((1 : ℝ) / (r : ℝ)) :=
  rfl

private lemma disc_conjugate_prod {κ : ℝ} (hκ : 0 ≤ κ) :
    ((κ + 1) + Real.sqrt (κ * (κ + 2))) * ((κ + 1) - Real.sqrt (κ * (κ + 2))) = 1 := by
  linear_combination -Real.sq_sqrt (by positivity : 0 ≤ κ * (κ + 2))

private lemma disc_plus_pos {κ : ℝ} (hκ : 0 ≤ κ) : 0 < (κ + 1) + Real.sqrt (κ * (κ + 2)) := by
  linarith [Real.sqrt_nonneg (κ * (κ + 2))]

private lemma disc_minus_pos {κ : ℝ} (hκ : 0 ≤ κ) : 0 < (κ + 1) - Real.sqrt (κ * (κ + 2)) := by
  nlinarith [disc_conjugate_prod hκ, disc_plus_pos hκ]

/-- `r`-th power of `charRootAlpha` (``). -/
theorem charRootAlpha_pow {r : ℕ} (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 ≤ κ) :
    charRootAlpha r κ ^ r = (κ + 1) + Real.sqrt (κ * (κ + 2)) := by
  rw [charRootAlpha_def, ← Real.rpow_natCast, ← Real.rpow_mul (disc_plus_pos hκ).le,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]

/-- `r`-th power of `charRootBeta` (``). -/
theorem charRootBeta_pow {r : ℕ} (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 ≤ κ) :
    charRootBeta r κ ^ r = (κ + 1) - Real.sqrt (κ * (κ + 2)) := by
  rw [charRootBeta_def, ← Real.rpow_natCast, ← Real.rpow_mul (disc_minus_pos hκ).le,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]

/-- Sum of `r`-th powers `\alpha^r + \beta^r = 2 (\kappa + 1)`. -/
theorem charRootAlpha_pow_add_charRootBeta_pow {r : ℕ} (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 ≤ κ) :
    charRootAlpha r κ ^ r + charRootBeta r κ ^ r = 2 * (κ + 1) := by
  rw [charRootAlpha_pow hr hκ, charRootBeta_pow hr hκ]; ring

/-- Product of `r`-th powers `(\alpha \beta)^r = 1`. -/
theorem charRootAlpha_mul_charRootBeta_pow {r : ℕ} (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 ≤ κ) :
    (charRootAlpha r κ * charRootBeta r κ) ^ r = 1 := by
  rw [mul_pow, charRootAlpha_pow hr hκ, charRootBeta_pow hr hκ]; exact disc_conjugate_prod hκ

/-- Strict positivity of `charRootAlpha`. -/
theorem charRootAlpha_pos (r : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : 0 < charRootAlpha r κ :=
  Real.rpow_pos_of_pos (disc_plus_pos hκ) _

/-- Strict positivity of `charRootBeta`. -/
theorem charRootBeta_pos (r : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : 0 < charRootBeta r κ :=
  Real.rpow_pos_of_pos (disc_minus_pos hκ) _

/-- Non-vanishing of `charRootAlpha`. -/
theorem charRootAlpha_ne_zero (r : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : charRootAlpha r κ ≠ 0 :=
  (charRootAlpha_pos r hκ).ne'

/-- Non-vanishing of `charRootBeta`. -/
theorem charRootBeta_ne_zero (r : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : charRootBeta r κ ≠ 0 :=
  (charRootBeta_pos r hκ).ne'

/-- Reciprocal relation `\alpha \beta = 1` for the principal real characteristic roots. -/
theorem charRootAlpha_mul_charRootBeta {r : ℕ} (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 ≤ κ) :
    charRootAlpha r κ * charRootBeta r κ = 1 := by
  have hnn := mul_nonneg (charRootAlpha_pos r hκ).le (charRootBeta_pos r hκ).le
  exact (pow_left_inj₀ hnn zero_le_one (by omega : r ≠ 0)).mp
    (by simpa using charRootAlpha_mul_charRootBeta_pow hr hκ)

/-- Strict inequality `1 < \alpha` for `1 ≤ r` and `0 < \kappa` (``). -/
theorem one_lt_charRootAlpha {r : ℕ} (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) :
    1 < charRootAlpha r κ := by
  have hpow : 1 < charRootAlpha r κ ^ r := by
    rw [charRootAlpha_pow hr hκ.le]; linarith [Real.sqrt_nonneg (κ * (κ + 2))]
  by_contra hle; push Not at hle
  linarith [pow_le_one₀ (n := r) (charRootAlpha_pos r hκ.le).le hle]

/-- Strict inequality `\beta < 1` for `1 ≤ r` and `0 < \kappa` (``). -/
theorem charRootBeta_lt_one {r : ℕ} (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) :
    charRootBeta r κ < 1 := by
  nlinarith [one_lt_charRootAlpha hr hκ, charRootBeta_pos r hκ.le,
    charRootAlpha_mul_charRootBeta hr hκ.le]

/-- Algebraic factorization of the rank-`r` characteristic polynomial (``,
``): `x^{2 r} - 2 (\kappa + 1) x^r + 1 = (x^r - \alpha^r)(x^r - \beta^r)`. -/
theorem charPoly_factorization {R : Type*} [CommRing R] (r : ℕ) (κ α β x : R)
    (hsum : α ^ r + β ^ r = 2 * (κ + 1)) (hprod : (α * β) ^ r = 1) :
    x ^ (2 * r) - 2 * (κ + 1) * x ^ r + 1 = (x ^ r - α ^ r) * (x ^ r - β ^ r) := by
  rw [pow_mul', ← hsum, ← hprod, mul_pow]; ring

/-- For `1 ≤ r` and `0 < \kappa`, the characteristic polynomial
`z^{2 r} - 2 (\kappa + 1) z^r + 1` has `2 r` distinct complex roots (`main.tex:99-100`). -/
theorem charPoly_exists_distinct_roots {r : ℕ} (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) :
    ∃ S : Finset ℂ, S.card = 2 * r ∧
      ∀ z ∈ S, z ^ (2 * r) - 2 * ((κ : ℂ) + 1) * z ^ r + 1 = 0 := by
  set α : ℝ := charRootAlpha r κ
  set β : ℝ := charRootBeta r κ
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / r)
  have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r (by omega)
  have hζ1 : ‖ζ‖ = 1 := by
    rw [show ζ = Complex.exp (((2 * Real.pi / r : ℝ) : ℂ) * Complex.I) from
      congr_arg Complex.exp (by push_cast; ring), Complex.norm_exp_ofReal_mul_I]
  let S_of (c : ℝ) := (Finset.range r).image (fun k : ℕ ↦ (c : ℂ) * ζ ^ k)
  have hcard {c : ℝ} (hc : c ≠ 0) : (S_of c).card = r := by
    rw [Finset.card_image_of_injOn fun _ h₁ _ h₂ h ↦
      hζ.injOn_pow h₁ h₂ (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc) h), Finset.card_range]
  have hpow_of {c : ℝ} {z : ℂ} (hz : z ∈ S_of c) : z ^ r = (c : ℂ) ^ r := by
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    rw [mul_pow, ← pow_mul, mul_comm k r, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have hdisj : Disjoint (S_of α) (S_of β) := Finset.disjoint_left.mpr fun z h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨k₂, _, heq⟩
    have hn (c : ℝ) (hc : 0 < c) (k : ℕ) : ‖(c : ℂ) * ζ ^ k‖ = c := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc.le, hζ1, one_pow, mul_one]
    have h1' := hn α (charRootAlpha_pos r hκ.le) k₁
    rw [← heq, hn β (charRootBeta_pos r hκ.le) k₂] at h1'
    linarith [one_lt_charRootAlpha hr hκ, charRootBeta_lt_one hr hκ]
  refine ⟨S_of α ∪ S_of β, ?_, fun z hz ↦ ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hcard (charRootAlpha_ne_zero r hκ.le),
      hcard (charRootBeta_ne_zero r hκ.le)]; omega
  · have hsumC : (α : ℂ) ^ r + (β : ℂ) ^ r = 2 * ((κ : ℂ) + 1) := by
      exact_mod_cast charRootAlpha_pow_add_charRootBeta_pow hr hκ.le
    have hprodC : ((α : ℂ) * (β : ℂ)) ^ r = 1 := by
      exact_mod_cast charRootAlpha_mul_charRootBeta_pow hr hκ.le
    rw [charPoly_factorization r (κ : ℂ) α β z hsumC hprodC]
    rcases Finset.mem_union.mp hz with h | h
    · rw [hpow_of h, sub_self, zero_mul]
    · rw [hpow_of h, sub_self, mul_zero]

/-- Cyclotomic sum factorization of `x^{2 \rho + 1} - \alpha^{2 \rho + 1}` (``). -/
theorem odd_pow_sub_pow_eq_sum {R : Type*} [CommRing R] (ρ : ℕ) (x α : R) :
    x ^ (2 * ρ + 1) - α ^ (2 * ρ + 1) =
      (x - α) * ∑ j ∈ Finset.range (2 * ρ + 1), α ^ j * x ^ (2 * ρ - j) := by
  have h := geom_sum₂_mul x α (2 * ρ + 1)
  rw [mul_comm] at h
  rw [← h, ← Finset.sum_range_reflect (M := R)
    (fun i ↦ (x ^ i * α ^ (2 * ρ + 1 - 1 - i) : R)) (2 * ρ + 1)]
  refine congr_arg _ (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hj' : j < 2 * ρ + 1 := Finset.mem_range.mp hj
  rw [show 2 * ρ + 1 - 1 - (2 * ρ + 1 - 1 - j) = j by omega,
    show 2 * ρ + 1 - 1 - j = 2 * ρ - j by omega, mul_comm]

private lemma complex_pow_sub_pow_eq_prod_range {r : ℕ} (hr : 0 < r) (x α : ℂ) :
    x ^ r - α ^ r =
      ∏ k ∈ Finset.range r, (x - α * Complex.exp (2 * Real.pi * Complex.I * k / r)) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / r)
  have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r (by omega)
  have himg : (Finset.range r).image (fun k : ℕ ↦ ζ ^ k) = Polynomial.nthRootsFinset r (1 : ℂ) :=
    Finset.eq_of_subset_of_card_le (fun z hz ↦ by
      rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
      rw [Polynomial.mem_nthRootsFinset hr, ← pow_mul, mul_comm k r, pow_mul, hζ.pow_eq_one,
        one_pow])
      (by rw [Finset.card_image_of_injOn hζ.injOn_pow, Finset.card_range, hζ.card_nthRootsFinset])
  rw [hζ.pow_sub_pow_eq_prod_sub_mul (x := x) (y := α) hr, ← himg, Finset.prod_image hζ.injOn_pow]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [show ζ ^ k = Complex.exp (2 * Real.pi * Complex.I * k / r) by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring, mul_comm _ α]

private lemma exp_two_pi_I_mul_div (k r : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * k / r) =
      (Real.cos (2 * k * Real.pi / r) : ℂ) + Complex.I * (Real.sin (2 * k * Real.pi / r) : ℂ) := by
  rw [show (2 * Real.pi * Complex.I * k / r : ℂ) =
    ((2 * (k : ℝ) * Real.pi / (r : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  push_cast; ring

private lemma exp_two_pi_I_sub_div {j r : ℕ} (hjr : j ≤ r) (hr : 0 < r) :
    Complex.exp (2 * Real.pi * Complex.I * ((r - j : ℕ) : ℂ) / r) =
      (Real.cos (2 * j * Real.pi / r) : ℂ) - Complex.I * (Real.sin (2 * j * Real.pi / r) : ℂ) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [exp_two_pi_I_mul_div, show 2 * ((r - j : ℕ) : ℝ) * Real.pi / (r : ℝ) =
      2 * Real.pi - 2 * (j : ℝ) * Real.pi / (r : ℝ) by rw [Nat.cast_sub hjr]; field_simp,
    Real.cos_two_pi_sub, Real.sin_two_pi_sub]
  push_cast; ring

private lemma icc_one_eq_image_range_succ (m : ℕ) :
    Finset.Icc 1 m = (Finset.range m).image (· + 1) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hj_eq⟩ ↦ by omega⟩

/-- Trigonometric root factorization of `x^{2 \rho + 1} - \alpha^{2 \rho + 1}`
(``). -/
theorem odd_pow_sub_pow_eq_prod_trig (ρ : ℕ) (x α : ℂ) :
    let r : ℕ := 2 * ρ + 1
    x ^ r - α ^ r =
      (x - α) * ∏ j ∈ Finset.Icc 1 ρ,
        (x - α * (Real.cos (2 * j * Real.pi / r) +
          Complex.I * Real.sin (2 * j * Real.pi / r))) *
        (x - α * (Real.cos (2 * j * Real.pi / r) -
          Complex.I * Real.sin (2 * j * Real.pi / r))) := by
  dsimp only; set r : ℕ := 2 * ρ + 1; have hr : 0 < r := by omega
  have hsplit : ∏ k ∈ Finset.range r, (x - α * Complex.exp (2 * Real.pi * Complex.I * k / r)) =
      (x - α) * ((∏ j ∈ Finset.range ρ,
        (x - α * Complex.exp (2 * Real.pi * Complex.I * ((j + 1 : ℕ) : ℂ) / r))) *
      (∏ j ∈ Finset.range ρ,
        (x - α * Complex.exp (2 * Real.pi * Complex.I * ((ρ + j + 1 : ℕ) : ℂ) / r)))) := by
    rw [show r = 2 * ρ + 1 from rfl, Finset.prod_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one]
    rw [mul_comm _ (x - α), show 2 * ρ = ρ + ρ by omega, Finset.prod_range_add]
  rw [complex_pow_sub_pow_eq_prod_range hr x α, hsplit, ← Finset.prod_range_reflect (fun j ↦
      x - α * Complex.exp (2 * Real.pi * Complex.I * ((ρ + j + 1 : ℕ) : ℂ) / r)) ρ,
    ← Finset.prod_mul_distrib, icc_one_eq_image_range_succ,
    Finset.prod_image (fun a _ b _ h ↦ by omega)]
  refine congr_arg _ (Finset.prod_congr rfl fun m hm ↦ ?_)
  have hmρ : m < ρ := Finset.mem_range.mp hm
  rw [show ρ + (ρ - 1 - m) + 1 = r - (m + 1) by omega, exp_two_pi_I_mul_div (m + 1) r,
    exp_two_pi_I_sub_div (by omega) hr]

/-- Cyclotomic sum factorization of `x^{2 \rho} - \alpha^{2 \rho}` (``). -/
theorem even_pow_sub_pow_eq_sum {R : Type*} [CommRing R] (ρ : ℕ) (x α : R) :
    x ^ (2 * ρ) - α ^ (2 * ρ) =
      (x - α) * (x + α) * ∑ j ∈ Finset.range ρ, α ^ (2 * j) * x ^ (2 * (ρ - j - 1)) := by
  have h := geom_sum₂_mul (x ^ 2) (α ^ 2) ρ
  rw [mul_comm, ← pow_mul, ← pow_mul] at h
  rw [← h, show (x - α) * (x + α) = x ^ 2 - α ^ 2 by ring,
    ← Finset.sum_range_reflect (M := R) (fun i ↦ ((x ^ 2) ^ i * (α ^ 2) ^ (ρ - 1 - i) : R)) ρ]
  refine congr_arg _ (Finset.sum_congr rfl fun j hj ↦ ?_); have hjρ : j < ρ :=
    Finset.mem_range.mp hj
  rw [show ρ - 1 - (ρ - 1 - j) = j by omega, ← pow_mul, ← pow_mul, mul_comm 2 j,
    show 2 * (ρ - 1 - j) = 2 * (ρ - j - 1) by omega, mul_comm]

/-- Trigonometric root factorization of `x^{2 \rho} - \alpha^{2 \rho}` for `1 ≤ \rho`
(``). -/
theorem even_pow_sub_pow_eq_prod_trig {ρ : ℕ} (hρ : 1 ≤ ρ) (x α : ℂ) :
    let r : ℕ := 2 * ρ
    x ^ r - α ^ r =
      (x - α) * (x + α) * ∏ j ∈ Finset.Icc 1 (ρ - 1),
        (x - α * (Real.cos (j * Real.pi / ρ) + Complex.I * Real.sin (j * Real.pi / ρ))) *
        (x - α * (Real.cos (j * Real.pi / ρ) - Complex.I * Real.sin (j * Real.pi / ρ))) := by
  dsimp only; set r : ℕ := 2 * ρ; have hr : 0 < r := by omega
  have hρ0 : (ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set m : ℕ := ρ - 1
  have hmid : x - α * Complex.exp (2 * Real.pi * Complex.I * ((m + 1 + 0 : ℕ) : ℂ) / r) =
      x + α := by
    rw [exp_two_pi_I_mul_div (m + 1 + 0) r,
      show 2 * ((m + 1 + 0 : ℕ) : ℝ) * Real.pi / r = Real.pi by
        rw [show ((m + 1 + 0 : ℕ) : ℝ) = ρ by exact_mod_cast (by omega : m + 1 + 0 = ρ)]
        dsimp [r]; push_cast; field_simp, Real.cos_pi, Real.sin_pi]
    push_cast; ring
  have hsplit : ∏ k ∈ Finset.range r, (x - α * Complex.exp (2 * Real.pi * Complex.I * k / r)) =
      ((∏ j ∈ Finset.range m,
          (x - α * Complex.exp (2 * Real.pi * Complex.I * ((j + 1 : ℕ) : ℂ) / r))) * (x - α)) *
      ((∏ j ∈ Finset.range m,
          (x - α * Complex.exp (2 * Real.pi * Complex.I * ((m + 1 + (j + 1) : ℕ) : ℂ) / r))) *
        (x + α)) := by
    rw [← hmid, show r = m + 1 + (m + 1) by omega, Finset.prod_range_add,
      Finset.prod_range_succ' _ m, Finset.prod_range_succ' _ m]
    simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one]
  rw [complex_pow_sub_pow_eq_prod_range hr x α, hsplit,
    show ∀ a b : ℂ, (a * (x - α)) * (b * (x + α)) = (x - α) * (x + α) * (a * b) by intros; ring,
    ← Finset.prod_range_reflect (fun j ↦
      x - α * Complex.exp (2 * Real.pi * Complex.I * ((m + 1 + (j + 1) : ℕ) : ℂ) / r)) m,
    ← Finset.prod_mul_distrib, icc_one_eq_image_range_succ,
    Finset.prod_image (fun a _ b _ h ↦ by omega)]
  refine congr_arg _ (Finset.prod_congr rfl fun j hj ↦ ?_); have hjm : j < m :=
    Finset.mem_range.mp hj
  rw [show m + 1 + (m - 1 - j + 1) = r - (j + 1) by omega, exp_two_pi_I_mul_div (j + 1) r,
    exp_two_pi_I_sub_div (by omega) hr,
    show 2 * ((j + 1 : ℕ) : ℝ) * Real.pi / (r : ℝ) = ((j + 1 : ℕ) : ℝ) * Real.pi / (ρ : ℝ) by
      dsimp [r]; push_cast; field_simp]

/-- General homogeneous solution `t_{h_n}` for odd rank `r = 2 \rho + 1` (``). -/
@[expose] noncomputable def generalOddHomog (ρ : ℕ) (α β A B : ℝ)
    (A' A'' B' B'' : ℕ → ℝ) (n : ℤ) : ℝ :=
  let r : ℝ := ((2 * ρ + 1 : ℕ) : ℝ)
  (A + ∑ j ∈ Finset.Icc 1 ρ,
    (A' j * Real.cos (2 * (n : ℝ) * (j : ℝ) * Real.pi / r) +
     A'' j * Real.sin (2 * (n : ℝ) * (j : ℝ) * Real.pi / r))) * α ^ n +
  (B + ∑ j ∈ Finset.Icc 1 ρ,
    (B' j * Real.cos (2 * (n : ℝ) * (j : ℝ) * Real.pi / r) +
     B'' j * Real.sin (2 * (n : ℝ) * (j : ℝ) * Real.pi / r))) * β ^ n

/-- Unfolding lemma for `generalOddHomog`. -/
theorem generalOddHomog_def (ρ : ℕ) (α β A B : ℝ) (A' A'' B' B'' : ℕ → ℝ) (n : ℤ) :
    generalOddHomog ρ α β A B A' A'' B' B'' n =
      (A + ∑ j ∈ Finset.Icc 1 ρ,
        (A' j * Real.cos (2 * (n : ℝ) * (j : ℝ) * Real.pi / ((2 * ρ + 1 : ℕ) : ℝ)) +
         A'' j * Real.sin (2 * (n : ℝ) * (j : ℝ) * Real.pi / ((2 * ρ + 1 : ℕ) : ℝ)))) * α ^ n +
      (B + ∑ j ∈ Finset.Icc 1 ρ,
        (B' j * Real.cos (2 * (n : ℝ) * (j : ℝ) * Real.pi / ((2 * ρ + 1 : ℕ) : ℝ)) +
         B'' j * Real.sin (2 * (n : ℝ) * (j : ℝ) * Real.pi / ((2 * ρ + 1 : ℕ) : ℝ)))) * β ^ n := rfl

/-- General complete solution `t_n = t_{h_n} - 1/2` for odd rank `r = 2 \rho + 1`. -/
@[expose] noncomputable def generalOddComplete (ρ : ℕ) (α β A B : ℝ)
    (A' A'' B' B'' : ℕ → ℝ) (n : ℤ) : ℝ :=
  generalOddHomog ρ α β A B A' A'' B' B'' n - 1 / 2

/-- Unfolding lemma for `generalOddComplete`. -/
theorem generalOddComplete_def (ρ : ℕ) (α β A B : ℝ) (A' A'' B' B'' : ℕ → ℝ) (n : ℤ) :
    generalOddComplete ρ α β A B A' A'' B' B'' n =
      generalOddHomog ρ α β A B A' A'' B' B'' n - 1 / 2 := rfl

/-- General homogeneous solution `t_{h_n}` for even rank `r = 2 \rho` (``). -/
@[expose] noncomputable def generalEvenHomog (ρ : ℕ) (α β A A' B B' : ℝ)
    (A'' A''' B'' B''' : ℕ → ℝ) (n : ℤ) : ℝ :=
  (A + (-1 : ℝ) ^ n * A' + ∑ j ∈ Finset.Icc 1 (ρ - 1),
    (A'' j * Real.cos ((n : ℝ) * (j : ℝ) * Real.pi / (ρ : ℝ)) +
     A''' j * Real.sin ((n : ℝ) * (j : ℝ) * Real.pi / (ρ : ℝ)))) * α ^ n +
  (B + (-1 : ℝ) ^ n * B' + ∑ j ∈ Finset.Icc 1 (ρ - 1),
    (B'' j * Real.cos ((n : ℝ) * (j : ℝ) * Real.pi / (ρ : ℝ)) +
     B''' j * Real.sin ((n : ℝ) * (j : ℝ) * Real.pi / (ρ : ℝ)))) * β ^ n

/-- Unfolding lemma for `generalEvenHomog`. -/
theorem generalEvenHomog_def (ρ : ℕ) (α β A A' B B' : ℝ)
    (A'' A''' B'' B''' : ℕ → ℝ) (n : ℤ) :
    generalEvenHomog ρ α β A A' B B' A'' A''' B'' B''' n =
      (A + (-1 : ℝ) ^ n * A' + ∑ j ∈ Finset.Icc 1 (ρ - 1),
        (A'' j * Real.cos ((n : ℝ) * (j : ℝ) * Real.pi / (ρ : ℝ)) +
         A''' j * Real.sin ((n : ℝ) * (j : ℝ) * Real.pi / (ρ : ℝ)))) * α ^ n +
      (B + (-1 : ℝ) ^ n * B' + ∑ j ∈ Finset.Icc 1 (ρ - 1),
        (B'' j * Real.cos ((n : ℝ) * (j : ℝ) * Real.pi / (ρ : ℝ)) +
         B''' j * Real.sin ((n : ℝ) * (j : ℝ) * Real.pi / (ρ : ℝ)))) * β ^ n := rfl

/-- General complete solution `t_n = t_{h_n} - 1/2` for even rank `r = 2 \rho`. -/
@[expose] noncomputable def generalEvenComplete (ρ : ℕ) (α β A A' B B' : ℝ)
    (A'' A''' B'' B''' : ℕ → ℝ) (n : ℤ) : ℝ :=
  generalEvenHomog ρ α β A A' B B' A'' A''' B'' B''' n - 1 / 2

/-- Unfolding lemma for `generalEvenComplete`. -/
theorem generalEvenComplete_def (ρ : ℕ) (α β A A' B B' : ℝ)
    (A'' A''' B'' B''' : ℕ → ℝ) (n : ℤ) :
    generalEvenComplete ρ α β A A' B B' A'' A''' B'' B''' n =
      generalEvenHomog ρ α β A A' B B' A'' A''' B'' B''' n - 1 / 2 := rfl

/-- Literal printed form of the even-rank homogeneous solution in `main.tex:119-120`
(``), which has upper limit `\rho` instead of `\rho - 1` in the `\beta^n` sum. -/
@[expose] noncomputable def generalEvenHomog_paper (ρ : ℕ) (α β A A' B B' : ℝ)
    (A'' A''' B'' B''' : ℕ → ℝ) (n : ℤ) : ℝ :=
  (A + (-1 : ℝ) ^ n * A' + ∑ j ∈ Finset.Icc 1 (ρ - 1),
    (A'' j * Real.cos ((n : ℝ) * (j : ℝ) * Real.pi / (ρ : ℝ)) +
     A''' j * Real.sin ((n : ℝ) * (j : ℝ) * Real.pi / (ρ : ℝ)))) * α ^ n +
  (B + (-1 : ℝ) ^ n * B' + ∑ j ∈ Finset.Icc 1 ρ,
    (B'' j * Real.cos ((n : ℝ) * (j : ℝ) * Real.pi / (ρ : ℝ)) +
     B''' j * Real.sin ((n : ℝ) * (j : ℝ) * Real.pi / (ρ : ℝ)))) * β ^ n

/-- Unfolding lemma for `generalEvenHomog_paper`. -/
theorem generalEvenHomog_paper_def (ρ : ℕ) (α β A A' B B' : ℝ)
    (A'' A''' B'' B''' : ℕ → ℝ) (n : ℤ) :
    generalEvenHomog_paper ρ α β A A' B B' A'' A''' B'' B''' n =
      (A + (-1 : ℝ) ^ n * A' + ∑ j ∈ Finset.Icc 1 (ρ - 1),
        (A'' j * Real.cos ((n : ℝ) * (j : ℝ) * Real.pi / (ρ : ℝ)) +
         A''' j * Real.sin ((n : ℝ) * (j : ℝ) * Real.pi / (ρ : ℝ)))) * α ^ n +
      (B + (-1 : ℝ) ^ n * B' + ∑ j ∈ Finset.Icc 1 ρ,
        (B'' j * Real.cos ((n : ℝ) * (j : ℝ) * Real.pi / (ρ : ℝ)) +
         B''' j * Real.sin ((n : ℝ) * (j : ℝ) * Real.pi / (ρ : ℝ)))) * β ^ n := rfl

/-- For `1 ≤ \rho`, the extra `j = \rho` term in `generalEvenHomog_paper` evaluates to
`(-1)^n B'' \rho + 0 \cdot B''' \rho`, reducing to `generalEvenHomog` with `B'` replaced by
`B' + B'' \rho` (`main.tex:119-122`). -/
theorem generalEvenHomog_paper_eq_generalEvenHomog {ρ : ℕ} (hρ : 1 ≤ ρ)
    (α β A A' B B' : ℝ) (A'' A''' B'' B''' : ℕ → ℝ) (n : ℤ) :
    generalEvenHomog_paper ρ α β A A' B B' A'' A''' B'' B''' n =
      generalEvenHomog ρ α β A A' B (B' + B'' ρ) A'' A''' B'' B''' n := by
  have hρ0 : (ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [generalEvenHomog_paper_def, generalEvenHomog_def,
    show Finset.Icc 1 ρ = insert ρ (Finset.Icc 1 (ρ - 1)) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    show (n : ℝ) * (ρ : ℝ) * Real.pi / ρ = (n : ℝ) * Real.pi by field_simp,
    Real.cos_int_mul_pi, Real.sin_int_mul_pi]; ring

/-- Erratum witness for `` (`main.tex:120`): for every `1 ≤ \rho`, `B''' \rho`
multiplies `\sin(n \rho \pi / \rho) = \sin(n \pi) = 0`, so changing `B''' \rho` leaves the
sequence unchanged for all `n : ℤ`. -/
theorem generalEvenHomog_paper_underdetermined {ρ : ℕ} (hρ : 1 ≤ ρ)
    (α β A A' B B' : ℝ) (A'' A''' B'' B'''₁ B'''₂ : ℕ → ℝ)
    (hagree : ∀ j ∈ Finset.Icc 1 (ρ - 1), B'''₁ j = B'''₂ j) (n : ℤ) :
    generalEvenHomog_paper ρ α β A A' B B' A'' A''' B'' B'''₁ n =
      generalEvenHomog_paper ρ α β A A' B B' A'' A''' B'' B'''₂ n := by
  rw [generalEvenHomog_paper_eq_generalEvenHomog hρ,
    generalEvenHomog_paper_eq_generalEvenHomog hρ]
  simp only [generalEvenHomog_def]; congr 3
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hagree j hj]

/-- Erratum witness for `` (`main.tex:120`): for every `1 ≤ \rho`, `B'' \rho`
multiplies `\cos(n \rho \pi / \rho) = (-1)^n`, duplicating `(-1)^n B'`. -/
theorem generalEvenHomog_paper_underdetermined_cos {ρ : ℕ} (hρ : 1 ≤ ρ)
    (α β A A' B B'₁ B'₂ : ℝ) (A'' A''' B''₁ B''₂ B''' : ℕ → ℝ)
    (hsum : B'₁ + B''₁ ρ = B'₂ + B''₂ ρ)
    (hagree : ∀ j ∈ Finset.Icc 1 (ρ - 1), B''₁ j = B''₂ j) (n : ℤ) :
    generalEvenHomog_paper ρ α β A A' B B'₁ A'' A''' B''₁ B''' n =
      generalEvenHomog_paper ρ α β A A' B B'₂ A'' A''' B''₂ B''' n := by
  rw [generalEvenHomog_paper_eq_generalEvenHomog hρ,
    generalEvenHomog_paper_eq_generalEvenHomog hρ, hsum]
  simp only [generalEvenHomog_def]; congr 3
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hagree j hj]

/-- The constant particular solution `t_p = -1/2` satisfies `IsRankRecurrence r \kappa`. -/
theorem particular_const_isRankRecurrence (r : ℕ) (κ : ℝ) :
    IsRankRecurrence r κ (fun _ : ℤ ↦ -(1 / 2 : ℝ)) := fun _ ↦ by ring

/-- Uniqueness of the constant particular solution `t_p = -1/2` for `\kappa ≠ 0`
(`main.tex:130-134`). -/
theorem particular_const_unique {r : ℕ} {κ τ : ℝ} (hκ : κ ≠ 0)
    (h : IsRankRecurrence r κ (fun _ : ℤ ↦ τ)) : τ = -(1 / 2 : ℝ) := by
  have h0 := h 0; dsimp only at h0
  exact (mul_eq_zero.mp (by linear_combination -h0 : κ * (2 * τ + 1) = 0)).elim
    (fun h ↦ absurd h hκ) (fun h ↦ by linarith)

private lemma zpow_rank_recurrence {r : ℕ} {κ α β : ℝ} (hα : α ≠ 0)
    (hsum : α ^ r + β ^ r = 2 * (κ + 1)) (hprod : (α * β) ^ r = 1) (n : ℤ) :
    α ^ n = 2 * (κ + 1) * α ^ (n - (r : ℤ)) - α ^ (n - 2 * (r : ℤ)) := by
  have hp : α ^ r * β ^ r = 1 := by simpa [mul_pow] using hprod
  have hm := congr_arg (fun z ↦ α ^ (n - 2 * (r : ℤ)) * z) (show
      α ^ (2 * (r : ℤ)) + 1 = 2 * (κ + 1) * α ^ (r : ℤ) by
    rw [zpow_natCast, show (2 * (r : ℤ) : ℤ) = ((r * 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, pow_mul]; linear_combination (α ^ r) * hsum - hp)
  rw [mul_add, ← zpow_add₀ hα, mul_one, mul_left_comm (α ^ (n - 2 * (r : ℤ))), ← zpow_add₀ hα,
    show n - 2 * (r : ℤ) + 2 * (r : ℤ) = n by ring,
    show n - 2 * (r : ℤ) + (r : ℤ) = n - (r : ℤ) by ring] at hm; linarith

private lemma isRankRecurrence_of_periodic_coeff_sub_half {r : ℕ} {κ α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hsum : α ^ r + β ^ r = 2 * (κ + 1)) (hprod : (α * β) ^ r = 1)
    {Cα Cβ : ℤ → ℝ} (hCα : ∀ m : ℤ, Cα (m - (r : ℤ)) = Cα m)
    (hCβ : ∀ m : ℤ, Cβ (m - (r : ℤ)) = Cβ m) :
    IsRankRecurrence r κ (fun n : ℤ ↦ Cα n * α ^ n + Cβ n * β ^ n - 1 / 2) := by
  intro n; dsimp only
  have hαn := zpow_rank_recurrence hα hsum hprod n
  have hβn := zpow_rank_recurrence hβ (add_comm (α ^ r) (β ^ r) ▸ hsum) (mul_comm α β ▸ hprod) n
  have hsub : n - 2 * (r : ℤ) = n - (r : ℤ) - (r : ℤ) := by ring
  rw [hCα n, show Cα (n - 2 * (r : ℤ)) = Cα n by rw [hsub, hCα, hCα],
    hCβ n, show Cβ (n - 2 * (r : ℤ)) = Cβ n by rw [hsub, hCβ, hCβ], hαn, hβn]; ring

private lemma trig_sum_sub_period (s : Finset ℕ) (c₁ c₂ : ℕ → ℝ) (q : ℕ) (hq : (q : ℝ) ≠ 0)
    (m : ℤ) :
    (∑ j ∈ s, (c₁ j * Real.cos (2 * ((m - (q : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / q) +
      c₂ j * Real.sin (2 * ((m - (q : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / q))) =
    (∑ j ∈ s, (c₁ j * Real.cos (2 * (m : ℝ) * (j : ℝ) * Real.pi / q) +
      c₂ j * Real.sin (2 * (m : ℝ) * (j : ℝ) * Real.pi / q))) :=
  Finset.sum_congr rfl fun j _ ↦ by
    rw [show 2 * ((m - (q : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / q =
      2 * (m : ℝ) * (j : ℝ) * Real.pi / q - (j : ℕ) * (2 * Real.pi) by push_cast; field_simp,
      Real.cos_sub_nat_mul_two_pi, Real.sin_sub_nat_mul_two_pi]

/-- Every function in the odd-rank general closed-form family `generalOddComplete` satisfies
`IsRankRecurrence (2 * \rho + 1) \kappa` (``). -/
theorem generalOddComplete_isRankRecurrence (ρ : ℕ) {κ α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (hsum : α ^ (2 * ρ + 1) + β ^ (2 * ρ + 1) = 2 * (κ + 1))
    (hprod : (α * β) ^ (2 * ρ + 1) = 1)
    (A B : ℝ) (A' A'' B' B'' : ℕ → ℝ) :
    IsRankRecurrence (2 * ρ + 1) κ (generalOddComplete ρ α β A B A' A'' B' B'') := by
  set r : ℕ := 2 * ρ + 1
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [isRankRecurrence_iff]; intro n
  simpa only [generalOddComplete_def, generalOddHomog_def] using
    isRankRecurrence_of_periodic_coeff_sub_half hα hβ hsum hprod
      (Cα := fun m : ℤ ↦ A + ∑ j ∈ Finset.Icc 1 ρ,
        (A' j * Real.cos (2 * (m : ℝ) * (j : ℝ) * Real.pi / r) +
         A'' j * Real.sin (2 * (m : ℝ) * (j : ℝ) * Real.pi / r)))
      (Cβ := fun m : ℤ ↦ B + ∑ j ∈ Finset.Icc 1 ρ,
        (B' j * Real.cos (2 * (m : ℝ) * (j : ℝ) * Real.pi / r) +
         B'' j * Real.sin (2 * (m : ℝ) * (j : ℝ) * Real.pi / r)))
      (fun m ↦ by rw [trig_sum_sub_period _ A' A'' r hr0 m])
      (fun m ↦ by rw [trig_sum_sub_period _ B' B'' r hr0 m]) n

/-- Every function in the even-rank general closed-form family `generalEvenComplete` (`1 ≤ \rho`)
satisfies `IsRankRecurrence (2 * \rho) \kappa` (``). -/
theorem generalEvenComplete_isRankRecurrence {ρ : ℕ} (hρ : 1 ≤ ρ) {κ α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (hsum : α ^ (2 * ρ) + β ^ (2 * ρ) = 2 * (κ + 1))
    (hprod : (α * β) ^ (2 * ρ) = 1)
    (A A' B B' : ℝ) (A'' A''' B'' B''' : ℕ → ℝ) :
    IsRankRecurrence (2 * ρ) κ (generalEvenComplete ρ α β A A' B B' A'' A''' B'' B''') := by
  have hρ0 : (ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr0 : ((2 * ρ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hneg1 (m : ℤ) : (-1 : ℝ) ^ (m - ((2 * ρ : ℕ) : ℤ)) = (-1 : ℝ) ^ m := by
    rw [show m - ((2 * ρ : ℕ) : ℤ) = m + 2 * (-(ρ : ℤ)) by push_cast; ring,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]; norm_num
  have hper (c₁ c₂ : ℕ → ℝ) (m : ℤ) :
      (∑ j ∈ Finset.Icc 1 (ρ - 1),
        (c₁ j * Real.cos (((m - ((2 * ρ : ℕ) : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / ρ) +
         c₂ j * Real.sin (((m - ((2 * ρ : ℕ) : ℤ) : ℤ) : ℝ) * (j : ℝ) * Real.pi / ρ))) =
      (∑ j ∈ Finset.Icc 1 (ρ - 1), (c₁ j * Real.cos ((m : ℝ) * (j : ℝ) * Real.pi / ρ) +
        c₂ j * Real.sin ((m : ℝ) * (j : ℝ) * Real.pi / ρ))) := by
    simpa only [show ∀ (k : ℤ) (j : ℕ), 2 * (k : ℝ) * (j : ℝ) * Real.pi / ((2 * ρ : ℕ) : ℝ) =
      (k : ℝ) * (j : ℝ) * Real.pi / ρ by intro k j; push_cast; field_simp] using
      trig_sum_sub_period (Finset.Icc 1 (ρ - 1)) c₁ c₂ (2 * ρ) hr0 m
  rw [isRankRecurrence_iff]; intro n
  simpa only [generalEvenComplete_def, generalEvenHomog_def] using
    isRankRecurrence_of_periodic_coeff_sub_half hα hβ hsum hprod
      (Cα := fun m : ℤ ↦ A + (-1 : ℝ) ^ m * A' + ∑ j ∈ Finset.Icc 1 (ρ - 1),
        (A'' j * Real.cos ((m : ℝ) * (j : ℝ) * Real.pi / ρ) +
         A''' j * Real.sin ((m : ℝ) * (j : ℝ) * Real.pi / ρ)))
      (Cβ := fun m : ℤ ↦ B + (-1 : ℝ) ^ m * B' + ∑ j ∈ Finset.Icc 1 (ρ - 1),
        (B'' j * Real.cos ((m : ℝ) * (j : ℝ) * Real.pi / ρ) +
         B''' j * Real.sin ((m : ℝ) * (j : ℝ) * Real.pi / ρ)))
      (fun m ↦ by rw [hneg1 m, hper A'' A''' m]) (fun m ↦ by rw [hneg1 m, hper B'' B''' m]) n

private lemma exists_periodic_coeff_of_isRankRecurrence {r : ℕ} (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ)
    {u : ℤ → ℝ} (hu : IsRankRecurrence r κ u) :
    ∃ Cα Cβ : ℤ → ℝ, (∀ m : ℤ, Cα (m - (r : ℤ)) = Cα m) ∧
      (∀ m : ℤ, Cβ (m - (r : ℤ)) = Cβ m) ∧
      ∀ n : ℤ, u n = Cα n * charRootAlpha r κ ^ n + Cβ n * charRootBeta r κ ^ n - 1 / 2 := by
  set α : ℝ := charRootAlpha r κ; set β : ℝ := charRootBeta r κ
  have hα := charRootAlpha_ne_zero r hκ.le; have hβ := charRootBeta_ne_zero r hκ.le
  have hΔ : α ^ r - β ^ r ≠ 0 := by
    have := one_lt_pow₀ (one_lt_charRootAlpha hr hκ) (by omega : r ≠ 0)
    have := pow_lt_one₀ (charRootBeta_pos r hκ.le).le (charRootBeta_lt_one hr hκ)
      (by omega : r ≠ 0)
    linarith
  let cα (m : ℤ) := ((u (m + r) + 1 / 2) - (u m + 1 / 2) * β ^ r) / (α ^ r - β ^ r) * α ^ (-m)
  let cβ (m : ℤ) := ((u m + 1 / 2) * α ^ r - (u (m + r) + 1 / 2)) / (α ^ r - β ^ r) * β ^ (-m)
  have hc0 (m : ℤ) : cα m * α ^ m + cβ m * β ^ m - 1 / 2 = u m := by
    dsimp [cα, cβ]; rw [mul_assoc, ← zpow_add₀ hα, neg_add_cancel, zpow_zero, mul_one,
      mul_assoc, ← zpow_add₀ hβ, neg_add_cancel, zpow_zero, mul_one]; field_simp; ring
  have hcr (m : ℤ) : cα m * α ^ (m + r) + cβ m * β ^ (m + r) - 1 / 2 = u (m + r) := by
    dsimp [cα, cβ]; rw [mul_assoc, ← zpow_add₀ hα, show -m + (m + (r : ℤ)) = r by ring,
      zpow_natCast, mul_assoc, ← zpow_add₀ hβ, show -m + (m + (r : ℤ)) = r by ring, zpow_natCast]
    field_simp; ring
  let Cα (n : ℤ) := cα (n % r); let Cβ (n : ℤ) := cβ (n % r)
  have hCα (m : ℤ) : Cα (m - r) = Cα m := by simp [Cα]
  have hCβ (m : ℤ) : Cβ (m - r) = Cβ m := by simp [Cβ]
  refine ⟨Cα, Cβ, hCα, hCβ, fun n ↦ ?_⟩
  have hv := isRankRecurrence_of_periodic_coeff_sub_half hα hβ
    (charRootAlpha_pow_add_charRootBeta_pow hr hκ.le)
    (charRootAlpha_mul_charRootBeta_pow hr hκ.le) hCα hCβ
  refine (isRankRecurrence_eq_of_eq_on_window hr hv hu 0 (fun j hj ↦ ?_) n).symm
  dsimp [Cα, Cβ]; rw [zero_add]
  by_cases hjr : j < r
  · rw [Int.emod_eq_of_lt (by omega) (by omega), hc0]
  · have hj_eq : (j : ℤ) = ((j - r : ℕ) : ℤ) + r := by omega
    rw [show (j : ℤ) % (r : ℤ) = ((j - r : ℕ) : ℤ) by
      rw [hj_eq, show (((j - r : ℕ) : ℤ) + r) % (r : ℤ) = ((j - r : ℕ) : ℤ) % r by simp]
      exact Int.emod_eq_of_lt (by omega) (by omega), hj_eq, hcr]

private lemma cos_two_int_mul_pi (n : ℤ) : Real.cos (((2 * n : ℤ) : ℝ) * Real.pi) = 1 := by
  rw [Real.cos_int_mul_pi, zpow_mul]; norm_num

private lemma cos_int_mul_two_pi_sub (n : ℤ) (x : ℝ) :
    Real.cos ((n : ℝ) * (2 * Real.pi) - x) = Real.cos x := by
  rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.cos_sub, cos_two_int_mul_pi, Real.sin_int_mul_pi]; ring

private lemma sin_int_mul_two_pi_sub (n : ℤ) (x : ℝ) :
    Real.sin ((n : ℝ) * (2 * Real.pi) - x) = -Real.sin x := by
  rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_sub, Real.sin_int_mul_pi, cos_two_int_mul_pi]; ring

private noncomputable def fourierCos (r : ℕ) (f : ℤ → ℝ) (j : ℕ) : ℝ :=
  2 * ((r : ℝ)⁻¹ * ∑ m ∈ Finset.range r,
    f (m : ℤ) * Real.cos (2 * (m : ℝ) * (j : ℝ) * Real.pi / r))

private noncomputable def fourierSin (r : ℕ) (f : ℤ → ℝ) (j : ℕ) : ℝ :=
  2 * ((r : ℝ)⁻¹ * ∑ m ∈ Finset.range r,
    f (m : ℤ) * Real.sin (2 * (m : ℝ) * (j : ℝ) * Real.pi / r))

private noncomputable def fourierTerm (r : ℕ) (f : ℤ → ℝ) (n : ℤ) (k : ℕ) : ℝ :=
  (2⁻¹ * fourierCos r f k) * Real.cos (2 * (n : ℝ) * (k : ℝ) * Real.pi / r) +
  (2⁻¹ * fourierSin r f k) * Real.sin (2 * (n : ℝ) * (k : ℝ) * Real.pi / r)

private lemma fourierTerm_zero (r : ℕ) (f : ℤ → ℝ) (n : ℤ) :
    fourierTerm r f n 0 = (r : ℝ)⁻¹ * ∑ m ∈ Finset.range r, f (m : ℤ) := by
  dsimp [fourierTerm, fourierCos, fourierSin]; simp

private lemma periodic_fourier_sum {r : ℕ} (hr : 0 < r) {f : ℤ → ℝ}
    (hf : ∀ m : ℤ, f (m - (r : ℤ)) = f m) (n : ℤ) :
    f n = ∑ k ∈ Finset.range r, fourierTerm r f n k := by
  have hf_add (m : ℤ) : f (m + r) = f m := by simpa using (hf (m + r)).symm
  have hf_shift (m q : ℤ) : f (m + q * r) = f m := by
    induction q using Int.induction_on with
    | zero => simp
    | succ i ih => rw [show m + ((i : ℤ) + 1) * r = (m + (i : ℤ) * r) + r by ring, hf_add, ih]
    | pred i ih => rw [show m + ((-i - 1 : ℤ)) * r = (m + ((-i : ℤ)) * r) - r by ring, hf, ih]
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr0_C : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrpos : (0 : ℤ) < r := Int.ofNat_lt.mpr hr
  obtain ⟨m₀, hm₀⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n (ne_of_gt hrpos))
  have hm₀_lt : m₀ < r := by have := Int.emod_lt_of_pos n hrpos; omega
  have hdiv : n = (m₀ : ℤ) + (n / r) * r := by have := Int.emod_add_mul_ediv n r; linarith
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / r)
  have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r (by omega)
  let w : ℕ → ℂ := fun m ↦ Complex.exp (2 * Real.pi * Complex.I * ((n - (m : ℤ) : ℤ) : ℂ) / r)
  have hw_eq (m : ℕ) : w m = ζ ^ m₀ * (ζ ^ m)⁻¹ := by
    dsimp [w, ζ]; rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg,
      ← mul_one (Complex.exp _ * Complex.exp _), ← Complex.exp_int_mul_two_pi_mul_I (n / r),
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast
    rw [show (n : ℂ) = (m₀ : ℂ) + ((n / (r : ℤ) : ℤ) : ℂ) * r by exact_mod_cast hdiv]
    field_simp; ring
  have hw_sum : ∀ m ∈ Finset.range r,
      (∑ k ∈ Finset.range r, w m ^ k) = if m = m₀ then (r : ℂ) else 0 := fun m hm ↦ by
    by_cases hmm₀ : m = m₀
    · subst hmm₀
      simp [show w m = 1 by rw [hw_eq m, mul_inv_cancel₀ (pow_ne_zero m (Complex.exp_ne_zero _))]]
    · have hw1 : w m ≠ 1 := fun h ↦ hmm₀ (hζ.injOn_pow hm (Finset.mem_range.mpr hm₀_lt)
        ((mul_inv_eq_one₀ (pow_ne_zero m (Complex.exp_ne_zero _))).mp (hw_eq m ▸ h)).symm)
      have hw_pow : w m ^ r = 1 := by
        rw [hw_eq m, mul_pow, inv_pow, ← pow_mul, mul_comm m₀ r, pow_mul, hζ.pow_eq_one,
          one_pow, ← pow_mul, mul_comm m r, pow_mul, hζ.pow_eq_one, one_pow, inv_one, mul_one]
      rcases mul_eq_zero.mp (by rw [geom_sum_mul (w m) r, hw_pow, sub_self]) with h0 | hs
      · simp [hmm₀, h0]
      · exact absurd (sub_eq_zero.mp hs) hw1
  have hinv : f n = (r : ℝ)⁻¹ * ∑ m ∈ Finset.range r,
      ((f (m : ℤ) : ℂ) * ∑ k ∈ Finset.range r, w m ^ k).re := by
    rw [← Complex.re_sum, show (∑ m ∈ Finset.range r, (f (m : ℤ) : ℂ) * ∑ k ∈ Finset.range r,
        w m ^ k) = (((r : ℝ) * f n : ℝ) : ℂ) by
      rw [Finset.sum_congr rfl fun m hm ↦ by rw [hw_sum m hm, mul_ite, mul_zero],
        Finset.sum_ite_eq' (Finset.range r) m₀ (fun m ↦ (f (m : ℤ) : ℂ) * r),
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hm₀_lt) h,
        show f n = f m₀ by rw [hdiv, hf_shift]]; push_cast; ring,
      Complex.ofReal_re, inv_mul_cancel_left₀ hr0]
  rw [hinv]; simp_rw [Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [fourierTerm, fourierCos, fourierSin]
  have hterm (m : ℕ) : (r : ℝ)⁻¹ * (f (m : ℤ) * (w m ^ k).re) =
      ((r : ℝ)⁻¹ * (f (m : ℤ) * Real.cos (2 * (m : ℝ) * (k : ℝ) * Real.pi / r))) *
        Real.cos (2 * (n : ℝ) * (k : ℝ) * Real.pi / r) +
      ((r : ℝ)⁻¹ * (f (m : ℤ) * Real.sin (2 * (m : ℝ) * (k : ℝ) * Real.pi / r))) *
        Real.sin (2 * (n : ℝ) * (k : ℝ) * Real.pi / r) := by
    dsimp [w]; rw [← Complex.exp_nat_mul,
      show (k : ℂ) * (2 * Real.pi * Complex.I * ((n - (m : ℤ) : ℤ) : ℂ) / r) =
        ((2 * ((n - (m : ℤ) : ℤ) : ℝ) * (k : ℝ) * Real.pi / r : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_re,
      show 2 * ((n - (m : ℤ) : ℤ) : ℝ) * (k : ℝ) * Real.pi / r =
        2 * (n : ℝ) * (k : ℝ) * Real.pi / r - 2 * (m : ℝ) * (k : ℝ) * Real.pi / r by
        push_cast; ring, Real.cos_sub]; ring
  simp_rw [hterm]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.mul_sum]; ring

private lemma fourierTerm_reflect {r : ℕ} (hr : 0 < r) (f : ℤ → ℝ) (n : ℤ)
    {k : ℕ} (hk : k ≤ r) : fourierTerm r f n (r - k) = fourierTerm r f n k := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : ((r - k : ℕ) : ℝ) = (r : ℝ) - k := Nat.cast_sub hk
  have hm_arg (m : ℕ) : 2 * (m : ℝ) * ((r - k : ℕ) : ℝ) * Real.pi / r =
      ((m : ℤ) : ℝ) * (2 * Real.pi) - 2 * (m : ℝ) * k * Real.pi / r := by
    rw [hsub]; push_cast; field_simp
  dsimp [fourierTerm, fourierCos, fourierSin]
  rw [show 2 * (n : ℝ) * ((r - k : ℕ) : ℝ) * Real.pi / r =
      (n : ℝ) * (2 * Real.pi) - 2 * (n : ℝ) * k * Real.pi / r by rw [hsub]; field_simp,
    cos_int_mul_two_pi_sub, sin_int_mul_two_pi_sub,
    Finset.sum_congr rfl fun m _ ↦ by rw [hm_arg m, cos_int_mul_two_pi_sub],
    show (∑ m ∈ Finset.range r,
        f (m : ℤ) * Real.sin (2 * (m : ℝ) * ((r - k : ℕ) : ℝ) * Real.pi / r)) =
      - ∑ m ∈ Finset.range r, f (m : ℤ) * Real.sin (2 * (m : ℝ) * k * Real.pi / r) by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [hm_arg m, sin_int_mul_two_pi_sub]; ring]; ring

private lemma sum_fourierTerm_pair {r : ℕ} (hr : 0 < r) (f : ℤ → ℝ) (n : ℤ)
    {m : ℕ} (hm : 2 * m ≤ r) :
    (∑ j ∈ Finset.range m, fourierTerm r f n (j + 1)) +
      (∑ j ∈ Finset.range m, fourierTerm r f n (r - m + j)) =
    ∑ j ∈ Finset.Icc 1 m,
      (fourierCos r f j * Real.cos (2 * (n : ℝ) * (j : ℝ) * Real.pi / r) +
       fourierSin r f j * Real.sin (2 * (n : ℝ) * (j : ℝ) * Real.pi / r)) := by
  have hrefl : ∑ j ∈ Finset.range m, fourierTerm r f n (r - m + j) =
      ∑ j ∈ Finset.range m, fourierTerm r f n (j + 1) := by
    rw [← Finset.sum_range_reflect (fun j ↦ fourierTerm r f n (r - m + j)) m]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; have hjm : j < m := Finset.mem_range.mp hj
    rw [show r - m + (m - 1 - j) =
      r - (j + 1) by omega]; exact fourierTerm_reflect hr f n (by omega)
  rw [hrefl, ← two_mul, Finset.mul_sum, icc_one_eq_image_range_succ,
    Finset.sum_image (fun a _ b _ h ↦ by omega)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [fourierTerm]; ring

private lemma exists_periodic_odd_trig (ρ : ℕ) {f : ℤ → ℝ}
    (hf : ∀ m : ℤ, f (m - ((2 * ρ + 1 : ℕ) : ℤ)) = f m) :
    ∃ (A : ℝ) (A' A'' : ℕ → ℝ), ∀ n : ℤ,
      f n = A + ∑ j ∈ Finset.Icc 1 ρ,
        (A' j * Real.cos (2 * (n : ℝ) * (j : ℝ) * Real.pi / ((2 * ρ + 1 : ℕ) : ℝ)) +
         A'' j * Real.sin (2 * (n : ℝ) * (j : ℝ) * Real.pi / ((2 * ρ + 1 : ℕ) : ℝ))) := by
  set r : ℕ := 2 * ρ + 1; have hr : 0 < r := by omega
  refine ⟨(r : ℝ)⁻¹ * ∑ m ∈ Finset.range r, f (m : ℤ), fourierCos r f, fourierSin r f, fun n ↦ ?_⟩
  rw [periodic_fourier_sum hr hf n, show ∑ k ∈ Finset.range r, fourierTerm r f n k =
      fourierTerm r f n 0 + (∑ j ∈ Finset.range ρ, fourierTerm r f n (j + 1) +
        ∑ j ∈ Finset.range ρ, fourierTerm r f n (r - ρ + j)) by
      change ∑ k ∈ Finset.range (2 * ρ + 1), fourierTerm r f n k = _
      rw [Finset.sum_range_succ', add_comm _ (fourierTerm r f n 0),
        show 2 * ρ = ρ + ρ by omega, Finset.sum_range_add]
      congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [show r - ρ + j = ρ + j + 1 by omega],
    fourierTerm_zero, sum_fourierTerm_pair hr f n (by omega)]

private lemma exists_periodic_even_trig {ρ : ℕ} (hρ : 1 ≤ ρ) {f : ℤ → ℝ}
    (hf : ∀ m : ℤ, f (m - ((2 * ρ : ℕ) : ℤ)) = f m) :
    ∃ (A A' : ℝ) (A'' A''' : ℕ → ℝ), ∀ n : ℤ,
      f n = A + (-1 : ℝ) ^ n * A' + ∑ j ∈ Finset.Icc 1 (ρ - 1),
        (A'' j * Real.cos ((n : ℝ) * (j : ℝ) * Real.pi / ρ) +
         A''' j * Real.sin ((n : ℝ) * (j : ℝ) * Real.pi / ρ)) := by
  set r : ℕ := 2 * ρ; have hr : 0 < r := by omega
  have hρ0 : (ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨(r : ℝ)⁻¹ * ∑ m ∈ Finset.range r, f (m : ℤ),
    (r : ℝ)⁻¹ * ∑ m ∈ Finset.range r, f (m : ℤ) * (-1 : ℝ) ^ m,
    fourierCos r f, fourierSin r f, fun n ↦ ?_⟩
  set m : ℕ := ρ - 1
  rw [periodic_fourier_sum hr hf n, show ∑ k ∈ Finset.range r, fourierTerm r f n k =
      fourierTerm r f n 0 + fourierTerm r f n ρ +
        (∑ j ∈ Finset.range m, fourierTerm r f n (j + 1) +
         ∑ j ∈ Finset.range m, fourierTerm r f n (r - m + j)) by
      change ∑ k ∈ Finset.range (2 * ρ), fourierTerm r f n k = _
      rw [show 2 * ρ = m + 1 + (m + 1) by omega, Finset.sum_range_add, Finset.sum_range_succ' _ m,
        Finset.sum_range_succ' _ m, show m + 1 + 0 = ρ by omega,
        Finset.sum_congr rfl fun j _ ↦ show fourierTerm r f n (ρ + (j + 1)) =
          fourierTerm r f n (r - m + j) by rw [show ρ + (j + 1) = r - m + j by omega]]; ring,
    fourierTerm_zero, show fourierTerm r f n ρ =
      (-1 : ℝ) ^ n * ((r : ℝ)⁻¹ * ∑ k ∈ Finset.range r, f (k : ℤ) * (-1 : ℝ) ^ k) by
      dsimp [fourierTerm, fourierCos, fourierSin]
      rw [show 2 * (n : ℝ) * (ρ : ℝ) * Real.pi / r = (n : ℝ) * Real.pi by
        dsimp [r]; push_cast; field_simp, Real.cos_int_mul_pi, Real.sin_int_mul_pi, mul_zero,
        add_zero, Finset.sum_congr rfl fun k _ ↦ by
          rw [show 2 * (k : ℝ) * (ρ : ℝ) * Real.pi / r = ((k : ℤ) : ℝ) * Real.pi by
            dsimp [r]; push_cast; field_simp, Real.cos_int_mul_pi, zpow_natCast]]; ring,
    sum_fourierTerm_pair hr f n (by omega)]
  refine congr_arg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [show 2 * (n : ℝ) * (j : ℝ) * Real.pi / r = (n : ℝ) * (j : ℝ) * Real.pi / ρ by
    dsimp [r]; push_cast; field_simp]

/-- Completeness of `generalOddComplete` (``): for `0 < \kappa`, every solution
`u : ℤ → ℝ` of `IsRankRecurrence (2 * \rho + 1) \kappa` belongs to the `generalOddComplete`
family. -/
theorem exists_generalOddComplete_of_isRankRecurrence (ρ : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {u : ℤ → ℝ} (hu : IsRankRecurrence (2 * ρ + 1) κ u) :
    ∃ (A B : ℝ) (A' A'' B' B'' : ℕ → ℝ),
      ∀ n : ℤ, u n =
        generalOddComplete ρ (charRootAlpha (2 * ρ + 1) κ)
          (charRootBeta (2 * ρ + 1) κ) A B A' A'' B' B'' n := by
  obtain ⟨Cα, Cβ, hCα, hCβ, hu⟩ := exists_periodic_coeff_of_isRankRecurrence (by omega) hκ hu
  obtain ⟨A, A', A'', hA⟩ := exists_periodic_odd_trig ρ hCα
  obtain ⟨B, B', B'', hB⟩ := exists_periodic_odd_trig ρ hCβ
  exact ⟨A, B, A', A'', B', B'',
    fun n ↦ by rw [hu n, generalOddComplete_def, generalOddHomog_def, hA n, hB n]⟩

/-- Completeness of `generalEvenComplete` (``): for `1 ≤ \rho` and `0 < \kappa`,
every solution `u : ℤ → ℝ` of `IsRankRecurrence (2 * \rho) \kappa` belongs to the
`generalEvenComplete` family. -/
theorem exists_generalEvenComplete_of_isRankRecurrence {ρ : ℕ} (hρ : 1 ≤ ρ) {κ : ℝ} (hκ : 0 < κ)
    {u : ℤ → ℝ} (hu : IsRankRecurrence (2 * ρ) κ u) :
    ∃ (A A' B B' : ℝ) (A'' A''' B'' B''' : ℕ → ℝ),
      ∀ n : ℤ, u n =
        generalEvenComplete ρ (charRootAlpha (2 * ρ) κ)
          (charRootBeta (2 * ρ) κ) A A' B B' A'' A''' B'' B''' n := by
  obtain ⟨Cα, Cβ, hCα, hCβ, hu⟩ := exists_periodic_coeff_of_isRankRecurrence (by omega) hκ hu
  obtain ⟨A, A', A'', A''', hA⟩ := exists_periodic_even_trig hρ hCα
  obtain ⟨B, B', B'', B''', hB⟩ := exists_periodic_even_trig hρ hCβ
  exact ⟨A, A', B, B', A'', A''', B'', B''',
    fun n ↦ by rw [hu n, generalEvenComplete_def, generalEvenHomog_def, hA n, hB n]⟩

end Papers.arxiv_2102_12392
