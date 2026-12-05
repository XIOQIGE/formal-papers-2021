module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He-Xia Ni, "Some $q$-congruences involving
   central $q$-binomial coefficients", arXiv:2110.10361, https://arxiv.org/abs/2110.10361.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_10361.SecondIdentities

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Corollaries 1.3 and 1.4: Second Pair of Cyclotomic $q$-Congruences and Modulo-$p$ Specializations

Formalizes Corollary 1.3 (``, eqs. ``, ``) and
Corollary 1.4 (``, eqs. ``, ``) from He-Xia Ni,
*Some $q$-congruences involving central $q$-binomial coefficients* (`arXiv:2110.10361`), including
exact boundary repairs and counterexamples for the two statement discrepancies in the source.

## Main declarations

- `Papers.arxiv_2110_10361.lhsQb9`, `Papers.arxiv_2110_10361.rhsQb9Paper`,
  `Papers.arxiv_2110_10361.lhsQb10`: rational-function expressions in `RatFunc ℚ`.
- `Papers.arxiv_2110_10361.corollary_1_3_first`: eq. `` modulo $\Phi_n(X)$ for
  `1 ≤ d` and `d + 3 ≤ n`.
- `Papers.arxiv_2110_10361.corollary_1_3_first_boundary_sub_one`,
  `Papers.arxiv_2110_10361.corollary_1_3_first_boundary_sub_two`: exact repaired congruences
  for `d = n - 1` (`2 ≤ n`) and `d = n - 2` (`3 ≤ n`).
- `Papers.arxiv_2110_10361.corollary_1_3_first_paper_counterexample_2_1`,
  `Papers.arxiv_2110_10361.corollary_1_3_first_paper_counterexample_3_1`: counterexamples to
  the source statement of `` at `(n, d) = (2, 1)` and `(3, 1)`.
- `Papers.arxiv_2110_10361.corollary_1_3_second`: eq. `` modulo $\Phi_n(X)$ for
  all `1 ≤ d < n`.
- `Papers.arxiv_2110_10361.corollary_1_4_first`: eq. `` in `RatModEq p` for every
  odd prime `p`, `1 ≤ a`, and `1 ≤ d < p ^ a`.
- `Papers.arxiv_2110_10361.corollary_1_4_second_repaired`,
  `Papers.arxiv_2110_10361.corollary_1_4_second_paper_counterexample`: unconditional repair of
  eq. `` (congruent to `1 / 2` modulo `p` for all `1 ≤ d < p ^ a`) and counterexample
  to the source `-1 / 2` branch at `p = 3`, `a = 1`, `d = 1`.

## Source correspondence

- `main.tex` (`arXiv:2110.10361`):
  - Corollary 1.3 (``, eqs. ``, ``, lines 222–240;
    proof lines 460–499): `corollary_1_3_first`, `corollary_1_3_first_boundary_sub_one`,
    `corollary_1_3_first_boundary_sub_two`, `corollary_1_3_second`.
  - Corollary 1.4 (``, eqs. ``, ``,
    lines 243–257): `corollary_1_4_first`, `corollary_1_4_second_repaired`.

## Formalization Notes

- In eq. ``, the source right-hand side holds for `1 ≤ d ≤ n - 3`, while for
  `d = n - 1` and `d = n - 2` splitting off both endpoints double-counts the unique `k = 1` term
  (see `README.md#formalization-notes`).
- In eq. ``, the `p ^ a ≡ d (mod 2)` branch `-1 / 2` does not hold; the sum is
  congruent to `1 / 2` modulo `p` for all `1 ≤ d < p ^ a` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2110_10361

open scoped Polynomial LaurentPolynomial

private noncomputable abbrev rX : RatFunc ℚ := RatFunc.X
private noncomputable abbrev lT (k : ℤ) : ℤ[T;T⁻¹] := LaurentPolynomial.T k
private noncomputable abbrev pQ : ℚ[X] →+* RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ)

private lemma cop_poly (n : ℕ) (P : ℚ[X]) : IsCoprime (pQ P).denom (Polynomial.cyclotomic n ℚ) := by
  rw [RatFunc.denom_algebraMap]; exact isCoprime_one_left

private lemma cop_mul {n : ℕ} {f g : RatFunc ℚ} (hf : IsCoprime f.denom (Polynomial.cyclotomic n ℚ))
    (hg : IsCoprime g.denom (Polynomial.cyclotomic n ℚ)) :
    IsCoprime (f * g).denom (Polynomial.cyclotomic n ℚ) :=
  (hf.mul_left hg).of_isCoprime_of_dvd_left
    ((RatFunc.denom_dvd (mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g))).mpr
      ⟨f.num * g.num, by
        rw [map_mul, map_mul, ← div_mul_div_comm, RatFunc.num_div_denom, RatFunc.num_div_denom]⟩)

private lemma mod_poly_left {n : ℕ} (P : ℚ[X]) {f g : RatFunc ℚ} (h : RatFuncModEq n f g) :
    RatFuncModEq n (pQ P * f) (pQ P * g) := ratFuncModEq_mul_left (cop_poly n P) h

private lemma mod_poly_right {n : ℕ} (P : ℚ[X]) {f g : RatFunc ℚ} (h : RatFuncModEq n f g) :
    RatFuncModEq n (f * pQ P) (g * pQ P) := ratFuncModEq_mul_right (cop_poly n P) h

private lemma mod_zpow_left {n : ℕ} (hn : 0 < n) (e : ℤ) {f g : RatFunc ℚ}
    (h : RatFuncModEq n f g) : RatFuncModEq n (rX ^ e * f) (rX ^ e * g) :=
  ratFuncModEq_mul_left (isCoprime_denom_X_zpow_cyclotomic hn e) h

private lemma mod_zpow_right {n : ℕ} (hn : 0 < n) (e : ℤ) {f g : RatFunc ℚ}
    (h : RatFuncModEq n f g) : RatFuncModEq n (f * rX ^ e) (g * rX ^ e) :=
  ratFuncModEq_mul_right (isCoprime_denom_X_zpow_cyclotomic hn e) h

private lemma mod_one_add_X_pow {n : ℕ} (hn : 0 < n) : RatFuncModEq n (1 + rX ^ n) 2 := by
  simpa only [one_add_one_eq_two] using
    ratFuncModEq_add (ratFuncModEq_refl n (1 : RatFunc ℚ)) (ratFuncModEq_X_pow_one hn)

private lemma mod_one_add_X_pow_mul {n : ℕ} (hn : 0 < n) {f g : RatFunc ℚ}
    (hg : IsCoprime g.denom (Polynomial.cyclotomic n ℚ)) (h : RatFuncModEq n f g) :
    RatFuncModEq n ((1 + rX ^ n) * f) (2 * g) := by
  refine ratFuncModEq_mul ?_ hg (mod_one_add_X_pow hn) h
  rw [show (1 + rX ^ n) = pQ (1 + Polynomial.X ^ n) by simp [RatFunc.algebraMap_X]]
  exact cop_poly n _

private lemma mod_zpow_sub {n : ℕ} (hn : 0 < n) {e₁ e₂ k : ℤ} (h : e₁ - e₂ = k * (n : ℤ)) :
    RatFuncModEq n (rX ^ e₁) (rX ^ e₂) := by
  rw [show e₁ = k * (n : ℤ) + e₂ by linarith, zpow_add₀ ratFunc_X_ne_zero]
  simpa only [one_mul] using mod_zpow_right hn e₂ (ratFuncModEq_X_zpow_mul_one hn k)

private lemma not_mod_zero_of_deg_lt {n : ℕ} {P : ℚ[X]} (hP : P ≠ 0)
    (hdeg : P.natDegree < (Polynomial.cyclotomic n ℚ).natDegree) : ¬ RatFuncModEq n (pQ P) 0 :=
  fun h ↦ by
    have hnum := ((ratFuncModEq_iff n _ 0).mp h).2; rw [sub_zero, RatFunc.num_algebraMap] at hnum
    exact not_le_of_gt hdeg (Polynomial.natDegree_le_of_dvd hnum hP)

private lemma qInt_two_mul (n : ℕ) :
    QAnalogue.qInt rX (2 * n) = QAnalogue.qInt rX n * (1 + rX ^ n) := by
  rw [mul_comm, QAnalogue.qInt_mul]; simp [QAnalogue.qInt_def, Finset.sum_range_succ]

private lemma mod_qInt_two_mul_sub_two {n : ℕ} (hn : 2 ≤ n) :
    RatFuncModEq n (QAnalogue.qInt rX (2 * n - 2)) (rX ^ (-2 : ℤ) * pQ (-(1 + Polynomial.X))) := by
  rw [ratFuncModEq_iff_exists_div]
  refine ⟨QAnalogue.polyQInt ℚ (2 * n), (Polynomial.X : ℚ[X]) ^ 2,
    pow_ne_zero 2 Polynomial.X_ne_zero, (isCoprime_X_cyclotomic (by omega)).pow_left,
    QAnalogue.cyclotomic_dvd_polyQInt ℚ (dvd_mul_left n 2) (by omega), ?_⟩
  simp only [QAnalogue.polyQInt_def, QAnalogue.map_qInt, map_pow, map_neg, map_add, map_one,
    RatFunc.algebraMap_X]
  have hadd := QAnalogue.qInt_add rX 2 (2 * n - 2)
  rw [show 2 + (2 * n - 2) = 2 * n by omega] at hadd
  rw [eq_div_iff (pow_ne_zero 2 ratFunc_X_ne_zero), hadd]
  simp only [QAnalogue.qInt_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    pow_one]
  have hz : rX ^ (-2 : ℤ) * rX ^ (2 : ℕ) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ ratFunc_X_ne_zero]; simp
  linear_combination (1 + rX) * hz

private lemma two_mul_choose_two_int (k : ℕ) : 2 * (k.choose 2 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  have hnat : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
  rcases k with _ | k'
  · simp
  · have hz : ((2 * (k' + 1).choose 2 : ℕ) : ℤ) = (((k' + 1) * k' : ℕ) : ℤ) :=
      congrArg Nat.cast (by simpa using hnat)
    push_cast at hz ⊢; linarith

/-- First scaled reciprocal-$[k]_q$ central $q$-binomial sum in `RatFunc ℚ`:
$[d]_X \sum_{k = 1}^{n - 1} X^k \binom{2 k}{k + d}_X (-X^{k + 1}; X)_{n - k} / [k]_X$. -/
noncomputable abbrev lhsQb9 (n d : ℕ) : RatFunc ℚ :=
  QAnalogue.qInt (RatFunc.X : RatFunc ℚ) d * ∑ k ∈ Finset.Icc 1 (n - 1),
    (RatFunc.X : RatFunc ℚ) ^ k * QAnalogue.qBinom RatFunc.X (2 * k) (k + d) *
      (QAnalogue.qPochhammer (-(RatFunc.X ^ (k + 1))) RatFunc.X (n - k) /
        QAnalogue.qInt RatFunc.X k)

/-- Stated cyclotomic right-hand side for `lhsQb9 n d` in `RatFunc ℚ`; congruent to `lhsQb9 n d`
modulo $\Phi_n(X)$ for `1 ≤ d` and `d + 3 ≤ n`, and distinct for `d = n - 1` and `d = n - 2`. -/
noncomputable abbrev rhsQb9Paper (n d : ℕ) : RatFunc ℚ :=
  if n % 2 ≠ d % 2 then
    -2 * (RatFunc.X : RatFunc ℚ) ^ (-((n + 1).choose 2 : ℤ) - ((d + 1).choose 2 : ℤ)) *
        (∑ k ∈ Finset.Icc 2 ((n + 1 - d) / 2 - 1), (-1 : RatFunc ℚ) ^ k *
          (RatFunc.X : RatFunc ℚ) ^ ((k : ℤ) ^ 2 + ((d : ℤ) - 2) * k + 1) *
          (1 + (RatFunc.X : RatFunc ℚ) ^ (d + 2 * k - 1))) -
      2 * (-1 : RatFunc ℚ) ^ ((n + 1 - d) / 2) *
        (RatFunc.X : RatFunc ℚ) ^ (-(((n : ℤ) ^ 2 + 3 * (d : ℤ) ^ 2 - 2 * d - 1) / 4)) +
      2 * (RatFunc.X : RatFunc ℚ) ^ (-(n.choose 2 : ℤ) - (d.choose 2 : ℤ)) *
        (1 + (RatFunc.X : RatFunc ℚ) ^ (d + 1))
  else
    2 * (RatFunc.X : RatFunc ℚ) ^ (-((n + 1).choose 2 : ℤ) - ((d + 1).choose 2 : ℤ)) *
        (∑ k ∈ Finset.Icc 2 ((n - d) / 2 - 1), (-1 : RatFunc ℚ) ^ k *
          (RatFunc.X : RatFunc ℚ) ^ ((k : ℤ) ^ 2 + ((d : ℤ) - 2) * k + 1) *
          (1 + (RatFunc.X : RatFunc ℚ) ^ (d + 2 * k - 1))) +
      2 * (-1 : RatFunc ℚ) ^ ((n - d) / 2) *
        (RatFunc.X : RatFunc ℚ) ^ ((-(n : ℤ) ^ 2 - 2 * n - 3 * (d : ℤ) ^ 2 + 2 * d) / 4) *
        (1 + (RatFunc.X : RatFunc ℚ)) -
      2 * (RatFunc.X : RatFunc ℚ) ^ (-(n.choose 2 : ℤ) - (d.choose 2 : ℤ)) *
        (1 + (RatFunc.X : RatFunc ℚ) ^ (d + 1))

/-- Second scaled reciprocal-$[k]_q$ central $q$-binomial sum in `RatFunc ℚ`:
$[d]_X \sum_{k = 1}^{n} X^k \binom{2 k}{k + d}_X (-X^{k + 1}; X)_{n - k}^2 / [k]_X$. -/
noncomputable abbrev lhsQb10 (n d : ℕ) : RatFunc ℚ :=
  QAnalogue.qInt (RatFunc.X : RatFunc ℚ) d * ∑ k ∈ Finset.Icc 1 n,
    (RatFunc.X : RatFunc ℚ) ^ k * QAnalogue.qBinom RatFunc.X (2 * k) (k + d) *
      (QAnalogue.qPochhammer (-(RatFunc.X ^ (k + 1))) RatFunc.X (n - k) ^ 2 /
        QAnalogue.qInt RatFunc.X k)

private noncomputable def termQb9 (n d k : ℕ) : RatFunc ℚ :=
  (-1 : RatFunc ℚ) ^ k * rX ^ ((3 * k - 2) * (d + k - 1)) *
    (QAnalogue.qInt rX (2 * d + 4 * k - 2) / QAnalogue.qInt rX n) *
    QAnalogue.qBinom rX (2 * n) (n + 1 - d - 2 * k)

private lemma lhsQb9_eq_sum {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    lhsQb9 n d = ∑ k ∈ Finset.Icc 1 ((n + 1 - d) / 2), -termQb9 n d k := by
  rw [lhsQb9, theorem_1_2_first (K := ℚ) (by omega) hd1 hdn, mul_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold termQb9; field_simp [qInt_X_ne_zero (K := ℚ) (m := d) (by omega),
    qInt_X_ne_zero (K := ℚ) (m := n) (by omega)]

private lemma mod_neg_termQb9_inner {n d k : ℕ} (hd1 : 1 ≤ d) (hk1 : 1 ≤ k) (hjk : d + 2 * k ≤ n) :
    RatFuncModEq n (-termQb9 n d k) ((if n % 2 ≠ d % 2 then (-2 : RatFunc ℚ) else 2) *
      rX ^ (-((n + 1).choose 2 : ℤ) - ((d + 1).choose 2 : ℤ)) *
      ((-1 : RatFunc ℚ) ^ k * rX ^ ((k : ℤ) ^ 2 + ((d : ℤ) - 2) * k + 1) *
        (1 + rX ^ (d + 2 * k - 1)))) := by
  set a : ℕ := d + 2 * k - 1; set j : ℕ := n + 1 - d - 2 * k
  have hn0 : 0 < n := by omega
  have hj1 : 1 ≤ j := by omega
  have hjn : j < n := by omega
  have hbin : QAnalogue.qBinom rX (2 * n) j = (QAnalogue.qInt rX (2 * n) / QAnalogue.qInt rX j) *
      QAnalogue.qBinom rX (2 * n - 1) (j - 1) := by
    have h := QAnalogue.qBinom_succ_mul_qInt rX (2 * n - 1) (j - 1)
    rw [show 2 * n - 1 + 1 = 2 * n by omega, show j - 1 + 1 = j by omega] at h
    rwa [div_mul_eq_mul_div, eq_div_iff (qInt_X_ne_zero (by omega))]
  set P_pre : ℚ[X] := -((-1) ^ k * Polynomial.X ^ ((3 * k - 2) * (d + k - 1)) *
    (1 + Polynomial.X ^ a))
  have hrew : -termQb9 n d k = pQ P_pre * ((1 + rX ^ n) *
      ((QAnalogue.qInt rX a / QAnalogue.qInt rX j) * QAnalogue.qBinom rX (2 * n - 1) (j - 1))) := by
    unfold termQb9; dsimp only [P_pre]
    change -((-1 : RatFunc ℚ) ^ k * rX ^ ((3 * k - 2) * (d + k - 1)) *
      (QAnalogue.qInt rX (2 * d + 4 * k - 2) / QAnalogue.qInt rX n) *
      QAnalogue.qBinom rX (2 * n) j) = _
    simp only [map_neg, map_mul, map_pow, map_add, map_one, RatFunc.algebraMap_X]
    rw [show 2 * d + 4 * k - 2 = 2 * a by omega, hbin, qInt_two_mul a, qInt_two_mul n]
    field_simp [qInt_X_ne_zero (K := ℚ) (m := n) hn0, qInt_X_ne_zero (K := ℚ) (m := j) (by omega)]
  have hcop_j : IsCoprime (QAnalogue.polyQInt ℚ j) (Polynomial.cyclotomic n ℚ) := by
    rw [QAnalogue.polyQInt_eq_prod_cyclotomic ℚ (by omega)]
    refine IsCoprime.prod_left fun r hr ↦ Polynomial.cyclotomic.isCoprime_rat ?_
    have := Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp (Finset.mem_erase.mp hr).2).1; omega
  have hqdiv : RatFuncModEq n (QAnalogue.qInt rX a / QAnalogue.qInt rX j)
      (rX ^ (a : ℤ) * pQ (-1)) := by
    rw [zpow_natCast, map_neg, map_one, mul_neg_one, ratFuncModEq_iff_exists_div]
    refine ⟨QAnalogue.polyQInt ℚ n, QAnalogue.polyQInt ℚ j,
      (QAnalogue.monic_polyQInt ℚ (by omega)).ne_zero, hcop_j,
      QAnalogue.cyclotomic_dvd_polyQInt ℚ (dvd_refl n) (by omega), ?_⟩
    have hqj : QAnalogue.qInt rX j ≠ 0 := qInt_X_ne_zero (by omega)
    simp only [QAnalogue.polyQInt_def, QAnalogue.map_qInt, RatFunc.algebraMap_X]
    rw [sub_neg_eq_add, eq_div_iff hqj, add_mul, div_mul_cancel₀ _ hqj, ← QAnalogue.qInt_add,
      show a + j = n by omega]
  have hqbin : RatFuncModEq n (QAnalogue.qBinom rX (2 * n - 1) (j - 1))
      (rX ^ (-(j.choose 2 : ℤ)) * pQ ((-1) ^ (j - 1))) := by
    have hpoly := ratFuncModEq_of_poly_dvd (QAnalogue.cyclotomic_dvd_polyQBinom_mul_sub_one_mul ℤ
      (a := 2) (n := n) (j := j) (by decide) hj1 (by omega))
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, QAnalogue.map_polyQBinom, map_mul,
      map_pow, RatFunc.algebraMap_X, QAnalogue.polyQBinom_def, QAnalogue.map_qBinom,
      RatFunc.algebraMap_X, ← zpow_natCast,
      show pQ (((-1 : ℤ[X]) ^ (j - 1)).map (Int.castRingHom ℚ)) = pQ ((-1) ^ (j - 1)) by simp]
      at hpoly
    have hmul := mod_zpow_left hn0 (-(j.choose 2 : ℤ)) hpoly
    rwa [← mul_assoc, ← zpow_add₀ ratFunc_X_ne_zero, neg_add_cancel, zpow_zero, one_mul] at hmul
  have hcop_qdiv : IsCoprime (QAnalogue.qInt rX a / QAnalogue.qInt rX j).denom
      (Polynomial.cyclotomic n ℚ) := hcop_j.of_isCoprime_of_dvd_left
    ((RatFunc.denom_dvd (QAnalogue.monic_polyQInt ℚ (by omega)).ne_zero).mpr
      ⟨QAnalogue.polyQInt ℚ a, by
        simp only [QAnalogue.polyQInt_def, QAnalogue.map_qInt, RatFunc.algebraMap_X]⟩)
  have hstep3 := mod_poly_left P_pre (mod_one_add_X_pow_mul hn0
    (cop_mul (cop_mul (isCoprime_denom_X_zpow_cyclotomic hn0 _) (cop_poly n _))
      (cop_mul (isCoprime_denom_X_zpow_cyclotomic hn0 _) (cop_poly n _)))
    (ratFuncModEq_mul hcop_qdiv (cop_mul (isCoprime_denom_X_zpow_cyclotomic hn0 _) (cop_poly n _))
      hqdiv hqbin))
  rw [← hrew] at hstep3
  have hsign : (-1 : RatFunc ℚ) ^ (j - 1) = (if n % 2 ≠ d % 2 then (-1 : RatFunc ℚ) else 1) := by
    rw [show j - 1 = n - d - 2 * k by omega]; split_ifs
    · exact Odd.neg_one_pow ⟨(n - d - 2 * k) / 2, by omega⟩
    · exact Even.neg_one_pow ⟨(n - d - 2 * k) / 2, by omega⟩
  set A₀ : ℤ := -((n + 1).choose 2 : ℤ) - ((d + 1).choose 2 : ℤ)
  set B₀ : ℤ := (k : ℤ) ^ 2 + ((d : ℤ) - 2) * k + 1
  set E₁ : ℤ := (((3 * k - 2) * (d + k - 1) : ℕ) : ℤ) + (a : ℤ) - (j.choose 2 : ℤ)
  have hE : E₁ - (A₀ + B₀) = ((d : ℤ) + 2 * (k : ℤ)) * (n : ℤ) := by
    have hq := exponent_qb20_eq hk1 hd1
    have ha_int : (a : ℤ) = (d : ℤ) + 2 * (k : ℤ) - 1 := by omega
    have hj_int : (j : ℤ) = (n : ℤ) + 1 - (d : ℤ) - 2 * (k : ℤ) := by omega
    have hcj := two_mul_choose_two_int j; have hcn := two_mul_choose_two_int (n + 1)
    have hcd := two_mul_choose_two_int (d + 1); push_cast at hcn hcd; rw [hj_int] at hcj
    dsimp only [E₁, A₀, B₀]
    linarith [show 2 * (E₁ - (A₀ + B₀)) = 2 * (((d : ℤ) + 2 * (k : ℤ)) * (n : ℤ)) by
      dsimp only [E₁, A₀, B₀]; linear_combination 2 * hq + 2 * ha_int - hcj + hcn + hcd]
  set P_c : ℚ[X] := (if n % 2 ≠ d % 2 then (-2 : ℚ[X]) else 2) * (-1) ^ k * (1 + Polynomial.X ^ a)
  have hpow : rX ^ ((3 * k - 2) * (d + k - 1)) * rX ^ (a : ℤ) * rX ^ (-(j.choose 2 : ℤ)) =
      rX ^ E₁ := by
    rw [← zpow_natCast, ← zpow_add₀ ratFunc_X_ne_zero, ← zpow_add₀ ratFunc_X_ne_zero]; rfl
  rw [show pQ P_pre * (2 * (rX ^ (a : ℤ) * pQ (-1) *
      (rX ^ (-(j.choose 2 : ℤ)) * pQ ((-1) ^ (j - 1))))) = pQ P_c * rX ^ E₁ by
    dsimp only [P_pre, P_c]; simp only [map_neg, map_mul, map_pow, map_add, map_one,
      RatFunc.algebraMap_X]; rw [hsign]
    split_ifs <;> simp only [map_neg, map_ofNat] <;> rw [← hpow] <;> ring] at hstep3
  have hstep4 := mod_poly_left P_c (mod_zpow_sub hn0 hE)
  rw [show pQ P_c * rX ^ (A₀ + B₀) = (if n % 2 ≠ d % 2 then (-2 : RatFunc ℚ) else 2) * rX ^ A₀ *
      ((-1 : RatFunc ℚ) ^ k * rX ^ B₀ * (1 + rX ^ a)) by
    dsimp only [P_c]; rw [zpow_add₀ ratFunc_X_ne_zero A₀ B₀]
    split_ifs <;> simp only [map_neg, map_mul, map_pow, map_add, map_one, map_ofNat,
      RatFunc.algebraMap_X] <;> ring] at hstep4
  exact ratFuncModEq_trans hstep3 hstep4

/-- Cyclotomic $q$-congruence for `lhsQb9 n d`: for `1 ≤ d` and `d + 3 ≤ n`, `lhsQb9 n d` is
congruent to `rhsQb9Paper n d` modulo $\Phi_n(X)$ in `RatFunc ℚ`. -/
theorem corollary_1_3_first {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d + 3 ≤ n) :
    RatFuncModEq n (lhsQb9 n d) (rhsQb9Paper n d) := by
  set m : ℕ := (n + 1 - d) / 2
  have hn0 : 0 < n := by omega
  have hm1 : 1 ≤ m := by omega
  have hsplit : ∑ k ∈ Finset.Icc 1 m, -termQb9 n d k =
      -termQb9 n d 1 + (∑ k ∈ Finset.Icc 2 (m - 1), -termQb9 n d k) + -termQb9 n d m := by
    have hm_succ : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm_succ]
    rw [Finset.sum_Icc_succ_top (by omega), ← hm_succ]; congr 1
    rw [← Finset.add_sum_erase _ _
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩ : 1 ∈ Finset.Icc 1 (m - 1))]
    exact congrArg (-termQb9 n d 1 + ·) (Finset.sum_congr (by ext k; simp; omega) fun _ _ ↦ rfl)
  rw [lhsQb9_eq_sum hd1 (by omega), hsplit]
  have h1_raw := mod_neg_termQb9_inner (n := n) (d := d) (k := 1) hd1 le_rfl (by omega)
  set A₁ : ℤ := -((n + 1).choose 2 : ℤ) - ((d + 1).choose 2 : ℤ)
  set B₁ : ℤ := ((1 : ℕ) : ℤ) ^ 2 + ((d : ℤ) - 2) * ((1 : ℕ) : ℤ) + 1
  have hE1 : (A₁ + B₁) - (-(n.choose 2 : ℤ) - (d.choose 2 : ℤ)) = (-1 : ℤ) * (n : ℤ) := by
    have hcn : ((n + 1).choose 2 : ℤ) = (n.choose 2 : ℤ) + (n : ℤ) := by
      exact_mod_cast (by rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm] :
        (n + 1).choose 2 = n.choose 2 + n)
    have hcd : ((d + 1).choose 2 : ℤ) = (d.choose 2 : ℤ) + (d : ℤ) := by
      exact_mod_cast (by rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm] :
        (d + 1).choose 2 = d.choose 2 + d)
    dsimp only [A₁, B₁]; push_cast; linarith
  set P₁ : ℚ[X] := (if n % 2 ≠ d % 2 then (2 : ℚ[X]) else -2) * (1 + Polynomial.X ^ (d + 1))
  have h1_adj : RatFuncModEq n (-termQb9 n d 1) ((if n % 2 ≠ d % 2 then (2 : RatFunc ℚ) else -2) *
      rX ^ (-(n.choose 2 : ℤ) - (d.choose 2 : ℤ)) * (1 + rX ^ (d + 1))) := by
    have hstep := mod_poly_left P₁ (mod_zpow_sub hn0 hE1)
    rw [show d + 2 * 1 - 1 = d + 1 by omega] at h1_raw
    change RatFuncModEq n (-termQb9 n d 1) ((if n % 2 ≠ d % 2 then (-2 : RatFunc ℚ) else 2) *
      rX ^ A₁ * ((-1 : RatFunc ℚ) ^ 1 * rX ^ B₁ * (1 + rX ^ (d + 1)))) at h1_raw
    rw [show (if n % 2 ≠ d % 2 then (-2 : RatFunc ℚ) else 2) * rX ^ A₁ *
        ((-1 : RatFunc ℚ) ^ 1 * rX ^ B₁ * (1 + rX ^ (d + 1))) = pQ P₁ * rX ^ (A₁ + B₁) by
      dsimp only [P₁]; rw [zpow_add₀ ratFunc_X_ne_zero A₁ B₁]
      split_ifs <;> simp only [map_mul, map_neg, map_add, map_pow, map_one, map_ofNat,
        RatFunc.algebraMap_X] <;> ring] at h1_raw
    refine ratFuncModEq_trans h1_raw ?_; convert hstep using 1; dsimp only [P₁]
    split_ifs <;> simp only [map_mul, map_neg, map_add, map_pow, map_one, map_ofNat,
      RatFunc.algebraMap_X] <;> ring
  have hmid : RatFuncModEq n (∑ k ∈ Finset.Icc 2 (m - 1), -termQb9 n d k)
      ((if n % 2 ≠ d % 2 then (-2 : RatFunc ℚ) else 2) * rX ^ A₁ *
        ∑ k ∈ Finset.Icc 2 (m - 1), (-1 : RatFunc ℚ) ^ k *
          rX ^ ((k : ℤ) ^ 2 + ((d : ℤ) - 2) * k + 1) * (1 + rX ^ (d + 2 * k - 1))) := by
    rw [Finset.mul_sum]; refine ratFuncModEq_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk; exact mod_neg_termQb9_inner hd1 (by omega) (by omega)
  set E₀ : ℤ := (((3 * m - 2) * (d + m - 1) : ℕ) : ℤ); rw [rhsQb9Paper]
  by_cases hpar : n % 2 = d % 2
  · simp only [ne_eq, hpar, not_true_eq_false, ite_false] at h1_adj hmid ⊢
    have hm_eq : m = (n - d) / 2 := by omega
    have hrew : -termQb9 n d m = pQ (-((-1) ^ m)) *
        ((1 + rX ^ n) * (rX ^ E₀ * QAnalogue.qInt rX (2 * n - 2))) := by
      unfold termQb9; simp only [map_neg, map_pow, map_one]
      rw [show 2 * d + 4 * m - 2 = 2 * n - 2 by omega, show n + 1 - d - 2 * m = 1 by omega,
        QAnalogue.qBinom_one_right, qInt_two_mul n, ← zpow_natCast rX ((3 * m - 2) * (d + m - 1))]
      dsimp only [E₀]; field_simp [qInt_X_ne_zero (K := ℚ) (m := n) hn0]
    have hn_eq : (n : ℤ) = (d : ℤ) + 2 * (m : ℤ) := by omega
    set E₂ : ℤ := (-(n : ℤ) ^ 2 - 2 * n - 3 * (d : ℤ) ^ 2 + 2 * d) / 4
    have hE : (E₀ + -2) - E₂ = ((n : ℤ) - 2) * (n : ℤ) := by
      dsimp only [E₀, E₂]
      rw [show (-(n : ℤ) ^ 2 - 2 * (n : ℤ) - 3 * (d : ℤ) ^ 2 + 2 * (d : ℤ)) / 4 =
          -(d : ℤ) ^ 2 - m * d - m ^ 2 - m by
        rw [show -(n : ℤ) ^ 2 - 2 * (n : ℤ) - 3 * (d : ℤ) ^ 2 + 2 * (d : ℤ) =
            4 * (-(d : ℤ) ^ 2 - m * d - m ^ 2 - m) by rw [hn_eq]; ring,
          Int.mul_ediv_cancel_left _ (by decide : (4 : ℤ) ≠ 0)],
        exponent_qb20_eq hm1 hd1, hn_eq]; ring
    have h1 := mod_zpow_left hn0 E₀ (mod_qInt_two_mul_sub_two (by omega))
    rw [← mul_assoc, ← zpow_add₀ ratFunc_X_ne_zero] at h1
    have hlast_raw := mod_poly_left (-((-1) ^ m)) (mod_one_add_X_pow_mul hn0
      (cop_mul (isCoprime_denom_X_zpow_cyclotomic hn0 E₂) (cop_poly n _))
      (ratFuncModEq_trans h1 (mod_poly_right (-(1 + Polynomial.X)) (mod_zpow_sub hn0 hE))))
    rw [← hrew] at hlast_raw
    have hlast : RatFuncModEq n (-termQb9 n d m) (2 * (-1 : RatFunc ℚ) ^ m * rX ^ E₂ * (1 + rX)) :=
      by convert hlast_raw using 1
         simp only [map_neg, map_pow, map_add, map_one, RatFunc.algebraMap_X]; ring
    rw [← hm_eq]; convert ratFuncModEq_add (ratFuncModEq_add h1_adj hmid) hlast using 1; ring
  · simp only [ne_eq, hpar, not_false_eq_true, ite_true] at h1_adj hmid ⊢
    have hrew : -termQb9 n d m = pQ (-((-1) ^ m)) * ((1 + rX ^ n) * rX ^ E₀) := by
      unfold termQb9; simp only [map_neg, map_pow, map_one]
      rw [show 2 * d + 4 * m - 2 = 2 * n by omega, show n + 1 - d - 2 * m = 0 by omega,
        QAnalogue.qBinom_zero_right, mul_one, qInt_two_mul n,
        mul_div_cancel_left₀ _ (qInt_X_ne_zero hn0), zpow_natCast]; ring
    have hn_eq : (n : ℤ) = (d : ℤ) + 2 * (m : ℤ) - 1 := by omega
    set E₃ : ℤ := -(((n : ℤ) ^ 2 + 3 * (d : ℤ) ^ 2 - 2 * d - 1) / 4)
    have hE : E₀ - E₃ = ((n : ℤ) - 1) * (n : ℤ) := by
      dsimp only [E₀, E₃]
      rw [show ((n : ℤ) ^ 2 + 3 * (d : ℤ) ^ 2 - 2 * (d : ℤ) - 1) / 4 =
          (d : ℤ) ^ 2 - d + m * d - m + m ^ 2 by
        rw [show (n : ℤ) ^ 2 + 3 * (d : ℤ) ^ 2 - 2 * (d : ℤ) - 1 =
            4 * ((d : ℤ) ^ 2 - d + m * d - m + m ^ 2) by rw [hn_eq]; ring,
          Int.mul_ediv_cancel_left _ (by decide : (4 : ℤ) ≠ 0)],
        exponent_qb20_eq hm1 hd1, hn_eq]; ring
    have hlast_raw := mod_poly_left (-((-1) ^ m)) (mod_one_add_X_pow_mul hn0
      (isCoprime_denom_X_zpow_cyclotomic hn0 _) (mod_zpow_sub hn0 hE))
    rw [← hrew] at hlast_raw
    have hlast : RatFuncModEq n (-termQb9 n d m) (-2 * (-1 : RatFunc ℚ) ^ m * rX ^ E₃) := by
      convert hlast_raw using 1; simp only [map_neg, map_pow, map_one]; ring
    convert ratFuncModEq_add (ratFuncModEq_add h1_adj hmid) hlast using 1; ring

/-- Boundary cyclotomic congruence at `d = n - 1`: for every `n ≥ 2`,
`lhsQb9 n (n - 1) ≡ 2 X^{-1} (mod Φ_n(X))` in `RatFunc ℚ`. -/
theorem corollary_1_3_first_boundary_sub_one {n : ℕ} (hn : 2 ≤ n) :
    RatFuncModEq n (lhsQb9 n (n - 1)) (2 * (RatFunc.X : RatFunc ℚ) ^ (-1 : ℤ)) := by
  rw [lhsQb9_eq_sum (by omega) (by omega), show (n + 1 - (n - 1)) / 2 = 1 by omega,
    Finset.Icc_self, Finset.sum_singleton,
    show -termQb9 n (n - 1) 1 = (1 + rX ^ n) * rX ^ ((n - 1 : ℕ) : ℤ) by
      unfold termQb9
      rw [show (3 * 1 - 2) * (n - 1 + 1 - 1) = n - 1 by omega,
        show 2 * (n - 1) + 4 * 1 - 2 = 2 * n by omega, show n + 1 - (n - 1) - 2 * 1 = 0 by omega,
        QAnalogue.qBinom_zero_right, mul_one, qInt_two_mul n,
        mul_div_cancel_left₀ _ (qInt_X_ne_zero (by omega)), zpow_natCast]; ring]
  exact mod_one_add_X_pow_mul (by omega) (isCoprime_denom_X_zpow_cyclotomic (by omega) (-1))
    (mod_zpow_sub (by omega) (show ((n - 1 : ℕ) : ℤ) - (-1 : ℤ) = (1 : ℤ) * (n : ℤ) by omega))

/-- Boundary cyclotomic congruence at `d = n - 2`: for every `n ≥ 3`,
`lhsQb9 n (n - 2) ≡ -2 X^{-4} (1 + X) (mod Φ_n(X))` in `RatFunc ℚ`. -/
theorem corollary_1_3_first_boundary_sub_two {n : ℕ} (hn : 3 ≤ n) :
    RatFuncModEq n (lhsQb9 n (n - 2))
      (-2 * (RatFunc.X : RatFunc ℚ) ^ (-4 : ℤ) * (1 + RatFunc.X)) := by
  have hn0 : 0 < n := by omega
  rw [lhsQb9_eq_sum (by omega) (by omega), show (n + 1 - (n - 2)) / 2 = 1 by omega,
    Finset.Icc_self, Finset.sum_singleton,
    show -termQb9 n (n - 2) 1 =
        (1 + rX ^ n) * (rX ^ ((n - 2 : ℕ) : ℤ) * QAnalogue.qInt rX (2 * n - 2)) by
      unfold termQb9
      rw [show (3 * 1 - 2) * (n - 2 + 1 - 1) = n - 2 by omega,
        show 2 * (n - 2) + 4 * 1 - 2 = 2 * n - 2 by omega,
        show n + 1 - (n - 2) - 2 * 1 = 1 by omega, QAnalogue.qBinom_one_right, qInt_two_mul n,
        ← zpow_natCast rX (n - 2)]; field_simp [qInt_X_ne_zero (K := ℚ) (m := n) hn0]]
  have h1 := mod_zpow_left hn0 ((n - 2 : ℕ) : ℤ) (mod_qInt_two_mul_sub_two (by omega))
  rw [← mul_assoc, ← zpow_add₀ ratFunc_X_ne_zero] at h1
  convert mod_one_add_X_pow_mul hn0
    (cop_mul (isCoprime_denom_X_zpow_cyclotomic hn0 (-4)) (cop_poly n _))
    (ratFuncModEq_trans h1 (mod_poly_right (-(1 + Polynomial.X))
      (mod_zpow_sub hn0 (show (((n - 2 : ℕ) : ℤ) + -2) - (-4 : ℤ) = (1 : ℤ) * (n : ℤ) by omega))))
    using 1
  simp only [map_neg, map_add, map_one, RatFunc.algebraMap_X]; ring

/-- Counterexample at `(n = 2, d = 1)`: `rhsQb9Paper 2 1` reduces to `6 X^{-1} (mod Φ_2)`,
whereas `lhsQb9 2 1 ≡ 2 X^{-1} (mod Φ_2)`. -/
theorem corollary_1_3_first_paper_counterexample_2_1 :
    ¬ RatFuncModEq 2 (lhsQb9 2 1) (rhsQb9Paper 2 1) := fun h ↦ by
  have hcongr := ratFuncModEq_trans
    (ratFuncModEq_symm (corollary_1_3_first_boundary_sub_one (n := 2) (by decide))) h
  rw [show rhsQb9Paper 2 1 = 2 * rX ^ (-1 : ℤ) + 2 * rX ^ (-1 : ℤ) * (1 + rX ^ 2) by
    rw [rhsQb9Paper]; have hIcc : Finset.Icc 2 ((2 + 1 - 1) / 2 - 1) = ∅ := by decide
    simp only [ne_eq, show (2 % 2 = 1 % 2) = False by decide, not_false_eq_true, ite_true, hIcc,
      Finset.sum_empty, mul_zero, zero_sub]; norm_num [Nat.choose]] at hcongr
  have hmul := mod_poly_right Polynomial.X
    (ratFuncModEq_sub hcongr (ratFuncModEq_refl 2 (2 * rX ^ (-1 : ℤ))))
  have hX1 : rX ^ (-1 : ℤ) * pQ Polynomial.X = 1 := by
    rw [RatFunc.algebraMap_X, zpow_neg_one, inv_mul_cancel₀ ratFunc_X_ne_zero]
  have hcalc : (2 * rX ^ (-1 : ℤ) + 2 * rX ^ (-1 : ℤ) * (1 + rX ^ 2) - 2 * rX ^ (-1 : ℤ)) *
      pQ Polynomial.X = 2 * (1 + rX ^ 2) := by linear_combination 2 * (1 + rX ^ 2) * hX1
  rw [sub_self, zero_mul, hcalc] at hmul
  have h2 := mod_poly_left 2 (mod_one_add_X_pow (n := 2) (by decide)); rw [map_ofNat] at h2
  have h4 := ratFuncModEq_trans (ratFuncModEq_symm h2) (ratFuncModEq_symm hmul)
  rw [show (2 : RatFunc ℚ) * 2 = pQ 4 by rw [map_ofNat]; norm_num] at h4
  refine not_mod_zero_of_deg_lt (by norm_num) ?_ h4
  rw [Polynomial.natDegree_cyclotomic 2 ℚ, Polynomial.natDegree_ofNat]; decide

/-- Counterexample at `(n = 3, d = 1)`: `rhsQb9Paper 3 1` differs from `lhsQb9 3 1` by
`-2 X^{-3} (1 + X^2) ≡ -2 X^{-4} (1 + X) (mod Φ_3)`, which is nonzero modulo `Φ_3(X)`. -/
theorem corollary_1_3_first_paper_counterexample_3_1 :
    ¬ RatFuncModEq 3 (lhsQb9 3 1) (rhsQb9Paper 3 1) := fun h ↦ by
  have hcongr := ratFuncModEq_trans
    (ratFuncModEq_symm (corollary_1_3_first_boundary_sub_two (n := 3) (by decide))) h
  rw [show rhsQb9Paper 3 1 = -2 * rX ^ (-4 : ℤ) * (1 + rX) -
      2 * rX ^ (-3 : ℤ) * (1 + rX ^ 2) by
    rw [rhsQb9Paper]; have hIcc : Finset.Icc 2 ((3 - 1) / 2 - 1) = ∅ := by decide
    simp only [ne_eq, not_true_eq_false, ite_false, hIcc, Finset.sum_empty, mul_zero, zero_add]
    norm_num [Nat.choose]] at hcongr
  have hdiff := mod_poly_right (Polynomial.X ^ 4)
    (ratFuncModEq_sub (ratFuncModEq_refl 3 (-2 * rX ^ (-4 : ℤ) * (1 + rX))) hcongr)
  have hX3 : rX ^ (-3 : ℤ) * pQ (Polynomial.X ^ 4) = rX := by
    rw [map_pow, RatFunc.algebraMap_X, ← zpow_natCast rX 4, ← zpow_add₀ ratFunc_X_ne_zero,
      show (-3 : ℤ) + (4 : ℕ) = 1 by decide, zpow_one]
  have hcalc : (-2 * rX ^ (-4 : ℤ) * (1 + rX) -
      (-2 * rX ^ (-4 : ℤ) * (1 + rX) - 2 * rX ^ (-3 : ℤ) * (1 + rX ^ 2))) *
      pQ (Polynomial.X ^ 4) = 2 * (rX + rX ^ 3) := by linear_combination 2 * (1 + rX ^ 2) * hX3
  rw [sub_self, zero_mul, hcalc] at hdiff
  have hstep2 := mod_poly_left 2
    (ratFuncModEq_add (ratFuncModEq_refl 3 rX) (ratFuncModEq_X_pow_one (n := 3) (by decide)))
  rw [map_ofNat] at hstep2
  have hlin : RatFuncModEq 3 (pQ (Polynomial.C 2 * Polynomial.X + Polynomial.C 2)) 0 := by
    convert ratFuncModEq_trans (ratFuncModEq_symm hstep2) (ratFuncModEq_symm hdiff) using 2
    simp only [map_add, map_mul, map_ofNat, RatFunc.algebraMap_X]; ring
  refine not_mod_zero_of_deg_lt
    (fun h0 ↦ by have hc := congrArg (Polynomial.eval 0) h0; norm_num at hc) ?_ hlin
  have hdeg1 : (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 : ℚ[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le 2 Polynomial.X).trans Polynomial.natDegree_X_le) (by simp))
  rw [Polynomial.natDegree_cyclotomic 3 ℚ, show Nat.totient 3 = 2 by decide]; omega

/-- Cyclotomic $q$-congruence for `lhsQb10 n d`: for `1 ≤ d < n`, modulo $\Phi_n(X)$ in
`RatFunc ℚ`, `lhsQb10 n d ≡ 2 X^{-\binom{d}{2}}` if `n` is odd and `-2 X^{-\binom{d}{2}}`
if `n` is even. -/
theorem corollary_1_3_second {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    RatFuncModEq n (lhsQb10 n d) ((if n % 2 = 1 then (2 : RatFunc ℚ) else (-2 : RatFunc ℚ)) *
      (RatFunc.X : RatFunc ℚ) ^ (-(d.choose 2 : ℤ))) := by
  have hn0 : 0 < n := by omega
  have hqd : QAnalogue.qInt rX d ≠ 0 := qInt_X_ne_zero (by omega)
  have hlhs : lhsQb10 n d = ∑ k ∈ Finset.Icc d (n - 1),
      rX ^ ((k + 1).choose 2 - d.choose 2) * QAnalogue.qBinom rX (2 * n + 1) (n - k) +
      rX ^ ((n + 1).choose 2 - d.choose 2) := by
    rw [lhsQb10, theorem_1_2_second (K := ℚ) (by omega) hd1 hdn, mul_add, mul_div_cancel₀ _ hqd,
      Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦ by
      rw [← mul_assoc, mul_comm (QAnalogue.qInt _ d), mul_assoc, mul_div_cancel₀ _ hqd])
  have htop_mem : n - 1 ∈ Finset.Icc d (n - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  rw [hlhs, ← Finset.add_sum_erase _ _ htop_mem]
  have hbin_mod : ∀ k ∈ Finset.Icc d (n - 1),
      RatFuncModEq n (QAnalogue.qBinom rX (2 * n + 1) (n - k))
        (if k = n - 1 then (1 : RatFunc ℚ) else 0) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hpoly := ratFuncModEq_of_poly_dvd
      (lemma_qBinom_two_mul_add_one_mod_cyclotomic ℤ (by omega : 1 < n) (n - k))
    rw [QAnalogue.map_polyQBinom, QAnalogue.polyQBinom_def, QAnalogue.map_qBinom,
      RatFunc.algebraMap_X] at hpoly
    by_cases hkn : k = n - 1
    · have hc : n - k = 0 ∨ n - k = 1 ∨ n - k = 2 * n ∨ n - k = 2 * n + 1 :=
        Or.inr (Or.inl (by omega))
      simp only [hc, ite_true, Polynomial.map_one, map_one] at hpoly
      simpa only [hkn, ite_true] using hpoly
    · have hc1 : ¬ (n - k = 0 ∨ n - k = 1 ∨ n - k = 2 * n ∨ n - k = 2 * n + 1) := by omega
      have hc2 : ¬ (n - k = n ∨ n - k = n + 1) := by omega
      simp only [hc1, hc2, ite_false, Polynomial.map_zero, map_zero] at hpoly
      simpa only [hkn, ite_false] using hpoly
  have htop_term : RatFuncModEq n
      (rX ^ ((n - 1 + 1).choose 2 - d.choose 2) * QAnalogue.qBinom rX (2 * n + 1) (n - (n - 1)))
      (rX ^ (n.choose 2 - d.choose 2)) := by
    simpa only [map_pow, RatFunc.algebraMap_X, ite_true, mul_one, show n - 1 + 1 = n by omega] using
      mod_poly_left (Polynomial.X ^ ((n - 1 + 1).choose 2 - d.choose 2)) (hbin_mod (n - 1) htop_mem)
  have hrest : RatFuncModEq n (∑ k ∈ (Finset.Icc d (n - 1)).erase (n - 1),
      rX ^ ((k + 1).choose 2 - d.choose 2) * QAnalogue.qBinom rX (2 * n + 1) (n - k)) 0 := by
    simpa only [Finset.sum_const_zero] using ratFuncModEq_sum (g := fun _ ↦ (0 : RatFunc ℚ))
      fun k hk ↦ by
        have hne : k ≠ n - 1 := (Finset.mem_erase.mp hk).1
        simpa only [map_pow, RatFunc.algebraMap_X, hne, ite_false, mul_zero] using
          mod_poly_left (Polynomial.X ^ ((k + 1).choose 2 - d.choose 2))
            (hbin_mod k (Finset.mem_erase.mp hk).2)
  have h1 := ratFuncModEq_add (ratFuncModEq_add htop_term hrest)
    (ratFuncModEq_refl n (rX ^ ((n + 1).choose 2 - d.choose 2)))
  have hch_succ : ((n + 1).choose 2 : ℤ) = (n : ℤ) + (n.choose 2 : ℤ) := by
    exact_mod_cast (by rw [Nat.choose_succ_succ, Nat.choose_one_right] :
      (n + 1).choose 2 = n + n.choose 2)
  have hp1 : rX ^ (n.choose 2 - d.choose 2) = rX ^ (n.choose 2 : ℤ) * rX ^ (-(d.choose 2 : ℤ)) := by
    rw [← zpow_natCast, Nat.cast_sub (Nat.choose_le_choose 2 (by omega)), sub_eq_add_neg,
      zpow_add₀ ratFunc_X_ne_zero]
  have hp2 : rX ^ ((n + 1).choose 2 - d.choose 2) =
      rX ^ n * rX ^ (n.choose 2 : ℤ) * rX ^ (-(d.choose 2 : ℤ)) := by
    rw [← zpow_natCast, ← zpow_natCast rX n, Nat.cast_sub (Nat.choose_le_choose 2 (by omega)),
      hch_succ, sub_eq_add_neg, zpow_add₀ ratFunc_X_ne_zero, zpow_add₀ ratFunc_X_ne_zero]
  rw [show rX ^ (n.choose 2 - d.choose 2) + 0 + rX ^ ((n + 1).choose 2 - d.choose 2) =
      ((1 + rX ^ n) * rX ^ (n.choose 2 : ℤ)) * rX ^ (-(d.choose 2 : ℤ)) by
    rw [hp1, hp2]; ring] at h1
  have hch_pow : RatFuncModEq n (rX ^ (n.choose 2 : ℤ)) (pQ (if n % 2 = 1 then 1 else -1)) := by
    set m : ℕ := n / 2; by_cases hodd : n % 2 = 1
    · simp only [hodd, ite_true, map_one]; have hn_z : (n : ℤ) = 2 * (m : ℤ) + 1 := by omega
      simpa only [zpow_zero] using mod_zpow_sub hn0
        (show (n.choose 2 : ℤ) - 0 = (m : ℤ) * (n : ℤ) by
          linarith [two_mul_choose_two_int n,
            show 2 * (m : ℤ) * (n : ℤ) = (n : ℤ) * ((n : ℤ) - 1) by rw [hn_z]; ring])
    · simp only [hodd, ite_false, map_neg, map_one]; have hn_eq : n = 2 * m := by omega
      have hn_z : (n : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hn_eq
      refine ratFuncModEq_trans (mod_zpow_sub hn0
        (show (n.choose 2 : ℤ) - (m : ℤ) = ((m : ℤ) - 1) * (n : ℤ) by
          linarith [two_mul_choose_two_int n,
            show 2 * ((m : ℤ) - 1) * (n : ℤ) + 2 * (m : ℤ) = (n : ℤ) * ((n : ℤ) - 1) by
              rw [hn_z]; ring])) ?_
      rw [zpow_natCast, hn_eq]
      have hdvd : Polynomial.cyclotomic (2 * m) ℚ ∣
          ((Polynomial.X : ℚ[X]) ^ m - 1) * (Polynomial.X ^ m + 1) := by
        rw [show ((Polynomial.X : ℚ[X]) ^ m - 1) * (Polynomial.X ^ m + 1) =
            Polynomial.X ^ (2 * m) - 1 by rw [mul_comm 2 m, pow_mul]; ring,
          ← Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < 2 * m) ℚ]
        exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self (2 * m) (by omega))
      have hcop : IsCoprime ((Polynomial.X : ℚ[X]) ^ m - 1) (Polynomial.cyclotomic (2 * m) ℚ) := by
        rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < m) ℚ]
        refine IsCoprime.prod_left fun r hr ↦ Polynomial.cyclotomic.isCoprime_rat ?_
        have := Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hr).1; omega
      exact (ratFuncModEq_iff_exists_div _ _ _).mpr ⟨Polynomial.X ^ m + 1, 1, one_ne_zero,
        isCoprime_one_left, hcop.symm.dvd_of_dvd_mul_left hdvd, by simp [RatFunc.algebraMap_X]⟩
  have hsum_pow : RatFuncModEq n ((1 + rX ^ n) * rX ^ (n.choose 2 : ℤ))
      (if n % 2 = 1 then (2 : RatFunc ℚ) else (-2 : RatFunc ℚ)) := by
    convert mod_one_add_X_pow_mul hn0 (cop_poly n _) hch_pow using 1
    split_ifs <;> simp only [map_one, map_neg] <;> norm_num
  exact ratFuncModEq_trans h1 (mod_zpow_right hn0 _ hsum_pow)

private lemma qBallot_dvd_all {k d : ℕ} (hd1 : 1 ≤ d) :
    QAnalogue.polyQInt ℤ k ∣ QAnalogue.polyQInt ℤ d * QAnalogue.polyQBinom ℤ (2 * k) (k + d) := by
  by_cases hdk : d ≤ k
  · exact QAnalogue.polyQInt_dvd_polyQInt_mul_polyQBinom_two_mul ℤ hd1 hdk
  · rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_eq_zero_of_lt _ (by omega), mul_zero]
    exact dvd_zero _

private noncomputable def qBallotPoly (k d : ℕ) : ℤ[X] :=
  if h : 1 ≤ d then (qBallot_dvd_all (k := k) h).choose else 0

private lemma polyQInt_mul_qBallotPoly (k : ℕ) {d : ℕ} (hd1 : 1 ≤ d) :
    QAnalogue.polyQInt ℤ k * qBallotPoly k d =
      QAnalogue.polyQInt ℤ d * QAnalogue.polyQBinom ℤ (2 * k) (k + d) := by
  unfold qBallotPoly; simp only [hd1, dite_true]; exact (qBallot_dvd_all hd1).choose_spec.symm

private noncomputable def lhsGenPoly (r top n d : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.Icc 1 top, Polynomial.X ^ k * qBallotPoly k d *
    QAnalogue.qPochhammer (-(Polynomial.X ^ (k + 1))) Polynomial.X (n - k) ^ r

private lemma laurentToRatFunc_lhsGenPoly (r top n : ℕ) {d : ℕ} (hd1 : 1 ≤ d) :
    laurentToRatFunc (lhsGenPoly r top n d).toLaurent =
      QAnalogue.qInt rX d * ∑ k ∈ Finset.Icc 1 top, rX ^ k * QAnalogue.qBinom rX (2 * k) (k + d) *
        (QAnalogue.qPochhammer (-(rX ^ (k + 1))) rX (n - k) ^ r / QAnalogue.qInt rX k) := by
  unfold lhsGenPoly; rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
  have hqb : laurentToRatFunc (qBallotPoly k d).toLaurent =
      QAnalogue.qInt rX d * QAnalogue.qBinom rX (2 * k) (k + d) / QAnalogue.qInt rX k := by
    have h := congrArg (fun p : ℤ[X] ↦ pQ (p.map (Int.castRingHom ℚ)))
      (polyQInt_mul_qBallotPoly k hd1)
    rw [Polynomial.map_mul, Polynomial.map_mul, QAnalogue.map_polyQInt, QAnalogue.map_polyQInt,
      QAnalogue.map_polyQBinom, map_mul, map_mul, QAnalogue.polyQInt_def, QAnalogue.polyQInt_def,
      QAnalogue.polyQBinom_def, QAnalogue.map_qInt, QAnalogue.map_qInt, QAnalogue.map_qBinom,
      RatFunc.algebraMap_X] at h
    rwa [laurentToRatFunc_toLaurent, eq_div_iff (qInt_X_ne_zero (by omega)), mul_comm]
  rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hqb, laurentToRatFunc_toLaurent,
    laurentToRatFunc_toLaurent, Polynomial.map_pow, Polynomial.map_X, map_pow, RatFunc.algebraMap_X,
    show pQ ((QAnalogue.qPochhammer (-(Polynomial.X ^ (k + 1))) (Polynomial.X : ℤ[X])
        (n - k)).map (Int.castRingHom ℚ)) = QAnalogue.qPochhammer (-(rX ^ (k + 1))) rX (n - k) by
      rw [← Polynomial.coe_mapRingHom, QAnalogue.map_qPochhammer, map_neg, map_pow,
        Polynomial.coe_mapRingHom, Polynomial.map_X, QAnalogue.map_qPochhammer, map_neg, map_pow,
        RatFunc.algebraMap_X]]; ring

private lemma eval_one_lhsGenPoly (r : ℕ) {top n d : ℕ} (htop : top ≤ n) (hd1 : 1 ≤ d) :
    ((Polynomial.eval (1 : ℤ) (lhsGenPoly r top n d) : ℤ) : ℚ) =
      (((2 ^ r) ^ n : ℕ) : ℚ) * ((d : ℚ) * ∑ k ∈ Finset.Icc 1 top,
        (((2 * k).choose (k + d) : ℕ) : ℚ) / ((k : ℚ) * ((2 ^ r : ℕ) : ℚ) ^ k)) := by
  have heval_poch : ∀ s m : ℕ, Polynomial.eval (1 : ℤ)
      (QAnalogue.qPochhammer (-(Polynomial.X ^ s)) (Polynomial.X : ℤ[X]) m) = (2 : ℤ) ^ m := by
    intro s m; rw [← Polynomial.coe_evalRingHom, QAnalogue.map_qPochhammer]
    simp only [Polynomial.coe_evalRingHom, map_neg, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, QAnalogue.qPochhammer_def, mul_one, sub_neg_eq_add]; norm_num
  unfold lhsGenPoly
  rw [← Polynomial.coe_evalRingHom, map_sum, Int.cast_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
  have hqb : ((Polynomial.eval (1 : ℤ) (qBallotPoly k d) : ℤ) : ℚ) =
      (d : ℚ) * (((2 * k).choose (k + d) : ℕ) : ℚ) / (k : ℚ) := by
    have h := congrArg (Polynomial.eval (1 : ℤ)) (polyQInt_mul_qBallotPoly k hd1)
    simp only [Polynomial.eval_mul, QAnalogue.eval_polyQInt, QAnalogue.qInt_one_left,
      QAnalogue.polyQBinom_eval_one] at h
    have hq : ((k : ℤ) * Polynomial.eval (1 : ℤ) (qBallotPoly k d) : ℚ) =
        ((d : ℤ) * (((2 * k).choose (k + d) : ℕ) : ℤ) : ℚ) := by exact_mod_cast h
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (by omega) : (k : ℚ) ≠ 0), mul_comm]; simpa using hq
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, one_mul, heval_poch, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    hqb, Nat.cast_pow, Nat.cast_ofNat]
  set b : ℚ := (2 : ℚ) ^ r; have hbk : b ^ k ≠ 0 := pow_ne_zero k (pow_ne_zero r (by norm_num))
  have hsub : ((2 : ℚ) ^ (n - k)) ^ r = b ^ (n - k) := by
    dsimp only [b]; rw [← pow_mul, mul_comm, pow_mul]
  rw [hsub, show b ^ n = b ^ (n - k) * b ^ k by rw [← pow_add, Nat.sub_add_cancel (by omega)]]
  field_simp [hbk]

private lemma prime_dvd_two_pow_sub_one {p a : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    (p : ℤ) ∣ (2 : ℤ) ^ (p ^ a - 1) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; rcases hp_odd with ⟨m, rfl⟩; omega
  have hsub_dvd : p - 1 ∣ p ^ a - 1 := by
    induction a with
    | zero => simp
    | succ k ih =>
      have hp_le : p ≤ p * p ^ k := le_mul_of_one_le_right (by omega) (Nat.one_le_pow k p hp.pos)
      rw [show p ^ (k + 1) - 1 = p * (p ^ k - 1) + (p - 1) by
        rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]; omega]
      exact dvd_add (dvd_mul_of_dvd_right ih p) (dvd_refl _)
  have h2ne : (2 : ZMod p) ≠ 0 := fun h2 ↦ by
    have hd : p ∣ 2 :=
      Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h2))
    have := Nat.le_of_dvd (by decide) hd; omega
  obtain ⟨q, hq⟩ := hsub_dvd; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
  rw [hq, pow_mul, ZMod.pow_card_sub_one_eq_one h2ne, one_pow, sub_self]

private lemma coprime_two_pow_prime {p n : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    Nat.Coprime (2 ^ n) p := by
  refine (hp.coprime_iff_not_dvd.mpr fun h ↦ ?_).symm.pow_left n
  have := hp.two_le; have := Nat.le_of_dvd (by decide) h; rcases hp_odd with ⟨m, rfl⟩; omega

private lemma dvd_eval_poly_sub {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) {P : ℤ[X]} {g : ℤ[T;T⁻¹]}
    (h : RatFuncModEq (p ^ a) (laurentToRatFunc P.toLaurent) (laurentToRatFunc g)) :
    (p : ℤ) ∣ Polynomial.eval (1 : ℤ) P - evalOneLaurent g := by
  have he := dvd_evalOneLaurent_sub_of_cyclotomic_dvd hp ha
    (cyclotomic_toLaurent_dvd_of_ratFuncModEq h)
  rwa [evalOneLaurent_toLaurent] at he

/-- First $p$-local rational congruence: for any odd prime $p$, $a \ge 1$, and $1 \le d < p^a$,
modulo $p$ in `ℚ`, $d \sum_{k=1}^{p^a-1} \binom{2k}{k+d} / (k 2^k) - (-1)^d \equiv 0$, $1$, or
$-1$ according as $p^a \not\equiv d \pmod 2$, $p^a \equiv d \pmod 4$, or
$p^a \equiv d + 2 \pmod 4$. -/
theorem corollary_1_4_first {p a d : ℕ} (hp : p.Prime) (hp_odd : Odd p) (ha : 1 ≤ a)
    (hd1 : 1 ≤ d) (hdn : d < p ^ a) :
    RatModEq p ((d : ℚ) * (∑ k ∈ Finset.Icc 1 (p ^ a - 1),
      (((2 * k).choose (k + d) : ℕ) : ℚ) / ((k : ℚ) * (2 : ℚ) ^ k)) - (-1 : ℚ) ^ d)
      (if p ^ a % 2 ≠ d % 2 then (0 : ℚ) else if p ^ a % 4 = d % 4 then (1 : ℚ) else (-1 : ℚ)) := by
  set n : ℕ := p ^ a; have hn_mod2 : n % 2 = 1 := Nat.odd_iff.mp hp_odd.pow
  have hp3 : 3 ≤ p := by have := hp.two_le; rcases hp_odd with ⟨m, rfl⟩; omega
  have hn3 : 3 ≤ n := le_trans hp3 (by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos ha)
  have hlhs_rf : laurentToRatFunc (lhsGenPoly 1 (n - 1) n d).toLaurent = lhsQb9 n d := by
    simpa only [pow_one] using laurentToRatFunc_lhsGenPoly 1 (n - 1) n hd1
  set R : ℤ := if n % 2 ≠ d % 2 then 2 else if n % 4 = d % 4 then 0 else -4
  have hdvd_Z : (p : ℤ) ∣ Polynomial.eval (1 : ℤ) (lhsGenPoly 1 (n - 1) n d) - R := by
    by_cases h3 : d + 3 ≤ n
    · have htel : ∀ {m : ℕ}, 2 ≤ m →
          2 * (∑ k ∈ Finset.Icc 2 (m - 1), (-1 : ℤ) ^ k) + (-1 : ℤ) ^ m = 1 := by
        intro m hm; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
        induction r with
        | zero => simp
        | succ r ih =>
          rw [show 2 + (r + 1) - 1 = (2 + r - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
            show (2 + r - 1) + 1 = 2 + r by omega, show 2 + (r + 1) = (2 + r) + 1 by omega,
            mul_add, pow_succ (-1 : ℤ) (2 + r)]; linarith [ih (by omega)]
      set g_sum := fun m : ℕ ↦ ∑ k ∈ Finset.Icc 2 (m - 1), (-1 : ℤ[T;T⁻¹]) ^ k *
        lT ((k : ℤ) ^ 2 + ((d : ℤ) - 2) * k + 1) * (1 + lT ((d + 2 * k - 1 : ℕ) : ℤ))
      set g_pre := lT (-((n + 1).choose 2 : ℤ) - ((d + 1).choose 2 : ℤ))
      set g_tail := 2 * lT (-(n.choose 2 : ℤ) - (d.choose 2 : ℤ)) * (1 + lT ((d + 1 : ℕ) : ℤ))
      set g : ℤ[T;T⁻¹] :=
        if n % 2 ≠ d % 2 then
          -2 * g_pre * g_sum ((n + 1 - d) / 2) - 2 * (-1 : ℤ[T;T⁻¹]) ^ ((n + 1 - d) / 2) *
            lT (-(((n : ℤ) ^ 2 + 3 * (d : ℤ) ^ 2 - 2 * d - 1) / 4)) + g_tail
        else
          2 * g_pre * g_sum ((n - d) / 2) + 2 * (-1 : ℤ[T;T⁻¹]) ^ ((n - d) / 2) *
            lT ((-(n : ℤ) ^ 2 - 2 * n - 3 * (d : ℤ) ^ 2 + 2 * d) / 4) * (1 + lT 1) - g_tail
      have hrf := corollary_1_3_first hd1 h3
      have hrhs_rf : laurentToRatFunc g = rhsQb9Paper n d := by
        dsimp only [g, g_sum, g_pre, g_tail]; rw [rhsQb9Paper]; split_ifs <;>
          simp only [map_sub, map_add, map_mul, map_neg, map_pow, map_sum, map_ofNat, map_one,
            laurentToRatFunc_T, zpow_natCast, zpow_one]
      rw [← hlhs_rf, ← hrhs_rf] at hrf
      have heval_sum : ∀ m : ℕ,
          evalOneLaurent (g_sum m) = 2 * ∑ k ∈ Finset.Icc 2 (m - 1), (-1 : ℤ) ^ k := by
        intro m; dsimp only [g_sum]; rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        simp only [map_mul, map_pow, map_neg, map_one, map_add, evalOneLaurent_T]; ring
      have heval_rhs : evalOneLaurent g = R := by
        dsimp only [g, g_pre, g_tail, R]; by_cases hpar : n % 2 = d % 2
        · simp only [ne_eq, hpar, not_true_eq_false, ite_false, map_add, map_sub, map_mul, map_neg,
            map_pow, map_ofNat, map_one, evalOneLaurent_T, heval_sum, mul_one]
          have ht := htel (m := (n - d) / 2) (by omega); split_ifs with h4
          · linarith [show (-1 : ℤ) ^ ((n - d) / 2) = 1 from
              Even.neg_one_pow ⟨(n - d) / 4, by omega⟩]
          · linarith [show (-1 : ℤ) ^ ((n - d) / 2) = -1 from
              Odd.neg_one_pow ⟨((n - d) / 2 - 1) / 2, by omega⟩]
        · simp only [ne_eq, hpar, not_false_eq_true, ite_true, map_add, map_sub, map_mul, map_neg,
            map_pow, map_ofNat, map_one, evalOneLaurent_T, heval_sum, mul_one]
          linarith [htel (m := (n + 1 - d) / 2) (by omega)]
      simpa only [heval_rhs] using dvd_eval_poly_sub hp ha hrf
    · by_cases h1 : d = n - 1
      · rw [show R = 2 by dsimp only [R]; split_ifs <;> omega]
        subst h1; have hrf := corollary_1_3_first_boundary_sub_one (n := n) (by omega)
        rw [← hlhs_rf, show (2 * rX ^ (-1 : ℤ)) = laurentToRatFunc (2 * lT (-1 : ℤ)) by
          simp only [map_mul, map_ofNat, laurentToRatFunc_T]] at hrf
        simpa only [map_mul, map_ofNat, evalOneLaurent_T, mul_one] using dvd_eval_poly_sub hp ha hrf
      · have h2 : d = n - 2 := by omega
        rw [show R = -4 by dsimp only [R]; split_ifs <;> omega]
        subst h2; have hrf := corollary_1_3_first_boundary_sub_two (n := n) hn3
        rw [← hlhs_rf, show (-2 * rX ^ (-4 : ℤ) * (1 + rX)) =
            laurentToRatFunc (-2 * lT (-4 : ℤ) * (1 + lT 1)) by
          simp only [map_mul, map_add, map_neg, map_ofNat, map_one, laurentToRatFunc_T,
            zpow_one]] at hrf
        convert dvd_eval_poly_sub hp ha hrf using 1
        simp only [map_mul, map_neg, map_ofNat, map_add, map_one, evalOneLaurent_T]; norm_num
  set T_int : ℤ := if n % 2 ≠ d % 2 then 0 else if n % 4 = d % 4 then 1 else -1
  have hR_eq : R = 2 * ((-1 : ℤ) ^ d + T_int) := by
    dsimp only [R, T_int]; by_cases hpar : n % 2 = d % 2
    · have hdo : (-1 : ℤ) ^ d = -1 := Odd.neg_one_pow ⟨d / 2, by omega⟩
      simp only [ne_eq, hpar, not_true_eq_false, ite_false, hdo]; split_ifs <;> norm_num
    · have hde : (-1 : ℤ) ^ d = 1 := Even.neg_one_pow ⟨d / 2, by omega⟩
      simp only [ne_eq, hpar, not_false_eq_true, ite_true, hde]; norm_num
  have h2pow : (p : ℤ) ∣ (2 : ℤ) ^ n - 2 := by
    rw [show (2 : ℤ) ^ n - 2 = 2 * ((2 : ℤ) ^ (n - 1) - 1) by
      linarith [show (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]]]
    exact dvd_mul_of_dvd_right (prime_dvd_two_pow_sub_one (a := a) hp hp_odd) 2
  have hmod2 : RatModEq p (((2 ^ n : ℕ) : ℚ) * (((-1 : ℤ) ^ d + T_int : ℤ) : ℚ)) (R : ℚ) := by
    have hd := ratModEq_of_int_dvd (p := p) (a := (2 : ℤ) ^ n * ((-1 : ℤ) ^ d + T_int))
      (b := 2 * ((-1 : ℤ) ^ d + T_int)) (by rw [← sub_mul]; exact dvd_mul_of_dvd_left h2pow _)
    rwa [show (((2 : ℤ) ^ n * ((-1 : ℤ) ^ d + T_int) : ℤ) : ℚ) =
      ((2 ^ n : ℕ) : ℚ) * (((-1 : ℤ) ^ d + T_int : ℤ) : ℚ) by push_cast; rfl,
      ← congrArg Int.cast hR_eq] at hd
  have hcomb := ratModEq_trans (ratModEq_of_int_dvd hdvd_Z) (ratModEq_symm hmod2)
  have heval1 := eval_one_lhsGenPoly 1 (Nat.sub_le n 1) hd1
  simp only [pow_one, Nat.cast_ofNat] at heval1; rw [heval1] at hcomb
  have hsub := ratModEq_sub (ratModEq_div_nat (c := 2 ^ n) (pow_ne_zero n (by decide))
    (coprime_two_pow_prime hp hp_odd) hcomb) (ratModEq_refl p ((-1 : ℚ) ^ d))
  rwa [show (((-1 : ℤ) ^ d + T_int : ℤ) : ℚ) - (-1 : ℚ) ^ d =
      (if n % 2 ≠ d % 2 then (0 : ℚ) else if n % 4 = d % 4 then (1 : ℚ) else (-1 : ℚ)) by
    dsimp only [T_int]; split_ifs <;> push_cast <;> ring] at hsub

/-- Second $p$-local rational congruence: for every odd prime $p$, $a \ge 1$, and $1 \le d < p^a$,
modulo $p$ in `ℚ`, $d \sum_{k=1}^{p^a} \binom{2k}{k+d} / (k 4^k) \equiv 1 / 2$ unconditionally. -/
theorem corollary_1_4_second_repaired {p a d : ℕ} (hp : p.Prime) (hp_odd : Odd p) (ha : 1 ≤ a)
    (hd1 : 1 ≤ d) (hdn : d < p ^ a) : RatModEq p ((d : ℚ) * ∑ k ∈ Finset.Icc 1 (p ^ a),
      (((2 * k).choose (k + d) : ℕ) : ℚ) / ((k : ℚ) * (4 : ℚ) ^ k)) (1 / 2 : ℚ) := by
  set n : ℕ := p ^ a; have hn_odd : n % 2 = 1 := Nat.odd_iff.mp hp_odd.pow
  have hn1 : 1 ≤ n := Nat.one_le_pow a p hp.pos
  have hrf := corollary_1_3_second (n := n) hd1 hdn; simp only [hn_odd, ite_true] at hrf
  have hlhs_rf : laurentToRatFunc (lhsGenPoly 2 n n d).toLaurent = lhsQb10 n d :=
    laurentToRatFunc_lhsGenPoly 2 n n hd1
  rw [← hlhs_rf, show (2 * rX ^ (-(d.choose 2 : ℤ))) = laurentToRatFunc (2 * lT (-(d.choose 2 : ℤ)))
    by simp only [map_mul, map_ofNat, laurentToRatFunc_T]] at hrf
  have hdvd_Z : (p : ℤ) ∣ Polynomial.eval (1 : ℤ) (lhsGenPoly 2 n n d) - 2 := by
    simpa only [map_mul, map_ofNat, evalOneLaurent_T, mul_one] using dvd_eval_poly_sub hp ha hrf
  have h4pow : (p : ℤ) ∣ 2 * (4 : ℤ) ^ (n - 1) - 2 := by
    rw [show 2 * (4 : ℤ) ^ (n - 1) - 2 = 2 * ((2 : ℤ) ^ (n - 1) + 1) * ((2 : ℤ) ^ (n - 1) - 1) by
      rw [show (4 : ℤ) ^ (n - 1) = ((2 : ℤ) ^ (n - 1)) ^ 2 by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num]; ring]
    exact dvd_mul_of_dvd_right (prime_dvd_two_pow_sub_one (a := a) hp hp_odd) _
  have hmod2 : RatModEq p (((4 ^ n : ℕ) : ℚ) * (1 / 2 : ℚ)) (2 : ℚ) := by
    have hd := ratModEq_of_int_dvd h4pow
    rwa [← show (((4 ^ n : ℕ) : ℚ) * (1 / 2 : ℚ)) = ((2 * (4 : ℤ) ^ (n - 1) : ℤ) : ℚ) by
      have h4n : (4 : ℚ) ^ n = 4 * (4 : ℚ) ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn1]
      push_cast; rw [h4n]; ring, show ((2 : ℤ) : ℚ) = (2 : ℚ) by norm_num] at hd
  have hcomb := ratModEq_trans (ratModEq_of_int_dvd hdvd_Z) (ratModEq_symm hmod2)
  have heval2 := eval_one_lhsGenPoly 2 (le_refl n) hd1
  norm_num only at heval2; rw [heval2] at hcomb
  exact ratModEq_div_nat (c := 4 ^ n) (pow_ne_zero n (by decide))
    (by rw [show 4 ^ n = 2 ^ (2 * n) by rw [pow_mul]; norm_num];
        exact coprime_two_pow_prime hp hp_odd) hcomb

/-- Counterexample to the `-1 / 2` congruence branch at `p = 3`, `a = 1`, `d = 1` (where
`3 ^ 1 ≡ 1 (mod 2)`): the sum evaluates to `29 / 64`, with `29 / 64 - (-1 / 2) = 61 / 64`,
which is not divisible by `3` in the numerator. -/
theorem corollary_1_4_second_paper_counterexample : ¬ RatModEq 3
    ((1 : ℚ) * ∑ k ∈ Finset.Icc (1 : ℕ) (3 ^ 1),
      (((2 * k).choose (k + 1) : ℕ) : ℚ) / ((k : ℚ) * (4 : ℚ) ^ k)) (-1 / 2 : ℚ) := fun h ↦ by
  have hval : (1 : ℚ) * ∑ k ∈ Finset.Icc (1 : ℕ) (3 ^ 1),
      (((2 * k).choose (k + 1) : ℕ) : ℚ) / ((k : ℚ) * (4 : ℚ) ^ k) = 29 / 64 := by
    rw [show Finset.Icc (1 : ℕ) (3 ^ 1) = ({1, 2, 3} : Finset ℕ) by decide]; norm_num [Nat.choose]
  rw [hval, ratModEq_iff, show ((29 / 64 : ℚ) - (-1 / 2 : ℚ)).num = 61 by norm_num] at h
  exact absurd h.2 (by decide)

end Papers.arxiv_2110_10361
