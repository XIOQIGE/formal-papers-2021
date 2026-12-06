module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enno Diekema, "The orthogonal Shmaliy
   polynomials are Hahn polynomials", arXiv:2106.15455 (v1), https://arxiv.org/abs/2106.15455.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_15455.HahnTransformations
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.NumberTheory.BernoulliPolynomials

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer

/-!
# Shmaliy Polynomials: Hankel Definition, Moments, and Hypergeometric Forms

This module formalizes the Hankel-determinant definition, moment properties, and ${}_3F_2(1)$
hypergeometric representations `(2.1)` and `(2.2)` of the discrete Shmaliy polynomials
$h_m(n, N)$ from Section 2 of Enno Diekema, *"The orthogonal Shmaliy polynomials are Hahn
polynomials"* (`arXiv:2106.15455v1`), together with the identification of `(2.2)` as a discrete
Hahn polynomial $Q_m(N - n - 1; 0, 1, N - 2)$. Discrete orthogonality and the three-term
recurrence relation are formalized in `Papers.«arxiv-2106.15455».HahnOrthogonality` and
`Papers.«arxiv-2106.15455».ShmaliyRecurrence`.

## Main declarations

* `Papers.«arxiv-2106.15455».shmaliyPowerSum`,
  `Papers.«arxiv-2106.15455».shmaliyPowerSum_eq_bernoulli`.
* `Papers.«arxiv-2106.15455».shmaliyHankel`,
  `Papers.«arxiv-2106.15455».shmaliyMinorFirstCol`,
  `Papers.«arxiv-2106.15455».shmaliyCoeff`, `Papers.«arxiv-2106.15455».shmaliyPoly`,
  `Papers.«arxiv-2106.15455».shmaliyPolynomial`,
  `Papers.«arxiv-2106.15455».shmaliyHankel_det_ne_zero`.
* `Papers.«arxiv-2106.15455».shmaliyPoly_sum_eq_one`,
  `Papers.«arxiv-2106.15455».shmaliyPoly_moment_eq_zero`,
  `Papers.«arxiv-2106.15455».shmaliyPoly_sum_sq_lt_top`,
  `Papers.«arxiv-2106.15455».shmaliyPoly_eq_of_moments`.
* `Papers.«arxiv-2106.15455».shmaliyHyper22`, `Papers.«arxiv-2106.15455».shmaliyHyper21`,
  `Papers.«arxiv-2106.15455».shmaliyHyper21_eq_shmaliyHyper22`,
  `Papers.«arxiv-2106.15455».shmaliyHyper22_eq_hahnPoly_neg`,
  `Papers.«arxiv-2106.15455».shmaliyHyper22_eq_hahnPoly`,
  `Papers.«arxiv-2106.15455».shmaliyHyper22_eq_hahnPoly_of_le`,
  `Papers.«arxiv-2106.15455».shmaliyHyper22_sum_eq_one`.

## Source correspondence

Source file: `Ufir.tex` (`arXiv:2106.15455v1`, Section 2):
* Unlabelled displays on lines 91–113: `shmaliyPoly`, `shmaliyCoeff`, `shmaliyMinorFirstCol`,
  `shmaliyHankel`, `shmaliyPowerSum`, `shmaliyPowerSum_eq_bernoulli`.
* Unlabelled displays on lines 117–119: `shmaliyPoly_sum_eq_one`, `shmaliyPoly_moment_eq_zero`,
  `shmaliyPoly_sum_sq_lt_top`.
* Equations `\label{2.1}` and `\label{2.2}` (lines 147–186): `shmaliyHyper21`,
  `shmaliyHyper22`, `shmaliyHyper21_eq_shmaliyHyper22`.
* Unlabelled displays on lines 197–209: `shmaliyHyper22_eq_hahnPoly_neg`,
  `shmaliyHyper22_eq_hahnPoly`.

## Formalization notes

* Line 118: prints $\sum_{n=0}^{N-1} x^q h_m(n, N) = 0$ for $1 \le q \le n$ instead of
  $\sum_{n=0}^{N-1} n^q h_m(n, N) = 0$ for $1 \le q \le m$ (`shmaliyPoly_moment_eq_zero`).
* Lines 201–209: due to the omitted $-1$ shift in `(9.5.1)`/`(A.1)`, the Hahn polynomial argument
  is printed as $Q_m(N - n; 0, 1, N - 2)$ instead of $Q_m(N - n - 1; 0, 1, N - 2)$, and line 209
  prints $\frac{(m+1)(N+m+1)}{N(N+1)}$ instead of $(-1)^m \frac{(m+1)(N-1-m)_m}{N(N+1)_m}$
  (`shmaliyHyper22_eq_hahnPoly`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2106_15455

open Finset Matrix Polynomial Hypergeometric
open scoped ENNReal Nat

section Helpers

private lemma ascPochhammer_eval_natCast_ne_zero {K : Type*} [Field K] [CharZero K]
    (m a : ℕ) (ha : 0 < a) :
    (ascPochhammer K m).eval (a : K) ≠ 0 := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_eval_succ_left]
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)) ?_
    simpa [Nat.cast_add] using ih (a + 1) (Nat.succ_pos a)

private lemma ascPochhammer_eval_neg_natCast_ne_zero_of_lt {K : Type*} [Field K] [CharZero K]
    (m a : ℕ) (hma : m ≤ a) :
    (ascPochhammer K m).eval (-(a : K)) ≠ 0 := by
  have h1 : -(a : K) = 1 - ((a + 1 - m : ℕ) : K) - (m : K) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]; push_cast; ring
  rw [h1, ascPochhammer_eval_one_sub_sub_nat]
  exact mul_ne_zero (pow_ne_zero m (by norm_num))
    (ascPochhammer_eval_natCast_ne_zero m (a + 1 - m) (by omega))

private lemma ascPochhammer_eval_two_eq_factorial {K : Type*} [Field K] (k : ℕ) :
    (ascPochhammer K k).eval (2 : K) = ((k + 1).factorial : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_eval_add k 1 (2 : K), ih, ascPochhammer_one, eval_X,
      Nat.factorial_succ (k + 1), Nat.factorial_succ k, Nat.cast_mul, Nat.cast_mul]
    push_cast
    ring

private lemma ascPochhammer_eval_one_eq_factorial {K : Type*} [Field K] (k : ℕ) :
    (ascPochhammer K k).eval (1 : K) = (k.factorial : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_eval_add k 1 (1 : K), ih, ascPochhammer_one, eval_X,
      Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

private lemma neg_one_pow_sq {R : Type*} [CommRing R] (k : ℕ) : ((-1 : R) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

end Helpers

section PowerSums

/-- The power sum $c_k(N) = \sum_{i=0}^{N-1} i^k$ (`Ufir.tex`, line 109). -/
def shmaliyPowerSum {K : Type*} [Semiring K] (k N : ℕ) : K :=
  ∑ i ∈ range N, (i : K) ^ k

/-- Definitional expansion of `shmaliyPowerSum`. -/
theorem shmaliyPowerSum_def {K : Type*} [Semiring K] (k N : ℕ) :
    shmaliyPowerSum (K := K) k N = ∑ i ∈ range N, (i : K) ^ k := rfl

/-- Over `ℚ`, $c_k(N) = \frac{1}{k + 1}(B_{k + 1}(N) - B_{k + 1}(0))$ (`Ufir.tex`, line 109). -/
theorem shmaliyPowerSum_rat_eq_bernoulli (k N : ℕ) :
    shmaliyPowerSum (K := ℚ) k N =
      ((Polynomial.bernoulli (k + 1)).eval (N : ℚ) -
        (Polynomial.bernoulli (k + 1)).eval 0) / (k + 1 : ℚ) := by
  have hk1 : (k + 1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have h := Polynomial.sum_range_pow_eq_bernoulli_sub N k
  rw [← Polynomial.bernoulli_eval_zero (k + 1)] at h
  rw [eq_div_iff hk1, mul_comm]
  simpa [shmaliyPowerSum_def] using h

/-- Over any characteristic-zero field `K`,
$c_k(N) = \frac{1}{k + 1}(B_{k + 1}(N) - B_{k + 1}(0))$ (`Ufir.tex`, line 109). -/
theorem shmaliyPowerSum_eq_bernoulli {K : Type*} [Field K] [CharZero K] (k N : ℕ) :
    shmaliyPowerSum (K := K) k N =
      (Polynomial.aeval (N : K) (Polynomial.bernoulli (k + 1)) -
        Polynomial.aeval (0 : K) (Polynomial.bernoulli (k + 1))) / (k + 1 : K) := by
  have hcast : shmaliyPowerSum (K := K) k N = algebraMap ℚ K (shmaliyPowerSum (K := ℚ) k N) := by
    simp [shmaliyPowerSum_def]
  have hmap : ∀ q : ℚ, algebraMap ℚ K ((Polynomial.bernoulli (k + 1)).eval q) =
      Polynomial.aeval (algebraMap ℚ K q) (Polynomial.bernoulli (k + 1)) := by
    intro q
    rw [Polynomial.aeval_def]
    exact Polynomial.hom_eval₂ (Polynomial.bernoulli (k + 1)) (RingHom.id ℚ) (algebraMap ℚ K) q
  rw [hcast, shmaliyPowerSum_rat_eq_bernoulli, map_div₀, map_sub, map_add, map_natCast, map_one,
    hmap, hmap]
  simp

end PowerSums

section HankelDefinition

/-- The $(m + 1) \times (m + 1)$ Hankel matrix $H_m(N)_{i, j} = c_{i + j}(N)$
(`Ufir.tex`, lines 99–105). -/
def shmaliyHankel {K : Type*} [Semiring K] (m N : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  Matrix.of fun i j ↦ shmaliyPowerSum (i.1 + j.1) N

/-- Definitional expansion of `shmaliyHankel`. -/
theorem shmaliyHankel_def {K : Type*} [Semiring K] (m N : ℕ) (i j : Fin (m + 1)) :
    shmaliyHankel (K := K) m N i j = shmaliyPowerSum (i.1 + j.1) N := rfl

/-- The Hankel matrix $H_m(N)$ is symmetric. -/
theorem shmaliyHankel_transpose {K : Type*} [Semiring K] (m N : ℕ) :
    (shmaliyHankel (K := K) m N)ᵀ = shmaliyHankel (K := K) m N := by
  ext i j
  simp [shmaliyHankel_def, Nat.add_comm]

/-- The first-column minor $M^{(m)}_{(i + 1), 1}(N)$ of $H_m(N)$ (`Ufir.tex`, line 95). -/
noncomputable def shmaliyMinorFirstCol {K : Type*} [CommRing K] (m i N : ℕ) (hi : i < m + 1) : K :=
  ((shmaliyHankel (K := K) m N).submatrix (Fin.succAbove ⟨i, hi⟩) Fin.succ).det

/-- Definitional expansion of `shmaliyMinorFirstCol`. -/
theorem shmaliyMinorFirstCol_def {K : Type*} [CommRing K] (m i N : ℕ) (hi : i < m + 1) :
    shmaliyMinorFirstCol (K := K) m i N hi =
      ((shmaliyHankel (K := K) m N).submatrix (Fin.succAbove ⟨i, hi⟩) Fin.succ).det := rfl

/-- The polynomial coefficient $a_{i, m}(N) = (-1)^i \frac{M^{(m)}_{(i + 1), 1}(N)}{|H_m(N)|}$
(`Ufir.tex`, line 95). -/
noncomputable def shmaliyCoeff {K : Type*} [Field K] (i m N : ℕ) (hi : i < m + 1) : K :=
  (-1 : K) ^ i * (shmaliyMinorFirstCol (K := K) m i N hi / (shmaliyHankel (K := K) m N).det)

/-- Definitional expansion of `shmaliyCoeff`. -/
theorem shmaliyCoeff_def {K : Type*} [Field K] (i m N : ℕ) (hi : i < m + 1) :
    shmaliyCoeff (K := K) i m N hi =
      (-1 : K) ^ i * (shmaliyMinorFirstCol (K := K) m i N hi / (shmaliyHankel (K := K) m N).det) :=
  rfl

/-- The discrete Shmaliy polynomial $h_m(n, N) = \sum_{i=0}^m a_{i, m}(N)\,n^i$
(`Ufir.tex`, lines 91, 113). -/
noncomputable def shmaliyPoly {K : Type*} [Field K] (m : ℕ) (n : K) (N : ℕ) : K :=
  ∑ i : Fin (m + 1), shmaliyCoeff (K := K) i.1 m N i.2 * n ^ i.1

/-- Definitional expansion of `shmaliyPoly`. -/
theorem shmaliyPoly_def {K : Type*} [Field K] (m : ℕ) (n : K) (N : ℕ) :
    shmaliyPoly (K := K) m n N =
      ∑ i : Fin (m + 1), shmaliyCoeff (K := K) i.1 m N i.2 * n ^ i.1 := rfl

/-- The bundled univariate Shmaliy polynomial $h_m(X, N) \in K[X]$. -/
noncomputable def shmaliyPolynomial {K : Type*} [Field K] (m N : ℕ) : Polynomial K :=
  ∑ i : Fin (m + 1), Polynomial.C (shmaliyCoeff (K := K) i.1 m N i.2) * Polynomial.X ^ i.1

/-- Evaluating `shmaliyPolynomial m N` at `x` yields `shmaliyPoly m x N`. -/
@[simp]
theorem shmaliyPolynomial_eval {K : Type*} [Field K] (m N : ℕ) (x : K) :
    (shmaliyPolynomial (K := K) m N).eval x = shmaliyPoly (K := K) m x N := by
  rw [shmaliyPolynomial, shmaliyPoly_def, eval_finsetSum]
  simp

/-- The `natDegree` of `shmaliyPolynomial m N` is at most `m`. -/
theorem shmaliyPolynomial_natDegree_le {K : Type*} [Field K] (m N : ℕ) :
    (shmaliyPolynomial (K := K) m N).natDegree ≤ m := by
  rw [shmaliyPolynomial]
  refine (natDegree_sum_le (univ : Finset (Fin (m + 1))) _).trans (Finset.sup_le fun i _ ↦ ?_)
  exact (natDegree_C_mul_X_pow_le (shmaliyCoeff (K := K) i.1 m N i.2) i.1).trans
    (Nat.lt_succ_iff.mp i.2)

end HankelDefinition

section HankelNonsingular

/-- Quadratic form identity for the Hankel matrix $H_m(N)$:
$v^{\mathsf{T}} H_m(N) v = \sum_{n=0}^{N-1} \left(\sum_{i=0}^m v_i n^i\right)^2$. -/
theorem shmaliyHankel_quadForm_eq {K : Type*} [CommSemiring K] (m N : ℕ) (v : Fin (m + 1) → K) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), v i * v j * shmaliyHankel (K := K) m N i j) =
      ∑ n ∈ range N, (∑ i : Fin (m + 1), v i * (n : K) ^ i.1) ^ 2 := by
  simp only [shmaliyHankel_def, shmaliyPowerSum_def, mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := univ) (t := range N)]
  refine Finset.sum_congr (M := K) rfl fun n _ ↦ ?_
  symm
  simp only [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr (M := K) rfl fun i _ ↦ Finset.sum_congr (M := K) rfl fun j _ ↦ ?_
  rw [pow_add]
  ring

/-- Over `ℝ`, the quadratic form of $H_m(N)$ is strictly positive for all nonzero vectors whenever
$m + 1 \le N$. -/
theorem shmaliyHankel_quadForm_pos (m N : ℕ) (hmN : m + 1 ≤ N)
    {v : Fin (m + 1) → ℝ} (hv : v ≠ 0) :
    0 < ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), v i * v j * shmaliyHankel (K := ℝ) m N i j := by
  rw [shmaliyHankel_quadForm_eq]
  by_contra hle
  push Not at hle
  have hzero : ∀ n ∈ range N, (∑ i : Fin (m + 1), v i * (n : ℝ) ^ i.1) ^ 2 = 0 := by
    have hsum0 : (∑ n ∈ range N, (∑ i : Fin (m + 1), v i * (n : ℝ) ^ i.1) ^ 2) = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0
  let p : ℝ[X] := ∑ i : Fin (m + 1), Polynomial.C (v i) * Polynomial.X ^ i.1
  have hp_ne : p ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    intro hp0
    have hcoeff : p.coeff i₀.1 = 0 := by rw [hp0, coeff_zero]
    simp only [p, finsetSum_coeff, coeff_C_mul, coeff_X_pow] at hcoeff
    have hsingle : (∑ i : Fin (m + 1), v i * if i₀.1 = i.1 then (1 : ℝ) else 0) = v i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne
        have : i₀.1 ≠ i.1 := fun h ↦ hne (Fin.ext h.symm)
        simp [this]
      · intro hmem; exact absurd (mem_univ i₀) hmem
    rw [hsingle] at hcoeff
    exact hi₀ hcoeff
  have hp_deg : p.natDegree ≤ m := by
    refine (natDegree_sum_le (univ : Finset (Fin (m + 1))) _).trans (Finset.sup_le fun i _ ↦ ?_)
    exact (natDegree_C_mul_X_pow_le (v i) i.1).trans (Nat.lt_succ_iff.mp i.2)
  have hroots : ∀ n ∈ range N, (n : ℝ) ∈ p.roots := by
    intro n hn
    rw [mem_roots hp_ne, IsRoot]
    have heval : p.eval (n : ℝ) = ∑ i : Fin (m + 1), v i * (n : ℝ) ^ i.1 := by
      simp [p, eval_finsetSum]
    rw [heval]
    exact sq_eq_zero_iff.mp (hzero n hn)
  have hcard : N ≤ Multiset.card p.roots := by
    have hsub : (range N).image (Nat.cast : ℕ → ℝ) ⊆ p.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
      exact Multiset.mem_toFinset.mpr (hroots n hn)
    calc N = (range N).card := (card_range N).symm
      _ = ((range N).image (Nat.cast : ℕ → ℝ)).card :=
          (Finset.card_image_of_injective _ Nat.cast_injective).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le p.roots
  exact absurd (hcard.trans ((Polynomial.card_roots' p).trans hp_deg)) (by omega)

/-- Over `ℝ`, the Hankel matrix $H_m(N)$ is nonsingular whenever $m + 1 \le N$. -/
theorem shmaliyHankel_det_ne_zero (m N : ℕ) (hmN : m + 1 ≤ N) :
    (shmaliyHankel (K := ℝ) m N).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hmul⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
  have hq : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      v i * v j * shmaliyHankel (K := ℝ) m N i j) = 0 := by
    have h1 : (∑ i : Fin (m + 1), v i * (shmaliyHankel (K := ℝ) m N *ᵥ v) i) = 0 := by
      simp [hmul]
    simpa only [Matrix.mulVec, dotProduct, mul_sum, mul_left_comm, mul_comm, mul_assoc] using h1
  exact (ne_of_gt (shmaliyHankel_quadForm_pos m N hmN hv)) hq

end HankelNonsingular

section Moments

/-- Moment evaluation of `shmaliyPoly` as a ratio of Hankel determinants. -/
theorem shmaliyPoly_moment_eq_det_div {K : Type*} [Field K] (m N : ℕ)
    (hdet : (shmaliyHankel (K := K) m N).det ≠ 0) (q : Fin (m + 1)) :
    (∑ n ∈ range N, (n : K) ^ q.1 * shmaliyPoly (K := K) m (n : K) N) =
      ((shmaliyHankel (K := K) m N).updateCol 0
        (fun i ↦ shmaliyHankel (K := K) m N i q)).det /
        (shmaliyHankel (K := K) m N).det := by
  have hsum : (∑ n ∈ range N, (n : K) ^ q.1 * shmaliyPoly (K := K) m (n : K) N) =
      ∑ i : Fin (m + 1), shmaliyCoeff (K := K) i.1 m N i.2 *
        shmaliyHankel (K := K) m N i q := by
    simp only [shmaliyPoly_def, mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [shmaliyHankel_def, shmaliyPowerSum_def, mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [pow_add]
    ring
  rw [hsum]
  let Mq : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    (shmaliyHankel (K := K) m N).updateCol 0 (fun i ↦ shmaliyHankel (K := K) m N i q)
  have hMq_det : Mq.det = ∑ i : Fin (m + 1), (-1 : K) ^ i.1 *
      shmaliyHankel (K := K) m N i q * shmaliyMinorFirstCol (K := K) m i.1 N i.2 := by
    rw [Matrix.det_succ_column_zero]
    refine sum_congr rfl fun i _ ↦ ?_
    have hsub : Mq.submatrix i.succAbove Fin.succ =
        (shmaliyHankel (K := K) m N).submatrix i.succAbove Fin.succ := by
      ext r c
      simp [Mq, Fin.succ_ne_zero]
    simp [Mq, shmaliyMinorFirstCol_def, hsub]
  rw [hMq_det, Finset.sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [shmaliyCoeff_def]
  field_simp [hdet]

/-- Unbiasedness of the Shmaliy polynomials (`Ufir.tex`, line 117):
$\sum_{n=0}^{N-1} h_m(n, N) = 1$ whenever $|H_m(N)| \ne 0$. -/
theorem shmaliyPoly_sum_eq_one {K : Type*} [Field K] (m N : ℕ)
    (hdet : (shmaliyHankel (K := K) m N).det ≠ 0) :
    (∑ n ∈ range N, shmaliyPoly (K := K) m (n : K) N) = 1 := by
  have h := shmaliyPoly_moment_eq_det_div m N hdet 0
  have hcol : (shmaliyHankel (K := K) m N).updateCol 0
      (fun i ↦ shmaliyHankel (K := K) m N i 0) = shmaliyHankel (K := K) m N := by
    ext i j
    by_cases hj : j = 0 <;> simp [hj]
  rw [hcol, div_self hdet] at h
  simpa using h

/-- Moment-vanishing property of the Shmaliy polynomials (`Ufir.tex`, line 118, corrected):
$\sum_{n=0}^{N-1} n^q h_m(n, N) = 0$ for $1 \le q \le m$ whenever $|H_m(N)| \ne 0$. -/
theorem shmaliyPoly_moment_eq_zero {K : Type*} [Field K] (m N q : ℕ)
    (hdet : (shmaliyHankel (K := K) m N).det ≠ 0) (hq1 : 1 ≤ q) (hqm : q ≤ m) :
    (∑ n ∈ range N, (n : K) ^ q * shmaliyPoly (K := K) m (n : K) N) = 0 := by
  let qFin : Fin (m + 1) := ⟨q, Nat.lt_succ_of_le hqm⟩
  have h := shmaliyPoly_moment_eq_det_div m N hdet qFin
  have h0ne : (0 : Fin (m + 1)) ≠ qFin := by
    intro heq
    have : 0 = q := congrArg Fin.val heq
    omega
  have hcol_eq : ∀ k : Fin (m + 1),
      ((shmaliyHankel (K := K) m N).updateCol 0
        (fun i ↦ shmaliyHankel (K := K) m N i qFin)) k 0 =
      ((shmaliyHankel (K := K) m N).updateCol 0
        (fun i ↦ shmaliyHankel (K := K) m N i qFin)) k qFin := by
    intro k
    simp [h0ne.symm]
  rw [Matrix.det_zero_of_column_eq h0ne hcol_eq, zero_div] at h
  exact h

/-- Finite $L^2$ norm bound on $[0, N - 1]$ (`Ufir.tex`, line 119):
$\sum_{n=0}^{N-1} h_m^2(n, N) < \infty$. -/
theorem shmaliyPoly_sum_sq_lt_top (m N : ℕ) :
    (∑ n ∈ range N, ENNReal.ofReal ((shmaliyPoly (K := ℝ) m (n : ℝ) N) ^ 2)) < ⊤ := by
  simp

/-- Uniqueness of a polynomial of degree $\le m$ satisfying the unbiasedness and moment-vanishing
equations when $|H_m(N)| \ne 0$. -/
theorem shmaliyPoly_eq_of_moments {K : Type*} [Field K] (m N : ℕ)
    (hdet : (shmaliyHankel (K := K) m N).det ≠ 0) (P : K[X]) (hdeg : P.natDegree ≤ m)
    (hsum1 : (∑ n ∈ range N, P.eval (n : K)) = 1)
    (hmom : ∀ q : ℕ, 1 ≤ q → q ≤ m → (∑ n ∈ range N, (n : K) ^ q * P.eval (n : K)) = 0)
    (x : K) :
    P.eval x = shmaliyPoly (K := K) m x N := by
  let c : Fin (m + 1) → K := fun i ↦ P.coeff i.1
  let a : Fin (m + 1) → K := fun i ↦ shmaliyCoeff (K := K) i.1 m N i.2
  have hP_eq : ∀ y : K, P.eval y = ∑ i : Fin (m + 1), c i * y ^ i.1 := by
    intro y
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
      ← Fin.sum_univ_eq_sum_range (fun i ↦ P.coeff i * y ^ i)]
  have hmul_eq : shmaliyHankel (K := K) m N *ᵥ (c - a) = 0 := by
    ext q
    have hvec : ∀ w : Fin (m + 1) → K,
        (shmaliyHankel (K := K) m N *ᵥ w) q =
          ∑ n ∈ range N, (n : K) ^ q.1 * ∑ i : Fin (m + 1), w i * (n : K) ^ i.1 := by
      intro w
      simp only [Matrix.mulVec, dotProduct, shmaliyHankel_def, shmaliyPowerSum_def, sum_mul]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun n _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [pow_add]
      ring
    simp only [Pi.zero_apply, Pi.sub_apply, hvec]
    have hc_q : (∑ n ∈ range N, (n : K) ^ q.1 * ∑ i : Fin (m + 1), c i * (n : K) ^ i.1) =
        if q.1 = 0 then 1 else 0 := by
      have hP_n : ∀ n : ℕ, (∑ i : Fin (m + 1), c i * (n : K) ^ i.1) = P.eval (n : K) :=
        fun n ↦ (hP_eq (n : K)).symm
      simp_rw [hP_n]
      by_cases hq0 : q.1 = 0
      · simp [hq0, hsum1]
      · simp [hq0, hmom q.1 (Nat.one_le_iff_ne_zero.mpr hq0) (Nat.lt_succ_iff.mp q.2)]
    have ha_q : (∑ n ∈ range N, (n : K) ^ q.1 * ∑ i : Fin (m + 1), a i * (n : K) ^ i.1) =
        if q.1 = 0 then 1 else 0 := by
      have ha_n : ∀ n : ℕ,
          (∑ i : Fin (m + 1), a i * (n : K) ^ i.1) = shmaliyPoly (K := K) m (n : K) N :=
        fun n ↦ (shmaliyPoly_def m (n : K) N).symm
      simp_rw [ha_n]
      by_cases hq0 : q.1 = 0
      · simp [hq0, shmaliyPoly_sum_eq_one m N hdet]
      · simp [hq0, shmaliyPoly_moment_eq_zero m N q.1 hdet
          (Nat.one_le_iff_ne_zero.mpr hq0) (Nat.lt_succ_iff.mp q.2)]
    have hsplit : (∑ n ∈ range N, (n : K) ^ q.1 * ∑ i : Fin (m + 1), (c i - a i) * (n : K) ^ i.1) =
        (∑ n ∈ range N, (n : K) ^ q.1 * ∑ i : Fin (m + 1), c i * (n : K) ^ i.1) -
        (∑ n ∈ range N, (n : K) ^ q.1 * ∑ i : Fin (m + 1), a i * (n : K) ^ i.1) := by
      rw [← sum_sub_distrib]
      refine Finset.sum_congr (M := K) rfl fun n _ ↦ ?_
      rw [← mul_sub, ← sum_sub_distrib]
      congr 1
      refine Finset.sum_congr (M := K) rfl fun i _ ↦ ?_
      ring
    rw [hsplit, hc_q, ha_q, sub_self]
  have hca : c = a := by
    by_contra hne
    have hdiff : c - a ≠ 0 := sub_ne_zero.mpr hne
    exact hdet ((Matrix.exists_mulVec_eq_zero_iff).mp ⟨c - a, hdiff, hmul_eq⟩)
  rw [hP_eq x, shmaliyPoly_def]
  refine Finset.sum_congr (M := K) rfl fun i _ ↦ ?_
  have hci : P.coeff i.1 = shmaliyCoeff (K := K) i.1 m N i.2 := congrFun hca i
  dsimp only [c, a]
  rw [hci]

end Moments

section HypergeometricForms

/-- The ${}_3F_2(1)$ representation `(2.2)` of the Shmaliy polynomial (`Ufir.tex`, line 154):
$h_m(n, N) = \frac{(m + 1)^2}{N} {}_3F_2(-m, n + 1, m + 2; 2, N + 1; 1)$. -/
noncomputable def shmaliyHyper22 {K : Type*} [Field K] (m : ℕ) (n N : K) : K :=
  ((m + 1 : K) ^ 2 / N) * terminating3F2One m (n + 1) (m + 2) 2 (N + 1)

/-- Definitional expansion of `shmaliyHyper22`. -/
theorem shmaliyHyper22_def {K : Type*} [Field K] (m : ℕ) (n N : K) :
    shmaliyHyper22 m n N =
      ((m + 1 : K) ^ 2 / N) * terminating3F2One m (n + 1) (m + 2) 2 (N + 1) := rfl

/-- The ${}_3F_2(1)$ representation `(2.1)` of the Shmaliy polynomial (`Ufir.tex`, lines 148–149):
$h_m(n, N) = (-1)^m \frac{(m + 1)(n - m)_m(N - n)_m}{m!\,(N)_{m + 1}}
{}_3F_2(-m, n + 1, 1 - N + n; n - m, 1 - N - m + n; 1)$. -/
noncomputable def shmaliyHyper21 {K : Type*} [Field K] (m : ℕ) (n N : K) : K :=
  (-1 : K) ^ m *
    (((m + 1 : K) * (ascPochhammer K m).eval (n - m) * (ascPochhammer K m).eval (N - n)) /
      ((m.factorial : K) * (ascPochhammer K (m + 1)).eval N)) *
    terminating3F2One m (n + 1) (1 - N + n) (n - m) (1 - N - m + n)

/-- Definitional expansion of `shmaliyHyper21`. -/
theorem shmaliyHyper21_def {K : Type*} [Field K] (m : ℕ) (n N : K) :
    shmaliyHyper21 m n N =
      (-1 : K) ^ m *
        (((m + 1 : K) * (ascPochhammer K m).eval (n - m) * (ascPochhammer K m).eval (N - n)) /
          ((m.factorial : K) * (ascPochhammer K (m + 1)).eval N)) *
        terminating3F2One m (n + 1) (1 - N + n) (n - m) (1 - N - m + n) := rfl

/-- Equivalence of the two hypergeometric forms `(2.1)` and `(2.2)` via Thomae's transformation
`(A.1)` (`Ufir.tex`, lines 158–186). -/
theorem shmaliyHyper21_eq_shmaliyHyper22 {K : Type*} [Field K] [CharZero K]
    (m : ℕ) (n N : K) (hN : N ≠ 0)
    (hnm : (ascPochhammer K m).eval (n - m) ≠ 0)
    (hNn : (ascPochhammer K m).eval (N - n) ≠ 0)
    (hN1 : (ascPochhammer K m).eval (N + 1) ≠ 0) :
    shmaliyHyper21 m n N = shmaliyHyper22 m n N := by
  have h2 : (ascPochhammer K m).eval (2 : K) ≠ 0 := by
    simpa using ascPochhammer_eval_natCast_ne_zero (K := K) m 2 (by decide)
  have h1Nmn : (ascPochhammer K m).eval (1 - N - m + n) ≠ 0 := by
    have hrefl := ascPochhammer_eval_one_sub_sub_nat (R := K) m (N - n)
    rw [show 1 - (N - n) - (m : K) = 1 - N - m + n by ring] at hrefl
    rw [hrefl]
    exact mul_ne_zero (pow_ne_zero m (by norm_num)) hNn
  have hthomae := thomae_A1 m (n + 1) (1 - N + n) (n - m) (1 - N - m + n) hnm h1Nmn
    (by simpa only [show (n + 1) - (n - m) - (m : K) + 1 = 2 by ring] using h2)
    (by simpa only [show (n + 1) - (1 - N - m + n) - (m : K) + 1 = N + 1 by ring] using hN1)
  have hp1 : (n - m) - (n + 1) = -1 - (m : K) := by ring
  have hp2 : (1 - N - m + n) - (n + 1) = -N - (m : K) := by ring
  have hp3 : (n + 1) + (1 - N + n) - (n - m) - (1 - N - m + n) - (m : K) + 1 = m + 2 := by ring
  have hp4 : (n + 1) - (n - m) - (m : K) + 1 = 2 := by ring
  have hp5 : (n + 1) - (1 - N - m + n) - (m : K) + 1 = N + 1 := by ring
  rw [hp1, hp2, hp3, hp4, hp5] at hthomae
  rw [shmaliyHyper21_def, hthomae, shmaliyHyper22_def]
  have hm1_poch : (ascPochhammer K m).eval (-1 - (m : K)) =
      (-1 : K) ^ m * ((m + 1 : K) * (m.factorial : K)) := by
    have h := ascPochhammer_eval_one_sub_sub_nat (R := K) m (2 : K)
    rw [show 1 - (2 : K) - (m : K) = -1 - (m : K) by ring,
      ascPochhammer_eval_two_eq_factorial, Nat.factorial_succ, Nat.cast_mul] at h
    push_cast at h
    exact h
  have hN_poch : (ascPochhammer K m).eval (-N - (m : K)) =
      (-1 : K) ^ m * (ascPochhammer K m).eval (N + 1) := by
    have h := ascPochhammer_eval_one_sub_sub_nat (R := K) m (N + 1)
    rw [show 1 - (N + 1) - (m : K) = -N - (m : K) by ring] at h
    exact h
  have h1N_poch : (ascPochhammer K m).eval (1 - N - m + n) =
      (-1 : K) ^ m * (ascPochhammer K m).eval (N - n) := by
    have h := ascPochhammer_eval_one_sub_sub_nat (R := K) m (N - n)
    rw [show 1 - (N - n) - (m : K) = 1 - N - m + n by ring] at h
    exact h
  have hN_succ : (ascPochhammer K (m + 1)).eval N = N * (ascPochhammer K m).eval (N + 1) :=
    ascPochhammer_eval_succ_left m N
  have hmf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hneg1 : (-1 : K) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  rw [hm1_poch, hN_poch, h1N_poch, hN_succ, ← mul_assoc]
  refine congrArg (· * terminating3F2One m (n + 1) (m + 2) 2 (N + 1)) ?_
  have h1 : (-1 : K) ^ m *
      (((m + 1 : K) * (ascPochhammer K m).eval (n - m) * (ascPochhammer K m).eval (N - n)) /
        ((m.factorial : K) * (N * (ascPochhammer K m).eval (N + 1)))) *
      ((((-1 : K) ^ m * ((m + 1 : K) * (m.factorial : K))) *
          ((-1 : K) ^ m * (ascPochhammer K m).eval (N + 1))) /
        ((ascPochhammer K m).eval (n - m) *
          ((-1 : K) ^ m * (ascPochhammer K m).eval (N - n)))) =
      ((((-1 : K) ^ m) ^ 2) * (-1 : K) ^ m * (m + 1 : K) ^ 2 * (m.factorial : K) *
        (ascPochhammer K m).eval (n - m) * (ascPochhammer K m).eval (N - n) *
        (ascPochhammer K m).eval (N + 1)) /
      ((-1 : K) ^ m * N * (m.factorial : K) * (ascPochhammer K m).eval (n - m) *
        (ascPochhammer K m).eval (N - n) * (ascPochhammer K m).eval (N + 1)) := by ring
  rw [h1, neg_one_pow_sq, one_mul]
  field_simp [hN, hnm, hNn, hN1, hmf, hneg1]

/-- Identification of `(2.2)` as a Hahn polynomial with negative parameters
(`Ufir.tex`, line 197):
$h_m(n, N) = \frac{(m + 1)^2}{N} Q_m(-1 - n; 1, 0, -1 - N)$. -/
theorem shmaliyHyper22_eq_hahnPoly_neg {K : Type*} [Field K] (m : ℕ) (n N : K) :
    shmaliyHyper22 m n N =
      ((m + 1 : K) ^ 2 / N) * hahnPoly m (-1 - n) 1 0 (-1 - N) := by
  rw [shmaliyHyper22_def, hahnPoly_def, terminating3F2One_swap_upper]
  congr 2 <;> ring

/-- Identification of `(2.2)` with the discrete Hahn polynomial $Q_m(N - n - 1; 0, 1, N - 2)$ via
`hahn_transform_4` (`Ufir.tex`, lines 205 & 209, with the corrected argument $N - n - 1$ and
prefactor $(-1)^m \frac{(m + 1)(N - 1 - m)_m}{N (N + 1)_m}$). -/
theorem shmaliyHyper22_eq_hahnPoly {K : Type*} [Field K] [CharZero K]
    (m : ℕ) (n N : K)
    (hN2 : (ascPochhammer K m).eval (2 - N) ≠ 0)
    (hN1 : (ascPochhammer K m).eval (N + 1) ≠ 0) :
    shmaliyHyper22 m n N =
      (-1 : K) ^ m *
        (((m + 1 : K) * (ascPochhammer K m).eval (N - 1 - m)) /
          (N * (ascPochhammer K m).eval (N + 1))) *
        hahnPoly m (N - n - 1) 0 1 (N - 2) := by
  have h2 : (ascPochhammer K m).eval (2 : K) ≠ 0 := by
    simpa using ascPochhammer_eval_natCast_ne_zero (K := K) m 2 (by decide)
  have h1 : (ascPochhammer K m).eval (1 : K) ≠ 0 := by
    simpa using ascPochhammer_eval_natCast_ne_zero (K := K) m 1 (by decide)
  rw [shmaliyHyper22_eq_hahnPoly_neg,
    hahn_transform_4 m (-1 - n) 1 0 (-1 - N)
      (by simpa only [show (1 : K) + 1 = 2 by ring] using h2)
      (by simpa only [show -(-1 - N) = N + 1 by ring] using hN1)
      (by simpa only [show (0 : K) + 1 = 1 by ring] using h1)
      (by simpa only [show (-1 - N) + 1 + 0 + 2 = 2 - N by ring] using hN2)]
  have hm_poch : (ascPochhammer K m).eval (-(m : K) - 0) =
      (-1 : K) ^ m * (m.factorial : K) := by
    rw [sub_zero, ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_self]
  have h2_poch : (ascPochhammer K m).eval ((1 : K) + 1) = (m + 1 : K) * (m.factorial : K) := by
    rw [one_add_one_eq_two, ascPochhammer_eval_two_eq_factorial, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring
  have hmf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hm1 : (m + 1 : K) ≠ 0 := Nat.cast_add_one_ne_zero m
  have hp1 : -(-1 - N) - (m : K) - 1 - 0 - 1 = N - 1 - m := by ring
  have hp2 : -(-1 - N) = N + 1 := by ring
  have hp3 : (-1 - n) - (-1 - N) - 0 - 1 = N - n - 1 := by ring
  have hp4 : N + 1 - 1 - 0 - 2 = N - 2 := by ring
  rw [hp1, hp2, hp3, hp4, hm_poch, h2_poch, ← mul_assoc]
  refine congrArg (· * hahnPoly m (N - n - 1) 0 1 (N - 2)) ?_
  field_simp [hN1, hmf, hm1]

/-- Natural-number parameter specialization of `shmaliyHyper22_eq_hahnPoly` for $m + 2 \le N$. -/
theorem shmaliyHyper22_eq_hahnPoly_of_le {K : Type*} [Field K] [CharZero K]
    (m N : ℕ) (hmN : m + 2 ≤ N) (n : K) :
    shmaliyHyper22 m n (N : K) =
      (-1 : K) ^ m *
        (((m + 1 : K) * (ascPochhammer K m).eval ((N : K) - 1 - m)) /
          ((N : K) * (ascPochhammer K m).eval ((N : K) + 1))) *
        hahnPoly m ((N : K) - n - 1) 0 1 ((N : K) - 2) := by
  have hN2 : (ascPochhammer K m).eval (2 - (N : K)) ≠ 0 := by
    have h1 : 2 - (N : K) = -((N - 2 : ℕ) : K) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h1]
    exact ascPochhammer_eval_neg_natCast_ne_zero_of_lt m (N - 2) (by omega)
  have hN1 : (ascPochhammer K m).eval ((N : K) + 1) ≠ 0 := by
    simpa [Nat.cast_add] using ascPochhammer_eval_natCast_ne_zero (K := K) m (N + 1) (by omega)
  exact shmaliyHyper22_eq_hahnPoly m n (N : K) hN2 hN1

private lemma sum_range_ascPochhammer_natCast_add_one {K : Type*} [Field K] [CharZero K]
    (k N : ℕ) :
    (∑ n ∈ range N, (ascPochhammer K k).eval ((n : K) + 1)) =
      (N : K) * (ascPochhammer K k).eval ((N : K) + 1) / (k + 1 : K) := by
  have hk1 : (k + 1 : K) ≠ 0 := Nat.cast_add_one_ne_zero k
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, eq_div_iff hk1, add_mul, div_mul_cancel₀ _ hk1]
    push_cast
    have h1 : ((N : K) + 1) * (ascPochhammer K k).eval ((N : K) + 1 + 1) =
        (ascPochhammer K (k + 1)).eval ((N : K) + 1) := by
      rw [← ascPochhammer_eval_succ_left k ((N : K) + 1)]
    have h2 : (ascPochhammer K (k + 1)).eval ((N : K) + 1) =
        (ascPochhammer K k).eval ((N : K) + 1) * ((N : K) + 1 + (k : K)) := by
      simpa using ascPochhammer_eval_add k 1 ((N : K) + 1)
    rw [h1, h2]
    ring

/-- Unbiasedness of the hypergeometric form `(2.2)`:
$\sum_{n=0}^{N-1} h_m(n, N) = 1$ whenever $N \ne 0$ and $(N + 1)_m \ne 0$. -/
theorem shmaliyHyper22_sum_eq_one {K : Type*} [Field K] [CharZero K]
    (m N : ℕ) (hN : (N : K) ≠ 0) (hN1 : (ascPochhammer K m).eval ((N : K) + 1) ≠ 0) :
    (∑ n ∈ range N, shmaliyHyper22 (K := K) m (n : K) (N : K)) = 1 := by
  simp only [shmaliyHyper22_def, terminating3F2One_eq_sum, mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ k ∈ range (m + 1),
      (∑ n ∈ range N, ((m + 1 : K) ^ 2 / (N : K)) *
        (((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval ((n : K) + 1) *
          (ascPochhammer K k).eval ((m : K) + 2)) /
        ((k.factorial : K) * (ascPochhammer K k).eval (2 : K) *
          (ascPochhammer K k).eval ((N : K) + 1)))) =
      (m + 1 : K) ^ 2 *
        (((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval ((m : K) + 2) *
          (ascPochhammer K k).eval (1 : K)) /
        ((k.factorial : K) * (ascPochhammer K k).eval (2 : K) *
          (ascPochhammer K k).eval (2 : K))) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hN1k : (ascPochhammer K k).eval ((N : K) + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_le hkm hN1
    have hfk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1 : (k + 1 : K) ≠ 0 := Nat.cast_add_one_ne_zero k
    have h2k : (ascPochhammer K k).eval (2 : K) = (k.factorial : K) * (k + 1 : K) := by
      rw [ascPochhammer_eval_two_eq_factorial, Nat.factorial_succ, Nat.cast_mul]
      push_cast; ring
    have h1k : (ascPochhammer K k).eval (1 : K) = (k.factorial : K) :=
      ascPochhammer_eval_one_eq_factorial k
    have hpull : (∑ n ∈ range N, ((m + 1 : K) ^ 2 / (N : K)) *
          (((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval ((n : K) + 1) *
            (ascPochhammer K k).eval ((m : K) + 2)) /
          ((k.factorial : K) * (ascPochhammer K k).eval (2 : K) *
            (ascPochhammer K k).eval ((N : K) + 1)))) =
        (((m + 1 : K) ^ 2 / (N : K)) *
          (((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval ((m : K) + 2)) /
            ((k.factorial : K) * (ascPochhammer K k).eval (2 : K) *
              (ascPochhammer K k).eval ((N : K) + 1)))) *
        (∑ n ∈ range N, (ascPochhammer K k).eval ((n : K) + 1)) := by
      rw [mul_sum]
      refine sum_congr rfl fun n _ ↦ ?_
      ring
    rw [hpull, sum_range_ascPochhammer_natCast_add_one, h2k, h1k]
    field_simp [hN, hN1k, hfk, hk1]
  rw [sum_congr rfl hterm, ← mul_sum]
  have hpfaff := terminatingGeneralized_pfaffSaalschutz m ((m : K) + 2) (1 : K) (2 : K)
    (by simpa using ascPochhammer_eval_natCast_ne_zero (K := K) m 2 (by decide))
    (by
      have h1 : (2 : K) - ((m : K) + 2) - 1 = -((m + 1 : ℕ) : K) := by push_cast; ring
      rw [h1]
      exact ascPochhammer_eval_neg_natCast_ne_zero_of_lt m (m + 1) (Nat.le_succ m))
  have hsum_pfaff : (∑ k ∈ range (m + 1),
      (((ascPochhammer K k).eval (-(m : K)) * (ascPochhammer K k).eval ((m : K) + 2) *
        (ascPochhammer K k).eval (1 : K)) /
      ((k.factorial : K) * (ascPochhammer K k).eval (2 : K) *
        (ascPochhammer K k).eval (2 : K)))) =
      terminatingGeneralized m ![-(m : K), (m : K) + 2, 1] ![2, 2] 1 := by
    rw [terminatingGeneralized_def]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp [mul_assoc]
  rw [show (1 : K) + ((m : K) + 2) + 1 - 2 - (m : K) = 2 by ring] at hpfaff
  rw [hsum_pfaff, hpfaff]
  have hnum1 : (ascPochhammer K m).eval ((2 : K) - ((m : K) + 2)) =
      (-1 : K) ^ m * (m.factorial : K) := by
    have h := ascPochhammer_eval_one_sub_sub_nat (R := K) m (1 : K)
    rw [show 1 - (1 : K) - (m : K) = (2 : K) - ((m : K) + 2) by ring,
      ascPochhammer_eval_one_eq_factorial] at h
    exact h
  have hden2 : (ascPochhammer K m).eval ((2 : K) - ((m : K) + 2) - 1) =
      (-1 : K) ^ m * ((m + 1 : K) * (m.factorial : K)) := by
    have h := ascPochhammer_eval_one_sub_sub_nat (R := K) m (2 : K)
    rw [show 1 - (2 : K) - (m : K) = (2 : K) - ((m : K) + 2) - 1 by ring,
      ascPochhammer_eval_two_eq_factorial, Nat.factorial_succ, Nat.cast_mul] at h
    push_cast at h
    exact h
  have h2m : (ascPochhammer K m).eval (2 : K) = (m + 1 : K) * (m.factorial : K) := by
    rw [ascPochhammer_eval_two_eq_factorial, Nat.factorial_succ, Nat.cast_mul]
    push_cast; ring
  have h1m : (ascPochhammer K m).eval (1 : K) = (m.factorial : K) :=
    ascPochhammer_eval_one_eq_factorial m
  have hmf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hm1 : (m + 1 : K) ≠ 0 := Nat.cast_add_one_ne_zero m
  have hneg1 : (-1 : K) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  rw [show (2 : K) - 1 = 1 by ring, hnum1, hden2, h2m, h1m]
  field_simp [hmf, hm1, hneg1]

end HypergeometricForms

end Papers.arxiv_2106_15455
