module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Kurpisz, Aaron Potechin, Elias Wirth,
   "SoS Certification for Symmetric Quadratic Functions and Its Connection to Constrained
   Boolean Hypercube Optimization", arXiv:2107.04100, https://arxiv.org/abs/2107.04100, DOI:
   https://doi.org/10.1287/moor.2024.0422. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.BooleanHypercube

import PaperLib.Optimization.Qubo.Basic

/-!
# Polynomial `s₁` Construction for Symmetric Quadratic Functions

Formalization of Section 3.1.1 ("Constructing the polynomial $s_1(x)$") of Adam Kurpisz,
Aaron Potechin, and Elias Samuel Wirth, *SoS certification for symmetric quadratic functions and
its connection to constrained Boolean hypercube optimization* (`arxiv-2107.04100`).

Given $k \ge 1$, we construct the univariate polynomial `sqfPolyS1 k` ($s_1(x)$) and its exact
polynomial quotient `sqfQuotientR1 k` ($r_1(x) = s_1(x) / ((x - k + 1)(x - k))$) from the
auxiliary root-product polynomial `sqfFactorA k` ($a_k(x)$), quadratic factor `sqfFactorB k`
($b_k(x) = x(2k - 1 - x)$), and symmetric auxiliary polynomial `sqfPolyG k` ($g_k(x)$), proving:
1. Shift-ratio exponential bounds for $a_k$, $b_k$, and $g_k$ on $(k - 2, k - 1)$, reflection
   symmetry $g_k(2k - 1 - x) = g_k(x)$, and interval ratio bounds $g_k(x) / g_k(k - 1) \ge 1$ on
   $[k - 1, k]$ and $|g_k(x) / g_k(k - 1)| \le 1$ on $[0, k - 1] \cup [k, 2k - 1]$.
2. Degree bound $\deg s_1 \le 34k + 2$, Boolean hypercube ideal sum-of-squares membership of
   $s_1(\sum_i X_i)$ at order $18k + 1$, and interval bounds $r_1(x) \ge 1$ on $[k - 1, k]$,
   $|r_1(x)| \le 1$ on $[0, k - 1] \cup [k, 2k - 1]$, and $|r_1(x)| \le n^{40k}$ on
   $[2k - 1, n]$.

## Main declarations

- `Papers.arxiv_2107_04100.sqfFactorA`, `Papers.arxiv_2107_04100.sqfFactorA_eq_prod_filter`,
  `Papers.arxiv_2107_04100.sqfFactorB`, `Papers.arxiv_2107_04100.sqfPolyG`,
  `Papers.arxiv_2107_04100.sqfPolyG_eq_factorA_mul_factorB_pow`,
  `Papers.arxiv_2107_04100.eval_sqfPolyG_eq_paired_prod`.
- `Papers.arxiv_2107_04100.eval_sqfPolyG_sub_one_ne_zero`,
  `Papers.arxiv_2107_04100.eval_sqfPolyG_sub_one_pos_of_odd`,
  `Papers.arxiv_2107_04100.eval_sqfPolyG_sub_one_neg_of_even`,
  `Papers.arxiv_2107_04100.one_le_abs_eval_sqfPolyG_sub_one`.
- `Papers.arxiv_2107_04100.sqfFactorA_shift_div_le`,
  `Papers.arxiv_2107_04100.sqfFactorB_shift_div_le`,
  `Papers.arxiv_2107_04100.sqfPolyG_shift_div_le_one`.
- `Papers.arxiv_2107_04100.sqfPolyG_symmetry`,
  `Papers.arxiv_2107_04100.sqfPolyG_div_ge_one_on_Icc`,
  `Papers.arxiv_2107_04100.abs_sqfPolyG_div_le_one`.
- `Papers.arxiv_2107_04100.sqfQuotientR1`, `Papers.arxiv_2107_04100.sqfPolyS1`,
  `Papers.arxiv_2107_04100.eval_sqfQuotientR1_eq_div`,
  `Papers.arxiv_2107_04100.sqfPolyS1_ne_zero`,
  `Papers.arxiv_2107_04100.natDegree_sqfPolyS1_le`,
  `Papers.arxiv_2107_04100.isHypercubeIdealSOS_aeval_sqfPolyS1`,
  `Papers.arxiv_2107_04100.one_le_eval_sqfQuotientR1`,
  `Papers.arxiv_2107_04100.abs_eval_sqfQuotientR1_le_one`,
  `Papers.arxiv_2107_04100.eval_sqfQuotientR1_le_one`,
  `Papers.arxiv_2107_04100.abs_eval_sqfQuotientR1_le_pow`.

## Source correspondence

Anchored to `arxiv.tex`, Section 3.1.1 (lines 513–616):
- ``: `Papers.arxiv_2107_04100.sqfFactorA`, `Papers.arxiv_2107_04100.sqfFactorB`,
  `Papers.arxiv_2107_04100.sqfPolyG`,
  `Papers.arxiv_2107_04100.sqfPolyG_eq_factorA_mul_factorB_pow`,
  `Papers.arxiv_2107_04100.eval_sqfPolyG_eq_paired_prod`.
- ``: `Papers.arxiv_2107_04100.sqfQuotientR1`,
  `Papers.arxiv_2107_04100.sqfPolyS1`,
  `Papers.arxiv_2107_04100.eval_sqfQuotientR1_eq_div`.
- ``: `Papers.arxiv_2107_04100.sqfFactorA_shift_div_le`.
- ``: `Papers.arxiv_2107_04100.sqfFactorB_shift_div_le`.
- Unlabelled corollary (lines 605–607): `Papers.arxiv_2107_04100.sqfPolyG_shift_div_le_one`.
- Unlabelled lemma on $g_k$ (lines 551–558): `Papers.arxiv_2107_04100.sqfPolyG_symmetry`,
  `Papers.arxiv_2107_04100.sqfPolyG_div_ge_one_on_Icc`,
  `Papers.arxiv_2107_04100.abs_sqfPolyG_div_le_one`.
- Main $s_1$ existence lemma (lines 515–523): `Papers.arxiv_2107_04100.natDegree_sqfPolyS1_le`,
  `Papers.arxiv_2107_04100.isHypercubeIdealSOS_aeval_sqfPolyS1`,
  `Papers.arxiv_2107_04100.one_le_eval_sqfQuotientR1`,
  `Papers.arxiv_2107_04100.eval_sqfQuotientR1_le_one`,
  `Papers.arxiv_2107_04100.abs_eval_sqfQuotientR1_le_pow`.

## Formalization Notes

None (note a harmless typographical `+ 1` for `- 1` in the intermediate exponent
$e^{m(m+3)/(k-m+1)}$ on line 584 of `arxiv.tex`; the true intermediate exponent
$m(m+3)/(k-m-1)$ still satisfies $m(m+3)/(k-m-1) \le 16m^2/k$ since $4(k-m-1) \ge k$ and
$m + 3 \le 4m$, so `` holds verbatim as stated).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2107_04100

/-! ### Auxiliary factors `a_k`, `b_k`, and symmetric polynomial `g_k` -/

section AuxiliaryPolynomialG

/-- The punctured falling-factorial polynomial
$(\prod_{i=0}^{k-2} (X - i)) (\prod_{i=k+1}^{2k-1} (X - i)) \in \mathbb{R}[X]$ omitting the two
central roots $k - 1$ and $k$. -/
noncomputable def sqfFactorA (k : ℕ) : ℝ[X] :=
  (∏ i ∈ Finset.range (k - 1), (Polynomial.X - Polynomial.C (i : ℝ))) *
    (∏ i ∈ Finset.Ico (k + 1) (2 * k), (Polynomial.X - Polynomial.C (i : ℝ)))

/-- Definitional formula for `Papers.arxiv_2107_04100.sqfFactorA`. -/
theorem sqfFactorA_def (k : ℕ) :
    sqfFactorA k =
      (∏ i ∈ Finset.range (k - 1), (Polynomial.X - Polynomial.C (i : ℝ))) *
        (∏ i ∈ Finset.Ico (k + 1) (2 * k), (Polynomial.X - Polynomial.C (i : ℝ))) := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2107_04100.sqfFactorA`. -/
@[simp, grind =]
theorem eval_sqfFactorA (k : ℕ) (x : ℝ) :
    (sqfFactorA k).eval x =
      (∏ i ∈ Finset.range (k - 1), (x - (i : ℝ))) *
        (∏ i ∈ Finset.Ico (k + 1) (2 * k), (x - (i : ℝ))) := by
  rw [sqfFactorA_def, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod]
  simp

/-- `sqfFactorA k` equals the product of $X - i$ over all $i \in \{0, \dots, 2k - 1\}$ distinct
from $k - 1$ and $k$. -/
theorem sqfFactorA_eq_prod_filter (k : ℕ) :
    sqfFactorA k =
      ∏ i ∈ (Finset.range (2 * k)).filter (fun i ↦ i ≠ k - 1 ∧ i ≠ k),
        (Polynomial.X - Polynomial.C (i : ℝ)) := by
  have hdisj : Disjoint (Finset.range (k - 1)) (Finset.Ico (k + 1) (2 * k)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2
    omega
  have hunion : Finset.range (k - 1) ∪ Finset.Ico (k + 1) (2 * k) =
      (Finset.range (2 * k)).filter (fun i ↦ i ≠ k - 1 ∧ i ≠ k) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico, Finset.mem_filter]
    omega
  rw [sqfFactorA_def, ← Finset.prod_union hdisj, hunion]

private lemma sqfFactorA_mul_roots_eq_prod_range {k : ℕ} (hk : 1 ≤ k) :
    sqfFactorA k * ((Polynomial.X - Polynomial.C ((k : ℝ) - 1)) *
      (Polynomial.X - Polynomial.C (k : ℝ))) =
      ∏ i ∈ Finset.range (2 * k), (Polynomial.X - Polynomial.C (i : ℝ)) := by
  let f : ℕ → ℝ[X] := fun i ↦ Polynomial.X - Polynomial.C (i : ℝ)
  have hsplit : (∏ i ∈ Finset.range (k + 1), f i) * (∏ i ∈ Finset.Ico (k + 1) (2 * k), f i) =
      ∏ i ∈ Finset.range (2 * k), f i := by
    simpa only [Nat.Ico_zero_eq_range] using
      Finset.prod_Ico_consecutive f (Nat.zero_le (k + 1)) (by omega : k + 1 ≤ 2 * k)
  have hk_eq : k = k - 1 + 1 := (Nat.sub_add_cancel hk).symm
  have hhead : ∏ i ∈ Finset.range (k + 1), f i =
      (∏ i ∈ Finset.range (k - 1), f i) * f (k - 1) * f k := by
    rw [Finset.prod_range_succ]
    conv_lhs => rw [hk_eq, Finset.prod_range_succ, ← hk_eq]
  have hfk1 : f (k - 1) = Polynomial.X - Polynomial.C ((k : ℝ) - 1) := by
    simp [f, Nat.cast_sub hk]
  rw [← hsplit, hhead, hfk1, sqfFactorA_def]
  dsimp only [f]
  ring

/-- The symmetric quadratic factor $b_k(X) = X(2k - 1 - X) \in \mathbb{R}[X]$. -/
noncomputable def sqfFactorB (k : ℕ) : ℝ[X] :=
  Polynomial.X * (Polynomial.C (2 * (k : ℝ) - 1) - Polynomial.X)

/-- Definitional formula for `Papers.arxiv_2107_04100.sqfFactorB`. -/
theorem sqfFactorB_def (k : ℕ) :
    sqfFactorB k = Polynomial.X * (Polynomial.C (2 * (k : ℝ) - 1) - Polynomial.X) := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2107_04100.sqfFactorB`. -/
@[simp, grind =]
theorem eval_sqfFactorB (k : ℕ) (x : ℝ) :
    (sqfFactorB k).eval x = x * (2 * (k : ℝ) - 1 - x) := by
  simp [sqfFactorB_def]

/-- The auxiliary polynomial
$g_k(X) = X^{16k}(X - (2k - 1))^{16k} a_k(X) \in \mathbb{R}[X]$. -/
noncomputable def sqfPolyG (k : ℕ) : ℝ[X] :=
  Polynomial.X ^ (16 * k) * (Polynomial.X - Polynomial.C (2 * (k : ℝ) - 1)) ^ (16 * k) *
    sqfFactorA k

/-- Definitional formula for `Papers.arxiv_2107_04100.sqfPolyG`. -/
theorem sqfPolyG_def (k : ℕ) :
    sqfPolyG k =
      Polynomial.X ^ (16 * k) * (Polynomial.X - Polynomial.C (2 * (k : ℝ) - 1)) ^ (16 * k) *
        sqfFactorA k := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2107_04100.sqfPolyG`. -/
@[simp, grind =]
theorem eval_sqfPolyG (k : ℕ) (x : ℝ) :
    (sqfPolyG k).eval x =
      x ^ (16 * k) * (x - (2 * (k : ℝ) - 1)) ^ (16 * k) * (sqfFactorA k).eval x := by
  simp [sqfPolyG_def]

/-- Decomposition of `sqfPolyG k` as `sqfFactorA k * sqfFactorB k ^ (16 * k)`. -/
theorem sqfPolyG_eq_factorA_mul_factorB_pow (k : ℕ) :
    sqfPolyG k = sqfFactorA k * sqfFactorB k ^ (16 * k) := by
  rw [sqfPolyG_def, sqfFactorB_def, mul_pow]
  have heven : (Polynomial.C (2 * (k : ℝ) - 1) - Polynomial.X) ^ (16 * k) =
      (Polynomial.X - Polynomial.C (2 * (k : ℝ) - 1)) ^ (16 * k) := by
    have hsq : (Polynomial.C (2 * (k : ℝ) - 1) - Polynomial.X) ^ 2 =
        (Polynomial.X - Polynomial.C (2 * (k : ℝ) - 1)) ^ 2 := by ring
    rw [show 16 * k = 2 * (8 * k) by omega, pow_mul, hsq, ← pow_mul]
  rw [heven]
  ring

/-- Paired-product evaluation formula for `sqfPolyG k`:
$g_k(x) = (-1)^{k-1} (x(x - 2k + 1))^{16k} \prod_{i=0}^{k-2} (x - i)(2k - 1 - x - i)$. -/
theorem eval_sqfPolyG_eq_paired_prod (k : ℕ) (x : ℝ) :
    (sqfPolyG k).eval x =
      (-1 : ℝ) ^ (k - 1) * (x * (x - 2 * (k : ℝ) + 1)) ^ (16 * k) *
        ∏ i ∈ Finset.range (k - 1), (x - (i : ℝ)) * (2 * (k : ℝ) - 1 - x - (i : ℝ)) := by
  have hupper : ∏ j ∈ Finset.Ico (k + 1) (2 * k), (x - (j : ℝ)) =
      ∏ i ∈ Finset.range (k - 1), ((-1 : ℝ) * (2 * (k : ℝ) - 1 - x - (i : ℝ))) := by
    refine (Finset.prod_bij (fun i _ ↦ 2 * k - 1 - i) ?_ ?_ ?_ ?_).symm
    · intro i hi
      simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_range] at hi₁ hi₂
      omega
    · intro j hj
      simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
      exact ⟨2 * k - 1 - j, by omega, by omega⟩
    · intro i hi
      simp only [Finset.mem_range] at hi
      have h1 : 1 ≤ 2 * k := by omega
      have h2 : i ≤ 2 * k - 1 := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring
  rw [eval_sqfPolyG, eval_sqfFactorA, hupper, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range]
  have hrearr : (∏ i ∈ Finset.range (k - 1), (x - (i : ℝ))) *
      ((-1 : ℝ) ^ (k - 1) * ∏ i ∈ Finset.range (k - 1), (2 * (k : ℝ) - 1 - x - (i : ℝ))) =
      (-1 : ℝ) ^ (k - 1) * ((∏ i ∈ Finset.range (k - 1), (x - (i : ℝ))) *
        ∏ i ∈ Finset.range (k - 1), (2 * (k : ℝ) - 1 - x - (i : ℝ))) := by ring
  rw [hrearr, ← Finset.prod_mul_distrib, mul_pow,
    show x - (2 * (k : ℝ) - 1) = x - 2 * (k : ℝ) + 1 by ring]
  ring

private noncomputable def sqfPolyGMag (k : ℕ) (x : ℝ) : ℝ :=
  (x * (2 * (k : ℝ) - 1 - x)) ^ (16 * k) *
    ∏ i ∈ Finset.range (k - 1), (x - (i : ℝ)) * (2 * (k : ℝ) - 1 - x - (i : ℝ))

private lemma eval_sqfPolyG_eq_sign_mul_mag (k : ℕ) (x : ℝ) :
    (sqfPolyG k).eval x = (-1 : ℝ) ^ (k - 1) * sqfPolyGMag k x := by
  rw [eval_sqfPolyG_eq_paired_prod, sqfPolyGMag]
  have hpow : (x * (x - 2 * (k : ℝ) + 1)) ^ (16 * k) =
      (x * (2 * (k : ℝ) - 1 - x)) ^ (16 * k) := by
    have hsq : (x * (x - 2 * (k : ℝ) + 1)) ^ 2 = (x * (2 * (k : ℝ) - 1 - x)) ^ 2 := by ring
    rw [show 16 * k = 2 * (8 * k) by omega, pow_mul, hsq, ← pow_mul]
  rw [hpow, mul_assoc]

private lemma one_le_sqfPolyGMag_sub_one {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ sqfPolyGMag k ((k : ℝ) - 1) := by
  rw [sqfPolyGMag]
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hbase : 1 ≤ (((k : ℝ) - 1) * (2 * (k : ℝ) - 1 - ((k : ℝ) - 1))) ^ (16 * k) :=
    one_le_pow₀ (by nlinarith)
  have hprod : 1 ≤ ∏ i ∈ Finset.range (k - 1),
      (((k : ℝ) - 1 - (i : ℝ)) * (2 * (k : ℝ) - 1 - ((k : ℝ) - 1) - (i : ℝ))) := by
    refine Finset.one_le_prod₀ fun i hi ↦ ?_
    have hi_le : (i : ℝ) ≤ (k : ℝ) - 2 := by
      have hi_nat : i + 2 ≤ k := by simp only [Finset.mem_range] at hi; omega
      have hcast : (i : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hi_nat
      linarith
    nlinarith
  exact one_le_mul_of_one_le_of_one_le hbase hprod

/-- For $k \ge 2$, the magnitude $|g_k(k - 1)|$ is at least $1$. -/
theorem one_le_abs_eval_sqfPolyG_sub_one {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ |(sqfPolyG k).eval ((k : ℝ) - 1)| := by
  have hmag := one_le_sqfPolyGMag_sub_one hk
  rw [eval_sqfPolyG_eq_sign_mul_mag, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by linarith)]
  exact hmag

/-- For $k \ge 2$, $g_k(k - 1)$ is nonzero. -/
theorem eval_sqfPolyG_sub_one_ne_zero {k : ℕ} (hk : 2 ≤ k) :
    (sqfPolyG k).eval ((k : ℝ) - 1) ≠ 0 := by
  have habs := one_le_abs_eval_sqfPolyG_sub_one hk
  intro hzero
  rw [hzero, abs_zero] at habs
  linarith

/-- For odd $k \ge 2$, $g_k(k - 1) > 0$. -/
theorem eval_sqfPolyG_sub_one_pos_of_odd {k : ℕ} (hk : 2 ≤ k) (hodd : Odd k) :
    0 < (sqfPolyG k).eval ((k : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ := hodd
  have hsign : (-1 : ℝ) ^ (2 * m + 1 - 1) = 1 := by
    rw [Nat.add_sub_cancel, pow_mul]
    norm_num
  have hmag := one_le_sqfPolyGMag_sub_one (show 2 ≤ 2 * m + 1 by omega)
  rw [eval_sqfPolyG_eq_sign_mul_mag, hsign, one_mul]
  linarith

/-- For even $k \ge 2$, $g_k(k - 1) < 0$. -/
theorem eval_sqfPolyG_sub_one_neg_of_even {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    (sqfPolyG k).eval ((k : ℝ) - 1) < 0 := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 1 ≤ m := by omega
  have hodd_sub : Odd (m + m - 1) := ⟨m - 1, by omega⟩
  have hsign : (-1 : ℝ) ^ (m + m - 1) = -1 := hodd_sub.neg_one_pow
  have hmag := one_le_sqfPolyGMag_sub_one hk
  rw [eval_sqfPolyG_eq_sign_mul_mag, hsign]
  linarith

end AuxiliaryPolynomialG

/-! ### Shift-ratio bounds on `(k - 2, k - 1)` -/

section ShiftRatioBounds

private lemma prod_Ico_shift_div {a b m : ℕ} {x : ℝ} (hab : a + m ≤ b)
    (hne : ∀ u ∈ Finset.Ico a b, x - (u : ℝ) ≠ 0) :
    (∏ i ∈ Finset.Ico a b, (x - (m : ℝ) - (i : ℝ))) / (∏ u ∈ Finset.Ico a b, (x - (u : ℝ))) =
      (∏ j ∈ Finset.range m, (x - ((b + j : ℕ) : ℝ))) /
        (∏ j ∈ Finset.range m, (x - ((a + j : ℕ) : ℝ))) := by
  let g : ℕ → ℝ := fun u ↦ x - (u : ℝ)
  have hnum : (∏ i ∈ Finset.Ico a b, (x - (m : ℝ) - (i : ℝ))) =
      (∏ u ∈ Finset.Ico (a + m) b, g u) * (∏ j ∈ Finset.range m, g (b + j)) := by
    have hshift : (∏ i ∈ Finset.Ico a b, (x - (m : ℝ) - (i : ℝ))) =
        ∏ u ∈ Finset.Ico (a + m) (b + m), g u := by
      refine Finset.prod_bij (fun i _ ↦ i + m) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
      · intro i₁ _ i₂ _ h; omega
      · intro u hu
        simp only [Finset.mem_Ico] at hu ⊢
        exact ⟨u - m, ⟨by omega, by omega⟩, by omega⟩
      · intro i _; simp only [g, Nat.cast_add]; ring
    rw [hshift, ← Finset.prod_Ico_consecutive g hab (Nat.le_add_right b m),
      Finset.prod_Ico_eq_prod_range g b (b + m), Nat.add_sub_cancel_left]
  have hden : (∏ u ∈ Finset.Ico a b, g u) =
      (∏ j ∈ Finset.range m, g (a + j)) * (∏ u ∈ Finset.Ico (a + m) b, g u) := by
    rw [← Finset.prod_Ico_consecutive g (Nat.le_add_right a m) hab,
      Finset.prod_Ico_eq_prod_range g a (a + m), Nat.add_sub_cancel_left]
  have hover_ne : (∏ u ∈ Finset.Ico (a + m) b, g u) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u hu ↦
      hne u (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hu).1; omega,
        (Finset.mem_Ico.mp hu).2⟩)
  change (∏ i ∈ Finset.Ico a b, (x - (m : ℝ) - (i : ℝ))) / (∏ u ∈ Finset.Ico a b, g u) =
    (∏ j ∈ Finset.range m, g (b + j)) / (∏ j ∈ Finset.range m, g (a + j))
  rw [hnum, hden, mul_comm (∏ j ∈ Finset.range m, g (a + j)), mul_div_mul_left _ _ hover_ne]

private lemma abs_eval_sqfFactorA_shift_div_le_prod {k m : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo ((k : ℝ) - 2) ((k : ℝ) - 1)) (hm1 : 1 ≤ m) (hm2 : m ≤ k - 2) :
    |(sqfFactorA k).eval (x - (m : ℝ)) / (sqfFactorA k).eval x| ≤
      ∏ j ∈ Finset.range m,
        (((k : ℝ) + 2 + (j : ℝ)) / ((k : ℝ) - 1 - (m : ℝ) + (j : ℝ))) := by
  have hk3 : 3 ≤ k := by omega
  have hne1 : ∀ u ∈ Finset.Ico 0 (k - 1), x - (u : ℝ) ≠ 0 := fun u hu ↦ by
    have hu_le : (u : ℝ) ≤ (k : ℝ) - 2 := by
      have : u + 2 ≤ k := by simp only [Finset.mem_Ico] at hu; omega
      have hcast : (u : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    linarith [hx.1]
  have hne2 : ∀ u ∈ Finset.Ico (k + 1) (2 * k), x - (u : ℝ) ≠ 0 := fun u hu ↦ by
    have hu_ge : (k : ℝ) + 1 ≤ (u : ℝ) := by
      have : k + 1 ≤ u := (Finset.mem_Ico.mp hu).1
      exact_mod_cast this
    linarith [hx.2]
  have hdiv1 := prod_Ico_shift_div (a := 0) (b := k - 1) (m := m) (x := x) (by omega) hne1
  have hdiv2 := prod_Ico_shift_div (a := k + 1) (b := 2 * k) (m := m) (x := x) (by omega) hne2
  simp only [Nat.Ico_zero_eq_range, zero_add] at hdiv1
  have hrefl : (∏ j ∈ Finset.range m, (x - (j : ℝ))) =
      ∏ j ∈ Finset.range m, (x - ((m - 1 - j : ℕ) : ℝ)) := by
    conv_lhs => rw [← Finset.prod_range_reflect (fun j ↦ x - (j : ℝ)) m]
  rw [eval_sqfFactorA, eval_sqfFactorA, mul_div_mul_comm, hdiv1, hdiv2, hrefl, abs_mul,
    abs_div, abs_div, Finset.abs_prod, Finset.abs_prod, Finset.abs_prod, Finset.abs_prod,
    ← Finset.prod_div_distrib, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j hj ↦ ?_
  have hj_lt : j < m := Finset.mem_range.mp hj
  have hcast_k1 : ((k - 1 + j : ℕ) : ℝ) = (k : ℝ) - 1 + (j : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hcast_m1 : ((m - 1 - j : ℕ) : ℝ) = (m : ℝ) - 1 - (j : ℝ) := by
    rw [Nat.cast_sub (by omega : j ≤ m - 1), Nat.cast_sub hm1, Nat.cast_one]
  have hcast_2k : ((2 * k + j : ℕ) : ℝ) = 2 * (k : ℝ) + (j : ℝ) := by push_cast; ring
  have hcast_k1' : ((k + 1 + j : ℕ) : ℝ) = (k : ℝ) + 1 + (j : ℝ) := by push_cast; ring
  rw [hcast_k1, hcast_m1, hcast_2k, hcast_k1']
  have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hm_le : (m : ℝ) ≤ (k : ℝ) - 2 := by
    have : m + 2 ≤ k := by omega
    have hcast : (m : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast this
    linarith
  have h1 : |x - ((k : ℝ) - 1 + (j : ℝ))| / |x - ((k : ℝ) + 1 + (j : ℝ))| ≤ 1 := by
    rw [abs_of_neg (by linarith [hx.2]), abs_of_neg (by linarith [hx.2]),
      div_le_one (by linarith [hx.2])]
    linarith
  have h2 : |x - (2 * (k : ℝ) + (j : ℝ))| / |x - ((m : ℝ) - 1 - (j : ℝ))| ≤
      ((k : ℝ) + 2 + (j : ℝ)) / ((k : ℝ) - 1 - (m : ℝ) + (j : ℝ)) := by
    rw [abs_of_neg (by linarith [hx.2]), abs_of_pos (by linarith [hx.1]),
      div_le_div_iff₀ (by linarith [hx.1]) (by linarith)]
    nlinarith [hx.1, hx.2]
  calc (|x - ((k : ℝ) - 1 + (j : ℝ))| / |x - ((m : ℝ) - 1 - (j : ℝ))|) *
        (|x - (2 * (k : ℝ) + (j : ℝ))| / |x - ((k : ℝ) + 1 + (j : ℝ))|)
      = (|x - ((k : ℝ) - 1 + (j : ℝ))| / |x - ((k : ℝ) + 1 + (j : ℝ))|) *
          (|x - (2 * (k : ℝ) + (j : ℝ))| / |x - ((m : ℝ) - 1 - (j : ℝ))|) := by ring
    _ ≤ 1 * (((k : ℝ) + 2 + (j : ℝ)) / ((k : ℝ) - 1 - (m : ℝ) + (j : ℝ))) :=
        mul_le_mul h1 h2 (by positivity) zero_le_one
    _ = ((k : ℝ) + 2 + (j : ℝ)) / ((k : ℝ) - 1 - (m : ℝ) + (j : ℝ)) := one_mul _

private lemma prod_range_ratio_eq_choose (a m : ℕ) :
    (∏ j ∈ Finset.range m, (((a : ℝ) + 1 + (j : ℝ)) / (1 + (j : ℝ)))) =
      ((a + m).choose m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    have hchoose : (a + (m + 1)).choose (m + 1) * (m + 1) =
        (a + m + 1) * (a + m).choose m := by
      rw [← add_assoc]
      exact (Nat.add_one_mul_choose_eq (a + m) m).symm
    have hcast : (((a + (m + 1)).choose (m + 1) : ℝ)) * (1 + (m : ℝ)) =
        (((a : ℝ) + 1 + (m : ℝ))) * ((a + m).choose m : ℝ) := by
      have h1 : (((a + (m + 1)).choose (m + 1) * (m + 1) : ℕ) : ℝ) =
          (((a + m + 1) * (a + m).choose m : ℕ) : ℝ) := by exact_mod_cast hchoose
      push_cast at h1
      linarith
    have hpos : (0 : ℝ) < 1 + (m : ℝ) := by positivity
    field_simp
    linarith [hcast]

private lemma prod_ratio_le_exp_of_small_shift {k m : ℕ} (hm1 : 1 ≤ m)
    (hsmall : 4 * (m + 1) ≤ 3 * k) :
    (∏ j ∈ Finset.range m,
      (((k : ℝ) + 2 + (j : ℝ)) / ((k : ℝ) - 1 - (m : ℝ) + (j : ℝ)))) ≤
      Real.exp (16 * (m : ℝ) ^ 2 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hsmall_r : 4 * ((m : ℝ) + 1) ≤ 3 * (k : ℝ) := by exact_mod_cast hsmall
  have hkm_ge : (k : ℝ) / 4 ≤ (k : ℝ) - (m : ℝ) - 1 := by linarith
  have hkm_pos : 0 < (k : ℝ) - (m : ℝ) - 1 := by linarith
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hterm : ∀ j ∈ Finset.range m,
      ((k : ℝ) + 2 + (j : ℝ)) / ((k : ℝ) - 1 - (m : ℝ) + (j : ℝ)) ≤
        Real.exp (((m : ℝ) + 3) / ((k : ℝ) - (m : ℝ) - 1)) := fun j _ ↦ by
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hden_pos : 0 < (k : ℝ) - 1 - (m : ℝ) + (j : ℝ) := by linarith
    have hsplit : ((k : ℝ) + 2 + (j : ℝ)) / ((k : ℝ) - 1 - (m : ℝ) + (j : ℝ)) =
        1 + ((m : ℝ) + 3) / ((k : ℝ) - 1 - (m : ℝ) + (j : ℝ)) := by
      field_simp
      ring
    have hle : 1 + ((m : ℝ) + 3) / ((k : ℝ) - 1 - (m : ℝ) + (j : ℝ)) ≤
        1 + ((m : ℝ) + 3) / ((k : ℝ) - (m : ℝ) - 1) := by
      gcongr
      linarith
    have hexp := Real.add_one_le_exp (((m : ℝ) + 3) / ((k : ℝ) - (m : ℝ) - 1))
    linarith
  calc (∏ j ∈ Finset.range m,
          (((k : ℝ) + 2 + (j : ℝ)) / ((k : ℝ) - 1 - (m : ℝ) + (j : ℝ))))
      ≤ ∏ _j ∈ Finset.range m, Real.exp (((m : ℝ) + 3) / ((k : ℝ) - (m : ℝ) - 1)) :=
        Finset.prod_le_prod₀ (fun j _ ↦ by
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          exact div_nonneg (by positivity) (by linarith)) hterm
    _ = Real.exp ((m : ℝ) * (((m : ℝ) + 3) / ((k : ℝ) - (m : ℝ) - 1))) := by
        rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
    _ ≤ Real.exp (16 * (m : ℝ) ^ 2 / (k : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [mul_div_assoc', div_le_div_iff₀ hkm_pos hk_pos]
        have h1 : (m : ℝ) * ((m : ℝ) + 3) ≤ 4 * (m : ℝ) ^ 2 := by nlinarith
        have h2 : (k : ℝ) ≤ 4 * ((k : ℝ) - (m : ℝ) - 1) := by linarith
        calc (m : ℝ) * ((m : ℝ) + 3) * (k : ℝ)
            ≤ 4 * (m : ℝ) ^ 2 * (4 * ((k : ℝ) - (m : ℝ) - 1)) :=
              mul_le_mul h1 h2 hk_pos.le (by positivity)
          _ = 16 * (m : ℝ) ^ 2 * ((k : ℝ) - (m : ℝ) - 1) := by ring

private lemma prod_ratio_le_exp_of_large_shift {k m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ k - 2)
    (hlarge : 3 * k < 4 * (m + 1)) :
    (∏ j ∈ Finset.range m,
      (((k : ℝ) + 2 + (j : ℝ)) / ((k : ℝ) - 1 - (m : ℝ) + (j : ℝ)))) ≤
      Real.exp (16 * (m : ℝ) ^ 2 / (k : ℝ)) := by
  have hk3 : 3 ≤ k := by omega
  have h2m : k ≤ 2 * m := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hm_le : (m : ℝ) ≤ (k : ℝ) - 2 := by
    have : m + 2 ≤ k := by omega
    have hcast : (m : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast this
    linarith
  have hprod_le : (∏ j ∈ Finset.range m,
        (((k : ℝ) + 2 + (j : ℝ)) / ((k : ℝ) - 1 - (m : ℝ) + (j : ℝ)))) ≤
      ∏ j ∈ Finset.range m, ((((k + 1 : ℕ) : ℝ) + 1 + (j : ℝ)) / (1 + (j : ℝ))) := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ by
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      exact div_nonneg (by positivity) (by linarith)) fun j _ ↦ ?_
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    push_cast
    nlinarith
  have hchoose_le : ((k + 1 + m).choose m : ℝ) ≤ (2 : ℝ) ^ (k + 1 + m) := by
    exact_mod_cast Nat.choose_le_two_pow (k + 1 + m) m
  have htwo_exp : (2 : ℝ) ^ (k + 1 + m) ≤ Real.exp ((k + 1 + m : ℕ) : ℝ) := by
    rw [← mul_one ((k + 1 + m : ℕ) : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  have hexp_arg : ((k + 1 + m : ℕ) : ℝ) ≤ 16 * (m : ℝ) ^ 2 / (k : ℝ) := by
    have h2m_r : (k : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h2m
    rw [le_div_iff₀ hk_pos]
    push_cast
    nlinarith
  exact hprod_le.trans <| (prod_range_ratio_eq_choose (k + 1) m).le.trans <|
    hchoose_le.trans <| htwo_exp.trans (Real.exp_le_exp.mpr hexp_arg)

/-- For $x \in (k - 2, k - 1)$ and $1 \le m \le k - 2$, shifting `sqfFactorA k` by $-m$ amplifies
magnitude by at most $\exp(16 m^2 / k)$. -/
theorem sqfFactorA_shift_div_le {k m : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo ((k : ℝ) - 2) ((k : ℝ) - 1)) (hm1 : 1 ≤ m) (hm2 : m ≤ k - 2) :
    |(sqfFactorA k).eval (x - (m : ℝ)) / (sqfFactorA k).eval x| ≤
      Real.exp (16 * (m : ℝ) ^ 2 / (k : ℝ)) := by
  refine (abs_eval_sqfFactorA_shift_div_le_prod hx hm1 hm2).trans ?_
  rcases le_or_gt (4 * (m + 1)) (3 * k) with hsmall | hlarge
  · exact prod_ratio_le_exp_of_small_shift hm1 hsmall
  · exact prod_ratio_le_exp_of_large_shift hm1 hm2 hlarge

/-- For $x \in (k - 2, k - 1)$ and $1 \le m \le k - 2$, shifting `sqfFactorB k` by $-m$ contracts
magnitude by at least $\exp(-m^2 / k^2)$. -/
theorem sqfFactorB_shift_div_le {k m : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo ((k : ℝ) - 2) ((k : ℝ) - 1)) (hm1 : 1 ≤ m) (hm2 : m ≤ k - 2) :
    |(sqfFactorB k).eval (x - (m : ℝ)) / (sqfFactorB k).eval x| ≤
      Real.exp (-((m : ℝ) ^ 2 / (k : ℝ) ^ 2)) := by
  have hk3 : 3 ≤ k := by omega
  have hm_le : (m : ℝ) ≤ (k : ℝ) - 2 := by
    have : m + 2 ≤ k := by omega
    have hcast : (m : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast this
    linarith
  have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hbx_pos : 0 < (sqfFactorB k).eval x := by
    rw [eval_sqfFactorB]
    exact mul_pos (by linarith [hx.1]) (by linarith [hx.2])
  have hbxm_nonneg : 0 ≤ (sqfFactorB k).eval (x - (m : ℝ)) := by
    rw [eval_sqfFactorB]
    exact mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
  have hbx_le_sq : (sqfFactorB k).eval x ≤ (k : ℝ) ^ 2 := by
    rw [eval_sqfFactorB]
    nlinarith [sq_nonneg (x - (k : ℝ)), hx.1]
  rw [abs_of_nonneg (div_nonneg hbxm_nonneg hbx_pos.le)]
  have hstep1 : (sqfFactorB k).eval (x - (m : ℝ)) / (sqfFactorB k).eval x ≤
      1 - (m : ℝ) ^ 2 / (sqfFactorB k).eval x := by
    rw [le_sub_iff_add_le, ← add_div, div_le_one hbx_pos, eval_sqfFactorB, eval_sqfFactorB]
    nlinarith [hx.2]
  have hstep2 : 1 - (m : ℝ) ^ 2 / (sqfFactorB k).eval x ≤
      1 - (m : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
    gcongr
  exact hstep1.trans <| hstep2.trans <| by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-((m : ℝ) ^ 2 / (k : ℝ) ^ 2))

/-- For $x \in (k - 2, k - 1)$ and $1 \le m \le k - 2$, shifting `sqfPolyG k` by $-m$ satisfies
$|g_k(x - m) / g_k(x)| \le 1$. -/
theorem sqfPolyG_shift_div_le_one {k m : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo ((k : ℝ) - 2) ((k : ℝ) - 1)) (hm1 : 1 ≤ m) (hm2 : m ≤ k - 2) :
    |(sqfPolyG k).eval (x - (m : ℝ)) / (sqfPolyG k).eval x| ≤ 1 := by
  have hk_ne : (k : ℝ) ≠ 0 := by
    have : 0 < k := by omega
    exact_mod_cast this.ne'
  rw [sqfPolyG_eq_factorA_mul_factorB_pow, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_pow, mul_div_mul_comm, ← div_pow, abs_mul, abs_pow]
  have ha := sqfFactorA_shift_div_le hx hm1 hm2
  have hb := sqfFactorB_shift_div_le hx hm1 hm2
  calc |(sqfFactorA k).eval (x - (m : ℝ)) / (sqfFactorA k).eval x| *
        |(sqfFactorB k).eval (x - (m : ℝ)) / (sqfFactorB k).eval x| ^ (16 * k)
      ≤ Real.exp (16 * (m : ℝ) ^ 2 / (k : ℝ)) *
          Real.exp (-((m : ℝ) ^ 2 / (k : ℝ) ^ 2)) ^ (16 * k) :=
        mul_le_mul ha (pow_le_pow_left₀ (abs_nonneg _) hb _) (by positivity) (by positivity)
    _ = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        have hzero : 16 * (m : ℝ) ^ 2 / (k : ℝ) +
            ((16 * k : ℕ) : ℝ) * -((m : ℝ) ^ 2 / (k : ℝ) ^ 2) = 0 := by
          push_cast
          field_simp
          ring
        rw [hzero, Real.exp_zero]

end ShiftRatioBounds

/-! ### Reflection symmetry and interval bounds for `g_k` -/

section PolyGIntervalBounds

/-- Reflection symmetry of `sqfPolyG k` across the midpoint $k - 1/2$:
$g_k(2k - 1 - x) = g_k(x)$ for every $x \in \mathbb{R}$. -/
theorem sqfPolyG_symmetry (k : ℕ) (x : ℝ) :
    (sqfPolyG k).eval (2 * (k : ℝ) - 1 - x) = (sqfPolyG k).eval x := by
  have hp1 : (2 * (k : ℝ) - 1 - x) * (2 * (k : ℝ) - 1 - x - 2 * (k : ℝ) + 1) =
      x * (x - 2 * (k : ℝ) + 1) := by ring
  have hp2 : (∏ i ∈ Finset.range (k - 1),
        (2 * (k : ℝ) - 1 - x - (i : ℝ)) * (2 * (k : ℝ) - 1 - (2 * (k : ℝ) - 1 - x) - (i : ℝ))) =
      ∏ i ∈ Finset.range (k - 1), (x - (i : ℝ)) * (2 * (k : ℝ) - 1 - x - (i : ℝ)) :=
    Finset.prod_congr rfl fun i _ ↦ by ring
  rw [eval_sqfPolyG_eq_paired_prod, eval_sqfPolyG_eq_paired_prod, hp1, hp2]

private lemma sqfPolyG_div_sub_one_eq_mag_div {k : ℕ} {x : ℝ} :
    (sqfPolyG k).eval x / (sqfPolyG k).eval ((k : ℝ) - 1) =
      sqfPolyGMag k x / sqfPolyGMag k ((k : ℝ) - 1) := by
  rw [eval_sqfPolyG_eq_sign_mul_mag, eval_sqfPolyG_eq_sign_mul_mag]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))

private lemma paired_quad_sub_at_sub_one (k : ℕ) (a x : ℝ) :
    (x - a) * (2 * (k : ℝ) - 1 - a - x) - ((k : ℝ) - 1 - a) * ((k : ℝ) - a) =
      (x - ((k : ℝ) - 1)) * ((k : ℝ) - x) := by
  ring

/-- On the central root interval $[k - 1, k]$ ($k \ge 2$), the normalized polynomial
$g_k(x) / g_k(k - 1)$ is bounded below by $1$. -/
theorem sqfPolyG_div_ge_one_on_Icc {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ)) :
    1 ≤ (sqfPolyG k).eval x / (sqfPolyG k).eval ((k : ℝ) - 1) := by
  rw [sqfPolyG_div_sub_one_eq_mag_div]
  have hden_pos : 0 < sqfPolyGMag k ((k : ℝ) - 1) := by
    linarith [one_le_sqfPolyGMag_sub_one hk]
  rw [one_le_div hden_pos, sqfPolyGMag, sqfPolyGMag]
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hmid : 0 ≤ (x - ((k : ℝ) - 1)) * ((k : ℝ) - x) :=
    mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
  have hpow : (((k : ℝ) - 1) * (2 * (k : ℝ) - 1 - ((k : ℝ) - 1))) ^ (16 * k) ≤
      (x * (2 * (k : ℝ) - 1 - x)) ^ (16 * k) := by
    refine pow_le_pow_left₀ (by nlinarith) ?_ _
    have h0 := paired_quad_sub_at_sub_one k 0 x
    linarith
  have hprod : (∏ i ∈ Finset.range (k - 1),
        (((k : ℝ) - 1 - (i : ℝ)) * (2 * (k : ℝ) - 1 - ((k : ℝ) - 1) - (i : ℝ)))) ≤
      ∏ i ∈ Finset.range (k - 1),
        ((x - (i : ℝ)) * (2 * (k : ℝ) - 1 - x - (i : ℝ))) := by
    refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) fun i _ ↦ ?_
    · have hi_le : (i : ℝ) ≤ (k : ℝ) - 2 := by
        have : i + 2 ≤ k := by simp only [Finset.mem_range] at hi; omega
        have hcast : (i : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
    · have hi_eq := paired_quad_sub_at_sub_one k (i : ℝ) x
      linarith
  have hx_base_nonneg : 0 ≤ (x * (2 * (k : ℝ) - 1 - x)) ^ (16 * k) :=
    pow_nonneg (mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])) _
  refine mul_le_mul hpow hprod (Finset.prod_nonneg fun i hi ↦ ?_) hx_base_nonneg
  have hi_le : (i : ℝ) ≤ (k : ℝ) - 2 := by
    have : i + 2 ≤ k := by simp only [Finset.mem_range] at hi; omega
    have hcast : (i : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast this
    linarith
  nlinarith

private lemma abs_sqfPolyG_div_le_one_on_Ioc {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Ioc ((k : ℝ) - 2) ((k : ℝ) - 1)) :
    |(sqfPolyG k).eval x / (sqfPolyG k).eval ((k : ℝ) - 1)| ≤ 1 := by
  rw [sqfPolyG_div_sub_one_eq_mag_div]
  have hden_pos : 0 < sqfPolyGMag k ((k : ℝ) - 1) := by
    linarith [one_le_sqfPolyGMag_sub_one hk]
  have hmid : (x - ((k : ℝ) - 1)) * ((k : ℝ) - x) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (by linarith [hx.2])
  have hnum_nonneg : 0 ≤ sqfPolyGMag k x := by
    rw [sqfPolyGMag]
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    refine mul_nonneg (pow_nonneg (mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])) _)
      (Finset.prod_nonneg fun i hi ↦ ?_)
    have hi_le : (i : ℝ) ≤ (k : ℝ) - 2 := by
      have : i + 2 ≤ k := by simp only [Finset.mem_range] at hi; omega
      have hcast : (i : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    exact mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
  rw [abs_of_nonneg (div_nonneg hnum_nonneg hden_pos.le), div_le_one hden_pos, sqfPolyGMag,
    sqfPolyGMag]
  have hpow : (x * (2 * (k : ℝ) - 1 - x)) ^ (16 * k) ≤
      (((k : ℝ) - 1) * (2 * (k : ℝ) - 1 - ((k : ℝ) - 1))) ^ (16 * k) := by
    refine pow_le_pow_left₀ (mul_nonneg (by
      have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith [hx.1]) (by linarith [hx.2])) ?_ _
    have h0 := paired_quad_sub_at_sub_one k 0 x
    linarith
  have hprod : (∏ i ∈ Finset.range (k - 1),
        ((x - (i : ℝ)) * (2 * (k : ℝ) - 1 - x - (i : ℝ)))) ≤
      ∏ i ∈ Finset.range (k - 1),
        (((k : ℝ) - 1 - (i : ℝ)) * (2 * (k : ℝ) - 1 - ((k : ℝ) - 1) - (i : ℝ))) := by
    refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) fun i _ ↦ ?_
    · have hi_le : (i : ℝ) ≤ (k : ℝ) - 2 := by
        have : i + 2 ≤ k := by simp only [Finset.mem_range] at hi; omega
        have hcast : (i : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      exact mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
    · have hi_eq := paired_quad_sub_at_sub_one k (i : ℝ) x
      linarith
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pow_nonneg : 0 ≤ (((k : ℝ) - 1) * (2 * (k : ℝ) - 1 - ((k : ℝ) - 1))) ^ (16 * k) :=
    pow_nonneg (by nlinarith) _
  refine mul_le_mul hpow hprod (Finset.prod_nonneg fun i hi ↦ ?_) hk_pow_nonneg
  have hi_le : (i : ℝ) ≤ (k : ℝ) - 2 := by
    have : i + 2 ≤ k := by simp only [Finset.mem_range] at hi; omega
    have hcast : (i : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast this
    linarith
  exact mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])

private lemma abs_sqfPolyG_div_le_one_on_Icc_left {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) ((k : ℝ) - 1)) :
    |(sqfPolyG k).eval x / (sqfPolyG k).eval ((k : ℝ) - 1)| ≤ 1 := by
  rcases lt_or_ge ((k : ℝ) - 2) x with hgt | hle
  · exact abs_sqfPolyG_div_le_one_on_Ioc hk ⟨hgt, hx.2⟩
  · let j : ℕ := ⌊x⌋₊
    have hj_le_x : (j : ℝ) ≤ x := Nat.floor_le hx.1
    have hx_lt_succ : x < (j : ℝ) + 1 := Nat.lt_floor_add_one x
    have hj_le_k2 : j ≤ k - 2 := by
      refine Nat.floor_le_of_le ?_
      rw [Nat.cast_sub hk]
      simpa using hle
    by_cases hxj : x = (j : ℝ)
    · have hroot : (sqfFactorA k).eval (j : ℝ) = 0 := by
        rw [eval_sqfFactorA, Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : j < k - 1))
          (sub_self _), zero_mul]
      rw [hxj, eval_sqfPolyG, hroot, mul_zero, zero_div, abs_zero]
      exact zero_le_one
    · have hj_lt_x : (j : ℝ) < x := lt_of_le_of_ne hj_le_x (Ne.symm hxj)
      have hj_lt_k2 : j < k - 2 := by
        by_contra hnot
        have hjk2 : j = k - 2 := by omega
        have hcast : (j : ℝ) = (k : ℝ) - 2 := by rw [hjk2, Nat.cast_sub hk]; norm_num
        linarith
      let m : ℕ := k - 2 - j
      let y : ℝ := x + (m : ℝ)
      have hm1 : 1 ≤ m := by omega
      have hm2 : m ≤ k - 2 := by omega
      have hm_cast : (m : ℝ) = (k : ℝ) - 2 - (j : ℝ) := by
        rw [Nat.cast_sub hj_le_k2, Nat.cast_sub hk]
        norm_num
      have hy_Ioo : y ∈ Set.Ioo ((k : ℝ) - 2) ((k : ℝ) - 1) := by
        refine ⟨?_, ?_⟩ <;> dsimp only [y] <;> linarith
      have hy_ne : (sqfPolyG k).eval y ≠ 0 := by
        rw [eval_sqfPolyG, eval_sqfFactorA]
        refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_))
          (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_)
            (Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_))
        · have hk3 : (3 : ℝ) ≤ (k : ℝ) := by
            have : 3 ≤ k := by omega
            exact_mod_cast this
          linarith [hy_Ioo.1]
        · linarith [hy_Ioo.2]
        · have hi_le : (i : ℝ) ≤ (k : ℝ) - 2 := by
            have : i + 2 ≤ k := by simp only [Finset.mem_range] at hi; omega
            have hcast : (i : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast this
            linarith
          linarith [hy_Ioo.1]
        · have hi_ge : (k : ℝ) + 1 ≤ (i : ℝ) := by
            have : k + 1 ≤ i := (Finset.mem_Ico.mp hi).1
            exact_mod_cast this
          linarith [hy_Ioo.2]
      have hshift := sqfPolyG_shift_div_le_one hy_Ioo hm1 hm2
      have hy_bound := abs_sqfPolyG_div_le_one_on_Ioc hk ⟨hy_Ioo.1, hy_Ioo.2.le⟩
      have hxy : y - (m : ℝ) = x := by simp [y]
      rw [hxy] at hshift
      have hsplit : (sqfPolyG k).eval x / (sqfPolyG k).eval ((k : ℝ) - 1) =
          ((sqfPolyG k).eval x / (sqfPolyG k).eval y) *
            ((sqfPolyG k).eval y / (sqfPolyG k).eval ((k : ℝ) - 1)) := by
        rw [div_mul_div_cancel₀ hy_ne]
      rw [hsplit, abs_mul]
      exact (mul_le_mul hshift hy_bound (abs_nonneg _) zero_le_one).trans (by norm_num)

/-- On $[0, k - 1] \cup [k, 2k - 1]$ ($k \ge 2$), the normalized polynomial satisfies
$|g_k(x) / g_k(k - 1)| \le 1$. -/
theorem abs_sqfPolyG_div_le_one {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) ((k : ℝ) - 1) ∪ Set.Icc (k : ℝ) (2 * (k : ℝ) - 1)) :
    |(sqfPolyG k).eval x / (sqfPolyG k).eval ((k : ℝ) - 1)| ≤ 1 := by
  rcases hx with hxL | hxR
  · exact abs_sqfPolyG_div_le_one_on_Icc_left hk hxL
  · rw [← sqfPolyG_symmetry k x]
    exact abs_sqfPolyG_div_le_one_on_Icc_left hk ⟨by linarith [hxR.2], by linarith [hxR.1]⟩

end PolyGIntervalBounds

/-! ### Exact quotient `r_1`, polynomial `s_1`, and main properties -/

section MainPolyS1

/-- Exact polynomial quotient $r_1(X) = s_1(X) / ((X - k + 1)(X - k)) \in \mathbb{R}[X]$, avoiding
division-by-zero degeneracy at the roots $k - 1$ and $k$:
- $1$ for $k \le 1$,
- $g_k(X) / g_k(k - 1)$ for odd $k \ge 2$,
- $-g_k(X)(X + 1)(X - 2k) / (g_k(k - 1) k (k + 1))$ for even $k \ge 2$. -/
noncomputable def sqfQuotientR1 (k : ℕ) : ℝ[X] :=
  if k ≤ 1 then 1
  else if k % 2 = 1 then
    Polynomial.C ((sqfPolyG k).eval ((k : ℝ) - 1))⁻¹ * sqfPolyG k
  else
    Polynomial.C (-(((sqfPolyG k).eval ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1))⁻¹)) *
      sqfPolyG k * (Polynomial.X + 1) * (Polynomial.X - Polynomial.C (2 * (k : ℝ)))

/-- Definitional formula for `Papers.arxiv_2107_04100.sqfQuotientR1`. -/
theorem sqfQuotientR1_def (k : ℕ) :
    sqfQuotientR1 k =
      if k ≤ 1 then 1
      else if k % 2 = 1 then
        Polynomial.C ((sqfPolyG k).eval ((k : ℝ) - 1))⁻¹ * sqfPolyG k
      else
        Polynomial.C (-(((sqfPolyG k).eval ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1))⁻¹)) *
          sqfPolyG k * (Polynomial.X + 1) * (Polynomial.X - Polynomial.C (2 * (k : ℝ))) := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2107_04100.sqfQuotientR1`. -/
@[simp, grind =]
theorem eval_sqfQuotientR1 (k : ℕ) (x : ℝ) :
    (sqfQuotientR1 k).eval x =
      if k ≤ 1 then 1
      else if k % 2 = 1 then
        ((sqfPolyG k).eval ((k : ℝ) - 1))⁻¹ * (sqfPolyG k).eval x
      else
        -(((sqfPolyG k).eval ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1))⁻¹) *
          (sqfPolyG k).eval x * (x + 1) * (x - 2 * (k : ℝ)) := by
  rw [sqfQuotientR1_def]
  split_ifs <;> simp

/-- The univariate polynomial $s_1(X) = r_1(X) (X - (k - 1)) (X - k) \in \mathbb{R}[X]$. -/
noncomputable def sqfPolyS1 (k : ℕ) : ℝ[X] :=
  sqfQuotientR1 k *
    ((Polynomial.X - Polynomial.C ((k : ℝ) - 1)) * (Polynomial.X - Polynomial.C (k : ℝ)))

/-- Definitional formula for `Papers.arxiv_2107_04100.sqfPolyS1`. -/
theorem sqfPolyS1_def (k : ℕ) :
    sqfPolyS1 k =
      sqfQuotientR1 k *
        ((Polynomial.X - Polynomial.C ((k : ℝ) - 1)) *
          (Polynomial.X - Polynomial.C (k : ℝ))) := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2107_04100.sqfPolyS1`. -/
@[simp, grind =]
theorem eval_sqfPolyS1 (k : ℕ) (x : ℝ) :
    (sqfPolyS1 k).eval x =
      (sqfQuotientR1 k).eval x * ((x - ((k : ℝ) - 1)) * (x - (k : ℝ))) := by
  simp [sqfPolyS1_def]

/-- Away from the roots $k - 1$ and $k$, evaluating `sqfQuotientR1 k` equals
`(sqfPolyS1 k).eval x / ((x - (k - 1)) * (x - k))`. -/
theorem eval_sqfQuotientR1_eq_div {k : ℕ} {x : ℝ} (hx1 : x ≠ (k : ℝ) - 1) (hx2 : x ≠ (k : ℝ)) :
    (sqfQuotientR1 k).eval x =
      (sqfPolyS1 k).eval x / ((x - ((k : ℝ) - 1)) * (x - (k : ℝ))) := by
  have hne : (x - ((k : ℝ) - 1)) * (x - (k : ℝ)) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hx1) (sub_ne_zero.mpr hx2)
  rw [eval_sqfPolyS1, mul_div_cancel_right₀ _ hne]

private lemma natDegree_prod_X_sub_C_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hlin : (Polynomial.X - Polynomial.C (f a)).natDegree ≤ 1 := by compute_degree
    exact Polynomial.natDegree_mul_le.trans (by omega)

private lemma natDegree_sqfPolyG_le {k : ℕ} (hk : 1 ≤ k) :
    (sqfPolyG k).natDegree ≤ 34 * k - 2 := by
  have ha : (sqfFactorA k).natDegree ≤ 2 * (k - 1) := by
    rw [sqfFactorA_def]
    have h1 := natDegree_prod_X_sub_C_le (Finset.range (k - 1)) (fun i : ℕ ↦ (i : ℝ))
    have h2 := natDegree_prod_X_sub_C_le (Finset.Ico (k + 1) (2 * k)) (fun i : ℕ ↦ (i : ℝ))
    simp only [Finset.card_range, Nat.card_Ico] at h1 h2
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hx1 : (Polynomial.X ^ (16 * k) : ℝ[X]).natDegree ≤ 16 * k := by compute_degree
  have hx2 : ((Polynomial.X - Polynomial.C (2 * (k : ℝ) - 1)) ^ (16 * k)).natDegree ≤ 16 * k := by
    have hlin : (Polynomial.X - Polynomial.C (2 * (k : ℝ) - 1)).natDegree ≤ 1 := by
      compute_degree
    exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (16 * k) hlin)
  rw [sqfPolyG_def]
  have h12 : (Polynomial.X ^ (16 * k) *
      (Polynomial.X - Polynomial.C (2 * (k : ℝ) - 1)) ^ (16 * k)).natDegree ≤ 32 * k :=
    Polynomial.natDegree_mul_le.trans (by omega)
  exact Polynomial.natDegree_mul_le.trans (by omega)

/-- The polynomial `sqfPolyS1 k` has degree at most $34k + 2$. -/
theorem natDegree_sqfPolyS1_le (k : ℕ) : (sqfPolyS1 k).natDegree ≤ 34 * k + 2 := by
  have hroots : ((Polynomial.X - Polynomial.C ((k : ℝ) - 1)) *
      (Polynomial.X - Polynomial.C (k : ℝ))).natDegree ≤ 2 := by
    have h1 : (Polynomial.X - Polynomial.C ((k : ℝ) - 1)).natDegree ≤ 1 := by compute_degree
    have h2 : (Polynomial.X - Polynomial.C (k : ℝ)).natDegree ≤ 1 := by compute_degree
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hr1 : (sqfQuotientR1 k).natDegree ≤ 34 * k := by
    rw [sqfQuotientR1_def]
    split_ifs with hk1 hodd
    · simp
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((natDegree_sqfPolyG_le (by omega)).trans (by omega))
    · have hk2 : 2 ≤ k := by omega
      let c := -(((sqfPolyG k).eval ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1))⁻¹)
      change (Polynomial.C c * sqfPolyG k * (Polynomial.X + 1) *
        (Polynomial.X - Polynomial.C (2 * (k : ℝ)))).natDegree ≤ 34 * k
      have hg : (Polynomial.C c * sqfPolyG k).natDegree ≤ 34 * k - 2 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_sqfPolyG_le (by omega))
      have hx1 : (Polynomial.X + 1 : ℝ[X]).natDegree ≤ 1 := by compute_degree
      have hx2 : (Polynomial.X - Polynomial.C (2 * (k : ℝ))).natDegree ≤ 1 := by compute_degree
      have hg1 : (Polynomial.C c * sqfPolyG k * (Polynomial.X + 1)).natDegree ≤ 34 * k - 1 :=
        Polynomial.natDegree_mul_le.trans (by omega)
      exact Polynomial.natDegree_mul_le.trans (by omega)
  rw [sqfPolyS1_def]
  exact Polynomial.natDegree_mul_le.trans (by omega)

/-- Composing `sqfPolyS1 k` ($k \ge 1$) with `hammingWeightPoly σ` yields a polynomial in the
Boolean hypercube ideal sum-of-squares cone `IsHypercubeIdealSOS (18 * k + 1)`. -/
theorem isHypercubeIdealSOS_aeval_sqfPolyS1 (σ : Type*) [Fintype σ] {k : ℕ} (hk : 1 ≤ k) :
    Optimization.SumOfSquares.IsHypercubeIdealSOS (18 * k + 1)
      (Polynomial.aeval (Optimization.SumOfSquares.hammingWeightPoly σ) (sqfPolyS1 k)) := by
  let w := Optimization.SumOfSquares.hammingWeightPoly σ
  obtain rfl | hk2 : k = 1 ∨ 2 ≤ k := by omega
  · have hs1 : sqfPolyS1 1 = ∏ i ∈ Finset.range 2, (Polynomial.X - Polynomial.C (i : ℝ)) := by
      rw [sqfPolyS1_def, sqfQuotientR1_def]
      simp only [le_refl, ↓reduceIte, one_mul, Finset.prod_range_succ]
      norm_num
    rw [hs1]
    exact (Optimization.SumOfSquares.isHypercubeIdealSOS_fallingFactorial_hammingWeight σ 2).mono
      (by omega)
  · have hk1_not : ¬ k ≤ 1 := by omega
    let qHalf : ℝ[X] :=
      Polynomial.X ^ (8 * k) * (Polynomial.X - Polynomial.C (2 * (k : ℝ) - 1)) ^ (8 * k)
    have hqHalf_deg : qHalf.natDegree ≤ 16 * k := by
      have h1 : (Polynomial.X ^ (8 * k) : ℝ[X]).natDegree ≤ 8 * k := by compute_degree
      have h2 : ((Polynomial.X - Polynomial.C (2 * (k : ℝ) - 1)) ^ (8 * k)).natDegree ≤ 8 * k := by
        have hlin : (Polynomial.X - Polynomial.C (2 * (k : ℝ) - 1)).natDegree ≤ 1 := by
          compute_degree
        exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (8 * k) hlin)
      exact Polynomial.natDegree_mul_le.trans (by omega)
    have hqSq_sos : Optimization.SumOfSquares.IsBoundedDegreeSOS (16 * k)
        (Polynomial.aeval w (qHalf ^ 2)) :=
      Optimization.SumOfSquares.aeval_hammingWeightPoly_isBoundedDegreeSOS
        (Optimization.SumOfSquares.IsUniBoundedSOS.sq hqHalf_deg)
    have hg_eq : sqfPolyG k = qHalf ^ 2 * sqfFactorA k := by
      rw [sqfPolyG_def]
      dsimp only [qHalf]
      rw [mul_pow, ← pow_mul, ← pow_mul, show 8 * k * 2 = 16 * k by omega]
    by_cases hodd_mod : k % 2 = 1
    · have hodd : Odd k := Nat.odd_iff.mpr hodd_mod
      let c : ℝ := ((sqfPolyG k).eval ((k : ℝ) - 1))⁻¹
      have hc : 0 ≤ c := inv_nonneg.mpr (eval_sqfPolyG_sub_one_pos_of_odd hk2 hodd).le
      have hquot : sqfQuotientR1 k = Polynomial.C c * sqfPolyG k := by
        rw [sqfQuotientR1_def]
        simp only [hk1_not, hodd_mod, ↓reduceIte, c]
      have hs1 : Polynomial.aeval w (sqfPolyS1 k) =
          c • (Polynomial.aeval w (∏ i ∈ Finset.range (2 * k),
            (Polynomial.X - Polynomial.C (i : ℝ))) * Polynomial.aeval w (qHalf ^ 2)) := by
        have hpoly : sqfPolyS1 k = c • ((∏ i ∈ Finset.range (2 * k),
            (Polynomial.X - Polynomial.C (i : ℝ))) * qHalf ^ 2) := by
          rw [sqfPolyS1_def, hquot, hg_eq, ← sqfFactorA_mul_roots_eq_prod_range hk,
            Polynomial.smul_eq_C_mul]
          ring
        rw [hpoly, map_smul, map_mul]
      rw [hs1]
      have hff :=
        Optimization.SumOfSquares.isHypercubeIdealSOS_fallingFactorial_hammingWeight σ (2 * k)
      exact ((hff.mul_isBoundedDegreeSOS hqSq_sos).smul hc).mono (by omega)
    · have heven : Even k := Nat.even_iff.mpr (by omega)
      let c : ℝ := -(((sqfPolyG k).eval ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1))⁻¹)
      have hc : 0 ≤ c := by
        dsimp only [c]
        rw [neg_nonneg, inv_nonpos]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (eval_sqfPolyG_sub_one_neg_of_even hk2 heven).le
            (Nat.cast_nonneg k)) (by positivity)
      have hquot : sqfQuotientR1 k =
          Polynomial.C c * sqfPolyG k * (Polynomial.X + 1) *
            (Polynomial.X - Polynomial.C (2 * (k : ℝ))) := by
        rw [sqfQuotientR1_def]
        simp only [hk1_not, hodd_mod, ↓reduceIte, c]
      have hs1 : Polynomial.aeval w (sqfPolyS1 k) =
          c • ((Polynomial.aeval w (∏ i ∈ Finset.range (2 * k + 1),
            (Polynomial.X - Polynomial.C (i : ℝ))) * (w + 1)) *
              Polynomial.aeval w (qHalf ^ 2)) := by
        have hpoly : sqfPolyS1 k = c • (((∏ i ∈ Finset.range (2 * k + 1),
            (Polynomial.X - Polynomial.C (i : ℝ))) * (Polynomial.X + 1)) * qHalf ^ 2) := by
          rw [sqfPolyS1_def, hquot, hg_eq, Finset.prod_range_succ,
            ← sqfFactorA_mul_roots_eq_prod_range hk, Nat.cast_mul, Nat.cast_ofNat,
            Polynomial.smul_eq_C_mul]
          ring
        rw [hpoly, map_smul, map_mul, map_mul, map_add, Polynomial.aeval_X, map_one]
      rw [hs1]
      have hff :=
        Optimization.SumOfSquares.isHypercubeIdealSOS_fallingFactorial_hammingWeight σ (2 * k + 1)
      have hw1 : Optimization.SumOfSquares.IsHypercubeIdealSOS 0 (w + 1) :=
        (Optimization.SumOfSquares.isHypercubeIdealSOS_hammingWeightPoly σ).add
          (Optimization.SumOfSquares.isHypercubeIdealSOS_one 0)
      exact (((hff.mul hw1).mul_isBoundedDegreeSOS hqSq_sos).smul hc).mono (by omega)

/-- On the root interval $[k - 1, k]$, the quotient polynomial satisfies
`(sqfQuotientR1 k).eval x ≥ 1`. -/
theorem one_le_eval_sqfQuotientR1 {k : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ)) :
    1 ≤ (sqfQuotientR1 k).eval x := by
  rw [eval_sqfQuotientR1]
  split_ifs with hk1 hodd
  · exact le_rfl
  · rw [inv_mul_eq_div]
    exact sqfPolyG_div_ge_one_on_Icc (by omega) hx
  · have hk2 : 2 ≤ k := by omega
    have hrewrite : -(((sqfPolyG k).eval ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1))⁻¹) *
        (sqfPolyG k).eval x * (x + 1) * (x - 2 * (k : ℝ)) =
        ((sqfPolyG k).eval x / (sqfPolyG k).eval ((k : ℝ) - 1)) *
          (((x + 1) * (2 * (k : ℝ) - x)) / ((k : ℝ) * ((k : ℝ) + 1))) := by
      rw [mul_assoc ((sqfPolyG k).eval ((k : ℝ) - 1)), mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [hrewrite]
    have hg := sqfPolyG_div_ge_one_on_Icc hk2 hx
    have hkk_pos : 0 < (k : ℝ) * ((k : ℝ) + 1) := by
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      positivity
    have hquad : 1 ≤ ((x + 1) * (2 * (k : ℝ) - x)) / ((k : ℝ) * ((k : ℝ) + 1)) := by
      rw [one_le_div hkk_pos,
        show (x + 1) * (2 * (k : ℝ) - x) =
          (k : ℝ) * ((k : ℝ) + 1) - (x - (k : ℝ) + 1) * (x - (k : ℝ)) by ring]
      have hnonpos : (x - (k : ℝ) + 1) * (x - (k : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) (by linarith [hx.2])
      linarith
    exact one_le_mul_of_one_le_of_one_le hg hquad

/-- For every $k \in \mathbb{N}$, `sqfPolyS1 k` is a nonzero polynomial. -/
theorem sqfPolyS1_ne_zero (k : ℕ) : sqfPolyS1 k ≠ 0 := by
  intro hzero
  have hev : (sqfPolyS1 k).eval ((k : ℝ) - 1 / 2) = 0 := by rw [hzero, Polynomial.eval_zero]
  have hr1 : 1 ≤ (sqfQuotientR1 k).eval ((k : ℝ) - 1 / 2) :=
    one_le_eval_sqfQuotientR1 ⟨by linarith, by linarith⟩
  rw [eval_sqfPolyS1] at hev
  nlinarith

/-- On $[0, k - 1] \cup [k, 2k - 1]$, the quotient polynomial satisfies
`|(sqfQuotientR1 k).eval x| ≤ 1`. -/
theorem abs_eval_sqfQuotientR1_le_one {k : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) ((k : ℝ) - 1) ∪ Set.Icc (k : ℝ) (2 * (k : ℝ) - 1)) :
    |(sqfQuotientR1 k).eval x| ≤ 1 := by
  rw [eval_sqfQuotientR1]
  split_ifs with hk1 hodd
  · simp
  · rw [inv_mul_eq_div]
    exact abs_sqfPolyG_div_le_one (by omega) hx
  · have hk2 : 2 ≤ k := by omega
    have hrewrite : -(((sqfPolyG k).eval ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1))⁻¹) *
        (sqfPolyG k).eval x * (x + 1) * (x - 2 * (k : ℝ)) =
        ((sqfPolyG k).eval x / (sqfPolyG k).eval ((k : ℝ) - 1)) *
          (((x + 1) * (2 * (k : ℝ) - x)) / ((k : ℝ) * ((k : ℝ) + 1))) := by
      rw [mul_assoc ((sqfPolyG k).eval ((k : ℝ) - 1)), mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [hrewrite, abs_mul]
    have hg := abs_sqfPolyG_div_le_one hk2 hx
    have hkk_pos : 0 < (k : ℝ) * ((k : ℝ) + 1) := by
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      positivity
    have hx_bounds : 0 ≤ x ∧ x ≤ 2 * (k : ℝ) - 1 := by
      rcases hx with hxL | hxR
      · exact ⟨hxL.1, by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
          linarith [hxL.2]⟩
      · exact ⟨by
          have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith [hxR.1], hxR.2⟩
    have hprod_nonneg : 0 ≤ (x - (k : ℝ) + 1) * (x - (k : ℝ)) := by
      rcases hx with hxL | hxR
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hxL.2]) (by linarith [hxL.2])
      · exact mul_nonneg (by linarith [hxR.1]) (by linarith [hxR.1])
    have hquad_nonneg : 0 ≤ ((x + 1) * (2 * (k : ℝ) - x)) / ((k : ℝ) * ((k : ℝ) + 1)) :=
      div_nonneg (mul_nonneg (by linarith [hx_bounds.1]) (by linarith [hx_bounds.2])) hkk_pos.le
    have hquad_le : |((x + 1) * (2 * (k : ℝ) - x)) / ((k : ℝ) * ((k : ℝ) + 1))| ≤ 1 := by
      rw [abs_of_nonneg hquad_nonneg, div_le_one hkk_pos,
        show (x + 1) * (2 * (k : ℝ) - x) =
          (k : ℝ) * ((k : ℝ) + 1) - (x - (k : ℝ) + 1) * (x - (k : ℝ)) by ring]
      linarith
    exact (mul_le_mul hg hquad_le (abs_nonneg _) zero_le_one).trans (by norm_num)

/-- On $[0, k - 1] \cup [k, 2k - 1]$, the quotient polynomial satisfies
`(sqfQuotientR1 k).eval x ≤ 1`. -/
theorem eval_sqfQuotientR1_le_one {k : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) ((k : ℝ) - 1) ∪ Set.Icc (k : ℝ) (2 * (k : ℝ) - 1)) :
    (sqfQuotientR1 k).eval x ≤ 1 :=
  (le_abs_self _).trans (abs_eval_sqfQuotientR1_le_one hx)

private lemma abs_eval_sqfPolyG_le_pow {k n : ℕ} {x : ℝ} (hk : 2 ≤ k)
    (hx : x ∈ Set.Icc (2 * (k : ℝ) - 1) (n : ℝ)) :
    |(sqfPolyG k).eval x| ≤ (n : ℝ) ^ (34 * k - 2) := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hx_nonneg : 0 ≤ x := by linarith [hx.1]
  have hn_nonneg : 0 ≤ (n : ℝ) := hx_nonneg.trans hx.2
  have hx_pow : |x| ^ (16 * k) ≤ (n : ℝ) ^ (16 * k) :=
    pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_of_nonneg hx_nonneg]; exact hx.2) _
  have hsub_pow : |x - (2 * (k : ℝ) - 1)| ^ (16 * k) ≤ (n : ℝ) ^ (16 * k) :=
    pow_le_pow_left₀ (abs_nonneg _) (by
      rw [abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2]) _
  have hprod_le : ∀ s : Finset ℕ, (∀ i ∈ s, (i : ℝ) ≤ 2 * (k : ℝ) - 1) →
      |∏ i ∈ s, (x - (i : ℝ))| ≤ (n : ℝ) ^ s.card := fun s hs ↦ by
    rw [Finset.abs_prod]
    calc (∏ i ∈ s, |x - (i : ℝ)|)
        ≤ ∏ _i ∈ s, (n : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i hi ↦ by
          have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
          have hi_hi := hs i hi
          rw [abs_of_nonneg (by linarith [hx.1])]
          linarith [hx.2]
      _ = (n : ℝ) ^ s.card := by rw [Finset.prod_const]
  have ha1 : |∏ i ∈ Finset.range (k - 1), (x - (i : ℝ))| ≤ (n : ℝ) ^ (k - 1) := by
    simpa only [Finset.card_range] using hprod_le (Finset.range (k - 1)) fun i hi ↦ by
      have : i < k - 1 := Finset.mem_range.mp hi
      have hcast : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show i ≤ k by omega)
      linarith
  have ha2 : |∏ i ∈ Finset.Ico (k + 1) (2 * k), (x - (i : ℝ))| ≤ (n : ℝ) ^ (k - 1) := by
    have hcard : (Finset.Ico (k + 1) (2 * k)).card = k - 1 := by simp; omega
    simpa only [hcard] using hprod_le (Finset.Ico (k + 1) (2 * k)) fun i hi ↦ by
      have : i + 1 ≤ 2 * k := by have := (Finset.mem_Ico.mp hi).2; omega
      have hcast : (i : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast this
      linarith
  rw [eval_sqfPolyG, eval_sqfFactorA, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
  calc |x| ^ (16 * k) * |x - (2 * (k : ℝ) - 1)| ^ (16 * k) *
        (|∏ i ∈ Finset.range (k - 1), (x - (i : ℝ))| *
          |∏ i ∈ Finset.Ico (k + 1) (2 * k), (x - (i : ℝ))|)
      ≤ ((n : ℝ) ^ (16 * k) * (n : ℝ) ^ (16 * k)) *
          ((n : ℝ) ^ (k - 1) * (n : ℝ) ^ (k - 1)) :=
        mul_le_mul (mul_le_mul hx_pow hsub_pow (by positivity) (by positivity))
          (mul_le_mul ha1 ha2 (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
    _ = (n : ℝ) ^ (34 * k - 2) := by
        rw [← pow_add, ← pow_add, ← pow_add,
          show 16 * k + 16 * k + (k - 1 + (k - 1)) = 34 * k - 2 by omega]

/-- For $1 \le k \le n$ and $x \in [2k - 1, n]$, the quotient polynomial satisfies
`|(sqfQuotientR1 k).eval x| ≤ (n : ℝ) ^ (40 * k)`. -/
theorem abs_eval_sqfQuotientR1_le_pow {k n : ℕ} {x : ℝ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hx : x ∈ Set.Icc (2 * (k : ℝ) - 1) (n : ℝ)) :
    |(sqfQuotientR1 k).eval x| ≤ (n : ℝ) ^ (40 * k) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.trans hkn
  rw [eval_sqfQuotientR1]
  split_ifs with hk1 hodd
  · rw [abs_one]
    exact one_le_pow₀ hn1
  · have hk2 : 2 ≤ k := by omega
    rw [abs_mul, abs_inv]
    have hinv : (|(sqfPolyG k).eval ((k : ℝ) - 1)|)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_abs_eval_sqfPolyG_sub_one hk2)
    have hg := abs_eval_sqfPolyG_le_pow hk2 hx
    calc |(sqfPolyG k).eval ((k : ℝ) - 1)|⁻¹ * |(sqfPolyG k).eval x|
        ≤ 1 * (n : ℝ) ^ (34 * k - 2) :=
          mul_le_mul hinv hg (abs_nonneg _) zero_le_one
      _ = (n : ℝ) ^ (34 * k - 2) := one_mul _
      _ ≤ (n : ℝ) ^ (40 * k) := pow_le_pow_right₀ hn1 (by omega)
  · have hk2 : 2 ≤ k := by omega
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by linarith [hx.1, hx.2]
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_inv, abs_mul, abs_mul]
    have hden_ge : 1 ≤ |(sqfPolyG k).eval ((k : ℝ) - 1)| * |(k : ℝ)| * |(k : ℝ) + 1| := by
      have hg1 := one_le_abs_eval_sqfPolyG_sub_one hk2
      rw [abs_of_nonneg (by positivity : 0 ≤ (k : ℝ)),
        abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1), mul_assoc]
      exact one_le_mul_of_one_le_of_one_le hg1 (by nlinarith)
    have hinv : (|(sqfPolyG k).eval ((k : ℝ) - 1)| * |(k : ℝ)| * |(k : ℝ) + 1|)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ hden_ge
    have hg := abs_eval_sqfPolyG_le_pow hk2 hx
    have hx1_le : |x + 1| ≤ (n : ℝ) ^ 2 := by
      rw [abs_of_nonneg (by linarith [hx.1])]
      nlinarith [hx.2]
    have hx2_le : |x - 2 * (k : ℝ)| ≤ (n : ℝ) := by
      rw [abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    calc (|(sqfPolyG k).eval ((k : ℝ) - 1)| * |(k : ℝ)| * |(k : ℝ) + 1|)⁻¹ *
          |(sqfPolyG k).eval x| * |x + 1| * |x - 2 * (k : ℝ)|
        ≤ 1 * (n : ℝ) ^ (34 * k - 2) * (n : ℝ) ^ 2 * (n : ℝ) :=
          mul_le_mul (mul_le_mul (mul_le_mul hinv hg (abs_nonneg _) zero_le_one) hx1_le
            (abs_nonneg _) (by positivity)) hx2_le (abs_nonneg _) (by positivity)
      _ = (n : ℝ) ^ (34 * k - 2 + 2 + 1) := by
          rw [one_mul, ← pow_add, ← pow_succ]
      _ ≤ (n : ℝ) ^ (40 * k) := pow_le_pow_right₀ hn1 (by omega)

end MainPolyS1

/-! ### Concrete `Fin 3` / `k = 2` non-vacuity witnesses -/

section Witnesses

/-- Active `Fin 3` / `k = 2` witness: composing `sqfPolyS1 2` with `hammingWeightPoly (Fin 3)`
belongs to `IsHypercubeIdealSOS 37`. -/
theorem isHypercubeIdealSOS_aeval_sqfPolyS1_fin3_two :
    Optimization.SumOfSquares.IsHypercubeIdealSOS 37
      (Polynomial.aeval (Optimization.SumOfSquares.hammingWeightPoly (Fin 3)) (sqfPolyS1 2)) :=
  isHypercubeIdealSOS_aeval_sqfPolyS1 (Fin 3) (by decide : 1 ≤ 2)

/-- Negative `Fin 3` witness: `-1` does not belong to `IsHypercubeIdealSOS 37`. -/
theorem not_isHypercubeIdealSOS_neg_one_fin3 :
    ¬ Optimization.SumOfSquares.IsHypercubeIdealSOS 37 (-1 : MvPolynomial (Fin 3) ℝ) := by
  intro h
  have hbin : PaperLib.UnitCommitment.IsBinaryVec (0 : Fin 3 → ℝ) :=
    PaperLib.UnitCommitment.isBinaryVec_zero
  have hev := h.eval_nonneg hbin
  simp only [map_neg, map_one] at hev
  linarith

/-- Active interval witnesses at `k = 2`, `n = 3`: `sqfQuotientR1 2` is at least `1` at `3 / 2`,
at most `1` in magnitude at `1 / 2` and `5 / 2`, and bounded by `3 ^ 80` at `3`. -/
theorem sqfQuotientR1_two_interval_witnesses :
    1 ≤ (sqfQuotientR1 2).eval (3 / 2 : ℝ) ∧
      |(sqfQuotientR1 2).eval (1 / 2 : ℝ)| ≤ 1 ∧
      |(sqfQuotientR1 2).eval (5 / 2 : ℝ)| ≤ 1 ∧
      |(sqfQuotientR1 2).eval (3 : ℝ)| ≤ (3 : ℝ) ^ 80 := by
  refine ⟨one_le_eval_sqfQuotientR1 ⟨by norm_num, by norm_num⟩,
    abs_eval_sqfQuotientR1_le_one (Or.inl ⟨by norm_num, by norm_num⟩),
    abs_eval_sqfQuotientR1_le_one (Or.inr ⟨by norm_num, by norm_num⟩), ?_⟩
  have hpow := abs_eval_sqfQuotientR1_le_pow (k := 2) (n := 3) (x := 3)
    (by decide) (by decide) ⟨by norm_num, by norm_num⟩
  rw [Nat.cast_ofNat] at hpow
  exact hpow

end Witnesses

end Papers.arxiv_2107_04100
