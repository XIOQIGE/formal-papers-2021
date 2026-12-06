module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaik Basheeruddin Shah, Vijay Kumar
   Chakka, Arikatla Satyanarayana Reddy, "Orthogonal and Non-Orthogonal Signal Representations
   Using New Transformation Matrices Having NPM Structure", arXiv:2107.06173 (v1),
   https://arxiv.org/abs/2107.06173, DOI: https://doi.org/10.1109/TSP.2020.2971936. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06173.Defs
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Complex Conjugate Pair Sums and Their Properties

Euler decompositions, periodicity, half-period shifts, symmetry, discrete Fourier transforms,
zero-sum and Parseval identities, and cross-period shift orthogonality for `ccps1` and `ccps2`.

## Main declarations

* `Papers.arxiv_2107_06173.ccps1_ofReal_eq_dftAtom_add`,
  `ccps2_ofReal_eq_neg_I_mul_dftAtom_sub`, `ccps1_one`, `ccps1_two_one`,
  `ccps1_eq_ccps2_of_le_two`: Euler decompositions and boundary cases $L \in \{1, 2\}$.
* `Papers.arxiv_2107_06173.ccps1_add_period_right`, `ccps1_add_period_left`,
  `ccps2_add_period_right`, `ccps2_add_period_left`, `ccps1_add_half_period_left`,
  `ccps1_add_half_period_right`, `ccps2_add_half_period_left`, `ccps2_add_half_period_right`,
  `ccps2_two_one_add_one`, `ccps2_two_shift_freq_discrepancy`: periodicity and half-period shifts.
* `Papers.arxiv_2107_06173.ccps1_sub_time`, `ccps1_sub_freq`, `ccps2_sub_time`,
  `ccps2_sub_freq`: even and odd symmetry.
* `Papers.arxiv_2107_06173.dftAnalysis_ccps1Vec`, `dftAnalysis_ccps2Vec`,
  `sum_range_ccps1_eq_zero`, `sum_range_ccps2_eq_zero`, `sum_fin_ccps1_sq`, `sum_fin_ccps2_sq`,
  `parseval_ccps1`, `parseval_ccps2`: $L$-point DFTs, zero sum, and Parseval energy $2 L M(L)$.
* `Papers.arxiv_2107_06173.sum_ccps1_mul_ccps1`, `sum_ccps2_mul_ccps2`, `sum_ccps1_mul_ccps2`,
  `sum_fin_ccps1_mul_ccps1`, `sum_fin_ccps2_mul_ccps2`, `sum_fin_ccps1_mul_ccps2`,
  `sum_ccps1_mul_ccps2_of_lt_three`: shift orthogonality over $\mathrm{lcm}(L_1, L_2)$ and
  $\mathrm{Fin}\ N$.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2107.06173v1`): Section IV
  ``, `` (lines 421–468), Subsection IV-A.1–IV-A.5 ``,
  ``, `` (lines 498–564), and Appendix proof of Theorem 2
  ``–`` (lines 2221–2272).

## Formalization Notes

At $L = 2$, $c_{2,k}^{(2)}(n) = (-1)^n$ does not depend on $k$, so frequency half-shift
antiperiodicity (`ccps2_two_shift_freq_discrepancy`) and the piecewise $L$-point DFT formula for
$C_{L,l}^{(2)}(k)$ (`dftAnalysis_ccps2Vec_one_discrepancy`,
`dftAnalysis_ccps2Vec_two_discrepancy`) require $L \ge 3$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2107_06173

open scoped BigOperators

private lemma neg_one_zpow_neg (m : ℤ) : (-1 : ℝ) ^ (-m) = (-1 : ℝ) ^ m := by
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  rw [zpow_neg]; exact inv_eq_of_mul_eq_one_right hsq

private lemma cos_add_int_mul_pi (x : ℝ) (m : ℤ) :
    Real.cos (x + (m : ℝ) * Real.pi) = (-1 : ℝ) ^ m * Real.cos x := by
  have h := Real.cos_sub_int_mul_pi x (-m)
  rw [Int.cast_neg, neg_mul, sub_neg_eq_add, neg_one_zpow_neg] at h; exact h

private lemma sin_add_int_mul_pi (x : ℝ) (m : ℤ) :
    Real.sin (x + (m : ℝ) * Real.pi) = (-1 : ℝ) ^ m * Real.sin x := by
  have h := Real.sin_sub_int_mul_pi x (-m)
  rw [Int.cast_neg, neg_mul, sub_neg_eq_add, neg_one_zpow_neg] at h; exact h

private lemma ccps1_comm (L : ℕ) (k n : ℤ) : ccps1 L k n = ccps1 L n k := by
  rw [ccps1_def, ccps1_def]; congr 2; ring

private lemma ccps2_comm_of_three_le {L : ℕ} (hL : 3 ≤ L) (k n : ℤ) :
    ccps2 L k n = ccps2 L n k := by
  rw [ccps2_of_three_le hL, ccps2_of_three_le hL]; congr 2; ring

private lemma coprime_of_mem_ccpsIndexSet {L k : ℕ} (hk : k ∈ ccpsIndexSet L) :
    Nat.Coprime k L := by
  rcases mem_ccpsIndexSet_iff.mp hk with ⟨_, rfl⟩ | ⟨_, hk'⟩
  · exact Nat.coprime_one_left L
  · exact (mem_strictCoprimeHalfSet_iff.mp hk').2.2

private lemma mem_strictCoprimeHalfSet_of_three_le {L k : ℕ} (hL : 3 ≤ L)
    (hk : k ∈ ccpsIndexSet L) : k ∈ strictCoprimeHalfSet L := by
  rcases mem_ccpsIndexSet_iff.mp hk with ⟨_, _⟩ | ⟨_, hm⟩
  · omega
  · exact hm

private lemma pos_and_two_mul_lt_of_mem_strictCoprimeHalfSet {L k : ℕ}
    (hk : k ∈ strictCoprimeHalfSet L) : 1 ≤ k ∧ 2 * k < L := by
  rcases mem_strictCoprimeHalfSet_iff.mp hk with ⟨_, ⟨hk1, _⟩, hcop⟩
  refine ⟨hk1, ?_⟩
  by_cases heq : 2 * k = L
  · have : k = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl ⟨2, by omega⟩
    omega
  · omega

private lemma dftAtom_add_left (L : ℕ) (k₁ k₂ n : ℤ) :
    dftAtom L (k₁ + k₂) n = dftAtom L k₁ n * dftAtom L k₂ n := by
  rw [dftAtom_def, dftAtom_def, dftAtom_def, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma dftAtom_sub_right (L : ℕ) (k n l : ℤ) :
    dftAtom L k (n - l) = dftAtom L (-k) l * dftAtom L k n := by
  rw [dftAtom_def, dftAtom_def, dftAtom_def, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma dftAtom_scale_period {L d : ℕ} (hd : d ≠ 0) (k n : ℤ) :
    dftAtom L k n = dftAtom (L * d) (k * (d : ℤ)) n := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [dftAtom_def, dftAtom_def]; congr 1; push_cast
  rw [show 2 * ↑Real.pi * Complex.I * ((k : ℂ) * (d : ℂ)) * (n : ℂ) =
      2 * ↑Real.pi * Complex.I * (k : ℂ) * (n : ℂ) * (d : ℂ) by ring, mul_div_mul_right _ _ hdC]

private lemma dftAtom_period_sub_left {L : ℕ} (hL : 1 ≤ L) (k n : ℤ) :
    dftAtom L ((L : ℤ) - k) n = dftAtom L (-k) n := by
  have hLC : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [dftAtom_def, dftAtom_def, show 2 * ↑Real.pi * Complex.I * ↑((L : ℤ) - k) * (n : ℂ) / (L : ℂ) =
      (n : ℂ) * (2 * ↑Real.pi * Complex.I) +
        2 * ↑Real.pi * Complex.I * ↑(-k) * (n : ℂ) / (L : ℂ) by push_cast; field_simp; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-! ### Section IV: Euler decomposition and boundary cases -/

/-- At $L = 1$, $c_{1,k}^{(1)}(n) = 1$ for all $k, n \in \mathbb{Z}$. -/
theorem ccps1_one (k n : ℤ) : ccps1 1 k n = 1 := by
  rw [ccps1_def, ccpsScale_one, show 2 * Real.pi * (k : ℝ) * (n : ℝ) / (1 : ℕ) =
      0 + ((k * n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi, Real.cos_zero]; norm_num

/-- At $L = 2$ and $k = 1$, $c_{2,1}^{(1)}(n) = (-1)^n$ for all $n \in \mathbb{Z}$. -/
theorem ccps1_two_one (n : ℤ) : ccps1 2 1 n = (-1 : ℝ) ^ n := by
  rw [ccps1_def, ccpsScale_two, show 2 * Real.pi * ((1 : ℤ) : ℝ) * (n : ℝ) / (2 : ℕ) =
      0 + (n : ℝ) * Real.pi by push_cast; ring, cos_add_int_mul_pi, Real.cos_zero]; ring

/-- For $1 \le L \le 2$ and $k \in \mathrm{ccpsIndexSet}(L)$,
$c_{L,k}^{(1)}(n) = c_{L,k}^{(2)}(n)$. -/
theorem ccps1_eq_ccps2_of_le_two {L : ℕ} (hL1 : 1 ≤ L) (hL2 : L ≤ 2) {k : ℕ}
    (hk : k ∈ ccpsIndexSet L) (n : ℤ) : ccps1 L k n = ccps2 L k n := by
  rw [mem_ccpsIndexSet_iff] at hk; obtain rfl : k = 1 := by omega
  rcases (by omega : L = 1 ∨ L = 2) with rfl | rfl
  · simp only [Nat.cast_one, ccps1_one, ccps2_one]
  · simp only [Nat.cast_one, ccps1_two_one, ccps2_two]

private lemma ccps1_ofReal_eq_scale_mul_dftAtom_add_neg (L : ℕ) (k n : ℤ) :
    (ccps1 L k n : ℂ) = (ccpsScale L : ℂ) * (dftAtom L k n + dftAtom L (-k) n) := by
  rw [ccps1_def, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos,
    mul_comm (2 : ℂ) (ccpsScale L : ℂ), mul_assoc, Complex.two_cos]
  congr 1; rw [dftAtom_def, dftAtom_def]; congr 1 <;> (congr 1; push_cast; ring)

private lemma ccps1_ofReal_eq_scale_mul_dftAtom_add {L : ℕ} (hL : 1 ≤ L) (k n : ℤ) :
    (ccps1 L k n : ℂ) = (ccpsScale L : ℂ) * (dftAtom L k n + dftAtom L ((L : ℤ) - k) n) := by
  rw [dftAtom_period_sub_left hL, ccps1_ofReal_eq_scale_mul_dftAtom_add_neg]

/-- Euler decomposition $c_{L,k}^{(1)}(n) = S_{L,k}(n) + S_{L,L-k}(n)$ for $L \ge 3$. -/
theorem ccps1_ofReal_eq_dftAtom_add {L : ℕ} (hL : 3 ≤ L) (k n : ℤ) :
    (ccps1 L k n : ℂ) = dftAtom L k n + dftAtom L ((L : ℤ) - k) n := by
  rw [ccps1_ofReal_eq_scale_mul_dftAtom_add (by omega), ccpsScale_of_three_le hL]; simp

private lemma ccps2_ofReal_eq_neg_I_mul_dftAtom_sub_neg {L : ℕ} (hL : 3 ≤ L) (k n : ℤ) :
    (ccps2 L k n : ℂ) = -Complex.I * (dftAtom L k n - dftAtom L (-k) n) := by
  rw [ccps2_of_three_le hL, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin,
    Complex.two_sin, dftAtom_def, dftAtom_def,
    show ((2 * Real.pi * (k : ℝ) * (n : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I =
      2 * ↑Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (L : ℂ) by push_cast; ring,
    show -((2 * Real.pi * (k : ℝ) * (n : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I =
      2 * ↑Real.pi * Complex.I * ↑(-k) * (n : ℂ) / (L : ℂ) by push_cast; ring]; ring

/-- Euler decomposition $c_{L,k}^{(2)}(n) = -i (S_{L,k}(n) - S_{L,L-k}(n))$ for $L \ge 3$. -/
theorem ccps2_ofReal_eq_neg_I_mul_dftAtom_sub {L : ℕ} (hL : 3 ≤ L) (k n : ℤ) :
    (ccps2 L k n : ℂ) = -Complex.I * (dftAtom L k n - dftAtom L ((L : ℤ) - k) n) := by
  rw [dftAtom_period_sub_left (by omega), ccps2_ofReal_eq_neg_I_mul_dftAtom_sub_neg hL]

/-! ### Subsection IV-A.1: Periodicity and half-period identities -/

/-- Time periodicity $c_{L,k}^{(1)}(n + L) = c_{L,k}^{(1)}(n)$ for $L \ge 1$. -/
theorem ccps1_add_period_right {L : ℕ} (hL : 1 ≤ L) (k n : ℤ) :
    ccps1 L k (n + L) = ccps1 L k n := by
  have hLR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ccps1_def, ccps1_def]; congr 1
  rw [show 2 * Real.pi * (k : ℝ) * ↑(n + (L : ℤ)) / (L : ℝ) =
      2 * Real.pi * (k : ℝ) * (n : ℝ) / (L : ℝ) + (k : ℝ) * (2 * Real.pi) by push_cast; field_simp,
    Real.cos_add_int_mul_two_pi]

/-- Frequency periodicity $c_{L,k+L}^{(1)}(n) = c_{L,k}^{(1)}(n)$ for $L \ge 1$. -/
theorem ccps1_add_period_left {L : ℕ} (hL : 1 ≤ L) (k n : ℤ) :
    ccps1 L (k + L) n = ccps1 L k n := by
  rw [ccps1_comm, ccps1_add_period_right hL, ccps1_comm]

/-- Time periodicity $c_{L,k}^{(2)}(n + L) = c_{L,k}^{(2)}(n)$ for $L \ge 1$. -/
theorem ccps2_add_period_right {L : ℕ} (hL : 1 ≤ L) (k n : ℤ) :
    ccps2 L k (n + L) = ccps2 L k n := by
  by_cases hL3 : 3 ≤ L
  · have hLR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [ccps2_of_three_le hL3, ccps2_of_three_le hL3]; congr 1
    rw [show 2 * Real.pi * (k : ℝ) * ↑(n + (L : ℤ)) / (L : ℝ) =
        2 * Real.pi * (k : ℝ) * (n : ℝ) / (L : ℝ) + (k : ℝ) * (2 * Real.pi) by
          push_cast; field_simp, Real.sin_add_int_mul_two_pi]
  · rcases (by omega : L = 1 ∨ L = 2) with rfl | rfl
    · simp only [ccps2_one]
    · simp only [ccps2_two]; rw [zpow_add₀ (by norm_num)]; norm_num

/-- Frequency periodicity $c_{L,k+L}^{(2)}(n) = c_{L,k}^{(2)}(n)$ for $L \ge 1$. -/
theorem ccps2_add_period_left {L : ℕ} (hL : 1 ≤ L) (k n : ℤ) :
    ccps2 L (k + L) n = ccps2 L k n := by
  by_cases hL3 : 3 ≤ L
  · rw [ccps2_comm_of_three_le hL3, ccps2_add_period_right hL, ccps2_comm_of_three_le hL3]
  · rcases (by omega : L = 1 ∨ L = 2) with rfl | rfl <;> simp

private lemma half_period_arg {L : ℕ} (hL : 1 ≤ L) (hEven : Even L) (k n : ℤ) :
    2 * Real.pi * (k : ℝ) * ((n + ((L / 2 : ℕ) : ℤ) : ℤ) : ℝ) / (L : ℝ) =
      2 * Real.pi * (k : ℝ) * (n : ℝ) / (L : ℝ) + (k : ℝ) * Real.pi := by
  have hLR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htwo : (2 : ℝ) * ((L / 2 : ℕ) : ℝ) = (L : ℝ) := by
    exact_mod_cast Nat.two_mul_div_two_of_even hEven
  rw [Int.cast_add, Int.cast_natCast]; field_simp; linear_combination (k : ℝ) * htwo

/-- Time half-period shift $c_{L, k}^{(1)}(n + L/2) = (-1)^k c_{L,k}^{(1)}(n)$ for even
$L \ge 1$. -/
theorem ccps1_add_half_period_right {L : ℕ} (hL : 1 ≤ L) (hEven : Even L) (k n : ℤ) :
    ccps1 L k (n + (L / 2 : ℕ)) = (-1 : ℝ) ^ k * ccps1 L k n := by
  rw [ccps1_def, ccps1_def, half_period_arg hL hEven, cos_add_int_mul_pi]; ring

/-- Frequency half-period shift $c_{L, k + L/2}^{(1)}(n) = (-1)^n c_{L,k}^{(1)}(n)$ for even
$L \ge 1$. -/
theorem ccps1_add_half_period_left {L : ℕ} (hL : 1 ≤ L) (hEven : Even L) (k n : ℤ) :
    ccps1 L (k + (L / 2 : ℕ)) n = (-1 : ℝ) ^ n * ccps1 L k n := by
  rw [ccps1_comm, ccps1_add_half_period_right hL hEven, ccps1_comm]

/-- Time half-period shift $c_{L, k}^{(2)}(n + L/2) = (-1)^k c_{L,k}^{(2)}(n)$ for even
$L \ge 3$. -/
theorem ccps2_add_half_period_right {L : ℕ} (hL : 3 ≤ L) (hEven : Even L) (k n : ℤ) :
    ccps2 L k (n + (L / 2 : ℕ)) = (-1 : ℝ) ^ k * ccps2 L k n := by
  rw [ccps2_of_three_le hL, ccps2_of_three_le hL, half_period_arg (by omega) hEven,
    sin_add_int_mul_pi]; ring

/-- Frequency half-period shift $c_{L, k + L/2}^{(2)}(n) = (-1)^n c_{L,k}^{(2)}(n)$ for even
$L \ge 3$. -/
theorem ccps2_add_half_period_left {L : ℕ} (hL : 3 ≤ L) (hEven : Even L) (k n : ℤ) :
    ccps2 L (k + (L / 2 : ℕ)) n = (-1 : ℝ) ^ n * ccps2 L k n := by
  rw [ccps2_comm_of_three_le hL, ccps2_add_half_period_right hL hEven, ccps2_comm_of_three_le hL]

/-- At $L = 2$ and $k = 1$, $c_{2,1}^{(2)}(n + 1) = (-1)^1 c_{2,1}^{(2)}(n)$ holds for all $n$. -/
theorem ccps2_two_one_add_one (n : ℤ) :
    ccps2 2 1 (n + 1) = (-1 : ℝ) ^ (1 : ℤ) * ccps2 2 1 n := by
  rw [ccps2_two, ccps2_two, zpow_add₀ (by norm_num)]; ring

/-- Boundary witness at $L = 2$, $k = 1$, $n = 1$:
$c_{2, 1 + 2/2}^{(2)}(1) \ne (-1)^1 c_{2,1}^{(2)}(1)$. -/
theorem ccps2_two_shift_freq_discrepancy :
    ccps2 2 (1 + 2 / 2) 1 ≠ (-1 : ℝ) ^ (1 : ℤ) * ccps2 2 1 1 := by
  rw [ccps2_two, ccps2_two]; norm_num

/-! ### Subsection IV-A.2: Even and odd symmetry -/

/-- Even time symmetry $c_{L,k}^{(1)}(L - n) = c_{L,k}^{(1)}(n)$ for $L \ge 1$. -/
theorem ccps1_sub_time {L : ℕ} (hL : 1 ≤ L) (k n : ℤ) :
    ccps1 L k ((L : ℤ) - n) = ccps1 L k n := by
  have hLR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ccps1_def, ccps1_def]; congr 1
  rw [show 2 * Real.pi * (k : ℝ) * ↑((L : ℤ) - n) / (L : ℝ) =
      -(2 * Real.pi * (k : ℝ) * (n : ℝ) / (L : ℝ) - (k : ℝ) * (2 * Real.pi)) by
        push_cast; field_simp; ring, Real.cos_neg, Real.cos_sub_int_mul_two_pi]

/-- Even frequency symmetry $c_{L,L-k}^{(1)}(n) = c_{L,k}^{(1)}(n)$ for $L \ge 1$. -/
theorem ccps1_sub_freq {L : ℕ} (hL : 1 ≤ L) (k n : ℤ) :
    ccps1 L ((L : ℤ) - k) n = ccps1 L k n := by
  rw [ccps1_comm, ccps1_sub_time hL, ccps1_comm]

/-- Odd time symmetry $c_{L,k}^{(2)}(L - n) = -c_{L,k}^{(2)}(n)$ for $L \ge 3$. -/
theorem ccps2_sub_time {L : ℕ} (hL : 3 ≤ L) (k n : ℤ) :
    ccps2 L k ((L : ℤ) - n) = -ccps2 L k n := by
  have hLR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ccps2_of_three_le hL, ccps2_of_three_le hL,
    show 2 * Real.pi * (k : ℝ) * ↑((L : ℤ) - n) / (L : ℝ) =
      -(2 * Real.pi * (k : ℝ) * (n : ℝ) / (L : ℝ) - (k : ℝ) * (2 * Real.pi)) by
        push_cast; field_simp; ring, Real.sin_neg, Real.sin_sub_int_mul_two_pi, mul_neg]

/-- Odd frequency symmetry $c_{L,L-k}^{(2)}(n) = -c_{L,k}^{(2)}(n)$ for $L \ge 3$. -/
theorem ccps2_sub_freq {L : ℕ} (hL : 3 ≤ L) (k n : ℤ) :
    ccps2 L ((L : ℤ) - k) n = -ccps2 L k n := by
  rw [ccps2_comm_of_three_le hL, ccps2_sub_time hL, ccps2_comm_of_three_le hL]

/-! ### Subsection IV-A.3: Exponential sums and $L$-point DFT of CCPS -/

/-- Character orthogonality sum $\sum_{n=0}^{L-1} S_{L,m}(n) = L$ if $L \mid m$ and $0$ otherwise
for $L \ge 1$. -/
theorem sum_range_dftAtom {L : ℕ} (hL : 1 ≤ L) (m : ℤ) :
    (∑ n ∈ Finset.range L, dftAtom L m (n : ℤ)) = if (L : ℤ) ∣ m then (L : ℂ) else 0 := by
  have hLC : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) / (L : ℂ))
  have hpow : (∑ n ∈ Finset.range L, dftAtom L m (n : ℤ)) = ∑ n ∈ Finset.range L, ζ ^ n :=
    Finset.sum_congr rfl fun n _ ↦ by
      rw [dftAtom_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hpow]
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      rw [show 2 * ↑Real.pi * Complex.I * ↑((L : ℤ) * q) / (L : ℂ) =
          (q : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hζ1]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1; rcases Complex.exp_eq_one_iff.mp h1 with ⟨q, hq⟩
      have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hq' := congr_arg (· * (L : ℂ)) hq
      rw [div_mul_cancel₀ _ hLC] at hq'
      have hmc : (m : ℂ) = ((L : ℤ) * q : ℂ) :=
        mul_left_cancel₀ h2piI (by push_cast; linear_combination hq')
      exact hdvd ⟨q, by exact_mod_cast hmc⟩
    have hζL : ζ ^ L = 1 := by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul,
        show (L : ℂ) * (2 * ↑Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) =
          (m : ℂ) * (2 * ↑Real.pi * Complex.I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [geom_sum_eq hζ_ne L, hζL, sub_self, zero_div]

private lemma sum_fin_dftAtom {L : ℕ} (hL : 1 ≤ L) (m : ℤ) :
    (∑ n : Fin L, dftAtom L m (n : ℤ)) = if (L : ℤ) ∣ m then (L : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ dftAtom L m (n : ℤ)) L, sum_range_dftAtom hL]

private lemma dvd_sub_iff_eq_of_lt {L a b : ℕ} (ha : a < L) (hb : b < L) :
    (L : ℤ) ∣ ((a : ℤ) - (b : ℤ)) ↔ b = a := by
  refine ⟨?_, fun h ↦ by subst h; simp⟩
  rintro ⟨q, hq⟩
  have haZ : (a : ℤ) < (L : ℤ) := by exact_mod_cast ha
  have hbZ : (b : ℤ) < (L : ℤ) := by exact_mod_cast hb
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq; omega

private lemma exp_neg_dft_eq_dftAtom (L : ℕ) (k n : ℤ) :
    Complex.exp (-(2 * ↑Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (L : ℂ))) =
      dftAtom L (-k) n := by
  rw [dftAtom_def]; congr 1; push_cast; ring

/-- Closed-form $L$-point DFT of $c_{L,l}^{(1)}$ for $L \ge 1$, $l \in \mathrm{ccpsIndexSet}(L)$,
and $k \in \mathrm{Fin}\ L$. -/
theorem dftAnalysis_ccps1Vec {L : ℕ} (hL : 1 ≤ L) {l : ℕ} (hl : l ∈ ccpsIndexSet L) (k : Fin L) :
    dftAnalysis L (ccps1Vec L L l) (k : ℤ) =
      if k.1 = l ∨ k.1 = L - l then (L : ℂ) else 0 := by
  have hterm : ∀ n : Fin L,
      ccps1Vec L L l n *
          Complex.exp (-(2 * ↑Real.pi * Complex.I * ((k : ℤ) : ℂ) * ((n : ℤ) : ℂ) / (L : ℂ))) =
        (ccpsScale L : ℂ) * (dftAtom L ((l : ℤ) - (k : ℤ)) (n : ℤ) +
          dftAtom L (((L : ℤ) - (l : ℤ)) - (k : ℤ)) (n : ℤ)) := fun n ↦ by
    rw [ccps1Vec_apply, ccps1_ofReal_eq_scale_mul_dftAtom_add hL, exp_neg_dft_eq_dftAtom,
      mul_assoc, add_mul, ← dftAtom_add_left, ← dftAtom_add_left]; rfl
  rw [dftAnalysis_def, Finset.sum_congr rfl fun n _ ↦ hterm n, ← Finset.mul_sum,
    Finset.sum_add_distrib, sum_fin_dftAtom hL, sum_fin_dftAtom hL]
  by_cases hL3 : 3 ≤ L
  · rcases pos_and_two_mul_lt_of_mem_strictCoprimeHalfSet
      (mem_strictCoprimeHalfSet_of_three_le hL3 hl) with ⟨_, h2l⟩
    have hlL : l < L := by omega
    rw [ccpsScale_of_three_le hL3, Complex.ofReal_one, one_mul,
      show (L : ℤ) - (l : ℤ) = ((L - l : ℕ) : ℤ) from (Int.ofNat_sub (le_of_lt hlL)).symm]
    simp only [dvd_sub_iff_eq_of_lt hlL k.2, dvd_sub_iff_eq_of_lt (by omega : L - l < L) k.2]
    split_ifs <;> first | omega | ring
  · rw [mem_ccpsIndexSet_iff] at hl; obtain rfl : l = 1 := by omega
    rcases (by omega : L = 1 ∨ L = 2) with rfl | rfl
    · rw [show k.1 = 0 by omega]; norm_num [ccpsScale_one]
    · rcases (by omega : k.1 = 0 ∨ k.1 = 1) with hk | hk <;> rw [hk] <;> norm_num [ccpsScale_two]

/-- Closed-form $L$-point DFT of $c_{L,l}^{(2)}$ for $L \ge 3$, $l \in \hat{U}_L$, and
$k \in \mathrm{Fin}\ L$. -/
theorem dftAnalysis_ccps2Vec {L : ℕ} (hL : 3 ≤ L) {l : ℕ} (hl : l ∈ strictCoprimeHalfSet L)
    (k : Fin L) :
    dftAnalysis L (ccps2Vec L L l) (k : ℤ) =
      if k.1 = l then -Complex.I * (L : ℂ)
      else if k.1 = L - l then Complex.I * (L : ℂ) else 0 := by
  have hterm : ∀ n : Fin L,
      ccps2Vec L L l n *
          Complex.exp (-(2 * ↑Real.pi * Complex.I * ((k : ℤ) : ℂ) * ((n : ℤ) : ℂ) / (L : ℂ))) =
        -Complex.I * (dftAtom L ((l : ℤ) - (k : ℤ)) (n : ℤ) -
          dftAtom L (((L : ℤ) - (l : ℤ)) - (k : ℤ)) (n : ℤ)) := fun n ↦ by
    rw [ccps2Vec_apply, ccps2_ofReal_eq_neg_I_mul_dftAtom_sub hL, exp_neg_dft_eq_dftAtom,
      mul_assoc, sub_mul, ← dftAtom_add_left, ← dftAtom_add_left]; rfl
  rcases pos_and_two_mul_lt_of_mem_strictCoprimeHalfSet hl with ⟨_, h2l⟩
  have hlL : l < L := by omega
  rw [dftAnalysis_def, Finset.sum_congr rfl fun n _ ↦ hterm n, ← Finset.mul_sum,
    Finset.sum_sub_distrib, sum_fin_dftAtom (by omega), sum_fin_dftAtom (by omega),
    show (L : ℤ) - (l : ℤ) = ((L - l : ℕ) : ℤ) from (Int.ofNat_sub (le_of_lt hlL)).symm]
  simp only [dvd_sub_iff_eq_of_lt hlL k.2, dvd_sub_iff_eq_of_lt (by omega : L - l < L) k.2]
  split_ifs <;> first | omega | ring

/-- Boundary DFT witness at $L = 1$: $C_{1,1}^{(2)}(0) = 1 \ne i$. -/
theorem dftAnalysis_ccps2Vec_one_discrepancy :
    dftAnalysis 1 (ccps2Vec 1 1 1) 0 = 1 ∧ dftAnalysis 1 (ccps2Vec 1 1 1) 0 ≠ Complex.I := by
  have heval : dftAnalysis 1 (ccps2Vec 1 1 1) 0 = 1 := by rw [dftAnalysis_def]; simp
  refine ⟨heval, fun h ↦ ?_⟩
  have hre := congr_arg Complex.re (heval.symm.trans h); norm_num at hre

/-- Boundary DFT witness at $L = 2$: $C_{2,1}^{(2)}(1) = 2 \ne -2i$. -/
theorem dftAnalysis_ccps2Vec_two_discrepancy :
    dftAnalysis 2 (ccps2Vec 2 2 1) 1 = 2 ∧
      dftAnalysis 2 (ccps2Vec 2 2 1) 1 ≠ -Complex.I * 2 := by
  have heq : ccps2Vec 2 2 1 = ccps1Vec 2 2 1 := by
    ext n; rw [ccps2Vec_apply, ccps1Vec_apply, ccps1_two_one, ccps2_two]
  have heval : dftAnalysis 2 (ccps2Vec 2 2 1) 1 = 2 := by
    rw [heq, show (1 : ℤ) = ((⟨1, by omega⟩ : Fin 2) : ℤ) from rfl,
      dftAnalysis_ccps1Vec (by omega) (by simp) ⟨1, by omega⟩]; simp
  refine ⟨heval, fun h ↦ ?_⟩
  have hre := congr_arg Complex.re (heval.symm.trans h); norm_num at hre

/-! ### Subsection IV-A.4 (part 1): Zero sum and frequency-domain Parseval energy -/

/-- Zero-sum property $\sum_{n : \mathrm{Fin}\ L} c_{L,l}^{(1)}(n) = 0$ for $L \ge 2$ and
$l \in \mathrm{ccpsIndexSet}(L)$. -/
theorem sum_fin_ccps1_eq_zero {L : ℕ} (hL : 2 ≤ L) {l : ℕ} (hl : l ∈ ccpsIndexSet L) :
    (∑ n : Fin L, ccps1 L l (n : ℤ)) = 0 := by
  have hdft := dftAnalysis_ccps1Vec (by omega) hl ⟨0, by omega⟩
  have hl_bounds : 1 ≤ l ∧ l < L := by
    rcases mem_ccpsIndexSet_iff.mp hl with ⟨_, rfl⟩ | ⟨_, hl'⟩
    · omega
    · rcases pos_and_two_mul_lt_of_mem_strictCoprimeHalfSet hl' with ⟨_, _⟩; omega
  simp only [show ¬ ((0 : ℕ) = l ∨ (0 : ℕ) = L - l) by omega, ↓reduceIte] at hdft
  have hdft0 : dftAnalysis L (ccps1Vec L L l) ((⟨0, by omega⟩ : Fin L) : ℤ) =
      ((∑ n : Fin L, ccps1 L l (n : ℤ) : ℝ) : ℂ) := by rw [dftAnalysis_def]; simp
  exact Complex.ofReal_eq_zero.mp (hdft0.symm.trans hdft)

/-- Range-sum form $\sum_{n=0}^{L-1} c_{L,l}^{(1)}(n) = 0$ for $L \ge 2$ and
$l \in \mathrm{ccpsIndexSet}(L)$. -/
theorem sum_range_ccps1_eq_zero {L : ℕ} (hL : 2 ≤ L) {l : ℕ} (hl : l ∈ ccpsIndexSet L) :
    (∑ n ∈ Finset.range L, ccps1 L l (n : ℤ)) = 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ ccps1 L l (n : ℤ)) L, sum_fin_ccps1_eq_zero hL hl]

/-- Zero-sum property $\sum_{n : \mathrm{Fin}\ L} c_{L,l}^{(2)}(n) = 0$ for $L \ge 2$ and
$l \in \mathrm{ccpsIndexSet}(L)$. -/
theorem sum_fin_ccps2_eq_zero {L : ℕ} (hL : 2 ≤ L) {l : ℕ} (hl : l ∈ ccpsIndexSet L) :
    (∑ n : Fin L, ccps2 L l (n : ℤ)) = 0 := by
  by_cases hL3 : 3 ≤ L
  · have hl' := mem_strictCoprimeHalfSet_of_three_le hL3 hl
    rcases pos_and_two_mul_lt_of_mem_strictCoprimeHalfSet hl' with ⟨_, _⟩
    have hdft := dftAnalysis_ccps2Vec hL3 hl' ⟨0, by omega⟩
    simp only [show (0 : ℕ) ≠ l by omega, show (0 : ℕ) ≠ L - l by omega, ↓reduceIte] at hdft
    have hdft0 : dftAnalysis L (ccps2Vec L L l) ((⟨0, by omega⟩ : Fin L) : ℤ) =
        ((∑ n : Fin L, ccps2 L l (n : ℤ) : ℝ) : ℂ) := by rw [dftAnalysis_def]; simp
    exact Complex.ofReal_eq_zero.mp (hdft0.symm.trans hdft)
  · obtain rfl : L = 2 := by omega
    simp_rw [fun n : Fin 2 ↦ (ccps1_eq_ccps2_of_le_two (by omega) (by omega) hl (n : ℤ)).symm]
    exact sum_fin_ccps1_eq_zero (by omega) hl

/-- Range-sum form $\sum_{n=0}^{L-1} c_{L,l}^{(2)}(n) = 0$ for $L \ge 2$ and
$l \in \mathrm{ccpsIndexSet}(L)$. -/
theorem sum_range_ccps2_eq_zero {L : ℕ} (hL : 2 ≤ L) {l : ℕ} (hl : l ∈ ccpsIndexSet L) :
    (∑ n ∈ Finset.range L, ccps2 L l (n : ℤ)) = 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ ccps2 L l (n : ℤ)) L, sum_fin_ccps2_eq_zero hL hl]

private lemma sum_fin_pair_spikes {L : ℕ} {k₁ k₂ : Fin L} (hne : k₁ ≠ k₂) {f : Fin L → ℝ}
    {v : ℝ} (hf : ∀ k, f k = if k ∈ ({k₁, k₂} : Finset (Fin L)) then v else 0) :
    (∑ k : Fin L, f k) = 2 * v := by
  simp_rw [hf]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_pair hne]
  simp [two_mul]

/-- Frequency-domain energy $\frac{1}{L} \sum_{k=0}^{L-1} |C_{L,l}^{(1)}(k)|^2 = 2 L M(L)$ for
$L \ge 1$ and $l \in \mathrm{ccpsIndexSet}(L)$. -/
theorem inv_mul_sum_norm_dftAnalysis_ccps1Vec_sq {L : ℕ} (hL : 1 ≤ L) {l : ℕ}
    (hl : l ∈ ccpsIndexSet L) :
    (L : ℝ)⁻¹ * (∑ k : Fin L, ‖dftAnalysis L (ccps1Vec L L l) (k : ℤ)‖ ^ 2) =
      2 * (L : ℝ) * ccpsScale L := by
  have hLR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hL3 : 3 ≤ L
  · rcases pos_and_two_mul_lt_of_mem_strictCoprimeHalfSet
      (mem_strictCoprimeHalfSet_of_three_le hL3 hl) with ⟨_, h2l⟩
    let k₁ : Fin L := ⟨l, by omega⟩; let k₂ : Fin L := ⟨L - l, by omega⟩
    have hne : k₁ ≠ k₂ := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [k₁, k₂] at hv; omega
    have hsum := sum_fin_pair_spikes hne (v := (L : ℝ) ^ 2)
      (f := fun k ↦ ‖dftAnalysis L (ccps1Vec L L l) (k : ℤ)‖ ^ 2) fun k ↦ by
        rw [dftAnalysis_ccps1Vec hL hl k]
        have hiff : (k.1 = l ∨ k.1 = L - l) ↔ k ∈ ({k₁, k₂} : Finset (Fin L)) := by
          simp [Fin.ext_iff, k₁, k₂]
        by_cases hk : k.1 = l ∨ k.1 = L - l
        · simp only [hk, hiff.mp hk, ↓reduceIte, Complex.norm_natCast]
        · simp only [hk, mt hiff.mpr hk, ↓reduceIte, norm_zero]; norm_num
    rw [hsum, ccpsScale_of_three_le hL3]; field_simp
  · rw [mem_ccpsIndexSet_iff] at hl; obtain rfl : l = 1 := by omega
    rcases (by omega : L = 1 ∨ L = 2) with rfl | rfl
    · rw [Fin.sum_univ_one, dftAnalysis_ccps1Vec (by omega) (by simp) 0]; simp
    · rw [Fin.sum_univ_two, dftAnalysis_ccps1Vec (by omega) (by simp) 0,
        dftAnalysis_ccps1Vec (by omega) (by simp) 1]; simp; norm_num

/-- Frequency-domain energy $\frac{1}{L} \sum_{k=0}^{L-1} |C_{L,l}^{(2)}(k)|^2 = 2 L M(L)$ for
$L \ge 1$ and $l \in \mathrm{ccpsIndexSet}(L)$. -/
theorem inv_mul_sum_norm_dftAnalysis_ccps2Vec_sq {L : ℕ} (hL : 1 ≤ L) {l : ℕ}
    (hl : l ∈ ccpsIndexSet L) :
    (L : ℝ)⁻¹ * (∑ k : Fin L, ‖dftAnalysis L (ccps2Vec L L l) (k : ℤ)‖ ^ 2) =
      2 * (L : ℝ) * ccpsScale L := by
  have hLR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hL3 : 3 ≤ L
  · have hl' := mem_strictCoprimeHalfSet_of_three_le hL3 hl
    rcases pos_and_two_mul_lt_of_mem_strictCoprimeHalfSet hl' with ⟨_, h2l⟩
    let k₁ : Fin L := ⟨l, by omega⟩; let k₂ : Fin L := ⟨L - l, by omega⟩
    have hne : k₁ ≠ k₂ := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [k₁, k₂] at hv; omega
    have hsum := sum_fin_pair_spikes hne (v := (L : ℝ) ^ 2)
      (f := fun k ↦ ‖dftAnalysis L (ccps2Vec L L l) (k : ℤ)‖ ^ 2) fun k ↦ by
        rw [dftAnalysis_ccps2Vec hL3 hl' k]
        by_cases h1 : k.1 = l
        · have hm : k ∈ ({k₁, k₂} : Finset (Fin L)) :=
            Finset.mem_insert.mpr (Or.inl (Fin.ext h1))
          rw [ite_eq_left h1, ite_eq_left hm]; simp
        · by_cases h2 : k.1 = L - l
          · have hm : k ∈ ({k₁, k₂} : Finset (Fin L)) :=
              Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h2)))
            rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left hm]; simp
          · have hm : k ∉ ({k₁, k₂} : Finset (Fin L)) := by
              intro hc; rcases Finset.mem_insert.mp hc with rfl | hs
              · exact h1 rfl
              · rw [Finset.mem_singleton.mp hs] at h2; exact h2 rfl
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hm]; norm_num
    rw [hsum, ccpsScale_of_three_le hL3]; field_simp
  · have hvec : ccps2Vec L L l = ccps1Vec L L l := by
      ext n; rw [ccps2Vec_apply, ccps1Vec_apply, ccps1_eq_ccps2_of_le_two hL (by omega) hl]
    rw [hvec]; exact inv_mul_sum_norm_dftAnalysis_ccps1Vec_sq hL hl

/-! ### Subsection IV-A.5 and Appendix: Cross-period shift orthogonality -/

private lemma coprime_div_lcm {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) :
    Nat.Coprime (Nat.lcm L₁ L₂ / L₁) (Nat.lcm L₁ L₂ / L₂) := by
  set L := Nat.lcm L₁ L₂; set d₁ := L / L₁; set d₂ := L / L₂; set g := Nat.gcd d₁ d₂
  have hLpos : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hd₁ : L₁ * d₁ = L := Nat.mul_div_cancel' (Nat.dvd_lcm_left L₁ L₂)
  have hd₂ : L₂ * d₂ = L := Nat.mul_div_cancel' (Nat.dvd_lcm_right L₁ L₂)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ (by nlinarith)
  rcases Nat.gcd_dvd_left d₁ d₂ with ⟨q₁, hq₁⟩
  rcases Nat.gcd_dvd_right d₁ d₂ with ⟨q₂, hq₂⟩
  have hLg : (L₁ * q₁) * g = L := by rw [← hd₁, hq₁]; ring
  have hcommon : L₁ * q₁ = L₂ * q₂ :=
    Nat.eq_of_mul_eq_mul_right hg_pos (by rw [hLg, ← hd₂, hq₂]; ring)
  have hle : L ≤ L₁ * q₁ := Nat.le_of_dvd (by nlinarith) (Nat.lcm_dvd ⟨q₁, rfl⟩ ⟨q₂, hcommon⟩)
  nlinarith

private lemma dvd_factor_eq_one {L L₁ L₂ k₁ k₂ d₁ d₂ : ℕ} (hd₁ : L₁ * d₁ = L) (hd₂ : L₂ * d₂ = L)
    (hcop : Nat.Coprime d₁ d₂) (hc₂ : Nat.Coprime k₂ L₂) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hdvd : (L : ℤ) ∣ ((k₁ * d₁ : ℕ) : ℤ) + s * ((k₂ * d₂ : ℕ) : ℤ)) : d₁ = 1 := by
  have hd₁_L₂ : d₁ ∣ L₂ := hcop.dvd_of_dvd_mul_right ⟨L₁, by linarith⟩
  have h1 : (d₁ : ℤ) ∣ ((k₁ * d₁ : ℕ) : ℤ) + s * ((k₂ * d₂ : ℕ) : ℤ) :=
    dvd_trans ⟨L₁, by rw [← hd₁]; push_cast; ring⟩ hdvd
  have h3 : (d₁ : ℤ) ∣ s * ((k₂ * d₂ : ℕ) : ℤ) :=
    (dvd_add_right ⟨(k₁ : ℤ), by push_cast; ring⟩).mp h1
  have h4 : (d₁ : ℤ) ∣ ((k₂ * d₂ : ℕ) : ℤ) := by rcases hs with rfl | rfl <;> simpa using h3
  exact Nat.eq_one_of_dvd_coprimes hc₂ (hcop.dvd_of_dvd_mul_right (Int.ofNat_dvd.mp h4)) hd₁_L₂

private lemma eq_of_lcm_dvd_pm {L₁ L₂ k₁ k₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    (hc₁ : Nat.Coprime k₁ L₁) (hc₂ : Nat.Coprime k₂ L₂) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hdvd : (Nat.lcm L₁ L₂ : ℤ) ∣
      ((k₁ * (Nat.lcm L₁ L₂ / L₁) : ℕ) : ℤ) + s * ((k₂ * (Nat.lcm L₁ L₂ / L₂) : ℕ) : ℤ)) :
    L₁ = L₂ := by
  have hd₁ := Nat.mul_div_cancel' (Nat.dvd_lcm_left L₁ L₂)
  have hd₂ := Nat.mul_div_cancel' (Nat.dvd_lcm_right L₁ L₂)
  have hcop := coprime_div_lcm hL₁ hL₂
  have h1 := dvd_factor_eq_one hd₁ hd₂ hcop hc₂ hs hdvd
  have hdvd' : (Nat.lcm L₁ L₂ : ℤ) ∣
      ((k₂ * (Nat.lcm L₁ L₂ / L₂) : ℕ) : ℤ) + s * ((k₁ * (Nat.lcm L₁ L₂ / L₁) : ℕ) : ℤ) := by
    rcases hs with rfl | rfl
    · convert hdvd using 1; ring
    · exact dvd_neg.mp (by convert hdvd using 1; ring)
  have h2 := dvd_factor_eq_one hd₂ hd₁ hcop.symm hc₁ hs hdvd'
  nlinarith

private lemma sum_range_dftAtom_mul_shifted {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    (m₁ m₂ l₁ l₂ : ℤ) :
    (∑ n ∈ Finset.range (Nat.lcm L₁ L₂),
        dftAtom L₁ m₁ ((n : ℤ) - l₁) * dftAtom L₂ m₂ ((n : ℤ) - l₂)) =
      dftAtom L₁ (-m₁) l₁ * dftAtom L₂ (-m₂) l₂ *
        if (Nat.lcm L₁ L₂ : ℤ) ∣
            m₁ * ((Nat.lcm L₁ L₂ / L₁ : ℕ) : ℤ) + m₂ * ((Nat.lcm L₁ L₂ / L₂ : ℕ) : ℤ)
        then (Nat.lcm L₁ L₂ : ℂ) else 0 := by
  set L := Nat.lcm L₁ L₂; set d₁ := L / L₁; set d₂ := L / L₂
  have hLpos : 1 ≤ L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hd₁ : L₁ * d₁ = L := Nat.mul_div_cancel' (Nat.dvd_lcm_left L₁ L₂)
  have hd₂ : L₂ * d₂ = L := Nat.mul_div_cancel' (Nat.dvd_lcm_right L₁ L₂)
  have hd₁_ne : d₁ ≠ 0 := fun h ↦ by rw [h, mul_zero] at hd₁; omega
  have hd₂_ne : d₂ ≠ 0 := fun h ↦ by rw [h, mul_zero] at hd₂; omega
  have hterm : ∀ n : ℕ, dftAtom L₁ m₁ ((n : ℤ) - l₁) * dftAtom L₂ m₂ ((n : ℤ) - l₂) =
      dftAtom L₁ (-m₁) l₁ * dftAtom L₂ (-m₂) l₂ *
        dftAtom L (m₁ * (d₁ : ℤ) + m₂ * (d₂ : ℤ)) (n : ℤ) := fun n ↦ by
    rw [dftAtom_sub_right, dftAtom_sub_right, dftAtom_scale_period hd₁_ne m₁ (n : ℤ),
      dftAtom_scale_period hd₂_ne m₂ (n : ℤ), hd₁, hd₂, dftAtom_add_left]; ring
  rw [Finset.sum_congr rfl fun n _ ↦ hterm n, ← Finset.mul_sum, sum_range_dftAtom hLpos]

private lemma not_lcm_dvd_add {L₁ L₂ k₁ k₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL₂ : 3 ≤ L₂)
    (hk₁ : k₁ ∈ ccpsIndexSet L₁) (hk₂ : k₂ ∈ ccpsIndexSet L₂) :
    ¬ ((Nat.lcm L₁ L₂ : ℤ) ∣
      (k₁ : ℤ) * ((Nat.lcm L₁ L₂ / L₁ : ℕ) : ℤ) + (k₂ : ℤ) * ((Nat.lcm L₁ L₂ / L₂ : ℕ) : ℤ)) := by
  intro hdvd
  have hdvd_nat : (Nat.lcm L₁ L₂ : ℤ) ∣
      ((k₁ * (Nat.lcm L₁ L₂ / L₁) : ℕ) : ℤ) + 1 * ((k₂ * (Nat.lcm L₁ L₂ / L₂) : ℕ) : ℤ) := by
    convert hdvd using 1; push_cast; ring
  obtain rfl : L₁ = L₂ := eq_of_lcm_dvd_pm hL₁ (by omega) (coprime_of_mem_ccpsIndexSet hk₁)
    (coprime_of_mem_ccpsIndexSet hk₂) (Or.inl rfl) hdvd_nat
  rw [Nat.lcm_self, Nat.div_self (by omega)] at hdvd
  rcases pos_and_two_mul_lt_of_mem_strictCoprimeHalfSet
    (mem_strictCoprimeHalfSet_of_three_le hL₂ hk₁) with ⟨_, _⟩
  rcases pos_and_two_mul_lt_of_mem_strictCoprimeHalfSet
    (mem_strictCoprimeHalfSet_of_three_le hL₂ hk₂) with ⟨_, _⟩
  have hsum : (L₁ : ℤ) ∣ ((k₁ + k₂ : ℕ) : ℤ) := by convert hdvd using 1; push_cast; ring
  have hle : L₁ ≤ k₁ + k₂ := Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp hsum)
  omega

private lemma lcm_dvd_sub_iff {L₁ L₂ k₁ k₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL₂ : 3 ≤ L₂)
    (hk₁ : k₁ ∈ ccpsIndexSet L₁) (hk₂ : k₂ ∈ ccpsIndexSet L₂) :
    ((Nat.lcm L₁ L₂ : ℤ) ∣
      (k₁ : ℤ) * ((Nat.lcm L₁ L₂ / L₁ : ℕ) : ℤ) +
        -(k₂ : ℤ) * ((Nat.lcm L₁ L₂ / L₂ : ℕ) : ℤ)) ↔ L₁ = L₂ ∧ k₁ = k₂ := by
  refine ⟨fun hdvd ↦ ?_, ?_⟩
  · have hdvd_nat : (Nat.lcm L₁ L₂ : ℤ) ∣
        ((k₁ * (Nat.lcm L₁ L₂ / L₁) : ℕ) : ℤ) + (-1) * ((k₂ * (Nat.lcm L₁ L₂ / L₂) : ℕ) : ℤ) := by
      convert hdvd using 1; push_cast; ring
    obtain rfl : L₁ = L₂ := eq_of_lcm_dvd_pm hL₁ (by omega) (coprime_of_mem_ccpsIndexSet hk₁)
      (coprime_of_mem_ccpsIndexSet hk₂) (Or.inr rfl) hdvd_nat
    rw [Nat.lcm_self, Nat.div_self (by omega)] at hdvd
    rcases pos_and_two_mul_lt_of_mem_strictCoprimeHalfSet
      (mem_strictCoprimeHalfSet_of_three_le hL₂ hk₁) with ⟨_, _⟩
    rcases pos_and_two_mul_lt_of_mem_strictCoprimeHalfSet
      (mem_strictCoprimeHalfSet_of_three_le hL₂ hk₂) with ⟨_, _⟩
    have hsub : (L₁ : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ)) := by convert hdvd using 1; push_cast; ring
    exact ⟨rfl, ((dvd_sub_iff_eq_of_lt (by omega) (by omega)).mp hsub).symm⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨0, by ring⟩

private lemma sum_bilinear_dftAtom {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL₂ : 3 ≤ L₂) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ∈ ccpsIndexSet L₁) (hk₂ : k₂ ∈ ccpsIndexSet L₂) (a₁ b₁ a₂ b₂ : ℂ) (l₁ l₂ : ℤ) :
    (∑ n ∈ Finset.range (Nat.lcm L₁ L₂),
        (a₁ * dftAtom L₁ k₁ ((n : ℤ) - l₁) + b₁ * dftAtom L₁ (-(k₁ : ℤ)) ((n : ℤ) - l₁)) *
          (a₂ * dftAtom L₂ k₂ ((n : ℤ) - l₂) + b₂ * dftAtom L₂ (-(k₂ : ℤ)) ((n : ℤ) - l₂))) =
      if L₁ = L₂ ∧ k₁ = k₂ then
        (L₁ : ℂ) * (a₁ * b₂ * dftAtom L₁ (-(k₁ : ℤ)) (l₁ - l₂) +
          b₁ * a₂ * dftAtom L₁ (k₁ : ℤ) (l₁ - l₂))
      else 0 := by
  have hexp : ∀ n : ℕ,
      (a₁ * dftAtom L₁ k₁ ((n : ℤ) - l₁) + b₁ * dftAtom L₁ (-(k₁ : ℤ)) ((n : ℤ) - l₁)) *
        (a₂ * dftAtom L₂ k₂ ((n : ℤ) - l₂) + b₂ * dftAtom L₂ (-(k₂ : ℤ)) ((n : ℤ) - l₂)) =
      a₁ * a₂ * (dftAtom L₁ k₁ ((n : ℤ) - l₁) * dftAtom L₂ k₂ ((n : ℤ) - l₂)) +
      a₁ * b₂ * (dftAtom L₁ k₁ ((n : ℤ) - l₁) * dftAtom L₂ (-(k₂ : ℤ)) ((n : ℤ) - l₂)) +
      b₁ * a₂ * (dftAtom L₁ (-(k₁ : ℤ)) ((n : ℤ) - l₁) * dftAtom L₂ k₂ ((n : ℤ) - l₂)) +
      b₁ * b₂ * (dftAtom L₁ (-(k₁ : ℤ)) ((n : ℤ) - l₁) * dftAtom L₂ (-(k₂ : ℤ)) ((n : ℤ) - l₂)) :=
    fun _ ↦ by ring
  have h1 := not_lcm_dvd_add hL₁ hL₂ hk₁ hk₂
  have h4 : ¬ ((Nat.lcm L₁ L₂ : ℤ) ∣
      -(k₁ : ℤ) * ((Nat.lcm L₁ L₂ / L₁ : ℕ) : ℤ) +
        -(k₂ : ℤ) * ((Nat.lcm L₁ L₂ / L₂ : ℕ) : ℤ)) := fun h ↦
    h1 (dvd_neg.mp (by convert h using 1; ring))
  have h2 := lcm_dvd_sub_iff hL₁ hL₂ hk₁ hk₂
  have h3 : ((Nat.lcm L₁ L₂ : ℤ) ∣
      -(k₁ : ℤ) * ((Nat.lcm L₁ L₂ / L₁ : ℕ) : ℤ) +
        (k₂ : ℤ) * ((Nat.lcm L₁ L₂ / L₂ : ℕ) : ℤ)) ↔ L₁ = L₂ ∧ k₁ = k₂ := by
    rw [← dvd_neg, show -(-(k₁ : ℤ) * ((Nat.lcm L₁ L₂ / L₁ : ℕ) : ℤ) +
        (k₂ : ℤ) * ((Nat.lcm L₁ L₂ / L₂ : ℕ) : ℤ)) =
      (k₁ : ℤ) * ((Nat.lcm L₁ L₂ / L₁ : ℕ) : ℤ) +
        -(k₂ : ℤ) * ((Nat.lcm L₁ L₂ / L₂ : ℕ) : ℤ) by ring, h2]
  rw [Finset.sum_congr rfl fun n _ ↦ hexp n, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_range_dftAtom_mul_shifted hL₁ (by omega), sum_range_dftAtom_mul_shifted hL₁ (by omega),
    sum_range_dftAtom_mul_shifted hL₁ (by omega), sum_range_dftAtom_mul_shifted hL₁ (by omega)]
  simp only [h1, h4, h2, h3, ↓reduceIte, mul_zero, zero_add, add_zero, neg_neg]
  split_ifs with hcond
  · rcases hcond with ⟨rfl, rfl⟩
    rw [Nat.lcm_self,
      show dftAtom L₁ (-(k₁ : ℤ)) l₁ * dftAtom L₁ (k₁ : ℤ) l₂ =
        dftAtom L₁ (-(k₁ : ℤ)) (l₁ - l₂) by
          rw [dftAtom_def, dftAtom_def, dftAtom_def, ← Complex.exp_add]; congr 1; push_cast; ring,
      show dftAtom L₁ (k₁ : ℤ) l₁ * dftAtom L₁ (-(k₁ : ℤ)) l₂ =
        dftAtom L₁ (k₁ : ℤ) (l₁ - l₂) by
          rw [dftAtom_def, dftAtom_def, dftAtom_def, ← Complex.exp_add]; congr 1; push_cast; ring]
    ring
  · ring

private lemma dftAtom_pair_eq_two_cos (L k : ℕ) (l₁ l₂ : ℤ) :
    dftAtom L (-(k : ℤ)) (l₁ - l₂) + dftAtom L (k : ℤ) (l₁ - l₂) =
      2 * Complex.cos (2 * ↑Real.pi * (k : ℂ) * ((l₁ : ℂ) - (l₂ : ℂ)) / (L : ℂ)) := by
  rw [Complex.two_cos, dftAtom_def, dftAtom_def, add_comm]; congr 1 <;> (congr 1; push_cast; ring)

private lemma dftAtom_pair_eq_two_sin (L k : ℕ) (l₁ l₂ : ℤ) :
    Complex.I * dftAtom L (-(k : ℤ)) (l₁ - l₂) - Complex.I * dftAtom L (k : ℤ) (l₁ - l₂) =
      2 * Complex.sin (2 * ↑Real.pi * (k : ℂ) * ((l₁ : ℂ) - (l₂ : ℂ)) / (L : ℂ)) := by
  rw [Complex.two_sin, dftAtom_def, dftAtom_def,
    show 2 * ↑Real.pi * (k : ℂ) * ((l₁ : ℂ) - (l₂ : ℂ)) / (L : ℂ) * Complex.I =
      2 * ↑Real.pi * Complex.I * ((k : ℤ) : ℂ) * ((l₁ - l₂ : ℤ) : ℂ) / (L : ℂ) by push_cast; ring,
    show -(2 * ↑Real.pi * (k : ℂ) * ((l₁ : ℂ) - (l₂ : ℂ)) / (L : ℂ)) * Complex.I =
      2 * ↑Real.pi * Complex.I * ↑(-(k : ℤ)) * ((l₁ - l₂ : ℤ) : ℂ) / (L : ℂ) by push_cast; ring]
  ring

private lemma sum_ccps1_mul_ccps1_of_three_le_right {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL₂ : 3 ≤ L₂)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ ccpsIndexSet L₁) (hk₂ : k₂ ∈ ccpsIndexSet L₂) (l₁ l₂ : ℤ) :
    (∑ n ∈ Finset.range (Nat.lcm L₁ L₂),
        ccps1 L₁ k₁ ((n : ℤ) - l₁) * ccps1 L₂ k₂ ((n : ℤ) - l₂)) =
      if L₁ = L₂ ∧ k₁ = k₂ then
        2 * (Nat.lcm L₁ L₂ : ℝ) * ccpsScale L₁ *
          Real.cos (2 * Real.pi * (k₁ : ℝ) * ((l₁ - l₂ : ℤ) : ℝ) / (L₁ : ℝ))
      else 0 := by
  refine Complex.ofReal_injective ?_
  have hterm : ∀ n : ℕ, ((ccps1 L₁ k₁ ((n : ℤ) - l₁) * ccps1 L₂ k₂ ((n : ℤ) - l₂) : ℝ) : ℂ) =
      ((ccpsScale L₁ : ℂ) * dftAtom L₁ k₁ ((n : ℤ) - l₁) +
          (ccpsScale L₁ : ℂ) * dftAtom L₁ (-(k₁ : ℤ)) ((n : ℤ) - l₁)) *
        ((ccpsScale L₂ : ℂ) * dftAtom L₂ k₂ ((n : ℤ) - l₂) +
          (ccpsScale L₂ : ℂ) * dftAtom L₂ (-(k₂ : ℤ)) ((n : ℤ) - l₂)) := fun n ↦ by
    rw [Complex.ofReal_mul, ccps1_ofReal_eq_scale_mul_dftAtom_add_neg,
      ccps1_ofReal_eq_scale_mul_dftAtom_add_neg]; ring
  rw [Complex.ofReal_sum, Finset.sum_congr rfl fun n _ ↦ hterm n,
    sum_bilinear_dftAtom hL₁ hL₂ hk₁ hk₂]
  split_ifs with hcond
  · rcases hcond with ⟨rfl, rfl⟩
    rw [Nat.lcm_self, ccpsScale_of_three_le hL₂]; push_cast
    linear_combination (L₁ : ℂ) * dftAtom_pair_eq_two_cos L₁ k₁ l₁ l₂
  · simp

/-- Cross-period shift orthogonality for $c^{(1)}$ over $L = \mathrm{lcm}(L_1, L_2)$. -/
theorem sum_ccps1_mul_ccps1 {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ∈ ccpsIndexSet L₁) (hk₂ : k₂ ∈ ccpsIndexSet L₂) (l₁ l₂ : ℤ) :
    (∑ n ∈ Finset.range (Nat.lcm L₁ L₂),
        ccps1 L₁ k₁ ((n : ℤ) - l₁) * ccps1 L₂ k₂ ((n : ℤ) - l₂)) =
      if L₁ = L₂ ∧ k₁ = k₂ then
        2 * (Nat.lcm L₁ L₂ : ℝ) * ccpsScale L₁ *
          Real.cos (2 * Real.pi * (k₁ : ℝ) * ((l₁ - l₂ : ℤ) : ℝ) / (L₁ : ℝ))
      else 0 := by
  by_cases h₂3 : 3 ≤ L₂
  · exact sum_ccps1_mul_ccps1_of_three_le_right hL₁ h₂3 hk₁ hk₂ l₁ l₂
  · by_cases h₁3 : 3 ≤ L₁
    · have hne : L₁ ≠ L₂ := by omega
      rw [Nat.lcm_comm, Finset.sum_congr rfl fun n _ ↦ mul_comm _ _,
        sum_ccps1_mul_ccps1_of_three_le_right hL₂ h₁3 hk₂ hk₁ l₂ l₁]; simp [hne, hne.symm]
    · rw [mem_ccpsIndexSet_iff] at hk₁ hk₂
      obtain rfl : k₁ = 1 := by omega
      obtain rfl : k₂ = 1 := by omega
      have hneg1 : ∀ m : ℤ, (-1 : ℝ) ^ ((1 : ℤ) - m) = -((-1 : ℝ) ^ m) := fun m ↦ by
        rw [sub_eq_add_neg, zpow_add₀ (by norm_num), neg_one_zpow_neg]; ring
      rcases (by omega : L₁ = 1 ∨ L₁ = 2) with rfl | rfl <;>
        rcases (by omega : L₂ = 1 ∨ L₂ = 2) with rfl | rfl
      · simp only [Nat.lcm_self, and_self, ↓reduceIte, Finset.range_one, Finset.sum_singleton,
          ccps1_one, ccpsScale_one]
        rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) * ((l₁ - l₂ : ℤ) : ℝ) / ((1 : ℕ) : ℝ) =
            0 + ((l₁ - l₂ : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.cos_zero]; norm_num
      · change (∑ n ∈ Finset.range 2, ccps1 1 1 ((n : ℤ) - l₁) * ccps1 2 1 ((n : ℤ) - l₂)) = _
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.cast_zero, Nat.cast_one, zero_sub, ccps1_one, ccps1_two_one,
          Nat.reduceEqDiff, false_and, ↓reduceIte, neg_one_zpow_neg, hneg1]; ring
      · change (∑ n ∈ Finset.range 2, ccps1 2 1 ((n : ℤ) - l₁) * ccps1 1 1 ((n : ℤ) - l₂)) = _
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.cast_zero, Nat.cast_one, zero_sub, ccps1_one, ccps1_two_one,
          Nat.reduceEqDiff, false_and, ↓reduceIte, neg_one_zpow_neg, hneg1]; ring
      · have hcos2 : Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * ((l₁ - l₂ : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) =
            (-1 : ℝ) ^ l₁ * (-1 : ℝ) ^ l₂ := by
          rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) * ((l₁ - l₂ : ℤ) : ℝ) / ((2 : ℕ) : ℝ) =
              0 + ((l₁ - l₂ : ℤ) : ℝ) * Real.pi by push_cast; ring,
            cos_add_int_mul_pi, Real.cos_zero, mul_one, sub_eq_add_neg, zpow_add₀ (by norm_num),
            neg_one_zpow_neg]
        rw [hcos2, Nat.lcm_self, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [and_self, ↓reduceIte, ccpsScale_two, Nat.cast_zero, Nat.cast_one, zero_sub,
          ccps1_two_one, neg_one_zpow_neg, hneg1]; ring

/-- Cross-type shift orthogonality between $c^{(1)}$ and $c^{(2)}$ for $L_1 \ge 1$, $L_2 \ge 3$. -/
theorem sum_ccps1_mul_ccps2 {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL₂ : 3 ≤ L₂) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ∈ ccpsIndexSet L₁) (hk₂ : k₂ ∈ ccpsIndexSet L₂) (l₁ l₂ : ℤ) :
    (∑ n ∈ Finset.range (Nat.lcm L₁ L₂),
        ccps1 L₁ k₁ ((n : ℤ) - l₁) * ccps2 L₂ k₂ ((n : ℤ) - l₂)) =
      if L₁ = L₂ ∧ k₁ = k₂ then
        2 * (Nat.lcm L₁ L₂ : ℝ) *
          Real.sin (2 * Real.pi * (k₁ : ℝ) * ((l₁ - l₂ : ℤ) : ℝ) / (L₁ : ℝ))
      else 0 := by
  refine Complex.ofReal_injective ?_
  have hterm : ∀ n : ℕ, ((ccps1 L₁ k₁ ((n : ℤ) - l₁) * ccps2 L₂ k₂ ((n : ℤ) - l₂) : ℝ) : ℂ) =
      ((ccpsScale L₁ : ℂ) * dftAtom L₁ k₁ ((n : ℤ) - l₁) +
          (ccpsScale L₁ : ℂ) * dftAtom L₁ (-(k₁ : ℤ)) ((n : ℤ) - l₁)) *
        (-Complex.I * dftAtom L₂ k₂ ((n : ℤ) - l₂) +
          Complex.I * dftAtom L₂ (-(k₂ : ℤ)) ((n : ℤ) - l₂)) := fun n ↦ by
    rw [Complex.ofReal_mul, ccps1_ofReal_eq_scale_mul_dftAtom_add_neg,
      ccps2_ofReal_eq_neg_I_mul_dftAtom_sub_neg hL₂]; ring
  rw [Complex.ofReal_sum, Finset.sum_congr rfl fun n _ ↦ hterm n,
    sum_bilinear_dftAtom hL₁ hL₂ hk₁ hk₂]
  split_ifs with hcond
  · rcases hcond with ⟨rfl, rfl⟩
    rw [Nat.lcm_self, ccpsScale_of_three_le hL₂]; push_cast
    linear_combination (L₁ : ℂ) * dftAtom_pair_eq_two_sin L₁ k₁ l₁ l₂
  · simp

/-- Cross-period shift orthogonality for $c^{(2)}$ over $L = \mathrm{lcm}(L_1, L_2)$. -/
theorem sum_ccps2_mul_ccps2 {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ∈ ccpsIndexSet L₁) (hk₂ : k₂ ∈ ccpsIndexSet L₂) (l₁ l₂ : ℤ) :
    (∑ n ∈ Finset.range (Nat.lcm L₁ L₂),
        ccps2 L₁ k₁ ((n : ℤ) - l₁) * ccps2 L₂ k₂ ((n : ℤ) - l₂)) =
      if L₁ = L₂ ∧ k₁ = k₂ then
        2 * (Nat.lcm L₁ L₂ : ℝ) * ccpsScale L₁ *
          Real.cos (2 * Real.pi * (k₁ : ℝ) * ((l₁ - l₂ : ℤ) : ℝ) / (L₁ : ℝ))
      else 0 := by
  by_cases h1 : L₁ ≤ 2
  · simp_rw [fun m : ℤ ↦ (ccps1_eq_ccps2_of_le_two hL₁ h1 hk₁ m).symm]
    by_cases h2 : L₂ ≤ 2
    · simp_rw [fun m : ℤ ↦ (ccps1_eq_ccps2_of_le_two hL₂ h2 hk₂ m).symm]
      exact sum_ccps1_mul_ccps1 hL₁ hL₂ hk₁ hk₂ l₁ l₂
    · rw [sum_ccps1_mul_ccps2 hL₁ (by omega) hk₁ hk₂ l₁ l₂]; simp [show L₁ ≠ L₂ by omega]
  · by_cases h2 : L₂ ≤ 2
    · have hne : L₁ ≠ L₂ := by omega
      have hcomm : (∑ n ∈ Finset.range (Nat.lcm L₁ L₂),
          ccps2 L₁ k₁ ((n : ℤ) - l₁) * ccps2 L₂ k₂ ((n : ℤ) - l₂)) =
          ∑ n ∈ Finset.range (Nat.lcm L₂ L₁),
            ccps1 L₂ k₂ ((n : ℤ) - l₂) * ccps2 L₁ k₁ ((n : ℤ) - l₁) := by
        rw [Nat.lcm_comm]
        exact Finset.sum_congr rfl fun n _ ↦ by
          rw [← ccps1_eq_ccps2_of_le_two hL₂ h2 hk₂, mul_comm]
      rw [hcomm, sum_ccps1_mul_ccps2 hL₂ (by omega) hk₂ hk₁ l₂ l₁]; simp [hne, hne.symm]
    · have hL₁3 : 3 ≤ L₁ := by omega
      have hL₂3 : 3 ≤ L₂ := by omega
      refine Complex.ofReal_injective ?_
      have hterm : ∀ n : ℕ, ((ccps2 L₁ k₁ ((n : ℤ) - l₁) * ccps2 L₂ k₂ ((n : ℤ) - l₂) : ℝ) : ℂ) =
          (-Complex.I * dftAtom L₁ k₁ ((n : ℤ) - l₁) +
              Complex.I * dftAtom L₁ (-(k₁ : ℤ)) ((n : ℤ) - l₁)) *
            (-Complex.I * dftAtom L₂ k₂ ((n : ℤ) - l₂) +
              Complex.I * dftAtom L₂ (-(k₂ : ℤ)) ((n : ℤ) - l₂)) := fun n ↦ by
        rw [Complex.ofReal_mul, ccps2_ofReal_eq_neg_I_mul_dftAtom_sub_neg hL₁3,
          ccps2_ofReal_eq_neg_I_mul_dftAtom_sub_neg hL₂3]; ring
      rw [Complex.ofReal_sum, Finset.sum_congr rfl fun n _ ↦ hterm n,
        sum_bilinear_dftAtom hL₁ hL₂3 hk₁ hk₂]
      split_ifs with hcond
      · rcases hcond with ⟨rfl, rfl⟩
        rw [Nat.lcm_self, ccpsScale_of_three_le hL₁3]; push_cast
        rw [show (-Complex.I) * Complex.I = 1 by ring_nf; rw [Complex.I_sq]; ring,
          show Complex.I * (-Complex.I) = 1 by ring_nf; rw [Complex.I_sq]; ring, one_mul, one_mul]
        linear_combination (L₁ : ℂ) * dftAtom_pair_eq_two_cos L₁ k₁ l₁ l₂
      · simp

/-- Boundary regime $L_2 < 3$ (in particular $L_1 < 3$ and $L_2 < 3$) reducing cross-type inner
products to `sum_ccps1_mul_ccps1`. -/
theorem sum_ccps1_mul_ccps2_of_lt_three {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    (h₂ : L₂ < 3) {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ ccpsIndexSet L₁)
    (hk₂ : k₂ ∈ ccpsIndexSet L₂) (l₁ l₂ : ℤ) :
    (∑ n ∈ Finset.range (Nat.lcm L₁ L₂),
        ccps1 L₁ k₁ ((n : ℤ) - l₁) * ccps2 L₂ k₂ ((n : ℤ) - l₂)) =
      if L₁ = L₂ ∧ k₁ = k₂ then
        2 * (Nat.lcm L₁ L₂ : ℝ) * ccpsScale L₁ *
          Real.cos (2 * Real.pi * (k₁ : ℝ) * ((l₁ - l₂ : ℤ) : ℝ) / (L₁ : ℝ))
      else 0 := by
  simp_rw [fun m : ℤ ↦ (ccps1_eq_ccps2_of_le_two hL₂ (by omega) hk₂ m).symm]
  exact sum_ccps1_mul_ccps1 hL₁ hL₂ hk₁ hk₂ l₁ l₂

private lemma sum_fin_periodic_of_dvd {N L : ℕ} (f : ℤ → ℝ) (hf : Function.Periodic f (L : ℤ))
    (hLN : L ∣ N) :
    (∑ n : Fin N, f (n : ℤ)) = ((N / L : ℕ) : ℝ) * ∑ n ∈ Finset.range L, f (n : ℤ) := by
  by_cases hL0 : L = 0
  · subst hL0; rw [zero_dvd_iff] at hLN; subst hLN; simp
  · rcases hLN with ⟨q, rfl⟩
    rw [Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hL0),
      Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ f (n : ℤ)) (L * q)]
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show L * (q + 1) = L * q + L by ring, Finset.sum_range_add, ih,
        Finset.sum_congr rfl fun x _ ↦ show f ↑(L * q + x) = f ↑x by
          rw [show ((L * q + x : ℕ) : ℤ) = (x : ℤ) + q • (L : ℤ) by
            rw [nsmul_eq_mul]; push_cast; ring]
          exact hf.nsmul q (x : ℤ)]; push_cast; ring

private lemma sum_fin_ite_of_lcm_periodic {N L₁ L₂ : ℕ} {f₁ f₂ : ℤ → ℝ}
    (hf₁ : Function.Periodic f₁ (L₁ : ℤ)) (hf₂ : Function.Periodic f₂ (L₂ : ℤ))
    (hL₁N : L₁ ∣ N) (hL₂N : L₂ ∣ N) (l₁ l₂ : ℤ) {P : Prop} [Decidable P] {c : ℝ}
    (hsum : (∑ n ∈ Finset.range (Nat.lcm L₁ L₂), f₁ ((n : ℤ) - l₁) * f₂ ((n : ℤ) - l₂)) =
      if P then 2 * (Nat.lcm L₁ L₂ : ℝ) * c else 0) :
    (∑ n : Fin N, f₁ ((n : ℤ) - l₁) * f₂ ((n : ℤ) - l₂)) = if P then 2 * (N : ℝ) * c else 0 := by
  have hdvd : Nat.lcm L₁ L₂ ∣ N := Nat.lcm_dvd hL₁N hL₂N
  have hper : Function.Periodic (fun n : ℤ ↦ f₁ (n - l₁) * f₂ (n - l₂)) (Nat.lcm L₁ L₂ : ℤ) := by
    intro n; dsimp only
    rcases Nat.dvd_lcm_left L₁ L₂ with ⟨d₁, hd₁⟩
    rcases Nat.dvd_lcm_right L₁ L₂ with ⟨d₂, hd₂⟩
    rw [show n + (Nat.lcm L₁ L₂ : ℤ) - l₁ = (n - l₁) + d₁ • (L₁ : ℤ) by
        rw [hd₁, nsmul_eq_mul]; push_cast; ring,
      show n + (Nat.lcm L₁ L₂ : ℤ) - l₂ = (n - l₂) + d₂ • (L₂ : ℤ) by
        rw [hd₂, nsmul_eq_mul]; push_cast; ring,
      hf₁.nsmul d₁ (n - l₁), hf₂.nsmul d₂ (n - l₂)]
  rw [sum_fin_periodic_of_dvd _ hper hdvd, hsum]
  have hmul : ((N / Nat.lcm L₁ L₂ : ℕ) : ℝ) * (Nat.lcm L₁ L₂ : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  split_ifs
  · linear_combination 2 * c * hmul
  · ring

/-- Common-multiple $\mathrm{Fin}\ N$ form of `sum_ccps1_mul_ccps1` when $L_1, L_2 \mid N$. -/
theorem sum_fin_ccps1_mul_ccps1 {N L₁ L₂ : ℕ} [NeZero N] (hL₁N : L₁ ∣ N) (hL₂N : L₂ ∣ N)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ ccpsIndexSet L₁) (hk₂ : k₂ ∈ ccpsIndexSet L₂) (l₁ l₂ : ℤ) :
    (∑ n : Fin N, ccps1 L₁ k₁ ((n : ℤ) - l₁) * ccps1 L₂ k₂ ((n : ℤ) - l₂)) =
      if L₁ = L₂ ∧ k₁ = k₂ then
        2 * (N : ℝ) * ccpsScale L₁ *
          Real.cos (2 * Real.pi * (k₁ : ℝ) * ((l₁ - l₂ : ℤ) : ℝ) / (L₁ : ℝ))
      else 0 := by
  have hL₁ := Nat.pos_of_dvd_of_pos hL₁N (NeZero.pos N)
  have hL₂ := Nat.pos_of_dvd_of_pos hL₂N (NeZero.pos N)
  simpa only [mul_assoc] using sum_fin_ite_of_lcm_periodic (fun n ↦ ccps1_add_period_right hL₁ k₁ n)
    (fun n ↦ ccps1_add_period_right hL₂ k₂ n) hL₁N hL₂N l₁ l₂
    (by simpa only [mul_assoc] using sum_ccps1_mul_ccps1 hL₁ hL₂ hk₁ hk₂ l₁ l₂)

/-- Common-multiple $\mathrm{Fin}\ N$ form of `sum_ccps2_mul_ccps2` when $L_1, L_2 \mid N$. -/
theorem sum_fin_ccps2_mul_ccps2 {N L₁ L₂ : ℕ} [NeZero N] (hL₁N : L₁ ∣ N) (hL₂N : L₂ ∣ N)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ ccpsIndexSet L₁) (hk₂ : k₂ ∈ ccpsIndexSet L₂) (l₁ l₂ : ℤ) :
    (∑ n : Fin N, ccps2 L₁ k₁ ((n : ℤ) - l₁) * ccps2 L₂ k₂ ((n : ℤ) - l₂)) =
      if L₁ = L₂ ∧ k₁ = k₂ then
        2 * (N : ℝ) * ccpsScale L₁ *
          Real.cos (2 * Real.pi * (k₁ : ℝ) * ((l₁ - l₂ : ℤ) : ℝ) / (L₁ : ℝ))
      else 0 := by
  have hL₁ := Nat.pos_of_dvd_of_pos hL₁N (NeZero.pos N)
  have hL₂ := Nat.pos_of_dvd_of_pos hL₂N (NeZero.pos N)
  simpa only [mul_assoc] using sum_fin_ite_of_lcm_periodic (fun n ↦ ccps2_add_period_right hL₁ k₁ n)
    (fun n ↦ ccps2_add_period_right hL₂ k₂ n) hL₁N hL₂N l₁ l₂
    (by simpa only [mul_assoc] using sum_ccps2_mul_ccps2 hL₁ hL₂ hk₁ hk₂ l₁ l₂)

/-- Common-multiple $\mathrm{Fin}\ N$ form of `sum_ccps1_mul_ccps2` when $L_1, L_2 \mid N$ and
$L_2 \ge 3$. -/
theorem sum_fin_ccps1_mul_ccps2 {N L₁ L₂ : ℕ} [NeZero N] (hL₁N : L₁ ∣ N) (hL₂N : L₂ ∣ N)
    (hL₂ : 3 ≤ L₂) {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ ccpsIndexSet L₁) (hk₂ : k₂ ∈ ccpsIndexSet L₂)
    (l₁ l₂ : ℤ) :
    (∑ n : Fin N, ccps1 L₁ k₁ ((n : ℤ) - l₁) * ccps2 L₂ k₂ ((n : ℤ) - l₂)) =
      if L₁ = L₂ ∧ k₁ = k₂ then
        2 * (N : ℝ) * Real.sin (2 * Real.pi * (k₁ : ℝ) * ((l₁ - l₂ : ℤ) : ℝ) / (L₁ : ℝ))
      else 0 := by
  have hL₁ := Nat.pos_of_dvd_of_pos hL₁N (NeZero.pos N)
  exact sum_fin_ite_of_lcm_periodic (fun n ↦ ccps1_add_period_right hL₁ k₁ n)
    (fun n ↦ ccps2_add_period_right (by omega) k₂ n) hL₁N hL₂N l₁ l₂
    (sum_ccps1_mul_ccps2 hL₁ hL₂ hk₁ hk₂ l₁ l₂)

/-! ### Subsection IV-A.4 (part 2): Time-domain sum of squares and Parseval identities -/

/-- Sum-of-squares energy $\sum_{n : \mathrm{Fin}\ L} (c_{L,l}^{(1)}(n))^2 = 2 L M(L)$ for
$L \ge 1$ and $l \in \mathrm{ccpsIndexSet}(L)$. -/
theorem sum_fin_ccps1_sq {L : ℕ} (hL : 1 ≤ L) {l : ℕ} (hl : l ∈ ccpsIndexSet L) :
    (∑ n : Fin L, (ccps1 L l (n : ℤ)) ^ 2) = 2 * (L : ℝ) * ccpsScale L := by
  have : NeZero L := ⟨by omega⟩
  simpa only [sub_zero, ← sq, and_self, ↓reduceIte, Int.cast_zero, mul_zero, zero_div,
    Real.cos_zero, mul_one] using sum_fin_ccps1_mul_ccps1 dvd_rfl dvd_rfl hl hl 0 0

/-- Sum-of-squares energy $\sum_{n : \mathrm{Fin}\ L} (c_{L,l}^{(2)}(n))^2 = 2 L M(L)$ for
$L \ge 1$ and $l \in \mathrm{ccpsIndexSet}(L)$. -/
theorem sum_fin_ccps2_sq {L : ℕ} (hL : 1 ≤ L) {l : ℕ} (hl : l ∈ ccpsIndexSet L) :
    (∑ n : Fin L, (ccps2 L l (n : ℤ)) ^ 2) = 2 * (L : ℝ) * ccpsScale L := by
  have : NeZero L := ⟨by omega⟩
  simpa only [sub_zero, ← sq, and_self, ↓reduceIte, Int.cast_zero, mul_zero, zero_div,
    Real.cos_zero, mul_one] using sum_fin_ccps2_mul_ccps2 dvd_rfl dvd_rfl hl hl 0 0

/-- Parseval identity for $c_{L,l}^{(1)}$ ($L \ge 1$, $l \in \mathrm{ccpsIndexSet}(L)$). -/
theorem parseval_ccps1 {L : ℕ} (hL : 1 ≤ L) {l : ℕ} (hl : l ∈ ccpsIndexSet L) :
    (∑ n : Fin L, (ccps1 L l (n : ℤ)) ^ 2) =
      (L : ℝ)⁻¹ * (∑ k : Fin L, ‖dftAnalysis L (ccps1Vec L L l) (k : ℤ)‖ ^ 2) := by
  rw [sum_fin_ccps1_sq hL hl, inv_mul_sum_norm_dftAnalysis_ccps1Vec_sq hL hl]

/-- Parseval identity for $c_{L,l}^{(2)}$ ($L \ge 1$, $l \in \mathrm{ccpsIndexSet}(L)$). -/
theorem parseval_ccps2 {L : ℕ} (hL : 1 ≤ L) {l : ℕ} (hl : l ∈ ccpsIndexSet L) :
    (∑ n : Fin L, (ccps2 L l (n : ℤ)) ^ 2) =
      (L : ℝ)⁻¹ * (∑ k : Fin L, ‖dftAnalysis L (ccps2Vec L L l) (k : ℤ)‖ ^ 2) := by
  rw [sum_fin_ccps2_sq hL hl, inv_mul_sum_norm_dftAnalysis_ccps2Vec_sq hL hl]

end Papers.arxiv_2107_06173
