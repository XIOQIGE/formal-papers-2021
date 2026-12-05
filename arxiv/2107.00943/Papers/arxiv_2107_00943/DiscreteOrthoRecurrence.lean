module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Semyon Yakubovich, "Discrete orthogonal
   polynomials associated with Macdonald function", arXiv:2107.00943,
   https://arxiv.org/abs/2107.00943. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_00943.DiscreteOrthoBasic
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Orthonormality, Three-Term Recurrence, Christoffel–Darboux, and Top Moments

This module establishes the orthonormality, uniqueness, recurrence, Christoffel–Darboux, and top
power-moment identities for the discrete orthonormal polynomial sequence $\{P_n\}_{n \ge 0}$
associated with an admissible discrete weight $w : \mathbb{N} \to \mathbb{R}$.

## Main declarations

* `Papers.«arxiv-2107.00943».discreteLeadCoeff_pos`,
  `Papers.«arxiv-2107.00943».natDegree_discreteOrthoPoly`,
  `Papers.«arxiv-2107.00943».discreteInner_discreteOrthoPoly`: positive leading coefficients, exact
  degrees, and discrete orthonormality $\langle P_n, P_m \rangle_w = \delta_{n,m}$.
* `Papers.«arxiv-2107.00943».eq_sum_discreteOrthoPoly_of_natDegree_le`,
  `Papers.«arxiv-2107.00943».discreteInner_self_eq_sum_sq_of_natDegree_le`,
  `Papers.«arxiv-2107.00943».eq_discreteOrthoPoly_of_orthonormal`: finite Fourier–Parseval
  expansions and uniqueness of the positive-leading-coefficient orthonormal sequence.
* `Papers.«arxiv-2107.00943».discreteInner_eq_zero_of_natDegree_lt_iff_pow`,
  `Papers.«arxiv-2107.00943».discreteInner_eq_zero_of_natDegree_lt_iff_ascPochhammer`,
  `Papers.«arxiv-2107.00943».discreteInner_eq_zero_of_natDegree_lt_iff_descFactorial`:
  equivalences of lower-degree orthogonality with vanishing monomial, rising-Pochhammer, and
  falling-factorial moments.
* `Papers.«arxiv-2107.00943».X_mul_discreteOrthoPoly`,
  `Papers.«arxiv-2107.00943».mul_eval_discreteOrthoPoly`,
  `Papers.«arxiv-2107.00943».discreteRecB_pos`,
  `Papers.«arxiv-2107.00943».sum_eval_discreteOrthoPoly_mul_eq_div`: three-term recurrence, strict
  positivity $B_n > 0$, and the Christoffel–Darboux kernel identity.
* `Papers.«arxiv-2107.00943».tsum_eval_discreteOrthoPoly_mul_pow_self`,
  `Papers.«arxiv-2107.00943».tsum_eval_discreteOrthoPoly_mul_pow_succ`,
  `Papers.«arxiv-2107.00943».tsum_eval_discreteOrthoPoly_mul_pow_add_two`: closed-form formulas for
  the top three algebraic power moments $\sum_{k=0}^\infty P_n(k) k^{n+r} w(k)$, $r \in \{0,1,2\}$.

## Source correspondence

`main.tex` (`arXiv:2107.00943`):
* Eq. `(1.1)`: `Papers.«arxiv-2107.00943».discreteInner_discreteOrthoPoly`,
  `Papers.«arxiv-2107.00943».eq_discreteOrthoPoly_of_orthonormal`.
* Eqs. `(1.12)`--`(1.13)`:
  `Papers.«arxiv-2107.00943».discreteInner_eq_zero_of_natDegree_lt_iff_pow`,
  `Papers.«arxiv-2107.00943».discreteInner_eq_zero_of_natDegree_lt_iff_ascPochhammer`,
  `Papers.«arxiv-2107.00943».discreteInner_eq_zero_of_natDegree_lt_iff_descFactorial`.
* Eqs. `(1.14)`--`(1.15)`: `Papers.«arxiv-2107.00943».X_mul_discreteOrthoPoly`,
  `Papers.«arxiv-2107.00943».mul_eval_discreteOrthoPoly`,
  `Papers.«arxiv-2107.00943».discreteInner_X_mul_self`,
  `Papers.«arxiv-2107.00943».discreteRecB_pos`.
* Eq. `(1.16)`: `Papers.«arxiv-2107.00943».sum_eval_discreteOrthoPoly_mul_eq_div`.
* Eqs. `(2.17)`--`(2.18)`: `Papers.«arxiv-2107.00943».eq_sum_discreteOrthoPoly_of_natDegree_le`,
  `Papers.«arxiv-2107.00943».discreteInner_self_eq_sum_sq_of_natDegree_le`.
* Eq. `(2.40)`: `Papers.«arxiv-2107.00943».tsum_eval_discreteOrthoPoly_mul_pow_self`,
  `Papers.«arxiv-2107.00943».tsum_eval_discreteOrthoPoly_mul_pow_succ`,
  `Papers.«arxiv-2107.00943».tsum_eval_discreteOrthoPoly_mul_pow_add_two`.

## Formalization notes

None.
-/

@[expose] public section

open Finset Filter Polynomial
open scoped Polynomial Topology

namespace Papers.arxiv_2107_00943

section Orthonormal

variable {w : ℕ → ℝ} (hw : IsAdmissibleDiscreteWeight w)
include hw

/-- Strict positivity of the squared norm of `discreteMonicOrthoPoly w n`. -/
theorem discreteInner_discreteMonicOrthoPoly_self_pos (n : ℕ) :
    0 < discreteInner w (discreteMonicOrthoPoly w n) (discreteMonicOrthoPoly w n) :=
  discreteInner_self_pos hw (discreteMonicOrthoPoly_ne_zero w n)

/-- Pairwise orthogonality of distinct monic Gram--Schmidt polynomials `discreteMonicOrthoPoly`. -/
theorem discreteInner_discreteMonicOrthoPoly_of_ne {n m : ℕ} (hnm : n ≠ m) :
    discreteInner w (discreteMonicOrthoPoly w n) (discreteMonicOrthoPoly w m) = 0 := by
  have hlt : ∀ a : ℕ, ∀ b < a,
      discreteInner w (discreteMonicOrthoPoly w a) (discreteMonicOrthoPoly w b) = 0 := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro b hba
      have hsymm : ∀ j < a, j ≠ b →
          discreteInner w (discreteMonicOrthoPoly w j) (discreteMonicOrthoPoly w b) = 0 := by
        intro j hja hjne
        rcases lt_or_gt_of_ne hjne with hjb | hbj
        · rw [discreteInner_comm]; exact ih b hba j hjb
        · exact ih j hja b hbj
      rw [discreteMonicOrthoPoly_def w a, discreteInner_sub_left hw, discreteInner_sum_left hw]
      have hsum : ∑ j ∈ Finset.range a,
          discreteInner w
            (C (discreteInner w (X ^ a) (discreteMonicOrthoPoly w j) /
                discreteInner w (discreteMonicOrthoPoly w j) (discreteMonicOrthoPoly w j)) *
              discreteMonicOrthoPoly w j) (discreteMonicOrthoPoly w b) =
          discreteInner w (X ^ a) (discreteMonicOrthoPoly w b) := by
        rw [Finset.sum_eq_single b]
        · rw [discreteInner_C_mul_left,
            div_mul_cancel₀ _ (discreteInner_discreteMonicOrthoPoly_self_pos hw b).ne']
        · intro j hj hjb
          rw [discreteInner_C_mul_left, hsymm j (Finset.mem_range.mp hj) hjb, mul_zero]
        · exact fun hb_not ↦ absurd (Finset.mem_range.mpr hba) hb_not
      rw [hsum, sub_self]
  rcases lt_or_gt_of_ne hnm with hlt_nm | hgt_nm
  · rw [discreteInner_comm]; exact hlt m n hlt_nm
  · exact hlt n m hgt_nm

/-- Orthogonality identity for `discreteMonicOrthoPoly`. -/
theorem discreteInner_discreteMonicOrthoPoly (n m : ℕ) :
    discreteInner w (discreteMonicOrthoPoly w n) (discreteMonicOrthoPoly w m) =
      if n = m then discreteInner w (discreteMonicOrthoPoly w n) (discreteMonicOrthoPoly w n)
      else 0 := by
  split_ifs with hnm
  · subst hnm; rfl
  · exact discreteInner_discreteMonicOrthoPoly_of_ne hw hnm

/-- Strict positivity of the leading coefficient `discreteLeadCoeff w n`. -/
theorem discreteLeadCoeff_pos (n : ℕ) : 0 < discreteLeadCoeff w n := by
  rw [discreteLeadCoeff_eq_one_div_sqrt]
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (discreteInner_discreteMonicOrthoPoly_self_pos hw n))

/-- Nonvanishing of `discreteLeadCoeff w n`. -/
theorem discreteLeadCoeff_ne_zero (n : ℕ) : discreteLeadCoeff w n ≠ 0 :=
  (discreteLeadCoeff_pos hw n).ne'

/-- Every normalized polynomial `discreteOrthoPoly w n` is nonzero. -/
theorem discreteOrthoPoly_ne_zero (n : ℕ) : discreteOrthoPoly w n ≠ 0 := by
  rw [discreteOrthoPoly_eq_C_leadCoeff_mul]
  exact mul_ne_zero (C_ne_zero.mpr (discreteLeadCoeff_ne_zero hw n))
    (discreteMonicOrthoPoly_ne_zero w n)

/-- Every normalized polynomial `discreteOrthoPoly w n` has exact `natDegree` equal to `n`. -/
theorem natDegree_discreteOrthoPoly (n : ℕ) : (discreteOrthoPoly w n).natDegree = n := by
  rw [discreteOrthoPoly_eq_C_leadCoeff_mul, natDegree_C_mul (discreteLeadCoeff_ne_zero hw n),
    natDegree_discreteMonicOrthoPoly]

/-- Every normalized polynomial `discreteOrthoPoly w n` has exact `degree` equal to `n`. -/
theorem degree_discreteOrthoPoly (n : ℕ) : (discreteOrthoPoly w n).degree = n := by
  rw [degree_eq_natDegree (discreteOrthoPoly_ne_zero hw n), natDegree_discreteOrthoPoly hw n]

/-- The `Polynomial.leadingCoeff` of `discreteOrthoPoly w n` equals `discreteLeadCoeff w n`. -/
theorem leadingCoeff_discreteOrthoPoly (n : ℕ) :
    (discreteOrthoPoly w n).leadingCoeff = discreteLeadCoeff w n := by
  rw [leadingCoeff, natDegree_discreteOrthoPoly hw n, discreteLeadCoeff_def]

/-- Discrete orthonormality relation `⟨P_n, P_m⟩_w = δ_{n,m}` for `discreteOrthoPoly w`. -/
theorem discreteInner_discreteOrthoPoly (n m : ℕ) :
    discreteInner w (discreteOrthoPoly w n) (discreteOrthoPoly w m) =
      if n = m then 1 else 0 := by
  rw [discreteOrthoPoly_eq_C_leadCoeff_mul w n, discreteOrthoPoly_eq_C_leadCoeff_mul w m,
    discreteInner_C_mul_left, discreteInner_C_mul_right, discreteInner_discreteMonicOrthoPoly hw]
  split_ifs with hnm
  · subst hnm
    have hpos := discreteInner_discreteMonicOrthoPoly_self_pos hw n
    rw [discreteLeadCoeff_eq_one_div_sqrt]
    have hsqrt_ne :
        √(discreteInner w (discreteMonicOrthoPoly w n) (discreteMonicOrthoPoly w n)) ≠ 0 :=
      (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hsqrt_ne]
    exact (Real.sq_sqrt hpos.le).symm
  · simp

/-- Unit normalization `⟨P_n, P_n⟩_w = 1` of `discreteOrthoPoly w n`. -/
theorem discreteInner_discreteOrthoPoly_self (n : ℕ) :
    discreteInner w (discreteOrthoPoly w n) (discreteOrthoPoly w n) = 1 := by
  simpa using discreteInner_discreteOrthoPoly hw n n

/-- Pairwise orthogonality of `discreteOrthoPoly w` for distinct indices `n ≠ m`. -/
theorem discreteInner_discreteOrthoPoly_of_ne {n m : ℕ} (hnm : n ≠ m) :
    discreteInner w (discreteOrthoPoly w n) (discreteOrthoPoly w m) = 0 := by
  simpa [hnm] using discreteInner_discreteOrthoPoly hw n m

/-- Orthonormal basis expansion: every polynomial `Q` of degree at most `n` expands uniquely as
`∑ j ∈ Finset.range (n + 1), C (discreteInner w Q (discreteOrthoPoly w j)) * discreteOrthoPoly w j`.
-/
theorem eq_sum_discreteOrthoPoly_of_natDegree_le {Q : ℝ[X]} {n : ℕ} (hQ : Q.natDegree ≤ n) :
    Q = ∑ j ∈ Finset.range (n + 1),
      C (discreteInner w Q (discreteOrthoPoly w j)) * discreteOrthoPoly w j := by
  obtain ⟨c, hc⟩ := exists_sum_repr_of_natDegree
    (fun k _ ↦ natDegree_discreteOrthoPoly hw k)
    (fun k _ ↦ discreteOrthoPoly_ne_zero hw k) hQ
  conv_lhs => rw [hc]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  congr 2
  rw [hc, discreteInner_sum_left hw]
  simp_rw [discreteInner_C_mul_left, discreteInner_discreteOrthoPoly hw]
  simp [Finset.mem_range.mp hj]

/-- Finite-dimensional Parseval identity for any polynomial `Q` of degree at most `n`. -/
theorem discreteInner_self_eq_sum_sq_of_natDegree_le {Q : ℝ[X]} {n : ℕ} (hQ : Q.natDegree ≤ n) :
    discreteInner w Q Q =
      ∑ j ∈ Finset.range (n + 1), (discreteInner w Q (discreteOrthoPoly w j)) ^ 2 := by
  nth_rw 2 [eq_sum_discreteOrthoPoly_of_natDegree_le hw hQ]
  rw [discreteInner_sum_right hw]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [discreteInner_C_mul_right, sq]

/-- Every polynomial `Q` with `Q.natDegree < n` is orthogonal to `discreteOrthoPoly w n`. -/
theorem discreteInner_discreteOrthoPoly_of_natDegree_lt {Q : ℝ[X]} {n : ℕ}
    (hQ : Q.natDegree < n) :
    discreteInner w (discreteOrthoPoly w n) Q = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [eq_sum_discreteOrthoPoly_of_natDegree_le hw (Nat.lt_succ_iff.mp hQ),
      discreteInner_sum_right hw]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [discreteInner_C_mul_right,
      discreteInner_discreteOrthoPoly_of_ne hw (Finset.mem_range.mp hj).ne', mul_zero]

private lemma discreteInner_discreteOrthoPoly_eq_zero_of_coeff_eq_zero {Q : ℝ[X]} {n : ℕ}
    (hQ : ∀ k ≥ n, Q.coeff k = 0) :
    discreteInner w (discreteOrthoPoly w n) Q = 0 := by
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  · refine discreteInner_discreteOrthoPoly_of_natDegree_lt hw ?_
    by_contra hge
    push Not at hge
    exact leadingCoeff_ne_zero.mpr hQ0 (hQ Q.natDegree hge)

/-- Any polynomial `P` of degree at most `n` whose monomial moments of order `j < n` vanish is a
scalar multiple `C (P.coeff n / discreteLeadCoeff w n) * discreteOrthoPoly w n`. -/
theorem eq_C_mul_discreteOrthoPoly_of_tsum_pow_eq_zero {P : ℝ[X]} {n : ℕ}
    (hP : P.natDegree ≤ n)
    (horth : ∀ j < n, ∑' k : ℕ, P.eval (k : ℝ) * (k : ℝ) ^ j * w k = 0) :
    P = C (P.coeff n / discreteLeadCoeff w n) * discreteOrthoPoly w n := by
  have hinner_zero : ∀ j < n, discreteInner w P (discreteOrthoPoly w j) = 0 := by
    intro j hj
    have hfun : (fun k : ℕ ↦ P.eval (k : ℝ) * (discreteOrthoPoly w j).eval (k : ℝ) * w k) =
        fun k : ℕ ↦ ∑ m ∈ Finset.range (j + 1),
          (discreteOrthoPoly w j).coeff m * (P.eval (k : ℝ) * (k : ℝ) ^ m * w k) := by
      ext k
      rw [(discreteOrthoPoly w j).eval_eq_sum_range'
          (Nat.lt_succ_of_le (natDegree_discreteOrthoPoly_le w j)), mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [discreteInner_def, hfun, Summable.tsum_finsetSum]
    · refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmn : m < n := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hj
      rw [tsum_mul_left, horth m hmn, mul_zero]
    · intro m _
      refine Summable.mul_left _ ?_
      have heq : (fun k : ℕ ↦ P.eval (k : ℝ) * (k : ℝ) ^ m * w k) =
          fun k : ℕ ↦ P.eval (k : ℝ) * (X ^ m : ℝ[X]).eval (k : ℝ) * w k := by ext k; simp
      rw [heq]
      exact summable_eval_mul_eval_mul_weight hw P (X ^ m)
  have hexp := eq_sum_discreteOrthoPoly_of_natDegree_le hw hP
  rw [Finset.sum_range_succ] at hexp
  have hlow : ∑ j ∈ Finset.range n,
      C (discreteInner w P (discreteOrthoPoly w j)) * discreteOrthoPoly w j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hinner_zero j (Finset.mem_range.mp hj), map_zero, zero_mul]
  rw [hlow, zero_add] at hexp
  have hcoeff : P.coeff n =
      discreteInner w P (discreteOrthoPoly w n) * discreteLeadCoeff w n := by
    simpa [coeff_C_mul, discreteLeadCoeff_def] using congrArg (fun R : ℝ[X] ↦ R.coeff n) hexp
  have hval : discreteInner w P (discreteOrthoPoly w n) =
      P.coeff n / discreteLeadCoeff w n := by
    rw [hcoeff, mul_div_cancel_right₀ _ (discreteLeadCoeff_ne_zero hw n)]
  rwa [hval] at hexp

/-- Uniqueness of the discrete orthonormal polynomial sequence: any sequence `P : ℕ → ℝ[X]` of
exact degree `n`, positive leading coefficient, and orthonormal with respect to `discreteInner w`
coincides termwise with `discreteOrthoPoly w`. -/
theorem eq_discreteOrthoPoly_of_orthonormal {P : ℕ → ℝ[X]}
    (hdeg : ∀ n, (P n).natDegree = n)
    (hlc : ∀ n, 0 < (P n).leadingCoeff)
    (horth : ∀ n m, discreteInner w (P n) (P m) = if n = m then 1 else 0)
    (n : ℕ) :
    P n = discreteOrthoPoly w n := by
  have hP_ne : ∀ k, P k ≠ 0 := fun k hk ↦ by
    have h0 := hlc k; rw [hk, leadingCoeff_zero] at h0; exact lt_irrefl 0 h0
  have hpow : ∀ j < n, ∑' k : ℕ, (P n).eval (k : ℝ) * (k : ℝ) ^ j * w k = 0 := by
    intro j hj
    obtain ⟨c, hc⟩ := exists_sum_repr_of_natDegree (fun k _ ↦ hdeg k) (fun k _ ↦ hP_ne k)
      (by simp : (X ^ j : ℝ[X]).natDegree ≤ j)
    have heq : ∑' k : ℕ, (P n).eval (k : ℝ) * (k : ℝ) ^ j * w k =
        discreteInner w (P n) (X ^ j) := tsum_congr fun _ ↦ by simp
    rw [heq, hc, discreteInner_sum_right hw]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmn : n ≠ m := (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hj).ne'
    rw [discreteInner_C_mul_right, horth n m, ite_eq_right hmn, mul_zero]
  have hprop := eq_C_mul_discreteOrthoPoly_of_tsum_pow_eq_zero hw (le_of_eq (hdeg n)) hpow
  set α : ℝ := (P n).coeff n / discreteLeadCoeff w n
  have hα_pos : 0 < α := by
    dsimp only [α]
    have hcn : (P n).coeff n = (P n).leadingCoeff := by rw [leadingCoeff, hdeg n]
    rw [hcn]
    exact div_pos (hlc n) (discreteLeadCoeff_pos hw n)
  have hnorm : α ^ 2 = 1 := by
    have h1 : discreteInner w (P n) (P n) = 1 := by simpa using horth n n
    rw [hprop, discreteInner_C_mul_left, discreteInner_C_mul_right,
      discreteInner_discreteOrthoPoly_self hw n, mul_one, ← sq] at h1
    exact h1
  have hα_one : α = 1 := by nlinarith
  rw [hprop, hα_one, map_one, one_mul]

/-- Equivalence between orthogonality of `P` to all polynomials of degree `< n` and vanishing of
all monomial moments `∑' k : ℕ, P(k) w(k) k^j` for `j < n`. -/
theorem discreteInner_eq_zero_of_natDegree_lt_iff_pow (P : ℝ[X]) (n : ℕ) :
    (∀ Q : ℝ[X], Q.natDegree < n → discreteInner w P Q = 0) ↔
      ∀ j < n, ∑' k : ℕ, P.eval (k : ℝ) * w k * (k : ℝ) ^ j = 0 := by
  have hpow_eq : ∀ j : ℕ,
      ∑' k : ℕ, P.eval (k : ℝ) * w k * (k : ℝ) ^ j = discreteInner w P (X ^ j) :=
    fun _ ↦ tsum_congr fun _ ↦ by simp [mul_right_comm]
  refine ⟨fun h j hj ↦ ?_, fun h Q hQ ↦ ?_⟩
  · rw [hpow_eq j]; exact h (X ^ j) (by simpa using hj)
  · have hfun : (fun k : ℕ ↦ P.eval (k : ℝ) * Q.eval (k : ℝ) * w k) =
        fun k : ℕ ↦ ∑ j ∈ Finset.range (Q.natDegree + 1),
          Q.coeff j * (P.eval (k : ℝ) * w k * (k : ℝ) ^ j) := by
      ext k
      rw [Q.eval_eq_sum_range, mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [discreteInner_def, hfun, Summable.tsum_finsetSum]
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjn : j < n := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hQ
      rw [tsum_mul_left, h j hjn, mul_zero]
    · intro j _
      refine Summable.mul_left _ ?_
      have heq : (fun k : ℕ ↦ P.eval (k : ℝ) * w k * (k : ℝ) ^ j) =
          fun k : ℕ ↦ P.eval (k : ℝ) * (X ^ j : ℝ[X]).eval (k : ℝ) * w k := by
        ext k; simp [mul_right_comm]
      rw [heq]
      exact summable_eval_mul_eval_mul_weight hw P (X ^ j)

/-- Equivalence between orthogonality of `P` to all polynomials of degree `< n` and vanishing of
all falling-factorial moments `∑' k : ℕ, P(k) w(k) k.descFactorial j` for `j < n`. -/
theorem discreteInner_eq_zero_of_natDegree_lt_iff_descFactorial (P : ℝ[X]) (n : ℕ) :
    (∀ Q : ℝ[X], Q.natDegree < n → discreteInner w P Q = 0) ↔
      ∀ j < n, ∑' k : ℕ, P.eval (k : ℝ) * w k * (k.descFactorial j : ℝ) = 0 := by
  have hdesc_eq : ∀ j : ℕ,
      ∑' k : ℕ, P.eval (k : ℝ) * w k * (k.descFactorial j : ℝ) =
        discreteInner w P (descPochhammer ℝ j) := fun j ↦
    tsum_congr fun k ↦ by rw [descPochhammer_eval_eq_descFactorial ℝ k j]; ring
  refine ⟨fun h j hj ↦ ?_, fun h Q hQ ↦ ?_⟩
  · rw [hdesc_eq j]; exact h (descPochhammer ℝ j) (by simpa using hj)
  · cases n with
    | zero => omega
    | succ m =>
      obtain ⟨c, hc⟩ := exists_sum_repr_of_natDegree
        (fun k _ ↦ descPochhammer_natDegree ℝ k)
        (fun k _ ↦ (monic_descPochhammer ℝ k).ne_zero) (Nat.lt_succ_iff.mp hQ)
      rw [hc, discreteInner_sum_right hw]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [discreteInner_C_mul_right, ← hdesc_eq j, h j (Finset.mem_range.mp hj), mul_zero]

/-- Equivalence between orthogonality of `P` to all polynomials of degree `< n` and vanishing of
all rising-Pochhammer moments `∑' k : ℕ, P(k) w(k) (-k)_j` for `j < n`. -/
theorem discreteInner_eq_zero_of_natDegree_lt_iff_ascPochhammer (P : ℝ[X]) (n : ℕ) :
    (∀ Q : ℝ[X], Q.natDegree < n → discreteInner w P Q = 0) ↔
      ∀ j < n, ∑' k : ℕ, P.eval (k : ℝ) * w k * (ascPochhammer ℝ j).eval (-(k : ℝ)) = 0 := by
  rw [discreteInner_eq_zero_of_natDegree_lt_iff_descFactorial hw P n]
  have hrel : ∀ j : ℕ,
      ∑' k : ℕ, P.eval (k : ℝ) * w k * (ascPochhammer ℝ j).eval (-(k : ℝ)) =
        (-1 : ℝ) ^ j * ∑' k : ℕ, P.eval (k : ℝ) * w k * (k.descFactorial j : ℝ) := fun j ↦ by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [ascPochhammer_eval_neg_eq_descPochhammer ℝ (k : ℝ) j,
      descPochhammer_eval_eq_descFactorial ℝ k j]
    ring
  refine ⟨fun h j hj ↦ by rw [hrel j, h j hj, mul_zero], fun h j hj ↦ ?_⟩
  have h0 := h j hj
  rw [hrel j] at h0
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero j (by norm_num))

/-- Vanishing of lower-order monomial moments `∑' k : ℕ, P_n(k) w(k) k^j = 0` (`j < n`). -/
theorem tsum_eval_discreteOrthoPoly_mul_weight_mul_pow_eq_zero {n j : ℕ} (hj : j < n) :
    ∑' k : ℕ, (discreteOrthoPoly w n).eval (k : ℝ) * w k * (k : ℝ) ^ j = 0 :=
  (discreteInner_eq_zero_of_natDegree_lt_iff_pow hw (discreteOrthoPoly w n) n).mp
    (fun _ hQ ↦ discreteInner_discreteOrthoPoly_of_natDegree_lt hw hQ) j hj

/-- Vanishing of lower-order rising-Pochhammer moments `∑' k : ℕ, P_n(k) w(k) (-k)_j = 0`
(`j < n`). -/
theorem tsum_eval_discreteOrthoPoly_mul_weight_mul_ascPochhammer_eq_zero {n j : ℕ} (hj : j < n) :
    ∑' k : ℕ, (discreteOrthoPoly w n).eval (k : ℝ) * w k *
      (ascPochhammer ℝ j).eval (-(k : ℝ)) = 0 :=
  (discreteInner_eq_zero_of_natDegree_lt_iff_ascPochhammer hw (discreteOrthoPoly w n) n).mp
    (fun _ hQ ↦ discreteInner_discreteOrthoPoly_of_natDegree_lt hw hQ) j hj

/-- Vanishing of lower-order falling-factorial moments
`∑' k : ℕ, P_n(k) w(k) k.descFactorial j = 0` (`j < n`). -/
theorem tsum_eval_discreteOrthoPoly_mul_weight_mul_descFactorial_eq_zero {n j : ℕ} (hj : j < n) :
    ∑' k : ℕ, (discreteOrthoPoly w n).eval (k : ℝ) * w k * (k.descFactorial j : ℝ) = 0 :=
  (discreteInner_eq_zero_of_natDegree_lt_iff_descFactorial hw (discreteOrthoPoly w n) n).mp
    (fun _ hQ ↦ discreteInner_discreteOrthoPoly_of_natDegree_lt hw hQ) j hj

/-! ### Section 3: Three-term recurrence, Christoffel–Darboux, `B_n > 0`, and top moments -/

/-- Strict positivity of the off-diagonal recurrence coefficient `discreteRecA w (n + 1)`. -/
theorem discreteRecA_succ_pos (n : ℕ) : 0 < discreteRecA w (n + 1) := by
  rw [discreteRecA_succ]
  exact div_pos (discreteLeadCoeff_pos hw n) (discreteLeadCoeff_pos hw (n + 1))

private lemma X_mul_discreteOrthoPoly_raw (n : ℕ) :
    X * discreteOrthoPoly w n =
      C (discreteInner w (X * discreteOrthoPoly w n) (discreteOrthoPoly w (n + 1))) *
        discreteOrthoPoly w (n + 1) +
      C (discreteInner w (X * discreteOrthoPoly w n) (discreteOrthoPoly w n)) *
        discreteOrthoPoly w n +
      C (if n = 0 then 0
          else discreteInner w (X * discreteOrthoPoly w (n - 1)) (discreteOrthoPoly w n)) *
        discreteOrthoPoly w (n - 1) := by
  have hXP_deg : (X * discreteOrthoPoly w n).natDegree ≤ n + 1 := by
    rw [natDegree_X_mul (discreteOrthoPoly_ne_zero hw n), natDegree_discreteOrthoPoly hw n]
  have hexp := eq_sum_discreteOrthoPoly_of_natDegree_le hw hXP_deg
  cases n with
  | zero =>
    conv_lhs => rw [hexp, Finset.sum_range_succ, Finset.sum_range_one]
    simp [add_comm]
  | succ m =>
    conv_lhs => rw [hexp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hlow : ∑ j ∈ Finset.range m,
        C (discreteInner w (X * discreteOrthoPoly w (m + 1)) (discreteOrthoPoly w j)) *
          discreteOrthoPoly w j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hXPj_deg : (X * discreteOrthoPoly w j).natDegree < m + 1 := by
        rw [natDegree_X_mul (discreteOrthoPoly_ne_zero hw j), natDegree_discreteOrthoPoly hw j]
        exact Nat.succ_lt_succ (Finset.mem_range.mp hj)
      have hsymm : discreteInner w (X * discreteOrthoPoly w (m + 1)) (discreteOrthoPoly w j) =
          discreteInner w (discreteOrthoPoly w (m + 1)) (X * discreteOrthoPoly w j) := by
        simp only [discreteInner_def, eval_mul, eval_X]
        exact tsum_congr fun _ ↦ by ring
      rw [hsymm, discreteInner_discreteOrthoPoly_of_natDegree_lt hw hXPj_deg, map_zero, zero_mul]
    have hshift : discreteInner w (X * discreteOrthoPoly w (m + 1)) (discreteOrthoPoly w m) =
        discreteInner w (X * discreteOrthoPoly w m) (discreteOrthoPoly w (m + 1)) := by
      simp only [discreteInner_def, eval_mul, eval_X]
      exact tsum_congr fun _ ↦ by ring
    rw [hlow, zero_add, hshift]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ac_rfl

/-- The off-diagonal shift inner product `⟨X P_n, P_{n+1}⟩_w` equals `discreteRecA w (n + 1)`. -/
theorem discreteInner_X_mul_discreteOrthoPoly_succ (n : ℕ) :
    discreteInner w (X * discreteOrthoPoly w n) (discreteOrthoPoly w (n + 1)) =
      discreteRecA w (n + 1) := by
  have hc := congrArg (fun R : ℝ[X] ↦ R.coeff (n + 1)) (X_mul_discreteOrthoPoly_raw hw n)
  simp only [coeff_add, coeff_C_mul] at hc
  have hLHS : (X * discreteOrthoPoly w n).coeff (n + 1) = discreteLeadCoeff w n := by
    rw [coeff_X_mul, discreteLeadCoeff_def]
  have hmid : (discreteOrthoPoly w n).coeff (n + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt
      (by rw [natDegree_discreteOrthoPoly hw n]; exact Nat.lt_succ_self n)
  have hlast : (discreteOrthoPoly w (n - 1)).coeff (n + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_discreteOrthoPoly hw (n - 1)]; omega)
  rw [hLHS, ← discreteLeadCoeff_def w (n + 1), hmid, hlast, mul_zero, mul_zero, add_zero,
    add_zero] at hc
  rw [discreteRecA_succ, eq_div_iff (discreteLeadCoeff_ne_zero hw (n + 1))]
  exact hc.symm

/-- The diagonal shift inner product `⟨X P_n, P_n⟩_w` equals `discreteRecB w n`. -/
theorem discreteInner_X_mul_self (n : ℕ) :
    discreteInner w (X * discreteOrthoPoly w n) (discreteOrthoPoly w n) =
      discreteRecB w n := by
  have hc := congrArg (fun R : ℝ[X] ↦ R.coeff n) (X_mul_discreteOrthoPoly_raw hw n)
  simp only [coeff_add, coeff_C_mul] at hc
  rw [discreteInner_X_mul_discreteOrthoPoly_succ hw n] at hc
  have hLHS : (X * discreteOrthoPoly w n).coeff n = discreteSubleadCoeff w n := by
    cases n <;> simp
  have hlast : (if n = 0 then 0
      else discreteInner w (X * discreteOrthoPoly w (n - 1)) (discreteOrthoPoly w n)) *
      (discreteOrthoPoly w (n - 1)).coeff n = 0 := by
    cases n with
    | zero => simp
    | succ m =>
      have h0 : (discreteOrthoPoly w m).coeff (m + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt
          (by rw [natDegree_discreteOrthoPoly hw m]; exact Nat.lt_succ_self m)
      simp [h0]
  rw [hLHS, ← discreteSubleadCoeff_succ w n, ← discreteLeadCoeff_def w n, hlast, add_zero,
    discreteRecA_succ] at hc
  have ha0 : discreteLeadCoeff w n ≠ 0 := discreteLeadCoeff_ne_zero hw n
  have ha1 : discreteLeadCoeff w (n + 1) ≠ 0 := discreteLeadCoeff_ne_zero hw (n + 1)
  rw [discreteRecB_def]
  field_simp [ha0, ha1] at hc ⊢
  linarith

/-- Series representation `∑' k : ℕ, k * P_n(k)^2 * w(k) = discreteRecB w n`. -/
theorem tsum_mul_sq_eval_discreteOrthoPoly (n : ℕ) :
    ∑' k : ℕ, (k : ℝ) * ((discreteOrthoPoly w n).eval (k : ℝ)) ^ 2 * w k =
      discreteRecB w n := by
  rw [← discreteInner_X_mul_self hw n, discreteInner_def]
  exact tsum_congr fun _ ↦ by simp only [eval_mul, eval_X, sq]; ring

/-- Strict positivity `0 < discreteRecB w n` of the diagonal recurrence coefficient on `ℕ`. -/
theorem discreteRecB_pos (n : ℕ) : 0 < discreteRecB w n := by
  rw [← tsum_mul_sq_eval_discreteOrthoPoly hw n]
  obtain ⟨k₁, hk₁_ge, hk₁_ne⟩ := exists_nat_ge_eval_ne_zero (discreteOrthoPoly_ne_zero hw n) 1
  have hk₁_pos : 0 < (k₁ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk₁_ge)
  have hterm_pos : 0 < (k₁ : ℝ) * ((discreteOrthoPoly w n).eval (k₁ : ℝ)) ^ 2 * w k₁ :=
    mul_pos (mul_pos hk₁_pos (sq_pos_of_ne_zero hk₁_ne)) (hw.pos k₁)
  have hsum :
      Summable (fun k : ℕ ↦ (k : ℝ) * ((discreteOrthoPoly w n).eval (k : ℝ)) ^ 2 * w k) := by
    have heq : (fun k : ℕ ↦ (k : ℝ) * ((discreteOrthoPoly w n).eval (k : ℝ)) ^ 2 * w k) =
        fun k : ℕ ↦ (X * discreteOrthoPoly w n).eval (k : ℝ) *
          (discreteOrthoPoly w n).eval (k : ℝ) * w k := by
      ext k; simp only [eval_mul, eval_X, sq]; ring
    rw [heq]
    exact summable_eval_mul_eval_mul_weight hw (X * discreteOrthoPoly w n) (discreteOrthoPoly w n)
  exact lt_of_lt_of_le hterm_pos (hsum.le_tsum k₁ fun j _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (sq_nonneg _)) (hw.nonneg j))

/-- Three-term recurrence relation for `discreteOrthoPoly w` valid for every `n : ℕ`:
`X * P_n = C (A_{n+1}) * P_{n+1} + C (B_n) * P_n + C (A_n) * P_{n-1}`. -/
theorem X_mul_discreteOrthoPoly (n : ℕ) :
    X * discreteOrthoPoly w n =
      C (discreteRecA w (n + 1)) * discreteOrthoPoly w (n + 1) +
      C (discreteRecB w n) * discreteOrthoPoly w n +
      C (discreteRecA w n) * discreteOrthoPoly w (n - 1) := by
  have hraw := X_mul_discreteOrthoPoly_raw hw n
  rw [discreteInner_X_mul_discreteOrthoPoly_succ hw n, discreteInner_X_mul_self hw n] at hraw
  have hlast : (if n = 0 then 0
      else discreteInner w (X * discreteOrthoPoly w (n - 1)) (discreteOrthoPoly w n)) =
      discreteRecA w n := by
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact discreteInner_X_mul_discreteOrthoPoly_succ hw m
  rwa [hlast] at hraw

/-- Pointwise evaluation of the three-term recurrence relation for `discreteOrthoPoly w`. -/
theorem mul_eval_discreteOrthoPoly (n : ℕ) (x : ℝ) :
    x * (discreteOrthoPoly w n).eval x =
      discreteRecA w (n + 1) * (discreteOrthoPoly w (n + 1)).eval x +
      discreteRecB w n * (discreteOrthoPoly w n).eval x +
      discreteRecA w n * (discreteOrthoPoly w (n - 1)).eval x := by
  simpa using congrArg (Polynomial.eval x) (X_mul_discreteOrthoPoly hw n)

/-- Denominator-cleared Christoffel--Darboux identity for `discreteOrthoPoly w` valid for all
`x, y : ℝ`. -/
theorem sub_mul_sum_eval_discreteOrthoPoly (n : ℕ) (x y : ℝ) :
    (x - y) * ∑ k ∈ Finset.range (n + 1),
        (discreteOrthoPoly w k).eval x * (discreteOrthoPoly w k).eval y =
      discreteRecA w (n + 1) *
        ((discreteOrthoPoly w (n + 1)).eval x * (discreteOrthoPoly w n).eval y -
          (discreteOrthoPoly w n).eval x * (discreteOrthoPoly w (n + 1)).eval y) := by
  have hstep : ∀ k : ℕ,
      (x - y) * ((discreteOrthoPoly w k).eval x * (discreteOrthoPoly w k).eval y) =
        discreteRecA w (k + 1) *
          ((discreteOrthoPoly w (k + 1)).eval x * (discreteOrthoPoly w k).eval y -
            (discreteOrthoPoly w k).eval x * (discreteOrthoPoly w (k + 1)).eval y) -
        discreteRecA w k *
          ((discreteOrthoPoly w k).eval x * (discreteOrthoPoly w (k - 1)).eval y -
            (discreteOrthoPoly w (k - 1)).eval x * (discreteOrthoPoly w k).eval y) := by
    intro k
    have hx := mul_eval_discreteOrthoPoly hw k x
    have hy := mul_eval_discreteOrthoPoly hw k y
    have hid : (x - y) * ((discreteOrthoPoly w k).eval x * (discreteOrthoPoly w k).eval y) =
        (x * (discreteOrthoPoly w k).eval x) * (discreteOrthoPoly w k).eval y -
          (discreteOrthoPoly w k).eval x * (y * (discreteOrthoPoly w k).eval y) := by ring
    rw [hid, hx, hy]; ring
  induction n with
  | zero => rw [Finset.sum_range_one, hstep 0, discreteRecA_zero]; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, hstep (m + 1)]
    simp only [Nat.add_sub_cancel]; ring

/-- Christoffel--Darboux kernel formula for `discreteOrthoPoly w` for distinct points `x ≠ y`. -/
theorem sum_eval_discreteOrthoPoly_mul_eq_div (n : ℕ) {x y : ℝ} (hxy : x ≠ y) :
    ∑ k ∈ Finset.range (n + 1),
        (discreteOrthoPoly w k).eval x * (discreteOrthoPoly w k).eval y =
      discreteRecA w (n + 1) *
        ((discreteOrthoPoly w (n + 1)).eval x * (discreteOrthoPoly w n).eval y -
          (discreteOrthoPoly w n).eval x * (discreteOrthoPoly w (n + 1)).eval y) /
        (x - y) := by
  rw [eq_div_iff (sub_ne_zero.mpr hxy), mul_comm]
  exact sub_mul_sum_eval_discreteOrthoPoly hw n x y

/-- Leading power moment `∑' k : ℕ, P_n(k) k^n w(k) = 1 / a_n`. -/
theorem tsum_eval_discreteOrthoPoly_mul_pow_self (n : ℕ) :
    ∑' k : ℕ, (discreteOrthoPoly w n).eval (k : ℝ) * (k : ℝ) ^ n * w k =
      1 / discreteLeadCoeff w n := by
  let Q : ℝ[X] := discreteOrthoPoly w n - C (discreteLeadCoeff w n) * X ^ n
  have hQ_zero : discreteInner w (discreteOrthoPoly w n) Q = 0 := by
    refine discreteInner_discreteOrthoPoly_eq_zero_of_coeff_eq_zero hw fun k hk ↦ ?_
    simp only [Q, coeff_sub, coeff_C_mul, coeff_X_pow]
    rcases eq_or_lt_of_le hk with rfl | hlt
    · simp [discreteLeadCoeff_def]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_discreteOrthoPoly hw n]; exact hlt),
        ite_eq_right hlt.ne', mul_zero, sub_zero]
  simp only [Q] at hQ_zero
  rw [discreteInner_sub_right hw, discreteInner_C_mul_right,
    discreteInner_discreteOrthoPoly_self hw n] at hQ_zero
  have heq : ∑' k : ℕ, (discreteOrthoPoly w n).eval (k : ℝ) * (k : ℝ) ^ n * w k =
      discreteInner w (discreteOrthoPoly w n) (X ^ n) := tsum_congr fun _ ↦ by simp
  rw [heq, eq_div_iff (discreteLeadCoeff_ne_zero hw n)]
  linarith

/-- Next-to-leading power moment `∑' k : ℕ, P_n(k) k^{n+1} w(k) = -b_{n+1} / (a_{n+1} a_n)`. -/
theorem tsum_eval_discreteOrthoPoly_mul_pow_succ (n : ℕ) :
    ∑' k : ℕ, (discreteOrthoPoly w n).eval (k : ℝ) * (k : ℝ) ^ (n + 1) * w k =
      -discreteSubleadCoeff w (n + 1) /
        (discreteLeadCoeff w (n + 1) * discreteLeadCoeff w n) := by
  let Q : ℝ[X] := discreteOrthoPoly w (n + 1) -
    C (discreteLeadCoeff w (n + 1)) * X ^ (n + 1) -
    C (discreteSubleadCoeff w (n + 1)) * X ^ n
  have hQ_zero : discreteInner w (discreteOrthoPoly w n) Q = 0 := by
    refine discreteInner_discreteOrthoPoly_eq_zero_of_coeff_eq_zero hw fun k hk ↦ ?_
    simp only [Q, coeff_sub, coeff_C_mul, coeff_X_pow]
    rcases (by omega : k = n ∨ k = n + 1 ∨ n + 1 < k) with rfl | rfl | hgt
    · simp [discreteSubleadCoeff_succ]
    · simp [discreteLeadCoeff_def]
    · rw [coeff_eq_zero_of_natDegree_lt
          (by rw [natDegree_discreteOrthoPoly hw (n + 1)]; exact hgt),
        ite_eq_right hgt.ne', ite_eq_right (by omega : k ≠ n),
        mul_zero, mul_zero, sub_zero, sub_zero]
  simp only [Q] at hQ_zero
  rw [discreteInner_sub_right hw, discreteInner_sub_right hw,
    discreteInner_C_mul_right, discreteInner_C_mul_right,
    discreteInner_discreteOrthoPoly_of_ne hw (Nat.ne_of_lt (Nat.lt_succ_self n))] at hQ_zero
  have heq0 : discreteInner w (discreteOrthoPoly w n) (X ^ n) = 1 / discreteLeadCoeff w n := by
    rw [← tsum_eval_discreteOrthoPoly_mul_pow_self hw n, discreteInner_def]
    exact tsum_congr fun _ ↦ by simp
  have heq1 : ∑' k : ℕ, (discreteOrthoPoly w n).eval (k : ℝ) * (k : ℝ) ^ (n + 1) * w k =
      discreteInner w (discreteOrthoPoly w n) (X ^ (n + 1)) := tsum_congr fun _ ↦ by simp
  rw [heq0] at hQ_zero
  have ha0 : discreteLeadCoeff w n ≠ 0 := discreteLeadCoeff_ne_zero hw n
  have ha1 : discreteLeadCoeff w (n + 1) ≠ 0 := discreteLeadCoeff_ne_zero hw (n + 1)
  rw [heq1, eq_div_iff (mul_ne_zero ha1 ha0)]
  field_simp [ha0] at hQ_zero
  linarith

/-- Second-above-degree power moment
`∑' k : ℕ, P_n(k) k^{n+2} w(k) =`
`b_{n+2} b_{n+1} / (a_{n+2} a_{n+1} a_n) - c_{n+2} / (a_{n+2} a_n)`. -/
theorem tsum_eval_discreteOrthoPoly_mul_pow_add_two (n : ℕ) :
    ∑' k : ℕ, (discreteOrthoPoly w n).eval (k : ℝ) * (k : ℝ) ^ (n + 2) * w k =
      discreteSubleadCoeff w (n + 2) * discreteSubleadCoeff w (n + 1) /
        (discreteLeadCoeff w (n + 2) * discreteLeadCoeff w (n + 1) * discreteLeadCoeff w n) -
      discreteSubsubleadCoeff w (n + 2) /
        (discreteLeadCoeff w (n + 2) * discreteLeadCoeff w n) := by
  let Q : ℝ[X] := discreteOrthoPoly w (n + 2) -
    C (discreteLeadCoeff w (n + 2)) * X ^ (n + 2) -
    C (discreteSubleadCoeff w (n + 2)) * X ^ (n + 1) -
    C (discreteSubsubleadCoeff w (n + 2)) * X ^ n
  have hQ_zero : discreteInner w (discreteOrthoPoly w n) Q = 0 := by
    refine discreteInner_discreteOrthoPoly_eq_zero_of_coeff_eq_zero hw fun k hk ↦ ?_
    simp only [Q, coeff_sub, coeff_C_mul, coeff_X_pow]
    rcases (by omega : k = n ∨ k = n + 1 ∨ k = n + 2 ∨ n + 2 < k) with rfl | rfl | rfl | hgt
    · simp [discreteSubsubleadCoeff_add_two]
    · simp [discreteSubleadCoeff_succ]
    · simp [discreteLeadCoeff_def]
    · rw [coeff_eq_zero_of_natDegree_lt
          (by rw [natDegree_discreteOrthoPoly hw (n + 2)]; exact hgt),
        ite_eq_right hgt.ne', ite_eq_right (by omega : k ≠ n + 1),
        ite_eq_right (by omega : k ≠ n),
        mul_zero, mul_zero, mul_zero, sub_zero, sub_zero, sub_zero]
  simp only [Q] at hQ_zero
  rw [discreteInner_sub_right hw, discreteInner_sub_right hw, discreteInner_sub_right hw,
    discreteInner_C_mul_right, discreteInner_C_mul_right, discreteInner_C_mul_right,
    discreteInner_discreteOrthoPoly_of_ne hw (by omega : n ≠ n + 2)] at hQ_zero
  have heq0 : discreteInner w (discreteOrthoPoly w n) (X ^ n) = 1 / discreteLeadCoeff w n := by
    rw [← tsum_eval_discreteOrthoPoly_mul_pow_self hw n, discreteInner_def]
    exact tsum_congr fun _ ↦ by simp
  have heq1 : discreteInner w (discreteOrthoPoly w n) (X ^ (n + 1)) =
      -discreteSubleadCoeff w (n + 1) /
        (discreteLeadCoeff w (n + 1) * discreteLeadCoeff w n) := by
    rw [← tsum_eval_discreteOrthoPoly_mul_pow_succ hw n, discreteInner_def]
    exact tsum_congr fun _ ↦ by simp
  have heq2 : ∑' k : ℕ, (discreteOrthoPoly w n).eval (k : ℝ) * (k : ℝ) ^ (n + 2) * w k =
      discreteInner w (discreteOrthoPoly w n) (X ^ (n + 2)) := tsum_congr fun _ ↦ by simp
  rw [heq0, heq1] at hQ_zero
  have ha0 : discreteLeadCoeff w n ≠ 0 := discreteLeadCoeff_ne_zero hw n
  have ha1 : discreteLeadCoeff w (n + 1) ≠ 0 := discreteLeadCoeff_ne_zero hw (n + 1)
  have ha2 : discreteLeadCoeff w (n + 2) ≠ 0 := discreteLeadCoeff_ne_zero hw (n + 2)
  rw [heq2]
  field_simp [ha0, ha1, ha2] at hQ_zero ⊢
  linarith

end Orthonormal

end Papers.arxiv_2107_00943

end
