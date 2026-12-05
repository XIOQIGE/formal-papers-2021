module

/- Source paper attribution (adapted work):
   Adapted from: Taekyun Kim and Dae San Kim, "A finite sum involving generalized falling
   factorial polynomials and degenerate Eulerian polynomials", arXiv:2112.11039 (v1),
   https://arxiv.org/abs/2112.11039 (DOI: 10.1142/S0218348X22401910).
   Copyright (c) 2021 Taekyun Kim, Dae San Kim. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (see CC BY 4.0 Section 5 disclaimer of warranties). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the original authors
   is implied.
-/

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import Papers.arxiv_2112_11039.Preliminaries

/-!
# Degenerate Eulerian Polynomials, Generating Series, Finite Sums, and Stirling Identities

Formalization of Section 3 (together with classical Eulerian preliminaries `\eqref{8}`--`\eqref{11}`
of Section 1) of Taekyun Kim and Dae San Kim, *A finite sum involving generalized falling factorial
polynomials and degenerate Eulerian polynomials* (`arXiv:2112.11039v1`).

## Main declarations

- `PowerSeries.degFallingMomentSeries`, `degenerateEulerianPoly`,
  `PowerSeries.one_sub_X_pow_mul_degFallingMomentSeries`,
  `PowerSeries.degenerateEulerianPoly_mul_invOneSubPow`,
  `hasSum_degenerateDescFactorial_mul_pow`, `tsum_degenerateDescFactorial_mul_pow`: degenerate
  falling-moment series, degenerate Eulerian polynomials $A_{n, \lambda}(X)$, formal rational
  generating identities, and convergent real series on $|x| < 1$.
- `degenerateEulerianNumber`, `coeff_degenerateEulerianPoly`, `degenerateEulerianPoly_eq_sum`,
  `eval_degenerateEulerianPoly_eq_sum`, `degenerateEulerianNumber_zero_left`,
  `degenerateEulerianPoly_zero_left`, `degenerateEulerianPoly_zero_left_of_pos`: degenerate
  Eulerian numbers $\genfrac{\langle}{\rangle}{0pt}{}{n}{m}_\lambda$, monomial expansion, and
  classical $\lambda = 0$ specializations.
- `X_mul_degenerateEulerianPoly_sub_sum`, `mul_eval_degenerateEulerianPoly_sub_sum`,
  `degenerateEulerianPoly_eq_sum_lt`, `eval_degenerateEulerianPoly_eq_sum_lt`,
  `PowerSeries.degEulerianExpSeries`, `PowerSeries.degEulerianExpSeries_mul_sub_eq_C`,
  `PowerSeries.degEulerianExpSeries_eq`, `PowerSeries.eulerianExpSeries_eq`: binomial recurrence
  relations and formal exponential generating series for $A_{n, \lambda}(t)$.
- `carlitzDegenerateEulerianPoly`, `carlitzDegenerateEulerianPoly_eq_X_mul`,
  `natDegree_degenerateEulerianPoly_le`, `degenerateEulerianNumber_self`,
  `degenerateEulerianNumber_pred`, `natDegree_degenerateEulerianPoly`,
  `degree_degenerateEulerianPoly`, `degenerateEulerianPoly_neg_one_two_counterexample`: Carlitz's
  variant $E_{n, \lambda}(X) = X A_{n, \lambda}(X)$ ($n \ge 1$), vanishing of
  $\genfrac{\langle}{\rangle}{0pt}{}{n}{n}_\lambda$, leading coefficient
  $\langle 1 \rangle_{n, \lambda}$, sharp degree equality, and degree drop at $\lambda = -1, n = 2$.
- `one_sub_X_pow_mul_sum_Icc_degenerateDescFactorial`,
  `sum_Icc_degenerateDescFactorial_mul_pow_eq_degenerateEulerianPoly`,
  `sum_Icc_degenerateDescFactorial_mul_pow_eq_degenerateEulerianPoly_succ`,
  `printed_theorem8_rhs_sub_lhs`, `theorem8_printed_counterexample`: finite power-weighted falling
  factorial sums $\sum_{k=1}^m (k)_{n, \lambda} x^k$, exact difference with the printed form, and
  counterexample.
- `degenerateAscPochhammer_succ_left`, `degenerateAscPochhammer_comp_X_add_C`,
  `unsignedDegStirlingFirst_succ_succ_eq_sum`, `theorem11_printed_counterexample`: rising
  degenerate Pochhammer shift identities, unsigned degenerate Stirling recurrence, and
  counterexample to the printed second summand.
- `exists_section3_witness`: concrete non-degenerate real witness.

## Source correspondence

Source file: `main.tex`:

- `\eqref{8}`--`\eqref{11}` (classical Eulerian numbers, polynomials, and generating series):
  `degenerateEulerianNumber_zero_left`, `degenerateEulerianPoly_zero_left_of_pos`,
  `degenerateEulerianPoly_zero_left`, `hasSum_pow_mul_pow_eq_degenerateEulerianPoly_zero`,
  `PowerSeries.degEulerianExpSeries_zero_left`, `PowerSeries.eulerianExpSeries_eq`.
- `\eqref{36}`--`\eqref{38}` and Theorem 6 (degenerate Eulerian polynomials and numbers):
  `PowerSeries.degFallingMomentSeries`, `degenerateEulerianPoly`,
  `PowerSeries.one_sub_X_pow_mul_degFallingMomentSeries`,
  `PowerSeries.degenerateEulerianPoly_mul_invOneSubPow`,
  `hasSum_degenerateDescFactorial_mul_pow`, `tsum_degenerateDescFactorial_mul_pow`,
  `degenerateEulerianNumber`, `coeff_degenerateEulerianPoly`, `degenerateEulerianPoly_eq_sum`,
  `eval_degenerateEulerianPoly_eq_sum`, `eval_degenerateEulerianPoly_eq_sum_real`.
- Remark 7(a)--7(b) (Carlitz variant, vanishing of the $n$-th coefficient, and degree):
  `carlitzDegenerateEulerianPoly`, `PowerSeries.carlitzDegenerateEulerianPoly_mul_invOneSubPow`,
  `carlitzDegenerateEulerianPoly_eq_X_mul`, `degenerateEulerianNumber_self`,
  `natDegree_degenerateEulerianPoly_le`, `degenerateEulerianNumber_pred`,
  `natDegree_degenerateEulerianPoly`, `degree_degenerateEulerianPoly`,
  `degenerateEulerianPoly_neg_one_two_counterexample`.
- `\eqref{39}`--`\eqref{41}` and Theorem 8 (finite sum $\sum_{k=1}^m (k)_{n, \lambda} x^k$):
  `one_sub_X_pow_mul_sum_Icc_degenerateDescFactorial`,
  `sum_Icc_degenerateDescFactorial_mul_pow_eq_degenerateEulerianPoly`,
  `sum_Icc_degenerateDescFactorial_mul_pow_eq_degenerateEulerianPoly_real`,
  `sum_Icc_degenerateDescFactorial_mul_pow_eq_degenerateEulerianPoly_succ`,
  `sum_Icc_degenerateDescFactorial_mul_pow_eq_degenerateEulerianPoly_succ_real`,
  `printed_theorem8_rhs_sub_lhs`, `theorem8_printed_counterexample`.
- `\eqref{42}` and Theorem 9 (exponential generating function of $A_{n, \lambda}(t)$):
  `PowerSeries.degEulerianExpSeries`, `PowerSeries.degEulerianExpSeries_eq`,
  `PowerSeries.degEulerianExpSeries_eq_real`.
- `\eqref{43}`--`\eqref{44}` and Theorem 10 (recurrence relation for $A_{n, \lambda}(t)$):
  `PowerSeries.degEulerianExpSeries_mul_sub_eq_C`, `X_mul_degenerateEulerianPoly_sub_sum`,
  `mul_eval_degenerateEulerianPoly_sub_sum`, `degenerateEulerianPoly_eq_sum_lt`,
  `eval_degenerateEulerianPoly_eq_sum_lt`, `eval_degenerateEulerianPoly_eq_sum_lt_real`.
- `\eqref{45}`--`\eqref{46}` and Theorem 11 (unsigned degenerate Stirling recurrence):
  `degenerateAscPochhammer_succ_left`, `degenerateAscPochhammer_comp_X_add_C`,
  `unsignedDegStirlingFirst_succ_succ_eq_sum`, `unsignedDegStirlingFirst_succ_succ_eq_sum_real`,
  `theorem11_printed_counterexample`.
-/

@[expose] public section

open Finset Polynomial
open scoped Topology PowerSeries

namespace Papers.arxiv_2112_11039

/-! ### Degenerate falling-moment series, degenerate Eulerian polynomials, and numbers -/

section DegFallingMomentSeries

variable {R : Type*} [CommRing R]

private lemma coe_sub_ps (p q : R[X]) : ((p - q : R[X]) : R⟦X⟧) = (p : R⟦X⟧) - (q : R⟦X⟧) :=
  Polynomial.coeToPowerSeries.ringHom.map_sub p q

private lemma coe_sum_ps {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    ((∑ i ∈ s, f i : R[X]) : R⟦X⟧) = ∑ i ∈ s, (f i : R⟦X⟧) :=
  map_sum Polynomial.coeToPowerSeries.ringHom f s

/-- The formal degenerate falling-moment generating series
$\sum_{j=0}^{\infty} (j + 1)_{n, \lambda} X^j \in R\llbracket X \rrbracket$. -/
def PowerSeries.degFallingMomentSeries (lam : R) (n : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun j ↦ degenerateDescFactorial lam ((j : R) + 1) n

/-- Unfolding identity for `PowerSeries.degFallingMomentSeries`. -/
theorem PowerSeries.degFallingMomentSeries_def (lam : R) (n : ℕ) :
    PowerSeries.degFallingMomentSeries lam n =
      PowerSeries.mk fun j ↦ degenerateDescFactorial lam ((j : R) + 1) n := rfl
@[simp, grind =] theorem PowerSeries.coeff_degFallingMomentSeries (lam : R) (n j : ℕ) :
    PowerSeries.coeff j (PowerSeries.degFallingMomentSeries lam n) =
      degenerateDescFactorial lam ((j : R) + 1) n := PowerSeries.coeff_mk _ _
@[simp] theorem PowerSeries.constantCoeff_degFallingMomentSeries (lam : R) (n : ℕ) :
    PowerSeries.constantCoeff (PowerSeries.degFallingMomentSeries lam n) =
      degenerateDescFactorial lam 1 n := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_degFallingMomentSeries]
  simp
@[simp] theorem PowerSeries.degFallingMomentSeries_zero (lam : R) :
    PowerSeries.degFallingMomentSeries lam 0 = PowerSeries.mk 1 := by ext j; simp
@[simp] theorem PowerSeries.map_degFallingMomentSeries {S : Type*} [CommRing S] (f : R →+* S)
    (lam : R) (n : ℕ) :
    PowerSeries.map f (PowerSeries.degFallingMomentSeries lam n) =
      PowerSeries.degFallingMomentSeries (f lam) n := by
  ext j; simp [RingHom.map_degenerateDescFactorial]

/-- The $n$-th degenerate Eulerian polynomial $A_{n, \lambda}(X) \in R[X]$, defined from the
rational generating relation $(1 - X)^{n + 1} \sum_{j=0}^\infty (j + 1)_{n, \lambda} X^j$. -/
noncomputable def degenerateEulerianPoly (lam : R) (n : ℕ) : R[X] :=
  ∑ m ∈ Finset.range (n + 1),
    C (PowerSeries.coeff m
      ((1 - PowerSeries.X) ^ (n + 1) * PowerSeries.degFallingMomentSeries lam n)) * X ^ m

/-- Unfolding identity for `degenerateEulerianPoly`. -/
theorem degenerateEulerianPoly_def (lam : R) (n : ℕ) :
    degenerateEulerianPoly lam n =
      ∑ m ∈ Finset.range (n + 1),
        C (PowerSeries.coeff m
          ((1 - PowerSeries.X) ^ (n + 1) * PowerSeries.degFallingMomentSeries lam n)) * X ^ m :=
  rfl

private noncomputable def degEulerianStirlingPoly (lam : R) (n : ℕ) : R[X] :=
  C (degStirlingSecond lam n 0) * (1 - X) ^ n +
    ∑ d ∈ Finset.range n,
      C (degStirlingSecond lam n (d + 1) * ((d + 1).factorial : R)) *
        (X ^ d * (1 - X) ^ (n - (d + 1)))

private lemma coe_degEulerianStirlingPoly (lam : R) (n : ℕ) :
    ((degEulerianStirlingPoly lam n : R[X]) : R⟦X⟧) =
      (1 - PowerSeries.X) ^ (n + 1) * PowerSeries.degFallingMomentSeries lam n := by
  have hmk : ∀ d < n, (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) *
      PowerSeries.mk (fun j ↦ ((j + 1).choose (d + 1) : R)) =
      PowerSeries.X ^ d * (1 - PowerSeries.X) ^ (n - (d + 1)) := fun d hd ↦ by
    have h1 : (PowerSeries.mk fun j ↦ ((j + 1).choose (d + 1) : R) : R⟦X⟧) =
        PowerSeries.X ^ d * (PowerSeries.invOneSubPow R (d + 2)).val := by
      ext j; rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul',
        PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
      split_ifs with hdj
      · rw [PowerSeries.coeff_mk, show d + 1 + (j - d) = j + 1 by omega]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    rw [h1, mul_left_comm, show n + 1 = (n - (d + 1)) + (d + 2) by omega,
      PowerSeries.one_sub_pow_add_mul_invOneSubPow_val_eq_one_sub_pow]
  have hseries : PowerSeries.degFallingMomentSeries lam n =
      PowerSeries.C (degStirlingSecond lam n 0) * PowerSeries.mk 1 +
        ∑ d ∈ Finset.range n,
          PowerSeries.C (degStirlingSecond lam n (d + 1) * ((d + 1).factorial : R)) *
            PowerSeries.mk (fun j ↦ ((j + 1).choose (d + 1) : R)) := by
    ext j
    have hj1 : (j : R) + 1 = ((j + 1 : ℕ) : R) := by push_cast; rfl
    rw [PowerSeries.coeff_degFallingMomentSeries, hj1,
      degenerateDescFactorial_eq_sum_degStirlingSecond, Finset.sum_range_succ', map_add,
      map_sum (PowerSeries.coeff j), PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, Pi.one_apply,
      mul_one, descPochhammer_zero, Polynomial.eval_one, mul_one, add_comm]
    congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]
  rw [hseries, mul_add, Finset.mul_sum]
  have h0 : (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) *
      (PowerSeries.C (degStirlingSecond lam n 0) * PowerSeries.mk 1) =
      PowerSeries.C (degStirlingSecond lam n 0) * (1 - PowerSeries.X) ^ n := by
    rw [pow_succ]; linear_combination (PowerSeries.C (degStirlingSecond lam n 0) *
      (1 - PowerSeries.X : R⟦X⟧) ^ n) * PowerSeries.mk_one_mul_one_sub_eq_one R
  have hsum : ∑ d ∈ Finset.range n, (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) *
        (PowerSeries.C (degStirlingSecond lam n (d + 1) * ((d + 1).factorial : R)) *
          PowerSeries.mk fun j ↦ ((j + 1).choose (d + 1) : R)) =
      ∑ d ∈ Finset.range n,
        PowerSeries.C (degStirlingSecond lam n (d + 1) * ((d + 1).factorial : R)) *
          (PowerSeries.X ^ d * (1 - PowerSeries.X) ^ (n - (d + 1))) :=
    Finset.sum_congr rfl fun d hd ↦ by
      rw [← mul_assoc, mul_comm ((1 - PowerSeries.X : R⟦X⟧) ^ (n + 1)), mul_assoc,
        hmk d (Finset.mem_range.mp hd)]
  rw [h0, hsum, degEulerianStirlingPoly, Polynomial.coe_add, coe_sum_ps]
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, coe_sub_ps, Polynomial.coe_C,
    Polynomial.coe_X, Polynomial.coe_one]

private lemma natDegree_one_sub_X_pow_le (k : ℕ) : ((1 - X : R[X]) ^ k).natDegree ≤ k :=
  le_trans Polynomial.natDegree_pow_le (by
    have h1 : (1 - X : R[X]).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) Polynomial.natDegree_X_le)
    simpa using Nat.mul_le_mul_left k h1)

private lemma natDegree_degEulerianStirlingPoly_le_pred (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    (degEulerianStirlingPoly lam n).natDegree ≤ n - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hzero : C (degStirlingSecond lam (k + 1) 0) * (1 - X : R[X]) ^ (k + 1) = 0 := by simp
  rw [degEulerianStirlingPoly, hzero, zero_add, Nat.add_sub_cancel]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
  have hdk : d < k + 1 := Finset.mem_range.mp hd
  refine le_trans (Polynomial.natDegree_C_mul_le _ _)
    (le_trans (Polynomial.natDegree_mul_le (p := X ^ d) (q := (1 - X) ^ (k + 1 - (d + 1)))) ?_)
  have hX : (X ^ d : R[X]).natDegree ≤ d := Polynomial.natDegree_X_pow_le d
  have h1X := natDegree_one_sub_X_pow_le (R := R) (k + 1 - (d + 1)); omega

private lemma degEulerianStirlingPoly_eq_degenerateEulerianPoly (lam : R) (n : ℕ) :
    degEulerianStirlingPoly lam n = degenerateEulerianPoly lam n := by
  have hdeg : (degEulerianStirlingPoly lam n).natDegree ≤ n := by
    rcases n with _ | k
    · simp [degEulerianStirlingPoly]
    · exact le_trans (natDegree_degEulerianStirlingPoly_le_pred lam (Nat.succ_pos k)) (by omega)
  ext m; rw [degenerateEulerianPoly_def, ← coe_degEulerianStirlingPoly, finsetSum_coeff]
  simp_rw [Polynomial.coeff_coe, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hm
  · rfl
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Degenerate Stirling-basis expansion of `degenerateEulerianPoly`. -/
theorem degenerateEulerianPoly_eq_add_sum_degStirlingSecond (lam : R) (n : ℕ) :
    degenerateEulerianPoly lam n =
      C (degStirlingSecond lam n 0) * (1 - X) ^ n +
        ∑ d ∈ Finset.range n,
          C (degStirlingSecond lam n (d + 1) * ((d + 1).factorial : R)) *
            (X ^ d * (1 - X) ^ (n - (d + 1))) :=
  (degEulerianStirlingPoly_eq_degenerateEulerianPoly lam n).symm

/-- Formal polynomial-series identity
$(1 - X)^{n + 1} \sum_{j=0}^\infty (j + 1)_{n, \lambda} X^j = A_{n, \lambda}(X)$ in
$R\llbracket X \rrbracket$. -/
theorem PowerSeries.one_sub_X_pow_mul_degFallingMomentSeries (lam : R) (n : ℕ) :
    (1 - PowerSeries.X) ^ (n + 1) * PowerSeries.degFallingMomentSeries lam n =
      (degenerateEulerianPoly lam n : R⟦X⟧) := by
  rw [← degEulerianStirlingPoly_eq_degenerateEulerianPoly, coe_degEulerianStirlingPoly]

/-- Every coefficient above degree $n$ of
$(1 - X)^{n + 1} \sum_{j=0}^\infty (j + 1)_{n, \lambda} X^j$ vanishes. -/
theorem PowerSeries.coeff_one_sub_X_pow_mul_degFallingMomentSeries_eq_zero (lam : R) {n m : ℕ}
    (hm : n < m) :
    PowerSeries.coeff m
      ((1 - PowerSeries.X) ^ (n + 1) * PowerSeries.degFallingMomentSeries lam n) = 0 := by
  rw [PowerSeries.one_sub_X_pow_mul_degFallingMomentSeries, Polynomial.coeff_coe,
    ← degEulerianStirlingPoly_eq_degenerateEulerianPoly]
  refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
  rcases n with _ | k
  · have h0 : degEulerianStirlingPoly lam 0 = 1 := by simp [degEulerianStirlingPoly]
    rw [h0, Polynomial.natDegree_one]; exact hm
  · exact lt_of_le_of_lt (natDegree_degEulerianStirlingPoly_le_pred lam (Nat.succ_pos k))
      (by omega)

/-- Formal rational generating identity
$A_{n, \lambda}(X) \cdot (1 - X)^{-(n + 1)} = \sum_{j=0}^\infty (j + 1)_{n, \lambda} X^j$
in $R\llbracket X \rrbracket$ over any commutative ring $R$. -/
theorem PowerSeries.degenerateEulerianPoly_mul_invOneSubPow (lam : R) (n : ℕ) :
    (degenerateEulerianPoly lam n : R⟦X⟧) * (PowerSeries.invOneSubPow R (n + 1)).val =
      PowerSeries.degFallingMomentSeries lam n := by
  have hinv : (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) * (PowerSeries.invOneSubPow R (n + 1)).val = 1 :=
    by simpa using PowerSeries.one_sub_pow_add_mul_invOneSubPow_val_eq_one_sub_pow R 0 (n + 1)
  rw [← PowerSeries.one_sub_X_pow_mul_degFallingMomentSeries,
    mul_comm ((1 - PowerSeries.X : R⟦X⟧) ^ (n + 1)), mul_assoc, hinv, mul_one]

/-- Convergent real power-series identity
$\sum_{j=0}^\infty (j + 1)_{n, \lambda} x^j = \frac{A_{n, \lambda}(x)}{(1 - x)^{n + 1}}$
for every $\lambda \in \mathbb{R}$, $n \in \mathbb{N}$, and $|x| < 1$. -/
theorem hasSum_degenerateDescFactorial_mul_pow (lam : ℝ) (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun j : ℕ ↦ degenerateDescFactorial lam ((j : ℝ) + 1) n * x ^ j)
      ((degenerateEulerianPoly lam n).eval x / (1 - x) ^ (n + 1)) := by
  have hx1 : 1 - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
  have hnorm : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have h0 : HasSum (fun j : ℕ ↦ degStirlingSecond lam n 0 * x ^ j)
      (degStirlingSecond lam n 0 * (1 - x) ^ n / (1 - x) ^ (n + 1)) := by
    have hg : HasSum (fun j : ℕ ↦ degStirlingSecond lam n 0 * x ^ j)
        (degStirlingSecond lam n 0 * (1 / (1 - x))) := by
      simpa using (hasSum_choose_mul_geometric_of_norm_lt_one 0 hnorm).mul_left
        (degStirlingSecond lam n 0)
    have hval : degStirlingSecond lam n 0 * (1 / (1 - x)) =
        degStirlingSecond lam n 0 * (1 - x) ^ n / (1 - x) ^ (n + 1) := by
      have hpow0 : (1 - x) ^ n ≠ 0 := pow_ne_zero n hx1
      rw [pow_succ']; field_simp [hx1, hpow0]
    rwa [hval] at hg
  have hd : ∀ d ∈ Finset.range n,
      HasSum (fun j ↦ degStirlingSecond lam n (d + 1) * ((d + 1).factorial : ℝ) *
          (((j + 1).choose (d + 1) : ℝ) * x ^ j))
        (degStirlingSecond lam n (d + 1) * ((d + 1).factorial : ℝ) *
          (x ^ d * (1 - x) ^ (n - (d + 1))) / (1 - x) ^ (n + 1)) := by
    intro d hd_mem
    have hdn : d < n := Finset.mem_range.mp hd_mem
    have hch : HasSum (fun j : ℕ ↦ ((j + 1).choose (d + 1) : ℝ) * x ^ j)
        (x ^ d / (1 - x) ^ (d + 2)) := by
      have hg := (hasSum_choose_mul_geometric_of_norm_lt_one (d + 1) hnorm).mul_left (x ^ d)
      rw [mul_one_div] at hg; rw [← hasSum_nat_add_iff' d]
      have hz : ∑ i ∈ Finset.range d, ((i + 1).choose (d + 1) : ℝ) * x ^ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.mp hi; omega), Nat.cast_zero,
            zero_mul]
      rw [hz, sub_zero]
      exact hg.congr_fun fun j ↦ by rw [show j + d + 1 = j + (d + 1) by omega, pow_add]; ring
    have hs := hch.mul_left (degStirlingSecond lam n (d + 1) * ((d + 1).factorial : ℝ))
    have hexp : (1 - x) ^ (n + 1) = (1 - x) ^ (n - (d + 1)) * (1 - x) ^ (d + 2) := by
      rw [← pow_add, show n - (d + 1) + (d + 2) = n + 1 by omega]
    have hval : degStirlingSecond lam n (d + 1) * ((d + 1).factorial : ℝ) *
        (x ^ d / (1 - x) ^ (d + 2)) =
        degStirlingSecond lam n (d + 1) * ((d + 1).factorial : ℝ) *
          (x ^ d * (1 - x) ^ (n - (d + 1))) / (1 - x) ^ (n + 1) := by
      rw [hexp]; field_simp [pow_ne_zero (n - (d + 1)) hx1, pow_ne_zero (d + 2) hx1]
    rwa [hval] at hs
  have heval : (degenerateEulerianPoly lam n).eval x / (1 - x) ^ (n + 1) =
      degStirlingSecond lam n 0 * (1 - x) ^ n / (1 - x) ^ (n + 1) +
        ∑ d ∈ Finset.range n, degStirlingSecond lam n (d + 1) * ((d + 1).factorial : ℝ) *
          (x ^ d * (1 - x) ^ (n - (d + 1))) / (1 - x) ^ (n + 1) := by
    rw [degenerateEulerianPoly_eq_add_sum_degStirlingSecond, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_finsetSum, add_div, Finset.sum_div]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_assoc]
  rw [heval]; refine (h0.add (hasSum_sum hd)).congr_fun fun j ↦ ?_
  rw [show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; rfl,
    degenerateDescFactorial_eq_sum_degStirlingSecond, Finset.sum_range_succ', add_mul,
    Finset.sum_mul, descPochhammer_zero, Polynomial.eval_one, mul_one, add_comm]
  congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]; ring

/-- `tsum` evaluation
$\frac{A_{n, \lambda}(x)}{(1 - x)^{n + 1}} = \sum_{j=0}^\infty (j + 1)_{n, \lambda} x^j$
on $|x| < 1$. -/
theorem tsum_degenerateDescFactorial_mul_pow (lam : ℝ) (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    (degenerateEulerianPoly lam n).eval x / (1 - x) ^ (n + 1) =
      ∑' j : ℕ, degenerateDescFactorial lam ((j : ℝ) + 1) n * x ^ j :=
  (hasSum_degenerateDescFactorial_mul_pow lam n hx).tsum_eq.symm

/-! ### Degenerate Eulerian numbers, coefficient extraction, and classical specialization -/

/-- The degenerate Eulerian number $\genfrac{\langle}{\rangle}{0pt}{}{n}{m}_\lambda \in R$, given
by $\genfrac{\langle}{\rangle}{0pt}{}{0}{m}_\lambda = \delta_{m, 0}$ and
$\genfrac{\langle}{\rangle}{0pt}{}{n}{m}_\lambda =
\sum_{k=0}^{m+1} (-1)^k \binom{n + 1}{k} (m - k + 1)_{n, \lambda}$ for $n \ge 1$. -/
def degenerateEulerianNumber (lam : R) : ℕ → ℕ → R
  | 0, m => if m = 0 then 1 else 0
  | n + 1, m => ∑ k ∈ Finset.range (m + 2),
      (-1 : R) ^ k * ((n + 2).choose k : R) *
        degenerateDescFactorial lam ((m : R) - (k : R) + 1) (n + 1)

/-- Pattern-matching characterization of `degenerateEulerianNumber`. -/
theorem degenerateEulerianNumber_def (lam : R) (n m : ℕ) :
    degenerateEulerianNumber lam n m =
      match n with
      | 0 => if m = 0 then 1 else 0
      | n + 1 => ∑ k ∈ Finset.range (m + 2),
          (-1 : R) ^ k * ((n + 2).choose k : R) *
            degenerateDescFactorial lam ((m : R) - (k : R) + 1) (n + 1) := by cases n <;> rfl
@[simp, grind =] theorem degenerateEulerianNumber_zero_zero (lam : R) :
    degenerateEulerianNumber lam 0 0 = 1 := rfl
@[simp, grind =] theorem degenerateEulerianNumber_zero_succ (lam : R) (m : ℕ) :
    degenerateEulerianNumber lam 0 (m + 1) = 0 := rfl

/-- Explicit alternating-sum formula for `degenerateEulerianNumber` at positive row index. -/
theorem degenerateEulerianNumber_succ (lam : R) (n m : ℕ) :
    degenerateEulerianNumber lam (n + 1) m =
      ∑ k ∈ Finset.range (m + 2), (-1 : R) ^ k * ((n + 2).choose k : R) *
        degenerateDescFactorial lam ((m : R) - (k : R) + 1) (n + 1) := rfl

/-- Ring homomorphisms preserve `degenerateEulerianNumber`. -/
theorem RingHom.map_degenerateEulerianNumber {S : Type*} [CommRing S] (f : R →+* S)
    (lam : R) (n m : ℕ) :
    f (degenerateEulerianNumber lam n m) = degenerateEulerianNumber (f lam) n m := by
  cases n with
  | zero => cases m <;> simp
  | succ n => simp [degenerateEulerianNumber_succ, RingHom.map_degenerateDescFactorial]

private lemma coeff_one_sub_X_pow_ps (d k : ℕ) :
    PowerSeries.coeff k ((1 - PowerSeries.X : R⟦X⟧) ^ d) = (-1 : R) ^ k * (d.choose k : R) := by
  have hcoe : (1 - PowerSeries.X : R⟦X⟧) ^ d = (((1 - X : R[X]) ^ d : R[X]) : R⟦X⟧) := by
    simp [Polynomial.coe_pow]
  rw [hcoe, Polynomial.coeff_coe]
  have hbin : (1 - X : R[X]) ^ d =
      ∑ i ∈ Finset.range (d + 1), C ((-1 : R) ^ i * (d.choose i : R)) * X ^ i := by
    rw [sub_eq_add_neg, add_comm, add_pow]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← C_eq_natCast, ← C_1, ← C_neg, ← C_pow,
      C_mul]; ring
  rw [hbin, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]; rw [Finset.sum_ite_eq]
  split_ifs with hlt
  · rfl
  · have hdk : d < k := by simp only [Finset.mem_range, not_lt] at hlt; omega
    rw [Nat.choose_eq_zero_of_lt hdk, Nat.cast_zero, mul_zero]

@[simp, grind =] theorem coeff_degenerateEulerianPoly (lam : R) (n m : ℕ) :
    (degenerateEulerianPoly lam n).coeff m = degenerateEulerianNumber lam n m := by
  rw [← Polynomial.coeff_coe, ← PowerSeries.one_sub_X_pow_mul_degFallingMomentSeries]
  cases n with
  | zero =>
    rw [pow_one, PowerSeries.degFallingMomentSeries_zero, mul_comm,
      PowerSeries.mk_one_mul_one_sub_eq_one]
    cases m <;> simp
  | succ n =>
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k j ↦
        PowerSeries.coeff k ((1 - PowerSeries.X : R⟦X⟧) ^ (n + 2)) *
          PowerSeries.coeff j (PowerSeries.degFallingMomentSeries lam (n + 1))),
      degenerateEulerianNumber_succ, Finset.sum_range_succ _ (m + 1)]
    have hlast : (m : R) - ((m + 1 : ℕ) : R) + 1 = 0 := by push_cast; ring
    rw [hlast, degenerateDescFactorial_zero_arg_succ, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff_one_sub_X_pow_ps, PowerSeries.coeff_degFallingMomentSeries, Nat.cast_sub hkm]

/-- Explicit monomial expansion $A_{n, \lambda}(X) =
\sum_{m=0}^n \genfrac{\langle}{\rangle}{0pt}{}{n}{m}_\lambda X^m$ in $R[X]$. -/
theorem degenerateEulerianPoly_eq_sum (lam : R) (n : ℕ) :
    degenerateEulerianPoly lam n =
      ∑ m ∈ Finset.range (n + 1), C (degenerateEulerianNumber lam n m) * X ^ m := by
  rw [degenerateEulerianPoly_def]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [PowerSeries.one_sub_X_pow_mul_degFallingMomentSeries, Polynomial.coeff_coe,
    coeff_degenerateEulerianPoly]

/-- Evaluation expansion $A_{n, \lambda}(x) =
\sum_{m=0}^n \genfrac{\langle}{\rangle}{0pt}{}{n}{m}_\lambda x^m$ over any commutative ring $R$. -/
theorem eval_degenerateEulerianPoly_eq_sum (lam : R) (n : ℕ) (x : R) :
    (degenerateEulerianPoly lam n).eval x =
      ∑ m ∈ Finset.range (n + 1), degenerateEulerianNumber lam n m * x ^ m := by
  simpa [Polynomial.eval_finsetSum] using
    congrArg (Polynomial.eval x) (degenerateEulerianPoly_eq_sum lam n)

/-- Real specialization of $A_{n, \lambda}(x) =
\sum_{m=0}^n \genfrac{\langle}{\rangle}{0pt}{}{n}{m}_\lambda x^m$. -/
theorem eval_degenerateEulerianPoly_eq_sum_real (lam : ℝ) (n : ℕ) (x : ℝ) :
    (degenerateEulerianPoly lam n).eval x =
      ∑ m ∈ Finset.range (n + 1), degenerateEulerianNumber lam n m * x ^ m :=
  eval_degenerateEulerianPoly_eq_sum lam n x

@[simp] theorem map_degenerateEulerianPoly {S : Type*} [CommRing S] (f : R →+* S)
    (lam : R) (n : ℕ) :
    (degenerateEulerianPoly lam n).map f = degenerateEulerianPoly (f lam) n := by
  rw [degenerateEulerianPoly_eq_sum, degenerateEulerianPoly_eq_sum, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      RingHom.map_degenerateEulerianNumber]
@[simp, grind =] theorem degenerateEulerianPoly_zero (lam : R) :
    degenerateEulerianPoly lam 0 = 1 := by rw [degenerateEulerianPoly_eq_sum]; simp
@[simp, grind =] theorem degenerateEulerianPoly_one (lam : R) :
    degenerateEulerianPoly lam 1 = 1 := by
  rw [degenerateEulerianPoly_eq_add_sum_degStirlingSecond]; simp

/-- Explicit degree-$2$ formula $A_{2, \lambda}(X) = (1 - \lambda) + (1 + \lambda) X$. -/
theorem degenerateEulerianPoly_two (lam : R) :
    degenerateEulerianPoly lam 2 = C (1 - lam) + C (1 + lam) * X := by
  rw [degenerateEulerianPoly_eq_add_sum_degStirlingSecond,
    show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
  have h21 : degStirlingSecond lam (1 + 1) (0 + 1) = 1 - lam := by
    rw [degStirlingSecond_succ_succ]; simp
  simp only [degStirlingSecond_succ_zero, map_zero, zero_mul, zero_add, Nat.add_sub_cancel,
    pow_zero, pow_one, one_mul, degStirlingSecond_self]
  rw [show (1 : ℕ) = 0 + 1 from rfl, h21, show ((0 + 1 : ℕ).factorial : R) = 1 from by simp,
    show (((0 + 1 + 1 : ℕ).factorial : R)) = 1 + 1 from by change ((2 : ℕ) : R) = 1 + 1; norm_num]
  simp only [map_sub, map_add, map_mul, map_one]; ring

@[simp, grind =] theorem degenerateEulerianNumber_zero_right (lam : R) (n : ℕ) :
    degenerateEulerianNumber lam n 0 = degenerateDescFactorial lam 1 n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [degenerateEulerianNumber_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one]
    rw [show (0 : R) - 1 + 1 = 0 by ring, degenerateDescFactorial_zero_arg_succ]; simp

/-- Classical specialization $\genfrac{\langle}{\rangle}{0pt}{}{n}{m}_0 =
\genfrac{\langle}{\rangle}{0pt}{}{n}{m}$ recovering ordinary Eulerian numbers. -/
@[simp, grind =] theorem degenerateEulerianNumber_zero_left (n m : ℕ) :
    degenerateEulerianNumber (0 : R) n m = (n.eulerianNumber m : R) := by
  cases n with
  | zero => cases m <;> simp
  | succ n =>
    rw [degenerateEulerianNumber_succ, Finset.sum_range_succ _ (m + 1),
      Nat.cast_eulerianNumber_eq_sum (Nat.succ_pos n) m]
    have hlast : (m : R) - ((m + 1 : ℕ) : R) + 1 = 0 := by push_cast; ring
    rw [hlast, degenerateDescFactorial_zero_arg_succ, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [degenerateDescFactorial_zero_left,
      show (m : R) - (k : R) + 1 = ((m + 1 - k : ℕ) : R) by
        rw [Nat.cast_sub (by omega : k ≤ m + 1)]; push_cast; ring]

/-- For $n \ge 1$, `degenerateEulerianPoly (0 : R) n` coincides with the univariate
Hirzebruch--Eulerian polynomial `Polynomial.hirzebruchEulerianPoly R n`. -/
theorem degenerateEulerianPoly_zero_left_of_pos {n : ℕ} (hn : 1 ≤ n) :
    degenerateEulerianPoly (0 : R) n = Polynomial.hirzebruchEulerianPoly R n := by
  rw [degenerateEulerianPoly_eq_sum]
  simp_rw [degenerateEulerianNumber_zero_left]
  rw [Finset.sum_range_succ, Nat.eulerianNumber_eq_zero_of_le hn le_rfl, Nat.cast_zero, map_zero,
    zero_mul, add_zero, Polynomial.hirzebruchEulerianPoly_def]

/-- For all $n \in \mathbb{N}$, `degenerateEulerianPoly (0 : R) n` coincides with the bivariate
permutation Eulerian polynomial `Equiv.Perm.eulerianPoly (X : R[X]) 1 n`. -/
@[simp, grind =] theorem degenerateEulerianPoly_zero_left (n : ℕ) :
    degenerateEulerianPoly (0 : R) n = Equiv.Perm.eulerianPoly (X : R[X]) 1 n := by
  rcases n with _ | k
  · simp
  · rw [degenerateEulerianPoly_zero_left_of_pos (Nat.succ_pos k),
      Polynomial.hirzebruchEulerianPoly_eq_eulerianPoly R (Nat.succ_pos k)]

/-- Classical convergent generating series
$\sum_{j=0}^\infty (j + 1)^n x^j = \frac{A_n(x)}{(1 - x)^{n + 1}}$ on $|x| < 1$. -/
theorem hasSum_pow_mul_pow_eq_degenerateEulerianPoly_zero (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun j : ℕ ↦ ((j : ℝ) + 1) ^ n * x ^ j)
      ((Equiv.Perm.eulerianPoly x 1 n) / (1 - x) ^ (n + 1)) := by
  have h := hasSum_degenerateDescFactorial_mul_pow (0 : ℝ) n hx
  have heval : (degenerateEulerianPoly (0 : ℝ) n).eval x = Equiv.Perm.eulerianPoly x 1 n := by
    rcases n with _ | k
    · simp
    · rw [degenerateEulerianPoly_zero_left_of_pos (Nat.succ_pos k),
        Polynomial.hirzebruchEulerianPoly_def,
        Equiv.Perm.eulerianPoly_eq_sum_eulerianNumber x 1 (Nat.succ_pos k),
        Polynomial.eval_finsetSum]
      simp
  rw [heval] at h; simpa only [degenerateDescFactorial_zero_left] using h

/-! ### Binomial recurrence and exponential generating function -/

private lemma mk_degenerateDescFactorial_eq_add_X_mul (lam : R) (n : ℕ) :
    (PowerSeries.mk fun j : ℕ ↦ degenerateDescFactorial lam (j : R) n) =
      PowerSeries.C (if n = 0 then 1 else 0) +
        PowerSeries.X * PowerSeries.degFallingMomentSeries lam n := by
  ext j; cases j with
  | zero =>
    rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_zero_X_mul, add_zero,
      PowerSeries.coeff_zero_C, Nat.cast_zero]; cases n <;> simp
  | succ j =>
    rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero j),
      zero_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_degFallingMomentSeries,
      Nat.cast_succ]

/-- Polynomial generating relation
$X A_{n, \lambda}(X) -
\sum_{k=0}^n \binom{n}{k} A_{k, \lambda}(X) (X - 1)^{n - k} \langle 1 \rangle_{n - k, \lambda} =
(X - 1) \delta_{0, n}$ in $R[X]$ over any commutative ring $R$. -/
theorem X_mul_degenerateEulerianPoly_sub_sum (lam : R) (n : ℕ) :
    X * degenerateEulerianPoly lam n -
      ∑ k ∈ Finset.range (n + 1),
        C ((n.choose k : R) * degenerateAscFactorial lam 1 (n - k)) *
          degenerateEulerianPoly lam k * (X - 1) ^ (n - k) =
      if n = 0 then X - 1 else 0 := by
  have hmk : (PowerSeries.mk fun j : ℕ ↦ degenerateDescFactorial lam (j : R) n) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.C ((n.choose k : R) * (-1 : R) ^ (n - k) *
        degenerateAscFactorial lam 1 (n - k)) * PowerSeries.degFallingMomentSeries lam k := by
    ext j; rw [PowerSeries.coeff_mk, map_sum]
    conv_lhs => rw [show (j : R) = ((j : R) + 1) + (-1 : R) by ring, degenerateDescFactorial_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_degFallingMomentSeries,
      degenerateDescFactorial_neg_right]; ring
  have hps := congrArg ((1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) * ·)
    ((mk_degenerateDescFactorial_eq_add_X_mul lam n).symm.trans hmk)
  have hlhs : (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) * (PowerSeries.C (if n = 0 then 1 else 0) +
        PowerSeries.X * PowerSeries.degFallingMomentSeries lam n) =
      (((if n = 0 then 1 - X else 0) + X * degenerateEulerianPoly lam n : R[X]) : R⟦X⟧) := by
    rw [mul_add, mul_left_comm ((1 - PowerSeries.X : R⟦X⟧) ^ (n + 1)) PowerSeries.X,
      PowerSeries.one_sub_X_pow_mul_degFallingMomentSeries]
    rcases n with _ | k <;> simp
  have hrhs : (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) * ∑ k ∈ Finset.range (n + 1),
        PowerSeries.C ((n.choose k : R) * (-1 : R) ^ (n - k) *
          degenerateAscFactorial lam 1 (n - k)) * PowerSeries.degFallingMomentSeries lam k =
      ((∑ k ∈ Finset.range (n + 1),
        C ((n.choose k : R) * degenerateAscFactorial lam 1 (n - k)) *
          degenerateEulerianPoly lam k * (X - 1) ^ (n - k) : R[X]) : R⟦X⟧) := by
    rw [Finset.mul_sum, coe_sum_ps]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) =
        (1 - PowerSeries.X) ^ (n - k) * (1 - PowerSeries.X) ^ (k + 1) := by
      rw [← pow_add, show n - k + (k + 1) = n + 1 by omega]
    have hsign : PowerSeries.C ((-1 : R) ^ (n - k)) * (1 - PowerSeries.X : R⟦X⟧) ^ (n - k) =
        (PowerSeries.X - 1) ^ (n - k) := by
      rw [map_pow, map_neg, map_one, ← mul_pow]; congr 1; ring
    have hcalc : (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) *
          (PowerSeries.C ((n.choose k : R) * (-1 : R) ^ (n - k) *
            degenerateAscFactorial lam 1 (n - k)) * PowerSeries.degFallingMomentSeries lam k) =
        PowerSeries.C ((n.choose k : R) * degenerateAscFactorial lam 1 (n - k)) *
          ((1 - PowerSeries.X) ^ (k + 1) * PowerSeries.degFallingMomentSeries lam k) *
          (PowerSeries.C ((-1 : R) ^ (n - k)) * (1 - PowerSeries.X) ^ (n - k)) := by
      rw [hexp, mul_right_comm (n.choose k : R) ((-1 : R) ^ (n - k)), map_mul]; ring
    rw [hcalc, PowerSeries.one_sub_X_pow_mul_degFallingMomentSeries, hsign]
    simp only [Polynomial.coe_mul, Polynomial.coe_pow, coe_sub_ps, Polynomial.coe_C,
      Polynomial.coe_X, Polynomial.coe_one]
  rw [hlhs, hrhs] at hps; rw [← Polynomial.coe_inj.mp hps]; split_ifs <;> ring

/-- Evaluation form
$t A_{n, \lambda}(t) -
\sum_{k=0}^n \binom{n}{k} A_{k, \lambda}(t) (t - 1)^{n - k} \langle 1 \rangle_{n - k, \lambda} =
(t - 1) \delta_{0, n}$ over any commutative ring $R$. -/
theorem mul_eval_degenerateEulerianPoly_sub_sum (lam : R) (n : ℕ) (t : R) :
    t * (degenerateEulerianPoly lam n).eval t -
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (degenerateEulerianPoly lam k).eval t *
          (t - 1) ^ (n - k) * degenerateAscFactorial lam 1 (n - k) =
      if n = 0 then t - 1 else 0 := by
  have h := congrArg (Polynomial.eval t) (X_mul_degenerateEulerianPoly_sub_sum lam n)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_one] at h
  refine (Eq.trans ?_ h).trans ?_
  · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · split_ifs <;> simp

/-- Polynomial recurrence relation
$A_{n, \lambda}(X) =
\sum_{k=0}^{n-1} \binom{n}{k} A_{k, \lambda}(X) (X - 1)^{n - k - 1}
\langle 1 \rangle_{n - k, \lambda}$ in $R[X]$ for $n \ge 1$. -/
theorem degenerateEulerianPoly_eq_sum_lt (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    degenerateEulerianPoly lam n =
      ∑ k ∈ Finset.range n,
        C ((n.choose k : R) * degenerateAscFactorial lam 1 (n - k)) *
          degenerateEulerianPoly lam k * (X - 1) ^ (n - k - 1) := by
  have h44 := X_mul_degenerateEulerianPoly_sub_sum lam n
  rw [ite_eq_right (by omega : n ≠ 0), Finset.sum_range_succ] at h44
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, degenerateAscFactorial_zero, mul_one,
    map_one, one_mul, pow_zero] at h44
  have hsub : (X - C (1 : R)) * degenerateEulerianPoly lam n =
      (X - C (1 : R)) * ∑ k ∈ Finset.range n,
        C ((n.choose k : R) * degenerateAscFactorial lam 1 (n - k)) *
          degenerateEulerianPoly lam k * (X - 1) ^ (n - k - 1) := by
    rw [map_one, Finset.mul_sum]
    have hsum : ∑ k ∈ Finset.range n,
          (X - 1) * (C ((n.choose k : R) * degenerateAscFactorial lam 1 (n - k)) *
            degenerateEulerianPoly lam k * (X - 1) ^ (n - k - 1)) =
        ∑ k ∈ Finset.range n,
          C ((n.choose k : R) * degenerateAscFactorial lam 1 (n - k)) *
            degenerateEulerianPoly lam k * (X - 1) ^ (n - k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hkn : k < n := Finset.mem_range.mp hk
        rw [show (X - 1 : R[X]) ^ (n - k) = (X - 1) * (X - 1) ^ (n - k - 1) by
          rw [← pow_succ', show n - k - 1 + 1 = n - k by omega]]; ring
    rw [hsum]; linear_combination h44
  exact (Polynomial.monic_X_sub_C (1 : R)).isRegular.left hsub

/-- Evaluation recurrence relation
$A_{n, \lambda}(t) =
\sum_{k=0}^{n-1} \binom{n}{k} A_{k, \lambda}(t) (t - 1)^{n - k - 1}
\langle 1 \rangle_{n - k, \lambda}$ for $n \ge 1$ over any commutative ring $R$. -/
theorem eval_degenerateEulerianPoly_eq_sum_lt (lam : R) {n : ℕ} (hn : 1 ≤ n) (t : R) :
    (degenerateEulerianPoly lam n).eval t =
      ∑ k ∈ Finset.range n,
        (n.choose k : R) * (degenerateEulerianPoly lam k).eval t *
          (t - 1) ^ (n - k - 1) * degenerateAscFactorial lam 1 (n - k) := by
  have h := congrArg (Polynomial.eval t) (degenerateEulerianPoly_eq_sum_lt lam hn)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at h
  exact h.trans (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Real specialization of the binomial recurrence for $A_{n, \lambda}(t)$ ($n \ge 1$). -/
theorem eval_degenerateEulerianPoly_eq_sum_lt_real (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (degenerateEulerianPoly lam n).eval t =
      ∑ k ∈ Finset.range n,
        (n.choose k : ℝ) * (degenerateEulerianPoly lam k).eval t *
          (t - 1) ^ (n - k - 1) * degenerateAscFactorial lam 1 (n - k) :=
  eval_degenerateEulerianPoly_eq_sum_lt lam hn t

/-! ### Carlitz's degenerate Eulerian polynomials, leading coefficient, and degree analysis -/

/-- Carlitz's degenerate Eulerian polynomial $E_{n, \lambda}(X) \in R[X]$, defined from the
rational generating relation $(1 - X)^{n + 1} \sum_{j=0}^\infty (j)_{n, \lambda} X^j$. -/
noncomputable def carlitzDegenerateEulerianPoly (lam : R) (n : ℕ) : R[X] :=
  ∑ m ∈ Finset.range (n + 1),
    C (PowerSeries.coeff m
      ((1 - PowerSeries.X) ^ (n + 1) *
        PowerSeries.mk fun j ↦ degenerateDescFactorial lam (j : R) n)) * X ^ m

/-- Unfolding identity for `carlitzDegenerateEulerianPoly`. -/
theorem carlitzDegenerateEulerianPoly_def (lam : R) (n : ℕ) :
    carlitzDegenerateEulerianPoly lam n =
      ∑ m ∈ Finset.range (n + 1),
        C (PowerSeries.coeff m
          ((1 - PowerSeries.X) ^ (n + 1) *
            PowerSeries.mk fun j ↦ degenerateDescFactorial lam (j : R) n)) * X ^ m := rfl

/-- Degree upper bound $\mathrm{natDegree}\, A_{n, \lambda}(X) \le n - 1$ for all $n \in \mathbb{N}$
over any commutative ring $R$. -/
theorem natDegree_degenerateEulerianPoly_le (lam : R) (n : ℕ) :
    (degenerateEulerianPoly lam n).natDegree ≤ n - 1 := by
  rcases n with _ | k
  · simp
  · rw [← degEulerianStirlingPoly_eq_degenerateEulerianPoly]
    exact natDegree_degEulerianStirlingPoly_le_pred lam (Nat.succ_pos k)

/-- Diagonal vanishing $\genfrac{\langle}{\rangle}{0pt}{}{n}{n}_\lambda = 0$ for all $\lambda \in R$
and $n \ge 1$. -/
@[simp, grind =] theorem degenerateEulerianNumber_self (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    degenerateEulerianNumber lam n n = 0 := by
  rw [← coeff_degenerateEulerianPoly]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (natDegree_degenerateEulerianPoly_le lam n) (by omega))

/-- Formal series identity
$(1 - X)^{n + 1} \sum_{j=0}^\infty (j)_{n, \lambda} X^j = E_{n, \lambda}(X)$ in
$R\llbracket X \rrbracket$. -/
theorem PowerSeries.one_sub_X_pow_mul_mk_degenerateDescFactorial (lam : R) (n : ℕ) :
    (1 - PowerSeries.X) ^ (n + 1) *
        PowerSeries.mk (fun j ↦ degenerateDescFactorial lam (j : R) n) =
      (carlitzDegenerateEulerianPoly lam n : R⟦X⟧) := by
  rcases n with _ | k
  · have h1 : (1 - PowerSeries.X : R⟦X⟧) ^ 1 *
        PowerSeries.mk (fun j ↦ degenerateDescFactorial lam (j : R) 0) = 1 := by
      have hm : (PowerSeries.mk fun j : ℕ ↦ degenerateDescFactorial lam (j : R) 0) =
          PowerSeries.mk 1 := by ext j; simp
      rw [hm, pow_one, mul_comm, PowerSeries.mk_one_mul_one_sub_eq_one]
    rw [carlitzDegenerateEulerianPoly_def, Finset.sum_range_one, h1]; simp
  · have h1 : (1 - PowerSeries.X : R⟦X⟧) ^ (k + 1 + 1) *
        PowerSeries.mk (fun j ↦ degenerateDescFactorial lam (j : R) (k + 1)) =
        (((Polynomial.X : R[X]) * degenerateEulerianPoly lam (k + 1) : R[X]) : R⟦X⟧) := by
      rw [mk_degenerateDescFactorial_eq_add_X_mul, ite_eq_right (Nat.succ_ne_zero k), map_zero,
        zero_add, mul_left_comm ((1 - PowerSeries.X : R⟦X⟧) ^ (k + 1 + 1)) (PowerSeries.X : R⟦X⟧),
        PowerSeries.one_sub_X_pow_mul_degFallingMomentSeries, Polynomial.coe_mul, Polynomial.coe_X]
    rw [h1]; congr 1
    have hdeg : ((Polynomial.X : R[X]) * degenerateEulerianPoly lam (k + 1)).natDegree ≤ k + 1 := by
      refine le_trans (Polynomial.natDegree_mul_le (p := (Polynomial.X : R[X]))
        (q := degenerateEulerianPoly lam (k + 1))) ?_
      have hA := natDegree_degenerateEulerianPoly_le lam (k + 1)
      have hX : (Polynomial.X : R[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le; omega
    ext m; rw [carlitzDegenerateEulerianPoly_def, finsetSum_coeff]
    have hsum : ∑ i ∈ Finset.range (k + 1 + 1),
          (Polynomial.C (PowerSeries.coeff i ((1 - PowerSeries.X : R⟦X⟧) ^ (k + 1 + 1) *
            PowerSeries.mk fun j ↦ degenerateDescFactorial lam (j : R) (k + 1))) *
              Polynomial.X ^ i).coeff m =
        ∑ i ∈ Finset.range (k + 1 + 1),
          if m = i then ((Polynomial.X : R[X]) * degenerateEulerianPoly lam (k + 1)).coeff i
          else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [h1, Polynomial.coeff_coe, Polynomial.coeff_C_mul_X_pow]
    rw [hsum, Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · have hkm : k + 1 < m := by simp only [Finset.mem_range, not_lt] at hm; omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Formal rational generating identity
$E_{n, \lambda}(X) \cdot (1 - X)^{-(n + 1)} = \sum_{j=0}^\infty (j)_{n, \lambda} X^j$. -/
theorem PowerSeries.carlitzDegenerateEulerianPoly_mul_invOneSubPow (lam : R) (n : ℕ) :
    (carlitzDegenerateEulerianPoly lam n : R⟦X⟧) * (PowerSeries.invOneSubPow R (n + 1)).val =
      PowerSeries.mk (fun j ↦ degenerateDescFactorial lam (j : R) n) := by
  have hinv : (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) * (PowerSeries.invOneSubPow R (n + 1)).val = 1 :=
    by simpa using PowerSeries.one_sub_pow_add_mul_invOneSubPow_val_eq_one_sub_pow R 0 (n + 1)
  rw [← PowerSeries.one_sub_X_pow_mul_mk_degenerateDescFactorial,
    mul_comm ((1 - PowerSeries.X : R⟦X⟧) ^ (n + 1)), mul_assoc, hinv, mul_one]

/-- Shift relation $E_{n, \lambda}(X) = X \cdot A_{n, \lambda}(X)$ for $n \ge 1$. -/
theorem carlitzDegenerateEulerianPoly_eq_X_mul (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    carlitzDegenerateEulerianPoly lam n = X * degenerateEulerianPoly lam n := by
  apply Polynomial.coe_inj.mp
  rw [← PowerSeries.one_sub_X_pow_mul_mk_degenerateDescFactorial,
    mk_degenerateDescFactorial_eq_add_X_mul, ite_eq_right (by omega : n ≠ 0), map_zero, zero_add,
    mul_left_comm, PowerSeries.one_sub_X_pow_mul_degFallingMomentSeries, Polynomial.coe_mul,
    Polynomial.coe_X]

private lemma natDegree_X_sub_one_pow_le (d : ℕ) : ((X - 1 : R[X]) ^ d).natDegree ≤ d :=
  le_trans Polynomial.natDegree_pow_le (by
    have h1 : (X - 1 : R[X]).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le Polynomial.natDegree_X_le (by simp))
    simpa using Nat.mul_le_mul_left d h1)

/-- Top potentially nonzero coefficient formula
$\genfrac{\langle}{\rangle}{0pt}{}{n}{n - 1}_\lambda = \langle 1 \rangle_{n, \lambda}$ for
$n \ge 1$ over any commutative ring $R$. -/
theorem degenerateEulerianNumber_pred (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    degenerateEulerianNumber lam n (n - 1) = degenerateAscFactorial lam 1 n := by
  have htop : ∀ d : ℕ, ((X - 1 : R[X]) ^ d).coeff d = 1 := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show (X - 1 : R[X]) ^ (d + 1) = X * (X - 1) ^ d - (X - 1) ^ d by rw [pow_succ']; ring,
        coeff_sub, coeff_X_mul, ih, Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (natDegree_X_sub_one_pow_le d) (Nat.lt_succ_self d)), sub_zero]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← coeff_degenerateEulerianPoly, degenerateEulerianPoly_eq_sum_lt lam (Nat.succ_pos m),
    Finset.sum_range_succ', Nat.add_sub_cancel, coeff_add, finsetSum_coeff]
  simp only [Nat.succ_eq_add_one, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero,
    Nat.add_sub_cancel, one_mul, degenerateEulerianPoly_zero, mul_one, coeff_C_mul]
  rw [htop m, mul_one]
  have hrest : ∑ k ∈ Finset.range m,
      (C (((m + 1).choose (k + 1) : R) * degenerateAscFactorial lam 1 (m + 1 - (k + 1))) *
        degenerateEulerianPoly lam (k + 1) * (X - 1) ^ (m + 1 - (k + 1) - 1)).coeff m = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hkm : k < m := Finset.mem_range.mp hk
      refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Polynomial.natDegree_mul_le
        (p := C (((m + 1).choose (k + 1) : R) * degenerateAscFactorial lam 1 (m + 1 - (k + 1))) *
          degenerateEulerianPoly lam (k + 1))
        (q := (X - 1) ^ (m + 1 - (k + 1) - 1))) ?_)
      have h1 : (C (((m + 1).choose (k + 1) : R) *
          degenerateAscFactorial lam 1 (m + 1 - (k + 1))) *
          degenerateEulerianPoly lam (k + 1)).natDegree ≤ k :=
        le_trans (Polynomial.natDegree_C_mul_le _ _)
          (by simpa using natDegree_degenerateEulerianPoly_le lam (k + 1))
      have h2 := natDegree_X_sub_one_pow_le (R := R) (m + 1 - (k + 1) - 1); omega
  rw [hrest, zero_add]

/-- Sharp `natDegree` equality: for $n \ge 1$ and $\langle 1 \rangle_{n, \lambda} \neq 0$,
`degenerateEulerianPoly lam n` has `natDegree` equal to $n - 1$. -/
theorem natDegree_degenerateEulerianPoly {lam : R} {n : ℕ} (hn : 1 ≤ n)
    (hlead : degenerateAscFactorial lam 1 n ≠ 0) :
    (degenerateEulerianPoly lam n).natDegree = n - 1 :=
  le_antisymm (natDegree_degenerateEulerianPoly_le lam n)
    (Polynomial.le_natDegree_of_ne_zero (by
      rwa [coeff_degenerateEulerianPoly, degenerateEulerianNumber_pred lam hn]))

/-- Sharp `degree` equality: for $n \ge 1$ and $\langle 1 \rangle_{n, \lambda} \neq 0$,
`degenerateEulerianPoly lam n` has `degree` equal to $(n - 1 : \mathbb{N})$. -/
theorem degree_degenerateEulerianPoly {lam : R} {n : ℕ} (hn : 1 ≤ n)
    (hlead : degenerateAscFactorial lam 1 n ≠ 0) :
    (degenerateEulerianPoly lam n).degree = (n - 1 : ℕ) := by
  have hne : degenerateEulerianPoly lam n ≠ 0 := fun h ↦ by
    have hc := congrArg (fun p : R[X] ↦ p.coeff (n - 1)) h
    rw [coeff_degenerateEulerianPoly, degenerateEulerianNumber_pred lam hn, coeff_zero] at hc
    exact hlead hc
  rw [Polynomial.degree_eq_natDegree hne, natDegree_degenerateEulerianPoly hn hlead]

/-- Degree-drop counterexample at $\lambda = -1$ and $n = 2$: although $n \ge 1$,
$\langle 1 \rangle_{2, -1} = 0$ causes $A_{2, -1}(X) = 2$ to have degree $0 \neq 2 - 1$. -/
theorem degenerateEulerianPoly_neg_one_two_counterexample :
    degenerateEulerianPoly (-1 : ℝ) 2 = C 2 ∧
      (degenerateEulerianPoly (-1 : ℝ) 2).degree = 0 ∧
      (degenerateEulerianPoly (-1 : ℝ) 2).degree ≠ ((2 - 1 : ℕ) : WithBot ℕ) ∧
      (degenerateEulerianPoly (-1 : ℝ) 2).natDegree ≠ 2 - 1 := by
  have h2 : degenerateEulerianPoly (-1 : ℝ) 2 = C 2 := by rw [degenerateEulerianPoly_two]; norm_num
  rw [h2]; refine ⟨rfl, Polynomial.degree_C (by norm_num), ?_, by simp⟩
  rw [Polynomial.degree_C (by norm_num)]; decide

/-! ### Finite power-weighted falling-factorial sums -/

/-- Polynomial finite-sum identity
$(1 - X)^{n + 1} \sum_{k=1}^m (k)_{n, \lambda} X^k = X A_{n, \lambda}(X) -
X^{m + 1} \sum_{l=0}^n \binom{n}{l} (m)_{n - l, \lambda} A_{l, \lambda}(X) (1 - X)^{n - l}$
in $R[X]$ over any commutative ring $R$. -/
theorem one_sub_X_pow_mul_sum_Icc_degenerateDescFactorial (lam : R) (m n : ℕ) :
    (1 - X) ^ (n + 1) * ∑ k ∈ Finset.Icc 1 m, C (degenerateDescFactorial lam (k : R) n) * X ^ k =
      X * degenerateEulerianPoly lam n -
        X ^ (m + 1) *
          ∑ l ∈ Finset.range (n + 1),
            C ((n.choose l : R) * degenerateDescFactorial lam (m : R) (n - l)) *
              degenerateEulerianPoly lam l * (1 - X) ^ (n - l) := by
  have hser : PowerSeries.X * PowerSeries.degFallingMomentSeries lam n -
      PowerSeries.X ^ (m + 1) * ∑ l ∈ Finset.range (n + 1),
        PowerSeries.C ((n.choose l : R) * degenerateDescFactorial lam (m : R) (n - l)) *
          PowerSeries.degFallingMomentSeries lam l =
      ((∑ k ∈ Finset.Icc 1 m,
        C (degenerateDescFactorial lam (k : R) n) * X ^ k : R[X]) : R⟦X⟧) := by
    ext k; rw [map_sub, Polynomial.coeff_coe, finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_Icc]
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_X_pow_mul',
        ite_eq_right (by omega : ¬ m + 1 ≤ 0), sub_zero, ite_eq_right (by omega)]
    | succ j =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_degFallingMomentSeries,
        PowerSeries.coeff_X_pow_mul', show (j : R) + 1 = ((j + 1 : ℕ) : R) by push_cast; rfl]
      by_cases hjm : j + 1 ≤ m
      · rw [ite_eq_right (by omega : ¬ m + 1 ≤ j + 1), sub_zero, ite_eq_left ⟨by omega, hjm⟩]
      · rw [ite_eq_left (by omega : m + 1 ≤ j + 1),
          ite_eq_right (by omega : ¬ (1 ≤ j + 1 ∧ j + 1 ≤ m)), map_sum]
        have hchu : ∑ l ∈ Finset.range (n + 1), PowerSeries.coeff (j + 1 - (m + 1))
            (PowerSeries.C ((n.choose l : R) * degenerateDescFactorial lam (m : R) (n - l)) *
              PowerSeries.degFallingMomentSeries lam l) =
            degenerateDescFactorial lam ((j + 1 : ℕ) : R) n := by
          have harg : ((j + 1 : ℕ) : R) = (((j + 1 - (m + 1) : ℕ) : R) + 1) + (m : R) := by
            rw [Nat.cast_sub (by omega : m + 1 ≤ j + 1)]; push_cast; ring
          rw [harg, degenerateDescFactorial_add]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_degFallingMomentSeries]; ring
        rw [hchu, sub_self]
  apply Polynomial.coe_inj.mp
  have hps := congrArg ((1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) * ·) hser
  rw [mul_sub, mul_left_comm ((1 - PowerSeries.X : R⟦X⟧) ^ (n + 1)) PowerSeries.X,
    PowerSeries.one_sub_X_pow_mul_degFallingMomentSeries,
    mul_left_comm ((1 - PowerSeries.X : R⟦X⟧) ^ (n + 1)) (PowerSeries.X ^ (m + 1)),
    Finset.mul_sum] at hps
  have hrhs : ∑ l ∈ Finset.range (n + 1), (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) *
        (PowerSeries.C ((n.choose l : R) * degenerateDescFactorial lam (m : R) (n - l)) *
          PowerSeries.degFallingMomentSeries lam l) =
      ((∑ l ∈ Finset.range (n + 1),
        C ((n.choose l : R) * degenerateDescFactorial lam (m : R) (n - l)) *
          degenerateEulerianPoly lam l * (1 - X) ^ (n - l) : R[X]) : R⟦X⟧) := by
    rw [coe_sum_ps]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hexp : (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) =
        (1 - PowerSeries.X) ^ (n - l) * (1 - PowerSeries.X) ^ (l + 1) := by
      rw [← pow_add, show n - l + (l + 1) = n + 1 by omega]
    have hcalc : (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) *
          (PowerSeries.C ((n.choose l : R) * degenerateDescFactorial lam (m : R) (n - l)) *
            PowerSeries.degFallingMomentSeries lam l) =
        PowerSeries.C ((n.choose l : R) * degenerateDescFactorial lam (m : R) (n - l)) *
          ((1 - PowerSeries.X) ^ (l + 1) * PowerSeries.degFallingMomentSeries lam l) *
          (1 - PowerSeries.X) ^ (n - l) := by rw [hexp]; ring
    rw [hcalc, PowerSeries.one_sub_X_pow_mul_degFallingMomentSeries]
    simp only [Polynomial.coe_mul, Polynomial.coe_pow, coe_sub_ps, Polynomial.coe_C,
      Polynomial.coe_X, Polynomial.coe_one]
  rw [hrhs] at hps
  simpa only [Polynomial.coe_mul, coe_sub_ps, Polynomial.coe_pow, Polynomial.coe_X,
    Polynomial.coe_one] using hps.symm

/-! ### Unsigned transition degenerate Stirling recurrence and counterexample -/

/-- Left-shift polynomial factorization
$\langle X \rangle_{k + 1, \lambda} = X \cdot \langle X + \lambda \rangle_{k, \lambda}$
in $R[X]$. -/
theorem degenerateAscPochhammer_succ_left (lam : R) (k : ℕ) :
    degenerateAscPochhammer R lam (k + 1) =
      X * (degenerateAscPochhammer R lam k).comp (X + C lam) := by
  induction k with
  | zero => simp
  | succ k ih =>
    nth_rw 1 [degenerateAscPochhammer_succ lam (k + 1)]
    nth_rw 2 [degenerateAscPochhammer_succ lam k]
    rw [ih, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      mul_assoc]
    congr 2; push_cast; simp only [map_add, map_mul, map_one]; ring

/-- Polynomial Chu--Vandermonde translation identity
$\langle X + c \rangle_{k, \lambda} =
\sum_{j=0}^k \binom{k}{j} \langle c \rangle_{k - j, \lambda} \langle X \rangle_{j, \lambda}$
in $R[X]$ over any commutative ring $R$. -/
theorem degenerateAscPochhammer_comp_X_add_C (lam c : R) (k : ℕ) :
    (degenerateAscPochhammer R lam k).comp (X + C c) =
      ∑ j ∈ Finset.range (k + 1),
        C ((k.choose j : R) * degenerateAscFactorial lam c (k - j)) *
          degenerateAscPochhammer R lam j := by
  have hcomp : ∀ (P : R[X]) (d : ℕ),
      (degenerateAscPochhammer R lam d).comp P = degenerateAscFactorial (C lam) P d := fun P d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [degenerateAscPochhammer_succ, degenerateAscFactorial_succ, Polynomial.mul_comp,
        Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, ih, map_mul, map_natCast]
  rw [hcomp, add_comm X (C c), degenerateAscFactorial_add (C lam) (C c) (X : R[X]) k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc : degenerateAscFactorial (C lam : R[X]) (C c) (k - j) =
      C (degenerateAscFactorial lam c (k - j)) :=
    (RingHom.map_degenerateAscFactorial Polynomial.C lam c (k - j)).symm
  have hX : degenerateAscFactorial (C lam : R[X]) (X : R[X]) j = degenerateAscPochhammer R lam j :=
    by simpa using (hcomp X j).symm
  rw [hc, hX, map_mul, map_natCast]

private lemma sum_range_sum_range_swap {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → ℕ → α) :
    (∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1), f k j) =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.Icc j m, f k j := by
  have h1 : (∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1), f k j) =
      ∑ p ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p ↦ p.2 ≤ p.1), f p.1 p.2 :=
    by
    rw [Finset.sum_filter, Finset.sum_product]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
  have h2 : (∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.Icc j m, f k j) =
      ∑ p ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p ↦ p.2 ≤ p.1), f p.1 p.2 :=
    by
    rw [Finset.sum_filter, Finset.sum_product_right]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
  exact h1.trans h2.symm

/-- Unsigned transition degenerate Stirling identity
$\genfrac{[}{]}{0pt}{}{m + 1}{j + 1}_\lambda = \sum_{k=j}^m \binom{k}{j}
\left(\genfrac{[}{]}{0pt}{}{m}{k}_\lambda \langle 1 \rangle_{k - j, \lambda} -
\lambda (k + 1) \genfrac{[}{]}{0pt}{}{m + 1}{k + 2}_\lambda
\langle \lambda \rangle_{k - j, \lambda}\right)$ for all $j, m \in \mathbb{N}$ over any
commutative ring $R$. -/
theorem unsignedDegStirlingFirst_succ_succ_eq_sum (lam : R) (j m : ℕ) :
    unsignedDegStirlingFirst lam (m + 1) (j + 1) =
      ∑ k ∈ Finset.Icc j m,
        (k.choose j : R) *
          (unsignedDegStirlingFirst lam m k * degenerateAscFactorial lam 1 (k - j) -
            lam * ((k + 1 : ℕ) : R) *
              unsignedDegStirlingFirst lam (m + 1) (k + 2) *
              degenerateAscFactorial lam lam (k - j)) := by
  by_cases hjm : j ≤ m
  · refine eq_of_sum_degenerateAscPochhammer_eq lam
      (a := fun r ↦ unsignedDegStirlingFirst lam (m + 1) (r + 1))
      (b := fun r ↦ ∑ k ∈ Finset.Icc r m, (k.choose r : R) *
        (unsignedDegStirlingFirst lam m k * degenerateAscFactorial lam 1 (k - r) -
          lam * ((k + 1 : ℕ) : R) * unsignedDegStirlingFirst lam (m + 1) (k + 2) *
            degenerateAscFactorial lam lam (k - r))) ?_ j hjm
    have h45 : ascPochhammer R (m + 1) = ∑ k ∈ Finset.range (m + 1),
        C (unsignedDegStirlingFirst lam (m + 1) (k + 1)) *
          (degenerateAscPochhammer R lam k * (X + C ((k : R) * lam))) := by
      rw [ascPochhammer_eq_sum_unsignedDegStirlingFirst lam (m + 1),
        Finset.sum_range_succ' _ (m + 1)]
      simp only [unsignedDegStirlingFirst_succ_zero, map_zero, zero_mul, add_zero,
        degenerateAscPochhammer_succ]
    have hsplit : ∑ k ∈ Finset.range (m + 1), C (unsignedDegStirlingFirst lam (m + 1) (k + 1)) *
          (degenerateAscPochhammer R lam k * (X + C ((k : R) * lam))) =
        X * (∑ r ∈ Finset.range (m + 1),
            C (unsignedDegStirlingFirst lam (m + 1) (r + 1)) * degenerateAscPochhammer R lam r) +
          ∑ k ∈ Finset.range (m + 1),
            C (lam * (k : R) * unsignedDegStirlingFirst lam (m + 1) (k + 1)) *
              degenerateAscPochhammer R lam k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hc : C (lam * (k : R) * unsignedDegStirlingFirst lam (m + 1) (k + 1)) =
          C (unsignedDegStirlingFirst lam (m + 1) (k + 1)) * C ((k : R) * lam) := by
        rw [← C_mul]; congr 1; ring
      rw [hc]; ring
    have hshift : ∑ k ∈ Finset.range (m + 1),
          C (lam * (k : R) * unsignedDegStirlingFirst lam (m + 1) (k + 1)) *
            degenerateAscPochhammer R lam k =
        X * ∑ k ∈ Finset.range (m + 1),
          C (lam * ((k + 1 : ℕ) : R) * unsignedDegStirlingFirst lam (m + 1) (k + 2)) *
            (degenerateAscPochhammer R lam k).comp (X + C lam) := by
      rw [Finset.sum_range_succ' _ m, Nat.cast_zero, mul_zero, zero_mul, map_zero, zero_mul,
        add_zero, Finset.sum_range_succ _ m,
        unsignedDegStirlingFirst_eq_zero_of_lt lam (by omega : m + 1 < m + 2),
        mul_zero, map_zero, zero_mul, add_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [degenerateAscPochhammer_succ_left]; ring
    rw [ascPochhammer_succ_left R m, hsplit, hshift] at h45
    have hcancel : ∑ r ∈ Finset.range (m + 1),
          C (unsignedDegStirlingFirst lam (m + 1) (r + 1)) * degenerateAscPochhammer R lam r =
        (ascPochhammer R m).comp (X + 1) - ∑ k ∈ Finset.range (m + 1),
          C (lam * ((k + 1 : ℕ) : R) * unsignedDegStirlingFirst lam (m + 1) (k + 2)) *
            (degenerateAscPochhammer R lam k).comp (X + C lam) :=
      (Polynomial.monic_X (R := R)).isRegular.left (by linear_combination -h45)
    rw [hcancel]
    have hcomp1 : (ascPochhammer R m).comp (X + 1) =
        ∑ k ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (k + 1),
          C ((k.choose r : R) * (unsignedDegStirlingFirst lam m k *
            degenerateAscFactorial lam 1 (k - r))) * degenerateAscPochhammer R lam r := by
      rw [ascPochhammer_eq_sum_unsignedDegStirlingFirst lam m, Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.mul_comp, Polynomial.C_comp, show (X + 1 : R[X]) = X + C 1 by simp,
        degenerateAscPochhammer_comp_X_add_C, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [← mul_assoc, ← C_mul]; congr 2; ring
    have hcomp2 : ∑ k ∈ Finset.range (m + 1),
          C (lam * ((k + 1 : ℕ) : R) * unsignedDegStirlingFirst lam (m + 1) (k + 2)) *
            (degenerateAscPochhammer R lam k).comp (X + C lam) =
        ∑ k ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (k + 1),
          C ((k.choose r : R) * (lam * ((k + 1 : ℕ) : R) *
            unsignedDegStirlingFirst lam (m + 1) (k + 2) *
            degenerateAscFactorial lam lam (k - r))) * degenerateAscPochhammer R lam r := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [degenerateAscPochhammer_comp_X_add_C, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [← mul_assoc, ← C_mul]; congr 2; ring
    rw [hcomp1, hcomp2, sum_range_sum_range_swap, sum_range_sum_range_swap,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_sub, map_sub, sub_mul]
  · rw [unsignedDegStirlingFirst_eq_zero_of_lt lam (by omega : m + 1 < j + 1),
      Finset.Icc_eq_empty hjm, Finset.sum_empty]

/-- Real specialization of the unsigned transition degenerate Stirling identity. -/
theorem unsignedDegStirlingFirst_succ_succ_eq_sum_real (lam : ℝ) (j m : ℕ) :
    unsignedDegStirlingFirst lam (m + 1) (j + 1) =
      ∑ k ∈ Finset.Icc j m,
        (k.choose j : ℝ) *
          (unsignedDegStirlingFirst lam m k * degenerateAscFactorial lam 1 (k - j) -
            lam * ((k + 1 : ℕ) : ℝ) *
              unsignedDegStirlingFirst lam (m + 1) (k + 2) *
              degenerateAscFactorial lam lam (k - j)) :=
  unsignedDegStirlingFirst_succ_succ_eq_sum lam j m

/-- Concrete counterexample on $\mathbb{R}$ at $\lambda = 2$, $m = 2$, and $j = 0$:
$\genfrac{[}{]}{0pt}{}{3}{1}_2 = 0$, whereas replacing $\langle \lambda \rangle_{k - j, \lambda}$
by $\langle 1 \rangle_{k - j, \lambda}$ in the second summand yields $4 \neq 0$. -/
theorem theorem11_printed_counterexample :
    unsignedDegStirlingFirst (2 : ℝ) (2 + 1) (0 + 1) = 0 ∧
      (∑ k ∈ Finset.Icc 0 2, (k.choose 0 : ℝ) *
        (unsignedDegStirlingFirst (2 : ℝ) 2 k * degenerateAscFactorial (2 : ℝ) 1 (k - 0) -
          (2 : ℝ) * ((k + 1 : ℕ) : ℝ) * unsignedDegStirlingFirst (2 : ℝ) (2 + 1) (k + 2) *
            degenerateAscFactorial (2 : ℝ) 1 (k - 0))) = 4 ∧
      unsignedDegStirlingFirst (2 : ℝ) (2 + 1) (0 + 1) ≠
        ∑ k ∈ Finset.Icc 0 2, (k.choose 0 : ℝ) *
          (unsignedDegStirlingFirst (2 : ℝ) 2 k * degenerateAscFactorial (2 : ℝ) 1 (k - 0) -
            (2 : ℝ) * ((k + 1 : ℕ) : ℝ) * unsignedDegStirlingFirst (2 : ℝ) (2 + 1) (k + 2) *
              degenerateAscFactorial (2 : ℝ) 1 (k - 0)) := by
  have h20 : unsignedDegStirlingFirst (2 : ℝ) 2 0 = 0 := unsignedDegStirlingFirst_succ_zero _ _
  have h21 : unsignedDegStirlingFirst (2 : ℝ) 2 1 = -1 := by
    rw [unsignedDegStirlingFirst_succ_succ (2 : ℝ) 1 0]; simp; norm_num
  have h22 : unsignedDegStirlingFirst (2 : ℝ) 2 2 = 1 := unsignedDegStirlingFirst_self _ _
  have h31 : unsignedDegStirlingFirst (2 : ℝ) 3 1 = 0 := by
    rw [unsignedDegStirlingFirst_succ_succ (2 : ℝ) 2 0, h20, h21]; norm_num
  have h32 : unsignedDegStirlingFirst (2 : ℝ) 3 2 = -3 := by
    rw [unsignedDegStirlingFirst_succ_succ (2 : ℝ) 2 1, h21, h22]; norm_num
  have h33 : unsignedDegStirlingFirst (2 : ℝ) 3 3 = 1 := unsignedDegStirlingFirst_self _ _
  have h34 : unsignedDegStirlingFirst (2 : ℝ) 3 4 = 0 :=
    unsignedDegStirlingFirst_eq_zero_of_lt _ (by omega)
  have hIcc : (Finset.Icc 0 2 : Finset ℕ) = {0, 1, 2} := by decide
  rw [show 2 + 1 = 3 from rfl, show 0 + 1 = 1 from rfl, hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.sub_zero,
    Nat.choose_zero_right, Nat.cast_one, one_mul, degenerateAscFactorial_zero,
    degenerateAscFactorial_one, degenerateAscFactorial_two, h20, h21, h22, h31, h32, h33, h34]
  norm_num

end DegFallingMomentSeries

/-! ### Exponential generating series over $\mathbb{Q}$-algebras and characteristic-zero fields -/

section DegEulerianExpSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal exponential generating series
$\sum_{n=0}^{\infty} A_{n, \lambda}(t) \frac{X^n}{n!} \in R\llbracket X \rrbracket$ of the
degenerate Eulerian polynomials evaluated at $t \in R$. -/
noncomputable def PowerSeries.degEulerianExpSeries (lam t : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • (degenerateEulerianPoly lam n).eval t

/-- Unfolding identity for `PowerSeries.degEulerianExpSeries`. -/
theorem PowerSeries.degEulerianExpSeries_def (lam t : R) :
    PowerSeries.degEulerianExpSeries lam t =
      PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • (degenerateEulerianPoly lam n).eval t := rfl
@[simp, grind =] theorem PowerSeries.coeff_degEulerianExpSeries (lam t : R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.degEulerianExpSeries lam t) =
      (n.factorial : ℚ)⁻¹ • (degenerateEulerianPoly lam n).eval t := PowerSeries.coeff_mk _ _
@[simp] theorem PowerSeries.constantCoeff_degEulerianExpSeries (lam t : R) :
    PowerSeries.constantCoeff (PowerSeries.degEulerianExpSeries lam t) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_degEulerianExpSeries]; simp
@[simp] theorem PowerSeries.map_degEulerianExpSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam t : R) :
    PowerSeries.map f (PowerSeries.degEulerianExpSeries lam t) =
      PowerSeries.degEulerianExpSeries (f lam) (f t) := by
  ext n
  have heval : f ((degenerateEulerianPoly lam n).eval t) =
      (degenerateEulerianPoly (f lam) n).eval (f t) := by
    rw [eval_degenerateEulerianPoly_eq_sum, eval_degenerateEulerianPoly_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [map_mul, map_pow, RingHom.map_degenerateEulerianNumber]
  simp [Algebra.smul_def, RingHom.map_rat_algebraMap, heval]

/-- Denominator-cleared formal exponential generating relation
$\left(\sum_{n=0}^\infty A_{n, \lambda}(t) \frac{X^n}{n!}\right)
\left(t - e_{-\lambda}((t - 1) X)\right) = t - 1$ in $R\llbracket X \rrbracket$. -/
theorem PowerSeries.degEulerianExpSeries_mul_sub_eq_C (lam t : R) :
    PowerSeries.degEulerianExpSeries lam t *
        (PowerSeries.C t - PowerSeries.rescale (t - 1) (PowerSeries.degExp (-lam) 1)) =
      PowerSeries.C (t - 1) := by
  ext n
  rw [mul_sub, map_sub, mul_comm (PowerSeries.degEulerianExpSeries lam t) (PowerSeries.C t),
    PowerSeries.coeff_C_mul, PowerSeries.coeff_degEulerianExpSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hprod : ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k (PowerSeries.degEulerianExpSeries lam t) *
          PowerSeries.coeff (n - k) (PowerSeries.rescale (t - 1) (PowerSeries.degExp (-lam) 1)) =
      (n.factorial : ℚ)⁻¹ • ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (degenerateEulerianPoly lam k).eval t *
          (t - 1) ^ (n - k) * degenerateAscFactorial lam 1 (n - k) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [PowerSeries.coeff_degEulerianExpSeries, PowerSeries.coeff_rescale,
      PowerSeries.coeff_degExp, degenerateDescFactorial_neg_left, Algebra.smul_def,
      Algebra.smul_def, Algebra.smul_def]
    have hqrat : (k.factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)⁻¹ =
        (n.factorial : ℚ)⁻¹ * (n.choose k : ℚ) := by
      have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
          (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k)),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]; linarith
    have hq : algebraMap ℚ R (k.factorial : ℚ)⁻¹ * algebraMap ℚ R ((n - k).factorial : ℚ)⁻¹ =
        algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (n.choose k : R) := by
      rw [← map_mul, hqrat, map_mul, map_natCast]
    linear_combination (degenerateEulerianPoly lam k).eval t * (t - 1) ^ (n - k) *
      degenerateAscFactorial lam 1 (n - k) * hq
  have hsmul : t * ((n.factorial : ℚ)⁻¹ • (degenerateEulerianPoly lam n).eval t) -
      (n.factorial : ℚ)⁻¹ • ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (degenerateEulerianPoly lam k).eval t *
          (t - 1) ^ (n - k) * degenerateAscFactorial lam 1 (n - k) =
      (n.factorial : ℚ)⁻¹ • (t * (degenerateEulerianPoly lam n).eval t -
        ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (degenerateEulerianPoly lam k).eval t *
          (t - 1) ^ (n - k) * degenerateAscFactorial lam 1 (n - k)) := by
    simp only [Algebra.smul_def]; ring
  rw [hprod, hsmul, mul_eval_degenerateEulerianPoly_sub_sum, PowerSeries.coeff_C]
  cases n <;> simp

end DegEulerianExpSeries

section FieldResults

variable {K : Type*} [Field K]

/-- Chu--Vandermonde finite-sum identity expressing $\sum_{k=1}^m (k)_{n, \lambda} x^k$ in terms of
degenerate Eulerian polynomials for all $m, n \in \mathbb{N}$ and $x \neq 1$ over any field $K$. -/
theorem sum_Icc_degenerateDescFactorial_mul_pow_eq_degenerateEulerianPoly (lam : K)
    (m n : ℕ) {x : K} (hx : x ≠ 1) :
    ∑ k ∈ Finset.Icc 1 m, degenerateDescFactorial lam (k : K) n * x ^ k =
      x * (degenerateEulerianPoly lam n).eval x / (1 - x) ^ (n + 1) -
        x ^ (m + 1) *
          ∑ l ∈ Finset.range (n + 1),
            (n.choose l : K) * degenerateDescFactorial lam (m : K) (n - l) *
              ((degenerateEulerianPoly lam l).eval x / (1 - x) ^ (l + 1)) := by
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hpow : (1 - x) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hx1
  apply mul_right_cancel₀ hpow
  have heval := congrArg (Polynomial.eval x)
    (one_sub_X_pow_mul_sum_Icc_degenerateDescFactorial lam m n)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_C] at heval
  rw [mul_comm, heval, sub_mul, div_mul_cancel₀ _ hpow, mul_assoc, Finset.sum_mul]
  congr 2; refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hexp : (1 - x) ^ (n + 1) = (1 - x) ^ (n - l) * (1 - x) ^ (l + 1) := by
    rw [← pow_add, show n - l + (l + 1) = n + 1 by omega]
  rw [hexp]; field_simp [pow_ne_zero (l + 1) hx1]

/-- Real specialization of the Chu--Vandermonde finite-sum identity ($x \neq 1$). -/
theorem sum_Icc_degenerateDescFactorial_mul_pow_eq_degenerateEulerianPoly_real (lam : ℝ)
    (m n : ℕ) {x : ℝ} (hx : x ≠ 1) :
    ∑ k ∈ Finset.Icc 1 m, degenerateDescFactorial lam (k : ℝ) n * x ^ k =
      x * (degenerateEulerianPoly lam n).eval x / (1 - x) ^ (n + 1) -
        x ^ (m + 1) *
          ∑ l ∈ Finset.range (n + 1),
            (n.choose l : ℝ) * degenerateDescFactorial lam (m : ℝ) (n - l) *
              ((degenerateEulerianPoly lam l).eval x / (1 - x) ^ (l + 1)) :=
  sum_Icc_degenerateDescFactorial_mul_pow_eq_degenerateEulerianPoly lam m n hx

/-- Exact difference between the printed right-hand side and $\sum_{k=1}^m (k)_{n, \lambda} x^k$:
grouping the $l = 0$ Leibniz term under $x^{m + 2}$ shifts the sum by
$(m + 1)_{n, \lambda} x^{m + 1}$. -/
theorem printed_theorem8_rhs_sub_lhs (lam : K) (m n : ℕ) {x : K} (hx : x ≠ 1) :
    (x * (degenerateEulerianPoly lam n).eval x / (1 - x) ^ (n + 1) -
      x ^ (m + 2) *
        ∑ l ∈ Finset.range (n + 1),
          (n.choose l : K) * degenerateDescFactorial lam ((m : K) + 1) (n - l) *
            ((degenerateEulerianPoly lam l).eval x / (1 - x) ^ (l + 1))) -
      (∑ k ∈ Finset.Icc 1 m, degenerateDescFactorial lam (k : K) n * x ^ k) =
      degenerateDescFactorial lam ((m : K) + 1) n * x ^ (m + 1) := by
  have hsucc := sum_Icc_degenerateDescFactorial_mul_pow_eq_degenerateEulerianPoly lam (m + 1) n hx
  rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m),
    show ((m + 1 : ℕ) : K) = (m : K) + 1 by push_cast; rfl] at hsucc
  linear_combination -hsucc

/-- Leibniz-split finite-sum identity expressing $\sum_{k=1}^m (k)_{n, \lambda} x^k$ with the
$l = 0$ boundary term $(m + 1)_{n, \lambda} \frac{x^{m + 1}}{1 - x}$ separated from $1 \le l \le n$
for $x \neq 1$. -/
theorem sum_Icc_degenerateDescFactorial_mul_pow_eq_degenerateEulerianPoly_succ (lam : K)
    (m n : ℕ) {x : K} (hx : x ≠ 1) :
    ∑ k ∈ Finset.Icc 1 m, degenerateDescFactorial lam (k : K) n * x ^ k =
      x * (degenerateEulerianPoly lam n).eval x / (1 - x) ^ (n + 1) -
        degenerateDescFactorial lam ((m : K) + 1) n * x ^ (m + 1) / (1 - x) -
        x ^ (m + 2) *
          ∑ l ∈ Finset.Icc 1 n,
            (n.choose l : K) * degenerateDescFactorial lam ((m : K) + 1) (n - l) *
              ((degenerateEulerianPoly lam l).eval x / (1 - x) ^ (l + 1)) := by
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hdiff := printed_theorem8_rhs_sub_lhs lam m n hx
  have hrange : ∑ l ∈ Finset.range (n + 1),
        (n.choose l : K) * degenerateDescFactorial lam ((m : K) + 1) (n - l) *
          ((degenerateEulerianPoly lam l).eval x / (1 - x) ^ (l + 1)) =
      degenerateDescFactorial lam ((m : K) + 1) n / (1 - x) +
        ∑ l ∈ Finset.Icc 1 n, (n.choose l : K) * degenerateDescFactorial lam ((m : K) + 1) (n - l) *
          ((degenerateEulerianPoly lam l).eval x / (1 - x) ^ (l + 1)) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
    have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := rfl
    rw [hIco, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      degenerateEulerianPoly_zero, Polynomial.eval_one, pow_one, mul_one_div, add_comm]
  rw [hrange, mul_add] at hdiff
  have hcomb : x ^ (m + 2) * (degenerateDescFactorial lam ((m : K) + 1) n / (1 - x)) +
      degenerateDescFactorial lam ((m : K) + 1) n * x ^ (m + 1) =
      degenerateDescFactorial lam ((m : K) + 1) n * x ^ (m + 1) / (1 - x) := by
    rw [show m + 2 = (m + 1) + 1 from rfl, pow_succ]; field_simp [hx1]; ring
  linear_combination -hdiff - hcomb

/-- Real specialization of the Leibniz-split finite-sum identity ($x \neq 1$). -/
theorem sum_Icc_degenerateDescFactorial_mul_pow_eq_degenerateEulerianPoly_succ_real (lam : ℝ)
    (m n : ℕ) {x : ℝ} (hx : x ≠ 1) :
    ∑ k ∈ Finset.Icc 1 m, degenerateDescFactorial lam (k : ℝ) n * x ^ k =
      x * (degenerateEulerianPoly lam n).eval x / (1 - x) ^ (n + 1) -
        degenerateDescFactorial lam ((m : ℝ) + 1) n * x ^ (m + 1) / (1 - x) -
        x ^ (m + 2) *
          ∑ l ∈ Finset.Icc 1 n,
            (n.choose l : ℝ) * degenerateDescFactorial lam ((m : ℝ) + 1) (n - l) *
              ((degenerateEulerianPoly lam l).eval x / (1 - x) ^ (l + 1)) :=
  sum_Icc_degenerateDescFactorial_mul_pow_eq_degenerateEulerianPoly_succ lam m n hx

/-- Concrete counterexample on $\mathbb{R}$ at $\lambda = 1 / 3$, $m = 1$, $n = 1$, and
$x = 1 / 2$ ($1 \le m$, $1 \le n$, $|x| < 1$, $x \neq 1$): the finite sum equals $1 / 2$, whereas
grouping the $l = 0$ term under $x^{m + 2}$ produces $1$. -/
theorem theorem8_printed_counterexample :
    (∑ k ∈ Finset.Icc (1 : ℕ) 1,
        degenerateDescFactorial (1 / 3 : ℝ) (k : ℝ) 1 * (1 / 2 : ℝ) ^ k) = 1 / 2 ∧
      ((1 / 2 : ℝ) * (degenerateEulerianPoly (1 / 3 : ℝ) 1).eval (1 / 2) /
          (1 - (1 / 2 : ℝ)) ^ (1 + 1) -
        (1 / 2 : ℝ) ^ (1 + 2) * ∑ l ∈ Finset.range (1 + 1),
          (Nat.choose 1 l : ℝ) * degenerateDescFactorial (1 / 3 : ℝ) ((1 : ℝ) + 1) (1 - l) *
            ((degenerateEulerianPoly (1 / 3 : ℝ) l).eval (1 / 2) /
              (1 - (1 / 2 : ℝ)) ^ (l + 1))) = 1 ∧
      (∑ k ∈ Finset.Icc (1 : ℕ) 1,
          degenerateDescFactorial (1 / 3 : ℝ) (k : ℝ) 1 * (1 / 2 : ℝ) ^ k) ≠
        (1 / 2 : ℝ) * (degenerateEulerianPoly (1 / 3 : ℝ) 1).eval (1 / 2) /
            (1 - (1 / 2 : ℝ)) ^ (1 + 1) -
          (1 / 2 : ℝ) ^ (1 + 2) * ∑ l ∈ Finset.range (1 + 1),
            (Nat.choose 1 l : ℝ) * degenerateDescFactorial (1 / 3 : ℝ) ((1 : ℝ) + 1) (1 - l) *
              ((degenerateEulerianPoly (1 / 3 : ℝ) l).eval (1 / 2) /
                (1 - (1 / 2 : ℝ)) ^ (l + 1)) := by
  rw [Finset.Icc_self, Finset.sum_singleton, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [degenerateEulerianPoly_zero, degenerateEulerianPoly_one, Polynomial.eval_one,
    degenerateDescFactorial_one]; norm_num

variable [CharZero K]

/-- Formal exponential generating function
$\frac{t - 1}{t - e_{-\lambda}((t - 1) X)} = \sum_{n=0}^{\infty} A_{n, \lambda}(t) \frac{X^n}{n!}$
over any characteristic-zero field $K$ for $t \neq 1$. -/
theorem PowerSeries.degEulerianExpSeries_eq (lam : K) {t : K} (ht : t ≠ 1) :
    PowerSeries.C (t - 1) *
        (PowerSeries.C t - PowerSeries.rescale (t - 1) (PowerSeries.degExp (-lam) 1))⁻¹ =
      PowerSeries.degEulerianExpSeries lam t := by
  have hconst : PowerSeries.constantCoeff
      (PowerSeries.C t - PowerSeries.rescale (t - 1) (PowerSeries.degExp (-lam) 1)) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, PowerSeries.coeff_zero_C,
      PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_degExp]
    exact sub_ne_zero.mpr ht
  symm; rw [PowerSeries.eq_mul_inv_iff_mul_eq hconst]
  exact PowerSeries.degEulerianExpSeries_mul_sub_eq_C lam t

/-- Real specialization of the exponential generating function for $t \neq 1$. -/
theorem PowerSeries.degEulerianExpSeries_eq_real (lam : ℝ) {t : ℝ} (ht : t ≠ 1) :
    PowerSeries.C (t - 1) *
        (PowerSeries.C t - PowerSeries.rescale (t - 1) (PowerSeries.degExp (-lam) 1))⁻¹ =
      PowerSeries.degEulerianExpSeries lam t := PowerSeries.degEulerianExpSeries_eq lam ht

/-- Classical $\lambda = 0$ specialization of `PowerSeries.degEulerianExpSeries`. -/
@[simp] theorem PowerSeries.degEulerianExpSeries_zero_left (t : K) :
    PowerSeries.degEulerianExpSeries (0 : K) t =
      PowerSeries.mk fun n ↦ (n.factorial : K)⁻¹ * Equiv.Perm.eulerianPoly t 1 n := by
  ext n; rw [PowerSeries.coeff_degEulerianExpSeries, PowerSeries.coeff_mk, Algebra.smul_def,
    map_inv₀, map_natCast]; congr 1
  rcases n with _ | k
  · simp
  · rw [degenerateEulerianPoly_zero_left_of_pos (Nat.succ_pos k),
      Polynomial.hirzebruchEulerianPoly_def,
      Equiv.Perm.eulerianPoly_eq_sum_eulerianNumber t 1 (Nat.succ_pos k),
      Polynomial.eval_finsetSum]
    simp

/-- Classical exponential generating function
$\frac{t - 1}{t - e^{(t - 1) X}} = \sum_{n=0}^{\infty} A_n(t) \frac{X^n}{n!}$ for $t \neq 1$. -/
theorem PowerSeries.eulerianExpSeries_eq {t : K} (ht : t ≠ 1) :
    PowerSeries.C (t - 1) *
        (PowerSeries.C t - PowerSeries.rescale (t - 1) (PowerSeries.exp K))⁻¹ =
      PowerSeries.mk fun n ↦ (n.factorial : K)⁻¹ * Equiv.Perm.eulerianPoly t 1 n := by
  simpa using PowerSeries.degEulerianExpSeries_eq (0 : K) ht

end FieldResults

/-! ### Non-vacuity witness on intended parameters -/

/-- Concrete real witness ($\lambda = 2$, $n = 2$, $m = 2$, $x = 1 / 2$, $t = 2$) verifying
non-degenerate behavior of `degenerateEulerianPoly`, `degenerateEulerianNumber`,
`PowerSeries.degEulerianExpSeries`, and the finite falling-factorial power sum. -/
theorem exists_section3_witness :
    ∃ (lam x t : ℝ) (n m : ℕ),
      1 ≤ n ∧ 1 ≤ m ∧ |x| < 1 ∧ x ≠ 1 ∧ t ≠ 1 ∧
      degenerateEulerianPoly lam n = C (-1) + C 3 * X ∧
      (degenerateEulerianPoly lam n).degree = (n - 1 : ℕ) ∧
      degenerateEulerianNumber lam n 0 = -1 ∧
      degenerateEulerianNumber lam n 1 = 3 ∧
      degenerateEulerianNumber lam n 2 = 0 ∧
      PowerSeries.degEulerianExpSeries lam t ≠ 0 ∧
      (∑ k ∈ Finset.Icc 1 m, degenerateDescFactorial lam (k : ℝ) n * x ^ k) = -1 / 2 ∧
      (∑ k ∈ Finset.Icc 1 m, degenerateDescFactorial lam (k : ℝ) n * x ^ k) ≠ 0 := by
  refine ⟨2, 1 / 2, 2, 2, 2, by omega, by omega, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [degenerateEulerianPoly_two]; norm_num
  · refine degree_degenerateEulerianPoly (by omega) ?_
    rw [degenerateAscFactorial_two]; norm_num
  · rw [degenerateEulerianNumber_zero_right, degenerateDescFactorial_two]; norm_num
  · have hpred := degenerateEulerianNumber_pred (2 : ℝ) (n := 2) (by omega)
    rw [show (2 - 1 : ℕ) = 1 from rfl, degenerateAscFactorial_two] at hpred; linarith
  · exact degenerateEulerianNumber_self (2 : ℝ) (by omega)
  · intro h; have hc := congrArg PowerSeries.constantCoeff h; simp at hc
  · have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide), degenerateDescFactorial_two,
      degenerateDescFactorial_two]; norm_num
  · have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide), degenerateDescFactorial_two,
      degenerateDescFactorial_two]; norm_num

end Papers.arxiv_2112_11039
