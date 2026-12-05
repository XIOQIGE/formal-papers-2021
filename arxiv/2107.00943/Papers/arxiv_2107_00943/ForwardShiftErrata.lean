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

public import Papers.arxiv_2107_00943.TwoStepShiftStructural

/-!
# Errata Counterexamples for Section 2 Part B

Formal counterexamples on the genuine Macdonald-weight orthogonal polynomial carriers disproving
five algebraic and typographical statement discrepancies in Section 2 Part B (`lines 436–537`) of
Semyon Yakubovich, *Discrete orthogonal polynomials associated with Macdonald function*
(`main.tex`, `arXiv:2107.00943`):

1. **`Eq. (2.30)` (`line 436`) & `Eq. (2.32)` (`line 444`)**: The preprint prints
   $-\frac{2 B_n}{a_n} \frac{\partial a_n}{\partial t}$ in place of
   $+\frac{2 B_n}{a_n} \frac{\partial a_n}{\partial t}$, disproved on the full equations by
   `erratum_eq_2_30_counterexample` (all $n \ge 0$) and `erratum_eq_2_32_counterexample`
   (all $n \ge 2$).
2. **`Eq. (2.38)` (`line 484`)**: The preprint prints $(\nu + 2n - 5) a_{n-2} + b_{n-2}$ in
   place of $(\nu - 2n + 3) a_{n-2} + b_{n-2}$, disproved against the full equation for $d_{n,n-2}$
   by `erratum_eq_2_38_counterexample_of_le` (all $n \ge 3$) and `erratum_eq_2_38_counterexample`
   ($n = 3$).
3. **`Eq. (2.41)` (`line 504`)**: The preprint misprints the $(1 / a_n^2) \partial_t a_n$
   multiplier, disproved against the full equation for $d_{2,1}$ at $\nu = 0, n = 2$ by
   `erratum_eq_2_41_counterexample`.
4. **Theorem 3 (`Eq. (2.43)`, `lines 530–537`)**: Carries the `(2.38)` sign slip into the
   $P_{n-2}(x)$ term and prints $P_{n-1}(k; t, \lambda)$ instead of $P_{n-1}(x; t, \lambda)$
   inside the Christoffel–Darboux bracket, disproved both on the full equation `(2.43)` by
   `erratum_thm3_counterexample` (all $n \ge 3$) and `erratum_eq_2_43_counterexample`, and on the
   summand bracket at $n = 3, k = 2$ by `erratum_thm3_bracket_counterexample`.
-/

public section

open Filter Finset Polynomial Real Set
open scoped Polynomial Topology

namespace Papers.arxiv_2107_00943

/-! ### Strict positivity of `∂_t a_n` and full-equation disproofs of `(2.30)`, `(2.32)`,
`(2.38)`, and `(2.41)` -/

/-- Strict positivity of the time derivative `∂_t a_n(t, λ) > 0` for all `n : ℕ` on `-1 < ν`,
`0 < t`, `0 < lam < 1`. -/
theorem deriv_macdonaldLeadCoeff_time_pos {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    0 < deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t := by
  have han : 0 < macdonaldLeadCoeff ν t lam n := macdonaldLeadCoeff_pos hν ht.le hlam0 hlam1 n
  have h29 := tsum_sq_eval_macdonaldOrthoPoly_mul_deriv_weight hν ht hlam0 hlam1 n
  let f : ℕ → ℝ := fun k ↦ ((macdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 *
    deriv (fun u ↦ macdonaldWeight ν u lam k) t
  have hdw_neg : ∀ k : ℕ, deriv (fun u ↦ macdonaldWeight ν u lam k) t < 0 := fun k ↦ by
    cases k with
    | zero =>
      rw [deriv_macdonaldWeight_time_zero ν lam ht]
      linarith [macdonaldKernel_pos_of_pos ν ht]
    | succ r =>
      rw [deriv_macdonaldWeight_time ν lam ht (Nat.succ_pos r), Nat.succ_eq_add_one,
        Nat.add_sub_cancel]
      have hw := macdonaldWeight_pos hν ht.le hlam0 r
      have hdiv : 0 < lam / ((r + 1 : ℕ) : ℝ) := by positivity
      nlinarith
  have hf_nonpos : ∀ k : ℕ, f k ≤ 0 := fun k ↦
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hdw_neg k).le
  have hP_ne : macdonaldOrthoPoly ν t lam n ≠ 0 := by
    intro h0
    have hc : (macdonaldOrthoPoly ν t lam n).coeff n = macdonaldLeadCoeff ν t lam n := by
      rw [macdonaldLeadCoeff_def, discreteLeadCoeff_def, macdonaldOrthoPoly_def]
    rw [h0, coeff_zero] at hc
    linarith
  obtain ⟨k₀, _, hk₀_ne⟩ := exists_nat_ge_eval_ne_zero hP_ne 0
  have hfk₀_neg : f k₀ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hk₀_ne) (hdw_neg k₀)
  have hsumm : Summable f := by
    rw [← summable_neg_iff, ← summable_nat_add_iff 1]
    have hw := isAdmissibleDiscreteWeight_macdonaldWeight hν ht.le hlam0 hlam1
    refine Summable.of_nonneg_of_le (fun r ↦ neg_nonneg.mpr (hf_nonpos (r + 1))) (fun r ↦ ?_)
      ((summable_eval_mul_eval_mul_weight hw
        ((macdonaldOrthoPoly ν t lam n).comp (X + 1))
        ((macdonaldOrthoPoly ν t lam n).comp (X + 1))).mul_left lam)
    dsimp only [f]; rw [deriv_macdonaldWeight_time ν lam ht (Nat.succ_pos r)]
    have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
    have hdiv : lam / ((r + 1 : ℕ) : ℝ) ≤ lam := div_le_self hlam0.le hr1
    have hnonneg : 0 ≤ ((macdonaldOrthoPoly ν t lam n).comp (X + 1)).eval (r : ℝ) *
        ((macdonaldOrthoPoly ν t lam n).comp (X + 1)).eval (r : ℝ) *
        macdonaldWeight ν t lam r :=
      mul_nonneg (mul_self_nonneg _) (macdonaldWeight_pos hν ht.le hlam0 r).le
    have heq : -(((macdonaldOrthoPoly ν t lam n).eval ((r + 1 : ℕ) : ℝ)) ^ 2 *
        (-(lam / ((r + 1 : ℕ) : ℝ)) * macdonaldWeight ν t lam r)) =
        (lam / ((r + 1 : ℕ) : ℝ)) *
          (((macdonaldOrthoPoly ν t lam n).comp (X + 1)).eval (r : ℝ) *
            ((macdonaldOrthoPoly ν t lam n).comp (X + 1)).eval (r : ℝ) *
            macdonaldWeight ν t lam r) := by
      simp only [eval_comp, eval_add, eval_X, eval_one, Nat.cast_add, Nat.cast_one]; ring
    have hr_sub : r.succ - 1 = r := rfl
    rw [Nat.succ_eq_add_one, hr_sub, heq]
    exact mul_le_mul_of_nonneg_right hdiv hnonneg
  have hsum_neg : ∑' k : ℕ, f k < 0 := by
    simpa using Summable.tsum_lt_tsum (i := k₀) hf_nonpos hfk₀_neg hsumm summable_zero
  change ∑' k : ℕ, f k =
      -(2 / macdonaldLeadCoeff ν t lam n) * deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t at h29
  have hdiv_pos : 0 < 2 / macdonaldLeadCoeff ν t lam n := by positivity
  nlinarith

/-- Full-equation counterexample to the printed sign in `Eq. (2.30)` (`main.tex` line 436):
replacing `+(2 B_n / a_n) ∂_t a_n` by `-(2 B_n / a_n) ∂_t a_n` violates the shifted squared-norm
identity for all `n : ℕ`, `-1 < ν`, `0 < t`, `0 < lam < 1`. -/
theorem erratum_eq_2_30_counterexample {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    ∑' k : ℕ, ((macdonaldOrthoPoly ν t lam n).eval ((k : ℝ) + 1)) ^ 2 *
      macdonaldWeight ν t lam k ≠
      (1 / lam) *
        (deriv (fun s ↦
          macdonaldSubleadCoeff ν s lam n / macdonaldLeadCoeff ν s lam n +
            macdonaldSubleadCoeff ν s lam (n + 1) / macdonaldLeadCoeff ν s lam (n + 1)) t -
        (2 * macdonaldRecB ν t lam n / macdonaldLeadCoeff ν t lam n) *
          deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t) := by
  rw [tsum_sq_eval_macdonaldOrthoPoly_add_one hν ht hlam0 hlam1 n]
  have han : 0 < macdonaldLeadCoeff ν t lam n := macdonaldLeadCoeff_pos hν ht.le hlam0 hlam1 n
  have hBn : 0 < macdonaldRecB ν t lam n := macdonaldRecB_pos hν ht.le hlam0 hlam1 n
  have hdan : 0 < deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t :=
    deriv_macdonaldLeadCoeff_time_pos hν ht hlam0 hlam1 n
  have hc_pos : 0 < 1 / lam := by positivity
  have hX_pos : 0 < (2 * macdonaldRecB ν t lam n / macdonaldLeadCoeff ν t lam n) *
      deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t := by positivity
  intro heq
  have hcancel := mul_left_cancel₀ hc_pos.ne' heq
  linarith

/-- Full-equation counterexample to the printed `Eq. (2.32)` (`main.tex` line 444) for all `2 ≤ n`:
carrying `-(2 B_n / a_n) ∂_t a_n` from `(2.30)` violates the exact sum-of-squares formula for
`c_{n,j}` on `-1 < ν`, `0 < t`, `0 < lam < 1`. -/
theorem erratum_eq_2_32_counterexample {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.range (n - 1), (forwardShiftCoeff ν t lam n j) ^ 2 ≠
      (1 / lam) *
        (deriv (fun s ↦
          macdonaldSubleadCoeff ν s lam n / macdonaldLeadCoeff ν s lam n +
            macdonaldSubleadCoeff ν s lam (n + 1) / macdonaldLeadCoeff ν s lam (n + 1)) t -
        (2 * macdonaldRecB ν t lam n / macdonaldLeadCoeff ν t lam n) *
          deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t) -
      1 - (n : ℝ) ^ 2 / macdonaldRecA ν t lam n ^ 2 := by
  rw [sum_sq_forwardShiftCoeff hν ht hlam0 hlam1 hn]
  have han : 0 < macdonaldLeadCoeff ν t lam n := macdonaldLeadCoeff_pos hν ht.le hlam0 hlam1 n
  have hBn : 0 < macdonaldRecB ν t lam n := macdonaldRecB_pos hν ht.le hlam0 hlam1 n
  have hdan : 0 < deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t :=
    deriv_macdonaldLeadCoeff_time_pos hν ht hlam0 hlam1 n
  have hX_pos : 0 < (1 / lam) *
      ((2 * macdonaldRecB ν t lam n / macdonaldLeadCoeff ν t lam n) *
        deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t) := by positivity
  intro heq
  rw [mul_add (1 / lam), mul_sub (1 / lam)] at heq
  linarith

/-- Full-equation counterexample to the printed `Eq. (2.38)` (`main.tex` lines 484–486) for all
`3 ≤ n`: replacing `(ν - 2n + 3) a_{n-2} + b_{n-2}` by `(ν + 2n - 5) a_{n-2} + b_{n-2}` violates
the exact identity for `d_{n, n-2}` on `-1 < ν`, `0 < t`, `0 < lam < 1`. -/
theorem erratum_eq_2_38_counterexample_of_le {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 3 ≤ n) :
    twoStepShiftCoeff ν t lam n (n - 2) ≠
      (1 / (t * lam ^ 2)) *
        (macdonaldLeadCoeff ν t lam (n - 2) / macdonaldLeadCoeff ν t lam n -
          ((ν + 2 * (n : ℝ) - 5) * macdonaldLeadCoeff ν t lam (n - 2) +
            macdonaldSubleadCoeff ν t lam (n - 2)) *
            (1 / macdonaldLeadCoeff ν t lam n ^ 2) *
            deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t -
          macdonaldLeadCoeff ν t lam (n - 2) *
            deriv (fun s ↦ macdonaldSubleadCoeff ν s lam (n + 1) /
              (macdonaldLeadCoeff ν s lam (n + 1) * macdonaldLeadCoeff ν s lam n)) t -
          ∑' k : ℕ, deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
            ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
            (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k : ℝ) - 2) *
            macdonaldWeight ν t lam k) := by
  rw [twoStepShiftCoeff_sub_two hν ht hlam0 hlam1 (by omega)]
  have han2 : 0 < macdonaldLeadCoeff ν t lam (n - 2) :=
    macdonaldLeadCoeff_pos hν ht.le hlam0 hlam1 (n - 2)
  have han : 0 < macdonaldLeadCoeff ν t lam n := macdonaldLeadCoeff_pos hν ht.le hlam0 hlam1 n
  have hdan : 0 < deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t :=
    deriv_macdonaldLeadCoeff_time_pos hν ht hlam0 hlam1 n
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : 0 < 4 * ((n : ℝ) - 2) := by linarith
  have hc_pos : 0 < 1 / (t * lam ^ 2) := by positivity
  have hdiff_pos : 0 < 4 * ((n : ℝ) - 2) * macdonaldLeadCoeff ν t lam (n - 2) *
      (1 / macdonaldLeadCoeff ν t lam n ^ 2) *
      deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t := by positivity
  intro heq
  have hsub := sub_eq_zero.mpr (mul_left_cancel₀ hc_pos.ne' heq)
  linarith

/-- Full-equation counterexample to the printed `Eq. (2.38)` (`main.tex` lines 484–486) at `n = 3`:
`d_{3, 1}` differs strictly from the printed right-hand side for all `-1 < ν`, `0 < t`,
`0 < lam < 1`. -/
theorem erratum_eq_2_38_counterexample {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    twoStepShiftCoeff ν t lam 3 1 ≠
      (1 / (t * lam ^ 2)) *
        (macdonaldLeadCoeff ν t lam 1 / macdonaldLeadCoeff ν t lam 3 -
          ((ν + 2 * (3 : ℝ) - 5) * macdonaldLeadCoeff ν t lam 1 +
            macdonaldSubleadCoeff ν t lam 1) *
            (1 / macdonaldLeadCoeff ν t lam 3 ^ 2) *
            deriv (fun s ↦ macdonaldLeadCoeff ν s lam 3) t -
          macdonaldLeadCoeff ν t lam 1 *
            deriv (fun s ↦ macdonaldSubleadCoeff ν s lam 4 /
              (macdonaldLeadCoeff ν s lam 4 * macdonaldLeadCoeff ν s lam 3)) t -
          ∑' k : ℕ, deriv (fun s ↦ (macdonaldOrthoPoly ν s lam 3).eval (k : ℝ)) t *
            ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν)) *
            (macdonaldOrthoPoly ν t lam 1).eval ((k : ℝ) - 2) *
            macdonaldWeight ν t lam k) := by
  simpa using erratum_eq_2_38_counterexample_of_le hν ht hlam0 hlam1 (n := 3) (by decide)

/-- Full-equation counterexample to the printed `Eq. (2.41)` (`main.tex` lines 498–506) at
`ν = 0`, `n = 2`: the misprinted `(1 / a_n^2) ∂_t a_n` multiplier violates the exact identity for
`d_{2, 1}` for all `0 < t`, `0 < lam < 1`. -/
theorem erratum_eq_2_41_counterexample {t lam : ℝ} (ht : 0 < t) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    twoStepShiftCoeff 0 t lam 2 1 ≠
      (1 / (t * lam ^ 2)) *
        (macdonaldRecA 0 t lam 2 *
            (macdonaldRecB 0 t lam 2 + macdonaldRecB 0 t lam 1 + 1 - 2 * (2 : ℝ)) +
          macdonaldLeadCoeff 0 t lam 1 *
            deriv (fun s ↦
              macdonaldSubleadCoeff 0 s lam 4 * macdonaldSubleadCoeff 0 s lam 3 /
                (macdonaldLeadCoeff 0 s lam 4 * macdonaldLeadCoeff 0 s lam 3 *
                  macdonaldLeadCoeff 0 s lam 2) -
              macdonaldSubsubleadCoeff 0 s lam 4 /
                (macdonaldLeadCoeff 0 s lam 4 * macdonaldLeadCoeff 0 s lam 2)) t -
          (macdonaldSubleadCoeff 0 t lam 1 +
              ((0 : ℝ) + 1 - 2 * (2 : ℝ)) * macdonaldLeadCoeff 0 t lam 1) *
            deriv (fun s ↦ macdonaldSubleadCoeff 0 s lam 3 /
              (macdonaldLeadCoeff 0 s lam 3 * macdonaldLeadCoeff 0 s lam 2)) t +
          (((0 : ℝ) + 2 * ((2 : ℝ) - 1)) * macdonaldLeadCoeff 0 t lam 1 -
            ((0 : ℝ) - 1 + 2 * ((2 : ℝ) - 2) ^ 2) * macdonaldSubleadCoeff 0 t lam 1 -
            macdonaldSubsubleadCoeff 0 t lam 1) *
            (1 / macdonaldLeadCoeff 0 t lam 2 ^ 2) *
            deriv (fun s ↦ macdonaldLeadCoeff 0 s lam 2) t -
          ∑' k : ℕ, deriv (fun s ↦ (macdonaldOrthoPoly 0 s lam 2).eval (k : ℝ)) t *
            ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + (0 : ℝ))) *
            (macdonaldOrthoPoly 0 t lam 1).eval ((k : ℝ) - 2) *
            macdonaldWeight 0 t lam k) := by
  have hν0 : (-1 : ℝ) < 0 := by norm_num
  have htrue := twoStepShiftCoeff_sub_one_series hν0 ht hlam0 hlam1 (n := 2) (by decide)
  norm_num only [Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat] at htrue
  rw [htrue]
  have ha1 : 0 < macdonaldLeadCoeff 0 t lam 1 := macdonaldLeadCoeff_pos hν0 ht.le hlam0 hlam1 1
  have ha2 : 0 < macdonaldLeadCoeff 0 t lam 2 := macdonaldLeadCoeff_pos hν0 ht.le hlam0 hlam1 2
  have hda2 : 0 < deriv (fun s ↦ macdonaldLeadCoeff 0 s lam 2) t :=
    deriv_macdonaldLeadCoeff_time_pos hν0 ht hlam0 hlam1 2
  have hc_pos : 0 < 1 / (t * lam ^ 2) := by positivity
  have hdiff_pos : 0 < 4 * macdonaldLeadCoeff 0 t lam 1 *
      (1 / macdonaldLeadCoeff 0 t lam 2 ^ 2) *
      deriv (fun s ↦ macdonaldLeadCoeff 0 s lam 2) t := by positivity
  intro heq
  have hsub := sub_eq_zero.mpr (mul_left_cancel₀ hc_pos.ne' heq)
  linarith

/-! ### Theorem 3 (`Eq. (2.43)`) bracket and full-equation counterexamples -/

/-- Counterexample to the misprinted Christoffel–Darboux bracket in **Theorem 3** (`Eq. (2.43)`,
`main.tex` line 537) at `n = 3`, `k = 2` (where the summand prefactor `k(k - 1) = 2` is nonzero;
at `k ∈ {0, 1}` the `k(k - 1)` factor in `(2.43)` vanishes identically): replacing `P_{n-1}(x)` by
`P_{n-1}(k)` inside `P_{n-1}(x) P_{n-2}(k - 2) - P_{n-2}(x) P_{n-1}(k - 2)` fails off the poles
`x ≠ m - 2`. See `erratum_thm3_counterexample` for the full-equation disproof of `(2.43)`. -/
theorem erratum_thm3_bracket_counterexample {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ x : ℝ, (∀ m : ℕ, x ≠ (m : ℝ) - 2) ∧
      (macdonaldOrthoPoly ν t lam 2).eval (2 : ℝ) *
          (macdonaldOrthoPoly ν t lam 1).eval ((2 : ℝ) - 2) -
        (macdonaldOrthoPoly ν t lam 1).eval x *
          (macdonaldOrthoPoly ν t lam 2).eval ((2 : ℝ) - 2) ≠
      (macdonaldOrthoPoly ν t lam 2).eval x *
          (macdonaldOrthoPoly ν t lam 1).eval ((2 : ℝ) - 2) -
        (macdonaldOrthoPoly ν t lam 1).eval x *
          (macdonaldOrthoPoly ν t lam 2).eval ((2 : ℝ) - 2) := by
  have hx_nonpole : ∀ s ∈ ({(1 : ℝ) / 2, -(1 : ℝ) / 2} : Set ℝ), ∀ m : ℕ, s ≠ (m : ℝ) - 2 := by
    intro s hs m hsm
    rcases Set.mem_insert_iff.mp hs with h1 | h2
    · rw [h1] at hsm
      have h2' := congrArg (2 * ·) hsm
      norm_num at h2'
      have hint : (1 : ℤ) = 2 * ((m : ℤ) - 2) := by exact_mod_cast h2'
      omega
    · rw [Set.mem_singleton_iff.mp h2] at hsm
      have h2' := congrArg (2 * ·) hsm
      norm_num at h2'
      have hint : (-1 : ℤ) = 2 * ((m : ℤ) - 2) := by exact_mod_cast h2'
      omega
  by_contra hall; push Not at hall
  have hpos := hall ((1 : ℝ) / 2) (hx_nonpole _ (Or.inl rfl))
  have hneg := hall (-(1 : ℝ) / 2) (hx_nonpole _ (Or.inr rfl))
  have ha1 := macdonaldLeadCoeff_pos hν ht hlam0 hlam1 1
  have ha2 := macdonaldLeadCoeff_pos hν ht hlam0 hlam1 2
  have hB0 := macdonaldRecB_pos hν ht hlam0 hlam1 0
  have hP1_eval : ∀ y : ℝ, (macdonaldOrthoPoly ν t lam 1).eval y =
      macdonaldLeadCoeff ν t lam 1 * (y - macdonaldRecB ν t lam 0) := fun y ↦ by
    rw [(macdonaldOrthoPoly ν t lam 1).as_sum_range' 2
      (Nat.lt_succ_of_le (natDegree_macdonaldOrthoPoly hν ht hlam0 hlam1 1).le)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [zero_add, eval_add, eval_monomial, pow_zero, pow_one, mul_one]
    have hc0 : (macdonaldOrthoPoly ν t lam 1).coeff 0 = macdonaldSubleadCoeff ν t lam 1 := by
      rw [macdonaldSubleadCoeff_def, discreteSubleadCoeff_succ, macdonaldOrthoPoly_def]
    have hc1 : (macdonaldOrthoPoly ν t lam 1).coeff 1 = macdonaldLeadCoeff ν t lam 1 := by
      rw [macdonaldLeadCoeff_def, discreteLeadCoeff_def, macdonaldOrthoPoly_def]
    rw [hc0, hc1, macdonaldRecB_def, discreteRecB_def, macdonaldSubleadCoeff_def,
      discreteSubleadCoeff_zero, macdonaldLeadCoeff_def]
    simp only [Nat.zero_add]
    have ha1' := ha1.ne'
    rw [macdonaldLeadCoeff_def] at ha1'
    field_simp [ha1']; ring
  have hP1_ne : (macdonaldOrthoPoly ν t lam 1).eval ((2 : ℝ) - 2) ≠ 0 := by
    rw [hP1_eval]; nlinarith
  have hP2_pos : (macdonaldOrthoPoly ν t lam 2).eval ((1 : ℝ) / 2) =
      (macdonaldOrthoPoly ν t lam 2).eval (2 : ℝ) :=
    mul_right_cancel₀ hP1_ne (by linarith)
  have hP2_neg : (macdonaldOrthoPoly ν t lam 2).eval (-(1 : ℝ) / 2) =
      (macdonaldOrthoPoly ν t lam 2).eval (2 : ℝ) :=
    mul_right_cancel₀ hP1_ne (by linarith)
  have hP2_quad : ∀ y : ℝ, (macdonaldOrthoPoly ν t lam 2).eval y =
      (macdonaldOrthoPoly ν t lam 2).coeff 0 +
      (macdonaldOrthoPoly ν t lam 2).coeff 1 * y +
      macdonaldLeadCoeff ν t lam 2 * y ^ 2 := fun y ↦ by
    conv_lhs =>
      rw [(macdonaldOrthoPoly ν t lam 2).as_sum_range' 3
        (Nat.lt_succ_of_le (natDegree_macdonaldOrthoPoly hν ht hlam0 hlam1 2).le)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [zero_add, eval_add, eval_monomial, pow_zero, pow_one, mul_one]
    have hc2 : (macdonaldOrthoPoly ν t lam 2).coeff 2 = macdonaldLeadCoeff ν t lam 2 := by
      rw [macdonaldLeadCoeff_def, discreteLeadCoeff_def, macdonaldOrthoPoly_def]
    rw [hc2]
  rw [hP2_quad, hP2_quad] at hP2_pos hP2_neg
  linarith

private noncomputable def thm3ResiduePoly (ν t lam : ℝ) (n : ℕ) : ℝ[X] :=
  timeDerivPoly ν t lam n *
    (macdonaldOrthoPoly ν t lam (n - 2)).comp (X - C 2) *
    (macdonaldOrthoPoly ν t lam (n - 1) -
      (macdonaldOrthoPoly ν t lam (n - 1)).comp (X - C 2))

private lemma thm3ResiduePoly_ne_zero {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 3 ≤ n) :
    thm3ResiduePoly ν t lam n ≠ 0 := by
  have hXC : (X - C 2 : ℝ[X]) = X + C (-2) := by rw [sub_eq_add_neg, ← C_neg]
  have h1 : timeDerivPoly ν t lam n ≠ 0 := by
    intro h0
    have hc := coeff_timeDerivPoly_self ν t lam n
    rw [h0, coeff_zero] at hc
    linarith [deriv_macdonaldLeadCoeff_time_pos hν ht hlam0 hlam1 n]
  have h2 : (macdonaldOrthoPoly ν t lam (n - 2)).comp (X - C 2) ≠ 0 := by
    intro h0
    have hdeg := (natDegree_macdonaldOrthoPoly hν ht.le hlam0 hlam1 (n - 2)).le
    have hc : ((macdonaldOrthoPoly ν t lam (n - 2)).comp (X - C 2)).coeff (n - 2) =
        macdonaldLeadCoeff ν t lam (n - 2) := by
      rw [hXC, coeff_comp_X_add_C_self hdeg (-2),
        macdonaldLeadCoeff_def, discreteLeadCoeff_def, macdonaldOrthoPoly_def]
    rw [h0, coeff_zero] at hc
    linarith [macdonaldLeadCoeff_pos hν ht.le hlam0 hlam1 (n - 2)]
  have h3 : macdonaldOrthoPoly ν t lam (n - 1) -
      (macdonaldOrthoPoly ν t lam (n - 1)).comp (X - C 2) ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n - 1 = m + 1 := ⟨n - 2, by omega⟩
    rw [hm] at h0
    have hdeg := (natDegree_macdonaldOrthoPoly hν ht.le hlam0 hlam1 (m + 1)).le
    have hc : (macdonaldOrthoPoly ν t lam (m + 1) -
        (macdonaldOrthoPoly ν t lam (m + 1)).comp (X - C 2)).coeff m =
        2 * ((m + 1 : ℕ) : ℝ) * macdonaldLeadCoeff ν t lam (m + 1) := by
      rw [coeff_sub, hXC, coeff_comp_X_add_C_sub_one hdeg (-2),
        macdonaldLeadCoeff_def, discreteLeadCoeff_def, macdonaldOrthoPoly_def]
      ring
    rw [h0, coeff_zero] at hc
    have ha := macdonaldLeadCoeff_pos hν ht.le hlam0 hlam1 (m + 1)
    have hm_pos : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

private noncomputable def thm3PrintedSummand (ν t lam : ℝ) (n : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
    ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν) * macdonaldWeight ν t lam k /
      (x - (k : ℝ) + 2)) *
    ((macdonaldOrthoPoly ν t lam (n - 1)).eval (k : ℝ) *
        (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k : ℝ) - 2) -
      (macdonaldOrthoPoly ν t lam (n - 2)).eval x *
        (macdonaldOrthoPoly ν t lam (n - 1)).eval ((k : ℝ) - 2))

private lemma add_eps_ne_nat_sub_two (k₀ : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (k : ℕ) : (k₀ : ℝ) - 2 + ε ≠ (k : ℝ) - 2 := by
  intro heq
  rcases le_or_gt k k₀ with hle | hgt
  · have hk : (k : ℝ) ≤ (k₀ : ℝ) := Nat.cast_le.mpr hle
    linarith
  · have hk : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
    linarith

private lemma half_le_abs_denom_of_ne {k₀ k : ℕ} (hk : k ≠ k₀) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (1 : ℝ) / 2 ≤ |((k₀ : ℝ) - 2 + ε) - (k : ℝ) + 2| := by
  rcases lt_trichotomy k k₀ with hlt | rfl | hgt
  · have hk' : (k : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hlt
    rw [abs_of_pos (by linarith)]
    linarith
  · exact absurd rfl hk
  · have hk' : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
    rw [abs_of_neg (by linarith)]
    linarith

private lemma abs_eval_le_of_eps (P : ℝ[X]) (k₀ : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    |P.eval ((k₀ : ℝ) - 2 + ε)| ≤
      ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * (|(k₀ : ℝ) - 2| + 1) ^ i := by
  rw [P.eval_eq_sum_range]
  calc |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * ((k₀ : ℝ) - 2 + ε) ^ i|
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1),
          |P.coeff i * ((k₀ : ℝ) - 2 + ε) ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1),
          |P.coeff i| * (|(k₀ : ℝ) - 2| + 1) ^ i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_pow]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ i) (abs_nonneg _)
        calc |(k₀ : ℝ) - 2 + ε| ≤ |(k₀ : ℝ) - 2| + |ε| := abs_add_le _ _
          _ ≤ |(k₀ : ℝ) - 2| + 1 := by rw [abs_of_pos hε0]; linarith

private lemma continuous_eval_poly (P : ℝ[X]) : Continuous (fun x : ℝ ↦ P.eval x) := by
  have heq : (fun x : ℝ ↦ P.eval x) =
      fun x ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i :=
    funext fun x ↦ P.eval_eq_sum_range x
  rw [heq]
  classical
  induction Finset.range (P.natDegree + 1) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have hins : (fun x : ℝ ↦ ∑ j ∈ insert i s, P.coeff j * x ^ j) =
        fun x ↦ P.coeff i * x ^ i + ∑ j ∈ s, P.coeff j * x ^ j :=
      funext fun x ↦ Finset.sum_insert hi
    rw [hins]
    exact (continuous_const.mul (continuous_pow i)).add ih

private lemma tendsto_eps_atTop_zero :
    Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact (h0.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by
    dsimp only [Function.comp_apply]; push_cast; ring

private noncomputable def thm3Majorant (ν t lam : ℝ) (n k₀ k : ℕ) : ℝ :=
  let C₀ : ℝ := ∑ i ∈ Finset.range ((macdonaldOrthoPoly ν t lam (n - 2)).natDegree + 1),
    |(macdonaldOrthoPoly ν t lam (n - 2)).coeff i| * (|(k₀ : ℝ) - 2| + 1) ^ i
  let P₁ : ℝ[X] := timeDerivPoly ν t lam n * (X * (X - 1) * (X + C ν)) *
    macdonaldOrthoPoly ν t lam (n - 1) * (macdonaldOrthoPoly ν t lam (n - 2)).comp (X - C 2)
  let P₂ : ℝ[X] := timeDerivPoly ν t lam n * (X * (X - 1) * (X + C ν)) *
    (macdonaldOrthoPoly ν t lam (n - 1)).comp (X - C 2)
  (|P₁.eval (k : ℝ)| + C₀ * |P₂.eval (k : ℝ)|) * macdonaldWeight ν t lam k

private lemma thm3Majorant_nonneg {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t) (hlam0 : 0 < lam)
    (n k₀ k : ℕ) : 0 ≤ thm3Majorant ν t lam n k₀ k :=
  mul_nonneg (add_nonneg (abs_nonneg _)
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (abs_nonneg _)))
    (macdonaldWeight_pos hν ht hlam0 k).le

private lemma summable_thm3Majorant {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n k₀ : ℕ) :
    Summable (thm3Majorant ν t lam n k₀) := by
  have hw := isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1
  let C₀ : ℝ := ∑ i ∈ Finset.range ((macdonaldOrthoPoly ν t lam (n - 2)).natDegree + 1),
    |(macdonaldOrthoPoly ν t lam (n - 2)).coeff i| * (|(k₀ : ℝ) - 2| + 1) ^ i
  let P₁ : ℝ[X] := timeDerivPoly ν t lam n * (X * (X - 1) * (X + C ν)) *
    macdonaldOrthoPoly ν t lam (n - 1) * (macdonaldOrthoPoly ν t lam (n - 2)).comp (X - C 2)
  let P₂ : ℝ[X] := timeDerivPoly ν t lam n * (X * (X - 1) * (X + C ν)) *
    (macdonaldOrthoPoly ν t lam (n - 1)).comp (X - C 2)
  refine ((summable_eval_mul_weight hw P₁).norm.add
    ((summable_eval_mul_weight hw P₂).norm.mul_left C₀)).congr fun k ↦ ?_
  have hwk : 0 ≤ macdonaldWeight ν t lam k := (macdonaldWeight_pos hν ht hlam0 k).le
  simp only [thm3Majorant, C₀, P₁, P₂, norm_mul, Real.norm_eq_abs, abs_of_nonneg hwk]; ring

private lemma abs_eps_mul_thm3PrintedSummand_le {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n k₀ k : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    |ε * thm3PrintedSummand ν t lam n ((k₀ : ℝ) - 2 + ε) k| ≤
      (if k = k₀ then 1 else 2 * ε) * thm3Majorant ν t lam n k₀ k := by
  let C₀ : ℝ := ∑ i ∈ Finset.range ((macdonaldOrthoPoly ν t lam (n - 2)).natDegree + 1),
    |(macdonaldOrthoPoly ν t lam (n - 2)).coeff i| * (|(k₀ : ℝ) - 2| + 1) ^ i
  let P₁ : ℝ[X] := timeDerivPoly ν t lam n * (X * (X - 1) * (X + C ν)) *
    macdonaldOrthoPoly ν t lam (n - 1) * (macdonaldOrthoPoly ν t lam (n - 2)).comp (X - C 2)
  let P₂ : ℝ[X] := timeDerivPoly ν t lam n * (X * (X - 1) * (X + C ν)) *
    (macdonaldOrthoPoly ν t lam (n - 1)).comp (X - C 2)
  have hnum_bd :
      |deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
        ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν) * macdonaldWeight ν t lam k) *
        ((macdonaldOrthoPoly ν t lam (n - 1)).eval (k : ℝ) *
            (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k : ℝ) - 2) -
          (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k₀ : ℝ) - 2 + ε) *
            (macdonaldOrthoPoly ν t lam (n - 1)).eval ((k : ℝ) - 2))| ≤
      thm3Majorant ν t lam n k₀ k := by
    have hwk : 0 ≤ macdonaldWeight ν t lam k := (macdonaldWeight_pos hν ht.le hlam0 k).le
    have hC₀ : |(macdonaldOrthoPoly ν t lam (n - 2)).eval ((k₀ : ℝ) - 2 + ε)| ≤ C₀ :=
      abs_eval_le_of_eps _ k₀ hε0 hε1
    have hsplit_num :
        deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
          ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν) * macdonaldWeight ν t lam k) *
          ((macdonaldOrthoPoly ν t lam (n - 1)).eval (k : ℝ) *
              (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k : ℝ) - 2) -
            (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k₀ : ℝ) - 2 + ε) *
              (macdonaldOrthoPoly ν t lam (n - 1)).eval ((k : ℝ) - 2)) =
        P₁.eval (k : ℝ) * macdonaldWeight ν t lam k -
          (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k₀ : ℝ) - 2 + ε) *
            P₂.eval (k : ℝ) * macdonaldWeight ν t lam k := by
      simp only [P₁, P₂, eval_mul, eval_sub, eval_add, eval_one, eval_X, eval_C, eval_comp,
        eval_timeDerivPoly hν ht hlam0 hlam1]
      ring
    rw [hsplit_num]
    calc |P₁.eval (k : ℝ) * macdonaldWeight ν t lam k -
            (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k₀ : ℝ) - 2 + ε) *
              P₂.eval (k : ℝ) * macdonaldWeight ν t lam k|
        ≤ |P₁.eval (k : ℝ) * macdonaldWeight ν t lam k| +
            |(macdonaldOrthoPoly ν t lam (n - 2)).eval ((k₀ : ℝ) - 2 + ε) *
              P₂.eval (k : ℝ) * macdonaldWeight ν t lam k| := abs_sub _ _
      _ = (|P₁.eval (k : ℝ)| +
            |(macdonaldOrthoPoly ν t lam (n - 2)).eval ((k₀ : ℝ) - 2 + ε)| *
              |P₂.eval (k : ℝ)|) * macdonaldWeight ν t lam k := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hwk]; ring
      _ ≤ thm3Majorant ν t lam n k₀ k := by
          dsimp only [thm3Majorant, C₀, P₁, P₂]
          refine mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) hwk
          exact mul_le_mul_of_nonneg_right hC₀ (abs_nonneg _)
  have hfac : ε * thm3PrintedSummand ν t lam n ((k₀ : ℝ) - 2 + ε) k =
      (ε / (((k₀ : ℝ) - 2 + ε) - (k : ℝ) + 2)) *
        (deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
          ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν) * macdonaldWeight ν t lam k) *
          ((macdonaldOrthoPoly ν t lam (n - 1)).eval (k : ℝ) *
              (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k : ℝ) - 2) -
            (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k₀ : ℝ) - 2 + ε) *
              (macdonaldOrthoPoly ν t lam (n - 1)).eval ((k : ℝ) - 2))) := by
    dsimp only [thm3PrintedSummand]; ring
  rw [hfac, abs_mul]
  split_ifs with hk
  · subst hk
    have h1 : ((k : ℝ) - 2 + ε) - (k : ℝ) + 2 = ε := by ring
    rw [h1, div_self hε0.ne', abs_one, one_mul, one_mul]
    exact hnum_bd
  · have hden := half_le_abs_denom_of_ne hk hε0 hε1
    have hquot : |ε / (((k₀ : ℝ) - 2 + ε) - (k : ℝ) + 2)| ≤ 2 * ε := by
      rw [abs_div, abs_of_pos hε0]
      calc ε / |((k₀ : ℝ) - 2 + ε) - (k : ℝ) + 2|
          ≤ ε / ((1 : ℝ) / 2) := div_le_div_of_nonneg_left hε0.le (by norm_num) hden
        _ = 2 * ε := by ring
    exact mul_le_mul hquot hnum_bd (abs_nonneg _) (by linarith)

private lemma tendsto_eps_mul_tsum_thm3PrintedSummand {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n k₀ : ℕ) :
    let ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
    Tendsto (fun m : ℕ ↦ ε m * ∑' k : ℕ,
      thm3PrintedSummand ν t lam n ((k₀ : ℝ) - 2 + ε m) k) atTop
      (𝓝 (deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k₀ : ℝ)) t *
        ((k₀ : ℝ) * ((k₀ : ℝ) - 1) * ((k₀ : ℝ) + ν) * macdonaldWeight ν t lam k₀) *
        ((macdonaldOrthoPoly ν t lam (n - 1)).eval (k₀ : ℝ) *
            (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k₀ : ℝ) - 2) -
          (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k₀ : ℝ) - 2) *
            (macdonaldOrthoPoly ν t lam (n - 1)).eval ((k₀ : ℝ) - 2)))) := by
  intro ε
  have hε0 : ∀ m : ℕ, 0 < ε m := fun m ↦ by dsimp only [ε]; positivity
  have hε1 : ∀ m : ℕ, ε m ≤ 1 / 2 := fun m ↦ by
    dsimp only [ε]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := tendsto_eps_atTop_zero
  have hmaj_sum := summable_thm3Majorant hν ht.le hlam0 hlam1 n k₀
  let g : ℕ → ℕ → ℝ := fun m k ↦ ε m * thm3PrintedSummand ν t lam n ((k₀ : ℝ) - 2 + ε m) k
  have hg_sum : ∀ m : ℕ, Summable (g m) := fun m ↦ by
    refine hmaj_sum.of_norm_bounded fun k ↦ ?_
    rw [Real.norm_eq_abs]
    refine (abs_eps_mul_thm3PrintedSummand_le hν ht hlam0 hlam1 n k₀ k (hε0 m) (hε1 m)).trans ?_
    refine mul_le_of_le_one_left (thm3Majorant_nonneg hν ht.le hlam0 n k₀ k) ?_
    split_ifs <;> linarith [hε1 m]
  let tail : ℕ → ℝ := fun m ↦ ∑' k : ℕ, if k = k₀ then 0 else g m k
  have hsplit : ∀ m : ℕ, (ε m * ∑' k : ℕ, thm3PrintedSummand ν t lam n ((k₀ : ℝ) - 2 + ε m) k) =
      g m k₀ + tail m := fun m ↦ by
    rw [← tsum_mul_left]
    change (∑' k : ℕ, g m k) = g m k₀ + tail m
    have hhead : Summable (fun k : ℕ ↦ if k = k₀ then g m k₀ else 0) :=
      summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ by simp [Finset.notMem_singleton.mp hk]
    have htail : Summable (fun k : ℕ ↦ if k = k₀ then 0 else g m k) :=
      (hg_sum m).norm.of_norm_bounded fun k ↦ by split_ifs <;> simp
    have hhead_tsum : (∑' k : ℕ, if k = k₀ then g m k₀ else 0) = g m k₀ :=
      tsum_ite_eq k₀ (fun _ ↦ g m k₀)
    rw [← hhead_tsum, ← hhead.tsum_add htail]
    exact tsum_congr fun k ↦ by split_ifs with hk <;> simp [hk]
  have htail_tendsto : Tendsto tail atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (by simpa using hε_tendsto.const_mul (2 * ∑' k : ℕ, thm3Majorant ν t lam n k₀ k))
    have htail : Summable (fun k : ℕ ↦ if k = k₀ then 0 else g m k) :=
      (hg_sum m).norm.of_norm_bounded fun k ↦ by split_ifs <;> simp
    calc ‖tail m‖
        ≤ ∑' k : ℕ, ‖if k = k₀ then 0 else g m k‖ := norm_tsum_le_tsum_norm htail.norm
      _ ≤ ∑' k : ℕ, (2 * ε m) * thm3Majorant ν t lam n k₀ k := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) htail.norm (hmaj_sum.mul_left (2 * ε m))
          split_ifs with hk
          · simp only [norm_zero]
            exact mul_nonneg (by linarith [hε0 m]) (thm3Majorant_nonneg hν ht.le hlam0 n k₀ k)
          · rw [Real.norm_eq_abs]
            have hb := abs_eps_mul_thm3PrintedSummand_le hν ht hlam0 hlam1 n k₀ k (hε0 m) (hε1 m)
            simp only [hk, ↓reduceIte] at hb
            exact hb
      _ = (2 * ∑' k : ℕ, thm3Majorant ν t lam n k₀ k) * ε m := by rw [tsum_mul_left]; ring
  have hhead_tendsto : Tendsto (fun m ↦ g m k₀) atTop
      (𝓝 (deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k₀ : ℝ)) t *
        ((k₀ : ℝ) * ((k₀ : ℝ) - 1) * ((k₀ : ℝ) + ν) * macdonaldWeight ν t lam k₀) *
        ((macdonaldOrthoPoly ν t lam (n - 1)).eval (k₀ : ℝ) *
            (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k₀ : ℝ) - 2) -
          (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k₀ : ℝ) - 2) *
            (macdonaldOrthoPoly ν t lam (n - 1)).eval ((k₀ : ℝ) - 2)))) := by
    have hx_tendsto : Tendsto (fun m : ℕ ↦ (k₀ : ℝ) - 2 + ε m) atTop (𝓝 ((k₀ : ℝ) - 2)) := by
      simpa using tendsto_const_nhds.add hε_tendsto
    let P_head : ℝ[X] :=
      C (deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k₀ : ℝ)) t *
          ((k₀ : ℝ) * ((k₀ : ℝ) - 1) * ((k₀ : ℝ) + ν) * macdonaldWeight ν t lam k₀)) *
        (C ((macdonaldOrthoPoly ν t lam (n - 1)).eval (k₀ : ℝ) *
            (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k₀ : ℝ) - 2)) -
          macdonaldOrthoPoly ν t lam (n - 2) *
            C ((macdonaldOrthoPoly ν t lam (n - 1)).eval ((k₀ : ℝ) - 2)))
    have hP_tendsto := ((continuous_eval_poly P_head).tendsto ((k₀ : ℝ) - 2)).comp hx_tendsto
    simp only [P_head, eval_mul, eval_sub, eval_C] at hP_tendsto
    refine hP_tendsto.congr fun m ↦ ?_
    dsimp only [Function.comp_apply, g, thm3PrintedSummand]
    have h1 : ((k₀ : ℝ) - 2 + ε m) - (k₀ : ℝ) + 2 = ε m := by ring
    rw [h1]
    have hne := (hε0 m).ne'
    field_simp [hne]
  simpa only [add_zero] using (hhead_tendsto.add htail_tendsto).congr fun m ↦ (hsplit m).symm

/-- Full-equation counterexample to the printed **Theorem 3** (`Eq. (2.43)`, `main.tex` lines
530–537): for every `-1 < ν`, `0 < t`, `0 < lam < 1`, and `3 ≤ n`, there exists a non-pole
`x : ℝ` (`∀ k : ℕ, x ≠ k - 2`) at which `P_n(x + 2; t, λ)` differs strictly from the printed
right-hand side of `(2.43)`. -/
theorem erratum_thm3_counterexample {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 3 ≤ n) :
    ∃ x : ℝ, (∀ k : ℕ, x ≠ (k : ℝ) - 2) ∧
      (macdonaldOrthoPoly ν t lam n).eval (x + 2) ≠
        (macdonaldOrthoPoly ν t lam n).eval x +
        (2 * (n : ℝ) / macdonaldRecA ν t lam n) * (macdonaldOrthoPoly ν t lam (n - 1)).eval x -
        (1 / (t * lam ^ 2)) *
          (macdonaldLeadCoeff ν t lam (n - 3) / (macdonaldLeadCoeff ν t lam n) ^ 2) *
          deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t *
          (macdonaldOrthoPoly ν t lam (n - 3)).eval x +
        (1 / (t * lam ^ 2)) *
          (macdonaldLeadCoeff ν t lam (n - 2) / macdonaldLeadCoeff ν t lam n -
            ((ν + 2 * (n : ℝ) - 5) * macdonaldLeadCoeff ν t lam (n - 2) +
              macdonaldSubleadCoeff ν t lam (n - 2)) *
              (1 / macdonaldLeadCoeff ν t lam n ^ 2) *
              deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t -
            macdonaldLeadCoeff ν t lam (n - 2) *
              deriv (fun s ↦ macdonaldSubleadCoeff ν s lam (n + 1) /
                (macdonaldLeadCoeff ν s lam (n + 1) * macdonaldLeadCoeff ν s lam n)) t) *
          (macdonaldOrthoPoly ν t lam (n - 2)).eval x -
        (macdonaldRecA ν t lam (n - 1) / (t * lam ^ 2)) * ∑' k : ℕ,
          deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
            ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν) * macdonaldWeight ν t lam k /
              (x - (k : ℝ) + 2)) *
            ((macdonaldOrthoPoly ν t lam (n - 1)).eval (k : ℝ) *
                (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k : ℝ) - 2) -
              (macdonaldOrthoPoly ν t lam (n - 2)).eval x *
                (macdonaldOrthoPoly ν t lam (n - 1)).eval ((k : ℝ) - 2)) := by
  by_contra hall; push Not at hall
  obtain ⟨k₀, hk₀_ge, hk₀_ne⟩ :=
    exists_nat_ge_eval_ne_zero (thm3ResiduePoly_ne_zero hν ht hlam0 hlam1 hn) 2
  let ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
  have hε0 : ∀ m : ℕ, 0 < ε m := fun m ↦ by dsimp only [ε]; positivity
  have hε1 : ∀ m : ℕ, ε m ≤ 1 / 2 := fun m ↦ by
    dsimp only [ε]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := tendsto_eps_atTop_zero
  let Q_diff : ℝ[X] :=
    (macdonaldOrthoPoly ν t lam n).comp (X + C 2) -
      (macdonaldOrthoPoly ν t lam n +
        C (2 * (n : ℝ) / macdonaldRecA ν t lam n) * macdonaldOrthoPoly ν t lam (n - 1) -
        C ((1 / (t * lam ^ 2)) *
          (macdonaldLeadCoeff ν t lam (n - 3) / (macdonaldLeadCoeff ν t lam n) ^ 2) *
          deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t) *
          macdonaldOrthoPoly ν t lam (n - 3) +
        C ((1 / (t * lam ^ 2)) *
          (macdonaldLeadCoeff ν t lam (n - 2) / macdonaldLeadCoeff ν t lam n -
            ((ν + 2 * (n : ℝ) - 5) * macdonaldLeadCoeff ν t lam (n - 2) +
              macdonaldSubleadCoeff ν t lam (n - 2)) *
              (1 / macdonaldLeadCoeff ν t lam n ^ 2) *
              deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t -
            macdonaldLeadCoeff ν t lam (n - 2) *
              deriv (fun s ↦ macdonaldSubleadCoeff ν s lam (n + 1) /
                (macdonaldLeadCoeff ν s lam (n + 1) * macdonaldLeadCoeff ν s lam n)) t)) *
          macdonaldOrthoPoly ν t lam (n - 2))
  have h_eq_m : ∀ m : ℕ, ε m * Q_diff.eval ((k₀ : ℝ) - 2 + ε m) =
      -(macdonaldRecA ν t lam (n - 1) / (t * lam ^ 2)) *
        (ε m * ∑' k : ℕ, thm3PrintedSummand ν t lam n ((k₀ : ℝ) - 2 + ε m) k) := fun m ↦ by
    have hm := hall ((k₀ : ℝ) - 2 + ε m) (add_eps_ne_nat_sub_two k₀ (hε0 m) (hε1 m))
    have hQ_eval : Q_diff.eval ((k₀ : ℝ) - 2 + ε m) =
        -(macdonaldRecA ν t lam (n - 1) / (t * lam ^ 2)) *
          ∑' k : ℕ, thm3PrintedSummand ν t lam n ((k₀ : ℝ) - 2 + ε m) k := by
      simp only [Q_diff, thm3PrintedSummand, eval_sub, eval_add, eval_mul, eval_comp,
        eval_X, eval_C]
      linarith
    rw [hQ_eval]; ring
  have hx_tendsto : Tendsto (fun m : ℕ ↦ (k₀ : ℝ) - 2 + ε m) atTop (𝓝 ((k₀ : ℝ) - 2)) := by
    simpa using tendsto_const_nhds.add hε_tendsto
  have hlhs_tendsto : Tendsto (fun m : ℕ ↦ ε m * Q_diff.eval ((k₀ : ℝ) - 2 + ε m))
      atTop (𝓝 0) := by
    simpa using hε_tendsto.mul (((continuous_eval_poly Q_diff).tendsto _).comp hx_tendsto)
  have hrhs_tendsto := (tendsto_eps_mul_tsum_thm3PrintedSummand hν ht hlam0 hlam1 n k₀).const_mul
    (-(macdonaldRecA ν t lam (n - 1) / (t * lam ^ 2)))
  have hzero := tendsto_nhds_unique hlhs_tendsto (hrhs_tendsto.congr fun m ↦ (h_eq_m m).symm)
  have hA_pos : 0 < macdonaldRecA ν t lam (n - 1) := by
    have hp := macdonaldRecA_succ_pos hν ht.le hlam0 hlam1 (n - 2)
    have hn2 : (n - 2) + 1 = n - 1 := by omega
    rwa [hn2] at hp
  have hpref_ne : -(macdonaldRecA ν t lam (n - 1) / (t * lam ^ 2)) ≠ 0 :=
    neg_ne_zero.mpr (by positivity)
  have hk₀_2 : (2 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_ge
  have hk_wt_pos : 0 < (k₀ : ℝ) * ((k₀ : ℝ) - 1) * ((k₀ : ℝ) + ν) *
      macdonaldWeight ν t lam k₀ :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      (macdonaldWeight_pos hν ht.le hlam0 k₀)
  have hR_eval : (thm3ResiduePoly ν t lam n).eval (k₀ : ℝ) =
      deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k₀ : ℝ)) t *
        ((macdonaldOrthoPoly ν t lam (n - 1)).eval (k₀ : ℝ) *
            (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k₀ : ℝ) - 2) -
          (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k₀ : ℝ) - 2) *
            (macdonaldOrthoPoly ν t lam (n - 1)).eval ((k₀ : ℝ) - 2)) := by
    simp only [thm3ResiduePoly, eval_mul, eval_sub, eval_comp, eval_X, eval_C,
      eval_timeDerivPoly hν ht hlam0 hlam1]
    ring
  have hres_eq :
      deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k₀ : ℝ)) t *
        ((k₀ : ℝ) * ((k₀ : ℝ) - 1) * ((k₀ : ℝ) + ν) * macdonaldWeight ν t lam k₀) *
        ((macdonaldOrthoPoly ν t lam (n - 1)).eval (k₀ : ℝ) *
            (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k₀ : ℝ) - 2) -
          (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k₀ : ℝ) - 2) *
            (macdonaldOrthoPoly ν t lam (n - 1)).eval ((k₀ : ℝ) - 2)) =
      ((k₀ : ℝ) * ((k₀ : ℝ) - 1) * ((k₀ : ℝ) + ν) * macdonaldWeight ν t lam k₀) *
        (thm3ResiduePoly ν t lam n).eval (k₀ : ℝ) := by
    rw [hR_eval]; ring
  rw [hres_eq] at hzero
  exact hk₀_ne (mul_eq_zero.mp ((mul_eq_zero.mp hzero.symm).resolve_left hpref_ne)
    |>.resolve_left hk_wt_pos.ne')

/-- Hypothesis-free witness counterexample to the printed **Theorem 3** (`Eq. (2.43)`, `main.tex`
lines 530–537), instantiated at `ν = 0`, `t = 1`, `lam = 1 / 2`, `n = 3`. -/
theorem erratum_eq_2_43_counterexample :
    ∃ (ν t lam : ℝ) (n : ℕ) (x : ℝ),
      -1 < ν ∧ 0 < t ∧ 0 < lam ∧ lam < 1 ∧ 3 ≤ n ∧
      (∀ k : ℕ, x ≠ (k : ℝ) - 2) ∧
      (macdonaldOrthoPoly ν t lam n).eval (x + 2) ≠
        (macdonaldOrthoPoly ν t lam n).eval x +
        (2 * (n : ℝ) / macdonaldRecA ν t lam n) * (macdonaldOrthoPoly ν t lam (n - 1)).eval x -
        (1 / (t * lam ^ 2)) *
          (macdonaldLeadCoeff ν t lam (n - 3) / (macdonaldLeadCoeff ν t lam n) ^ 2) *
          deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t *
          (macdonaldOrthoPoly ν t lam (n - 3)).eval x +
        (1 / (t * lam ^ 2)) *
          (macdonaldLeadCoeff ν t lam (n - 2) / macdonaldLeadCoeff ν t lam n -
            ((ν + 2 * (n : ℝ) - 5) * macdonaldLeadCoeff ν t lam (n - 2) +
              macdonaldSubleadCoeff ν t lam (n - 2)) *
              (1 / macdonaldLeadCoeff ν t lam n ^ 2) *
              deriv (fun s ↦ macdonaldLeadCoeff ν s lam n) t -
            macdonaldLeadCoeff ν t lam (n - 2) *
              deriv (fun s ↦ macdonaldSubleadCoeff ν s lam (n + 1) /
                (macdonaldLeadCoeff ν s lam (n + 1) * macdonaldLeadCoeff ν s lam n)) t) *
          (macdonaldOrthoPoly ν t lam (n - 2)).eval x -
        (macdonaldRecA ν t lam (n - 1) / (t * lam ^ 2)) * ∑' k : ℕ,
          deriv (fun s ↦ (macdonaldOrthoPoly ν s lam n).eval (k : ℝ)) t *
            ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + ν) * macdonaldWeight ν t lam k /
              (x - (k : ℝ) + 2)) *
            ((macdonaldOrthoPoly ν t lam (n - 1)).eval (k : ℝ) *
                (macdonaldOrthoPoly ν t lam (n - 2)).eval ((k : ℝ) - 2) -
              (macdonaldOrthoPoly ν t lam (n - 2)).eval x *
                (macdonaldOrthoPoly ν t lam (n - 1)).eval ((k : ℝ) - 2)) := by
  obtain ⟨x, hx, hne⟩ := erratum_thm3_counterexample
    (ν := 0) (t := 1) (lam := 1 / 2) (n := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  exact ⟨0, 1, 1 / 2, 3, x, by norm_num, by norm_num, by norm_num, by norm_num, by decide, hx, hne⟩

end Papers.arxiv_2107_00943

end
