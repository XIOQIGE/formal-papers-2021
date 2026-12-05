module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Andrii Riazanov,
   "Linear Programming Bounds for Almost-Balanced Binary Codes", arXiv:2107.07672 (v1),
   https://arxiv.org/abs/2107.07672. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07672.Defs

/-!
# Exact Optimal LP Solution for Almost-Balanced Codes with Large Distance (Section 3)

This module formalizes Section 3 of Venkatesan Guruswami and Andrii Riazanov,
*"Linear Programming Bounds for Almost-Balanced Binary Codes"* (`arXiv:2107.07672v1`):

1. **Even-coordinate projection of dual LP solutions (`lem:bal_bound`, `cor:opt_even_coords`)**:
   - `evenCoords`: zeroes out all odd-indexed coordinates of a dual vector `θ : Fin (n + 1) → ℝ`.
   - `dualPoly_evenCoords`: polynomial symmetrization identity
     $\overline{\boldsymbol{\theta}}(x) =
     \frac{1}{2}(\boldsymbol{\theta}(x) + \boldsymbol{\theta}(n - x))$.
   - `isAlmostBalancedLPDualFeasible_evenCoords` (Lemma `lem:bal_bound`) and
     `eval_dualPoly_zero_evenCoords_le` (Corollary `cor:opt_even_coords`).
2. **Krawtchouk bounds at $x = d$ (`lem:recursive`, `lem:K3d`)**:
   - `abs_krawtchouk_succ_le_of_le` (Lemma `lem:recursive`): inductive step bound on $|K_{q+1}(d)|$.
   - `abs_krawtchouk_three_le` (Lemma `lem:K3d`):
     $|K_3(d)| \le \frac{|K_2(d)|}{\binom{n}{2}}\binom{n}{3}$
     for $\frac{n - \sqrt{n}}{2} + 1 \le d \le n / 2$.
3. **Optimal primal/dual pair and exact value $B_{LP}(n, d)$ (`lem:optimal`, `thm:B_bounds`)**:
   - `largeDistDualVec` ($\beta_0 = 1$, $\beta_2 = -1/K_2(d)$) and `largeDistPrimalVec`
     ($\alpha_d = \alpha_{n-d} = -\binom{n}{2}/(2 K_2(d))$, adjusted appropriately when $d = n/2$).
   - `isAlmostBalancedLPDualFeasible_largeDistDualVec`,
     `isAlmostBalancedLPPrimalFeasible_largeDistPrimalVec` (Lemma `lem:optimal`).
   - `almostBalancedLPBound_eq_grayRankin` (Theorem `thm:B_bounds`):
     $B_{LP}(n, d) = \frac{4d(n - d)}{n - (n - 2d)^2}$ for even $n, d$ with
     $\frac{n - \sqrt{n}}{2} + 1 \le d \le n / 2$.
   - `almostBalancedLPBound_witness_36_16`: non-vacuity witness $B_{LP}(36, 16) = 64$.

## Main declarations

- `evenCoords`, `dualPoly_evenCoords`, `isAlmostBalancedLPDualFeasible_evenCoords`,
  `eval_dualPoly_zero_evenCoords_le`, `eq_zero_of_odd_of_isOptimal_dual`
- `abs_krawtchouk_succ_le_of_le`, `abs_krawtchouk_three_le`
- `largeDistDualVec`, `largeDistPrimalVec`, `isAlmostBalancedLPDualFeasible_largeDistDualVec`,
  `isAlmostBalancedLPPrimalFeasible_largeDistPrimalVec`, `isOptimal_largeDistDualVec`,
  `almostBalancedLPBound_eq_grayRankin`, `maxAlmostBalancedCodeCard_le_grayRankin`,
  `almostBalancedLPBound_witness_36_16`

## Source correspondence

- `main.tex` (`arXiv:2107.07672v1`, Section 3, lines 334–649):
  - Lemma `\ref{lem:bal_bound}`: `isAlmostBalancedLPDualFeasible_evenCoords`
  - Corollary `\ref{cor:opt_even_coords}`: `eval_dualPoly_zero_evenCoords_le`,
    `eq_zero_of_odd_of_isOptimal_dual`
  - Lemma `\ref{lem:recursive}`: `abs_krawtchouk_succ_le_of_le`
  - Lemma `\ref{lem:K3d}`: `abs_krawtchouk_three_le`
  - Lemma `\ref{lem:optimal}`: `isAlmostBalancedLPDualFeasible_largeDistDualVec`,
    `isAlmostBalancedLPPrimalFeasible_largeDistPrimalVec`, `isOptimal_largeDistDualVec`
  - Theorem `\ref{thm:B_bounds}`: `almostBalancedLPBound_eq_grayRankin`

## Formalization Notes

- Theorem `\ref{thm:B_bounds}` omits the upper bound $d \le n/2$ in its statement (used in its
  proof); see `Papers/arxiv_2107_07672/Errata.lean` and `README.md#formalization-notes`.
- Lemma `\ref{lem:optimal}` defines $\alpha_d = \alpha_{n-d} = -\binom{n}{2}/(2K_2(d))$ without
  summing the two weights when $d = n/2$; `largeDistPrimalVec` uses the summed Kronecker-delta
  form $-\frac{\binom{n}{2}}{2K_2(d)}(\mathbf{1}_{k=d} + \mathbf{1}_{k=n-d})$ so $d = n/2$ is
  covered uniformly.
-/

@[expose] public section

namespace Papers.arxiv_2107_07672

open Finset Polynomial TauCeti

/-! ### 1. Even-Coordinate Projection of Dual LP Solutions (Lemma 1 & Corollary 1) -/

section EvenCoords

/-- Zero out all odd-indexed coordinates of `θ : Fin (n + 1) → ℝ`:
$\overline{\theta} = (\theta_0, 0, \theta_2, 0, \dots)$. -/
def evenCoords (n : ℕ) (θ : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun k ↦ if Even k.1 then θ k else 0

/-- Definitional expansion of `evenCoords`. -/
theorem evenCoords_def (n : ℕ) (θ : Fin (n + 1) → ℝ) :
    evenCoords n θ = fun k ↦ if Even k.1 then θ k else 0 :=
  rfl

/-- Polynomial symmetrization identity for `evenCoords`:
$\overline{\boldsymbol{\theta}}(x) =
\frac{\boldsymbol{\theta}(x) + \boldsymbol{\theta}(n - x)}{2}$. -/
theorem dualPoly_evenCoords (n : ℕ) (θ : Fin (n + 1) → ℝ) :
    dualPoly n (evenCoords n θ) =
      C (1 / 2 : ℝ) * (dualPoly n θ + (dualPoly n θ).comp (C (n : ℝ) - X)) := by
  refine eq_of_natDegree_le_of_eval_nat_eq (n := n) ?_ ?_ fun u hu ↦ ?_
  · rw [dualPoly_def]
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le n, fun k _ ↦ ?_⟩
    exact (natDegree_C_mul_le _ _).trans ((natDegree_krawtchoukPoly n k.1).le.trans (by omega))
  · have hdegθ : (dualPoly n θ).natDegree ≤ n := by
      rw [dualPoly_def]
      refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le n, fun k _ ↦ ?_⟩
      exact (natDegree_C_mul_le _ _).trans ((natDegree_krawtchoukPoly n k.1).le.trans (by omega))
    have hlin : (C (n : ℝ) - X).natDegree = 1 := by
      have : C (n : ℝ) - X = -X + C (n : ℝ) := by ring
      rw [this, natDegree_add_C, natDegree_neg, natDegree_X]
    refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le hdegθ ?_))
    rw [natDegree_comp, hlin, mul_one]
    exact hdegθ
  · have hun : u ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [eval_dualPoly_nat n (evenCoords n θ) hun, eval_mul, eval_C, eval_add, eval_comp,
      eval_sub, eval_C, eval_X, ← Nat.cast_sub hun, eval_dualPoly_nat n θ hun,
      eval_dualPoly_nat n θ (Nat.sub_le n u), mul_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hksub : (TauCeti.krawtchouk 2 n k.1 (n - u) : ℝ) =
        (-1 : ℝ) ^ k.1 * (TauCeti.krawtchouk 2 n k.1 u : ℝ) := by
      exact_mod_cast Krawtchouk.tauCeti_two_sub_right hun
    rw [hksub, evenCoords_def]
    dsimp only
    by_cases hev : Even k.1
    · simp only [hev, ↓reduceIte]
      rw [hev.neg_one_pow]
      ring
    · simp only [hev, ↓reduceIte]
      rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow]
      ring

/-- **Lemma 1 (`lem:bal_bound`)**: if `θ` is dual feasible for `(\mathcal{BD})`, then
`evenCoords n θ` is also dual feasible for `(\mathcal{BD})`. -/
theorem isAlmostBalancedLPDualFeasible_evenCoords {n d : ℕ} {θ : Fin (n + 1) → ℝ}
    (hθ : IsAlmostBalancedLPDualFeasible n d θ) :
    IsAlmostBalancedLPDualFeasible n d (evenCoords n θ) := by
  obtain ⟨hθ0, hθ_nn, hθ_le⟩ := isAlmostBalancedLPDualFeasible_iff.mp hθ
  refine ⟨?_, fun i ↦ ?_, fun u hdu hud ↦ ?_⟩
  · simp [evenCoords_def, hθ0]
  · simp only [evenCoords_def]
    split_ifs
    · exact hθ_nn i
    · exact le_rfl
  · have hu_le : u.1 ≤ n := Nat.le_of_lt_succ u.2
    rw [← eval_dualPoly_nat n (evenCoords n θ) hu_le, dualPoly_evenCoords,
      eval_mul, eval_C, eval_add, eval_comp, eval_sub, eval_C, eval_X,
      ← Nat.cast_sub hu_le, eval_dualPoly_nat n θ hu_le,
      eval_dualPoly_nat n θ (Nat.sub_le n u.1)]
    have h1 := hθ_le u hdu hud
    let u' : Fin (n + 1) := ⟨n - u.1, Nat.lt_succ_of_le (Nat.sub_le n u.1)⟩
    have h2 := hθ_le u' (by dsimp [u']; omega) (by dsimp [u']; omega)
    dsimp [u'] at h2
    linarith

/-- Objective-monotonicity step for Corollary 1 (`cor:opt_even_coords`): for any non-negative
dual vector `θ`, nullifying odd-indexed coordinates does not increase $\boldsymbol{\theta}(0)$. -/
theorem eval_dualPoly_zero_evenCoords_le {n : ℕ} {θ : Fin (n + 1) → ℝ}
    (hθ_nn : ∀ i : Fin (n + 1), 0 ≤ θ i) :
    (dualPoly n (evenCoords n θ)).eval 0 ≤ (dualPoly n θ).eval 0 := by
  rw [eval_dualPoly_zero, eval_dualPoly_zero]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [evenCoords_def]
  split_ifs
  · exact le_rfl
  · rw [zero_mul]
    exact mul_nonneg (hθ_nn k) (Nat.cast_nonneg _)

/-- **Corollary 1 (`cor:opt_even_coords`)**: any optimal solution `β` to the dual LP
`(\mathcal{BD})` has $\beta_i = 0$ for all odd indices `i`. -/
theorem eq_zero_of_odd_of_isOptimal_dual {n d : ℕ} {β : Fin (n + 1) → ℝ}
    (hβ : IsAlmostBalancedLPDualFeasible n d β)
    (hopt : ∀ θ : Fin (n + 1) → ℝ,
      IsAlmostBalancedLPDualFeasible n d θ → (dualPoly n β).eval 0 ≤ (dualPoly n θ).eval 0) :
    ∀ i : Fin (n + 1), Odd i.1 → β i = 0 := by
  have hβ_nn : ∀ i : Fin (n + 1), 0 ≤ β i := (isAlmostBalancedLPDualFeasible_iff.mp hβ).2.1
  have hev_feas : IsAlmostBalancedLPDualFeasible n d (evenCoords n β) :=
    isAlmostBalancedLPDualFeasible_evenCoords hβ
  have hβ_le : (dualPoly n β).eval 0 ≤ (dualPoly n (evenCoords n β)).eval 0 :=
    hopt (evenCoords n β) hev_feas
  have hev_eq : (dualPoly n (evenCoords n β)).eval 0 = (dualPoly n β).eval 0 :=
    le_antisymm (eval_dualPoly_zero_evenCoords_le hβ_nn) hβ_le
  have hdiff0 :
      ∑ k : Fin (n + 1), (β k - evenCoords n β k) * (n.choose k.1 : ℝ) = 0 := by
    rw [eval_dualPoly_zero, eval_dualPoly_zero] at hev_eq
    calc
      ∑ k : Fin (n + 1), (β k - evenCoords n β k) * (n.choose k.1 : ℝ)
        = (∑ k : Fin (n + 1), β k * (n.choose k.1 : ℝ)) -
            (∑ k : Fin (n + 1), evenCoords n β k * (n.choose k.1 : ℝ)) := by
            simp_rw [sub_mul, Finset.sum_sub_distrib]
      _ = 0 := sub_eq_zero.mpr hev_eq.symm
  have hterm_nn : ∀ k ∈ Finset.univ,
      0 ≤ (β k - evenCoords n β k) * (n.choose k.1 : ℝ) := by
    intro k _
    simp only [evenCoords_def]
    split_ifs
    · simp
    · rw [sub_zero]
      exact mul_nonneg (hβ_nn k) (Nat.cast_nonneg _)
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff0
  intro i hi_odd
  have hi := hterm_zero i (Finset.mem_univ i)
  have hnot_even : ¬ Even i.1 := Nat.not_even_iff_odd.mpr hi_odd
  simp only [evenCoords_def, hnot_even, ↓reduceIte, sub_zero, mul_eq_zero] at hi
  rcases hi with hβi | hch0
  · exact hβi
  · exfalso
    have hpos : (0 : ℝ) < (n.choose i.1 : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp i.2))
    linarith

end EvenCoords

/-! ### 2. Krawtchouk Bounds at $x = d$ (Lemmas 3 and 4) -/

section KrawtchoukAtDistance

/-- **Lemma 3 (`lem:recursive`)**: if $|K_{q-1}(d)| \le \delta \binom{n}{q-1}$ and
$|K_q(d)| \le \delta \binom{n}{q}$ with $\delta \ge 0$, $2d \le n$, and $1 \le q < n$, then
$|K_{q+1}(d)| \le \delta \binom{n}{q+1} \frac{n - 2d + q}{n - q}$. -/
theorem abs_krawtchouk_succ_le_of_le {n d q : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hdn : 2 * d ≤ n) (hq1 : 1 ≤ q) (hqn : q < n)
    (hprev : |(TauCeti.krawtchouk 2 n (q - 1) d : ℝ)| ≤ δ * (n.choose (q - 1) : ℝ))
    (hcurr : |(TauCeti.krawtchouk 2 n q d : ℝ)| ≤ δ * (n.choose q : ℝ)) :
    |(TauCeti.krawtchouk 2 n (q + 1) d : ℝ)| ≤
      δ * (n.choose (q + 1) : ℝ) * (((n : ℝ) - 2 * d + q) / ((n : ℝ) - q)) := by
  have hd_le : d ≤ n := by omega
  have hδ_nn : 0 ≤ δ := hδ
  have hrec : ((q : ℝ) + 1) * (TauCeti.krawtchouk 2 n (q + 1) d : ℝ) =
      ((n : ℝ) - 2 * d) * (TauCeti.krawtchouk 2 n q d : ℝ) -
        ((n : ℝ) - q + 1) * (TauCeti.krawtchouk 2 n (q - 1) d : ℝ) := by
    have hZ := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_three_term hd_le hq1)
    push_cast at hZ
    exact hZ
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hnq_pos : (0 : ℝ) < (n : ℝ) - q := by
    have : (q : ℝ) < n := by exact_mod_cast hqn
    linarith
  have hnd_nn : (0 : ℝ) ≤ (n : ℝ) - 2 * d := by
    have : 2 * (d : ℝ) ≤ n := by exact_mod_cast hdn
    linarith
  have hnq1_nn : (0 : ℝ) ≤ (n : ℝ) - q + 1 := by
    have : 0 ≤ δ := hδ_nn
    linarith
  have habs :
      ((q : ℝ) + 1) * |(TauCeti.krawtchouk 2 n (q + 1) d : ℝ)| ≤
        ((n : ℝ) - 2 * d) * |(TauCeti.krawtchouk 2 n q d : ℝ)| +
          ((n : ℝ) - q + 1) * |(TauCeti.krawtchouk 2 n (q - 1) d : ℝ)| := by
    calc
      ((q : ℝ) + 1) * |(TauCeti.krawtchouk 2 n (q + 1) d : ℝ)|
        = |((q : ℝ) + 1) * (TauCeti.krawtchouk 2 n (q + 1) d : ℝ)| := by
            rw [abs_mul, abs_of_pos hq1_pos]
      _ = |((n : ℝ) - 2 * d) * (TauCeti.krawtchouk 2 n q d : ℝ) -
            ((n : ℝ) - q + 1) * (TauCeti.krawtchouk 2 n (q - 1) d : ℝ)| := by rw [hrec]
      _ ≤ |((n : ℝ) - 2 * d) * (TauCeti.krawtchouk 2 n q d : ℝ)| +
            |((n : ℝ) - q + 1) * (TauCeti.krawtchouk 2 n (q - 1) d : ℝ)| := abs_sub _ _
      _ = ((n : ℝ) - 2 * d) * |(TauCeti.krawtchouk 2 n q d : ℝ)| +
            ((n : ℝ) - q + 1) * |(TauCeti.krawtchouk 2 n (q - 1) d : ℝ)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hnd_nn, abs_of_nonneg hnq1_nn]
  have hch_prev : ((n : ℝ) - q + 1) * (n.choose (q - 1) : ℝ) = (q : ℝ) * (n.choose q : ℝ) := by
    have hnat : n.choose (q - 1) * (n - (q - 1)) = n.choose (q - 1 + 1) * (q - 1 + 1) :=
      (Nat.choose_succ_right_eq n (q - 1)).symm
    have hq_eq : q - 1 + 1 = q := Nat.sub_add_cancel hq1
    rw [hq_eq] at hnat
    have hcast : (n.choose (q - 1) : ℝ) * ((n - (q - 1) : ℕ) : ℝ) =
        (n.choose q : ℝ) * (q : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega), Nat.cast_sub hq1, Nat.cast_one] at hcast
    linarith
  have hcast : (n.choose (q + 1) : ℝ) * ((q : ℝ) + 1) =
      (n.choose q : ℝ) * ((n : ℝ) - q) := by
    have hnat : n.choose (q + 1) * (q + 1) = n.choose q * (n - q) :=
      Nat.choose_succ_right_eq n q
    have h := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at h
    rw [Nat.cast_sub hqn.le] at h
    exact h
  have hstep :
      ((q : ℝ) + 1) * |(TauCeti.krawtchouk 2 n (q + 1) d : ℝ)| ≤
        δ * (((n : ℝ) - 2 * d + q) * (n.choose q : ℝ)) := by
    calc
      ((q : ℝ) + 1) * |(TauCeti.krawtchouk 2 n (q + 1) d : ℝ)|
        ≤ ((n : ℝ) - 2 * d) * |(TauCeti.krawtchouk 2 n q d : ℝ)| +
            ((n : ℝ) - q + 1) * |(TauCeti.krawtchouk 2 n (q - 1) d : ℝ)| := habs
      _ ≤ ((n : ℝ) - 2 * d) * (δ * (n.choose q : ℝ)) +
            ((n : ℝ) - q + 1) * (δ * (n.choose (q - 1) : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hcurr hnd_nn)
              (mul_le_mul_of_nonneg_left hprev hnq1_nn)
      _ = δ * (((n : ℝ) - 2 * d) * (n.choose q : ℝ) +
            ((n : ℝ) - q + 1) * (n.choose (q - 1) : ℝ)) := by ring
      _ = δ * (((n : ℝ) - 2 * d + q) * (n.choose q : ℝ)) := by rw [hch_prev]; ring
  calc
    |(TauCeti.krawtchouk 2 n (q + 1) d : ℝ)|
      ≤ δ * (((n : ℝ) - 2 * d + q) * (n.choose q : ℝ)) / ((q : ℝ) + 1) :=
          (le_div_iff₀' hq1_pos).mpr hstep
    _ = (δ * ((n : ℝ) - 2 * d + q) * ((n.choose q : ℝ) * ((n : ℝ) - q))) /
          (((q : ℝ) + 1) * ((n : ℝ) - q)) := by
          rw [← mul_div_mul_right _ _ hnq_pos.ne']
          ring
    _ = (δ * ((n : ℝ) - 2 * d + q) * ((n.choose (q + 1) : ℝ) * ((q : ℝ) + 1))) /
          (((q : ℝ) + 1) * ((n : ℝ) - q)) := by rw [hcast]
    _ = δ * (n.choose (q + 1) : ℝ) * (((n : ℝ) - 2 * d + q) / ((n : ℝ) - q)) := by
          field_simp [hq1_pos.ne', hnq_pos.ne']

/-- Closed-form quadratic expression for `TauCeti.krawtchouk 2 n 2 x` when `x ≤ n`:
$K_2(x) = 2x^2 - 2nx + \binom{n}{2} = -\frac{1}{2}(n - (n - 2x)^2)$. -/
theorem krawtchouk_two_two_real {n x : ℕ} (hx : x ≤ n) :
    (TauCeti.krawtchouk 2 n 2 x : ℝ) =
      2 * (x : ℝ) ^ 2 - 2 * (n : ℝ) * (x : ℝ) + (n.choose 2 : ℝ) := by
  rw [← eval_krawtchoukPoly_nat n 2 hx, krawtchoukPoly_two]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]

/-- Equivalent factored form $K_2(x) = -\frac{1}{2}(n - (n - 2x)^2)$ for `x ≤ n`. -/
theorem krawtchouk_two_two_eq_neg_half {n x : ℕ} (hx : x ≤ n) :
    (TauCeti.krawtchouk 2 n 2 x : ℝ) =
      -(1 / 2 : ℝ) * ((n : ℝ) - ((n : ℝ) - 2 * x) ^ 2) := by
  have hn2 : (n.choose 2 : ℝ) = (1 / 2 : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) := by
    have h2 := congrArg (Int.cast (R := ℝ)) (TauCeti.two_mul_krawtchouk_two_two (n := n) (j := 0)
      (Nat.zero_le n))
    rw [Krawtchouk.tauCeti_two_eval_zero] at h2
    push_cast at h2
    linarith
  rw [krawtchouk_two_two_real hx, hn2]
  ring

/-- Basic inequalities on `n` and `d` in the large-distance regime
$\frac{n - \sqrt{n}}{2} + 1 \le d \le n / 2$: namely `4 ≤ n`, `2 ≤ √n`, `2 ≤ d`,
`n - 2d ≤ √n - 2`, and `K_2(d) ≤ -√n < 0`. -/
lemma large_dist_regime_bounds {n d : ℕ}
    (hd_lo : ((n : ℝ) - Real.sqrt n) / 2 + 1 ≤ d) (hd_hi : 2 * d ≤ n) :
    4 ≤ n ∧ 2 ≤ Real.sqrt n ∧ 2 ≤ d ∧
      (n : ℝ) - 2 * d ≤ Real.sqrt n - 2 ∧
      (TauCeti.krawtchouk 2 n 2 d : ℝ) ≤ -Real.sqrt n := by
  have hdnR : 2 * (d : ℝ) ≤ n := by exact_mod_cast hd_hi
  have hsqrt_ge2 : 2 ≤ Real.sqrt n := by linarith
  have hn_ge4 : 4 ≤ n := by
    have hsq : (2 : ℝ) ^ 2 ≤ (Real.sqrt n) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hsqrt_ge2 2
    rw [Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
    exact_mod_cast hsq
  have hd_ge2 : 2 ≤ d := by
    have hn_ge : (4 : ℝ) ≤ n := by exact_mod_cast hn_ge4
    have hsqrt_le : Real.sqrt n ≤ (n : ℝ) / 2 := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]
    have : (2 : ℝ) ≤ d := by linarith
    exact_mod_cast this
  have hnd_le : (n : ℝ) - 2 * d ≤ Real.sqrt n - 2 := by linarith
  have hnd_nn : 0 ≤ (n : ℝ) - 2 * d := by linarith
  have hK2 : (TauCeti.krawtchouk 2 n 2 d : ℝ) ≤ -Real.sqrt n := by
    rw [krawtchouk_two_two_eq_neg_half (by omega : d ≤ n)]
    have hsq1 : ((n : ℝ) - 2 * d) ^ 2 ≤ (Real.sqrt n - 2) ^ 2 :=
      pow_le_pow_left₀ hnd_nn hnd_le 2
    have hsq2 : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    nlinarith
  exact ⟨hn_ge4, hsqrt_ge2, hd_ge2, hnd_le, hK2⟩

/-- **Lemma 4 (`lem:K3d`)**: for $\frac{n - \sqrt{n}}{2} + 1 \le d \le n / 2$,
$|K_3(d)| \le \frac{|K_2(d)|}{\binom{n}{2}} \binom{n}{3} = \frac{|K_2(d)| \cdot (n - 2)}{3}$. -/
theorem abs_krawtchouk_three_le {n d : ℕ}
    (hd_lo : ((n : ℝ) - Real.sqrt n) / 2 + 1 ≤ d) (hd_hi : 2 * d ≤ n) :
    |(TauCeti.krawtchouk 2 n 3 d : ℝ)| ≤
      |(TauCeti.krawtchouk 2 n 2 d : ℝ)| / (n.choose 2 : ℝ) * (n.choose 3 : ℝ) ∧
      |(TauCeti.krawtchouk 2 n 2 d : ℝ)| / (n.choose 2 : ℝ) * (n.choose 3 : ℝ) =
        |(TauCeti.krawtchouk 2 n 2 d : ℝ)| * ((n : ℝ) - 2) / 3 := by
  obtain ⟨hn_ge4, hsqrt_ge2, hd_ge2, hnd_le, hK2_le⟩ := large_dist_regime_bounds hd_lo hd_hi
  have hK2_neg : (TauCeti.krawtchouk 2 n 2 d : ℝ) < 0 := by linarith
  have habs_K2 : |(TauCeti.krawtchouk 2 n 2 d : ℝ)| = -(TauCeti.krawtchouk 2 n 2 d : ℝ) :=
    abs_of_neg hK2_neg
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn_ge4
    linarith
  have hch_ratio : (n.choose 3 : ℝ) / (n.choose 2 : ℝ) = ((n : ℝ) - 2) / 3 := by
    have hnat : n.choose 3 * 3 = n.choose 2 * (n - 2) := Nat.choose_succ_right_eq n 2
    have hcast : (n.choose 3 : ℝ) * (3 : ℝ) = (n.choose 2 : ℝ) * ((n - 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at hcast
    have hn2_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
    field_simp [hn2_pos.ne']
    linarith
  have hsecond : |(TauCeti.krawtchouk 2 n 2 d : ℝ)| / (n.choose 2 : ℝ) * (n.choose 3 : ℝ) =
      |(TauCeti.krawtchouk 2 n 2 d : ℝ)| * ((n : ℝ) - 2) / 3 := by
    calc
      |(TauCeti.krawtchouk 2 n 2 d : ℝ)| / (n.choose 2 : ℝ) * (n.choose 3 : ℝ)
        = |(TauCeti.krawtchouk 2 n 2 d : ℝ)| * ((n.choose 3 : ℝ) / (n.choose 2 : ℝ)) := by ring
      _ = |(TauCeti.krawtchouk 2 n 2 d : ℝ)| * (((n : ℝ) - 2) / 3) := by rw [hch_ratio]
      _ = |(TauCeti.krawtchouk 2 n 2 d : ℝ)| * ((n : ℝ) - 2) / 3 := by ring
  refine ⟨?_, hsecond⟩
  rw [hsecond, habs_K2]
  have hd_le : d ≤ n := by omega
  have hrec3 : (3 : ℝ) * (TauCeti.krawtchouk 2 n 3 d : ℝ) =
      ((n : ℝ) - 2 * d) * (TauCeti.krawtchouk 2 n 2 d : ℝ) -
        ((n : ℝ) - 1) * (TauCeti.krawtchouk 2 n 1 d : ℝ) := by
    have hZ := congrArg (Int.cast (R := ℝ))
      (Krawtchouk.tauCeti_two_three_term (j := 2) hd_le (by omega : 1 ≤ 2))
    push_cast at hZ
    linarith
  have hK1 : (TauCeti.krawtchouk 2 n 1 d : ℝ) = (n : ℝ) - 2 * d := by
    have hZ := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_one hd_le)
    push_cast at hZ
    exact hZ
  have hnd_nn : 0 ≤ (n : ℝ) - 2 * d := by
    have : 2 * (d : ℝ) ≤ n := by exact_mod_cast hd_hi
    linarith
  have hK3_nonpos : (3 : ℝ) * (TauCeti.krawtchouk 2 n 3 d : ℝ) ≤ 0 := by
    rw [hrec3, hK1]
    nlinarith
  have habs_K3 : (3 : ℝ) * |(TauCeti.krawtchouk 2 n 3 d : ℝ)| =
      -((n : ℝ) - 2 * d) * (TauCeti.krawtchouk 2 n 2 d : ℝ) +
        ((n : ℝ) - 1) * ((n : ℝ) - 2 * d) := by
    have h3 : |(3 : ℝ) * (TauCeti.krawtchouk 2 n 3 d : ℝ)| =
        (3 : ℝ) * |(TauCeti.krawtchouk 2 n 3 d : ℝ)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    rw [← h3, abs_of_nonpos hK3_nonpos, hrec3, hK1]
    ring
  have hkey : ((n : ℝ) - 2 * d) * ((n : ℝ) - 1) ≤
      -2 * ((d : ℝ) - 1) * (TauCeti.krawtchouk 2 n 2 d : ℝ) := by
    have hsq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have h1 : (n : ℝ) - Real.sqrt n ≤ 2 * ((d : ℝ) - 1) := by linarith
    have h2 : Real.sqrt n ≤ -(TauCeti.krawtchouk 2 n 2 d : ℝ) := by linarith
    have h3 : ((n : ℝ) - Real.sqrt n) * Real.sqrt n ≤
        (2 * ((d : ℝ) - 1)) * (-(TauCeti.krawtchouk 2 n 2 d : ℝ)) := by
      have hd_ge2R : (2 : ℝ) ≤ d := by exact_mod_cast hd_ge2
      exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by linarith)
    have h4 : ((n : ℝ) - 2 * d) * ((n : ℝ) - 1) ≤ (Real.sqrt n - 2) * ((n : ℝ) - 1) := by
      nlinarith
    have hn_ge : (4 : ℝ) ≤ n := by exact_mod_cast hn_ge4
    nlinarith
  linarith

end KrawtchoukAtDistance

/-! ### 3. Optimal Primal/Dual Pair and Exact Value $B_{LP}(n, d)$ (Lemma 2 & Theorem 1) -/

section OptimalLargeDistance

/-- Optimal dual vector $\beta \in \mathbb{R}^{n+1}$ for `(\mathcal{BD})` when
$\frac{n - \sqrt{n}}{2} + 1 \le d \le n / 2$ with $n, d$ even:
$\beta_0 = 1$, $\beta_2 = -1 / K_2(d)$, and $\beta_i = 0$ otherwise. -/
noncomputable def largeDistDualVec (n d : ℕ) : Fin (n + 1) → ℝ :=
  fun i ↦
    if i.1 = 0 then 1
    else if i.1 = 2 then -((TauCeti.krawtchouk 2 n 2 d : ℝ)⁻¹)
    else 0

/-- Optimal primal vector $\alpha \in \mathbb{R}^{n+1}$ for `(\mathcal{BP})` when
$\frac{n - \sqrt{n}}{2} + 1 \le d \le n / 2$ with $n, d$ even:
$\alpha_0 = 1$ and $\alpha_k = -\frac{\binom{n}{2}}{2 K_2(d)}(\mathbf{1}_{k=d}+\mathbf{1}_{k=n-d})$
for $k \ge 1$. -/
noncomputable def largeDistPrimalVec (n d : ℕ) : Fin (n + 1) → ℝ :=
  fun k ↦
    if k.1 = 0 then 1
    else -((n.choose 2 : ℝ) / (2 * (TauCeti.krawtchouk 2 n 2 d : ℝ))) *
      ((if k.1 = d then 1 else 0) + (if k.1 = n - d then 1 else 0))

/-- Dual polynomial of `largeDistDualVec n d` evaluates at `u ≤ n` to
$1 - K_2(u) / K_2(d)$ whenever `2 ≤ n`. -/
theorem eval_dualPoly_largeDistDualVec {n d u : ℕ} (hn : 2 ≤ n) (hu : u ≤ n) :
    (dualPoly n (largeDistDualVec n d)).eval (u : ℝ) =
      1 - (TauCeti.krawtchouk 2 n 2 u : ℝ) / (TauCeti.krawtchouk 2 n 2 d : ℝ) := by
  rw [eval_dualPoly_nat n (largeDistDualVec n d) hu]
  let i0 : Fin (n + 1) := ⟨0, by omega⟩
  let i2 : Fin (n + 1) := ⟨2, by omega⟩
  have hi02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi02.symm, Finset.mem_univ i2⟩)]
  have hrest :
      ∑ k ∈ (Finset.univ.erase i0).erase i2,
        largeDistDualVec n d k * (TauCeti.krawtchouk 2 n k.1 u : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk2 : k ≠ i2 := (Finset.mem_erase.mp hk).1
    have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkv0 : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
    have hkv2 : k.1 ≠ 2 := fun h ↦ hk2 (Fin.ext h)
    simp [largeDistDualVec, hkv0, hkv2]
  rw [hrest, add_zero]
  simp [largeDistDualVec, i0, i2, krawtchouk_zero, div_eq_mul_inv]
  ring

/-- Dual feasibility of `largeDistDualVec n d` for $\frac{n - \sqrt{n}}{2} + 1 \le d \le n / 2$. -/
theorem isAlmostBalancedLPDualFeasible_largeDistDualVec {n d : ℕ}
    (hd_lo : ((n : ℝ) - Real.sqrt n) / 2 + 1 ≤ d) (hd_hi : 2 * d ≤ n) :
    IsAlmostBalancedLPDualFeasible n d (largeDistDualVec n d) := by
  obtain ⟨hn_ge4, _, _, _, hK2_le⟩ := large_dist_regime_bounds hd_lo hd_hi
  have hK2_neg : (TauCeti.krawtchouk 2 n 2 d : ℝ) < 0 := by linarith
  refine ⟨by simp [largeDistDualVec], fun i ↦ ?_, fun u hdu hud ↦ ?_⟩
  · simp only [largeDistDualVec]
    split_ifs
    · norm_num
    · exact neg_nonneg.mpr (inv_nonpos.mpr hK2_neg.le)
    · exact le_rfl
  · have hu_le : u.1 ≤ n := Nat.lt_succ_iff.mp u.2
    rw [← eval_dualPoly_nat n (largeDistDualVec n d) hu_le,
      eval_dualPoly_largeDistDualVec (by omega : 2 ≤ n) hu_le,
      sub_nonpos, ← neg_div_neg_eq, one_le_div (neg_pos.mpr hK2_neg), neg_le_neg_iff]
    rw [krawtchouk_two_two_real hu_le, krawtchouk_two_two_real (by omega : d ≤ n)]
    have hduR : (d : ℝ) ≤ u.1 := by exact_mod_cast hdu
    have hudR : (u.1 : ℝ) ≤ (n : ℝ) - d := by
      have : u.1 + d ≤ n := by omega
      have hcast : (u.1 : ℝ) + (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    nlinarith

private lemma prod_le_one_of_nonneg_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha' := hf a (Finset.mem_insert_self a s)
    have hs' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (mul_le_mul_of_nonneg_left hs' ha'.1).trans (by simpa using ha'.2)

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hfg : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha' := hfg a (Finset.mem_insert_self a s)
    have hs' := ih fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    have hf_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ (hfg i (Finset.mem_insert_of_mem hi)).1
    exact mul_le_mul ha'.2 hs' hf_nn (ha'.1.trans ha'.2)

/-- First-phase product factor $\eta_t = \prod_{i=2}^t \frac{n - 2d + 2i}{n - 2i}$. -/
private noncomputable def firstPhaseProd (n d t : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 2 t, (((n : ℝ) - 2 * d + 2 * i) / ((n : ℝ) - 2 * i))

private lemma firstPhaseProd_one (n d : ℕ) : firstPhaseProd n d 1 = 1 := by
  simp [firstPhaseProd]

private lemma firstPhaseProd_succ {n d t : ℕ} (ht : 1 ≤ t) :
    firstPhaseProd n d (t + 1) =
      firstPhaseProd n d t * (((n : ℝ) - 2 * d + 2 * ((t : ℝ) + 1)) /
        ((n : ℝ) - 2 * ((t : ℝ) + 1))) := by
  rw [firstPhaseProd, firstPhaseProd, Finset.prod_Icc_succ_top (by omega : 2 ≤ t + 1)]
  push_cast
  rfl

private lemma firstPhaseProd_nonneg_and_le_one {n d t : ℕ} (hdn : 2 * d ≤ n) (ht : 2 * t ≤ d) :
    0 ≤ firstPhaseProd n d t ∧ firstPhaseProd n d t ≤ 1 := by
  rw [firstPhaseProd]
  have hterm : ∀ i ∈ Finset.Icc 2 t,
      0 ≤ ((n : ℝ) - 2 * d + 2 * i) / ((n : ℝ) - 2 * i) ∧
        ((n : ℝ) - 2 * d + 2 * i) / ((n : ℝ) - 2 * i) ≤ 1 := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi_ge, hi_le⟩
    have h1 : 2 * (d : ℝ) ≤ n := by exact_mod_cast hdn
    have h2 : 2 * (i : ℝ) < n := by exact_mod_cast (by omega : 2 * i < n)
    have h3 : 2 * (i : ℝ) ≤ d := by exact_mod_cast (by omega : 2 * i ≤ d)
    refine ⟨div_nonneg (by linarith [show (0 : ℝ) ≤ i by positivity]) (by linarith), ?_⟩
    rw [div_le_one (by linarith)]
    linarith
  exact ⟨Finset.prod_nonneg fun i hi ↦ (hterm i hi).1, prod_le_one_of_nonneg_le_one _ _ hterm⟩

private lemma firstPhaseProd_antitone {n d t : ℕ} (hdn : 2 * d ≤ n) (ht : 2 * (t + 1) ≤ d) :
    firstPhaseProd n d (t + 1) ≤ firstPhaseProd n d t := by
  by_cases ht0 : t = 0
  · subst ht0
    simp [firstPhaseProd]
  · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
    rw [firstPhaseProd_succ ht1]
    have ⟨hnn, _⟩ := firstPhaseProd_nonneg_and_le_one hdn (by omega : 2 * t ≤ d)
    have hfac_le :
        ((n : ℝ) - 2 * d + 2 * ((t : ℝ) + 1)) / ((n : ℝ) - 2 * ((t : ℝ) + 1)) ≤ 1 := by
      have h2 : 2 * ((t : ℝ) + 1) < n := by exact_mod_cast (by omega : 2 * (t + 1) < n)
      have h3 : 2 * ((t : ℝ) + 1) ≤ d := by exact_mod_cast ht
      rw [div_le_one (by linarith)]
      linarith
    exact mul_le_of_le_one_right hnn hfac_le

/-- First inductive bound (`eq:induction` in Lemma `lem:optimal`): for `1 ≤ t ≤ d / 2`,
$|K_{2t}(d)| \le C \binom{n}{2t} \eta_t$ and $|K_{2t+1}(d)| \le C \binom{n}{2t+1} \eta_t$. -/
private lemma krawtchouk_first_phase_bound {n d : ℕ}
    (hd_lo : ((n : ℝ) - Real.sqrt n) / 2 + 1 ≤ d) (hd_hi : 2 * d ≤ n) :
    let C0 : ℝ := |(TauCeti.krawtchouk 2 n 2 d : ℝ)| / (n.choose 2 : ℝ)
    ∀ t : ℕ, 1 ≤ t → 2 * t ≤ d →
      |(TauCeti.krawtchouk 2 n (2 * t) d : ℝ)| ≤
          C0 * (n.choose (2 * t) : ℝ) * firstPhaseProd n d t ∧
        |(TauCeti.krawtchouk 2 n (2 * t + 1) d : ℝ)| ≤
          C0 * (n.choose (2 * t + 1) : ℝ) * firstPhaseProd n d t := by
  intro C0 t ht1 htd
  obtain ⟨hn_ge4, _, _, _, _⟩ := large_dist_regime_bounds hd_lo hd_hi
  have hC0_nn : 0 ≤ C0 := by dsimp [C0]; positivity
  induction t, ht1 using Nat.le_induction with
  | base =>
    rw [firstPhaseProd_one, mul_one, mul_one]
    have hn2_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
    refine ⟨?_, ?_⟩
    · dsimp [C0]
      rw [div_mul_cancel₀ _ hn2_pos.ne']
    · simpa only [show (3 : ℕ) = 2 + 1 from rfl, C0, mul_one] using
        (abs_krawtchouk_three_le hd_lo hd_hi).1
  | succ k hk ih =>
    obtain ⟨ih_even, ih_odd⟩ := ih (by omega : 2 * k ≤ d)
    have ⟨hη_nn, _⟩ := firstPhaseProd_nonneg_and_le_one hd_hi (by omega : 2 * k ≤ d)
    have hrec1 := abs_krawtchouk_succ_le_of_le (n := n) (d := d) (q := 2 * k + 1)
      (δ := C0 * firstPhaseProd n d k) (mul_nonneg hC0_nn hη_nn) hd_hi (by omega)
      (by omega : 2 * k + 1 < n)
      (by simpa [Nat.add_sub_cancel, mul_right_comm] using ih_even)
      (by simpa [mul_right_comm] using ih_odd)
    have h2k_eq : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    have hfac_mono :
        ((n : ℝ) - 2 * d + ((2 * k + 1 : ℕ) : ℝ)) / ((n : ℝ) - ((2 * k + 1 : ℕ) : ℝ)) ≤
          ((n : ℝ) - 2 * d + 2 * ((k : ℝ) + 1)) / ((n : ℝ) - 2 * ((k : ℝ) + 1)) := by
      push_cast
      have hden1 : (0 : ℝ) < (n : ℝ) - (2 * (k : ℝ) + 1) := by
        have : 2 * (k + 1) < n := by omega
        have : 2 * ((k : ℝ) + 1) < n := by exact_mod_cast this
        linarith
      have hden2 : (0 : ℝ) < (n : ℝ) - 2 * ((k : ℝ) + 1) := by
        have : 2 * (k + 1) < n := by omega
        have : 2 * ((k : ℝ) + 1) < n := by exact_mod_cast this
        linarith
      rw [div_le_div_iff₀ hden1 hden2]
      have h1 : 2 * (d : ℝ) ≤ n := by exact_mod_cast hd_hi
      nlinarith
    have hbound_even :
        |(TauCeti.krawtchouk 2 n (2 * (k + 1)) d : ℝ)| ≤
          C0 * (n.choose (2 * (k + 1)) : ℝ) * firstPhaseProd n d (k + 1) := by
      rw [h2k_eq, firstPhaseProd_succ hk]
      have hch_nn : (0 : ℝ) ≤ C0 * firstPhaseProd n d k * (n.choose (2 * k + 1 + 1) : ℝ) :=
        mul_nonneg (mul_nonneg hC0_nn hη_nn) (Nat.cast_nonneg _)
      calc
        |(TauCeti.krawtchouk 2 n (2 * k + 1 + 1) d : ℝ)|
          ≤ C0 * firstPhaseProd n d k * (n.choose (2 * k + 1 + 1) : ℝ) *
              (((n : ℝ) - 2 * d + ((2 * k + 1 : ℕ) : ℝ)) /
                ((n : ℝ) - ((2 * k + 1 : ℕ) : ℝ))) := hrec1
        _ ≤ C0 * firstPhaseProd n d k * (n.choose (2 * k + 1 + 1) : ℝ) *
              (((n : ℝ) - 2 * d + 2 * ((k : ℝ) + 1)) /
                ((n : ℝ) - 2 * ((k : ℝ) + 1))) := mul_le_mul_of_nonneg_left hfac_mono hch_nn
        _ = C0 * (n.choose (2 * k + 1 + 1) : ℝ) *
              (firstPhaseProd n d k *
                (((n : ℝ) - 2 * d + 2 * ((k : ℝ) + 1)) /
                  ((n : ℝ) - 2 * ((k : ℝ) + 1)))) := by ring
    have hbound_even' :
        |(TauCeti.krawtchouk 2 n (2 * (k + 1)) d : ℝ)| ≤
          C0 * (n.choose (2 * (k + 1)) : ℝ) * firstPhaseProd n d k :=
      hbound_even.trans (mul_le_mul_of_nonneg_left
        (firstPhaseProd_antitone hd_hi htd) (mul_nonneg hC0_nn (Nat.cast_nonneg _)))
    have hrec2 := abs_krawtchouk_succ_le_of_le (n := n) (d := d) (q := 2 * (k + 1))
      (δ := C0 * firstPhaseProd n d k) (mul_nonneg hC0_nn hη_nn) hd_hi (by omega)
      (by omega : 2 * (k + 1) < n)
      (by simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, mul_right_comm] using ih_odd)
      (by simpa [mul_right_comm] using hbound_even')
    refine ⟨hbound_even, ?_⟩
    rw [firstPhaseProd_succ hk]
    calc
      |(TauCeti.krawtchouk 2 n (2 * (k + 1) + 1) d : ℝ)|
        ≤ C0 * firstPhaseProd n d k * (n.choose (2 * (k + 1) + 1) : ℝ) *
            (((n : ℝ) - 2 * d + ((2 * (k + 1) : ℕ) : ℝ)) /
              ((n : ℝ) - ((2 * (k + 1) : ℕ) : ℝ))) := hrec2
      _ = C0 * (n.choose (2 * (k + 1) + 1) : ℝ) *
            (firstPhaseProd n d k *
              (((n : ℝ) - 2 * d + 2 * ((k : ℝ) + 1)) /
                ((n : ℝ) - 2 * ((k : ℝ) + 1)))) := by push_cast; ring

private lemma firstPhaseProd_antitone_of_le {n d a b : ℕ} (hdn : 2 * d ≤ n) (hab : a ≤ b)
    (hb : 2 * b ≤ d) :
    firstPhaseProd n d b ≤ firstPhaseProd n d a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hak ih =>
    exact (firstPhaseProd_antitone hdn hb).trans (ih (by omega))

/-- Second-phase product factor $\mu_s = \prod_{k = d + 1}^{s - 1} \frac{n - 2d + k}{n - k}$. -/
private noncomputable def secondPhaseProd (n d s : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc (d + 1) (s - 1), (((n : ℝ) - 2 * d + k) / ((n : ℝ) - k))

private lemma secondPhaseProd_nonneg {n d s : ℕ} (hdn : 2 * d ≤ n) (hs : 2 * s ≤ n) :
    0 ≤ secondPhaseProd n d s := by
  rw [secondPhaseProd]
  refine Finset.prod_nonneg fun k hk ↦ ?_
  rcases Finset.mem_Icc.mp hk with ⟨hk_ge, hk_le⟩
  have h1 : 2 * (d : ℝ) ≤ n := by exact_mod_cast hdn
  have h2 : (k : ℝ) < n := by exact_mod_cast (by omega : k < n)
  exact div_nonneg (by linarith [show (0 : ℝ) ≤ k by positivity]) (by linarith)

private lemma secondPhaseProd_mono {n d s : ℕ} (hdn : 2 * d ≤ n) (hds : d + 1 ≤ s)
    (hs : 2 * (s + 1) ≤ n) :
    secondPhaseProd n d s ≤ secondPhaseProd n d (s + 1) := by
  rw [secondPhaseProd, secondPhaseProd, show s + 1 - 1 = s by omega,
    show s = (s - 1) + 1 by omega, Finset.prod_Icc_succ_top (by omega : d + 1 ≤ s - 1 + 1)]
  have hnn : 0 ≤ ∏ k ∈ Finset.Icc (d + 1) (s - 1), (((n : ℝ) - 2 * d + k) / ((n : ℝ) - k)) :=
    secondPhaseProd_nonneg hdn (by omega : 2 * s ≤ n)
  have hfac :
      1 ≤ ((n : ℝ) - 2 * d + ((s - 1 + 1 : ℕ) : ℝ)) /
        ((n : ℝ) - ((s - 1 + 1 : ℕ) : ℝ)) := by
    have hden : (0 : ℝ) < (n : ℝ) - ((s - 1 + 1 : ℕ) : ℝ) := by
      have : ((s - 1 + 1 : ℕ) : ℝ) < n := by exact_mod_cast (by omega : s - 1 + 1 < n)
      linarith
    rw [le_div_iff₀ hden, one_mul]
    have hdsR : (d : ℝ) ≤ ((s - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ s - 1 + 1)
    linarith
  exact le_mul_of_one_le_right hnn hfac

private lemma secondPhaseProd_mono_of_le {n d a b : ℕ} (hdn : 2 * d ≤ n) (hda : d + 1 ≤ a)
    (hab : a ≤ b) (hb : 2 * b ≤ n) :
    secondPhaseProd n d a ≤ secondPhaseProd n d b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hak ih =>
    exact (ih (by omega)).trans (secondPhaseProd_mono hdn (by omega) hb)

/-- Second inductive bound (`eq:hypothesis` in Lemma `lem:optimal`): for even $d$ and
$d \le s \le n / 2$, $|K_s(d)| \le C \cdot \eta_{d/2} \cdot \binom{n}{s} \cdot \mu_s$. -/
private lemma krawtchouk_second_phase_bound {n d : ℕ} (hd_even : Even d)
    (hd_lo : ((n : ℝ) - Real.sqrt n) / 2 + 1 ≤ d) (hd_hi : 2 * d ≤ n) :
    let C0 : ℝ := |(TauCeti.krawtchouk 2 n 2 d : ℝ)| / (n.choose 2 : ℝ)
    let Φ : ℝ := firstPhaseProd n d (d / 2)
    ∀ s : ℕ, d ≤ s → 2 * s ≤ n →
      |(TauCeti.krawtchouk 2 n s d : ℝ)| ≤
        C0 * Φ * (n.choose s : ℝ) * secondPhaseProd n d s := by
  intro C0 Φ s hds hsn
  obtain ⟨_, _, hd_ge2, _, _⟩ := large_dist_regime_bounds hd_lo hd_hi
  obtain ⟨m, rfl⟩ := hd_even
  have hm1 : 1 ≤ m := by omega
  have h2m_div : (m + m) / 2 = m := by omega
  obtain ⟨hbase0, hbase1⟩ := krawtchouk_first_phase_bound hd_lo hd_hi m hm1 (by omega)
  have hC0_nn : 0 ≤ C0 := by dsimp [C0]; positivity
  have ⟨hΦ_nn, _⟩ := firstPhaseProd_nonneg_and_le_one hd_hi (by omega : 2 * m ≤ m + m)
  dsimp [Φ]
  rw [h2m_div]
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases hs0 : s = m + m
    · subst hs0
      have hμ : secondPhaseProd n (m + m) (m + m) = 1 := by
        simp [secondPhaseProd]
      rw [hμ, mul_one]
      calc
        |(TauCeti.krawtchouk 2 n (m + m) (m + m) : ℝ)|
          = |(TauCeti.krawtchouk 2 n (2 * m) (m + m) : ℝ)| := by ring_nf
        _ ≤ C0 * (n.choose (2 * m) : ℝ) * firstPhaseProd n (m + m) m := hbase0
        _ = C0 * firstPhaseProd n (m + m) m * (n.choose (m + m) : ℝ) := by ring_nf
    · by_cases hs1 : s = m + m + 1
      · subst hs1
        have hμ : secondPhaseProd n (m + m) (m + m + 1) = 1 := by
          simp [secondPhaseProd]
        rw [hμ, mul_one]
        calc
          |(TauCeti.krawtchouk 2 n (m + m + 1) (m + m) : ℝ)|
            = |(TauCeti.krawtchouk 2 n (2 * m + 1) (m + m) : ℝ)| := by ring_nf
          _ ≤ C0 * (n.choose (2 * m + 1) : ℝ) * firstPhaseProd n (m + m) m := hbase1
          _ = C0 * firstPhaseProd n (m + m) m * (n.choose (m + m + 1) : ℝ) := by ring_nf
      · have hs_ge : m + m + 2 ≤ s := by omega
        have hih_prev := ih (s - 2) (by omega) (by omega) (by omega)
        have hih_curr := ih (s - 1) (by omega) (by omega) (by omega)
        have hμ_mono : secondPhaseProd n (m + m) (s - 2) ≤ secondPhaseProd n (m + m) (s - 1) := by
          by_cases hs2 : s = m + m + 2
          · subst hs2
            simp [secondPhaseProd]
          · have h_eq : s - 2 + 1 = s - 1 := by omega
            rw [← h_eq]
            exact secondPhaseProd_mono hd_hi (by omega : m + m + 1 ≤ s - 2)
              (by omega : 2 * (s - 2 + 1) ≤ n)
        have hih_prev' :
            |(TauCeti.krawtchouk 2 n (s - 1 - 1) (m + m) : ℝ)| ≤
              C0 * firstPhaseProd n (m + m) m * secondPhaseProd n (m + m) (s - 1) *
                (n.choose (s - 1 - 1) : ℝ) := by
          have heq : s - 1 - 1 = s - 2 := by omega
          rw [heq]
          calc
            |(TauCeti.krawtchouk 2 n (s - 2) (m + m) : ℝ)|
              ≤ C0 * firstPhaseProd n (m + m) m * (n.choose (s - 2) : ℝ) *
                  secondPhaseProd n (m + m) (s - 2) := hih_prev
            _ ≤ C0 * firstPhaseProd n (m + m) m * (n.choose (s - 2) : ℝ) *
                  secondPhaseProd n (m + m) (s - 1) :=
                mul_le_mul_of_nonneg_left hμ_mono
                  (mul_nonneg (mul_nonneg hC0_nn hΦ_nn) (Nat.cast_nonneg _))
            _ = C0 * firstPhaseProd n (m + m) m * secondPhaseProd n (m + m) (s - 1) *
                  (n.choose (s - 2) : ℝ) := by ring
        have hμ_nn := secondPhaseProd_nonneg hd_hi (by omega : 2 * (s - 1) ≤ n)
        have hrec := abs_krawtchouk_succ_le_of_le (n := n) (d := m + m) (q := s - 1)
          (δ := C0 * firstPhaseProd n (m + m) m * secondPhaseProd n (m + m) (s - 1))
          (mul_nonneg (mul_nonneg hC0_nn hΦ_nn) hμ_nn) hd_hi (by omega) (by omega)
          hih_prev' (by simpa [mul_right_comm] using hih_curr)
        have hs_eq : s - 1 + 1 = s := by omega
        rw [hs_eq] at hrec
        have hμ_step :
            secondPhaseProd n (m + m) s =
              secondPhaseProd n (m + m) (s - 1) *
                (((n : ℝ) - 2 * (m + m) + ((s - 1 : ℕ) : ℝ)) /
                  ((n : ℝ) - ((s - 1 : ℕ) : ℝ))) := by
          rw [secondPhaseProd, secondPhaseProd, show s - 1 = (s - 2) + 1 by omega,
            Finset.prod_Icc_succ_top (by omega : m + m + 1 ≤ s - 2 + 1)]
          push_cast
          rfl
        rw [hμ_step]
        calc
          |(TauCeti.krawtchouk 2 n s (m + m) : ℝ)|
            ≤ C0 * firstPhaseProd n (m + m) m * secondPhaseProd n (m + m) (s - 1) *
                (n.choose s : ℝ) *
                (((n : ℝ) - 2 * (m + m) + ((s - 1 : ℕ) : ℝ)) /
                  ((n : ℝ) - ((s - 1 : ℕ) : ℝ))) := by
              simpa [Nat.cast_add] using hrec
          _ = C0 * firstPhaseProd n (m + m) m * (n.choose s : ℝ) *
                (secondPhaseProd n (m + m) (s - 1) *
                  (((n : ℝ) - 2 * (m + m) + ((s - 1 : ℕ) : ℝ)) /
                    ((n : ℝ) - ((s - 1 : ℕ) : ℝ)))) := by ring

/-- Key product bound $\Phi \cdot \mu_{n/2} \le 1$ in Lemma `lem:optimal` (`eq:hypothesis`)
when $n, d$ are even and $\frac{n - \sqrt{n}}{2} + 1 \le d < n / 2$. -/
private lemma firstPhase_mul_secondPhase_le_one {n d : ℕ}
    (hn_even : Even n) (hd_even : Even d)
    (hd_lo : ((n : ℝ) - Real.sqrt n) / 2 + 1 ≤ d) (hd_lt : 2 * d < n) :
    firstPhaseProd n d (d / 2) * secondPhaseProd n d (n / 2) ≤ 1 := by
  obtain ⟨hn_ge4, hsqrt_ge2, hd_ge2, hnd_le, _⟩ := large_dist_regime_bounds hd_lo hd_lt.le
  obtain ⟨k, rfl⟩ := hn_even
  obtain ⟨m, rfl⟩ := hd_even
  have h2m_lt_k : m + m < k := by omega
  have h2k_div : (k + k) / 2 = k := by omega
  have h2m_div : (m + m) / 2 = m := by omega
  rw [h2k_div, h2m_div]
  let w : ℕ := k - (m + m) - 1
  have hw_le_m : w + 1 ≤ m := by
    have : (w : ℝ) + 1 ≤ m := by
      have hcast_k : ((k + k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
      have hcast_m : ((m + m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
      have hwR : (w : ℝ) = (k : ℝ) - 2 * (m : ℝ) - 1 := by
        dsimp [w]
        rw [Nat.cast_sub (by omega : 1 ≤ k - (m + m)), Nat.cast_sub (by omega : m + m ≤ k),
          Nat.cast_one]
        push_cast
        ring
      have hw_add : (w : ℝ) + 1 = (k : ℝ) - 2 * (m : ℝ) := by linarith
      rw [hcast_k] at hd_lo
      rw [hcast_m] at hd_lo
      have hd_lo2 : 2 * (k : ℝ) - Real.sqrt (2 * (k : ℝ)) + 2 ≤ 4 * (m : ℝ) := by linarith
      have hbound_sqrt : 2 * ((w : ℝ) + 1) + 2 ≤ Real.sqrt (2 * (k : ℝ)) := by linarith
      have hsq : (2 * ((w : ℝ) + 1) + 2) ^ 2 ≤ 2 * (k : ℝ) := by
        calc
          (2 * ((w : ℝ) + 1) + 2) ^ 2 ≤ (Real.sqrt (2 * (k : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hbound_sqrt 2
          _ = 2 * (k : ℝ) := Real.sq_sqrt (by positivity)
      have hw_nn : (0 : ℝ) ≤ w := Nat.cast_nonneg w
      nlinarith
    exact_mod_cast this
  have hΦ_le : firstPhaseProd (k + k) (m + m) m ≤ firstPhaseProd (k + k) (m + m) (w + 1) :=
    firstPhaseProd_antitone_of_le (by omega) hw_le_m (by omega)
  have hΦ_nn : 0 ≤ firstPhaseProd (k + k) (m + m) m :=
    (firstPhaseProd_nonneg_and_le_one (by omega) (by omega)).1
  have hμ_nn : 0 ≤ secondPhaseProd (k + k) (m + m) k :=
    secondPhaseProd_nonneg (by omega) (by omega)
  have hΦ_w :
      firstPhaseProd (k + k) (m + m) (w + 1) ≤
        ((4 * (w : ℝ) + 4) / ((k + k : ℕ) - 2 * (w : ℝ) - 2)) ^ w := by
    rw [firstPhaseProd]
    have hreindex :
        ∏ i ∈ Finset.Icc 2 (w + 1),
          ((((k + k : ℕ) : ℝ) - 2 * ((m + m : ℕ) : ℝ) + 2 * (i : ℝ)) /
            (((k + k : ℕ) : ℝ) - 2 * (i : ℝ))) =
          ∏ j ∈ Finset.Icc 1 w,
            ((((k + k : ℕ) : ℝ) - 2 * ((m + m : ℕ) : ℝ) + 2 * ((j + 1 : ℕ) : ℝ)) /
              (((k + k : ℕ) : ℝ) - 2 * ((j + 1 : ℕ) : ℝ))) := by
      refine Finset.prod_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
      · intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i1 hi1 i2 hi2 heq
        rcases Finset.mem_Icc.mp hi1 with ⟨h1, _⟩
        rcases Finset.mem_Icc.mp hi2 with ⟨h2, _⟩
        omega
      · intro j hj
        rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨h1, _⟩
        have : i - 1 + 1 = i := Nat.sub_add_cancel (by omega)
        rw [this]
    rw [hreindex]
    calc
      ∏ j ∈ Finset.Icc 1 w,
          ((((k + k : ℕ) : ℝ) - 2 * ((m + m : ℕ) : ℝ) + 2 * ((j + 1 : ℕ) : ℝ)) /
            (((k + k : ℕ) : ℝ) - 2 * ((j + 1 : ℕ) : ℝ)))
        ≤ ∏ _j ∈ Finset.Icc 1 w,
            ((4 * (w : ℝ) + 4) / (((k + k : ℕ) : ℝ) - 2 * (w : ℝ) - 2)) := by
          refine prod_le_prod_of_nonneg _ _ _ fun j hj ↦ ?_
          rcases Finset.mem_Icc.mp hj with ⟨_, hjw⟩
          have hjwR : (j : ℝ) ≤ w := by exact_mod_cast hjw
          have h1 : (m + m : ℕ) ≤ k + k := by omega
          have h2 : 2 * (j + 1) < k + k := by omega
          have h1R : ((m + m : ℕ) : ℝ) ≤ (k + k : ℕ) := by exact_mod_cast h1
          have h2R : 2 * ((j : ℝ) + 1) < (k : ℝ) + (k : ℝ) := by
            exact_mod_cast (by omega : 2 * (j + 1) < k + k)
          have hkmw : ((k + k : ℕ) : ℝ) - 2 * ((m + m : ℕ) : ℝ) = 2 * (w : ℝ) + 2 := by
            have : (k + k : ℕ) = 2 * (m + m) + 2 * w + 2 := by dsimp [w]; omega
            have hcast : ((k + k : ℕ) : ℝ) =
                2 * ((m + m : ℕ) : ℝ) + 2 * (w : ℝ) + 2 := by exact_mod_cast this
            linarith
          have hden_pos : (0 : ℝ) < ((k + k : ℕ) : ℝ) - 2 * (w : ℝ) - 2 := by
            have : 2 * (w + 1) < k + k := by omega
            have hcast : 2 * ((w : ℝ) + 1) < (k + k : ℕ) := by exact_mod_cast this
            linarith
          have hden1_pos : (0 : ℝ) < ((k + k : ℕ) : ℝ) - 2 * ((j + 1 : ℕ) : ℝ) := by
            push_cast
            linarith
          refine ⟨div_nonneg (by linarith [show (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by positivity])
            (by linarith), ?_⟩
          rw [div_le_div_iff₀ hden1_pos hden_pos]
          push_cast at h1R hkmw hden_pos ⊢
          nlinarith
      _ = ((4 * (w : ℝ) + 4) / (((k + k : ℕ) : ℝ) - 2 * (w : ℝ) - 2)) ^ w := by
          rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have hμ_w :
      secondPhaseProd (k + k) (m + m) k ≤
        ((((k + k : ℕ) : ℝ) / 2 + 2 * (w : ℝ) + 1) /
          (((k + k : ℕ) : ℝ) / 2 + 1)) ^ w := by
    rw [secondPhaseProd]
    have hreindex :
        ∏ u ∈ Finset.Icc (m + m + 1) (k - 1),
          ((((k + k : ℕ) : ℝ) - 2 * ((m + m : ℕ) : ℝ) + (u : ℝ)) /
            (((k + k : ℕ) : ℝ) - (u : ℝ))) =
          ∏ v ∈ Finset.Icc 1 w,
            ((((k + k : ℕ) : ℝ) - ((m + m : ℕ) : ℝ) + (v : ℝ)) /
              (((k + k : ℕ) : ℝ) - ((m + m : ℕ) : ℝ) - (v : ℝ))) := by
      refine Finset.prod_bij (fun u _ ↦ u - (m + m)) ?_ ?_ ?_ ?_
      · intro u hu
        rcases Finset.mem_Icc.mp hu with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by dsimp [w]; omega⟩
      · intro u1 hu1 u2 hu2 heq
        rcases Finset.mem_Icc.mp hu1 with ⟨h1, _⟩
        rcases Finset.mem_Icc.mp hu2 with ⟨h2, _⟩
        omega
      · intro v hv
        rcases Finset.mem_Icc.mp hv with ⟨h1, h2⟩
        exact ⟨m + m + v, Finset.mem_Icc.mpr ⟨by omega, by dsimp [w] at h2; omega⟩, by omega⟩
      · intro u hu
        rcases Finset.mem_Icc.mp hu with ⟨h1, _⟩
        have hu_eq : (u : ℝ) = ((m + m : ℕ) : ℝ) + ((u - (m + m) : ℕ) : ℝ) := by
          rw [← Nat.cast_add, Nat.add_sub_cancel' (by omega)]
        rw [hu_eq]
        ring_nf
    rw [hreindex]
    calc
      ∏ v ∈ Finset.Icc 1 w,
          ((((k + k : ℕ) : ℝ) - ((m + m : ℕ) : ℝ) + (v : ℝ)) /
            (((k + k : ℕ) : ℝ) - ((m + m : ℕ) : ℝ) - (v : ℝ)))
        ≤ ∏ _v ∈ Finset.Icc 1 w,
            ((((k + k : ℕ) : ℝ) / 2 + 2 * (w : ℝ) + 1) /
              (((k + k : ℕ) : ℝ) / 2 + 1)) := by
          refine prod_le_prod_of_nonneg _ _ _ fun v hv ↦ ?_
          rcases Finset.mem_Icc.mp hv with ⟨_, hvw⟩
          have hvwR : (v : ℝ) ≤ w := by exact_mod_cast hvw
          have h1 : m + m + v < k + k := by dsimp [w] at hvw; omega
          have h1R : ((m + m : ℕ) : ℝ) + (v : ℝ) < (k + k : ℕ) := by exact_mod_cast h1
          have hkm : ((k + k : ℕ) : ℝ) - ((m + m : ℕ) : ℝ) =
              ((k + k : ℕ) : ℝ) / 2 + (w : ℝ) + 1 := by
            have : k = (m + m) + w + 1 := by dsimp [w]; omega
            have hcast1 : ((k + k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
            have hcast2 : (k : ℝ) = ((m + m : ℕ) : ℝ) + (w : ℝ) + 1 := by exact_mod_cast this
            linarith
          have hden2_pos : (0 : ℝ) < ((k + k : ℕ) : ℝ) / 2 + 1 := by positivity
          have hden1_pos : (0 : ℝ) < ((k + k : ℕ) : ℝ) - ((m + m : ℕ) : ℝ) - (v : ℝ) := by
            linarith
          refine ⟨div_nonneg (by linarith [show (0 : ℝ) ≤ (v : ℝ) by positivity]) (by linarith), ?_⟩
          rw [div_le_div_iff₀ hden1_pos hden2_pos]
          nlinarith
      _ = ((((k + k : ℕ) : ℝ) / 2 + 2 * (w : ℝ) + 1) /
            (((k + k : ℕ) : ℝ) / 2 + 1)) ^ w := by
          rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have hbase_le :
      ((4 * (w : ℝ) + 4) / (((k + k : ℕ) : ℝ) - 2 * (w : ℝ) - 2)) *
        ((((k + k : ℕ) : ℝ) / 2 + 2 * (w : ℝ) + 1) /
          (((k + k : ℕ) : ℝ) / 2 + 1)) ≤ 1 := by
    have hden1 : (0 : ℝ) < ((k + k : ℕ) : ℝ) - 2 * (w : ℝ) - 2 := by
      have : 2 * (w + 1) < k + k := by dsimp [w]; omega
      have hcast : 2 * ((w : ℝ) + 1) < (k + k : ℕ) := by exact_mod_cast this
      linarith
    have hden2 : (0 : ℝ) < ((k + k : ℕ) : ℝ) / 2 + 1 := by positivity
    rw [div_mul_div_comm, div_le_one (mul_pos hden1 hden2)]
    have hcast_k : ((k + k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
    have hcast_m : ((m + m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    have hw_sqrt : 2 * (w : ℝ) + 4 ≤ Real.sqrt (k + k : ℕ) := by
      have hwR : (w : ℝ) = (k : ℝ) - 2 * (m : ℝ) - 1 := by
        dsimp [w]
        rw [Nat.cast_sub (by omega : 1 ≤ k - (m + m)), Nat.cast_sub (by omega : m + m ≤ k),
          Nat.cast_one]
        push_cast
        ring
      have hd_lo' : (2 * (k : ℝ) - Real.sqrt (k + k : ℕ)) / 2 + 1 ≤ 2 * (m : ℝ) := by
        simpa [hcast_k, hcast_m] using hd_lo
      have hd_lo2 : 2 * (k : ℝ) - Real.sqrt (k + k : ℕ) + 2 ≤ 4 * (m : ℝ) := by linarith
      linarith
    have hn_ge_sq : (2 * (w : ℝ) + 4) ^ 2 ≤ ((k + k : ℕ) : ℝ) := by
      calc
        (2 * (w : ℝ) + 4) ^ 2 ≤ (Real.sqrt (k + k : ℕ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hw_sqrt 2
        _ = ((k + k : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    rw [hcast_k] at hn_ge_sq hden1 ⊢
    have hk_div : 2 * (k : ℝ) / 2 = (k : ℝ) := by ring
    rw [hk_div]
    have hw_nn : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    have hk_ge_w : 2 * (w : ℝ) ^ 2 + 8 * (w : ℝ) + 8 ≤ (k : ℝ) := by nlinarith
    nlinarith
  have hbase1_nn : 0 ≤ (4 * (w : ℝ) + 4) / (((k + k : ℕ) : ℝ) - 2 * (w : ℝ) - 2) := by
    have hden1 : (0 : ℝ) < ((k + k : ℕ) : ℝ) - 2 * (w : ℝ) - 2 := by
      have : 2 * (w + 1) < k + k := by dsimp [w]; omega
      have hcast : 2 * ((w : ℝ) + 1) < (k + k : ℕ) := by exact_mod_cast this
      linarith
    exact div_nonneg (by positivity) hden1.le
  have hbase2_nn : 0 ≤ (((k + k : ℕ) : ℝ) / 2 + 2 * (w : ℝ) + 1) /
      (((k + k : ℕ) : ℝ) / 2 + 1) := by positivity
  calc
    firstPhaseProd (k + k) (m + m) m * secondPhaseProd (k + k) (m + m) k
      ≤ firstPhaseProd (k + k) (m + m) (w + 1) * secondPhaseProd (k + k) (m + m) k :=
          mul_le_mul_of_nonneg_right hΦ_le hμ_nn
    _ ≤ ((4 * (w : ℝ) + 4) / (((k + k : ℕ) : ℝ) - 2 * (w : ℝ) - 2)) ^ w *
          ((((k + k : ℕ) : ℝ) / 2 + 2 * (w : ℝ) + 1) /
            (((k + k : ℕ) : ℝ) / 2 + 1)) ^ w :=
          mul_le_mul hΦ_w hμ_w hμ_nn (pow_nonneg hbase1_nn w)
    _ = (((4 * (w : ℝ) + 4) / (((k + k : ℕ) : ℝ) - 2 * (w : ℝ) - 2)) *
          ((((k + k : ℕ) : ℝ) / 2 + 2 * (w : ℝ) + 1) /
            (((k + k : ℕ) : ℝ) / 2 + 1))) ^ w := (mul_pow _ _ w).symm
    _ ≤ 1 ^ w := pow_le_pow_left₀ (mul_nonneg hbase1_nn hbase2_nn) hbase_le w
    _ = 1 := one_pow w

/-- Key coefficient domination (`eq:stronger` in Lemma `lem:optimal`): for even $n, d$ with
$\frac{n - \sqrt{n}}{2} + 1 \le d \le n / 2$ and every $2 \le s \le n - 2$,
$|K_s(d)| \le \frac{|K_2(d)|}{\binom{n}{2}} \binom{n}{s}$. -/
theorem abs_krawtchouk_le_choose_mul_ratio {n d s : ℕ}
    (hn_even : Even n) (hd_even : Even d)
    (hd_lo : ((n : ℝ) - Real.sqrt n) / 2 + 1 ≤ d) (hd_hi : 2 * d ≤ n)
    (hs_lo : 2 ≤ s) (hs_hi : s ≤ n - 2) :
    |(TauCeti.krawtchouk 2 n s d : ℝ)| ≤
      (|(TauCeti.krawtchouk 2 n 2 d : ℝ)| / (n.choose 2 : ℝ)) * (n.choose s : ℝ) := by
  let C0 : ℝ := |(TauCeti.krawtchouk 2 n 2 d : ℝ)| / (n.choose 2 : ℝ)
  have hC0_nn : 0 ≤ C0 := by dsimp [C0]; positivity
  have hhalf : ∀ r : ℕ, 2 ≤ r → 2 * r ≤ n →
      |(TauCeti.krawtchouk 2 n r d : ℝ)| ≤ C0 * (n.choose r : ℝ) := by
    intro r hr2 hrn
    by_cases hrd : r ≤ d + 1
    · let t : ℕ := r / 2
      rcases hd_even with ⟨m, hm⟩
      rcases Nat.even_or_odd r with ⟨q, hq⟩ | ⟨q, hq⟩
      · have htq : t = q := by dsimp [t]; omega
        have hr_eq : r = 2 * t := by omega
        have ht1 : 1 ≤ t := by omega
        have htd : 2 * t ≤ d := by omega
        obtain ⟨h1, _⟩ := krawtchouk_first_phase_bound hd_lo hd_hi t ht1 htd
        have ⟨_, hη_le⟩ := firstPhaseProd_nonneg_and_le_one hd_hi htd
        rw [hr_eq]
        exact h1.trans (mul_le_of_le_one_right (mul_nonneg hC0_nn (Nat.cast_nonneg _)) hη_le)
      · have htq : t = q := by dsimp [t]; omega
        have hr_eq : r = 2 * t + 1 := by omega
        have ht1 : 1 ≤ t := by omega
        have htd : 2 * t ≤ d := by omega
        obtain ⟨_, h2⟩ := krawtchouk_first_phase_bound hd_lo hd_hi t ht1 htd
        have ⟨_, hη_le⟩ := firstPhaseProd_nonneg_and_le_one hd_hi htd
        rw [hr_eq]
        exact h2.trans (mul_le_of_le_one_right (mul_nonneg hC0_nn (Nat.cast_nonneg _)) hη_le)
    · have hdr : d ≤ r := by omega
      have hd_lt : 2 * d < n := by omega
      have hsec := krawtchouk_second_phase_bound hd_even hd_lo hd_hi r hdr hrn
      have hμ_mono : secondPhaseProd n d r ≤ secondPhaseProd n d (n / 2) :=
        secondPhaseProd_mono_of_le hd_hi (by omega) (by omega) (by omega)
      have hprod_le : firstPhaseProd n d (d / 2) * secondPhaseProd n d r ≤ 1 := by
        have hΦ_nn := (firstPhaseProd_nonneg_and_le_one hd_hi (by omega : 2 * (d / 2) ≤ d)).1
        exact (mul_le_mul_of_nonneg_left hμ_mono hΦ_nn).trans
          (firstPhase_mul_secondPhase_le_one hn_even hd_even hd_lo hd_lt)
      calc
        |(TauCeti.krawtchouk 2 n r d : ℝ)|
          ≤ C0 * firstPhaseProd n d (d / 2) * (n.choose r : ℝ) * secondPhaseProd n d r := hsec
        _ = C0 * (n.choose r : ℝ) *
              (firstPhaseProd n d (d / 2) * secondPhaseProd n d r) := by ring
        _ ≤ C0 * (n.choose r : ℝ) :=
            mul_le_of_le_one_right (mul_nonneg hC0_nn (Nat.cast_nonneg _)) hprod_le
  by_cases hsn : 2 * s ≤ n
  · exact hhalf s hs_lo hsn
  · have hsym : (TauCeti.krawtchouk 2 n s d : ℝ) =
        (-1 : ℝ) ^ d * (TauCeti.krawtchouk 2 n (n - s) d : ℝ) := by
      have heq : n - (n - s) = s := by omega
      have h := krawtchouk_two_sub_left_real (n := n) (s := n - s) (i := d) (by omega) (by omega)
      rwa [heq] at h
    have habs_sym : |(TauCeti.krawtchouk 2 n s d : ℝ)| =
        |(TauCeti.krawtchouk 2 n (n - s) d : ℝ)| := by
      rw [hsym, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [habs_sym, ← Nat.choose_symm (by omega : s ≤ n)]
    have hs_ge2 : s + 2 ≤ n := by
      have : 2 ≤ n := by omega
      omega
    have hns_le : 2 * (n - s) ≤ n := by omega
    exact hhalf (n - s) (by omega) hns_le

/-- **Lemma 2 (`lem:optimal`, primal feasibility)**: for even $n, d$ with
$\frac{n - \sqrt{n}}{2} + 1 \le d \le n / 2$, `largeDistPrimalVec n d` is feasible for
`(\mathcal{BP})`. -/
theorem isAlmostBalancedLPPrimalFeasible_largeDistPrimalVec {n d : ℕ}
    (hn_even : Even n) (hd_even : Even d)
    (hd_lo : ((n : ℝ) - Real.sqrt n) / 2 + 1 ≤ d) (hd_hi : 2 * d ≤ n) :
    IsAlmostBalancedLPPrimalFeasible n d (largeDistPrimalVec n d) := by
  obtain ⟨hn_ge4, _, hd_ge2, _, hK2_le⟩ := large_dist_regime_bounds hd_lo hd_hi
  have hK2_neg : (TauCeti.krawtchouk 2 n 2 d : ℝ) < 0 := by linarith
  have habs_K2 : |(TauCeti.krawtchouk 2 n 2 d : ℝ)| = -(TauCeti.krawtchouk 2 n 2 d : ℝ) :=
    abs_of_neg hK2_neg
  let c : ℝ := -((n.choose 2 : ℝ) / (2 * (TauCeti.krawtchouk 2 n 2 d : ℝ)))
  have hc_pos : 0 < c := by
    have hc_eq : c = (n.choose 2 : ℝ) / (2 * (-(TauCeti.krawtchouk 2 n 2 d : ℝ))) := by
      dsimp [c]
      ring
    rw [hc_eq]
    exact div_pos (by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)) (by linarith)
  refine ⟨by simp [largeDistPrimalVec], fun i hi1 hid ↦ ?_, fun i hhi ↦ ?_, fun i ↦ ?_, fun s ↦ ?_⟩
  · have hi0 : i.1 ≠ 0 := by omega
    have hid1 : i.1 ≠ d := by omega
    have hind : i.1 ≠ n - d := by omega
    simp [largeDistPrimalVec, hi0, hid1, hind]
  · have hi0 : i.1 ≠ 0 := by omega
    have hid1 : i.1 ≠ d := by omega
    have hind : i.1 ≠ n - d := by omega
    simp [largeDistPrimalVec, hi0, hid1, hind]
  · by_cases hi0 : i.1 = 0
    · simp [largeDistPrimalVec, hi0]
    · simp only [largeDistPrimalVec, hi0, ↓reduceIte]
      refine mul_nonneg hc_pos.le ?_
      split_ifs <;> norm_num
  · let i0 : Fin (n + 1) := ⟨0, by omega⟩
    let id : Fin (n + 1) := ⟨d, by omega⟩
    let ind : Fin (n + 1) := ⟨n - d, by omega⟩
    have hi0d : i0 ≠ id := by simp [i0, id, Fin.ext_iff]; omega
    have hi0nd : i0 ≠ ind := by simp [i0, ind, Fin.ext_iff]; omega
    have hsum_eval :
        (∑ k : Fin (n + 1), largeDistPrimalVec n d k * (TauCeti.krawtchouk 2 n s.1 k.1 : ℝ)) =
          (n.choose s.1 : ℝ) +
            c * ((TauCeti.krawtchouk 2 n s.1 d : ℝ) +
              (TauCeti.krawtchouk 2 n s.1 (n - d) : ℝ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have h0_term : largeDistPrimalVec n d i0 * (TauCeti.krawtchouk 2 n s.1 i0.1 : ℝ) =
          (n.choose s.1 : ℝ) := by
        simp only [largeDistPrimalVec, i0, ↓reduceIte, one_mul]
        have hk0 := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_eval_zero n s.1)
        push_cast at hk0
        exact hk0
      rw [h0_term]
      congr 1
      by_cases hd_eq : d = n - d
      · have hid_nd : id = ind := Fin.ext hd_eq
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0d.symm, Finset.mem_univ id⟩)]
        have hrest :
            ∑ k ∈ (Finset.univ.erase i0).erase id,
              largeDistPrimalVec n d k * (TauCeti.krawtchouk 2 n s.1 k.1 : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkid : k ≠ id := (Finset.mem_erase.mp hk).1
          have hki0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hkv0 : k.1 ≠ 0 := fun h ↦ hki0 (Fin.ext h)
          have hkvd : k.1 ≠ d := fun h ↦ hkid (Fin.ext h)
          have hkvnd : k.1 ≠ n - d := by omega
          simp [largeDistPrimalVec, hkv0, hkvd, hkvnd]
        rw [hrest, add_zero]
        simp only [largeDistPrimalVec, id, show d ≠ 0 by omega, ↓reduceIte, ← hd_eq]
        change c * (1 + 1) * (TauCeti.krawtchouk 2 n s.1 d : ℝ) =
          c * ((TauCeti.krawtchouk 2 n s.1 d : ℝ) + (TauCeti.krawtchouk 2 n s.1 d : ℝ))
        ring
      · have hid_nd : id ≠ ind := fun h ↦ hd_eq (congrArg Fin.val h)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0d.symm, Finset.mem_univ id⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
            ⟨hid_nd.symm, Finset.mem_erase.mpr ⟨hi0nd.symm, Finset.mem_univ ind⟩⟩)]
        have hrest :
            ∑ k ∈ ((Finset.univ.erase i0).erase id).erase ind,
              largeDistPrimalVec n d k * (TauCeti.krawtchouk 2 n s.1 k.1 : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkind : k ≠ ind := (Finset.mem_erase.mp hk).1
          have hkid : k ≠ id := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hki0 : k ≠ i0 :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
          have hkv0 : k.1 ≠ 0 := fun h ↦ hki0 (Fin.ext h)
          have hkvd : k.1 ≠ d := fun h ↦ hkid (Fin.ext h)
          have hkvnd : k.1 ≠ n - d := fun h ↦ hkind (Fin.ext h)
          simp [largeDistPrimalVec, hkv0, hkvd, hkvnd]
        rw [hrest, add_zero]
        simp only [largeDistPrimalVec, id, ind, show d ≠ 0 by omega, show n - d ≠ 0 by omega,
          ↓reduceIte, hd_eq, Ne.symm hd_eq]
        change c * (1 + 0) * (TauCeti.krawtchouk 2 n s.1 d : ℝ) +
            c * (0 + 1) * (TauCeti.krawtchouk 2 n s.1 (n - d) : ℝ) =
          c * ((TauCeti.krawtchouk 2 n s.1 d : ℝ) + (TauCeti.krawtchouk 2 n s.1 (n - d) : ℝ))
        ring
    rw [hsum_eval]
    have hK_nd : (TauCeti.krawtchouk 2 n s.1 (n - d) : ℝ) =
        (-1 : ℝ) ^ s.1 * (TauCeti.krawtchouk 2 n s.1 d : ℝ) := by
      exact_mod_cast Krawtchouk.tauCeti_two_sub_right (by omega : d ≤ n)
    rw [hK_nd]
    rcases Nat.even_or_odd s.1 with hev | hodd
    · rw [hev.neg_one_pow, one_mul, ← two_mul, ← mul_assoc]
      have h2c : c * 2 = (n.choose 2 : ℝ) / (-(TauCeti.krawtchouk 2 n 2 d : ℝ)) := by
        dsimp [c]
        ring
      rw [h2c]
      by_cases hs0 : s.1 = 0
      · rw [hs0, Nat.choose_zero_right, Nat.cast_one, krawtchouk_zero, Int.cast_one, mul_one]
        have : 0 ≤ (n.choose 2 : ℝ) / (-(TauCeti.krawtchouk 2 n 2 d : ℝ)) :=
          div_nonneg (Nat.cast_nonneg _) (by linarith)
        linarith
      · by_cases hsn : s.1 = n
        · have hk_n : (TauCeti.krawtchouk 2 n n d : ℝ) = 1 := by
            have h := krawtchouk_two_sub_left_real (n := n) (s := 0) (i := d) (Nat.zero_le n)
              (by omega : d ≤ n)
            rw [Nat.sub_zero, krawtchouk_zero, Int.cast_one, mul_one, hd_even.neg_one_pow] at h
            exact h
          rw [hsn, Nat.choose_self, Nat.cast_one, hk_n, mul_one]
          have : 0 ≤ (n.choose 2 : ℝ) / (-(TauCeti.krawtchouk 2 n 2 d : ℝ)) :=
            div_nonneg (Nat.cast_nonneg _) (by linarith)
          linarith
        · have hs_lo : 2 ≤ s.1 := by
            rcases hev with ⟨r, hr⟩
            omega
          have hs_hi : s.1 ≤ n - 2 := by
            rcases hn_even with ⟨k, hk⟩
            rcases hev with ⟨r, hr⟩
            omega
          have hdom := abs_krawtchouk_le_choose_mul_ratio hn_even hd_even hd_lo hd_hi hs_lo hs_hi
          have hge := (abs_le.mp hdom).1
          rw [habs_K2] at hge
          have hneg_pos : 0 < -(TauCeti.krawtchouk 2 n 2 d : ℝ) := neg_pos.mpr hK2_neg
          have hmul := mul_le_mul_of_nonneg_left hge
            (show (0 : ℝ) ≤ (n.choose 2 : ℝ) / (-(TauCeti.krawtchouk 2 n 2 d : ℝ)) by positivity)
          have hn2_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
            exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
          have hcancel :
              ((n.choose 2 : ℝ) / (-(TauCeti.krawtchouk 2 n 2 d : ℝ))) *
                (-(-(TauCeti.krawtchouk 2 n 2 d : ℝ) / (n.choose 2 : ℝ) * (n.choose s.1 : ℝ))) =
                -(n.choose s.1 : ℝ) := by
            field_simp [hn2_pos.ne', hK2_neg.ne]
          rw [hcancel] at hmul
          linarith
    · rw [hodd.neg_one_pow]
      ring_nf
      exact Nat.cast_nonneg _

/-- Exact objective value of `largeDistPrimalVec n d` and `largeDistDualVec n d` for even $n, d$
with $\frac{n - \sqrt{n}}{2} + 1 \le d \le n / 2$:
$\sum_{k=0}^n \alpha_k = \boldsymbol{\beta}(0) = \frac{4d(n - d)}{n - (n - 2d)^2}$. -/
theorem sum_largeDistPrimalVec_eq_grayRankin {n d : ℕ}
    (hd_lo : ((n : ℝ) - Real.sqrt n) / 2 + 1 ≤ d) (hd_hi : 2 * d ≤ n) :
    ∑ k : Fin (n + 1), largeDistPrimalVec n d k =
      4 * (d : ℝ) * ((n : ℝ) - d) / ((n : ℝ) - ((n : ℝ) - 2 * d) ^ 2) ∧
      (dualPoly n (largeDistDualVec n d)).eval 0 =
        4 * (d : ℝ) * ((n : ℝ) - d) / ((n : ℝ) - ((n : ℝ) - 2 * d) ^ 2) := by
  obtain ⟨hn_ge4, _, hd_ge2, _, hK2_le⟩ := large_dist_regime_bounds hd_lo hd_hi
  have hK2_neg : (TauCeti.krawtchouk 2 n 2 d : ℝ) < 0 := by linarith
  have hK2_form := krawtchouk_two_two_eq_neg_half (by omega : d ≤ n)
  have hn2_form : (n.choose 2 : ℝ) = (1 / 2 : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) := by
    have h2 := congrArg (Int.cast (R := ℝ)) (TauCeti.two_mul_krawtchouk_two_two (n := n) (j := 0)
      (Nat.zero_le n))
    rw [Krawtchouk.tauCeti_two_eval_zero] at h2
    push_cast at h2
    linarith
  have hden_pos : (0 : ℝ) < (n : ℝ) - ((n : ℝ) - 2 * d) ^ 2 := by
    nlinarith
  have hdual0 : (dualPoly n (largeDistDualVec n d)).eval 0 =
      4 * (d : ℝ) * ((n : ℝ) - d) / ((n : ℝ) - ((n : ℝ) - 2 * d) ^ 2) := by
    have hev0 := eval_dualPoly_largeDistDualVec (n := n) (d := d) (u := 0)
      (by omega : 2 ≤ n) (Nat.zero_le n)
    simp only [Nat.cast_zero] at hev0
    rw [hev0, krawtchouk_two_two_real (Nat.zero_le n), hK2_form, hn2_form]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, zero_add]
    field_simp [hden_pos.ne']
    ring
  have hprimal_eq_dual :
      ∑ k : Fin (n + 1), largeDistPrimalVec n d k =
        (dualPoly n (largeDistDualVec n d)).eval 0 := by
    rw [eval_dualPoly_zero]
    let i0 : Fin (n + 1) := ⟨0, by omega⟩
    let i2 : Fin (n + 1) := ⟨2, by omega⟩
    have hi02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
    have hRHS :
        (∑ k : Fin (n + 1), largeDistDualVec n d k * (n.choose k.1 : ℝ)) =
          1 - (n.choose 2 : ℝ) / (TauCeti.krawtchouk 2 n 2 d : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi02.symm, Finset.mem_univ i2⟩)]
      have hrest :
          ∑ k ∈ (Finset.univ.erase i0).erase i2,
            largeDistDualVec n d k * (n.choose k.1 : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk2 : k ≠ i2 := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hkv0 : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        have hkv2 : k.1 ≠ 2 := fun h ↦ hk2 (Fin.ext h)
        simp [largeDistDualVec, hkv0, hkv2]
      rw [hrest, add_zero]
      simp [largeDistDualVec, i0, i2, div_eq_mul_inv]
      ring
    rw [hRHS]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have h0 : largeDistPrimalVec n d i0 = 1 := by simp [largeDistPrimalVec, i0]
    rw [h0]
    congr 1
    let id : Fin (n + 1) := ⟨d, by omega⟩
    let ind : Fin (n + 1) := ⟨n - d, by omega⟩
    have hi0d : i0 ≠ id := by simp [i0, id, Fin.ext_iff]; omega
    have hi0nd : i0 ≠ ind := by simp [i0, ind, Fin.ext_iff]; omega
    by_cases hd_eq : d = n - d
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0d.symm, Finset.mem_univ id⟩)]
      have hrest :
          ∑ k ∈ (Finset.univ.erase i0).erase id, largeDistPrimalVec n d k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkid : k ≠ id := (Finset.mem_erase.mp hk).1
        have hki0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hkv0 : k.1 ≠ 0 := fun h ↦ hki0 (Fin.ext h)
        have hkvd : k.1 ≠ d := fun h ↦ hkid (Fin.ext h)
        have hkvnd : k.1 ≠ n - d := by omega
        simp [largeDistPrimalVec, hkv0, hkvd, hkvnd]
      rw [hrest, add_zero]
      simp only [largeDistPrimalVec, id, show d ≠ 0 by omega, ↓reduceIte, ← hd_eq]
      ring
    · have hid_nd : id ≠ ind := fun h ↦ hd_eq (congrArg Fin.val h)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0d.symm, Finset.mem_univ id⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
          ⟨hid_nd.symm, Finset.mem_erase.mpr ⟨hi0nd.symm, Finset.mem_univ ind⟩⟩)]
      have hrest :
          ∑ k ∈ ((Finset.univ.erase i0).erase id).erase ind, largeDistPrimalVec n d k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkind : k ≠ ind := (Finset.mem_erase.mp hk).1
        have hkid : k ≠ id := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hki0 : k ≠ i0 :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
        have hkv0 : k.1 ≠ 0 := fun h ↦ hki0 (Fin.ext h)
        have hkvd : k.1 ≠ d := fun h ↦ hkid (Fin.ext h)
        have hkvnd : k.1 ≠ n - d := fun h ↦ hkind (Fin.ext h)
        simp [largeDistPrimalVec, hkv0, hkvd, hkvnd]
      rw [hrest, add_zero]
      simp only [largeDistPrimalVec, id, ind, show d ≠ 0 by omega, show n - d ≠ 0 by omega,
        ↓reduceIte, hd_eq, Ne.symm hd_eq]
      ring
  exact ⟨hprimal_eq_dual.trans hdual0, hdual0⟩

/-- **Theorem 1 (`thm:B_bounds`)**: for even $n, d$ with
$\frac{n - \sqrt{n}}{2} + 1 \le d \le n / 2$, the optimal value of Delsarte's linear programs
`(\mathcal{BP})` and `(\mathcal{BD})` is
$$B_{LP}(n, d) = \frac{4d(n - d)}{n - (n - 2d)^2}.$$ -/
theorem almostBalancedLPBound_eq_grayRankin {n d : ℕ}
    (hn_even : Even n) (hd_even : Even d)
    (hd_lo : ((n : ℝ) - Real.sqrt n) / 2 + 1 ≤ d) (hd_hi : 2 * d ≤ n) :
    almostBalancedLPBound n d =
      4 * (d : ℝ) * ((n : ℝ) - d) / ((n : ℝ) - ((n : ℝ) - 2 * d) ^ 2) := by
  obtain ⟨hprimal_val, hdual_val⟩ := sum_largeDistPrimalVec_eq_grayRankin hd_lo hd_hi
  rw [almostBalancedLPBound_eq_of_primal_dual_eq
    (isAlmostBalancedLPPrimalFeasible_largeDistPrimalVec hn_even hd_even hd_lo hd_hi)
    (isAlmostBalancedLPDualFeasible_largeDistDualVec hd_lo hd_hi)
    (hprimal_val.trans hdual_val.symm), hprimal_val]

/-- **Dual optimality of `largeDistDualVec` (`lem:optimal`)**: for even $n, d$ with
$\frac{n - \sqrt{n}}{2} + 1 \le d \le n / 2$, `largeDistDualVec n d` is dual feasible for
`(\mathcal{BD})` and minimizes $\boldsymbol{\theta}(0)$ over all dual-feasible vectors
`θ`. -/
theorem isOptimal_largeDistDualVec {n d : ℕ}
    (hn_even : Even n) (hd_even : Even d)
    (hd_lo : ((n : ℝ) - Real.sqrt n) / 2 + 1 ≤ d) (hd_hi : 2 * d ≤ n) :
    IsAlmostBalancedLPDualFeasible n d (largeDistDualVec n d) ∧
      ∀ θ : Fin (n + 1) → ℝ, IsAlmostBalancedLPDualFeasible n d θ →
        (dualPoly n (largeDistDualVec n d)).eval 0 ≤ (dualPoly n θ).eval 0 := by
  have hdual := isAlmostBalancedLPDualFeasible_largeDistDualVec hd_lo hd_hi
  refine ⟨hdual, fun θ hθ ↦ ?_⟩
  obtain ⟨_, hdual_val⟩ := sum_largeDistPrimalVec_eq_grayRankin hd_lo hd_hi
  rw [hdual_val, ← almostBalancedLPBound_eq_grayRankin hn_even hd_even hd_lo hd_hi]
  exact almostBalancedLPBound_le_of_dualFeasible hθ

/-- **Gray–Rankin upper bound on almost-balanced codes (Section 3)**: for even $n, d$ with
$\frac{n - \sqrt{n}}{2} + 1 \le d \le n / 2$,
$$B(n, d) \le \frac{4d(n - d)}{n - (n - 2d)^2}.$$ -/
theorem maxAlmostBalancedCodeCard_le_grayRankin {n d : ℕ}
    (hn_even : Even n) (hd_even : Even d)
    (hd_lo : ((n : ℝ) - Real.sqrt n) / 2 + 1 ≤ d) (hd_hi : 2 * d ≤ n) :
    (maxAlmostBalancedCodeCard n d : ℝ) ≤
      4 * (d : ℝ) * ((n : ℝ) - d) / ((n : ℝ) - ((n : ℝ) - 2 * d) ^ 2) :=
  (maxAlmostBalancedCodeCard_le_almostBalancedLPBound n d).trans
    (almostBalancedLPBound_eq_grayRankin hn_even hd_even hd_lo hd_hi).le

/-- **Gray–Rankin upper bound on self-complementary codes (Section 3, `main.tex:344`)**: for
even $n, d$ with $\frac{n - \sqrt{n}}{2} + 1 \le d \le n / 2$, every self-complementary binary
code `C' ⊆ ι → ZMod 2` of block length `n` and minimum distance `d` satisfies
$$|C'| \le \frac{8 d (n - d)}{n - (n - 2d)^2}.$$ -/
theorem IsSelfComplementaryCode.card_le_two_mul_grayRankin {ι : Type*} [Fintype ι]
    {n d : ℕ} (hn_even : Even n) (hd_even : Even d)
    (hd_lo : ((n : ℝ) - Real.sqrt n) / 2 + 1 ≤ d) (hd_hi : 2 * d ≤ n)
    (hcard_ι : Fintype.card ι = n) {C' : Finset (ι → ZMod 2)}
    (hsc : IsSelfComplementaryCode C') (hdist : IsPrescribedDistCode (Set.Ici d) C') :
    (C'.card : ℝ) ≤
      2 * (4 * (d : ℝ) * ((n : ℝ) - d) / ((n : ℝ) - ((n : ℝ) - 2 * d) ^ 2)) := by
  obtain ⟨hn_ge4, _, _, _, _⟩ := large_dist_regime_bounds hd_lo hd_hi
  have hle_nat := hsc.card_le_two_mul_maxAlmostBalancedCodeCard (by omega) hcard_ι hdist
  have hle_real : (C'.card : ℝ) ≤ 2 * (maxAlmostBalancedCodeCard n d : ℝ) := by
    exact_mod_cast hle_nat
  exact hle_real.trans (mul_le_mul_of_nonneg_left
    (maxAlmostBalancedCodeCard_le_grayRankin hn_even hd_even hd_lo hd_hi) (by norm_num))

/-- **Non-vacuity witness for Theorem 1 (`thm:B_bounds`)**: for $(n, d) = (36, 16)$,
both $36$ and $16$ are even, $16 = (36 - \sqrt{36})/2 + 1 \le 36/2$, and
$B_{LP}(36, 16) = 64$. -/
theorem almostBalancedLPBound_witness_36_16 :
    almostBalancedLPBound 36 16 = 64 := by
  have hsqrt : Real.sqrt 36 = 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h := almostBalancedLPBound_eq_grayRankin (n := 36) (d := 16)
    (by decide) (by decide) (by norm_num [hsqrt]) (by omega)
  norm_num at h
  exact h

end OptimalLargeDistance

end Papers.arxiv_2107_07672
