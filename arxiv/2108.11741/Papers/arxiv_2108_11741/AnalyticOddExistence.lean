module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Zhang, Fei Xu, Fengquan Li, "The
   singularities for a periodic transport equation", arXiv:2108.11741,
   https://arxiv.org/abs/2108.11741. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11741.SinOneCatalan

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General Real-Analytic Odd Sine-Series Local Well-Posedness and Lifespan Bounds

This module proves local-in-time `H³` existence, uniqueness, and finite maximal `H³` lifespan for
general real-analytic odd sine-series initial data `φ(x) = ∑_{n=1}^∞ A_n sin(n x)` satisfying an
exponential Fourier decay bound `|A_n| ≤ M r^n` (`0 ≤ r < 1`, `M > 0`), for all `κ ≥ 0` and
`0 < α ≤ 1`:

1. **General triangular Duhamel hierarchy (`wOdd`)**: for any initial sine coefficients `A : ℕ → ℝ`,
   constructs the recursive Duhamel amplitudes `wOdd A κ α n t` solving Eq. (3.16)–Eq. (3.17)
   (`main.tex:297–306`), and proves the Cauchy--Kovalevskaya / Nishida weighted exponential bound
   `n |w_n(t)| ≤ (M₀ / n^2) R^n e^{8 M₀ n t}` whenever `|A_n / 2| ≤ (M₀ / n^3) R^n`.
2. **General local `H³` well-posedness (repaired Theorem 2.1 on real-analytic odd data)**:
   `exists_isLocalH3Solution_analytic_odd` and `exists_unique_isLocalH3Solution_analytic_odd`
   establish local-in-time `H³` existence and uniqueness for every real-analytic odd sine datum.
3. **General finite maximal `H³` lifespan (repaired Theorems 2.2–2.4)**: for any nonzero
   nonnegative real-analytic odd sine datum (`A_n ≥ 0` for all `n ≥ 1`, `φ ≠ 0`),
   `catalan_mul_pow_exp_le_modeAmp_of_nonneg` propagates the viscous Catalan mode lower bound along
   the multiples of any active mode `n₀` (`A_{n₀} > 0`), yielding finite maximal `H³` lifespan in
   both the inviscid case (`blowup_kappa_zero_analytic_odd`,
   `blowup_kappa_zero_analytic_odd_of_mode_one`) and the fractional-dissipation case
   (`blowup_kappa_pos_analytic_odd`, `blowup_kappa_pos_analytic_odd_of_mode_one`,
   `blowup_kappa_pos_alpha_one_analytic_odd`,
   `blowup_kappa_pos_alpha_lt_one_analytic_odd`), together with the infinite-series geometric
   real-analytic witness `geometricOddSineData`.

## Main declarations

* `Papers.arxiv_2108_11741.wOdd`, `Papers.arxiv_2108_11741.wOddDeriv`: general recursive Duhamel
  amplitudes and time derivatives for arbitrary odd sine coefficients `A`.
* `Papers.arxiv_2108_11741.exists_isLocalH3Solution_analytic_odd`,
  `Papers.arxiv_2108_11741.exists_unique_isLocalH3Solution_analytic_odd`: general local `H³`
  existence and uniqueness on real-analytic odd sine data.
* `Papers.arxiv_2108_11741.catalan_mul_pow_exp_le_modeAmp_of_nonneg`: general Catalan lower bound
  for any local `H³` solution with `A_n ≥ 0` and `A_{n₀} > 0`.
* `Papers.arxiv_2108_11741.blowup_kappa_zero_analytic_odd`,
  `Papers.arxiv_2108_11741.blowup_kappa_zero_analytic_odd_of_mode_one`: repaired inviscid
  finite-lifespan theorem on general nonzero nonnegative real-analytic odd data.
* `Papers.arxiv_2108_11741.blowup_kappa_pos_analytic_odd`,
  `Papers.arxiv_2108_11741.blowup_kappa_pos_analytic_odd_of_mode_one`,
  `Papers.arxiv_2108_11741.blowup_kappa_pos_alpha_one_analytic_odd`,
  `Papers.arxiv_2108_11741.blowup_kappa_pos_alpha_lt_one_analytic_odd`: repaired viscous
  (`κ > 0, 0 < α ≤ 1`) pre-`1 / κ` finite-lifespan theorems on general nonnegative real-analytic
  odd data.
* `Papers.arxiv_2108_11741.geometricOddSineData`: genuine infinite-series real-analytic odd sine
  profile `A_n = 2 δ r^n` (`0 < r < 1`, `0 < δ`).

## Source correspondence

* `main.tex`:
  - Theorem 2.1 (`main.tex:141–143`) & Section 3 Duhamel system (Eq. (3.16)–Eq. (3.17),
    `main.tex:297–306`): `Papers.arxiv_2108_11741.exists_isLocalH3Solution_analytic_odd`,
    `Papers.arxiv_2108_11741.exists_unique_isLocalH3Solution_analytic_odd`.
  - Theorem 2.2 (`main.tex:175–182`):
    `Papers.arxiv_2108_11741.blowup_kappa_zero_analytic_odd`,
    `Papers.arxiv_2108_11741.blowup_kappa_zero_analytic_odd_of_mode_one`.
  - Theorems 2.3–2.4 (`main.tex:184–196`):
    `Papers.arxiv_2108_11741.blowup_kappa_pos_analytic_odd`,
    `Papers.arxiv_2108_11741.blowup_kappa_pos_analytic_odd_of_mode_one`,
    `Papers.arxiv_2108_11741.blowup_kappa_pos_alpha_one_analytic_odd`,
    `Papers.arxiv_2108_11741.blowup_kappa_pos_alpha_lt_one_analytic_odd`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology Real
open TauCeti TauCeti.CircleSobolev
open scoped TauCeti.CircleSobolev

namespace Papers.arxiv_2108_11741

open scoped Papers.arxiv_2108_11741

private def wOddAux (A : ℕ → ℝ) (κ α : ℝ) : (n : ℕ) → (∀ m < n, ℝ → ℝ) → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, ih, t =>
    (A (n + 1) / 2) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ α) * κ * t) +
      Real.exp (-(((n + 1 : ℕ) : ℝ) ^ α) * κ * t) *
        ∫ s in (0 : ℝ)..t,
          Real.exp ((((n + 1 : ℕ) : ℝ) ^ α) * κ * s) *
            ∑ l ∈ Finset.Ico (1 : ℕ) (n + 1),
              if hl : 1 ≤ l ∧ l < n + 1 then
                (l : ℝ) * ih l hl.2 s * ((n + 1 - l : ℕ) : ℝ) *
                  ih (n + 1 - l) (by omega) s
              else 0

/-- Recursive Duhamel mode amplitude `w_n(t)` for general odd sine initial coefficients `A`. -/
def wOdd (A : ℕ → ℝ) (κ α : ℝ) (n : ℕ) : ℝ → ℝ :=
  Nat.strongRec (wOddAux A κ α) n

theorem wOdd_zero (A : ℕ → ℝ) (κ α t : ℝ) : wOdd A κ α 0 t = 0 := by
  rw [wOdd, Nat.strongRec_eq]
  rfl

theorem wOdd_succ (A : ℕ → ℝ) (κ α : ℝ) (n : ℕ) (t : ℝ) :
    wOdd A κ α (n + 1) t =
      (A (n + 1) / 2) * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ α) * κ * t) +
        Real.exp (-(((n + 1 : ℕ) : ℝ) ^ α) * κ * t) *
          ∫ s in (0 : ℝ)..t,
            Real.exp ((((n + 1 : ℕ) : ℝ) ^ α) * κ * s) *
              ∑ l ∈ Finset.Ico (1 : ℕ) (n + 1),
                (l : ℝ) * wOdd A κ α l s * ((n + 1 - l : ℕ) : ℝ) *
                  wOdd A κ α (n + 1 - l) s := by
  rw [wOdd, Nat.strongRec_eq]
  dsimp [wOddAux]
  congr 2
  refine intervalIntegral.integral_congr (E := ℝ) fun s _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp [Finset.mem_Ico.1 hl]
  rfl

theorem wOdd_at_zero (A : ℕ → ℝ) (κ α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    wOdd A κ α n 0 = A n / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [wOdd_succ]

private lemma continuous_sum_finset_odd {S : Finset ℕ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ l ∈ S, Continuous (f l)) : Continuous (fun s ↦ ∑ l ∈ S, f l s) := by
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a S ha ihS =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ihS fun l hl ↦ hf l (Finset.mem_insert_of_mem hl))

theorem wOdd_continuous (A : ℕ → ℝ) (κ α : ℝ) :
    ∀ n : ℕ, 1 ≤ n → Continuous (wOdd A κ α n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    let N : ℕ := m + 1
    let integrand : ℝ → ℝ := fun s ↦
      Real.exp (((N : ℝ) ^ α) * κ * s) *
        ∑ l ∈ Finset.Ico (1 : ℕ) N,
          (l : ℝ) * wOdd A κ α l s * ((N - l : ℕ) : ℝ) * wOdd A κ α (N - l) s
    have hint_cont : Continuous integrand := by
      refine Continuous.mul (by fun_prop) (continuous_sum_finset_odd fun l hl ↦ ?_)
      have hl_lt : l < N := (Finset.mem_Ico.1 hl).2
      have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
      have hm_lt : N - l < N := by omega
      have hm_ge : 1 ≤ N - l := by omega
      exact (((continuous_const.mul (ih l hl_lt hl_ge)).mul continuous_const).mul
        (ih (N - l) hm_lt hm_ge))
    have heq : wOdd A κ α N = fun t ↦
        (A N / 2) * Real.exp (-((N : ℝ) ^ α) * κ * t) +
          Real.exp (-((N : ℝ) ^ α) * κ * t) * ∫ s in (0 : ℝ)..t, integrand s :=
      funext (wOdd_succ A κ α m)
    rw [heq]
    exact (continuous_const.mul (by fun_prop)).add
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-((N : ℝ) ^ α) * κ * t)).mul
        (intervalIntegral.continuous_primitive (fun a b ↦ hint_cont.intervalIntegrable a b) 0))

/-- Time derivative expression for `wOdd A κ α n t`. -/
@[expose] def wOddDeriv (A : ℕ → ℝ) (κ α : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ l ∈ Finset.Ico (1 : ℕ) n,
      (l : ℝ) * wOdd A κ α l t * ((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) t -
    κ * ((n : ℝ) ^ α) * wOdd A κ α n t

theorem wOdd_hasDerivAt (A : ℕ → ℝ) (κ α : ℝ) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    HasDerivAt (wOdd A κ α n) (wOddDeriv A κ α n t) t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let N : ℕ := m + 1
  let lam : ℝ := ((N : ℝ) ^ α) * κ
  let sumTerm : ℝ → ℝ := fun s ↦
    ∑ l ∈ Finset.Ico (1 : ℕ) N,
      (l : ℝ) * wOdd A κ α l s * ((N - l : ℕ) : ℝ) * wOdd A κ α (N - l) s
  let integrand : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * sumTerm s
  have hint_cont : Continuous integrand := by
    refine Continuous.mul (by fun_prop) (continuous_sum_finset_odd fun l hl ↦ ?_)
    have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
    have hl_lt : l < N := (Finset.mem_Ico.1 hl).2
    have hm_ge : 1 ≤ N - l := by omega
    exact (((continuous_const.mul (wOdd_continuous A κ α l hl_ge)).mul
      continuous_const).mul (wOdd_continuous A κ α (N - l) hm_ge))
  have h_int_deriv : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, integrand s) (integrand t) t :=
    intervalIntegral.integral_hasDerivAt_right (hint_cont.intervalIntegrable 0 t)
      (hint_cont.stronglyMeasurableAtFilter _ _) hint_cont.continuousAt
  have h_exp_deriv : HasDerivAt (fun r ↦ Real.exp (-lam * r))
      (Real.exp (-lam * t) * (-lam)) t := by
    have hlin : HasDerivAt (fun r : ℝ ↦ -lam * r) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    simpa [mul_comm] using hlin.exp
  have heq : wOdd A κ α N = fun r ↦
      (A N / 2) * Real.exp (-lam * r) +
        Real.exp (-lam * r) * ∫ s in (0 : ℝ)..r, integrand s := by
    ext r
    dsimp [integrand, sumTerm, lam, N]
    rw [wOdd_succ]
    simp only [mul_assoc, neg_mul]
  rw [heq]
  have h1 : HasDerivAt (fun r ↦ (A N / 2) * Real.exp (-lam * r))
      ((A N / 2) * (Real.exp (-lam * t) * (-lam))) t :=
    h_exp_deriv.const_mul (A N / 2)
  have h2 := h_exp_deriv.mul h_int_deriv
  have hsum := h1.add h2
  have hderiv_eq : (A N / 2) * (Real.exp (-lam * t) * (-lam)) +
      ((Real.exp (-lam * t) * (-lam)) * (∫ s in (0 : ℝ)..t, integrand s) +
        Real.exp (-lam * t) * integrand t) = wOddDeriv A κ α N t := by
    dsimp [integrand, sumTerm, lam, wOddDeriv, N]
    rw [wOdd_succ]
    have hexp_cancel : Real.exp (-((((m + 1 : ℕ) : ℝ) ^ α) * κ) * t) *
        Real.exp ((((m + 1 : ℕ) : ℝ) ^ α) * κ * t) = 1 := by
      rw [← Real.exp_add]
      have : -((((m + 1 : ℕ) : ℝ) ^ α) * κ) * t +
          (((m + 1 : ℕ) : ℝ) ^ α) * κ * t = 0 := by ring
      rw [this, Real.exp_zero]
    calc (A (m + 1) / 2) * (Real.exp (-((((m + 1 : ℕ) : ℝ) ^ α) * κ) * t) *
            -((((m + 1 : ℕ) : ℝ) ^ α) * κ)) +
          ((Real.exp (-((((m + 1 : ℕ) : ℝ) ^ α) * κ) * t) *
              -((((m + 1 : ℕ) : ℝ) ^ α) * κ)) *
              (∫ s in (0 : ℝ)..t,
                Real.exp ((((m + 1 : ℕ) : ℝ) ^ α) * κ * s) * sumTerm s) +
            Real.exp (-((((m + 1 : ℕ) : ℝ) ^ α) * κ) * t) *
              (Real.exp ((((m + 1 : ℕ) : ℝ) ^ α) * κ * t) * sumTerm t))
        = (Real.exp (-((((m + 1 : ℕ) : ℝ) ^ α) * κ) * t) *
            Real.exp ((((m + 1 : ℕ) : ℝ) ^ α) * κ * t)) * sumTerm t -
          κ * (((m + 1 : ℕ) : ℝ) ^ α) *
            ((A (m + 1) / 2) * Real.exp (-((((m + 1 : ℕ) : ℝ) ^ α) * κ) * t) +
              Real.exp (-((((m + 1 : ℕ) : ℝ) ^ α) * κ) * t) *
                ∫ s in (0 : ℝ)..t,
                  Real.exp ((((m + 1 : ℕ) : ℝ) ^ α) * κ * s) * sumTerm s) := by ring
      _ = sumTerm t - κ * (((m + 1 : ℕ) : ℝ) ^ α) *
            ((A (m + 1) / 2) * Real.exp (-(((m + 1 : ℕ) : ℝ) ^ α) * κ * t) +
              Real.exp (-(((m + 1 : ℕ) : ℝ) ^ α) * κ * t) *
                ∫ s in (0 : ℝ)..t,
                  Real.exp ((((m + 1 : ℕ) : ℝ) ^ α) * κ * s) * sumTerm s) := by
          rw [hexp_cancel, one_mul]
          congr 5 <;> ring
  rwa [hderiv_eq] at hsum

private lemma sum_inv_sq_le_two_sub {N : ℕ} (hN : 1 ≤ N) :
    ∑ l ∈ Finset.Ico (1 : ℕ) (N + 1), (1 : ℝ) / ((l : ℝ) ^ 2) ≤ 2 - 1 / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hstep : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ hk_pos.ne' (by positivity), one_mul, mul_one,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private lemma sum_inv_sq_mul_sub_sq_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ l ∈ Finset.Ico (1 : ℕ) n,
        (1 : ℝ) / ((l : ℝ) ^ 2 * ((n - l : ℕ) : ℝ) ^ 2) ≤ 8 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hterm : ∀ l ∈ Finset.Ico (1 : ℕ) n,
      (1 : ℝ) / ((l : ℝ) ^ 2 * ((n - l : ℕ) : ℝ) ^ 2) ≤
        (2 / (n : ℝ) ^ 2) * (1 / (l : ℝ) ^ 2 + 1 / ((n - l : ℕ) : ℝ) ^ 2) := by
    intro l hl
    have hl1 : 1 ≤ l := (Finset.mem_Ico.1 hl).1
    have hln : l < n := (Finset.mem_Ico.1 hl).2
    have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl1
    have hml_pos : (0 : ℝ) < ((n - l : ℕ) : ℝ) := by
      have : 1 ≤ n - l := by omega
      exact_mod_cast this
    have hsum_eq : (l : ℝ) + ((n - l : ℕ) : ℝ) = (n : ℝ) := by
      have : l + (n - l) = n := by omega
      exact_mod_cast this
    have hfrac : (1 : ℝ) / ((l : ℝ) * ((n - l : ℕ) : ℝ)) =
        (1 / (n : ℝ)) * (1 / (l : ℝ) + 1 / ((n - l : ℕ) : ℝ)) := by
      field_simp [hn_pos.ne', hl_pos.ne', hml_pos.ne']
      linarith [hsum_eq]
    have hsq : (1 : ℝ) / ((l : ℝ) ^ 2 * ((n - l : ℕ) : ℝ) ^ 2) =
        ((1 : ℝ) / ((l : ℝ) * ((n - l : ℕ) : ℝ))) ^ 2 := by ring
    rw [hsq, hfrac, mul_pow]
    have h2 : (1 / (l : ℝ) + 1 / ((n - l : ℕ) : ℝ)) ^ 2 ≤
        2 * (1 / (l : ℝ) ^ 2 + 1 / ((n - l : ℕ) : ℝ) ^ 2) := by
      rw [← one_div_pow (l : ℝ), ← one_div_pow ((n - l : ℕ) : ℝ)]
      nlinarith [sq_nonneg (1 / (l : ℝ) - 1 / ((n - l : ℕ) : ℝ))]
    calc (1 / (n : ℝ)) ^ 2 * (1 / (l : ℝ) + 1 / ((n - l : ℕ) : ℝ)) ^ 2
        ≤ (1 / (n : ℝ)) ^ 2 * (2 * (1 / (l : ℝ) ^ 2 + 1 / ((n - l : ℕ) : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 / (n : ℝ) ^ 2) * (1 / (l : ℝ) ^ 2 + 1 / ((n - l : ℕ) : ℝ) ^ 2) := by ring
  have hreflect : ∑ l ∈ Finset.Ico (1 : ℕ) n, (1 : ℝ) / ((n - l : ℕ) : ℝ) ^ 2 =
      ∑ l ∈ Finset.Ico (1 : ℕ) n, (1 : ℝ) / (l : ℝ) ^ 2 := by
    refine Finset.sum_bij' (fun l _ ↦ n - l) (fun l _ ↦ n - l) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_Ico] at hl ⊢
      omega
    · intro l hl
      rw [Finset.mem_Ico] at hl ⊢
      omega
    · intro l hl
      rw [Finset.mem_Ico] at hl
      omega
    · intro l hl
      rw [Finset.mem_Ico] at hl
      omega
    · intro l _
      rfl
  have hbound : ∑ l ∈ Finset.Ico (1 : ℕ) n, (1 : ℝ) / (l : ℝ) ^ 2 ≤ 2 := by
    have h1 : 1 ≤ n - 1 := by omega
    have hle := sum_inv_sq_le_two_sub h1
    rw [show (n - 1) + 1 = n by omega] at hle
    have hnonneg : (0 : ℝ) ≤ 1 / ((n - 1 : ℕ) : ℝ) := by positivity
    linarith
  calc ∑ l ∈ Finset.Ico (1 : ℕ) n, (1 : ℝ) / ((l : ℝ) ^ 2 * ((n - l : ℕ) : ℝ) ^ 2)
      ≤ ∑ l ∈ Finset.Ico (1 : ℕ) n,
          (2 / (n : ℝ) ^ 2) * (1 / (l : ℝ) ^ 2 + 1 / ((n - l : ℕ) : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (2 / (n : ℝ) ^ 2) *
          (∑ l ∈ Finset.Ico (1 : ℕ) n, (1 / (l : ℝ) ^ 2 + 1 / ((n - l : ℕ) : ℝ) ^ 2)) := by
        rw [← Finset.mul_sum]
    _ = (2 / (n : ℝ) ^ 2) *
          ((∑ l ∈ Finset.Ico (1 : ℕ) n, (1 : ℝ) / (l : ℝ) ^ 2) +
            (∑ l ∈ Finset.Ico (1 : ℕ) n, (1 : ℝ) / ((n - l : ℕ) : ℝ) ^ 2)) := by
        rw [Finset.sum_add_distrib]
    _ = (2 / (n : ℝ) ^ 2) * (2 * ∑ l ∈ Finset.Ico (1 : ℕ) n, (1 : ℝ) / (l : ℝ) ^ 2) := by
        rw [hreflect, two_mul]
    _ ≤ (2 / (n : ℝ) ^ 2) * (2 * 2) := by gcongr
    _ = 8 / (n : ℝ) ^ 2 := by ring

private lemma mul_abs_wOdd_le {A : ℕ → ℝ} {κ α M₀ R : ℝ}
    (hκ : 0 ≤ κ) (hM₀ : 0 < M₀) (hR : 0 ≤ R)
    (hA : ∀ n : ℕ, 1 ≤ n → |A n / 2| ≤ M₀ * R ^ n / (n : ℝ) ^ 3) :
    ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 ≤ t →
      (n : ℝ) * |wOdd A κ α n t| ≤
        (M₀ / (n : ℝ) ^ 2) * R ^ n * Real.exp (8 * M₀ * (n : ℝ) * t) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn t ht
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    let N : ℕ := m + 1
    have hN1 : 1 ≤ N := by omega
    have hN_pos : (0 : ℝ) < N := by positivity
    rw [wOdd_succ]
    have hinit : (N : ℝ) * |(A N / 2) * Real.exp (-((N : ℝ) ^ α) * κ * t)| ≤
        (M₀ / (N : ℝ) ^ 2) * R ^ N := by
      have hexp : Real.exp (-((N : ℝ) ^ α) * κ * t) ≤ 1 := by
        refine Real.exp_le_one_iff.2 ?_
        have hnn : 0 ≤ ((N : ℝ) ^ α) * κ * t :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) α) hκ) ht
        linarith
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc (N : ℝ) * (|A N / 2| * Real.exp (-((N : ℝ) ^ α) * κ * t))
          ≤ (N : ℝ) * (|A N / 2| * 1) := by gcongr
        _ = (N : ℝ) * |A N / 2| := by ring
        _ ≤ (N : ℝ) * (M₀ * R ^ N / (N : ℝ) ^ 3) := by gcongr; exact hA N hN1
        _ = (M₀ / (N : ℝ) ^ 2) * R ^ N := by field_simp [hN_pos.ne']
    let sumTerm : ℝ → ℝ := fun s ↦
      ∑ l ∈ Finset.Ico (1 : ℕ) N,
        (l : ℝ) * wOdd A κ α l s * ((N - l : ℕ) : ℝ) * wOdd A κ α (N - l) s
    have hsum_cont : Continuous sumTerm := by
      refine continuous_sum_finset_odd fun l hl ↦ ?_
      have hl1 : 1 ≤ l := (Finset.mem_Ico.1 hl).1
      have hln : l < N := (Finset.mem_Ico.1 hl).2
      exact (((continuous_const.mul (wOdd_continuous A κ α l hl1)).mul continuous_const).mul
        (wOdd_continuous A κ α (N - l) (by omega)))
    have hint_cont : Continuous fun s ↦ Real.exp (((N : ℝ) ^ α) * κ * s) * sumTerm s :=
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (((N : ℝ) ^ α) * κ * s)).mul hsum_cont)
    have htri : |Real.exp (-((N : ℝ) ^ α) * κ * t) *
          ∫ s in (0 : ℝ)..t, Real.exp (((N : ℝ) ^ α) * κ * s) * sumTerm s| ≤
        ∫ s in (0 : ℝ)..t,
          Real.exp (((N : ℝ) ^ α) * κ * (s - t)) * |sumTerm s| := by
      have hrew : Real.exp (-((N : ℝ) ^ α) * κ * t) *
            ∫ s in (0 : ℝ)..t, Real.exp (((N : ℝ) ^ α) * κ * s) * sumTerm s =
          ∫ s in (0 : ℝ)..t,
            Real.exp (((N : ℝ) ^ α) * κ * (s - t)) * sumTerm s := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [hrew]
      have hnorm : ‖∫ s in (0 : ℝ)..t, Real.exp (((N : ℝ) ^ α) * κ * (s - t)) * sumTerm s‖ ≤
          ∫ s in (0 : ℝ)..t, ‖Real.exp (((N : ℝ) ^ α) * κ * (s - t)) * sumTerm s‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
      refine hnorm.trans_eq ?_
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t,
        Real.exp (((N : ℝ) ^ α) * κ * (s - t)) * |sumTerm s| ≤
          (8 * M₀ ^ 2 * R ^ N / (N : ℝ) ^ 2) * Real.exp (8 * M₀ * (N : ℝ) * s) := by
      intro s hs
      have hexp_le : Real.exp (((N : ℝ) ^ α) * κ * (s - t)) ≤ 1 := by
        refine Real.exp_le_one_iff.2 ?_
        have : s - t ≤ 0 := by linarith [hs.2]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) α) hκ) this
      rcases le_or_gt N 1 with hN_le1 | hN2
      · have hIco : Finset.Ico (1 : ℕ) N = ∅ := Finset.Ico_eq_empty_of_le hN_le1
        simp only [sumTerm, hIco, Finset.sum_empty, abs_zero, mul_zero]
        positivity
      · have hsum_le : |sumTerm s| ≤
            (8 * M₀ ^ 2 * R ^ N / (N : ℝ) ^ 2) * Real.exp (8 * M₀ * (N : ℝ) * s) := by
          have h1 : |sumTerm s| ≤ ∑ l ∈ Finset.Ico (1 : ℕ) N,
              ((l : ℝ) * |wOdd A κ α l s|) * (((N - l : ℕ) : ℝ) * |wOdd A κ α (N - l) s|) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
            simp only [abs_mul, Nat.abs_cast]
            exact le_of_eq (by ring)
          have h2 : ∑ l ∈ Finset.Ico (1 : ℕ) N,
                ((l : ℝ) * |wOdd A κ α l s|) * (((N - l : ℕ) : ℝ) * |wOdd A κ α (N - l) s|) ≤
              ∑ l ∈ Finset.Ico (1 : ℕ) N,
                ((M₀ / (l : ℝ) ^ 2) * R ^ l * Real.exp (8 * M₀ * (l : ℝ) * s)) *
                ((M₀ / ((N - l : ℕ) : ℝ) ^ 2) * R ^ (N - l) *
                  Real.exp (8 * M₀ * ((N - l : ℕ) : ℝ) * s)) := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            have hl1 : 1 ≤ l := (Finset.mem_Ico.1 hl).1
            have hln : l < N := (Finset.mem_Ico.1 hl).2
            exact mul_le_mul (ih l hln hl1 s hs.1) (ih (N - l) (by omega) (by omega) s hs.1)
              (by positivity) (by positivity)
          have h3 : ∑ l ∈ Finset.Ico (1 : ℕ) N,
                ((M₀ / (l : ℝ) ^ 2) * R ^ l * Real.exp (8 * M₀ * (l : ℝ) * s)) *
                ((M₀ / ((N - l : ℕ) : ℝ) ^ 2) * R ^ (N - l) *
                  Real.exp (8 * M₀ * ((N - l : ℕ) : ℝ) * s)) =
              (M₀ ^ 2 * R ^ N * Real.exp (8 * M₀ * (N : ℝ) * s)) *
                ∑ l ∈ Finset.Ico (1 : ℕ) N,
                  (1 : ℝ) / ((l : ℝ) ^ 2 * ((N - l : ℕ) : ℝ) ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            have hln : l < N := (Finset.mem_Ico.1 hl).2
            have hpow : R ^ l * R ^ (N - l) = R ^ N := by
              rw [← pow_add, Nat.add_sub_of_le hln.le]
            have hexp : Real.exp (8 * M₀ * (l : ℝ) * s) *
                  Real.exp (8 * M₀ * ((N - l : ℕ) : ℝ) * s) =
                Real.exp (8 * M₀ * (N : ℝ) * s) := by
              rw [← Real.exp_add]
              congr 1
              have hcast : (l : ℝ) + ((N - l : ℕ) : ℝ) = (N : ℝ) := by
                exact_mod_cast Nat.add_sub_of_le hln.le
              calc 8 * M₀ * (l : ℝ) * s + 8 * M₀ * ((N - l : ℕ) : ℝ) * s
                  = 8 * M₀ * ((l : ℝ) + ((N - l : ℕ) : ℝ)) * s := by ring
                _ = 8 * M₀ * (N : ℝ) * s := by rw [hcast]
            calc ((M₀ / (l : ℝ) ^ 2) * R ^ l * Real.exp (8 * M₀ * (l : ℝ) * s)) *
                  ((M₀ / ((N - l : ℕ) : ℝ) ^ 2) * R ^ (N - l) *
                    Real.exp (8 * M₀ * ((N - l : ℕ) : ℝ) * s))
                = (M₀ ^ 2 * (R ^ l * R ^ (N - l)) *
                    (Real.exp (8 * M₀ * (l : ℝ) * s) *
                      Real.exp (8 * M₀ * ((N - l : ℕ) : ℝ) * s))) *
                    (1 / ((l : ℝ) ^ 2 * ((N - l : ℕ) : ℝ) ^ 2)) := by ring
              _ = (M₀ ^ 2 * R ^ N * Real.exp (8 * M₀ * (N : ℝ) * s)) *
                    (1 / ((l : ℝ) ^ 2 * ((N - l : ℕ) : ℝ) ^ 2)) := by rw [hpow, hexp]
          have h4 := sum_inv_sq_mul_sub_sq_le hN2
          calc |sumTerm s|
              ≤ (M₀ ^ 2 * R ^ N * Real.exp (8 * M₀ * (N : ℝ) * s)) *
                  ∑ l ∈ Finset.Ico (1 : ℕ) N,
                    (1 : ℝ) / ((l : ℝ) ^ 2 * ((N - l : ℕ) : ℝ) ^ 2) := h1.trans (h2.trans_eq h3)
            _ ≤ (M₀ ^ 2 * R ^ N * Real.exp (8 * M₀ * (N : ℝ) * s)) * (8 / (N : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = (8 * M₀ ^ 2 * R ^ N / (N : ℝ) ^ 2) * Real.exp (8 * M₀ * (N : ℝ) * s) := by ring
        calc Real.exp (((N : ℝ) ^ α) * κ * (s - t)) * |sumTerm s|
            ≤ 1 * |sumTerm s| := mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
          _ = |sumTerm s| := one_mul _
          _ ≤ (8 * M₀ ^ 2 * R ^ N / (N : ℝ) ^ 2) * Real.exp (8 * M₀ * (N : ℝ) * s) := hsum_le
    have hint_le : ∫ s in (0 : ℝ)..t,
          Real.exp (((N : ℝ) ^ α) * κ * (s - t)) * |sumTerm s| ≤
        ∫ s in (0 : ℝ)..t,
          (8 * M₀ ^ 2 * R ^ N / (N : ℝ) ^ 2) * Real.exp (8 * M₀ * (N : ℝ) * s) := by
      refine intervalIntegral.integral_mono_on ht ?_ ?_ hpt
      · exact ((by fun_prop : Continuous fun s ↦
          Real.exp (((N : ℝ) ^ α) * κ * (s - t))).mul hsum_cont.abs).intervalIntegrable 0 t
      · exact (continuous_const.mul (by fun_prop)).intervalIntegrable 0 t
    have hint_eval : ∫ s in (0 : ℝ)..t, Real.exp (8 * M₀ * (N : ℝ) * s) =
        (Real.exp (8 * M₀ * (N : ℝ) * t) - 1) / (8 * M₀ * (N : ℝ)) := by
      let c : ℝ := 8 * M₀ * (N : ℝ)
      have hc : c ≠ 0 := by positivity
      have hderiv : ∀ s ∈ Set.uIcc 0 t,
          HasDerivAt (fun x ↦ Real.exp (c * x) / c) (Real.exp (c * s)) s := by
        intro s _
        have h1 : HasDerivAt (fun x : ℝ ↦ c * x) c s := by
          simpa using (hasDerivAt_id s).const_mul c
        have h2 := h1.exp.div_const c
        convert h2 using 1
        field_simp [hc]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (8 * M₀ * (N : ℝ) * s)).intervalIntegrable
          0 t)]
      simp only [mul_zero, Real.exp_zero, c]
      ring
    have hnonlin : (N : ℝ) * |Real.exp (-((N : ℝ) ^ α) * κ * t) *
          ∫ s in (0 : ℝ)..t, Real.exp (((N : ℝ) ^ α) * κ * s) * sumTerm s| ≤
        (M₀ / (N : ℝ) ^ 2) * R ^ N * (Real.exp (8 * M₀ * (N : ℝ) * t) - 1) := by
      calc (N : ℝ) * |Real.exp (-((N : ℝ) ^ α) * κ * t) *
            ∫ s in (0 : ℝ)..t, Real.exp (((N : ℝ) ^ α) * κ * s) * sumTerm s|
          ≤ (N : ℝ) * ∫ s in (0 : ℝ)..t,
              Real.exp (((N : ℝ) ^ α) * κ * (s - t)) * |sumTerm s| := by gcongr
        _ ≤ (N : ℝ) * ∫ s in (0 : ℝ)..t,
              (8 * M₀ ^ 2 * R ^ N / (N : ℝ) ^ 2) * Real.exp (8 * M₀ * (N : ℝ) * s) := by gcongr
        _ = (N : ℝ) * ((8 * M₀ ^ 2 * R ^ N / (N : ℝ) ^ 2) *
              ∫ s in (0 : ℝ)..t, Real.exp (8 * M₀ * (N : ℝ) * s)) := by
            rw [intervalIntegral.integral_const_mul]
        _ = (N : ℝ) * ((8 * M₀ ^ 2 * R ^ N / (N : ℝ) ^ 2) *
              ((Real.exp (8 * M₀ * (N : ℝ) * t) - 1) / (8 * M₀ * (N : ℝ)))) := by rw [hint_eval]
        _ = (M₀ / (N : ℝ) ^ 2) * R ^ N * (Real.exp (8 * M₀ * (N : ℝ) * t) - 1) := by
            field_simp [hM₀.ne', hN_pos.ne']
    calc (N : ℝ) * |(A N / 2) * Real.exp (-((N : ℝ) ^ α) * κ * t) +
          Real.exp (-((N : ℝ) ^ α) * κ * t) *
            ∫ s in (0 : ℝ)..t, Real.exp (((N : ℝ) ^ α) * κ * s) * sumTerm s|
        ≤ (N : ℝ) * (|(A N / 2) * Real.exp (-((N : ℝ) ^ α) * κ * t)| +
            |Real.exp (-((N : ℝ) ^ α) * κ * t) *
              ∫ s in (0 : ℝ)..t, Real.exp (((N : ℝ) ^ α) * κ * s) * sumTerm s|) := by
          gcongr; exact abs_add_le _ _
      _ = (N : ℝ) * |(A N / 2) * Real.exp (-((N : ℝ) ^ α) * κ * t)| +
          (N : ℝ) * |Real.exp (-((N : ℝ) ^ α) * κ * t) *
            ∫ s in (0 : ℝ)..t, Real.exp (((N : ℝ) ^ α) * κ * s) * sumTerm s| := by ring
      _ ≤ (M₀ / (N : ℝ) ^ 2) * R ^ N +
          (M₀ / (N : ℝ) ^ 2) * R ^ N * (Real.exp (8 * M₀ * (N : ℝ) * t) - 1) :=
          add_le_add hinit hnonlin
      _ = (M₀ / (N : ℝ) ^ 2) * R ^ N * Real.exp (8 * M₀ * (N : ℝ) * t) := by ring

private lemma abs_wOdd_le_on_Icc {A : ℕ → ℝ} {κ α M₀ R : ℝ}
    (hκ : 0 ≤ κ) (hM₀ : 0 < M₀) (hR0 : 0 < R) (_hR1 : R < 1)
    (hA : ∀ n : ℕ, 1 ≤ n → |A n / 2| ≤ M₀ * R ^ n / (n : ℝ) ^ 3)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (Real.log (1 / R) / (16 * M₀))) :
    (n : ℝ) * |wOdd A κ α n t| ≤ (M₀ / (n : ℝ) ^ 2) * (Real.sqrt R) ^ n := by
  have hbound := mul_abs_wOdd_le (α := α) hκ hM₀ hR0.le hA n hn t ht.1
  have h8 : 8 * M₀ * (n : ℝ) * t ≤ (n : ℝ) * (Real.log (1 / R) / 2) := by
    have ht2 : 8 * M₀ * t ≤ Real.log (1 / R) / 2 := by
      have : t ≤ Real.log (1 / R) / (16 * M₀) := ht.2
      calc 8 * M₀ * t ≤ 8 * M₀ * (Real.log (1 / R) / (16 * M₀)) := by gcongr
        _ = Real.log (1 / R) / 2 := by field_simp [hM₀.ne']; ring
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  have hexp_le : R ^ n * Real.exp (8 * M₀ * (n : ℝ) * t) ≤ (Real.sqrt R) ^ n := by
    have h1 : Real.exp (8 * M₀ * (n : ℝ) * t) ≤ (Real.exp (Real.log (1 / R) / 2)) ^ n := by
      calc Real.exp (8 * M₀ * (n : ℝ) * t)
          ≤ Real.exp ((n : ℝ) * (Real.log (1 / R) / 2)) := Real.exp_le_exp.2 h8
        _ = (Real.exp (Real.log (1 / R) / 2)) ^ n := by rw [Real.exp_nat_mul]
    have h2 : Real.exp (Real.log (1 / R) / 2) = 1 / Real.sqrt R := by
      have hsqrt : Real.exp (Real.log (1 / R) / 2) = Real.sqrt (1 / R) := by
        rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (Real.exp_pos _).le, sq, ← Real.exp_add]
        have hsum : Real.log (1 / R) / 2 + Real.log (1 / R) / 2 = Real.log (1 / R) := by ring
        rw [hsum, Real.exp_log (by positivity)]
      rw [hsqrt, one_div, Real.sqrt_inv, one_div]
    have hbase : R * (1 / Real.sqrt R) = Real.sqrt R := by
      calc R * (1 / Real.sqrt R)
          = (Real.sqrt R * Real.sqrt R) * (1 / Real.sqrt R) := by
            rw [Real.mul_self_sqrt hR0.le]
        _ = Real.sqrt R := by
            rw [one_div, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hR0).ne', mul_one]
    calc R ^ n * Real.exp (8 * M₀ * (n : ℝ) * t)
        ≤ R ^ n * (Real.exp (Real.log (1 / R) / 2)) ^ n :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = R ^ n * (1 / Real.sqrt R) ^ n := by rw [h2]
      _ = (R * (1 / Real.sqrt R)) ^ n := by rw [← mul_pow]
      _ = (Real.sqrt R) ^ n := by rw [hbase]
  calc (n : ℝ) * |wOdd A κ α n t|
      ≤ (M₀ / (n : ℝ) ^ 2) * (R ^ n * Real.exp (8 * M₀ * (n : ℝ) * t)) := by
        linarith [hbound]
    _ ≤ (M₀ / (n : ℝ) ^ 2) * (Real.sqrt R) ^ n :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)

private lemma abs_wOddDeriv_le_on_Icc {A : ℕ → ℝ} {κ α M₀ R : ℝ}
    (hκ : 0 ≤ κ) (hα1 : α ≤ 1) (hM₀ : 0 < M₀) (hR0 : 0 < R) (hR1 : R < 1)
    (hA : ∀ n : ℕ, 1 ≤ n → |A n / 2| ≤ M₀ * R ^ n / (n : ℝ) ^ 3)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (Real.log (1 / R) / (16 * M₀))) :
    |wOddDeriv A κ α n t| ≤ (8 * M₀ ^ 2 + κ * M₀) * (Real.sqrt R) ^ n := by
  let q : ℝ := Real.sqrt R
  have hq0 : 0 < q := Real.sqrt_pos.2 hR0
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsum_le : |∑ l ∈ Finset.Ico (1 : ℕ) n,
        (l : ℝ) * wOdd A κ α l t * ((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) t| ≤
      8 * M₀ ^ 2 * q ^ n := by
    rcases le_or_gt n 1 with hn_le1 | hn2
    · have : n = 1 := by omega
      subst this
      simp only [Finset.Ico_self, Finset.sum_empty, abs_zero]
      positivity
    · have h1 : |∑ l ∈ Finset.Ico (1 : ℕ) n,
          (l : ℝ) * wOdd A κ α l t * ((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) t| ≤
          ∑ l ∈ Finset.Ico (1 : ℕ) n,
            ((l : ℝ) * |wOdd A κ α l t|) * (((n - l : ℕ) : ℝ) * |wOdd A κ α (n - l) t|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
        simp only [abs_mul, Nat.abs_cast]
        exact le_of_eq (by ring)
      have h2 : ∑ l ∈ Finset.Ico (1 : ℕ) n,
            ((l : ℝ) * |wOdd A κ α l t|) * (((n - l : ℕ) : ℝ) * |wOdd A κ α (n - l) t|) ≤
          ∑ l ∈ Finset.Ico (1 : ℕ) n,
            ((M₀ / (l : ℝ) ^ 2) * q ^ l) * ((M₀ / ((n - l : ℕ) : ℝ) ^ 2) * q ^ (n - l)) := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hl1 : 1 ≤ l := (Finset.mem_Ico.1 hl).1
        have hln : l < n := (Finset.mem_Ico.1 hl).2
        exact mul_le_mul (abs_wOdd_le_on_Icc hκ hM₀ hR0 hR1 hA hl1 ht)
          (abs_wOdd_le_on_Icc hκ hM₀ hR0 hR1 hA (by omega) ht) (by positivity) (by positivity)
      have h3 : ∑ l ∈ Finset.Ico (1 : ℕ) n,
            ((M₀ / (l : ℝ) ^ 2) * q ^ l) * ((M₀ / ((n - l : ℕ) : ℝ) ^ 2) * q ^ (n - l)) =
          (M₀ ^ 2 * q ^ n) *
            ∑ l ∈ Finset.Ico (1 : ℕ) n, (1 : ℝ) / ((l : ℝ) ^ 2 * ((n - l : ℕ) : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hln : l < n := (Finset.mem_Ico.1 hl).2
        have hpow : q ^ l * q ^ (n - l) = q ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hln.le]
        calc ((M₀ / (l : ℝ) ^ 2) * q ^ l) * ((M₀ / ((n - l : ℕ) : ℝ) ^ 2) * q ^ (n - l))
            = (M₀ ^ 2 * (q ^ l * q ^ (n - l))) *
                (1 / ((l : ℝ) ^ 2 * ((n - l : ℕ) : ℝ) ^ 2)) := by ring
          _ = (M₀ ^ 2 * q ^ n) * (1 / ((l : ℝ) ^ 2 * ((n - l : ℕ) : ℝ) ^ 2)) := by rw [hpow]
      have h4 := sum_inv_sq_mul_sub_sq_le hn2
      have hinv : (8 : ℝ) / (n : ℝ) ^ 2 ≤ 8 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      calc |∑ l ∈ Finset.Ico (1 : ℕ) n,
            (l : ℝ) * wOdd A κ α l t * ((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) t|
          ≤ (M₀ ^ 2 * q ^ n) * (8 / (n : ℝ) ^ 2) :=
            h1.trans (h2.trans_eq h3 |>.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
        _ ≤ (M₀ ^ 2 * q ^ n) * 8 := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 8 * M₀ ^ 2 * q ^ n := by ring
  have hdiss_le : |κ * ((n : ℝ) ^ α) * wOdd A κ α n t| ≤ κ * M₀ * q ^ n := by
    have hn_rpow : (n : ℝ) ^ α ≤ (n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 hα1
    have hw := abs_wOdd_le_on_Icc (α := α) hκ hM₀ hR0 hR1 hA hn ht
    have hw1 : (n : ℝ) * |wOdd A κ α n t| ≤ M₀ * q ^ n := by
      have : (M₀ / (n : ℝ) ^ 2) * q ^ n ≤ M₀ * q ^ n := by
        have hdiv : M₀ / (n : ℝ) ^ 2 ≤ M₀ := div_le_self hM₀.le (by nlinarith)
        exact mul_le_mul_of_nonneg_right hdiv (by positivity)
      exact hw.trans this
    rw [abs_mul, abs_mul, abs_of_nonneg hκ, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) α)]
    calc κ * ((n : ℝ) ^ α) * |wOdd A κ α n t|
        ≤ κ * (n : ℝ) * |wOdd A κ α n t| := by gcongr
      _ = κ * ((n : ℝ) * |wOdd A κ α n t|) := by ring
      _ ≤ κ * (M₀ * q ^ n) := mul_le_mul_of_nonneg_left hw1 hκ
      _ = κ * M₀ * q ^ n := by ring
  calc |wOddDeriv A κ α n t|
      ≤ |∑ l ∈ Finset.Ico (1 : ℕ) n,
          (l : ℝ) * wOdd A κ α l t * ((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) t| +
        |κ * ((n : ℝ) ^ α) * wOdd A κ α n t| := abs_sub _ _
    _ ≤ 8 * M₀ ^ 2 * q ^ n + κ * M₀ * q ^ n := add_le_add hsum_le hdiss_le
    _ = (8 * M₀ ^ 2 + κ * M₀) * q ^ n := by ring

private lemma abs_wOdd_sub_le_on_Icc {A : ℕ → ℝ} {κ α M₀ R : ℝ}
    (hκ : 0 ≤ κ) (hα1 : α ≤ 1) (hM₀ : 0 < M₀) (hR0 : 0 < R) (hR1 : R < 1)
    (hA : ∀ n : ℕ, 1 ≤ n → |A n / 2| ≤ M₀ * R ^ n / (n : ℝ) ^ 3)
    {n : ℕ} (hn : 1 ≤ n) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (Real.log (1 / R) / (16 * M₀)))
    (ht : t ∈ Set.Icc (0 : ℝ) (Real.log (1 / R) / (16 * M₀))) :
    |wOdd A κ α n s - wOdd A κ α n t| ≤
      ((8 * M₀ ^ 2 + κ * M₀) * (Real.sqrt R) ^ n) * |s - t| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := wOdd A κ α n) (f' := wOddDeriv A κ α n)
    (s := Set.Icc (0 : ℝ) (Real.log (1 / R) / (16 * M₀)))
    (fun x _ ↦ (wOdd_hasDerivAt A κ α hn x).hasDerivWithinAt)
    (fun x hx ↦ by
      simpa [Real.norm_eq_abs] using abs_wOddDeriv_le_on_Icc hκ hα1 hM₀ hR0 hR1 hA hn hx)
    (convex_Icc 0 (Real.log (1 / R) / (16 * M₀))) ht hs
  simpa [Real.norm_eq_abs] using hmvt

private lemma abs_wOddDeriv_sub_le_on_Icc {A : ℕ → ℝ} {κ α M₀ R : ℝ}
    (hκ : 0 ≤ κ) (hα1 : α ≤ 1) (hM₀ : 0 < M₀) (hR0 : 0 < R) (hR1 : R < 1)
    (hA : ∀ n : ℕ, 1 ≤ n → |A n / 2| ≤ M₀ * R ^ n / (n : ℝ) ^ 3)
    {n : ℕ} (hn : 1 ≤ n) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (Real.log (1 / R) / (16 * M₀)))
    (ht : t ∈ Set.Icc (0 : ℝ) (Real.log (1 / R) / (16 * M₀))) :
    |wOddDeriv A κ α n s - wOddDeriv A κ α n t| ≤
      ((2 * M₀ + κ) * (8 * M₀ ^ 2 + κ * M₀) * ((n : ℝ) ^ 3) * (Real.sqrt R) ^ n) * |s - t| := by
  let q : ℝ := Real.sqrt R
  let D : ℝ := 8 * M₀ ^ 2 + κ * M₀
  have hq0 : 0 < q := Real.sqrt_pos.2 hR0
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hD_nonneg : 0 ≤ D := by positivity
  have hdiff_eq : wOddDeriv A κ α n s - wOddDeriv A κ α n t =
      (∑ l ∈ Finset.Ico (1 : ℕ) n,
        ((l : ℝ) * wOdd A κ α l s * ((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) s -
          (l : ℝ) * wOdd A κ α l t * ((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) t)) -
        κ * ((n : ℝ) ^ α) * (wOdd A κ α n s - wOdd A κ α n t) := by
    dsimp [wOddDeriv]
    rw [Finset.sum_sub_distrib]
    ring
  have hsum_diff : |∑ l ∈ Finset.Ico (1 : ℕ) n,
        ((l : ℝ) * wOdd A κ α l s * ((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) s -
          (l : ℝ) * wOdd A κ α l t * ((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) t)| ≤
      (2 * M₀ * D * ((n : ℝ) ^ 3) * q ^ n) * |s - t| := by
    have hterm : ∀ l ∈ Finset.Ico (1 : ℕ) n,
        |(l : ℝ) * wOdd A κ α l s * ((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) s -
          (l : ℝ) * wOdd A κ α l t * ((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) t| ≤
          (2 * M₀ * D * ((n : ℝ) ^ 2) * q ^ n) * |s - t| := by
      intro l hl
      have hl1 : 1 ≤ l := (Finset.mem_Ico.1 hl).1
      have hln : l < n := (Finset.mem_Ico.1 hl).2
      have hm1 : 1 ≤ n - l := by omega
      have hl_le : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hln.le
      have hm_le : ((n - l : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n l
      have hws : ((n - l : ℕ) : ℝ) * |wOdd A κ α (n - l) s| ≤ M₀ * q ^ (n - l) := by
        have h := abs_wOdd_le_on_Icc (α := α) hκ hM₀ hR0 hR1 hA hm1 hs
        have hm1_r : (1 : ℝ) ≤ ((n - l : ℕ) : ℝ) := by exact_mod_cast hm1
        have hdiv : M₀ / ((n - l : ℕ) : ℝ) ^ 2 ≤ M₀ := div_le_self hM₀.le (by nlinarith)
        exact h.trans (mul_le_mul_of_nonneg_right hdiv (by positivity))
      have hwt : (l : ℝ) * |wOdd A κ α l t| ≤ M₀ * q ^ l := by
        have h := abs_wOdd_le_on_Icc (α := α) hκ hM₀ hR0 hR1 hA hl1 ht
        have hl1_r : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
        have hdiv : M₀ / (l : ℝ) ^ 2 ≤ M₀ := div_le_self hM₀.le (by nlinarith)
        exact h.trans (mul_le_mul_of_nonneg_right hdiv (by positivity))
      have hdl := abs_wOdd_sub_le_on_Icc (α := α) hκ hα1 hM₀ hR0 hR1 hA hl1 hs ht
      have hdm := abs_wOdd_sub_le_on_Icc (α := α) hκ hα1 hM₀ hR0 hR1 hA hm1 hs ht
      have hpow : q ^ l * q ^ (n - l) = q ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hln.le]
      have hsplit : (l : ℝ) * wOdd A κ α l s * ((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) s -
            (l : ℝ) * wOdd A κ α l t * ((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) t =
          (l : ℝ) * (wOdd A κ α l s - wOdd A κ α l t) *
              (((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) s) +
            ((l : ℝ) * wOdd A κ α l t) * ((n - l : ℕ) : ℝ) *
              (wOdd A κ α (n - l) s - wOdd A κ α (n - l) t) := by ring
      rw [hsplit]
      have hpart1 : |(l : ℝ) * (wOdd A κ α l s - wOdd A κ α l t) *
            (((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) s)| ≤
          (M₀ * D * ((n : ℝ) ^ 2) * q ^ n) * |s - t| := by
        rw [abs_mul, abs_mul, Nat.abs_cast, abs_mul, Nat.abs_cast]
        calc (l : ℝ) * |wOdd A κ α l s - wOdd A κ α l t| *
              (((n - l : ℕ) : ℝ) * |wOdd A κ α (n - l) s|)
            ≤ (n : ℝ) * (D * q ^ l * |s - t|) * (M₀ * q ^ (n - l)) := by
              refine mul_le_mul (mul_le_mul hl_le hdl (abs_nonneg _) (by positivity)) hws
                (by positivity) (by positivity)
          _ = M₀ * D * (n : ℝ) * (q ^ l * q ^ (n - l)) * |s - t| := by ring
          _ = M₀ * D * (n : ℝ) * q ^ n * |s - t| := by rw [hpow]
          _ ≤ M₀ * D * ((n : ℝ) ^ 2) * q ^ n * |s - t| := by
              have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
              gcongr
      have hpart2 : |((l : ℝ) * wOdd A κ α l t) * ((n - l : ℕ) : ℝ) *
            (wOdd A κ α (n - l) s - wOdd A κ α (n - l) t)| ≤
          (M₀ * D * ((n : ℝ) ^ 2) * q ^ n) * |s - t| := by
        rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
        calc (l : ℝ) * |wOdd A κ α l t| * ((n - l : ℕ) : ℝ) *
              |wOdd A κ α (n - l) s - wOdd A κ α (n - l) t|
            ≤ (M₀ * q ^ l) * (n : ℝ) * (D * q ^ (n - l) * |s - t|) := by
              refine mul_le_mul (mul_le_mul hwt hm_le (by positivity) (by positivity)) hdm
                (abs_nonneg _) (by positivity)
          _ = M₀ * D * (n : ℝ) * (q ^ l * q ^ (n - l)) * |s - t| := by ring
          _ = M₀ * D * (n : ℝ) * q ^ n * |s - t| := by rw [hpow]
          _ ≤ M₀ * D * ((n : ℝ) ^ 2) * q ^ n * |s - t| := by
              have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
              gcongr
      calc |(l : ℝ) * (wOdd A κ α l s - wOdd A κ α l t) *
              (((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) s) +
            ((l : ℝ) * wOdd A κ α l t) * ((n - l : ℕ) : ℝ) *
              (wOdd A κ α (n - l) s - wOdd A κ α (n - l) t)|
          ≤ |(l : ℝ) * (wOdd A κ α l s - wOdd A κ α l t) *
              (((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) s)| +
            |((l : ℝ) * wOdd A κ α l t) * ((n - l : ℕ) : ℝ) *
              (wOdd A κ α (n - l) s - wOdd A κ α (n - l) t)| := abs_add_le _ _
        _ ≤ (M₀ * D * ((n : ℝ) ^ 2) * q ^ n) * |s - t| +
              (M₀ * D * ((n : ℝ) ^ 2) * q ^ n) * |s - t| := add_le_add hpart1 hpart2
        _ = (2 * M₀ * D * ((n : ℝ) ^ 2) * q ^ n) * |s - t| := by ring
    calc |∑ l ∈ Finset.Ico (1 : ℕ) n,
          ((l : ℝ) * wOdd A κ α l s * ((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) s -
            (l : ℝ) * wOdd A κ α l t * ((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) t)|
        ≤ ∑ l ∈ Finset.Ico (1 : ℕ) n,
            |(l : ℝ) * wOdd A κ α l s * ((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) s -
              (l : ℝ) * wOdd A κ α l t * ((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l ∈ Finset.Ico (1 : ℕ) n, (2 * M₀ * D * ((n : ℝ) ^ 2) * q ^ n) * |s - t| :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Ico (1 : ℕ) n).card : ℝ) * ((2 * M₀ * D * ((n : ℝ) ^ 2) * q ^ n) * |s - t|) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((2 * M₀ * D * ((n : ℝ) ^ 2) * q ^ n) * |s - t|) := by
          gcongr
          rw [Nat.card_Ico]
          exact_mod_cast Nat.sub_le n 1
      _ = (2 * M₀ * D * ((n : ℝ) ^ 3) * q ^ n) * |s - t| := by ring
  have hdiss_diff : |κ * ((n : ℝ) ^ α) * (wOdd A κ α n s - wOdd A κ α n t)| ≤
      (κ * D * ((n : ℝ) ^ 3) * q ^ n) * |s - t| := by
    have hn_rpow : (n : ℝ) ^ α ≤ (n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 hα1
    have hn_le3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
      have : (n : ℝ) ^ 2 ≥ 1 := by nlinarith
      nlinarith
    have hdiff := abs_wOdd_sub_le_on_Icc (α := α) hκ hα1 hM₀ hR0 hR1 hA hn hs ht
    rw [abs_mul, abs_mul, abs_of_nonneg hκ, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) α)]
    calc κ * ((n : ℝ) ^ α) * |wOdd A κ α n s - wOdd A κ α n t|
        ≤ κ * ((n : ℝ) ^ 3) * (D * q ^ n * |s - t|) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hn_rpow.trans hn_le3) hκ) hdiff
            (abs_nonneg _) (by positivity)
      _ = (κ * D * ((n : ℝ) ^ 3) * q ^ n) * |s - t| := by ring
  rw [hdiff_eq]
  calc |(∑ l ∈ Finset.Ico (1 : ℕ) n,
          ((l : ℝ) * wOdd A κ α l s * ((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) s -
            (l : ℝ) * wOdd A κ α l t * ((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) t)) -
        κ * ((n : ℝ) ^ α) * (wOdd A κ α n s - wOdd A κ α n t)|
      ≤ |∑ l ∈ Finset.Ico (1 : ℕ) n,
          ((l : ℝ) * wOdd A κ α l s * ((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) s -
            (l : ℝ) * wOdd A κ α l t * ((n - l : ℕ) : ℝ) * wOdd A κ α (n - l) t)| +
        |κ * ((n : ℝ) ^ α) * (wOdd A κ α n s - wOdd A κ α n t)| := abs_sub _ _
    _ ≤ (2 * M₀ * D * ((n : ℝ) ^ 3) * q ^ n) * |s - t| +
          (κ * D * ((n : ℝ) ^ 3) * q ^ n) * |s - t| := add_le_add hsum_diff hdiss_diff
    _ = ((2 * M₀ + κ) * D * ((n : ℝ) ^ 3) * q ^ n) * |s - t| := by ring

private lemma abs_wOdd_taylor_rem_le_on_Icc {A : ℕ → ℝ} {κ α M₀ R : ℝ}
    (hκ : 0 ≤ κ) (hα1 : α ≤ 1) (hM₀ : 0 < M₀) (hR0 : 0 < R) (hR1 : R < 1)
    (hA : ∀ n : ℕ, 1 ≤ n → |A n / 2| ≤ M₀ * R ^ n / (n : ℝ) ^ 3)
    {n : ℕ} (hn : 1 ≤ n) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (Real.log (1 / R) / (16 * M₀)))
    (ht : t ∈ Set.Icc (0 : ℝ) (Real.log (1 / R) / (16 * M₀))) :
    |wOdd A κ α n s - wOdd A κ α n t - (s - t) * wOddDeriv A κ α n t| ≤
      ((2 * M₀ + κ) * (8 * M₀ ^ 2 + κ * M₀) * ((n : ℝ) ^ 3) * (Real.sqrt R) ^ n) * |s - t| ^ 2 := by
  let C : ℝ := (2 * M₀ + κ) * (8 * M₀ ^ 2 + κ * M₀) * ((n : ℝ) ^ 3) * (Real.sqrt R) ^ n
  let K : ℝ := C * |s - t|
  let g : ℝ → ℝ := fun r ↦ wOdd A κ α n r - r * wOddDeriv A κ α n t
  have huIcc_sub : Set.uIcc t s ⊆ Set.Icc (0 : ℝ) (Real.log (1 / R) / (16 * M₀)) :=
    Set.uIcc_subset_Icc ht hs
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun r ↦ wOddDeriv A κ α n r - wOddDeriv A κ α n t)
    (s := Set.uIcc t s) (C := K)
    (fun r _ ↦ by
      have hd : HasDerivAt g (wOddDeriv A κ α n r - wOddDeriv A κ α n t) r :=
        (wOdd_hasDerivAt A κ α hn r).sub
          (((hasDerivAt_id r).mul_const (wOddDeriv A κ α n t)).congr_deriv (one_mul _))
      exact hd.hasDerivWithinAt)
    (fun r hr ↦ by
      rw [Real.norm_eq_abs]
      have hr_abs : |r - t| ≤ |s - t| := by
        rcases le_total t s with hts | hst
        · rw [Set.uIcc_of_le hts] at hr
          rw [abs_of_nonneg (sub_nonneg.2 hr.1), abs_of_nonneg (sub_nonneg.2 hts)]
          linarith [hr.2]
        · rw [Set.uIcc_of_ge hst] at hr
          rw [abs_of_nonpos (sub_nonpos.2 hr.2), abs_of_nonpos (sub_nonpos.2 hst)]
          linarith [hr.1]
      have hsub_le := abs_wOddDeriv_sub_le_on_Icc hκ hα1 hM₀ hR0 hR1 hA hn (huIcc_sub hr) ht
      have hC_nonneg : 0 ≤ C := by positivity
      calc |wOddDeriv A κ α n r - wOddDeriv A κ α n t|
          ≤ C * |r - t| := hsub_le
        _ ≤ C * |s - t| := by gcongr)
    (convex_uIcc t s) (Set.left_mem_uIcc) (Set.right_mem_uIcc)
  have hdiff_eq : g s - g t = wOdd A κ α n s - wOdd A κ α n t - (s - t) * wOddDeriv A κ α n t := by
    dsimp [g]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff_eq] at hmvt
  calc |wOdd A κ α n s - wOdd A κ α n t - (s - t) * wOddDeriv A κ α n t|
      ≤ K * |s - t| := hmvt
    _ = C * |s - t| ^ 2 := by dsimp [K]; ring

private lemma summable_weight_natCast_pow_mul_rpow (p d : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℤ ↦ weight (p : ℝ) k * ((k.natAbs : ℝ) ^ d) * r ^ k.natAbs := by
  let q : ℝ := (1 + r) / 2
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hnat : Summable fun n : ℕ ↦ ((1 + (n : ℝ)) ^ p) * ((n : ℝ) ^ d) * r ^ n := by
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · have h0 : Summable fun n : ℕ ↦
          if n = 0 then ((1 + (0 : ℝ)) ^ p) * ((0 : ℝ) ^ d) * (1 : ℝ) else 0 :=
        summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
          have hne : n ≠ 0 := by simpa using hn
          simp [hne]
      refine h0.congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp [hn0]
    · have htend : Tendsto (fun n : ℕ ↦ ((1 + (n : ℝ)) ^ p) * ((n : ℝ) ^ d) * (r / q) ^ n)
          atTop (𝓝 0) := by
        have hdom_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (p + d) * (r / q) ^ n) atTop (𝓝 0) :=
          tendsto_pow_const_mul_const_pow_of_lt_one (p + d) (by positivity)
            ((div_lt_one hq0).2 (by dsimp [q]; linarith))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa using hdom_tend.const_mul (2 ^ p : ℝ)) ?_ ?_
        · filter_upwards with n
          positivity
        · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have h1n : 1 + (n : ℝ) ≤ 2 * (n : ℝ) := by linarith
          calc ((1 + (n : ℝ)) ^ p) * ((n : ℝ) ^ d) * (r / q) ^ n
              ≤ ((2 * (n : ℝ)) ^ p) * ((n : ℝ) ^ d) * (r / q) ^ n := by gcongr
            _ = (2 : ℝ) ^ p * ((n : ℝ) ^ (p + d) * (r / q) ^ n) := by rw [mul_pow, pow_add]; ring
      obtain ⟨C, hC⟩ := htend.bddAbove_range
      have hC0 : 0 ≤ C := le_trans (by positivity) (hC ⟨0, rfl⟩)
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one hq0.le hq1).mul_left C)
      have hle : ((1 + (n : ℝ)) ^ p) * ((n : ℝ) ^ d) * (r / q) ^ n ≤ C := hC ⟨n, rfl⟩
      calc ((1 + (n : ℝ)) ^ p) * ((n : ℝ) ^ d) * r ^ n
          = (((1 + (n : ℝ)) ^ p) * ((n : ℝ) ^ d) * (r / q) ^ n) * q ^ n := by
            rw [div_pow]; field_simp [hq0.ne']
        _ ≤ C * q ^ n := mul_le_mul_of_nonneg_right hle (by positivity)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · refine hnat.congr fun n ↦ ?_
    simp [weight_def, Real.rpow_natCast, Nat.abs_cast]
  · refine hnat.congr fun n ↦ ?_
    simp [weight_def, Real.rpow_natCast, abs_neg, Nat.abs_cast]

private def uOddCoeff (A : ℕ → ℝ) (κ α t : ℝ) (k : ℤ) : ℂ :=
  if k = 0 then 0
  else if 0 < k then -Complex.I * ((wOdd A κ α k.natAbs t : ℝ) : ℂ)
  else Complex.I * ((wOdd A κ α k.natAbs t : ℝ) : ℂ)

private def uOdd {A : ℕ → ℝ} {κ M₀ R : ℝ} (α : ℝ)
    (hκ : 0 ≤ κ) (hM₀ : 0 < M₀) (hR0 : 0 < R) (hR1 : R < 1)
    (hA : ∀ n : ℕ, 1 ≤ n → |A n / 2| ≤ M₀ * R ^ n / (n : ℝ) ^ 3)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (Real.log (1 / R) / (16 * M₀))) :
    CircleSobolev 3 ℂ where
  coeff := uOddCoeff A κ α t
  memℓp_weight_smul_coeff := by
    rw [memℓp_weight_smul_iff]
    have hq0 : 0 ≤ R := hR0.le
    have hdom := (summable_weight_natCast_pow_mul_rpow 6 0 hq0 hR1).mul_left (M₀ ^ 2)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hdom
    have hw_sq : (weight 3 k) ^ 2 = weight ((6 : ℕ) : ℝ) k := by
      rw [weight_def, weight_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; norm_num
    by_cases hk0 : k = 0
    · rw [hk0]
      simp only [uOddCoeff, ↓reduceIte, norm_zero, mul_zero,
        zero_pow (by norm_num : 2 ≠ 0), Int.natAbs_zero, Nat.cast_zero, pow_zero, mul_one]
      exact mul_nonneg (sq_nonneg M₀) (weight_nonneg _ 0)
    · have hn : 1 ≤ k.natAbs := Int.natAbs_pos.2 hk0
      have hnorm : ‖uOddCoeff A κ α t k‖ = |wOdd A κ α k.natAbs t| := by
        unfold uOddCoeff
        rw [ite_eq_right hk0]
        split_ifs <;> simp [norm_neg]
      have hw_le : |wOdd A κ α k.natAbs t| ≤ M₀ * (Real.sqrt R) ^ k.natAbs := by
        have h := abs_wOdd_le_on_Icc (α := α) hκ hM₀ hR0 hR1 hA hn ht
        have hn1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast hn
        have h1 : |wOdd A κ α k.natAbs t| ≤ (k.natAbs : ℝ) * |wOdd A κ α k.natAbs t| :=
          le_mul_of_one_le_left (abs_nonneg _) hn1
        have h2 : (M₀ / (k.natAbs : ℝ) ^ 2) * (Real.sqrt R) ^ k.natAbs ≤
            M₀ * (Real.sqrt R) ^ k.natAbs := by
          exact mul_le_mul_of_nonneg_right (div_le_self hM₀.le (by nlinarith)) (by positivity)
        exact h1.trans (h.trans h2)
      have hsq : ‖uOddCoeff A κ α t k‖ ^ 2 ≤ M₀ ^ 2 * R ^ k.natAbs := by
        rw [hnorm]
        calc |wOdd A κ α k.natAbs t| ^ 2
            ≤ (M₀ * (Real.sqrt R) ^ k.natAbs) ^ 2 := by gcongr
          _ = M₀ ^ 2 * ((Real.sqrt R) ^ 2) ^ k.natAbs := by rw [mul_pow, pow_right_comm]
          _ = M₀ ^ 2 * R ^ k.natAbs := by rw [Real.sq_sqrt hR0.le]
      calc (weight 3 k * ‖uOddCoeff A κ α t k‖) ^ 2
          = weight ((6 : ℕ) : ℝ) k * ‖uOddCoeff A κ α t k‖ ^ 2 := by rw [mul_pow, hw_sq]
        _ ≤ weight ((6 : ℕ) : ℝ) k * (M₀ ^ 2 * R ^ k.natAbs) :=
            mul_le_mul_of_nonneg_left hsq (weight_nonneg _ k)
        _ = M₀ ^ 2 * (weight ((6 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 0) * R ^ k.natAbs) := by
            simp only [pow_zero, mul_one]; ring

private lemma coeff_nonlocalTransportRHS_uOdd {A : ℕ → ℝ} {κ α M₀ R : ℝ}
    (hκ : 0 ≤ κ) {hα : 0 < α} {hα1 : α ≤ 1} (hM₀ : 0 < M₀) (hR0 : 0 < R) (hR1 : R < 1)
    (hA : ∀ n : ℕ, 1 ≤ n → |A n / 2| ≤ M₀ * R ^ n / (n : ℝ) ^ 3)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (Real.log (1 / R) / (16 * M₀))) (k : ℤ) :
    (nonlocalTransportRHS κ α hα hα1 (uOdd α hκ hM₀ hR0 hR1 hA ht)).coeff k =
      if k = 0 then 0
      else if 0 < k then -Complex.I * ((wOddDeriv A κ α k.natAbs t : ℝ) : ℂ)
      else Complex.I * ((wOddDeriv A κ α k.natAbs t : ℝ) : ℂ) := by
  let u := uOdd α hκ hM₀ hR0 hR1 hA ht
  have hpos_coeff : ∀ l : ℕ, 1 ≤ l →
      u.coeff (l : ℤ) = -Complex.I * ((wOdd A κ α l t : ℝ) : ℂ) := by
    intro l hl
    have hpos : (0 : ℤ) < (l : ℤ) := by omega
    have hne : (l : ℤ) ≠ 0 := by omega
    change uOddCoeff A κ α t l = _
    unfold uOddCoeff
    rw [ite_eq_right hne, ite_eq_left hpos, Int.natAbs_natCast]
  have hneg_coeff : ∀ l : ℕ, 1 ≤ l →
      u.coeff (-(l : ℤ)) = Complex.I * ((wOdd A κ α l t : ℝ) : ℂ) := by
    intro l hl
    have hnotpos : ¬ ((0 : ℤ) < -(l : ℤ)) := by omega
    have hne : -(l : ℤ) ≠ 0 := by omega
    change uOddCoeff A κ α t (-(l : ℤ)) = _
    unfold uOddCoeff
    rw [ite_eq_right hne, ite_eq_right hnotpos, Int.natAbs_neg, Int.natAbs_natCast]
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp [coeff_nonlocalTransportRHS_zero]
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
      have hpos : (0 : ℤ) < (n : ℤ) := by omega
      have hne : (n : ℤ) ≠ 0 := by omega
      change (nonlocalTransportRHS κ α hα hα1 u).coeff (n : ℤ) = _
      rw [ite_eq_right hne, ite_eq_left hpos, Int.natAbs_natCast,
        coeff_nonlocalTransportRHS_natCast, wOddDeriv, hpos_coeff n hn]
      push_cast
      rw [Finset.mul_sum, mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
        have hm_ge : 1 ≤ n - l := by have := (Finset.mem_Ico.1 hl).2; omega
        rw [hpos_coeff l hl_ge, hpos_coeff (n - l) hm_ge]
        calc Complex.I * ((l : ℂ) * (-Complex.I * ↑(wOdd A κ α l t)) *
              ((n - l : ℕ) : ℂ) * (-Complex.I * ↑(wOdd A κ α (n - l) t)))
            = -Complex.I * (-(Complex.I * Complex.I)) *
                ((l : ℂ) * ↑(wOdd A κ α l t) *
                  ((n - l : ℕ) : ℂ) * ↑(wOdd A κ α (n - l) t)) := by ring
          _ = -Complex.I * ((l : ℂ) * ↑(wOdd A κ α l t) *
                ((n - l : ℕ) : ℂ) * ↑(wOdd A κ α (n - l) t)) := by simp
      · ring
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp [coeff_nonlocalTransportRHS_zero]
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
      have hnotpos : ¬ ((0 : ℤ) < -(n : ℤ)) := by omega
      have hne : -(n : ℤ) ≠ 0 := by omega
      change (nonlocalTransportRHS κ α hα hα1 u).coeff (-(n : ℤ)) = _
      rw [ite_eq_right hne, ite_eq_right hnotpos, Int.natAbs_neg, Int.natAbs_natCast,
        coeff_nonlocalTransportRHS_neg_natCast, wOddDeriv, hneg_coeff n hn]
      push_cast
      rw [Finset.mul_sum, mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl_ge : 1 ≤ l := (Finset.mem_Ico.1 hl).1
        have hm_ge : 1 ≤ n - l := by have := (Finset.mem_Ico.1 hl).2; omega
        rw [hneg_coeff l hl_ge, hneg_coeff (n - l) hm_ge]
        calc -Complex.I * ((l : ℂ) * (Complex.I * ↑(wOdd A κ α l t)) *
              ((n - l : ℕ) : ℂ) * (Complex.I * ↑(wOdd A κ α (n - l) t)))
            = Complex.I * (-(Complex.I * Complex.I)) *
                ((l : ℂ) * ↑(wOdd A κ α l t) *
                  ((n - l : ℕ) : ℂ) * ↑(wOdd A κ α (n - l) t)) := by ring
          _ = Complex.I * ((l : ℂ) * ↑(wOdd A κ α l t) *
                ((n - l : ℕ) : ℂ) * ↑(wOdd A κ α (n - l) t)) := by simp
      · ring

private lemma exists_isLocalH3Solution_of_cubic_decay {κ α M₀ R : ℝ}
    (hκ : 0 ≤ κ) (hα : 0 < α) (hα1 : α ≤ 1) (hM₀ : 0 < M₀) (hR0 : 0 < R) (hR1 : R < 1)
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ}
    (hφ : IsOddSineData A φ) (hA : ∀ n : ℕ, 1 ≤ n → |A n / 2| ≤ M₀ * R ^ n / (n : ℝ) ^ 3) :
    ∃ u : ℝ → CircleSobolev 3 ℂ,
      IsLocalH3Solution κ α hα hα1 φ (Real.log (1 / R) / (16 * M₀)) u := by
  let T₀ : ℝ := Real.log (1 / R) / (16 * M₀)
  have hT₀ : 0 < T₀ := by
    have hlog : 0 < Real.log (1 / R) := Real.log_pos (one_lt_one_div hR0 hR1)
    positivity
  let u : ℝ → CircleSobolev 3 ℂ := fun t ↦
    if ht : t ∈ Set.Icc (0 : ℝ) T₀ then uOdd α hκ hM₀ hR0 hR1 hA ht else 0
  have hu_at : ∀ {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T₀),
      u t = uOdd α hκ hM₀ hR0 hR1 hA ht := fun ht ↦ dite_eq_left ht
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T₀ := ⟨le_rfl, hT₀.le⟩
  have hu0 : u 0 = φ := by
    rw [hu_at h0_mem]
    ext k
    change uOddCoeff A κ α 0 k = _
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp [uOddCoeff, hφ.coeff_zero]
      · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
        have hpos : (0 : ℤ) < (n : ℤ) := by omega
        have hne : (n : ℤ) ≠ 0 := by omega
        unfold uOddCoeff
        rw [ite_eq_right hne, ite_eq_left hpos, Int.natAbs_natCast, wOdd_at_zero A κ α hn,
          hφ.2.2 n hn, Complex.ofReal_div]
        rfl
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp [uOddCoeff, hφ.coeff_zero]
      · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
        have hnotpos : ¬ ((0 : ℤ) < -(n : ℤ)) := by omega
        have hne : -(n : ℤ) ≠ 0 := by omega
        unfold uOddCoeff
        rw [ite_eq_right hne, ite_eq_right hnotpos, Int.natAbs_neg, Int.natAbs_natCast,
          wOdd_at_zero A κ α hn, hφ.coeff_neg_natCast hn, Complex.ofReal_div]
        rfl
  refine ⟨u, ⟨hT₀, hu0, ?_, ?_⟩⟩
  · let D : ℝ := 8 * M₀ ^ 2 + κ * M₀
    have hsum3 := summable_weight_natCast_pow_mul_rpow 6 0 hR0.le hR1
    let L3 : ℝ := Real.sqrt (D ^ 2 *
      ∑' k : ℤ, weight ((6 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 0) * R ^ k.natAbs)
    have hLip : LipschitzOnWith (Real.toNNReal L3) u (Set.Icc (0 : ℝ) T₀) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro s hs t ht
      rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, hu_at hs, hu_at ht]
      let diff3 := uOdd α hκ hM₀ hR0 hR1 hA hs - uOdd α hκ hM₀ hR0 hR1 hA ht
      have hdiff3_summ : Summable fun k : ℤ ↦ weight (2 * 3) k * ‖diff3.coeff k‖ ^ 2 :=
        (hasSum_norm_sq diff3).summable
      have hsq_le : ‖diff3‖ ^ 2 ≤ (L3 * |s - t|) ^ 2 := by
        rw [← (hasSum_norm_sq diff3).tsum_eq]
        have hterm_le : ∀ k : ℤ,
            weight (2 * 3) k * ‖diff3.coeff k‖ ^ 2 ≤
              (D ^ 2 * |s - t| ^ 2) *
                (weight ((6 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 0) * R ^ k.natAbs) := by
          intro k
          dsimp [diff3]
          rw [coeff_sub, Pi.sub_apply, show weight (2 * 3) k = weight ((6 : ℕ) : ℝ) k by norm_num]
          by_cases hk0 : k = 0
          · rw [hk0]
            simp only [uOdd, uOddCoeff, ↓reduceIte, sub_self, norm_zero,
              zero_pow (by norm_num : 2 ≠ 0), mul_zero, Int.natAbs_zero, Nat.cast_zero,
              pow_zero, mul_one, pow_zero]
            exact mul_nonneg (by positivity) (weight_nonneg _ 0)
          · have hn : 1 ≤ k.natAbs := Int.natAbs_pos.2 hk0
            have hdiff_norm : ‖(uOdd α hκ hM₀ hR0 hR1 hA hs).coeff k -
                  (uOdd α hκ hM₀ hR0 hR1 hA ht).coeff k‖ =
                |wOdd A κ α k.natAbs s - wOdd A κ α k.natAbs t| := by
              change ‖uOddCoeff A κ α s k - uOddCoeff A κ α t k‖ = _
              unfold uOddCoeff
              rw [ite_eq_right hk0]
              split_ifs
              · rw [← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul,
                  ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
              · rw [← mul_sub, norm_mul, Complex.norm_I, one_mul,
                  ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            rw [hdiff_norm]
            have hLip_k := abs_wOdd_sub_le_on_Icc (α := α) hκ hα1 hM₀ hR0 hR1 hA hn hs ht
            have hsq_k : |wOdd A κ α k.natAbs s - wOdd A κ α k.natAbs t| ^ 2 ≤
                (D ^ 2 * |s - t| ^ 2) * R ^ k.natAbs := by
              calc |wOdd A κ α k.natAbs s - wOdd A κ α k.natAbs t| ^ 2
                  ≤ ((D * (Real.sqrt R) ^ k.natAbs) * |s - t|) ^ 2 := by gcongr
                _ = (D ^ 2 * |s - t| ^ 2) * (((Real.sqrt R) ^ 2) ^ k.natAbs) := by
                    rw [mul_pow, mul_pow, pow_right_comm]; ring
                _ = (D ^ 2 * |s - t| ^ 2) * R ^ k.natAbs := by rw [Real.sq_sqrt hR0.le]
            calc weight ((6 : ℕ) : ℝ) k *
                  |wOdd A κ α k.natAbs s - wOdd A κ α k.natAbs t| ^ 2
                ≤ weight ((6 : ℕ) : ℝ) k * ((D ^ 2 * |s - t| ^ 2) * R ^ k.natAbs) :=
                  mul_le_mul_of_nonneg_left hsq_k (weight_nonneg _ k)
              _ = (D ^ 2 * |s - t| ^ 2) *
                    (weight ((6 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 0) * R ^ k.natAbs) := by
                  simp only [pow_zero, mul_one]; ring
        calc ∑' k : ℤ, weight (2 * 3) k * ‖diff3.coeff k‖ ^ 2
            ≤ ∑' k : ℤ, (D ^ 2 * |s - t| ^ 2) *
                (weight ((6 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 0) * R ^ k.natAbs) :=
              hdiff3_summ.tsum_le_tsum hterm_le (hsum3.mul_left _)
          _ = (D ^ 2 * |s - t| ^ 2) *
                ∑' k : ℤ, weight ((6 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 0) * R ^ k.natAbs :=
              tsum_mul_left
          _ = (L3 ^ 2) * |s - t| ^ 2 := by
              have hnonneg_sum : 0 ≤ D ^ 2 *
                  ∑' k : ℤ, weight ((6 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 0) * R ^ k.natAbs :=
                mul_nonneg (sq_nonneg _) (tsum_nonneg fun k ↦ mul_nonneg
                  (mul_nonneg (weight_nonneg _ k) (by positivity)) (by positivity))
              dsimp [L3]
              rw [Real.sq_sqrt (by simpa using hnonneg_sum)]
              ring
          _ = (L3 * |s - t|) ^ 2 := by ring
      have hL3_nonneg : 0 ≤ L3 := Real.sqrt_nonneg _
      have hnorm_le : ‖diff3‖ ≤ L3 * |s - t| :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL3_nonneg (abs_nonneg _))).1 hsq_le
      rw [Real.coe_toNNReal L3 hL3_nonneg]
      exact hnorm_le
    exact hLip.continuousOn.mono Set.Ico_subset_Icc_self
  · intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) T₀ := Set.Ico_subset_Icc_self ht
    let D : ℝ := 8 * M₀ ^ 2 + κ * M₀
    let Ck : ℝ := (2 * M₀ + κ) * D
    have hsum2 := summable_weight_natCast_pow_mul_rpow 4 6 hR0.le hR1
    let C2 : ℝ := Real.sqrt (Ck ^ 2 *
      ∑' k : ℤ, weight ((4 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 6) * R ^ k.natAbs)
    have hrem : ∀ s ∈ Set.Ico (0 : ℝ) T₀,
        ‖inclusion (by norm_num : (2 : ℝ) ≤ 3) (u s) -
            inclusion (by norm_num : (2 : ℝ) ≤ 3) (u t) -
            (s - t) • nonlocalTransportRHS κ α hα hα1 (u t)‖ ≤ C2 * |s - t| ^ 2 := by
      intro s hs
      have hs_icc : s ∈ Set.Icc (0 : ℝ) T₀ := Set.Ico_subset_Icc_self hs
      rw [hu_at hs_icc, hu_at ht_icc]
      let diff2 := inclusion (by norm_num : (2 : ℝ) ≤ 3) (uOdd α hκ hM₀ hR0 hR1 hA hs_icc) -
        inclusion (by norm_num : (2 : ℝ) ≤ 3) (uOdd α hκ hM₀ hR0 hR1 hA ht_icc) -
        (s - t) • nonlocalTransportRHS κ α hα hα1 (uOdd α hκ hM₀ hR0 hR1 hA ht_icc)
      have hdiff2_summ : Summable fun k : ℤ ↦ weight (2 * 2) k * ‖diff2.coeff k‖ ^ 2 :=
        (hasSum_norm_sq diff2).summable
      have hsq_le : ‖diff2‖ ^ 2 ≤ (C2 * |s - t| ^ 2) ^ 2 := by
        rw [← (hasSum_norm_sq diff2).tsum_eq]
        have hterm_le : ∀ k : ℤ,
            weight (2 * 2) k * ‖diff2.coeff k‖ ^ 2 ≤
              (Ck ^ 2 * |s - t| ^ 4) *
                (weight ((4 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 6) * R ^ k.natAbs) := by
          intro k
          dsimp [diff2]
          rw [coeff_sub, coeff_sub, coeff_real_smul, coeff_inclusion, coeff_inclusion,
            Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul,
            coeff_nonlocalTransportRHS_uOdd hκ hM₀ hR0 hR1 hA ht_icc k,
            show weight (2 * 2) k = weight ((4 : ℕ) : ℝ) k by norm_num]
          by_cases hk0 : k = 0
          · rw [hk0]; simp [uOdd, uOddCoeff]
          · have hn : 1 ≤ k.natAbs := Int.natAbs_pos.2 hk0
            have hrem_norm : ‖(uOdd α hκ hM₀ hR0 hR1 hA hs_icc).coeff k -
                  (uOdd α hκ hM₀ hR0 hR1 hA ht_icc).coeff k -
                  ((s - t : ℝ) : ℂ) *
                    (if 0 < k then -Complex.I * ((wOddDeriv A κ α k.natAbs t : ℝ) : ℂ)
                     else Complex.I * ((wOddDeriv A κ α k.natAbs t : ℝ) : ℂ))‖ =
                |wOdd A κ α k.natAbs s - wOdd A κ α k.natAbs t -
                  (s - t) * wOddDeriv A κ α k.natAbs t| := by
              change ‖uOddCoeff A κ α s k - uOddCoeff A κ α t k -
                ((s - t : ℝ) : ℂ) *
                  (if 0 < k then -Complex.I * ((wOddDeriv A κ α k.natAbs t : ℝ) : ℂ)
                   else Complex.I * ((wOddDeriv A κ α k.natAbs t : ℝ) : ℂ))‖ = _
              unfold uOddCoeff
              simp only [hk0, ↓reduceIte]
              split_ifs
              · have hfac : -Complex.I * ↑(wOdd A κ α k.natAbs s) -
                    -Complex.I * ↑(wOdd A κ α k.natAbs t) -
                    ↑(s - t) * (-Complex.I * ↑(wOddDeriv A κ α k.natAbs t)) =
                    -Complex.I * ↑(wOdd A κ α k.natAbs s - wOdd A κ α k.natAbs t -
                      (s - t) * wOddDeriv A κ α k.natAbs t) := by push_cast; ring
                rw [hfac, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
                  Real.norm_eq_abs]
              · have hfac : Complex.I * ↑(wOdd A κ α k.natAbs s) -
                    Complex.I * ↑(wOdd A κ α k.natAbs t) -
                    ↑(s - t) * (Complex.I * ↑(wOddDeriv A κ α k.natAbs t)) =
                    Complex.I * ↑(wOdd A κ α k.natAbs s - wOdd A κ α k.natAbs t -
                      (s - t) * wOddDeriv A κ α k.natAbs t) := by push_cast; ring
                rw [hfac, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                  Real.norm_eq_abs]
            simp only [hk0, ↓reduceIte]
            rw [hrem_norm]
            have hrem_k := abs_wOdd_taylor_rem_le_on_Icc (α := α) hκ hα1 hM₀ hR0 hR1 hA
              hn hs_icc ht_icc
            have hsq_k : |wOdd A κ α k.natAbs s - wOdd A κ α k.natAbs t -
                (s - t) * wOddDeriv A κ α k.natAbs t| ^ 2 ≤
                (Ck ^ 2 * |s - t| ^ 4) * (((k.natAbs : ℝ) ^ 6) * R ^ k.natAbs) := by
              calc |wOdd A κ α k.natAbs s - wOdd A κ α k.natAbs t -
                    (s - t) * wOddDeriv A κ α k.natAbs t| ^ 2
                  ≤ ((Ck * ((k.natAbs : ℝ) ^ 3) * (Real.sqrt R) ^ k.natAbs) * |s - t| ^ 2) ^ 2 := by
                    gcongr
                _ = (Ck ^ 2 * |s - t| ^ 4) *
                      (((k.natAbs : ℝ) ^ 6) * (((Real.sqrt R) ^ 2) ^ k.natAbs)) := by
                    rw [mul_pow, mul_pow, mul_pow, pow_right_comm]; ring
                _ = (Ck ^ 2 * |s - t| ^ 4) * (((k.natAbs : ℝ) ^ 6) * R ^ k.natAbs) := by
                    rw [Real.sq_sqrt hR0.le]
            calc weight ((4 : ℕ) : ℝ) k *
                  |wOdd A κ α k.natAbs s - wOdd A κ α k.natAbs t -
                    (s - t) * wOddDeriv A κ α k.natAbs t| ^ 2
                ≤ weight ((4 : ℕ) : ℝ) k *
                    ((Ck ^ 2 * |s - t| ^ 4) * (((k.natAbs : ℝ) ^ 6) * R ^ k.natAbs)) :=
                  mul_le_mul_of_nonneg_left hsq_k (weight_nonneg _ k)
              _ = (Ck ^ 2 * |s - t| ^ 4) *
                    (weight ((4 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 6) * R ^ k.natAbs) := by ring
        calc ∑' k : ℤ, weight (2 * 2) k * ‖diff2.coeff k‖ ^ 2
            ≤ ∑' k : ℤ, (Ck ^ 2 * |s - t| ^ 4) *
                (weight ((4 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 6) * R ^ k.natAbs) :=
              hdiff2_summ.tsum_le_tsum hterm_le (hsum2.mul_left _)
          _ = (Ck ^ 2 * |s - t| ^ 4) *
                ∑' k : ℤ, weight ((4 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 6) * R ^ k.natAbs :=
              tsum_mul_left
          _ = (C2 ^ 2) * |s - t| ^ 4 := by
              have hnonneg_sum : 0 ≤ Ck ^ 2 *
                  ∑' k : ℤ, weight ((4 : ℕ) : ℝ) k * ((k.natAbs : ℝ) ^ 6) * R ^ k.natAbs :=
                mul_nonneg (sq_nonneg _) (tsum_nonneg fun k ↦ mul_nonneg
                  (mul_nonneg (weight_nonneg _ k) (by positivity)) (by positivity))
              dsimp [C2]
              rw [Real.sq_sqrt (by simpa using hnonneg_sum)]
              ring
          _ = (C2 * |s - t| ^ 2) ^ 2 := by ring
      have hC2_nonneg : 0 ≤ C2 := Real.sqrt_nonneg _
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC2_nonneg (sq_nonneg _))).1 hsq_le
    rw [hasDerivWithinAt_iff_isLittleO]
    have hbigO : (fun s : ℝ ↦
        inclusion (by norm_num : (2 : ℝ) ≤ 3) (u s) -
          inclusion (by norm_num : (2 : ℝ) ≤ 3) (u t) -
          (s - t) • nonlocalTransportRHS κ α hα hα1 (u t)) =O[𝓝[Set.Ico 0 T₀] t]
        (fun s : ℝ ↦ |s - t| ^ 2) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨C2, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      have h1 := hrem s hs
      rwa [Real.norm_of_nonneg (sq_nonneg _)]
    have hlittleO : (fun s : ℝ ↦ |s - t| ^ 2) =o[𝓝[Set.Ico 0 T₀] t] (fun s : ℝ ↦ s - t) := by
      have h1 : (fun s : ℝ ↦ (s - t) ^ 2) =o[𝓝 t] (fun s : ℝ ↦ s - t) := by
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        rw [Metric.eventually_nhds_iff]
        refine ⟨c, hc, fun s hs ↦ ?_⟩
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using hs.le) (abs_nonneg _)
      refine (h1.mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
      filter_upwards with s
      rw [sq_abs]
    exact hbigO.trans_isLittleO hlittleO

private lemma exists_cubic_decay_of_geometric_decay {M r : ℝ} (hM : 0 < M)
    (hr0 : 0 ≤ r) (hr1 : r < 1) {A : ℕ → ℝ} (hdecay : ∀ n : ℕ, 1 ≤ n → |A n| ≤ M * r ^ n) :
    ∃ M₀ > 0, ∃ R ∈ Set.Ioo (0 : ℝ) 1,
      ∀ n : ℕ, 1 ≤ n → |A n / 2| ≤ M₀ * R ^ n / (n : ℝ) ^ 3 := by
  let r' : ℝ := max r (1 / 2)
  have hr'0 : 0 < r' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr'1 : r' < 1 := max_lt hr1 (by norm_num)
  let R : ℝ := (1 + r') / 2
  have hR0 : 0 < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hrR : r' < R := by dsimp [R]; linarith
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 3 * (r' / R) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 3 (by positivity) ((div_lt_one hR0).2 hrR)
  obtain ⟨C, hC⟩ := htend.bddAbove_range
  have hC_pos : 0 < C := by
    have h1 : (0 : ℝ) < (1 : ℕ) ^ 3 * (r' / R) ^ 1 := by positivity
    exact h1.trans_le (hC ⟨1, by simp⟩)
  refine ⟨(M / 2) * C, by positivity, R, ⟨hR0, hR1⟩, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hC_n : (n : ℝ) ^ 3 * (r' / R) ^ n ≤ C := hC ⟨n, rfl⟩
  have hrr' : r ^ n ≤ r' ^ n := pow_le_pow_left₀ hr0 (le_max_left _ _) n
  calc |A n / 2|
      = |A n| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (M * r ^ n) / 2 := by gcongr; exact hdecay n hn
    _ ≤ (M * r' ^ n) / 2 := by gcongr
    _ = (M / 2) * ((r' / R) ^ n) * R ^ n := by rw [div_pow]; field_simp [hR0.ne']
    _ = (M / 2) * ((n : ℝ) ^ 3 * (r' / R) ^ n) * R ^ n / (n : ℝ) ^ 3 := by
        field_simp [hn_pos.ne']
    _ ≤ ((M / 2) * C) * R ^ n / (n : ℝ) ^ 3 := by gcongr

/-- **General local-in-time `H³` existence for real-analytic odd sine data** (repaired Theorem 2.1
on the real-analytic odd subspace): for every `κ ≥ 0`, `0 < α ≤ 1`, and odd sine-series datum
`φ(x) = ∑_{n=1}^∞ A_n sin(n x)` with exponential Fourier decay `|A_n| ≤ M r^n` (`M > 0`,
`0 ≤ r < 1`), there exist `T > 0` and a local-in-time `H³` solution `u` on `[0, T)`. -/
theorem exists_isLocalH3Solution_analytic_odd {κ α M r : ℝ} (hκ : 0 ≤ κ) (hα : 0 < α)
    (hα1 : α ≤ 1) (hM : 0 < M) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ}
    (hφ : IsOddSineData A φ) (hdecay : ∀ n : ℕ, 1 ≤ n → |A n| ≤ M * r ^ n) :
    ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → CircleSobolev 3 ℂ,
      IsLocalH3Solution κ α hα hα1 φ T u := by
  obtain ⟨M₀, hM₀, R, ⟨hR0, hR1⟩, hA⟩ :=
    exists_cubic_decay_of_geometric_decay hM hr0 hr1 hdecay
  obtain ⟨u, hu⟩ := exists_isLocalH3Solution_of_cubic_decay hκ hα hα1 hM₀ hR0 hR1 hφ hA
  exact ⟨Real.log (1 / R) / (16 * M₀), hu.1, u, hu⟩

/-- **General local-in-time `H³` existence and uniqueness for real-analytic odd sine data**
(repaired Theorem 2.1 on the real-analytic odd subspace): for every `κ ≥ 0`, `0 < α ≤ 1`, and
real-analytic odd sine-series datum `φ`, there exists a local-in-time `H³` solution on some
`[0, T)` (`T > 0`), and any two local `H³` solutions starting from `φ` agree on `[0, min T₁ T₂)`. -/
theorem exists_unique_isLocalH3Solution_analytic_odd {κ α M r : ℝ} (hκ : 0 ≤ κ) (hα : 0 < α)
    (hα1 : α ≤ 1) (hM : 0 < M) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {A : ℕ → ℝ} {φ : CircleSobolev 3 ℂ}
    (hφ : IsOddSineData A φ) (hdecay : ∀ n : ℕ, 1 ≤ n → |A n| ≤ M * r ^ n) :
    (∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → CircleSobolev 3 ℂ,
      IsLocalH3Solution κ α hα hα1 φ T u) ∧
    (∀ {T₁ T₂ : ℝ} {u v : ℝ → CircleSobolev 3 ℂ},
      IsLocalH3Solution κ α hα hα1 φ T₁ u →
      IsLocalH3Solution κ α hα hα1 φ T₂ v →
      ∀ t ∈ Set.Ico 0 (min T₁ T₂), u t = v t) :=
  ⟨exists_isLocalH3Solution_analytic_odd hκ hα hα1 hM hr0 hr1 hφ hdecay,
    fun hu hv ↦ odd_local_h3_solution_unique hu hv hφ⟩

/-- **Geometric real-analytic odd sine profile** `φ(x) = ∑_{n=1}^∞ (2 δ r^n) sin(n x)`
(`0 < δ`, `0 ≤ r < 1`): a concrete infinite-series real-analytic odd sine datum whose infinitely
many Fourier modes are all strictly positive. -/
def geometricOddSineData (δ r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : CircleSobolev 3 ℂ :=
  oddSineProfile (fun n : ℕ ↦ 2 * δ * r ^ n) (by
    have h : Summable fun n : ℕ ↦
        (4 * δ ^ 2) * (weight ((6 : ℕ) : ℝ) n * ((n : ℝ) ^ 0) * (r ^ 2) ^ n) := by
      have h0 : 0 ≤ r ^ 2 := sq_nonneg r
      have h1 : r ^ 2 < 1 := by nlinarith
      exact (summable_weight_natCast_pow_mul_rpow 6 0 h0 h1).comp_injective
        (fun a b hab ↦ Int.natCast_inj.1 hab) |>.mul_left (4 * δ ^ 2)
    refine h.congr fun n ↦ ?_
    simp only [weight_def, Real.rpow_natCast, Int.cast_natCast, Nat.abs_cast,
      pow_zero, mul_one, abs_mul, abs_of_nonneg (pow_nonneg hr0 n), mul_pow, pow_right_comm,
      sq_abs]
    norm_num
    ring)

theorem isOddSineData_geometricOddSineData (δ r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsOddSineData (fun n : ℕ ↦ 2 * δ * r ^ n) (geometricOddSineData δ r hr0 hr1) :=
  isOddSineData_oddSineProfile _ _

theorem geometricOddSineData_ne_zero {δ r : ℝ} (hδ : 0 < δ) (hr0 : 0 < r) (hr1 : r < 1) :
    geometricOddSineData δ r hr0.le hr1 ≠ 0 := by
  intro h0
  have h1 := ((isOddSineData_iff _ _).1 (isOddSineData_geometricOddSineData δ r hr0.le hr1)).2.2
    1 le_rfl
  rw [h0, coeff_zero] at h1
  have hne : -Complex.I * (((2 * δ * r ^ 1 : ℝ) : ℂ) / 2) ≠ 0 := by
    apply mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero)
    exact div_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) (by norm_num)
  exact hne h1.symm

end Papers.arxiv_2108_11741

