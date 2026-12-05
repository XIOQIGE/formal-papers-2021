module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Shchegolev, "On rate of
   convergence estimates for homogeneous discrete-time nonlinear Markov chains",
   arXiv:2105.09677, https://arxiv.org/abs/2105.09677. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09677.Contraction
public import Papers.arxiv_2105_09677.Lemma1

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Main Convergence Theorems for Two-Step Nonlinear Markov Chains

Formalization of Theorem 1 (``) and Theorem 2 (``) of Shchegolev
(`arXiv:2105.09677`), establishing existence and uniqueness of the invariant probability measure
and exponential (`λ₂ < α₂`) and sublinear (`λ₂ = α₂`) convergence rates in total variation
distance from two-step Dobrushin/Butkovsky conditions.

Note on the critical case `λ₂ = α₂`: the repaired sharp denominator is
`1 + (λ₂ * (n / 2 : ℕ) / 2) * tvDist μ ν` (which equals `1 + (λ₂ * n / 4) * tvDist μ ν` for
even `n`, rather than `1 + (λ₂ * n / 2) * tvDist μ ν` as printed in `\eqref{pi_lambda=alpha}` and
`\eqref{lambda=alpha}`); see `README.md#formalization-notes` and
`Papers.arxiv_2105_09677.ErrataCounterexamples`.

## Main declarations

* `Papers.arxiv_2105_09677.two_initial_measures_exp_bound`: Theorem 2, case `λ₂ < α₂`
  (`\eqref{lambda<alpha}`, proved whenever `α₂ < 1` and `0 ≤ λ₂`).
* `Papers.arxiv_2105_09677.two_initial_measures_sublinear_bound`: Theorem 2, repaired case
  `λ₂ = α₂` (`\eqref{lambda=alpha}`).
* `Papers.arxiv_2105_09677.theorem2_convergence`: combined statement of Theorem 2 (without
  requiring a separate outer `λ₂ ≤ α₂` hypothesis).
* `Papers.arxiv_2105_09677.existsUnique_invariant_of_twoStep`: existence and uniqueness of the
  invariant probability measure in Theorem 1.
* `Papers.arxiv_2105_09677.theorem1_existsUnique_invariant_and_rate`: combined statement of
  Theorem 1 (``).

## Source correspondence

* `main.tex` (`arXiv:2105.09677`, Section 2):
  * Theorem 2 (``, lines 103–116): `two_initial_measures_exp_bound`,
    `two_initial_measures_sublinear_bound`, `theorem2_convergence`.
  * Theorem 1 (``, lines 72–99): `existsUnique_invariant_of_twoStep`,
    `theorem1_existsUnique_invariant_and_rate`.

## Formalization Notes

* In `\eqref{pi_lambda=alpha}` and `\eqref{lambda=alpha}` (`λ₂ = α₂`), the printed denominator
  `1 + (λ₂ * n / 2) * ‖μ₀ - ν₀‖_TV` omits a factor of `1/2` from `p₀ = ‖μ₀ - ν₀‖_TV / 2` and
  uses `n / 2` in place of `⌊n / 2⌋`; the sharp denominator proved here is
  `1 + (λ₂ * ⌊n / 2⌋ / 2) * ‖μ₀ - ν₀‖_TV`.
* In the prose statement of Theorem 2 (``), `\eqref{Lambda1}` (`λ₁`) is used in the
  odd-`n` factor and proof (line 198) by tacit reference to Theorem 1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Papers.arxiv_2105_09677

section Theorem2

variable {E : Type*} [MeasurableSpace E]

/-- Odd-step multiplicative factor `((1 + lam₁) * 1(n is odd)) ∨ 1`. -/
noncomputable def oddStepFactor (lam₁ : ℝ) (n : ℕ) : ℝ :=
  max (if Odd n then 1 + lam₁ else 0) 1

/-- Definitional unfolding of `oddStepFactor`. -/
theorem oddStepFactor_def (lam₁ : ℝ) (n : ℕ) :
    oddStepFactor lam₁ n = max (if Odd n then 1 + lam₁ else 0) 1 :=
  rfl

/-- For even `n`, `oddStepFactor lam₁ n = 1`. -/
@[simp]
theorem oddStepFactor_even {lam₁ : ℝ} {n : ℕ} (hn : Even n) : oddStepFactor lam₁ n = 1 := by
  simp [oddStepFactor, Nat.not_odd_iff_even.mpr hn]

/-- Lower bound `1 ≤ oddStepFactor lam₁ n` for all `lam₁` and `n`. -/
theorem one_le_oddStepFactor (lam₁ : ℝ) (n : ℕ) : 1 ≤ oddStepFactor lam₁ n :=
  le_max_right _ _

/-- For `0 ≤ lam₁` and odd `n`, `oddStepFactor lam₁ n = 1 + lam₁`. -/
theorem oddStepFactor_odd_of_nonneg {lam₁ : ℝ} (hlam₁ : 0 ≤ lam₁) {n : ℕ} (hn : Odd n) :
    oddStepFactor lam₁ n = 1 + lam₁ := by
  simp [oddStepFactor, hn, hlam₁]

private lemma chainLaw_two_mul (P : NonlinearMarkovKernel E) (μ : ProbabilityMeasure E)
    (k : ℕ) : chainLaw P μ (2 * (k + 1)) = chainLaw P (chainLaw P μ (2 * k)) 2 := by
  rw [Nat.mul_add, mul_one, chainLaw_add]

private lemma tvDist_odd_step_le (P : NonlinearMarkovKernel E) {lam₁ : ℝ}
    (hlam₁ : ∀ (x : E) (μ ν : ProbabilityMeasure E),
      tvDist (P μ x) (P ν x) ≤ lam₁ * tvDist (μ : Measure E) (ν : Measure E))
    (μ ν : ProbabilityMeasure E) (k : ℕ) :
    tvDist (chainLaw P μ (2 * k + 1) : Measure E)
        (chainLaw P ν (2 * k + 1) : Measure E) ≤
      (1 + lam₁) * tvDist (chainLaw P μ (2 * k) : Measure E)
        (chainLaw P ν (2 * k) : Measure E) := by
  rw [chainLaw_succ, chainLaw_succ]
  exact tvDist_oneStepLaw_le P hlam₁ _ _

/-- Exponential two-step total-variation bound for two initial distributions: assuming `α₂ < 1`,
`0 ≤ lam₂`, uniform two-step Dobrushin bound `2 * (1 - α₂)`, two-step Lipschitz bound `lam₂`,
and one-step Lipschitz bound `lam₁`, `tvDist (chainLaw P μ n) (chainLaw P ν n)` is bounded by
`tvDist μ ν * (1 - α₂ + lam₂) ^ (n / 2) * oddStepFactor lam₁ n`. -/
theorem two_initial_measures_exp_bound (P : NonlinearMarkovKernel E) {α₂ lam₂ lam₁ : ℝ}
    (hα₂_lt : α₂ < 1) (hlam₂_nonneg : 0 ≤ lam₂)
    (hα₂ : ∀ (x y : E) (μ ν : ProbabilityMeasure E),
      tvDist (twoStepKernel P μ x) (twoStepKernel P ν y) ≤ 2 * (1 - α₂))
    (hlam₂ : ∀ (x : E) (μ ν : ProbabilityMeasure E),
      tvDist (twoStepKernel P μ x) (twoStepKernel P ν x) ≤
        lam₂ * tvDist (μ : Measure E) (ν : Measure E))
    (hlam₁ : ∀ (x : E) (μ ν : ProbabilityMeasure E),
      tvDist (P μ x) (P ν x) ≤ lam₁ * tvDist (μ : Measure E) (ν : Measure E))
    (μ ν : ProbabilityMeasure E) (n : ℕ) :
    tvDist (chainLaw P μ n : Measure E) (chainLaw P ν n : Measure E) ≤
      tvDist (μ : Measure E) (ν : Measure E) * (1 - α₂ + lam₂) ^ (n / 2) *
        oddStepFactor lam₁ n := by
  have hr_nonneg : 0 ≤ 1 - α₂ + lam₂ := by linarith
  have heven : ∀ k : ℕ,
      tvDist (chainLaw P μ (2 * k) : Measure E) (chainLaw P ν (2 * k) : Measure E) ≤
        tvDist (μ : Measure E) (ν : Measure E) * (1 - α₂ + lam₂) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [chainLaw_two_mul, chainLaw_two_mul]
      have hstep := tvDist_twoStep_le_mul P hα₂ hlam₂ hα₂_lt.le hlam₂_nonneg
        (chainLaw P μ (2 * k)) (chainLaw P ν (2 * k))
      calc
        tvDist (chainLaw P (chainLaw P μ (2 * k)) 2 : Measure E)
            (chainLaw P (chainLaw P ν (2 * k)) 2 : Measure E)
          ≤ (1 - α₂ + lam₂) * tvDist (chainLaw P μ (2 * k) : Measure E)
              (chainLaw P ν (2 * k) : Measure E) := hstep
        _ ≤ (1 - α₂ + lam₂) * (tvDist (μ : Measure E) (ν : Measure E) * (1 - α₂ + lam₂) ^ k) :=
            mul_le_mul_of_nonneg_left ih hr_nonneg
        _ = tvDist (μ : Measure E) (ν : Measure E) * (1 - α₂ + lam₂) ^ (k + 1) := by
            rw [pow_succ']; ring
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hdiv : (2 * k) / 2 = k := by omega
    rw [hdiv, oddStepFactor_even (even_two_mul k), mul_one]
    exact heven k
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    have hstep := tvDist_odd_step_le P hlam₁ μ ν k
    have h1 : 1 + lam₁ ≤ oddStepFactor lam₁ (2 * k + 1) := by
      simp [oddStepFactor]
    have hbase : 0 ≤ tvDist (μ : Measure E) (ν : Measure E) * (1 - α₂ + lam₂) ^ k :=
      mul_nonneg tvDist_nonneg (pow_nonneg hr_nonneg k)
    calc
      tvDist (chainLaw P μ (2 * k + 1) : Measure E) (chainLaw P ν (2 * k + 1) : Measure E)
        ≤ (1 + lam₁) * tvDist (chainLaw P μ (2 * k) : Measure E)
            (chainLaw P ν (2 * k) : Measure E) := hstep
      _ ≤ oddStepFactor lam₁ (2 * k + 1) *
            tvDist (chainLaw P μ (2 * k) : Measure E) (chainLaw P ν (2 * k) : Measure E) :=
          mul_le_mul_of_nonneg_right h1 tvDist_nonneg
      _ ≤ oddStepFactor lam₁ (2 * k + 1) *
            (tvDist (μ : Measure E) (ν : Measure E) * (1 - α₂ + lam₂) ^ k) :=
          mul_le_mul_of_nonneg_left (heven k) (zero_le_one.trans (one_le_oddStepFactor lam₁ _))
      _ = tvDist (μ : Measure E) (ν : Measure E) * (1 - α₂ + lam₂) ^ k *
            oddStepFactor lam₁ (2 * k + 1) := by ring

private noncomputable def positiveDecayExtension (p : ℕ → ℝ) (lam₂ : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => p 0
  | m + 1 =>
    if m < k then p (m + 1)
    else positiveDecayExtension p lam₂ k m * (1 - lam₂ * positiveDecayExtension p lam₂ k m)

private lemma positiveDecayExtension_eq_of_le {p : ℕ → ℝ} {lam₂ : ℝ} {k m : ℕ} (hm : m ≤ k) :
    positiveDecayExtension p lam₂ k m = p m := by
  cases m with
  | zero => rfl
  | succ m =>
    have hlt : m < k := Nat.lt_of_succ_le hm
    simp [positiveDecayExtension, hlt]

/-- Critical-case (`lam₂ = α₂`) polynomial total-variation bound for two initial distributions:
for `0 < lam₂ < 1` satisfying uniform two-step Dobrushin minorization and two-step Lipschitz
bound with constant `lam₂` plus one-step Lipschitz bound `lam₁`,
`tvDist (chainLaw P μ n) (chainLaw P ν n)` is bounded by
`(tvDist μ ν / (1 + (lam₂ * ⌊n / 2⌋ / 2) * tvDist μ ν)) * oddStepFactor lam₁ n`. -/
theorem two_initial_measures_sublinear_bound (P : NonlinearMarkovKernel E) {lam₂ lam₁ : ℝ}
    (hlam₂_pos : 0 < lam₂) (hlam₂_lt : lam₂ < 1)
    (hα₂ : ∀ (x y : E) (μ ν : ProbabilityMeasure E),
      tvDist (twoStepKernel P μ x) (twoStepKernel P ν y) ≤ 2 * (1 - lam₂))
    (hlam₂ : ∀ (x : E) (μ ν : ProbabilityMeasure E),
      tvDist (twoStepKernel P μ x) (twoStepKernel P ν x) ≤
        lam₂ * tvDist (μ : Measure E) (ν : Measure E))
    (hlam₁ : ∀ (x : E) (μ ν : ProbabilityMeasure E),
      tvDist (P μ x) (P ν x) ≤ lam₁ * tvDist (μ : Measure E) (ν : Measure E))
    (μ ν : ProbabilityMeasure E) (n : ℕ) :
    tvDist (chainLaw P μ n : Measure E) (chainLaw P ν n : Measure E) ≤
      (tvDist (μ : Measure E) (ν : Measure E) /
        (1 + (lam₂ * ((n / 2 : ℕ) : ℝ) / 2) * tvDist (μ : Measure E) (ν : Measure E))) *
        oddStepFactor lam₁ n := by
  let p : ℕ → ℝ := fun m ↦
    tvDist (chainLaw P μ (2 * m) : Measure E) (chainLaw P ν (2 * m) : Measure E) / 2
  have hp_nonneg : ∀ m, 0 ≤ p m := fun m ↦ div_nonneg tvDist_nonneg zero_le_two
  have hp_le_one : ∀ m, p m ≤ 1 := fun m ↦ by
    have h2 : tvDist (chainLaw P μ (2 * m) : Measure E) (chainLaw P ν (2 * m) : Measure E) ≤ 2 :=
      tvDist_le_add.trans_eq (by simp [Measure.real, measure_univ]; norm_num)
    dsimp [p]; linarith
  have hp_rec : ∀ m, p (m + 1) ≤ p m * (1 - lam₂ * p m) := fun m ↦ by
    dsimp [p]
    rw [chainLaw_two_mul, chainLaw_two_mul]
    exact tvDist_twoStep_div_two_le_critical P hα₂ hlam₂ hlam₂_lt.le hlam₂_pos.le
      (chainLaw P μ (2 * m)) (chainLaw P ν (2 * m))
  have heven : ∀ k : ℕ,
      p k ≤ p 0 / (1 + p 0 * lam₂ * k) := fun k ↦ by
    rcases eq_or_lt_of_le (hp_nonneg k) with hzero | hpk_pos
    · rw [← hzero]
      exact div_nonneg (hp_nonneg 0) (by positivity [hp_nonneg 0])
    · have hp_pos_le : ∀ m, m ≤ k → 0 < p m := fun m hm ↦ by
        by_contra hle
        have hm0 : p m = 0 := le_antisymm (not_lt.mp hle) (hp_nonneg m)
        have htv0 : tvDist (chainLaw P μ (2 * m) : Measure E)
            (chainLaw P ν (2 * m) : Measure E) = 0 := by
          dsimp [p] at hm0; linarith
        have hcoe : (chainLaw P μ (2 * m) : Measure E) = (chainLaw P ν (2 * m) : Measure E) :=
          tvDist_eq_zero_iff.mp htv0
        have heq : chainLaw P μ (2 * m) = chainLaw P ν (2 * m) := Subtype.ext hcoe
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
        have heq_k : chainLaw P μ (2 * k) = chainLaw P ν (2 * k) := by
          rw [hd, mul_add, chainLaw_add, heq, ← chainLaw_add]
        have hpk0 : p k = 0 := by simp [p, heq_k]
        linarith
      let a : ℕ → ℝ := positiveDecayExtension p lam₂ k
      have ha_pos_and_le : ∀ m, 0 < a m ∧ a m ≤ 1 := fun m ↦ by
        induction m with
        | zero => exact ⟨hp_pos_le 0 (Nat.zero_le k), hp_le_one 0⟩
        | succ m ih =>
          by_cases hm : m < k
          · simp only [a, positiveDecayExtension, hm, ↓reduceIte]
            exact ⟨hp_pos_le (m + 1) hm, hp_le_one (m + 1)⟩
          · simp only [a, positiveDecayExtension, hm, ↓reduceIte]
            have h1 : 0 < 1 - lam₂ * a m := by nlinarith [ih.1, ih.2]
            have h2 : 1 - lam₂ * a m ≤ 1 := by nlinarith [ih.1]
            exact ⟨mul_pos ih.1 h1, (mul_le_of_le_one_right ih.1.le h2).trans ih.2⟩
      have ha_rec : ∀ m, a (m + 1) ≤ a m * (1 - lam₂ * a m) := fun m ↦ by
        by_cases hm : m < k
        · have hm_eq : a m = p m := positiveDecayExtension_eq_of_le hm.le
          have hm1_eq : a (m + 1) = p (m + 1) := positiveDecayExtension_eq_of_le hm
          rw [hm_eq, hm1_eq]
          exact hp_rec m
        · simp only [a, positiveDecayExtension, hm, ↓reduceIte, le_refl]
      have hlem := le_div_of_rec_le_mul hlam₂_pos hlam₂_lt (fun m ↦ (ha_pos_and_le m).1)
        (ha_pos_and_le 0).2 ha_rec k
      have hk_eq : a k = p k := positiveDecayExtension_eq_of_le le_rfl
      have h0_eq : a 0 = p 0 := positiveDecayExtension_eq_of_le (Nat.zero_le k)
      rwa [hk_eq, h0_eq] at hlem
  have heven_tv : ∀ k : ℕ,
      tvDist (chainLaw P μ (2 * k) : Measure E) (chainLaw P ν (2 * k) : Measure E) ≤
        tvDist (μ : Measure E) (ν : Measure E) /
          (1 + (lam₂ * (k : ℝ) / 2) * tvDist (μ : Measure E) (ν : Measure E)) := fun k ↦ by
    have hk := heven k
    have hden_eq : 1 + p 0 * lam₂ * k =
        1 + (lam₂ * (k : ℝ) / 2) * tvDist (μ : Measure E) (ν : Measure E) := by
      dsimp [p]; ring
    rw [hden_eq] at hk
    have hmul := mul_le_mul_of_nonneg_left hk zero_le_two
    have hp0_mul : 2 * p 0 = tvDist (μ : Measure E) (ν : Measure E) := by dsimp [p]; ring
    have hpk_mul : 2 * p k =
        tvDist (chainLaw P μ (2 * k) : Measure E) (chainLaw P ν (2 * k) : Measure E) := by
      dsimp [p]; ring
    rw [hpk_mul, mul_div_assoc', hp0_mul] at hmul
    exact hmul
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hdiv : (2 * k) / 2 = k := by omega
    rw [hdiv, oddStepFactor_even (even_two_mul k), mul_one]
    exact heven_tv k
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    have hstep := tvDist_odd_step_le P hlam₁ μ ν k
    have h1 : 1 + lam₁ ≤ oddStepFactor lam₁ (2 * k + 1) := by
      simp [oddStepFactor]
    calc
      tvDist (chainLaw P μ (2 * k + 1) : Measure E) (chainLaw P ν (2 * k + 1) : Measure E)
        ≤ (1 + lam₁) * tvDist (chainLaw P μ (2 * k) : Measure E)
            (chainLaw P ν (2 * k) : Measure E) := hstep
      _ ≤ oddStepFactor lam₁ (2 * k + 1) *
            tvDist (chainLaw P μ (2 * k) : Measure E) (chainLaw P ν (2 * k) : Measure E) :=
          mul_le_mul_of_nonneg_right h1 tvDist_nonneg
      _ ≤ oddStepFactor lam₁ (2 * k + 1) *
            (tvDist (μ : Measure E) (ν : Measure E) /
              (1 + (lam₂ * (k : ℝ) / 2) * tvDist (μ : Measure E) (ν : Measure E))) :=
          mul_le_mul_of_nonneg_left (heven_tv k) (zero_le_one.trans (one_le_oddStepFactor lam₁ _))
      _ = (tvDist (μ : Measure E) (ν : Measure E) /
            (1 + (lam₂ * (k : ℝ) / 2) * tvDist (μ : Measure E) (ν : Measure E))) *
            oddStepFactor lam₁ (2 * k + 1) := by ring

/-- Combined two-step convergence estimate for any two initial probability distributions `μ, ν`
under `0 < α₂ < 1`, `0 ≤ lam₂`, two-step Dobrushin minorization constant `α₂`, two-step Lipschitz
constant `lam₂`, and one-step Lipschitz constant `lam₁`: gives exponential decay when `lam₂ < α₂`
and the sharp polynomial decay rate when `lam₂ = α₂`. -/
theorem theorem2_convergence (P : NonlinearMarkovKernel E) {α₂ lam₂ lam₁ : ℝ}
    (hα₂_pos : 0 < α₂) (hα₂_lt : α₂ < 1) (hlam₂_nonneg : 0 ≤ lam₂)
    (hα₂ : ∀ (x y : E) (μ ν : ProbabilityMeasure E),
      tvDist (twoStepKernel P μ x) (twoStepKernel P ν y) ≤ 2 * (1 - α₂))
    (hlam₂ : ∀ (x : E) (μ ν : ProbabilityMeasure E),
      tvDist (twoStepKernel P μ x) (twoStepKernel P ν x) ≤
        lam₂ * tvDist (μ : Measure E) (ν : Measure E))
    (hlam₁ : ∀ (x : E) (μ ν : ProbabilityMeasure E),
      tvDist (P μ x) (P ν x) ≤ lam₁ * tvDist (μ : Measure E) (ν : Measure E))
    (μ ν : ProbabilityMeasure E) :
    (lam₂ < α₂ → ∀ n : ℕ,
      tvDist (chainLaw P μ n : Measure E) (chainLaw P ν n : Measure E) ≤
        tvDist (μ : Measure E) (ν : Measure E) * (1 - α₂ + lam₂) ^ (n / 2) *
          oddStepFactor lam₁ n) ∧
    (lam₂ = α₂ → ∀ n : ℕ,
      tvDist (chainLaw P μ n : Measure E) (chainLaw P ν n : Measure E) ≤
        (tvDist (μ : Measure E) (ν : Measure E) /
          (1 + (lam₂ * ((n / 2 : ℕ) : ℝ) / 2) * tvDist (μ : Measure E) (ν : Measure E))) *
          oddStepFactor lam₁ n) :=
  ⟨fun _ n ↦ two_initial_measures_exp_bound P hα₂_lt hlam₂_nonneg hα₂ hlam₂ hlam₁ μ ν n,
   fun heq n ↦ two_initial_measures_sublinear_bound P (heq ▸ hα₂_pos) (heq ▸ hα₂_lt)
     (heq ▸ hα₂) (heq ▸ hlam₂) hlam₁ μ ν n⟩

end Theorem2

section Theorem1

variable {E : Type*} [MeasurableSpace E]

private lemma div_one_add_mul_le_of_le {x y c : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hc : 0 ≤ c) :
    x / (1 + c * x) ≤ y / (1 + c * y) := by
  have hx1 : 0 < 1 + c * x := by positivity
  have hy1 : 0 < 1 + c * y := by linarith [mul_le_mul_of_nonneg_left hy hc]
  rw [div_le_div_iff₀ hx1 hy1]
  nlinarith

/-- Existence and uniqueness of the invariant probability measure for a nonlinear Markov kernel `P`
on a nonempty measurable space `E`, assuming two-step Dobrushin minorization with `0 < α₂ < 1`,
two-step Lipschitz constant `0 ≤ lam₂ ≤ α₂`, and one-step Lipschitz constant `lam₁`. -/
theorem existsUnique_invariant_of_twoStep [Nonempty E] (P : NonlinearMarkovKernel E)
    {α₂ lam₂ lam₁ : ℝ} (hα₂_pos : 0 < α₂) (hα₂_lt : α₂ < 1) (hlam₂_nonneg : 0 ≤ lam₂)
    (hlam₂_le : lam₂ ≤ α₂)
    (hα₂ : ∀ (x y : E) (μ ν : ProbabilityMeasure E),
      tvDist (twoStepKernel P μ x) (twoStepKernel P ν y) ≤ 2 * (1 - α₂))
    (hlam₂ : ∀ (x : E) (μ ν : ProbabilityMeasure E),
      tvDist (twoStepKernel P μ x) (twoStepKernel P ν x) ≤
        lam₂ * tvDist (μ : Measure E) (ν : Measure E))
    (hlam₁ : ∀ (x : E) (μ ν : ProbabilityMeasure E),
      tvDist (P μ x) (P ν x) ≤ lam₁ * tvDist (μ : Measure E) (ν : Measure E)) :
    ∃! π : ProbabilityMeasure E, IsInvariant P π := by
  let μ₀ : ProbabilityMeasure E := ⟨Measure.dirac (Classical.arbitrary E), inferInstance⟩
  let seq : ℕ → ProbabilityMeasure E := chainLaw P μ₀
  have hodd_bdd : ∀ n : ℕ, oddStepFactor lam₁ n ≤ max (1 + lam₁) 1 := fun n ↦ by
    dsimp [oddStepFactor]
    by_cases hn : Odd n
    · simp [hn]
    · simp [hn]
  let C : ℝ := max (1 + lam₁) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcauchy_exists : ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ n m, n ≤ m → tvDist (seq n : Measure E) (seq m : Measure E) / 2 ≤ b n := by
    rcases lt_or_eq_of_le hlam₂_le with hlt | heq
    · let r : ℝ := 1 - α₂ + lam₂
      have hr0 : 0 ≤ r := by dsimp [r]; linarith
      have hr1 : r < 1 := by dsimp [r]; linarith
      let b : ℕ → ℝ := fun n ↦ C * r ^ (n / 2)
      refine ⟨b, fun n ↦ mul_nonneg hC_pos.le (pow_nonneg hr0 _), ?_, fun n m hnm ↦ ?_⟩
      · have hpow : Tendsto (fun n : ℕ ↦ r ^ (n / 2)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
            (tendsto_atTop_atTop.mpr fun k ↦ ⟨2 * k, fun n hn ↦ by omega⟩)
        simpa [b, mul_zero] using hpow.const_mul C
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
        have hseq_k : seq (n + k) = chainLaw P (chainLaw P μ₀ k) n := by
          dsimp [seq]; rw [Nat.add_comm n k, chainLaw_add]
        rw [hseq_k]
        have hbd := two_initial_measures_exp_bound P hα₂_lt hlam₂_nonneg hα₂ hlam₂
          hlam₁ μ₀ (chainLaw P μ₀ k) n
        have htv2 : tvDist (μ₀ : Measure E) (chainLaw P μ₀ k : Measure E) ≤ 2 :=
          tvDist_le_add.trans_eq (by simp [Measure.real, measure_univ]; norm_num)
        have h1 : tvDist (μ₀ : Measure E) (chainLaw P μ₀ k : Measure E) * r ^ (n / 2) *
            oddStepFactor lam₁ n ≤ 2 * (C * r ^ (n / 2)) := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right htv2 (pow_nonneg hr0 (n / 2)))
            (zero_le_one.trans (one_le_oddStepFactor lam₁ n))
          have := this.trans (mul_le_mul_of_nonneg_left (hodd_bdd n)
            (mul_nonneg zero_le_two (pow_nonneg hr0 (n / 2))))
          linarith
        linarith
    · subst heq
      let b : ℕ → ℝ := fun n ↦ C / (1 + lam₂ * ((n / 2 : ℕ) : ℝ))
      refine ⟨b, fun n ↦ div_nonneg hC_pos.le (by positivity), ?_, fun n m hnm ↦ ?_⟩
      · have hden : Tendsto (fun n : ℕ ↦ 1 + lam₂ * ((n / 2 : ℕ) : ℝ)) atTop atTop := by
          refine tendsto_atTop_add_const_left _ 1 ?_
          exact (Tendsto.const_mul_atTop hα₂_pos
            (tendsto_natCast_atTop_atTop.comp
              (tendsto_atTop_atTop.mpr fun k ↦ ⟨2 * k, fun n hn ↦ by omega⟩)))
        simpa [b] using tendsto_const_nhds.div_atTop hden
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
        have hseq_k : seq (n + k) = chainLaw P (chainLaw P μ₀ k) n := by
          dsimp [seq]; rw [Nat.add_comm n k, chainLaw_add]
        rw [hseq_k]
        have hbd := two_initial_measures_sublinear_bound P hα₂_pos hα₂_lt hα₂ hlam₂ hlam₁
          μ₀ (chainLaw P μ₀ k) n
        have htv2 : tvDist (μ₀ : Measure E) (chainLaw P μ₀ k : Measure E) ≤ 2 :=
          tvDist_le_add.trans_eq (by simp [Measure.real, measure_univ]; norm_num)
        have hmono := div_one_add_mul_le_of_le
          (tvDist_nonneg (μ := (μ₀ : Measure E)) (ν := (chainLaw P μ₀ k : Measure E))) htv2
          (by positivity : 0 ≤ lam₂ * ((n / 2 : ℕ) : ℝ) / 2)
        have h2 : (2 / (1 + lam₂ * ((n / 2 : ℕ) : ℝ) / 2 * 2)) * oddStepFactor lam₁ n ≤
            2 * b n := by
          have hden2 : 1 + lam₂ * ((n / 2 : ℕ) : ℝ) / 2 * 2 = 1 + lam₂ * ((n / 2 : ℕ) : ℝ) := by
            ring
          rw [hden2]
          have hpos_den : 0 < 1 + lam₂ * ((n / 2 : ℕ) : ℝ) := by positivity
          have hle_c := mul_le_mul_of_nonneg_left (hodd_bdd n) (div_nonneg zero_le_two hpos_den.le)
          exact hle_c.trans_eq (by dsimp [b, C]; ring)
        have h1 : (tvDist (μ₀ : Measure E) (chainLaw P μ₀ k : Measure E) /
            (1 + lam₂ * ((n / 2 : ℕ) : ℝ) / 2 *
              tvDist (μ₀ : Measure E) (chainLaw P μ₀ k : Measure E))) * oddStepFactor lam₁ n ≤
            (2 / (1 + lam₂ * ((n / 2 : ℕ) : ℝ) / 2 * 2)) * oddStepFactor lam₁ n :=
          mul_le_mul_of_nonneg_right hmono (zero_le_one.trans (one_le_oddStepFactor lam₁ n))
        linarith
  obtain ⟨b, hb0, hbt, hcauchy⟩ := hcauchy_exists
  obtain ⟨π, hπ_lim⟩ := exists_tvDist_limit_probabilityMeasure hb0 hbt hcauchy
  have hπ_inv : IsInvariant P π := by
    rw [isInvariant_def]
    have hle0 : tvDist (oneStepLaw P π : Measure E) (π : Measure E) ≤ 0 := by
      have ht_rhs :
          Tendsto (fun n : ℕ ↦ 2 * (1 + |lam₁| + 1) * b n + 2 * b (n + 1)) atTop (𝓝 0) := by
        simpa [mul_zero, add_zero] using
          ((hbt.const_mul (2 * (1 + |lam₁| + 1))).add
            ((hbt.comp (tendsto_add_atTop_nat 1)).const_mul 2))
      refine ge_of_tendsto ht_rhs (Eventually.of_forall fun n ↦ ?_)
      have htri := tvDist_triangle (oneStepLaw P π : Measure E)
        (seq (n + 1) : Measure E) (π : Measure E)
      have hstep1 : tvDist (oneStepLaw P π : Measure E) (seq (n + 1) : Measure E) ≤
          (1 + lam₁) * tvDist (π : Measure E) (seq n : Measure E) := by
        simpa [seq, chainLaw_succ] using tvDist_oneStepLaw_le P hlam₁ π (seq n)
      have h1lam : 1 + lam₁ ≤ 1 + |lam₁| + 1 := by linarith [le_abs_self lam₁]
      have hstep1' : (1 + lam₁) * tvDist (π : Measure E) (seq n : Measure E) ≤
          (1 + |lam₁| + 1) * (2 * b n) := by
        rw [tvDist_comm]
        exact (mul_le_mul_of_nonneg_right h1lam tvDist_nonneg).trans
          (mul_le_mul_of_nonneg_left (by linarith [hπ_lim n]) (by positivity))
      have hstep2 : tvDist (seq (n + 1) : Measure E) (π : Measure E) ≤ 2 * b (n + 1) := by
        linarith [hπ_lim (n + 1)]
      linarith
    have hcoe : (oneStepLaw P π : Measure E) = (π : Measure E) :=
      tvDist_eq_zero_iff.mp (le_antisymm hle0 tvDist_nonneg)
    exact Subtype.ext hcoe
  refine ⟨π, hπ_inv, ?_⟩
  intro ν hν_inv
  by_contra hne
  have hpos : 0 < tvDist (ν : Measure E) (π : Measure E) / 2 := by
    have h0 : tvDist (ν : Measure E) (π : Measure E) ≠ 0 := fun hz ↦ by
      have hcoe : (ν : Measure E) = (π : Measure E) := tvDist_eq_zero_iff.mp hz
      exact hne (Subtype.ext hcoe)
    exact half_pos (lt_of_le_of_ne tvDist_nonneg h0.symm)
  have h2 := tvDist_twoStep_div_two_le P hα₂ hlam₂ hα₂_lt.le hlam₂_nonneg ν π
  rw [hν_inv.chainLaw_eq 2, hπ_inv.chainLaw_eq 2] at h2
  set p₀ : ℝ := tvDist (ν : Measure E) (π : Measure E) / 2
  have hlt1 : lam₂ * (1 - p₀) + (1 - α₂) < 1 := by
    rcases lt_or_eq_of_le hlam₂_le with hlt | heq
    · have : lam₂ * (1 - p₀) ≤ lam₂ := mul_le_of_le_one_right hlam₂_nonneg (by linarith)
      linarith
    · have : 0 < lam₂ * p₀ := mul_pos (heq ▸ hα₂_pos) hpos
      linarith
  have hstrict : p₀ * (lam₂ * (1 - p₀) + (1 - α₂)) < p₀ * 1 :=
    mul_lt_mul_of_pos_left hlt1 hpos
  linarith

/-- Existence and uniqueness of the invariant probability measure `π` on a nonempty measurable
space `E` under two-step Dobrushin minorization (`0 < α₂ < 1`), two-step Lipschitz continuity
(`0 ≤ lam₂ ≤ α₂`), and one-step Lipschitz continuity (`lam₁`), together with exponential
(`lam₂ < α₂`) and sharp polynomial (`lam₂ = α₂`) convergence rates from every initial law `μ`. -/
theorem theorem1_existsUnique_invariant_and_rate [Nonempty E] (P : NonlinearMarkovKernel E)
    {α₂ lam₂ lam₁ : ℝ} (hα₂_pos : 0 < α₂) (hα₂_lt : α₂ < 1) (hlam₂_nonneg : 0 ≤ lam₂)
    (hlam₂_le : lam₂ ≤ α₂)
    (hα₂ : ∀ (x y : E) (μ ν : ProbabilityMeasure E),
      tvDist (twoStepKernel P μ x) (twoStepKernel P ν y) ≤ 2 * (1 - α₂))
    (hlam₂ : ∀ (x : E) (μ ν : ProbabilityMeasure E),
      tvDist (twoStepKernel P μ x) (twoStepKernel P ν x) ≤
        lam₂ * tvDist (μ : Measure E) (ν : Measure E))
    (hlam₁ : ∀ (x : E) (μ ν : ProbabilityMeasure E),
      tvDist (P μ x) (P ν x) ≤ lam₁ * tvDist (μ : Measure E) (ν : Measure E)) :
    (∃! π : ProbabilityMeasure E, IsInvariant P π) ∧
      ∀ π : ProbabilityMeasure E, IsInvariant P π →
        ∀ μ : ProbabilityMeasure E,
          (lam₂ < α₂ → ∀ n : ℕ,
            tvDist (chainLaw P μ n : Measure E) (π : Measure E) ≤
              tvDist (μ : Measure E) (π : Measure E) * (1 - α₂ + lam₂) ^ (n / 2) *
                oddStepFactor lam₁ n) ∧
          (lam₂ = α₂ → ∀ n : ℕ,
            tvDist (chainLaw P μ n : Measure E) (π : Measure E) ≤
              (tvDist (μ : Measure E) (π : Measure E) /
                (1 + (lam₂ * ((n / 2 : ℕ) : ℝ) / 2) * tvDist (μ : Measure E) (π : Measure E))) *
                oddStepFactor lam₁ n) := by
  have huniq :=
    existsUnique_invariant_of_twoStep P hα₂_pos hα₂_lt hlam₂_nonneg hlam₂_le hα₂ hlam₂ hlam₁
  refine ⟨huniq, fun π hπ_inv μ ↦ ?_⟩
  have h2 := theorem2_convergence P hα₂_pos hα₂_lt hlam₂_nonneg hα₂ hlam₂ hlam₁ μ π
  refine ⟨fun hlt n ↦ ?_, fun heq n ↦ ?_⟩
  · simpa only [hπ_inv.chainLaw_eq n] using h2.1 hlt n
  · simpa only [hπ_inv.chainLaw_eq n] using h2.2 heq n

end Theorem1

end Papers.arxiv_2105_09677
