module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Royi Jacobovic, "Recursive Construction of
   a Nash Equilibrium in a Two-Player Nonzero-Sum Stopping Game with Asymmetric Information",
   arXiv:2112.06527, https://arxiv.org/abs/2112.06527, DOI: https://doi.org/10.1137/21m1465044.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_06527.RefutedWitnessHelpers

import TauCeti.Probability.Process.StoppedValue

/-!
# Standing-Hypothesis Non-Vacuity and Monotonicity/Stopping-Time Disproofs (`arXiv:2112.06527`)

This module formalizes:
1. A joint standing-hypothesis non-vacuity witness showing that all Section 2 model assumptions
   (including strict payoff dominance `Y1 < X1`, `Y2 < X2`, strict information asymmetry
   `𝒢 1 < ℱ 1`, and non-constant payoffs) are simultaneously satisfiable.
2. Explicit `Bool` fair-coin counterexamples refuting the Lemma at `main.tex:406-409`, showing
   that both stopping-time measurability and almost-sure nonincreasing monotonicity fail at
   `n = 3` for both `τ_n` (without `Y1 ≤ X1`) and `ν_n` (even under strict `Y1 < X1`).

## Main declarations

* `Papers.arxiv_2112_06527.nonvacuity_stopping_game_hypotheses`: joint satisfiability of all
  Section 2 assumptions with strict dominance and strict information asymmetry.
* `Papers.arxiv_2112_06527.disproof_lemma_monotonicity_stopping_tau`,
  `Papers.arxiv_2112_06527.disproof_lemma_monotonicity_stopping_tau_canonical`: counterexample at
  `n = 3` where `τ 3` fails both `IsStoppingTime stepFiltration (τ 3)` and `τ 3 ≤ τ 2` a.s.
* `Papers.arxiv_2112_06527.disproof_lemma_monotonicity_stopping_nu`,
  `Papers.arxiv_2112_06527.disproof_lemma_monotonicity_stopping_nu_canonical`: counterexample at
  `n = 3` under strict `Y1 < X1` where `ν 3` fails `IsStoppingTime` (both for `𝒢^{τ 2}` and `𝒢`)
  and fails `ν 3 ≤ ν 2` a.s.

## Source correspondence

* `sec: description` (`main.tex:112-153`):
  `nonvacuity_stopping_game_hypotheses`.
* Lemma (`main.tex:406-409`):
  `disproof_lemma_monotonicity_stopping_tau`, `disproof_lemma_monotonicity_stopping_nu` and their
  `_canonical` specializations.

## Formalization Notes

The Lemma at `main.tex:406-409` claims `τ_n ∈ 𝒯(𝔽)`,
`ν_n ∈ 𝒯(𝔾^{τ_{n-1}})` (printed with typo `𝔾^τ` at line 408), and `P`-a.s. nonincreasing
monotonicity for all `n ≥ 1`. Both claims are false at `n = 3` for both sequences.
-/

public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2112_06527

private lemma stoppedValue_const_bool {X : ℕ → Bool → ℝ} {k : ℕ} {b : Bool} :
    stoppedValue X (fun _ ↦ (k : WithTop ℕ)) b = X k b :=
  stoppedValue_of_eq (i := k) (τ := fun _ : Bool ↦ (k : WithTop ℕ)) (ω := b)
    (Nat.cast_withTop k)

private lemma stoppedValue_eq_of_cast {X : ℕ → Bool → ℝ} {σ : Bool → WithTop ℕ} {k : ℕ} {b : Bool}
    (h : σ b = (k : WithTop ℕ)) :
    stoppedValue X σ b = X k b :=
  stoppedValue_of_eq (i := k) (h.trans (Nat.cast_withTop k))

section NonVacuity

/-- Joint non-vacuity witness showing that all Section 2 standing assumptions of the stopping
game (`0 < T`, probability space, `𝒢 ≤ ℱ` with strict asymmetry `𝒢 1 < ℱ 1`, `IsClassD` for all
four processes, strict dominance `Y1 < X1` and `Y2 < X2`, and non-constant `X1, X2`) are
simultaneously satisfied on `Bool` with `fairCoin`. -/
theorem nonvacuity_stopping_game_hypotheses :
    ∃ (T : ℕ) (ℱ 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X1 Y1 X2 Y2 : ℕ → Bool → ℝ),
      0 < T ∧ IsProbabilityMeasure fairCoin ∧ 𝒢 ≤ ℱ ∧ 𝒢 1 < ℱ 1 ∧
      IsClassD fairCoin ℱ T X1 ∧ IsClassD fairCoin ℱ T Y1 ∧
      IsClassD fairCoin 𝒢 T X2 ∧ IsClassD fairCoin 𝒢 T Y2 ∧
      (∀ t ≤ T, ∀ b, Y1 t b < X1 t b) ∧ (∀ t ≤ T, ∀ b, Y2 t b < X2 t b) ∧
      X1 1 true ≠ X1 1 false ∧ X2 2 true ≠ X2 2 false := by
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun t ↦ if t < 2 then ⊥ else ⊤
      mono' := fun i j hij ↦ by
        dsimp only
        split_ifs with hi hj hj
        · exact le_rfl
        · exact bot_le
        · omega
        · exact le_rfl
      le' := fun t ↦ by split_ifs <;> [exact bot_le; exact le_rfl] }
  let X1 : ℕ → Bool → ℝ := fun t b ↦ if t = 1 then (if b then 2 else 1) else 1
  let Y1 : ℕ → Bool → ℝ := fun _ _ ↦ 0
  let X2 : ℕ → Bool → ℝ := fun t b ↦ if t = 2 then (if b then 2 else 1) else 1
  let Y2 : ℕ → Bool → ℝ := fun _ _ ↦ 0
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  have h𝒢_le : 𝒢 ≤ stepFiltration := fun t ↦ by
    cases t with
    | zero => simp [𝒢]
    | succ t => rw [stepFiltration_succ]; exact le_top
  have hX2_cd : IsClassD fairCoin 𝒢 2 X2 := by
    rw [isClassD_iff_integrable]
    refine ⟨fun t ↦ ?_, fun _ _ ↦ Integrable.of_finite⟩
    by_cases ht : t < 2
    · have hconst : X2 t = fun _ ↦ 1 := funext fun b ↦ by
        simp only [X2, show t ≠ 2 by omega, ↓reduceIte]
      rw [hconst]
      exact stronglyMeasurable_const
    · have htop : 𝒢 t = ⊤ := ite_eq_right_iff.mpr fun h ↦ absurd h ht
      rw [htop]
      exact StronglyMeasurable.of_discrete
  have hY2_cd : IsClassD fairCoin 𝒢 2 Y2 :=
    (isClassD_constBotFiltration (T := 2) fun _ _ ↦ rfl).mono_filtration
      fun t ↦ by rw [constBotFiltration_apply]; exact bot_le
  refine ⟨2, stepFiltration, 𝒢, X1, Y1, X2, Y2, by decide, isProbabilityMeasure_fairCoin,
    h𝒢_le, ?_, isClassD_stepFiltration (fun _ ↦ rfl), isClassD_stepFiltration (fun _ ↦ rfl),
    hX2_cd, hY2_cd, ?_, ?_, ?_, ?_⟩
  · simpa [𝒢] using bot_lt_top_bool
  · intro t _ b; simp only [X1, Y1]; split_ifs <;> norm_num
  · intro t _ b; simp only [X2, Y2]; split_ifs <;> norm_num
  · simp [X1]
  · simp [X2]

end NonVacuity

section MonotonicityDisproofTau

private lemma mono_step1_A {W1 W2 : ℕ → ℕ → Bool → ℝ}
    {τTilde τ νTilde ν θ : ℕ → Bool → WithTop ℕ} {V : ℕ → ℕ → Bool → EReal}
    (hrec : IsGameRecursion fairCoin stepFiltration stepFiltration 3
      monoTauX1 monoTauY1 monoTauX2 (fun _ _ ↦ 0) W1 W2 τTilde τ νTilde ν θ V) :
    τ 2 = (fun _ ↦ (0 : WithTop ℕ)) ∧
      ν 2 = (fun b ↦ if b then ((1 : ℕ) : WithTop ℕ) else ((2 : ℕ) : WithTop ℕ)) := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  obtain ⟨hτ1, hν1, hτm, hW1, hW2, _, hstep⟩ := isGameRecursion_iff.mp hrec
  obtain ⟨hτT, hτs, hνT, hνs, _⟩ := hstep 1 le_rfl
  have hpay1 : ∀ σ, IsGameStoppingTime fairCoin stepFiltration 0 3 σ →
      ∀ b, player1StepPayoff 3 monoTauX1 monoTauY1 σ (ν 1) b = stoppedValue monoTauX1 σ b := by
    intro σ hσ b
    obtain ⟨_, _, hk3, hk⟩ := isGameStoppingTime_bool_mem hσ b
    rw [hν1]
    exact player1StepPayoff_at_T (hk ▸ WithTop.coe_le_coe.mpr hk3)
  have hW1_0 : ∀ b, W1 1 0 b = 7 := by
    refine essSup_eq_of_bot stepFiltration 0 3 stepFiltration_zero
      (fun σ ↦ player1StepPayoff 3 monoTauX1 monoTauY1 σ (ν 1))
      (hW1 1 le_rfl 0 (by decide)).1 (hW1 1 le_rfl 0 (by decide)).2 7 ?_ ?_
    · intro σ hσ
      rw [integral_fairCoin]
      rcases isGameStoppingTime_bot_at_cases hσ stepFiltration_zero with rfl | hge1
      · rw [hpay1 _ hσ true, hpay1 _ hσ false, stoppedValue_const_bool, stoppedValue_const_bool]
        simp; norm_num
      · have hle : ∀ b, player1StepPayoff 3 monoTauX1 monoTauY1 σ (ν 1) b ≤
            if b then 3 else 10 := fun b ↦ by
          rw [hpay1 σ hσ b]
          obtain ⟨k, _, hk3, hk⟩ := isGameStoppingTime_bool_mem hσ b
          have hk1 : 1 ≤ k := by have hgb := hge1 b; rw [hk] at hgb; exact_mod_cast hgb
          rw [stoppedValue_of_eq hk]
          rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;>
            cases b <;> simp
        have h1 := hle true; have h2 := hle false
        simp only [↓reduceIte] at h1
        simp only [Bool.false_eq_true, ↓reduceIte] at h2
        linarith
    · have hσ0 : IsGameStoppingTime fairCoin stepFiltration 0 3
          (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) :=
        isGameStoppingTime_const fairCoin stepFiltration le_rfl (by decide)
      refine ⟨fun _ ↦ ((0 : ℕ) : WithTop ℕ), hσ0, ?_⟩
      rw [integral_fairCoin, hpay1 _ hσ0 true, hpay1 _ hσ0 false,
        stoppedValue_const_bool, stoppedValue_const_bool]
      simp; norm_num
  have hτ2 : τ 2 = fun _ ↦ (0 : WithTop ℕ) := by
    have hhit : ∀ b, hittingTime 3 (W1 1) monoTauX1 b = ((0 : ℕ) : WithTop ℕ) := fun b ↦
      hittingTime_eq_coe_of (t := 0) (by decide) (by rw [hW1_0]; simp)
        (fun _ hs ↦ absurd hs (Nat.not_lt_zero _))
    ext b
    rw [hτs, hτT]
    simp only [hhit b, hν1]
    simp
  have hτ1_c : (∀ s : ℕ, MeasurableSet {b : Bool | τ 1 b ≤ (s : WithTop ℕ)}) :=
    fun _ ↦ measurableSet_le (hτm 1 le_rfl) measurable_const
  have hfilt : enlargedFiltration stepFiltration (τ 1) hτ1_c = stepFiltration :=
    enlargedFiltration_eq_of_eq_const stepFiltration hτ1_c hτ1
  have hpay2 : ∀ σ, IsGameStoppingTime fairCoin stepFiltration 0 3 σ →
      ∀ b, payoff2 monoTauX2 (fun _ _ ↦ 0) (τ 1) σ b = stoppedValue monoTauX2 σ b := by
    intro σ hσ b
    obtain ⟨k, _, hk3, hk⟩ := isGameStoppingTime_bool_mem hσ b
    rw [hτ1, payoff2_apply, hk, stoppedValue_of_eq hk]
    split_ifs with hlt
    · rfl
    · have hk3' : k = 3 := Nat.le_antisymm hk3 (by exact_mod_cast not_lt.mp hlt)
      subst hk3'
      rw [stoppedValue_eq_of_cast (k := 3) (by simp)]
      simp
  have hW2_0 : ∀ b, W2 1 0 b = 10 := by
    have h0 := hW2 1 le_rfl 0 (by decide) hτ1_c
    have hm0 : enlargedFiltration stepFiltration (τ 1) hτ1_c 0 = ⊥ := by
      rw [hfilt, stepFiltration_zero]
    refine essSup_eq_of_bot (enlargedFiltration stepFiltration (τ 1) hτ1_c) 0 3 hm0
      (payoff2 monoTauX2 (fun _ _ ↦ 0) (τ 1)) h0.1 h0.2 10 ?_ ?_
    · intro σ hσ
      rw [hfilt] at hσ
      rw [integral_fairCoin]
      have hle : ∀ b, payoff2 monoTauX2 (fun _ _ ↦ 0) (τ 1) σ b ≤ 10 := fun b ↦ by
        rw [hpay2 σ hσ b]
        obtain ⟨k, _, hk3, hk⟩ := isGameStoppingTime_bool_mem hσ b
        rw [stoppedValue_of_eq hk]
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          cases b <;> simp
      linarith [hle true, hle false]
    · let σw : Bool → WithTop ℕ := fun b ↦ if b then ((1 : ℕ) : WithTop ℕ) else 2
      have hσw : IsGameStoppingTime fairCoin
          (enlargedFiltration stepFiltration (τ 1) hτ1_c) 0 3 σw := by
        rw [hfilt]
        exact (isGameStoppingTime_of_top_at (stepFiltration_succ 0)
          (fun b ↦ by cases b <;> simp [σw])
          (fun b ↦ by cases b <;> decide)).mono_start (Nat.zero_le 1)
      refine ⟨σw, hσw, ?_⟩
      rw [hfilt] at hσw
      rw [integral_fairCoin, hpay2 σw hσw true, hpay2 σw hσw false,
        stoppedValue_eq_of_cast (k := 1) (by simp [σw]),
        stoppedValue_eq_of_cast (k := 2) (by simp [σw])]
      simp; norm_num
  have hW2_1 : ∀ b, W2 1 1 b = 10 := by
    have h1 := hW2 1 le_rfl 1 (by decide) hτ1_c
    have hm1 : enlargedFiltration stepFiltration (τ 1) hτ1_c 1 = ⊤ := by
      rw [hfilt, stepFiltration_succ]
    refine essSup_eq_of_top (enlargedFiltration stepFiltration (τ 1) hτ1_c) 1 3 hm1
      fairCoin_singleton_ne_zero (payoff2 monoTauX2 (fun _ _ ↦ 0) (τ 1)) h1.2 (fun _ ↦ 10) ?_ ?_
    · intro σ hσ b
      rw [hfilt] at hσ
      rw [hpay2 σ (hσ.mono_start (Nat.zero_le 1)) b]
      obtain ⟨k, _, hk3, hk⟩ := isGameStoppingTime_bool_mem hσ b
      rw [stoppedValue_of_eq hk]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
        cases b <;> simp
    · intro b
      let σw : Bool → WithTop ℕ := fun b' ↦ if b' then ((1 : ℕ) : WithTop ℕ) else 2
      have hσw : IsGameStoppingTime fairCoin
          (enlargedFiltration stepFiltration (τ 1) hτ1_c) 1 3 σw := by
        rw [hfilt]
        exact isGameStoppingTime_of_top_at (stepFiltration_succ 0)
          (fun b' ↦ by cases b' <;> simp [σw])
          (fun b' ↦ by cases b' <;> decide)
      refine ⟨σw, hσw, ?_⟩
      rw [hfilt] at hσw
      rw [hpay2 σw (hσw.mono_start (Nat.zero_le 1)) b]
      cases b <;>
        [rw [stoppedValue_eq_of_cast (k := 2) (by simp [σw])];
         rw [stoppedValue_eq_of_cast (k := 1) (by simp [σw])]] <;> simp
  have hW2_2 : ∀ b, W2 1 2 b = if b then 0 else 10 := by
    have h2 := hW2 1 le_rfl 2 (by decide) hτ1_c
    have hm2 : enlargedFiltration stepFiltration (τ 1) hτ1_c 2 = ⊤ := by
      rw [hfilt, stepFiltration_succ]
    refine essSup_eq_of_top (enlargedFiltration stepFiltration (τ 1) hτ1_c) 2 3 hm2
      fairCoin_singleton_ne_zero (payoff2 monoTauX2 (fun _ _ ↦ 0) (τ 1)) h2.2
      (fun b ↦ if b then 0 else 10) ?_ ?_
    · intro σ hσ b
      rw [hfilt] at hσ
      rw [hpay2 σ (hσ.mono_start (Nat.zero_le 2)) b]
      obtain ⟨k, hk2, hk3, hk⟩ := isGameStoppingTime_bool_mem hσ b
      rw [stoppedValue_of_eq hk]
      rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;> cases b <;> simp
    · intro b
      have hσ2 : IsGameStoppingTime fairCoin
          (enlargedFiltration stepFiltration (τ 1) hτ1_c) 2 3
          (fun _ ↦ ((2 : ℕ) : WithTop ℕ)) :=
        isGameStoppingTime_const fairCoin _ le_rfl (by decide)
      refine ⟨fun _ ↦ ((2 : ℕ) : WithTop ℕ), hσ2, ?_⟩
      rw [hfilt] at hσ2
      rw [hpay2 _ (hσ2.mono_start (Nat.zero_le 2)) b, stoppedValue_const_bool]
      cases b <;> simp
  have hν2 : ν 2 = fun b ↦ if b then ((1 : ℕ) : WithTop ℕ) else ((2 : ℕ) : WithTop ℕ) := by
    have hhit_t : hittingTime 3 (W2 1) monoTauX2 true = ((1 : ℕ) : WithTop ℕ) :=
      hittingTime_eq_coe_of (t := 1) (by decide) (by rw [hW2_1]; simp) fun s hs ↦ by
        obtain rfl : s = 0 := by omega
        rw [hW2_0]; simp
    have hhit_f : hittingTime 3 (W2 1) monoTauX2 false = ((2 : ℕ) : WithTop ℕ) :=
      hittingTime_eq_coe_of (t := 2) (by decide) (by rw [hW2_2]; simp) fun s hs ↦ by
        rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
        · rw [hW2_0]; simp
        · rw [hW2_1]; simp
    ext b
    rw [hνs, hνT]
    cases b
    · simp only [hhit_f, hτ1, hν1]; decide
    · simp only [hhit_t, hτ1, hν1]; decide
  exact ⟨hτ2, hν2⟩

private lemma mono_step2_A {W1 W2 : ℕ → ℕ → Bool → ℝ}
    {τTilde τ νTilde ν θ : ℕ → Bool → WithTop ℕ} {V : ℕ → ℕ → Bool → EReal}
    (hrec : IsGameRecursion fairCoin stepFiltration stepFiltration 3
      monoTauX1 monoTauY1 monoTauX2 (fun _ _ ↦ 0) W1 W2 τTilde τ νTilde ν θ V)
    (hτ2 : τ 2 = fun _ ↦ (0 : WithTop ℕ))
    (hν2 : ν 2 = fun b ↦ if b then ((1 : ℕ) : WithTop ℕ) else ((2 : ℕ) : WithTop ℕ)) :
    τ 3 = fun b ↦ if b then (0 : WithTop ℕ) else ((1 : ℕ) : WithTop ℕ) := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  obtain ⟨_, _, _, hW1, _, _, hstep⟩ := isGameRecursion_iff.mp hrec
  obtain ⟨hτT, hτs, _, _, _⟩ := hstep 2 (by decide)
  have hpay : ∀ σ, IsGameStoppingTime fairCoin stepFiltration 0 3 σ →
      (∀ hge : ((1 : ℕ) : WithTop ℕ) ≤ σ true,
        player1StepPayoff 3 monoTauX1 monoTauY1 σ (ν 2) true = 5) ∧
      (∀ hge : ((1 : ℕ) : WithTop ℕ) ≤ σ false,
        player1StepPayoff 3 monoTauX1 monoTauY1 σ (ν 2) false = 10) := by
    intro σ hσ
    constructor
    · intro hge
      obtain ⟨k, _, hk3, hk⟩ := isGameStoppingTime_bool_mem hσ true
      have hk1 : 1 ≤ k := by rw [hk] at hge; exact_mod_cast hge
      rw [player1StepPayoff_apply, hν2, hk]
      simp only [↓reduceIte]
      have hnotlt : ¬ (k : WithTop ℕ) < ((1 : ℕ) : WithTop ℕ) :=
        not_lt.mpr (WithTop.coe_le_coe.mpr hk1)
      rw [ite_eq_right hnotlt, ite_eq_right (by decide), ite_eq_left (by decide),
        stoppedValue_eq_of_cast (k := 1) (by simp)]
      simp
    · intro hge
      obtain ⟨k, _, hk3, hk⟩ := isGameStoppingTime_bool_mem hσ false
      have hk1 : 1 ≤ k := by rw [hk] at hge; exact_mod_cast hge
      rw [player1StepPayoff_apply, hν2, hk]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
      · rw [ite_eq_left (by decide), stoppedValue_eq_of_cast (k := 1) hk]; simp
      · rw [ite_eq_right (lt_irrefl _), ite_eq_right (by decide), ite_eq_left (by decide),
          stoppedValue_eq_of_cast (k := 2) (by simp)]
        simp
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
          stoppedValue_eq_of_cast (k := 2) (by simp)]
        simp
  have hW1_0 : ∀ b, W1 2 0 b = (15 / 2 : ℝ) := by
    refine essSup_eq_of_bot stepFiltration 0 3 stepFiltration_zero
      (fun σ ↦ player1StepPayoff 3 monoTauX1 monoTauY1 σ (ν 2))
      (hW1 2 (by decide) 0 (by decide)).1 (hW1 2 (by decide) 0 (by decide)).2 (15 / 2) ?_ ?_
    · intro σ hσ
      rw [integral_fairCoin]
      rcases isGameStoppingTime_bot_at_cases hσ stepFiltration_zero with rfl | hge1
      · have htrue : player1StepPayoff 3 monoTauX1 monoTauY1
            (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) (ν 2) true = 7 := by
          rw [player1StepPayoff_apply, hν2]
          simp only [↓reduceIte]
          rw [ite_eq_left (by decide), stoppedValue_const_bool]
          simp
        have hfalse : player1StepPayoff 3 monoTauX1 monoTauY1
            (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) (ν 2) false = 7 := by
          rw [player1StepPayoff_apply, hν2]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ite_eq_left (by decide), stoppedValue_const_bool]
          simp
        rw [htrue, hfalse]; norm_num
      · rw [(hpay σ hσ).1 (hge1 true), (hpay σ hσ).2 (hge1 false)]
        norm_num
    · have hσ1 : IsGameStoppingTime fairCoin stepFiltration 0 3
          (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) :=
        isGameStoppingTime_const fairCoin stepFiltration (k := 1) (Nat.zero_le 1) (by decide)
      refine ⟨fun _ ↦ ((1 : ℕ) : WithTop ℕ), hσ1, ?_⟩
      rw [integral_fairCoin, (hpay _ hσ1).1 le_rfl, (hpay _ hσ1).2 le_rfl]
      norm_num
  have hW1_ge1 : ∀ t ∈ ({1, 2, 3} : Finset ℕ), ∀ b, W1 2 t b = if b then 5 else 10 := by
    intro t ht b
    have ht1 : 1 ≤ t := by
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact le_rfl
      · rcases Finset.mem_insert.mp ht with rfl | ht
        · decide
        · rcases Finset.mem_singleton.mp ht with rfl; decide
    have ht3 : t ≤ 3 := by
      rcases Finset.mem_insert.mp ht with rfl | ht
      · decide
      · rcases Finset.mem_insert.mp ht with rfl | ht
        · decide
        · rcases Finset.mem_singleton.mp ht with rfl; decide
    have hm : stepFiltration t = ⊤ := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht1
      exact stepFiltration_succ m
    refine essSup_eq_of_top stepFiltration t 3 hm fairCoin_singleton_ne_zero
      (fun σ ↦ player1StepPayoff 3 monoTauX1 monoTauY1 σ (ν 2))
      (hW1 2 (by decide) t ht3).2 (fun b' ↦ if b' then 5 else 10) ?_ ?_ b
    · intro σ hσ b'
      have hge1 : ((1 : ℕ) : WithTop ℕ) ≤ σ b' :=
        (WithTop.coe_le_coe.mpr ht1).trans (ae_iff_forall_bool.mp hσ.ae_ge b')
      have hσ0 := hσ.mono_start (Nat.zero_le t)
      cases b'
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ((hpay σ hσ0).2 hge1).le
      · simp only [↓reduceIte]
        exact ((hpay σ hσ0).1 hge1).le
    · intro b'
      let σt : Bool → WithTop ℕ := fun _ ↦ (t : WithTop ℕ)
      have hσt : IsGameStoppingTime fairCoin stepFiltration t 3 σt :=
        isGameStoppingTime_const fairCoin stepFiltration le_rfl ht3
      have hσ0 := hσt.mono_start (Nat.zero_le t)
      have hge1 : ((1 : ℕ) : WithTop ℕ) ≤ σt b' := WithTop.coe_le_coe.mpr ht1
      refine ⟨σt, hσt, ?_⟩
      cases b'
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ((hpay σt hσ0).2 hge1).ge
      · simp only [↓reduceIte]
        exact ((hpay σt hσ0).1 hge1).ge
  have hhit_t : hittingTime 3 (W1 2) monoTauX1 true = ⊤ := by
    rw [hittingTime_eq_top_iff]
    intro t ht3
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
    · rw [hW1_0 true]; simp; norm_num
    · rw [hW1_ge1 1 (by decide) true]; simp
    · rw [hW1_ge1 2 (by decide) true]; simp
    · rw [hW1_ge1 3 (by decide) true]; simp
  have hhit_f : hittingTime 3 (W1 2) monoTauX1 false = ((1 : ℕ) : WithTop ℕ) :=
    hittingTime_eq_coe_of (t := 1) (by decide) (by rw [hW1_ge1 1 (by decide) false]; simp)
      fun s hs ↦ by
        obtain rfl : s = 0 := by omega
        rw [hW1_0 false]; simp; norm_num
  ext b
  rw [hτs, hτT]
  cases b
  · simp only [hhit_f, hν2]; simp
  · simp only [hhit_t, hν2, hτ2]; simp

/-- Part A of the monotonicity/stopping-time disproof: counterexample at `n = 3` where `τ 3` is
neither an `ℱ`-stopping time nor `P`-a.s. bounded above by `τ 2`. -/
theorem disproof_lemma_monotonicity_stopping_tau :
    IsProbabilityMeasure fairCoin ∧
    IsClassD fairCoin stepFiltration 3 monoTauX1 ∧
    IsClassD fairCoin stepFiltration 3 monoTauY1 ∧
    IsClassD fairCoin stepFiltration 3 monoTauX2 ∧
    IsClassD fairCoin stepFiltration 3 (fun _ _ ↦ (0 : ℝ)) ∧
    ∀ W1 W2 τTilde τ νTilde ν θ V,
      IsGameRecursion fairCoin stepFiltration stepFiltration 3
        monoTauX1 monoTauY1 monoTauX2 (fun _ _ ↦ (0 : ℝ)) W1 W2 τTilde τ νTilde ν θ V →
      τ 2 = (fun _ ↦ (0 : WithTop ℕ)) ∧
      ν 2 = (fun b ↦ if b then ((1 : ℕ) : WithTop ℕ) else ((2 : ℕ) : WithTop ℕ)) ∧
      τ 3 = (fun b ↦ if b then (0 : WithTop ℕ) else ((1 : ℕ) : WithTop ℕ)) ∧
      ¬ IsStoppingTime stepFiltration (τ 3) ∧
      ¬ ∀ᵐ b ∂fairCoin, τ 3 b ≤ τ 2 b := by
  refine ⟨isProbabilityMeasure_fairCoin, isClassD_stepFiltration (fun _ ↦ by simp),
    isClassD_stepFiltration (fun _ ↦ by simp), isClassD_stepFiltration (fun _ ↦ by simp),
    isClassD_stepFiltration (fun _ ↦ rfl), fun W1 W2 τTilde τ νTilde ν θ V hrec ↦ ?_⟩
  obtain ⟨hτ2, hν2⟩ := mono_step1_A hrec
  have hτ3 := mono_step2_A hrec hτ2 hν2
  refine ⟨hτ2, hν2, hτ3, ?_, ?_⟩
  · intro hstop
    have hm : MeasurableSet[⊥] {b : Bool | τ 3 b ≤ (0 : WithTop ℕ)} :=
      stepFiltration_zero ▸ hstop 0
    have hset : {b : Bool | τ 3 b ≤ (0 : WithTop ℕ)} = {true} := by
      ext b; rw [hτ3]; cases b <;> simp
    rw [hset] at hm
    rcases MeasurableSpace.measurableSet_bot_iff.mp hm with hemp | huniv
    · exact Set.singleton_ne_empty true hemp
    · have hf : false ∈ ({true} : Set Bool) := huniv ▸ Set.mem_univ false
      simp at hf
  · intro hle
    have hfalse := (ae_iff_forall_bool.mp hle) false
    rw [hτ2, hτ3] at hfalse
    simp at hfalse

/-- Canonical specialization of `disproof_lemma_monotonicity_stopping_tau` to `tauSeq` and
`nuSeq`. -/
theorem disproof_lemma_monotonicity_stopping_tau_canonical :
    let τ := tauSeq fairCoin stepFiltration stepFiltration 3
      monoTauX1 monoTauY1 monoTauX2 (fun _ _ ↦ (0 : ℝ))
    let ν := nuSeq fairCoin stepFiltration stepFiltration 3
      monoTauX1 monoTauY1 monoTauX2 (fun _ _ ↦ (0 : ℝ))
    τ 2 = (fun _ ↦ (0 : WithTop ℕ)) ∧
    ν 2 = (fun b ↦ if b then ((1 : ℕ) : WithTop ℕ) else ((2 : ℕ) : WithTop ℕ)) ∧
    τ 3 = (fun b ↦ if b then (0 : WithTop ℕ) else ((1 : ℕ) : WithTop ℕ)) ∧
    ¬ IsStoppingTime stepFiltration (τ 3) ∧
    ¬ ∀ᵐ b ∂fairCoin, τ 3 b ≤ τ 2 b := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  have h := (disproof_lemma_monotonicity_stopping_tau).2.2.2.2.2
  exact h _ _ _ _ _ _ _ _ (isGameRecursion_canonical
    (isClassD_stepFiltration (fun _ ↦ by simp)) (isClassD_stepFiltration (fun _ ↦ by simp))
    (isClassD_stepFiltration (fun _ ↦ by simp)) (isClassD_stepFiltration (fun _ ↦ rfl)))

end MonotonicityDisproofTau

section MonotonicityDisproofNu

private lemma mono_step1_B {W1 W2 : ℕ → ℕ → Bool → ℝ}
    {τTilde τ νTilde ν θ : ℕ → Bool → WithTop ℕ} {V : ℕ → ℕ → Bool → EReal}
    (hrec : IsGameRecursion fairCoin stepFiltration stepFiltration 3
      monoTauX2 (fun _ _ ↦ (-1 : ℝ)) monoTauX1 monoTauY1 W1 W2 τTilde τ νTilde ν θ V) :
    τ 2 = (fun b ↦ if b then ((1 : ℕ) : WithTop ℕ) else ((2 : ℕ) : WithTop ℕ)) ∧
      ν 2 = (fun _ ↦ (0 : WithTop ℕ)) := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  obtain ⟨hτ1, hν1, hτm, hW1, hW2, _, hstep⟩ := isGameRecursion_iff.mp hrec
  obtain ⟨hτT, hτs, hνT, hνs, _⟩ := hstep 1 le_rfl
  have hpay1 : ∀ σ, IsGameStoppingTime fairCoin stepFiltration 0 3 σ →
      ∀ b, player1StepPayoff 3 monoTauX2 (fun _ _ ↦ (-1 : ℝ)) σ (ν 1) b =
        stoppedValue monoTauX2 σ b := by
    intro σ hσ b
    obtain ⟨_, _, hk3, hk⟩ := isGameStoppingTime_bool_mem hσ b
    rw [hν1]
    exact player1StepPayoff_at_T (hk ▸ WithTop.coe_le_coe.mpr hk3)
  let σw : Bool → WithTop ℕ := fun b ↦ if b then ((1 : ℕ) : WithTop ℕ) else 2
  have hσw1 : IsGameStoppingTime fairCoin stepFiltration 1 3 σw :=
    isGameStoppingTime_of_top_at (stepFiltration_succ 0)
      (fun b ↦ by cases b <;> simp [σw])
      (fun b ↦ by cases b <;> decide)
  have hσw0 : IsGameStoppingTime fairCoin stepFiltration 0 3 σw :=
    hσw1.mono_start (Nat.zero_le 1)
  have hW1_0 : ∀ b, W1 1 0 b = 10 := by
    refine essSup_eq_of_bot stepFiltration 0 3 stepFiltration_zero
      (fun σ ↦ player1StepPayoff 3 monoTauX2 (fun _ _ ↦ (-1 : ℝ)) σ (ν 1))
      (hW1 1 le_rfl 0 (by decide)).1 (hW1 1 le_rfl 0 (by decide)).2 10 ?_ ?_
    · intro σ hσ
      rw [integral_fairCoin]
      have hle : ∀ b, player1StepPayoff 3 monoTauX2 (fun _ _ ↦ (-1 : ℝ)) σ (ν 1) b ≤ 10 :=
        fun b ↦ by
          rw [hpay1 σ hσ b]
          obtain ⟨k, _, hk3, hk⟩ := isGameStoppingTime_bool_mem hσ b
          rw [stoppedValue_of_eq hk]
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
            cases b <;> simp
      linarith [hle true, hle false]
    · refine ⟨σw, hσw0, ?_⟩
      rw [integral_fairCoin, hpay1 _ hσw0 true, hpay1 _ hσw0 false,
        stoppedValue_eq_of_cast (k := 1) (by simp [σw]),
        stoppedValue_eq_of_cast (k := 2) (by simp [σw])]
      simp; norm_num
  have hW1_1 : ∀ b, W1 1 1 b = 10 := by
    refine essSup_eq_of_top stepFiltration 1 3 (stepFiltration_succ 0) fairCoin_singleton_ne_zero
      (fun σ ↦ player1StepPayoff 3 monoTauX2 (fun _ _ ↦ (-1 : ℝ)) σ (ν 1))
      (hW1 1 le_rfl 1 (by decide)).2 (fun _ ↦ 10) ?_ ?_
    · intro σ hσ b
      rw [hpay1 σ (hσ.mono_start (Nat.zero_le 1)) b]
      obtain ⟨k, _, hk3, hk⟩ := isGameStoppingTime_bool_mem hσ b
      rw [stoppedValue_of_eq hk]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
        cases b <;> simp
    · intro b
      refine ⟨σw, hσw1, ?_⟩
      rw [hpay1 σw hσw0 b]
      cases b <;>
        [rw [stoppedValue_eq_of_cast (k := 2) (by simp [σw])];
         rw [stoppedValue_eq_of_cast (k := 1) (by simp [σw])]] <;> simp
  have hW1_2 : ∀ b, W1 1 2 b = if b then 0 else 10 := by
    refine essSup_eq_of_top stepFiltration 2 3 (stepFiltration_succ 1) fairCoin_singleton_ne_zero
      (fun σ ↦ player1StepPayoff 3 monoTauX2 (fun _ _ ↦ (-1 : ℝ)) σ (ν 1))
      (hW1 1 le_rfl 2 (by decide)).2 (fun b ↦ if b then 0 else 10) ?_ ?_
    · intro σ hσ b
      rw [hpay1 σ (hσ.mono_start (Nat.zero_le 2)) b]
      obtain ⟨k, hk2, hk3, hk⟩ := isGameStoppingTime_bool_mem hσ b
      rw [stoppedValue_of_eq hk]
      rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;> cases b <;> simp
    · intro b
      have hσ2 : IsGameStoppingTime fairCoin stepFiltration 2 3
          (fun _ ↦ ((2 : ℕ) : WithTop ℕ)) :=
        isGameStoppingTime_const fairCoin stepFiltration le_rfl (by decide)
      refine ⟨fun _ ↦ ((2 : ℕ) : WithTop ℕ), hσ2, ?_⟩
      rw [hpay1 _ (hσ2.mono_start (Nat.zero_le 2)) b, stoppedValue_const_bool]
      cases b <;> simp
  have hτ2 : τ 2 = fun b ↦ if b then ((1 : ℕ) : WithTop ℕ) else ((2 : ℕ) : WithTop ℕ) := by
    have hhit_t : hittingTime 3 (W1 1) monoTauX2 true = ((1 : ℕ) : WithTop ℕ) :=
      hittingTime_eq_coe_of (t := 1) (by decide) (by rw [hW1_1]; simp) fun s hs ↦ by
        obtain rfl : s = 0 := by omega
        rw [hW1_0]; simp
    have hhit_f : hittingTime 3 (W1 1) monoTauX2 false = ((2 : ℕ) : WithTop ℕ) :=
      hittingTime_eq_coe_of (t := 2) (by decide) (by rw [hW1_2]; simp) fun s hs ↦ by
        rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
        · rw [hW1_0]; simp
        · rw [hW1_1]; simp
    ext b
    rw [hτs, hτT]
    cases b
    · simp only [hhit_f, hτ1, hν1]; decide
    · simp only [hhit_t, hτ1, hν1]; decide
  have hτ1_c : (∀ s : ℕ, MeasurableSet {b : Bool | τ 1 b ≤ (s : WithTop ℕ)}) :=
    fun _ ↦ measurableSet_le (hτm 1 le_rfl) measurable_const
  have hfilt : enlargedFiltration stepFiltration (τ 1) hτ1_c = stepFiltration :=
    enlargedFiltration_eq_of_eq_const stepFiltration hτ1_c hτ1
  have hpay2 : ∀ σ, IsGameStoppingTime fairCoin stepFiltration 0 3 σ →
      ∀ b, payoff2 monoTauX1 monoTauY1 (τ 1) σ b = stoppedValue monoTauX1 σ b := by
    intro σ hσ b
    obtain ⟨k, _, hk3, hk⟩ := isGameStoppingTime_bool_mem hσ b
    rw [hτ1, payoff2_apply, hk, stoppedValue_of_eq hk]
    split_ifs with hlt
    · rfl
    · have hk3' : k = 3 := Nat.le_antisymm hk3 (by exact_mod_cast not_lt.mp hlt)
      subst hk3'
      rw [stoppedValue_eq_of_cast (k := 3) (by simp)]
      simp
  have hW2_0 : ∀ b, W2 1 0 b = 7 := by
    have h0 := hW2 1 le_rfl 0 (by decide) hτ1_c
    have hm0 : enlargedFiltration stepFiltration (τ 1) hτ1_c 0 = ⊥ := by
      rw [hfilt, stepFiltration_zero]
    refine essSup_eq_of_bot (enlargedFiltration stepFiltration (τ 1) hτ1_c) 0 3 hm0
      (payoff2 monoTauX1 monoTauY1 (τ 1)) h0.1 h0.2 7 ?_ ?_
    · intro σ hσ
      rw [hfilt] at hσ
      rw [integral_fairCoin]
      rcases isGameStoppingTime_bot_at_cases hσ stepFiltration_zero with rfl | hge1
      · rw [hpay2 _ hσ true, hpay2 _ hσ false, stoppedValue_const_bool, stoppedValue_const_bool]
        simp; norm_num
      · have hle : ∀ b, payoff2 monoTauX1 monoTauY1 (τ 1) σ b ≤ if b then 3 else 10 :=
          fun b ↦ by
            rw [hpay2 σ hσ b]
            obtain ⟨k, _, hk3, hk⟩ := isGameStoppingTime_bool_mem hσ b
            have hk1 : 1 ≤ k := by have hgb := hge1 b; rw [hk] at hgb; exact_mod_cast hgb
            rw [stoppedValue_of_eq hk]
            rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;>
              cases b <;> simp
        have h1 := hle true; have h2 := hle false
        simp only [↓reduceIte] at h1
        simp only [Bool.false_eq_true, ↓reduceIte] at h2
        linarith
    · have hσ0 : IsGameStoppingTime fairCoin
          (enlargedFiltration stepFiltration (τ 1) hτ1_c) 0 3
          (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) :=
        isGameStoppingTime_const fairCoin _ le_rfl (by decide)
      refine ⟨fun _ ↦ ((0 : ℕ) : WithTop ℕ), hσ0, ?_⟩
      rw [hfilt] at hσ0
      rw [integral_fairCoin, hpay2 _ hσ0 true, hpay2 _ hσ0 false,
        stoppedValue_const_bool, stoppedValue_const_bool]
      simp; norm_num
  have hν2 : ν 2 = fun _ ↦ (0 : WithTop ℕ) := by
    have hhit : ∀ b, hittingTime 3 (W2 1) monoTauX1 b = ((0 : ℕ) : WithTop ℕ) := fun b ↦
      hittingTime_eq_coe_of (t := 0) (by decide) (by rw [hW2_0]; simp)
        (fun _ hs ↦ absurd hs (Nat.not_lt_zero _))
    ext b
    rw [hνs, hνT]
    simp only [hhit b, hτ1]
    simp
  exact ⟨hτ2, hν2⟩

private lemma mono_step2_B {W1 W2 : ℕ → ℕ → Bool → ℝ}
    {τTilde τ νTilde ν θ : ℕ → Bool → WithTop ℕ} {V : ℕ → ℕ → Bool → EReal}
    (hrec : IsGameRecursion fairCoin stepFiltration stepFiltration 3
      monoTauX2 (fun _ _ ↦ (-1 : ℝ)) monoTauX1 monoTauY1 W1 W2 τTilde τ νTilde ν θ V)
    (hτ2 : τ 2 = fun b ↦ if b then ((1 : ℕ) : WithTop ℕ) else ((2 : ℕ) : WithTop ℕ))
    (hν2 : ν 2 = fun _ ↦ (0 : WithTop ℕ)) :
    ν 3 = fun b ↦ if b then (0 : WithTop ℕ) else ((1 : ℕ) : WithTop ℕ) := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  obtain ⟨_, _, hτm, _, hW2, _, hstep⟩ := isGameRecursion_iff.mp hrec
  obtain ⟨_, _, hνT, hνs, _⟩ := hstep 2 (by decide)
  have hτ2_c : (∀ s : ℕ, MeasurableSet {b : Bool | τ 2 b ≤ (s : WithTop ℕ)}) :=
    fun _ ↦ measurableSet_le (hτm 2 (by decide)) measurable_const
  let 𝒢τ := enlargedFiltration stepFiltration (τ 2) hτ2_c
  have hm0 : 𝒢τ 0 = ⊥ := enlargedFiltration_apply_bot_of_gt hτ2_c stepFiltration_zero fun b ↦ by
    rw [hτ2]; cases b <;> decide
  have hm_succ : ∀ m : ℕ, 𝒢τ (m + 1) = ⊤ := fun m ↦
    enlargedFiltration_apply_top_of_top hτ2_c (stepFiltration_succ m)
  have hpay : ∀ σ, IsGameStoppingTime fairCoin 𝒢τ 0 3 σ →
      (∀ hge : ((1 : ℕ) : WithTop ℕ) ≤ σ true,
        payoff2 monoTauX1 monoTauY1 (τ 2) σ true = 5) ∧
      (∀ hge : ((1 : ℕ) : WithTop ℕ) ≤ σ false,
        payoff2 monoTauX1 monoTauY1 (τ 2) σ false = 10) := by
    intro σ hσ
    constructor
    · intro hge
      rw [payoff2_apply, hτ2]
      simp only [↓reduceIte, not_lt.mpr hge]
      rw [stoppedValue_eq_of_cast (k := 1) (by simp)]
      simp
    · intro hge
      obtain ⟨k, _, hk3, hk⟩ := isGameStoppingTime_bool_mem hσ false
      have hk1 : 1 ≤ k := by rw [hk] at hge; exact_mod_cast hge
      rw [payoff2_apply, hτ2, hk]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
      · rw [ite_eq_left (by decide), stoppedValue_eq_of_cast (k := 1) hk]; simp
      · rw [ite_eq_right (lt_irrefl _), stoppedValue_eq_of_cast (k := 2) (by simp)]; simp
      · rw [ite_eq_right (by decide), stoppedValue_eq_of_cast (k := 2) (by simp)]; simp
  have hW2_0 : ∀ b, W2 2 0 b = (15 / 2 : ℝ) := by
    have h0 := hW2 2 (by decide) 0 (by decide) hτ2_c
    refine essSup_eq_of_bot 𝒢τ 0 3 hm0 (payoff2 monoTauX1 monoTauY1 (τ 2))
      h0.1 h0.2 (15 / 2) ?_ ?_
    · intro σ hσ
      rw [integral_fairCoin]
      rcases isGameStoppingTime_bot_at_cases hσ hm0 with rfl | hge1
      · have htrue : payoff2 monoTauX1 monoTauY1 (τ 2)
            (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) true = 7 := by
          rw [payoff2_apply, hτ2]
          simp only [↓reduceIte]
          rw [ite_eq_left (by decide), stoppedValue_const_bool]
          simp
        have hfalse : payoff2 monoTauX1 monoTauY1 (τ 2)
            (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) false = 7 := by
          rw [payoff2_apply, hτ2]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ite_eq_left (by decide), stoppedValue_const_bool]
          simp
        rw [htrue, hfalse]; norm_num
      · rw [(hpay σ hσ).1 (hge1 true), (hpay σ hσ).2 (hge1 false)]
        norm_num
    · have hσ1 : IsGameStoppingTime fairCoin 𝒢τ 0 3 (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) :=
        isGameStoppingTime_const fairCoin 𝒢τ (k := 1) (Nat.zero_le 1) (by decide)
      refine ⟨fun _ ↦ ((1 : ℕ) : WithTop ℕ), hσ1, ?_⟩
      rw [integral_fairCoin, (hpay _ hσ1).1 le_rfl, (hpay _ hσ1).2 le_rfl]
      norm_num
  have hW2_ge1 : ∀ t ∈ ({1, 2, 3} : Finset ℕ), ∀ b, W2 2 t b = if b then 5 else 10 := by
    intro t ht b
    have ht1 : 1 ≤ t := by
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact le_rfl
      · rcases Finset.mem_insert.mp ht with rfl | ht
        · decide
        · rcases Finset.mem_singleton.mp ht with rfl; decide
    have ht3 : t ≤ 3 := by
      rcases Finset.mem_insert.mp ht with rfl | ht
      · decide
      · rcases Finset.mem_insert.mp ht with rfl | ht
        · decide
        · rcases Finset.mem_singleton.mp ht with rfl; decide
    have hm : 𝒢τ t = ⊤ := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht1
      exact hm_succ m
    refine essSup_eq_of_top 𝒢τ t 3 hm fairCoin_singleton_ne_zero
      (payoff2 monoTauX1 monoTauY1 (τ 2)) (hW2 2 (by decide) t ht3 hτ2_c).2
      (fun b' ↦ if b' then 5 else 10) ?_ ?_ b
    · intro σ hσ b'
      have hge1 : ((1 : ℕ) : WithTop ℕ) ≤ σ b' :=
        (WithTop.coe_le_coe.mpr ht1).trans (ae_iff_forall_bool.mp hσ.ae_ge b')
      have hσ0 := hσ.mono_start (Nat.zero_le t)
      cases b'
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ((hpay σ hσ0).2 hge1).le
      · simp only [↓reduceIte]
        exact ((hpay σ hσ0).1 hge1).le
    · intro b'
      let σt : Bool → WithTop ℕ := fun _ ↦ (t : WithTop ℕ)
      have hσt : IsGameStoppingTime fairCoin 𝒢τ t 3 σt :=
        isGameStoppingTime_const fairCoin 𝒢τ le_rfl ht3
      have hσ0 := hσt.mono_start (Nat.zero_le t)
      have hge1 : ((1 : ℕ) : WithTop ℕ) ≤ σt b' := WithTop.coe_le_coe.mpr ht1
      refine ⟨σt, hσt, ?_⟩
      cases b'
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ((hpay σt hσ0).2 hge1).ge
      · simp only [↓reduceIte]
        exact ((hpay σt hσ0).1 hge1).ge
  have hhit_t : hittingTime 3 (W2 2) monoTauX1 true = ⊤ := by
    rw [hittingTime_eq_top_iff]
    intro t ht3
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
    · rw [hW2_0 true]; simp; norm_num
    · rw [hW2_ge1 1 (by decide) true]; simp
    · rw [hW2_ge1 2 (by decide) true]; simp
    · rw [hW2_ge1 3 (by decide) true]; simp
  have hhit_f : hittingTime 3 (W2 2) monoTauX1 false = ((1 : ℕ) : WithTop ℕ) :=
    hittingTime_eq_coe_of (t := 1) (by decide) (by rw [hW2_ge1 1 (by decide) false]; simp)
      fun s hs ↦ by
        obtain rfl : s = 0 := by omega
        rw [hW2_0 false]; simp; norm_num
  ext b
  rw [hνs, hνT]
  cases b
  · simp only [hhit_f, hτ2]; simp
  · simp only [hhit_t, hτ2, hν2]; simp

/-- Part B of the monotonicity/stopping-time disproof: even under strict `Y1 < X1`
(`\eqref{eq: sufficient condition}`), at `n = 3` the sequence `ν 3` fails both stopping-time
measurability (for `𝒢^{τ 2}` and for `𝒢`) and almost-sure nonincreasing monotonicity `ν 3 ≤ ν 2`. -/
theorem disproof_lemma_monotonicity_stopping_nu :
    IsProbabilityMeasure fairCoin ∧
    IsClassD fairCoin stepFiltration 3 monoTauX2 ∧
    IsClassD fairCoin stepFiltration 3 (fun _ _ ↦ (-1 : ℝ)) ∧
    IsClassD fairCoin stepFiltration 3 monoTauX1 ∧
    IsClassD fairCoin stepFiltration 3 monoTauY1 ∧
    (∀ t ≤ 3, ∀ b, (-1 : ℝ) < monoTauX2 t b) ∧
    ∀ W1 W2 τTilde τ νTilde ν θ V,
      IsGameRecursion fairCoin stepFiltration stepFiltration 3
        monoTauX2 (fun _ _ ↦ (-1 : ℝ)) monoTauX1 monoTauY1 W1 W2 τTilde τ νTilde ν θ V →
      τ 2 = (fun b ↦ if b then ((1 : ℕ) : WithTop ℕ) else ((2 : ℕ) : WithTop ℕ)) ∧
      ν 2 = (fun _ ↦ (0 : WithTop ℕ)) ∧
      ν 3 = (fun b ↦ if b then (0 : WithTop ℕ) else ((1 : ℕ) : WithTop ℕ)) ∧
      (∀ hτ2_c : (∀ s : ℕ, MeasurableSet {b : Bool | τ 2 b ≤ (s : WithTop ℕ)}),
        ¬ IsStoppingTime (enlargedFiltration stepFiltration (τ 2) hτ2_c) (ν 3)) ∧
      ¬ IsStoppingTime stepFiltration (ν 3) ∧
      ¬ ∀ᵐ b ∂fairCoin, ν 3 b ≤ ν 2 b := by
  refine ⟨isProbabilityMeasure_fairCoin, isClassD_stepFiltration (fun _ ↦ by simp),
    isClassD_stepFiltration (fun _ ↦ rfl), isClassD_stepFiltration (fun _ ↦ by simp),
    isClassD_stepFiltration (fun _ ↦ by simp), ?_,
    fun W1 W2 τTilde τ νTilde ν θ V hrec ↦ ?_⟩
  · intro t _ b
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t ≥ 3) with rfl | rfl | rfl | ht3
    · simp
    · cases b <;> simp; norm_num
    · cases b <;> simp; norm_num
    · simp [monoTauX2_apply, show t ≠ 1 by omega, show t ≠ 2 by omega]
  · obtain ⟨hτ2, hν2⟩ := mono_step1_B hrec
    have hν3 := mono_step2_B hrec hτ2 hν2
    refine ⟨hτ2, hν2, hν3, ?_, ?_, ?_⟩
    · intro hτ2_c hstop
      have hm0 : enlargedFiltration stepFiltration (τ 2) hτ2_c 0 = ⊥ :=
        enlargedFiltration_apply_bot_of_gt hτ2_c stepFiltration_zero fun b ↦ by
          rw [hτ2]; cases b <;> decide
      have hm : MeasurableSet[⊥] {b : Bool | ν 3 b ≤ (0 : WithTop ℕ)} := hm0 ▸ hstop 0
      have hset : {b : Bool | ν 3 b ≤ (0 : WithTop ℕ)} = {true} := by
        ext b; rw [hν3]; cases b <;> simp
      rw [hset] at hm
      rcases MeasurableSpace.measurableSet_bot_iff.mp hm with hemp | huniv
      · exact Set.singleton_ne_empty true hemp
      · have hf : false ∈ ({true} : Set Bool) := huniv ▸ Set.mem_univ false
        simp at hf
    · intro hstop
      have hm : MeasurableSet[⊥] {b : Bool | ν 3 b ≤ (0 : WithTop ℕ)} :=
        stepFiltration_zero ▸ hstop 0
      have hset : {b : Bool | ν 3 b ≤ (0 : WithTop ℕ)} = {true} := by
        ext b; rw [hν3]; cases b <;> simp
      rw [hset] at hm
      rcases MeasurableSpace.measurableSet_bot_iff.mp hm with hemp | huniv
      · exact Set.singleton_ne_empty true hemp
      · have hf : false ∈ ({true} : Set Bool) := huniv ▸ Set.mem_univ false
        simp at hf
    · intro hle
      have hfalse := (ae_iff_forall_bool.mp hle) false
      rw [hν2, hν3] at hfalse
      simp at hfalse

/-- Canonical specialization of `disproof_lemma_monotonicity_stopping_nu` to `tauSeq` and
`nuSeq`. -/
theorem disproof_lemma_monotonicity_stopping_nu_canonical :
    let τ := tauSeq fairCoin stepFiltration stepFiltration 3
      monoTauX2 (fun _ _ ↦ (-1 : ℝ)) monoTauX1 monoTauY1
    let ν := nuSeq fairCoin stepFiltration stepFiltration 3
      monoTauX2 (fun _ _ ↦ (-1 : ℝ)) monoTauX1 monoTauY1
    τ 2 = (fun b ↦ if b then ((1 : ℕ) : WithTop ℕ) else ((2 : ℕ) : WithTop ℕ)) ∧
    ν 2 = (fun _ ↦ (0 : WithTop ℕ)) ∧
    ν 3 = (fun b ↦ if b then (0 : WithTop ℕ) else ((1 : ℕ) : WithTop ℕ)) ∧
    (∀ hτ2_c : (∀ s : ℕ, MeasurableSet {b : Bool | τ 2 b ≤ (s : WithTop ℕ)}),
      ¬ IsStoppingTime (enlargedFiltration stepFiltration (τ 2) hτ2_c) (ν 3)) ∧
    ¬ IsStoppingTime stepFiltration (ν 3) ∧
    ¬ ∀ᵐ b ∂fairCoin, ν 3 b ≤ ν 2 b := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  have h := (disproof_lemma_monotonicity_stopping_nu).2.2.2.2.2.2
  exact h _ _ _ _ _ _ _ _ (isGameRecursion_canonical
    (isClassD_stepFiltration (fun _ ↦ by simp)) (isClassD_stepFiltration (fun _ ↦ rfl))
    (isClassD_stepFiltration (fun _ ↦ by simp)) (isClassD_stepFiltration (fun _ ↦ by simp)))

end MonotonicityDisproofNu

end Papers.arxiv_2112_06527
