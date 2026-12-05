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
# Step Optimality and Hamadene Disproofs (`arXiv:2112.06527`)

This module formalizes explicit finite-horizon `Bool` fair-coin counterexamples refuting the
step-optimality Lemma (`main.tex:430-441`) and Proposition `\ref{lemma: Hamadene}`
(`main.tex:189-203`) universally over every tuple `(W1, W2, τTilde, τ, νTilde, ν, θ, V)`
satisfying `IsGameRecursion` and specialized to `tauSeq` and `nuSeq`.

## Main declarations

* `Papers.arxiv_2112_06527.disproof_lemma_step_optimality_part1`,
  `Papers.arxiv_2112_06527.disproof_lemma_step_optimality_part2`,
  `Papers.arxiv_2112_06527.disproof_lemma_step_optimality`,
  `Papers.arxiv_2112_06527.disproof_lemma_step_optimality_canonical`: counterexamples at
  `n = 2` refuting both parts (1) and (2) of the Lemma at `main.tex:430-441` even under strict
  `Y1 < X1`, `Y2 < X2`, and `𝒢 1 < ℱ 1`.
* `Papers.arxiv_2112_06527.disproof_prop_hamadene`,
  `Papers.arxiv_2112_06527.disproof_prop_hamadene_canonical`,
  `Papers.arxiv_2112_06527.disproof_prop_hamadene_strict`: counterexamples refuting
  Proposition `\ref{lemma: Hamadene}` (`main.tex:189-203`) — both parts (2) and (3) fail at the
  pointwise limits `τ^*, ν^*` on a `T = 2` game with `Y1 < X1`, and part (2) fails on a `T = 1`
  game with both `Y1 < X1` and `Y2 < X2`.

## Source correspondence

* Lemma (`main.tex:430-441`):
  `disproof_lemma_step_optimality_part1`, `disproof_lemma_step_optimality_part2`,
  `disproof_lemma_step_optimality`, `disproof_lemma_step_optimality_canonical`.
* Proposition `\ref{lemma: Hamadene}` (`main.tex:189-203`):
  `disproof_prop_hamadene`, `disproof_prop_hamadene_canonical`, `disproof_prop_hamadene_strict`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2112_06527/README.md`.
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

private lemma eq_of_eventually_eq_tendsto {α : ℕ → WithTop ℕ} {v L : WithTop ℕ} {N₀ : ℕ}
    (hα : ∀ n ≥ N₀, α n = v) (htend : Tendsto α atTop (𝓝 L)) : L = v :=
  tendsto_nhds_unique htend
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun n hn ↦ (hα n hn).symm⟩))

section StepOptimalityAndStrict1

private lemma stepOpt2_step1 {W1 W2 : ℕ → ℕ → Bool → ℝ}
    {τTilde τ νTilde ν θ : ℕ → Bool → WithTop ℕ} {V : ℕ → ℕ → Bool → EReal}
    (hrec : IsGameRecursion fairCoin stepFiltration constBotFiltration 2
      stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) stepOpt2X2 stepOpt2Y2 W1 W2 τTilde τ νTilde ν θ V) :
    τ 2 = (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) ∧ ν 2 = (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  obtain ⟨hτ1, hν1, hτm, hW1, hW2, _, hstep⟩ := isGameRecursion_iff.mp hrec
  obtain ⟨hτT, hτs, hνT, hνs, _⟩ := hstep 1 le_rfl
  have hpay1 : ∀ σ, IsGameStoppingTime fairCoin stepFiltration 0 2 σ →
      ∀ b, player1StepPayoff 2 stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) σ (ν 1) b =
        stoppedValue stepOpt2X1 σ b := by
    intro σ hσ b
    obtain ⟨_, _, hk2, hk⟩ := isGameStoppingTime_bool_mem hσ b
    rw [hν1]
    exact player1StepPayoff_at_T (hk ▸ WithTop.coe_le_coe.mpr hk2)
  have hσ1_F : IsGameStoppingTime fairCoin stepFiltration 1 2
      (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) :=
    isGameStoppingTime_const fairCoin stepFiltration le_rfl (by decide)
  have hW1_0 : ∀ b, W1 1 0 b = 10 := by
    refine essSup_eq_of_bot stepFiltration 0 2 stepFiltration_zero
      (fun σ ↦ player1StepPayoff 2 stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) σ (ν 1))
      (hW1 1 le_rfl 0 (by decide)).1 (hW1 1 le_rfl 0 (by decide)).2 10 ?_ ?_
    · intro σ hσ
      rw [integral_fairCoin]
      have hle : ∀ b, player1StepPayoff 2 stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) σ (ν 1) b ≤ 10 :=
        fun b ↦ by
          rw [hpay1 σ hσ b]
          obtain ⟨k, _, hk2, hk⟩ := isGameStoppingTime_bool_mem hσ b
          rw [stoppedValue_of_eq hk]
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp
      linarith [hle true, hle false]
    · refine ⟨fun _ ↦ ((1 : ℕ) : WithTop ℕ), hσ1_F.mono_start (Nat.zero_le 1), ?_⟩
      rw [integral_fairCoin, hpay1 _ (hσ1_F.mono_start (Nat.zero_le 1)) true,
        hpay1 _ (hσ1_F.mono_start (Nat.zero_le 1)) false,
        stoppedValue_const_bool, stoppedValue_const_bool]
      simp; norm_num
  have hW1_1 : ∀ b, W1 1 1 b = 10 := by
    refine essSup_eq_of_top stepFiltration 1 2 (stepFiltration_succ 0) fairCoin_singleton_ne_zero
      (fun σ ↦ player1StepPayoff 2 stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) σ (ν 1))
      (hW1 1 le_rfl 1 (by decide)).2 (fun _ ↦ 10) ?_ ?_
    · intro σ hσ b
      rw [hpay1 σ (hσ.mono_start (Nat.zero_le 1)) b]
      obtain ⟨k, _, hk2, hk⟩ := isGameStoppingTime_bool_mem hσ b
      rw [stoppedValue_of_eq hk]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp
    · intro b
      refine ⟨fun _ ↦ ((1 : ℕ) : WithTop ℕ), hσ1_F, ?_⟩
      rw [hpay1 _ (hσ1_F.mono_start (Nat.zero_le 1)) b, stoppedValue_const_bool]
      simp
  have hτ2 : τ 2 = fun _ ↦ ((1 : ℕ) : WithTop ℕ) := by
    have hhit : ∀ b, hittingTime 2 (W1 1) stepOpt2X1 b = ((1 : ℕ) : WithTop ℕ) := fun b ↦
      hittingTime_eq_coe_of (t := 1) (by decide) (by rw [hW1_1]; simp) fun s hs ↦ by
        obtain rfl : s = 0 := by omega
        rw [hW1_0]; simp
    ext b
    rw [hτs, hτT]
    simp only [hhit b, hτ1, hν1]
    decide
  have hτ1_c : (∀ s : ℕ, MeasurableSet {b : Bool | τ 1 b ≤ (s : WithTop ℕ)}) :=
    fun _ ↦ measurableSet_le (hτm 1 le_rfl) measurable_const
  have hfilt : enlargedFiltration constBotFiltration (τ 1) hτ1_c = constBotFiltration :=
    enlargedFiltration_eq_of_eq_const constBotFiltration hτ1_c hτ1
  have hpay2 : ∀ (k : ℕ), k ≤ 2 → ∀ b,
      payoff2 stepOpt2X2 stepOpt2Y2 (τ 1) (fun _ ↦ (k : WithTop ℕ)) b =
        if k = 0 then 5 else if k = 1 then 10 else -1 := fun k hk b ↦ by
    rw [payoff2_apply, hτ1]
    dsimp only
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · rw [ite_eq_left (by decide), stoppedValue_const_bool]; simp
    · rw [ite_eq_left (by decide), stoppedValue_const_bool]; simp
    · rw [ite_eq_right (lt_irrefl _), stoppedValue_const_bool]; simp
  have hσ1_G : IsGameStoppingTime fairCoin
      (enlargedFiltration constBotFiltration (τ 1) hτ1_c) 1 2
      (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) :=
    isGameStoppingTime_const fairCoin _ le_rfl (by decide)
  have hW2_0 : ∀ b, W2 1 0 b = 10 := by
    have h0 := hW2 1 le_rfl 0 (by decide) hτ1_c
    have hm0 : enlargedFiltration constBotFiltration (τ 1) hτ1_c 0 = ⊥ := by
      rw [hfilt, constBotFiltration_apply]
    refine essSup_eq_of_bot _ 0 2 hm0 (payoff2 stepOpt2X2 stepOpt2Y2 (τ 1))
      h0.1 h0.2 10 ?_ ?_
    · intro σ hσ
      rw [hfilt] at hσ
      obtain ⟨k, _, hk2, rfl⟩ := isGameStoppingTime_constBot_cases hσ
      rw [integral_fairCoin, hpay2 k hk2 true, hpay2 k hk2 false]
      split_ifs <;> norm_num
    · refine ⟨fun _ ↦ ((1 : ℕ) : WithTop ℕ), hσ1_G.mono_start (Nat.zero_le 1), ?_⟩
      rw [integral_fairCoin, hpay2 1 (by decide) true, hpay2 1 (by decide) false]
      norm_num
  have hW2_1 : ∀ b, W2 1 1 b = 10 := by
    have h1 := hW2 1 le_rfl 1 (by decide) hτ1_c
    have hm1 : enlargedFiltration constBotFiltration (τ 1) hτ1_c 1 = ⊥ := by
      rw [hfilt, constBotFiltration_apply]
    refine essSup_eq_of_bot _ 1 2 hm1 (payoff2 stepOpt2X2 stepOpt2Y2 (τ 1))
      h1.1 h1.2 10 ?_ ?_
    · intro σ hσ
      rw [hfilt] at hσ
      obtain ⟨k, _, hk2, rfl⟩ := isGameStoppingTime_constBot_cases hσ
      rw [integral_fairCoin, hpay2 k hk2 true, hpay2 k hk2 false]
      split_ifs <;> norm_num
    · refine ⟨fun _ ↦ ((1 : ℕ) : WithTop ℕ), hσ1_G, ?_⟩
      rw [integral_fairCoin, hpay2 1 (by decide) true, hpay2 1 (by decide) false]
      norm_num
  have hν2 : ν 2 = fun _ ↦ ((1 : ℕ) : WithTop ℕ) := by
    have hhit : ∀ b, hittingTime 2 (W2 1) stepOpt2X2 b = ((1 : ℕ) : WithTop ℕ) := fun b ↦
      hittingTime_eq_coe_of (t := 1) (by decide) (by rw [hW2_1]; simp) fun s hs ↦ by
        obtain rfl : s = 0 := by omega
        rw [hW2_0]; simp
    ext b
    rw [hνs, hνT]
    simp only [hhit b, hτ1, hν1]
    decide
  exact ⟨hτ2, hν2⟩

private lemma strict1_nu_theta_of_tau_one {W1 W2 : ℕ → ℕ → Bool → ℝ}
    {τTilde τ νTilde ν θ : ℕ → Bool → WithTop ℕ} {V : ℕ → ℕ → Bool → EReal}
    (hrec : IsGameRecursion fairCoin stepFiltration constBotFiltration 1
      strict1X1 strict1Y1 strict1X2 strict1Y2 W1 W2 τTilde τ νTilde ν θ V)
    {n : ℕ} (hn : 1 ≤ n) (hτn : τ n = fun _ ↦ ((1 : ℕ) : WithTop ℕ)) :
    ν (n + 1) = (fun _ ↦ (0 : WithTop ℕ)) ∧ θ (n + 1) = (fun _ ↦ (0 : WithTop ℕ)) := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  obtain ⟨_, _, hτm, _, hW2, hV, hstep⟩ := isGameRecursion_iff.mp hrec
  obtain ⟨_, _, hνT, hνs, hθs⟩ := hstep n hn
  have hτn_c : (∀ s : ℕ, MeasurableSet {b : Bool | τ n b ≤ (s : WithTop ℕ)}) :=
    fun _ ↦ measurableSet_le (hτm n hn) measurable_const
  have hfilt : enlargedFiltration constBotFiltration (τ n) hτn_c = constBotFiltration :=
    enlargedFiltration_eq_of_eq_const constBotFiltration hτn_c hτn
  have hpay2 : ∀ (k : ℕ), k ≤ 1 → ∀ b,
      payoff2 strict1X2 strict1Y2 (τ n) (fun _ ↦ (k : WithTop ℕ)) b =
        if k = 0 then 10 else -1 := fun k hk b ↦ by
    rw [payoff2_apply, hτn]
    dsimp only
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [ite_eq_left (by decide), stoppedValue_const_bool]; simp
    · rw [ite_eq_right (lt_irrefl _), stoppedValue_const_bool]; simp
  have hσ0 : IsGameStoppingTime fairCoin constBotFiltration 0 1
      (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) :=
    isGameStoppingTime_const fairCoin _ le_rfl (by decide)
  have hσ0_en : IsGameStoppingTime fairCoin
      (enlargedFiltration constBotFiltration (τ n) hτn_c) 0 1
      (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) := by
    rw [hfilt]; exact hσ0
  have hW2_0 : ∀ b, W2 n 0 b = 10 := by
    have h0 := hW2 n hn 0 (by decide) hτn_c
    have hm0 : enlargedFiltration constBotFiltration (τ n) hτn_c 0 = ⊥ := by
      rw [hfilt, constBotFiltration_apply]
    refine essSup_eq_of_bot _ 0 1 hm0 (payoff2 strict1X2 strict1Y2 (τ n))
      h0.1 h0.2 10 ?_ ?_
    · intro σ hσ
      rw [hfilt] at hσ
      obtain ⟨k, _, hk1, rfl⟩ := isGameStoppingTime_constBot_cases hσ
      rw [integral_fairCoin, hpay2 k hk1 true, hpay2 k hk1 false]
      split_ifs <;> norm_num
    · refine ⟨fun _ ↦ ((0 : ℕ) : WithTop ℕ), hσ0_en, ?_⟩
      rw [integral_fairCoin, hpay2 0 (by decide) true, hpay2 0 (by decide) false]
      norm_num
  have hν_next : ν (n + 1) = fun _ ↦ (0 : WithTop ℕ) := by
    have hhit : ∀ b, hittingTime 1 (W2 n) strict1X2 b = ((0 : ℕ) : WithTop ℕ) := fun b ↦
      hittingTime_eq_coe_of (t := 0) (by decide) (by rw [hW2_0]; simp)
        fun _ hs ↦ absurd hs (Nat.not_lt_zero _)
    ext b
    rw [hνs, hνT]
    simp only [hhit b, hτn]
    rw [ite_eq_left (by decide)]
    decide
  have hset : {b : Bool | ((0 : ℕ) : WithTop ℕ) < τ n b} = Set.univ := by
    ext b; rw [hτn]; simp
  have hpos : 0 < fairCoin {b : Bool | ((0 : ℕ) : WithTop ℕ) < τ n b} := by
    rw [hset, measure_univ]; norm_num
  have hV0_spec := hV n hn 0 (by decide)
  have hV_0 : ∀ b, V n 0 b = (10 : EReal) :=
    condValueV_eq_of_bot constBotFiltration 0 1 (constBotFiltration_apply 0) hpos
      hV0_spec.1 (hV0_spec.2.1 hpos) 10
      (fun σ hσ ↦ by
        rw [hset, cond_fairCoin_univ]
        obtain ⟨k, _, hk1, rfl⟩ := isGameStoppingTime_constBot_cases hσ
        rw [integral_fairCoin, hpay2 k hk1 true, hpay2 k hk1 false]
        split_ifs <;> norm_num)
      ⟨fun _ ↦ ((0 : ℕ) : WithTop ℕ), hσ0, by
        rw [hset, cond_fairCoin_univ, integral_fairCoin, hpay2 0 (by decide) true,
          hpay2 0 (by decide) false]
        norm_num⟩
  have hθ_next : θ (n + 1) = fun _ ↦ (0 : WithTop ℕ) := by
    have hhit : ∀ b, hittingTime 1 (V n) (fun t ω ↦ (strict1X2 t ω : EReal)) b =
        ((0 : ℕ) : WithTop ℕ) := fun b ↦
      hittingTime_eq_coe_of (t := 0) (by decide) (by rw [hV_0]; simp; rfl)
        fun _ hs ↦ absurd hs (Nat.not_lt_zero _)
    ext b
    rw [hθs]
    simp only [hhit b]
    decide
  exact ⟨hν_next, hθ_next⟩

/-- Under the `T = 1` strict-payoff counterexample, any `IsGameRecursion` produces constant
`τ n ≡ 1`, `ν n ≡ 0`, and `θ n ≡ 0` for all `n ≥ 2`. -/
theorem strict1_recursion_all {W1 W2 : ℕ → ℕ → Bool → ℝ}
    {τTilde τ νTilde ν θ : ℕ → Bool → WithTop ℕ} {V : ℕ → ℕ → Bool → EReal}
    (hrec : IsGameRecursion fairCoin stepFiltration constBotFiltration 1
      strict1X1 strict1Y1 strict1X2 strict1Y2 W1 W2 τTilde τ νTilde ν θ V) :
    ∀ n ≥ 2,
      τ n = (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) ∧
      ν n = (fun _ ↦ (0 : WithTop ℕ)) ∧
      θ n = (fun _ ↦ (0 : WithTop ℕ)) := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  obtain ⟨hτ1, hν1, _, hW1, _, _, hstep⟩ := isGameRecursion_iff.mp hrec
  obtain ⟨hτT, hτs, _, _, _⟩ := hstep 1 le_rfl
  have hpay1 : ∀ σ, IsGameStoppingTime fairCoin stepFiltration 0 1 σ →
      ∀ b, player1StepPayoff 1 strict1X1 strict1Y1 σ (ν 1) b = stoppedValue strict1X1 σ b := by
    intro σ hσ b
    obtain ⟨_, _, hk1, hk⟩ := isGameStoppingTime_bool_mem hσ b
    rw [hν1]
    exact player1StepPayoff_at_T (hk ▸ WithTop.coe_le_coe.mpr hk1)
  have hW1_0 : ∀ b, W1 1 0 b = 10 := by
    refine essSup_eq_of_bot stepFiltration 0 1 stepFiltration_zero
      (fun σ ↦ player1StepPayoff 1 strict1X1 strict1Y1 σ (ν 1))
      (hW1 1 le_rfl 0 (by decide)).1 (hW1 1 le_rfl 0 (by decide)).2 10 ?_ ?_
    · intro σ hσ
      rw [integral_fairCoin]
      have hle : ∀ b, player1StepPayoff 1 strict1X1 strict1Y1 σ (ν 1) b ≤ 10 := fun b ↦ by
        rw [hpay1 σ hσ b]
        obtain ⟨k, _, hk1, hk⟩ := isGameStoppingTime_bool_mem hσ b
        rw [stoppedValue_of_eq hk]
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp
      linarith [hle true, hle false]
    · have hσ1 : IsGameStoppingTime fairCoin stepFiltration 0 1
          (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) :=
        isGameStoppingTime_const fairCoin _ (k := 1) (Nat.zero_le 1) le_rfl
      refine ⟨fun _ ↦ ((1 : ℕ) : WithTop ℕ), hσ1, ?_⟩
      rw [integral_fairCoin, hpay1 _ hσ1 true, hpay1 _ hσ1 false,
        stoppedValue_const_bool, stoppedValue_const_bool]
      simp; norm_num
  have hW1_1 : ∀ b, W1 1 1 b = 10 := by
    refine essSup_eq_of_top stepFiltration 1 1 (stepFiltration_succ 0) fairCoin_singleton_ne_zero
      (fun σ ↦ player1StepPayoff 1 strict1X1 strict1Y1 σ (ν 1))
      (hW1 1 le_rfl 1 (by decide)).2 (fun _ ↦ 10) ?_ ?_
    · intro σ hσ b
      rw [hpay1 σ (hσ.mono_start (Nat.zero_le 1)) b]
      obtain ⟨k, _, hk1, hk⟩ := isGameStoppingTime_bool_mem hσ b
      rw [stoppedValue_of_eq hk]
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp
    · intro b
      have hσ1 : IsGameStoppingTime fairCoin stepFiltration 1 1
          (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) :=
        isGameStoppingTime_const fairCoin _ le_rfl le_rfl
      refine ⟨fun _ ↦ ((1 : ℕ) : WithTop ℕ), hσ1, ?_⟩
      rw [hpay1 _ (hσ1.mono_start (Nat.zero_le 1)) b, stoppedValue_const_bool]
      simp
  have hτ2 : τ 2 = fun _ ↦ ((1 : ℕ) : WithTop ℕ) := by
    have hhit : ∀ b, hittingTime 1 (W1 1) strict1X1 b = ((1 : ℕ) : WithTop ℕ) := fun b ↦
      hittingTime_eq_coe_of (t := 1) le_rfl (by rw [hW1_1]; simp) fun s hs ↦ by
        obtain rfl : s = 0 := by omega
        rw [hW1_0]; simp
    ext b
    rw [hτs, hτT]
    simp only [hhit b, hτ1, hν1]
    decide
  obtain ⟨hν2, hθ2⟩ := strict1_nu_theta_of_tau_one hrec le_rfl hτ1
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => exact ⟨hτ2, hν2, hθ2⟩
  | succ m ih =>
    obtain ⟨ihτ, ihν, _⟩ := ih (Nat.le_add_left 2 m)
    have hτ_next : τ (m + 1 + 2) = fun _ ↦ ((1 : ℕ) : WithTop ℕ) := by
      rw [show m + 1 + 2 = (m + 2) + 1 by omega]
      rw [tau_succ_eq_of_nu_zero (by decide) hrec (by omega) ihν (-1) (fun _ ↦ by simp)
        (fun t _ b ↦ by
          cases t with
          | zero => simp
          | succ _ => simp; norm_num)
        (fun t _ ↦ by
          cases t with
          | zero => exact Or.inl stepFiltration_zero
          | succ t => exact Or.inr (stepFiltration_succ t))]
      exact ihτ
    have hm2 : 1 ≤ m + 2 := by omega
    obtain ⟨hν_next, hθ_next⟩ :=
      strict1_nu_theta_of_tau_one hrec hm2 ihτ
    exact ⟨hτ_next, hν_next, hθ_next⟩

/-- Refutation of part (1) of the `n = 2` best-response Lemma at `main.tex:430-441` on `T = 1`,
even under strict payoff dominance `Y1 < X1`, `Y2 < X2` and strict asymmetry `𝒢 1 < ℱ 1`. -/
theorem disproof_lemma_step_optimality_part1 :
    IsProbabilityMeasure fairCoin ∧ constBotFiltration ≤ stepFiltration ∧
    constBotFiltration 1 < stepFiltration 1 ∧
    IsClassD fairCoin stepFiltration 1 strict1X1 ∧
    IsClassD fairCoin stepFiltration 1 strict1Y1 ∧
    IsClassD fairCoin constBotFiltration 1 strict1X2 ∧
    IsClassD fairCoin constBotFiltration 1 strict1Y2 ∧
    (∀ t ≤ 1, ∀ b, strict1Y1 t b < strict1X1 t b) ∧
    (∀ t ≤ 1, ∀ b, strict1Y2 t b < strict1X2 t b) ∧
    ∀ W1 W2 τTilde τ νTilde ν θ V,
      IsGameRecursion fairCoin stepFiltration constBotFiltration 1
        strict1X1 strict1Y1 strict1X2 strict1Y2 W1 W2 τTilde τ νTilde ν θ V →
      (∃ τ' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin stepFiltration 0 1 τ' ∧
        expectedUtility1 fairCoin strict1X1 strict1Y1 (τ 2) (ν 2) <
          expectedUtility1 fairCoin strict1X1 strict1Y1 τ' (ν 2)) ∧
      ¬ (∀ τ' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin stepFiltration 0 1 τ' →
        expectedUtility1 fairCoin strict1X1 strict1Y1 τ' (ν 2) ≤
          expectedUtility1 fairCoin strict1X1 strict1Y1 (τ 2) (ν 2)) := by
  refine ⟨isProbabilityMeasure_fairCoin, constBotFiltration_le_stepFiltration,
    by simpa using bot_lt_top_bool, isClassD_stepFiltration (fun _ ↦ by simp),
    isClassD_stepFiltration (fun _ ↦ by simp), isClassD_constBotFiltration (fun _ _ ↦ by simp),
    isClassD_constBotFiltration (fun _ _ ↦ by simp),
    fun t _ _ ↦ by cases t <;> simp,
    fun t _ _ ↦ by cases t <;> simp,
    fun W1 W2 τTilde τ νTilde ν θ V hrec ↦ ?_⟩
  obtain ⟨hτ2, hν2, _⟩ := strict1_recursion_all hrec 2 le_rfl
  have hτ0 : IsGameStoppingTime fairCoin stepFiltration 0 1 (fun _ ↦ (0 : WithTop ℕ)) :=
    isGameStoppingTime_const fairCoin stepFiltration le_rfl (by decide)
  have hlt : expectedUtility1 fairCoin strict1X1 strict1Y1 (τ 2) (ν 2) <
      expectedUtility1 fairCoin strict1X1 strict1Y1 (fun _ ↦ (0 : WithTop ℕ)) (ν 2) := by
    rw [expectedUtility1_fairCoin, expectedUtility1_fairCoin, hτ2, hν2]
    have hp1 : ∀ b, payoff1 strict1X1 strict1Y1 (fun _ ↦ ((1 : ℕ) : WithTop ℕ))
        (fun _ ↦ (0 : WithTop ℕ)) b = -1 := fun b ↦ by
      rw [payoff1_apply, ite_eq_right (by decide), stoppedValue_eq_of_cast (k := 0) (by simp)]
      simp
    have hp0 : ∀ b, payoff1 strict1X1 strict1Y1 (fun _ ↦ (0 : WithTop ℕ))
        (fun _ ↦ (0 : WithTop ℕ)) b = 0 := fun b ↦ by
      rw [payoff1_apply, ite_eq_left le_rfl, stoppedValue_eq_of_cast (k := 0) (by simp)]
      simp
    rw [hp1 true, hp1 false, hp0 true, hp0 false]
    norm_num
  exact ⟨⟨fun _ ↦ (0 : WithTop ℕ), hτ0, hlt⟩, fun h ↦ not_le_of_gt hlt (h _ hτ0)⟩

/-- Refutation of part (2) of the `n = 2` best-response Lemma at `main.tex:430-441` on `T = 2`,
even under strict payoff dominance `Y1 < X1`, `Y2 < X2` and strict asymmetry `𝒢 1 < ℱ 1`. -/
theorem disproof_lemma_step_optimality_part2 :
    IsProbabilityMeasure fairCoin ∧ constBotFiltration ≤ stepFiltration ∧
    constBotFiltration 1 < stepFiltration 1 ∧
    IsClassD fairCoin stepFiltration 2 stepOpt2X1 ∧
    IsClassD fairCoin stepFiltration 2 (fun _ _ ↦ (-1 : ℝ)) ∧
    IsClassD fairCoin constBotFiltration 2 stepOpt2X2 ∧
    IsClassD fairCoin constBotFiltration 2 stepOpt2Y2 ∧
    (∀ t ≤ 2, ∀ b, (-1 : ℝ) < stepOpt2X1 t b) ∧
    (∀ t ≤ 2, ∀ b, stepOpt2Y2 t b < stepOpt2X2 t b) ∧
    ∀ W1 W2 τTilde τ νTilde ν θ V,
      IsGameRecursion fairCoin stepFiltration constBotFiltration 2
        stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) stepOpt2X2 stepOpt2Y2 W1 W2 τTilde τ νTilde ν θ V →
      (∃ ν' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin constBotFiltration 0 2 ν' ∧
        expectedUtility2 fairCoin stepOpt2X2 stepOpt2Y2 (τ 2) (ν 2) <
          expectedUtility2 fairCoin stepOpt2X2 stepOpt2Y2 (τ 2) ν') ∧
      ¬ (∀ ν' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin constBotFiltration 0 2 ν' →
        expectedUtility2 fairCoin stepOpt2X2 stepOpt2Y2 (τ 2) ν' ≤
          expectedUtility2 fairCoin stepOpt2X2 stepOpt2Y2 (τ 2) (ν 2)) := by
  refine ⟨isProbabilityMeasure_fairCoin, constBotFiltration_le_stepFiltration,
    by simpa using bot_lt_top_bool, isClassD_stepFiltration (fun _ ↦ by simp),
    isClassD_stepFiltration (fun _ ↦ rfl), isClassD_constBotFiltration (fun _ _ ↦ by simp),
    isClassD_constBotFiltration (fun _ _ ↦ by simp),
    fun t _ _ ↦ by
      rcases (by omega : t = 0 ∨ t = 1 ∨ t ≥ 2) with rfl | rfl | ht
      · simp
      · simp; norm_num
      · simp [stepOpt2X1_apply, show t ≠ 1 by omega],
    fun t _ _ ↦ by
      rcases (by omega : t = 0 ∨ t = 1 ∨ t ≥ 2) with rfl | rfl | ht
      · simp; norm_num
      · simp
      · simp [stepOpt2X2_apply, stepOpt2Y2_apply, show t ≠ 0 by omega, show t ≠ 1 by omega],
    fun W1 W2 τTilde τ νTilde ν θ V hrec ↦ ?_⟩
  obtain ⟨hτ2, hν2⟩ := stepOpt2_step1 hrec
  have hν0 : IsGameStoppingTime fairCoin constBotFiltration 0 2 (fun _ ↦ (0 : WithTop ℕ)) :=
    isGameStoppingTime_const fairCoin constBotFiltration le_rfl (by decide)
  have hlt : expectedUtility2 fairCoin stepOpt2X2 stepOpt2Y2 (τ 2) (ν 2) <
      expectedUtility2 fairCoin stepOpt2X2 stepOpt2Y2 (τ 2) (fun _ ↦ (0 : WithTop ℕ)) := by
    rw [expectedUtility2_fairCoin, expectedUtility2_fairCoin, hτ2, hν2]
    have hp1 : ∀ b, payoff2 stepOpt2X2 stepOpt2Y2 (fun _ ↦ ((1 : ℕ) : WithTop ℕ))
        (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) b = 0 := fun b ↦ by
      rw [payoff2_apply, ite_eq_right (lt_irrefl _), stoppedValue_const_bool]
      simp
    have hp0 : ∀ b, payoff2 stepOpt2X2 stepOpt2Y2 (fun _ ↦ ((1 : ℕ) : WithTop ℕ))
        (fun _ ↦ (0 : WithTop ℕ)) b = 5 := fun b ↦ by
      rw [payoff2_apply, ite_eq_left (by decide), stoppedValue_eq_of_cast (k := 0) (by simp)]
      simp
    rw [hp1 true, hp1 false, hp0 true, hp0 false]
    norm_num
  exact ⟨⟨fun _ ↦ (0 : WithTop ℕ), hν0, hlt⟩, fun h ↦ not_le_of_gt hlt (h _ hν0)⟩

/-- Refutation of both parts (1) and (2) of the `n = 2` best-response Lemma at `main.tex:430-441`,
even under strict payoff dominance `Y1 < X1`, `Y2 < X2` and strict asymmetry `𝒢 1 < ℱ 1`. -/
theorem disproof_lemma_step_optimality :
    (IsProbabilityMeasure fairCoin ∧ constBotFiltration ≤ stepFiltration ∧
      constBotFiltration 1 < stepFiltration 1 ∧
      IsClassD fairCoin stepFiltration 1 strict1X1 ∧
      IsClassD fairCoin stepFiltration 1 strict1Y1 ∧
      IsClassD fairCoin constBotFiltration 1 strict1X2 ∧
      IsClassD fairCoin constBotFiltration 1 strict1Y2 ∧
      (∀ t ≤ 1, ∀ b, strict1Y1 t b < strict1X1 t b) ∧
      (∀ t ≤ 1, ∀ b, strict1Y2 t b < strict1X2 t b) ∧
      ∀ W1 W2 τTilde τ νTilde ν θ V,
        IsGameRecursion fairCoin stepFiltration constBotFiltration 1
          strict1X1 strict1Y1 strict1X2 strict1Y2 W1 W2 τTilde τ νTilde ν θ V →
        ((∃ τ' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin stepFiltration 0 1 τ' ∧
            expectedUtility1 fairCoin strict1X1 strict1Y1 (τ 2) (ν 2) <
              expectedUtility1 fairCoin strict1X1 strict1Y1 τ' (ν 2)) ∧
          ¬ (∀ τ' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin stepFiltration 0 1 τ' →
            expectedUtility1 fairCoin strict1X1 strict1Y1 τ' (ν 2) ≤
              expectedUtility1 fairCoin strict1X1 strict1Y1 (τ 2) (ν 2)))) ∧
    (IsProbabilityMeasure fairCoin ∧ constBotFiltration ≤ stepFiltration ∧
      constBotFiltration 1 < stepFiltration 1 ∧
      IsClassD fairCoin stepFiltration 2 stepOpt2X1 ∧
      IsClassD fairCoin stepFiltration 2 (fun _ _ ↦ (-1 : ℝ)) ∧
      IsClassD fairCoin constBotFiltration 2 stepOpt2X2 ∧
      IsClassD fairCoin constBotFiltration 2 stepOpt2Y2 ∧
      (∀ t ≤ 2, ∀ b, (-1 : ℝ) < stepOpt2X1 t b) ∧
      (∀ t ≤ 2, ∀ b, stepOpt2Y2 t b < stepOpt2X2 t b) ∧
      ∀ W1 W2 τTilde τ νTilde ν θ V,
        IsGameRecursion fairCoin stepFiltration constBotFiltration 2
          stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) stepOpt2X2 stepOpt2Y2 W1 W2 τTilde τ νTilde ν θ V →
        ((∃ ν' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin constBotFiltration 0 2 ν' ∧
            expectedUtility2 fairCoin stepOpt2X2 stepOpt2Y2 (τ 2) (ν 2) <
              expectedUtility2 fairCoin stepOpt2X2 stepOpt2Y2 (τ 2) ν') ∧
          ¬ (∀ ν' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin constBotFiltration 0 2 ν' →
            expectedUtility2 fairCoin stepOpt2X2 stepOpt2Y2 (τ 2) ν' ≤
              expectedUtility2 fairCoin stepOpt2X2 stepOpt2Y2 (τ 2) (ν 2)))) :=
  ⟨disproof_lemma_step_optimality_part1, disproof_lemma_step_optimality_part2⟩

/-- Canonical specialization of `disproof_lemma_step_optimality` to `tauSeq` and `nuSeq`. -/
theorem disproof_lemma_step_optimality_canonical :
    (let τ := tauSeq fairCoin stepFiltration constBotFiltration 1
        strict1X1 strict1Y1 strict1X2 strict1Y2
      let ν := nuSeq fairCoin stepFiltration constBotFiltration 1
        strict1X1 strict1Y1 strict1X2 strict1Y2
      (∃ τ' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin stepFiltration 0 1 τ' ∧
        expectedUtility1 fairCoin strict1X1 strict1Y1 (τ 2) (ν 2) <
          expectedUtility1 fairCoin strict1X1 strict1Y1 τ' (ν 2)) ∧
      ¬ (∀ τ' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin stepFiltration 0 1 τ' →
        expectedUtility1 fairCoin strict1X1 strict1Y1 τ' (ν 2) ≤
          expectedUtility1 fairCoin strict1X1 strict1Y1 (τ 2) (ν 2))) ∧
    (let τ := tauSeq fairCoin stepFiltration constBotFiltration 2
        stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) stepOpt2X2 stepOpt2Y2
      let ν := nuSeq fairCoin stepFiltration constBotFiltration 2
        stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) stepOpt2X2 stepOpt2Y2
      (∃ ν' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin constBotFiltration 0 2 ν' ∧
        expectedUtility2 fairCoin stepOpt2X2 stepOpt2Y2 (τ 2) (ν 2) <
          expectedUtility2 fairCoin stepOpt2X2 stepOpt2Y2 (τ 2) ν') ∧
      ¬ (∀ ν' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin constBotFiltration 0 2 ν' →
        expectedUtility2 fairCoin stepOpt2X2 stepOpt2Y2 (τ 2) ν' ≤
          expectedUtility2 fairCoin stepOpt2X2 stepOpt2Y2 (τ 2) (ν 2))) := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  obtain ⟨h1, h2⟩ := disproof_lemma_step_optimality
  refine ⟨h1.2.2.2.2.2.2.2.2.2 _ _ _ _ _ _ _ _ (isGameRecursion_canonical
      h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1 h1.2.2.2.2.2.2.1),
    h2.2.2.2.2.2.2.2.2.2 _ _ _ _ _ _ _ _ (isGameRecursion_canonical
      h2.2.2.2.1 h2.2.2.2.2.1 h2.2.2.2.2.2.1 h2.2.2.2.2.2.2.1)⟩

end StepOptimalityAndStrict1

section HamadeneDisproof

/-- Under the `T = 2` Hamadene counterexample, any `IsGameRecursion` produces `θ 2 ≡ 0`,
`τ n ≡ 1`, and `ν n ≡ 0` for all `n ≥ 2`. -/
theorem hamadene_recursion_all {W1 W2 : ℕ → ℕ → Bool → ℝ}
    {τTilde τ νTilde ν θ : ℕ → Bool → WithTop ℕ} {V : ℕ → ℕ → Bool → EReal}
    (hrec : IsGameRecursion fairCoin stepFiltration constBotFiltration 2
      stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) hamadeneX2 hamadeneY2 W1 W2 τTilde τ νTilde ν θ V) :
    θ 2 = (fun _ ↦ (0 : WithTop ℕ)) ∧
      ∀ n ≥ 2, τ n = (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) ∧ ν n = (fun _ ↦ (0 : WithTop ℕ)) := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  obtain ⟨hτ1, hν1, hτm, hW1, hW2, hV, hstep⟩ := isGameRecursion_iff.mp hrec
  obtain ⟨hτT, hτs, hνT, hνs, hθs⟩ := hstep 1 le_rfl
  have hpay1 : ∀ σ, IsGameStoppingTime fairCoin stepFiltration 0 2 σ →
      ∀ b, player1StepPayoff 2 stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) σ (ν 1) b =
        stoppedValue stepOpt2X1 σ b := by
    intro σ hσ b
    obtain ⟨_, _, hk2, hk⟩ := isGameStoppingTime_bool_mem hσ b
    rw [hν1]
    exact player1StepPayoff_at_T (hk ▸ WithTop.coe_le_coe.mpr hk2)
  have hσ1_F : IsGameStoppingTime fairCoin stepFiltration 1 2
      (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) :=
    isGameStoppingTime_const fairCoin stepFiltration le_rfl (by decide)
  have hW1_0 : ∀ b, W1 1 0 b = 10 := by
    refine essSup_eq_of_bot stepFiltration 0 2 stepFiltration_zero
      (fun σ ↦ player1StepPayoff 2 stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) σ (ν 1))
      (hW1 1 le_rfl 0 (by decide)).1 (hW1 1 le_rfl 0 (by decide)).2 10 ?_ ?_
    · intro σ hσ
      rw [integral_fairCoin]
      have hle : ∀ b, player1StepPayoff 2 stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) σ (ν 1) b ≤ 10 :=
        fun b ↦ by
          rw [hpay1 σ hσ b]
          obtain ⟨k, _, hk2, hk⟩ := isGameStoppingTime_bool_mem hσ b
          rw [stoppedValue_of_eq hk]
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp
      linarith [hle true, hle false]
    · refine ⟨fun _ ↦ ((1 : ℕ) : WithTop ℕ), hσ1_F.mono_start (Nat.zero_le 1), ?_⟩
      rw [integral_fairCoin, hpay1 _ (hσ1_F.mono_start (Nat.zero_le 1)) true,
        hpay1 _ (hσ1_F.mono_start (Nat.zero_le 1)) false,
        stoppedValue_const_bool, stoppedValue_const_bool]
      simp; norm_num
  have hW1_1 : ∀ b, W1 1 1 b = 10 := by
    refine essSup_eq_of_top stepFiltration 1 2 (stepFiltration_succ 0) fairCoin_singleton_ne_zero
      (fun σ ↦ player1StepPayoff 2 stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) σ (ν 1))
      (hW1 1 le_rfl 1 (by decide)).2 (fun _ ↦ 10) ?_ ?_
    · intro σ hσ b
      rw [hpay1 σ (hσ.mono_start (Nat.zero_le 1)) b]
      obtain ⟨k, _, hk2, hk⟩ := isGameStoppingTime_bool_mem hσ b
      rw [stoppedValue_of_eq hk]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp
    · intro b
      refine ⟨fun _ ↦ ((1 : ℕ) : WithTop ℕ), hσ1_F, ?_⟩
      rw [hpay1 _ (hσ1_F.mono_start (Nat.zero_le 1)) b, stoppedValue_const_bool]
      simp
  have hτ2 : τ 2 = fun _ ↦ ((1 : ℕ) : WithTop ℕ) := by
    have hhit : ∀ b, hittingTime 2 (W1 1) stepOpt2X1 b = ((1 : ℕ) : WithTop ℕ) := fun b ↦
      hittingTime_eq_coe_of (t := 1) (by decide) (by rw [hW1_1]; simp) fun s hs ↦ by
        obtain rfl : s = 0 := by omega
        rw [hW1_0]; simp
    ext b
    rw [hτs, hτT]
    simp only [hhit b, hτ1, hν1]
    decide
  have hτ1_c : (∀ s : ℕ, MeasurableSet {b : Bool | τ 1 b ≤ (s : WithTop ℕ)}) :=
    fun _ ↦ measurableSet_le (hτm 1 le_rfl) measurable_const
  have hfilt1 : enlargedFiltration constBotFiltration (τ 1) hτ1_c = constBotFiltration :=
    enlargedFiltration_eq_of_eq_const constBotFiltration hτ1_c hτ1
  have hpay2_1 : ∀ (k : ℕ), k ≤ 2 → ∀ b,
      payoff2 hamadeneX2 hamadeneY2 (τ 1) (fun _ ↦ (k : WithTop ℕ)) b =
        if k = 0 then 5 else if k = 1 then 4 else 0 := fun k hk b ↦ by
    rw [payoff2_apply, hτ1]
    dsimp only
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · rw [ite_eq_left (by decide), stoppedValue_const_bool]; simp
    · rw [ite_eq_left (by decide), stoppedValue_const_bool]; simp
    · rw [ite_eq_right (lt_irrefl _), stoppedValue_const_bool]; simp
  have hσ0_G : IsGameStoppingTime fairCoin constBotFiltration 0 2
      (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) :=
    isGameStoppingTime_const fairCoin _ le_rfl (by decide)
  have hσ0_en : IsGameStoppingTime fairCoin
      (enlargedFiltration constBotFiltration (τ 1) hτ1_c) 0 2
      (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) := by
    rw [hfilt1]; exact hσ0_G
  have hW2_0 : ∀ b, W2 1 0 b = 5 := by
    have h0 := hW2 1 le_rfl 0 (by decide) hτ1_c
    have hm0 : enlargedFiltration constBotFiltration (τ 1) hτ1_c 0 = ⊥ := by
      rw [hfilt1, constBotFiltration_apply]
    refine essSup_eq_of_bot _ 0 2 hm0 (payoff2 hamadeneX2 hamadeneY2 (τ 1))
      h0.1 h0.2 5 ?_ ?_
    · intro σ hσ
      rw [hfilt1] at hσ
      obtain ⟨k, _, hk2, rfl⟩ := isGameStoppingTime_constBot_cases hσ
      rw [integral_fairCoin, hpay2_1 k hk2 true, hpay2_1 k hk2 false]
      split_ifs <;> norm_num
    · refine ⟨fun _ ↦ ((0 : ℕ) : WithTop ℕ), hσ0_en, ?_⟩
      rw [integral_fairCoin, hpay2_1 0 (by decide) true, hpay2_1 0 (by decide) false]
      norm_num
  have hν2 : ν 2 = fun _ ↦ (0 : WithTop ℕ) := by
    have hhit : ∀ b, hittingTime 2 (W2 1) hamadeneX2 b = ((0 : ℕ) : WithTop ℕ) := fun b ↦
      hittingTime_eq_coe_of (t := 0) (by decide) (by rw [hW2_0]; simp)
        fun _ hs ↦ absurd hs (Nat.not_lt_zero _)
    ext b
    rw [hνs, hνT]
    simp only [hhit b, hτ1, hν1]
    decide
  have hset1 : {b : Bool | ((0 : ℕ) : WithTop ℕ) < τ 1 b} = Set.univ := by
    ext b; rw [hτ1]; simp
  have hpos1 : 0 < fairCoin {b : Bool | ((0 : ℕ) : WithTop ℕ) < τ 1 b} := by
    rw [hset1, measure_univ]; norm_num
  have hV1_spec := hV 1 le_rfl 0 (by decide)
  have hV1_0 : ∀ b, V 1 0 b = (5 : EReal) :=
    condValueV_eq_of_bot constBotFiltration 0 2 (constBotFiltration_apply 0) hpos1
      hV1_spec.1 (hV1_spec.2.1 hpos1) 5
      (fun σ hσ ↦ by
        rw [hset1, cond_fairCoin_univ]
        obtain ⟨k, _, hk2, rfl⟩ := isGameStoppingTime_constBot_cases hσ
        rw [integral_fairCoin, hpay2_1 k hk2 true, hpay2_1 k hk2 false]
        split_ifs <;> norm_num)
      ⟨fun _ ↦ ((0 : ℕ) : WithTop ℕ), hσ0_G, by
        rw [hset1, cond_fairCoin_univ, integral_fairCoin, hpay2_1 0 (by decide) true,
          hpay2_1 0 (by decide) false]
        norm_num⟩
  have hθ2 : θ 2 = fun _ ↦ (0 : WithTop ℕ) := by
    have hhit : ∀ b, hittingTime 2 (V 1) (fun t ω ↦ (hamadeneX2 t ω : EReal)) b =
        ((0 : ℕ) : WithTop ℕ) := fun b ↦
      hittingTime_eq_coe_of (t := 0) (by decide) (by rw [hV1_0]; simp; rfl)
        fun _ hs ↦ absurd hs (Nat.not_lt_zero _)
    ext b
    rw [hθs]
    simp only [hhit b]
    decide
  refine ⟨hθ2, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => exact ⟨hτ2, hν2⟩
  | succ m ih =>
    obtain ⟨ihτ, ihν⟩ := ih (Nat.le_add_left 2 m)
    have hm2 : 1 ≤ m + 2 := by omega
    have hτ_next : τ (m + 1 + 2) = fun _ ↦ ((1 : ℕ) : WithTop ℕ) := by
      rw [show m + 1 + 2 = (m + 2) + 1 by omega]
      rw [tau_succ_eq_of_nu_zero (by decide) hrec hm2 ihν (-1) (fun _ ↦ rfl)
        (fun t _ b ↦ by
          rcases (by omega : t = 0 ∨ t = 1 ∨ t ≥ 2) with rfl | rfl | ht
          · simp
          · simp; norm_num
          · simp [stepOpt2X1_apply, show t ≠ 1 by omega])
        (fun t _ ↦ by
          cases t with
          | zero => exact Or.inl stepFiltration_zero
          | succ t => exact Or.inr (stepFiltration_succ t))]
      exact ihτ
    have hτn_c : (∀ s : ℕ, MeasurableSet {b : Bool | τ (m + 2) b ≤ (s : WithTop ℕ)}) :=
      fun _ ↦ measurableSet_le (hτm (m + 2) hm2) measurable_const
    have hfilt : enlargedFiltration constBotFiltration (τ (m + 2)) hτn_c = constBotFiltration :=
      enlargedFiltration_eq_of_eq_const constBotFiltration hτn_c ihτ
    have hpay2 : ∀ (k : ℕ), k ≤ 2 → ∀ b,
        payoff2 hamadeneX2 hamadeneY2 (τ (m + 2)) (fun _ ↦ (k : WithTop ℕ)) b =
          if k = 0 then 5 else 100 := fun k hk b ↦ by
      rw [payoff2_apply, ihτ]
      dsimp only
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · rw [ite_eq_left (by decide), stoppedValue_const_bool]; simp
      · rw [ite_eq_right (lt_irrefl _), stoppedValue_const_bool]; simp
      · rw [ite_eq_right (by decide), stoppedValue_const_bool]; simp
    have hW2_val : ∀ t ∈ ({0, 1, 2} : Finset ℕ), ∀ b, W2 (m + 2) t b = 100 := fun t ht b ↦ by
      have ht2 : t ≤ 2 := by
        rcases Finset.mem_insert.mp ht with rfl | ht
        · decide
        · rcases Finset.mem_insert.mp ht with rfl | ht
          · decide
          · rcases Finset.mem_singleton.mp ht with rfl; decide
      have ht_spec := hW2 (m + 2) hm2 t ht2 hτn_c
      have hm_bot : enlargedFiltration constBotFiltration (τ (m + 2)) hτn_c t = ⊥ := by
        rw [hfilt, constBotFiltration_apply]
      refine essSup_eq_of_bot _ t 2 hm_bot (payoff2 hamadeneX2 hamadeneY2 (τ (m + 2)))
        ht_spec.1 ht_spec.2 100 ?_ ?_ b
      · intro σ hσ
        rw [hfilt] at hσ
        obtain ⟨k, _, hk2, rfl⟩ := isGameStoppingTime_constBot_cases hσ
        rw [integral_fairCoin, hpay2 k hk2 true, hpay2 k hk2 false]
        split_ifs <;> norm_num
      · have hσ2 : IsGameStoppingTime fairCoin
            (enlargedFiltration constBotFiltration (τ (m + 2)) hτn_c) t 2
            (fun _ ↦ ((2 : ℕ) : WithTop ℕ)) :=
          isGameStoppingTime_const fairCoin _ ht2 le_rfl
        refine ⟨fun _ ↦ ((2 : ℕ) : WithTop ℕ), hσ2, ?_⟩
        rw [integral_fairCoin, hpay2 2 le_rfl true, hpay2 2 le_rfl false]
        norm_num
    obtain ⟨_, _, hνTm, hνsm, _⟩ := hstep (m + 2) hm2
    have hhit : ∀ b, hittingTime 2 (W2 (m + 2)) hamadeneX2 b = ⊤ := fun b ↦
      hittingTime_eq_top_iff.mpr fun t ht ↦ by
        rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
        · rw [hW2_val 0 (by decide) b]; simp
        · rw [hW2_val 1 (by decide) b]; simp
        · rw [hW2_val 2 (by decide) b]; simp
    have hν_next : ν (m + 1 + 2) = fun _ ↦ (0 : WithTop ℕ) := by
      ext b
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, hνsm, hνTm]
      simp only [hhit b, ihτ, ihν]
      decide
    exact ⟨hτ_next, hν_next⟩

/-- Refutation of Proposition `\ref{lemma: Hamadene}` (`main.tex:189-203`) on `T = 2` under
strict `Y1 < X1` and `𝒢 1 < ℱ 1`: the limit pair `(τ^*, ν^*)` fails both best-response
inequalities (2) and (3). -/
theorem disproof_prop_hamadene :
    IsProbabilityMeasure fairCoin ∧ constBotFiltration ≤ stepFiltration ∧
    constBotFiltration 1 < stepFiltration 1 ∧
    IsClassD fairCoin stepFiltration 2 stepOpt2X1 ∧
    IsClassD fairCoin stepFiltration 2 (fun _ _ ↦ (-1 : ℝ)) ∧
    IsClassD fairCoin constBotFiltration 2 hamadeneX2 ∧
    IsClassD fairCoin constBotFiltration 2 hamadeneY2 ∧
    (∀ t ≤ 2, ∀ b, (-1 : ℝ) < stepOpt2X1 t b) ∧
    ∀ W1 W2 τTilde τ νTilde ν θ V,
      IsGameRecursion fairCoin stepFiltration constBotFiltration 2
        stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) hamadeneX2 hamadeneY2 W1 W2 τTilde τ νTilde ν θ V →
      ∀ τStar νStar : Bool → WithTop ℕ,
        (∀ b, Tendsto (fun n ↦ τ n b) atTop (𝓝 (τStar b))) →
        (∀ b, Tendsto (fun n ↦ ν n b) atTop (𝓝 (νStar b))) →
        τStar = (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) ∧
        νStar = (fun _ ↦ (0 : WithTop ℕ)) ∧
        ((∃ τ' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin stepFiltration 0 2 τ' ∧
            expectedUtility1 fairCoin stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) τStar νStar <
              expectedUtility1 fairCoin stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) τ' νStar) ∧
          ¬ (∀ τ' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin stepFiltration 0 2 τ' →
            expectedUtility1 fairCoin stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) τ' νStar ≤
              expectedUtility1 fairCoin stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) τStar νStar)) ∧
        ((∃ ν' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin constBotFiltration 0 2 ν' ∧
            expectedUtility2 fairCoin hamadeneX2 hamadeneY2 τStar νStar <
              expectedUtility2 fairCoin hamadeneX2 hamadeneY2 τStar ν') ∧
          ¬ (∀ ν' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin constBotFiltration 0 2 ν' →
            expectedUtility2 fairCoin hamadeneX2 hamadeneY2 τStar ν' ≤
              expectedUtility2 fairCoin hamadeneX2 hamadeneY2 τStar νStar)) := by
  refine ⟨isProbabilityMeasure_fairCoin, constBotFiltration_le_stepFiltration,
    by simpa using bot_lt_top_bool, isClassD_stepFiltration (fun _ ↦ by simp),
    isClassD_stepFiltration (fun _ ↦ rfl), isClassD_constBotFiltration (fun _ _ ↦ by simp),
    isClassD_constBotFiltration (fun _ _ ↦ by simp),
    fun t _ _ ↦ by
      rcases (by omega : t = 0 ∨ t = 1 ∨ t ≥ 2) with rfl | rfl | ht
      · simp
      · simp; norm_num
      · simp [stepOpt2X1_apply, show t ≠ 1 by omega],
    fun W1 W2 τTilde τ νTilde ν θ V hrec τStar νStar hτlim hνlim ↦ ?_⟩
  obtain ⟨_, hall⟩ := hamadene_recursion_all hrec
  have hτStar : τStar = fun _ ↦ ((1 : ℕ) : WithTop ℕ) := funext fun b ↦
    eq_of_eventually_eq_tendsto (fun n hn ↦ congrFun (hall n hn).1 b) (hτlim b)
  have hνStar : νStar = fun _ ↦ (0 : WithTop ℕ) := funext fun b ↦
    eq_of_eventually_eq_tendsto (fun n hn ↦ congrFun (hall n hn).2 b) (hνlim b)
  refine ⟨hτStar, hνStar, ?_, ?_⟩
  · have hτ0 : IsGameStoppingTime fairCoin stepFiltration 0 2 (fun _ ↦ (0 : WithTop ℕ)) :=
      isGameStoppingTime_const fairCoin stepFiltration le_rfl (by decide)
    have hlt : expectedUtility1 fairCoin stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) τStar νStar <
        expectedUtility1 fairCoin stepOpt2X1 (fun _ _ ↦ (-1 : ℝ))
          (fun _ ↦ (0 : WithTop ℕ)) νStar := by
      rw [expectedUtility1_fairCoin, expectedUtility1_fairCoin, hτStar, hνStar]
      have hp1 : ∀ b, payoff1 stepOpt2X1 (fun _ _ ↦ (-1 : ℝ))
          (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) (fun _ ↦ (0 : WithTop ℕ)) b = -1 := fun b ↦ by
        rw [payoff1_apply, ite_eq_right (by decide), stoppedValue_eq_of_cast (k := 0) (by simp)]
      have hp0 : ∀ b, payoff1 stepOpt2X1 (fun _ _ ↦ (-1 : ℝ))
          (fun _ ↦ (0 : WithTop ℕ)) (fun _ ↦ (0 : WithTop ℕ)) b = 0 := fun b ↦ by
        rw [payoff1_apply, ite_eq_left le_rfl, stoppedValue_eq_of_cast (k := 0) (by simp)]
        simp
      rw [hp1 true, hp1 false, hp0 true, hp0 false]
      norm_num
    exact ⟨⟨fun _ ↦ (0 : WithTop ℕ), hτ0, hlt⟩, fun h ↦ not_le_of_gt hlt (h _ hτ0)⟩
  · have hν1 : IsGameStoppingTime fairCoin constBotFiltration 0 2
        (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) :=
      isGameStoppingTime_const fairCoin constBotFiltration (k := 1) (Nat.zero_le 1) (by decide)
    have hlt : expectedUtility2 fairCoin hamadeneX2 hamadeneY2 τStar νStar <
        expectedUtility2 fairCoin hamadeneX2 hamadeneY2 τStar
          (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) := by
      rw [expectedUtility2_fairCoin, expectedUtility2_fairCoin, hτStar, hνStar]
      have hp0 : ∀ b, payoff2 hamadeneX2 hamadeneY2
          (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) (fun _ ↦ (0 : WithTop ℕ)) b = 5 := fun b ↦ by
        rw [payoff2_apply, ite_eq_left (by decide), stoppedValue_eq_of_cast (k := 0) (by simp)]
        simp
      have hp1 : ∀ b, payoff2 hamadeneX2 hamadeneY2
          (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) b = 100 := fun b ↦ by
        rw [payoff2_apply, ite_eq_right (lt_irrefl _), stoppedValue_const_bool]
        simp
      rw [hp0 true, hp0 false, hp1 true, hp1 false]
      norm_num
    exact ⟨⟨fun _ ↦ ((1 : ℕ) : WithTop ℕ), hν1, hlt⟩, fun h ↦ not_le_of_gt hlt (h _ hν1)⟩

/-- Canonical specialization of `disproof_prop_hamadene` to `tauSeq` and `nuSeq`. -/
theorem disproof_prop_hamadene_canonical :
    let τ := tauSeq fairCoin stepFiltration constBotFiltration 2
      stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) hamadeneX2 hamadeneY2
    let ν := nuSeq fairCoin stepFiltration constBotFiltration 2
      stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) hamadeneX2 hamadeneY2
    (∀ b, Tendsto (fun n ↦ τ n b) atTop (𝓝 ((1 : ℕ) : WithTop ℕ))) ∧
    (∀ b, Tendsto (fun n ↦ ν n b) atTop (𝓝 (0 : WithTop ℕ))) ∧
    ((∃ τ' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin stepFiltration 0 2 τ' ∧
        expectedUtility1 fairCoin stepOpt2X1 (fun _ _ ↦ (-1 : ℝ))
          (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) (fun _ ↦ (0 : WithTop ℕ)) <
          expectedUtility1 fairCoin stepOpt2X1 (fun _ _ ↦ (-1 : ℝ))
            τ' (fun _ ↦ (0 : WithTop ℕ))) ∧
      ¬ (∀ τ' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin stepFiltration 0 2 τ' →
        expectedUtility1 fairCoin stepOpt2X1 (fun _ _ ↦ (-1 : ℝ))
          τ' (fun _ ↦ (0 : WithTop ℕ)) ≤
          expectedUtility1 fairCoin stepOpt2X1 (fun _ _ ↦ (-1 : ℝ))
            (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) (fun _ ↦ (0 : WithTop ℕ)))) ∧
    ((∃ ν' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin constBotFiltration 0 2 ν' ∧
        expectedUtility2 fairCoin hamadeneX2 hamadeneY2
          (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) (fun _ ↦ (0 : WithTop ℕ)) <
          expectedUtility2 fairCoin hamadeneX2 hamadeneY2
            (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) ν') ∧
      ¬ (∀ ν' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin constBotFiltration 0 2 ν' →
        expectedUtility2 fairCoin hamadeneX2 hamadeneY2
          (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) ν' ≤
          expectedUtility2 fairCoin hamadeneX2 hamadeneY2
            (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) (fun _ ↦ (0 : WithTop ℕ)))) := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  have h := disproof_prop_hamadene
  have hrec := isGameRecursion_canonical h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
  obtain ⟨_, hall⟩ := hamadene_recursion_all hrec
  have hτt : ∀ b, Tendsto (fun n ↦ tauSeq fairCoin stepFiltration constBotFiltration 2
      stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) hamadeneX2 hamadeneY2 n b) atTop
      (𝓝 ((1 : ℕ) : WithTop ℕ)) := fun b ↦
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ (congrFun (hall n hn).1 b).symm⟩)
  have hνt : ∀ b, Tendsto (fun n ↦ nuSeq fairCoin stepFiltration constBotFiltration 2
      stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) hamadeneX2 hamadeneY2 n b) atTop
      (𝓝 (0 : WithTop ℕ)) := fun b ↦
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ (congrFun (hall n hn).2 b).symm⟩)
  obtain ⟨_, _, h1, h2⟩ :=
    h.2.2.2.2.2.2.2.2 _ _ _ _ _ _ _ _ hrec _ _ hτt hνt
  exact ⟨hτt, hνt, h1, h2⟩

/-- Strict-payoff (`Y1 < X1` and `Y2 < X2`) refutation of Proposition `\ref{lemma: Hamadene}`
part (2) on `T = 1` with `𝒢 1 < ℱ 1`. -/
theorem disproof_prop_hamadene_strict :
    IsProbabilityMeasure fairCoin ∧ constBotFiltration ≤ stepFiltration ∧
    constBotFiltration 1 < stepFiltration 1 ∧
    IsClassD fairCoin stepFiltration 1 strict1X1 ∧
    IsClassD fairCoin stepFiltration 1 strict1Y1 ∧
    IsClassD fairCoin constBotFiltration 1 strict1X2 ∧
    IsClassD fairCoin constBotFiltration 1 strict1Y2 ∧
    (∀ t ≤ 1, ∀ b, strict1Y1 t b < strict1X1 t b) ∧
    (∀ t ≤ 1, ∀ b, strict1Y2 t b < strict1X2 t b) ∧
    ∀ W1 W2 τTilde τ νTilde ν θ V,
      IsGameRecursion fairCoin stepFiltration constBotFiltration 1
        strict1X1 strict1Y1 strict1X2 strict1Y2 W1 W2 τTilde τ νTilde ν θ V →
      ∀ τStar νStar : Bool → WithTop ℕ,
        (∀ b, Tendsto (fun n ↦ τ n b) atTop (𝓝 (τStar b))) →
        (∀ b, Tendsto (fun n ↦ ν n b) atTop (𝓝 (νStar b))) →
        τStar = (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) ∧
        νStar = (fun _ ↦ (0 : WithTop ℕ)) ∧
        (∃ τ' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin stepFiltration 0 1 τ' ∧
          expectedUtility1 fairCoin strict1X1 strict1Y1 τStar νStar <
            expectedUtility1 fairCoin strict1X1 strict1Y1 τ' νStar) ∧
        ¬ (∀ τ' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin stepFiltration 0 1 τ' →
          expectedUtility1 fairCoin strict1X1 strict1Y1 τ' νStar ≤
            expectedUtility1 fairCoin strict1X1 strict1Y1 τStar νStar) := by
  have h1 := disproof_lemma_step_optimality.1
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1,
    fun W1 W2 τTilde τ νTilde ν θ V hrec τStar νStar hτlim hνlim ↦ ?_⟩
  have hall := strict1_recursion_all hrec
  have hτStar : τStar = fun _ ↦ ((1 : ℕ) : WithTop ℕ) := funext fun b ↦
    eq_of_eventually_eq_tendsto (fun n hn ↦ congrFun (hall n hn).1 b) (hτlim b)
  have hνStar : νStar = fun _ ↦ (0 : WithTop ℕ) := funext fun b ↦
    eq_of_eventually_eq_tendsto (fun n hn ↦ congrFun (hall n hn).2.1 b) (hνlim b)
  obtain ⟨hτ2, hν2, _⟩ := hall 2 le_rfl
  obtain ⟨⟨τ', hτ', hlt⟩, _⟩ := h1.2.2.2.2.2.2.2.2.2 _ _ _ _ _ _ _ _ hrec
  have hlt' : expectedUtility1 fairCoin strict1X1 strict1Y1 τStar νStar <
      expectedUtility1 fairCoin strict1X1 strict1Y1 τ' νStar := by
    rwa [hτStar, hνStar, ← hτ2, ← hν2]
  exact ⟨hτStar, hνStar, ⟨τ', hτ', hlt'⟩, fun h ↦ not_le_of_gt hlt' (h τ' hτ')⟩

end HamadeneDisproof

end Papers.arxiv_2112_06527
