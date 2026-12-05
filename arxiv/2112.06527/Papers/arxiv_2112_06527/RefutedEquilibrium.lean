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

public import Papers.arxiv_2112_06527.RefutedHamadene

import TauCeti.Probability.Process.StoppedValue

/-!
# Equivalence Formula and Nash Equilibrium Disproofs (`arXiv:2112.06527`)

This module formalizes explicit finite-horizon `Bool` fair-coin counterexamples refuting
`\eqref{eq: nu*}` (`main.tex:218`), Corollary `\ref{cor: equivalence}` (`main.tex:221-225`), and
Theorem `\ref{thm: equilibrium}` (`main.tex:228-230`), universally over every tuple
`(W1, W2, τTilde, τ, νTilde, ν, θ, V)` satisfying `IsGameRecursion` and specialized to the
canonical sequences `tauSeq`, `nuSeq`, `thetaSeq`, and `thetaStar`.

## Main declarations

* `Papers.arxiv_2112_06527.disproof_cor_equivalence`,
  `Papers.arxiv_2112_06527.disproof_cor_equivalence_canonical`: counterexample on `T = 3` under
  strict `Y1 < X1` refuting `\eqref{eq: nu*}` (`main.tex:218`) and Corollary
  `\ref{cor: equivalence}` (`main.tex:221-225`).
* `Papers.arxiv_2112_06527.disproof_thm_equilibrium`,
  `Papers.arxiv_2112_06527.disproof_thm_equilibrium_canonical`: counterexamples refuting Theorem
  `\ref{thm: equilibrium}` (`main.tex:228-230`), showing `(τ^*, θ^*)` fails to be a Nash
  equilibrium both under strict `Y1 < X1, Y2 < X2` (`T = 1`) and where both players possess
  strictly profitable deviations (`T = 2`, `Y1 < X1`).

## Source correspondence

* Equation `\eqref{eq: nu*}` and Corollary `\ref{cor: equivalence}`
  (`main.tex:218, 221-225`): `disproof_cor_equivalence`,
  `disproof_cor_equivalence_canonical`.
* Theorem `\ref{thm: equilibrium}` (`main.tex:228-230`):
  `disproof_thm_equilibrium`, `disproof_thm_equilibrium_canonical`.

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

section EquivalenceDisproof

private lemma equiv_step1 {W1 W2 : ℕ → ℕ → Bool → ℝ}
    {τTilde τ νTilde ν θ : ℕ → Bool → WithTop ℕ} {V : ℕ → ℕ → Bool → EReal}
    (hrec : IsGameRecursion fairCoin stepFiltration constBotFiltration 3
      equivX1 (fun _ _ ↦ (-1 : ℝ)) equivX2 equivY2 W1 W2 τTilde τ νTilde ν θ V) :
    τ 2 = (fun b ↦ if b then (3 : WithTop ℕ) else (2 : WithTop ℕ)) ∧
      ν 2 = (fun _ ↦ (0 : WithTop ℕ)) ∧ θ 2 = (fun _ ↦ (0 : WithTop ℕ)) := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  obtain ⟨hτ1, hν1, hτm, hW1, hW2, hV, hstep⟩ := isGameRecursion_iff.mp hrec
  obtain ⟨hτT, hτs, hνT, hνs, hθs⟩ := hstep 1 le_rfl
  have hpay1 : ∀ σ, IsGameStoppingTime fairCoin stepFiltration 0 3 σ →
      ∀ b, player1StepPayoff 3 equivX1 (fun _ _ ↦ (-1 : ℝ)) σ (ν 1) b =
        stoppedValue equivX1 σ b := by
    intro σ hσ b
    obtain ⟨_, _, hk3, hk⟩ := isGameStoppingTime_bool_mem hσ b
    rw [hν1]
    exact player1StepPayoff_at_T (hk ▸ WithTop.coe_le_coe.mpr hk3)
  let σw : Bool → WithTop ℕ := fun b ↦ if b then (3 : WithTop ℕ) else (2 : WithTop ℕ)
  have hσw1 : IsGameStoppingTime fairCoin stepFiltration 1 3 σw :=
    isGameStoppingTime_of_top_at (stepFiltration_succ 0)
      (fun b ↦ by cases b <;> dsimp [σw] <;> decide)
      (fun b ↦ by cases b <;> dsimp [σw] <;> decide)
  have hσw2 : IsGameStoppingTime fairCoin stepFiltration 2 3 σw :=
    isGameStoppingTime_of_top_at (stepFiltration_succ 1)
      (fun b ↦ by cases b <;> dsimp [σw] <;> decide)
      (fun b ↦ by cases b <;> dsimp [σw] <;> decide)
  have hW1_0 : ∀ b, W1 1 0 b = (15 / 2 : ℝ) := by
    refine essSup_eq_of_bot stepFiltration 0 3 stepFiltration_zero
      (fun σ ↦ player1StepPayoff 3 equivX1 (fun _ _ ↦ (-1 : ℝ)) σ (ν 1))
      (hW1 1 le_rfl 0 (by decide)).1 (hW1 1 le_rfl 0 (by decide)).2 (15 / 2) ?_ ?_
    · intro σ hσ
      rw [integral_fairCoin]
      have hle : ∀ b, player1StepPayoff 3 equivX1 (fun _ _ ↦ (-1 : ℝ)) σ (ν 1) b ≤
          if b then 5 else 10 := fun b ↦ by
        rw [hpay1 σ hσ b]
        obtain ⟨k, _, hk3, hk⟩ := isGameStoppingTime_bool_mem hσ b
        rw [stoppedValue_of_eq hk]
        (rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          cases b <;> simp); norm_num
      have h1 := hle true; have h2 := hle false
      simp only [↓reduceIte] at h1
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      linarith
    · refine ⟨σw, hσw1.mono_start (Nat.zero_le 1), ?_⟩
      rw [integral_fairCoin, hpay1 _ (hσw1.mono_start (Nat.zero_le 1)) true,
        hpay1 _ (hσw1.mono_start (Nat.zero_le 1)) false,
        stoppedValue_eq_of_cast (k := 3) (by simp [σw]),
        stoppedValue_eq_of_cast (k := 2) (by simp [σw])]
      simp; norm_num
  have hW1_ge1 : ∀ t ∈ ({1, 2} : Finset ℕ), ∀ b, W1 1 t b = if b then 5 else 10 := by
    intro t ht b
    rcases Finset.mem_insert.mp ht with rfl | ht
    · refine essSup_eq_of_top stepFiltration 1 3 (stepFiltration_succ 0) fairCoin_singleton_ne_zero
        (fun σ ↦ player1StepPayoff 3 equivX1 (fun _ _ ↦ (-1 : ℝ)) σ (ν 1))
        (hW1 1 le_rfl 1 (by decide)).2 (fun b' ↦ if b' then 5 else 10) ?_ ?_ b
      · intro σ hσ b'
        rw [hpay1 σ (hσ.mono_start (Nat.zero_le 1)) b']
        obtain ⟨k, _, hk3, hk⟩ := isGameStoppingTime_bool_mem hσ b'
        rw [stoppedValue_of_eq hk]
        (rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          cases b' <;> simp); norm_num
      · intro b'
        refine ⟨σw, hσw1, ?_⟩
        rw [hpay1 _ (hσw1.mono_start (Nat.zero_le 1)) b']
        cases b' <;>
          [rw [stoppedValue_eq_of_cast (k := 2) (by simp [σw])];
           rw [stoppedValue_eq_of_cast (k := 3) (by simp [σw])]] <;> simp
    · rcases Finset.mem_singleton.mp ht with rfl
      refine essSup_eq_of_top stepFiltration 2 3 (stepFiltration_succ 1) fairCoin_singleton_ne_zero
        (fun σ ↦ player1StepPayoff 3 equivX1 (fun _ _ ↦ (-1 : ℝ)) σ (ν 1))
        (hW1 1 le_rfl 2 (by decide)).2 (fun b' ↦ if b' then 5 else 10) ?_ ?_ b
      · intro σ hσ b'
        rw [hpay1 σ (hσ.mono_start (Nat.zero_le 2)) b']
        obtain ⟨k, hk2, hk3, hk⟩ := isGameStoppingTime_bool_mem hσ b'
        rw [stoppedValue_of_eq hk]
        rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;> cases b' <;> simp
      · intro b'
        refine ⟨σw, hσw2, ?_⟩
        rw [hpay1 _ (hσw2.mono_start (Nat.zero_le 2)) b']
        cases b' <;>
          [rw [stoppedValue_eq_of_cast (k := 2) (by simp [σw])];
           rw [stoppedValue_eq_of_cast (k := 3) (by simp [σw])]] <;> simp
  have hW1_3 : ∀ b, W1 1 3 b = if b then 5 else 0 := by
    refine essSup_eq_of_top stepFiltration 3 3 (stepFiltration_succ 2) fairCoin_singleton_ne_zero
      (fun σ ↦ player1StepPayoff 3 equivX1 (fun _ _ ↦ (-1 : ℝ)) σ (ν 1))
      (hW1 1 le_rfl 3 le_rfl).2 (fun b' ↦ if b' then 5 else 0) ?_ ?_
    · intro σ hσ b'
      rw [hpay1 σ (hσ.mono_start (Nat.zero_le 3)) b']
      obtain ⟨k, hk3, hk3', hk⟩ := isGameStoppingTime_bool_mem hσ b'
      obtain rfl : k = 3 := le_antisymm hk3' hk3
      rw [stoppedValue_of_eq hk]
      cases b' <;> simp
    · intro b'
      have hσ3 : IsGameStoppingTime fairCoin stepFiltration 3 3
          (fun _ ↦ ((3 : ℕ) : WithTop ℕ)) :=
        isGameStoppingTime_const fairCoin _ le_rfl le_rfl
      refine ⟨fun _ ↦ ((3 : ℕ) : WithTop ℕ), hσ3, ?_⟩
      rw [hpay1 _ (hσ3.mono_start (Nat.zero_le 3)) b', stoppedValue_const_bool]
      cases b' <;> simp
  have hτ2 : τ 2 = fun b ↦ if b then (3 : WithTop ℕ) else (2 : WithTop ℕ) := by
    have hhit_t : hittingTime 3 (W1 1) equivX1 true = ((3 : ℕ) : WithTop ℕ) :=
      hittingTime_eq_coe_of (t := 3) le_rfl (by rw [hW1_3]; simp) fun s hs ↦ by
        rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
        · rw [hW1_0]; simp
        · rw [hW1_ge1 1 (by decide) true]; simp
        · rw [hW1_ge1 2 (by decide) true]; simp
    have hhit_f : hittingTime 3 (W1 1) equivX1 false = ((2 : ℕ) : WithTop ℕ) :=
      hittingTime_eq_coe_of (t := 2) (by decide) (by rw [hW1_ge1 2 (by decide) false]; simp)
        fun s hs ↦ by
          rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
          · rw [hW1_0]; simp
          · rw [hW1_ge1 1 (by decide) false]; simp
    ext b
    rw [hτs, hτT]
    cases b
    · simp only [hhit_f, hτ1, hν1]; decide
    · simp only [hhit_t, hτ1, hν1]; decide
  have hτ1_c : (∀ s : ℕ, MeasurableSet {b : Bool | τ 1 b ≤ (s : WithTop ℕ)}) :=
    fun _ ↦ measurableSet_le (hτm 1 le_rfl) measurable_const
  have hfilt : enlargedFiltration constBotFiltration (τ 1) hτ1_c = constBotFiltration :=
    enlargedFiltration_eq_of_eq_const constBotFiltration hτ1_c hτ1
  have hpay2 : ∀ (k : ℕ), k ≤ 3 → ∀ b,
      payoff2 equivX2 equivY2 (τ 1) (fun _ ↦ (k : WithTop ℕ)) b =
        if k = 0 then 10 else if k = 1 then 5 else if k = 2 then 4 else 0 := fun k hk b ↦ by
    rw [payoff2_apply, hτ1]
    dsimp only
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · rw [ite_eq_left (by decide), stoppedValue_const_bool]; simp
    · rw [ite_eq_left (by decide), stoppedValue_const_bool]; simp
    · rw [ite_eq_left (by decide), stoppedValue_const_bool]; simp
    · rw [ite_eq_right (lt_irrefl _), stoppedValue_const_bool]; simp
  have hσ0_G : IsGameStoppingTime fairCoin constBotFiltration 0 3
      (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) :=
    isGameStoppingTime_const fairCoin _ le_rfl (by decide)
  have hσ0_en : IsGameStoppingTime fairCoin
      (enlargedFiltration constBotFiltration (τ 1) hτ1_c) 0 3
      (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) := by
    rw [hfilt]; exact hσ0_G
  have hW2_0 : ∀ b, W2 1 0 b = 10 := by
    have h0 := hW2 1 le_rfl 0 (by decide) hτ1_c
    have hm0 : enlargedFiltration constBotFiltration (τ 1) hτ1_c 0 = ⊥ := by
      rw [hfilt, constBotFiltration_apply]
    refine essSup_eq_of_bot _ 0 3 hm0 (payoff2 equivX2 equivY2 (τ 1)) h0.1 h0.2 10 ?_ ?_
    · intro σ hσ
      rw [hfilt] at hσ
      obtain ⟨k, _, hk3, rfl⟩ := isGameStoppingTime_constBot_cases hσ
      rw [integral_fairCoin, hpay2 k hk3 true, hpay2 k hk3 false]
      split_ifs <;> norm_num
    · refine ⟨fun _ ↦ ((0 : ℕ) : WithTop ℕ), hσ0_en, ?_⟩
      rw [integral_fairCoin, hpay2 0 (by decide) true, hpay2 0 (by decide) false]
      norm_num
  have hν2 : ν 2 = fun _ ↦ (0 : WithTop ℕ) := by
    have hhit : ∀ b, hittingTime 3 (W2 1) equivX2 b = ((0 : ℕ) : WithTop ℕ) := fun b ↦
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
  have hV1_0 : ∀ b, V 1 0 b = (10 : EReal) :=
    condValueV_eq_of_bot constBotFiltration 0 3 (constBotFiltration_apply 0) hpos1
      hV1_spec.1 (hV1_spec.2.1 hpos1) 10
      (fun σ hσ ↦ by
        rw [hset1, cond_fairCoin_univ]
        obtain ⟨k, _, hk3, rfl⟩ := isGameStoppingTime_constBot_cases hσ
        rw [integral_fairCoin, hpay2 k hk3 true, hpay2 k hk3 false]
        split_ifs <;> norm_num)
      ⟨fun _ ↦ ((0 : ℕ) : WithTop ℕ), hσ0_G, by
        rw [hset1, cond_fairCoin_univ, integral_fairCoin, hpay2 0 (by decide) true,
          hpay2 0 (by decide) false]
        norm_num⟩
  have hθ2 : θ 2 = fun _ ↦ (0 : WithTop ℕ) := by
    have hhit : ∀ b, hittingTime 3 (V 1) (fun t ω ↦ (equivX2 t ω : EReal)) b =
        ((0 : ℕ) : WithTop ℕ) := fun b ↦
      hittingTime_eq_coe_of (t := 0) (by decide) (by rw [hV1_0]; simp; rfl)
        fun _ hs ↦ absurd hs (Nat.not_lt_zero _)
    ext b
    rw [hθs]
    simp only [hhit b]
    decide
  exact ⟨hτ2, hν2, hθ2⟩

private lemma equiv_theta_nu_of_tau_32 {W1 W2 : ℕ → ℕ → Bool → ℝ}
    {τTilde τ νTilde ν θ : ℕ → Bool → WithTop ℕ} {V : ℕ → ℕ → Bool → EReal}
    (hrec : IsGameRecursion fairCoin stepFiltration constBotFiltration 3
      equivX1 (fun _ _ ↦ (-1 : ℝ)) equivX2 equivY2 W1 W2 τTilde τ νTilde ν θ V)
    {n : ℕ} (hn : 1 ≤ n)
    (hτn : τ n = fun b ↦ if b then (3 : WithTop ℕ) else (2 : WithTop ℕ))
    (hνn_f : ν n false = 0) :
    θ (n + 1) = (fun _ ↦ (2 : WithTop ℕ)) ∧
      ν (n + 1) = (fun b ↦ if b then (2 : WithTop ℕ) else (0 : WithTop ℕ)) := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  obtain ⟨_, _, _, _, _, hV, hstep⟩ := isGameRecursion_iff.mp hrec
  obtain ⟨_, _, _, hνs, hθs⟩ := hstep n hn
  have hpay2 : ∀ (k : ℕ), k ≤ 3 →
      payoff2 equivX2 equivY2 (τ n) (fun _ ↦ (k : WithTop ℕ)) true =
        (if k = 0 then 10 else if k = 1 then 5 else if k = 2 then 4 else 0) ∧
      payoff2 equivX2 equivY2 (τ n) (fun _ ↦ (k : WithTop ℕ)) false =
        (if k = 0 then 10 else if k = 1 then 5 else 100) := fun k hk ↦ by
    rw [payoff2_apply, payoff2_apply, hτn]
    dsimp only
    simp only [↓reduceIte, Bool.false_eq_true]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · constructor
      · rw [ite_eq_left (by decide), stoppedValue_const_bool]; simp
      · rw [ite_eq_left (by decide), stoppedValue_const_bool]; simp
    · constructor
      · rw [ite_eq_left (by decide), stoppedValue_const_bool]; simp
      · rw [ite_eq_left (by decide), stoppedValue_const_bool]; simp
    · constructor
      · rw [ite_eq_left (by decide), stoppedValue_const_bool]; simp
      · rw [ite_eq_right (by decide), stoppedValue_eq_of_cast (k := 2) (by simp)]; simp
    · constructor
      · rw [ite_eq_right (by decide), stoppedValue_eq_of_cast (k := 3) (by simp)]; simp
      · rw [ite_eq_right (by decide), stoppedValue_eq_of_cast (k := 2) (by simp)]; simp
  have hset0 : {b : Bool | ((0 : ℕ) : WithTop ℕ) < τ n b} = Set.univ := by
    ext b; rw [hτn]; cases b <;> simp
  have hpos0 : 0 < fairCoin {b : Bool | ((0 : ℕ) : WithTop ℕ) < τ n b} := by
    rw [hset0, measure_univ]; norm_num
  have hσ2_0 : IsGameStoppingTime fairCoin constBotFiltration 0 3
      (fun _ ↦ ((2 : ℕ) : WithTop ℕ)) :=
    isGameStoppingTime_const fairCoin _ (Nat.zero_le 2) (by decide)
  have hV_0 : ∀ b, V n 0 b = (52 : EReal) :=
    condValueV_eq_of_bot constBotFiltration 0 3 (constBotFiltration_apply 0) hpos0
      (hV n hn 0 (by decide)).1 ((hV n hn 0 (by decide)).2.1 hpos0) 52
      (fun σ hσ ↦ by
        rw [hset0, cond_fairCoin_univ, integral_fairCoin]
        obtain ⟨k, _, hk3, rfl⟩ := isGameStoppingTime_constBot_cases hσ
        obtain ⟨ht, hf⟩ := hpay2 k hk3
        rw [ht, hf]
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> norm_num)
      ⟨fun _ ↦ ((2 : ℕ) : WithTop ℕ), hσ2_0, by
        rw [hset0, cond_fairCoin_univ, integral_fairCoin, (hpay2 2 (by decide)).1,
          (hpay2 2 (by decide)).2]
        norm_num⟩
  have hset1 : {b : Bool | ((1 : ℕ) : WithTop ℕ) < τ n b} = Set.univ := by
    ext b; rw [hτn]; cases b <;> simp
  have hpos1 : 0 < fairCoin {b : Bool | ((1 : ℕ) : WithTop ℕ) < τ n b} := by
    rw [hset1, measure_univ]; norm_num
  have hσ2_1 : IsGameStoppingTime fairCoin constBotFiltration 1 3
      (fun _ ↦ ((2 : ℕ) : WithTop ℕ)) :=
    isGameStoppingTime_const fairCoin _ (by decide) (by decide)
  have hV_1 : ∀ b, V n 1 b = (52 : EReal) :=
    condValueV_eq_of_bot constBotFiltration 1 3 (constBotFiltration_apply 1) hpos1
      (hV n hn 1 (by decide)).1 ((hV n hn 1 (by decide)).2.1 hpos1) 52
      (fun σ hσ ↦ by
        rw [hset1, cond_fairCoin_univ, integral_fairCoin]
        obtain ⟨k, _, hk3, rfl⟩ := isGameStoppingTime_constBot_cases hσ
        obtain ⟨ht, hf⟩ := hpay2 k hk3
        rw [ht, hf]
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> norm_num)
      ⟨fun _ ↦ ((2 : ℕ) : WithTop ℕ), hσ2_1, by
        rw [hset1, cond_fairCoin_univ, integral_fairCoin, (hpay2 2 (by decide)).1,
          (hpay2 2 (by decide)).2]
        norm_num⟩
  have hset2 : {b : Bool | ((2 : ℕ) : WithTop ℕ) < τ n b} = {true} := by
    ext b; rw [hτn]; cases b <;> dsimp only <;>
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] <;> decide
  have hpos2 : 0 < fairCoin {b : Bool | ((2 : ℕ) : WithTop ℕ) < τ n b} := by
    rw [hset2, fairCoin_true]; norm_num
  have hσ2_2 : IsGameStoppingTime fairCoin constBotFiltration 2 3
      (fun _ ↦ ((2 : ℕ) : WithTop ℕ)) :=
    isGameStoppingTime_const fairCoin _ le_rfl (by decide)
  have hV_2 : ∀ b, V n 2 b = (4 : EReal) :=
    condValueV_eq_of_bot constBotFiltration 2 3 (constBotFiltration_apply 2) hpos2
      (hV n hn 2 (by decide)).1 ((hV n hn 2 (by decide)).2.1 hpos2) 4
      (fun σ hσ ↦ by
        rw [hset2, cond_fairCoin_true, integral_dirac' _ _ StronglyMeasurable.of_discrete]
        obtain ⟨k, hk2, hk3, rfl⟩ := isGameStoppingTime_constBot_cases hσ
        rw [(hpay2 k hk3).1]
        rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;> norm_num)
      ⟨fun _ ↦ ((2 : ℕ) : WithTop ℕ), hσ2_2, by
        rw [hset2, cond_fairCoin_true, integral_dirac' _ _ StronglyMeasurable.of_discrete,
          (hpay2 2 (by decide)).1]
        norm_num⟩
  have hθ_next : θ (n + 1) = fun _ ↦ (2 : WithTop ℕ) := by
    have hhit : ∀ b, hittingTime 3 (V n) (fun t ω ↦ (equivX2 t ω : EReal)) b =
        ((2 : ℕ) : WithTop ℕ) := fun b ↦
      hittingTime_eq_coe_of (t := 2) (by decide) (by rw [hV_2]; simp; rfl) fun s hs ↦ by
        rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
        · rw [hV_0 b]; simp only [equivX2_apply, ne_eq]
          exact mt EReal.coe_eq_coe_iff.mp (by norm_num)
        · rw [hV_1 b]; simp only [equivX2_apply, ne_eq]
          exact mt EReal.coe_eq_coe_iff.mp (by norm_num)
    ext b
    rw [hθs]
    simp only [hhit b]
    decide
  have htilde : ∀ b, νTilde (n + 1) b = min (θ (n + 1) b) (τ n b) :=
    ae_iff_forall_bool.mp (tilde_nu_ae_eq_theta_min_tau_of_spec
      (isClassD_constBotFiltration (fun _ _ ↦ by simp))
      (isClassD_constBotFiltration (fun _ _ ↦ by simp)) hrec hn)
  have hν_next : ν (n + 1) = fun b ↦ if b then (2 : WithTop ℕ) else (0 : WithTop ℕ) := by
    ext b
    rw [hνs]
    simp only [htilde b, hθ_next, hτn]
    cases b
    · rw [ite_eq_right (by decide), hνn_f]
      rfl
    · rw [ite_eq_left (by decide)]
      decide
  exact ⟨hθ_next, hν_next⟩

private lemma equiv_tau_of_nu_20 {W1 W2 : ℕ → ℕ → Bool → ℝ}
    {τTilde τ νTilde ν θ : ℕ → Bool → WithTop ℕ} {V : ℕ → ℕ → Bool → EReal}
    (hrec : IsGameRecursion fairCoin stepFiltration constBotFiltration 3
      equivX1 (fun _ _ ↦ (-1 : ℝ)) equivX2 equivY2 W1 W2 τTilde τ νTilde ν θ V)
    {n : ℕ} (hn : 1 ≤ n)
    (hνn : ν n = fun b ↦ if b then (2 : WithTop ℕ) else (0 : WithTop ℕ))
    (hτn_f : τ n false = 2) :
    τ (n + 1) = fun b ↦ if b then ((1 : ℕ) : WithTop ℕ) else (2 : WithTop ℕ) := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  obtain ⟨_, _, _, hW1, _, _, hstep⟩ := isGameRecursion_iff.mp hrec
  obtain ⟨hτT, hτs, _, _, _⟩ := hstep n hn
  have hpay_f : ∀ σ, player1StepPayoff 3 equivX1 (fun _ _ ↦ (-1 : ℝ)) σ (ν n) false = -1 :=
    fun σ ↦ by
      rw [player1StepPayoff_apply, hνn]
      dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right (not_lt.mpr (by simp)), ite_eq_right (by decide), ite_eq_left (by decide),
        stoppedValue_eq_of_cast (k := 0) (by simp)]
  have hpay_t : ∀ σ, IsGameStoppingTime fairCoin stepFiltration 0 3 σ →
      player1StepPayoff 3 equivX1 (fun _ _ ↦ (-1 : ℝ)) σ (ν n) true ≤ 2 ∧
      (σ true = ((1 : ℕ) : WithTop ℕ) →
        player1StepPayoff 3 equivX1 (fun _ _ ↦ (-1 : ℝ)) σ (ν n) true = 2) := fun σ hσ ↦ by
    obtain ⟨k, _, hk3, hk⟩ := isGameStoppingTime_bool_mem hσ true
    have hbranch : ∀ k0 : ℕ, k0 ≤ 3 → σ true = (k0 : WithTop ℕ) →
        player1StepPayoff 3 equivX1 (fun _ _ ↦ (-1 : ℝ)) σ (ν n) true =
          if k0 = 0 then 0 else if k0 = 1 then 2 else -1 := fun k0 hk0 hsk0 ↦ by
      rw [player1StepPayoff_apply, hνn, hsk0]
      dsimp only
      simp only [↓reduceIte]
      rcases (by omega : k0 = 0 ∨ k0 = 1 ∨ k0 = 2 ∨ k0 = 3) with rfl | rfl | rfl | rfl
      · rw [ite_eq_left (by decide), stoppedValue_eq_of_cast (k := 0) hsk0]; simp
      · rw [ite_eq_left (by decide), stoppedValue_eq_of_cast (k := 1) hsk0]; simp
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
          stoppedValue_eq_of_cast (k := 2) (by simp)]; simp
      · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
          stoppedValue_eq_of_cast (k := 2) (by simp)]; simp
    refine ⟨?_, fun h1 ↦ ?_⟩
    · rw [hbranch k hk3 (by simpa using hk)]
      split_ifs <;> norm_num
    · rw [hbranch 1 (by decide) h1]
      simp
  have hσ1 : IsGameStoppingTime fairCoin stepFiltration 1 3
      (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) :=
    isGameStoppingTime_const fairCoin _ le_rfl (by decide)
  have hW1_0 : ∀ b, W1 n 0 b = (1 / 2 : ℝ) := by
    refine essSup_eq_of_bot stepFiltration 0 3 stepFiltration_zero
      (fun σ ↦ player1StepPayoff 3 equivX1 (fun _ _ ↦ (-1 : ℝ)) σ (ν n))
      (hW1 n hn 0 (by decide)).1 (hW1 n hn 0 (by decide)).2 (1 / 2) ?_ ?_
    · intro σ hσ
      rw [integral_fairCoin, hpay_f σ]
      linarith [(hpay_t σ hσ).1]
    · refine ⟨fun _ ↦ ((1 : ℕ) : WithTop ℕ), hσ1.mono_start (Nat.zero_le 1), ?_⟩
      rw [integral_fairCoin, hpay_f _, (hpay_t _ (hσ1.mono_start (Nat.zero_le 1))).2 rfl]
      norm_num
  have hW1_1_t : W1 n 1 true = 2 := by
    refine essSup_eq_of_top stepFiltration 1 3 (stepFiltration_succ 0) fairCoin_singleton_ne_zero
      (fun σ ↦ player1StepPayoff 3 equivX1 (fun _ _ ↦ (-1 : ℝ)) σ (ν n))
      (hW1 n hn 1 (by decide)).2 (fun b' ↦ if b' then 2 else -1) ?_ ?_ true
    · intro σ hσ b'
      cases b'
      · simp only [Bool.false_eq_true, ↓reduceIte, hpay_f σ, le_rfl]
      · simp only [↓reduceIte]
        exact (hpay_t σ (hσ.mono_start (Nat.zero_le 1))).1
    · intro b'
      refine ⟨fun _ ↦ ((1 : ℕ) : WithTop ℕ), hσ1, ?_⟩
      cases b'
      · simp only [Bool.false_eq_true, ↓reduceIte, hpay_f _, le_rfl]
      · simp only [↓reduceIte, (hpay_t _ (hσ1.mono_start (Nat.zero_le 1))).2 rfl, le_rfl]
  have hhit_t : hittingTime 3 (W1 n) equivX1 true = ((1 : ℕ) : WithTop ℕ) :=
    hittingTime_eq_coe_of (t := 1) (by decide) (by rw [hW1_1_t]; simp) fun s hs ↦ by
      obtain rfl : s = 0 := by omega
      rw [hW1_0 true]; simp
  ext b
  rw [hτs, hτT]
  cases b
  · simp only [hνn, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right (not_lt.mpr (by simp)), hτn_f]
  · simp only [hhit_t, hνn, ↓reduceIte]
    rw [ite_eq_left (by decide)]
    decide

private lemma equiv_nu_of_tau_12 {W1 W2 : ℕ → ℕ → Bool → ℝ}
    {τTilde τ νTilde ν θ : ℕ → Bool → WithTop ℕ} {V : ℕ → ℕ → Bool → EReal}
    (hrec : IsGameRecursion fairCoin stepFiltration constBotFiltration 3
      equivX1 (fun _ _ ↦ (-1 : ℝ)) equivX2 equivY2 W1 W2 τTilde τ νTilde ν θ V)
    {n : ℕ} (hn : 1 ≤ n)
    (hτn : τ n = fun b ↦ if b then ((1 : ℕ) : WithTop ℕ) else (2 : WithTop ℕ)) :
    ν (n + 1) = ν n := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  obtain ⟨_, _, _, _, _, hV, hstep⟩ := isGameRecursion_iff.mp hrec
  obtain ⟨_, _, _, hνs, hθs⟩ := hstep n hn
  have hpay2 : ∀ (k : ℕ), k ≤ 3 →
      payoff2 equivX2 equivY2 (τ n) (fun _ ↦ (k : WithTop ℕ)) true =
        (if k = 0 then 10 else 0) ∧
      payoff2 equivX2 equivY2 (τ n) (fun _ ↦ (k : WithTop ℕ)) false =
        (if k = 0 then 10 else if k = 1 then 5 else 100) := fun k hk ↦ by
    rw [payoff2_apply, payoff2_apply, hτn]
    dsimp only
    simp only [↓reduceIte, Bool.false_eq_true]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · constructor
      · rw [ite_eq_left (by decide), stoppedValue_const_bool]; simp
      · rw [ite_eq_left (by decide), stoppedValue_const_bool]; simp
    · constructor
      · rw [ite_eq_right (lt_irrefl _), stoppedValue_eq_of_cast (k := 1) (by simp)]; simp
      · rw [ite_eq_left (by decide), stoppedValue_const_bool]; simp
    · constructor
      · rw [ite_eq_right (by decide), stoppedValue_eq_of_cast (k := 1) (by simp)]; simp
      · rw [ite_eq_right (by decide), stoppedValue_eq_of_cast (k := 2) (by simp)]; simp
    · constructor
      · rw [ite_eq_right (by decide), stoppedValue_eq_of_cast (k := 1) (by simp)]; simp
      · rw [ite_eq_right (by decide), stoppedValue_eq_of_cast (k := 2) (by simp)]; simp
  have hset0 : {b : Bool | ((0 : ℕ) : WithTop ℕ) < τ n b} = Set.univ := by
    ext b; rw [hτn]; cases b <;> simp
  have hpos0 : 0 < fairCoin {b : Bool | ((0 : ℕ) : WithTop ℕ) < τ n b} := by
    rw [hset0, measure_univ]; norm_num
  have hσ2_0 : IsGameStoppingTime fairCoin constBotFiltration 0 3
      (fun _ ↦ ((2 : ℕ) : WithTop ℕ)) :=
    isGameStoppingTime_const fairCoin _ (Nat.zero_le 2) (by decide)
  have hV_0 : ∀ b, V n 0 b = (50 : EReal) :=
    condValueV_eq_of_bot constBotFiltration 0 3 (constBotFiltration_apply 0) hpos0
      (hV n hn 0 (by decide)).1 ((hV n hn 0 (by decide)).2.1 hpos0) 50
      (fun σ hσ ↦ by
        rw [hset0, cond_fairCoin_univ, integral_fairCoin]
        obtain ⟨k, _, hk3, rfl⟩ := isGameStoppingTime_constBot_cases hσ
        obtain ⟨ht, hf⟩ := hpay2 k hk3
        rw [ht, hf]
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> norm_num)
      ⟨fun _ ↦ ((2 : ℕ) : WithTop ℕ), hσ2_0, by
        rw [hset0, cond_fairCoin_univ, integral_fairCoin, (hpay2 2 (by decide)).1,
          (hpay2 2 (by decide)).2]
        norm_num⟩
  have hset1 : {b : Bool | ((1 : ℕ) : WithTop ℕ) < τ n b} = {false} := by
    ext b; rw [hτn]; cases b <;> simp
  have hpos1 : 0 < fairCoin {b : Bool | ((1 : ℕ) : WithTop ℕ) < τ n b} := by
    rw [hset1, fairCoin_false]; norm_num
  have hσ2_1 : IsGameStoppingTime fairCoin constBotFiltration 1 3
      (fun _ ↦ ((2 : ℕ) : WithTop ℕ)) :=
    isGameStoppingTime_const fairCoin _ (by decide) (by decide)
  have hV_1 : ∀ b, V n 1 b = (100 : EReal) :=
    condValueV_eq_of_bot constBotFiltration 1 3 (constBotFiltration_apply 1) hpos1
      (hV n hn 1 (by decide)).1 ((hV n hn 1 (by decide)).2.1 hpos1) 100
      (fun σ hσ ↦ by
        rw [hset1, cond_fairCoin_false, integral_dirac' _ _ StronglyMeasurable.of_discrete]
        obtain ⟨k, hk1, hk3, rfl⟩ := isGameStoppingTime_constBot_cases hσ
        rw [(hpay2 k hk3).2]
        rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;> norm_num)
      ⟨fun _ ↦ ((2 : ℕ) : WithTop ℕ), hσ2_1, by
        rw [hset1, cond_fairCoin_false, integral_dirac' _ _ StronglyMeasurable.of_discrete,
          (hpay2 2 (by decide)).2]
        norm_num⟩
  have hz2 : fairCoin {b : Bool | ((2 : ℕ) : WithTop ℕ) < τ n b} = 0 := by
    have hemp : {b : Bool | ((2 : ℕ) : WithTop ℕ) < τ n b} = ∅ := by
      ext b; rw [hτn]; cases b <;> dsimp only <;>
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false] <;> decide
    rw [hemp, measure_empty]
  have hz3 : fairCoin {b : Bool | ((3 : ℕ) : WithTop ℕ) < τ n b} = 0 := by
    have hemp : {b : Bool | ((3 : ℕ) : WithTop ℕ) < τ n b} = ∅ := by
      ext b; rw [hτn]; cases b <;> dsimp only <;>
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false] <;> decide
    rw [hemp, measure_empty]
  have hV_2 : V n 2 = fun _ ↦ ⊤ := (hV n hn 2 (by decide)).2.2 hz2
  have hV_3 : V n 3 = fun _ ↦ ⊤ := (hV n hn 3 le_rfl).2.2 hz3
  have hθ_next : θ (n + 1) = fun _ ↦ (3 : WithTop ℕ) := by
    have hhit : ∀ b, hittingTime 3 (V n) (fun t ω ↦ (equivX2 t ω : EReal)) b = ⊤ := fun b ↦
      hittingTime_eq_top_iff.mpr fun t ht ↦ by
        rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
        · rw [hV_0 b]; simp only [equivX2_apply, ne_eq]
          exact mt EReal.coe_eq_coe_iff.mp (by norm_num)
        · rw [hV_1 b]; simp only [equivX2_apply, ne_eq]
          exact mt EReal.coe_eq_coe_iff.mp (by norm_num)
        · rw [hV_2]; simp
        · rw [hV_3]; simp
    ext b
    rw [hθs]
    simp only [hhit b]
    decide
  have htilde : ∀ b, νTilde (n + 1) b = min (θ (n + 1) b) (τ n b) :=
    ae_iff_forall_bool.mp (tilde_nu_ae_eq_theta_min_tau_of_spec
      (isClassD_constBotFiltration (fun _ _ ↦ by simp))
      (isClassD_constBotFiltration (fun _ _ ↦ by simp)) hrec hn)
  ext b
  rw [hνs]
  simp only [htilde b, hθ_next, hτn]
  cases b
  · rw [ite_eq_right (by decide)]
  · rw [ite_eq_right (by decide)]

private lemma equiv_recursion_all {W1 W2 : ℕ → ℕ → Bool → ℝ}
    {τTilde τ νTilde ν θ : ℕ → Bool → WithTop ℕ} {V : ℕ → ℕ → Bool → EReal}
    (hrec : IsGameRecursion fairCoin stepFiltration constBotFiltration 3
      equivX1 (fun _ _ ↦ (-1 : ℝ)) equivX2 equivY2 W1 W2 τTilde τ νTilde ν θ V) :
    θ 2 = (fun _ ↦ (0 : WithTop ℕ)) ∧
      ∀ n ≥ 4,
        τ n = (fun b ↦ if b then ((1 : ℕ) : WithTop ℕ) else (2 : WithTop ℕ)) ∧
        ν n = (fun b ↦ if b then (2 : WithTop ℕ) else (0 : WithTop ℕ)) := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  obtain ⟨hτ2, hν2, hθ2⟩ := equiv_step1 hrec
  have hτ3 : τ 3 = fun b ↦ if b then (3 : WithTop ℕ) else (2 : WithTop ℕ) := by
    rw [tau_succ_eq_of_nu_zero (by decide) hrec (by decide) hν2 (-1) (fun _ ↦ rfl)
      (fun t _ b ↦ by
        rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t ≥ 4) with
          rfl | rfl | rfl | rfl | ht4
        · simp
        · cases b <;> simp; norm_num
        · cases b <;> simp; norm_num
        · cases b <;> simp; norm_num
        · simp [equivX1_apply, show t ≠ 1 by omega, show t ≠ 2 by omega, show t ≠ 3 by omega])
      (fun t _ ↦ by
        cases t with
        | zero => exact Or.inl stepFiltration_zero
        | succ t => exact Or.inr (stepFiltration_succ t))]
    exact hτ2
  obtain ⟨_, hν3⟩ := equiv_theta_nu_of_tau_32 hrec (by decide) hτ2 (congrFun hν2 false)
  have hτ4 : τ 4 = fun b ↦ if b then ((1 : ℕ) : WithTop ℕ) else (2 : WithTop ℕ) :=
    equiv_tau_of_nu_20 hrec (by decide) hν3 (by rw [hτ3]; simp)
  obtain ⟨_, hν4⟩ := equiv_theta_nu_of_tau_32 hrec (by decide) hτ3 (by rw [hν3]; simp)
  refine ⟨hθ2, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => exact ⟨hτ4, hν4⟩
  | succ m ih =>
    obtain ⟨ihτ, ihν⟩ := ih (Nat.le_add_left 4 m)
    have hm4 : 1 ≤ m + 4 := by omega
    have hτ_next : τ (m + 1 + 4) =
        fun b ↦ if b then ((1 : ℕ) : WithTop ℕ) else (2 : WithTop ℕ) := by
      rw [show m + 1 + 4 = (m + 4) + 1 by omega]
      exact equiv_tau_of_nu_20 hrec hm4 ihν (by rw [ihτ]; simp)
    have hν_next : ν (m + 1 + 4) =
        fun b ↦ if b then (2 : WithTop ℕ) else (0 : WithTop ℕ) := by
      rw [show m + 1 + 4 = (m + 4) + 1 by omega, equiv_nu_of_tau_12 hrec hm4 ihτ, ihν]
    exact ⟨hτ_next, hν_next⟩

/-- Refutation of `\eqref{eq: nu*}` (`main.tex:218`) and Corollary `\ref{cor: equivalence}`
(`main.tex:221-225`) on `T = 3` under strict `Y1 < X1` and `𝒢 1 < ℱ 1`: `τ^*, ν^*, θ^*` exist
everywhere, yet `ν^*` differs from the infimum formula in `\eqref{eq: nu*}` and `θ^* < τ^*`
holds at `true` where `ν^* < τ^*` fails. -/
theorem disproof_cor_equivalence :
    IsProbabilityMeasure fairCoin ∧ constBotFiltration ≤ stepFiltration ∧
    constBotFiltration 1 < stepFiltration 1 ∧
    IsClassD fairCoin stepFiltration 3 equivX1 ∧
    IsClassD fairCoin stepFiltration 3 (fun _ _ ↦ (-1 : ℝ)) ∧
    IsClassD fairCoin constBotFiltration 3 equivX2 ∧
    IsClassD fairCoin constBotFiltration 3 equivY2 ∧
    (∀ t ≤ 3, ∀ b, (-1 : ℝ) < equivX1 t b) ∧
    ∀ W1 W2 τTilde τ νTilde ν θ V,
      IsGameRecursion fairCoin stepFiltration constBotFiltration 3
        equivX1 (fun _ _ ↦ (-1 : ℝ)) equivX2 equivY2 W1 W2 τTilde τ νTilde ν θ V →
      ∀ τStar νStar : Bool → WithTop ℕ,
        (∀ b, Tendsto (fun n ↦ τ n b) atTop (𝓝 (τStar b))) →
        (∀ b, Tendsto (fun n ↦ ν n b) atTop (𝓝 (νStar b))) →
        let θStar : Bool → WithTop ℕ := fun b ↦ ⨅ n : ℕ, θ (n + 2) b
        let nuStarFormula : Bool → WithTop ℕ := fun b ↦
          min (⨅ n : ℕ, if θ (n + 2) b < τ (n + 1) b then θ (n + 2) b else ⊤) (3 : WithTop ℕ)
        τStar = (fun b ↦ if b then ((1 : ℕ) : WithTop ℕ) else (2 : WithTop ℕ)) ∧
        νStar = (fun b ↦ if b then (2 : WithTop ℕ) else (0 : WithTop ℕ)) ∧
        θStar = (fun _ ↦ (0 : WithTop ℕ)) ∧
        nuStarFormula = (fun _ ↦ (0 : WithTop ℕ)) ∧
        ¬ (∀ᵐ b ∂fairCoin, νStar b = nuStarFormula b) ∧
        ¬ (∀ᵐ b ∂fairCoin, νStar b < τStar b ↔ θStar b < τStar b) := by
  refine ⟨isProbabilityMeasure_fairCoin, constBotFiltration_le_stepFiltration,
    by simpa using bot_lt_top_bool, isClassD_stepFiltration (fun _ ↦ by simp),
    isClassD_stepFiltration (fun _ ↦ rfl), isClassD_constBotFiltration (fun _ _ ↦ by simp),
    isClassD_constBotFiltration (fun _ _ ↦ by simp), ?_,
    fun W1 W2 τTilde τ νTilde ν θ V hrec τStar νStar hτlim hνlim ↦ ?_⟩
  · intro t _ b
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t ≥ 4) with
      rfl | rfl | rfl | rfl | ht4
    · simp
    · cases b <;> simp; norm_num
    · cases b <;> simp; norm_num
    · cases b <;> simp; norm_num
    · simp [equivX1_apply, show t ≠ 1 by omega, show t ≠ 2 by omega, show t ≠ 3 by omega]
  · obtain ⟨hθ2, hall⟩ := equiv_recursion_all hrec
    obtain ⟨hτ1, _, _, _, _, _, _⟩ := isGameRecursion_iff.mp hrec
    have hτStar : τStar = fun b ↦ if b then ((1 : ℕ) : WithTop ℕ) else (2 : WithTop ℕ) :=
      funext fun b ↦ eq_of_eventually_eq_tendsto (fun n hn ↦ congrFun (hall n hn).1 b) (hτlim b)
    have hνStar : νStar = fun b ↦ if b then (2 : WithTop ℕ) else (0 : WithTop ℕ) :=
      funext fun b ↦ eq_of_eventually_eq_tendsto (fun n hn ↦ congrFun (hall n hn).2 b) (hνlim b)
    have hθStar : (fun b ↦ ⨅ n : ℕ, θ (n + 2) b) = fun _ ↦ (0 : WithTop ℕ) := funext fun b ↦
      le_antisymm ((iInf_le (fun n ↦ θ (n + 2) b) 0).trans (by rw [hθ2])) bot_le
    have hformula : (fun b ↦ min (⨅ n : ℕ,
        if θ (n + 2) b < τ (n + 1) b then θ (n + 2) b else ⊤) (3 : WithTop ℕ)) =
        fun _ ↦ (0 : WithTop ℕ) := funext fun b ↦ by
      have h0 : (⨅ n : ℕ, if θ (n + 2) b < τ (n + 1) b then θ (n + 2) b else ⊤) ≤ 0 := by
        refine (iInf_le _ 0).trans ?_
        rw [hθ2, hτ1]
        dsimp only
        rw [ite_eq_left (by decide)]
      exact le_antisymm ((min_le_left _ _).trans h0) bot_le
    refine ⟨hτStar, hνStar, hθStar, hformula, ?_, ?_⟩
    · intro hae
      have ht := (ae_iff_forall_bool.mp hae) true
      rw [hνStar, hformula] at ht
      simp at ht
    · intro hae
      have ht := (ae_iff_forall_bool.mp hae) true
      rw [hνStar, hτStar, hθStar] at ht
      simp at ht

/-- Canonical specialization of `disproof_cor_equivalence` to `tauSeq`, `nuSeq`, `thetaSeq`, and
`thetaStar`. -/
theorem disproof_cor_equivalence_canonical :
    let τ := tauSeq fairCoin stepFiltration constBotFiltration 3
      equivX1 (fun _ _ ↦ (-1 : ℝ)) equivX2 equivY2
    let ν := nuSeq fairCoin stepFiltration constBotFiltration 3
      equivX1 (fun _ _ ↦ (-1 : ℝ)) equivX2 equivY2
    let θ := thetaSeq fairCoin stepFiltration constBotFiltration 3
      equivX1 (fun _ _ ↦ (-1 : ℝ)) equivX2 equivY2
    let τStar : Bool → WithTop ℕ := fun b ↦ if b then ((1 : ℕ) : WithTop ℕ) else (2 : WithTop ℕ)
    let νStar : Bool → WithTop ℕ := fun b ↦ if b then (2 : WithTop ℕ) else (0 : WithTop ℕ)
    let θStar := thetaStar fairCoin stepFiltration constBotFiltration 3
      equivX1 (fun _ _ ↦ (-1 : ℝ)) equivX2 equivY2
    (∀ b, Tendsto (fun n ↦ τ n b) atTop (𝓝 (τStar b))) ∧
    (∀ b, Tendsto (fun n ↦ ν n b) atTop (𝓝 (νStar b))) ∧
    θStar = (fun _ ↦ (0 : WithTop ℕ)) ∧
    ¬ (∀ᵐ b ∂fairCoin, νStar b =
      min (⨅ n : ℕ, if θ (n + 2) b < τ (n + 1) b then θ (n + 2) b else ⊤) (3 : WithTop ℕ)) ∧
    ¬ (∀ᵐ b ∂fairCoin, νStar b < τStar b ↔ θStar b < τStar b) := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  have h := disproof_cor_equivalence
  have hrec := isGameRecursion_canonical h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
  obtain ⟨_, hall⟩ := equiv_recursion_all hrec
  have hτt : ∀ b, Tendsto (fun n ↦ tauSeq fairCoin stepFiltration constBotFiltration 3
      equivX1 (fun _ _ ↦ (-1 : ℝ)) equivX2 equivY2 n b) atTop
      (𝓝 (if b then ((1 : ℕ) : WithTop ℕ) else (2 : WithTop ℕ))) := fun b ↦
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨4, fun n hn ↦ (congrFun (hall n hn).1 b).symm⟩)
  have hνt : ∀ b, Tendsto (fun n ↦ nuSeq fairCoin stepFiltration constBotFiltration 3
      equivX1 (fun _ _ ↦ (-1 : ℝ)) equivX2 equivY2 n b) atTop
      (𝓝 (if b then (2 : WithTop ℕ) else (0 : WithTop ℕ))) := fun b ↦
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨4, fun n hn ↦ (congrFun (hall n hn).2 b).symm⟩)
  obtain ⟨_, _, hθStar, _, hne, hniff⟩ :=
    h.2.2.2.2.2.2.2.2 _ _ _ _ _ _ _ _ hrec _ _ hτt hνt
  rw [thetaStar_def]
  exact ⟨hτt, hνt, hθStar, hne, hniff⟩

end EquivalenceDisproof

section EquilibriumDisproof

/-- Refutation of Theorem `\ref{thm: equilibrium}` (`main.tex:228-230`): `(τ^*, θ^*)` is NOT a
pure-strategy Nash equilibrium under `\eqref{eq: sufficient condition}` (`Y1 ≤ X1`), failing both
on a `T = 1` game with strict `Y1 < X1, Y2 < X2, 𝒢 1 < ℱ 1`, and on a `T = 2` game with strict
`Y1 < X1, 𝒢 1 < ℱ 1` where both players possess strictly profitable deviations. -/
theorem disproof_thm_equilibrium :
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
        ∀ τStar : Bool → WithTop ℕ,
          (∀ b, Tendsto (fun n ↦ τ n b) atTop (𝓝 (τStar b))) →
          let θStar : Bool → WithTop ℕ := fun b ↦ ⨅ n : ℕ, θ (n + 2) b
          τStar = (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) ∧
          θStar = (fun _ ↦ (0 : WithTop ℕ)) ∧
          ¬ IsNashEquilibrium fairCoin stepFiltration constBotFiltration 1
              strict1X1 strict1Y1 strict1X2 strict1Y2 τStar θStar) ∧
    (IsProbabilityMeasure fairCoin ∧ constBotFiltration ≤ stepFiltration ∧
      constBotFiltration 1 < stepFiltration 1 ∧
      IsClassD fairCoin stepFiltration 2 stepOpt2X1 ∧
      IsClassD fairCoin stepFiltration 2 (fun _ _ ↦ (-1 : ℝ)) ∧
      IsClassD fairCoin constBotFiltration 2 hamadeneX2 ∧
      IsClassD fairCoin constBotFiltration 2 hamadeneY2 ∧
      (∀ t ≤ 2, ∀ b, (-1 : ℝ) < stepOpt2X1 t b) ∧
      ∀ W1 W2 τTilde τ νTilde ν θ V,
        IsGameRecursion fairCoin stepFiltration constBotFiltration 2
          stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) hamadeneX2 hamadeneY2 W1 W2 τTilde τ νTilde ν θ V →
        ∀ τStar : Bool → WithTop ℕ,
          (∀ b, Tendsto (fun n ↦ τ n b) atTop (𝓝 (τStar b))) →
          let θStar : Bool → WithTop ℕ := fun b ↦ ⨅ n : ℕ, θ (n + 2) b
          τStar = (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) ∧
          θStar = (fun _ ↦ (0 : WithTop ℕ)) ∧
          ¬ IsNashEquilibrium fairCoin stepFiltration constBotFiltration 2
              stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) hamadeneX2 hamadeneY2 τStar θStar ∧
          (∃ τ' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin stepFiltration 0 2 τ' ∧
            expectedUtility1 fairCoin stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) τStar θStar <
              expectedUtility1 fairCoin stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) τ' θStar) ∧
          (∃ ν' : Bool → WithTop ℕ, IsGameStoppingTime fairCoin constBotFiltration 0 2 ν' ∧
            expectedUtility2 fairCoin hamadeneX2 hamadeneY2 τStar θStar <
              expectedUtility2 fairCoin hamadeneX2 hamadeneY2 τStar ν')) := by
  have hs := disproof_prop_hamadene_strict
  have hh := disproof_prop_hamadene
  refine ⟨⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1,
    fun W1 W2 τTilde τ νTilde ν θ V hrec τStar hτlim ↦ ?_⟩,
    ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1,
    hh.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.1,
    fun W1 W2 τTilde τ νTilde ν θ V hrec τStar hτlim ↦ ?_⟩⟩
  · have hall := strict1_recursion_all hrec
    have hτStar : τStar = fun _ ↦ ((1 : ℕ) : WithTop ℕ) := funext fun b ↦
      eq_of_eventually_eq_tendsto (fun n hn ↦ congrFun (hall n hn).1 b) (hτlim b)
    have hθ2 := (hall 2 le_rfl).2.2
    have hθStar : (fun b ↦ ⨅ n : ℕ, θ (n + 2) b) = fun _ ↦ (0 : WithTop ℕ) := funext fun b ↦
      le_antisymm ((iInf_le (fun n ↦ θ (n + 2) b) 0).trans (by rw [hθ2])) bot_le
    have hνlim : ∀ b, Tendsto (fun n ↦ ν n b) atTop (𝓝 (0 : WithTop ℕ)) := fun b ↦
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦
        (congrFun (hall n hn).2.1 b).symm⟩)
    obtain ⟨_, _, ⟨τ', hτ', hlt⟩, _⟩ := hs.2.2.2.2.2.2.2.2.2 _ _ _ _ _ _ _ _ hrec
      τStar (fun _ ↦ 0) hτlim hνlim
    refine ⟨hτStar, hθStar, fun hnash ↦ ?_⟩
    have hle := (isNashEquilibrium_iff.mp hnash).2.2.1 τ' hτ'
    rw [hθStar] at hle
    exact absurd hle (not_le_of_gt hlt)
  · obtain ⟨hθ2, hall⟩ := hamadene_recursion_all hrec
    have hτStar : τStar = fun _ ↦ ((1 : ℕ) : WithTop ℕ) := funext fun b ↦
      eq_of_eventually_eq_tendsto (fun n hn ↦ congrFun (hall n hn).1 b) (hτlim b)
    have hθStar : (fun b ↦ ⨅ n : ℕ, θ (n + 2) b) = fun _ ↦ (0 : WithTop ℕ) := funext fun b ↦
      le_antisymm ((iInf_le (fun n ↦ θ (n + 2) b) 0).trans (by rw [hθ2])) bot_le
    have hνlim : ∀ b, Tendsto (fun n ↦ ν n b) atTop (𝓝 (0 : WithTop ℕ)) := fun b ↦
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦
        (congrFun (hall n hn).2 b).symm⟩)
    obtain ⟨_, _, ⟨⟨τ', hτ', hlt1⟩, _⟩, ⟨⟨ν', hν', hlt2⟩, _⟩⟩ :=
      hh.2.2.2.2.2.2.2.2 _ _ _ _ _ _ _ _ hrec τStar (fun _ ↦ 0) hτlim hνlim
    refine ⟨hτStar, hθStar, fun hnash ↦ ?_, ⟨τ', hτ', by rwa [hθStar]⟩,
      ⟨ν', hν', by rwa [hθStar]⟩⟩
    have hle := (isNashEquilibrium_iff.mp hnash).2.2.1 τ' hτ'
    rw [hθStar] at hle
    exact absurd hle (not_le_of_gt hlt1)

/-- Canonical specialization of `disproof_thm_equilibrium` to `tauSeq` and `thetaStar`. -/
theorem disproof_thm_equilibrium_canonical :
    (let τ := tauSeq fairCoin stepFiltration constBotFiltration 1
        strict1X1 strict1Y1 strict1X2 strict1Y2
      let θStar := thetaStar fairCoin stepFiltration constBotFiltration 1
        strict1X1 strict1Y1 strict1X2 strict1Y2
      (∀ b, Tendsto (fun n ↦ τ n b) atTop (𝓝 ((1 : ℕ) : WithTop ℕ))) ∧
      θStar = (fun _ ↦ (0 : WithTop ℕ)) ∧
      ¬ IsNashEquilibrium fairCoin stepFiltration constBotFiltration 1
          strict1X1 strict1Y1 strict1X2 strict1Y2 (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) θStar) ∧
    (let τ := tauSeq fairCoin stepFiltration constBotFiltration 2
        stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) hamadeneX2 hamadeneY2
      let θStar := thetaStar fairCoin stepFiltration constBotFiltration 2
        stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) hamadeneX2 hamadeneY2
      (∀ b, Tendsto (fun n ↦ τ n b) atTop (𝓝 ((1 : ℕ) : WithTop ℕ))) ∧
      θStar = (fun _ ↦ (0 : WithTop ℕ)) ∧
      ¬ IsNashEquilibrium fairCoin stepFiltration constBotFiltration 2
          stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) hamadeneX2 hamadeneY2
          (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) θStar) := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  obtain ⟨hs, hh⟩ := disproof_thm_equilibrium
  have hrec_s := isGameRecursion_canonical hs.2.2.2.1 hs.2.2.2.2.1
    hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1
  have hrec_h := isGameRecursion_canonical hh.2.2.2.1 hh.2.2.2.2.1
    hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1
  have hall_s := strict1_recursion_all hrec_s
  obtain ⟨_, hall_h⟩ := hamadene_recursion_all hrec_h
  have hτs : ∀ b, Tendsto (fun n ↦ tauSeq fairCoin stepFiltration constBotFiltration 1
      strict1X1 strict1Y1 strict1X2 strict1Y2 n b) atTop (𝓝 ((1 : ℕ) : WithTop ℕ)) := fun b ↦
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦
      (congrFun (hall_s n hn).1 b).symm⟩)
  have hτh : ∀ b, Tendsto (fun n ↦ tauSeq fairCoin stepFiltration constBotFiltration 2
      stepOpt2X1 (fun _ _ ↦ (-1 : ℝ)) hamadeneX2 hamadeneY2 n b) atTop
      (𝓝 ((1 : ℕ) : WithTop ℕ)) := fun b ↦
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦
      (congrFun (hall_h n hn).1 b).symm⟩)
  obtain ⟨_, hθs, hns⟩ := hs.2.2.2.2.2.2.2.2.2 _ _ _ _ _ _ _ _ hrec_s _ hτs
  obtain ⟨_, hθh, hnh, _, _⟩ := hh.2.2.2.2.2.2.2.2 _ _ _ _ _ _ _ _ hrec_h _ hτh
  rw [thetaStar_def, thetaStar_def]
  exact ⟨⟨hτs, hθs, hns⟩, ⟨hτh, hθh, hnh⟩⟩

end EquilibriumDisproof

end Papers.arxiv_2112_06527
