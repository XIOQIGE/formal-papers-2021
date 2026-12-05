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

public import Papers.arxiv_2112_06527.EquilibriumReduction

import TauCeti.Probability.Process.StoppedValue

/-!
# Fair-Coin Witness Infrastructure and Counterexample Processes for `arXiv:2112.06527`

This module provides the `Bool` fair-coin probability space, the two-state filtrations
`stepFiltration` and `constBotFiltration`, essential-supremum and conditional-value evaluation
lemmas, stopping-time utilities, and explicit payoff processes used across the Case-2
counterexamples in `RefutedClaims.lean` and `RefutedEquilibrium.lean`.

## Main declarations

* `Papers.arxiv_2112_06527.fairCoin`, `Papers.arxiv_2112_06527.stepFiltration`,
  `Papers.arxiv_2112_06527.constBotFiltration`: concrete `Bool` probability space and
  filtrations.
* `Papers.arxiv_2112_06527.essSup_eq_of_top`, `Papers.arxiv_2112_06527.essSup_eq_of_bot`,
  `Papers.arxiv_2112_06527.condValueV_eq_of_bot`: exact evaluation of essential suprema on
  `⊤` and `⊥` sub-$\sigma$-algebras.
* `Papers.arxiv_2112_06527.monoTauX1`, `Papers.arxiv_2112_06527.monoTauY1`,
  `Papers.arxiv_2112_06527.monoTauX2`, `Papers.arxiv_2112_06527.stepOpt2X1`,
  `Papers.arxiv_2112_06527.stepOpt2X2`, `Papers.arxiv_2112_06527.stepOpt2Y2`,
  `Papers.arxiv_2112_06527.strict1X1`, `Papers.arxiv_2112_06527.strict1Y1`,
  `Papers.arxiv_2112_06527.strict1X2`, `Papers.arxiv_2112_06527.strict1Y2`,
  `Papers.arxiv_2112_06527.hamadeneX2`, `Papers.arxiv_2112_06527.hamadeneY2`,
  `Papers.arxiv_2112_06527.equivX1`, `Papers.arxiv_2112_06527.equivX2`,
  `Papers.arxiv_2112_06527.equivY2`: finite-horizon counterexample payoff processes.

## Source correspondence

* Supports `RefutedClaims.lean` and `RefutedEquilibrium.lean` for `arXiv:2112.06527`.

## Formalization Notes

See `RefutedClaims.lean`, `RefutedEquilibrium.lean`, and `README.md#formalization-notes`.
-/

public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2112_06527

section BoolProbabilityAndFiltrations

/-- Fair-coin probability measure on `Bool` giving mass `1 / 2` to `true` and `false`. -/
noncomputable def fairCoin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `fairCoin`. -/
theorem fairCoin_def :
    fairCoin = (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := by
  simp only [fairCoin]

/-- `fairCoin` assigns measure `1 / 2` to `{true}`. -/
@[simp, grind =]
theorem fairCoin_true : fairCoin {true} = 1 / 2 := by
  rw [fairCoin_def]
  simp

/-- `fairCoin` assigns measure `1 / 2` to `{false}`. -/
@[simp, grind =]
theorem fairCoin_false : fairCoin {false} = 1 / 2 := by
  rw [fairCoin_def]
  simp

/-- `fairCoin` is a probability measure. -/
theorem isProbabilityMeasure_fairCoin : IsProbabilityMeasure fairCoin := by
  refine ⟨?_⟩
  rw [fairCoin_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

/-- Every singleton `{b}` has strictly positive measure under `fairCoin`. -/
theorem fairCoin_singleton_ne_zero (b : Bool) : fairCoin {b} ≠ 0 := by
  cases b <;> simp

/-- Integral of a function `Bool → ℝ` against `fairCoin`. -/
theorem integral_fairCoin (f : Bool → ℝ) :
    ∫ b, f b ∂fairCoin = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  rw [integral_fintype, Fintype.sum_bool]
  · simp [Measure.real, smul_eq_mul]
  · exact Integrable.of_finite

/-- `fairCoin`-almost-everywhere truth on `Bool` is equivalent to universal truth. -/
theorem ae_iff_forall_bool {p : Bool → Prop} :
    (∀ᵐ b ∂fairCoin, p b) ↔ ∀ b, p b := by
  refine ⟨fun h b ↦ ?_, ae_of_all fairCoin⟩
  by_contra hb
  have hnull : fairCoin {b} = 0 :=
    measure_mono_null (fun x hx ↦ by subst hx; exact hb) (ae_iff.mp h)
  exact fairCoin_singleton_ne_zero b hnull

/-- Conditioning `fairCoin` on `Set.univ` leaves `fairCoin` unchanged. -/
theorem cond_fairCoin_univ : fairCoin[|Set.univ] = fairCoin := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  exact ProbabilityTheory.cond_univ fairCoin

/-- Conditioning `fairCoin` on `{true}` yields the Dirac mass at `true`. -/
theorem cond_fairCoin_true : fairCoin[|{true}] = Measure.dirac true := by
  rw [Measure.ext_iff_singleton]
  intro b
  rw [ProbabilityTheory.cond_apply (MeasurableSet.singleton true)]
  cases b <;> simp [ENNReal.mul_inv_cancel]

/-- Conditioning `fairCoin` on `{false}` yields the Dirac mass at `false`. -/
theorem cond_fairCoin_false : fairCoin[|{false}] = Measure.dirac false := by
  rw [Measure.ext_iff_singleton]
  intro b
  rw [ProbabilityTheory.cond_apply (MeasurableSet.singleton false)]
  cases b <;> simp [ENNReal.mul_inv_cancel]

/-- Two-state filtration on `Bool` with trivial `⊥` at date `0` and discrete `⊤` at `t ≥ 1`. -/
def stepFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq
    | 0 => ⊥
    | _ + 1 => ⊤
  mono' i j hij := by
    cases i with
    | zero => cases j <;> simp
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact le_rfl
  le' i := by
    cases i with
    | zero => exact bot_le
    | succ i => exact le_rfl

/-- `stepFiltration` at date `0` equals `⊥`. -/
@[simp, grind =]
theorem stepFiltration_zero : stepFiltration 0 = ⊥ := by
  simp only [stepFiltration]

/-- `stepFiltration` at date `t + 1` equals `⊤`. -/
@[simp, grind =]
theorem stepFiltration_succ (t : ℕ) : stepFiltration (t + 1) = ⊤ := by
  simp only [stepFiltration]

/-- Constant trivial filtration `⊥` on `Bool`. -/
def constBotFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
  Filtration.const ℕ (⊥ : MeasurableSpace Bool) bot_le

/-- `constBotFiltration` equals `⊥` at every date `t`. -/
@[simp, grind =]
theorem constBotFiltration_apply (t : ℕ) : constBotFiltration t = ⊥ := by
  simp only [constBotFiltration, Filtration.const_apply]

/-- On `Bool`, the trivial `σ`-algebra `⊥` is strictly coarser than `⊤`. -/
theorem bot_lt_top_bool : (⊥ : MeasurableSpace Bool) < (⊤ : MeasurableSpace Bool) := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have hs : MeasurableSet[⊥] ({true} : Set Bool) := h ▸ trivial
  rcases MeasurableSpace.measurableSet_bot_iff.mp hs with hemp | huniv
  · exact Set.singleton_ne_empty true hemp
  · exact absurd (huniv ▸ Set.mem_univ false : false ∈ ({true} : Set Bool)) (by simp)

/-- `constBotFiltration` is coarser than `stepFiltration`. -/
theorem constBotFiltration_le_stepFiltration : constBotFiltration ≤ stepFiltration :=
  fun _ ↦ bot_le

/-- Any process on `Bool` that is constant at time `0` belongs to `IsClassD` for
`stepFiltration`. -/
theorem isClassD_stepFiltration {T : ℕ} {S : ℕ → Bool → ℝ}
    (hS0 : ∀ b, S 0 b = S 0 true) :
    IsClassD fairCoin stepFiltration T S := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  rw [isClassD_iff_integrable]
  refine ⟨fun t ↦ ?_, fun _ _ ↦ Integrable.of_finite⟩
  cases t with
  | zero =>
    rw [stepFiltration_zero, show S 0 = fun _ ↦ S 0 true from funext hS0]
    exact stronglyMeasurable_const
  | succ t =>
    rw [stepFiltration_succ]
    exact StronglyMeasurable.of_discrete

/-- Any process on `Bool` that is constant at every time belongs to `IsClassD` for
`constBotFiltration`. -/
theorem isClassD_constBotFiltration {T : ℕ} {S : ℕ → Bool → ℝ}
    (hS : ∀ t b, S t b = S t true) :
    IsClassD fairCoin constBotFiltration T S := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  rw [isClassD_iff_integrable]
  refine ⟨fun t ↦ ?_, fun _ _ ↦ Integrable.of_finite⟩
  rw [constBotFiltration_apply, show S t = fun _ ↦ S t true from funext (hS t)]
  exact stronglyMeasurable_const

private lemma measurableSpace_bool_eq_top_of_singleton {m : MeasurableSpace Bool}
    (hm : MeasurableSet[m] ({true} : Set Bool) ∨ MeasurableSet[m] ({false} : Set Bool)) :
    m = ⊤ := by
  have ht : MeasurableSet[m] ({true} : Set Bool) := by
    rcases hm with h | h
    · exact h
    · rw [show ({true} : Set Bool) = ({false} : Set Bool)ᶜ by ext b; cases b <;> simp]
      exact h.compl
  have hf : MeasurableSet[m] ({false} : Set Bool) := by
    rw [show ({false} : Set Bool) = ({true} : Set Bool)ᶜ by ext b; cases b <;> simp]
    exact ht.compl
  refine eq_top_iff.mpr fun s _ ↦ ?_
  by_cases h1 : true ∈ s <;> by_cases h2 : false ∈ s
  · rw [show s = Set.univ by ext b; cases b <;> simp [h1, h2]]
    exact @MeasurableSet.univ _ m
  · rw [show s = ({true} : Set Bool) by ext b; cases b <;> simp [h1, h2]]
    exact ht
  · rw [show s = ({false} : Set Bool) by ext b; cases b <;> simp [h1, h2]]
    exact hf
  · rw [show s = ∅ by ext b; cases b <;> simp [h1, h2]]
    exact @MeasurableSet.empty _ m

/-- Enlarging a filtration at a date `t` where `𝒢 t = ⊤` yields `⊤`. -/
theorem enlargedFiltration_apply_top_of_top
    {𝒢 : Filtration ℕ (inferInstance : MeasurableSpace Bool)} {τ : Bool → WithTop ℕ}
    (hτ : ∀ s : ℕ, MeasurableSet {b | τ b ≤ (s : WithTop ℕ)}) {t : ℕ} (h𝒢 : 𝒢 t = ⊤) :
    enlargedFiltration 𝒢 τ hτ t = ⊤ := by
  rw [enlargedFiltration_def, h𝒢, top_sup_eq]

/-- If `𝒢 t = ⊥` and `τ > t` everywhere on `Bool`, then `enlargedFiltration 𝒢 τ hτ t = ⊥`. -/
theorem enlargedFiltration_apply_bot_of_gt
    {𝒢 : Filtration ℕ (inferInstance : MeasurableSpace Bool)} {τ : Bool → WithTop ℕ}
    (hτ : ∀ s : ℕ, MeasurableSet {b | τ b ≤ (s : WithTop ℕ)}) {t : ℕ}
    (h𝒢 : 𝒢 t = ⊥) (hgt : ∀ b, (t : WithTop ℕ) < τ b) :
    enlargedFiltration 𝒢 τ hτ t = ⊥ := by
  rw [enlargedFiltration_def, h𝒢, bot_sup_eq]
  refine le_bot_iff.mp (MeasurableSpace.generateFrom_le ?_)
  rintro A ⟨s, hs, rfl⟩
  have hemp : {b | τ b ≤ (s : WithTop ℕ)} = ∅ := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact (WithTop.coe_le_coe.mpr hs).trans_lt (hgt b)
  rw [hemp]
  exact @MeasurableSet.empty _ ⊥

/-- If a sublevel set `{τ ≤ s}` is a singleton for some `s ≤ t`, then
`enlargedFiltration 𝒢 τ hτ t = ⊤`. -/
theorem enlargedFiltration_apply_top_of_singleton
    {𝒢 : Filtration ℕ (inferInstance : MeasurableSpace Bool)} {τ : Bool → WithTop ℕ}
    (hτ : ∀ s : ℕ, MeasurableSet {b | τ b ≤ (s : WithTop ℕ)}) {t s : ℕ} (hst : s ≤ t)
    (hs : {b | τ b ≤ (s : WithTop ℕ)} = {true} ∨ {b | τ b ≤ (s : WithTop ℕ)} = {false}) :
    enlargedFiltration 𝒢 τ hτ t = ⊤ := by
  refine measurableSpace_bool_eq_top_of_singleton ?_
  have hm := measurableSet_enlargedFiltration_le 𝒢 τ hτ hst
  rcases hs with h | h <;> rw [h] at hm
  · exact Or.inl hm
  · exact Or.inr hm

/-- Rewrites `enlargedFiltration 𝒢 τ hτ` to `𝒢` whenever `τ` is constantly equal to `c`. -/
theorem enlargedFiltration_eq_of_eq_const {Ω : Type*} {m0 : MeasurableSpace Ω}
    (𝒢 : Filtration ℕ m0) {τ : Ω → WithTop ℕ}
    (hτ : ∀ s : ℕ, MeasurableSet[m0] {ω | τ ω ≤ (s : WithTop ℕ)})
    {c : WithTop ℕ} (hc : τ = fun _ ↦ c) :
    enlargedFiltration 𝒢 τ hτ = 𝒢 := by
  subst hc
  exact enlargedFiltration_const 𝒢 c hτ

end BoolProbabilityAndFiltrations

section BoolStoppingAndEssSup

/-- Every `fairCoin`-game stopping time in `[t, T]` takes a finite integer value `k ∈ [t, T]` at
each `b : Bool`. -/
theorem isGameStoppingTime_bool_mem
    {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)} {t T : ℕ} {σ : Bool → WithTop ℕ}
    (hσ : IsGameStoppingTime fairCoin ℱ t T σ) (b : Bool) :
    ∃ k : ℕ, t ≤ k ∧ k ≤ T ∧ σ b = (k : WithTop ℕ) := by
  have h1 : ∀ ω, (t : WithTop ℕ) ≤ σ ω := ae_iff_forall_bool.mp hσ.ae_ge
  have h2 : ∀ ω, σ ω ≤ (T : WithTop ℕ) := ae_iff_forall_bool.mp hσ.ae_le
  have h1b := h1 b
  have h2b := h2 b
  lift σ b to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top h2b with k
  exact ⟨k, WithTop.coe_le_coe.mp h1b, WithTop.coe_le_coe.mp h2b, rfl⟩

/-- If `ℱ t = ⊥`, any game stopping time in `[t, T]` on `Bool` either equals `t` everywhere or
is at least `t + 1` everywhere. -/
theorem isGameStoppingTime_bot_at_cases
    {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)} {t T : ℕ} {σ : Bool → WithTop ℕ}
    (hσ : IsGameStoppingTime fairCoin ℱ t T σ) (hℱt : ℱ t = ⊥) :
    (σ = fun _ ↦ (t : WithTop ℕ)) ∨ (∀ b, ((t + 1 : ℕ) : WithTop ℕ) ≤ σ b) := by
  have hm : MeasurableSet[⊥] {b : Bool | σ b ≤ (t : WithTop ℕ)} := hℱt ▸ hσ.isStoppingTime t
  rcases MeasurableSpace.measurableSet_bot_iff.mp hm with hemp | huniv
  · right
    intro b
    have hgt : (t : WithTop ℕ) < σ b := by
      by_contra hle
      have hmem : b ∈ {b : Bool | σ b ≤ (t : WithTop ℕ)} := not_lt.mp hle
      rw [hemp] at hmem
      exact hmem
    obtain ⟨k, _, _, hk⟩ := isGameStoppingTime_bool_mem hσ b
    rw [hk] at hgt ⊢
    exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp hgt)
  · left
    ext b
    have hle : σ b ≤ (t : WithTop ℕ) := by
      have hmem : b ∈ {b : Bool | σ b ≤ (t : WithTop ℕ)} := by rw [huniv]; exact Set.mem_univ b
      exact hmem
    exact le_antisymm hle (ae_iff_forall_bool.mp hσ.ae_ge b)

/-- Every game stopping time for `constBotFiltration` on `[t, T]` is deterministic. -/
theorem isGameStoppingTime_constBot_cases {t T : ℕ} {σ : Bool → WithTop ℕ}
    (hσ : IsGameStoppingTime fairCoin constBotFiltration t T σ) :
    ∃ k : ℕ, t ≤ k ∧ k ≤ T ∧ σ = fun _ ↦ (k : WithTop ℕ) := by
  obtain ⟨k, htk, hkT, hk⟩ := isGameStoppingTime_bool_mem hσ true
  obtain ⟨m, _, _, hm⟩ := isGameStoppingTime_bool_mem hσ false
  have hle_iff : ∀ s : ℕ, σ true ≤ (s : WithTop ℕ) ↔ σ false ≤ (s : WithTop ℕ) := fun s ↦ by
    have hms : MeasurableSet[⊥] {b : Bool | σ b ≤ (s : WithTop ℕ)} :=
      constBotFiltration_apply s ▸ hσ.isStoppingTime s
    rcases MeasurableSpace.measurableSet_bot_iff.mp hms with hemp | huniv
    · have hnt : ¬ σ true ≤ (s : WithTop ℕ) := fun h ↦ by
        have : true ∈ ({b | σ b ≤ (s : WithTop ℕ)} : Set Bool) := h
        rwa [hemp] at this
      have hnf : ¬ σ false ≤ (s : WithTop ℕ) := fun h ↦ by
        have : false ∈ ({b | σ b ≤ (s : WithTop ℕ)} : Set Bool) := h
        rwa [hemp] at this
      simp [hnt, hnf]
    · have ht : σ true ≤ (s : WithTop ℕ) := by
        change true ∈ {b : Bool | σ b ≤ (s : WithTop ℕ)}
        rw [huniv]; exact Set.mem_univ true
      have hf : σ false ≤ (s : WithTop ℕ) := by
        change false ∈ {b : Bool | σ b ≤ (s : WithTop ℕ)}
        rw [huniv]; exact Set.mem_univ false
      simp [ht, hf]
  have hkm1 : k ≤ m := by
    have h1 := (hle_iff m).mpr (by rw [hm])
    rw [hk] at h1
    exact WithTop.coe_le_coe.mp h1
  have hkm2 : m ≤ k := by
    have h1 := (hle_iff k).mp (by rw [hk])
    rw [hm] at h1
    exact WithTop.coe_le_coe.mp h1
  have hkm : k = m := le_antisymm hkm1 hkm2
  refine ⟨k, htk, hkT, funext fun b ↦ ?_⟩
  cases b <;> [exact hm.trans (by simp [hkm]); exact hk]

private lemma essSup_eq_of_top_core {Q : Measure Bool} [IsProbabilityMeasure Q]
    (hQ_pos : ∀ b : Bool, Q {b} ≠ 0) (m : MeasurableSpace Bool) (hm_eq : m = ⊤)
    (hm_le : m ≤ Bool.instMeasurableSpace)
    (Adm : (Bool → WithTop ℕ) → Prop) (payoff : (Bool → WithTop ℕ) → Bool → ℝ) {W : Bool → ℝ}
    (hW : IsFamilyEssSup (Q.trim hm_le)
      {U : Bool → ℝ | ∃ σ, Adm σ ∧ U = @condExp Bool ℝ m Bool.instMeasurableSpace _ _ Q (payoff σ)}
      W)
    (M : Bool → ℝ) (h_upper : ∀ σ, Adm σ → ∀ b, payoff σ b ≤ M b)
    (h_attain : ∀ b, ∃ σ, Adm σ ∧ M b ≤ payoff σ b) :
    ∀ b, W b = M b := by
  subst hm_eq
  rw [trim_eq_self] at hW
  rw [isFamilyEssSup_iff] at hW
  have hcond : ∀ σ, Q[payoff σ | ⊤] = payoff σ := fun σ ↦
    condExp_of_stronglyMeasurable le_rfl StronglyMeasurable.of_discrete Integrable.of_finite
  have hae_eval : ∀ {f g : Bool → ℝ}, f ≤ᵐ[Q] g → ∀ b, f b ≤ g b := fun h b ↦ by
    by_contra hnot
    have hnull : Q {b} = 0 := measure_mono_null (fun x hx ↦ by subst hx; exact hnot) (ae_iff.mp h)
    exact hQ_pos b hnull
  intro b
  apply le_antisymm
  · refine hae_eval (hW.2.2 M StronglyMeasurable.of_discrete.measurable.aemeasurable ?_) b
    rintro _ ⟨σ, hσ, rfl⟩
    rw [hcond σ]
    exact ae_of_all Q (h_upper σ hσ)
  · obtain ⟨σ, hσ, hM⟩ := h_attain b
    have hmem : payoff σ ∈ {U : Bool → ℝ | ∃ σ', Adm σ' ∧ U = Q[payoff σ' | ⊤]} :=
      ⟨σ, hσ, (hcond σ).symm⟩
    exact hM.trans (hae_eval (hW.2.1 _ hmem) b)

/-- Evaluates an essential supremum over `IsGameStoppingTime fairCoin ℱ' t T` at a date `t`
where `ℱ' t = ⊤` on a full-support probability measure `Q`. -/
theorem essSup_eq_of_top (ℱ' : Filtration ℕ Bool.instMeasurableSpace) (t T : ℕ)
    (hℱt : ℱ' t = ⊤) {Q : Measure Bool} [IsProbabilityMeasure Q]
    (hQ_pos : ∀ b : Bool, Q {b} ≠ 0) (payoff : (Bool → WithTop ℕ) → Bool → ℝ) {W : Bool → ℝ}
    (hW : IsFamilyEssSup (Q.trim (ℱ'.le t))
      {U : Bool → ℝ | ∃ σ, IsGameStoppingTime fairCoin ℱ' t T σ ∧ U = Q[payoff σ | ℱ' t]} W)
    (M : Bool → ℝ) (h_upper : ∀ σ, IsGameStoppingTime fairCoin ℱ' t T σ → ∀ b, payoff σ b ≤ M b)
    (h_attain : ∀ b, ∃ σ, IsGameStoppingTime fairCoin ℱ' t T σ ∧ M b ≤ payoff σ b) :
    ∀ b, W b = M b :=
  essSup_eq_of_top_core hQ_pos (ℱ' t) hℱt (ℱ'.le t) (IsGameStoppingTime fairCoin ℱ' t T) payoff
    hW M h_upper h_attain

private lemma essSup_eq_of_bot_core {Q : Measure Bool} [IsProbabilityMeasure Q]
    (m : MeasurableSpace Bool) (hm_eq : m = ⊥)
    (hm_le : m ≤ Bool.instMeasurableSpace) (Adm : (Bool → WithTop ℕ) → Prop)
    (payoff : (Bool → WithTop ℕ) → Bool → ℝ) {W : Bool → ℝ}
    (hWm : Measurable[m] W)
    (hW : IsFamilyEssSup (Q.trim hm_le)
      {U : Bool → ℝ | ∃ σ, Adm σ ∧ U = @condExp Bool ℝ m Bool.instMeasurableSpace _ _ Q (payoff σ)}
      W)
    (c : ℝ) (h_upper : ∀ σ, Adm σ → ∫ b, payoff σ b ∂Q ≤ c)
    (h_attain : ∃ σ, Adm σ ∧ c ≤ ∫ b, payoff σ b ∂Q) :
    ∀ b, W b = c := by
  subst hm_eq
  rw [isFamilyEssSup_iff] at hW
  have hW_const : ∀ b, W b = W true := fun b ↦ by
    have hs : MeasurableSet[⊥] (W ⁻¹' {W true}) := hWm (MeasurableSet.singleton (W true))
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with hemp | huniv
    · have htrue : true ∈ W ⁻¹' {W true} := rfl
      rw [hemp] at htrue
      exact False.elim htrue
    · have hb : b ∈ W ⁻¹' {W true} := by rw [huniv]; exact Set.mem_univ b
      exact hb
  have hne : (Q.trim hm_le) ≠ 0 := by
    intro hz
    have h1 : (Q.trim hm_le) Set.univ = 1 := by
      rw [trim_measurableSet_eq hm_le MeasurableSet.univ, measure_univ]
    rw [hz] at h1
    simp at h1
  have : NeZero (Q.trim hm_le) := ⟨hne⟩
  have hcond : ∀ σ, Q[payoff σ | ⊥] = fun _ ↦ ∫ x, payoff σ x ∂Q := fun σ ↦ condExp_bot _
  have hc_le : c ≤ W true := by
    obtain ⟨σ, hσ, hσ_ge⟩ := h_attain
    have hmem : (fun _ ↦ ∫ x, payoff σ x ∂Q) ∈
        {U : Bool → ℝ | ∃ σ', Adm σ' ∧ U = Q[payoff σ' | ⊥]} := ⟨σ, hσ, (hcond σ).symm⟩
    obtain ⟨b0, hb0⟩ := (hW.2.1 _ hmem).exists
    exact hσ_ge.trans (hb0.trans_eq (hW_const b0))
  have hle_c : W true ≤ c := by
    have hZ : W ≤ᵐ[Q.trim hm_le] fun _ ↦ c := by
      refine hW.2.2 (fun _ ↦ c) measurable_const.aemeasurable ?_
      rintro _ ⟨σ, hσ, rfl⟩
      rw [hcond σ]
      exact ae_of_all _ fun _ ↦ h_upper σ hσ
    obtain ⟨b0, hb0⟩ := hZ.exists
    exact (hW_const b0).symm.trans_le hb0
  intro b
  rw [hW_const b]
  exact le_antisymm hle_c hc_le

/-- Evaluates an essential supremum over `IsGameStoppingTime fairCoin ℱ' t T` at a date `t`
where `ℱ' t = ⊥`. -/
theorem essSup_eq_of_bot (ℱ' : Filtration ℕ Bool.instMeasurableSpace) (t T : ℕ)
    (hℱt : ℱ' t = ⊥) {Q : Measure Bool} [IsProbabilityMeasure Q]
    (payoff : (Bool → WithTop ℕ) → Bool → ℝ) {W : Bool → ℝ} (hWm : Measurable[ℱ' t] W)
    (hW : IsFamilyEssSup (Q.trim (ℱ'.le t))
      {U : Bool → ℝ | ∃ σ, IsGameStoppingTime fairCoin ℱ' t T σ ∧ U = Q[payoff σ | ℱ' t]} W)
    (c : ℝ) (h_upper : ∀ σ, IsGameStoppingTime fairCoin ℱ' t T σ → ∫ b, payoff σ b ∂Q ≤ c)
    (h_attain : ∃ σ, IsGameStoppingTime fairCoin ℱ' t T σ ∧ c ≤ ∫ b, payoff σ b ∂Q) :
    ∀ b, W b = c :=
  essSup_eq_of_bot_core (ℱ' t) hℱt (ℱ'.le t) (IsGameStoppingTime fairCoin ℱ' t T) payoff hWm
    hW c h_upper h_attain

/-- Evaluates `V n t` in `IsGameRecursion` as `(c : EReal)` when `𝒢 t = ⊥` and the
conditioning event `{τ n > t}` has positive `fairCoin`-measure. -/
theorem condValueV_eq_of_bot (𝒢 : Filtration ℕ Bool.instMeasurableSpace) (t T : ℕ)
    (h𝒢t : 𝒢 t = ⊥) {X2 Y2 : ℕ → Bool → ℝ} {τn : Bool → WithTop ℕ} {Vn : Bool → EReal}
    (hpos : 0 < fairCoin {b | (t : WithTop ℕ) < τn b})
    (hVm : Measurable[𝒢 t] Vn)
    (hV_spec : IsFamilyEssSup ((fairCoin[|{b | (t : WithTop ℕ) < τn b}]).trim (𝒢.le t))
      {U : Bool → ℝ | ∃ σ, IsGameStoppingTime fairCoin 𝒢 t T σ ∧
        U = (fairCoin[|{b | (t : WithTop ℕ) < τn b}])[payoff2 X2 Y2 τn σ | 𝒢 t]}
      (fun ω ↦ (Vn ω).toReal) ∧ ∀ ω, Vn ω = ((Vn ω).toReal : EReal))
    (c : ℝ)
    (h_upper : ∀ σ, IsGameStoppingTime fairCoin 𝒢 t T σ →
      ∫ b, payoff2 X2 Y2 τn σ b ∂(fairCoin[|{b | (t : WithTop ℕ) < τn b}]) ≤ c)
    (h_attain : ∃ σ, IsGameStoppingTime fairCoin 𝒢 t T σ ∧
      c ≤ ∫ b, payoff2 X2 Y2 τn σ b ∂(fairCoin[|{b | (t : WithTop ℕ) < τn b}])) :
    ∀ b, Vn b = (c : EReal) := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  have : IsProbabilityMeasure (fairCoin[|{b | (t : WithTop ℕ) < τn b}]) :=
    cond_isProbabilityMeasure hpos.ne'
  have hV_const : ∀ b, Vn b = Vn true := fun b ↦ by
    have hs : MeasurableSet[⊥] (Vn ⁻¹' {Vn true}) :=
      h𝒢t ▸ hVm (MeasurableSet.singleton (Vn true))
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with hemp | huniv
    · have htrue : true ∈ Vn ⁻¹' {Vn true} := rfl
      rw [hemp] at htrue
      exact False.elim htrue
    · have hb : b ∈ Vn ⁻¹' {Vn true} := by rw [huniv]; exact Set.mem_univ b
      exact hb
  have hm_real : Measurable[𝒢 t] (fun ω ↦ (Vn ω).toReal) := by
    rw [show (fun ω ↦ (Vn ω).toReal) = fun _ ↦ (Vn true).toReal from
      funext fun b ↦ congrArg EReal.toReal (hV_const b)]
    exact measurable_const
  have hreal := essSup_eq_of_bot 𝒢 t T h𝒢t (payoff2 X2 Y2 τn) hm_real hV_spec.1 c
    h_upper h_attain
  intro b
  rw [hV_spec.2 b, hreal b]

/-- Computes `hittingTime T A B b = t` from equality at `t ≤ T` and strict inequality before `t`. -/
theorem hittingTime_eq_coe_of {α : Type*} {T t : ℕ} {A B : ℕ → Bool → α} {b : Bool}
    (htT : t ≤ T) (heq : A t b = B t b) (hprev : ∀ s < t, A s b ≠ B s b) :
    hittingTime T A B b = (t : WithTop ℕ) :=
  le_antisymm (hittingTime_le_iff.mpr ⟨t, le_min le_rfl htT, heq⟩)
    (le_hittingTime_iff.mpr fun s _ hst ↦ hprev s hst)

/-- Evaluates `expectedUtility1` on `Bool` under `fairCoin`. -/
theorem expectedUtility1_fairCoin (X1 Y1 : ℕ → Bool → ℝ) (τ ν : Bool → WithTop ℕ) :
    expectedUtility1 fairCoin X1 Y1 τ ν =
      (1 / 2 : ℝ) * payoff1 X1 Y1 τ ν true + (1 / 2 : ℝ) * payoff1 X1 Y1 τ ν false := by
  rw [expectedUtility1_def, integral_fairCoin]

/-- Evaluates `expectedUtility2` on `Bool` under `fairCoin`. -/
theorem expectedUtility2_fairCoin (X2 Y2 : ℕ → Bool → ℝ) (τ ν : Bool → WithTop ℕ) :
    expectedUtility2 fairCoin X2 Y2 τ ν =
      (1 / 2 : ℝ) * payoff2 X2 Y2 τ ν true + (1 / 2 : ℝ) * payoff2 X2 Y2 τ ν false := by
  rw [expectedUtility2_def, integral_fairCoin]

/-- Simplifies `player1StepPayoff` when Player 2's time is constantly `T`. -/
theorem player1StepPayoff_at_T {T : ℕ} {X1 Y1 : ℕ → Bool → ℝ} {σ : Bool → WithTop ℕ}
    {b : Bool} (hσb : σ b ≤ (T : WithTop ℕ)) :
    player1StepPayoff T X1 Y1 σ (fun _ ↦ (T : WithTop ℕ)) b = stoppedValue X1 σ b := by
  rw [player1StepPayoff_apply]
  by_cases hlt : σ b < (T : WithTop ℕ)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
  · have hσeq : σ b = WithTop.some T :=
      (le_antisymm hσb (not_lt.mp hlt)).trans (Nat.cast_withTop T)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      stoppedValue_of_eq (i := T) hσeq]

/-- Simplifies `player1StepPayoff` when Player 2's time is constantly `0 < T`. -/
theorem player1StepPayoff_at_zero {T : ℕ} (hT : 0 < T) {X1 Y1 : ℕ → Bool → ℝ}
    {σ : Bool → WithTop ℕ} {b : Bool} :
    player1StepPayoff T X1 Y1 σ (fun _ ↦ (0 : WithTop ℕ)) b = Y1 0 b := by
  rw [player1StepPayoff_apply]
  have hnotlt : ¬ σ b < (0 : WithTop ℕ) := not_lt_of_ge bot_le
  have hneT : (0 : WithTop ℕ) ≠ (T : WithTop ℕ) := by
    intro h
    have h0T : 0 = T := WithTop.coe_eq_coe.mp h
    omega
  have hltT : (0 : WithTop ℕ) < (T : WithTop ℕ) := WithTop.coe_lt_coe.mpr hT
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotlt),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hneT),
    ite_eq_left_iff.mpr (fun h ↦ absurd hltT h),
    stoppedValue_of_eq (i := 0) (τ := fun _ : Bool ↦ (0 : WithTop ℕ)) (ω := b) rfl]

/-- Constructs a game stopping time in `[t, T]` whenever `ℱ t = ⊤` and `t ≤ σ ≤ T`. -/
theorem isGameStoppingTime_of_top_at
    {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)} {t T : ℕ}
    (hℱt : ℱ t = ⊤) {σ : Bool → WithTop ℕ}
    (hge : ∀ b, (t : WithTop ℕ) ≤ σ b) (hle : ∀ b, σ b ≤ (T : WithTop ℕ)) :
    IsGameStoppingTime fairCoin ℱ t T σ := by
  rw [isGameStoppingTime_iff]
  refine ⟨fun s ↦ ?_, ae_of_all fairCoin fun b ↦ ⟨hge b, hle b⟩⟩
  change MeasurableSet[ℱ s] {b : Bool | σ b ≤ (s : WithTop ℕ)}
  rcases lt_or_ge s t with hlt | hge_s
  · have hemp : {b : Bool | σ b ≤ (s : WithTop ℕ)} = ∅ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact (WithTop.coe_lt_coe.mpr hlt).trans_le (hge b)
    rw [hemp]
    exact (ℱ s).measurableSet_empty
  · have htop : ℱ s = ⊤ := eq_top_iff.mpr (hℱt ▸ ℱ.mono hge_s)
    rw [htop]
    trivial

/-- Whenever `0 < T`, `Y1 0` is constant `c < X1 t b` for all `t ≤ T`, and `ν n ≡ 0`, any
`IsGameRecursion` keeps `τ (n + 1) = τ n`. -/
theorem tau_succ_eq_of_nu_zero {ℱ 𝒢 : Filtration ℕ Bool.instMeasurableSpace} {T : ℕ} (hT : 0 < T)
    {X1 Y1 X2 Y2 : ℕ → Bool → ℝ} {W1 W2 : ℕ → ℕ → Bool → ℝ}
    {τTilde τ νTilde ν θ : ℕ → Bool → WithTop ℕ} {V : ℕ → ℕ → Bool → EReal}
    (hrec : IsGameRecursion fairCoin ℱ 𝒢 T X1 Y1 X2 Y2 W1 W2 τTilde τ νTilde ν θ V)
    {n : ℕ} (hn : 1 ≤ n) (hνn : ν n = fun _ ↦ (0 : WithTop ℕ))
    (c : ℝ) (hY1_0 : ∀ b, Y1 0 b = c) (hX1_gt : ∀ t ≤ T, ∀ b, c < X1 t b)
    (hℱ_dich : ∀ t ≤ T, ℱ t = ⊥ ∨ ℱ t = ⊤) :
    τ (n + 1) = τ n := by
  have : IsProbabilityMeasure fairCoin := isProbabilityMeasure_fairCoin
  obtain ⟨_, _, _, hW1, _, _, hstep⟩ := isGameRecursion_iff.mp hrec
  obtain ⟨hτT, hτs, _, _, _⟩ := hstep n hn
  have hW1_val : ∀ t ≤ T, ∀ b, W1 n t b = c := fun t ht b ↦ by
    have ht_spec := hW1 n hn t ht
    have hpay : ∀ σ, player1StepPayoff T X1 Y1 σ (ν n) = fun _ ↦ c := fun σ ↦ funext fun b' ↦ by
      rw [hνn, player1StepPayoff_at_zero hT, hY1_0]
    rcases hℱ_dich t ht with hbot | htop
    · exact essSup_eq_of_bot ℱ t T hbot _ (hbot ▸ ht_spec.1) ht_spec.2 c
        (fun σ _ ↦ by
          rw [hpay σ, integral_fairCoin]
          linarith)
        ⟨fun _ ↦ (t : WithTop ℕ), isGameStoppingTime_const fairCoin ℱ le_rfl ht, by
          rw [hpay _, integral_fairCoin]
          linarith⟩ b
    · exact essSup_eq_of_top ℱ t T htop fairCoin_singleton_ne_zero _ ht_spec.2 (fun _ ↦ c)
        (fun σ _ b' ↦ by rw [hpay σ])
        (fun _ ↦ ⟨fun _ ↦ (t : WithTop ℕ), isGameStoppingTime_const fairCoin ℱ le_rfl ht, by
          rw [hpay _]⟩) b
  have hhit : ∀ b, hittingTime T (W1 n) X1 b = ⊤ := fun b ↦
    hittingTime_eq_top_iff.mpr fun t ht ↦ by
      rw [hW1_val t ht b]
      exact (hX1_gt t ht b).ne
  ext b
  rw [hτs, hτT]
  dsimp only
  simp [hνn]

end BoolStoppingAndEssSup

section CounterexampleProcesses

/-- Player 1 `X1` process for the `τ_n` monotonicity counterexample (`0 ↦ 7, 1 ↦ (3, 10)`). -/
def monoTauX1 : ℕ → Bool → ℝ
  | 0, _ => 7
  | 1, b => if b then 3 else 10
  | _, _ => 0

/-- Evaluation of `monoTauX1`. -/
@[simp, grind =]
theorem monoTauX1_apply (t : ℕ) (b : Bool) :
    monoTauX1 t b = match t with | 0 => 7 | 1 => (if b then 3 else 10) | _ => 0 := by
  cases t with
  | zero => rfl
  | succ t => cases t <;> rfl

/-- Player 1 `Y1` process for the `τ_n` monotonicity counterexample (`1 ↦ (5, 0), 2 ↦ (0, 10)`). -/
def monoTauY1 : ℕ → Bool → ℝ
  | 1, b => if b then 5 else 0
  | 2, b => if b then 0 else 10
  | _, _ => 0

/-- Evaluation of `monoTauY1`. -/
@[simp, grind =]
theorem monoTauY1_apply (t : ℕ) (b : Bool) :
    monoTauY1 t b =
      match t with | 1 => (if b then 5 else 0) | 2 => (if b then 0 else 10) | _ => 0 := by
  cases t with
  | zero => rfl
  | succ t => cases t with | zero => rfl | succ t => cases t <;> rfl

/-- Player 2 `X2` process for the `τ_n` monotonicity counterexample (`1 ↦ (10, 0), 2 ↦ (0, 10)`). -/
def monoTauX2 : ℕ → Bool → ℝ
  | 1, b => if b then 10 else 0
  | 2, b => if b then 0 else 10
  | _, _ => 0

/-- Evaluation of `monoTauX2`. -/
@[simp, grind =]
theorem monoTauX2_apply (t : ℕ) (b : Bool) :
    monoTauX2 t b =
      match t with | 1 => (if b then 10 else 0) | 2 => (if b then 0 else 10) | _ => 0 := by
  cases t with
  | zero => rfl
  | succ t => cases t with | zero => rfl | succ t => cases t <;> rfl

/-- Player 1 `X1` process `(0, 10, 0, ...)` for `T = 2` step-optimality and Hamadene
counterexamples. -/
def stepOpt2X1 : ℕ → Bool → ℝ
  | 1, _ => 10
  | _, _ => 0

/-- Evaluation of `stepOpt2X1`. -/
@[simp, grind =]
theorem stepOpt2X1_apply (t : ℕ) (b : Bool) :
    stepOpt2X1 t b = if t = 1 then 10 else 0 := by
  cases t with | zero => rfl | succ t => cases t <;> rfl

/-- Player 2 `X2` process `(5, 10, 0, ...)` for `T = 2` step-optimality Part (2). -/
def stepOpt2X2 : ℕ → Bool → ℝ
  | 0, _ => 5
  | 1, _ => 10
  | _, _ => 0

/-- Evaluation of `stepOpt2X2`. -/
@[simp, grind =]
theorem stepOpt2X2_apply (t : ℕ) (b : Bool) :
    stepOpt2X2 t b = match t with | 0 => 5 | 1 => 10 | _ => 0 := by
  cases t with | zero => rfl | succ t => cases t <;> rfl

/-- Player 2 `Y2` process `(4, 0, -1, ...)` for `T = 2` step-optimality Part (2). -/
def stepOpt2Y2 : ℕ → Bool → ℝ
  | 0, _ => 4
  | 1, _ => 0
  | _, _ => -1

/-- Evaluation of `stepOpt2Y2`. -/
@[simp, grind =]
theorem stepOpt2Y2_apply (t : ℕ) (b : Bool) :
    stepOpt2Y2 t b = match t with | 0 => 4 | 1 => 0 | _ => -1 := by
  cases t with | zero => rfl | succ t => cases t <;> rfl

/-- Player 1 `X1` process `(0, 10, ...)` for `T = 1` strict-payoff counterexamples. -/
def strict1X1 : ℕ → Bool → ℝ
  | 0, _ => 0
  | _, _ => 10

/-- Evaluation of `strict1X1`. -/
@[simp, grind =]
theorem strict1X1_apply (t : ℕ) (b : Bool) :
    strict1X1 t b = if t = 0 then 0 else 10 := by
  cases t <;> rfl

/-- Player 1 `Y1` process `(-1, 0, ...)` for `T = 1` strict-payoff counterexamples. -/
def strict1Y1 : ℕ → Bool → ℝ
  | 0, _ => -1
  | _, _ => 0

/-- Evaluation of `strict1Y1`. -/
@[simp, grind =]
theorem strict1Y1_apply (t : ℕ) (b : Bool) :
    strict1Y1 t b = if t = 0 then -1 else 0 := by
  cases t <;> rfl

/-- Player 2 `X2` process `(10, 0, ...)` for `T = 1` strict-payoff counterexamples. -/
def strict1X2 : ℕ → Bool → ℝ
  | 0, _ => 10
  | _, _ => 0

/-- Evaluation of `strict1X2`. -/
@[simp, grind =]
theorem strict1X2_apply (t : ℕ) (b : Bool) :
    strict1X2 t b = if t = 0 then 10 else 0 := by
  cases t <;> rfl

/-- Player 2 `Y2` process `(0, -1, ...)` for `T = 1` strict-payoff counterexamples. -/
def strict1Y2 : ℕ → Bool → ℝ
  | 0, _ => 0
  | _, _ => -1

/-- Evaluation of `strict1Y2`. -/
@[simp, grind =]
theorem strict1Y2_apply (t : ℕ) (b : Bool) :
    strict1Y2 t b = if t = 0 then 0 else -1 := by
  cases t <;> rfl

/-- Player 2 `X2` process `(5, 4, 0, ...)` for `T = 2` Hamadene and equilibrium counterexamples. -/
def hamadeneX2 : ℕ → Bool → ℝ
  | 0, _ => 5
  | 1, _ => 4
  | _, _ => 0

/-- Evaluation of `hamadeneX2`. -/
@[simp, grind =]
theorem hamadeneX2_apply (t : ℕ) (b : Bool) :
    hamadeneX2 t b = match t with | 0 => 5 | 1 => 4 | _ => 0 := by
  cases t with | zero => rfl | succ t => cases t <;> rfl

/-- Player 2 `Y2` process `(0, 100, 0, ...)` for `T = 2` Hamadene and equilibrium
counterexamples. -/
def hamadeneY2 : ℕ → Bool → ℝ
  | 1, _ => 100
  | _, _ => 0

/-- Evaluation of `hamadeneY2`. -/
@[simp, grind =]
theorem hamadeneY2_apply (t : ℕ) (b : Bool) :
    hamadeneY2 t b = if t = 1 then 100 else 0 := by
  cases t with | zero => rfl | succ t => cases t <;> rfl

/-- Player 1 `X1` process for the `cor: equivalence` and `eq: nu*` counterexample. -/
def equivX1 : ℕ → Bool → ℝ
  | 1, b => if b then 2 else 0
  | 2, b => if b then 0 else 10
  | 3, b => if b then 5 else 0
  | _, _ => 0

/-- Evaluation of `equivX1`. -/
@[simp, grind =]
theorem equivX1_apply (t : ℕ) (b : Bool) :
    equivX1 t b = match t with
      | 1 => (if b then 2 else 0) | 2 => (if b then 0 else 10)
      | 3 => (if b then 5 else 0) | _ => 0 := by
  cases t with
  | zero => rfl
  | succ t => cases t with
    | zero => rfl
    | succ t => cases t with | zero => rfl | succ t => cases t <;> rfl

/-- Player 2 `X2` process `(10, 5, 4, 0, ...)` for the `cor: equivalence` counterexample. -/
def equivX2 : ℕ → Bool → ℝ
  | 0, _ => 10
  | 1, _ => 5
  | 2, _ => 4
  | _, _ => 0

/-- Evaluation of `equivX2`. -/
@[simp, grind =]
theorem equivX2_apply (t : ℕ) (b : Bool) :
    equivX2 t b = match t with | 0 => 10 | 1 => 5 | 2 => 4 | _ => 0 := by
  cases t with
  | zero => rfl
  | succ t => cases t with | zero => rfl | succ t => cases t <;> rfl

/-- Player 2 `Y2` process `(0, 0, 100, 0, ...)` for the `cor: equivalence` counterexample. -/
def equivY2 : ℕ → Bool → ℝ
  | 2, _ => 100
  | _, _ => 0

/-- Evaluation of `equivY2`. -/
@[simp, grind =]
theorem equivY2_apply (t : ℕ) (b : Bool) :
    equivY2 t b = if t = 2 then 100 else 0 := by
  cases t with
  | zero => rfl
  | succ t => cases t with | zero => rfl | succ t => cases t <;> rfl

end CounterexampleProcesses

end Papers.arxiv_2112_06527
