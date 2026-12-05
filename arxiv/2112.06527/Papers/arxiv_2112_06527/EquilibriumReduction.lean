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

public import Papers.arxiv_2112_06527.BestResponse
public import Papers.arxiv_2112_06527.RecursiveConstruction

import TauCeti.Probability.Process.StoppedValue

/-!
# Equilibrium Reduction and $\widetilde{\nu}_{n+1}$ Characterization

This module formalizes the two remaining sound results from Section 2 of `arXiv:2112.06527`
(`main.tex`): the almost-sure identification
$\widetilde{\nu}_{n+1} = \theta_{n+1} \wedge \tau_n$ (`\eqref{eq: tilde nu}`), proved both for
arbitrary realizations of `IsGameRecursion` and for the canonical sequences, and the
$\Gamma_\epsilon$ Nash equilibrium reduction (`Lemma \ref{lemma: auxilary}`) under
$X^1_t \ge Y^1_t$.

## Main declarations

* `Papers.arxiv_2112_06527.tilde_nu_ae_eq_theta_min_tau_of_spec`:
  `\eqref{eq: tilde nu}` for any specification satisfying `IsGameRecursion`.
* `Papers.arxiv_2112_06527.tilde_nu_ae_eq_theta_min_tau`:
  `\eqref{eq: tilde nu}` for the canonical sequences `nuTilde`, `thetaSeq`, and `tauSeq`.
* `Papers.arxiv_2112_06527.lemma_auxiliary_gamma_eps`:
  `Lemma \ref{lemma: auxilary}`, reducing Nash equilibria of $\Gamma$ under $X^1_t \ge Y^1_t$
  to Nash equilibria of $\Gamma_\epsilon$ ($\epsilon > 0$).

## Source correspondence

* `\eqref{eq: tilde nu}` (`main.tex:212-215`):
  `tilde_nu_ae_eq_theta_min_tau_of_spec`, `tilde_nu_ae_eq_theta_min_tau`.
* `Lemma \ref{lemma: auxilary}` (`main.tex:233-240, 464-469`):
  `lemma_auxiliary_gamma_eps`.

## Formalization Notes

None in these results; downstream equilibrium claims citing them fail in `RefutedClaims.lean`.
-/

public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2112_06527

section TildeNuIdentity

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma min_hittingTime_le_of_imp {α β : Type*} {T : ℕ}
    {A₁ B₁ : ℕ → Ω → α} {A₂ B₂ : ℕ → Ω → β} {τ : Ω → WithTop ℕ} {ω : Ω}
    (hτ : τ ω ≤ (T : WithTop ℕ))
    (himp : ∀ t < T, (t : WithTop ℕ) < τ ω → A₁ t ω = B₁ t ω → A₂ t ω = B₂ t ω) :
    min (hittingTime T A₂ B₂ ω) (τ ω) ≤ min (hittingTime T A₁ B₁ ω) (τ ω) := by
  by_cases hle : τ ω ≤ hittingTime T A₁ B₁ ω
  · rw [min_eq_right hle]
    exact min_le_right _ _
  · have hlt : hittingTime T A₁ B₁ ω < τ ω := lt_of_not_ge hle
    have hlt_T : hittingTime T A₁ B₁ ω < (T : WithTop ℕ) := lt_of_lt_of_le hlt hτ
    obtain ⟨k, hk0⟩ := WithTop.ne_top_iff_exists.mp (lt_of_lt_of_le hlt_T le_top).ne
    have hk : (k : WithTop ℕ) = hittingTime T A₁ B₁ ω := (Nat.cast_withTop k).trans hk0
    have hk_lt : (k : WithTop ℕ) < τ ω := by rwa [hk]
    have hkT : k < T := Nat.cast_lt.mp (by rwa [hk])
    obtain ⟨t, ht, hAB₁⟩ := hittingTime_le_iff.mp hk.symm.le
    have ht_le : t ≤ k := (le_min_iff.mp ht).1
    have htT : t < T := lt_of_le_of_lt ht_le hkT
    have ht_lt : (t : WithTop ℕ) < τ ω :=
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht_le) hk_lt
    have hAB₂ : A₂ t ω = B₂ t ω := himp t htT ht_lt hAB₁
    have hhit₂ : hittingTime T A₂ B₂ ω ≤ (k : WithTop ℕ) :=
      hittingTime_le_iff.mpr ⟨t, ht, hAB₂⟩
    rw [min_eq_left hlt.le, ← hk]
    exact (min_le_left _ _).trans hhit₂

private lemma min_hittingTime_eq_of_iff_lt {α β : Type*} {T : ℕ}
    {A₁ B₁ : ℕ → Ω → α} {A₂ B₂ : ℕ → Ω → β} {τ : Ω → WithTop ℕ} {ω : Ω}
    (hτ : τ ω ≤ (T : WithTop ℕ))
    (hiff : ∀ t < T, (t : WithTop ℕ) < τ ω → (A₁ t ω = B₁ t ω ↔ A₂ t ω = B₂ t ω)) :
    min (hittingTime T A₁ B₁ ω) (τ ω) = min (hittingTime T A₂ B₂ ω) (τ ω) :=
  le_antisymm
    (min_hittingTime_le_of_imp hτ fun t ht hlt h ↦ (hiff t ht hlt).mpr h)
    (min_hittingTime_le_of_imp hτ fun t ht hlt h ↦ (hiff t ht hlt).mp h)

/-- Almost-sure identity $\widetilde{\nu}_{n+1} = \theta_{n+1} \wedge \tau_n$ for any
realization of `IsGameRecursion`. -/
theorem tilde_nu_ae_eq_theta_min_tau_of_spec {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ 𝒢 : Filtration ℕ m0} {T : ℕ}
    {X1 Y1 X2 Y2 : ℕ → Ω → ℝ} {W1 W2 : ℕ → ℕ → Ω → ℝ}
    {τTilde τ νTilde ν θ : ℕ → Ω → WithTop ℕ} {V : ℕ → ℕ → Ω → EReal}
    (hX2 : IsClassD P 𝒢 T X2) (hY2 : IsClassD P 𝒢 T Y2)
    (hrec : IsGameRecursion P ℱ 𝒢 T X1 Y1 X2 Y2 W1 W2 τTilde τ νTilde ν θ V)
    {n : ℕ} (hn : 1 ≤ n) :
    νTilde (n + 1) =ᵐ[P] fun ω ↦ min (θ (n + 1) ω) (τ n ω) := by
  obtain ⟨_, _, hτm_all, _, hW2_all, hV_all, hstep_all⟩ := isGameRecursion_iff.mp hrec
  have hτm : Measurable[m0] (τ n) := hτm_all n hn
  have hτm' : ∀ s : ℕ, MeasurableSet[m0] {ω | τ n ω ≤ (s : WithTop ℕ)} :=
    fun s ↦ measurableSet_le hτm measurable_const
  have hτ_le : ∀ ω, τ n ω ≤ (T : WithTop ℕ) := fun ω ↦ (hrec.tau_nu_le hn ω).1
  obtain ⟨_, _, hνTilde_eq, _, hθ_eq⟩ := hstep_all n hn
  have h_equiv_t : ∀ t ∈ Finset.range T,
      ∀ᵐ ω ∂P, (t : WithTop ℕ) < τ n ω →
        (W2 n t ω = X2 t ω ↔ V n t ω = (X2 t ω : EReal)) := by
    intro t ht_mem
    have ht : t < T := Finset.mem_range.mp ht_mem
    let 𝒢τ := enlargedFiltration 𝒢 (τ n) hτm'
    let s_gt := {ω | (t : WithTop ℕ) < τ n ω}
    let s_le := {ω | τ n ω ≤ (t : WithTop ℕ)}
    obtain ⟨_, _, _, hess_decomp⟩ :=
      thm_best_response_player2_of_measurable ht hX2 hY2 hτm' (ae_of_all P hτ_le)
    have hW2_ess := (hW2_all n hn t ht.le hτm').2
    have hP2_ess : IsFamilyEssSup (P.trim (𝒢τ.le t))
        {U : Ω → ℝ | ∃ σ, IsGameStoppingTime P 𝒢τ t T σ ∧
          U = P[payoff2 X2 Y2 (τ n) σ | 𝒢τ t]}
        (familyEssSup (P.trim (𝒢τ.le t))
          {U : Ω → ℝ | ∃ σ, IsGameStoppingTime P 𝒢τ t T σ ∧
            U = P[payoff2 X2 Y2 (τ n) σ | 𝒢τ t]}) := by
      rw [← player2Value_def P 𝒢 T X2 Y2 (τ n) hτm' t]
      exact isFamilyEssSup_player2Value hX2 hY2 (ae_of_all P hτ_le) ht.le
    have hW2_eq_essGτ : W2 n t =ᵐ[P]
        familyEssSup (P.trim (𝒢τ.le t))
          {U : Ω → ℝ | ∃ σ, IsGameStoppingTime P 𝒢τ t T σ ∧
            U = P[payoff2 X2 Y2 (τ n) σ | 𝒢τ t]} :=
      ae_eq_of_ae_eq_trim (hW2_ess.ae_eq hP2_ess)
    have hW2_decomp : W2 n t =ᵐ[P] fun ω ↦
        s_le.indicator (stoppedValue Y2 (τ n)) ω +
          s_gt.indicator (familyEssSup ((P[|s_gt]).trim (𝒢.le t))
            {U : Ω → ℝ | ∃ σ, IsGameStoppingTime P 𝒢 t T σ ∧
              U = (P[|s_gt])[payoff2 X2 Y2 (τ n) σ | 𝒢 t]}) ω :=
      hW2_eq_essGτ.trans hess_decomp
    by_cases hPs : P s_gt = 0
    · have h_not_gt : ∀ᵐ ω ∂P, ω ∉ s_gt := by
        rw [ae_iff, show {a | ¬ a ∉ s_gt} = s_gt from by ext _; simp]
        exact hPs
      filter_upwards [h_not_gt] with ω hω hgt
      exact absurd hgt hω
    · have hpos : 0 < P s_gt := pos_iff_ne_zero.mpr hPs
      obtain ⟨hV_ess, hV_coe⟩ := (hV_all n hn t ht.le).2.1 hpos
      have hcondV_ess := isFamilyEssSup_condValueV_of_pos hX2 hY2 hτm
        (ae_of_all P hτ_le) ht.le hpos
      have hcondV_eq : (fun ω ↦ (condValueV P 𝒢 T X2 Y2 (τ n) t ω).toReal) =
          familyEssSup ((P[|s_gt]).trim (𝒢.le t))
            {U : Ω → ℝ | ∃ σ, IsGameStoppingTime P 𝒢 t T σ ∧
              U = (P[|s_gt])[payoff2 X2 Y2 (τ n) σ | 𝒢 t]} :=
        funext fun ω ↦ by rw [condValueV_of_pos hpos, EReal.toReal_coe]
      rw [hcondV_eq] at hcondV_ess
      have hV_eq_essG_Q : (fun ω ↦ (V n t ω).toReal) =ᵐ[P[|s_gt]]
          familyEssSup ((P[|s_gt]).trim (𝒢.le t))
            {U : Ω → ℝ | ∃ σ, IsGameStoppingTime P 𝒢 t T σ ∧
              U = (P[|s_gt])[payoff2 X2 Y2 (τ n) σ | 𝒢 t]} :=
        ae_eq_of_ae_eq_trim (hV_ess.ae_eq hcondV_ess)
      have hP_ne_top : P s_gt ≠ ⊤ := measure_ne_top P s_gt
      have hinv_ne_zero : (P s_gt)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hP_ne_top
      have hrestrict_eq : (fun ω ↦ (V n t ω).toReal) =ᵐ[P.restrict s_gt]
          familyEssSup ((P[|s_gt]).trim (𝒢.le t))
            {U : Ω → ℝ | ∃ σ, IsGameStoppingTime P 𝒢 t T σ ∧
              U = (P[|s_gt])[payoff2 X2 Y2 (τ n) σ | 𝒢 t]} := by
        rw [Filter.EventuallyEq, ae_iff, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
          mul_eq_zero, or_iff_right hinv_ne_zero] at hV_eq_essG_Q
        exact ae_iff.mpr hV_eq_essG_Q
      have hs_gt_meas : MeasurableSet s_gt :=
        (𝒢τ.le t) _ (measurableSet_enlargedFiltration_gt 𝒢 (τ n) hτm' t)
      have hV_on_sgt : ∀ᵐ ω ∂P, ω ∈ s_gt →
          (V n t ω).toReal = familyEssSup ((P[|s_gt]).trim (𝒢.le t))
            {U : Ω → ℝ | ∃ σ, IsGameStoppingTime P 𝒢 t T σ ∧
              U = (P[|s_gt])[payoff2 X2 Y2 (τ n) σ | 𝒢 t]} ω :=
        (ae_restrict_iff' hs_gt_meas).mp hrestrict_eq
      filter_upwards [hW2_decomp, hV_on_sgt] with ω hW_ω hV_ω hgt
      have hmem : ω ∈ s_gt := hgt
      have hnotle : ω ∉ s_le := by simpa [s_le] using not_le.mpr hgt
      have hW_eq_essG : W2 n t ω = familyEssSup ((P[|s_gt]).trim (𝒢.le t))
          {U : Ω → ℝ | ∃ σ, IsGameStoppingTime P 𝒢 t T σ ∧
            U = (P[|s_gt])[payoff2 X2 Y2 (τ n) σ | 𝒢 t]} ω := by
        rwa [Set.indicator_of_notMem hnotle, Set.indicator_of_mem hmem, zero_add] at hW_ω
      have hV_eq_W2 : V n t ω = (W2 n t ω : EReal) := by
        rw [hV_coe ω, hV_ω hmem, hW_eq_essG]
      rw [hV_eq_W2, EReal.coe_eq_coe_iff]
  have h_all : ∀ᵐ ω ∂P, ∀ t ∈ Finset.range T, (t : WithTop ℕ) < τ n ω →
      (W2 n t ω = X2 t ω ↔ V n t ω = (X2 t ω : EReal)) :=
    (Finset.eventually_all (Finset.range T)).mpr h_equiv_t
  filter_upwards [h_all] with ω hω
  rw [hνTilde_eq, hθ_eq]
  dsimp only
  rw [min_assoc, min_eq_right (hτ_le ω)]
  exact min_hittingTime_eq_of_iff_lt (hτ_le ω) fun t ht ↦ hω t (Finset.mem_range.mpr ht)

/-- Almost-sure identity $\widetilde{\nu}_{n+1} = \theta_{n+1} \wedge \tau_n$ for the
canonical recursive sequences. -/
theorem tilde_nu_ae_eq_theta_min_tau {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ 𝒢 : Filtration ℕ m0} {T : ℕ}
    {X1 Y1 X2 Y2 : ℕ → Ω → ℝ}
    (hX1 : IsClassD P ℱ T X1) (hY1 : IsClassD P ℱ T Y1)
    (hX2 : IsClassD P 𝒢 T X2) (hY2 : IsClassD P 𝒢 T Y2)
    {n : ℕ} (hn : 1 ≤ n) :
    nuTilde P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 1) =ᵐ[P]
      fun ω ↦ min (thetaSeq P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 1) ω)
        (tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n ω) :=
  tilde_nu_ae_eq_theta_min_tau_of_spec hX2 hY2
    (isGameRecursion_canonical hX1 hY1 hX2 hY2) hn

end TildeNuIdentity

section GammaEpsReduction

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma isGameStoppingTime_clamp_mono {P : Measure Ω} {ℱ 𝒢 : Filtration ℕ m0} {T : ℕ}
    (h𝒢ℱ : ∀ t ≤ T, 𝒢 t ≤ ℱ t) {ν : Ω → WithTop ℕ} (hν : IsGameStoppingTime P 𝒢 0 T ν) :
    IsGameStoppingTime P ℱ 0 T (clampStoppingTime 0 T ν) := by
  refine isGameStoppingTime_iff.mpr ⟨fun k ↦ ?_, ae_of_all P fun ω ↦ ?_⟩
  · change MeasurableSet[ℱ k] {ω | clampStoppingTime 0 T ν ω ≤ (k : WithTop ℕ)}
    rcases lt_or_ge k T with hkT | hTk
    · have heq : {ω | clampStoppingTime 0 T ν ω ≤ (k : WithTop ℕ)} =
          {ω | ν ω ≤ (k : WithTop ℕ)} := by
        ext ω
        have h0k : ((0 : ℕ) : WithTop ℕ) ≤ (k : WithTop ℕ) :=
          WithTop.coe_le_coe.mpr (Nat.zero_le k)
        have hnotTk : ¬ (T : WithTop ℕ) ≤ (k : WithTop ℕ) :=
          not_le_of_gt (WithTop.coe_lt_coe.mpr hkT)
        simp only [Set.mem_ofPred_eq, clampStoppingTime_apply, min_le_iff, max_le_iff,
          h0k, and_true, hnotTk, or_false]
      rw [heq]
      exact h𝒢ℱ k hkT.le _ (hν.isStoppingTime k)
    · have huniv : {ω | clampStoppingTime 0 T ν ω ≤ (k : WithTop ℕ)} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, clampStoppingTime_apply]
        exact (min_le_right _ _).trans (WithTop.coe_le_coe.mpr hTk)
      rw [huniv]
      exact @MeasurableSet.univ Ω (ℱ k)
  · rw [clampStoppingTime_apply]
    exact ⟨le_min (le_max_right _ _) (WithTop.coe_le_coe.mpr (Nat.zero_le T)),
      min_le_right _ _⟩

/-- $\Gamma_\epsilon$ equilibrium reduction: if $Y^1_t \le X^1_t$ $P$-a.s. for all $t \le T$
and $\epsilon > 0$, then every pure-strategy Nash equilibrium $(\tau_0, \nu_0)$ in the perturbed
game $\Gamma_\epsilon$ (with Player 1 payoff process $X^1 + \epsilon$) is also a pure-strategy
Nash equilibrium in $\Gamma$. -/
theorem lemma_auxiliary_gamma_eps {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ 𝒢 : Filtration ℕ m0} {T : ℕ}
    (h𝒢ℱ : ∀ t ≤ T, 𝒢 t ≤ ℱ t)
    {X1 Y1 X2 Y2 : ℕ → Ω → ℝ} (hX1 : IsClassD P ℱ T X1) (hY1 : IsClassD P ℱ T Y1)
    (hXY : ∀ t ≤ T, ∀ᵐ ω ∂P, Y1 t ω ≤ X1 t ω)
    {ε : ℝ} (hε : 0 < ε) {τ0 ν0 : Ω → WithTop ℕ}
    (heq : IsNashEquilibrium P ℱ 𝒢 T (fun t ω ↦ X1 t ω + ε) Y1 X2 Y2 τ0 ν0) :
    IsNashEquilibrium P ℱ 𝒢 T X1 Y1 X2 Y2 τ0 ν0 := by
  obtain ⟨hτ0, hν0, hJ1_eps, hJ2⟩ := isNashEquilibrium_iff.mp heq
  let X1ε : ℕ → Ω → ℝ := fun t ω ↦ X1 t ω + ε
  have hX1ε : IsClassD P ℱ T X1ε := hX1.add_const ε
  let ν0' : Ω → WithTop ℕ := clampStoppingTime 0 T ν0
  have hν0'_game : IsGameStoppingTime P ℱ 0 T ν0' := isGameStoppingTime_clamp_mono h𝒢ℱ hν0
  have hν0'_ae : ν0' =ᵐ[P] ν0 := clampStoppingTime_ae_eq hν0
  have hXY_all : ∀ᵐ ω ∂P, ∀ t ≤ T, Y1 t ω ≤ X1 t ω := by
    have hfin := (Finset.eventually_all (Finset.range (T + 1))).mpr
      fun t ht ↦ hXY t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
    filter_upwards [hfin] with ω hω t ht
    exact hω t (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
  let σ : Ω → WithTop ℕ := fun ω ↦ min (τ0 ω) (ν0' ω)
  have hσ_game : IsGameStoppingTime P ℱ 0 T σ := hτ0.min hν0'_game
  let diff : Ω → ℝ := fun ω ↦ payoff1 X1ε Y1 σ ν0 ω - payoff1 X1ε Y1 τ0 ν0 ω
  have hdiff_nonneg : 0 ≤ᵐ[P] diff := by
    filter_upwards [hν0'_ae, hν0.ae_le, hXY_all] with ω hν'_eq hνT hXY_ω
    dsimp only [diff, Pi.zero_apply]
    by_cases hle : τ0 ω ≤ ν0 ω
    · have hσ_eq : σ ω = τ0 ω := by simp only [σ, hν'_eq, min_eq_left hle]
      have h_eq : payoff1 X1ε Y1 σ ν0 ω = payoff1 X1ε Y1 τ0 ν0 ω := by
        simp only [payoff1_apply, stoppedValue, hσ_eq]
      rw [h_eq, sub_self]
    · have hgt : ν0 ω < τ0 ω := lt_of_not_ge hle
      have hσ_eq : σ ω = ν0 ω := by simp only [σ, hν'_eq, min_eq_right hgt.le]
      obtain ⟨k, hk⟩ :=
        WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hνT)
      have hkT : k ≤ T := WithTop.coe_le_coe.mp (hk.symm ▸ hνT)
      have h1 : payoff1 X1ε Y1 σ ν0 ω = X1 k ω + ε := by
        rw [payoff1_apply, ite_eq_left_iff.mpr fun h ↦ absurd hσ_eq.le h,
          stoppedValue_of_eq (hσ_eq.trans hk.symm)]
      have h2 : payoff1 X1ε Y1 τ0 ν0 ω = Y1 k ω := by
        rw [payoff1_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hle, stoppedValue_of_eq hk.symm]
      rw [h1, h2]
      have hYX := hXY_ω k hkT
      linarith
  have hdiff_int : Integrable diff P :=
    (integrable_payoff1 hX1ε hY1 hσ_game hν0).sub (integrable_payoff1 hX1ε hY1 hτ0 hν0)
  have hint_nonneg : 0 ≤ ∫ ω, diff ω ∂P := integral_nonneg_of_ae hdiff_nonneg
  have hint_nonpos : ∫ ω, diff ω ∂P ≤ 0 := by
    dsimp only [diff]
    rw [integral_sub (integrable_payoff1 hX1ε hY1 hσ_game hν0)
      (integrable_payoff1 hX1ε hY1 hτ0 hν0),
      ← expectedUtility1_def P X1ε Y1 σ ν0, ← expectedUtility1_def P X1ε Y1 τ0 ν0]
    exact sub_nonpos.mpr (hJ1_eps σ hσ_game)
  have hdiff_zero : diff =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).mp
      (le_antisymm hint_nonpos hint_nonneg)
  have hτ0_le_ν0 : ∀ᵐ ω ∂P, τ0 ω ≤ ν0 ω := by
    filter_upwards [hdiff_zero, hν0'_ae, hν0.ae_le, hXY_all]
      with ω hdiff0 hν'_eq hνT hXY_ω
    by_contra hle
    have hgt : ν0 ω < τ0 ω := lt_of_not_ge hle
    have hσ_eq : σ ω = ν0 ω := by simp only [σ, hν'_eq, min_eq_right hgt.le]
    obtain ⟨k, hk⟩ :=
      WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hνT)
    have hkT : k ≤ T := WithTop.coe_le_coe.mp (hk.symm ▸ hνT)
    have h1 : payoff1 X1ε Y1 σ ν0 ω = X1 k ω + ε := by
      rw [payoff1_apply, ite_eq_left_iff.mpr fun h ↦ absurd hσ_eq.le h,
        stoppedValue_of_eq (hσ_eq.trans hk.symm)]
    have h2 : payoff1 X1ε Y1 τ0 ν0 ω = Y1 k ω := by
      rw [payoff1_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hle, stoppedValue_of_eq hk.symm]
    have hdiff_val : diff ω = X1 k ω + ε - Y1 k ω := by dsimp only [diff]; rw [h1, h2]
    have hdiff_eq0 : diff ω = 0 := hdiff0
    have hYX := hXY_ω k hkT
    linarith
  have hpayoff_add : ∀ {ρ : Ω → WithTop ℕ}, (∀ᵐ ω ∂P, ρ ω ≤ ν0 ω) →
      payoff1 X1ε Y1 ρ ν0 =ᵐ[P] fun ω ↦ payoff1 X1 Y1 ρ ν0 ω + ε := by
    intro ρ hρ_le
    filter_upwards [hρ_le, hν0.ae_le] with ω hle hνT
    have hρT : ρ ω ≤ (T : WithTop ℕ) := hle.trans hνT
    obtain ⟨k, hk⟩ :=
      WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hρT)
    simp only [payoff1_apply, hle, ↓reduceIte, stoppedValue_of_eq hk.symm, X1ε]
  refine isNashEquilibrium_iff.mpr ⟨hτ0, hν0, fun τ hτ ↦ ?_, hJ2⟩
  let τ' : Ω → WithTop ℕ := fun ω ↦ min (τ ω) (ν0' ω)
  have hτ'_game : IsGameStoppingTime P ℱ 0 T τ' := hτ.min hν0'_game
  have hτ'_le_ν0 : ∀ᵐ ω ∂P, τ' ω ≤ ν0 ω := by
    filter_upwards [hν0'_ae] with ω hν'_eq
    exact (min_le_right _ _).trans hν'_eq.le
  have hpay_mono : payoff1 X1 Y1 τ ν0 ≤ᵐ[P] payoff1 X1 Y1 τ' ν0 := by
    filter_upwards [hν0'_ae, hν0.ae_le, hXY_all] with ω hν'_eq hνT hXY_ω
    by_cases hle : τ ω ≤ ν0 ω
    · have hτ'_eq : τ' ω = τ ω := by simp only [τ', hν'_eq, min_eq_left hle]
      have h_eq : payoff1 X1 Y1 τ ν0 ω = payoff1 X1 Y1 τ' ν0 ω := by
        simp only [payoff1_apply, stoppedValue, hτ'_eq]
      exact h_eq.le
    · have hgt : ν0 ω < τ ω := lt_of_not_ge hle
      have hτ'_eq : τ' ω = ν0 ω := by simp only [τ', hν'_eq, min_eq_right hgt.le]
      obtain ⟨k, hk⟩ :=
        WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hνT)
      have hkT : k ≤ T := WithTop.coe_le_coe.mp (hk.symm ▸ hνT)
      have h1 : payoff1 X1 Y1 τ ν0 ω = Y1 k ω := by
        rw [payoff1_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hle, stoppedValue_of_eq hk.symm]
      have h2 : payoff1 X1 Y1 τ' ν0 ω = X1 k ω := by
        rw [payoff1_apply, ite_eq_left_iff.mpr fun h ↦ absurd hτ'_eq.le h,
          stoppedValue_of_eq (hτ'_eq.trans hk.symm)]
      rw [h1, h2]
      exact hXY_ω k hkT
  have hJ1_tau_le : expectedUtility1 P X1 Y1 τ ν0 ≤ expectedUtility1 P X1 Y1 τ' ν0 := by
    rw [expectedUtility1_def, expectedUtility1_def]
    exact integral_mono_ae (integrable_payoff1 hX1 hY1 hτ hν0)
      (integrable_payoff1 hX1 hY1 hτ'_game hν0) hpay_mono
  have hJ1_tau'_shift :
      expectedUtility1 P X1ε Y1 τ' ν0 = expectedUtility1 P X1 Y1 τ' ν0 + ∫ _ : Ω, ε ∂P := by
    rw [expectedUtility1_def, expectedUtility1_def,
      integral_congr_ae (hpayoff_add hτ'_le_ν0),
      integral_add (integrable_payoff1 hX1 hY1 hτ'_game hν0) (integrable_const ε)]
  have hJ1_tau0_shift :
      expectedUtility1 P X1ε Y1 τ0 ν0 = expectedUtility1 P X1 Y1 τ0 ν0 + ∫ _ : Ω, ε ∂P := by
    rw [expectedUtility1_def, expectedUtility1_def,
      integral_congr_ae (hpayoff_add hτ0_le_ν0),
      integral_add (integrable_payoff1 hX1 hY1 hτ0 hν0) (integrable_const ε)]
  have hJ1_eps_cmp := hJ1_eps τ' hτ'_game
  linarith

end GammaEpsReduction

end Papers.arxiv_2112_06527
