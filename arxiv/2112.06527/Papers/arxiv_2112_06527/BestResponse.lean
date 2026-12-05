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

public import Papers.arxiv_2112_06527.EnlargedFiltration

import TauCeti.Probability.Process.StoppedValue

/-!
# Player 2 Best Response and Enlarged-Filtration Decomposition

This module proves Theorem 1 (`\ref{theorem: conditional expectation}`) of `arXiv:2112.06527`
(`main.tex`), establishing both the conditional expectation
decomposition `\eqref{eq: conditional expectations}` with respect to the enlarged filtration
$\mathbb{G}^\tau$ and the existence of a $\mathbb{G}$-stopping time $\hat{\nu}_t \in
\mathcal{T}_t(\mathbb{G})$ attaining the $\mathcal{G}_t^\tau$-essential supremum
`\eqref{eq: ess-sup}`.

## Main declarations

* `Papers.arxiv_2112_06527.condExp_enlargedFiltration_payoff2_of_measurable`: conditional
  expectation decomposition `\eqref{eq: conditional expectations}` assuming only
  `m0`-measurability and a.e. boundedness `τ ≤ T` (reused in the recursive construction).
* `Papers.arxiv_2112_06527.condExp_enlargedFiltration_payoff2`: wrapper of the decomposition for
  `τ` a game stopping time in $\mathcal{T}_0(\mathbb{F})$.
* `Papers.arxiv_2112_06527.thm_best_response_player2_of_measurable`: core best-response theorem
  assuming only `m0`-measurability and a.e. boundedness `τ ≤ T`.
* `Papers.arxiv_2112_06527.thm_best_response_player2`: Theorem 1 (`\ref{theorem: conditional
  expectation}`) for `τ ∈ 𝒯_0(𝔽)`.

## Source correspondence

* `Theorem \ref{theorem: conditional expectation}`, `\eqref{eq: ess-sup}`,
  `\eqref{eq: conditional expectations}` (`main.tex:163-169,
  296-401`): `condExp_enlargedFiltration_payoff2_of_measurable`,
  `condExp_enlargedFiltration_payoff2`, `thm_best_response_player2_of_measurable`, and
  `thm_best_response_player2`.

## Formalization Notes

None.
-/

public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2112_06527

section Helpers

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma isGameStoppingTime_enlargedFiltration {P : Measure Ω} {𝒢 : Filtration ℕ m0}
    {T : ℕ} {τ : Ω → WithTop ℕ}
    (hτm : ∀ s : ℕ, MeasurableSet[m0] {ω | τ ω ≤ (s : WithTop ℕ)})
    (hτ_le : ∀ᵐ ω ∂P, τ ω ≤ (T : WithTop ℕ)) :
    IsGameStoppingTime P (enlargedFiltration 𝒢 τ hτm) 0 T τ :=
  isGameStoppingTime_iff.mpr
    ⟨isStoppingTime_enlargedFiltration 𝒢 τ hτm, hτ_le.mono fun _ hω ↦ ⟨zero_le, hω⟩⟩

private lemma indicator_stoppedValue_le_eq_sum (Y : ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ) (t : ℕ) :
    {ω | τ ω ≤ (t : WithTop ℕ)}.indicator (stoppedValue Y τ) =
      ∑ s ∈ Finset.range (t + 1), {ω | τ ω = (s : WithTop ℕ)}.indicator (Y s) := by
  ext ω
  simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs with hle
  · obtain ⟨s₀, hs₀⟩ :=
      WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    have hs₀_mem : s₀ ∈ Finset.range (t + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (WithTop.coe_le_coe.mp (hs₀ ▸ hle)))
    rw [Finset.sum_eq_single s₀]
    · simp [hs₀.symm, stoppedValue_of_eq hs₀.symm]
    · intro s _ hne
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (WithTop.coe_inj.mp (h.symm.trans hs₀.symm)) hne]
    · intro hnot; exact absurd hs₀_mem hnot
  · symm
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hst : (s : WithTop ℕ) ≤ (t : WithTop ℕ) :=
      WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
    rw [ite_eq_right_iff]
    intro heq
    rw [heq] at hle
    exact absurd hst hle

private lemma stronglyMeasurable_indicator_stoppedValue_le {𝒢 : Filtration ℕ m0} {t : ℕ}
    {Y : ℕ → Ω → ℝ} (hY : StronglyAdapted 𝒢 Y) {τ : Ω → WithTop ℕ}
    (hτm : ∀ s : ℕ, MeasurableSet[m0] {ω | τ ω ≤ (s : WithTop ℕ)}) :
    StronglyMeasurable[enlargedFiltration 𝒢 τ hτm t]
      ({ω | τ ω ≤ (t : WithTop ℕ)}.indicator (stoppedValue Y τ)) := by
  rw [indicator_stoppedValue_le_eq_sum]
  let : MeasurableSpace Ω := enlargedFiltration 𝒢 τ hτm t
  refine Finset.stronglyMeasurable_sum (Finset.range (t + 1)) fun s hs ↦ ?_
  have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hset : MeasurableSet[enlargedFiltration 𝒢 τ hτm t] {ω | τ ω = (s : WithTop ℕ)} :=
    measurableSet_enlargedFiltration_eq 𝒢 τ hτm hst
  have hYs : StronglyMeasurable[enlargedFiltration 𝒢 τ hτm t] (Y s) :=
    ((hY s).mono (𝒢.mono hst)).mono (le_enlargedFiltration 𝒢 τ hτm t)
  exact hYs.indicator hset

private lemma payoff2_ae_le_classD_bound {P : Measure Ω} {T : ℕ} (X2 Y2 : ℕ → Ω → ℝ)
    {τ ν : Ω → WithTop ℕ}
    (hτ_le : ∀ᵐ ω ∂P, τ ω ≤ (T : WithTop ℕ))
    (hν_le : ∀ᵐ ω ∂P, ν ω ≤ (T : WithTop ℕ)) :
    payoff2 X2 Y2 τ ν ≤ᵐ[P] fun ω ↦
      (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ |X2 k ω|) +
      (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ |Y2 k ω|) := by
  filter_upwards [hτ_le, hν_le] with ω hτω hνω
  have hMX_nn :
      0 ≤ (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ |X2 k ω|) :=
    le_trans (abs_nonneg _)
      (Finset.le_sup' (fun k ↦ |X2 k ω|) (Finset.mem_range.mpr (Nat.zero_lt_succ T)))
  have hMY_nn :
      0 ≤ (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ |Y2 k ω|) :=
    le_trans (abs_nonneg _)
      (Finset.le_sup' (fun k ↦ |Y2 k ω|) (Finset.mem_range.mpr (Nat.zero_lt_succ T)))
  rw [payoff2_apply]
  split_ifs
  · obtain ⟨k, hk⟩ :=
      WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hνω)
    have hkT : k ∈ Finset.range (T + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (WithTop.coe_le_coe.mp (hk ▸ hνω)))
    rw [stoppedValue_of_eq hk.symm]
    exact le_add_of_le_of_nonneg
      ((le_abs_self _).trans (Finset.le_sup' (fun j ↦ |X2 j ω|) hkT)) hMY_nn
  · obtain ⟨k, hk⟩ :=
      WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hτω)
    have hkT : k ∈ Finset.range (T + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (WithTop.coe_le_coe.mp (hk ▸ hτω)))
    rw [stoppedValue_of_eq hk.symm]
    exact le_add_of_nonneg_of_le hMX_nn
      ((le_abs_self _).trans (Finset.le_sup' (fun j ↦ |Y2 j ω|) hkT))

private lemma integrable_classD_bound {P : Measure Ω} {𝒢 : Filtration ℕ m0} {T : ℕ}
    {X2 Y2 : ℕ → Ω → ℝ} (hX2 : IsClassD P 𝒢 T X2) (hY2 : IsClassD P 𝒢 T Y2) :
    Integrable (fun ω ↦
      (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ |X2 k ω|) +
      (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ |Y2 k ω|)) P :=
  ((isClassD_def P 𝒢 T X2).mp hX2).2.add ((isClassD_def P 𝒢 T Y2).mp hY2).2

end Helpers

section CondExpDecomposition

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Conditional expectation decomposition for Player 2's payoff with respect to the enlarged
filtration $\mathcal{G}_t^\tau$, assuming only `m0`-measurability of `τ` and `τ ≤ T`
`P`-almost surely. -/
theorem condExp_enlargedFiltration_payoff2_of_measurable {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ m0} {T t : ℕ} {X2 Y2 : ℕ → Ω → ℝ}
    (hX2 : IsClassD P 𝒢 T X2) (hY2 : IsClassD P 𝒢 T Y2)
    {τ : Ω → WithTop ℕ} (hτm : ∀ s : ℕ, MeasurableSet[m0] {ω | τ ω ≤ (s : WithTop ℕ)})
    (hτ_le : ∀ᵐ ω ∂P, τ ω ≤ (T : WithTop ℕ))
    {ν : Ω → WithTop ℕ} (hν : IsGameStoppingTime P (enlargedFiltration 𝒢 τ hτm) t T ν) :
    let 𝒢τ := enlargedFiltration 𝒢 τ hτm
    let s_gt := {ω | (t : WithTop ℕ) < τ ω}
    let s_le := {ω | τ ω ≤ (t : WithTop ℕ)}
    P[payoff2 X2 Y2 τ ν | 𝒢τ t] =ᵐ[P]
      fun ω ↦ s_le.indicator (stoppedValue Y2 τ) ω +
        s_gt.indicator ((P[|s_gt])[payoff2 X2 Y2 τ ν | 𝒢 t]) ω := by
  intro 𝒢τ s_gt s_le
  have hτ_game : IsGameStoppingTime P 𝒢τ 0 T τ :=
    isGameStoppingTime_enlargedFiltration hτm hτ_le
  have hint_payoff : Integrable (payoff2 X2 Y2 τ ν) P :=
    integrable_payoff2 hX2 hY2 hτ_game hν
  let g : Ω → ℝ := (P[|s_gt])[payoff2 X2 Y2 τ ν | 𝒢 t]
  let rhs : Ω → ℝ := fun ω ↦ s_le.indicator (stoppedValue Y2 τ) ω + s_gt.indicator g ω
  have hs_gt_meas_Gτ : MeasurableSet[𝒢τ t] s_gt :=
    measurableSet_enlargedFiltration_gt 𝒢 τ hτm t
  have hs_gt_meas : MeasurableSet s_gt := 𝒢τ.le t _ hs_gt_meas_Gτ
  have hs_le_meas : MeasurableSet s_le := hτm t
  have hrhs_meas : StronglyMeasurable[𝒢τ t] rhs := by
    let : MeasurableSpace Ω := 𝒢τ t
    have h1 : StronglyMeasurable[𝒢τ t] (s_le.indicator (stoppedValue Y2 τ)) :=
      stronglyMeasurable_indicator_stoppedValue_le hY2.stronglyAdapted hτm
    have hg_meas : StronglyMeasurable[𝒢τ t] g :=
      stronglyMeasurable_condExp.mono (le_enlargedFiltration 𝒢 τ hτm t)
    exact h1.add (hg_meas.indicator hs_gt_meas_Gτ)
  have hrhs_aem : AEStronglyMeasurable[𝒢τ t] rhs P := by
    let : MeasurableSpace Ω := 𝒢τ t
    exact hrhs_meas.aestronglyMeasurable
  have hrhs_int : Integrable rhs P := by
    have h1 : Integrable (s_le.indicator (stoppedValue Y2 τ)) P :=
      (stoppedValue_integrable_of_isGameStoppingTime hY2 hτ_game).indicator hs_le_meas
    have h2 : Integrable (s_gt.indicator g) P := by
      by_cases hPs : P s_gt = 0
      · have hae0 : s_gt.indicator g =ᵐ[P] 0 := by
          rw [EventuallyEq, ae_iff]
          refine measure_mono_null (fun ω hω ↦ ?_) hPs
          by_contra hnot
          exact hω (Set.indicator_of_notMem hnot g)
        exact (integrable_zero _ _ _).congr hae0.symm
      · have hint_g_cond : Integrable g (P[|s_gt]) := integrable_condExp
        have hP_ne_top : P s_gt ≠ ⊤ := measure_ne_top P s_gt
        have hinv_ne_zero : (P s_gt)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hP_ne_top
        have hinv_ne_top : (P s_gt)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hPs
        have hint_on : IntegrableOn g s_gt P :=
          (integrable_smul_measure hinv_ne_zero hinv_ne_top).mp hint_g_cond
        exact (integrable_indicator_iff hs_gt_meas).mpr hint_on
    exact h1.add h2
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝒢τ.le t) hint_payoff
    (fun A _ _ ↦ hrhs_int.integrableOn) ?_ hrhs_aem).symm
  intro A hA _
  obtain ⟨A0, hA0, As, hAs, hA_eq⟩ :=
    (measurableSet_enlargedFiltration_iff 𝒢 τ hτm t A).mp hA
  have hA_eq' : A = (s_gt ∩ A0) ∪
      ⋃ s ∈ Finset.range (t + 1), ({ω | τ ω = (s : WithTop ℕ)} ∩ As s) := by
    rw [hA_eq]
    congr 1
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_range,
      Nat.lt_succ_iff, exists_prop]
  have hE0_meas : MeasurableSet (s_gt ∩ A0) := hs_gt_meas.inter (𝒢.le t _ hA0)
  have hEs_meas : ∀ s ∈ Finset.range (t + 1),
      MeasurableSet ({ω | τ ω = (s : WithTop ℕ)} ∩ As s) := fun s hs ↦
    (𝒢τ.le t _ (measurableSet_enlargedFiltration_eq 𝒢 τ hτm
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))).inter
      (𝒢.le t _ (hAs s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))))
  have hU_meas :
      MeasurableSet (⋃ s ∈ Finset.range (t + 1), ({ω | τ ω = (s : WithTop ℕ)} ∩ As s)) :=
    Finset.measurableSet_biUnion (Finset.range (t + 1)) hEs_meas
  have hdisj_top : Disjoint (s_gt ∩ A0)
      (⋃ s ∈ Finset.range (t + 1), ({ω | τ ω = (s : WithTop ℕ)} ∩ As s)) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_range,
      Nat.lt_succ_iff, exists_prop] at h1 h2
    rcases h2 with ⟨s, hs, hτs, _⟩
    have hgt : (t : WithTop ℕ) < (s : WithTop ℕ) := hτs ▸ h1.1
    exact absurd hgt (not_lt_of_ge (WithTop.coe_le_coe.mpr hs))
  have hdisj_pair : (↑(Finset.range (t + 1)) : Set ℕ).Pairwise
      (Function.onFun Disjoint fun s ↦ {ω | τ ω = (s : WithTop ℕ)} ∩ As s) := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (WithTop.coe_inj.mp (h1.1.symm.trans h2.1))
  have hsplit : ∀ f : Ω → ℝ, Integrable f P →
      ∫ ω in A, f ω ∂P = (∫ ω in s_gt ∩ A0, f ω ∂P) +
        ∑ s ∈ Finset.range (t + 1),
          ∫ ω in ({ω | τ ω = (s : WithTop ℕ)} ∩ As s), f ω ∂P := by
    intro f hf
    rw [hA_eq', setIntegral_union hdisj_top hU_meas hf.integrableOn hf.integrableOn,
      integral_biUnion_finset (Finset.range (t + 1)) hEs_meas hdisj_pair
        fun _ _ ↦ hf.integrableOn]
  rw [hsplit rhs hrhs_int, hsplit (payoff2 X2 Y2 τ ν) hint_payoff]
  congr 1
  · by_cases hPs : P s_gt = 0
    · have h0 : P (s_gt ∩ A0) = 0 := measure_mono_null Set.inter_subset_left hPs
      rw [setIntegral_measure_zero _ h0, setIntegral_measure_zero _ h0]
    · have hrhs_g : ∫ ω in s_gt ∩ A0, rhs ω ∂P = ∫ ω in s_gt ∩ A0, g ω ∂P := by
        refine setIntegral_congr_ae hE0_meas (ae_of_all P fun ω ⟨hgt, _⟩ ↦ ?_)
        have hnotle : ω ∉ s_le := by simpa [s_le] using not_le.mpr hgt
        simp only [rhs, Set.indicator_of_notMem hnotle, Set.indicator_of_mem hgt, zero_add]
      rw [hrhs_g]
      have hP_ne_top : P s_gt ≠ ⊤ := measure_ne_top P s_gt
      have hrestrict_eq : P.restrict (s_gt ∩ A0) = P s_gt • (P[|s_gt]).restrict A0 := by
        rw [ProbabilityTheory.cond, Measure.restrict_smul,
          Measure.restrict_restrict (𝒢.le t _ hA0), Set.inter_comm A0 s_gt, smul_smul,
          ENNReal.mul_inv_cancel hPs hP_ne_top, one_smul]
      have hscale : ∀ f : Ω → ℝ,
          ∫ ω in s_gt ∩ A0, f ω ∂P = (P s_gt).toReal • ∫ ω in A0, f ω ∂(P[|s_gt]) := by
        intro f
        rw [hrestrict_eq, integral_smul_measure]
      rw [hscale g, hscale (payoff2 X2 Y2 τ ν)]
      have hint_payoff_cond : Integrable (payoff2 X2 Y2 τ ν) (P[|s_gt]) :=
        hint_payoff.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hPs)
      rw [setIntegral_condExp (𝒢.le t) hint_payoff_cond hA0]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    refine setIntegral_congr_ae (hEs_meas s hs) ?_
    filter_upwards [hν.ae_ge] with ω hν_ge ⟨hτs, _⟩
    have hτ_le_t : ω ∈ s_le := by
      change τ ω ≤ (t : WithTop ℕ)
      rw [show τ ω = (s : WithTop ℕ) from hτs]
      exact WithTop.coe_le_coe.mpr hst
    have hnotgt : ω ∉ s_gt := by simpa [s_gt, s_le] using not_lt.mpr hτ_le_t
    have hnot_lt : ¬ ν ω < τ ω := not_lt.mpr (hτ_le_t.trans hν_ge)
    simp only [rhs, Set.indicator_of_mem hτ_le_t, Set.indicator_of_notMem hnotgt, add_zero,
      payoff2_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_lt]

/-- Conditional expectation decomposition for Player 2's payoff with respect to the enlarged
filtration $\mathcal{G}_t^\tau$ when `τ` is an `ℱ`-game stopping time in
$\mathcal{T}_0(\mathbb{F})$. -/
theorem condExp_enlargedFiltration_payoff2 {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ 𝒢 : Filtration ℕ m0} {T t : ℕ} {X2 Y2 : ℕ → Ω → ℝ}
    (hX2 : IsClassD P 𝒢 T X2) (hY2 : IsClassD P 𝒢 T Y2)
    {τ : Ω → WithTop ℕ} (hτ : IsGameStoppingTime P ℱ 0 T τ) {ν : Ω → WithTop ℕ}
    (hν : IsGameStoppingTime P
      (enlargedFiltration 𝒢 τ (fun s ↦ ℱ.le s _ (hτ.isStoppingTime s))) t T ν) :
    let 𝒢τ := enlargedFiltration 𝒢 τ (fun s ↦ ℱ.le s _ (hτ.isStoppingTime s))
    let s_gt := {ω | (t : WithTop ℕ) < τ ω}
    let s_le := {ω | τ ω ≤ (t : WithTop ℕ)}
    P[payoff2 X2 Y2 τ ν | 𝒢τ t] =ᵐ[P]
      fun ω ↦ s_le.indicator (stoppedValue Y2 τ) ω +
        s_gt.indicator ((P[|s_gt])[payoff2 X2 Y2 τ ν | 𝒢 t]) ω :=
  condExp_enlargedFiltration_payoff2_of_measurable hX2 hY2
    (fun s ↦ ℱ.le s _ (hτ.isStoppingTime s)) hτ.ae_le hν

end CondExpDecomposition

section BestResponse

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma stronglyMeasurable_rewardProcess {𝒢 : Filtration ℕ m0} {T : ℕ}
    {X2 Y2 : ℕ → Ω → ℝ} (hX2 : StronglyAdapted 𝒢 X2) (hY2 : StronglyAdapted 𝒢 Y2)
    {τ : Ω → WithTop ℕ} (hτm : ∀ s : ℕ, MeasurableSet[m0] {ω | τ ω ≤ (s : WithTop ℕ)}) :
    let 𝒢τ := enlargedFiltration 𝒢 τ hτm
    let Z : ℕ → Ω → ℝ := fun u ω ↦
      if (u : WithTop ℕ) < τ ω then X2 u ω else stoppedValue Y2 τ ω
    ∀ u ≤ T, StronglyMeasurable[𝒢τ u] (Z u) := by
  intro 𝒢τ Z u _
  have hZ_eq : Z u = {ω | (u : WithTop ℕ) < τ ω}.indicator (X2 u) +
      {ω | τ ω ≤ (u : WithTop ℕ)}.indicator (stoppedValue Y2 τ) := by
    ext ω
    by_cases h : (u : WithTop ℕ) < τ ω
    · simp [Z, h, not_le.mpr h]
    · simp [Z, h, not_lt.mp h]
  rw [hZ_eq]
  let : MeasurableSpace Ω := 𝒢τ u
  have h1 : StronglyMeasurable[𝒢τ u] ({ω | (u : WithTop ℕ) < τ ω}.indicator (X2 u)) :=
    ((hX2 u).mono (le_enlargedFiltration 𝒢 τ hτm u)).indicator
      (measurableSet_enlargedFiltration_gt 𝒢 τ hτm u)
  exact h1.add (stronglyMeasurable_indicator_stoppedValue_le hY2 hτm)

private lemma integrable_rewardProcess {P : Measure Ω} {𝒢 : Filtration ℕ m0} {T : ℕ}
    {X2 Y2 : ℕ → Ω → ℝ} (hX2 : IsClassD P 𝒢 T X2) (hY2 : IsClassD P 𝒢 T Y2)
    {τ : Ω → WithTop ℕ} (hτm : ∀ s : ℕ, MeasurableSet[m0] {ω | τ ω ≤ (s : WithTop ℕ)})
    (hτ_le : ∀ᵐ ω ∂P, τ ω ≤ (T : WithTop ℕ)) :
    let Z : ℕ → Ω → ℝ := fun u ω ↦
      if (u : WithTop ℕ) < τ ω then X2 u ω else stoppedValue Y2 τ ω
    ∀ u ≤ T, Integrable (Z u) P := by
  intro Z u hu
  have hτ_game : IsGameStoppingTime P (enlargedFiltration 𝒢 τ hτm) 0 T τ :=
    isGameStoppingTime_enlargedFiltration hτm hτ_le
  have hZ_eq : Z u = {ω | (u : WithTop ℕ) < τ ω}.indicator (X2 u) +
      {ω | τ ω ≤ (u : WithTop ℕ)}.indicator (stoppedValue Y2 τ) := by
    ext ω
    by_cases h : (u : WithTop ℕ) < τ ω
    · simp [Z, h, not_le.mpr h]
    · simp [Z, h, not_lt.mp h]
  rw [hZ_eq]
  have hgt_meas : MeasurableSet {ω | (u : WithTop ℕ) < τ ω} :=
    (enlargedFiltration 𝒢 τ hτm).le u _ (measurableSet_enlargedFiltration_gt 𝒢 τ hτm u)
  exact ((hX2.integrable hu).indicator hgt_meas).add
    ((stoppedValue_integrable_of_isGameStoppingTime hY2 hτ_game).indicator (hτm u))

private lemma stoppedValue_rewardProcess_eq_payoff2 (X2 Y2 : ℕ → Ω → ℝ) (τ ν : Ω → WithTop ℕ)
    {ω : Ω} (hνω : ν ω ≠ ⊤) :
    stoppedValue
      (fun (u : ℕ) ω' ↦ if (u : WithTop ℕ) < τ ω' then X2 u ω' else stoppedValue Y2 τ ω')
      ν ω = payoff2 X2 Y2 τ ν ω := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hνω
  rw [stoppedValue_of_eq hk.symm, payoff2_apply]
  by_cases hlt : (k : WithTop ℕ) < τ ω
  · have hlt' : ν ω < τ ω := by rwa [← hk]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
      ite_eq_left_iff.mpr fun h ↦ absurd hlt' h, stoppedValue_of_eq hk.symm]
  · have hnot : ¬ ν ω < τ ω := by rwa [← hk]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

private lemma exists_baseFiltration_set_for_optimal {P : Measure Ω} {𝒢 : Filtration ℕ m0} {T : ℕ}
    {Z : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ}
    (hτm : ∀ s : ℕ, MeasurableSet[m0] {ω | τ ω ≤ (s : WithTop ℕ)})
    (hZ_meas : ∀ k ≤ T, StronglyMeasurable[enlargedFiltration 𝒢 τ hτm k] (Z k)) :
    ∀ u : ℕ, ∃ A0 : Set Ω, MeasurableSet[𝒢 u] A0 ∧
      (u ≤ T → {ω | (u : WithTop ℕ) < τ ω} ∩
        {ω | firstOptimalStoppingTime Z (enlargedFiltration 𝒢 τ hτm) P T u ω =
          (u : WithTop ℕ)} =
        {ω | (u : WithTop ℕ) < τ ω} ∩ A0) := by
  intro u
  let 𝒢τ := enlargedFiltration 𝒢 τ hτm
  by_cases hu : u ≤ T
  · have hstop : IsStoppingTime 𝒢τ (firstOptimalStoppingTime Z 𝒢τ P T u) :=
      isStoppingTime_firstOptimalStoppingTime hu hZ_meas
    have hset_meas : MeasurableSet[𝒢τ u]
        {ω | firstOptimalStoppingTime Z 𝒢τ P T u ω = (u : WithTop ℕ)} :=
      hstop.measurableSet_eq u
    obtain ⟨A0, hA0, As, _, heq⟩ :=
      (measurableSet_enlargedFiltration_iff 𝒢 τ hτm u _).mp hset_meas
    refine ⟨A0, hA0, fun _ ↦ ?_⟩
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hgt, hmem⟩
      have hmem' : ω ∈ {ω' | firstOptimalStoppingTime Z 𝒢τ P T u ω' = (u : WithTop ℕ)} := hmem
      rw [heq] at hmem'
      rcases hmem' with ⟨_, hA⟩ | hU
      · exact ⟨hgt, hA⟩
      · simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop] at hU
        rcases hU with ⟨s, hs, hτs, _⟩
        have hgt' : (u : WithTop ℕ) < (s : WithTop ℕ) := by rwa [hτs] at hgt
        exact absurd hgt' (not_lt_of_ge (WithTop.coe_le_coe.mpr hs))
    · rintro ⟨hgt, hA⟩
      refine ⟨hgt, ?_⟩
      change ω ∈ {ω' | firstOptimalStoppingTime Z 𝒢τ P T u ω' = (u : WithTop ℕ)}
      rw [heq]
      exact Or.inl ⟨hgt, hA⟩
  · exact ⟨∅, (𝒢 u).measurableSet_empty, fun h ↦ absurd h hu⟩

section FirstHitStop

private noncomputable def firstHitNat (t T : ℕ) (A0 : ℕ → Set Ω) (ω : Ω) : ℕ :=
  @Nat.find (fun u ↦ (t ≤ u ∧ u < T ∧ ω ∈ A0 u) ∨ u = T) (Classical.decPred _) ⟨T, Or.inr rfl⟩

private noncomputable def firstHitStop (t T : ℕ) (A0 : ℕ → Set Ω) (ω : Ω) : WithTop ℕ :=
  (firstHitNat t T A0 ω : WithTop ℕ)

private lemma firstHitNat_spec (t T : ℕ) (A0 : ℕ → Set Ω) (ω : Ω) :
    (t ≤ firstHitNat t T A0 ω ∧ firstHitNat t T A0 ω < T ∧ ω ∈ A0 (firstHitNat t T A0 ω)) ∨
      firstHitNat t T A0 ω = T :=
  @Nat.find_spec (fun u ↦ (t ≤ u ∧ u < T ∧ ω ∈ A0 u) ∨ u = T) (Classical.decPred _)
    ⟨T, Or.inr rfl⟩

private lemma firstHitNat_le {t T u : ℕ} {A0 : ℕ → Set Ω} {ω : Ω}
    (hu : (t ≤ u ∧ u < T ∧ ω ∈ A0 u) ∨ u = T) : firstHitNat t T A0 ω ≤ u :=
  @Nat.find_le u (fun k ↦ (t ≤ k ∧ k < T ∧ ω ∈ A0 k) ∨ k = T) (Classical.decPred _)
    ⟨T, Or.inr rfl⟩ hu

private lemma lt_firstHitNat {t T u : ℕ} {A0 : ℕ → Set Ω} {ω : Ω}
    (hu : u < firstHitNat t T A0 ω) : ¬ ((t ≤ u ∧ u < T ∧ ω ∈ A0 u) ∨ u = T) :=
  @Nat.find_min (fun k ↦ (t ≤ k ∧ k < T ∧ ω ∈ A0 k) ∨ k = T) (Classical.decPred _)
    ⟨T, Or.inr rfl⟩ u hu

private lemma exists_nat_eq_of_le_nat {x : WithTop ℕ} {T : ℕ} (hx : x ≤ (T : WithTop ℕ)) :
    ∃ u : ℕ, (u : WithTop ℕ) = x := by
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hx)
  exact ⟨u, (Nat.cast_withTop u).symm ▸ hu⟩

private lemma isAdmissibleStoppingTime_firstHitStop {𝒢 : Filtration ℕ m0} {t T : ℕ} (ht : t < T)
    (A0 : ℕ → Set Ω) (hA0 : ∀ u, MeasurableSet[𝒢 u] (A0 u)) :
    IsAdmissibleStoppingTime 𝒢 t T (firstHitStop t T A0) := by
  have hge : ∀ ω, t ≤ firstHitNat t T A0 ω := fun ω ↦ by
    rcases firstHitNat_spec t T A0 ω with ⟨h, _⟩ | heq
    · exact h
    · rw [heq]; exact ht.le
  have hle : ∀ ω, firstHitNat t T A0 ω ≤ T := fun ω ↦ firstHitNat_le (Or.inr rfl)
  have hle_iff : ∀ ω (m : ℕ), t ≤ m → m < T →
      (firstHitStop t T A0 ω ≤ (m : WithTop ℕ) ↔ ∃ u ∈ Finset.Icc t m, ω ∈ A0 u) := by
    intro ω m htm hmT
    dsimp only [firstHitStop]
    rw [Nat.cast_le]
    constructor
    · intro hfm
      rcases firstHitNat_spec t T A0 ω with ⟨h1, _, h3⟩ | heq
      · exact ⟨firstHitNat t T A0 ω, Finset.mem_Icc.mpr ⟨h1, hfm⟩, h3⟩
      · exact absurd (heq ▸ hfm) (not_le_of_gt hmT)
    · rintro ⟨u, hu, hω⟩
      rw [Finset.mem_Icc] at hu
      exact (firstHitNat_le (Or.inl ⟨hu.1, hu.2.trans_lt hmT, hω⟩)).trans hu.2
  refine isAdmissibleStoppingTime_iff.mpr ⟨fun m ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_⟩
  · change MeasurableSet[𝒢 m] {ω | firstHitStop t T A0 ω ≤ (m : WithTop ℕ)}
    rcases lt_or_ge m t with hmt | htm
    · have hemp : {ω | firstHitStop t T A0 ω ≤ (m : WithTop ℕ)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, firstHitStop]
        exact Nat.cast_lt.mpr (hmt.trans_le (hge ω))
      exact hemp ▸ (𝒢 m).measurableSet_empty
    · rcases lt_or_ge m T with hmT | hTm
      · have heq : {ω | firstHitStop t T A0 ω ≤ (m : WithTop ℕ)} =
            ⋃ u ∈ Finset.Icc t m, A0 u := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
          exact hle_iff ω m htm hmT
        rw [heq]
        refine Finset.measurableSet_biUnion (Finset.Icc t m) fun u hu ↦ ?_
        exact 𝒢.mono (Finset.mem_Icc.mp hu).2 _ (hA0 u)
      · have huniv : {ω | firstHitStop t T A0 ω ≤ (m : WithTop ℕ)} = Set.univ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, firstHitStop]
          exact Nat.cast_le.mpr ((hle ω).trans hTm)
        exact huniv ▸ @MeasurableSet.univ Ω (𝒢 m)
  · exact Nat.cast_le.mpr (hge ω)
  · exact Nat.cast_le.mpr (hle ω)

private lemma firstHitStop_eq_iff_firstOptimalStoppingTime_eq {P : Measure Ω}
    {𝒢 : Filtration ℕ m0} {T t u : ℕ} (ht : t < T) (htu : t ≤ u) (huT : u < T)
    {Z : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ}
    (hτm : ∀ s : ℕ, MeasurableSet[m0] {ω | τ ω ≤ (s : WithTop ℕ)})
    (A0 : ℕ → Set Ω)
    (hA0_eq : ∀ k ≤ T, {ω | (k : WithTop ℕ) < τ ω} ∩
      {ω | firstOptimalStoppingTime Z (enlargedFiltration 𝒢 τ hτm) P T k ω =
        (k : WithTop ℕ)} =
      {ω | (k : WithTop ℕ) < τ ω} ∩ A0 k)
    {ω : Ω} (hgt : (u : WithTop ℕ) < τ ω) :
    firstOptimalStoppingTime Z (enlargedFiltration 𝒢 τ hτm) P T t ω = (u : WithTop ℕ) ↔
      firstHitStop t T A0 ω = (u : WithTop ℕ) := by
  let 𝒢τ := enlargedFiltration 𝒢 τ hτm
  let U := snellEnvelope Z 𝒢τ P T
  let νStar := firstOptimalStoppingTime Z 𝒢τ P T
  have hA0_snell : ∀ k ∈ Finset.Icc t u, ω ∈ A0 k ↔ U k ω ≤ Z k ω := by
    intro k hk
    have hku : k ≤ u := (Finset.mem_Icc.mp hk).2
    have hkT : k ≤ T := hku.trans huT.le
    have hk_gt : (k : WithTop ℕ) < τ ω := (Nat.cast_le.mpr hku).trans_lt hgt
    have hmem : ω ∈ {ω' | (k : WithTop ℕ) < τ ω'} ∩ A0 k ↔
        ω ∈ {ω' | (k : WithTop ℕ) < τ ω'} ∩ {ω' | νStar k ω' = (k : WithTop ℕ)} := by
      rw [hA0_eq k hkT]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hk_gt, true_and] at hmem
    rw [hmem]
    constructor
    · intro heq
      obtain ⟨j, hj, hle⟩ := (firstOptimalStoppingTime_le_iff hkT hkT).mp heq.le
      obtain rfl : j = k := by
        have := Finset.mem_Icc.mp hj
        omega
      exact hle
    · intro hle
      exact le_antisymm
        ((firstOptimalStoppingTime_le_iff hkT hkT).mpr
          ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, hle⟩)
        (le_firstOptimalStoppingTime Z 𝒢τ P T k ω)
  have hleft : νStar t ω = (u : WithTop ℕ) ↔
      (∀ k ∈ Finset.Ico t u, ¬ U k ω ≤ Z k ω) ∧ U u ω ≤ Z u ω := by
    constructor
    · intro heq
      have hle : νStar t ω ≤ (u : WithTop ℕ) := heq.le
      obtain ⟨k₀, hk₀, hUk₀⟩ := (firstOptimalStoppingTime_le_iff ht.le huT.le).mp hle
      rw [Finset.mem_Icc] at hk₀
      have hcont : ∀ k ∈ Finset.Ico t u, ¬ U k ω ≤ Z k ω := by
        intro k hk hle_k
        rw [Finset.mem_Ico] at hk
        have hlt_k : (k : WithTop ℕ) < νStar t ω := heq ▸ Nat.cast_lt.mpr hk.2
        have hstrict :=
          (lt_firstOptimalStoppingTime_iff ht.le (hk.2.le.trans huT.le)).mp hlt_k
            k (Finset.mem_Icc.mpr ⟨hk.1, le_rfl⟩)
        exact not_lt_of_ge hle_k hstrict
      have hk₀_eq : k₀ = u := by
        by_contra hne
        exact hcont k₀ (Finset.mem_Ico.mpr ⟨hk₀.1, lt_of_le_of_ne hk₀.2 hne⟩) hUk₀
      exact ⟨hcont, hk₀_eq ▸ hUk₀⟩
    · rintro ⟨hcont, hUu⟩
      refine le_antisymm
        ((firstOptimalStoppingTime_le_iff ht.le huT.le).mpr
          ⟨u, Finset.mem_Icc.mpr ⟨htu, le_rfl⟩, hUu⟩) ?_
      rcases eq_or_lt_of_le htu with rfl | hlt
      · exact le_firstOptimalStoppingTime Z 𝒢τ P T t ω
      · have hum1_lt : u - 1 < u := Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le t) hlt) Nat.one_pos
        have hlt_m1 : ((u - 1 : ℕ) : WithTop ℕ) < νStar t ω := by
          refine (lt_firstOptimalStoppingTime_iff ht.le (hum1_lt.le.trans huT.le)).mpr
            fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          exact not_le.mp (hcont k (Finset.mem_Ico.mpr ⟨hk.1, hk.2.trans_lt hum1_lt⟩))
        have hν_le_T : νStar t ω ≤ (T : WithTop ℕ) :=
          firstOptimalStoppingTime_le Z 𝒢τ P ht.le ω
        obtain ⟨m, hm⟩ := exists_nat_eq_of_le_nat hν_le_T
        rw [← hm] at hlt_m1
        rw [← hm]
        have hlt_nat : u - 1 < m := Nat.cast_lt.mp hlt_m1
        exact Nat.cast_le.mpr (by omega)
  have hright : firstHitStop t T A0 ω = (u : WithTop ℕ) ↔
      (∀ k ∈ Finset.Ico t u, ω ∉ A0 k) ∧ ω ∈ A0 u := by
    dsimp only [firstHitStop]
    rw [Nat.cast_inj]
    constructor
    · intro hfind
      refine ⟨fun k hk hkA ↦ ?_, ?_⟩
      · rw [Finset.mem_Ico] at hk
        exact lt_firstHitNat (hfind ▸ hk.2) (Or.inl ⟨hk.1, hk.2.trans huT, hkA⟩)
      · rcases firstHitNat_spec t T A0 ω with ⟨_, _, hA⟩ | heq
        · exact hfind ▸ hA
        · exact absurd (hfind.symm.trans heq) huT.ne
    · rintro ⟨hnot, huA⟩
      refine le_antisymm (firstHitNat_le (Or.inl ⟨htu, huT, huA⟩)) ?_
      by_contra! hlt
      rcases firstHitNat_spec t T A0 ω with ⟨h1, _, h3⟩ | heq
      · exact hnot _ (Finset.mem_Ico.mpr ⟨h1, hlt⟩) h3
      · exact absurd (heq ▸ hlt) (not_lt_of_gt huT)
  rw [hleft, hright]
  refine and_congr ?_ (hA0_snell u (Finset.mem_Icc.mpr ⟨htu, le_rfl⟩)).symm
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have hk_mem : k ∈ Finset.Icc t u :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.le⟩
    exact (hA0_snell k hk_mem).not.mpr (h k hk)
  · have hk_mem : k ∈ Finset.Icc t u :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.le⟩
    exact (hA0_snell k hk_mem).not.mp (h k hk)

end FirstHitStop

/-- Core Player-2 best-response theorem equating the $\mathcal{G}_t^\tau$-essential supremum of
Player 2's conditional payoff to a decomposition achieved by a $\mathbb{G}$-stopping time,
assuming only `m0`-measurability of `τ` and `τ ≤ T` `P`-almost surely. -/
theorem thm_best_response_player2_of_measurable {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ m0} {T t : ℕ} (ht : t < T)
    {X2 Y2 : ℕ → Ω → ℝ} (hX2 : IsClassD P 𝒢 T X2) (hY2 : IsClassD P 𝒢 T Y2)
    {τ : Ω → WithTop ℕ} (hτm : ∀ s : ℕ, MeasurableSet[m0] {ω | τ ω ≤ (s : WithTop ℕ)})
    (hτ_le : ∀ᵐ ω ∂P, τ ω ≤ (T : WithTop ℕ)) :
    ∃ νHat : Ω → WithTop ℕ, IsGameStoppingTime P 𝒢 t T νHat ∧
      let 𝒢τ := enlargedFiltration 𝒢 τ hτm
      let s_gt := {ω | (t : WithTop ℕ) < τ ω}
      let s_le := {ω | τ ω ≤ (t : WithTop ℕ)}
      let essGτ := familyEssSup (P.trim (𝒢τ.le t))
        {U : Ω → ℝ | ∃ ν, IsGameStoppingTime P 𝒢τ t T ν ∧ U = P[payoff2 X2 Y2 τ ν | 𝒢τ t]}
      let essG := familyEssSup ((P[|s_gt]).trim (𝒢.le t))
        {U : Ω → ℝ | ∃ ν, IsGameStoppingTime P 𝒢 t T ν ∧
          U = (P[|s_gt])[payoff2 X2 Y2 τ ν | 𝒢 t]}
      P[payoff2 X2 Y2 τ νHat | 𝒢τ t] =ᵐ[P] essGτ ∧
        essGτ =ᵐ[P] (fun ω ↦ s_le.indicator (stoppedValue Y2 τ) ω + s_gt.indicator essG ω) := by
  let 𝒢τ := enlargedFiltration 𝒢 τ hτm
  let s_gt := {ω | (t : WithTop ℕ) < τ ω}
  let s_le := {ω | τ ω ≤ (t : WithTop ℕ)}
  let Z : ℕ → Ω → ℝ := fun u ω ↦
    if (u : WithTop ℕ) < τ ω then X2 u ω else stoppedValue Y2 τ ω
  have hZ_meas : ∀ u ≤ T, StronglyMeasurable[𝒢τ u] (Z u) :=
    stronglyMeasurable_rewardProcess hX2.stronglyAdapted hY2.stronglyAdapted hτm
  have hZ_int : ∀ u ≤ T, Integrable (Z u) P :=
    integrable_rewardProcess hX2 hY2 hτm hτ_le
  choose A0 hA0_meas hA0_eq using exists_baseFiltration_set_for_optimal hτm hZ_meas
  let νHat : Ω → WithTop ℕ := firstHitStop t T A0
  have hνHat_adm : IsAdmissibleStoppingTime 𝒢 t T νHat :=
    isAdmissibleStoppingTime_firstHitStop ht A0 hA0_meas
  have hνHat_game : IsGameStoppingTime P 𝒢 t T νHat :=
    isGameStoppingTime_of_isAdmissibleStoppingTime hνHat_adm
  have hνHat_game_Gτ : IsGameStoppingTime P 𝒢τ t T νHat :=
    hνHat_game.mono_filtration (le_enlargedFiltration 𝒢 τ hτm)
  let νStar_t := firstOptimalStoppingTime Z 𝒢τ P T t
  have hpayoff_eq : payoff2 X2 Y2 τ νHat =ᵐ[P] payoff2 X2 Y2 τ νStar_t := by
    filter_upwards [hτ_le] with ω hτω
    by_cases h1 : νHat ω < τ ω
    · have hlt_T : νHat ω < (T : WithTop ℕ) := h1.trans_le hτω
      have hge_t : (t : WithTop ℕ) ≤ νHat ω := hνHat_adm.2.1 ω
      obtain ⟨u, hu⟩ := exists_nat_eq_of_le_nat hlt_T.le
      have htu : t ≤ u := Nat.cast_le.mp (hu ▸ hge_t)
      have huT : u < T := Nat.cast_lt.mp (hu ▸ hlt_T)
      have hgt_u : (u : WithTop ℕ) < τ ω := by rw [hu]; exact h1
      have hνStar_u : νStar_t ω = (u : WithTop ℕ) :=
        (firstHitStop_eq_iff_firstOptimalStoppingTime_eq ht htu huT hτm A0 hA0_eq hgt_u).mpr
          hu.symm
      simp only [payoff2_apply, stoppedValue, hνStar_u, hu]
    · by_cases h2 : νStar_t ω < τ ω
      · have hlt_T : νStar_t ω < (T : WithTop ℕ) := h2.trans_le hτω
        have hge_t : (t : WithTop ℕ) ≤ νStar_t ω := le_firstOptimalStoppingTime Z 𝒢τ P T t ω
        obtain ⟨u, hu⟩ := exists_nat_eq_of_le_nat hlt_T.le
        have htu : t ≤ u := Nat.cast_le.mp (hu ▸ hge_t)
        have huT : u < T := Nat.cast_lt.mp (hu ▸ hlt_T)
        have hgt_u : (u : WithTop ℕ) < τ ω := by rw [hu]; exact h2
        have hνHat_u : νHat ω = (u : WithTop ℕ) :=
          (firstHitStop_eq_iff_firstOptimalStoppingTime_eq ht htu huT hτm A0 hA0_eq hgt_u).mp
            hu.symm
        exact absurd (hνHat_u ▸ hgt_u) h1
      · simp only [payoff2_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2]
  have hcond_hat_star : P[payoff2 X2 Y2 τ νHat | 𝒢τ t] =ᵐ[P] P[payoff2 X2 Y2 τ νStar_t | 𝒢τ t] :=
    condExp_congr_ae hpayoff_eq
  have hcond_star_Z :
      P[payoff2 X2 Y2 τ νStar_t | 𝒢τ t] =ᵐ[P] P[stoppedValue Z νStar_t | 𝒢τ t] := by
    refine condExp_congr_ae (ae_of_all P fun ω ↦ ?_)
    have hne : νStar_t ω ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (firstOptimalStoppingTime_le Z 𝒢τ P ht.le ω)
    exact (stoppedValue_rewardProcess_eq_payoff2 X2 Y2 τ νStar_t hne).symm
  have hopt_Gτ : ∀ ν, IsGameStoppingTime P 𝒢τ t T ν →
      P[payoff2 X2 Y2 τ ν | 𝒢τ t] ≤ᵐ[P] P[payoff2 X2 Y2 τ νHat | 𝒢τ t] := by
    intro ν hν
    let νc := clampStoppingTime t T ν
    have hνc_adm : IsAdmissibleStoppingTime 𝒢τ t T νc :=
      isAdmissibleStoppingTime_clampStoppingTime ht.le hν.isStoppingTime
    have hνc_ae : νc =ᵐ[P] ν := clampStoppingTime_ae_eq hν
    have hpay_c : payoff2 X2 Y2 τ ν =ᵐ[P] stoppedValue Z νc := by
      filter_upwards [payoff2_congr_ae (EventuallyEq.refl _ τ) hνc_ae.symm] with ω hω
      have hne : νc ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hνc_adm.2.2 ω)
      exact hω.trans (stoppedValue_rewardProcess_eq_payoff2 X2 Y2 τ νc hne).symm
    have h1 : P[payoff2 X2 Y2 τ ν | 𝒢τ t] =ᵐ[P] P[stoppedValue Z νc | 𝒢τ t] :=
      condExp_congr_ae hpay_c
    have h2 : P[stoppedValue Z νc | 𝒢τ t] ≤ᵐ[P] P[stoppedValue Z νStar_t | 𝒢τ t] :=
      condExp_stoppedValue_ae_le_firstOptimalStoppingTime ht.le hνc_adm hZ_meas hZ_int
    exact (h1.trans_le h2).trans_eq (hcond_hat_star.trans hcond_star_Z).symm
  let 𝒰_Gτ : Set (Ω → ℝ) :=
    {U : Ω → ℝ | ∃ ν, IsGameStoppingTime P 𝒢τ t T ν ∧ U = P[payoff2 X2 Y2 τ ν | 𝒢τ t]}
  let essGτ := familyEssSup (P.trim (𝒢τ.le t)) 𝒰_Gτ
  let M : Ω → ℝ := fun ω ↦
    (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ |X2 k ω|) +
    (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ |Y2 k ω|)
  have hM_int : Integrable M P := integrable_classD_bound hX2 hY2
  have hτ_game : IsGameStoppingTime P 𝒢τ 0 T τ :=
    isGameStoppingTime_enlargedFiltration hτm hτ_le
  have h𝒰_Gτ_ne : 𝒰_Gτ.Nonempty := ⟨_, νHat, hνHat_game_Gτ, rfl⟩
  have h𝒰_Gτ_meas : ∀ U ∈ 𝒰_Gτ, AEMeasurable[𝒢τ t] U (P.trim (𝒢τ.le t)) := by
    rintro _ ⟨ν, _, rfl⟩
    exact stronglyMeasurable_condExp.measurable.aemeasurable
  have hM_Gτ : ∃ B : Ω → ℝ, AEMeasurable[𝒢τ t] B (P.trim (𝒢τ.le t)) ∧ ∀ U ∈ 𝒰_Gτ, U ≤ᵐ[P] B := by
    refine ⟨P[M | 𝒢τ t], stronglyMeasurable_condExp.measurable.aemeasurable, ?_⟩
    rintro _ ⟨ν, hν, rfl⟩
    exact condExp_mono (integrable_payoff2 hX2 hY2 hτ_game hν) hM_int
      (payoff2_ae_le_classD_bound X2 Y2 hτ_le hν.ae_le)
  have hess_Gτ := isFamilyEssSup_trim (𝒢τ.le t) h𝒰_Gτ_ne h𝒰_Gτ_meas hM_Gτ
  have h_hat_eq_essGτ : P[payoff2 X2 Y2 τ νHat | 𝒢τ t] =ᵐ[P] essGτ := by
    refine EventuallyLE.antisymm (hess_Gτ.2.1 _ ⟨νHat, hνHat_game_Gτ, rfl⟩) ?_
    refine hess_Gτ.2.2 _ stronglyMeasurable_condExp.measurable.aemeasurable ?_
    rintro _ ⟨ν, hν, rfl⟩
    exact hopt_Gτ ν hν
  let 𝒰_G : Set (Ω → ℝ) :=
    {U : Ω → ℝ | ∃ ν, IsGameStoppingTime P 𝒢 t T ν ∧ U = (P[|s_gt])[payoff2 X2 Y2 τ ν | 𝒢 t]}
  let essG := familyEssSup ((P[|s_gt]).trim (𝒢.le t)) 𝒰_G
  have hdecomp_hat :=
    condExp_enlargedFiltration_payoff2_of_measurable hX2 hY2 hτm hτ_le hνHat_game_Gτ
  have hind_eq :
      s_gt.indicator ((P[|s_gt])[payoff2 X2 Y2 τ νHat | 𝒢 t]) =ᵐ[P] s_gt.indicator essG := by
    by_cases hPs : P s_gt = 0
    · have hzero : ∀ f : Ω → ℝ, s_gt.indicator f =ᵐ[P] 0 := fun f ↦ by
        rw [EventuallyEq, ae_iff]
        refine measure_mono_null (fun ω hω ↦ ?_) hPs
        by_contra hnot
        exact hω (Set.indicator_of_notMem hnot f)
      exact (hzero _).trans (hzero _).symm
    · have h𝒰_G_ne : 𝒰_G.Nonempty := ⟨_, νHat, hνHat_game, rfl⟩
      have h𝒰_G_meas : ∀ U ∈ 𝒰_G, AEMeasurable[𝒢 t] U ((P[|s_gt]).trim (𝒢.le t)) := by
        rintro _ ⟨ν, _, rfl⟩
        exact stronglyMeasurable_condExp.measurable.aemeasurable
      have hM_int_Q : Integrable M (P[|s_gt]) :=
        hM_int.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hPs)
      have hM_G : ∃ B : Ω → ℝ, AEMeasurable[𝒢 t] B ((P[|s_gt]).trim (𝒢.le t)) ∧
          ∀ U ∈ 𝒰_G, U ≤ᵐ[P[|s_gt]] B := by
        refine ⟨(P[|s_gt])[M | 𝒢 t], stronglyMeasurable_condExp.measurable.aemeasurable, ?_⟩
        rintro _ ⟨ν, hν, rfl⟩
        have hν_Gτ : IsGameStoppingTime P 𝒢τ t T ν :=
          hν.mono_filtration (le_enlargedFiltration 𝒢 τ hτm)
        have hpay_Q : Integrable (payoff2 X2 Y2 τ ν) (P[|s_gt]) :=
          (integrable_payoff2 hX2 hY2 hτ_game hν_Gτ).integrableOn.smul_measure
            (ENNReal.inv_ne_top.mpr hPs)
        have hle_Q : payoff2 X2 Y2 τ ν ≤ᵐ[P[|s_gt]] M := by
          refine Filter.Eventually.filter_mono (Measure.ae_smul_measure_le _) ?_
          exact ae_restrict_of_ae (payoff2_ae_le_classD_bound X2 Y2 hτ_le hν.ae_le)
        exact condExp_mono hpay_Q hM_int_Q hle_Q
      have hess_G := isFamilyEssSup_trim (𝒢.le t) h𝒰_G_ne h𝒰_G_meas hM_G
      have hhat_eq_essG_Q : (P[|s_gt])[payoff2 X2 Y2 τ νHat | 𝒢 t] =ᵐ[P[|s_gt]] essG := by
        refine EventuallyLE.antisymm (hess_G.2.1 _ ⟨νHat, hνHat_game, rfl⟩) ?_
        refine hess_G.2.2 _ stronglyMeasurable_condExp.measurable.aemeasurable ?_
        rintro _ ⟨ν, hν, rfl⟩
        have hν_Gτ : IsGameStoppingTime P 𝒢τ t T ν :=
          hν.mono_filtration (le_enlargedFiltration 𝒢 τ hτm)
        have hdecomp_ν :=
          condExp_enlargedFiltration_payoff2_of_measurable hX2 hY2 hτm hτ_le hν_Gτ
        have hle_P : (fun ω ↦ s_le.indicator (stoppedValue Y2 τ) ω +
            s_gt.indicator ((P[|s_gt])[payoff2 X2 Y2 τ ν | 𝒢 t]) ω) ≤ᵐ[P]
            (fun ω ↦ s_le.indicator (stoppedValue Y2 τ) ω +
            s_gt.indicator ((P[|s_gt])[payoff2 X2 Y2 τ νHat | 𝒢 t]) ω) :=
          (hdecomp_ν.symm.le.trans (hopt_Gτ ν hν_Gτ)).trans hdecomp_hat.le
        have hs_gt_meas : MeasurableSet s_gt :=
          𝒢τ.le t _ (measurableSet_enlargedFiltration_gt 𝒢 τ hτm t)
        refine Filter.Eventually.filter_mono (Measure.ae_smul_measure_le _) ?_
        filter_upwards [ae_restrict_of_ae hle_P, ae_restrict_mem hs_gt_meas] with ω hω hmem
        have hnot : ω ∉ s_le := by simpa [s_le] using not_le.mpr hmem
        simpa only [Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem, zero_add] using hω
      have hP_ne_top : P s_gt ≠ ⊤ := measure_ne_top P s_gt
      have hinv_ne_zero : (P s_gt)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hP_ne_top
      have hrestrict_eq : (P[|s_gt])[payoff2 X2 Y2 τ νHat | 𝒢 t] =ᵐ[P.restrict s_gt] essG := by
        rw [Filter.EventuallyEq, ae_iff, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
          mul_eq_zero, or_iff_right hinv_ne_zero] at hhat_eq_essG_Q
        exact ae_iff.mpr hhat_eq_essG_Q
      have hs_gt_meas : MeasurableSet s_gt :=
        𝒢τ.le t _ (measurableSet_enlargedFiltration_gt 𝒢 τ hτm t)
      filter_upwards [(ae_restrict_iff' hs_gt_meas).mp hrestrict_eq] with ω hω
      by_cases hmem : ω ∈ s_gt
      · simp only [Set.indicator_of_mem hmem, hω hmem]
      · simp only [Set.indicator_of_notMem hmem]
  refine ⟨νHat, hνHat_game, h_hat_eq_essGτ, ?_⟩
  refine h_hat_eq_essGτ.symm.trans (hdecomp_hat.trans ?_)
  filter_upwards [hind_eq] with ω hω
  rw [hω]

/-- Best-response optimality and enlarged-filtration decomposition for Player 2: for any
$\tau \in \mathcal{T}_0(\mathbb{F})$ and $0 \le t < T$, there exists a $\mathbb{G}$-stopping
time $\hat{\nu}_t \in \mathcal{T}_t(\mathbb{G})$ attaining the $\mathcal{G}_t^\tau$-essential
supremum of Player 2's conditional expected payoff, which equals
$Y^2_\tau \mathbf{1}_{\{\tau \le t\}} + \mathbf{1}_{\{\tau > t\}}
\mathrm{ess}\sup_{\nu \in \mathcal{T}_t(\mathbb{G})} E_{P \mid \{\tau > t\}}[\dots \mid
\mathcal{G}_t]$ almost surely. -/
theorem thm_best_response_player2 {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ 𝒢 : Filtration ℕ m0} {T t : ℕ} (ht : t < T)
    {X2 Y2 : ℕ → Ω → ℝ} (hX2 : IsClassD P 𝒢 T X2) (hY2 : IsClassD P 𝒢 T Y2)
    {τ : Ω → WithTop ℕ} (hτ : IsGameStoppingTime P ℱ 0 T τ) :
    ∃ νHat : Ω → WithTop ℕ, IsGameStoppingTime P 𝒢 t T νHat ∧
      let 𝒢τ := enlargedFiltration 𝒢 τ (fun s ↦ ℱ.le s _ (hτ.isStoppingTime s))
      let s_gt := {ω | (t : WithTop ℕ) < τ ω}
      let s_le := {ω | τ ω ≤ (t : WithTop ℕ)}
      let essGτ := familyEssSup (P.trim (𝒢τ.le t))
        {U : Ω → ℝ | ∃ ν, IsGameStoppingTime P 𝒢τ t T ν ∧ U = P[payoff2 X2 Y2 τ ν | 𝒢τ t]}
      let essG := familyEssSup ((P[|s_gt]).trim (𝒢.le t))
        {U : Ω → ℝ | ∃ ν, IsGameStoppingTime P 𝒢 t T ν ∧
          U = (P[|s_gt])[payoff2 X2 Y2 τ ν | 𝒢 t]}
      P[payoff2 X2 Y2 τ νHat | 𝒢τ t] =ᵐ[P] essGτ ∧
        essGτ =ᵐ[P] (fun ω ↦ s_le.indicator (stoppedValue Y2 τ) ω + s_gt.indicator essG ω) :=
  thm_best_response_player2_of_measurable ht hX2 hY2
    (fun s ↦ ℱ.le s _ (hτ.isStoppingTime s)) hτ.ae_le

end BestResponse

end Papers.arxiv_2112_06527
