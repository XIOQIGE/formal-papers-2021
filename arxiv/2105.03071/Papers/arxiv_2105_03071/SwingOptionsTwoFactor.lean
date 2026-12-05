module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piergiacomo Sabino, "Normal Tempered Stable Processes and the Pricing of Energy Derivatives",
arXiv:2105.03071 (v1), https://arxiv.org/abs/2105.03071. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2105_03071.SwingOptions

import Mathlib.Probability.Independence.Integration

/-!
# Two-Factor Swing Option Dynamic Programming (`arXiv:2105.03071`, Section 4.4)

Formalization of the two-factor $(N_1, N_2)$ Markov swing-option pricing instantiation from
Section 4.4 (`\label{sec:fin:app:swing}`, lines 938–970) of Piergiacomo
Sabino, *Normal Tempered Stable Processes and the Pricing of Energy Derivatives*
(`arXiv:2105.03071v1`, <https://arxiv.org/abs/2105.03071>), building on the Bellman dynamic
programming framework in `Papers.arxiv_2105_03071.SwingOptions`:

1. **Two-factor spot and Markov transition kernel (`twoFactorNTSSpotOf`, `twoFactorNTSStepLaw`)**:
   - Spot price $S(t_j) = F_0(t_j) e^{h_1(t_j) + h_2(t_j) + n_1 + n_2}$ and independent
     OU-SNTS / NTS state transition law on $\mathbb{R} \times \mathbb{R}$, with probability measure
     witness `isProbabilityMeasure_twoFactorNTSStepLaw` and exact law consistency
     `hasLaw_twoFactorNTS_transition`.
2. **Lyapunov integrability and swing option properties**:
   - Automatic integrability under exponential moment conditions
     (`integrable_of_twoFactorGrowth_twoFactorNTSStepLaw`,
     `integrable_swingValue_twoFactorNTSStepLaw`), monotonicity in remaining exercise rights
     (`swingValue_twoFactorNTS_mono_rights`), and collapse to the call strip for full-swing
     (`120-120`) contracts in both the general NTS case
     (`swingValue_twoFactorNTS_full_rights_eq_callStrip`) and the NIG specialization
     $\alpha_1 = \alpha_2 = 1/2$ (`swingValue_twoFactorNIG_full_rights_eq_callStrip`).

## Main declarations

* `Papers.arxiv_2105_03071.twoFactorNTSSpotOf`,
  `Papers.arxiv_2105_03071.twoFactorNTSSpotOf_def`,
  `Papers.arxiv_2105_03071.twoFactorNTSStepLaw`,
  `Papers.arxiv_2105_03071.twoFactorNTSStepLaw_def`,
  `Papers.arxiv_2105_03071.isProbabilityMeasure_twoFactorNTSStepLaw`,
  `Papers.arxiv_2105_03071.hasLaw_twoFactorNTS_transition`,
  `Papers.arxiv_2105_03071.integrable_of_twoFactorGrowth_twoFactorNTSStepLaw`,
  `Papers.arxiv_2105_03071.integrable_swingValue_twoFactorNTSStepLaw`,
  `Papers.arxiv_2105_03071.swingValue_twoFactorNTS_mono_rights`,
  `Papers.arxiv_2105_03071.swingValue_twoFactorNTS_full_rights_eq_callStrip`,
  `Papers.arxiv_2105_03071.swingValue_twoFactorNIG_full_rights_eq_callStrip`.

## Source correspondence

* `Sabino_NCTS.tex` (Section 4.4 `\label{sec:fin:app:swing}`, lines 938–970): two-factor `(N₁,
  N₂)` NTS and NIG Markov kernels,
  monotonicity in exercise rights, and full-swing `120-120` collapse.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2105_03071

section SwingOptionsTwoFactor

/-- **Two-factor spot price map (`Sabino_NCTS.tex`, Eq. `\label{eq:market:two:factors}`)**:
$S(t_j) = F_0(t_j) e^{h_1(t_j) + h_2(t_j) + n_1 + n_2}$ on the Markov state $s = (n_1, n_2)$. -/
def twoFactorNTSSpotOf {M_S : ℕ} (F₀ h₁ h₂ : Fin (M_S + 1) → ℝ)
    (m : Fin (M_S + 1)) (state : ℝ × ℝ) : ℝ :=
  F₀ m * Real.exp (h₁ m + h₂ m + state.1 + state.2)

/-- Defining equation for `twoFactorNTSSpotOf`. -/
theorem twoFactorNTSSpotOf_def {M_S : ℕ} (F₀ h₁ h₂ : Fin (M_S + 1) → ℝ)
    (m : Fin (M_S + 1)) (state : ℝ × ℝ) :
    twoFactorNTSSpotOf F₀ h₁ h₂ m state = F₀ m * Real.exp (h₁ m + h₂ m + state.1 + state.2) := by
  rfl

/-- **Two-factor `(N₁, N₂)` Markov transition kernel (`Sabino_NCTS.tex`, §4.4, lines 939–940)**:
independent OU-SNTS transition $N_1(t_{m+1}) = e^{-b(t_{m+1}-t_m)} n_1 + Z_1(t_{m+1} - t_m)$
and NTS increment $N_2(t_{m+1}) = n_2 + Y_2(t_{m+1} - t_m)$ under
`(ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)`. -/
def twoFactorNTSStepLaw {M_S : ℕ} (t : Fin (M_S + 1) → ℝ)
    (b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ : ℝ) (m : Fin M_S) (state : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  Measure.map
    (fun ω ↦
      (Real.exp (-b * (t m.succ - t m.castSucc)) * state.1 +
          ouSNTSIntegral b σ₁ α₁ ν₁ (t m.succ - t m.castSucc) ω.1,
       state.2 + ntsProcess θ₂ σ₂ α₂ ν₂ (t m.succ - t m.castSucc) ω.2))
    ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂))

/-- Defining equation for `twoFactorNTSStepLaw`. -/
theorem twoFactorNTSStepLaw_def {M_S : ℕ} (t : Fin (M_S + 1) → ℝ)
    (b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ : ℝ) (m : Fin M_S) (state : ℝ × ℝ) :
    twoFactorNTSStepLaw t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ m state =
      Measure.map
        (fun ω ↦
          (Real.exp (-b * (t m.succ - t m.castSucc)) * state.1 +
              ouSNTSIntegral b σ₁ α₁ ν₁ (t m.succ - t m.castSucc) ω.1,
           state.2 + ntsProcess θ₂ σ₂ α₂ ν₂ (t m.succ - t m.castSucc) ω.2))
        ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) := by rfl

/-- `twoFactorNTSStepLaw` is a probability measure for every transition step `m` and state. -/
theorem isProbabilityMeasure_twoFactorNTSStepLaw {M_S : ℕ} {t : Fin (M_S + 1) → ℝ}
    {b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ : ℝ} (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂)
    (ht : ∀ m : Fin M_S, t m.castSucc ≤ t m.succ) (m : Fin M_S) (state : ℝ × ℝ) :
    IsProbabilityMeasure (twoFactorNTSStepLaw t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ m state) := by
  have hmZ : Measurable (ouSNTSIntegral b σ₁ α₁ ν₁ (t m.succ - t m.castSucc)) := by
    rw [ouSNTSIntegral_def]
    exact measurable_ouIntegralProcess b (isLevyProcess_ntsProcess 0 σ₁ hα₁0 hα₁1 hν₁)
      (sub_nonneg.mpr (ht m))
  have hmY : Measurable (ntsProcess θ₂ σ₂ α₂ ν₂ (t m.succ - t m.castSucc)) :=
    (isLevyProcess_ntsProcess θ₂ σ₂ hα₂0 hα₂1 hν₂).measurable_eval (sub_nonneg.mpr (ht m))
  rw [twoFactorNTSStepLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (((measurable_const.add (hmZ.comp measurable_fst)).prodMk
      (measurable_const.add (hmY.comp measurable_snd)))).aemeasurable).mpr inferInstance

private lemma prod_map_swapMid {P₁ Q₁ P₂ Q₂ : Measure ℝ} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂] :
    Measure.map (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((P₁.prod Q₁).prod (P₂.prod Q₂)) = (P₁.prod P₂).prod (Q₁.prod Q₂) := by
  let swapMid : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hm_swap : Measurable swapMid := by dsimp only [swapMid]; fun_prop
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  let indS := s.indicator (fun _ ↦ (1 : ℝ≥0∞))
  let indT := t.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hmS : Measurable indS := measurable_const.indicator hs
  have hmT : Measurable indT := measurable_const.indicator ht
  rw [Measure.map_apply hm_swap (hs.prod ht),
    ← lintegral_indicator_one ((hs.prod ht).preimage hm_swap)]
  change (∫⁻ q, (swapMid ⁻¹' (s ×ˢ t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) q
      ∂((P₁.prod Q₁).prod (P₂.prod Q₂))) = _
  rw [lintegral_prod _ (measurable_const.indicator ((hs.prod ht).preimage hm_swap)).aemeasurable]
  have h1 : ∀ p : ℝ × ℝ,
      (∫⁻ q : ℝ × ℝ, (swapMid ⁻¹' (s ×ˢ t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, q)
        ∂(P₂.prod Q₂)) = (∫⁻ x₂, indS (p.1, x₂) ∂P₂) * (∫⁻ y₂, indT (p.2, y₂) ∂Q₂) := fun p ↦ by
    have hind : (fun q : ℝ × ℝ ↦
        (swapMid ⁻¹' (s ×ˢ t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, q)) =
        fun q : ℝ × ℝ ↦ indS (p.1, q.1) * indT (p.2, q.2) := by
      ext q; by_cases hps : (p.1, q.1) ∈ s <;> by_cases hpt : (p.2, q.2) ∈ t <;>
        simp [swapMid, indS, indT, Set.mem_prod, hps, hpt]
    rw [hind]
    exact lintegral_prod_mul (hmS.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (hmT.comp (measurable_const.prodMk measurable_id)).aemeasurable
  simp_rw [h1]
  have hm_s1 := Measurable.lintegral_prod_right' (ν := P₂) hmS
  have hm_t1 := Measurable.lintegral_prod_right' (ν := Q₂) hmT
  rw [show (∫⁻ x : ℝ × ℝ, (∫⁻ x₂, indS (x.1, x₂) ∂P₂) * (∫⁻ y₂, indT (x.2, y₂) ∂Q₂)
      ∂(P₁.prod Q₁)) =
      (∫⁻ x₁, ∫⁻ x₂, indS (x₁, x₂) ∂P₂ ∂P₁) * (∫⁻ y₁, ∫⁻ y₂, indT (y₁, y₂) ∂Q₂ ∂Q₁) from
      lintegral_prod_mul hm_s1.aemeasurable hm_t1.aemeasurable,
    ← lintegral_prod _ hmS.aemeasurable, ← lintegral_prod _ hmT.aemeasurable]
  change (∫⁻ z, s.indicator 1 z ∂P₁.prod P₂) * (∫⁻ z, t.indicator 1 z ∂Q₁.prod Q₂) = _
  rw [lintegral_indicator_one hs, lintegral_indicator_one ht]

private lemma indepFun_prod_pair {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X₁ Y₁ : Ω₁ → ℝ} {X₂ Y₂ : Ω₂ → ℝ}
    (hX₁ : Measurable X₁) (hY₁ : Measurable Y₁) (h1 : IndepFun X₁ Y₁ μ)
    (hX₂ : Measurable X₂) (hY₂ : Measurable Y₂) (h2 : IndepFun X₂ Y₂ ν) :
    IndepFun (fun ω : Ω₁ × Ω₂ ↦ (X₁ ω.1, X₂ ω.2))
      (fun ω : Ω₁ × Ω₂ ↦ (Y₁ ω.1, Y₂ ω.2)) (μ.prod ν) := by
  have hmX : Measurable (fun ω : Ω₁ × Ω₂ ↦ (X₁ ω.1, X₂ ω.2)) :=
    (hX₁.comp measurable_fst).prodMk (hX₂.comp measurable_snd)
  have hmY : Measurable (fun ω : Ω₁ × Ω₂ ↦ (Y₁ ω.1, Y₂ ω.2)) :=
    (hY₁.comp measurable_fst).prodMk (hY₂.comp measurable_snd)
  rw [indepFun_iff_map_prod_eq_prod_map_map hmX.aemeasurable hmY.aemeasurable]
  have hmapX : Measure.map (fun ω : Ω₁ × Ω₂ ↦ (X₁ ω.1, X₂ ω.2)) (μ.prod ν) =
      (Measure.map X₁ μ).prod (Measure.map X₂ ν) :=
    (Measure.map_prod_map μ ν hX₁ hX₂).symm
  have hmapY : Measure.map (fun ω : Ω₁ × Ω₂ ↦ (Y₁ ω.1, Y₂ ω.2)) (μ.prod ν) =
      (Measure.map Y₁ μ).prod (Measure.map Y₂ ν) :=
    (Measure.map_prod_map μ ν hY₁ hY₂).symm
  rw [hmapX, hmapY]
  let swapMid : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hm_swap : Measurable swapMid := by dsimp only [swapMid]; fun_prop
  have hm_pairs : Measurable (fun ω : Ω₁ × Ω₂ ↦ ((X₁ ω.1, Y₁ ω.1), (X₂ ω.2, Y₂ ω.2))) :=
    ((hX₁.comp measurable_fst).prodMk (hY₁.comp measurable_fst)).prodMk
      ((hX₂.comp measurable_snd).prodMk (hY₂.comp measurable_snd))
  have h1_map := (indepFun_iff_map_prod_eq_prod_map_map hX₁.aemeasurable hY₁.aemeasurable).mp h1
  have h2_map := (indepFun_iff_map_prod_eq_prod_map_map hX₂.aemeasurable hY₂.aemeasurable).mp h2
  have : IsProbabilityMeasure (Measure.map X₁ μ) :=
    (Measure.isProbabilityMeasure_map_iff hX₁.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Measure.map Y₁ μ) :=
    (Measure.isProbabilityMeasure_map_iff hY₁.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Measure.map X₂ ν) :=
    (Measure.isProbabilityMeasure_map_iff hX₂.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Measure.map Y₂ ν) :=
    (Measure.isProbabilityMeasure_map_iff hY₂.aemeasurable).mpr inferInstance
  rw [show (fun ω : Ω₁ × Ω₂ ↦ ((X₁ ω.1, X₂ ω.2), (Y₁ ω.1, Y₂ ω.2))) =
        swapMid ∘ fun ω : Ω₁ × Ω₂ ↦ ((X₁ ω.1, Y₁ ω.1), (X₂ ω.2, Y₂ ω.2)) from rfl,
    ← Measure.map_map hm_swap hm_pairs,
    show Measure.map (fun ω : Ω₁ × Ω₂ ↦ ((X₁ ω.1, Y₁ ω.1), (X₂ ω.2, Y₂ ω.2))) (μ.prod ν) =
        (Measure.map (fun ω₁ ↦ (X₁ ω₁, Y₁ ω₁)) μ).prod
          (Measure.map (fun ω₂ ↦ (X₂ ω₂, Y₂ ω₂)) ν)
      from (Measure.map_prod_map μ ν (hX₁.prodMk hY₁) (hX₂.prodMk hY₂)).symm, h1_map, h2_map]
  exact prod_map_swapMid

/-- **Exact transition-law consistency** between `twoFactorNTSStepLaw` and the global two-factor
state process $(N_1(t), N_2(t))$ conditioned on $(N_1(t_m), N_2(t_m)) = \mathrm{state}$
(`Sabino_NCTS.tex`, §4.4, lines 939–940). -/
theorem hasLaw_twoFactorNTS_transition {M_S : ℕ} {t F₀ h₁ h₂ : Fin (M_S + 1) → ℝ}
    {b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ : ℝ} (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂)
    (ht0 : 0 ≤ t 0) (ht_mono : Monotone t) (m : Fin M_S)
    {n₁₀ : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ}
    (hm_n10 : Measurable n₁₀)
    (hind_n10 : IndepFun n₁₀ (fun ω₁ (u : ℝ≥0) ↦ ntsProcess 0 σ₁ α₁ ν₁ u ω₁) (ntsLaw α₁ ν₁))
    (state : ℝ × ℝ) :
    let N₁ : Fin (M_S + 1) →
        ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
        ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) → ℝ :=
      fun j ω ↦ ouSNTSProcess b σ₁ α₁ ν₁ n₁₀ (t j) ω.1
    let N₂ : Fin (M_S + 1) →
        ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
        ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) → ℝ :=
      fun j ω ↦ ntsProcess θ₂ σ₂ α₂ ν₂ (t j) ω.2
    let ΔN₁ : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
        ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) → ℝ :=
      fun ω ↦ ouIncrement b (ntsProcess 0 σ₁ α₁ ν₁) (t m.castSucc) (t m.succ) ω.1
    let ΔN₂ : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
        ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) → ℝ :=
      fun ω ↦ ntsProcess θ₂ σ₂ α₂ ν₂ (t m.succ) ω.2 - ntsProcess θ₂ σ₂ α₂ ν₂ (t m.castSucc) ω.2
    Measure.map
      (fun ω ↦ (Real.exp (-b * (t m.succ - t m.castSucc)) * state.1 + ΔN₁ ω, state.2 + ΔN₂ ω))
      ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) =
      twoFactorNTSStepLaw t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ m state ∧
    (∀ ω, (N₁ m.castSucc ω, N₂ m.castSucc ω) = state →
      (N₁ m.succ ω, N₂ m.succ ω) =
        (Real.exp (-b * (t m.succ - t m.castSucc)) * state.1 + ΔN₁ ω, state.2 + ΔN₂ ω) ∧
      twoFactorNTSSpotOf F₀ h₁ h₂ m.succ (N₁ m.succ ω, N₂ m.succ ω) =
        twoFactorNTSSpotOf F₀ h₁ h₂ m.succ
          (Real.exp (-b * (t m.succ - t m.castSucc)) * state.1 + ΔN₁ ω, state.2 + ΔN₂ ω)) ∧
    IndepFun (fun ω ↦ (N₁ m.castSucc ω, N₂ m.castSucc ω)) (fun ω ↦ (ΔN₁ ω, ΔN₂ ω))
      ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) := by
  intro N₁ N₂ ΔN₁ ΔN₂
  have hlevy₁ := isLevyProcess_ntsProcess 0 σ₁ hα₁0 hα₁1 hν₁
  have hlevy₂ := isLevyProcess_ntsProcess θ₂ σ₂ hα₂0 hα₂1 hν₂
  have hm_cast : 0 ≤ t m.castSucc := ht0.trans (ht_mono (Fin.zero_le _))
  have hcast_succ : t m.castSucc ≤ t m.succ := ht_mono (Fin.castSucc_le_succ m)
  have hm_dt : 0 ≤ t m.succ - t m.castSucc := sub_nonneg.mpr hcast_succ
  have hm_inc₁ := measurable_ouIncrement b hlevy₁ hm_cast hcast_succ
  have hm_int₁ : Measurable (ouSNTSIntegral b σ₁ α₁ ν₁ (t m.succ - t m.castSucc)) := by
    rw [ouSNTSIntegral_def]; exact measurable_ouIntegralProcess b hlevy₁ hm_dt
  have hm_inc₂ : Measurable (fun ω₂ ↦
      ntsProcess θ₂ σ₂ α₂ ν₂ (t m.succ) ω₂ - ntsProcess θ₂ σ₂ α₂ ν₂ (t m.castSucc) ω₂) :=
    (hlevy₂.measurable_eval (hm_cast.trans hcast_succ)).sub (hlevy₂.measurable_eval hm_cast)
  have hm_y₂ := hlevy₂.measurable_eval hm_dt
  refine ⟨?_, ?_, ?_⟩
  · rw [twoFactorNTSStepLaw_def]
    let g₁ : ℝ → ℝ := fun z₁ ↦ Real.exp (-b * (t m.succ - t m.castSucc)) * state.1 + z₁
    let g₂ : ℝ → ℝ := fun z₂ ↦ state.2 + z₂
    have hg₁ : Measurable g₁ := by dsimp only [g₁]; fun_prop
    have hg₂ : Measurable g₂ := by dsimp only [g₂]; fun_prop
    have hmap₁ : Measure.map (g₁ ∘ ouIncrement b (ntsProcess 0 σ₁ α₁ ν₁) (t m.castSucc) (t m.succ))
        (ntsLaw α₁ ν₁) =
        Measure.map (g₁ ∘ ouSNTSIntegral b σ₁ α₁ ν₁ (t m.succ - t m.castSucc)) (ntsLaw α₁ ν₁) := by
      rw [← Measure.map_map hg₁ hm_inc₁,
        (identDistrib_ouIncrement b hlevy₁ hm_cast hcast_succ).map_eq,
        ← ouSNTSIntegral_def, Measure.map_map hg₁ hm_int₁]
    have hmap₂ : Measure.map
        (g₂ ∘ fun ω₂ ↦
          ntsProcess θ₂ σ₂ α₂ ν₂ (t m.succ) ω₂ - ntsProcess θ₂ σ₂ α₂ ν₂ (t m.castSucc) ω₂)
        (ntsLaw α₂ ν₂) =
        Measure.map (g₂ ∘ ntsProcess θ₂ σ₂ α₂ ν₂ (t m.succ - t m.castSucc)) (ntsLaw α₂ ν₂) := by
      rw [← Measure.map_map hg₂ hm_inc₂,
        (hlevy₂.identDistrib_sub hm_cast hcast_succ).map_eq, Measure.map_map hg₂ hm_y₂]
    calc Measure.map
          (fun ω ↦
            (Real.exp (-b * (t m.succ - t m.castSucc)) * state.1 + ΔN₁ ω, state.2 + ΔN₂ ω))
          ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂))
      _ = (Measure.map
            (g₁ ∘ ouIncrement b (ntsProcess 0 σ₁ α₁ ν₁) (t m.castSucc) (t m.succ))
            (ntsLaw α₁ ν₁)).prod
          (Measure.map (g₂ ∘ fun ω₂ ↦
            ntsProcess θ₂ σ₂ α₂ ν₂ (t m.succ) ω₂ - ntsProcess θ₂ σ₂ α₂ ν₂ (t m.castSucc) ω₂)
            (ntsLaw α₂ ν₂)) :=
          (Measure.map_prod_map (ntsLaw α₁ ν₁) (ntsLaw α₂ ν₂)
            (hg₁.comp hm_inc₁) (hg₂.comp hm_inc₂)).symm
      _ = (Measure.map (g₁ ∘ ouSNTSIntegral b σ₁ α₁ ν₁ (t m.succ - t m.castSucc))
            (ntsLaw α₁ ν₁)).prod
          (Measure.map (g₂ ∘ ntsProcess θ₂ σ₂ α₂ ν₂ (t m.succ - t m.castSucc)) (ntsLaw α₂ ν₂)) := by
          rw [hmap₁, hmap₂]
      _ = Measure.map (fun ω ↦
            (Real.exp (-b * (t m.succ - t m.castSucc)) * state.1 +
              ouSNTSIntegral b σ₁ α₁ ν₁ (t m.succ - t m.castSucc) ω.1,
             state.2 + ntsProcess θ₂ σ₂ α₂ ν₂ (t m.succ - t m.castSucc) ω.2))
          ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) :=
          Measure.map_prod_map (ntsLaw α₁ ν₁) (ntsLaw α₂ ν₂) (hg₁.comp hm_int₁) (hg₂.comp hm_y₂)
  · intro ω hstate
    have hs1 : N₁ m.castSucc ω = state.1 := congrArg Prod.fst hstate
    have hs2 : N₂ m.castSucc ω = state.2 := congrArg Prod.snd hstate
    have hN₁_succ : N₁ m.succ ω =
        Real.exp (-b * (t m.succ - t m.castSucc)) * state.1 + ΔN₁ ω := by
      dsimp only [N₁, ΔN₁]
      rw [ouSNTSProcess_def,
        ouProcess_eq_exp_mul_add_ouIncrement b n₁₀ (hlevy₁.isCadlag ω.1) hm_cast hcast_succ,
        ← ouSNTSProcess_def]
      change Real.exp (-b * (t m.succ - t m.castSucc)) * N₁ m.castSucc ω + ΔN₁ ω = _
      rw [hs1]
    have hN₂_succ : N₂ m.succ ω = state.2 + ΔN₂ ω := by
      dsimp only [N₂, ΔN₂]; rw [← hs2]; dsimp only [N₂]; ring
    have hpair : (N₁ m.succ ω, N₂ m.succ ω) =
        (Real.exp (-b * (t m.succ - t m.castSucc)) * state.1 + ΔN₁ ω, state.2 + ΔN₂ ω) :=
      Prod.ext hN₁_succ hN₂_succ
    exact ⟨hpair, congrArg (twoFactorNTSSpotOf F₀ h₁ h₂ m.succ) hpair⟩
  · have hm_X₁ : Measurable (ouProcess b n₁₀ (ntsProcess 0 σ₁ α₁ ν₁) (t m.castSucc)) := by
      rw [show ouProcess b n₁₀ (ntsProcess 0 σ₁ α₁ ν₁) (t m.castSucc) = fun ω ↦
          n₁₀ ω * Real.exp (-b * t m.castSucc) +
            ouIntegralProcess b (ntsProcess 0 σ₁ α₁ ν₁) (t m.castSucc) ω from
        funext (ouProcess_def b n₁₀ (ntsProcess 0 σ₁ α₁ ν₁) (t m.castSucc))]
      exact (hm_n10.mul measurable_const).add (measurable_ouIntegralProcess b hlevy₁ hm_cast)
    have hind₂ : IndepFun (ntsProcess θ₂ σ₂ α₂ ν₂ (t m.castSucc))
        (fun ω₂ ↦ ntsProcess θ₂ σ₂ α₂ ν₂ (t m.succ) ω₂ -
          ntsProcess θ₂ σ₂ α₂ ν₂ (t m.castSucc) ω₂) (ntsLaw α₂ ν₂) := by
      let r : ℝ≥0 := 0
      let s' : ℝ≥0 := ⟨t m.castSucc, hm_cast⟩
      let u' : ℝ≥0 := ⟨t m.succ, hm_cast.trans hcast_succ⟩
      have h0 : ∀ᵐ ω₂ ∂(ntsLaw α₂ ν₂), ntsProcess θ₂ σ₂ α₂ ν₂ (r : ℝ) ω₂ = 0 :=
        ae_of_all _ fun ω₂ ↦ hlevy₂.zero_apply ω₂
      exact hlevy₂.hasIndepIncrements.indepFun_eval_sub (r := r) (s := s') (t := u')
        bot_le (Subtype.mk_le_mk.mpr hcast_succ) h0
    rw [show (fun ω ↦ (N₁ m.castSucc ω, N₂ m.castSucc ω)) =
        fun ω ↦ (ouProcess b n₁₀ (ntsProcess 0 σ₁ α₁ ν₁) (t m.castSucc) ω.1,
          ntsProcess θ₂ σ₂ α₂ ν₂ (t m.castSucc) ω.2) from by
      ext ω <;> simp [N₁, N₂, ouSNTSProcess_def]]
    exact indepFun_prod_pair hm_X₁ hm_inc₁
      (indepFun_ouProcess_ouIncrement b hlevy₁ hm_n10 hind_n10 hm_cast hcast_succ)
      (hlevy₂.measurable_eval hm_cast) hm_inc₂ hind₂

private def twoFactorWeight {M_S : ℕ} (F₀ h₁ h₂ : Fin (M_S + 1) → ℝ)
    (m : Fin (M_S + 1)) (state : ℝ × ℝ) : ℝ :=
  1 + twoFactorNTSSpotOf F₀ h₁ h₂ m state + Real.exp state.2

private lemma twoFactorWeight_ge_one {M_S : ℕ} {F₀ h₁ h₂ : Fin (M_S + 1) → ℝ}
    (hF₀ : ∀ j, 0 < F₀ j) (m : Fin (M_S + 1)) (state : ℝ × ℝ) :
    1 ≤ twoFactorWeight F₀ h₁ h₂ m state := by
  dsimp only [twoFactorWeight, twoFactorNTSSpotOf]
  linarith [mul_nonneg (hF₀ m).le (Real.exp_nonneg (h₁ m + h₂ m + state.1 + state.2)),
    Real.exp_pos state.2]

private lemma payoff_twoFactorWeight_bound {M_S : ℕ} {F₀ h₁ h₂ : Fin (M_S + 1) → ℝ}
    (hF₀ : ∀ j, 0 < F₀ j) (K : ℝ) (j : Fin (M_S + 1)) (s : ℝ × ℝ) :
    max (twoFactorNTSSpotOf F₀ h₁ h₂ j s - K) 0 ≤
      max 1 |K| * twoFactorWeight F₀ h₁ h₂ j s := by
  refine max_le ?_ (mul_nonneg (le_max_of_le_left zero_le_one)
    (zero_le_one.trans (twoFactorWeight_ge_one hF₀ j s)))
  have ha : (1 : ℝ) ≤ max 1 |K| := le_max_left 1 |K|
  have hb' : |K| ≤ max 1 |K| := le_max_right 1 |K|
  have hs : 0 ≤ twoFactorNTSSpotOf F₀ h₁ h₂ j s :=
    mul_nonneg (hF₀ j).le (Real.exp_nonneg _)
  have hw : 1 + twoFactorNTSSpotOf F₀ h₁ h₂ j s ≤ twoFactorWeight F₀ h₁ h₂ j s := by
    dsimp only [twoFactorWeight]; linarith [Real.exp_pos s.2]
  have h1 : twoFactorNTSSpotOf F₀ h₁ h₂ j s - K ≤
      1 * twoFactorNTSSpotOf F₀ h₁ h₂ j s + |K| := by linarith [neg_abs_le K]
  have h2 : 1 * twoFactorNTSSpotOf F₀ h₁ h₂ j s + |K| ≤
      max 1 |K| * (1 + twoFactorNTSSpotOf F₀ h₁ h₂ j s) := by nlinarith
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hw (le_max_of_le_left zero_le_one)))

private def twoFactorStepMap {M_S : ℕ} (t : Fin (M_S + 1) → ℝ)
    (b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ : ℝ) (m : Fin M_S) (s : ℝ × ℝ)
    (ω : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
         ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ))) : ℝ × ℝ :=
  (Real.exp (-b * (t m.succ - t m.castSucc)) * s.1 +
      ouSNTSIntegral b σ₁ α₁ ν₁ (t m.succ - t m.castSucc) ω.1,
   s.2 + ntsProcess θ₂ σ₂ α₂ ν₂ (t m.succ - t m.castSucc) ω.2)

private lemma measurable_twoFactorStepMap {M_S : ℕ} {t : Fin (M_S + 1) → ℝ}
    {b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ : ℝ} (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂)
    (ht : ∀ m : Fin M_S, t m.castSucc ≤ t m.succ) (m : Fin M_S) :
    Measurable (Function.uncurry (twoFactorStepMap t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ m)) ∧
    ∀ s : ℝ × ℝ, Measurable (twoFactorStepMap t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ m s) := by
  have hm_dt : 0 ≤ t m.succ - t m.castSucc := sub_nonneg.mpr (ht m)
  have hmZ₁ : Measurable (ouSNTSIntegral b σ₁ α₁ ν₁ (t m.succ - t m.castSucc)) := by
    rw [ouSNTSIntegral_def]
    exact measurable_ouIntegralProcess b (isLevyProcess_ntsProcess 0 σ₁ hα₁0 hα₁1 hν₁) hm_dt
  have hmY₂ : Measurable (ntsProcess θ₂ σ₂ α₂ ν₂ (t m.succ - t m.castSucc)) :=
    (isLevyProcess_ntsProcess θ₂ σ₂ hα₂0 hα₂1 hν₂).measurable_eval hm_dt
  have hunc : Measurable (Function.uncurry (twoFactorStepMap t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ m)) :=
    ((measurable_const.mul (measurable_fst.comp measurable_fst)).add
      (hmZ₁.comp (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_snd.comp measurable_fst).add (hmY₂.comp (measurable_snd.comp measurable_snd)))
  exact ⟨hunc, fun s ↦ hunc.comp (measurable_const.prodMk measurable_id)⟩

private lemma exp_mul_add_le_exp_add_add_exp {q n₁ n₂ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Real.exp (q * n₁ + n₂) ≤ Real.exp (n₁ + n₂) + Real.exp n₂ := by
  rcases le_or_gt 0 n₁ with hn₁ | hn₁
  · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_add_of_nonneg_right (Real.exp_nonneg _))
  · exact (Real.exp_le_exp.mpr (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hq0 hn₁.le])).trans
      (le_add_of_nonneg_left (Real.exp_nonneg _))

private lemma integrable_mul_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure ν]
    {f : Ω₁ → ℝ} {g : Ω₂ → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f μ)
    (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y) (hgi : Integrable g ν) :
    Integrable (fun ω : Ω₁ × Ω₂ ↦ f ω.1 * g ω.2) (μ.prod ν) := by
  have hm : Measurable (fun ω : Ω₁ × Ω₂ ↦ f ω.1 * g ω.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (f := fun ω : Ω₁ × Ω₂ ↦ f ω.1 * g ω.2)
    (ae_of_all _ fun ω ↦ mul_nonneg (hf0 ω.1) (hg0 ω.2)),
    lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  simp_rw [fun x ↦ show (∫⁻ y, ENNReal.ofReal (f x * g y) ∂ν) =
      ENNReal.ofReal (f x) * ∫⁻ y, ENNReal.ofReal (g y) ∂ν by
    simp_rw [ENNReal.ofReal_mul (hf0 x)]; exact lintegral_const_mul _ hg.ennreal_ofReal]
  rw [lintegral_mul_const _ hf.ennreal_ofReal]
  exact ENNReal.mul_lt_top
    ((hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)).mp hfi.hasFiniteIntegral)
    ((hasFiniteIntegral_iff_ofReal (ae_of_all _ hg0)).mp hgi.hasFiniteIntegral)

private lemma twoFactorWeight_domination {M_S : ℕ} {t F₀ h₁ h₂ : Fin (M_S + 1) → ℝ}
    {b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ : ℝ} (hb : 0 < b) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hcrit₁ : σ₁ ^ 2 / 2 < (1 - α₁) / ν₁) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂)
    (hcrit₂ : θ₂ + σ₂ ^ 2 / 2 < (1 - α₂) / ν₂)
    (ht : ∀ m : Fin M_S, t m.castSucc ≤ t m.succ) (hF₀ : ∀ j, 0 < F₀ j) (m : Fin M_S) :
    ∃ G : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
          ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) → ℝ,
      (∀ ω, 0 ≤ G ω) ∧ Integrable G ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) ∧
      ∀ (state : ℝ × ℝ) (ω),
        twoFactorWeight F₀ h₁ h₂ m.succ
          (twoFactorStepMap t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ m state ω) ≤
          G ω * twoFactorWeight F₀ h₁ h₂ m.castSucc state := by
  have hm_dt : 0 ≤ t m.succ - t m.castSucc := sub_nonneg.mpr (ht m)
  let Z₁ := ouSNTSIntegral b σ₁ α₁ ν₁ (t m.succ - t m.castSucc)
  let Y₂ := ntsProcess θ₂ σ₂ α₂ ν₂ (t m.succ - t m.castSucc)
  have hmZ₁ : Measurable Z₁ := by
    dsimp only [Z₁]; rw [ouSNTSIntegral_def]
    exact measurable_ouIntegralProcess b (isLevyProcess_ntsProcess 0 σ₁ hα₁0 hα₁1 hν₁) hm_dt
  have hmY₂ : Measurable Y₂ :=
    (isLevyProcess_ntsProcess θ₂ σ₂ hα₂0 hα₂1 hν₂).measurable_eval hm_dt
  have hint₁ : Integrable (fun ω₁ ↦ Real.exp (1 * Z₁ ω₁)) (ntsLaw α₁ ν₁) :=
    integrable_exp_mul_ouSNTSIntegral hb hα₁0 hα₁1 hν₁ hm_dt (by simpa using hcrit₁)
  have hint₂ : Integrable (fun ω₂ ↦ Real.exp (1 * Y₂ ω₂)) (ntsLaw α₂ ν₂) :=
    integrable_exp_mul_ntsProcess hα₂0 hα₂1 hν₂ hm_dt (by simpa using hcrit₂)
  let q : ℝ := Real.exp (-b * (t m.succ - t m.castSucc))
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht m])
  let A₂ : ℝ := F₀ m.succ * Real.exp (h₁ m.succ + h₂ m.succ)
  let A₁ : ℝ := A₂ * (F₀ m.castSucc)⁻¹ * Real.exp (-(h₁ m.castSucc + h₂ m.castSucc))
  have hA₂0 : 0 ≤ A₂ := mul_nonneg (hF₀ m.succ).le (Real.exp_nonneg _)
  have hA₁0 : 0 ≤ A₁ := mul_nonneg (mul_nonneg hA₂0 (inv_nonneg.mpr (hF₀ m.castSucc).le))
    (Real.exp_nonneg _)
  let G : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
        ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) → ℝ :=
    fun ω ↦ 1 + (A₁ + A₂) * (Real.exp (1 * Z₁ ω.1) * Real.exp (1 * Y₂ ω.2)) +
      Real.exp (1 * Y₂ ω.2)
  refine ⟨G, fun ω ↦ by dsimp only [G]; positivity, ?_, ?_⟩
  · have hmE₁ : Measurable (fun ω₁ ↦ Real.exp (1 * Z₁ ω₁)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul hmZ₁)
    have hmE₂ : Measurable (fun ω₂ ↦ Real.exp (1 * Y₂ ω₂)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul hmY₂)
    have hprod_int := integrable_mul_prod hmE₁ (fun _ ↦ Real.exp_nonneg _) hint₁
      hmE₂ (fun _ ↦ Real.exp_nonneg _) hint₂
    have hsnd_int : Integrable (fun ω : ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ×
        ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) ↦ Real.exp (1 * Y₂ ω.2))
        ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)) := by
      simpa using integrable_mul_prod measurable_const (fun _ ↦ zero_le_one)
        (integrable_const (1 : ℝ)) hmE₂ (fun _ ↦ Real.exp_nonneg _) hint₂
    exact ((integrable_const (1 : ℝ)).add (hprod_int.const_mul (A₁ + A₂))).add hsnd_int
  · intro state ω
    let step := twoFactorStepMap t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ m state ω
    let W₀ := twoFactorWeight F₀ h₁ h₂ m.castSucc state
    let S₀ := twoFactorNTSSpotOf F₀ h₁ h₂ m.castSucc state
    let E₂ := Real.exp state.2
    have hS₀_nn : 0 ≤ S₀ := mul_nonneg (hF₀ m.castSucc).le (Real.exp_nonneg _)
    have h1_le : 1 ≤ W₀ := by
      dsimp only [W₀, twoFactorWeight]; linarith [hS₀_nn, Real.exp_pos state.2]
    have hS_le : S₀ ≤ W₀ := by
      dsimp only [W₀, twoFactorWeight, S₀]; linarith [Real.exp_pos state.2]
    have hE_le : E₂ ≤ W₀ := by dsimp only [W₀, twoFactorWeight, E₂]; linarith [hS₀_nn]
    have hexp_s12 : Real.exp (state.1 + state.2) =
        (F₀ m.castSucc)⁻¹ * Real.exp (-(h₁ m.castSucc + h₂ m.castSucc)) * S₀ := by
      dsimp only [S₀, twoFactorNTSSpotOf]
      have hne : F₀ m.castSucc ≠ 0 := (hF₀ m.castSucc).ne'
      calc Real.exp (state.1 + state.2)
        _ = Real.exp (-(h₁ m.castSucc + h₂ m.castSucc) +
              (h₁ m.castSucc + h₂ m.castSucc + state.1 + state.2)) := by congr 1; ring
        _ = Real.exp (-(h₁ m.castSucc + h₂ m.castSucc)) *
              Real.exp (h₁ m.castSucc + h₂ m.castSucc + state.1 + state.2) := Real.exp_add _ _
        _ = (F₀ m.castSucc)⁻¹ * Real.exp (-(h₁ m.castSucc + h₂ m.castSucc)) *
              (F₀ m.castSucc * Real.exp (h₁ m.castSucc + h₂ m.castSucc + state.1 + state.2)) := by
            field_simp [hne]
    have hspot_next : twoFactorNTSSpotOf F₀ h₁ h₂ m.succ step ≤
        (A₁ + A₂) * (Real.exp (1 * Z₁ ω.1) * Real.exp (1 * Y₂ ω.2)) * W₀ := by
      have hrew : twoFactorNTSSpotOf F₀ h₁ h₂ m.succ step =
          A₂ * Real.exp (q * state.1 + state.2) *
            (Real.exp (1 * Z₁ ω.1) * Real.exp (1 * Y₂ ω.2)) := by
        dsimp only [step, twoFactorNTSSpotOf, twoFactorStepMap, A₂, q, Z₁, Y₂]
        rw [mul_assoc (F₀ m.succ), mul_assoc (F₀ m.succ), ← Real.exp_add, ← Real.exp_add,
          ← Real.exp_add, one_mul, one_mul]
        congr 2; ring
      have hexp_bound : A₂ * Real.exp (q * state.1 + state.2) ≤ (A₁ + A₂) * W₀ := by
        calc A₂ * Real.exp (q * state.1 + state.2)
          _ ≤ A₂ * (Real.exp (state.1 + state.2) + Real.exp state.2) :=
              mul_le_mul_of_nonneg_left (exp_mul_add_le_exp_add_add_exp hq0.le hq1) hA₂0
          _ = A₁ * S₀ + A₂ * E₂ := by rw [hexp_s12]; dsimp only [A₁, E₂]; ring
          _ ≤ A₁ * W₀ + A₂ * W₀ :=
              add_le_add (mul_le_mul_of_nonneg_left hS_le hA₁0)
                (mul_le_mul_of_nonneg_left hE_le hA₂0)
          _ = (A₁ + A₂) * W₀ := by ring
      rw [hrew]
      exact (mul_le_mul_of_nonneg_right hexp_bound (by positivity)).trans_eq (by ring)
    have he2_next : Real.exp step.2 ≤ Real.exp (1 * Y₂ ω.2) * W₀ := by
      dsimp only [step, twoFactorStepMap, Y₂, E₂]
      rw [one_mul, add_comm, Real.exp_add]
      exact mul_le_mul_of_nonneg_left hE_le (Real.exp_nonneg _)
    dsimp only [twoFactorWeight, G]
    calc 1 + twoFactorNTSSpotOf F₀ h₁ h₂ m.succ step + Real.exp step.2
      _ ≤ W₀ + (A₁ + A₂) * (Real.exp (1 * Z₁ ω.1) * Real.exp (1 * Y₂ ω.2)) * W₀ +
            Real.exp (1 * Y₂ ω.2) * W₀ := add_le_add (add_le_add h1_le hspot_next) he2_next
      _ = (1 + (A₁ + A₂) * (Real.exp (1 * Z₁ ω.1) * Real.exp (1 * Y₂ ω.2)) +
            Real.exp (1 * Y₂ ω.2)) * W₀ := by ring

/-- **Integrability under `twoFactorNTSStepLaw`** of any measurable payoff dominated by the
two-factor Lyapunov weight $1 + S(t_{m+1}, s) + e^{n_2}$ (`Sabino_NCTS.tex`, §4.4). -/
theorem integrable_of_twoFactorGrowth_twoFactorNTSStepLaw {M_S : ℕ}
    {t F₀ h₁ h₂ : Fin (M_S + 1) → ℝ} {b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ : ℝ}
    (hb : 0 < b) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hcrit₁ : σ₁ ^ 2 / 2 < (1 - α₁) / ν₁) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂)
    (hcrit₂ : θ₂ + σ₂ ^ 2 / 2 < (1 - α₂) / ν₂)
    (ht : ∀ m : Fin M_S, t m.castSucc ≤ t m.succ) (hF₀ : ∀ j, 0 < F₀ j) (m : Fin M_S)
    (state : ℝ × ℝ) {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bound : ∃ C : ℝ, ∀ s : ℝ × ℝ,
      |f s| ≤ C * (1 + twoFactorNTSSpotOf F₀ h₁ h₂ m.succ s + Real.exp s.2)) :
    Integrable f (twoFactorNTSStepLaw t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ m state) := by
  obtain ⟨C, hC⟩ := hf_bound
  have hm_next := (measurable_twoFactorStepMap (b := b) (σ₁ := σ₁) (θ₂ := θ₂) (σ₂ := σ₂)
    hα₁0 hα₁1 hν₁ hα₂0 hα₂1 hν₂ ht m).2 state
  rw [twoFactorNTSStepLaw_def]
  change Integrable f (Measure.map (twoFactorStepMap t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ m state)
    ((ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)))
  rw [integrable_map_measure hf_meas.aestronglyMeasurable hm_next.aemeasurable]
  obtain ⟨G, _, hG_int, hG_dom⟩ :=
    twoFactorWeight_domination (F₀ := F₀) (h₁ := h₁) (h₂ := h₂) hb hα₁0 hα₁1 hν₁ hcrit₁
      hα₂0 hα₂1 hν₂ hcrit₂ ht hF₀ m
  refine (hG_int.const_mul (max C 0 * twoFactorWeight F₀ h₁ h₂ m.castSucc state)).mono'
    (hf_meas.comp hm_next).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Function.comp_apply, Real.norm_eq_abs]
  have hW_nn : 0 ≤ twoFactorWeight F₀ h₁ h₂ m.succ
      (twoFactorStepMap t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ m state ω) :=
    zero_le_one.trans (twoFactorWeight_ge_one hF₀ m.succ _)
  calc |f (twoFactorStepMap t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ m state ω)|
    _ ≤ max C 0 * twoFactorWeight F₀ h₁ h₂ m.succ
          (twoFactorStepMap t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ m state ω) :=
        (hC _).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hW_nn)
    _ ≤ max C 0 * (G ω * twoFactorWeight F₀ h₁ h₂ m.castSucc state) :=
        mul_le_mul_of_nonneg_left (hG_dom state ω) (le_max_right C 0)
    _ = max C 0 * twoFactorWeight F₀ h₁ h₂ m.castSucc state * G ω := by ring

private lemma twoFactorStep_ops {M_S : ℕ} {t F₀ h₁ h₂ : Fin (M_S + 1) → ℝ}
    {b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ K : ℝ} (hb : 0 < b) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hcrit₁ : σ₁ ^ 2 / 2 < (1 - α₁) / ν₁) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂)
    (hcrit₂ : θ₂ + σ₂ ^ 2 / 2 < (1 - α₂) / ν₂)
    (ht : ∀ m : Fin M_S, t m.castSucc ≤ t m.succ) (hF₀ : ∀ j, 0 < F₀ j) (mf : Fin M_S)
    {g : ℝ × ℝ → ℝ} (hgm : Measurable g) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s, |g s| ≤ C * twoFactorWeight F₀ h₁ h₂ mf.succ s) :
    Measurable (fun s ↦ ∫ s', g s' ∂twoFactorNTSStepLaw t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ mf s) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s,
      |(∫ s', g s' ∂twoFactorNTSStepLaw t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ mf s) +
        max (twoFactorNTSSpotOf F₀ h₁ h₂ mf.castSucc s - K) 0| ≤
        M * twoFactorWeight F₀ h₁ h₂ mf.castSucc s := by
  let law := twoFactorNTSStepLaw t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂
  let step := twoFactorStepMap t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ mf
  let μ := (ntsLaw α₁ ν₁).prod (ntsLaw α₂ ν₂)
  obtain ⟨hm_unc, hm_s⟩ := measurable_twoFactorStepMap (b := b) (σ₁ := σ₁) (θ₂ := θ₂) (σ₂ := σ₂)
    hα₁0 hα₁1 hν₁ hα₂0 hα₂1 hν₂ ht mf
  have hint_eq : ∀ s, (∫ s', g s' ∂law mf s) = ∫ ω, g (step s ω) ∂μ := fun s ↦ by
    dsimp only [law, step, μ]
    rw [twoFactorNTSStepLaw_def]
    exact integral_map (hm_s s).aemeasurable hgm.aestronglyMeasurable
  have hmeas : Measurable (fun s ↦ ∫ s', g s' ∂law mf s) := by
    rw [show (fun s ↦ ∫ s', g s' ∂law mf s) = fun s ↦ ∫ ω, g (step s ω) ∂μ from funext hint_eq]
    have hsm : StronglyMeasurable (Function.uncurry fun s ω ↦ g (step s ω)) :=
      (hgm.comp hm_unc).stronglyMeasurable
    exact hsm.integral_prod_right.measurable
  obtain ⟨G, hG0, hG_int, hG_dom⟩ :=
    twoFactorWeight_domination (F₀ := F₀) (h₁ := h₁) (h₂ := h₂) hb hα₁0 hα₁1 hν₁ hcrit₁
      hα₂0 hα₂1 hν₂ hcrit₂ ht hF₀ mf
  let I_G := ∫ ω, G ω ∂μ
  have hIG0 : 0 ≤ I_G := integral_nonneg hG0
  refine ⟨hmeas, C * I_G +
    max 1 |K|, add_nonneg (mul_nonneg hC0 hIG0) (le_max_of_le_left zero_le_one),
    fun s ↦ ?_⟩
  have hint_step : Integrable (fun ω ↦ g (step s ω)) μ := by
    have hi := integrable_of_twoFactorGrowth_twoFactorNTSStepLaw hb hα₁0 hα₁1 hν₁ hcrit₁
      hα₂0 hα₂1 hν₂ hcrit₂ ht hF₀ mf s hgm ⟨C, hC⟩
    rw [twoFactorNTSStepLaw_def] at hi
    exact (integrable_map_measure hgm.aestronglyMeasurable (hm_s s).aemeasurable).mp hi
  have hint_bound : |∫ s', g s' ∂law mf s| ≤ C * I_G * twoFactorWeight F₀ h₁ h₂ mf.castSucc s := by
    rw [hint_eq s]
    calc |∫ ω, g (step s ω) ∂μ|
      _ ≤ ∫ ω, (C * twoFactorWeight F₀ h₁ h₂ mf.castSucc s) * G ω ∂μ :=
          abs_integral_le_integral_abs.trans
            (integral_mono hint_step.abs (hG_int.const_mul _) fun ω ↦
              (hC _).trans ((mul_le_mul_of_nonneg_left (hG_dom s ω) hC0).trans_eq (by ring)))
      _ = C * I_G * twoFactorWeight F₀ h₁ h₂ mf.castSucc s := by rw [integral_const_mul]; ring
  calc |(∫ s', g s' ∂law mf s) + max (twoFactorNTSSpotOf F₀ h₁ h₂ mf.castSucc s - K) 0|
    _ ≤ |∫ s', g s' ∂law mf s| + |max (twoFactorNTSSpotOf F₀ h₁ h₂ mf.castSucc s - K) 0| :=
        abs_add_le _ _
    _ ≤ C * I_G * twoFactorWeight F₀ h₁ h₂ mf.castSucc s +
          max 1 |K| * twoFactorWeight F₀ h₁ h₂ mf.castSucc s := by
        rw [abs_of_nonneg (le_max_right (twoFactorNTSSpotOf F₀ h₁ h₂ mf.castSucc s - K) 0)]
        exact add_le_add hint_bound (payoff_twoFactorWeight_bound hF₀ K mf.castSucc s)
    _ = (C * I_G + max 1 |K|) * twoFactorWeight F₀ h₁ h₂ mf.castSucc s := by ring

private lemma swingValue_twoFactorNTS_props {M_S : ℕ} {t F₀ h₁ h₂ : Fin (M_S + 1) → ℝ}
    {b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ K : ℝ} (hb : 0 < b) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hcrit₁ : σ₁ ^ 2 / 2 < (1 - α₁) / ν₁) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂)
    (hcrit₂ : θ₂ + σ₂ ^ 2 / 2 < (1 - α₂) / ν₂)
    (ht : ∀ m : Fin M_S, t m.castSucc ≤ t m.succ) (hF₀ : ∀ j, 0 < F₀ j) :
    ∀ (k : ℕ) (hk : k ≤ M_S) (n : ℕ),
      let idx : Fin (M_S + 1) := ⟨M_S - k, by omega⟩
      Measurable (fun s ↦ swingValue (twoFactorNTSSpotOf F₀ h₁ h₂)
        (twoFactorNTSStepLaw t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂) K n s idx) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ × ℝ,
        |swingValue (twoFactorNTSSpotOf F₀ h₁ h₂)
          (twoFactorNTSStepLaw t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂) K n s idx| ≤
          C * twoFactorWeight F₀ h₁ h₂ idx s := by
  let spot := twoFactorNTSSpotOf F₀ h₁ h₂
  let law := twoFactorNTSStepLaw t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂
  intro k
  induction k with
  | zero =>
      intro hk n
      have hlast : (⟨M_S - 0, by omega⟩ : Fin (M_S + 1)) = Fin.last M_S := by ext; simp
      rw [hlast]
      cases n with
      | zero =>
          simp only [swingValue_zero_rights]
          exact ⟨measurable_const, 0, le_rfl, fun _ ↦ by simp⟩
      | succ n =>
          simp only [swingValue_last]
          have hm : Measurable (fun s ↦ max (spot (Fin.last M_S) s - K) 0) := by
            dsimp only [spot, twoFactorNTSSpotOf]; fun_prop
          refine ⟨hm, max 1 |K|, le_max_of_le_left zero_le_one, fun s ↦ ?_⟩
          rw [abs_of_nonneg (le_max_right _ _)]
          exact payoff_twoFactorWeight_bound hF₀ K (Fin.last M_S) s
  | succ k ih =>
      intro hk n
      have hk_lt : k < M_S := by omega
      have hk_le : k ≤ M_S := by omega
      let mf : Fin M_S := ⟨M_S - (k + 1), by omega⟩
      have hmf_succ : mf.succ = (⟨M_S - k, by omega⟩ : Fin (M_S + 1)) := by
        ext; dsimp only [mf, Fin.val_succ]; omega
      have hmf_cast : mf.castSucc = (⟨M_S - (k + 1), by omega⟩ : Fin (M_S + 1)) := by
        ext; dsimp only [mf, Fin.val_castSucc]
      rw [← hmf_cast]
      cases n with
      | zero =>
          simp only [swingValue_zero_rights]
          exact ⟨measurable_const, 0, le_rfl, fun _ ↦ by simp⟩
      | succ n =>
          obtain ⟨hm1, C₁, hC₁0, hC₁⟩ := ih hk_le (n + 1)
          obtain ⟨hm0, C₀, hC₀0, hC₀⟩ := ih hk_le n
          rw [← hmf_succ] at hm1 hm0 hC₁ hC₀
          obtain ⟨hm_int1, M₁, hM₁0, hM₁⟩ := twoFactorStep_ops (K := K) hb hα₁0 hα₁1 hν₁ hcrit₁
            hα₂0 hα₂1 hν₂ hcrit₂ ht hF₀ mf hm1 hC₁0 hC₁
          obtain ⟨hm_int0, M₀, hM₀0, hM₀⟩ := twoFactorStep_ops (K := K) hb hα₁0 hα₁1 hν₁ hcrit₁
            hα₂0 hα₂1 hν₂ hcrit₂ ht hF₀ mf hm0 hC₀0 hC₀
          have hpay_m : Measurable (fun s ↦ max (spot mf.castSucc s - K) 0) := by
            dsimp only [spot, twoFactorNTSSpotOf]; fun_prop
          have hm_tot : Measurable (fun s ↦ swingValue spot law K (n + 1) s mf.castSucc) := by
            simp_rw [swingValue_castSucc]
            exact hm_int1.max (hm_int0.add hpay_m)
          refine ⟨hm_tot, max M₁ M₀, le_max_of_le_left hM₁0, fun s ↦ ?_⟩
          rw [abs_of_nonneg (swingValue_nonneg _ _ _ _ _ _), swingValue_castSucc]
          have hW_nn : 0 ≤ twoFactorWeight F₀ h₁ h₂ mf.castSucc s :=
            zero_le_one.trans (twoFactorWeight_ge_one hF₀ mf.castSucc s)
          refine max_le ?_ ((le_abs_self _).trans ((hM₀ s).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hW_nn)))
          exact ((le_abs_self _).trans (abs_le_abs_of_nonneg
            (integral_nonneg fun _ ↦ swingValue_nonneg _ _ _ _ _ _)
            (le_add_of_nonneg_right (le_max_right _ _)))).trans
            ((hM₁ s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hW_nn))

/-- **Automatic integrability of `swingValue`** under the canonical two-factor NTS transition
kernel `twoFactorNTSStepLaw` when $\frac{1}{2}\sigma_1^2 < \frac{1-\alpha_1}{\nu_1}$ and
$\theta_2 + \frac{1}{2}\sigma_2^2 < \frac{1-\alpha_2}{\nu_2}$ (`Sabino_NCTS.tex`, §4.4). -/
theorem integrable_swingValue_twoFactorNTSStepLaw {M_S : ℕ} {t F₀ h₁ h₂ : Fin (M_S + 1) → ℝ}
    {b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ : ℝ} (hb : 0 < b) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hcrit₁ : σ₁ ^ 2 / 2 < (1 - α₁) / ν₁) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂)
    (hcrit₂ : θ₂ + σ₂ ^ 2 / 2 < (1 - α₂) / ν₂)
    (ht : ∀ m : Fin M_S, t m.castSucc ≤ t m.succ) (hF₀ : ∀ j, 0 < F₀ j)
    (K : ℝ) (n : ℕ) (m : Fin M_S) (state : ℝ × ℝ) :
    Integrable (fun state' ↦ swingValue (twoFactorNTSSpotOf F₀ h₁ h₂)
        (twoFactorNTSStepLaw t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂) K n state' m.succ)
      (twoFactorNTSStepLaw t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ m state) := by
  have hk_le : M_S - (m.succ : ℕ) ≤ M_S := Nat.sub_le _ _
  obtain ⟨hm, C, _, hC⟩ := swingValue_twoFactorNTS_props (K := K) hb hα₁0 hα₁1 hν₁ hcrit₁
    hα₂0 hα₂1 hν₂ hcrit₂ ht hF₀ (M_S - (m.succ : ℕ)) hk_le n
  have hidx : (⟨M_S - (M_S - (m.succ : ℕ)), by omega⟩ : Fin (M_S + 1)) = m.succ := by
    ext; have := m.isLt; simp only [Fin.val_succ]; omega
  rw [hidx] at hm hC
  exact integrable_of_twoFactorGrowth_twoFactorNTSStepLaw hb hα₁0 hα₁1 hν₁ hcrit₁
    hα₂0 hα₂1 hν₂ hcrit₂ ht hF₀ m state hm ⟨C, hC⟩

/-- **Monotonicity in remaining rights for the two-factor NTS swing option**
(`Sabino_NCTS.tex`, §4.4). -/
theorem swingValue_twoFactorNTS_mono_rights {M_S : ℕ} {t F₀ h₁ h₂ : Fin (M_S + 1) → ℝ}
    {b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ : ℝ} (hb : 0 < b) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hcrit₁ : σ₁ ^ 2 / 2 < (1 - α₁) / ν₁) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂)
    (hcrit₂ : θ₂ + σ₂ ^ 2 / 2 < (1 - α₂) / ν₂)
    (ht : ∀ m : Fin M_S, t m.castSucc ≤ t m.succ) (hF₀ : ∀ j, 0 < F₀ j)
    (K : ℝ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (state : ℝ × ℝ) (m : Fin (M_S + 1)) :
    swingValue (twoFactorNTSSpotOf F₀ h₁ h₂)
      (twoFactorNTSStepLaw t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂) K n₁ state m ≤
    swingValue (twoFactorNTSSpotOf F₀ h₁ h₂)
      (twoFactorNTSStepLaw t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂) K n₂ state m :=
  swingValue_mono_rights (twoFactorNTSSpotOf F₀ h₁ h₂)
    (twoFactorNTSStepLaw t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂) K
    (fun n mf sf ↦ integrable_swingValue_twoFactorNTSStepLaw hb hα₁0 hα₁1 hν₁ hcrit₁
      hα₂0 hα₂1 hν₂ hcrit₂ ht hF₀ K n mf sf)
    hn state m

/-- **Full-swing call-strip identity (`120-120` swing contract) for the two-factor NTS model**
(`Sabino_NCTS.tex`, line 968). -/
theorem swingValue_twoFactorNTS_full_rights_eq_callStrip {M_S : ℕ}
    {t F₀ h₁ h₂ : Fin (M_S + 1) → ℝ} {b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂ : ℝ}
    (hb : 0 < b) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hν₁ : 0 < ν₁)
    (hcrit₁ : σ₁ ^ 2 / 2 < (1 - α₁) / ν₁) (hα₂0 : 0 < α₂) (hα₂1 : α₂ < 1) (hν₂ : 0 < ν₂)
    (hcrit₂ : θ₂ + σ₂ ^ 2 / 2 < (1 - α₂) / ν₂)
    (ht : ∀ m : Fin M_S, t m.castSucc ≤ t m.succ) (hF₀ : ∀ j, 0 < F₀ j)
    (K : ℝ) {n : ℕ} {m : Fin (M_S + 1)} (hfull : M_S + 1 - (m : ℕ) ≤ n) (state : ℝ × ℝ) :
    swingValue (twoFactorNTSSpotOf F₀ h₁ h₂)
      (twoFactorNTSStepLaw t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂) K n state m =
    callStripValue (twoFactorNTSSpotOf F₀ h₁ h₂)
      (twoFactorNTSStepLaw t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂) K state m := by
  let spot := twoFactorNTSSpotOf F₀ h₁ h₂
  let law := twoFactorNTSStepLaw t b σ₁ α₁ ν₁ θ₂ σ₂ α₂ ν₂
  have hint_sw : ∀ n' mf sf,
      Integrable (fun s' ↦ swingValue spot law K n' s' mf.succ) (law mf sf) :=
    fun n' mf sf ↦ integrable_swingValue_twoFactorNTSStepLaw hb hα₁0 hα₁1 hν₁ hcrit₁
      hα₂0 hα₂1 hν₂ hcrit₂ ht hF₀ K n' mf sf
  have hstrip_props : ∀ (k : ℕ) (hk : k ≤ M_S),
      let idx : Fin (M_S + 1) := ⟨M_S - k, by omega⟩
      Measurable (fun s ↦ callStripValue spot law K s idx) ∧
      ∀ s : ℝ × ℝ, callStripValue spot law K s idx ≤ swingValue spot law K (k + 1) s idx := by
    intro k
    induction k with
    | zero =>
        intro hk
        have hlast : (⟨M_S - 0, by omega⟩ : Fin (M_S + 1)) = Fin.last M_S := by ext; simp
        rw [hlast]
        refine ⟨?_, fun s ↦ ?_⟩
        · simp only [callStripValue_last]
          dsimp only [spot, twoFactorNTSSpotOf]; fun_prop
        · simp only [callStripValue_last, swingValue_last, le_rfl]
    | succ k ih =>
        intro hk
        have hk_le : k ≤ M_S := by omega
        let mf : Fin M_S := ⟨M_S - (k + 1), by omega⟩
        have hmf_succ : mf.succ = (⟨M_S - k, by omega⟩ : Fin (M_S + 1)) := by
          ext; dsimp only [mf, Fin.val_succ]; omega
        have hmf_cast : mf.castSucc = (⟨M_S - (k + 1), by omega⟩ : Fin (M_S + 1)) := by
          ext; dsimp only [mf, Fin.val_castSucc]
        obtain ⟨hm_ih, hle_ih⟩ := ih hk_le
        rw [← hmf_succ] at hm_ih hle_ih
        obtain ⟨_, C₀, hC₀0, hC₀⟩ := swingValue_twoFactorNTS_props (K := K) hb hα₁0 hα₁1 hν₁
          hcrit₁ hα₂0 hα₂1 hν₂ hcrit₂ ht hF₀ k hk_le (k + 1)
        rw [← hmf_succ] at hC₀
        have hcs_bound : ∀ s', |callStripValue spot law K s' mf.succ| ≤
            C₀ * twoFactorWeight F₀ h₁ h₂ mf.succ s' := fun s' ↦ by
          rw [abs_of_nonneg (callStripValue_nonneg _ _ _ _ _)]
          exact (hle_ih s').trans ((le_abs_self _).trans (hC₀ s'))
        obtain ⟨hm_int, _, _, _⟩ := twoFactorStep_ops (K := K) hb hα₁0 hα₁1 hν₁ hcrit₁
          hα₂0 hα₂1 hν₂ hcrit₂ ht hF₀ mf hm_ih hC₀0 hcs_bound
        rw [← hmf_cast]
        have hm_tot : Measurable (fun s ↦ callStripValue spot law K s mf.castSucc) := by
          simp_rw [callStripValue_castSucc]
          exact hm_int.add (by dsimp only [spot, twoFactorNTSSpotOf]; fun_prop)
        refine ⟨hm_tot, fun s ↦ ?_⟩
        rw [callStripValue_castSucc, swingValue_castSucc]
        have hint_cs : Integrable (fun s' ↦ callStripValue spot law K s' mf.succ) (law mf s) :=
          integrable_of_twoFactorGrowth_twoFactorNTSStepLaw hb hα₁0 hα₁1 hν₁ hcrit₁
            hα₂0 hα₂1 hν₂ hcrit₂ ht hF₀ mf s hm_ih ⟨C₀, hcs_bound⟩
        exact le_max_of_le_right
          (add_le_add (integral_mono hint_cs (hint_sw (k + 1) mf s) hle_ih) le_rfl)
  refine swingValue_full_rights_eq_callStrip spot law K hint_sw (fun mf sf ↦ ?_) hfull state
  have hk_le : M_S - (mf.succ : ℕ) ≤ M_S := Nat.sub_le _ _
  obtain ⟨hm_cs, hle_cs⟩ := hstrip_props (M_S - (mf.succ : ℕ)) hk_le
  obtain ⟨_, C, _, hC⟩ := swingValue_twoFactorNTS_props (K := K) hb hα₁0 hα₁1 hν₁ hcrit₁
    hα₂0 hα₂1 hν₂ hcrit₂ ht hF₀ (M_S - (mf.succ : ℕ)) hk_le (M_S - (mf.succ : ℕ) + 1)
  have hidx : (⟨M_S - (M_S - (mf.succ : ℕ)), by omega⟩ : Fin (M_S + 1)) = mf.succ := by
    ext; have := mf.isLt; simp only [Fin.val_succ]; omega
  rw [hidx] at hm_cs hle_cs hC
  exact integrable_of_twoFactorGrowth_twoFactorNTSStepLaw hb hα₁0 hα₁1 hν₁ hcrit₁
    hα₂0 hα₂1 hν₂ hcrit₂ ht hF₀ mf sf hm_cs ⟨C, fun s' ↦ by
      rw [abs_of_nonneg (callStripValue_nonneg _ _ _ _ _)]
      exact (hle_cs s').trans ((le_abs_self _).trans (hC s'))⟩

/-- **Full-swing call-strip identity (`120-120` swing contract) for the two-factor NIG model**
($\alpha_1 = \alpha_2 = 1/2$, `Sabino_NCTS.tex`, lines 939, 968). -/
theorem swingValue_twoFactorNIG_full_rights_eq_callStrip {M_S : ℕ}
    {t F₀ h₁ h₂ : Fin (M_S + 1) → ℝ} {b σ₁ ν₁ θ₂ σ₂ ν₂ : ℝ}
    (hb : 0 < b) (hν₁ : 0 < ν₁) (hcrit₁ : σ₁ ^ 2 / 2 < (1 - 1 / 2) / ν₁)
    (hν₂ : 0 < ν₂) (hcrit₂ : θ₂ + σ₂ ^ 2 / 2 < (1 - 1 / 2) / ν₂)
    (ht : ∀ m : Fin M_S, t m.castSucc ≤ t m.succ) (hF₀ : ∀ j, 0 < F₀ j)
    (K : ℝ) {n : ℕ} {m : Fin (M_S + 1)} (hfull : M_S + 1 - (m : ℕ) ≤ n) (state : ℝ × ℝ) :
    swingValue (twoFactorNTSSpotOf F₀ h₁ h₂)
      (twoFactorNTSStepLaw t b σ₁ (1 / 2) ν₁ θ₂ σ₂ (1 / 2) ν₂) K n state m =
    callStripValue (twoFactorNTSSpotOf F₀ h₁ h₂)
      (twoFactorNTSStepLaw t b σ₁ (1 / 2) ν₁ θ₂ σ₂ (1 / 2) ν₂) K state m :=
  swingValue_twoFactorNTS_full_rights_eq_callStrip hb (by norm_num) (by norm_num) hν₁ hcrit₁
    (by norm_num) (by norm_num) hν₂ hcrit₂ ht hF₀ K hfull state

end SwingOptionsTwoFactor
end Papers.arxiv_2105_03071
