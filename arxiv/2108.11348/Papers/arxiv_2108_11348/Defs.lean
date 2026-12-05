module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Non-Parametric Quickest Mean Change Detection", arXiv:2108.11348 (v1),
   https://arxiv.org/abs/2108.11348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.ChangePoint
public import PaperLib.Statistics.Sequential.WaldIdentity
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi

/-!
# Core Definitions for Non-Parametric Quickest Mean Change Detection

This module formalizes the canonical probability-space setup, performance metrics, uncertainty
classes, and sequential test procedures from Sections II and III of Yuchen Liang and Venugopal V.
Veeravalli, *Non-Parametric Quickest Mean Change Detection* (`arXiv:2108.11348v1`).

## Main declarations

- Observation space and change-point laws: `obsFiltration`, `preChangeMeasure`,
  `changePointMeasure`.
- Performance metrics and feasible stopping rules: `arl`, `far`, `postChangeDelay`,
  `condDelayEssSup`, `wadd`, `feasibleStoppingTimes`.
- CuSum and uncertainty-class predicates: `cusumStat`, `cusumRule`, `IsJSBounded`, `IsWSBounded`.
- Mean-change problem and MCT definitions: `meanThresholdClass`, `boundedMeanThresholdClass`,
  `deltaGap`, `mctIncrement`, `mctProcess`, `mctRule`, `mctPartialSum`, `twoSidedExitTime`,
  `r0Param`, `mctThresholdApprox`, `mctThresholdEq`, `scanMean`, `scanRule`.

## Source correspondence

From `amain.tex` (`arXiv:2108.11348v1`):

- Section II (`sec:qcd-distuc`, lines 128–227): change-point measures, `WADD`, `FAR`, CuSum
  statistic `\label{cusum_stat}`, stopping rule `\label{defstoppingrule}`, JS-boundedness
  (Definition 2.1), and WS-boundedness (Definition 2.2, `\label{wsb:kl,wsb:exp,eq:KLdef}`).
- Section III (`sec:mc-prob`, lines 268–291, 448–462, 528–579, 606–623): `\label{f1constraint}`,
  `Δ`, `\label{balpha}`, `\label{stat}`, `\label{eq:Zidef}`, `\label{MCT:stopping}`,
  `\label{tau_prime}`, `\label{rdef}`, `\label{thr_set}`.
- Section IV (`sec:num-res`, lines 807–815): scan statistic test `\label{scan-stat}`.

## Formalization Notes

None in this module (discrepancies in Lemma 2.1, Theorem 2.3, and Theorem 3.1 are formalized in
`NonstationaryQCD.lean` and `KnownPreChange.lean` and documented in
`README.md#formalization-notes`).
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_11348

/-! ### Observation filtration and change-point product measures -/

section ProbabilitySetup

/-- The natural filtration `ℱ_t = σ(X_1, ..., X_t)` on the observation sequence space `ℕ → ℝ`,
where coordinate `ω n` represents observation `X_{n + 1}` (`obsFiltration 0 = ⊥`). -/
noncomputable def obsFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  prefixFiltration (fun n (ω : ℕ → ℝ) ↦ ω n) measurable_pi_apply

/-- Definitional formula for `obsFiltration`. -/
theorem obsFiltration_def :
    obsFiltration = prefixFiltration (fun n (ω : ℕ → ℝ) ↦ ω n) measurable_pi_apply := by rfl

/-- At time `0`, `obsFiltration 0 = ⊥`. -/
@[simp]
theorem obsFiltration_zero : obsFiltration 0 = ⊥ :=
  prefixFiltration_zero _ _

/-- Coordinate `ω k` is `obsFiltration n`-measurable whenever `k < n`. -/
theorem measurable_obsFiltration_of_lt {k n : ℕ} (hk : k < n) :
    Measurable[obsFiltration n] (fun ω : ℕ → ℝ ↦ ω k) :=
  measurable_prefixFiltration_of_lt _ measurable_pi_apply hk

/-- Coordinate `ω k` is `obsFiltration (k + 1)`-measurable. -/
theorem measurable_obsFiltration_succ (k : ℕ) :
    Measurable[obsFiltration (k + 1)] (fun ω : ℕ → ℝ ↦ ω k) :=
  measurable_prefixFiltration_succ _ measurable_pi_apply k

/-- The infinite-horizon pre-change law `ℙ_∞^{P₀}` with independent marginals
`X_{t+1} ~ P₀ t`. -/
noncomputable def preChangeMeasure (P₀ : ℕ → Measure ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi P₀

/-- Definitional formula for `preChangeMeasure`. -/
theorem preChangeMeasure_def (P₀ : ℕ → Measure ℝ) :
    preChangeMeasure P₀ = Measure.infinitePi P₀ := by rfl

instance isProbabilityMeasure_preChangeMeasure (P₀ : ℕ → Measure ℝ)
    [∀ t, IsProbabilityMeasure (P₀ t)] : IsProbabilityMeasure (preChangeMeasure P₀) := by
  rw [preChangeMeasure_def]
  infer_instance

/-- The change-point product measure `ℙ_ν^{P₀, P₁}` (`1 ≤ ν`) under which `ω t ~ P₀ t` for
`t + 1 < ν` (i.e. `X_1, ..., X_{ν-1}`) and `ω t ~ P₁ t` for `ν ≤ t + 1` (`X_ν, X_{ν+1}, ...`). -/
noncomputable def changePointMeasure (P₀ P₁ : ℕ → Measure ℝ) (ν : ℕ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun t : ℕ ↦ if t + 1 < ν then P₀ t else P₁ t)

/-- Definitional formula for `changePointMeasure`. -/
theorem changePointMeasure_def (P₀ P₁ : ℕ → Measure ℝ) (ν : ℕ) :
    changePointMeasure P₀ P₁ ν =
      Measure.infinitePi (fun t : ℕ ↦ if t + 1 < ν then P₀ t else P₁ t) := by rfl

instance isProbabilityMeasure_changePointMeasure (P₀ P₁ : ℕ → Measure ℝ) (ν : ℕ)
    [∀ t, IsProbabilityMeasure (P₀ t)] [∀ t, IsProbabilityMeasure (P₁ t)] :
    IsProbabilityMeasure (changePointMeasure P₀ P₁ ν) := by
  rw [changePointMeasure_def]
  have : ∀ t : ℕ, IsProbabilityMeasure (if t + 1 < ν then P₀ t else P₁ t) := fun t ↦ by
    split_ifs <;> infer_instance
  infer_instance

/-- When `ν ≤ 1`, `changePointMeasure P₀ P₁ ν` has all post-change marginals `P₁`. -/
theorem changePointMeasure_one (P₀ P₁ : ℕ → Measure ℝ) :
    changePointMeasure P₀ P₁ 1 = Measure.infinitePi P₁ := by
  simp [changePointMeasure_def]

/-- Coordinate projections `ω ↦ ω t` are mutually independent under `preChangeMeasure P₀`. -/
theorem iIndepFun_preChangeMeasure (P₀ : ℕ → Measure ℝ)
    [∀ t, IsProbabilityMeasure (P₀ t)] :
    iIndepFun (fun t (ω : ℕ → ℝ) ↦ ω t) (preChangeMeasure P₀) := by
  rw [preChangeMeasure_def]
  exact iIndepFun_infinitePi (P := P₀) (X := fun _ x ↦ x) fun _ ↦ measurable_id

/-- Coordinate projections `ω ↦ ω t` are mutually independent under `changePointMeasure P₀ P₁ ν`. -/
theorem iIndepFun_changePointMeasure (P₀ P₁ : ℕ → Measure ℝ) (ν : ℕ)
    [∀ t, IsProbabilityMeasure (P₀ t)] [∀ t, IsProbabilityMeasure (P₁ t)] :
    iIndepFun (fun t (ω : ℕ → ℝ) ↦ ω t) (changePointMeasure P₀ P₁ ν) := by
  rw [changePointMeasure_def]
  have : ∀ t : ℕ, IsProbabilityMeasure (if t + 1 < ν then P₀ t else P₁ t) := fun t ↦ by
    split_ifs <;> infer_instance
  exact iIndepFun_infinitePi
    (P := fun t ↦ if t + 1 < ν then P₀ t else P₁ t) (X := fun _ x ↦ x) fun _ ↦ measurable_id

/-- Under `preChangeMeasure P₀`, each coordinate `ω t` has law `P₀ t`. -/
theorem map_eval_preChangeMeasure (P₀ : ℕ → Measure ℝ) [∀ t, IsProbabilityMeasure (P₀ t)]
    (t : ℕ) : (preChangeMeasure P₀).map (fun ω : ℕ → ℝ ↦ ω t) = P₀ t := by
  rw [preChangeMeasure_def]
  simpa using Measure.infinitePi_map_eval (μ := P₀) t

/-- Under `changePointMeasure P₀ P₁ ν`, coordinate `ω t` has law `P₀ t` if `t + 1 < ν` else
`P₁ t`. -/
theorem map_eval_changePointMeasure (P₀ P₁ : ℕ → Measure ℝ) (ν : ℕ)
    [∀ t, IsProbabilityMeasure (P₀ t)] [∀ t, IsProbabilityMeasure (P₁ t)] (t : ℕ) :
    (changePointMeasure P₀ P₁ ν).map (fun ω : ℕ → ℝ ↦ ω t) =
      if t + 1 < ν then P₀ t else P₁ t := by
  rw [changePointMeasure_def]
  have : ∀ s : ℕ, IsProbabilityMeasure (if s + 1 < ν then P₀ s else P₁ s) := fun s ↦ by
    split_ifs <;> infer_instance
  simpa using Measure.infinitePi_map_eval (μ := fun s ↦ if s + 1 < ν then P₀ s else P₁ s) t

end ProbabilitySetup

/-! ### ARL, FAR, WADD, and feasible stopping times -/

section PerformanceMetrics

/-- Average run length `𝔼_P[τ]` in `ℝ≥0∞`. -/
noncomputable def arl (P : Measure (ℕ → ℝ)) (τ : (ℕ → ℝ) → WithTop ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (τ ω) ∂P

/-- Definitional formula for `arl`. -/
theorem arl_def (P : Measure (ℕ → ℝ)) (τ : (ℕ → ℝ) → WithTop ℕ) :
    arl P τ = ∫⁻ ω, ENat.toENNReal (τ ω) ∂P := by rfl

/-- False alarm rate `FAR^{P₀}(τ) = 1 / 𝔼_∞^{P₀}[τ]` in `ℝ≥0∞`. -/
noncomputable def far (P₀ : ℕ → Measure ℝ) (τ : (ℕ → ℝ) → WithTop ℕ) : ℝ≥0∞ :=
  (arl (preChangeMeasure P₀) τ)⁻¹

/-- Definitional formula for `far`. -/
theorem far_def (P₀ : ℕ → Measure ℝ) (τ : (ℕ → ℝ) → WithTop ℕ) :
    far P₀ τ = (arl (preChangeMeasure P₀) τ)⁻¹ := by rfl

/-- For `0 < α`, `far P₀ τ ≤ ENNReal.ofReal α` iff
`ENNReal.ofReal α⁻¹ ≤ arl (preChangeMeasure P₀) τ`. -/
theorem far_le_ofReal_iff {P₀ : ℕ → Measure ℝ} {τ : (ℕ → ℝ) → WithTop ℕ} {α : ℝ}
    (hα : 0 < α) :
    far P₀ τ ≤ ENNReal.ofReal α ↔ ENNReal.ofReal α⁻¹ ≤ arl (preChangeMeasure P₀) τ := by
  rw [far_def, ← ENNReal.inv_le_inv, inv_inv, ENNReal.ofReal_inv_of_pos hα]

/-- Post-change delay `(τ - ν + 1)^+` in `ℝ≥0∞` for `1 ≤ ν`. -/
noncomputable def postChangeDelay (ν : ℕ) (τ : (ℕ → ℝ) → WithTop ℕ) (ω : ℕ → ℝ) : ℝ≥0∞ :=
  match τ ω with
  | ⊤ => ⊤
  | (k : ℕ) => ((k + 1 - ν : ℕ) : ℝ≥0∞)

/-- When `τ ω = ⊤`, `postChangeDelay ν τ ω = ⊤`. -/
@[simp]
theorem postChangeDelay_top {ν : ℕ} {τ : (ℕ → ℝ) → WithTop ℕ} {ω : ℕ → ℝ}
    (h : τ ω = ⊤) : postChangeDelay ν τ ω = ⊤ := by
  simp [postChangeDelay, h]

/-- When `τ ω = (k : WithTop ℕ)`, `postChangeDelay ν τ ω = ((k + 1 - ν : ℕ) : ℝ≥0∞)`. -/
@[simp]
theorem postChangeDelay_coe {ν k : ℕ} {τ : (ℕ → ℝ) → WithTop ℕ} {ω : ℕ → ℝ}
    (h : τ ω = (k : WithTop ℕ)) :
    postChangeDelay ν τ ω = ((k + 1 - ν : ℕ) : ℝ≥0∞) := by
  simp [postChangeDelay, h]

/-- When `ν = 1`, `postChangeDelay 1 τ ω = ENat.toENNReal (τ ω)`. -/
@[simp]
theorem postChangeDelay_one (τ : (ℕ → ℝ) → WithTop ℕ) (ω : ℕ → ℝ) :
    postChangeDelay 1 τ ω = ENat.toENNReal (τ ω) := by
  cases h : τ ω with
  | top => exact (postChangeDelay_top h).trans ENat.toENNReal_top.symm
  | coe k =>
      rw [postChangeDelay_coe h, Nat.add_sub_cancel]
      exact (ENat.toENNReal_coe k).symm

/-- Measurability of `postChangeDelay ν τ` from measurability of `τ`. -/
theorem measurable_postChangeDelay {ν : ℕ} {τ : (ℕ → ℝ) → WithTop ℕ} (hτ : Measurable τ) :
    Measurable (postChangeDelay ν τ) := by
  have hcomp : postChangeDelay ν τ =
      (fun t : WithTop ℕ ↦
        match t with | ⊤ => (⊤ : ℝ≥0∞) | (k : ℕ) => ((k + 1 - ν : ℕ) : ℝ≥0∞)) ∘ τ := by
    ext ω; cases h : τ ω <;> simp [postChangeDelay, h]
  rw [hcomp]
  exact (measurable_of_countable _).comp hτ

/-- Essential supremum of conditional post-change delay
`ess sup 𝔼_ν[(τ - ν + 1)^+ | X_1, ..., X_{ν-1}]` in `ℝ≥0∞`, expressed without integrability
truncation as the supremum over `obsFiltration (ν - 1)`-measurable positive-probability events `A`
of `(∫⁻ ω in A, postChangeDelay ν τ ω ∂P) / P A`. -/
noncomputable def condDelayEssSup (P₀ P₁ : ℕ → Measure ℝ) (ν : ℕ)
    (τ : (ℕ → ℝ) → WithTop ℕ) : ℝ≥0∞ :=
  let P := changePointMeasure P₀ P₁ ν
  ⨆ (A : Set (ℕ → ℝ)) (_ : MeasurableSet[obsFiltration (ν - 1)] A) (_ : P A ≠ 0),
    (∫⁻ ω in A, postChangeDelay ν τ ω ∂P) / P A

/-- Definitional formula for `condDelayEssSup`. -/
theorem condDelayEssSup_def (P₀ P₁ : ℕ → Measure ℝ) (ν : ℕ)
    (τ : (ℕ → ℝ) → WithTop ℕ) :
    condDelayEssSup P₀ P₁ ν τ =
      ⨆ (A : Set (ℕ → ℝ)) (_ : MeasurableSet[obsFiltration (ν - 1)] A)
        (_ : changePointMeasure P₀ P₁ ν A ≠ 0),
        (∫⁻ ω in A, postChangeDelay ν τ ω ∂changePointMeasure P₀ P₁ ν) /
          changePointMeasure P₀ P₁ ν A := by rfl

/-- Any `obsFiltration (ν - 1)`-measurable event `A` of positive measure gives a lower bound on
`condDelayEssSup`. -/
theorem div_setLIntegral_le_condDelayEssSup {P₀ P₁ : ℕ → Measure ℝ} {ν : ℕ}
    {τ : (ℕ → ℝ) → WithTop ℕ} {A : Set (ℕ → ℝ)}
    (hA : MeasurableSet[obsFiltration (ν - 1)] A)
    (hP : changePointMeasure P₀ P₁ ν A ≠ 0) :
    (∫⁻ ω in A, postChangeDelay ν τ ω ∂changePointMeasure P₀ P₁ ν) /
        changePointMeasure P₀ P₁ ν A ≤
      condDelayEssSup P₀ P₁ ν τ := by
  rw [condDelayEssSup_def]
  exact le_iSup_of_le A <| le_iSup_of_le hA <| le_iSup_of_le hP le_rfl

/-- Taking `A = Set.univ` shows `∫⁻ ω, postChangeDelay ν τ ω ∂P ≤ condDelayEssSup P₀ P₁ ν τ`. -/
theorem lintegral_postChangeDelay_le_condDelayEssSup (P₀ P₁ : ℕ → Measure ℝ) (ν : ℕ)
    [∀ t, IsProbabilityMeasure (P₀ t)] [∀ t, IsProbabilityMeasure (P₁ t)]
    (τ : (ℕ → ℝ) → WithTop ℕ) :
    ∫⁻ ω, postChangeDelay ν τ ω ∂changePointMeasure P₀ P₁ ν ≤ condDelayEssSup P₀ P₁ ν τ := by
  have hle := div_setLIntegral_le_condDelayEssSup (P₀ := P₀) (P₁ := P₁) (ν := ν) (τ := τ)
    (A := Set.univ) MeasurableSet.univ (by simp)
  simpa using hle

/-- At `ν = 1`, `condDelayEssSup` equals the unconditional expected delay
`∫⁻ ω, ENat.toENNReal (τ ω)`. -/
theorem condDelayEssSup_one (P₀ P₁ : ℕ → Measure ℝ)
    [∀ t, IsProbabilityMeasure (P₀ t)] [∀ t, IsProbabilityMeasure (P₁ t)]
    (τ : (ℕ → ℝ) → WithTop ℕ) :
    condDelayEssSup P₀ P₁ 1 τ = ∫⁻ ω, ENat.toENNReal (τ ω) ∂changePointMeasure P₀ P₁ 1 := by
  refine le_antisymm ?_ ?_
  · rw [condDelayEssSup_def]
    refine iSup_le fun A ↦ iSup_le fun hA ↦ iSup_le fun hP ↦ ?_
    rw [Nat.sub_self, obsFiltration_zero] at hA
    rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
    · exact absurd measure_empty hP
    · simp
  · have hle := lintegral_postChangeDelay_le_condDelayEssSup P₀ P₁ 1 τ
    simpa [postChangeDelay_one] using hle

/-- When `postChangeDelay ν τ` has finite `condDelayEssSup` and is integrable, `condDelayEssSup`
equals `ENNReal.ofReal (essSup P[delay | obsFiltration (ν - 1)] P)`. -/
theorem condDelayEssSup_eq_ofReal_essSup_condExp {P₀ P₁ : ℕ → Measure ℝ} {ν : ℕ}
    [∀ t, IsProbabilityMeasure (P₀ t)] [∀ t, IsProbabilityMeasure (P₁ t)]
    {τ : (ℕ → ℝ) → WithTop ℕ}
    (hint : Integrable (fun ω ↦ (postChangeDelay ν τ ω).toReal) (changePointMeasure P₀ P₁ ν))
    (hne_top : ∀ᵐ ω ∂changePointMeasure P₀ P₁ ν, postChangeDelay ν τ ω ≠ ⊤)
    (hfin : condDelayEssSup P₀ P₁ ν τ ≠ ⊤) :
    condDelayEssSup P₀ P₁ ν τ =
      ENNReal.ofReal (essSup ((changePointMeasure P₀ P₁ ν)[fun ω ↦
        (postChangeDelay ν τ ω).toReal | obsFiltration (ν - 1)]) (changePointMeasure P₀ P₁ ν)) := by
  set P := changePointMeasure P₀ P₁ ν
  set m := obsFiltration (ν - 1)
  have hm : m ≤ MeasurableSpace.pi := obsFiltration.le (ν - 1)
  set g : (ℕ → ℝ) → ℝ := P[fun ω ↦ (postChangeDelay ν τ ω).toReal | m]
  have hg_nn : ∀ᵐ ω ∂P, 0 ≤ g ω :=
    condExp_nonneg (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
  have h_int_eq : ∀ {A : Set (ℕ → ℝ)}, MeasurableSet[m] A →
      ∫⁻ ω in A, postChangeDelay ν τ ω ∂P = ENNReal.ofReal (∫ ω in A, g ω ∂P) := by
    intro A hA
    rw [lintegral_congr_ae (ae_restrict_of_ae (hne_top.mono fun ω hω ↦
        (ENNReal.ofReal_toReal hω).symm)),
      ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg),
      ← setIntegral_condExp hm hint hA]
  have h_ae_le : ∀ᵐ ω ∂P, g ω ≤ (condDelayEssSup P₀ P₁ ν τ).toReal := by
    by_contra hnot
    rw [ae_iff] at hnot
    have hpos : 0 < P {ω | (condDelayEssSup P₀ P₁ ν τ).toReal < g ω} :=
      pos_iff_ne_zero.mpr (by simpa [not_le] using hnot)
    set A := {ω : ℕ → ℝ | (condDelayEssSup P₀ P₁ ν τ).toReal < g ω}
    have hc_sm : StronglyMeasurable[m] (fun _ : ℕ → ℝ ↦ (condDelayEssSup P₀ P₁ ν τ).toReal) :=
      @stronglyMeasurable_const (ℕ → ℝ) ℝ m _ _
    have hA_meas : MeasurableSet[m] A := hc_sm.measurableSet_lt stronglyMeasurable_condExp
    have hle_sup := div_setLIntegral_le_condDelayEssSup (P₀ := P₀) (P₁ := P₁) (ν := ν)
      (τ := τ) hA_meas hpos.ne'
    rw [h_int_eq hA_meas] at hle_sup
    have hlt_int :
        (condDelayEssSup P₀ P₁ ν τ).toReal * P.real A < ∫ ω in A, g ω ∂P := by
      have hPA_pos : 0 < P.real A := ENNReal.toReal_pos hpos.ne' (measure_ne_top P A)
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      have hdiff_int : IntegrableOn (fun ω ↦ g ω - (condDelayEssSup P₀ P₁ ν τ).toReal) A P :=
        integrable_condExp.integrableOn.sub (integrable_const _)
      have hdiff_pos :
          0 < ∫ ω in A, (g ω - (condDelayEssSup P₀ P₁ ν τ).toReal) ∂P := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae]
        · have hsub : A ⊆ Function.support (fun ω ↦ g ω - (condDelayEssSup P₀ P₁ ν τ).toReal) :=
            fun ω hω ↦ sub_ne_zero.mpr (ne_of_gt hω)
          exact hpos.trans_le (measure_mono (Set.subset_inter hsub Subset.rfl))
        · refine (ae_restrict_mem (hm A hA_meas)).mono fun ω hω ↦ sub_nonneg.mpr hω.le
        · exact hdiff_int
      rw [integral_sub integrable_condExp.integrableOn (integrable_const _).integrableOn]
        at hdiff_pos
      linarith
    have hgt : condDelayEssSup P₀ P₁ ν τ <
        (ENNReal.ofReal (∫ ω in A, g ω ∂P)) / P A := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hpos.ne') (Or.inl (measure_ne_top P A)),
        ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal (measure_ne_top P A),
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (mul_nonneg ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg) hlt_int)).mpr hlt_int
    exact absurd hle_sup (not_le_of_gt hgt)
  have hg_bdd : IsBoundedUnder (· ≤ ·) (ae P) g := ⟨_, h_ae_le⟩
  have hg_cobdd : IsCoboundedUnder (· ≤ ·) (ae P) g :=
    isCoboundedUnder_le_of_eventually_le (ae P) hg_nn
  refine le_antisymm ?_ ?_
  · rw [condDelayEssSup_def]
    refine iSup_le fun A ↦ iSup_le fun hA ↦ iSup_le fun hPA ↦ ?_
    have hPA_ne_top : P A ≠ ⊤ := measure_ne_top P A
    rw [ENNReal.div_le_iff hPA hPA_ne_top, h_int_eq hA,
      ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
        (ae_restrict_of_ae hg_nn)]
    have h_ae : ∀ᵐ ω ∂P, ENNReal.ofReal (g ω) ≤ ENNReal.ofReal (essSup g P) :=
      (ae_le_essSup (μ := P) (f := g) hg_bdd).mono fun ω hω ↦ ENNReal.ofReal_le_ofReal hω
    calc ∫⁻ ω in A, ENNReal.ofReal (g ω) ∂P
        ≤ ∫⁻ _ in A, ENNReal.ofReal (essSup g P) ∂P :=
          setLIntegral_mono_ae aemeasurable_const (h_ae.mono fun ω hω _ ↦ hω)
      _ = ENNReal.ofReal (essSup g P) * P A := by simp
  · exact ENNReal.ofReal_le_of_le_toReal (essSup_le_of_ae_le _ h_ae_le hg_cobdd)

/-- Lorden's worst-case average detection delay
`WADD^{P₀, P₁}(τ) = sup_{ν ≥ 1} ess sup 𝔼_ν[(τ - ν + 1)^+ | X_1, ..., X_{ν-1}]`. -/
noncomputable def wadd (P₀ P₁ : ℕ → Measure ℝ) (τ : (ℕ → ℝ) → WithTop ℕ) : ℝ≥0∞ :=
  ⨆ ν ∈ Set.Ici (1 : ℕ), condDelayEssSup P₀ P₁ ν τ

/-- Definitional formula for `wadd`. -/
theorem wadd_def (P₀ P₁ : ℕ → Measure ℝ) (τ : (ℕ → ℝ) → WithTop ℕ) :
    wadd P₀ P₁ τ = ⨆ ν ∈ Set.Ici (1 : ℕ), condDelayEssSup P₀ P₁ ν τ := by rfl

/-- For every `ν ≥ 1`, `condDelayEssSup P₀ P₁ ν τ ≤ wadd P₀ P₁ τ`. -/
theorem condDelayEssSup_le_wadd (P₀ P₁ : ℕ → Measure ℝ) {ν : ℕ} (hν : 1 ≤ ν)
    (τ : (ℕ → ℝ) → WithTop ℕ) :
    condDelayEssSup P₀ P₁ ν τ ≤ wadd P₀ P₁ τ :=
  le_biSup (fun k ↦ condDelayEssSup P₀ P₁ k τ) hν

/-- Expected delay at `ν = 1` lower-bounds `wadd`. -/
theorem arl_one_le_wadd (P₀ P₁ : ℕ → Measure ℝ)
    [∀ t, IsProbabilityMeasure (P₀ t)] [∀ t, IsProbabilityMeasure (P₁ t)]
    (τ : (ℕ → ℝ) → WithTop ℕ) :
    arl (changePointMeasure P₀ P₁ 1) τ ≤ wadd P₀ P₁ τ := by
  rw [arl_def, ← condDelayEssSup_one P₀ P₁ τ]
  exact condDelayEssSup_le_wadd P₀ P₁ le_rfl τ

/-- The feasible set `𝒞_α^{𝒫₀}` of `obsFiltration`-stopping times satisfying
`sup_{P₀} FAR^{P₀}(τ) ≤ α`. -/
def feasibleStoppingTimes (𝒫₀ : Set (Measure ℝ)) (α : ℝ) :
    Set ((ℕ → ℝ) → WithTop ℕ) :=
  {τ | IsStoppingTime obsFiltration τ ∧
    ∀ P₀ : ℕ → Measure ℝ, (∀ t, P₀ t ∈ 𝒫₀) → far P₀ τ ≤ ENNReal.ofReal α}

/-- Membership characterization of `feasibleStoppingTimes`. -/
@[simp]
theorem mem_feasibleStoppingTimes_iff {𝒫₀ : Set (Measure ℝ)} {α : ℝ}
    {τ : (ℕ → ℝ) → WithTop ℕ} :
    τ ∈ feasibleStoppingTimes 𝒫₀ α ↔
      IsStoppingTime obsFiltration τ ∧
        ∀ P₀ : ℕ → Measure ℝ, (∀ t, P₀ t ∈ 𝒫₀) → far P₀ τ ≤ ENNReal.ofReal α := by rfl

end PerformanceMetrics

/-! ### CuSum statistic, JS-boundedness, and WS-boundedness -/

section UncertaintyClasses

/-- CuSum test statistic `Λ^{P₀, P₁}(t)` using log-likelihood ratio increments `llr P₁ P₀ (ω n)`. -/
noncomputable def cusumStat (P₀ P₁ : Measure ℝ) : ℕ → (ℕ → ℝ) → ℝ :=
  cusumProcess (fun n (ω : ℕ → ℝ) ↦ llr P₁ P₀ (ω n))

/-- Definitional formula for `cusumStat`. -/
theorem cusumStat_def (P₀ P₁ : Measure ℝ) :
    cusumStat P₀ P₁ = cusumProcess (fun n (ω : ℕ → ℝ) ↦ llr P₁ P₀ (ω n)) := by rfl

/-- At `t = 0`, `cusumStat P₀ P₁ 0 ω = 0`. -/
@[simp]
theorem cusumStat_zero (P₀ P₁ : Measure ℝ) (ω : ℕ → ℝ) : cusumStat P₀ P₁ 0 ω = 0 := by
  rw [cusumStat_def, cusumProcess_zero]

/-- Recursive update `cusumStat P₀ P₁ (t + 1) ω = max (cusumStat P₀ P₁ t ω + llr P₁ P₀ (ω t)) 0`. -/
@[simp]
theorem cusumStat_succ (P₀ P₁ : Measure ℝ) (t : ℕ) (ω : ℕ → ℝ) :
    cusumStat P₀ P₁ (t + 1) ω = max (cusumStat P₀ P₁ t ω + llr P₁ P₀ (ω t)) 0 := by
  rw [cusumStat_def, cusumProcess_succ]

/-- CuSum stopping rule `τ(Λ^{P₀, P₁}, b)` in `WithTop ℕ`. -/
noncomputable def cusumRule (P₀ P₁ : Measure ℝ) (b : ℝ) : (ℕ → ℝ) → WithTop ℕ :=
  cusumStoppingTime (fun n (ω : ℕ → ℝ) ↦ llr P₁ P₀ (ω n)) b

/-- Definitional formula for `cusumRule`. -/
theorem cusumRule_def (P₀ P₁ : Measure ℝ) (b : ℝ) :
    cusumRule P₀ P₁ b = cusumStoppingTime (fun n (ω : ℕ → ℝ) ↦ llr P₁ P₀ (ω n)) b := by rfl

/-- `cusumRule P₀ P₁ b` is a stopping time for `obsFiltration`. -/
theorem isStoppingTime_cusumRule (P₀ P₁ : Measure ℝ) (b : ℝ) :
    IsStoppingTime obsFiltration (cusumRule P₀ P₁ b) :=
  isStoppingTime_cusumStoppingTime
    (fun n ↦ (measurable_llr P₁ P₀).stronglyMeasurable.comp_measurable
      (measurable_obsFiltration_succ n)) b

/-- Definition 2.1: `(𝒫₀, 𝒫₁)` is jointly stochastically (JS) bounded by `(P₀Bar, P₁Bar)`,
expressed using `ENNReal.ofReal h < P₁Bar.rnDeriv P₀Bar x` so `⊤` Radon–Nikodym values are guarded
against `ENNReal.toReal ⊤ = 0`. -/
def IsJSBounded (𝒫₀ 𝒫₁ : Set (Measure ℝ)) (P₀Bar P₁Bar : Measure ℝ) : Prop :=
  P₀Bar ∈ 𝒫₀ ∧ P₁Bar ∈ 𝒫₁ ∧
    ∀ P₀ ∈ 𝒫₀, ∀ P₁ ∈ 𝒫₁, ∀ h : ℝ, 0 < h →
      P₀ {x | ENNReal.ofReal h < P₁Bar.rnDeriv P₀Bar x} ≤
          P₀Bar {x | ENNReal.ofReal h < P₁Bar.rnDeriv P₀Bar x} ∧
        P₁Bar {x | ENNReal.ofReal h < P₁Bar.rnDeriv P₀Bar x} ≤
          P₁ {x | ENNReal.ofReal h < P₁Bar.rnDeriv P₀Bar x}

/-- Characterization of `IsJSBounded`. -/
@[simp]
theorem isJSBounded_iff {𝒫₀ 𝒫₁ : Set (Measure ℝ)} {P₀Bar P₁Bar : Measure ℝ} :
    IsJSBounded 𝒫₀ 𝒫₁ P₀Bar P₁Bar ↔
      P₀Bar ∈ 𝒫₀ ∧ P₁Bar ∈ 𝒫₁ ∧
        ∀ P₀ ∈ 𝒫₀, ∀ P₁ ∈ 𝒫₁, ∀ h : ℝ, 0 < h →
          P₀ {x | ENNReal.ofReal h < P₁Bar.rnDeriv P₀Bar x} ≤
              P₀Bar {x | ENNReal.ofReal h < P₁Bar.rnDeriv P₀Bar x} ∧
            P₁Bar {x | ENNReal.ofReal h < P₁Bar.rnDeriv P₀Bar x} ≤
              P₁ {x | ENNReal.ofReal h < P₁Bar.rnDeriv P₀Bar x} := by rfl

/-- Definition 2.2: `(𝒫₀, 𝒫₁)` is weakly stochastically (WS) bounded by `(tP₀, tP₁)`.
We use `ℝ≥0∞` addition `klDiv tP₁ tP₀ + klDiv P₁ tP₁ ≤ klDiv P₁ tP₀` together with finiteness
so `∞ - ∞` never occurs, and `lintegral` for `L^{tP₀, tP₁}` so expectation inequalities are
guarded against non-integrability. -/
def IsWSBounded (𝒫₀ 𝒫₁ : Set (Measure ℝ)) (tP₀ tP₁ : Measure ℝ) : Prop :=
  tP₀ ∈ 𝒫₀ ∧ tP₁ ∈ 𝒫₁ ∧
    (∀ P₁ ∈ 𝒫₁, klDiv P₁ tP₀ ≠ ⊤ ∧ klDiv P₁ tP₁ ≠ ⊤ ∧
      klDiv tP₁ tP₀ + klDiv P₁ tP₁ ≤ klDiv P₁ tP₀) ∧
    (∀ P₀ ∈ 𝒫₀, (∫⁻ x, tP₁.rnDeriv tP₀ x ∂P₀ ≤ ∫⁻ x, tP₁.rnDeriv tP₀ x ∂tP₀) ∧
      (∫⁻ x, tP₁.rnDeriv tP₀ x ∂tP₀ = 1))

/-- Characterization of `IsWSBounded`. -/
@[simp]
theorem isWSBounded_iff {𝒫₀ 𝒫₁ : Set (Measure ℝ)} {tP₀ tP₁ : Measure ℝ} :
    IsWSBounded 𝒫₀ 𝒫₁ tP₀ tP₁ ↔
      tP₀ ∈ 𝒫₀ ∧ tP₁ ∈ 𝒫₁ ∧
        (∀ P₁ ∈ 𝒫₁, klDiv P₁ tP₀ ≠ ⊤ ∧ klDiv P₁ tP₁ ≠ ⊤ ∧
          klDiv tP₁ tP₀ + klDiv P₁ tP₁ ≤ klDiv P₁ tP₀) ∧
        (∀ P₀ ∈ 𝒫₀, (∫⁻ x, tP₁.rnDeriv tP₀ x ∂P₀ ≤ ∫⁻ x, tP₁.rnDeriv tP₀ x ∂tP₀) ∧
          (∫⁻ x, tP₁.rnDeriv tP₀ x ∂tP₀ = 1)) := by rfl

end UncertaintyClasses

/-! ### Mean-change problem, MCT statistic, and scan statistic -/

section MeanChangeDefinitions

/-- Post-change uncertainty set `ℳ₁ = {P : 𝔼^P[X] ≥ η}` of probability measures with finite first
moment at least `η`. -/
def meanThresholdClass (η : ℝ) : Set (Measure ℝ) :=
  {P | IsProbabilityMeasure P ∧ Integrable (id : ℝ → ℝ) P ∧ η ≤ ∫ x, x ∂P}

/-- Membership characterization of `meanThresholdClass`. -/
@[simp]
theorem mem_meanThresholdClass_iff {η : ℝ} {P : Measure ℝ} :
    P ∈ meanThresholdClass η ↔
      IsProbabilityMeasure P ∧ Integrable (id : ℝ → ℝ) P ∧ η ≤ ∫ x, x ∂P := by rfl

/-- Bounded-support post-change class `{P ∈ ℳ₁ : X ∈ [0, 1] a.s.}` for Section III-C. -/
def boundedMeanThresholdClass (η : ℝ) : Set (Measure ℝ) :=
  {P | IsProbabilityMeasure P ∧ (∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) ∧ η ≤ ∫ x, x ∂P}

/-- Membership characterization of `boundedMeanThresholdClass`. -/
@[simp]
theorem mem_boundedMeanThresholdClass_iff {η : ℝ} {P : Measure ℝ} :
    P ∈ boundedMeanThresholdClass η ↔
      IsProbabilityMeasure P ∧ (∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) ∧ η ≤ ∫ x, x ∂P := by rfl

/-- Every measure in `boundedMeanThresholdClass η` lies in `meanThresholdClass η`. -/
theorem boundedMeanThresholdClass_subset_meanThresholdClass (η : ℝ) :
    boundedMeanThresholdClass η ⊆ meanThresholdClass η := by
  intro P hP
  rcases mem_boundedMeanThresholdClass_iff.mp hP with ⟨hprob, hsupp, hmean⟩
  have hint : Integrable (id : ℝ → ℝ) P := by
    refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
    filter_upwards [hsupp] with x hx
    simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  exact ⟨hprob, hint, hmean⟩

/-- Half of the worst-case mean-change gap `Δ = (η - μ₀) / 2`. -/
noncomputable def deltaGap (μ₀ η : ℝ) : ℝ := (η - μ₀) / 2

/-- Definitional formula for `deltaGap`. -/
theorem deltaGap_def (μ₀ η : ℝ) : deltaGap μ₀ η = (η - μ₀) / 2 := by rfl

/-- Centered MCT observation increment `Z_{n+1} = X_{n+1} - (μ₀ + η) / 2`. -/
noncomputable def mctIncrement (μ₀ η : ℝ) (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ω n - (μ₀ + η) / 2

/-- Definitional formula for `mctIncrement`. -/
theorem mctIncrement_apply (μ₀ η : ℝ) (n : ℕ) (ω : ℕ → ℝ) :
    mctIncrement μ₀ η n ω = ω n - (μ₀ + η) / 2 := by rfl

/-- Measurability of `mctIncrement`. -/
theorem measurable_mctIncrement (μ₀ η : ℝ) (n : ℕ) : Measurable (mctIncrement μ₀ η n) :=
  (measurable_pi_apply n).sub measurable_const

/-- The MCT test statistic `Λ̃^{μ₀, η}(t) = (Λ̃^{μ₀, η}(t-1) + Z_t)^+`. -/
noncomputable def mctProcess (μ₀ η : ℝ) : ℕ → (ℕ → ℝ) → ℝ :=
  cusumProcess (mctIncrement μ₀ η)

/-- Definitional formula for `mctProcess`. -/
theorem mctProcess_def (μ₀ η : ℝ) :
    mctProcess μ₀ η = cusumProcess (mctIncrement μ₀ η) := by rfl

/-- At `t = 0`, `mctProcess μ₀ η 0 ω = 0`. -/
@[simp]
theorem mctProcess_zero (μ₀ η : ℝ) (ω : ℕ → ℝ) : mctProcess μ₀ η 0 ω = 0 := by
  rw [mctProcess_def, cusumProcess_zero]

/-- Recursive step
`mctProcess μ₀ η (t + 1) ω = max (mctProcess μ₀ η t ω + mctIncrement μ₀ η t ω) 0`. -/
@[simp]
theorem mctProcess_succ (μ₀ η : ℝ) (t : ℕ) (ω : ℕ → ℝ) :
    mctProcess μ₀ η (t + 1) ω = max (mctProcess μ₀ η t ω + mctIncrement μ₀ η t ω) 0 := by
  rw [mctProcess_def, cusumProcess_succ]

/-- The MCT stopping rule `τ(Λ̃^{μ₀, η}, b)`. -/
noncomputable def mctRule (μ₀ η b : ℝ) : (ℕ → ℝ) → WithTop ℕ :=
  cusumStoppingTime (mctIncrement μ₀ η) b

/-- Definitional formula for `mctRule`. -/
theorem mctRule_def (μ₀ η b : ℝ) :
    mctRule μ₀ η b = cusumStoppingTime (mctIncrement μ₀ η) b := by rfl

/-- `mctRule μ₀ η b` is an `obsFiltration`-stopping time. -/
theorem isStoppingTime_mctRule (μ₀ η b : ℝ) :
    IsStoppingTime obsFiltration (mctRule μ₀ η b) :=
  isStoppingTime_cusumStoppingTime
    (fun n ↦ (measurable_obsFiltration_succ n).stronglyMeasurable.sub stronglyMeasurable_const) b

/-- Partial sum process `S_t = ∑_{i=1}^t Z_i` of centered MCT increments. -/
noncomputable def mctPartialSum (μ₀ η : ℝ) : ℕ → (ℕ → ℝ) → ℝ :=
  partialSumProcess (mctIncrement μ₀ η)

/-- Definitional formula for `mctPartialSum`. -/
theorem mctPartialSum_def (μ₀ η : ℝ) :
    mctPartialSum μ₀ η = partialSumProcess (mctIncrement μ₀ η) := by rfl

/-- Evaluation of `mctPartialSum μ₀ η n ω`. -/
@[simp]
theorem mctPartialSum_apply (μ₀ η : ℝ) (n : ℕ) (ω : ℕ → ℝ) :
    mctPartialSum μ₀ η n ω = ∑ k ∈ Finset.range n, (ω k - (μ₀ + η) / 2) := by rfl

/-- Supplementary two-sided exit time `τ'(b) = inf {t ≥ 1 : S_t ∉ (0, b)}`. -/
noncomputable def twoSidedExitTime (μ₀ η b : ℝ) (ω : ℕ → ℝ) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | 1 ≤ t ∧ mctPartialSum μ₀ η t ω ∉ Set.Ioo 0 b})

/-- Definitional formula for `twoSidedExitTime`. -/
theorem twoSidedExitTime_def (μ₀ η b : ℝ) (ω : ℕ → ℝ) :
    twoSidedExitTime μ₀ η b ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {t : ℕ | 1 ≤ t ∧ mctPartialSum μ₀ η t ω ∉ Set.Ioo 0 b}) := by rfl

/-- `twoSidedExitTime` is always at least `1`. -/
theorem one_le_twoSidedExitTime (μ₀ η b : ℝ) (ω : ℕ → ℝ) :
    (1 : WithTop ℕ) ≤ twoSidedExitTime μ₀ η b ω := by
  rw [twoSidedExitTime_def]
  refine le_sInf ?_
  rintro _ ⟨t, ht, rfl⟩
  exact Nat.cast_le.mpr ht.1

/-- Characterization of `twoSidedExitTime μ₀ η b ω ≤ n`. -/
theorem twoSidedExitTime_le_iff {μ₀ η b : ℝ} {n : ℕ} {ω : ℕ → ℝ} :
    twoSidedExitTime μ₀ η b ω ≤ (n : WithTop ℕ) ↔
      ∃ t, 1 ≤ t ∧ t ≤ n ∧ mctPartialSum μ₀ η t ω ∉ Set.Ioo 0 b := by
  classical
  rw [twoSidedExitTime_def]
  let S : Set ℕ := {t : ℕ | 1 ≤ t ∧ mctPartialSum μ₀ η t ω ∉ Set.Ioo 0 b}
  change sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) ≤ (n : WithTop ℕ) ↔ ∃ t, 1 ≤ t ∧ t ≤ n ∧ _
  constructor
  · intro hle
    by_cases hne : S.Nonempty
    · have hmem := Nat.sInf_mem hne
      have h_eq : sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) = ((sInf S : ℕ) : WithTop ℕ) := by
        refine le_antisymm (sInf_le (Set.mem_image_of_mem _ hmem)) (le_sInf ?_)
        rintro _ ⟨t, ht, rfl⟩
        exact Nat.cast_le.mpr (Nat.sInf_le ht)
      rw [h_eq, Nat.cast_le] at hle
      exact ⟨_, hmem.1, hle, hmem.2⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Set.image_empty, sInf_empty, top_le_iff] at hle
      exact absurd hle WithTop.coe_ne_top
  · rintro ⟨t, ht1, htn, hnot⟩
    have htS : t ∈ S := ⟨ht1, hnot⟩
    exact (sInf_le (Set.mem_image_of_mem (Nat.cast : ℕ → WithTop ℕ) htS)).trans
      (Nat.cast_le.mpr htn)

/-- `twoSidedExitTime μ₀ η b` is an `obsFiltration`-stopping time. -/
theorem isStoppingTime_twoSidedExitTime (μ₀ η b : ℝ) :
    IsStoppingTime obsFiltration (twoSidedExitTime μ₀ η b) := by
  intro n
  have hset : {ω : ℕ → ℝ | twoSidedExitTime μ₀ η b ω ≤ (n : WithTop ℕ)} =
      ⋃ t ∈ Finset.Icc 1 n, {ω | mctPartialSum μ₀ η t ω ∉ Set.Ioo 0 b} := by
    ext ω
    simp only [Set.mem_ofPred_eq, twoSidedExitTime_le_iff, Set.mem_iUnion, Finset.mem_Icc,
      exists_prop, and_assoc]
  change MeasurableSet[obsFiltration n]
    {ω : ℕ → ℝ | twoSidedExitTime μ₀ η b ω ≤ (n : WithTop ℕ)}
  rw [hset]
  refine Finset.measurableSet_biUnion _ fun t ht ↦ ?_
  have htn : t ≤ n := (Finset.mem_Icc.mp ht).2
  have hmS : Measurable[obsFiltration n] (mctPartialSum μ₀ η t) := by
    have heq : mctPartialSum μ₀ η t = fun ω ↦ ∑ k ∈ Finset.range t, (ω k - (μ₀ + η) / 2) :=
      funext (mctPartialSum_apply μ₀ η t)
    rw [heq]
    refine Finset.measurable_sum (Finset.range t) fun k hk ↦ ?_
    exact (measurable_obsFiltration_of_lt ((Finset.mem_range.mp hk).trans_le htn)).sub
      measurable_const
  exact (measurableSet_Ioo.compl).preimage hmS

/-- Reduction factor `R₀ = σ₀² / (σ₀² + Δ · max μ₀ (1 - μ₀) / 3)`. -/
noncomputable def r0Param (μ₀ σ₀Sq Δ : ℝ) : ℝ :=
  σ₀Sq / (σ₀Sq + Δ * max μ₀ (1 - μ₀) / 3)

/-- Definitional formula for `r0Param`. -/
theorem r0Param_def (μ₀ σ₀Sq Δ : ℝ) :
    r0Param μ₀ σ₀Sq Δ = σ₀Sq / (σ₀Sq + Δ * max μ₀ (1 - μ₀) / 3) := by rfl

/-- Small-`Δ` threshold approximation `b̃_α = |ln α| · σ₀² / (2 Δ)`. -/
noncomputable def mctThresholdApprox (σ₀Sq Δ α : ℝ) : ℝ :=
  |Real.log α| * σ₀Sq / (2 * Δ)

/-- Definitional formula for `mctThresholdApprox`. -/
theorem mctThresholdApprox_def (σ₀Sq Δ α : ℝ) :
    mctThresholdApprox σ₀Sq Δ α = |Real.log α| * σ₀Sq / (2 * Δ) := by rfl

/-- Threshold equation LHS `√(2 π σ₀² b / Δ³) · exp(-2 R₀² Δ b / σ₀²)` from Theorem 3.3. -/
noncomputable def mctThresholdEq (μ₀ σ₀Sq Δ b : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi * σ₀Sq * b / Δ ^ 3) *
    Real.exp (-(2 * r0Param μ₀ σ₀Sq Δ ^ 2 * Δ / σ₀Sq) * b)

/-- Definitional formula for `mctThresholdEq`. -/
theorem mctThresholdEq_def (μ₀ σ₀Sq Δ b : ℝ) :
    mctThresholdEq μ₀ σ₀Sq Δ b =
      Real.sqrt (2 * Real.pi * σ₀Sq * b / Δ ^ 3) *
        Real.exp (-(2 * r0Param μ₀ σ₀Sq Δ ^ 2 * Δ / σ₀Sq) * b) := by rfl

/-- Empirical window mean `μ̂_{s:t}` (with 0-indexed `s ≤ t` corresponding to
`X_{s+1}, ..., X_{t+1}`). -/
noncomputable def scanMean (s t : ℕ) (ω : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.Icc s t, ω i) / (t - s + 1 : ℕ)

/-- Definitional formula for `scanMean`. -/
theorem scanMean_def (s t : ℕ) (ω : ℕ → ℝ) :
    scanMean s t ω = (∑ i ∈ Finset.Icc s t, ω i) / (t - s + 1 : ℕ) := by rfl

/-- Scan statistic stopping rule `τ_scan(b)` from Section IV (`\label{scan-stat}`). -/
noncomputable def scanRule (b : ℝ) (ω : ℕ → ℝ) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) ''
    {t : ℕ | 2 ≤ t ∧ ∃ s ∈ Finset.Icc 1 (t - 1),
      b ≤ |scanMean 0 (s - 1) ω - scanMean s (t - 1) ω|})

/-- Definitional formula for `scanRule`. -/
theorem scanRule_def (b : ℝ) (ω : ℕ → ℝ) :
    scanRule b ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {t : ℕ | 2 ≤ t ∧ ∃ s ∈ Finset.Icc 1 (t - 1),
          b ≤ |scanMean 0 (s - 1) ω - scanMean s (t - 1) ω|}) := by rfl

end MeanChangeDefinitions

end Papers.arxiv_2108_11348
