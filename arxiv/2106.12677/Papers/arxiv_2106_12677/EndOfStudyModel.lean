module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judith J. Lok, Department of Mathematics,
   Statistics, Boston University, "Optimal estimation of coarse structural nested mean models
   with application to initiating ART in HIV infected patients", arXiv:2106.12677,
   https://arxiv.org/abs/2106.12677. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12677.EstimatingEquations

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Coarse Structural Nested Mean Models: End-of-Study Outcome

Formalization of the model, mimicking theorem, and doubly-robust estimating equations of
Web-Appendix B (``) of Judith J. Lok, *Optimal estimation of coarse structural
nested mean models with application to initiating ART in HIV infected patients*
(`arXiv:2106.12677`).

## Main declarations

- `EndOfStudySNMMProcess`, `CoarseSNMMProcess.toEndOfStudy`, `endGammaCondExp`, `endGammaFn`,
  `endPropensityCondExp`, `endPropensityFn`, `exARTYend3Gamma`, `exARTYend5Gamma`.
- `IsNoUnmeasuredConfoundingYend`, `IsConsistentYend`, `IsCorrectSNMMModelYend`,
  `IsCorrectPropensityModelYend`, `mimickingHYend`, `mimickingHYendParam`,
  `outcomeCondExpYend`, `outcomeCondExpYendFn`.
- `mimickingHYend_condExp_sigmaG_ae_eq`, `mimickingHYend_condExp_sigmaH_ae_eq`,
  `mimickingHYend_condExpOn_sigmaLA_ae_eq`, `mimickingHYend_condExp_sigmaH_eq_Y0_sigmaG_ae`,
  `outcomeCondExpYend_ae_eq_condExp_sigmaH`,
  `condExpOn_sigmaLA_mimickingHYend_ae_eq_outcomeCondExpYend`.
- `estFnGYend`, `estFnGStarYend`, `estFnGStarModelYend`, `IsCorrectOutcomeModelYend`,
  `integral_estFnGYend_eq_zero`, `integral_estFnGStarYend_eq_zero`,
  `integral_estFnGStarModelYend_eq_zero_of_propensity`,
  `integral_estFnGStarModelYend_eq_zero_of_outcome`,
  `integral_estFnGStarModelYend_eq_zero_of_either`,
  `integral_estFnGStarModelYend_prelimPsi_eq_zero_of_propensity`, `qOptWorkingOneYend`,
  `integral_estFnGStarModelYend_workingOne_eq_zero_of_either`.

## Source correspondence

- Web-Appendix B (``): Def. `\ref{gammaYend}`, Ex. `\ref{exARTYend}`,
  Assumptions `\ref{intconfYend}` and `\ref{consYend}`, Def. `\ref{HdefYend}`,
  Ex. `\ref{exART2Yend}`, Theorem `\ref{mimYend}`, Def. `\ref{GstarYend}`, unbiasedness, double
  robustness, preliminary nuisance parameter `\tilde{\psi}`, and working variance `1`, prove-first
  under standard Lean axioms.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology Matrix

namespace Papers.arxiv_2106_12677

/-! ### 1. End-of-Study Causal Process and Longitudinal Projection -/

section EndOfStudyProcess

/-- Observational and counterfactual process for an end-of-study outcome `Y` (`m ≤ K`). -/
@[ext]
structure EndOfStudySNMMProcess (K : ℕ) (Ω Cov : Type*) [MeasurableSpace Ω]
    [MeasurableSpace Cov] where
  /-- Time-varying covariate vector `L_k` at visit `k ≤ K`. -/
  L : ℕ → Ω → Cov
  /-- Observed outcome `Y` measured at the end of the study. -/
  Y : Ω → ℝ
  /-- Monotone binary treatment indicator `A_k ∈ {false, true}` at visit `k ≤ K`. -/
  A : ℕ → Ω → Bool
  /-- Counterfactual covariate history under no treatment. -/
  L0 : ℕ → Ω → Cov
  /-- Counterfactual end-of-study outcome under no treatment. -/
  Y0 : Ω → ℝ
  /-- Counterfactual end-of-study outcome under treatment initiation at time `m`. -/
  Ym : ℕ → Ω → ℝ
  /-- Measurability of the observed covariate vector `L_k` at each visit `k`. -/
  measurable_L : ∀ k, Measurable (L k)
  /-- Measurability of the observed end-of-study outcome `Y`. -/
  measurable_Y : Measurable Y
  /-- Measurability of the binary treatment indicator `A_k` at each visit `k`. -/
  measurable_A : ∀ k, Measurable (A k)
  /-- Measurability of the counterfactual untreated covariate vector `L0_k` at each visit `k`. -/
  measurable_L0 : ∀ k, Measurable (L0 k)
  /-- Measurability of the counterfactual untreated end-of-study outcome `Y0`. -/
  measurable_Y0 : Measurable Y0
  /-- Measurability of the counterfactual outcome `Ym m` for each initiation time `m`. -/
  measurable_Ym : ∀ m, Measurable (Ym m)
  /-- Monotonicity of treatment initiation across visits `k < K`. -/
  monotone_A : ∀ k < K, ∀ ω, A k ω = true → A (k + 1) ω = true

private lemma comap_pair_zero_eq {m : ℕ} {Ω Cov : Type*} [MeasurableSpace Cov]
    {h : Ω → Fin (m + 1) → Cov} {h' : Ω → Fin (m + 1) → Cov × ℝ}
    (heq : ∀ ω, h' ω = fun j ↦ (h ω j, 0)) :
    MeasurableSpace.comap h' inferInstance = MeasurableSpace.comap h inferInstance := by
  refine le_antisymm ?_ ?_
  · rw [show h' = (fun v j ↦ (v j, (0 : ℝ))) ∘ h from funext heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).prodMk measurable_const).comap_le
  · rw [show h = (fun w j ↦ (w j).1) ∘ h' by ext ω j; simp [heq ω], ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j)).comap_le

namespace EndOfStudySNMMProcess

variable {K : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (esys : EndOfStudySNMMProcess K Ω Cov)

/-- Treatment initiation time `T` (`K + 1` if treatment was never initiated on `0..K`). -/
def initTime (ω : Ω) : ℕ := ∑ m ∈ Finset.range (K + 1), if esys.A m ω then 0 else 1

/-- Total number of treated visits `Tr` on `0..K`. -/
def totalTreated (ω : Ω) : ℕ := ∑ j ∈ Finset.range (K + 1), if esys.A j ω then 1 else 0

/-- Event `{A_0 = 0, ..., A_{m-1} = 0}`. -/
def overlineAZero (m : ℕ) : Set Ω := {ω | ∀ j < m, esys.A j ω = false}

/-- Event `{T = m}` where treatment was initiated at time `m`. -/
def initTimeEq (m : ℕ) : Set Ω := {ω | esys.initTime ω = m}

@[simp] lemma mem_initTimeEq {m : ℕ} {ω : Ω} : ω ∈ esys.initTimeEq m ↔ esys.initTime ω = m :=
  Iff.rfl

/-- Observed covariate history `\overline{L}_m = (L_0, ..., L_m)`. -/
def histL (m : ℕ) (ω : Ω) : Fin (m + 1) → Cov := fun j ↦ esys.L j ω

/-- Counterfactual covariate history `\overline{L}_m^{(∅)}`. -/
def histL0 (m : ℕ) (ω : Ω) : Fin (m + 1) → Cov := fun j ↦ esys.L0 j ω

lemma measurable_histL (m : ℕ) : Measurable (esys.histL m) :=
  measurable_pi_iff.mpr fun j ↦ esys.measurable_L j

lemma measurable_histL0 (m : ℕ) : Measurable (esys.histL0 m) :=
  measurable_pi_iff.mpr fun j ↦ esys.measurable_L0 j

/-- Sub-σ-algebra `σ(\overline{L}_m)`. -/
@[instance_reducible] def sigmaL (m : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (esys.histL m) inferInstance

/-- Sub-σ-algebra `σ(\overline{L}_m^{(∅)})`. -/
@[instance_reducible] def sigmaL0 (m : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (esys.histL0 m) inferInstance

/-- Sub-σ-algebra `σ(\overline{A}_{m-1})`. -/
@[instance_reducible] def sigmaABefore (m : ℕ) : MeasurableSpace Ω :=
  ⨆ j ∈ Finset.range m, MeasurableSpace.comap (esys.A j) inferInstance

/-- Sub-σ-algebra `σ(\overline{L}_m, \overline{A}_{m-1})`. -/
@[instance_reducible] def sigmaG (m : ℕ) : MeasurableSpace Ω :=
  esys.sigmaL m ⊔ esys.sigmaABefore m

/-- Sub-σ-algebra `σ(\overline{L}_m, \overline{A}_m)`. -/
@[instance_reducible] def sigmaH (m : ℕ) : MeasurableSpace Ω :=
  esys.sigmaL m ⊔ esys.sigmaABefore (m + 1)

lemma sigmaL_le (m : ℕ) : esys.sigmaL m ≤ ‹MeasurableSpace Ω› :=
  (esys.measurable_histL m).comap_le

lemma sigmaABefore_le (m : ℕ) : esys.sigmaABefore m ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun j _ ↦ (esys.measurable_A j).comap_le

lemma sigmaG_le (m : ℕ) : esys.sigmaG m ≤ ‹MeasurableSpace Ω› :=
  sup_le (esys.sigmaL_le m) (esys.sigmaABefore_le m)

lemma sigmaH_le (m : ℕ) : esys.sigmaH m ≤ ‹MeasurableSpace Ω› :=
  sup_le (esys.sigmaL_le m) (esys.sigmaABefore_le (m + 1))

private def toAuxiliaryCoarse : CoarseSNMMProcess K Ω (Cov × ℝ) where
  L k ω := if k ≤ K then (esys.L k ω, 0) else (esys.L 0 ω, esys.Y ω)
  outcomeOfCov := Prod.snd
  A := esys.A
  L0 k ω := if k ≤ K then (esys.L0 k ω, 0) else (esys.L0 0 ω, esys.Y0 ω)
  Y0 k ω := if k = K + 1 then esys.Y0 ω else 0
  Ym m k ω := if k = K + 1 then esys.Ym m ω else 0
  measurable_L k := by
    by_cases hk : k ≤ K <;>
      simp [hk, (esys.measurable_L k).prodMk measurable_const,
        (esys.measurable_L 0).prodMk esys.measurable_Y]
  measurable_outcomeOfCov := measurable_snd
  measurable_A := esys.measurable_A
  measurable_L0 k := by
    by_cases hk : k ≤ K <;>
      simp [hk, (esys.measurable_L0 k).prodMk measurable_const,
        (esys.measurable_L0 0).prodMk esys.measurable_Y0]
  measurable_Y0 k := by by_cases hk : k = K + 1 <;> simp [hk, esys.measurable_Y0]
  measurable_Ym m k := by by_cases hk : k = K + 1 <;> simp [hk, esys.measurable_Ym m]
  monotone_A := esys.monotone_A

private lemma aux_histL_eq {m : ℕ} (hm : m ≤ K) (ω : Ω) :
    esys.toAuxiliaryCoarse.histL m ω = fun j ↦ (esys.histL m ω j, 0) :=
  funext fun j ↦ ite_eq_left_iff.mpr fun hc ↦ absurd (by omega : (j : ℕ) ≤ K) hc
private lemma aux_histL0_eq {m : ℕ} (hm : m ≤ K) (ω : Ω) :
    esys.toAuxiliaryCoarse.histL0 m ω = fun j ↦ (esys.histL0 m ω j, 0) :=
  funext fun j ↦ ite_eq_left_iff.mpr fun hc ↦ absurd (by omega : (j : ℕ) ≤ K) hc
private lemma aux_sigmaL_eq {m : ℕ} (hm : m ≤ K) :
    esys.toAuxiliaryCoarse.sigmaL m = esys.sigmaL m := comap_pair_zero_eq (esys.aux_histL_eq hm)
private lemma aux_sigmaL0_eq {m : ℕ} (hm : m ≤ K) :
    esys.toAuxiliaryCoarse.sigmaL0 m = esys.sigmaL0 m :=
  comap_pair_zero_eq (esys.aux_histL0_eq hm)

private lemma aux_sigmaG_eq {m : ℕ} (hm : m ≤ K) :
    esys.toAuxiliaryCoarse.sigmaG m = esys.sigmaG m := by
  change esys.toAuxiliaryCoarse.sigmaL m ⊔ esys.sigmaABefore m = _
  rw [esys.aux_sigmaL_eq hm]; rfl

private lemma aux_sigmaH_eq {m : ℕ} (hm : m ≤ K) :
    esys.toAuxiliaryCoarse.sigmaH m = esys.sigmaH m := by
  change esys.toAuxiliaryCoarse.sigmaL m ⊔ esys.sigmaABefore (m + 1) = _
  rw [esys.aux_sigmaL_eq hm]; rfl

lemma sigmaABefore_mono {m n : ℕ} (hmn : m ≤ n) : esys.sigmaABefore m ≤ esys.sigmaABefore n :=
  esys.toAuxiliaryCoarse.sigmaABefore_mono hmn

lemma sigmaG_le_sigmaH (m : ℕ) : esys.sigmaG m ≤ esys.sigmaH m :=
  sup_le_sup_left (esys.sigmaABefore_mono (Nat.le_succ m)) (esys.sigmaL m)

lemma sigmaL_mono {m n : ℕ} (hmn : m ≤ n) : esys.sigmaL m ≤ esys.sigmaL n := by
  rw [sigmaL, show esys.histL m = (fun (v : Fin (n + 1) → Cov) (j : Fin (m + 1)) ↦
      v ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.add_le_add_right hmn 1)⟩) ∘ esys.histL n by
    ext ω j; rfl, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).comap_le

lemma sigmaH_eq_comap_A_sup_sigmaG (m : ℕ) :
    esys.sigmaH m = MeasurableSpace.comap (esys.A m) inferInstance ⊔ esys.sigmaG m := by
  have hAB : esys.sigmaABefore (m + 1) =
      MeasurableSpace.comap (esys.A m) inferInstance ⊔ esys.sigmaABefore m :=
    le_antisymm (iSup₂_le fun j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj)).elim
        (fun h ↦ le_sup_of_le_right (le_iSup₂_of_le j (Finset.mem_range.mpr h) le_rfl))
        fun h ↦ h ▸ le_sup_left)
      (sup_le (le_iSup₂_of_le m (Finset.self_mem_range_succ m) le_rfl)
        (esys.sigmaABefore_mono (Nat.le_succ m)))
  rw [sigmaH, hAB, sigmaG, sup_left_comm]

lemma measurable_A_sigmaABefore {j m : ℕ} (hjm : j < m) :
    Measurable[esys.sigmaABefore m] (esys.A j) :=
  Measurable.of_comap_le (le_iSup₂_of_le j (Finset.mem_range.mpr hjm) le_rfl)

lemma measurable_A_sigmaH (m : ℕ) : Measurable[esys.sigmaH m] (esys.A m) :=
  (esys.measurable_A_sigmaABefore (Nat.lt_succ_self m)).mono le_sup_right le_rfl

lemma measurable_boolInd_A_sigmaH (m : ℕ) :
    Measurable[esys.sigmaH m] (fun ω ↦ boolInd (esys.A m ω)) :=
  @measurable_boolInd Ω (esys.sigmaH m) (esys.A m) (esys.measurable_A_sigmaH m)

lemma measurableSet_overlineAZero_sigmaABefore (m : ℕ) :
    MeasurableSet[esys.sigmaABefore m] (esys.overlineAZero m) :=
  esys.toAuxiliaryCoarse.measurableSet_overlineAZero_sigmaABefore m

lemma measurableSet_overlineAZero_sigmaG (m : ℕ) :
    MeasurableSet[esys.sigmaG m] (esys.overlineAZero m) :=
  (le_sup_right : esys.sigmaABefore m ≤ esys.sigmaG m) _
    (esys.measurableSet_overlineAZero_sigmaABefore m)

lemma measurableSet_overlineAZero_sigmaH (m : ℕ) :
    MeasurableSet[esys.sigmaH m] (esys.overlineAZero m) :=
  esys.sigmaG_le_sigmaH m _ (esys.measurableSet_overlineAZero_sigmaG m)

/-- Measurability of the event `overlineAZero m` in the ambient σ-algebra on `Ω`. -/
lemma mAZ (m : ℕ) : MeasurableSet (esys.overlineAZero m) :=
  esys.sigmaG_le m _ (esys.measurableSet_overlineAZero_sigmaG m)

lemma measurable_initTime : Measurable esys.initTime := esys.toAuxiliaryCoarse.measurable_initTime

lemma measurable_totalTreated : Measurable esys.totalTreated := Finset.measurable_sum _ fun j _ ↦
  Measurable.ite (esys.measurable_A j (measurableSet_singleton true))
    measurable_const measurable_const

lemma initTime_le_succ (ω : Ω) : esys.initTime ω ≤ K + 1 :=
  esys.toAuxiliaryCoarse.initTime_le_succ ω

lemma mem_overlineAZero_iff_le_initTime {m : ℕ} (hm : m ≤ K + 1) {ω : Ω} :
    ω ∈ esys.overlineAZero m ↔ m ≤ esys.initTime ω :=
  esys.toAuxiliaryCoarse.mem_overlineAZero_iff_le_initTime hm

lemma A_eq_true_iff_initTime_le {m : ℕ} (hm : m ≤ K) {ω : Ω} :
    esys.A m ω = true ↔ esys.initTime ω ≤ m :=
  esys.toAuxiliaryCoarse.A_eq_true_iff_initTime_le hm

lemma initTime_eq_iff_overlineAZero_and_A {m : ℕ} (hm : m ≤ K) {ω : Ω} :
    esys.initTime ω = m ↔ ω ∈ esys.overlineAZero m ∧ esys.A m ω = true :=
  esys.toAuxiliaryCoarse.initTime_eq_iff_overlineAZero_and_A hm

lemma initTimeEq_eq_overlineAZero_inter {m : ℕ} (hm : m ≤ K) :
    esys.initTimeEq m = esys.overlineAZero m ∩ {ω | esys.A m ω = true} :=
  esys.toAuxiliaryCoarse.initTimeEq_eq_overlineAZero_inter hm

lemma measurableSet_initTimeEq_sigmaABefore_succ {m : ℕ} (hm : m ≤ K) :
    MeasurableSet[esys.sigmaABefore (m + 1)] (esys.initTimeEq m) :=
  esys.initTimeEq_eq_overlineAZero_inter hm ▸ ((esys.sigmaABefore_mono (Nat.le_succ m)) _
    (esys.measurableSet_overlineAZero_sigmaABefore m)).inter
    ((esys.measurable_A_sigmaABefore (Nat.lt_succ_self m)) (measurableSet_singleton true))

lemma overlineAZero_succ_eq (m : ℕ) :
    esys.overlineAZero (m + 1) = esys.overlineAZero m ∩ {ω | esys.A m ω = false} :=
  esys.toAuxiliaryCoarse.overlineAZero_succ_eq m

lemma overlineAZero_antitone {m n : ℕ} (hmn : m ≤ n) :
    esys.overlineAZero n ⊆ esys.overlineAZero m := fun _ h j hj ↦ h j (hj.trans_le hmn)

lemma sigmaABefore_atom_overlineAZero (m : ℕ) : ∀ B, MeasurableSet[esys.sigmaABefore m] B →
    B ∩ esys.overlineAZero m = ∅ ∨ B ∩ esys.overlineAZero m = esys.overlineAZero m :=
  esys.toAuxiliaryCoarse.sigmaABefore_atom_overlineAZero m

lemma sigmaABefore_succ_atom_initTimeEq {m : ℕ} (hm : m ≤ K) :
    ∀ B, MeasurableSet[esys.sigmaABefore (m + 1)] B →
      B ∩ esys.initTimeEq m = ∅ ∨ B ∩ esys.initTimeEq m = esys.initTimeEq m :=
  esys.toAuxiliaryCoarse.sigmaABefore_succ_atom_initTimeEq hm

lemma totalTreated_eq_sub (ω : Ω) :
    esys.totalTreated ω = if esys.initTime ω < K + 1 then K + 1 - esys.initTime ω else 0 := by
  have heq : esys.totalTreated ω = esys.toAuxiliaryCoarse.treatedCount 0 (K + 1) ω := by
    change ∑ j ∈ Finset.range (K + 1), _ = ∑ j ∈ Finset.Ico 0 (K + 1), _
    rw [Nat.Ico_zero_eq_range]; rfl
  rw [heq]
  exact esys.toAuxiliaryCoarse.treatedCount_eq_sub_of_le_initTime (Nat.zero_le _) le_rfl

lemma boolInd_A_K_eq_indicator (ω : Ω) :
    boolInd (esys.A K ω) = if esys.initTime ω < K + 1 then 1 else 0 := by
  by_cases h : esys.initTime ω < K + 1
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc,
      (esys.A_eq_true_iff_initTime_le le_rfl).mpr (Nat.lt_succ_iff.mp h), boolInd_true]
  · rw [ite_eq_right_iff.mpr fun ht ↦ absurd ht h, Bool.eq_false_iff.mpr fun ht ↦
      h (Nat.lt_succ_of_le ((esys.A_eq_true_iff_initTime_le le_rfl).mp ht)), boolInd_false]

end EndOfStudySNMMProcess
end EndOfStudyProcess

section BridgeFromCoarse
variable {K : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]

/-- Canonical specialization of a longitudinal `CoarseSNMMProcess` to `Y := sys.Y (K + 1)`. -/
def CoarseSNMMProcess.toEndOfStudy (sys : CoarseSNMMProcess K Ω Cov) :
    EndOfStudySNMMProcess K Ω Cov where
  L := sys.L
  Y := sys.Y (K + 1)
  A := sys.A
  L0 := sys.L0
  Y0 := sys.Y0 (K + 1)
  Ym m := sys.Ym m (K + 1)
  measurable_L := sys.measurable_L
  measurable_Y := sys.measurable_Y (K + 1)
  measurable_A := sys.measurable_A
  measurable_L0 := sys.measurable_L0
  measurable_Y0 := sys.measurable_Y0 (K + 1)
  measurable_Ym m := sys.measurable_Ym m (K + 1)
  monotone_A := sys.monotone_A

namespace CoarseSNMMProcess
variable (sys : CoarseSNMMProcess K Ω Cov)
@[simp] lemma toEndOfStudy_initTime : sys.toEndOfStudy.initTime = sys.initTime := rfl
@[simp] lemma toEndOfStudy_overlineAZero :
    sys.toEndOfStudy.overlineAZero = sys.overlineAZero := rfl
@[simp] lemma toEndOfStudy_initTimeEq : sys.toEndOfStudy.initTimeEq = sys.initTimeEq := rfl
@[simp] lemma toEndOfStudy_histL : sys.toEndOfStudy.histL = sys.histL := rfl
@[simp] lemma toEndOfStudy_histL0 : sys.toEndOfStudy.histL0 = sys.histL0 := rfl
@[simp] lemma toEndOfStudy_sigmaL : sys.toEndOfStudy.sigmaL = sys.sigmaL := rfl
@[simp] lemma toEndOfStudy_sigmaL0 : sys.toEndOfStudy.sigmaL0 = sys.sigmaL0 := rfl
@[simp] lemma toEndOfStudy_sigmaABefore : sys.toEndOfStudy.sigmaABefore = sys.sigmaABefore := rfl
@[simp] lemma toEndOfStudy_sigmaG : sys.toEndOfStudy.sigmaG = sys.sigmaG := rfl
@[simp] lemma toEndOfStudy_sigmaH : sys.toEndOfStudy.sigmaH = sys.sigmaH := rfl
end CoarseSNMMProcess
end BridgeFromCoarse

/-! ### 2. End-of-Study Coarse SNMM, Identifying Assumptions, and Mimicking Outcomes -/

section EndOfStudyModelDefs

/-- Measurable Doob–Dynkin factor `g : α → ℝ` satisfying `f = g ∘ h` for a `comap h`-measurable
real-valued function `f`. -/
def ddOfComap {Ω α : Type*} [MeasurableSpace α] {h : Ω → α} {f : Ω → ℝ}
    (hf : Measurable[MeasurableSpace.comap h inferInstance] f) : α → ℝ :=
  (Measurable.exists_eq_measurable_comp hf).choose
lemma ddOfComap_def {Ω α : Type*} [MeasurableSpace α] {h : Ω → α} {f : Ω → ℝ}
    (hf : Measurable[MeasurableSpace.comap h inferInstance] f) :
    ddOfComap hf = (Measurable.exists_eq_measurable_comp hf).choose := rfl
lemma measurable_ddOfComap {Ω α : Type*} [MeasurableSpace α] {h : Ω → α} {f : Ω → ℝ}
    (hf : Measurable[MeasurableSpace.comap h inferInstance] f) : Measurable (ddOfComap hf) :=
  (Measurable.exists_eq_measurable_comp hf).choose_spec.1
lemma ddOfComap_comp {Ω α : Type*} [MeasurableSpace α] {h : Ω → α} {f : Ω → ℝ}
    (hf : Measurable[MeasurableSpace.comap h inferInstance] f) : f = ddOfComap hf ∘ h :=
  (Measurable.exists_eq_measurable_comp hf).choose_spec.2

variable {K : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (esys : EndOfStudySNMMProcess K Ω Cov)

/-- Counterfactual end-of-study SNMM `E[Y^{(m)} - Y^{(∅)} | \overline{L}_m^{(∅)}, T = m]`. -/
def endGammaCondExp (P : Measure Ω) (m : ℕ) : Ω → ℝ :=
  condExpOn (esys.initTimeEq m) (esys.sigmaL0 m) P (fun ω ↦ esys.Ym m ω - esys.Y0 ω)
lemma endGammaCondExp_def (P : Measure Ω) (m : ℕ) : endGammaCondExp esys P m =
    condExpOn (esys.initTimeEq m) (esys.sigmaL0 m) P (fun ω ↦ esys.Ym m ω - esys.Y0 ω) := rfl
lemma measurable_endGammaCondExp (P : Measure Ω) (m : ℕ) :
    Measurable[MeasurableSpace.comap (esys.histL0 m) inferInstance] (endGammaCondExp esys P m) :=
  measurable_condExpOn (esys.initTimeEq m) (esys.sigmaL0 m) P _

/-- Measurable Doob–Dynkin function `\gamma^m : \overline{\mathcal{L}}_m → ℝ`. -/
def endGammaFn (P : Measure Ω) (m : ℕ) : (Fin (m + 1) → Cov) → ℝ :=
  ddOfComap (measurable_endGammaCondExp esys P m)
lemma endGammaFn_def (P : Measure Ω) (m : ℕ) :
    endGammaFn esys P m = ddOfComap (measurable_endGammaCondExp esys P m) := rfl
lemma measurable_endGammaFn (P : Measure Ω) (m : ℕ) : Measurable (endGammaFn esys P m) :=
  measurable_ddOfComap _
lemma endGammaCondExp_eq_comp (P : Measure Ω) (m : ℕ) :
    endGammaCondExp esys P m = endGammaFn esys P m ∘ esys.histL0 m := ddOfComap_comp _

/-- True propensity score `P(A_m = 1 | \overline{A}_{m-1} = \overline{0}, \overline{L}_m)`. -/
def endPropensityCondExp (P : Measure Ω) (m : ℕ) : Ω → ℝ :=
  condExpOn (esys.overlineAZero m) (esys.sigmaL m) P (fun ω ↦ boolInd (esys.A m ω))
lemma endPropensityCondExp_def (P : Measure Ω) (m : ℕ) : endPropensityCondExp esys P m =
    condExpOn (esys.overlineAZero m) (esys.sigmaL m) P (fun ω ↦ boolInd (esys.A m ω)) := rfl
lemma measurable_endPropensityCondExp (P : Measure Ω) (m : ℕ) :
    Measurable[MeasurableSpace.comap (esys.histL m) inferInstance]
      (endPropensityCondExp esys P m) :=
  measurable_condExpOn (esys.overlineAZero m) (esys.sigmaL m) P _

/-- Doob–Dynkin measurable propensity function `p(m; \overline{l}_m)`. -/
def endPropensityFn (P : Measure Ω) (m : ℕ) : (Fin (m + 1) → Cov) → ℝ :=
  ddOfComap (measurable_endPropensityCondExp esys P m)
lemma endPropensityFn_def (P : Measure Ω) (m : ℕ) :
    endPropensityFn esys P m = ddOfComap (measurable_endPropensityCondExp esys P m) := rfl
lemma measurable_endPropensityFn (P : Measure Ω) (m : ℕ) :
    Measurable (endPropensityFn esys P m) := measurable_ddOfComap _
lemma endPropensityCondExp_eq_comp (P : Measure Ω) (m : ℕ) :
    endPropensityCondExp esys P m = endPropensityFn esys P m ∘ esys.histL m := ddOfComap_comp _

/-- No unmeasured confounding: `A_m ⊥⊥ Y^{(∅)} | \overline{L}_m, \overline{A}_{m-1}` (`m ≤ K`). -/
def IsNoUnmeasuredConfoundingYend [StandardBorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] :
    Prop := ∀ m ≤ K, CondIndep (esys.sigmaG m) (MeasurableSpace.comap (esys.A m) inferInstance)
  (MeasurableSpace.comap esys.Y0 inferInstance) (esys.sigmaG_le m) P

@[simp] lemma isNoUnmeasuredConfoundingYend_iff [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] : IsNoUnmeasuredConfoundingYend esys P ↔ ∀ m ≤ K,
      CondIndep (esys.sigmaG m) (MeasurableSpace.comap (esys.A m) inferInstance)
        (MeasurableSpace.comap esys.Y0 inferInstance) (esys.sigmaG_le m) P := Iff.rfl

/-- Consistency: if `T ≥ k`, `\overline{L}_k = \overline{L}_k^{(∅)}`; if `T ≥ K+1`,
`Y = Y^{(∅)}`; and `Y^{(T)} = Y`. -/
def IsConsistentYend : Prop :=
  (∀ k ≤ K, ∀ ω, k ≤ esys.initTime ω → ∀ j ≤ k, esys.L j ω = esys.L0 j ω) ∧
  (∀ ω, K + 1 ≤ esys.initTime ω → esys.Y ω = esys.Y0 ω) ∧
  (∀ m ≤ K, ∀ ω, esys.initTime ω = m → esys.Ym m ω = esys.Y ω)

@[simp] lemma isConsistentYend_iff : IsConsistentYend esys ↔
    (∀ k ≤ K, ∀ ω, k ≤ esys.initTime ω → ∀ j ≤ k, esys.L j ω = esys.L0 j ω) ∧
    (∀ ω, K + 1 ≤ esys.initTime ω → esys.Y ω = esys.Y0 ω) ∧
    (∀ m ≤ K, ∀ ω, esys.initTime ω = m → esys.Ym m ω = esys.Y ω) := Iff.rfl

/-- Correct parametric specification of the end-of-study coarse SNMM `\gamma^m_\psi`. -/
def IsCorrectSNMMModelYend {p : ℕ} (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (ψStar : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ m ≤ K, (fun ω ↦ γ ψStar m (esys.histL0 m ω)) =ᵐ[P.restrict (esys.initTimeEq m)]
    endGammaCondExp esys P m

@[simp] lemma isCorrectSNMMModelYend_iff {p : ℕ} {P : Measure Ω}
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {ψStar : EuclideanSpace ℝ (Fin p)} : IsCorrectSNMMModelYend esys P γ ψStar ↔
      ∀ m ≤ K, (fun ω ↦ γ ψStar m (esys.histL0 m ω)) =ᵐ[P.restrict (esys.initTimeEq m)]
        endGammaCondExp esys P m := Iff.rfl

/-- Correct parametric propensity score model on `\overline{A}_{m-1} = \overline{0}`. -/
def IsCorrectPropensityModelYend (P : Measure Ω) (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ) :
    Prop := ∀ m ≤ K, (fun ω ↦ pMod m (esys.histL m ω)) =ᵐ[P.restrict (esys.overlineAZero m)]
  endPropensityCondExp esys P m

@[simp] lemma isCorrectPropensityModelYend_iff {P : Measure Ω}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ} : IsCorrectPropensityModelYend esys P pMod ↔
      ∀ m ≤ K, (fun ω ↦ pMod m (esys.histL m ω)) =ᵐ[P.restrict (esys.overlineAZero m)]
        endPropensityCondExp esys P m := Iff.rfl

/-- Blipped-down mimicking variable `H = Y - \gamma^T(\overline{L}_T)` on `T < K + 1`. -/
def mimickingHYend (γ : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ) (ω : Ω) : ℝ :=
  if esys.initTime ω < K + 1 then
    esys.Y ω - γ (esys.initTime ω) (esys.histL (esys.initTime ω) ω) else esys.Y ω

lemma mimickingHYend_def (γ : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ) (ω : Ω) :
    mimickingHYend esys γ ω = if esys.initTime ω < K + 1 then
      esys.Y ω - γ (esys.initTime ω) (esys.histL (esys.initTime ω) ω) else esys.Y ω := rfl

/-- Parametric blipped-down end-of-study mimicking variable `H_ψ`. -/
def mimickingHYendParam {p : ℕ} (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) : ℝ := mimickingHYend esys (γ ψ) ω

lemma mimickingHYendParam_def {p : ℕ}
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    mimickingHYendParam esys γ ψ ω = mimickingHYend esys (γ ψ) ω := rfl

lemma mimickingHYend_of_initTime_eq (γ : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ) {m : ℕ} (hm : m ≤ K)
    {ω : Ω} (hTm : esys.initTime ω = m) :
    mimickingHYend esys γ ω = esys.Y ω - γ m (esys.histL m ω) := by
  rw [mimickingHYend, ite_eq_left_iff.mpr fun hc ↦ absurd (hTm ▸ Nat.lt_succ_of_le hm) hc, hTm]

lemma mimickingHYend_eq_sum (γ : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ) (ω : Ω) :
    mimickingHYend esys γ ω = esys.Y ω -
      ∑ m ∈ Finset.range (K + 1), if esys.initTime ω = m then γ m (esys.histL m ω) else 0 := by
  rw [mimickingHYend]; split_ifs with hT
  · rw [Finset.sum_eq_single (esys.initTime ω) (fun _ _ hne ↦ by simp [Ne.symm hne])
      (fun hnot ↦ absurd (Finset.mem_range.mpr hT) hnot),
      ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]
  · refine (sub_eq_self.mpr (Finset.sum_eq_zero fun m hm ↦ ?_)).symm
    simp [show esys.initTime ω ≠ m from fun h ↦ hT (h ▸ Finset.mem_range.mp hm)]

lemma measurable_mimickingHYend {γ : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    (hγ : ∀ m ≤ K, Measurable (γ m)) : Measurable (mimickingHYend esys γ) := by
  rw [show mimickingHYend esys γ = _ from funext (mimickingHYend_eq_sum esys γ)]
  exact esys.measurable_Y.sub (Finset.measurable_sum _ fun m hm ↦ Measurable.ite
    (esys.measurable_initTime (measurableSet_singleton m))
    ((hγ m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).comp (esys.measurable_histL m))
    measurable_const)

/-- Conditional expectation `E[H_ψ | \overline{L}_m, \overline{A}_{m-1} = \overline{0}]`. -/
def outcomeCondExpYend {p : ℕ} (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (m : ℕ) : Ω → ℝ :=
  condExpOn (esys.overlineAZero m) (esys.sigmaL m) P (mimickingHYendParam esys γ ψ)

lemma outcomeCondExpYend_def {p : ℕ} (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (m : ℕ) : outcomeCondExpYend esys P γ ψ m =
    condExpOn (esys.overlineAZero m) (esys.sigmaL m) P (mimickingHYendParam esys γ ψ) := rfl

lemma measurable_outcomeCondExpYend {p : ℕ} (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (m : ℕ) :
    Measurable[MeasurableSpace.comap (esys.histL m) inferInstance]
      (outcomeCondExpYend esys P γ ψ m) :=
  measurable_condExpOn (esys.overlineAZero m) (esys.sigmaL m) P _

/-- Doob–Dynkin measurable factor of `outcomeCondExpYend` on covariate histories. -/
def outcomeCondExpYendFn {p : ℕ} (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (m : ℕ) : (Fin (m + 1) → Cov) → ℝ :=
  ddOfComap (measurable_outcomeCondExpYend esys P γ ψ m)

lemma outcomeCondExpYendFn_def {p : ℕ} (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (m : ℕ) :
    outcomeCondExpYendFn esys P γ ψ m = ddOfComap (measurable_outcomeCondExpYend esys P γ ψ m) :=
  rfl

lemma measurable_outcomeCondExpYendFn {p : ℕ} (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (m : ℕ) :
    Measurable (outcomeCondExpYendFn esys P γ ψ m) := measurable_ddOfComap _

lemma outcomeCondExpYend_eq_comp {p : ℕ} (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (m : ℕ) :
    outcomeCondExpYend esys P γ ψ m = outcomeCondExpYendFn esys P γ ψ m ∘ esys.histL m :=
  ddOfComap_comp _

end EndOfStudyModelDefs

section BridgeIdentities
variable {K : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]

lemma toEndOfStudy_endGammaCondExp (sys : CoarseSNMMProcess K Ω Cov) (P : Measure Ω) (m : ℕ) :
    endGammaCondExp sys.toEndOfStudy P m = coarseSNMMCondExp sys P m (K + 1) := rfl

lemma toEndOfStudy_endPropensityCondExp (sys : CoarseSNMMProcess K Ω Cov) (P : Measure Ω)
    (m : ℕ) : endPropensityCondExp sys.toEndOfStudy P m = propensityCondExp sys P m := rfl

lemma IsConsistent.toEndOfStudy {sys : CoarseSNMMProcess K Ω Cov} (hcons : IsConsistent sys) :
    IsConsistentYend sys.toEndOfStudy :=
  ⟨fun k hk ω hkT j hj ↦ (hcons.1 k (hk.trans (Nat.le_succ K)) ω hkT).2 j hj,
   fun ω hkT ↦ (hcons.1 (K + 1) le_rfl ω hkT).1,
   fun m hm ω hTm ↦ hcons.2 m hm (K + 1) le_rfl ω hTm⟩

lemma IsNoUnmeasuredConfounding.toEndOfStudy [StandardBorelSpace Ω]
    {sys : CoarseSNMMProcess K Ω Cov} {P : Measure Ω} [IsFiniteMeasure P]
    (hnuc : IsNoUnmeasuredConfounding sys P) : IsNoUnmeasuredConfoundingYend sys.toEndOfStudy P :=
  fun m hm ↦ hnuc m hm (K + 1) (Nat.lt_succ_of_le hm) le_rfl

lemma IsCorrectSNMMModel.toEndOfStudy {p : ℕ} {sys : CoarseSNMMProcess K Ω Cov} {P : Measure Ω}
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {ψStar : EuclideanSpace ℝ (Fin p)} (hmod : IsCorrectSNMMModel sys P γ ψStar) :
    IsCorrectSNMMModelYend sys.toEndOfStudy P (fun ψ m hl ↦ γ ψ m (K + 1) hl) ψStar :=
  fun m hm ↦ hmod m hm (K + 1) (Nat.lt_succ_of_le hm) le_rfl

lemma IsCorrectPropensityModel.toEndOfStudy {sys : CoarseSNMMProcess K Ω Cov} {P : Measure Ω}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ} (hp : IsCorrectPropensityModel sys P pMod) :
    IsCorrectPropensityModelYend sys.toEndOfStudy P pMod := hp

lemma toEndOfStudy_mimickingHYendParam {p : ℕ} (sys : CoarseSNMMProcess K Ω Cov)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) : mimickingHYendParam sys.toEndOfStudy
      (fun ψ' m hl ↦ γ ψ' m (K + 1) hl) ψ ω = mimickingHParam sys γ ψ (K + 1) ω := rfl

end BridgeIdentities

section ExampleARTYendModels

/-- Feature vector for the 3-parameter end-of-study ART treatment-effect model. -/
def exARTYend3Features (K m : ℕ) : EuclideanSpace ℝ (Fin 3) := exART3Features m (K + 1)

lemma exARTYend3Features_def (K m : ℕ) : exARTYend3Features K m = exART3Features m (K + 1) := rfl

/-- 3-parameter end-of-study ART treatment-effect model. -/
def exARTYend3Gamma {Cov : Type*} (K : ℕ) (ψ : EuclideanSpace ℝ (Fin 3)) (m : ℕ)
    (_hl : Fin (m + 1) → Cov) : ℝ := ⟪ψ, exARTYend3Features K m⟫_ℝ

lemma exARTYend3Gamma_def {Cov : Type*} (K : ℕ) (ψ : EuclideanSpace ℝ (Fin 3)) (m : ℕ)
    (hl : Fin (m + 1) → Cov) : exARTYend3Gamma K ψ m hl = ⟪ψ, exARTYend3Features K m⟫_ℝ := rfl

lemma exARTYend3Gamma_eq_exART3Gamma {Cov : Type*} (K : ℕ) (ψ : EuclideanSpace ℝ (Fin 3)) (m : ℕ)
    (hl : Fin (m + 1) → Cov) : exARTYend3Gamma K ψ m hl = exART3Gamma ψ m (K + 1) hl := rfl

lemma exARTYend3Gamma_expand {Cov : Type*} (K : ℕ) (ψ : EuclideanSpace ℝ (Fin 3)) {m : ℕ}
    (hm : m ≤ K) (hl : Fin (m + 1) → Cov) : exARTYend3Gamma K ψ m hl =
      (ψ 0 + ψ 1 * (m : ℝ) + ψ 2 * (m : ℝ) ^ 2) * ((K + 1 - m : ℕ) : ℝ) := by
  simp only [exARTYend3Gamma, exARTYend3Features, exART3Features_def,
    ite_eq_left_iff.mpr fun hc ↦ absurd (Nat.lt_succ_of_le hm) hc, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Mimicking outcome under the 3-parameter end-of-study ART model on `T < K + 1`. -/
lemma mimickingHYendParam_exART3_of_initTime_lt {K : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Cov] (esys : EndOfStudySNMMProcess K Ω Cov) (ψ : EuclideanSpace ℝ (Fin 3))
    {ω : Ω} (hT : esys.initTime ω < K + 1) :
    mimickingHYendParam esys (fun ψ' m hl ↦ exARTYend3Gamma K ψ' m hl) ψ ω =
      esys.Y ω - (ψ 0 + ψ 1 * (esys.initTime ω : ℝ) + ψ 2 * (esys.initTime ω : ℝ) ^ 2) *
        ((K + 1 - esys.initTime ω : ℕ) : ℝ) := by
  rw [mimickingHYendParam_def, mimickingHYend_of_initTime_eq esys _ (Nat.lt_succ_iff.mp hT) rfl,
    exARTYend3Gamma_expand K ψ (Nat.lt_succ_iff.mp hT)]

/-- Feature vector for the 5-parameter end-of-study ART model with covariate `lvl_m`. -/
def exARTYend5Features {Cov : Type*} (K : ℕ) (lvl : Cov → ℝ) (m : ℕ) (hl : Fin (m + 1) → Cov) :
    EuclideanSpace ℝ (Fin 5) :=
  if m < K + 1 then
    let d : ℝ := ((K + 1 - m : ℕ) : ℝ)
    let lv := lvl (hl ⟨m, Nat.lt_succ_self m⟩)
    toLp 2 ![d, (m : ℝ) * d, (m : ℝ) ^ 2 * d, lv * d, lv]
  else 0

lemma exARTYend5Features_def {Cov : Type*} (K : ℕ) (lvl : Cov → ℝ) (m : ℕ)
    (hl : Fin (m + 1) → Cov) :
    exARTYend5Features K lvl m hl =
      if m < K + 1 then
        let d : ℝ := ((K + 1 - m : ℕ) : ℝ)
        let lv := lvl (hl ⟨m, Nat.lt_succ_self m⟩)
        toLp 2 ![d, (m : ℝ) * d, (m : ℝ) ^ 2 * d, lv * d, lv]
      else 0 := rfl

/-- 5-parameter end-of-study ART treatment-effect model. -/
def exARTYend5Gamma {Cov : Type*} (K : ℕ) (lvl : Cov → ℝ) (ψ : EuclideanSpace ℝ (Fin 5)) (m : ℕ)
    (hl : Fin (m + 1) → Cov) : ℝ := ⟪ψ, exARTYend5Features K lvl m hl⟫_ℝ

lemma exARTYend5Gamma_def {Cov : Type*} (K : ℕ) (lvl : Cov → ℝ) (ψ : EuclideanSpace ℝ (Fin 5))
    (m : ℕ) (hl : Fin (m + 1) → Cov) :
    exARTYend5Gamma K lvl ψ m hl = ⟪ψ, exARTYend5Features K lvl m hl⟫_ℝ := rfl

lemma exARTYend5Gamma_expand {Cov : Type*} (K : ℕ) (lvl : Cov → ℝ) (ψ : EuclideanSpace ℝ (Fin 5))
    {m : ℕ} (hm : m ≤ K) (hl : Fin (m + 1) → Cov) : exARTYend5Gamma K lvl ψ m hl =
      (ψ 0 + ψ 1 * (m : ℝ) + ψ 2 * (m : ℝ) ^ 2) * ((K + 1 - m : ℕ) : ℝ) +
      ψ 3 * lvl (hl ⟨m, Nat.lt_succ_self m⟩) * ((K + 1 - m : ℕ) : ℝ) +
      ψ 4 * lvl (hl ⟨m, Nat.lt_succ_self m⟩) := by
  simp only [exARTYend5Gamma, exARTYend5Features,
    ite_eq_left_iff.mpr fun hc ↦ absurd (Nat.lt_succ_of_le hm) hc,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_five,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma measurable_exARTYend5Features {Cov : Type*} [MeasurableSpace Cov] (K : ℕ) {lvl : Cov → ℝ}
    (hlvl : Measurable lvl) (m : ℕ) : Measurable (exARTYend5Features K lvl m) := by
  by_cases hm : m < K + 1
  · let d : ℝ := ((K + 1 - m : ℕ) : ℝ)
    rw [show exARTYend5Features K lvl m = fun hl ↦ toLp 2 ![d, (m : ℝ) * d, (m : ℝ) ^ 2 * d,
        lvl (hl ⟨m, Nat.lt_succ_self m⟩) * d, lvl (hl ⟨m, Nat.lt_succ_self m⟩)] from
      funext fun hl ↦ by simp [exARTYend5Features, hm, d]]
    refine (WithLp.measurable_toLp 2 (Fin 5 → ℝ)).comp (measurable_pi_iff.mpr fun j ↦ ?_)
    have hlv : Measurable fun hl : Fin (m + 1) → Cov ↦ lvl (hl ⟨m, Nat.lt_succ_self m⟩) :=
      hlvl.comp (measurable_pi_apply (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)))
    fin_cases j
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
    · exact hlv.mul measurable_const
    · exact hlv
  · rw [show exARTYend5Features K lvl m = fun _ ↦ 0 from
      funext fun hl ↦ by simp [exARTYend5Features, hm]]
    exact measurable_const

/-- Explicit mimicking formula for the 5-parameter end-of-study ART model on all of `Ω`. -/
lemma mimickingHYendParam_exART5 {K : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Cov] (esys : EndOfStudySNMMProcess K Ω Cov) (lvl : Cov → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 5)) (ω : Ω) :
    mimickingHYendParam esys (fun ψ' m hl ↦ exARTYend5Gamma K lvl ψ' m hl) ψ ω =
      esys.Y ω - ((ψ 0 + ψ 1 * (esys.initTime ω : ℝ) + ψ 2 * (esys.initTime ω : ℝ) ^ 2) *
          (esys.totalTreated ω : ℝ) +
        ψ 3 * lvl (esys.L (esys.initTime ω) ω) * (esys.totalTreated ω : ℝ) +
        ψ 4 * lvl (esys.L (esys.initTime ω) ω) * boolInd (esys.A K ω)) := by
  rw [mimickingHYendParam_def, mimickingHYend_def, esys.totalTreated_eq_sub,
    esys.boolInd_A_K_eq_indicator]
  split_ifs with hT
  · rw [exARTYend5Gamma_expand K lvl ψ (Nat.lt_succ_iff.mp hT)]
    simp [EndOfStudySNMMProcess.histL]
  · simp

end ExampleARTYendModels

/-! ### 3. Mimicking Theorem and Event-Conditioned Bridges -/

section MimickingYend

private def liftGamma {Cov : Type*} {q : ℕ}
    (γ : EuclideanSpace ℝ (Fin q) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ) :
    EuclideanSpace ℝ (Fin q) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov × ℝ) → ℝ :=
  fun ψ m _ w ↦ γ ψ m (fun j ↦ (w j).1)

private lemma measurable_liftGamma {K : ℕ} {Cov : Type*} [MeasurableSpace Cov] {q : ℕ}
    {γ : EuclideanSpace ℝ (Fin q) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin q)} (hγ : ∀ m ≤ K, Measurable (γ ψ m)) :
    ∀ m ≤ K, ∀ k, Measurable (liftGamma γ ψ m k) := fun m hm _ ↦
  (hγ m hm).comp (measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j))

variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (esys : EndOfStudySNMMProcess K Ω Cov)

private lemma liftGamma_mimickingH_eq {q : ℕ}
    (γ : EuclideanSpace ℝ (Fin q) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin q)) :
    mimickingHParam esys.toAuxiliaryCoarse (liftGamma γ) ψ (K + 1) =
      mimickingHYendParam esys γ ψ := by
  ext ω; rw [mimickingHParam_def, mimickingH_def, mimickingHYendParam_def, mimickingHYend_def]
  have hY : esys.toAuxiliaryCoarse.Y (K + 1) ω = esys.Y ω := by
    change (if K + 1 ≤ K then (esys.L (K + 1) ω, (0 : ℝ)) else (esys.L 0 ω, esys.Y ω)).2 = _
    simp [show ¬ K + 1 ≤ K by omega]
  change (if esys.initTime ω < K + 1 then esys.toAuxiliaryCoarse.Y (K + 1) ω - liftGamma γ ψ
    (esys.initTime ω) (K + 1) (esys.toAuxiliaryCoarse.histL (esys.initTime ω) ω) else
    esys.toAuxiliaryCoarse.Y (K + 1) ω) = _
  rw [hY]; split_ifs with hT
  · simp [liftGamma, esys.aux_histL_eq (Nat.lt_succ_iff.mp hT) ω]
  · rfl

private lemma aux_Y0_eq : esys.toAuxiliaryCoarse.Y0 (K + 1) = esys.Y0 :=
  funext fun _ ↦ by simp [EndOfStudySNMMProcess.toAuxiliaryCoarse]

private lemma aux_Ym_eq (j : ℕ) : esys.toAuxiliaryCoarse.Ym j (K + 1) = esys.Ym j :=
  funext fun _ ↦ by simp [EndOfStudySNMMProcess.toAuxiliaryCoarse]

private lemma toAuxiliaryCoarse_isConsistent (hcons : IsConsistentYend esys) :
    IsConsistent esys.toAuxiliaryCoarse := by
  refine ⟨fun k hk ω hkT ↦ ?_, fun m hm k hk ω hTm ↦ ?_⟩
  · by_cases hkK : k ≤ K
    · refine ⟨by change (if k ≤ K then (esys.L k ω, (0 : ℝ)) else _).2 =
          if k = K + 1 then esys.Y0 ω else 0; simp [hkK, show k ≠ K + 1 by omega], fun j hj ↦ by
        change (if j ≤ K then (esys.L j ω, (0 : ℝ)) else _) =
          if j ≤ K then (esys.L0 j ω, 0) else _
        simp [hj.trans hkK, hcons.1 k hkK ω hkT j hj]⟩
    · obtain rfl : k = K + 1 := by omega
      refine ⟨by change (if K + 1 ≤ K then _ else (esys.L 0 ω, esys.Y ω)).2 =
          if K + 1 = K + 1 then esys.Y0 ω else 0; simp [hcons.2.1 ω hkT], fun j hj ↦ ?_⟩
      by_cases hjK : j ≤ K
      · change (if j ≤ K then (esys.L j ω, (0 : ℝ)) else _) =
          if j ≤ K then (esys.L0 j ω, 0) else _
        simp [hjK, hcons.1 K le_rfl ω ((by omega : K ≤ K + 1).trans hkT) j hjK]
      · obtain rfl : j = K + 1 := by omega
        change (if K + 1 ≤ K then _ else (esys.L 0 ω, esys.Y ω)) =
          if K + 1 ≤ K then _ else (esys.L0 0 ω, esys.Y0 ω)
        simp [show ¬ K + 1 ≤ K by omega, hcons.2.1 ω hkT,
          hcons.1 K le_rfl ω ((by omega : K ≤ K + 1).trans hkT) 0 (Nat.zero_le K)]
  · by_cases hk_eq : k = K + 1
    · subst hk_eq; change (if K + 1 = K + 1 then esys.Ym m ω else 0) =
        (if K + 1 ≤ K then _ else (esys.L 0 ω, esys.Y ω)).2
      simp [show ¬ K + 1 ≤ K by omega, hcons.2.2 m hm ω hTm]
    · change (if k = K + 1 then esys.Ym m ω else 0) =
        (if k ≤ K then (esys.L k ω, (0 : ℝ)) else _).2
      simp [hk_eq, show k ≤ K by omega]

private lemma toAuxiliaryCoarse_mod_k {P : Measure Ω}
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {ψStar : EuclideanSpace ℝ (Fin p)} (hmod : IsCorrectSNMMModelYend esys P γ ψStar) :
    ∀ j ≤ K, (fun ω ↦ liftGamma γ ψStar j (K + 1) (esys.toAuxiliaryCoarse.histL0 j ω))
        =ᵐ[P.restrict (esys.toAuxiliaryCoarse.initTimeEq j)]
        coarseSNMMCondExp esys.toAuxiliaryCoarse P j (K + 1) := fun j hj ↦ by
  have hce : coarseSNMMCondExp esys.toAuxiliaryCoarse P j (K + 1) = endGammaCondExp esys P j := by
    rw [coarseSNMMCondExp_def, endGammaCondExp_def, aux_Ym_eq esys j, aux_Y0_eq esys]
    change condExpOn (esys.initTimeEq j) (esys.toAuxiliaryCoarse.sigmaL0 j) P _ = _
    rw [esys.aux_sigmaL0_eq hj]
  rw [hce, show (fun ω ↦ liftGamma γ ψStar j (K + 1) (esys.toAuxiliaryCoarse.histL0 j ω)) =
      fun ω ↦ γ ψStar j (esys.histL0 j ω) from
    funext fun ω ↦ by simp [liftGamma, esys.aux_histL0_eq hj]]
  exact hmod j hj

lemma condExpOn_overlineAZero_sigmaL_indicator_ae_eq_Yend {P : Measure Ω} [IsFiniteMeasure P]
    (m : ℕ) {f : Ω → ℝ} (hf : Integrable f P) :
    (esys.overlineAZero m).indicator (condExpOn (esys.overlineAZero m) (esys.sigmaL m) P f) =ᵐ[P]
      (esys.overlineAZero m).indicator (P[f | esys.sigmaG m]) :=
  indicator_condExpOn_ae_eq (esys.sigmaL m) (esys.sigmaABefore m) (esys.sigmaL_le m)
    (esys.sigmaABefore_le m) (esys.measurableSet_overlineAZero_sigmaABefore m)
    (esys.sigmaABefore_atom_overlineAZero m) hf

lemma condExpOn_overlineAZero_sigmaLA_indicator_ae_eq_Yend {P : Measure Ω} [IsFiniteMeasure P]
    (m : ℕ) {f : Ω → ℝ} (hf : Integrable f P) :
    (esys.overlineAZero m).indicator (condExpOn (esys.overlineAZero m)
        (esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m) inferInstance) P f) =ᵐ[P]
      (esys.overlineAZero m).indicator (P[f | esys.sigmaH m]) := by
  have heq : (esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m) inferInstance) ⊔
      esys.sigmaABefore m = esys.sigmaH m := by
    rw [esys.sigmaH_eq_comap_A_sup_sigmaG m, EndOfStudySNMMProcess.sigmaG]; ac_rfl
  simpa only [heq] using indicator_condExpOn_ae_eq
    (esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m) inferInstance) (esys.sigmaABefore m)
    (sup_le (esys.sigmaL_le m) (esys.measurable_A m).comap_le) (esys.sigmaABefore_le m)
    (esys.measurableSet_overlineAZero_sigmaABefore m) (esys.sigmaABefore_atom_overlineAZero m) hf

section MimickingThms
variable {P : Measure Ω} [IsFiniteMeasure P]
  {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
  {ψStar : EuclideanSpace ℝ (Fin p)}

/-- Backwards-induction mimicking equality at `sigmaG m` for the end-of-study outcome. -/
theorem mimickingHYend_condExp_sigmaG_ae_eq (hcons : IsConsistentYend esys)
    (hmod : IsCorrectSNMMModelYend esys P γ ψStar) (hγ_meas : ∀ m ≤ K, Measurable (γ ψStar m))
    {m : ℕ} (hm : m ≤ K) (hY0_int : Integrable esys.Y0 P)
    (hYm_int : ∀ j, m ≤ j → j ≤ K → Integrable (esys.Ym j) P)
    (hH_int : Integrable (mimickingHYendParam esys γ ψStar) P) :
    (esys.overlineAZero m).indicator (P[mimickingHYendParam esys γ ψStar | esys.sigmaG m]) =ᵐ[P]
      (esys.overlineAZero m).indicator (P[esys.Y0 | esys.sigmaG m]) := by
  have haux := mimickingH_condExp_sigmaG_ae_eq_of esys.toAuxiliaryCoarse
    (toAuxiliaryCoarse_isConsistent esys hcons) (hm.trans (Nat.le_succ K)) le_rfl
    (fun j _ hjk ↦ toAuxiliaryCoarse_mod_k esys hmod j (Nat.lt_succ_iff.mp hjk))
    (fun j _ hjk ↦ measurable_liftGamma hγ_meas j (Nat.lt_succ_iff.mp hjk) (K + 1))
    ((aux_Y0_eq esys).symm ▸ hY0_int) (fun j hj hjk ↦ (aux_Ym_eq esys j).symm ▸ hYm_int j hj
      (Nat.lt_succ_iff.mp hjk)) (by rwa [liftGamma_mimickingH_eq])
  change (esys.overlineAZero m).indicator (P[mimickingHParam esys.toAuxiliaryCoarse (liftGamma γ)
    ψStar (K + 1) | esys.toAuxiliaryCoarse.sigmaG m]) =ᵐ[P] (esys.overlineAZero m).indicator
    (P[esys.toAuxiliaryCoarse.Y0 (K + 1) | esys.toAuxiliaryCoarse.sigmaG m]) at haux
  rwa [esys.aux_sigmaG_eq hm, liftGamma_mimickingH_eq, aux_Y0_eq esys] at haux

/-- End-of-study mimicking property: under consistency and correct SNMM specification, `H` mimics
`Y^{(∅)}` conditionally given `(\overline{L}_m, \overline{A}_{m-1}=0, A_m)` for `m ≤ K`. -/
theorem mimickingHYend_condExp_sigmaH_ae_eq (hcons : IsConsistentYend esys)
    (hmod : IsCorrectSNMMModelYend esys P γ ψStar) (hγ_meas : ∀ m ≤ K, Measurable (γ ψStar m))
    {m : ℕ} (hm : m ≤ K) (hY0_int : Integrable esys.Y0 P)
    (hYm_int : ∀ j, m ≤ j → j ≤ K → Integrable (esys.Ym j) P)
    (hH_int : Integrable (mimickingHYendParam esys γ ψStar) P) :
    (esys.overlineAZero m).indicator (P[mimickingHYendParam esys γ ψStar | esys.sigmaH m]) =ᵐ[P]
      (esys.overlineAZero m).indicator (P[esys.Y0 | esys.sigmaH m]) := by
  have haux := mimickingH_condExp_sigmaH_ae_eq_of esys.toAuxiliaryCoarse
    (toAuxiliaryCoarse_isConsistent esys hcons) hm (hm.trans (Nat.le_succ K)) le_rfl
    (fun j _ hjk ↦ toAuxiliaryCoarse_mod_k esys hmod j (Nat.lt_succ_iff.mp hjk))
    (fun j _ hjk ↦ measurable_liftGamma hγ_meas j (Nat.lt_succ_iff.mp hjk) (K + 1))
    ((aux_Y0_eq esys).symm ▸ hY0_int) (fun j hj hjk ↦ (aux_Ym_eq esys j).symm ▸ hYm_int j hj
      (Nat.lt_succ_iff.mp hjk)) (by rwa [liftGamma_mimickingH_eq])
  change (esys.overlineAZero m).indicator (P[mimickingHParam esys.toAuxiliaryCoarse (liftGamma γ)
    ψStar (K + 1) | esys.toAuxiliaryCoarse.sigmaH m]) =ᵐ[P] (esys.overlineAZero m).indicator
    (P[esys.toAuxiliaryCoarse.Y0 (K + 1) | esys.toAuxiliaryCoarse.sigmaH m]) at haux
  rwa [esys.aux_sigmaH_eq hm, liftGamma_mimickingH_eq, aux_Y0_eq esys] at haux

/-- Event-restricted mimicking equality given `(\overline{L}_m, A_m)` on
`\overline{A}_{m-1} = \overline{0}`. -/
theorem mimickingHYend_condExpOn_sigmaLA_ae_eq (hcons : IsConsistentYend esys)
    (hmod : IsCorrectSNMMModelYend esys P γ ψStar) (hγ_meas : ∀ m ≤ K, Measurable (γ ψStar m))
    {m : ℕ} (hm : m ≤ K) (hY0_int : Integrable esys.Y0 P)
    (hYm_int : ∀ j, m ≤ j → j ≤ K → Integrable (esys.Ym j) P)
    (hH_int : Integrable (mimickingHYendParam esys γ ψStar) P) :
    condExpOn (esys.overlineAZero m) (esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m)
        inferInstance) P (mimickingHYendParam esys γ ψStar) =ᵐ[P.restrict (esys.overlineAZero m)]
      condExpOn (esys.overlineAZero m) (esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m)
        inferInstance) P esys.Y0 := by
  rw [ae_eq_restrict_iff_indicator_ae_eq (esys.mAZ m)]
  exact (condExpOn_overlineAZero_sigmaLA_indicator_ae_eq_Yend esys m hH_int).trans
    ((mimickingHYend_condExp_sigmaH_ae_eq esys hcons hmod hγ_meas hm hY0_int hYm_int hH_int).trans
      (condExpOn_overlineAZero_sigmaLA_indicator_ae_eq_Yend esys m hY0_int).symm)

/-- Combining mimicking with no unmeasured confounding drops `A_m` from the conditioning set. -/
theorem mimickingHYend_condExp_sigmaH_eq_Y0_sigmaG_ae [StandardBorelSpace Ω]
    (hcons : IsConsistentYend esys) (hnuc : IsNoUnmeasuredConfoundingYend esys P)
    (hmod : IsCorrectSNMMModelYend esys P γ ψStar) (hγ_meas : ∀ m ≤ K, Measurable (γ ψStar m))
    {m : ℕ} (hm : m ≤ K) (hY0_int : Integrable esys.Y0 P)
    (hYm_int : ∀ j, m ≤ j → j ≤ K → Integrable (esys.Ym j) P)
    (hH_int : Integrable (mimickingHYendParam esys γ ψStar) P) :
    (esys.overlineAZero m).indicator (P[mimickingHYendParam esys γ ψStar | esys.sigmaH m]) =ᵐ[P]
      (esys.overlineAZero m).indicator (P[esys.Y0 | esys.sigmaG m]) := by
  have hci : P[esys.Y0 | esys.sigmaH m] =ᵐ[P] P[esys.Y0 | esys.sigmaG m] := by
    rw [esys.sigmaH_eq_comap_A_sup_sigmaG m]
    exact condExp_sup_eq_of_condIndep (esys.measurable_A m).comap_le (esys.sigmaG_le m)
      esys.measurable_Y0.comap_le (hnuc m hm) (Measurable.of_comap_le le_rfl) hY0_int
  filter_upwards [mimickingHYend_condExp_sigmaH_ae_eq esys hcons hmod hγ_meas hm hY0_int hYm_int
    hH_int, hci] with ω ha hb
  by_cases hmem : ω ∈ esys.overlineAZero m
  · simp only [Set.indicator_of_mem hmem] at ha ⊢; exact ha.trans hb
  · simp only [Set.indicator_of_notMem hmem]

/-- On `\overline{A}_{m-1} = \overline{0}`, `outcomeCondExpYend` agrees a.e. with
`P[H | \overline{L}_m, \overline{A}_{m-1}, A_m]`. -/
theorem outcomeCondExpYend_ae_eq_condExp_sigmaH [StandardBorelSpace Ω]
    (hcons : IsConsistentYend esys) (hnuc : IsNoUnmeasuredConfoundingYend esys P)
    (hmod : IsCorrectSNMMModelYend esys P γ ψStar) (hγ_meas : ∀ m ≤ K, Measurable (γ ψStar m))
    {m : ℕ} (hm : m ≤ K) (hY0_int : Integrable esys.Y0 P)
    (hYm_int : ∀ j, m ≤ j → j ≤ K → Integrable (esys.Ym j) P)
    (hH_int : Integrable (mimickingHYendParam esys γ ψStar) P) :
    outcomeCondExpYend esys P γ ψStar m =ᵐ[P.restrict (esys.overlineAZero m)]
      P[mimickingHYendParam esys γ ψStar | esys.sigmaH m] := by
  rw [ae_eq_restrict_iff_indicator_ae_eq (esys.mAZ m), outcomeCondExpYend_def]
  exact (condExpOn_overlineAZero_sigmaL_indicator_ae_eq_Yend esys m hH_int).trans <|
    (mimickingHYend_condExp_sigmaG_ae_eq esys hcons hmod hγ_meas hm hY0_int hYm_int hH_int).trans
      (mimickingHYend_condExp_sigmaH_eq_Y0_sigmaG_ae esys hcons hnuc hmod hγ_meas hm hY0_int
        hYm_int hH_int).symm

/-- On `P.restrict (\overline{A}_{m-1} = \overline{0})`, conditioning `H` on
`(\overline{L}_m, A_m)` agrees a.e. with conditioning on `\overline{L}_m` alone. -/
theorem condExpOn_sigmaLA_mimickingHYend_ae_eq_outcomeCondExpYend [StandardBorelSpace Ω]
    (hcons : IsConsistentYend esys) (hnuc : IsNoUnmeasuredConfoundingYend esys P)
    (hmod : IsCorrectSNMMModelYend esys P γ ψStar) (hγ_meas : ∀ m ≤ K, Measurable (γ ψStar m))
    {m : ℕ} (hm : m ≤ K) (hY0_int : Integrable esys.Y0 P)
    (hYm_int : ∀ j, m ≤ j → j ≤ K → Integrable (esys.Ym j) P)
    (hH_int : Integrable (mimickingHYendParam esys γ ψStar) P) :
    condExpOn (esys.overlineAZero m) (esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m)
        inferInstance) P (mimickingHYendParam esys γ ψStar) =ᵐ[P.restrict (esys.overlineAZero m)]
      outcomeCondExpYend esys P γ ψStar m := by
  rw [ae_eq_restrict_iff_indicator_ae_eq (esys.mAZ m)]
  exact (condExpOn_overlineAZero_sigmaLA_indicator_ae_eq_Yend esys m hH_int).trans
    ((ae_eq_restrict_iff_indicator_ae_eq (esys.mAZ m)).mp (outcomeCondExpYend_ae_eq_condExp_sigmaH
      esys hcons hnuc hmod hγ_meas hm hY0_int hYm_int hH_int)).symm

end MimickingThms
end MimickingYend

/-! ### 4. Estimating Functions, Unbiasedness, Double Robustness, and Working Variance `1` -/

section EstimatingEquationsYend

/-- Clamps a real number `x` to the unit interval `[0, 1]`. -/
def clampUnitYend (x : ℝ) : ℝ := max 0 (min 1 x)

lemma clampUnitYend_def (x : ℝ) : clampUnitYend x = max 0 (min 1 x) := rfl

lemma clampUnitYend_mem_Icc (x : ℝ) : clampUnitYend x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma abs_boolInd_sub_clampUnitYend_le_one (b : Bool) (x : ℝ) :
    |boolInd b - clampUnitYend x| ≤ 1 := abs_le.mpr
  ⟨by linarith [boolInd_nonneg b, (clampUnitYend_mem_Icc x).2],
    by linarith [boolInd_le_one b, (clampUnitYend_mem_Icc x).1]⟩

variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (esys : EndOfStudySNMMProcess K Ω Cov)

lemma measurable_clampUnit_endPropensity (P : Measure Ω) (m : ℕ) :
    Measurable[esys.sigmaL m] fun ω ↦ clampUnitYend (endPropensityCondExp esys P m ω) :=
  (measurable_const (a := (0 : ℝ))).max
    ((measurable_const (a := (1 : ℝ))).min (measurable_endPropensityCondExp esys P m))

lemma endPropensityCondExp_mem_Icc_ae {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ}
    (hm : m ≤ K) : ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      endPropensityCondExp esys P m ω ∈ Set.Icc (0 : ℝ) 1 := by
  have heq : endPropensityCondExp esys P m = propensityCondExp esys.toAuxiliaryCoarse P m := by
    rw [endPropensityCondExp_def, propensityCondExp_def, esys.aux_sigmaL_eq hm]; rfl
  rw [heq]; exact propensityCondExp_mem_Icc_ae _ m

lemma clampUnit_endPropensity_ae_eq {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ}
    (hm : m ≤ K) {pMod_m : (Fin (m + 1) → Cov) → ℝ}
    (hp : (fun ω ↦ pMod_m (esys.histL m ω)) =ᵐ[P.restrict (esys.overlineAZero m)]
      endPropensityCondExp esys P m) :
    (fun ω ↦ pMod_m (esys.histL m ω)) =ᵐ[P.restrict (esys.overlineAZero m)]
      fun ω ↦ clampUnitYend (endPropensityCondExp esys P m ω) := by
  filter_upwards [hp, endPropensityCondExp_mem_Icc_ae esys hm] with ω h1 h2
  rw [h1]; simp only [clampUnitYend, min_eq_right h2.2, max_eq_right h2.1]

lemma integral_overlineAZero_mul_A_sub_prop_eq_zero_Yend {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} (hm : m ≤ K) {pMod_m : (Fin (m + 1) → Cov) → ℝ}
    (hp : (fun ω ↦ pMod_m (esys.histL m ω)) =ᵐ[P.restrict (esys.overlineAZero m)]
      endPropensityCondExp esys P m) {Z : Ω → ℝ}
    (hZm : AEStronglyMeasurable[esys.sigmaG m] Z P) (hZint : Integrable Z P) :
    ∫ ω in esys.overlineAZero m,
      Z ω * (boolInd (esys.A m ω) - pMod_m (esys.histL m ω)) ∂P = 0 := by
  let p' : (Fin (m + 1) → Cov × ℝ) → ℝ := fun w ↦ pMod_m (fun j ↦ (w j).1)
  have hpeq : (fun ω ↦ p' (esys.toAuxiliaryCoarse.histL m ω)) =
      fun ω ↦ pMod_m (esys.histL m ω) :=
    funext fun ω ↦ congrArg pMod_m (funext fun j ↦ by simp [esys.aux_histL_eq hm ω])
  have hp' : (fun ω ↦ p' (esys.toAuxiliaryCoarse.histL m ω)) =ᵐ[
      P.restrict (esys.toAuxiliaryCoarse.overlineAZero m)]
      propensityCondExp esys.toAuxiliaryCoarse P m := by
    change (fun ω ↦ p' (esys.toAuxiliaryCoarse.histL m ω)) =ᵐ[P.restrict (esys.overlineAZero m)] _
    rw [show propensityCondExp esys.toAuxiliaryCoarse P m = endPropensityCondExp esys P m by
      rw [endPropensityCondExp_def, propensityCondExp_def, esys.aux_sigmaL_eq hm]; rfl, hpeq]
    exact hp
  have hres := integral_indicator_overlineAZero_mul_A_sub_propensity_eq_zero
    esys.toAuxiliaryCoarse hp' (by rwa [esys.aux_sigmaG_eq hm]) hZint
  change ∫ ω in esys.overlineAZero m, Z ω * (boolInd (esys.A m ω) -
    p' (esys.toAuxiliaryCoarse.histL m ω)) ∂P = 0 at hres
  have hpeq' := congrFun hpeq; simp_rw [hpeq'] at hres; exact hres

private lemma integrable_overlineAZero_smul_Yend {P : Measure Ω} {m : ℕ}
    {B pEff : Ω → ℝ} {pMod_m : (Fin (m + 1) → Cov) → ℝ}
    {q_m : (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)} {Cp : ℝ}
    (hp_eq : pEff =ᵐ[P.restrict (esys.overlineAZero m)] fun ω ↦ pMod_m (esys.histL m ω))
    (hp_m : AEStronglyMeasurable pEff (P.restrict (esys.overlineAZero m)))
    (hp_bdd : ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)), |boolInd (esys.A m ω) - pEff ω| ≤ Cp)
    (hBm : AEStronglyMeasurable B (P.restrict (esys.overlineAZero m)))
    (hB_int : Integrable B (P.restrict (esys.overlineAZero m))) (hq_m : Measurable q_m)
    (hq_bdd : ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)), ‖q_m (esys.histL m ω)‖ ≤ C) :
    Integrable ((esys.overlineAZero m).indicator fun ω ↦
      (B ω * (boolInd (esys.A m ω) - pMod_m (esys.histL m ω))) • q_m (esys.histL m ω)) P := by
  obtain ⟨Cq, hCq⟩ := hq_bdd; rw [integrable_indicator_iff (esys.mAZ m)]
  have h_aesm : AEStronglyMeasurable
      (fun ω ↦ (B ω * (boolInd (esys.A m ω) - pEff ω)) • q_m (esys.histL m ω))
      (P.restrict (esys.overlineAZero m)) :=
    (hBm.mul ((measurable_boolInd (esys.measurable_A m)).aestronglyMeasurable.sub hp_m)).smul
      (hq_m.comp (esys.measurable_histL m)).aestronglyMeasurable
  refine Integrable.congr ((hB_int.norm.const_mul (max Cp 0 * max Cq 0)).mono' h_aesm ?_)
    (hp_eq.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
  filter_upwards [hp_bdd, hCq] with ω hpω hqω; rw [norm_smul, Real.norm_eq_abs, abs_mul]
  calc |B ω| * |boolInd (esys.A m ω) - pEff ω| * ‖q_m (esys.histL m ω)‖
      ≤ |B ω| * max Cp 0 * max Cq 0 := mul_le_mul (mul_le_mul_of_nonneg_left
        (hpω.trans (le_max_left Cp 0)) (abs_nonneg _)) (hqω.trans (le_max_left Cq 0))
        (norm_nonneg _) (by positivity)
    _ = max Cp 0 * max Cq 0 * ‖B ω‖ := by rw [Real.norm_eq_abs]; ring

lemma integrable_overlineAZero_prop_smul_Yend {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} (hm : m ≤ K) {B : Ω → ℝ} {pMod_m : (Fin (m + 1) → Cov) → ℝ}
    {q_m : (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hp : (fun ω ↦ pMod_m (esys.histL m ω)) =ᵐ[P.restrict (esys.overlineAZero m)]
      endPropensityCondExp esys P m)
    (hBm : AEStronglyMeasurable B (P.restrict (esys.overlineAZero m)))
    (hB_int : Integrable B (P.restrict (esys.overlineAZero m))) (hq_m : Measurable q_m)
    (hq_bdd : ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)), ‖q_m (esys.histL m ω)‖ ≤ C) :
    Integrable ((esys.overlineAZero m).indicator fun ω ↦
      (B ω * (boolInd (esys.A m ω) - pMod_m (esys.histL m ω))) • q_m (esys.histL m ω)) P :=
  integrable_overlineAZero_smul_Yend esys (clampUnit_endPropensity_ae_eq esys hm hp).symm
    ((measurable_clampUnit_endPropensity esys P m).mono (esys.sigmaL_le m)
      le_rfl).aestronglyMeasurable.restrict
    (Filter.Eventually.of_forall fun ω ↦ abs_boolInd_sub_clampUnitYend_le_one (esys.A m ω) _)
    hBm hB_int hq_m hq_bdd

lemma integral_mul_eq_condExp_sigmaH {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ}
    {W D : Ω → ℝ} (hW_mH : StronglyMeasurable[esys.sigmaH m] W) {C : ℝ}
    (hW_bdd : ∀ᵐ ω ∂P, ‖W ω‖ ≤ C) (hD_int : Integrable D P) :
    ∫ ω, W ω * D ω ∂P = ∫ ω, W ω * P[D | esys.sigmaH m] ω ∂P := by
  have hWD := hD_int.bdd_mul ((hW_mH.mono (esys.sigmaH_le m)).aestronglyMeasurable) hW_bdd
  rw [← integral_condExp (esys.sigmaH_le m),
    show (fun ω ↦ P[fun ω ↦ W ω * D ω | esys.sigmaH m] ω) = P[W * D | esys.sigmaH m] from rfl,
    integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hW_mH hWD hD_int)]
  rfl

/-- Baseline end-of-study estimating function `G(\psi, \theta, q)`. -/
def estFnGYend (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (q : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) : EuclideanSpace ℝ (Fin p) := by
  classical
  exact ∑ m ∈ Finset.range (K + 1), (if ω ∈ esys.overlineAZero m then
    mimickingHYendParam esys γ ψ ω * (boolInd (esys.A m ω) - pMod m (esys.histL m ω)) else 0) •
    q m (esys.histL m ω)

lemma estFnGYend_def (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (q : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) : estFnGYend esys γ pMod q ψ ω =
    ∑ m ∈ Finset.range (K + 1), ((esys.overlineAZero m).indicator fun ω' ↦
      (mimickingHYendParam esys γ ψ ω' * (boolInd (esys.A m ω') - pMod m (esys.histL m ω'))) •
        q m (esys.histL m ω')) ω := by classical simp [estFnGYend, Set.indicator_apply]

/-- Doubly-robust end-of-study estimating function `G^*(\psi, pMod, eMod, q)`. -/
def estFnGStarModelYend (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (pMod eMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (q : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) : EuclideanSpace ℝ (Fin p) := by
  classical
  exact ∑ m ∈ Finset.range (K + 1), (if ω ∈ esys.overlineAZero m then
    (mimickingHYendParam esys γ ψ ω - eMod m (esys.histL m ω)) *
      (boolInd (esys.A m ω) - pMod m (esys.histL m ω)) else 0) • q m (esys.histL m ω)

lemma estFnGStarModelYend_def (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (pMod eMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (q : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) : estFnGStarModelYend esys γ pMod eMod q ψ ω =
    ∑ m ∈ Finset.range (K + 1), ((esys.overlineAZero m).indicator fun ω' ↦
      ((mimickingHYendParam esys γ ψ ω' - eMod m (esys.histL m ω')) *
        (boolInd (esys.A m ω') - pMod m (esys.histL m ω'))) • q m (esys.histL m ω')) ω := by
  classical simp [estFnGStarModelYend, Set.indicator_apply]

/-- Doubly-robust end-of-study estimating function `G^*` using `outcomeCondExpYendFn`. -/
def estFnGStarYend (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (q : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
  estFnGStarModelYend esys γ pMod (fun m ↦ outcomeCondExpYendFn esys P γ ψ m) q ψ ω

lemma estFnGStarYend_def (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (q : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) : estFnGStarYend esys P γ pMod q ψ ω =
    estFnGStarModelYend esys γ pMod (fun m ↦ outcomeCondExpYendFn esys P γ ψ m) q ψ ω := rfl

/-- Correct outcome-regression specification on `\overline{A}_{m-1} = \overline{0}`. -/
def IsCorrectOutcomeModelYend (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (ψStar : EuclideanSpace ℝ (Fin p)) (eMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ) : Prop :=
  ∀ m ≤ K, (fun ω ↦ eMod m (esys.histL m ω)) =ᵐ[P.restrict (esys.overlineAZero m)]
    outcomeCondExpYend esys P γ ψStar m

@[simp] lemma isCorrectOutcomeModelYend_iff {P : Measure Ω}
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {ψStar : EuclideanSpace ℝ (Fin p)} {eMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ} :
    IsCorrectOutcomeModelYend esys P γ ψStar eMod ↔ ∀ m ≤ K,
      (fun ω ↦ eMod m (esys.histL m ω)) =ᵐ[P.restrict (esys.overlineAZero m)]
        outcomeCondExpYend esys P γ ψStar m := Iff.rfl

private lemma outcomeCondExpYendFn_integrable (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (m : ℕ) :
    Integrable (fun ω ↦ outcomeCondExpYendFn esys P γ ψ m (esys.histL m ω))
      (P.restrict (esys.overlineAZero m)) := by
  rw [show (fun ω ↦ outcomeCondExpYendFn esys P γ ψ m (esys.histL m ω)) =
      outcomeCondExpYend esys P γ ψ m from (outcomeCondExpYend_eq_comp esys P γ ψ m).symm,
    outcomeCondExpYend_def, condExpOn_def]
  exact integrable_condExp

section UnbiasednessYend
variable [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
  {pMod eMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
  {q : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
  {ψStar : EuclideanSpace ℝ (Fin p)}

private lemma condExp_indicator_H_sub_e_ae {m : ℕ} (hm : m ≤ K) {eMod_m : (Fin (m + 1) → Cov) → ℝ}
    (hcons : IsConsistentYend esys) (hnuc : IsNoUnmeasuredConfoundingYend esys P)
    (hmod : IsCorrectSNMMModelYend esys P γ ψStar) (hγ : ∀ m ≤ K, Measurable (γ ψStar m))
    (he_m : Measurable eMod_m)
    (he_int : Integrable (fun ω ↦ eMod_m (esys.histL m ω)) (P.restrict (esys.overlineAZero m)))
    (hY0 : Integrable esys.Y0 P) (hYm : ∀ j ≤ K, Integrable (esys.Ym j) P)
    (hH : Integrable (mimickingHYendParam esys γ ψStar) P) :
    P[(esys.overlineAZero m).indicator (fun ω ↦ mimickingHYendParam esys γ ψStar ω -
        eMod_m (esys.histL m ω)) | esys.sigmaH m] =ᵐ[P]
      (esys.overlineAZero m).indicator
        fun ω ↦ P[esys.Y0 | esys.sigmaG m] ω - eMod_m (esys.histL m ω) := by
  have he_P := (integrable_indicator_iff (esys.mAZ m)).mpr he_int
  have he_mH : StronglyMeasurable[esys.sigmaH m]
      ((esys.overlineAZero m).indicator fun ω ↦ eMod_m (esys.histL m ω)) :=
    ((he_m.comp (Measurable.of_comap_le le_rfl)).mono
      (le_sup_left.trans (esys.sigmaG_le_sigmaH m)) le_rfl).stronglyMeasurable.indicator
      (esys.measurableSet_overlineAZero_sigmaH m)
  rw [show (esys.overlineAZero m).indicator (fun ω ↦ mimickingHYendParam esys γ ψStar ω -
      eMod_m (esys.histL m ω)) = (esys.overlineAZero m).indicator
      (mimickingHYendParam esys γ ψStar) -
      (esys.overlineAZero m).indicator (fun ω ↦ eMod_m (esys.histL m ω))
    from by ext ω; by_cases hmem : ω ∈ esys.overlineAZero m <;> simp [hmem]]
  filter_upwards [condExp_sub (hH.indicator (esys.mAZ m)) he_P (esys.sigmaH m),
    condExp_indicator hH (esys.measurableSet_overlineAZero_sigmaH m),
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (esys.sigmaH_le m) he_mH he_P),
    mimickingHYend_condExp_sigmaH_eq_Y0_sigmaG_ae esys hcons hnuc hmod hγ hm
      hY0 (fun j _ hjK ↦ hYm j hjK) hH] with ω hs hi he hmim
  simp only [Pi.sub_apply] at hs ⊢
  by_cases hmem : ω ∈ esys.overlineAZero m
  · simp only [Set.indicator_of_mem hmem] at hmim ⊢; rw [hs, hi, he]; simp [hmem, hmim]
  · simp only [Set.indicator_of_notMem hmem] at hmim ⊢; rw [hs, hi, he]; simp [hmem]

omit [StandardBorelSpace Ω] [IsFiniteMeasure P] in
private lemma integral_estFnGStarModelYend_eq_zero_of_coords
    (hterm : ∀ m ∈ Finset.range (K + 1), Integrable ((esys.overlineAZero m).indicator fun ω ↦
      ((mimickingHYendParam esys γ ψStar ω - eMod m (esys.histL m ω)) *
        (boolInd (esys.A m ω) - pMod m (esys.histL m ω))) • q m (esys.histL m ω)) P)
    (hcoord : ∀ m ≤ K, ∀ i : Fin p, ∫ ω, ((esys.overlineAZero m).indicator fun ω' ↦
      ((mimickingHYendParam esys γ ψStar ω' - eMod m (esys.histL m ω')) *
        (boolInd (esys.A m ω') - pMod m (esys.histL m ω'))) •
        q m (esys.histL m ω')) ω i ∂P = 0) :
    ∫ ω, estFnGStarModelYend esys γ pMod eMod q ψStar ω ∂P = 0 := by
  rw [show estFnGStarModelYend esys γ pMod eMod q ψStar = _ from
    funext (estFnGStarModelYend_def esys γ pMod eMod q ψStar), integral_finsetSum _ hterm]
  refine Finset.sum_eq_zero fun m hm ↦ PiLp.ext fun i ↦ ?_
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hterm m hm)
  simp only [EuclideanSpace.coe_proj] at hproj
  rw [← hproj, hcoord m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) i]; rfl

omit [StandardBorelSpace Ω] in
private lemma stronglyMeasurable_sigmaH_ind_sub_mul {m : ℕ} {g : Ω → ℝ}
    (hg : Measurable[esys.sigmaL m] g) {q_m : (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hq : Measurable q_m) (i : Fin p) :
    StronglyMeasurable[esys.sigmaH m] ((esys.overlineAZero m).indicator fun ω ↦
      (boolInd (esys.A m ω) - g ω) * q_m (esys.histL m ω) i) :=
  (((esys.measurable_boolInd_A_sigmaH m).sub
    (hg.mono (le_sup_left.trans (esys.sigmaG_le_sigmaH m)) le_rfl)).mul
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      (hq.comp (Measurable.of_comap_le le_rfl))).mono
      (le_sup_left.trans (esys.sigmaG_le_sigmaH m)) le_rfl)).stronglyMeasurable.indicator
    (esys.measurableSet_overlineAZero_sigmaH m)

/-- First double-robustness branch: `estFnGStarModelYend` has expectation `0` at `ψ_*` whenever
the propensity model `pMod` is correctly specified (for any integrable `eMod`). -/
theorem integral_estFnGStarModelYend_eq_zero_of_propensity (hcons : IsConsistentYend esys)
    (hnuc : IsNoUnmeasuredConfoundingYend esys P) (hmod : IsCorrectSNMMModelYend esys P γ ψStar)
    (hpMod : IsCorrectPropensityModelYend esys P pMod) (hγ_meas : ∀ m ≤ K, Measurable (γ ψStar m))
    (he_meas : ∀ m ≤ K, Measurable (eMod m)) (he_int : ∀ m ≤ K, Integrable
      (fun ω ↦ eMod m (esys.histL m ω)) (P.restrict (esys.overlineAZero m)))
    (hq_meas : ∀ m ≤ K, Measurable (q m)) (hq_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict
      (esys.overlineAZero m)), ‖q m (esys.histL m ω)‖ ≤ C) (hY0_int : Integrable esys.Y0 P)
    (hYm_int : ∀ m ≤ K, Integrable (esys.Ym m) P)
    (hH_int : Integrable (mimickingHYendParam esys γ ψStar) P) :
    ∫ ω, estFnGStarModelYend esys γ pMod eMod q ψStar ω ∂P = 0 := by
  refine integral_estFnGStarModelYend_eq_zero_of_coords esys (fun m hm ↦ ?_) (fun m hmK i ↦ ?_)
  · have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact integrable_overlineAZero_prop_smul_Yend esys hmK (hpMod m hmK)
      ((measurable_mimickingHYend esys hγ_meas).sub ((he_meas m hmK).comp
        (esys.measurable_histL m))).aestronglyMeasurable.restrict
      (hH_int.integrableOn.sub (he_int m hmK)) (hq_meas m hmK) (hq_bdd m hmK)
  · obtain ⟨Cq, hCq⟩ := hq_bdd m hmK
    let M := (esys.overlineAZero m).indicator fun ω ↦ (boolInd (esys.A m ω) -
      clampUnitYend (endPropensityCondExp esys P m ω)) * q m (esys.histL m ω) i
    let D := (esys.overlineAZero m).indicator
      (fun ω ↦ mimickingHYendParam esys γ ψStar ω - eMod m (esys.histL m ω))
    have hM_bdd : ∀ᵐ ω ∂P, ‖M ω‖ ≤ max Cq 0 := by
      filter_upwards [(ae_restrict_iff' (esys.mAZ m)).mp hCq] with ω hω
      by_cases hmem : ω ∈ esys.overlineAZero m
      · simp only [M, Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (abs_boolInd_sub_clampUnitYend_le_one (esys.A m ω) _)
          ((PiLp.norm_apply_le _ i).trans ((hω hmem).trans (le_max_left _ _)))
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      · simp [M, Set.indicator_of_notMem hmem]
    have hMD : (fun ω ↦ ((esys.overlineAZero m).indicator fun ω' ↦ ((mimickingHYendParam esys
        γ ψStar ω' - eMod m (esys.histL m ω')) * (boolInd (esys.A m ω') -
        pMod m (esys.histL m ω'))) • q m (esys.histL m ω')) ω i) =ᵐ[P] fun ω ↦ M ω * D ω := by
      filter_upwards [(ae_restrict_iff' (esys.mAZ m)).mp
        (clampUnit_endPropensity_ae_eq esys hmK (hpMod m hmK))] with ω hω
      by_cases hmem : ω ∈ esys.overlineAZero m
      · simp only [Set.indicator_of_mem hmem, M, D, PiLp.smul_apply, smul_eq_mul, hω hmem]; ring
      · simp [Set.indicator_of_notMem hmem, M, D]
    have hq_mL : Measurable[esys.sigmaL m] (fun ω ↦ q m (esys.histL m ω) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
        ((hq_meas m hmK).comp (Measurable.of_comap_le le_rfl))
    let Z := (esys.overlineAZero m).indicator
      fun ω ↦ q m (esys.histL m ω) i * (P[esys.Y0 | esys.sigmaG m] ω - eMod m (esys.histL m ω))
    have hZ_mG : AEStronglyMeasurable[esys.sigmaG m] Z P :=
      (((hq_mL.mono (le_sup_left : esys.sigmaL m ≤ esys.sigmaG m) le_rfl).stronglyMeasurable.mul
        ((stronglyMeasurable_condExp :
          StronglyMeasurable[esys.sigmaG m] P[esys.Y0 | esys.sigmaG m]).sub
          (((he_meas m hmK).comp (Measurable.of_comap_le le_rfl)).mono
            (le_sup_left : esys.sigmaL m ≤ esys.sigmaG m) le_rfl).stronglyMeasurable)).indicator
        (esys.measurableSet_overlineAZero_sigmaG m)).aestronglyMeasurable
    have hZ_int : Integrable Z P := (integrable_indicator_iff (esys.mAZ m)).mpr
      (((integrable_condExp : Integrable P[esys.Y0 | esys.sigmaG m] P).integrableOn.sub
        (he_int m hmK)).bdd_mul
        ((hq_mL.mono (esys.sigmaL_le m) le_rfl).aestronglyMeasurable.restrict)
        (hCq.mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le _ i).trans hω))
    have hrew : (fun ω ↦ M ω * P[D | esys.sigmaH m] ω) =ᵐ[P] (esys.overlineAZero m).indicator
        fun ω ↦ Z ω * (boolInd (esys.A m ω) - pMod m (esys.histL m ω)) := by
      filter_upwards [condExp_indicator_H_sub_e_ae esys hmK hcons hnuc hmod hγ_meas
        (he_meas m hmK) (he_int m hmK) hY0_int hYm_int hH_int,
        (ae_restrict_iff' (esys.mAZ m)).mp (clampUnit_endPropensity_ae_eq esys hmK
          (hpMod m hmK))] with ω h1 h2
      by_cases hmem : ω ∈ esys.overlineAZero m
      · simp only [Set.indicator_of_mem hmem, M, Z] at h1 ⊢; rw [h1, h2 hmem]; ring
      · simp [M, Set.indicator_of_notMem hmem]
    have hM_mH : StronglyMeasurable[esys.sigmaH m] M :=
      stronglyMeasurable_sigmaH_ind_sub_mul esys (measurable_clampUnit_endPropensity esys P m)
        (hq_meas m hmK) i
    have hD_int : Integrable D P :=
      (integrable_indicator_iff (esys.mAZ m)).mpr (hH_int.integrableOn.sub (he_int m hmK))
    rw [integral_congr_ae hMD, integral_mul_eq_condExp_sigmaH esys hM_mH hM_bdd hD_int,
      integral_congr_ae hrew, integral_indicator (esys.mAZ m)]
    exact integral_overlineAZero_mul_A_sub_prop_eq_zero_Yend esys hmK (hpMod m hmK) hZ_mG hZ_int

/-- Unbiasedness of `estFnGYend` at `ψ_*`. -/
theorem integral_estFnGYend_eq_zero (hcons : IsConsistentYend esys)
    (hnuc : IsNoUnmeasuredConfoundingYend esys P) (hmod : IsCorrectSNMMModelYend esys P γ ψStar)
    (hpMod : IsCorrectPropensityModelYend esys P pMod) (hγ_meas : ∀ m ≤ K, Measurable (γ ψStar m))
    (hq_meas : ∀ m ≤ K, Measurable (q m)) (hq_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict
      (esys.overlineAZero m)), ‖q m (esys.histL m ω)‖ ≤ C) (hY0_int : Integrable esys.Y0 P)
    (hYm_int : ∀ m ≤ K, Integrable (esys.Ym m) P)
    (hH_int : Integrable (mimickingHYendParam esys γ ψStar) P) :
    ∫ ω, estFnGYend esys γ pMod q ψStar ω ∂P = 0 := by
  rw [show estFnGYend esys γ pMod q ψStar = estFnGStarModelYend esys γ pMod (fun _ _ ↦ 0) q ψStar
    from by ext ω; rw [estFnGYend_def, estFnGStarModelYend_def]; simp [sub_zero]]
  exact integral_estFnGStarModelYend_eq_zero_of_propensity esys hcons hnuc hmod hpMod hγ_meas
    (fun _ _ ↦ measurable_const) (fun _ _ ↦ integrable_zero _ _ _) hq_meas hq_bdd hY0_int
    hYm_int hH_int

/-- Unbiasedness of `estFnGStarYend` at `ψ_*` under correct SNMM and propensity models. -/
theorem integral_estFnGStarYend_eq_zero (hcons : IsConsistentYend esys)
    (hnuc : IsNoUnmeasuredConfoundingYend esys P) (hmod : IsCorrectSNMMModelYend esys P γ ψStar)
    (hpMod : IsCorrectPropensityModelYend esys P pMod) (hγ_meas : ∀ m ≤ K, Measurable (γ ψStar m))
    (hq_meas : ∀ m ≤ K, Measurable (q m)) (hq_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict
      (esys.overlineAZero m)), ‖q m (esys.histL m ω)‖ ≤ C) (hY0_int : Integrable esys.Y0 P)
    (hYm_int : ∀ m ≤ K, Integrable (esys.Ym m) P)
    (hH_int : Integrable (mimickingHYendParam esys γ ψStar) P) :
    ∫ ω, estFnGStarYend esys P γ pMod q ψStar ω ∂P = 0 :=
  integral_estFnGStarModelYend_eq_zero_of_propensity esys hcons hnuc hmod hpMod hγ_meas
    (fun m _ ↦ measurable_outcomeCondExpYendFn esys P γ ψStar m)
    (fun m _ ↦ outcomeCondExpYendFn_integrable esys P γ ψStar m) hq_meas hq_bdd hY0_int hYm_int
    hH_int

/-- Second double-robustness branch: `estFnGStarModelYend` has expectation `0` at `ψ_*` whenever
the outcome-regression model `eMod` is correctly specified. -/
theorem integral_estFnGStarModelYend_eq_zero_of_outcome (hcons : IsConsistentYend esys)
    (hnuc : IsNoUnmeasuredConfoundingYend esys P) (hmod : IsCorrectSNMMModelYend esys P γ ψStar)
    (heMod : IsCorrectOutcomeModelYend esys P γ ψStar eMod) (hγ_meas : ∀ m ≤ K,
      Measurable (γ ψStar m)) (hp_meas : ∀ m ≤ K, Measurable (pMod m)) (hp_bdd : ∀ m ≤ K, ∃ C : ℝ,
      ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)), |pMod m (esys.histL m ω)| ≤ C)
    (he_meas : ∀ m ≤ K, Measurable (eMod m)) (hq_meas : ∀ m ≤ K, Measurable (q m))
    (hq_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ‖q m (esys.histL m ω)‖ ≤ C) (hY0_int : Integrable esys.Y0 P)
    (hYm_int : ∀ m ≤ K, Integrable (esys.Ym m) P)
    (hH_int : Integrable (mimickingHYendParam esys γ ψStar) P) :
    ∫ ω, estFnGStarModelYend esys γ pMod eMod q ψStar ω ∂P = 0 := by
  have he_i : ∀ m ≤ K, Integrable (fun ω ↦ eMod m (esys.histL m ω))
      (P.restrict (esys.overlineAZero m)) := fun m hm ↦
    (integrable_condExp : Integrable (outcomeCondExpYend esys P γ ψStar m) _).congr
      (heMod m hm).symm
  refine integral_estFnGStarModelYend_eq_zero_of_coords esys (fun m hm ↦ ?_) (fun m hmK i ↦ ?_)
  · have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); obtain ⟨Cp, hCp⟩ := hp_bdd m hmK
    exact integrable_overlineAZero_smul_Yend esys EventuallyEq.rfl
      ((hp_meas m hmK).comp (esys.measurable_histL m)).aestronglyMeasurable.restrict
      (hCp.mono fun ω hpω ↦ (abs_sub _ _).trans (add_le_add
        (by rw [abs_of_nonneg (boolInd_nonneg _)]; exact boolInd_le_one _) hpω))
      ((measurable_mimickingHYend esys hγ_meas).sub ((he_meas m hmK).comp
        (esys.measurable_histL m))).aestronglyMeasurable.restrict
      (hH_int.integrableOn.sub (he_i m hmK)) (hq_meas m hmK) (hq_bdd m hmK)
  · obtain ⟨Cp, hCp⟩ := hp_bdd m hmK; obtain ⟨Cq, hCq⟩ := hq_bdd m hmK
    let R := (esys.overlineAZero m).indicator
      (fun ω ↦ mimickingHYendParam esys γ ψStar ω - eMod m (esys.histL m ω))
    let W := (esys.overlineAZero m).indicator
      (fun ω ↦ (boolInd (esys.A m ω) - pMod m (esys.histL m ω)) * q m (esys.histL m ω) i)
    have hW_bdd : ∀ᵐ ω ∂P, ‖W ω‖ ≤ (1 + max Cp 0) * max Cq 0 := by
      filter_upwards [(ae_restrict_iff' (esys.mAZ m)).mp (hCp.and hCq)] with ω hω
      by_cases hmem : ω ∈ esys.overlineAZero m
      · obtain ⟨hpω, hqω⟩ := hω hmem
        simp only [W, Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((abs_sub _ _).trans (add_le_add (by
          rw [abs_of_nonneg (boolInd_nonneg _)]; exact boolInd_le_one _)
          (hpω.trans (le_max_left _ _)))) ((PiLp.norm_apply_le _ i).trans
            (hqω.trans (le_max_left _ _))) (abs_nonneg _) (by positivity)
      · simp only [W, Set.indicator_of_notMem hmem, norm_zero]; positivity
    have hR0 : P[R | esys.sigmaH m] =ᵐ[P] 0 := by
      filter_upwards [condExp_indicator_H_sub_e_ae esys hmK hcons hnuc hmod hγ_meas
          (he_meas m hmK) (he_i m hmK) hY0_int hYm_int hH_int,
        (ae_eq_restrict_iff_indicator_ae_eq (esys.mAZ m)).mp ((heMod m hmK).trans
          (outcomeCondExpYend_ae_eq_condExp_sigmaH esys hcons hnuc hmod hγ_meas hmK hY0_int
            (fun j _ hjK ↦ hYm_int j hjK) hH_int)),
        mimickingHYend_condExp_sigmaH_eq_Y0_sigmaG_ae esys hcons hnuc hmod hγ_meas hmK hY0_int
          (fun j _ hjK ↦ hYm_int j hjK) hH_int] with ω ha hb hc
      by_cases hmem : ω ∈ esys.overlineAZero m
      · simp only [Set.indicator_of_mem hmem] at ha hb hc
        simp only [Pi.zero_apply]; dsimp only [R]; rw [ha, hb, hc, sub_self]
      · simp only [Set.indicator_of_notMem hmem] at ha; exact ha
    have hW_mH : StronglyMeasurable[esys.sigmaH m] W :=
      stronglyMeasurable_sigmaH_ind_sub_mul esys
        ((hp_meas m hmK).comp (Measurable.of_comap_le le_rfl)) (hq_meas m hmK) i
    have hR_int : Integrable R P :=
      (integrable_indicator_iff (esys.mAZ m)).mpr (hH_int.integrableOn.sub (he_i m hmK))
    rw [show (fun ω ↦ ((esys.overlineAZero m).indicator fun ω' ↦ ((mimickingHYendParam esys γ
        ψStar ω' - eMod m (esys.histL m ω')) * (boolInd (esys.A m ω') -
        pMod m (esys.histL m ω'))) • q m (esys.histL m ω')) ω i) = fun ω ↦ W ω * R ω from by
      ext ω; by_cases hmem : ω ∈ esys.overlineAZero m <;> simp [hmem, W, R]; ring,
      integral_mul_eq_condExp_sigmaH esys hW_mH hW_bdd hR_int]
    exact integral_eq_zero_of_ae (hR0.mono fun ω hω ↦ by simp [hω])

/-- Double robustness of `estFnGStarModelYend`. -/
theorem integral_estFnGStarModelYend_eq_zero_of_either (hcons : IsConsistentYend esys)
    (hnuc : IsNoUnmeasuredConfoundingYend esys P) (hmod : IsCorrectSNMMModelYend esys P γ ψStar)
    (hDR : IsCorrectPropensityModelYend esys P pMod ∨
      IsCorrectOutcomeModelYend esys P γ ψStar eMod)
    (hγ_meas : ∀ m ≤ K, Measurable (γ ψStar m)) (hp_meas : ∀ m ≤ K, Measurable (pMod m))
    (hp_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      |pMod m (esys.histL m ω)| ≤ C) (he_meas : ∀ m ≤ K, Measurable (eMod m))
    (he_int : ∀ m ≤ K, Integrable (fun ω ↦ eMod m (esys.histL m ω)) (P.restrict
      (esys.overlineAZero m))) (hq_meas : ∀ m ≤ K, Measurable (q m)) (hq_bdd : ∀ m ≤ K, ∃ C : ℝ,
      ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)), ‖q m (esys.histL m ω)‖ ≤ C)
    (hY0_int : Integrable esys.Y0 P) (hYm_int : ∀ m ≤ K, Integrable (esys.Ym m) P)
    (hH_int : Integrable (mimickingHYendParam esys γ ψStar) P) :
    ∫ ω, estFnGStarModelYend esys γ pMod eMod q ψStar ω ∂P = 0 :=
  hDR.elim
    (fun hpMod ↦ integral_estFnGStarModelYend_eq_zero_of_propensity esys hcons hnuc hmod hpMod
      hγ_meas he_meas he_int hq_meas hq_bdd hY0_int hYm_int hH_int)
    (fun heMod ↦ integral_estFnGStarModelYend_eq_zero_of_outcome esys hcons hnuc hmod heMod
      hγ_meas hp_meas hp_bdd he_meas hq_meas hq_bdd hY0_int hYm_int hH_int)

/-- Evaluating `E[H_{\tilde{ψ}} | \overline{L}_m, \overline{A}_{m-1}=0]` at any preliminary
`\tilde{\psi}` retains unbiasedness at `ψ_*` whenever `pMod` is correctly specified. -/
theorem integral_estFnGStarModelYend_prelimPsi_eq_zero_of_propensity
    {ψTilde : EuclideanSpace ℝ (Fin p)} (hcons : IsConsistentYend esys)
    (hnuc : IsNoUnmeasuredConfoundingYend esys P) (hmod : IsCorrectSNMMModelYend esys P γ ψStar)
    (hpMod : IsCorrectPropensityModelYend esys P pMod) (hγ_meas : ∀ m ≤ K, Measurable (γ ψStar m))
    (hq_meas : ∀ m ≤ K, Measurable (q m)) (hq_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict
      (esys.overlineAZero m)), ‖q m (esys.histL m ω)‖ ≤ C) (hY0_int : Integrable esys.Y0 P)
    (hYm_int : ∀ m ≤ K, Integrable (esys.Ym m) P)
    (hH_int : Integrable (mimickingHYendParam esys γ ψStar) P) :
    ∫ ω, estFnGStarModelYend esys γ pMod (fun m ↦ outcomeCondExpYendFn esys P γ ψTilde m) q
      ψStar ω ∂P = 0 :=
  integral_estFnGStarModelYend_eq_zero_of_propensity esys hcons hnuc hmod hpMod hγ_meas
    (fun m _ ↦ measurable_outcomeCondExpYendFn esys P γ ψTilde m)
    (fun m _ ↦ outcomeCondExpYendFn_integrable esys P γ ψTilde m) hq_meas hq_bdd hY0_int hYm_int
    hH_int

end UnbiasednessYend

/-- Working-variance-`1` weight replacing `Var[H | \overline{L}_m, \overline{A}_{m-1}=0]` by
`1`. -/
def qOptWorkingOneYend (delta : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (m : ℕ) (hl : Fin (m + 1) → Cov) : EuclideanSpace ℝ (Fin p) := (1 : ℝ)⁻¹ • delta m hl
omit [MeasurableSpace Cov] in
lemma qOptWorkingOneYend_def (delta : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (m : ℕ) (hl : Fin (m + 1) → Cov) :
    qOptWorkingOneYend delta m hl = (1 : ℝ)⁻¹ • delta m hl := rfl
omit [MeasurableSpace Cov] in
@[simp] lemma qOptWorkingOneYend_apply (delta : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ
    (Fin p)) (m : ℕ) (hl : Fin (m + 1) → Cov) : qOptWorkingOneYend delta m hl = delta m hl := by
  simp [qOptWorkingOneYend]

/-- Working variance `1` preserves unbiasedness and double robustness. -/
theorem integral_estFnGStarModelYend_workingOne_eq_zero_of_either [StandardBorelSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) →
      Cov) → ℝ} {pMod eMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ} {delta : ∀ m : ℕ, (Fin (m + 1) →
      Cov) → EuclideanSpace ℝ (Fin p)} {ψStar : EuclideanSpace ℝ (Fin p)}
    (hcons : IsConsistentYend esys) (hnuc : IsNoUnmeasuredConfoundingYend esys P)
    (hmod : IsCorrectSNMMModelYend esys P γ ψStar) (hDR : IsCorrectPropensityModelYend esys P pMod
      ∨ IsCorrectOutcomeModelYend esys P γ ψStar eMod) (hγ_meas : ∀ m ≤ K, Measurable (γ ψStar m))
    (hp_meas : ∀ m ≤ K, Measurable (pMod m)) (hp_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict
      (esys.overlineAZero m)), |pMod m (esys.histL m ω)| ≤ C) (he_meas : ∀ m ≤ K, Measurable
      (eMod m)) (he_int : ∀ m ≤ K, Integrable (fun ω ↦ eMod m (esys.histL m ω)) (P.restrict
      (esys.overlineAZero m))) (hdelta_meas : ∀ m ≤ K, Measurable (delta m))
    (hdelta_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ‖delta m (esys.histL m ω)‖ ≤ C)
    (hY0_int : Integrable esys.Y0 P) (hYm_int : ∀ m ≤ K, Integrable (esys.Ym m) P)
    (hH_int : Integrable (mimickingHYendParam esys γ ψStar) P) :
    ∫ ω, estFnGStarModelYend esys γ pMod eMod (qOptWorkingOneYend delta) ψStar ω ∂P = 0 := by
  have hq_eq : ∀ m, qOptWorkingOneYend delta m = delta m :=
    fun m ↦ funext (qOptWorkingOneYend_apply delta m)
  exact integral_estFnGStarModelYend_eq_zero_of_either esys hcons hnuc hmod hDR hγ_meas hp_meas
    hp_bdd he_meas he_int (fun m hm ↦ (hq_eq m).symm ▸ hdelta_meas m hm)
    (fun m hm ↦ (hq_eq m).symm ▸ hdelta_bdd m hm) hY0_int hYm_int hH_int

end EstimatingEquationsYend

end Papers.arxiv_2106_12677
end
