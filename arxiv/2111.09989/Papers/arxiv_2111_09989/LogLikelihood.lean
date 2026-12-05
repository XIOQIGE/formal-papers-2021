module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristomenis Tsopelakos, Georgios Fellouris,
   "Sequential anomaly detection with sampling constraints", arXiv:2111.09989,
   https://arxiv.org/abs/2111.09989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2111_09989.Defs

import PaperLib.Statistics.Sequential.LikelihoodRatioTest
import PaperLib.Statistics.Sequential.WaldIdentity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Process.StoppedValue

/-!
# Log-Likelihood Ratio Processes, Change of Measure, and Optional Sampling

Formalizes pre-observation independence, local/pairwise/global/centered log-likelihood ratio (LLR)
processes, martingale and optional sampling identities, exact change-of-measure
identities on `ℱ_n^R` and `ℱ_T^R`, and stopped test-martingale tail bounds for Aristomenis
Tsopelakos and Georgios Fellouris, *Sequential anomaly detection under sampling constraints*
(`arXiv:2111.09989`).

## Main declarations

* **Pre-observation independence**: `indep_rand_samplingSigma`,
  `indep_obs_preObsSigma`, `indep_obs_coord_preObsSigma`, `indep_obs_coord_samplingSigma`.
* **LLR processes**: `llrDrift`, `localLLR`, `pairLLR`, `globalLLR`, `centeredLLR`, with `_def`,
  `_zero`, `_succ`, algebraic identities, `measurable_*`, `stronglyAdapted_*`, and `integrable_*`.
* **Martingale & OST**: `martingale_centeredLLR`,
  `condExp_abs_centeredLLR_sub_le`, `integrable_stoppedValue_centeredLLR`,
  `integral_stoppedValue_centeredLLR_eq_zero`, `integrable_stoppedValue_localLLR`,
  `integral_stoppedValue_localLLR_anom`, `integral_stoppedValue_localLLR_null`,
  `integrable_stoppedValue_globalLLR`, `integral_stoppedValue_globalLLR_eq`.
* **Change of measure & stopped test-martingale bounds**: `setLIntegral_exp_llrFun_null`,
  `integral_exp_llrFun_null`, `setLIntegral_exp_neg_llrFun_anom`, `integral_exp_neg_llrFun_anom`,
  `setLIntegral_exp_globalLLR_eq_measure`, `integrable_exp_globalLLR`,
  `setIntegral_exp_globalLLR_eq_measureReal`, `setIntegral_exp_neg_globalLLR_eq_measureReal`,
  `setLIntegral_stoppedValue_exp_globalLLR_eq_measure`,
  `setIntegral_stoppedValue_exp_globalLLR_eq_measureReal`, `setLIntegral_exp_globalLLR_succ`,
  `lintegral_exp_globalLLR_eq_one`, `setLIntegral_stoppedValue_exp_globalLLR_le_one`,
  `measureReal_stoppedValue_globalLLR_ge_le_exp_neg`, and specializations for `localLLR`,
  `-localLLR`, and `pairLLR`.

## Source correspondence

* `arxiv.tex`: Section 3.1 (lines 218–250), Appendix A (lines 1234–1248), and Appendix C (lines
  1637–1667).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_09989

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

attribute [local instance] AnomalyProblem.isProb_null AnomalyProblem.isProb_anom
/-! ### Pre-observation `σ`-algebra and step independence -/

section Independence

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [mΩ : MeasurableSpace Ω]

/-- Step decomposition of `ℱ_{n+1}^R` from `preObsSigma prob S R n` and masked observations. -/
theorem samplingSigma_succ_eq_preObsSigma_sup (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (n : ℕ) :
    samplingSigma prob S R (n + 1) = preObsSigma prob S R n ⊔
      ⨆ i, MeasurableSpace.comap
        (fun ω ↦ if i ∈ R (n + 1) ω then some (S.obs i (n + 1) ω) else none)
        (MeasurableSpace.map (Option.some : 𝕊 → Option 𝕊) inferInstance) := by rfl

omit mΩ in
private lemma comap_pi_eq_iSup {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (f : Ω → ∀ i, α i) : MeasurableSpace.comap f inferInstance =
      ⨆ i, MeasurableSpace.comap (fun ω ↦ f ω i) inferInstance := by
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp, Function.comp_def]

omit mΩ in
private lemma comap_prodMk_eq_sup {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : Ω → α) (g : Ω → β) : MeasurableSpace.comap (fun ω ↦ (f ω, g ω)) inferInstance =
      MeasurableSpace.comap f inferInstance ⊔ MeasurableSpace.comap g inferInstance := by
  change MeasurableSpace.comap (fun ω ↦ (f ω, g ω))
      (MeasurableSpace.comap Prod.fst inferInstance ⊔
        MeasurableSpace.comap Prod.snd inferInstance) = _
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]; rfl

omit mΩ in
private lemma generateFrom_inter_eq_sup {m₁ m₂ : MeasurableSpace Ω} :
    m₁ ⊔ m₂ = MeasurableSpace.generateFrom
      {s | ∃ s₁ s₂, MeasurableSet[m₁] s₁ ∧ MeasurableSet[m₂] s₂ ∧ s = s₁ ∩ s₂} := by
  refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
  · exact fun s hs ↦ MeasurableSpace.measurableSet_generateFrom
      ⟨s, Set.univ, hs, MeasurableSet.univ, (Set.inter_univ s).symm⟩
  · exact fun s hs ↦ MeasurableSpace.measurableSet_generateFrom
      ⟨Set.univ, s, MeasurableSet.univ, hs, (Set.univ_inter s).symm⟩
  · rintro _ ⟨s₁, s₂, hs₁, hs₂, rfl⟩
    exact ((le_sup_left : m₁ ≤ m₁ ⊔ m₂) _ hs₁).inter ((le_sup_right : m₂ ≤ m₁ ⊔ m₂) _ hs₂)

omit mΩ in
private lemma isPiSystem_inter (m₁ m₂ : MeasurableSpace Ω) :
    IsPiSystem {s | ∃ s₁ s₂, MeasurableSet[m₁] s₁ ∧ MeasurableSet[m₂] s₂ ∧ s = s₁ ∩ s₂} := by
  rintro _ ⟨s₁, s₂, hs₁, hs₂, rfl⟩ _ ⟨t₁, t₂, ht₁, ht₂, rfl⟩ _
  exact ⟨s₁ ∩ t₁, s₂ ∩ t₂, hs₁.inter ht₁, hs₂.inter ht₂, Set.inter_inter_inter_comm s₁ s₂ t₁ t₂⟩

private lemma indep_sup_left_of_indep_sup {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {m₁ m₂ m₃ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hm₃ : m₃ ≤ mΩ)
    (h₁₂₃ : Indep m₁ (m₂ ⊔ m₃) μ) (h₂₃ : Indep m₂ m₃ μ) : Indep (m₁ ⊔ m₂) m₃ μ := by
  refine @IndepSets.indep Ω (m₁ ⊔ m₂) m₃ mΩ μ _ _ {u | MeasurableSet[m₃] u} (sup_le hm₁ hm₂) hm₃
    (isPiSystem_inter m₁ m₂) (fun _ hs _ ht _ ↦ hs.inter ht) generateFrom_inter_eq_sup
    MeasurableSpace.generateFrom_measurableSet.symm ?_
  rw [IndepSets_iff]; rintro _ t ⟨s₁, s₂, hs₁, hs₂, rfl⟩ ht
  have h1 := (Indep_iff _ _ _).mp h₁₂₃ s₁ (s₂ ∩ t) hs₁
    (((le_sup_left : m₂ ≤ m₂ ⊔ m₃) _ hs₂).inter ((le_sup_right : m₃ ≤ m₂ ⊔ m₃) _ ht))
  have h2 := (Indep_iff _ _ _).mp h₂₃ s₂ t hs₂ ht
  have h3 := (Indep_iff _ _ _).mp h₁₂₃ s₁ s₂ hs₁ ((le_sup_left : m₂ ≤ m₂ ⊔ m₃) _ hs₂)
  rw [Set.inter_assoc, h1, h2, ← mul_assoc, ← h3]

section IndepTheorems
variable (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
  {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
  {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
include hR hA

/-- Under any admissible `P_A`, `Z(n + 1)` is independent of `ℱ_n^R`. -/
theorem indep_rand_samplingSigma (n : ℕ) :
    Indep (samplingSigma prob S R n)
      (MeasurableSpace.comap (fun ω k ↦ S.rand (n + 1) k ω) inferInstance) (S.meas A) := by
  have hstep := indep_step_samplingFiltration prob S hR hA n
  rw [samplingFiltration_apply, comap_prodMk_eq_sup] at hstep
  exact indep_of_indep_of_le_right hstep le_sup_left

/-- Under any admissible `P_A`, `X(n + 1)` is independent of `preObsSigma prob S R n`. -/
theorem indep_obs_preObsSigma (n : ℕ) :
    Indep (preObsSigma prob S R n)
      (MeasurableSpace.comap (fun ω i ↦ S.obs i (n + 1) ω) inferInstance) (S.meas A) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hstep := indep_step_samplingFiltration prob S hR hA n
  rw [samplingFiltration_apply, comap_prodMk_eq_sup] at hstep
  rw [preObsSigma_def, ← comap_pi_eq_iSup (fun ω k ↦ S.rand (n + 1) k ω)]
  exact indep_sup_left_of_indep_sup (samplingSigma_le prob S hR n)
    (measurable_pi_iff.mpr fun k ↦ S.measurable_rand (n + 1) k).comap_le
    (measurable_pi_iff.mpr fun i ↦ S.measurable_obs i (n + 1)).comap_le hstep
    ((IndepFun_iff_Indep _ _ _).mp (S.indepFun_rand_obs hA (n + 1)))

/-- Under any admissible `P_A`, each `X_i(n + 1)` is independent of `preObsSigma prob S R n`. -/
theorem indep_obs_coord_preObsSigma (i : Fin prob.M) (n : ℕ) :
    Indep (preObsSigma prob S R n)
      (MeasurableSpace.comap (S.obs i (n + 1)) inferInstance) (S.meas A) := by
  refine indep_of_indep_of_le_right (indep_obs_preObsSigma prob S hR hA n) ?_
  rw [comap_pi_eq_iSup]
  exact le_iSup (fun j ↦ MeasurableSpace.comap (S.obs j (n + 1)) inferInstance) i

/-- Under any admissible `P_A`, each `X_i(n + 1)` is independent of `ℱ_n^R`. -/
theorem indep_obs_coord_samplingSigma (i : Fin prob.M) (n : ℕ) :
    Indep (samplingSigma prob S R n)
      (MeasurableSpace.comap (S.obs i (n + 1)) inferInstance) (S.meas A) :=
  indep_of_indep_of_le_left (indep_obs_coord_preObsSigma prob S hR hA i n)
    (samplingSigma_le_preObsSigma prob S R n)

end IndepTheorems
end Independence

/-! ### Local, pairwise, global, and centered LLR processes -/

section LLRProcesses

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

/-- Expected single-step LLR drift under `A`: `I_i` if `i ∈ A` and `-J_i` if `i ∉ A`. -/
noncomputable def llrDrift (prob : AnomalyProblem 𝕊) (A : Finset (Fin prob.M)) (i : Fin prob.M) :
    ℝ := if i ∈ A then prob.anomKL i else -prob.nullKL i

/-- Definitional unfolding of `llrDrift`. -/
theorem llrDrift_def (prob : AnomalyProblem 𝕊) (A : Finset (Fin prob.M)) (i : Fin prob.M) :
    llrDrift prob A i = if i ∈ A then prob.anomKL i else -prob.nullKL i := by rfl

@[simp]
theorem llrDrift_of_mem (prob : AnomalyProblem 𝕊) {A : Finset (Fin prob.M)} {i : Fin prob.M}
    (hi : i ∈ A) : llrDrift prob A i = prob.anomKL i := by simp [llrDrift_def, hi]

@[simp]
theorem llrDrift_of_notMem (prob : AnomalyProblem 𝕊) {A : Finset (Fin prob.M)} {i : Fin prob.M}
    (hi : i ∉ A) : llrDrift prob A i = -prob.nullKL i := by simp [llrDrift_def, hi]

/-- Single-step observation LLR `g_i(X_i(m))` is integrable under every admissible `P_A`. -/
theorem integrable_llrFun_obs (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (i : Fin prob.M) (m : ℕ) :
    Integrable (fun ω ↦ prob.llrFun i (S.obs i m ω)) (S.meas A) := by
  have h : Integrable (prob.llrFun i) ((S.meas A).map (S.obs i m)) := by
    rw [S.law_obs A hA i m]; split_ifs
    · exact prob.integrable_llrFun_anom i
    · exact prob.integrable_llrFun_null i
  exact h.comp_measurable (S.measurable_obs i m)

/-- Expectation of `g_i(X_i(m))` under `P_A` equals `llrDrift prob A i`. -/
theorem integral_llrFun_obs (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (i : Fin prob.M) (m : ℕ) :
    ∫ ω, prob.llrFun i (S.obs i m ω) ∂(S.meas A) = llrDrift prob A i := by
  rw [← integral_map (S.measurable_obs i m).aemeasurable
    (prob.measurable_llrFun i).aestronglyMeasurable, S.law_obs A hA i m, llrDrift_def]
  split_ifs
  · exact prob.integral_llrFun_anom i
  · exact prob.integral_llrFun_null i

section ExplicitLLR
variable (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω) (R : ℕ → Ω → Finset (Fin prob.M))

/-- Local log-likelihood ratio `Λ_i^R(n) = ∑_{m=1}^n g_i(X_i(m)) 1_{i ∈ R(m)}` of source `i`. -/
noncomputable def localLLR (i : Fin prob.M) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, if i ∈ R m ω then prob.llrFun i (S.obs i m ω) else 0

/-- Definitional unfolding of `localLLR`. -/
theorem localLLR_def (i : Fin prob.M) (n : ℕ) (ω : Ω) : localLLR prob S R i n ω =
    ∑ m ∈ Finset.Icc 1 n, if i ∈ R m ω then prob.llrFun i (S.obs i m ω) else 0 := by rfl

@[simp]
theorem localLLR_zero (i : Fin prob.M) (ω : Ω) : localLLR prob S R i 0 ω = 0 := by
  simp [localLLR_def]

/-- One-step recursion for `localLLR`. -/
theorem localLLR_succ (i : Fin prob.M) (n : ℕ) (ω : Ω) :
    localLLR prob S R i (n + 1) ω = localLLR prob S R i n ω +
      if i ∈ R (n + 1) ω then prob.llrFun i (S.obs i (n + 1) ω) else 0 := by
  rw [localLLR_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), localLLR_def]

/-- `localLLR prob S R i n` is `ℱ_n^R`-measurable. -/
theorem measurable_localLLR (i : Fin prob.M) (n : ℕ) :
    Measurable[samplingSigma prob S R n] (localLLR prob S R i n) := by
  rw [show localLLR prob S R i n = fun ω ↦ ∑ m ∈ Finset.Icc 1 n,
      if i ∈ R m ω then prob.llrFun i (S.obs i m ω) else 0 from
    funext fun ω ↦ localLLR_def prob S R i n ω]
  refine Finset.measurable_sum _ fun m hm ↦ ?_
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hm).1
  exact measurable_samplingSigma_ite_obs prob S R (Finset.mem_Icc.mp hm).2 i
    (prob.measurable_llrFun i) 0

/-- Pairwise log-likelihood ratio `Λ_{ij}^R(n) = Λ_i^R(n) - Λ_j^R(n)`. -/
noncomputable def pairLLR (i j : Fin prob.M) (n : ℕ) (ω : Ω) : ℝ :=
  localLLR prob S R i n ω - localLLR prob S R j n ω

/-- Definitional unfolding of `pairLLR`. -/
theorem pairLLR_def (i j : Fin prob.M) (n : ℕ) (ω : Ω) :
    pairLLR prob S R i j n ω = localLLR prob S R i n ω - localLLR prob S R j n ω := by rfl

@[simp]
theorem pairLLR_zero (i j : Fin prob.M) (ω : Ω) : pairLLR prob S R i j 0 ω = 0 := by
  simp [pairLLR_def]

/-- One-step recursion for `pairLLR`. -/
theorem pairLLR_succ (i j : Fin prob.M) (n : ℕ) (ω : Ω) :
    pairLLR prob S R i j (n + 1) ω = pairLLR prob S R i j n ω +
      (if i ∈ R (n + 1) ω then prob.llrFun i (S.obs i (n + 1) ω) else 0) -
      (if j ∈ R (n + 1) ω then prob.llrFun j (S.obs j (n + 1) ω) else 0) := by
  simp only [pairLLR_def, localLLR_succ]; ring

@[simp]
theorem pairLLR_self (i : Fin prob.M) (n : ℕ) (ω : Ω) : pairLLR prob S R i i n ω = 0 := by
  simp [pairLLR_def]

/-- Antisymmetry of `pairLLR`. -/
theorem pairLLR_swap (i j : Fin prob.M) (n : ℕ) (ω : Ω) :
    pairLLR prob S R j i n ω = -pairLLR prob S R i j n ω := by simp [pairLLR_def]

/-- `pairLLR prob S R i j n` is `ℱ_n^R`-measurable. -/
theorem measurable_pairLLR (i j : Fin prob.M) (n : ℕ) :
    Measurable[samplingSigma prob S R n] (pairLLR prob S R i j n) :=
  (measurable_localLLR prob S R i n).sub (measurable_localLLR prob S R j n)

/-- Global LLR `Λ_{A, C}^R(n) = ∑_{i ∈ A \ C} Λ_i^R(n) - ∑_{j ∈ C \ A} Λ_j^R(n)`. -/
noncomputable def globalLLR (A C : Finset (Fin prob.M)) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ A \ C, localLLR prob S R i n ω - ∑ j ∈ C \ A, localLLR prob S R j n ω

/-- Definitional unfolding of `globalLLR`. -/
theorem globalLLR_def (A C : Finset (Fin prob.M)) (n : ℕ) (ω : Ω) : globalLLR prob S R A C n ω =
    ∑ i ∈ A \ C, localLLR prob S R i n ω - ∑ j ∈ C \ A, localLLR prob S R j n ω := by rfl

@[simp]
theorem globalLLR_zero (A C : Finset (Fin prob.M)) (ω : Ω) :
    globalLLR prob S R A C 0 ω = 0 := by simp [globalLLR_def]

/-- One-step recursion for `globalLLR`. -/
theorem globalLLR_succ (A C : Finset (Fin prob.M)) (n : ℕ) (ω : Ω) :
    globalLLR prob S R A C (n + 1) ω = globalLLR prob S R A C n ω +
      (∑ i ∈ A \ C, if i ∈ R (n + 1) ω then prob.llrFun i (S.obs i (n + 1) ω) else 0) -
      (∑ j ∈ C \ A, if j ∈ R (n + 1) ω then prob.llrFun j (S.obs j (n + 1) ω) else 0) := by
  simp only [globalLLR_def, localLLR_succ, Finset.sum_add_distrib]; ring

@[simp]
theorem globalLLR_self (A : Finset (Fin prob.M)) (n : ℕ) (ω : Ω) :
    globalLLR prob S R A A n ω = 0 := by simp [globalLLR_def]

/-- Antisymmetry of `globalLLR` in `(A, C)`. -/
theorem globalLLR_swap (A C : Finset (Fin prob.M)) (n : ℕ) (ω : Ω) :
    globalLLR prob S R C A n ω = -globalLLR prob S R A C n ω := by simp [globalLLR_def]

/-- `Λ_{{i}, ∅}^R(n) = Λ_i^R(n)`. -/
theorem globalLLR_singleton_empty (i : Fin prob.M) (n : ℕ) (ω : Ω) :
    globalLLR prob S R {i} ∅ n ω = localLLR prob S R i n ω := by simp [globalLLR_def]

/-- `Λ_{{i}, {j}}^R(n) = Λ_{ij}^R(n)`. -/
theorem globalLLR_singleton_singleton (i j : Fin prob.M) (n : ℕ) (ω : Ω) :
    globalLLR prob S R {i} {j} n ω = pairLLR prob S R i j n ω := by
  by_cases h : i = j
  · subst h; simp
  · have h1 : ({i} : Finset (Fin prob.M)) \ {j} = {i} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hx ▸ h⟩⟩
    have h2 : ({j} : Finset (Fin prob.M)) \ {i} = {j} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hx ▸ Ne.symm h⟩⟩
    simp [globalLLR_def, pairLLR_def, h1, h2]

/-- For `j ∉ A`, `Λ_{A, A ∪ {j}}^R(n) = -Λ_j^R(n)`. -/
theorem globalLLR_insert_self {A : Finset (Fin prob.M)} {j : Fin prob.M} (hj : j ∉ A)
    (n : ℕ) (ω : Ω) : globalLLR prob S R A (insert j A) n ω = -localLLR prob S R j n ω := by
  have h1 : A \ insert j A = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_insert j A)
  have h2 : insert j A \ A = {j} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hnx⟩ ↦ hx.resolve_right hnx, fun hx ↦ ⟨Or.inl hx, hx ▸ hj⟩⟩
  simp [globalLLR_def, h1, h2]

/-- For `i ∈ A`, `Λ_{A, A \ {i}}^R(n) = Λ_i^R(n)`. -/
theorem globalLLR_erase_self {A : Finset (Fin prob.M)} {i : Fin prob.M} (hi : i ∈ A)
    (n : ℕ) (ω : Ω) : globalLLR prob S R A (A.erase i) n ω = localLLR prob S R i n ω := by
  have h1 : A \ A.erase i = {i} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, not_and]
    exact ⟨fun ⟨hx, hne⟩ ↦ by_contra fun h ↦ hne h hx, fun hx ↦ ⟨hx ▸ hi, fun h _ ↦ h hx⟩⟩
  have h2 : A.erase i \ A = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (Finset.erase_subset i A)
  simp [globalLLR_def, h1, h2]

/-- For `i ∈ A` and `j ∉ A`, `Λ_{A, (A \ {i}) ∪ {j}}^R(n) = Λ_i^R(n) - Λ_j^R(n)`. -/
theorem globalLLR_swap_single {A : Finset (Fin prob.M)} {i j : Fin prob.M}
    (hi : i ∈ A) (hj : j ∉ A) (n : ℕ) (ω : Ω) :
    globalLLR prob S R A (insert j (A.erase i)) n ω =
      localLLR prob S R i n ω - localLLR prob S R j n ω := by
  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
  have h1 : A \ insert j (A.erase i) = {i} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    refine ⟨fun ⟨hx, hnx⟩ ↦ by_contra fun hxi ↦ hnx (Or.inr ⟨hxi, hx⟩), fun hxi ↦ ?_⟩
    subst hxi; exact ⟨hi, by simp [hij]⟩
  have h2 : insert j (A.erase i) \ A = {j} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    refine ⟨fun ⟨hx, hnx⟩ ↦ hx.elim id fun h ↦ absurd h.2 hnx, fun hxj ↦ ?_⟩
    subst hxj; exact ⟨Or.inl rfl, hj⟩
  simp [globalLLR_def, h1, h2]

/-- `globalLLR prob S R A C n` is `ℱ_n^R`-measurable. -/
theorem measurable_globalLLR (A C : Finset (Fin prob.M)) (n : ℕ) :
    Measurable[samplingSigma prob S R n] (globalLLR prob S R A C n) := by
  rw [show globalLLR prob S R A C n = fun ω ↦
      ∑ i ∈ A \ C, localLLR prob S R i n ω - ∑ j ∈ C \ A, localLLR prob S R j n ω from
    funext fun ω ↦ globalLLR_def prob S R A C n ω]
  exact (Finset.measurable_sum _ fun i _ ↦ measurable_localLLR prob S R i n).sub
    (Finset.measurable_sum _ fun j _ ↦ measurable_localLLR prob S R j n)

/-- Centered local LLR `Λ̃_i^R(n) = Λ_i^R(n) - E_A[g_i(X_i(1))] * N_i^R(n)`. -/
noncomputable def centeredLLR (A : Finset (Fin prob.M)) (i : Fin prob.M) (n : ℕ) (ω : Ω) : ℝ :=
  localLLR prob S R i n ω - llrDrift prob A i * (sampleCount R i n ω : ℝ)

/-- Definitional unfolding of `centeredLLR`. -/
theorem centeredLLR_def (A : Finset (Fin prob.M)) (i : Fin prob.M) (n : ℕ) (ω : Ω) :
    centeredLLR prob S R A i n ω =
      localLLR prob S R i n ω - llrDrift prob A i * (sampleCount R i n ω : ℝ) := by rfl

@[simp]
theorem centeredLLR_zero (A : Finset (Fin prob.M)) (i : Fin prob.M) (ω : Ω) :
    centeredLLR prob S R A i 0 ω = 0 := by simp [centeredLLR_def]

/-- One-step recursion for `centeredLLR`. -/
theorem centeredLLR_succ (A : Finset (Fin prob.M)) (i : Fin prob.M) (n : ℕ) (ω : Ω) :
    centeredLLR prob S R A i (n + 1) ω = centeredLLR prob S R A i n ω +
      if i ∈ R (n + 1) ω then prob.llrFun i (S.obs i (n + 1) ω) - llrDrift prob A i else 0 := by
  simp only [centeredLLR_def, localLLR_succ, sampleCount_succ, Nat.cast_add]
  split_ifs <;> simp; ring

/-- Decomposition `\label{decompose}` for an anomalous source `i ∈ A`. -/
theorem centeredLLR_eq_anom {A : Finset (Fin prob.M)} {i : Fin prob.M} (hi : i ∈ A)
    (n : ℕ) (ω : Ω) : centeredLLR prob S R A i n ω =
      localLLR prob S R i n ω - prob.anomKL i * (sampleCount R i n ω : ℝ) := by
  simp [centeredLLR_def, hi]

/-- Decomposition `\label{decompose}` for a null source `i ∉ A`. -/
theorem centeredLLR_eq_null {A : Finset (Fin prob.M)} {i : Fin prob.M} (hi : i ∉ A)
    (n : ℕ) (ω : Ω) : centeredLLR prob S R A i n ω =
      localLLR prob S R i n ω + prob.nullKL i * (sampleCount R i n ω : ℝ) := by
  simp [centeredLLR_def, hi, sub_neg_eq_add]

end ExplicitLLR

section AdaptedIntegrableLLR
variable (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
  {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
include hR

/-- `localLLR prob S R i` is strongly adapted to `samplingFiltration prob S R hR`. -/
theorem stronglyAdapted_localLLR (i : Fin prob.M) :
    StronglyAdapted (samplingFiltration prob S R hR) (localLLR prob S R i) :=
  fun n ↦ (measurable_localLLR prob S R i n).stronglyMeasurable

/-- `localLLR prob S R i n` is integrable under every admissible `P_A`. -/
theorem integrable_localLLR {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    (i : Fin prob.M) (n : ℕ) : Integrable (localLLR prob S R i n) (S.meas A) := by
  rw [show localLLR prob S R i n = fun ω ↦ ∑ m ∈ Finset.Icc 1 n,
      if i ∈ R m ω then prob.llrFun i (S.obs i m ω) else 0 from
    funext fun ω ↦ localLLR_def prob S R i n ω]
  refine integrable_finsetSum _ fun m hm ↦ ?_
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hm).1
  rw [show (fun ω ↦ if i ∈ R (m' + 1) ω then prob.llrFun i (S.obs i (m' + 1) ω) else 0) =
      {ω | i ∈ R (m' + 1) ω}.indicator (fun ω ↦ prob.llrFun i (S.obs i (m' + 1) ω)) by
    ext ω; simp [Set.indicator_apply]]
  exact (integrable_llrFun_obs prob S hA i (m' + 1)).indicator
    (preObsSigma_le prob S hR m' _ (hR.measurableSet_mem m' i))

/-- `pairLLR prob S R i j` is strongly adapted to `samplingFiltration prob S R hR`. -/
theorem stronglyAdapted_pairLLR (i j : Fin prob.M) :
    StronglyAdapted (samplingFiltration prob S R hR) (pairLLR prob S R i j) :=
  fun n ↦ (measurable_pairLLR prob S R i j n).stronglyMeasurable

/-- `pairLLR prob S R i j n` is integrable under every admissible `P_A`. -/
theorem integrable_pairLLR {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    (i j : Fin prob.M) (n : ℕ) : Integrable (pairLLR prob S R i j n) (S.meas A) :=
  (integrable_localLLR prob S hR hA i n).sub (integrable_localLLR prob S hR hA j n)

/-- `globalLLR prob S R A C` is strongly adapted to `samplingFiltration prob S R hR`. -/
theorem stronglyAdapted_globalLLR (A C : Finset (Fin prob.M)) :
    StronglyAdapted (samplingFiltration prob S R hR) (globalLLR prob S R A C) :=
  fun n ↦ (measurable_globalLLR prob S R A C n).stronglyMeasurable

/-- `globalLLR prob S R A C n` is integrable under every admissible `P_D`. -/
theorem integrable_globalLLR {D : Finset (Fin prob.M)} (hD : D ∈ prob.admissibleSets)
    (A C : Finset (Fin prob.M)) (n : ℕ) : Integrable (globalLLR prob S R A C n) (S.meas D) := by
  rw [show globalLLR prob S R A C n = fun ω ↦
      ∑ i ∈ A \ C, localLLR prob S R i n ω - ∑ j ∈ C \ A, localLLR prob S R j n ω from
    funext fun ω ↦ globalLLR_def prob S R A C n ω]
  exact (integrable_finsetSum _ fun i _ ↦ integrable_localLLR prob S hR hD i n).sub
    (integrable_finsetSum _ fun j _ ↦ integrable_localLLR prob S hR hD j n)

/-- For a valid sampling rule `R`, `sampleCount R i n` is `ℱ_n^R`-measurable. -/
theorem measurable_sampleCount (i : Fin prob.M) (n : ℕ) :
    Measurable[samplingSigma prob S R n] (sampleCount R i n) := by
  rw [show sampleCount R i n = fun ω ↦ ∑ m ∈ Finset.Icc 1 n, if i ∈ R m ω then 1 else 0 from
    funext fun ω ↦ sampleCount_def R i n ω]
  refine Finset.measurable_sum _ fun m hm ↦ ?_
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hm).1
  exact measurable_const.ite (samplingSigma_mono prob S R (Finset.mem_Icc.mp hm).2 _
    (preObsSigma_le_samplingSigma_succ prob S R m' _ (hR.measurableSet_mem m' i))) measurable_const

/-- `centeredLLR prob S R A i n` is `ℱ_n^R`-measurable. -/
theorem measurable_centeredLLR (A : Finset (Fin prob.M)) (i : Fin prob.M) (n : ℕ) :
    Measurable[samplingSigma prob S R n] (centeredLLR prob S R A i n) := by
  rw [show centeredLLR prob S R A i n = fun ω ↦
      localLLR prob S R i n ω - llrDrift prob A i * (sampleCount R i n ω : ℝ) from
    funext fun ω ↦ centeredLLR_def prob S R A i n ω]
  exact (measurable_localLLR prob S R i n).sub
    (measurable_const.mul ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_sampleCount prob S hR i n)))

/-- `centeredLLR prob S R A i` is strongly adapted to `samplingFiltration prob S R hR`. -/
theorem stronglyAdapted_centeredLLR (A : Finset (Fin prob.M)) (i : Fin prob.M) :
    StronglyAdapted (samplingFiltration prob S R hR) (centeredLLR prob S R A i) :=
  fun n ↦ (measurable_centeredLLR prob S hR A i n).stronglyMeasurable

/-- `centeredLLR prob S R A i n` is integrable under `P_A`. -/
theorem integrable_centeredLLR {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    (i : Fin prob.M) (n : ℕ) : Integrable (centeredLLR prob S R A i n) (S.meas A) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  rw [show centeredLLR prob S R A i n = fun ω ↦
      localLLR prob S R i n ω - llrDrift prob A i * (sampleCount R i n ω : ℝ) from
    funext fun ω ↦ centeredLLR_def prob S R A i n ω]
  have hcnt : Integrable (fun ω ↦ (sampleCount R i n ω : ℝ)) (S.meas A) :=
    Integrable.of_bound (((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      ((measurable_sampleCount prob S hR i n).mono (samplingSigma_le prob S hR n)
        le_rfl)).aestronglyMeasurable) (n : ℝ) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (sampleCount_le R i n ω))
  exact (integrable_localLLR prob S hR hA i n).sub (hcnt.const_mul _)

end AdaptedIntegrableLLR
end LLRProcesses

/-! ### Martingale property and optional sampling theorem -/

section MartingaleAndOST

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private lemma stoppedSampleCount_le_toENNReal {M : ℕ} (R : ℕ → Ω → Finset (Fin M))
    (i : Fin M) (T : Ω → WithTop ℕ) (ω : Ω) :
    stoppedSampleCount R i T ω ≤ ENat.toENNReal (T ω) := by
  by_cases h : T ω = ⊤
  · rw [(congrArg ENat.toENNReal h).trans ENat.toENNReal_top]; exact le_top
  · rw [stoppedSampleCount_of_ne_top R i h]
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp h
    rw [show (T ω).untopA = k by rw [← hk]; rfl,
      (congrArg ENat.toENNReal hk.symm).trans (ENat.toENNReal_coe k)]
    exact Nat.cast_le.mpr (sampleCount_le R i k ω)

private lemma centeredLLR_eq_partialSumProcess (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (A : Finset (Fin prob.M)) (i : Fin prob.M) :
    centeredLLR prob S R A i = partialSumProcess (fun k ω ↦
      if i ∈ R (k + 1) ω then prob.llrFun i (S.obs i (k + 1) ω) - llrDrift prob A i else 0) := by
  ext n ω; induction n with
  | zero => simp
  | succ n ih => rw [centeredLLR_succ, partialSumProcess_succ, ih]

variable (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
  {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
include hR

private lemma centeredLLR_inc_props {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    (i : Fin prob.M) :
    let Δ : ℕ → Ω → ℝ := fun k ω ↦
      if i ∈ R (k + 1) ω then prob.llrFun i (S.obs i (k + 1) ω) - llrDrift prob A i else 0
    let C : ℝ := ∫ x, |prob.llrFun i x - llrDrift prob A i| ∂
      (if i ∈ A then prob.anomMeasure i else prob.nullMeasure i)
    (∀ k, StronglyMeasurable[samplingFiltration prob S R hR (k + 1)] (Δ k)) ∧
      (∀ k, Integrable (Δ k) (S.meas A)) ∧
      (∀ k, (S.meas A)[Δ k | samplingFiltration prob S R hR k] =ᵐ[S.meas A] fun _ ↦ 0) ∧
      0 ≤ C ∧
      (∀ k, (S.meas A)[fun ω ↦ |Δ k ω| | samplingFiltration prob S R hR k] ≤ᵐ[S.meas A]
        fun _ ↦ C) := by
  intro Δ C
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hcond : ∀ (k : ℕ) (f : 𝕊 → ℝ), Measurable f →
      Integrable (fun ω ↦ f (S.obs i (k + 1) ω)) (S.meas A) →
      (S.meas A)[{ω | i ∈ R (k + 1) ω}.indicator (fun ω ↦ f (S.obs i (k + 1) ω)) |
          preObsSigma prob S R k] =ᵐ[S.meas A]
        {ω | i ∈ R (k + 1) ω}.indicator fun _ ↦
          ∫ x, f x ∂(if i ∈ A then prob.anomMeasure i else prob.nullMeasure i) := by
    intro k f hf hint
    have h1 := condExp_indicator hint (hR.measurableSet_mem k i)
    have h2 := condExp_indep_eq (S.measurable_obs i (k + 1)).comap_le (preObsSigma_le prob S hR k)
      (hf.stronglyMeasurable.comp_measurable (comap_measurable (S.obs i (k + 1))))
      (indep_obs_coord_preObsSigma prob S hR hA i k).symm
    have hint_eq : ∫ ω, f (S.obs i (k + 1) ω) ∂(S.meas A) =
        ∫ x, f x ∂(if i ∈ A then prob.anomMeasure i else prob.nullMeasure i) := by
      rw [← S.law_obs A hA i (k + 1),
        integral_map (S.measurable_obs i (k + 1)).aemeasurable hf.aestronglyMeasurable]
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [hω1]
    by_cases hmem : ω ∈ {ω' | i ∈ R (k + 1) ω'}
    · simp only [Set.indicator_of_mem hmem]
      exact hω2.trans hint_eq
    · simp [hmem]
  have hg_m : Measurable (fun x : 𝕊 ↦ prob.llrFun i x - llrDrift prob A i) :=
    (prob.measurable_llrFun i).sub measurable_const
  have hg_int : ∀ k, Integrable (fun ω ↦ prob.llrFun i (S.obs i (k + 1) ω) - llrDrift prob A i)
      (S.meas A) := fun k ↦ (integrable_llrFun_obs prob S hA i (k + 1)).sub (integrable_const _)
  have hΔ_eq : ∀ k, Δ k = {ω | i ∈ R (k + 1) ω}.indicator
      (fun ω ↦ prob.llrFun i (S.obs i (k + 1) ω) - llrDrift prob A i) :=
    fun k ↦ by ext ω; simp [Δ, Set.indicator_apply]
  have hmean0 : ∫ x, (prob.llrFun i x - llrDrift prob A i) ∂
      (if i ∈ A then prob.anomMeasure i else prob.nullMeasure i) = 0 := by
    rw [← S.law_obs A hA i 1, integral_map (S.measurable_obs i 1).aemeasurable
      hg_m.aestronglyMeasurable, integral_sub (integrable_llrFun_obs prob S hA i 1)
      (integrable_const _), integral_llrFun_obs prob S hA i 1, integral_const, probReal_univ,
      one_smul, sub_self]
  have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ abs_nonneg _
  refine ⟨fun k ↦ (measurable_samplingSigma_ite_obs prob S R le_rfl i hg_m 0).stronglyMeasurable,
    fun k ↦ hΔ_eq k ▸ (hg_int k).indicator
      (preObsSigma_le prob S hR k _ (hR.measurableSet_mem k i)),
    fun k ↦ by
      rw [hΔ_eq k, samplingFiltration_apply]
      have htower := (condExp_condExp_of_le (m₁ := samplingSigma prob S R k)
        (m₂ := preObsSigma prob S R k) (samplingSigma_le_preObsSigma prob S R k)
        (preObsSigma_le prob S hR k) (μ := S.meas A)
        (f := {ω | i ∈ R (k + 1) ω}.indicator
          (fun ω ↦ prob.llrFun i (S.obs i (k + 1) ω) - llrDrift prob A i))).symm
      have hzero : (S.meas A)[{ω | i ∈ R (k + 1) ω}.indicator
          (fun ω ↦ prob.llrFun i (S.obs i (k + 1) ω) - llrDrift prob A i) |
          preObsSigma prob S R k] =ᵐ[S.meas A] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hcond k _ hg_m (hg_int k)] with ω hω
        simp [hω, hmean0]
      exact htower.trans ((condExp_congr_ae hzero).trans (by simp)),
    hC_nn, fun k ↦ ?_⟩
  rw [samplingFiltration_apply, show (fun ω ↦ |Δ k ω|) = {ω | i ∈ R (k + 1) ω}.indicator
      (fun ω ↦ |prob.llrFun i (S.obs i (k + 1) ω) - llrDrift prob A i|) by
    ext ω; by_cases hmem : i ∈ R (k + 1) ω <;> simp [Δ, hmem]]
  have htower := (condExp_condExp_of_le (m₁ := samplingSigma prob S R k)
    (m₂ := preObsSigma prob S R k) (samplingSigma_le_preObsSigma prob S R k)
    (preObsSigma_le prob S hR k) (μ := S.meas A)
    (f := {ω | i ∈ R (k + 1) ω}.indicator
      (fun ω ↦ |prob.llrFun i (S.obs i (k + 1) ω) - llrDrift prob A i|))).symm
  have hle : (S.meas A)[{ω | i ∈ R (k + 1) ω}.indicator
      (fun ω ↦ |prob.llrFun i (S.obs i (k + 1) ω) - llrDrift prob A i|) |
      preObsSigma prob S R k] ≤ᵐ[S.meas A] fun _ ↦ C := by
    filter_upwards [hcond k (fun x ↦ |prob.llrFun i x - llrDrift prob A i|)
      (continuous_abs.measurable.comp hg_m) (hg_int k).abs] with ω hω
    rw [hω]; by_cases hmem : ω ∈ {ω' | i ∈ R (k + 1) ω'} <;> simp [hmem, hC_nn, C]
  exact htower.le.trans ((condExp_mono integrable_condExp (integrable_const C) hle).trans_eq
    (Filter.EventuallyEq.of_eq (condExp_const (samplingSigma_le prob S hR k) C)))

/-- For every admissible `A` and source `i`, `centeredLLR` is a zero-mean `{ℱ_n^R}`-martingale
under `P_A`. -/
theorem martingale_centeredLLR {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    (i : Fin prob.M) :
    Martingale (centeredLLR prob S R A i) (samplingFiltration prob S R hR) (S.meas A) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  obtain ⟨hmeas, hint, hmean, _, _⟩ := centeredLLR_inc_props prob S hR hA i
  have hm := martingale_partialSumProcess_sub_mul (μ := 0) hmeas hint hmean
  rwa [show (fun n ω ↦ partialSumProcess (fun k ω' ↦ if i ∈ R (k + 1) ω' then
      prob.llrFun i (S.obs i (k + 1) ω') - llrDrift prob A i else 0) n ω - (n : ℝ) * 0) =
      centeredLLR prob S R A i by ext n ω; simp [centeredLLR_eq_partialSumProcess prob S R A i]]
    at hm

/-- Uniform conditional `L¹` bound on the increments of `centeredLLR` (`\label{OST}` condition). -/
theorem condExp_abs_centeredLLR_sub_le {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    (i : Fin prob.M) (n : ℕ) :
    (S.meas A)[fun ω ↦ |centeredLLR prob S R A i (n + 1) ω - centeredLLR prob S R A i n ω| |
        samplingSigma prob S R n] ≤ᵐ[S.meas A]
      fun _ ↦ ∫ x, |prob.llrFun i x - llrDrift prob A i| ∂
        (if i ∈ A then prob.anomMeasure i else prob.nullMeasure i) := by
  obtain ⟨_, _, _, _, hbdd⟩ := centeredLLR_inc_props prob S hR hA i
  rw [show (fun ω ↦ |centeredLLR prob S R A i (n + 1) ω - centeredLLR prob S R A i n ω|) =
    fun ω ↦ |if i ∈ R (n + 1) ω then
      prob.llrFun i (S.obs i (n + 1) ω) - llrDrift prob A i else 0| by
    ext ω; rw [centeredLLR_succ, add_sub_cancel_left]]
  exact hbdd n

/-- When `E_A[T] < ∞`, the stopped centered LLR `Λ̃_i^R(T)` is integrable under `P_A`. -/
theorem integrable_stoppedValue_centeredLLR {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    (i : Fin prob.M) {T : Ω → WithTop ℕ} (hT : IsStoppingTime (samplingFiltration prob S R hR) T)
    (hT_int : ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) ≠ ⊤) :
    Integrable (stoppedValue (centeredLLR prob S R A i) T) (S.meas A) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  obtain ⟨hmeas, hint, _, hC_nn, hbdd⟩ := centeredLLR_inc_props prob S hR hA i
  rw [centeredLLR_eq_partialSumProcess prob S R A i]
  exact integrable_stoppedValue_partialSumProcess hmeas hint ⟨_, hC_nn, hbdd⟩ hT hT_int

/-- **Optional Sampling Theorem**: when `E_A[T] < ∞`, `E_A[Λ̃_i^R(T)] = 0`. -/
theorem integral_stoppedValue_centeredLLR_eq_zero {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (i : Fin prob.M) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime (samplingFiltration prob S R hR) T)
    (hT_int : ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) ≠ ⊤) :
    ∫ ω, stoppedValue (centeredLLR prob S R A i) T ω ∂(S.meas A) = 0 := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  obtain ⟨hmeas, hint, hmean, hC_nn, hbdd⟩ := centeredLLR_inc_props prob S hR hA i
  rw [centeredLLR_eq_partialSumProcess prob S R A i,
    integral_stoppedValue_partialSumProcess hmeas hint hmean ⟨_, hC_nn, hbdd⟩ hT hT_int, zero_mul]

private lemma measurable_stoppedSampleCount (i : Fin prob.M) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime (samplingFiltration prob S R hR) T) :
    Measurable (stoppedSampleCount R i T) := by
  rw [show stoppedSampleCount R i T = fun ω ↦ ∑' n : ℕ,
      {ω' | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω' ∧ i ∈ R (n + 1) ω'}.indicator (1 : Ω → ℝ≥0∞) ω by
    ext ω; rw [stoppedSampleCount_def, tsum_eq_zero_add' CompleteLattice.summable]
    have h0 : ¬ (1 ≤ (0 : ℕ) ∧ ((0 : ℕ) : WithTop ℕ) ≤ T ω ∧ i ∈ R 0 ω) := by simp
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, zero_add]; congr 1 with n
    by_cases h : ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω ∧ i ∈ R (n + 1) ω
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨Nat.le_add_left 1 n, h⟩ hn,
        Set.indicator_of_mem h, Pi.one_apply]
    · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy.2 h, Set.indicator_of_notMem h]]
  refine Measurable.tsum fun n ↦ measurable_one.indicator ?_
  have hle : {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω} = {ω | T ω ≤ (n : WithTop ℕ)}ᶜ := by
    ext ω; by_cases h : T ω = ⊤
    · simp [h]
    · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp h
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, ← hk]
      exact WithTop.coe_le_coe.trans (Nat.succ_le_iff.trans WithTop.coe_lt_coe.symm)
  exact (hle ▸ ((samplingFiltration prob S R hR).le n _ (hT n)).compl).inter
    (preObsSigma_le prob S hR n _ (hR.measurableSet_mem n i))

private lemma stoppedValue_localLLR_props {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    (i : Fin prob.M) {T : Ω → WithTop ℕ} (hT : IsStoppingTime (samplingFiltration prob S R hR) T)
    (hT_int : ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) ≠ ⊤) :
    Integrable (stoppedValue (localLLR prob S R i) T) (S.meas A) ∧
      ∫ ω, stoppedValue (localLLR prob S R i) T ω ∂(S.meas A) =
        llrDrift prob A i * (∫⁻ ω, stoppedSampleCount R i T ω ∂(S.meas A)).toReal := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hcnt_m := measurable_stoppedSampleCount prob S hR i hT
  have hcnt_ne : ∫⁻ ω, stoppedSampleCount R i T ω ∂(S.meas A) ≠ ⊤ :=
    ne_top_of_le_ne_top hT_int (lintegral_mono (stoppedSampleCount_le_toENNReal R i T))
  have hcnt_int := integrable_toReal_of_lintegral_ne_top hcnt_m.aemeasurable hcnt_ne
  have hae : stoppedValue (localLLR prob S R i) T =ᵐ[S.meas A] fun ω ↦
      stoppedValue (centeredLLR prob S R A i) T ω +
        llrDrift prob A i * (stoppedSampleCount R i T ω).toReal := by
    filter_upwards [hT.ae_ne_top_of_lintegral_toENNReal_ne_top hT_int] with ω hfin
    change localLLR prob S R i (T ω).untopA ω =
      centeredLLR prob S R A i (T ω).untopA ω +
        llrDrift prob A i * (stoppedSampleCount R i T ω).toReal
    rw [stoppedSampleCount_of_ne_top R i hfin, ENNReal.toReal_natCast, centeredLLR_def]; ring
  refine ⟨((integrable_stoppedValue_centeredLLR prob S hR hA i hT hT_int).add
    (hcnt_int.const_mul _)).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae,
    integral_add (integrable_stoppedValue_centeredLLR prob S hR hA i hT hT_int)
      (hcnt_int.const_mul _),
    integral_stoppedValue_centeredLLR_eq_zero prob S hR hA i hT hT_int, zero_add,
    integral_const_mul, integral_toReal hcnt_m.aemeasurable (ae_lt_top hcnt_m hcnt_ne)]

/-- When `E_A[T] < ∞`, the stopped local LLR `Λ_i^R(T)` is integrable under `P_A`. -/
theorem integrable_stoppedValue_localLLR {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    (i : Fin prob.M) {T : Ω → WithTop ℕ} (hT : IsStoppingTime (samplingFiltration prob S R hR) T)
    (hT_int : ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) ≠ ⊤) :
    Integrable (stoppedValue (localLLR prob S R i) T) (S.meas A) :=
  (stoppedValue_localLLR_props prob S hR hA i hT hT_int).1

/-- For `i ∈ A` and `E_A[T] < ∞`, `E_A[Λ_i^R(T)] = I_i * E_A[N_i^R(T)]`. -/
theorem integral_stoppedValue_localLLR_anom {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    {i : Fin prob.M} (hi : i ∈ A) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime (samplingFiltration prob S R hR) T)
    (hT_int : ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) ≠ ⊤) :
    ∫ ω, stoppedValue (localLLR prob S R i) T ω ∂(S.meas A) =
      prob.anomKL i * (∫⁻ ω, stoppedSampleCount R i T ω ∂(S.meas A)).toReal := by
  simpa [hi] using (stoppedValue_localLLR_props prob S hR hA i hT hT_int).2

/-- For `i ∉ A` and `E_A[T] < ∞`, `E_A[Λ_i^R(T)] = -J_i * E_A[N_i^R(T)]`. -/
theorem integral_stoppedValue_localLLR_null {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    {i : Fin prob.M} (hi : i ∉ A) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime (samplingFiltration prob S R hR) T)
    (hT_int : ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) ≠ ⊤) :
    ∫ ω, stoppedValue (localLLR prob S R i) T ω ∂(S.meas A) =
      -prob.nullKL i * (∫⁻ ω, stoppedSampleCount R i T ω ∂(S.meas A)).toReal := by
  simpa [hi] using (stoppedValue_localLLR_props prob S hR hA i hT hT_int).2

/-- When `E_A[T] < ∞`, the stopped global LLR `Λ_{A, C}^R(T)` is integrable under `P_A`. -/
theorem integrable_stoppedValue_globalLLR {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    (C : Finset (Fin prob.M)) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime (samplingFiltration prob S R hR) T)
    (hT_int : ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) ≠ ⊤) :
    Integrable (stoppedValue (globalLLR prob S R A C) T) (S.meas A) := by
  rw [show stoppedValue (globalLLR prob S R A C) T = fun ω ↦
      ∑ i ∈ A \ C, stoppedValue (localLLR prob S R i) T ω -
        ∑ j ∈ C \ A, stoppedValue (localLLR prob S R j) T ω from
    funext fun ω ↦ globalLLR_def prob S R A C (T ω).untopA ω]
  exact (integrable_finsetSum _ fun i _ ↦
      integrable_stoppedValue_localLLR prob S hR hA i hT hT_int).sub
    (integrable_finsetSum _ fun j _ ↦ integrable_stoppedValue_localLLR prob S hR hA j hT hT_int)

/-- Wald-type identity for the stopped global LLR when `E_A[T] < ∞`:
`E_A[Λ_{A, C}^R(T)] = ∑_{i ∈ A \ C} I_i E_A[N_i^R(T)] + ∑_{j ∈ C \ A} J_j E_A[N_j^R(T)]`. -/
theorem integral_stoppedValue_globalLLR_eq {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    (C : Finset (Fin prob.M)) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime (samplingFiltration prob S R hR) T)
    (hT_int : ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) ≠ ⊤) :
    ∫ ω, stoppedValue (globalLLR prob S R A C) T ω ∂(S.meas A) =
      (∑ i ∈ A \ C, prob.anomKL i * (∫⁻ ω, stoppedSampleCount R i T ω ∂(S.meas A)).toReal) +
      (∑ j ∈ C \ A, prob.nullKL j * (∫⁻ ω, stoppedSampleCount R j T ω ∂(S.meas A)).toReal) := by
  have hloc := fun k ↦ integrable_stoppedValue_localLLR prob S hR hA k hT hT_int
  rw [show stoppedValue (globalLLR prob S R A C) T = fun ω ↦
      ∑ i ∈ A \ C, stoppedValue (localLLR prob S R i) T ω -
        ∑ j ∈ C \ A, stoppedValue (localLLR prob S R j) T ω from
    funext fun ω ↦ globalLLR_def prob S R A C (T ω).untopA ω,
    integral_sub (integrable_finsetSum _ fun i _ ↦ hloc i)
      (integrable_finsetSum _ fun j _ ↦ hloc j),
    integral_finsetSum _ fun i _ ↦ hloc i, integral_finsetSum _ fun j _ ↦ hloc j,
    Finset.sum_congr rfl fun i hi ↦
      integral_stoppedValue_localLLR_anom prob S hR hA (Finset.mem_sdiff.mp hi).1 hT hT_int,
    show ∑ j ∈ C \ A, ∫ ω, stoppedValue (localLLR prob S R j) T ω ∂(S.meas A) =
      -(∑ j ∈ C \ A, prob.nullKL j * (∫⁻ ω, stoppedSampleCount R j T ω ∂(S.meas A)).toReal) by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [integral_stoppedValue_localLLR_null prob S hR hA (Finset.mem_sdiff.mp hj).2 hT hT_int,
          neg_mul],
    sub_neg_eq_add]

end MartingaleAndOST

/-! ### Exponential LLR martingales, change of measure, and stopped test bounds -/

section ChangeOfMeasure

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [mΩ : MeasurableSpace Ω]

/-- Single-source change-of-measure identity from `nullMeasure i` to `anomMeasure i`. -/
theorem setLIntegral_exp_llrFun_null (prob : AnomalyProblem 𝕊) (i : Fin prob.M) (s : Set 𝕊) :
    ∫⁻ x in s, ENNReal.ofReal (Real.exp (prob.llrFun i x)) ∂(prob.nullMeasure i) =
      prob.anomMeasure i s := by
  have hae : (fun x ↦ ENNReal.ofReal (Real.exp (prob.llrFun i x))) =ᵐ[prob.nullMeasure i]
      (prob.anomMeasure i).rnDeriv (prob.nullMeasure i) := by
    filter_upwards [MeasureTheory.exp_llr_of_ac' (prob.anomMeasure i) (prob.nullMeasure i)
      (prob.nullMeasure_ac i), Measure.rnDeriv_lt_top (prob.anomMeasure i) (prob.nullMeasure i)]
      with x hx hlt
    rw [prob.llrFun_def, hx, ENNReal.ofReal_toReal hlt.ne]
  rw [lintegral_congr_ae (ae_restrict_of_ae hae),
    Measure.setLIntegral_rnDeriv (prob.anomMeasure_ac i) s]

/-- Under `nullMeasure i`, `exp (g_i)` has expectation `1`. -/
theorem integral_exp_llrFun_null (prob : AnomalyProblem 𝕊) (i : Fin prob.M) :
    ∫ x, Real.exp (prob.llrFun i x) ∂(prob.nullMeasure i) = 1 := by
  simp_rw [prob.llrFun_def]
  rw [integral_congr_ae (MeasureTheory.exp_llr_of_ac' (prob.anomMeasure i) (prob.nullMeasure i)
      (prob.nullMeasure_ac i)),
    Measure.integral_toReal_rnDeriv (prob.anomMeasure_ac i), probReal_univ]

/-- Single-source change-of-measure identity from `anomMeasure i` to `nullMeasure i`. -/
theorem setLIntegral_exp_neg_llrFun_anom (prob : AnomalyProblem 𝕊) (i : Fin prob.M) (s : Set 𝕊) :
    ∫⁻ x in s, ENNReal.ofReal (Real.exp (-prob.llrFun i x)) ∂(prob.anomMeasure i) =
      prob.nullMeasure i s := by
  have hae : (fun x ↦ ENNReal.ofReal (Real.exp (-prob.llrFun i x))) =ᵐ[prob.anomMeasure i]
      (prob.nullMeasure i).rnDeriv (prob.anomMeasure i) := by
    filter_upwards [MeasureTheory.exp_neg_llr (prob.anomMeasure_ac i),
      Measure.rnDeriv_lt_top (prob.nullMeasure i) (prob.anomMeasure i)] with x hx hlt
    rw [prob.llrFun_def, hx, ENNReal.ofReal_toReal hlt.ne]
  rw [lintegral_congr_ae (ae_restrict_of_ae hae),
    Measure.setLIntegral_rnDeriv (prob.nullMeasure_ac i) s]

/-- Under `anomMeasure i`, `exp (-g_i)` has expectation `1`. -/
theorem integral_exp_neg_llrFun_anom (prob : AnomalyProblem 𝕊) (i : Fin prob.M) :
    ∫ x, Real.exp (-prob.llrFun i x) ∂(prob.anomMeasure i) = 1 := by
  simp_rw [prob.llrFun_def]
  rw [integral_congr_ae (MeasureTheory.exp_neg_llr (prob.anomMeasure_ac i)),
    Measure.integral_toReal_rnDeriv (prob.nullMeasure_ac i), probReal_univ]

private noncomputable def stepWeight (prob : AnomalyProblem 𝕊)
    (A C : Finset (Fin prob.M)) (i : Fin prob.M) (x : 𝕊) : ℝ :=
  if i ∈ C \ A then prob.llrFun i x else if i ∈ A \ C then -prob.llrFun i x else 0

private lemma measurable_stepWeight (prob : AnomalyProblem 𝕊) (A C : Finset (Fin prob.M))
    (i : Fin prob.M) : Measurable (stepWeight prob A C i) := by
  unfold stepWeight; split_ifs
  · exact prob.measurable_llrFun i
  · exact (prob.measurable_llrFun i).neg
  · exact measurable_const

private lemma setLIntegral_exp_stepWeight (prob : AnomalyProblem 𝕊)
    (A C : Finset (Fin prob.M)) (i : Fin prob.M) (s : Set 𝕊) :
    ∫⁻ x in s, ENNReal.ofReal (Real.exp (stepWeight prob A C i x)) ∂
        (if i ∈ A then prob.anomMeasure i else prob.nullMeasure i) =
      (if i ∈ C then prob.anomMeasure i else prob.nullMeasure i) s := by
  unfold stepWeight; by_cases hiA : i ∈ A <;> by_cases hiC : i ∈ C
  · simp [hiA, hiC]
  · simp only [Finset.mem_sdiff, hiA, hiC, false_and, ite_false, not_false_eq_true, and_true,
      ite_true]; exact setLIntegral_exp_neg_llrFun_anom prob i s
  · simp only [Finset.mem_sdiff, hiA, hiC, not_false_eq_true, and_true, ite_true, ite_false]
    exact setLIntegral_exp_llrFun_null prob i s
  · simp [hiA, hiC]

private lemma ofReal_exp_globalLLR_succ_eq_mul (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) (R : ℕ → Ω → Finset (Fin prob.M))
    (A C : Finset (Fin prob.M)) (n : ℕ) (ω : Ω) :
    ENNReal.ofReal (Real.exp (globalLLR prob S R C A (n + 1) ω)) =
      ENNReal.ofReal (Real.exp (globalLLR prob S R C A n ω)) *
        ∏ i : Fin prob.M, if i ∈ R (n + 1) ω then
          ENNReal.ofReal (Real.exp (stepWeight prob A C i (S.obs i (n + 1) ω))) else 1 := by
  have hsum : globalLLR prob S R C A (n + 1) ω = globalLLR prob S R C A n ω +
      ∑ i ∈ R (n + 1) ω, stepWeight prob A C i (S.obs i (n + 1) ω) := by
    rw [globalLLR_succ]
    have hdisj : Disjoint (C \ A) (A \ C) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hstep : ∑ i ∈ R (n + 1) ω, stepWeight prob A C i (S.obs i (n + 1) ω) =
        (∑ i ∈ C \ A, if i ∈ R (n + 1) ω then prob.llrFun i (S.obs i (n + 1) ω) else 0) -
        (∑ j ∈ A \ C, if j ∈ R (n + 1) ω then prob.llrFun j (S.obs j (n + 1) ω) else 0) := by
      calc ∑ i ∈ R (n + 1) ω, stepWeight prob A C i (S.obs i (n + 1) ω)
          = ∑ i : Fin prob.M, if i ∈ R (n + 1) ω then
              stepWeight prob A C i (S.obs i (n + 1) ω) else 0 := by
            simp only [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ i : Fin prob.M,
              ((if i ∈ C \ A then
                  if i ∈ R (n + 1) ω then prob.llrFun i (S.obs i (n + 1) ω) else 0 else 0) -
               (if i ∈ A \ C then
                  if i ∈ R (n + 1) ω then prob.llrFun i (S.obs i (n + 1) ω) else 0 else 0)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; unfold stepWeight
            by_cases h1 : i ∈ C \ A <;> by_cases h2 : i ∈ A \ C
            · exact absurd h2 (Finset.disjoint_left.mp hdisj h1)
            · by_cases hR : i ∈ R (n + 1) ω <;> simp [h1, h2, hR]
            · by_cases hR : i ∈ R (n + 1) ω <;> simp [h1, h2, hR]
            · by_cases hR : i ∈ R (n + 1) ω <;> simp [h1, h2, hR]
        _ = _ := by rw [Finset.sum_sub_distrib]; simp only [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hstep]; ring
  rw [hsum, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le]
  congr 1; rw [← Finset.prod_filter]; simp

variable (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
  {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
include hR

private lemma setLIntegral_exp_globalLLR_step_rect {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (C : Finset (Fin prob.M)) (n : ℕ) {F : Set Ω}
    (hF : MeasurableSet[preObsSigma prob S R n] F) (B : Finset (Fin prob.M))
    (t : Fin prob.M → Set 𝕊) (ht : ∀ i, MeasurableSet (t i)) (htB : ∀ i, i ∉ B → t i = Set.univ) :
    ∫⁻ ω in (F ∩ {ω | R (n + 1) ω = B}) ∩ ⋂ i : Fin prob.M, S.obs i (n + 1) ⁻¹' t i,
        ENNReal.ofReal (Real.exp (globalLLR prob S R C A (n + 1) ω)) ∂(S.meas A) =
      (∫⁻ ω in F ∩ {ω | R (n + 1) ω = B},
        ENNReal.ofReal (Real.exp (globalLLR prob S R C A n ω)) ∂(S.meas A)) *
        ∏ i : Fin prob.M, (if i ∈ C then prob.anomMeasure i else prob.nullMeasure i) (t i) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  let FB := F ∩ {ω | R (n + 1) ω = B}
  have hFB_pre : MeasurableSet[preObsSigma prob S R n] FB :=
    hF.inter (hR n (MeasurableSet.of_discrete (s := {B})))
  have hFB_amb : MeasurableSet FB := preObsSigma_le prob S hR n _ hFB_pre
  let obsSet := ⋂ i : Fin prob.M, S.obs i (n + 1) ⁻¹' t i
  have hobs_amb : MeasurableSet obsSet :=
    MeasurableSet.iInter fun i ↦ S.measurable_obs i (n + 1) (ht i)
  let f₁ : Ω → ℝ≥0∞ := FB.indicator fun ω ↦ ENNReal.ofReal (Real.exp (globalLLR prob S R C A n ω))
  let gCoord : Fin prob.M → 𝕊 → ℝ≥0∞ := fun i ↦ (t i).indicator fun x ↦
    if i ∈ B then ENNReal.ofReal (Real.exp (stepWeight prob A C i x)) else 1
  let f₂ : Ω → ℝ≥0∞ := fun ω ↦ ∏ i : Fin prob.M, gCoord i (S.obs i (n + 1) ω)
  have hg_m : ∀ i, Measurable (gCoord i) := fun i ↦ Measurable.indicator (by
    split_ifs
    · exact ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_stepWeight _ _ _ _))
    · exact measurable_const) (ht i)
  have hpt : (FB ∩ obsSet).indicator
      (fun ω ↦ ENNReal.ofReal (Real.exp (globalLLR prob S R C A (n + 1) ω))) =
      fun ω ↦ f₁ ω * f₂ ω := by
    ext ω; by_cases h1 : ω ∈ FB
    · have hRB : R (n + 1) ω = B := h1.2
      by_cases h2 : ω ∈ obsSet
      · simp only [Set.indicator_of_mem (Set.mem_inter h1 h2), f₁, Set.indicator_of_mem h1,
          ofReal_exp_globalLLR_succ_eq_mul, hRB, f₂, gCoord]
        congr 1; exact Finset.prod_congr rfl fun i _ ↦
          (Set.indicator_of_mem (show S.obs i (n + 1) ω ∈ t i from Set.mem_iInter.mp h2 i)
            (fun x ↦ if i ∈ B then ENNReal.ofReal (Real.exp (stepWeight prob A C i x)) else 1)).symm
      · obtain ⟨i₀, hi₀⟩ : ∃ i, S.obs i (n + 1) ω ∉ t i := by simpa [obsSet] using h2
        rw [Set.indicator_of_notMem (fun h : ω ∈ FB ∩ obsSet ↦ h2 h.2),
          show f₂ ω = 0 from Finset.prod_eq_zero (Finset.mem_univ i₀)
            (Set.indicator_of_notMem hi₀ _), mul_zero]
    · rw [Set.indicator_of_notMem (fun h : ω ∈ FB ∩ obsSet ↦ h1 h.1),
        show f₁ ω = 0 from Set.indicator_of_notMem h1 _, zero_mul]
  rw [← lintegral_indicator (hFB_amb.inter hobs_amb), hpt]
  refine (lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (preObsSigma_le prob S hR n)
    (measurable_pi_iff.mpr fun i ↦ S.measurable_obs i (n + 1)).comap_le
    (indep_obs_preObsSigma prob S hR hA n)
    ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_globalLLR prob S R C A n).mono
        (samplingSigma_le_preObsSigma prob S R n) le_rfl))).indicator hFB_pre)
    (Finset.measurable_prod Finset.univ fun i _ ↦ (hg_m i).comp
      ((measurable_pi_apply i).comp (comap_measurable (fun ω j ↦ S.obs j (n + 1) ω))))).trans ?_
  congr 1
  · exact lintegral_indicator hFB_amb _
  · dsimp only [Function.comp_def]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
      (fun i ω ↦ gCoord i (S.obs i (n + 1) ω)) ((S.iIndepFun_obs hA (n + 1)).comp gCoord hg_m)
      (fun i ↦ (hg_m i).comp (S.measurable_obs i (n + 1)))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← lintegral_map (hg_m i) (S.measurable_obs i (n + 1)), S.law_obs A hA i (n + 1)]
    dsimp [gCoord]; rw [lintegral_indicator (ht i)]
    by_cases hiB : i ∈ B
    · simp only [hiB, ite_true]; exact setLIntegral_exp_stepWeight prob A C i (t i)
    · simp only [hiB, ite_false, htB i hiB, Measure.restrict_univ, lintegral_const, one_mul]
      have : IsProbabilityMeasure (if i ∈ A then prob.anomMeasure i else prob.nullMeasure i) := by
        split_ifs <;> infer_instance
      have : IsProbabilityMeasure (if i ∈ C then prob.anomMeasure i else prob.nullMeasure i) := by
        split_ifs <;> infer_instance
      simp

/-- One-step martingale conservation of `exp(Λ_{C, A}^R)` under `P_A`, for ANY subset `C`
(no admissibility assumption on `C`). -/
theorem setLIntegral_exp_globalLLR_succ {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    (C : Finset (Fin prob.M)) (n : ℕ) {F : Set Ω} (hF : MeasurableSet[samplingSigma prob S R n] F) :
    ∫⁻ ω in F, ENNReal.ofReal (Real.exp (globalLLR prob S R C A (n + 1) ω)) ∂(S.meas A) =
      ∫⁻ ω in F, ENNReal.ofReal (Real.exp (globalLLR prob S R C A n ω)) ∂(S.meas A) := by
  have hpart : F = ⋃ B : Finset (Fin prob.M), (F ∩ {ω | R (n + 1) ω = B}) := by ext ω; simp
  have hmeasB : ∀ B : Finset (Fin prob.M), MeasurableSet (F ∩ {ω | R (n + 1) ω = B}) := fun B ↦
    (samplingSigma_le prob S hR n _ hF).inter
      (preObsSigma_le prob S hR n _ (hR n (MeasurableSet.of_discrete (s := {B}))))
  have hdisj : Pairwise (onFun Disjoint fun B : Finset (Fin prob.M) ↦ F ∩ {ω | R (n + 1) ω = B}) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  conv_lhs => rw [hpart]
  conv_rhs => rw [hpart]
  rw [lintegral_iUnion hmeasB hdisj, lintegral_iUnion hmeasB hdisj]
  refine tsum_congr fun B ↦ ?_
  have hprod : ∏ i : Fin prob.M,
      (if i ∈ C then prob.anomMeasure i else prob.nullMeasure i) Set.univ = 1 :=
    Finset.prod_eq_one fun i _ ↦ by split_ifs <;> exact measure_univ
  simpa [hprod] using setLIntegral_exp_globalLLR_step_rect prob S hR hA C n
    (samplingSigma_le_preObsSigma prob S R n _ hF) B (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)
    (fun _ _ ↦ rfl)

private lemma setLIntegral_exp_globalLLR_le_eq {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (C : Finset (Fin prob.M)) {n N : ℕ} (hnN : n ≤ N)
    {F : Set Ω} (hF : MeasurableSet[samplingSigma prob S R n] F) :
    ∫⁻ ω in F, ENNReal.ofReal (Real.exp (globalLLR prob S R C A N ω)) ∂(S.meas A) =
      ∫⁻ ω in F, ENNReal.ofReal (Real.exp (globalLLR prob S R C A n ω)) ∂(S.meas A) := by
  induction N, hnN using Nat.le_induction with
  | base => rfl
  | succ k hnk ih =>
    rw [setLIntegral_exp_globalLLR_succ prob S hR hA C k (samplingSigma_mono prob S R hnk _ hF), ih]

/-- For ANY subset `C : Finset (Fin prob.M)` (not necessarily admissible), `exp(Λ_{C, A}^R(n))`
has unit expectation under any admissible `P_A`. -/
theorem lintegral_exp_globalLLR_eq_one {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    (C : Finset (Fin prob.M)) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (globalLLR prob S R C A n ω)) ∂(S.meas A) = 1 := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  rw [← setLIntegral_univ,
    setLIntegral_exp_globalLLR_le_eq prob S hR hA C (Nat.zero_le n) MeasurableSet.univ]; simp

private lemma setLIntegral_exp_globalLLR_preObsSigma {A C : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (hC : C ∈ prob.admissibleSets) (n : ℕ)
    (ih : ∀ {F : Set Ω}, MeasurableSet[samplingSigma prob S R n] F →
      ∫⁻ ω in F, ENNReal.ofReal (Real.exp (globalLLR prob S R C A n ω)) ∂(S.meas A) = S.meas C F)
    {E : Set Ω} (hE : MeasurableSet[preObsSigma prob S R n] E) :
    ∫⁻ ω in E, ENNReal.ofReal (Real.exp (globalLLR prob S R C A n ω)) ∂(S.meas A) =
      S.meas C E := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have : IsProbabilityMeasure (S.meas C) := S.isProb C hC
  let L : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (globalLLR prob S R C A n ω))
  have hL_m : Measurable[samplingSigma prob S R n] L :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_globalLLR prob S R C A n))
  have hmZ : Measurable (fun ω k ↦ S.rand (n + 1) k ω) :=
    measurable_pi_iff.mpr fun k ↦ S.measurable_rand (n + 1) k
  have hpre_eq : preObsSigma prob S R n = samplingSigma prob S R n ⊔
      MeasurableSpace.comap (fun ω k ↦ S.rand (n + 1) k ω) inferInstance := by
    rw [preObsSigma_def, ← comap_pi_eq_iSup (fun ω k ↦ S.rand (n + 1) k ω)]
  let μ₁ : @Measure Ω (preObsSigma prob S R n) :=
    ((S.meas A).withDensity L).trim (preObsSigma_le prob S hR n)
  let μ₂ : @Measure Ω (preObsSigma prob S R n) := (S.meas C).trim (preObsSigma_le prob S hR n)
  have hμ₁_u : μ₁ Set.univ = 1 := by
    rw [trim_measurableSet_eq (preObsSigma_le prob S hR n) MeasurableSet.univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact lintegral_exp_globalLLR_eq_one prob S hR hA C n
  have hμ₂_u : μ₂ Set.univ = 1 := by
    rw [trim_measurableSet_eq (preObsSigma_le prob S hR n) MeasurableSet.univ, measure_univ]
  have hlawZ : ∀ D ∈ prob.admissibleSets, (S.meas D).map (fun ω k ↦ S.rand (n + 1) k ω) =
      Measure.pi (fun _ : Fin (prob.M + 1) ↦ uniformUnitMeasure) := fun D hD ↦ by
    have : IsProbabilityMeasure (S.meas D) := S.isProb D hD
    rw [(S.iIndepFun_rand hD (n + 1)).map_fun_eq_pi_map
      (fun k ↦ (S.measurable_rand (n + 1) k).aemeasurable)]
    congr 1; funext k; exact S.law_rand D hD (n + 1) k
  have hμ_eq : μ₁ = μ₂ := by
    refine @ext_of_generate_finite Ω (preObsSigma prob S R n) μ₁ μ₂
      {s | ∃ s₁ s₂, MeasurableSet[samplingSigma prob S R n] s₁ ∧
        MeasurableSet[MeasurableSpace.comap (fun ω k ↦ S.rand (n + 1) k ω) inferInstance] s₂ ∧
        s = s₁ ∩ s₂} (hpre_eq.trans generateFrom_inter_eq_sup) (isPiSystem_inter _ _)
      ⟨by rw [hμ₁_u]; exact ENNReal.one_lt_top⟩ ?_ (hμ₁_u.trans hμ₂_u.symm)
    rintro _ ⟨s₁, s₂, hs₁, hs₂, rfl⟩
    have hs₁₂ : MeasurableSet[preObsSigma prob S R n] (s₁ ∩ s₂) := by
      rw [hpre_eq]; exact ((le_sup_left : samplingSigma prob S R n ≤ _) _ hs₁).inter
        ((le_sup_right : MeasurableSpace.comap (fun ω k ↦ S.rand (n + 1) k ω) inferInstance ≤ _)
          _ hs₂)
    have hs₁_a := samplingSigma_le prob S hR n _ hs₁
    have hs₂_a := hmZ.comap_le _ hs₂
    rw [trim_measurableSet_eq (preObsSigma_le prob S hR n) hs₁₂,
      trim_measurableSet_eq (preObsSigma_le prob S hR n) hs₁₂,
      withDensity_apply _ (hs₁_a.inter hs₂_a), ← lintegral_indicator (hs₁_a.inter hs₂_a),
      show (s₁ ∩ s₂).indicator L = fun ω ↦ s₁.indicator L ω * s₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω by
        ext ω; by_cases h1 : ω ∈ s₁ <;> by_cases h2 : ω ∈ s₂ <;> simp [h1, h2],
      lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
        (samplingSigma_le prob S hR n) hmZ.comap_le (indep_rand_samplingSigma prob S hR hA n)
        (hL_m.indicator hs₁) (measurable_const.indicator hs₂),
      lintegral_indicator hs₁_a, lintegral_indicator_const hs₂_a 1, one_mul, ih hs₁]
    rcases hs₂ with ⟨u, hu, rfl⟩
    rw [show S.meas A ((fun ω k ↦ S.rand (n + 1) k ω) ⁻¹' u) =
        S.meas C ((fun ω k ↦ S.rand (n + 1) k ω) ⁻¹' u) by
        rw [← Measure.map_apply hmZ hu, ← Measure.map_apply hmZ hu, hlawZ A hA, hlawZ C hC],
      ← (Indep_iff _ _ _).mp (indep_rand_samplingSigma prob S hR hC n) s₁ _ hs₁ ⟨u, hu, rfl⟩]
  have heval := congrArg (fun ν : @Measure Ω (preObsSigma prob S R n) ↦ ν E) hμ_eq
  rwa [trim_measurableSet_eq (preObsSigma_le prob S hR n) hE,
    trim_measurableSet_eq (preObsSigma_le prob S hR n) hE,
    withDensity_apply _ (preObsSigma_le prob S hR n _ hE)] at heval

/-- Exact change-of-measure identity on `ℱ_n^R` in `lintegral` form: for admissible `A, C`,
`∫⁻ ω in F, exp(Λ_{C, A}^R(n)) ∂P_A = P_C(F)` for every `F ∈ ℱ_n^R`. -/
theorem setLIntegral_exp_globalLLR_eq_measure {A C : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (hC : C ∈ prob.admissibleSets) (n : ℕ) {F : Set Ω}
    (hF : MeasurableSet[samplingSigma prob S R n] F) :
    ∫⁻ ω in F, ENNReal.ofReal (Real.exp (globalLLR prob S R C A n ω)) ∂(S.meas A) =
      S.meas C F := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have : IsProbabilityMeasure (S.meas C) := S.isProb C hC
  induction n generalizing F with
  | zero =>
    simp only [globalLLR_zero, Real.exp_zero, ENNReal.ofReal_one, setLIntegral_one]
    have hF' : MeasurableSet[samplingFiltration prob S R hR 0] F := hF
    rw [← trim_measurableSet_eq ((samplingFiltration prob S R hR).le 0) hF',
      ← trim_measurableSet_eq ((samplingFiltration prob S R hR).le 0) hF',
      meas_trim_zero_eq prob S hR hA hC]
  | succ n ih =>
    let mOpt : MeasurableSpace (Option 𝕊) := MeasurableSpace.map Option.some inferInstance
    let Y : Fin prob.M → Ω → Option 𝕊 :=
      fun i ω ↦ if i ∈ R (n + 1) ω then some (S.obs i (n + 1) ω) else none
    let π₂ : Set (Set Ω) := {E | ∃ (G : Set Ω) (s : Fin prob.M → Set (Option 𝕊)),
      MeasurableSet[preObsSigma prob S R n] G ∧ (∀ i, MeasurableSet[mOpt] (s i)) ∧
      E = G ∩ ⋂ i : Fin prob.M, Y i ⁻¹' s i}
    have hπ₂_pi : IsPiSystem π₂ := by
      rintro _ ⟨G₁, s₁, hG₁, hs₁, rfl⟩ _ ⟨G₂, s₂, hG₂, hs₂, rfl⟩ _
      refine ⟨G₁ ∩ G₂, fun i ↦ s₁ i ∩ s₂ i, hG₁.inter hG₂, fun i ↦ (hs₁ i).inter (hs₂ i), ?_⟩
      ext ω; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
      exact ⟨fun ⟨⟨a, b⟩, c, d⟩ ↦ ⟨⟨a, c⟩, fun i ↦ ⟨b i, d i⟩⟩,
        fun ⟨⟨a, c⟩, bd⟩ ↦ ⟨⟨a, fun i ↦ (bd i).1⟩, c, fun i ↦ (bd i).2⟩⟩
    have hπ₂_gen : samplingSigma prob S R (n + 1) = MeasurableSpace.generateFrom π₂ := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
      · rw [samplingSigma_succ_eq_preObsSigma_sup]
        refine sup_le (fun G hG ↦ MeasurableSpace.measurableSet_generateFrom
          ⟨G, fun _ ↦ Set.univ, hG, fun _ ↦ @MeasurableSet.univ _ mOpt, by simp⟩)
          (iSup_le fun j ↦ ?_)
        rintro _ ⟨u, hu, rfl⟩
        refine MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, fun i ↦ if i = j then u else Set.univ,
            @MeasurableSet.univ _ (preObsSigma prob S R n),
            fun i ↦ by dsimp only; split_ifs <;> [exact hu; exact @MeasurableSet.univ _ mOpt], ?_⟩
        ext ω; simp only [Set.univ_inter, Set.mem_iInter, Set.mem_preimage]
        exact ⟨fun h i ↦ by by_cases hij : i = j <;> simp [hij, Y, h],
          fun h ↦ by simpa [Y] using h j⟩
      · rintro _ ⟨G, s, hG, hs, rfl⟩
        rw [samplingSigma_succ_eq_preObsSigma_sup]
        exact ((le_sup_left : preObsSigma prob S R n ≤ _) _ hG).inter (MeasurableSet.iInter fun i ↦
          (le_sup_right : (⨆ j, MeasurableSpace.comap (Y j) mOpt) ≤ _) _
            (le_iSup (fun j ↦ MeasurableSpace.comap (Y j) mOpt) i _ ⟨s i, hs i, rfl⟩))
    let ν₁ : @Measure Ω (samplingSigma prob S R (n + 1)) :=
      ((S.meas A).withDensity fun ω ↦ ENNReal.ofReal (Real.exp (globalLLR prob S R C A (n + 1) ω)))
        |>.trim (samplingSigma_le prob S hR (n + 1))
    let ν₂ : @Measure Ω (samplingSigma prob S R (n + 1)) :=
      (S.meas C).trim (samplingSigma_le prob S hR (n + 1))
    have hν₁_u : ν₁ Set.univ = 1 := by
      rw [trim_measurableSet_eq (samplingSigma_le prob S hR (n + 1)) MeasurableSet.univ,
        withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      exact lintegral_exp_globalLLR_eq_one prob S hR hA C (n + 1)
    have hν₂_u : ν₂ Set.univ = 1 := by
      rw [trim_measurableSet_eq (samplingSigma_le prob S hR (n + 1)) MeasurableSet.univ,
        measure_univ]
    have hν_eq : ν₁ = ν₂ := by
      refine @ext_of_generate_finite Ω (samplingSigma prob S R (n + 1)) ν₁ ν₂ π₂
        hπ₂_gen hπ₂_pi ⟨by rw [hν₁_u]; exact ENNReal.one_lt_top⟩ ?_ (hν₁_u.trans hν₂_u.symm)
      rintro _ ⟨G, s, hG, hs, rfl⟩
      have hE_f : MeasurableSet[samplingSigma prob S R (n + 1)]
          (G ∩ ⋂ i : Fin prob.M, Y i ⁻¹' s i) :=
        hπ₂_gen ▸ MeasurableSpace.measurableSet_generateFrom ⟨G, s, hG, hs, rfl⟩
      rw [trim_measurableSet_eq (samplingSigma_le prob S hR (n + 1)) hE_f,
        trim_measurableSet_eq (samplingSigma_le prob S hR (n + 1)) hE_f,
        withDensity_apply _ (samplingSigma_le prob S hR (n + 1) _ hE_f)]
      let part : Finset (Fin prob.M) → Set Ω :=
        fun B ↦ (G ∩ {ω | R (n + 1) ω = B}) ∩ ⋂ i : Fin prob.M, Y i ⁻¹' s i
      have hpart_m : ∀ B, MeasurableSet (part B) := fun B ↦
        ((preObsSigma_le prob S hR n _ hG).inter (preObsSigma_le prob S hR n _
          (hR n (MeasurableSet.of_discrete (s := {B}))))).inter <|
          MeasurableSet.iInter fun i ↦ samplingSigma_le prob S hR (n + 1) _ <| by
            rw [samplingSigma_succ_eq_preObsSigma_sup]
            exact (le_sup_right : (⨆ j, MeasurableSpace.comap (Y j) mOpt) ≤ _) _
              (le_iSup (fun j ↦ MeasurableSpace.comap (Y j) mOpt) i _ ⟨s i, hs i, rfl⟩)
      have hdisj : Pairwise (onFun Disjoint part) := fun _ _ hne ↦
        Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.1.2.symm.trans h₂.1.2)
      rw [show G ∩ ⋂ i : Fin prob.M, Y i ⁻¹' s i = ⋃ B, part B by ext ω; simp [part],
        lintegral_iUnion hpart_m hdisj, measure_iUnion hdisj hpart_m]
      refine tsum_congr fun B ↦ ?_
      by_cases hnone : ∀ i : Fin prob.M, i ∉ B → none ∈ s i
      · let t : Fin prob.M → Set 𝕊 := fun i ↦ if i ∈ B then Option.some ⁻¹' s i else Set.univ
        have ht_m : ∀ i, MeasurableSet (t i) := fun i ↦ by
          dsimp [t]; split_ifs <;> [exact hs i; exact MeasurableSet.univ]
        have hpartB : part B =
            (G ∩ {ω | R (n + 1) ω = B}) ∩ ⋂ i : Fin prob.M, S.obs i (n + 1) ⁻¹' t i := by
          ext ω; simp only [part, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
            Set.mem_ofPred_eq]
          refine ⟨fun ⟨⟨hGω, hRB⟩, hYω⟩ ↦ ⟨⟨hGω, hRB⟩, fun i ↦ ?_⟩,
            fun ⟨⟨hGω, hRB⟩, hXω⟩ ↦ ⟨⟨hGω, hRB⟩, fun i ↦ ?_⟩⟩
          · dsimp [t]; split_ifs with hiB
            · simpa [Y, hRB, hiB] using hYω i
            · trivial
          · by_cases hiB : i ∈ B
            · have hi := hXω i; simp only [t, hiB, ite_true] at hi; simpa [Y, hRB, hiB] using hi
            · simpa [Y, hRB, hiB] using hnone i hiB
        have hGB_pre : MeasurableSet[preObsSigma prob S R n] (G ∩ {ω | R (n + 1) ω = B}) :=
          hG.inter (hR n (MeasurableSet.of_discrete (s := {B})))
        rw [hpartB, setLIntegral_exp_globalLLR_step_rect prob S hR hA C n hG B t ht_m
            (fun _ hi ↦ by simp [t, hi]),
          setLIntegral_exp_globalLLR_preObsSigma prob S hR hA hC n (fun {F} ↦ ih) hGB_pre,
          show ∏ i : Fin prob.M, (if i ∈ C then prob.anomMeasure i else prob.nullMeasure i) (t i) =
              S.meas C (⋂ i : Fin prob.M, S.obs i (n + 1) ⁻¹' t i) by
            simp_rw [fun i ↦ show (if i ∈ C then prob.anomMeasure i else prob.nullMeasure i) (t i) =
              S.meas C (S.obs i (n + 1) ⁻¹' t i) by
              rw [← S.law_obs C hC i (n + 1),
                Measure.map_apply (S.measurable_obs i (n + 1)) (ht_m i)]]
            rw [← (S.iIndepFun_obs hC (n + 1)).meas_biInter (S := Finset.univ)
              (s := fun i ↦ S.obs i (n + 1) ⁻¹' t i) (fun i _ ↦ ⟨t i, ht_m i, rfl⟩)]; simp]
        exact ((Indep_iff _ _ _).mp (indep_obs_preObsSigma prob S hR hC n) _ _ hGB_pre <|
          MeasurableSet.iInter fun i ↦ by
            rw [comap_pi_eq_iSup]
            exact le_iSup (fun j ↦ MeasurableSpace.comap (S.obs j (n + 1)) inferInstance) i _
              ⟨t i, ht_m i, rfl⟩).symm
      · push Not at hnone; rcases hnone with ⟨i₀, hi₀B, hi₀s⟩
        have hempty : part B = ∅ := by
          ext ω; simp only [part, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
            Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro ⟨_, hRB⟩ hY; have := hY i₀; simp only [Y, hRB, hi₀B, ite_false] at this
          exact hi₀s this
        simp [hempty]
    have heval := congrArg (fun ν : @Measure Ω (samplingSigma prob S R (n + 1)) ↦ ν F) hν_eq
    rwa [trim_measurableSet_eq (samplingSigma_le prob S hR (n + 1)) hF,
      trim_measurableSet_eq (samplingSigma_le prob S hR (n + 1)) hF,
      withDensity_apply _ (samplingSigma_le prob S hR (n + 1) _ hF)] at heval

/-- For admissible `A` and any `C`, `exp(Λ_{C, A}^R(n))` is `P_A`-integrable. -/
theorem integrable_exp_globalLLR {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    (C : Finset (Fin prob.M)) (n : ℕ) :
    Integrable (fun ω ↦ Real.exp (globalLLR prob S R C A n ω)) (S.meas A) := by
  refine ⟨(Real.measurable_exp.comp ((measurable_globalLLR prob S R C A n).mono
    (samplingSigma_le prob S hR n) le_rfl)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    lintegral_exp_globalLLR_eq_one prob S hR hA C n]
  exact ENNReal.one_lt_top

/-- Exact change-of-measure on `ℱ_n^R`: `∫ ω in F, exp(Λ_{C, A}^R(n)) ∂P_A = P_C.real F`. -/
theorem setIntegral_exp_globalLLR_eq_measureReal {A C : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (hC : C ∈ prob.admissibleSets) (n : ℕ) {F : Set Ω}
    (hF : MeasurableSet[samplingSigma prob S R n] F) :
    ∫ ω in F, Real.exp (globalLLR prob S R C A n ω) ∂(S.meas A) = (S.meas C).real F := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (integrable_exp_globalLLR prob S hR hA C n).integrableOn.aestronglyMeasurable,
    setLIntegral_exp_globalLLR_eq_measure prob S hR hA hC n hF, measureReal_def]

/-- Equivalent change-of-measure on `ℱ_n^R`: `∫ ω in F, exp(-Λ_{A, C}^R(n)) ∂P_A = P_C.real F`. -/
theorem setIntegral_exp_neg_globalLLR_eq_measureReal {A C : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (hC : C ∈ prob.admissibleSets) (n : ℕ) {F : Set Ω}
    (hF : MeasurableSet[samplingSigma prob S R n] F) :
    ∫ ω in F, Real.exp (-globalLLR prob S R A C n ω) ∂(S.meas A) = (S.meas C).real F := by
  rw [show (fun ω ↦ Real.exp (-globalLLR prob S R A C n ω)) =
      fun ω ↦ Real.exp (globalLLR prob S R C A n ω) by ext ω; rw [globalLLR_swap, neg_neg]]
  exact setIntegral_exp_globalLLR_eq_measureReal prob S hR hA hC n hF

/-- Stopped change-of-measure identity on `ℱ_T^R` (`setIntegral` form). -/
theorem setIntegral_stoppedValue_exp_globalLLR_eq_measureReal {A C : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (hC : C ∈ prob.admissibleSets) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime (samplingFiltration prob S R hR) T)
    {E : Set Ω} (hE : MeasurableSet[hT.measurableSpace] E) (hsub : E ⊆ {ω | T ω < ⊤}) :
    ∫ ω in E, Real.exp (stoppedValue (globalLLR prob S R C A) T ω) ∂(S.meas A) =
      (S.meas C).real E := by
  have : IsProbabilityMeasure (S.meas C) := S.isProb C hC
  have hres := setIntegral_stoppedValue_eq_measureReal
    (fun n ↦ (Real.measurable_exp.comp (measurable_globalLLR prob S R C A n)).stronglyMeasurable)
    (fun _ ↦ ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (fun n F hF ↦ setIntegral_exp_globalLLR_eq_measureReal prob S hR hA hC n hF) hT hE
  rw [Set.inter_eq_left.mpr fun _ hω ↦ WithTop.lt_top_iff_ne_top.mp (hsub hω)] at hres
  exact hres.2

/-- Stopped change-of-measure identity on `ℱ_T^R` (`lintegral` form). -/
theorem setLIntegral_stoppedValue_exp_globalLLR_eq_measure {A C : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (hC : C ∈ prob.admissibleSets) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime (samplingFiltration prob S R hR) T)
    {E : Set Ω} (hE : MeasurableSet[hT.measurableSpace] E) (hsub : E ⊆ {ω | T ω < ⊤}) :
    ∫⁻ ω in E, ENNReal.ofReal (Real.exp (stoppedValue (globalLLR prob S R C A) T ω)) ∂(S.meas A) =
      S.meas C E := by
  have : IsProbabilityMeasure (S.meas C) := S.isProb C hC
  have hres := setIntegral_stoppedValue_eq_measureReal
    (fun n ↦ (Real.measurable_exp.comp (measurable_globalLLR prob S R C A n)).stronglyMeasurable)
    (fun _ ↦ ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (fun n F hF ↦ setIntegral_exp_globalLLR_eq_measureReal prob S hR hA hC n hF) hT hE
  rw [Set.inter_eq_left.mpr fun _ hω ↦ WithTop.lt_top_iff_ne_top.mp (hsub hω)] at hres
  change ∫⁻ ω in E, ENNReal.ofReal
      (stoppedValue (fun n ω ↦ Real.exp (globalLLR prob S R C A n ω)) T ω) ∂(S.meas A) = S.meas C E
  rw [← ofReal_integral_eq_lintegral_ofReal hres.1 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    hres.2, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Stopped test-martingale bound for ANY subset `C` (no admissibility assumption on `C`). -/
theorem setLIntegral_stoppedValue_exp_globalLLR_le_one {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (C : Finset (Fin prob.M)) {T : Ω → WithTop ℕ} {E : Set Ω}
    (hsub : E ⊆ {ω | T ω < ⊤})
    (hE : ∀ n : ℕ, MeasurableSet[samplingSigma prob S R n] (E ∩ {ω | T ω = n})) :
    ∫⁻ ω in E, ENNReal.ofReal (Real.exp (stoppedValue (globalLLR prob S R C A) T ω)) ∂(S.meas A) ≤
      1 := by
  let En : ℕ → Set Ω := fun n ↦ E ∩ {ω | T ω = n}
  have hEn_m : ∀ n, MeasurableSet (En n) := fun n ↦ samplingSigma_le prob S hR n _ (hE n)
  have hEn_d : Pairwise (onFun Disjoint En) := fun _ _ hnm ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hnm (WithTop.coe_injective (h₁.2.symm.trans h₂.2))
  have hUnion : E = ⋃ n : ℕ, En n := by
    ext ω; simp only [En, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun hω ↦ ?_, fun ⟨_, hω, _⟩ ↦ hω⟩
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (WithTop.lt_top_iff_ne_top.mp (hsub hω))
    exact ⟨n, hω, hn.symm⟩
  rw [hUnion, lintegral_iUnion hEn_m hEn_d, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  rw [Finset.sum_congr rfl fun n hn ↦ (setLIntegral_congr_fun (hEn_m n) fun _ hω ↦
        congrArg (fun x ↦ ENNReal.ofReal (Real.exp x)) (stoppedValue_of_eq hω.2)).trans
      (setLIntegral_exp_globalLLR_le_eq prob S hR hA C (Finset.mem_range.mp hn).le (hE n)).symm,
    ← lintegral_biUnion_finset (fun _ _ _ _ hij ↦ hEn_d hij) (fun i _ ↦ hEn_m i)]
  exact (setLIntegral_le_lintegral _ _).trans_eq (lintegral_exp_globalLLR_eq_one prob S hR hA C N)

/-- Exponential tail bound for `stoppedValue (globalLLR prob S R C A) T` under `P_A`, without any
admissibility assumption on `C`. -/
theorem measureReal_stoppedValue_globalLLR_ge_le_exp_neg {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (C : Finset (Fin prob.M)) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime (samplingFiltration prob S R hR) T) (b : ℝ) :
    (S.meas A).real {ω | T ω < ⊤ ∧ b ≤ stoppedValue (globalLLR prob S R C A) T ω} ≤
      Real.exp (-b) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  let E : Set Ω := {ω | T ω < ⊤ ∧ b ≤ stoppedValue (globalLLR prob S R C A) T ω}
  have hE : ∀ n : ℕ, MeasurableSet[samplingSigma prob S R n] (E ∩ {ω | T ω = n}) := fun n ↦ by
    rw [show E ∩ {ω | T ω = n} = {ω | T ω = n} ∩ (globalLLR prob S R C A n) ⁻¹' Set.Ici b by
      ext ω; simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici]
      refine ⟨fun ⟨⟨_, hb⟩, hn⟩ ↦ ⟨hn, ?_⟩, fun ⟨hn, hb⟩ ↦ ⟨⟨hn ▸ WithTop.coe_lt_top n, ?_⟩, hn⟩⟩
      · rwa [stoppedValue_of_eq hn] at hb
      · rwa [stoppedValue_of_eq hn]]
    exact (hT.measurableSet_eq n).inter ((measurable_globalLLR prob S R C A n) measurableSet_Ici)
  have hE_m : MeasurableSet E := by
    rw [show E = ⋃ n : ℕ, (E ∩ {ω | T ω = n}) by
      ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun hω ↦ ?_, fun ⟨_, hω, _⟩ ↦ hω⟩
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (WithTop.lt_top_iff_ne_top.mp hω.1)
      exact ⟨n, hω, hn.symm⟩]
    exact MeasurableSet.iUnion fun n ↦ samplingSigma_le prob S hR n _ (hE n)
  have hmul : Real.exp b * (S.meas A).real E ≤ 1 := by
    rw [measureReal_def]
    have h1 := ((setLIntegral_const (s := E) (ENNReal.ofReal (Real.exp b))).symm.trans_le <|
      setLIntegral_mono_ae' hE_m (ae_of_all _ fun _ hω ↦ ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr hω.2))).trans
      (setLIntegral_stoppedValue_exp_globalLLR_le_one prob S hR hA C (fun _ hω ↦ hω.1) hE)
    have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_one] at h2
  calc (S.meas A).real E
      = Real.exp (-b) * (Real.exp b * (S.meas A).real E) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-b) * 1 := mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
    _ = Real.exp (-b) := mul_one _

/-- For `j ∉ A` (no admissibility assumption on `A ∪ {j}`), `exp(Λ_j^R(n))` has expectation `1`. -/
theorem lintegral_exp_localLLR_null {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    {j : Fin prob.M} (hj : j ∉ A) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (localLLR prob S R j n ω)) ∂(S.meas A) = 1 := by
  simpa [show globalLLR prob S R (insert j A) A n = localLLR prob S R j n by
    ext ω; rw [globalLLR_swap, globalLLR_insert_self prob S R hj, neg_neg]] using
    lintegral_exp_globalLLR_eq_one prob S hR hA (insert j A) n

/-- Stopped test-martingale bound for `exp(Λ_j^R(T))` when `j ∉ A`. -/
theorem setLIntegral_stoppedValue_exp_localLLR_null_le_one {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) {j : Fin prob.M} (hj : j ∉ A) {T : Ω → WithTop ℕ} {E : Set Ω}
    (hsub : E ⊆ {ω | T ω < ⊤})
    (hE : ∀ n : ℕ, MeasurableSet[samplingSigma prob S R n] (E ∩ {ω | T ω = n})) :
    ∫⁻ ω in E, ENNReal.ofReal (Real.exp (stoppedValue (localLLR prob S R j) T ω)) ∂(S.meas A) ≤
      1 := by
  simpa [show globalLLR prob S R (insert j A) A = localLLR prob S R j by
    ext n ω; rw [globalLLR_swap, globalLLR_insert_self prob S R hj, neg_neg]] using
    setLIntegral_stoppedValue_exp_globalLLR_le_one prob S hR hA (insert j A) hsub hE

/-- For `j ∉ A` (no admissibility assumption on `A ∪ {j}`), `P_A(T < ⊤, Λ_j^R(T) ≥ b) ≤ exp(-b)`. -/
theorem measureReal_stoppedValue_localLLR_ge_le_exp_neg {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) {j : Fin prob.M} (hj : j ∉ A) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime (samplingFiltration prob S R hR) T) (b : ℝ) :
    (S.meas A).real {ω | T ω < ⊤ ∧ b ≤ stoppedValue (localLLR prob S R j) T ω} ≤ Real.exp (-b) := by
  simpa [show globalLLR prob S R (insert j A) A = localLLR prob S R j by
    ext n ω; rw [globalLLR_swap, globalLLR_insert_self prob S R hj, neg_neg]] using
    measureReal_stoppedValue_globalLLR_ge_le_exp_neg prob S hR hA (insert j A) hT b

/-- For `i ∈ A` (no admissibility assumption on `A \ {i}`), `exp(-Λ_i^R(n))` has expectation `1`. -/
theorem lintegral_exp_neg_localLLR_anom {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    {i : Fin prob.M} (hi : i ∈ A) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-localLLR prob S R i n ω)) ∂(S.meas A) = 1 := by
  simpa [show globalLLR prob S R (A.erase i) A n = fun ω ↦ -localLLR prob S R i n ω by
    ext ω; rw [globalLLR_swap, globalLLR_erase_self prob S R hi]] using
    lintegral_exp_globalLLR_eq_one prob S hR hA (A.erase i) n

/-- Stopped test-martingale bound for `exp(-Λ_i^R(T))` when `i ∈ A`. -/
theorem setLIntegral_stoppedValue_exp_neg_localLLR_anom_le_one {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) {i : Fin prob.M} (hi : i ∈ A) {T : Ω → WithTop ℕ} {E : Set Ω}
    (hsub : E ⊆ {ω | T ω < ⊤})
    (hE : ∀ n : ℕ, MeasurableSet[samplingSigma prob S R n] (E ∩ {ω | T ω = n})) :
    ∫⁻ ω in E, ENNReal.ofReal (Real.exp (-stoppedValue (localLLR prob S R i) T ω)) ∂(S.meas A) ≤
      1 := by
  simpa [show stoppedValue (globalLLR prob S R (A.erase i) A) T =
      fun ω ↦ -stoppedValue (localLLR prob S R i) T ω by
    ext ω; change globalLLR prob S R (A.erase i) A (T ω).untopA ω = _
    rw [globalLLR_swap, globalLLR_erase_self prob S R hi]; rfl] using
    setLIntegral_stoppedValue_exp_globalLLR_le_one prob S hR hA (A.erase i) hsub hE

/-- For `i ∈ A` (no admissibility assumption on `A \ {i}`),
`P_A(T < ⊤, Λ_i^R(T) ≤ -a) ≤ exp(-a)`. -/
theorem measureReal_stoppedValue_localLLR_le_neg_le_exp_neg {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) {i : Fin prob.M} (hi : i ∈ A) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime (samplingFiltration prob S R hR) T) (a : ℝ) :
    (S.meas A).real {ω | T ω < ⊤ ∧ stoppedValue (localLLR prob S R i) T ω ≤ -a} ≤
      Real.exp (-a) := by
  rw [show {ω | T ω < ⊤ ∧ stoppedValue (localLLR prob S R i) T ω ≤ -a} =
      {ω | T ω < ⊤ ∧ a ≤ stoppedValue (globalLLR prob S R (A.erase i) A) T ω} by
    ext ω; change (T ω < ⊤ ∧ localLLR prob S R i (T ω).untopA ω ≤ -a) ↔
      (T ω < ⊤ ∧ a ≤ globalLLR prob S R (A.erase i) A (T ω).untopA ω)
    rw [globalLLR_swap, globalLLR_erase_self prob S R hi, le_neg]]
  exact measureReal_stoppedValue_globalLLR_ge_le_exp_neg prob S hR hA (A.erase i) hT a

/-- For `i ∈ A` and `j ∉ A`, `exp(Λ_{ji}^R(n))` has expectation `1` under `P_A`. -/
theorem lintegral_exp_pairLLR_eq_one {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    {i j : Fin prob.M} (hi : i ∈ A) (hj : j ∉ A) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (pairLLR prob S R j i n ω)) ∂(S.meas A) = 1 := by
  simpa [show globalLLR prob S R (insert j (A.erase i)) A n = pairLLR prob S R j i n by
    ext ω; rw [globalLLR_swap, globalLLR_swap_single prob S R hi hj, pairLLR_def]; ring] using
    lintegral_exp_globalLLR_eq_one prob S hR hA (insert j (A.erase i)) n

/-- Stopped test-martingale bound for `exp(Λ_{ji}^R(T))` when `i ∈ A` and `j ∉ A`. -/
theorem setLIntegral_stoppedValue_exp_pairLLR_le_one {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) {i j : Fin prob.M} (hi : i ∈ A) (hj : j ∉ A)
    {T : Ω → WithTop ℕ} {E : Set Ω} (hsub : E ⊆ {ω | T ω < ⊤})
    (hE : ∀ n : ℕ, MeasurableSet[samplingSigma prob S R n] (E ∩ {ω | T ω = n})) :
    ∫⁻ ω in E, ENNReal.ofReal (Real.exp (stoppedValue (pairLLR prob S R j i) T ω)) ∂(S.meas A) ≤
      1 := by
  simpa [show globalLLR prob S R (insert j (A.erase i)) A = pairLLR prob S R j i by
    ext n ω; rw [globalLLR_swap, globalLLR_swap_single prob S R hi hj, pairLLR_def]; ring] using
    setLIntegral_stoppedValue_exp_globalLLR_le_one prob S hR hA (insert j (A.erase i)) hsub hE

/-- For `i ∈ A` and `j ∉ A`, `P_A(T < ⊤, Λ_{ji}^R(T) ≥ c) ≤ exp(-c)`. -/
theorem measureReal_stoppedValue_pairLLR_ge_le_exp_neg {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) {i j : Fin prob.M} (hi : i ∈ A) (hj : j ∉ A)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime (samplingFiltration prob S R hR) T) (c : ℝ) :
    (S.meas A).real {ω | T ω < ⊤ ∧ c ≤ stoppedValue (pairLLR prob S R j i) T ω} ≤
      Real.exp (-c) := by
  simpa [show globalLLR prob S R (insert j (A.erase i)) A = pairLLR prob S R j i by
    ext n ω; rw [globalLLR_swap, globalLLR_swap_single prob S R hi hj, pairLLR_def]; ring] using
    measureReal_stoppedValue_globalLLR_ge_le_exp_neg prob S hR hA (insert j (A.erase i)) hT c

end ChangeOfMeasure

end Papers.arxiv_2111_09989
