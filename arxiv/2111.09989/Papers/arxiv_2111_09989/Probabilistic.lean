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

public import Papers.arxiv_2111_09989.Consistency

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic, Bernoulli, and Chernoff Sampling Rules (Section 4)

Formalizes the definitions, conditional expectation identities, concrete constructions,
hypersimplex decomposition, and Proposition 4.1 for probabilistic, Bernoulli, and Chernoff
sampling rules from Aristomenis Tsopelakos and Georgios Fellouris, *Sequential anomaly detection
under sampling constraints* (`arXiv:2111.09989`), under standard Lean axioms. Exponential
consistency of probabilistic rules (Theorem 4.1 and Appendix B) is proved in `ProbabilisticCons`.

## Main declarations

* **Probabilistic, Bernoulli, and Chernoff rules**: `IsProbabilisticRule`, `samplingMarginal`,
  `bernoulliKernel`, `IsBernoulliRule`, `IsChernoffRule`, conditional expectation identities
  (`condExp_indicator_eq_of_isProbabilisticRule`,
  `condExp_indicator_mem_eq_of_isProbabilisticRule`, `condExp_card_eq_of_isProbabilisticRule`),
  and Bernoulli marginal identities (`samplingMarginal_bernoulliKernel`).
* **Proposition 4.1**:
  `proposition_4_1`, `satisfiesCondSamplingConstraint_of_isProbabilisticRule`,
  `satisfiesSamplingConstraint_of_isProbabilisticRule`.
* **Concrete constructions & hypersimplex decomposition**: `decisionRandRule`,
  `probabilisticRule`, `isProbabilisticRule_probabilisticRule`, `bernoulliRule`,
  `isBernoulliRule_bernoulliRule`, `exists_fixedSize_dist_with_marginals`,
  `exists_fixedSize_dist_ge_marginals`, `exists_chernoffRule`, `exists_chernoffRule_exact`, and
  specializations on `canonicalSpace`.

## Source correspondence

* `arxiv.tex`:
  - Section 4 (`\label{sec:probabilistic}`, lines 367–417): equations `\eqref{q}`, `\eqref{c}`,
    `\eqref{bernoulli}`, `\eqref{bern_1}`, and Proposition 4.1.
  - Section 5.6 (`\label{subsec:chernoff}`, lines 819–828): equation `\eqref{chernoff}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_09989

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

attribute [local instance] AnomalyProblem.isProb_null AnomalyProblem.isProb_anom
/-! ### Probabilistic, Bernoulli, and Chernoff sampling rules -/

section ProbabilisticDefs

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

/-- Marginal sampling probability `c_i^R(D) = ∑_{B : i ∈ B} q^R(B; D)` (`\eqref{c}`). -/
def samplingMarginal {M : ℕ} (q : Finset (Fin M) → Finset (Fin M) → ℝ)
    (D : Finset (Fin M)) (i : Fin M) : ℝ :=
  ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin M) ↦ i ∈ B), q B D

/-- Definitional unfolding of `samplingMarginal`. -/
theorem samplingMarginal_def {M : ℕ} (q : Finset (Fin M) → Finset (Fin M) → ℝ)
    (D : Finset (Fin M)) (i : Fin M) :
    samplingMarginal q D i =
      ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin M) ↦ i ∈ B), q B D := by rfl

/-- Nonnegativity of `samplingMarginal` for nonnegative kernels. -/
theorem samplingMarginal_nonneg {M : ℕ} {q : Finset (Fin M) → Finset (Fin M) → ℝ}
    {D : Finset (Fin M)} (hq : ∀ B, 0 ≤ q B D) (i : Fin M) :
    0 ≤ samplingMarginal q D i :=
  Finset.sum_nonneg fun B _ ↦ hq B

/-- Upper bound `samplingMarginal q D i ≤ 1` for probability kernels. -/
theorem samplingMarginal_le_one {M : ℕ} {q : Finset (Fin M) → Finset (Fin M) → ℝ}
    {D : Finset (Fin M)} (hq : ∀ B, 0 ≤ q B D) (hsum : ∑ B : Finset (Fin M), q B D = 1)
    (i : Fin M) : samplingMarginal q D i ≤ 1 := by
  rw [samplingMarginal_def, ← hsum]
  exact Finset.sum_le_univ_sum_of_nonneg hq

/-- Sum of marginals equals expected subset cardinality:
`∑ i, c_i(D) = ∑ B, |B| * q(B; D)`. -/
theorem sum_samplingMarginal_eq_sum_card {M : ℕ}
    (q : Finset (Fin M) → Finset (Fin M) → ℝ) (D : Finset (Fin M)) :
    ∑ i : Fin M, samplingMarginal q D i =
      ∑ B : Finset (Fin M), (B.card : ℝ) * q B D := by
  simp_rw [samplingMarginal_def, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [← Finset.sum_filter, show Finset.univ.filter (fun i : Fin M ↦ i ∈ B) = B by ext i; simp,
    Finset.sum_const, nsmul_eq_mul]

/-- A sampling rule `R` is probabilistic with transition kernel `q` (`\eqref{q}`) if `R` is a
valid sampling rule, `q (·; D)` is a probability mass function on `2^{[M]}` for every admissible
`D`, and for every admissible `A, D`, step `n`, subset `B`, and `ℱ_n^R`-measurable event `E`,
`P_A(E ∩ {Δ_n^R = D} ∩ {R(n+1) = B}) = q(B; D) * P_A(E ∩ {Δ_n^R = D})`. -/
def IsProbabilisticRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M))
    (q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ) : Prop :=
  IsSamplingRule prob S R ∧
  (∀ D ∈ prob.admissibleSets, ∀ B : Finset (Fin prob.M), 0 ≤ q B D) ∧
  (∀ D ∈ prob.admissibleSets, ∑ B : Finset (Fin prob.M), q B D = 1) ∧
  ∀ A ∈ prob.admissibleSets, ∀ n : ℕ, ∀ B : Finset (Fin prob.M),
    ∀ D ∈ prob.admissibleSets, ∀ E : Set Ω, MeasurableSet[samplingSigma prob S R n] E →
      (S.meas A).real (E ∩ {ω | paperDecisionRule prob S R n ω = D} ∩ {ω | R (n + 1) ω = B}) =
        q B D * (S.meas A).real (E ∩ {ω | paperDecisionRule prob S R n ω = D})

/-- Definitional unfolding of `IsProbabilisticRule`. -/
theorem isProbabilisticRule_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M))
    (q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ) :
    IsProbabilisticRule prob S R q =
      (IsSamplingRule prob S R ∧
        (∀ D ∈ prob.admissibleSets, ∀ B : Finset (Fin prob.M), 0 ≤ q B D) ∧
        (∀ D ∈ prob.admissibleSets, ∑ B : Finset (Fin prob.M), q B D = 1) ∧
        ∀ A ∈ prob.admissibleSets, ∀ n : ℕ, ∀ B : Finset (Fin prob.M),
          ∀ D ∈ prob.admissibleSets, ∀ E : Set Ω, MeasurableSet[samplingSigma prob S R n] E →
            (S.meas A).real
                (E ∩ {ω | paperDecisionRule prob S R n ω = D} ∩ {ω | R (n + 1) ω = B}) =
              q B D * (S.meas A).real (E ∩ {ω | paperDecisionRule prob S R n ω = D})) := by rfl

/-- Every probabilistic rule is a valid sampling rule. -/
theorem IsProbabilisticRule.isSamplingRule {prob : AnomalyProblem 𝕊} {S : AnomalySpace prob Ω}
    {R : ℕ → Ω → Finset (Fin prob.M)} {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (h : IsProbabilisticRule prob S R q) : IsSamplingRule prob S R := h.1

/-- Nonnegativity of `q B D` for a probabilistic rule. -/
theorem IsProbabilisticRule.nonneg {prob : AnomalyProblem 𝕊} {S : AnomalySpace prob Ω}
    {R : ℕ → Ω → Finset (Fin prob.M)} {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (h : IsProbabilisticRule prob S R q) {D : Finset (Fin prob.M)}
    (hD : D ∈ prob.admissibleSets) (B : Finset (Fin prob.M)) : 0 ≤ q B D := h.2.1 D hD B

/-- Normalization `∑ B, q B D = 1` for a probabilistic rule. -/
theorem IsProbabilisticRule.sum_eq_one {prob : AnomalyProblem 𝕊} {S : AnomalySpace prob Ω}
    {R : ℕ → Ω → Finset (Fin prob.M)} {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (h : IsProbabilisticRule prob S R q) {D : Finset (Fin prob.M)}
    (hD : D ∈ prob.admissibleSets) : ∑ B : Finset (Fin prob.M), q B D = 1 := h.2.2.1 D hD

/-- Finite set of all admissible anomalous-source subsets `𝒫_{l, u}`. -/
def admissibleFinset (prob : AnomalyProblem 𝕊) :
    Finset (Finset (Fin prob.M)) :=
  Finset.univ.filter fun A : Finset (Fin prob.M) ↦ prob.l ≤ A.card ∧ A.card ≤ prob.u

/-- Membership in `admissibleFinset` agrees with `prob.admissibleSets`. -/
@[simp]
theorem mem_admissibleFinset_iff (prob : AnomalyProblem 𝕊)
    (A : Finset (Fin prob.M)) : A ∈ admissibleFinset prob ↔ A ∈ prob.admissibleSets := by
  simp [admissibleFinset, AnomalyProblem.mem_admissibleSets_iff]

/-- `admissibleFinset prob` is nonempty. -/
theorem nonempty_admissibleFinset (prob : AnomalyProblem 𝕊) :
    (admissibleFinset prob).Nonempty := by
  obtain ⟨A, hA⟩ := prob.nonempty_admissibleSets
  exact ⟨A, (mem_admissibleFinset_iff prob A).mpr hA⟩

/-- Set-integral form of `\eqref{q}`: integrating `1_{R(n+1) = B}` over `E ∩ {Δ_n^R = D}` gives
`q(B; D) * P_A(E ∩ {Δ_n^R = D})`. -/
theorem setIntegral_indicator_eq_of_isProbabilisticRule {prob : AnomalyProblem 𝕊}
    {S : AnomalySpace prob Ω} {R : ℕ → Ω → Finset (Fin prob.M)}
    {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (n : ℕ) (B : Finset (Fin prob.M))
    {D : Finset (Fin prob.M)} (hD : D ∈ prob.admissibleSets)
    {E : Set Ω} (hE : MeasurableSet[samplingSigma prob S R n] E) :
    ∫ ω in E ∩ {ω | paperDecisionRule prob S R n ω = D},
      ({ω' | R (n + 1) ω' = B}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂(S.meas A) =
      q B D * (S.meas A).real (E ∩ {ω | paperDecisionRule prob S R n ω = D}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hBm : MeasurableSet {ω | R (n + 1) ω = B} :=
    preObsSigma_le prob S hprob.isSamplingRule n _
      ((hprob.isSamplingRule n) (MeasurableSet.of_discrete (s := {B})))
  rw [integral_indicator hBm, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply hBm, Set.inter_comm, ← measureReal_def]
  exact hprob.2.2.2 A hA n B D hD E hE

/-- Conditional expectation form of `\eqref{q}`:
`E_A[1_{R(n+1) = B} | ℱ_n^R] = q(B; Δ_n^R)` almost surely. -/
theorem condExp_indicator_eq_of_isProbabilisticRule {prob : AnomalyProblem 𝕊}
    {S : AnomalySpace prob Ω} {R : ℕ → Ω → Finset (Fin prob.M)}
    {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (n : ℕ) (B : Finset (Fin prob.M)) :
    (S.meas A)[{ω | R (n + 1) ω = B}.indicator (fun _ ↦ (1 : ℝ)) | samplingSigma prob S R n]
      =ᵐ[S.meas A] fun ω ↦ q B (paperDecisionRule prob S R n ω) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hm_le := samplingSigma_le prob S hprob.isSamplingRule n
  have hBm : MeasurableSet {ω | R (n + 1) ω = B} :=
    preObsSigma_le prob S hprob.isSamplingRule n _
      ((hprob.isSamplingRule n) (MeasurableSet.of_discrete (s := {B})))
  have hInd_int : Integrable ({ω | R (n + 1) ω = B}.indicator (fun _ ↦ (1 : ℝ))) (S.meas A) :=
    (integrable_const (1 : ℝ)).indicator hBm
  have hg_m : Measurable[samplingSigma prob S R n] (fun ω ↦ q B (paperDecisionRule prob S R n ω)) :=
    (Measurable.of_discrete (f := fun D ↦ q B D)).comp (measurable_paperDecisionRule prob S R n)
  have hg_int : Integrable (fun ω ↦ q B (paperDecisionRule prob S R n ω)) (S.meas A) := by
    refine Integrable.of_bound
      (hg_m.mono hm_le le_rfl).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    have hD := paperDecisionRule_mem_admissibleSets prob S R n ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hprob.nonneg hD B)]
    calc q B (paperDecisionRule prob S R n ω)
        ≤ ∑ B' : Finset (Fin prob.M), q B' (paperDecisionRule prob S R n ω) :=
          Finset.single_le_sum (fun B' _ ↦ hprob.nonneg hD B') (Finset.mem_univ B)
      _ = 1 := hprob.sum_eq_one hD
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le hInd_int
    (fun s _ _ ↦ hg_int.integrableOn) (fun E hE _ ↦ ?_)
    hg_m.stronglyMeasurable.aestronglyMeasurable).symm
  have hpart : E = ⋃ D ∈ admissibleFinset prob, E ∩ {ω | paperDecisionRule prob S R n ω = D} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_admissibleFinset_iff]
    exact ⟨fun hω ↦ ⟨paperDecisionRule prob S R n ω,
        paperDecisionRule_mem_admissibleSets prob S R n ω, hω, rfl⟩,
      fun ⟨_, _, hω, _⟩ ↦ hω⟩
  have hdisj : Set.PairwiseDisjoint (↑(admissibleFinset prob) : Set (Finset (Fin prob.M)))
      (fun D ↦ E ∩ {ω | paperDecisionRule prob S R n ω = D}) := by
    intro D₁ _ D₂ _ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  have hDm : ∀ D ∈ admissibleFinset prob,
      MeasurableSet (E ∩ {ω | paperDecisionRule prob S R n ω = D}) := fun D _ ↦
    (hm_le _ hE).inter (hm_le _ ((measurable_paperDecisionRule prob S R n)
      (MeasurableSet.of_discrete (s := {D}))))
  conv_lhs => rw [hpart]
  conv_rhs => rw [hpart]
  rw [integral_biUnion_finset (admissibleFinset prob) hDm hdisj (fun _ _ ↦ hg_int.integrableOn),
    integral_biUnion_finset (admissibleFinset prob) hDm hdisj (fun _ _ ↦ hInd_int.integrableOn)]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  have hD' : D ∈ prob.admissibleSets := (mem_admissibleFinset_iff prob D).mp hD
  rw [setIntegral_indicator_eq_of_isProbabilisticRule hprob hA n B hD' hE]
  have hcongr : Set.EqOn (fun ω ↦ q B (paperDecisionRule prob S R n ω)) (fun _ ↦ q B D)
      (E ∩ {ω | paperDecisionRule prob S R n ω = D}) := fun ω hω ↦ congrArg (q B) hω.2
  rw [setIntegral_congr_fun (hDm D hD) hcongr, setIntegral_const, smul_eq_mul, mul_comm]

/-- Marginal conditional probability identity (`\eqref{c}`):
`P_A(E ∩ {Δ_n^R = D} ∩ {i ∈ R(n+1)}) = c_i(D) * P_A(E ∩ {Δ_n^R = D})`. -/
theorem measureReal_inter_mem_eq_of_isProbabilisticRule {prob : AnomalyProblem 𝕊}
    {S : AnomalySpace prob Ω} {R : ℕ → Ω → Finset (Fin prob.M)}
    {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (n : ℕ) (i : Fin prob.M)
    {D : Finset (Fin prob.M)} (hD : D ∈ prob.admissibleSets)
    {E : Set Ω} (hE : MeasurableSet[samplingSigma prob S R n] E) :
    (S.meas A).real (E ∩ {ω | paperDecisionRule prob S R n ω = D} ∩ {ω | i ∈ R (n + 1) ω}) =
      samplingMarginal q D i * (S.meas A).real (E ∩ {ω | paperDecisionRule prob S R n ω = D}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  let sB := Finset.univ.filter (fun B : Finset (Fin prob.M) ↦ i ∈ B)
  have hEq : E ∩ {ω | paperDecisionRule prob S R n ω = D} ∩ {ω | i ∈ R (n + 1) ω} =
      ⋃ B ∈ sB, E ∩ {ω | paperDecisionRule prob S R n ω = D} ∩ {ω | R (n + 1) ω = B} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, sB, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨h1, h2⟩, hi⟩ ↦ ⟨R (n + 1) ω, hi, ⟨h1, h2⟩, rfl⟩,
      fun ⟨B, hiB, ⟨h1, h2⟩, hRB⟩ ↦ ⟨⟨h1, h2⟩, hRB ▸ hiB⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑sB : Set (Finset (Fin prob.M)))
      (fun B ↦ E ∩ {ω | paperDecisionRule prob S R n ω = D} ∩ {ω | R (n + 1) ω = B}) := by
    intro B₁ _ B₂ _ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  have hBm : ∀ B ∈ sB,
      MeasurableSet (E ∩ {ω | paperDecisionRule prob S R n ω = D} ∩ {ω | R (n + 1) ω = B}) := by
    intro B _
    have hm_le := samplingSigma_le prob S hprob.isSamplingRule n
    exact ((hm_le _ hE).inter (hm_le _ ((measurable_paperDecisionRule prob S R n)
      (MeasurableSet.of_discrete (s := {D}))))).inter
      (preObsSigma_le prob S hprob.isSamplingRule n _
        ((hprob.isSamplingRule n) (MeasurableSet.of_discrete (s := {B}))))
  rw [hEq, measureReal_biUnion_finset hdisj hBm, samplingMarginal_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun B _ ↦ hprob.2.2.2 A hA n B D hD E hE

/-- Set-integral marginal identity (`\eqref{c}`). -/
theorem setIntegral_indicator_mem_eq_of_isProbabilisticRule {prob : AnomalyProblem 𝕊}
    {S : AnomalySpace prob Ω} {R : ℕ → Ω → Finset (Fin prob.M)}
    {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (n : ℕ) (i : Fin prob.M)
    {D : Finset (Fin prob.M)} (hD : D ∈ prob.admissibleSets)
    {E : Set Ω} (hE : MeasurableSet[samplingSigma prob S R n] E) :
    ∫ ω in E ∩ {ω | paperDecisionRule prob S R n ω = D},
      ({ω' | i ∈ R (n + 1) ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂(S.meas A) =
      samplingMarginal q D i * (S.meas A).real (E ∩ {ω | paperDecisionRule prob S R n ω = D}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have him : MeasurableSet {ω | i ∈ R (n + 1) ω} :=
    preObsSigma_le prob S hprob.isSamplingRule n _ (hprob.isSamplingRule.measurableSet_mem n i)
  rw [integral_indicator him, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply him, Set.inter_comm, ← measureReal_def]
  exact measureReal_inter_mem_eq_of_isProbabilisticRule hprob hA n i hD hE

/-- Conditional expectation form of `\eqref{c}`:
`E_A[1_{i ∈ R(n+1)} | ℱ_n^R] = c_i(Δ_n^R)` almost surely. -/
theorem condExp_indicator_mem_eq_of_isProbabilisticRule {prob : AnomalyProblem 𝕊}
    {S : AnomalySpace prob Ω} {R : ℕ → Ω → Finset (Fin prob.M)}
    {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (n : ℕ) (i : Fin prob.M) :
    (S.meas A)[{ω | i ∈ R (n + 1) ω}.indicator (fun _ ↦ (1 : ℝ)) | samplingSigma prob S R n]
      =ᵐ[S.meas A] fun ω ↦ samplingMarginal q (paperDecisionRule prob S R n ω) i := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hm_le := samplingSigma_le prob S hprob.isSamplingRule n
  have him : MeasurableSet {ω | i ∈ R (n + 1) ω} :=
    preObsSigma_le prob S hprob.isSamplingRule n _ (hprob.isSamplingRule.measurableSet_mem n i)
  have hInd_int : Integrable ({ω | i ∈ R (n + 1) ω}.indicator (fun _ ↦ (1 : ℝ))) (S.meas A) :=
    (integrable_const (1 : ℝ)).indicator him
  have hg_m : Measurable[samplingSigma prob S R n]
      (fun ω ↦ samplingMarginal q (paperDecisionRule prob S R n ω) i) :=
    (Measurable.of_discrete (f := fun D ↦ samplingMarginal q D i)).comp
      (measurable_paperDecisionRule prob S R n)
  have hg_int : Integrable
      (fun ω ↦ samplingMarginal q (paperDecisionRule prob S R n ω) i) (S.meas A) := by
    refine Integrable.of_bound
      (hg_m.mono hm_le le_rfl).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    have hD := paperDecisionRule_mem_admissibleSets prob S R n ω
    rw [Real.norm_eq_abs, abs_of_nonneg (samplingMarginal_nonneg (hprob.nonneg hD) i)]
    exact samplingMarginal_le_one (hprob.nonneg hD) (hprob.sum_eq_one hD) i
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le hInd_int
    (fun _ _ _ ↦ hg_int.integrableOn) (fun E hE _ ↦ ?_)
    hg_m.stronglyMeasurable.aestronglyMeasurable).symm
  have hpart : E = ⋃ D ∈ admissibleFinset prob, E ∩ {ω | paperDecisionRule prob S R n ω = D} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_admissibleFinset_iff]
    exact ⟨fun hω ↦ ⟨paperDecisionRule prob S R n ω,
        paperDecisionRule_mem_admissibleSets prob S R n ω, hω, rfl⟩,
      fun ⟨_, _, hω, _⟩ ↦ hω⟩
  have hdisj : Set.PairwiseDisjoint (↑(admissibleFinset prob) : Set (Finset (Fin prob.M)))
      (fun D ↦ E ∩ {ω | paperDecisionRule prob S R n ω = D}) := by
    intro D₁ _ D₂ _ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  have hDm : ∀ D ∈ admissibleFinset prob,
      MeasurableSet (E ∩ {ω | paperDecisionRule prob S R n ω = D}) := fun D _ ↦
    (hm_le _ hE).inter (hm_le _ ((measurable_paperDecisionRule prob S R n)
      (MeasurableSet.of_discrete (s := {D}))))
  conv_lhs => rw [hpart]
  conv_rhs => rw [hpart]
  rw [integral_biUnion_finset (admissibleFinset prob) hDm hdisj (fun _ _ ↦ hg_int.integrableOn),
    integral_biUnion_finset (admissibleFinset prob) hDm hdisj (fun _ _ ↦ hInd_int.integrableOn)]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  have hD' : D ∈ prob.admissibleSets := (mem_admissibleFinset_iff prob D).mp hD
  rw [setIntegral_indicator_mem_eq_of_isProbabilisticRule hprob hA n i hD' hE]
  have hcongr : Set.EqOn (fun ω ↦ samplingMarginal q (paperDecisionRule prob S R n ω) i)
      (fun _ ↦ samplingMarginal q D i) (E ∩ {ω | paperDecisionRule prob S R n ω = D}) :=
    fun ω hω ↦ congrArg (fun D' ↦ samplingMarginal q D' i) hω.2
  rw [setIntegral_congr_fun (hDm D hD) hcongr, setIntegral_const, smul_eq_mul, mul_comm]

private lemma condExp_finset_sum' {ι : Type*} {μ : Measure Ω}
    {m : MeasurableSpace Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[μ] fun ω ↦ ∑ i ∈ s, μ[f i | m] ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := integrable_finsetSum s hs
    have h1 : μ[fun ω ↦ f a ω + ∑ i ∈ s, f i ω | m] =ᵐ[μ]
        fun ω ↦ μ[f a | m] ω + μ[fun ω' ↦ ∑ i ∈ s, f i ω' | m] ω :=
      condExp_add ha hsum_int m
    have h2 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert has
    rw [h2]
    filter_upwards [h1, ih hs] with ω hω1 hω2
    rw [hω1, hω2, Finset.sum_insert has]

/-- Conditional expected cardinality identity (proof of Proposition 4.1):
`E_A[|R(n+1)| | ℱ_n^R] = ∑ i, c_i(Δ_n^R)` almost surely. -/
theorem condExp_card_eq_of_isProbabilisticRule {prob : AnomalyProblem 𝕊}
    {S : AnomalySpace prob Ω} {R : ℕ → Ω → Finset (Fin prob.M)}
    {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) (n : ℕ) :
    (S.meas A)[fun ω ↦ ((R (n + 1) ω).card : ℝ) | samplingSigma prob S R n]
      =ᵐ[S.meas A] fun ω ↦ ∑ i : Fin prob.M,
        samplingMarginal q (paperDecisionRule prob S R n ω) i := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hcard_eq : (fun ω ↦ ((R (n + 1) ω).card : ℝ)) =
      fun ω ↦ ∑ i : Fin prob.M, ({ω' | i ∈ R (n + 1) ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) := by
    ext ω
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hint : ∀ i : Fin prob.M,
      Integrable ({ω | i ∈ R (n + 1) ω}.indicator (fun _ ↦ (1 : ℝ))) (S.meas A) := fun i ↦
    (integrable_const (1 : ℝ)).indicator
      (preObsSigma_le prob S hprob.isSamplingRule n _ (hprob.isSamplingRule.measurableSet_mem n i))
  rw [hcard_eq]
  have hsum := condExp_finset_sum' (Finset.univ : Finset (Fin prob.M)) (fun i _ ↦ hint i)
    (m := samplingSigma prob S R n)
  have hstep : (fun ω ↦ ∑ i : Fin prob.M,
      (S.meas A)[{ω' | i ∈ R (n + 1) ω'}.indicator (fun _ ↦ (1 : ℝ)) |
        samplingSigma prob S R n] ω) =ᵐ[S.meas A]
      fun ω ↦ ∑ i : Fin prob.M, samplingMarginal q (paperDecisionRule prob S R n ω) i := by
    have hall : ∀ᵐ ω ∂(S.meas A), ∀ i : Fin prob.M,
        (S.meas A)[{ω' | i ∈ R (n + 1) ω'}.indicator (fun _ ↦ (1 : ℝ)) |
          samplingSigma prob S R n] ω =
          samplingMarginal q (paperDecisionRule prob S R n ω) i :=
      ae_all_iff.mpr fun i ↦ condExp_indicator_mem_eq_of_isProbabilisticRule hprob hA n i
    filter_upwards [hall] with ω hω
    exact Finset.sum_congr rfl fun i _ ↦ hω i
  exact hsum.trans hstep

/-- Bernoulli transition kernel (`\eqref{bernoulli}`):
`q(B; D) = (∏_{i ∈ B} c(D, i)) * (∏_{j ∉ B} (1 - c(D, j)))`. -/
def bernoulliKernel {M : ℕ} (c : Finset (Fin M) → Fin M → ℝ)
    (B D : Finset (Fin M)) : ℝ :=
  (∏ i ∈ B, c D i) * (∏ j ∈ Bᶜ, (1 - c D j))

/-- Definitional unfolding of `bernoulliKernel`. -/
theorem bernoulliKernel_def {M : ℕ} (c : Finset (Fin M) → Fin M → ℝ)
    (B D : Finset (Fin M)) :
    bernoulliKernel c B D = (∏ i ∈ B, c D i) * (∏ j ∈ Bᶜ, (1 - c D j)) := by rfl

/-- Nonnegativity of `bernoulliKernel` when all marginal probabilities lie in `[0, 1]`. -/
theorem bernoulliKernel_nonneg {M : ℕ} {c : Finset (Fin M) → Fin M → ℝ}
    {D : Finset (Fin M)} (hc : ∀ i, c D i ∈ Set.Icc (0 : ℝ) 1) (B : Finset (Fin M)) :
    0 ≤ bernoulliKernel c B D :=
  mul_nonneg (Finset.prod_nonneg fun i _ ↦ (hc i).1)
    (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hc j).2)

private lemma sum_prod_ite_eq_prod_add {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ℝ) :
    ∑ B ∈ s.powerset, (∏ i ∈ B, f i) * (∏ j ∈ s \ B, g j) = ∏ i ∈ s, (f i + g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ B ∈ s.powerset, (∏ i ∈ B, f i) * (∏ j ∈ insert a s \ B, g j) =
          g a * ∑ B ∈ s.powerset, (∏ i ∈ B, f i) * (∏ j ∈ s \ B, g j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB ↦ ?_
        have haB : a ∉ B := fun h ↦ ha (Finset.mem_powerset.mp hB h)
        have hsd : insert a s \ B = insert a (s \ B) := Finset.insert_sdiff_of_notMem s haB
        have ha' : a ∉ s \ B := fun h ↦ ha (Finset.mem_sdiff.mp h).1
        rw [hsd, Finset.prod_insert ha']; ring
      have h2 : ∑ B ∈ s.powerset.image (insert a),
            (∏ i ∈ B, f i) * (∏ j ∈ insert a s \ B, g j) =
          f a * ∑ B ∈ s.powerset, (∏ i ∈ B, f i) * (∏ j ∈ s \ B, g j) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun B hB ↦ ?_
          have haB : a ∉ B := fun h ↦ ha (Finset.mem_powerset.mp hB h)
          have hsd : insert a s \ insert a B = s \ B := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx, hnot⟩
              · exact absurd (Or.inl rfl) hnot
              · exact ⟨hx, fun h ↦ hnot (Or.inr h)⟩
            · rintro ⟨hx, hnot⟩
              refine ⟨Or.inr hx, fun h ↦ ?_⟩
              rcases h with rfl | hB'
              · exact ha hx
              · exact hnot hB'
          rw [Finset.prod_insert haB, hsd]; ring
        · intro B₁ hB₁ B₂ hB₂ heq
          have ha₁ : a ∉ B₁ := fun h ↦ ha (Finset.mem_powerset.mp hB₁ h)
          have ha₂ : a ∉ B₂ := fun h ↦ ha (Finset.mem_powerset.mp hB₂ h)
          have := congrArg (fun t ↦ t.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      rw [h1, h2, ih]; ring
    · rw [Finset.disjoint_left]
      intro B hB hBim
      rcases Finset.mem_image.mp hBim with ⟨B', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hB (Finset.mem_insert_self a B'))

/-- `bernoulliKernel c · D` sums to `1` over all subsets `B ⊆ [M]`. -/
theorem sum_bernoulliKernel {M : ℕ} (c : Finset (Fin M) → Fin M → ℝ) (D : Finset (Fin M)) :
    ∑ B : Finset (Fin M), bernoulliKernel c B D = 1 := by
  have hpow :
      (Finset.univ : Finset (Finset (Fin M))) = (Finset.univ : Finset (Fin M)).powerset := by
    ext B; simp
  rw [hpow]
  have hcongr : ∑ B ∈ (Finset.univ : Finset (Fin M)).powerset, bernoulliKernel c B D =
      ∑ B ∈ (Finset.univ : Finset (Fin M)).powerset,
        (∏ i ∈ B, c D i) * (∏ j ∈ Finset.univ \ B, (1 - c D j)) :=
    Finset.sum_congr rfl fun B _ ↦ by
      rw [bernoulliKernel_def, Finset.compl_eq_univ_sdiff]
  rw [hcongr, sum_prod_ite_eq_prod_add]
  simp

/-- The marginal of `bernoulliKernel c` at source `i` equals `c D i` (`\eqref{bernoulli}`). -/
theorem samplingMarginal_bernoulliKernel {M : ℕ} (c : Finset (Fin M) → Fin M → ℝ)
    (D : Finset (Fin M)) (i : Fin M) :
    samplingMarginal (bernoulliKernel c) D i = c D i := by
  rw [samplingMarginal_def]
  let s : Finset (Fin M) := Finset.univ.erase i
  have his : i ∉ s := Finset.notMem_erase i Finset.univ
  have hfilt :
      Finset.univ.filter (fun B : Finset (Fin M) ↦ i ∈ B) = s.powerset.image (insert i) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_powerset, s]
    refine ⟨fun hiB ↦ ⟨B.erase i, fun x hx ↦ Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩, Finset.insert_erase hiB⟩,
      fun ⟨B', _, hB⟩ ↦ hB ▸ Finset.mem_insert_self i B'⟩
  rw [hfilt, Finset.sum_image]
  · have hcongr : ∑ B' ∈ s.powerset, bernoulliKernel c (insert i B') D =
        c D i * ∑ B' ∈ s.powerset, (∏ k ∈ B', c D k) * (∏ j ∈ s \ B', (1 - c D j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B' hB' ↦ ?_
      have hiB' : i ∉ B' := fun h ↦ his (Finset.mem_powerset.mp hB' h)
      have hcompl : (insert i B')ᶜ = s \ B' := by
        ext x; simp [s, Finset.mem_sdiff, Finset.mem_erase]
      rw [bernoulliKernel_def, Finset.prod_insert hiB', hcompl]; ring
    rw [hcongr, sum_prod_ite_eq_prod_add]
    simp
  · intro B₁ hB₁ B₂ hB₂ heq
    have hi₁ : i ∉ B₁ := fun h ↦ his (Finset.mem_powerset.mp hB₁ h)
    have hi₂ : i ∉ B₂ := fun h ↦ his (Finset.mem_powerset.mp hB₂ h)
    have := congrArg (fun t ↦ t.erase i) heq
    simpa [Finset.erase_insert hi₁, Finset.erase_insert hi₂] using this

/-- A sampling rule `R` is Bernoulli with marginal probabilities `c` (`\eqref{bernoulli}`) if it
is probabilistic with kernel `bernoulliKernel c` and `c D i ∈ [0, 1]` for all admissible `D`. -/
def IsBernoulliRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (c : Finset (Fin prob.M) → Fin prob.M → ℝ) : Prop :=
  (∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M, c D i ∈ Set.Icc (0 : ℝ) 1) ∧
  IsProbabilisticRule prob S R (bernoulliKernel c)

/-- Definitional unfolding of `IsBernoulliRule`. -/
theorem isBernoulliRule_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M)) (c : Finset (Fin prob.M) → Fin prob.M → ℝ) :
    IsBernoulliRule prob S R c =
      ((∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M, c D i ∈ Set.Icc (0 : ℝ) 1) ∧
        IsProbabilisticRule prob S R (bernoulliKernel c)) := by rfl

/-- A probabilistic sampling rule `R` with kernel `q` is a Chernoff rule with budget `K`
(`\eqref{chernoff}`) if `q(B; D) = 0` whenever `|B| ≠ K`. -/
def IsChernoffRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M))
    (q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ) (K : ℝ) : Prop :=
  IsProbabilisticRule prob S R q ∧
  ∀ D ∈ prob.admissibleSets, ∀ B : Finset (Fin prob.M), (B.card : ℝ) ≠ K → q B D = 0

/-- Definitional unfolding of `IsChernoffRule`. -/
theorem isChernoffRule_def (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (R : ℕ → Ω → Finset (Fin prob.M))
    (q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ) (K : ℝ) :
    IsChernoffRule prob S R q K =
      (IsProbabilisticRule prob S R q ∧
        ∀ D ∈ prob.admissibleSets, ∀ B : Finset (Fin prob.M), (B.card : ℝ) ≠ K → q B D = 0) :=
  by rfl

/-- For any Chernoff rule with parameter `K`, the sum of marginals equals `K` on every
admissible `D`. -/
theorem sum_samplingMarginal_of_isChernoffRule {prob : AnomalyProblem 𝕊}
    {S : AnomalySpace prob Ω} {R : ℕ → Ω → Finset (Fin prob.M)}
    {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ} {K : ℝ}
    (hC : IsChernoffRule prob S R q K) {D : Finset (Fin prob.M)}
    (hD : D ∈ prob.admissibleSets) :
    ∑ i : Fin prob.M, samplingMarginal q D i = K := by
  rw [sum_samplingMarginal_eq_sum_card]
  have hcongr : ∑ B : Finset (Fin prob.M), (B.card : ℝ) * q B D =
      ∑ B : Finset (Fin prob.M), K * q B D := by
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    by_cases hBK : (B.card : ℝ) = K
    · rw [hBK]
    · rw [hC.2 D hD B hBK, mul_zero, mul_zero]
  rw [hcongr, ← Finset.mul_sum, hC.1.sum_eq_one hD, mul_one]

end ProbabilisticDefs

/-! ### Proposition 4.1: Sampling constraint for probabilistic rules -/

section Proposition41

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

/-- **Proposition 4.1** (`\label{prop:prob_samp_constraint}`, conditional constraint
`\eqref{samp_const_0}`): if `R` is a probabilistic sampling rule whose marginal probabilities
satisfy `∑ i, c_i(D) ≤ K` for every admissible `D`, then `R` satisfies the conditional sampling
constraint for every stopping rule `T`. -/
theorem satisfiesCondSamplingConstraint_of_isProbabilisticRule (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)}
    {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {K : ℝ}
    (hK : ∀ D ∈ prob.admissibleSets, ∑ i : Fin prob.M, samplingMarginal q D i ≤ K)
    (T : Ω → WithTop ℕ) :
    SatisfiesCondSamplingConstraint prob S R T K := by
  intro A hA n
  filter_upwards [condExp_card_eq_of_isProbabilisticRule hprob hA n] with ω hω _
  rw [hω]
  exact hK _ (paperDecisionRule_mem_admissibleSets prob S R n ω)

/-- **Proposition 4.1** (`\label{prop:prob_samp_constraint}`, global constraint
`\eqref{samp_const}`): under the budget condition `∑ i, c_i(D) ≤ K`, a probabilistic sampling
rule satisfies the expected sampling constraint for every valid stopping rule `T`. -/
theorem satisfiesSamplingConstraint_of_isProbabilisticRule (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)}
    {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {K : ℝ}
    (hK : ∀ D ∈ prob.admissibleSets, ∑ i : Fin prob.M, samplingMarginal q D i ≤ K)
    {T : Ω → WithTop ℕ} (hT : IsStoppingRule prob S R hprob.isSamplingRule T) :
    SatisfiesSamplingConstraint prob S R T K :=
  satisfiesSamplingConstraint_of_cond prob S hprob.isSamplingRule hT
    (satisfiesCondSamplingConstraint_of_isProbabilisticRule prob S hprob hK T)

/-- Combined statement of Proposition 4.1: both the
conditional and global sampling constraints hold for every stopping rule `T`. -/
theorem proposition_4_1 (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hprob : IsProbabilisticRule prob S R q) {K : ℝ}
    (hK : ∀ D ∈ prob.admissibleSets, ∑ i : Fin prob.M, samplingMarginal q D i ≤ K)
    {T : Ω → WithTop ℕ} (hT : IsStoppingRule prob S R hprob.isSamplingRule T) :
    SatisfiesCondSamplingConstraint prob S R T K ∧
      SatisfiesSamplingConstraint prob S R T K :=
  ⟨satisfiesCondSamplingConstraint_of_isProbabilisticRule prob S hprob hK T,
   satisfiesSamplingConstraint_of_isProbabilisticRule prob S hprob hK hT⟩

end Proposition41

/-! ### Concrete constructions of probabilistic and Bernoulli sampling rules -/

section ConcreteConstructions

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

private lemma paperDecisionRule_congr_upto (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R₁ R₂ : ℕ → Ω → Finset (Fin prob.M)} {n : ℕ}
    (h : ∀ m ≤ n, R₁ m = R₂ m) (ω : Ω) :
    paperDecisionRule prob S R₁ n ω = paperDecisionRule prob S R₂ n ω := by
  rw [paperDecisionRule_def, paperDecisionRule_def]
  congr 1; funext i
  rw [localLLR_def, localLLR_def]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [h m (Finset.mem_Icc.mp hm).2]

/-- General recursive sampling rule whose step-`n + 1` choice is `F (Δ_n^R) (Z(n + 1))`. -/
noncomputable def decisionRandRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (F : Finset (Fin prob.M) → (Fin (prob.M + 1) → ℝ) → Finset (Fin prob.M)) :
    ℕ → Ω → Finset (Fin prob.M)
  | 0 => fun _ ↦ ∅
  | n + 1 => fun ω ↦
      let Rprev : ℕ → Ω → Finset (Fin prob.M) := fun m ↦
        if _ : m < n + 1 then decisionRandRule prob S F m else fun _ ↦ ∅
      F (paperDecisionRule prob S Rprev n ω) (fun k ↦ S.rand (n + 1) k ω)

/-- Step-`n + 1` equation for `decisionRandRule`. -/
theorem decisionRandRule_succ (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (F : Finset (Fin prob.M) → (Fin (prob.M + 1) → ℝ) → Finset (Fin prob.M)) (n : ℕ) (ω : Ω) :
    decisionRandRule prob S F (n + 1) ω =
      F (paperDecisionRule prob S (decisionRandRule prob S F) n ω)
        (fun k ↦ S.rand (n + 1) k ω) := by
  rw [decisionRandRule]
  dsimp only
  congr 1
  refine paperDecisionRule_congr_upto prob S (fun m hm ↦ ?_) ω
  simp [Nat.lt_succ_of_le hm]

/-- If `F D` is measurable for every `D`, then `decisionRandRule prob S F` is a valid sampling
rule. -/
theorem isSamplingRule_decisionRandRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {F : Finset (Fin prob.M) → (Fin (prob.M + 1) → ℝ) → Finset (Fin prob.M)}
    (hF : ∀ D, Measurable (F D)) :
    IsSamplingRule prob S (decisionRandRule prob S F) := by
  intro n s _
  let R := decisionRandRule prob S F
  have hZ : Measurable[preObsSigma prob S R n] (fun ω k ↦ S.rand (n + 1) k ω) := by
    refine (@measurable_pi_iff Ω (Fin (prob.M + 1)) (fun _ ↦ ℝ)
      (preObsSigma prob S R n) _ _).mpr fun k ↦ ?_
    rw [preObsSigma_def]
    exact Measurable.of_comap_le <|
      (le_iSup (fun k' ↦ MeasurableSpace.comap (S.rand (n + 1) k') inferInstance) k).trans
        le_sup_right
  have heq : R (n + 1) ⁻¹' s =
      ⋃ D : Finset (Fin prob.M),
        {ω | paperDecisionRule prob S R n ω = D} ∩
          (fun ω k ↦ S.rand (n + 1) k ω) ⁻¹' (F D ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, R,
      decisionRandRule_succ]
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨D, hD, h⟩ ↦ hD ▸ h⟩
  rw [show decisionRandRule prob S F (n + 1) ⁻¹' s = R (n + 1) ⁻¹' s from rfl, heq]
  refine MeasurableSet.iUnion fun D ↦ ?_
  have hDm : MeasurableSet[preObsSigma prob S R n] {ω | paperDecisionRule prob S R n ω = D} :=
    samplingSigma_le_preObsSigma prob S R n _
      ((measurable_paperDecisionRule prob S R n) (measurableSet_singleton D))
  exact hDm.inter (hZ (hF D (MeasurableSet.of_discrete)))

/-- If `F D (Z(n + 1))` has distribution `q (·; D)` under `P_A`, then `decisionRandRule prob S F`
is a probabilistic sampling rule with kernel `q`. -/
theorem isProbabilisticRule_decisionRandRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {F : Finset (Fin prob.M) → (Fin (prob.M + 1) → ℝ) → Finset (Fin prob.M)}
    {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hF : ∀ D, Measurable (F D))
    (hq_nn : ∀ D ∈ prob.admissibleSets, ∀ B, 0 ≤ q B D)
    (hq_sum : ∀ D ∈ prob.admissibleSets, ∑ B : Finset (Fin prob.M), q B D = 1)
    (hlaw : ∀ A ∈ prob.admissibleSets, ∀ n : ℕ, ∀ D ∈ prob.admissibleSets,
      ∀ B : Finset (Fin prob.M),
        (S.meas A).real {ω | F D (fun k ↦ S.rand (n + 1) k ω) = B} = q B D) :
    IsProbabilisticRule prob S (decisionRandRule prob S F) q := by
  let R := decisionRandRule prob S F
  have hR : IsSamplingRule prob S R := isSamplingRule_decisionRandRule prob S hF
  refine ⟨hR, hq_nn, hq_sum, fun A hA n B D hD E hE ↦ ?_⟩
  have hED_m : MeasurableSet[samplingSigma prob S R n]
      (E ∩ {ω | paperDecisionRule prob S R n ω = D}) :=
    hE.inter ((measurable_paperDecisionRule prob S R n) (measurableSet_singleton D))
  have hZ_m : MeasurableSet[MeasurableSpace.comap (fun ω k ↦ S.rand (n + 1) k ω) inferInstance]
      {ω | F D (fun k ↦ S.rand (n + 1) k ω) = B} :=
    ⟨F D ⁻¹' {B}, hF D (measurableSet_singleton B), rfl⟩
  have hind := indep_rand_samplingSigma prob S hR hA n
  have heq : E ∩ {ω | paperDecisionRule prob S R n ω = D} ∩ {ω | R (n + 1) ω = B} =
      (E ∩ {ω | paperDecisionRule prob S R n ω = D}) ∩
        {ω | F D (fun k ↦ S.rand (n + 1) k ω) = B} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, R, decisionRandRule_succ]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, h2 ▸ h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, h2.symm ▸ h3⟩⟩
  rw [show E ∩ {ω | paperDecisionRule prob S (decisionRandRule prob S F) n ω = D} ∩
      {ω | decisionRandRule prob S F (n + 1) ω = B} =
      E ∩ {ω | paperDecisionRule prob S R n ω = D} ∩ {ω | R (n + 1) ω = B} from rfl, heq,
    measureReal_def, (Indep_iff _ _ _).mp hind _ _ hED_m hZ_m, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, hlaw A hA n D hD B, mul_comm]

private noncomputable def kernelCdf {M : ℕ}
    (q : Finset (Fin M) → Finset (Fin M) → ℝ) (D : Finset (Fin M)) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Finset (Fin M))) ↦ j.val < k),
    q ((Fintype.equivFin (Finset (Fin M))).symm j) D

private lemma kernelCdf_zero {M : ℕ} (q : Finset (Fin M) → Finset (Fin M) → ℝ)
    (D : Finset (Fin M)) : kernelCdf q D 0 = 0 := by
  simp [kernelCdf]

private lemma kernelCdf_succ {M : ℕ} (q : Finset (Fin M) → Finset (Fin M) → ℝ)
    (D : Finset (Fin M)) (k : Fin (Fintype.card (Finset (Fin M)))) :
    kernelCdf q D (k.val + 1) =
      kernelCdf q D k.val + q ((Fintype.equivFin (Finset (Fin M))).symm k) D := by
  classical
  simp only [kernelCdf]
  let N := Fintype.card (Finset (Fin M))
  have hfilt : Finset.univ.filter (fun j : Fin N ↦ j.val < k.val + 1) =
      insert k (Finset.univ.filter (fun j : Fin N ↦ j.val < k.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff, eq_comm]
    tauto
  rw [hfilt, Finset.sum_insert (by simp), add_comm]

private lemma kernelCdf_card {M : ℕ} {q : Finset (Fin M) → Finset (Fin M) → ℝ}
    {D : Finset (Fin M)} (hsum : ∑ B : Finset (Fin M), q B D = 1) :
    kernelCdf q D (Fintype.card (Finset (Fin M))) = 1 := by
  simp only [kernelCdf]
  have hfilt : Finset.univ.filter
      (fun j : Fin (Fintype.card (Finset (Fin M))) ↦ j.val < Fintype.card (Finset (Fin M))) =
      Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact j.isLt
  rw [hfilt]
  exact (Equiv.sum_comp (Fintype.equivFin (Finset (Fin M))).symm (fun B ↦ q B D)).trans hsum

private lemma kernelCdf_mono {M : ℕ} {q : Finset (Fin M) → Finset (Fin M) → ℝ}
    {D : Finset (Fin M)} (hq : ∀ B, 0 ≤ q B D) {a b : ℕ} (hab : a ≤ b) :
    kernelCdf q D a ≤ kernelCdf q D b := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ hq _)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact lt_of_lt_of_le hj hab

private def kernelCell {M : ℕ} (q : Finset (Fin M) → Finset (Fin M) → ℝ)
    (D : Finset (Fin M)) (k : Fin (Fintype.card (Finset (Fin M)))) (u : ℝ) : Prop :=
  u < kernelCdf q D (k.val + 1) ∧
    ∀ j : Fin (Fintype.card (Finset (Fin M))), j < k → kernelCdf q D (j.val + 1) ≤ u

private lemma kernelCell_unique {M : ℕ} {q : Finset (Fin M) → Finset (Fin M) → ℝ}
    {D : Finset (Fin M)} {k₁ k₂ : Fin (Fintype.card (Finset (Fin M)))} {u : ℝ}
    (h₁ : kernelCell q D k₁ u) (h₂ : kernelCell q D k₂ u) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · exact absurd h₁.1 (not_lt_of_ge (h₂.2 k₁ hlt))
  · exact heq
  · exact absurd h₂.1 (not_lt_of_ge (h₁.2 k₂ hgt))

private noncomputable def kernelSelect {M : ℕ}
    (q : Finset (Fin M) → Finset (Fin M) → ℝ) (D : Finset (Fin M)) (u : ℝ) : Finset (Fin M) :=
  by
    classical
    exact if h : ∃ k : Fin (Fintype.card (Finset (Fin M))), kernelCell q D k u then
      (Fintype.equivFin (Finset (Fin M))).symm (Classical.choose h)
    else ∅

private lemma kernelSelect_eq_of_cell {M : ℕ} {q : Finset (Fin M) → Finset (Fin M) → ℝ}
    {D : Finset (Fin M)} {k : Fin (Fintype.card (Finset (Fin M)))} {u : ℝ}
    (hk : kernelCell q D k u) :
    kernelSelect q D u = (Fintype.equivFin (Finset (Fin M))).symm k := by
  classical
  have hex : ∃ j, kernelCell q D j u := ⟨k, hk⟩
  rw [kernelSelect]
  split_ifs
  congr 1
  exact kernelCell_unique (Classical.choose_spec hex) hk

private lemma measurable_kernelSelect {M : ℕ}
    (q : Finset (Fin M) → Finset (Fin M) → ℝ) (D : Finset (Fin M)) :
    Measurable (kernelSelect q D) := by
  classical
  let N := Fintype.card (Finset (Fin M))
  let e := (Fintype.equivFin (Finset (Fin M))).symm
  have hcell_m : ∀ k : Fin N, MeasurableSet {u : ℝ | kernelCell q D k u} := fun k ↦ by
    have heq : {u : ℝ | kernelCell q D k u} =
        {u : ℝ | u < kernelCdf q D (k.val + 1)} ∩
          ⋂ j : {j : Fin N // j < k}, {u : ℝ | kernelCdf q D (j.val.val + 1) ≤ u} := by
      ext u
      simp only [Set.mem_ofPred_eq, kernelCell, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
      exact Iff.rfl
    rw [heq]
    exact (measurableSet_lt measurable_id measurable_const).inter <|
      MeasurableSet.iInter fun j ↦ measurableSet_le measurable_const measurable_id
  have hnone_m : MeasurableSet {u : ℝ | ∀ k : Fin N, ¬ kernelCell q D k u} := by
    have heq : {u : ℝ | ∀ k : Fin N, ¬ kernelCell q D k u} =
        ⋂ k : Fin N, {u : ℝ | kernelCell q D k u}ᶜ := by
      ext u; simp
    rw [heq]
    exact MeasurableSet.iInter fun k ↦ (hcell_m k).compl
  intro s _
  have heq : kernelSelect q D ⁻¹' s =
      (if ∅ ∈ s then {u : ℝ | ∀ k : Fin N, ¬ kernelCell q D k u} else ∅) ∪
        ⋃ k ∈ (Finset.univ.filter fun k : Fin N ↦ e k ∈ s), {u : ℝ | kernelCell q D k u} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    by_cases hex : ∃ k : Fin N, kernelCell q D k u
    · obtain ⟨k, hk⟩ := hex
      rw [kernelSelect_eq_of_cell hk]
      constructor
      · intro hs; exact Or.inr ⟨k, hs, hk⟩
      · rintro (hleft | ⟨k', hk', hcell'⟩)
        · split_ifs at hleft with h0
          · exact absurd hk (hleft k)
          · exact hleft.elim
        · have := kernelCell_unique hcell' hk; subst this; exact hk'
    · push Not at hex
      have hsel : kernelSelect q D u = ∅ := by
        simp only [kernelSelect]; split_ifs with h
        · obtain ⟨k, hk⟩ := h; exact absurd hk (hex k)
        · rfl
      rw [hsel]
      constructor
      · intro h0; left; simp [h0, hex]
      · rintro (hleft | ⟨k', _, hcell'⟩)
        · split_ifs at hleft with h0
          · exact h0
          · exact hleft.elim
        · exact absurd hcell' (hex k')
  rw [heq]
  refine MeasurableSet.union (by split_ifs <;> [exact hnone_m; exact MeasurableSet.empty]) ?_
  exact Finset.measurableSet_biUnion _ fun k _ ↦ hcell_m k

private lemma uniformUnitMeasure_real_kernelSelect {M : ℕ}
    {q : Finset (Fin M) → Finset (Fin M) → ℝ} {D : Finset (Fin M)}
    (hq : ∀ B, 0 ≤ q B D) (hsum : ∑ B : Finset (Fin M), q B D = 1) (B : Finset (Fin M)) :
    uniformUnitMeasure.real {u : ℝ | kernelSelect q D u = B} = q B D := by
  let N := Fintype.card (Finset (Fin M))
  let e := (Fintype.equivFin (Finset (Fin M))).symm
  let k : Fin N := Fintype.equivFin (Finset (Fin M)) B
  have hek : e k = B := Equiv.symm_apply_apply _ B
  let a := kernelCdf q D k.val
  let b := kernelCdf q D (k.val + 1)
  have ha0 : 0 ≤ a := by
    rw [← kernelCdf_zero q D]; exact kernelCdf_mono hq (Nat.zero_le _)
  have hb1 : b ≤ 1 := by
    rw [← kernelCdf_card hsum]; exact kernelCdf_mono hq k.isLt
  have hba : b - a = q B D := by
    dsimp only [a, b]; rw [kernelCdf_succ, hek]; ring
  have hsub₁ : Set.Ioo (0 : ℝ) 1 ∩ {u : ℝ | kernelSelect q D u = B} ⊆ Set.Ico a b := by
    intro u ⟨hu01, huB⟩
    have hex_lt : ∃ m : ℕ, m < N ∧ u < kernelCdf q D (m + 1) := by
      have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨∅⟩
      refine ⟨N - 1, Nat.sub_lt hNpos one_pos, ?_⟩
      rw [show N - 1 + 1 = N by omega, kernelCdf_card hsum]
      exact hu01.2
    classical
    let m₀ := Nat.find hex_lt
    have hm₀ := Nat.find_spec hex_lt
    let j : Fin N := ⟨m₀, hm₀.1⟩
    have hj_cell : kernelCell q D j u := by
      refine ⟨hm₀.2, fun j' hj' ↦ ?_⟩
      have hnot := Nat.find_min hex_lt (show j'.val < m₀ from hj')
      push Not at hnot
      exact hnot j'.isLt
    have hjk : j = k := by
      apply e.injective
      rw [hek, ← huB, kernelSelect_eq_of_cell hj_cell]
    rw [hjk] at hj_cell
    refine ⟨?_, hj_cell.1⟩
    rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
    · simp only [a, hk0, kernelCdf_zero]; exact hu01.1.le
    · let j' : Fin N := ⟨k.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
      have hj'lt : j' < k := Nat.sub_lt hkpos one_pos
      simpa [a, j', Nat.sub_add_cancel hkpos] using hj_cell.2 j' hj'lt
  have hsub₂ : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1 ∩ {u : ℝ | kernelSelect q D u = B} := by
    intro u ⟨hua, hub⟩
    refine ⟨⟨lt_of_le_of_lt ha0 hua, lt_of_lt_of_le hub hb1⟩, ?_⟩
    have hk_cell : kernelCell q D k u := by
      refine ⟨hub, fun j hj ↦ ?_⟩
      exact (kernelCdf_mono hq hj).trans hua.le
    rw [Set.mem_ofPred_eq, kernelSelect_eq_of_cell hk_cell, hek]
  have hmeas_eq : uniformUnitMeasure {u : ℝ | kernelSelect q D u = B} = ENNReal.ofReal (b - a) := by
    have hmB : MeasurableSet {u : ℝ | kernelSelect q D u = B} :=
      (measurable_kernelSelect q D) (measurableSet_singleton B)
    rw [uniformUnitMeasure_def, Measure.restrict_apply hmB, Set.inter_comm]
    refine le_antisymm ((measure_mono hsub₁).trans (by rw [Real.volume_Ico])) ?_
    exact (show ENNReal.ofReal (b - a) = volume (Set.Ioo a b) by rw [Real.volume_Ioo]).trans_le
      (measure_mono hsub₂)
  rw [measureReal_def, hmeas_eq, hba, ENNReal.toReal_ofReal (hq B)]

/-- Concrete probabilistic sampling rule realized on any `AnomalySpace` using `S.rand (n + 1) 0`
and the cumulative distribution partition induced by `q`. -/
noncomputable def probabilisticRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ) : ℕ → Ω → Finset (Fin prob.M) :=
  decisionRandRule prob S (fun D z ↦ kernelSelect q D (z 0))

/-- For any transition kernel `q`, `probabilisticRule prob S q` is a valid probabilistic sampling
rule with kernel `q`. -/
theorem isProbabilisticRule_probabilisticRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hq_nn : ∀ D ∈ prob.admissibleSets, ∀ B, 0 ≤ q B D)
    (hq_sum : ∀ D ∈ prob.admissibleSets, ∑ B : Finset (Fin prob.M), q B D = 1) :
    IsProbabilisticRule prob S (probabilisticRule prob S q) q := by
  refine isProbabilisticRule_decisionRandRule prob S
    (fun D ↦ (measurable_kernelSelect q D).comp (measurable_pi_apply 0)) hq_nn hq_sum ?_
  intro A hA n D hD B
  have hset_m : MeasurableSet {u : ℝ | kernelSelect q D u = B} :=
    (measurable_kernelSelect q D) (measurableSet_singleton B)
  have hpre : {ω | kernelSelect q D (S.rand (n + 1) 0 ω) = B} =
      S.rand (n + 1) 0 ⁻¹' {u : ℝ | kernelSelect q D u = B} := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply (S.measurable_rand (n + 1) 0) hset_m,
    S.law_rand A hA (n + 1) 0, ← measureReal_def]
  exact uniformUnitMeasure_real_kernelSelect (hq_nn D hD) (hq_sum D hD) B

/-- Existence of a probabilistic sampling rule on `canonicalSpace prob` for any valid transition
kernel `q`. -/
theorem exists_probabilisticRule_canonical (prob : AnomalyProblem 𝕊)
    {q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ}
    (hq_nn : ∀ D ∈ prob.admissibleSets, ∀ B, 0 ≤ q B D)
    (hq_sum : ∀ D ∈ prob.admissibleSets, ∑ B : Finset (Fin prob.M), q B D = 1) :
    ∃ R : ℕ → CanonicalOmega 𝕊 prob.M → Finset (Fin prob.M),
      IsProbabilisticRule prob (canonicalSpace prob) R q :=
  ⟨probabilisticRule prob (canonicalSpace prob) q,
   isProbabilisticRule_probabilisticRule prob (canonicalSpace prob) hq_nn hq_sum⟩

/-- Concrete Bernoulli sampling rule (`\eqref{bern_1}`) realizing `i ∈ R(n + 1)` iff
`Z_i(n + 1) ≤ c_i(Δ_n^R)`. -/
noncomputable def bernoulliRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (c : Finset (Fin prob.M) → Fin prob.M → ℝ) : ℕ → Ω → Finset (Fin prob.M) :=
  decisionRandRule prob S
    (fun D z ↦ Finset.univ.filter fun i : Fin prob.M ↦ z i.castSucc ≤ c D i)

/-- Step-`n + 1` formula for `bernoulliRule` (`\eqref{bern_1}`). -/
theorem bernoulliRule_succ (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (c : Finset (Fin prob.M) → Fin prob.M → ℝ) (n : ℕ) (ω : Ω) :
    bernoulliRule prob S c (n + 1) ω =
      Finset.univ.filter fun i : Fin prob.M ↦
        S.rand (n + 1) i.castSucc ω ≤
          c (paperDecisionRule prob S (bernoulliRule prob S c) n ω) i :=
  decisionRandRule_succ prob S _ n ω

/-- For any marginal probabilities `c D i ∈ [0, 1]`, `bernoulliRule prob S c` is a valid Bernoulli
sampling rule (`\eqref{bernoulli}`, `\eqref{bern_1}`). -/
theorem isBernoulliRule_bernoulliRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {c : Finset (Fin prob.M) → Fin prob.M → ℝ}
    (hc : ∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M, c D i ∈ Set.Icc (0 : ℝ) 1) :
    IsBernoulliRule prob S (bernoulliRule prob S c) c := by
  classical
  refine ⟨hc, isProbabilisticRule_decisionRandRule prob S ?_
    (fun D hD B ↦ bernoulliKernel_nonneg (hc D hD) B)
    (fun D hD ↦ sum_bernoulliKernel c D) ?_⟩
  · intro D s _
    have hsing : ∀ B : Finset (Fin prob.M),
        MeasurableSet {z : Fin (prob.M + 1) → ℝ |
          (Finset.univ.filter fun i : Fin prob.M ↦ z i.castSucc ≤ c D i) = B} := fun B ↦ by
      have heq : {z : Fin (prob.M + 1) → ℝ |
          (Finset.univ.filter fun i : Fin prob.M ↦ z i.castSucc ≤ c D i) = B} =
          ⋂ i : Fin prob.M,
            if i ∈ B then {z | z i.castSucc ≤ c D i} else {z | c D i < z i.castSucc} := by
        ext z
        simp only [Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ,
          true_and, Set.mem_iInter]
        refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
        · by_cases hi : i ∈ B
          · simpa [hi] using (h i).mpr hi
          · simpa [hi] using lt_of_not_ge (fun hle ↦ hi ((h i).mp hle))
        · have hi' := h i
          by_cases hi : i ∈ B
          · simp only [hi, ite_true, Set.mem_ofPred_eq] at hi'
            exact ⟨fun _ ↦ hi, fun _ ↦ hi'⟩
          · simp only [hi, ite_false, Set.mem_ofPred_eq] at hi'
            exact ⟨fun hle ↦ absurd hle (not_le_of_gt hi'), fun hB ↦ (hi hB).elim⟩
      rw [heq]
      refine MeasurableSet.iInter fun i ↦ ?_
      split_ifs
      · exact measurableSet_le (measurable_pi_apply i.castSucc) measurable_const
      · exact measurableSet_lt measurable_const (measurable_pi_apply i.castSucc)
    have hpre : (fun z : Fin (prob.M + 1) → ℝ ↦
        Finset.univ.filter fun i : Fin prob.M ↦ z i.castSucc ≤ c D i) ⁻¹' s =
        ⋃ B ∈ (Finset.univ.filter fun B : Finset (Fin prob.M) ↦ B ∈ s),
          {z | (Finset.univ.filter fun i : Fin prob.M ↦ z i.castSucc ≤ c D i) = B} := by
      ext z; simp
    rw [hpre]
    exact Finset.measurableSet_biUnion _ fun B _ ↦ hsing B
  · intro A hA n D hD B
    have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
    have hind : iIndepFun (fun i : Fin prob.M ↦ fun ω ↦ S.rand (n + 1) i.castSucc ω) (S.meas A) :=
      (S.iIndepFun_rand hA (n + 1)).precomp (Fin.castSucc_injective prob.M)
    let s : Fin prob.M → Set ℝ := fun i ↦ if i ∈ B then Set.Iic (c D i) else Set.Ioi (c D i)
    have hsm : ∀ i, MeasurableSet (s i) := fun i ↦ by
      dsimp only [s]; split_ifs <;> [exact measurableSet_Iic; exact measurableSet_Ioi]
    have heq : {ω | (Finset.univ.filter fun i : Fin prob.M ↦
        S.rand (n + 1) i.castSucc ω ≤ c D i) = B} =
        ⋂ i ∈ (Finset.univ : Finset (Fin prob.M)), S.rand (n + 1) i.castSucc ⁻¹' s i := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_iInter, Set.mem_preimage, s]
      refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
      · by_cases hi : i ∈ B
        · simpa [hi] using (h i).mpr hi
        · simpa [hi] using lt_of_not_ge (fun hle ↦ hi ((h i).mp hle))
      · have hi' := h i trivial
        by_cases hi : i ∈ B
        · simp only [hi, ite_true, Set.mem_Iic] at hi'
          exact ⟨fun _ ↦ hi, fun _ ↦ hi'⟩
        · simp only [hi, ite_false, Set.mem_Ioi] at hi'
          exact ⟨fun hle ↦ absurd hle (not_le_of_gt hi'), fun hB ↦ (hi hB).elim⟩
    rw [heq, measureReal_def,
      hind.meas_biInter (fun i _ ↦ ⟨s i, hsm i, rfl⟩),
      ENNReal.toReal_prod, bernoulliKernel_def]
    have hprod_eq : ∏ i : Fin prob.M,
        ((S.meas A) ((fun ω ↦ S.rand (n + 1) i.castSucc ω) ⁻¹' s i)).toReal =
        ∏ i : Fin prob.M, if i ∈ B then c D i else 1 - c D i := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Measure.map_apply (S.measurable_rand (n + 1) i.castSucc) (hsm i),
        S.law_rand A hA (n + 1) i.castSucc, ← measureReal_def]
      dsimp only [s]
      by_cases hi : i ∈ B
      · simp only [hi, ite_true]
        exact uniformUnitMeasure_real_Iic (hc D hD i)
      · simp only [hi, ite_false]
        rw [show Set.Ioi (c D i) = (Set.Iic (c D i))ᶜ from Set.compl_Iic.symm,
          probReal_compl_eq_one_sub measurableSet_Iic, uniformUnitMeasure_real_Iic (hc D hD i)]
    rw [hprod_eq, ← Finset.prod_mul_prod_compl B]
    congr 1
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi]

/-- Existence of a Bernoulli sampling rule on `canonicalSpace prob` for any marginal probability
assignments `c D i ∈ [0, 1]`. -/
theorem exists_bernoulliRule_canonical (prob : AnomalyProblem 𝕊)
    {c : Finset (Fin prob.M) → Fin prob.M → ℝ}
    (hc : ∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M, c D i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ R : ℕ → CanonicalOmega 𝕊 prob.M → Finset (Fin prob.M),
      IsBernoulliRule prob (canonicalSpace prob) R c :=
  ⟨bernoulliRule prob (canonicalSpace prob) c,
   isBernoulliRule_bernoulliRule prob (canonicalSpace prob) hc⟩

end ConcreteConstructions

/-! ### Hypersimplex decomposition and existence of Chernoff sampling rules -/

section Hypersimplex

/-- **Hypersimplex decomposition**: any vector `c : Fin M → [0, 1]` with integer sum
`∑ i, c i = k` is the marginal vector of a probability distribution supported on `k`-element
subsets of `Fin M`. -/
theorem exists_fixedSize_dist_with_marginals {M k : ℕ} {c : Fin M → ℝ}
    (hc : ∀ i : Fin M, c i ∈ Set.Icc (0 : ℝ) 1) (hsum : ∑ i : Fin M, c i = (k : ℝ)) :
    ∃ p : Finset (Fin M) → ℝ,
      (∀ B, 0 ≤ p B) ∧
      (∑ B : Finset (Fin M), p B = 1) ∧
      (∀ B, B.card ≠ k → p B = 0) ∧
      (∀ i : Fin M, ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin M) ↦ i ∈ B), p B = c i) := by
  classical
  suffices h : ∀ m : ℕ, ∀ c : Fin M → ℝ,
      (Finset.univ.filter fun i : Fin M ↦ 0 < c i ∧ c i < 1).card ≤ m →
      (∀ i, c i ∈ Set.Icc (0 : ℝ) 1) →
      (∑ i : Fin M, c i = (k : ℝ)) →
      ∃ p : Finset (Fin M) → ℝ,
        (∀ B, 0 ≤ p B) ∧
        (∑ B : Finset (Fin M), p B = 1) ∧
        (∀ B, B.card ≠ k → p B = 0) ∧
        (∀ i : Fin M, ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin M) ↦ i ∈ B), p B = c i) from
    h M c (Finset.card_filter_le _ _ |>.trans (by simp)) hc hsum
  intro m
  induction m with
  | zero =>
    intro c hm hc0 hsum0
    have h01 : ∀ i : Fin M, c i = 0 ∨ c i = 1 := fun i ↦ by
      have hi := hc0 i
      by_contra hne
      push Not at hne
      have hmem : i ∈ Finset.univ.filter fun j : Fin M ↦ 0 < c j ∧ c j < 1 := by
        simp [lt_of_le_of_ne hi.1 (Ne.symm hne.1), lt_of_le_of_ne hi.2 hne.2]
      have hpos : 0 < (Finset.univ.filter fun j : Fin M ↦ 0 < c j ∧ c j < 1).card :=
        Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    let B₀ : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ c i = 1
    have hcard : B₀.card = k := by
      have hsumB : ∑ i : Fin M, c i = (B₀.card : ℝ) := by
        calc ∑ i : Fin M, c i = ∑ i : Fin M, if i ∈ B₀ then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rcases h01 i with hi | hi <;> simp [B₀, hi]
          _ = (B₀.card : ℝ) := by simp
      exact Nat.cast_injective (hsumB.symm.trans hsum0)
    refine ⟨fun B ↦ if B = B₀ then 1 else 0,
      fun B ↦ by dsimp only; split_ifs <;> norm_num,
      by simp,
      fun B hBk ↦ ite_eq_right_iff.mpr (fun h ↦ (hBk (h ▸ hcard)).elim),
      fun i ↦ ?_⟩
    rw [Finset.sum_ite_eq']
    rcases h01 i with hi | hi <;> simp [B₀, hi]
  | succ m ih =>
    intro c hm hc0 hsum0
    let S := Finset.univ.filter fun i : Fin M ↦ 0 < c i ∧ c i < 1
    have hS_le_succ : S.card ≤ m + 1 := hm
    by_cases hSle : S.card ≤ m
    · exact ih c hSle hc0 hsum0
    · have hScard : S.card = m + 1 := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
      have ha_frac : 0 < c a ∧ c a < 1 := (Finset.mem_filter.mp ha).2
      have hS_ge_two : ∃ b ∈ S, b ≠ a := by
        by_contra hno
        push Not at hno
        have hSeq : S = {a} := by
          ext i; simp only [Finset.mem_singleton]
          exact ⟨fun hi ↦ hno i hi, fun hi ↦ hi ▸ ha⟩
        have hrest : ∀ i ∈ Sᶜ, c i = 0 ∨ c i = 1 := fun i hi ↦ by
          have hnot : ¬ (0 < c i ∧ c i < 1) := by
            simpa [S] using Finset.mem_compl.mp hi
          rcases (hc0 i).1.eq_or_lt with h0 | hpos
          · exact Or.inl h0.symm
          · exact Or.inr (le_antisymm (hc0 i).2 (le_of_not_gt fun hlt ↦ hnot ⟨hpos, hlt⟩))
        let T := Sᶜ.filter fun i : Fin M ↦ c i = 1
        have hsum_compl : ∑ i ∈ Sᶜ, c i = (T.card : ℝ) := by
          calc ∑ i ∈ Sᶜ, c i = ∑ i ∈ Sᶜ, if i ∈ T then (1 : ℝ) else 0 := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                rcases hrest i hi with h0 | h1
                · simp [T, hi, h0]
                · simp [T, hi, h1]
            _ = (T.card : ℝ) := by
                rw [← Finset.sum_filter,
                  show Sᶜ.filter (fun i ↦ i ∈ T) = T by ext i; simp [T],
                  Finset.sum_const, nsmul_eq_mul, mul_one]
        have hca_eq : c a + (T.card : ℝ) = (k : ℝ) := by
          rw [← hsum0, ← Finset.sum_add_sum_compl S c, hsum_compl, hSeq, Finset.sum_singleton]
        have hlt_k : T.card < k := by
          have : (T.card : ℝ) < (k : ℝ) := by linarith [ha_frac.1]
          exact Nat.cast_lt.mp this
        have hle_k : k ≤ T.card := by
          have : (k : ℝ) < (T.card : ℝ) + 1 := by linarith [ha_frac.2]
          have : k < T.card + 1 := Nat.cast_lt.mp (by exact_mod_cast this)
          omega
        omega
      obtain ⟨b, hb, hba⟩ := hS_ge_two
      have hb_frac : 0 < c b ∧ c b < 1 := (Finset.mem_filter.mp hb).2
      let δ₁ : ℝ := min (1 - c a) (c b)
      let δ₂ : ℝ := min (c a) (1 - c b)
      have hδ₁_pos : 0 < δ₁ := lt_min (by linarith) hb_frac.1
      have hδ₂_pos : 0 < δ₂ := lt_min ha_frac.1 (by linarith)
      let c₁ : Fin M → ℝ := fun i ↦
        if i = a then c a + δ₁ else if i = b then c b - δ₁ else c i
      let c₂ : Fin M → ℝ := fun i ↦
        if i = a then c a - δ₂ else if i = b then c b + δ₂ else c i
      have hc₁ : ∀ i, c₁ i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
        dsimp only [c₁]
        split_ifs with h1 h2
        · exact ⟨by linarith, by linarith [min_le_left (1 - c a) (c b)]⟩
        · exact ⟨by linarith [min_le_right (1 - c a) (c b)], by linarith⟩
        · exact hc0 i
      have hc₂ : ∀ i, c₂ i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
        dsimp only [c₂]
        split_ifs with h1 h2
        · exact ⟨by linarith [min_le_left (c a) (1 - c b)], by linarith⟩
        · exact ⟨by linarith, by linarith [min_le_right (c a) (1 - c b)]⟩
        · exact hc0 i
      have hsum₁ : ∑ i : Fin M, c₁ i = (k : ℝ) := by
        rw [← hsum0]
        have hdiff : ∑ i : Fin M, (c₁ i - c i) = 0 := by
          have hsub : ∀ i : Fin M, c₁ i - c i =
              (if i = a then δ₁ else 0) + (if i = b then -δ₁ else 0) := fun i ↦ by
            dsimp only [c₁]
            by_cases hia : i = a
            · subst hia; simp [hba.symm]
            · by_cases hib : i = b
              · subst hib; simp [hia]
              · simp [hia, hib]
          simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          ring
        linarith [Finset.sum_sub_distrib (s := Finset.univ) (f := c₁) (g := c)]
      have hsum₂ : ∑ i : Fin M, c₂ i = (k : ℝ) := by
        rw [← hsum0]
        have hdiff : ∑ i : Fin M, (c₂ i - c i) = 0 := by
          have hsub : ∀ i : Fin M, c₂ i - c i =
              (if i = a then -δ₂ else 0) + (if i = b then δ₂ else 0) := fun i ↦ by
            dsimp only [c₂]
            by_cases hia : i = a
            · subst hia; simp [hba.symm]
            · by_cases hib : i = b
              · subst hib; simp [hia]
              · simp [hia, hib]
          simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          ring
        linarith [Finset.sum_sub_distrib (s := Finset.univ) (f := c₂) (g := c)]
      have hm₁ : (Finset.univ.filter fun i : Fin M ↦ 0 < c₁ i ∧ c₁ i < 1).card ≤ m := by
        have hss : (Finset.univ.filter fun i : Fin M ↦ 0 < c₁ i ∧ c₁ i < 1) ⊂ S := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hi ⊢
            by_cases hia : i = a
            · exact hia ▸ ha_frac
            · by_cases hib : i = b
              · exact hib ▸ hb_frac
              · simpa [c₁, hia, hib] using hi
          · rcases le_total (1 - c a) (c b) with hle | hle
            · have ha1 : c₁ a = 1 := by simp [c₁, δ₁, min_eq_left hle]
              have ha' : a ∈ Finset.univ.filter fun i : Fin M ↦ 0 < c₁ i ∧ c₁ i < 1 := heq ▸ ha
              simp [ha1] at ha'
            · have hb0 : c₁ b = 0 := by simp [c₁, hba, δ₁, min_eq_right hle]
              have hb' : b ∈ Finset.univ.filter fun i : Fin M ↦ 0 < c₁ i ∧ c₁ i < 1 := heq ▸ hb
              simp [hb0] at hb'
        have := Finset.card_lt_card hss
        omega
      have hm₂ : (Finset.univ.filter fun i : Fin M ↦ 0 < c₂ i ∧ c₂ i < 1).card ≤ m := by
        have hss : (Finset.univ.filter fun i : Fin M ↦ 0 < c₂ i ∧ c₂ i < 1) ⊂ S := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hi ⊢
            by_cases hia : i = a
            · exact hia ▸ ha_frac
            · by_cases hib : i = b
              · exact hib ▸ hb_frac
              · simpa [c₂, hia, hib] using hi
          · rcases le_total (c a) (1 - c b) with hle | hle
            · have ha0 : c₂ a = 0 := by simp [c₂, δ₂, min_eq_left hle]
              have ha' : a ∈ Finset.univ.filter fun i : Fin M ↦ 0 < c₂ i ∧ c₂ i < 1 := heq ▸ ha
              simp [ha0] at ha'
            · have hb1 : c₂ b = 1 := by simp [c₂, hba, δ₂, min_eq_right hle]
              have hb' : b ∈ Finset.univ.filter fun i : Fin M ↦ 0 < c₂ i ∧ c₂ i < 1 := heq ▸ hb
              simp [hb1] at hb'
        have := Finset.card_lt_card hss
        omega
      obtain ⟨p₁, hp₁_nn, hp₁_sum, hp₁_supp, hp₁_marg⟩ := ih c₁ hm₁ hc₁ hsum₁
      obtain ⟨p₂, hp₂_nn, hp₂_sum, hp₂_supp, hp₂_marg⟩ := ih c₂ hm₂ hc₂ hsum₂
      let lam : ℝ := δ₂ / (δ₁ + δ₂)
      have hlam_nn : 0 ≤ lam := by positivity
      have hlam_le : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hcomb : ∀ i : Fin M, lam * c₁ i + (1 - lam) * c₂ i = c i := fun i ↦ by
        dsimp only [c₁, c₂, lam]
        have hpos : δ₁ + δ₂ ≠ 0 := by linarith
        by_cases hia : i = a
        · subst hia; simp only [ite_true]; field_simp; ring
        · by_cases hib : i = b
          · subst hib; simp only [hia, ite_false, ite_true]; field_simp; ring
          · simp only [hia, hib, ite_false]; ring
      refine ⟨fun B ↦ lam * p₁ B + (1 - lam) * p₂ B,
        fun B ↦ add_nonneg (mul_nonneg hlam_nn (hp₁_nn B))
          (mul_nonneg (sub_nonneg.mpr hlam_le) (hp₂_nn B)),
        ?_,
        fun B hBk ↦ by simp [hp₁_supp B hBk, hp₂_supp B hBk],
        fun i ↦ ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp₁_sum, hp₂_sum]; ring
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp₁_marg i, hp₂_marg i]
        exact hcomb i

/-- **Hypersimplex domination**: any vector `c : Fin M → [0, 1]` with `∑ i, c i ≤ k ≤ M` is
coordinatewise dominated by the marginals of a probability distribution supported on `k`-element
subsets of `Fin M`. -/
theorem exists_fixedSize_dist_ge_marginals {M k : ℕ} (hk : k ≤ M) {c : Fin M → ℝ}
    (hc : ∀ i : Fin M, c i ∈ Set.Icc (0 : ℝ) 1) (hsum : ∑ i : Fin M, c i ≤ (k : ℝ)) :
    ∃ p : Finset (Fin M) → ℝ,
      (∀ B, 0 ≤ p B) ∧
      (∑ B : Finset (Fin M), p B = 1) ∧
      (∀ B, B.card ≠ k → p B = 0) ∧
      (∀ i : Fin M, c i ≤ ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin M) ↦ i ∈ B), p B) := by
  have hsum_le_M : ∑ i : Fin M, c i ≤ (M : ℝ) :=
    hsum.trans (Nat.cast_le.mpr hk)
  rcases hsum_le_M.eq_or_lt with hsum_M | hsum_lt
  · have hsum_k : ∑ i : Fin M, c i = (k : ℝ) :=
      le_antisymm hsum ((Nat.cast_le.mpr hk).trans_eq hsum_M.symm)
    obtain ⟨p, hnn, h1, hsupp, hmarg⟩ := exists_fixedSize_dist_with_marginals hc hsum_k
    exact ⟨p, hnn, h1, hsupp, fun i ↦ (hmarg i).ge⟩
  · let θ : ℝ := ((k : ℝ) - ∑ i : Fin M, c i) / ((M : ℝ) - ∑ i : Fin M, c i)
    have hden_pos : 0 < (M : ℝ) - ∑ i : Fin M, c i := sub_pos.mpr hsum_lt
    have hθ_nn : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hsum) hden_pos.le
    have hθ_le : θ ≤ 1 := (div_le_one hden_pos).mpr (by linarith [Nat.cast_le (α := ℝ).mpr hk])
    let c' : Fin M → ℝ := fun i ↦ c i + θ * (1 - c i)
    have hc' : ∀ i : Fin M, c' i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
      ⟨add_nonneg (hc i).1 (mul_nonneg hθ_nn (sub_nonneg.mpr (hc i).2)),
       by nlinarith [(hc i).2, hθ_le]⟩
    have hsum' : ∑ i : Fin M, c' i = (k : ℝ) := by
      calc ∑ i : Fin M, c' i
          = (∑ i : Fin M, c i) + θ * ∑ i : Fin M, (1 - c i) := by
            simp only [c', Finset.sum_add_distrib, Finset.mul_sum]
        _ = (∑ i : Fin M, c i) + θ * ((M : ℝ) - ∑ i : Fin M, c i) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
        _ = (k : ℝ) := by
            dsimp only [θ]
            rw [div_mul_cancel₀ _ hden_pos.ne']
            ring
    obtain ⟨p, hnn, h1, hsupp, hmarg⟩ := exists_fixedSize_dist_with_marginals hc' hsum'
    refine ⟨p, hnn, h1, hsupp, fun i ↦ ?_⟩
    rw [hmarg i]
    exact le_add_of_nonneg_right (mul_nonneg hθ_nn (sub_nonneg.mpr (hc i).2))

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

/-- Given any integer budget `k ≤ M` and target marginals `c D i ∈ [0, 1]` with `∑ i, c D i ≤ k`
for every admissible `D`, there exists a Chernoff sampling rule (`\eqref{chernoff}`) on `S`
whose marginals coordinatewise dominate `c` (and match `c` identically when `∑ i, c D i = k`). -/
theorem exists_chernoffRule (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {k : ℕ} (hk : k ≤ prob.M) {c : Finset (Fin prob.M) → Fin prob.M → ℝ}
    (hc : ∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M, c D i ∈ Set.Icc (0 : ℝ) 1)
    (hsum : ∀ D ∈ prob.admissibleSets, ∑ i : Fin prob.M, c D i ≤ (k : ℝ)) :
    ∃ (q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ)
      (R : ℕ → Ω → Finset (Fin prob.M)),
      IsChernoffRule prob S R q (k : ℝ) ∧
      ∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M, c D i ≤ samplingMarginal q D i := by
  classical
  have hex : ∀ D : Finset (Fin prob.M),
      ∃ p : Finset (Fin prob.M) → ℝ,
        D ∈ prob.admissibleSets →
          (∀ B, 0 ≤ p B) ∧
          (∑ B : Finset (Fin prob.M), p B = 1) ∧
          (∀ B, B.card ≠ k → p B = 0) ∧
          (∀ i : Fin prob.M, c D i ≤ samplingMarginal (fun B _ ↦ p B) D i) := fun D ↦ by
    by_cases hD : D ∈ prob.admissibleSets
    · obtain ⟨p, hnn, h1, hsupp, hmarg⟩ :=
        exists_fixedSize_dist_ge_marginals hk (hc D hD) (hsum D hD)
      exact ⟨p, fun _ ↦ ⟨hnn, h1, hsupp, hmarg⟩⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ (hD h).elim⟩
  choose p hp using hex
  let q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ := fun B D ↦ p D B
  refine ⟨q, probabilisticRule prob S q,
    ⟨isProbabilisticRule_probabilisticRule prob S
      (fun D hD ↦ (hp D hD).1) (fun D hD ↦ (hp D hD).2.1),
     fun D hD B hBk ↦ (hp D hD).2.2.1 B (fun h ↦ hBk (by exact_mod_cast h))⟩,
    fun D hD i ↦ (hp D hD).2.2.2 i⟩

/-- Exact-marginal Chernoff rule existence when `∑ i, c D i = k` for every admissible `D`. -/
theorem exists_chernoffRule_exact (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {k : ℕ} (hk : k ≤ prob.M) {c : Finset (Fin prob.M) → Fin prob.M → ℝ}
    (hc : ∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M, c D i ∈ Set.Icc (0 : ℝ) 1)
    (hsum : ∀ D ∈ prob.admissibleSets, ∑ i : Fin prob.M, c D i = (k : ℝ)) :
    ∃ (q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ)
      (R : ℕ → Ω → Finset (Fin prob.M)),
      IsChernoffRule prob S R q (k : ℝ) ∧
      ∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M, samplingMarginal q D i = c D i := by
  obtain ⟨q, R, hC, hge⟩ := exists_chernoffRule prob S hk hc (fun D hD ↦ (hsum D hD).le)
  refine ⟨q, R, hC, fun D hD i ↦ ?_⟩
  have hsum_eq : ∑ j : Fin prob.M, (samplingMarginal q D j - c D j) = 0 := by
    rw [Finset.sum_sub_distrib, sum_samplingMarginal_of_isChernoffRule hC hD, hsum D hD, sub_self]
  have hzero : samplingMarginal q D i - c D i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sub_nonneg.mpr (hge D hD j))).mp
      hsum_eq i (Finset.mem_univ i)
  linarith

/-- Specialization of `exists_chernoffRule` to `canonicalSpace prob`. -/
theorem exists_chernoffRule_canonical (prob : AnomalyProblem 𝕊)
    {k : ℕ} (hk : k ≤ prob.M) {c : Finset (Fin prob.M) → Fin prob.M → ℝ}
    (hc : ∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M, c D i ∈ Set.Icc (0 : ℝ) 1)
    (hsum : ∀ D ∈ prob.admissibleSets, ∑ i : Fin prob.M, c D i ≤ (k : ℝ)) :
    ∃ (q : Finset (Fin prob.M) → Finset (Fin prob.M) → ℝ)
      (R : ℕ → CanonicalOmega 𝕊 prob.M → Finset (Fin prob.M)),
      IsChernoffRule prob (canonicalSpace prob) R q (k : ℝ) ∧
      ∀ D ∈ prob.admissibleSets, ∀ i : Fin prob.M, c D i ≤ samplingMarginal q D i :=
  exists_chernoffRule prob (canonicalSpace prob) hk hc hsum

end Hypersimplex

end Papers.arxiv_2111_09989
