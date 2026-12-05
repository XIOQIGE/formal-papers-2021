module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aravind Gollakota, Daniel Liang, "On the
   Hardness of PAC-learning Stabilizer States with Noise", arXiv:2102.05174,
   https://arxiv.org/abs/2102.05174, DOI: https://doi.org/10.22331/q-2022-02-02-640. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.MachineLearning.StatisticalQuery.Simulation
public import Papers.arxiv_2102_05174.Defs
import CslibFrontier.Languages.Probabilistic.QueriesWith
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.Reindex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Noise-Tolerant Statistical Query Learning

This module formalizes Section 3 of arXiv:2102.05174:

* **Section 3.1 (Classification noise, Theorem 3.1 / Kearns 1998)**:
  `classificationNoise_sq_simulation` (`q` noisy queries of tolerance `τ (1 - 2 η)`) and
  `classificationNoise_sample_simulation` (`q · m` noisy training examples via Hoeffding).
* **Section 3.1 (Malicious noise, Theorem 3.2 / Aslam–Decatur 1998)**:
  `maliciousNoise_sq_simulation` & `maliciousNoise_sample_simulation` (repaired sharp tolerance
  `τ - 2 η` for `[-1, 1]`-valued queries under `2 η < τ`),
  `maliciousNoise_unitInterval_sq_simulation` (tolerance `τ - η` for `[0, 1]`-valued queries under
  `η < τ`), and `maliciousNoise_literal_counterexample` (concrete disproof showing `η < τ` does not
  suffice for `[-1, 1]`-valued queries).
* **Section 3.2 (Depolarizing noise, Definition 3.3 & Theorem 3.4)**:
  `depolarizingChannel`, `depolarizingNoise_sq_simulation` (`PMF` version), and
  `depolarizingNoise_measure_sq_simulation` (general `Measure` version), using `q` queries of
  tolerance `τ (1 - η)`.
* **Section 3.3 (Quantum channels with bounded diamond-norm noise, Theorem 3.5)**:
  `KrausChannel`, genuine `diamondNorm`, `abs_densityProb_sub_apply_le_of_diamondNorm`,
  `boundedNoiseChannel_sq_simulation_of_trace_bound`, and `boundedNoiseChannel_sq_simulation`
  (`q` noisy queries of tolerance `τ - 2 η` for `τ > 2 η`).
* **Section 3.4 (General noise for distribution-free learning)**:
  `KrausChannel.adjoint`, `KrausChannel.adjointPOVM`, exact trace duality
  `densityProb_apply_eq_adjointPOVM`, and `distributionFree_generalNoise_sq_simulation`.
-/

public section

namespace Papers.arxiv_2102_05174

open Matrix Finset MeasureTheory
open Cslib Cslib.Quantum Cslib.MachineLearning.StatisticalQuery Cslib.Probability
open scoped ENNReal BigOperators ComplexOrder Kronecker

/-! ### Generic adaptive SQ transformations and block-sample simulation -/

/-- Post-process every oracle answer `a` to query `φ` via `f φ a` without adding any queries. -/
def transformAnswers {X H : Type} (f : Query X → ℝ → ℝ) :
    SQAlgorithm X H → SQAlgorithm X H
  | .pure a => .pure a
  | .liftBind φ next => .liftBind φ (fun a => transformAnswers f (next (f φ a)))

theorem isQueryBounded_transformAnswers {X H : Type} (f : Query X → ℝ → ℝ)
    {A : SQAlgorithm X H} {q : ℕ} (hq : A.IsQueryBounded q) :
    (transformAnswers f A).IsQueryBounded q := by
  induction hq with
  | pure a n => exact .pure a n
  | liftBind φ next n _ ih => exact .liftBind φ _ n (fun a => ih (f φ a))

theorem supportWith_transformAnswers_subset {X H : Type} (f : Query X → ℝ → ℝ)
    {possible possible' : Query X → Set ℝ}
    (hf : ∀ φ a, a ∈ possible' φ → f φ a ∈ possible φ) (A : SQAlgorithm X H) :
    OracleComp.supportWith possible' (transformAnswers f A) ⊆
      OracleComp.supportWith possible A := by
  induction A with
  | pure a => exact Set.Subset.rfl
  | liftBind φ next ih =>
    intro h hh
    simp only [transformAnswers, OracleComp.supportWith, Set.mem_iUnion] at hh ⊢
    obtain ⟨a, ha, hh'⟩ := hh
    exact ⟨f φ a, hf φ a ha, ih (f φ a) hh'⟩

/-- Pull back queries of an SQ algorithm on `Y` along `g : X → Y`, preserving query count. -/
def pullBackQueries {X Y H : Type} (g : X → Y) :
    SQAlgorithm Y H → SQAlgorithm X H
  | .pure a => .pure a
  | .liftBind φ next =>
      .liftBind ⟨fun x b => φ (g x) b, fun x b => φ.abs_le_one (g x) b⟩
        (fun a => pullBackQueries g (next a))

theorem isQueryBounded_pullBackQueries {X Y H : Type} (g : X → Y)
    {A : SQAlgorithm Y H} {q : ℕ} (hq : A.IsQueryBounded q) :
    (pullBackQueries g A).IsQueryBounded q := by
  induction hq with
  | pure a n => exact .pure a n
  | liftBind φ next n _ ih => exact .liftBind _ _ n (fun a => ih a)

theorem supportWith_pullBackQueries_subset {X Y H : Type} (g : X → Y)
    {possibleX : Query X → Set ℝ} {possibleY : Query Y → Set ℝ}
    (hg : ∀ φ : Query Y,
      possibleX ⟨fun x b => φ (g x) b, fun x b => φ.abs_le_one (g x) b⟩ ⊆ possibleY φ)
    (A : SQAlgorithm Y H) :
    OracleComp.supportWith possibleX (pullBackQueries g A) ⊆
      OracleComp.supportWith possibleY A := by
  induction A with
  | pure a => exact Set.Subset.rfl
  | liftBind φ next ih =>
    intro h hh
    simp only [pullBackQueries, OracleComp.supportWith, Set.mem_iUnion] at hh ⊢
    obtain ⟨a, ha, hh'⟩ := hh
    exact ⟨a, hg φ ha, ih a hh'⟩

/-- Run an SQ algorithm `A` on `n` independent blocks of data, answering each query `φ` via an
estimator `est φ block`. -/
noncomputable def simulateWith {X B H : Type} (est : Query X → B → ℝ) :
    (n : ℕ) → (Fin n → B) → SQAlgorithm X H → H
  | _, _, .pure a => a
  | 0, _, .liftBind _ next => OracleComp.interpret (m := Id) (fun _ => (0 : ℝ)) (next 0)
  | n + 1, blocks, .liftBind φ next =>
      simulateWith est n (Fin.tail blocks) (next (est φ (blocks 0)))

@[simp] private theorem simulateWith_pure {X B H : Type} (est : Query X → B → ℝ) (n : ℕ)
    (blocks : Fin n → B) (a : H) :
    simulateWith est n blocks (pure a : SQAlgorithm X H) = a := by
  cases n <;> rfl

/-- Union bound along an adaptive run of `simulateWith` on `n` independent blocks from `P`. -/
theorem toOuterMeasure_simulateWith_notMem_le {X B H : Type} [Finite B]
    (est : Query X → B → ℝ) {A : SQAlgorithm X H} {n : ℕ} (hA : A.IsQueryBounded n)
    {possible : Query X → Set ℝ} {good : Set H}
    (hgood : OracleComp.supportWith possible A ⊆ good) (P : PMF B) {β : ℝ≥0∞}
    (hP : ∀ φ, P.toOuterMeasure { b | est φ b ∉ possible φ } ≤ β) :
    (PMF.pi fun _ : Fin n => P).toOuterMeasure { b | simulateWith est n b A ∉ good } ≤ n * β := by
  induction hA generalizing good with
  | pure a n =>
    simp [hgood rfl]
  | liftBind φ next n _ ih =>
    rw [PMF.pi_fin_succ]
    refine (PMF.toOuterMeasure_bind_failure_le _ _ { s | est φ s ∈ possible φ } _
      ((n : ℝ≥0∞) * β) fun s _ hs => ?_).trans ?_
    · rw [PMF.toOuterMeasure_map_apply]
      exact ih (est φ s) fun _ hh => hgood (Set.mem_biUnion hs hh)
    · rw [Set.compl_ofPred]
      calc P.toOuterMeasure { s | est φ s ∉ possible φ } + (n : ℝ≥0∞) * β
          ≤ β + (n : ℝ≥0∞) * β := add_le_add (hP φ) le_rfl
        _ = ((n + 1 : ℕ) : ℝ≥0∞) * β := by
            rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- Helper: empirical mean failure bound for any `PMF (X × Bool)` via Hoeffding's inequality. -/
theorem toOuterMeasure_empirical_sub_expect_gt_le {X : Type} [Fintype X]
    (P : PMF (X × Bool)) (m : ℕ) (φ : Query X) {γ : ℝ} (hγ : 0 ≤ γ) :
    (PMF.pi fun _ : Fin m => P).toOuterMeasure
      { s | γ < |empirical φ s - ∑ p : X × Bool, (P p).toReal * φ p.1 p.2| } ≤
        ENNReal.ofReal (2 * Real.exp (-(m * γ ^ 2) / 2)) := by
  refine (measure_mono fun s hs => ?_).trans
    (PMF.pi_abs_sum_div_sub_sum_mul_ge_le P (fun p => φ p.1 p.2)
      (fun p => φ.abs_le_one p.1 p.2) hγ)
  simp only [Set.mem_ofPred_eq] at hs ⊢
  exact le_of_lt hs

/-! ### Section 3.1: Classification noise (Theorem 3.1, Kearns 1998) -/

/-- Under classification noise at rate `η`, a p-concept `c` has noisy conditional mean
`c_η(x) = (1 - 2 η) · c(x)`. -/
noncomputable def classNoisePConcept {X : Type*} (η : ℝ) (c : X → ℝ) : X → ℝ :=
  fun x => (1 - 2 * η) * c x

theorem isPConcept_classNoise {X : Type*} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    {c : X → ℝ} (hc : IsPConcept c) :
    IsPConcept (classNoisePConcept η c) := by
  intro x
  rw [classNoisePConcept, abs_mul, abs_of_nonneg (by linarith)]
  calc (1 - 2 * η) * |c x| ≤ 1 * 1 := mul_le_mul (by linarith) (hc x) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The null query expectation `E_{x ∼ D}[(φ(x, false) + φ(x, true)) / 2]`. -/
noncomputable def nullExpect {X : Type} [Fintype X] (D : PMF X) (φ : Query X) : ℝ :=
  ∑ x, (D x).toReal * ((φ x false + φ x true) / 2)

/-- Exact relation between classification-noisy and noiseless query expectations:
`φ[c_η] = (1 - 2 η) · φ[c] + 2 η · nullExpect D φ`. -/
theorem pconceptExpect_classNoise {X : Type} [Fintype X] (D : PMF X) (η : ℝ) (c : X → ℝ)
    (φ : Query X) :
    pconceptExpect D (classNoisePConcept η c) φ =
      (1 - 2 * η) * pconceptExpect D c φ + 2 * η * nullExpect D φ := by
  simp only [pconceptExpect_eq_sum, nullExpect, classNoisePConcept, queryCondExpect_eq,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- **Theorem 3.1 (Kearns 1998, SQ oracle with classification noise)**:
if `A` learns `C` under `D` with `q` queries of tolerance `τ` up to squared loss `ε`, then for
every `0 < η < 1 / 2` there is an SQ learner `A'` using at most `q` queries of tolerance
`τ · (1 - 2 η)` against a classification-noise SQ oracle at rate `η` that learns `C` up to `ε`. -/
theorem classificationNoise_sq_simulation {X H : Type} [Fintype X] {D : PMF X}
    {C : Set (X → ℝ)} {eval : H → X → ℝ} {A : SQAlgorithm X H} {q : ℕ}
    (hq : A.IsQueryBounded q) {τ ε η : ℝ} (hη : η < 1 / 2)
    (hA : PConceptSQLearns A eval D C τ ε) :
    ∃ A' : SQAlgorithm X H, A'.IsQueryBounded q ∧
      ∀ c ∈ C, ∀ h ∈ OracleComp.supportWith
        (pconceptValid D (classNoisePConcept η c) (τ * (1 - 2 * η))) A',
        pconceptSqLoss D (eval h) c ≤ ε := by
  have hpos : 0 < 1 - 2 * η := by linarith
  let corrFn : Query X → ℝ → ℝ := fun φ a => (a - 2 * η * nullExpect D φ) / (1 - 2 * η)
  refine ⟨transformAnswers corrFn A, isQueryBounded_transformAnswers corrFn hq, ?_⟩
  intro c hc h hh
  refine hA c hc h (supportWith_transformAnswers_subset corrFn (fun φ a ha => ?_) A hh)
  rw [mem_pconceptValid_iff] at ha ⊢
  rw [pconceptExpect_classNoise] at ha
  have hsub : corrFn φ a - pconceptExpect D c φ =
      (a - ((1 - 2 * η) * pconceptExpect D c φ + 2 * η * nullExpect D φ)) / (1 - 2 * η) := by
    dsimp only [corrFn]
    field_simp [hpos.ne']
    ring
  rw [hsub, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact ha

/-- **Theorem 3.1 (Kearns 1998, noisy training examples)**:
running the noise-corrected simulation of `A` on `q` blocks of `m` classification-noisy examples
fails to achieve squared loss `≤ ε` with probability at most
`q · 2 exp(-m (τ (1 - 2 η))^2 / 2)`. -/
theorem classificationNoise_sample_simulation {X H : Type} [Fintype X] {D : PMF X}
    {C : Set (X → ℝ)} (hC : ∀ c ∈ C, IsPConcept c) {eval : H → X → ℝ}
    {A : SQAlgorithm X H} {q : ℕ} (hq : A.IsQueryBounded q) {τ ε η : ℝ}
    (hτ : 0 ≤ τ) (hη0 : 0 ≤ η) (hη1 : η < 1 / 2)
    (hA : PConceptSQLearns A eval D C τ ε) (m : ℕ) :
    let est : Query X → (Fin m → X × Bool) → ℝ :=
      fun φ s => (empirical φ s - 2 * η * nullExpect D φ) / (1 - 2 * η)
    ∀ c (hc : c ∈ C),
      let noisyEx := pconceptExamplePMF D (classNoisePConcept η c)
        (isPConcept_classNoise hη0 hη1.le (hC c hc))
      (PMF.pi fun _ : Fin q => PMF.pi fun _ : Fin m => noisyEx).toOuterMeasure
        { b | ε < pconceptSqLoss D (eval (simulateWith est q b A)) c } ≤
          q * ENNReal.ofReal (2 * Real.exp (-(m * (τ * (1 - 2 * η)) ^ 2) / 2)) := by
  intro est c hc noisyEx
  have hpos : 0 < 1 - 2 * η := by linarith
  have h := toOuterMeasure_simulateWith_notMem_le est hq
    (good := { h | pconceptSqLoss D (eval h) c ≤ ε }) (hA c hc)
    (PMF.pi fun _ : Fin m => noisyEx)
    (β := ENNReal.ofReal (2 * Real.exp (-(m * (τ * (1 - 2 * η)) ^ 2) / 2))) fun φ => by
      have hexp : ∑ p : X × Bool, (noisyEx p).toReal * φ p.1 p.2 =
          pconceptExpect D (classNoisePConcept η c) φ :=
        (pconceptExpect_eq_sum_examplePMF D _ _ φ).symm
      refine (measure_mono fun s hs => ?_).trans
        (toOuterMeasure_empirical_sub_expect_gt_le noisyEx m φ (mul_nonneg hτ hpos.le))
      simp only [mem_pconceptValid_iff, Set.mem_ofPred_eq, not_le] at hs ⊢
      rw [hexp, pconceptExpect_classNoise]
      have hsub : est φ s - pconceptExpect D c φ =
          (empirical φ s - ((1 - 2 * η) * pconceptExpect D c φ + 2 * η * nullExpect D φ)) /
            (1 - 2 * η) := by
        dsimp only [est]
        field_simp [hpos.ne']
        ring
      rw [hsub, abs_div, abs_of_pos hpos, lt_div_iff₀ hpos] at hs
      exact hs
  simpa only [Set.mem_ofPred_eq, not_le] using h

/-! ### Section 3.1: Malicious noise (Theorem 3.2, Aslam–Decatur 1998) -/

/-- The mixture distribution `(1 - η) P + η Q` on `X × Bool` for malicious noise at rate `η`. -/
noncomputable def maliciousMixturePMF {X : Type*} (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (P Q : PMF (X × Bool)) : PMF (X × Bool) :=
  ⟨fun p => ENNReal.ofReal (1 - η) * P p + ENNReal.ofReal η * Q p, by
    rw [CompleteLattice.summable.hasSum_iff, tsum_add, ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_left, P.tsum_coe, Q.tsum_coe, mul_one, mul_one,
      ← ENNReal.ofReal_add (by linarith) hη0]
    have h1 : (1 - η) + η = 1 := by ring
    rw [h1, ENNReal.ofReal_one]⟩

theorem maliciousMixturePMF_apply {X : Type*} (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (P Q : PMF (X × Bool)) (p : X × Bool) :
    maliciousMixturePMF η hη0 hη1 P Q p =
      ENNReal.ofReal (1 - η) * P p + ENNReal.ofReal η * Q p := by
  rfl

/-- Query expectation under the maliciously corrupted distribution `(1 - η) P + η Q`. -/
noncomputable def pmfQueryExpect {X : Type} [Fintype X] (P : PMF (X × Bool)) (φ : Query X) : ℝ :=
  ∑ p : X × Bool, (P p).toReal * φ p.1 p.2

theorem pmfQueryExpect_maliciousMixture {X : Type} [Fintype X] {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (P Q : PMF (X × Bool)) (φ : Query X) :
    pmfQueryExpect (maliciousMixturePMF η hη0 hη1 P Q) φ =
      (1 - η) * pmfQueryExpect P φ + η * pmfQueryExpect Q φ := by
  simp only [pmfQueryExpect, maliciousMixturePMF_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : ENNReal.ofReal (1 - η) * P p ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (P.apply_ne_top p)
  have h2 : ENNReal.ofReal η * Q p ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Q.apply_ne_top p)
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hη0]
  ring

theorem abs_pmfQueryExpect_le_one {X : Type} [Fintype X] (P : PMF (X × Bool)) (φ : Query X) :
    |pmfQueryExpect P φ| ≤ 1 := by
  calc |pmfQueryExpect P φ|
      ≤ ∑ p : X × Bool, |(P p).toReal * φ p.1 p.2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p : X × Bool, (P p).toReal * |φ p.1 p.2| := by
        refine Finset.sum_congr rfl fun p _ => by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ p : X × Bool, (P p).toReal * 1 :=
        Finset.sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_left (φ.abs_le_one p.1 p.2) ENNReal.toReal_nonneg
    _ = 1 := by simp only [mul_one, Cslib.Probability.PMF.sum_toReal]

/-- Malicious noise at rate `η` shifts any `[-1, 1]`-valued query expectation by at most `2 η`. -/
theorem abs_maliciousExpect_sub_le {X : Type} [Fintype X] {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (P Q : PMF (X × Bool)) (φ : Query X) :
    |pmfQueryExpect (maliciousMixturePMF η hη0 hη1 P Q) φ - pmfQueryExpect P φ| ≤ 2 * η := by
  rw [pmfQueryExpect_maliciousMixture]
  have heq : (1 - η) * pmfQueryExpect P φ + η * pmfQueryExpect Q φ - pmfQueryExpect P φ =
      η * (pmfQueryExpect Q φ - pmfQueryExpect P φ) := by ring
  rw [heq, abs_mul, abs_of_nonneg hη0]
  have hdiff : |pmfQueryExpect Q φ - pmfQueryExpect P φ| ≤ 2 := by
    calc |pmfQueryExpect Q φ - pmfQueryExpect P φ|
        ≤ |pmfQueryExpect Q φ| + |pmfQueryExpect P φ| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (abs_pmfQueryExpect_le_one Q φ) (abs_pmfQueryExpect_le_one P φ)
      _ = 2 := by norm_num
  nlinarith

/-- For `[0, 1]`-valued queries (Aslam–Decatur 1998 convention), malicious noise at rate `η` shifts
query expectations by at most `η`. -/
theorem abs_maliciousExpect_sub_le_of_nonneg {X : Type} [Fintype X] {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (P Q : PMF (X × Bool)) (φ : Query X)
    (hφ0 : ∀ x b, 0 ≤ φ x b) :
    |pmfQueryExpect (maliciousMixturePMF η hη0 hη1 P Q) φ - pmfQueryExpect P φ| ≤ η := by
  rw [pmfQueryExpect_maliciousMixture]
  have heq : (1 - η) * pmfQueryExpect P φ + η * pmfQueryExpect Q φ - pmfQueryExpect P φ =
      η * (pmfQueryExpect Q φ - pmfQueryExpect P φ) := by ring
  rw [heq, abs_mul, abs_of_nonneg hη0]
  have hnn (R : PMF (X × Bool)) : 0 ≤ pmfQueryExpect R φ :=
    Finset.sum_nonneg fun p _ => mul_nonneg ENNReal.toReal_nonneg (hφ0 p.1 p.2)
  have hle (R : PMF (X × Bool)) : pmfQueryExpect R φ ≤ 1 :=
    (le_abs_self _).trans (abs_pmfQueryExpect_le_one R φ)
  have hdiff : |pmfQueryExpect Q φ - pmfQueryExpect P φ| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hnn P, hnn Q, hle P, hle Q]
  nlinarith

/-- **Theorem 3.2 (Aslam–Decatur 1998, repaired sharp form for `[-1, 1]`-valued queries)**:
if `A` learns `C` under `D` with `q` queries of tolerance `τ` and `2 η < τ`, then `A` itself learns
`C` against any malicious-noise SQ oracle at rate `η` using tolerance `τ - 2 η`. -/
theorem maliciousNoise_sq_simulation {X H : Type} [Fintype X] {D : PMF X}
    {C : Set (X → ℝ)} (hC : ∀ c ∈ C, IsPConcept c) {eval : H → X → ℝ}
    {A : SQAlgorithm X H} {τ ε η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hA : PConceptSQLearns A eval D C τ ε) :
    ∀ c (hc : c ∈ C), ∀ Q : PMF (X × Bool),
      let M := maliciousMixturePMF η hη0 hη1 (pconceptExamplePMF D c (hC c hc)) Q
      ∀ h ∈ OracleComp.supportWith (fun φ => { a | |a - pmfQueryExpect M φ| ≤ τ - 2 * η }) A,
        pconceptSqLoss D (eval h) c ≤ ε := by
  intro c hc Q M h hh
  refine hA c hc h (OracleComp.supportWith_mono (fun φ a ha => ?_) A hh)
  simp only [Set.mem_ofPred_eq] at ha
  rw [mem_pconceptValid_iff]
  rw [pconceptExpect_eq_sum_examplePMF D c (hC c hc) φ]
  change |a - pmfQueryExpect (pconceptExamplePMF D c (hC c hc)) φ| ≤ τ
  have hshift := abs_maliciousExpect_sub_le hη0 hη1 (pconceptExamplePMF D c (hC c hc)) Q φ
  have htri : |a - pmfQueryExpect (pconceptExamplePMF D c (hC c hc)) φ| ≤
      |a - pmfQueryExpect M φ| +
        |pmfQueryExpect M φ - pmfQueryExpect (pconceptExamplePMF D c (hC c hc)) φ| := by
    have := abs_add_le (a - pmfQueryExpect M φ)
      (pmfQueryExpect M φ - pmfQueryExpect (pconceptExamplePMF D c (hC c hc)) φ)
    simpa only [sub_add_sub_cancel] using this
  linarith

/-- **Theorem 3.2 (sample-based malicious noise simulation, `[-1, 1]`-valued queries)**:
under `2 η ≤ τ`, running `A` on `q` blocks of `m` maliciously corrupted examples fails with
probability at most `q · 2 exp(-m (τ - 2 η)^2 / 2)`. -/
theorem maliciousNoise_sample_simulation {X H : Type} [Fintype X] {D : PMF X}
    {C : Set (X → ℝ)} (hC : ∀ c ∈ C, IsPConcept c) {eval : H → X → ℝ}
    {A : SQAlgorithm X H} {q : ℕ} (hq : A.IsQueryBounded q) {τ ε η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (h2η : 2 * η ≤ τ)
    (hA : PConceptSQLearns A eval D C τ ε) (m : ℕ) :
    ∀ c (hc : c ∈ C), ∀ Q : PMF (X × Bool),
      let M := maliciousMixturePMF η hη0 hη1 (pconceptExamplePMF D c (hC c hc)) Q
      (PMF.pi fun _ : Fin q => PMF.pi fun _ : Fin m => M).toOuterMeasure
        { b | ε < pconceptSqLoss D (eval (simulateWith empirical q b A)) c } ≤
          q * ENNReal.ofReal (2 * Real.exp (-(m * (τ - 2 * η) ^ 2) / 2)) := by
  intro c hc Q M
  have h := toOuterMeasure_simulateWith_notMem_le empirical hq
    (good := { h | pconceptSqLoss D (eval h) c ≤ ε })
    (maliciousNoise_sq_simulation hC hη0 hη1 hA c hc Q)
    (PMF.pi fun _ : Fin m => M)
    (β := ENNReal.ofReal (2 * Real.exp (-(m * (τ - 2 * η) ^ 2) / 2))) fun φ => by
      refine (measure_mono fun s hs => ?_).trans
        (toOuterMeasure_empirical_sub_expect_gt_le M m φ (by linarith))
      simp only [Set.mem_ofPred_eq, not_le] at hs ⊢
      exact hs
  simpa only [Set.mem_ofPred_eq, not_le] using h

/-- **Theorem 3.2 (Aslam–Decatur 1998, `[0, 1]`-valued queries)**:
if every query of `A` takes values in `[0, 1]`, tolerance `τ - η` suffices against malicious noise
at rate `η`. -/
theorem maliciousNoise_unitInterval_sq_simulation {X H : Type} [Fintype X] {D : PMF X}
    {C : Set (X → ℝ)} (hC : ∀ c ∈ C, IsPConcept c) {eval : H → X → ℝ}
    {A : SQAlgorithm X H} (hnonneg : OracleComp.QueriesSatisfy (fun φ => ∀ x b, 0 ≤ φ x b) A)
    {τ ε η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hA : PConceptSQLearns A eval D C τ ε) :
    ∀ c (hc : c ∈ C), ∀ Q : PMF (X × Bool),
      let M := maliciousMixturePMF η hη0 hη1 (pconceptExamplePMF D c (hC c hc)) Q
      ∀ h ∈ OracleComp.supportWith (fun φ => { a | |a - pmfQueryExpect M φ| ≤ τ - η }) A,
        pconceptSqLoss D (eval h) c ≤ ε := by
  intro c hc Q M h hh
  refine hA c hc h ?_
  have hsub : ∀ A' : SQAlgorithm X H,
      OracleComp.QueriesSatisfy (fun φ => ∀ x b, 0 ≤ φ x b) A' →
      OracleComp.supportWith (fun φ => { a | |a - pmfQueryExpect M φ| ≤ τ - η }) A' ⊆
        OracleComp.supportWith (pconceptValid D c τ) A' := by
    intro A'
    induction A' with
    | pure a => intro _; exact Set.Subset.rfl
    | liftBind φ next ih =>
      intro hq' out hout
      rw [OracleComp.QueriesSatisfy, OracleComp.IsCostBounded.liftBind_iff] at hq'
      have hφ : ∀ x b, 0 ≤ φ x b := by
        have hcost := hq'.1
        simp only [Nat.le_zero, ite_eq_left_iff, one_ne_zero, imp_false, not_not] at hcost
        exact hcost
      simp only [OracleComp.supportWith, Set.mem_iUnion] at hout ⊢
      obtain ⟨a, ha, hout'⟩ := hout
      refine ⟨a, ?_, ih a (by rw [OracleComp.QueriesSatisfy]; simpa [hφ] using hq'.2 a) hout'⟩
      simp only [Set.mem_ofPred_eq] at ha
      rw [mem_pconceptValid_iff]
      rw [pconceptExpect_eq_sum_examplePMF D c (hC c hc) φ]
      change |a - pmfQueryExpect (pconceptExamplePMF D c (hC c hc)) φ| ≤ τ
      have hshift := abs_maliciousExpect_sub_le_of_nonneg hη0 hη1
        (pconceptExamplePMF D c (hC c hc)) Q φ hφ
      have htri : |a - pmfQueryExpect (pconceptExamplePMF D c (hC c hc)) φ| ≤
          |a - pmfQueryExpect M φ| +
            |pmfQueryExpect M φ - pmfQueryExpect (pconceptExamplePMF D c (hC c hc)) φ| := by
        have := abs_add_le (a - pmfQueryExpect M φ)
          (pmfQueryExpect M φ - pmfQueryExpect (pconceptExamplePMF D c (hC c hc)) φ)
        simpa only [sub_add_sub_cancel] using this
      linarith
  exact hsub A hnonneg hh

/-- **Counterexample to literal `η < τ` for `[-1, 1]`-valued queries in Theorem 3.2
(`main.tex:206-208`)**:
on `Fin 100` under the uniform distribution `D`, `{f₀, f₁}` (with `f₀ ≡ -1`, `f₁(0) = 1`,
`f₁(x ≠ 0) = -1`) is learned to error `0` by a `1`-query noiseless SQ learner of tolerance
`τ = 999 / 100000`, yet for malicious noise rate `η = 1 / 101 < τ`, there exist adversarial
distributions `Q₀, Q₁` producing identical corrupted distributions, so no learner (even with `0`
tolerance and arbitrary query budget) can achieve squared loss `ε = 1 / 200`. -/
theorem maliciousNoise_literal_counterexample :
    let X := Fin 100
    let D : PMF X := PMF.uniformOfFintype X
    let f₀ : X → ℝ := fun _ => -1
    let f₁ : X → ℝ := fun x => if x = 0 then 1 else -1
    let C : Set (X → ℝ) := {f₀, f₁}
    let η : ℝ := 1 / 101
    let τ : ℝ := 999 / 100000
    let ε : ℝ := 1 / 200
    (0 < η ∧ η < τ) ∧
    (∃ A : SQAlgorithm X (X → ℝ), A.IsQueryBounded 1 ∧ PConceptSQLearns A id D C τ 0) ∧
    (∃ Q₀ Q₁ : PMF (X × Bool),
      maliciousMixturePMF η (by norm_num) (by norm_num)
        (pconceptExamplePMF D f₀ (fun _ => by norm_num)) Q₀ =
      maliciousMixturePMF η (by norm_num) (by norm_num)
        (pconceptExamplePMF D f₁ (fun x => by dsimp only [f₁]; split_ifs <;> norm_num)) Q₁ ∧
      ∀ h : X → ℝ, ε < pconceptSqLoss D h f₀ ∨ ε < pconceptSqLoss D h f₁) := by
  dsimp only
  set X := Fin 100
  set D : PMF X := PMF.uniformOfFintype X
  set f₀ : X → ℝ := fun _ => -1
  set f₁ : X → ℝ := fun x => if x = 0 then 1 else -1
  have hf₀ : IsPConcept f₀ := fun _ => by norm_num [f₀]
  have hf₁ : IsPConcept f₁ := fun x => by dsimp only [f₁]; split_ifs <;> norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · -- A 1-query noiseless SQ learner learns `{f₀, f₁}` to error `0` with `τ = 999/100000`.
    let φ₀ : Query X :=
      ⟨fun x b => if x = 0 then (if b then -1 else 1) else 0,
       fun x b => by split_ifs <;> norm_num⟩
    let A : SQAlgorithm X (X → ℝ) := do
      let a ← OracleComp.query (spec := spec X) φ₀
      pure (if 0 ≤ a then f₁ else f₀)
    have hq : A.IsQueryBounded 1 :=
      (OracleComp.IsCostBounded.query φ₀).bind (fun _ => .pure _ 0)
    have hexp0 : pconceptExpect D f₀ φ₀ = -1 / 100 := by
      simp only [pconceptExpect_eq_sum, queryCondExpect_eq, φ₀, f₀, D, PMF.uniformOfFintype_apply,
        X, Fintype.card_fin]
      rw [Finset.sum_eq_single (0 : Fin 100)]
      · simp only [↓reduceIte, Bool.false_eq_true, ENNReal.toReal_inv]
        norm_num
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hexp1 : pconceptExpect D f₁ φ₀ = 1 / 100 := by
      simp only [pconceptExpect_eq_sum, queryCondExpect_eq, φ₀, f₁, D, PMF.uniformOfFintype_apply,
        X, Fintype.card_fin]
      rw [Finset.sum_eq_single (0 : Fin 100)]
      · simp only [↓reduceIte, Bool.false_eq_true, ENNReal.toReal_inv]
        norm_num
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ 0) h
    refine ⟨A, hq, fun c hc h hh => ?_⟩
    rw [OracleComp.mem_supportWith_bind_iff] at hh
    obtain ⟨a, ha, hh⟩ := hh
    rw [OracleComp.supportWith_query] at ha
    rw [OracleComp.eq_of_mem_supportWith_pure hh]
    rw [mem_pconceptValid_iff] at ha
    rcases hc with rfl | rfl
    · rw [hexp0] at ha
      have hneg : ¬ (0 ≤ a) := by linarith [(abs_le.mp ha).2]
      simp only [id_eq, ite_eq_right hneg]
      rw [pconceptSqLoss_self]
    · rw [hexp1] at ha
      have hpos : 0 ≤ a := by linarith [(abs_le.mp ha).1]
      simp only [id_eq, ite_eq_left hpos]
      rw [pconceptSqLoss_self]
  · -- Identical malicious distributions under `Q₀ = δ_{(0, false)}`, `Q₁ = δ_{(0, true)}`.
    refine ⟨PMF.pure (0, false), PMF.pure (0, true), ?_, ?_⟩
    · ext ⟨x, b⟩
      rw [maliciousMixturePMF_apply, maliciousMixturePMF_apply]
      have h0 : pconceptExamplePMF D f₀ hf₀ (x, b) = D x * pconceptLabelPMF (f₀ x) (hf₀ x) b :=
        pconceptExamplePMF_apply D f₀ hf₀ x b
      have h1 : pconceptExamplePMF D f₁ hf₁ (x, b) = D x * pconceptLabelPMF (f₁ x) (hf₁ x) b :=
        pconceptExamplePMF_apply D f₁ hf₁ x b
      change ENNReal.ofReal (1 - 1 / 101) * pconceptExamplePMF D f₀ hf₀ (x, b) +
          ENNReal.ofReal (1 / 101) * PMF.pure (0, false) (x, b) =
        ENNReal.ofReal (1 - 1 / 101) * pconceptExamplePMF D f₁ hf₁ (x, b) +
          ENNReal.ofReal (1 / 101) * PMF.pure (0, true) (x, b)
      rw [h0, h1]
      simp only [PMF.pure_apply, D, PMF.uniformOfFintype_apply, X, Fintype.card_fin]
      by_cases hx : x = 0
      · subst hx
        have hinv : ((100 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (100 : ℝ)⁻¹ := by
          rw [Nat.cast_ofNat, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
        have hprod : (1 - (1 : ℝ) / 101) * (100 : ℝ)⁻¹ = (1 : ℝ) / 101 := by norm_num
        cases b
        · simp only [f₀, f₁, ↓reduceIte, pconceptLabelPMF_false, Prod.mk.injEq, true_and,
            Bool.false_eq_true, mul_zero, add_zero, mul_one, hinv]
          rw [show ((1 : ℝ) + -1) / 2 = 0 by norm_num, show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
            ENNReal.ofReal_zero, ENNReal.ofReal_one, mul_zero, mul_zero, zero_add, mul_one,
            ← ENNReal.ofReal_mul (by norm_num), hprod]
        · simp only [f₀, f₁, ↓reduceIte, pconceptLabelPMF_true, Prod.mk.injEq, true_and,
            Bool.true_eq_false, mul_zero, add_zero, mul_one, hinv]
          rw [show ((1 : ℝ) - -1) / 2 = 1 by norm_num, show ((1 : ℝ) - 1) / 2 = 0 by norm_num,
            ENNReal.ofReal_zero, ENNReal.ofReal_one, mul_zero, mul_zero, zero_add, mul_one,
            ← ENNReal.ofReal_mul (by norm_num), hprod]
      · cases b <;>
          simp only [f₀, f₁, hx, ↓reduceIte, pconceptLabelPMF_false, pconceptLabelPMF_true,
            Prod.mk.injEq, false_and, mul_zero, add_zero]
    · intro h
      have hsum : (2 : ℝ) / 100 ≤ pconceptSqLoss D h f₀ + pconceptSqLoss D h f₁ := by
        have h0 : (D 0).toReal * ((h 0 - f₀ 0) * (h 0 - f₀ 0)) ≤ pconceptSqLoss D h f₀ := by
          rw [pconceptSqLoss_eq_sum]
          exact Finset.single_le_sum (f := fun x => (D x).toReal * ((h x - f₀ x) * (h x - f₀ x)))
            (fun x _ => mul_nonneg ENNReal.toReal_nonneg (mul_self_nonneg _)) (Finset.mem_univ 0)
        have h1 : (D 0).toReal * ((h 0 - f₁ 0) * (h 0 - f₁ 0)) ≤ pconceptSqLoss D h f₁ := by
          rw [pconceptSqLoss_eq_sum]
          exact Finset.single_le_sum (f := fun x => (D x).toReal * ((h x - f₁ x) * (h x - f₁ x)))
            (fun x _ => mul_nonneg ENNReal.toReal_nonneg (mul_self_nonneg _)) (Finset.mem_univ 0)
        have hD0 : (D 0).toReal = 1 / 100 := by
          simp [D, X, PMF.uniformOfFintype_apply]
        rw [hD0] at h0 h1
        simp only [f₀, f₁, ↓reduceIte] at h0 h1
        nlinarith [sq_nonneg (h 0)]
      by_contra hnot
      push Not at hnot
      linarith [hnot.1, hnot.2]

/-! ### Section 3.2: Depolarizing noise (Definition 3.3 & Theorem 3.4) -/

/-- **Definition 3.3 (Depolarizing noise)**:
`Λ_η(ρ) = (1 - η) ρ + η (I / 2^n)`. -/
noncomputable def depolarizingChannel (n : ℕ) (η : ℝ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((1 - η : ℝ) : ℂ) • ρ + (η : ℂ) • maximallyMixedMatrix n

theorem isDensityMatrix_depolarizingChannel {n : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (depolarizingChannel n η ρ) := by
  refine ⟨?_, ?_⟩
  · have h1 : (0 : ℂ) ≤ ((1 - η : ℝ) : ℂ) :=
      Complex.nonneg_iff.mpr ⟨by simp; linarith, by simp⟩
    have h2 : (0 : ℂ) ≤ (η : ℂ) :=
      Complex.nonneg_iff.mpr ⟨by simp [hη0], by simp⟩
    exact (hρ.posSemidef.smul h1).add ((isDensityMatrix_maximallyMixedMatrix n).posSemidef.smul h2)
  · simp only [depolarizingChannel, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      hρ.trace_eq_one, (isDensityMatrix_maximallyMixedMatrix n).trace_eq_one, mul_one]
    exact_mod_cast (by ring : (1 - η) + η = 1)

/-- The depolarizing channel acting on `QuantumState n`. -/
noncomputable def depolarizingState {n : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ρ : QuantumState n) : QuantumState n :=
  ⟨depolarizingChannel n η ρ.val, isDensityMatrix_depolarizingChannel hη0 hη1 ρ.prop⟩

theorem quantumPConcept_depolarizingChannel {n : ℕ} (η : ℝ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (M : TwoOutcomePOVM n) :
    quantumPConcept (depolarizingChannel n η ρ) M =
      (1 - η) * quantumPConcept ρ M + η * quantumPConcept (maximallyMixedMatrix n) M :=
  quantumPConcept_convex_comb (1 - η) η (by ring) ρ (maximallyMixedMatrix n) M

theorem pconceptExpect_depolarizingChannel {n : ℕ} {E : Type} [Fintype E]
    (meas : E → TwoOutcomePOVM n) (D : PMF E) (η : ℝ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (φ : Query E) :
    pconceptExpect D (fun e => quantumPConcept (depolarizingChannel n η ρ) (meas e)) φ =
      (1 - η) * pconceptExpect D (fun e => quantumPConcept ρ (meas e)) φ +
        η * pconceptExpect D (fun e => quantumPConcept (maximallyMixedMatrix n) (meas e)) φ := by
  simp only [pconceptExpect_eq_sum, quantumPConcept_depolarizingChannel, queryCondExpect_eq,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

/-- **Theorem 3.4 (Depolarizing noise, finite-distribution SQ oracle)**:
given any `q`-query SQ learner `A` learning a class `F` of `n`-qubit states under `D` with
tolerance `τ` up to squared loss `ε`, for any `0 < η < 1` there is a `q`-query SQ learner `A'`
learning `F` from depolarizing-noise SQ access to `Λ_η(ρ)` using tolerance `τ (1 - η)`. -/
theorem depolarizingNoise_sq_simulation {n : ℕ} {E : Type} [Fintype E]
    (meas : E → TwoOutcomePOVM n) {D : PMF E} {F : Set (QuantumState n)}
    {A : SQAlgorithm E (QuantumState n)} {q : ℕ} (hq : A.IsQueryBounded q)
    {τ ε η : ℝ} (hη : η < 1) (hA : QuantumSQLearns meas A D F τ ε) :
    ∃ A' : SQAlgorithm E (QuantumState n), A'.IsQueryBounded q ∧
      ∀ ρ ∈ F, ∀ h ∈ OracleComp.supportWith
        (pconceptValid D (fun e => quantumPConcept (depolarizingChannel n η ρ.val) (meas e))
          (τ * (1 - η))) A',
        pconceptSqLoss D (fun e => quantumPConcept h.val (meas e))
          (fun e => quantumPConcept ρ.val (meas e)) ≤ ε := by
  have hpos : 0 < 1 - η := by linarith
  let mmExp : Query E → ℝ :=
    fun φ => pconceptExpect D (fun e => quantumPConcept (maximallyMixedMatrix n) (meas e)) φ
  let corrFn : Query E → ℝ → ℝ := fun φ a => (a - η * mmExp φ) / (1 - η)
  refine ⟨transformAnswers corrFn A, isQueryBounded_transformAnswers corrFn hq, ?_⟩
  intro ρ hρ h hh
  refine hA _ ⟨ρ, hρ, rfl⟩ h (supportWith_transformAnswers_subset corrFn (fun φ a ha => ?_) A hh)
  rw [mem_pconceptValid_iff] at ha ⊢
  rw [pconceptExpect_depolarizingChannel] at ha
  have hsub : corrFn φ a - pconceptExpect D (fun e => quantumPConcept ρ.val (meas e)) φ =
      (a - ((1 - η) * pconceptExpect D (fun e => quantumPConcept ρ.val (meas e)) φ +
        η * mmExp φ)) / (1 - η) := by
    dsimp only [corrFn]
    field_simp [hpos.ne']
    ring
  rw [hsub, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact ha

/-- **Theorem 3.4 (general probability-measure version)**:
for any probability measure `μ` over measurements (including continuous distributions), if
`e ↦ queryCondExpect φ e (f_ρ e)` and `e ↦ queryCondExpect φ e (f_{I/2^n} e)` are `μ`-integrable,
then `q` noisy queries of tolerance `τ (1 - η)` simulate `A` exactly. -/
theorem depolarizingNoise_measure_sq_simulation {n : ℕ} {E : Type} [MeasurableSpace E]
    (meas : E → TwoOutcomePOVM n) {μ : Measure E} {F : Set (QuantumState n)}
    {A : SQAlgorithm E (QuantumState n)} {q : ℕ} (hq : A.IsQueryBounded q)
    {τ ε η : ℝ} (hη : η < 1)
    (hint : ∀ ρ ∈ F, ∀ φ : Query E,
      Integrable (fun e => queryCondExpect φ e (quantumPConcept ρ.val (meas e))) μ)
    (hintMM : ∀ φ : Query E,
      Integrable (fun e => queryCondExpect φ e (quantumPConcept (maximallyMixedMatrix n) (meas e)))
        μ)
    (hA : MeasureQuantumSQLearns meas A μ F τ ε) :
    ∃ A' : SQAlgorithm E (QuantumState n), A'.IsQueryBounded q ∧
      ∀ ρ ∈ F, ∀ h ∈ OracleComp.supportWith
        (measurePConceptValid μ (fun e => quantumPConcept (depolarizingChannel n η ρ.val) (meas e))
          (τ * (1 - η))) A',
        measureSqLoss μ (fun e => quantumPConcept h.val (meas e))
          (fun e => quantumPConcept ρ.val (meas e)) ≤ ε := by
  have hpos : 0 < 1 - η := by linarith
  let mmExp : Query E → ℝ :=
    fun φ => measurePConceptExpect μ
      (fun e => quantumPConcept (maximallyMixedMatrix n) (meas e)) φ
  let corrFn : Query E → ℝ → ℝ := fun φ a => (a - η * mmExp φ) / (1 - η)
  refine ⟨transformAnswers corrFn A, isQueryBounded_transformAnswers corrFn hq, ?_⟩
  intro ρ hρ h hh
  refine hA _ ⟨ρ, hρ, rfl⟩ h (supportWith_transformAnswers_subset corrFn (fun φ a ha => ?_) A hh)
  rw [mem_measurePConceptValid_iff] at ha ⊢
  have hexp : measurePConceptExpect μ
      (fun e => quantumPConcept (depolarizingChannel n η ρ.val) (meas e)) φ =
      (1 - η) * measurePConceptExpect μ (fun e => quantumPConcept ρ.val (meas e)) φ +
        η * mmExp φ := by
    simp only [measurePConceptExpect_eq_integral, mmExp]
    have hpt : (fun e => queryCondExpect φ e (quantumPConcept (depolarizingChannel n η ρ.val)
        (meas e))) =
        fun e => (1 - η) * queryCondExpect φ e (quantumPConcept ρ.val (meas e)) +
          η * queryCondExpect φ e (quantumPConcept (maximallyMixedMatrix n) (meas e)) := by
      funext e
      simp only [quantumPConcept_depolarizingChannel, queryCondExpect_eq]
      ring
    rw [hpt, integral_add ((hint ρ hρ φ).const_mul _) ((hintMM φ).const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hexp] at ha
  have hsub : corrFn φ a - measurePConceptExpect μ (fun e => quantumPConcept ρ.val (meas e)) φ =
      (a - ((1 - η) * measurePConceptExpect μ (fun e => quantumPConcept ρ.val (meas e)) φ +
        η * mmExp φ)) / (1 - η) := by
    dsimp only [corrFn]
    field_simp [hpos.ne']
    ring
  rw [hsub, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact ha

/-! ### Section 3.3 & 3.4: Kraus channels, diamond norm, bounded noise & adjoints -/

/-- A trace-preserving completely positive (CPTP) quantum channel on `n` qubits given in Kraus
representation `Λ(ρ) = ∑ j, K_j ρ K_jᴴ` with `∑ j, K_jᴴ K_j = 1`. -/
structure KrausChannel (n : ℕ) where
  /-- Number of Kraus operators. -/
  numKraus : ℕ
  /-- The Kraus operators `K_j`. -/
  kraus : Fin numKraus → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  /-- Trace preservation: `∑ j, K_jᴴ K_j = 1`. -/
  trace_preserving : ∑ j, (kraus j)ᴴ * kraus j = 1

namespace KrausChannel

/-- Action of a Kraus channel on a matrix: `Λ(ρ) = ∑ j, K_j ρ K_jᴴ`. -/
noncomputable def apply {n : ℕ} (Λ : KrausChannel n)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ j, Λ.kraus j * ρ * (Λ.kraus j)ᴴ

theorem apply_eq {n : ℕ} (Λ : KrausChannel n)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Λ.apply ρ = ∑ j, Λ.kraus j * ρ * (Λ.kraus j)ᴴ := by
  rfl

/-- A Kraus channel preserves density matrices. -/
theorem isDensityMatrix_apply {n : ℕ} (Λ : KrausChannel n)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Λ.apply ρ) := by
  refine ⟨Matrix.posSemidef_sum _ fun j _ => hρ.posSemidef.mul_mul_conjTranspose_same _, ?_⟩
  calc (Λ.apply ρ).trace
      = ∑ j, (Λ.kraus j * ρ * (Λ.kraus j)ᴴ).trace := Matrix.trace_sum _ _
    _ = ∑ j, (((Λ.kraus j)ᴴ * Λ.kraus j) * ρ).trace := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = ((∑ j, (Λ.kraus j)ᴴ * Λ.kraus j) * ρ).trace := by
        rw [← Matrix.trace_sum, ← Finset.sum_mul]
    _ = 1 := by rw [Λ.trace_preserving, Matrix.one_mul, hρ.trace_eq_one]

/-- The `ℂ`-linear superoperator induced by a Kraus channel. -/
noncomputable def toLinearMap {n : ℕ} (Λ : KrausChannel n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ where
  toFun := Λ.apply
  map_add' A B := by
    simp only [apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

/-- The Hilbert–Schmidt adjoint `Λ†(E) = ∑ j, K_jᴴ E K_j` of a Kraus channel. -/
noncomputable def adjoint {n : ℕ} (Λ : KrausChannel n)
    (E : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ j, (Λ.kraus j)ᴴ * E * Λ.kraus j

/-- Exact Hilbert–Schmidt trace duality: `Tr(E · Λ(ρ)) = Tr(Λ†(E) · ρ)`. -/
theorem trace_mul_apply {n : ℕ} (Λ : KrausChannel n)
    (E ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (E * Λ.apply ρ).trace = (Λ.adjoint E * ρ).trace := by
  simp only [apply, adjoint, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc (E * (Λ.kraus j * ρ * (Λ.kraus j)ᴴ)).trace
      = ((E * Λ.kraus j * ρ) * (Λ.kraus j)ᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = ((Λ.kraus j)ᴴ * (E * Λ.kraus j * ρ)).trace := Matrix.trace_mul_comm _ _
    _ = ((Λ.kraus j)ᴴ * E * Λ.kraus j * ρ).trace := by simp only [Matrix.mul_assoc]

/-- The adjoint of a CPTP channel maps any two-outcome POVM `{E, I - E}` to a two-outcome POVM
`{Λ†(E), Λ†(I - E)}`. -/
noncomputable def adjointPOVM {n : ℕ} (Λ : KrausChannel n) (M : TwoOutcomePOVM n) :
    TwoOutcomePOVM n where
  effect b := Λ.adjoint (M.effect b)
  posSemidef b :=
    Matrix.posSemidef_sum _ fun j _ => (M.posSemidef b).conjTranspose_mul_mul_same (Λ.kraus j)
  sum_effect := by
    calc ∑ b : Bool, Λ.adjoint (M.effect b)
        = ∑ j, (Λ.kraus j)ᴴ * (∑ b : Bool, M.effect b) * Λ.kraus j := by
            simp only [adjoint, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_comm
      _ = ∑ j, (Λ.kraus j)ᴴ * Λ.kraus j := by simp only [M.sum_effect, Matrix.mul_one]
      _ = 1 := Λ.trace_preserving

/-- Measurement probabilities pull back cleanly along the channel adjoint:
`Tr(E · Λ(ρ)) = Tr(Λ†(E) · ρ)`. -/
theorem densityProb_apply_eq_adjointPOVM {n : ℕ} (Λ : KrausChannel n) (M : TwoOutcomePOVM n)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (b : Bool) :
    M.densityProb (Λ.apply ρ) b = (Λ.adjointPOVM M).densityProb ρ b := by
  simp only [POVM.densityProb, adjointPOVM, Λ.trace_mul_apply]

theorem quantumPConcept_apply_eq_adjointPOVM {n : ℕ} (Λ : KrausChannel n) (M : TwoOutcomePOVM n)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    quantumPConcept (Λ.apply ρ) M = quantumPConcept ρ (Λ.adjointPOVM M) := by
  simp only [quantumPConcept_eq, densityProb_apply_eq_adjointPOVM]

end KrausChannel

private def sliceMatrix {ι : Type*} (X : Matrix (ι × ι) (ι × ι) ℂ) (k₁ k₂ : ι) :
    Matrix ι ι ℂ :=
  Matrix.of fun a b => X (a, k₁) (b, k₂)

/-- Tensor extension `Φ ⊗ id` of a superoperator `Φ` on `Matrix ι ι ℂ` acting on the first factor
of `Matrix (ι × ι) (ι × ι) ℂ`. -/
noncomputable def tensorIdMap {ι : Type*}
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (X : Matrix (ι × ι) (ι × ι) ℂ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q => Φ (sliceMatrix X p.2 q.2) p.1 q.1

theorem tensorIdMap_kronecker {ι : Type*} (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (A B : Matrix ι ι ℂ) :
    tensorIdMap Φ (A ⊗ₖ B) = Φ A ⊗ₖ B := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  simp only [tensorIdMap, Matrix.of_apply, Matrix.kroneckerMap_apply]
  have hslice : sliceMatrix (A ⊗ₖ B) k₁ k₂ = B k₁ k₂ • A := by
    ext a b
    simp [sliceMatrix, Matrix.kroneckerMap_apply, mul_comm]
  rw [hslice, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- The **diamond norm** `‖Φ‖_◇ = sup { ‖(Φ ⊗ id)(X)‖₁ : ‖X‖₁ ≤ 1 }` of a superoperator `Φ` on
`Matrix ι ι ℂ`. -/
noncomputable def diamondNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : ℝ :=
  sSup { r : ℝ | ∃ X : Matrix (ι × ι) (ι × ι) ℂ,
    X.traceNorm ≤ 1 ∧ r = (tensorIdMap Φ X).traceNorm }

private theorem traceNorm_kronecker_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (a₀ : ι) :
    (A ⊗ₖ Matrix.single a₀ a₀ (1 : ℂ)).traceNorm = A.traceNorm := by
  let V : Matrix (ι × ι) ι ℂ := Matrix.of fun p j => if p.1 = j ∧ p.2 = a₀ then 1 else 0
  have hV_conj (i : ι) (p : ι × ι) : Vᴴ i p = if p.1 = i ∧ p.2 = a₀ then 1 else 0 := by
    rw [Matrix.conjTranspose_apply]
    simp only [V, Matrix.of_apply, apply_ite star, star_one, star_zero]
  have hV : Vᴴ * V = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    simp_rw [hV_conj]
    simp only [V, Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single a₀]
      · by_cases hij : i = j <;> simp [hij]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    · intro x _ hx
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [hx]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hconj : V * A * Vᴴ = A ⊗ₖ Matrix.single a₀ a₀ (1 : ℂ) := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    rw [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
    simp_rw [Matrix.mul_apply, hV_conj]
    simp only [V, Matrix.of_apply]
    by_cases hk1 : k₁ = a₀ <;> by_cases hk2 : k₂ = a₀
    · subst hk1; subst hk2
      rw [Finset.sum_eq_single i₂]
      · rw [Finset.sum_eq_single i₁]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ i₁) h
      · intro y _ hy; simp [hy.symm]
      · intro h; exact absurd (Finset.mem_univ i₂) h
    · simp [hk2, Ne.symm hk2]
    · simp [hk1, Ne.symm hk1]
    · simp [hk1, Ne.symm hk1]
  rw [← hconj]
  exact Matrix.traceNorm_isometry_conj hV A

private theorem norm_entry_le_traceNorm {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix κ κ ℂ) (p q : κ) :
    ‖X p q‖ ≤ X.traceNorm := by
  let u : ℂ := if X p q = 0 then 1 else star (X p q) / ‖X p q‖
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    split_ifs with h0
    · simp
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hu_mul : (u * X p q).re = ‖X p q‖ := by
    dsimp only [u]
    split_ifs with h0
    · simp [h0]
    · have hnorm : (‖X p q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      have hmul : star (X p q) * X p q = ((‖X p q‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hcalc : star (X p q) / (‖X p q‖ : ℂ) * X p q = (‖X p q‖ : ℂ) := by
        rw [div_mul_eq_mul_div, hmul, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hnorm]
      rw [hcalc, Complex.ofReal_re]
  let P : Matrix κ κ ℂ := Matrix.of fun i j => if i = Equiv.swap q p j then 1 else 0
  let D1 : Matrix κ κ ℂ := Matrix.diagonal fun i => if i = q then u else 1
  let D2 : Matrix κ κ ℂ := Matrix.diagonal fun i => if i = q then u else -1
  let U1 : Matrix κ κ ℂ := (D1 * P)ᴴ
  let U2 : Matrix κ κ ℂ := (D2 * P)ᴴ
  have hP_unit : P ∈ Matrix.unitaryGroup κ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply, apply_ite star,
      star_one, star_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single (Equiv.swap q p i)]
    · simp [Equiv.swap_apply_self, eq_comm]
    · intro k _ hk
      have hne : i ≠ Equiv.swap q p k := fun h => hk (by rw [h, Equiv.swap_apply_self])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hD_unit (s : ℂ) (hs : ‖s‖ = 1) :
      (Matrix.diagonal fun i : κ => if i = q then u else s) ∈ Matrix.unitaryGroup κ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
    split_ifs with hij hi
    · rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; norm_num
    · rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hs]; norm_num
    · rfl
  have hconj_unit {W : Matrix κ κ ℂ} (hW : W ∈ Matrix.unitaryGroup κ ℂ) :
      Wᴴ ∈ Matrix.unitaryGroup κ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff.mp hW)
  have hU1 : U1 ∈ Matrix.unitaryGroup κ ℂ :=
    hconj_unit ((Matrix.unitaryGroup κ ℂ).mul_mem (hD_unit 1 (by simp)) hP_unit)
  have hU2 : U2 ∈ Matrix.unitaryGroup κ ℂ :=
    hconj_unit ((Matrix.unitaryGroup κ ℂ).mul_mem (hD_unit (-1) (by simp)) hP_unit)
  have hsum : U1ᴴ + U2ᴴ = (2 : ℂ) • Matrix.single q p u := by
    ext i j
    simp only [U1, U2, Matrix.conjTranspose_conjTranspose, Matrix.add_apply, Matrix.mul_apply,
      D1, D2, P, Matrix.diagonal_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · by_cases hi : i = q
      · subst hi
        have hswap : (i = Equiv.swap i p j) ↔ (p = j) := by
          rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, eq_comm]
        simp only [↓reduceIte, hswap]
        by_cases hj : p = j
        · subst hj; simp; ring
        · simp [hj]
      · simp only [hi, Ne.symm hi, ↓reduceIte, one_mul, neg_mul, false_and, mul_zero]
        split_ifs <;> ring
    · intro k _ hk; simp [hk.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
    · intro k _ hk; simp [hk.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  have htr : ((U1ᴴ + U2ᴴ) * X).trace.re = 2 * ‖X p q‖ := by
    rw [hsum, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_single_mul, smul_eq_mul,
      smul_eq_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, hu_mul]
  have hle1 := Matrix.re_trace_conjTranspose_mul_le_traceNorm X U1 hU1
  have hle2 := Matrix.re_trace_conjTranspose_mul_le_traceNorm X U2 hU2
  rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re] at htr
  linarith

private noncomputable def tensorIdLinearMap {ι : Type*}
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    Matrix (ι × ι) (ι × ι) ℂ →ₗ[ℂ] Matrix (ι × ι) (ι × ι) ℂ where
  toFun := tensorIdMap Φ
  map_add' A B := by
    ext p q
    have hslice : sliceMatrix (A + B) p.2 q.2 = sliceMatrix A p.2 q.2 + sliceMatrix B p.2 q.2 := by
      ext a b; rfl
    simp only [tensorIdMap, Matrix.of_apply, Matrix.add_apply, hslice, map_add]
  map_smul' c A := by
    ext p q
    have hslice : sliceMatrix (c • A) p.2 q.2 = c • sliceMatrix A p.2 q.2 := by
      ext a b; rfl
    simp only [tensorIdMap, Matrix.of_apply, RingHom.id_apply, Matrix.smul_apply, hslice, map_smul]

private theorem traceNorm_sum_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → Matrix ι ι ℂ) :
    (∑ a ∈ s, f a).traceNorm ≤ ∑ a ∈ s, (f a).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.traceNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add_right ih _)

private theorem bddAbove_diamondNorm_set {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    BddAbove { r : ℝ | ∃ X : Matrix (ι × ι) (ι × ι) ℂ,
      X.traceNorm ≤ 1 ∧ r = (tensorIdMap Φ X).traceNorm } := by
  refine ⟨∑ p : ι × ι, ∑ q : ι × ι, (tensorIdMap Φ (Matrix.single p q 1)).traceNorm, ?_⟩
  rintro r ⟨X, hX, rfl⟩
  have hdecomp : X = ∑ p : ι × ι, ∑ q : ι × ι, X p q • Matrix.single p q (1 : ℂ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro q _ hq; simp [hq]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro p _ hp
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [hp]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hmap : tensorIdMap Φ X =
      ∑ p : ι × ι, ∑ q : ι × ι, X p q • tensorIdMap Φ (Matrix.single p q (1 : ℂ)) := by
    change tensorIdLinearMap Φ X = _
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul, tensorIdLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hmap]
  calc (∑ p : ι × ι, ∑ q : ι × ι, X p q • tensorIdMap Φ (Matrix.single p q 1)).traceNorm
      ≤ ∑ p : ι × ι, (∑ q : ι × ι, X p q • tensorIdMap Φ (Matrix.single p q 1)).traceNorm :=
        traceNorm_sum_le _ _
    _ ≤ ∑ p : ι × ι, ∑ q : ι × ι, (X p q • tensorIdMap Φ (Matrix.single p q 1)).traceNorm :=
        Finset.sum_le_sum fun p _ => traceNorm_sum_le _ _
    _ ≤ ∑ p : ι × ι, ∑ q : ι × ι, (tensorIdMap Φ (Matrix.single p q 1)).traceNorm := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
        rw [Matrix.traceNorm_smul]
        calc ‖X p q‖ * (tensorIdMap Φ (Matrix.single p q 1)).traceNorm
            ≤ 1 * (tensorIdMap Φ (Matrix.single p q 1)).traceNorm :=
              mul_le_mul_of_nonneg_right ((norm_entry_le_traceNorm X p q).trans hX)
                (Matrix.traceNorm_nonneg _)
          _ = _ := one_mul _

/-- For any density matrix `ρ`, `ρ.traceNorm = 1`. -/
theorem traceNorm_eq_one_of_isDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ρ.traceNorm = 1 := by
  have hH := hρ.posSemidef.isHermitian
  rw [hH.traceNorm_eq_sum_abs_eigenvalues]
  have heig : ∀ i, |hH.eigenvalues i| = hH.eigenvalues i := fun i =>
    abs_of_nonneg (hρ.posSemidef.eigenvalues_nonneg i)
  simp_rw [heig]
  have htr := hH.trace_eq_sum_eigenvalues
  rw [hρ.trace_eq_one] at htr
  have hre := congrArg Complex.re htr
  simp only [Complex.one_re, Complex.re_sum] at hre
  exact hre.symm

/-- Diamond-norm bound controls trace distance:
`traceDistance (Λ ρ) ρ ≤ diamondNorm (Λ - id) / 2`. -/
theorem traceDistance_apply_le_half_diamondNorm {n : ℕ} (Λ : KrausChannel n)
    (ρ : QuantumState n) :
    traceDistance (Λ.apply ρ.val) ρ.val ≤
      diamondNorm (Λ.toLinearMap - LinearMap.id) / 2 := by
  let a₀ : Fin n → Bool := fun _ => false
  let X := ρ.val ⊗ₖ Matrix.single a₀ a₀ (1 : ℂ)
  have hX_norm : X.traceNorm ≤ 1 := by
    rw [traceNorm_kronecker_single, traceNorm_eq_one_of_isDensityMatrix ρ.prop]
  have hmem : (Λ.apply ρ.val - ρ.val).traceNorm ∈
      { r : ℝ | ∃ Y, Y.traceNorm ≤ 1 ∧
        r = (tensorIdMap (Λ.toLinearMap - LinearMap.id) Y).traceNorm } := by
    refine ⟨X, hX_norm, ?_⟩
    rw [tensorIdMap_kronecker, LinearMap.sub_apply, LinearMap.id_apply, traceNorm_kronecker_single]
    rfl
  have hle : (Λ.apply ρ.val - ρ.val).traceNorm ≤ diamondNorm (Λ.toLinearMap - LinearMap.id) :=
    le_csSup (bddAbove_diamondNorm_set _) hmem
  rw [traceDistance]
  linarith

/-- Diamond-norm distance `‖Λ - id‖_◇ ≤ η` implies `|Tr(E (ρ - Λ(ρ)))| ≤ η / 2 ≤ η` for every
state `ρ` and two-outcome POVM `M`. -/
theorem abs_densityProb_sub_apply_le_of_diamondNorm {n : ℕ} (Λ : KrausChannel n) {η : ℝ}
    (hη : diamondNorm (Λ.toLinearMap - LinearMap.id) ≤ η) (ρ : QuantumState n)
    (M : TwoOutcomePOVM n) :
    |M.densityProb ρ.val false - M.densityProb (Λ.apply ρ.val) false| ≤ η := by
  have htd := M.abs_sum_densityProb_sub_le_traceDistance {false} ρ.prop
    (Λ.isDensityMatrix_apply ρ.prop)
  simp only [Finset.sum_singleton] at htd
  have hdiam := traceDistance_apply_le_half_diamondNorm Λ ρ
  rw [traceDistance_comm] at hdiam
  have hnn : 0 ≤ traceDistance ρ.val (Λ.apply ρ.val) := traceDistance_nonneg _ _
  linarith

/-- **Theorem 3.5 (Quantum channels with bounded noise, operational trace-bound form)**:
if `|Tr(E (ρ - Λ(ρ)))| ≤ η` for every `ρ ∈ F` and every measurement `meas e`, then any `q`-query
SQ learner of tolerance `τ > 2 η` succeeds under noise `Λ` using noisy queries of tolerance
`τ - 2 η`. -/
theorem boundedNoiseChannel_sq_simulation_of_trace_bound {n : ℕ} {E : Type} [Fintype E]
    (meas : E → TwoOutcomePOVM n) {D : PMF E} {F : Set (QuantumState n)}
    (Λ : KrausChannel n) {A : SQAlgorithm E (QuantumState n)} {τ ε η : ℝ}
    (hbound : ∀ ρ ∈ F, ∀ e : E,
      |(meas e).densityProb ρ.val false - (meas e).densityProb (Λ.apply ρ.val) false| ≤ η)
    (hA : QuantumSQLearns meas A D F τ ε) :
    ∀ ρ ∈ F, ∀ h ∈ OracleComp.supportWith
      (pconceptValid D (fun e => quantumPConcept (Λ.apply ρ.val) (meas e)) (τ - 2 * η)) A,
      pconceptSqLoss D (fun e => quantumPConcept h.val (meas e))
        (fun e => quantumPConcept ρ.val (meas e)) ≤ ε := by
  intro ρ hρ h hh
  refine hA _ ⟨ρ, hρ, rfl⟩ h (OracleComp.supportWith_mono (fun φ a ha => ?_) A hh)
  rw [mem_pconceptValid_iff] at ha ⊢
  have hdiff : |pconceptExpect D (fun e => quantumPConcept ρ.val (meas e)) φ -
      pconceptExpect D (fun e => quantumPConcept (Λ.apply ρ.val) (meas e)) φ| ≤ 2 * η := by
    have hrew : pconceptExpect D (fun e => quantumPConcept ρ.val (meas e)) φ -
        pconceptExpect D (fun e => quantumPConcept (Λ.apply ρ.val) (meas e)) φ =
        ∑ e, (D e).toReal * ((φ e false - φ e true) *
          ((meas e).densityProb ρ.val false - (meas e).densityProb (Λ.apply ρ.val) false)) := by
      simp only [pconceptExpect_eq_sum, queryCondExpect_eq, quantumPConcept_eq,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    rw [hrew]
    calc |∑ e, (D e).toReal * ((φ e false - φ e true) *
            ((meas e).densityProb ρ.val false - (meas e).densityProb (Λ.apply ρ.val) false))|
        ≤ ∑ e, |(D e).toReal * ((φ e false - φ e true) *
            ((meas e).densityProb ρ.val false - (meas e).densityProb (Λ.apply ρ.val) false))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e, (D e).toReal * (2 * η) := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_mul]
          have hφ : |φ e false - φ e true| ≤ 2 := by
            calc |φ e false - φ e true| ≤ |φ e false| + |φ e true| := abs_sub _ _
              _ ≤ 1 + 1 := add_le_add (φ.abs_le_one e false) (φ.abs_le_one e true)
              _ = 2 := by norm_num
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hφ (hbound ρ hρ e) (abs_nonneg _) zero_le_two) ENNReal.toReal_nonneg
      _ = 2 * η := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  have htri : |a - pconceptExpect D (fun e => quantumPConcept ρ.val (meas e)) φ| ≤
      |a - pconceptExpect D (fun e => quantumPConcept (Λ.apply ρ.val) (meas e)) φ| +
        |pconceptExpect D (fun e => quantumPConcept ρ.val (meas e)) φ -
          pconceptExpect D (fun e => quantumPConcept (Λ.apply ρ.val) (meas e)) φ| := by
    have := abs_add_le
      (a - pconceptExpect D (fun e => quantumPConcept (Λ.apply ρ.val) (meas e)) φ)
      (pconceptExpect D (fun e => quantumPConcept (Λ.apply ρ.val) (meas e)) φ -
        pconceptExpect D (fun e => quantumPConcept ρ.val (meas e)) φ)
    rw [sub_add_sub_cancel, abs_sub_comm
      (pconceptExpect D (fun e => quantumPConcept (Λ.apply ρ.val) (meas e)) φ)] at this
    exact this
  linarith

/-- **Theorem 3.5 (Quantum channels with bounded diamond-norm noise `‖Λ - id‖_◇ ≤ η`)**:
if `Λ` is a Kraus channel with `diamondNorm (Λ - id) ≤ η`, then any SQ learner `A` with tolerance
`τ` still learns `F` under noise `Λ` using noisy queries of tolerance `τ - 2 η`. -/
theorem boundedNoiseChannel_sq_simulation {n : ℕ} {E : Type} [Fintype E]
    (meas : E → TwoOutcomePOVM n) {D : PMF E} {F : Set (QuantumState n)}
    (Λ : KrausChannel n) {A : SQAlgorithm E (QuantumState n)} {τ ε η : ℝ}
    (hdiam : diamondNorm (Λ.toLinearMap - LinearMap.id) ≤ η)
    (hA : QuantumSQLearns meas A D F τ ε) :
    ∀ ρ ∈ F, ∀ h ∈ OracleComp.supportWith
      (pconceptValid D (fun e => quantumPConcept (Λ.apply ρ.val) (meas e)) (τ - 2 * η)) A,
      pconceptSqLoss D (fun e => quantumPConcept h.val (meas e))
        (fun e => quantumPConcept ρ.val (meas e)) ≤ ε :=
  boundedNoiseChannel_sq_simulation_of_trace_bound meas Λ
    (fun ρ _ e => abs_densityProb_sub_apply_le_of_diamondNorm Λ hdiam ρ (meas e)) hA

/-! ### Section 3.4: General noise for distribution-free SQ learning -/

/-- **Section 3.4 (General known quantum noise in the distribution-free setting)**:
for any known CPTP channel `Λ`, any distribution-free SQ learner succeeding under the adjoint
measurement distribution `e ↦ Λ†(meas e)` simulates a learner for the noisy states `Λ(ρ)` under
`meas` with identical query complexity `q`, tolerance `τ`, and squared loss `ε`. -/
theorem distributionFree_generalNoise_sq_simulation {n : ℕ} {E : Type} [Fintype E]
    (meas : E → TwoOutcomePOVM n) (D : PMF E) (F : Set (QuantumState n))
    (Λ : KrausChannel n) {A : SQAlgorithm E (QuantumState n)} {τ ε : ℝ}
    (hA : QuantumSQLearns (fun e => Λ.adjointPOVM (meas e)) A D F τ ε) :
    ∀ ρ ∈ F, ∀ h ∈ OracleComp.supportWith
      (pconceptValid D (fun e => quantumPConcept (Λ.apply ρ.val) (meas e)) τ) A,
      pconceptSqLoss D (fun e => quantumPConcept (Λ.apply h.val) (meas e))
        (fun e => quantumPConcept (Λ.apply ρ.val) (meas e)) ≤ ε := by
  intro ρ hρ h hh
  have hfun : (fun e => quantumPConcept (Λ.apply ρ.val) (meas e)) =
      (fun e => quantumPConcept ρ.val (Λ.adjointPOVM (meas e))) := by
    funext e; exact Λ.quantumPConcept_apply_eq_adjointPOVM (meas e) ρ.val
  have hfun_h : (fun e => quantumPConcept (Λ.apply h.val) (meas e)) =
      (fun e => quantumPConcept h.val (Λ.adjointPOVM (meas e))) := by
    funext e; exact Λ.quantumPConcept_apply_eq_adjointPOVM (meas e) h.val
  rw [hfun] at hh ⊢
  rw [hfun_h]
  exact hA _ ⟨ρ, hρ, rfl⟩ h hh

end Papers.arxiv_2102_05174
