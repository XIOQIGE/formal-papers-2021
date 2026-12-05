module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hüseyin Afşer, "Statistical Classification
   via Robust Hypothesis Testing: Non-Asymptotic and Simple Bounds", arXiv:2108.12607 (v1),
   https://arxiv.org/abs/2108.12607, DOI: https://doi.org/10.1109/LSP.2021.3119230. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12607.DGLTest

import PaperLib.Probability.Concentration.EmpiricalPMF

/-!
# DGL Test-Based Statistical Classification: Small Alphabet Bounds (`arXiv:2108.12607v1`)

This module formalizes the sound results of Section III, Section III-A, and Appendix B of
Hüseyin Afşer, *Statistical Classification via
Robust Hypothesis Testing: Non-Asymptotic and Simple Bounds* (`arXiv:2108.12607v1`):

1. **Statistical classification setup and law of total probability (`\eqref{eq:CL_ineq_1}`)**:
   - Training-to-test sample ratio $\alpha = N / n$ (`trainingTestRatio`).
   - Empirical nominal distributions $T_i(a) = \hat{T}_i(\omega)(a)$ (`empiricalNominalDist`,
     built on `ProbabilityTheory.empiricalFreq`) and deterministic sequence counterpart
     `empiricalNominalDistSeq`.
   - Faithful empirical good-training events
     $\phi_i = \{V(\hat{T}_i(\omega), P_i) \le \frac{1}{2}(\min_{j \ne i} V(\hat{T}_i(\omega),
     \hat{T}_j(\omega)) - \Delta)\}$ (`phiEventAt`) and $\Phi = \bigcap_{i=1}^M \phi_i$
     (`phiEvent`).
   - Product-space measurability helpers (`measurableSet_train_sample`,
     `measurableSet_plugIn_joint`, `measurableSet_dglDecision_plugIn_ne`), law of total
     probability (`\eqref{eq:CL_ineq_1}`, `measureReal_error_le_inter_add_compl`), and
     fixed-margin plug-in decomposition (`plugIn_joint_error_le_fixed_delta`).
2. **Optimal margin and Proposition 2 (`\eqref{eq:delta}`, Appendix B)**:
   - Optimal small-alphabet margin `optimalDeltaSubset` (`\eqref{eq:delta}`) and exponent
     equalization (`optimalDeltaSubset_exponents_eq`).
   - Four-distribution triangle inequality proof of Proposition 2
     (`proposition2_minPairwiseTvDist_ge`).
3. **Unconditional Corollary 1 and Section III-A benchmark (`\label{thm:cor_1}`,
   `\eqref{eq:upper_bound_2}`)**:
   - Deterministic good-training event `corollary1GoodTrainingEvent`, three-part plug-in bound
     (`corollary1_plugIn_error_and_training_bound`), and full joint training-test Bayesian
     classification bound (`corollary1_joint_bayesian_error_le`) without artificial strict
     separation assumptions.
   - Concrete 5-hypothesis ternary-alphabet benchmark `afserTernaryDist` with
     `minPairwiseTvDist = 1 / 5` and concrete intended-domain witness
     `corollary1_afserTernaryDist_nonvacuous`.

## Main declarations

- `Papers.arxiv_2108_12607.trainingTestRatio`, `Papers.arxiv_2108_12607.empiricalNominalDist`,
  `Papers.arxiv_2108_12607.phiEventAt`, `Papers.arxiv_2108_12607.phiEvent`
- `Papers.arxiv_2108_12607.bayesianPlugInError`,
  `Papers.arxiv_2108_12607.plugIn_joint_error_le_fixed_delta`
- `Papers.arxiv_2108_12607.optimalDeltaSubset`,
  `Papers.arxiv_2108_12607.proposition2_minPairwiseTvDist_ge`
- `Papers.arxiv_2108_12607.corollary1GoodTrainingEvent`,
  `Papers.arxiv_2108_12607.corollary1_plugIn_error_and_training_bound`,
  `Papers.arxiv_2108_12607.corollary1_joint_bayesian_error_le`
- `Papers.arxiv_2108_12607.afserTernaryDist`,
  `Papers.arxiv_2108_12607.minPairwiseTvDist_afserTernaryDist_eq`,
  `Papers.arxiv_2108_12607.corollary1_afserTernaryDist_nonvacuous`

## Source correspondence

- Section III, Section III-A, and Appendix B of `Afser2020.tex`
  (`\eqref{eq:CL_ineq_1}`, `\eqref{eq:delta}`,
  `\eqref{eq:upper_bound_2}`, ternary example at lines 264–271).

## Formalization Notes

- Proposition 1, `\eqref{eq:phi_upper_bound}`, and Theorem 1 treat random empirical distributions
  $T_i = \hat{T}_i(\omega_{\mathrm{train}})$ as deterministic constants inside Hoeffding and
  unquantified upper bounds; their formal refutations appear in
  `Papers.arxiv_2108_12607.RefutedBounds` (see `README.md#formalization-notes`). Corollary 1 is
  proved here directly
  and unconditionally via `corollary1GoodTrainingEvent`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2108_12607

/-! ### 1. Training Empirical Distributions, Faithful Event $\Phi$, and `\eqref{eq:CL_ineq_1}` -/

section ClassificationSetup

variable {M N n : ℕ} {X Ω Ω_train Ω_test : Type*}

/-- The ratio $\alpha = N / n$ of the training sequence length $N$ to the test sequence length $n$
(Section III-A, line 210). -/
def trainingTestRatio (N n : ℕ) : ℝ :=
  (N : ℝ) / (n : ℝ)

/-- Unfolding formula for `trainingTestRatio`. -/
lemma trainingTestRatio_def (N n : ℕ) :
    trainingTestRatio N n = (N : ℝ) / (n : ℝ) := by
  unfold trainingTestRatio; rfl

/-- For positive sample sizes $N > 0$ and $n > 0$, $\alpha = N / n > 0$. -/
lemma trainingTestRatio_pos (hN : 0 < N) (hn : 0 < n) :
    0 < trainingTestRatio N n := by
  rw [trainingTestRatio_def]
  positivity

/-- For $n > 0$, $\alpha \cdot n = N$. -/
lemma trainingTestRatio_mul_cast (N : ℕ) {n : ℕ} (hn : 0 < n) :
    trainingTestRatio N n * (n : ℝ) = (N : ℝ) := by
  rw [trainingTestRatio_def, div_mul_cancel₀]
  exact Nat.cast_ne_zero.mpr hn.ne'

/-- Deterministic empirical nominal probability distribution
$T_i(a) = \frac{1}{N} \sum_{k=1}^N \mathbf{1}\{y_{i,k} = a\}$ associated with a training array
$y : \mathrm{Fin}\,M \to \mathrm{Fin}\,N \to X$. -/
def empiricalNominalDistSeq [DecidableEq X] (y : Fin M → Fin N → X)
    (i : Fin M) (a : X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, if y i k = a then (1 : ℝ) else 0

/-- Unfolding formula for `empiricalNominalDistSeq`. -/
lemma empiricalNominalDistSeq_def [DecidableEq X] (y : Fin M → Fin N → X)
    (i : Fin M) (a : X) :
    empiricalNominalDistSeq y i a =
      (N : ℝ)⁻¹ * ∑ k : Fin N, if y i k = a then (1 : ℝ) else 0 := by
  unfold empiricalNominalDistSeq; rfl

/-- The empirical (type) nominal probability distribution
$T_i(a) = \frac{1}{N} \sum_{k=1}^N \mathbf{1}\{Y_k^{(i)} = a\}$ of the $i$-th training sequence
$Y^{(i)}$ (`ProbabilityTheory.empiricalFreq`). -/
def empiricalNominalDist [DecidableEq X] (Y_train : Fin M → Fin N → Ω → X)
    (ω : Ω) (i : Fin M) (a : X) : ℝ :=
  empiricalFreq (Y_train i) ω a

/-- Unfolding formula for `empiricalNominalDist`. -/
lemma empiricalNominalDist_def [DecidableEq X] (Y_train : Fin M → Fin N → Ω → X)
    (ω : Ω) (i : Fin M) (a : X) :
    empiricalNominalDist Y_train ω i a = empiricalFreq (Y_train i) ω a := by
  unfold empiricalNominalDist; rfl

/-- Sequence-factorization identity for `empiricalNominalDist`. -/
@[simp, grind =]
lemma empiricalNominalDist_eq_seq [DecidableEq X] (Y_train : Fin M → Fin N → Ω → X)
    (ω : Ω) (i : Fin M) (a : X) :
    empiricalNominalDist Y_train ω i a =
      empiricalNominalDistSeq (fun j k ↦ Y_train j k ω) i a := by
  rw [empiricalNominalDist_def, empiricalFreq_def, empiricalNominalDistSeq_def]

/-- Empirical nominal probabilities are nonnegative. -/
lemma empiricalNominalDist_nonneg [DecidableEq X] (Y_train : Fin M → Fin N → Ω → X)
    (ω : Ω) (i : Fin M) (a : X) :
    0 ≤ empiricalNominalDist Y_train ω i a := by
  rw [empiricalNominalDist_def]
  exact empiricalFreq_nonneg (Y_train i) ω a

/-- The subset mass $T_i(A) = \sum_{a \in A} T_i(a)$ of `empiricalNominalDist` equals
`empiricalSubsetFreq (Y_train i) ω A`. -/
lemma subsetMass_empiricalNominalDist_eq_empiricalSubsetFreq [DecidableEq X]
    (Y_train : Fin M → Fin N → Ω → X) (ω : Ω) (i : Fin M) (A : Finset X) :
    subsetMass (empiricalNominalDist Y_train ω i) A =
      empiricalSubsetFreq (Y_train i) ω A := by
  rw [empiricalSubsetFreq_def, subsetMass_def, subsetMass_def]
  exact Finset.sum_congr rfl fun a _ ↦ empiricalNominalDist_def Y_train ω i a

/-- At a singleton $\{a\}$, the empirical nominal probability $T_i(a)$ coincides with the empirical
subset frequency of $\{a\}$. -/
lemma empiricalNominalDist_eq_empiricalSubsetFreq_singleton [DecidableEq X]
    (Y_train : Fin M → Fin N → Ω → X) (ω : Ω) (i : Fin M) (a : X) :
    empiricalNominalDist Y_train ω i a =
      empiricalSubsetFreq (Y_train i) ω ({a} : Finset X) := by
  rw [← subsetMass_empiricalNominalDist_eq_empiricalSubsetFreq, subsetMass_singleton]

/-- For $N > 0$ on a finite alphabet $X$, the empirical nominal distribution $T_i$ sums to $1$. -/
lemma sum_empiricalNominalDist_eq_one [Fintype X] [DecidableEq X] (hN : 0 < N)
    (Y_train : Fin M → Fin N → Ω → X) (ω : Ω) (i : Fin M) :
    ∑ a : X, empiricalNominalDist Y_train ω i a = 1 := by
  rw [← subsetMass_univ (empiricalNominalDist Y_train ω i),
    subsetMass_empiricalNominalDist_eq_empiricalSubsetFreq,
    empiricalSubsetFreq_eq_inv_mul_sum_ite]
  simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')

/-- For $N > 0$ on a finite alphabet $X$, each empirical nominal distribution
`empiricalNominalDist Y_train ω i` is a valid probability distribution (`IsProbDist`). -/
lemma isProbDist_empiricalNominalDist [Fintype X] [DecidableEq X] (hN : 0 < N)
    (Y_train : Fin M → Fin N → Ω → X) (ω : Ω) (i : Fin M) :
    IsProbDist (empiricalNominalDist Y_train ω i) :=
  ⟨empiricalNominalDist_nonneg Y_train ω i, sum_empiricalNominalDist_eq_one hN Y_train ω i⟩

/-- Measurability of any event on `Ω_train` determined solely by the finite training sample
`fun i k ↦ Y_train i k ω`. -/
lemma measurableSet_train_sample [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω_train] {Y_train : Fin M → Fin N → Ω_train → X}
    (hY_meas : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k))
    (Q : (Fin M → Fin N → X) → Prop) :
    MeasurableSet {ω : Ω_train | Q (fun i k ↦ Y_train i k ω)} := by
  let f : Fin M × Fin N → Ω_train → X := fun p ω ↦ Y_train p.1 p.2 ω
  have hf : ∀ p, Measurable (f p) := fun ⟨i, k⟩ ↦ hY_meas i k
  let S : Set (Fin M × Fin N → X) := {g | Q (fun i k ↦ g (i, k))}
  have heq :
      {ω : Ω_train | Q (fun i k ↦ Y_train i k ω)} = {ω : Ω_train | (fun p ↦ f p ω) ∈ S} := by
    ext ω; rfl
  rw [heq]
  exact measurableSet_comp_pi hf S

/-- Measurability of any joint event on `Ω_train × Ω_test` determined by the finite training
and test samples. -/
lemma measurableSet_plugIn_joint [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω_train] [MeasurableSpace Ω_test]
    {Y_train : Fin M → Fin N → Ω_train → X}
    (hY_meas : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k))
    {X_seq : Fin n → Ω_test → X} (hX_meas : ∀ k : Fin n, Measurable (X_seq k))
    (Q : (Fin M → Fin N → X) → (Fin n → X) → Prop) :
    MeasurableSet
      {p : Ω_train × Ω_test | Q (fun i k ↦ Y_train i k p.1) (fun k ↦ X_seq k p.2)} := by
  let f : (Fin M × Fin N) ⊕ (Fin n) → Ω_train × Ω_test → X := fun s p ↦
    match s with
    | Sum.inl (i, k) => Y_train i k p.1
    | Sum.inr k => X_seq k p.2
  have hf : ∀ s, Measurable (f s) := by
    rintro (⟨i, k⟩ | k)
    · exact (hY_meas i k).comp measurable_fst
    · exact (hX_meas k).comp measurable_snd
  let S : Set ((Fin M × Fin N) ⊕ (Fin n) → X) :=
    {g | Q (fun i k ↦ g (Sum.inl (i, k))) (fun k ↦ g (Sum.inr k))}
  have heq :
      {p : Ω_train × Ω_test | Q (fun i k ↦ Y_train i k p.1) (fun k ↦ X_seq k p.2)} =
        {p : Ω_train × Ω_test | (fun s ↦ f s p) ∈ S} := by
    ext p; rfl
  rw [heq]
  exact measurableSet_comp_pi hf S

/-- The joint plug-in DGL misclassification event on `Ω_train × Ω_test` under hypothesis $i_0$
is measurable whenever singletons in `X` and all sample coordinates are measurable. -/
lemma measurableSet_dglDecision_plugIn_ne [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω_train] [MeasurableSpace Ω_test] (hM : 2 ≤ M)
    {Y_train : Fin M → Fin N → Ω_train → X}
    (hY_meas : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k))
    {X_seq : Fin n → Ω_test → X} (hX_meas : ∀ k : Fin n, Measurable (X_seq k))
    (i₀ : Fin M) :
    MeasurableSet
      {p : Ω_train × Ω_test |
        dglDecision hM (empiricalNominalDist Y_train p.1) X_seq p.2 ≠ i₀} := by
  let Q : (Fin M → Fin N → X) → (Fin n → X) → Prop := fun y x ↦
    dglDecisionSeq hM (empiricalNominalDistSeq y) x ≠ i₀
  have heq :
      {p : Ω_train × Ω_test |
          dglDecision hM (empiricalNominalDist Y_train p.1) X_seq p.2 ≠ i₀} =
        {p : Ω_train × Ω_test | Q (fun i k ↦ Y_train i k p.1) (fun k ↦ X_seq k p.2)} := by
    ext p
    have hT : empiricalNominalDist Y_train p.1 =
        empiricalNominalDistSeq (fun i k ↦ Y_train i k p.1) := by
      ext i a
      exact empiricalNominalDist_eq_seq Y_train p.1 i a
    simp only [Set.mem_ofPred_eq, dglDecision_def, hT, Q]
  rw [heq]
  exact measurableSet_plugIn_joint hY_meas hX_meas Q

/-- The **faithful empirical good-training event** at hypothesis $i$ (Section III-A, line 198):
$$\phi_i = \left\{\omega \in \Omega \;\middle|\;
  V(\hat{T}_i(\omega), P_i) \le
    \frac{\min_{j \ne i} V(\hat{T}_i(\omega), \hat{T}_j(\omega)) - \Delta}{2}\right\}.$$
Both $T_i = \hat{T}_i(\omega)$ and $T_j = \hat{T}_j(\omega)$ are evaluated at the random empirical
distributions of the training sequences. -/
def phiEventAt [Fintype X] [DecidableEq X] (hM : 2 ≤ M) (P : Fin M → X → ℝ) (Δ : ℝ)
    (Y_train : Fin M → Fin N → Ω → X) (i : Fin M) : Set Ω :=
  {ω : Ω | finTvDist (empiricalNominalDist Y_train ω i) (P i) ≤
    (minPairwiseTvDistFrom hM (empiricalNominalDist Y_train ω) i - Δ) / 2}

/-- Membership characterization for `phiEventAt`. -/
@[simp, grind =]
lemma mem_phiEventAt_iff [Fintype X] [DecidableEq X] (hM : 2 ≤ M) (P : Fin M → X → ℝ)
    (Δ : ℝ) (Y_train : Fin M → Fin N → Ω → X) (i : Fin M) {ω : Ω} :
    ω ∈ phiEventAt hM P Δ Y_train i ↔
      finTvDist (empiricalNominalDist Y_train ω i) (P i) ≤
        (minPairwiseTvDistFrom hM (empiricalNominalDist Y_train ω) i - Δ) / 2 := by
  unfold phiEventAt; exact Iff.rfl

/-- The **faithful joint empirical good-training event** $\Phi = \bigcap_{i=1}^M \phi_i$ across
all $M$ training sequences (Section III-A, line 199). -/
def phiEvent [Fintype X] [DecidableEq X] (hM : 2 ≤ M) (P : Fin M → X → ℝ) (Δ : ℝ)
    (Y_train : Fin M → Fin N → Ω → X) : Set Ω :=
  ⋂ i : Fin M, phiEventAt hM P Δ Y_train i

/-- Unfolding formula for `phiEvent`. -/
lemma phiEvent_def [Fintype X] [DecidableEq X] (hM : 2 ≤ M) (P : Fin M → X → ℝ) (Δ : ℝ)
    (Y_train : Fin M → Fin N → Ω → X) :
    phiEvent hM P Δ Y_train = ⋂ i : Fin M, phiEventAt hM P Δ Y_train i := by
  unfold phiEvent; rfl

/-- Membership characterization for `phiEvent`. -/
@[simp, grind =]
lemma mem_phiEvent_iff [Fintype X] [DecidableEq X] (hM : 2 ≤ M) (P : Fin M → X → ℝ)
    (Δ : ℝ) (Y_train : Fin M → Fin N → Ω → X) {ω : Ω} :
    ω ∈ phiEvent hM P Δ Y_train ↔
      ∀ i : Fin M,
        finTvDist (empiricalNominalDist Y_train ω i) (P i) ≤
          (minPairwiseTvDistFrom hM (empiricalNominalDist Y_train ω) i - Δ) / 2 := by
  rw [phiEvent_def]
  exact Set.mem_iInter

/-- On the faithful good-training event
$\Phi = \mathrm{phiEvent}\,hM\,P\,\Delta\,Y_{\mathrm{train}}$, the empirical plug-in nominal
distributions $\hat{T}(\omega)$ satisfy the DGL robustness condition `IsDGLRobust` with margin
$\Delta$ (Section III-A, line 201). -/
lemma isDGLRobust_of_mem_phiEvent [Fintype X] [DecidableEq X] (hM : 2 ≤ M)
    {P : Fin M → X → ℝ} {Δ : ℝ} {Y_train : Fin M → Fin N → Ω → X} {ω : Ω}
    (hω : ω ∈ phiEvent hM P Δ Y_train) :
    IsDGLRobust hM P (empiricalNominalDist Y_train ω) Δ := by
  rw [isDGLRobust_iff]
  intro i
  rw [isDGLRobustAt_iff, finTvDist_comm]
  exact (mem_phiEvent_iff hM P Δ Y_train).mp hω i

/-- The faithful empirical good-training event `phiEvent` is measurable whenever sample coordinates
and singletons are measurable. -/
lemma measurableSet_phiEvent [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Ω_train]
    (hM : 2 ≤ M) (P : Fin M → X → ℝ) (Δ : ℝ)
    {Y_train : Fin M → Fin N → Ω_train → X}
    (hY_meas : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k)) :
    MeasurableSet (phiEvent hM P Δ Y_train) := by
  let Q : (Fin M → Fin N → X) → Prop := fun y ↦
    ∀ i : Fin M,
      finTvDist (empiricalNominalDistSeq y i) (P i) ≤
        (minPairwiseTvDistFrom hM (empiricalNominalDistSeq y) i - Δ) / 2
  have heq : phiEvent hM P Δ Y_train =
      {ω : Ω_train | Q (fun i k ↦ Y_train i k ω)} := by
    ext ω
    have hT : empiricalNominalDist Y_train ω =
        empiricalNominalDistSeq (fun i k ↦ Y_train i k ω) := by
      ext i a
      exact empiricalNominalDist_eq_seq Y_train ω i a
    simp only [mem_phiEvent_iff, Set.mem_ofPred_eq, hT, Q]
  rw [heq]
  exact measurableSet_train_sample hY_meas Q

/-- **Law of total probability upper bound (`\eqref{eq:CL_ineq_1}`).**
For any classification error event $E \subseteq \Omega$ and any conditioning event
$\Phi \subseteq \Omega$ on a space equipped with a finite measure $\mu$,
$$\mu.\mathrm{real}(E) \le \mu.\mathrm{real}(E \cap \Phi) + \mu.\mathrm{real}(\Phi^c).$$ -/
lemma measureReal_error_le_inter_add_compl [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (E Φ : Set Ω) :
    μ.real E ≤ μ.real (E ∩ Φ) + μ.real Φᶜ := by
  have hsub : E ⊆ (E ∩ Φ) ∪ Φᶜ := fun ω hω ↦ by
    by_cases hΦ : ω ∈ Φ
    · exact Or.inl ⟨hω, hΦ⟩
    · exact Or.inr hΦ
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans
    (measureReal_union_le (E ∩ Φ) Φᶜ)

/-- On a probability space $(\Omega, \mu)$ where $\Phi$ is measurable,
$1 - \mu.\mathrm{real}(\Phi) = \mu.\mathrm{real}(\Phi^c)$, so
$$\mu.\mathrm{real}(E) \le \mu.\mathrm{real}(E \cap \Phi) + (1 - \mu.\mathrm{real}(\Phi)).$$ -/
lemma measureReal_error_le_inter_add_one_sub [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E : Set Ω) {Φ : Set Ω} (hΦ : MeasurableSet Φ) :
    μ.real E ≤ μ.real (E ∩ Φ) + (1 - μ.real Φ) := by
  rw [← probReal_compl_eq_one_sub hΦ]
  exact measureReal_error_le_inter_add_compl μ E Φ

/-- **Bayesian plug-in DGL classification error probability** under prior distribution $\pi$,
training measure $\mu_{\mathrm{train}}$, and hypothesis-conditional test measures
$\mu_{\mathrm{test}}(i)$:
$$\Pr[e_{\mathrm{CL}}] = \sum_{i=1}^M \pi(i)\, (\mu_{\mathrm{train}} \otimes
  \mu_{\mathrm{test}}(i))\left(\{\mathrm{dglDecision}(\hat{T}(\omega_{\mathrm{train}}),
  X_{\mathrm{seq}}^{(i)}(\omega_{\mathrm{test}})) \ne i\}\right).$$ -/
def bayesianPlugInError {Ω_train : Type*} {Ω_test : Fin M → Type*}
    [Fintype X] [DecidableEq X] (hM : 2 ≤ M)
    [MeasurableSpace Ω_train] [∀ i, MeasurableSpace (Ω_test i)]
    (μ_train : Measure Ω_train) (μ_test : ∀ i, Measure (Ω_test i))
    (π : Fin M → ℝ) (Y_train : Fin M → Fin N → Ω_train → X)
    (X_seq : ∀ i, Fin n → Ω_test i → X) : ℝ :=
  ∑ i : Fin M, π i *
    (μ_train.prod (μ_test i)).real
      {p : Ω_train × Ω_test i |
        dglDecision hM (empiricalNominalDist Y_train p.1) (X_seq i) p.2 ≠ i}

/-- Unfolding formula for `bayesianPlugInError`. -/
lemma bayesianPlugInError_def {Ω_train : Type*} {Ω_test : Fin M → Type*}
    [Fintype X] [DecidableEq X] (hM : 2 ≤ M)
    [MeasurableSpace Ω_train] [∀ i, MeasurableSpace (Ω_test i)]
    (μ_train : Measure Ω_train) (μ_test : ∀ i, Measure (Ω_test i))
    (π : Fin M → ℝ) (Y_train : Fin M → Fin N → Ω_train → X)
    (X_seq : ∀ i, Fin n → Ω_test i → X) :
    bayesianPlugInError hM μ_train μ_test π Y_train X_seq =
      ∑ i : Fin M, π i *
        (μ_train.prod (μ_test i)).real
          {p : Ω_train × Ω_test i |
            dglDecision hM (empiricalNominalDist Y_train p.1) (X_seq i) p.2 ≠ i} := by
  unfold bayesianPlugInError; rfl

/-- **Fixed-margin plug-in decomposition (`\eqref{eq:CL_ineq_1}`, `\eqref{eq:dgl_bound}`).**
For any fixed deterministic margin $\Delta \ge 0$, $M \ge 2$, $N > 0$, $n > 0$:
1. Under every hypothesis $i_0 \in \mathrm{Fin}\,M$,
   $$(\mu_{\mathrm{train}} \otimes \mu_{\mathrm{test}}(i_0))[e_{\mathrm{CL}}] \le
     2 \exp\left(-n \left(\frac{\Delta^2}{2} - \frac{2\ln(M-1)}{n}\right)\right) +
     \mu_{\mathrm{train}}(\Phi(\Delta)^c);$$
2. Averaged over any Bayesian prior $\pi$ (`IsProbDist π`),
   $$\mathrm{bayesianPlugInError} \le
     2 M \exp\left(-n \left(\frac{\Delta^2}{2} - \frac{2\ln(M-1)}{n}\right)\right) +
     \mu_{\mathrm{train}}(\Phi(\Delta)^c).$$ -/
theorem plugIn_joint_error_le_fixed_delta {Ω_train : Type*} {Ω_test : Fin M → Type*}
    [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω_train] (μ_train : Measure Ω_train) [IsProbabilityMeasure μ_train]
    [∀ i, MeasurableSpace (Ω_test i)] (μ_test : ∀ i, Measure (Ω_test i))
    [∀ i, IsProbabilityMeasure (μ_test i)]
    (hM : 2 ≤ M) (hN : 0 < N) (hn : 0 < n)
    {π : Fin M → ℝ} (hπ : IsProbDist π)
    {P : Fin M → X → ℝ} (hP : ∀ i, IsProbDist (P i))
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {Y_train : Fin M → Fin N → Ω_train → X}
    (hY_meas : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k))
    {X_seq : ∀ i, Fin n → Ω_test i → X}
    (hX_meas : ∀ (i : Fin M) (k : Fin n), Measurable (X_seq i k))
    (hX_indep : ∀ i : Fin M, iIndepFun (X_seq i) (μ_test i))
    (hX_dist : ∀ (i : Fin M) (k : Fin n) (x : X), (μ_test i).real {ω | X_seq i k ω = x} = P i x) :
    (∀ i₀ : Fin M,
      (μ_train.prod (μ_test i₀)).real
          {p : Ω_train × Ω_test i₀ |
            dglDecision hM (empiricalNominalDist Y_train p.1) (X_seq i₀) p.2 ≠ i₀} ≤
        2 * Real.exp (-(n : ℝ) * (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) +
          μ_train.real (phiEvent hM P Δ Y_train)ᶜ) ∧
    bayesianPlugInError hM μ_train μ_test π Y_train X_seq ≤
      2 * (M : ℝ) * Real.exp (-(n : ℝ) * (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) +
        μ_train.real (phiEvent hM P Δ Y_train)ᶜ := by
  set B : ℝ := 2 * Real.exp (-(n : ℝ) * (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ)))
  set Φ : Set Ω_train := phiEvent hM P Δ Y_train
  have hΦ_meas : MeasurableSet Φ := measurableSet_phiEvent hM P Δ hY_meas
  have hB_nn : 0 ≤ B := by positivity
  have hhyp : ∀ i₀ : Fin M,
      (μ_train.prod (μ_test i₀)).real
          {p : Ω_train × Ω_test i₀ |
            dglDecision hM (empiricalNominalDist Y_train p.1) (X_seq i₀) p.2 ≠ i₀} ≤
        B + μ_train.real Φᶜ := by
    intro i₀
    let E : Set (Ω_train × Ω_test i₀) :=
      {p | dglDecision hM (empiricalNominalDist Y_train p.1) (X_seq i₀) p.2 ≠ i₀}
    let Φ_prod : Set (Ω_train × Ω_test i₀) := Φ ×ˢ Set.univ
    have hE_meas : MeasurableSet E :=
      measurableSet_dglDecision_plugIn_ne hM hY_meas (hX_meas i₀) i₀
    have hΦ_prod_meas : MeasurableSet Φ_prod := hΦ_meas.prod MeasurableSet.univ
    have hcompl_eq : Φ_prodᶜ = Φᶜ ×ˢ Set.univ := by
      ext ⟨ω₁, ω₂⟩; simp [Φ_prod]
    have hcompl_meas :
        (μ_train.prod (μ_test i₀)).real Φ_prodᶜ = μ_train.real Φᶜ := by
      rw [hcompl_eq, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
    have hslice : ∀ ω_train : Ω_train,
        (μ_test i₀).real (Prod.mk ω_train ⁻¹' (E ∩ Φ_prod)) ≤ B := by
      intro ω_train
      by_cases hω : ω_train ∈ Φ
      · have hpre_sub : Prod.mk ω_train ⁻¹' (E ∩ Φ_prod) ⊆
            {ω_test : Ω_test i₀ |
              dglDecision hM (empiricalNominalDist Y_train ω_train) (X_seq i₀) ω_test ≠ i₀} :=
          fun _ h ↦ h.1
        refine (measureReal_mono hpre_sub (measure_ne_top _ _)).trans ?_
        have hrob := isDGLRobust_of_mem_phiEvent hM hω
        have hT_prob : ∀ k, IsProbDist (empiricalNominalDist Y_train ω_train k) :=
          isProbDist_empiricalNominalDist hN Y_train ω_train
        exact dglDecision_error_prob_hypothesis_le hM hn (hP i₀) hT_prob hΔ
          ((isDGLRobust_iff hM P _ _).mp hrob i₀) (fun k ↦ (hX_meas i₀ k).aemeasurable)
          (hX_indep i₀) (hX_dist i₀)
      · have hpre_empty : Prod.mk ω_train ⁻¹' (E ∩ Φ_prod) = ∅ := by
          ext ω_test
          simp [Φ_prod, hω]
        rw [hpre_empty, measureReal_empty]
        exact hB_nn
    have hinter := measureReal_prod_le_of_forall_slice_le μ_train (μ_test i₀)
      (hE_meas.inter hΦ_prod_meas) hB_nn hslice
    have htot := measureReal_error_le_inter_add_compl (μ_train.prod (μ_test i₀)) E Φ_prod
    linarith
  refine ⟨hhyp, ?_⟩
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hB_le : B ≤ (M : ℝ) * B := by
    calc
      B = 1 * B := (one_mul B).symm
      _ ≤ (M : ℝ) * B := mul_le_mul_of_nonneg_right hM1 hB_nn
  calc
    bayesianPlugInError hM μ_train μ_test π Y_train X_seq
        ≤ ∑ i : Fin M, π i * (B + μ_train.real Φᶜ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hhyp i) (hπ.nonneg i)
    _ = (∑ i : Fin M, π i) * (B + μ_train.real Φᶜ) := (Finset.sum_mul _ _ _).symm
    _ = B + μ_train.real Φᶜ := by rw [hπ.sum_eq_one, one_mul]
    _ ≤ 2 * (M : ℝ) * Real.exp (-(n : ℝ) * (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) +
          μ_train.real Φᶜ := by
          have hmul_eq : (M : ℝ) * B =
              2 * (M : ℝ) * Real.exp
                (-(n : ℝ) * (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) := by
            dsimp [B]; ring
          linarith

end ClassificationSetup

/-! ### 2. Optimal Margin $\Delta$, Proposition 2, and Unconditional Corollary 1 -/

section Proposition2AndCorollary1

variable {M N n : ℕ} {X Ω_train : Type*} [Fintype X]

/-- The optimal margin parameter
$$\Delta = \frac{\sqrt{\alpha}}{1 + \sqrt{\alpha}} \min_{i \ne j} V(T_i, T_j)$$
from Section III-A (`\eqref{eq:delta}`). -/
def optimalDeltaSubset (N n : ℕ) (hM : 2 ≤ M) (T : Fin M → X → ℝ) : ℝ :=
  Real.sqrt (trainingTestRatio N n) * minPairwiseTvDist hM T /
    (1 + Real.sqrt (trainingTestRatio N n))

/-- Unfolding formula for `optimalDeltaSubset`. -/
lemma optimalDeltaSubset_def (N n : ℕ) (hM : 2 ≤ M) (T : Fin M → X → ℝ) :
    optimalDeltaSubset N n hM T =
      Real.sqrt (trainingTestRatio N n) * minPairwiseTvDist hM T /
        (1 + Real.sqrt (trainingTestRatio N n)) := by
  unfold optimalDeltaSubset; rfl

/-- When $N > 0$, $n > 0$, and $\min_{i \ne j} V(T_i, T_j) > 0$, the optimal margin
$\Delta = \text{optimalDeltaSubset } N\,n\,hM\,T$ is strictly positive. -/
lemma optimalDeltaSubset_pos (hN : 0 < N) (hn : 0 < n) (hM : 2 ≤ M)
    {T : Fin M → X → ℝ} (hT_pos : 0 < minPairwiseTvDist hM T) :
    0 < optimalDeltaSubset N n hM T := by
  rw [optimalDeltaSubset_def]
  have hα : 0 < trainingTestRatio N n := trainingTestRatio_pos hN hn
  have hsqrt : 0 < Real.sqrt (trainingTestRatio N n) := Real.sqrt_pos.mpr hα
  positivity

/-- Complement identity
$$\min_{i \ne j} V(T_i, T_j) - \Delta =
  \frac{\min_{i \ne j} V(T_i, T_j)}{1 + \sqrt{\alpha}}$$
for $\Delta = \text{optimalDeltaSubset } N\,n\,hM\,T$. -/
lemma sub_optimalDeltaSubset_eq (N n : ℕ) (hM : 2 ≤ M) (T : Fin M → X → ℝ) :
    minPairwiseTvDist hM T - optimalDeltaSubset N n hM T =
      minPairwiseTvDist hM T / (1 + Real.sqrt (trainingTestRatio N n)) := by
  rw [optimalDeltaSubset_def]
  have hden : 1 + Real.sqrt (trainingTestRatio N n) ≠ 0 := by
    have := Real.sqrt_nonneg (trainingTestRatio N n)
    linarith
  field_simp [hden]
  ring

/-- When $\min_{i \ne j} V(T_i, T_j) > 0$,
$\text{optimalDeltaSubset } N\,n\,hM\,T < \min_{i \ne j} V(T_i, T_j)$. -/
lemma optimalDeltaSubset_lt_minPairwiseTvDist (N n : ℕ) (hM : 2 ≤ M)
    {T : Fin M → X → ℝ} (hT_pos : 0 < minPairwiseTvDist hM T) :
    optimalDeltaSubset N n hM T < minPairwiseTvDist hM T := by
  have hsub : 0 < minPairwiseTvDist hM T - optimalDeltaSubset N n hM T := by
    rw [sub_optimalDeltaSubset_eq]
    have := Real.sqrt_nonneg (trainingTestRatio N n)
    positivity
  linarith

/-- **Leading exponent equalization identity (`\eqref{eq:delta}`).**
For $N > 0$ and $n > 0$, at $\Delta = \text{optimalDeltaSubset } N\,n\,hM\,T$:
1. $\frac{\Delta^2}{2} = \frac{\alpha \min_{i \ne j} V(T_i, T_j)^2}{2(1 + \sqrt{\alpha})^2}$, and
2. $\frac{\alpha (\min_{i \ne j} V(T_i, T_j) - \Delta)^2}{2} =
   \frac{\alpha \min_{i \ne j} V(T_i, T_j)^2}{2(1 + \sqrt{\alpha})^2}$. -/
lemma optimalDeltaSubset_exponents_eq (hN : 0 < N) (hn : 0 < n) (hM : 2 ≤ M)
    (T : Fin M → X → ℝ) :
    optimalDeltaSubset N n hM T ^ 2 / 2 =
        trainingTestRatio N n * minPairwiseTvDist hM T ^ 2 /
          (2 * (1 + Real.sqrt (trainingTestRatio N n)) ^ 2) ∧
      trainingTestRatio N n * (minPairwiseTvDist hM T - optimalDeltaSubset N n hM T) ^ 2 / 2 =
        trainingTestRatio N n * minPairwiseTvDist hM T ^ 2 /
          (2 * (1 + Real.sqrt (trainingTestRatio N n)) ^ 2) := by
  set α : ℝ := trainingTestRatio N n
  set s : ℝ := Real.sqrt α
  have hα_pos : 0 < α := trainingTestRatio_pos hN hn
  have h1s_ne : 1 + s ≠ 0 := by
    have := Real.sqrt_nonneg α
    linarith
  have hs_sq : s ^ 2 = α := Real.sq_sqrt hα_pos.le
  constructor
  · rw [optimalDeltaSubset_def]
    change (s * minPairwiseTvDist hM T / (1 + s)) ^ 2 / 2 =
      α * minPairwiseTvDist hM T ^ 2 / (2 * (1 + s) ^ 2)
    rw [div_pow, mul_pow, hs_sq, div_div]
    ring
  · rw [sub_optimalDeltaSubset_eq]
    change α * (minPairwiseTvDist hM T / (1 + s)) ^ 2 / 2 =
      α * minPairwiseTvDist hM T ^ 2 / (2 * (1 + s) ^ 2)
    rw [div_pow, mul_div_assoc', div_div]
    ring

/-- **Proposition 2 (`\label{thm:prop_2}`, Section III-A & Appendix B).**
If $V(T_i, P_i) \le \epsilon \min_{j \ne k} V(T_j, T_k)$ for all $i \in \mathrm{Fin}\,M$ where
$1 + 2\epsilon > 0$, then
$$\min_{i \ne j} V(T_i, T_j) \ge \frac{\min_{i \ne j} V(P_i, P_j)}{1 + 2\epsilon}.$$ -/
theorem proposition2_minPairwiseTvDist_ge (hM : 2 ≤ M) (T P : Fin M → X → ℝ)
    {ε : ℝ} (hε : 0 < 1 + 2 * ε)
    (hTP : ∀ i : Fin M, finTvDist (T i) (P i) ≤ ε * minPairwiseTvDist hM T) :
    minPairwiseTvDist hM P / (1 + 2 * ε) ≤ minPairwiseTvDist hM T := by
  rw [div_le_iff₀ hε]
  obtain ⟨p, hp_mem, hp_eq⟩ := Finset.exists_mem_eq_inf' (offDiagPairs_nonempty hM)
    (fun q : Fin M × Fin M ↦ finTvDist (T q.1) (T q.2))
  have hne : p.1 ≠ p.2 := mem_offDiagPairs_iff.mp hp_mem
  have hT_eq : minPairwiseTvDist hM T = finTvDist (T p.1) (T p.2) := by
    rw [minPairwiseTvDist_def, hp_eq]
  have hP_le : minPairwiseTvDist hM P ≤ finTvDist (P p.1) (P p.2) :=
    minPairwiseTvDist_le hM P hne
  have htri := finTvDist_le_add_three (P p.1) (P p.2) (T p.1) (T p.2)
  have h1 := hTP p.1
  have h2 := hTP p.2
  linarith

/-- **Specialization of Proposition 2 for Section III-A (`\epsilon(\alpha) =
\frac{1}{2(1 + \sqrt{\alpha})}`, line 246).**
When $N > 0$, $n > 0$, and $V(T_i, P_i) \le \frac{\min_{j \ne k} V(T_j, T_k)}{2(1 + \sqrt{\alpha})}$
for all $i$,
$$\frac{\alpha \min_{i \ne j} V(T_i, T_j)^2}{2(1 + \sqrt{\alpha})^2} \ge
  \frac{\alpha \min_{i \ne j} V(P_i, P_j)^2}{2(2 + \sqrt{\alpha})^2}.$$ -/
lemma minPairwiseTvDist_sq_ge_of_eps_subset (hM : 2 ≤ M) (hN : 0 < N) (hn : 0 < n)
    (T P : Fin M → X → ℝ)
    (hTP : ∀ i : Fin M,
      finTvDist (T i) (P i) ≤
        (1 / (2 * (1 + Real.sqrt (trainingTestRatio N n)))) * minPairwiseTvDist hM T) :
    trainingTestRatio N n * minPairwiseTvDist hM P ^ 2 /
        (2 * (2 + Real.sqrt (trainingTestRatio N n)) ^ 2) ≤
      trainingTestRatio N n * minPairwiseTvDist hM T ^ 2 /
        (2 * (1 + Real.sqrt (trainingTestRatio N n)) ^ 2) := by
  set α : ℝ := trainingTestRatio N n
  set s : ℝ := Real.sqrt α
  have hα_pos : 0 < α := trainingTestRatio_pos hN hn
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg α
  have hε : 0 < 1 + 2 * (1 / (2 * (1 + s))) := by positivity
  have hprop2 := proposition2_minPairwiseTvDist_ge hM T P hε hTP
  have h1 : 1 + 2 * (1 / (2 * (1 + s))) = (2 + s) / (1 + s) := by
    have : 1 + s ≠ 0 := by linarith
    field_simp [this]
    ring
  rw [h1] at hprop2
  have hdiv_nn : 0 ≤ minPairwiseTvDist hM P / ((2 + s) / (1 + s)) := by
    have := minPairwiseTvDist_nonneg hM P
    positivity
  have hsq :
      (minPairwiseTvDist hM P / ((2 + s) / (1 + s))) ^ 2 ≤ minPairwiseTvDist hM T ^ 2 :=
    pow_le_pow_left₀ hdiv_nn hprop2 2
  have hmul :
      α * (minPairwiseTvDist hM P / ((2 + s) / (1 + s))) ^ 2 ≤
        α * minPairwiseTvDist hM T ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hα_pos.le
  have hden_pos : 0 < 2 * (1 + s) ^ 2 := by positivity
  have hdiv_le := (div_le_div_iff_of_pos_right hden_pos).mpr hmul
  have halg :
      α * (minPairwiseTvDist hM P / ((2 + s) / (1 + s))) ^ 2 / (2 * (1 + s) ^ 2) =
        α * minPairwiseTvDist hM P ^ 2 / (2 * (2 + s) ^ 2) := by
    have h1s : 1 + s ≠ 0 := by linarith
    have h2s : 2 + s ≠ 0 := by linarith
    field_simp [h1s, h2s]
  rwa [halg] at hdiv_le

/-- The deterministic good-training event for Corollary 1, defined purely in terms of the true
distributions $P_1, \dots, P_M$:
$$\Phi_{\mathrm{Cor1}} = \left\{\omega_{\mathrm{train}} \in \Omega_{\mathrm{train}} \;\middle|\;
  \forall k \in \mathrm{Fin}\,M,\;
  V(\hat{T}_k(\omega_{\mathrm{train}}), P_k) \le
    \frac{\min_{i \ne j} V(P_i, P_j)}{2(2 + \sqrt{\alpha})}\right\}.$$ -/
def corollary1GoodTrainingEvent [DecidableEq X] (hM : 2 ≤ M) (N n : ℕ) (P : Fin M → X → ℝ)
    (Y_train : Fin M → Fin N → Ω_train → X) : Set Ω_train :=
  {ω : Ω_train | ∀ k : Fin M,
    finTvDist (empiricalNominalDist Y_train ω k) (P k) ≤
      minPairwiseTvDist hM P / (2 * (2 + Real.sqrt (trainingTestRatio N n)))}

/-- Membership characterization for `corollary1GoodTrainingEvent`. -/
@[simp, grind =]
lemma mem_corollary1GoodTrainingEvent_iff [DecidableEq X] (hM : 2 ≤ M) (N n : ℕ)
    (P : Fin M → X → ℝ) (Y_train : Fin M → Fin N → Ω_train → X) {ω : Ω_train} :
    ω ∈ corollary1GoodTrainingEvent hM N n P Y_train ↔
      ∀ k : Fin M,
        finTvDist (empiricalNominalDist Y_train ω k) (P k) ≤
          minPairwiseTvDist hM P / (2 * (2 + Real.sqrt (trainingTestRatio N n))) := by
  unfold corollary1GoodTrainingEvent; exact Iff.rfl

/-- Measurability of `corollary1GoodTrainingEvent` when training sample coordinates and
singletons are measurable. -/
lemma measurableSet_corollary1GoodTrainingEvent [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Ω_train]
    (hM : 2 ≤ M) (N n : ℕ) (P : Fin M → X → ℝ)
    {Y_train : Fin M → Fin N → Ω_train → X}
    (hY_meas : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k)) :
    MeasurableSet (corollary1GoodTrainingEvent hM N n P Y_train) := by
  let Q : (Fin M → Fin N → X) → Prop := fun y ↦
    ∀ k : Fin M,
      finTvDist (empiricalNominalDistSeq y k) (P k) ≤
        minPairwiseTvDist hM P / (2 * (2 + Real.sqrt (trainingTestRatio N n)))
  have heq : corollary1GoodTrainingEvent hM N n P Y_train =
      {ω : Ω_train | Q (fun i k ↦ Y_train i k ω)} := by
    ext ω
    have hT : empiricalNominalDist Y_train ω =
        empiricalNominalDistSeq (fun i k ↦ Y_train i k ω) := by
      ext i a
      exact empiricalNominalDist_eq_seq Y_train ω i a
    simp only [mem_corollary1GoodTrainingEvent_iff, Set.mem_ofPred_eq, hT, Q]
  rw [heq]
  exact measurableSet_train_sample hY_meas Q

/-- On $\Phi_{\mathrm{Cor1}}$, the plug-in empirical nominal distributions
$\hat{T}(\omega_{\mathrm{train}})$ satisfy the DGL robustness condition (`IsDGLRobust`) with
deterministic margin $\Delta_P = \frac{\sqrt{\alpha} \min_{i \ne j} V(P_i, P_j)}{2 +
\sqrt{\alpha}}$. -/
lemma isDGLRobust_of_mem_corollary1GoodTrainingEvent [DecidableEq X] (hM : 2 ≤ M) (N n : ℕ)
    (P : Fin M → X → ℝ) (Y_train : Fin M → Fin N → Ω_train → X)
    {ω : Ω_train} (hω : ω ∈ corollary1GoodTrainingEvent hM N n P Y_train) :
    IsDGLRobust hM P (empiricalNominalDist Y_train ω)
      (Real.sqrt (trainingTestRatio N n) * minPairwiseTvDist hM P /
        (2 + Real.sqrt (trainingTestRatio N n))) := by
  rw [isDGLRobust_iff]
  intro i
  rw [isDGLRobustAt_iff, finTvDist_comm]
  set s : ℝ := Real.sqrt (trainingTestRatio N n)
  set d_P : ℝ := minPairwiseTvDist hM P
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have h2s_pos : 0 < 2 + s := by linarith
  have hi_le : finTvDist (empiricalNominalDist Y_train ω i) (P i) ≤ d_P / (2 * (2 + s)) :=
    (mem_corollary1GoodTrainingEvent_iff hM N n P Y_train).mp hω i
  have hrow_ge :
      (1 + s) * d_P / (2 + s) ≤
        minPairwiseTvDistFrom hM (empiricalNominalDist Y_train ω) i := by
    rw [le_minPairwiseTvDistFrom_iff]
    intro j hj
    have hP_ij : d_P ≤ finTvDist (P i) (P j) := minPairwiseTvDist_le hM P hj.symm
    have htri := finTvDist_le_add_three (P i) (P j)
      (empiricalNominalDist Y_train ω i) (empiricalNominalDist Y_train ω j)
    have hj_le : finTvDist (empiricalNominalDist Y_train ω j) (P j) ≤ d_P / (2 * (2 + s)) :=
      (mem_corollary1GoodTrainingEvent_iff hM N n P Y_train).mp hω j
    have halg : d_P - d_P / (2 * (2 + s)) - d_P / (2 * (2 + s)) = (1 + s) * d_P / (2 + s) := by
      field_simp [h2s_pos.ne']
      ring
    linarith
  have hmargin :
      ((1 + s) * d_P / (2 + s) - s * d_P / (2 + s)) / 2 = d_P / (2 * (2 + s)) := by
    field_simp [h2s_pos.ne']
    ring
  linarith

/-- One-sided subset union bound for empirical nominal distributions without requiring `0 < r`:
when `r = 0`, the bound exceeds `1`, while when `r > 0` it follows by the subset union bound. -/
private lemma measureReal_finTvDist_empiricalNominalDist_gt_le_subset_nonneg [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω_train] (μ : Measure Ω_train) [IsProbabilityMeasure μ]
    (hN : 0 < N) {P : Fin M → X → ℝ} {i : Fin M} (hPi : IsProbDist (P i))
    {r : ℝ} (hr : 0 ≤ r)
    {Y_train : Fin M → Fin N → Ω_train → X}
    (hY_meas : ∀ k : Fin N, Measurable (Y_train i k))
    (hY_indep : iIndepFun (Y_train i) μ)
    (hY_dist : ∀ (k : Fin N) (x : X), μ.real {ω | Y_train i k ω = x} = P i x) :
    μ.real {ω : Ω_train | r < finTvDist (empiricalNominalDist Y_train ω i) (P i)} ≤
      Real.exp (-(N : ℝ) *
        (2 * r ^ 2 - (Fintype.card X : ℝ) * Real.log 2 / (N : ℝ))) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hexp_ge_one :
        1 ≤ Real.exp (-(N : ℝ) *
          (2 * (0 : ℝ) ^ 2 - (Fintype.card X : ℝ) * Real.log 2 / (N : ℝ))) := by
      rw [Real.one_le_exp_iff]
      have harg :
          -(N : ℝ) * (2 * (0 : ℝ) ^ 2 - (Fintype.card X : ℝ) * Real.log 2 / (N : ℝ)) =
            (Fintype.card X : ℝ) * Real.log 2 := by
        field_simp [hN_ne]; ring
      rw [harg]
      have hlog2_pos : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
      positivity
    exact measureReal_le_one.trans hexp_ge_one
  · have hsub :
        {ω : Ω_train | r < finTvDist (empiricalNominalDist Y_train ω i) (P i)} ⊆
          ⋃ F ∈ (Finset.univ : Finset (Finset X)),
            {ω : Ω_train | r ≤ empiricalSubsetFreq (Y_train i) ω F - subsetMass (P i) F} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      have hT_prob : IsProbDist (empiricalNominalDist Y_train ω i) :=
        isProbDist_empiricalNominalDist hN Y_train ω i
      rw [← tvDistSupSubset_eq_finTvDist hT_prob hPi, tvDistSupSubset_def] at hω
      obtain ⟨F, _, hF_max⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Finset X))
        (fun A : Finset X ↦ |subsetMass (empiricalNominalDist Y_train ω i) A - subsetMass (P i) A|)
      rw [hF_max] at hω
      rcases le_or_gt (subsetMass (P i) F) (subsetMass (empiricalNominalDist Y_train ω i) F) with
        hle | hgt
      · rw [abs_of_nonneg (sub_nonneg.mpr hle),
          subsetMass_empiricalNominalDist_eq_empiricalSubsetFreq] at hω
        exact Set.mem_biUnion (Finset.mem_univ F) hω.le
      · rw [abs_of_neg (sub_neg.mpr hgt), neg_sub] at hω
        have hcompl := subsetMass_sub_compl
          ((hT_prob.sum_eq_one).trans (hPi.sum_eq_one).symm) F
        have hF_compl :
            r < subsetMass (empiricalNominalDist Y_train ω i) Fᶜ - subsetMass (P i) Fᶜ := by
          linarith
        rw [subsetMass_empiricalNominalDist_eq_empiricalSubsetFreq] at hF_compl
        exact Set.mem_biUnion (Finset.mem_univ Fᶜ) hF_compl.le
    have h1 :
        μ.real {ω : Ω_train | r < finTvDist (empiricalNominalDist Y_train ω i) (P i)} ≤
          ∑ F ∈ (Finset.univ : Finset (Finset X)),
            μ.real {ω : Ω_train | r ≤ empiricalSubsetFreq (Y_train i) ω F - subsetMass (P i) F} :=
      (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le _ _)
    have h2 :
        ∑ F ∈ (Finset.univ : Finset (Finset X)),
            μ.real {ω : Ω_train | r ≤ empiricalSubsetFreq (Y_train i) ω F - subsetMass (P i) F} ≤
          ∑ _F ∈ (Finset.univ : Finset (Finset X)),
            Real.exp (-2 * (N : ℝ) * r ^ 2) :=
      Finset.sum_le_sum fun F _ ↦
        (measureReal_empiricalSubsetFreq_sub_ge_le hN
          (fun k ↦ (hY_meas k).aemeasurable) hY_indep hY_dist F hr_pos.le).1
    have hsum_const :
        ∑ _F ∈ (Finset.univ : Finset (Finset X)),
            Real.exp (-2 * (N : ℝ) * r ^ 2) =
          ((Finset.univ : Finset (Finset X)).card : ℝ) *
            Real.exp (-2 * (N : ℝ) * r ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hcard :
        ((Finset.univ : Finset (Finset X)).card : ℝ) =
          Real.exp ((Fintype.card X : ℝ) * Real.log 2) := by
      rw [Finset.card_univ, Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat,
        ← Real.rpow_natCast (2 : ℝ) (Fintype.card X),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hexp_eq :
        Real.exp ((Fintype.card X : ℝ) * Real.log 2) *
            Real.exp (-2 * (N : ℝ) * r ^ 2) =
          Real.exp (-(N : ℝ) *
            (2 * r ^ 2 - (Fintype.card X : ℝ) * Real.log 2 / (N : ℝ))) := by
      rw [← Real.exp_add]
      congr 1
      have hNlog : (N : ℝ) * ((Fintype.card X : ℝ) * Real.log 2 / (N : ℝ)) =
          (Fintype.card X : ℝ) * Real.log 2 := mul_div_cancel₀ _ hN_ne
      linarith
    exact h1.trans (h2.trans (by rw [hsum_const, hcard, hexp_eq]))

/-- **Corollary 1: Sliced Plug-In DGL Bound (`\label{thm:cor_1}`, `\eqref{eq:upper_bound_2}`,
line 250).**
Without requiring strict separation $\min_{i \ne j} V(P_i, P_j) > 0$, on $\Phi_{\mathrm{Cor1}}$
the test-sample DGL misclassification probability has prefactor $2$ (and hence $\le M$), and the
training failure probability $\mu_{\mathrm{train}}(\Phi_{\mathrm{Cor1}}^c)$ has prefactor $M$,
so their sum satisfies `\eqref{eq:upper_bound_2}` with prefactor $2 M$. -/
theorem corollary1_plugIn_error_and_training_bound {Ω_test : Type*} [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω_train] (μ_train : Measure Ω_train) [IsProbabilityMeasure μ_train]
    [MeasurableSpace Ω_test] (μ_test : Measure Ω_test) [IsProbabilityMeasure μ_test]
    (hM : 2 ≤ M) (hN : 0 < N) (hn : 0 < n)
    {P : Fin M → X → ℝ} (hP : ∀ i, IsProbDist (P i))
    {Y_train : Fin M → Fin N → Ω_train → X}
    (hY_meas : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k))
    (hY_indep : ∀ i : Fin M, iIndepFun (Y_train i) μ_train)
    (hY_dist : ∀ (i : Fin M) (k : Fin N) (x : X),
      μ_train.real {ω | Y_train i k ω = x} = P i x)
    {i₀ : Fin M} {X_seq : Fin n → Ω_test → X}
    (hX_meas : ∀ k : Fin n, Measurable (X_seq k))
    (hX_indep : iIndepFun X_seq μ_test)
    (hX_dist : ∀ (k : Fin n) (x : X), μ_test.real {ω | X_seq k ω = x} = P i₀ x) :
    let E_Cor1 :=
      trainingTestRatio N n * minPairwiseTvDist hM P ^ 2 /
        (2 * (2 + Real.sqrt (trainingTestRatio N n)) ^ 2)
    (∀ ω_train ∈ corollary1GoodTrainingEvent hM N n P Y_train,
      μ_test.real {ω_test : Ω_test |
        dglDecision hM (empiricalNominalDist Y_train ω_train) X_seq ω_test ≠ i₀} ≤
        2 * Real.exp (-(n : ℝ) *
          (E_Cor1 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ)))) ∧
    μ_train.real (corollary1GoodTrainingEvent hM N n P Y_train)ᶜ ≤
      (M : ℝ) * Real.exp (-(n : ℝ) *
        (E_Cor1 - (Fintype.card X : ℝ) * Real.log 2 / (n : ℝ))) ∧
    (∀ ω_train ∈ corollary1GoodTrainingEvent hM N n P Y_train,
      μ_test.real {ω_test : Ω_test |
          dglDecision hM (empiricalNominalDist Y_train ω_train) X_seq ω_test ≠ i₀} +
        μ_train.real (corollary1GoodTrainingEvent hM N n P Y_train)ᶜ ≤
        2 * (M : ℝ) * Real.exp (-(n : ℝ) *
          (E_Cor1 -
            max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
              ((Fintype.card X : ℝ) * Real.log 2 / (n : ℝ))))) := by
  intro E_Cor1
  set α : ℝ := trainingTestRatio N n
  set s : ℝ := Real.sqrt α
  set d_P : ℝ := minPairwiseTvDist hM P
  set Δ_P : ℝ := s * d_P / (2 + s)
  set r_P : ℝ := d_P / (2 * (2 + s))
  have hα_pos : 0 < α := trainingTestRatio_pos hN hn
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hα_pos
  have h2s_pos : 0 < 2 + s := by linarith
  have hs_sq : s ^ 2 = α := Real.sq_sqrt hα_pos.le
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdP_nn : 0 ≤ d_P := minPairwiseTvDist_nonneg hM P
  have hΔ_nn : 0 ≤ Δ_P := by dsimp [Δ_P]; positivity
  have hr_nn : 0 ≤ r_P := by dsimp [r_P]; positivity
  have hΔ_sq : Δ_P ^ 2 / 2 = E_Cor1 := by
    change (s * d_P / (2 + s)) ^ 2 / 2 = α * d_P ^ 2 / (2 * (2 + s) ^ 2)
    rw [div_pow, mul_pow, hs_sq, div_div]
    ring
  have hpart1 :
      ∀ ω_train ∈ corollary1GoodTrainingEvent hM N n P Y_train,
        μ_test.real {ω_test : Ω_test |
          dglDecision hM (empiricalNominalDist Y_train ω_train) X_seq ω_test ≠ i₀} ≤
          2 * Real.exp (-(n : ℝ) *
            (E_Cor1 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) := by
    intro ω_train hω
    have hrob : IsDGLRobust hM P (empiricalNominalDist Y_train ω_train) Δ_P :=
      isDGLRobust_of_mem_corollary1GoodTrainingEvent hM N n P Y_train hω
    have hT_prob : ∀ k, IsProbDist (empiricalNominalDist Y_train ω_train k) :=
      isProbDist_empiricalNominalDist hN Y_train ω_train
    have hdgl := dglDecision_error_prob_hypothesis_le hM hn (hP i₀) hT_prob hΔ_nn
      ((isDGLRobust_iff hM P _ _).mp hrob i₀) (fun k ↦ (hX_meas k).aemeasurable) hX_indep hX_dist
    rwa [hΔ_sq] at hdgl
  have hpart2 :
      μ_train.real (corollary1GoodTrainingEvent hM N n P Y_train)ᶜ ≤
        (M : ℝ) * Real.exp (-(n : ℝ) *
          (E_Cor1 - (Fintype.card X : ℝ) * Real.log 2 / (n : ℝ))) := by
    have hsub :
        (corollary1GoodTrainingEvent hM N n P Y_train)ᶜ ⊆
          ⋃ k ∈ (Finset.univ : Finset (Fin M)),
            {ω : Ω_train | r_P < finTvDist (empiricalNominalDist Y_train ω k) (P k)} := by
      intro ω hω
      simp only [mem_corollary1GoodTrainingEvent_iff, Set.mem_compl_iff, not_forall, not_le] at hω
      obtain ⟨k, hk⟩ := hω
      exact Set.mem_biUnion (Finset.mem_univ k) hk
    have h1 :
        μ_train.real (corollary1GoodTrainingEvent hM N n P Y_train)ᶜ ≤
          ∑ k ∈ (Finset.univ : Finset (Fin M)),
            μ_train.real
              {ω : Ω_train | r_P < finTvDist (empiricalNominalDist Y_train ω k) (P k)} :=
      (measureReal_mono hsub (measure_ne_top μ_train _)).trans
        (measureReal_biUnion_finset_le _ _)
    have h2 :
        ∑ k ∈ (Finset.univ : Finset (Fin M)),
            μ_train.real
              {ω : Ω_train | r_P < finTvDist (empiricalNominalDist Y_train ω k) (P k)} ≤
          ∑ _k ∈ (Finset.univ : Finset (Fin M)),
            Real.exp (-(N : ℝ) *
              (2 * r_P ^ 2 - (Fintype.card X : ℝ) * Real.log 2 / (N : ℝ))) :=
      Finset.sum_le_sum fun k _ ↦
        measureReal_finTvDist_empiricalNominalDist_gt_le_subset_nonneg μ_train hN (hP k) hr_nn
          (hY_meas k) (hY_indep k) (hY_dist k)
    have hN_eq : (N : ℝ) = α * (n : ℝ) := (trainingTestRatio_mul_cast N hn).symm
    have hexp_eq :
        -(N : ℝ) * (2 * r_P ^ 2 - (Fintype.card X : ℝ) * Real.log 2 / (N : ℝ)) =
          -(n : ℝ) * (E_Cor1 - (Fintype.card X : ℝ) * Real.log 2 / (n : ℝ)) := by
      change -(N : ℝ) *
          (2 * (d_P / (2 * (2 + s))) ^ 2 - (Fintype.card X : ℝ) * Real.log 2 / (N : ℝ)) =
        -(n : ℝ) *
          (α * d_P ^ 2 / (2 * (2 + s) ^ 2) - (Fintype.card X : ℝ) * Real.log 2 / (n : ℝ))
      have hNr : (N : ℝ) * (2 * (d_P / (2 * (2 + s))) ^ 2) =
          (n : ℝ) * (α * d_P ^ 2 / (2 * (2 + s) ^ 2)) := by
        rw [hN_eq]
        have h2s_ne : 2 + s ≠ 0 := h2s_pos.ne'
        field_simp [h2s_ne]
      have hNlog : (N : ℝ) * ((Fintype.card X : ℝ) * Real.log 2 / (N : ℝ)) =
          (n : ℝ) * ((Fintype.card X : ℝ) * Real.log 2 / (n : ℝ)) := by
        rw [mul_div_cancel₀ _ hN_ne, mul_div_cancel₀ _ hn_ne]
      linarith
    refine h1.trans (h2.trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hexp_eq]
  refine ⟨hpart1, hpart2, fun ω_train hω ↦ ?_⟩
  have hp1 := hpart1 ω_train hω
  set c₁ : ℝ := 2 * Real.log ((M : ℝ) - 1) / (n : ℝ)
  set c₂ : ℝ := (Fintype.card X : ℝ) * Real.log 2 / (n : ℝ)
  have hM_ge : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hc₁ : c₁ ≤ max c₁ c₂ := le_max_left c₁ c₂
  have hc₂ : c₂ ≤ max c₁ c₂ := le_max_right c₁ c₂
  have hexp1 :
      Real.exp (-(n : ℝ) * (E_Cor1 - c₁)) ≤ Real.exp (-(n : ℝ) * (E_Cor1 - max c₁ c₂)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hexp2 :
      Real.exp (-(n : ℝ) * (E_Cor1 - c₂)) ≤ Real.exp (-(n : ℝ) * (E_Cor1 - max c₁ c₂)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hexp_nn : 0 ≤ Real.exp (-(n : ℝ) * (E_Cor1 - max c₁ c₂)) := Real.exp_nonneg _
  nlinarith

/-- **Corollary 1: Unconditional Joint Bayesian Classification Bound (`\label{thm:cor_1}`,
`\eqref{eq:upper_bound_2}`, line 250).**
On the full joint product space $(\Omega_{\mathrm{train}} \times \Omega_{\mathrm{test}},
\mu_{\mathrm{train}} \otimes \mu_{\mathrm{test}})$ for any $M \ge 2$, $N > 0$, $n > 0$, any
true source distributions $P_1, \dots, P_M$ (`IsProbDist (P i)`), and any Bayesian prior
distribution $\pi$ (`IsProbDist π`), without assuming $\min_{i \ne j} V(P_i, P_j) > 0$:
1. For every true hypothesis $i_0 \in \mathrm{Fin}\,M$,
   $$(\mu_{\mathrm{train}} \otimes \mu_{\mathrm{test}}(i_0))[e_{\mathrm{CL}}] \le
     2 M \exp\left(-n \left(\frac{\alpha \min_{i \ne j} V(P_i, P_j)^2}{2(2 + \sqrt{\alpha})^2}
       - \max\left\{\frac{2\ln(M-1)}{n}, \frac{|\mathcal{X}|\ln 2}{n}\right\}\right)\right);$$
2. Averaged over the prior $\pi$,
   $$\mathrm{bayesianPlugInError} \le
     2 M \exp\left(-n \left(\frac{\alpha \min_{i \ne j} V(P_i, P_j)^2}{2(2 + \sqrt{\alpha})^2}
       - \max\left\{\frac{2\ln(M-1)}{n}, \frac{|\mathcal{X}|\ln 2}{n}\right\}\right)\right).$$ -/
theorem corollary1_joint_bayesian_error_le {Ω_test : Fin M → Type*} [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω_train] (μ_train : Measure Ω_train) [IsProbabilityMeasure μ_train]
    [∀ i, MeasurableSpace (Ω_test i)] (μ_test : ∀ i, Measure (Ω_test i))
    [∀ i, IsProbabilityMeasure (μ_test i)]
    (hM : 2 ≤ M) (hN : 0 < N) (hn : 0 < n)
    {π : Fin M → ℝ} (hπ : IsProbDist π)
    {P : Fin M → X → ℝ} (hP : ∀ i, IsProbDist (P i))
    {Y_train : Fin M → Fin N → Ω_train → X}
    (hY_meas : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k))
    (hY_indep : ∀ i : Fin M, iIndepFun (Y_train i) μ_train)
    (hY_dist : ∀ (i : Fin M) (k : Fin N) (x : X),
      μ_train.real {ω | Y_train i k ω = x} = P i x)
    {X_seq : ∀ i, Fin n → Ω_test i → X}
    (hX_meas : ∀ (i : Fin M) (k : Fin n), Measurable (X_seq i k))
    (hX_indep : ∀ i : Fin M, iIndepFun (X_seq i) (μ_test i))
    (hX_dist : ∀ (i : Fin M) (k : Fin n) (x : X),
      (μ_test i).real {ω | X_seq i k ω = x} = P i x) :
    let E_Cor1 :=
      trainingTestRatio N n * minPairwiseTvDist hM P ^ 2 /
        (2 * (2 + Real.sqrt (trainingTestRatio N n)) ^ 2)
    let rhs :=
      2 * (M : ℝ) * Real.exp (-(n : ℝ) *
        (E_Cor1 -
          max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
            ((Fintype.card X : ℝ) * Real.log 2 / (n : ℝ))))
    (∀ i₀ : Fin M,
      (μ_train.prod (μ_test i₀)).real
        {p : Ω_train × Ω_test i₀ |
          dglDecision hM (empiricalNominalDist Y_train p.1) (X_seq i₀) p.2 ≠ i₀} ≤ rhs) ∧
      bayesianPlugInError hM μ_train μ_test π Y_train X_seq ≤ rhs := by
  intro E_Cor1 rhs
  set Φ₁ : Set Ω_train := corollary1GoodTrainingEvent hM N n P Y_train
  have hΦ₁_meas : MeasurableSet Φ₁ :=
    measurableSet_corollary1GoodTrainingEvent hM N n P hY_meas
  have hhyp : ∀ i₀ : Fin M,
      (μ_train.prod (μ_test i₀)).real
        {p : Ω_train × Ω_test i₀ |
          dglDecision hM (empiricalNominalDist Y_train p.1) (X_seq i₀) p.2 ≠ i₀} ≤ rhs := by
    intro i₀
    obtain ⟨h1, h2, _⟩ := corollary1_plugIn_error_and_training_bound μ_train (μ_test i₀)
      hM hN hn hP hY_meas hY_indep hY_dist (hX_meas i₀) (hX_indep i₀) (hX_dist i₀)
    let E : Set (Ω_train × Ω_test i₀) :=
      {p | dglDecision hM (empiricalNominalDist Y_train p.1) (X_seq i₀) p.2 ≠ i₀}
    let Φ_prod : Set (Ω_train × Ω_test i₀) := Φ₁ ×ˢ Set.univ
    have hE_meas : MeasurableSet E :=
      measurableSet_dglDecision_plugIn_ne hM hY_meas (hX_meas i₀) i₀
    have hΦ_prod_meas : MeasurableSet Φ_prod := hΦ₁_meas.prod MeasurableSet.univ
    have hcompl_eq : Φ_prodᶜ = Φ₁ᶜ ×ˢ Set.univ := by
      ext ⟨ω₁, ω₂⟩; simp [Φ_prod]
    have hcompl_meas :
        (μ_train.prod (μ_test i₀)).real Φ_prodᶜ = μ_train.real Φ₁ᶜ := by
      rw [hcompl_eq, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
    set B₁ : ℝ :=
      2 * Real.exp (-(n : ℝ) * (E_Cor1 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ)))
    have hB₁_nn : 0 ≤ B₁ := by positivity
    have hslice : ∀ ω_train : Ω_train,
        (μ_test i₀).real (Prod.mk ω_train ⁻¹' (E ∩ Φ_prod)) ≤ B₁ := by
      intro ω_train
      by_cases hω : ω_train ∈ Φ₁
      · have hpre_sub : Prod.mk ω_train ⁻¹' (E ∩ Φ_prod) ⊆
            {ω_test : Ω_test i₀ |
              dglDecision hM (empiricalNominalDist Y_train ω_train) (X_seq i₀) ω_test ≠ i₀} :=
          fun _ h ↦ h.1
        exact (measureReal_mono hpre_sub (measure_ne_top _ _)).trans (h1 ω_train hω)
      · have hpre_empty : Prod.mk ω_train ⁻¹' (E ∩ Φ_prod) = ∅ := by
          ext ω_test; simp [Φ_prod, hω]
        rw [hpre_empty, measureReal_empty]
        exact hB₁_nn
    have hinter := measureReal_prod_le_of_forall_slice_le μ_train (μ_test i₀)
      (hE_meas.inter hΦ_prod_meas) hB₁_nn hslice
    have htot := measureReal_error_le_inter_add_compl (μ_train.prod (μ_test i₀)) E Φ_prod
    set c₁ : ℝ := 2 * Real.log ((M : ℝ) - 1) / (n : ℝ)
    set c₂ : ℝ := (Fintype.card X : ℝ) * Real.log 2 / (n : ℝ)
    have hM_ge : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hexp1 :
        Real.exp (-(n : ℝ) * (E_Cor1 - c₁)) ≤ Real.exp (-(n : ℝ) * (E_Cor1 - max c₁ c₂)) :=
      Real.exp_le_exp.mpr (by nlinarith [le_max_left c₁ c₂])
    have hexp2 :
        Real.exp (-(n : ℝ) * (E_Cor1 - c₂)) ≤ Real.exp (-(n : ℝ) * (E_Cor1 - max c₁ c₂)) :=
      Real.exp_le_exp.mpr (by nlinarith [le_max_right c₁ c₂])
    have hexp_nn : 0 ≤ Real.exp (-(n : ℝ) * (E_Cor1 - max c₁ c₂)) := Real.exp_nonneg _
    change (μ_train.prod (μ_test i₀)).real E ≤
      2 * (M : ℝ) * Real.exp (-(n : ℝ) * (E_Cor1 - max c₁ c₂))
    nlinarith
  refine ⟨hhyp, ?_⟩
  calc
    bayesianPlugInError hM μ_train μ_test π Y_train X_seq
        ≤ ∑ i : Fin M, π i * rhs :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hhyp i) (hπ.nonneg i)
    _ = (∑ i : Fin M, π i) * rhs := (Finset.sum_mul _ _ _).symm
    _ = rhs := by rw [hπ.sum_eq_one, one_mul]

/-- Substitution of Proposition 2 (`minPairwiseTvDist_sq_ge_of_eps_subset`) into the exponent of
Theorem 1 yields the Corollary 1 upper bound exponent (`\eqref{eq:upper_bound_2}`). -/
theorem corollary1_exponent_bound_le (hM : 2 ≤ M) (hN : 0 < N) (hn : 0 < n)
    (T P : Fin M → X → ℝ)
    (hTP : ∀ i : Fin M,
      finTvDist (T i) (P i) ≤
        (1 / (2 * (1 + Real.sqrt (trainingTestRatio N n)))) * minPairwiseTvDist hM T) :
    2 * (M : ℝ) * Real.exp (-(n : ℝ) *
        (trainingTestRatio N n * minPairwiseTvDist hM T ^ 2 /
          (2 * (1 + Real.sqrt (trainingTestRatio N n)) ^ 2) -
          max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
            ((Fintype.card X : ℝ) * Real.log 2 / (n : ℝ)))) ≤
      2 * (M : ℝ) * Real.exp (-(n : ℝ) *
        (trainingTestRatio N n * minPairwiseTvDist hM P ^ 2 /
          (2 * (2 + Real.sqrt (trainingTestRatio N n)) ^ 2) -
          max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
            ((Fintype.card X : ℝ) * Real.log 2 / (n : ℝ)))) := by
  have hsq := minPairwiseTvDist_sq_ge_of_eps_subset hM hN hn T P hTP
  have hM_nn : (0 : ℝ) ≤ 2 * (M : ℝ) := by positivity
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM_nn
  nlinarith

/-! ### 3. Concrete 5-Hypothesis Ternary Benchmark and Non-Vacuity Witness -/

/-- The concrete 5-hypothesis probability distribution family on a ternary alphabet
$\mathcal{X} = \{1, 2, 3\}$ (`Fin 3`) from Section III-A (lines 264–271):
- $P_1 = [0.1, 0.8, 0.1]$ (`i = 0`)
- $P_2 = [0.3, 0.2, 0.5]$ (`i = 1`)
- $P_3 = [0.6, 0.1, 0.3]$ (`i = 2`)
- $P_4 = [0.4, 0.4, 0.2]$ (`i = 3`)
- $P_5 = [0.3, 0.6, 0.1]$ (`i = 4`). -/
def afserTernaryDist (i : Fin 5) (a : Fin 3) : ℝ :=
  match i.val, a.val with
  | 0, 0 => 1 / 10
  | 0, 1 => 8 / 10
  | 0, _ => 1 / 10
  | 1, 0 => 3 / 10
  | 1, 1 => 2 / 10
  | 1, _ => 5 / 10
  | 2, 0 => 6 / 10
  | 2, 1 => 1 / 10
  | 2, _ => 3 / 10
  | 3, 0 => 4 / 10
  | 3, 1 => 4 / 10
  | 3, _ => 2 / 10
  | _, 0 => 3 / 10
  | _, 1 => 6 / 10
  | _, _ => 1 / 10

/-- Every distribution in `afserTernaryDist` is a valid probability distribution on `Fin 3`. -/
theorem isProbDist_afserTernaryDist (i : Fin 5) :
    IsProbDist (afserTernaryDist i) := by
  constructor
  · intro a
    fin_cases i <;> fin_cases a <;> norm_num [afserTernaryDist]
  · rw [Fin.sum_univ_three]
    fin_cases i <;> norm_num [afserTernaryDist]

/-- **Section III-A benchmark pairwise separation (lines 264–271).**
The 5-hypothesis ternary-alphabet family `afserTernaryDist` has exact minimum pairwise total
variation distance $\min_{i \ne j} V(P_i, P_j) = 1 / 5$. -/
theorem minPairwiseTvDist_afserTernaryDist_eq :
    minPairwiseTvDist (by decide : 2 ≤ 5) afserTernaryDist = 1 / 5 := by
  apply le_antisymm
  · have h34 : (3 : Fin 5) ≠ 4 := by decide
    refine (minPairwiseTvDist_le (by decide : 2 ≤ 5) afserTernaryDist h34).trans_eq ?_
    rw [finTvDist_apply, Fin.sum_univ_three]
    simp [afserTernaryDist]
    norm_num
  · rw [le_minPairwiseTvDist_iff]
    intro i j hij
    rw [finTvDist_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      first
      | contradiction
      | (simp [afserTernaryDist]; norm_num)

/-- **Intended-domain non-vacuity witness for Corollary 1 on `afserTernaryDist`.**
Constructing the canonical product training measure $\mu_{\mathrm{train}}$ and test measures
$\mu_{\mathrm{test}}(i)$ on finite sequence spaces with $M = 5$, $|\mathcal{X}| = 3$, uniform
prior $\pi \equiv 1/5$, $n = 1000$, $N = 100000$ ($\alpha = 100$), all hypotheses of
`corollary1_joint_bayesian_error_le` hold jointly and yield `bayesianPlugInError < 1`. -/
theorem corollary1_afserTernaryDist_nonvacuous :
    let M := 5
    let N := 100000
    let n := 1000
    let hM : 2 ≤ M := by decide
    let π : Fin M → ℝ := fun _ ↦ 1 / 5
    let P_meas : Fin M → Measure (Fin 3) :=
      fun i ↦ (isProbDist_afserTernaryDist i).toPMF.toMeasure
    let μ_train : Measure (Fin M × Fin N → Fin 3) :=
      Measure.pi fun p : Fin M × Fin N ↦ P_meas p.1
    let μ_test : Fin M → Measure (Fin n → Fin 3) :=
      fun i ↦ Measure.pi fun _ : Fin n ↦ P_meas i
    let Y_train : Fin M → Fin N → (Fin M × Fin N → Fin 3) → Fin 3 :=
      fun i k ω ↦ ω (i, k)
    let X_seq : Fin M → Fin n → (Fin n → Fin 3) → Fin 3 := fun _ k ω ↦ ω k
    IsProbDist π ∧
      bayesianPlugInError hM μ_train μ_test π Y_train X_seq ≤
        2 * (M : ℝ) * Real.exp (-(n : ℝ) *
          (trainingTestRatio N n * minPairwiseTvDist hM afserTernaryDist ^ 2 /
            (2 * (2 + Real.sqrt (trainingTestRatio N n)) ^ 2) -
            max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
              ((Fintype.card (Fin 3) : ℝ) * Real.log 2 / (n : ℝ)))) ∧
      2 * (M : ℝ) * Real.exp (-(n : ℝ) *
        (trainingTestRatio N n * minPairwiseTvDist hM afserTernaryDist ^ 2 /
          (2 * (2 + Real.sqrt (trainingTestRatio N n)) ^ 2) -
          max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
            ((Fintype.card (Fin 3) : ℝ) * Real.log 2 / (n : ℝ)))) < 1 := by
  intro M N n hM π P_meas μ_train μ_test Y_train X_seq
  have hπ : IsProbDist π := ⟨fun _ ↦ by norm_num, by norm_num [π, M]⟩
  have hP_prob : ∀ i, IsProbDist (afserTernaryDist i) := isProbDist_afserTernaryDist
  have hY_meas : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k) := fun i k ↦
    measurable_pi_apply (i, k)
  have hY_full_indep : iIndepFun (fun p (ω : Fin M × Fin N → Fin 3) ↦ ω p) μ_train :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hY_indep : ∀ i : Fin M, iIndepFun (Y_train i) μ_train := fun i ↦
    hY_full_indep.precomp fun k₁ k₂ h ↦ (Prod.mk.inj h).2
  have hY_dist : ∀ (i : Fin M) (k : Fin N) (x : Fin 3),
      μ_train.real {ω | Y_train i k ω = x} = afserTernaryDist i x := fun i k x ↦ by
    have hmap :=
      (MeasureTheory.measurePreserving_eval (fun p : Fin M × Fin N ↦ P_meas p.1) (i, k)).map_eq
    have hset : {ω : Fin M × Fin N → Fin 3 | Y_train i k ω = x} =
        (fun ω ↦ ω (i, k)) ⁻¹' {x} := rfl
    rw [measureReal_def, hset, ← Measure.map_apply (hY_meas i k) (measurableSet_singleton x)]
    change ((μ_train.map (fun ω ↦ ω (i, k))) {x}).toReal = _
    rw [hmap]
    simp only [P_meas]
    rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
      (hP_prob i).toReal_toPMF_apply]
  have hX_meas : ∀ (i : Fin M) (k : Fin n), Measurable (X_seq i k) := fun _ k ↦
    measurable_pi_apply k
  have hX_indep : ∀ i : Fin M, iIndepFun (X_seq i) (μ_test i) := fun _ ↦
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hX_dist : ∀ (i : Fin M) (k : Fin n) (x : Fin 3),
      (μ_test i).real {ω | X_seq i k ω = x} = afserTernaryDist i x := fun i k x ↦ by
    have hmap :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P_meas i) k).map_eq
    have hset : {ω : Fin n → Fin 3 | X_seq i k ω = x} = (fun ω ↦ ω k) ⁻¹' {x} := rfl
    rw [measureReal_def, hset, ← Measure.map_apply (hX_meas i k) (measurableSet_singleton x)]
    change ((μ_test i).map (fun ω ↦ ω k) {x}).toReal = _
    rw [hmap]
    simp only [P_meas]
    rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
      (hP_prob i).toReal_toPMF_apply]
  have hbound := (corollary1_joint_bayesian_error_le μ_train μ_test hM (by decide : 0 < N)
    (by decide : 0 < n) hπ hP_prob hY_meas hY_indep hY_dist hX_meas hX_indep hX_dist).2
  refine ⟨hπ, hbound, ?_⟩
  rw [minPairwiseTvDist_afserTernaryDist_eq]
  have hα : trainingTestRatio N n = 100 := by
    rw [trainingTestRatio_def]; norm_num [N, n]
  have hsqrt : Real.sqrt (trainingTestRatio N n) = 10 := by
    rw [hα, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2e : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    norm_num at h
    exact h
  have hlog2 : Real.log 2 < 1 := by
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  have hlog4 : 2 * Real.log ((M : ℝ) - 1) < 4 := by
    have h4eq : ((M : ℝ) - 1) = (2 : ℝ) ^ 2 := by norm_num [M]
    rw [h4eq, Real.log_pow, Nat.cast_ofNat]
    linarith
  have hcard3 : ((Fintype.card (Fin 3) : ℝ) * Real.log 2) < 4 := by
    rw [Fintype.card_fin]
    norm_num
    linarith
  have hmax_le :
      max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
        ((Fintype.card (Fin 3) : ℝ) * Real.log 2 / (n : ℝ)) < 4 / (n : ℝ) := by
    rw [max_lt_iff]
    exact ⟨div_lt_div_of_pos_right hlog4 (by norm_num [n]),
      div_lt_div_of_pos_right hcard3 (by norm_num [n])⟩
  have harg_gt :
      (4 : ℝ) < (n : ℝ) *
        (trainingTestRatio N n * (1 / 5 : ℝ) ^ 2 /
          (2 * (2 + Real.sqrt (trainingTestRatio N n)) ^ 2) -
          max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
            ((Fintype.card (Fin 3) : ℝ) * Real.log 2 / (n : ℝ))) := by
    rw [hsqrt, hα]
    have hn_eq : (n : ℝ) = 1000 := by norm_num [n]
    rw [hn_eq]
    nlinarith
  have hexp_lt :
      Real.exp (-(n : ℝ) *
        (trainingTestRatio N n * (1 / 5 : ℝ) ^ 2 /
          (2 * (2 + Real.sqrt (trainingTestRatio N n)) ^ 2) -
          max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
            ((Fintype.card (Fin 3) : ℝ) * Real.log 2 / (n : ℝ)))) < Real.exp (-4) := by
    apply Real.exp_lt_exp.mpr
    linarith
  have hexp_neg4 : 10 * Real.exp (-4) < 1 := by
    have he4 : (10 : ℝ) < Real.exp 4 := by
      calc (10 : ℝ) < (2 : ℝ) ^ 4 := by norm_num
        _ < (Real.exp 1) ^ 4 := by gcongr
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    have hinv : Real.exp (-4) = (Real.exp 4)⁻¹ := Real.exp_neg 4
    rw [hinv, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact he4
  have hM_eq : 2 * (M : ℝ) = 10 := by norm_num [M]
  linarith

end Proposition2AndCorollary1

end Papers.arxiv_2108_12607
