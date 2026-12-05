module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Koppel, Amrit Singh Bedi, Bhargav
   Ganguly, Vaneet Aggarwal, "Convergence Rates of Average-Reward Multi-agent Reinforcement
   Learning via Randomized Linear Programming", arXiv:2110.12929,
   https://arxiv.org/abs/2110.12929. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Papers.arxiv_2110_12929.Rates

/-!
# Meta-RMAPD High-Probability Boost and Total Sample Complexity (Algorithm 2 and Theorem 2)

Formalization of Algorithm 2 (`M-RMAPD`) and Theorem 2 (``,
``) from Koppel, Bedi, Ganguly, and Aggarwal (`arXiv:2110.12929`):

1. **Multi-trial boosting parameters** (`mrmapdTrials`, `mrmapdEvalDelta`, `mrmapdEvalReward`,
   `evalUniformInit`): `K = ⌈log(2 / δ) / log 3⌉` independent trials satisfying `(1 / 3)^K ≤ δ / 2`,
   per-trial evaluation failure budget `δ / (2 * K)`, and team-averaged evaluation step reward.
2. **Joint two-stage product probability space** (`mrmapdTrialSpace`, `mrmapdEvalKernel`,
   `mrmapdTrialLaw`, `mrmapdLaw`): `K`-fold product measure (`Measure.pi`) over per-trial
   two-stage RMAPD + Monte Carlo policy-evaluation trajectories (`Measure.compProd`), together with
   argmax policy selection (`mrmapdArgmax`, `mrmapdOutputPolicy`).
3. **High-probability sample complexity (`Theorem 2`)** (`mrmapdTotalSamples`,
   `mrmapdTotalSamples_le`, `mrmapd_pac_guarantee`, `mrmapd_sample_complexity`): union-bound proof
   combining `rmapd_convergence_in_probability` and `evalPolicy_sample_complexity` to guarantee
   `ℙ(λ* - ε ≤ λ_{π̃}) ≥ 1 - δ` with explicit `O(τ² t̃_mix² √n ℰ₀ |S| |A| D(Γ, ρ) log(1/δ) / ε²)`
   sample complexity bound.

## Source correspondence

* `conv_analysis.tex` (``, ``),
  `appendix.tex` (``): `mrmapdTrials`, `mrmapdTrialLaw`, `mrmapdLaw`,
  `mrmapdOutputPolicy`, `mrmapdTotalSamples`, `mrmapd_pac_guarantee`, `mrmapd_sample_complexity`.

## Formalization Notes

* `conv_analysis.tex` (``) and `appendix.tex` line 1077 write
  `K = log_{1/3}(δ / 2)` without ceiling rounding `⌈log(2 / δ) / log 3⌉`, and `conv_analysis.tex`
  line 156 writes `Ω(...)` lower-bound notation rather than upper-bound `O(...)` (`appendix.tex`
  line 1054 states the upper bound). Both are formalized accurately via `mrmapdTrials` and
  `mrmapdTotalSamples_le`.
-/

@[expose] public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2110_12929

section BoostingParameters

/-- Number of independent RMAPD + policy-evaluation trials `K = ⌈log(2 / δ) / log 3⌉`. -/
noncomputable def mrmapdTrials (δ : ℝ) : ℕ :=
  Nat.ceil (Real.log (2 / δ) / Real.log 3)

lemma mrmapdTrials_def (δ : ℝ) :
    mrmapdTrials δ = Nat.ceil (Real.log (2 / δ) / Real.log 3) := rfl

lemma one_le_mrmapdTrials {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    1 ≤ mrmapdTrials δ := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h2δ : 1 < 2 / δ := by rw [one_lt_div hδ.1]; linarith [hδ.2]
  have hlog2δ : 0 < Real.log (2 / δ) := Real.log_pos h2δ
  exact Nat.ceil_pos.mpr (div_pos hlog2δ hlog3)

lemma mrmapdTrials_le {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    (mrmapdTrials δ : ℝ) ≤ Real.log (2 / δ) / Real.log 3 + 1 := by
  have hlog3 : 0 ≤ Real.log 3 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le
  have h2δ : 1 ≤ 2 / δ := by rw [one_le_div hδ.1]; linarith [hδ.2]
  have hlog2δ : 0 ≤ Real.log (2 / δ) := Real.log_nonneg h2δ
  exact (Nat.ceil_lt_add_one (div_nonneg hlog2δ hlog3)).le

lemma pow_one_third_le_half_mul_of_mrmapdTrials_le {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {K : ℕ}
    (hK : mrmapdTrials δ ≤ K) :
    (1 / 3 : ℝ) ^ K ≤ δ / 2 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h2δ_pos : 0 < 2 / δ := div_pos two_pos hδ.1
  have hle_div : Real.log (2 / δ) / Real.log 3 ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hK)
  have hle_mul : Real.log (2 / δ) ≤ (K : ℝ) * Real.log 3 := (div_le_iff₀ hlog3).mp hle_div
  have hexp := Real.exp_le_exp.mpr hle_mul
  rw [Real.exp_log h2δ_pos, ← Real.log_pow, Real.exp_log (by positivity)] at hexp
  have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
  calc (1 / 3 : ℝ) ^ K = ((3 : ℝ) ^ K)⁻¹ := by rw [one_div, inv_pow]
    _ ≤ (2 / δ)⁻¹ := inv_anti₀ h2δ_pos hexp
    _ = δ / 2 := inv_div 2 δ

/-- Per-trial policy-evaluation failure budget `δ / (2 * K)`. -/
noncomputable def mrmapdEvalDelta (δ : ℝ) (K : ℕ) : ℝ := δ / (2 * (K : ℝ))

lemma mrmapdEvalDelta_mem_Ioc {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {K : ℕ} (hK : 1 ≤ K) :
    mrmapdEvalDelta δ K ∈ Set.Ioc (0 : ℝ) 1 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_one : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  refine ⟨div_pos hδ.1 (by positivity), ?_⟩
  rw [mrmapdEvalDelta, div_le_one (by positivity)]
  nlinarith [hδ.2]

/-- Uniform initial state distribution `ν₀(s) = |S|⁻¹` for Monte Carlo policy evaluation. -/
noncomputable def evalUniformInit (S : Type*) [Fintype S] : S → ℝ :=
  fun _ ↦ (Fintype.card S : ℝ)⁻¹

lemma isProbDist_evalUniformInit (S : Type*) [Fintype S] [Nonempty S] :
    IsProbDist (evalUniformInit S) := by
  have hS : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ by simp only [evalUniformInit, inv_nonneg, Nat.cast_nonneg], ?_⟩
  simp [evalUniformInit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hS]

/-- Team-averaged step reward `(s, a, s') ↦ |ι|⁻¹ ∑ i, rStep i s a s'` for policy evaluation. -/
noncomputable def mrmapdEvalReward {ι S : Type*} {A : ι → Type*} [Fintype ι]
    (rStep : ι → S → JointAction A → S → ℝ) (s : S) (a : JointAction A) (s' : S) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, rStep i s a s'

lemma mrmapdEvalReward_mem_Icc {ι S : Type*} {A : ι → Type*} [Fintype ι] [Nonempty ι]
    {rStep : ι → S → JointAction A → S → ℝ} (hr : IsLocalStepRewards rStep)
    (s : S) (a : JointAction A) (s' : S) :
    mrmapdEvalReward rStep s a s' ∈ Set.Icc (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ (hr.mem_Icc i s a s').1), ?_⟩
  calc (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, rStep i s a s'
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hr.mem_Icc i s a s').2)
          (by positivity)
    _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact inv_mul_cancel₀ hN.ne'

lemma sum_kernel_mul_mrmapdEvalReward {ι S : Type*} {A : ι → Type*} [Fintype ι] [Fintype S]
    (P : S → JointAction A → S → ℝ) (rStep : ι → S → JointAction A → S → ℝ)
    (s : S) (a : JointAction A) :
    ∑ s' : S, P s a s' * mrmapdEvalReward rStep s a s' = teamReward P rStep s a := by
  simp only [mrmapdEvalReward, teamReward_apply, localReward_apply]
  calc ∑ s' : S, P s a s' * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, rStep i s a s')
      = (Fintype.card ι : ℝ)⁻¹ * ∑ s' : S, ∑ i : ι, P s a s' * rStep i s a s' := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s' : S, P s a s' * rStep i s a s' := by
        rw [Finset.sum_comm]

end BoostingParameters

section MultiRunProbabilitySpace

variable {ι S : Type*} {A : ι → Type*}

/-- Per-trial sample space pairing an Algorithm 1 trajectory `(ℕ → AgentStep ι S A)` with an
augmented Markov policy-evaluation trajectory `(ℕ → S × JointAction A × S)`. -/
abbrev mrmapdTrialSpace (ι S : Type*) (A : ι → Type*) : Type _ :=
  (ℕ → AgentStep ι S A) × (ℕ → S × JointAction A × S)

private noncomputable def prefixTuple {α β : Type*} {K : ℕ} (m₁ m₂ : ℕ)
    (x : Fin K → (ℕ → α) × (ℕ → β)) :
    Fin K → ((_ : Iic m₁) → α) × ((_ : Iic m₂) → β) :=
  fun k ↦ (frestrictLe m₁ (x k).1, frestrictLe m₂ (x k).2)

private lemma measurable_prefixTuple {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {K : ℕ} (m₁ m₂ : ℕ) :
    Measurable (prefixTuple (α := α) (β := β) (K := K) m₁ m₂) :=
  measurable_pi_iff.2 fun k ↦
    ((measurable_frestrictLe (X := fun _ : ℕ ↦ α) m₁).comp
      (measurable_fst.comp (measurable_pi_apply k))).prodMk
      ((measurable_frestrictLe (X := fun _ : ℕ ↦ β) m₂).comp
        (measurable_snd.comp (measurable_pi_apply k)))

private lemma measurableSet_of_dependsOn_prefixTuple {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] {K : ℕ} (m₁ m₂ : ℕ)
    (E : Set (Fin K → (ℕ → α) × (ℕ → β)))
    (hE : ∀ x y, prefixTuple m₁ m₂ x = prefixTuple m₁ m₂ y → (x ∈ E ↔ y ∈ E)) :
    MeasurableSet E := by
  classical
  by_cases hne : Nonempty α ∧ Nonempty β
  · obtain ⟨⟨a₀⟩, ⟨b₀⟩⟩ := hne
    let ext : (Fin K → ((_ : Iic m₁) → α) × ((_ : Iic m₂) → β)) →
        (Fin K → (ℕ → α) × (ℕ → β)) :=
      fun p k ↦
        (fun t ↦ if ht : t ≤ m₁ then (p k).1 ⟨t, mem_Iic.2 ht⟩ else a₀,
         fun t ↦ if ht : t ≤ m₂ then (p k).2 ⟨t, mem_Iic.2 ht⟩ else b₀)
    have hpre : E = prefixTuple m₁ m₂ ⁻¹' (ext ⁻¹' E) := by
      ext x
      refine hE x (ext (prefixTuple m₁ m₂ x)) ?_
      funext k
      ext1
      · funext ⟨t, ht⟩; simp [prefixTuple, ext, frestrictLe, mem_Iic.mp ht]
      · funext ⟨t, ht⟩; simp [prefixTuple, ext, frestrictLe, mem_Iic.mp ht]
    rw [hpre]
    let ind : (Fin K → ((_ : Iic m₁) → α) × ((_ : Iic m₂) → β)) → ℝ :=
      fun p ↦ if p ∈ ext ⁻¹' E then 1 else 0
    have hind_meas : Measurable ind := measurable_of_countable ind
    have hset : ext ⁻¹' E = ind ⁻¹' {1} := by
      ext p; simp [ind]
    rw [hset]
    exact (hind_meas (measurableSet_singleton 1)).preimage (measurable_prefixTuple m₁ m₂)
  · have hEmpty : IsEmpty (Fin K → (ℕ → α) × (ℕ → β)) ∨ IsEmpty (Fin K) := by
      by_cases hK : K = 0
      · subst hK; exact Or.inr inferInstance
      · have hK_pos : 0 < K := Nat.pos_of_ne_zero hK
        rw [not_and_or, not_nonempty_iff, not_nonempty_iff] at hne
        rcases hne with ha | hb
        · exact Or.inl ⟨fun x ↦ ha.false ((x ⟨0, hK_pos⟩).1 0)⟩
        · exact Or.inl ⟨fun x ↦ hb.false ((x ⟨0, hK_pos⟩).2 0)⟩
    rcases hEmpty with hX | hK
    · have := hX
      rw [Set.eq_empty_of_isEmpty E]; exact MeasurableSet.empty
    · have := hK
      by_cases hneE : E.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hneE
        have huniv : E = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦
          (show y = x₀ from funext fun k ↦ (hK.false k).elim) ▸ hx₀
        rw [huniv]; exact MeasurableSet.univ
      · rw [Set.not_nonempty_iff_eq_empty.mp hneE]; exact MeasurableSet.empty

private lemma policyEvalLaw_congr {S A' : Type*} [Fintype S] [DecidableEq S] [Fintype A']
    [MeasurableSpace (S × A' × S)] [MeasurableSingletonClass (S × A' × S)]
    {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {P : S → A' → S → ℝ} (hP : IsMDPTransitionKernel P)
    {π₁ π₂ : Matrix S A' ℝ} (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (hEq : π₁ = π₂) :
    policyEvalLaw hν₀ hP hπ₁ = policyEvalLaw hν₀ hP hπ₂ := by
  subst hEq; rfl

section KernelAndMeasure

variable [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S]
  [∀ i, Fintype (A i)] [DecidableEq (JointAction A)] [∀ i, Nonempty (A i)]
  [MeasurableSpace (AgentStep ι S A)] [MeasurableSingletonClass (AgentStep ι S A)]
  [MeasurableSpace (S × JointAction A × S)] [MeasurableSingletonClass (S × JointAction A × S)]

/-- Markov kernel sampling a policy-evaluation Markov chain trajectory from the output policy
`rmapdOutputPolicy rStep W τ tMix α β T ω` of an RMAPD trajectory `ω`. -/
noncomputable def mrmapdEvalKernel [Nonempty ι] {P : S → JointAction A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) {T : ℕ} (hT : 0 < T) :
    Kernel (ℕ → AgentStep ι S A) (ℕ → S × JointAction A × S) :=
  let prefixExt (h : (_ : Iic (T - 1)) → AgentStep ι S A) : ℕ → AgentStep ι S A :=
    fun t ↦ if ht : t ≤ T - 1 then h ⟨t, mem_Iic.2 ht⟩ else
      fun _ ↦ (Classical.arbitrary S, Classical.arbitrary (JointAction A), Classical.arbitrary S)
  let prefixKernel :
      Kernel ((_ : Iic (T - 1)) → AgentStep ι S A) (ℕ → S × JointAction A × S) :=
    { toFun := fun h ↦
        policyEvalLaw (isProbDist_evalUniformInit S) hP
          (isStochasticMatrix_rmapdOutputPolicy hT rStep hW hτ tMix α β (prefixExt h))
      measurable' := measurable_of_countable _ }
  prefixKernel.comap (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) (T - 1))
    (measurable_frestrictLe (X := fun _ : ℕ ↦ AgentStep ι S A) (T - 1))

lemma mrmapdEvalKernel_apply [Nonempty ι] {P : S → JointAction A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) {T : ℕ} (hT : 0 < T) (ω : ℕ → AgentStep ι S A) :
    mrmapdEvalKernel hP rStep hW hτ tMix α β hT ω =
      policyEvalLaw (isProbDist_evalUniformInit S) hP
        (isStochasticMatrix_rmapdOutputPolicy hT rStep hW hτ tMix α β ω) := by
  dsimp only [mrmapdEvalKernel, Kernel.comap_apply]
  refine policyEvalLaw_congr (isProbDist_evalUniformInit S) hP _ _ ?_
  refine rmapdOutputPolicy_depends_frestrictLe hT rStep W τ tMix α β ?_
  funext ⟨t, ht⟩
  simp [frestrictLe, mem_Iic.mp ht]

instance instIsMarkovKernelMrmapdEvalKernel [Nonempty ι] {P : S → JointAction A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) {T : ℕ} (hT : 0 < T) :
    IsMarkovKernel (mrmapdEvalKernel hP rStep hW hτ tMix α β hT) := by
  refine ⟨fun ω ↦ ?_⟩
  rw [mrmapdEvalKernel_apply]
  infer_instance

/-- Joint probability measure of a single M-RMAPD trial `(ω, ζ)` combining Algorithm 1
(`rmapdLaw`) and Monte Carlo policy evaluation (`mrmapdEvalKernel`). -/
noncomputable def mrmapdTrialLaw [Nonempty ι] {P : S → JointAction A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) {T : ℕ} (hT : 0 < T) :
    Measure (mrmapdTrialSpace ι S A) :=
  rmapdLaw P hP rStep hW hτ tMix α β ⊗ₘ mrmapdEvalKernel hP rStep hW hτ tMix α β hT

instance instIsProbabilityMeasureMrmapdTrialLaw [Nonempty ι] {P : S → JointAction A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) {T : ℕ} (hT : 0 < T) :
    IsProbabilityMeasure (mrmapdTrialLaw hP rStep hW hτ tMix α β hT) := by
  rw [mrmapdTrialLaw]; infer_instance

/-- Joint probability measure over `K` independent M-RMAPD trials. -/
noncomputable def mrmapdLaw [Nonempty ι] {P : S → JointAction A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) {T : ℕ} (hT : 0 < T) (K : ℕ) :
    Measure (Fin K → mrmapdTrialSpace ι S A) :=
  Measure.pi fun _ : Fin K ↦ mrmapdTrialLaw hP rStep hW hτ tMix α β hT

instance instIsProbabilityMeasureMrmapdLaw [Nonempty ι] {P : S → JointAction A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) {T : ℕ} (hT : 0 < T) (K : ℕ) :
    IsProbabilityMeasure (mrmapdLaw hP rStep hW hτ tMix α β hT K) := by
  rw [mrmapdLaw]; infer_instance

end KernelAndMeasure

section SelectionAndOutput

/-- Deterministic argmax trial selector `k* ∈ Fin K` maximizing the empirical score `scores k`. -/
noncomputable def mrmapdArgmax {K : ℕ} (hK : 0 < K) (scores : Fin K → ℝ) : Fin K :=
  (Finset.univ.exists_max_image scores ⟨⟨0, hK⟩, Finset.mem_univ _⟩).choose

lemma mrmapdArgmax_spec {K : ℕ} (hK : 0 < K) (scores : Fin K → ℝ) (k : Fin K) :
    scores k ≤ scores (mrmapdArgmax hK scores) :=
  (Finset.univ.exists_max_image scores ⟨⟨0, hK⟩, Finset.mem_univ _⟩).choose_spec.2
    k (Finset.mem_univ k)

/-- Output randomized joint policy `π̃` selected by Algorithm 2 (M-RMAPD). -/
noncomputable def mrmapdOutputPolicy {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S] [DecidableEq S] [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (T N₀ N_eval : ℕ) {K : ℕ} (hK : 0 < K) (x : Fin K → mrmapdTrialSpace ι S A) :
    Matrix S (JointAction A) ℝ :=
  let kStar := mrmapdArgmax hK fun k ↦
    evalEstimator (mrmapdEvalReward rStep) N₀ N_eval (x k).2
  rmapdOutputPolicy rStep W τ tMix α β T (x kStar).1

lemma isStochasticMatrix_mrmapdOutputPolicy {ι S : Type*} {A : ι → Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] [Fintype S] [DecidableEq S] [Nonempty S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)] [∀ i, Nonempty (A i)]
    (rStep : ι → S → JointAction A → S → ℝ) {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ}
    (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ) (tMix : ℕ) (α β : ℝ) {T : ℕ} (hT : 0 < T)
    (N₀ N_eval : ℕ) {K : ℕ} (hK : 0 < K) (x : Fin K → mrmapdTrialSpace ι S A) :
    IsStochasticMatrix (mrmapdOutputPolicy rStep W τ tMix α β T N₀ N_eval hK x) :=
  isStochasticMatrix_rmapdOutputPolicy hT rStep hW hτ tMix α β _

end SelectionAndOutput

end MultiRunProbabilitySpace

section SampleComplexityTheorem

/-- Total sample count `K * (T + burnIn + evalSamples)` executed by Algorithm 2 (M-RMAPD) at
precision `ε > 0` and failure probability `δ ∈ (0, 1]`. -/
noncomputable def mrmapdTotalSamples (ι S : Type*) (A : ι → Type*) [Fintype ι] [DecidableEq ι]
    [Fintype S] [∀ i, Fintype (A i)] (B : ℕ) (η τ : ℝ) (tMix : ℕ) (ε δ : ℝ) : ℕ :=
  let K := mrmapdTrials δ
  K * (rmapdSampleCount ι S A B η τ tMix (ε / 3) +
    burnInSteps tMix (ε / 3) +
    evalSampleCount tMix (ε / 3) (mrmapdEvalDelta δ K))

/-- Explicit finite-sample upper bound on `mrmapdTotalSamples` showing
`O((τ² t̃_mix² √n ℰ₀ |S| |A| D(Γ, ρ) / ε²) log(1 / δ))` dependence. -/
theorem mrmapdTotalSamples_le {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype S] [Nonempty S] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {B : ℕ} (hB : 1 ≤ B) {η τ : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) (hτ : 1 < τ) (tMix : ℕ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    let K := mrmapdTrials δ
    (mrmapdTotalSamples ι S A B η τ tMix ε δ : ℝ) ≤
      (Real.log (2 / δ) / Real.log 3 + 1) *
        (5184 * τ ^ 2 * (shiftParam tMix) ^ 2 * Real.sqrt (Fintype.card ι : ℝ) *
          rmapdInitBound S A * (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) *
          networkConst ι B η / ε ^ 2 +
          (tMix : ℝ) * (Real.log (6 / ε + 1) / Real.log 2 + 1) +
          162 * ((tMix : ℝ) + 1) * Real.log (4 * (K : ℝ) / δ) / ε ^ 2 + 3) := by
  intro K
  have hK_one : 1 ≤ K := one_le_mrmapdTrials hδ
  have hK_le : (K : ℝ) ≤ Real.log (2 / δ) / Real.log 3 + 1 := mrmapdTrials_le hδ
  have hδ'_mem : mrmapdEvalDelta δ K ∈ Set.Ioc (0 : ℝ) 1 := mrmapdEvalDelta_mem_Ioc hδ hK_one
  have hrmapd := rmapdSampleCount_le (ι := ι) (S := S) (A := A) hB hη₀ hη₁ hτ tMix
    (div_pos hε (by norm_num) : 0 < ε / 3)
  have heval := burnInSteps_add_evalSampleCount_le tMix
    (div_pos hε (by norm_num) : 0 < ε / 3) hδ'_mem
  have hε_eq1 : 576 * τ ^ 2 * (shiftParam tMix) ^ 2 * Real.sqrt (Fintype.card ι : ℝ) *
      rmapdInitBound S A * (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) *
      networkConst ι B η / (ε / 3) ^ 2 =
      5184 * τ ^ 2 * (shiftParam tMix) ^ 2 * Real.sqrt (Fintype.card ι : ℝ) *
        rmapdInitBound S A * (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) *
        networkConst ι B η / ε ^ 2 := by
    field_simp [hε.ne']; ring
  have hε_eq2 : 2 / (ε / 3) + 1 = 6 / ε + 1 := by field_simp [hε.ne']; ring
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hε_eq3 : 18 * ((tMix : ℝ) + 1) * Real.log (2 / mrmapdEvalDelta δ K) / (ε / 3) ^ 2 =
      162 * ((tMix : ℝ) + 1) * Real.log (4 * (K : ℝ) / δ) / ε ^ 2 := by
    have harg : 2 / mrmapdEvalDelta δ K = 4 * (K : ℝ) / δ := by
      dsimp only [mrmapdEvalDelta]
      field_simp [hδ.1.ne', hK_ne]
      ring
    rw [harg]; field_simp [hε.ne']; ring
  rw [hε_eq1] at hrmapd
  rw [hε_eq2, hε_eq3] at heval
  have hsum :
      (rmapdSampleCount ι S A B η τ tMix (ε / 3) + burnInSteps tMix (ε / 3) +
          evalSampleCount tMix (ε / 3) (mrmapdEvalDelta δ K) : ℝ) ≤
        5184 * τ ^ 2 * (shiftParam tMix) ^ 2 * Real.sqrt (Fintype.card ι : ℝ) *
          rmapdInitBound S A * (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) *
          networkConst ι B η / ε ^ 2 +
          (tMix : ℝ) * (Real.log (6 / ε + 1) / Real.log 2 + 1) +
          162 * ((tMix : ℝ) + 1) * Real.log (4 * (K : ℝ) / δ) / ε ^ 2 + 3 := by
    have hsum_raw :
        ((rmapdSampleCount ι S A B η τ tMix (ε / 3) : ℝ) +
            ((burnInSteps tMix (ε / 3) +
              evalSampleCount tMix (ε / 3) (mrmapdEvalDelta δ K) : ℕ) : ℝ)) =
          (rmapdSampleCount ι S A B η τ tMix (ε / 3) : ℝ) +
            ((burnInSteps tMix (ε / 3) : ℝ) +
              (evalSampleCount tMix (ε / 3) (mrmapdEvalDelta δ K) : ℝ)) := by
      push_cast; rfl
    linarith [hrmapd, heval]
  have hm_cast : (mrmapdTotalSamples ι S A B η τ tMix ε δ : ℝ) =
      (K : ℝ) * ((rmapdSampleCount ι S A B η τ tMix (ε / 3) : ℝ) +
        (burnInSteps tMix (ε / 3) : ℝ) +
        (evalSampleCount tMix (ε / 3) (mrmapdEvalDelta δ K) : ℝ)) := by
    dsimp only [mrmapdTotalSamples, K]; push_cast; rfl
  rw [hm_cast]
  exact mul_le_mul hK_le hsum (by positivity) (le_trans (Nat.cast_nonneg K) hK_le)

/-- High-probability (`≥ 1 - δ`) PAC guarantee for Algorithm 2 (M-RMAPD) on any number of trials
`K ≥ mrmapdTrials δ` and inner horizon `T ≥ rmapdSampleCount ι S A B η τ tMix (ε / 3)`. -/
theorem mrmapd_pac_guarantee {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype S] [DecidableEq S] [Nonempty S] [∀ i, Fintype (A i)]
    [DecidableEq (JointAction A)] [∀ i, Nonempty (A i)]
    [MeasurableSpace (AgentStep ι S A)] [MeasurableSingletonClass (AgentStep ι S A)]
    [MeasurableSpace (S × JointAction A × S)] [MeasurableSingletonClass (S × JointAction A × S)]
    {P : S → JointAction A → S → ℝ} {rStep : ι → S → JointAction A → S → ℝ}
    (hr : IsLocalStepRewards rStep) {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ}
    (hW : IsPeriodicNetwork W B η) (hE : IsErgodicMDP P τ) {tMix : ℕ}
    (hFM : IsFastMixingMDP P tMix) {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1)
    {K : ℕ} (hK_ge : mrmapdTrials δ ≤ K)
    {T : ℕ} (hT_ge : rmapdSampleCount ι S A B η τ tMix (ε / 3) ≤ T) :
    let hU := hE.isUnichain
    let hτ := hE.one_lt_tau
    let hP := hU.isMDPTransitionKernel
    let β := rmapdBeta ι S A B η tMix T
    let α := rmapdAlpha ι S A B η tMix T
    let hK := lt_of_lt_of_le (one_le_mrmapdTrials hδ) hK_ge
    let hT := lt_of_lt_of_le
      (one_le_rmapdSampleCount (ι := ι) (S := S) (A := A) hW.one_le hW.eta_pos hW.eta_lt_one hτ tMix
        (div_pos hε (by norm_num) : 0 < ε / 3))
      hT_ge
    let N₀ := burnInSteps tMix (ε / 3)
    let N_eval := evalSampleCount tMix (ε / 3) (mrmapdEvalDelta δ K)
    let law := mrmapdLaw hP rStep hW hτ tMix α β hT K
    (1 - δ : ℝ) ≤ law.real {x | optAvgReward hU rStep - ε ≤
      policyAvgReward rStep (hU.isUnichain_stochastic
        (isStochasticMatrix_mrmapdOutputPolicy rStep hW hτ tMix α β hT N₀ N_eval hK x))} := by
  intro hU hτ hP β α hK hT N₀ N_eval law
  have hε3 : 0 < ε / 3 := div_pos hε (by norm_num)
  have hK1 : 1 ≤ K := hK
  have hδ'_mem : mrmapdEvalDelta δ K ∈ Set.Ioc (0 : ℝ) 1 := mrmapdEvalDelta_mem_Ioc hδ hK1
  let singleLaw := rmapdLaw P hP rStep hW hτ tMix α β
  let trialLaw := mrmapdTrialLaw hP rStep hW hτ tMix α β hT
  let rStepEval := mrmapdEvalReward rStep
  let rbar : S → JointAction A → ℝ := fun s a ↦ ∑ s', P s a s' * rStepEval s a s'
  have hrbar_eq : rbar = teamReward P rStep := by
    ext s a; exact sum_kernel_mul_mrmapdEvalReward P rStep s a
  let goodSingle : Set (ℕ → AgentStep ι S A) :=
    {ω | optAvgReward hU rStep - ε / 3 ≤ policyAvgReward rStep (hU.isUnichain_stochastic
      (isStochasticMatrix_rmapdOutputPolicy hT rStep hW hτ tMix α β ω))}
  let badSingle : Set (ℕ → AgentStep ι S A) := goodSingleᶜ
  have hgoodSingle_meas : MeasurableSet goodSingle := by
    let E : Set (Fin 1 → mrmapdTrialSpace ι S A) := (fun x ↦ (x 0).1) ⁻¹' goodSingle
    have hE_meas : MeasurableSet E := by
      refine measurableSet_of_dependsOn_prefixTuple (T - 1) 0 E fun x y hxy ↦ ?_
      have h0 : frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) (T - 1) (x 0).1 =
          frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) (T - 1) (y 0).1 :=
        congrArg Prod.fst (congrFun hxy 0)
      have hπ := rmapdOutputPolicy_depends_frestrictLe hT rStep W τ tMix α β h0
      simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, goodSingle, hπ]
    let φ : (ℕ → AgentStep ι S A) → (Fin 1 → mrmapdTrialSpace ι S A) :=
      fun ω _ ↦ (ω, fun _ ↦ (Classical.arbitrary S, Classical.arbitrary (JointAction A),
        Classical.arbitrary S))
    have hφ_meas : Measurable φ :=
      measurable_pi_iff.2 fun _ ↦ measurable_id.prodMk measurable_const
    change MeasurableSet (φ ⁻¹' E)
    exact hφ_meas hE_meas
  have hbadSingle_meas : MeasurableSet badSingle := hgoodSingle_meas.compl
  have hsingle_good : (2 / 3 : ℝ) ≤ singleLaw.real goodSingle :=
    rmapd_convergence_in_probability hr hW hE hFM hε3 hT_ge
  have hsingle_bad : singleLaw.real badSingle ≤ 1 / 3 := by
    have htot : singleLaw.real goodSingle + singleLaw.real badSingle = 1 := by
      rw [measureReal_compl hgoodSingle_meas, MeasureTheory.probReal_univ, add_sub_cancel]
    linarith
  let badAllRMAPD : Set (Fin K → mrmapdTrialSpace ι S A) :=
    Set.univ.pi fun _ : Fin K ↦ (Prod.fst ⁻¹' badSingle)
  have hbadAll_le : law.real badAllRMAPD ≤ δ / 2 := by
    have hpi : law badAllRMAPD =
        ∏ _k : Fin K, trialLaw (Prod.fst ⁻¹' badSingle) :=
      Measure.pi_pi (fun _ : Fin K ↦ trialLaw) (fun _ : Fin K ↦ Prod.fst ⁻¹' badSingle)
    have hfst : trialLaw (Prod.fst ⁻¹' badSingle) = singleLaw badSingle := by
      rw [← Measure.map_apply measurable_fst hbadSingle_meas]
      change trialLaw.fst badSingle = singleLaw badSingle
      dsimp only [trialLaw, mrmapdTrialLaw]
      rw [Measure.fst_compProd]
    have hprod_real : law.real badAllRMAPD = (singleLaw.real badSingle) ^ K := by
      rw [Measure.real_def, hpi, ENNReal.toReal_prod]
      simp_rw [hfst, ← Measure.real_def, Finset.prod_const, Finset.card_fin]
    have hpow : (singleLaw.real badSingle) ^ K ≤ (1 / 3 : ℝ) ^ K :=
      pow_le_pow_left₀ measureReal_nonneg hsingle_bad K
    exact hprod_real ▸ hpow.trans (pow_one_third_le_half_mul_of_mrmapdTrials_le hδ hK_ge)
  let badEvalPair : Set (mrmapdTrialSpace ι S A) :=
    {p | ε / 3 < |evalEstimator rStepEval N₀ N_eval p.2 -
      policyAvgReward rStep (hU.isUnichain_stochastic
        (isStochasticMatrix_rmapdOutputPolicy hT rStep hW hτ tMix α β p.1))|}
  have hbadEvalPair_meas : MeasurableSet badEvalPair := by
    let E : Set (Fin 1 → mrmapdTrialSpace ι S A) := (fun x ↦ x 0) ⁻¹' badEvalPair
    have hE_meas : MeasurableSet E := by
      refine measurableSet_of_dependsOn_prefixTuple (T - 1) (N₀ + N_eval) E fun x y hxy ↦ ?_
      have h1 : frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) (T - 1) (x 0).1 =
          frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) (T - 1) (y 0).1 :=
        congrArg Prod.fst (congrFun hxy 0)
      have h2 : frestrictLe (π := fun _ : ℕ ↦ S × JointAction A × S) (N₀ + N_eval) (x 0).2 =
          frestrictLe (π := fun _ : ℕ ↦ S × JointAction A × S) (N₀ + N_eval) (y 0).2 :=
        congrArg Prod.snd (congrFun hxy 0)
      have hπ := rmapdOutputPolicy_depends_frestrictLe hT rStep W τ tMix α β h1
      have hest : evalEstimator rStepEval N₀ N_eval (x 0).2 =
          evalEstimator rStepEval N₀ N_eval (y 0).2 :=
        evalEstimator_eq_of_eqOn rStepEval N₀ N_eval fun k hk ↦
          congrFun h2 ⟨k, mem_Iic.2 hk.le⟩
      simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, badEvalPair, hπ, hest]
    let φ : mrmapdTrialSpace ι S A → (Fin 1 → mrmapdTrialSpace ι S A) := fun p _ ↦ p
    have hφ_meas : Measurable φ := measurable_pi_iff.2 fun _ ↦ measurable_id
    change MeasurableSet (φ ⁻¹' E)
    exact hφ_meas hE_meas
  have htrial_badEval : trialLaw.real badEvalPair ≤ mrmapdEvalDelta δ K := by
    have hω_bound (ω : ℕ → AgentStep ι S A) :
        mrmapdEvalKernel hP rStep hW hτ tMix α β hT ω (Prod.mk ω ⁻¹' badEvalPair) ≤
          ENNReal.ofReal (mrmapdEvalDelta δ K) := by
      let πω := rmapdOutputPolicy rStep W τ tMix α β T ω
      let hπω := isStochasticMatrix_rmapdOutputPolicy hT rStep hW hτ tMix α β ω
      let hPπ := hU.isUnichain_stochastic hπω
      have h_eval := evalPolicy_sample_complexity (isProbDist_evalUniformInit S) hP hπω hPπ
        (fun s a s' ↦ mrmapdEvalReward_mem_Icc hr s a s') hFM.one_le_tMix
        (hFM.mixingDist_le_quarter hπω) hε3 hδ'_mem
      have hpre : Prod.mk ω ⁻¹' badEvalPair =
          {ζ | ε / 3 < |evalEstimator rStepEval N₀ N_eval ζ - policyAverageCost rbar hPπ|} := by
        ext ζ
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, badEvalPair, hrbar_eq,
          policyAvgReward_def]
      rw [mrmapdEvalKernel_apply, hpre]
      have henn := ENNReal.ofReal_le_ofReal h_eval
      rwa [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at henn
    have hcomp : trialLaw badEvalPair =
        ∫⁻ ω, mrmapdEvalKernel hP rStep hW hτ tMix α β hT ω (Prod.mk ω ⁻¹' badEvalPair)
          ∂singleLaw := by
      exact Measure.compProd_apply hbadEvalPair_meas
    have hle_enn : trialLaw badEvalPair ≤ ENNReal.ofReal (mrmapdEvalDelta δ K) := by
      rw [hcomp]
      calc ∫⁻ ω, mrmapdEvalKernel hP rStep hW hτ tMix α β hT ω (Prod.mk ω ⁻¹' badEvalPair)
            ∂singleLaw
          ≤ ∫⁻ _ω, ENNReal.ofReal (mrmapdEvalDelta δ K) ∂singleLaw :=
            lintegral_mono hω_bound
        _ = ENNReal.ofReal (mrmapdEvalDelta δ K) := by
            rw [lintegral_const, measure_univ, mul_one]
    rw [Measure.real_def, ← ENNReal.toReal_ofReal hδ'_mem.1.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  let badEvalAny : Set (Fin K → mrmapdTrialSpace ι S A) :=
    ⋃ k : Fin K, (fun x ↦ x k) ⁻¹' badEvalPair
  have hbadEval_le : law.real badEvalAny ≤ δ / 2 := by
    have hmeas_union : law badEvalAny ≤
        ∑ k : Fin K, law ((fun x ↦ x k) ⁻¹' badEvalPair) :=
      (measure_iUnion_le _).trans_eq (tsum_fintype _)
    have hterm (k : Fin K) : law ((fun x ↦ x k) ⁻¹' badEvalPair) = trialLaw badEvalPair := by
      dsimp only [law, mrmapdLaw]
      rw [← (MeasureTheory.measurePreserving_eval
        (fun _ : Fin K ↦ trialLaw) k).measure_preimage hbadEvalPair_meas.nullMeasurableSet]
    simp_rw [hterm] at hmeas_union
    have hsum_real : law.real badEvalAny ≤
        (Finset.univ : Finset (Fin K)).sum (fun _ ↦ trialLaw.real badEvalPair) := by
      have htot_ne : (∑ _k : Fin K, trialLaw badEvalPair) ≠ ⊤ :=
        (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _).ne
      have hr := ENNReal.toReal_mono htot_ne hmeas_union
      rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)] at hr
      simpa only [Measure.real_def] using hr
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    calc law.real badEvalAny
        ≤ ∑ _k : Fin K, trialLaw.real badEvalPair := hsum_real
      _ ≤ ∑ _k : Fin K, mrmapdEvalDelta δ K := Finset.sum_le_sum fun _ _ ↦ htrial_badEval
      _ = (K : ℝ) * mrmapdEvalDelta δ K := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = δ / 2 := by dsimp only [mrmapdEvalDelta]; field_simp [hK_ne]
  let goodFinal : Set (Fin K → mrmapdTrialSpace ι S A) :=
    {x | optAvgReward hU rStep - ε ≤ policyAvgReward rStep (hU.isUnichain_stochastic
      (isStochasticMatrix_mrmapdOutputPolicy rStep hW hτ tMix α β hT N₀ N_eval hK x))}
  have hgoodFinal_meas : MeasurableSet goodFinal := by
    refine measurableSet_of_dependsOn_prefixTuple (T - 1) (N₀ + N_eval) goodFinal
      fun x y hxy ↦ ?_
    have h_scores : (fun k : Fin K ↦ evalEstimator rStepEval N₀ N_eval (x k).2) =
        fun k : Fin K ↦ evalEstimator rStepEval N₀ N_eval (y k).2 := by
      ext k
      have hk2 : frestrictLe (π := fun _ : ℕ ↦ S × JointAction A × S) (N₀ + N_eval) (x k).2 =
          frestrictLe (π := fun _ : ℕ ↦ S × JointAction A × S) (N₀ + N_eval) (y k).2 :=
        congrArg Prod.snd (congrFun hxy k)
      exact evalEstimator_eq_of_eqOn rStepEval N₀ N_eval fun t ht ↦
        congrFun hk2 ⟨t, mem_Iic.2 ht.le⟩
    have hk_eq : mrmapdArgmax hK (fun k ↦ evalEstimator rStepEval N₀ N_eval (x k).2) =
        mrmapdArgmax hK (fun k ↦ evalEstimator rStepEval N₀ N_eval (y k).2) := by
      simp only [h_scores]
    have hpol_eq : mrmapdOutputPolicy rStep W τ tMix α β T N₀ N_eval hK x =
        mrmapdOutputPolicy rStep W τ tMix α β T N₀ N_eval hK y := by
      dsimp only [mrmapdOutputPolicy]
      rw [show (fun k ↦ evalEstimator (mrmapdEvalReward rStep) N₀ N_eval (x k).2) =
            fun k ↦ evalEstimator rStepEval N₀ N_eval (x k).2 from rfl,
          show (fun k ↦ evalEstimator (mrmapdEvalReward rStep) N₀ N_eval (y k).2) =
            fun k ↦ evalEstimator rStepEval N₀ N_eval (y k).2 from rfl,
          ← hk_eq]
      let kStar := mrmapdArgmax hK fun k ↦ evalEstimator rStepEval N₀ N_eval (x k).2
      have hk1 : frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) (T - 1) (x kStar).1 =
          frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) (T - 1) (y kStar).1 :=
        congrArg Prod.fst (congrFun hxy kStar)
      exact rmapdOutputPolicy_depends_frestrictLe hT rStep W τ tMix α β hk1
    simp only [goodFinal, Set.mem_ofPred_eq, hpol_eq]
  have hcompl_sub : goodFinalᶜ ⊆ badAllRMAPD ∪ badEvalAny := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    have hnot_rmapd : x ∉ badAllRMAPD := hnot.1
    have hnot_eval : x ∉ badEvalAny := hnot.2
    simp only [badAllRMAPD, Set.mem_univ_pi, not_forall, Set.mem_preimage] at hnot_rmapd
    obtain ⟨k₀, hk₀⟩ := hnot_rmapd
    have hk₀' : (x k₀).1 ∈ goodSingle := by
      change ¬ ((x k₀).1 ∈ goodSingleᶜ) at hk₀
      exact not_not.mp hk₀
    have heval_le (k : Fin K) :
        |evalEstimator rStepEval N₀ N_eval (x k).2 -
            policyAvgReward rStep (hU.isUnichain_stochastic
              (isStochasticMatrix_rmapdOutputPolicy hT rStep hW hτ tMix α β (x k).1))| ≤
          ε / 3 := by
      by_contra hlt
      exact hnot_eval (Set.mem_iUnion.mpr ⟨k, by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, badEvalPair]
        exact lt_of_not_ge hlt⟩)
    let kStar := mrmapdArgmax hK fun k ↦ evalEstimator rStepEval N₀ N_eval (x k).2
    have hmax : evalEstimator rStepEval N₀ N_eval (x k₀).2 ≤
        evalEstimator rStepEval N₀ N_eval (x kStar).2 :=
      mrmapdArgmax_spec hK (fun k ↦ evalEstimator rStepEval N₀ N_eval (x k).2) k₀
    have hk₀_abs := abs_le.mp (heval_le k₀)
    have hkStar_abs := abs_le.mp (heval_le kStar)
    have hgood_x : optAvgReward hU rStep - ε ≤
        policyAvgReward rStep (hU.isUnichain_stochastic
          (isStochasticMatrix_mrmapdOutputPolicy rStep hW hτ tMix α β hT N₀ N_eval hK x)) := by
      have heq_pol : policyAvgReward rStep (hU.isUnichain_stochastic
          (isStochasticMatrix_mrmapdOutputPolicy rStep hW hτ tMix α β hT N₀ N_eval hK x)) =
          policyAvgReward rStep (hU.isUnichain_stochastic
            (isStochasticMatrix_rmapdOutputPolicy hT rStep hW hτ tMix α β (x kStar).1)) := rfl
      rw [heq_pol]
      have hk₀_good : optAvgReward hU rStep - ε / 3 ≤
          policyAvgReward rStep (hU.isUnichain_stochastic
            (isStochasticMatrix_rmapdOutputPolicy hT rStep hW hτ tMix α β (x k₀).1)) := hk₀'
      linarith [hk₀_good, hk₀_abs.1, hmax, hkStar_abs.2]
    exact hx (by simpa only [goodFinal, Set.mem_ofPred_eq] using hgood_x)
  have hcompl_le : law.real goodFinalᶜ ≤ δ := by
    have hmono := measureReal_mono hcompl_sub (measure_ne_top law _)
    have hunion := measureReal_union_le (μ := law) badAllRMAPD badEvalAny
    linarith [hmono, hunion, hbadAll_le, hbadEval_le]
  have htot : law.real goodFinal + law.real goodFinalᶜ = 1 := by
    rw [measureReal_compl hgoodFinal_meas, MeasureTheory.probReal_univ, add_sub_cancel]
  change (1 - δ : ℝ) ≤ law.real goodFinal
  linarith

/-- **Theorem 2 (``, ``)**: M-RMAPD with
`K = mrmapdTrials δ` trials and `T = rmapdSampleCount ι S A B η τ tMix (ε / 3)` inner steps per
trial produces an `ε`-optimal policy with probability at least `1 - δ` while using total sample
count `mrmapdTotalSamples ≤ O(τ² t̃_mix² √n ℰ₀ |S| |A| D(Γ, ρ) log(1 / δ) / ε²)`. -/
theorem mrmapd_sample_complexity {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype S] [DecidableEq S] [Nonempty S] [∀ i, Fintype (A i)]
    [DecidableEq (JointAction A)] [∀ i, Nonempty (A i)]
    [MeasurableSpace (AgentStep ι S A)] [MeasurableSingletonClass (AgentStep ι S A)]
    [MeasurableSpace (S × JointAction A × S)] [MeasurableSingletonClass (S × JointAction A × S)]
    {P : S → JointAction A → S → ℝ} {rStep : ι → S → JointAction A → S → ℝ}
    (hr : IsLocalStepRewards rStep) {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ}
    (hW : IsPeriodicNetwork W B η) (hE : IsErgodicMDP P τ) {tMix : ℕ}
    (hFM : IsFastMixingMDP P tMix) {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    let hU := hE.isUnichain
    let hτ := hE.one_lt_tau
    let hP := hU.isMDPTransitionKernel
    let K := mrmapdTrials δ
    let T := rmapdSampleCount ι S A B η τ tMix (ε / 3)
    let β := rmapdBeta ι S A B η tMix T
    let α := rmapdAlpha ι S A B η tMix T
    let hK := one_le_mrmapdTrials hδ
    let hT := one_le_rmapdSampleCount (ι := ι) (S := S) (A := A) hW.one_le hW.eta_pos
      hW.eta_lt_one hτ tMix (div_pos hε (by norm_num) : 0 < ε / 3)
    let N₀ := burnInSteps tMix (ε / 3)
    let N_eval := evalSampleCount tMix (ε / 3) (mrmapdEvalDelta δ K)
    let law := mrmapdLaw hP rStep hW hτ tMix α β hT K
    (1 - δ : ℝ) ≤ law.real {x | optAvgReward hU rStep - ε ≤
        policyAvgReward rStep (hU.isUnichain_stochastic
          (isStochasticMatrix_mrmapdOutputPolicy rStep hW hτ tMix α β hT N₀ N_eval hK x))} ∧
      (mrmapdTotalSamples ι S A B η τ tMix ε δ : ℝ) ≤
        (Real.log (2 / δ) / Real.log 3 + 1) *
          (5184 * τ ^ 2 * (shiftParam tMix) ^ 2 * Real.sqrt (Fintype.card ι : ℝ) *
            rmapdInitBound S A * (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) *
            networkConst ι B η / ε ^ 2 +
            (tMix : ℝ) * (Real.log (6 / ε + 1) / Real.log 2 + 1) +
            162 * ((tMix : ℝ) + 1) * Real.log (4 * (K : ℝ) / δ) / ε ^ 2 + 3) :=
  ⟨mrmapd_pac_guarantee hr hW hE hFM hε hδ le_rfl le_rfl,
   mrmapdTotalSamples_le (ι := ι) (S := S) (A := A) hW.one_le hW.eta_pos hW.eta_lt_one
     hE.one_lt_tau tMix hε hδ⟩

end SampleComplexityTheorem

end Papers.arxiv_2110_12929
