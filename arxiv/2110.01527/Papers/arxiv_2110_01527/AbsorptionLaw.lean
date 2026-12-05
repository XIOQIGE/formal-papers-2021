module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy C. Y. Chan, Douglas S. Fearing,
   Craig Fernandes, Stephanie Kovalchik, "A Markov process approach to untangling intention
   versus execution in tennis", arXiv:2110.01527 (v1), https://arxiv.org/abs/2110.01527. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01527.BellmanValue
public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Policy-Induced Markov Chain Path Laws and Point-Win Absorption Probabilities

Canonical stationary and non-stationary Markov chain path laws and point-win absorption
probability identities formalized under standard Lean axioms for a tennis point modeled on
`PointState T`.

## Main declarations

- `Papers.arxiv_2110_01527.eventuallyWinEvent`,
  `Papers.arxiv_2110_01527.winTransitionEvent`,
  `Papers.arxiv_2110_01527.policyTransitionPMF`,
  `Papers.arxiv_2110_01527.policyMarkovKernel`,
  `Papers.arxiv_2110_01527.policyPathLaw`: measurable point-win events on sample paths
  `ℕ → PointState T` and the induced homogeneous Markov chain path law via
  `TauCeti.Probability.markovChainLaw`.
- `Papers.arxiv_2110_01527.mrpValue_eq_eventuallyWin_prob`,
  `Papers.arxiv_2110_01527.mrpValue_eq_winTransition_prob`,
  `Papers.arxiv_2110_01527.mdpOptimalValue_eq_eventuallyWin_prob`,
  `Papers.arxiv_2110_01527.mdpOptimalValue_eq_winTransition_prob`,
  `Papers.arxiv_2110_01527.mrpValue_win_ne_eventuallyWin_prob`: equality of `mrpValue` and
  `mdpOptimalValue` with the state-absorption probability into `win` on all states $s \neq W$,
  global equality with the reward-`+1` winning transition probability across all states $s$, and
  the boundary discrepancy at $s = W$.
- `Papers.arxiv_2110_01527.IsPermissibleNonstatPolicy`,
  `Papers.arxiv_2110_01527.consPolicy`,
  `Papers.arxiv_2110_01527.nonstatPolicyPathLaw`,
  `Papers.arxiv_2110_01527.nonstatPolicyPathLaw_map_prefix_apply_singleton`,
  `Papers.arxiv_2110_01527.nonstatPolicyPathLaw_const_eq_policyPathLaw`,
  `Papers.arxiv_2110_01527.nonstatPolicyPathLaw_consPolicy_winTransition_toReal`: permissible
  non-stationary randomized Markov policies, canonical path-space probability law on
  `ℕ → PointState T`, finite-prefix cylinder product formula, stationary agreement, and one-step
  Bellman recursion for `consPolicy`.

## Source correspondence

Corresponds to `arXiv:2110.01527v1`, Sections 4.2.2–4.2.3 (Theorem 1, ``):
- Non-stationary Markov rollout policy path laws and one-step Bellman recursion:
  `IsPermissibleNonstatPolicy`, `consPolicy`, `nonstatPolicyPathLaw`,
  `nonstatPolicyPathLaw_map_prefix_apply_singleton`,
  `nonstatPolicyPathLaw_const_eq_policyPathLaw`,
  `nonstatPolicyPathLaw_consPolicy_winTransition_toReal`.
- Value function interpretation as point-win absorption probability: `policyTransitionPMF`,
  `policyMarkovKernel`, `policyPathLaw`, `eventuallyWinEvent`, `winTransitionEvent`,
  `mrpValue_eq_eventuallyWin_prob`, `mrpValue_eq_winTransition_prob`,
  `mdpOptimalValue_eq_eventuallyWin_prob`, `mdpOptimalValue_eq_winTransition_prob`,
  `mrpValue_win_ne_eventuallyWin_prob`.

## Formalization Notes

At the absorbing winning state $s = W$ in Theorem 1 (``), the boundary convention
$V_\varepsilon^\pi(W) = 0$ (and zero self-transition reward $r(W, a, W) = 0$) makes `mrpValue`
equal to the probability `0` of making a point-winning transition (`winTransitionEvent`) on all
states $s$, whereas the state-hit absorption probability (`eventuallyWinEvent`) equals `1` when
starting at $s = W$; see `mrpValue_win_ne_eventuallyWin_prob` (and its calibrated Gaussian court
instantiation in `Papers/arxiv_2110_01527/SelectiveRollout.lean`) and
`README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2110_01527

/-! ### Policy-Induced Markov Chain Path Law and Point-Win Absorption Probability -/

section AbsorptionProbability

/-- Path-space event that the trajectory visits the absorbing `win` state at some finite step. -/
def eventuallyWinEvent {S : Type*} : Set (ℕ → PointState S) := {ω | ∃ n : ℕ, ω n = .win}

/-- Definitional unfolding of `eventuallyWinEvent`. -/
lemma eventuallyWinEvent_def {S : Type*} :
    (eventuallyWinEvent : Set (ℕ → PointState S)) = {ω | ∃ n : ℕ, ω n = .win} := (rfl)

/-- Membership characterization for `eventuallyWinEvent`. -/
@[simp, grind =]
lemma mem_eventuallyWinEvent_iff {S : Type*} {ω : ℕ → PointState S} :
    ω ∈ eventuallyWinEvent ↔ ∃ n : ℕ, ω n = .win := Iff.rfl

/-- `eventuallyWinEvent` is measurable in the product $\sigma$-algebra on `ℕ → PointState S`. -/
theorem measurableSet_eventuallyWinEvent {S : Type*} :
    MeasurableSet (eventuallyWinEvent : Set (ℕ → PointState S)) := by
  have heq : (eventuallyWinEvent : Set (ℕ → PointState S)) =
      ⋃ n : ℕ, (fun ω : ℕ → PointState S ↦ ω n) ⁻¹' {.win} := by ext ω; simp
  exact heq ▸ MeasurableSet.iUnion fun n ↦ (measurable_pi_apply n) (measurableSet_singleton _)

/-- Path-space event that the trajectory makes a reward-`+1` point-winning transition
($\omega_n \neq W \land \omega_{n + 1} = W$). -/
def winTransitionEvent {S : Type*} : Set (ℕ → PointState S) :=
  {ω | ∃ n : ℕ, ω n ≠ .win ∧ ω (n + 1) = .win}

/-- Definitional unfolding of `winTransitionEvent`. -/
lemma winTransitionEvent_def {S : Type*} :
    (winTransitionEvent : Set (ℕ → PointState S)) =
      {ω | ∃ n : ℕ, ω n ≠ .win ∧ ω (n + 1) = .win} := (rfl)

/-- Membership characterization for `winTransitionEvent`. -/
@[simp, grind =]
lemma mem_winTransitionEvent_iff {S : Type*} {ω : ℕ → PointState S} :
    ω ∈ winTransitionEvent ↔ ∃ n : ℕ, ω n ≠ .win ∧ ω (n + 1) = .win := Iff.rfl

/-- `winTransitionEvent` is measurable in the product $\sigma$-algebra on `ℕ → PointState S`. -/
theorem measurableSet_winTransitionEvent {S : Type*} :
    MeasurableSet (winTransitionEvent : Set (ℕ → PointState S)) := by
  have heq : (winTransitionEvent : Set (ℕ → PointState S)) =
      ⋃ n : ℕ, ((fun ω : ℕ → PointState S ↦ ω n) ⁻¹' ({.win} : Set (PointState S))ᶜ) ∩
        ((fun ω : ℕ → PointState S ↦ ω (n + 1)) ⁻¹' {.win}) := by ext ω; simp
  exact heq ▸ MeasurableSet.iUnion fun n ↦
    ((measurable_pi_apply n) (measurableSet_singleton _).compl).inter
      ((measurable_pi_apply (n + 1)) (measurableSet_singleton _))

section PolicyPMF

variable {T A : Type*}

/-- Policy-induced one-step transition PMF $(f_s).\mathrm{bind}(P_s)$ on `PointState T`. -/
def policyTransitionPMF (P : PointState T → A → PMF (PointState T))
    (f : PointState T → PMF A) (s : PointState T) : PMF (PointState T) := (f s).bind (P s)

/-- Definitional unfolding of `policyTransitionPMF`. -/
lemma policyTransitionPMF_def (P : PointState T → A → PMF (PointState T))
    (f : PointState T → PMF A) (s : PointState T) :
    policyTransitionPMF P f s = (f s).bind (P s) := (rfl)

/-- Singleton evaluation of `policyTransitionPMF` as a finite sum over actions. -/
@[simp, grind =]
lemma policyTransitionPMF_apply [Fintype A] (P : PointState T → A → PMF (PointState T))
    (f : PointState T → PMF A) (s s' : PointState T) :
    policyTransitionPMF P f s s' = ∑ a : A, f s a * P s a s' := by
  rw [policyTransitionPMF_def, PMF.bind_apply, tsum_fintype]

/-- Real transition probability evaluation of `policyTransitionPMF`. -/
theorem policyTransitionPMF_toReal [Fintype A] (P : PointState T → A → PMF (PointState T))
    (f : PointState T → PMF A) (s s' : PointState T) :
    (policyTransitionPMF P f s s').toReal = ∑ a : A, (f s a).toReal * (P s a s').toReal := by
  rw [policyTransitionPMF_apply, ENNReal.toReal_sum fun a _ ↦
    ENNReal.mul_ne_top ((f s).apply_ne_top a) ((P s a).apply_ne_top s')]
  exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul

/-- Under `IsAbsorbingTransition`, `policyTransitionPMF` at `win` equals `PMF.pure .win`. -/
theorem policyTransitionPMF_win {P : PointState T → A → PMF (PointState T)}
    (hP : IsAbsorbingTransition P) (f : PointState T → PMF A) :
    policyTransitionPMF P f .win = PMF.pure .win := by
  refine PMF.ext fun s' ↦ ?_
  rw [policyTransitionPMF_def, PMF.bind_apply]
  simp_rw [(isAbsorbingTransition_iff.mp hP).1, ENNReal.tsum_mul_right,
    (f .win).tsum_coe, one_mul]

/-- Under `IsAbsorbingTransition`, `policyTransitionPMF` at `lose` equals `PMF.pure .lose`. -/
theorem policyTransitionPMF_lose {P : PointState T → A → PMF (PointState T)}
    (hP : IsAbsorbingTransition P) (f : PointState T → PMF A) :
    policyTransitionPMF P f .lose = PMF.pure .lose := by
  refine PMF.ext fun s' ↦ ?_
  rw [policyTransitionPMF_def, PMF.bind_apply]
  simp_rw [(isAbsorbingTransition_iff.mp hP).2, ENNReal.tsum_mul_right,
    (f .lose).tsum_coe, one_mul]

end PolicyPMF

section PolicyKernelAndLaw

variable {T A : Type*} [Fintype T]

/-- Policy-induced homogeneous Markov kernel on `PointState T` built via `Kernel.ofPMF`. -/
def policyMarkovKernel (P : PointState T → A → PMF (PointState T))
    (f : PointState T → PMF A) : Kernel (PointState T) (PointState T) :=
  Kernel.ofPMF (policyTransitionPMF P f)

/-- Definitional unfolding of `policyMarkovKernel`. -/
lemma policyMarkovKernel_def (P : PointState T → A → PMF (PointState T))
    (f : PointState T → PMF A) :
    policyMarkovKernel P f = Kernel.ofPMF (policyTransitionPMF P f) := (rfl)

/-- `policyMarkovKernel` is a Markov kernel. -/
instance instIsMarkovKernelPolicyMarkovKernel (P : PointState T → A → PMF (PointState T))
    (f : PointState T → PMF A) : IsMarkovKernel (policyMarkovKernel P f) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

/-- Singleton mass of `policyMarkovKernel` equals `policyTransitionPMF`. -/
@[simp, grind =]
lemma policyMarkovKernel_apply_singleton (P : PointState T → A → PMF (PointState T))
    (f : PointState T → PMF A) (s s' : PointState T) :
    policyMarkovKernel P f s {s'} = policyTransitionPMF P f s s' :=
  Kernel.ofPMF_apply_singleton _ s s'

/-- Under `IsAbsorbingTransition`, `policyMarkovKernel` at `win` is `Measure.dirac .win`. -/
theorem policyMarkovKernel_win {P : PointState T → A → PMF (PointState T)}
    (hP : IsAbsorbingTransition P) (f : PointState T → PMF A) :
    policyMarkovKernel P f .win = Measure.dirac .win := by
  rw [policyMarkovKernel_def, Kernel.ofPMF_apply, policyTransitionPMF_win hP f,
    PMF.toMeasure_pure]

/-- Under `IsAbsorbingTransition`, `win` stays at `win` with mass `1` at every power $n$. -/
theorem policyMarkovKernel_pow_win {P : PointState T → A → PMF (PointState T)}
    (hP : IsAbsorbingTransition P) (f : PointState T → PMF A) (n : ℕ) :
    (policyMarkovKernel P f ^ n) .win {.win} = 1 := by
  induction n with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _)]; simp
  | succ n ih =>
    rw [Nat.add_comm n 1, Kernel.pow_add_apply_singleton, pow_one, tsum_eq_single .win]
    · rw [policyMarkovKernel_apply_singleton, policyTransitionPMF_win hP f, PMF.pure_apply_self,
        one_mul, ih]
    · intro c hc; classical
      rw [policyMarkovKernel_apply_singleton, policyTransitionPMF_win hP f, PMF.pure_apply]
      simp [hc]

/-- Under `IsAbsorbingTransition`, `lose` reaches `win` with mass `0` at every power $n$. -/
theorem policyMarkovKernel_pow_lose_win {P : PointState T → A → PMF (PointState T)}
    (hP : IsAbsorbingTransition P) (f : PointState T → PMF A) (n : ℕ) :
    (policyMarkovKernel P f ^ n) .lose {.win} = 0 := by
  induction n with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _)]; simp
  | succ n ih =>
    rw [Nat.add_comm n 1, Kernel.pow_add_apply_singleton, pow_one, tsum_eq_single .lose]
    · rw [policyMarkovKernel_apply_singleton, policyTransitionPMF_lose hP f, PMF.pure_apply_self,
        one_mul, ih]
    · intro c hc; classical
      rw [policyMarkovKernel_apply_singleton, policyTransitionPMF_lose hP f, PMF.pure_apply]
      simp [hc]

/-- Exact finite-horizon identity: for every $n \in \mathbb{N}$ and every state $s \neq W$, the
$n$-th Bellman iterate from `0` equals the $n$-step kernel probability of sitting in `win`. -/
theorem iterate_mrpBellmanOp_zero_eq_pow_win [Fintype A]
    {P : PointState T → A → PMF (PointState T)} (hP : IsAbsorbingTransition P)
    (f : PointState T → PMF A) (n : ℕ) {s : PointState T} (hs : s ≠ .win) :
    ((mrpBellmanOp P f)^[n] 0) s = ((policyMarkovKernel P f ^ n) s {.win}).toReal := by
  induction n generalizing s with
  | zero =>
    rw [Function.iterate_zero, id_eq, Pi.zero_apply, pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _)]; simp [hs]
  | succ n ih =>
    have hZn := isZeroAtAbsorbing_iterate_mrpBellmanOp hP f isZeroAtAbsorbing_zero n
    have hZn1 := isZeroAtAbsorbing_iterate_mrpBellmanOp hP f isZeroAtAbsorbing_zero (n + 1)
    cases s with
    | win => exact absurd rfl hs
    | lose =>
      rw [hZn1.lose_eq, policyMarkovKernel_pow_lose_win hP f (n + 1), ENNReal.toReal_zero]
    | transient t =>
      rw [Function.iterate_succ_apply', mrpBellmanOp_apply]
      have hlhs :
          ∑ a : A, (f (.transient t) a).toReal *
              actionBellmanVal P ((mrpBellmanOp P f)^[n] 0) (.transient t) a =
            (policyTransitionPMF P f (.transient t) .win).toReal +
              ∑ t' : T, (policyTransitionPMF P f (.transient t) (.transient t')).toReal *
                ((policyMarkovKernel P f ^ n) (.transient t') {.win}).toReal := by
        simp_rw [actionBellmanVal_transient P hZn t, mul_add, Finset.sum_add_distrib,
          ← policyTransitionPMF_toReal P f (.transient t) .win, Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t' _ ↦ ?_
        rw [ih (by simp), policyTransitionPMF_toReal, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hlhs, Nat.add_comm n 1, Kernel.pow_add_apply_singleton, pow_one, tsum_fintype,
        sum_pointState]
      simp only [policyMarkovKernel_apply_singleton, policyMarkovKernel_pow_win hP f n, mul_one,
        policyMarkovKernel_pow_lose_win hP f n, mul_zero, add_zero]
      have hsum_ne_top :
          (∑ t' : T, policyTransitionPMF P f (.transient t) (.transient t') *
            (policyMarkovKernel P f ^ n) (.transient t') {.win}) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun t' _ ↦ ENNReal.mul_ne_top
          ((policyTransitionPMF P f (.transient t)).apply_ne_top _) (measure_ne_top _ _)
      rw [ENNReal.toReal_add hsum_ne_top
          ((policyTransitionPMF P f (.transient t)).apply_ne_top _),
        ENNReal.toReal_sum fun t' _ ↦ ENNReal.mul_ne_top
          ((policyTransitionPMF P f (.transient t)).apply_ne_top _) (measure_ne_top _ _),
        add_comm]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul.symm

/-- Canonical path law on `ℕ → PointState T` of the homogeneous Markov chain started at state $s$
under intention distribution $f$, built via `TauCeti.Probability.markovChainLaw`. -/
def policyPathLaw (P : PointState T → A → PMF (PointState T))
    (f : PointState T → PMF A) (s : PointState T) : Measure (ℕ → PointState T) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac s) (policyMarkovKernel P f)

/-- Definitional unfolding of `policyPathLaw`. -/
lemma policyPathLaw_def (P : PointState T → A → PMF (PointState T))
    (f : PointState T → PMF A) (s : PointState T) :
    policyPathLaw P f s =
      TauCeti.Probability.markovChainLaw (Measure.dirac s) (policyMarkovKernel P f) := (rfl)

/-- `policyPathLaw P f s` is a probability measure on sample paths `ℕ → PointState T`. -/
instance instIsProbabilityMeasurePolicyPathLaw (P : PointState T → A → PMF (PointState T))
    (f : PointState T → PMF A) (s : PointState T) :
    IsProbabilityMeasure (policyPathLaw P f s) :=
  inferInstanceAs
    (IsProbabilityMeasure (TauCeti.Probability.markovChainLaw (Measure.dirac s) _))

/-- Time-$n$ marginal of `policyPathLaw` agrees with `policyMarkovKernel P f ^ n`. -/
theorem policyPathLaw_eval_eq_pow (P : PointState T → A → PMF (PointState T))
    (f : PointState T → PMF A) (s s' : PointState T) (n : ℕ) :
    policyPathLaw P f s {ω | ω n = s'} = (policyMarkovKernel P f ^ n) s {s'} := by
  rw [policyPathLaw_def, Measure.markovChainLaw_setOf_apply_eq_comp,
    Measure.dirac_bind (Kernel.measurable _)]

private lemma policyPathLaw_win_escape_null {P : PointState T → A → PMF (PointState T)}
    (hP : IsAbsorbingTransition P) (f : PointState T → PMF A) (s : PointState T) (k : ℕ) :
    policyPathLaw P f s {ω | ω k = .win ∧ ω (k + 1) ≠ .win} = 0 := by
  have hg : Measurable fun ω : ℕ → PointState T ↦ (ω k, ω (k + 1)) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
  have hpre : {ω : ℕ → PointState T | ω k = .win ∧ ω (k + 1) ≠ .win} =
      (fun ω : ℕ → PointState T ↦ (ω k, ω (k + 1))) ⁻¹'
        (({.win} : Set (PointState T)) ×ˢ ({.win} : Set (PointState T))ᶜ) := by ext ω; simp
  rw [hpre, ← Measure.map_apply hg
      ((measurableSet_singleton _).prod (measurableSet_singleton _).compl),
    policyPathLaw_def, TauCeti.Probability.markovChainLaw_map_pair_succ,
    Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _).compl]
  simp [policyMarkovKernel_win hP f]

private lemma exists_escape_step_of_hit_win {S : Type*} {ω : ℕ → PointState S}
    {N : ℕ} (hhit : ∃ j ≤ N, ω j = .win) (hN : ω N ≠ .win) :
    ∃ k < N, ω k = .win ∧ ω (k + 1) ≠ .win := by
  induction N with
  | zero =>
    obtain ⟨j, hj, hjw⟩ := hhit
    exact absurd (Nat.le_zero.mp hj ▸ hjw) hN
  | succ n ih =>
    obtain ⟨j, hj, hjw⟩ := hhit
    rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
    · exact absurd hjw hN
    · by_cases hn : ω n = .win
      · exact ⟨n, Nat.lt_succ_self n, hn, hN⟩
      · obtain ⟨k, hk, hkw⟩ := ih ⟨j, Nat.lt_succ_iff.mp hjlt, hjw⟩ hn
        exact ⟨k, Nat.lt_succ_of_lt hk, hkw⟩

/-- Under `IsAbsorbingTransition`, the $N$-step `win` marginal of `policyPathLaw` converges to the
path-space probability of `eventuallyWinEvent`. -/
theorem tendsto_pow_win_eventuallyWinEvent {P : PointState T → A → PMF (PointState T)}
    (hP : IsAbsorbingTransition P) (f : PointState T → PMF A) (s : PointState T) :
    Tendsto (fun N ↦ (policyMarkovKernel P f ^ N) s {.win}) atTop
      (nhds (policyPathLaw P f s eventuallyWinEvent)) := by
  let F : ℕ → Set (ℕ → PointState T) := fun N ↦
    ⋃ j ∈ Finset.range (N + 1), {ω : ℕ → PointState T | ω j = .win}
  have hF_mono : Monotone F := fun m n hmn ω hω ↦ by
    simp only [F, Set.mem_iUnion, Finset.mem_range] at hω ⊢
    obtain ⟨j, hj, hjw⟩ := hω
    exact ⟨j, by omega, hjw⟩
  have hF_union : (⋃ N : ℕ, F N) = eventuallyWinEvent := by
    ext ω
    simp only [F, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, mem_eventuallyWinEvent_iff]
    exact ⟨fun ⟨_, j, _, hj⟩ ↦ ⟨j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨j, j, Nat.lt_succ_self j, hj⟩⟩
  have hF_eq : ∀ N : ℕ, policyPathLaw P f s (F N) = (policyMarkovKernel P f ^ N) s {.win} := by
    intro N
    rw [← policyPathLaw_eval_eq_pow P f s .win N]
    refine le_antisymm ?_ (measure_mono fun ω hω ↦
      Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self N)) hω)
    have hsub : F N ⊆ {ω | ω N = .win} ∪
        ⋃ k ∈ Finset.range N, {ω | ω k = .win ∧ ω (k + 1) ≠ .win} := by
      intro ω hω
      by_cases hN : ω N = .win
      · exact Or.inl hN
      · simp only [F, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq] at hω
        obtain ⟨j, hj, hjw⟩ := hω
        obtain ⟨k, hk, hkw⟩ := exists_escape_step_of_hit_win ⟨j, by omega, hjw⟩ hN
        exact Or.inr (Set.mem_biUnion (Finset.mem_range.mpr hk) hkw)
    have hnull : policyPathLaw P f s
        (⋃ k ∈ Finset.range N, {ω | ω k = .win ∧ ω (k + 1) ≠ .win}) = 0 :=
      (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun k _ ↦
        policyPathLaw_win_escape_null hP f s k
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero]))
  have htend : Tendsto (fun N ↦ policyPathLaw P f s (F N)) atTop
      (nhds (policyPathLaw P f s (⋃ N : ℕ, F N))) :=
    MeasureTheory.tendsto_measure_iUnion_atTop hF_mono
  rw [hF_union] at htend
  simpa only [hF_eq] using htend

/-- Absorption probability identity on all non-`win` states: for every state $s \neq W$, the
undiscounted MRP value `mrpValue` equals the canonical Markov-chain probability of eventually
reaching `win` starting from $s$. -/
theorem mrpValue_eq_eventuallyWin_prob [Fintype A] (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s)
    (f : PointState T → PMF A) (hf : IsPermissibleIntentionDist A_s f)
    {s : PointState T} (hs : s ≠ .win) :
    mrpValue P A_s hMDP f hf s = (policyPathLaw P f s eventuallyWinEvent).toReal := by
  have htend_lhs : Tendsto (fun n ↦ ((mrpBellmanOp P f)^[n] 0) s) atTop
      (nhds (mrpValue P A_s hMDP f hf s)) :=
    (continuous_apply s).tendsto _ |>.comp
      (tendsto_iterate_mrpBellmanOp_mrpValue P A_s hMDP f hf isZeroAtAbsorbing_zero)
  have htend_rhs : Tendsto (fun n ↦ ((policyMarkovKernel P f ^ n) s {.win}).toReal) atTop
      (nhds (policyPathLaw P f s eventuallyWinEvent).toReal) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_pow_win_eventuallyWinEvent hMDP.isAbsorbingTransition f s)
  have heq : (fun n ↦ ((mrpBellmanOp P f)^[n] 0) s) =
      fun n ↦ ((policyMarkovKernel P f ^ n) s {.win}).toReal :=
    funext fun n ↦ iterate_mrpBellmanOp_zero_eq_pow_win hMDP.isAbsorbingTransition f n hs
  exact tendsto_nhds_unique (heq ▸ htend_lhs) htend_rhs

/-- Global point-winning transition probability identity across **all** point states
$s \in \mathrm{PointState}\,T$ (including $s = W$): `mrpValue` equals the canonical Markov-chain
probability of making a reward-`+1` transition into `win`. -/
theorem mrpValue_eq_winTransition_prob [Fintype A] (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s)
    (f : PointState T → PMF A) (hf : IsPermissibleIntentionDist A_s f) (s : PointState T) :
    mrpValue P A_s hMDP f hf s = (policyPathLaw P f s winTransitionEvent).toReal := by
  have hae0 : policyPathLaw P f s {ω | ω 0 ≠ s} = 0 :=
    ae_iff.mp (TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
      (policyMarkovKernel P f) s)
  by_cases hs : s = .win
  · subst hs
    rw [mrpValue_win]
    have hsub : (winTransitionEvent : Set (ℕ → PointState T)) ⊆
        {ω | ω 0 ≠ .win} ∪ ⋃ k : ℕ, {ω | ω k = .win ∧ ω (k + 1) ≠ .win} := by
      intro ω hω
      obtain ⟨n, hn_ne, _⟩ := mem_winTransitionEvent_iff.mp hω
      by_cases h0 : ω 0 = .win
      · obtain ⟨k, _, hkw⟩ := exists_escape_step_of_hit_win ⟨0, Nat.zero_le n, h0⟩ hn_ne
        exact Or.inr (Set.mem_iUnion.mpr ⟨k, hkw⟩)
      · exact Or.inl h0
    have hnull_union : policyPathLaw P f .win
        (⋃ k : ℕ, {ω | ω k = .win ∧ ω (k + 1) ≠ .win}) = 0 :=
      measure_iUnion_null fun k ↦
        policyPathLaw_win_escape_null hMDP.isAbsorbingTransition f .win k
    have hzero : policyPathLaw P f .win winTransitionEvent = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq
        (by rw [hae0, hnull_union, add_zero])))
    rw [hzero, ENNReal.toReal_zero]
  · rw [mrpValue_eq_eventuallyWin_prob P A_s hMDP f hf hs]
    congr 1
    refine le_antisymm ?_ (measure_mono fun ω hω ↦ ?_)
    · have hsub : (eventuallyWinEvent : Set (ℕ → PointState T)) ⊆
          winTransitionEvent ∪ {ω | ω 0 ≠ s} := by
        classical
        intro ω hω
        by_cases h0 : ω 0 = s
        · have hex : ∃ n : ℕ, ω n = .win := mem_eventuallyWinEvent_iff.mp hω
          have hm : ω (Nat.find hex) = .win := Nat.find_spec hex
          rcases hm_eq : Nat.find hex with _ | k
          · rw [hm_eq] at hm
            exact absurd (h0.symm.trans hm) hs
          · rw [hm_eq] at hm
            exact Or.inl ⟨k, Nat.find_min hex (hm_eq ▸ Nat.lt_succ_self k), hm⟩
        · exact Or.inr h0
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hae0, add_zero]))
    · obtain ⟨n, _, hn1⟩ := mem_winTransitionEvent_iff.mp hω
      exact ⟨n + 1, hn1⟩

/-- Under `optimalDetPolicy`, `mdpOptimalValue` at every state $s \neq W$ equals the canonical
Markov-chain probability of eventually reaching `win`. -/
theorem mdpOptimalValue_eq_eventuallyWin_prob [Finite A]
    (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s)
    {s : PointState T} (hs : s ≠ .win) :
    mdpOptimalValue P A_s hMDP s =
      (policyPathLaw P (fun u ↦ PMF.pure (optimalDetPolicy P A_s hMDP u)) s
        eventuallyWinEvent).toReal := by
  cases nonempty_fintype A
  rw [← detPolicyValue_optimalDetPolicy P A_s hMDP, detPolicyValue_def]
  exact mrpValue_eq_eventuallyWin_prob P A_s hMDP _ _ hs

/-- Under `optimalDetPolicy`, `mdpOptimalValue` at **every** state $s$ equals the canonical
Markov-chain probability of making a reward-`+1` winning transition. -/
theorem mdpOptimalValue_eq_winTransition_prob [Finite A]
    (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) (s : PointState T) :
    mdpOptimalValue P A_s hMDP s =
      (policyPathLaw P (fun u ↦ PMF.pure (optimalDetPolicy P A_s hMDP u)) s
        winTransitionEvent).toReal := by
  cases nonempty_fintype A
  rw [← detPolicyValue_optimalDetPolicy P A_s hMDP, detPolicyValue_def]
  exact mrpValue_eq_winTransition_prob P A_s hMDP _ _ s

/-- Boundary discrepancy at $s = W$: `mrpValue` vanishes at `win` by the absorbing boundary
convention, whereas the state-absorption probability `eventuallyWinEvent` starting from `win`
equals `1`. -/
theorem mrpValue_win_ne_eventuallyWin_prob [Fintype A]
    (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s)
    (f : PointState T → PMF A) (hf : IsPermissibleIntentionDist A_s f) :
    mrpValue P A_s hMDP f hf .win = 0 ∧
      (policyPathLaw P f .win eventuallyWinEvent).toReal = 1 ∧
      mrpValue P A_s hMDP f hf .win ≠ (policyPathLaw P f .win eventuallyWinEvent).toReal := by
  have hval0 : mrpValue P A_s hMDP f hf .win = 0 := mrpValue_win P A_s hMDP f hf
  have hprob1 : policyPathLaw P f .win eventuallyWinEvent = 1 := by
    refine le_antisymm prob_le_one ?_
    calc
      (1 : ℝ≥0∞) = (policyMarkovKernel P f ^ 0) .win {.win} :=
        (policyMarkovKernel_pow_win hMDP.isAbsorbingTransition f 0).symm
      _ = policyPathLaw P f .win {ω | ω 0 = .win} :=
        (policyPathLaw_eval_eq_pow P f .win .win 0).symm
      _ ≤ policyPathLaw P f .win eventuallyWinEvent := measure_mono fun ω hω ↦ ⟨0, hω⟩
  have hreal1 : (policyPathLaw P f .win eventuallyWinEvent).toReal = 1 := by
    rw [hprob1, ENNReal.toReal_one]
  exact ⟨hval0, hreal1, by rw [hval0, hreal1]; exact zero_ne_one⟩

end PolicyKernelAndLaw

/-! ### Non-Stationary Markov Policies, Canonical Path Laws, and One-Step Bellman Recursion -/

section NonstatPolicies

/-- A non-stationary randomized Markov policy
$\sigma : \mathbb{N} \to \mathrm{PointState}\,T \to \mathrm{PMF}\,A$ is permissible with respect
to $A_s$ if every stage decision rule $\sigma_k$ is a permissible intention distribution. -/
def IsPermissibleNonstatPolicy {T A : Type*} (A_s : PointState T → Finset A)
    (σ : ℕ → PointState T → PMF A) : Prop :=
  ∀ k, IsPermissibleIntentionDist A_s (σ k)

/-- Definitional unfolding of `IsPermissibleNonstatPolicy`. -/
lemma isPermissibleNonstatPolicy_def {T A : Type*} (A_s : PointState T → Finset A)
    (σ : ℕ → PointState T → PMF A) :
    IsPermissibleNonstatPolicy A_s σ = ∀ k, IsPermissibleIntentionDist A_s (σ k) := (rfl)

/-- Stagewise characterization of `IsPermissibleNonstatPolicy`. -/
@[simp, grind =]
lemma isPermissibleNonstatPolicy_iff {T A : Type*} {A_s : PointState T → Finset A}
    {σ : ℕ → PointState T → PMF A} :
    IsPermissibleNonstatPolicy A_s σ ↔ ∀ k, IsPermissibleIntentionDist A_s (σ k) := Iff.rfl

/-- Prepending a first-stage randomized decision rule $g_0$ to a continuation non-stationary
policy $\sigma$. -/
def consPolicy {T A : Type*} (g₀ : PointState T → PMF A)
    (σ : ℕ → PointState T → PMF A) : ℕ → PointState T → PMF A
  | 0 => g₀
  | k + 1 => σ k

/-- Definitional unfolding of `consPolicy`. -/
lemma consPolicy_def {T A : Type*} (g₀ : PointState T → PMF A) (σ : ℕ → PointState T → PMF A) :
    consPolicy g₀ σ = fun | 0 => g₀ | k + 1 => σ k := (rfl)

/-- Stage-`0` evaluation of `consPolicy`. -/
@[simp, grind =]
lemma consPolicy_zero {T A : Type*} (g₀ : PointState T → PMF A) (σ : ℕ → PointState T → PMF A) :
    consPolicy g₀ σ 0 = g₀ := (rfl)

/-- Stage-`(k + 1)` evaluation of `consPolicy`. -/
@[simp, grind =]
lemma consPolicy_succ {T A : Type*} (g₀ : PointState T → PMF A) (σ : ℕ → PointState T → PMF A)
    (k : ℕ) : consPolicy g₀ σ (k + 1) = σ k := (rfl)

/-- `consPolicy g₀ σ` is permissible if and only if both $g_0$ and $\sigma$ are permissible. -/
theorem isPermissibleNonstatPolicy_consPolicy {T A : Type*} {A_s : PointState T → Finset A}
    {g₀ : PointState T → PMF A} {σ : ℕ → PointState T → PMF A} :
    IsPermissibleNonstatPolicy A_s (consPolicy g₀ σ) ↔
      IsPermissibleIntentionDist A_s g₀ ∧ IsPermissibleNonstatPolicy A_s σ := by
  rw [isPermissibleNonstatPolicy_iff, isPermissibleNonstatPolicy_iff]
  exact ⟨fun h ↦ ⟨h 0, fun k ↦ h (k + 1)⟩, fun ⟨h0, hσ⟩ k ↦ by cases k; exacts [h0, hσ _]⟩

end NonstatPolicies

section NonstatPolicyLaw

/-- Countability of `PointState T` inherited from `Countable T` via `pointStateEquiv`. -/
instance instCountablePointState (T : Type*) [Countable T] : Countable (PointState T) :=
  (pointStateEquiv T).injective.countable

private def augStepPMF {T A : Type*} (P : PointState T → A → PMF (PointState T))
    (σ : ℕ → PointState T → PMF A) (ku : ℕ × PointState T) : PMF (ℕ × PointState T) :=
  (policyTransitionPMF P (σ ku.1) ku.2).map (Prod.mk (ku.1 + 1))

private lemma augStepPMF_apply {T A : Type*} (P : PointState T → A → PMF (PointState T))
    (σ : ℕ → PointState T → PMF A) (k k' : ℕ) (u u' : PointState T) :
    augStepPMF P σ (k, u) (k', u') =
      by classical exact if k' = k + 1 then policyTransitionPMF P (σ k) u u' else 0 := by
  classical
  rw [augStepPMF, PMF.map_apply]
  split_ifs with hk
  · subst hk; rw [tsum_eq_single u'] <;> simp +contextual [eq_comm]
  · simp [hk]

private def augMarkovKernel {T A : Type*} [Countable T]
    (P : PointState T → A → PMF (PointState T))
    (σ : ℕ → PointState T → PMF A) : Kernel (ℕ × PointState T) (ℕ × PointState T) :=
  Kernel.ofPMF (augStepPMF P σ)

private instance instIsMarkovKernelAug {T A : Type*} [Countable T]
    (P : PointState T → A → PMF (PointState T)) (σ : ℕ → PointState T → PMF A) :
    IsMarkovKernel (augMarkovKernel P σ) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

/-- Canonical path law on `ℕ → PointState T` induced by a non-stationary randomized Markov policy
$\sigma : \mathbb{N} \to \mathrm{PointState}\,T \to \mathrm{PMF}\,A$ starting at state $s$,
constructed by projecting the time-augmented homogeneous Markov chain on `ℕ × PointState T`. -/
def nonstatPolicyPathLaw {T A : Type*} [Countable T]
    (P : PointState T → A → PMF (PointState T))
    (σ : ℕ → PointState T → PMF A) (s : PointState T) : Measure (ℕ → PointState T) :=
  (TauCeti.Probability.markovChainLaw (Measure.dirac ((0 : ℕ), s)) (augMarkovKernel P σ)).map
    (fun ω n ↦ (ω n).2)

/-- Definitional unfolding of `nonstatPolicyPathLaw`. -/
lemma nonstatPolicyPathLaw_def {T A : Type*} [Countable T]
    (P : PointState T → A → PMF (PointState T))
    (σ : ℕ → PointState T → PMF A) (s : PointState T) :
    nonstatPolicyPathLaw P σ s =
      (TauCeti.Probability.markovChainLaw (Measure.dirac ((0 : ℕ), s))
        (Kernel.ofPMF fun ku : ℕ × PointState T ↦
          (policyTransitionPMF P (σ ku.1) ku.2).map (Prod.mk (ku.1 + 1)))).map
        (fun ω n ↦ (ω n).2) := (rfl)

/-- `nonstatPolicyPathLaw P σ s` is a probability measure on sample paths `ℕ → PointState T`. -/
instance instIsProbabilityMeasureNonstatPolicyPathLaw {T A : Type*} [Countable T]
    (P : PointState T → A → PMF (PointState T))
    (σ : ℕ → PointState T → PMF A) (s : PointState T) :
    IsProbabilityMeasure (nonstatPolicyPathLaw P σ s) :=
  ⟨by
    have hm : Measurable (fun (ω : ℕ → ℕ × PointState T) (n : ℕ) ↦ (ω n).2) :=
      Measurable.of_eval fun n ↦ measurable_snd.comp (measurable_pi_apply n)
    rw [nonstatPolicyPathLaw, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩

private lemma measure_eq_of_singleton_eq {β : Type*} [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] {μ₁ μ₂ : Measure β} (h : ∀ b : β, μ₁ {b} = μ₂ {b}) :
    μ₁ = μ₂ := by
  ext S _
  have hdisj : Pairwise fun x y : ↥S ↦ Disjoint ({(x : β)} : Set β) {(y : β)} :=
    fun _ _ hxy ↦ Set.disjoint_singleton.mpr fun h ↦ hxy (Subtype.ext h)
  rw [show S = ⋃ x : ↥S, {(x : β)} by ext y; simp,
    measure_iUnion hdisj fun _ ↦ measurableSet_singleton _,
    measure_iUnion hdisj fun _ ↦ measurableSet_singleton _]
  exact tsum_congr fun x ↦ h x

private lemma measure_eq_of_subset_union_null {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E₁ E₂ N : Set Ω} (hN : μ N = 0) (h₁₂ : E₁ ⊆ E₂ ∪ N) (h₂₁ : E₂ ⊆ E₁ ∪ N) :
    μ E₁ = μ E₂ :=
  le_antisymm
    ((measure_mono h₁₂).trans ((measure_union_le _ _).trans_eq (by rw [hN, add_zero])))
    ((measure_mono h₂₁).trans ((measure_union_le _ _).trans_eq (by rw [hN, add_zero])))

private lemma sum_smul_measure_apply {ι Ω : Type*} [MeasurableSpace Ω] (I : Finset ι)
    (c : ι → ℝ≥0∞) (μ : ι → Measure Ω) (E : Set Ω) :
    (∑ i ∈ I, c i • μ i) E = ∑ i ∈ I, c i * μ i E := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a J ha ih => simp [Finset.sum_insert ha, smul_apply, smul_eq_mul, ih]

section CountablePathLaw

variable {T A : Type*} [Countable T]

/-- Finite-prefix cylinder product formula: under `nonstatPolicyPathLaw P σ s`, the probability of
any finite state trajectory $w : \mathrm{Fin}\,(m + 1) \to \mathrm{PointState}\,T$ equals the
indicator of $w_0 = s$ times the stagewise product of one-step policy transition probabilities. -/
theorem nonstatPolicyPathLaw_map_prefix_apply_singleton [DecidableEq T]
    (P : PointState T → A → PMF (PointState T)) (σ : ℕ → PointState T → PMF A)
    (s : PointState T) (m : ℕ) (w : Fin (m + 1) → PointState T) :
    ((nonstatPolicyPathLaw P σ s).map fun ω (i : Fin (m + 1)) ↦ ω i.1) {w} =
      (if w 0 = s then 1 else 0) *
        ∏ i : Fin m, policyTransitionPMF P (σ i.1) (w i.castSucc) (w i.succ) := by
  have hm_snd : Measurable fun (ω : ℕ → ℕ × PointState T) (n : ℕ) ↦ (ω n).2 :=
    Measurable.of_eval fun n ↦ measurable_snd.comp (measurable_pi_apply n)
  have hm_pre : Measurable fun (ω : ℕ → PointState T) (i : Fin (m + 1)) ↦ ω i.1 :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hm_pre_aug : Measurable fun (ω : ℕ → ℕ × PointState T) (i : Fin (m + 1)) ↦ ω i.1 :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  let proj₂ : (Fin (m + 1) → ℕ × PointState T) → (Fin (m + 1) → PointState T) :=
    fun w' i ↦ (w' i).2
  have hm_proj₂ : Measurable proj₂ :=
    Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  set νPre := (TauCeti.Probability.markovChainLaw (Measure.dirac ((0 : ℕ), s))
    (augMarkovKernel P σ)).map fun ω (i : Fin (m + 1)) ↦ ω i.1 with hνPre
  have hcomp : ((nonstatPolicyPathLaw P σ s).map fun ω (i : Fin (m + 1)) ↦ ω i.1) =
      νPre.map proj₂ := by
    rw [nonstatPolicyPathLaw, hνPre, Measure.map_map hm_pre hm_snd,
      Measure.map_map hm_proj₂ hm_pre_aug]; rfl
  rw [hcomp, Measure.map_apply hm_proj₂ (measurableSet_singleton w)]
  let wStar : Fin (m + 1) → ℕ × PointState T := fun i ↦ (i.1, w i)
  have hother_zero : ∀ w' ∈ proj₂ ⁻¹' {w}, w' ≠ wStar → νPre {w'} = 0 := by
    intro w' hw'_mem hw'_ne; by_contra hne_zero
    rw [hνPre, TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton] at hne_zero
    obtain ⟨h0_ne, hstep_ne⟩ := mul_ne_zero_iff.mp hne_zero
    have hw'0 : w' 0 = (0, s) := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton _)] at h0_ne
      by_contra hne0; simp [hne0] at h0_ne
    have hstep_time : ∀ i : Fin m, (w' i.succ).1 = (w' i.castSucc).1 + 1 := fun i ↦ by
      have hi := (Finset.prod_ne_zero_iff.mp hstep_ne) i (Finset.mem_univ i)
      rw [augMarkovKernel, Kernel.ofPMF_apply_singleton,
        show w' i.castSucc = ((w' i.castSucc).1, (w' i.castSucc).2) from rfl,
        show w' i.succ = ((w' i.succ).1, (w' i.succ).2) from rfl, augStepPMF_apply] at hi
      by_contra htk; simp [htk] at hi
    have htime : ∀ (k : ℕ) (hk : k < m + 1), (w' ⟨k, hk⟩).1 = k := by
      intro k; induction k with
      | zero => intro _; exact congrArg Prod.fst hw'0
      | succ j ih =>
        exact fun hk ↦ (hstep_time ⟨j, Nat.lt_of_succ_lt_succ hk⟩).trans
          (congrArg (· + 1) (ih (Nat.lt_of_succ_lt hk)))
    exact hw'_ne (funext fun i ↦ Prod.ext (htime i.1 i.2) (congr_fun hw'_mem i))
  let E : Set (Fin (m + 1) → ℕ × PointState T) := (proj₂ ⁻¹' {w}) \ {wStar}
  have hE_null : νPre E = 0 := by
    rw [show E = ⋃ x : ↥E, {(x : Fin (m + 1) → ℕ × PointState T)} by ext y; simp]
    exact measure_iUnion_null fun ⟨x, hx_mem, hx_ne⟩ ↦ hother_zero x hx_mem hx_ne
  have hpre_eq : νPre (proj₂ ⁻¹' {w}) = νPre {wStar} :=
    measure_eq_of_subset_union_null hE_null
      (fun x hx ↦ if hxw : x = wStar then Or.inl hxw else Or.inr ⟨hx, hxw⟩)
      (fun _ hx ↦ Or.inl (hx.symm ▸ rfl))
  rw [hpre_eq, hνPre, TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  congr 1
  · by_cases hw0 : w 0 = s <;> simp [wStar, hw0]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [augMarkovKernel, Kernel.ofPMF_apply_singleton]; simp [wStar, augStepPMF_apply]

private lemma nonstatPolicyPathLaw_cylinder
    (P : PointState T → A → PMF (PointState T)) (σ : ℕ → PointState T → PMF A)
    (s : PointState T) (m : ℕ) (w : Fin (m + 1) → PointState T) :
    nonstatPolicyPathLaw P σ s {ω | ∀ i : Fin (m + 1), ω i.1 = w i} =
      (by classical exact if w 0 = s then 1 else 0) *
        ∏ i : Fin m, policyTransitionPMF P (σ i.1) (w i.castSucc) (w i.succ) := by
  classical
  have hpre : {ω : ℕ → PointState T | ∀ i : Fin (m + 1), ω i.1 = w i} =
      TauCeti.Probability.prefixProj (PointState T) (m + 1) ⁻¹' {w} := by
    ext ω; simp [funext_iff, TauCeti.Probability.prefixProj_apply]
  rw [hpre, ← Measure.map_apply (TauCeti.Probability.measurable_prefixProj (m + 1))
    (measurableSet_singleton w)]
  exact nonstatPolicyPathLaw_map_prefix_apply_singleton P σ s m w

private lemma nonstatPolicyPathLaw_eval_zero_eq_one
    (P : PointState T → A → PMF (PointState T)) (σ : ℕ → PointState T → PMF A)
    (s : PointState T) : nonstatPolicyPathLaw P σ s {ω | ω 0 = s} = 1 := by
  classical
  rw [show {ω : ℕ → PointState T | ω 0 = s} = {ω | ∀ i : Fin 1, ω i.1 = s} by ext ω; simp,
    nonstatPolicyPathLaw_cylinder P σ s 0 (fun _ ↦ s)]; simp

private lemma nonstatPolicyPathLaw_zero_ne_null
    (P : PointState T → A → PMF (PointState T)) (σ : ℕ → PointState T → PMF A)
    (s : PointState T) : nonstatPolicyPathLaw P σ s {ω | ω 0 ≠ s} = 0 := by
  have heq : {ω : ℕ → PointState T | ω 0 ≠ s} =
      ((fun ω : ℕ → PointState T ↦ ω 0) ⁻¹' {s})ᶜ := by ext ω; simp
  rw [heq, prob_compl_eq_zero_iff ((measurable_pi_apply 0) (measurableSet_singleton s))]
  exact nonstatPolicyPathLaw_eval_zero_eq_one P σ s

private lemma path_measure_eq_of_cylinder_eq
    {μ₁ μ₂ : Measure (ℕ → PointState T)} [IsFiniteMeasure μ₁] (huniv : μ₁ Set.univ = μ₂ Set.univ)
    (hcyl : ∀ (m : ℕ) (w : Fin (m + 1) → PointState T),
      μ₁ {ω | ∀ i : Fin (m + 1), ω i.1 = w i} = μ₂ {ω | ∀ i : Fin (m + 1), ω i.1 = w i}) :
    μ₁ = μ₂ := by
  refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun n ↦
    measure_eq_of_singleton_eq fun w ↦ ?_
  cases n with
  | zero =>
    have hm0 := TauCeti.Probability.measurable_prefixProj (α := PointState T) 0
    rw [show ({w} : Set (Fin 0 → PointState T)) = Set.univ by ext v; simp [Subsingleton.elim v w],
      Measure.map_apply hm0 MeasurableSet.univ, Measure.map_apply hm0 MeasurableSet.univ]
    simpa using huniv
  | succ m =>
    have hm1 := TauCeti.Probability.measurable_prefixProj (α := PointState T) (m + 1)
    rw [Measure.map_apply hm1 (measurableSet_singleton w),
      Measure.map_apply hm1 (measurableSet_singleton w),
      show TauCeti.Probability.prefixProj (PointState T) (m + 1) ⁻¹' {w} =
        {ω | ∀ i : Fin (m + 1), ω i.1 = w i} by
        ext ω; simp [funext_iff, TauCeti.Probability.prefixProj_apply]]
    exact hcyl m w

private lemma nonstatPolicyPathLaw_eventually_ne_absorbing_null
    {P : PointState T → A → PMF (PointState T)} {σ : ℕ → PointState T → PMF A} {u : PointState T}
    (hu : ∀ k, policyTransitionPMF P (σ k) u = PMF.pure u) :
    nonstatPolicyPathLaw P σ u {ω | ∃ n, ω n ≠ u} = 0 := by
  classical
  have hesc : ∀ k : ℕ, nonstatPolicyPathLaw P σ u {ω | ω k = u ∧ ω (k + 1) ≠ u} = 0 := fun k ↦ by
    let SFin : Set (Fin (k + 2) → PointState T) :=
      {w | w ⟨k, by omega⟩ = u ∧ w ⟨k + 1, by omega⟩ ≠ u}
    rw [show {ω : ℕ → PointState T | ω k = u ∧ ω (k + 1) ≠ u} =
        TauCeti.Probability.prefixProj (PointState T) (k + 2) ⁻¹' SFin by
        ext ω; simp [SFin, TauCeti.Probability.prefixProj_apply],
      ← Measure.map_apply (TauCeti.Probability.measurable_prefixProj (k + 2))
        MeasurableSet.of_discrete,
      show SFin = ⋃ x : ↥SFin, {(x : Fin (k + 2) → PointState T)} by ext w; simp]
    refine measure_iUnion_null fun ⟨w, hwk, hwk1⟩ ↦ ?_
    change ((nonstatPolicyPathLaw P σ u).map fun ω (i : Fin (k + 2)) ↦ ω i.1) {w} = 0
    rw [nonstatPolicyPathLaw_map_prefix_apply_singleton]
    have hp0 : (∏ i : Fin (k + 1), policyTransitionPMF P (σ i.1) (w i.castSucc) (w i.succ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨k, Nat.lt_succ_self k⟩) (by
        change policyTransitionPMF P (σ k) (w ⟨k, by omega⟩) (w ⟨k + 1, by omega⟩) = 0
        rw [hwk, hu k, PMF.pure_apply]; simp [hwk1])
    rw [hp0, mul_zero]
  have hhit : ∀ {ω : ℕ → PointState T} {N : ℕ}, ω 0 = u → ω N ≠ u →
      ∃ k < N, ω k = u ∧ ω (k + 1) ≠ u := by
    intro ω N h0; induction N with
    | zero => exact fun hN ↦ absurd h0 hN
    | succ n ih =>
      exact fun hN ↦ if hn : ω n = u then ⟨n, Nat.lt_succ_self n, hn, hN⟩ else
        let ⟨k, hk, hku⟩ := ih hn; ⟨k, Nat.lt_succ_of_lt hk, hku⟩
  have hsub : {ω : ℕ → PointState T | ∃ n, ω n ≠ u} ⊆
      {ω | ω 0 ≠ u} ∪ ⋃ k : ℕ, {ω | ω k = u ∧ ω (k + 1) ≠ u} := fun ω ⟨n, hn⟩ ↦
    if h0 : ω 0 = u then
      let ⟨k, _, hku⟩ := hhit h0 hn; Or.inr (Set.mem_iUnion.mpr ⟨k, hku⟩)
    else Or.inl h0
  exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq
    (by rw [nonstatPolicyPathLaw_zero_ne_null P σ u, measure_iUnion_null hesc, add_zero])))

/-- Under `IsAbsorbingTransition`, a non-stationary policy started at `win` makes a reward-`+1`
winning transition with probability `0`. -/
theorem nonstatPolicyPathLaw_win_winTransitionEvent
    {P : PointState T → A → PMF (PointState T)} (hP : IsAbsorbingTransition P)
    (σ : ℕ → PointState T → PMF A) :
    nonstatPolicyPathLaw P σ .win winTransitionEvent = 0 := by
  have hsub : (winTransitionEvent : Set (ℕ → PointState T)) ⊆ {ω | ∃ n, ω n ≠ .win} :=
    fun _ ⟨n, hne, _⟩ ↦ ⟨n, hne⟩
  exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq
    (nonstatPolicyPathLaw_eventually_ne_absorbing_null fun m ↦ policyTransitionPMF_win hP (σ m)))

/-- Under `IsAbsorbingTransition`, a non-stationary policy started at `lose` visits `win` with
probability `0`. -/
theorem nonstatPolicyPathLaw_lose_eventuallyWinEvent
    {P : PointState T → A → PMF (PointState T)} (hP : IsAbsorbingTransition P)
    (σ : ℕ → PointState T → PMF A) :
    nonstatPolicyPathLaw P σ .lose eventuallyWinEvent = 0 := by
  have hsub : (eventuallyWinEvent : Set (ℕ → PointState T)) ⊆ {ω | ∃ n, ω n ≠ .lose} :=
    fun _ ⟨n, hw⟩ ↦ ⟨n, by rw [hw]; simp⟩
  exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq
    (nonstatPolicyPathLaw_eventually_ne_absorbing_null fun m ↦ policyTransitionPMF_lose hP (σ m)))

/-- Under `IsAbsorbingTransition`, a non-stationary policy started at `lose` makes a reward-`+1`
winning transition with probability `0`. -/
theorem nonstatPolicyPathLaw_lose_winTransitionEvent
    {P : PointState T → A → PMF (PointState T)} (hP : IsAbsorbingTransition P)
    (σ : ℕ → PointState T → PMF A) :
    nonstatPolicyPathLaw P σ .lose winTransitionEvent = 0 := by
  have hsub : (winTransitionEvent : Set (ℕ → PointState T)) ⊆ eventuallyWinEvent :=
    fun _ ⟨n, _, hn1⟩ ↦ ⟨n + 1, hn1⟩
  exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq
    (nonstatPolicyPathLaw_lose_eventuallyWinEvent hP σ))

/-- Under `IsAbsorbingTransition`, the real `winTransitionEvent` probability vector of any
non-stationary policy $\sigma$ vanishes at both absorbing states `win` and `lose`. -/
theorem isZeroAtAbsorbing_nonstatPolicyPathLaw_winTransition
    {P : PointState T → A → PMF (PointState T)} (hP : IsAbsorbingTransition P)
    (σ : ℕ → PointState T → PMF A) :
    IsZeroAtAbsorbing (fun u ↦ (nonstatPolicyPathLaw P σ u winTransitionEvent).toReal) := by
  rw [isZeroAtAbsorbing_iff]
  exact ⟨by rw [nonstatPolicyPathLaw_win_winTransitionEvent hP σ, ENNReal.toReal_zero],
    by rw [nonstatPolicyPathLaw_lose_winTransitionEvent hP σ, ENNReal.toReal_zero]⟩

/-- Starting at `win`, `eventuallyWinEvent` has probability `1` under any non-stationary
policy. -/
theorem nonstatPolicyPathLaw_win_eventuallyWinEvent
    (P : PointState T → A → PMF (PointState T)) (σ : ℕ → PointState T → PMF A) :
    nonstatPolicyPathLaw P σ .win eventuallyWinEvent = 1 :=
  le_antisymm prob_le_one ((nonstatPolicyPathLaw_eval_zero_eq_one P σ .win) ▸
    measure_mono fun _ hω ↦ ⟨0, hω⟩)

/-- For every non-`win` initial state $s \neq W$, `eventuallyWinEvent` and `winTransitionEvent`
have identical probabilities under `nonstatPolicyPathLaw P σ s`. -/
theorem nonstatPolicyPathLaw_eventuallyWin_eq_winTransition
    (P : PointState T → A → PMF (PointState T))
    (σ : ℕ → PointState T → PMF A) {s : PointState T} (hs : s ≠ .win) :
    nonstatPolicyPathLaw P σ s eventuallyWinEvent =
      nonstatPolicyPathLaw P σ s winTransitionEvent := by
  classical
  refine measure_eq_of_subset_union_null (nonstatPolicyPathLaw_zero_ne_null P σ s) ?_
    fun _ ⟨n, _, hn1⟩ ↦ Or.inl ⟨n + 1, hn1⟩
  intro ω hω
  by_cases h0 : ω 0 = s
  · have hex : ∃ n : ℕ, ω n = .win := mem_eventuallyWinEvent_iff.mp hω
    have hm : ω (Nat.find hex) = .win := Nat.find_spec hex
    rcases hm_eq : Nat.find hex with _ | k
    · rw [hm_eq] at hm; exact absurd (h0.symm.trans hm) hs
    · rw [hm_eq] at hm; exact Or.inl ⟨k, Nat.find_min hex (hm_eq ▸ Nat.lt_succ_self k), hm⟩
  · exact Or.inr h0

end CountablePathLaw

section FintypePathLaw

variable {T A : Type*} [Fintype T]

/-- Stationary agreement: for a time-homogeneous policy $\sigma_k \equiv f$,
`nonstatPolicyPathLaw` coincides with `policyPathLaw`. -/
theorem nonstatPolicyPathLaw_const_eq_policyPathLaw
    (P : PointState T → A → PMF (PointState T)) (f : PointState T → PMF A) (s : PointState T) :
    nonstatPolicyPathLaw P (fun _ ↦ f) s = policyPathLaw P f s := by
  classical
  refine path_measure_eq_of_cylinder_eq (by simp) fun m w ↦ ?_
  have hm_pre : Measurable fun (ω : ℕ → PointState T) (i : Fin (m + 1)) ↦ ω i.1 :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  rw [nonstatPolicyPathLaw_cylinder,
    show {ω : ℕ → PointState T | ∀ i : Fin (m + 1), ω i.1 = w i} =
      (fun ω (i : Fin (m + 1)) ↦ ω i.1) ⁻¹' {w} by ext ω; simp [funext_iff],
    ← Measure.map_apply hm_pre (measurableSet_singleton w), policyPathLaw_def,
    TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  congr 1
  · by_cases hw0 : w 0 = s <;> simp [hw0]
  · exact Finset.prod_congr rfl fun i _ ↦ (policyMarkovKernel_apply_singleton P f _ _).symm

/-- One-step shift Markov decomposition: pushing `nonstatPolicyPathLaw P (consPolicy g₀ σ) s`
forward along the path shift $\omega \mapsto (n \mapsto \omega_{n + 1})$ yields the finite mixture
of continuation laws `nonstatPolicyPathLaw P σ s'` weighted by `policyTransitionPMF P g₀ s s'`. -/
theorem nonstatPolicyPathLaw_map_shift
    (P : PointState T → A → PMF (PointState T))
    (g₀ : PointState T → PMF A) (σ : ℕ → PointState T → PMF A) (s : PointState T) :
    (nonstatPolicyPathLaw P (consPolicy g₀ σ) s).map (fun ω n ↦ ω (n + 1)) =
      ∑ s' : PointState T, policyTransitionPMF P g₀ s s' • nonstatPolicyPathLaw P σ s' := by
  classical
  have hshift_meas : Measurable (fun (ω : ℕ → PointState T) (n : ℕ) ↦ ω (n + 1)) :=
    Measurable.of_eval fun n ↦ measurable_pi_apply (n + 1)
  refine path_measure_eq_of_cylinder_eq ?_ fun m w ↦ ?_
  · rw [Measure.map_apply hshift_meas MeasurableSet.univ, Set.preimage_univ, measure_univ,
      sum_smul_measure_apply]
    simp only [measure_univ, mul_one]
    exact (policyTransitionPMF P g₀ s).tsum_coe.symm.trans (tsum_fintype _)
  · have hmeas_cyl : MeasurableSet {ω : ℕ → PointState T | ∀ i : Fin (m + 1), ω i.1 = w i} :=
      (show {ω : ℕ → PointState T | ∀ i : Fin (m + 1), ω i.1 = w i} =
          ⋂ i : Fin (m + 1), (fun ω ↦ ω i.1) ⁻¹' {w i} by ext ω; simp) ▸
        MeasurableSet.iInter fun i ↦ (measurable_pi_apply i.1) (measurableSet_singleton _)
    rw [Measure.map_apply hshift_meas hmeas_cyl]
    let wCons : Fin (m + 2) → PointState T := Fin.cons s w
    have hlhs_eq :
        nonstatPolicyPathLaw P (consPolicy g₀ σ) s
            ((fun (ω : ℕ → PointState T) (n : ℕ) ↦ ω (n + 1)) ⁻¹'
              {ω | ∀ i : Fin (m + 1), ω i.1 = w i}) =
          nonstatPolicyPathLaw P (consPolicy g₀ σ) s
            {ω | ∀ j : Fin (m + 2), ω j.1 = wCons j} := by
      rw [show {ω : ℕ → PointState T | ∀ j : Fin (m + 2), ω j.1 = wCons j} =
          {ω | ω 0 = s ∧ ∀ i : Fin (m + 1), ω (i.1 + 1) = w i} by
        ext ω; simp [wCons, Fin.forall_fin_succ]]
      exact measure_eq_of_subset_union_null
        (nonstatPolicyPathLaw_zero_ne_null P (consPolicy g₀ σ) s)
        (fun ω hω ↦ if h0 : ω 0 = s then Or.inl ⟨h0, hω⟩ else Or.inr h0) fun _ hω ↦ Or.inl hω.2
    rw [hlhs_eq, nonstatPolicyPathLaw_cylinder]
    simp only [show wCons 0 = s from rfl, ↓reduceIte, one_mul, Fin.prod_univ_succ]
    have hhead : policyTransitionPMF P (consPolicy g₀ σ (0 : Fin (m + 1)).1)
        (wCons (0 : Fin (m + 1)).castSucc) (wCons (0 : Fin (m + 1)).succ) =
        policyTransitionPMF P g₀ s (w 0) := by simp [wCons]
    have htail : (∏ i : Fin m, policyTransitionPMF P (consPolicy g₀ σ i.succ.1)
        (wCons i.succ.castSucc) (wCons i.succ.succ)) =
        ∏ i : Fin m, policyTransitionPMF P (σ i.1) (w i.castSucc) (w i.succ) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [show i.succ.castSucc = i.castSucc.succ from Fin.ext rfl]; simp [wCons]
    rw [hhead, htail, sum_smul_measure_apply]
    simp_rw [nonstatPolicyPathLaw_cylinder]
    rw [Finset.sum_eq_single (w 0)] <;> simp +contextual [eq_comm]

/-- Exact one-step Bellman recursion for non-stationary Markov policies: under
`IsAbsorbingTransition`, the real `winTransitionEvent` probability under `consPolicy g₀ σ` equals
one application of `mrpBellmanOp P g₀` to the continuation `winTransitionEvent` probability vector
of $\sigma$ across all states $s \in \mathrm{PointState}\,T$. -/
theorem nonstatPolicyPathLaw_consPolicy_winTransition_toReal [Fintype A]
    {P : PointState T → A → PMF (PointState T)} (hP : IsAbsorbingTransition P)
    (g₀ : PointState T → PMF A) (σ : ℕ → PointState T → PMF A) (s : PointState T) :
    (nonstatPolicyPathLaw P (consPolicy g₀ σ) s winTransitionEvent).toReal =
      mrpBellmanOp P g₀
        (fun u ↦ (nonstatPolicyPathLaw P σ u winTransitionEvent).toReal) s := by
  let Vσ : PointState T → ℝ := fun u ↦ (nonstatPolicyPathLaw P σ u winTransitionEvent).toReal
  have hZ : IsZeroAtAbsorbing Vσ := isZeroAtAbsorbing_nonstatPolicyPathLaw_winTransition hP σ
  have hZg : IsZeroAtAbsorbing (mrpBellmanOp P g₀ Vσ) := isZeroAtAbsorbing_mrpBellmanOp hP g₀ hZ
  cases s with
  | win =>
    rw [nonstatPolicyPathLaw_win_winTransitionEvent hP (consPolicy g₀ σ), ENNReal.toReal_zero,
      hZg.win_eq]
  | lose =>
    rw [nonstatPolicyPathLaw_lose_winTransitionEvent hP (consPolicy g₀ σ), ENNReal.toReal_zero,
      hZg.lose_eq]
  | transient t =>
    classical
    let shiftPath : (ℕ → PointState T) → (ℕ → PointState T) := fun ω n ↦ ω (n + 1)
    have hshift_meas : Measurable shiftPath :=
      Measurable.of_eval fun n ↦ measurable_pi_apply (n + 1)
    let ETail : Set (ℕ → PointState T) := {η | η 0 = .win} ∪ winTransitionEvent
    have hETail_meas : MeasurableSet ETail :=
      ((measurable_pi_apply 0) (measurableSet_singleton .win)).union
        measurableSet_winTransitionEvent
    have hshift_eq :
        nonstatPolicyPathLaw P (consPolicy g₀ σ) (.transient t) winTransitionEvent =
          ((nonstatPolicyPathLaw P (consPolicy g₀ σ) (.transient t)).map shiftPath) ETail := by
      rw [Measure.map_apply hshift_meas hETail_meas]
      refine measure_eq_of_subset_union_null
        (nonstatPolicyPathLaw_zero_ne_null P (consPolicy g₀ σ) (.transient t)) ?_ ?_
      · rintro ω ⟨_ | m, hn_ne, hn_win⟩
        · exact Or.inl (Or.inl hn_win)
        · exact Or.inl (Or.inr ⟨m, hn_ne, hn_win⟩)
      · intro ω hω
        by_cases h0 : ω 0 = .transient t
        · exact hω.elim (fun h1 ↦ Or.inl ⟨0, show ω 0 ≠ .win by rw [h0]; simp, h1⟩)
            fun ⟨m, hm_ne, hm_win⟩ ↦ Or.inl ⟨m + 1, hm_ne, hm_win⟩
        · exact Or.inr h0
    have hETail_win : nonstatPolicyPathLaw P σ .win ETail = 1 :=
      le_antisymm prob_le_one ((nonstatPolicyPathLaw_eval_zero_eq_one P σ .win) ▸
        measure_mono fun _ hη ↦ Or.inl hη)
    have hETail_lose : nonstatPolicyPathLaw P σ .lose ETail = 0 := by
      have h0_win : nonstatPolicyPathLaw P σ .lose {η | η 0 = .win} = 0 :=
        nonpos_iff_eq_zero.mp ((measure_mono fun η hη ↦ by
          simp only [Set.mem_ofPred_eq] at hη ⊢; rw [hη]; simp).trans_eq
          (nonstatPolicyPathLaw_zero_ne_null P σ .lose))
      exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans_eq
        (by rw [h0_win, nonstatPolicyPathLaw_lose_winTransitionEvent hP σ, add_zero]))
    have hETail_trans : ∀ t' : T, nonstatPolicyPathLaw P σ (.transient t') ETail =
        nonstatPolicyPathLaw P σ (.transient t') winTransitionEvent := fun t' ↦
      measure_eq_of_subset_union_null
        (nonstatPolicyPathLaw_zero_ne_null P σ (.transient t'))
        (fun η hη ↦ if h0 : η 0 = .transient t' then
          hη.elim (fun hw ↦ absurd (h0.symm.trans hw) (by simp)) Or.inl else Or.inr h0)
        fun _ hη ↦ Or.inl (Or.inr hη)
    rw [hshift_eq, nonstatPolicyPathLaw_map_shift, sum_smul_measure_apply, sum_pointState,
      hETail_win, mul_one, hETail_lose, mul_zero, add_zero]
    simp_rw [hETail_trans]
    have hsum_ne_top :
        (∑ t' : T, policyTransitionPMF P g₀ (.transient t) (.transient t') *
          nonstatPolicyPathLaw P σ (.transient t') winTransitionEvent) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun t' _ ↦ ENNReal.mul_ne_top
        ((policyTransitionPMF P g₀ (.transient t)).apply_ne_top _) (measure_ne_top _ _)
    rw [ENNReal.toReal_add hsum_ne_top ((policyTransitionPMF P g₀ (.transient t)).apply_ne_top _),
      ENNReal.toReal_sum fun t' _ ↦ ENNReal.mul_ne_top
        ((policyTransitionPMF P g₀ (.transient t)).apply_ne_top _) (measure_ne_top _ _), add_comm]
    have hrhs : mrpBellmanOp P g₀ Vσ (.transient t) =
        (policyTransitionPMF P g₀ (.transient t) .win).toReal +
          ∑ t' : T, (policyTransitionPMF P g₀ (.transient t) (.transient t')).toReal *
            Vσ (.transient t') := by
      rw [mrpBellmanOp_apply]
      simp_rw [actionBellmanVal_transient P hZ t, mul_add, Finset.sum_add_distrib,
        ← policyTransitionPMF_toReal P g₀ (.transient t) .win, Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t' _ ↦ ?_
      rw [policyTransitionPMF_toReal, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrhs]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul)

end FintypePathLaw

end NonstatPolicyLaw

end AbsorptionProbability

end Papers.arxiv_2110_01527
