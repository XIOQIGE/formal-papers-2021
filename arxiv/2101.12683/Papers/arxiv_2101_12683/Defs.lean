module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Andriushchenko, Milan Ceska,
   Sebastian Junges, Joost-Pieter Katoen, "Inductive Synthesis for Probabilistic Programs
   Reaches New Horizons", arXiv:2101.12683, https://arxiv.org/abs/2101.12683. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MarkovChain.Basic
public import Mathlib.Order.FixedPoints
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.UnitInterval
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Data.Fintype.Sum
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Core Definitions for Inductive Synthesis of Probabilistic Programs

This module formalizes the foundational objects from Andriushchenko, Ceska, Junges, and Katoen,
*Inductive Synthesis for Probabilistic Programs Reaches New Horizons* (`arXiv:2101.12683`):

## Main definitions

* `MC`: discrete-time Markov chain `D = (S, s₀, P)` (Definition 1, `main.tex:323-326`),
  built directly on `Cslib.Probability.MarkovChain`.
* `reachProb`, `reachProbReal`: unbounded reachability probability `ℙ[D, s ⊨ ♢T]` defined via
  the infinite-path probability law `TauCeti.Probability.markovChainLaw`, together with the
  finite-horizon iteration `reachProbWithin` and Bellman operator `bellmanOp`.
* `BoundDir`, `ReachProp`, `MC.SatisfiesAt`, `MC.Satisfies`, `MC.SatisfiesSpec`:
  safety (`≤`) and liveness (`≥`) reachability properties and specifications (`main.tex:336-344`).
* `MCFamily`, `MCFamily.IsRealization`, `MCFamily.induce`: parameterized families of Markov chains
  and induced realizations (Definitions 2–3, `main.tex:409-418`), plus feasibility and optimal
  synthesis predicates (`main.tex:348-356`).
* `MC.subMC`, `MC.IsSubMCCounterexample`, `MCFamily.conflict`, `MCFamily.generalize`:
  sub-MC counterexamples, conflicts, and generalizations (Definitions 4–5, `main.tex:432-456`).
* `RerouteState`, `MC.reroute`, `MC.IsRerouteCounterexample`: rerouting Markov chains with
  sink states `s_⊤, s_⊥` (Definition 6, `main.tex:568-581`).
* `MDP`, `MCFamily.quotientMDP`: Markov decision processes and quotient MDPs for subfamilies
  (`main.tex:130, 669-672`).

## References

* Roman Andriushchenko, Milan Ceska, Sebastian Junges, Joost-Pieter Katoen,
  *Inductive Synthesis for Probabilistic Programs Reaches New Horizons*, `arXiv:2101.12683` (2021).
-/

public section

open scoped ENNReal unitInterval
open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2101_12683

/-! ### Section 2: Markov chains, reachability probabilities, and specifications -/

/-- A discrete-time Markov chain `D = (S, s₀, P)` (Definition 1, `main.tex:323-326`),
reusing `Cslib.Probability.MarkovChain` for the transition probability function `P : S → PMF S`. -/
@[ext]
structure MC (S : Type*) where
  /-- The initial state `s₀ ∈ S`. -/
  init : S
  /-- The transition probability function `P : S → Distr(S)`. -/
  chain : Cslib.Probability.MarkovChain S

namespace MC

variable {S : Type*}

/-- Transition probability `P(s, t)` from state `s` to state `t`. -/
@[expose] def trans (D : MC S) (s t : S) : ℝ≥0∞ :=
  D.chain s t

/-- A state `s` is absorbing if `P(s, s) = 1` (Definition 1, `main.tex:325`). -/
def IsAbsorbing (D : MC S) (s : S) : Prop :=
  D.chain s s = 1

theorem isAbsorbing_iff (D : MC S) (s : S) : D.IsAbsorbing s ↔ D.chain s s = 1 := by
  rfl

theorem IsAbsorbing.step_eq_pure {D : MC S} {s : S} (h : D.IsAbsorbing s) :
    D.chain s = PMF.pure s := by
  classical
  rw [isAbsorbing_iff] at h
  ext t
  by_cases hts : t = s
  · subst hts; simpa [PMF.pure_apply] using h
  · have hsplit :
        ∑' u, D.chain s u = D.chain s s + ∑' u, if u = s then 0 else D.chain s u :=
      tsum_eq_add_tsum_ite s
    rw [(D.chain s).tsum_coe, h] at hsplit
    have hrest : (∑' u, if u = s then 0 else D.chain s u) = 0 := by
      have h' : (1 : ℝ≥0∞) + 0 = 1 + ∑' u, if u = s then 0 else D.chain s u := by
        simpa using hsplit
      exact ((ENNReal.add_right_inj ENNReal.one_ne_top).mp h').symm
    have hle : (if t = s then 0 else D.chain s t) ≤ ∑' u, if u = s then 0 else D.chain s u :=
      le_tsum (fun u => if u = s then 0 else D.chain s u) t
    simp [hrest, hts] at hle
    simp [PMF.pure_apply, hts, hle]

theorem IsAbsorbing.of_step_eq_pure {D : MC S} {s : S} (h : D.chain s = PMF.pure s) :
    D.IsAbsorbing s := by
  simp [IsAbsorbing, h]

theorem isAbsorbing_iff_pure (D : MC S) (s : S) : D.IsAbsorbing s ↔ D.chain s = PMF.pure s :=
  ⟨IsAbsorbing.step_eq_pure, IsAbsorbing.of_step_eq_pure⟩

end MC

/-- Discrete path-space probability measure of Markov chain `D` started from state `s`,
constructed from `TauCeti.Probability.markovChainLaw` and `ProbabilityTheory.Kernel.ofPMF`
with the discrete sigma-algebra `⊤` on `S`. -/
noncomputable def pathMeasure {S : Type*} [Countable S] (D : MC S) (s : S) :
    @Measure (ℕ → S) (@MeasurableSpace.pi ℕ (fun _ => S) (fun _ => ⊤)) :=
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
  markovChainLaw (Measure.dirac s) (Kernel.ofPMF D.chain.step)

theorem pathMeasure_eq_markovChainLaw {S : Type*} [Countable S] (D : MC S) (s : S) :
    let _ : MeasurableSpace S := ⊤
    have _ : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
    pathMeasure D s = markovChainLaw (Measure.dirac s) (Kernel.ofPMF D.chain.step) := by
  rfl

/-- The event `♢T` of eventually reaching some state in `T ⊆ S`. -/
def eventuallyEvent {S : Type*} (T : Set S) : Set (ℕ → S) :=
  {ω : ℕ → S | ∃ n : ℕ, ω n ∈ T}

/-- The bounded-horizon event `♢^{≤ n} T` of reaching `T` within `n` steps. -/
def withinEvent {S : Type*} (T : Set S) (n : ℕ) : Set (ℕ → S) :=
  {ω : ℕ → S | ∃ k ≤ n, ω k ∈ T}

theorem mem_eventuallyEvent_iff {S : Type*} (T : Set S) (ω : ℕ → S) :
    ω ∈ eventuallyEvent T ↔ ∃ n : ℕ, ω n ∈ T := by rfl

theorem mem_withinEvent_iff {S : Type*} (T : Set S) (n : ℕ) (ω : ℕ → S) :
    ω ∈ withinEvent T n ↔ ∃ k ≤ n, ω k ∈ T := by rfl

/-- Unbounded reachability probability `ℙ[D, s ⊨ ♢T]` in `ℝ≥0∞` (`main.tex:338`),
defined as the measure of the event `♢T` under the infinite-path law `pathMeasure D s`. -/
noncomputable def reachProb {S : Type*} [Countable S] (D : MC S) (T : Set S) (s : S) : ℝ≥0∞ :=
  pathMeasure D s (eventuallyEvent T)

/-- Unbounded reachability probability `ℙ[D, s ⊨ ♢T]` as a real number in `[0, 1]`. -/
noncomputable def reachProbReal {S : Type*} [Countable S] (D : MC S) (T : Set S) (s : S) : ℝ :=
  (reachProb D T s).toReal

theorem reachProb_eq_pathMeasure {S : Type*} [Countable S] (D : MC S) (T : Set S) (s : S) :
    reachProb D T s = pathMeasure D s (eventuallyEvent T) := by rfl

theorem reachProbReal_eq_toReal {S : Type*} [Countable S] (D : MC S) (T : Set S) (s : S) :
    reachProbReal D T s = (reachProb D T s).toReal := by rfl

/-- Finite-horizon reachability probability `ℙ[D, s ⊨ ♢^{≤ n} T]` defined recursively. -/
noncomputable def reachProbWithin {S : Type*} (D : MC S) (T : Set S) : ℕ → S → ℝ≥0∞
  | 0, s => by classical exact if s ∈ T then 1 else 0
  | n + 1, s => by
      classical
      exact if s ∈ T then 1 else ∑' t, D.chain s t * reachProbWithin D T n t

theorem reachProbWithin_zero_of_mem {S : Type*} (D : MC S) {T : Set S} {s : S} (hs : s ∈ T) :
    reachProbWithin D T 0 s = 1 := by
  classical simp [reachProbWithin, hs]

theorem reachProbWithin_zero_of_notMem {S : Type*} (D : MC S) {T : Set S} {s : S}
    (hs : s ∉ T) : reachProbWithin D T 0 s = 0 := by
  classical simp [reachProbWithin, hs]

theorem reachProbWithin_succ_of_mem {S : Type*} (D : MC S) {T : Set S} {s : S} (hs : s ∈ T)
    (n : ℕ) : reachProbWithin D T (n + 1) s = 1 := by
  classical simp [reachProbWithin, hs]

theorem reachProbWithin_succ_of_notMem {S : Type*} (D : MC S) {T : Set S} {s : S}
    (hs : s ∉ T) (n : ℕ) :
    reachProbWithin D T (n + 1) s = ∑' t, D.chain s t * reachProbWithin D T n t := by
  classical simp [reachProbWithin, hs]

/-- The monotone Bellman operator for reachability to `T` in Markov chain `D`. -/
noncomputable def bellmanOp {S : Type*} (D : MC S) (T : Set S) :
    (S → ℝ≥0∞) →o (S → ℝ≥0∞) where
  toFun v s := by classical exact if s ∈ T then 1 else ∑' t, D.chain s t * v t
  monotone' _ _ huv s := by
    classical
    dsimp only
    split_ifs
    · exact le_rfl
    · exact tsum_le_tsum fun t => mul_le_mul_right (huv t) (D.chain s t)

theorem bellmanOp_of_mem {S : Type*} (D : MC S) {T : Set S} (v : S → ℝ≥0∞) {s : S}
    (hs : s ∈ T) : bellmanOp D T v s = 1 := by
  classical
  change (if s ∈ T then 1 else ∑' t, D.chain s t * v t) = 1
  simp [hs]

theorem bellmanOp_of_notMem {S : Type*} (D : MC S) {T : Set S} (v : S → ℝ≥0∞) {s : S}
    (hs : s ∉ T) : bellmanOp D T v s = ∑' t, D.chain s t * v t := by
  classical
  change (if s ∈ T then 1 else ∑' t, D.chain s t * v t) = ∑' t, D.chain s t * v t
  simp [hs]

/-- Direction `⋈ ∈ {≤, ≥}` of a reachability probability bound (`main.tex:339-340`). -/
inductive BoundDir where
  /-- Safety property `ℙ_{≤ λ}[♢T]`. -/
  | le
  /-- Liveness property `ℙ_{≥ λ}[♢T]`. -/
  | ge
  deriving DecidableEq

/-- An unbounded reachability property `φ ≡ ℙ_{⋈ λ}[♢T]` (`main.tex:339-340`). -/
@[ext]
structure ReachProp (S : Type*) where
  /-- Comparison relation `≤` (safety) or `≥` (liveness). -/
  dir : BoundDir
  /-- Probability threshold `λ ∈ [0, 1]`. -/
  threshold : unitInterval
  /-- Set of target states `T ⊆ S`. -/
  target : Set S

namespace ReachProp

variable {S : Type*}

/-- Construct a safety property `ℙ_{≤ λ}[♢T]`. -/
def safety (lam : unitInterval) (T : Set S) : ReachProp S :=
  ⟨.le, lam, T⟩

/-- Construct a liveness property `ℙ_{≥ λ}[♢T]`. -/
def liveness (lam : unitInterval) (T : Set S) : ReachProp S :=
  ⟨.ge, lam, T⟩

@[simp] theorem safety_dir (lam : unitInterval) (T : Set S) :
    (safety lam T).dir = .le := by rfl

@[simp] theorem safety_threshold (lam : unitInterval) (T : Set S) :
    (safety lam T).threshold = lam := by rfl

@[simp] theorem safety_target (lam : unitInterval) (T : Set S) :
    (safety lam T).target = T := by rfl

@[simp] theorem liveness_dir (lam : unitInterval) (T : Set S) :
    (liveness lam T).dir = .ge := by rfl

@[simp] theorem liveness_threshold (lam : unitInterval) (T : Set S) :
    (liveness lam T).threshold = lam := by rfl

@[simp] theorem liveness_target (lam : unitInterval) (T : Set S) :
    (liveness lam T).target = T := by rfl

/-- Predicate expressing that `φ` is a safety property (`⋈ = ≤`). -/
def IsSafety (φ : ReachProp S) : Prop := φ.dir = .le

/-- Predicate expressing that `φ` is a liveness property (`⋈ = ≥`). -/
def IsLiveness (φ : ReachProp S) : Prop := φ.dir = .ge

/-- Threshold comparison relation induced by `dir` on real probabilities. -/
def holdsReal (φ : ReachProp S) (p : ℝ) : Prop :=
  match φ.dir with
  | .le => p ≤ (φ.threshold : ℝ)
  | .ge => (φ.threshold : ℝ) ≤ p

@[simp]
theorem holdsReal_safety (lam : unitInterval) (T : Set S) (p : ℝ) :
    (safety lam T).holdsReal p ↔ p ≤ (lam : ℝ) := by rfl

@[simp]
theorem holdsReal_liveness (lam : unitInterval) (T : Set S) (p : ℝ) :
    (liveness lam T).holdsReal p ↔ (lam : ℝ) ≤ p := by rfl

theorem holdsReal_le {φ : ReachProp S} (h : φ.dir = .le) (p : ℝ) :
    φ.holdsReal p ↔ p ≤ (φ.threshold : ℝ) := by
  simp [holdsReal, h]

theorem holdsReal_ge {φ : ReachProp S} (h : φ.dir = .ge) (p : ℝ) :
    φ.holdsReal p ↔ (φ.threshold : ℝ) ≤ p := by
  simp [holdsReal, h]

end ReachProp

namespace MC

variable {S : Type*} [Countable S]

/-- State `s` in MC `D` satisfies `φ ≡ ℙ_{⋈ λ}[♢T]` iff `ℙ[D, s ⊨ ♢T] ⋈ λ` (`main.tex:339-342`). -/
def SatisfiesAt (D : MC S) (s : S) (φ : ReachProp S) : Prop :=
  φ.holdsReal (reachProbReal D φ.target s)

/-- MC `D` satisfies `φ` iff its initial state satisfies `φ` (`main.tex:342`). -/
def Satisfies (D : MC S) (φ : ReachProp S) : Prop :=
  D.SatisfiesAt D.init φ

/-- MC `D` satisfies a specification `Φ` (a family of properties) iff it satisfies every property
in `Φ` (`main.tex:344`). -/
def SatisfiesSpec {ι : Type*} (D : MC S) (Φ : ι → ReachProp S) : Prop :=
  ∀ i : ι, D.Satisfies (Φ i)

theorem satisfiesAt_iff (D : MC S) (s : S) (φ : ReachProp S) :
    D.SatisfiesAt s φ ↔ φ.holdsReal (reachProbReal D φ.target s) := by rfl

theorem satisfiesAt_safety_iff (D : MC S) (s : S) (lam : unitInterval) (T : Set S) :
    D.SatisfiesAt s (.safety lam T) ↔ reachProbReal D T s ≤ (lam : ℝ) := by rfl

theorem satisfiesAt_liveness_iff (D : MC S) (s : S) (lam : unitInterval) (T : Set S) :
    D.SatisfiesAt s (.liveness lam T) ↔ (lam : ℝ) ≤ reachProbReal D T s := by rfl

theorem satisfies_iff (D : MC S) (φ : ReachProp S) :
    D.Satisfies φ ↔ D.SatisfiesAt D.init φ := by rfl

theorem satisfiesSpec_iff {ι : Type*} (D : MC S) (Φ : ι → ReachProp S) :
    D.SatisfiesSpec Φ ↔ ∀ i, D.Satisfies (Φ i) := by rfl

end MC

/-! ### Section 3: Families of Markov chains, realizations, sub-MCs, and conflicts -/

/-- A family of Markov chains `𝒟 = (S, s₀, K, ℬ)` (Definition 2, `main.tex:409-412`),
where each parameter `k ∈ K` has a domain `V_k ⊆ S` and `ℬ : S → Distr(K)`. -/
@[ext]
structure MCFamily (S K : Type*) where
  /-- Initial state `s₀ ∈ S`. -/
  init : S
  /-- Parameter domains `V_k ⊆ S` for each `k ∈ K`. -/
  domain : K → Set S
  /-- Family of transition distributions `ℬ : S → Distr(K)` over parameters. -/
  trans : S → PMF K

namespace MCFamily

variable {S K : Type*}

/-- A function `r : K → S` is a realization of `F` iff `r(k) ∈ V_k` for all `k ∈ K`
(Definition 3, `main.tex:415-418`). -/
def IsRealization (F : MCFamily S K) (r : K → S) : Prop :=
  ∀ k : K, r k ∈ F.domain k

/-- The set `ℛ^𝒟` of all realizations of `F` (`main.tex:417-419`). -/
def realizations (F : MCFamily S K) : Set (K → S) :=
  {r | F.IsRealization r}

/-- The subtype of realizations of `F`. -/
abbrev Realization (F : MCFamily S K) : Type _ :=
  {r : K → S // F.IsRealization r}

theorem isRealization_iff (F : MCFamily S K) (r : K → S) :
    F.IsRealization r ↔ ∀ k : K, r k ∈ F.domain k := by rfl

@[simp]
theorem mem_realizations_iff (F : MCFamily S K) (r : K → S) :
    r ∈ F.realizations ↔ F.IsRealization r := by rfl

/-- The Markov chain `𝒟_r = (S, s₀, ℬ_r)` induced by a realization `r : K → S`
(Definition 3, `main.tex:417`), where `ℬ_r(s) = (ℬ s).map r`. -/
noncomputable def induce (F : MCFamily S K) (r : K → S) : MC S where
  init := F.init
  chain := ⟨fun s => (F.trans s).map r⟩

@[simp]
theorem induce_init (F : MCFamily S K) (r : K → S) : (F.induce r).init = F.init := by rfl

@[simp]
theorem induce_chain_apply (F : MCFamily S K) (r : K → S) (s : S) :
    (F.induce r).chain s = (F.trans s).map r := by rfl

/-- Equivalence between `F.Realization` and the dependent product `∀ k : K, F.domain k`. -/
def realizationEquiv (F : MCFamily S K) : F.Realization ≃ ∀ k : K, F.domain k where
  toFun r k := ⟨r.1 k, r.2 k⟩
  invFun f := ⟨fun k => (f k).1, fun k => (f k).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Feasibility of specification `Φ` for family `F` (`main.tex:348-350`):
existence of a realization `r ∈ ℛ^𝒟` such that `𝒟_r ⊨ Φ`. -/
def Feasible [Countable S] {ι : Type*} (F : MCFamily S K) (Φ : ι → ReachProp S) : Prop :=
  ∃ r ∈ F.realizations, (F.induce r).SatisfiesSpec Φ

theorem feasible_iff [Countable S] {ι : Type*} (F : MCFamily S K) (Φ : ι → ReachProp S) :
    F.Feasible Φ ↔ ∃ r ∈ F.realizations, (F.induce r).SatisfiesSpec Φ := by rfl

/-- Solution to the maximal synthesis problem (`main.tex:355`):
`r* ∈ argmax { ℙ[𝒟_r ⊨ ♢T] | r ∈ ℛ^𝒟, 𝒟_r ⊨ Φ }`. -/
def IsMaximalSolution [Countable S] {ι : Type*} (F : MCFamily S K) (Φ : ι → ReachProp S)
    (T : Set S) (r : K → S) : Prop :=
  r ∈ F.realizations ∧ (F.induce r).SatisfiesSpec Φ ∧
    ∀ r' ∈ F.realizations, (F.induce r').SatisfiesSpec Φ →
      reachProbReal (F.induce r') T F.init ≤ reachProbReal (F.induce r) T F.init

theorem isMaximalSolution_iff [Countable S] {ι : Type*} (F : MCFamily S K) (Φ : ι → ReachProp S)
    (T : Set S) (r : K → S) :
    F.IsMaximalSolution Φ T r ↔
      r ∈ F.realizations ∧ (F.induce r).SatisfiesSpec Φ ∧
        ∀ r' ∈ F.realizations, (F.induce r').SatisfiesSpec Φ →
          reachProbReal (F.induce r') T F.init ≤ reachProbReal (F.induce r) T F.init := by rfl

/-- Solution to the minimal synthesis problem (`main.tex:356`):
`r* ∈ argmin { ℙ[𝒟_r ⊨ ♢T] | r ∈ ℛ^𝒟, 𝒟_r ⊨ Φ }`. -/
def IsMinimalSolution [Countable S] {ι : Type*} (F : MCFamily S K) (Φ : ι → ReachProp S)
    (T : Set S) (r : K → S) : Prop :=
  r ∈ F.realizations ∧ (F.induce r).SatisfiesSpec Φ ∧
    ∀ r' ∈ F.realizations, (F.induce r').SatisfiesSpec Φ →
      reachProbReal (F.induce r) T F.init ≤ reachProbReal (F.induce r') T F.init

theorem isMinimalSolution_iff [Countable S] {ι : Type*} (F : MCFamily S K) (Φ : ι → ReachProp S)
    (T : Set S) (r : K → S) :
    F.IsMinimalSolution Φ T r ↔
      r ∈ F.realizations ∧ (F.induce r).SatisfiesSpec Φ ∧
        ∀ r' ∈ F.realizations, (F.induce r').SatisfiesSpec Φ →
          reachProbReal (F.induce r) T F.init ≤ reachProbReal (F.induce r') T F.init := by rfl

/-- The set `K_C = ⋃_{s ∈ C} supp(ℬ(s))` of relevant parameters (conflict) induced by `C ⊆ S`
(Definition 5, `main.tex:450-453`). -/
def conflict (F : MCFamily S K) (C : Set S) : Set K :=
  ⋃ s ∈ C, (F.trans s).support

theorem mem_conflict_iff (F : MCFamily S K) (C : Set S) (k : K) :
    k ∈ F.conflict C ↔ ∃ s ∈ C, k ∈ (F.trans s).support := by
  simp [conflict]

@[simp]
theorem conflict_empty (F : MCFamily S K) : F.conflict ∅ = ∅ := by
  simp [conflict]

@[gcongr]
theorem conflict_mono (F : MCFamily S K) {C₁ C₂ : Set S} (h : C₁ ⊆ C₂) :
    F.conflict C₁ ⊆ F.conflict C₂ :=
  Set.biUnion_subset_biUnion_left h

/-- The generalization `r ↑ K' = {r' ∈ ℛ^𝒟 | ∀ k ∈ K', r(k) = r'(k)}` (`main.tex:456`). -/
def generalize (F : MCFamily S K) (r : K → S) (K' : Set K) : Set (K → S) :=
  {r' ∈ F.realizations | ∀ k ∈ K', r k = r' k}

theorem mem_generalize_iff (F : MCFamily S K) (r r' : K → S) (K' : Set K) :
    r' ∈ F.generalize r K' ↔ r' ∈ F.realizations ∧ ∀ k ∈ K', r k = r' k := by rfl

theorem mem_generalize_self (F : MCFamily S K) {r : K → S} (hr : r ∈ F.realizations)
    (K' : Set K) : r ∈ F.generalize r K' :=
  ⟨hr, fun _ _ => rfl⟩

theorem generalize_subset_realizations (F : MCFamily S K) (r : K → S) (K' : Set K) :
    F.generalize r K' ⊆ F.realizations :=
  fun _ hr' => hr'.1

theorem generalize_anti (F : MCFamily S K) (r : K → S) {K₁ K₂ : Set K} (h : K₁ ⊆ K₂) :
    F.generalize r K₂ ⊆ F.generalize r K₁ :=
  fun _ hr' => ⟨hr'.1, fun k hk => hr'.2 k (h hk)⟩

@[simp]
theorem generalize_empty (F : MCFamily S K) (r : K → S) :
    F.generalize r ∅ = F.realizations := by
  ext r'
  simp [generalize]

end MCFamily

/-! ### Sub-MC counterexamples (Definition 4) -/

namespace MC

variable {S : Type*}

/-- The sub-MC `D ↓ C = (S ∪ {s_⊥}, s₀, P')` induced by `C ⊆ S`
(Definition 4, `main.tex:432-444`), with `none` representing the fresh sink `s_⊥ ∉ S`
and `some s` representing `s ∈ S`. -/
noncomputable def subMC (D : MC S) (C : Set S) : MC (Option S) where
  init := some D.init
  chain := ⟨fun o => by
    classical
    exact match o with
      | some s => if s ∈ C then (D.chain s).map some else PMF.pure none
      | none => PMF.pure none⟩

@[simp]
theorem subMC_init (D : MC S) (C : Set S) : (D.subMC C).init = some D.init := by rfl

@[simp]
theorem subMC_chain_none (D : MC S) (C : Set S) : (D.subMC C).chain none = PMF.pure none := by
  rfl

theorem subMC_chain_some_of_mem (D : MC S) {C : Set S} {s : S} (hs : s ∈ C) :
    (D.subMC C).chain (some s) = (D.chain s).map some := by
  classical simp [subMC, hs]

theorem subMC_chain_some_of_notMem (D : MC S) {C : Set S} {s : S} (hs : s ∉ C) :
    (D.subMC C).chain (some s) = PMF.pure none := by
  classical simp [subMC, hs]

/-- `C` (and `D ↓ C`) is a counterexample for safety property `ℙ_{≤ λ}[♢T]` on `D` iff
`D ↓ C ⊭ ℙ_{≤ λ}[♢(T ∩ (C ∪ {s₀}))]` (Definition 4, `main.tex:443`). -/
def IsSubMCCounterexample [Countable S] (D : MC S) (C : Set S) (lam : unitInterval)
    (T : Set S) : Prop :=
  ¬ (D.subMC C).Satisfies (.safety lam (some '' (T ∩ (C ∪ {D.init}))))

theorem isSubMCCounterexample_iff [Countable S] (D : MC S) (C : Set S) (lam : unitInterval)
    (T : Set S) :
    D.IsSubMCCounterexample C lam T ↔
      (lam : ℝ) < reachProbReal (D.subMC C) (some '' (T ∩ (C ∪ {D.init}))) (some D.init) := by
  simp [IsSubMCCounterexample, Satisfies, SatisfiesAt, ReachProp.holdsReal]

end MC

/-! ### Section 4: Rerouting Markov chains (Definition 6) -/

/-- State space `S ∪ {s_⊤, s_⊥}` for a rerouting Markov chain (Definition 6, `main.tex:570-571`),
with fresh sink states `top` (`s_⊤`) and `bot` (`s_⊥`) disjoint from `S`. -/
inductive RerouteState (S : Type*) where
  /-- An original state `s ∈ S`. -/
  | state (s : S)
  /-- The target sink state `s_⊤ ∉ S`. -/
  | top
  /-- The rejecting sink state `s_⊥ ∉ S`. -/
  | bot
  deriving DecidableEq

namespace RerouteState

/-- Equivalence between `RerouteState S` and `S ⊕ Bool`. -/
def equivSumBool (S : Type*) : RerouteState S ≃ S ⊕ Bool where
  toFun
    | .state s => Sum.inl s
    | .top => Sum.inr true
    | .bot => Sum.inr false
  invFun
    | Sum.inl s => .state s
    | Sum.inr true => .top
    | Sum.inr false => .bot
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with s | (_ | _) <;> rfl

instance instCountable {S : Type*} [Countable S] : Countable (RerouteState S) :=
  (equivSumBool S).injective.countable

instance instFintype {S : Type*} [Fintype S] : Fintype (RerouteState S) :=
  Fintype.ofEquiv (S ⊕ Bool) (equivSumBool S).symm

/-- Two-point distribution `[s_⊤ ↦ p, s_⊥ ↦ 1 - p]` for `p ∈ [0, 1]`. -/
noncomputable def sinkPMF {S : Type*} (p : unitInterval) : PMF (RerouteState S) :=
  PMF.map (fun b : Bool => if b then RerouteState.top else RerouteState.bot)
    (PMF.ofFintype
      (fun b : Bool => if b then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ)))
      (by
        simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
        rw [← ENNReal.ofReal_add p.2.1 (sub_nonneg.mpr p.2.2)]
        simp))

@[simp]
theorem sinkPMF_apply_top {S : Type*} (p : unitInterval) :
    sinkPMF (S := S) p .top = ENNReal.ofReal (p : ℝ) := by
  classical
  simp [sinkPMF, PMF.map_apply, tsum_fintype]

@[simp]
theorem sinkPMF_apply_bot {S : Type*} (p : unitInterval) :
    sinkPMF (S := S) p .bot = ENNReal.ofReal (1 - (p : ℝ)) := by
  classical
  simp [sinkPMF, PMF.map_apply, tsum_fintype]

@[simp]
theorem sinkPMF_apply_state {S : Type*} (p : unitInterval) (s : S) :
    sinkPMF (S := S) p (.state s) = 0 := by
  classical
  simp [sinkPMF, PMF.map_apply, tsum_fintype]

/-- The lifted target set `T ∪ {s_⊤}` in `RerouteState S` (`main.tex:621, 649`). -/
def targetSet {S : Type*} (T : Set S) : Set (RerouteState S) :=
  RerouteState.state '' T ∪ {RerouteState.top}

@[simp]
theorem mem_targetSet_state {S : Type*} (T : Set S) (s : S) :
    RerouteState.state s ∈ targetSet T ↔ s ∈ T := by
  simp [targetSet]

@[simp]
theorem mem_targetSet_top {S : Type*} (T : Set S) :
    RerouteState.top ∈ targetSet T := by
  simp [targetSet]

@[simp]
theorem notMem_targetSet_bot {S : Type*} (T : Set S) :
    RerouteState.bot ∉ targetSet T := by
  simp [targetSet]

end RerouteState

namespace MC

variable {S : Type*}

/-- The rerouting Markov chain `D ↓ C [γ] = (S ∪ {s_⊥, s_⊤}, s₀, P^C_γ)`
(Definition 6, `main.tex:568-581`). -/
noncomputable def reroute (D : MC S) (C : Set S) (γ : S → unitInterval) :
    MC (RerouteState S) where
  init := .state D.init
  chain := ⟨fun x => by
    classical
    exact match x with
      | .state s => if s ∈ C then (D.chain s).map .state else RerouteState.sinkPMF (γ s)
      | .top => PMF.pure .top
      | .bot => PMF.pure .bot⟩

@[simp]
theorem reroute_init (D : MC S) (C : Set S) (γ : S → unitInterval) :
    (D.reroute C γ).init = .state D.init := by rfl

@[simp]
theorem reroute_chain_top (D : MC S) (C : Set S) (γ : S → unitInterval) :
    (D.reroute C γ).chain .top = PMF.pure .top := by rfl

@[simp]
theorem reroute_chain_bot (D : MC S) (C : Set S) (γ : S → unitInterval) :
    (D.reroute C γ).chain .bot = PMF.pure .bot := by rfl

theorem reroute_chain_state_of_mem (D : MC S) {C : Set S} (γ : S → unitInterval) {s : S}
    (hs : s ∈ C) :
    (D.reroute C γ).chain (.state s) = (D.chain s).map .state := by
  classical simp [reroute, hs]

theorem reroute_chain_state_of_notMem (D : MC S) {C : Set S} (γ : S → unitInterval) {s : S}
    (hs : s ∉ C) :
    (D.reroute C γ).chain (.state s) = RerouteState.sinkPMF (γ s) := by
  classical simp [reroute, hs]

/-- Rerouting depends on `γ` only on non-expanded states `S \ C` (`main.tex:570`). -/
theorem reroute_congr_compl (D : MC S) (C : Set S) {γ₁ γ₂ : S → unitInterval}
    (h : ∀ s, s ∉ C → γ₁ s = γ₂ s) :
    D.reroute C γ₁ = D.reroute C γ₂ := by
  ext x
  · rfl
  · cases x with
    | state s =>
      by_cases hs : s ∈ C
      · simp [reroute_chain_state_of_mem, hs]
      · simp [reroute_chain_state_of_notMem, hs, h s hs]
    | top => rfl
    | bot => rfl

/-- Updated reachability property `φ' = ℙ_{⋈ λ}[♢(T ∪ {s_⊤})]` for rerouting (`main.tex:621`). -/
def rerouteProp (φ : ReachProp S) : ReachProp (RerouteState S) where
  dir := φ.dir
  threshold := φ.threshold
  target := RerouteState.targetSet φ.target

@[simp]
theorem rerouteProp_dir (φ : ReachProp S) : (rerouteProp φ).dir = φ.dir := by rfl

@[simp]
theorem rerouteProp_threshold (φ : ReachProp S) : (rerouteProp φ).threshold = φ.threshold := by rfl

@[simp]
theorem rerouteProp_target (φ : ReachProp S) :
    (rerouteProp φ).target = RerouteState.targetSet φ.target := by rfl

/-- `C` is a rerouting counterexample for `D`, `φ`, and `γ` iff `D ↓ C[γ] ⊭ φ'`
(`main.tex:585, 623, 649`). -/
def IsRerouteCounterexample [Countable S] (D : MC S) (C : Set S) (γ : S → unitInterval)
    (φ : ReachProp S) : Prop :=
  ¬ (D.reroute C γ).Satisfies (rerouteProp φ)

theorem isRerouteCounterexample_safety_iff [Countable S] (D : MC S) (C : Set S)
    (γ : S → unitInterval) (lam : unitInterval) (T : Set S) :
    D.IsRerouteCounterexample C γ (.safety lam T) ↔
      (lam : ℝ) < reachProbReal (D.reroute C γ) (RerouteState.targetSet T) (.state D.init) := by
  simp [IsRerouteCounterexample, rerouteProp, Satisfies, SatisfiesAt, ReachProp.holdsReal]

theorem isRerouteCounterexample_liveness_iff [Countable S] (D : MC S) (C : Set S)
    (γ : S → unitInterval) (lam : unitInterval) (T : Set S) :
    D.IsRerouteCounterexample C γ (.liveness lam T) ↔
      reachProbReal (D.reroute C γ) (RerouteState.targetSet T) (.state D.init) < (lam : ℝ) := by
  simp [IsRerouteCounterexample, rerouteProp, Satisfies, SatisfiesAt, ReachProp.holdsReal]

end MC

/-! ### Section 4: Markov decision processes and quotient MDPs -/

/-- A Markov decision process `M = (S, s₀, Act, 𝒫)` (`main.tex:101, 671`). -/
@[ext]
structure MDP (S Act : Type*) where
  /-- Initial state `s₀ ∈ S`. -/
  init : S
  /-- Action-indexed transition distributions `𝒫 : S → Act → Distr(S)`. -/
  step : S → Act → PMF S

namespace MDP

variable {S Act : Type*}

/-- The Markov chain induced by a memoryless deterministic scheduler `sched : S → Act`. -/
def induceScheduler (M : MDP S Act) (sched : S → Act) : MC S where
  init := M.init
  chain := ⟨fun s => M.step s (sched s)⟩

@[simp]
theorem induceScheduler_init (M : MDP S Act) (sched : S → Act) :
    (M.induceScheduler sched).init = M.init := by rfl

@[simp]
theorem induceScheduler_chain (M : MDP S Act) (sched : S → Act) (s : S) :
    (M.induceScheduler sched).chain s = M.step s (sched s) := by rfl

end MDP

namespace MCFamily

variable {S K : Type*}

/-- The quotient MDP `(S, s₀, R, 𝒫)` for a subfamily `R ⊆ ℛ^𝒟` (`main.tex:130, 671`),
where each realization `r ∈ R` acts as an action with transition `ℬ_r(s)` at state `s`. -/
noncomputable def quotientMDP (F : MCFamily S K) (R : Set (K → S)) : MDP S R where
  init := F.init
  step s r := (F.trans s).map r.1

@[simp]
theorem quotientMDP_init (F : MCFamily S K) (R : Set (K → S)) :
    (F.quotientMDP R).init = F.init := by rfl

@[simp]
theorem quotientMDP_step (F : MCFamily S K) (R : Set (K → S)) (s : S) (r : R) :
    (F.quotientMDP R).step s r = (F.trans s).map r.1 := by rfl

/-- Constant scheduler selecting realization `r ∈ R` at every state induces `F.induce r`. -/
theorem quotientMDP_induceScheduler_const (F : MCFamily S K) (R : Set (K → S)) (r : R) :
    (F.quotientMDP R).induceScheduler (fun _ => r) = F.induce r.1 := by
  ext s
  · rfl
  · rfl

end MCFamily

end Papers.arxiv_2101_12683
