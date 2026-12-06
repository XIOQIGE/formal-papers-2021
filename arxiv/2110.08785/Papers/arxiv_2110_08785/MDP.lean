module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnd Hartmanns, "Correct Probabilistic
   Model Checking with Floating-Point Arithmetic", arXiv:2110.08785,
   https://arxiv.org/abs/2110.08785. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MarkovChain.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Logic.Relation
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Markov Decision Processes, Paths, Schedulers, Reachability, and MECs

Formalizes Section 2 (`sec:PMC`, Definitions 1–5) of Arnd Hartmanns,
"Correct Probabilistic Model Checking with Floating-Point Arithmetic" (`arXiv:2110.08785`).

## Main definitions

* `RatDist`: finite-support discrete rational probability distribution (`Dist_ℚ(S)`), with an
  exact embedding `RatDist.toPMF` into Mathlib's `PMF`.
* `MDP`: Markov decision process `⟨S, s_I, T⟩` (`def:MDP`, `main.tex:247-255`), together with
  `MDP.IsDTMC`, `MDP.branchCount`, and `MDP.IsAbsorbing`.
* `MDP.FinitePath`, `MDP.InfPath`: finite and infinite paths (`main.tex:321-329`).
* `MDP.Scheduler`: memoryless deterministic scheduler (`def:Scheduler`, `main.tex:334-338`),
  inducing a DTMC `MDP.inducedDTMC`, a `Cslib.Probability.MarkovChain`, a `ProbabilityTheory.Kernel`
  via `Kernel.ofPMF`, and the cylinder-set path measure `MDP.pathMeasure` via
  `TauCeti.Probability.markovChainLaw`.
* `MDP.maxReachProb`, `MDP.minReachProb`, `MDP.optReachProb`: maximum and minimum reachability
  probabilities (`main.tex:344-350`).
* `MDP.EndComponent`, `MDP.IsMEC`: end components and maximal end components (`def:MEC`,
  `main.tex:352-355`).

## Main results

* `MDP.schedReachProb_eq_pathMeasure`: bridges `MDP.schedReachProb` to the cylinder-set measure
  `MDP.pathMeasure` for any discrete measurable space.
* `MDP.schedReachProb_nonneg`, `MDP.schedReachProb_le_one`, `MDP.optReachProb_nonneg`,
  `MDP.optReachProb_le_one`: basic probability bounds.
* `MDP.maxReachProb_eq_minReachProb_of_isDTMC`: max and min reachability coincide on DTMCs.
-/

public section

open scoped ENNReal BigOperators

namespace Papers.arxiv_2110_08785

/-- Discrete rational probability distribution over a finite state space `S`
(`Dist_ℚ(S)`, `main.tex:238-240`). -/
@[ext]
structure RatDist (S : Type*) [Fintype S] where
  /-- Probability mass assigned to each state. -/
  toFun : S → ℚ
  /-- All probability masses are nonnegative. -/
  nonneg : ∀ s, 0 ≤ toFun s
  /-- Total probability mass sums to `1`. -/
  sum_eq_one : ∑ s, toFun s = 1

namespace RatDist

variable {S : Type*} [Fintype S]

instance : DFunLike (RatDist S) S (fun _ => ℚ) where
  coe := RatDist.toFun
  coe_injective := fun _ _ h => RatDist.ext h

@[simp]
theorem coe_mk (f : S → ℚ) (h₀ : ∀ s, 0 ≤ f s) (h₁ : ∑ s, f s = 1) :
    ⇑(RatDist.mk f h₀ h₁) = f := (rfl)

instance : DecidableEq (RatDist S) := fun μ ν =>
  decidable_of_iff (∀ s, μ s = ν s) ⟨fun h => RatDist.ext (funext h), fun h _ => h ▸ rfl⟩

/-- Nonnegativity of probability masses. -/
theorem apply_nonneg (μ : RatDist S) (s : S) : 0 ≤ μ s := μ.nonneg s

/-- Sum of all masses is `1`. -/
theorem sum_apply_eq_one (μ : RatDist S) : ∑ s, μ s = 1 := μ.sum_eq_one

/-- Every probability mass is at most `1`. -/
theorem apply_le_one (μ : RatDist S) (s : S) : μ s ≤ 1 := by
  have hle : μ s ≤ ∑ x, μ x :=
    Finset.single_le_sum (fun x _ => μ.nonneg x) (Finset.mem_univ s)
  simpa [μ.sum_apply_eq_one] using hle

/-- Support `spt(μ) = {s ∈ S | μ(s) > 0}` (`main.tex:238`). -/
def support (μ : RatDist S) : Finset S :=
  Finset.univ.filter (fun s => 0 < μ s)

@[simp]
theorem mem_support_iff (μ : RatDist S) (s : S) : s ∈ μ.support ↔ 0 < μ s := by
  simp [support]

theorem apply_eq_zero_of_notMem_support {μ : RatDist S} {s : S} (h : s ∉ μ.support) :
    μ s = 0 := by
  rw [mem_support_iff, not_lt] at h
  exact le_antisymm h (μ.nonneg s)

theorem sum_support_eq_one (μ : RatDist S) : ∑ s ∈ μ.support, μ s = 1 := by
  rw [← μ.sum_eq_one]
  refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
  exact apply_eq_zero_of_notMem_support hs

theorem support_nonempty (μ : RatDist S) : μ.support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h1 := μ.sum_support_eq_one
  rw [h, Finset.sum_empty] at h1
  norm_num at h1

/-- Dirac (point-mass) rational distribution concentrated at `s₀`. -/
def dirac [DecidableEq S] (s₀ : S) : RatDist S where
  toFun s := if s = s₀ then 1 else 0
  nonneg s := by split_ifs <;> norm_num
  sum_eq_one := by simp

@[simp]
theorem dirac_apply [DecidableEq S] (s₀ s : S) :
    dirac s₀ s = if s = s₀ then 1 else 0 := (rfl)

@[simp]
theorem support_dirac [DecidableEq S] (s₀ : S) : (dirac s₀).support = {s₀} := by
  ext s
  simp only [mem_support_iff, dirac_apply, Finset.mem_singleton]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Pushforward of a rational distribution along a map `f : S → T`. -/
def map {T : Type*} [Fintype T] [DecidableEq T] (f : S → T) (μ : RatDist S) : RatDist T where
  toFun t := ∑ s ∈ Finset.univ.filter (fun s => f s = t), μ s
  nonneg t := Finset.sum_nonneg fun s _ => μ.nonneg s
  sum_eq_one := by
    have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := f) (fun _ _ => Finset.mem_univ _) (fun s => μ s)
    rw [h, μ.sum_apply_eq_one]

@[simp]
theorem map_apply {T : Type*} [Fintype T] [DecidableEq T] (f : S → T) (μ : RatDist S) (t : T) :
    μ.map f t = ∑ s ∈ Finset.univ.filter (fun s => f s = t), μ s := (rfl)

theorem mem_support_map_iff {T : Type*} [Fintype T] [DecidableEq T] (f : S → T)
    (μ : RatDist S) (t : T) :
    t ∈ (μ.map f).support ↔ ∃ s ∈ μ.support, f s = t := by
  rw [mem_support_iff, map_apply]
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : ∑ s ∈ Finset.univ.filter (fun s => f s = t), μ s = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      have hft : f s = t := (Finset.mem_filter.mp hs).2
      have hns : s ∉ μ.support := fun hmem => hnone s hmem hft
      exact apply_eq_zero_of_notMem_support hns
    linarith
  · rintro ⟨s, hs, hft⟩
    have hmem : s ∈ Finset.univ.filter (fun x => f x = t) := by simp [hft]
    have hle : μ s ≤ ∑ x ∈ Finset.univ.filter (fun x => f x = t), μ x :=
      Finset.single_le_sum (fun x _ => μ.nonneg x) hmem
    have hpos : 0 < μ s := (mem_support_iff μ s).mp hs
    linarith

/-- Real-valued expectation `∑ s, μ(s) * v(s)`. -/
def expect (μ : RatDist S) (v : S → ℝ) : ℝ :=
  ∑ s, (μ s : ℝ) * v s

theorem expect_eq_sum (μ : RatDist S) (v : S → ℝ) :
    μ.expect v = ∑ s, (μ s : ℝ) * v s := (rfl)

theorem expect_sub (μ : RatDist S) (v w : S → ℝ) :
    μ.expect (fun s => v s - w s) = μ.expect v - μ.expect w := by
  unfold expect
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => by ring

theorem expect_lt_const_of_lt (μ : RatDist S) {v : S → ℝ} {c : ℝ}
    (hle : ∀ s ∈ μ.support, v s ≤ c) {s₀ : S} (hs₀ : s₀ ∈ μ.support) (hlt : v s₀ < c) :
    μ.expect v < c := by
  have h1 : μ.expect v = ∑ s ∈ μ.support, (μ s : ℝ) * v s := by
    unfold expect
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
    rw [apply_eq_zero_of_notMem_support hs]
    simp
  have hc : c = ∑ s ∈ μ.support, (μ s : ℝ) * c := by
    rw [← Finset.sum_mul]
    have hsum : (∑ s ∈ μ.support, (μ s : ℝ)) = 1 := by exact_mod_cast μ.sum_support_eq_one
    rw [hsum, one_mul]
  rw [h1, hc]
  refine Finset.sum_lt_sum (fun s hs =>
    mul_le_mul_of_nonneg_left (hle s hs) (by exact_mod_cast μ.nonneg s))
    ⟨s₀, hs₀, mul_lt_mul_of_pos_left hlt (by exact_mod_cast (mem_support_iff μ s₀).mp hs₀)⟩

theorem expect_eq_sum_support (μ : RatDist S) (v : S → ℝ) :
    μ.expect v = ∑ s ∈ μ.support, (μ s : ℝ) * v s := by
  unfold expect
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
  rw [apply_eq_zero_of_notMem_support hs]
  simp

@[gcongr]
theorem expect_mono (μ : RatDist S) {v w : S → ℝ} (h : ∀ s, v s ≤ w s) :
    μ.expect v ≤ μ.expect w := by
  unfold expect
  refine Finset.sum_le_sum fun s _ => ?_
  have hμ : (0 : ℝ) ≤ (μ s : ℝ) := by exact_mod_cast μ.nonneg s
  exact mul_le_mul_of_nonneg_left (h s) hμ

theorem expect_const (μ : RatDist S) (c : ℝ) : μ.expect (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul]
  have hsum : (∑ s : S, (μ s : ℝ)) = 1 := by exact_mod_cast μ.sum_eq_one
  rw [hsum, one_mul]

theorem expect_nonneg (μ : RatDist S) {v : S → ℝ} (h : ∀ s, 0 ≤ v s) :
    0 ≤ μ.expect v := by
  calc
    (0 : ℝ) = μ.expect (fun _ => 0) := (μ.expect_const 0).symm
    _ ≤ μ.expect v := μ.expect_mono h

theorem expect_le_const (μ : RatDist S) {v : S → ℝ} {c : ℝ} (h : ∀ s, v s ≤ c) :
    μ.expect v ≤ c := by
  calc
    μ.expect v ≤ μ.expect (fun _ => c) := μ.expect_mono h
    _ = c := μ.expect_const c

@[simp]
theorem expect_dirac [DecidableEq S] (s₀ : S) (v : S → ℝ) :
    (dirac s₀).expect v = v s₀ := by
  unfold expect
  simp [dirac_apply, apply_ite]

theorem expect_map {T : Type*} [Fintype T] [DecidableEq T] (f : S → T)
    (μ : RatDist S) (v : T → ℝ) :
    (μ.map f).expect v = μ.expect (fun s => v (f s)) := by
  unfold expect
  simp only [map_apply, Rat.cast_sum, Finset.sum_mul]
  have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := f) (fun _ _ => Finset.mem_univ _) (fun s => (μ s : ℝ) * v (f s))
  rw [← h]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s hs => ?_
  rw [(Finset.mem_filter.mp hs).2]

/-- Embedding of a rational probability distribution into Mathlib's `PMF`. -/
noncomputable def toPMF (μ : RatDist S) : PMF S :=
  PMF.ofFintype (fun s => ENNReal.ofReal (μ s : ℝ)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => by exact_mod_cast μ.nonneg s)]
    have hsum : (∑ s : S, (μ s : ℝ)) = 1 := by exact_mod_cast μ.sum_eq_one
    rw [hsum, ENNReal.ofReal_one]

@[simp]
theorem toPMF_apply (μ : RatDist S) (s : S) :
    μ.toPMF s = ENNReal.ofReal (μ s : ℝ) := (rfl)

theorem toPMF_apply_toReal (μ : RatDist S) (s : S) :
    (μ.toPMF s).toReal = (μ s : ℝ) := by
  rw [toPMF_apply, ENNReal.toReal_ofReal]
  exact_mod_cast μ.nonneg s

theorem support_toPMF (μ : RatDist S) : μ.toPMF.support = (μ.support : Set S) := by
  ext s
  rw [PMF.mem_support_iff, toPMF_apply, Finset.mem_coe, mem_support_iff]
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact_mod_cast Iff.rfl

@[simp]
theorem toPMF_dirac [DecidableEq S] (s₀ : S) : (dirac s₀).toPMF = PMF.pure s₀ := by
  ext s
  simp only [toPMF_apply, dirac_apply, PMF.pure_apply]
  split_ifs <;> simp

end RatDist

/-- A finite Markov decision process (MDP) `M = ⟨S, s_I, T⟩` with rational transition distributions
(`def:MDP`, `main.tex:247-255`). -/
@[ext]
structure MDP (S : Type*) [Fintype S] where
  /-- Initial state `s_I ∈ S`. -/
  init : S
  /-- Finite, non-empty set of rational probability transitions `T(s)` from each state. -/
  trans : S → Finset (RatDist S)
  /-- Every state has at least one available transition. -/
  trans_nonempty : ∀ s, (trans s).Nonempty

/-- Optimization direction (`max` or `min`) in probabilistic reachability (`main.tex:63-65`). -/
inductive OptDir
  | max
  | min
  deriving DecidableEq, Repr

namespace MDP

variable {S : Type*} [Fintype S]

/-- An MDP is a discrete-time Markov chain (DTMC) if `|T(s)| = 1` for every state
(`main.tex:258`). -/
def IsDTMC (M : MDP S) : Prop :=
  ∀ s, (M.trans s).card = 1

theorem isDTMC_iff (M : MDP S) : M.IsDTMC ↔ ∀ s, (M.trans s).card = 1 := by rfl

/-- Total number of transitions `∑ s, |T(s)|`. -/
def transitionCount (M : MDP S) : ℕ :=
  ∑ s, (M.trans s).card

theorem transitionCount_eq_sum (M : MDP S) : M.transitionCount = ∑ s, (M.trans s).card := by rfl

/-- Total number of branches `∑ s, ∑ μ ∈ T(s), |spt(μ)|` (`main.tex:257, 308`). -/
def branchCount (M : MDP S) : ℕ :=
  ∑ s, ∑ μ ∈ M.trans s, μ.support.card

theorem branchCount_eq_sum (M : MDP S) :
    M.branchCount = ∑ s, ∑ μ ∈ M.trans s, μ.support.card := by rfl

/-- A state `s` is absorbing if its sole transition is the self-loop `δ_s` (`main.tex:350`). -/
def IsAbsorbing [DecidableEq S] (M : MDP S) (s : S) : Prop :=
  M.trans s = {RatDist.dirac s}

theorem isAbsorbing_iff [DecidableEq S] (M : MDP S) (s : S) :
    M.IsAbsorbing s ↔ M.trans s = {RatDist.dirac s} := by rfl

/-- All states in a goal set `G` are absorbing (`main.tex:350`). -/
def AllAbsorbing [DecidableEq S] (M : MDP S) (G : Finset S) : Prop :=
  ∀ g ∈ G, M.IsAbsorbing g

theorem allAbsorbing_trans [DecidableEq S] {M : MDP S} {G : Finset S}
    (h : M.AllAbsorbing G) {g : S} (hg : g ∈ G) : M.trans g = {RatDist.dirac g} :=
  h g hg

theorem transitionCount_of_isDTMC {M : MDP S} (h : M.IsDTMC) :
    M.transitionCount = Fintype.card S := by
  unfold transitionCount
  have hcard : ∀ s, (M.trans s).card = 1 := h
  simp [hcard, Finset.card_univ]

/-- A finite path `s_0 μ_0 s_1 … μ_{n-1} s_n` in an MDP (`main.tex:321-326`). -/
structure FinitePath (M : MDP S) where
  /-- Number of transition steps `n = |π_fin|`. -/
  length : ℕ
  /-- Sequence of visited states `s_0, …, s_n`. -/
  states : Fin (length + 1) → S
  /-- Transition chosen at each step `μ_0, …, μ_{n-1}`. -/
  actions : Fin length → RatDist S
  /-- Each chosen transition is enabled at the current state. -/
  action_mem : ∀ i, actions i ∈ M.trans (states i.castSucc)
  /-- Each step moves to a successor in the support of the chosen transition. -/
  branch_pos : ∀ i, 0 < actions i (states i.succ)

namespace FinitePath

/-- Starting state `s_0` of a finite path. -/
def start {M : MDP S} (π : M.FinitePath) : S := π.states 0

/-- Final state `last(π_fin) = s_n` of a finite path (`main.tex:325`). -/
def last {M : MDP S} (π : M.FinitePath) : S := π.states (Fin.last π.length)

/-- State membership `s ∈ π_fin` (`main.tex:328`). -/
def mem {M : MDP S} (s : S) (π : M.FinitePath) : Prop := ∃ i, π.states i = s

end FinitePath

/-- Set `Π_fin(s)` of all finite paths starting in `s` (`main.tex:326`). -/
def finitePathsFrom (M : MDP S) (s : S) : Set M.FinitePath :=
  {π | π.start = s}

/-- An infinite path `s_0 μ_0 s_1 μ_1 …` in an MDP (`main.tex:327-328`). -/
structure InfPath (M : MDP S) where
  /-- Infinite sequence of visited states. -/
  states : ℕ → S
  /-- Transition chosen at each step. -/
  actions : ℕ → RatDist S
  /-- Each chosen transition is enabled at the current state. -/
  action_mem : ∀ i, actions i ∈ M.trans (states i)
  /-- Each step moves to a successor with positive probability. -/
  branch_pos : ∀ i, 0 < actions i (states (i + 1))

namespace InfPath

/-- Starting state `s_0` of an infinite path. -/
def start {M : MDP S} (π : M.InfPath) : S := π.states 0

/-- State membership `s ∈ π` (`main.tex:328`). -/
def mem {M : MDP S} (s : S) (π : M.InfPath) : Prop := ∃ i, π.states i = s

end InfPath

/-- Set `Π(s)` of all infinite paths starting in `s` (`main.tex:327`). -/
def infPathsFrom (M : MDP S) (s : S) : Set M.InfPath :=
  {π | π.start = s}

/-- A memoryless deterministic scheduler `σ : S → Dist_ℚ(S)` selecting `σ(s) ∈ T(s)` for every
state `s ∈ S` (`def:Scheduler`, `main.tex:334-338`). -/
@[ext]
structure Scheduler (M : MDP S) where
  /-- Transition chosen in each state. -/
  choose : S → RatDist S
  /-- The chosen transition is enabled in `M`. -/
  choose_mem : ∀ s, choose s ∈ M.trans s

namespace Scheduler

instance {M : MDP S} : DFunLike M.Scheduler S (fun _ => RatDist S) where
  coe := Scheduler.choose
  coe_injective := fun _ _ h => Scheduler.ext h

@[simp]
theorem coe_mk {M : MDP S} (f : S → RatDist S) (hf : ∀ s, f s ∈ M.trans s) :
    ⇑(Scheduler.mk f hf) = f := (rfl)

theorem mem_trans {M : MDP S} (σ : M.Scheduler) (s : S) : σ s ∈ M.trans s :=
  σ.choose_mem s

instance {M : MDP S} : Nonempty M.Scheduler :=
  ⟨⟨fun s => (M.trans_nonempty s).choose, fun s => (M.trans_nonempty s).choose_spec⟩⟩

/-- Equivalence between `M.Scheduler` and dependent functions into `M.trans s`. -/
def equivPi {M : MDP S} : M.Scheduler ≃ ∀ s : S, {μ : RatDist S // μ ∈ M.trans s} where
  toFun σ s := ⟨σ s, σ.choose_mem s⟩
  invFun f := ⟨fun s => (f s).1, fun s => (f s).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance {M : MDP S} : Fintype M.Scheduler := by
  classical
  exact Fintype.ofEquiv (∀ s : S, {μ : RatDist S // μ ∈ M.trans s}) equivPi.symm

end Scheduler

/-- DTMC `M|_σ` induced by a scheduler `σ` on `M` (`main.tex:341`). -/
def inducedDTMC (M : MDP S) (σ : M.Scheduler) : MDP S where
  init := M.init
  trans s := {σ s}
  trans_nonempty s := Finset.singleton_nonempty (σ s)

theorem inducedDTMC_isDTMC (M : MDP S) (σ : M.Scheduler) : (M.inducedDTMC σ).IsDTMC :=
  fun s => by
    rw [show (M.inducedDTMC σ).trans s = {σ s} from rfl, Finset.card_singleton]

/-- Discrete-time Markov chain (`Cslib.Probability.MarkovChain`) induced by a scheduler `σ`. -/
noncomputable def inducedMarkovChain (M : MDP S) (σ : M.Scheduler) :
    Cslib.Probability.MarkovChain S where
  step s := (σ s).toPMF

@[simp]
theorem inducedMarkovChain_apply (M : MDP S) (σ : M.Scheduler) (s : S) :
    M.inducedMarkovChain σ s = (σ s).toPMF := by rfl

/-- Transition kernel induced by a scheduler `σ` on a discrete measurable state space. -/
noncomputable def schedKernel [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : MDP S) (σ : M.Scheduler) : ProbabilityTheory.Kernel S S :=
  ProbabilityTheory.Kernel.ofPMF (fun s => (σ s).toPMF)

theorem schedKernel_apply_singleton [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : MDP S) (σ : M.Scheduler) (s s' : S) :
    M.schedKernel σ s {s'} = (σ s).toPMF s' := by
  rw [show M.schedKernel σ = ProbabilityTheory.Kernel.ofPMF (fun u => (σ u).toPMF) from rfl]
  exact ProbabilityTheory.Kernel.ofPMF_apply_singleton _ s s'

instance [MeasurableSpace S] [DiscreteMeasurableSpace S] (M : MDP S) (σ : M.Scheduler) :
    ProbabilityTheory.IsMarkovKernel (M.schedKernel σ) := by
  unfold schedKernel
  infer_instance

/-- Cylinder-set probability measure `ℙ_σ^{M, s}` on infinite paths `ℕ → S` starting at `s`
(`main.tex:342`), built via `TauCeti.Probability.markovChainLaw`. -/
noncomputable def pathMeasure [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : MDP S) (σ : M.Scheduler) (s : S) : MeasureTheory.Measure (ℕ → S) :=
  TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac s) (M.schedKernel σ)

theorem pathMeasure_eq_markovChainLaw [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : MDP S) (σ : M.Scheduler) (s : S) :
    M.pathMeasure σ s =
      TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac s) (M.schedKernel σ) :=
  by rfl

instance [MeasurableSpace S] [DiscreteMeasurableSpace S] (M : MDP S) (σ : M.Scheduler) (s : S) :
    MeasureTheory.IsProbabilityMeasure (M.pathMeasure σ s) := by
  unfold pathMeasure
  infer_instance

/-- Event `◇ G = {π : ℕ → S | ∃ i, π i ∈ G}` of eventually reaching a set of goal states `G`
(`main.tex:345-348`). -/
def reachEvent (G : Set S) : Set (ℕ → S) :=
  {π | ∃ i, π i ∈ G}

/-- Bounded-horizon reachability event `{π : ℕ → S | ∃ i ≤ n, π i ∈ G}`. -/
def reachWithin (G : Set S) (n : ℕ) : Set (ℕ → S) :=
  {π | ∃ i ≤ n, π i ∈ G}

omit [Fintype S] in
theorem mem_reachEvent_iff (G : Set S) (π : ℕ → S) :
    π ∈ reachEvent G ↔ ∃ i, π i ∈ G := (Iff.rfl)

omit [Fintype S] in
theorem mem_reachWithin_iff (G : Set S) (n : ℕ) (π : ℕ → S) :
    π ∈ reachWithin G n ↔ ∃ i ≤ n, π i ∈ G := (Iff.rfl)

omit [Fintype S] in
theorem reachEvent_eq_iUnion_reachWithin (G : Set S) :
    reachEvent G = ⋃ n : ℕ, reachWithin G n := by
  ext π
  simp only [reachEvent, reachWithin, Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, i, le_rfl, hi⟩, fun ⟨_, i, _, hi⟩ => ⟨i, hi⟩⟩

omit [Fintype S] in
theorem monotone_reachWithin (G : Set S) : Monotone (reachWithin G) := by
  intro m n hmn π ⟨i, hi, hG⟩
  exact ⟨i, le_trans hi hmn, hG⟩

omit [Fintype S] in
theorem measurableSet_reachWithin [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (G : Set S) (n : ℕ) : MeasurableSet (reachWithin G n) := by
  have h : reachWithin G n = ⋃ i ∈ Finset.range (n + 1), (fun π : ℕ → S => π i) ⁻¹' G := by
    ext π
    simp [reachWithin]
  rw [h]
  refine Finset.measurableSet_biUnion _ fun i _ => ?_
  exact (MeasurableSet.of_discrete).preimage (measurable_pi_apply i)

omit [Fintype S] in
theorem measurableSet_reachEvent [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (G : Set S) : MeasurableSet (reachEvent G) := by
  rw [reachEvent_eq_iUnion_reachWithin]
  exact MeasurableSet.iUnion (measurableSet_reachWithin G)

/-- Extended-real reachability probability `ℙ_σ^{M, s}(◇ G)` under scheduler `σ`, evaluated
using the discrete measurable space `⊤` on the finite state space `S`. -/
noncomputable def schedReachProbENN (M : MDP S) (σ : M.Scheduler) (G : Finset S) (s : S) : ℝ≥0∞ :=
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ => trivial⟩
  M.pathMeasure σ s (reachEvent (G : Set S))

/-- Real-valued reachability probability `ℙ_σ^{M, s}(◇ G)` under scheduler `σ`. -/
noncomputable def schedReachProb (M : MDP S) (σ : M.Scheduler) (G : Finset S) (s : S) : ℝ :=
  (M.schedReachProbENN σ G s).toReal

theorem schedReachProb_eq_toReal (M : MDP S) (σ : M.Scheduler) (G : Finset S) (s : S) :
    M.schedReachProb σ G s = (M.schedReachProbENN σ G s).toReal := by rfl

theorem schedReachProbENN_eq_pathMeasure [mS : MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : MDP S) (σ : M.Scheduler) (G : Finset S) (s : S) :
    M.schedReachProbENN σ G s = M.pathMeasure σ s (reachEvent (G : Set S)) := by
  change (let _ : MeasurableSpace S := ⊤
    have _ : DiscreteMeasurableSpace S := ⟨fun _ => trivial⟩
    M.pathMeasure σ s (reachEvent (G : Set S))) = _
  have hm : mS = ⊤ := by
    ext A
    simp [MeasurableSet.of_discrete]
  subst hm
  rfl

theorem schedReachProbENN_le_one (M : MDP S) (σ : M.Scheduler) (G : Finset S) (s : S) :
    M.schedReachProbENN σ G s ≤ 1 := by
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ => trivial⟩
  exact MeasureTheory.prob_le_one

theorem schedReachProbENN_ne_top (M : MDP S) (σ : M.Scheduler) (G : Finset S) (s : S) :
    M.schedReachProbENN σ G s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (M.schedReachProbENN_le_one σ G s)

theorem schedReachProb_nonneg (M : MDP S) (σ : M.Scheduler) (G : Finset S) (s : S) :
    0 ≤ M.schedReachProb σ G s :=
  @ENNReal.toReal_nonneg (M.schedReachProbENN σ G s)

theorem schedReachProb_le_one (M : MDP S) (σ : M.Scheduler) (G : Finset S) (s : S) :
    M.schedReachProb σ G s ≤ 1 := by
  unfold schedReachProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using M.schedReachProbENN_le_one σ G s)

theorem ofReal_schedReachProb (M : MDP S) (σ : M.Scheduler) (G : Finset S) (s : S) :
    ENNReal.ofReal (M.schedReachProb σ G s) = M.schedReachProbENN σ G s :=
  ENNReal.ofReal_toReal (M.schedReachProbENN_ne_top σ G s)

/-- `M.schedReachProb σ G s` agrees with `M.pathMeasure σ s (reachEvent G)` for any
`DiscreteMeasurableSpace S` instance. -/
theorem schedReachProb_eq_pathMeasure [mS : MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : MDP S) (σ : M.Scheduler) (G : Finset S) (s : S) :
    ENNReal.ofReal (M.schedReachProb σ G s) = M.pathMeasure σ s (reachEvent (G : Set S)) := by
  rw [M.ofReal_schedReachProb σ G s]
  unfold schedReachProbENN
  have hm : mS = ⊤ := by
    ext A
    simp [MeasurableSet.of_discrete]
  subst hm
  rfl

/-- Maximum probability of reaching `G` from `s`:
`P_max^{M, s}(◇ G) = sup_{σ ∈ 𝔖(M)} ℙ_σ^{M, s}(◇ G)` (`main.tex:344-348`). -/
noncomputable def maxReachProb (M : MDP S) (G : Finset S) (s : S) : ℝ :=
  ⨆ σ : M.Scheduler, M.schedReachProb σ G s

/-- Minimum probability of reaching `G` from `s`:
`P_min^{M, s}(◇ G) = inf_{σ ∈ 𝔖(M)} ℙ_σ^{M, s}(◇ G)` (`main.tex:344-348`). -/
noncomputable def minReachProb (M : MDP S) (G : Finset S) (s : S) : ℝ :=
  ⨅ σ : M.Scheduler, M.schedReachProb σ G s

/-- Optimal (`max` or `min`) reachability probability `P_opt^{M, s}(◇ G)` (`main.tex:385`). -/
noncomputable def optReachProb (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) : ℝ :=
  match opt with
  | .max => M.maxReachProb G s
  | .min => M.minReachProb G s

@[simp]
theorem optReachProb_max (M : MDP S) (G : Finset S) (s : S) :
    M.optReachProb G .max s = M.maxReachProb G s := by rfl

@[simp]
theorem optReachProb_min (M : MDP S) (G : Finset S) (s : S) :
    M.optReachProb G .min s = M.minReachProb G s := by rfl

theorem optReachProb_max_eq (M : MDP S) (G : Finset S) :
    M.optReachProb G .max = M.maxReachProb G :=
  funext (M.optReachProb_max G)

theorem optReachProb_min_eq (M : MDP S) (G : Finset S) :
    M.optReachProb G .min = M.minReachProb G :=
  funext (M.optReachProb_min G)

theorem bddAbove_schedReachProb (M : MDP S) (G : Finset S) (s : S) :
    BddAbove (Set.range fun σ : M.Scheduler => M.schedReachProb σ G s) :=
  ⟨1, by rintro _ ⟨σ, rfl⟩; exact M.schedReachProb_le_one σ G s⟩

theorem bddBelow_schedReachProb (M : MDP S) (G : Finset S) (s : S) :
    BddBelow (Set.range fun σ : M.Scheduler => M.schedReachProb σ G s) :=
  ⟨0, by rintro _ ⟨σ, rfl⟩; exact M.schedReachProb_nonneg σ G s⟩

theorem schedReachProb_le_maxReachProb (M : MDP S) (σ : M.Scheduler) (G : Finset S) (s : S) :
    M.schedReachProb σ G s ≤ M.maxReachProb G s :=
  le_ciSup (M.bddAbove_schedReachProb G s) σ

theorem minReachProb_le_schedReachProb (M : MDP S) (σ : M.Scheduler) (G : Finset S) (s : S) :
    M.minReachProb G s ≤ M.schedReachProb σ G s :=
  ciInf_le (M.bddBelow_schedReachProb G s) σ

theorem maxReachProb_le_iff (M : MDP S) (G : Finset S) (s : S) (c : ℝ) :
    M.maxReachProb G s ≤ c ↔ ∀ σ : M.Scheduler, M.schedReachProb σ G s ≤ c := by
  unfold maxReachProb
  exact ciSup_le_iff (M.bddAbove_schedReachProb G s)

theorem le_minReachProb_iff (M : MDP S) (G : Finset S) (s : S) (c : ℝ) :
    c ≤ M.minReachProb G s ↔ ∀ σ : M.Scheduler, c ≤ M.schedReachProb σ G s := by
  unfold minReachProb
  exact le_ciInf_iff (M.bddBelow_schedReachProb G s)

theorem exists_scheduler_eq_maxReachProb_at (M : MDP S) (G : Finset S) (s : S) :
    ∃ σ : M.Scheduler, M.schedReachProb σ G s = M.maxReachProb G s := by
  classical
  obtain ⟨σ, _, hσ⟩ := Finset.exists_max_image (Finset.univ : Finset M.Scheduler)
    (fun σ => M.schedReachProb σ G s) Finset.univ_nonempty
  refine ⟨σ, le_antisymm (M.schedReachProb_le_maxReachProb σ G s) ?_⟩
  exact (M.maxReachProb_le_iff G s _).mpr fun τ => hσ τ (Finset.mem_univ τ)

theorem exists_scheduler_eq_minReachProb_at (M : MDP S) (G : Finset S) (s : S) :
    ∃ σ : M.Scheduler, M.schedReachProb σ G s = M.minReachProb G s := by
  classical
  obtain ⟨σ, _, hσ⟩ := Finset.exists_min_image (Finset.univ : Finset M.Scheduler)
    (fun σ => M.schedReachProb σ G s) Finset.univ_nonempty
  refine ⟨σ, le_antisymm ?_ (M.minReachProb_le_schedReachProb σ G s)⟩
  exact (M.le_minReachProb_iff G s _).mpr fun τ => hσ τ (Finset.mem_univ τ)

theorem maxReachProb_nonneg (M : MDP S) (G : Finset S) (s : S) :
    0 ≤ M.maxReachProb G s := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty M.Scheduler)
  exact le_trans (M.schedReachProb_nonneg σ G s) (M.schedReachProb_le_maxReachProb σ G s)

theorem maxReachProb_le_one (M : MDP S) (G : Finset S) (s : S) :
    M.maxReachProb G s ≤ 1 :=
  (M.maxReachProb_le_iff G s 1).mpr fun σ => M.schedReachProb_le_one σ G s

theorem minReachProb_nonneg (M : MDP S) (G : Finset S) (s : S) :
    0 ≤ M.minReachProb G s :=
  (M.le_minReachProb_iff G s 0).mpr fun σ => M.schedReachProb_nonneg σ G s

theorem minReachProb_le_one (M : MDP S) (G : Finset S) (s : S) :
    M.minReachProb G s ≤ 1 := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty M.Scheduler)
  exact le_trans (M.minReachProb_le_schedReachProb σ G s) (M.schedReachProb_le_one σ G s)

theorem optReachProb_nonneg (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) :
    0 ≤ M.optReachProb G opt s := by
  cases opt
  · exact M.maxReachProb_nonneg G s
  · exact M.minReachProb_nonneg G s

theorem optReachProb_le_one (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) :
    M.optReachProb G opt s ≤ 1 := by
  cases opt
  · exact M.maxReachProb_le_one G s
  · exact M.minReachProb_le_one G s

theorem minReachProb_le_maxReachProb (M : MDP S) (G : Finset S) (s : S) :
    M.minReachProb G s ≤ M.maxReachProb G s := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty M.Scheduler)
  exact le_trans (M.minReachProb_le_schedReachProb σ G s) (M.schedReachProb_le_maxReachProb σ G s)

/-- On a DTMC, all schedulers coincide, so `P_max = P_min = ℙ_σ`. -/
theorem scheduler_unique_of_isDTMC {M : MDP S} (h : M.IsDTMC) (σ τ : M.Scheduler) :
    σ = τ := by
  apply Scheduler.ext
  funext s
  obtain ⟨μ, hμ⟩ := Finset.card_eq_one.mp (h s)
  have h1 : σ s = μ := Finset.mem_singleton.mp (hμ ▸ σ.choose_mem s)
  have h2 : τ s = μ := Finset.mem_singleton.mp (hμ ▸ τ.choose_mem s)
  exact h1.trans h2.symm

theorem maxReachProb_eq_schedReachProb_of_isDTMC {M : MDP S} (h : M.IsDTMC)
    (σ : M.Scheduler) (G : Finset S) (s : S) :
    M.maxReachProb G s = M.schedReachProb σ G s := by
  apply le_antisymm
  · exact (M.maxReachProb_le_iff G s _).mpr fun τ => by
      rw [M.scheduler_unique_of_isDTMC h τ σ]
  · exact M.schedReachProb_le_maxReachProb σ G s

theorem minReachProb_eq_schedReachProb_of_isDTMC {M : MDP S} (h : M.IsDTMC)
    (σ : M.Scheduler) (G : Finset S) (s : S) :
    M.minReachProb G s = M.schedReachProb σ G s := by
  apply le_antisymm
  · exact M.minReachProb_le_schedReachProb σ G s
  · exact (M.le_minReachProb_iff G s _).mpr fun τ => by
      rw [M.scheduler_unique_of_isDTMC h τ σ]

theorem maxReachProb_eq_minReachProb_of_isDTMC {M : MDP S} (h : M.IsDTMC)
    (G : Finset S) (s : S) :
    M.maxReachProb G s = M.minReachProb G s := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty M.Scheduler)
  rw [M.maxReachProb_eq_schedReachProb_of_isDTMC h σ G s,
    M.minReachProb_eq_schedReachProb_of_isDTMC h σ G s]

/-- Directed graph induced by a sub-MDP `(S', T')`: an edge `(u, v)` exists iff some `μ ∈ T'(u)`
assigns positive probability to `v` (`def:MEC`, `main.tex:354`). -/
def subMDPDigraph (S' : Finset S) (T' : S → Finset (RatDist S)) : Digraph S' where
  Adj u v := ∃ μ ∈ T' u.1, 0 < μ v.1

theorem subMDPDigraph_adj_iff (S' : Finset S) (T' : S → Finset (RatDist S)) (u v : S') :
    (subMDPDigraph S' T').Adj u v ↔ ∃ μ ∈ T' u.1, 0 < μ v.1 := (Iff.rfl)

/-- Strong connectivity of a directed graph: every vertex reaches every vertex along directed
edges. -/
def IsStronglyConnected {V : Type*} (G : Digraph V) : Prop :=
  ∀ u v : V, Relation.ReflTransGen G.Adj u v

theorem isStronglyConnected_iff {V : Type*} (G : Digraph V) :
    IsStronglyConnected G ↔ ∀ u v : V, Relation.ReflTransGen G.Adj u v := (Iff.rfl)

/-- An end component `(S', T')` of an MDP `M` (`def:MEC`, `main.tex:352-355`): a non-empty,
closed, strongly connected sub-MDP (with `T'(s) = ∅` outside `S'` for extensionality). -/
@[ext]
structure EndComponent (M : MDP S) where
  /-- State set `S' ⊆ S`. -/
  states : Finset S
  /-- Sub-transition function `T'(s) ⊆ T(s)`. -/
  trans : S → Finset (RatDist S)
  /-- `S'` is non-empty. -/
  states_nonempty : states.Nonempty
  /-- `T'(s) ⊆ T(s)` for all `s`. -/
  trans_subset : ∀ s, trans s ⊆ M.trans s
  /-- `T'(s)` is non-empty for every `s ∈ S'`. -/
  trans_nonempty : ∀ s ∈ states, (trans s).Nonempty
  /-- `T'(s) = ∅` outside `S'`. -/
  trans_empty_of_notMem : ∀ s ∉ states, trans s = ∅
  /-- Closure: every branch of every `μ ∈ T'(s)` stays inside `S'`. -/
  closed : ∀ s ∈ states, ∀ μ ∈ trans s, μ.support ⊆ states
  /-- The underlying directed graph on `S'` is strongly connected. -/
  stronglyConnected : IsStronglyConnected (subMDPDigraph states trans)

instance {M : MDP S} : PartialOrder M.EndComponent where
  le E₁ E₂ := E₁.states ⊆ E₂.states ∧ ∀ s, E₁.trans s ⊆ E₂.trans s
  le_refl E := ⟨Finset.Subset.refl _, fun _ => Finset.Subset.refl _⟩
  le_trans _ _ _ h₁ h₂ := ⟨Finset.Subset.trans h₁.1 h₂.1,
    fun s => Finset.Subset.trans (h₁.2 s) (h₂.2 s)⟩
  le_antisymm E₁ E₂ h₁ h₂ :=
    EndComponent.ext (Finset.Subset.antisymm h₁.1 h₂.1)
      (funext fun s => Finset.Subset.antisymm (h₁.2 s) (h₂.2 s))

/-- A maximal end component (MEC) of `M` (`def:MEC`, `main.tex:352-355`). -/
def IsMEC (M : MDP S) (E : M.EndComponent) : Prop :=
  ∀ E' : M.EndComponent, E ≤ E' → E' ≤ E

theorem isMEC_iff (M : MDP S) (E : M.EndComponent) :
    M.IsMEC E ↔ ∀ E' : M.EndComponent, E ≤ E' → E' ≤ E := by rfl

end MDP

end Papers.arxiv_2110_08785
