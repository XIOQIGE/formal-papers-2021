module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Corrente, "Translation of Quantum
   Circuits into Quantum Turing Machines for Deutsch and Deutsch-Jozsa Problems",
   arXiv:2101.02203, https://arxiv.org/abs/2101.02203, DOI:
   https://doi.org/10.32604/jqc.2020.014586. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BiTape
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Turing Machines

This module formalizes the Quantum Turing Machine (QTM) computational model from Section 6 of
Giuseppe Corrente, *Translation of Quantum Circuits into Quantum Turing Machines for Deutsch and
Deutsch-Jozsa Problems* (`arXiv:2101.02203`):

- **Machine definition (`QTM`, `HeadMove`):** A tuple `(Q, Σ, Γ, δ, q₀, □, F)` over a finite
  state set `Q` and tape alphabet `Γ = Option Symbol` (where `none` is the blank symbol `□`), with
  head moves `HeadMove` (`L`, `N`, `R`) mapped to `Option Turing.Dir` (`Cslib.Turing.BiTape`) and
  transition amplitudes `δ : Γ × Q × Γ × Q × {L, N, R} → ℂ_{[0,1]}`.
- **Configurations and linear superposition evolution (`Cfg`, `stepCfg`, `step`, `runSteps`):**
  Bi-infinite tape configurations built on `Cslib.Turing.BiTape Symbol`, linear evolution on
  finitely supported superpositions `Cfg Q Symbol →₀ ℂ`, and final-state superposition predicates.
- **Deterministic Turing Machine specialization (`ofDeterministic`):** Section 6 observation that
  restricting `δ` to `{0, 1}` with a unique outgoing rule recovers deterministic single-tape
  evolution.
- **Normalization (Eq. 5) and unitarity (`SatisfiesNormalization`, `IsStationaryUnitary`):**
  Every stationary QTM whose single-cell transition matrix lies in
  `Matrix.unitaryGroup (Q × Option Symbol) ℂ` satisfies Eq. (5) (`∑ |α_i|² = 1`) on every
  configuration of the full bi-infinite tape, preserves the `ℓ²` squared norm on all
  superpositions, is bijective on `Cfg Q Symbol →₀ ℂ`, and agrees with
  `Cslib.Quantum.unitaryEquiv` on the single-cell Hilbert space
  `EuclideanSpace ℂ (Q × Option Symbol)`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2101_02203

open Finset Matrix Cslib.Turing Cslib.Quantum

/-- Admitted head movements `{L, N, R}` of a Quantum Turing Machine (Section 6), where `stay`
(`N`) denotes no head movement. -/
inductive HeadMove : Type
  /-- Move the tape head one cell left (`L`). -/
  | left
  /-- Leave the tape head stationary (`N`). -/
  | stay
  /-- Move the tape head one cell right (`R`). -/
  | right
  deriving DecidableEq

instance : Fintype HeadMove where
  elems := {.left, .stay, .right}
  complete m := by cases m <;> simp

/-- Convert a QTM head move `{L, N, R}` to `Option Turing.Dir` for `Cslib.Turing.BiTape`. -/
def HeadMove.toOptionDir : HeadMove → Option Turing.Dir
  | .left => some Turing.Dir.left
  | .stay => none
  | .right => some Turing.Dir.right

/-- A **Quantum Turing Machine** `M = (Q, Σ, Γ, δ, q₀, □, F)` (Section 6), with finite internal
state set `Q`, finite non-blank symbol alphabet `Symbol` (so tape alphabet `Γ = Option Symbol`
with blank symbol `□ = none`), head moves `HeadMove` (`L`, `N`, `R`), and transition amplitudes
`δ` in the closed complex unit disk `ℂ_{[0,1]}`. -/
structure QTM (Q Symbol : Type*) [Fintype Q] [DecidableEq Q]
    [Fintype Symbol] [DecidableEq Symbol] where
  /-- Initial internal state `q₀ ∈ Q`. -/
  q₀ : Q
  /-- Set of final (accepting / halting) internal states `F ⊆ Q`. -/
  finalStates : Finset Q
  /-- Transition amplitude function `δ(a, q, a', q', m) ∈ ℂ_{[0,1]}` for reading `a` in state `q`,
  writing `a'`, entering state `q'`, and moving the head by `m`. -/
  δ : Option Symbol → Q → Option Symbol → Q → HeadMove → ℂ
  /-- Every transition amplitude has modulus at most `1`. -/
  norm_δ_le_one : ∀ a q a' q' m, ‖δ a q a' q' m‖ ≤ 1

/-- A configuration of a Quantum Turing Machine: an internal state `q ∈ Q` together with a
bi-infinite tape `Cslib.Turing.BiTape Symbol` (`w_L ∈ □^∞ Γ*`, head `h ∈ Γ`, `w_R ∈ Γ* □^∞`). -/
@[ext]
structure Cfg (Q Symbol : Type*) where
  /-- Current internal state. -/
  state : Q
  /-- Current bi-infinite tape contents and head symbol. -/
  tape : BiTape Symbol

/-- A single-cell configuration with state `q`, symbol `a` under the head, and blank tape
elsewhere. -/
def singleCellCfg {Q Symbol : Type*} (q : Q) (a : Option Symbol) : Cfg Q Symbol :=
  ⟨q, ⟨a, ∅, ∅⟩⟩

/-- Any configuration with blank left and right half-tapes equals `singleCellCfg`. -/
theorem cfg_eq_singleCellCfg {Q Symbol : Type*} {c : Cfg Q Symbol}
    (hl : c.tape.left = ∅) (hr : c.tape.right = ∅) :
    c = singleCellCfg c.state c.tape.head := by
  cases c with | mk cq ct =>
  cases ct with | mk ch cl cr =>
  dsimp at hl hr
  simp [singleCellCfg, hl, hr]

private theorem biTape_mk₁_nil {Symbol : Type*} :
    BiTape.mk₁ ([] : List Symbol) = ⟨none, ∅, ∅⟩ := rfl

private theorem biTape_write_head {Symbol : Type*} (t : BiTape Symbol) (a : Option Symbol) :
    (t.write a).head = a := rfl

private theorem biTape_write_left {Symbol : Type*} (t : BiTape Symbol) (a : Option Symbol) :
    (t.write a).left = t.left := rfl

private theorem biTape_write_right {Symbol : Type*} (t : BiTape Symbol) (a : Option Symbol) :
    (t.write a).right = t.right := rfl

private theorem biTape_write_mk {Symbol : Type*} (h a : Option Symbol) (l r : StackTape Symbol) :
    (BiTape.mk h l r).write a = ⟨a, l, r⟩ := rfl

/-- Distinct `(q, a)` pairs produce distinct single-cell configurations. -/
theorem singleCellCfg_injective {Q Symbol : Type*} :
    Function.Injective (fun p : Q × Option Symbol ↦ singleCellCfg p.1 p.2) := by
  intro ⟨q₁, a₁⟩ ⟨q₂, a₂⟩ h
  have h1 : q₁ = q₂ := congrArg Cfg.state h
  have h2 : a₁ = a₂ := congrArg (fun c ↦ c.tape.head) h
  subst h1; subst h2; rfl

/-- The squared `ℓ²` norm `∑_c |ψ(c)|²` of a finitely supported superposition of configurations. -/
noncomputable def normSq {Q Symbol : Type*} (ψ : Cfg Q Symbol →₀ ℂ) : ℝ :=
  ∑ c ∈ ψ.support, ‖ψ c‖ ^ 2

/-- The squared `ℓ²` norm is always nonnegative. -/
theorem normSq_nonneg {Q Symbol : Type*} (ψ : Cfg Q Symbol →₀ ℂ) : 0 ≤ normSq ψ :=
  sum_nonneg fun _ _ ↦ by positivity

/-- The squared `ℓ²` norm of a single-configuration superposition `α |c⟩` is `‖α‖²`. -/
theorem normSq_single {Q Symbol : Type*} (c : Cfg Q Symbol) (α : ℂ) :
    normSq (Finsupp.single c α) = ‖α‖ ^ 2 := by
  classical
  by_cases hα : α = 0
  · subst hα; simp [normSq]
  · simp [normSq, Finsupp.support_single c hα]

namespace QTM

section SingleCellEmb

variable {Q Symbol : Type*} [Fintype Q] [Fintype Symbol]

/-- Embed a state vector `ψ : EuclideanSpace ℂ (Q × Option Symbol)` into the finitely supported
superposition space `Cfg Q Symbol →₀ ℂ` on single-cell configurations (`left = ∅, right = ∅`). -/
noncomputable def singleCellEmb (ψ : EuclideanSpace ℂ (Q × Option Symbol)) :
    Cfg Q Symbol →₀ ℂ :=
  ∑ p : Q × Option Symbol, Finsupp.single (singleCellCfg p.1 p.2) (ψ.ofLp p)

/-- On a single-cell configuration `(q, a)`, `singleCellEmb ψ` recovers amplitude `ψ(q, a)`. -/
theorem singleCellEmb_apply_singleCellCfg (ψ : EuclideanSpace ℂ (Q × Option Symbol))
    (q : Q) (a : Option Symbol) :
    singleCellEmb ψ (singleCellCfg q a) = ψ.ofLp (q, a) := by
  classical
  simp only [singleCellEmb, Finset.sum_apply', Finsupp.single_apply]
  have heq (p : Q × Option Symbol) : singleCellCfg p.1 p.2 = singleCellCfg q a ↔ p = (q, a) :=
    ⟨fun h ↦ singleCellCfg_injective h, fun h ↦ by rw [h]⟩
  simp_rw [heq]
  simp

/-- `singleCellEmb ψ` vanishes on configurations whose non-head tape cells are non-blank. -/
theorem singleCellEmb_apply_of_ne_blank (ψ : EuclideanSpace ℂ (Q × Option Symbol))
    (c : Cfg Q Symbol) (h : ¬(c.tape.left = ∅ ∧ c.tape.right = ∅)) :
    singleCellEmb ψ c = 0 := by
  classical
  simp only [singleCellEmb, Finset.sum_apply', Finsupp.single_apply]
  refine sum_eq_zero fun p _ ↦ ?_
  have hne : singleCellCfg p.1 p.2 ≠ c := by
    intro heq
    apply h
    have hl : (∅ : StackTape Symbol) = c.tape.left := congrArg (fun x ↦ x.tape.left) heq
    have hr : (∅ : StackTape Symbol) = c.tape.right := congrArg (fun x ↦ x.tape.right) heq
    exact ⟨hl.symm, hr.symm⟩
  simp [hne]

/-- The single-cell embedding `singleCellEmb` is injective. -/
theorem singleCellEmb_injective :
    Function.Injective (singleCellEmb (Q := Q) (Symbol := Symbol)) := by
  intro ψ₁ ψ₂ h
  ext ⟨q, a⟩
  have h' := congrArg (fun f : Cfg Q Symbol →₀ ℂ ↦ f (singleCellCfg q a)) h
  simpa only [singleCellEmb_apply_singleCellCfg] using h'

/-- `singleCellEmb` maps a computational basis ket `|q, a⟩` to `Finsupp.single (singleCellCfg q a)
1`. -/
theorem singleCellEmb_ket [DecidableEq Q] [DecidableEq Symbol] (q : Q) (a : Option Symbol) :
    singleCellEmb (ket (q, a)) = Finsupp.single (singleCellCfg q a) 1 := by
  ext c
  by_cases h : c.tape.left = ∅ ∧ c.tape.right = ∅
  · have hc : c = singleCellCfg c.state c.tape.head := by
      cases c with | mk cq ct =>
      cases ct with | mk ch cl cr =>
      dsimp at h
      simp [singleCellCfg, h.1, h.2]
    rw [hc, singleCellEmb_apply_singleCellCfg]
    classical
    simp only [ket_apply, Finsupp.single_apply]
    have heq : (c.state, c.tape.head) = (q, a) ↔
        singleCellCfg q a = singleCellCfg c.state c.tape.head := by
      constructor
      · intro h'
        rcases Prod.mk.inj h' with ⟨h1, h2⟩
        simp [h1, h2]
      · intro h'
        exact (singleCellCfg_injective h').symm
    rw [if_congr heq rfl rfl]
  · rw [singleCellEmb_apply_of_ne_blank _ _ h]
    classical
    rw [Finsupp.single_apply, ite_eq_right]
    intro heq
    exfalso
    apply h
    have hl : (∅ : StackTape Symbol) = c.tape.left := congrArg (fun x ↦ x.tape.left) heq
    have hr : (∅ : StackTape Symbol) = c.tape.right := congrArg (fun x ↦ x.tape.right) heq
    exact ⟨hl.symm, hr.symm⟩

end SingleCellEmb

variable {Q Symbol : Type*} [Fintype Q] [DecidableEq Q] [Fintype Symbol] [DecidableEq Symbol]

/-- Initial configuration on an input word `w : List Symbol`. -/
def initCfg (M : QTM Q Symbol) (w : List Symbol) : Cfg Q Symbol :=
  ⟨M.q₀, BiTape.mk₁ w⟩

/-- Initial configuration on an all-blank tape `⟨q₀, □^∞, □^∞⟩`. -/
def initCfgBlank (M : QTM Q Symbol) : Cfg Q Symbol :=
  singleCellCfg M.q₀ none

/-- On the empty input word `[]`, `initCfg` equals `initCfgBlank`. -/
theorem initCfg_nil (M : QTM Q Symbol) : M.initCfg [] = M.initCfgBlank := by
  simp [initCfg, initCfgBlank, singleCellCfg, biTape_mk₁_nil]

/-- A configuration is final if its internal state belongs to `M.finalStates`. -/
def IsFinalCfg (M : QTM Q Symbol) (c : Cfg Q Symbol) : Prop :=
  c.state ∈ M.finalStates

/-- A superposition of configurations is final if every configuration in its support is in a
final state (Section 6). -/
def IsFinalSuperposition (M : QTM Q Symbol) (ψ : Cfg Q Symbol →₀ ℂ) : Prop :=
  ∀ c ∈ ψ.support, M.IsFinalCfg c

/-- Characterization of `IsFinalSuperposition`. -/
theorem isFinalSuperposition_iff (M : QTM Q Symbol) (ψ : Cfg Q Symbol →₀ ℂ) :
    M.IsFinalSuperposition ψ ↔ ∀ c ∈ ψ.support, M.IsFinalCfg c := by
  simp [IsFinalSuperposition]

/-- Successor configuration obtained from `c` by writing `a'`, entering state `q'`, and
moving `m`. -/
def nextCfg (c : Cfg Q Symbol) (a' : Option Symbol) (q' : Q) (m : HeadMove) : Cfg Q Symbol :=
  ⟨q', (c.tape.write a').optionMove m.toOptionDir⟩

/-- One-step quantum evolution of a single basis configuration `c` as a finitely supported
superposition of successor configurations. -/
noncomputable def stepCfg (M : QTM Q Symbol) (c : Cfg Q Symbol) : Cfg Q Symbol →₀ ℂ :=
  ∑ a' : Option Symbol, ∑ q' : Q, ∑ m : HeadMove,
    Finsupp.single (nextCfg c a' q' m) (M.δ c.tape.head c.state a' q' m)

/-- Transition amplitude `a(c₁, c₂)` of `M` from configuration `c₁` to configuration `c₂`. -/
noncomputable def transitionAmp (M : QTM Q Symbol) (c₁ c₂ : Cfg Q Symbol) : ℂ :=
  M.stepCfg c₁ c₂

/-- Explicit sum formula for `transitionAmp` over written symbols and head moves. -/
theorem transitionAmp_eq_sum (M : QTM Q Symbol) (c₁ c₂ : Cfg Q Symbol) :
    M.transitionAmp c₁ c₂ =
      ∑ a' : Option Symbol, ∑ m : HeadMove,
        by
          classical
          exact if (c₁.tape.write a').optionMove m.toOptionDir = c₂.tape then
            M.δ c₁.tape.head c₁.state a' c₂.state m
          else 0 := by
  classical
  simp only [transitionAmp, stepCfg, Finset.sum_apply', Finsupp.single_apply]
  refine sum_congr rfl fun a' _ ↦ ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun m _ ↦ ?_
  have hcond (q' : Q) : (nextCfg c₁ a' q' m = c₂) ↔
      q' = c₂.state ∧ (c₁.tape.write a').optionMove m.toOptionDir = c₂.tape := by
    constructor
    · intro h
      exact ⟨congrArg Cfg.state h, congrArg Cfg.tape h⟩
    · rintro ⟨hq, ht⟩
      cases c₂
      simp [nextCfg, hq, ht]
  simp_rw [hcond]
  by_cases ht : (c₁.tape.write a').optionMove m.toOptionDir = c₂.tape
  · simp [ht]
  · simp [ht]

/-- One-step linear evolution operator on superpositions of configurations (Section 6, line 158):
weights each successor superposition by the corresponding amplitude in `ψ`. -/
noncomputable def step (M : QTM Q Symbol) : (Cfg Q Symbol →₀ ℂ) →ₗ[ℂ] (Cfg Q Symbol →₀ ℂ) :=
  Finsupp.linearCombination ℂ M.stepCfg

/-- One-step evolution of a scaled basis configuration `α |c⟩`. -/
theorem step_single (M : QTM Q Symbol) (c : Cfg Q Symbol) (α : ℂ) :
    M.step (Finsupp.single c α) = α • M.stepCfg c := by
  simp [step]

/-- One-step evolution of a unit basis configuration `|c⟩`. -/
theorem step_single_one (M : QTM Q Symbol) (c : Cfg Q Symbol) :
    M.step (Finsupp.single c 1) = M.stepCfg c := by
  simp [step]

/-- Coordinatewise action of `M.step` on a superposition `ψ`. -/
theorem step_apply (M : QTM Q Symbol) (ψ : Cfg Q Symbol →₀ ℂ) (c₂ : Cfg Q Symbol) :
    M.step ψ c₂ = ∑ c₁ ∈ ψ.support, ψ c₁ * M.transitionAmp c₁ c₂ := by
  simp only [step, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply',
    Finsupp.smul_apply, smul_eq_mul, transitionAmp]

/-- Iterated `t`-step QTM evolution on a superposition `ψ`. -/
noncomputable def runSteps (M : QTM Q Symbol) (t : ℕ) (ψ : Cfg Q Symbol →₀ ℂ) :
    Cfg Q Symbol →₀ ℂ :=
  (M.step^[t]) ψ

/-- Zero-step evolution leaves any superposition unchanged. -/
theorem runSteps_zero (M : QTM Q Symbol) (ψ : Cfg Q Symbol →₀ ℂ) :
    M.runSteps 0 ψ = ψ := by
  simp [runSteps]

/-- Successor-step recurrence for `runSteps`. -/
theorem runSteps_succ (M : QTM Q Symbol) (t : ℕ) (ψ : Cfg Q Symbol →₀ ℂ) :
    M.runSteps (t + 1) ψ = M.step (M.runSteps t ψ) :=
  Function.iterate_succ_apply' M.step t ψ

/-- Iterated `t`-step QTM computation starting from the blank-tape initial configuration
`⟨q₀, □^∞, □^∞⟩`. -/
noncomputable def runFromBlank (M : QTM Q Symbol) (t : ℕ) : Cfg Q Symbol →₀ ℂ :=
  M.runSteps t (Finsupp.single M.initCfgBlank 1)

/-- Successor-step recurrence for `runFromBlank`. -/
theorem runFromBlank_succ (M : QTM Q Symbol) (t : ℕ) :
    M.runFromBlank (t + 1) = M.step (M.runFromBlank t) :=
  M.runSteps_succ t (Finsupp.single M.initCfgBlank 1)

/-- Equation (5): for every configuration `c`, the squared moduli of all outgoing transition
amplitudes sum to `1`. -/
def SatisfiesNormalization (M : QTM Q Symbol) : Prop :=
  ∀ c : Cfg Q Symbol, normSq (M.stepCfg c) = 1

/-! ### Stationary QTMs and unitarity on the configuration space -/

/-- A QTM is **stationary** if all nonzero transitions leave the head position unchanged (`N`). -/
def IsStationary (M : QTM Q Symbol) : Prop :=
  ∀ a q a' q' (m : HeadMove), m ≠ .stay → M.δ a q a' q' m = 0

/-- The finite-dimensional single-cell transition matrix `U((q', a'), (q, a)) = δ(a, q, a', q', N)`
on `Q × Option Symbol`. -/
def localMatrix (M : QTM Q Symbol) :
    Matrix (Q × Option Symbol) (Q × Option Symbol) ℂ :=
  fun p₂ p₁ ↦ M.δ p₁.2 p₁.1 p₂.2 p₂.1 .stay

/-- A QTM is **stationary-unitary** if all head moves are stationary (`N`) and its single-cell
transition matrix `localMatrix M` is unitary (`∈ Matrix.unitaryGroup (Q × Option Symbol) ℂ`). -/
structure IsStationaryUnitary (M : QTM Q Symbol) : Prop where
  /-- All nonzero transitions keep the head stationary (`N`). -/
  stationary : M.IsStationary
  /-- The single-cell transition matrix is unitary. -/
  unitary : M.localMatrix ∈ Matrix.unitaryGroup (Q × Option Symbol) ℂ

/-- Every entry of a complex unitary matrix has modulus at most `1`. -/
theorem norm_entry_le_one_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (i j : ι) :
    ‖U i j‖ ≤ 1 := by
  have hcol : (star U * U) j j = 1 := by
    have hmul : star U * U = 1 := hU.1
    rw [hmul, Matrix.one_apply_eq]
  have hsum_re : ∑ k : ι, ‖U k j‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hcol
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Complex.re_sum,
      Complex.one_re] at hre
    have hterm (k : ι) : (star (U k j) * U k j).re = ‖U k j‖ ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    simpa only [hterm] using hre
  have hle : ‖U i j‖ ^ 2 ≤ 1 := by
    rw [← hsum_re]
    exact Finset.single_le_sum (f := fun k ↦ ‖U k j‖ ^ 2) (fun k _ ↦ by positivity) (mem_univ i)
  nlinarith [norm_nonneg (U i j)]

/-- Construct a stationary-unitary QTM directly from an initial state, final states, and a unitary
matrix `U ∈ Matrix.unitaryGroup (Q × Option Symbol) ℂ`. -/
def ofStationaryUnitary (q₀ : Q) (finalStates : Finset Q)
    (U : Matrix.unitaryGroup (Q × Option Symbol) ℂ) : QTM Q Symbol where
  q₀ := q₀
  finalStates := finalStates
  δ a q a' q' m :=
    match m with
    | .stay => (U : Matrix _ _ ℂ) (q', a') (q, a)
    | .left => 0
    | .right => 0
  norm_δ_le_one a q a' q' m := by
    cases m with
    | stay => exact norm_entry_le_one_of_mem_unitaryGroup U.2 (q', a') (q, a)
    | left => simp
    | right => simp

/-- The initial state of `ofStationaryUnitary q₀ finalStates U` is `q₀`. -/
theorem ofStationaryUnitary_q₀ (q₀ : Q) (finalStates : Finset Q)
    (U : Matrix.unitaryGroup (Q × Option Symbol) ℂ) :
    (ofStationaryUnitary q₀ finalStates U).q₀ = q₀ := by
  simp [ofStationaryUnitary]

/-- The single-cell transition matrix of `ofStationaryUnitary q₀ finalStates U` is `U`. -/
theorem ofStationaryUnitary_localMatrix (q₀ : Q) (finalStates : Finset Q)
    (U : Matrix.unitaryGroup (Q × Option Symbol) ℂ) :
    (ofStationaryUnitary q₀ finalStates U).localMatrix = (U : Matrix _ _ ℂ) := by
  ext ⟨q₂, a₂⟩ ⟨q₁, a₁⟩
  simp [ofStationaryUnitary, localMatrix]

/-- Stationary transition amplitude of `ofStationaryUnitary`. -/
theorem ofStationaryUnitary_δ_stay (q₀ : Q) (finalStates : Finset Q)
    (U : Matrix.unitaryGroup (Q × Option Symbol) ℂ)
    (a : Option Symbol) (q : Q) (a' : Option Symbol) (q' : Q) :
    (ofStationaryUnitary q₀ finalStates U).δ a q a' q' .stay =
      (U : Matrix _ _ ℂ) (q', a') (q, a) := by
  simp [ofStationaryUnitary]

/-- Characterization of final configurations for `ofStationaryUnitary`. -/
theorem ofStationaryUnitary_isFinalCfg_iff (q₀ : Q) (finalStates : Finset Q)
    (U : Matrix.unitaryGroup (Q × Option Symbol) ℂ) (c : Cfg Q Symbol) :
    (ofStationaryUnitary q₀ finalStates U).IsFinalCfg c ↔ c.state ∈ finalStates := by
  simp [ofStationaryUnitary, IsFinalCfg]

/-- Every QTM constructed via `ofStationaryUnitary` is stationary-unitary. -/
theorem ofStationaryUnitary_isStationaryUnitary (q₀ : Q) (finalStates : Finset Q)
    (U : Matrix.unitaryGroup (Q × Option Symbol) ℂ) :
    (ofStationaryUnitary q₀ finalStates U).IsStationaryUnitary := by
  refine ⟨fun _ _ _ _ m hm ↦ ?_, ?_⟩
  · cases m with
    | stay => exact absurd rfl hm
    | left => rfl
    | right => rfl
  · rw [ofStationaryUnitary_localMatrix]
    exact U.2

/-- Single-step basis evolution of a stationary QTM only modifies the cell under the head. -/
theorem stepCfg_of_isStationary {M : QTM Q Symbol} (hstat : M.IsStationary) (c : Cfg Q Symbol) :
    M.stepCfg c =
      ∑ p : Q × Option Symbol,
        Finsupp.single ⟨p.1, c.tape.write p.2⟩ (M.localMatrix p (c.state, c.tape.head)) := by
  simp only [stepCfg]
  have hdir (a' : Option Symbol) (q' : Q) :
      ∑ m : HeadMove,
        Finsupp.single (nextCfg c a' q' m) (M.δ c.tape.head c.state a' q' m) =
        Finsupp.single ⟨q', c.tape.write a'⟩ (M.δ c.tape.head c.state a' q' .stay) := by
    rw [Finset.sum_eq_single HeadMove.stay]
    · rfl
    · intro m _ hm
      rw [hstat _ _ _ _ m hm, Finsupp.single_zero]
    · intro h
      exact absurd (mem_univ HeadMove.stay) h
  simp_rw [hdir]
  rw [Fintype.sum_prod_type_right]
  rfl

/-- Transition amplitudes of a stationary QTM vanish whenever the off-head tape contents differ. -/
theorem transitionAmp_of_isStationary {M : QTM Q Symbol} (hstat : M.IsStationary)
    (c₁ c₂ : Cfg Q Symbol) :
    M.transitionAmp c₁ c₂ =
      by
        classical
        exact if c₁.tape.left = c₂.tape.left ∧ c₁.tape.right = c₂.tape.right then
          M.localMatrix (c₂.state, c₂.tape.head) (c₁.state, c₁.tape.head)
        else 0 := by
  classical
  rw [transitionAmp, stepCfg_of_isStationary hstat, Finset.sum_apply']
  simp only [Finsupp.single_apply]
  have hcond (p : Q × Option Symbol) :
      (⟨p.1, c₁.tape.write p.2⟩ = c₂) ↔
        p = (c₂.state, c₂.tape.head) ∧
          (c₁.tape.left = c₂.tape.left ∧ c₁.tape.right = c₂.tape.right) := by
    constructor
    · intro h
      have hs : p.1 = c₂.state := congrArg Cfg.state h
      have ht : c₁.tape.write p.2 = c₂.tape := congrArg Cfg.tape h
      have hh : p.2 = c₂.tape.head := by
        simpa [biTape_write_head] using congrArg BiTape.head ht
      have hl : c₁.tape.left = c₂.tape.left := by
        simpa [biTape_write_left] using congrArg BiTape.left ht
      have hr : c₁.tape.right = c₂.tape.right := by
        simpa [biTape_write_right] using congrArg BiTape.right ht
      exact ⟨Prod.ext hs hh, hl, hr⟩
    · rintro ⟨rfl, hl, hr⟩
      cases c₁ with | mk q₁ t₁ =>
      cases t₁ with | mk h₁ l₁ r₁ =>
      cases c₂ with | mk q₂ t₂ =>
      cases t₂ with | mk h₂ l₂ r₂ =>
      dsimp at hl hr
      simp [biTape_write_mk, hl, hr]
  simp_rw [hcond]
  by_cases hlr : c₁.tape.left = c₂.tape.left ∧ c₁.tape.right = c₂.tape.right
  · simp [hlr]
  · simp [hlr]

/-- Every stationary-unitary QTM satisfies Equation (5) (`∑ |α_i|² = 1`) on every configuration
of the full bi-infinite tape. -/
theorem isStationaryUnitary_satisfiesNormalization {M : QTM Q Symbol}
    (hU : M.IsStationaryUnitary) : M.SatisfiesNormalization := by
  classical
  intro c
  have hcol : (star M.localMatrix * M.localMatrix) (c.state, c.tape.head) (c.state, c.tape.head) =
      1 := by
    rw [hU.unitary.1, Matrix.one_apply_eq]
  have hsum_unit : ∑ p : Q × Option Symbol,
      ‖M.localMatrix p (c.state, c.tape.head)‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hcol
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Complex.re_sum,
      Complex.one_re] at hre
    have hterm (p : Q × Option Symbol) :
        (star (M.localMatrix p (c.state, c.tape.head)) *
          M.localMatrix p (c.state, c.tape.head)).re =
          ‖M.localMatrix p (c.state, c.tape.head)‖ ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    simpa only [hterm] using hre
  let f : Q × Option Symbol → Cfg Q Symbol := fun p ↦ ⟨p.1, c.tape.write p.2⟩
  have hfinj : Function.Injective f := by
    intro ⟨q₁, a₁⟩ ⟨q₂, a₂⟩ h
    have h1 : q₁ = q₂ := congrArg Cfg.state h
    have h2 : a₁ = a₂ := congrArg (fun x ↦ x.tape.head) h
    subst h1; subst h2; rfl
  have hval (p : Q × Option Symbol) :
      M.stepCfg c (f p) = M.localMatrix p (c.state, c.tape.head) := by
    rw [← transitionAmp, transitionAmp_of_isStationary hU.stationary]
    simp [f, biTape_write_head, biTape_write_left, biTape_write_right]
  have hsupp : (M.stepCfg c).support ⊆ univ.image f := by
    intro c₂ hc₂
    rw [Finsupp.mem_support_iff] at hc₂
    rw [← transitionAmp, transitionAmp_of_isStationary hU.stationary] at hc₂
    by_cases hlr : c.tape.left = c₂.tape.left ∧ c.tape.right = c₂.tape.right
    · rw [mem_image]
      refine ⟨(c₂.state, c₂.tape.head), mem_univ _, ?_⟩
      cases c with | mk q₁ t₁ =>
      cases t₁ with | mk h₁ l₁ r₁ =>
      cases c₂ with | mk q₂ t₂ =>
      cases t₂ with | mk h₂ l₂ r₂ =>
      dsimp at hlr
      simp [f, biTape_write_mk, hlr.1, hlr.2]
    · simp [hlr] at hc₂
  rw [normSq, Finset.sum_subset hsupp]
  · rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ hfinj h)]
    simp_rw [hval]
    exact hsum_unit
  · intro c₂ _ hc₂
    rw [Finsupp.notMem_support_iff.mp hc₂]
    simp

/-- A stationary-unitary QTM has an explicit unitary inverse step operator given by the
conjugate-transpose matrix `star M.localMatrix`, so `M.step` is bijective on all finitely
supported superpositions of configurations. -/
theorem isStationaryUnitary_step_bijective {M : QTM Q Symbol}
    (hU : M.IsStationaryUnitary) : Function.Bijective M.step := by
  classical
  let Mdag : QTM Q Symbol :=
    ofStationaryUnitary M.q₀ M.finalStates ⟨star M.localMatrix, Unitary.star_mem hU.unitary⟩
  have hUdag : Mdag.IsStationaryUnitary :=
    ofStationaryUnitary_isStationaryUnitary M.q₀ M.finalStates
      ⟨star M.localMatrix, Unitary.star_mem hU.unitary⟩
  have hcomp (A B : QTM Q Symbol) (hA : A.IsStationary) (hB : B.IsStationary)
      (hAB : A.localMatrix * B.localMatrix = 1) (ψ : Cfg Q Symbol →₀ ℂ) :
      A.step (B.step ψ) = ψ := by
    ext c₂
    rw [step_apply]
    have hsum1 : ∑ c₁ ∈ (B.step ψ).support, B.step ψ c₁ * A.transitionAmp c₁ c₂ =
        ∑ p : Q × Option Symbol,
          B.step ψ ⟨p.1, c₂.tape.write p.2⟩ *
            A.localMatrix (c₂.state, c₂.tape.head) p := by
      let f : Q × Option Symbol → Cfg Q Symbol := fun p ↦ ⟨p.1, c₂.tape.write p.2⟩
      have hfinj : Function.Injective f := by
        intro ⟨q₁, a₁⟩ ⟨q₂, a₂⟩ h
        have h1 : q₁ = q₂ := congrArg Cfg.state h
        have h2 : a₁ = a₂ := congrArg (fun x ↦ x.tape.head) h
        subst h1; subst h2; rfl
      have hsub : (B.step ψ).support ∪ univ.image f ⊇ (B.step ψ).support := subset_union_left
      have hsub2 : (B.step ψ).support ∪ univ.image f ⊇ univ.image f := subset_union_right
      calc
        ∑ c₁ ∈ (B.step ψ).support, B.step ψ c₁ * A.transitionAmp c₁ c₂
          = ∑ c₁ ∈ (B.step ψ).support ∪ univ.image f, B.step ψ c₁ * A.transitionAmp c₁ c₂ := by
            refine Finset.sum_subset hsub fun c₁ _ hc₁ ↦ ?_
            rw [Finsupp.notMem_support_iff.mp hc₁, zero_mul]
        _ = ∑ c₁ ∈ univ.image f, B.step ψ c₁ * A.transitionAmp c₁ c₂ := by
            symm
            refine Finset.sum_subset hsub2 fun c₁ _ hc₁ ↦ ?_
            rw [transitionAmp_of_isStationary hA]
            by_cases hlr : c₁.tape.left = c₂.tape.left ∧ c₁.tape.right = c₂.tape.right
            · exfalso
              apply hc₁
              rw [mem_image]
              refine ⟨(c₁.state, c₁.tape.head), mem_univ _, ?_⟩
              cases c₁ with | mk q₁ t₁ =>
              cases t₁ with | mk h₁ l₁ r₁ =>
              cases c₂ with | mk q₂ t₂ =>
              cases t₂ with | mk h₂ l₂ r₂ =>
              dsimp at hlr
              simp [f, biTape_write_mk, hlr.1, hlr.2]
            · simp [hlr]
        _ = ∑ p : Q × Option Symbol,
              B.step ψ (f p) * A.transitionAmp (f p) c₂ :=
            Finset.sum_image (fun p₁ _ p₂ _ h ↦ hfinj h)
        _ = ∑ p : Q × Option Symbol,
              B.step ψ ⟨p.1, c₂.tape.write p.2⟩ *
                A.localMatrix (c₂.state, c₂.tape.head) p := by
            refine sum_congr rfl fun p _ ↦ ?_
            rw [transitionAmp_of_isStationary hA]
            simp [f, biTape_write_head, biTape_write_left, biTape_write_right]
    rw [hsum1]
    simp_rw [step_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner (c₀ : Cfg Q Symbol) :
        ∑ p : Q × Option Symbol,
          ψ c₀ * B.transitionAmp c₀ ⟨p.1, c₂.tape.write p.2⟩ *
            A.localMatrix (c₂.state, c₂.tape.head) p =
          if c₀ = c₂ then ψ c₀ else 0 := by
      by_cases hlr : c₀.tape.left = c₂.tape.left ∧ c₀.tape.right = c₂.tape.right
      · have hBval (p : Q × Option Symbol) :
            B.transitionAmp c₀ ⟨p.1, c₂.tape.write p.2⟩ =
              B.localMatrix p (c₀.state, c₀.tape.head) := by
          rw [transitionAmp_of_isStationary hB]
          simp [biTape_write_head, biTape_write_left, biTape_write_right, hlr.1, hlr.2]
        simp_rw [hBval]
        have hfact : ∑ p : Q × Option Symbol,
            ψ c₀ * B.localMatrix p (c₀.state, c₀.tape.head) *
              A.localMatrix (c₂.state, c₂.tape.head) p =
            ψ c₀ * (A.localMatrix * B.localMatrix)
              (c₂.state, c₂.tape.head) (c₀.state, c₀.tape.head) := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine sum_congr rfl fun p _ ↦ ?_
          ring
        rw [hfact, hAB, Matrix.one_apply]
        have heq : (c₂.state, c₂.tape.head) = (c₀.state, c₀.tape.head) ↔ c₀ = c₂ := by
          constructor
          · intro h
            cases c₀ with | mk q₀ t₀ =>
            cases t₀ with | mk h₀ l₀ r₀ =>
            cases c₂ with | mk q₂ t₂ =>
            cases t₂ with | mk h₂ l₂ r₂ =>
            dsimp at h hlr
            rcases Prod.mk.inj h with ⟨hq, hh⟩
            simp [hq, hh, hlr.1, hlr.2]
          · rintro rfl; rfl
        rw [if_congr heq rfl rfl]
        split_ifs <;> simp
      · have hne : c₀ ≠ c₂ := by
          intro h; subst h; exact hlr ⟨rfl, rfl⟩
        rw [ite_eq_right (fun h ↦ absurd h hne)]
        refine sum_eq_zero fun p _ ↦ ?_
        rw [transitionAmp_of_isStationary hB]
        simp [biTape_write_left, biTape_write_right, hlr]
    simp_rw [hinner]
    by_cases hc₂ : c₂ ∈ ψ.support
    · rw [Finset.sum_ite_eq' ψ.support c₂]
      simp [hc₂]
    · rw [Finset.sum_ite_eq' ψ.support c₂]
      simp [hc₂, Finsupp.notMem_support_iff.mp hc₂]
  refine ⟨Function.LeftInverse.injective (g := Mdag.step) ?_,
    Function.RightInverse.surjective (g := Mdag.step) ?_⟩
  · intro ψ
    exact hcomp Mdag M hUdag.stationary hU.stationary hU.unitary.1 ψ
  · intro ψ
    exact hcomp M Mdag hU.stationary hUdag.stationary hU.unitary.2 ψ

/-- Every stationary-unitary QTM preserves the `ℓ²` squared norm `normSq` on arbitrary finitely
supported superpositions of configurations. -/
theorem isStationaryUnitary_normSq_step {M : QTM Q Symbol}
    (hU : M.IsStationaryUnitary) (ψ : Cfg Q Symbol →₀ ℂ) :
    normSq (M.step ψ) = normSq ψ := by
  classical
  let slices : Finset (StackTape Symbol × StackTape Symbol) :=
    ψ.support.image (fun c ↦ (c.tape.left, c.tape.right))
  let toCfg (lr : StackTape Symbol × StackTape Symbol) (p : Q × Option Symbol) : Cfg Q Symbol :=
    ⟨p.1, ⟨p.2, lr.1, lr.2⟩⟩
  have htoCfg_inj : Function.Injective (fun x : (StackTape Symbol × StackTape Symbol) ×
      (Q × Option Symbol) ↦ toCfg x.1 x.2) := by
    intro ⟨⟨l₁, r₁⟩, ⟨q₁, a₁⟩⟩ ⟨⟨l₂, r₂⟩, ⟨q₂, a₂⟩⟩ h
    have hq : q₁ = q₂ := congrArg Cfg.state h
    have ha : a₁ = a₂ := congrArg (fun c ↦ c.tape.head) h
    have hl : l₁ = l₂ := congrArg (fun c ↦ c.tape.left) h
    have hr : r₁ = r₂ := congrArg (fun c ↦ c.tape.right) h
    subst hq; subst ha; subst hl; subst hr; rfl
  let allCfgs : Finset (Cfg Q Symbol) :=
    (slices ×ˢ (univ : Finset (Q × Option Symbol))).image (fun x ↦ toCfg x.1 x.2)
  have hsupp_ψ : ψ.support ⊆ allCfgs := by
    intro c hc
    rw [mem_image]
    refine ⟨((c.tape.left, c.tape.right), (c.state, c.tape.head)),
      mem_product.mpr ⟨mem_image.mpr ⟨c, hc, rfl⟩, mem_univ _⟩, ?_⟩
    cases c with | mk q t => cases t; rfl
  have hsupp_step : (M.step ψ).support ⊆ allCfgs := by
    intro c₂ hc₂
    rw [Finsupp.mem_support_iff, step_apply] at hc₂
    have hex : ∃ c₁ ∈ ψ.support, ψ c₁ * M.transitionAmp c₁ c₂ ≠ 0 := by
      by_contra h
      push Not at h
      exact hc₂ (sum_eq_zero h)
    rcases hex with ⟨c₁, hc₁, hne⟩
    rw [transitionAmp_of_isStationary hU.stationary] at hne
    by_cases hlr : c₁.tape.left = c₂.tape.left ∧ c₁.tape.right = c₂.tape.right
    · rw [mem_image]
      refine ⟨((c₂.tape.left, c₂.tape.right), (c₂.state, c₂.tape.head)),
        mem_product.mpr ⟨mem_image.mpr ⟨c₁, hc₁, Prod.ext hlr.1 hlr.2⟩, mem_univ _⟩, ?_⟩
      cases c₂ with | mk q t => cases t; rfl
    · simp [hlr] at hne
  have hrewrite (φ : Cfg Q Symbol →₀ ℂ) (hsub : φ.support ⊆ allCfgs) :
      normSq φ = ∑ lr ∈ slices, ∑ p : Q × Option Symbol, ‖φ (toCfg lr p)‖ ^ 2 := by
    rw [normSq, Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun x _ y _ h ↦ htoCfg_inj h), Finset.sum_product]
    · intro c _ hc
      rw [Finsupp.notMem_support_iff.mp hc]
      simp
  rw [hrewrite (M.step ψ) hsupp_step, hrewrite ψ hsupp_ψ]
  refine sum_congr rfl fun lr _ ↦ ?_
  let v : EuclideanSpace ℂ (Q × Option Symbol) := WithLp.toLp 2 fun p ↦ ψ (toCfg lr p)
  have hmv (p₂ : Q × Option Symbol) :
      M.step ψ (toCfg lr p₂) = (unitaryEquiv ⟨M.localMatrix, hU.unitary⟩ v).ofLp p₂ := by
    rw [step_apply, unitaryEquiv_apply]
    simp only [mulVec, dotProduct, v]
    have hsub : ψ.support ∪ univ.image (toCfg lr) ⊇ ψ.support := subset_union_left
    have hsub2 : ψ.support ∪ univ.image (toCfg lr) ⊇ univ.image (toCfg lr) := subset_union_right
    have hlr_inj : Function.Injective (toCfg lr) := fun p₁ p₂ h ↦
      (Prod.mk.inj (htoCfg_inj h)).2
    calc
      ∑ c₁ ∈ ψ.support, ψ c₁ * M.transitionAmp c₁ (toCfg lr p₂)
        = ∑ c₁ ∈ ψ.support ∪ univ.image (toCfg lr),
            ψ c₁ * M.transitionAmp c₁ (toCfg lr p₂) := by
          refine Finset.sum_subset hsub fun c₁ _ hc₁ ↦ ?_
          rw [Finsupp.notMem_support_iff.mp hc₁, zero_mul]
      _ = ∑ c₁ ∈ univ.image (toCfg lr), ψ c₁ * M.transitionAmp c₁ (toCfg lr p₂) := by
          symm
          refine Finset.sum_subset hsub2 fun c₁ _ hc₁ ↦ ?_
          rw [transitionAmp_of_isStationary hU.stationary]
          by_cases hlr' : c₁.tape.left = lr.1 ∧ c₁.tape.right = lr.2
          · exfalso
            apply hc₁
            rw [mem_image]
            refine ⟨(c₁.state, c₁.tape.head), mem_univ _, ?_⟩
            cases c₁ with | mk q₁ t₁ =>
            cases t₁ with | mk h₁ l₁ r₁ =>
            dsimp at hlr'
            simp [toCfg, hlr'.1, hlr'.2]
          · simp [toCfg, hlr']
      _ = ∑ p₁ : Q × Option Symbol,
            ψ (toCfg lr p₁) * M.transitionAmp (toCfg lr p₁) (toCfg lr p₂) :=
          Finset.sum_image (fun p₁ _ p₂ _ h ↦ hlr_inj h)
      _ = ∑ p₁ : Q × Option Symbol, M.localMatrix p₂ p₁ * ψ (toCfg lr p₁) := by
          refine sum_congr rfl fun p₁ _ ↦ ?_
          rw [transitionAmp_of_isStationary hU.stationary]
          simp [toCfg, mul_comm]
  simp_rw [hmv]
  have h1 := EuclideanSpace.norm_sq_eq (unitaryEquiv ⟨M.localMatrix, hU.unitary⟩ v)
  have h2 := EuclideanSpace.norm_sq_eq v
  have h3 : ‖unitaryEquiv ⟨M.localMatrix, hU.unitary⟩ v‖ = ‖v‖ :=
    (unitaryEquiv ⟨M.localMatrix, hU.unitary⟩).norm_map v
  rw [← h1, h3, h2]

/-- One-step evolution of `singleCellEmb ψ` under a stationary-unitary QTM matches
`Cslib.Quantum.unitaryEquiv` on `EuclideanSpace ℂ (Q × Option Symbol)`. -/
theorem step_singleCellEmb {M : QTM Q Symbol} (hU : M.IsStationaryUnitary)
    (ψ : EuclideanSpace ℂ (Q × Option Symbol)) :
    M.step (singleCellEmb ψ) = singleCellEmb (unitaryEquiv ⟨M.localMatrix, hU.unitary⟩ ψ) := by
  classical
  ext c
  rw [step_apply]
  by_cases h : c.tape.left = ∅ ∧ c.tape.right = ∅
  · have hc : c = singleCellCfg c.state c.tape.head := by
      cases c with | mk cq ct =>
      cases ct with | mk ch cl cr =>
      dsimp at h
      simp [singleCellCfg, h.1, h.2]
    rw [hc, singleCellEmb_apply_singleCellCfg, unitaryEquiv_apply, mulVec, dotProduct]
    let f : Q × Option Symbol → Cfg Q Symbol := fun p ↦ singleCellCfg p.1 p.2
    have hsupp : (singleCellEmb ψ).support ⊆ univ.image f := by
      intro c₁ hc₁
      rw [Finsupp.mem_support_iff] at hc₁
      by_cases h₁ : c₁.tape.left = ∅ ∧ c₁.tape.right = ∅
      · rw [mem_image]
        refine ⟨(c₁.state, c₁.tape.head), mem_univ _, ?_⟩
        cases c₁ with | mk q₁ t₁ => cases t₁ with | mk a₁ l₁ r₁ =>
        dsimp at h₁
        simp [f, singleCellCfg, h₁.1, h₁.2]
      · exact absurd (singleCellEmb_apply_of_ne_blank ψ c₁ h₁) hc₁
    rw [Finset.sum_subset hsupp]
    · rw [Finset.sum_image (fun p₁ _ p₂ _ heq ↦ singleCellCfg_injective heq)]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [singleCellEmb_apply_singleCellCfg, transitionAmp_of_isStationary hU.stationary]
      simp [singleCellCfg, mul_comm]
    · intro c₁ _ hc₁
      rw [Finsupp.notMem_support_iff.mp hc₁, zero_mul]
  · rw [singleCellEmb_apply_of_ne_blank _ _ h]
    refine sum_eq_zero fun c₁ hc₁ ↦ ?_
    rw [Finsupp.mem_support_iff] at hc₁
    by_cases h₁ : c₁.tape.left = ∅ ∧ c₁.tape.right = ∅
    · rw [transitionAmp_of_isStationary hU.stationary]
      have hne : ¬(c₁.tape.left = c.tape.left ∧ c₁.tape.right = c.tape.right) := by
        intro h'
        exact h ⟨h'.1.symm.trans h₁.1, h'.2.symm.trans h₁.2⟩
      simp [hne]
    · exact absurd (singleCellEmb_apply_of_ne_blank ψ c₁ h₁) hc₁

/-- Iterated `t`-step evolution of `singleCellEmb ψ` under a stationary-unitary QTM matches
`t`-fold iteration of `Cslib.Quantum.unitaryEquiv`. -/
theorem runSteps_singleCellEmb {M : QTM Q Symbol} (hU : M.IsStationaryUnitary)
    (t : ℕ) (ψ : EuclideanSpace ℂ (Q × Option Symbol)) :
    M.runSteps t (singleCellEmb ψ) =
      singleCellEmb ((unitaryEquiv ⟨M.localMatrix, hU.unitary⟩)^[t] ψ) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [runSteps_succ, ih, step_singleCellEmb hU, Function.iterate_succ_apply']

/-- Exact `t`-step computation from the blank initial configuration of a stationary-unitary QTM,
evaluated in the finite-dimensional Hilbert space `EuclideanSpace ℂ (Q × Option Symbol)`. -/
theorem runFromBlank_eq_singleCellEmb {M : QTM Q Symbol} (hU : M.IsStationaryUnitary) (t : ℕ) :
    M.runFromBlank t =
      singleCellEmb ((unitaryEquiv ⟨M.localMatrix, hU.unitary⟩)^[t] (ket (M.q₀, none))) := by
  rw [runFromBlank, initCfgBlank, ← singleCellEmb_ket, runSteps_singleCellEmb hU]

/-! ### Deterministic Turing Machine embedding (Section 6, line 146) -/

/-- Embedding a deterministic single-tape transition rule
`tr : Option Symbol → Q → Option Symbol × Q × HeadMove` as a `{0, 1}`-valued QTM (Section 6). -/
def ofDeterministic (q₀ : Q) (finalStates : Finset Q)
    (tr : Option Symbol → Q → Option Symbol × Q × HeadMove) : QTM Q Symbol where
  q₀ := q₀
  finalStates := finalStates
  δ a q a' q' m := if tr a q = (a', q', m) then 1 else 0
  norm_δ_le_one a q a' q' m := by
    split_ifs <;> simp

/-- Every transition amplitude of `ofDeterministic` lies in `{0, 1}` (Section 6). -/
theorem ofDeterministic_range_zero_one (q₀ : Q) (finalStates : Finset Q)
    (tr : Option Symbol → Q → Option Symbol × Q × HeadMove)
    (a : Option Symbol) (q : Q) (a' : Option Symbol) (q' : Q) (m : HeadMove) :
    (ofDeterministic q₀ finalStates tr).δ a q a' q' m = 0 ∨
      (ofDeterministic q₀ finalStates tr).δ a q a' q' m = 1 := by
  simp only [ofDeterministic]
  split_ifs <;> simp

/-- One step of `ofDeterministic` maps any basis configuration `|c⟩` to a single successor basis
configuration with amplitude `1` (Section 6). -/
theorem ofDeterministic_stepCfg (q₀ : Q) (finalStates : Finset Q)
    (tr : Option Symbol → Q → Option Symbol × Q × HeadMove) (c : Cfg Q Symbol) :
    let stepOut := tr c.tape.head c.state
    (ofDeterministic q₀ finalStates tr).stepCfg c =
      Finsupp.single (nextCfg c stepOut.1 stepOut.2.1 stepOut.2.2) 1 := by
  dsimp only
  simp only [stepCfg, ofDeterministic]
  rcases tr c.tape.head c.state with ⟨a₀, q₀', m₀⟩
  rw [Finset.sum_eq_single a₀]
  · rw [Finset.sum_eq_single q₀']
    · rw [Finset.sum_eq_single m₀]
      · simp
      · intro m _ hm
        simp [hm.symm]
      · intro h; exact absurd (mem_univ m₀) h
    · intro q' _ hq
      refine sum_eq_zero fun m _ ↦ ?_
      simp [hq.symm]
    · intro h; exact absurd (mem_univ q₀') h
  · intro a' _ ha
    refine sum_eq_zero fun q' _ ↦ sum_eq_zero fun m _ ↦ ?_
    simp [ha.symm]
  · intro h; exact absurd (mem_univ a₀) h

/-- Every deterministic QTM satisfies Equation (5) normalization on every configuration. -/
theorem ofDeterministic_satisfiesNormalization (q₀ : Q) (finalStates : Finset Q)
    (tr : Option Symbol → Q → Option Symbol × Q × HeadMove) :
    (ofDeterministic q₀ finalStates tr).SatisfiesNormalization := by
  intro c
  rw [ofDeterministic_stepCfg, normSq_single]
  simp

end QTM

end Papers.arxiv_2101_02203
