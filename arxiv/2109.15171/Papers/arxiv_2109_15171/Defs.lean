module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Leroux, "State Complexity of
   Protocols With Leaders", arXiv:2109.15171, https://arxiv.org/abs/2109.15171. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Protocols With Leaders and Petri Nets

This module formalizes the foundational definitions and basic properties from Sections 2, 3, 5, and
6 of Jérôme Leroux, *"State Complexity of Protocols With Leaders"* (`arXiv:2109.15171`).

## Main definitions

* `Output`: the three-valued output alphabet `{0, ⋆, 1}` of a protocol.
* `Protocol`: a protocol `(P, →*, ρ_L, I, γ)` with finite state space `P`, additive preorder `→*`,
  leader configuration `ρ_L`, initial state subset `I ⊆ P`, and output function `γ : P → Output`.
* `StablyComputes` and `countingPredicate`: stable computation of predicates and the counting
  predicates `φ_{i ≥ n}`.
* `Transition`, `Step`, `transitionLTS`, `ReachWord`, `PetriNet`: Petri net transitions, labeled
  transition system semantics (via `Cslib.LTS`), reachability, coverability, stabilization, and
  bottom configurations.
* `HasWidthBound`, `HasFiniteWidth`, `interactionWidth`, `finiteWidth`: interaction-width of an
  additive preorder and its equivalence with Petri net reachability relations.
* `ReachWordIn`: firing sequences staying inside a subset `X` of configurations, together with
  pigeonhole loop removal (`ReachWordIn.exists_short`).
-/

public section

namespace Papers.arxiv_2109_15171

universe u

/-! ### Configurations, Norms, Restriction, and Extension -/

/-- Number of agents `|ρ| = ∑_{p ∈ P} ρ(p)` in a `P`-configuration `ρ : P → ℕ`. -/
def configSize {P : Type u} [Fintype P] (ρ : P → ℕ) : ℕ :=
  ∑ p : P, ρ p

/-- Infinity norm `‖ρ‖_∞ = max_{p ∈ P} ρ(p)` of a `P`-configuration `ρ : P → ℕ`. -/
def configInfNorm {P : Type u} [Fintype P] (ρ : P → ℕ) : ℕ :=
  Finset.univ.sup ρ

/-- Restriction `ρ|_Q : Q → ℕ` of a `P`-configuration `ρ` to a subset `Q ⊆ P`. -/
def restrictConfig {P : Type u} (Q : Set P) (ρ : P → ℕ) : Q → ℕ :=
  fun q ↦ ρ q.1

/-- Extension `ρ|_P : P → ℕ` of an `I`-configuration `ρ : I → ℕ` by zero outside `I ⊆ P`. -/
noncomputable def extendConfig {P : Type u} (I : Set P) (ρ : I → ℕ) : P → ℕ := by
  classical
  exact fun p ↦ if h : p ∈ I then ρ ⟨p, h⟩ else 0

/-- Unit configuration `p|_P : P → ℕ` placing one agent in state `p` and zero elsewhere. -/
noncomputable def singleConfig {P : Type u} (p : P) : P → ℕ := by
  classical
  exact Pi.single p 1

/-- `L¹` norm `‖a‖₁ = ∑_{p ∈ P} |a(p)|` of an action `a : P → ℤ`. -/
def actionL1Norm {P : Type u} [Fintype P] (a : P → ℤ) : ℕ :=
  ∑ p : P, (a p).natAbs

/-- Restriction `a|_Q : Q → ℤ` of an action `a : P → ℤ` to a subset `Q ⊆ P`. -/
def restrictAction {P : Type u} (Q : Set P) (a : P → ℤ) : Q → ℤ :=
  fun q ↦ a q.1

/-- Characterization of `configSize` as a finite sum over `P`. -/
theorem configSize_eq_sum {P : Type u} [Fintype P] (ρ : P → ℕ) :
    configSize ρ = ∑ p : P, ρ p := by
  rfl

@[simp]
theorem configSize_zero {P : Type u} [Fintype P] :
    configSize (0 : P → ℕ) = 0 := by
  simp [configSize]

@[simp]
theorem configSize_add {P : Type u} [Fintype P] (α β : P → ℕ) :
    configSize (α + β) = configSize α + configSize β := by
  simp [configSize, Finset.sum_add_distrib]

/-- Scalar multiplication scales total agent count linearly. -/
theorem configSize_smul {P : Type u} [Fintype P] (n : ℕ) (ρ : P → ℕ) :
    configSize (n • ρ) = n * configSize ρ := by
  simp [configSize, Finset.mul_sum]

/-- Monotonicity of agent count `|ρ|` under componentwise order. -/
@[gcongr]
theorem configSize_mono {P : Type u} [Fintype P] {α β : P → ℕ} (h : α ≤ β) :
    configSize α ≤ configSize β :=
  Finset.sum_le_sum fun p _ ↦ h p

/-- Each coordinate of a configuration is bounded by its total agent count. -/
theorem le_configSize {P : Type u} [Fintype P] (ρ : P → ℕ) (p : P) :
    ρ p ≤ configSize ρ :=
  Finset.single_le_sum (f := ρ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)

/-- Each coordinate of a configuration is bounded by its infinity norm. -/
theorem le_configInfNorm {P : Type u} [Fintype P] (ρ : P → ℕ) (p : P) :
    ρ p ≤ configInfNorm ρ :=
  Finset.le_sup (f := ρ) (Finset.mem_univ p)

/-- Characterization of an upper bound on `‖ρ‖_∞` coordinatewise. -/
theorem configInfNorm_le_iff {P : Type u} [Fintype P] {ρ : P → ℕ} {n : ℕ} :
    configInfNorm ρ ≤ n ↔ ∀ p : P, ρ p ≤ n := by
  simp [configInfNorm]

@[simp]
theorem configInfNorm_zero {P : Type u} [Fintype P] :
    configInfNorm (0 : P → ℕ) = 0 := by
  simp [configInfNorm]

/-- The infinity norm of a configuration is bounded by its agent count. -/
theorem configInfNorm_le_configSize {P : Type u} [Fintype P] (ρ : P → ℕ) :
    configInfNorm ρ ≤ configSize ρ :=
  configInfNorm_le_iff.mpr fun p ↦ le_configSize ρ p

/-- Subadditivity of the configuration infinity norm. -/
theorem configInfNorm_add_le {P : Type u} [Fintype P] (α β : P → ℕ) :
    configInfNorm (α + β) ≤ configInfNorm α + configInfNorm β :=
  configInfNorm_le_iff.mpr fun p ↦
    Nat.add_le_add (le_configInfNorm α p) (le_configInfNorm β p)

/-- Agent count is bounded by `|P| · ‖ρ‖_∞`. -/
theorem configSize_le_card_mul_infNorm {P : Type u} [Fintype P] (ρ : P → ℕ) :
    configSize ρ ≤ Fintype.card P * configInfNorm ρ := by
  calc
    configSize ρ = ∑ p : P, ρ p := by rfl
    _ ≤ ∑ _p : P, configInfNorm ρ := Finset.sum_le_sum fun p _ ↦ le_configInfNorm ρ p
    _ = Fintype.card P * configInfNorm ρ := by simp

/-- Evaluation of `restrictConfig` at a subtype element. -/
theorem restrictConfig_apply {P : Type u} (Q : Set P) (ρ : P → ℕ) (q : Q) :
    restrictConfig Q ρ q = ρ q.1 := by
  rfl

@[simp]
theorem restrictConfig_zero {P : Type u} (Q : Set P) :
    restrictConfig Q (0 : P → ℕ) = 0 := by
  rfl

@[simp]
theorem restrictConfig_add {P : Type u} (Q : Set P) (α β : P → ℕ) :
    restrictConfig Q (α + β) = restrictConfig Q α + restrictConfig Q β := by
  rfl

/-- Restriction commutes with scalar multiplication. -/
theorem restrictConfig_smul {P : Type u} (Q : Set P) (n : ℕ) (ρ : P → ℕ) :
    restrictConfig Q (n • ρ) = n • restrictConfig Q ρ := by
  rfl

/-- Monotonicity of configuration restriction. -/
@[gcongr]
theorem restrictConfig_mono {P : Type u} (Q : Set P) {α β : P → ℕ} (h : α ≤ β) :
    restrictConfig Q α ≤ restrictConfig Q β :=
  fun q ↦ h q.1

/-- Restricting a configuration does not increase its infinity norm. -/
theorem configInfNorm_restrict_le {P : Type u} [Fintype P] (Q : Set P) [Fintype Q]
    (ρ : P → ℕ) :
    configInfNorm (restrictConfig Q ρ) ≤ configInfNorm ρ :=
  configInfNorm_le_iff.mpr fun q ↦ le_configInfNorm ρ q.1

@[simp]
theorem extendConfig_of_mem {P : Type u} {I : Set P} (ρ : I → ℕ) {p : P} (hp : p ∈ I) :
    extendConfig I ρ p = ρ ⟨p, hp⟩ := by
  classical
  simp [extendConfig, hp]

@[simp]
theorem extendConfig_of_not_mem {P : Type u} {I : Set P} (ρ : I → ℕ) {p : P} (hp : p ∉ I) :
    extendConfig I ρ p = 0 := by
  classical
  simp [extendConfig, hp]

@[simp]
theorem restrictConfig_extendConfig {P : Type u} (I : Set P) (ρ : I → ℕ) :
    restrictConfig I (extendConfig I ρ) = ρ := by
  funext q
  simp [restrictConfig_apply, extendConfig_of_mem]

@[simp]
theorem singleConfig_self {P : Type u} (p : P) :
    singleConfig p p = 1 := by
  classical
  simp [singleConfig]

@[simp]
theorem singleConfig_ne {P : Type u} {p q : P} (h : q ≠ p) :
    singleConfig p q = 0 := by
  classical
  simp [singleConfig, Pi.single_eq_of_ne h]

@[simp]
theorem configSize_singleConfig {P : Type u} [Fintype P] (p : P) :
    configSize (singleConfig p) = 1 := by
  classical
  simp [configSize, singleConfig]

@[simp]
theorem configInfNorm_singleConfig {P : Type u} [Fintype P] (p : P) :
    configInfNorm (singleConfig p) = 1 := by
  apply le_antisymm
  · rw [configInfNorm_le_iff]
    intro q
    by_cases h : q = p
    · subst h; simp
    · simp [singleConfig_ne h]
  · simpa using le_configInfNorm (singleConfig p) p

/-- A configuration dominates `singleConfig p` iff it has at least one agent in state `p`. -/
theorem singleConfig_le_iff {P : Type u} {p : P} {α : P → ℕ} :
    singleConfig p ≤ α ↔ 0 < α p := by
  constructor
  · intro h
    have hp := h p
    rw [singleConfig_self] at hp
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one hp
  · intro h q
    by_cases hq : q = p
    · subst hq; simpa using Nat.succ_le_of_lt h
    · simp [singleConfig_ne hq]

/-- Characterization of `actionL1Norm` as a finite sum over `P`. -/
theorem actionL1Norm_eq_sum {P : Type u} [Fintype P] (a : P → ℤ) :
    actionL1Norm a = ∑ p : P, (a p).natAbs := by
  rfl

/-- Evaluation of `restrictAction` at a subtype element. -/
theorem restrictAction_apply {P : Type u} (Q : Set P) (a : P → ℤ) (q : Q) :
    restrictAction Q a q = a q.1 := by
  rfl

/-- Each coordinate magnitude of an action is bounded by its `L¹` norm. -/
theorem natAbs_le_actionL1Norm {P : Type u} [Fintype P] (a : P → ℤ) (p : P) :
    (a p).natAbs ≤ actionL1Norm a :=
  Finset.single_le_sum (f := fun x ↦ (a x).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)

/-! ### Protocols and Stable Computation (Section 2) -/

/-- Three-valued output alphabet `{0, ⋆, 1}` of a protocol. -/
inductive Output : Type
  | zero : Output
  | star : Output
  | one : Output
  deriving DecidableEq, Repr

/-- A binary relation `R` on `P`-configurations is additive if `R α β` implies
`R (α + ρ) (β + ρ)` for all `α, β, ρ`. -/
def IsAdditive {P : Type u} (R : (P → ℕ) → (P → ℕ) → Prop) : Prop :=
  ∀ α β ρ : P → ℕ, R α β → R (α + ρ) (β + ρ)

/-- Characterization of `IsAdditive`. -/
theorem isAdditive_iff {P : Type u} {R : (P → ℕ) → (P → ℕ) → Prop} :
    IsAdditive R ↔ ∀ α β ρ : P → ℕ, R α β → R (α + ρ) (β + ρ) := by
  rfl

/-- A binary relation `R` on `P`-configurations is conservative if it preserves the number of
agents `|α| = |β|`. -/
def IsConservative {P : Type u} [Fintype P] (R : (P → ℕ) → (P → ℕ) → Prop) : Prop :=
  ∀ α β : P → ℕ, R α β → configSize α = configSize β

/-- Characterization of `IsConservative`. -/
theorem isConservative_iff {P : Type u} [Fintype P] {R : (P → ℕ) → (P → ℕ) → Prop} :
    IsConservative R ↔ ∀ α β : P → ℕ, R α β → configSize α = configSize β := by
  rfl

/-- A protocol `(P, →*, ρ_L, I, γ)` on a finite set of states `P` (Section 2). -/
@[ext]
structure Protocol (P : Type u) where
  /-- Reachability relation `→*` on `P`-configurations. -/
  rel : (P → ℕ) → (P → ℕ) → Prop
  /-- Reflexivity of `→*`. -/
  rel_refl : ∀ α, rel α α
  /-- Transitivity of `→*`. -/
  rel_trans : ∀ {α β γ}, rel α β → rel β γ → rel α γ
  /-- Additivity of `→*`. -/
  rel_add : IsAdditive rel
  /-- Configuration of leaders `ρ_L`. -/
  leader : P → ℕ
  /-- Set of initial states `I ⊆ P`. -/
  initial : Set P
  /-- Output function `γ : P → {0, ⋆, 1}`. -/
  output : P → Output

/-- Number of leaders `|ρ_L|` of a protocol. -/
def Protocol.leaderCount {P : Type u} [Fintype P] (prot : Protocol P) : ℕ :=
  configSize prot.leader

/-- A protocol is leaderless if `|ρ_L| = 0`. -/
def Protocol.IsLeaderless {P : Type u} [Fintype P] (prot : Protocol P) : Prop :=
  prot.leaderCount = 0

/-- A protocol is conservative if its reachability relation preserves the number of agents. -/
def Protocol.IsConservative {P : Type u} [Fintype P] (prot : Protocol P) : Prop :=
  Papers.arxiv_2109_15171.IsConservative prot.rel

/-- Characterization of `Protocol.leaderCount` via `configSize`. -/
theorem Protocol.leaderCount_eq {P : Type u} [Fintype P] (prot : Protocol P) :
    prot.leaderCount = configSize prot.leader := by
  rfl

/-- Characterization of `Protocol.IsLeaderless`. -/
theorem Protocol.isLeaderless_iff {P : Type u} [Fintype P] {prot : Protocol P} :
    prot.IsLeaderless ↔ prot.leaderCount = 0 := by
  rfl

/-- Characterization of `Protocol.IsConservative`. -/
theorem Protocol.isConservative_iff {P : Type u} [Fintype P] {prot : Protocol P} :
    prot.IsConservative ↔ ∀ α β : P → ℕ, prot.rel α β → configSize α = configSize β := by
  rfl

/-- Extension of an output function `γ : P → {0, ⋆, 1}` to configurations:
`γ(ρ) = {j | ∃ p, ρ(p) > 0 ∧ γ(p) = j}`. -/
def configOutput {P : Type u} (γ : P → Output) (ρ : P → ℕ) : Set Output :=
  {j | ∃ p : P, 0 < ρ p ∧ γ p = j}

/-- Membership characterization for `configOutput`. -/
theorem mem_configOutput_iff {P : Type u} {γ : P → Output} {ρ : P → ℕ} {j : Output} :
    j ∈ configOutput γ ρ ↔ ∃ p : P, 0 < ρ p ∧ γ p = j := by
  rfl

@[simp]
theorem configOutput_zero {P : Type u} (γ : P → Output) :
    configOutput γ 0 = ∅ := by
  ext j
  simp [mem_configOutput_iff]

/-- The set `S₀` of `0`-output stable configurations:
`α ∈ S₀ ↔ ∀ β, α →* β → γ(β) ⊆ {0}`. -/
def IsZeroStable {P : Type u} (R : (P → ℕ) → (P → ℕ) → Prop) (γ : P → Output)
    (α : P → ℕ) : Prop :=
  ∀ β : P → ℕ, R α β → configOutput γ β ⊆ {Output.zero}

/-- The set `S₁` of `1`-output stable configurations:
`α ∈ S₁ ↔ ∀ β, α →* β → γ(β) = {1}`. -/
def IsOneStable {P : Type u} (R : (P → ℕ) → (P → ℕ) → Prop) (γ : P → Output)
    (α : P → ℕ) : Prop :=
  ∀ β : P → ℕ, R α β → configOutput γ β = {Output.one}

/-- A configuration is `b`-output stable (`b = false` for `S₀`, `b = true` for `S₁`). -/
def IsOutputStable {P : Type u} (R : (P → ℕ) → (P → ℕ) → Prop) (γ : P → Output)
    (b : Bool) (α : P → ℕ) : Prop :=
  match b with
  | false => IsZeroStable R γ α
  | true => IsOneStable R γ α

/-- Characterization of `0`-output stability. -/
theorem isZeroStable_iff {P : Type u} {R : (P → ℕ) → (P → ℕ) → Prop} {γ : P → Output}
    {α : P → ℕ} :
    IsZeroStable R γ α ↔ ∀ β : P → ℕ, R α β → configOutput γ β ⊆ {Output.zero} := by
  rfl

/-- Characterization of `1`-output stability. -/
theorem isOneStable_iff {P : Type u} {R : (P → ℕ) → (P → ℕ) → Prop} {γ : P → Output}
    {α : P → ℕ} :
    IsOneStable R γ α ↔ ∀ β : P → ℕ, R α β → configOutput γ β = {Output.one} := by
  rfl

/-- `IsOutputStable` at `false` is `IsZeroStable`. -/
theorem isOutputStable_false_iff {P : Type u} {R : (P → ℕ) → (P → ℕ) → Prop} {γ : P → Output}
    {α : P → ℕ} :
    IsOutputStable R γ false α ↔ IsZeroStable R γ α := by
  rfl

/-- `IsOutputStable` at `true` is `IsOneStable`. -/
theorem isOutputStable_true_iff {P : Type u} {R : (P → ℕ) → (P → ℕ) → Prop} {γ : P → Output}
    {α : P → ℕ} :
    IsOutputStable R γ true α ↔ IsOneStable R γ α := by
  rfl

/-- A `0`-output stable configuration cannot reach a `1`-output stable configuration. -/
theorem not_reach_oneStable_of_zeroStable {P : Type u} (prot : Protocol P) {α β : P → ℕ}
    (h0 : IsZeroStable prot.rel prot.output α) (h1 : IsOneStable prot.rel prot.output β)
    (hαβ : prot.rel α β) : False := by
  have hsub : configOutput prot.output β ⊆ {Output.zero} := h0 β hαβ
  have heq : configOutput prot.output β = {Output.one} := h1 β (prot.rel_refl β)
  have hmem : Output.one ∈ ({Output.zero} : Set Output) := hsub (heq ▸ Set.mem_singleton Output.one)
  simp at hmem

/-- A protocol stably computes a predicate `φ : (I → ℕ) → Bool` if for every input `ρ : I → ℕ` and
every `α` reachable from `ρ_L + ρ|_P`, there exists `β ∈ S_{φ(ρ)}` reachable from `α`. -/
def Protocol.StablyComputes {P : Type u} (prot : Protocol P)
    (φ : (prot.initial → ℕ) → Bool) : Prop :=
  ∀ (ρ : prot.initial → ℕ) (α : P → ℕ),
    prot.rel (prot.leader + extendConfig prot.initial ρ) α →
    ∃ β : P → ℕ, prot.rel α β ∧ IsOutputStable prot.rel prot.output (φ ρ) β

/-- Characterization of `Protocol.StablyComputes`. -/
theorem Protocol.stablyComputes_iff {P : Type u} {prot : Protocol P}
    {φ : (prot.initial → ℕ) → Bool} :
    prot.StablyComputes φ ↔
      ∀ (ρ : prot.initial → ℕ) (α : P → ℕ),
        prot.rel (prot.leader + extendConfig prot.initial ρ) α →
        ∃ β : P → ℕ, prot.rel α β ∧ IsOutputStable prot.rel prot.output (φ ρ) β := by
  rfl

/-- The counting predicate `φ_{i ≥ n}` on an initial state set `I` containing `i`:
returns `true` iff `ρ(i) ≥ n`. -/
def countingPredicate {P : Type u} (I : Set P) (i : P) (hi : i ∈ I) (n : ℕ) :
    (I → ℕ) → Bool :=
  fun ρ ↦ decide (n ≤ ρ ⟨i, hi⟩)

/-- `countingPredicate` evaluates to `true` iff `ρ(i) ≥ n`. -/
theorem countingPredicate_eq_true_iff {P : Type u} {I : Set P} {i : P} {hi : i ∈ I} {n : ℕ}
    {ρ : I → ℕ} :
    countingPredicate I i hi n ρ = true ↔ n ≤ ρ ⟨i, hi⟩ := by
  simp [countingPredicate]

/-- `countingPredicate` evaluates to `false` iff `ρ(i) < n`. -/
theorem countingPredicate_eq_false_iff {P : Type u} {I : Set P} {i : P} {hi : i ∈ I} {n : ℕ}
    {ρ : I → ℕ} :
    countingPredicate I i hi n ρ = false ↔ ρ ⟨i, hi⟩ < n := by
  simp [countingPredicate]

/-! ### Transitions, Petri Nets, and Interaction-Width (Section 3) -/

/-- A `P`-transition `t = (α_t, β_t)` is a pair of `P`-configurations. -/
@[ext]
structure Transition (P : Type u) where
  /-- Source (precondition) configuration `α_t`. -/
  src : P → ℕ
  /-- Target (postcondition) configuration `β_t`. -/
  tgt : P → ℕ

/-- Interaction-width `|t| = max(|α_t|, |β_t|)` of a `P`-transition. -/
def Transition.width {P : Type u} [Fintype P] (t : Transition P) : ℕ :=
  max (configSize t.src) (configSize t.tgt)

/-- Infinity norm `‖t‖_∞ = max(‖α_t‖_∞, ‖β_t‖_∞)` of a `P`-transition. -/
def Transition.infNorm {P : Type u} [Fintype P] (t : Transition P) : ℕ :=
  max (configInfNorm t.src) (configInfNorm t.tgt)

/-- Displacement `Δ(t)(p) = β_t(p) - α_t(p)` of a `P`-transition. -/
def Transition.displacement {P : Type u} (t : Transition P) : P → ℤ :=
  fun p ↦ (t.tgt p : ℤ) - (t.src p : ℤ)

/-- Restriction `t|_Q = (α_t|_Q, β_t|_Q)` of a `P`-transition to a subset `Q ⊆ P`. -/
def Transition.restrict {P : Type u} (Q : Set P) (t : Transition P) : Transition Q where
  src := restrictConfig Q t.src
  tgt := restrictConfig Q t.tgt

@[simp]
theorem Transition.restrict_src {P : Type u} (Q : Set P) (t : Transition P) :
    (t.restrict Q).src = restrictConfig Q t.src := by
  rfl

@[simp]
theorem Transition.restrict_tgt {P : Type u} (Q : Set P) (t : Transition P) :
    (t.restrict Q).tgt = restrictConfig Q t.tgt := by
  rfl

/-- Characterization of transition width. -/
theorem Transition.width_eq {P : Type u} [Fintype P] (t : Transition P) :
    t.width = max (configSize t.src) (configSize t.tgt) := by
  rfl

/-- Characterization of transition infinity norm. -/
theorem Transition.infNorm_eq {P : Type u} [Fintype P] (t : Transition P) :
    t.infNorm = max (configInfNorm t.src) (configInfNorm t.tgt) := by
  rfl

/-- Evaluation of transition displacement at a state `p`. -/
theorem Transition.displacement_apply {P : Type u} (t : Transition P) (p : P) :
    t.displacement p = (t.tgt p : ℤ) - (t.src p : ℤ) := by
  rfl

/-- A transition's infinity norm is bounded by its interaction-width. -/
theorem Transition.infNorm_le_width {P : Type u} [Fintype P] (t : Transition P) :
    t.infNorm ≤ t.width :=
  max_le_max (configInfNorm_le_configSize t.src) (configInfNorm_le_configSize t.tgt)

/-- Source coordinate bound by `t.infNorm`. -/
theorem Transition.src_le_infNorm {P : Type u} [Fintype P] (t : Transition P) (p : P) :
    t.src p ≤ t.infNorm :=
  le_trans (le_configInfNorm t.src p) (le_max_left _ _)

/-- Target coordinate bound by `t.infNorm`. -/
theorem Transition.tgt_le_infNorm {P : Type u} [Fintype P] (t : Transition P) (p : P) :
    t.tgt p ≤ t.infNorm :=
  le_trans (le_configInfNorm t.tgt p) (le_max_right _ _)

/-- Restricting a transition does not increase its infinity norm. -/
theorem Transition.restrict_infNorm_le {P : Type u} [Fintype P] (Q : Set P) [Fintype Q]
    (t : Transition P) :
    (t.restrict Q).infNorm ≤ t.infNorm :=
  max_le_max (configInfNorm_restrict_le Q t.src) (configInfNorm_restrict_le Q t.tgt)

/-- Coordinate displacement magnitude of a transition is bounded by `t.infNorm`. -/
theorem Transition.displacement_natAbs_le {P : Type u} [Fintype P] (t : Transition P) (p : P) :
    (t.displacement p).natAbs ≤ t.infNorm := by
  have hs := t.src_le_infNorm p
  have ht := t.tgt_le_infNorm p
  dsimp [Transition.displacement]
  omega

/-- Single-step firing relation `α →^t β` for a transition `t`. -/
def Step {P : Type u} (t : Transition P) (α β : P → ℕ) : Prop :=
  ∃ ρ : P → ℕ, α = t.src + ρ ∧ β = t.tgt + ρ

/-- The labeled transition system on `P`-configurations with `P`-transitions as labels,
instantiating `Cslib.LTS`. -/
def transitionLTS (P : Type u) : Cslib.LTS (P → ℕ) (Transition P) where
  Tr α t β := Step t α β

/-- Multi-step firing relation `α →^σ β` along a word of transitions `σ`, via `Cslib.LTS.MTr`. -/
def ReachWord {P : Type u} (σ : List (Transition P)) (α β : P → ℕ) : Prop :=
  (transitionLTS P).MTr α σ β

/-- Total displacement `Δ(σ) = ∑_{t ∈ σ} Δ(t)` of a word of transitions `σ`. -/
def wordDisp {P : Type u} (σ : List (Transition P)) : P → ℤ :=
  fun p ↦ (σ.map fun t ↦ t.displacement p).sum

@[simp]
theorem wordDisp_nil {P : Type u} (p : P) :
    wordDisp ([] : List (Transition P)) p = 0 := by
  rfl

@[simp]
theorem wordDisp_cons {P : Type u} (t : Transition P) (σ : List (Transition P)) (p : P) :
    wordDisp (t :: σ) p = t.displacement p + wordDisp σ p := by
  rfl

@[simp]
theorem wordDisp_append {P : Type u} (σ₁ σ₂ : List (Transition P)) (p : P) :
    wordDisp (σ₁ ++ σ₂) p = wordDisp σ₁ p + wordDisp σ₂ p := by
  simp [wordDisp]

/-- Characterization of single-step firing `Step t α β`. -/
theorem step_iff {P : Type u} {t : Transition P} {α β : P → ℕ} :
    Step t α β ↔ ∃ ρ : P → ℕ, α = t.src + ρ ∧ β = t.tgt + ρ := by
  rfl

/-- Single-step firing is additive. -/
theorem Step.add_right {P : Type u} {t : Transition P} {α β : P → ℕ}
    (h : Step t α β) (γ : P → ℕ) :
    Step t (α + γ) (β + γ) := by
  rcases h with ⟨ρ, rfl, rfl⟩
  exact ⟨ρ + γ, add_assoc _ _ _, add_assoc _ _ _⟩

/-- A fireable transition's source is dominated by the starting configuration. -/
theorem Step.src_le {P : Type u} {t : Transition P} {α β : P → ℕ} (h : Step t α β) :
    t.src ≤ α := by
  rcases h with ⟨ρ, rfl, _⟩
  exact fun p ↦ Nat.le_add_right _ _

/-- A fired transition's target is dominated by the resulting configuration. -/
theorem Step.tgt_le {P : Type u} {t : Transition P} {α β : P → ℕ} (h : Step t α β) :
    t.tgt ≤ β := by
  rcases h with ⟨ρ, _, rfl⟩
  exact fun p ↦ Nat.le_add_right _ _

/-- Single-step firing projects to any subset `Q ⊆ P`. -/
theorem Step.restrict {P : Type u} {t : Transition P} {α β : P → ℕ} (Q : Set P)
    (h : Step t α β) :
    Step (t.restrict Q) (restrictConfig Q α) (restrictConfig Q β) := by
  rcases h with ⟨ρ, rfl, rfl⟩
  exact ⟨restrictConfig Q ρ, rfl, rfl⟩

/-- Single-step firing is deterministic in the target configuration. -/
theorem Step.unique {P : Type u} {t : Transition P} {α β₁ β₂ : P → ℕ}
    (h₁ : Step t α β₁) (h₂ : Step t α β₂) : β₁ = β₂ := by
  rcases h₁ with ⟨ρ₁, hα₁, rfl⟩
  rcases h₂ with ⟨ρ₂, hα₂, rfl⟩
  have hρ : ρ₁ = ρ₂ := by
    funext p
    have hp := congr_fun (hα₁.symm.trans hα₂) p
    dsimp at hp
    omega
  rw [hρ]

/-- Single-step coordinate change equals transition displacement. -/
theorem Step.displacement_eq {P : Type u} {t : Transition P} {α β : P → ℕ}
    (h : Step t α β) (p : P) :
    (β p : ℤ) - (α p : ℤ) = t.displacement p := by
  rcases h with ⟨ρ, rfl, rfl⟩
  dsimp [Transition.displacement]
  omega

/-- Single-step upper bound on each target coordinate. -/
theorem Step.apply_le_add_infNorm {P : Type u} [Fintype P] {t : Transition P} {α β : P → ℕ}
    (h : Step t α β) (p : P) :
    β p ≤ α p + t.infNorm := by
  rcases h with ⟨ρ, rfl, rfl⟩
  have ht := t.tgt_le_infNorm p
  dsimp
  omega

/-- Single-step lower bound on each target coordinate. -/
theorem Step.sub_infNorm_le {P : Type u} [Fintype P] {t : Transition P} {α β : P → ℕ}
    (h : Step t α β) (p : P) :
    α p - t.infNorm ≤ β p := by
  rcases h with ⟨ρ, rfl, rfl⟩
  have hs := t.src_le_infNorm p
  dsimp
  omega

/-- Whenever `t.src ≤ α`, transition `t` fires from `α` to `α - t.src + t.tgt`. -/
theorem step_of_src_le {P : Type u} {t : Transition P} {α : P → ℕ} (hle : t.src ≤ α) :
    Step t α (fun p ↦ α p - t.src p + t.tgt p) := by
  refine ⟨fun p ↦ α p - t.src p, ?_, ?_⟩
  · funext p
    have hp : t.src p ≤ α p := hle p
    dsimp
    omega
  · funext p
    dsimp
    omega

@[simp]
theorem reachWord_nil_iff {P : Type u} {α β : P → ℕ} :
    ReachWord [] α β ↔ α = β :=
  Cslib.LTS.MTr.nil_iff (lts := transitionLTS P) α β

/-- Cons characterization of `ReachWord`. -/
theorem reachWord_cons_iff {P : Type u} {t : Transition P} {σ : List (Transition P)}
    {α β : P → ℕ} :
    ReachWord (t :: σ) α β ↔ ∃ γ : P → ℕ, Step t α γ ∧ ReachWord σ γ β :=
  Cslib.LTS.MTr.cons_iff (lts := transitionLTS P)

/-- Singleton characterization of `ReachWord`. -/
theorem reachWord_singleton_iff {P : Type u} {t : Transition P} {α β : P → ℕ} :
    ReachWord [t] α β ↔ Step t α β :=
  Cslib.LTS.MTr.singleton_iff (lts := transitionLTS P) α t β

/-- Append characterization of `ReachWord`. -/
theorem reachWord_append_iff {P : Type u} {σ₁ σ₂ : List (Transition P)} {α β : P → ℕ} :
    ReachWord (σ₁ ++ σ₂) α β ↔ ∃ γ : P → ℕ, ReachWord σ₁ α γ ∧ ReachWord σ₂ γ β :=
  Cslib.LTS.MTr.append_iff (lts := transitionLTS P)

/-- Empty transition word connects every configuration to itself. -/
theorem ReachWord.refl {P : Type u} (α : P → ℕ) : ReachWord [] α α :=
  Cslib.LTS.MTr.refl (lts := transitionLTS P)

/-- Single transition step lifts to a length-1 `ReachWord`. -/
theorem ReachWord.single {P : Type u} {t : Transition P} {α β : P → ℕ} (h : Step t α β) :
    ReachWord [t] α β :=
  Cslib.LTS.MTr.single (lts := transitionLTS P) h

/-- Concatenation of multi-step firing sequences. -/
theorem ReachWord.comp {P : Type u} {σ₁ σ₂ : List (Transition P)} {α β γ : P → ℕ}
    (h₁ : ReachWord σ₁ α β) (h₂ : ReachWord σ₂ β γ) :
    ReachWord (σ₁ ++ σ₂) α γ :=
  Cslib.LTS.MTr.comp (lts := transitionLTS P) h₁ h₂

/-- Multi-step firing is additive. -/
theorem ReachWord.add_right {P : Type u} {σ : List (Transition P)} {α β : P → ℕ}
    (h : ReachWord σ α β) (γ : P → ℕ) :
    ReachWord σ (α + γ) (β + γ) := by
  induction σ generalizing α with
  | nil =>
    rw [reachWord_nil_iff] at h ⊢
    rw [h]
  | cons t σ ih =>
    rw [reachWord_cons_iff] at h ⊢
    rcases h with ⟨μ, hstep, hrest⟩
    exact ⟨μ + γ, hstep.add_right γ, ih hrest⟩

/-- Multi-step firing projects to any subset `Q ⊆ P`. -/
theorem ReachWord.restrict {P : Type u} {σ : List (Transition P)} {α β : P → ℕ}
    (Q : Set P) (h : ReachWord σ α β) :
    ReachWord (σ.map (Transition.restrict Q)) (restrictConfig Q α) (restrictConfig Q β) := by
  induction σ generalizing α with
  | nil =>
    rw [reachWord_nil_iff] at h
    subst h
    exact ReachWord.refl _
  | cons t σ ih =>
    rw [reachWord_cons_iff] at h
    rcases h with ⟨μ, hstep, hrest⟩
    rw [List.map_cons, reachWord_cons_iff]
    exact ⟨restrictConfig Q μ, hstep.restrict Q, ih hrest⟩

/-- Multi-step firing is deterministic in the target configuration. -/
theorem ReachWord.unique {P : Type u} {σ : List (Transition P)} {α β₁ β₂ : P → ℕ}
    (h₁ : ReachWord σ α β₁) (h₂ : ReachWord σ α β₂) : β₁ = β₂ := by
  induction σ generalizing α with
  | nil =>
    rw [reachWord_nil_iff] at h₁ h₂
    exact h₁.symm.trans h₂
  | cons t σ ih =>
    rw [reachWord_cons_iff] at h₁ h₂
    rcases h₁ with ⟨μ₁, hs₁, hr₁⟩
    rcases h₂ with ⟨μ₂, hs₂, hr₂⟩
    have hμ : μ₁ = μ₂ := hs₁.unique hs₂
    subst hμ
    exact ih hr₁ hr₂

/-- Total coordinate change along a word equals `wordDisp`. -/
theorem ReachWord.displacement_eq {P : Type u} {σ : List (Transition P)} {α β : P → ℕ}
    (h : ReachWord σ α β) (p : P) :
    (β p : ℤ) - (α p : ℤ) = wordDisp σ p := by
  induction σ generalizing α with
  | nil =>
    rw [reachWord_nil_iff] at h
    subst h
    simp
  | cons t σ ih =>
    rw [reachWord_cons_iff] at h
    rcases h with ⟨μ, hstep, hrest⟩
    have h1 := hstep.displacement_eq p
    have h2 := ih hrest
    rw [wordDisp_cons]
    omega

/-- Iterating a transition word `w` with `α ≤ β` produces `α + k • (β - α)`. -/
theorem ReachWord.iterate_of_le {P : Type u} {w : List (Transition P)} {α β : P → ℕ}
    (hw : ReachWord w α β) (hle : α ≤ β) (k : ℕ) :
    ReachWord (List.replicate k w).flatten α (fun p ↦ α p + k * (β p - α p)) := by
  induction k with
  | zero =>
    simp only [List.replicate_zero, List.flatten_nil, zero_mul, add_zero]
    exact ReachWord.refl α
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons]
    have hstep : ReachWord w (fun p ↦ α p + k * (β p - α p))
        (fun p ↦ α p + (k + 1) * (β p - α p)) := by
      have h1 := hw.add_right (fun p ↦ k * (β p - α p))
      have heq1 : α + (fun p ↦ k * (β p - α p)) = fun p ↦ α p + k * (β p - α p) := rfl
      have heq2 : β + (fun p ↦ k * (β p - α p)) = fun p ↦ α p + (k + 1) * (β p - α p) := by
        funext p
        have hp : α p ≤ β p := hle p
        dsimp
        calc
          β p + k * (β p - α p) = α p + (β p - α p) + k * (β p - α p) := by omega
          _ = α p + (k + 1) * (β p - α p) := by ring
      rwa [heq1, heq2] at h1
    have hcomm : w ++ (List.replicate k w).flatten =
        (List.replicate k w).flatten ++ w := by
      clear ih hstep
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [List.replicate_succ, List.flatten_cons, List.append_assoc, ihm]
    rw [hcomm]
    exact ih.comp hstep

/-- Iterating a cyclic word `w` with `α →^w α` any `k` times still returns to `α`. -/
theorem ReachWord.iterate_self {P : Type u} {w : List (Transition P)} {α : P → ℕ}
    (hw : ReachWord w α α) (k : ℕ) :
    ReachWord (List.replicate k w).flatten α α := by
  have h := hw.iterate_of_le (le_refl α) k
  simpa using h

/-- Firing sequence `α →^σ β` whose intermediate configurations all remain inside a set `X`. -/
inductive ReachWordIn {P : Type u} (X : Set (P → ℕ)) :
    List (Transition P) → (P → ℕ) → (P → ℕ) → Prop
  | nil {α : P → ℕ} : α ∈ X → ReachWordIn X [] α α
  | cons {t : Transition P} {σ : List (Transition P)} {α γ β : P → ℕ} :
      α ∈ X → Step t α γ → ReachWordIn X σ γ β → ReachWordIn X (t :: σ) α β

/-- Every `ReachWordIn X` is a valid `ReachWord`. -/
theorem ReachWordIn.toReachWord {P : Type u} {X : Set (P → ℕ)}
    {σ : List (Transition P)} {α β : P → ℕ} (h : ReachWordIn X σ α β) :
    ReachWord σ α β := by
  induction h with
  | nil _ => exact ReachWord.refl _
  | cons _ hstep _ ih => exact reachWord_cons_iff.mpr ⟨_, hstep, ih⟩

/-- Concatenation of two `ReachWordIn X` runs. -/
theorem ReachWordIn.comp {P : Type u} {X : Set (P → ℕ)}
    {σ₁ σ₂ : List (Transition P)} {α β γ : P → ℕ}
    (h₁ : ReachWordIn X σ₁ α β) (h₂ : ReachWordIn X σ₂ β γ) :
    ReachWordIn X (σ₁ ++ σ₂) α γ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hα hstep _ ih => exact ReachWordIn.cons hα hstep (ih h₂)

/-- Splitting a `ReachWordIn X` run at a repeated configuration shortens it. -/
private theorem ReachWordIn.exists_vertices {P : Type u} {X : Set (P → ℕ)}
    {σ : List (Transition P)} {α β : P → ℕ} (h : ReachWordIn X σ α β) :
    ∃ vs : List (P → ℕ), vs.length = σ.length + 1 ∧ (∀ v ∈ vs, v ∈ X) ∧
      (∀ v ∈ vs, ∃ w : List (Transition P),
        w.length ≤ σ.length ∧ (∀ t ∈ w, t ∈ σ) ∧ ReachWordIn X w v β) ∧
      (¬ vs.Nodup → ∃ σ' : List (Transition P),
        σ'.length < σ.length ∧ (∀ t ∈ σ', t ∈ σ) ∧ ReachWordIn X σ' α β) := by
  induction h with
  | @nil α hα =>
    refine ⟨[α], rfl, by simp [hα], ?_, ?_⟩
    · intro v hv
      rw [List.mem_singleton.mp hv]
      exact ⟨[], le_refl _, by simp, ReachWordIn.nil hα⟩
    · intro hnd
      exact (hnd (List.nodup_singleton _)).elim
  | @cons t σ α γ β hα hstep hrest ih =>
    rcases ih with ⟨vs, hlen, hmem, hsuf, hdup⟩
    refine ⟨α :: vs, by simp [hlen], ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | htail
      · exact hα
      · exact hmem v htail
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | htail
      · exact ⟨t :: σ, le_refl _, fun _ h ↦ h, ReachWordIn.cons hα hstep hrest⟩
      · rcases hsuf v htail with ⟨w, hwlen, hwsub, hwreach⟩
        exact ⟨w, Nat.le_succ_of_le hwlen,
          fun t' ht' ↦ List.mem_cons_of_mem t (hwsub t' ht'), hwreach⟩
    · intro hnd
      rw [List.nodup_cons] at hnd
      by_cases hαvs : α ∈ vs
      · rcases hsuf α hαvs with ⟨w, hwlen, hwsub, hwreach⟩
        exact ⟨w, Nat.lt_succ_of_le hwlen,
          fun t' ht' ↦ List.mem_cons_of_mem t (hwsub t' ht'), hwreach⟩
      · have hnd' : ¬ vs.Nodup := fun hvs ↦ hnd ⟨hαvs, hvs⟩
        rcases hdup hnd' with ⟨σ', hlen', hsub', hreach'⟩
        refine ⟨t :: σ', Nat.succ_lt_succ hlen', ?_, ReachWordIn.cons hα hstep hreach'⟩
        intro t' ht'
        rcases List.mem_cons.mp ht' with rfl | htail
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem t (hsub' t' htail)

/-- Pigeonhole loop removal: any firing sequence remaining inside a finite set `X` can be
shortened to a subword of length strictly less than `|X|`. -/
theorem ReachWordIn.exists_short {P : Type u} {X : Set (P → ℕ)} (hX : X.Finite)
    {σ : List (Transition P)} {α β : P → ℕ} (h : ReachWordIn X σ α β) :
    ∃ σ' : List (Transition P),
      σ'.length < X.ncard ∧ (∀ t ∈ σ', t ∈ σ) ∧ ReachWordIn X σ' α β := by
  classical
  suffices ∀ n : ℕ, ∀ σ : List (Transition P), σ.length = n → ReachWordIn X σ α β →
      ∃ σ' : List (Transition P),
        σ'.length < X.ncard ∧ (∀ t ∈ σ', t ∈ σ) ∧ ReachWordIn X σ' α β from
    this σ.length σ rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro σ hlen hreach
    by_cases hlt : σ.length < X.ncard
    · exact ⟨σ, hlt, fun _ ht ↦ ht, hreach⟩
    · rcases hreach.exists_vertices with ⟨vs, hvslen, hvsmem, _, hdup⟩
      have hnd : ¬ vs.Nodup := by
        intro hnodup
        have hsub : vs.toFinset ⊆ hX.toFinset := by
          intro v hv
          exact hX.mem_toFinset.mpr (hvsmem v (List.mem_toFinset.mp hv))
        have hcard : vs.toFinset.card ≤ hX.toFinset.card := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hnodup, ← Set.ncard_eq_toFinset_card _ hX, hvslen] at hcard
        omega
      rcases hdup hnd with ⟨σ₁, hlen₁, hsub₁, hreach₁⟩
      rcases ih σ₁.length (hlen ▸ hlen₁) σ₁ rfl hreach₁ with ⟨σ', hlt', hsub', hreach'⟩
      exact ⟨σ', hlt', fun t ht ↦ hsub₁ t (hsub' t ht), hreach'⟩

/-- A `P`-Petri net `T` is a finite set of `P`-transitions. -/
@[ext]
structure PetriNet (P : Type u) where
  /-- The underlying set of transitions. -/
  transitions : Set (Transition P)
  /-- Finiteness of the transition set. -/
  finite : transitions.Finite

/-- Reachability relation `α →^{T*} β` of a Petri net `T`. -/
def PetriNet.Reachable {P : Type u} (T : PetriNet P) (α β : P → ℕ) : Prop :=
  ∃ σ : List (Transition P), (∀ t ∈ σ, t ∈ T.transitions) ∧ ReachWord σ α β

/-- Characterization of `PetriNet.Reachable`. -/
theorem PetriNet.reachable_iff {P : Type u} {T : PetriNet P} {α β : P → ℕ} :
    T.Reachable α β ↔
      ∃ σ : List (Transition P), (∀ t ∈ σ, t ∈ T.transitions) ∧ ReachWord σ α β := by
  rfl

/-- Infinity norm `‖T‖_∞ = max_{t ∈ T} ‖t‖_∞` of a Petri net `T` (`0` when `T` is empty). -/
noncomputable def PetriNet.infNorm {P : Type u} [Fintype P] (T : PetriNet P) : ℕ :=
  T.finite.toFinset.sup Transition.infNorm

/-- Restriction `T|_Q = {t|_Q | t ∈ T}` of a `P`-Petri net to a subset `Q ⊆ P`. -/
def PetriNet.restrict {P : Type u} (T : PetriNet P) (Q : Set P) : PetriNet Q where
  transitions := Transition.restrict Q '' T.transitions
  finite := T.finite.image (Transition.restrict Q)

/-- Membership characterization for `PetriNet.restrict`. -/
theorem PetriNet.mem_restrict_iff {P : Type u} {T : PetriNet P} {Q : Set P} {t : Transition Q} :
    t ∈ (T.restrict Q).transitions ↔ ∃ t₀ ∈ T.transitions, t₀.restrict Q = t := by
  rfl

/-- Coverability: `ρ` is `T`-coverable from `α` if `α →^{T*} β ≥ ρ` for some `β`. -/
def PetriNet.Coverable {P : Type u} (T : PetriNet P) (α ρ : P → ℕ) : Prop :=
  ∃ β : P → ℕ, T.Reachable α β ∧ ρ ≤ β

/-- Characterization of `PetriNet.Coverable`. -/
theorem PetriNet.coverable_iff {P : Type u} {T : PetriNet P} {α ρ : P → ℕ} :
    T.Coverable α ρ ↔ ∃ β : P → ℕ, T.Reachable α β ∧ ρ ≤ β := by
  rfl

/-- Stabilization: `ρ` is `(T, F)`-stabilized if every `β` reachable from `ρ` vanishes off `F`. -/
def PetriNet.IsStabilized {P : Type u} (T : PetriNet P) (F : Set P) (ρ : P → ℕ) : Prop :=
  ∀ β : P → ℕ, T.Reachable ρ β → ∀ p : P, p ∉ F → β p = 0

/-- Characterization of `PetriNet.IsStabilized`. -/
theorem PetriNet.isStabilized_iff {P : Type u} {T : PetriNet P} {F : Set P} {ρ : P → ℕ} :
    T.IsStabilized F ρ ↔ ∀ β : P → ℕ, T.Reachable ρ β → ∀ p : P, p ∉ F → β p = 0 := by
  rfl

/-- The `T`-component of `ρ`: all `β` mutually `T`-reachable with `ρ`. -/
def PetriNet.component {P : Type u} (T : PetriNet P) (ρ : P → ℕ) : Set (P → ℕ) :=
  {β | T.Reachable ρ β ∧ T.Reachable β ρ}

/-- Membership characterization for `PetriNet.component`. -/
theorem PetriNet.mem_component_iff {P : Type u} {T : PetriNet P} {ρ β : P → ℕ} :
    β ∈ T.component ρ ↔ T.Reachable ρ β ∧ T.Reachable β ρ := by
  rfl

/-- Bottom configuration: `ρ` is `T`-bottom if its `T`-component is finite and every `β`
reachable from `ρ` can return to `ρ`. -/
def PetriNet.IsBottom {P : Type u} (T : PetriNet P) (ρ : P → ℕ) : Prop :=
  (T.component ρ).Finite ∧ ∀ β : P → ℕ, T.Reachable ρ β → T.Reachable β ρ

/-- Characterization of `PetriNet.IsBottom`. -/
theorem PetriNet.isBottom_iff {P : Type u} {T : PetriNet P} {ρ : P → ℕ} :
    T.IsBottom ρ ↔ (T.component ρ).Finite ∧ ∀ β : P → ℕ, T.Reachable ρ β → T.Reachable β ρ := by
  rfl

/-- Every transition in `T` has infinity norm at most `T.infNorm`. -/
theorem PetriNet.le_infNorm {P : Type u} [Fintype P] {T : PetriNet P} {t : Transition P}
    (ht : t ∈ T.transitions) :
    t.infNorm ≤ T.infNorm :=
  Finset.le_sup (f := Transition.infNorm) (T.finite.mem_toFinset.mpr ht)

/-- Characterization of an upper bound on `T.infNorm`. -/
theorem PetriNet.infNorm_le_iff {P : Type u} [Fintype P] {T : PetriNet P} {n : ℕ} :
    T.infNorm ≤ n ↔ ∀ t ∈ T.transitions, t.infNorm ≤ n := by
  simp [PetriNet.infNorm]

/-- Restricting a Petri net does not increase its infinity norm. -/
theorem PetriNet.restrict_infNorm_le {P : Type u} [Fintype P] (T : PetriNet P) (Q : Set P)
    [Fintype Q] :
    (T.restrict Q).infNorm ≤ T.infNorm := by
  rw [PetriNet.infNorm_le_iff]
  rintro _ ⟨t, ht, rfl⟩
  exact le_trans (t.restrict_infNorm_le Q) (T.le_infNorm ht)

/-- Reflexivity of Petri net reachability. -/
theorem PetriNet.reachable_refl {P : Type u} (T : PetriNet P) (α : P → ℕ) :
    T.Reachable α α :=
  ⟨[], by simp, ReachWord.refl α⟩

/-- Transitivity of Petri net reachability. -/
theorem PetriNet.reachable_trans {P : Type u} (T : PetriNet P) {α β γ : P → ℕ}
    (h₁ : T.Reachable α β) (h₂ : T.Reachable β γ) :
    T.Reachable α γ := by
  rcases h₁ with ⟨σ₁, hσ₁, hr₁⟩
  rcases h₂ with ⟨σ₂, hσ₂, hr₂⟩
  exact ⟨σ₁ ++ σ₂, fun t ht ↦ (List.mem_append.mp ht).elim (hσ₁ t) (hσ₂ t), hr₁.comp hr₂⟩

/-- Additivity of Petri net reachability. -/
theorem PetriNet.reachable_isAdditive {P : Type u} (T : PetriNet P) :
    IsAdditive T.Reachable := by
  intro α β ρ ⟨σ, hσ, hr⟩
  exact ⟨σ, hσ, hr.add_right ρ⟩

/-- Petri net reachability projects to any subset `Q ⊆ P`. -/
theorem PetriNet.reachable_restrict {P : Type u} (T : PetriNet P) (Q : Set P) {α β : P → ℕ}
    (h : T.Reachable α β) :
    (T.restrict Q).Reachable (restrictConfig Q α) (restrictConfig Q β) := by
  rcases h with ⟨σ, hσ, hr⟩
  refine ⟨σ.map (Transition.restrict Q), ?_, hr.restrict Q⟩
  intro t ht
  rcases List.mem_map.mp ht with ⟨t₀, ht₀, rfl⟩
  exact ⟨t₀, hσ t₀ ht₀, rfl⟩

/-- Every configuration belongs to its own `T`-component. -/
theorem PetriNet.mem_component_self {P : Type u} (T : PetriNet P) (ρ : P → ℕ) :
    ρ ∈ T.component ρ :=
  ⟨T.reachable_refl ρ, T.reachable_refl ρ⟩

/-- Coordinate upper bound along a Petri net firing sequence. -/
theorem ReachWord.apply_le_add_length_mul_infNorm {P : Type u} [Fintype P] {T : PetriNet P}
    {σ : List (Transition P)} {α β : P → ℕ}
    (hσ : ∀ t ∈ σ, t ∈ T.transitions) (h : ReachWord σ α β) (p : P) :
    β p ≤ α p + σ.length * T.infNorm := by
  induction σ generalizing α with
  | nil =>
    rw [reachWord_nil_iff] at h
    subst h
    simp
  | cons t σ ih =>
    rw [reachWord_cons_iff] at h
    rcases h with ⟨μ, hstep, hrest⟩
    have ht : t.infNorm ≤ T.infNorm := T.le_infNorm (hσ t (List.mem_cons_self ..))
    have h1 := hstep.apply_le_add_infNorm p
    have h2 := ih (fun t' ht' ↦ hσ t' (List.mem_cons_of_mem _ ht')) hrest
    simp only [List.length_cons]
    calc
      β p ≤ μ p + σ.length * T.infNorm := h2
      _ ≤ (α p + t.infNorm) + σ.length * T.infNorm := Nat.add_le_add_right h1 _
      _ ≤ (α p + T.infNorm) + σ.length * T.infNorm := by omega
      _ = α p + (σ.length + 1) * T.infNorm := by ring

/-- Coordinate lower bound along a Petri net firing sequence. -/
theorem ReachWord.sub_length_mul_infNorm_le {P : Type u} [Fintype P] {T : PetriNet P}
    {σ : List (Transition P)} {α β : P → ℕ}
    (hσ : ∀ t ∈ σ, t ∈ T.transitions) (h : ReachWord σ α β) (p : P) :
    α p - σ.length * T.infNorm ≤ β p := by
  induction σ generalizing α with
  | nil =>
    rw [reachWord_nil_iff] at h
    subst h
    simp
  | cons t σ ih =>
    rw [reachWord_cons_iff] at h
    rcases h with ⟨μ, hstep, hrest⟩
    have ht : t.infNorm ≤ T.infNorm := T.le_infNorm (hσ t (List.mem_cons_self ..))
    have h1 := hstep.sub_infNorm_le p
    have h2 := ih (fun t' ht' ↦ hσ t' (List.mem_cons_of_mem _ ht')) hrest
    simp only [List.length_cons, Nat.add_mul, one_mul]
    omega

/-- Infinity-norm growth bound along a Petri net firing sequence. -/
theorem ReachWord.infNorm_le {P : Type u} [Fintype P] {T : PetriNet P}
    {σ : List (Transition P)} {α β : P → ℕ}
    (hσ : ∀ t ∈ σ, t ∈ T.transitions) (h : ReachWord σ α β) :
    configInfNorm β ≤ configInfNorm α + σ.length * T.infNorm := by
  rw [configInfNorm_le_iff]
  intro p
  exact le_trans (h.apply_le_add_length_mul_infNorm hσ p)
    (Nat.add_le_add_right (le_configInfNorm α p) _)

/-- Upper bound on the number of transitions of a `P`-Petri net in terms of `‖T‖_∞`. -/
theorem PetriNet.ncard_transitions_le {P : Type u} [Fintype P] (T : PetriNet P) :
    T.transitions.ncard ≤ (1 + T.infNorm) ^ (2 * Fintype.card P) := by
  classical
  let B := Fin (T.infNorm + 1)
  let enc : Transition P → (P → B) × (P → B) := fun t ↦
    (fun p ↦ ⟨min (t.src p) T.infNorm, Nat.lt_succ_of_le (min_le_right _ _)⟩,
     fun p ↦ ⟨min (t.tgt p) T.infNorm, Nat.lt_succ_of_le (min_le_right _ _)⟩)
  have hinj : Set.InjOn enc (T.finite.toFinset : Set (Transition P)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h₁ := T.le_infNorm (T.finite.mem_toFinset.mp ht₁)
    have h₂ := T.le_infNorm (T.finite.mem_toFinset.mp ht₂)
    ext p
    · have hp := congr_arg (fun x ↦ (x.1 p).1) heq
      dsimp [enc] at hp
      rw [min_eq_left (le_trans (t₁.src_le_infNorm p) h₁),
          min_eq_left (le_trans (t₂.src_le_infNorm p) h₂)] at hp
      exact hp
    · have hp := congr_arg (fun x ↦ (x.2 p).1) heq
      dsimp [enc] at hp
      rw [min_eq_left (le_trans (t₁.tgt_le_infNorm p) h₁),
          min_eq_left (le_trans (t₂.tgt_le_infNorm p) h₂)] at hp
      exact hp
  rw [Set.ncard_eq_toFinset_card _ T.finite]
  calc
    T.finite.toFinset.card
        ≤ (Finset.univ : Finset ((P → B) × (P → B))).card :=
      Finset.card_le_card_of_injOn enc (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = (T.infNorm + 1) ^ Fintype.card P * (T.infNorm + 1) ^ Fintype.card P := by
      simp [B]
    _ = (1 + T.infNorm) ^ (2 * Fintype.card P) := by
      rw [← pow_add, two_mul, add_comm T.infNorm 1]

/-- An additive preorder `R` has interaction-width bounded by `m` if every pair `(α, β) ∈ R` can
be connected by a word of transitions in `R` each of interaction-width at most `m`. -/
def HasWidthBound {P : Type u} [Fintype P] (R : (P → ℕ) → (P → ℕ) → Prop) (m : ℕ) : Prop :=
  ∀ α β : P → ℕ, R α β →
    ∃ σ : List (Transition P), (∀ t ∈ σ, R t.src t.tgt ∧ t.width ≤ m) ∧ ReachWord σ α β

/-- Characterization of `HasWidthBound`. -/
theorem hasWidthBound_iff {P : Type u} [Fintype P] {R : (P → ℕ) → (P → ℕ) → Prop} {m : ℕ} :
    HasWidthBound R m ↔
      ∀ α β : P → ℕ, R α β →
        ∃ σ : List (Transition P), (∀ t ∈ σ, R t.src t.tgt ∧ t.width ≤ m) ∧ ReachWord σ α β := by
  rfl

/-- An additive preorder `R` has finite interaction-width if `HasWidthBound R m` for some `m`. -/
def HasFiniteWidth {P : Type u} [Fintype P] (R : (P → ℕ) → (P → ℕ) → Prop) : Prop :=
  ∃ m : ℕ, HasWidthBound R m

/-- Characterization of `HasFiniteWidth`. -/
theorem hasFiniteWidth_iff {P : Type u} [Fintype P] {R : (P → ℕ) → (P → ℕ) → Prop} :
    HasFiniteWidth R ↔ ∃ m : ℕ, HasWidthBound R m := by
  rfl

/-- The interaction-width `width(R) ∈ ℕ ∪ {ω}` of a binary relation `R` (Section 3). -/
noncomputable def interactionWidth {P : Type u} [Fintype P]
    (R : (P → ℕ) → (P → ℕ) → Prop) : ℕ∞ := by
  classical
  exact if h : HasFiniteWidth R then (Nat.find h : ℕ∞) else ⊤

/-- The natural-number interaction-width of a relation with finite interaction-width. -/
noncomputable def finiteWidth {P : Type u} [Fintype P]
    {R : (P → ℕ) → (P → ℕ) → Prop} (h : HasFiniteWidth R) : ℕ := by
  classical
  exact Nat.find h

/-- Coercion of `finiteWidth` equals `interactionWidth`. -/
theorem coe_finiteWidth {P : Type u} [Fintype P] {R : (P → ℕ) → (P → ℕ) → Prop}
    (h : HasFiniteWidth R) :
    (finiteWidth h : ℕ∞) = interactionWidth R := by
  classical
  simp [finiteWidth, interactionWidth, h]

/-- The minimal width `finiteWidth h` satisfies `HasWidthBound`. -/
theorem hasWidthBound_finiteWidth {P : Type u} [Fintype P] {R : (P → ℕ) → (P → ℕ) → Prop}
    (h : HasFiniteWidth R) :
    HasWidthBound R (finiteWidth h) := by
  classical
  exact Nat.find_spec h

/-- Any width bound `m` bounds `finiteWidth` from above. -/
theorem finiteWidth_le_of_hasWidthBound {P : Type u} [Fintype P] {R : (P → ℕ) → (P → ℕ) → Prop}
    {m : ℕ} (hm : HasWidthBound R m) :
    finiteWidth (hasFiniteWidth_iff.mpr ⟨m, hm⟩) ≤ m := by
  classical
  exact Nat.find_min' (hasFiniteWidth_iff.mpr ⟨m, hm⟩) hm

/-- `interactionWidth R ≤ m` iff `HasWidthBound R m`. -/
theorem interactionWidth_le_iff {P : Type u} [Fintype P] {R : (P → ℕ) → (P → ℕ) → Prop}
    {m : ℕ} :
    interactionWidth R ≤ (m : ℕ∞) ↔ HasWidthBound R m := by
  classical
  constructor
  · intro hle
    by_cases hfin : HasFiniteWidth R
    · rw [← coe_finiteWidth hfin, Nat.cast_le] at hle
      intro α β hαβ
      rcases hasWidthBound_finiteWidth hfin α β hαβ with ⟨σ, hσ, hreach⟩
      exact ⟨σ, fun t ht ↦ ⟨(hσ t ht).1, le_trans (hσ t ht).2 hle⟩, hreach⟩
    · simp [interactionWidth, hfin] at hle
  · intro hm
    have hfin : HasFiniteWidth R := hasFiniteWidth_iff.mpr ⟨m, hm⟩
    rw [← coe_finiteWidth hfin, Nat.cast_le]
    exact finiteWidth_le_of_hasWidthBound hm

/-- The interaction-width of a protocol is the interaction-width of its reachability relation. -/
noncomputable def Protocol.interactionWidth {P : Type u} [Fintype P] (prot : Protocol P) : ℕ∞ :=
  Papers.arxiv_2109_15171.interactionWidth prot.rel

/-- Characterization of `Protocol.interactionWidth`. -/
theorem Protocol.interactionWidth_eq {P : Type u} [Fintype P] (prot : Protocol P) :
    prot.interactionWidth = Papers.arxiv_2109_15171.interactionWidth prot.rel := by
  rfl

/-- Predicate asserting that a protocol has finite interaction-width. -/
def Protocol.HasFiniteWidth {P : Type u} [Fintype P] (prot : Protocol P) : Prop :=
  Papers.arxiv_2109_15171.HasFiniteWidth prot.rel

/-- Characterization of `Protocol.HasFiniteWidth`. -/
theorem Protocol.hasFiniteWidth_iff {P : Type u} [Fintype P] {prot : Protocol P} :
    prot.HasFiniteWidth ↔ Papers.arxiv_2109_15171.HasFiniteWidth prot.rel := by
  rfl

/-- The finite interaction-width of a protocol with finite interaction-width as a natural number. -/
noncomputable def Protocol.finiteWidth {P : Type u} [Fintype P] (prot : Protocol P)
    (h : prot.HasFiniteWidth) : ℕ :=
  Papers.arxiv_2109_15171.finiteWidth h

/-- Coercion of `Protocol.finiteWidth` equals `Protocol.interactionWidth`. -/
theorem Protocol.coe_finiteWidth {P : Type u} [Fintype P] (prot : Protocol P)
    (h : prot.HasFiniteWidth) :
    (prot.finiteWidth h : ℕ∞) = prot.interactionWidth :=
  Papers.arxiv_2109_15171.coe_finiteWidth h

/-- `Protocol.finiteWidth` satisfies `HasWidthBound` on `prot.rel`. -/
theorem Protocol.hasWidthBound_finiteWidth {P : Type u} [Fintype P] (prot : Protocol P)
    (h : prot.HasFiniteWidth) :
    HasWidthBound prot.rel (prot.finiteWidth h) :=
  Papers.arxiv_2109_15171.hasWidthBound_finiteWidth h

/-- Section 3: the reachability relation of a Petri net `T` has interaction-width bounded by any
upper bound on the widths of transitions in `T`. -/
theorem PetriNet.reachable_hasWidthBound {P : Type u} [Fintype P] (T : PetriNet P) {m : ℕ}
    (hm : ∀ t ∈ T.transitions, t.width ≤ m) :
    HasWidthBound T.Reachable m := by
  intro α β ⟨σ, hσ, hreach⟩
  refine ⟨σ, fun t ht ↦ ⟨?_, hm t (hσ t ht)⟩, hreach⟩
  refine ⟨[t], fun t' ht' ↦ ?_, ReachWord.single ⟨0, by simp, by simp⟩⟩
  rw [List.mem_singleton.mp ht']
  exact hσ t ht

/-- Section 3: for any relation `R` and bound `m`, the set of transitions `{t ∈ R | |t| ≤ m}` is
finite and forms a Petri net. -/
def PetriNet.ofRelWidth {P : Type u} [Fintype P] (R : (P → ℕ) → (P → ℕ) → Prop)
    (m : ℕ) : PetriNet P where
  transitions := {t : Transition P | R t.src t.tgt ∧ t.width ≤ m}
  finite := by
    classical
    let B := Fin (m + 1)
    let S : Set ((P → B) × (P → B)) := Set.univ
    let dec : (P → B) × (P → B) → Transition P := fun pair ↦
      ⟨fun p ↦ (pair.1 p).1, fun p ↦ (pair.2 p).1⟩
    refine (Set.toFinite S).image dec |>.subset ?_
    intro t ⟨_, hwidth⟩
    have hsrc : ∀ p, t.src p < m + 1 := fun p ↦
      Nat.lt_succ_of_le (le_trans (le_configSize t.src p) (le_trans (le_max_left _ _) hwidth))
    have htgt : ∀ p, t.tgt p < m + 1 := fun p ↦
      Nat.lt_succ_of_le (le_trans (le_configSize t.tgt p) (le_trans (le_max_right _ _) hwidth))
    refine ⟨(fun p ↦ ⟨t.src p, hsrc p⟩, fun p ↦ ⟨t.tgt p, htgt p⟩), Set.mem_univ _, ?_⟩
    ext p <;> rfl

/-- Membership characterization for `PetriNet.ofRelWidth`. -/
theorem PetriNet.mem_ofRelWidth_iff {P : Type u} [Fintype P] {R : (P → ℕ) → (P → ℕ) → Prop}
    {m : ℕ} {t : Transition P} :
    t ∈ (PetriNet.ofRelWidth R m).transitions ↔ R t.src t.tgt ∧ t.width ≤ m := by
  rfl

/-- The infinity norm of `PetriNet.ofRelWidth R m` is at most `m`. -/
theorem PetriNet.ofRelWidth_infNorm_le {P : Type u} [Fintype P] (R : (P → ℕ) → (P → ℕ) → Prop)
    (m : ℕ) :
    (PetriNet.ofRelWidth R m).infNorm ≤ m := by
  rw [PetriNet.infNorm_le_iff]
  intro t ht
  exact le_trans t.infNorm_le_width ht.2

/-- Section 3 equivalence: an additive preorder with interaction-width bounded by `m` coincides
with the reachability relation of the Petri net `{t ∈ R | |t| ≤ m}`. -/
theorem PetriNet.ofRelWidth_reachable_eq {P : Type u} [Fintype P]
    {R : (P → ℕ) → (P → ℕ) → Prop} (hrefl : ∀ α, R α α)
    (htrans : ∀ {α β γ}, R α β → R β γ → R α γ) (hadd : IsAdditive R)
    {m : ℕ} (hm : HasWidthBound R m) :
    (PetriNet.ofRelWidth R m).Reachable = R := by
  funext α β
  apply propext
  constructor
  · rintro ⟨σ, hσ, hreach⟩
    induction σ generalizing α with
    | nil =>
      rw [reachWord_nil_iff] at hreach
      subst hreach
      exact hrefl α
    | cons t σ ih =>
      rw [reachWord_cons_iff] at hreach
      rcases hreach with ⟨γ, ⟨ρ, rfl, rfl⟩, hrest⟩
      have ht : R t.src t.tgt := (hσ t (List.mem_cons_self ..)).1
      exact htrans (hadd t.src t.tgt ρ ht)
        (ih (t.tgt + ρ) (fun t' ht' ↦ hσ t' (List.mem_cons_of_mem _ ht')) hrest)
  · intro hαβ
    rcases hm α β hαβ with ⟨σ, hσ, hreach⟩
    exact ⟨σ, hσ, hreach⟩

end Papers.arxiv_2109_15171
