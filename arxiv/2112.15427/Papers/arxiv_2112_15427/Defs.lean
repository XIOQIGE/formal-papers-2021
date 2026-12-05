module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Nuckchady, "SIS/R model on Bi-Uniform
   Hypergraph", arXiv:2112.15427 (v1), https://arxiv.org/abs/2112.15427. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Hypergraph.Basic
public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.MarkovProcess.ContinuousMixing

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Definitions for Hypergraph SIS and SISR Epidemic Models

Foundational state spaces, hypergraph vertex-count and hyperedge-incidence helpers, Poisson jump
probabilities, total infection weights, state-space partitions (`S^k` and `R^k`) with exact
combinatorial cardinalities, expected compartment counts, and continuous-time Markov semigroup
forward-ODE bridges for `arXiv:2112.15427v1`.

## Main declarations

* `Papers.arxiv_2112_15427.SISState`, `Papers.arxiv_2112_15427.SISRState`: two-state `{S, I}`
  and three-state `{S, I, D}` node compartments, with `Fintype` and cardinality lemmas.
* `Papers.arxiv_2112_15427.simpleGraph_hypergraph_of_isUniform_two`: graph recovery when every
  hyperedge has cardinality `2` (Definition 1).
* `Papers.arxiv_2112_15427.poissonStepProb`: jump probability `1 - exp (-r * δt)` (Definition 2).
* `Papers.arxiv_2112_15427.sisNodeInfectionRate`, `Papers.arxiv_2112_15427.sisTotalSI`,
  `Papers.arxiv_2112_15427.sisrNodeInfectionRate`, `Papers.arxiv_2112_15427.sisrTotalSI`:
  hyperedge infection counts and per-node / total infection weights (Definition 3).
* `Papers.arxiv_2112_15427.SISClass`, `Papers.arxiv_2112_15427.card_sisClass`,
  `Papers.arxiv_2112_15427.SISRClassI`, `Papers.arxiv_2112_15427.SISRClassS`,
  `Papers.arxiv_2112_15427.sisrClassEquiv`, `Papers.arxiv_2112_15427.card_sisrClassI`,
  `Papers.arxiv_2112_15427.card_sisrClassS`: exact state-space partitions `S^k` and `R^k` with
  bijections and cardinalities (Definitions 4 and 6).
* `Papers.arxiv_2112_15427.sisExpectedS`, `Papers.arxiv_2112_15427.sisExpectedI`,
  `Papers.arxiv_2112_15427.sisExpectedSI`, `Papers.arxiv_2112_15427.sisrExpectedS`,
  `Papers.arxiv_2112_15427.sisrExpectedI`, `Papers.arxiv_2112_15427.sisrExpectedD`,
  `Papers.arxiv_2112_15427.sisrExpectedSI`: expected compartment counts and conservation laws.
* `Papers.arxiv_2112_15427.hasDerivAt_forwardSemigroup`,
  `Papers.arxiv_2112_15427.isProbDist_forwardSemigroup`: Kolmogorov forward evolution bridge.

## Source correspondence

* `Paperarxiv.tex:35-39` (Definition 1): `Hypergraph V` and
  `simpleGraph_hypergraph_of_isUniform_two`.
* `Paperarxiv.tex:40-43` (Definition 2): `SISState`, `poissonStepProb`.
* `Paperarxiv.tex:44-51` (Definition 3): `edgeFinset`, `incEdgeFinset`, `sisInfectedInEdge`,
  `sisNodeInfectionRate`, `sisTotalSI`.
* `Paperarxiv.tex:55-56` (Definition 4): `SISClass`, `card_sisClass`, `sum_sis_eq_sum_class`.
* `Paperarxiv.tex:132-133` (Definition 6): `SISRState`, `SISRClassI`, `SISRClassS`,
  `sisrClassEquiv`, `card_sisrClassI`, `card_sisrClassS`.

## Formalization Notes

None in this module; see `Papers/arxiv_2112_15427/Errata.lean` and
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2112_15427

open Hypergraph
open scoped BigOperators Matrix

@[expose] public section

/-! ### 1. Node state spaces and finite instances -/

/-- Node compartment in the two-state SIS epidemic model: susceptible (`S`) or infected (`I`). -/
inductive SISState : Type
  | S
  | I
  deriving DecidableEq, Repr

/-- Node compartment in the three-state SISR epidemic model: susceptible (`S`), infected (`I`),
or deactivated (`D`). -/
inductive SISRState : Type
  | S
  | I
  | D
  deriving DecidableEq, Repr

/-- Canonical equivalence between `SISState` and `Bool` (`S ↦ false`, `I ↦ true`). -/
def sisStateEquivBool : SISState ≃ Bool where
  toFun
    | .S => false
    | .I => true
  invFun
    | false => .S
    | true => .I
  left_inv x := by cases x <;> rfl
  right_inv b := by cases b <;> rfl

instance instFintypeSISState : Fintype SISState :=
  Fintype.ofEquiv Bool sisStateEquivBool.symm

/-- Canonical equivalence between `SISRState` and `Fin 3` (`S ↦ 0`, `I ↦ 1`, `D ↦ 2`). -/
def sisrStateEquivFinThree : SISRState ≃ Fin 3 where
  toFun
    | .S => 0
    | .I => 1
    | .D => 2
  invFun x := match x with
    | ⟨0, _⟩ => .S
    | ⟨1, _⟩ => .I
    | ⟨2, _⟩ => .D
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

instance instFintypeSISRState : Fintype SISRState :=
  Fintype.ofEquiv (Fin 3) sisrStateEquivFinThree.symm

end

public section

/-! ### 2. Cardinality and involution helpers on node states -/

@[simp] theorem sisStateEquivBool_S : sisStateEquivBool .S = false := (rfl)
@[simp] theorem sisStateEquivBool_I : sisStateEquivBool .I = true := (rfl)
@[simp] theorem sisStateEquivBool_symm_false : sisStateEquivBool.symm false = .S := (rfl)
@[simp] theorem sisStateEquivBool_symm_true : sisStateEquivBool.symm true = .I := (rfl)

/-- There are exactly `2` node states in the SIS model. -/
@[simp]
theorem card_sisState : Fintype.card SISState = 2 := by
  rw [Fintype.card_congr sisStateEquivBool, Fintype.card_bool]

@[simp] theorem sisrStateEquivFinThree_S : sisrStateEquivFinThree .S = 0 := (rfl)
@[simp] theorem sisrStateEquivFinThree_I : sisrStateEquivFinThree .I = 1 := (rfl)
@[simp] theorem sisrStateEquivFinThree_D : sisrStateEquivFinThree .D = 2 := (rfl)

/-- There are exactly `3` node states in the SISR model. -/
@[simp]
theorem card_sisrState : Fintype.card SISRState = 3 := by
  rw [Fintype.card_congr sisrStateEquivFinThree, Fintype.card_fin]

/-- Embed a two-state SIS node compartment into the three-state SISR compartment type. -/
def sisToSISR : SISState → SISRState
  | .S => .S
  | .I => .I

@[simp] theorem sisToSISR_S : sisToSISR .S = .S := (rfl)
@[simp] theorem sisToSISR_I : sisToSISR .I = .I := (rfl)

/-- Swap `S` and `I` while fixing `D` on `SISRState`. -/
def swapSI : SISRState → SISRState
  | .S => .I
  | .I => .S
  | .D => .D

@[simp] theorem swapSI_S : swapSI .S = .I := (rfl)
@[simp] theorem swapSI_I : swapSI .I = .S := (rfl)
@[simp] theorem swapSI_D : swapSI .D = .D := (rfl)

@[simp]
theorem swapSI_swapSI (x : SISRState) : swapSI (swapSI x) = x := by
  cases x <;> rfl

/-- Involution equivalence swapping `S` and `I` on `SISRState`. -/
def swapSIEquiv : SISRState ≃ SISRState where
  toFun := swapSI
  invFun := swapSI
  left_inv := swapSI_swapSI
  right_inv := swapSI_swapSI

@[simp]
theorem swapSIEquiv_apply (x : SISRState) : swapSIEquiv x = swapSI x := (rfl)

@[simp]
theorem swapSIEquiv_symm : swapSIEquiv.symm = swapSIEquiv := (rfl)

/-! ### 3. Hypergraph finsets, 2-uniform graph recovery, and Poisson probabilities -/

section HypergraphHelpers

variable {V : Type*}

/-- Any `2`-uniform hypergraph `H` recovers a `SimpleGraph V` whose edges are precisely the
`2`-element hyperedges of `H`. -/
theorem simpleGraph_hypergraph_of_isUniform_two {H : Hypergraph V} (hu : H.IsUniform 2)
    (u v : V) : H.primalGraph.Adj u v ↔ ({u, v} : Set V) ∈ E(H) := by
  constructor
  · rintro ⟨hne, e, he, hu_mem, hv_mem⟩
    have hfin : e.Finite := hu.finite_of_mem he
    have hcard : e.ncard = 2 := hu.ncard_eq he
    have hsub : ({u, v} : Set V) ⊆ e := by
      intro x hx
      rcases hx with rfl | rfl <;> assumption
    have hcard_uv : ({u, v} : Set V).ncard = 2 := Set.ncard_pair hne
    have heq : ({u, v} : Set V) = e :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, hcard_uv]) hfin
    rwa [heq]
  · intro he
    have hcard : ({u, v} : Set V).ncard = 2 := hu.ncard_eq he
    have hne : u ≠ v := by
      intro huv
      subst huv
      simp at hcard
    exact ⟨hne, {u, v}, he, by simp, by simp⟩

variable [Fintype V]

/-- The finite set of hyperedges `E(H)` of a hypergraph on a finite vertex type `V`. -/
noncomputable def edgeFinset (H : Hypergraph V) : Finset (Set V) :=
  (Set.toFinite E(H)).toFinset

theorem edgeFinset_def (H : Hypergraph V) :
    edgeFinset H = (Set.toFinite E(H)).toFinset := (rfl)

@[simp]
theorem mem_edgeFinset {H : Hypergraph V} {e : Set V} : e ∈ edgeFinset H ↔ e ∈ E(H) := by
  simp [edgeFinset_def]

/-- The finite set of hyperedges `H_v = {h ∈ E(H) | v ∈ h}` incident to node `v`. -/
noncomputable def incEdgeFinset (H : Hypergraph V) (v : V) : Finset (Set V) :=
  (Set.toFinite (H.incEdges v)).toFinset

theorem incEdgeFinset_def (H : Hypergraph V) (v : V) :
    incEdgeFinset H v = (Set.toFinite (H.incEdges v)).toFinset := (rfl)

@[simp]
theorem mem_incEdgeFinset {H : Hypergraph V} {v : V} {e : Set V} :
    e ∈ incEdgeFinset H v ↔ e ∈ E(H) ∧ v ∈ e := by
  simp [incEdgeFinset_def, Hypergraph.mem_incEdges_iff]

end HypergraphHelpers

/-- Probability that a Poisson process with rate `rate` fires within a time step `δt`:
`1 - exp (-rate * δt)`. -/
noncomputable def poissonStepProb (rate δt : ℝ) : ℝ :=
  1 - Real.exp (-rate * δt)

theorem poissonStepProb_def (rate δt : ℝ) :
    poissonStepProb rate δt = 1 - Real.exp (-rate * δt) := (rfl)

@[simp]
theorem poissonStepProb_zero_rate (δt : ℝ) : poissonStepProb 0 δt = 0 := by
  simp [poissonStepProb_def]

@[simp]
theorem poissonStepProb_zero_dt (rate : ℝ) : poissonStepProb rate 0 = 0 := by
  simp [poissonStepProb_def]

theorem poissonStepProb_nonneg {rate δt : ℝ} (hr : 0 ≤ rate) (hdt : 0 ≤ δt) :
    0 ≤ poissonStepProb rate δt := by
  rw [poissonStepProb_def, sub_nonneg, Real.exp_le_one_iff]
  nlinarith

theorem poissonStepProb_lt_one (rate δt : ℝ) : poissonStepProb rate δt < 1 := by
  rw [poissonStepProb_def, sub_lt_self_iff]
  exact Real.exp_pos _

theorem hasDerivAt_poissonStepProb (rate : ℝ) :
    HasDerivAt (fun t ↦ poissonStepProb rate t) rate 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ -rate * t) (-rate) 0 := by
    simpa using HasDerivAt.const_mul (-rate) (hasDerivAt_id (0 : ℝ))
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-rate * t)) (-rate) 0 := by
    simpa using HasDerivAt.exp hd
  simpa [poissonStepProb_def] using hexp.const_sub 1

/-! ### 4. Compartment counts, edge infection counts, and infection rates -/

section CountsAndRates

variable {V : Type*} [Fintype V]

/-- Number of infected (`I`) nodes in state `σ : V → SISState`. -/
def sisInfectedCount (σ : V → SISState) : ℕ :=
  (Finset.univ.filter (fun v ↦ σ v = .I)).card

theorem sisInfectedCount_def (σ : V → SISState) :
    sisInfectedCount σ = (Finset.univ.filter (fun v ↦ σ v = .I)).card := (rfl)

/-- Number of susceptible (`S`) nodes in state `σ : V → SISState`. -/
def sisSusceptibleCount (σ : V → SISState) : ℕ :=
  (Finset.univ.filter (fun v ↦ σ v = .S)).card

theorem sisSusceptibleCount_def (σ : V → SISState) :
    sisSusceptibleCount σ = (Finset.univ.filter (fun v ↦ σ v = .S)).card := (rfl)

/-- In the SIS model, `N_S(σ) + N_I(σ) = N`. -/
theorem sisSusceptibleCount_add_sisInfectedCount (σ : V → SISState) :
    sisSusceptibleCount σ + sisInfectedCount σ = Fintype.card V := by
  rw [sisSusceptibleCount_def, sisInfectedCount_def]
  have hpart : Finset.univ.filter (fun v ↦ σ v = .I) =
      Finset.univ.filter (fun v ↦ ¬ σ v = .S) := by
    ext v; cases h : σ v <;> simp [h]
  rw [hpart]
  exact Finset.card_filter_add_card_filter_not (fun v ↦ σ v = .S)

theorem sisInfectedCount_le_card (σ : V → SISState) :
    sisInfectedCount σ ≤ Fintype.card V := by
  have h := sisSusceptibleCount_add_sisInfectedCount σ
  omega

theorem sisSusceptibleCount_le_card (σ : V → SISState) :
    sisSusceptibleCount σ ≤ Fintype.card V := by
  have h := sisSusceptibleCount_add_sisInfectedCount σ
  omega

omit [Fintype V] in
/-- Number of infected (`I`) nodes inside hyperedge `h` in SIS state `σ`. -/
noncomputable def sisInfectedInEdge (σ : V → SISState) (h : Set V) : ℕ :=
  Set.ncard {v : V | v ∈ h ∧ σ v = .I}

omit [Fintype V] in
theorem sisInfectedInEdge_def (σ : V → SISState) (h : Set V) :
    sisInfectedInEdge σ h = Set.ncard {v : V | v ∈ h ∧ σ v = .I} := (rfl)

/-- Zero infected nodes in every hyperedge when `N_I(σ) = 0`. -/
theorem sisInfectedInEdge_eq_zero_of_count_zero {σ : V → SISState}
    (h0 : sisInfectedCount σ = 0) (h : Set V) : sisInfectedInEdge σ h = 0 := by
  rw [sisInfectedInEdge_def, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  intro v ⟨_, hvI⟩
  rw [sisInfectedCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  exact h0 (Finset.mem_univ v) hvI

/-- Hypergraph infection rate `r_v = τ ∑_{h ∈ H_v} f(N_h(σ))` at node `v` in SIS state `σ`. -/
noncomputable def sisNodeInfectionRate (H : Hypergraph V) (f : ℤ → ℝ) (τ : ℝ)
    (σ : V → SISState) (v : V) : ℝ :=
  τ * ∑ h ∈ incEdgeFinset H v, f (sisInfectedInEdge σ h : ℤ)

theorem sisNodeInfectionRate_def (H : Hypergraph V) (f : ℤ → ℝ) (τ : ℝ)
    (σ : V → SISState) (v : V) :
    sisNodeInfectionRate H f τ σ v =
      τ * ∑ h ∈ incEdgeFinset H v, f (sisInfectedInEdge σ h : ℤ) := (rfl)

/-- Total hypergraph infection weight `N_{SI}(σ) = ∑_{v : σ(v) = S} ∑_{h ∈ H_v} f(N_h(σ))`
across all susceptible nodes in SIS state `σ`. -/
noncomputable def sisTotalSI (H : Hypergraph V) (f : ℤ → ℝ) (σ : V → SISState) : ℝ :=
  ∑ v : V, if σ v = .S then ∑ h ∈ incEdgeFinset H v, f (sisInfectedInEdge σ h : ℤ) else 0

theorem sisTotalSI_def (H : Hypergraph V) (f : ℤ → ℝ) (σ : V → SISState) :
    sisTotalSI H f σ =
      ∑ v : V, if σ v = .S then
        ∑ h ∈ incEdgeFinset H v, f (sisInfectedInEdge σ h : ℤ)
      else 0 := (rfl)

theorem mul_sisTotalSI_eq_sum_nodeRate (H : Hypergraph V) (f : ℤ → ℝ) (τ : ℝ)
    (σ : V → SISState) :
    τ * sisTotalSI H f σ =
      ∑ v : V, if σ v = .S then sisNodeInfectionRate H f τ σ v else 0 := by
  rw [sisTotalSI_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> simp [sisNodeInfectionRate_def]

/-- Number of infected (`I`) nodes in state `σ : V → SISRState`. -/
def sisrInfectedCount (σ : V → SISRState) : ℕ :=
  (Finset.univ.filter (fun v ↦ σ v = .I)).card

theorem sisrInfectedCount_def (σ : V → SISRState) :
    sisrInfectedCount σ = (Finset.univ.filter (fun v ↦ σ v = .I)).card := (rfl)

/-- Number of susceptible (`S`) nodes in state `σ : V → SISRState`. -/
def sisrSusceptibleCount (σ : V → SISRState) : ℕ :=
  (Finset.univ.filter (fun v ↦ σ v = .S)).card

theorem sisrSusceptibleCount_def (σ : V → SISRState) :
    sisrSusceptibleCount σ = (Finset.univ.filter (fun v ↦ σ v = .S)).card := (rfl)

/-- Number of deactivated (`D`) nodes in state `σ : V → SISRState`. -/
def sisrDeactivatedCount (σ : V → SISRState) : ℕ :=
  (Finset.univ.filter (fun v ↦ σ v = .D)).card

theorem sisrDeactivatedCount_def (σ : V → SISRState) :
    sisrDeactivatedCount σ = (Finset.univ.filter (fun v ↦ σ v = .D)).card := (rfl)

/-- In the SISR model, `N_S(σ) + N_I(σ) + N_D(σ) = N`. -/
theorem sisrCounts_sum_eq_card (σ : V → SISRState) :
    sisrSusceptibleCount σ + sisrInfectedCount σ + sisrDeactivatedCount σ = Fintype.card V := by
  classical
  rw [sisrSusceptibleCount_def, sisrInfectedCount_def, sisrDeactivatedCount_def]
  have hSI : (Finset.univ.filter (fun v ↦ σ v = .S)).card +
      (Finset.univ.filter (fun v ↦ σ v = .I)).card =
      (Finset.univ.filter (fun v ↦ σ v = .S ∨ σ v = .I)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext v; simp [Finset.mem_union]
    · rw [Finset.disjoint_left]
      intro v hvS hvI
      simp only [Finset.mem_filter] at hvS hvI
      rw [hvS.2] at hvI
      cases hvI.2
  have hD : Finset.univ.filter (fun v ↦ σ v = .D) =
      Finset.univ.filter (fun v ↦ ¬ (σ v = .S ∨ σ v = .I)) := by
    ext v; cases h : σ v <;> simp [h]
  rw [hSI, hD]
  exact Finset.card_filter_add_card_filter_not (fun v ↦ σ v = .S ∨ σ v = .I)

theorem sisrInfectedCount_le_card (σ : V → SISRState) :
    sisrInfectedCount σ ≤ Fintype.card V := by
  have h := sisrCounts_sum_eq_card σ
  omega

theorem sisrSusceptibleCount_le_card (σ : V → SISRState) :
    sisrSusceptibleCount σ ≤ Fintype.card V := by
  have h := sisrCounts_sum_eq_card σ
  omega

theorem sisrDeactivatedCount_le_card (σ : V → SISRState) :
    sisrDeactivatedCount σ ≤ Fintype.card V := by
  have h := sisrCounts_sum_eq_card σ
  omega

@[simp]
theorem sisrInfectedCount_comp_swapSI (σ : V → SISRState) :
    sisrInfectedCount (swapSI ∘ σ) = sisrSusceptibleCount σ := by
  simp only [sisrInfectedCount_def, sisrSusceptibleCount_def, Function.comp_apply]
  congr 1; ext v; cases h : σ v <;> simp [h]

@[simp]
theorem sisrSusceptibleCount_comp_swapSI (σ : V → SISRState) :
    sisrSusceptibleCount (swapSI ∘ σ) = sisrInfectedCount σ := by
  simp only [sisrSusceptibleCount_def, sisrInfectedCount_def, Function.comp_apply]
  congr 1; ext v; cases h : σ v <;> simp [h]

@[simp]
theorem sisrDeactivatedCount_comp_swapSI (σ : V → SISRState) :
    sisrDeactivatedCount (swapSI ∘ σ) = sisrDeactivatedCount σ := by
  simp only [sisrDeactivatedCount_def, Function.comp_apply]
  congr 1; ext v; cases h : σ v <;> simp [h]

omit [Fintype V] in
/-- Number of infected (`I`) nodes inside hyperedge `h` in SISR state `σ`. -/
noncomputable def sisrInfectedInEdge (σ : V → SISRState) (h : Set V) : ℕ :=
  Set.ncard {v : V | v ∈ h ∧ σ v = .I}

omit [Fintype V] in
theorem sisrInfectedInEdge_def (σ : V → SISRState) (h : Set V) :
    sisrInfectedInEdge σ h = Set.ncard {v : V | v ∈ h ∧ σ v = .I} := (rfl)

theorem sisrInfectedInEdge_eq_zero_of_count_zero {σ : V → SISRState}
    (h0 : sisrInfectedCount σ = 0) (h : Set V) : sisrInfectedInEdge σ h = 0 := by
  rw [sisrInfectedInEdge_def, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  intro v ⟨_, hvI⟩
  rw [sisrInfectedCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  exact h0 (Finset.mem_univ v) hvI

/-- Hypergraph infection rate `r_v = τ ∑_{h ∈ H_v} f(N_h(σ))` at node `v` in SISR state `σ`. -/
noncomputable def sisrNodeInfectionRate (H : Hypergraph V) (f : ℤ → ℝ) (τ : ℝ)
    (σ : V → SISRState) (v : V) : ℝ :=
  τ * ∑ h ∈ incEdgeFinset H v, f (sisrInfectedInEdge σ h : ℤ)

theorem sisrNodeInfectionRate_def (H : Hypergraph V) (f : ℤ → ℝ) (τ : ℝ)
    (σ : V → SISRState) (v : V) :
    sisrNodeInfectionRate H f τ σ v =
      τ * ∑ h ∈ incEdgeFinset H v, f (sisrInfectedInEdge σ h : ℤ) := (rfl)

/-- Total hypergraph infection weight `N_{SI}(σ) = ∑_{v : σ(v) = S} ∑_{h ∈ H_v} f(N_h(σ))`
across all susceptible nodes in SISR state `σ`. -/
noncomputable def sisrTotalSI (H : Hypergraph V) (f : ℤ → ℝ) (σ : V → SISRState) : ℝ :=
  ∑ v : V, if σ v = .S then ∑ h ∈ incEdgeFinset H v, f (sisrInfectedInEdge σ h : ℤ) else 0

theorem sisrTotalSI_def (H : Hypergraph V) (f : ℤ → ℝ) (σ : V → SISRState) :
    sisrTotalSI H f σ =
      ∑ v : V, if σ v = .S then
        ∑ h ∈ incEdgeFinset H v, f (sisrInfectedInEdge σ h : ℤ)
      else 0 := (rfl)

theorem mul_sisrTotalSI_eq_sum_nodeRate (H : Hypergraph V) (f : ℤ → ℝ) (τ : ℝ)
    (σ : V → SISRState) :
    τ * sisrTotalSI H f σ =
      ∑ v : V, if σ v = .S then sisrNodeInfectionRate H f τ σ v else 0 := by
  rw [sisrTotalSI_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> simp [sisrNodeInfectionRate_def]

end CountsAndRates

end

/-! ### 5. State-space partitions `S^k` and `R^k` and combinatorial cardinalities -/

@[expose] public section

/-- State class `S^k` in the SIS model: all configurations `σ : V → SISState` with `k` infected
nodes (`k : ℤ`, empty when `k < 0` or `k > |V|`). -/
abbrev SISClass (V : Type*) [Fintype V] (k : ℤ) : Type _ :=
  {σ : V → SISState // (sisInfectedCount σ : ℤ) = k}

/-- State class `S^k` in the SISR model: all configurations `σ : V → SISRState` with `k` infected
(`I`) nodes (`k : ℤ`, empty when `k < 0` or `k > |V|`). -/
abbrev SISRClassI (V : Type*) [Fintype V] (k : ℤ) : Type _ :=
  {σ : V → SISRState // (sisrInfectedCount σ : ℤ) = k}

/-- State class `R^k` in the SISR model: all configurations `σ : V → SISRState` with `k`
susceptible (`S`) nodes (`k : ℤ`, empty when `k < 0` or `k > |V|`). -/
abbrev SISRClassS (V : Type*) [Fintype V] (k : ℤ) : Type _ :=
  {σ : V → SISRState // (sisrSusceptibleCount σ : ℤ) = k}

end

public section

section PartitionsEmpty

variable {V : Type*} [Fintype V]

theorem isEmpty_sisClass_of_neg {k : ℤ} (hk : k < 0) : IsEmpty (SISClass V k) :=
  ⟨fun σ ↦ by have := σ.2; omega⟩

theorem isEmpty_sisClass_of_gt {k : ℤ} (hk : (Fintype.card V : ℤ) < k) :
    IsEmpty (SISClass V k) :=
  ⟨fun σ ↦ by have := σ.2; have := sisInfectedCount_le_card σ.1; omega⟩

theorem isEmpty_sisrClassI_of_neg {k : ℤ} (hk : k < 0) : IsEmpty (SISRClassI V k) :=
  ⟨fun σ ↦ by have := σ.2; omega⟩

theorem isEmpty_sisrClassI_of_gt {k : ℤ} (hk : (Fintype.card V : ℤ) < k) :
    IsEmpty (SISRClassI V k) :=
  ⟨fun σ ↦ by have := σ.2; have := sisrInfectedCount_le_card σ.1; omega⟩

theorem isEmpty_sisrClassS_of_neg {k : ℤ} (hk : k < 0) : IsEmpty (SISRClassS V k) :=
  ⟨fun σ ↦ by have := σ.2; omega⟩

theorem isEmpty_sisrClassS_of_gt {k : ℤ} (hk : (Fintype.card V : ℤ) < k) :
    IsEmpty (SISRClassS V k) :=
  ⟨fun σ ↦ by have := σ.2; have := sisrSusceptibleCount_le_card σ.1; omega⟩

end PartitionsEmpty

section PartitionsExplicit

/-- Canonical equivalence between `SISClass V k` (for `k : ℕ`) and `k`-element subsets of `V`. -/
noncomputable def sisClassEquivPowersetCard (V : Type*) [Fintype V] (k : ℕ) :
    SISClass V (k : ℤ) ≃ (Finset.univ : Finset V).powersetCard k := by
  classical
  exact
    { toFun := fun σ ↦ ⟨Finset.univ.filter (fun v ↦ σ.1 v = .I),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          have h := σ.2
          rw [sisInfectedCount_def] at h
          omega⟩⟩
      invFun := fun s ↦ ⟨fun v ↦ if v ∈ s.1 then .I else .S, by
        rw [sisInfectedCount_def]
        have hfilt : Finset.univ.filter
            (fun v ↦ (if v ∈ s.1 then SISState.I else .S) = .I) = s.1 := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hv <;> simp [hv]
        rw [hfilt, (Finset.mem_powersetCard.mp s.2).2]⟩
      left_inv := fun σ ↦ by
        ext v
        dsimp only
        cases h : σ.1 v <;> simp [h]
      right_inv := fun s ↦ by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hv <;> simp [hv] }

/-- Cardinality of the SIS state class `SISClass V k` is `(Fintype.card V).choose k`. -/
theorem card_sisClass (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card (SISClass V (k : ℤ)) = (Fintype.card V).choose k := by
  classical
  rw [Fintype.card_congr (sisClassEquivPowersetCard V k), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ]

/-- Canonical bijection between `SISRClassI V k` and `SISRClassS V k` induced by swapping `S` and
`I` at every vertex. -/
def sisrClassEquiv (V : Type*) [Fintype V] (k : ℤ) :
    SISRClassI V k ≃ SISRClassS V k where
  toFun σ := ⟨swapSI ∘ σ.1, by rw [sisrSusceptibleCount_comp_swapSI]; exact σ.2⟩
  invFun σ := ⟨swapSI ∘ σ.1, by rw [sisrInfectedCount_comp_swapSI]; exact σ.2⟩
  left_inv σ := by ext v; simp
  right_inv σ := by ext v; simp

@[simp]
theorem sisrClassEquiv_apply {V : Type*} [Fintype V] (k : ℤ) (σ : SISRClassI V k) (v : V) :
    (sisrClassEquiv V k σ).1 v = swapSI (σ.1 v) := by
  unfold sisrClassEquiv
  rfl

@[simp]
theorem sisrClassEquiv_symm_apply {V : Type*} [Fintype V] (k : ℤ) (σ : SISRClassS V k) (v : V) :
    ((sisrClassEquiv V k).symm σ).1 v = swapSI (σ.1 v) := by
  unfold sisrClassEquiv
  rfl

/-- Auxiliary decomposition of `SISRClassI V (k : ℤ)` into the `k`-element infected subset and
the `D`-subset inside its complement `univ \ A`. -/
private noncomputable def sisrClassIEquivSigma (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    SISRClassI V (k : ℤ) ≃
      Σ s : (Finset.univ : Finset V).powersetCard k,
        ((Finset.univ \ s.1).powerset : Finset (Finset V)) := by
  classical
  exact
    { toFun := fun σ ↦
        ⟨⟨Finset.univ.filter (fun v ↦ σ.1 v = .I),
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            have h := σ.2; rw [sisrInfectedCount_def] at h; omega⟩⟩,
          ⟨Finset.univ.filter (fun v ↦ σ.1 v = .D),
            Finset.mem_powerset.mpr fun v hv ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
              simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
              exact fun hI ↦ by rw [hv] at hI; cases hI⟩⟩
      invFun := fun p ↦
        ⟨fun v ↦ if v ∈ p.1.1 then .I else if v ∈ p.2.1 then .D else .S, by
          rw [sisrInfectedCount_def]
          have hfilt : Finset.univ.filter
              (fun v ↦ (if v ∈ p.1.1 then SISRState.I else
                if v ∈ p.2.1 then .D else .S) = .I) = p.1.1 := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with hv hD <;> simp [hv]
          rw [hfilt, (Finset.mem_powersetCard.mp p.1.2).2]⟩
      left_inv := fun σ ↦ by
        ext v
        dsimp only
        cases h : σ.1 v <;> simp [h]
      right_inv := fun p ↦ by
        have hdisj : Disjoint p.1.1 p.2.1 := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have hp2 := Finset.mem_powerset.mp p.2.2 hv2
          exact (Finset.mem_sdiff.mp hp2).2 hv1
        have hfst : Finset.univ.filter (fun v ↦
            (if v ∈ p.1.1 then SISRState.I else if v ∈ p.2.1 then .D else .S) = .I) = p.1.1 := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hv1 hv2 <;> simp [hv1]
        have hsnd : Finset.univ.filter (fun v ↦
            (if v ∈ p.1.1 then SISRState.I else if v ∈ p.2.1 then .D else .S) = .D) = p.2.1 := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hv1 hv2
          · simp [Finset.disjoint_left.mp hdisj hv1]
          · simp [hv2]
          · simp [hv2]
        refine Sigma.ext (Subtype.ext hfst) ?_
        rw [Subtype.heq_iff_coe_eq]
        · exact hsnd
        · intro B
          dsimp only
          rw [hfst] }

/-- Cardinality of `SISRClassI V k` is `2 ^ (N - k) * choose N k`. -/
theorem card_sisrClassI (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card (SISRClassI V (k : ℤ)) =
      2 ^ (Fintype.card V - k) * (Fintype.card V).choose k := by
  classical
  rw [Fintype.card_congr (sisrClassIEquivSigma V k), Fintype.card_sigma]
  have hterm : ∀ s : (Finset.univ : Finset V).powersetCard k,
      Fintype.card ((Finset.univ \ s.1).powerset : Finset (Finset V)) =
        2 ^ (Fintype.card V - k) := by
    intro s
    rw [Fintype.card_coe, Finset.card_powerset,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      (Finset.mem_powersetCard.mp s.2).2]
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, mul_comm]

/-- Cardinality of `SISRClassS V k` is `2 ^ (N - k) * choose N k`. -/
theorem card_sisrClassS (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card (SISRClassS V (k : ℤ)) =
      2 ^ (Fintype.card V - k) * (Fintype.card V).choose k := by
  rw [← Fintype.card_congr (sisrClassEquiv V (k : ℤ)), card_sisrClassI V k]

end PartitionsExplicit

section Partitions

variable {V : Type*} [Fintype V]

private theorem sum_subtype_fiberwise {Ω : Type*} [Fintype Ω]
    (cnt : Ω → ℕ) (hcnt : ∀ ω, cnt ω ≤ Fintype.card V) (g : Ω → ℝ) :
    ∑ ω : Ω, g ω =
      ∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V),
        ∑ ω : {ω : Ω // (cnt ω : ℤ) = k}, g ω.1 := by
  classical
  have h1 : ∑ ω : Ω, g ω =
      ∑ k ∈ Finset.range (Fintype.card V + 1),
        ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ cnt ω = k), g ω := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := cnt)
      (fun ω _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hcnt ω)))]
  rw [h1]
  refine Finset.sum_bij (fun k _ ↦ (k : ℤ))
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨Int.natCast_nonneg k,
      by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩)
    (fun _ _ _ _ h ↦ Int.ofNat.inj h)
    (fun k hk ↦ ⟨k.toNat, Finset.mem_range.mpr (by
      have := Finset.mem_Icc.mp hk
      omega), by have := Finset.mem_Icc.mp hk; omega⟩)
    (fun k _ ↦ ?_)
  rw [← Finset.sum_coe_sort (Finset.univ.filter (fun ω : Ω ↦ cnt ω = k))]
  refine Finset.sum_equiv
    { toFun := fun ω ↦ ⟨ω.1, by simp [(Finset.mem_filter.mp ω.2).2]⟩
      invFun := fun ω ↦ ⟨ω.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        exact Int.ofNat.inj ω.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (fun _ ↦ by simp) (fun _ _ ↦ rfl)

/-- Partition sum over SIS classes `S^k` (`0 ≤ k ≤ N`). -/
theorem sum_sis_eq_sum_class [DecidableEq V] (g : (V → SISState) → ℝ) :
    ∑ σ : V → SISState, g σ =
      ∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V), ∑ σ : SISClass V k, g σ.1 :=
  sum_subtype_fiberwise sisInfectedCount sisInfectedCount_le_card g

/-- Partition sum over SISR classes `S^k` (`0 ≤ k ≤ N`). -/
theorem sum_sisr_eq_sum_classI [DecidableEq V] (g : (V → SISRState) → ℝ) :
    ∑ σ : V → SISRState, g σ =
      ∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V), ∑ σ : SISRClassI V k, g σ.1 :=
  sum_subtype_fiberwise sisrInfectedCount sisrInfectedCount_le_card g

/-- Partition sum over SISR classes `R^k` (`0 ≤ k ≤ N`). -/
theorem sum_sisr_eq_sum_classS [DecidableEq V] (g : (V → SISRState) → ℝ) :
    ∑ σ : V → SISRState, g σ =
      ∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V), ∑ σ : SISRClassS V k, g σ.1 :=
  sum_subtype_fiberwise sisrSusceptibleCount sisrSusceptibleCount_le_card g

end Partitions

/-! ### 6. Expected values `[S]`, `[I]`, `[D]`, `[SI]` and conservation laws -/

section Expectations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Expected susceptible count `[S]` in the SIS model under weights `p`. -/
def sisExpectedS (p : (V → SISState) → ℝ) : ℝ :=
  ∑ σ : V → SISState, (sisSusceptibleCount σ : ℝ) * p σ

theorem sisExpectedS_def (p : (V → SISState) → ℝ) :
    sisExpectedS p = ∑ σ : V → SISState, (sisSusceptibleCount σ : ℝ) * p σ := (rfl)

/-- Expected infected count `[I]` in the SIS model under weights `p`. -/
def sisExpectedI (p : (V → SISState) → ℝ) : ℝ :=
  ∑ σ : V → SISState, (sisInfectedCount σ : ℝ) * p σ

theorem sisExpectedI_def (p : (V → SISState) → ℝ) :
    sisExpectedI p = ∑ σ : V → SISState, (sisInfectedCount σ : ℝ) * p σ := (rfl)

/-- Expected total infection weight `[SI]` in the SIS model under weights `p`. -/
noncomputable def sisExpectedSI (H : Hypergraph V) (f : ℤ → ℝ) (p : (V → SISState) → ℝ) : ℝ :=
  ∑ σ : V → SISState, sisTotalSI H f σ * p σ

theorem sisExpectedSI_def (H : Hypergraph V) (f : ℤ → ℝ) (p : (V → SISState) → ℝ) :
    sisExpectedSI H f p = ∑ σ : V → SISState, sisTotalSI H f σ * p σ := (rfl)

theorem sisExpectedS_add_sisExpectedI (p : (V → SISState) → ℝ) :
    sisExpectedS p + sisExpectedI p = (Fintype.card V : ℝ) * ∑ σ : V → SISState, p σ := by
  rw [sisExpectedS_def, sisExpectedI_def, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have h := sisSusceptibleCount_add_sisInfectedCount σ
  have hr : (sisSusceptibleCount σ : ℝ) + (sisInfectedCount σ : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast h
  rw [← add_mul, hr]

theorem sisExpectedS_add_sisExpectedI_of_isProbDist {p : (V → SISState) → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    sisExpectedS p + sisExpectedI p = (Fintype.card V : ℝ) := by
  rw [sisExpectedS_add_sisExpectedI, hp.sum_eq_one, mul_one]

theorem sisExpectedI_eq_sum_class (p : (V → SISState) → ℝ) :
    sisExpectedI p =
      ∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V), (k : ℝ) * ∑ σ : SISClass V k, p σ.1 := by
  rw [sisExpectedI_def, sum_sis_eq_sum_class]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hk : (sisInfectedCount σ.1 : ℝ) = (k : ℝ) := by exact_mod_cast σ.2
  rw [hk]

theorem sisExpectedS_eq_sum_class (p : (V → SISState) → ℝ) :
    sisExpectedS p =
      ∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V),
        ((Fintype.card V : ℝ) - k) * ∑ σ : SISClass V k, p σ.1 := by
  rw [sisExpectedS_def, sum_sis_eq_sum_class]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsum := sisSusceptibleCount_add_sisInfectedCount σ.1
  have hk : (sisInfectedCount σ.1 : ℤ) = k := σ.2
  have hs : (sisSusceptibleCount σ.1 : ℝ) = (Fintype.card V : ℝ) - k := by
    have hs1 : (sisSusceptibleCount σ.1 : ℤ) + (sisInfectedCount σ.1 : ℤ) =
        (Fintype.card V : ℤ) := by exact_mod_cast hsum
    have hs2 : (sisSusceptibleCount σ.1 : ℤ) = (Fintype.card V : ℤ) - k := by omega
    exact_mod_cast hs2
  rw [hs]

theorem sisExpectedSI_eq_sum_class (H : Hypergraph V) (f : ℤ → ℝ) (p : (V → SISState) → ℝ) :
    sisExpectedSI H f p =
      ∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V),
        ∑ σ : SISClass V k, sisTotalSI H f σ.1 * p σ.1 := by
  rw [sisExpectedSI_def, sum_sis_eq_sum_class]

/-- Expected susceptible count `[S]` in the SISR model under weights `p`. -/
def sisrExpectedS (p : (V → SISRState) → ℝ) : ℝ :=
  ∑ σ : V → SISRState, (sisrSusceptibleCount σ : ℝ) * p σ

theorem sisrExpectedS_def (p : (V → SISRState) → ℝ) :
    sisrExpectedS p = ∑ σ : V → SISRState, (sisrSusceptibleCount σ : ℝ) * p σ := (rfl)

/-- Expected infected count `[I]` in the SISR model under weights `p`. -/
def sisrExpectedI (p : (V → SISRState) → ℝ) : ℝ :=
  ∑ σ : V → SISRState, (sisrInfectedCount σ : ℝ) * p σ

theorem sisrExpectedI_def (p : (V → SISRState) → ℝ) :
    sisrExpectedI p = ∑ σ : V → SISRState, (sisrInfectedCount σ : ℝ) * p σ := (rfl)

/-- Expected deactivated count `[D]` in the SISR model under weights `p`. -/
def sisrExpectedD (p : (V → SISRState) → ℝ) : ℝ :=
  ∑ σ : V → SISRState, (sisrDeactivatedCount σ : ℝ) * p σ

theorem sisrExpectedD_def (p : (V → SISRState) → ℝ) :
    sisrExpectedD p = ∑ σ : V → SISRState, (sisrDeactivatedCount σ : ℝ) * p σ := (rfl)

/-- Expected total infection weight `[SI]` in the SISR model under weights `p`. -/
noncomputable def sisrExpectedSI (H : Hypergraph V) (f : ℤ → ℝ) (p : (V → SISRState) → ℝ) : ℝ :=
  ∑ σ : V → SISRState, sisrTotalSI H f σ * p σ

theorem sisrExpectedSI_def (H : Hypergraph V) (f : ℤ → ℝ) (p : (V → SISRState) → ℝ) :
    sisrExpectedSI H f p = ∑ σ : V → SISRState, sisrTotalSI H f σ * p σ := (rfl)

theorem sisrExpectedS_add_sisrExpectedI_add_sisrExpectedD (p : (V → SISRState) → ℝ) :
    sisrExpectedS p + sisrExpectedI p + sisrExpectedD p =
      (Fintype.card V : ℝ) * ∑ σ : V → SISRState, p σ := by
  rw [sisrExpectedS_def, sisrExpectedI_def, sisrExpectedD_def,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have h := sisrCounts_sum_eq_card σ
  have hr : (sisrSusceptibleCount σ : ℝ) + (sisrInfectedCount σ : ℝ) +
      (sisrDeactivatedCount σ : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast h
  rw [← add_mul, ← add_mul, hr]

theorem sisrExpectedS_add_sisrExpectedI_add_sisrExpectedD_of_isProbDist
    {p : (V → SISRState) → ℝ} (hp : ProbabilityTheory.IsProbDist p) :
    sisrExpectedS p + sisrExpectedI p + sisrExpectedD p = (Fintype.card V : ℝ) := by
  rw [sisrExpectedS_add_sisrExpectedI_add_sisrExpectedD, hp.sum_eq_one, mul_one]

theorem sisrExpectedI_eq_sum_classI (p : (V → SISRState) → ℝ) :
    sisrExpectedI p =
      ∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V), (k : ℝ) * ∑ σ : SISRClassI V k, p σ.1 := by
  rw [sisrExpectedI_def, sum_sisr_eq_sum_classI]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hk : (sisrInfectedCount σ.1 : ℝ) = (k : ℝ) := by exact_mod_cast σ.2
  rw [hk]

theorem sisrExpectedS_eq_sum_classS (p : (V → SISRState) → ℝ) :
    sisrExpectedS p =
      ∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V), (k : ℝ) * ∑ σ : SISRClassS V k, p σ.1 := by
  rw [sisrExpectedS_def, sum_sisr_eq_sum_classS]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hk : (sisrSusceptibleCount σ.1 : ℝ) = (k : ℝ) := by exact_mod_cast σ.2
  rw [hk]

theorem sisrExpectedSI_eq_sum_classI (H : Hypergraph V) (f : ℤ → ℝ) (p : (V → SISRState) → ℝ) :
    sisrExpectedSI H f p =
      ∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V),
        ∑ σ : SISRClassI V k, sisrTotalSI H f σ.1 * p σ.1 := by
  rw [sisrExpectedSI_def, sum_sisr_eq_sum_classI]

theorem sisrExpectedSI_eq_sum_classS (H : Hypergraph V) (f : ℤ → ℝ) (p : (V → SISRState) → ℝ) :
    sisrExpectedSI H f p =
      ∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card V),
        ∑ σ : SISRClassS V k, sisrTotalSI H f σ.1 * p σ.1 := by
  rw [sisrExpectedSI_def, sum_sisr_eq_sum_classS]

end Expectations

/-! ### 7. Continuous-time Markov forward semigroup bridge -/

section MarkovSemigroup

variable {Ω : Type*} [Fintype Ω]

/-- Forward distribution evolution `t ↦ p₀ ᵥ* exp(t • Q)` preserves `IsProbDist` for `t ≥ 0`
whenever `Q` is a Markov generator. -/
theorem isProbDist_forwardSemigroup [DecidableEq Ω] {Q : Matrix Ω Ω ℝ} (hQ : Q.IsMarkovGenerator)
    {p₀ : Ω → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsProbDist (p₀ ᵥ* NormedSpace.exp (t • Q)) :=
  Matrix.isProbDist_vecMul_exp_smul hQ ht hp₀

/-- The forward semigroup `t ↦ p₀ ᵥ* exp(t • Q)` satisfies the Kolmogorov forward ODE
`dX/dt = Qᵀ *ᵥ X` at every `t : ℝ`. -/
theorem hasDerivAt_forwardSemigroup [DecidableEq Ω] (Q : Matrix Ω Ω ℝ) (p₀ : Ω → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ p₀ ᵥ* NormedSpace.exp (u • Q))
      (Qᵀ *ᵥ (p₀ ᵥ* NormedSpace.exp (t • Q))) t := by
  have hmat := Matrix.hasDerivAt_exp_smul Q t
  rw [hasDerivAt_pi]
  intro j
  have hcomp : ∀ i ∈ (Finset.univ : Finset Ω),
      HasDerivAt (fun u : ℝ ↦ p₀ i * NormedSpace.exp (u • Q) i j)
        (p₀ i * (NormedSpace.exp (t • Q) * Q) i j) t := fun i _ ↦ by
    have hij := (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hmat) i)) j
    exact hij.const_mul (p₀ i)
  have hsum := HasDerivAt.fun_sum hcomp
  refine hsum.congr_deriv ?_
  simp only [Matrix.mulVec, Matrix.vecMul, Matrix.transpose_apply, dotProduct, Matrix.mul_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Derivative of a linear observable `∑ ω, w ω * X t ω` along any solution of the forward ODE
`dX/dt = P *ᵥ X`. -/
theorem hasDerivAt_observable_of_forwardODE {P : Matrix Ω Ω ℝ} {X : ℝ → Ω → ℝ}
    (t : ℝ) (hode : HasDerivAt X (P *ᵥ X t) t) (w : Ω → ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∑ ω : Ω, w ω * X u ω)
      (∑ ω' : Ω, (∑ ω : Ω, w ω * P ω ω') * X t ω') t := by
  have hcoord : ∀ ω ∈ (Finset.univ : Finset Ω),
      HasDerivAt (fun u : ℝ ↦ w ω * X u ω) (w ω * (P *ᵥ X t) ω) t := fun ω _ ↦
    (hasDerivAt_pi.mp hode ω).const_mul (w ω)
  have hsum := HasDerivAt.fun_sum hcoord
  refine hsum.congr_deriv ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  ring

end MarkovSemigroup

end

end Papers.arxiv_2112_15427
