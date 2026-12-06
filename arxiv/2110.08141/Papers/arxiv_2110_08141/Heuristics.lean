module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juncheng Li, Trivikram Dokka, Guglielmo
   Lulli, Fabrizio Lacalandra, "Data-driven Heuristics for DC optimal transmission switching
   problem", arXiv:2110.08141, https://arxiv.org/abs/2110.08141. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2110_08141.Model

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Data-Driven Big-$M$ Heuristics: $k$-Shortest-Path ($k$SP) and $k$-Nearest-Neighbor ($k$NN)

This module formalizes the two polynomial-time data-driven heuristic algorithms proposed in
`arXiv:2110.08141` to compute branch big-$M$ parameters $M_e$ for the linearized DC Optimal
Transmission Switching (DC OTS) formulation, together with the IEEE 14-bus illustrative trace
and the computational evaluation metrics from Section 4 and Appendix A.

## Main declarations

- `DCOTSNetwork.branchPathWeight`, `DCOTSNetwork.branchListWeight`: branch shortest-path weight
  $\bar{f}_e / B_e$ and cumulative path weight $w(P) = \sum_{e \in P} \bar{f}_e / B_e$.
- `KSPParams`, `KSPSolverOracle`, `KSPState`, `kspStep`, `runKSPForEdge`, `runKSP`: Algorithm 3.1
  ($k$-shortest-path big-$M$ heuristic) with shadow-price ordering (Fuller et al., 2012),
  single-edge removal checks, and dual minimal infeasible subsystem (`dualMIS`) pair-removal
  recovery.
- `runKSPForEdge_kOut_bounds`, `runKSPForEdge_activeEdges_subset`,
  `runKSPForEdge_bigM_formula`: termination index bounds $1 + l \leq k_{\mathrm{out}} \leq
  \max(1, k_{\max}) + l$, active-edge invariant, and output formula $M_e = w(P_e^{k_{\mathrm{out}}})
  B_e$.
- `ieee14_edge34_ksp_trace`: formal verification of the 2-iteration $k$SP execution on branch
  $(3,4)$ of the IEEE 14-bus benchmark (Section 3.3) terminating with $k_{3,4} = 6$.
- `DCOTSNetwork.edgeNodeDist`, `DCOTSNetwork.knnNeighborhood`, `DCOTSNetwork.knnNeighborhood_mono`,
  `DCOTSNetwork.self_mem_knnNeighborhood`: hop-distance $k$-neighborhood $N_{ij}$ of a branch
  and its monotonicity and self-membership properties.
- `KNNParams`, `KNNSample`, `knnBigMFromSamples`, `knnBigMFromSamples_nonneg`,
  `knnBigMFromSamples_le_longestPath`: Algorithm 3.2 ($k$-nearest-neighbor simulation heuristic)
  and bounds $0 \leq M_e \leq w(P_e^L) B_e$.
- `relativeGap`, `relativeGap_le_zero_iff`, `relativeGap_lt_zero_iff`, `bigMRatio`,
  `bigMRatio_mem_Icc`: Section 4 relative objective gap $(z_m - z_{LP}) / z_{LP}$ and Appendix A
  big-$M$ ratio $M_e / M_e^{\mathrm{LWP}}$.

## Source correspondence

- `OTS_paper.tex` (`arXiv:2110.08141`):
  - Section 3.1, Algorithm 3.1.
  - Section 3.2, Algorithm 3.2.
  - Section 3.3, IEEE 14-bus illustrative example on edge $(3,4)$.
  - Section 4.1, relative gap $(z_m - z_{LP}) / z_{LP}$.
  - Appendix A, big-$M$ ratio $M_e / M_e^{\mathrm{LWP}}$.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_08141

open Finset

public section

section KSPHeuristic

universe u v

/-- Branch shortest-path weight $\bar{f}_e / B_e$ arising from the path angle-difference bound
in DC OPF. -/
@[expose] noncomputable def DCOTSNetwork.branchPathWeight {N : Type u} {E : Type v}
    (net : DCOTSNetwork N E) (e : E) : ℝ :=
  net.flowLimit e / net.susceptance e

lemma DCOTSNetwork.branchPathWeight_def {N : Type u} {E : Type v}
    (net : DCOTSNetwork N E) (e : E) :
    net.branchPathWeight e = net.flowLimit e / net.susceptance e :=
  rfl

/-- Total path weight $w(P) = \sum_{e \in P} \bar{f}_e / B_e$ of a sequence of branches $P$. -/
@[expose] noncomputable def DCOTSNetwork.branchListWeight {N : Type u} {E : Type v}
    (net : DCOTSNetwork N E) (path : List E) : ℝ :=
  (path.map net.branchPathWeight).sum

lemma DCOTSNetwork.branchListWeight_def {N : Type u} {E : Type v}
    (net : DCOTSNetwork N E) (path : List E) :
    net.branchListWeight path = (path.map net.branchPathWeight).sum :=
  rfl

@[simp]
lemma DCOTSNetwork.branchListWeight_nil {N : Type u} {E : Type v}
    (net : DCOTSNetwork N E) :
    net.branchListWeight [] = 0 :=
  rfl

@[simp]
lemma DCOTSNetwork.branchListWeight_cons {N : Type u} {E : Type v}
    (net : DCOTSNetwork N E) (e : E) (path : List E) :
    net.branchListWeight (e :: path) = net.branchPathWeight e + net.branchListWeight path :=
  rfl

/-- Tuning parameters $(k_{\max}, e_{\max}, l)$ of the $k$-shortest-path ($k$SP) heuristic
(Algorithm 3.1). -/
@[ext]
structure KSPParams where
  /-- Maximum path rank $k_{\max}$ scanned by the loop `while k < kMax`. -/
  kMax : ℕ
  /-- Maximum number $e_{\max}$ of single-edge removals tested on each shortest path. -/
  eMax : ℕ
  /-- Offset $l$ added to the stopping rank $k$ (`k_out = k + l`) to enlarge $M_e$. -/
  offsetL : ℕ

/-- Operational subroutines invoked by Algorithm 3.1 on a power network with branch set $E$:
1. `kthPath e k`: the $k$-th shortest weighted path $P_e^k$ between the endpoints of $e$.
2. `opfShadowPrices E'`: solves reduced DC OPF on $G(N; E')$, returning `some α` with branch
   shadow prices $\alpha_a = (\pi_i - \pi_j) f_a$ when feasible and `none` when infeasible.
3. `dualMIS E'`: solves the dual minimal infeasible subsystem LP on an infeasible reduced
   network $G(N; E')$ and returns the branches with nonzero dual equality multipliers. -/
@[ext]
structure KSPSolverOracle (E : Type v) where
  /-- $k$-th shortest path $P_e^k$ for target branch $e$ and rank $k \geq 1$. -/
  kthPath : E → ℕ → List E
  /-- Reduced DC OPF feasibility and shadow-price evaluator on active branch subset $E'$. -/
  opfShadowPrices : Finset E → Option (E → ℝ)
  /-- Dual MIS candidate branch extractor on an infeasible active branch subset $E'$. -/
  dualMIS : Finset E → List E

/-- Internal state of Algorithm 3.1 for a target branch: the active edge subset
$E_{\mathrm{cur}} \subseteq E$ and the current shadow-price vector $\alpha^{k-1}$. -/
@[ext]
structure KSPState (E : Type v) where
  /-- Currently active branches in $G(N; E_{\mathrm{cur}})$. -/
  activeEdges : Finset E
  /-- Current shadow prices $\alpha_a^{k-1}$ for each branch $a \in E$. -/
  shadowPrice : E → ℝ

/-- Order a list of branches from smallest to largest shadow price $\alpha_a$. -/
@[expose] noncomputable def sortByShadowPrice {E : Type v} (α : E → ℝ) (edges : List E) : List E :=
  edges.insertionSort (fun a b ↦ decide (α a ≤ α b))

lemma sortByShadowPrice_def {E : Type v} (α : E → ℝ) (edges : List E) :
    sortByShadowPrice α edges = edges.insertionSort (fun a b ↦ decide (α a ≤ α b)) :=
  rfl

/-- Scan candidate single-edge removals in order and return the first branch $j$ whose removal
leaves reduced DC OPF feasible together with its updated shadow-price vector. -/
@[expose] def findFirstFeasibleSingle {E : Type v} [DecidableEq E]
    (oracle : KSPSolverOracle E) (active : Finset E) :
    List E → Option (E × (E → ℝ))
  | [] => none
  | j :: js =>
      match oracle.opfShadowPrices (active.erase j) with
      | some α' => some (j, α')
      | none => findFirstFeasibleSingle oracle active js

/-- Scan candidate second-edge removals $h_v$ in order after removing $j_1$ and return the first
branch $h_v$ making reduced DC OPF on $G(N; E_{\mathrm{cur}} \setminus \{j_1, h_v\})$ feasible
together with its updated shadow-price vector. -/
@[expose] def findFirstFeasiblePair {E : Type v} [DecidableEq E]
    (oracle : KSPSolverOracle E) (active : Finset E) (j₁ : E) :
    List E → Option (E × (E → ℝ))
  | [] => none
  | h :: hs =>
      match oracle.opfShadowPrices ((active.erase j₁).erase h) with
      | some α' => some (h, α')
      | none => findFirstFeasiblePair oracle active j₁ hs

/-- One iteration of the `while k < kMax` loop in Algorithm 3.1 at path rank $k$ for target
branch $e$. Returns `some st'` to proceed to rank $k + 1$ with updated state `st'`, or `none`
when the $k$-th shortest path is certified must-on-service and the loop exits to output. -/
@[expose] noncomputable def kspStep {E : Type v} [DecidableEq E]
    (params : KSPParams) (oracle : KSPSolverOracle E)
    (e : E) (k : ℕ) (st : KSPState E) : Option (KSPState E) :=
  let path := oracle.kthPath e k
  if ∀ edge ∈ path, edge ∈ st.activeEdges then
    let sortedPath := sortByShadowPrice st.shadowPrice path
    match findFirstFeasibleSingle oracle st.activeEdges (sortedPath.take params.eMax) with
    | some (j, α') =>
        some { activeEdges := st.activeEdges.erase j, shadowPrice := α' }
    | none =>
        match sortedPath with
        | [] => none
        | j₁ :: _ =>
            let candSorted :=
              sortByShadowPrice st.shadowPrice (oracle.dualMIS (st.activeEdges.erase j₁))
            match findFirstFeasiblePair oracle st.activeEdges j₁ candSorted with
            | some (h, α') =>
                some { activeEdges := (st.activeEdges.erase j₁).erase h, shadowPrice := α' }
            | none => none
  else
    some st

private lemma kspStep_activeEdges_subset {E : Type v} [DecidableEq E]
    (params : KSPParams) (oracle : KSPSolverOracle E)
    (e : E) (k : ℕ) {st st' : KSPState E}
    (hstep : kspStep params oracle e k st = some st') :
    st'.activeEdges ⊆ st.activeEdges := by
  dsimp only [kspStep] at hstep
  split_ifs at hstep with hall
  · cases h1 : findFirstFeasibleSingle oracle st.activeEdges
        ((sortByShadowPrice st.shadowPrice (oracle.kthPath e k)).take params.eMax) with
    | some res =>
        rw [h1] at hstep
        rcases res with ⟨j, α'⟩
        cases hstep
        exact erase_subset j st.activeEdges
    | none =>
        rw [h1] at hstep
        cases hs : sortByShadowPrice st.shadowPrice (oracle.kthPath e k) with
        | nil =>
            rw [hs] at hstep
            cases hstep
        | cons j₁ rest =>
            rw [hs] at hstep
            dsimp only at hstep
            cases h2 : findFirstFeasiblePair oracle st.activeEdges j₁
                (sortByShadowPrice st.shadowPrice (oracle.dualMIS (st.activeEdges.erase j₁))) with
            | some res =>
                rw [h2] at hstep
                rcases res with ⟨h, α'⟩
                cases hstep
                exact (erase_subset h _).trans (erase_subset j₁ st.activeEdges)
            | none =>
                rw [h2] at hstep
                cases hstep
  · cases hstep
    exact Subset.rfl

/-- Execute remaining iterations of the `while k < kMax` loop in Algorithm 3.1 from rank $k$
with step budget `fuel`, returning `(k_stop, st_final)`. -/
@[expose] noncomputable def kspLoop {E : Type v} [DecidableEq E]
    (params : KSPParams) (oracle : KSPSolverOracle E) (e : E) :
    ℕ → ℕ → KSPState E → ℕ × KSPState E
  | 0, k, st => (k, st)
  | fuel + 1, k, st =>
      if k < params.kMax then
        match kspStep params oracle e k st with
        | some st' => kspLoop params oracle e fuel (k + 1) st'
        | none => (k, st)
      else
        (k, st)

private lemma kspLoop_fst_bounds {E : Type v} [DecidableEq E]
    (params : KSPParams) (oracle : KSPSolverOracle E) (e : E)
    (fuel k : ℕ) (st : KSPState E) (hk : k ≤ max 1 params.kMax) :
    k ≤ (kspLoop params oracle e fuel k st).1 ∧
      (kspLoop params oracle e fuel k st).1 ≤ max 1 params.kMax := by
  induction fuel generalizing k st with
  | zero =>
      exact ⟨le_rfl, hk⟩
  | succ fuel ih =>
      simp only [kspLoop]
      split_ifs with hlt
      · cases hstep : kspStep params oracle e k st with
        | none =>
            exact ⟨le_rfl, hk⟩
        | some st' =>
            have hk1 : k + 1 ≤ max 1 params.kMax := le_max_of_le_right hlt
            obtain ⟨hlo, hhi⟩ := ih (k + 1) st' hk1
            exact ⟨Nat.le_of_succ_le hlo, hhi⟩
      · exact ⟨le_rfl, hk⟩

private lemma kspLoop_activeEdges_subset {E : Type v} [DecidableEq E]
    (params : KSPParams) (oracle : KSPSolverOracle E) (e : E)
    (fuel k : ℕ) (st : KSPState E) :
    (kspLoop params oracle e fuel k st).2.activeEdges ⊆ st.activeEdges := by
  induction fuel generalizing k st with
  | zero =>
      exact Subset.rfl
  | succ fuel ih =>
      simp only [kspLoop]
      split_ifs with hlt
      · cases hstep : kspStep params oracle e k st with
        | none =>
            exact Subset.rfl
        | some st' =>
            exact (ih (k + 1) st').trans (kspStep_activeEdges_subset params oracle e k hstep)
      · exact Subset.rfl

/-- Execute Algorithm 3.1 ($k$SP heuristic) for a single target branch $e$, returning the triple
`(k_out, M_e, E_final)` consisting of the selected path rank $k_{\mathrm{out}} = k_{\mathrm{stop}}
+ l$, the big-$M$ value $M_e = w(P_e^{k_{\mathrm{out}}}) B_e$, and the final active edge set. -/
@[expose] noncomputable def runKSPForEdge {N : Type u} {E : Type v} [Fintype E] [DecidableEq E]
    (net : DCOTSNetwork N E) (params : KSPParams) (oracle : KSPSolverOracle E) (e : E) :
    ℕ × ℝ × Finset E :=
  let st₀ : KSPState E :=
    { activeEdges := univ
      shadowPrice := (oracle.opfShadowPrices univ).getD (fun _ ↦ 0) }
  let res := kspLoop params oracle e (params.kMax - 1) 1 st₀
  let kOut := res.1 + params.offsetL
  (kOut, net.branchListWeight (oracle.kthPath e kOut) * net.susceptance e, res.2.activeEdges)

/-- Execute Algorithm 3.1 ($k$SP heuristic) across every branch $e \in E$ to produce the full
big-$M$ vector $M : E \to \mathbb{R}$. -/
@[expose] noncomputable def runKSP {N : Type u} {E : Type v} [Fintype E] [DecidableEq E]
    (net : DCOTSNetwork N E) (params : KSPParams) (oracle : KSPSolverOracle E) (e : E) : ℝ :=
  (runKSPForEdge net params oracle e).2.1

/-- The output path rank $k_{\mathrm{out}}$ of Algorithm 3.1 always satisfies
$1 + l \leq k_{\mathrm{out}} \leq \max(1, k_{\max}) + l$. -/
theorem runKSPForEdge_kOut_bounds {N : Type u} {E : Type v} [Fintype E] [DecidableEq E]
    (net : DCOTSNetwork N E) (params : KSPParams) (oracle : KSPSolverOracle E) (e : E) :
    1 + params.offsetL ≤ (runKSPForEdge net params oracle e).1 ∧
      (runKSPForEdge net params oracle e).1 ≤ max 1 params.kMax + params.offsetL := by
  dsimp only [runKSPForEdge]
  obtain ⟨hlo, hhi⟩ := kspLoop_fst_bounds params oracle e (params.kMax - 1) 1 _ (le_max_left 1 _)
  exact ⟨Nat.add_le_add_right hlo _, Nat.add_le_add_right hhi _⟩

/-- The final active branch set maintained by Algorithm 3.1 is a subset of `Finset.univ`. -/
theorem runKSPForEdge_activeEdges_subset {N : Type u} {E : Type v} [Fintype E] [DecidableEq E]
    (net : DCOTSNetwork N E) (params : KSPParams) (oracle : KSPSolverOracle E) (e : E) :
    (runKSPForEdge net params oracle e).2.2 ⊆ univ := by
  show (runKSPForEdge net params oracle e).2.2 ⊆ univ
  dsimp only [runKSPForEdge]
  exact kspLoop_activeEdges_subset params oracle e (params.kMax - 1) 1 _

/-- The big-$M$ value returned by Algorithm 3.1 equals $w(P_e^{k_{\mathrm{out}}}) B_e$. -/
theorem runKSPForEdge_bigM_formula {N : Type u} {E : Type v} [Fintype E] [DecidableEq E]
    (net : DCOTSNetwork N E) (params : KSPParams) (oracle : KSPSolverOracle E) (e : E) :
    let out := runKSPForEdge net params oracle e
    out.2.1 = net.branchListWeight (oracle.kthPath e out.1) * net.susceptance e :=
  rfl

/-- Section 3.3 illustrative trace of Algorithm 3.1 on edge $(3,4)$ of the IEEE 14-bus system
with parameters $k_{\max} = 5$, $e_{\max} = 3$, $l = 1$:
- Iteration $k = 1$: $P_{(3,4)}^1 = [(3,4)]$; removing $(3,4)$ makes DC OPF infeasible,
  `dualMIS((3,4))` orders candidates `[(4,5), (2,4), (6,11), (1,2)]` by increasing $\alpha^0$,
  and pair removal $\{(3,4), (1,2)\}$ restores DC OPF feasibility.
- Iteration $k = 2$: $P_{(3,4)}^2 = [(3,2), (2,4)]$ is ordered `[(2,4), (3,2)]` by $\alpha^1$;
  removing $(2,4)$ is infeasible while removing $(3,2)$ is feasible.
- Iterations $k = 3, 4$: subsequent shortest paths contain already-removed branches and are
  skipped until $k = 5 = k_{\max}$, outputting $k_{3,4} = 6$ and
  $M_{3,4} = w(P_{3,4}^6) B_{3,4}$. -/
theorem ieee14_edge34_ksp_trace {N : Type u} {E : Type v} [Fintype E] [DecidableEq E]
    (net : DCOTSNetwork N E) (oracle : KSPSolverOracle E)
    (e34 e45 e24 e611 e12 e32 : E)
    (hne34_12 : e34 ≠ e12) (hne34_32 : e34 ≠ e32) (hne12_32 : e12 ≠ e32)
    (hne34_24 : e34 ≠ e24) (hne12_24 : e12 ≠ e24)
    (α₀ α₁ α₂ : E → ℝ)
    (hopf0 : oracle.opfShadowPrices univ = some α₀)
    (hk1 : oracle.kthPath e34 1 = [e34])
    (hopf_34 : oracle.opfShadowPrices (univ.erase e34) = none)
    (hmis : oracle.dualMIS (univ.erase e34) = [e45, e24, e611, e12])
    (hα0_1 : α₀ e45 ≤ α₀ e24) (hα0_2 : α₀ e24 ≤ α₀ e611) (hα0_3 : α₀ e611 ≤ α₀ e12)
    (hopf_34_45 : oracle.opfShadowPrices ((univ.erase e34).erase e45) = none)
    (hopf_34_24 : oracle.opfShadowPrices ((univ.erase e34).erase e24) = none)
    (hopf_34_611 : oracle.opfShadowPrices ((univ.erase e34).erase e611) = none)
    (hopf_34_12 : oracle.opfShadowPrices ((univ.erase e34).erase e12) = some α₁)
    (hk2 : oracle.kthPath e34 2 = [e32, e24])
    (hα1_not : ¬ α₁ e32 ≤ α₁ e24)
    (hopf_24 : oracle.opfShadowPrices (((univ.erase e34).erase e12).erase e24) = none)
    (hopf_32 : oracle.opfShadowPrices (((univ.erase e34).erase e12).erase e32) = some α₂)
    (hk3 : ∃ edge ∈ oracle.kthPath e34 3,
      edge ∉ ((univ.erase e34).erase e12).erase e32)
    (hk4 : ∃ edge ∈ oracle.kthPath e34 4,
      edge ∉ ((univ.erase e34).erase e12).erase e32) :
    let params : KSPParams := { kMax := 5, eMax := 3, offsetL := 1 }
    runKSPForEdge net params oracle e34 =
      (6, net.branchListWeight (oracle.kthPath e34 6) * net.susceptance e34,
        ((univ.erase e34).erase e12).erase e32) := by
  set params : KSPParams := { kMax := 5, eMax := 3, offsetL := 1 }
  set E₁ : Finset E := (univ.erase e34).erase e12
  set E₂ : Finset E := E₁.erase e32
  set st₀ : KSPState E := { activeEdges := univ, shadowPrice := α₀ }
  set st₁ : KSPState E := { activeEdges := E₁, shadowPrice := α₁ }
  set st₂ : KSPState E := { activeEdges := E₂, shadowPrice := α₂ }
  have hstep1 : kspStep params oracle e34 1 st₀ = some st₁ := by
    dsimp only [kspStep, st₀, st₁, params, E₁]
    split_ifs with h
    · rw [hk1]
      have hsort1 : sortByShadowPrice α₀ [e34] = [e34] :=
        List.Pairwise.insertionSort_eq (List.pairwise_singleton _ _)
      simp only [hsort1, List.take_succ_cons, List.take_nil, findFirstFeasibleSingle, hopf_34]
      have hsort_mis : sortByShadowPrice α₀ [e45, e24, e611, e12] = [e45, e24, e611, e12] := by
        apply List.Pairwise.insertionSort_eq
        refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
          (List.Pairwise.cons (fun _ h ↦ by cases h) List.Pairwise.nil)))
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact decide_eq_true hα0_1
          · exact decide_eq_true (hα0_1.trans hα0_2)
          · exact decide_eq_true ((hα0_1.trans hα0_2).trans hα0_3)
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact decide_eq_true hα0_2
          · exact decide_eq_true (hα0_2.trans hα0_3)
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl
          exact decide_eq_true hα0_3
      rw [hmis, hsort_mis]
      simp only [findFirstFeasiblePair, hopf_34_45, hopf_34_24, hopf_34_611]
      rw [hopf_34_12]
    · exact False.elim (h fun edge _ ↦ mem_univ edge)
  have hstep2 : kspStep params oracle e34 2 st₁ = some st₂ := by
    dsimp only [kspStep, st₁, st₂, params, E₂]
    split_ifs with h
    · rw [hk2]
      have hsort2 : sortByShadowPrice α₁ [e32, e24] = [e24, e32] := by
        simp [sortByShadowPrice, List.Pairwise.insertionSort_eq (List.pairwise_singleton _ _),
          hα1_not]
      rw [hsort2]
      simp only [List.take_succ_cons, List.take_nil, findFirstFeasibleSingle, hopf_24]
      rw [hopf_32]
    · exfalso
      apply h
      intro edge hedge
      rw [hk2] at hedge
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hedge
      rcases hedge with rfl | rfl
      · exact mem_erase.mpr ⟨hne12_32.symm, mem_erase.mpr ⟨hne34_32.symm, mem_univ _⟩⟩
      · exact mem_erase.mpr ⟨hne12_24.symm, mem_erase.mpr ⟨hne34_24.symm, mem_univ _⟩⟩
  have hstep3 : kspStep params oracle e34 3 st₂ = some st₂ := by
    dsimp only [kspStep, st₂, E₂]
    split_ifs with h
    · exfalso; obtain ⟨edge, hmem, hnot⟩ := hk3; exact hnot (h edge hmem)
    · rfl
  have hstep4 : kspStep params oracle e34 4 st₂ = some st₂ := by
    dsimp only [kspStep, st₂, E₂]
    split_ifs with h
    · exfalso; obtain ⟨edge, hmem, hnot⟩ := hk4; exact hnot (h edge hmem)
    · rfl
  have hloop : kspLoop params oracle e34 4 1 st₀ = (5, st₂) := by
    simp only [kspLoop, show 1 < params.kMax by decide, show 1 + 1 < params.kMax by decide,
      show 1 + 1 + 1 < params.kMax by decide, show 1 + 1 + 1 + 1 < params.kMax by decide,
      ↓reduceIte, hstep1, hstep2, hstep3, hstep4]
  dsimp only [runKSPForEdge]
  rw [hopf0]
  change (let res := kspLoop params oracle e34 4 1 st₀
    (res.1 + params.offsetL,
      net.branchListWeight (oracle.kthPath e34 (res.1 + params.offsetL)) * net.susceptance e34,
      res.2.activeEdges)) = _
  rw [hloop]
  rfl

end KSPHeuristic

section KNNHeuristic

universe u v

/-- Extended shortest-path hop distance $d_{e_0}(u) = \min(\mathrm{edist}(\mathrm{src}(e_0), u),
\mathrm{edist}(\mathrm{dst}(e_0), u)) \in \mathbb{N}\cup\{\infty\}$ from either endpoint of branch
$e_0$ to bus $u$ in the underlying network graph (`⊤` when $u$ is unreachable from both
endpoints). -/
@[expose] noncomputable def DCOTSNetwork.edgeNodeDist {N : Type u} {E : Type v}
    (net : DCOTSNetwork N E) (e₀ : E) (u : N) : ℕ∞ :=
  min (net.baseGraph.edist (net.src e₀) u) (net.baseGraph.edist (net.dst e₀) u)

lemma DCOTSNetwork.edgeNodeDist_def {N : Type u} {E : Type v}
    (net : DCOTSNetwork N E) (e₀ : E) (u : N) :
    net.edgeNodeDist e₀ u =
      min (net.baseGraph.edist (net.src e₀) u) (net.baseGraph.edist (net.dst e₀) u) :=
  rfl

/-- $k$-nearest-neighbor branch set $N_{e_0} = \{e \in E : d_{e_0}(\mathrm{src}(e)) \leq k
\land d_{e_0}(\mathrm{dst}(e)) \leq k\}$ of branches whose endpoints lie within extended hop
distance $k$ of either endpoint of $e_0$ (Algorithm 3.2). -/
@[expose] noncomputable def DCOTSNetwork.knnNeighborhood {N : Type u} {E : Type v} [Fintype E]
    (net : DCOTSNetwork N E) (k : ℕ) (e₀ : E) : Finset E :=
  univ.filter (fun e ↦
    net.edgeNodeDist e₀ (net.src e) ≤ (k : ℕ∞) ∧
    net.edgeNodeDist e₀ (net.dst e) ≤ (k : ℕ∞))

lemma DCOTSNetwork.knnNeighborhood_def {N : Type u} {E : Type v} [Fintype E]
    (net : DCOTSNetwork N E) (k : ℕ) (e₀ : E) :
    net.knnNeighborhood k e₀ =
      univ.filter (fun e ↦
        net.edgeNodeDist e₀ (net.src e) ≤ (k : ℕ∞) ∧
        net.edgeNodeDist e₀ (net.dst e) ≤ (k : ℕ∞)) :=
  rfl

lemma DCOTSNetwork.mem_knnNeighborhood_iff {N : Type u} {E : Type v} [Fintype E]
    (net : DCOTSNetwork N E) (k : ℕ) (e₀ e : E) :
    e ∈ net.knnNeighborhood k e₀ ↔
      net.edgeNodeDist e₀ (net.src e) ≤ (k : ℕ∞) ∧
      net.edgeNodeDist e₀ (net.dst e) ≤ (k : ℕ∞) := by
  rw [net.knnNeighborhood_def]
  simp

/-- Enlarging the hop radius $k_1 \leq k_2$ enlarges the $k$-nearest-neighbor branch set
$N_{e_0}(k_1) \subseteq N_{e_0}(k_2)$. -/
theorem DCOTSNetwork.knnNeighborhood_mono {N : Type u} {E : Type v} [Fintype E]
    (net : DCOTSNetwork N E) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (e₀ : E) :
    net.knnNeighborhood k₁ e₀ ⊆ net.knnNeighborhood k₂ e₀ := by
  intro e he
  rw [DCOTSNetwork.mem_knnNeighborhood_iff] at he ⊢
  have hk' : (k₁ : ℕ∞) ≤ (k₂ : ℕ∞) := Nat.cast_le.mpr hk
  exact ⟨he.1.trans hk', he.2.trans hk'⟩

/-- Every branch $e_0$ lies in its own $k$-nearest-neighbor set $N_{e_0}(k)$ for every
$k \geq 0$. -/
theorem DCOTSNetwork.self_mem_knnNeighborhood {N : Type u} {E : Type v} [Fintype E]
    (net : DCOTSNetwork N E) (k : ℕ) (e₀ : E) :
    e₀ ∈ net.knnNeighborhood k e₀ := by
  rw [net.mem_knnNeighborhood_iff]
  simp [DCOTSNetwork.edgeNodeDist, SimpleGraph.edist_self]

/-- Every branch $e \in N_{e_0}(k)$ has both endpoints reachable in `net.baseGraph` from at least
one endpoint of $e_0$ (so disconnected components are never spuriously included). -/
theorem DCOTSNetwork.reachable_of_mem_knnNeighborhood {N : Type u} {E : Type v} [Fintype E]
    (net : DCOTSNetwork N E) {k : ℕ} {e₀ e : E} (he : e ∈ net.knnNeighborhood k e₀) :
    (net.baseGraph.Reachable (net.src e₀) (net.src e) ∨
      net.baseGraph.Reachable (net.dst e₀) (net.src e)) ∧
    (net.baseGraph.Reachable (net.src e₀) (net.dst e) ∨
      net.baseGraph.Reachable (net.dst e₀) (net.dst e)) := by
  rw [DCOTSNetwork.mem_knnNeighborhood_iff] at he
  have hlt : ∀ u : N, net.edgeNodeDist e₀ u ≤ (k : ℕ∞) →
      net.baseGraph.Reachable (net.src e₀) u ∨ net.baseGraph.Reachable (net.dst e₀) u := by
    intro u hu
    have htop : net.edgeNodeDist e₀ u < ⊤ := lt_of_le_of_lt hu (WithTop.coe_lt_top k)
    rcases min_lt_iff.mp htop with h1 | h2
    · exact Or.inl (SimpleGraph.reachable_of_edist_ne_top h1.ne)
    · exact Or.inr (SimpleGraph.reachable_of_edist_ne_top h2.ne)
  exact ⟨hlt (net.src e) he.1, hlt (net.dst e) he.2⟩

/-- Tuning parameters $(k, h, s, r)$ of the $k$-nearest-neighbor ($k$NN) simulation heuristic
(Algorithm 3.2). -/
@[ext]
structure KNNParams where
  /-- Hop-distance radius $k$ defining the neighborhood $N_{ij}$. -/
  radiusK : ℕ
  /-- Fraction $h \in (0, 1)$ of neighborhood branches removed in each simulation sample. -/
  removalFrac : ℝ
  /-- Multiplier $s \geq 0$ scaling the maximum sampled phase-angle difference. -/
  scaleS : ℝ
  /-- Number of Monte Carlo simulation iterations $r$. -/
  numIter : ℕ

/-- Outcome of a single Monte Carlo DC OPF evaluation on $G(N; E \setminus N'_{ij})$ in
Algorithm 3.2. -/
@[ext]
structure KNNSample where
  /-- Whether the reduced DC OPF problem on $G(N; E \setminus N'_{ij})$ was feasible. -/
  feasible : Bool
  /-- Recorded phase-angle difference $\Delta\Theta_{ij}^{\mathrm{iter}} = |\theta_i - \theta_j|$
  when feasible (and $0$ when infeasible). -/
  angleDiff : ℝ

/-- Effective phase-angle difference $\Delta\Theta_{ij}^{\mathrm{iter}}$ recorded at an iteration:
`sample.angleDiff` if feasible and $0$ otherwise. -/
@[expose] def KNNSample.effectiveAngleDiff (sample : KNNSample) : ℝ :=
  if sample.feasible then sample.angleDiff else 0

lemma KNNSample.effectiveAngleDiff_def (sample : KNNSample) :
    sample.effectiveAngleDiff = if sample.feasible then sample.angleDiff else 0 :=
  rfl

/-- Number `inf` of infeasible DC OPF solves among the Monte Carlo samples. -/
@[expose] def knnInfeasibleCount (samples : List KNNSample) : ℕ :=
  samples.countP (fun s ↦ !s.feasible)

/-- Maximum sampled phase-angle difference $\Delta\Theta_{ij} = \max_{\mathrm{iter}}
\Delta\Theta_{ij}^{\mathrm{iter}}$ across the Monte Carlo iterations. -/
@[expose] def knnMaxAngleDiff : List KNNSample → ℝ
  | [] => 0
  | s :: ss => max s.effectiveAngleDiff (knnMaxAngleDiff ss)

@[simp]
lemma knnMaxAngleDiff_nil : knnMaxAngleDiff [] = 0 :=
  rfl

@[simp]
lemma knnMaxAngleDiff_cons (s : KNNSample) (ss : List KNNSample) :
    knnMaxAngleDiff (s :: ss) = max s.effectiveAngleDiff (knnMaxAngleDiff ss) :=
  rfl

/-- Big-$M$ value $M_{ij}$ computed by Algorithm 3.2 from the Monte Carlo sample outcomes on
branch $e$, falling back to the longest-path bound $w(P_{ij}^L) B_{ij}$ when all $r$ samples
are infeasible ($\mathrm{inf} = r$). -/
@[expose] def DCOTSNetwork.knnBigMFromSamples {N : Type u} {E : Type v}
    (net : DCOTSNetwork N E) (params : KNNParams) (e : E)
    (longestPathWeight : ℝ) (samples : List KNNSample) : ℝ :=
  if knnInfeasibleCount samples < params.numIter then
    min (params.scaleS * knnMaxAngleDiff samples) longestPathWeight * net.susceptance e
  else
    longestPathWeight * net.susceptance e

lemma DCOTSNetwork.knnBigMFromSamples_def {N : Type u} {E : Type v}
    (net : DCOTSNetwork N E) (params : KNNParams) (e : E)
    (longestPathWeight : ℝ) (samples : List KNNSample) :
    net.knnBigMFromSamples params e longestPathWeight samples =
      if knnInfeasibleCount samples < params.numIter then
        min (params.scaleS * knnMaxAngleDiff samples) longestPathWeight * net.susceptance e
      else
        longestPathWeight * net.susceptance e :=
  rfl

private lemma knnMaxAngleDiff_nonneg (samples : List KNNSample)
    (hnonneg : ∀ s ∈ samples, 0 ≤ s.angleDiff) :
    0 ≤ knnMaxAngleDiff samples := by
  induction samples with
  | nil => exact le_rfl
  | cons s ss ih =>
      rw [knnMaxAngleDiff_cons]
      refine le_max_of_le_right (ih fun s' hs' ↦ hnonneg s' (List.mem_cons_of_mem s hs'))

/-- Whenever $s \geq 0$, $w(P_e^L) \geq 0$, $B_e \geq 0$, and all recorded sample angle
differences are nonnegative, the $k$NN big-$M$ value $M_e$ is nonnegative. -/
theorem DCOTSNetwork.knnBigMFromSamples_nonneg {N : Type u} {E : Type v}
    (net : DCOTSNetwork N E) (params : KNNParams) (e : E)
    (longestPathWeight : ℝ) (samples : List KNNSample)
    (hs : 0 ≤ params.scaleS) (hw : 0 ≤ longestPathWeight)
    (hB : 0 ≤ net.susceptance e) (hdiff : ∀ s ∈ samples, 0 ≤ s.angleDiff) :
    0 ≤ net.knnBigMFromSamples params e longestPathWeight samples := by
  rw [net.knnBigMFromSamples_def]
  by_cases h : knnInfeasibleCount samples < params.numIter
  · simp only [h, ↓reduceIte]
    refine mul_nonneg (le_min ?_ hw) hB
    exact mul_nonneg (show 0 ≤ params.scaleS from hs) (knnMaxAngleDiff_nonneg samples hdiff)
  · simp only [h, ↓reduceIte]
    exact mul_nonneg hw hB

/-- Whenever $B_e \geq 0$, the $k$NN big-$M$ value never exceeds the longest-path big-$M$
value $w(P_e^L) B_e$. -/
theorem DCOTSNetwork.knnBigMFromSamples_le_longestPath {N : Type u} {E : Type v}
    (net : DCOTSNetwork N E) (params : KNNParams) (e : E)
    (longestPathWeight : ℝ) (samples : List KNNSample)
    (hB : 0 ≤ net.susceptance e) :
    net.knnBigMFromSamples params e longestPathWeight samples ≤
      longestPathWeight * net.susceptance e := by
  rw [net.knnBigMFromSamples_def]
  by_cases h : knnInfeasibleCount samples < params.numIter
  · simp only [h, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hB
  · simp only [h, ↓reduceIte]
    exact le_rfl

end KNNHeuristic

section EvaluationMetrics

/-- Relative objective gap $(z_m - z_{LP}) / z_{LP}$ comparing the DC OTS objective $z_m$
obtained with heuristic big-$M$ values against the longest-path reference objective $z_{LP}$
(Section 4.1). -/
@[expose] noncomputable def relativeGap (zM zLP : ℝ) : ℝ :=
  (zM - zLP) / zLP

lemma relativeGap_def (zM zLP : ℝ) :
    relativeGap zM zLP = (zM - zLP) / zLP :=
  rfl

/-- For positive reference objective $z_{LP} > 0$, the relative gap is nonpositive if and only
if the heuristic objective $z_m$ is at most $z_{LP}$. -/
theorem relativeGap_le_zero_iff {zM zLP : ℝ} (hzLP : 0 < zLP) :
    relativeGap zM zLP ≤ 0 ↔ zM ≤ zLP := by
  rw [relativeGap_def, div_nonpos_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
  · intro h
    exact Or.inr ⟨by linarith, hzLP.le⟩

/-- For positive reference objective $z_{LP} > 0$, the relative gap is strictly negative if and
only if the heuristic objective $z_m$ is strictly better than $z_{LP}$ ($z_m < z_{LP}$). -/
theorem relativeGap_lt_zero_iff {zM zLP : ℝ} (hzLP : 0 < zLP) :
    relativeGap zM zLP < 0 ↔ zM < zLP := by
  rw [relativeGap_def, div_lt_iff₀ hzLP, zero_mul, sub_lt_zero]

/-- Big-$M$ ratio $M_e / M_e^{\mathrm{LWP}}$ comparing a heuristic big-$M$ value $M_e$ against
the longest-path big-$M$ value $M_e^{\mathrm{LWP}}$ (Appendix A). -/
@[expose] noncomputable def bigMRatio (M_e longestBigM_e : ℝ) : ℝ :=
  M_e / longestBigM_e

lemma bigMRatio_def (M_e longestBigM_e : ℝ) :
    bigMRatio M_e longestBigM_e = M_e / longestBigM_e :=
  rfl

/-- Whenever $0 \leq M_e \leq M_e^{\mathrm{LWP}}$ and $M_e^{\mathrm{LWP}} > 0$, the big-$M$
ratio lies in $[0, 1]$. -/
theorem bigMRatio_mem_Icc {M_e longestBigM_e : ℝ}
    (hpos : 0 < longestBigM_e) (hnonneg : 0 ≤ M_e) (hle : M_e ≤ longestBigM_e) :
    bigMRatio M_e longestBigM_e ∈ Set.Icc 0 1 := by
  rw [bigMRatio_def, Set.mem_Icc]
  exact ⟨div_nonneg hnonneg hpos.le, (div_le_one hpos).mpr hle⟩

end EvaluationMetrics

end

end Papers.arxiv_2110_08141
