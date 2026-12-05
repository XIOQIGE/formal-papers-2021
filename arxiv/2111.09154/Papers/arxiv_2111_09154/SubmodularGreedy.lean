module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Konda, David Grimsman, Jason Marden,
   "Execution Order Matters in Greedy Algorithms with Limited Information", arXiv:2111.09154,
   https://arxiv.org/abs/2111.09154. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Papers.arxiv_2111_09154.DistributedAlgorithm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Multi-Agent Submodular Maximization (`arXiv:2111.09154`, Section 5)

Formalization of the multi-agent submodular maximization setting and `1/2`-approximation guarantee
for sequential greedy execution (`sec:AA`, `main.tex:325-335`), reusing
`Cslib.Algorithms.Lean.Submodular.IsSubmodular` from
`CslibFrontier.Algorithms.Lean.Submodular.Basic` and combining with Algorithm 1
(`alg:distopt`, `DistributedAlgorithm.lean`).

## Main definitions

- `Papers.arxiv_2111_09154.setUnionWelfare`: multi-agent set-union objective
  `W(a) = f(⋃_i a_i)` (`main.tex:328`).
- `Papers.arxiv_2111_09154.submodularWelfare`: `setUnionWelfare` restricted to feasible subset
  profiles `∀ v, {s : Finset E // s ∈ actSet v}`.
- `Papers.arxiv_2111_09154.emptyActionProfile`: opt-out profile assigning `∅` to every agent
  (`main.tex:328`).

## Main results

- `Papers.arxiv_2111_09154.isSubmodular_iff_paper_diminishing_returns`: exact equivalence between
  `Cslib.Algorithms.Lean.Submodular.IsSubmodular` and the diminishing-returns property in
  `main.tex:330`.
- `Papers.arxiv_2111_09154.greedy_submodular_half_approx`: for any monotone, normalized,
  submodular `f : Finset E → ℝ`, any agent ordering `π`, any sequential greedy profile `aGreedy`
  satisfying `IsGreedyProfile` (Eq. `eq:choice_gre`), and any feasible profile `aOpt` (in
  particular any `IsOptimalProfile`), `W(aGreedy) ≥ (1 / 2) * W(aOpt)` (`main.tex:334`).
- `Papers.arxiv_2111_09154.distOptAlg_submodular_half_approx`: end-to-end guarantee for
  Algorithm 1 (`alg:distopt`), combining `T_alg = 2|V| - 2`, `T(G, π_alg) ≤ 2|V| - 2`, and the
  `1/2`-approximation guarantee on submodular objectives (`main.tex:334,344`).
- `Papers.arxiv_2111_09154.submodular_greedy_nonvacuous_witness`: unconditional non-degenerate
  joint-hypothesis witness on `3` agents with a non-modular weighted-coverage objective.
-/

public section

namespace Papers.arxiv_2111_09154

open Cslib.Algorithms.Lean.Submodular
open SimpleGraph

/-! ### Multi-Agent Set-Union Submodular Model (`main.tex:328-334`) -/

section SubmodularModel

variable {V E : Type*}

/-- Multi-agent set-union welfare `W(a) = f(⋃_{v ∈ V} a_v)` (`main.tex:328`). -/
def setUnionWelfare [Fintype V] [DecidableEq E] (f : Finset E → ℝ) (a : V → Finset E) : ℝ :=
  f (Finset.univ.biUnion a)

/-- Feasible multi-agent set-union welfare on constrained action families `actSet v ⊆ 2^E`
(`main.tex:328`). -/
def submodularWelfare [Fintype V] [DecidableEq E] {actSet : V → Set (Finset E)}
    (f : Finset E → ℝ) (a : ∀ v : V, {s : Finset E // s ∈ actSet v}) : ℝ :=
  setUnionWelfare f (fun v ↦ (a v).1)

/-- The opt-out profile `∅_v = ∅` for all agents (`main.tex:328`). -/
def emptyActionProfile {actSet : V → Set (Finset E)}
    (hEmpty : ∀ v : V, (∅ : Finset E) ∈ actSet v) :
    ∀ v : V, {s : Finset E // s ∈ actSet v} :=
  fun v ↦ ⟨∅, hEmpty v⟩

/-- Exact equivalence between `Cslib.Algorithms.Lean.Submodular.IsSubmodular` and the
diminishing-returns condition stated in `main.tex:330`. -/
theorem isSubmodular_iff_paper_diminishing_returns [DecidableEq E] (f : Finset E → ℝ) :
    IsSubmodular f ↔
      ∀ ⦃A B : Finset E⦄ (x : E), A ⊆ B → x ∉ B →
        f (insert x A) - f A ≥ f (insert x B) - f B :=
  isSubmodular_iff_marginalGain_le

/-- Set-union diminishing returns: for monotone submodular `f` and `A ⊆ B`, adding any finite
subset `X` yields at least as much marginal gain on `A` as on `B`. -/
theorem IsSubmodular.union_sub_le [DecidableEq E] {f : Finset E → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f) {A B : Finset E} (hAB : A ⊆ B) (X : Finset E) :
    f (B ∪ X) - f B ≤ f (A ∪ X) - f A := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert x s _ ih =>
    rw [Finset.union_insert, Finset.union_insert]
    have hstep := hf.insert_add_le_of_monotone hmono x (Finset.union_subset_union_left (t := s) hAB)
    linarith

private theorem fin_sum_telescoping (n : ℕ) (g : ℕ → ℝ) :
    ∑ i : Fin n, (g (i.val + 1) - g i.val) = g n - g 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    linarith

/-- **Multi-Agent Submodular Greedy `1/2`-Approximation (`sec:AA`, `main.tex:334`)**:
For any monotone, normalized, submodular set function `f : Finset E → ℝ`, any feasible action sets
`actSet v` containing `∅`, any agent ordering `π : V ≃ Fin |V|`, any sequential greedy profile
`aGreedy` satisfying `IsGreedyProfile` (Eq. `eq:choice_gre`), and any feasible profile `aOpt`,
we have `W(aGreedy) ≥ (1 / 2) * W(aOpt)`. -/
theorem greedy_submodular_half_approx [Fintype V] [DecidableEq E]
    {actSet : V → Set (Finset E)} (hEmpty : ∀ v : V, (∅ : Finset E) ∈ actSet v)
    {f : Finset E → ℝ} (hf_sub : IsSubmodular f) (hf_mono : Monotone f) (hf_zero : f ∅ = 0)
    (π : V ≃ Fin (Fintype.card V))
    {aGreedy : ∀ v : V, {s : Finset E // s ∈ actSet v}}
    (hGreedy : IsGreedyProfile (submodularWelfare f) (emptyActionProfile hEmpty) π aGreedy)
    (aOpt : ∀ v : V, {s : Finset E // s ∈ actSet v}) :
    (1 / 2 : ℝ) * submodularWelfare f aOpt ≤ submodularWelfare f aGreedy := by
  classical
  let n : ℕ := Fintype.card V
  let G : ℕ → Finset E := fun k ↦
    (Finset.univ.filter (fun v : V ↦ (π v).val < k)).biUnion (fun v ↦ (aGreedy v).1)
  let O : ℕ → Finset E := fun k ↦
    (Finset.univ.filter (fun v : V ↦ (π v).val < k)).biUnion (fun v ↦ (aOpt v).1)
  have hG0 : G 0 = ∅ := by
    simp [G]
  have hO0 : O 0 = ∅ := by
    simp [O]
  have hGn : G n = Finset.univ.biUnion (fun v ↦ (aGreedy v).1) := by
    have hfilt : Finset.univ.filter (fun v : V ↦ (π v).val < n) = Finset.univ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (π v).isLt
    simp [G, hfilt]
  have hOn : O n = Finset.univ.biUnion (fun v ↦ (aOpt v).1) := by
    have hfilt : Finset.univ.filter (fun v : V ↦ (π v).val < n) = Finset.univ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (π v).isLt
    simp [O, hfilt]
  have hG_succ : ∀ i : Fin n, G (i.val + 1) = G i.val ∪ (aGreedy (π.symm i)).1 := by
    intro i
    have hfilt :
        Finset.univ.filter (fun v : V ↦ (π v).val < i.val + 1) =
        insert (π.symm i) (Finset.univ.filter (fun v : V ↦ (π v).val < i.val)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hlt
        by_cases heq : (π v).val = i.val
        · left
          exact (Equiv.eq_symm_apply π).mpr (Fin.ext heq)
        · right
          omega
      · rintro (rfl | hlt)
        · simp
        · omega
    simp only [G, hfilt, Finset.biUnion_insert, Finset.union_comm]
  have hO_succ : ∀ i : Fin n, O (i.val + 1) = O i.val ∪ (aOpt (π.symm i)).1 := by
    intro i
    have hfilt :
        Finset.univ.filter (fun v : V ↦ (π v).val < i.val + 1) =
        insert (π.symm i) (Finset.univ.filter (fun v : V ↦ (π v).val < i.val)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hlt
        by_cases heq : (π v).val = i.val
        · left
          exact (Equiv.eq_symm_apply π).mpr (Fin.ext heq)
        · right
          omega
      · rintro (rfl | hlt)
        · simp
        · omega
    simp only [O, hfilt, Finset.biUnion_insert, Finset.union_comm]
  have hpartial_union : ∀ (i : Fin n) (x : {s : Finset E // s ∈ actSet (π.symm i)}),
      Finset.univ.biUnion
          (fun v ↦ (partialGreedyProfile (emptyActionProfile hEmpty) aGreedy π i x v).1) =
        G i.val ∪ x.1 := by
    intro i x
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, G,
      Finset.mem_filter]
    constructor
    · rintro ⟨v, hv⟩
      rcases lt_trichotomy (π v) i with hlt | heq | hgt
      · left
        refine ⟨v, Fin.lt_def.mp hlt, ?_⟩
        rwa [partialGreedyProfile_of_lt _ _ _ _ hlt] at hv
      · right
        have hveq : v = π.symm i := (Equiv.eq_symm_apply π).mpr heq
        subst hveq
        rwa [partialGreedyProfile_self] at hv
      · rw [partialGreedyProfile_of_gt _ _ _ _ hgt] at hv
        exact (Finset.notMem_empty e hv).elim
    · rintro (⟨v, hlt, hv⟩ | hx)
      · refine ⟨v, ?_⟩
        rw [partialGreedyProfile_of_lt _ _ _ _ (Fin.lt_def.mpr hlt)]
        exact hv
      · refine ⟨π.symm i, ?_⟩
        rw [partialGreedyProfile_self]
        exact hx
  have hstep : ∀ i : Fin n,
      f (G n ∪ O (i.val + 1)) - f (G n ∪ O i.val) ≤ f (G (i.val + 1)) - f (G i.val) := by
    intro i
    have hgre := (isGreedyProfile_iff _ _ _ _).mp hGreedy i (aOpt (π.symm i))
    simp only [submodularWelfare, setUnionWelfare, hpartial_union] at hgre
    have hsub : G i.val ⊆ G n ∪ O i.val := by
      intro e he
      apply Finset.mem_union_left
      rw [hGn]
      simp only [G, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with ⟨v, _, hve⟩
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hve⟩
    have hdim := IsSubmodular.union_sub_le hf_sub hf_mono hsub (aOpt (π.symm i)).1
    rw [hO_succ i, ← Finset.union_assoc]
    rw [hG_succ i]
    linarith
  have hsum :
      ∑ i : Fin n, (f (G n ∪ O (i.val + 1)) - f (G n ∪ O i.val)) ≤
        ∑ i : Fin n, (f (G (i.val + 1)) - f (G i.val)) :=
    Finset.sum_le_sum fun i _ ↦ hstep i
  rw [fin_sum_telescoping n (fun k ↦ f (G n ∪ O k)),
    fin_sum_telescoping n (fun k ↦ f (G k)), hO0, hG0, Finset.union_empty, hf_zero] at hsum
  have hmono_opt : f (O n) ≤ f (G n ∪ O n) := hf_mono Finset.subset_union_right
  have hWopt : submodularWelfare f aOpt = f (O n) := by
    simp [submodularWelfare, setUnionWelfare, hOn]
  have hWgre : submodularWelfare f aGreedy = f (G n) := by
    simp [submodularWelfare, setUnionWelfare, hGn]
  rw [hWopt, hWgre]
  linarith

/-- Corollary of `greedy_submodular_half_approx` stated directly for any optimal action profile
`IsOptimalProfile` (`main.tex:334`). -/
theorem greedy_submodular_half_approx_of_isOptimal [Fintype V] [DecidableEq E]
    {actSet : V → Set (Finset E)} (hEmpty : ∀ v : V, (∅ : Finset E) ∈ actSet v)
    {f : Finset E → ℝ} (hf_sub : IsSubmodular f) (hf_mono : Monotone f) (hf_zero : f ∅ = 0)
    (π : V ≃ Fin (Fintype.card V))
    {aGreedy aOpt : ∀ v : V, {s : Finset E // s ∈ actSet v}}
    (hGreedy : IsGreedyProfile (submodularWelfare f) (emptyActionProfile hEmpty) π aGreedy)
    (_hOpt : IsOptimalProfile (submodularWelfare f) aOpt) :
    (1 / 2 : ℝ) * submodularWelfare f aOpt ≤ submodularWelfare f aGreedy :=
  greedy_submodular_half_approx hEmpty hf_sub hf_mono hf_zero π hGreedy aOpt

/-- **End-to-End Algorithm 1 Guarantee on Submodular Objectives (`main.tex:334,344`)**:
On any connected undirected communication graph `G` with seed `vSeed`, Algorithm 1 terminates in
exactly `2|V| - 2` communication hops, produces an ordering with greedy communication time at most
`2|V| - 2`, and yields a joint action profile achieving at least `(1 / 2) * W(aOpt)` for every
feasible profile `aOpt`. -/
theorem distOptAlg_submodular_half_approx [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : SimpleGraph V} (hconn : G.Connected) (vSeed : V) (pick : NeighborPicker G)
    {actSet : V → Set (Finset E)} (hEmpty : ∀ v : V, (∅ : Finset E) ∈ actSet v)
    {f : Finset E → ℝ} (hf_sub : IsSubmodular f) (hf_mono : Monotone f) (hf_zero : f ∅ = 0)
    (greedyChoice : ∀ (v : V), (∀ u : V, {s : Finset E // s ∈ actSet u}) →
      {s : Finset E // s ∈ actSet v})
    (hgreedy : ∀ (v : V) (α : ∀ u : V, {s : Finset E // s ∈ actSet u})
        (x : {s : Finset E // s ∈ actSet v}),
      submodularWelfare f (Function.update α v x) ≤
        submodularWelfare f (Function.update α v (greedyChoice v α)))
    (aOpt : ∀ v : V, {s : Finset E // s ∈ actSet v}) :
    let s := algRun G vSeed pick (emptyActionProfile hEmpty) greedyChoice
    let π := algOrdering hconn vSeed pick (emptyActionProfile hEmpty) greedyChoice
    s.time = 2 * Fintype.card V - 2 ∧
      commTime G π ≤ 2 * Fintype.card V - 2 ∧
      (1 / 2 : ℝ) * submodularWelfare f aOpt ≤ submodularWelfare f s.curActions := by
  refine ⟨algRun_time_eq hconn vSeed pick (emptyActionProfile hEmpty) greedyChoice,
    commTime_algOrdering_le hconn vSeed pick (emptyActionProfile hEmpty) greedyChoice, ?_⟩
  have hgre := algRun_isGreedyProfile hconn vSeed pick (submodularWelfare f)
    (emptyActionProfile hEmpty) greedyChoice hgreedy
  exact greedy_submodular_half_approx hEmpty hf_sub hf_mono hf_zero _ hgre aOpt

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- Concrete `3`-agent non-vacuity witness for `distOptAlg_submodular_half_approx` using
`Cslib.Algorithms.Lean.Submodular.weightedCoverage` on a `3`-node star graph, confirming that all
hypotheses hold simultaneously on a non-modular objective with strictly positive greedy welfare. -/
theorem submodular_greedy_nonvacuous_witness :
    ∃ (G : SimpleGraph (Fin 3)) (vSeed : Fin 3) (pick : NeighborPicker G)
      (actSet : Fin 3 → Set (Finset (Fin 3)))
      (hEmpty : ∀ v : Fin 3, (∅ : Finset (Fin 3)) ∈ actSet v)
      (f : Finset (Fin 3) → ℝ)
      (greedyChoice : ∀ (v : Fin 3), (∀ u : Fin 3, {s : Finset (Fin 3) // s ∈ actSet u}) →
        {s : Finset (Fin 3) // s ∈ actSet v})
      (aOpt : ∀ v : Fin 3, {s : Finset (Fin 3) // s ∈ actSet v}),
      G.Connected ∧
      IsSubmodular f ∧
      Monotone f ∧
      f ∅ = 0 ∧
      (∀ (v : Fin 3) (α : ∀ u : Fin 3, {s : Finset (Fin 3) // s ∈ actSet u})
          (x : {s : Finset (Fin 3) // s ∈ actSet v}),
        submodularWelfare f (Function.update α v x) ≤
          submodularWelfare f (Function.update α v (greedyChoice v α))) ∧
      (algRun G vSeed pick (emptyActionProfile hEmpty) greedyChoice).time = 4 ∧
      0 < submodularWelfare f
        (algRun G vSeed pick (emptyActionProfile hEmpty) greedyChoice).curActions ∧
      (1 / 2 : ℝ) * submodularWelfare f aOpt ≤
        submodularWelfare f
          (algRun G vSeed pick (emptyActionProfile hEmpty) greedyChoice).curActions := by
  classical
  let G : SimpleGraph (Fin 3) := starGraph (0 : Fin 3)
  let cover : Fin 3 → Finset (Fin 3) := fun i ↦
    match i with
    | ⟨0, _⟩ => {0, 1}
    | ⟨1, _⟩ => {1, 2}
    | ⟨2, _⟩ => {0, 2}
  let w : Fin 3 → ℝ := fun _ ↦ 1
  let f : Finset (Fin 3) → ℝ := weightedCoverage cover w
  have hw : ∀ u : Fin 3, (0 : ℝ) ≤ w u := fun _ ↦ by norm_num [w]
  have hf_sub : IsSubmodular f := isSubmodular_weightedCoverage cover hw
  have hf_mono : Monotone f := monotone_weightedCoverage cover hw
  have hf_zero : f ∅ = 0 := weightedCoverage_empty cover w
  let actSet : Fin 3 → Set (Finset (Fin 3)) := fun v ↦ {∅, {v}}
  have hEmpty : ∀ v : Fin 3, (∅ : Finset (Fin 3)) ∈ actSet v := fun _ ↦ Or.inl rfl
  have hSingle : ∀ v : Fin 3, ({v} : Finset (Fin 3)) ∈ actSet v := fun _ ↦ Or.inr rfl
  -- Always choosing `{v}` is a local maximizer by monotonicity of `f`.
  let greedyChoice : ∀ (v : Fin 3), (∀ u : Fin 3, {s : Finset (Fin 3) // s ∈ actSet u}) →
      {s : Finset (Fin 3) // s ∈ actSet v} :=
    fun v _ ↦ ⟨{v}, hSingle v⟩
  have hgreedy : ∀ (v : Fin 3) (α : ∀ u : Fin 3, {s : Finset (Fin 3) // s ∈ actSet u})
      (x : {s : Finset (Fin 3) // s ∈ actSet v}),
      submodularWelfare f (Function.update α v x) ≤
        submodularWelfare f (Function.update α v (greedyChoice v α)) := by
    intro v α x
    apply hf_mono
    intro e he
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at he ⊢
    rcases he with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    by_cases huv : u = v
    · subst huv
      simp only [Function.update_self] at hu ⊢
      rcases x.2 with hx0 | hx1
      · rw [hx0] at hu; exact (Finset.notMem_empty e hu).elim
      · rw [hx1] at hu; exact hu
    · simpa [Function.update_of_ne huv] using hu
  let aOpt : ∀ v : Fin 3, {s : Finset (Fin 3) // s ∈ actSet v} := fun v ↦ ⟨{v}, hSingle v⟩
  have hconn : G.Connected := (isTree_starGraph (0 : Fin 3)).connected
  let pick : NeighborPicker G := defaultNeighborPicker G
  have hres := distOptAlg_submodular_half_approx hconn 0 pick hEmpty hf_sub hf_mono hf_zero
    greedyChoice hgreedy aOpt
  have htime : (algRun G 0 pick (emptyActionProfile hEmpty) greedyChoice).time = 4 := by
    have ht := hres.1
    simpa using ht
  have hopt_pos : (0 : ℝ) < submodularWelfare f aOpt := by
    have hmem : (0 : Fin 3) ∈ Finset.univ.biUnion (fun v : Fin 3 ↦ (aOpt v).1) :=
      Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, Finset.mem_singleton_self 0⟩
    have hcov : (0 : Fin 3) ∈
        (Finset.univ.biUnion (fun v : Fin 3 ↦ (aOpt v).1)).biUnion cover :=
      Finset.mem_biUnion.mpr ⟨0, hmem, by decide⟩
    have hge1 : (1 : ℝ) ≤ submodularWelfare f aOpt := by
      change (1 : ℝ) ≤ ∑ u ∈ (Finset.univ.biUnion (fun v : Fin 3 ↦ (aOpt v).1)).biUnion cover, w u
      have hsingle_le :
          ∑ u ∈ ({0} : Finset (Fin 3)), w u ≤
            ∑ u ∈ (Finset.univ.biUnion (fun v : Fin 3 ↦ (aOpt v).1)).biUnion cover, w u :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr hcov)
          (fun u _ _ ↦ hw u)
      simpa [w] using hsingle_le
    linarith
  have hgre_pos :
      (0 : ℝ) < submodularWelfare f
        (algRun G 0 pick (emptyActionProfile hEmpty) greedyChoice).curActions := by
    linarith [hres.2.2]
  exact ⟨G, 0, pick, actSet, hEmpty, f, greedyChoice, aOpt,
    hconn, hf_sub, hf_mono, hf_zero, hgreedy, htime, hgre_pos, hres.2.2⟩

end SubmodularModel

end Papers.arxiv_2111_09154
