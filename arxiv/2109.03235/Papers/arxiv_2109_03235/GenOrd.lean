module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin Stratulat, "E-Cyclist: Implementation
   of an Efficient Validation of FOLID Cyclic Induction Reasoning", arXiv:2109.03235,
   https://arxiv.org/abs/2109.03235, DOI: https://doi.org/10.4204/EPTCS.342.11. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03235.CyclicPreProof

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Algorithm 1 (`GenOrd`) and Incremental Multiset Refinement

This module formalizes Algorithm 1 (`GenOrd(P)`) and its incremental refinement from Stratulat,
*E-Cyclist: Implementation of an Efficient Validation of FOL_ID Cyclic Induction Reasoning*
(`arXiv:2109.03235`, `main.tex:169-208`).

We provide:
1. Well-founded finite enumeration of all root-bud paths (`allRBPaths`) of a finite cyclic
   pre-proof `P`, proving finiteness and termination (`main.tex:193-194`).
2. Computable SCC filtering using `Cslib.Algorithms.Lean.DFS.sccs` and computable trace
   reachability along `rb`-paths (`hasChainTraceBool`).
3. The executable `GenOrd` measure generator (`genOrd`), together with its exact membership
   characterization, well-typedness (`genOrd_subset_iaas`), and E-Cyclist soundness corollary
   (`genOrd_sound`).
4. Monotonicity under incremental IAA addition (`addIAA_preserves_outgoing_valid`,
   `main.tex:200-203`) and a concrete two-root cyclic pre-proof
   (`genOrd_incomplete_multiset_repair_exists`, `main.tex:196-208`) demonstrating that `GenOrd`
   alone can fail on a valid cyclic proof while duplicating an IAA into a genuine multiset
   validates every `rb`-path.

## Main definitions

* `Papers.arxiv_2109_03235.CyclicPreProof.allRBPaths`: complete finite list of `rb`-paths.
* `Papers.arxiv_2109_03235.CyclicPreProof.genOrd`: Algorithm 1 (`GenOrd`, `main.tex:170-185`).
* `Papers.arxiv_2109_03235.addIAA`: incremental addition of an IAA to a root's measure.

## Main results

* `Papers.arxiv_2109_03235.CyclicPreProof.mem_allRBPaths`: every `rb`-path appears in
  `allRBPaths`.
* `Papers.arxiv_2109_03235.CyclicPreProof.mem_genOrd_iff`: exact characterization of the
  measure computed by Algorithm 1.
* `Papers.arxiv_2109_03235.CyclicPreProof.genOrd_subset_iaas`: every IAA added to `genOrd P r`
  belongs to `P.iaas r`.
* `Papers.arxiv_2109_03235.CyclicPreProof.genOrd_sound`: soundness of validation using
  `genOrd`.
* `Papers.arxiv_2109_03235.addIAA_preserves_outgoing_valid`: adding an IAA to `M r` preserves
  validity of every outgoing `rb`-path whose companion differs from `r` (`main.tex:200-203`).
* `Papers.arxiv_2109_03235.genOrd_incomplete_multiset_repair_exists`: concrete witness of
  `GenOrd` incompleteness and multiset-duplication repair (`main.tex:196-208`).
-/

public section

namespace Papers.arxiv_2109_03235

open Cslib.Algorithms.Lean.DFS

namespace CyclicPreProof

/-! ### Finite Enumeration of `rb`-Paths (`main.tex:193-194`) -/

section EnumRBPaths

variable {V IAA : Type*}

/-- Raw derivation paths from `u` to terminal buds, computed by well-founded recursion on
`P.derivation_wf`. Each element is a nonempty list `(u :: tail)` of vertices ending at a bud
together with its target companion. -/
def pathsFrom (P : CyclicPreProof V IAA) : V → List (List V × V) :=
  P.derivation_wf.fix fun u rec ↦
    match P.companion u with
    | some c => [([u], c)]
    | none =>
      (P.children u).attach.flatMap fun ⟨v, hv⟩ ↦
        (rec v hv).map fun ⟨l, c⟩ ↦ (u :: l, c)

private theorem pathsFrom_eq (P : CyclicPreProof V IAA) (u : V) :
    P.pathsFrom u =
      match P.companion u with
      | some c => [([u], c)]
      | none =>
        (P.children u).attach.flatMap fun ⟨v, _⟩ ↦
          (P.pathsFrom v).map fun ⟨l, c⟩ ↦ (u :: l, c) :=
  WellFounded.fix_eq ..

private theorem pathsFrom_mem_iff (P : CyclicPreProof V IAA) :
    ∀ (u : V) (l : List V) (c : V),
      (l, c) ∈ P.pathsFrom u ↔
        ∃ (tail : List V),
          l = u :: tail ∧
          P.IsDerivChain (u :: tail) ∧
          P.companion ((u :: tail).getLast (List.cons_ne_nil u tail)) = some c := by
  intro u
  refine P.derivation_wf.induction
    (C := fun u ↦ ∀ (l : List V) (c : V),
      (l, c) ∈ P.pathsFrom u ↔
        ∃ (tail : List V),
          l = u :: tail ∧
          P.IsDerivChain (u :: tail) ∧
          P.companion ((u :: tail).getLast (List.cons_ne_nil u tail)) = some c) u ?_
  intro u ih l c
  rw [pathsFrom_eq]
  cases hc : P.companion u with
  | some c₀ =>
    simp only [List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], rfl, P.isDerivChain_singleton u, by simpa using hc⟩
    · rintro ⟨tail, rfl, hch, hcomp⟩
      cases tail with
      | nil =>
        simp only [List.getLast_singleton] at hcomp
        rw [hc] at hcomp
        exact ⟨rfl, Option.some.inj hcomp.symm⟩
      | cons v rest =>
        rw [P.isDerivChain_cons_cons_iff] at hch
        have hnil := P.bud_terminal u c₀ hc
        simp [hnil] at hch
  | none =>
    simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map,
      Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨v, hv, l', c', hl', rfl, rfl⟩
      obtain ⟨tail', rfl, hch', hcomp'⟩ := (ih v hv l' c').mp hl'
      refine ⟨v :: tail', rfl, (P.isDerivChain_cons_cons_iff u v tail').mpr ⟨hv, hch'⟩, ?_⟩
      simpa using hcomp'
    · rintro ⟨tail, rfl, hch, hcomp⟩
      cases tail with
      | nil =>
        simp only [List.getLast_singleton] at hcomp
        rw [hc] at hcomp
        cases hcomp
      | cons v rest =>
        rw [P.isDerivChain_cons_cons_iff] at hch
        refine ⟨v, hch.1, v :: rest, c, ?_, rfl, rfl⟩
        exact (ih v hch.1 (v :: rest) c).mpr ⟨rest, rfl, hch.2, by simpa using hcomp⟩

/-- Enumerate all `rb`-paths starting at a given root `r`. -/
def rbPathsFrom (P : CyclicPreProof V IAA) (r : V) (hr : P.IsRoot r) : List (RBPath P) :=
  (P.pathsFrom r).attach.filterMap fun ⟨⟨l, c⟩, hmem⟩ ↦
    match l, hmem with
    | [], _ => none
    | [_], _ => none
    | _ :: v :: rest, hmem' =>
      some
        { start := r
          start_root := hr
          tail := v :: rest
          tail_ne_nil := List.cons_ne_nil v rest
          isChain := by
            obtain ⟨tail, heq, hch, _⟩ := (P.pathsFrom_mem_iff r _ c).mp hmem'
            have htail : tail = v :: rest := (List.cons.inj heq).2.symm
            exact htail ▸ hch
          target := c
          bud_comp := by
            obtain ⟨tail, heq, _, hcomp⟩ := (P.pathsFrom_mem_iff r _ c).mp hmem'
            have htail : tail = v :: rest := (List.cons.inj heq).2.symm
            subst htail
            simpa using hcomp }

/-- Every `rb`-path starting at root `r` appears in `P.rbPathsFrom r hr`. -/
theorem mem_rbPathsFrom (P : CyclicPreProof V IAA) (p : RBPath P) :
    p ∈ P.rbPathsFrom p.start p.start_root := by
  have hmem_pf : (p.start :: p.tail, p.target) ∈ P.pathsFrom p.start := by
    refine (P.pathsFrom_mem_iff p.start (p.start :: p.tail) p.target).mpr
      ⟨p.tail, rfl, p.isChain, ?_⟩
    obtain ⟨v, rest, ht⟩ := List.exists_cons_of_ne_nil p.tail_ne_nil
    have hbc := p.bud_comp
    simp only [ht, List.getLast_cons_cons] at hbc ⊢
    exact hbc
  unfold rbPathsFrom
  rw [List.mem_filterMap]
  refine ⟨⟨(p.start :: p.tail, p.target), hmem_pf⟩, List.mem_attach _ _, ?_⟩
  obtain ⟨v, rest, ht⟩ := List.exists_cons_of_ne_nil p.tail_ne_nil
  rcases p with ⟨st, hsr, tail, htn, hch, tgt, hbc⟩
  dsimp only at ht ⊢
  subst ht
  rfl

/-- Complete finite enumeration of all `rb`-paths of `P` across all roots in a covering vertex
list `vs` (`main.tex:193-194`). -/
def allRBPaths [DecidableEq V] (P : CyclicPreProof V IAA) (vs : List V) : List (RBPath P) :=
  let isRootBool : V → Bool := fun v ↦
    decide (v = P.root) || vs.any (fun b ↦ decide (P.companion b = some v))
  vs.attach.flatMap fun ⟨r, _⟩ ↦
    if hr : isRootBool r = true then
      P.rbPathsFrom r (by
        simp only [isRootBool, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hr
        rw [P.isRoot_iff]
        rcases hr with rfl | ⟨b, _, hb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨b, hb⟩)
    else []

/-- Completeness of `allRBPaths`: every `rb`-path of `P` belongs to `allRBPaths P vs` whenever
`vs` covers `V` (`main.tex:193-194`). -/
theorem mem_allRBPaths [DecidableEq V] (P : CyclicPreProof V IAA) {vs : List V}
    (hvs : ∀ v, v ∈ vs) (p : RBPath P) :
    p ∈ P.allRBPaths vs := by
  unfold allRBPaths
  rw [List.mem_flatMap]
  refine ⟨⟨p.start, hvs p.start⟩, List.mem_attach _ _, ?_⟩
  have hrb : (decide (p.start = P.root) || vs.any (fun b ↦ decide (P.companion b = some p.start))) =
      true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
    rcases (P.isRoot_iff p.start).mp p.start_root with h | ⟨b, hb⟩
    · exact Or.inl h
    · exact Or.inr ⟨b, hvs b, hb⟩
  simp only [hrb, ↓reduceDIte]
  exact P.mem_rbPathsFrom p

end EnumRBPaths

/-! ### Computable SCC Filtering and Trace Reachability -/

section ComputableChecks

variable {V IAA : Type*}

/-- Computable non-singleton SCC membership test for an `rb`-path using
`Cslib.Algorithms.Lean.DFS.sccs`. -/
def isInNonSingletonSCCBool [DecidableEq V] (P : CyclicPreProof V IAA) (vs : List V)
    (p : RBPath P) : Bool :=
  (sccs P.adj vs).any fun c ↦ decide (2 ≤ c.length ∧ p.start ∈ c ∧ p.bud ∈ c)

/-- Correctness of `isInNonSingletonSCCBool` against `RBPath.InNonSingletonSCC`. -/
theorem isInNonSingletonSCCBool_eq_true_iff [DecidableEq V] [Finite V]
    (P : CyclicPreProof V IAA) {vs : List V} (hvs : ∀ v, v ∈ vs) (p : RBPath P) :
    P.isInNonSingletonSCCBool vs p = true ↔ p.InNonSingletonSCC := by
  unfold isInNonSingletonSCCBool
  rw [List.any_eq_true]
  simp only [decide_eq_true_eq]
  exact (p.inNonSingletonSCC_iff_sccs hvs).symm

/-- Computable decision procedure for `HasChainTrace` along a finite list of vertices. -/
def hasChainTraceBool [DecidableEq IAA] (P : CyclicPreProof V IAA)
    [∀ u v a b, Decidable (P.stepTrace u v a b)] : List V → IAA → IAA → Bool
  | [], _, _ => false
  | [u], a, b => decide (a ∈ P.iaas u ∧ a = b)
  | u :: v :: rest, a, b =>
    (P.iaas v).any fun c ↦
      decide (P.stepTrace u v a c) && hasChainTraceBool P (v :: rest) c b

/-- Correctness of `hasChainTraceBool` against `HasChainTrace`. -/
theorem hasChainTraceBool_eq_true_iff [DecidableEq IAA] (P : CyclicPreProof V IAA)
    [∀ u v a b, Decidable (P.stepTrace u v a b)] :
    ∀ (vs : List V) (a b : IAA),
      P.hasChainTraceBool vs a b = true ↔ P.HasChainTrace vs a b
  | [], a, b => by simp [hasChainTraceBool, P.not_hasChainTrace_nil a b]
  | [u], a, b => by
    simp only [hasChainTraceBool, decide_eq_true_eq]
    exact (P.hasChainTrace_singleton_iff u a b).symm
  | u :: v :: rest, a, b => by
    simp only [hasChainTraceBool, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rw [P.hasChainTrace_cons_cons_iff u v rest a b]
    constructor
    · rintro ⟨c, _, hstep, hrest⟩
      exact ⟨c, hstep, (hasChainTraceBool_eq_true_iff P (v :: rest) c b).mp hrest⟩
    · rintro ⟨c, hstep, hrest⟩
      exact ⟨c, (P.stepTrace_mem u v a c hstep).2, hstep,
        (hasChainTraceBool_eq_true_iff P (v :: rest) c b).mpr hrest⟩

/-- Computable trace reachability along an `rb`-path. -/
def rbHasTraceBool [DecidableEq IAA] (P : CyclicPreProof V IAA)
    [∀ u v a b, Decidable (P.stepTrace u v a b)] (p : RBPath P) (a b : IAA) : Bool :=
  P.hasChainTraceBool p.vertices a b

/-- Correctness of `rbHasTraceBool` against `RBPath.HasTrace`. -/
theorem rbHasTraceBool_eq_true_iff [DecidableEq IAA] (P : CyclicPreProof V IAA)
    [∀ u v a b, Decidable (P.stepTrace u v a b)] (p : RBPath P) (a b : IAA) :
    P.rbHasTraceBool p a b = true ↔ p.HasTrace a b := by
  unfold rbHasTraceBool
  rw [P.hasChainTraceBool_eq_true_iff, p.vertices_eq, p.hasTrace_iff]

end ComputableChecks

/-! ### Algorithm 1 (`GenOrd`, `main.tex:169-195`) -/

section GenOrdAlg

variable {V IAA : Type*}

/-- Helper: endpoints of a trace along an `rb`-path belong to the start and bud IAAs. -/
private theorem hasTrace_mem_start_bud (P : CyclicPreProof V IAA) {p : RBPath P} {a b : IAA}
    (htr : p.HasTrace a b) : a ∈ P.iaas p.start ∧ b ∈ P.iaas p.bud := by
  obtain ⟨v, rest, ht⟩ := List.exists_cons_of_ne_nil p.tail_ne_nil
  constructor
  · have htr' := (p.hasTrace_iff a b).mp htr
    rw [ht, P.hasChainTrace_cons_cons_iff] at htr'
    obtain ⟨c, hst, _⟩ := htr'
    exact (P.stepTrace_mem _ _ _ _ hst).1
  · have aux : ∀ (l : List V) (hl : l ≠ []) (u₀ : IAA),
        P.HasChainTrace l u₀ b → b ∈ P.iaas (l.getLast hl) := by
      intro l
      induction l with
      | nil => intro hl; exact False.elim (hl rfl)
      | cons u r ih =>
        cases r with
        | nil =>
          intro _ u₀ h
          rw [P.hasChainTrace_singleton_iff] at h
          simpa [h.2] using h.1
        | cons w r' =>
          intro _ u₀ h
          rw [P.hasChainTrace_cons_cons_iff] at h
          obtain ⟨c, _, hrest⟩ := h
          simpa using ih (List.cons_ne_nil w r') c hrest
    have h1 := aux (p.start :: p.tail) (List.cons_ne_nil _ _) a ((p.hasTrace_iff a b).mp htr)
    rw [p.bud_eq]
    simpa [ht] using h1

variable [DecidableEq V] [DecidableEq IAA]

/-- Update a root-measure table for a single `rb`-path `p` (inner loop of Algorithm 1,
`main.tex:178-182`): for every IAA `a' ∈ S(p.start)` and `a ∈ S(p.bud)` connected by a trace
along `p`, add `a'` to `M(p.start)` and `a` to `M(p.target)`. -/
def genOrdUpdatePath (P : CyclicPreProof V IAA)
    [∀ u v a b, Decidable (P.stepTrace u v a b)]
    (M : V → Finset IAA) (p : RBPath P) : V → Finset IAA :=
  let srcAdds : Finset IAA :=
    ((P.iaas p.start).filter fun a' ↦
      (P.iaas p.bud).any fun a ↦ P.rbHasTraceBool p a' a).toFinset
  let tgtAdds : Finset IAA :=
    ((P.iaas p.bud).filter fun a ↦
      (P.iaas p.start).any fun a' ↦ P.rbHasTraceBool p a' a).toFinset
  fun r ↦
    M r ∪ (if r = p.start then srcAdds else ∅) ∪ (if r = p.target then tgtAdds else ∅)

private theorem mem_genOrdUpdatePath_iff (P : CyclicPreProof V IAA)
    [∀ u v a b, Decidable (P.stepTrace u v a b)]
    (M : V → Finset IAA) (p : RBPath P) (r : V) (x : IAA) :
    x ∈ P.genOrdUpdatePath M p r ↔
      x ∈ M r ∨
      (r = p.start ∧ ∃ b, p.HasTrace x b) ∨
      (r = p.target ∧ ∃ a, p.HasTrace a x) := by
  unfold genOrdUpdatePath
  simp only [Finset.mem_union]
  have hsrc : x ∈ (if r = p.start then
      ((P.iaas p.start).filter fun a' ↦
        (P.iaas p.bud).any fun a ↦ P.rbHasTraceBool p a' a).toFinset
      else ∅) ↔ r = p.start ∧ ∃ b, p.HasTrace x b := by
    split_ifs with hr
    · subst hr
      simp only [List.mem_toFinset, List.mem_filter, List.any_eq_true, true_and]
      constructor
      · rintro ⟨_, b, _, htr⟩
        exact ⟨b, (P.rbHasTraceBool_eq_true_iff p x b).mp htr⟩
      · rintro ⟨b, htr⟩
        have ⟨hx, hb⟩ := P.hasTrace_mem_start_bud htr
        exact ⟨hx, b, hb, (P.rbHasTraceBool_eq_true_iff p x b).mpr htr⟩
    · simp [hr]
  have htgt : x ∈ (if r = p.target then
      ((P.iaas p.bud).filter fun a ↦
        (P.iaas p.start).any fun a' ↦ P.rbHasTraceBool p a' a).toFinset
      else ∅) ↔ r = p.target ∧ ∃ a, p.HasTrace a x := by
    split_ifs with hr
    · subst hr
      simp only [List.mem_toFinset, List.mem_filter, List.any_eq_true, true_and]
      constructor
      · rintro ⟨_, a, _, htr⟩
        exact ⟨a, (P.rbHasTraceBool_eq_true_iff p a x).mp htr⟩
      · rintro ⟨a, htr⟩
        have ⟨ha, hx⟩ := P.hasTrace_mem_start_bud htr
        exact ⟨hx, a, ha, (P.rbHasTraceBool_eq_true_iff p a x).mpr htr⟩
    · simp [hr]
  rw [hsrc, htgt, or_assoc]

/-- The list of `rb`-paths belonging to non-singleton SCCs of `P`. -/
def sccRBPaths (P : CyclicPreProof V IAA) (vs : List V) : List (RBPath P) :=
  (P.allRBPaths vs).filter (P.isInNonSingletonSCCBool vs)

/-- **Algorithm 1 (`GenOrd`, `main.tex:170-185`)** (Finset stage): initializes every root to `∅`,
then iterates over every `rb`-path in a non-singleton SCC and inserts source and target trace
endpoints into `M(r)` and `M(rc)`. -/
def genOrdFinset (P : CyclicPreProof V IAA)
    [∀ u v a b, Decidable (P.stepTrace u v a b)] (vs : List V) : V → Finset IAA :=
  (P.sccRBPaths vs).foldl (P.genOrdUpdatePath) (fun _ ↦ ∅)

/-- **Algorithm 1 (`GenOrd`, `main.tex:170-185`)**: returns a finite multiset measure `M(r)` of IAAs
attached to each root `r` of `P`. Being structurally recursive over finite lists, `genOrd` always
terminates (`main.tex:193-194`). -/
def genOrd (P : CyclicPreProof V IAA)
    [∀ u v a b, Decidable (P.stepTrace u v a b)] (vs : List V) (r : V) : Multiset IAA :=
  (P.genOrdFinset vs r).val

private theorem mem_foldl_genOrdUpdatePath (P : CyclicPreProof V IAA)
    [∀ u v a b, Decidable (P.stepTrace u v a b)] :
    ∀ (ps : List (RBPath P)) (M : V → Finset IAA) (r : V) (x : IAA),
      x ∈ ps.foldl (P.genOrdUpdatePath) M r ↔
        x ∈ M r ∨
        ∃ p ∈ ps, (r = p.start ∧ ∃ b, p.HasTrace x b) ∨ (r = p.target ∧ ∃ a, p.HasTrace a x)
  | [], M, r, x => by simp
  | p :: ps, M, r, x => by
    rw [List.foldl_cons, mem_foldl_genOrdUpdatePath P ps, P.mem_genOrdUpdatePath_iff]
    constructor
    · rintro ((hM | hsrc | htgt) | ⟨q, hq, hqtr⟩)
      · exact Or.inl hM
      · exact Or.inr ⟨p, List.mem_cons_self .., Or.inl hsrc⟩
      · exact Or.inr ⟨p, List.mem_cons_self .., Or.inr htgt⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqtr⟩
    · rintro (hM | ⟨q, hq, hqtr⟩)
      · exact Or.inl (Or.inl hM)
      · rcases List.mem_cons.mp hq with rfl | hq'
        · rcases hqtr with hsrc | htgt
          · exact Or.inl (Or.inr (Or.inl hsrc))
          · exact Or.inl (Or.inr (Or.inr htgt))
        · exact Or.inr ⟨q, hq', hqtr⟩

/-- Exact characterization of the multiset measure computed by Algorithm 1 (`GenOrd`,
`main.tex:170-194`): `x ∈ genOrd P vs r` iff `x` is the start of a trace along some
non-singleton-SCC `rb`-path starting at `r`, or the end of a trace along some non-singleton-SCC
`rb`-path whose bud has companion `r`. -/
theorem mem_genOrd_iff [Finite V] (P : CyclicPreProof V IAA)
    [∀ u v a b, Decidable (P.stepTrace u v a b)]
    {vs : List V} (hvs : ∀ v, v ∈ vs) (r : V) (x : IAA) :
    x ∈ P.genOrd vs r ↔
      ∃ p : RBPath P, p.InNonSingletonSCC ∧
        ((r = p.start ∧ ∃ b, p.HasTrace x b) ∨ (r = p.target ∧ ∃ a, p.HasTrace a x)) := by
  unfold genOrd genOrdFinset
  change x ∈ (P.sccRBPaths vs).foldl (P.genOrdUpdatePath) (fun _ ↦ ∅) r ↔ _
  rw [P.mem_foldl_genOrdUpdatePath]
  simp only [Finset.notMem_empty, false_or, sccRBPaths, List.mem_filter]
  constructor
  · rintro ⟨p, ⟨_, hscc⟩, htr⟩
    exact ⟨p, (P.isInNonSingletonSCCBool_eq_true_iff hvs p).mp hscc, htr⟩
  · rintro ⟨p, hscc, htr⟩
    exact ⟨p, ⟨P.mem_allRBPaths hvs p, (P.isInNonSingletonSCCBool_eq_true_iff hvs p).mpr hscc⟩, htr⟩

/-- Well-typedness of Algorithm 1: every IAA placed into `genOrd P vs r` belongs to the sequent
`S(r)` (`main.tex:164-166`). -/
theorem genOrd_subset_iaas [Finite V] (P : CyclicPreProof V IAA)
    [∀ u v a b, Decidable (P.stepTrace u v a b)]
    {vs : List V} (hvs : ∀ v, v ∈ vs) (r : V) (x : IAA) (hx : x ∈ P.genOrd vs r) :
    x ∈ P.iaas r := by
  obtain ⟨p, _, ⟨rfl, _, htr⟩ | ⟨rfl, _, htr⟩⟩ := (P.mem_genOrd_iff hvs r x).mp hx
  · exact (P.hasTrace_mem_start_bud htr).1
  · have hbud := (P.hasTrace_mem_start_bud htr).2
    have hcomp : P.companion p.bud = some p.target := by
      rw [p.bud_eq]
      exact p.bud_comp
    rw [← P.companion_iaas p.bud p.target hcomp]
    exact hbud

/-- Algorithm 1 produces duplicate-free multisets (multiplicity at most 1 per IAA prior to
incremental duplication). -/
theorem genOrd_nodup (P : CyclicPreProof V IAA)
    [∀ u v a b, Decidable (P.stepTrace u v a b)] (vs : List V) (r : V) :
    (P.genOrd vs r).Nodup :=
  (P.genOrdFinset vs r).nodup

/-- **Soundness of Algorithm 1 (`GenOrd`)**: if the measure produced by `genOrd` validates every
non-singleton-SCC `rb`-path of `P`, then `P` satisfies the global trace condition. -/
theorem genOrd_sound [Finite V] (P : CyclicPreProof V IAA)
    [∀ u v a b, Decidable (P.stepTrace u v a b)] (vs : List V)
    (hvalid : ∀ p : RBPath P, p.InNonSingletonSCC → p.IsValid (P.genOrd vs)) :
    P.SatisfiesGlobalTraceCondition :=
  P.globalTraceCondition_of_valid_scc_rbPaths (P.genOrd vs) hvalid

end GenOrdAlg

end CyclicPreProof

/-! ### Incremental Refinement and Necessity of Multisets (`main.tex:196-208`) -/

/-- Incremental addition of an IAA `a` to the measure attached to root `r` (`main.tex:198-208`). -/
def addIAA {V IAA : Type*} [DecidableEq V] (M : V → Multiset IAA) (r : V) (a : IAA) :
    V → Multiset IAA :=
  Function.update M r (a ::ₘ M r)

/-- **Outgoing Monotonicity of Incremental Addition** (`main.tex:200-203`):
adding an IAA `a` to `M(r)` preserves validity of every outgoing `rb`-path `p` starting at `r`
whose target companion is not `r`. -/
theorem addIAA_preserves_outgoing_valid {V IAA : Type*} [DecidableEq V]
    {P : CyclicPreProof V IAA} {M : V → Multiset IAA} {r : V} {a : IAA} {p : RBPath P}
    (hstart : p.start = r) (htarget : p.target ≠ r) (hval : p.IsValid M) :
    p.IsValid (addIAA M r a) := by
  rw [p.isValid_iff] at hval ⊢
  simp only [addIAA, hstart, Function.update_self, Function.update_of_ne htarget]
  rw [← hstart]
  exact hval.cons_right a

/-- Adding an IAA `a` to `M(r)` leaves validity unchanged on `rb`-paths disjoint from `r`. -/
theorem addIAA_preserves_disjoint_valid {V IAA : Type*} [DecidableEq V]
    {P : CyclicPreProof V IAA} {M : V → Multiset IAA} {r : V} {a : IAA} {p : RBPath P}
    (hstart : p.start ≠ r) (htarget : p.target ≠ r) (hval : p.IsValid M) :
    p.IsValid (addIAA M r a) := by
  rw [p.isValid_iff] at hval ⊢
  simp only [addIAA, Function.update_of_ne hstart, Function.update_of_ne htarget]
  exact hval

section MultisetNecessityExample

/-- Vertices of the two-root alternating cyclic pre-proof:
`r0` (root 0), `b0` (bud 0, companion `r1`), `r1` (root 1), `b1` (bud 1, companion `r0`). -/
private inductive TwoRootV : Type
  | r0 | b0 | r1 | b1
  deriving DecidableEq

private instance instFintypeTwoRootV : Fintype TwoRootV where
  elems := {.r0, .b0, .r1, .b1}
  complete := fun x ↦ by cases x <;> simp

/-- Two distinct IAAs `x` (at `r0`/`b1`) and `u` (at `r1`/`b0`). -/
private inductive TwoRootIAA : Type
  | x | u
  deriving DecidableEq

private def twoRootChildren : TwoRootV → List TwoRootV
  | .r0 => [.b0]
  | .b0 => []
  | .r1 => [.b1]
  | .b1 => []

private def twoRootCompanion : TwoRootV → Option TwoRootV
  | .r0 => none
  | .b0 => some .r1
  | .r1 => none
  | .b1 => some .r0

private def twoRootIAAs : TwoRootV → List TwoRootIAA
  | .r0 => [.x]
  | .b0 => [.u]
  | .r1 => [.u]
  | .b1 => [.x]

private def twoRootStepTrace : TwoRootV → TwoRootV → TwoRootIAA → TwoRootIAA → Prop
  | .r0, .b0, .x, .u => True
  | .r1, .b1, .u, .x => True
  | _, _, _, _ => False

private def twoRootStepProg : TwoRootV → TwoRootV → TwoRootIAA → TwoRootIAA → Prop
  | .r0, .b0, .x, .u => True
  | _, _, _, _ => False

private instance instDecidableTwoRootStepTrace (u v : TwoRootV) (a b : TwoRootIAA) :
    Decidable (twoRootStepTrace u v a b) := by
  cases u <;> cases v <;> cases a <;> cases b <;>
    first | exact isTrue trivial | exact isFalse id

private def twoRootRank : TwoRootV → ℕ
  | .r0 => 1
  | .b0 => 0
  | .r1 => 1
  | .b1 => 0

private def twoRootCyclePreProof : CyclicPreProof TwoRootV TwoRootIAA where
  root := .r0
  children := twoRootChildren
  companion := twoRootCompanion
  root_not_bud := rfl
  bud_terminal := by
    intro b c h
    cases b <;> simp only [twoRootCompanion, reduceCtorEq, Option.some.injEq] at h <;> rfl
  companion_not_bud := by
    intro b c h
    cases b <;> simp only [twoRootCompanion, reduceCtorEq, Option.some.injEq] at h <;>
      subst h <;> rfl
  derivation_wf := by
    have hsub : Subrelation (fun v u : TwoRootV ↦ v ∈ twoRootChildren u)
        (InvImage (· < ·) twoRootRank) := by
      intro v u h
      cases u <;> simp only [twoRootChildren, List.mem_singleton, List.not_mem_nil] at h <;>
        subst h <;> exact Nat.zero_lt_one
    exact hsub.wf (InvImage.wf twoRootRank Nat.lt_wfRel.wf)
  iaas := twoRootIAAs
  companion_iaas := by
    intro b c h
    cases b <;> simp only [twoRootCompanion, reduceCtorEq, Option.some.injEq] at h <;>
      subst h <;> rfl
  stepTrace := twoRootStepTrace
  stepProg := twoRootStepProg
  stepProg_imp_stepTrace := by
    intro u v a b h
    cases u <;> cases v <;> cases a <;> cases b <;> simp [twoRootStepProg, twoRootStepTrace] at h ⊢
  stepTrace_mem := by
    intro u v a b h
    cases u <;> cases v <;> cases a <;> cases b <;>
      simp [twoRootStepTrace, twoRootIAAs] at h ⊢

private instance instDecidableTwoRootCycleStepTrace (u v : TwoRootV) (a b : TwoRootIAA) :
    Decidable (twoRootCyclePreProof.stepTrace u v a b) :=
  instDecidableTwoRootStepTrace u v a b

/-- **Incompleteness of `GenOrd` Alone and Necessity of Multiset Duplication**
(`main.tex:196-208`):
There exists a finite normalized cyclic pre-proof `P` (with two roots `r0`, `r1` in a single
non-singleton SCC) such that:
1. `P` is normalized and satisfies the global trace condition;
2. Algorithm 1 (`genOrd`) produces a measure that fails `RBPath.IsValid` on a non-singleton-SCC
   `rb`-path of `P`;
3. There exists a genuine multiset measure `M` (duplicating an IAA at `r1` to multiplicity 2)
   for which every non-singleton-SCC `rb`-path of `P` is strictly valid (`RBPath.IsValidStrict`). -/
theorem genOrd_incomplete_multiset_repair_exists :
    ∃ (V IAA : Type) (_ : DecidableEq V) (_ : Fintype V) (_ : DecidableEq IAA)
      (P : CyclicPreProof V IAA) (_ : ∀ u v a b, Decidable (P.stepTrace u v a b))
      (vs : List V) (_ : ∀ v, v ∈ vs),
      P.IsNormalized ∧
      P.SatisfiesGlobalTraceCondition ∧
      (∃ p : RBPath P, p.InNonSingletonSCC ∧ ¬ p.IsValid (P.genOrd vs)) ∧
      (∃ M : V → Multiset IAA,
        (∃ r a, 2 ≤ (M r).count a) ∧
        ∀ p : RBPath P, p.InNonSingletonSCC → p.IsValidStrict M) := by
  let P := twoRootCyclePreProof
  let vs : List TwoRootV := [.r0, .b0, .r1, .b1]
  have hvs : ∀ v : TwoRootV, v ∈ vs := fun v ↦ by cases v <;> simp [vs]
  have hnorm : P.IsNormalized := by
    rw [P.isNormalized_iff]
    intro u v hv hr
    rw [P.isRoot_iff] at hr
    cases u <;>
      simp only [P, twoRootCyclePreProof, twoRootChildren, List.mem_singleton,
        List.not_mem_nil] at hv
    · subst hv
      rcases hr with h | ⟨b, hb⟩
      · cases h
      · cases b <;> simp [P, twoRootCyclePreProof, twoRootCompanion] at hb
    · subst hv
      rcases hr with h | ⟨b, hb⟩
      · cases h
      · cases b <;> simp [P, twoRootCyclePreProof, twoRootCompanion] at hb
  let p0 : RBPath P :=
    { start := .r0
      start_root := (P.isRoot_iff .r0).mpr (Or.inl rfl)
      tail := [.b0]
      tail_ne_nil := List.cons_ne_nil _ _
      isChain := (P.isDerivChain_cons_cons_iff .r0 .b0 []).mpr
        ⟨by simp [P, twoRootCyclePreProof, twoRootChildren], P.isDerivChain_singleton .b0⟩
      target := .r1
      bud_comp := rfl }
  let p1 : RBPath P :=
    { start := .r1
      start_root := (P.isRoot_iff .r1).mpr (Or.inr ⟨.b0, rfl⟩)
      tail := [.b1]
      tail_ne_nil := List.cons_ne_nil _ _
      isChain := (P.isDerivChain_cons_cons_iff .r1 .b1 []).mpr
        ⟨by simp [P, twoRootCyclePreProof, twoRootChildren], P.isDerivChain_singleton .b1⟩
      target := .r0
      bud_comp := rfl }
  have hp0_bud : p0.bud = .b0 := by rw [p0.bud_eq]; rfl
  have hp1_bud : p1.bud = .b1 := by rw [p1.bud_eq]; rfl
  have hp0_scc : p0.InNonSingletonSCC := by
    rw [p0.inNonSingletonSCC_iff, hp0_bud]
    refine ⟨Relation.ReflTransGen.single
      (P.edge_of_mem_children (by simp [P, twoRootCyclePreProof, twoRootChildren, p0])), ?_⟩
    have e1 : Edge P.adj .b0 .r1 := P.edge_of_companion_some rfl
    have e2 : Edge P.adj .r1 .b1 :=
      P.edge_of_mem_children (by simp [P, twoRootCyclePreProof, twoRootChildren])
    have e3 : Edge P.adj .b1 .r0 := P.edge_of_companion_some rfl
    exact Relation.ReflTransGen.head e1
      (Relation.ReflTransGen.head e2 (Relation.ReflTransGen.single e3))
  have hp1_scc : p1.InNonSingletonSCC := by
    rw [p1.inNonSingletonSCC_iff, hp1_bud]
    refine ⟨Relation.ReflTransGen.single
      (P.edge_of_mem_children (by simp [P, twoRootCyclePreProof, twoRootChildren, p1])), ?_⟩
    have e1 : Edge P.adj .b1 .r0 := P.edge_of_companion_some rfl
    have e2 : Edge P.adj .r0 .b0 :=
      P.edge_of_mem_children (by simp [P, twoRootCyclePreProof, twoRootChildren])
    have e3 : Edge P.adj .b0 .r1 := P.edge_of_companion_some rfl
    exact Relation.ReflTransGen.head e1
      (Relation.ReflTransGen.head e2 (Relation.ReflTransGen.single e3))
  have hall_rb : ∀ p : RBPath P, p = p0 ∨ p = p1 := by
    intro p
    cases hs : p.start with
    | b0 =>
      have hnb := p.start_root.companion_eq_none P
      rw [hs] at hnb; cases hnb
    | b1 =>
      have hnb := p.start_root.companion_eq_none P
      rw [hs] at hnb; cases hnb
    | r0 =>
      left
      cases ht : p.tail with
      | nil => exact False.elim (p.tail_ne_nil ht)
      | cons v rest =>
        have hch := p.isChain
        rw [hs, ht, P.isDerivChain_cons_cons_iff] at hch
        have hv : v = .b0 := by simpa [P, twoRootCyclePreProof, twoRootChildren] using hch.1
        subst hv
        cases rest with
        | nil =>
          have hbc := p.bud_comp
          simp [ht, P, twoRootCyclePreProof, twoRootCompanion] at hbc
          ext <;> simp [hs, ht, hbc, p0]
        | cons w rest' =>
          have hch2 := hch.2
          rw [P.isDerivChain_cons_cons_iff] at hch2
          simp [P, twoRootCyclePreProof, twoRootChildren] at hch2
    | r1 =>
      right
      cases ht : p.tail with
      | nil => exact False.elim (p.tail_ne_nil ht)
      | cons v rest =>
        have hch := p.isChain
        rw [hs, ht, P.isDerivChain_cons_cons_iff] at hch
        have hv : v = .b1 := by simpa [P, twoRootCyclePreProof, twoRootChildren] using hch.1
        subst hv
        cases rest with
        | nil =>
          have hbc := p.bud_comp
          simp [ht, P, twoRootCyclePreProof, twoRootCompanion] at hbc
          ext <;> simp [hs, ht, hbc, p1]
        | cons w rest' =>
          have hch2 := hch.2
          rw [P.isDerivChain_cons_cons_iff] at hch2
          simp [P, twoRootCyclePreProof, twoRootChildren] at hch2
  -- Show the duplicated multiset measure `M` (`r0 ↦ {x}`, `r1 ↦ {u, u}`) validates all `rb`-paths.
  let M : TwoRootV → Multiset TwoRootIAA := fun v ↦
    match v with
    | .r0 => {.x}
    | .r1 => {.u, .u}
    | _ => 0
  have hM_valid : ∀ p : RBPath P, p.InNonSingletonSCC → p.IsValidStrict M := by
    intro p _
    rcases hall_rb p with rfl | rfl
    · rw [p0.isValidStrict_iff]
      apply TraceMultisetLT.of_all_prog (by simp [M, p0])
      intro y hy
      have hyu : y = .u := by simpa [M, p0] using hy
      subst hyu
      refine ⟨.x, by simp [M, p0], ?_⟩
      rw [p0.hasProgTrace_iff, P.hasChainProgTrace_cons_cons_iff]
      refine ⟨.u, Or.inl ⟨trivial, (P.hasChainTrace_singleton_iff .b0 .u .u).mpr
        ⟨by simp [P, twoRootCyclePreProof, twoRootIAAs], rfl⟩⟩⟩
    · rw [p1.isValidStrict_iff, traceMultisetLT_iff]
      refine ⟨{(.u, .x)}, {.u}, 0, ?_, ?_, ?_, by simp, by simp⟩
      · intro pair hpair
        have heq : pair = (.u, .x) := by simpa using hpair
        subst heq
        rw [p1.hasNonProgTrace_iff, P.hasChainNonProgTrace_cons_cons_iff]
        refine ⟨.x, trivial, id, (P.hasChainNonProgTrace_singleton_iff .b1 .x .x).mpr
          ⟨by simp [P, twoRootCyclePreProof, twoRootIAAs], rfl⟩⟩
      · simp [M, p1]
      · simp [M, p1]
  have hgtc : P.SatisfiesGlobalTraceCondition :=
    P.globalTraceCondition_of_validStrict_scc_rbPaths M hM_valid
  -- Show `genOrd P vs` gives `{x}` at `r0` and `{u}` at `r1`, which fails on `p1`.
  have hgen_r0 : P.genOrd vs .r0 = {.x} := by
    have hnd := P.genOrd_nodup vs .r0
    have hmem : ∀ a, a ∈ P.genOrd vs .r0 ↔ a = .x := by
      intro a
      constructor
      · intro ha
        have hia := P.genOrd_subset_iaas hvs .r0 a ha
        simpa [P, twoRootCyclePreProof, twoRootIAAs] using hia
      · rintro rfl
        rw [P.mem_genOrd_iff hvs .r0 .x]
        refine ⟨p0, hp0_scc, Or.inl ⟨rfl, .u, ?_⟩⟩
        rw [p0.hasTrace_iff, P.hasChainTrace_cons_cons_iff]
        exact ⟨.u, trivial, (P.hasChainTrace_singleton_iff .b0 .u .u).mpr
          ⟨by simp [P, twoRootCyclePreProof, twoRootIAAs], rfl⟩⟩
    exact (Multiset.Nodup.ext hnd (Multiset.nodup_singleton .x)).mpr (fun a ↦ by simpa using hmem a)
  have hgen_r1 : P.genOrd vs .r1 = {.u} := by
    have hnd := P.genOrd_nodup vs .r1
    have hmem : ∀ a, a ∈ P.genOrd vs .r1 ↔ a = .u := by
      intro a
      constructor
      · intro ha
        have hia := P.genOrd_subset_iaas hvs .r1 a ha
        simpa [P, twoRootCyclePreProof, twoRootIAAs] using hia
      · rintro rfl
        rw [P.mem_genOrd_iff hvs .r1 .u]
        refine ⟨p0, hp0_scc, Or.inr ⟨rfl, .x, ?_⟩⟩
        rw [p0.hasTrace_iff, P.hasChainTrace_cons_cons_iff]
        exact ⟨.u, trivial, (P.hasChainTrace_singleton_iff .b0 .u .u).mpr
          ⟨by simp [P, twoRootCyclePreProof, twoRootIAAs], rfl⟩⟩
    exact (Multiset.Nodup.ext hnd (Multiset.nodup_singleton .u)).mpr (fun a ↦ by simpa using hmem a)
  have hp1_not_prog : ∀ a b, ¬ p1.HasProgTrace a b := by
    intro a b hp
    rw [p1.hasProgTrace_iff, P.hasChainProgTrace_cons_cons_iff] at hp
    rcases hp with ⟨c, ⟨hpr, _⟩ | ⟨_, hrest⟩⟩
    · cases a <;> cases c <;> exact hpr
    · exact P.not_hasChainProgTrace_singleton .b1 c b hrest
  have hp1_fail : ¬ p1.IsValid (P.genOrd vs) := by
    rw [p1.isValid_iff, traceMultisetLT_iff]
    rintro ⟨W, X, Y, _, hA, hB, hXne, hYX⟩
    change P.genOrd vs .r1 = W.map Prod.fst + X at hA
    change P.genOrd vs .r0 = W.map Prod.snd + Y at hB
    rw [hgen_r1] at hA
    rw [hgen_r0] at hB
    have hcardA := congrArg Multiset.card hA
    have hcardB := congrArg Multiset.card hB
    simp only [Multiset.card_singleton, Multiset.card_add, Multiset.card_map] at hcardA hcardB
    have hXpos : 0 < X.card := Multiset.card_pos.mpr hXne
    have hW0 : W.card = 0 := by omega
    have hYpos : 0 < Y.card := by omega
    obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp hYpos
    obtain ⟨a₀, _, hprog⟩ := hYX y hy
    exact hp1_not_prog a₀ y hprog
  refine ⟨TwoRootV, TwoRootIAA, inferInstance, inferInstance, inferInstance, P,
    instDecidableTwoRootCycleStepTrace, vs, hvs, hnorm, hgtc, ⟨p1, hp1_scc, hp1_fail⟩,
    ⟨M, ⟨.r1, .u, by simp [M]⟩, hM_valid⟩⟩

end MultisetNecessityExample

end Papers.arxiv_2109_03235
