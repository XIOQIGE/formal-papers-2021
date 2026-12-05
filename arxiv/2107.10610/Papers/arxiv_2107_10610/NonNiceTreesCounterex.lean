module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, "Generalized Turán problems
   for $K_{2,t}$", arXiv:2107.10610, https://arxiv.org/abs/2107.10610, DOI:
   https://doi.org/10.37236/10588. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_10610.NonNiceTreesLower
public import Papers.arxiv_2107_10610.NonNiceTreesUpper

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Universal Sharp Tree Order of Magnitude, Theorem 1.2 Counterexamples, and Validity Regime

Combines `NonNiceTreesUpper` and `NonNiceTreesLower` into the universal sharp order of magnitude
$\mathrm{ex}(n, T, K_{2, t}) = \Theta(n^{\alpha_2(T, \emptyset) / 2})$ for every finite tree $T$
and $t \ge 2$, proves the necessity direction of $t$-Füredi-goodness for trees (every non-nice
tree on $\ge 3$ vertices satisfies $\mathcal{N}(T, F(n, t)) = o(\mathrm{ex}(n, T, K_{2, t}))$
and is not $t$-Füredi-good; `main.tex:189, 211`), refutes both the literal and non-leaf readings
of Theorem 1.2 of Dániel Gerbner's *Generalized Turán problems for $K_{2,t}$*
(`arXiv:2107.10610v1`), and proves the Theorem 1.2 validity regime when `greedyTreeA T = ∅`.

## Main declarations (`Papers.arxiv_2107_10610`)

* `generalizedExtremalNumber_isTree_isTheta_alpha2`: universal sharp order of magnitude
  $\mathrm{ex}(n, T, K_{2, t}) = \Theta(n^{\alpha_2(T, \emptyset) / 2})$ for every finite tree
  $T$ and $t \ge 2$.
* `card_add_two_le_alpha2_of_not_isPaperNiceTree`,
  `copyCount_furediGraph_isLittleO_generalizedExtremalNumber_of_not_isPaperNiceTree`,
  `not_isFurediGood_of_not_isPaperNiceTree`: necessity direction of $t$-Füredi-goodness for trees
  (`main.tex:189, 211`).
* `isTree_completeBipartiteGraph_one`, `greedyTreeA_completeBipartiteGraph_one`,
  `not_isPaperNiceTree_completeBipartiteGraph_one`,
  `card_treeLeaves_completeBipartiteGraph_one`,
  `treeComplCoreComponents_completeBipartiteGraph_one`,
  `generalizedExtremalNumber_le_pow_card`,
  `not_theorem_1_2_literal_completeBipartiteGraph_one_three`: star-tree invariants and literal
  Theorem 1.2 refutation on $K_{1, 3}$.
* `nonNiceCounterex6`, `isTree_nonNiceCounterex6`, `not_isPaperNiceTree_nonNiceCounterex6`,
  `card_treeLeaves_nonNiceCounterex6`, `card_greedyTreeA_nonNiceCounterex6`,
  `treeNonLeafBranchCount_nonNiceCounterex6`, `generalizedExtremalNumber_nonNiceCounterex6_le`,
  `alpha2_nonNiceCounterex6_empty`, `not_theorem_1_2_nonLeaf_nonNiceCounterex6`,
  `not_pow_five_isBigO_generalizedExtremalNumber_nonNiceCounterex6`: 6-vertex tree refuting
  the non-leaf reading of Theorem 1.2 (`O(n^4)` vs claimed `Θ(n^5)`).
* `twoClosure_treeLeaves_eq_univ_of_greedyTreeA_eq_empty`,
  `treeNonLeafBranchCount_eq_zero_of_greedyTreeA_eq_empty`,
  `alpha2_eq_two_mul_card_treeLeaves_of_greedyTreeA_eq_empty`,
  `generalizedExtremalNumber_isTree_isTheta_paper_of_greedyTreeA_eq_empty`,
  `generalizedExtremalNumber_completeBipartiteGraph_one_isTheta`: Theorem 1.2 validity regime
  when `greedyTreeA T = ∅` and concrete non-vacuity witness $K_{1, d}$ ($d \ge 3$).

## Source correspondence (`main.tex`)

* Lines 189, 211 (non-nice trees are not $t$-Füredi-good):
  `card_add_two_le_alpha2_of_not_isPaperNiceTree`,
  `copyCount_furediGraph_isLittleO_generalizedExtremalNumber_of_not_isPaperNiceTree`,
  `not_isFurediGood_of_not_isPaperNiceTree`.
* Lines 199–209 (Theorem 1.2): `generalizedExtremalNumber_isTree_isTheta_alpha2`,
  `not_theorem_1_2_literal_completeBipartiteGraph_one_three`,
  `not_theorem_1_2_nonLeaf_nonNiceCounterex6`,
  `generalizedExtremalNumber_isTree_isTheta_paper_of_greedyTreeA_eq_empty`.
-/

public section

noncomputable section

open Filter Finset Function SimpleGraph
open scoped Asymptotics Topology

namespace Papers.arxiv_2107_10610

/-! ### 1. Star Trees `K_{1, d}` and Literal Theorem 1.2 Counterexample (`K_{1, 3}`) -/

section StarCounterexample

/-- Every star `K_{1, d} = completeBipartiteGraph (Fin 1) (Fin d)` is a tree. -/
theorem isTree_completeBipartiteGraph_one (d : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin d)).IsTree := by
  classical
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · have h0 : ∀ w : Fin 1 ⊕ Fin d,
        (completeBipartiteGraph (Fin 1) (Fin d)).Reachable w (.inl 0) := by
      rintro (i | j)
      · rw [Subsingleton.elim i 0]
      · exact Adj.reachable (by simp [completeBipartiteGraph_adj])
    exact (h0 u).trans (h0 v).symm
  · have hex : ∀ x : (completeBipartiteGraph (Fin 1) (Fin d)).edgeSet,
        ∃ j : Fin d, s(Sum.inl (0 : Fin 1), Sum.inr j) = x.1 := fun ⟨x, hx⟩ ↦ by
      induction x using Sym2.ind with | _ a b =>
      rcases a with a | a <;> rcases b with b | b
      · simp [completeBipartiteGraph_adj] at hx
      · exact ⟨b, by rw [Subsingleton.elim a 0]⟩
      · exact ⟨a, by rw [Subsingleton.elim b 0, Sym2.eq_swap]⟩
      · simp [completeBipartiteGraph_adj] at hx
    let e : Fin d ≃ (completeBipartiteGraph (Fin 1) (Fin d)).edgeSet :=
      { toFun := fun j ↦ ⟨s(.inl 0, .inr j), by simp [completeBipartiteGraph_adj]⟩
        invFun := fun x ↦ (hex x).choose
        left_inv := fun j ↦ by
          dsimp only
          have h := (hex ⟨s(.inl 0, .inr j), by simp [completeBipartiteGraph_adj]⟩).choose_spec
          have := Sym2.eq_iff.mp h
          rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Sum.inr.inj h2
          · exact absurd h1 (by simp)
        right_inv := fun x ↦ Subtype.ext (hex x).choose_spec }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega

private lemma degree_completeBipartiteGraph_one_inl (d : ℕ) (i : Fin 1)
    [Fintype ((completeBipartiteGraph (Fin 1) (Fin d)).neighborSet (.inl i))] :
    (completeBipartiteGraph (Fin 1) (Fin d)).degree (.inl i) = d := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have heq : (completeBipartiteGraph (Fin 1) (Fin d)).neighborFinset (.inl i) =
      Finset.univ.image Sum.inr := by
    ext x; rcases x with a | b <;> simp [mem_neighborFinset, completeBipartiteGraph_adj]
  rw [heq, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]

private lemma degree_completeBipartiteGraph_one_inr (d : ℕ) (j : Fin d)
    [Fintype ((completeBipartiteGraph (Fin 1) (Fin d)).neighborSet (.inr j))] :
    (completeBipartiteGraph (Fin 1) (Fin d)).degree (.inr j) = 1 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have heq : (completeBipartiteGraph (Fin 1) (Fin d)).neighborFinset (.inr j) = {.inl 0} := by
    ext x; rcases x with a | b
    · simp [mem_neighborFinset, completeBipartiteGraph_adj, Subsingleton.elim a 0]
    · simp [mem_neighborFinset, completeBipartiteGraph_adj]
  rw [heq, Finset.card_singleton]

/-- For every star `K_{1, d}` with `d ≥ 3`, `greedyTreeA (K_{1, d}) = ∅`. -/
theorem greedyTreeA_completeBipartiteGraph_one {d : ℕ} (hd : 3 ≤ d) :
    greedyTreeA (completeBipartiteGraph (Fin 1) (Fin d)) = ∅ := by
  classical
  rw [greedyTreeA_eq]
  have h0 : (Finset.univ.filter fun v : Fin 1 ⊕ Fin d ↦
      (completeBipartiteGraph (Fin 1) (Fin d)).degree v = 2) = ∅ := by
    ext v; rcases v with i | j
    · simp [degree_completeBipartiteGraph_one_inl]; omega
    · simp [degree_completeBipartiteGraph_one_inr]
  have hstep : greedyTreeStep (completeBipartiteGraph (Fin 1) (Fin d)) ∅ = ∅ := by
    ext v; rw [mem_greedyTreeStep]; rcases v with i | j
    · simp [degree_completeBipartiteGraph_one_inl, card_neighborFinset_eq_degree]; omega
    · simp [degree_completeBipartiteGraph_one_inr]
  rw [h0]
  exact Function.iterate_fixed hstep _

/-- Every star `K_{1, d}` with `d ≥ 3` is not paper-nice. -/
theorem not_isPaperNiceTree_completeBipartiteGraph_one {d : ℕ} (hd : 3 ≤ d) :
    ¬ IsPaperNiceTree (completeBipartiteGraph (Fin 1) (Fin d)) := by
  classical
  rw [isPaperNiceTree_iff]
  rintro ⟨_, _, hB⟩
  have h1 := hB (.inl 0) (by simp [greedyTreeA_completeBipartiteGraph_one hd])
  rw [degree_completeBipartiteGraph_one_inl] at h1
  omega

/-- The star `K_{1, d}` (`d ≥ 2`) has `d` leaves. -/
theorem card_treeLeaves_completeBipartiteGraph_one {d : ℕ} (hd : 2 ≤ d) :
    #(treeLeaves (completeBipartiteGraph (Fin 1) (Fin d))) = d := by
  classical
  have heq : treeLeaves (completeBipartiteGraph (Fin 1) (Fin d)) = Finset.univ.image Sum.inr := by
    ext v; rw [mem_treeLeaves]; rcases v with i | j
    · simp [degree_completeBipartiteGraph_one_inl]; omega
    · simp [degree_completeBipartiteGraph_one_inr]
  rw [heq, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]

/-- Deleting the core `treeCoreB` from `K_{1, d}` (`d ≥ 3`) leaves `d` isolated leaf components. -/
theorem treeComplCoreComponents_completeBipartiteGraph_one {d : ℕ} (hd : 3 ≤ d) :
    treeComplCoreComponents (completeBipartiteGraph (Fin 1) (Fin d)) = d := by
  classical
  let K := completeBipartiteGraph (Fin 1) (Fin d)
  have hcore : treeCoreB K = {.inl 0} := by
    ext v; rw [mem_treeCoreB]; rcases v with i | j
    · simp [K, greedyTreeA_completeBipartiteGraph_one hd, degree_completeBipartiteGraph_one_inl,
        Subsingleton.elim i 0]; omega
    · simp [K, degree_completeBipartiteGraph_one_inr]
  have hmem_inr : ∀ j : Fin d, (Sum.inr j : Fin 1 ⊕ Fin d) ∈ ((treeCoreB K : Set _)ᶜ) := fun j ↦ by
    simp [hcore]
  have h_eq : ∀ u v : ↥((treeCoreB K : Set (Fin 1 ⊕ Fin d))ᶜ),
      (K.induce ((treeCoreB K : Set (Fin 1 ⊕ Fin d))ᶜ)).Reachable u v → u = v := by
    rintro u v ⟨p⟩
    cases p with
    | nil => rfl
    | cons hadj _ =>
        rcases u with ⟨a | b, ha⟩
        · simp [hcore, Subsingleton.elim a 0] at ha
        · rename_i w _
          rcases w with ⟨a' | b', ha'⟩
          · simp [hcore, Subsingleton.elim a' 0] at ha'
          · exact absurd hadj (by simp [K, completeBipartiteGraph_adj])
  rw [treeComplCoreComponents_def]
  let e : Fin d ≃ (K.induce ((treeCoreB K : Set (Fin 1 ⊕ Fin d))ᶜ)).ConnectedComponent :=
    { toFun := fun j ↦ (K.induce _).connectedComponentMk ⟨.inr j, hmem_inr j⟩
      invFun := fun C ↦
        match C.exists_rep.choose.1 with
        | .inr j => j
        | .inl _ => ⟨0, by omega⟩
      left_inv := fun j ↦ by
        dsimp only
        have hr := ConnectedComponent.exact
          ((K.induce _).connectedComponentMk ⟨.inr j, hmem_inr j⟩).exists_rep.choose_spec
        have heq := h_eq _ _ hr
        rw [heq]
      right_inv := fun C ↦ by
        dsimp only
        have hspec := C.exists_rep.choose_spec
        rcases hrep : C.exists_rep.choose with ⟨i | j, hv⟩
        · simp [hcore, Subsingleton.elim i 0] at hv
        · rw [hrep] at hspec
          exact hspec }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Trivial vertex-mapping upper bound `ex(n, H, F) ≤ n ^ |V(H)|`. -/
theorem generalizedExtremalNumber_le_pow_card {W U : Type*} [Fintype W]
    (H : SimpleGraph W) (F : SimpleGraph U) (n : ℕ) :
    generalizedExtremalNumber n H F ≤ n ^ Fintype.card W := by
  classical
  rw [generalizedExtremalNumber_le_iff]
  intro G _
  have hAut : 1 ≤ Nat.card (H ≃g H) := by
    have : Finite (H ≃g H) :=
      Finite.of_injective RelIso.toEquiv fun _ _ h ↦ by ext x; exact Equiv.congr_fun h x
    exact Nat.card_pos
  have hcopy : G.copyCount H ≤ G.labelledCopyCount H := by
    rw [labelledCopyCount_eq_card_iso_mul_copyCount]
    exact Nat.le_mul_of_pos_left _ hAut
  have hlab : G.labelledCopyCount H ≤ n ^ Fintype.card W := by
    rw [labelledCopyCount, Fintype.card_eq_nat_card]
    calc Nat.card (H.Copy G) ≤ Nat.card (W → Fin n) :=
          Nat.card_le_card_of_injective DFunLike.coe DFunLike.coe_injective
      _ = n ^ Fintype.card W := by rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  exact hcopy.trans hlab

/-- **Refutation of the literal reading of Theorem 1.2 (`main.tex:206-209`)**: for the non-nice
tree $K_{1, 3}$, $|L| = 3$, $|A| = 0$, and $s_{\mathrm{lit}} = 3$, giving literal exponent $9/2$,
whereas $\mathrm{ex}(n, K_{1, 3}, K_{2, t}) \le n^4 = o(n^{9/2})$ for every $t$. -/
theorem not_theorem_1_2_literal_completeBipartiteGraph_one_three (t : ℕ) :
    ¬ ((fun n : ℕ ↦ (n : ℝ) ^
        ((#(treeLeaves (completeBipartiteGraph (Fin 1) (Fin 3))) : ℝ) +
          ((#(greedyTreeA (completeBipartiteGraph (Fin 1) (Fin 3))) : ℝ) +
            (treeComplCoreComponents (completeBipartiteGraph (Fin 1) (Fin 3)) : ℝ)) / 2)) =O[atTop]
      (fun n : ℕ ↦
        (generalizedExtremalNumber n (completeBipartiteGraph (Fin 1) (Fin 3))
          (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ))) := by
  rw [card_treeLeaves_completeBipartiteGraph_one (by decide : 2 ≤ 3),
    greedyTreeA_completeBipartiteGraph_one (by decide : 3 ≤ 3),
    treeComplCoreComponents_completeBipartiteGraph_one (by decide : 3 ≤ 3),
    Finset.card_empty]
  refine not_rpow_isBigO_of_le_const_mul_pow (C := 1) (k := 4) (fun n ↦ ?_) (by norm_num)
  simpa using generalizedExtremalNumber_le_pow_card
    (completeBipartiteGraph (Fin 1) (Fin 3)) (completeBipartiteGraph (Fin 2) (Fin t)) n

end StarCounterexample

/-! ### 2. Non-Leaf `s` Counterexample to Theorem 1.2 (`nonNiceCounterex6`) -/

section NonNiceCounterex6

/-- The 6-vertex tree obtained by subdividing one edge of `K_{1, 4}`: vertex `0` is adjacent to
`1, 2, 3, 4` and vertex `4` is adjacent to `0, 5`. -/
def nonNiceCounterex6 : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
    ((u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) ∧ v = 0) ∨
    (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)
  symm := ⟨by
    intro u v h; rcases h with ⟨rfl, h⟩ | ⟨h, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
  loopless := ⟨by
    intro u h; fin_cases u <;> simp at h⟩

/-- Adjacency characterization for `nonNiceCounterex6`. -/
@[simp] theorem nonNiceCounterex6_adj (u v : Fin 6) :
    nonNiceCounterex6.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
      ((u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) ∧ v = 0) ∨
      (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) := Iff.rfl

/-- Decidable adjacency for `nonNiceCounterex6`. -/
local instance instDecidableRelNonNiceCounterex6 : DecidableRel nonNiceCounterex6.Adj :=
  fun u v ↦ decidable_of_iff _ (nonNiceCounterex6_adj u v).symm

/-- `nonNiceCounterex6` is a tree. -/
theorem isTree_nonNiceCounterex6 : nonNiceCounterex6.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · have h0 : ∀ w : Fin 6, nonNiceCounterex6.Reachable w 0 := fun w ↦ by
      fin_cases w
      · exact Reachable.refl _
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact (Adj.reachable (show nonNiceCounterex6.Adj 5 4 by decide)).trans
          (Adj.reachable (show nonNiceCounterex6.Adj 4 0 by decide))
    exact (h0 u).trans (h0 v).symm
  · rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide

private lemma greedyTreeA_nonNiceCounterex6 : greedyTreeA nonNiceCounterex6 = {4} := by
  rw [greedyTreeA_eq]
  have h0 : (Finset.univ.filter fun v : Fin 6 ↦ nonNiceCounterex6.degree v = 2) = {4} := by
    decide
  have hstep : greedyTreeStep nonNiceCounterex6 {4} = {4} := by
    ext v; rw [mem_greedyTreeStep]; fin_cases v <;> decide
  rw [h0]
  exact Function.iterate_fixed hstep _

private lemma treeLeaves_nonNiceCounterex6 : treeLeaves nonNiceCounterex6 = {1, 2, 3, 5} := by
  ext v; rw [mem_treeLeaves]; fin_cases v <;> decide

private lemma treeCoreB_nonNiceCounterex6 : treeCoreB nonNiceCounterex6 = {0} := by
  ext v
  rw [mem_treeCoreB, mem_greedyTreeB, greedyTreeA_nonNiceCounterex6]
  fin_cases v <;> decide

/-- `nonNiceCounterex6` is not paper-nice. -/
theorem not_isPaperNiceTree_nonNiceCounterex6 : ¬ IsPaperNiceTree nonNiceCounterex6 := by
  rw [isPaperNiceTree_iff_treeCoreB_eq_empty nonNiceCounterex6 isTree_nonNiceCounterex6
    (by decide), treeCoreB_nonNiceCounterex6]
  decide

/-- `nonNiceCounterex6` has `4` leaves (`1, 2, 3, 5`). -/
theorem card_treeLeaves_nonNiceCounterex6 : #(treeLeaves nonNiceCounterex6) = 4 := by
  rw [treeLeaves_nonNiceCounterex6]; decide

/-- `nonNiceCounterex6` has `|greedyTreeA| = 1` (vertex `4`). -/
theorem card_greedyTreeA_nonNiceCounterex6 : #(greedyTreeA nonNiceCounterex6) = 1 := by
  rw [greedyTreeA_nonNiceCounterex6]; decide

/-- `nonNiceCounterex6` has `1` connected component of `T \ V(Q')` meeting `greedyTreeA`
(namely `{4, 5}`). -/
theorem treeNonLeafBranchCount_nonNiceCounterex6 :
    treeNonLeafBranchCount nonNiceCounterex6 = 1 := by
  rw [treeNonLeafBranchCount_def]
  let G := nonNiceCounterex6.induce ((treeCoreB nonNiceCounterex6 : Set (Fin 6))ᶜ)
  have h4mem : (4 : Fin 6) ∈ ((treeCoreB nonNiceCounterex6 : Set (Fin 6))ᶜ) := by
    simp [treeCoreB_nonNiceCounterex6]
  let C4 : G.ConnectedComponent := G.connectedComponentMk ⟨4, h4mem⟩
  have h4in : ∃ w : ↥((treeCoreB nonNiceCounterex6 : Set (Fin 6))ᶜ),
      G.connectedComponentMk w = C4 ∧ w.1 ∈ greedyTreeA nonNiceCounterex6 :=
    ⟨⟨4, h4mem⟩, rfl, by simp [greedyTreeA_nonNiceCounterex6]⟩
  have huniq : ∀ x : {C : G.ConnectedComponent //
      ∃ w : ↥((treeCoreB nonNiceCounterex6 : Set (Fin 6))ᶜ),
        G.connectedComponentMk w = C ∧ w.1 ∈ greedyTreeA nonNiceCounterex6},
      x = ⟨C4, h4in⟩ := by
    rintro ⟨C, w, rfl, hwA⟩
    apply Subtype.ext
    rw [greedyTreeA_nonNiceCounterex6, Finset.mem_singleton] at hwA
    have hw4 : w = ⟨4, h4mem⟩ := Subtype.ext hwA
    exact congrArg G.connectedComponentMk hw4
  have _ : Unique {C : G.ConnectedComponent //
      ∃ w : ↥((treeCoreB nonNiceCounterex6 : Set (Fin 6))ᶜ),
        G.connectedComponentMk w = C ∧ w.1 ∈ greedyTreeA nonNiceCounterex6} :=
    ⟨⟨⟨C4, h4in⟩⟩, huniq⟩
  exact Nat.card_unique

/-- Elementary upper bound for `nonNiceCounterex6`:
`ex(n, nonNiceCounterex6, K_{2, t}) ≤ (t - 1) ^ 2 * n ^ 4` for all `t ≥ 2` and `n`. -/
theorem generalizedExtremalNumber_nonNiceCounterex6_le {t : ℕ} (ht : 2 ≤ t) (n : ℕ) :
    generalizedExtremalNumber n nonNiceCounterex6 (completeBipartiteGraph (Fin 2) (Fin t)) ≤
      (t - 1) ^ 2 * n ^ 4 := by
  have hcl : twoClosure nonNiceCounterex6 {1, 2, 3, 5} = Finset.univ := by
    have h1 : (0 : Fin 6) ∈ twoClosure nonNiceCounterex6 {1, 2, 3, 5} := by
      have hsub := subset_twoClosure nonNiceCounterex6 {1, 2, 3, 5}
      by_contra h0
      have h2 := (isTwoClosed_def _ _).mp (isTwoClosed_twoClosure nonNiceCounterex6 {1, 2, 3, 5})
        0 h0 1 (hsub (by decide)) 2 (hsub (by decide)) (by decide) (by decide)
      exact absurd h2 (by decide)
    have h4 : (4 : Fin 6) ∈ twoClosure nonNiceCounterex6 {1, 2, 3, 5} := by
      have hsub := subset_twoClosure nonNiceCounterex6 {1, 2, 3, 5}
      by_contra h4'
      have h2 := (isTwoClosed_def _ _).mp (isTwoClosed_twoClosure nonNiceCounterex6 {1, 2, 3, 5})
        4 h4' 0 h1 5 (hsub (by decide)) (by decide) (by decide)
      exact absurd h2 (by decide)
    have hsub := subset_twoClosure nonNiceCounterex6 {1, 2, 3, 5}
    ext v; fin_cases v
    · simp [h1]
    · simp [hsub (by decide : (1 : Fin 6) ∈ ({1, 2, 3, 5} : Finset (Fin 6)))]
    · simp [hsub (by decide : (2 : Fin 6) ∈ ({1, 2, 3, 5} : Finset (Fin 6)))]
    · simp [hsub (by decide : (3 : Fin 6) ∈ ({1, 2, 3, 5} : Finset (Fin 6)))]
    · simp [h4]
    · simp [hsub (by decide : (5 : Fin 6) ∈ ({1, 2, 3, 5} : Finset (Fin 6)))]
  simpa using generalizedExtremalNumber_le_of_twoClosure_eq_univ nonNiceCounterex6 {1, 2, 3, 5}
    hcl (by omega : 1 ≤ t) n

/-- The exact 2-closed invariant of `nonNiceCounterex6` is `alpha2 nonNiceCounterex6 ∅ = 8`
(true exponent `4`, strictly smaller than the paper's claimed `5`). -/
theorem alpha2_nonNiceCounterex6_empty : alpha2 nonNiceCounterex6 ∅ = 8 := by
  classical
  have hle : alpha2 nonNiceCounterex6 ∅ ≤ 8 :=
    alpha2_le_of_generalizedExtremalNumber_le nonNiceCounterex6 isTree_nonNiceCounterex6
      (C := 1) (k := 4) fun n ↦ by
        simpa using generalizedExtremalNumber_nonNiceCounterex6_le (t := 2) (by decide) n
  have hge : 8 ≤ alpha2 nonNiceCounterex6 ∅ := by
    let H : Finset (Fin 6) := {0, 4}
    have h2 : IsTwoClosed nonNiceCounterex6 H := by
      rw [isTwoClosed_iff]; intro v hv; fin_cases v <;> simp [H] at hv <;> decide
    let G := nonNiceCounterex6.induce (Hᶜ : Set (Fin 6))
    have _ : Finite G.ConnectedComponent :=
      Finite.of_surjective G.connectedComponentMk fun C ↦ C.exists_rep
    let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
    have hbot : G = ⊥ := by
      ext ⟨u, hu⟩ ⟨v, hv⟩; fin_cases u <;> fin_cases v <;> simp [G, H] at hu hv ⊢
    have h_eq : ∀ {a b : ↥(Hᶜ : Set (Fin 6))}, G.Reachable a b → a = b := by
      intro a b hr
      rw [hbot] at hr
      obtain ⟨p⟩ := hr
      cases p with
      | nil => rfl
      | cons h _ => exact absurd h (by simp)
    let e : G.ConnectedComponent ≃ ↥(Hᶜ : Set (Fin 6)) :=
      { toFun := fun C ↦ C.exists_rep.choose
        invFun := G.connectedComponentMk
        left_inv := fun C ↦ C.exists_rep.choose_spec
        right_inv := fun v ↦
          h_eq (ConnectedComponent.exact (G.connectedComponentMk v).exists_rep.choose_spec) }
    have hcard_compl :
        Fintype.card ↥(Hᶜ : Set (Fin 6)) = #((Finset.univ : Finset (Fin 6)) \ H) := by
      rw [Fintype.card_subtype]; congr 1
    have hcardC : Fintype.card G.ConnectedComponent = 4 := by
      rw [Fintype.card_congr e, hcard_compl]; decide
    have hsc : 8 ≤ score2 nonNiceCounterex6 H := by
      rw [score2_eq]
      calc 8 = ∑ _ : G.ConnectedComponent, 2 := by
            rw [Finset.sum_const, Finset.card_univ, hcardC]; decide
        _ ≤ ∑ C : G.ConnectedComponent,
              max 2 (compCard nonNiceCounterex6 H C + 1 - compBridgeCount nonNiceCounterex6 H C) :=
            Finset.sum_le_sum fun _ _ ↦ le_max_left 2 _
    exact hsc.trans (score2_le_alpha2 _ (Finset.empty_subset _) h2)
  omega

/-- **Refutation of the non-leaf reading of Theorem 1.2 (`main.tex:206-209`)**: for the non-nice
tree `nonNiceCounterex6`, `|L| = 4`, `|A| = 1`, and `treeNonLeafBranchCount = 1` give claimed
exponent `4 + (1 + 1)/2 = 5`, while `ex(n, nonNiceCounterex6, K_{2, t}) ≤ (t - 1)^2 n^4`. -/
theorem not_theorem_1_2_nonLeaf_nonNiceCounterex6 {t : ℕ} (ht : 2 ≤ t) :
    ¬ ((fun n : ℕ ↦ (n : ℝ) ^
        ((#(treeLeaves nonNiceCounterex6) : ℝ) +
          ((#(greedyTreeA nonNiceCounterex6) : ℝ) +
            (treeNonLeafBranchCount nonNiceCounterex6 : ℝ)) / 2)) =O[atTop]
      (fun n : ℕ ↦
        (generalizedExtremalNumber n nonNiceCounterex6
          (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ))) := by
  rw [card_treeLeaves_nonNiceCounterex6, card_greedyTreeA_nonNiceCounterex6,
    treeNonLeafBranchCount_nonNiceCounterex6]
  exact not_rpow_isBigO_of_le_const_mul_pow
    (generalizedExtremalNumber_nonNiceCounterex6_le ht) (by norm_num)

/-- Explicit exponent-`5` form of the `nonNiceCounterex6` refutation of Theorem 1.2. -/
theorem not_pow_five_isBigO_generalizedExtremalNumber_nonNiceCounterex6 {t : ℕ} (ht : 2 ≤ t) :
    ¬ ((fun n : ℕ ↦ (n : ℝ) ^ (5 : ℝ)) =O[atTop]
      (fun n : ℕ ↦
        (generalizedExtremalNumber n nonNiceCounterex6
          (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ))) :=
  not_rpow_isBigO_of_le_const_mul_pow (generalizedExtremalNumber_nonNiceCounterex6_le ht)
    (by norm_num)

end NonNiceCounterex6

/-! ### 3. Theorem 1.2 Validity Regime (`greedyTreeA T = ∅`) and Non-Vacuity Witness -/

section ValidityRegime

/-- When `greedyTreeA T = ∅` on a finite tree `T`, every non-leaf has degree `≥ 3`, so the
2-closure of the leaf set `treeLeaves T` is the entire vertex set `Finset.univ`. -/
theorem twoClosure_treeLeaves_eq_univ_of_greedyTreeA_eq_empty {W : Type*} [Fintype W]
    (T : SimpleGraph W) (hT : T.IsTree) (hA : greedyTreeA T = ∅) :
    twoClosure T (treeLeaves T) = Finset.univ := by
  classical
  set C := twoClosure T (treeLeaves T)
  by_contra hne
  have hU_nonempty : (Finset.univ \ C).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hne (Finset.eq_univ_of_forall fun w ↦ by
      by_contra hw; exact Finset.notMem_empty w (h ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩))
  let U : Finset W := Finset.univ \ C
  let F := T.induce (U : Set W)
  have hF_acyc : F.IsAcyclic := hT.isAcyclic.induce _
  obtain ⟨u₀, hu₀⟩ := hU_nonempty
  let comp := F.connectedComponentMk ⟨u₀, Finset.mem_coe.mpr hu₀⟩
  let Tcomp := comp.toSimpleGraph
  have hTcomp : Tcomp.IsTree := hF_acyc.isTree_connectedComponent comp
  have hex_deg1 : ∃ v : ↥(U : Set W), F.degree v ≤ 1 := by
    by_cases h1 : Fintype.card comp.supp ≤ 1
    · refine ⟨⟨u₀, Finset.mem_coe.mpr hu₀⟩, ?_⟩
      rw [← F.card_neighborFinset_eq_degree]
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      have ha' : a ∈ comp.supp :=
        ConnectedComponent.sound (Adj.reachable ((F.mem_neighborFinset _ _).mp ha)).symm
      have hb' : b ∈ comp.supp :=
        ConnectedComponent.sound (Adj.reachable ((F.mem_neighborFinset _ _).mp hb)).symm
      have : Subsingleton comp.supp := Fintype.card_le_one_iff_subsingleton.mp h1
      exact congrArg Subtype.val (Subsingleton.elim (⟨a, ha'⟩ : comp.supp) ⟨b, hb'⟩)
    · have _ : Nontrivial comp.supp := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, hvdeg⟩ := hTcomp.exists_vert_degree_one_of_nontrivial
      refine ⟨v.1, ?_⟩
      have hdeg_eq : F.degree v.1 = Tcomp.degree v := by
        rw [← F.card_neighborFinset_eq_degree, ← Tcomp.card_neighborFinset_eq_degree]
        refine Finset.card_bij
          (fun a ha ↦ ⟨a, (ConnectedComponent.sound
            (Adj.reachable ((F.mem_neighborFinset v.1 a).mp ha)).symm).trans v.2⟩) ?_ ?_ ?_
        · intro a ha
          exact (Tcomp.mem_neighborFinset v _).mpr ((F.mem_neighborFinset v.1 a).mp ha)
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro b hbm
          exact ⟨b.1, (F.mem_neighborFinset v.1 b.1).mpr ((Tcomp.mem_neighborFinset v b).mp hbm),
            Subtype.ext rfl⟩
      omega
  obtain ⟨⟨v, hvU⟩, hvdeg⟩ := hex_deg1
  have hvC : v ∉ C := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hvU)).2
  have hv_not_leaf : T.degree v ≠ 1 := fun h1 ↦
    hvC (subset_twoClosure T (treeLeaves T) ((mem_treeLeaves T v).mpr h1))
  have hv_gt2 : 2 < T.degree v := by
    have h := card_neighbors_inter_greedyTreeB_gt_two T
      (by simp [hA]) hv_not_leaf
    simpa [hA, card_neighborFinset_eq_degree] using h
  have h2cl := (isTwoClosed_iff T C).mp (isTwoClosed_twoClosure T (treeLeaves T)) v hvC
  have hpart : T.neighborFinset v =
      (C.filter fun u ↦ T.Adj v u) ∪ (U.filter fun u ↦ T.Adj v u) := by
    ext u; simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_filter, U, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    tauto
  have hU_nbr : #(U.filter fun u ↦ T.Adj v u) ≤ 1 := by
    have hcard_eq : #(U.filter fun u ↦ T.Adj v u) = F.degree ⟨v, hvU⟩ := by
      rw [← F.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun u hu ↦ ⟨u, Finset.mem_coe.mpr (Finset.mem_filter.mp hu).1⟩)
        ?_ ?_ ?_
      · intro u hu; exact (F.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hu).2
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro ⟨u, hu⟩ hm
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hu, (F.mem_neighborFinset _ _).mp hm⟩,
          rfl⟩
    omega
  have hsum := Finset.card_union_le (C.filter fun u ↦ T.Adj v u) (U.filter fun u ↦ T.Adj v u)
  rw [← hpart, card_neighborFinset_eq_degree] at hsum
  omega

/-- When `greedyTreeA T = ∅`, `treeNonLeafBranchCount T = 0`. -/
theorem treeNonLeafBranchCount_eq_zero_of_greedyTreeA_eq_empty {W : Type*} [Fintype W]
    (T : SimpleGraph W) (hA : greedyTreeA T = ∅) : treeNonLeafBranchCount T = 0 := by
  rw [treeNonLeafBranchCount_def]
  have : IsEmpty {C : (T.induce ((treeCoreB T : Set W)ᶜ)).ConnectedComponent //
      ∃ w : ↥((treeCoreB T : Set W)ᶜ),
        (T.induce ((treeCoreB T : Set W)ᶜ)).connectedComponentMk w = C ∧ w.1 ∈ greedyTreeA T} :=
    ⟨fun ⟨_, _, _, hw⟩ ↦ by simp [hA] at hw⟩
  exact Nat.card_of_isEmpty

/-- When `greedyTreeA T = ∅` on a finite tree `T` with `3 ≤ |W|`, the exact 2-closed invariant
satisfies `alpha2 T ∅ = 2 * #(treeLeaves T)`. -/
theorem alpha2_eq_two_mul_card_treeLeaves_of_greedyTreeA_eq_empty {W : Type*} [Fintype W]
    (T : SimpleGraph W) (hT : T.IsTree) (h3 : 3 ≤ Fintype.card W) (hA : greedyTreeA T = ∅) :
    alpha2 T ∅ = 2 * #(treeLeaves T) := by
  classical
  have hle : alpha2 T ∅ ≤ 2 * #(treeLeaves T) :=
    alpha2_le_of_generalizedExtremalNumber_le T hT (C := 1) (k := #(treeLeaves T)) fun n ↦ by
      simpa using generalizedExtremalNumber_le_of_twoClosure_eq_univ T (treeLeaves T)
        (twoClosure_treeLeaves_eq_univ_of_greedyTreeA_eq_empty T hT hA) (by decide : 1 ≤ 2) n
  have hge : 2 * #(treeLeaves T) ≤ alpha2 T ∅ := by
    let H := treeCoreB T
    have hHcompl : ∀ w : W, w ∈ (Hᶜ : Set W) ↔ w ∈ treeLeaves T := fun w ↦ by
      simp [H, mem_treeCoreB, hA, mem_treeLeaves]
    have hH2 : IsTwoClosed T H := by
      rw [isTwoClosed_def]
      intro v hv u₁ _ u₂ _ h1 h2
      have hvL : T.degree v = 1 := (mem_treeLeaves T v).mp ((hHcompl v).mp hv)
      obtain ⟨u, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hvL
      exact (huniq u₁ h1).trans (huniq u₂ h2).symm
    have hbot : T.induce (Hᶜ : Set W) = ⊥ := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [comap_adj, Function.Embedding.subtype_apply, bot_adj, iff_false]
      intro hadj
      have hu1 : T.degree u = 1 := (mem_treeLeaves T u).mp ((hHcompl u).mp hu)
      have hv1 : T.degree v = 1 := (mem_treeLeaves T v).mp ((hHcompl v).mp hv)
      obtain ⟨_, _, hu_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hu1
      obtain ⟨_, _, hv_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv1
      have hsub : ∀ w : W, w = u ∨ w = v := fun w ↦ by
        obtain ⟨p, _⟩ := hT.connected.exists_isPath u w
        cases p with
        | nil => exact Or.inl rfl
        | cons hux q =>
            have hxv : _ = v := (hu_uniq _ hux).trans (hu_uniq v hadj).symm
            subst hxv
            cases q with
            | nil => exact Or.inr rfl
            | cons hvy _ =>
                have hyu : _ = u := (hv_uniq _ hvy).trans (hv_uniq u hadj.symm).symm
                subst hyu
                rename_i hp
                have hnd := hp.support_nodup
                simp at hnd
      have hle2 : Fintype.card W ≤ 2 := by
        calc Fintype.card W = #(Finset.univ : Finset W) := Finset.card_univ.symm
          _ ≤ #({u, v} : Finset W) := Finset.card_le_card fun w _ ↦ by
              rcases hsub w with rfl | rfl <;> simp
          _ ≤ 2 := Finset.card_le_two
      omega
    have _ : Finite (T.induce (Hᶜ : Set W)).ConnectedComponent :=
      Finite.of_surjective (T.induce (Hᶜ : Set W)).connectedComponentMk fun C ↦ C.exists_rep
    let _ : Fintype (T.induce (Hᶜ : Set W)).ConnectedComponent := Fintype.ofFinite _
    have h_eq : ∀ {a b : ↥(Hᶜ : Set W)}, (T.induce (Hᶜ : Set W)).Reachable a b → a = b := by
      intro a b hr
      rw [hbot] at hr
      obtain ⟨p⟩ := hr
      cases p with
      | nil => rfl
      | cons h _ => exact absurd h (by simp)
    let e : (T.induce (Hᶜ : Set W)).ConnectedComponent ≃ ↥(treeLeaves T) :=
      { toFun := fun C ↦ ⟨C.exists_rep.choose.1, (hHcompl _).mp C.exists_rep.choose.2⟩
        invFun := fun ⟨v, hv⟩ ↦
          (T.induce (Hᶜ : Set W)).connectedComponentMk ⟨v, (hHcompl v).mpr hv⟩
        left_inv := fun C ↦ C.exists_rep.choose_spec
        right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <|
          congrArg (Subtype.val : ↥(Hᶜ : Set W) → W) (h_eq (ConnectedComponent.exact
            ((T.induce (Hᶜ : Set W)).connectedComponentMk
              ⟨v, (hHcompl v).mpr hv⟩).exists_rep.choose_spec)) }
    have hsc : 2 * #(treeLeaves T) ≤ score2 T H := by
      rw [score2_eq]
      calc 2 * #(treeLeaves T) = ∑ _ : (T.induce (Hᶜ : Set W)).ConnectedComponent, 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr e, Fintype.card_coe,
              smul_eq_mul, mul_comm]
        _ ≤ ∑ C : (T.induce (Hᶜ : Set W)).ConnectedComponent,
              max 2 (compCard T H C + 1 - compBridgeCount T H C) :=
            Finset.sum_le_sum fun _ _ ↦ le_max_left 2 _
    exact hsc.trans (score2_le_alpha2 T (Finset.empty_subset _) hH2)
  omega

/-- **Theorem 1.2 validity regime**: whenever `T` is a finite tree on `≥ 3` vertices with
`greedyTreeA T = ∅`, Gerbner's formula holds with `s = treeNonLeafBranchCount T`:
`ex(n, T, K_{2, t}) = Θ(n ^ (|L| + (|A| + s) / 2))` for every `t ≥ 2`. -/
theorem generalizedExtremalNumber_isTree_isTheta_paper_of_greedyTreeA_eq_empty
    {W : Type*} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree) (h3 : 3 ≤ Fintype.card W)
    (hA : greedyTreeA T = ∅) {t : ℕ} (ht : 2 ≤ t) :
    (fun n : ℕ ↦
      (generalizedExtremalNumber n T (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^
        ((#(treeLeaves T) : ℝ) +
          ((#(greedyTreeA T) : ℝ) + (treeNonLeafBranchCount T : ℝ)) / 2)) := by
  have hexp : (#(treeLeaves T) : ℝ) +
      ((#(greedyTreeA T) : ℝ) + (treeNonLeafBranchCount T : ℝ)) / 2 =
      (alpha2 T ∅ : ℝ) / 2 := by
    rw [alpha2_eq_two_mul_card_treeLeaves_of_greedyTreeA_eq_empty T hT h3 hA,
      hA, treeNonLeafBranchCount_eq_zero_of_greedyTreeA_eq_empty T hA, Finset.card_empty]
    push_cast; ring
  rw [hexp]
  refine ⟨?_, generalizedExtremalNumber_isTree_isOmega_alpha2 T hT ht⟩
  have hexp2 : (alpha2 T ∅ : ℝ) / 2 = (#(treeLeaves T) : ℝ) := by
    rw [alpha2_eq_two_mul_card_treeLeaves_of_greedyTreeA_eq_empty T hT h3 hA]
    push_cast; ring
  rw [hexp2, Asymptotics.isBigO_iff]
  refine ⟨((t - 1) ^ (Fintype.card W - #(treeLeaves T)) : ℕ), Eventually.of_forall fun n ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) _)]
  exact_mod_cast generalizedExtremalNumber_le_of_twoClosure_eq_univ T (treeLeaves T)
    (twoClosure_treeLeaves_eq_univ_of_greedyTreeA_eq_empty T hT hA) (by omega : 1 ≤ t) n

/-- Non-vacuity witness for the Theorem 1.2 validity regime: for every star `K_{1, d}` with
`d ≥ 3` and every `t ≥ 2`, `greedyTreeA (K_{1, d}) = ∅`, `¬ IsPaperNiceTree (K_{1, d})`, and
`ex(n, K_{1, d}, K_{2, t}) = Θ(n ^ d)`. -/
theorem generalizedExtremalNumber_completeBipartiteGraph_one_isTheta {d t : ℕ}
    (hd : 3 ≤ d) (ht : 2 ≤ t) :
    (fun n : ℕ ↦
      (generalizedExtremalNumber n (completeBipartiteGraph (Fin 1) (Fin d))
        (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (d : ℝ)) := by
  have h3 : 3 ≤ Fintype.card (Fin 1 ⊕ Fin d) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have hth := generalizedExtremalNumber_isTree_isTheta_paper_of_greedyTreeA_eq_empty
    (completeBipartiteGraph (Fin 1) (Fin d)) (isTree_completeBipartiteGraph_one d)
    h3 (greedyTreeA_completeBipartiteGraph_one hd) ht
  rwa [card_treeLeaves_completeBipartiteGraph_one (by omega : 2 ≤ d),
    greedyTreeA_completeBipartiteGraph_one hd,
    treeNonLeafBranchCount_eq_zero_of_greedyTreeA_eq_empty _
      (greedyTreeA_completeBipartiteGraph_one hd),
    Finset.card_empty, Nat.cast_zero, add_zero, zero_div, add_zero] at hth

end ValidityRegime

/-! ### 6. Universal Sharp Order of Magnitude for Every Finite Tree -/

section UniversalTheta

/-- **Universal sharp order of magnitude for trees (sharp repair of Theorem 1.2,
``, `main.tex:206–209`)**: for every finite tree `T` and every `t ≥ 2`,
`ex(n, T, K_{2, t}) = Θ(n ^ (alpha2 T ∅ / 2))`. -/
theorem generalizedExtremalNumber_isTree_isTheta_alpha2 {W : Type*} [Fintype W]
    (T : SimpleGraph W) (hT : T.IsTree) {t : ℕ} (ht : 2 ≤ t) :
    (fun n : ℕ ↦
      (generalizedExtremalNumber n T (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((alpha2 T ∅ : ℝ) / 2)) :=
  ⟨generalizedExtremalNumber_isTree_isBigO_alpha2 T hT ht,
   generalizedExtremalNumber_isTree_isOmega_alpha2 T hT ht⟩

end UniversalTheta

/-! ### 7. Necessity of Nice Trees for $t$-Füredi-Goodness (`main.tex:189, 211`) -/

section NonNiceNecessity

private lemma card_edgeFinset_add_card_connectedComponent_eq_card {α : Type*} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    [Fintype G.ConnectedComponent] (hG : G.IsAcyclic) :
    #G.edgeFinset + Fintype.card G.ConnectedComponent = Fintype.card α := by
  classical
  let S (C : G.ConnectedComponent) : Finset α :=
    Finset.univ.filter fun x : α ↦ G.connectedComponentMk x = C
  have htree (C : G.ConnectedComponent) : (G.induce (S C : Set α)).IsTree := by
    have hne : Nonempty ↥(S C : Set α) := by
      obtain ⟨x, rfl⟩ := C.exists_rep
      exact ⟨⟨x, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)⟩⟩
    refine ⟨⟨fun a b ↦ ?_⟩, hG.induce _⟩
    have hreach : G.Reachable a.1 b.1 :=
      ConnectedComponent.exact
        (((Finset.mem_filter.mp (Finset.mem_coe.mp a.2)).2).trans
          ((Finset.mem_filter.mp (Finset.mem_coe.mp b.2)).2.symm))
    obtain ⟨w⟩ := hreach
    refine ⟨w.induce (S C : Set α) fun x hx ↦ ?_⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (ConnectedComponent.sound (w.takeUntil x hx).reachable).symm.trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp a.2)).2⟩)
  have htree_card (C : G.ConnectedComponent) :
      #(G.induce (S C : Set α)).edgeFinset + 1 = #(S C) := by
    have h := (htree C).card_edgeFinset
    have hcoe : Fintype.card ↥(S C : Set α) = #(S C) :=
      (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe)).trans
        (Fintype.card_coe (S C))
    exact h.trans hcoe
  have hpartV : ∑ C : G.ConnectedComponent, #(S C) = Fintype.card α := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · congr 1; ext x; simp [S]
    · intro C₁ _ C₂ _ hne
      refine Finset.disjoint_left.mpr fun x h1 h2 ↦ hne ?_
      exact ((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2
  have hpartE : ∑ C : G.ConnectedComponent, #(G.induce (S C : Set α)).edgeFinset =
      #G.edgeFinset := by
    let E (C : G.ConnectedComponent) : Finset (Sym2 α) :=
      G.edgeFinset.filter fun e ↦ ∀ x ∈ e, G.connectedComponentMk x = C
    have hEC (C : G.ConnectedComponent) : #(G.induce (S C : Set α)).edgeFinset = #(E C) := by
      refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) (fun e he ↦ ?_)
        (fun e₁ _ e₂ _ h ↦ Sym2.map.injective Subtype.val_injective h) (fun e he ↦ ?_)
      · rcases e with ⟨a, b⟩
        rw [mem_edgeFinset] at he
        refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr he, fun x hx ↦ ?_⟩
        obtain ⟨y, _, rfl⟩ := Sym2.mem_map.mp hx
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp y.2)).2
      · rcases e with ⟨a, b⟩
        obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp he
        have ha : a ∈ (S C : Set α) :=
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem a (by simp)⟩)
        have hb : b ∈ (S C : Set α) :=
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem b (by simp)⟩)
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩),
          mem_edgeFinset.mpr (show (G.induce (S C : Set α)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from
            mem_edgeFinset.mp hadj), rfl⟩
    rw [Finset.sum_congr rfl fun C _ ↦ hEC C, ← Finset.card_biUnion]
    · congr 1; ext e
      rcases e with ⟨a, b⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, E]
      refine ⟨fun ⟨_, hadj, _⟩ ↦ hadj, fun hadj ↦ ⟨G.connectedComponentMk a, hadj, fun x hx ↦ ?_⟩⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · rfl
      · exact (ConnectedComponent.sound (mem_edgeFinset.mp hadj).reachable).symm
    · intro C₁ _ C₂ _ hne
      refine Finset.disjoint_left.mpr fun e h1 h2 ↦ hne ?_
      rcases e with ⟨a, b⟩
      exact ((Finset.mem_filter.mp h1).2 a (by simp)).symm.trans
        ((Finset.mem_filter.mp h2).2 a (by simp))
  have hsum := Finset.sum_congr rfl fun C (_ : C ∈ Finset.univ) ↦ htree_card C
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    hpartE, hpartV] at hsum
  exact hsum

private def edgesIn {W : Type*} [Fintype W] [DecidableEq W] (T : SimpleGraph W)
    [DecidableRel T.Adj] (X : Finset W) : Finset (Sym2 W) :=
  T.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ X

private lemma card_edgesIn_eq_card_induce {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (X : Finset W) :
    #(edgesIn T X) = #(T.induce (X : Set W)).edgeFinset := by
  classical
  symm
  refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) (fun e he ↦ ?_)
    (fun e₁ _ e₂ _ h ↦ Sym2.map.injective Subtype.val_injective h) (fun e he ↦ ?_)
  · rcases e with ⟨a, b⟩
    rw [mem_edgeFinset] at he
    refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr he, fun v hv ↦ ?_⟩
    obtain ⟨y, _, rfl⟩ := Sym2.mem_map.mp hv
    exact Finset.mem_coe.mp y.2
  · rcases e with ⟨a, b⟩
    obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp he
    have ha : a ∈ (X : Set W) := Finset.mem_coe.mpr (hmem a (by simp))
    have hb : b ∈ (X : Set W) := Finset.mem_coe.mpr (hmem b (by simp))
    exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩),
      mem_edgeFinset.mpr (show (T.induce (X : Set W)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from
        mem_edgeFinset.mp hadj), rfl⟩

private lemma card_edgesIn_insert {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {X : Finset W} {v : W} (hv : v ∉ X) :
    #(edgesIn T (insert v X)) = #(edgesIn T X) + #(X.filter fun u ↦ T.Adj v u) := by
  have hunion : edgesIn T (insert v X) =
      edgesIn T X ∪ (X.filter fun u ↦ T.Adj v u).image (fun u ↦ s(v, u)) := by
    ext e
    rcases e with ⟨a, b⟩
    simp only [edgesIn, Finset.mem_union, Finset.mem_filter, Finset.mem_image, mem_edgeFinset,
      Sym2.mem_iff, Finset.mem_insert]
    constructor
    · rintro ⟨hab, hall⟩
      by_cases ha : a = v
      · subst ha
        have hb : b ∈ X := (hall b (Or.inr rfl)).resolve_left (T.ne_of_adj hab).symm
        exact Or.inr ⟨b, ⟨hb, hab⟩, rfl⟩
      · by_cases hb : b = v
        · subst hb
          have haX : a ∈ X := (hall a (Or.inl rfl)).resolve_left (T.ne_of_adj hab)
          exact Or.inr ⟨a, ⟨haX, hab.symm⟩, Sym2.eq_swap⟩
        · exact Or.inl ⟨hab, fun w hw ↦ by
            rcases hw with rfl | rfl
            · exact (hall w (Or.inl rfl)).resolve_left ha
            · exact (hall w (Or.inr rfl)).resolve_left hb⟩
    · rintro (⟨hab, hall⟩ | ⟨u, ⟨huX, hvu⟩, heq⟩)
      · exact ⟨hab, fun w hw ↦ Or.inr (hall w hw)⟩
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hvu, fun w hw ↦ by
            rcases hw with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr huX]⟩
        · exact ⟨hvu.symm, fun w hw ↦ by
            rcases hw with rfl | rfl <;> [exact Or.inr huX; exact Or.inl rfl]⟩
  have hdisj : Disjoint (edgesIn T X) ((X.filter fun u ↦ T.Adj v u).image (fun u ↦ s(v, u))) := by
    refine Finset.disjoint_left.mpr fun e h1 h2 ↦ ?_
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
    exact hv ((Finset.mem_filter.mp h1).2 v (by simp))
  have hinj : Set.InjOn (fun u : W ↦ s(v, u)) (X.filter fun u ↦ T.Adj v u) := by
    intro u₁ _ u₂ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]

private lemma two_mul_card_edgesIn {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (X : Finset W) :
    2 * #(edgesIn T X) = ∑ v ∈ X, #(X.filter fun u ↦ T.Adj v u) := by
  classical
  rw [card_edgesIn_eq_card_induce, ← (T.induce (X : Set W)).sum_degrees_eq_twice_card_edges,
    ← Finset.sum_coe_sort X (fun v ↦ #(X.filter fun u ↦ T.Adj v u))]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← (T.induce (X : Set W)).card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun u hu ↦ ?_)
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_coe.mp u.2, ((T.induce (X : Set W)).mem_neighborFinset v u).mp hu⟩
  · obtain ⟨huX, hadj⟩ := Finset.mem_filter.mp hu
    exact ⟨⟨u, Finset.mem_coe.mpr huX⟩,
      ((T.induce (X : Set W)).mem_neighborFinset v ⟨u, Finset.mem_coe.mpr huX⟩).mpr hadj, rfl⟩

private lemma sym2_eq_of_ne_mem {W : Type*} {e : Sym2 W} {x y : W}
    (hxy : x ≠ y) (hx : x ∈ e) (hy : y ∈ e) : e = s(x, y) := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
    · exact absurd rfl hxy
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hxy

private lemma card_edgeFinset_eq_edgesIn_add_compl_add_bridges {W : Type*} [Fintype W]
    [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj] (H : Finset W)
    [Fintype (T.induce (Hᶜ : Set W)).ConnectedComponent] :
    #T.edgeFinset = #(edgesIn T H) + #(edgesIn T Hᶜ) +
      ∑ C : (T.induce (Hᶜ : Set W)).ConnectedComponent, compBridgeCount T H C := by
  classical
  let eCross : Finset (Sym2 W) :=
    T.edgeFinset.filter fun e ↦ (∃ u ∈ e, u ∈ H) ∧ (∃ v ∈ e, v ∉ H)
  have hpart : T.edgeFinset = (edgesIn T H ∪ edgesIn T Hᶜ) ∪ eCross := by
    ext e
    rcases e with ⟨a, b⟩
    simp only [edgesIn, eCross, Finset.mem_union, Finset.mem_filter, Finset.mem_compl,
      Sym2.mem_iff]
    constructor
    · intro hab
      by_cases ha : a ∈ H <;> by_cases hb : b ∈ H
      · exact Or.inl (Or.inl ⟨hab, fun w hw ↦ by rcases hw with rfl | rfl <;> assumption⟩)
      · exact Or.inr ⟨hab, ⟨a, Or.inl rfl, ha⟩, ⟨b, Or.inr rfl, hb⟩⟩
      · exact Or.inr ⟨hab, ⟨b, Or.inr rfl, hb⟩, ⟨a, Or.inl rfl, ha⟩⟩
      · exact Or.inl (Or.inr ⟨hab, fun w hw ↦ by rcases hw with rfl | rfl <;> assumption⟩)
    · rintro ((⟨hab, _⟩ | ⟨hab, _⟩) | ⟨hab, _⟩) <;> exact hab
  have hd1 : Disjoint (edgesIn T H) (edgesIn T Hᶜ) :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦ by
      rcases e with ⟨a, b⟩
      exact (Finset.mem_compl.mp ((Finset.mem_filter.mp h2).2 a (by simp)))
        ((Finset.mem_filter.mp h1).2 a (by simp))
  have hd2 : Disjoint (edgesIn T H ∪ edgesIn T Hᶜ) eCross :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦ by
      rcases Finset.mem_union.mp h1 with hH | hHc
      · obtain ⟨_, _, v, hv, hvH⟩ := Finset.mem_filter.mp h2
        exact hvH ((Finset.mem_filter.mp hH).2 v hv)
      · obtain ⟨_, ⟨u, hu, huH⟩, _⟩ := Finset.mem_filter.mp h2
        exact (Finset.mem_compl.mp ((Finset.mem_filter.mp hHc).2 u hu)) huH
  have hcross : #eCross =
      ∑ C : (T.induce (Hᶜ : Set W)).ConnectedComponent, compBridgeCount T H C := by
    have hsum_nat :
        ∑ C : (T.induce (Hᶜ : Set W)).ConnectedComponent, compBridgeCount T H C =
          Nat.card {p : ↥(Hᶜ : Set W) × ↥H // T.Adj p.1.1 p.2.1} := by
      simp_rw [compBridgeCount_def]
      rw [← Nat.card_sigma]
      refine Nat.card_congr
        { toFun := fun ⟨_, ⟨p, _, hadj⟩⟩ ↦ ⟨p, hadj⟩
          invFun := fun ⟨p, hadj⟩ ↦ ⟨(T.induce (Hᶜ : Set W)).connectedComponentMk p.1,
            ⟨p, rfl, hadj⟩⟩
          left_inv := fun ⟨C, ⟨p, hmk, hadj⟩⟩ ↦ by subst hmk; rfl
          right_inv := fun _ ↦ rfl }
    rw [hsum_nat, ← Fintype.card_coe eCross, Fintype.card_eq_nat_card]
    symm
    refine Nat.card_congr
      { toFun := fun ⟨⟨u, h⟩, hadj⟩ ↦ ⟨s(u.1, h.1), Finset.mem_filter.mpr
          ⟨mem_edgeFinset.mpr hadj, ⟨h.1, by simp, h.2⟩, ⟨u.1, by simp, u.2⟩⟩⟩
        invFun := fun ⟨e, he⟩ ↦ by
          have hmem := Finset.mem_filter.mp he
          let h0 : W := hmem.2.1.choose
          have hh0 : h0 ∈ e ∧ h0 ∈ H := hmem.2.1.choose_spec
          let u0 : W := hmem.2.2.choose
          have hu0 : u0 ∈ e ∧ u0 ∉ H := hmem.2.2.choose_spec
          have hne : u0 ≠ h0 := fun heq ↦ hu0.2 (heq ▸ hh0.2)
          have he_eq : e = s(u0, h0) := sym2_eq_of_ne_mem hne hu0.1 hh0.1
          exact ⟨⟨⟨u0, hu0.2⟩, ⟨h0, hh0.2⟩⟩, by
            have hadj : s(u0, h0) ∈ T.edgeFinset := he_eq ▸ hmem.1
            exact mem_edgeFinset.mp hadj⟩
        left_inv := fun ⟨⟨u, h⟩, hadj⟩ ↦ by
          apply Subtype.ext
          set he : s(u.1, h.1) ∈ eCross := Finset.mem_filter.mpr
            ⟨mem_edgeFinset.mpr hadj, ⟨h.1, by simp, h.2⟩, ⟨u.1, by simp, u.2⟩⟩
          have hhspec := (Finset.mem_filter.mp he).2.1.choose_spec
          have huspec := (Finset.mem_filter.mp he).2.2.choose_spec
          have hu_eq : (Finset.mem_filter.mp he).2.2.choose = u.1 := by
            rcases Sym2.mem_iff.mp huspec.1 with h1 | h1
            · exact h1
            · exact absurd (h1.symm ▸ h.2) huspec.2
          have hh_eq : (Finset.mem_filter.mp he).2.1.choose = h.1 := by
            rcases Sym2.mem_iff.mp hhspec.1 with h1 | h1
            · exact absurd (h1 ▸ hhspec.2) u.2
            · exact h1
          exact Prod.ext (Subtype.ext hu_eq) (Subtype.ext hh_eq)
        right_inv := fun ⟨e, he⟩ ↦ by
          apply Subtype.ext
          have hmem := Finset.mem_filter.mp he
          have hhspec := hmem.2.1.choose_spec
          have huspec := hmem.2.2.choose_spec
          have hne : hmem.2.2.choose ≠ hmem.2.1.choose := fun h ↦ huspec.2 (h ▸ hhspec.2)
          exact (sym2_eq_of_ne_mem hne huspec.1 hhspec.1).symm }
  rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hcross]

/-- **Exponent gap for non-nice trees (`main.tex:189, 211`)**: every finite tree `T` on at least
three vertices that is not nice satisfies `|V(T)| + 2 ≤ alpha2 T ∅`, strictly above the
Füredi-graph exponent `(|V(T)| + 1) / 2`. -/
theorem card_add_two_le_alpha2_of_not_isPaperNiceTree {W : Type*} [Fintype W]
    (T : SimpleGraph W) (hT : T.IsTree) (h3 : 3 ≤ Fintype.card W)
    (hnot : ¬ IsPaperNiceTree T) :
    Fintype.card W + 2 ≤ alpha2 T ∅ := by
  classical
  let Q' := treeCoreB T
  have hQ'_ne : Q'.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact hnot ((isPaperNiceTree_iff_treeCoreB_eq_empty T hT h3).mpr hempty)
  let ℱ : Finset (Finset W) :=
    Finset.univ.filter fun X ↦
      Q' ⊆ X ∧ Disjoint X (treeLeaves T) ∧
        2 * #X + #(edgesIn T Q') ≤ 2 * #Q' + #(edgesIn T X)
  have hQ'_mem : Q' ∈ ℱ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, ?_, le_rfl⟩
    exact Finset.disjoint_left.mpr fun v hvQ hvL ↦
      ((mem_treeCoreB_iff T v).mp hvQ).2 ((mem_treeLeaves_iff T v).mp hvL)
  obtain ⟨H, hH_mem, hH_max⟩ := ℱ.exists_max_image Finset.card ⟨Q', hQ'_mem⟩
  obtain ⟨hQ'H, hH_disj, hH_ineq⟩ := (Finset.mem_filter.mp hH_mem).2
  have hH_cl : IsTwoClosed T H := by
    rw [isTwoClosed_iff]
    intro v hvH
    by_contra hgt
    push Not at hgt
    have hv_notLeaf : v ∉ treeLeaves T := by
      intro hvL
      obtain ⟨u, _, hu_uniq⟩ := (mem_treeLeaves_iff T v).mp hvL
      have hsub : H.filter (fun w ↦ T.Adj v w) ⊆ {u} := fun w hw ↦
        Finset.mem_singleton.mpr (hu_uniq w (Finset.mem_filter.mp hw).2)
      have hle1 : #(H.filter fun w ↦ T.Adj v w) ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      omega
    have hins_mem : insert v H ∈ ℱ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ'H.trans (Finset.subset_insert v H),
        Finset.disjoint_insert_left.mpr ⟨hv_notLeaf, hH_disj⟩, ?_⟩
      rw [Finset.card_insert_of_notMem hvH, card_edgesIn_insert T hvH]
      omega
    have hle := hH_max (insert v H) hins_mem
    rw [Finset.card_insert_of_notMem hvH] at hle
    omega
  let LQ' : Finset W := (treeLeaves T).filter fun ℓ ↦ ∃ u ∈ Q', T.Adj ℓ u
  have hQ'_deg : 3 * #Q' ≤ 2 * #(edgesIn T Q') + #LQ' := by
    have h1 : 3 * #Q' ≤ ∑ v ∈ Q', (#(Q'.filter fun u ↦ T.Adj v u) +
        #(LQ'.filter fun ℓ ↦ T.Adj v ℓ)) := by
      calc 3 * #Q' = ∑ _v ∈ Q', 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ Q', (#(Q'.filter fun u ↦ T.Adj v u) + #(LQ'.filter fun ℓ ↦ T.Adj v ℓ)) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          obtain ⟨hvB, hvNL⟩ := (mem_treeCoreB_iff T v).mp hv
          have hdeg_ne1 : T.degree v ≠ 1 := fun h1 ↦
            hvNL (degree_eq_one_iff_existsUnique_adj.mp h1)
          have hgt2 := card_neighbors_inter_greedyTreeB_gt_two T hvB hdeg_ne1
          have hsub : T.neighborFinset v \ greedyTreeA T ⊆
              (Q'.filter fun u ↦ T.Adj v u) ∪ (LQ'.filter fun ℓ ↦ T.Adj v ℓ) := by
            intro w hw
            obtain ⟨hwN, hwNotA⟩ := Finset.mem_sdiff.mp hw
            have hwB : w ∈ greedyTreeB T := (mem_greedyTreeB T w).mpr hwNotA
            have hvw : T.Adj v w := (T.mem_neighborFinset v w).mp hwN
            by_cases hwL : w ∈ treeLeaves T
            · exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwL, v, hv, hvw.symm⟩, hvw⟩)
            · exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨(mem_treeCoreB_iff T w).mpr
                  ⟨hwB, fun h ↦ hwL ((mem_treeLeaves_iff T w).mpr h)⟩, hvw⟩)
          have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          omega
    rw [Finset.sum_add_distrib, ← two_mul_card_edgesIn T Q'] at h1
    have hLQ'_sum : ∑ v ∈ Q', #(LQ'.filter fun ℓ ↦ T.Adj v ℓ) = #LQ' := by
      have hcomm : ∑ v ∈ Q', #(LQ'.filter fun ℓ ↦ T.Adj v ℓ) =
          ∑ ℓ ∈ LQ', #(Q'.filter fun v ↦ T.Adj v ℓ) := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      rw [hcomm]
      have heach : ∀ ℓ ∈ LQ', #(Q'.filter fun v ↦ T.Adj v ℓ) = 1 := fun ℓ hℓ ↦ by
        obtain ⟨hℓL, u, huQ', hℓu⟩ := Finset.mem_filter.mp hℓ
        obtain ⟨u', _, hu'_uniq⟩ := (mem_treeLeaves_iff T ℓ).mp hℓL
        have hu_eq : Q'.filter (fun v ↦ T.Adj v ℓ) = {u} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun ⟨_, hvℓ⟩ ↦ (hu'_uniq v hvℓ.symm).trans (hu'_uniq u hℓu).symm, ?_⟩
          rintro rfl; exact ⟨huQ', hℓu.symm⟩
        rw [hu_eq, Finset.card_singleton]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_one]
    linarith
  have hQ'_acyc : #(edgesIn T Q') + 1 ≤ #Q' := by
    have _ : Finite (T.induce (Q' : Set W)).ConnectedComponent :=
      Finite.of_surjective _ Quot.mk_surjective
    let _ := Fintype.ofFinite (T.induce (Q' : Set W)).ConnectedComponent
    have hcc := card_edgeFinset_add_card_connectedComponent_eq_card (T.induce (Q' : Set W))
      (hT.isAcyclic.induce _)
    have hcard_q : Fintype.card ↥(Q' : Set W) = #Q' :=
      (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe)).trans
        (Fintype.card_coe Q')
    rw [hcard_q, ← card_edgesIn_eq_card_induce] at hcc
    obtain ⟨q₀, hq₀⟩ := hQ'_ne
    have hpos : 1 ≤ Fintype.card (T.induce (Q' : Set W)).ConnectedComponent :=
      Fintype.card_pos_iff.mpr ⟨(T.induce (Q' : Set W)).connectedComponentMk ⟨q₀, hq₀⟩⟩
    omega
  have hC_ineq : 2 * #H + 1 ≤ #(edgesIn T H) + #LQ' := by omega
  have _ : Finite (T.induce (Hᶜ : Set W)).ConnectedComponent :=
    Finite.of_surjective _ Quot.mk_surjective
  let _ := Fintype.ofFinite (T.induce (Hᶜ : Set W)).ConnectedComponent
  let k := Fintype.card (T.induce (Hᶜ : Set W)).ConnectedComponent
  have hHc_eq : #(edgesIn T Hᶜ) + k = #Hᶜ := by
    have hcc := card_edgeFinset_add_card_connectedComponent_eq_card (T.induce (Hᶜ : Set W))
      (hT.isAcyclic.induce _)
    have hcard_coe : Fintype.card ↥(Hᶜ : Set W) = #Hᶜ :=
      (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl.symm)).trans
        (Fintype.card_coe Hᶜ)
    have hcard_e : #(edgesIn T Hᶜ) = #(T.induce (Hᶜ : Set W)).edgeFinset := by
      symm
      refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) (fun e he ↦ ?_)
        (fun e₁ _ e₂ _ h ↦ Sym2.map.injective Subtype.val_injective h) (fun e he ↦ ?_)
      · rcases e with ⟨a, b⟩
        rw [mem_edgeFinset] at he
        refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr he, fun v hv ↦ ?_⟩
        obtain ⟨y, _, rfl⟩ := Sym2.mem_map.mp hv
        exact Finset.mem_compl.mpr y.2
      · rcases e with ⟨a, b⟩
        obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp he
        have ha : a ∈ (Hᶜ : Set W) := Finset.mem_compl.mp (hmem a (by simp))
        have hb : b ∈ (Hᶜ : Set W) := Finset.mem_compl.mp (hmem b (by simp))
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩),
          mem_edgeFinset.mpr (show (T.induce (Hᶜ : Set W)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from
            mem_edgeFinset.mp hadj), rfl⟩
    rw [hcard_e, ← hcard_coe]
    exact hcc
  have hT_edges : #T.edgeFinset + 1 = Fintype.card W := hT.card_edgeFinset
  have hpart := card_edgeFinset_eq_edgesIn_add_compl_add_bridges T H
  have hH_add_Hc : #H + #Hᶜ = Fintype.card W := by
    rw [Finset.card_compl]; exact Nat.add_sub_of_le (Finset.card_le_univ H)
  let eCrossSum := ∑ C : (T.induce (Hᶜ : Set W)).ConnectedComponent, compBridgeCount T H C
  have hB_eq : #(edgesIn T H) + eCrossSum + 1 = #H + k := by
    change #(edgesIn T H) + (∑ C, compBridgeCount T H C) + 1 = #H + k
    omega
  have hcomp_sum : ∑ C : (T.induce (Hᶜ : Set W)).ConnectedComponent, compCard T H C = #Hᶜ := by
    simp_rw [compCard_def]
    rw [← Nat.card_sigma, ← Fintype.card_coe Hᶜ, Fintype.card_eq_nat_card]
    refine Nat.card_congr
      { toFun := fun ⟨_, ⟨w, _⟩⟩ ↦ ⟨w.1, Finset.mem_compl.mpr w.2⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨(T.induce (Hᶜ : Set W)).connectedComponentMk
          ⟨w, Finset.mem_compl.mp hw⟩, ⟨⟨w, Finset.mem_compl.mp hw⟩, rfl⟩⟩
        left_inv := fun ⟨C, ⟨w, hmk⟩⟩ ↦ by subst hmk; rfl
        right_inv := fun _ ↦ rfl }
  let leafComp (ℓ : ↥LQ') : (T.induce (Hᶜ : Set W)).ConnectedComponent :=
    (T.induce (Hᶜ : Set W)).connectedComponentMk
      ⟨ℓ.1, Finset.disjoint_right.mp hH_disj (Finset.mem_filter.mp ℓ.2).1⟩
  have hleaf_singleton (ℓ : ↥LQ') :
      ∀ w : ↥(Hᶜ : Set W), (T.induce (Hᶜ : Set W)).connectedComponentMk w = leafComp ℓ →
        w.1 = ℓ.1 := by
    intro w hw
    have hreach := ConnectedComponent.exact hw.symm
    obtain ⟨p⟩ := hreach
    cases p with
    | nil => rfl
    | @cons _ b _ hadj _ =>
        exfalso
        obtain ⟨hℓL, u, huQ', hℓu⟩ := Finset.mem_filter.mp ℓ.2
        obtain ⟨u', _, hu'_uniq⟩ := (mem_treeLeaves_iff T ℓ.1).mp hℓL
        have hb_eq : b.1 = u :=
          (hu'_uniq b.1 hadj).trans (hu'_uniq u hℓu).symm
        exact b.2 (hb_eq ▸ hQ'H huQ')
  have hleaf_inj : Function.Injective leafComp := fun ℓ₁ ℓ₂ heq ↦
    Subtype.ext (hleaf_singleton ℓ₂ ⟨ℓ₁.1, Finset.disjoint_right.mp hH_disj
      (Finset.mem_filter.mp ℓ₁.2).1⟩ heq)
  let leafComps : Finset (T.induce (Hᶜ : Set W)).ConnectedComponent := Finset.univ.image leafComp
  have hcard_leafComps : #leafComps = #LQ' := by
    rw [Finset.card_image_of_injective _ hleaf_inj, Finset.card_univ, Fintype.card_coe]
  have hbridge_le (C : (T.induce (Hᶜ : Set W)).ConnectedComponent) :
      compBridgeCount T H C ≤ compCard T H C := by
    rw [compBridgeCount_eq_sum, compCard_def, ← Fintype.card_eq_nat_card, ← Finset.card_univ,
      Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun w _ ↦ (isTwoClosed_iff T H).mp hH_cl w.1.1 w.1.2
  have hleaf_term (C : (T.induce (Hᶜ : Set W)).ConnectedComponent) (hC : C ∈ leafComps) :
      compCard T H C + 1 + 1 ≤
        max 2 (compCard T H C + 1 - compBridgeCount T H C) + compBridgeCount T H C := by
    obtain ⟨ℓ, -, rfl⟩ := Finset.mem_image.mp hC
    have hcc1 : compCard T H (leafComp ℓ) = 1 := by
      rw [compCard_def]
      refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦
        Subtype.ext (Subtype.ext ((hleaf_singleton ℓ a.1 a.2).trans
          (hleaf_singleton ℓ b.1 b.2).symm))⟩,
        ⟨⟨⟨ℓ.1, Finset.disjoint_right.mp hH_disj (Finset.mem_filter.mp ℓ.2).1⟩, rfl⟩⟩⟩
    have hcb1 : 1 ≤ compBridgeCount T H (leafComp ℓ) := by
      obtain ⟨_, u, huQ', hℓu⟩ := Finset.mem_filter.mp ℓ.2
      rw [compBridgeCount_def]
      exact Nat.card_pos_iff.mpr ⟨⟨⟨⟨ℓ.1, Finset.disjoint_right.mp hH_disj
          (Finset.mem_filter.mp ℓ.2).1⟩, ⟨u, hQ'H huQ'⟩⟩, rfl, hℓu⟩, Subtype.finite⟩
    have hle := hbridge_le (leafComp ℓ)
    omega
  have hA_ineq : k + Fintype.card W + #LQ' ≤ score2 T H + eCrossSum + #H := by
    have hsum : ∑ C : (T.induce (Hᶜ : Set W)).ConnectedComponent,
        (compCard T H C + 1 + if C ∈ leafComps then 1 else 0) ≤
        ∑ C : (T.induce (Hᶜ : Set W)).ConnectedComponent,
          (max 2 (compCard T H C + 1 - compBridgeCount T H C) + compBridgeCount T H C) := by
      refine Finset.sum_le_sum fun C _ ↦ ?_
      by_cases hC : C ∈ leafComps
      · simp only [hC, ↓reduceIte]; exact hleaf_term C hC
      · simp only [hC, ↓reduceIte, add_zero]
        have hle := hbridge_le C
        omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hcomp_sum,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id,
      Finset.filter_mem_eq_inter, Finset.univ_inter, hcard_leafComps, ← score2_eq] at hsum
    change #Hᶜ + k + #LQ' ≤ score2 T H + eCrossSum at hsum
    omega
  have hscore_ge : Fintype.card W + 2 ≤ score2 T H := by omega
  exact hscore_ge.trans (score2_le_alpha2 T (Finset.empty_subset H) hH_cl)

/-- **Order-of-magnitude separation for non-nice trees (`main.tex:211`)**: for every finite
non-nice tree `T` on at least three vertices and every `t ≥ 2`, the Füredi-graph copy count
`N(T, F(n, t))` is strictly smaller in order of magnitude than `ex(n, T, K_{2, t})`. -/
theorem copyCount_furediGraph_isLittleO_generalizedExtremalNumber_of_not_isPaperNiceTree
    {W : Type*} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree) (h3 : 3 ≤ Fintype.card W)
    (hnot : ¬ IsPaperNiceTree T) {t : ℕ} (ht : 2 ≤ t) :
    (fun n : ℕ ↦ ((furediGraph n t).copyCount T : ℝ)) =o[atTop]
      (fun n : ℕ ↦
        (generalizedExtremalNumber n T (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ)) := by
  have hgap : Fintype.card W + 2 ≤ alpha2 T ∅ :=
    card_add_two_le_alpha2_of_not_isPaperNiceTree T hT h3 hnot
  have hlt : ((Fintype.card W : ℝ) + 1) / 2 < (alpha2 T ∅ : ℝ) / 2 := by
    have hgap_r : (Fintype.card W : ℝ) + 2 ≤ (alpha2 T ∅ : ℝ) := by exact_mod_cast hgap
    linarith
  have hlo : (fun n : ℕ ↦ (n : ℝ) ^ (((Fintype.card W : ℝ) + 1) / 2)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((alpha2 T ∅ : ℝ) / 2)) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have hsub : 0 < (alpha2 T ∅ : ℝ) / 2 - ((Fintype.card W : ℝ) + 1) / 2 := sub_pos.mpr hlt
      refine ((tendsto_rpow_neg_atTop hsub).comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_sub hn0]
      congr 1; ring
    · filter_upwards [eventually_ge_atTop 1] with n hn h0
      exact absurd h0 (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'
  have hF_O : (fun n : ℕ ↦ ((furediGraph n t).copyCount T : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (((Fintype.card W : ℝ) + 1) / 2)) :=
    (copyCount_isTree_furediGraph_isTheta ht T hT).1
  exact (hF_O.trans_isLittleO hlo).trans_isBigO
    (generalizedExtremalNumber_isTree_isOmega_alpha2 T hT ht)

/-- **Necessity of nice trees (`main.tex:189, 211`)**: no non-nice tree on at least three
vertices is $t$-Füredi-good for any `t ≥ 2`. -/
theorem not_isFurediGood_of_not_isPaperNiceTree {W : Type*} [Fintype W]
    (T : SimpleGraph W) (hT : T.IsTree) (h3 : 3 ≤ Fintype.card W)
    (hnot : ¬ IsPaperNiceTree T) {t : ℕ} (ht : 2 ≤ t) :
    ¬ IsFurediGood t T := by
  intro hgood
  have hlo :=
    copyCount_furediGraph_isLittleO_generalizedExtremalNumber_of_not_isPaperNiceTree
      T hT h3 hnot ht
  have hself : (fun n : ℕ ↦ ((furediGraph n t).copyCount T : ℝ)) =o[atTop]
      (fun n : ℕ ↦ ((furediGraph n t).copyCount T : ℝ)) :=
    hlo.trans_isBigO ((isFurediGood_def t T).mp hgood).isBigO
  have hbound := hself.bound (show (0 : ℝ) < 1 / 2 by norm_num)
  have htheta_low := (copyCount_isTree_furediGraph_isTheta ht T hT).2
  obtain ⟨C, hC⟩ := htheta_low.bound
  obtain ⟨n, hn1, hbn, hCn⟩ := ((eventually_ge_atTop 1).and (hbound.and hC)).exists
  have hpos_pow : (0 : ℝ) < (n : ℝ) ^ (((Fintype.card W : ℝ) + 1) / 2) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _
  have hF_pos : (0 : ℝ) < ((furediGraph n t).copyCount T : ℝ) := by
    by_contra hle
    push Not at hle
    have hzero : ((furediGraph n t).copyCount T : ℝ) = 0 :=
      le_antisymm hle (Nat.cast_nonneg _)
    rw [hzero, norm_zero, mul_zero, Real.norm_of_nonneg hpos_pow.le] at hCn
    linarith
  rw [Real.norm_of_nonneg hF_pos.le] at hbn
  linarith

end NonNiceNecessity

end Papers.arxiv_2107_10610
