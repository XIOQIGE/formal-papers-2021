module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiwei Guo, Orcun Karaca, Sepide Azhdari,
   Maryam Kamgarpour, Giancarlo Ferrari-Trecate, "Actuator Placement for Structural
   Controllability beyond Strong Connectivity and towards Robustness", arXiv:2104.01850,
   https://arxiv.org/abs/2104.01850. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01850.LongHorizonGreedy
public import Papers.arxiv_2104_01850.RobustBackup

/-!
# Worked Examples and Joint Witnesses

This module provides concrete, non-degenerate worked examples and network witnesses verifying the
main theorems of Guo, Karaca, Azhdari, Kamgarpour, and Ferrari-Trecate (`arXiv:2104.01850`) under
standard Lean axioms:

1. **Example 1 (`exp: forwardFeas`, Section II-B)**:
   the 4-node linear system with state matrix
   $$A = \begin{bmatrix} 0 & -0.5 & -0.8 & -0.6 \\
     1 & 0 & 0 & 0 \\ 1 & 0 & 0 & 0 \\ 1 & 0 & 0 & 0 \end{bmatrix},$$
   proving $\bar{m}(\emptyset) = 2$, $K = 2$ is the minimum actuator count for dilation-freeness
   ($\emptyset \notin \tilde{\mathcal{C}}_1$ and $\emptyset \in \tilde{\mathcal{C}}_2$), and
   $S = \{v_3, v_4\}$ belongs to $\mathcal{C}_2$ and renders $(A, B(S))$ structurally
   controllable.
2. **Non-strongly-connected multi-SCC network witness (Sections III–IV)**:
   the 5-node directed network `multiSCCMatrix` with two distinct source SCCs ($\{0\}$ and $\{1\}$)
   and a downstream dilation branch ($\{2, 3\}$), jointly exercising Proposition 2 (`LHFG` vs `FG`),
   Assumption 2 (`HasEssentialActuator`), Theorem 1 (alternating-path DFR backup $2 \mapsto 3$),
   and Corollary 1 (`IsOptimalP2` and minimum hitting set $\mathcal{B} = \{0, 1, 3\}$ of size $3$).
3. **Non-strongly-connected Proposition 1 + Assumption 2 witness (Sections III-A and IV)**:
   the 5-node directed network `prop1WitnessMatrix` consisting of two disjoint directed chains
   $0 \to 1 \to 2$ and $3 \to 4$, proving $n_{\mathcal{T}} = 2$, $k = 2$, satisfaction of the
   hypotheses $n > K \ge k + n_{\mathcal{T}}$ of Proposition 1 at $K = 4$, and
   `HasEssentialActuator` for $S = \{0, 1, 2, 3\}$ despite $K = 4 > k = 2$ (`root.tex` line 411).

## Main declarations

* `example1Matrix`, `example1Matrix_def`, `example1_maxMatchingCard_empty`,
  `example1_not_extensible_one`, `example1_extensible_two`, `example1_dilationFeasible_pair`,
  `example1_structurallyControllable_pair`.
* `multiSCCMatrix`, `multiSCCMatrix_def`, `multiSCC_not_stronglyConnected`,
  `multiSCC_joint_witness`.
* `prop1WitnessMatrix`, `prop1WitnessMatrix_def`, `prop1Witness_not_stronglyConnected`,
  `prop1Witness_sourceSCCCount`, `prop1Witness_minActuatorCount`, `prop1Witness_proposition1`,
  `prop1Witness_hasEssentialActuator`.

## Source correspondence

* `root.tex`:
  * Example 1 (``): `example1Matrix`, `example1_maxMatchingCard_empty`,
    `example1_not_extensible_one`, `example1_extensible_two`, `example1_dilationFeasible_pair`,
    `example1_structurallyControllable_pair`.
  * Section III-A (``) & Section IV (Assumption 2 remark,
    `root.tex` line 411): `prop1WitnessMatrix`, `prop1Witness_not_stronglyConnected`,
    `prop1Witness_sourceSCCCount`, `prop1Witness_minActuatorCount`,
    `prop1Witness_proposition1`, `prop1Witness_hasEssentialActuator`.
  * Section III-B (`LHFG` vs `FG`, Proposition 2) & Section IV (Assumption 2, Theorem 1,
    Corollary 1): `multiSCCMatrix`, `multiSCC_not_stronglyConnected`, `multiSCC_joint_witness`.

## Formalization notes

None.
-/

public section

open Finset Function Matrix SimpleGraph

namespace Papers.arxiv_2104_01850

/-! ### Helper: constructing matchings from explicit right-partner maps -/

section MatchingHelper
variable {V : Type*} [Fintype V]

/-- Map a left-side tag `V ⊕ V` to `leftState` or `leftAct` in `AuxVert V`. -/
private def auxLeftVert : V ⊕ V → AuxVert V
  | .inl v => leftState v
  | .inr k => leftAct k

omit [Fintype V] in
private lemma auxLeftVert_eq_inl (x : V ⊕ V) : auxLeftVert x = (.inl x : AuxVert V) := by
  cases x with
  | inl v => exact leftState_def v
  | inr k => exact leftAct_def k

omit [Fintype V] in
private lemma auxLeftVert_injective : Injective (auxLeftVert (V := V)) := by
  intro x y h
  rw [auxLeftVert_eq_inl, auxLeftVert_eq_inl] at h
  exact Sum.inl.inj h

/-- Construct a subgraph of `auxBipartiteGraph D S` matching each `u ∈ U` with `auxLeftVert (f u)`.
-/
private def matchingSubgraphOfFn {D : Digraph V} {S : Finset V} (U : Finset V) (f : U → V ⊕ V)
    (hadj : ∀ u : U, (auxBipartiteGraph D S).Adj (auxLeftVert (f u)) (rightState u.1)) :
    (auxBipartiteGraph D S).Subgraph where
  verts := (Set.range fun u : U ↦ auxLeftVert (f u)) ∪ (Set.range fun u : U ↦ rightState u.1)
  Adj x y :=
    (∃ u : U, x = auxLeftVert (f u) ∧ y = rightState u.1) ∨
    (∃ u : U, x = rightState u.1 ∧ y = auxLeftVert (f u))
  adj_sub := by
    rintro _ _ (⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩)
    · exact hadj u
    · exact (hadj u).symm
  edge_vert := by
    rintro _ _ (⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩)
    · exact .inl ⟨u, rfl⟩
    · exact .inr ⟨u, rfl⟩
  symm := ⟨by
    rintro _ _ (⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩)
    · exact .inr ⟨u, rfl, rfl⟩
    · exact .inl ⟨u, rfl, rfl⟩⟩

omit [Fintype V] in
private lemma matchingSubgraphOfFn_spec {D : Digraph V} {S : Finset V} {U : Finset V}
    {f : U → V ⊕ V} (hinj : Injective f)
    {hadj : ∀ u : U, (auxBipartiteGraph D S).Adj (auxLeftVert (f u)) (rightState u.1)} :
    (matchingSubgraphOfFn U f hadj).IsMatching ∧
      matchingEdgeCard D S (matchingSubgraphOfFn U f hadj) = U.card := by
  refine ⟨?_, ?_⟩
  · rintro x (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · refine ⟨rightState u.1, Or.inl ⟨u, rfl, rfl⟩, ?_⟩
      rintro y (⟨u', h1, rfl⟩ | ⟨u', h2, _⟩)
      · rw [hinj (auxLeftVert_injective h1)]
      · dsimp only at h2; rw [auxLeftVert_eq_inl, rightState_def] at h2; cases h2
    · refine ⟨auxLeftVert (f u), Or.inr ⟨u, rfl, rfl⟩, ?_⟩
      rintro y (⟨u', h1, _⟩ | ⟨u', h2, rfl⟩)
      · dsimp only at h1; rw [rightState_def, auxLeftVert_eq_inl] at h1; cases h1
      · rw [Subtype.ext (rightState_injective h2)]
  · have hbij : Set.BijOn (fun u : U ↦ s(auxLeftVert (f u), rightState u.1))
        Set.univ (matchingSubgraphOfFn U f hadj).edgeSet := by
      refine ⟨fun u _ ↦ (matchingSubgraphOfFn U f hadj).mem_edgeSet.mpr (Or.inl ⟨u, rfl, rfl⟩),
        fun u₁ _ u₂ _ h ↦ ?_, fun e he ↦ ?_⟩
      · simp only [Sym2.eq_iff] at h
        rcases h with ⟨-, hr⟩ | ⟨h₁, -⟩
        · exact Subtype.ext (rightState_injective hr)
        · rw [auxLeftVert_eq_inl, rightState_def] at h₁; cases h₁
      · induction e using Sym2.ind with
        | _ x y =>
          rw [Subgraph.mem_edgeSet] at he
          rcases he with ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩
          · exact ⟨u, Set.mem_univ u, rfl⟩
          · exact ⟨u, Set.mem_univ u, Sym2.eq_swap⟩
    rw [matchingEdgeCard_def, ← hbij.ncard_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_coe]

/-- Construct a matching of cardinality `Fintype.card V` in `auxBipartiteGraph D S` from an
injective right-partner map `f : V → V ⊕ V`. -/
private theorem perfectMatching_of_fn {D : Digraph V} {S : Finset V}
    (f : V → V ⊕ V) (hinj : Injective f)
    (hadj : ∀ u : V, (auxBipartiteGraph D S).Adj (auxLeftVert (f u)) (rightState u)) :
    maxMatchingCard D S = Fintype.card V := by
  apply le_antisymm (maxMatchingCard_le_card D S)
  obtain ⟨hM, hcard⟩ := matchingSubgraphOfFn_spec (U := Finset.univ)
    (f := fun u ↦ f u.1) (fun _ _ h ↦ Subtype.ext (hinj h)) (hadj := fun u ↦ hadj u.1)
  rw [Finset.card_univ] at hcard
  exact hcard ▸ le_maxMatchingCard hM

end MatchingHelper

/-! ### Example 1 (`exp: forwardFeas`): 4-node star-cycle system -/

section Example1

/-- State matrix $A \in \mathbb{R}^{\mathrm{Fin}\,4 \times \mathrm{Fin}\,4}$ of Example 1
(``), using 0-based indices `0, 1, 2, 3` for $v_1, v_2, v_3, v_4$. -/
def example1Matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -0.5, -0.8, -0.6; 1, 0, 0, 0; 1, 0, 0, 0; 1, 0, 0, 0]

/-- Definitional unfolding of `example1Matrix`. -/
lemma example1Matrix_def :
    example1Matrix =
      !![0, -0.5, -0.8, -0.6; 1, 0, 0, 0; 1, 0, 0, 0; 1, 0, 0, 0] := by
  unfold example1Matrix; rfl

/-- In `stateDigraph example1Matrix`, `(u, v)` is an arc iff `(u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0)`. -/
private lemma stateDigraph_example1Matrix_adj (u v : Fin 4) :
    (stateDigraph example1Matrix).Adj u v ↔ (u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0) := by
  fin_cases u <;> fin_cases v <;>
    simp [stateDigraph_def, example1Matrix] <;> norm_num

/-- In $\mathcal{H}_b(\emptyset)$ for Example 1, every matching has cardinality at most `2` because
every edge touches either `leftState 0` or `rightState 0`. -/
theorem example1_maxMatchingCard_empty :
    maxMatchingCard (stateDigraph example1Matrix) ∅ = 2 := by
  let D := stateDigraph example1Matrix
  apply le_antisymm
  · rw [maxMatchingCard_def]
    refine csSup_le (nonempty_matchingCard D ∅) ?_
    rintro m ⟨M, hM, rfl⟩
    let cov : Finset (AuxVert (Fin 4)) := {leftState 0, rightState 0}
    have hex : ∀ e ∈ M.edgeSet, ∃ z ∈ cov, z ∈ e := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [Subgraph.mem_edgeSet] at he
        have hadj := M.adj_sub he
        rcases x with (i | k) | j <;> rcases y with (i' | k') | j'
        · exact (not_auxBipartiteGraph_adj_inl D ∅ _ _ hadj).elim
        · exact (not_auxBipartiteGraph_adj_inl D ∅ _ _ hadj).elim
        · rw [← leftState_def, ← rightState_def] at hadj ⊢
          have hadjD := (auxBipartiteGraph_adj_leftState_rightState D ∅ i j').mp hadj
          rcases (stateDigraph_example1Matrix_adj i j').mp hadjD with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact ⟨leftState 0, by simp [cov], Sym2.mem_mk_left _ _⟩
          · exact ⟨rightState 0, by simp [cov], Sym2.mem_mk_right _ _⟩
        · exact (not_auxBipartiteGraph_adj_inl D ∅ _ _ hadj).elim
        · exact (not_auxBipartiteGraph_adj_inl D ∅ _ _ hadj).elim
        · rw [← leftAct_def, ← rightState_def] at hadj
          exact False.elim (by
            simpa using (auxBipartiteGraph_adj_leftAct_rightState D ∅ k j').mp hadj)
        · rw [← rightState_def, ← leftState_def] at hadj ⊢
          have hadjD := (auxBipartiteGraph_adj_leftState_rightState D ∅ i' j).mp hadj.symm
          rcases (stateDigraph_example1Matrix_adj i' j).mp hadjD with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact ⟨leftState 0, by simp [cov], Sym2.mem_mk_right _ _⟩
          · exact ⟨rightState 0, by simp [cov], Sym2.mem_mk_left _ _⟩
        · rw [← rightState_def, ← leftAct_def] at hadj
          exact False.elim (by
            simpa using (auxBipartiteGraph_adj_leftAct_rightState D ∅ k' j).mp hadj.symm)
        · rw [← rightState_def, ← rightState_def] at hadj
          exact (not_auxBipartiteGraph_adj_rightState D ∅ j j' hadj).elim
    choose g hg using fun e : M.edgeSet ↦ hex e.1 e.2
    have edge_eq : ∀ {e : Sym2 (AuxVert (Fin 4))}, e ∈ M.edgeSet → ∀ {z : AuxVert (Fin 4)},
        z ∈ e → ∃ w, M.Adj z w ∧ e = s(z, w) := by
      intro e he z hz
      induction e using Sym2.ind with
      | _ a b =>
        rw [Subgraph.mem_edgeSet] at he; rw [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact ⟨b, he, rfl⟩
        · exact ⟨a, he.symm, Sym2.eq_swap⟩
    have hg_inj : Injective g := by
      intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hgeq
      obtain ⟨w₁, hadj₁, heq₁⟩ := edge_eq he₁ (hg ⟨e₁, he₁⟩).2
      obtain ⟨w₂, hadj₂, heq₂⟩ := edge_eq he₂ (hgeq ▸ (hg ⟨e₂, he₂⟩).2)
      rw [hM.eq_of_adj_left hadj₁ hadj₂] at heq₁
      exact Subtype.ext (heq₁.trans heq₂.symm)
    let gCov : M.edgeSet → cov := fun e ↦ ⟨g e, (hg e).1⟩
    have hgCov_inj : Injective gCov := fun e₁ e₂ h ↦ hg_inj (Subtype.mk.inj h)
    have hfin : M.edgeSet.Finite := Set.toFinite M.edgeSet
    have := hfin.fintype
    rw [matchingEdgeCard_def, ← Nat.card_coe_set_eq M.edgeSet, Nat.card_eq_fintype_card]
    calc Fintype.card M.edgeSet
        ≤ Fintype.card cov := Fintype.card_le_of_injective gCov hgCov_inj
      _ = cov.card := Fintype.card_coe cov
      _ ≤ 2 := Finset.card_insert_le _ _
  · let f₂ : ({0, 1} : Finset (Fin 4)) → Fin 4 ⊕ Fin 4 := fun u ↦
      if u.1 = 0 then .inl 1 else .inl 0
    have hf₂_inj : Injective f₂ := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · cases Finset.mem_singleton.mp hb'; simp [f₂] at hab
      · cases Finset.mem_singleton.mp ha'; simp [f₂] at hab
      · cases Finset.mem_singleton.mp ha'; cases Finset.mem_singleton.mp hb'; rfl
    have hf₂_adj : ∀ u : ({0, 1} : Finset (Fin 4)),
        (auxBipartiteGraph D ∅).Adj (auxLeftVert (f₂ u)) (rightState u.1) := by
      rintro ⟨a, ha⟩
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · dsimp only [f₂, auxLeftVert]
        exact (auxBipartiteGraph_adj_leftState_rightState D ∅ 1 0).mpr
          ((stateDigraph_example1Matrix_adj 1 0).mpr (Or.inr ⟨by decide, rfl⟩))
      · cases Finset.mem_singleton.mp ha'; dsimp only [f₂, auxLeftVert]
        exact (auxBipartiteGraph_adj_leftState_rightState D ∅ 0 1).mpr
          ((stateDigraph_example1Matrix_adj 0 1).mpr (Or.inl ⟨rfl, by decide⟩))
    obtain ⟨hM, hcard⟩ := matchingSubgraphOfFn_spec hf₂_inj (hadj := hf₂_adj)
    have hcard2 : matchingEdgeCard D ∅ (matchingSubgraphOfFn {0, 1} f₂ hf₂_adj) = 2 :=
      hcard.trans (by decide)
    exact hcard2 ▸ le_maxMatchingCard hM

/-- In Example 1, $\emptyset \notin \tilde{\mathcal{C}}_1$ (one actuator is insufficient for
dilation-freeness). -/
theorem example1_not_extensible_one :
    ¬ ExtensibleDilationFeasible (stateDigraph example1Matrix) 1 ∅ := by
  rw [extensibleDilationFeasible_iff_maxMatchingCard_ge, example1_maxMatchingCard_empty]; simp

/-- In Example 1, $\emptyset \in \tilde{\mathcal{C}}_2$ (two actuators suffice for
dilation-freeness). -/
theorem example1_extensible_two :
    ExtensibleDilationFeasible (stateDigraph example1Matrix) 2 ∅ := by
  rw [extensibleDilationFeasible_iff_maxMatchingCard_ge, example1_maxMatchingCard_empty]; simp

/-- In Example 1, $S = \{v_3, v_4\}$ (`{2, 3}` in 0-based indexing) belongs to $\mathcal{C}_2$. -/
theorem example1_dilationFeasible_pair :
    DilationFeasible (stateDigraph example1Matrix) 2 ({2, 3} : Finset (Fin 4)) := by
  rw [dilationFeasible_iff_maxMatchingCard_eq]
  refine ⟨by decide, perfectMatching_of_fn
    (fun j : Fin 4 ↦ match j with | 0 => .inl 1 | 1 => .inl 0 | 2 => .inr 2 | 3 => .inr 3)
    (by decide) ?_⟩
  intro j
  fin_cases j <;> dsimp only [auxLeftVert]
  · exact (auxBipartiteGraph_adj_leftState_rightState _ _ 1 0).mpr
      ((stateDigraph_example1Matrix_adj 1 0).mpr (Or.inr ⟨by decide, rfl⟩))
  · exact (auxBipartiteGraph_adj_leftState_rightState _ _ 0 1).mpr
      ((stateDigraph_example1Matrix_adj 0 1).mpr (Or.inl ⟨rfl, by decide⟩))
  · exact (auxBipartiteGraph_adj_leftAct_rightState _ _ 2 2).mpr ⟨by decide, rfl⟩
  · exact (auxBipartiteGraph_adj_leftAct_rightState _ _ 3 3).mpr ⟨by decide, rfl⟩

/-- In Example 1, $S = \{v_3, v_4\}$ renders $(A, B(S))$ structurally controllable. -/
theorem example1_structurallyControllable_pair :
    IsStructurallyControllable example1Matrix (actuatorMatrix ({2, 3} : Finset (Fin 4))) := by
  rw [isStructurallyControllable_actuatorMatrix_iff]
  refine ⟨?_, ((dilationFeasible_def _ _ _).mp example1_dilationFeasible_pair).2⟩
  intro v
  fin_cases v
  · exact ⟨2, by decide, Relation.ReflTransGen.single
      ((stateDigraph_example1Matrix_adj 2 0).mpr (Or.inr ⟨by decide, rfl⟩))⟩
  · exact ⟨2, by decide, Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single
        ((stateDigraph_example1Matrix_adj 2 0).mpr (Or.inr ⟨by decide, rfl⟩)))
      (Relation.ReflTransGen.single
        ((stateDigraph_example1Matrix_adj 0 1).mpr (Or.inl ⟨rfl, by decide⟩)))⟩
  · exact ⟨2, by decide, Relation.ReflTransGen.refl⟩
  · exact ⟨3, by decide, Relation.ReflTransGen.refl⟩

end Example1

/-! ### Non-strongly-connected multi-SCC network witness (Sections III–IV) -/

section MultiSCCWitness

/-- 5-node directed network with two distinct source SCCs (`{0}` and `{1}`) and a downstream
dilation branch (`0 → 2`, `0 → 3`, `1 → 4`). -/
def multiSCCMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0]

/-- Definitional unfolding of `multiSCCMatrix`. -/
lemma multiSCCMatrix_def :
    multiSCCMatrix =
      !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0] := by
  unfold multiSCCMatrix; rfl

private lemma stateDigraph_multiSCCMatrix_adj (u v : Fin 5) :
    (stateDigraph multiSCCMatrix).Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) := by
  fin_cases u <;> fin_cases v <;> simp [stateDigraph_def, multiSCCMatrix]

private lemma multiSCC_reflTransGen_zero (v : Fin 5)
    (hv : Relation.ReflTransGen (stateDigraph multiSCCMatrix).Adj v 0) : v = 0 := by
  rcases Relation.ReflTransGen.cases_tail hv with h | ⟨_, -, hc⟩
  · exact h.symm
  · rw [stateDigraph_multiSCCMatrix_adj] at hc; simp at hc

private lemma multiSCC_reflTransGen_one (v : Fin 5)
    (hv : Relation.ReflTransGen (stateDigraph multiSCCMatrix).Adj v 1) : v = 1 := by
  rcases Relation.ReflTransGen.cases_tail hv with h | ⟨_, -, hc⟩
  · exact h.symm
  · rw [stateDigraph_multiSCCMatrix_adj] at hc; simp at hc

private lemma multiSCC_stateInNeighbors_two_three :
    stateInNeighbors (stateDigraph multiSCCMatrix) ({2, 3} : Finset (Fin 5)) = {0} := by
  ext w; rw [mem_stateInNeighbors]; fin_cases w <;> simp [multiSCCMatrix]

/-- `stateDigraph multiSCCMatrix` is not strongly connected (e.g., `1` is not reachable from
`0`). -/
theorem multiSCC_not_stronglyConnected :
    ¬ @Quiver.IsStronglyConnected (Fin 5) ⟨(stateDigraph multiSCCMatrix).AdjHom⟩ := by
  intro hsc; obtain ⟨p⟩ := hsc 0 1
  cases multiSCC_reflTransGen_one 0 (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩)

/-- Joint witness on `multiSCCMatrix` exercising Proposition 2 (`LHFG` vs `FG`), Assumption 2
(`HasEssentialActuator`), Theorem 1 (alternating-path DFR backup `3` for `2`), and Corollary 1
(`IsOptimalP2` and minimum hitting set `{0, 1, 3}`). -/
theorem multiSCC_joint_witness (f : Finset (Fin 5) → ℝ) :
    let D := stateDigraph multiSCCMatrix
    let S : Finset (Fin 5) := {0, 1, 2}
    let ℬ : Finset (Fin 5) := {0, 1, 3}
    DilationFeasible D 3 S ∧
    IsStructurallyControllable multiSCCMatrix (actuatorMatrix S) ∧
    HasEssentialActuator multiSCCMatrix S ∧
    (∃ (M₀ : (auxBipartiteGraph D S).Subgraph),
      M₀.IsMatching ∧ matchingEdgeCard D S M₀ = 5 ∧
      IsBackupAlternatingPath D S M₀ 2 3 [(0, 3)]) ∧
    IsDFRBackup D S 2 3 ∧
    IsOptimalP2 multiSCCMatrix S ℬ ∧
    Set.IsHittingSet (feasibleBackupFamily multiSCCMatrix S) (ℬ : Set (Fin 5)) ∧
    f (longHorizonGreedy D f 3 S 0) ≤ f (forwardGreedy D f 3 S 0) := by
  let D := stateDigraph multiSCCMatrix
  let S : Finset (Fin 5) := {0, 1, 2}
  let ℬ : Finset (Fin 5) := {0, 1, 3}
  have hadj02 : D.Adj 0 2 := (stateDigraph_multiSCCMatrix_adj 0 2).mpr (Or.inl ⟨rfl, rfl⟩)
  have hadj03 : D.Adj 0 3 := (stateDigraph_multiSCCMatrix_adj 0 3).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hadj14 : D.Adj 1 4 := (stateDigraph_multiSCCMatrix_adj 1 4).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  let f₀ : Fin 5 → Fin 5 ⊕ Fin 5 := fun j ↦
    match j with | 0 => .inr 0 | 1 => .inr 1 | 2 => .inr 2 | 3 => .inl 0 | 4 => .inl 1
  have hf₀_inj : Injective f₀ := by decide
  have hf₀_adj :
      ∀ u : Fin 5, (auxBipartiteGraph D S).Adj (auxLeftVert (f₀ u)) (rightState u) := by
    intro u
    fin_cases u <;> dsimp only [f₀, auxLeftVert]
    · exact (auxBipartiteGraph_adj_leftAct_rightState D S 0 0).mpr ⟨by decide, rfl⟩
    · exact (auxBipartiteGraph_adj_leftAct_rightState D S 1 1).mpr ⟨by decide, rfl⟩
    · exact (auxBipartiteGraph_adj_leftAct_rightState D S 2 2).mpr ⟨by decide, rfl⟩
    · exact (auxBipartiteGraph_adj_leftState_rightState D S 0 3).mpr hadj03
    · exact (auxBipartiteGraph_adj_leftState_rightState D S 1 4).mpr hadj14
  have hS_df : DilationFeasible D 3 S := by
    rw [dilationFeasible_iff_maxMatchingCard_eq]
    exact ⟨by decide, perfectMatching_of_fn f₀ hf₀_inj hf₀_adj⟩
  have hS_df_prop : IsDilationFree D S := ((dilationFeasible_def D 3 S).mp hS_df).2
  have hS_ctrl : IsStructurallyControllable multiSCCMatrix (actuatorMatrix S) := by
    rw [isStructurallyControllable_actuatorMatrix_iff]
    refine ⟨fun v ↦ ?_, hS_df_prop⟩
    fin_cases v
    · exact ⟨0, by decide, .refl⟩
    · exact ⟨1, by decide, .refl⟩
    · exact ⟨2, by decide, .refl⟩
    · exact ⟨0, by decide, .single hadj03⟩
    · exact ⟨1, by decide, .single hadj14⟩
  have hS_ess : HasEssentialActuator multiSCCMatrix S := by
    rw [hasEssentialActuator_def]
    refine ⟨0, (isEssentialActuator_def multiSCCMatrix S 0).mpr ⟨by decide, fun hsc ↦ ?_⟩⟩
    rw [isStructurallyControllable_actuatorMatrix_iff] at hsc
    obtain ⟨s, hs, hs0⟩ := hsc.1 0
    rw [multiSCC_reflTransGen_zero s hs0] at hs; simp at hs
  let M₀ := matchingSubgraphOfFn Finset.univ (fun u ↦ f₀ u.1) (fun u ↦ hf₀_adj u.1)
  obtain ⟨hM₀, hM₀_card0⟩ := matchingSubgraphOfFn_spec
    (U := Finset.univ) (f := fun u ↦ f₀ u.1) (fun _ _ h ↦ Subtype.ext (hf₀_inj h))
    (hadj := fun u ↦ hf₀_adj u.1)
  have hM₀_card : matchingEdgeCard D S M₀ = 5 := hM₀_card0.trans Finset.card_univ
  have halt : IsBackupAlternatingPath D S M₀ 2 3 [(0, 3)] := by
    rw [isBackupAlternatingPath_def]
    refine ⟨by decide, rfl, by decide, by decide, fun i ↦ ?_⟩
    fin_cases i
    refine ⟨((auxBipartiteGraph_adj_leftState_rightState D S 0 2).mpr hadj02).symm, ?_,
      Or.inl ⟨⟨3, Finset.mem_univ 3⟩, rfl, rfl⟩⟩
    rintro (⟨u, h1, _⟩ | ⟨u, h2, h1⟩)
    · dsimp only at h1; rw [rightState_def, auxLeftVert_eq_inl] at h1; cases h1
    · simp only [↓reduceDIte] at h2
      have hsub : u = ⟨2, Finset.mem_univ 2⟩ := Subtype.ext (rightState_injective h2).symm
      rw [hsub] at h1; dsimp only [f₀, auxLeftVert] at h1
      rw [leftState_def, leftAct_def] at h1; cases h1
  have hdfr23 : IsDFRBackup D S 2 3 := by
    rw [isDFRBackup_def, isDilationFree_iff_maxMatchingCard_eq]
    refine perfectMatching_of_fn (fun j : Fin 5 ↦
      match j with | 0 => .inr 0 | 1 => .inr 1 | 2 => .inl 0 | 3 => .inr 3 | 4 => .inl 1)
      (by decide) ?_
    intro j; fin_cases j <;> dsimp only [auxLeftVert]
    · exact (auxBipartiteGraph_adj_leftAct_rightState _ _ 0 0).mpr ⟨by decide, rfl⟩
    · exact (auxBipartiteGraph_adj_leftAct_rightState _ _ 1 1).mpr ⟨by decide, rfl⟩
    · exact (auxBipartiteGraph_adj_leftState_rightState _ _ 0 2).mpr hadj02
    · exact (auxBipartiteGraph_adj_leftAct_rightState _ _ 3 3).mpr ⟨by decide, rfl⟩
    · exact (auxBipartiteGraph_adj_leftState_rightState _ _ 1 4).mpr hadj14
  have hfeas23 : IsFeasibleBackup D S 2 3 := by
    rw [isFeasibleBackup_def]
    refine ⟨fun v ↦ ?_, (isDFRBackup_def D S 2 3).mp hdfr23⟩
    fin_cases v
    · exact ⟨0, by decide, .refl⟩
    · exact ⟨1, by decide, .refl⟩
    · exact ⟨0, by decide, .single hadj02⟩
    · exact ⟨3, by decide, .refl⟩
    · exact ⟨1, by decide, .single hadj14⟩
  have hP2 : IsFeasibleP2 multiSCCMatrix S ℬ := by
    rw [isFeasibleP2_iff_forall_mem_feasibleBackupSet]
    intro v hv
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · refine ⟨0, by decide, mem_feasibleBackupSet.mpr ?_⟩
      rw [isFeasibleBackup_def, Finset.insert_erase (by decide : (0 : Fin 5) ∈ S)]
      exact ⟨(isStructurallyControllable_actuatorMatrix_iff.mp hS_ctrl).1, hS_df_prop⟩
    · refine ⟨1, by decide, mem_feasibleBackupSet.mpr ?_⟩
      rw [isFeasibleBackup_def, Finset.insert_erase (by decide : (1 : Fin 5) ∈ S)]
      exact ⟨(isStructurallyControllable_actuatorMatrix_iff.mp hS_ctrl).1, hS_df_prop⟩
    · exact ⟨3, by decide, mem_feasibleBackupSet.mpr hfeas23⟩
  have hP2_opt : IsOptimalP2 multiSCCMatrix S ℬ := by
    rw [isOptimalP2_def]
    refine ⟨hP2, fun ℬ' hℬ' ↦ ?_⟩
    rw [isFeasibleP2_def] at hℬ'
    have hsource : ∀ (z : Fin 5), z ∈ S →
        (∀ w, Relation.ReflTransGen D.Adj w z → w = z) → z ∈ ℬ' := by
      intro z hzS hrt
      obtain ⟨b, hbℬ', hbc⟩ := hℬ' z hzS
      obtain ⟨s, hs, hsz⟩ := (isStructurallyControllable_actuatorMatrix_iff.mp hbc).1 z
      rw [hrt s hsz] at hs
      rcases Finset.mem_insert.mp hs with rfl | h_er
      · exact hbℬ'
      · exact (Finset.notMem_erase z S h_er).elim
    have h0mem : (0 : Fin 5) ∈ ℬ' := hsource 0 (by decide) multiSCC_reflTransGen_zero
    have h1mem : (1 : Fin 5) ∈ ℬ' := hsource 1 (by decide) multiSCC_reflTransGen_one
    have h23mem : ∃ b ∈ ℬ', b ∈ ({2, 3} : Finset (Fin 5)) := by
      obtain ⟨b, hbℬ', hbc⟩ := hℬ' 2 (by decide)
      have hdf := (isDilationFree_iff_card D (insert b (S.erase 2))).mp
        (isStructurallyControllable_actuatorMatrix_iff.mp hbc).2 {2, 3}
      rw [multiSCC_stateInNeighbors_two_three] at hdf
      have hcard_inter : 1 ≤ (insert b (S.erase 2) ∩ ({2, 3} : Finset (Fin 5))).card := by
        have h2 : ({2, 3} : Finset (Fin 5)).card = 2 := by decide
        have h1 : ({0} : Finset (Fin 5)).card = 1 := by decide
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard_inter)
      rw [Finset.mem_inter] at hw
      rcases Finset.mem_insert.mp hw.1 with rfl | h_er
      · exact ⟨w, hbℬ', hw.2⟩
      · exfalso; have hmem23 := hw.2; fin_cases w <;> simp [S] at h_er hmem23
    obtain ⟨b₂, hb₂ℬ', hb₂23⟩ := h23mem
    have hsub : ({0, 1, b₂} : Finset (Fin 5)) ⊆ ℬ' := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({0, 1, b₂} : Finset (Fin 5)).card = 3 := by
      rcases Finset.mem_insert.mp hb₂23 with rfl | h
      · decide
      · rw [Finset.mem_singleton.mp h]; decide
    calc ℬ.card = 3 := by decide
      _ = ({0, 1, b₂} : Finset (Fin 5)).card := hcard3.symm
      _ ≤ ℬ'.card := Finset.card_le_card hsub
  have hprop2 := proposition2_lhfg_le_fg D f ((dilationFeasible_iff_extensible_of_card_eq
    (by decide : S.card = 3)).mp hS_df)
  simp only [show (3 : ℕ) - S.card = 0 by decide] at hprop2
  exact ⟨hS_df, hS_ctrl, hS_ess, ⟨M₀, hM₀, hM₀_card, halt⟩, hdfr23, hP2_opt,
    (isFeasibleP2_iff_isHittingSet multiSCCMatrix S ℬ).mp hP2, hprop2.2.2⟩

end MultiSCCWitness

/-! ### Non-strongly-connected Proposition 1 + Assumption 2 witness (Sections III-A and IV) -/

section Prop1Witness

/-- 5-node directed network with two disjoint directed chains (`0 → 1 → 2` and `3 → 4`),
witnessing Proposition 1 (`K = 4 ≥ k + n_T = 2 + 2`) and Assumption 2 (`root.tex` line 411). -/
def prop1WitnessMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 1, 0]

/-- Definitional unfolding of `prop1WitnessMatrix`. -/
lemma prop1WitnessMatrix_def :
    prop1WitnessMatrix =
      !![0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 1, 0] := by
  unfold prop1WitnessMatrix; rfl

private lemma stateDigraph_prop1WitnessMatrix_adj (u v : Fin 5) :
    (stateDigraph prop1WitnessMatrix).Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 4) := by
  fin_cases u <;> fin_cases v <;> simp [stateDigraph_def, prop1WitnessMatrix]

private lemma prop1Witness_reflTransGen_zero (v : Fin 5)
    (hv : Relation.ReflTransGen (stateDigraph prop1WitnessMatrix).Adj v 0) : v = 0 := by
  rcases Relation.ReflTransGen.cases_tail hv with h | ⟨_, -, hc⟩
  · exact h.symm
  · rw [stateDigraph_prop1WitnessMatrix_adj] at hc; simp at hc

private lemma prop1Witness_reflTransGen_three (v : Fin 5)
    (hv : Relation.ReflTransGen (stateDigraph prop1WitnessMatrix).Adj v 3) : v = 3 := by
  rcases Relation.ReflTransGen.cases_tail hv with h | ⟨_, -, hc⟩
  · exact h.symm
  · rw [stateDigraph_prop1WitnessMatrix_adj] at hc; simp at hc

private lemma prop1Witness_reflTransGen_from_two (v : Fin 5)
    (hv : Relation.ReflTransGen (stateDigraph prop1WitnessMatrix).Adj 2 v) : v = 2 := by
  rcases Relation.ReflTransGen.cases_head hv with h | ⟨_, hc, -⟩
  · exact h.symm
  · rw [stateDigraph_prop1WitnessMatrix_adj] at hc; simp at hc

private lemma prop1Witness_reflTransGen_from_four (v : Fin 5)
    (hv : Relation.ReflTransGen (stateDigraph prop1WitnessMatrix).Adj 4 v) : v = 4 := by
  rcases Relation.ReflTransGen.cases_head hv with h | ⟨_, hc, -⟩
  · exact h.symm
  · rw [stateDigraph_prop1WitnessMatrix_adj] at hc; simp at hc

private lemma prop1Witness_isSourceSCC_singleton (v : Fin 5)
    (hclosed : ∀ u : Fin 5, ¬ (stateDigraph prop1WitnessMatrix).Adj u v) :
    IsSourceSCC (stateDigraph prop1WitnessMatrix) ((stateDigraph prop1WitnessMatrix).toSCC v) :=
  (isSourceSCC_of_closed_adj (D := stateDigraph prop1WitnessMatrix) (S := {v})
    (fun u hu w hw ↦ by rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hw])
    (fun u w hw huw ↦ (hclosed u (Set.mem_singleton_iff.mp hw ▸ huw)).elim)
    (Set.mem_singleton v)).2

/-- `stateDigraph prop1WitnessMatrix` is not strongly connected (e.g., `3` is not reachable from
`0`). -/
theorem prop1Witness_not_stronglyConnected :
    ¬ @Quiver.IsStronglyConnected (Fin 5) ⟨(stateDigraph prop1WitnessMatrix).AdjHom⟩ := by
  intro hsc; obtain ⟨p⟩ := hsc 0 3
  cases prop1Witness_reflTransGen_three 0 (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩)

/-- `stateDigraph prop1WitnessMatrix` has exactly `2` source SCCs (`{0}` and `{3}`). -/
theorem prop1Witness_sourceSCCCount :
    sourceSCCCount (stateDigraph prop1WitnessMatrix) = 2 := by
  classical
  let D := stateDigraph prop1WitnessMatrix
  have hsrc0 : IsSourceSCC D (D.toSCC 0) :=
    prop1Witness_isSourceSCC_singleton 0 fun u hu ↦ by
      rw [stateDigraph_prop1WitnessMatrix_adj] at hu; simp at hu
  have hsrc3 : IsSourceSCC D (D.toSCC 3) :=
    prop1Witness_isSourceSCC_singleton 3 fun u hu ↦ by
      rw [stateDigraph_prop1WitnessMatrix_adj] at hu; simp at hu
  have hne03 : D.toSCC 0 ≠ D.toSCC 3 := fun heq ↦ by
    cases prop1Witness_reflTransGen_three 0 (D.toSCC_eq_iff.mp heq).1
  have hsub : sourceSCCs D = {D.toSCC 0, D.toSCC 3} := by
    ext C
    rw [mem_sourceSCCs, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hsrc
      obtain ⟨v, rfl⟩ := D.toSCC_surjective C
      fin_cases v
      · exact Or.inl rfl
      · have h0 := hsrc.mem_carrier_of_adj (Digraph.SCC.mem_carrier.mpr rfl)
          ((stateDigraph_prop1WitnessMatrix_adj 0 1).mpr (Or.inl ⟨rfl, rfl⟩))
        cases prop1Witness_reflTransGen_zero 1 (D.toSCC_eq_iff.mp (Digraph.SCC.mem_carrier.mp h0)).2
      · have h1 := hsrc.mem_carrier_of_adj (Digraph.SCC.mem_carrier.mpr rfl)
          ((stateDigraph_prop1WitnessMatrix_adj 1 2).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        cases prop1Witness_reflTransGen_from_two 1
          (D.toSCC_eq_iff.mp (Digraph.SCC.mem_carrier.mp h1)).2
      · exact Or.inr rfl
      · have h3 := hsrc.mem_carrier_of_adj (Digraph.SCC.mem_carrier.mpr rfl)
          ((stateDigraph_prop1WitnessMatrix_adj 3 4).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        cases prop1Witness_reflTransGen_from_four 3
          (D.toSCC_eq_iff.mp (Digraph.SCC.mem_carrier.mp h3)).2
    · rintro (rfl | rfl) <;> assumption
  rw [sourceSCCCount_def, hsub, Finset.card_pair hne03]

/-- The minimum dilation-free actuator count for `stateDigraph prop1WitnessMatrix` is `2`,
realized by `{0, 3}`. -/
theorem prop1Witness_minActuatorCount :
    minActuatorCount (stateDigraph prop1WitnessMatrix) = 2 := by
  let D := stateDigraph prop1WitnessMatrix
  apply le_antisymm
  · have hdf03 : DilationFeasible D 2 ({0, 3} : Finset (Fin 5)) := by
      rw [dilationFeasible_iff_maxMatchingCard_eq]
      refine ⟨by decide, perfectMatching_of_fn (fun j : Fin 5 ↦
        match j with | 0 => .inr 0 | 1 => .inl 0 | 2 => .inl 1 | 3 => .inr 3 | 4 => .inl 3)
        (by decide) ?_⟩
      intro j; fin_cases j <;> dsimp only [auxLeftVert]
      · exact (auxBipartiteGraph_adj_leftAct_rightState D {0, 3} 0 0).mpr ⟨by decide, rfl⟩
      · exact (auxBipartiteGraph_adj_leftState_rightState D {0, 3} 0 1).mpr
          ((stateDigraph_prop1WitnessMatrix_adj 0 1).mpr (Or.inl ⟨rfl, rfl⟩))
      · exact (auxBipartiteGraph_adj_leftState_rightState D {0, 3} 1 2).mpr
          ((stateDigraph_prop1WitnessMatrix_adj 1 2).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact (auxBipartiteGraph_adj_leftAct_rightState D {0, 3} 3 3).mpr ⟨by decide, rfl⟩
      · exact (auxBipartiteGraph_adj_leftState_rightState D {0, 3} 3 4).mpr
          ((stateDigraph_prop1WitnessMatrix_adj 3 4).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    exact minActuatorCount_le hdf03
  · obtain ⟨W, hW⟩ := exists_dilationFeasible_minActuatorCount (stateDigraph prop1WitnessMatrix)
    rw [dilationFeasible_def, isDilationFree_iff_card] at hW
    have hU := hW.2 ({0, 3} : Finset (Fin 5))
    have hin :
        stateInNeighbors (stateDigraph prop1WitnessMatrix) ({0, 3} : Finset (Fin 5)) = ∅ := by
      ext w; rw [mem_stateInNeighbors]; fin_cases w <;> simp [prop1WitnessMatrix]
    rw [hin, Finset.card_empty, Nat.zero_add] at hU
    have h2 : ({0, 3} : Finset (Fin 5)).card = 2 := by decide
    have hle : (W ∩ ({0, 3} : Finset (Fin 5))).card ≤ W.card :=
      Finset.card_le_card Finset.inter_subset_left
    have hcardW : W.card = minActuatorCount (stateDigraph prop1WitnessMatrix) := hW.1
    omega

/-- For `K = 4`, `prop1WitnessMatrix` satisfies all hypotheses `4 < 5` and `2 + 2 ≤ 4` of
`proposition1_arbitrary_graphs`, yielding a `4`-actuator set `Sf` that is dilation-feasible and
structurally controllable. -/
theorem prop1Witness_proposition1 (f : Finset (Fin 5) → ℝ) :
    let D := stateDigraph prop1WitnessMatrix
    let S₀ := initialSetConstruction D f 4
    let Sf := forwardGreedy D f 4 S₀ (4 - S₀.card)
    4 < Fintype.card (Fin 5) ∧
    minActuatorCount D + sourceSCCCount D ≤ 4 ∧
    ExtensibleDilationFeasible D 4 S₀ ∧
    DilationFeasible D 4 Sf ∧
    IsStructurallyControllable prop1WitnessMatrix (actuatorMatrix Sf) := by
  have hKn : 4 < Fintype.card (Fin 5) := by decide
  have hKge :
      minActuatorCount (stateDigraph prop1WitnessMatrix) +
        sourceSCCCount (stateDigraph prop1WitnessMatrix) ≤ 4 := by
    rw [prop1Witness_minActuatorCount, prop1Witness_sourceSCCCount]
  exact ⟨hKn, hKge, proposition1_arbitrary_graphs (A := prop1WitnessMatrix) f hKn hKge⟩

/-- Even when `S = {0, 1, 2, 3}` has cardinality `4 > 2 = minActuatorCount`, `S` is
dilation-feasible and structurally controllable yet satisfies Assumption 2
(`HasEssentialActuator`), since removing node `3` destroys accessibility (`root.tex` line 411). -/
theorem prop1Witness_hasEssentialActuator :
    let D := stateDigraph prop1WitnessMatrix
    let S : Finset (Fin 5) := {0, 1, 2, 3}
    minActuatorCount D < S.card ∧
    DilationFeasible D 4 S ∧
    IsStructurallyControllable prop1WitnessMatrix (actuatorMatrix S) ∧
    HasEssentialActuator prop1WitnessMatrix S := by
  let D := stateDigraph prop1WitnessMatrix
  let S : Finset (Fin 5) := {0, 1, 2, 3}
  have hlt : minActuatorCount D < S.card := by rw [prop1Witness_minActuatorCount]; decide
  have hS_df : DilationFeasible D 4 S := by
    rw [dilationFeasible_iff_maxMatchingCard_eq]
    refine ⟨by decide, perfectMatching_of_fn (fun j : Fin 5 ↦
      match j with | 0 => .inr 0 | 1 => .inr 1 | 2 => .inr 2 | 3 => .inr 3 | 4 => .inl 3)
      (by decide) ?_⟩
    intro j; fin_cases j <;> dsimp only [auxLeftVert]
    · exact (auxBipartiteGraph_adj_leftAct_rightState D S 0 0).mpr ⟨by decide, rfl⟩
    · exact (auxBipartiteGraph_adj_leftAct_rightState D S 1 1).mpr ⟨by decide, rfl⟩
    · exact (auxBipartiteGraph_adj_leftAct_rightState D S 2 2).mpr ⟨by decide, rfl⟩
    · exact (auxBipartiteGraph_adj_leftAct_rightState D S 3 3).mpr ⟨by decide, rfl⟩
    · exact (auxBipartiteGraph_adj_leftState_rightState D S 3 4).mpr
        ((stateDigraph_prop1WitnessMatrix_adj 3 4).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hS_ctrl : IsStructurallyControllable prop1WitnessMatrix (actuatorMatrix S) := by
    rw [isStructurallyControllable_actuatorMatrix_iff]
    refine ⟨fun v ↦ ?_, ((dilationFeasible_def D 4 S).mp hS_df).2⟩
    fin_cases v
    · exact ⟨0, by decide, .refl⟩
    · exact ⟨1, by decide, .refl⟩
    · exact ⟨2, by decide, .refl⟩
    · exact ⟨3, by decide, .refl⟩
    · exact ⟨3, by decide, .single ((stateDigraph_prop1WitnessMatrix_adj 3 4).mpr
        (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
  have hS_ess : HasEssentialActuator prop1WitnessMatrix S := by
    rw [hasEssentialActuator_def]
    refine ⟨3, (isEssentialActuator_def prop1WitnessMatrix S 3).mpr ⟨by decide, fun hsc ↦ ?_⟩⟩
    obtain ⟨s, hs, hs3⟩ := (isStructurallyControllable_actuatorMatrix_iff.mp hsc).1 3
    rw [prop1Witness_reflTransGen_three s hs3] at hs; simp at hs
  exact ⟨hlt, hS_df, hS_ctrl, hS_ess⟩

end Prop1Witness

end Papers.arxiv_2104_01850
