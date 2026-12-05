module

/- Source paper attribution (adapted work):
   Title: Mean-field models of dynamics on networks via moment closure: an automated procedure.
   Authors/Creators: Bert Wuyts and Jan Sieber (2021-11-15).
   Source: arXiv:2111.07643 (https://arxiv.org/abs/2111.07643), DOI 10.1103/PhysRevE.106.054312.
   Copyright © 2021 Bert Wuyts and Jan Sieber.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   and https://creativecommons.org/licenses/by/4.0/legalcode.
   Warranty disclaimer: distributed without warranties per Section 5 of CC BY 4.0.
   Modification notice: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement notice: this adapted work does not imply endorsement by the authors. -/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.GroupTheory.GroupAction.Basic

import Mathlib.Tactic.Positivity

/-!
# Network Motifs, Induced Subgraph Counts, and Automorphism Multiplicities

Formalization of Section `\ref{sec:motifs}` and Appendix `\ref{sec:Differential-and}`
(`\eqref{eq:motifcount:all}`, `\eqref{eq:motif1}`, `\eqref{eq:norm}`, Remarks `ii`–`iii`) from
Bert Wuyts and Jan Sieber, *"Mean-field models of dynamics on networks via moment closure: an
automated procedure"* (`arXiv:2111.07643`):

1. **Motifs and operators**: `Motif m n` (`SimpleGraph (Fin m)` connectivity `a` paired with state
   labels `x : Fin m → Fin n`), label replacement `Motif.replaceLabel` (`(x^a)_{p ↦ k}`), node
   deletion `Motif.deleteNode` (`(x^a)_{ℓ ↦ ∅}`), and internal `c`-degree `Motif.cDegree`
   (`κ_{p,c}^{x^a}`).
2. **Exact induced counts**: occurrence predicates `graphOccursAt` and `motifOccursAt`, total
   ordered counts `motifCount` (`[x^a]`, `\eqref{eq:motifcount:all}`) and `unlabeledCount` (`[a]`),
   extension multiplicity `graphExtCount`, and normalized frequency `normMotifCount`
   (`[[x^a]] = [x^a] / [a]`, `\eqref{eq:cons:norm}`).
3. **Motif isomorphisms, automorphisms, and multiplicity**: `Motif.Iso` (scoped `≃ₘ`) and
   `Motif.Aut` (`Aut(x^a)`), invariance of total counts under isomorphism (`motifCount_congr`), and
   the automorphism multiplicity theorem `motifCount_eq_card_aut_mul_orbitCard` proving
   `[x^a] = |Aut(x^a)| · (# unlabeled vertex-image occurrences)`.

## Main declarations

* `Papers.arxiv_2111_07643.Motif`, `Motif.replaceLabel`, `Motif.deleteNode`, `Motif.cDegree`
* `Papers.arxiv_2111_07643.graphOccursAt`, `motifOccursAt`, `unlabeledCount`, `motifCount`,
  `normMotifCount`, `graphExtCount`
* `Papers.arxiv_2111_07643.Motif.Iso`, `Motif.Aut`, `motifCount_congr`,
  `motifCount_eq_card_aut_mul_orbitCard`

## Source correspondence

- `article2col.tex` (`arXiv:2111.07643`):
  - Section `\ref{sec:motifs}` (`\eqref{eq:motifcount:all}`), Appendix `\ref{sec:Differential-and}`
    (`\eqref{eq:motif1}`, `\eqref{eq:norm}`, Remarks `ii`–`iii`): `Motif`, `motifOccursAt`,
    `motifCount`, `unlabeledCount`, `normMotifCount`, `Motif.Iso`, `Motif.Aut`,
    `motifCount_congr`, `motifCount_eq_card_aut_mul_orbitCard`.

## Formalization Notes

None in this core motif module; see `MotifCounterexamples.lean` for Section `\ref{sec:alg:iv}` and
Appendix `\ref{sec:Conservation-equations}` errata witnesses.
-/

@[expose] public section

namespace Papers.arxiv_2111_07643

section Motifs

/-- A network motif `x^a` of order `m` with `n` possible node states: an undirected simple graph `a`
on `Fin m` paired with a state-label vector `x : Fin m → Fin n`. -/
@[ext]
structure Motif (m n : ℕ) where
  /-- Connectivity simple graph `a` on motif positions `Fin m`. -/
  a : SimpleGraph (Fin m)
  /-- Discrete state label vector `x : Fin m → Fin n`. -/
  x : Fin m → Fin n

/-- Replacement operator `(x^a)_{p ↦ k}` setting the state label of position `p` to `k`. -/
def Motif.replaceLabel {m n : ℕ} (M : Motif m n) (p : Fin m) (k : Fin n) : Motif m n where
  a := M.a
  x := Function.update M.x p k

/-- Definitional expansion of `Motif.replaceLabel`. -/
theorem Motif.replaceLabel_def {m n : ℕ} (M : Motif m n) (p : Fin m) (k : Fin n) :
    M.replaceLabel p k = ⟨M.a, Function.update M.x p k⟩ := rfl

@[simp, grind =]
theorem Motif.replaceLabel_a {m n : ℕ} (M : Motif m n) (p : Fin m) (k : Fin n) :
    (M.replaceLabel p k).a = M.a := rfl

@[simp, grind =]
theorem Motif.replaceLabel_x {m n : ℕ} (M : Motif m n) (p : Fin m) (k : Fin n) :
    (M.replaceLabel p k).x = Function.update M.x p k := rfl

@[simp]
theorem Motif.replaceLabel_self {m n : ℕ} (M : Motif m n) (p : Fin m) :
    M.replaceLabel p (M.x p) = M := by
  ext <;> simp [replaceLabel]

@[simp]
theorem Motif.replaceLabel_replaceLabel {m n : ℕ} (M : Motif m n) (p : Fin m) (k₁ k₂ : Fin n) :
    (M.replaceLabel p k₁).replaceLabel p k₂ = M.replaceLabel p k₂ := by
  ext <;> simp [replaceLabel, Function.update_idem]

/-- Deletion operator `(x^a)_{ℓ ↦ ∅}` on `(m + 1)`-motifs removing position `ℓ` via
`ℓ.succAbove`. -/
def Motif.deleteNode {m n : ℕ} (M : Motif (m + 1) n) (ℓ : Fin (m + 1)) : Motif m n where
  a := M.a.comap ℓ.succAbove
  x := M.x ∘ ℓ.succAbove

/-- Definitional expansion of `Motif.deleteNode`. -/
theorem Motif.deleteNode_def {m n : ℕ} (M : Motif (m + 1) n) (ℓ : Fin (m + 1)) :
    M.deleteNode ℓ = ⟨M.a.comap ℓ.succAbove, M.x ∘ ℓ.succAbove⟩ := rfl

@[simp, grind =]
theorem Motif.deleteNode_a {m n : ℕ} (M : Motif (m + 1) n) (ℓ : Fin (m + 1)) :
    (M.deleteNode ℓ).a = M.a.comap ℓ.succAbove := rfl

@[simp, grind =]
theorem Motif.deleteNode_x {m n : ℕ} (M : Motif (m + 1) n) (ℓ : Fin (m + 1)) :
    (M.deleteNode ℓ).x = M.x ∘ ℓ.succAbove := rfl

/-- The `c`-degree `κ_{p,c}^{x^a}` of position `p` in motif `M`: number of `M.a`-neighbors of `p`
bearing state `c`. -/
noncomputable def Motif.cDegree {m n : ℕ} (M : Motif m n) (p : Fin m) (c : Fin n) : ℕ :=
  let _ := Classical.decRel M.a.Adj
  ∑ q : Fin m, if M.a.Adj p q ∧ M.x q = c then 1 else 0

/-- Definitional characterization of `Motif.cDegree`. -/
theorem Motif.cDegree_def {m n : ℕ} (M : Motif m n) [DecidableRel M.a.Adj]
    (p : Fin m) (c : Fin n) :
    M.cDegree p c = ∑ q : Fin m, if M.a.Adj p q ∧ M.x q = c then 1 else 0 := by
  unfold Motif.cDegree
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact congrArg (fun d ↦ @ite ℕ _ d 1 0) (Subsingleton.elim _ _)

/-- Updating the label at `p` leaves `cDegree` at `p` unchanged because `M.a` has no self-loops. -/
@[simp]
theorem Motif.cDegree_replaceLabel_self {m n : ℕ} (M : Motif m n)
    (p : Fin m) (k c : Fin n) :
    (M.replaceLabel p k).cDegree p c = M.cDegree p c := by
  classical
  simp only [cDegree_def, replaceLabel_a, replaceLabel_x]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hqp : q = p
  · subst hqp; simp
  · simp [Function.update_of_ne hqp]

/-- Summing `M.cDegree p c` over all species `c` yields the degree of position `p` in `M.a`. -/
theorem Motif.sum_cDegree {m n : ℕ} (M : Motif m n) [DecidableRel M.a.Adj] (p : Fin m) :
    ∑ c : Fin n, M.cDegree p c = M.a.degree p := by
  simp only [cDegree_def]
  rw [Finset.sum_comm]
  trans ∑ q : Fin m, if M.a.Adj p q then 1 else 0
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hadj : M.a.Adj p q
    · simp only [hadj, true_and, ite_true]
      rw [Finset.sum_eq_single (M.x q)]
      · simp
      · intro c _ hc; simp [hc.symm]
      · simp
    · simp [hadj]
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext q
    simp [SimpleGraph.mem_neighborFinset]

end Motifs

section MotifCounts

variable {V : Type*} {m n : ℕ}

/-- Predicate that an injective tuple `ι : Fin m ↪ V` yields an exact induced occurrence of
connectivity `a` inside `G` (`G.comap ι = a`). -/
def graphOccursAt (G : SimpleGraph V) (a : SimpleGraph (Fin m)) (ι : Fin m ↪ V) : Prop :=
  G.comap ι = a

/-- Definitional expansion of `graphOccursAt`. -/
theorem graphOccursAt_def (G : SimpleGraph V) (a : SimpleGraph (Fin m)) (ι : Fin m ↪ V) :
    graphOccursAt G a ι = (G.comap ι = a) := rfl

@[simp, grind =]
theorem graphOccursAt_iff (G : SimpleGraph V) (a : SimpleGraph (Fin m)) (ι : Fin m ↪ V) :
    graphOccursAt G a ι ↔ ∀ p q : Fin m, G.Adj (ι p) (ι q) ↔ a.Adj p q := by
  rw [graphOccursAt_def, SimpleGraph.ext_iff]
  constructor
  · intro h p q
    have hp := congrFun (congrFun h p) q
    simpa [SimpleGraph.comap_adj] using hp
  · intro h
    funext p q
    exact propext (h p q)

/-- Exact induced occurrence predicate for labeled motif `M = x^a` at embedding `ι : Fin m ↪ V`
in `(G, X)`: `G.comap ι = M.a` and `X ∘ ι = M.x`. -/
def motifOccursAt (G : SimpleGraph V) (X : V → Fin n) (M : Motif m n) (ι : Fin m ↪ V) : Prop :=
  graphOccursAt G M.a ι ∧ X ∘ ι = M.x

/-- Definitional expansion of `motifOccursAt`. -/
theorem motifOccursAt_def (G : SimpleGraph V) (X : V → Fin n) (M : Motif m n) (ι : Fin m ↪ V) :
    motifOccursAt G X M ι = (graphOccursAt G M.a ι ∧ X ∘ ι = M.x) := rfl

@[simp, grind =]
theorem motifOccursAt_iff (G : SimpleGraph V) (X : V → Fin n) (M : Motif m n) (ι : Fin m ↪ V) :
    motifOccursAt G X M ι ↔ (∀ p q, G.Adj (ι p) (ι q) ↔ M.a.Adj p q) ∧ ∀ p, X (ι p) = M.x p := by
  rw [motifOccursAt_def, graphOccursAt_iff, funext_iff]
  rfl

variable [Fintype V]

/-- Total ordered induced occurrence count `[a]` of unlabeled motif `a` in `G`. -/
noncomputable def unlabeledCount (G : SimpleGraph V) (a : SimpleGraph (Fin m)) : ℕ :=
  let _ := Classical.decPred (graphOccursAt G a)
  (Finset.univ.filter (graphOccursAt G a)).card

/-- Definitional characterization of `unlabeledCount`. -/
theorem unlabeledCount_def (G : SimpleGraph V) (a : SimpleGraph (Fin m))
    [DecidablePred (graphOccursAt G a)] :
    unlabeledCount G a = (Finset.univ.filter (graphOccursAt G a)).card := by
  unfold unlabeledCount
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- Indicator-sum representation of `unlabeledCount`. -/
theorem unlabeledCount_eq_sum (G : SimpleGraph V) (a : SimpleGraph (Fin m))
    [DecidablePred (graphOccursAt G a)] :
    unlabeledCount G a = ∑ ι : Fin m ↪ V, if graphOccursAt G a ι then 1 else 0 := by
  rw [unlabeledCount_def, Finset.card_filter]

/-- Total ordered induced occurrence count `[x^a]` of motif `M = x^a` in `(G, X)`
(`\eqref{eq:motifcount:all}`). -/
noncomputable def motifCount (G : SimpleGraph V) (X : V → Fin n) (M : Motif m n) : ℕ :=
  let _ := Classical.decPred (motifOccursAt G X M)
  (Finset.univ.filter (motifOccursAt G X M)).card

/-- Definitional characterization of `motifCount`. -/
theorem motifCount_def (G : SimpleGraph V) (X : V → Fin n) (M : Motif m n)
    [DecidablePred (motifOccursAt G X M)] :
    motifCount G X M = (Finset.univ.filter (motifOccursAt G X M)).card := by
  unfold motifCount
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- Indicator-sum representation of `motifCount`. -/
theorem motifCount_eq_sum (G : SimpleGraph V) (X : V → Fin n) (M : Motif m n)
    [DecidablePred (motifOccursAt G X M)] :
    motifCount G X M = ∑ ι : Fin m ↪ V, if motifOccursAt G X M ι then 1 else 0 := by
  rw [motifCount_def, Finset.card_filter]

/-- Extension multiplicity of an induced `m`-embedding `ι' : Fin m ↪ V` to induced `(m + 1)`-motifs
with adjacency `a : SimpleGraph (Fin (m + 1))` deleting position `ℓ`. -/
noncomputable def graphExtCount (G : SimpleGraph V) (a : SimpleGraph (Fin (m + 1)))
    (ℓ : Fin (m + 1)) (ι' : Fin m ↪ V) : ℕ :=
  let _ := Classical.decPred fun ι : Fin (m + 1) ↪ V ↦
    graphOccursAt G a ι ∧ ι' = ℓ.succAboveEmb.trans ι
  (Finset.univ.filter fun ι : Fin (m + 1) ↪ V ↦
    graphOccursAt G a ι ∧ ι' = ℓ.succAboveEmb.trans ι).card

/-- Definitional characterization of `graphExtCount`. -/
theorem graphExtCount_def (G : SimpleGraph V) (a : SimpleGraph (Fin (m + 1)))
    (ℓ : Fin (m + 1)) (ι' : Fin m ↪ V)
    [DecidablePred fun ι : Fin (m + 1) ↪ V ↦
      graphOccursAt G a ι ∧ ι' = ℓ.succAboveEmb.trans ι] :
    graphExtCount G a ℓ ι' =
      (Finset.univ.filter fun ι : Fin (m + 1) ↪ V ↦
        graphOccursAt G a ι ∧ ι' = ℓ.succAboveEmb.trans ι).card := by
  unfold graphExtCount
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- Normalized motif count `[[x^a]] = [x^a] / [a]` (`\eqref{eq:cons:norm}`), returning `0` when
`[a] = 0`; callers guard divisions via `0 < unlabeledCount G M.a`. -/
noncomputable def normMotifCount (G : SimpleGraph V) (X : V → Fin n) (M : Motif m n) : ℝ :=
  (motifCount G X M : ℝ) / (unlabeledCount G M.a : ℝ)

/-- Definitional expansion of `normMotifCount`. -/
theorem normMotifCount_def (G : SimpleGraph V) (X : V → Fin n) (M : Motif m n) :
    normMotifCount G X M = (motifCount G X M : ℝ) / (unlabeledCount G M.a : ℝ) := rfl

/-- Total count `[x^a]` never exceeds `[a]`. -/
theorem motifCount_le_unlabeledCount (G : SimpleGraph V) (X : V → Fin n) (M : Motif m n) :
    motifCount G X M ≤ unlabeledCount G M.a := by
  classical
  rw [motifCount_def, unlabeledCount_def]
  exact Finset.card_le_card fun ι hι ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι ⊢
    exact hι.1

/-- Normalized motif counts are nonnegative. -/
theorem normMotifCount_nonneg (G : SimpleGraph V) (X : V → Fin n) (M : Motif m n) :
    0 ≤ normMotifCount G X M := by
  rw [normMotifCount_def]; positivity

/-- Normalized motif counts are at most `1`. -/
theorem normMotifCount_le_one (G : SimpleGraph V) (X : V → Fin n) (M : Motif m n) :
    normMotifCount G X M ≤ 1 := by
  rw [normMotifCount_def]
  by_cases ha : unlabeledCount G M.a = 0
  · simp [ha]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha))]
    exact Nat.cast_le.mpr (motifCount_le_unlabeledCount G X M)

end MotifCounts

section IsomorphismAndAutomorphisms

/-- A motif isomorphism `M ≃ₘ N` is a graph isomorphism `M.a ≃g N.a` preserving vertex state
labels (`N.x ∘ e = M.x`). -/
@[ext]
structure Motif.Iso {m n : ℕ} (M N : Motif m n) where
  /-- Underlying graph isomorphism between connectivity graphs `M.a` and `N.a`. -/
  graphIso : M.a ≃g N.a
  /-- Compatibility of vertex state labels under `graphIso`. -/
  map_x : ∀ p : Fin m, N.x (graphIso p) = M.x p

/-- Motif isomorphism notation `M ≃ₘ N`, scoped to `Papers.arxiv_2111_07643`. -/
scoped infixl:50 " ≃ₘ " => Motif.Iso

/-- Identity motif isomorphism. -/
def Motif.Iso.refl {m n : ℕ} (M : Motif m n) : M ≃ₘ M where
  graphIso := SimpleGraph.Iso.refl
  map_x _ := rfl

/-- Inverse motif isomorphism. -/
def Motif.Iso.symm {m n : ℕ} {M N : Motif m n} (e : M ≃ₘ N) : N ≃ₘ M where
  graphIso := e.graphIso.symm
  map_x p := by simpa using (e.map_x (e.graphIso.symm p)).symm

/-- Composition of motif isomorphisms. -/
def Motif.Iso.trans {m n : ℕ} {M N P : Motif m n} (e₁ : M ≃ₘ N) (e₂ : N ≃ₘ P) : M ≃ₘ P where
  graphIso := e₁.graphIso.trans e₂.graphIso
  map_x p := by simp [e₂.map_x, e₁.map_x]

/-- Automorphism group `Aut(x^a)` of a motif `M`, realized as permutations `Equiv.Perm (Fin m)`
preserving both `M.a` and `M.x` (Appendix `\ref{sec:Differential-and}`, Remark `iii`). -/
def Motif.Aut {m n : ℕ} (M : Motif m n) : Subgroup (Equiv.Perm (Fin m)) where
  carrier := {π : Equiv.Perm (Fin m) | (∀ p q, M.a.Adj (π p) (π q) ↔ M.a.Adj p q) ∧
    ∀ p, M.x (π p) = M.x p}
  mul_mem' {π₁ π₂} h₁ h₂ :=
    ⟨fun p q ↦ (h₁.1 (π₂ p) (π₂ q)).trans (h₂.1 p q), fun p ↦ (h₁.2 (π₂ p)).trans (h₂.2 p)⟩
  one_mem' := ⟨fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩
  inv_mem' {π} h :=
    ⟨fun p q ↦ by simpa using (h.1 (π⁻¹ p) (π⁻¹ q)).symm, fun p ↦ by simpa using (h.2 (π⁻¹ p)).symm⟩

@[simp]
theorem Motif.mem_Aut_iff {m n : ℕ} {M : Motif m n} {π : Equiv.Perm (Fin m)} :
    π ∈ M.Aut ↔ (∀ p q, M.a.Adj (π p) (π q) ↔ M.a.Adj p q) ∧ ∀ p, M.x (π p) = M.x p :=
  Iff.rfl

/-- Equivalence between `Motif.Aut M` and self-isomorphisms `M ≃ₘ M`. -/
def Motif.Aut.equivIso {m n : ℕ} (M : Motif m n) : M.Aut ≃ (M ≃ₘ M) where
  toFun π :=
    ⟨{ toEquiv := π.1, map_rel_iff' := π.2.1 _ _ }, fun p ↦ π.2.2 p⟩
  invFun e :=
    ⟨e.graphIso.toEquiv, fun _ _ ↦ e.graphIso.map_rel_iff, e.map_x⟩
  left_inv _ := Subtype.ext (Equiv.ext fun _ ↦ rfl)
  right_inv _ := Motif.Iso.ext (RelIso.ext fun _ ↦ rfl)

/-- Isomorphic motifs have identical total counts `[x^a] = [y^b]`
(Appendix `\ref{sec:Differential-and}`, Remark `ii`). -/
theorem motifCount_congr {V : Type*} [Fintype V] {m n : ℕ} (G : SimpleGraph V) (X : V → Fin n)
    {M N : Motif m n} (e : M ≃ₘ N) :
    motifCount G X M = motifCount G X N := by
  classical
  rw [motifCount_def, motifCount_def]
  refine Finset.card_bij (fun ι _ ↦ e.graphIso.toEquiv.symm.toEmbedding.trans ι) ?_ ?_ ?_
  · intro ι hι
    rw [Finset.mem_filter, motifOccursAt_iff] at hι
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (motifOccursAt_iff _ _ _ _).mpr ?_⟩
    refine ⟨fun p q ↦ ?_, fun p ↦ ?_⟩
    · simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
      rw [hι.2.1]
      exact e.graphIso.symm.map_rel_iff
    · simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
      rw [hι.2.2]
      exact e.symm.map_x p
  · intro ι₁ _ ι₂ _ heq
    ext p
    have h := DFunLike.congr_fun heq (e.graphIso p)
    simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply] at h
    change ι₁ (e.graphIso.symm (e.graphIso p)) = ι₂ (e.graphIso.symm (e.graphIso p)) at h
    rwa [e.graphIso.symm_apply_apply] at h
  · intro ι' hι'
    rw [Finset.mem_filter, motifOccursAt_iff] at hι'
    refine ⟨e.graphIso.toEquiv.toEmbedding.trans ι', ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (motifOccursAt_iff _ _ _ _).mpr ?_⟩
      refine ⟨fun p q ↦ ?_, fun p ↦ ?_⟩
      · simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          RelIso.coe_fn_toEquiv]
        rw [hι'.2.1, e.graphIso.map_rel_iff]
      · simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          RelIso.coe_fn_toEquiv]
        rw [hι'.2.2, e.map_x]
    · ext p; simp

/-- **Automorphism multiplicity theorem** (Appendix `\ref{sec:Differential-and}`, Remark `iii`):
for any motif `M = x^a`, the total ordered count `[x^a]` equals `|Aut(x^a)|` times the number of
unlabeled occurrence vertex-image sets of embeddings `ι : Fin m ↪ V` satisfying
`motifOccursAt G X M ι`. -/
theorem motifCount_eq_card_aut_mul_orbitCard {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ}
    (G : SimpleGraph V) (X : V → Fin n) (M : Motif m n) :
    let _ := Classical.decPred (motifOccursAt G X M)
    let _ : Fintype M.Aut := Fintype.ofFinite M.Aut
    motifCount G X M =
      Fintype.card M.Aut *
        ((Finset.univ.filter (motifOccursAt G X M)).image
          (fun ι : Fin m ↪ V ↦ Finset.univ.map ι)).card := by
  classical
  let _ : Fintype M.Aut := Fintype.ofFinite M.Aut
  let occ : Finset (Fin m ↪ V) := Finset.univ.filter (motifOccursAt G X M)
  let imgs : Finset (Finset V) := occ.image (fun ι ↦ Finset.univ.map ι)
  have hfib : ∀ S ∈ imgs,
      (occ.filter (fun ι ↦ Finset.univ.map ι = S)).card = Fintype.card M.Aut := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨ι₀, hι₀, rfl⟩
    have hι₀_occ : motifOccursAt G X M ι₀ := (Finset.mem_filter.mp hι₀).2
    let fib := occ.filter (fun ι ↦ Finset.univ.map ι = Finset.univ.map ι₀)
    have hbij : fib.card = Fintype.card M.Aut := by
      rw [← Fintype.card_coe fib]
      symm
      refine Fintype.card_of_bijective
        (f := fun π : M.Aut ↦ ⟨(π.1 : Equiv.Perm (Fin m)).toEmbedding.trans ι₀, ?_⟩) ?_
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [motifOccursAt_iff] at hι₀_occ ⊢
          refine ⟨fun p q ↦ ?_, fun p ↦ ?_⟩
          · simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
            rw [hι₀_occ.1, π.2.1 p q]
          · simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
            rw [hι₀_occ.2, π.2.2]
        · ext v
          simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.trans_apply,
            Equiv.toEmbedding_apply, true_and]
          exact ⟨fun ⟨p, hp⟩ ↦ ⟨π.1 p, hp⟩, fun ⟨q, hq⟩ ↦ ⟨π.1⁻¹ q, by simpa using hq⟩⟩
      · refine ⟨fun π₁ π₂ heq ↦ Subtype.ext (Equiv.ext fun p ↦ ?_), fun ⟨ι, hι⟩ ↦ ?_⟩
        · have h := DFunLike.congr_fun (congrArg Subtype.val heq) p
          exact ι₀.injective h
        · have hι_mem : ι ∈ occ ∧ Finset.univ.map ι = Finset.univ.map ι₀ :=
            Finset.mem_filter.mp hι
          have hι_occ : motifOccursAt G X M ι := (Finset.mem_filter.mp hι_mem.1).2
          have hmap : ∀ p : Fin m, ∃ q : Fin m, ι₀ q = ι p := by
            intro p
            have hp : ι p ∈ Finset.univ.map ι₀ :=
              hι_mem.2 ▸ Finset.mem_map_of_mem ι (Finset.mem_univ p)
            rcases Finset.mem_map.mp hp with ⟨q, -, hq⟩
            exact ⟨q, hq⟩
          choose f hf using hmap
          have hf_inj : Function.Injective f := fun p₁ p₂ heq ↦
            ι.injective ((hf p₁).symm.trans ((congrArg ι₀ heq).trans (hf p₂)))
          let π : Equiv.Perm (Fin m) :=
            Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
          have hπ_mem : π ∈ M.Aut := by
            rw [Motif.mem_Aut_iff]
            have h0 := (motifOccursAt_iff G X M ι₀).mp hι₀_occ
            have h1 := (motifOccursAt_iff G X M ι).mp hι_occ
            refine ⟨fun p q ↦ ?_, fun p ↦ ?_⟩
            · change M.a.Adj (f p) (f q) ↔ M.a.Adj p q
              rw [← h0.1, hf p, hf q, h1.1]
            · change M.x (f p) = M.x p
              rw [← h0.2, hf p, h1.2]
          refine ⟨⟨π, hπ_mem⟩, Subtype.ext ?_⟩
          ext p
          exact hf p
    exact hbij
  change motifCount G X M = @Fintype.card M.Aut (Fintype.ofFinite M.Aut) * imgs.card
  let _ : Fintype M.Aut := Fintype.ofFinite M.Aut
  rw [motifCount_def]
  change occ.card = Fintype.card M.Aut * imgs.card
  rw [Finset.card_eq_sum_card_fiberwise (f := fun ι ↦ Finset.univ.map ι) (t := imgs)
    (fun ι hι ↦ Finset.mem_image_of_mem _ hι), Finset.sum_congr rfl hfib,
    Finset.sum_const, smul_eq_mul, mul_comm]

end IsomorphismAndAutomorphisms

end Papers.arxiv_2111_07643
