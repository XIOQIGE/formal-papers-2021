module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Lu, Qi Wu, "Inertia indices of a
   complex unit gain graph in terms of matching number", arXiv:2108.01443 (v1),
   https://arxiv.org/abs/2108.01443. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.SimpleGraph.Reconstruction.CycleRigidity
public import PaperLib.Combinatorics.SimpleGraph.TreeMatchingRank
public import PaperLib.Combinatorics.SimpleGraph.UnitGain
public import PaperLib.KnotTheory.TristramLevine.Nullity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Tactic.Ring

/-!
# Core Definitions for Inertia Indices of Complex Unit Gain Graphs

This module sets up the paper-specific definitions and basic algebraic/combinatorial APIs for
Lu and Wu (*Inertia indices of a complex unit gain graph in terms of matching number*,
`arXiv:2108.01443v1`) on top of canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Induced, sum, and edge-joined unit-gain constructions**: `unitGainInduce`, `unitGainSum`,
   `joinByEdge`, and `joinByEdgeGain`.
2. **Hermitian inertia indices of `G^φ`**: `posInertiaIndex`, `negInertiaIndex`, decidability
   independence, negation duality (`-φ`), switching invariance, isomorphism invariance, and
   direct-sum additivity.
3. **Cycle gain and cycle classification (Types A–E)**: `CycleType`, `walkCycleType`,
   `cycleType`, dihedral invariance (rotation/reversal), switching invariance, negation duality,
   and isomorphism transport.
4. **Structural graph invariants and optimality predicates**: `IsQuasiPendant`, `IsPendantCycle`,
   `cycleVertSet` ($O(G)$), `cycleIncidentEdgeSet` ($F(G)$), `PairwiseDisjointCycles`,
   `CycleQuotientVert`, `cycleQuotient` ($T_G$), `IsClassG` ($\mathfrak{G}$), and
   `IsPLowerOptimal` / `IsPUpperOptimal` / `IsNLowerOptimal` / `IsNUpperOptimal`.

## Main declarations

* `Papers.arxiv_2108_01443.unitGainInduce`, `Papers.arxiv_2108_01443.unitGainSum`,
  `Papers.arxiv_2108_01443.joinByEdge`, `Papers.arxiv_2108_01443.joinByEdgeGain`.
* `Papers.arxiv_2108_01443.posInertiaIndex`, `Papers.arxiv_2108_01443.negInertiaIndex`.
* `Papers.arxiv_2108_01443.CycleType`, `Papers.arxiv_2108_01443.walkCycleType`,
  `Papers.arxiv_2108_01443.cycleType`.
* `Papers.arxiv_2108_01443.IsQuasiPendant`, `Papers.arxiv_2108_01443.IsPendantCycle`,
  `Papers.arxiv_2108_01443.cycleVertSet`, `Papers.arxiv_2108_01443.cycleIncidentEdgeSet`,
  `Papers.arxiv_2108_01443.PairwiseDisjointCycles`,
  `Papers.arxiv_2108_01443.CycleQuotientVert`, `Papers.arxiv_2108_01443.cycleQuotient`,
  `Papers.arxiv_2108_01443.IsClassG`, `Papers.arxiv_2108_01443.IsPLowerOptimal`,
  `Papers.arxiv_2108_01443.IsPUpperOptimal`, `Papers.arxiv_2108_01443.IsNLowerOptimal`,
  `Papers.arxiv_2108_01443.IsNUpperOptimal`.

## Source correspondence

Corresponds to Section 1 (`main.tex:54-67`), Definition 2.7 (`\label{de:2.7}`,
`main.tex:134-149`), and the optimality definitions in Section 3 (`main.tex:231`) of
`main.tex`.

## Formalization notes

None in definitions; see `README.md` (`## Formalization Notes`) for the statement discrepancy in
`\label{le:2.6}`(c) and its rescue via the theta-branch lemma.
-/

public section

open SimpleGraph
open scoped ComplexConjugate Matrix

namespace Papers.arxiv_2108_01443

/-! ### 1. Induced, Disjoint-Union, and Edge-Joined Unit-Gain Constructions -/

section UnitGainConstructions

variable {V V₁ V₂ : Type*} {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- Restrict a complex unit gain graph `(G, φ)` to the induced subgraph `G.induce s`. -/
noncomputable def unitGainInduce (φ : G.UnitGain) (s : Set V) : (G.induce s).UnitGain :=
  φ.pullback (Embedding.induce s).toHom

/-- Definitional unfolding of `unitGainInduce`. -/
theorem unitGainInduce_def (φ : G.UnitGain) (s : Set V) :
    unitGainInduce φ s = φ.pullback (Embedding.induce s).toHom := by rfl

/-- Pointwise gain of `unitGainInduce φ s` on an induced edge. -/
@[simp, grind =]
theorem unitGainInduce_apply (φ : G.UnitGain) (s : Set V) {u v : s} (h : (G.induce s).Adj u v) :
    (unitGainInduce φ s).toFun u v h = φ.toFun u.1 v.1 h := by rfl

/-- Negation commutes with restriction to an induced subgraph. -/
@[simp, grind =]
theorem unitGainInduce_neg (φ : G.UnitGain) (s : Set V) :
    unitGainInduce (-φ) s = -(unitGainInduce φ s) := by
  rw [unitGainInduce_def, unitGainInduce_def, UnitGain.pullback_neg]

/-- Restriction commutes with vertex-potential switching. -/
theorem unitGainInduce_switch (φ : G.UnitGain) (ζ : V → Circle) (s : Set V) :
    unitGainInduce (φ.switch ζ) s = (unitGainInduce φ s).switch (fun u : s ↦ ζ u.1) := by
  refine UnitGain.ext_apply_iff.mpr fun u v h ↦ ?_
  have h' : G.Adj u.1 v.1 := h
  calc
    (unitGainInduce (φ.switch ζ) s).toFun u v h
      = (φ.switch ζ).toFun u.1 v.1 h' := rfl
    _ = (ζ u.1)⁻¹ * φ.toFun u.1 v.1 h' * ζ v.1 := UnitGain.switch_apply φ ζ h'
    _ = (ζ u.1)⁻¹ * (unitGainInduce φ s).toFun u v h * ζ v.1 := rfl
    _ = ((unitGainInduce φ s).switch (fun w : s ↦ ζ w.1)).toFun u v h :=
      (UnitGain.switch_apply (unitGainInduce φ s) (fun w : s ↦ ζ w.1) h).symm

/-- Adjacency matrix of an induced unit-gain subgraph equals the corresponding principal submatrix.
-/
theorem adjMatrix_unitGainInduce [DecidableRel G.Adj] (φ : G.UnitGain) (s : Set V)
    [DecidableRel (G.induce s).Adj] :
    (unitGainInduce φ s).adjMatrix = φ.adjMatrix.submatrix Subtype.val Subtype.val := by
  ext u v
  by_cases h : G.Adj u.1 v.1
  · simp [UnitGain.adjMatrix_apply, h]
  · simp [UnitGain.adjMatrix_apply, h]

/-- Disjoint union of two complex unit gain graphs `(G₁, φ₁)` and `(G₂, φ₂)` on `G₁ ⊕g G₂`. -/
noncomputable def unitGainSum (φ₁ : G₁.UnitGain) (φ₂ : G₂.UnitGain) : (G₁ ⊕g G₂).UnitGain where
  toFun
    | .inl u, .inl v, h => φ₁.toFun u v h
    | .inr u, .inr v, h => φ₂.toFun u v h
  symm'
    | .inl _, .inl _, h => φ₁.apply_symm h
    | .inr _, .inr _, h => φ₂.apply_symm h

/-- Definitional unfolding of `unitGainSum`. -/
theorem unitGainSum_def (φ₁ : G₁.UnitGain) (φ₂ : G₂.UnitGain) :
    unitGainSum φ₁ φ₂ =
      { toFun := fun
          | .inl u, .inl v, h => φ₁.toFun u v h
          | .inr u, .inr v, h => φ₂.toFun u v h
        symm' := fun
          | .inl _, .inl _, h => φ₁.apply_symm h
          | .inr _, .inr _, h => φ₂.apply_symm h } := by rfl

/-- Evaluation of `unitGainSum` on left-component edges. -/
@[simp, grind =]
theorem unitGainSum_apply_inl (φ₁ : G₁.UnitGain) (φ₂ : G₂.UnitGain) {u v : V₁}
    (h : (G₁ ⊕g G₂).Adj (.inl u) (.inl v)) :
    (unitGainSum φ₁ φ₂).toFun (.inl u) (.inl v) h = φ₁.toFun u v h := by rfl

/-- Evaluation of `unitGainSum` on right-component edges. -/
@[simp, grind =]
theorem unitGainSum_apply_inr (φ₁ : G₁.UnitGain) (φ₂ : G₂.UnitGain) {u v : V₂}
    (h : (G₁ ⊕g G₂).Adj (.inr u) (.inr v)) :
    (unitGainSum φ₁ φ₂).toFun (.inr u) (.inr v) h = φ₂.toFun u v h := by rfl

/-- Negation distributes across `unitGainSum`. -/
@[simp, grind =]
theorem unitGainSum_neg (φ₁ : G₁.UnitGain) (φ₂ : G₂.UnitGain) :
    -(unitGainSum φ₁ φ₂) = unitGainSum (-φ₁) (-φ₂) := by
  refine UnitGain.ext_apply_iff.mpr fun a b h ↦ ?_
  cases a <;> cases b
  · have h' : G₁.Adj _ _ := h
    rw [UnitGain.neg_apply, unitGainSum_apply_inl, unitGainSum_apply_inl]
    exact (UnitGain.neg_apply φ₁ h').symm
  · cases h
  · cases h
  · have h' : G₂.Adj _ _ := h
    rw [UnitGain.neg_apply, unitGainSum_apply_inr, unitGainSum_apply_inr]
    exact (UnitGain.neg_apply φ₂ h').symm

/-- Adjacency matrix of `unitGainSum φ₁ φ₂` is the block diagonal matrix of `φ₁` and `φ₂`. -/
theorem adjMatrix_unitGainSum [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (G₁ ⊕g G₂).Adj] (φ₁ : G₁.UnitGain) (φ₂ : G₂.UnitGain) :
    (unitGainSum φ₁ φ₂).adjMatrix = Matrix.fromBlocks φ₁.adjMatrix 0 0 φ₂.adjMatrix := by
  ext (u | u) (v | v) <;> simp [UnitGain.adjMatrix_apply]

/-- Simple graph obtained by joining vertex `u` of `G₁` to vertex `v` of `G₂` by a single bridge
edge on the disjoint sum `V₁ ⊕ V₂`. -/
def joinByEdge (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : V₁) (v : V₂) :
    SimpleGraph (V₁ ⊕ V₂) where
  Adj a b :=
    (G₁ ⊕g G₂).Adj a b ∨ (a = .inl u ∧ b = .inr v) ∨ (a = .inr v ∧ b = .inl u)
  symm := ⟨fun a b h ↦ by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun a h ↦ by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (G₁ ⊕g G₂).loopless.irrefl a h
    · cases h1.symm.trans h2
    · cases h1.symm.trans h2⟩

/-- Definitional unfolding of `joinByEdge`. -/
theorem joinByEdge_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : V₁) (v : V₂) :
    (joinByEdge G₁ G₂ u v).Adj = fun a b ↦
      (G₁ ⊕g G₂).Adj a b ∨ (a = .inl u ∧ b = .inr v) ∨ (a = .inr v ∧ b = .inl u) := by rfl

/-- Left-left adjacency in `joinByEdge`. -/
@[simp, grind =]
theorem joinByEdge_adj_inl_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : V₁) (v : V₂)
    (a b : V₁) : (joinByEdge G₁ G₂ u v).Adj (.inl a) (.inl b) ↔ G₁.Adj a b := by
  simp [joinByEdge_def]

/-- Right-right adjacency in `joinByEdge`. -/
@[simp, grind =]
theorem joinByEdge_adj_inr_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : V₁) (v : V₂)
    (a b : V₂) : (joinByEdge G₁ G₂ u v).Adj (.inr a) (.inr b) ↔ G₂.Adj a b := by
  simp [joinByEdge_def]

/-- Left-right adjacency in `joinByEdge`. -/
@[simp, grind =]
theorem joinByEdge_adj_inl_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : V₁) (v : V₂)
    (a : V₁) (b : V₂) :
    (joinByEdge G₁ G₂ u v).Adj (.inl a) (.inr b) ↔ a = u ∧ b = v := by
  simp [joinByEdge_def]

/-- Right-left adjacency in `joinByEdge`. -/
@[simp, grind =]
theorem joinByEdge_adj_inr_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : V₁) (v : V₂)
    (a : V₂) (b : V₁) :
    (joinByEdge G₁ G₂ u v).Adj (.inr a) (.inl b) ↔ a = v ∧ b = u := by
  simp [joinByEdge_def]

/-- Decidable adjacency relation on `joinByEdge`. -/
instance instDecidableRelJoinByEdge [DecidableEq V₁] [DecidableEq V₂]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (u : V₁) (v : V₂) :
    DecidableRel (joinByEdge G₁ G₂ u v).Adj
  | .inl a, .inl b => decidable_of_iff (G₁.Adj a b) (joinByEdge_adj_inl_inl G₁ G₂ u v a b).symm
  | .inr a, .inr b => decidable_of_iff (G₂.Adj a b) (joinByEdge_adj_inr_inr G₁ G₂ u v a b).symm
  | .inl a, .inr b => decidable_of_iff (a = u ∧ b = v) (joinByEdge_adj_inl_inr G₁ G₂ u v a b).symm
  | .inr a, .inl b => decidable_of_iff (a = v ∧ b = u) (joinByEdge_adj_inr_inl G₁ G₂ u v a b).symm

/-- Complex unit gain on `joinByEdge G₁ G₂ u v` extending `φ₁` and `φ₂` with gain `z` oriented
from `.inl u` to `.inr v`. -/
noncomputable def joinByEdgeGain (φ₁ : G₁.UnitGain) (φ₂ : G₂.UnitGain) (u : V₁) (v : V₂)
    (z : Circle) : (joinByEdge G₁ G₂ u v).UnitGain where
  toFun
    | .inl a, .inl b, h => φ₁.toFun a b ((joinByEdge_adj_inl_inl G₁ G₂ u v a b).mp h)
    | .inr a, .inr b, h => φ₂.toFun a b ((joinByEdge_adj_inr_inr G₁ G₂ u v a b).mp h)
    | .inl _, .inr _, _ => z
    | .inr _, .inl _, _ => z⁻¹
  symm'
    | .inl _, .inl _, h => φ₁.apply_symm ((joinByEdge_adj_inl_inl G₁ G₂ u v _ _).mp h)
    | .inr _, .inr _, h => φ₂.apply_symm ((joinByEdge_adj_inr_inr G₁ G₂ u v _ _).mp h)
    | .inl _, .inr _, _ => rfl
    | .inr _, .inl _, _ => (inv_inv z).symm

/-- Evaluation of `joinByEdgeGain` on `G₁` edges. -/
@[simp, grind =]
theorem joinByEdgeGain_apply_inl_inl (φ₁ : G₁.UnitGain) (φ₂ : G₂.UnitGain) (u : V₁) (v : V₂)
    (z : Circle) {a b : V₁} (h : (joinByEdge G₁ G₂ u v).Adj (.inl a) (.inl b)) :
    (joinByEdgeGain φ₁ φ₂ u v z).toFun (.inl a) (.inl b) h =
      φ₁.toFun a b ((joinByEdge_adj_inl_inl G₁ G₂ u v a b).mp h) := by rfl

/-- Evaluation of `joinByEdgeGain` on `G₂` edges. -/
@[simp, grind =]
theorem joinByEdgeGain_apply_inr_inr (φ₁ : G₁.UnitGain) (φ₂ : G₂.UnitGain) (u : V₁) (v : V₂)
    (z : Circle) {a b : V₂} (h : (joinByEdge G₁ G₂ u v).Adj (.inr a) (.inr b)) :
    (joinByEdgeGain φ₁ φ₂ u v z).toFun (.inr a) (.inr b) h =
      φ₂.toFun a b ((joinByEdge_adj_inr_inr G₁ G₂ u v a b).mp h) := by rfl

/-- Evaluation of `joinByEdgeGain` on the bridge edge from `.inl a` to `.inr b`. -/
@[simp, grind =]
theorem joinByEdgeGain_apply_inl_inr (φ₁ : G₁.UnitGain) (φ₂ : G₂.UnitGain) (u : V₁) (v : V₂)
    (z : Circle) {a : V₁} {b : V₂} (h : (joinByEdge G₁ G₂ u v).Adj (.inl a) (.inr b)) :
    (joinByEdgeGain φ₁ φ₂ u v z).toFun (.inl a) (.inr b) h = z := by rfl

/-- Evaluation of `joinByEdgeGain` on the reverse bridge edge from `.inr a` to `.inl b`. -/
@[simp, grind =]
theorem joinByEdgeGain_apply_inr_inl (φ₁ : G₁.UnitGain) (φ₂ : G₂.UnitGain) (u : V₁) (v : V₂)
    (z : Circle) {a : V₂} {b : V₁} (h : (joinByEdge G₁ G₂ u v).Adj (.inr a) (.inl b)) :
    (joinByEdgeGain φ₁ φ₂ u v z).toFun (.inr a) (.inl b) h = z⁻¹ := by rfl

/-- Negation of `joinByEdgeGain` negates all three parts. -/
@[simp, grind =]
theorem joinByEdgeGain_neg (φ₁ : G₁.UnitGain) (φ₂ : G₂.UnitGain) (u : V₁) (v : V₂)
    (z : Circle) :
    -(joinByEdgeGain φ₁ φ₂ u v z) = joinByEdgeGain (-φ₁) (-φ₂) u v (-z) := by
  refine UnitGain.ext_apply_iff.mpr fun a b h ↦ ?_
  cases a <;> cases b <;> simp

end UnitGainConstructions

/-! ### 2. Hermitian Inertia Indices of Complex Unit Gain Graphs -/

section InertiaIndices

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma adjMatrix_congr_decidable (d₁ d₂ : DecidableRel G.Adj) (φ : G.UnitGain) :
    @UnitGain.adjMatrix V G d₁ φ = @UnitGain.adjMatrix V G d₂ φ := by
  ext i j
  simp only [UnitGain.adjMatrix_apply]
  split_ifs <;> rfl

/-- `SimpleGraph.cyclomaticNumber` is independent of the `Fintype G.edgeSet` instance. -/
theorem cyclomaticNumber_congr_decidable [Fintype V] (f₁ f₂ : Fintype G.edgeSet) :
    @SimpleGraph.cyclomaticNumber V G _ f₁ = @SimpleGraph.cyclomaticNumber V G _ f₂ := by
  have heq : @Fintype.card G.edgeSet f₁ = @Fintype.card G.edgeSet f₂ := by congr!
  simp [SimpleGraph.cyclomaticNumber_def, SimpleGraph.edgeFinset_card, heq]

section WithFintype

variable [Fintype V] [Fintype W]

/-- The positive inertia index `p(G^φ)` of a finite complex unit gain graph `(G, φ)`: the number
of strictly positive eigenvalues of `φ.adjMatrix`, counted with multiplicity. -/
noncomputable def posInertiaIndex [DecidableRel G.Adj] (φ : G.UnitGain) : ℕ :=
  (φ.isHermitian_adjMatrix).posInertia

/-- The negative inertia index `n(G^φ)` of a finite complex unit gain graph `(G, φ)`: the number
of strictly negative eigenvalues of `φ.adjMatrix`, counted with multiplicity. -/
noncomputable def negInertiaIndex [DecidableRel G.Adj] (φ : G.UnitGain) : ℕ :=
  (φ.isHermitian_adjMatrix).negInertia

/-- Definitional unfolding of `posInertiaIndex`. -/
theorem posInertiaIndex_def [DecidableRel G.Adj] (φ : G.UnitGain) :
    posInertiaIndex φ = (φ.isHermitian_adjMatrix).posInertia := by rfl

/-- Definitional unfolding of `negInertiaIndex`. -/
theorem negInertiaIndex_def [DecidableRel G.Adj] (φ : G.UnitGain) :
    negInertiaIndex φ = (φ.isHermitian_adjMatrix).negInertia := by rfl

/-- `posInertiaIndex` is independent of the `DecidableRel G.Adj` instance. -/
theorem posInertiaIndex_congr_decidable (d₁ d₂ : DecidableRel G.Adj) (φ : G.UnitGain) :
    @posInertiaIndex V G _ d₁ φ = @posInertiaIndex V G _ d₂ φ := by
  have heq : @UnitGain.adjMatrix V G d₁ φ = @UnitGain.adjMatrix V G d₂ φ :=
    adjMatrix_congr_decidable d₁ d₂ φ
  have key : ∀ {A B : Matrix V V ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian),
      A = B → hA.posInertia = hB.posInertia := by
    rintro A B hA hB rfl; rfl
  rw [@posInertiaIndex_def V G _ d₁ φ, @posInertiaIndex_def V G _ d₂ φ]
  exact key (@UnitGain.isHermitian_adjMatrix V G d₁ φ)
    (@UnitGain.isHermitian_adjMatrix V G d₂ φ) heq

/-- `negInertiaIndex` is independent of the `DecidableRel G.Adj` instance. -/
theorem negInertiaIndex_congr_decidable (d₁ d₂ : DecidableRel G.Adj) (φ : G.UnitGain) :
    @negInertiaIndex V G _ d₁ φ = @negInertiaIndex V G _ d₂ φ := by
  have heq : @UnitGain.adjMatrix V G d₁ φ = @UnitGain.adjMatrix V G d₂ φ :=
    adjMatrix_congr_decidable d₁ d₂ φ
  have key : ∀ {A B : Matrix V V ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian),
      A = B → hA.negInertia = hB.negInertia := by
    rintro A B hA hB rfl; rfl
  rw [@negInertiaIndex_def V G _ d₁ φ, @negInertiaIndex_def V G _ d₂ φ]
  exact key (@UnitGain.isHermitian_adjMatrix V G d₁ φ)
    (@UnitGain.isHermitian_adjMatrix V G d₂ φ) heq

/-- Negating the unit gain exchanges `posInertiaIndex` and `negInertiaIndex`. -/
@[simp, grind =]
theorem posInertiaIndex_neg [DecidableRel G.Adj] (φ : G.UnitGain) :
    posInertiaIndex (-φ) = negInertiaIndex φ := by
  rw [posInertiaIndex_def, negInertiaIndex_def]
  have key : ∀ {A : Matrix V V ℂ} (hA : A.IsHermitian),
      A = -φ.adjMatrix → hA.posInertia = φ.isHermitian_adjMatrix.negInertia := by
    rintro A hA rfl; exact φ.isHermitian_adjMatrix.posInertia_neg
  exact key (-φ).isHermitian_adjMatrix (UnitGain.adjMatrix_neg φ)

/-- Negating the unit gain exchanges `negInertiaIndex` and `posInertiaIndex`. -/
@[simp, grind =]
theorem negInertiaIndex_neg [DecidableRel G.Adj] (φ : G.UnitGain) :
    negInertiaIndex (-φ) = posInertiaIndex φ := by
  rw [negInertiaIndex_def, posInertiaIndex_def]
  have key : ∀ {A : Matrix V V ℂ} (hA : A.IsHermitian),
      A = -φ.adjMatrix → hA.negInertia = φ.isHermitian_adjMatrix.posInertia := by
    rintro A hA rfl; exact φ.isHermitian_adjMatrix.negInertia_neg
  exact key (-φ).isHermitian_adjMatrix (UnitGain.adjMatrix_neg φ)

private lemma isUnit_det_diag_circle_conjTranspose [DecidableEq V] (ζ : V → Circle) :
    IsUnit ((Matrix.diagonal fun v ↦ (ζ v : ℂ))ᴴ).det := by
  have h1 : (Matrix.diagonal fun v ↦ (ζ v : ℂ))ᴴ * Matrix.diagonal (fun v ↦ (ζ v : ℂ)) = 1 := by
    ext i j
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    split_ifs with h
    · rw [Pi.star_apply, Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
        inv_mul_cancel₀ (Circle.coe_ne_zero _)]
    · rfl
  have hd := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_one] at hd
  have hd2 : (Matrix.diagonal fun v ↦ (ζ v : ℂ)).det *
      (Matrix.diagonal fun v ↦ (ζ v : ℂ))ᴴ.det = 1 := by
    rw [mul_comm]
    exact hd
  exact ⟨⟨_, _, hd, hd2⟩, rfl⟩

/-- Vertex-potential switching preserves `posInertiaIndex`. -/
@[simp, grind =]
theorem posInertiaIndex_switch [DecidableRel G.Adj] (φ : G.UnitGain) (ζ : V → Circle) :
    posInertiaIndex (φ.switch ζ) = posInertiaIndex φ := by
  classical
  rw [posInertiaIndex_def, posInertiaIndex_def]
  let P : Matrix V V ℂ := (Matrix.diagonal fun v ↦ (ζ v : ℂ))ᴴ
  have hP : IsUnit P.det := isUnit_det_diag_circle_conjTranspose ζ
  have heq : (φ.switch ζ).adjMatrix = P * φ.adjMatrix * Pᴴ := by
    rw [UnitGain.adjMatrix_switch, Matrix.conjTranspose_conjTranspose]
  have key : ∀ {A : Matrix V V ℂ} (hA : A.IsHermitian),
      A = P * φ.adjMatrix * Pᴴ → hA.posInertia = φ.isHermitian_adjMatrix.posInertia := by
    rintro A hA rfl
    exact φ.isHermitian_adjMatrix.posInertia_congr hP
  exact key (φ.switch ζ).isHermitian_adjMatrix heq

/-- Vertex-potential switching preserves `negInertiaIndex`. -/
@[simp, grind =]
theorem negInertiaIndex_switch [DecidableRel G.Adj] (φ : G.UnitGain) (ζ : V → Circle) :
    negInertiaIndex (φ.switch ζ) = negInertiaIndex φ := by
  have h := posInertiaIndex_switch (-φ) ζ
  rwa [UnitGain.switch_neg, posInertiaIndex_neg, posInertiaIndex_neg] at h

/-- Graph isomorphisms preserve `posInertiaIndex` under pullback. -/
theorem posInertiaIndex_pullback_iso [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (φ : H.UnitGain) :
    posInertiaIndex (φ.pullback e.toHom) = posInertiaIndex φ := by
  rw [posInertiaIndex_def, posInertiaIndex_def]
  let eqv : W ≃ V := e.symm.toEquiv
  have heq : (φ.pullback e.toHom).adjMatrix = φ.adjMatrix.submatrix eqv.symm eqv.symm :=
    e.reindex_adjMatrix_unitGain φ
  have key : ∀ {A : Matrix V V ℂ} (hA : A.IsHermitian),
      A = φ.adjMatrix.submatrix eqv.symm eqv.symm →
        hA.posInertia = φ.isHermitian_adjMatrix.posInertia := by
    rintro A hA rfl
    exact φ.isHermitian_adjMatrix.posInertia_submatrix_equiv_self eqv
  exact key (φ.pullback e.toHom).isHermitian_adjMatrix heq

/-- Graph isomorphisms preserve `negInertiaIndex` under pullback. -/
theorem negInertiaIndex_pullback_iso [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (φ : H.UnitGain) :
    negInertiaIndex (φ.pullback e.toHom) = negInertiaIndex φ := by
  have h := posInertiaIndex_pullback_iso e (-φ)
  rwa [UnitGain.pullback_neg, posInertiaIndex_neg, posInertiaIndex_neg] at h

/-- Any unit gain graph on an empty vertex type has `posInertiaIndex = 0`. -/
@[simp, grind =]
theorem posInertiaIndex_of_isEmpty [IsEmpty V] [DecidableRel G.Adj] (φ : G.UnitGain) :
    posInertiaIndex φ = 0 := by
  rw [posInertiaIndex_def]
  exact Matrix.IsHermitian.posInertia_of_isEmpty _

/-- Any unit gain graph on an empty vertex type has `negInertiaIndex = 0`. -/
@[simp, grind =]
theorem negInertiaIndex_of_isEmpty [IsEmpty V] [DecidableRel G.Adj] (φ : G.UnitGain) :
    negInertiaIndex φ = 0 := by
  rw [negInertiaIndex_def]
  exact Matrix.IsHermitian.negInertia_of_isEmpty _

/-- Disjoint unions act additively on `posInertiaIndex`. -/
@[simp, grind =]
theorem posInertiaIndex_unitGainSum [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G ⊕g H).Adj] (φ : G.UnitGain) (ψ : H.UnitGain) :
    posInertiaIndex (unitGainSum φ ψ) = posInertiaIndex φ + posInertiaIndex ψ := by
  rw [posInertiaIndex_def, posInertiaIndex_def, posInertiaIndex_def]
  have heq := adjMatrix_unitGainSum φ ψ
  have key : ∀ {A : Matrix (V ⊕ W) (V ⊕ W) ℂ} (hA : A.IsHermitian),
      A = Matrix.fromBlocks φ.adjMatrix 0 0 ψ.adjMatrix →
        hA.posInertia =
          φ.isHermitian_adjMatrix.posInertia + ψ.isHermitian_adjMatrix.posInertia := by
    rintro A hA rfl
    exact φ.isHermitian_adjMatrix.posInertia_fromBlocks_zero ψ.isHermitian_adjMatrix
  exact key (unitGainSum φ ψ).isHermitian_adjMatrix heq

/-- Disjoint unions act additively on `negInertiaIndex`. -/
@[simp, grind =]
theorem negInertiaIndex_unitGainSum [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G ⊕g H).Adj] (φ : G.UnitGain) (ψ : H.UnitGain) :
    negInertiaIndex (unitGainSum φ ψ) = negInertiaIndex φ + negInertiaIndex ψ := by
  have h := posInertiaIndex_unitGainSum (-φ) (-ψ)
  rwa [← unitGainSum_neg, posInertiaIndex_neg, posInertiaIndex_neg, posInertiaIndex_neg] at h

/-- An edgeless unit gain graph has `posInertiaIndex = 0`. -/
@[simp]
theorem posInertiaIndex_bot (φ : (⊥ : SimpleGraph V).UnitGain)
    [DecidableRel (⊥ : SimpleGraph V).Adj] :
    posInertiaIndex φ = 0 := by
  rw [posInertiaIndex_def]
  have heq : φ.adjMatrix = 0 := by
    ext i j
    simp [UnitGain.adjMatrix_apply]
  have key : ∀ {A : Matrix V V ℂ} (hA : A.IsHermitian), A = 0 → hA.posInertia = 0 := by
    rintro A hA rfl; exact Matrix.IsHermitian.posInertia_zero
  exact key φ.isHermitian_adjMatrix heq

/-- An edgeless unit gain graph has `negInertiaIndex = 0`. -/
@[simp]
theorem negInertiaIndex_bot (φ : (⊥ : SimpleGraph V).UnitGain)
    [DecidableRel (⊥ : SimpleGraph V).Adj] :
    negInertiaIndex φ = 0 := by
  have h := posInertiaIndex_bot (-φ)
  rwa [posInertiaIndex_neg] at h

end WithFintype

end InertiaIndices

/-! ### 3. Cycle Gain Classification (Types A–E) -/

section CycleClassification

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Five-way spectral classification of a complex unit gain cycle `C_n^φ` (`n ≥ 3`). -/
inductive CycleType : Type
  | typeA
  | typeB
  | typeC
  | typeD
  | typeE
  deriving DecidableEq, Repr

/-- Dual `CycleType` obtained by negating the complex unit gain (`-φ`). -/
def CycleType.neg : CycleType → CycleType
  | .typeA => .typeA
  | .typeB => .typeB
  | .typeC => .typeD
  | .typeD => .typeC
  | .typeE => .typeE

@[simp] theorem CycleType.neg_typeA : CycleType.neg .typeA = .typeA := by rfl
@[simp] theorem CycleType.neg_typeB : CycleType.neg .typeB = .typeB := by rfl
@[simp] theorem CycleType.neg_typeC : CycleType.neg .typeC = .typeD := by rfl
@[simp] theorem CycleType.neg_typeD : CycleType.neg .typeD = .typeC := by rfl
@[simp] theorem CycleType.neg_typeE : CycleType.neg .typeE = .typeE := by rfl

/-- Cycle type of a closed walk `c : G.Walk u u` in `(G, φ)` according to Definition 2.7. -/
noncomputable def walkCycleType (φ : G.UnitGain) {u : V} (c : G.Walk u u) : CycleType :=
  let n := c.length
  let z : ℂ := c.gain φ
  if Even n then
    if z = (-1 : ℂ) ^ (n / 2) then .typeA else .typeB
  else
    let w : ℝ := ((-1 : ℂ) ^ ((n - 1) / 2) * z).re
    if 0 < w then .typeC else if w < 0 then .typeD else .typeE

/-- Definitional unfolding of `walkCycleType`. -/
theorem walkCycleType_def (φ : G.UnitGain) {u : V} (c : G.Walk u u) :
    walkCycleType φ c =
      let n := c.length
      let z : ℂ := c.gain φ
      if Even n then
        if z = (-1 : ℂ) ^ (n / 2) then .typeA else .typeB
      else
        let w : ℝ := ((-1 : ℂ) ^ ((n - 1) / 2) * z).re
        if 0 < w then .typeC else if w < 0 then .typeD else .typeE := by rfl

/-- Rotating a closed walk preserves its gain. -/
@[simp, grind =]
theorem walk_gain_rotate [DecidableEq V] (φ : G.UnitGain) {u w : V} (c : G.Walk u u)
    (hw : w ∈ c.support) : (c.rotate w hw).gain φ = c.gain φ := by
  rw [Walk.rotate, Walk.gain_append, mul_comm, ← Walk.gain_append, Walk.take_spec]

private lemma walk_length_rotate [DecidableEq V] {u w : V} (c : G.Walk u u) (hw : w ∈ c.support) :
    (c.rotate w hw).length = c.length := by
  rw [Walk.rotate, Walk.length_append, add_comm, ← Walk.length_append, Walk.take_spec]

/-- Rotating a closed walk preserves its `walkCycleType`. -/
@[simp, grind =]
theorem walkCycleType_rotate [DecidableEq V] (φ : G.UnitGain) {u w : V} (c : G.Walk u u)
    (hw : w ∈ c.support) : walkCycleType φ (c.rotate w hw) = walkCycleType φ c := by
  rw [walkCycleType_def, walkCycleType_def, walk_gain_rotate, walk_length_rotate]

private lemma neg_one_pow_conj (k : ℕ) : starRingEnd ℂ ((-1 : ℂ) ^ k) = (-1 : ℂ) ^ k := by
  simp

/-- Reversing a closed walk preserves its `walkCycleType`. -/
@[simp, grind =]
theorem walkCycleType_reverse (φ : G.UnitGain) {u : V} (c : G.Walk u u) :
    walkCycleType φ c.reverse = walkCycleType φ c := by
  rw [walkCycleType_def, walkCycleType_def, Walk.length_reverse, Walk.gain_reverse,
    Circle.coe_inv_eq_conj]
  by_cases he : Even c.length
  · simp only [he, ↓reduceIte]
    have hconj : starRingEnd ℂ (c.gain φ : ℂ) = (-1 : ℂ) ^ (c.length / 2) ↔
        (c.gain φ : ℂ) = (-1 : ℂ) ^ (c.length / 2) := by
      constructor
      · intro h
        have h' := congrArg (starRingEnd ℂ) h
        simpa [neg_one_pow_conj] using h'
      · intro h
        rw [h, neg_one_pow_conj]
    simp [hconj]
  · simp only [he, ↓reduceIte]
    have hre : ((-1 : ℂ) ^ ((c.length - 1) / 2) * starRingEnd ℂ (c.gain φ : ℂ)).re =
        ((-1 : ℂ) ^ ((c.length - 1) / 2) * (c.gain φ : ℂ)).re := by
      have hconj : starRingEnd ℂ ((-1 : ℂ) ^ ((c.length - 1) / 2) * (c.gain φ : ℂ)) =
          (-1 : ℂ) ^ ((c.length - 1) / 2) * starRingEnd ℂ (c.gain φ : ℂ) := by
        rw [map_mul, neg_one_pow_conj]
      rw [← hconj, Complex.conj_re]
    simp [hre]

/-- Cycle type (`CycleType`) of an unoriented simple cycle `γ` in `(G, φ)`, independent of
basepoint choice and orientation. -/
noncomputable def cycleType (φ : G.UnitGain) (γ : SimpleCycle G) : CycleType :=
  walkCycleType φ (Classical.choose (Classical.choose_spec γ.exists_ofWalk_eq))

/-- Definitional unfolding of `cycleType`. -/
theorem cycleType_def (φ : G.UnitGain) (γ : SimpleCycle G) :
    cycleType φ γ =
      walkCycleType φ (Classical.choose (Classical.choose_spec γ.exists_ofWalk_eq)) := by rfl

private lemma walkCycleType_eq_of_ofWalk_eq (φ : G.UnitGain) {u₁ u₂ : V}
    {c₁ : G.Walk u₁ u₁} (hc₁ : c₁.IsCycle) {c₂ : G.Walk u₂ u₂} (hc₂ : c₂.IsCycle)
    (heq : SimpleCycle.ofWalk c₁ hc₁ = SimpleCycle.ofWalk c₂ hc₂) :
    walkCycleType φ c₁ = walkCycleType φ c₂ := by
  classical
  obtain ⟨hw, rfl | rfl⟩ := (SimpleCycle.ofWalk_eq_ofWalk_iff c₁ hc₁ c₂ hc₂).mp heq
  · exact (walkCycleType_rotate φ c₁ hw).symm
  · rw [walkCycleType_reverse, walkCycleType_rotate]

/-- Evaluating `cycleType` on `SimpleCycle.ofWalk c hc` yields `walkCycleType φ c`. -/
@[simp, grind =]
theorem cycleType_ofWalk (φ : G.UnitGain) {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    cycleType φ (SimpleCycle.ofWalk c hc) = walkCycleType φ c := by
  rw [cycleType_def]
  have h₂ := Classical.choose_spec
    (Classical.choose_spec (SimpleCycle.ofWalk c hc).exists_ofWalk_eq)
  exact walkCycleType_eq_of_ofWalk_eq φ h₂.choose hc h₂.choose_spec

/-- Type A characterization in terms of any closed walk representative. -/
theorem cycleType_eq_typeA_iff (φ : G.UnitGain) (γ : SimpleCycle G) :
    cycleType φ γ = .typeA ↔
      ∃ (u : V) (c : G.Walk u u) (hc : c.IsCycle),
        SimpleCycle.ofWalk c hc = γ ∧ Even c.length ∧
          (c.gain φ : ℂ) = (-1 : ℂ) ^ (c.length / 2) := by
  constructor
  · intro hA
    obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    rw [cycleType_ofWalk, walkCycleType_def] at hA
    refine ⟨u, c, hc, rfl, ?_⟩
    by_cases he : Even c.length
    · by_cases hg : (c.gain φ : ℂ) = (-1 : ℂ) ^ (c.length / 2)
      · exact ⟨he, hg⟩
      · simp [he, hg] at hA
    · simp only [he, ↓reduceIte] at hA
      split_ifs at hA
  · rintro ⟨u, c, hc, rfl, he, hg⟩
    rw [cycleType_ofWalk, walkCycleType_def]
    simp [he, hg]

/-- Type B characterization in terms of any closed walk representative. -/
theorem cycleType_eq_typeB_iff (φ : G.UnitGain) (γ : SimpleCycle G) :
    cycleType φ γ = .typeB ↔
      ∃ (u : V) (c : G.Walk u u) (hc : c.IsCycle),
        SimpleCycle.ofWalk c hc = γ ∧ Even c.length ∧
          (c.gain φ : ℂ) ≠ (-1 : ℂ) ^ (c.length / 2) := by
  constructor
  · intro hB
    obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    rw [cycleType_ofWalk, walkCycleType_def] at hB
    refine ⟨u, c, hc, rfl, ?_⟩
    by_cases he : Even c.length
    · by_cases hg : (c.gain φ : ℂ) = (-1 : ℂ) ^ (c.length / 2)
      · simp [he, hg] at hB
      · exact ⟨he, hg⟩
    · simp only [he, ↓reduceIte] at hB
      split_ifs at hB
  · rintro ⟨u, c, hc, rfl, he, hg⟩
    rw [cycleType_ofWalk, walkCycleType_def]
    simp [he, hg]

/-- Type C characterization in terms of any closed walk representative. -/
theorem cycleType_eq_typeC_iff (φ : G.UnitGain) (γ : SimpleCycle G) :
    cycleType φ γ = .typeC ↔
      ∃ (u : V) (c : G.Walk u u) (hc : c.IsCycle),
        SimpleCycle.ofWalk c hc = γ ∧ Odd c.length ∧
          0 < ((-1 : ℂ) ^ ((c.length - 1) / 2) * (c.gain φ : ℂ)).re := by
  constructor
  · intro hC
    obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    rw [cycleType_ofWalk, walkCycleType_def] at hC
    refine ⟨u, c, hc, rfl, ?_⟩
    by_cases he : Even c.length
    · simp only [he, ↓reduceIte] at hC
      split_ifs at hC
    · have hodd : Odd c.length := Nat.not_even_iff_odd.mp he
      simp only [he, ↓reduceIte] at hC
      split_ifs at hC with hw
      exact ⟨hodd, hw⟩
  · rintro ⟨u, c, hc, rfl, hodd, hw⟩
    rw [cycleType_ofWalk, walkCycleType_def]
    have he : ¬ Even c.length := Nat.not_even_iff_odd.mpr hodd
    dsimp only
    split_ifs
    rfl

/-- Type D characterization in terms of any closed walk representative. -/
theorem cycleType_eq_typeD_iff (φ : G.UnitGain) (γ : SimpleCycle G) :
    cycleType φ γ = .typeD ↔
      ∃ (u : V) (c : G.Walk u u) (hc : c.IsCycle),
        SimpleCycle.ofWalk c hc = γ ∧ Odd c.length ∧
          ((-1 : ℂ) ^ ((c.length - 1) / 2) * (c.gain φ : ℂ)).re < 0 := by
  constructor
  · intro hD
    obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    rw [cycleType_ofWalk, walkCycleType_def] at hD
    refine ⟨u, c, hc, rfl, ?_⟩
    by_cases he : Even c.length
    · simp only [he, ↓reduceIte] at hD
      split_ifs at hD
    · have hodd : Odd c.length := Nat.not_even_iff_odd.mp he
      simp only [he, ↓reduceIte] at hD
      split_ifs at hD with hw1 hw2
      exact ⟨hodd, hw2⟩
  · rintro ⟨u, c, hc, rfl, hodd, hw⟩
    rw [cycleType_ofWalk, walkCycleType_def]
    have he : ¬ Even c.length := Nat.not_even_iff_odd.mpr hodd
    dsimp only
    split_ifs
    · linarith
    · rfl

/-- Type E characterization in terms of any closed walk representative. -/
theorem cycleType_eq_typeE_iff (φ : G.UnitGain) (γ : SimpleCycle G) :
    cycleType φ γ = .typeE ↔
      ∃ (u : V) (c : G.Walk u u) (hc : c.IsCycle),
        SimpleCycle.ofWalk c hc = γ ∧ Odd c.length ∧
          ((-1 : ℂ) ^ ((c.length - 1) / 2) * (c.gain φ : ℂ)).re = 0 := by
  constructor
  · intro hE
    obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    rw [cycleType_ofWalk, walkCycleType_def] at hE
    refine ⟨u, c, hc, rfl, ?_⟩
    by_cases he : Even c.length
    · simp only [he, ↓reduceIte] at hE
      split_ifs at hE
    · have hodd : Odd c.length := Nat.not_even_iff_odd.mp he
      simp only [he, ↓reduceIte] at hE
      split_ifs at hE with hw1 hw2
      exact ⟨hodd, by linarith⟩
  · rintro ⟨u, c, hc, rfl, hodd, hw⟩
    rw [cycleType_ofWalk, walkCycleType_def]
    have he : ¬ Even c.length := Nat.not_even_iff_odd.mpr hodd
    dsimp only
    split_ifs
    · linarith
    · linarith
    · rfl

/-- Universal walk characterization: Type A implies every closed walk representing `γ` has even
length and gain `(-1)^(n/2)`. -/
theorem cycleType_eq_typeA_forall (φ : G.UnitGain) {γ : SimpleCycle G}
    (hA : cycleType φ γ = .typeA) {u : V} (c : G.Walk u u) (hc : c.IsCycle)
    (heq : SimpleCycle.ofWalk c hc = γ) :
    Even c.length ∧ (c.gain φ : ℂ) = (-1 : ℂ) ^ (c.length / 2) := by
  rw [← heq, cycleType_ofWalk, walkCycleType_def] at hA
  by_cases he : Even c.length
  · by_cases hg : (c.gain φ : ℂ) = (-1 : ℂ) ^ (c.length / 2)
    · exact ⟨he, hg⟩
    · simp [he, hg] at hA
  · simp only [he, ↓reduceIte] at hA
    split_ifs at hA

/-- Parity of a cycle is determined by its `CycleType` (even for Types A–B, odd for Types C–E). -/
theorem even_length_of_cycleType_eq_typeA {φ : G.UnitGain} {γ : SimpleCycle G}
    (h : cycleType φ γ = .typeA) : Even γ.length := by
  obtain ⟨_, c, hc, rfl, he, _⟩ := (cycleType_eq_typeA_iff φ γ).mp h
  simpa using he

/-- Parity of a Type B cycle is even. -/
theorem even_length_of_cycleType_eq_typeB {φ : G.UnitGain} {γ : SimpleCycle G}
    (h : cycleType φ γ = .typeB) : Even γ.length := by
  obtain ⟨_, c, hc, rfl, he, _⟩ := (cycleType_eq_typeB_iff φ γ).mp h
  simpa using he

/-- Parity of a Type C cycle is odd. -/
theorem odd_length_of_cycleType_eq_typeC {φ : G.UnitGain} {γ : SimpleCycle G}
    (h : cycleType φ γ = .typeC) : Odd γ.length := by
  obtain ⟨_, c, hc, rfl, ho, _⟩ := (cycleType_eq_typeC_iff φ γ).mp h
  simpa using ho

/-- Parity of a Type D cycle is odd. -/
theorem odd_length_of_cycleType_eq_typeD {φ : G.UnitGain} {γ : SimpleCycle G}
    (h : cycleType φ γ = .typeD) : Odd γ.length := by
  obtain ⟨_, c, hc, rfl, ho, _⟩ := (cycleType_eq_typeD_iff φ γ).mp h
  simpa using ho

/-- Parity of a Type E cycle is odd. -/
theorem odd_length_of_cycleType_eq_typeE {φ : G.UnitGain} {γ : SimpleCycle G}
    (h : cycleType φ γ = .typeE) : Odd γ.length := by
  obtain ⟨_, c, hc, rfl, ho, _⟩ := (cycleType_eq_typeE_iff φ γ).mp h
  simpa using ho

/-- Switching preserves `cycleType`. -/
@[simp, grind =]
theorem cycleType_switch (φ : G.UnitGain) (ζ : V → Circle) (γ : SimpleCycle G) :
    cycleType (φ.switch ζ) γ = cycleType φ γ := by
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [cycleType_ofWalk, cycleType_ofWalk, walkCycleType_def, walkCycleType_def,
    Walk.gain_switch_closed]

private lemma walkCycleType_neg (φ : G.UnitGain) {u : V} (c : G.Walk u u) :
    walkCycleType (-φ) c = (walkCycleType φ c).neg := by
  simp only [walkCycleType_def, Walk.gain_neg, Circle.coe_mul, Circle.coe_pow,
    Circle.coe_neg, Circle.coe_one]
  by_cases he : Even c.length
  · simp only [he, ↓reduceIte, he.neg_one_pow, one_mul]
    split_ifs <;> rfl
  · have hodd : Odd c.length := Nat.not_even_iff_odd.mp he
    have hmul : ((-1 : ℂ) ^ ((c.length - 1) / 2) *
        ((-1 : ℂ) ^ c.length * (c.gain φ : ℂ))).re =
        -(((-1 : ℂ) ^ ((c.length - 1) / 2) * (c.gain φ : ℂ)).re) := by
      rw [hodd.neg_one_pow]
      ring_nf
      simp
    simp only [he, ↓reduceIte, hmul]
    split_ifs <;> first | rfl | linarith

/-- Negating the unit gain fixes Types A, B, E and swaps Types C and D. -/
theorem cycleType_neg (φ : G.UnitGain) (γ : SimpleCycle G) :
    cycleType (-φ) γ = (cycleType φ γ).neg := by
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [cycleType_ofWalk, cycleType_ofWalk, walkCycleType_neg]

/-- Negating the unit gain fixes Type A cycles. -/
@[simp, grind =]
theorem cycleType_neg_eq_typeA_iff (φ : G.UnitGain) (γ : SimpleCycle G) :
    cycleType (-φ) γ = .typeA ↔ cycleType φ γ = .typeA := by
  rw [cycleType_neg]; cases cycleType φ γ <;> simp

/-- Negating the unit gain fixes Type B cycles. -/
@[simp, grind =]
theorem cycleType_neg_eq_typeB_iff (φ : G.UnitGain) (γ : SimpleCycle G) :
    cycleType (-φ) γ = .typeB ↔ cycleType φ γ = .typeB := by
  rw [cycleType_neg]; cases cycleType φ γ <;> simp

/-- Negating the unit gain turns Type D cycles into Type C cycles. -/
@[simp, grind =]
theorem cycleType_neg_eq_typeC_iff (φ : G.UnitGain) (γ : SimpleCycle G) :
    cycleType (-φ) γ = .typeC ↔ cycleType φ γ = .typeD := by
  rw [cycleType_neg]; cases cycleType φ γ <;> simp

/-- Negating the unit gain turns Type C cycles into Type D cycles. -/
@[simp, grind =]
theorem cycleType_neg_eq_typeD_iff (φ : G.UnitGain) (γ : SimpleCycle G) :
    cycleType (-φ) γ = .typeD ↔ cycleType φ γ = .typeC := by
  rw [cycleType_neg]; cases cycleType φ γ <;> simp

/-- Negating the unit gain fixes Type E cycles. -/
@[simp, grind =]
theorem cycleType_neg_eq_typeE_iff (φ : G.UnitGain) (γ : SimpleCycle G) :
    cycleType (-φ) γ = .typeE ↔ cycleType φ γ = .typeE := by
  rw [cycleType_neg]; cases cycleType φ γ <;> simp

/-- Mapping a cycle along a graph embedding `f : G ↪g H` preserves `cycleType` under pullback. -/
theorem cycleType_pullback_embedding (f : G ↪g H) (φ : H.UnitGain) {u : V}
    (c : G.Walk u u) (hc : c.IsCycle) :
    cycleType (φ.pullback f.toHom) (SimpleCycle.ofWalk c hc) =
      cycleType φ (SimpleCycle.ofWalk (c.map f.toHom) (hc.map f.injective)) := by
  rw [cycleType_ofWalk, cycleType_ofWalk, walkCycleType_def, walkCycleType_def,
    Walk.length_map, Walk.gain_pullback]

end CycleClassification

/-! ### 4. Paper Graph Invariants, Cyclic Quotient `T_G`, Class `𝔊`, and Optimality -/

section PaperInvariants

variable {V : Type*}

/-- A vertex `y` is *quasi-pendant* in `G` if it is adjacent to at least one pendant vertex. -/
def IsQuasiPendant (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (y : V) : Prop :=
  ∃ x : V, G.IsPendant x ∧ G.Adj x y

/-- Definitional unfolding of `IsQuasiPendant`. -/
theorem isQuasiPendant_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (y : V) :
    IsQuasiPendant G y ↔ ∃ x : V, G.IsPendant x ∧ G.Adj x y := Iff.rfl

/-- Characterization of `IsQuasiPendant`. -/
@[simp, grind =]
theorem isQuasiPendant_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {y : V} :
    IsQuasiPendant G y ↔ ∃ x : V, G.IsPendant x ∧ G.Adj x y := Iff.rfl

/-- An induced cycle `C` is a *pendant cycle* of `G` if it is chordless and has a unique vertex
`u` of degree `3` in `G` while every other vertex of `C` has degree `2` in `G`. -/
def IsPendantCycle (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (C : SimpleCycle G) : Prop :=
  C.IsChordless ∧ ∃ u ∈ C.vertSet, G.degree u = 3 ∧ ∀ w ∈ C.vertSet, w ≠ u → G.degree w = 2

/-- Definitional unfolding of `IsPendantCycle`. -/
theorem isPendantCycle_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (C : SimpleCycle G) :
    IsPendantCycle G C ↔
      C.IsChordless ∧ ∃ u ∈ C.vertSet, G.degree u = 3 ∧ ∀ w ∈ C.vertSet, w ≠ u → G.degree w = 2 :=
  Iff.rfl

/-- Characterization of `IsPendantCycle`. -/
@[simp, grind =]
theorem isPendantCycle_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {C : SimpleCycle G} :
    IsPendantCycle G C ↔
      C.IsChordless ∧ ∃ u ∈ C.vertSet, G.degree u = 3 ∧ ∀ w ∈ C.vertSet, w ≠ u → G.degree w = 2 :=
  Iff.rfl

/-- The set `O(G)` of all vertices lying on at least one simple cycle of `G`. -/
def cycleVertSet (G : SimpleGraph V) : Set V :=
  {v : V | ∃ C : SimpleCycle G, v ∈ C.vertSet}

/-- Definitional unfolding of `cycleVertSet`. -/
theorem cycleVertSet_def (G : SimpleGraph V) :
    cycleVertSet G = {v : V | ∃ C : SimpleCycle G, v ∈ C.vertSet} := by rfl

/-- Membership characterization for `cycleVertSet`. -/
@[simp, grind =]
theorem mem_cycleVertSet_iff {G : SimpleGraph V} {v : V} :
    v ∈ cycleVertSet G ↔ ∃ C : SimpleCycle G, v ∈ C.vertSet := Iff.rfl

/-- Characterization of `cycleVertSet` via closed cycle walks. -/
theorem mem_cycleVertSet_iff_exists_walk {G : SimpleGraph V} {v : V} :
    v ∈ cycleVertSet G ↔ ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ v ∈ c.support := by
  classical
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
    exact ⟨u, c, hc, (SimpleCycle.mem_vertSet_ofWalk_iff c hc).mp hC⟩
  · rintro ⟨u, c, hc, hv⟩
    exact ⟨SimpleCycle.ofWalk c hc, (SimpleCycle.mem_vertSet_ofWalk_iff c hc).mpr hv⟩

/-- The edge set `F(G)` of edges having one endpoint on a cycle of `G` and the other outside that
cycle. -/
def cycleIncidentEdgeSet (G : SimpleGraph V) : Set (Sym2 V) :=
  {e : Sym2 V | e ∈ G.edgeSet ∧ ∃ C : SimpleCycle G, (∃ u ∈ C.vertSet, u ∈ e) ∧
    (∃ v ∉ C.vertSet, v ∈ e)}

/-- Definitional unfolding of `cycleIncidentEdgeSet`. -/
theorem cycleIncidentEdgeSet_def (G : SimpleGraph V) :
    cycleIncidentEdgeSet G =
      {e : Sym2 V | e ∈ G.edgeSet ∧ ∃ C : SimpleCycle G, (∃ u ∈ C.vertSet, u ∈ e) ∧
        (∃ v ∉ C.vertSet, v ∈ e)} := by rfl

/-- Membership characterization for `cycleIncidentEdgeSet`. -/
@[simp, grind =]
theorem mem_cycleIncidentEdgeSet_iff {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ cycleIncidentEdgeSet G ↔
      e ∈ G.edgeSet ∧ ∃ C : SimpleCycle G, (∃ u ∈ C.vertSet, u ∈ e) ∧
        (∃ v ∉ C.vertSet, v ∈ e) := Iff.rfl

/-- Predicate asserting that any two distinct simple cycles of `G` share no common vertices. -/
def PairwiseDisjointCycles (G : SimpleGraph V) : Prop :=
  ∀ C₁ C₂ : SimpleCycle G, C₁ ≠ C₂ → Disjoint C₁.vertSet C₂.vertSet

/-- Definitional unfolding of `PairwiseDisjointCycles`. -/
theorem pairwiseDisjointCycles_def (G : SimpleGraph V) :
    PairwiseDisjointCycles G ↔
      ∀ C₁ C₂ : SimpleCycle G, C₁ ≠ C₂ → Disjoint C₁.vertSet C₂.vertSet := Iff.rfl

/-- Characterization of `PairwiseDisjointCycles`. -/
@[simp, grind =]
theorem pairwiseDisjointCycles_iff {G : SimpleGraph V} :
    PairwiseDisjointCycles G ↔
      ∀ C₁ C₂ : SimpleCycle G, C₁ ≠ C₂ → Disjoint C₁.vertSet C₂.vertSet := Iff.rfl

/-- Vertex type of the contracted graph `T_G`: non-cyclic vertices `V \ O(G)` together with one
cyclic vertex for each simple cycle of `G`. -/
inductive CycleQuotientVert (G : SimpleGraph V) : Type _
  | nonCyclic (v : {x : V // x ∉ cycleVertSet G})
  | cyclic (C : SimpleCycle G)

/-- Decidable equality on `CycleQuotientVert G`. -/
noncomputable instance instDecidableEqCycleQuotientVert (G : SimpleGraph V) :
    DecidableEq (CycleQuotientVert G) := by
  classical exact inferInstance

/-- Finiteness of `CycleQuotientVert G` when `V` is finite. -/
noncomputable instance instFintypeCycleQuotientVert [Finite V] (G : SimpleGraph V) :
    Fintype (CycleQuotientVert G) := by
  classical
  have _ : Fintype {x : V // x ∉ cycleVertSet G} := Fintype.ofFinite _
  have _ : Fintype (SimpleCycle G) := Fintype.ofFinite _
  exact Fintype.ofEquiv ({x : V // x ∉ cycleVertSet G} ⊕ SimpleCycle G)
    { toFun := fun
        | .inl v => .nonCyclic v
        | .inr C => .cyclic C
      invFun := fun
        | .nonCyclic v => .inl v
        | .cyclic C => .inr C
      left_inv := fun
        | .inl _ => rfl
        | .inr _ => rfl
      right_inv := fun
        | .nonCyclic _ => rfl
        | .cyclic _ => rfl }

/-- Fiber of original graph vertices represented by a vertex of `T_G`. -/
def cycleQuotientFiber (G : SimpleGraph V) : CycleQuotientVert G → Set V
  | .nonCyclic v => {v.1}
  | .cyclic C => C.vertSet

/-- Definitional evaluation of `cycleQuotientFiber` at a non-cyclic vertex. -/
@[simp, grind =]
theorem cycleQuotientFiber_nonCyclic (G : SimpleGraph V) (v : {x : V // x ∉ cycleVertSet G}) :
    cycleQuotientFiber G (.nonCyclic v) = {v.1} := by rfl

/-- Definitional evaluation of `cycleQuotientFiber` at a cyclic vertex. -/
@[simp, grind =]
theorem cycleQuotientFiber_cyclic (G : SimpleGraph V) (C : SimpleCycle G) :
    cycleQuotientFiber G (.cyclic C) = C.vertSet := by rfl

/-- The quotient graph `T_G` obtained from `G` by contracting each simple cycle into a single
cyclic vertex. -/
def cycleQuotient (G : SimpleGraph V) : SimpleGraph (CycleQuotientVert G) where
  Adj p q := p ≠ q ∧ ∃ u ∈ cycleQuotientFiber G p, ∃ v ∈ cycleQuotientFiber G q, G.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨hne.symm, v, hv, u, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `cycleQuotient`. -/
theorem cycleQuotient_def (G : SimpleGraph V) :
    (cycleQuotient G).Adj = fun p q ↦
      p ≠ q ∧ ∃ u ∈ cycleQuotientFiber G p, ∃ v ∈ cycleQuotientFiber G q, G.Adj u v := by rfl

/-- Adjacency characterization for `cycleQuotient`. -/
@[simp, grind =]
theorem cycleQuotient_adj_iff {G : SimpleGraph V} {p q : CycleQuotientVert G} :
    (cycleQuotient G).Adj p q ↔
      p ≠ q ∧ ∃ u ∈ cycleQuotientFiber G p, ∃ v ∈ cycleQuotientFiber G q, G.Adj u v := Iff.rfl

/-- Graph class `𝔊`: graphs with at least one cycle, pairwise vertex-disjoint cycles, and not a
disjoint union of cycles and/or trees. -/
def IsClassG (G : SimpleGraph V) : Prop :=
  ¬ G.IsAcyclic ∧ PairwiseDisjointCycles G ∧
    ¬ (∀ c : G.ConnectedComponent,
      c.toSimpleGraph.IsTree ∨ ∃ n ≥ 3, Nonempty (c.toSimpleGraph ≃g cycleGraph n))

/-- Definitional unfolding of `IsClassG`. -/
theorem isClassG_def (G : SimpleGraph V) :
    IsClassG G ↔
      ¬ G.IsAcyclic ∧ PairwiseDisjointCycles G ∧
        ¬ (∀ c : G.ConnectedComponent,
          c.toSimpleGraph.IsTree ∨ ∃ n ≥ 3, Nonempty (c.toSimpleGraph ≃g cycleGraph n)) :=
  Iff.rfl

/-- Characterization of `IsClassG`. -/
@[simp, grind =]
theorem isClassG_iff {G : SimpleGraph V} :
    IsClassG G ↔
      ¬ G.IsAcyclic ∧ PairwiseDisjointCycles G ∧
        ¬ (∀ c : G.ConnectedComponent,
          c.toSimpleGraph.IsTree ∨ ∃ n ≥ 3, Nonempty (c.toSimpleGraph ≃g cycleGraph n)) :=
  Iff.rfl

section OptimalityPredicates

variable [Fintype V] {G : SimpleGraph V}

section FixedDec

variable [DecidableRel G.Adj]

/-- `G^φ` is *`p`-lower optimal* if `p(G^φ) = m(G) - c(G)` (in `ℤ`). -/
def IsPLowerOptimal (φ : G.UnitGain) : Prop :=
  (posInertiaIndex φ : ℤ) = (G.maxMatchingSize : ℤ) - (G.cyclomaticNumber : ℤ)

/-- `G^φ` is *`p`-upper optimal* if `p(G^φ) = m(G) + c(G)` (in `ℤ`). -/
def IsPUpperOptimal (φ : G.UnitGain) : Prop :=
  (posInertiaIndex φ : ℤ) = (G.maxMatchingSize : ℤ) + (G.cyclomaticNumber : ℤ)

/-- `G^φ` is *`n`-lower optimal* if `n(G^φ) = m(G) - c(G)` (in `ℤ`). -/
def IsNLowerOptimal (φ : G.UnitGain) : Prop :=
  (negInertiaIndex φ : ℤ) = (G.maxMatchingSize : ℤ) - (G.cyclomaticNumber : ℤ)

/-- `G^φ` is *`n`-upper optimal* if `n(G^φ) = m(G) + c(G)` (in `ℤ`). -/
def IsNUpperOptimal (φ : G.UnitGain) : Prop :=
  (negInertiaIndex φ : ℤ) = (G.maxMatchingSize : ℤ) + (G.cyclomaticNumber : ℤ)

/-- Definitional unfolding of `IsPLowerOptimal`. -/
theorem isPLowerOptimal_def (φ : G.UnitGain) :
    IsPLowerOptimal φ ↔
      (posInertiaIndex φ : ℤ) = (G.maxMatchingSize : ℤ) - (G.cyclomaticNumber : ℤ) :=
  Iff.rfl

/-- Definitional unfolding of `IsPUpperOptimal`. -/
theorem isPUpperOptimal_def (φ : G.UnitGain) :
    IsPUpperOptimal φ ↔
      (posInertiaIndex φ : ℤ) = (G.maxMatchingSize : ℤ) + (G.cyclomaticNumber : ℤ) :=
  Iff.rfl

/-- Definitional unfolding of `IsNLowerOptimal`. -/
theorem isNLowerOptimal_def (φ : G.UnitGain) :
    IsNLowerOptimal φ ↔
      (negInertiaIndex φ : ℤ) = (G.maxMatchingSize : ℤ) - (G.cyclomaticNumber : ℤ) :=
  Iff.rfl

/-- Definitional unfolding of `IsNUpperOptimal`. -/
theorem isNUpperOptimal_def (φ : G.UnitGain) :
    IsNUpperOptimal φ ↔
      (negInertiaIndex φ : ℤ) = (G.maxMatchingSize : ℤ) + (G.cyclomaticNumber : ℤ) :=
  Iff.rfl

/-- `n`-lower optimality of `φ` is equivalent to `p`-lower optimality of `-φ`. -/
@[simp, grind =]
theorem isNLowerOptimal_iff_isPLowerOptimal_neg (φ : G.UnitGain) :
    IsNLowerOptimal φ ↔ IsPLowerOptimal (-φ) := by
  simp [isNLowerOptimal_def, isPLowerOptimal_def]

/-- `n`-upper optimality of `φ` is equivalent to `p`-upper optimality of `-φ`. -/
@[simp, grind =]
theorem isNUpperOptimal_iff_isPUpperOptimal_neg (φ : G.UnitGain) :
    IsNUpperOptimal φ ↔ IsPUpperOptimal (-φ) := by
  simp [isNUpperOptimal_def, isPUpperOptimal_def]

end FixedDec

/-- `IsPLowerOptimal` is independent of the `DecidableRel G.Adj` instance. -/
theorem isPLowerOptimal_congr_decidable (d₁ d₂ : DecidableRel G.Adj) (φ : G.UnitGain) :
    @IsPLowerOptimal V _ G d₁ φ ↔ @IsPLowerOptimal V _ G d₂ φ := by
  rw [@isPLowerOptimal_def V _ G d₁ φ, @isPLowerOptimal_def V _ G d₂ φ,
    posInertiaIndex_congr_decidable d₁ d₂ φ]
  exact iff_of_eq (by congr 3; exact cyclomaticNumber_congr_decidable (G := G) _ _)

/-- `IsPUpperOptimal` is independent of the `DecidableRel G.Adj` instance. -/
theorem isPUpperOptimal_congr_decidable (d₁ d₂ : DecidableRel G.Adj) (φ : G.UnitGain) :
    @IsPUpperOptimal V _ G d₁ φ ↔ @IsPUpperOptimal V _ G d₂ φ := by
  rw [@isPUpperOptimal_def V _ G d₁ φ, @isPUpperOptimal_def V _ G d₂ φ,
    posInertiaIndex_congr_decidable d₁ d₂ φ]
  exact iff_of_eq (by congr 3; exact cyclomaticNumber_congr_decidable (G := G) _ _)

/-- `IsNLowerOptimal` is independent of the `DecidableRel G.Adj` instance. -/
theorem isNLowerOptimal_congr_decidable (d₁ d₂ : DecidableRel G.Adj) (φ : G.UnitGain) :
    @IsNLowerOptimal V _ G d₁ φ ↔ @IsNLowerOptimal V _ G d₂ φ := by
  rw [@isNLowerOptimal_iff_isPLowerOptimal_neg V _ G d₁ φ,
    @isNLowerOptimal_iff_isPLowerOptimal_neg V _ G d₂ φ,
    isPLowerOptimal_congr_decidable d₁ d₂ (-φ)]

/-- `IsNUpperOptimal` is independent of the `DecidableRel G.Adj` instance. -/
theorem isNUpperOptimal_congr_decidable (d₁ d₂ : DecidableRel G.Adj) (φ : G.UnitGain) :
    @IsNUpperOptimal V _ G d₁ φ ↔ @IsNUpperOptimal V _ G d₂ φ := by
  rw [@isNUpperOptimal_iff_isPUpperOptimal_neg V _ G d₁ φ,
    @isNUpperOptimal_iff_isPUpperOptimal_neg V _ G d₂ φ,
    isPUpperOptimal_congr_decidable d₁ d₂ (-φ)]

end OptimalityPredicates

end PaperInvariants

end Papers.arxiv_2108_01443
