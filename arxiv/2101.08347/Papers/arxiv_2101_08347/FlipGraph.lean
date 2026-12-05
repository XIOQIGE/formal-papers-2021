module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Bodini, Matthieu Latapy,
   "Generalized Tilings with Height Functions", arXiv:2101.08347,
   https://arxiv.org/abs/2101.08347. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08347.Correspondence

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Tilings with Height Functions: Flip-Accessibility Graph and Peeling Algorithm

Section 3 of Olivier Bodini and Matthieu Latapy, *"Generalized Tilings with Height Functions"*
(`arXiv:2101.08347`; Morfismos, Vol. 7, No. 1, 2003):

- `Polycell.IsMaximalTiling`, `Polycell.IsLiteralMaximalTiling`, `Polycell.Tmax`: maximal tilings
  (all local maximal vertices on `∂P`, i.e., sinks in `A_P`), and the implication from local to
  literal global maximal tilings.
- `Polycell.exists_maximalTiling`: **Lemma 3.1** (`lm:maxinboundary`), existence of maximal
  tilings via height-sum minimization.
- `Polycell.flip_diamond`, `Polycell.existsUnique_tmax_reachable`,
  `Polycell.maximalRepresentative`: **Lemma 3.2** (`lm:reach`), strong confluence of flips and
  unique maximal tiling reachable from each tiling.
- `Polycell.heightFn_le_of_isMaximalTiling_of_boundary_eq`,
  `Polycell.tmax_eq_of_boundary_height_eq`, `Polycell.reachable_iff_boundary_height_eq`:
  **Lemma 3.3** (`lm:phi->tiling`), boundary-height determination of maximal tilings and component
  characterization in `Ā_P`.
- `Polycell.connectedComponentEquivTmax`, `Polycell.card_connectedComponents_eq_card_tmax`:
  **Theorem 3.4** (`th:zz`), bijection between connected components of `Ā_P` and `Tmax_P`.
- `Polycell.unique_tmax_of_isFull`, `Polycell.connected_undirectedFlipGraph_of_isFull`:
  **Corollary 3.5**, unique maximal tiling and connectivity of `Ā_P` for full polycells.
- `Polycell.peelMaximalTiling`, `Polycell.peelMaximalTiling_correct`,
  `Polycell.peelMaximalTiling_decides_tilability`: repaired **Algorithm 1** (`algo_tiling`),
  constructive boundary-peeling computation of the unique maximal tiling and tilability decision
  (together with the dual `Polycell.peelMinimalStep` / `Polycell.peelMinimalTiling`).

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2101_08347

open Finset

public section

namespace Polycell

variable {V : Type*} [DecidableEq V] {D : Digraph V}

private lemma three_le_k_of_boundaryVertex {P : Polycell D} {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (ν : P.boundaryVertices) : 3 ≤ k := by
  obtain ⟨e, he, _⟩ := (P.mem_boundaryVertices_iff).mp ν.2
  obtain ⟨c, hc, _⟩ := (P.mem_edges_iff).mp (P.boundary_subset_edges he)
  rw [← hk.cell_length hc]
  exact c.three_le_length hD

/-! ### Maximal tilings `Tmax_P` and Lemma 3.1 -/

/-- A tiling `Q` is maximal if it admits no interior local maximal vertex (equivalently, every
local maximal vertex lies on `∂P` and `Q` is a sink in `A_P`; repaired definition matching the
proofs of Section 3 of `potential1.tex:482-585`). -/
def IsMaximalTiling (P : Polycell D) (hconn : P.IsConnected) (ν : P.boundaryVertices)
    (k : ℕ) (Q : P.Tiling) : Prop :=
  ∀ x : P.vertices, ¬ P.IsFlippableVertex hconn ν k Q x

/-- Definitional unfolding of `Polycell.IsMaximalTiling`. -/
lemma isMaximalTiling_def (P : Polycell D) (hconn : P.IsConnected) (ν : P.boundaryVertices)
    (k : ℕ) (Q : P.Tiling) :
    P.IsMaximalTiling hconn ν k Q = ∀ x : P.vertices, ¬ P.IsFlippableVertex hconn ν k Q x := by
  rfl

/-- Characterization of `IsMaximalTiling` in terms of local maximal vertices lying on `∂P`. -/
theorem isMaximalTiling_iff_isLocalMaxVertex_mem_boundary (P : Polycell D)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (k : ℕ) (Q : P.Tiling) :
    P.IsMaximalTiling hconn ν k Q ↔
      ∀ x : P.vertices, P.IsLocalMaxVertex hconn ν k Q x → x.1 ∈ P.boundaryVertices := by
  constructor
  · intro hmax x hloc
    by_contra hnb
    exact hmax x ((P.isFlippableVertex_def hconn ν k Q x).mpr ⟨hnb, hloc⟩)
  · intro h x hx
    obtain ⟨hnb, hloc⟩ := (P.isFlippableVertex_def hconn ν k Q x).mp hx
    exact hnb (h x hloc)

/-- A tiling is maximal if and only if it is a sink in the directed flip-accessibility graph
`A_P`. -/
theorem isMaximalTiling_iff_sink (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q : P.Tiling) :
    P.IsMaximalTiling hconn ν k Q ↔
      ∀ Q' : P.Tiling, ¬ (P.flipGraph hD hk hC hu hconn ν).Adj Q Q' := by
  constructor
  · intro hmax Q' hadj
    obtain ⟨x, hx, _⟩ := (P.flipGraph_adj hD hk hC hu hconn ν Q Q').mp hadj
    exact hmax x hx
  · intro hsink x hx
    exact hsink _ ((P.flipGraph_adj hD hk hC hu hconn ν Q _).mpr ⟨x, hx, rfl⟩)

/-- No further tiling is reachable by directed flips from a maximal tiling. -/
theorem eq_of_isMaximalTiling_of_flipLe (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q Q' : P.Tiling}
    (hmax : P.IsMaximalTiling hconn ν k Q) (hle : P.flipLe hD hk hC hu hconn ν Q Q') :
    Q' = Q := by
  rw [flipLe_def] at hle
  cases Relation.ReflTransGen.cases_head hle with
  | inl heq => exact heq.symm
  | inr hstep =>
    obtain ⟨Q₁, hadj, _⟩ := hstep
    exact False.elim ((P.isMaximalTiling_iff_sink hD hk hC hu hconn ν Q).mp hmax Q₁ hadj)

/-- Literal global-maximum condition from `potential1.tex:486-491`: every vertex achieving the
global maximum of `φ_Q` lies on `∂P`. -/
def IsLiteralMaximalTiling (P : Polycell D) (hconn : P.IsConnected) (ν : P.boundaryVertices)
    (k : ℕ) (Q : P.Tiling) : Prop :=
  ∀ x : P.vertices, (∀ y : P.vertices, P.heightFn hconn ν k Q y ≤ P.heightFn hconn ν k Q x) →
    x.1 ∈ P.boundaryVertices

/-- Definitional unfolding of `Polycell.IsLiteralMaximalTiling`. -/
lemma isLiteralMaximalTiling_def (P : Polycell D) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) (k : ℕ) (Q : P.Tiling) :
    P.IsLiteralMaximalTiling hconn ν k Q =
      ∀ x : P.vertices,
        (∀ y : P.vertices, P.heightFn hconn ν k Q y ≤ P.heightFn hconn ν k Q x) →
          x.1 ∈ P.boundaryVertices := by
  rfl

/-- Every maximal tiling (no interior local maximum) satisfies the literal global-maximum
condition. -/
theorem IsMaximalTiling.isLiteralMaximalTiling (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q : P.Tiling}
    (hmax : P.IsMaximalTiling hconn ν k Q) :
    P.IsLiteralMaximalTiling hconn ν k Q := by
  intro x hx
  have hloc : P.IsLocalMaxVertex hconn ν k Q x := by
    rw [isLocalMaxVertex_def]
    intro y hadj
    have hle := hx y
    have hne := P.heightFn_ne_of_adj hD hk hC hu hconn ν Q hadj
    omega
  exact (P.isMaximalTiling_iff_isLocalMaxVertex_mem_boundary hconn ν k Q).mp hmax x hloc

/-- The subtype `Tmax_P` of maximal tilings of `P` (`potential1.tex:492-493`). -/
abbrev Tmax (P : Polycell D) (hconn : P.IsConnected) (ν : P.boundaryVertices) (k : ℕ) :
    Type _ :=
  { Q : P.Tiling // P.IsMaximalTiling hconn ν k Q }

/-- **Lemma 3.1** (`lm:maxinboundary`, `potential1.tex:501-516`): every `k`-regular tilable
contractible polycell admits at least one maximal tiling. -/
theorem exists_maximalTiling (P : Polycell D) {k : ℕ} (hD : D.IsOriented) (hk : P.IsKRegular k)
    (hC : P.IsContractible) (hu : P.UniqueTileEdge) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) (htil : P.IsTilable) :
    ∃ Q : P.Tiling, P.IsMaximalTiling hconn ν k Q := by
  classical
  let _ : Fintype P.Tiling := P.fintypeTiling
  have : Nonempty P.Tiling := (P.isTilable_def).mp htil
  obtain ⟨Q, _, hQmin⟩ := Finset.exists_min_image Finset.univ (P.heightSum hconn ν k)
    Finset.univ_nonempty
  refine ⟨Q, fun x hx ↦ ?_⟩
  let Q' := P.flipTiling hD hk hC hu hconn ν Q x hx
  have hmin := hQmin Q' (Finset.mem_univ Q')
  have hdec := P.heightSum_flipTiling hD hk hC hu hconn ν Q x hx
  have h3 := three_le_k_of_boundaryVertex hD hk ν
  dsimp only [Q'] at hmin
  omega

/-- Existence of a tiling satisfying the literal global-maximum definition. -/
theorem exists_literalMaximalTiling (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (htil : P.IsTilable) :
    ∃ Q : P.Tiling, P.IsLiteralMaximalTiling hconn ν k Q := by
  obtain ⟨Q, hmax⟩ := P.exists_maximalTiling hD hk hC hu hconn ν htil
  exact ⟨Q, hmax.isLiteralMaximalTiling P hD hk hC hu hconn ν⟩

/-! ### Diamond property and Lemma 3.2 -/

/-- Two distinct local maximal vertices of a tiling cannot be adjacent in `P.undirectedGraph`. -/
theorem not_adj_of_isLocalMaxVertex (P : Polycell D) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) (k : ℕ) (Q : P.Tiling) {x₁ x₂ : P.vertices}
    (hx₁ : P.IsLocalMaxVertex hconn ν k Q x₁) (hx₂ : P.IsLocalMaxVertex hconn ν k Q x₂) :
    ¬ P.undirectedGraph.Adj x₁ x₂ := by
  rw [isLocalMaxVertex_def] at hx₁ hx₂
  intro hadj
  have h1 := hx₁ x₂ hadj
  have h2 := hx₂ x₁ hadj.symm
  omega

/-- Flipping around `x₁` preserves flippability of any other flippable vertex `x₂ ≠ x₁`. -/
theorem isFlippableVertex_flipTiling_of_ne (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q : P.Tiling) {x₁ x₂ : P.vertices}
    (hx₁ : P.IsFlippableVertex hconn ν k Q x₁) (hx₂ : P.IsFlippableVertex hconn ν k Q x₂)
    (hne : x₁ ≠ x₂) :
    P.IsFlippableVertex hconn ν k (P.flipTiling hD hk hC hu hconn ν Q x₁ hx₁) x₂ := by
  obtain ⟨hx₂_nb, hx₂_loc⟩ := (P.isFlippableVertex_def hconn ν k Q x₂).mp hx₂
  rw [isLocalMaxVertex_def] at hx₂_loc
  rw [isFlippableVertex_def, isLocalMaxVertex_def]
  refine ⟨hx₂_nb, fun y hadj ↦ ?_⟩
  rw [P.heightFn_flipTiling hD hk hC hu hconn ν Q x₁ hx₁ x₂,
    P.heightFn_flipTiling hD hk hC hu hconn ν Q x₁ hx₁ y]
  have hx21 : x₂ ≠ x₁ := hne.symm
  simp only [hx21, ↓reduceIte]
  have hlt := hx₂_loc y hadj
  have h3 := three_le_k_of_boundaryVertex hD hk ν
  split_ifs <;> omega

/-- Strong diamond property for flips (`potential1.tex:533-537`): two distinct flippable vertices
`x₁ ≠ x₂` of `Q` are non-adjacent, remain flippable after flipping the other, and yield the
exact same tiling regardless of flip order. -/
theorem flip_diamond (P : Polycell D) {k : ℕ} (hD : D.IsOriented) (hk : P.IsKRegular k)
    (hC : P.IsContractible) (hu : P.UniqueTileEdge) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) (Q : P.Tiling) {x₁ x₂ : P.vertices}
    (hx₁ : P.IsFlippableVertex hconn ν k Q x₁) (hx₂ : P.IsFlippableVertex hconn ν k Q x₂)
    (hne : x₁ ≠ x₂) :
    ¬ P.undirectedGraph.Adj x₁ x₂ ∧
      ∃ (hx₂' : P.IsFlippableVertex hconn ν k (P.flipTiling hD hk hC hu hconn ν Q x₁ hx₁) x₂)
        (hx₁' : P.IsFlippableVertex hconn ν k (P.flipTiling hD hk hC hu hconn ν Q x₂ hx₂) x₁),
        P.flipTiling hD hk hC hu hconn ν (P.flipTiling hD hk hC hu hconn ν Q x₁ hx₁) x₂ hx₂' =
          P.flipTiling hD hk hC hu hconn ν (P.flipTiling hD hk hC hu hconn ν Q x₂ hx₂) x₁ hx₁' := by
  have hx₁_loc := ((P.isFlippableVertex_def hconn ν k Q x₁).mp hx₁).2
  have hx₂_loc := ((P.isFlippableVertex_def hconn ν k Q x₂).mp hx₂).2
  refine ⟨P.not_adj_of_isLocalMaxVertex hconn ν k Q hx₁_loc hx₂_loc, ?_⟩
  have hx₂' := P.isFlippableVertex_flipTiling_of_ne hD hk hC hu hconn ν Q hx₁ hx₂ hne
  have hx₁' := P.isFlippableVertex_flipTiling_of_ne hD hk hC hu hconn ν Q hx₂ hx₁ hne.symm
  refine ⟨hx₂', hx₁', ?_⟩
  apply P.heightFn_injective hD hk hC hu hconn ν
  funext v
  rw [P.heightFn_flipTiling hD hk hC hu hconn ν _ x₂ hx₂' v,
    P.heightFn_flipTiling hD hk hC hu hconn ν _ x₁ hx₁' v,
    P.heightFn_flipTiling hD hk hC hu hconn ν Q x₁ hx₁ v,
    P.heightFn_flipTiling hD hk hC hu hconn ν Q x₂ hx₂ v]
  by_cases hv1 : v = x₁
  · subst hv1
    simp only [↓reduceIte, hne]
  · by_cases hv2 : v = x₂
    · subst hv2
      have hne' : v ≠ x₁ := hne.symm
      simp only [↓reduceIte, hne']
    · simp only [hv1, hv2, ↓reduceIte]

private lemma flipGraph_diamond_reflGen (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q Q₁ Q₂ : P.Tiling}
    (h1 : (P.flipGraph hD hk hC hu hconn ν).Adj Q Q₁)
    (h2 : (P.flipGraph hD hk hC hu hconn ν).Adj Q Q₂) :
    ∃ Q₃ : P.Tiling,
      Relation.ReflGen (P.flipGraph hD hk hC hu hconn ν).Adj Q₁ Q₃ ∧
      Relation.ReflGen (P.flipGraph hD hk hC hu hconn ν).Adj Q₂ Q₃ := by
  obtain ⟨x₁, hx₁, rfl⟩ := (P.flipGraph_adj hD hk hC hu hconn ν Q Q₁).mp h1
  obtain ⟨x₂, hx₂, rfl⟩ := (P.flipGraph_adj hD hk hC hu hconn ν Q Q₂).mp h2
  by_cases heq : x₁ = x₂
  · subst heq
    exact ⟨_, Relation.ReflGen.refl, Relation.ReflGen.refl⟩
  · obtain ⟨_, hx₂', hx₁', hcomm⟩ := P.flip_diamond hD hk hC hu hconn ν Q hx₁ hx₂ heq
    let Q₃ := P.flipTiling hD hk hC hu hconn ν
      (P.flipTiling hD hk hC hu hconn ν Q x₁ hx₁) x₂ hx₂'
    refine ⟨Q₃, Relation.ReflGen.single ?_, Relation.ReflGen.single ?_⟩
    · exact (P.flipGraph_adj hD hk hC hu hconn ν _ Q₃).mpr ⟨x₂, hx₂', rfl⟩
    · exact (P.flipGraph_adj hD hk hC hu hconn ν _ Q₃).mpr ⟨x₁, hx₁', hcomm⟩

private lemma flipLe_diamond_step (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q Q₁ Q₂ : P.Tiling}
    (h1 : (P.flipGraph hD hk hC hu hconn ν).Adj Q Q₁)
    (h2 : P.flipLe hD hk hC hu hconn ν Q Q₂) :
    ∃ Q₃ : P.Tiling,
      P.flipLe hD hk hC hu hconn ν Q₁ Q₃ ∧
      Relation.ReflGen (P.flipGraph hD hk hC hu hconn ν).Adj Q₂ Q₃ := by
  rw [flipLe_def] at h2
  simp_rw [flipLe_def]
  induction h2 with
  | refl => exact ⟨Q₁, Relation.ReflTransGen.refl, Relation.ReflGen.single h1⟩
  | @tail a b _ ha_b ih =>
    obtain ⟨c, hQ1_c, ha_c⟩ := ih
    cases ha_c with
    | refl =>
      exact ⟨b, Relation.ReflTransGen.tail hQ1_c ha_b, Relation.ReflGen.refl⟩
    | single hac =>
      obtain ⟨Q₃, hc_Q3, hb_Q3⟩ := P.flipGraph_diamond_reflGen hD hk hC hu hconn ν hac ha_b
      exact ⟨Q₃, Relation.ReflTransGen.trans hQ1_c hc_Q3.to_reflTransGen, hb_Q3⟩

/-- Full confluence of directed flip reachability (`flipLe`). -/
theorem flipLe_confluence (P : Polycell D) {k : ℕ} (hD : D.IsOriented) (hk : P.IsKRegular k)
    (hC : P.IsContractible) (hu : P.UniqueTileEdge) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) {Q Q₁ Q₂ : P.Tiling}
    (h1 : P.flipLe hD hk hC hu hconn ν Q Q₁) (h2 : P.flipLe hD hk hC hu hconn ν Q Q₂) :
    ∃ Q₃ : P.Tiling,
      P.flipLe hD hk hC hu hconn ν Q₁ Q₃ ∧ P.flipLe hD hk hC hu hconn ν Q₂ Q₃ := by
  rw [flipLe_def] at h1
  induction h1 with
  | refl =>
    exact ⟨Q₂, h2, (P.flipLe_def hD hk hC hu hconn ν Q₂ Q₂).mpr Relation.ReflTransGen.refl⟩
  | @tail a b _ ha_b ih =>
    obtain ⟨c, ha_c, hQ2_c⟩ := ih
    obtain ⟨Q₃, hb_Q3, hc_Q3⟩ := P.flipLe_diamond_step hD hk hC hu hconn ν ha_b ha_c
    refine ⟨Q₃, hb_Q3, (P.flipLe_def hD hk hC hu hconn ν Q₂ Q₃).mpr ?_⟩
    exact Relation.ReflTransGen.trans ((P.flipLe_def hD hk hC hu hconn ν Q₂ c).mp hQ2_c)
      hc_Q3.to_reflTransGen

private lemma exists_tmax_reachable (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q : P.Tiling) :
    ∃ Qm : P.Tiling, P.IsMaximalTiling hconn ν k Qm ∧ P.flipLe hD hk hC hu hconn ν Q Qm := by
  classical
  let _ : Fintype P.Tiling := P.fintypeTiling
  have : Nonempty P.Tiling := ⟨Q⟩
  obtain ⟨Qmin, _, hQmin⟩ := Finset.exists_min_image Finset.univ (P.heightSum hconn ν k)
    Finset.univ_nonempty
  let m : ℤ := P.heightSum hconn ν k Qmin
  suffices h : ∀ n : ℕ, ∀ R : P.Tiling, (P.heightSum hconn ν k R - m).toNat ≤ n →
      ∃ Qm : P.Tiling, P.IsMaximalTiling hconn ν k Qm ∧ P.flipLe hD hk hC hu hconn ν R Qm by
    exact h (P.heightSum hconn ν k Q - m).toNat Q le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R hn
    by_cases hmax : P.IsMaximalTiling hconn ν k R
    · exact ⟨R, hmax, (P.flipLe_def hD hk hC hu hconn ν R R).mpr Relation.ReflTransGen.refl⟩
    · rw [isMaximalTiling_def] at hmax
      push Not at hmax
      obtain ⟨x, hx⟩ := hmax
      let R' := P.flipTiling hD hk hC hu hconn ν R x hx
      have hadj : (P.flipGraph hD hk hC hu hconn ν).Adj R R' :=
        (P.flipGraph_adj hD hk hC hu hconn ν R R').mpr ⟨x, hx, rfl⟩
      have hlt : P.heightSum hconn ν k R' < P.heightSum hconn ν k R :=
        P.heightSum_lt_of_flipGraph_adj hD hk hC hu hconn ν hadj
      have hmR' : m ≤ P.heightSum hconn ν k R' := hQmin R' (Finset.mem_univ R')
      have hnat : (P.heightSum hconn ν k R' - m).toNat < n := by omega
      obtain ⟨Qm, hQm_max, hQm_le⟩ := ih _ hnat R' le_rfl
      refine ⟨Qm, hQm_max, (P.flipLe_def hD hk hC hu hconn ν R Qm).mpr ?_⟩
      exact Relation.ReflTransGen.head hadj ((P.flipLe_def hD hk hC hu hconn ν R' Qm).mp hQm_le)

/-- **Lemma 3.2** (`lm:reach`, `potential1.tex:518-538`): from every tiling `Q`, there exists a
unique maximal tiling `Qm ∈ Tmax_P` reachable from `Q` by directed flips. -/
theorem existsUnique_tmax_reachable (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q : P.Tiling) :
    ∃! Qm : P.Tiling, P.IsMaximalTiling hconn ν k Qm ∧ P.flipLe hD hk hC hu hconn ν Q Qm := by
  obtain ⟨Qm, hmax, hle⟩ := P.exists_tmax_reachable hD hk hC hu hconn ν Q
  refine ⟨Qm, ⟨hmax, hle⟩, ?_⟩
  intro Qm' ⟨hmax', hle'⟩
  obtain ⟨Q₃, h1, h2⟩ := P.flipLe_confluence hD hk hC hu hconn ν hle hle'
  have h1eq := P.eq_of_isMaximalTiling_of_flipLe hD hk hC hu hconn ν hmax h1
  have h2eq := P.eq_of_isMaximalTiling_of_flipLe hD hk hC hu hconn ν hmax' h2
  exact h2eq.symm.trans h1eq

/-- The unique maximal tiling in `Tmax_P` reachable from `Q` by directed flips. -/
noncomputable def maximalRepresentative (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q : P.Tiling) : P.Tmax hconn ν k :=
  ⟨Classical.choose (P.existsUnique_tmax_reachable hD hk hC hu hconn ν Q).exists,
   (Classical.choose_spec (P.existsUnique_tmax_reachable hD hk hC hu hconn ν Q).exists).1⟩

/-- `maximalRepresentative` is a maximal tiling reachable from `Q` via `flipLe`. -/
theorem maximalRepresentative_spec (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q : P.Tiling) :
    P.IsMaximalTiling hconn ν k (P.maximalRepresentative hD hk hC hu hconn ν Q).1 ∧
      P.flipLe hD hk hC hu hconn ν Q (P.maximalRepresentative hD hk hC hu hconn ν Q).1 :=
  Classical.choose_spec (P.existsUnique_tmax_reachable hD hk hC hu hconn ν Q).exists

/-- Uniqueness characterization of `maximalRepresentative`. -/
theorem maximalRepresentative_eq (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q Qm : P.Tiling}
    (hmax : P.IsMaximalTiling hconn ν k Qm) (hle : P.flipLe hD hk hC hu hconn ν Q Qm) :
    P.maximalRepresentative hD hk hC hu hconn ν Q = ⟨Qm, hmax⟩ := by
  apply Subtype.ext
  exact (P.existsUnique_tmax_reachable hD hk hC hu hconn ν Q).unique
    (P.maximalRepresentative_spec hD hk hC hu hconn ν Q) ⟨hmax, hle⟩

/-- Any maximal tiling is its own `maximalRepresentative`. -/
@[simp] theorem maximalRepresentative_self (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Qm : P.Tmax hconn ν k) :
    P.maximalRepresentative hD hk hC hu hconn ν Qm.1 = Qm :=
  P.maximalRepresentative_eq hD hk hC hu hconn ν Qm.2
    ((P.flipLe_def hD hk hC hu hconn ν Qm.1 Qm.1).mpr Relation.ReflTransGen.refl)

/-- Directed flip reachability preserves `maximalRepresentative`. -/
theorem maximalRepresentative_eq_of_flipLe (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q₁ Q₂ : P.Tiling}
    (hle : P.flipLe hD hk hC hu hconn ν Q₁ Q₂) :
    P.maximalRepresentative hD hk hC hu hconn ν Q₁ =
      P.maximalRepresentative hD hk hC hu hconn ν Q₂ := by
  have hspec := P.maximalRepresentative_spec hD hk hC hu hconn ν Q₂
  rw [flipLe_def] at hle
  exact P.maximalRepresentative_eq hD hk hC hu hconn ν hspec.1
    ((P.flipLe_def hD hk hC hu hconn ν Q₁ _).mpr
      (Relation.ReflTransGen.trans hle ((P.flipLe_def hD hk hC hu hconn ν Q₂ _).mp hspec.2)))

/-- Tilings in the same connected component of `Ā_P` have the same `maximalRepresentative`. -/
theorem maximalRepresentative_eq_of_reachable (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q₁ Q₂ : P.Tiling}
    (hreach : (P.undirectedFlipGraph hD hk hC hu hconn ν).Reachable Q₁ Q₂) :
    P.maximalRepresentative hD hk hC hu hconn ν Q₁ =
      P.maximalRepresentative hD hk hC hu hconn ν Q₂ := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => rfl
  | @cons a b _ hadj _ ih =>
    rw [← ih]
    rcases hadj.2 with h | h
    · exact P.maximalRepresentative_eq_of_flipLe hD hk hC hu hconn ν
        ((P.flipLe_def hD hk hC hu hconn ν a b).mpr (Relation.ReflTransGen.single h))
    · exact (P.maximalRepresentative_eq_of_flipLe hD hk hC hu hconn ν
        ((P.flipLe_def hD hk hC hu hconn ν b a).mpr (Relation.ReflTransGen.single h))).symm

/-! ### Lemma 3.3, Theorem 3.4, and Corollary 3.5 -/

/-- **Key comparison lemma for Lemma 3.3**: if `Q₁ ∈ Tmax_P` and `Q₂` is any tiling agreeing
with `Q₁` on `∂P`, then `φ_{Q₁}(v) ≤ φ_{Q₂}(v)` at every vertex `v`. -/
theorem heightFn_le_of_isMaximalTiling_of_boundary_eq (P : Polycell D) {k : ℕ}
    (hD : D.IsOriented) (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q₁ Q₂ : P.Tiling}
    (hmax : P.IsMaximalTiling hconn ν k Q₁)
    (hb : ∀ b : P.boundaryVertices,
      P.heightFn hconn ν k Q₁ (P.boundaryToVertex b) =
        P.heightFn hconn ν k Q₂ (P.boundaryToVertex b))
    (v : P.vertices) :
    P.heightFn hconn ν k Q₁ v ≤ P.heightFn hconn ν k Q₂ v := by
  by_contra hlt
  push Not at hlt
  let S : Finset P.vertices :=
    Finset.univ.filter fun u ↦ P.heightFn hconn ν k Q₂ u < P.heightFn hconn ν k Q₁ u
  have hS : S.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩⟩
  obtain ⟨u, huS, huMax⟩ := Finset.exists_max_image S (P.heightFn hconn ν k Q₁) hS
  have hu_lt : P.heightFn hconn ν k Q₂ u < P.heightFn hconn ν k Q₁ u :=
    (Finset.mem_filter.mp huS).2
  have hu_nb : u.1 ∉ P.boundaryVertices := by
    intro huB
    have heq := hb ⟨u.1, huB⟩
    have hsub : P.boundaryToVertex ⟨u.1, huB⟩ = u :=
      Subtype.ext (P.boundaryToVertex_val ⟨u.1, huB⟩)
    rw [hsub] at heq
    omega
  have hnotloc : ¬ P.IsLocalMaxVertex hconn ν k Q₁ u :=
    fun hloc ↦ hmax u ((P.isFlippableVertex_def hconn ν k Q₁ u).mpr ⟨hu_nb, hloc⟩)
  rw [isLocalMaxVertex_def] at hnotloc
  push Not at hnotloc
  obtain ⟨w, hadj, hw_ge⟩ := hnotloc
  have hne := P.heightFn_ne_of_adj hD hk hC hu hconn ν Q₁ hadj
  have hw_gt : P.heightFn hconn ν k Q₁ u < P.heightFn hconn ν k Q₁ w :=
    lt_of_le_of_ne hw_ge hne
  have hw_nS : w ∉ S := fun hwS ↦ by
    have hle := huMax w hwS
    omega
  have hw_le : P.heightFn hconn ν k Q₁ w ≤ P.heightFn hconn ν k Q₂ w := by
    by_contra hcon
    push Not at hcon
    exact hw_nS (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hcon⟩)
  rcases ((P.undirectedGraph_adj u w).mp hadj).2 with huw | hwu
  · have he₂ := P.heightFn_edge hD hk hC hu hconn ν Q₂ huw
    rcases P.tilingFlow_mem_values k Q₂ huw with hval | hval <;> (dsimp only at hval; omega)
  · have he₁ := P.heightFn_edge hD hk hC hu hconn ν Q₁ hwu
    have he₂ := P.heightFn_edge hD hk hC hu hconn ν Q₂ hwu
    rcases P.tilingFlow_mem_values k Q₁ hwu with h1 | h1 <;>
      rcases P.tilingFlow_mem_values k Q₂ hwu with h2 | h2 <;>
      (dsimp only at h1 h2; omega)

/-- **Lemma 3.3** (`lm:phi->tiling`, `potential1.tex:540-555`): a maximal tiling is uniquely
determined by the values of its height function on `∂P`. -/
theorem tmax_eq_of_boundary_height_eq (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q₁ Q₂ : P.Tiling}
    (hmax₁ : P.IsMaximalTiling hconn ν k Q₁) (hmax₂ : P.IsMaximalTiling hconn ν k Q₂)
    (hb : ∀ b : P.boundaryVertices,
      P.heightFn hconn ν k Q₁ (P.boundaryToVertex b) =
        P.heightFn hconn ν k Q₂ (P.boundaryToVertex b)) :
    Q₁ = Q₂ := by
  apply P.heightFn_injective hD hk hC hu hconn ν
  funext v
  exact le_antisymm
    (P.heightFn_le_of_isMaximalTiling_of_boundary_eq hD hk hC hu hconn ν hmax₁ hb v)
    (P.heightFn_le_of_isMaximalTiling_of_boundary_eq hD hk hC hu hconn ν hmax₂
      (fun b ↦ (hb b).symm) v)

/-- Two tilings lie in the same connected component of `Ā_P` if and only if their height functions
agree on `∂P`. -/
theorem reachable_iff_boundary_height_eq (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q₁ Q₂ : P.Tiling) :
    (P.undirectedFlipGraph hD hk hC hu hconn ν).Reachable Q₁ Q₂ ↔
      ∀ b : P.boundaryVertices,
        P.heightFn hconn ν k Q₁ (P.boundaryToVertex b) =
          P.heightFn hconn ν k Q₂ (P.boundaryToVertex b) := by
  constructor
  · exact fun hreach b ↦ P.heightFn_boundary_eq_of_reachable hD hk hC hu hconn ν hreach b
  · intro hb
    have hs₁ := P.maximalRepresentative_spec hD hk hC hu hconn ν Q₁
    have hs₂ := P.maximalRepresentative_spec hD hk hC hu hconn ν Q₂
    have hbeq : ∀ b : P.boundaryVertices,
        P.heightFn hconn ν k (P.maximalRepresentative hD hk hC hu hconn ν Q₁).1
          (P.boundaryToVertex b) =
        P.heightFn hconn ν k (P.maximalRepresentative hD hk hC hu hconn ν Q₂).1
          (P.boundaryToVertex b) := by
      intro b
      rw [P.heightFn_boundary_eq_of_flipLe hD hk hC hu hconn ν hs₁.2 b,
        P.heightFn_boundary_eq_of_flipLe hD hk hC hu hconn ν hs₂.2 b, hb b]
    have hmeq : (P.maximalRepresentative hD hk hC hu hconn ν Q₁).1 =
        (P.maximalRepresentative hD hk hC hu hconn ν Q₂).1 :=
      P.tmax_eq_of_boundary_height_eq hD hk hC hu hconn ν hs₁.1 hs₂.1 hbeq
    have hr₁ := P.reachable_of_flipLe hD hk hC hu hconn ν hs₁.2
    have hr₂ := P.reachable_of_flipLe hD hk hC hu hconn ν hs₂.2
    rw [hmeq] at hr₁
    exact hr₁.trans hr₂.symm

/-- **Theorem 3.4** (`th:zz`, `potential1.tex:557-564`): explicit bijection between the
connected components of `Ā_P` and `Tmax_P`. -/
noncomputable def connectedComponentEquivTmax (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) :
    (P.undirectedFlipGraph hD hk hC hu hconn ν).ConnectedComponent ≃ P.Tmax hconn ν k where
  toFun := Quot.lift (P.maximalRepresentative hD hk hC hu hconn ν)
    (fun _ _ h ↦ P.maximalRepresentative_eq_of_reachable hD hk hC hu hconn ν h)
  invFun Qm := (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Qm.1
  left_inv c := by
    refine SimpleGraph.ConnectedComponent.ind (fun Q ↦ ?_) c
    change (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk
        (P.maximalRepresentative hD hk hC hu hconn ν Q).1 =
      (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Q
    exact (SimpleGraph.ConnectedComponent.eq).mpr
      (P.reachable_of_flipLe hD hk hC hu hconn ν
        (P.maximalRepresentative_spec hD hk hC hu hconn ν Q).2).symm
  right_inv Qm := by
    change P.maximalRepresentative hD hk hC hu hconn ν Qm.1 = Qm
    exact P.maximalRepresentative_self hD hk hC hu hconn ν Qm

/-- **Theorem 3.4** (`th:zz`, cardinality form): the number of connected components of `Ā_P`
equals the cardinality of `Tmax_P`. -/
theorem card_connectedComponents_eq_card_tmax (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) :
    Nat.card (P.undirectedFlipGraph hD hk hC hu hconn ν).ConnectedComponent =
      Nat.card (P.Tmax hconn ν k) :=
  Nat.card_congr (P.connectedComponentEquivTmax hD hk hC hu hconn ν)

/-- `Fintype.card` version of Theorem 3.4 when `Fintype` instances are supplied. -/
theorem fintypeCard_connectedComponents_eq_card_tmax (P : Polycell D) {k : ℕ}
    (hD : D.IsOriented) (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices)
    [Fintype (P.undirectedFlipGraph hD hk hC hu hconn ν).ConnectedComponent]
    [Fintype (P.Tmax hconn ν k)] :
    Fintype.card (P.undirectedFlipGraph hD hk hC hu hconn ν).ConnectedComponent =
      Fintype.card (P.Tmax hconn ν k) :=
  Fintype.card_congr (P.connectedComponentEquivTmax hD hk hC hu hconn ν)

/-- For a full polycell, `Tmax_P` has at most one element. -/
theorem subsingleton_tmax_of_isFull (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (hfull : P.IsFull) (ν : P.boundaryVertices) :
    Subsingleton (P.Tmax hconn ν k) := by
  refine ⟨fun Q₁ Q₂ ↦ Subtype.ext ?_⟩
  exact P.tmax_eq_of_boundary_height_eq hD hk hC hu hconn ν Q₁.2 Q₂.2
    (P.heightFn_boundary_eq_of_isFull hD hk hC hu hconn hfull ν Q₁.1 Q₂.1)

/-- **Corollary 3.5** (`potential1.tex:573-585`, existential uniqueness): a full `k`-regular
contractible tilable polycell has a unique maximal tiling. -/
theorem existsUnique_maximalTiling_of_isFull (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (hfull : P.IsFull) (ν : P.boundaryVertices) (htil : P.IsTilable) :
    ∃! Q : P.Tiling, P.IsMaximalTiling hconn ν k Q := by
  obtain ⟨Q, hmax⟩ := P.exists_maximalTiling hD hk hC hu hconn ν htil
  refine ⟨Q, hmax, fun Q' hmax' ↦ ?_⟩
  exact P.tmax_eq_of_boundary_height_eq hD hk hC hu hconn ν hmax' hmax
    (P.heightFn_boundary_eq_of_isFull hD hk hC hu hconn hfull ν Q' Q)

/-- **Corollary 3.5** (`potential1.tex:573-585`): `Tmax_P` is `Unique` when `P` is full and
tilable. -/
@[instance_reducible]
noncomputable def unique_tmax_of_isFull (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (hfull : P.IsFull) (ν : P.boundaryVertices) (htil : P.IsTilable) :
    Unique (P.Tmax hconn ν k) :=
  @Unique.mk' (P.Tmax hconn ν k)
    ⟨⟨Classical.choose (P.exists_maximalTiling hD hk hC hu hconn ν htil),
      Classical.choose_spec (P.exists_maximalTiling hD hk hC hu hconn ν htil)⟩⟩
    (P.subsingleton_tmax_of_isFull hD hk hC hu hconn hfull ν)

/-- **Corollary 3.5** (`potential1.tex:573-585`): the undirected flip-accessibility graph `Ā_P`
of a full `k`-regular contractible tilable polycell is connected. -/
theorem connected_undirectedFlipGraph_of_isFull (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (hfull : P.IsFull) (ν : P.boundaryVertices) (htil : P.IsTilable) :
    (P.undirectedFlipGraph hD hk hC hu hconn ν).Connected := by
  have : Nonempty P.Tiling := (P.isTilable_def).mp htil
  refine SimpleGraph.Connected.mk fun Q₁ Q₂ ↦ ?_
  exact (P.reachable_iff_boundary_height_eq hD hk hC hu hconn ν Q₁ Q₂).mpr
    (P.heightFn_boundary_eq_of_isFull hD hk hC hu hconn hfull ν Q₁ Q₂)

/-! ### Algorithm 1: boundary-peeling computation of the maximal tiling -/

/-- Boundary height function determined purely by `∂P` for a full polycell, independent of any
tiling (`potential1.tex:587-595`). -/
noncomputable def boundaryHeight (P : Polycell D) (hfull : P.IsFull) (ν : P.boundaryVertices)
    (b : P.boundaryVertices) : ℤ :=
  P.boundaryFlux (fun _ _ ↦ 1) (hfull.connected ν b).some

/-- Definitional unfolding of `Polycell.boundaryHeight`. -/
lemma boundaryHeight_def (P : Polycell D) (hfull : P.IsFull) (ν : P.boundaryVertices)
    (b : P.boundaryVertices) :
    P.boundaryHeight hfull ν b = P.boundaryFlux (fun _ _ ↦ 1) (hfull.connected ν b).some := by
  rfl

private lemma boundaryFlux_tilingFlow_eq_ones (P : Polycell D) (k : ℕ) (Q : P.Tiling)
    (hD : D.IsOriented) :
    ∀ {u v : P.boundaryVertices} (p : P.boundaryGraph.Walk u v),
      P.boundaryFlux (P.tilingFlow k Q) p = P.boundaryFlux (fun _ _ ↦ 1) p := by
  intro u v p
  induction p with
  | nil => rw [boundaryFlux_def, boundaryFlux_def, walkFlux_nil, walkFlux_nil]
  | @cons x y z h q ih =>
    rw [boundaryFlux_def] at ih
    rw [boundaryFlux_def, boundaryFlux_def, walkFlux_cons, walkFlux_cons, ih, boundaryFlux_def]
    rcases ((P.boundaryGraph_adj x y).mp h).2 with hxy | hyx
    · have hxy' : P.boundaryDigraph.Adj x y := (P.boundaryDigraph_adj x y).mpr hxy
      rw [arcFlux_of_adj _ hxy', arcFlux_of_adj _ hxy', P.tilingFlow_of_mem_boundary k Q hxy]
    · have hyx' : P.boundaryDigraph.Adj y x := (P.boundaryDigraph_adj y x).mpr hyx
      have hnxy' : ¬ P.boundaryDigraph.Adj x y := (P.boundaryDigraph_isOriented hD) hyx'
      rw [arcFlux_of_not_adj _ hnxy', arcFlux_of_not_adj _ hnxy',
        P.tilingFlow_of_mem_boundary k Q hyx]

/-- For a full `k`-regular contractible polycell, `boundaryHeight` agrees with `heightFn` of
every tiling on `∂P`. -/
theorem boundaryHeight_eq_heightFn (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (hfull : P.IsFull) (ν : P.boundaryVertices)
    (Q : P.Tiling) (b : P.boundaryVertices) :
    P.boundaryHeight hfull ν b = P.heightFn hconn ν k Q (P.boundaryToVertex b) := by
  let p := (hfull.connected ν b).some
  let p' : P.undirectedGraph.Walk (P.boundaryToVertex ν) (P.boundaryToVertex b) :=
    (p.map P.boundaryGraphHom).copy (P.boundaryGraphHom_apply ν) (P.boundaryGraphHom_apply b)
  rw [heightFn_def, P.potential_eq_flux hD hconn ν (P.tilingFlow_isTension hk hC hu Q) p']
  have hcopy : P.flux (P.tilingFlow k Q) p' = P.boundaryFlux (P.tilingFlow k Q) p := by
    dsimp [p']
    rw [flux_def, walkFlux_copy, ← flux_def, P.flux_map_boundaryGraphHom hD]
  rw [hcopy, P.boundaryFlux_tilingFlow_eq_ones k Q hD p, boundaryHeight_def]

/-- Height of vertex `u` obtained by walking forward along circuit `c` from `v` (with height `hv`)
using edge tensions `tens`. -/
def circuitWalkHeight (c : DirectedCircuit D) (tens : V × V → ℤ) (v : V) (hv : ℤ)
    (u : V) : ℤ :=
  let i₀ := c.verts.idxOf v
  let i₁ := c.verts.idxOf u
  let n := c.verts.length
  let steps := if i₀ ≤ i₁ then i₁ - i₀ else n + i₁ - i₀
  hv + ∑ r ∈ Finset.range steps,
    tens (c.verts[(i₀ + r) % n]'(Nat.mod_lt _ c.length_pos),
      c.verts[(i₀ + r + 1) % n]'(Nat.mod_lt _ c.length_pos))

/-- Definitional unfolding of `circuitWalkHeight`. -/
lemma circuitWalkHeight_def (c : DirectedCircuit D) (tens : V × V → ℤ) (v : V) (hv : ℤ)
    (u : V) :
    circuitWalkHeight c tens v hv u =
      let i₀ := c.verts.idxOf v
      let i₁ := c.verts.idxOf u
      let n := c.verts.length
      let steps := if i₀ ≤ i₁ then i₁ - i₀ else n + i₁ - i₀
      hv + ∑ r ∈ Finset.range steps,
        tens (c.verts[(i₀ + r) % n]'(Nat.mod_lt _ c.length_pos),
          c.verts[(i₀ + r + 1) % n]'(Nat.mod_lt _ c.length_pos)) := by
  rfl

private lemma circuitWalkHeight_eq_of_gradient (c : DirectedCircuit D) (tens : V × V → ℤ)
    (φ : V → ℤ) (hgrad : ∀ e ∈ c.edges, tens e = φ e.2 - φ e.1)
    {v u : V} (hv_in : v ∈ c.vertices) (hu_in : u ∈ c.vertices) {hv : ℤ} (hv_eq : hv = φ v) :
    circuitWalkHeight c tens v hv u = φ u := by
  rw [circuitWalkHeight_def]
  dsimp only
  set i₀ := c.verts.idxOf v
  set i₁ := c.verts.idxOf u
  set n := c.verts.length
  set steps := if i₀ ≤ i₁ then i₁ - i₀ else n + i₁ - i₀
  have hv_mem : v ∈ c.verts := (c.mem_vertices_iff).mp hv_in
  have hu_mem : u ∈ c.verts := (c.mem_vertices_iff).mp hu_in
  have hi₀ : i₀ < n := List.idxOf_lt_length_of_mem hv_mem
  have hi₁ : i₁ < n := List.idxOf_lt_length_of_mem hu_mem
  have hget₀ : c.verts[i₀]'hi₀ = v := List.getElem_idxOf hi₀
  have hget₁ : c.verts[i₁]'hi₁ = u := List.getElem_idxOf hi₁
  let g : ℕ → ℤ := fun r ↦ φ (c.verts[(i₀ + r) % n]'(Nat.mod_lt _ c.length_pos))
  have hsum : ∑ r ∈ Finset.range steps,
      tens (c.verts[(i₀ + r) % n]'(Nat.mod_lt _ c.length_pos),
        c.verts[(i₀ + r + 1) % n]'(Nat.mod_lt _ c.length_pos)) =
      ∑ r ∈ Finset.range steps, (g (r + 1) - g r) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let idx : Fin n := ⟨(i₀ + r) % n, Nat.mod_lt _ c.length_pos⟩
    have hmod : (idx.1 + 1) % c.verts.length = (i₀ + r + 1) % n := by
      dsimp [idx]
      rw [Nat.add_mod ((i₀ + r) % n) 1 n, Nat.mod_mod, ← Nat.add_mod]
    have he : (c.verts[idx], c.verts[(i₀ + r + 1) % n]'(Nat.mod_lt _ c.length_pos)) ∈
        c.edges := by
      refine (c.mem_edges_iff).mpr ⟨idx, ?_⟩
      simp only [hmod]
    exact hgrad _ he
  rw [hsum, Finset.sum_range_sub g steps]
  have hg0 : g 0 = φ v := by
    dsimp [g]
    have h0 : i₀ % n = i₀ := Nat.mod_eq_of_lt hi₀
    rw [← hget₀]
    simp only [h0]
  have hgs : g steps = φ u := by
    dsimp [g]
    have hs : (i₀ + steps) % n = i₁ := by
      dsimp [steps]
      split_ifs with hle
      · have heq : i₀ + (i₁ - i₀) = i₁ := by omega
        rw [heq, Nat.mod_eq_of_lt hi₁]
      · have heq : i₀ + (n + i₁ - i₀) = n + i₁ := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hi₁]
    rw [← hget₁]
    simp only [hs]
  rw [hg0, hgs, hv_eq]
  ring

/-- State maintained by the boundary-peeling algorithm (`algo_tiling`, `potential1.tex:611-653`). -/
structure PeelState (D : Digraph V) where
  /-- Remaining unpeeled cells `P'`. -/
  rem : Finset (DirectedCircuit D)
  /-- Vertices whose heights have already been determined. -/
  known : Finset V
  /-- Computed height array on vertices. -/
  height : V → ℤ
  /-- Computed tension array on directed pairs of vertices. -/
  tension : V × V → ℤ

/-- Initial state of Algorithm 1: all cells remain, known vertices are `∂P`, heights on `∂P`
come from `boundaryHeight`, and boundary tensions are `1`. -/
noncomputable def peelInit (P : Polycell D) (hfull : P.IsFull)
    (ν : P.boundaryVertices) : PeelState D where
  rem := P.cells
  known := P.boundaryVertices
  height u := if hu : u ∈ P.boundaryVertices then P.boundaryHeight hfull ν ⟨u, hu⟩ else 0
  tension e := if e ∈ P.boundary then 1 else 0

/-- Definitional unfolding of `Polycell.peelInit`. -/
lemma peelInit_def (P : Polycell D) (hfull : P.IsFull) (ν : P.boundaryVertices) :
    P.peelInit hfull ν =
      { rem := P.cells
        known := P.boundaryVertices
        height := fun u ↦
          if hu : u ∈ P.boundaryVertices then P.boundaryHeight hfull ν ⟨u, hu⟩ else 0
        tension := fun e ↦ if e ∈ P.boundary then 1 else 0 } := by
  rfl

/-- One iteration of the repaired boundary-peeling algorithm (max-height known remaining vertex
and outgoing tiling edges, matching Lemma 3.3 and `Tmax_P`). -/
noncomputable def peelStep (k : ℕ) (s : PeelState D) : PeelState D :=
  let cand := s.known ∩ s.rem.biUnion DirectedCircuit.vertices
  if hcand : cand.Nonempty then
    let v := (Finset.exists_max_image cand s.height hcand).choose
    let rem_v := s.rem.filter fun c ↦ v ∈ c.vertices
    let tens' : V × V → ℤ := fun e ↦
      if e ∈ rem_v.biUnion DirectedCircuit.edges then
        if e.1 = v then 1 - (k : ℤ) else 1
      else s.tension e
    let newVerts := rem_v.biUnion DirectedCircuit.vertices
    let height' : V → ℤ := fun u ↦
      if hu : u ∈ newVerts ∧ u ∉ s.known then
        let c := (Finset.mem_biUnion.mp hu.1).choose
        circuitWalkHeight c tens' v (s.height v) u
      else s.height u
    { rem := s.rem \ rem_v
      known := s.known ∪ newVerts
      height := height'
      tension := tens' }
  else
    s

/-- Definitional unfolding of `peelStep`. -/
lemma peelStep_def (k : ℕ) (s : PeelState D) :
    peelStep k s =
      let cand := s.known ∩ s.rem.biUnion DirectedCircuit.vertices
      if hcand : cand.Nonempty then
        let v := (Finset.exists_max_image cand s.height hcand).choose
        let rem_v := s.rem.filter fun c ↦ v ∈ c.vertices
        let tens' : V × V → ℤ := fun e ↦
          if e ∈ rem_v.biUnion DirectedCircuit.edges then
            if e.1 = v then 1 - (k : ℤ) else 1
          else s.tension e
        let newVerts := rem_v.biUnion DirectedCircuit.vertices
        let height' : V → ℤ := fun u ↦
          if hu : u ∈ newVerts ∧ u ∉ s.known then
            let c := (Finset.mem_biUnion.mp hu.1).choose
            circuitWalkHeight c tens' v (s.height v) u
          else s.height u
        { rem := s.rem \ rem_v
          known := s.known ∪ newVerts
          height := height'
          tension := tens' }
      else
        s := by
  rfl

private lemma card_sdiff_peel_lt {k : ℕ} {s : PeelState D}
    (hcand : (s.known ∩ s.rem.biUnion DirectedCircuit.vertices).Nonempty) :
    (peelStep k s).rem.card < s.rem.card := by
  rw [peelStep_def]
  simp only [hcand, ↓reduceDIte]
  set cand := s.known ∩ s.rem.biUnion DirectedCircuit.vertices
  set v := (Finset.exists_max_image cand s.height hcand).choose
  set rem_v := s.rem.filter fun c ↦ v ∈ c.vertices
  have hv_mem : v ∈ cand := (Finset.exists_max_image cand s.height hcand).choose_spec.1
  have hv_rem : v ∈ s.rem.biUnion DirectedCircuit.vertices := (Finset.mem_inter.mp hv_mem).2
  obtain ⟨c, hc_rem, hvc⟩ := Finset.mem_biUnion.mp hv_rem
  have hc_rem_v : c ∈ rem_v := Finset.mem_filter.mpr ⟨hc_rem, hvc⟩
  refine Finset.card_lt_card ⟨Finset.sdiff_subset, fun hsub ↦ ?_⟩
  have hc_sdiff : c ∈ s.rem \ rem_v := hsub hc_rem
  exact (Finset.mem_sdiff.mp hc_sdiff).2 hc_rem_v

/-- Iterative peeling loop terminating when no known vertex remains on an unpeeled cell. -/
noncomputable def peelLoop (k : ℕ) (s : PeelState D) : PeelState D :=
  if _hcand : (s.known ∩ s.rem.biUnion DirectedCircuit.vertices).Nonempty then
    peelLoop k (peelStep k s)
  else
    s
termination_by s.rem.card
decreasing_by exact card_sdiff_peel_lt ‹_›

/-- Recursive equation for `peelLoop`. -/
theorem peelLoop_eq (k : ℕ) (s : PeelState D) :
    peelLoop k s =
      if (s.known ∩ s.rem.biUnion DirectedCircuit.vertices).Nonempty then
        peelLoop k (peelStep k s)
      else
        s := by
  rw [peelLoop]
  split_ifs <;> rfl

/-- `peelLoop` terminates in at most `s.rem.card` steps of `peelStep`. -/
theorem peelLoop_eq_iterate (k : ℕ) (s : PeelState D) :
    ∃ n ≤ s.rem.card, peelLoop k s = (peelStep k)^[n] s := by
  induction hn : s.rem.card using Nat.strong_induction_on generalizing s with
  | ind m ih =>
    by_cases hcand : (s.known ∩ s.rem.biUnion DirectedCircuit.vertices).Nonempty
    · have hlt : (peelStep k s).rem.card < s.rem.card := card_sdiff_peel_lt hcand
      obtain ⟨n', hn', heq⟩ := ih (peelStep k s).rem.card (hn ▸ hlt) (peelStep k s) rfl
      refine ⟨n' + 1, by omega, ?_⟩
      rw [peelLoop_eq]
      simp only [hcand, ↓reduceIte]
      rw [heq, Function.iterate_succ_apply]
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [peelLoop_eq]
      simp only [hcand, ↓reduceIte, Function.iterate_zero_apply]

/-- Repaired Algorithm 1 (`algo_tiling`, `potential1.tex:611-653`): computes the unique maximal
tiling of a full `k`-regular contractible polycell by peeling from `∂P`. -/
noncomputable def peelMaximalTiling (P : Polycell D) (hfull : P.IsFull)
    (ν : P.boundaryVertices) (k : ℕ) : PeelState D :=
  peelLoop k (P.peelInit hfull ν)

/-- Definitional unfolding of `Polycell.peelMaximalTiling`. -/
lemma peelMaximalTiling_def (P : Polycell D) (hfull : P.IsFull) (ν : P.boundaryVertices)
    (k : ℕ) :
    P.peelMaximalTiling hfull ν k = peelLoop k (P.peelInit hfull ν) := by
  rfl

/-- `peelMaximalTiling` terminates in at most `P.cells.card` iterations of `peelStep`. -/
theorem peelMaximalTiling_steps_le (P : Polycell D) (hfull : P.IsFull)
    (ν : P.boundaryVertices) (k : ℕ) :
    ∃ n ≤ P.cells.card,
      P.peelMaximalTiling hfull ν k = (peelStep k)^[n] (P.peelInit hfull ν) :=
  peelLoop_eq_iterate k (P.peelInit hfull ν)

/-- Loop invariant for Algorithm 1 with respect to a tiling `Q`. -/
def PeelInvariant (P : Polycell D) (hconn : P.IsConnected) (ν : P.boundaryVertices)
    (k : ℕ) (Q : P.Tiling) (s : PeelState D) : Prop :=
  s.rem ⊆ P.cells ∧
  P.boundaryVertices ⊆ s.known ∧
  s.known ⊆ P.vertices ∧
  (∀ c ∈ P.cells \ s.rem, c.vertices ⊆ s.known) ∧
  (∀ u : P.vertices, u.1 ∈ s.known → s.height u.1 = P.heightFn hconn ν k Q u) ∧
  (∀ c ∈ P.cells \ s.rem, ∀ e ∈ c.edges, s.tension e = P.tilingFlow k Q e.1 e.2) ∧
  (∀ e, e ∉ P.edges → s.tension e = 0)

/-- Definitional unfolding of `Polycell.PeelInvariant`. -/
lemma peelInvariant_def (P : Polycell D) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) (k : ℕ) (Q : P.Tiling) (s : PeelState D) :
    P.PeelInvariant hconn ν k Q s =
      (s.rem ⊆ P.cells ∧
       P.boundaryVertices ⊆ s.known ∧
       s.known ⊆ P.vertices ∧
       (∀ c ∈ P.cells \ s.rem, c.vertices ⊆ s.known) ∧
       (∀ u : P.vertices, u.1 ∈ s.known → s.height u.1 = P.heightFn hconn ν k Q u) ∧
       (∀ c ∈ P.cells \ s.rem, ∀ e ∈ c.edges, s.tension e = P.tilingFlow k Q e.1 e.2) ∧
       (∀ e, e ∉ P.edges → s.tension e = 0)) := by
  rfl

/-- Every removed cell in a state satisfying `PeelInvariant` has its exact `Q`-tiling edge. -/
theorem PeelInvariant.tilingEdge_iff_of_removed {P : Polycell D} {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) {hconn : P.IsConnected} {ν : P.boundaryVertices} {Q : P.Tiling}
    {s : PeelState D} (hinv : P.PeelInvariant hconn ν k Q s) {c : DirectedCircuit D}
    (hc_rem : c ∈ P.cells \ s.rem) {e : V × V} (hec : e ∈ c.edges) :
    s.tension e = 1 - (k : ℤ) ↔ e ∈ Q.tilingEdges := by
  rw [hinv.2.2.2.2.2.1 c hc_rem e hec]
  have hcP : c ∈ P.cells := (Finset.mem_sdiff.mp hc_rem).1
  have heP : e ∈ P.edges := (P.mem_edges_iff).mpr ⟨c, hcP, hec⟩
  have h3 : 3 ≤ k := by rw [← hk.cell_length hcP]; exact c.three_le_length hD
  constructor
  · intro heval
    by_contra hnotQ
    have h1 := P.tilingFlow_of_not_mem_tilingEdges k Q heP hnotQ
    omega
  · intro heQ
    exact P.tilingFlow_of_mem_tilingEdges k Q heQ

private lemma walk_crosses_boundary {P : Polycell D} (known : Finset V) {a b : P.vertices}
    (p : P.undirectedGraph.Walk a b) (ha : a.1 ∈ known) (hb : b.1 ∉ known) :
    ∃ x y : P.vertices, P.undirectedGraph.Adj x y ∧ x.1 ∈ known ∧ y.1 ∉ known := by
  induction p with
  | nil => exact False.elim (hb ha)
  | @cons x z _ hadj q ih =>
    by_cases hz : z.1 ∈ known
    · exact ih hz hb
    · exact ⟨x, z, hadj, ha, hz⟩

private lemma cand_nonempty_of_rem_nonempty {P : Polycell D} (hconn : P.IsConnected)
    (ν : P.boundaryVertices) {s : PeelState D} (hrem_sub : s.rem ⊆ P.cells)
    (hbd : P.boundaryVertices ⊆ s.known)
    (hcov : ∀ c ∈ P.cells \ s.rem, c.vertices ⊆ s.known)
    (hrem_ne : s.rem.Nonempty) :
    (s.known ∩ s.rem.biUnion DirectedCircuit.vertices).Nonempty := by
  obtain ⟨c₀, hc₀⟩ := hrem_ne
  let u₀ : V := c₀.verts[0]'c₀.length_pos
  have hu₀_c : u₀ ∈ c₀.vertices := (c₀.mem_vertices_iff).mpr (List.getElem_mem _)
  have hu₀_P : u₀ ∈ P.vertices := (P.mem_vertices_iff).mpr ⟨c₀, hrem_sub hc₀, hu₀_c⟩
  let u : P.vertices := ⟨u₀, hu₀_P⟩
  by_cases hu_known : u.1 ∈ s.known
  · exact ⟨u₀, Finset.mem_inter.mpr ⟨hu_known, Finset.mem_biUnion.mpr ⟨c₀, hc₀, hu₀_c⟩⟩⟩
  · obtain ⟨p⟩ := hconn.connected (P.boundaryToVertex ν) u
    have hν : (P.boundaryToVertex ν).1 ∈ s.known := by
      rw [P.boundaryToVertex_val]; exact hbd ν.2
    obtain ⟨x, y, hadj, hx, hy⟩ := walk_crosses_boundary s.known p hν hu_known
    have hcell : ∃ c₁ ∈ P.cells, x.1 ∈ c₁.vertices ∧ y.1 ∈ c₁.vertices := by
      rcases ((P.undirectedGraph_adj x y).mp hadj).2 with hxy | hyx
      · obtain ⟨c₁, hc₁, he⟩ := (P.mem_edges_iff).mp hxy
        exact ⟨c₁, hc₁, c₁.fst_mem_vertices_of_mem_edges he,
          c₁.snd_mem_vertices_of_mem_edges he⟩
      · obtain ⟨c₁, hc₁, he⟩ := (P.mem_edges_iff).mp hyx
        exact ⟨c₁, hc₁, c₁.snd_mem_vertices_of_mem_edges he,
          c₁.fst_mem_vertices_of_mem_edges he⟩
    obtain ⟨c₁, hc₁P, hxc₁, hyc₁⟩ := hcell
    have hc₁_rem : c₁ ∈ s.rem := by
      by_contra hnot
      exact hy (hcov c₁ (Finset.mem_sdiff.mpr ⟨hc₁P, hnot⟩) hyc₁)
    exact ⟨x.1, Finset.mem_inter.mpr ⟨hx, Finset.mem_biUnion.mpr ⟨c₁, hc₁_rem, hxc₁⟩⟩⟩

private lemma peelInit_invariant (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (hfull : P.IsFull) (ν : P.boundaryVertices) (Q : P.Tiling) :
    P.PeelInvariant hconn ν k Q (P.peelInit hfull ν) := by
  rw [peelInit_def]
  refine ⟨Subset.rfl, Subset.rfl, P.boundaryVertices_subset_vertices, ?_, ?_, ?_, ?_⟩
  · intro c hc
    simp only [sdiff_self, Finset.bot_eq_empty, Finset.notMem_empty] at hc
  · intro u hu_mem
    dsimp only
    simp only [hu_mem, ↓reduceDIte]
    rw [P.boundaryHeight_eq_heightFn hD hk hC hu hconn hfull ν Q ⟨u.1, hu_mem⟩]
    congr 1
    exact Subtype.ext (P.boundaryToVertex_val ⟨u.1, hu_mem⟩)
  · intro c hc
    simp only [sdiff_self, Finset.bot_eq_empty, Finset.notMem_empty] at hc
  · intro e he
    dsimp only
    have heB : e ∉ P.boundary := fun h ↦ he (P.boundary_subset_edges h)
    simp only [heB, ↓reduceIte]

private lemma out_edge_eq_one_sub_k_of_max_cand (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q : P.Tiling}
    (hmax : P.IsMaximalTiling hconn ν k Q) {s : PeelState D}
    (hinv : P.PeelInvariant hconn ν k Q s)
    {v : V} (hv_max : ∀ y ∈ s.known ∩ s.rem.biUnion DirectedCircuit.vertices,
      s.height y ≤ s.height v)
    (hv_mem : v ∈ s.known ∩ s.rem.biUnion DirectedCircuit.vertices)
    {c : DirectedCircuit D} (hc_rem : c ∈ s.rem) {w : V} (hvw : (v, w) ∈ c.edges) :
    P.tilingFlow k Q v w = 1 - (k : ℤ) := by
  have hcP : c ∈ P.cells := hinv.1 hc_rem
  have heP : (v, w) ∈ P.edges := (P.mem_edges_iff).mpr ⟨c, hcP, hvw⟩
  rcases P.tilingFlow_mem_values k Q heP with hval | hval
  · exact hval
  · exfalso
    dsimp only at hval
    have hvP : v ∈ P.vertices := P.fst_mem_vertices_of_mem_edges heP
    have hwP : w ∈ P.vertices := P.snd_mem_vertices_of_mem_edges heP
    have hv_known : v ∈ s.known := (Finset.mem_inter.mp hv_mem).1
    have hv_eq : s.height v = P.heightFn hconn ν k Q ⟨v, hvP⟩ := hinv.2.2.2.2.1 ⟨v, hvP⟩ hv_known
    have hdiff := P.heightFn_edge hD hk hC hu hconn ν Q (u := ⟨v, hvP⟩) (v := ⟨w, hwP⟩) heP
    have hvw_lt : P.heightFn hconn ν k Q ⟨v, hvP⟩ < P.heightFn hconn ν k Q ⟨w, hwP⟩ := by
      dsimp only at hdiff; omega
    by_cases hw_known : w ∈ s.known
    · have hw_rem : w ∈ s.rem.biUnion DirectedCircuit.vertices :=
        Finset.mem_biUnion.mpr ⟨c, hc_rem, c.snd_mem_vertices_of_mem_edges hvw⟩
      have hw_cand : w ∈ s.known ∩ s.rem.biUnion DirectedCircuit.vertices :=
        Finset.mem_inter.mpr ⟨hw_known, hw_rem⟩
      have hle := hv_max w hw_cand
      have hw_eq : s.height w = P.heightFn hconn ν k Q ⟨w, hwP⟩ := hinv.2.2.2.2.1 ⟨w, hwP⟩ hw_known
      omega
    · let U : Finset P.vertices := Finset.univ.filter fun u ↦ u.1 ∉ s.known
      have hwU : ⟨w, hwP⟩ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_known⟩
      obtain ⟨u₀, hu₀U, hu₀Max⟩ := Finset.exists_max_image U (P.heightFn hconn ν k Q) ⟨_, hwU⟩
      have hu₀_nknown : u₀.1 ∉ s.known := (Finset.mem_filter.mp hu₀U).2
      have hu₀_nb : u₀.1 ∉ P.boundaryVertices := fun h ↦ hu₀_nknown (hinv.2.1 h)
      have hnotloc : ¬ P.IsLocalMaxVertex hconn ν k Q u₀ :=
        fun hloc ↦ hmax u₀ ((P.isFlippableVertex_def hconn ν k Q u₀).mpr ⟨hu₀_nb, hloc⟩)
      rw [isLocalMaxVertex_def] at hnotloc
      push Not at hnotloc
      obtain ⟨u₁, hadj, hu₁_ge⟩ := hnotloc
      have hu₁_gt : P.heightFn hconn ν k Q u₀ < P.heightFn hconn ν k Q u₁ :=
        lt_of_le_of_ne hu₁_ge (P.heightFn_ne_of_adj hD hk hC hu hconn ν Q hadj)
      have hu₁_known : u₁.1 ∈ s.known := by
        by_contra hnot
        have hu₁U : u₁ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        have hle := hu₀Max u₁ hu₁U
        omega
      have hcell : ∃ c' ∈ P.cells, u₀.1 ∈ c'.vertices ∧ u₁.1 ∈ c'.vertices := by
        rcases ((P.undirectedGraph_adj u₀ u₁).mp hadj).2 with h01 | h10
        · obtain ⟨c', hc', he⟩ := (P.mem_edges_iff).mp h01
          exact ⟨c', hc', c'.fst_mem_vertices_of_mem_edges he,
            c'.snd_mem_vertices_of_mem_edges he⟩
        · obtain ⟨c', hc', he⟩ := (P.mem_edges_iff).mp h10
          exact ⟨c', hc', c'.snd_mem_vertices_of_mem_edges he,
            c'.fst_mem_vertices_of_mem_edges he⟩
      obtain ⟨c', hc'P, hu₀c', hu₁c'⟩ := hcell
      have hc'_rem : c' ∈ s.rem := by
        by_contra hnot
        exact hu₀_nknown (hinv.2.2.2.1 c' (Finset.mem_sdiff.mpr ⟨hc'P, hnot⟩) hu₀c')
      have hu₁_cand : u₁.1 ∈ s.known ∩ s.rem.biUnion DirectedCircuit.vertices :=
        Finset.mem_inter.mpr ⟨hu₁_known, Finset.mem_biUnion.mpr ⟨c', hc'_rem, hu₁c'⟩⟩
      have hle_cand := hv_max u₁.1 hu₁_cand
      have hu₁_eq : s.height u₁.1 = P.heightFn hconn ν k Q u₁ := hinv.2.2.2.2.1 u₁ hu₁_known
      have hw_le_u₀ := hu₀Max ⟨w, hwP⟩ hwU
      omega

private lemma peelStep_invariant (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q : P.Tiling}
    (hmax : P.IsMaximalTiling hconn ν k Q) {s : PeelState D}
    (hinv : P.PeelInvariant hconn ν k Q s) :
    P.PeelInvariant hconn ν k Q (peelStep k s) := by
  by_cases hcand : (s.known ∩ s.rem.biUnion DirectedCircuit.vertices).Nonempty
  · rw [peelStep_def]
    simp only [hcand, ↓reduceDIte]
    set cand := s.known ∩ s.rem.biUnion DirectedCircuit.vertices
    set v := (Finset.exists_max_image cand s.height hcand).choose
    have hv_spec := (Finset.exists_max_image cand s.height hcand).choose_spec
    have hv_mem : v ∈ cand := hv_spec.1
    have hv_max : ∀ y ∈ cand, s.height y ≤ s.height v := hv_spec.2
    set rem_v := s.rem.filter fun c ↦ v ∈ c.vertices
    set tens' : V × V → ℤ := fun e ↦
      if e ∈ rem_v.biUnion DirectedCircuit.edges then
        if e.1 = v then 1 - (k : ℤ) else 1
      else s.tension e
    set newVerts := rem_v.biUnion DirectedCircuit.vertices
    have hrem_v_sub : rem_v ⊆ P.cells := (Finset.filter_subset _ _).trans hinv.1
    have hnewVerts_sub : newVerts ⊆ P.vertices := by
      intro u hu_nv
      obtain ⟨c, hc_rv, huc⟩ := Finset.mem_biUnion.mp hu_nv
      exact (P.mem_vertices_iff).mpr ⟨c, hrem_v_sub hc_rv, huc⟩
    have htens'_rem_v : ∀ c ∈ rem_v, ∀ e ∈ c.edges, tens' e = P.tilingFlow k Q e.1 e.2 := by
      intro c hc_rv e hec
      have hc_rem : c ∈ s.rem := (Finset.mem_filter.mp hc_rv).1
      have hvc : v ∈ c.vertices := (Finset.mem_filter.mp hc_rv).2
      have he_biU : e ∈ rem_v.biUnion DirectedCircuit.edges :=
        Finset.mem_biUnion.mpr ⟨c, hc_rv, hec⟩
      dsimp only [tens']
      simp only [he_biU, ↓reduceIte]
      by_cases he1 : e.1 = v
      · simp only [he1, ↓reduceIte]
        have he_pair : (v, e.2) ∈ c.edges := by rw [← he1]; exact hec
        have hflow := P.out_edge_eq_one_sub_k_of_max_cand hD hk hC hu hconn ν hmax hinv
          hv_max hv_mem hc_rem he_pair
        exact hflow.symm
      · simp only [he1, ↓reduceIte]
        obtain ⟨w, hw_c, _⟩ := c.existsUnique_out_edge hvc
        have hflow_vw := P.out_edge_eq_one_sub_k_of_max_cand hD hk hC hu hconn ν hmax hinv
          hv_max hv_mem hc_rem hw_c
        have hcP : c ∈ P.cells := hinv.1 hc_rem
        have hevw_P : (v, w) ∈ P.edges := (P.mem_edges_iff).mpr ⟨c, hcP, hw_c⟩
        have h3 : 3 ≤ k := by rw [← hk.cell_length hcP]; exact c.three_le_length hD
        have hvw_Q : (v, w) ∈ Q.tilingEdges := by
          by_contra hnot
          have h1 := P.tilingFlow_of_not_mem_tilingEdges k Q hevw_P hnot
          dsimp only at h1
          omega
        have he_ne_vw : e ≠ (v, w) := fun h ↦ he1 (congrArg Prod.fst h)
        have he_notQ : e ∉ Q.tilingEdges := by
          intro heQ
          obtain ⟨_, _, huniq⟩ := Q.existsUnique_tilingEdge_in_cell hu hcP
          have heq1 := huniq e ⟨hec, heQ⟩
          have heq2 := huniq (v, w) ⟨hw_c, hvw_Q⟩
          exact he_ne_vw (heq1.trans heq2.symm)
        have heP : e ∈ P.edges := (P.mem_edges_iff).mpr ⟨c, hcP, hec⟩
        exact (P.tilingFlow_of_not_mem_tilingEdges k Q heP he_notQ).symm
    refine ⟨Finset.sdiff_subset.trans hinv.1, hinv.2.1.trans Finset.subset_union_left,
      Finset.union_subset hinv.2.2.1 hnewVerts_sub, ?_, ?_, ?_, ?_⟩
    · intro c hc
      have hcP : c ∈ P.cells := (Finset.mem_sdiff.mp hc).1
      have hnot : c ∉ s.rem \ rem_v := (Finset.mem_sdiff.mp hc).2
      by_cases hc_rem : c ∈ s.rem
      · have hc_rv : c ∈ rem_v := by
          by_contra hnrv
          exact hnot (Finset.mem_sdiff.mpr ⟨hc_rem, hnrv⟩)
        intro u huc
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc_rv, huc⟩)
      · exact (hinv.2.2.2.1 c (Finset.mem_sdiff.mpr ⟨hcP, hc_rem⟩)).trans
          Finset.subset_union_left
    · intro u hu_mem
      dsimp only
      split_ifs with hcond
      · let c := (Finset.mem_biUnion.mp hcond.1).choose
        have hc_spec := (Finset.mem_biUnion.mp hcond.1).choose_spec
        have hc_rv : c ∈ rem_v := hc_spec.1
        have huc : u.1 ∈ c.vertices := hc_spec.2
        have hvc : v ∈ c.vertices := (Finset.mem_filter.mp hc_rv).2
        have hv_known : v ∈ s.known := (Finset.mem_inter.mp hv_mem).1
        have hvP : v ∈ P.vertices := hinv.2.2.1 hv_known
        let φ : V → ℤ := fun x ↦
          if hx : x ∈ P.vertices then P.heightFn hconn ν k Q ⟨x, hx⟩ else 0
        have hgrad : ∀ e ∈ c.edges, tens' e = φ e.2 - φ e.1 := by
          intro e hec
          rw [htens'_rem_v c hc_rv e hec]
          have hcP : c ∈ P.cells := hrem_v_sub hc_rv
          have heP : e ∈ P.edges := (P.mem_edges_iff).mpr ⟨c, hcP, hec⟩
          have h1 : e.1 ∈ P.vertices := P.fst_mem_vertices_of_mem_edges heP
          have h2 : e.2 ∈ P.vertices := P.snd_mem_vertices_of_mem_edges heP
          dsimp only [φ]
          simp only [h1, h2, ↓reduceDIte]
          exact (P.heightFn_edge hD hk hC hu hconn ν Q
            (u := ⟨e.1, h1⟩) (v := ⟨e.2, h2⟩) heP).symm
        have hv_eq : s.height v = φ v := by
          dsimp only [φ]
          simp only [hvP, ↓reduceDIte]
          exact hinv.2.2.2.2.1 ⟨v, hvP⟩ hv_known
        rw [circuitWalkHeight_eq_of_gradient c tens' φ hgrad hvc huc hv_eq]
        dsimp only [φ]
        simp only [u.2, ↓reduceDIte]
      · have hu_known : u.1 ∈ s.known := by
          rcases Finset.mem_union.mp hu_mem with hk' | hnew
          · exact hk'
          · by_contra hnot
            exact hcond ⟨hnew, hnot⟩
        exact hinv.2.2.2.2.1 u hu_known
    · intro c hc e hec
      have hcP : c ∈ P.cells := (Finset.mem_sdiff.mp hc).1
      have hnot : c ∉ s.rem \ rem_v := (Finset.mem_sdiff.mp hc).2
      by_cases hc_rem : c ∈ s.rem
      · have hc_rv : c ∈ rem_v := by
          by_contra hnrv
          exact hnot (Finset.mem_sdiff.mpr ⟨hc_rem, hnrv⟩)
        exact htens'_rem_v c hc_rv e hec
      · dsimp only [tens']
        by_cases he_rv : e ∈ rem_v.biUnion DirectedCircuit.edges
        · obtain ⟨c', hc'_rv, hec'⟩ := Finset.mem_biUnion.mp he_rv
          have haux := htens'_rem_v c' hc'_rv e hec'
          dsimp only [tens'] at haux
          simp only [he_rv, ↓reduceIte] at haux ⊢
          exact haux
        · simp only [he_rv, ↓reduceIte]
          exact hinv.2.2.2.2.2.1 c (Finset.mem_sdiff.mpr ⟨hcP, hc_rem⟩) e hec
    · intro e heP
      dsimp only [tens']
      have he_rv : e ∉ rem_v.biUnion DirectedCircuit.edges := by
        intro hmem
        obtain ⟨c, hc_rv, hec⟩ := Finset.mem_biUnion.mp hmem
        exact heP ((P.mem_edges_iff).mpr ⟨c, hrem_v_sub hc_rv, hec⟩)
      simp only [he_rv, ↓reduceIte]
      exact hinv.2.2.2.2.2.2 e heP
  · rw [peelStep_def]
    simp only [hcand, ↓reduceDIte]
    exact hinv

/-- Every iteration of `peelStep` preserves `PeelInvariant` for `Qstar ∈ Tmax_P`. -/
theorem peelIterate_invariant (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (hfull : P.IsFull) (ν : P.boundaryVertices)
    (Qstar : P.Tmax hconn ν k) (n : ℕ) :
    P.PeelInvariant hconn ν k Qstar.1 ((peelStep k)^[n] (P.peelInit hfull ν)) := by
  induction n with
  | zero => exact P.peelInit_invariant hD hk hC hu hconn hfull ν Qstar.1
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact P.peelStep_invariant hD hk hC hu hconn ν Qstar.2 ih

private lemma peelLoop_invariant_and_empty (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q : P.Tiling}
    (hmax : P.IsMaximalTiling hconn ν k Q) (s : PeelState D)
    (hinv : P.PeelInvariant hconn ν k Q s) :
    P.PeelInvariant hconn ν k Q (peelLoop k s) ∧ (peelLoop k s).rem = ∅ := by
  induction hn : s.rem.card using Nat.strong_induction_on generalizing s with
  | ind m ih =>
    by_cases hcand : (s.known ∩ s.rem.biUnion DirectedCircuit.vertices).Nonempty
    · have hlt : (peelStep k s).rem.card < s.rem.card := card_sdiff_peel_lt hcand
      have hinv' := P.peelStep_invariant hD hk hC hu hconn ν hmax hinv
      obtain ⟨h1, h2⟩ := ih (peelStep k s).rem.card (hn ▸ hlt) (peelStep k s) hinv' rfl
      rw [peelLoop_eq]
      simp only [hcand, ↓reduceIte]
      exact ⟨h1, h2⟩
    · rw [peelLoop_eq]
      simp only [hcand, ↓reduceIte]
      have hrem_empty : s.rem = ∅ := by
        by_contra hne
        have hne' : s.rem.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
        exact hcand (cand_nonempty_of_rem_nonempty hconn ν hinv.1 hinv.2.1 hinv.2.2.2.1 hne')
      exact ⟨hinv, hrem_empty⟩

/-- **Correctness of Algorithm 1** (`algo_tiling`, `potential1.tex:611-653`): for a full
`k`-regular contractible connected polycell with unique maximal tiling `Qstar ∈ Tmax_P`,
`peelMaximalTiling` terminates with `rem = ∅`, `known = P.vertices`, `height = φ_{Qstar}`, and
`tension = C_{Qstar}`. -/
theorem peelMaximalTiling_correct (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (hfull : P.IsFull) (ν : P.boundaryVertices)
    (Qstar : P.Tmax hconn ν k) :
    let s := P.peelMaximalTiling hfull ν k
    s.rem = ∅ ∧ s.known = P.vertices ∧
      (∀ v : P.vertices, s.height v.1 = P.heightFn hconn ν k Qstar.1 v) ∧
      (∀ u v : V, s.tension (u, v) = P.tilingFlow k Qstar.1 u v) := by
  have hinit := P.peelInit_invariant hD hk hC hu hconn hfull ν Qstar.1
  obtain ⟨hinv, hrem⟩ :=
    P.peelLoop_invariant_and_empty hD hk hC hu hconn ν Qstar.2 (P.peelInit hfull ν) hinit
  dsimp only [peelMaximalTiling]
  have hknown : (peelLoop k (P.peelInit hfull ν)).known = P.vertices := by
    apply Finset.Subset.antisymm hinv.2.2.1
    intro v hv
    obtain ⟨c, hc, hvc⟩ := (P.mem_vertices_iff).mp hv
    have hc_diff : c ∈ P.cells \ (peelLoop k (P.peelInit hfull ν)).rem := by
      rw [hrem, sdiff_empty]; exact hc
    exact hinv.2.2.2.1 c hc_diff hvc
  refine ⟨hrem, hknown, ?_, ?_⟩
  · intro v
    exact hinv.2.2.2.2.1 v (by rw [hknown]; exact v.2)
  · intro u v
    by_cases huv : (u, v) ∈ P.edges
    · obtain ⟨c, hc, hec⟩ := (P.mem_edges_iff).mp huv
      have hc_diff : c ∈ P.cells \ (peelLoop k (P.peelInit hfull ν)).rem := by
        rw [hrem, sdiff_empty]; exact hc
      exact hinv.2.2.2.2.2.1 c hc_diff (u, v) hec
    · rw [hinv.2.2.2.2.2.2 (u, v) huv, P.tilingFlow_of_not_mem_edges k Qstar.1 huv]

/-- Existence-and-uniqueness formulation of Algorithm 1 correctness from `P.IsTilable`. -/
theorem peelMaximalTiling_correct_of_isTilable (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (hfull : P.IsFull) (ν : P.boundaryVertices)
    (htil : P.IsTilable) :
    let s := P.peelMaximalTiling hfull ν k
    ∃! Qstar : P.Tiling, P.IsMaximalTiling hconn ν k Qstar ∧
      s.rem = ∅ ∧ s.known = P.vertices ∧
      (∀ v : P.vertices, s.height v.1 = P.heightFn hconn ν k Qstar v) ∧
      (∀ u v : V, s.tension (u, v) = P.tilingFlow k Qstar u v) := by
  let Qstar := (P.unique_tmax_of_isFull hD hk hC hu hconn hfull ν htil).default
  obtain ⟨hrem, hknown, hh, htens⟩ :=
    P.peelMaximalTiling_correct hD hk hC hu hconn hfull ν Qstar
  refine ⟨Qstar.1, ⟨Qstar.2, hrem, hknown, hh, htens⟩, fun Q' ⟨hmax', _⟩ ↦ ?_⟩
  exact congrArg Subtype.val
    (((P.unique_tmax_of_isFull hD hk hC hu hconn hfull ν htil).uniq ⟨Q', hmax'⟩).trans
      ((P.unique_tmax_of_isFull hD hk hC hu hconn hfull ν htil).uniq Qstar).symm)

/-- **Tilability decision via Algorithm 1** (`potential1.tex:605-609`): verifying whether the
negative interior edges produced by `peelMaximalTiling` hit every cell of `P` exactly once
succeeds if and only if `P` is tilable. -/
theorem peelMaximalTiling_decides_tilability (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (hfull : P.IsFull) (ν : P.boundaryVertices) :
    (let S := P.interiorEdges.filter fun e ↦
        (P.peelMaximalTiling hfull ν k).tension e = 1 - (k : ℤ)
     ∀ c ∈ P.cells, (c.edges ∩ S).card = 1) ↔ P.IsTilable := by
  constructor
  · intro hvalid
    let S := P.interiorEdges.filter fun e ↦
      (P.peelMaximalTiling hfull ν k).tension e = 1 - (k : ℤ)
    exact (P.isTilable_def).mpr
      ⟨(P.tilingEquivValidEdgeSet hu).symm ⟨S, Finset.filter_subset _ _, hvalid⟩⟩
  · intro htil
    obtain ⟨Qstar, hmax⟩ := P.exists_maximalTiling hD hk hC hu hconn ν htil
    obtain ⟨_, _, _, htens⟩ :=
      P.peelMaximalTiling_correct hD hk hC hu hconn hfull ν ⟨Qstar, hmax⟩
    dsimp only
    intro c hc
    have hEq : (P.interiorEdges.filter fun e ↦
        (P.peelMaximalTiling hfull ν k).tension e = 1 - (k : ℤ)) = Qstar.tilingEdges := by
      ext e
      simp only [Finset.mem_filter, htens e.1 e.2]
      have h3 := three_le_k_of_boundaryVertex hD hk ν
      constructor
      · rintro ⟨heInt, hval⟩
        by_contra hnotQ
        have h1 := P.tilingFlow_of_not_mem_tilingEdges k Qstar
          ((P.mem_interiorEdges_iff).mp heInt).1 hnotQ
        omega
      · intro heQ
        exact ⟨Qstar.tilingEdges_subset_interiorEdges heQ,
          P.tilingFlow_of_mem_tilingEdges k Qstar heQ⟩
    rw [hEq]
    exact Qstar.card_inter_tilingEdges hu hc

/-- Dual min-height / incoming-edge peeling step matching the literal pseudocode in
`potential1.tex:632-638` (which computes minimal rather than maximal tilings). -/
noncomputable def peelMinimalStep (k : ℕ) (s : PeelState D) : PeelState D :=
  let cand := s.known ∩ s.rem.biUnion DirectedCircuit.vertices
  if hcand : cand.Nonempty then
    let v := (Finset.exists_min_image cand s.height hcand).choose
    let rem_v := s.rem.filter fun c ↦ v ∈ c.vertices
    let tens' : V × V → ℤ := fun e ↦
      if e ∈ rem_v.biUnion DirectedCircuit.edges then
        if e.2 = v then 1 - (k : ℤ) else 1
      else s.tension e
    let newVerts := rem_v.biUnion DirectedCircuit.vertices
    let height' : V → ℤ := fun u ↦
      if hu : u ∈ newVerts ∧ u ∉ s.known then
        let c := (Finset.mem_biUnion.mp hu.1).choose
        circuitWalkHeight c tens' v (s.height v) u
      else s.height u
    { rem := s.rem \ rem_v
      known := s.known ∪ newVerts
      height := height'
      tension := tens' }
  else
    s

/-- Definitional unfolding of `peelMinimalStep`. -/
lemma peelMinimalStep_def (k : ℕ) (s : PeelState D) :
    peelMinimalStep k s =
      let cand := s.known ∩ s.rem.biUnion DirectedCircuit.vertices
      if hcand : cand.Nonempty then
        let v := (Finset.exists_min_image cand s.height hcand).choose
        let rem_v := s.rem.filter fun c ↦ v ∈ c.vertices
        let tens' : V × V → ℤ := fun e ↦
          if e ∈ rem_v.biUnion DirectedCircuit.edges then
            if e.2 = v then 1 - (k : ℤ) else 1
          else s.tension e
        let newVerts := rem_v.biUnion DirectedCircuit.vertices
        let height' : V → ℤ := fun u ↦
          if hu : u ∈ newVerts ∧ u ∉ s.known then
            let c := (Finset.mem_biUnion.mp hu.1).choose
            circuitWalkHeight c tens' v (s.height v) u
          else s.height u
        { rem := s.rem \ rem_v
          known := s.known ∪ newVerts
          height := height'
          tension := tens' }
      else
        s := by
  rfl

private lemma card_sdiff_peelMinimal_lt {k : ℕ} {s : PeelState D}
    (hcand : (s.known ∩ s.rem.biUnion DirectedCircuit.vertices).Nonempty) :
    (peelMinimalStep k s).rem.card < s.rem.card := by
  rw [peelMinimalStep_def]
  simp only [hcand, ↓reduceDIte]
  set cand := s.known ∩ s.rem.biUnion DirectedCircuit.vertices
  set v := (Finset.exists_min_image cand s.height hcand).choose
  set rem_v := s.rem.filter fun c ↦ v ∈ c.vertices
  have hv_mem : v ∈ cand := (Finset.exists_min_image cand s.height hcand).choose_spec.1
  have hv_rem : v ∈ s.rem.biUnion DirectedCircuit.vertices := (Finset.mem_inter.mp hv_mem).2
  obtain ⟨c, hc_rem, hvc⟩ := Finset.mem_biUnion.mp hv_rem
  have hc_rem_v : c ∈ rem_v := Finset.mem_filter.mpr ⟨hc_rem, hvc⟩
  refine Finset.card_lt_card ⟨Finset.sdiff_subset, fun hsub ↦ ?_⟩
  exact (Finset.mem_sdiff.mp (hsub hc_rem)).2 hc_rem_v

/-- Dual min-height / incoming-edge peeling loop corresponding to the literal pseudocode in
`potential1.tex:631-649`. -/
noncomputable def peelMinimalLoop (k : ℕ) (s : PeelState D) : PeelState D :=
  if _hcand : (s.known ∩ s.rem.biUnion DirectedCircuit.vertices).Nonempty then
    peelMinimalLoop k (peelMinimalStep k s)
  else
    s
termination_by s.rem.card
decreasing_by exact card_sdiff_peelMinimal_lt ‹_›

/-- Recursive equation for `peelMinimalLoop`. -/
theorem peelMinimalLoop_eq (k : ℕ) (s : PeelState D) :
    peelMinimalLoop k s =
      if (s.known ∩ s.rem.biUnion DirectedCircuit.vertices).Nonempty then
        peelMinimalLoop k (peelMinimalStep k s)
      else
        s := by
  rw [peelMinimalLoop]
  split_ifs <;> rfl

/-- Full execution of the literal min-height / incoming-edge peeling algorithm. -/
noncomputable def peelMinimalTiling (P : Polycell D) (hfull : P.IsFull)
    (ν : P.boundaryVertices) (k : ℕ) : PeelState D :=
  peelMinimalLoop k (P.peelInit hfull ν)

/-- Definitional unfolding of `Polycell.peelMinimalTiling`. -/
lemma peelMinimalTiling_def (P : Polycell D) (hfull : P.IsFull) (ν : P.boundaryVertices)
    (k : ℕ) :
    P.peelMinimalTiling hfull ν k = peelMinimalLoop k (P.peelInit hfull ν) := by
  rfl

end Polycell

end

end Papers.arxiv_2101_08347
