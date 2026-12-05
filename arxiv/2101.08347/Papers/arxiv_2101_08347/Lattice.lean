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
public import Mathlib.Order.Lattice

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Generalized Tilings with Height Functions: Distributive Lattice and Edge Firing Game

Section 3 (Part 2) of Olivier Bodini and Matthieu Latapy, *"Generalized Tilings with Height
Functions"* (`arXiv:2101.08347`; Morfismos, Vol. 7, No. 1, 2003), `potential1.tex:673-792`:

- **Repaired Lemma 3.6** (`lm:max`, `potential1.tex:673-711`): tie-broken height-difference
  maximizer (`exists_flip_at_tieBroken_maxDiff`) and characterization of the flip-accessibility
  order by pointwise height inequality (`flipLe_iff_heightFn_le_of_boundary_eq`,
  `flipLe_iff_heightFn_le_of_reachable`, `flipLe_iff_heightFn_le_of_isFull`).
- **Lemma 3.7** (`lem:`, `potential1.tex:721-736`): pointwise `max` and `min` of two height
  functions are height functions of tilings (`Polycell.maxTiling`, `Polycell.minTiling`).
- **Theorem 3.8** (`th:lattice`, `potential1.tex:738-751`): distributive lattice structures on
  connected components of `Ā_P` under `flipLe` (`Polycell.componentDistribLattice`), on all
  tilings of a full polycell under `flipLe` (`Polycell.fullFlipDistribLattice`), and on all
  tilings under pointwise height order (`Polycell.heightPointwiseDistribLattice`).
- **Edge Firing Game (EFG) correspondence** (`potential1.tex:760-792`):
  `Polycell.tilingOrientation`, `Polycell.IsEfgSink`, `Polycell.efgFire`, `Polycell.efgStep`,
  global injectivity (`tilingOrientation_injective`), sink/flip correspondence
  (`isLocalMaxVertex_iff_isEfgSink`, `tilingOrientation_flipTiling`,
  `flipGraph_adj_iff_efgStep`), and isomorphism between the upward flip-reachable cone and
  EFG-reachable orientations (`efgReachableEquivComponent`, `efgReachableOrderIsoComponent`).
-/

namespace Papers.arxiv_2101_08347

open Finset

public section

namespace Polycell

variable {V : Type*} [DecidableEq V] {D : Digraph V}

/-! ### Repaired Lemma 3.6 and flip-accessibility order characterization -/

/-- If `x_m` maximizes `|φ_{Q₁}(x) - φ_{Q₂}(x)|`, breaks ties by maximizing
`max (φ_{Q₁}(x)) (φ_{Q₂}(x))`, satisfies `φ_{Q₂}(x_m) < φ_{Q₁}(x_m)`, and `Q₁, Q₂` agree on
`∂P`, then `x_m` is flippable in `Q₁`. -/
theorem isFlippableVertex_left_of_tieBroken_maxDiff (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q₁ Q₂ : P.Tiling}
    (hb : ∀ b : P.boundaryVertices,
      P.heightFn hconn ν k Q₁ (P.boundaryToVertex b) =
        P.heightFn hconn ν k Q₂ (P.boundaryToVertex b))
    {x_m : P.vertices}
    (hmax : ∀ x : P.vertices,
      |P.heightFn hconn ν k Q₁ x - P.heightFn hconn ν k Q₂ x| ≤
        |P.heightFn hconn ν k Q₁ x_m - P.heightFn hconn ν k Q₂ x_m|)
    (htie : ∀ x : P.vertices,
      |P.heightFn hconn ν k Q₁ x - P.heightFn hconn ν k Q₂ x| =
        |P.heightFn hconn ν k Q₁ x_m - P.heightFn hconn ν k Q₂ x_m| →
      max (P.heightFn hconn ν k Q₁ x) (P.heightFn hconn ν k Q₂ x) ≤
        max (P.heightFn hconn ν k Q₁ x_m) (P.heightFn hconn ν k Q₂ x_m))
    (hlt : P.heightFn hconn ν k Q₂ x_m < P.heightFn hconn ν k Q₁ x_m) :
    P.IsFlippableVertex hconn ν k Q₁ x_m := by
  rw [isFlippableVertex_def]
  refine ⟨?_, (P.isLocalMaxVertex_iff_edges hD hk hC hu hconn ν Q₁ x_m).mpr ⟨?_, ?_⟩⟩
  · intro hxm
    have heq := hb ⟨x_m.1, hxm⟩
    have hsub : P.boundaryToVertex ⟨x_m.1, hxm⟩ = x_m := Subtype.ext (P.boundaryToVertex_val _)
    rw [hsub] at heq
    omega
  · intro y hxy
    obtain ⟨c, hc, _⟩ := (P.mem_edges_iff).mp hxy
    have h3 : 3 ≤ k := by rw [← hk.cell_length hc]; exact c.three_le_length hD
    have hdiff1 := P.heightFn_edge hD hk hC hu hconn ν Q₁ hxy
    have hdiff2 := P.heightFn_edge hD hk hC hu hconn ν Q₂ hxy
    rcases P.tilingFlow_mem_values k Q₁ hxy with h1 | h1
    · exact h1
    · exfalso
      have hle2 : P.tilingFlow k Q₂ x_m.1 y.1 ≤ 1 := by
        rcases P.tilingFlow_mem_values k Q₂ hxy with h2 | h2 <;> (dsimp only at h2; omega)
      have hmaxy := hmax y
      have hposm : 0 < P.heightFn hconn ν k Q₁ x_m - P.heightFn hconn ν k Q₂ x_m := by omega
      have hge : P.heightFn hconn ν k Q₁ x_m - P.heightFn hconn ν k Q₂ x_m ≤
          P.heightFn hconn ν k Q₁ y - P.heightFn hconn ν k Q₂ y := by
        dsimp only at h1; omega
      have heqabs : |P.heightFn hconn ν k Q₁ y - P.heightFn hconn ν k Q₂ y| =
          |P.heightFn hconn ν k Q₁ x_m - P.heightFn hconn ν k Q₂ x_m| := by
        rw [abs_of_pos (by omega), abs_of_pos hposm] at hmaxy ⊢
        omega
      have htiey := htie y heqabs
      dsimp only at h1
      omega
  · intro w hwx
    obtain ⟨c, hc, _⟩ := (P.mem_edges_iff).mp hwx
    have h3 : 3 ≤ k := by rw [← hk.cell_length hc]; exact c.three_le_length hD
    have hdiff1 := P.heightFn_edge hD hk hC hu hconn ν Q₁ hwx
    have hdiff2 := P.heightFn_edge hD hk hC hu hconn ν Q₂ hwx
    rcases P.tilingFlow_mem_values k Q₁ hwx with h1 | h1
    · exfalso
      have hge2 : 1 - (k : ℤ) ≤ P.tilingFlow k Q₂ w.1 x_m.1 := by
        rcases P.tilingFlow_mem_values k Q₂ hwx with h2 | h2 <;> (dsimp only at h2; omega)
      have hmaxw := hmax w
      have hposm : 0 < P.heightFn hconn ν k Q₁ x_m - P.heightFn hconn ν k Q₂ x_m := by omega
      have hge : P.heightFn hconn ν k Q₁ x_m - P.heightFn hconn ν k Q₂ x_m ≤
          P.heightFn hconn ν k Q₁ w - P.heightFn hconn ν k Q₂ w := by
        dsimp only at h1; omega
      have heqabs : |P.heightFn hconn ν k Q₁ w - P.heightFn hconn ν k Q₂ w| =
          |P.heightFn hconn ν k Q₁ x_m - P.heightFn hconn ν k Q₂ x_m| := by
        rw [abs_of_pos (by omega), abs_of_pos hposm] at hmaxw ⊢
        omega
      have htiew := htie w heqabs
      dsimp only at h1
      omega
    · exact h1

/-- Symmetric counterpart of `isFlippableVertex_left_of_tieBroken_maxDiff` when
`φ_{Q₁}(x_m) < φ_{Q₂}(x_m)`. -/
theorem isFlippableVertex_right_of_tieBroken_maxDiff (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q₁ Q₂ : P.Tiling}
    (hb : ∀ b : P.boundaryVertices,
      P.heightFn hconn ν k Q₁ (P.boundaryToVertex b) =
        P.heightFn hconn ν k Q₂ (P.boundaryToVertex b))
    {x_m : P.vertices}
    (hmax : ∀ x : P.vertices,
      |P.heightFn hconn ν k Q₁ x - P.heightFn hconn ν k Q₂ x| ≤
        |P.heightFn hconn ν k Q₁ x_m - P.heightFn hconn ν k Q₂ x_m|)
    (htie : ∀ x : P.vertices,
      |P.heightFn hconn ν k Q₁ x - P.heightFn hconn ν k Q₂ x| =
        |P.heightFn hconn ν k Q₁ x_m - P.heightFn hconn ν k Q₂ x_m| →
      max (P.heightFn hconn ν k Q₁ x) (P.heightFn hconn ν k Q₂ x) ≤
        max (P.heightFn hconn ν k Q₁ x_m) (P.heightFn hconn ν k Q₂ x_m))
    (hlt : P.heightFn hconn ν k Q₁ x_m < P.heightFn hconn ν k Q₂ x_m) :
    P.IsFlippableVertex hconn ν k Q₂ x_m := by
  refine P.isFlippableVertex_left_of_tieBroken_maxDiff hD hk hC hu hconn ν (fun b ↦ (hb b).symm)
    (fun x ↦ ?_) (fun x heq ↦ ?_) hlt
  · rw [abs_sub_comm, abs_sub_comm (P.heightFn hconn ν k Q₂ x_m)]
    exact hmax x
  · rw [max_comm, max_comm (P.heightFn hconn ν k Q₂ x_m)]
    apply htie x
    rwa [abs_sub_comm, abs_sub_comm (P.heightFn hconn ν k Q₁ x_m)]

/-- At any tie-broken maximizer `x_m` of `|φ_{Q₁} - φ_{Q₂}|` with `Q₁ ≠ Q₂` and matching
boundary heights, `x_m` is flippable in `Q₁` or in `Q₂`. -/
theorem isFlippableVertex_or_of_tieBroken_maxDiff (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q₁ Q₂ : P.Tiling} (hne : Q₁ ≠ Q₂)
    (hb : ∀ b : P.boundaryVertices,
      P.heightFn hconn ν k Q₁ (P.boundaryToVertex b) =
        P.heightFn hconn ν k Q₂ (P.boundaryToVertex b))
    {x_m : P.vertices}
    (hmax : ∀ x : P.vertices,
      |P.heightFn hconn ν k Q₁ x - P.heightFn hconn ν k Q₂ x| ≤
        |P.heightFn hconn ν k Q₁ x_m - P.heightFn hconn ν k Q₂ x_m|)
    (htie : ∀ x : P.vertices,
      |P.heightFn hconn ν k Q₁ x - P.heightFn hconn ν k Q₂ x| =
        |P.heightFn hconn ν k Q₁ x_m - P.heightFn hconn ν k Q₂ x_m| →
      max (P.heightFn hconn ν k Q₁ x) (P.heightFn hconn ν k Q₂ x) ≤
        max (P.heightFn hconn ν k Q₁ x_m) (P.heightFn hconn ν k Q₂ x_m)) :
    P.IsFlippableVertex hconn ν k Q₁ x_m ∨ P.IsFlippableVertex hconn ν k Q₂ x_m := by
  have hne_fn : P.heightFn hconn ν k Q₁ ≠ P.heightFn hconn ν k Q₂ :=
    fun h ↦ hne (P.heightFn_injective hD hk hC hu hconn ν h)
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hne_fn
  have hpos : 0 < |P.heightFn hconn ν k Q₁ x_m - P.heightFn hconn ν k Q₂ x_m| :=
    lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hy)) (hmax y)
  rcases lt_trichotomy (P.heightFn hconn ν k Q₁ x_m) (P.heightFn hconn ν k Q₂ x_m) with
      h12 | heq | h21
  · exact Or.inr (P.isFlippableVertex_right_of_tieBroken_maxDiff hD hk hC hu hconn ν hb hmax htie
      h12)
  · exfalso
    rw [heq, sub_self, abs_zero] at hpos
    exact lt_irrefl _ hpos
  · exact Or.inl (P.isFlippableVertex_left_of_tieBroken_maxDiff hD hk hC hu hconn ν hb hmax htie
      h21)

/-- **Repaired Lemma 3.6** (`lm:max`, `potential1.tex:673-711`): given distinct tilings `Q₁ ≠ Q₂`
with identical boundary heights, there exists a vertex `x_m` maximizing `|φ_{Q₁}(x) - φ_{Q₂}(x)|`
and breaking ties by maximizing `max (φ_{Q₁}(x)) (φ_{Q₂}(x))`; at this vertex `x_m`, a flip
is valid in `Q₁` whenever `φ_{Q₂}(x_m) < φ_{Q₁}(x_m)`, valid in `Q₂` whenever
`φ_{Q₁}(x_m) < φ_{Q₂}(x_m)`, and in particular valid in at least one of `Q₁, Q₂`. -/
theorem exists_flip_at_tieBroken_maxDiff (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q₁ Q₂ : P.Tiling} (hne : Q₁ ≠ Q₂)
    (hb : ∀ b : P.boundaryVertices,
      P.heightFn hconn ν k Q₁ (P.boundaryToVertex b) =
        P.heightFn hconn ν k Q₂ (P.boundaryToVertex b)) :
    ∃ x_m : P.vertices,
      (∀ x : P.vertices,
        |P.heightFn hconn ν k Q₁ x - P.heightFn hconn ν k Q₂ x| ≤
          |P.heightFn hconn ν k Q₁ x_m - P.heightFn hconn ν k Q₂ x_m|) ∧
      (∀ x : P.vertices,
        |P.heightFn hconn ν k Q₁ x - P.heightFn hconn ν k Q₂ x| =
          |P.heightFn hconn ν k Q₁ x_m - P.heightFn hconn ν k Q₂ x_m| →
        max (P.heightFn hconn ν k Q₁ x) (P.heightFn hconn ν k Q₂ x) ≤
          max (P.heightFn hconn ν k Q₁ x_m) (P.heightFn hconn ν k Q₂ x_m)) ∧
      (P.heightFn hconn ν k Q₂ x_m < P.heightFn hconn ν k Q₁ x_m →
        P.IsFlippableVertex hconn ν k Q₁ x_m) ∧
      (P.heightFn hconn ν k Q₁ x_m < P.heightFn hconn ν k Q₂ x_m →
        P.IsFlippableVertex hconn ν k Q₂ x_m) ∧
      (P.IsFlippableVertex hconn ν k Q₁ x_m ∨ P.IsFlippableVertex hconn ν k Q₂ x_m) := by
  have hneV : (Finset.univ : Finset P.vertices).Nonempty := ⟨P.boundaryToVertex ν, mem_univ _⟩
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image (Finset.univ : Finset P.vertices)
    (fun x ↦ |P.heightFn hconn ν k Q₁ x - P.heightFn hconn ν k Q₂ x|) hneV
  let S : Finset P.vertices := Finset.univ.filter fun x ↦
    |P.heightFn hconn ν k Q₁ x - P.heightFn hconn ν k Q₂ x| =
      |P.heightFn hconn ν k Q₁ x₀ - P.heightFn hconn ν k Q₂ x₀|
  have hx₀S : x₀ ∈ S := mem_filter.mpr ⟨mem_univ _, rfl⟩
  obtain ⟨x_m, hxmS, hxm_tie⟩ := Finset.exists_max_image S
    (fun x ↦ max (P.heightFn hconn ν k Q₁ x) (P.heightFn hconn ν k Q₂ x)) ⟨x₀, hx₀S⟩
  have hxm_eq : |P.heightFn hconn ν k Q₁ x_m - P.heightFn hconn ν k Q₂ x_m| =
      |P.heightFn hconn ν k Q₁ x₀ - P.heightFn hconn ν k Q₂ x₀| := (mem_filter.mp hxmS).2
  have hmax : ∀ x : P.vertices,
      |P.heightFn hconn ν k Q₁ x - P.heightFn hconn ν k Q₂ x| ≤
        |P.heightFn hconn ν k Q₁ x_m - P.heightFn hconn ν k Q₂ x_m| := fun x ↦ by
    rw [hxm_eq]; exact hx₀ x (mem_univ x)
  have htie : ∀ x : P.vertices,
      |P.heightFn hconn ν k Q₁ x - P.heightFn hconn ν k Q₂ x| =
        |P.heightFn hconn ν k Q₁ x_m - P.heightFn hconn ν k Q₂ x_m| →
      max (P.heightFn hconn ν k Q₁ x) (P.heightFn hconn ν k Q₂ x) ≤
        max (P.heightFn hconn ν k Q₁ x_m) (P.heightFn hconn ν k Q₂ x_m) := fun x hx ↦
    hxm_tie x (mem_filter.mpr ⟨mem_univ _, hx.trans hxm_eq⟩)
  exact ⟨x_m, hmax, htie,
    fun h ↦ P.isFlippableVertex_left_of_tieBroken_maxDiff hD hk hC hu hconn ν hb hmax htie h,
    fun h ↦ P.isFlippableVertex_right_of_tieBroken_maxDiff hD hk hC hu hconn ν hb hmax htie h,
    P.isFlippableVertex_or_of_tieBroken_maxDiff hD hk hC hu hconn ν hne hb hmax htie⟩

/-- Repaired Lemma 3.6 specialized to two tilings in the same connected component of `Ā_P`. -/
theorem exists_flip_at_tieBroken_maxDiff_of_reachable (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q₁ Q₂ : P.Tiling} (hne : Q₁ ≠ Q₂)
    (hreach : (P.undirectedFlipGraph hD hk hC hu hconn ν).Reachable Q₁ Q₂) :
    ∃ x_m : P.vertices,
      (∀ x : P.vertices,
        |P.heightFn hconn ν k Q₁ x - P.heightFn hconn ν k Q₂ x| ≤
          |P.heightFn hconn ν k Q₁ x_m - P.heightFn hconn ν k Q₂ x_m|) ∧
      (∀ x : P.vertices,
        |P.heightFn hconn ν k Q₁ x - P.heightFn hconn ν k Q₂ x| =
          |P.heightFn hconn ν k Q₁ x_m - P.heightFn hconn ν k Q₂ x_m| →
        max (P.heightFn hconn ν k Q₁ x) (P.heightFn hconn ν k Q₂ x) ≤
          max (P.heightFn hconn ν k Q₁ x_m) (P.heightFn hconn ν k Q₂ x_m)) ∧
      (P.heightFn hconn ν k Q₂ x_m < P.heightFn hconn ν k Q₁ x_m →
        P.IsFlippableVertex hconn ν k Q₁ x_m) ∧
      (P.heightFn hconn ν k Q₁ x_m < P.heightFn hconn ν k Q₂ x_m →
        P.IsFlippableVertex hconn ν k Q₂ x_m) ∧
      (P.IsFlippableVertex hconn ν k Q₁ x_m ∨ P.IsFlippableVertex hconn ν k Q₂ x_m) :=
  P.exists_flip_at_tieBroken_maxDiff hD hk hC hu hconn ν hne
    (P.heightFn_boundary_eq_of_reachable hD hk hC hu hconn ν hreach)

/-- Characterization of the flip-accessibility order `flipLe` by pointwise height inequality for
tilings agreeing on `∂P`: `Q₁ ≤_flip Q₂` iff `φ_{Q₂} ≤ φ_{Q₁}` pointwise. -/
theorem flipLe_iff_heightFn_le_of_boundary_eq (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q₁ Q₂ : P.Tiling}
    (hb : ∀ b : P.boundaryVertices,
      P.heightFn hconn ν k Q₁ (P.boundaryToVertex b) =
        P.heightFn hconn ν k Q₂ (P.boundaryToVertex b)) :
    P.flipLe hD hk hC hu hconn ν Q₁ Q₂ ↔
      ∀ v : P.vertices, P.heightFn hconn ν k Q₂ v ≤ P.heightFn hconn ν k Q₁ v := by
  constructor
  · exact fun hle v ↦ P.heightFn_le_of_flipLe hD hk hC hu hconn ν hle v
  · intro hle
    suffices h : ∀ n : ℕ, ∀ Q : P.Tiling,
        (∀ b : P.boundaryVertices,
          P.heightFn hconn ν k Q (P.boundaryToVertex b) =
            P.heightFn hconn ν k Q₂ (P.boundaryToVertex b)) →
        (∀ v : P.vertices, P.heightFn hconn ν k Q₂ v ≤ P.heightFn hconn ν k Q v) →
        (P.heightSum hconn ν k Q - P.heightSum hconn ν k Q₂).toNat = n →
        P.flipLe hD hk hC hu hconn ν Q Q₂ by
      exact h _ Q₁ hb hle rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Q hbQ hleQ hn
      by_cases heq : Q = Q₂
      · subst heq
        rw [flipLe_def]
      · obtain ⟨x_m, hmax, _, hflipL, _, _⟩ :=
          P.exists_flip_at_tieBroken_maxDiff hD hk hC hu hconn ν heq hbQ
        have hne_fn : P.heightFn hconn ν k Q ≠ P.heightFn hconn ν k Q₂ :=
          fun h ↦ heq (P.heightFn_injective hD hk hC hu hconn ν h)
        obtain ⟨y, hy⟩ := Function.ne_iff.mp hne_fn
        have hy_le : P.heightFn hconn ν k Q₂ y ≤ P.heightFn hconn ν k Q y := hleQ y
        have hpos_m : 0 < |P.heightFn hconn ν k Q x_m - P.heightFn hconn ν k Q₂ x_m| :=
          lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hy)) (hmax y)
        have hxm_le : P.heightFn hconn ν k Q₂ x_m ≤ P.heightFn hconn ν k Q x_m := hleQ x_m
        have hlt_xm : P.heightFn hconn ν k Q₂ x_m < P.heightFn hconn ν k Q x_m := by
          rw [abs_of_nonneg (sub_nonneg.mpr hxm_le)] at hpos_m
          omega
        have hx : P.IsFlippableVertex hconn ν k Q x_m := hflipL hlt_xm
        let Q' := P.flipTiling hD hk hC hu hconn ν Q x_m hx
        have hadj : (P.flipGraph hD hk hC hu hconn ν).Adj Q Q' :=
          (P.flipGraph_adj hD hk hC hu hconn ν Q Q').mpr ⟨x_m, hx, rfl⟩
        have hbQ' : ∀ b : P.boundaryVertices,
            P.heightFn hconn ν k Q' (P.boundaryToVertex b) =
              P.heightFn hconn ν k Q₂ (P.boundaryToVertex b) := fun b ↦ by
          rw [P.heightFn_boundary_eq_of_flipLe hD hk hC hu hconn ν
            ((P.flipLe_def hD hk hC hu hconn ν Q Q').mpr (Relation.ReflTransGen.single hadj)) b,
            hbQ b]
        obtain ⟨c, hc, _⟩ := (P.mem_vertices_iff).mp x_m.2
        have h3 : 3 ≤ k := by rw [← hk.cell_length hc]; exact c.three_le_length hD
        have hdvd := P.heightFn_sub_dvd_k hD hk hC hu hconn ν Q Q₂ x_m
        obtain ⟨m, hm⟩ := hdvd
        have hm_pos : 0 < m := by
          by_contra hm0
          push Not at hm0
          have : (k : ℤ) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hm0
          omega
        have hk_le : (k : ℤ) ≤ P.heightFn hconn ν k Q x_m - P.heightFn hconn ν k Q₂ x_m := by
          calc (k : ℤ) = (k : ℤ) * 1 := (mul_one _).symm
            _ ≤ (k : ℤ) * m := mul_le_mul_of_nonneg_left (by omega) (by omega)
            _ = P.heightFn hconn ν k Q x_m - P.heightFn hconn ν k Q₂ x_m := hm.symm
        have hleQ' : ∀ v : P.vertices, P.heightFn hconn ν k Q₂ v ≤ P.heightFn hconn ν k Q' v := by
          intro v
          dsimp only [Q']
          rw [P.heightFn_flipTiling hD hk hC hu hconn ν Q x_m hx v]
          split_ifs with hvx
          · subst hvx; omega
          · exact hleQ v
        have hsum_le : P.heightSum hconn ν k Q₂ ≤ P.heightSum hconn ν k Q' := by
          rw [heightSum_def, heightSum_def]
          exact Finset.sum_le_sum fun v _ ↦ hleQ' v
        have hsum_Q' : P.heightSum hconn ν k Q' = P.heightSum hconn ν k Q - (k : ℤ) :=
          P.heightSum_flipTiling hD hk hC hu hconn ν Q x_m hx
        have hlt_n : (P.heightSum hconn ν k Q' - P.heightSum hconn ν k Q₂).toNat < n := by
          omega
        have hrest := ih _ hlt_n Q' hbQ' hleQ' rfl
        rw [flipLe_def] at hrest ⊢
        exact Relation.ReflTransGen.head hadj hrest

/-- For two tilings in the same connected component of `Ā_P`, `Q₁ ≤_flip Q₂` iff `φ_{Q₂} ≤ φ_{Q₁}`
pointwise. -/
theorem flipLe_iff_heightFn_le_of_reachable (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q₁ Q₂ : P.Tiling}
    (hreach : (P.undirectedFlipGraph hD hk hC hu hconn ν).Reachable Q₁ Q₂) :
    P.flipLe hD hk hC hu hconn ν Q₁ Q₂ ↔
      ∀ v : P.vertices, P.heightFn hconn ν k Q₂ v ≤ P.heightFn hconn ν k Q₁ v :=
  P.flipLe_iff_heightFn_le_of_boundary_eq hD hk hC hu hconn ν
    (P.heightFn_boundary_eq_of_reachable hD hk hC hu hconn ν hreach)

/-- For a full polycell, `Q₁ ≤_flip Q₂` iff `φ_{Q₂} ≤ φ_{Q₁}` pointwise. -/
theorem flipLe_iff_heightFn_le_of_isFull (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (hfull : P.IsFull) (ν : P.boundaryVertices) (Q₁ Q₂ : P.Tiling) :
    P.flipLe hD hk hC hu hconn ν Q₁ Q₂ ↔
      ∀ v : P.vertices, P.heightFn hconn ν k Q₂ v ≤ P.heightFn hconn ν k Q₁ v :=
  P.flipLe_iff_heightFn_le_of_boundary_eq hD hk hC hu hconn ν
    (P.heightFn_boundary_eq_of_isFull hD hk hC hu hconn hfull ν Q₁ Q₂)

/-! ### Lemma 3.7: Pointwise `max` and `min` of height functions -/

private lemma edge_diff_max_min_mem {k : ℕ} (h3 : 3 ≤ k) {a₁ b₁ a₂ b₂ : ℤ}
    (hdvd : (k : ℤ) ∣ a₁ - a₂)
    (h1 : b₁ - a₁ = 1 - (k : ℤ) ∨ b₁ - a₁ = 1)
    (h2 : b₂ - a₂ = 1 - (k : ℤ) ∨ b₂ - a₂ = 1) :
    (max b₁ b₂ - max a₁ a₂ = 1 - (k : ℤ) ∨ max b₁ b₂ - max a₁ a₂ = 1) ∧
      (min b₁ b₂ - min a₁ a₂ = 1 - (k : ℤ) ∨ min b₁ b₂ - min a₁ a₂ = 1) := by
  obtain ⟨m, hm⟩ := hdvd
  rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
  · have hm_neg : m ≤ -1 := by
      by_contra hm0
      push Not at hm0
      have : 0 ≤ (k : ℤ) * m := mul_nonneg (by omega) (by omega)
      omega
    have hk_le : a₁ + (k : ℤ) ≤ a₂ := by
      have : (k : ℤ) * m ≤ -(k : ℤ) := by
        calc (k : ℤ) * m ≤ (k : ℤ) * (-1) := mul_le_mul_of_nonneg_left hm_neg (by omega)
          _ = -(k : ℤ) := by ring
      omega
    have hb_le : b₁ ≤ b₂ := by rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
    rw [max_eq_right (le_of_lt hlt), max_eq_right hb_le,
      min_eq_left (le_of_lt hlt), min_eq_left hb_le]
    exact ⟨h2, h1⟩
  · subst heq
    rw [max_self, min_self]
    constructor
    · rcases le_total b₁ b₂ with hb | hb
      · rw [max_eq_right hb]; exact h2
      · rw [max_eq_left hb]; exact h1
    · rcases le_total b₁ b₂ with hb | hb
      · rw [min_eq_left hb]; exact h1
      · rw [min_eq_right hb]; exact h2
  · have hm_pos : 1 ≤ m := by
      by_contra hm0
      push Not at hm0
      have : (k : ℤ) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
    have hk_le : a₂ + (k : ℤ) ≤ a₁ := by
      have : (k : ℤ) ≤ (k : ℤ) * m := by
        calc (k : ℤ) = (k : ℤ) * 1 := (mul_one _).symm
          _ ≤ (k : ℤ) * m := mul_le_mul_of_nonneg_left hm_pos (by omega)
      omega
    have hb_le : b₂ ≤ b₁ := by rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
    rw [max_eq_left (le_of_lt hgt), max_eq_left hb_le,
      min_eq_right (le_of_lt hgt), min_eq_right hb_le]
    exact ⟨h1, h2⟩

/-- The tiling whose height function is the pointwise maximum `fun v ↦ max (φ_{Q₁} v) (φ_{Q₂} v)`
(`potential1.tex:721-736`). -/
noncomputable def maxTiling (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q₁ Q₂ : P.Tiling) : P.Tiling :=
  P.tilingOfHeightFn hD hk hC hu
    (fun v ↦ max (P.heightFn hconn ν k Q₁ v) (P.heightFn hconn ν k Q₂ v))
    (fun u v huv ↦ by
      have h1 := P.heightFn_edge hD hk hC hu hconn ν Q₁ (P.boundary_subset_edges huv)
      have h2 := P.heightFn_edge hD hk hC hu hconn ν Q₂ (P.boundary_subset_edges huv)
      rw [P.tilingFlow_of_mem_boundary k Q₁ huv] at h1
      rw [P.tilingFlow_of_mem_boundary k Q₂ huv] at h2
      omega)
    (fun u v huv ↦ by
      obtain ⟨c, hc, _⟩ := (P.mem_edges_iff).mp huv
      have h3 : 3 ≤ k := by rw [← hk.cell_length hc]; exact c.three_le_length hD
      have h1 := P.heightFn_edge hD hk hC hu hconn ν Q₁ huv
      have h2 := P.heightFn_edge hD hk hC hu hconn ν Q₂ huv
      exact (edge_diff_max_min_mem h3
        (P.heightFn_sub_dvd_k hD hk hC hu hconn ν Q₁ Q₂ u)
        (h1 ▸ P.tilingFlow_mem_values k Q₁ huv)
        (h2 ▸ P.tilingFlow_mem_values k Q₂ huv)).1)

/-- The height function of `maxTiling Q₁ Q₂` is `fun v ↦ max (φ_{Q₁} v) (φ_{Q₂} v)`. -/
theorem heightFn_maxTiling (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q₁ Q₂ : P.Tiling) :
    P.heightFn hconn ν k (P.maxTiling hD hk hC hu hconn ν Q₁ Q₂) =
      fun v ↦ max (P.heightFn hconn ν k Q₁ v) (P.heightFn hconn ν k Q₂ v) := by
  have hroot : max (P.heightFn hconn ν k Q₁ (P.boundaryToVertex ν))
      (P.heightFn hconn ν k Q₂ (P.boundaryToVertex ν)) = 0 := by
    simp [P.heightFn_root hD hk hC hu hconn ν]
  exact P.heightFn_tilingOfHeightFn hD hk hC hu hconn ν _ hroot _ _

/-- Pointwise height evaluation of `maxTiling Q₁ Q₂`. -/
@[simp] theorem heightFn_maxTiling_apply (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q₁ Q₂ : P.Tiling) (v : P.vertices) :
    P.heightFn hconn ν k (P.maxTiling hD hk hC hu hconn ν Q₁ Q₂) v =
      max (P.heightFn hconn ν k Q₁ v) (P.heightFn hconn ν k Q₂ v) :=
  congrFun (P.heightFn_maxTiling hD hk hC hu hconn ν Q₁ Q₂) v

/-- **Lemma 3.7 (max part)** (`lem:`, `potential1.tex:721-726`): `max (φ_{Q₁}, φ_{Q₂})` is the
height function of a tiling of `P`. -/
theorem exists_tiling_max_heightFn (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q₁ Q₂ : P.Tiling) :
    ∃ Q : P.Tiling, P.heightFn hconn ν k Q =
      fun v ↦ max (P.heightFn hconn ν k Q₁ v) (P.heightFn hconn ν k Q₂ v) :=
  ⟨P.maxTiling hD hk hC hu hconn ν Q₁ Q₂, P.heightFn_maxTiling hD hk hC hu hconn ν Q₁ Q₂⟩

/-- The tiling whose height function is the pointwise minimum `fun v ↦ min (φ_{Q₁} v) (φ_{Q₂} v)`
(`potential1.tex:721-736`). -/
noncomputable def minTiling (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q₁ Q₂ : P.Tiling) : P.Tiling :=
  P.tilingOfHeightFn hD hk hC hu
    (fun v ↦ min (P.heightFn hconn ν k Q₁ v) (P.heightFn hconn ν k Q₂ v))
    (fun u v huv ↦ by
      have h1 := P.heightFn_edge hD hk hC hu hconn ν Q₁ (P.boundary_subset_edges huv)
      have h2 := P.heightFn_edge hD hk hC hu hconn ν Q₂ (P.boundary_subset_edges huv)
      rw [P.tilingFlow_of_mem_boundary k Q₁ huv] at h1
      rw [P.tilingFlow_of_mem_boundary k Q₂ huv] at h2
      omega)
    (fun u v huv ↦ by
      obtain ⟨c, hc, _⟩ := (P.mem_edges_iff).mp huv
      have h3 : 3 ≤ k := by rw [← hk.cell_length hc]; exact c.three_le_length hD
      have h1 := P.heightFn_edge hD hk hC hu hconn ν Q₁ huv
      have h2 := P.heightFn_edge hD hk hC hu hconn ν Q₂ huv
      exact (edge_diff_max_min_mem h3
        (P.heightFn_sub_dvd_k hD hk hC hu hconn ν Q₁ Q₂ u)
        (h1 ▸ P.tilingFlow_mem_values k Q₁ huv)
        (h2 ▸ P.tilingFlow_mem_values k Q₂ huv)).2)

/-- The height function of `minTiling Q₁ Q₂` is `fun v ↦ min (φ_{Q₁} v) (φ_{Q₂} v)`. -/
theorem heightFn_minTiling (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q₁ Q₂ : P.Tiling) :
    P.heightFn hconn ν k (P.minTiling hD hk hC hu hconn ν Q₁ Q₂) =
      fun v ↦ min (P.heightFn hconn ν k Q₁ v) (P.heightFn hconn ν k Q₂ v) := by
  have hroot : min (P.heightFn hconn ν k Q₁ (P.boundaryToVertex ν))
      (P.heightFn hconn ν k Q₂ (P.boundaryToVertex ν)) = 0 := by
    simp [P.heightFn_root hD hk hC hu hconn ν]
  exact P.heightFn_tilingOfHeightFn hD hk hC hu hconn ν _ hroot _ _

/-- Pointwise height evaluation of `minTiling Q₁ Q₂`. -/
@[simp] theorem heightFn_minTiling_apply (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q₁ Q₂ : P.Tiling) (v : P.vertices) :
    P.heightFn hconn ν k (P.minTiling hD hk hC hu hconn ν Q₁ Q₂) v =
      min (P.heightFn hconn ν k Q₁ v) (P.heightFn hconn ν k Q₂ v) :=
  congrFun (P.heightFn_minTiling hD hk hC hu hconn ν Q₁ Q₂) v

/-- **Lemma 3.7 (min part)** (`lem:`, `potential1.tex:721-726`): `min (φ_{Q₁}, φ_{Q₂})` is the
height function of a tiling of `P`. -/
theorem exists_tiling_min_heightFn (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q₁ Q₂ : P.Tiling) :
    ∃ Q : P.Tiling, P.heightFn hconn ν k Q =
      fun v ↦ min (P.heightFn hconn ν k Q₁ v) (P.heightFn hconn ν k Q₂ v) :=
  ⟨P.minTiling hD hk hC hu hconn ν Q₁ Q₂, P.heightFn_minTiling hD hk hC hu hconn ν Q₁ Q₂⟩

/-! ### Theorem 3.8: Distributive lattice structures -/

/-- Directed flip reachability preserves connected components of `Ā_P`. -/
theorem connectedComponentMk_eq_of_flipLe (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q₁ Q₂ : P.Tiling}
    (hle : P.flipLe hD hk hC hu hconn ν Q₁ Q₂) :
    (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Q₁ =
      (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Q₂ :=
  SimpleGraph.ConnectedComponent.sound (P.reachable_of_flipLe hD hk hC hu hconn ν hle)

/-- `maxTiling Q₁ Q₂` lies flip-below `Q₁` when `Q₁, Q₂` agree on `∂P`. -/
theorem flipLe_maxTiling_left (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q₁ Q₂ : P.Tiling}
    (hb : ∀ b : P.boundaryVertices,
      P.heightFn hconn ν k Q₁ (P.boundaryToVertex b) =
        P.heightFn hconn ν k Q₂ (P.boundaryToVertex b)) :
    P.flipLe hD hk hC hu hconn ν (P.maxTiling hD hk hC hu hconn ν Q₁ Q₂) Q₁ := by
  refine (P.flipLe_iff_heightFn_le_of_boundary_eq hD hk hC hu hconn ν ?_).mpr ?_
  · intro b
    rw [P.heightFn_maxTiling_apply, hb b, max_self]
  · intro v
    rw [P.heightFn_maxTiling_apply]
    exact le_max_left _ _

/-- `minTiling Q₁ Q₂` lies flip-above `Q₁` when `Q₁, Q₂` agree on `∂P`. -/
theorem flipLe_minTiling_left (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q₁ Q₂ : P.Tiling}
    (hb : ∀ b : P.boundaryVertices,
      P.heightFn hconn ν k Q₁ (P.boundaryToVertex b) =
        P.heightFn hconn ν k Q₂ (P.boundaryToVertex b)) :
    P.flipLe hD hk hC hu hconn ν Q₁ (P.minTiling hD hk hC hu hconn ν Q₁ Q₂) := by
  refine (P.flipLe_iff_heightFn_le_of_boundary_eq hD hk hC hu hconn ν ?_).mpr ?_
  · intro b
    rw [P.heightFn_minTiling_apply, hb b, min_self]
  · intro v
    rw [P.heightFn_minTiling_apply]
    exact min_le_left _ _

/-- Connected components of `Ā_P` are closed under `maxTiling`. -/
theorem maxTiling_mem_component (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices)
    {C : (P.undirectedFlipGraph hD hk hC hu hconn ν).ConnectedComponent} {Q₁ Q₂ : P.Tiling}
    (h1 : (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Q₁ = C)
    (h2 : (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Q₂ = C) :
    (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk
      (P.maxTiling hD hk hC hu hconn ν Q₁ Q₂) = C := by
  have hreach : (P.undirectedFlipGraph hD hk hC hu hconn ν).Reachable Q₁ Q₂ :=
    SimpleGraph.ConnectedComponent.exact (h1.trans h2.symm)
  have hle := P.flipLe_maxTiling_left hD hk hC hu hconn ν
    (P.heightFn_boundary_eq_of_reachable hD hk hC hu hconn ν hreach)
  exact (P.connectedComponentMk_eq_of_flipLe hD hk hC hu hconn ν hle).trans h1

/-- Connected components of `Ā_P` are closed under `minTiling`. -/
theorem minTiling_mem_component (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices)
    {C : (P.undirectedFlipGraph hD hk hC hu hconn ν).ConnectedComponent} {Q₁ Q₂ : P.Tiling}
    (h1 : (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Q₁ = C)
    (h2 : (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Q₂ = C) :
    (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk
      (P.minTiling hD hk hC hu hconn ν Q₁ Q₂) = C := by
  have hreach : (P.undirectedFlipGraph hD hk hC hu hconn ν).Reachable Q₁ Q₂ :=
    SimpleGraph.ConnectedComponent.exact (h1.trans h2.symm)
  have hle := P.flipLe_minTiling_left hD hk hC hu hconn ν
    (P.heightFn_boundary_eq_of_reachable hD hk hC hu hconn ν hreach)
  exact (P.connectedComponentMk_eq_of_flipLe hD hk hC hu hconn ν hle).symm.trans h1

/-- **Theorem 3.8 (per connected component)** (`th:lattice`, `potential1.tex:738-751`):
on each connected component `C` of `Ā_P`, the flip-accessibility order `flipLe` induces a
`DistribLattice` with `Q₁ ⊓ Q₂ = maxTiling Q₁ Q₂` and `Q₁ ⊔ Q₂ = minTiling Q₁ Q₂`. -/
@[instance_reducible]
noncomputable def componentDistribLattice (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices)
    (C : (P.undirectedFlipGraph hD hk hC hu hconn ν).ConnectedComponent) :
    DistribLattice
      { Q : P.Tiling //
        (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Q = C } :=
  let _ : LE { Q : P.Tiling //
      (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Q = C } :=
    ⟨fun Q₁ Q₂ ↦ P.flipLe hD hk hC hu hconn ν Q₁.1 Q₂.1⟩
  let _ : LT { Q : P.Tiling //
      (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Q = C } :=
    ⟨fun Q₁ Q₂ ↦ P.flipLe hD hk hC hu hconn ν Q₁.1 Q₂.1 ∧
      ¬ P.flipLe hD hk hC hu hconn ν Q₂.1 Q₁.1⟩
  let _ : Max { Q : P.Tiling //
      (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Q = C } :=
    ⟨fun Q₁ Q₂ ↦ ⟨P.minTiling hD hk hC hu hconn ν Q₁.1 Q₂.1,
      P.minTiling_mem_component hD hk hC hu hconn ν Q₁.2 Q₂.2⟩⟩
  let _ : Min { Q : P.Tiling //
      (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Q = C } :=
    ⟨fun Q₁ Q₂ ↦ ⟨P.maxTiling hD hk hC hu hconn ν Q₁.1 Q₂.1,
      P.maxTiling_mem_component hD hk hC hu hconn ν Q₁.2 Q₂.2⟩⟩
  Function.Injective.distribLattice
    (fun Q ↦ OrderDual.toDual (P.heightFn hconn ν k Q.1))
    (fun _ _ h ↦ Subtype.ext (P.heightFn_injective hD hk hC hu hconn ν
      (OrderDual.toDual.injective h)))
    (fun {Q₁ Q₂} ↦ by
      have hreach : (P.undirectedFlipGraph hD hk hC hu hconn ν).Reachable Q₁.1 Q₂.1 :=
        SimpleGraph.ConnectedComponent.exact (Q₁.2.trans Q₂.2.symm)
      rw [OrderDual.toDual_le_toDual]
      exact (P.flipLe_iff_heightFn_le_of_reachable hD hk hC hu hconn ν hreach).symm)
    (fun {Q₁ Q₂} ↦ by
      have hreach12 : (P.undirectedFlipGraph hD hk hC hu hconn ν).Reachable Q₁.1 Q₂.1 :=
        SimpleGraph.ConnectedComponent.exact (Q₁.2.trans Q₂.2.symm)
      have hreach21 := hreach12.symm
      rw [lt_iff_le_not_ge, OrderDual.toDual_le_toDual, OrderDual.toDual_le_toDual,
        Pi.le_def, Pi.le_def,
        ← P.flipLe_iff_heightFn_le_of_reachable hD hk hC hu hconn ν hreach12,
        ← P.flipLe_iff_heightFn_le_of_reachable hD hk hC hu hconn ν hreach21]
      rfl)
    (fun Q₁ Q₂ ↦ by
      apply OrderDual.ofDual.injective
      funext v
      change P.heightFn hconn ν k (P.minTiling hD hk hC hu hconn ν Q₁.1 Q₂.1) v =
        min (P.heightFn hconn ν k Q₁.1 v) (P.heightFn hconn ν k Q₂.1 v)
      exact P.heightFn_minTiling_apply hD hk hC hu hconn ν Q₁.1 Q₂.1 v)
    (fun Q₁ Q₂ ↦ by
      apply OrderDual.ofDual.injective
      funext v
      change P.heightFn hconn ν k (P.maxTiling hD hk hC hu hconn ν Q₁.1 Q₂.1) v =
        max (P.heightFn hconn ν k Q₁.1 v) (P.heightFn hconn ν k Q₂.1 v)
      exact P.heightFn_maxTiling_apply hD hk hC hu hconn ν Q₁.1 Q₂.1 v)

/-- In `componentDistribLattice`, `≤` coincides with `flipLe` on underlying tilings. -/
@[simp] theorem componentDistribLattice_le_iff (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices)
    (C : (P.undirectedFlipGraph hD hk hC hu hconn ν).ConnectedComponent)
    (Q₁ Q₂ : { Q : P.Tiling //
      (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Q = C }) :
    @LE.le _ (P.componentDistribLattice hD hk hC hu hconn ν C).toLE Q₁ Q₂ ↔
      P.flipLe hD hk hC hu hconn ν Q₁.1 Q₂.1 := by
  exact Iff.rfl

/-- In `componentDistribLattice`, the join `⊔` has underlying tiling `minTiling`. -/
@[simp] theorem componentDistribLattice_sup_val (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices)
    (C : (P.undirectedFlipGraph hD hk hC hu hconn ν).ConnectedComponent)
    (Q₁ Q₂ : { Q : P.Tiling //
      (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Q = C }) :
    (@Max.max _ (P.componentDistribLattice hD hk hC hu hconn ν C).toMax Q₁ Q₂).1 =
      P.minTiling hD hk hC hu hconn ν Q₁.1 Q₂.1 := by
  rfl

/-- In `componentDistribLattice`, the meet `⊓` has underlying tiling `maxTiling`. -/
@[simp] theorem componentDistribLattice_inf_val (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices)
    (C : (P.undirectedFlipGraph hD hk hC hu hconn ν).ConnectedComponent)
    (Q₁ Q₂ : { Q : P.Tiling //
      (P.undirectedFlipGraph hD hk hC hu hconn ν).connectedComponentMk Q = C }) :
    (@Min.min _ (P.componentDistribLattice hD hk hC hu hconn ν C).toMin Q₁ Q₂).1 =
      P.maxTiling hD hk hC hu hconn ν Q₁.1 Q₂.1 := by
  rfl

/-- **Theorem 3.8 (full polycells)** (`th:lattice`, `potential1.tex:738-751`): when `P` is full,
the flip-accessibility order `flipLe` induces a `DistribLattice` on all of `P.Tiling`, with
`Q₁ ⊓ Q₂ = maxTiling Q₁ Q₂` and `Q₁ ⊔ Q₂ = minTiling Q₁ Q₂`. -/
@[instance_reducible]
noncomputable def fullFlipDistribLattice (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (hfull : P.IsFull) (ν : P.boundaryVertices) :
    DistribLattice P.Tiling :=
  let _ : LE P.Tiling := ⟨P.flipLe hD hk hC hu hconn ν⟩
  let _ : LT P.Tiling := ⟨fun Q₁ Q₂ ↦
    P.flipLe hD hk hC hu hconn ν Q₁ Q₂ ∧ ¬ P.flipLe hD hk hC hu hconn ν Q₂ Q₁⟩
  let _ : Max P.Tiling := ⟨P.minTiling hD hk hC hu hconn ν⟩
  let _ : Min P.Tiling := ⟨P.maxTiling hD hk hC hu hconn ν⟩
  Function.Injective.distribLattice
    (fun Q ↦ OrderDual.toDual (P.heightFn hconn ν k Q))
    (fun _ _ h ↦ P.heightFn_injective hD hk hC hu hconn ν (OrderDual.toDual.injective h))
    (fun {Q₁ Q₂} ↦ by
      rw [OrderDual.toDual_le_toDual, Pi.le_def]
      exact (P.flipLe_iff_heightFn_le_of_isFull hD hk hC hu hconn hfull ν Q₁ Q₂).symm)
    (fun {Q₁ Q₂} ↦ by
      rw [lt_iff_le_not_ge, OrderDual.toDual_le_toDual, OrderDual.toDual_le_toDual,
        Pi.le_def, Pi.le_def,
        ← P.flipLe_iff_heightFn_le_of_isFull hD hk hC hu hconn hfull ν Q₁ Q₂,
        ← P.flipLe_iff_heightFn_le_of_isFull hD hk hC hu hconn hfull ν Q₂ Q₁]
      rfl)
    (fun Q₁ Q₂ ↦ by
      apply OrderDual.ofDual.injective
      funext v
      exact P.heightFn_minTiling_apply hD hk hC hu hconn ν Q₁ Q₂ v)
    (fun Q₁ Q₂ ↦ by
      apply OrderDual.ofDual.injective
      funext v
      exact P.heightFn_maxTiling_apply hD hk hC hu hconn ν Q₁ Q₂ v)

/-- In `fullFlipDistribLattice`, `≤` coincides with `flipLe`. -/
@[simp] theorem fullFlipDistribLattice_le_iff (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (hfull : P.IsFull) (ν : P.boundaryVertices) (Q₁ Q₂ : P.Tiling) :
    @LE.le _ (P.fullFlipDistribLattice hD hk hC hu hconn hfull ν).toLE Q₁ Q₂ ↔
      P.flipLe hD hk hC hu hconn ν Q₁ Q₂ := by
  exact Iff.rfl

/-- In `fullFlipDistribLattice`, the join `⊔` is `minTiling`. -/
@[simp] theorem fullFlipDistribLattice_sup (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (hfull : P.IsFull) (ν : P.boundaryVertices) (Q₁ Q₂ : P.Tiling) :
    @Max.max _ (P.fullFlipDistribLattice hD hk hC hu hconn hfull ν).toMax Q₁ Q₂ =
      P.minTiling hD hk hC hu hconn ν Q₁ Q₂ := by
  rfl

/-- In `fullFlipDistribLattice`, the meet `⊓` is `maxTiling`. -/
@[simp] theorem fullFlipDistribLattice_inf (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (hfull : P.IsFull) (ν : P.boundaryVertices) (Q₁ Q₂ : P.Tiling) :
    @Min.min _ (P.fullFlipDistribLattice hD hk hC hu hconn hfull ν).toMin Q₁ Q₂ =
      P.maxTiling hD hk hC hu hconn ν Q₁ Q₂ := by
  rfl

/-- **Theorem 3.8 (pointwise height order)** (`th:lattice`, `potential1.tex:738-751`): for any
`k`-regular contractible connected polycell `P`, the pointwise height order
`Q₁ ≤ Q₂ ↔ ∀ v, φ_{Q₁}(v) ≤ φ_{Q₂}(v)` induces a `DistribLattice` on `P.Tiling` with
`Q₁ ⊔ Q₂ = maxTiling Q₁ Q₂` and `Q₁ ⊓ Q₂ = minTiling Q₁ Q₂`. -/
@[instance_reducible]
noncomputable def heightPointwiseDistribLattice (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) :
    DistribLattice P.Tiling :=
  let _ : LE P.Tiling :=
    ⟨fun Q₁ Q₂ ↦ ∀ v : P.vertices, P.heightFn hconn ν k Q₁ v ≤ P.heightFn hconn ν k Q₂ v⟩
  let _ : LT P.Tiling :=
    ⟨fun Q₁ Q₂ ↦
      (∀ v : P.vertices, P.heightFn hconn ν k Q₁ v ≤ P.heightFn hconn ν k Q₂ v) ∧
        ¬ (∀ v : P.vertices, P.heightFn hconn ν k Q₂ v ≤ P.heightFn hconn ν k Q₁ v)⟩
  let _ : Max P.Tiling := ⟨P.maxTiling hD hk hC hu hconn ν⟩
  let _ : Min P.Tiling := ⟨P.minTiling hD hk hC hu hconn ν⟩
  Function.Injective.distribLattice
    (P.heightFn hconn ν k)
    (P.heightFn_injective hD hk hC hu hconn ν)
    (fun {_ _} ↦ Iff.rfl)
    (fun {_ _} ↦ lt_iff_le_not_ge)
    (fun Q₁ Q₂ ↦ P.heightFn_maxTiling hD hk hC hu hconn ν Q₁ Q₂)
    (fun Q₁ Q₂ ↦ P.heightFn_minTiling hD hk hC hu hconn ν Q₁ Q₂)

/-- In `heightPointwiseDistribLattice`, `≤` is pointwise inequality of height functions. -/
@[simp] theorem heightPointwiseDistribLattice_le_iff (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q₁ Q₂ : P.Tiling) :
    @LE.le _ (P.heightPointwiseDistribLattice hD hk hC hu hconn ν).toLE Q₁ Q₂ ↔
      ∀ v : P.vertices, P.heightFn hconn ν k Q₁ v ≤ P.heightFn hconn ν k Q₂ v := by
  exact Iff.rfl

/-- In `heightPointwiseDistribLattice`, the join `⊔` is `maxTiling`. -/
@[simp] theorem heightPointwiseDistribLattice_sup (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q₁ Q₂ : P.Tiling) :
    @Max.max _ (P.heightPointwiseDistribLattice hD hk hC hu hconn ν).toMax Q₁ Q₂ =
      P.maxTiling hD hk hC hu hconn ν Q₁ Q₂ := by
  rfl

/-- In `heightPointwiseDistribLattice`, the meet `⊓` is `minTiling`. -/
@[simp] theorem heightPointwiseDistribLattice_inf (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q₁ Q₂ : P.Tiling) :
    @Min.min _ (P.heightPointwiseDistribLattice hD hk hC hu hconn ν).toMin Q₁ Q₂ =
      P.minTiling hD hk hC hu hconn ν Q₁ Q₂ := by
  rfl

/-! ### Edge Firing Game (EFG) correspondence -/

/-- The orientation `π(Q)` of `P.undirectedGraph` induced by the height function `φ_Q`: an
undirected edge `{u, v}` is directed from `u` to `v` iff `φ_Q(u) < φ_Q(v)`
(`potential1.tex:782-785`). -/
noncomputable def tilingOrientation (P : Polycell D) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) (k : ℕ) (Q : P.Tiling) : Digraph P.vertices where
  Adj u v := P.undirectedGraph.Adj u v ∧ P.heightFn hconn ν k Q u < P.heightFn hconn ν k Q v

/-- Definitional unfolding of `Polycell.tilingOrientation`. -/
lemma tilingOrientation_def (P : Polycell D) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) (k : ℕ) (Q : P.Tiling) :
    P.tilingOrientation hconn ν k Q =
      ⟨fun u v ↦ P.undirectedGraph.Adj u v ∧
        P.heightFn hconn ν k Q u < P.heightFn hconn ν k Q v⟩ := by rfl

/-- Adjacency in `P.tilingOrientation`. -/
@[simp] lemma tilingOrientation_adj (P : Polycell D) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) (k : ℕ) (Q : P.Tiling) (u v : P.vertices) :
    (P.tilingOrientation hconn ν k Q).Adj u v ↔
      P.undirectedGraph.Adj u v ∧
        P.heightFn hconn ν k Q u < P.heightFn hconn ν k Q v := by rfl

/-- `P.tilingOrientation ... Q` is an orientation of `P.undirectedGraph`
(`potential1.tex:782-785`). -/
theorem tilingOrientation_isOrientationOf (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q : P.Tiling) :
    (P.tilingOrientation hconn ν k Q).IsOrientationOf P.undirectedGraph := by
  rw [Digraph.isOrientationOf_iff]
  refine ⟨fun u v huv hvu ↦ lt_asymm huv.2 hvu.2, ?_⟩
  ext u v
  change (u ≠ v ∧ ((P.tilingOrientation hconn ν k Q).Adj u v ∨
    (P.tilingOrientation hconn ν k Q).Adj v u)) ↔ P.undirectedGraph.Adj u v
  rw [tilingOrientation_adj, tilingOrientation_adj]
  constructor
  · rintro ⟨_, ⟨huv, _⟩ | ⟨hvu, _⟩⟩
    · exact huv
    · exact hvu.symm
  · intro hadj
    refine ⟨hadj.ne, ?_⟩
    have hne := P.heightFn_ne_of_adj hD hk hC hu hconn ν Q hadj
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Or.inl ⟨hadj, hlt⟩
    · exact Or.inr ⟨hadj.symm, hlt⟩

/-- A vertex `x` is a sink in an orientation `O` of `P.undirectedGraph` if every incident edge is
incoming (`potential1.tex:769-770`). -/
def IsEfgSink (P : Polycell D) (O : Digraph P.vertices) (x : P.vertices) : Prop :=
  ∀ y : P.vertices, P.undirectedGraph.Adj x y → O.Adj y x

/-- Definitional unfolding of `Polycell.IsEfgSink`. -/
lemma isEfgSink_def (P : Polycell D) (O : Digraph P.vertices) (x : P.vertices) :
    P.IsEfgSink O x = ∀ y : P.vertices, P.undirectedGraph.Adj x y → O.Adj y x := by rfl

/-- Firing a vertex `x` in an orientation `O` reverses every edge incident to `x` and leaves all
other edges unchanged (`potential1.tex:770-771`). -/
def efgFire {W : Type*} (O : Digraph W) (x : W) : Digraph W where
  Adj u v := ((u = x ∨ v = x) ∧ O.Adj v u) ∨ (u ≠ x ∧ v ≠ x ∧ O.Adj u v)

/-- Definitional unfolding of `Polycell.efgFire`. -/
lemma efgFire_def {W : Type*} (O : Digraph W) (x : W) :
    efgFire O x =
      ⟨fun u v ↦ ((u = x ∨ v = x) ∧ O.Adj v u) ∨ (u ≠ x ∧ v ≠ x ∧ O.Adj u v)⟩ := by rfl

/-- Adjacency characterization of `efgFire`. -/
@[simp] lemma efgFire_adj {W : Type*} (O : Digraph W) (x u v : W) :
    (efgFire O x).Adj u v ↔
      ((u = x ∨ v = x) ∧ O.Adj v u) ∨ (u ≠ x ∧ v ≠ x ∧ O.Adj u v) := by rfl

/-- Firing any vertex preserves the property of being an orientation of `G`. -/
theorem efgFire_isOrientationOf {W : Type*} {O : Digraph W} {G : SimpleGraph W}
    (hO : O.IsOrientationOf G) (x : W) : (efgFire O x).IsOrientationOf G := by
  rw [Digraph.isOrientationOf_iff] at hO ⊢
  refine ⟨?_, ?_⟩
  · intro u v huv hvu
    rcases huv with ⟨hux, hOvu⟩ | ⟨hun, hvn, hOuv⟩ <;>
      rcases hvu with ⟨_, hOuv'⟩ | ⟨hvn', hun', hOvu'⟩
    · exact hO.1 hOuv' hOvu
    · exact (hux.elim (fun h ↦ hun' h) (fun h ↦ hvn' h)).elim
    · exact (by tauto)
    · exact hO.1 hOuv hOvu'
  · ext u v
    rw [← hO.2]
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, efgFire_adj]
    tauto

/-- A single Edge Firing Game step with frozen vertex set `frozen`: fire a non-frozen sink `x`
(`potential1.tex:769-772`). -/
def efgStep (P : Polycell D) (frozen : Set P.vertices) (O O' : Digraph P.vertices) : Prop :=
  ∃ x ∉ frozen, P.IsEfgSink O x ∧ O' = efgFire O x

/-- Definitional unfolding of `Polycell.efgStep`. -/
lemma efgStep_def (P : Polycell D) (frozen : Set P.vertices) (O O' : Digraph P.vertices) :
    P.efgStep frozen O O' = ∃ x ∉ frozen, P.IsEfgSink O x ∧ O' = efgFire O x := by rfl

/-- The Edge Firing Game transition digraph with frozen set `frozen`. -/
def efgDigraph (P : Polycell D) (frozen : Set P.vertices) : Digraph (Digraph P.vertices) where
  Adj := P.efgStep frozen

/-- Definitional unfolding of `Polycell.efgDigraph`. -/
lemma efgDigraph_def (P : Polycell D) (frozen : Set P.vertices) :
    P.efgDigraph frozen = ⟨P.efgStep frozen⟩ := by rfl

/-- Adjacency in `P.efgDigraph`. -/
@[simp] lemma efgDigraph_adj (P : Polycell D) (frozen : Set P.vertices)
    (O O' : Digraph P.vertices) :
    (P.efgDigraph frozen).Adj O O' ↔ P.efgStep frozen O O' := by rfl

/-- The orientation map `Q ↦ P.tilingOrientation ... Q` is globally injective on `P.Tiling`. -/
theorem tilingOrientation_injective (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) :
    Function.Injective (P.tilingOrientation hconn ν k) := by
  intro Q₁ Q₂ hO
  apply P.tilingFlow_injective hD hk hC hu
  funext u v
  by_cases huv : (u, v) ∈ P.edges
  · let u' : P.vertices := ⟨u, P.fst_mem_vertices_of_mem_edges huv⟩
    let v' : P.vertices := ⟨v, P.snd_mem_vertices_of_mem_edges huv⟩
    obtain ⟨c, hc, _⟩ := (P.mem_edges_iff).mp huv
    have h3 : 3 ≤ k := by rw [← hk.cell_length hc]; exact c.three_le_length hD
    have hne : u' ≠ v' :=
      (P.subDigraph_isOriented hD).isLoopless.ne_of_adj ((P.subDigraph_adj u' v').mpr huv)
    have hadj : P.undirectedGraph.Adj u' v' := (P.undirectedGraph_adj u' v').mpr ⟨hne, Or.inl huv⟩
    have hdiff1 : P.heightFn hconn ν k Q₁ v' - P.heightFn hconn ν k Q₁ u' =
        P.tilingFlow k Q₁ u v :=
      P.heightFn_edge hD hk hC hu hconn ν Q₁ (u := u') (v := v') huv
    have hdiff2 : P.heightFn hconn ν k Q₂ v' - P.heightFn hconn ν k Q₂ u' =
        P.tilingFlow k Q₂ u v :=
      P.heightFn_edge hD hk hC hu hconn ν Q₂ (u := u') (v := v') huv
    have hAdjIff : (P.tilingOrientation hconn ν k Q₁).Adj u' v' ↔
        (P.tilingOrientation hconn ν k Q₂).Adj u' v' := by rw [hO]
    rw [tilingOrientation_adj, tilingOrientation_adj] at hAdjIff
    rcases P.tilingFlow_mem_values k Q₁ huv with h1 | h1 <;>
      rcases P.tilingFlow_mem_values k Q₂ huv with h2 | h2
    · exact h1.trans h2.symm
    · exfalso
      have hR : P.undirectedGraph.Adj u' v' ∧
          P.heightFn hconn ν k Q₂ u' < P.heightFn hconn ν k Q₂ v' := by
        dsimp only at h2; exact ⟨hadj, by omega⟩
      have hL := hAdjIff.mpr hR
      dsimp only at h1; omega
    · exfalso
      have hL : P.undirectedGraph.Adj u' v' ∧
          P.heightFn hconn ν k Q₁ u' < P.heightFn hconn ν k Q₁ v' := by
        dsimp only at h1; exact ⟨hadj, by omega⟩
      have hR := hAdjIff.mp hL
      dsimp only at h2; omega
    · exact h1.trans h2.symm
  · rw [P.tilingFlow_of_not_mem_edges k Q₁ huv, P.tilingFlow_of_not_mem_edges k Q₂ huv]

/-- A vertex is a local maximal vertex of `Q` if and only if it is a sink in `π(Q)`
(`potential1.tex:786-787`). -/
theorem isLocalMaxVertex_iff_isEfgSink (P : Polycell D) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) (k : ℕ) (Q : P.Tiling) (x : P.vertices) :
    P.IsLocalMaxVertex hconn ν k Q x ↔
      P.IsEfgSink (P.tilingOrientation hconn ν k Q) x := by
  rw [isLocalMaxVertex_def, isEfgSink_def]
  constructor
  · intro hmax y hadj
    exact ⟨hadj.symm, hmax y hadj⟩
  · intro hsink y hadj
    exact (hsink y hadj).2

/-- Flipping around `x` in `Q` corresponds to firing the sink `x` in `π(Q)`
(`potential1.tex:787-789`). -/
theorem tilingOrientation_flipTiling (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q : P.Tiling) (x : P.vertices)
    (hx : P.IsFlippableVertex hconn ν k Q x) :
    P.tilingOrientation hconn ν k (P.flipTiling hD hk hC hu hconn ν Q x hx) =
      efgFire (P.tilingOrientation hconn ν k Q) x := by
  ext u v
  rw [tilingOrientation_adj, efgFire_adj, tilingOrientation_adj, tilingOrientation_adj,
    P.heightFn_flipTiling hD hk hC hu hconn ν Q x hx u,
    P.heightFn_flipTiling hD hk hC hu hconn ν Q x hx v]
  obtain ⟨c, hc, _⟩ := (P.mem_vertices_iff).mp x.2
  have h3 : 3 ≤ k := by rw [← hk.cell_length hc]; exact c.three_le_length hD
  obtain ⟨_, hmax⟩ := (P.isFlippableVertex_def hconn ν k Q x).mp hx
  obtain ⟨hout, hin⟩ := (P.isLocalMaxVertex_iff_edges hD hk hC hu hconn ν Q x).mp hmax
  rw [isLocalMaxVertex_def] at hmax
  by_cases hux : u = x
  · subst hux
    by_cases hvx : v = u
    · subst hvx
      simp only [or_self, true_and, ne_eq, not_true_eq_false, false_and, or_false]
      exact ⟨fun h ↦ ⟨h.1, by omega⟩, fun h ↦ ⟨h.1, by omega⟩⟩
    · simp only [↓reduceIte, hvx, true_and, ne_eq, not_true_eq_false, false_and, or_false]
      constructor
      · rintro ⟨hadj, _⟩
        exact ⟨hadj.symm, hmax v hadj⟩
      · rintro ⟨hadj, _⟩
        refine ⟨hadj.symm, ?_⟩
        rcases ((P.undirectedGraph_adj u v).mp hadj.symm).2 with huv | hvu
        · have hdiff := P.heightFn_edge hD hk hC hu hconn ν Q huv
          have hval := hout v huv
          omega
        · have hdiff := P.heightFn_edge hD hk hC hu hconn ν Q hvu
          have hval := hin v hvu
          omega
  · by_cases hvx : v = x
    · subst hvx
      simp only [hux, ↓reduceIte, or_true, true_and, ne_eq, not_false_eq_true,
        not_true_eq_false, false_and, and_false, or_false]
      constructor
      · rintro ⟨hadj, hlt⟩
        exfalso
        rcases ((P.undirectedGraph_adj u v).mp hadj).2 with huv | hvu
        · have hdiff := P.heightFn_edge hD hk hC hu hconn ν Q huv
          have hval := hin u huv
          omega
        · have hdiff := P.heightFn_edge hD hk hC hu hconn ν Q hvu
          have hval := hout u hvu
          omega
      · rintro ⟨hadj, hlt⟩
        exfalso
        have hlt' := hmax u hadj
        omega
    · simp only [hux, hvx, ↓reduceIte, or_self, false_and, ne_eq, not_false_eq_true, true_and,
        false_or]

/-- Adjacency in the directed flip graph `A_P` coincides with an EFG step with frozen boundary
vertices `B = {v : P.vertices | v.1 ∈ P.boundaryVertices}` (`potential1.tex:786-791`). -/
theorem flipGraph_adj_iff_efgStep (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q Q' : P.Tiling) :
    (P.flipGraph hD hk hC hu hconn ν).Adj Q Q' ↔
      P.efgStep {v : P.vertices | v.1 ∈ P.boundaryVertices}
        (P.tilingOrientation hconn ν k Q) (P.tilingOrientation hconn ν k Q') := by
  rw [flipGraph_adj, efgStep_def]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hxB, hmax⟩ := (P.isFlippableVertex_def hconn ν k Q x).mp hx
    refine ⟨x, hxB, (P.isLocalMaxVertex_iff_isEfgSink hconn ν k Q x).mp hmax, ?_⟩
    exact P.tilingOrientation_flipTiling hD hk hC hu hconn ν Q x hx
  · rintro ⟨x, hxB, hsink, hO'⟩
    have hx : P.IsFlippableVertex hconn ν k Q x :=
      (P.isFlippableVertex_def hconn ν k Q x).mpr
        ⟨hxB, (P.isLocalMaxVertex_iff_isEfgSink hconn ν k Q x).mpr hsink⟩
    refine ⟨x, hx, P.tilingOrientation_injective hD hk hC hu hconn ν ?_⟩
    rw [P.tilingOrientation_flipTiling hD hk hC hu hconn ν Q x hx, hO']

/-- An orientation `O` is EFG-reachable from `π(Q₀)` iff `O = π(Q)` for some `Q` in the upward
flip-reachable cone `{Q | flipLe Q₀ Q}`. -/
theorem efgReachable_iff_exists_flipLe (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q₀ : P.Tiling) (O : Digraph P.vertices) :
    Relation.ReflTransGen (P.efgStep {v : P.vertices | v.1 ∈ P.boundaryVertices})
        (P.tilingOrientation hconn ν k Q₀) O ↔
      ∃ Q : P.Tiling, P.flipLe hD hk hC hu hconn ν Q₀ Q ∧
        P.tilingOrientation hconn ν k Q = O := by
  constructor
  · intro h
    induction h with
    | refl =>
      exact ⟨Q₀, (P.flipLe_def hD hk hC hu hconn ν Q₀ Q₀).mpr Relation.ReflTransGen.refl, rfl⟩
    | @tail O₁ O₂ _ hstep ih =>
      obtain ⟨Q₁, hle₁, rfl⟩ := ih
      obtain ⟨x, hxB, hsink, rfl⟩ := hstep
      have hx : P.IsFlippableVertex hconn ν k Q₁ x :=
        (P.isFlippableVertex_def hconn ν k Q₁ x).mpr
          ⟨hxB, (P.isLocalMaxVertex_iff_isEfgSink hconn ν k Q₁ x).mpr hsink⟩
      let Q₂ := P.flipTiling hD hk hC hu hconn ν Q₁ x hx
      rw [flipLe_def] at hle₁
      have hadj : (P.flipGraph hD hk hC hu hconn ν).Adj Q₁ Q₂ :=
        (P.flipGraph_adj hD hk hC hu hconn ν Q₁ Q₂).mpr ⟨x, hx, rfl⟩
      refine ⟨Q₂, (P.flipLe_def hD hk hC hu hconn ν Q₀ Q₂).mpr
        (Relation.ReflTransGen.tail hle₁ hadj), ?_⟩
      exact P.tilingOrientation_flipTiling hD hk hC hu hconn ν Q₁ x hx
  · rintro ⟨Q, hle, rfl⟩
    rw [flipLe_def] at hle
    induction hle with
    | refl => exact Relation.ReflTransGen.refl
    | @tail Q₁ Q₂ _ hstep ih =>
      exact Relation.ReflTransGen.tail ih
        ((P.flipGraph_adj_iff_efgStep hD hk hC hu hconn ν Q₁ Q₂).mp hstep)

/-- For any two tilings `Q₁, Q₂`, EFG-reachability between `π(Q₁)` and `π(Q₂)` coincides with
directed flip reachability `flipLe Q₁ Q₂`. -/
theorem efgReachable_reflTransGen_iff (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q₁ Q₂ : P.Tiling) :
    Relation.ReflTransGen (P.efgStep {v : P.vertices | v.1 ∈ P.boundaryVertices})
        (P.tilingOrientation hconn ν k Q₁) (P.tilingOrientation hconn ν k Q₂) ↔
      P.flipLe hD hk hC hu hconn ν Q₁ Q₂ := by
  rw [P.efgReachable_iff_exists_flipLe hD hk hC hu hconn ν Q₁]
  constructor
  · rintro ⟨Q, hle, hO⟩
    have heq := P.tilingOrientation_injective hD hk hC hu hconn ν hO
    rwa [← heq]
  · intro hle
    exact ⟨Q₂, hle, rfl⟩

/-- `tilingOrientation` induces a digraph isomorphism between the upward flip-reachable cone
`{Q | flipLe Q₀ Q}` (under `flipGraph`) and the EFG-reachable orientations from `π(Q₀)` (under
`efgDigraph`) (`potential1.tex:789-791`). -/
noncomputable def efgReachableEquivComponent (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q₀ : P.Tiling) :
    ((P.flipGraph hD hk hC hu hconn ν).induce
        {Q : P.Tiling | P.flipLe hD hk hC hu hconn ν Q₀ Q}).Iso
      ((P.efgDigraph {v : P.vertices | v.1 ∈ P.boundaryVertices}).induce
        {O : Digraph P.vertices |
          Relation.ReflTransGen (P.efgStep {v : P.vertices | v.1 ∈ P.boundaryVertices})
            (P.tilingOrientation hconn ν k Q₀) O}) where
  toFun Q :=
    ⟨P.tilingOrientation hconn ν k Q.1,
      (P.efgReachable_iff_exists_flipLe hD hk hC hu hconn ν Q₀ _).mpr ⟨Q.1, Q.2, rfl⟩⟩
  invFun O :=
    let h := (P.efgReachable_iff_exists_flipLe hD hk hC hu hconn ν Q₀ O.1).mp O.2
    ⟨h.choose, h.choose_spec.1⟩
  left_inv Q := by
    apply Subtype.ext
    apply P.tilingOrientation_injective hD hk hC hu hconn ν
    exact ((P.efgReachable_iff_exists_flipLe hD hk hC hu hconn ν Q₀ _).mp
      ((P.efgReachable_iff_exists_flipLe hD hk hC hu hconn ν Q₀ _).mpr
        ⟨Q.1, Q.2, rfl⟩)).choose_spec.2
  right_inv O := by
    apply Subtype.ext
    exact ((P.efgReachable_iff_exists_flipLe hD hk hC hu hconn ν Q₀ O.1).mp O.2).choose_spec.2
  map_rel_iff' {Q₁ Q₂} := by
    simp only [Digraph.induce_adj, efgDigraph_adj]
    exact (P.flipGraph_adj_iff_efgStep hD hk hC hu hconn ν Q₁.1 Q₂.1).symm

/-- Underlying orientation of `efgReachableEquivComponent`. -/
@[simp] theorem efgReachableEquivComponent_apply_val (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q₀ : P.Tiling)
    (Q : {Q : P.Tiling | P.flipLe hD hk hC hu hconn ν Q₀ Q}) :
    (P.efgReachableEquivComponent hD hk hC hu hconn ν Q₀ Q).1 =
      P.tilingOrientation hconn ν k Q.1 := by
  rfl

/-- `tilingOrientation` induces an order isomorphism between the upward flip-reachable cone
`{Q | flipLe Q₀ Q}` (ordered by `flipLe`) and the EFG-reachable orientations (ordered by
`ReflTransGen (efgStep ...)`). -/
noncomputable def efgReachableOrderIsoComponent (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q₀ : P.Tiling) :
    RelIso
      (fun a b : {Q : P.Tiling | P.flipLe hD hk hC hu hconn ν Q₀ Q} ↦
        P.flipLe hD hk hC hu hconn ν a.1 b.1)
      (fun a b : {O : Digraph P.vertices |
          Relation.ReflTransGen (P.efgStep {v : P.vertices | v.1 ∈ P.boundaryVertices})
            (P.tilingOrientation hconn ν k Q₀) O} ↦
        Relation.ReflTransGen
          (P.efgStep {v : P.vertices | v.1 ∈ P.boundaryVertices}) a.1 b.1) where
  toEquiv := (P.efgReachableEquivComponent hD hk hC hu hconn ν Q₀).toEquiv
  map_rel_iff' {Q₁ Q₂} :=
    P.efgReachable_reflTransGen_iff hD hk hC hu hconn ν Q₁.1 Q₂.1

/-- Underlying orientation of `efgReachableOrderIsoComponent`. -/
@[simp] theorem efgReachableOrderIsoComponent_apply_val (P : Polycell D) {k : ℕ}
    (hD : D.IsOriented) (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q₀ : P.Tiling)
    (Q : {Q : P.Tiling | P.flipLe hD hk hC hu hconn ν Q₀ Q}) :
    (P.efgReachableOrderIsoComponent hD hk hC hu hconn ν Q₀ Q).1 =
      P.tilingOrientation hconn ν k Q.1 := by
  rfl

end Polycell

end

end Papers.arxiv_2101_08347
