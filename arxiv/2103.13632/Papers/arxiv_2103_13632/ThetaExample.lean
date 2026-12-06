module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monu Kadyan, Bikash Bhattacharjya,
   "Switching equivalence of Hermitian adjacency matrices of mixed graphs",
   arXiv:2103.13632 (revised 2023-02-16), https://arxiv.org/abs/2103.13632. Public domain
   dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_13632.PlaneGraphs
public import Papers.arxiv_2103_13632.ThetaGraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Theta Plane-Graph Switching Class Example

This module completes the Section 4 example and Figure 3 (`main.tex:601-689`) of Monu Kadyan and
Bikash Bhattacharjya, *Switching equivalence of Hermitian adjacency matrices of mixed graphs*
(`arXiv:2103.13632`), under standard Lean axioms:

- **Plane graph on $\Theta(n_{11}, n_{12}, n_{22})$**: packages `thetaSurfaceEmbedding` as a
  canonical `PlaneGraph` (`thetaPlaneGraph`) with outer face `0`, inner faces `thetaFace1` ($C_1$)
  and `thetaFace2` ($C_2$), and exact shared inner-edge cardinalities `n₁₁`, `n₁₂`, `n₂₂`
  (`innerEdgeCard_thetaPlaneGraph`).
- **Explicit admissible face-gain matrices**: classifies `PlaneGainMatrices` (`\Gamma_G(y)`) via a
  bijection with `Fin 4` (`planeGainMatricesThetaEquiv`), explicitly recovering the 4-element sets
  `\Gamma_G(1, 1)` (`main.tex:658-660`) and `\Gamma_G(1, -1)` (`main.tex:679-680`).
- **Class-size formulas (1) and (2) and non-vacuity witnesses**: proves the exact switching-class
  cardinality formulas (`card_switchingClass_thetaGraph_one_one` and
  `card_switchingClass_thetaGraph_one_neg_one`), computes `|\Omega_{\mathcal{M}}(\Theta)| = 16`
  (`card_switchingClasses_thetaGraph`), and provides concrete mixed-graph witnesses
  `thetaMixedOneOne` and `thetaMixedOneNegOne` realizing `(1, 1)` and `(1, -1)` together with
  explicit numerical evaluations at `n₁₁ = n₁₂ = n₂₂ = 2` (`51` and `46`) witnessing joint
  non-vacuity of the main plane-graph theorems in `PlaneGraphs.lean`.

## Main declarations

- `Papers.arxiv_2103_13632.thetaPlaneGraph`, `Papers.arxiv_2103_13632.thetaFace1`,
  `Papers.arxiv_2103_13632.thetaFace2`,
  `Papers.arxiv_2103_13632.innerEdgeCard_thetaPlaneGraph`.
- `Papers.arxiv_2103_13632.thetaGainMatrix`,
  `Papers.arxiv_2103_13632.planeGainMatricesThetaEquiv`,
  `Papers.arxiv_2103_13632.mem_planeGainMatrices_one_one_iff`,
  `Papers.arxiv_2103_13632.mem_planeGainMatrices_one_neg_one_iff`.
- `Papers.arxiv_2103_13632.card_switchingClass_thetaGraph_one_one`,
  `Papers.arxiv_2103_13632.card_switchingClass_thetaGraph_one_neg_one`,
  `Papers.arxiv_2103_13632.card_switchingClasses_thetaGraph`.
- `Papers.arxiv_2103_13632.thetaMixedOneOne`, `Papers.arxiv_2103_13632.thetaMixedOneNegOne`,
  `Papers.arxiv_2103_13632.planeGraphs_witness_theta222_one_one`,
  `Papers.arxiv_2103_13632.planeGraphs_witness_theta222_one_neg_one`.

## Source correspondence

- Section 4 Example (`main.tex:601-656`): `thetaPlaneGraph`, `thetaFace1`, `thetaFace2`,
  `innerEdgeCard_thetaPlaneGraph`.
- Case (1) `\Gamma_G(1, 1)` and class size (`main.tex:657-677`):
  `mem_planeGainMatrices_one_one_iff`, `card_switchingClass_thetaGraph_one_one`.
- Case (2) `\Gamma_G(1, -1)` and class size (`main.tex:679-688`):
  `mem_planeGainMatrices_one_neg_one_iff`, `card_switchingClass_thetaGraph_one_neg_one`.
- Counting classes (`main.tex:689`, `702-709`): `card_planeGainMatrices_thetaGraph`,
  `card_switchingClasses_thetaGraph`.
-/

public section

namespace Papers.arxiv_2103_13632

open SimpleGraph
open Complex Matrix
open scoped Finset

section ThetaPlaneStructure

variable {n₁₁ n₁₂ n₂₂ : ℕ}

/-- The canonical combinatorial plane graph structure on `thetaGraph n₁₁ n₁₂ n₂₂` (`n₁₁, n₁₂,
n₂₂ ≥ 2`), with outer face `0` and inner faces `1` (`C₁`) and `2` (`C₂`). -/
@[expose] def thetaPlaneGraph (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    (thetaGraph n₁₁ n₁₂ n₂₂).PlaneGraph.{0, 0} where
  toSurfaceEmbedding := thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂
  genus_eq_zero := genus_thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂
  outerFace := (0 : Fin 3)
  outgoing_bijective := thetaSurfaceEmbedding_outgoing_bijective hn₁₁ hn₁₂ hn₂₂

/-- The left inner face `C₁` (`1 : Fin 3`) of `thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂`. -/
@[expose] def thetaFace1 (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).InnerFace :=
  ⟨(1 : Fin 3), by change (1 : Fin 3) ≠ (0 : Fin 3); decide⟩

/-- The right inner face `C₂` (`2 : Fin 3`) of `thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂`. -/
@[expose] def thetaFace2 (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).InnerFace :=
  ⟨(2 : Fin 3), by change (2 : Fin 3) ≠ (0 : Fin 3); decide⟩

theorem thetaFace1_ne_thetaFace2 (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    thetaFace1 hn₁₁ hn₁₂ hn₂₂ ≠ thetaFace2 hn₁₁ hn₁₂ hn₂₂ := by
  intro h
  have hv := congrArg (fun p : (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).InnerFace ↦ (p.1 : Fin 3)) h
  change (1 : Fin 3) = (2 : Fin 3) at hv
  exact absurd hv (by decide)

theorem eq_thetaFace1_or_thetaFace2 (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    (p : (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).InnerFace) :
    p = thetaFace1 hn₁₁ hn₁₂ hn₂₂ ∨ p = thetaFace2 hn₁₁ hn₁₂ hn₂₂ := by
  rcases p with ⟨f, hf⟩
  have hfin : ∀ g : Fin 3, g = 0 ∨ g = 1 ∨ g = 2 := fun g ↦ by fin_cases g <;> simp
  rcases hfin f with h0 | h1 | h2
  · exact absurd h0 hf
  · exact Or.inl (Subtype.ext h1)
  · exact Or.inr (Subtype.ext h2)

private lemma finset_univ_thetaInnerFace (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    [Fintype (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).InnerFace]
    [DecidableEq (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).InnerFace] :
    (Finset.univ : Finset (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).InnerFace) =
      {thetaFace1 hn₁₁ hn₁₂ hn₂₂, thetaFace2 hn₁₁ hn₁₂ hn₂₂} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact eq_thetaFace1_or_thetaFace2 hn₁₁ hn₁₂ hn₂₂ p

private def thetaLeftDartFwd {n₁₁ n₁₂ n₂₂ : ℕ} (i : Fin n₁₁) :
    (thetaGraph n₁₁ n₁₂ n₂₂).Dart :=
  ⟨(thetaLeftPt n₁₁ n₁₂ n₂₂ i.castSucc, thetaLeftPt n₁₁ n₁₂ n₂₂ i.succ),
    thetaGraph_adj_left i⟩

private def thetaMidDartFwd {n₁₁ n₁₂ n₂₂ : ℕ} (i : Fin n₁₂) :
    (thetaGraph n₁₁ n₁₂ n₂₂).Dart :=
  ⟨(thetaMidPt n₁₁ n₁₂ n₂₂ i.castSucc, thetaMidPt n₁₁ n₁₂ n₂₂ i.succ),
    thetaGraph_adj_mid i⟩

private def thetaRightDartFwd {n₁₁ n₁₂ n₂₂ : ℕ} (i : Fin n₂₂) :
    (thetaGraph n₁₁ n₁₂ n₂₂).Dart :=
  ⟨(thetaRightPt n₁₁ n₁₂ n₂₂ i.castSucc, thetaRightPt n₁₁ n₁₂ n₂₂ i.succ),
    thetaGraph_adj_right i⟩

private lemma thetaLeftDartFwd_edge {n₁₁ n₁₂ n₂₂ : ℕ} (i : Fin n₁₁) :
    (thetaLeftDartFwd i : (thetaGraph n₁₁ n₁₂ n₂₂).Dart).edge ∈ thetaLeftEdges n₁₁ n₁₂ n₂₂ :=
  thetaLeftEdges_def n₁₁ n₁₂ n₂₂ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)

private lemma thetaMidDartFwd_edge {n₁₁ n₁₂ n₂₂ : ℕ} (i : Fin n₁₂) :
    (thetaMidDartFwd i : (thetaGraph n₁₁ n₁₂ n₂₂).Dart).edge ∈ thetaMidEdges n₁₁ n₁₂ n₂₂ :=
  thetaMidEdges_def n₁₁ n₁₂ n₂₂ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)

private lemma thetaRightDartFwd_edge {n₁₁ n₁₂ n₂₂ : ℕ} (i : Fin n₂₂) :
    (thetaRightDartFwd i : (thetaGraph n₁₁ n₁₂ n₂₂).Dart).edge ∈ thetaRightEdges n₁₁ n₁₂ n₂₂ :=
  thetaRightEdges_def n₁₁ n₁₂ n₂₂ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)

private lemma thetaRightDartFwd_injective {n₁₁ n₁₂ n₂₂ : ℕ} :
    Function.Injective (thetaRightDartFwd (n₁₁ := n₁₁) (n₁₂ := n₁₂) (n₂₂ := n₂₂)) := by
  intro i j h
  have hf := congrArg (fun d : (thetaGraph n₁₁ n₁₂ n₂₂).Dart ↦ d.fst) h
  exact Fin.castSucc_inj.mp (thetaRightPt_injective hf)

private lemma faceOfDart_theta_zero_iff (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    (d : (thetaGraph n₁₁ n₁₂ n₂₂).Dart) :
    (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).faceOfDart d = (0 : Fin 3) ↔
      (∃ i : Fin n₁₁, d = thetaLeftDartFwd i) ∨
        (∃ i : Fin n₂₂, d = (thetaRightDartFwd i).symm) := by
  rw [← (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).mem_darts_faceWalk_iff (0 : Fin 3) d]
  change d ∈ ((thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).faceWalk (0 : Fin 3)).darts ↔ _
  rw [darts_faceWalk_thetaSurfaceEmbedding_zero]
  simp only [List.mem_append, List.mem_reverse, List.mem_ofFn]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩

private lemma faceOfDart_theta_one_iff (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    (d : (thetaGraph n₁₁ n₁₂ n₂₂).Dart) :
    (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).faceOfDart d = (1 : Fin 3) ↔
      (∃ i : Fin n₁₂, d = thetaMidDartFwd i) ∨
        (∃ i : Fin n₁₁, d = (thetaLeftDartFwd i).symm) := by
  rw [← (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).mem_darts_faceWalk_iff (1 : Fin 3) d]
  change d ∈ ((thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).faceWalk (1 : Fin 3)).darts ↔ _
  rw [darts_faceWalk_thetaSurfaceEmbedding_one]
  simp only [List.mem_append, List.mem_reverse, List.mem_ofFn]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩

private lemma faceOfDart_theta_two_iff (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    (d : (thetaGraph n₁₁ n₁₂ n₂₂).Dart) :
    (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).faceOfDart d = (2 : Fin 3) ↔
      (∃ i : Fin n₂₂, d = thetaRightDartFwd i) ∨
        (∃ i : Fin n₁₂, d = (thetaMidDartFwd i).symm) := by
  rw [← (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).mem_darts_faceWalk_iff (2 : Fin 3) d]
  change d ∈ ((thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).faceWalk (2 : Fin 3)).darts ↔ _
  rw [darts_faceWalk_thetaSurfaceEmbedding_two]
  simp only [List.mem_append, List.mem_reverse, List.mem_ofFn]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩

private lemma dart_symm_eq_iff {V : Type*} {G : SimpleGraph V} {a b : G.Dart} :
    a.symm = b ↔ a = b.symm :=
  ⟨fun h ↦ h ▸ (Dart.symm_symm a).symm, fun h ↦ h ▸ Dart.symm_symm b⟩

private lemma mem_sharedInnerDarts_theta_11 (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    (d : (thetaGraph n₁₁ n₁₂ n₂₂).Dart) :
    d ∈ (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).sharedInnerDarts
        (thetaFace1 hn₁₁ hn₁₂ hn₂₂) (thetaFace1 hn₁₁ hn₁₂ hn₂₂) ↔
      ∃ i : Fin n₁₁, d = (thetaLeftDartFwd i).symm := by
  let P := thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂
  have h2 := isVertexConnected_two_thetaGraph hn₁₁ hn₁₂ hn₂₂
  rw [P.mem_sharedInnerDarts_iff_faceOfDart h2]
  simp only [↓reduceIte]
  change P.faceOfDart d = (1 : Fin 3) ∧ P.faceOfDart d.symm = (0 : Fin 3) ↔ _
  rw [faceOfDart_theta_one_iff, faceOfDart_theta_zero_iff]
  constructor
  · rintro ⟨h_l, h_r⟩
    rcases h_l with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exfalso
      rcases h_r with ⟨j, hj⟩ | ⟨j, hj⟩
      · have he := congrArg Dart.edge hj
        simp only [Dart.edge_symm] at he
        have hm := thetaLeftDartFwd_edge (n₁₁ := n₁₁) (n₁₂ := n₁₂) (n₂₂ := n₂₂) j
        rw [← he] at hm
        exact Finset.disjoint_left.mp (disjoint_thetaLeftEdges_thetaMidEdges hn₁₁)
          hm (thetaMidDartFwd_edge i)
      · have he := congrArg Dart.edge hj
        simp only [Dart.edge_symm] at he
        have hm := thetaRightDartFwd_edge (n₁₁ := n₁₁) (n₁₂ := n₁₂) (n₂₂ := n₂₂) j
        rw [← he] at hm
        exact Finset.disjoint_left.mp (disjoint_thetaMidEdges_thetaRightEdges hn₁₂)
          (thetaMidDartFwd_edge i) hm
    · exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Or.inr ⟨i, rfl⟩, Or.inl ⟨i, Dart.symm_symm _⟩⟩

private lemma mem_sharedInnerDarts_theta_12 (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    (d : (thetaGraph n₁₁ n₁₂ n₂₂).Dart) :
    d ∈ (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).sharedInnerDarts
        (thetaFace1 hn₁₁ hn₁₂ hn₂₂) (thetaFace2 hn₁₁ hn₁₂ hn₂₂) ↔
      ∃ i : Fin n₁₂, d = thetaMidDartFwd i := by
  let P := thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂
  have h2 := isVertexConnected_two_thetaGraph hn₁₁ hn₁₂ hn₂₂
  rw [P.mem_sharedInnerDarts_iff_faceOfDart h2,
    ite_eq_right (thetaFace1_ne_thetaFace2 hn₁₁ hn₁₂ hn₂₂)]
  change P.faceOfDart d = (1 : Fin 3) ∧ P.faceOfDart d.symm = (2 : Fin 3) ↔ _
  rw [faceOfDart_theta_one_iff, faceOfDart_theta_two_iff]
  constructor
  · rintro ⟨h_l, h_r⟩
    rcases h_l with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨i, rfl⟩
    · exfalso
      rcases h_r with ⟨j, hj⟩ | ⟨j, hj⟩
      · have he := congrArg Dart.edge hj
        simp only [Dart.edge_symm] at he
        have hm := thetaRightDartFwd_edge (n₁₁ := n₁₁) (n₁₂ := n₁₂) (n₂₂ := n₂₂) j
        rw [← he] at hm
        exact Finset.disjoint_left.mp (disjoint_thetaLeftEdges_thetaRightEdges hn₁₁)
          (thetaLeftDartFwd_edge i) hm
      · have he := congrArg Dart.edge hj
        simp only [Dart.edge_symm] at he
        have hm := thetaMidDartFwd_edge (n₁₁ := n₁₁) (n₁₂ := n₁₂) (n₂₂ := n₂₂) j
        rw [← he] at hm
        exact Finset.disjoint_left.mp (disjoint_thetaLeftEdges_thetaMidEdges hn₁₁)
          (thetaLeftDartFwd_edge i) hm
  · rintro ⟨i, rfl⟩
    exact ⟨Or.inl ⟨i, rfl⟩, Or.inr ⟨i, rfl⟩⟩

private lemma mem_sharedInnerDarts_theta_21 (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    (d : (thetaGraph n₁₁ n₁₂ n₂₂).Dart) :
    d ∈ (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).sharedInnerDarts
        (thetaFace2 hn₁₁ hn₁₂ hn₂₂) (thetaFace1 hn₁₁ hn₁₂ hn₂₂) ↔
      ∃ i : Fin n₁₂, d = (thetaMidDartFwd i).symm := by
  have h2 := isVertexConnected_two_thetaGraph hn₁₁ hn₁₂ hn₂₂
  rw [← (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).symm_mem_sharedInnerDarts_iff h2
      (thetaFace1_ne_thetaFace2 hn₁₁ hn₁₂ hn₂₂).symm,
    mem_sharedInnerDarts_theta_12]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, dart_symm_eq_iff.mp hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, Dart.symm_symm _⟩

private lemma mem_sharedInnerDarts_theta_22 (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    (d : (thetaGraph n₁₁ n₁₂ n₂₂).Dart) :
    d ∈ (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).sharedInnerDarts
        (thetaFace2 hn₁₁ hn₁₂ hn₂₂) (thetaFace2 hn₁₁ hn₁₂ hn₂₂) ↔
      ∃ i : Fin n₂₂, d = thetaRightDartFwd i := by
  let P := thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂
  have h2 := isVertexConnected_two_thetaGraph hn₁₁ hn₁₂ hn₂₂
  rw [P.mem_sharedInnerDarts_iff_faceOfDart h2]
  simp only [↓reduceIte]
  change P.faceOfDart d = (2 : Fin 3) ∧ P.faceOfDart d.symm = (0 : Fin 3) ↔ _
  rw [faceOfDart_theta_two_iff, faceOfDart_theta_zero_iff]
  constructor
  · rintro ⟨h_l, h_r⟩
    rcases h_l with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨i, rfl⟩
    · exfalso
      rcases h_r with ⟨j, hj⟩ | ⟨j, hj⟩
      · have he := congrArg Dart.edge hj
        simp only [Dart.edge_symm] at he
        have hm := thetaLeftDartFwd_edge (n₁₁ := n₁₁) (n₁₂ := n₁₂) (n₂₂ := n₂₂) j
        rw [← he] at hm
        exact Finset.disjoint_left.mp (disjoint_thetaLeftEdges_thetaMidEdges hn₁₁)
          hm (thetaMidDartFwd_edge i)
      · have he := congrArg Dart.edge hj
        simp only [Dart.edge_symm] at he
        have hm := thetaRightDartFwd_edge (n₁₁ := n₁₁) (n₁₂ := n₁₂) (n₂₂ := n₂₂) j
        rw [← he] at hm
        exact Finset.disjoint_left.mp (disjoint_thetaMidEdges_thetaRightEdges hn₁₂)
          (thetaMidDartFwd_edge i) hm
  · rintro ⟨i, rfl⟩
    exact ⟨Or.inl ⟨i, rfl⟩, Or.inr ⟨i, rfl⟩⟩

private lemma sharedInnerEdges_theta_11 (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).sharedInnerEdges
        (thetaFace1 hn₁₁ hn₁₂ hn₂₂) (thetaFace1 hn₁₁ hn₁₂ hn₂₂) =
      ↑(thetaLeftEdges n₁₁ n₁₂ n₂₂) := by
  rw [← (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).image_edge_sharedInnerDarts]
  ext e
  simp only [Set.mem_image, mem_sharedInnerDarts_theta_11, Finset.mem_coe, thetaLeftEdges_def,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨d, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, by simp [thetaLeftDartFwd, Sym2.eq_swap]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(thetaLeftDartFwd i).symm, ⟨i, rfl⟩, by simp [thetaLeftDartFwd, Sym2.eq_swap]⟩

private lemma sharedInnerEdges_theta_12 (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).sharedInnerEdges
        (thetaFace1 hn₁₁ hn₁₂ hn₂₂) (thetaFace2 hn₁₁ hn₁₂ hn₂₂) =
      ↑(thetaMidEdges n₁₁ n₁₂ n₂₂) := by
  rw [← (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).image_edge_sharedInnerDarts]
  ext e
  simp only [Set.mem_image, mem_sharedInnerDarts_theta_12, Finset.mem_coe, thetaMidEdges_def,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨d, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨thetaMidDartFwd i, ⟨i, rfl⟩, rfl⟩

private lemma sharedInnerEdges_theta_22 (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).sharedInnerEdges
        (thetaFace2 hn₁₁ hn₁₂ hn₂₂) (thetaFace2 hn₁₁ hn₁₂ hn₂₂) =
      ↑(thetaRightEdges n₁₁ n₁₂ n₂₂) := by
  rw [← (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).image_edge_sharedInnerDarts]
  ext e
  simp only [Set.mem_image, mem_sharedInnerDarts_theta_22, Finset.mem_coe, thetaRightEdges_def,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨d, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨thetaRightDartFwd i, ⟨i, rfl⟩, rfl⟩

/-- Exact shared inner-edge cardinalities `n₁₁`, `n₁₂`, `n₂₂` of `thetaPlaneGraph`. -/
theorem innerEdgeCard_thetaPlaneGraph (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    let P := thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂
    let f1 := thetaFace1 hn₁₁ hn₁₂ hn₂₂
    let f2 := thetaFace2 hn₁₁ hn₁₂ hn₂₂
    innerEdgeCard P f1 f1 = n₁₁ ∧
      innerEdgeCard P f1 f2 = n₁₂ ∧
      innerEdgeCard P f2 f1 = n₁₂ ∧
      innerEdgeCard P f2 f2 = n₂₂ := by
  intro P f1 f2
  have hcard_finset : ∀ s : Finset (Sym2 (ThetaVert n₁₁ n₁₂ n₂₂)),
      Nat.card (s : Set (Sym2 (ThetaVert n₁₁ n₁₂ n₂₂))) = s.card := fun s ↦ by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [innerEdgeCard_def, sharedInnerEdges_theta_11, hcard_finset, card_thetaLeftEdges]
  · rw [innerEdgeCard_def, sharedInnerEdges_theta_12, hcard_finset, card_thetaMidEdges]
  · rw [innerEdgeCard_comm, innerEdgeCard_def, sharedInnerEdges_theta_12, hcard_finset,
      card_thetaMidEdges]
  · rw [innerEdgeCard_def, sharedInnerEdges_theta_22, hcard_finset, card_thetaRightEdges]

private lemma two_le_innerEdgeCard_thetaPlaneGraph (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂)
    (hn₂₂ : 2 ≤ n₂₂) (p q : (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).InnerFace) :
    2 ≤ innerEdgeCard (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂) p q := by
  have h := innerEdgeCard_thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂
  rcases eq_thetaFace1_or_thetaFace2 hn₁₁ hn₁₂ hn₂₂ p with rfl | rfl <;>
    rcases eq_thetaFace1_or_thetaFace2 hn₁₁ hn₁₂ hn₂₂ q with rfl | rfl
  · rw [h.1]; exact hn₁₁
  · rw [h.2.1]; exact hn₁₂
  · rw [h.2.2.1]; exact hn₁₂
  · rw [h.2.2.2]; exact hn₂₂

end ThetaPlaneStructure

section PlaneGainMatrixClassification

/-- Explicit `2 × 2` matrix on `(thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).InnerFace` with entries
`[[a, b], [c, d]]`. -/
@[expose] def thetaGainMatrix {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) (a b c d : ℂ) :
    Matrix (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).InnerFace
      (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).InnerFace ℂ :=
  Matrix.of fun p q ↦
    let pf : Fin 3 := p.1
    let qf : Fin 3 := q.1
    if pf = 1 then (if qf = 1 then a else b)
    else (if qf = 1 then c else d)

@[simp]
theorem thetaGainMatrix_11 {n₁₁ n₁₂ n₂₂ : ℕ} (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    (a b c d : ℂ) :
    thetaGainMatrix hn₁₁ hn₁₂ hn₂₂ a b c d
      (thetaFace1 hn₁₁ hn₁₂ hn₂₂) (thetaFace1 hn₁₁ hn₁₂ hn₂₂) = a := by
  simp [thetaGainMatrix, thetaFace1]

@[simp]
theorem thetaGainMatrix_12 {n₁₁ n₁₂ n₂₂ : ℕ} (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    (a b c d : ℂ) :
    thetaGainMatrix hn₁₁ hn₁₂ hn₂₂ a b c d
      (thetaFace1 hn₁₁ hn₁₂ hn₂₂) (thetaFace2 hn₁₁ hn₁₂ hn₂₂) = b := by
  simp [thetaGainMatrix, thetaFace1, thetaFace2]

@[simp]
theorem thetaGainMatrix_21 {n₁₁ n₁₂ n₂₂ : ℕ} (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    (a b c d : ℂ) :
    thetaGainMatrix hn₁₁ hn₁₂ hn₂₂ a b c d
      (thetaFace2 hn₁₁ hn₁₂ hn₂₂) (thetaFace1 hn₁₁ hn₁₂ hn₂₂) = c := by
  simp [thetaGainMatrix, thetaFace1, thetaFace2]

@[simp]
theorem thetaGainMatrix_22 {n₁₁ n₁₂ n₂₂ : ℕ} (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    (a b c d : ℂ) :
    thetaGainMatrix hn₁₁ hn₁₂ hn₂₂ a b c d
      (thetaFace2 hn₁₁ hn₁₂ hn₂₂) (thetaFace2 hn₁₁ hn₁₂ hn₂₂) = d := by
  simp [thetaGainMatrix, thetaFace2]

private lemma fourthRoot_mul_star_self {x : ℂ} (hx : x ∈ Set.range fourthRoot) :
    x * star x = 1 := by
  obtain ⟨k, rfl⟩ := hx
  fin_cases k <;> simp

private lemma star_mul_fourthRoot_self {x : ℂ} (hx : x ∈ Set.range fourthRoot) :
    star x * x = 1 := by
  rw [mul_comm, fourthRoot_mul_star_self hx]

private lemma mul_mem_fourthRoots {x y : ℂ} (hx : x ∈ Set.range fourthRoot)
    (hy : y ∈ Set.range fourthRoot) : x * y ∈ Set.range fourthRoot := by
  obtain ⟨kx, rfl⟩ := hx
  obtain ⟨ky, rfl⟩ := hy
  fin_cases kx <;> fin_cases ky
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨2, by simp⟩
  · exact ⟨3, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨3, by simp⟩
  · exact ⟨2, by simp⟩
  · exact ⟨2, by simp⟩
  · exact ⟨3, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨3, by simp⟩
  · exact ⟨2, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

private lemma star_mem_fourthRoots {x : ℂ} (hx : x ∈ Set.range fourthRoot) :
    star x ∈ Set.range fourthRoot := by
  obtain ⟨k, rfl⟩ := hx
  fin_cases k
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨3, by simp⟩
  · exact ⟨2, by simp⟩

/-- Ordering of fourth roots matching `main.tex:659` (`0 ↦ 1`, `1 ↦ -1`, `2 ↦ -i`, `3 ↦ i`)
for the `(1, 2)` off-diagonal entry of `\Gamma_G(y)`. -/
@[expose] def thetaCrossRoot : Fin 4 → ℂ
  | 0 => 1
  | 1 => -1
  | 2 => -Complex.I
  | 3 => Complex.I

@[simp]
theorem thetaCrossRoot_zero : thetaCrossRoot 0 = 1 := rfl
@[simp]
theorem thetaCrossRoot_one : thetaCrossRoot 1 = -1 := rfl
@[simp]
theorem thetaCrossRoot_two : thetaCrossRoot 2 = -Complex.I := rfl
@[simp]
theorem thetaCrossRoot_three : thetaCrossRoot 3 = Complex.I := rfl

private lemma thetaCrossRoot_mem (k : Fin 4) : thetaCrossRoot k ∈ Set.range fourthRoot := by
  fin_cases k
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨2, rfl⟩

private lemma thetaCrossRoot_injective : Function.Injective thetaCrossRoot := by
  intro a b h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  fin_cases a <;> fin_cases b <;>
    simp only [thetaCrossRoot, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im] at hre him ⊢
  all_goals linarith

private lemma exists_thetaCrossRoot_of_mem_fourthRoots {x : ℂ} (hx : x ∈ Set.range fourthRoot) :
    ∃ k : Fin 4, thetaCrossRoot k = x := by
  obtain ⟨k, rfl⟩ := hx
  fin_cases k
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨2, rfl⟩

/-- Characterization of admissible face-gain matrices `IsPlaneGainMatrix` on `thetaPlaneGraph`
for any fourth-root face-gain vector `y`. -/
theorem isPlaneGainMatrix_thetaPlaneGraph_iff {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    {y : (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).InnerFace → ℂ}
    (hy1 : y (thetaFace1 hn₁₁ hn₁₂ hn₂₂) ∈ Set.range fourthRoot)
    (hy2 : y (thetaFace2 hn₁₁ hn₁₂ hn₂₂) ∈ Set.range fourthRoot)
    (X : Matrix (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).InnerFace
      (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).InnerFace ℂ) :
    IsPlaneGainMatrix (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂) y X ↔
      ∃ k : Fin 4,
        let b := thetaCrossRoot k
        X = thetaGainMatrix hn₁₁ hn₁₂ hn₂₂
          (y (thetaFace1 hn₁₁ hn₁₂ hn₂₂) * star b) b (star b)
          (b * y (thetaFace2 hn₁₁ hn₁₂ hn₂₂)) := by
  classical
  let P := thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂
  let _ : Finite P.InnerFace := inferInstance
  let _ : Fintype P.InnerFace := Fintype.ofFinite P.InnerFace
  let f1 := thetaFace1 hn₁₁ hn₁₂ hn₂₂
  let f2 := thetaFace2 hn₁₁ hn₁₂ hn₂₂
  have hge2 : ∀ p q : P.InnerFace, 2 ≤ innerEdgeCard P p q :=
    two_le_innerEdgeCard_thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂
  have hfilter : ∀ p : P.InnerFace,
      (Finset.univ.filter fun q : P.InnerFace ↦ innerEdgeCard P p q ≠ 0) = {f1, f2} := fun p ↦ by
    ext q
    have hq := hge2 p q
    simp only [Finset.mem_filter, Finset.mem_univ, ne_eq, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun _ ↦ eq_thetaFace1_or_thetaFace2 hn₁₁ hn₁₂ hn₂₂ q, fun _ ↦ by omega⟩
  rw [isPlaneGainMatrix_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h12_ge : 2 ≤ innerEdgeCard (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂) f1 f2 := hge2 f1 f2
    have h12_mem : X f1 f2 ∈ Set.range fourthRoot := (h1 f1 f2).2.2 (by omega)
    obtain ⟨k, hk⟩ := exists_thetaCrossRoot_of_mem_fourthRoots h12_mem
    refine ⟨k, ?_⟩
    set b := thetaCrossRoot k
    have hb_mem : b ∈ Set.range fourthRoot := thetaCrossRoot_mem k
    have h12_eq : X f1 f2 = b := hk.symm
    have h21_eq : X f2 f1 = star b := by
      rw [h3 f2 f1 (thetaFace1_ne_thetaFace2 hn₁₁ hn₁₂ hn₂₂).symm, h12_eq]
    have hprod1 : X f1 f1 * X f1 f2 = y f1 := by
      have hp := h2 f1
      rwa [hfilter f1, Finset.prod_pair (thetaFace1_ne_thetaFace2 hn₁₁ hn₁₂ hn₂₂)] at hp
    have hprod2 : X f2 f1 * X f2 f2 = y f2 := by
      have hp := h2 f2
      rwa [hfilter f2, Finset.prod_pair (thetaFace1_ne_thetaFace2 hn₁₁ hn₁₂ hn₂₂)] at hp
    have h11_eq : X f1 f1 = y f1 * star b := by
      calc X f1 f1 = X f1 f1 * (b * star b) := by rw [fourthRoot_mul_star_self hb_mem, mul_one]
        _ = (X f1 f1 * X f1 f2) * star b := by rw [h12_eq, mul_assoc]
        _ = y f1 * star b := by rw [hprod1]
    have h22_eq : X f2 f2 = b * y f2 := by
      calc X f2 f2 = (b * star b) * X f2 f2 := by rw [fourthRoot_mul_star_self hb_mem, one_mul]
        _ = b * (X f2 f1 * X f2 f2) := by rw [h21_eq, mul_assoc]
        _ = b * y f2 := by rw [hprod2]
    ext p q
    rcases eq_thetaFace1_or_thetaFace2 hn₁₁ hn₁₂ hn₂₂ p with rfl | rfl <;>
      rcases eq_thetaFace1_or_thetaFace2 hn₁₁ hn₁₂ hn₂₂ q with rfl | rfl
    · simp only [f1, h11_eq, thetaGainMatrix_11]
    · simp only [f1, f2, h12_eq, thetaGainMatrix_12]
    · simp only [f1, f2, h21_eq, thetaGainMatrix_21]
    · simp only [f2, h22_eq, thetaGainMatrix_22]
  · rintro ⟨k, rfl⟩
    set b := thetaCrossRoot k
    have hb_mem : b ∈ Set.range fourthRoot := thetaCrossRoot_mem k
    refine ⟨fun p q ↦ ?_, fun p ↦ ?_, fun p q hpq ↦ ?_⟩
    · have hnq : 2 ≤ innerEdgeCard (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂) p q := hge2 p q
      refine ⟨fun h0 ↦ by omega, fun h1 ↦ by omega, fun _ ↦ ?_⟩
      rcases eq_thetaFace1_or_thetaFace2 hn₁₁ hn₁₂ hn₂₂ p with rfl | rfl <;>
        rcases eq_thetaFace1_or_thetaFace2 hn₁₁ hn₁₂ hn₂₂ q with rfl | rfl
      · simpa using mul_mem_fourthRoots hy1 (star_mem_fourthRoots hb_mem)
      · simpa using hb_mem
      · simpa using star_mem_fourthRoots hb_mem
      · simpa using mul_mem_fourthRoots hb_mem hy2
    · rw [hfilter p, Finset.prod_pair (thetaFace1_ne_thetaFace2 hn₁₁ hn₁₂ hn₂₂)]
      rcases eq_thetaFace1_or_thetaFace2 hn₁₁ hn₁₂ hn₂₂ p with rfl | rfl
      · simp only [thetaGainMatrix_11, thetaGainMatrix_12]
        rw [mul_assoc, star_mul_fourthRoot_self hb_mem, mul_one]
      · simp only [thetaGainMatrix_21, thetaGainMatrix_22]
        rw [← mul_assoc, star_mul_fourthRoot_self hb_mem, one_mul]
    · rcases eq_thetaFace1_or_thetaFace2 hn₁₁ hn₁₂ hn₂₂ p with rfl | rfl <;>
        rcases eq_thetaFace1_or_thetaFace2 hn₁₁ hn₁₂ hn₂₂ q with rfl | rfl
      · exact absurd rfl hpq
      · simp
      · simp
      · exact absurd rfl hpq

/-- Canonical equivalence `Fin 4 ≃ PlaneGainMatrices (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂) y`. -/
noncomputable def planeGainMatricesThetaEquiv {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    {y : (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).InnerFace → ℂ}
    (hy1 : y (thetaFace1 hn₁₁ hn₁₂ hn₂₂) ∈ Set.range fourthRoot)
    (hy2 : y (thetaFace2 hn₁₁ hn₁₂ hn₂₂) ∈ Set.range fourthRoot) :
    Fin 4 ≃ PlaneGainMatrices (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂) y where
  toFun k :=
    ⟨thetaGainMatrix hn₁₁ hn₁₂ hn₂₂
      (y (thetaFace1 hn₁₁ hn₁₂ hn₂₂) * star (thetaCrossRoot k))
      (thetaCrossRoot k) (star (thetaCrossRoot k))
      (thetaCrossRoot k * y (thetaFace2 hn₁₁ hn₁₂ hn₂₂)),
      (isPlaneGainMatrix_thetaPlaneGraph_iff hn₁₁ hn₁₂ hn₂₂ hy1 hy2 _).mpr ⟨k, rfl⟩⟩
  invFun X := ((isPlaneGainMatrix_thetaPlaneGraph_iff hn₁₁ hn₁₂ hn₂₂ hy1 hy2 X.1).mp X.2).choose
  left_inv k := by
    let P := thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂
    let X : PlaneGainMatrices P y :=
      ⟨thetaGainMatrix hn₁₁ hn₁₂ hn₂₂
        (y (thetaFace1 hn₁₁ hn₁₂ hn₂₂) * star (thetaCrossRoot k))
        (thetaCrossRoot k) (star (thetaCrossRoot k))
        (thetaCrossRoot k * y (thetaFace2 hn₁₁ hn₁₂ hn₂₂)),
        (isPlaneGainMatrix_thetaPlaneGraph_iff hn₁₁ hn₁₂ hn₂₂ hy1 hy2 _).mpr ⟨k, rfl⟩⟩
    have hk :=
      ((isPlaneGainMatrix_thetaPlaneGraph_iff hn₁₁ hn₁₂ hn₂₂ hy1 hy2 X.1).mp X.2).choose_spec
    have h12 := congrFun (congrFun hk (thetaFace1 hn₁₁ hn₁₂ hn₂₂)) (thetaFace2 hn₁₁ hn₁₂ hn₂₂)
    simp only [X, thetaGainMatrix_12] at h12
    exact thetaCrossRoot_injective h12.symm
  right_inv X := by
    apply Subtype.ext
    exact
      (((isPlaneGainMatrix_thetaPlaneGraph_iff hn₁₁ hn₁₂ hn₂₂ hy1 hy2 X.1).mp X.2).choose_spec).symm

/-- For every fourth-root face-gain vector `y` on `thetaPlaneGraph`, `\Gamma_G(y)` has size `4`. -/
theorem card_planeGainMatrices_thetaGraph {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    {y : (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).InnerFace → ℂ}
    (hy1 : y (thetaFace1 hn₁₁ hn₁₂ hn₂₂) ∈ Set.range fourthRoot)
    (hy2 : y (thetaFace2 hn₁₁ hn₁₂ hn₂₂) ∈ Set.range fourthRoot) :
    Nat.card (PlaneGainMatrices (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂) y) = 4 := by
  rw [← Nat.card_fin 4]
  exact Nat.card_congr (planeGainMatricesThetaEquiv hn₁₁ hn₁₂ hn₂₂ hy1 hy2).symm

/-- Explicit four-matrix description of `\Gamma_G(1, 1)` (`main.tex:658-660`). -/
theorem mem_planeGainMatrices_one_one_iff {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    {y : (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).InnerFace → ℂ}
    (hy1 : y (thetaFace1 hn₁₁ hn₁₂ hn₂₂) = 1)
    (hy2 : y (thetaFace2 hn₁₁ hn₁₂ hn₂₂) = 1)
    (X : Matrix (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).InnerFace
      (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).InnerFace ℂ) :
    IsPlaneGainMatrix (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂) y X ↔
      X = thetaGainMatrix hn₁₁ hn₁₂ hn₂₂ 1 1 1 1 ∨
      X = thetaGainMatrix hn₁₁ hn₁₂ hn₂₂ (-1) (-1) (-1) (-1) ∨
      X = thetaGainMatrix hn₁₁ hn₁₂ hn₂₂ Complex.I (-Complex.I) Complex.I (-Complex.I) ∨
      X = thetaGainMatrix hn₁₁ hn₁₂ hn₂₂ (-Complex.I) Complex.I (-Complex.I) Complex.I := by
  rw [isPlaneGainMatrix_thetaPlaneGraph_iff hn₁₁ hn₁₂ hn₂₂ (hy1 ▸ ⟨0, rfl⟩) (hy2 ▸ ⟨0, rfl⟩)]
  rw [hy1, hy2]
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases k
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inr (Or.inr (by simp)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨3, by simp⟩

/-- Explicit four-matrix description of `\Gamma_G(1, -1)` (`main.tex:679-680`). -/
theorem mem_planeGainMatrices_one_neg_one_iff {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    {y : (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).InnerFace → ℂ}
    (hy1 : y (thetaFace1 hn₁₁ hn₁₂ hn₂₂) = 1)
    (hy2 : y (thetaFace2 hn₁₁ hn₁₂ hn₂₂) = -1)
    (X : Matrix (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).InnerFace
      (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).InnerFace ℂ) :
    IsPlaneGainMatrix (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂) y X ↔
      X = thetaGainMatrix hn₁₁ hn₁₂ hn₂₂ 1 1 1 (-1) ∨
      X = thetaGainMatrix hn₁₁ hn₁₂ hn₂₂ (-1) (-1) (-1) 1 ∨
      X = thetaGainMatrix hn₁₁ hn₁₂ hn₂₂ Complex.I (-Complex.I) Complex.I Complex.I ∨
      X = thetaGainMatrix hn₁₁ hn₁₂ hn₂₂ (-Complex.I) Complex.I (-Complex.I) (-Complex.I) := by
  rw [isPlaneGainMatrix_thetaPlaneGraph_iff hn₁₁ hn₁₂ hn₂₂ (hy1 ▸ ⟨0, rfl⟩) (hy2 ▸ ⟨1, rfl⟩)]
  rw [hy1, hy2]
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases k
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inr (Or.inr (by simp)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨3, by simp⟩

end PlaneGainMatrixClassification

section ThetaClassSizeFormulas

private lemma card_switchingClass_thetaGraph_general {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    (M₀ : MixedGraph (thetaGraph n₁₁ n₁₂ n₂₂)) :
    let P := thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂
    let y₁ := faceGainVec P M₀ (thetaFace1 hn₁₁ hn₁₂ hn₂₂)
    let y₂ := faceGainVec P M₀ (thetaFace2 hn₁₁ hn₁₂ hn₂₂)
    Nat.card M₀.switchingClass =
      ∑ k : Fin 4,
        alphaCount n₁₁ (y₁ * star (thetaCrossRoot k)) *
          alphaCount n₁₂ (thetaCrossRoot k) *
          alphaCount n₂₂ (thetaCrossRoot k * y₂) := by
  classical
  let P := thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂
  let f1 := thetaFace1 hn₁₁ hn₁₂ hn₂₂
  let f2 := thetaFace2 hn₁₁ hn₁₂ hn₂₂
  let _ : Fintype P.InnerFace := Fintype.ofFinite P.InnerFace
  let _ : LinearOrder P.InnerFace :=
    LinearOrder.lift' (β := Fin 3) (fun p : P.InnerFace ↦ p.1) (fun _ _ h ↦ Subtype.ext h)
  let _ : Fintype (PlaneGainMatrices P (faceGainVec P M₀)) := Fintype.ofFinite _
  have hy1 : faceGainVec P M₀ f1 ∈ Set.range fourthRoot :=
    faceGainVec_mem_fourthRoots P M₀ f1
  have hy2 : faceGainVec P M₀ f2 ∈ Set.range fourthRoot :=
    faceGainVec_mem_fourthRoots P M₀ f2
  have hcards := innerEdgeCard_thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂
  have hc11 : innerEdgeCard P f1 f1 = n₁₁ := hcards.1
  have hc12 : innerEdgeCard P f1 f2 = n₁₂ := hcards.2.1
  have hc22 : innerEdgeCard P f2 f2 = n₂₂ := hcards.2.2.2
  have h1le1 : f1 ≤ f1 := le_rfl
  have h1le2 : f1 ≤ f2 := show (1 : Fin 3) ≤ 2 by decide
  have h2le2 : f2 ≤ f2 := le_rfl
  have hn21 : ¬ f2 ≤ f1 := show ¬ (2 : Fin 3) ≤ 1 by decide
  have hterm : ∀ X : PlaneGainMatrices P (faceGainVec P M₀),
      (∏ p : P.InnerFace,
        ∏ q ∈ (Finset.univ : Finset P.InnerFace).filter (fun q ↦ p ≤ q ∧ innerEdgeCard P p q ≠ 0),
          alphaCount (innerEdgeCard P p q) (X.1 p q)) =
      alphaCount n₁₁ (X.1 f1 f1) * alphaCount n₁₂ (X.1 f1 f2) * alphaCount n₂₂ (X.1 f2 f2) := by
    intro X
    rw [finset_univ_thetaInnerFace hn₁₁ hn₁₂ hn₂₂,
      Finset.prod_pair (thetaFace1_ne_thetaFace2 hn₁₁ hn₁₂ hn₂₂)]
    have hf1 : ({thetaFace1 hn₁₁ hn₁₂ hn₂₂, thetaFace2 hn₁₁ hn₁₂ hn₂₂} : Finset P.InnerFace).filter
        (fun q ↦ f1 ≤ q ∧ innerEdgeCard P f1 q ≠ 0) = {f1, f2} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      rcases eq_thetaFace1_or_thetaFace2 hn₁₁ hn₁₂ hn₂₂ q with rfl | rfl
      · exact iff_of_true ⟨Or.inl rfl, h1le1, by simpa [f1, hc11] using (by omega : n₁₁ ≠ 0)⟩
          (Or.inl rfl)
      · exact iff_of_true ⟨Or.inr rfl, h1le2, by simpa [f1, f2, hc12] using (by omega : n₁₂ ≠ 0)⟩
          (Or.inr rfl)
    have hf2 : ({thetaFace1 hn₁₁ hn₁₂ hn₂₂, thetaFace2 hn₁₁ hn₁₂ hn₂₂} : Finset P.InnerFace).filter
        (fun q ↦ f2 ≤ q ∧ innerEdgeCard P f2 q ≠ 0) = {f2} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      rcases eq_thetaFace1_or_thetaFace2 hn₁₁ hn₁₂ hn₂₂ q with rfl | rfl
      · exact iff_of_false (fun h ↦ hn21 h.2.1) (thetaFace1_ne_thetaFace2 hn₁₁ hn₁₂ hn₂₂)
      · exact iff_of_true ⟨Or.inr rfl, h2le2, by simpa [f2, hc22] using (by omega : n₂₂ ≠ 0)⟩ rfl
    dsimp only [f1, f2] at hf1 hf2
    rw [hf1, hf2, Finset.prod_pair (thetaFace1_ne_thetaFace2 hn₁₁ hn₁₂ hn₂₂),
      Finset.prod_singleton, hc11, hc12, hc22]
  dsimp only
  rw [card_switchingClass_planeGraph P (isVertexConnected_two_thetaGraph hn₁₁ hn₁₂ hn₂₂) M₀]
  trans ∑ X : PlaneGainMatrices P (faceGainVec P M₀),
      alphaCount n₁₁ (X.1 f1 f1) * alphaCount n₁₂ (X.1 f1 f2) * alphaCount n₂₂ (X.1 f2 f2)
  · exact Finset.sum_congr rfl fun X _ ↦ hterm X
  · exact Fintype.sum_equiv (planeGainMatricesThetaEquiv hn₁₁ hn₁₂ hn₂₂ hy1 hy2).symm _ _
      fun X ↦ by
        let e := planeGainMatricesThetaEquiv hn₁₁ hn₁₂ hn₂₂ hy1 hy2
        have hX : X = e (e.symm X) := (e.apply_symm_apply X).symm
        have h_app : ∀ k : Fin 4, (e k).1 = thetaGainMatrix hn₁₁ hn₁₂ hn₂₂
            (faceGainVec P M₀ f1 * star (thetaCrossRoot k)) (thetaCrossRoot k)
            (star (thetaCrossRoot k)) (thetaCrossRoot k * faceGainVec P M₀ f2) := fun _ ↦ rfl
        conv_lhs => rw [hX]
        rw [h_app]
        simp only [f1, f2, thetaGainMatrix_11, thetaGainMatrix_12, thetaGainMatrix_22]
        dsimp only [e, P]

/-- **Theta-graph switching class size formula (Case 1, `main.tex:657-677`)**: when
`\zeta_{G^\phi}(C₁) = 1` and `\zeta_{G^\phi}(C₂) = 1`, `|[G^\phi]|` equals
`α₁(n₁₁)α₁(n₁₂)α₁(n₂₂) + α_{-1}(n₁₁)α_{-1}(n₁₂)α_{-1}(n₂₂) + α_i(n₁₁)α_{-i}(n₁₂)α_{-i}(n₂₂)`
`+ α_{-i}(n₁₁)α_i(n₁₂)α_i(n₂₂)`. -/
theorem card_switchingClass_thetaGraph_one_one {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    (M₀ : MixedGraph (thetaGraph n₁₁ n₁₂ n₂₂))
    (hy1 : faceGainVec (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂) M₀ (thetaFace1 hn₁₁ hn₁₂ hn₂₂) = 1)
    (hy2 : faceGainVec (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂) M₀ (thetaFace2 hn₁₁ hn₁₂ hn₂₂) = 1) :
    Nat.card M₀.switchingClass =
      alphaCount n₁₁ 1 * alphaCount n₁₂ 1 * alphaCount n₂₂ 1 +
      alphaCount n₁₁ (-1) * alphaCount n₁₂ (-1) * alphaCount n₂₂ (-1) +
      alphaCount n₁₁ Complex.I * alphaCount n₁₂ (-Complex.I) * alphaCount n₂₂ (-Complex.I) +
      alphaCount n₁₁ (-Complex.I) * alphaCount n₁₂ Complex.I * alphaCount n₂₂ Complex.I := by
  have hgen := card_switchingClass_thetaGraph_general hn₁₁ hn₁₂ hn₂₂ M₀
  dsimp only at hgen
  rw [hgen, hy1, hy2, Fin.sum_univ_four]
  simp only [Fin.isValue, thetaCrossRoot_zero, thetaCrossRoot_one, thetaCrossRoot_two,
    thetaCrossRoot_three, star_one, star_neg, Complex.star_def, Complex.conj_I,
    neg_neg, one_mul, mul_one]

/-- **Theta-graph switching class size formula (Case 2, `main.tex:679-688`)**: when
`\zeta_{G^\phi}(C₁) = 1` and `\zeta_{G^\phi}(C₂) = -1`, `|[G^\phi]|` equals
`α₁(n₁₁)α₁(n₁₂)α_{-1}(n₂₂) + α_{-1}(n₁₁)α_{-1}(n₁₂)α₁(n₂₂) + α_i(n₁₁)α_{-i}(n₁₂)α_i(n₂₂)`
`+ α_{-i}(n₁₁)α_i(n₁₂)α_{-i}(n₂₂)`. -/
theorem card_switchingClass_thetaGraph_one_neg_one {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    (M₀ : MixedGraph (thetaGraph n₁₁ n₁₂ n₂₂))
    (hy1 : faceGainVec (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂) M₀ (thetaFace1 hn₁₁ hn₁₂ hn₂₂) = 1)
    (hy2 : faceGainVec (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂) M₀ (thetaFace2 hn₁₁ hn₁₂ hn₂₂) = -1) :
    Nat.card M₀.switchingClass =
      alphaCount n₁₁ 1 * alphaCount n₁₂ 1 * alphaCount n₂₂ (-1) +
      alphaCount n₁₁ (-1) * alphaCount n₁₂ (-1) * alphaCount n₂₂ 1 +
      alphaCount n₁₁ Complex.I * alphaCount n₁₂ (-Complex.I) * alphaCount n₂₂ Complex.I +
      alphaCount n₁₁ (-Complex.I) * alphaCount n₁₂ Complex.I * alphaCount n₂₂ (-Complex.I) := by
  have hgen := card_switchingClass_thetaGraph_general hn₁₁ hn₁₂ hn₂₂ M₀
  dsimp only at hgen
  rw [hgen, hy1, hy2, Fin.sum_univ_four]
  simp only [Fin.isValue, thetaCrossRoot_zero, thetaCrossRoot_one, thetaCrossRoot_two,
    thetaCrossRoot_three, star_one, star_neg, Complex.star_def, Complex.conj_I,
    neg_neg, one_mul, mul_neg_one]

/-- The number of switching equivalence classes `|\Omega_{\mathcal{M}}(\Theta)|` equals `16`. -/
theorem card_switchingClasses_thetaGraph {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    Nat.card (SwitchingClasses (thetaGraph n₁₁ n₁₂ n₂₂)) = 16 := by
  classical
  let P := thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂
  let _ : Fintype P.InnerFace := Fintype.ofFinite P.InnerFace
  have hnon : ∀ y : P.InnerFace → fourthRootsSubgroup,
      Nonempty (PlaneGainMatrices P (fun p ↦ ((y p : Circle) : ℂ))) := fun y ↦ by
    obtain ⟨k₁, hk₁⟩ :=
      mem_fourthRootsSubgroup_iff_exists_fourthRoot.mp (y (thetaFace1 hn₁₁ hn₁₂ hn₂₂)).2
    obtain ⟨k₂, hk₂⟩ :=
      mem_fourthRootsSubgroup_iff_exists_fourthRoot.mp (y (thetaFace2 hn₁₁ hn₁₂ hn₂₂)).2
    exact ⟨planeGainMatricesThetaEquiv hn₁₁ hn₁₂ hn₂₂ ⟨k₁, hk₁.symm⟩ ⟨k₂, hk₂.symm⟩ 0⟩
  let eqv : {y : P.InnerFace → fourthRootsSubgroup //
        Nonempty (PlaneGainMatrices P (fun p ↦ ((y p : Circle) : ℂ)))} ≃
      (P.InnerFace → fourthRootsSubgroup) :=
    ⟨Subtype.val, fun y ↦ ⟨y, hnon y⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcard_face : Fintype.card P.InnerFace = 2 := by
    rw [← Finset.card_univ, finset_univ_thetaInnerFace hn₁₁ hn₁₂ hn₂₂,
      Finset.card_pair (thetaFace1_ne_thetaFace2 hn₁₁ hn₁₂ hn₂₂)]
  rw [card_switchingClasses_planeGraph P (isVertexConnected_two_thetaGraph hn₁₁ hn₁₂ hn₂₂),
    Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_fun, card_fourthRootsSubgroup,
    hcard_face]
  norm_num

end ThetaClassSizeFormulas

section NonVacuityWitnesses

/-- The undirected mixed graph on `thetaGraph n₁₁ n₁₂ n₂₂` realizing `y = (1, 1)`. -/
def thetaMixedOneOne (n₁₁ n₁₂ n₂₂ : ℕ) : MixedGraph (thetaGraph n₁₁ n₁₂ n₂₂) :=
  MixedGraph.undirected (thetaGraph n₁₁ n₁₂ n₂₂)

/-- `thetaMixedOneOne` has inner face gains `(1, 1)`. -/
theorem faceGainVec_thetaMixedOneOne {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    (p : (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂).InnerFace) :
    faceGainVec (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂) (thetaMixedOneOne n₁₁ n₁₂ n₂₂) p = 1 :=
  MixedGraph.walkGain_undirected (thetaGraph n₁₁ n₁₂ n₂₂) _

/-- Mixed graph on `thetaGraph n₁₁ n₁₂ n₂₂` (`n₁₁, n₁₂, n₂₂ ≥ 2`) directing the first two edges
along the right outer path forward (`top → right 0 → ...`) and keeping all other edges undirected,
realizing `y = (1, -1)`. -/
def thetaMixedOneNegOne (n₁₁ n₁₂ n₂₂ : ℕ) : MixedGraph (thetaGraph n₁₁ n₁₂ n₂₂) where
  edgeSet := Set.ofPred fun (u, v) ↦ (thetaGraph n₁₁ n₁₂ n₂₂).Adj u v ∧
    ¬ (∃ i : Fin n₂₂, i.1 < 2 ∧
      v = thetaRightPt n₁₁ n₁₂ n₂₂ i.castSucc ∧
      u = thetaRightPt n₁₁ n₁₂ n₂₂ i.succ)
  underlying_iff' u v := by
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact h
      · exact h.symm
    · intro hadj
      by_cases hbad : ∃ i : Fin n₂₂, i.1 < 2 ∧
          v = thetaRightPt n₁₁ n₁₂ n₂₂ i.castSucc ∧
          u = thetaRightPt n₁₁ n₁₂ n₂₂ i.succ
      · refine Or.inr ⟨hadj.symm, ?_⟩
        rintro ⟨j, _, hj1, hj2⟩
        obtain ⟨i, _, hi1, hi2⟩ := hbad
        have hij1 := congrArg Fin.val (thetaRightPt_injective (hi1.symm.trans hj2))
        have hij2 := congrArg Fin.val (thetaRightPt_injective (hi2.symm.trans hj1))
        simp at hij1 hij2
        omega
      · exact Or.inl ⟨hadj, hbad⟩

private lemma thetaMixedOneNegOne_left_one {n₁₁ n₁₂ n₂₂ : ℕ} (hn₁₁ : 2 ≤ n₁₁) (i : Fin n₁₁) :
    (thetaMixedOneNegOne n₁₁ n₁₂ n₂₂).hermitianMatrix
        (thetaLeftPt n₁₁ n₁₂ n₂₂ i.succ) (thetaLeftPt n₁₁ n₁₂ n₂₂ i.castSucc) = 1 := by
  have hadj := (thetaGraph_adj_left (n₁₁ := n₁₁) (n₁₂ := n₁₂) (n₂₂ := n₂₂) i).symm
  have hL : s(thetaLeftPt n₁₁ n₁₂ n₂₂ i.castSucc, thetaLeftPt n₁₁ n₁₂ n₂₂ i.succ) ∈
      thetaLeftEdges n₁₁ n₁₂ n₂₂ :=
    thetaLeftEdges_def n₁₁ n₁₂ n₂₂ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine MixedGraph.hermitianMatrix_apply_of_both ⟨hadj, ?_⟩ ⟨hadj.symm, ?_⟩
  · rintro ⟨j, _, hj1, hj2⟩
    have hR : s(thetaLeftPt n₁₁ n₁₂ n₂₂ i.castSucc, thetaLeftPt n₁₁ n₁₂ n₂₂ i.succ) ∈
        thetaRightEdges n₁₁ n₁₂ n₂₂ := by
      rw [hj1, hj2]
      exact thetaRightEdges_def n₁₁ n₁₂ n₂₂ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
    exact Finset.disjoint_left.mp (disjoint_thetaLeftEdges_thetaRightEdges hn₁₁) hL hR
  · rintro ⟨j, _, hj1, hj2⟩
    have hR : s(thetaLeftPt n₁₁ n₁₂ n₂₂ i.castSucc, thetaLeftPt n₁₁ n₁₂ n₂₂ i.succ) ∈
        thetaRightEdges n₁₁ n₁₂ n₂₂ := by
      rw [hj1, hj2, Sym2.eq_swap]
      exact thetaRightEdges_def n₁₁ n₁₂ n₂₂ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
    exact Finset.disjoint_left.mp (disjoint_thetaLeftEdges_thetaRightEdges hn₁₁) hL hR

private lemma thetaMixedOneNegOne_mid_one {n₁₁ n₁₂ n₂₂ : ℕ} (hn₁₂ : 2 ≤ n₁₂) (i : Fin n₁₂) :
    (thetaMixedOneNegOne n₁₁ n₁₂ n₂₂).hermitianMatrix
        (thetaMidPt n₁₁ n₁₂ n₂₂ i.castSucc) (thetaMidPt n₁₁ n₁₂ n₂₂ i.succ) = 1 := by
  have hadj := thetaGraph_adj_mid (n₁₁ := n₁₁) (n₁₂ := n₁₂) (n₂₂ := n₂₂) i
  have hM : s(thetaMidPt n₁₁ n₁₂ n₂₂ i.castSucc, thetaMidPt n₁₁ n₁₂ n₂₂ i.succ) ∈
      thetaMidEdges n₁₁ n₁₂ n₂₂ :=
    thetaMidEdges_def n₁₁ n₁₂ n₂₂ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine MixedGraph.hermitianMatrix_apply_of_both ⟨hadj, ?_⟩ ⟨hadj.symm, ?_⟩
  · rintro ⟨j, _, hj1, hj2⟩
    have hR : s(thetaMidPt n₁₁ n₁₂ n₂₂ i.castSucc, thetaMidPt n₁₁ n₁₂ n₂₂ i.succ) ∈
        thetaRightEdges n₁₁ n₁₂ n₂₂ := by
      rw [hj1, hj2, Sym2.eq_swap]
      exact thetaRightEdges_def n₁₁ n₁₂ n₂₂ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
    exact Finset.disjoint_left.mp (disjoint_thetaMidEdges_thetaRightEdges hn₁₂) hM hR
  · rintro ⟨j, _, hj1, hj2⟩
    have hR : s(thetaMidPt n₁₁ n₁₂ n₂₂ i.castSucc, thetaMidPt n₁₁ n₁₂ n₂₂ i.succ) ∈
        thetaRightEdges n₁₁ n₁₂ n₂₂ := by
      rw [hj1, hj2]
      exact thetaRightEdges_def n₁₁ n₁₂ n₂₂ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
    exact Finset.disjoint_left.mp (disjoint_thetaMidEdges_thetaRightEdges hn₁₂) hM hR

private lemma thetaMixedOneNegOne_right_val {n₁₁ n₁₂ n₂₂ : ℕ} (i : Fin n₂₂) :
    (thetaMixedOneNegOne n₁₁ n₁₂ n₂₂).hermitianMatrix
        (thetaRightPt n₁₁ n₁₂ n₂₂ i.castSucc) (thetaRightPt n₁₁ n₁₂ n₂₂ i.succ) =
      if i.1 < 2 then Complex.I else 1 := by
  have hadj := thetaGraph_adj_right (n₁₁ := n₁₁) (n₁₂ := n₁₂) (n₂₂ := n₂₂) i
  have h1 : (thetaMixedOneNegOne n₁₁ n₁₂ n₂₂).rel
      (thetaRightPt n₁₁ n₁₂ n₂₂ i.castSucc) (thetaRightPt n₁₁ n₁₂ n₂₂ i.succ) := by
    refine ⟨hadj, ?_⟩
    rintro ⟨j, _, hj1, hj2⟩
    have h1' := congrArg Fin.val (thetaRightPt_injective hj1)
    have h2' := congrArg Fin.val (thetaRightPt_injective hj2)
    simp at h1' h2'
    omega
  by_cases hi : i.1 < 2
  · simp only [hi, ↓reduceIte]
    refine MixedGraph.hermitianMatrix_apply_of_fwd h1 ?_
    rintro ⟨_, hnot⟩
    exact hnot ⟨i, hi, rfl, rfl⟩
  · simp only [hi, ↓reduceIte]
    refine MixedGraph.hermitianMatrix_apply_of_both h1 ⟨hadj.symm, ?_⟩
    rintro ⟨j, hj_lt, hj1, _⟩
    have hij := congrArg Fin.val (thetaRightPt_injective hj1)
    simp at hij
    omega

/-- `thetaMixedOneNegOne` realizes `(1, -1)` as its inner face gains on `thetaPlaneGraph`. -/
theorem faceGainVec_thetaMixedOneNegOne {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    faceGainVec (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂) (thetaMixedOneNegOne n₁₁ n₁₂ n₂₂)
        (thetaFace1 hn₁₁ hn₁₂ hn₂₂) = 1 ∧
      faceGainVec (thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂) (thetaMixedOneNegOne n₁₁ n₁₂ n₂₂)
        (thetaFace2 hn₁₁ hn₁₂ hn₂₂) = -1 := by
  classical
  let M := thetaMixedOneNegOne n₁₁ n₁₂ n₂₂
  let P := thetaPlaneGraph hn₁₁ hn₁₂ hn₂₂
  let f1 := thetaFace1 hn₁₁ hn₁₂ hn₂₂
  let f2 := thetaFace2 hn₁₁ hn₁₂ hn₂₂
  let _ : Fintype P.InnerFace := Fintype.ofFinite P.InnerFace
  have h2 := isVertexConnected_two_thetaGraph hn₁₁ hn₁₂ hn₂₂
  have h11 : sharedInnerGain P M f1 f1 = 1 := by
    rw [sharedInnerGain_def]
    refine Finset.prod_eq_one fun d hd ↦ ?_
    rw [mem_sharedInnerDartFinset_iff, mem_sharedInnerDarts_theta_11] at hd
    obtain ⟨i, rfl⟩ := hd
    exact thetaMixedOneNegOne_left_one hn₁₁ i
  have h12 : sharedInnerGain P M f1 f2 = 1 := by
    rw [sharedInnerGain_def]
    refine Finset.prod_eq_one fun d hd ↦ ?_
    rw [mem_sharedInnerDartFinset_iff, mem_sharedInnerDarts_theta_12] at hd
    obtain ⟨i, rfl⟩ := hd
    exact thetaMixedOneNegOne_mid_one hn₁₂ i
  have h21 : sharedInnerGain P M f2 f1 = 1 := by
    rw [sharedInnerGain_def]
    refine Finset.prod_eq_one fun d hd ↦ ?_
    rw [mem_sharedInnerDartFinset_iff, mem_sharedInnerDarts_theta_21] at hd
    obtain ⟨i, rfl⟩ := hd
    rw [dartGain_symm, dartGain_def]
    dsimp only [M, thetaMidDartFwd]
    rw [thetaMixedOneNegOne_mid_one hn₁₂ i, star_one]
  have h22 : sharedInnerGain P M f2 f2 = -1 := by
    rw [sharedInnerGain_def]
    have hbij : (∏ d ∈ sharedInnerDartFinset P f2 f2, dartGain M d) =
        ∏ i : Fin n₂₂, dartGain M (thetaRightDartFwd i) := by
      refine (Finset.prod_bij (fun i _ ↦ thetaRightDartFwd i)
        (fun i _ ↦ (mem_sharedInnerDartFinset_iff P f2 f2 _).mpr
          ((mem_sharedInnerDarts_theta_22 hn₁₁ hn₁₂ hn₂₂ _).mpr ⟨i, rfl⟩))
        (fun _ _ _ _ h ↦ thetaRightDartFwd_injective h)
        (fun d hd ↦ by
          obtain ⟨i, rfl⟩ := (mem_sharedInnerDarts_theta_22 hn₁₁ hn₁₂ hn₂₂ d).mp
            ((mem_sharedInnerDartFinset_iff P f2 f2 d).mp hd)
          exact ⟨i, Finset.mem_univ i, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hbij]
    have hprod_val : (∏ i : Fin n₂₂, dartGain M (thetaRightDartFwd i)) =
        ∏ i : Fin n₂₂, (if i.1 < 2 then Complex.I else 1) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact thetaMixedOneNegOne_right_val i
    rw [hprod_val]
    let i0 : Fin n₂₂ := ⟨0, by omega⟩
    let i1 : Fin n₂₂ := ⟨1, hn₂₂⟩
    have h01 : i0 ≠ i1 := Fin.ne_of_val_ne Nat.zero_ne_one
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n₂₂ ↦ i.1 < 2)]
    have hfilt : (Finset.univ.filter fun i : Fin n₂₂ ↦ i.1 < 2) = {i0, i1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, i0, i1]
      omega
    have hrest : (∏ i ∈ Finset.univ.filter (fun i : Fin n₂₂ ↦ ¬ i.1 < 2),
        (if i.1 < 2 then Complex.I else 1)) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      simp [(Finset.mem_filter.mp hi).2]
    rw [hfilt, Finset.prod_pair h01, hrest, mul_one]
    have h0lt : i0.1 < 2 := by simp [i0]
    have h1lt : i1.1 < 2 := by simp [i1]
    simp [h0lt, h1lt]
  constructor
  · rw [faceGainVec_apply, ← prod_sharedInnerGain_eq_walkGain h2 P M f1,
      finset_univ_thetaInnerFace hn₁₁ hn₁₂ hn₂₂,
      Finset.prod_pair (thetaFace1_ne_thetaFace2 hn₁₁ hn₁₂ hn₂₂), h11, h12, mul_one]
  · rw [faceGainVec_apply, ← prod_sharedInnerGain_eq_walkGain h2 P M f2,
      finset_univ_thetaInnerFace hn₁₁ hn₁₂ hn₂₂,
      Finset.prod_pair (thetaFace1_ne_thetaFace2 hn₁₁ hn₁₂ hn₂₂), h21, h22, one_mul]

/-- Non-vacuity witness instantiating Theorem 4.8 and Case (1) (`main.tex:670-677`) on
`thetaGraph 2 2 2` with `thetaMixedOneOne`, yielding switching class cardinality `51`. -/
theorem planeGraphs_witness_theta222_one_one :
    let P := thetaPlaneGraph (n₁₁ := 2) (n₁₂ := 2) (n₂₂ := 2) le_rfl le_rfl le_rfl
    let M₀ := thetaMixedOneOne 2 2 2
    (thetaGraph 2 2 2).IsVertexConnected 2 ∧
      Nat.card P.InnerFace = 2 ∧
      faceGainVec P M₀ (thetaFace1 le_rfl le_rfl le_rfl) = 1 ∧
      faceGainVec P M₀ (thetaFace2 le_rfl le_rfl le_rfl) = 1 ∧
      Nat.card (PlaneGainMatrices P (faceGainVec P M₀)) = 4 ∧
      Nat.card M₀.switchingClass = 51 := by
  intro P M₀
  have hy1 := faceGainVec_thetaMixedOneOne (n₁₁ := 2) (n₁₂ := 2) (n₂₂ := 2)
    le_rfl le_rfl le_rfl (thetaFace1 le_rfl le_rfl le_rfl)
  have hy2 := faceGainVec_thetaMixedOneOne (n₁₁ := 2) (n₁₂ := 2) (n₂₂ := 2)
    le_rfl le_rfl le_rfl (thetaFace2 le_rfl le_rfl le_rfl)
  have hcardF : Nat.card P.InnerFace = 2 := by
    classical
    let _ : Fintype P.InnerFace := Fintype.ofFinite P.InnerFace
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      finset_univ_thetaInnerFace le_rfl le_rfl le_rfl,
      Finset.card_pair (thetaFace1_ne_thetaFace2 le_rfl le_rfl le_rfl)]
  have h1 : alphaCount 2 1 = 3 := by
    rw [alphaCount_eq_of_even_one (by decide)]; norm_num
  have hm1 : alphaCount 2 (-1) = 2 := by
    rw [alphaCount_eq_of_even_neg_one (by decide)]; norm_num
  have hI : alphaCount 2 Complex.I = 2 := by
    rw [alphaCount_eq_of_even_I (by decide)]; norm_num
  have hnI : alphaCount 2 (-Complex.I) = 2 := by
    rw [alphaCount_eq_of_even_neg_I (by decide)]; norm_num
  refine ⟨isVertexConnected_two_thetaGraph le_rfl le_rfl le_rfl, hcardF, hy1, hy2,
    card_planeGainMatrices_thetaGraph le_rfl le_rfl le_rfl (hy1 ▸ ⟨0, rfl⟩) (hy2 ▸ ⟨0, rfl⟩), ?_⟩
  rw [card_switchingClass_thetaGraph_one_one le_rfl le_rfl le_rfl M₀ hy1 hy2, h1, hm1, hI, hnI]

/-- Non-vacuity witness instantiating Case (2) (`main.tex:679-688`) on `thetaGraph 2 2 2` with
`thetaMixedOneNegOne`, yielding switching class cardinality `46`. -/
theorem planeGraphs_witness_theta222_one_neg_one :
    let P := thetaPlaneGraph (n₁₁ := 2) (n₁₂ := 2) (n₂₂ := 2) le_rfl le_rfl le_rfl
    let M₁ := thetaMixedOneNegOne 2 2 2
    faceGainVec P M₁ (thetaFace1 le_rfl le_rfl le_rfl) = 1 ∧
      faceGainVec P M₁ (thetaFace2 le_rfl le_rfl le_rfl) = -1 ∧
      Nat.card (PlaneGainMatrices P (faceGainVec P M₁)) = 4 ∧
      Nat.card M₁.switchingClass = 46 := by
  intro P M₁
  obtain ⟨hy1, hy2⟩ := faceGainVec_thetaMixedOneNegOne (n₁₁ := 2) (n₁₂ := 2) (n₂₂ := 2)
    le_rfl le_rfl le_rfl
  have h1 : alphaCount 2 1 = 3 := by
    rw [alphaCount_eq_of_even_one (by decide)]; norm_num
  have hm1 : alphaCount 2 (-1) = 2 := by
    rw [alphaCount_eq_of_even_neg_one (by decide)]; norm_num
  have hI : alphaCount 2 Complex.I = 2 := by
    rw [alphaCount_eq_of_even_I (by decide)]; norm_num
  have hnI : alphaCount 2 (-Complex.I) = 2 := by
    rw [alphaCount_eq_of_even_neg_I (by decide)]; norm_num
  refine ⟨hy1, hy2,
    card_planeGainMatrices_thetaGraph le_rfl le_rfl le_rfl (hy1 ▸ ⟨0, rfl⟩) (hy2 ▸ ⟨1, rfl⟩), ?_⟩
  rw [card_switchingClass_thetaGraph_one_neg_one le_rfl le_rfl le_rfl M₁ hy1 hy2, h1, hm1, hI, hnI]

end NonVacuityWitnesses

attribute [nolint defsWithUnderscore] planeGainMatricesThetaEquiv thetaCrossRoot thetaFace1
  thetaFace2 thetaGainMatrix thetaMixedOneNegOne thetaMixedOneOne thetaPlaneGraph

end Papers.arxiv_2103_13632
