module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hemanshu Kaul, Adam Rumpf, "A linear input
   dependence model for interdependent networks", arXiv:2102.05248 (arXiv:2102.05248v2),
   https://arxiv.org/abs/2102.05248, DOI: https://doi.org/10.1016/j.ejor.2022.01.020. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05248.IncidenceRank

import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Basis Characterization via `D` and Simplified Submatrix `\hat{D}`

Main basis characterization theorems (Section 4.2 and Appendix A) of Hemanshu Kaul and Adam Rumpf,
*A Linear Input Dependence Model for Interdependent Networks*, `arXiv:2102.05248v2` (*European
Journal of Operational Research* 302(2):781–797, 2022), formalized under standard Lean axioms:

- Square `r × r` dimension of `P.basisDMatrix C₀` whenever `|B| = |V| + |I| - 1` and
  `P.basicIndepArcs` forms a forest (`card_rows_basisDMatrix_eq_card_cols`).
- General block-elimination rank identity
  `P.basisMatrix.rank = (|V| - componentCount) + (P.basisDMatrix C₀).rank`
  (`rank_basisMatrix_eq_add_rank_basisDMatrix`), invariance of `(P.basisDMatrix C₀).rank` across
  omitted components `C₀`, and full-rank equivalence
  `P.basisMatrix.rank = |V| + |I| - 1 ↔ (P.basisDMatrix C₀).rank = |basicInterdepVars|`
  (`rank_basisMatrix_eq_iff_rank_basisDMatrix`).
- Graph-theoretic basis characterization `P.IsValidBasis ↔ P.B.card = |V| + |I| - 1 ∧
  P.IsGoodForest` (`isValidBasis_iff_isGoodForest`), and bijectivity of `D *ᵥ ·` and `Dᵀ *ᵥ ·` on
  every valid basis.
- Simplified `r_a × r_a` characterization `(P.basisDMatrix C₀).rank = (P.reducedDMatrix C₀).rank +
  |basicSlacks|` (`rank_basisDMatrix_eq_rank_reducedDMatrix_add`), full-rank equivalence
  `rank_basisDMatrix_iff_rank_reducedDMatrix` (including `r_a = 0`), basis rank corollary
  `rank_basisMatrix_eq_iff_rank_reducedDMatrix`, and bijectivity of `\hat{D} *ᵥ ·` and
  `\hat{D}ᵀ *ᵥ ·` on every valid basis.

## Main declarations

In `Papers.«arxiv-2102.05248».LidNetwork.BasisPartition`:
- `card_rows_basisDMatrix_eq_card_cols`, `rank_basisMatrix_eq_add_rank_basisDMatrix`,
  `rank_basisDMatrix_eq_of_isForest`, `rank_basisMatrix_eq_iff_rank_basisDMatrix`,
  `isValidBasis_iff_isGoodForest`.
- `bijective_mulVec_basisDMatrix`, `bijective_mulVec_transpose_basisDMatrix`.
- `rank_basisDMatrix_eq_rank_reducedDMatrix_add`, `rank_basisDMatrix_iff_rank_reducedDMatrix`,
  `rank_basisMatrix_eq_iff_rank_reducedDMatrix`, `bijective_mulVec_reducedDMatrix`,
  `bijective_mulVec_transpose_reducedDMatrix`.

## Source correspondence

- `sec_basis.tex`: `\label{lemma:characterization}` (`rank_basisMatrix_eq_add_rank_basisDMatrix`,
  `rank_basisMatrix_eq_iff_rank_basisDMatrix`), `\label{thm:basisdef}`
  (`isValidBasis_iff_isGoodForest`).
- `app_basis.tex`: `\label{eqn:ddefblock}`, `\label{eqn:dhatdef}`, `\label{obs:dhat}`
  (`rank_basisDMatrix_eq_rank_reducedDMatrix_add`, `rank_basisDMatrix_iff_rank_reducedDMatrix`),
  `\label{cor:dhat}` (`rank_basisMatrix_eq_iff_rank_reducedDMatrix`).

## Formalization notes

None.
-/

public section

open Finset Matrix
open scoped BigOperators Matrix Graph

namespace Papers.arxiv_2102_05248

namespace LidNetwork

namespace BasisPartition

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I] {N : LidNetwork V E I}

/-! ### 1. Matrix `D` Dimensions and Rank Reduction -/

/-- When `|B| = |V| + |I| - 1` and `P.basicIndepArcs` forms a forest, `P.basisDMatrix C₀` is a
square `r × r` matrix (`Fintype.card rows = Fintype.card cols = P.basicInterdepVars.card`). -/
theorem card_rows_basisDMatrix_eq_card_cols (P : N.BasisPartition) [Nonempty V]
    (hcard : P.B.card = Fintype.card V + Fintype.card I - 1)
    (hforest : (N.arcSubgraph P.basicIndepArcs).IsForest)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    Fintype.card (P.otherComponents C₀ ⊕ I) = P.basicInterdepVars.card ∧
      Fintype.card (P.basicInterdepArcs ⊕ P.basicSlacks) = P.basicInterdepVars.card := by
  classical
  let Gind := N.arcSubgraph P.basicIndepArcs
  let _ : Fintype Gind.ConnectedComponent := Fintype.ofFinite Gind.ConnectedComponent
  obtain ⟨hpr, hcomp⟩ := P.card_interdep_ge_and_componentCount_eq hcard hforest
  have hcc : Fintype.card Gind.ConnectedComponent =
      P.basicInterdepVars.card - Fintype.card I + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Graph.componentCount_def, hcomp]
  have hother : (P.otherComponents C₀).card = P.basicInterdepVars.card - Fintype.card I := by
    have heq : P.otherComponents C₀ = Finset.univ.erase C₀ := by
      ext C; simp
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ C₀), Finset.card_univ, hcc]
    omega
  refine ⟨?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_coe, hother]; omega
  · rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
      ← P.card_basicInterdepVars_eq_arcs_add_slacks]

private lemma rank_submatrix_drop_zero_row {m n : Type*} [Finite m] [Fintype n]
    (M : Matrix m n ℝ) (r₀ : m) (hr₀ : ∀ j, M r₀ j = 0) :
    (M.submatrix (Subtype.val : {r : m // r ≠ r₀} → m) id).rank = M.rank := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  rw [← Matrix.rank_transpose, ← Matrix.rank_transpose M]
  let Msub := M.submatrix (Subtype.val : {r : m // r ≠ r₀} → m) id
  have hle : Msubᵀ.rank ≤ Mᵀ.rank := by
    simpa [Msub, Matrix.transpose_submatrix] using Matrix.rank_submatrix_le Mᵀ id Subtype.val
  have hge : Mᵀ.rank ≤ Msubᵀ.rank := by
    have hrange : LinearMap.range Mᵀ.mulVecLin ≤ LinearMap.range Msubᵀ.mulVecLin := by
      rintro _ ⟨π, rfl⟩
      refine ⟨fun r ↦ π r.1, ?_⟩
      ext j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Msub,
        Matrix.submatrix_apply, id_eq]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀), hr₀ j, zero_mul, zero_add]
      exact (Finset.sum_subtype (Finset.univ.erase r₀)
        (fun x ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ x)))
        (fun r ↦ M r j * π r)).symm
    exact Submodule.finrank_mono hrange
  exact le_antisymm hle hge

private lemma bijective_mulVec_of_rank_eq_card {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (hcard : Fintype.card m = Fintype.card n)
    (hrank : M.rank = Fintype.card n) :
    Function.Bijective M.mulVec := by
  have hinj : Function.Injective M.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective M).mp hrank
  have htop : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change M.rank = Module.finrank ℝ (m → ℝ)
    rw [hrank, Module.finrank_fintype_fun_eq_card, hcard]
  refine ⟨hinj, fun b ↦ ?_⟩
  have hb : b ∈ LinearMap.range M.mulVecLin := htop ▸ Submodule.mem_top
  rcases hb with ⟨x, hx⟩
  exact ⟨x, hx⟩

/-- General rank decomposition for `LIDM-B` bases: whenever the basic independent arcs form a
forest `Gind = N.arcSubgraph P.basicIndepArcs`, for any omitted component `C₀`,
`rank(B) = (|V| - componentCount(Gind)) + rank(basisDMatrix P C₀)`. -/
theorem rank_basisMatrix_eq_add_rank_basisDMatrix (P : N.BasisPartition)
    (hforest : (N.arcSubgraph P.basicIndepArcs).IsForest)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    P.basisMatrix.rank =
      (Fintype.card V - (N.arcSubgraph P.basicIndepArcs).componentCount) +
        (P.basisDMatrix C₀).rank := by
  classical
  let Gind := N.arcSubgraph P.basicIndepArcs
  let _ : Fintype Gind.ConnectedComponent := Fintype.ofFinite Gind.ConnectedComponent
  let comp : V → Gind.ConnectedComponent := fun v ↦ Gind.connectedComponentOf v (Set.mem_univ v)
  let root : Gind.ConnectedComponent → V := fun C ↦ Classical.choose C.property.nonempty
  have hroot (C : Gind.ConnectedComponent) : root C ∈ V(C.1) :=
    Classical.choose_spec C.property.nonempty
  have hroot_comp (C : Gind.ConnectedComponent) : comp (root C) = C :=
    (Graph.ConnectedComponent.eq_connectedComponentOf (hroot C)).symm
  let Vnonroot := {v : V // v ≠ root (comp v)}
  let rowVEquiv : Vnonroot ⊕ Gind.ConnectedComponent ≃ V :=
    { toFun := Sum.elim Subtype.val root
      invFun := fun v ↦ if hv : v = root (comp v) then .inr (comp v) else .inl ⟨v, hv⟩
      left_inv := by
        rintro (⟨v, hv⟩ | C)
        · simp [hv]
        · simp [hroot_comp C]
      right_inv := fun v ↦ by
        by_cases hv : v = root (comp v)
        · dsimp only; rw [dite_eq_left hv, Sum.elim_inr]; exact hv.symm
        · dsimp only; rw [dite_eq_right hv, Sum.elim_inl] }
  let S_block : Matrix Gind.ConnectedComponent Vnonroot ℝ :=
    Matrix.of fun C (v : Vnonroot) ↦ if comp v.1 = C then (1 : ℝ) else 0
  let L_V : Matrix (Vnonroot ⊕ Gind.ConnectedComponent) (Vnonroot ⊕ Gind.ConnectedComponent) ℝ :=
    Matrix.fromBlocks 1 0 S_block 1
  have hLV_unit : IsUnit L_V :=
    (Matrix.isUnit_fromBlocks_zero₁₂ (A := (1 : Matrix Vnonroot Vnonroot ℝ))
      (C := S_block) (D := (1 : Matrix Gind.ConnectedComponent Gind.ConnectedComponent ℝ))).mpr
      ⟨isUnit_one, isUnit_one⟩
  let colEquiv : P.basicIndepArcs ⊕ (P.basicInterdepArcs ⊕ P.basicSlacks) ≃ P.B :=
    { toFun := Sum.elim
        (fun e ↦ ⟨Sum.inl e.1, (P.mem_basicIndepArcs e.1).mp e.2 |>.1⟩)
        (Sum.elim
          (fun e ↦ ⟨Sum.inl e.1, (P.mem_basicInterdepArcs e.1).mp e.2 |>.1⟩)
          (fun t ↦ ⟨Sum.inr t.1, (P.mem_basicSlacks t.1).mp t.2⟩))
      invFun := fun ⟨b, hb⟩ ↦ by
        rcases b with e | t
        · by_cases he : N.IsIndepArc e
          · exact .inl ⟨e, (P.mem_basicIndepArcs e).mpr ⟨hb, he⟩⟩
          · exact .inr (.inl ⟨e, (P.mem_basicInterdepArcs e).mpr ⟨hb, by
              rwa [N.isIndepArc_iff, not_not] at he⟩⟩)
        · exact .inr (.inr ⟨t, (P.mem_basicSlacks t).mpr hb⟩)
      left_inv := by
        rintro (⟨e, he⟩ | (⟨e, he⟩ | ⟨t, ht⟩))
        · have hind : N.IsIndepArc e := ((P.mem_basicIndepArcs e).mp he).2
          dsimp only [Sum.elim_inl]; rw [dite_eq_left hind]
        · have hnot : ¬ N.IsIndepArc e := by
            rw [N.isIndepArc_iff, not_not]; exact ((P.mem_basicInterdepArcs e).mp he).2
          dsimp only [Sum.elim_inr, Sum.elim_inl]; rw [dite_eq_right hnot]
        · rfl
      right_inv := by
        rintro ⟨e | t, hb⟩
        · by_cases he : N.IsIndepArc e
          · dsimp only; rw [dite_eq_left he, Sum.elim_inl]
          · dsimp only; rw [dite_eq_right he, Sum.elim_inr, Sum.elim_inl]
        · rfl }
  let L : Matrix ((Vnonroot ⊕ Gind.ConnectedComponent) ⊕ I)
      ((Vnonroot ⊕ Gind.ConnectedComponent) ⊕ I) ℝ :=
    Matrix.fromBlocks L_V 0 0 1
  have hL_unit : IsUnit L :=
    (Matrix.isUnit_fromBlocks_zero₂₁ (A := L_V) (B := 0) (D := (1 : Matrix I I ℝ))).mpr
      ⟨hLV_unit, isUnit_one⟩
  let B₀ := P.basisMatrix.submatrix (rowVEquiv.sumCongr (Equiv.refl I)) colEquiv
  let B₁ := L * B₀
  have hrank_B : P.basisMatrix.rank = B₁.rank := by
    rw [← Matrix.rank_submatrix P.basisMatrix (rowVEquiv.sumCongr (Equiv.refl I)) colEquiv]
    change B₀.rank = (L * B₀).rank
    exact (Matrix.rank_mul_eq_right_of_isUnit_det L B₀
      ((Matrix.isUnit_iff_isUnit_det L).mp hL_unit)).symm
  let rowAssoc : Vnonroot ⊕ (Gind.ConnectedComponent ⊕ I) ≃
      (Vnonroot ⊕ Gind.ConnectedComponent) ⊕ I :=
    (Equiv.sumAssoc Vnonroot Gind.ConnectedComponent I).symm
  let B₂ := B₁.submatrix rowAssoc id
  have hrank_B₂ : B₁.rank = B₂.rank :=
    (Matrix.rank_submatrix B₁ rowAssoc (Equiv.refl _)).symm
  have hV_card : Fintype.card Vnonroot = Fintype.card P.basicIndepArcs := by
    rw [Fintype.card_coe]; exact N.card_nonroot_eq_card_of_isForest hforest hroot
  let eArc : Vnonroot ≃ P.basicIndepArcs := Fintype.equivOfCardEq hV_card
  let T_tilde : Matrix Vnonroot Vnonroot ℝ :=
    Matrix.of fun (v : Vnonroot) (e : Vnonroot) ↦ N.incMatrix v.1 (eArc e).1
  have hT_unit : IsUnit T_tilde := N.isUnit_nonrootIncMatrix_of_isForest hroot eArc
  let M_full : Matrix (Gind.ConnectedComponent ⊕ I) (P.basicInterdepArcs ⊕ P.basicSlacks) ℝ :=
    Matrix.fromBlocks
      (Matrix.of fun C e ↦ N.treeDelta P.basicIndepArcs C e.1)
      0
      (Matrix.of fun t e ↦ N.linkingMatrix t e.1)
      (Matrix.of fun t s ↦ if t = s.1 then (1 : ℝ) else 0)
  let B_tilde : Matrix Vnonroot (P.basicInterdepArcs ⊕ P.basicSlacks) ℝ :=
    Matrix.of fun v col ↦ match col with
      | .inl e => N.incMatrix v.1 e.1
      | .inr _ => 0
  let B₃ := B₂.submatrix id (Equiv.sumCongr eArc (Equiv.refl _))
  have hrank_B₃ : B₂.rank = B₃.rank :=
    (Matrix.rank_submatrix B₂ (Equiv.refl _) (Equiv.sumCongr eArc (Equiv.refl _))).symm
  have hB₃_blocks : B₃ = Matrix.fromBlocks T_tilde B_tilde 0 M_full := by
    have hL_row_Vnonroot (v : Vnonroot)
        (x : P.basicIndepArcs ⊕ (P.basicInterdepArcs ⊕ P.basicSlacks)) :
        B₁ (.inl (.inl v)) x = B₀ (.inl (.inl v)) x := by
      change (L * B₀) (.inl (.inl v)) x = _
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have h2 : ∑ t : I, L (.inl (.inl v)) (.inr t) * B₀ (.inr t) x = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by simp [L]
      rw [h2, add_zero, Fintype.sum_sum_type]
      have h1a : ∑ v' : Vnonroot, L (.inl (.inl v)) (.inl (.inl v')) * B₀ (.inl (.inl v')) x =
          B₀ (.inl (.inl v)) x := by
        rw [Finset.sum_eq_single v]
        · simp [L, L_V]
        · intro v' _ hv'; simp [L, L_V, hv'.symm]
        · intro h; exact (h (Finset.mem_univ v)).elim
      have h1b : ∑ C : Gind.ConnectedComponent,
          L (.inl (.inl v)) (.inl (.inr C)) * B₀ (.inl (.inr C)) x = 0 :=
        Finset.sum_eq_zero fun C _ ↦ by simp [L, L_V]
      rw [h1a, h1b, add_zero]
    have hL_row_C (C : Gind.ConnectedComponent)
        (x : P.basicIndepArcs ⊕ (P.basicInterdepArcs ⊕ P.basicSlacks)) :
        B₁ (.inl (.inr C)) x =
          ∑ v : V, if comp v = C then B₀ (.inl (rowVEquiv.symm v)) x else 0 := by
      change (L * B₀) (.inl (.inr C)) x = _
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have h2 : ∑ t : I, L (.inl (.inr C)) (.inr t) * B₀ (.inr t) x = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by simp [L]
      rw [h2, add_zero, Fintype.sum_sum_type, ← Equiv.sum_comp rowVEquiv, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hcomp_v : comp (rowVEquiv (.inl v)) = comp v.1 := rfl
        have hsymm : rowVEquiv.symm (rowVEquiv (.inl v)) = .inl v := rowVEquiv.left_inv (.inl v)
        rw [hcomp_v, hsymm]
        change L_V (.inr C) (.inl v) * B₀ (.inl (.inl v)) x =
          if comp v.1 = C then B₀ (.inl (.inl v)) x else 0
        simp [L_V, S_block]
      · have hsymm_root (C' : Gind.ConnectedComponent) : rowVEquiv.symm (root C') =
            (Sum.inr C' : Vnonroot ⊕ Gind.ConnectedComponent) := by
          dsimp only [rowVEquiv, Equiv.coe_fn_symm_mk]
          rw [dite_eq_left (by rw [hroot_comp C']), hroot_comp C']
        have hrhs : (∑ C' : Gind.ConnectedComponent,
            if comp (rowVEquiv (.inr C')) = C then
              B₀ (.inl (rowVEquiv.symm (rowVEquiv (.inr C')))) x
            else 0) = B₀ (.inl (.inr C)) x := by
          rw [Finset.sum_eq_single C]
          · have hc : comp (rowVEquiv (.inr C)) = C := hroot_comp C
            have hs : rowVEquiv.symm (rowVEquiv (.inr C)) = .inr C := hsymm_root C
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, hs]
          · intro C' _ hC'
            have hc : comp (rowVEquiv (.inr C')) ≠ C := by
              change comp (root C') ≠ C; rwa [hroot_comp C']
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hc
          · intro h; exact (h (Finset.mem_univ C)).elim
        rw [hrhs, Finset.sum_eq_single C]
        · change L_V (.inr C) (.inr C) * B₀ (.inl (.inr C)) x = _; simp [L_V]
        · intro C' _ hC'
          change L_V (.inr C) (.inr C') * B₀ (.inl (.inr C')) x = _; simp [L_V, hC'.symm]
        · intro h; exact (h (Finset.mem_univ C)).elim
    have hL_row_I (t : I)
        (x : P.basicIndepArcs ⊕ (P.basicInterdepArcs ⊕ P.basicSlacks)) :
        B₁ (.inr t) x = B₀ (.inr t) x := by
      change (L * B₀) (.inr t) x = _
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have h1 : ∑ w : Vnonroot ⊕ Gind.ConnectedComponent,
          L (.inr t) (.inl w) * B₀ (.inl w) x = 0 :=
        Finset.sum_eq_zero fun w _ ↦ by simp [L]
      rw [h1, zero_add, Finset.sum_eq_single t]
      · simp [L]
      · intro t' _ ht'; simp [L, ht'.symm]
      · intro h; exact (h (Finset.mem_univ t)).elim
    have hcomp_iff (v : V) (C : Gind.ConnectedComponent) : comp v = C ↔ v ∈ V(C.1) := by
      constructor <;> intro h
      · rw [← h]; exact Graph.mem_vertexSet_connectedComponentOf_self (Set.mem_univ v)
      · exact (Graph.ConnectedComponent.eq_connectedComponentOf h).symm
    ext (v | (C | t)) (e | (e' | s))
    · change B₁ (.inl (.inl v)) (.inl (eArc e)) = T_tilde v e
      rw [hL_row_Vnonroot]
      simp [B₀, rowVEquiv, colEquiv, basisMatrix_apply, T_tilde]
    · change B₁ (.inl (.inl v)) (.inr (.inl e')) = B_tilde v (.inl e')
      rw [hL_row_Vnonroot]
      simp [B₀, rowVEquiv, colEquiv, basisMatrix_apply, B_tilde]
    · change B₁ (.inl (.inl v)) (.inr (.inr s)) = B_tilde v (.inr s)
      rw [hL_row_Vnonroot]
      simp [B₀, rowVEquiv, colEquiv, basisMatrix_apply, B_tilde]
    · change B₁ (.inl (.inr C)) (.inl (eArc e)) = 0
      rw [hL_row_C]
      have hsum :
          (∑ v : V, if comp v = C then B₀ (.inl (rowVEquiv.symm v)) (.inl (eArc e)) else 0) =
            N.treeDelta P.basicIndepArcs C (eArc e).1 := by
        rw [← N.sum_incMatrix_component_eq_treeDelta P.basicIndepArcs C (eArc e).1]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases h : comp v = C
        · have hb : B₀ (.inl (rowVEquiv.symm v)) (.inl (eArc e)) = N.incMatrix v (eArc e).1 := by
            have hr : rowVEquiv (rowVEquiv.symm v) = v := rowVEquiv.right_inv v
            simp only [B₀, Matrix.submatrix_apply, Equiv.sumCongr_apply, Equiv.coe_refl,
              Sum.map_inl, hr, basisMatrix_apply, constraintMatrix_def,
              Matrix.fromBlocks_apply₁₁, colEquiv, Equiv.coe_fn_mk, Sum.elim_inl]
          rw [hb, ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
            Set.indicator_of_mem ((hcomp_iff v C).mp h)]
        · have hn : v ∉ V(C.1) := fun hm ↦ h ((hcomp_iff v C).mpr hm)
          rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, Set.indicator_of_notMem hn]
      rw [hsum, N.treeDelta_eq_zero_of_mem C (eArc e).2]
    · change B₁ (.inl (.inr C)) (.inr (.inl e')) = N.treeDelta P.basicIndepArcs C e'.1
      rw [hL_row_C, ← N.sum_incMatrix_component_eq_treeDelta P.basicIndepArcs C e'.1]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases h : comp v = C
      · have hb : B₀ (.inl (rowVEquiv.symm v)) (.inr (.inl e')) = N.incMatrix v e'.1 := by
          have hr : rowVEquiv (rowVEquiv.symm v) = v := rowVEquiv.right_inv v
          simp only [B₀, Matrix.submatrix_apply, Equiv.sumCongr_apply, Equiv.coe_refl,
            Sum.map_inl, hr, basisMatrix_apply, constraintMatrix_def,
            Matrix.fromBlocks_apply₁₁, colEquiv, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl]
        rw [hb, ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
          Set.indicator_of_mem ((hcomp_iff v C).mp h)]
      · have hn : v ∉ V(C.1) := fun hm ↦ h ((hcomp_iff v C).mpr hm)
        rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, Set.indicator_of_notMem hn]
    · change B₁ (.inl (.inr C)) (.inr (.inr s)) = 0
      rw [hL_row_C]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases h : comp v = C <;> simp [h, B₀, colEquiv, basisMatrix_apply]
    · change B₁ (.inr t) (.inl (eArc e)) = 0
      rw [hL_row_I]
      have heInd : N.IsIndepArc (eArc e).1 := (P.mem_basicIndepArcs (eArc e).1).mp (eArc e).2 |>.2
      simp [B₀, colEquiv, basisMatrix_apply, N.linkingMatrix_apply_of_isIndepArc heInd]
    · change B₁ (.inr t) (.inr (.inl e')) = N.linkingMatrix t e'.1
      rw [hL_row_I]
      simp [B₀, colEquiv, basisMatrix_apply]
    · change B₁ (.inr t) (.inr (.inr s)) = if t = s.1 then 1 else 0
      rw [hL_row_I]
      by_cases hts : t = s.1
      · subst hts; simp [B₀, colEquiv, basisMatrix_apply]
      · simp [B₀, colEquiv, basisMatrix_apply, hts]
  have hschur₁ : B₃.rank = Fintype.card Vnonroot + M_full.rank := by
    rw [hB₃_blocks]
    simpa using Matrix.rank_fromBlocks_eq_card_add_of_isUnit₁₁ B_tilde
      (0 : Matrix (Gind.ConnectedComponent ⊕ I) Vnonroot ℝ) M_full hT_unit
  let A_M : Matrix Gind.ConnectedComponent Gind.ConnectedComponent ℝ :=
    Matrix.of fun C C' ↦ if C = C₀ then (1 : ℝ) else if C = C' then 1 else 0
  let L_M : Matrix (Gind.ConnectedComponent ⊕ I) (Gind.ConnectedComponent ⊕ I) ℝ :=
    Matrix.fromBlocks A_M 0 0 1
  have hLM_unit : IsUnit L_M := by
    refine (Matrix.isUnit_fromBlocks_zero₂₁ (A := A_M) (B := 0) (D := (1 : Matrix I I ℝ))).mpr
      ⟨?_, isUnit_one⟩
    rw [← Matrix.vecMul_injective_iff_isUnit, ← Matrix.coe_vecMulLinear,
      LinearMap.ker_eq_bot.symm, LinearMap.ker_eq_bot']
    intro y hy
    have h0 := congrFun hy C₀
    change (y ᵥ* A_M) C₀ = 0 at h0
    simp only [A_M, Matrix.vecMul, dotProduct, Matrix.of_apply] at h0
    have hyC₀ : y C₀ = 0 := by
      have hsum : (∑ C : Gind.ConnectedComponent,
          y C * (if C = C₀ then (1 : ℝ) else if C = C₀ then 1 else 0)) = y C₀ := by
        rw [Finset.sum_eq_single C₀]
        · simp
        · intro C _ hC; simp [hC]
        · intro h; exact (h (Finset.mem_univ C₀)).elim
      linarith
    ext C
    by_cases hC : C = C₀
    · exact hC ▸ hyC₀
    · have hC' := congrFun hy C
      change (y ᵥ* A_M) C = 0 at hC'
      simp only [A_M, Matrix.vecMul, dotProduct, Matrix.of_apply] at hC'
      have hsum : (∑ C₁ : Gind.ConnectedComponent,
          y C₁ * (if C₁ = C₀ then (1 : ℝ) else if C₁ = C then 1 else 0)) = y C₀ + y C := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ C₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hC, Finset.mem_univ C⟩)]
        have hC_if : (if C = C₀ then (1 : ℝ) else if C = C then 1 else 0) = 1 := by simp [hC]
        have hC₀_if : (if C₀ = C₀ then (1 : ℝ) else if C₀ = C then 1 else 0) = 1 := by simp
        rw [hC₀_if, hC_if, mul_one, mul_one]
        have hrest : (∑ C₁ ∈ (Finset.univ.erase C₀).erase C,
            y C₁ * (if C₁ = C₀ then (1 : ℝ) else if C₁ = C then 1 else 0)) = 0 := by
          refine Finset.sum_eq_zero fun C₁ hC₁ ↦ ?_
          rcases Finset.mem_erase.mp hC₁ with ⟨h1C, h1'⟩
          rcases Finset.mem_erase.mp h1' with ⟨h1C₀, _⟩
          simp [h1C, h1C₀]
        rw [hrest, add_zero]
      change y C = 0
      linarith
  have hM_rank : M_full.rank = (L_M * M_full).rank :=
    (Matrix.rank_mul_eq_right_of_isUnit_det L_M M_full
      ((Matrix.isUnit_iff_isUnit_det L_M).mp hLM_unit)).symm
  have hLM_row_C₀ : ∀ j, (L_M * M_full) (.inl C₀) j = 0 := by
    rintro (e | s)
    · rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have h2 : ∑ t : I, L_M (.inl C₀) (.inr t) * M_full (.inr t) (.inl e) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by simp [L_M]
      rw [h2, add_zero]
      have hsum : (∑ C : Gind.ConnectedComponent,
          L_M (.inl C₀) (.inl C) * M_full (.inl C) (.inl e)) =
          ∑ C : Gind.ConnectedComponent, N.treeDelta P.basicIndepArcs C e.1 :=
        Finset.sum_congr rfl fun C _ ↦ by
          change A_M C₀ C *
            (Matrix.of fun C' (e' : P.basicInterdepArcs) ↦
              N.treeDelta P.basicIndepArcs C' e'.1) C e = _
          simp [A_M]
      rw [hsum, N.sum_treeDelta_eq_zero]
    · rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have h1 : ∑ C : Gind.ConnectedComponent,
          L_M (.inl C₀) (.inl C) * M_full (.inl C) (.inr s) = 0 :=
        Finset.sum_eq_zero fun C _ ↦ by simp [L_M, M_full]
      have h2 : ∑ t : I, L_M (.inl C₀) (.inr t) * M_full (.inr t) (.inr s) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by simp [L_M]
      rw [h1, h2, add_zero]
  have hdrop : (L_M * M_full).rank =
      ((L_M * M_full).submatrix
        (Subtype.val : {r : Gind.ConnectedComponent ⊕ I // r ≠ .inl C₀} → _) id).rank :=
    (rank_submatrix_drop_zero_row (L_M * M_full) (.inl C₀) hLM_row_C₀).symm
  let dropEquiv : P.otherComponents C₀ ⊕ I ≃
      {r : Gind.ConnectedComponent ⊕ I // r ≠ .inl C₀} :=
    { toFun := Sum.elim
        (fun C ↦ ⟨.inl C.1, fun h ↦ ((P.mem_otherComponents C₀ C.1).mp C.2) (Sum.inl.inj h)⟩)
        (fun t ↦ ⟨.inr t, by simp⟩)
      invFun := fun
        | ⟨.inl C, h⟩ =>
            .inl ⟨C, (P.mem_otherComponents C₀ C).mpr fun hc ↦ h (congrArg Sum.inl hc)⟩
        | ⟨.inr t, _⟩ => .inr t
      left_inv := by rintro (⟨C, hC⟩ | t) <;> rfl
      right_inv := by rintro ⟨C | t, h⟩ <;> rfl }
  have hD_eq : ((L_M * M_full).submatrix
      (Subtype.val : {r : Gind.ConnectedComponent ⊕ I // r ≠ .inl C₀} → _) id).submatrix
        dropEquiv id = P.basisDMatrix C₀ := by
    ext (⟨C, hC⟩ | t) (e | s)
    · have hC' : C ≠ C₀ := (P.mem_otherComponents C₀ C).mp hC
      simp only [Matrix.submatrix_apply, dropEquiv, Equiv.coe_fn_mk, Sum.elim_inl, id_eq,
        Matrix.mul_apply, Fintype.sum_sum_type, basisDMatrix_apply₁₁]
      have h2 : ∑ t' : I, L_M (.inl C) (.inr t') * M_full (.inr t') (.inl e) = 0 :=
        Finset.sum_eq_zero fun t' _ ↦ by simp [L_M]
      rw [h2, add_zero, Finset.sum_eq_single C]
      · simp [L_M, A_M, M_full, hC']
      · intro C' _ hCC'; simp [L_M, A_M, hC', hCC'.symm]
      · intro h; exact (h (Finset.mem_univ C)).elim
    · simp only [Matrix.submatrix_apply, dropEquiv, Equiv.coe_fn_mk, Sum.elim_inl, id_eq,
        Matrix.mul_apply, Fintype.sum_sum_type, basisDMatrix_apply₁₂]
      have h1 : ∑ C' : Gind.ConnectedComponent,
          L_M (.inl C) (.inl C') * M_full (.inl C') (.inr s) = 0 :=
        Finset.sum_eq_zero fun C' _ ↦ by simp [M_full]
      have h2 : ∑ t' : I, L_M (.inl C) (.inr t') * M_full (.inr t') (.inr s) = 0 :=
        Finset.sum_eq_zero fun t' _ ↦ by simp [L_M]
      rw [h1, h2, add_zero]
    · simp only [Matrix.submatrix_apply, dropEquiv, Equiv.coe_fn_mk, Sum.elim_inr, id_eq,
        Matrix.mul_apply, Fintype.sum_sum_type, basisDMatrix_apply₂₁]
      have h1 : ∑ C' : Gind.ConnectedComponent,
          L_M (.inr t) (.inl C') * M_full (.inl C') (.inl e) = 0 :=
        Finset.sum_eq_zero fun C' _ ↦ by simp [L_M]
      rw [h1, zero_add, Finset.sum_eq_single t]
      · simp [L_M, M_full]
      · intro t' _ ht'; simp [L_M, ht'.symm]
      · intro h; exact (h (Finset.mem_univ t)).elim
    · simp only [Matrix.submatrix_apply, dropEquiv, Equiv.coe_fn_mk, Sum.elim_inr, id_eq,
        Matrix.mul_apply, Fintype.sum_sum_type, basisDMatrix_apply₂₂]
      have h1 : ∑ C' : Gind.ConnectedComponent,
          L_M (.inr t) (.inl C') * M_full (.inl C') (.inr s) = 0 :=
        Finset.sum_eq_zero fun C' _ ↦ by simp [L_M]
      rw [h1, zero_add, Finset.sum_eq_single t]
      · simp [L_M, M_full]
      · intro t' _ ht'; simp [L_M, ht'.symm]
      · intro h; exact (h (Finset.mem_univ t)).elim
  have hM_eq_D : M_full.rank = (P.basisDMatrix C₀).rank := by
    rw [hM_rank, hdrop, ← hD_eq]
    exact (Matrix.rank_submatrix _ dropEquiv (Equiv.refl _)).symm
  have hV_nonroot : Fintype.card Vnonroot =
      Fintype.card V - (N.arcSubgraph P.basicIndepArcs).componentCount := by
    have hVsum : Fintype.card V = Fintype.card Vnonroot + Fintype.card Gind.ConnectedComponent := by
      simpa [Fintype.card_sum] using Fintype.card_congr rowVEquiv.symm
    have hcomp_card : (N.arcSubgraph P.basicIndepArcs).componentCount =
        Fintype.card Gind.ConnectedComponent := by
      change Gind.componentCount = _
      rw [Graph.componentCount_def, Nat.card_eq_fintype_card]
    omega
  rw [hrank_B, hrank_B₂, hrank_B₃, hschur₁, hM_eq_D, hV_nonroot]

/-- Invariance of `(P.basisDMatrix C₀).rank` under the choice of omitted forest component `C₀`. -/
theorem rank_basisDMatrix_eq_of_isForest (P : N.BasisPartition)
    (hforest : (N.arcSubgraph P.basicIndepArcs).IsForest)
    (C₀ C₁ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    (P.basisDMatrix C₀).rank = (P.basisDMatrix C₁).rank := by
  have h0 := P.rank_basisMatrix_eq_add_rank_basisDMatrix hforest C₀
  have h1 := P.rank_basisMatrix_eq_add_rank_basisDMatrix hforest C₁
  omega

/-- Under `|B| = |V| + |I| - 1`, `Nonempty V`, and basic independent forest `Gind`,
`rank(B) = |V| + |I| - 1` if and only if `D` has full rank `r = |basicInterdepVars|`. -/
theorem rank_basisMatrix_eq_iff_rank_basisDMatrix (P : N.BasisPartition) [Nonempty V]
    (hcard : P.B.card = Fintype.card V + Fintype.card I - 1)
    (hforest : (N.arcSubgraph P.basicIndepArcs).IsForest)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    P.basisMatrix.rank = Fintype.card V + Fintype.card I - 1 ↔
      (P.basisDMatrix C₀).rank = P.basicInterdepVars.card := by
  obtain ⟨hpr, hcomp⟩ := P.card_interdep_ge_and_componentCount_eq hcard hforest
  have hfinV : Finite V(N.arcSubgraph P.basicIndepArcs) := by
    rw [vertexSet_arcSubgraph]; infer_instance
  have hid := hforest.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
  have hE : E(N.arcSubgraph P.basicIndepArcs).ncard = P.basicIndepArcs.card := by
    rw [edgeSet_arcSubgraph, Set.ncard_coe_finset]
  have hV : V(N.arcSubgraph P.basicIndepArcs).ncard = Fintype.card V := by
    rw [vertexSet_arcSubgraph, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hB := P.card_B_eq_indep_add_interdep
  have hm : 1 ≤ Fintype.card V := Fintype.card_pos
  have hr_eq := P.rank_basisMatrix_eq_add_rank_basisDMatrix hforest C₀
  have hcomp_le : (N.arcSubgraph P.basicIndepArcs).componentCount ≤ Fintype.card V := by
    rw [← hV, hid]; exact Nat.le_add_left _ _
  omega

/-- Basis characterization theorem: a partition `(B, L, U)` is a valid basis of `LIDM-B`
(`P.IsValidBasis`) if and only if `|B| = |V| + |I| - 1` and the basic independent arcs form a
good `(r - p + 1)`-spanning forest verified by `P.basicInterdepVars` (`P.IsGoodForest`). -/
theorem isValidBasis_iff_isGoodForest (P : N.BasisPartition) [Nonempty V] :
    P.IsValidBasis ↔ (P.B.card = Fintype.card V + Fintype.card I - 1 ∧ P.IsGoodForest) := by
  rw [isValidBasis_iff, isGoodForest_iff]
  constructor
  · rintro ⟨hcard, hrank⟩
    have hforest := P.isForest_basicIndepArcs_of_rank_eq hcard hrank
    obtain ⟨v₀⟩ := ‹Nonempty V›
    let C₀ := (N.arcSubgraph P.basicIndepArcs).connectedComponentOf v₀ (Set.mem_univ v₀)
    have hD := (P.rank_basisMatrix_eq_iff_rank_basisDMatrix hcard hforest C₀).mp hrank
    exact ⟨hcard, hforest, C₀, hD⟩
  · rintro ⟨hcard, hforest, C₀, hD⟩
    exact ⟨hcard, (P.rank_basisMatrix_eq_iff_rank_basisDMatrix hcard hforest C₀).mpr hD⟩

/-- On any valid basis `P.IsValidBasis`, `D *ᵥ ·` is bijective for every omitted component `C₀`. -/
theorem bijective_mulVec_basisDMatrix (P : N.BasisPartition) [Nonempty V]
    (hvalid : P.IsValidBasis)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    Function.Bijective (P.basisDMatrix C₀).mulVec := by
  rcases (P.isValidBasis_iff.mp hvalid) with ⟨hcard, hrank⟩
  have hforest := P.isForest_basicIndepArcs_of_rank_eq hcard hrank
  obtain ⟨hrows, hcols⟩ := P.card_rows_basisDMatrix_eq_card_cols hcard hforest C₀
  have hD := (P.rank_basisMatrix_eq_iff_rank_basisDMatrix hcard hforest C₀).mp hrank
  exact bijective_mulVec_of_rank_eq_card (P.basisDMatrix C₀)
    (hrows.trans hcols.symm) (hD.trans hcols.symm)

/-- On any valid basis `P.IsValidBasis`, `Dᵀ *ᵥ ·` is bijective for every omitted component `C₀`. -/
theorem bijective_mulVec_transpose_basisDMatrix (P : N.BasisPartition) [Nonempty V]
    (hvalid : P.IsValidBasis)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    Function.Bijective (P.basisDMatrix C₀)ᵀ.mulVec := by
  rcases (P.isValidBasis_iff.mp hvalid) with ⟨hcard, hrank⟩
  have hforest := P.isForest_basicIndepArcs_of_rank_eq hcard hrank
  obtain ⟨hrows, hcols⟩ := P.card_rows_basisDMatrix_eq_card_cols hcard hforest C₀
  have hD := (P.rank_basisMatrix_eq_iff_rank_basisDMatrix hcard hforest C₀).mp hrank
  apply bijective_mulVec_of_rank_eq_card (P.basisDMatrix C₀)ᵀ (hcols.trans hrows.symm)
  rw [Matrix.rank_transpose, hD, hrows]

/-! ### 2. Simplified `r_a × r_a` Characterization via `\hat{D}` -/

/-- Exact rank relation `rank(D) = rank(\hat{D}) + |basicSlacks|`. -/
theorem rank_basisDMatrix_eq_rank_reducedDMatrix_add (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    (P.basisDMatrix C₀).rank = (P.reducedDMatrix C₀).rank + P.basicSlacks.card := by
  classical
  let rowEquiv : (P.otherComponents C₀ ⊕ P.tightInterdeps) ⊕ P.basicSlacks ≃
      P.otherComponents C₀ ⊕ I :=
    { toFun := Sum.elim (Sum.elim Sum.inl (fun t ↦ .inr t.1)) (fun t ↦ .inr t.1)
      invFun := fun
        | .inl C => .inl (.inl C)
        | .inr t =>
            if ht : t ∈ P.basicSlacks then .inr ⟨t, ht⟩
            else .inl (.inr ⟨t, (P.mem_tightInterdeps t).mpr ht⟩)
      left_inv := by
        rintro ((C | ⟨t, ht⟩) | ⟨t, ht⟩)
        · rfl
        · have ht' : t ∉ P.basicSlacks := (P.mem_tightInterdeps t).mp ht
          simp [ht']
        · simp [ht]
      right_inv := by
        rintro (C | t)
        · rfl
        · by_cases ht : t ∈ P.basicSlacks <;> simp [ht] }
  have hsub_rank : (P.basisDMatrix C₀).rank =
      ((P.basisDMatrix C₀).submatrix rowEquiv id).rank :=
    (Matrix.rank_submatrix (P.basisDMatrix C₀) rowEquiv (Equiv.refl _)).symm
  rw [hsub_rank]
  have hblocks : (P.basisDMatrix C₀).submatrix rowEquiv id =
      Matrix.fromBlocks (P.reducedDMatrix C₀) 0
        (Matrix.of fun (t : P.basicSlacks) (e : P.basicInterdepArcs) ↦ N.linkingMatrix t.1 e.1)
        (1 : Matrix P.basicSlacks P.basicSlacks ℝ) := by
    ext ((C | ⟨t, ht⟩) | ⟨t, ht⟩) (e | ⟨s, hs⟩)
    · simp [rowEquiv]
    · simp [rowEquiv]
    · simp [rowEquiv]
    · have ht' : t ∉ P.basicSlacks := (P.mem_tightInterdeps t).mp ht
      have hne : t ≠ s := fun h ↦ ht' (h ▸ hs)
      simp [rowEquiv, hne]
    · simp [rowEquiv]
    · by_cases hts : t = s
      · subst hts; simp [rowEquiv]
      · have hs' : (⟨t, ht⟩ : P.basicSlacks) ≠ ⟨s, hs⟩ :=
          fun h ↦ hts (congrArg Subtype.val h)
        simp [rowEquiv, hts, hs']
  rw [hblocks]
  have hschur := Matrix.rank_fromBlocks_eq_add_card_of_isUnit₂₂
    (P.reducedDMatrix C₀)
    (0 : Matrix _ P.basicSlacks ℝ)
    (Matrix.of fun (t : P.basicSlacks) (e : P.basicInterdepArcs) ↦ N.linkingMatrix t.1 e.1)
    (D := (1 : Matrix P.basicSlacks P.basicSlacks ℝ)) isUnit_one
  rw [Fintype.card_coe] at hschur
  simpa using hschur

/-- `D` has full rank `r = |basicInterdepVars|` if and only if `\hat{D}` has full rank
`r_a = |basicInterdepArcs|`. -/
theorem rank_basisDMatrix_iff_rank_reducedDMatrix (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    (P.basisDMatrix C₀).rank = P.basicInterdepVars.card ↔
      (P.reducedDMatrix C₀).rank = P.basicInterdepArcs.card := by
  rw [P.rank_basisDMatrix_eq_rank_reducedDMatrix_add C₀,
    P.card_basicInterdepVars_eq_arcs_add_slacks]
  omega

/-- Under `|B| = |V| + |I| - 1`, `Nonempty V`, and basic independent forest `Gind`,
`rank(B) = |V| + |I| - 1` if and only if `\hat{D}` has full rank `r_a = |basicInterdepArcs|`. -/
theorem rank_basisMatrix_eq_iff_rank_reducedDMatrix (P : N.BasisPartition) [Nonempty V]
    (hcard : P.B.card = Fintype.card V + Fintype.card I - 1)
    (hforest : (N.arcSubgraph P.basicIndepArcs).IsForest)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    P.basisMatrix.rank = Fintype.card V + Fintype.card I - 1 ↔
      (P.reducedDMatrix C₀).rank = P.basicInterdepArcs.card :=
  (P.rank_basisMatrix_eq_iff_rank_basisDMatrix hcard hforest C₀).trans
    (P.rank_basisDMatrix_iff_rank_reducedDMatrix C₀)

private lemma card_rows_reducedDMatrix_eq_card_cols (P : N.BasisPartition) [Nonempty V]
    (hcard : P.B.card = Fintype.card V + Fintype.card I - 1)
    (hforest : (N.arcSubgraph P.basicIndepArcs).IsForest)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    Fintype.card (P.otherComponents C₀ ⊕ P.tightInterdeps) = P.basicInterdepArcs.card := by
  classical
  obtain ⟨hrows, _⟩ := P.card_rows_basisDMatrix_eq_card_cols hcard hforest C₀
  rw [Fintype.card_sum] at hrows ⊢
  have hcompl : Fintype.card P.tightInterdeps + P.basicSlacks.card = Fintype.card I := by
    rw [Fintype.card_coe]
    have heq : P.tightInterdeps = Finset.univ \ P.basicSlacks := by ext t; simp
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have hs_le : P.basicSlacks.card ≤ Fintype.card I := by
      simpa using Finset.card_le_univ P.basicSlacks
    omega
  have hr := P.card_basicInterdepVars_eq_arcs_add_slacks
  omega

/-- On any valid basis `P.IsValidBasis`, `\hat{D} *ᵥ ·` is bijective (including when `r_a = 0`). -/
theorem bijective_mulVec_reducedDMatrix (P : N.BasisPartition) [Nonempty V]
    (hvalid : P.IsValidBasis)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    Function.Bijective (P.reducedDMatrix C₀).mulVec := by
  rcases (P.isValidBasis_iff.mp hvalid) with ⟨hcard, hrank⟩
  have hforest := P.isForest_basicIndepArcs_of_rank_eq hcard hrank
  have hrows := P.card_rows_reducedDMatrix_eq_card_cols hcard hforest C₀
  have hDhat := (P.rank_basisMatrix_eq_iff_rank_reducedDMatrix hcard hforest C₀).mp hrank
  have hcolF : Fintype.card P.basicInterdepArcs = P.basicInterdepArcs.card := Fintype.card_coe _
  exact bijective_mulVec_of_rank_eq_card (P.reducedDMatrix C₀)
    (hrows.trans hcolF.symm) (hDhat.trans hcolF.symm)

/-- On any valid basis `P.IsValidBasis`, `\hat{D}ᵀ *ᵥ ·` is bijective (including when `r_a = 0`). -/
theorem bijective_mulVec_transpose_reducedDMatrix (P : N.BasisPartition)
    [Nonempty V] (hvalid : P.IsValidBasis)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    Function.Bijective (P.reducedDMatrix C₀)ᵀ.mulVec := by
  rcases (P.isValidBasis_iff.mp hvalid) with ⟨hcard, hrank⟩
  have hforest := P.isForest_basicIndepArcs_of_rank_eq hcard hrank
  have hrows := P.card_rows_reducedDMatrix_eq_card_cols hcard hforest C₀
  have hDhat := (P.rank_basisMatrix_eq_iff_rank_reducedDMatrix hcard hforest C₀).mp hrank
  have hcolF : Fintype.card P.basicInterdepArcs = P.basicInterdepArcs.card := Fintype.card_coe _
  apply bijective_mulVec_of_rank_eq_card (P.reducedDMatrix C₀)ᵀ (hcolF.trans hrows.symm)
  rw [Matrix.rank_transpose, hDhat, hrows]

end BasisPartition

end LidNetwork

end Papers.arxiv_2102_05248
