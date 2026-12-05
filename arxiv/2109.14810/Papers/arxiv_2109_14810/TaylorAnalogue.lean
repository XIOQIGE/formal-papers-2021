module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Ikuta, Akihiro Munemasa, "Extended
   double covers of non-symmetric association schemes of class $2$", arXiv:2109.14810v2,
   https://arxiv.org/abs/2109.14810v2. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Antipodal
public import Papers.arxiv_2109_14810.ExtendedDoubleCover

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Analogue for Taylor Graphs: Association Scheme and Distance-Regularity

Section 4 (the Taylor-graph remark at lines 427--451, 460--463) of Ikuta and Munemasa, *Extended
double covers of non-symmetric association schemes of class $2$*, `arXiv:2109.14810v2` (manuscript
dated February 18, 2022). Eigenmatrix analysis and concrete witnesses appear in
`Papers.«arxiv-2109.14810».TaylorSpectrum`.

## Main declarations

* `Papers.«arxiv-2109.14810».taylorAdj`: the matrices $\{D_0, D_1, D_2, D_3\}$ constructed from a
  symmetric class-2 association scheme $\{A_0, A_1, A_2\}$ on $m$ points.
* `Papers.«arxiv-2109.14810».isSymmAssociationScheme_taylorAdj`: under `IsSymmAssociationScheme 0 A`
  and `valency A 1 = 2 * intersectionNumber A 1 1 2`, `{D₀, D₁, D₂, D₃}` forms a symmetric class-3
  association scheme on $2(m + 1)$ vertices.
* `Papers.«arxiv-2109.14810».taylorArray`, `Papers.«arxiv-2109.14810».taylorGraph`,
  `Papers.«arxiv-2109.14810».isTaylorGraph_taylorGraph`,
  `Papers.«arxiv-2109.14810».isAntipodal_taylorGraph`: $D_1$ is the adjacency matrix of a Taylor
  graph with parameters `(m, k₂)` (hence antipodal distance-regular of diameter $3$).

## Source correspondence

* Section 4 Taylor-graph remark (`main.tex:427-449`):
  * Matrices `{D₀, D₁, D₂, D₃}`: `taylorAdj`, `isSymmAssociationScheme_taylorAdj`.
  * Taylor graph property of `D₁`: `taylorArray`, `taylorGraph`, `isTaylorGraph_taylorGraph`,
    `isAntipodal_taylorGraph`.
-/

public section

namespace Papers.arxiv_2109_14810

open scoped Matrix
open AssociationScheme

/-! ### Structure Constants of Symmetric Class-2 Schemes with `k₁ = 2μ` -/

section SymmetricClassTwoK2Mu

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Fin 3 → Matrix X X ℂ}

private lemma fin_four_cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

/-- For any class-2 association scheme, $1 + k_1 + k_2 = |X|$. -/
lemma valency_one_add_two_of_isSymm (hA : IsAssociationScheme (0 : Fin 3) A) :
    1 + valency A 1 + valency A 2 = Fintype.card X := by
  have hsum := hA.sum_valency
  rw [Fin.sum_univ_three, hA.valency_i₀] at hsum
  exact hsum

/-- Any symmetric class-2 association scheme with $k_1 = 2 p_{1,1}^2$ has $|X| \ge 4$. -/
lemma card_ge_four_of_k2mu (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) :
    4 ≤ Fintype.card X := by
  have hsum := valency_one_add_two_of_isSymm hsym.1
  have hk1 : 0 < valency A 1 := hsym.1.valency_pos 1
  have hk2 : 0 < valency A 2 := hsym.1.valency_pos 2
  omega

private lemma intersectionNumber_112_pos (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) :
    0 < intersectionNumber A 1 1 2 := by
  have hk1 : 0 < valency A 1 := hsym.1.valency_pos 1
  omega

private lemma intersectionNumber_122_eq (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) :
    intersectionNumber A 1 2 2 = intersectionNumber A 1 1 2 := by
  have hsum := hsym.1.sum_intersectionNumber_right 1 2
  rw [Fin.sum_univ_three, hsym.1.intersectionNumber_i₀_right] at hsum
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_add] at hsum
  omega

private lemma valency_two_eq_two_mul_121 (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) :
    valency A 2 = 2 * intersectionNumber A 1 2 1 := by
  have hrec := hsym.1.valency_mul_intersectionNumber_left 1 1 2
  rw [hsym.1.transposeIndex_eq_self_of_isSymm (hsym.isSymm 1),
    hsym.isCommAssociationScheme.intersectionNumber_comm 2 1 1, hk2μ] at hrec
  have hμ : 0 < intersectionNumber A 1 1 2 := intersectionNumber_112_pos hsym hk2μ
  have hmul : valency A 2 * intersectionNumber A 1 1 2 =
      (2 * intersectionNumber A 1 2 1) * intersectionNumber A 1 1 2 := by
    nlinarith
  exact Nat.eq_of_mul_eq_mul_right hμ hmul

private lemma intersectionNumber_121_eq (hsym : IsSymmAssociationScheme (0 : Fin 3) A) :
    intersectionNumber A 1 2 1 = valency A 1 - 1 - intersectionNumber A 1 1 1 := by
  have hsum := hsym.1.sum_intersectionNumber_right 1 1
  rw [Fin.sum_univ_three, hsym.1.intersectionNumber_i₀_right] at hsum
  simp only [Fin.isValue, ↓reduceIte] at hsum
  omega

private lemma intersectionNumber_221_eq (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) :
    intersectionNumber A 2 2 1 = intersectionNumber A 1 2 1 := by
  have hsum := hsym.1.sum_intersectionNumber_right 2 1
  rw [Fin.sum_univ_three, hsym.1.intersectionNumber_i₀_right,
    hsym.isCommAssociationScheme.intersectionNumber_comm 2 1 1,
    valency_two_eq_two_mul_121 hsym hk2μ] at hsum
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_add] at hsum
  omega

private lemma intersectionNumber_222_eq (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) :
    intersectionNumber A 2 2 2 = valency A 2 - 1 - intersectionNumber A 1 1 2 := by
  have hsum := hsym.1.sum_intersectionNumber_right 2 2
  rw [Fin.sum_univ_three, hsym.1.intersectionNumber_i₀_right,
    hsym.isCommAssociationScheme.intersectionNumber_comm 2 1 2,
    intersectionNumber_122_eq hsym hk2μ] at hsum
  simp only [Fin.isValue, ↓reduceIte] at hsum
  omega

private lemma allOnes_add_adj_sq_of_k2mu (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) :
    allOnes X ℂ + (A 1 * A 1 + A 2 * A 2) =
      (Fintype.card X : ℂ) • (1 : Matrix X X ℂ) +
        ((valency A 1 : ℂ) • A 1 + (valency A 2 : ℂ) • A 2) := by
  have hJ : allOnes X ℂ = A 0 + A 1 + A 2 := by
    rw [← hsym.1.sum_eq_allOnes, Fin.sum_univ_three, add_assoc]
  have hA1sq := hsym.1.mul_eq_sum_intersectionNumber 1 1
  have hA2sq := hsym.1.mul_eq_sum_intersectionNumber 2 2
  rw [Fin.sum_univ_three, hsym.1.intersectionNumber_i₀_upper,
    hsym.1.transposeIndex_eq_self_of_isSymm (hsym.isSymm 1)] at hA1sq
  rw [Fin.sum_univ_three, hsym.1.intersectionNumber_i₀_upper,
    hsym.1.transposeIndex_eq_self_of_isSymm (hsym.isSymm 2)] at hA2sq
  simp only [Fin.isValue, ↓reduceIte, hsym.1.apply_i₀] at hA1sq hA2sq
  have hm := valency_one_add_two_of_isSymm hsym.1
  have hk1_le : 1 + intersectionNumber A 1 1 1 ≤ valency A 1 := by
    have hsum := hsym.1.sum_intersectionNumber_right 1 1
    rw [Fin.sum_univ_three, hsym.1.intersectionNumber_i₀_right] at hsum
    simp only [Fin.isValue, ↓reduceIte] at hsum
    omega
  have hk2_le : 1 + intersectionNumber A 1 1 2 ≤ valency A 2 := by
    have hsum := hsym.1.sum_intersectionNumber_right 2 2
    rw [Fin.sum_univ_three, hsym.1.intersectionNumber_i₀_right,
      hsym.isCommAssociationScheme.intersectionNumber_comm 2 1 2,
      intersectionNumber_122_eq hsym hk2μ] at hsum
    simp only [Fin.isValue, ↓reduceIte] at hsum
    omega
  rw [hJ, hsym.1.apply_i₀, hA1sq, hA2sq, intersectionNumber_221_eq hsym hk2μ,
    intersectionNumber_121_eq hsym, intersectionNumber_222_eq hsym hk2μ]
  have hmC : (Fintype.card X : ℂ) = 1 + (valency A 1 : ℂ) + (valency A 2 : ℂ) := by
    exact_mod_cast hm.symm
  have hk1C : ((valency A 1 - 1 - intersectionNumber A 1 1 1 : ℕ) : ℂ) =
      (valency A 1 : ℂ) - 1 - (intersectionNumber A 1 1 1 : ℂ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hk2C : ((valency A 2 - 1 - intersectionNumber A 1 1 2 : ℕ) : ℂ) =
      (valency A 2 : ℂ) - 1 - (intersectionNumber A 1 1 2 : ℂ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hk1C, hk2C, hmC]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma two_mul_adj_one_mul_two_of_k2mu (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) :
    (2 : ℂ) • (A 1 * A 2) =
      (valency A 2 : ℂ) • A 1 + (valency A 1 : ℂ) • A 2 := by
  have h12 := hsym.1.mul_eq_sum_intersectionNumber 1 2
  rw [Fin.sum_univ_three, hsym.1.intersectionNumber_i₀_upper,
    hsym.1.transposeIndex_eq_self_of_isSymm (hsym.isSymm 1),
    intersectionNumber_122_eq hsym hk2μ] at h12
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Nat.cast_zero, zero_smul, zero_add] at h12
  have hk2C : (valency A 2 : ℂ) = 2 * (intersectionNumber A 1 2 1 : ℂ) := by
    exact_mod_cast valency_two_eq_two_mul_121 hsym hk2μ
  have hk1C : (valency A 1 : ℂ) = 2 * (intersectionNumber A 1 1 2 : ℂ) := by
    exact_mod_cast hk2μ
  rw [h12, hk2C, hk1C]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end SymmetricClassTwoK2Mu

/-! ### Taylor Graph Adjacency Matrices `D₀, D₁, D₂, D₃` (`main.tex:427-445`) -/

section TaylorAdjacencyMatrices

/-- The matrices $\{D_0, D_1, D_2, D_3\}$ defined in the Taylor-graph remark of Section 4
(`main.tex:430-445`) from a symmetric class-2 association scheme `A`. -/
@[expose] noncomputable def taylorAdj {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ)
    (i : Fin 4) : Matrix (EDCVertex X) (EDCVertex X) ℂ :=
  let d1 : Matrix (EDCVertex X) (EDCVertex X) ℂ :=
    fromBlocks4
      0 (rectAllOnes Unit X ℂ) 0 0
      (rectAllOnes X Unit ℂ) (A 1) (A 2) 0
      0 (A 2) (A 1) (rectAllOnes X Unit ℂ)
      0 0 (rectAllOnes Unit X ℂ) 0
  let d2 : Matrix (EDCVertex X) (EDCVertex X) ℂ :=
    fromBlocks4
      0 0 (rectAllOnes Unit X ℂ) 0
      0 (A 2) (A 1) (rectAllOnes X Unit ℂ)
      (rectAllOnes X Unit ℂ) (A 1) (A 2) 0
      0 (rectAllOnes Unit X ℂ) 0 0
  match i with
  | 0 => 1
  | 1 => d1
  | 2 => d2
  | 3 => allOnes (EDCVertex X) ℂ - 1 - d1 - d2

/-- Definitional unfolding of `taylorAdj`. -/
lemma taylorAdj_def {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) (i : Fin 4) :
    taylorAdj A i =
      let d1 : Matrix (EDCVertex X) (EDCVertex X) ℂ :=
        fromBlocks4
          0 (rectAllOnes Unit X ℂ) 0 0
          (rectAllOnes X Unit ℂ) (A 1) (A 2) 0
          0 (A 2) (A 1) (rectAllOnes X Unit ℂ)
          0 0 (rectAllOnes Unit X ℂ) 0
      let d2 : Matrix (EDCVertex X) (EDCVertex X) ℂ :=
        fromBlocks4
          0 0 (rectAllOnes Unit X ℂ) 0
          0 (A 2) (A 1) (rectAllOnes X Unit ℂ)
          (rectAllOnes X Unit ℂ) (A 1) (A 2) 0
          0 (rectAllOnes Unit X ℂ) 0 0
      match i with
      | 0 => 1
      | 1 => d1
      | 2 => d2
      | 3 => allOnes (EDCVertex X) ℂ - 1 - d1 - d2 := rfl

@[simp] lemma taylorAdj_zero {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    taylorAdj A 0 = 1 := rfl

lemma taylorAdj_one {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    taylorAdj A 1 =
      fromBlocks4
        0 (rectAllOnes Unit X ℂ) 0 0
        (rectAllOnes X Unit ℂ) (A 1) (A 2) 0
        0 (A 2) (A 1) (rectAllOnes X Unit ℂ)
        0 0 (rectAllOnes Unit X ℂ) 0 := rfl

lemma taylorAdj_two {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    taylorAdj A 2 =
      fromBlocks4
        0 0 (rectAllOnes Unit X ℂ) 0
        0 (A 2) (A 1) (rectAllOnes X Unit ℂ)
        (rectAllOnes X Unit ℂ) (A 1) (A 2) 0
        0 (rectAllOnes Unit X ℂ) 0 0 := rfl

lemma taylorAdj_three {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    taylorAdj A 3 =
      allOnes (EDCVertex X) ℂ - taylorAdj A 0 - taylorAdj A 1 - taylorAdj A 2 := rfl

lemma sum_taylorAdj {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ) :
    ∑ i : Fin 4, taylorAdj A i = allOnes (EDCVertex X) ℂ := by
  rw [Fin.sum_univ_four, taylorAdj_three]
  abel

lemma taylorAdj_three_eq {X : Type*} [Fintype X] [DecidableEq X] {A : Fin 3 → Matrix X X ℂ}
    (hA : IsAssociationScheme (0 : Fin 3) A) :
    taylorAdj A 3 =
      fromBlocks4
        0 0 0 1
        0 0 1 0
        0 1 0 0
        1 0 0 0 := by
  have hsum : A 1 + A 2 = allOnes X ℂ - 1 := by
    have hs := hA.sum_eq_allOnes
    rw [Fin.sum_univ_three, hA.apply_i₀] at hs
    rw [← hs]
    abel
  rw [taylorAdj_three, taylorAdj_zero, taylorAdj_one, taylorAdj_two, fromBlocks4_one,
    fromBlocks4_allOnes]
  simp only [fromBlocks4_sub, rectAllOnes_self, allOnes_unit]
  have h1 : allOnes X ℂ - 1 - A 1 - A 2 = 0 := by
    rw [sub_sub (allOnes X ℂ - 1), hsum, sub_self]
  have h2 : allOnes X ℂ - A 2 - A 1 = 1 := by
    rw [sub_sub, add_comm (A 2) (A 1), hsum]; abel
  simp [h1, h2]

lemma taylorAdj_isSymm {X : Type*} [Fintype X] [DecidableEq X] {A : Fin 3 → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme (0 : Fin 3) A) (i : Fin 4) :
    (taylorAdj A i).IsSymm := by
  have hs1 : (taylorAdj A 1).IsSymm := by
    rw [Matrix.IsSymm, taylorAdj_one, fromBlocks4_transpose]
    simp only [Matrix.transpose_zero, rectAllOnes_transpose,
      (hsym.isSymm 1).eq, (hsym.isSymm 2).eq]
  have hs2 : (taylorAdj A 2).IsSymm := by
    rw [Matrix.IsSymm, taylorAdj_two, fromBlocks4_transpose]
    simp only [Matrix.transpose_zero, rectAllOnes_transpose,
      (hsym.isSymm 1).eq, (hsym.isSymm 2).eq]
  rcases fin_four_cases i with rfl | rfl | rfl | rfl
  · rw [taylorAdj_zero]; exact Matrix.isSymm_one
  · exact hs1
  · exact hs2
  · rw [Matrix.IsSymm, taylorAdj_three, Matrix.transpose_sub, Matrix.transpose_sub,
      Matrix.transpose_sub, transpose_allOnes, taylorAdj_zero, Matrix.transpose_one,
      hs1.eq, hs2.eq]

section TaylorMultiplication

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Fin 3 → Matrix X X ℂ}

lemma taylorAdj_one_mul_three (hA : IsAssociationScheme (0 : Fin 3) A) :
    taylorAdj A 1 * taylorAdj A 3 = taylorAdj A 2 := by
  rw [taylorAdj_one, taylorAdj_three_eq hA, taylorAdj_two, fromBlocks4_mul]
  simp

lemma taylorAdj_three_sq (hA : IsAssociationScheme (0 : Fin 3) A) :
    taylorAdj A 3 * taylorAdj A 3 = taylorAdj A 0 := by
  rw [taylorAdj_three_eq hA, taylorAdj_zero, fromBlocks4_mul, fromBlocks4_one]
  simp

lemma taylorAdj_three_mul_one (hsym : IsSymmAssociationScheme (0 : Fin 3) A) :
    taylorAdj A 3 * taylorAdj A 1 = taylorAdj A 2 := by
  have ht : (taylorAdj A 1 * taylorAdj A 3)ᵀ = taylorAdj A 3 * taylorAdj A 1 := by
    rw [Matrix.transpose_mul, (taylorAdj_isSymm hsym 3).eq, (taylorAdj_isSymm hsym 1).eq]
  rw [← ht, taylorAdj_one_mul_three hsym.1, (taylorAdj_isSymm hsym 2).eq]

lemma taylorAdj_two_mul_three (hA : IsAssociationScheme (0 : Fin 3) A) :
    taylorAdj A 2 * taylorAdj A 3 = taylorAdj A 1 := by
  rw [← taylorAdj_one_mul_three hA, Matrix.mul_assoc, taylorAdj_three_sq hA,
    taylorAdj_zero, Matrix.mul_one]

lemma taylorAdj_three_mul_two (hsym : IsSymmAssociationScheme (0 : Fin 3) A) :
    taylorAdj A 3 * taylorAdj A 2 = taylorAdj A 1 := by
  rw [← taylorAdj_three_mul_one hsym, ← Matrix.mul_assoc, taylorAdj_three_sq hsym.1,
    taylorAdj_zero, Matrix.one_mul]

lemma taylorAdj_one_sq (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) :
    taylorAdj A 1 * taylorAdj A 1 =
      (Fintype.card X : ℂ) • taylorAdj A 0 +
        (valency A 1 : ℂ) • taylorAdj A 1 + (valency A 2 : ℂ) • taylorAdj A 2 := by
  have hA := hsym.1
  have hcomm : A 2 * A 1 = A 1 * A 2 :=
    (hsym.isCommAssociationScheme.mul_comm 1 2).symm
  have hdiag : allOnes X ℂ + A 1 * A 1 + A 2 * A 2 =
      (Fintype.card X : ℂ) • (1 : Matrix X X ℂ) +
        (valency A 1 : ℂ) • A 1 + (valency A 2 : ℂ) • A 2 := by
    rw [add_assoc (allOnes X ℂ), add_assoc ((Fintype.card X : ℂ) • (1 : Matrix X X ℂ))]
    exact allOnes_add_adj_sq_of_k2mu hsym hk2μ
  have hdiag' : A 2 * A 2 + (A 1 * A 1 + allOnes X ℂ) =
      (Fintype.card X : ℂ) • (1 : Matrix X X ℂ) +
        (valency A 1 : ℂ) • A 1 + (valency A 2 : ℂ) • A 2 := by
    rw [← hdiag]; abel
  have hoff : A 1 * A 2 + A 2 * A 1 =
      (valency A 1 : ℂ) • A 2 + (valency A 2 : ℂ) • A 1 := by
    rw [hcomm, add_comm ((valency A 1 : ℂ) • A 2), ← two_mul_adj_one_mul_two_of_k2mu hsym hk2μ]
    ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hoff' : A 2 * A 1 + A 1 * A 2 =
      (valency A 1 : ℂ) • A 2 + (valency A 2 : ℂ) • A 1 := by
    rw [hcomm, ← hoff, hcomm]
  rw [taylorAdj_one, taylorAdj_zero, taylorAdj_two, fromBlocks4_mul, fromBlocks4_one,
    fromBlocks4_smul, fromBlocks4_smul, fromBlocks4_add, fromBlocks4_smul, fromBlocks4_add]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, smul_zero,
    rectAllOnes_unit_mul_rectAllOnes, rectAllOnes_mul_rectAllOnes_unit,
    rectAllOnes_unit_mul_adj hA, adj_mul_rectAllOnes_unit hA]
  rw [hdiag, hdiag', hoff, hoff']

lemma taylorAdj_two_sq (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) :
    taylorAdj A 2 * taylorAdj A 2 =
      (Fintype.card X : ℂ) • taylorAdj A 0 +
        (valency A 1 : ℂ) • taylorAdj A 1 + (valency A 2 : ℂ) • taylorAdj A 2 := by
  calc taylorAdj A 2 * taylorAdj A 2
      = (taylorAdj A 1 * taylorAdj A 3) * (taylorAdj A 3 * taylorAdj A 1) := by
        rw [taylorAdj_one_mul_three hsym.1, taylorAdj_three_mul_one hsym]
    _ = taylorAdj A 1 * (taylorAdj A 3 * taylorAdj A 3) * taylorAdj A 1 := by
        simp only [Matrix.mul_assoc]
    _ = taylorAdj A 1 * taylorAdj A 1 := by
        rw [taylorAdj_three_sq hsym.1, taylorAdj_zero, Matrix.mul_one]
    _ = _ := taylorAdj_one_sq hsym hk2μ

lemma taylorAdj_one_mul_two (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) :
    taylorAdj A 1 * taylorAdj A 2 =
      (valency A 2 : ℂ) • taylorAdj A 1 +
        (valency A 1 : ℂ) • taylorAdj A 2 + (Fintype.card X : ℂ) • taylorAdj A 3 := by
  calc taylorAdj A 1 * taylorAdj A 2
      = (taylorAdj A 1 * taylorAdj A 1) * taylorAdj A 3 := by
        rw [Matrix.mul_assoc, taylorAdj_one_mul_three hsym.1]
    _ = ((Fintype.card X : ℂ) • taylorAdj A 0 +
          (valency A 1 : ℂ) • taylorAdj A 1 + (valency A 2 : ℂ) • taylorAdj A 2) *
          taylorAdj A 3 := by
        rw [taylorAdj_one_sq hsym hk2μ]
    _ = (valency A 2 : ℂ) • taylorAdj A 1 +
          (valency A 1 : ℂ) • taylorAdj A 2 + (Fintype.card X : ℂ) • taylorAdj A 3 := by
        simp only [Matrix.add_mul, Matrix.smul_mul, taylorAdj_zero, Matrix.one_mul,
          taylorAdj_one_mul_three hsym.1, taylorAdj_two_mul_three hsym.1]
        abel

lemma taylorAdj_two_mul_one (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) :
    taylorAdj A 2 * taylorAdj A 1 =
      (valency A 2 : ℂ) • taylorAdj A 1 +
        (valency A 1 : ℂ) • taylorAdj A 2 + (Fintype.card X : ℂ) • taylorAdj A 3 := by
  have ht : taylorAdj A 2 * taylorAdj A 1 = (taylorAdj A 1 * taylorAdj A 2)ᵀ := by
    rw [Matrix.transpose_mul, (taylorAdj_isSymm hsym 2).eq, (taylorAdj_isSymm hsym 1).eq]
  rw [ht, taylorAdj_one_mul_two hsym hk2μ, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_smul,
    (taylorAdj_isSymm hsym 1).eq, (taylorAdj_isSymm hsym 2).eq, (taylorAdj_isSymm hsym 3).eq]

end TaylorMultiplication

section TaylorScheme

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Fin 3 → Matrix X X ℂ}

private lemma isZeroOneMatrix_taylorAdj (hA : IsAssociationScheme (0 : Fin 3) A) (i : Fin 4) :
    IsZeroOneMatrix (taylorAdj A i) := by
  rcases fin_four_cases i with rfl | rfl | rfl | rfl
  · rw [taylorAdj_zero]; exact IsZeroOneMatrix.one
  · rw [taylorAdj_one]
    exact isZeroOneMatrix_fromBlocks4 IsZeroOneMatrix.zero (isZeroOneMatrix_rectAllOnes _ _ _)
      IsZeroOneMatrix.zero IsZeroOneMatrix.zero (isZeroOneMatrix_rectAllOnes _ _ _)
      (hA.isZeroOneMatrix 1) (hA.isZeroOneMatrix 2) IsZeroOneMatrix.zero
      IsZeroOneMatrix.zero (hA.isZeroOneMatrix 2) (hA.isZeroOneMatrix 1)
      (isZeroOneMatrix_rectAllOnes _ _ _) IsZeroOneMatrix.zero IsZeroOneMatrix.zero
      (isZeroOneMatrix_rectAllOnes _ _ _) IsZeroOneMatrix.zero
  · rw [taylorAdj_two]
    exact isZeroOneMatrix_fromBlocks4 IsZeroOneMatrix.zero IsZeroOneMatrix.zero
      (isZeroOneMatrix_rectAllOnes _ _ _) IsZeroOneMatrix.zero IsZeroOneMatrix.zero
      (hA.isZeroOneMatrix 2) (hA.isZeroOneMatrix 1) (isZeroOneMatrix_rectAllOnes _ _ _)
      (isZeroOneMatrix_rectAllOnes _ _ _) (hA.isZeroOneMatrix 1) (hA.isZeroOneMatrix 2)
      IsZeroOneMatrix.zero IsZeroOneMatrix.zero (isZeroOneMatrix_rectAllOnes _ _ _)
      IsZeroOneMatrix.zero IsZeroOneMatrix.zero
  · rw [taylorAdj_three_eq hA]
    exact isZeroOneMatrix_fromBlocks4 IsZeroOneMatrix.zero IsZeroOneMatrix.zero
      IsZeroOneMatrix.zero IsZeroOneMatrix.one IsZeroOneMatrix.zero IsZeroOneMatrix.zero
      IsZeroOneMatrix.one IsZeroOneMatrix.zero IsZeroOneMatrix.zero IsZeroOneMatrix.one
      IsZeroOneMatrix.zero IsZeroOneMatrix.zero IsZeroOneMatrix.one IsZeroOneMatrix.zero
      IsZeroOneMatrix.zero IsZeroOneMatrix.zero

private lemma taylorAdj_ne_zero (hA : IsAssociationScheme (0 : Fin 3) A) (i : Fin 4) :
    taylorAdj A i ≠ 0 := by
  obtain ⟨x⟩ := hA.nonempty_vertex
  intro h0
  rcases fin_four_cases i with rfl | rfl | rfl | rfl
  · have h := congr_fun (congr_fun h0 (.inl (.inl ()))) (.inl (.inl ()))
    rw [taylorAdj_zero, Matrix.one_apply_eq, Matrix.zero_apply] at h
    exact one_ne_zero h
  · have h := congr_fun (congr_fun h0 (.inl (.inl ()))) (.inl (.inr x))
    rw [taylorAdj_one, fromBlocks4_def] at h
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, rectAllOnes_apply,
      Matrix.zero_apply] at h
    exact one_ne_zero h
  · have h := congr_fun (congr_fun h0 (.inl (.inl ()))) (.inr (.inl x))
    rw [taylorAdj_two, fromBlocks4_def] at h
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₁, rectAllOnes_apply,
      Matrix.zero_apply] at h
    exact one_ne_zero h
  · have h := congr_fun (congr_fun h0 (.inl (.inl ()))) (.inr (.inr ()))
    rw [taylorAdj_three_eq hA, fromBlocks4_def] at h
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.one_apply_eq, Matrix.zero_apply] at h
    exact one_ne_zero h

/-- Intersection coefficients of `{D₀, D₁, D₂, D₃}` (`taylorAdj A`). -/
@[expose] noncomputable def taylorCoeff (m k₁ k₂ : ℂ) (i j l : Fin 4) : ℂ :=
  match i, j, l with
  | 0, j, l => if l = j then 1 else 0
  | i, 0, l => if l = i then 1 else 0
  | 1, 1, 0 => m
  | 1, 1, 1 => k₁
  | 1, 1, 2 => k₂
  | 1, 2, 1 => k₂
  | 1, 2, 2 => k₁
  | 1, 2, 3 => m
  | 1, 3, 2 => 1
  | 2, 1, 1 => k₂
  | 2, 1, 2 => k₁
  | 2, 1, 3 => m
  | 2, 2, 0 => m
  | 2, 2, 1 => k₁
  | 2, 2, 2 => k₂
  | 2, 3, 1 => 1
  | 3, 1, 2 => 1
  | 3, 2, 1 => 1
  | 3, 3, 0 => 1
  | _, _, _ => 0

/-- Definitional unfolding of `taylorCoeff`. -/
lemma taylorCoeff_def (m k₁ k₂ : ℂ) (i j l : Fin 4) :
    taylorCoeff m k₁ k₂ i j l =
      match i, j, l with
      | 0, j, l => if l = j then 1 else 0
      | i, 0, l => if l = i then 1 else 0
      | 1, 1, 0 => m
      | 1, 1, 1 => k₁
      | 1, 1, 2 => k₂
      | 1, 2, 1 => k₂
      | 1, 2, 2 => k₁
      | 1, 2, 3 => m
      | 1, 3, 2 => 1
      | 2, 1, 1 => k₂
      | 2, 1, 2 => k₁
      | 2, 1, 3 => m
      | 2, 2, 0 => m
      | 2, 2, 1 => k₁
      | 2, 2, 2 => k₂
      | 2, 3, 1 => 1
      | 3, 1, 2 => 1
      | 3, 2, 1 => 1
      | 3, 3, 0 => 1
      | _, _, _ => 0 := rfl

private lemma taylorAdj_mul_eq_sum (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) (i j : Fin 4) :
    taylorAdj A i * taylorAdj A j =
      ∑ l : Fin 4,
        taylorCoeff (Fintype.card X : ℂ) (valency A 1 : ℂ) (valency A 2 : ℂ) i j l •
          taylorAdj A l := by
  rw [Fin.sum_univ_four]
  rcases fin_four_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin_four_cases j with rfl | rfl | rfl | rfl
  · simp [taylorCoeff, taylorAdj_zero]
  · simp [taylorCoeff, taylorAdj_zero]
  · simp [taylorCoeff, taylorAdj_zero]
  · simp [taylorCoeff, taylorAdj_zero]
  · simp [taylorCoeff, taylorAdj_zero]
  · simp only [taylorCoeff, zero_smul, add_zero]
    exact (taylorAdj_one_sq hsym hk2μ).trans (by abel)
  · simp only [taylorCoeff, zero_smul, zero_add]
    exact (taylorAdj_one_mul_two hsym hk2μ).trans (by abel)
  · simp only [taylorCoeff, zero_smul, zero_add, add_zero, one_smul]
    exact taylorAdj_one_mul_three hsym.1
  · simp [taylorCoeff, taylorAdj_zero]
  · simp only [taylorCoeff, zero_smul, zero_add]
    exact (taylorAdj_two_mul_one hsym hk2μ).trans (by abel)
  · simp only [taylorCoeff, zero_smul, add_zero]
    exact (taylorAdj_two_sq hsym hk2μ).trans (by abel)
  · simp only [taylorCoeff, zero_smul, zero_add, add_zero, one_smul]
    exact taylorAdj_two_mul_three hsym.1
  · simp [taylorCoeff, taylorAdj_zero]
  · simp only [taylorCoeff, zero_smul, zero_add, add_zero, one_smul]
    exact taylorAdj_three_mul_one hsym
  · simp only [taylorCoeff, zero_smul, zero_add, add_zero, one_smul]
    exact taylorAdj_three_mul_two hsym
  · simp only [taylorCoeff, zero_smul, add_zero, one_smul]
    exact taylorAdj_three_sq hsym.1

/-- **Section 4 Taylor-graph remark (`main.tex:427-448`)**: when `A` is a symmetric class-2
association scheme with $k_1 = 2 p_{1,1}^2$, `{D₀, D₁, D₂, D₃}` (`taylorAdj A`) is a symmetric
class-3 association scheme on `EDCVertex X`. -/
theorem isSymmAssociationScheme_taylorAdj (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) :
    IsSymmAssociationScheme (0 : Fin 4) (taylorAdj A) :=
  ⟨⟨isZeroOneMatrix_taylorAdj hsym.1, taylorAdj_ne_zero hsym.1, taylorAdj_zero A,
    sum_taylorAdj A, fun i ↦ ⟨i, (taylorAdj_isSymm hsym i).eq⟩,
    fun i j ↦ ⟨_, taylorAdj_mul_eq_sum hsym hk2μ i j⟩⟩, taylorAdj_isSymm hsym⟩

/-- Exact complex intersection numbers of `taylorAdj A`. -/
lemma intersectionNumber_taylorAdj_cast (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) (i j l : Fin 4) :
    (intersectionNumber (taylorAdj A) i j l : ℂ) =
      taylorCoeff (Fintype.card X : ℂ) (valency A 1 : ℂ) (valency A 2 : ℂ) i j l :=
  ((isSymmAssociationScheme_taylorAdj hsym hk2μ).1.eq_intersectionNumber_of_mul_eq_sum
    (taylorAdj_mul_eq_sum hsym hk2μ i j) l).symm

private lemma intersectionNumber_taylorAdj_nat (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) (i j l : Fin 4) :
    intersectionNumber (taylorAdj A) i j l =
      match i, j, l with
      | 0, j, l => if l = j then 1 else 0
      | i, 0, l => if l = i then 1 else 0
      | 1, 1, 0 => Fintype.card X
      | 1, 1, 1 => valency A 1
      | 1, 1, 2 => valency A 2
      | 1, 2, 1 => valency A 2
      | 1, 2, 2 => valency A 1
      | 1, 2, 3 => Fintype.card X
      | 1, 3, 2 => 1
      | 2, 1, 1 => valency A 2
      | 2, 1, 2 => valency A 1
      | 2, 1, 3 => Fintype.card X
      | 2, 2, 0 => Fintype.card X
      | 2, 2, 1 => valency A 1
      | 2, 2, 2 => valency A 2
      | 2, 3, 1 => 1
      | 3, 1, 2 => 1
      | 3, 2, 1 => 1
      | 3, 3, 0 => 1
      | _, _, _ => 0 := by
  apply Nat.cast_injective (R := ℂ)
  rw [intersectionNumber_taylorAdj_cast hsym hk2μ]
  rcases fin_four_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin_four_cases j with rfl | rfl | rfl | rfl <;>
    rcases fin_four_cases l with rfl | rfl | rfl | rfl <;>
    simp [taylorCoeff]

/-- Valency $k_0 = 1$ of `taylorAdj A`. -/
lemma valency_taylorAdj_zero (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) :
    valency (taylorAdj A) 0 = 1 :=
  (isSymmAssociationScheme_taylorAdj hsym hk2μ).1.valency_i₀

/-- Valency $k_1 = m$ of `taylorAdj A`. -/
lemma valency_taylorAdj_one (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) :
    valency (taylorAdj A) 1 = Fintype.card X := by
  have hT := isSymmAssociationScheme_taylorAdj hsym hk2μ
  rw [hT.1.valency_eq_intersectionNumber, hT.1.transposeIndex_eq_self_of_isSymm (hT.isSymm 1),
    intersectionNumber_taylorAdj_nat hsym hk2μ]
  rfl

/-- Valency $k_2 = m$ of `taylorAdj A`. -/
lemma valency_taylorAdj_two (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) :
    valency (taylorAdj A) 2 = Fintype.card X := by
  have hT := isSymmAssociationScheme_taylorAdj hsym hk2μ
  rw [hT.1.valency_eq_intersectionNumber, hT.1.transposeIndex_eq_self_of_isSymm (hT.isSymm 2),
    intersectionNumber_taylorAdj_nat hsym hk2μ]
  rfl

/-- Valency $k_3 = 1$ of `taylorAdj A`. -/
lemma valency_taylorAdj_three (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) :
    valency (taylorAdj A) 3 = 1 := by
  have hT := isSymmAssociationScheme_taylorAdj hsym hk2μ
  rw [hT.1.valency_eq_intersectionNumber, hT.1.transposeIndex_eq_self_of_isSymm (hT.isSymm 3),
    intersectionNumber_taylorAdj_nat hsym hk2μ]
  rfl

end TaylorScheme

end TaylorAdjacencyMatrices

/-! ### Taylor Graph Verification (`SimpleGraph.IsTaylorGraph`) -/

section TaylorGraphProperty

/-- Intersection array `(m, k₂, 1; 1, k₂, m)` of the Taylor graph built from `taylorAdj A`. -/
@[expose] def taylorArray (k₂ m : ℕ) : SimpleGraph.IntersectionArray 3 where
  b := ![m, k₂, 1]
  c := ![1, k₂, m]

/-- The simple graph on `EDCVertex X` defined by the relation matrix `D₁ = taylorAdj A 1`. -/
@[expose] noncomputable def taylorGraph {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) : SimpleGraph (EDCVertex X) :=
  (isSymmAssociationScheme_taylorAdj hsym hk2μ).1.toSimpleGraph
    (by decide : (1 : Fin 4) ≠ 0) (taylorAdj_isSymm hsym 1)

@[simp] lemma taylorGraph_adj {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) (u v : EDCVertex X) :
    (taylorGraph hsym hk2μ).Adj u v ↔ taylorAdj A 1 u v = 1 :=
  (isSymmAssociationScheme_taylorAdj hsym hk2μ).1.toSimpleGraph_adj _ _ u v

private lemma taylorGraph_edist_eq {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2)
    (u v : EDCVertex X) (d : Fin 4) (hd : taylorAdj A d u v = 1) :
    (taylorGraph hsym hk2μ).edist u v = (d.val : ℕ) := by
  classical
  let G := taylorGraph hsym hk2μ
  let hT := isSymmAssociationScheme_taylorAdj hsym hk2μ
  have hadj_iff : ∀ x y : EDCVertex X, G.Adj x y ↔ taylorAdj A 1 x y = 1 :=
    taylorGraph_adj hsym hk2μ
  have hno2 : taylorAdj A 3 u v = 1 → ¬ ∃ w : EDCVertex X, G.Adj u w ∧ G.Adj w v := by
    intro h3 ⟨w, huw, hwv⟩
    rw [hadj_iff] at huw hwv
    have hmul : (taylorAdj A 1 * taylorAdj A 1) u v = 0 := by
      rw [taylorAdj_one_sq hsym hk2μ]
      have h0 : taylorAdj A 0 u v = 0 :=
        apply_eq_zero_of_ne_of_sum_allOnes hT.1.isZeroOneMatrix hT.1.sum_eq_allOnes h3
          (by decide)
      have h1 : taylorAdj A 1 u v = 0 :=
        apply_eq_zero_of_ne_of_sum_allOnes hT.1.isZeroOneMatrix hT.1.sum_eq_allOnes h3
          (by decide)
      have h2 : taylorAdj A 2 u v = 0 :=
        apply_eq_zero_of_ne_of_sum_allOnes hT.1.isZeroOneMatrix hT.1.sum_eq_allOnes h3
          (by decide)
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h0, h1, h2, mul_zero, add_zero]
    rw [mul_apply_eq_card_filter (hT.1.isZeroOneMatrix 1) (hT.1.isZeroOneMatrix 1)] at hmul
    have hcard0 : (Finset.univ.filter fun z : EDCVertex X ↦
        taylorAdj A 1 u z = 1 ∧ taylorAdj A 1 z v = 1).card = 0 :=
      Nat.cast_injective (R := ℂ) (by simpa using hmul)
    have hw_mem : w ∈ Finset.univ.filter fun z : EDCVertex X ↦
        taylorAdj A 1 u z = 1 ∧ taylorAdj A 1 z v = 1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, huw, hwv⟩
    rw [Finset.card_eq_zero.mp hcard0] at hw_mem
    exact Finset.notMem_empty w hw_mem
  have hed2 : ∀ a b : EDCVertex X, taylorAdj A 2 a b = 1 → G.edist a b = 2 := by
    intro a b h2
    have hne : a ≠ b := by
      intro hab; subst hab
      have h0 := hT.1.diag_apply_eq 2 a
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at h0
      exact one_ne_zero (h2.symm.trans h0)
    have hnot : ¬ G.Adj a b := by
      rw [hadj_iff]
      intro h1
      exact one_ne_zero (h1.symm.trans
        (apply_eq_zero_of_ne_of_sum_allOnes hT.1.isZeroOneMatrix hT.1.sum_eq_allOnes h2
          (by decide)))
    have hmul : (taylorAdj A 1 * taylorAdj A 1) a b = (valency A 2 : ℂ) := by
      rw [taylorAdj_one_sq hsym hk2μ]
      have h0 := apply_eq_zero_of_ne_of_sum_allOnes hT.1.isZeroOneMatrix hT.1.sum_eq_allOnes h2
        (by decide : (0 : Fin 4) ≠ 2)
      have h1 := apply_eq_zero_of_ne_of_sum_allOnes hT.1.isZeroOneMatrix hT.1.sum_eq_allOnes h2
        (by decide : (1 : Fin 4) ≠ 2)
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h0, h1, h2, mul_zero, zero_add,
        mul_one]
    rw [mul_apply_eq_card_filter (hT.1.isZeroOneMatrix 1) (hT.1.isZeroOneMatrix 1)] at hmul
    have hcard : (Finset.univ.filter fun z : EDCVertex X ↦
        taylorAdj A 1 a z = 1 ∧ taylorAdj A 1 z b = 1).card = valency A 2 :=
      Nat.cast_injective hmul
    have hpos : 0 < (Finset.univ.filter fun z : EDCVertex X ↦
        taylorAdj A 1 a z = 1 ∧ taylorAdj A 1 z b = 1).card :=
      hcard.symm ▸ hsym.1.valency_pos 2
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    obtain ⟨_, haw, hwb⟩ := Finset.mem_filter.mp hw
    have hle : G.edist a b ≤ 2 := by
      let hwalk : G.Walk a b :=
        SimpleGraph.Walk.cons ((hadj_iff a w).mpr haw)
          (SimpleGraph.Walk.cons ((hadj_iff w b).mpr hwb) .nil)
      have hle' := SimpleGraph.edist_le hwalk
      simp only [hwalk, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle'
      exact hle'.trans (by norm_num)
    have hge : 2 ≤ G.edist a b := by
      by_contra! hlt
      rcases G.exists_walk_of_edist_ne_top (ne_top_of_lt hlt) with ⟨p, hp⟩
      rw [← hp] at hlt
      cases p with
      | nil => exact hne rfl
      | cons hadj r =>
        cases r with
        | nil => exact hnot hadj
        | cons _ _ =>
          simp only [SimpleGraph.Walk.length_cons] at hlt
          exact absurd hlt (not_lt_of_ge (by exact_mod_cast (by omega : 2 ≤ _ + 1 + 1)))
    exact le_antisymm hle hge
  rcases fin_four_cases d with rfl | rfl | rfl | rfl
  · have huv : u = v := by
      have := hd
      rw [taylorAdj_zero] at this
      by_contra hne
      rw [Matrix.one_apply_ne hne] at this
      exact zero_ne_one this
    subst huv; simp
  · change G.edist u v = 1
    exact SimpleGraph.edist_eq_one_iff_adj.mpr ((hadj_iff u v).mpr hd)
  · simpa using hed2 u v hd
  · have hne : u ≠ v := by
      intro huv; subst huv
      have h0 := hT.1.diag_apply_eq 3 u
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at h0
      exact one_ne_zero (hd.symm.trans h0)
    have hnot : ¬ G.Adj u v := by
      rw [hadj_iff]
      intro h1
      exact one_ne_zero (h1.symm.trans
        (apply_eq_zero_of_ne_of_sum_allOnes hT.1.isZeroOneMatrix hT.1.sum_eq_allOnes hd
          (by decide)))
    have hmul : (taylorAdj A 1 * taylorAdj A 2) u v = (Fintype.card X : ℂ) := by
      rw [taylorAdj_one_mul_two hsym hk2μ]
      have h1 := apply_eq_zero_of_ne_of_sum_allOnes hT.1.isZeroOneMatrix hT.1.sum_eq_allOnes hd
        (by decide : (1 : Fin 4) ≠ 3)
      have h2 := apply_eq_zero_of_ne_of_sum_allOnes hT.1.isZeroOneMatrix hT.1.sum_eq_allOnes hd
        (by decide : (2 : Fin 4) ≠ 3)
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h1, h2, hd, mul_zero, zero_add,
        mul_one]
    rw [mul_apply_eq_card_filter (hT.1.isZeroOneMatrix 1) (hT.1.isZeroOneMatrix 2)] at hmul
    have hcard : (Finset.univ.filter fun z : EDCVertex X ↦
        taylorAdj A 1 u z = 1 ∧ taylorAdj A 2 z v = 1).card = Fintype.card X :=
      Nat.cast_injective hmul
    have hm_pos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr hsym.1.nonempty_vertex
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (hcard.symm ▸ hm_pos)
    obtain ⟨_, huw, hwv⟩ := Finset.mem_filter.mp hw
    have hle : G.edist u v ≤ 3 := calc
      G.edist u v ≤ G.edist u w + G.edist w v := SimpleGraph.edist_triangle
      _ = 1 + 2 := by
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr ((hadj_iff u w).mpr huw), hed2 w v hwv]
      _ = 3 := by norm_num
    have hge : 3 ≤ G.edist u v := by
      by_contra! hlt
      rcases G.exists_walk_of_edist_ne_top (ne_top_of_lt hlt) with ⟨p, hp⟩
      rw [← hp] at hlt
      cases p with
      | nil => exact hne rfl
      | cons h1 r =>
        cases r with
        | nil => exact hnot h1
        | cons h2 r2 =>
          cases r2 with
          | nil => exact hno2 hd ⟨_, h1, h2⟩
          | cons _ _ =>
            simp only [SimpleGraph.Walk.length_cons] at hlt
            exact absurd hlt (not_lt_of_ge (by exact_mod_cast (by omega : 3 ≤ _ + 1 + 1 + 1)))
    simpa using le_antisymm hle hge

/-- **Section 4 Taylor-graph remark (`main.tex:446-448`)**: for any symmetric class-2 association
scheme `A` on `X` with $k_1 = 2 p_{1,1}^2$, `taylorGraph hsym hk2μ` is a Taylor graph
(`SimpleGraph.IsTaylorGraph`) with parameters `(Fintype.card X, valency A 2)`. -/
theorem isTaylorGraph_taylorGraph {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) :
    (taylorGraph hsym hk2μ).IsTaylorGraph
      (taylorArray (valency A 2) (Fintype.card X)) (Fintype.card X) (valency A 2) := by
  classical
  let G := taylorGraph hsym hk2μ
  let hT := isSymmAssociationScheme_taylorAdj hsym hk2μ
  have hed : ∀ u v : EDCVertex X, ∀ d : Fin 4,
      taylorAdj A d u v = 1 → G.edist u v = (d.val : ℕ) :=
    taylorGraph_edist_eq hsym hk2μ
  have hconn : G.Connected := SimpleGraph.Connected.mk fun u v ↦ by
    obtain ⟨d, hd, _⟩ := hT.1.existsUnique_apply_eq_one u v
    rw [← SimpleGraph.edist_ne_top_iff_reachable, hed u v d hd]
    exact ENat.natCast_ne_top _
  have hdist_iff : ∀ (u v : EDCVertex X) (d : Fin 4),
      G.dist u v = d.val ↔ taylorAdj A d u v = 1 := fun u v d ↦ by
    refine ⟨fun h ↦ ?_, fun hd ↦ ?_⟩
    · obtain ⟨d', hd', _⟩ := hT.1.existsUnique_apply_eq_one u v
      have hcast : ((G.dist u v : ℕ) : ENat) = (d'.val : ℕ) := by
        rw [(hconn u v).coe_dist_eq_edist, hed u v d' hd']
      have hdv : d.val = d'.val := h.symm.trans (Nat.cast_injective hcast)
      exact Fin.ext hdv ▸ hd'
    · have hcast : ((G.dist u v : ℕ) : ENat) = (d.val : ℕ) := by
        rw [(hconn u v).coe_dist_eq_edist, hed u v d hd]
      exact Nat.cast_injective hcast
  have hdiam : G.diam = 3 := by
    refine le_antisymm ?_ ?_
    · have hediam : G.ediam ≤ 3 := SimpleGraph.ediam_le_iff.mpr fun u v ↦ by
        obtain ⟨d, hd, _⟩ := hT.1.existsUnique_apply_eq_one u v
        rw [hed u v d hd]
        exact_mod_cast (by omega : d.val ≤ 3)
      have hne : G.ediam ≠ ⊤ := ne_top_of_le_ne_top (by decide) hediam
      rw [← ENat.natCast_toNat hne] at hediam
      exact_mod_cast hediam
    · have h3 : taylorAdj A 3 (.inl (.inl ())) (.inr (.inr ())) = 1 := by
        rw [taylorAdj_three_eq hsym.1, fromBlocks4_def]
        simp [Matrix.one_apply_eq]
      have hd3 := (hdist_iff (.inl (.inl ())) (.inr (.inr ())) 3).mpr h3
      have hle := hconn.dist_le_diam_of_finite (.inl (.inl ())) (.inr (.inr ()))
      omega
  have hreg : ∀ v : EDCVertex X, (G.neighborSet v).ncard = Fintype.card X := fun v ↦ by
    have hset : G.neighborSet v =
        (Finset.univ.filter fun w : EDCVertex X ↦ taylorAdj A 1 v w = 1 : Set (EDCVertex X)) := by
      ext w
      simp [G]
    rw [hset, Set.ncard_coe_finset, hT.1.card_row_eq_valency 1 v,
      valency_taylorAdj_one hsym hk2μ]
  have hsphere : ∀ (u v : EDCVertex X) (d j : Fin 4),
      G.dist u v = d.val →
      G.neighborSphereCount u v j.val = intersectionNumber (taylorAdj A) j 1 d := by
    intro u v d j huv
    rw [SimpleGraph.neighborSphereCount_eq_card_neighborSphereFinset]
    have hd : taylorAdj A d u v = 1 := (hdist_iff u v d).mp huv
    rw [← hT.1.card_filter_eq_intersectionNumber hd]
    congr 1
    ext w
    rw [hconn.mem_neighborSphereFinset_iff, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, hdist_iff u w j]
    change (taylorGraph hsym hk2μ).Adj v w ∧ taylorAdj A j u w = 1 ↔
      taylorAdj A j u w = 1 ∧ taylorAdj A 1 w v = 1
    rw [taylorGraph_adj, ← (taylorAdj_isSymm hsym 1).apply w v, and_comm]
  have hDR : G.IsDistanceRegular (Fintype.card X) 3
      (taylorArray (valency A 2) (Fintype.card X)) := by
    refine ⟨hconn, hreg, hdiam, fun u v i huv ↦ ?_, fun u v i huv ↦ ?_⟩
    · have hs := hsphere u v ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ huv
      rw [hs, intersectionNumber_taylorAdj_nat hsym hk2μ]
      fin_cases i <;> rfl
    · have hs := hsphere u v ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ huv
      rw [hs, intersectionNumber_taylorAdj_nat hsym hk2μ]
      fin_cases i <;> rfl
  refine ⟨card_edcVertex X, hDR, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [taylorArray]

/-- `taylorGraph hsym hk2μ` is antipodal (corollary of `SimpleGraph.IsTaylorGraph.isAntipodal`). -/
theorem isAntipodal_taylorGraph {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) :
    (taylorGraph hsym hk2μ).IsAntipodal :=
  (isTaylorGraph_taylorGraph hsym hk2μ).isAntipodal

end TaylorGraphProperty

end Papers.arxiv_2109_14810
