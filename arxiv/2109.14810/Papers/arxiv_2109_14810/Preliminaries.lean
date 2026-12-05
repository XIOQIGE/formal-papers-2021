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

public import PaperLib.Combinatorics.AssociationScheme.Eigenmatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries on Non-Symmetric Association Schemes of Class 2

Section 2 (`\label{preliminaries}`) and the class-2 eigenmatrix formula `\eqref{eq:nonsymm}` of
Ikuta and Munemasa, *Extended double covers of non-symmetric association schemes of class $2$*,
`arXiv:2109.14810v2` (manuscript dated February 18, 2022).

## Main declarations

* `Papers.«arxiv-2109.14810».paperIntersectionMatrix`: the paper's intersection matrix
  $(B_i)_{j, \ell} = p_{i, j}^{\ell}$, equal to `(intersectionMatrix A i)ᵀ`.
* `Papers.«arxiv-2109.14810».intersectionNumber_eq_sum`:
  the eigenmatrix formula `\eqref{pijk}` for intersection numbers $p_{i, j}^{\ell}$.
* `Papers.«arxiv-2109.14810».nonsymmClassTwoEigenmatrix`: the class-2 first eigenmatrix
  `\eqref{eq:nonsymm}`.
* `Papers.«arxiv-2109.14810».isCommAssociationScheme_fin_three`,
  `Papers.«arxiv-2109.14810».card_eq_four_mul_intersectionNumber_add_three`,
  `Papers.«arxiv-2109.14810».adj_one_sq_of_not_isSymm`,
  `Papers.«arxiv-2109.14810».adj_two_sq_of_not_isSymm`,
  `Papers.«arxiv-2109.14810».adj_one_mul_two_of_not_isSymm`,
  `Papers.«arxiv-2109.14810».adj_two_mul_one_of_not_isSymm`,
  `Papers.«arxiv-2109.14810».adj_one_sq_add_two_sq_of_not_isSymm`,
  `Papers.«arxiv-2109.14810».allOnes_add_two_mul_adj_one_mul_two_of_not_isSymm`:
  structure constants $k_1 = k_2 = (m - 1)/2$, $m \equiv 3 \pmod 4$, and equations
  `\eqref{eq:103}`--`\eqref{eq:78-3}` for any non-symmetric class-2 association scheme.
* `Papers.«arxiv-2109.14810».exists_primitiveIdempotentBasis_nonsymmClassTwo`:
  existence of a primitive idempotent basis realizing `\eqref{eq:nonsymm}` with multiplicities
  $m_1 = m_2 = (m - 1) / 2$.

## Source correspondence

* Section 1 `\eqref{eq:nonsymm}`: `Papers.«arxiv-2109.14810».nonsymmClassTwoEigenmatrix`,
  `Papers.«arxiv-2109.14810».exists_primitiveIdempotentBasis_nonsymmClassTwo`.
* Section 2 `\label{preliminaries}`:
  * `(B_i)_{j,\ell} = p_{i,j}^\ell`: `Papers.«arxiv-2109.14810».paperIntersectionMatrix`.
  * `\eqref{pijk}`: `Papers.«arxiv-2109.14810».intersectionNumber_eq_sum`.
  * `k_1 = k_2 = m_1 = m_2 = (m-1)/2`, `m \equiv 3 \pmod 4`, and transpose relations:
    `Papers.«arxiv-2109.14810».valency_one_eq_two_of_not_isSymm`,
    `Papers.«arxiv-2109.14810».card_eq_two_mul_valency_add_one`,
    `valency_two_cast_eq`, `card_mod_four_of_not_isSymm`,
    `transposeIndex_two_of_not_isSymm`, `transpose_one_of_not_isSymm`,
    `transpose_two_of_not_isSymm`,
    `Papers.«arxiv-2109.14810».exists_primitiveIdempotentBasis_nonsymmClassTwo`.
  * `\eqref{eq:103}`--`\eqref{eq:105}`: `Papers.«arxiv-2109.14810».adj_one_sq_of_not_isSymm`,
    `Papers.«arxiv-2109.14810».adj_two_sq_of_not_isSymm`,
    `Papers.«arxiv-2109.14810».adj_one_mul_two_of_not_isSymm`.
  * `\eqref{eq:78-2}`--`\eqref{eq:78-3}`:
    `Papers.«arxiv-2109.14810».adj_one_sq_add_two_sq_of_not_isSymm`,
    `Papers.«arxiv-2109.14810».allOnes_add_two_mul_adj_one_mul_two_of_not_isSymm`.
-/

public section

namespace Papers.arxiv_2109_14810

open scoped Matrix ComplexOrder
open AssociationScheme

/-! ### Intersection Matrix Convention and Equation `(pijk)` -/

section EigenmatrixIntersection

/-- The paper's $i$-th intersection matrix $B_i$ defined entrywise by
$(B_i)_{j, \ell} = p_{i,j}^\ell$, equal to `(intersectionMatrix A i)ᵀ`. -/
@[expose] noncomputable def paperIntersectionMatrix {X I : Type*} [Fintype X]
    (A : I → Matrix X X ℂ) (i : I) : Matrix I I ℂ :=
  (intersectionMatrix A i)ᵀ

/-- Definitional unfolding of `paperIntersectionMatrix`. -/
lemma paperIntersectionMatrix_def {X I : Type*} [Fintype X]
    (A : I → Matrix X X ℂ) (i : I) :
    paperIntersectionMatrix A i = (intersectionMatrix A i)ᵀ := rfl

/-- Entrywise evaluation of `paperIntersectionMatrix`. -/
@[simp, grind =] lemma paperIntersectionMatrix_apply {X I : Type*} [Fintype X]
    (A : I → Matrix X X ℂ) (i j l : I) :
    paperIntersectionMatrix A i j l = (intersectionNumber A i j l : ℂ) := rfl

section PrimitiveIdempotentIntersection

variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J] [DecidableEq J]
  {i₀ : I} {A : I → Matrix X X ℂ} {hA : IsAssociationScheme i₀ A} {j₀ : J} {E : J → Matrix X X ℂ}

/-- **Eigenmatrix formula for intersection numbers** (`\eqref{pijk}`): for any commutative
association scheme with primitive idempotent basis $(E_\nu)_{\nu \in J}$,
$$p_{i,j}^\ell = \frac{1}{|X| k_\ell} \sum_{\nu \in J} m_\nu
  \overline{P_{\nu,i}}\,\overline{P_{\nu,j}}\,P_{\nu,\ell}.$$ -/
theorem intersectionNumber_eq_sum (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i j l : I) :
    (intersectionNumber A i j l : ℂ) =
      ((Fintype.card X * valency A l : ℂ)⁻¹) *
        ∑ ν : J, (multiplicity (E ν) : ℂ) *
          star (firstEigenmatrix A E ν i) *
          star (firstEigenmatrix A E ν j) *
          firstEigenmatrix A E ν l := by
  classical
  have hn_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  have hk_ne : (valency A l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hA.valency_pos l).ne'
  have htr_lhs : ((A l)ᴴ * (A i * A j)).trace =
      (Fintype.card X * valency A l : ℂ) * (intersectionNumber A i j l : ℂ) := by
    rw [hA.mul_eq_sum_intersectionNumber i j, Matrix.mul_sum, Matrix.trace_sum]
    simp_rw [Matrix.mul_smul, Matrix.trace_smul, hA.trace_conjTranspose_mul]
    rw [Finset.sum_eq_single l (fun m _ hm ↦ by simp [Ne.symm hm]) (by simp)]
    simp only [↓reduceIte, smul_eq_mul]; ring
  have hAl_conj : (A l)ᴴ = ∑ ν : J, star (firstEigenmatrix A E ν l) • E ν := by
    conv_lhs => rw [hE.adj_eq_sum_firstEigenmatrix l]
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun ν _ ↦ by
      rw [Matrix.conjTranspose_smul, (hE.isHermitian ν).eq]
  have hAi_Aj : A i * A j =
      ∑ ν : J, (firstEigenmatrix A E ν i * firstEigenmatrix A E ν j) • E ν := by
    conv_lhs => rw [hE.adj_eq_sum_firstEigenmatrix i, hE.adj_eq_sum_firstEigenmatrix j]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.mul_sum]
    simp_rw [Matrix.smul_mul, Matrix.mul_smul, hE.mul_eq]
    rw [Finset.sum_eq_single ν (fun μ _ hμν ↦ by simp [Ne.symm hμν]) (by simp)]
    simp [smul_smul]
  have htr_rhs : ((A l)ᴴ * (A i * A j)).trace =
      ∑ ν : J, star (firstEigenmatrix A E ν l) *
        firstEigenmatrix A E ν i * firstEigenmatrix A E ν j * (multiplicity (E ν) : ℂ) := by
    rw [hAl_conj, hAi_Aj, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.mul_sum]
    simp_rw [Matrix.smul_mul, Matrix.mul_smul, hE.mul_eq]
    rw [Finset.sum_eq_single ν (fun μ _ hμν ↦ by simp [Ne.symm hμν]) (by simp)]
    simp only [↓reduceIte, smul_smul, Matrix.trace_smul, hE.trace_eq_multiplicity ν, smul_eq_mul]
    ring
  have hconj := congr_arg star (htr_lhs.symm.trans htr_rhs)
  simp only [star_mul', star_sum, star_star, star_natCast] at hconj
  have hconj' : (Fintype.card X * valency A l : ℂ) * (intersectionNumber A i j l : ℂ) =
      ∑ ν : J, (multiplicity (E ν) : ℂ) *
        star (firstEigenmatrix A E ν i) * star (firstEigenmatrix A E ν j) *
        firstEigenmatrix A E ν l :=
    hconj.trans (Finset.sum_congr rfl fun ν _ ↦ by ring)
  have hprod_ne : (Fintype.card X * valency A l : ℂ) ≠ 0 := mul_ne_zero hn_ne hk_ne
  rw [← hconj', ← mul_assoc, inv_mul_cancel₀ hprod_ne, one_mul]

end PrimitiveIdempotentIntersection
end EigenmatrixIntersection

/-! ### Non-Symmetric Class-2 Eigenmatrix and Structure Constants -/

section NonSymmClassTwo

/-- The first eigenmatrix `\eqref{eq:nonsymm}` of a non-symmetric association scheme of class $2$
on $m$ points. -/
@[expose] noncomputable def nonsymmClassTwoEigenmatrix (m : ℕ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun j i ↦
    if j = 0 then
      if i = 0 then 1 else ((m : ℂ) - 1) / 2
    else if j = 1 then
      if i = 0 then 1
      else if i = 1 then (-1 + Complex.I * (Real.sqrt m : ℂ)) / 2
      else (-1 - Complex.I * (Real.sqrt m : ℂ)) / 2
    else
      if i = 0 then 1
      else if i = 1 then (-1 - Complex.I * (Real.sqrt m : ℂ)) / 2
      else (-1 + Complex.I * (Real.sqrt m : ℂ)) / 2

/-- Definitional unfolding of `nonsymmClassTwoEigenmatrix`. -/
lemma nonsymmClassTwoEigenmatrix_def (m : ℕ) :
    nonsymmClassTwoEigenmatrix m = Matrix.of fun j i ↦
      if j = 0 then
        if i = 0 then 1 else ((m : ℂ) - 1) / 2
      else if j = 1 then
        if i = 0 then 1
        else if i = 1 then (-1 + Complex.I * (Real.sqrt m : ℂ)) / 2
        else (-1 - Complex.I * (Real.sqrt m : ℂ)) / 2
      else
        if i = 0 then 1
        else if i = 1 then (-1 - Complex.I * (Real.sqrt m : ℂ)) / 2
        else (-1 + Complex.I * (Real.sqrt m : ℂ)) / 2 := rfl

@[simp, grind =] lemma nonsymmClassTwoEigenmatrix_i₀ (m : ℕ) (j : Fin 3) :
    nonsymmClassTwoEigenmatrix m j 0 = 1 := by
  fin_cases j <;> simp [nonsymmClassTwoEigenmatrix_def]

@[simp, grind =] lemma nonsymmClassTwoEigenmatrix_zero_one (m : ℕ) :
    nonsymmClassTwoEigenmatrix m 0 1 = ((m : ℂ) - 1) / 2 := by
  simp [nonsymmClassTwoEigenmatrix_def]

@[simp, grind =] lemma nonsymmClassTwoEigenmatrix_zero_two (m : ℕ) :
    nonsymmClassTwoEigenmatrix m 0 2 = ((m : ℂ) - 1) / 2 := by
  simp [nonsymmClassTwoEigenmatrix_def]

@[simp, grind =] lemma nonsymmClassTwoEigenmatrix_one_one (m : ℕ) :
    nonsymmClassTwoEigenmatrix m 1 1 = (-1 + Complex.I * (Real.sqrt m : ℂ)) / 2 := by
  simp [nonsymmClassTwoEigenmatrix_def]

@[simp, grind =] lemma nonsymmClassTwoEigenmatrix_one_two (m : ℕ) :
    nonsymmClassTwoEigenmatrix m 1 2 = (-1 - Complex.I * (Real.sqrt m : ℂ)) / 2 := by
  simp [nonsymmClassTwoEigenmatrix_def]

@[simp, grind =] lemma nonsymmClassTwoEigenmatrix_two_one (m : ℕ) :
    nonsymmClassTwoEigenmatrix m 2 1 = (-1 - Complex.I * (Real.sqrt m : ℂ)) / 2 := by
  simp [nonsymmClassTwoEigenmatrix_def]

@[simp, grind =] lemma nonsymmClassTwoEigenmatrix_two_two (m : ℕ) :
    nonsymmClassTwoEigenmatrix m 2 2 = (-1 + Complex.I * (Real.sqrt m : ℂ)) / 2 := by
  simp [nonsymmClassTwoEigenmatrix_def]

section ClassTwoIdentities

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Fin 3 → Matrix X X ℂ}

/-- In any non-symmetric class-2 association scheme `A : Fin 3 → Matrix X X ℂ` with diagonal
`A 0 = 1`, the transpose index of `1` is `2`. -/
lemma transposeIndex_one_of_not_isSymm (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) : hA.transposeIndex 1 = 2 := by
  have ht0 : hA.transposeIndex 0 = 0 := hA.transposeIndex_i₀
  have hinv : Function.Involutive hA.transposeIndex := hA.transposeIndex_involutive
  have hinj : Function.Injective hA.transposeIndex := hinv.injective
  have hfin3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  by_contra hne
  have h10 : hA.transposeIndex 1 ≠ 0 := fun h ↦ one_ne_zero (hinj (h.trans ht0.symm))
  have ht1 : hA.transposeIndex 1 = 1 := by
    rcases hfin3 (hA.transposeIndex 1) with h | h | h
    · exact absurd h h10
    · exact h
    · exact absurd h hne
  have h20 : hA.transposeIndex 2 ≠ 0 := fun h ↦
    (by decide : (2 : Fin 3) ≠ 0) (hinj (h.trans ht0.symm))
  have h21 : hA.transposeIndex 2 ≠ 1 := fun h ↦
    (by decide : (2 : Fin 3) ≠ 1) (hinj (h.trans ht1.symm))
  have ht2 : hA.transposeIndex 2 = 2 := by
    rcases hfin3 (hA.transposeIndex 2) with h | h | h
    · exact absurd h h20
    · exact absurd h h21
    · exact h
  refine hns ⟨hA, fun i ↦ ?_⟩
  rw [Matrix.IsSymm, hA.transpose_eq]
  fin_cases i
  · exact congrArg A ht0
  · exact congrArg A ht1
  · exact congrArg A ht2

/-- In any non-symmetric class-2 association scheme `A : Fin 3 → Matrix X X ℂ` with diagonal
`A 0 = 1`, the transpose index of `2` is `1`. -/
lemma transposeIndex_two_of_not_isSymm (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) : hA.transposeIndex 2 = 1 := by
  rw [← transposeIndex_one_of_not_isSymm hA hns, hA.transposeIndex_involutive]

/-- In a non-symmetric class-2 association scheme, `(A 1)ᵀ = A 2`. -/
lemma transpose_one_of_not_isSymm (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) : (A 1)ᵀ = A 2 := by
  rw [hA.transpose_eq 1, transposeIndex_one_of_not_isSymm hA hns]

/-- In a non-symmetric class-2 association scheme, `(A 2)ᵀ = A 1`. -/
lemma transpose_two_of_not_isSymm (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) : (A 2)ᵀ = A 1 := by
  rw [hA.transpose_eq 2, transposeIndex_two_of_not_isSymm hA hns]

/-- Every association scheme of class at most $2$ (`I = Fin 3`) is commutative. -/
theorem isCommAssociationScheme_fin_three (hA : IsAssociationScheme (0 : Fin 3) A) :
    IsCommAssociationScheme (0 : Fin 3) A := by
  by_cases hsym : IsSymmAssociationScheme (0 : Fin 3) A
  · exact hsym.isCommAssociationScheme
  · have h12 : A 1 * A 2 = A 2 * A 1 := by
      have hmulJ : A 1 * allOnes X ℂ = allOnes X ℂ * A 1 := by
        rw [hA.mul_allOnes, hA.allOnes_mul]
      rw [← hA.sum_eq_allOnes, Fin.sum_univ_three, Matrix.mul_add, Matrix.mul_add,
        Matrix.add_mul, Matrix.add_mul, hA.apply_i₀, Matrix.mul_one, Matrix.one_mul] at hmulJ
      exact add_left_cancel hmulJ
    refine ⟨hA, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [hA.apply_i₀, h12]

/-- In a non-symmetric class-2 association scheme, $k_1 = k_2$. -/
lemma valency_one_eq_two_of_not_isSymm (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) : valency A 1 = valency A 2 := by
  rw [← transposeIndex_one_of_not_isSymm hA hns, hA.valency_transposeIndex]

/-- In a non-symmetric class-2 association scheme on $m$ points, $m = 2 k_1 + 1$. -/
lemma card_eq_two_mul_valency_add_one (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) : Fintype.card X = 2 * valency A 1 + 1 := by
  have hsum := hA.sum_valency
  rw [Fin.sum_univ_three, hA.valency_i₀, ← valency_one_eq_two_of_not_isSymm hA hns] at hsum
  omega

/-- In a non-symmetric class-2 association scheme on $m$ points, $k_1 = (m - 1) / 2$ over
$\mathbb{C}$. -/
lemma valency_one_cast_eq (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    (valency A 1 : ℂ) = ((Fintype.card X : ℂ) - 1) / 2 := by
  have hc : (Fintype.card X : ℂ) = 2 * (valency A 1 : ℂ) + 1 := by
    exact_mod_cast card_eq_two_mul_valency_add_one hA hns
  rw [hc]; ring

/-- In a non-symmetric class-2 association scheme on $m$ points, $k_2 = (m - 1) / 2$ over
$\mathbb{C}$. -/
lemma valency_two_cast_eq (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    (valency A 2 : ℂ) = ((Fintype.card X : ℂ) - 1) / 2 := by
  rw [← valency_one_eq_two_of_not_isSymm hA hns, valency_one_cast_eq hA hns]

/-- In any class-2 association scheme, $A_1 + A_2 = J_X - I_X$. -/
lemma sum_adj_one_two_eq (hA : IsAssociationScheme (0 : Fin 3) A) :
    A 1 + A 2 = allOnes X ℂ - 1 := by
  have hsum := hA.sum_eq_allOnes
  rw [Fin.sum_univ_three, hA.apply_i₀, add_assoc] at hsum
  exact eq_sub_of_add_eq' hsum

/-- In a non-symmetric class-2 association scheme, $p_{1,2}^1 = p_{1,1}^1$. -/
lemma intersectionNumber_one_two_one_eq_one_one_one (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    intersectionNumber A 1 2 1 = intersectionNumber A 1 1 1 := by
  have hrec := hA.valency_mul_intersectionNumber_left 1 2 1
  rw [transposeIndex_two_of_not_isSymm hA hns] at hrec
  exact Nat.eq_of_mul_eq_mul_left (hA.valency_pos 1) hrec

/-- In a non-symmetric class-2 association scheme on $m$ points, $m = 4 p_{1,1}^1 + 3$ (so in
particular $m \equiv 3 \pmod 4$ and $3 \le m$). -/
theorem card_eq_four_mul_intersectionNumber_add_three (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    Fintype.card X = 4 * intersectionNumber A 1 1 1 + 3 := by
  have hrow := hA.sum_intersectionNumber_right 1 1
  rw [Fin.sum_univ_three, hA.intersectionNumber_i₀_right,
    intersectionNumber_one_two_one_eq_one_one_one hA hns] at hrow
  simp only [↓reduceIte] at hrow
  have hcard := card_eq_two_mul_valency_add_one hA hns
  omega

/-- Every non-symmetric class-2 association scheme has order $m \equiv 3 \pmod 4$. -/
theorem card_mod_four_of_not_isSymm (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) : Fintype.card X % 4 = 3 := by
  rw [card_eq_four_mul_intersectionNumber_add_three hA hns]; omega

/-- Every non-symmetric class-2 association scheme has at least $3$ points. -/
theorem three_le_card_of_not_isSymm (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) : 3 ≤ Fintype.card X := by
  have h := card_eq_four_mul_intersectionNumber_add_three hA hns; omega

private lemma intersectionNumber_one_two_two_eq_one_one_one (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    intersectionNumber A 1 2 2 = intersectionNumber A 1 1 1 := by
  have hcomm := isCommAssociationScheme_fin_three hA
  have hrec := hA.valency_mul_intersectionNumber_left 1 2 2
  rw [transposeIndex_two_of_not_isSymm hA hns, valency_one_eq_two_of_not_isSymm hA hns,
    hcomm.intersectionNumber_comm 2 1 1] at hrec
  exact (Nat.eq_of_mul_eq_mul_left (hA.valency_pos 2) hrec).trans
    (intersectionNumber_one_two_one_eq_one_one_one hA hns)

private lemma intersectionNumber_one_one_two_eq_add_one (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    intersectionNumber A 1 1 2 = intersectionNumber A 1 1 1 + 1 := by
  have hrow := hA.sum_intersectionNumber_right 1 2
  rw [Fin.sum_univ_three, hA.intersectionNumber_i₀_right,
    intersectionNumber_one_two_two_eq_one_one_one hA hns] at hrow
  simp only [Fin.reduceEq, ↓reduceIte, zero_add] at hrow
  have hrow1 := hA.sum_intersectionNumber_right 1 1
  rw [Fin.sum_univ_three, hA.intersectionNumber_i₀_right,
    intersectionNumber_one_two_one_eq_one_one_one hA hns] at hrow1
  simp only [↓reduceIte] at hrow1
  omega

private lemma intersectionNumber_two_two_one_eq_add_one (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    intersectionNumber A 2 2 1 = intersectionNumber A 1 1 1 + 1 := by
  have hrec := hA.valency_mul_intersectionNumber_left 2 2 1
  rw [transposeIndex_two_of_not_isSymm hA hns, valency_one_eq_two_of_not_isSymm hA hns] at hrec
  exact (Nat.eq_of_mul_eq_mul_left (hA.valency_pos 2) hrec).trans
    (intersectionNumber_one_one_two_eq_add_one hA hns)

private lemma intersectionNumber_two_two_two_eq_one_one_one (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    intersectionNumber A 2 2 2 = intersectionNumber A 1 1 1 := by
  have hrow := hA.sum_intersectionNumber_right 2 2
  rw [Fin.sum_univ_three, hA.intersectionNumber_i₀_right,
    ← valency_one_eq_two_of_not_isSymm hA hns] at hrow
  simp only [↓reduceIte] at hrow
  have hcomm := isCommAssociationScheme_fin_three hA
  rw [hcomm.intersectionNumber_comm 2 1 2,
    intersectionNumber_one_two_two_eq_one_one_one hA hns] at hrow
  have hrow1 := hA.sum_intersectionNumber_right 1 1
  rw [Fin.sum_univ_three, hA.intersectionNumber_i₀_right,
    intersectionNumber_one_two_one_eq_one_one_one hA hns] at hrow1
  simp only [↓reduceIte] at hrow1
  omega

/-- Equation `\eqref{eq:103}`: in any non-symmetric class-2 association scheme on $m$ points,
$A_1^2 = \frac{m-3}{4} A_1 + \frac{m+1}{4} A_2$. -/
theorem adj_one_sq_of_not_isSymm (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    A 1 * A 1 =
      (((Fintype.card X : ℂ) - 3) / 4) • A 1 + (((Fintype.card X : ℂ) + 1) / 4) • A 2 := by
  rw [hA.mul_eq_sum_intersectionNumber 1 1, Fin.sum_univ_three, hA.intersectionNumber_i₀_upper,
    transposeIndex_one_of_not_isSymm hA hns]
  simp only [Fin.reduceEq, ↓reduceIte, Nat.cast_zero, zero_smul, zero_add,
    intersectionNumber_one_one_two_eq_add_one hA hns]
  have hm : (Fintype.card X : ℂ) = 4 * (intersectionNumber A 1 1 1 : ℂ) + 3 := by
    exact_mod_cast card_eq_four_mul_intersectionNumber_add_three hA hns
  congr 1
  · congr 1; rw [hm]; ring
  · congr 1; rw [Nat.cast_add, Nat.cast_one, hm]; ring

/-- Equation `\eqref{eq:104}`: in any non-symmetric class-2 association scheme on $m$ points,
$A_2^2 = \frac{m+1}{4} A_1 + \frac{m-3}{4} A_2$. -/
theorem adj_two_sq_of_not_isSymm (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    A 2 * A 2 =
      (((Fintype.card X : ℂ) + 1) / 4) • A 1 + (((Fintype.card X : ℂ) - 3) / 4) • A 2 := by
  rw [hA.mul_eq_sum_intersectionNumber 2 2, Fin.sum_univ_three, hA.intersectionNumber_i₀_upper,
    transposeIndex_two_of_not_isSymm hA hns]
  simp only [Fin.reduceEq, ↓reduceIte, Nat.cast_zero, zero_smul, zero_add,
    intersectionNumber_two_two_one_eq_add_one hA hns,
    intersectionNumber_two_two_two_eq_one_one_one hA hns]
  have hm : (Fintype.card X : ℂ) = 4 * (intersectionNumber A 1 1 1 : ℂ) + 3 := by
    exact_mod_cast card_eq_four_mul_intersectionNumber_add_three hA hns
  congr 1
  · congr 1; rw [Nat.cast_add, Nat.cast_one, hm]; ring
  · congr 1; rw [hm]; ring

/-- Equation `\eqref{eq:105}`: in any non-symmetric class-2 association scheme on $m$ points,
$A_1 A_2 = \frac{m-1}{2} A_0 + \frac{m-3}{4} (A_1 + A_2)$. -/
theorem adj_one_mul_two_of_not_isSymm (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    A 1 * A 2 =
      (((Fintype.card X : ℂ) - 1) / 2) • A 0 +
        (((Fintype.card X : ℂ) - 3) / 4) • (A 1 + A 2) := by
  rw [hA.mul_eq_sum_intersectionNumber 1 2, Fin.sum_univ_three, hA.intersectionNumber_i₀_upper,
    transposeIndex_one_of_not_isSymm hA hns, intersectionNumber_one_two_one_eq_one_one_one hA hns,
    intersectionNumber_one_two_two_eq_one_one_one hA hns]
  simp only [↓reduceIte, add_assoc]
  have hm : (Fintype.card X : ℂ) = 4 * (intersectionNumber A 1 1 1 : ℂ) + 3 := by
    exact_mod_cast card_eq_four_mul_intersectionNumber_add_three hA hns
  have hk : (valency A 1 : ℂ) = ((Fintype.card X : ℂ) - 1) / 2 := valency_one_cast_eq hA hns
  rw [hk, show (intersectionNumber A 1 1 1 : ℂ) = ((Fintype.card X : ℂ) - 3) / 4 by rw [hm]; ring,
    smul_add]

/-- Commuted product $A_2 A_1 = \frac{m-1}{2} A_0 + \frac{m-3}{4} (A_1 + A_2)$ in a non-symmetric
class-2 association scheme. -/
theorem adj_two_mul_one_of_not_isSymm (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    A 2 * A 1 =
      (((Fintype.card X : ℂ) - 1) / 2) • A 0 +
        (((Fintype.card X : ℂ) - 3) / 4) • (A 1 + A 2) := by
  rw [← (isCommAssociationScheme_fin_three hA).mul_comm 1 2, adj_one_mul_two_of_not_isSymm hA hns]

/-- Equation `\eqref{eq:78-2}`: $A_1^2 + A_2^2 = \frac{m-1}{2} (A_1 + A_2)$. -/
theorem adj_one_sq_add_two_sq_of_not_isSymm (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    A 1 * A 1 + A 2 * A 2 = (((Fintype.card X : ℂ) - 1) / 2) • (A 1 + A 2) := by
  rw [adj_one_sq_of_not_isSymm hA hns, adj_two_sq_of_not_isSymm hA hns]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Equation `\eqref{eq:78-3}`: $J + 2 A_1 A_2 = m A_0 + \frac{m-1}{2} (A_1 + A_2)$. -/
theorem allOnes_add_two_mul_adj_one_mul_two_of_not_isSymm (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    allOnes X ℂ + (2 : ℂ) • (A 1 * A 2) =
      (Fintype.card X : ℂ) • A 0 + (((Fintype.card X : ℂ) - 1) / 2) • (A 1 + A 2) := by
  have hsum : allOnes X ℂ = A 0 + A 1 + A 2 := by
    simpa [Fin.sum_univ_three, add_assoc] using hA.sum_eq_allOnes.symm
  rw [hsum, adj_one_mul_two_of_not_isSymm hA hns]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Any non-symmetric association scheme of class $2$ on $m$ points admits a primitive idempotent
basis `(E₀, E₁, E₂)` with first eigenmatrix `\eqref{eq:nonsymm}` and multiplicities
$m_1 = m_2 = (m - 1)/2$. -/
theorem exists_primitiveIdempotentBasis_nonsymmClassTwo
    (hA : IsAssociationScheme (0 : Fin 3) A) (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    ∃ E : Fin 3 → Matrix X X ℂ,
      hA.IsPrimitiveIdempotentBasis 0 E ∧
      firstEigenmatrix A E = nonsymmClassTwoEigenmatrix (Fintype.card X) ∧
      AssociationScheme.multiplicity (E 1) = (Fintype.card X - 1) / 2 ∧
      AssociationScheme.multiplicity (E 2) = (Fintype.card X - 1) / 2 := by
  have hcomm := isCommAssociationScheme_fin_three hA
  have hm3 : 3 ≤ Fintype.card X := three_le_card_of_not_isSymm hA hns
  have hm_pos : (0 : ℝ) < Fintype.card X := by positivity
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  let M := nonsymmClassTwoEigenmatrix (Fintype.card X)
  have hrow_inj : Function.Injective fun k : Fin 3 ↦ fun i : Fin 3 ↦ M k i := by
    have him₀ : (M 0 1).im = 0 := by simp [M]
    have him₁ : (M 1 1).im = Real.sqrt (Fintype.card X) / 2 := by simp [M]
    have him₂ : (M 2 1).im = -(Real.sqrt (Fintype.card X) / 2) := by simp [M, neg_div]
    have hrt_pos : 0 < Real.sqrt (Fintype.card X) := Real.sqrt_pos.mpr hm_pos
    intro k₁ k₂ h
    have h1 := congrArg Complex.im (congr_fun h 1)
    rcases hfin3 k₁ with rfl | rfl | rfl <;> rcases hfin3 k₂ with rfl | rfl | rfl
    · rfl
    · exfalso; rw [him₀, him₁] at h1; linarith
    · exfalso; rw [him₀, him₂] at h1; linarith
    · exfalso; rw [him₁, him₀] at h1; linarith
    · rfl
    · exfalso; rw [him₁, him₂] at h1; linarith
    · exfalso; rw [him₂, him₀] at h1; linarith
    · exfalso; rw [him₂, him₁] at h1; linarith
    · rfl
  have hk_val : (valency A 1 : ℂ) = ((Fintype.card X : ℂ) - 1) / 2 := valency_one_cast_eq hA hns
  have hk₀ : ∀ i : Fin 3, M 0 i = (valency A i : ℂ) := fun i ↦ by
    rcases hfin3 i with rfl | rfl | rfl
    · simp [M, hA.valency_i₀]
    · simp [M, hk_val]
    · simp [M, ← valency_one_eq_two_of_not_isSymm hA hns, hk_val]
  have hp111 : (intersectionNumber A 1 1 1 : ℂ) = ((Fintype.card X : ℂ) - 3) / 4 := by
    have hm : (Fintype.card X : ℂ) = 4 * (intersectionNumber A 1 1 1 : ℂ) + 3 := by
      exact_mod_cast card_eq_four_mul_intersectionNumber_add_three hA hns
    rw [hm]; ring
  have hsq_rt : (Real.sqrt (Fintype.card X) : ℂ) ^ 2 = (Fintype.card X : ℂ) := by
    exact_mod_cast Real.sq_sqrt hm_pos.le
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hp010 : (intersectionNumber A 1 0 0 : ℂ) = 0 := by simp [hA.intersectionNumber_i₀_right]
  have hp020 : (intersectionNumber A 2 0 0 : ℂ) = 0 := by simp [hA.intersectionNumber_i₀_right]
  have hp011 : (intersectionNumber A 1 0 1 : ℂ) = 1 := by simp [hA.intersectionNumber_i₀_right]
  have hp021 : (intersectionNumber A 2 0 1 : ℂ) = 0 := by simp [hA.intersectionNumber_i₀_right]
  have hp012 : (intersectionNumber A 1 0 2 : ℂ) = 0 := by simp [hA.intersectionNumber_i₀_right]
  have hp022 : (intersectionNumber A 2 0 2 : ℂ) = 1 := by simp [hA.intersectionNumber_i₀_right]
  have hp110 : (intersectionNumber A 1 1 0 : ℂ) = 0 := by
    simp [hA.intersectionNumber_i₀_upper, transposeIndex_one_of_not_isSymm hA hns]
  have hp120 : (intersectionNumber A 1 2 0 : ℂ) = ((Fintype.card X : ℂ) - 1) / 2 := by
    simp [hA.intersectionNumber_i₀_upper, transposeIndex_one_of_not_isSymm hA hns, hk_val]
  have hp210 : (intersectionNumber A 2 1 0 : ℂ) = ((Fintype.card X : ℂ) - 1) / 2 := by
    rw [hcomm.intersectionNumber_comm 2 1 0, hp120]
  have hp220 : (intersectionNumber A 2 2 0 : ℂ) = 0 := by
    simp [hA.intersectionNumber_i₀_upper, transposeIndex_two_of_not_isSymm hA hns]
  have hp112 : (intersectionNumber A 1 1 2 : ℂ) = ((Fintype.card X : ℂ) + 1) / 4 := by
    rw [intersectionNumber_one_one_two_eq_add_one hA hns, Nat.cast_add, Nat.cast_one, hp111]; ring
  have hp121 : (intersectionNumber A 1 2 1 : ℂ) = ((Fintype.card X : ℂ) - 3) / 4 := by
    rw [intersectionNumber_one_two_one_eq_one_one_one hA hns, hp111]
  have hp211 : (intersectionNumber A 2 1 1 : ℂ) = ((Fintype.card X : ℂ) - 3) / 4 := by
    rw [hcomm.intersectionNumber_comm 2 1 1, hp121]
  have hp122 : (intersectionNumber A 1 2 2 : ℂ) = ((Fintype.card X : ℂ) - 3) / 4 := by
    rw [intersectionNumber_one_two_two_eq_one_one_one hA hns, hp111]
  have hp212 : (intersectionNumber A 2 1 2 : ℂ) = ((Fintype.card X : ℂ) - 3) / 4 := by
    rw [hcomm.intersectionNumber_comm 2 1 2, hp122]
  have hp221 : (intersectionNumber A 2 2 1 : ℂ) = ((Fintype.card X : ℂ) + 1) / 4 := by
    rw [intersectionNumber_two_two_one_eq_add_one hA hns, Nat.cast_add, Nat.cast_one, hp111]; ring
  have hp222 : (intersectionNumber A 2 2 2 : ℂ) = ((Fintype.card X : ℂ) - 3) / 4 := by
    rw [intersectionNumber_two_two_two_eq_one_one_one hA hns, hp111]
  have hmul : ∀ i : Fin 3,
      M * intersectionMatrix A i = Matrix.diagonal (fun k ↦ M k i) * M := fun i ↦ by
    ext k r
    rw [Matrix.mul_apply, Matrix.diagonal_mul, Fin.sum_univ_three]
    simp only [intersectionMatrix_apply]
    rcases hfin3 i with rfl | rfl | rfl
    · rw [hA.intersectionNumber_i₀_left r 0, hA.intersectionNumber_i₀_left r 1,
        hA.intersectionNumber_i₀_left r 2]
      rcases hfin3 r with rfl | rfl | rfl <;> rcases hfin3 k with rfl | rfl | rfl <;> simp [M]
    · rcases hfin3 k with rfl | rfl | rfl <;> rcases hfin3 r with rfl | rfl | rfl
      all_goals dsimp only [M]
      all_goals simp only [nonsymmClassTwoEigenmatrix_i₀, nonsymmClassTwoEigenmatrix_zero_one,
        nonsymmClassTwoEigenmatrix_zero_two, nonsymmClassTwoEigenmatrix_one_one,
        nonsymmClassTwoEigenmatrix_one_two, nonsymmClassTwoEigenmatrix_two_one,
        nonsymmClassTwoEigenmatrix_two_two, hp010, hp011, hp012, hp110, hp111, hp112,
        hp120, hp121, hp122]
      all_goals ring_nf
      all_goals simp only [hI2, hsq_rt]
      all_goals ring
    · rcases hfin3 k with rfl | rfl | rfl <;> rcases hfin3 r with rfl | rfl | rfl
      all_goals dsimp only [M]
      all_goals simp only [nonsymmClassTwoEigenmatrix_i₀, nonsymmClassTwoEigenmatrix_zero_one,
        nonsymmClassTwoEigenmatrix_zero_two, nonsymmClassTwoEigenmatrix_one_one,
        nonsymmClassTwoEigenmatrix_one_two, nonsymmClassTwoEigenmatrix_two_one,
        nonsymmClassTwoEigenmatrix_two_two, hp020, hp021, hp022, hp210, hp211, hp212,
        hp220, hp221, hp222]
      all_goals ring_nf
      all_goals simp only [hI2, hsq_rt]
      all_goals ring
  obtain ⟨E, hE, hP⟩ := hcomm.exists_primitiveIdempotentBasis_of_mul_intersectionMatrix
    rfl 0 M hrow_inj (fun k ↦ by simp [M]) hk₀ hmul
  have hm_norm1 : ‖(-1 + Complex.I * (Real.sqrt (Fintype.card X) : ℂ)) / 2‖ ^ 2 =
      ((Fintype.card X : ℝ) + 1) / 4 := by
    rw [Complex.sq_norm, Complex.normSq_div, Complex.normSq_add]
    simp only [Complex.normSq_neg, Complex.normSq_one, Complex.normSq_mul, Complex.normSq_I,
      one_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hm_pos.le, Complex.normSq_ofNat]
    have hre : ((-1 : ℂ) * (starRingEnd ℂ) (Complex.I * (Real.sqrt (Fintype.card X) : ℂ))).re =
        0 := by simp
    rw [hre]; ring
  have hm_norm2 : ‖(-1 - Complex.I * (Real.sqrt (Fintype.card X) : ℂ)) / 2‖ ^ 2 =
      ((Fintype.card X : ℝ) + 1) / 4 := by
    rw [sub_eq_add_neg, Complex.sq_norm, Complex.normSq_div, Complex.normSq_add]
    simp only [Complex.normSq_neg, Complex.normSq_one, Complex.normSq_mul, Complex.normSq_I,
      one_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hm_pos.le, Complex.normSq_ofNat]
    have hre : ((-1 : ℂ) * (starRingEnd ℂ) (-(Complex.I * (Real.sqrt (Fintype.card X) : ℂ)))).re =
        0 := by simp
    rw [hre]; ring
  have hk_real : (valency A 1 : ℝ) = ((Fintype.card X : ℝ) - 1) / 2 := by
    have hc : (Fintype.card X : ℝ) = 2 * (valency A 1 : ℝ) + 1 := by
      exact_mod_cast card_eq_two_mul_valency_add_one hA hns
    rw [hc]; ring
  have hm3_real : (3 : ℝ) ≤ Fintype.card X := by exact_mod_cast hm3
  have hk_ne : ((Fintype.card X : ℝ) - 1) / 2 ≠ 0 := by linarith
  have hm1_ne : (Fintype.card X : ℝ) - 1 ≠ 0 := by linarith
  have hm1 : AssociationScheme.multiplicity (E 1) = (Fintype.card X - 1) / 2 := by
    have hb := hE.biggs_multiplicity 1
    rw [Fin.sum_univ_three, hP] at hb
    dsimp only [M] at hb
    rw [hA.valency_i₀, ← valency_one_eq_two_of_not_isSymm hA hns, hk_real, Nat.cast_one,
      inv_one, one_mul, nonsymmClassTwoEigenmatrix_i₀, norm_one, one_pow,
      nonsymmClassTwoEigenmatrix_one_one, nonsymmClassTwoEigenmatrix_one_two,
      hm_norm1, hm_norm2] at hb
    have hden : 1 + (((Fintype.card X : ℝ) - 1) / 2)⁻¹ * (((Fintype.card X : ℝ) + 1) / 4) +
        (((Fintype.card X : ℝ) - 1) / 2)⁻¹ * (((Fintype.card X : ℝ) + 1) / 4) =
        2 * (Fintype.card X : ℝ) / ((Fintype.card X : ℝ) - 1) := by
      rw [inv_div]; field_simp [hm1_ne]; ring
    rw [hden] at hb
    have hm1_real : (AssociationScheme.multiplicity (E 1) : ℝ) = (valency A 1 : ℝ) := by
      rw [hb, hk_real]; field_simp [hm_pos.ne', hk_ne]
    have hcard := card_eq_two_mul_valency_add_one hA hns
    have : AssociationScheme.multiplicity (E 1) = valency A 1 := Nat.cast_injective hm1_real
    omega
  have hm2 : AssociationScheme.multiplicity (E 2) = (Fintype.card X - 1) / 2 := by
    have hsum := hE.sum_multiplicity
    rw [Fin.sum_univ_three, hE.multiplicity_j₀, hm1] at hsum
    have hcard := card_eq_two_mul_valency_add_one hA hns
    omega
  exact ⟨E, hE, hP, hm1, hm2⟩

end ClassTwoIdentities
end NonSymmClassTwo

end Papers.arxiv_2109_14810
