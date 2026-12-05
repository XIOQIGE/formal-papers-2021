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

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2109_14810.TaylorAnalogue

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Taylor-Analogue Eigenmatrices, Sharp Characterization, and Concrete Witnesses

Section 1 (`\eqref{taylor}`, lines 147--157) and Section 4 (lines 450--451, 460--463) of Ikuta and
Munemasa, *Extended double covers of non-symmetric association schemes of class $2$*,
`arXiv:2109.14810v2` (manuscript dated February 18, 2022), building on
`Papers.«arxiv-2109.14810».TaylorAnalogue`.

## Main declarations

* `Papers.«arxiv-2109.14810».taylorLiteralEigenmatrix`: the first eigenmatrix `\eqref{taylor}`.
* `Papers.«arxiv-2109.14810».taylorThetaPlus`, `Papers.«arxiv-2109.14810».taylorThetaMinus`,
  `Papers.«arxiv-2109.14810».taylorGeneralEigenmatrix`: the exact middle eigenvalues
  $\theta_{\pm}$ (roots of $t^2 - (k_1 - k_2)t - m = 0$) and first eigenmatrix of `taylorAdj A`.
* `Papers.«arxiv-2109.14810».exists_primitiveIdempotentBasis_taylorAdj`: exact first eigenmatrix
  theorem for `taylorAdj A`.
* `Papers.«arxiv-2109.14810».not_exists_perm_firstEigenmatrix_eq_taylorLiteral_of_valency_ne`,
  `Papers.«arxiv-2109.14810».exists_primitiveIdempotentBasis_eq_taylorLiteralEigenmatrix_iff`:
  sharp equivalence proving `\eqref{taylor}` holds iff $k_1 = k_2$, and refuting `\eqref{taylor}`
  across every primitive idempotent basis and every row/column permutation whenever $k_1 \ne k_2$.
* `Papers.«arxiv-2109.14810».cycleFiveAdj`,
  `Papers.«arxiv-2109.14810».exists_taylorGraph_cycleFive`:
  positive realization on $12$ vertices from the $5$-cycle ($m = 5$, $k_1 = k_2 = 2$, $\mu = 1$).
* `Papers.«arxiv-2109.14810».kneserSixTwoAdj`,
  `Papers.«arxiv-2109.14810».isSymmAssociationScheme_kneserSixTwoAdj`,
  `Papers.«arxiv-2109.14810».not_exists_perm_firstEigenmatrix_eq_taylorLiteral_kneserSixTwo`:
  standing-hypothesis disproof of `\eqref{taylor}` via $\mathrm{KG}(6, 2) = \overline{T(6)}$
  ($m = 15$, $k_1 = 6 = 2\mu$, $k_2 = 8$).

## Source correspondence

* Section 1 `\eqref{taylor}` & Section 4 (`main.tex:148-157, 427-451, 460-463`):
  * Literal `\eqref{taylor}`: `taylorLiteralEigenmatrix`.
  * Repaired eigenmatrix and iff characterization: `taylorThetaPlus`, `taylorThetaMinus`,
    `taylorGeneralEigenmatrix`, `exists_primitiveIdempotentBasis_taylorAdj`,
    `exists_primitiveIdempotentBasis_eq_taylorLiteralEigenmatrix_iff`.
  * Refutation and concrete witnesses:
    `not_exists_perm_firstEigenmatrix_eq_taylorLiteral_of_valency_ne`,
    `exists_taylorGraph_cycleFive`,
    `not_exists_perm_firstEigenmatrix_eq_taylorLiteral_kneserSixTwo`.
-/

public section

namespace Papers.arxiv_2109_14810

open scoped Matrix
open AssociationScheme

/-! ### Exact First Eigenmatrix vs. `\eqref{taylor}` (`main.tex:148-157, 450-451`) -/

section TaylorEigenmatrixAnalysis

private lemma fin_three_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
private lemma fin_four_cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

/-- The literal first eigenmatrix `\eqref{taylor}` (`main.tex:150-157`) with second and third rows
having eigenvalues $\pm\sqrt{m}$. -/
@[expose] noncomputable def taylorLiteralEigenmatrix (m : ℕ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun j i ↦
    if j = 0 then
      if i = 0 ∨ i = 3 then 1 else (m : ℂ)
    else if j = 1 then
      if i = 0 then 1 else if i = 1 then (Real.sqrt m : ℂ)
      else if i = 2 then -(Real.sqrt m : ℂ) else -1
    else if j = 2 then
      if i = 0 then 1 else if i = 1 then -(Real.sqrt m : ℂ)
      else if i = 2 then (Real.sqrt m : ℂ) else -1
    else
      if i = 0 ∨ i = 3 then 1 else -1

/-- Definitional unfolding of `taylorLiteralEigenmatrix`. -/
lemma taylorLiteralEigenmatrix_def (m : ℕ) :
    taylorLiteralEigenmatrix m = Matrix.of fun j i ↦
      if j = 0 then
        if i = 0 ∨ i = 3 then 1 else (m : ℂ)
      else if j = 1 then
        if i = 0 then 1 else if i = 1 then (Real.sqrt m : ℂ)
        else if i = 2 then -(Real.sqrt m : ℂ) else -1
      else if j = 2 then
        if i = 0 then 1 else if i = 1 then -(Real.sqrt m : ℂ)
        else if i = 2 then (Real.sqrt m : ℂ) else -1
      else
        if i = 0 ∨ i = 3 then 1 else -1 := rfl

@[simp, grind =] lemma taylorLiteralEigenmatrix_apply (m : ℕ) (j i : Fin 4) :
    taylorLiteralEigenmatrix m j i =
      if j = 0 then
        if i = 0 ∨ i = 3 then 1 else (m : ℂ)
      else if j = 1 then
        if i = 0 then 1 else if i = 1 then (Real.sqrt m : ℂ)
        else if i = 2 then -(Real.sqrt m : ℂ) else -1
      else if j = 2 then
        if i = 0 then 1 else if i = 1 then -(Real.sqrt m : ℂ)
        else if i = 2 then (Real.sqrt m : ℂ) else -1
      else
        if i = 0 ∨ i = 3 then 1 else -1 := rfl

/-- The positive middle eigenvalue $\theta_+ = \frac{(k_1 - k_2) + \sqrt{(k_1 - k_2)^2 + 4m}}{2}$
of `taylorAdj A 1` on the asymmetric eigenspaces. -/
@[expose] noncomputable def taylorThetaPlus (m k₁ k₂ : ℕ) : ℝ :=
  (((k₁ : ℝ) - k₂) + Real.sqrt (((k₁ : ℝ) - k₂) ^ 2 + 4 * m)) / 2

/-- The negative middle eigenvalue $\theta_- = \frac{(k_1 - k_2) - \sqrt{(k_1 - k_2)^2 + 4m}}{2}$
of `taylorAdj A 1`. -/
@[expose] noncomputable def taylorThetaMinus (m k₁ k₂ : ℕ) : ℝ :=
  (((k₁ : ℝ) - k₂) - Real.sqrt (((k₁ : ℝ) - k₂) ^ 2 + 4 * m)) / 2

/-- Exact first eigenmatrix of `taylorAdj A` with middle eigenvalues `taylorThetaPlus m k₁ k₂` and
`taylorThetaMinus m k₁ k₂`. Coincides with `taylorLiteralEigenmatrix m` iff `k₁ = k₂`. -/
@[expose] noncomputable def taylorGeneralEigenmatrix (m k₁ k₂ : ℕ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun j i ↦
    if j = 0 then
      if i = 0 ∨ i = 3 then 1 else (m : ℂ)
    else if j = 1 then
      if i = 0 then 1 else if i = 1 then (taylorThetaPlus m k₁ k₂ : ℂ)
      else if i = 2 then -(taylorThetaPlus m k₁ k₂ : ℂ) else -1
    else if j = 2 then
      if i = 0 then 1 else if i = 1 then (taylorThetaMinus m k₁ k₂ : ℂ)
      else if i = 2 then -(taylorThetaMinus m k₁ k₂ : ℂ) else -1
    else
      if i = 0 ∨ i = 3 then 1 else -1

/-- Definitional unfolding of `taylorGeneralEigenmatrix`. -/
lemma taylorGeneralEigenmatrix_def (m k₁ k₂ : ℕ) :
    taylorGeneralEigenmatrix m k₁ k₂ = Matrix.of fun j i ↦
      if j = 0 then
        if i = 0 ∨ i = 3 then 1 else (m : ℂ)
      else if j = 1 then
        if i = 0 then 1 else if i = 1 then (taylorThetaPlus m k₁ k₂ : ℂ)
        else if i = 2 then -(taylorThetaPlus m k₁ k₂ : ℂ) else -1
      else if j = 2 then
        if i = 0 then 1 else if i = 1 then (taylorThetaMinus m k₁ k₂ : ℂ)
        else if i = 2 then -(taylorThetaMinus m k₁ k₂ : ℂ) else -1
      else
        if i = 0 ∨ i = 3 then 1 else -1 := rfl

@[simp, grind =] lemma taylorGeneralEigenmatrix_apply (m k₁ k₂ : ℕ) (j i : Fin 4) :
    taylorGeneralEigenmatrix m k₁ k₂ j i =
      if j = 0 then
        if i = 0 ∨ i = 3 then 1 else (m : ℂ)
      else if j = 1 then
        if i = 0 then 1 else if i = 1 then (taylorThetaPlus m k₁ k₂ : ℂ)
        else if i = 2 then -(taylorThetaPlus m k₁ k₂ : ℂ) else -1
      else if j = 2 then
        if i = 0 then 1 else if i = 1 then (taylorThetaMinus m k₁ k₂ : ℂ)
        else if i = 2 then -(taylorThetaMinus m k₁ k₂ : ℂ) else -1
      else
        if i = 0 ∨ i = 3 then 1 else -1 := rfl

private lemma taylorThetaPlus_sq (m k₁ k₂ : ℕ) :
    (taylorThetaPlus m k₁ k₂) ^ 2 - ((k₁ : ℝ) - k₂) * taylorThetaPlus m k₁ k₂ - m = 0 := by
  have hd : 0 ≤ ((k₁ : ℝ) - k₂) ^ 2 + 4 * m := by positivity
  have hsq : (Real.sqrt (((k₁ : ℝ) - k₂) ^ 2 + 4 * m)) ^ 2 = ((k₁ : ℝ) - k₂) ^ 2 + 4 * m :=
    Real.sq_sqrt hd
  dsimp only [taylorThetaPlus]
  linear_combination hsq / 4

private lemma taylorThetaMinus_sq (m k₁ k₂ : ℕ) :
    (taylorThetaMinus m k₁ k₂) ^ 2 - ((k₁ : ℝ) - k₂) * taylorThetaMinus m k₁ k₂ - m = 0 := by
  have hd : 0 ≤ ((k₁ : ℝ) - k₂) ^ 2 + 4 * m := by positivity
  have hsq : (Real.sqrt (((k₁ : ℝ) - k₂) ^ 2 + 4 * m)) ^ 2 = ((k₁ : ℝ) - k₂) ^ 2 + 4 * m :=
    Real.sq_sqrt hd
  dsimp only [taylorThetaMinus]
  linear_combination hsq / 4

private lemma taylorThetaPlus_ne_taylorThetaMinus {m k₁ k₂ : ℕ} (hm : 0 < m) :
    taylorThetaPlus m k₁ k₂ ≠ taylorThetaMinus m k₁ k₂ := by
  have hd : 0 < ((k₁ : ℝ) - k₂) ^ 2 + 4 * m := by positivity
  have hs : 0 < Real.sqrt (((k₁ : ℝ) - k₂) ^ 2 + 4 * m) := Real.sqrt_pos.mpr hd
  dsimp only [taylorThetaPlus, taylorThetaMinus]
  linarith

private lemma taylorThetaPlus_eq_sqrt_of_eq (m k : ℕ) :
    taylorThetaPlus m k k = Real.sqrt m := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  dsimp only [taylorThetaPlus]
  rw [sub_self, zero_pow (by decide), zero_add, zero_add]
  have h4 : (4 : ℝ) * m = 2 ^ 2 * m := by ring
  rw [h4, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

private lemma taylorThetaMinus_eq_neg_sqrt_of_eq (m k : ℕ) :
    taylorThetaMinus m k k = -Real.sqrt m := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  dsimp only [taylorThetaMinus]
  rw [sub_self, zero_pow (by decide), zero_add, zero_sub]
  have h4 : (4 : ℝ) * m = 2 ^ 2 * m := by ring
  rw [h4, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

/-- When `k₁ = k₂`, `taylorGeneralEigenmatrix m k₁ k₂` equals `taylorLiteralEigenmatrix m`
(`\eqref{taylor}`). -/
lemma taylorGeneralEigenmatrix_eq_taylorLiteralEigenmatrix {m k₁ k₂ : ℕ} (hk : k₁ = k₂) :
    taylorGeneralEigenmatrix m k₁ k₂ = taylorLiteralEigenmatrix m := by
  subst hk
  ext j i
  rcases fin_four_cases j with rfl | rfl | rfl | rfl <;>
    rcases fin_four_cases i with rfl | rfl | rfl | rfl <;>
    simp [taylorThetaPlus_eq_sqrt_of_eq, taylorThetaMinus_eq_neg_sqrt_of_eq]

private lemma taylorGeneralEigenmatrix_mul_intersectionMatrix_one
    {X : Type*} [Fintype X] [DecidableEq X] {A : Fin 3 → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) :
    let M := taylorGeneralEigenmatrix (Fintype.card X) (valency A 1) (valency A 2)
    M * intersectionMatrix (taylorAdj A) 1 = Matrix.diagonal (fun k ↦ M k 1) * M := by
  intro M
  have hm_sum : (Fintype.card X : ℂ) = 1 + (valency A 1 : ℂ) + (valency A 2 : ℂ) := by
    exact_mod_cast (valency_one_add_two_of_isSymm hsym.1).symm
  have hp_sq : ((taylorThetaPlus (Fintype.card X) (valency A 1) (valency A 2) : ℂ)) ^ 2 =
      ((valency A 1 : ℂ) - (valency A 2 : ℂ)) *
        (taylorThetaPlus (Fintype.card X) (valency A 1) (valency A 2) : ℂ) +
        (Fintype.card X : ℂ) := by
    have h := congr_arg Complex.ofReal
      (taylorThetaPlus_sq (Fintype.card X) (valency A 1) (valency A 2))
    push_cast at h
    linear_combination h
  have hm_sq : ((taylorThetaMinus (Fintype.card X) (valency A 1) (valency A 2) : ℂ)) ^ 2 =
      ((valency A 1 : ℂ) - (valency A 2 : ℂ)) *
        (taylorThetaMinus (Fintype.card X) (valency A 1) (valency A 2) : ℂ) +
        (Fintype.card X : ℂ) := by
    have h := congr_arg Complex.ofReal
      (taylorThetaMinus_sq (Fintype.card X) (valency A 1) (valency A 2))
    push_cast at h
    linear_combination h
  ext k r
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Fin.sum_univ_four]
  simp_rw [intersectionMatrix_apply, intersectionNumber_taylorAdj_cast hsym hk2μ]
  rcases fin_four_cases k with rfl | rfl | rfl | rfl <;>
    rcases fin_four_cases r with rfl | rfl | rfl | rfl <;>
    simp only [M, taylorCoeff_def, taylorGeneralEigenmatrix_apply, Fin.isValue, Fin.reduceEq,
      one_ne_zero, or_false, or_true, ↓reduceIte, mul_zero, add_zero, zero_add]
  all_goals ring_nf
  all_goals try rw [hp_sq]
  all_goals try rw [hm_sq]
  all_goals rw [hm_sum]
  all_goals first | done | ring

private lemma taylorGeneralEigenmatrix_mul_intersectionMatrix_two
    {X : Type*} [Fintype X] [DecidableEq X] {A : Fin 3 → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) :
    let M := taylorGeneralEigenmatrix (Fintype.card X) (valency A 1) (valency A 2)
    M * intersectionMatrix (taylorAdj A) 2 = Matrix.diagonal (fun k ↦ M k 2) * M := by
  intro M
  have hm_sum : (Fintype.card X : ℂ) = 1 + (valency A 1 : ℂ) + (valency A 2 : ℂ) := by
    exact_mod_cast (valency_one_add_two_of_isSymm hsym.1).symm
  have hp_sq : ((taylorThetaPlus (Fintype.card X) (valency A 1) (valency A 2) : ℂ)) ^ 2 =
      ((valency A 1 : ℂ) - (valency A 2 : ℂ)) *
        (taylorThetaPlus (Fintype.card X) (valency A 1) (valency A 2) : ℂ) +
        (Fintype.card X : ℂ) := by
    have h := congr_arg Complex.ofReal
      (taylorThetaPlus_sq (Fintype.card X) (valency A 1) (valency A 2))
    push_cast at h
    linear_combination h
  have hm_sq : ((taylorThetaMinus (Fintype.card X) (valency A 1) (valency A 2) : ℂ)) ^ 2 =
      ((valency A 1 : ℂ) - (valency A 2 : ℂ)) *
        (taylorThetaMinus (Fintype.card X) (valency A 1) (valency A 2) : ℂ) +
        (Fintype.card X : ℂ) := by
    have h := congr_arg Complex.ofReal
      (taylorThetaMinus_sq (Fintype.card X) (valency A 1) (valency A 2))
    push_cast at h
    linear_combination h
  ext k r
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Fin.sum_univ_four]
  simp_rw [intersectionMatrix_apply, intersectionNumber_taylorAdj_cast hsym hk2μ]
  rcases fin_four_cases k with rfl | rfl | rfl | rfl <;>
    rcases fin_four_cases r with rfl | rfl | rfl | rfl <;>
    simp only [M, taylorCoeff_def, taylorGeneralEigenmatrix_apply, Fin.isValue, Fin.reduceEq,
      one_ne_zero, or_false, or_true, ↓reduceIte, mul_zero, add_zero, zero_add]
  all_goals ring_nf
  all_goals try rw [hp_sq]
  all_goals try rw [hm_sq]
  all_goals rw [hm_sum]
  all_goals first | done | ring

/-- Exact first eigenmatrix theorem for `taylorAdj A`: there exists a primitive idempotent basis
`E : Fin 4 → Matrix (EDCVertex X) (EDCVertex X) ℂ` whose first eigenmatrix is
`taylorGeneralEigenmatrix (Fintype.card X) (valency A 1) (valency A 2)`. -/
theorem exists_primitiveIdempotentBasis_taylorAdj {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) :
    ∃ E : Fin 4 → Matrix (EDCVertex X) (EDCVertex X) ℂ,
      (isSymmAssociationScheme_taylorAdj hsym hk2μ).1.IsPrimitiveIdempotentBasis 0 E ∧
      firstEigenmatrix (taylorAdj A) E =
        taylorGeneralEigenmatrix (Fintype.card X) (valency A 1) (valency A 2) := by
  have hT := isSymmAssociationScheme_taylorAdj hsym hk2μ
  have hm4 : 4 ≤ Fintype.card X := card_ge_four_of_k2mu hsym hk2μ
  let M := taylorGeneralEigenmatrix (Fintype.card X) (valency A 1) (valency A 2)
  refine hT.isCommAssociationScheme.exists_primitiveIdempotentBasis_of_mul_intersectionMatrix
    rfl 0 M ?_ ?_ ?_ ?_
  · intro j₁ j₂ heq
    have hm_ne : (Fintype.card X : ℂ) ≠ -1 := by
      intro h
      have hre := congr_arg Complex.re h
      simp only [Complex.natCast_re, Complex.neg_re, Complex.one_re] at hre
      have hm_r : (4 : ℝ) ≤ Fintype.card X := by exact_mod_cast hm4
      linarith
    have hθ_ne : taylorThetaPlus (Fintype.card X) (valency A 1) (valency A 2) ≠
        taylorThetaMinus (Fintype.card X) (valency A 1) (valency A 2) :=
      taylorThetaPlus_ne_taylorThetaMinus (by omega : 0 < Fintype.card X)
    rcases fin_four_cases j₁ with rfl | rfl | rfl | rfl <;>
      rcases fin_four_cases j₂ with rfl | rfl | rfl | rfl
    · rfl
    · have h := congr_fun heq 3; simp [M] at h; norm_num at h
    · have h := congr_fun heq 3; simp [M] at h; norm_num at h
    · exact absurd (by simpa [M] using congr_fun heq 1) hm_ne
    · have h := congr_fun heq 3; simp [M] at h; norm_num at h
    · rfl
    · exact absurd (by simpa [M] using congr_fun heq 1) hθ_ne
    · have h := congr_fun heq 3; simp [M] at h; norm_num at h
    · have h := congr_fun heq 3; simp [M] at h; norm_num at h
    · exact absurd (by simpa [M] using congr_fun heq 1) hθ_ne.symm
    · rfl
    · have h := congr_fun heq 3; simp [M] at h; norm_num at h
    · exact absurd (by simpa [M] using congr_fun heq 1) hm_ne.symm
    · have h := congr_fun heq 3; simp [M] at h; norm_num at h
    · have h := congr_fun heq 3; simp [M] at h; norm_num at h
    · rfl
  · intro k
    rcases fin_four_cases k with rfl | rfl | rfl | rfl <;> simp [M]
  · intro i
    rcases fin_four_cases i with rfl | rfl | rfl | rfl
    · simp [M, valency_taylorAdj_zero hsym hk2μ]
    · simp [M, valency_taylorAdj_one hsym hk2μ]
    · simp [M, valency_taylorAdj_two hsym hk2μ]
    · simp [M, valency_taylorAdj_three hsym hk2μ]
  · intro i
    rcases fin_four_cases i with rfl | rfl | rfl | rfl
    · ext k r
      rw [Matrix.mul_apply, Matrix.diagonal_mul, Fin.sum_univ_four]
      simp_rw [intersectionMatrix_apply, intersectionNumber_taylorAdj_cast hsym hk2μ]
      rcases fin_four_cases k with rfl | rfl | rfl | rfl <;>
        rcases fin_four_cases r with rfl | rfl | rfl | rfl <;>
        simp [M, taylorCoeff_def]
    · exact taylorGeneralEigenmatrix_mul_intersectionMatrix_one hsym hk2μ
    · exact taylorGeneralEigenmatrix_mul_intersectionMatrix_two hsym hk2μ
    · ext k r
      rw [Matrix.mul_apply, Matrix.diagonal_mul, Fin.sum_univ_four]
      simp_rw [intersectionMatrix_apply, intersectionNumber_taylorAdj_cast hsym hk2μ]
      rcases fin_four_cases k with rfl | rfl | rfl | rfl <;>
        rcases fin_four_cases r with rfl | rfl | rfl | rfl <;>
        simp [M, taylorCoeff_def]

private lemma taylorThetaPlus_ne_literal_entries {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) (hne : valency A 1 ≠ valency A 2) :
    let m := Fintype.card X
    let θ := (taylorThetaPlus m (valency A 1) (valency A 2) : ℂ)
    θ ≠ 1 ∧ θ ≠ -1 ∧ θ ≠ (m : ℂ) ∧ θ ≠ (Real.sqrt m : ℂ) ∧ θ ≠ -(Real.sqrt m : ℂ) := by
  intro m θ
  have hm4 : 4 ≤ m := card_ge_four_of_k2mu hsym hk2μ
  have hk1 : 0 < valency A 1 := hsym.1.valency_pos 1
  have hk2 : 0 < valency A 2 := hsym.1.valency_pos 2
  have hm_sum : m = 1 + valency A 1 + valency A 2 :=
    (valency_one_add_two_of_isSymm hsym.1).symm
  have hsq : (taylorThetaPlus m (valency A 1) (valency A 2)) ^ 2 -
      ((valency A 1 : ℝ) - valency A 2) *
        taylorThetaPlus m (valency A 1) (valency A 2) - m = 0 :=
    taylorThetaPlus_sq m (valency A 1) (valency A 2)
  have hm_r : (m : ℝ) = 1 + (valency A 1 : ℝ) + (valency A 2 : ℝ) := by exact_mod_cast hm_sum
  have hk1_r : (0 : ℝ) < valency A 1 := by exact_mod_cast hk1
  have hk2_r : (0 : ℝ) < valency A 2 := by exact_mod_cast hk2
  have hne_r : (valency A 1 : ℝ) ≠ valency A 2 := by exact_mod_cast hne
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hsqrt_sq : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt hm_pos.le
  have hsqrt_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    have hr := congr_arg Complex.re h <;>
    simp only [θ, Complex.natCast_re, Complex.one_re, Complex.neg_re, Complex.ofReal_re] at hr
  · rw [hr] at hsq; linarith
  · rw [hr] at hsq; linarith
  · rw [hr] at hsq
    have hmul : (m : ℝ) * (2 * (valency A 2 : ℝ)) = 0 := by
      linear_combination hsq - (m : ℝ) * hm_r
    nlinarith
  · rw [hr, hsqrt_sq] at hsq
    have hzero : ((valency A 1 : ℝ) - valency A 2) * Real.sqrt m = 0 := by linarith
    exact hne_r (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hsqrt_ne))
  · rw [hr, neg_sq, hsqrt_sq] at hsq
    have hzero : ((valency A 1 : ℝ) - valency A 2) * Real.sqrt m = 0 := by linarith
    exact hne_r (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hsqrt_ne))

/-- **Basis- and permutation-independent refutation of `\eqref{taylor}` (`main.tex:450-451`)**:
for any symmetric class-2 association scheme `A` with $k_1 = 2\mu$ and $k_1 \ne k_2$, NO primitive
idempotent basis `E'` of `taylorAdj A`, NO row permutation `σ`, and NO relation permutation `τ`
can produce `taylorLiteralEigenmatrix (Fintype.card X)`. -/
theorem not_exists_perm_firstEigenmatrix_eq_taylorLiteral_of_valency_ne
    {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
    {A : Fin 3 → Matrix X X ℂ} (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2)
    (hne : valency A 1 ≠ valency A 2)
    {j₀ : J} {E' : J → Matrix (EDCVertex X) (EDCVertex X) ℂ}
    (hE' : (isSymmAssociationScheme_taylorAdj hsym hk2μ).1.IsPrimitiveIdempotentBasis j₀ E')
    (σ : Fin 4 ≃ J) (τ : Fin 4 ≃ Fin 4) :
    (firstEigenmatrix (taylorAdj A) (E' ∘ σ)).submatrix id τ ≠
      taylorLiteralEigenmatrix (Fintype.card X) := by
  intro heq
  obtain ⟨E, hE, hPE⟩ := exists_primitiveIdempotentBasis_taylorAdj hsym hk2μ
  obtain ⟨π, ⟨hπ, _⟩, _⟩ := hE.existsUnique_equiv hE'
  let j' : Fin 4 := σ.symm (π 1)
  let i' : Fin 4 := τ.symm 1
  have hθ : (firstEigenmatrix (taylorAdj A) (E' ∘ σ)).submatrix id τ j' i' =
      (taylorThetaPlus (Fintype.card X) (valency A 1) (valency A 2) : ℂ) := by
    simp only [Matrix.submatrix_apply, id_eq, firstEigenmatrix_apply, Function.comp_apply, j', i',
      σ.apply_symm_apply, τ.apply_symm_apply, ← hπ 1]
    have hP11 := congr_fun (congr_fun hPE 1) 1
    simpa [firstEigenmatrix_apply] using hP11
  have hlit := congr_fun (congr_fun heq j') i'
  rw [hθ] at hlit
  obtain ⟨h1, hm1, hm, hsq, hnsq⟩ := taylorThetaPlus_ne_literal_entries hsym hk2μ hne
  generalize j' = j0 at hlit
  generalize i' = i0 at hlit
  rcases fin_four_cases j0 with rfl | rfl | rfl | rfl <;>
    rcases fin_four_cases i0 with rfl | rfl | rfl | rfl <;>
    simp only [taylorLiteralEigenmatrix_apply, Fin.isValue, Fin.reduceEq, one_ne_zero,
      or_self, or_true, or_false, ↓reduceIte] at hlit
  · exact h1 hlit
  · exact hm hlit
  · exact hm hlit
  · exact h1 hlit
  · exact h1 hlit
  · exact hsq hlit
  · exact hnsq hlit
  · exact hm1 hlit
  · exact h1 hlit
  · exact hnsq hlit
  · exact hsq hlit
  · exact hm1 hlit
  · exact h1 hlit
  · exact hm1 hlit
  · exact hm1 hlit
  · exact h1 hlit

/-- **Sharp characterization of `\eqref{taylor}`**: for a symmetric class-2 association scheme `A`
with $k_1 = 2\mu$, there exists a primitive idempotent basis of `taylorAdj A` realizing
`taylorLiteralEigenmatrix (Fintype.card X)` iff $k_1 = k_2$. -/
theorem exists_primitiveIdempotentBasis_eq_taylorLiteralEigenmatrix_iff
    {X : Type*} [Fintype X] [DecidableEq X] {A : Fin 3 → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme (0 : Fin 3) A)
    (hk2μ : valency A 1 = 2 * intersectionNumber A 1 1 2) :
    (∃ (E : Fin 4 → Matrix (EDCVertex X) (EDCVertex X) ℂ),
      (isSymmAssociationScheme_taylorAdj hsym hk2μ).1.IsPrimitiveIdempotentBasis 0 E ∧
      firstEigenmatrix (taylorAdj A) E = taylorLiteralEigenmatrix (Fintype.card X)) ↔
      valency A 1 = valency A 2 := by
  refine ⟨fun ⟨E, hE, hP⟩ ↦ ?_, fun hk ↦ ?_⟩
  · by_contra hne
    have h := not_exists_perm_firstEigenmatrix_eq_taylorLiteral_of_valency_ne hsym hk2μ hne hE
      (Equiv.refl (Fin 4)) (Equiv.refl (Fin 4))
    exact h (by simpa using hP)
  · obtain ⟨E, hE, hP⟩ := exists_primitiveIdempotentBasis_taylorAdj hsym hk2μ
    exact ⟨E, hE, hP.trans (taylorGeneralEigenmatrix_eq_taylorLiteralEigenmatrix hk)⟩

end TaylorEigenmatrixAnalysis

/-! ### Positive Witness (`C₅` on `ZMod 5`) and Disproof Witness (`KG(6, 2)` on `15` points) -/

section ConcreteWitnesses

/-- Distance-class partition of `ZMod 5` into `{0}`, `{1, 4}`, and `{2, 3}` (the $5$-cycle $C_5$).
-/
@[expose] def cycleFiveClass (d : ZMod 5) : Fin 3 :=
  if d = 0 then 0 else if d = 1 ∨ d = 4 then 1 else 2

/-- Adjacency matrices of the $5$-cycle symmetric class-2 association scheme on `ZMod 5`. -/
@[expose] noncomputable def cycleFiveAdj (i : Fin 3) : Matrix (ZMod 5) (ZMod 5) ℂ :=
  relAdjMatrix ℂ {p : ZMod 5 × ZMod 5 | cycleFiveClass (p.2 - p.1) = i}

lemma cycleFiveAdj_def (i : Fin 3) :
    cycleFiveAdj i = relAdjMatrix ℂ {p : ZMod 5 × ZMod 5 | cycleFiveClass (p.2 - p.1) = i} := rfl

private def cycleFiveCoeff (i j k : Fin 3) : ℕ :=
  match i, j, k with
  | 0, j, k => if j = k then 1 else 0
  | i, 0, k => if i = k then 1 else 0
  | 1, 1, 0 => 2
  | 1, 1, 2 => 1
  | 1, 2, 1 => 1
  | 1, 2, 2 => 1
  | 2, 1, 1 => 1
  | 2, 1, 2 => 1
  | 2, 2, 0 => 2
  | 2, 2, 1 => 1
  | _, _, _ => 0

/-- `cycleFiveAdj` is a symmetric class-2 association scheme on $5$ vertices with $k_1 = k_2 = 2$
and $\mu = 1$. -/
theorem isSymmAssociationScheme_cycleFiveAdj :
    IsSymmAssociationScheme (0 : Fin 3) cycleFiveAdj := by
  let c := cycleFiveClass
  have hne : ∀ i : Fin 3, ∃ d : ZMod 5, c d = i := by decide
  have hdiag : ∀ d : ZMod 5, c d = 0 ↔ d = 0 := by decide
  have hsymc : ∀ d : ZMod 5, c (-d) = c d := by decide
  have hint : ∀ i j k : Fin 3, ∀ d : ZMod 5, c d = k →
      (Finset.univ.filter fun u : ZMod 5 ↦ c u = i ∧ c (d - u) = j).card =
        cycleFiveCoeff i j k := by
    decide
  let R : Fin 3 → Set (ZMod 5 × ZMod 5) := fun i ↦ {p | c (p.2 - p.1) = i}
  have hrel : IsRelAssociationScheme (0 : Fin 3) R := by
    refine ⟨fun i ↦ let ⟨d, hd⟩ := hne i; ⟨(0, d), by simpa [R] using hd⟩,
      fun x y ↦ ⟨c (y - x), rfl, fun _ hj ↦ hj.symm⟩,
      Set.ext fun ⟨x, y⟩ ↦ ?_,
      fun i ↦ ⟨i, Set.ext fun ⟨x, y⟩ ↦ ?_⟩,
      fun i j k ↦ ⟨cycleFiveCoeff i j k, fun x y hxy ↦ ?_⟩⟩
    · simp only [R, Set.mem_ofPred_eq, hdiag, sub_eq_zero]
      exact eq_comm
    · change c (x - y) = i ↔ c (y - x) = i
      rw [show x - y = -(y - x) by ring, hsymc]
    · have hfin : (Set.toFinite {z : ZMod 5 | (x, z) ∈ R i ∧ (z, y) ∈ R j}).toFinset =
          Finset.univ.filter fun z : ZMod 5 ↦ c (z - x) = i ∧ c (y - z) = j := by
        ext z; simp [R]
      rw [hfin, ← hint i j k (y - x) hxy]
      refine Finset.card_bij (fun z _ ↦ z - x) (fun z hz ↦ ?_) (fun z₁ _ z₂ _ h ↦ ?_)
        (fun u hu ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact ⟨hz.1, by rw [show y - x - (z - x) = y - z by ring]; exact hz.2⟩
      · linear_combination h
      · refine ⟨x + u, ?_, by ring⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact ⟨by simpa using hu.1, by rw [show y - (x + u) = y - x - u by ring]; exact hu.2⟩
  have hA : IsAssociationScheme (0 : Fin 3) cycleFiveAdj :=
    isAssociationScheme_relAdjMatrix_iff.mpr hrel
  refine ⟨hA, fun i ↦ ?_⟩
  ext x y
  simp only [Matrix.transpose_apply, cycleFiveAdj_def, relAdjMatrix_apply, Set.mem_ofPred_eq]
  have hce : cycleFiveClass (x - y) = cycleFiveClass (y - x) := by
    rw [show x - y = -(y - x) by ring]; exact hsymc (y - x)
  have hx : cycleFiveClass (x - y) = i ↔ cycleFiveClass (y - x) = i := by rw [hce]
  by_cases h : cycleFiveClass (y - x) = i <;> simp only [hx, h, ↓reduceIte]

lemma valency_cycleFiveAdj_one_eq : valency cycleFiveAdj 1 = 2 := by
  have h := isSymmAssociationScheme_cycleFiveAdj.1.card_row_eq_valency 1 0
  have hc : (Finset.univ.filter fun y : ZMod 5 ↦ cycleFiveAdj 1 0 y = 1).card = 2 := by
    have hmem : ∀ y : ZMod 5, cycleFiveAdj 1 0 y = 1 ↔ y = 1 ∨ y = 4 := fun y ↦ by
      rw [cycleFiveAdj_def]
      by_cases h1 : ((0 : ZMod 5), y) ∈ {p : ZMod 5 × ZMod 5 | cycleFiveClass (p.2 - p.1) = 1}
      · simp only [Set.mem_ofPred_eq, sub_zero] at h1
        rw [relAdjMatrix_apply_of_mem (by simpa using h1)]
        have hy : y = 1 ∨ y = 4 := (by decide : ∀ z : ZMod 5, cycleFiveClass z = 1 → z = 1 ∨ z = 4)
          y h1
        simp [hy]
      · simp only [Set.mem_ofPred_eq, sub_zero] at h1
        rw [relAdjMatrix_apply_of_notMem (by simpa using h1)]
        have hy : ¬ (y = 1 ∨ y = 4) := fun hm ↦ h1 <| by rcases hm with rfl | rfl <;> decide
        simp [hy]
    have hfilt : (Finset.univ.filter fun y : ZMod 5 ↦ cycleFiveAdj 1 0 y = 1) =
        Finset.univ.filter fun y : ZMod 5 ↦ y = 1 ∨ y = 4 := by
      ext y; simp [hmem y]
    rw [hfilt]; decide
  omega

lemma valency_cycleFiveAdj_two_eq : valency cycleFiveAdj 2 = 2 := by
  have h := valency_one_add_two_of_isSymm isSymmAssociationScheme_cycleFiveAdj.1
  rw [ZMod.card 5, valency_cycleFiveAdj_one_eq] at h
  omega

lemma intersectionNumber_cycleFiveAdj_112 :
    intersectionNumber cycleFiveAdj 1 1 2 = 1 := by
  have hk02 : cycleFiveAdj 2 0 2 = 1 := by
    rw [cycleFiveAdj_def, relAdjMatrix_apply_of_mem (by decide)]
  rw [← isSymmAssociationScheme_cycleFiveAdj.1.card_filter_eq_intersectionNumber hk02]
  have hmem : ∀ z : ZMod 5, (cycleFiveAdj 1 0 z = 1 ∧ cycleFiveAdj 1 z 2 = 1) ↔ z = 1 := fun z ↦ by
    have h1 : ∀ a b : ZMod 5, cycleFiveAdj 1 a b = 1 ↔ cycleFiveClass (b - a) = 1 := fun a b ↦ by
      rw [cycleFiveAdj_def]
      by_cases h : cycleFiveClass (b - a) = 1
      · simp [h]
      · simp [h]
    rw [h1, h1]
    exact (by decide : ∀ u : ZMod 5,
      cycleFiveClass (u - 0) = 1 ∧ cycleFiveClass (2 - u) = 1 ↔ u = 1) z
  have hfilt : (Finset.univ.filter fun z : ZMod 5 ↦
      cycleFiveAdj 1 0 z = 1 ∧ cycleFiveAdj 1 z 2 = 1) =
      Finset.univ.filter fun z : ZMod 5 ↦ z = 1 := by
    ext z; simp [hmem z]
  rw [hfilt]; decide

lemma cycleFive_hk2μ :
    valency cycleFiveAdj 1 = 2 * intersectionNumber cycleFiveAdj 1 1 2 := by
  rw [valency_cycleFiveAdj_one_eq, intersectionNumber_cycleFiveAdj_112]

/-- Joint positive realization of Section 4's Taylor-graph remark and `\eqref{taylor}` on $12$
vertices from `cycleFiveAdj` on `ZMod 5`. -/
theorem exists_taylorGraph_cycleFive :
    Fintype.card (EDCVertex (ZMod 5)) = 12 ∧
    (taylorGraph isSymmAssociationScheme_cycleFiveAdj cycleFive_hk2μ).IsTaylorGraph
      (taylorArray 2 5) 5 2 ∧
    ∃ E : Fin 4 → Matrix (EDCVertex (ZMod 5)) (EDCVertex (ZMod 5)) ℂ,
      (isSymmAssociationScheme_taylorAdj isSymmAssociationScheme_cycleFiveAdj
        cycleFive_hk2μ).1.IsPrimitiveIdempotentBasis 0 E ∧
      firstEigenmatrix (taylorAdj cycleFiveAdj) E = taylorLiteralEigenmatrix 5 := by
  have hcard : Fintype.card (EDCVertex (ZMod 5)) = 12 := by simp
  have hT := isTaylorGraph_taylorGraph isSymmAssociationScheme_cycleFiveAdj cycleFive_hk2μ
  rw [valency_cycleFiveAdj_two_eq, ZMod.card 5] at hT
  have hk12 : valency cycleFiveAdj 1 = valency cycleFiveAdj 2 := by
    rw [valency_cycleFiveAdj_one_eq, valency_cycleFiveAdj_two_eq]
  obtain ⟨E, hE, hP⟩ := (exists_primitiveIdempotentBasis_eq_taylorLiteralEigenmatrix_iff
    isSymmAssociationScheme_cycleFiveAdj cycleFive_hk2μ).mpr hk12
  exact ⟨hcard, hT, E, hE, by simpa using hP⟩

/-- Adjacency matrices of the symmetric class-2 association scheme on `15` vertices defined by the
Kneser graph $\mathrm{KG}(6, 2) = \overline{T(6)}$ (`A₁`) and Johnson graph $J(6, 2) = T(6)$ (`A₂`),
satisfying $k_1 = 6 = 2 \cdot 3 = 2\mu$ and $k_2 = 8 \ne k_1$. -/
@[expose] noncomputable def kneserSixTwoAdj (i : Fin 3) :
    Matrix {s : Finset (Fin 6) // s.card = 2} {s : Finset (Fin 6) // s.card = 2} ℂ :=
  match i with
  | 0 => 1
  | 1 => (SimpleGraph.kneserGraph (Fin 6) 2).adjMatrix ℂ
  | 2 => (SimpleGraph.johnsonGraph (Fin 6) 2).adjMatrix ℂ

lemma card_kneserSixTwoVertex :
    Fintype.card {s : Finset (Fin 6) // s.card = 2} = 15 := by
  rw [SimpleGraph.card_finset_card_eq, Fintype.card_fin]
  decide

private lemma kneserSixTwoAdj_one_apply_one (s t : {s : Finset (Fin 6) // s.card = 2}) :
    kneserSixTwoAdj 1 s t = 1 ↔ Disjoint s.1 t.1 := by
  simp only [kneserSixTwoAdj, SimpleGraph.adjMatrix_apply]
  by_cases h : (SimpleGraph.kneserGraph (Fin 6) 2).Adj s t
  · simp only [h, ↓reduceIte, true_iff]
    exact (SimpleGraph.kneserGraph_adj_iff_disjoint (by omega) s t).mp h
  · simp only [h, ↓reduceIte, zero_ne_one, false_iff]
    intro hdj
    exact h ((SimpleGraph.kneserGraph_adj_iff_disjoint (by omega) s t).mpr hdj)

private lemma card_filter_disjoint_kneserSixTwo (s t : {s : Finset (Fin 6) // s.card = 2}) :
    (Finset.univ.filter fun u : {s : Finset (Fin 6) // s.card = 2} ↦
      Disjoint s.1 u.1 ∧ Disjoint u.1 t.1).card =
      ((s.1 ∪ t.1)ᶜ).card.choose 2 := by
  have hbij : (Finset.univ.filter fun u : {s : Finset (Fin 6) // s.card = 2} ↦
      Disjoint s.1 u.1 ∧ Disjoint u.1 t.1).card = ((s.1 ∪ t.1)ᶜ.powersetCard 2).card := by
    refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun a ha ↦ ?_)
    · obtain ⟨_, hsu, hut⟩ := Finset.mem_filter.mp hu
      refine Finset.mem_powersetCard.mpr ⟨?_, u.2⟩
      rw [Finset.subset_compl_iff_disjoint_left, Finset.disjoint_union_left]
      exact ⟨hsu, hut.symm⟩
    · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp ha
      rw [Finset.subset_compl_iff_disjoint_left, Finset.disjoint_union_left] at hsub
      exact ⟨⟨a, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub.1, hsub.2.symm⟩, rfl⟩
  rw [hbij, Finset.card_powersetCard]

private lemma card_compl_union_kneserSixTwo (s t : {s : Finset (Fin 6) // s.card = 2}) :
    ((s.1 ∪ t.1)ᶜ).card = 2 + (s.1 ∩ t.1).card := by
  have h1 : (s.1 ∪ t.1).card + (s.1 ∩ t.1).card = 4 := by
    simpa [s.2, t.2] using Finset.card_union_add_card_inter s.1 t.1
  have h2 : ((s.1 ∪ t.1)ᶜ).card = 6 - (s.1 ∪ t.1).card := by
    simpa using Finset.card_compl (s.1 ∪ t.1)
  have hinter : (s.1 ∩ t.1).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans_eq s.2
  omega

private lemma kneserSixTwoAdj_one_sq :
    kneserSixTwoAdj 1 * kneserSixTwoAdj 1 =
      (6 : ℂ) • kneserSixTwoAdj 0 + (1 : ℂ) • kneserSixTwoAdj 1 +
        (3 : ℂ) • kneserSixTwoAdj 2 := by
  have hzo1 : IsZeroOneMatrix (kneserSixTwoAdj 1) := fun s t ↦ by
    simp only [kneserSixTwoAdj, SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp
  ext s t
  rw [mul_apply_eq_card_filter hzo1 hzo1]
  have hfilt : (Finset.univ.filter fun u : {s : Finset (Fin 6) // s.card = 2} ↦
      kneserSixTwoAdj 1 s u = 1 ∧ kneserSixTwoAdj 1 u t = 1) =
      Finset.univ.filter fun u : {s : Finset (Fin 6) // s.card = 2} ↦
        Disjoint s.1 u.1 ∧ Disjoint u.1 t.1 := by
    ext u; simp [kneserSixTwoAdj_one_apply_one]
  rw [hfilt, card_filter_disjoint_kneserSixTwo, card_compl_union_kneserSixTwo]
  by_cases hst : s = t
  · subst hst
    have hc42 : (2 + s.1.card).choose 2 = 6 := by rw [s.2]; decide
    simp [kneserSixTwoAdj, hc42]
  · by_cases hdj : Disjoint s.1 t.1
    · have hinter : (s.1 ∩ t.1).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdj)
      have hadj1 : (SimpleGraph.kneserGraph (Fin 6) 2).Adj s t :=
        (SimpleGraph.kneserGraph_adj_iff_disjoint (by omega) s t).mpr hdj
      have hadj2 : ¬ (SimpleGraph.johnsonGraph (Fin 6) 2).Adj s t := by
        rw [SimpleGraph.johnsonGraph_adj, hinter]; omega
      simp only [hinter, kneserSixTwoAdj, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        hst, ↓reduceIte, SimpleGraph.adjMatrix_apply, hadj1, hadj2, smul_eq_mul, mul_zero,
        mul_one, add_zero, zero_add]
      norm_num
    · have hpos : 0 < (s.1 ∩ t.1).card :=
        Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hdj)
      have hlt : (s.1 ∩ t.1).card < 2 := by
        have hss : s.1 ∩ t.1 ⊂ s.1 := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_left, fun heq ↦ hst <| Subtype.ext <|
            Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_right) (by rw [s.2, t.2])⟩
        simpa [s.2] using Finset.card_lt_card hss
      have hinter : (s.1 ∩ t.1).card = 1 := by omega
      have hadj1 : ¬ (SimpleGraph.kneserGraph (Fin 6) 2).Adj s t :=
        fun h ↦ hdj ((SimpleGraph.kneserGraph_adj_iff_disjoint (by omega) s t).mp h)
      have hadj2 : (SimpleGraph.johnsonGraph (Fin 6) 2).Adj s t := by
        rw [SimpleGraph.johnsonGraph_adj, hinter]
      simp only [hinter, kneserSixTwoAdj, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        hst, ↓reduceIte, SimpleGraph.adjMatrix_apply, hadj1, hadj2, smul_eq_mul, mul_zero,
        mul_one, add_zero, zero_add]
      norm_num

private lemma kneserSixTwoAdj_one_mul_allOnes :
    kneserSixTwoAdj 1 * allOnes {s : Finset (Fin 6) // s.card = 2} ℂ =
      (6 : ℂ) • allOnes {s : Finset (Fin 6) // s.card = 2} ℂ := by
  ext s t
  have hrow : (Finset.univ.filter fun u : {s : Finset (Fin 6) // s.card = 2} ↦
      kneserSixTwoAdj 1 s u = 1).card = 6 := by
    have hfilt : (Finset.univ.filter fun u : {s : Finset (Fin 6) // s.card = 2} ↦
        kneserSixTwoAdj 1 s u = 1) =
        Finset.univ.filter fun u : {s : Finset (Fin 6) // s.card = 2} ↦
          Disjoint s.1 u.1 ∧ Disjoint u.1 s.1 := by
      ext u
      simp [kneserSixTwoAdj_one_apply_one, disjoint_comm]
    rw [hfilt, card_filter_disjoint_kneserSixTwo, card_compl_union_kneserSixTwo,
      Finset.inter_self, s.2]
    decide
  rw [Matrix.mul_apply, Matrix.smul_apply, allOnes_apply, smul_eq_mul, mul_one]
  have hterm : ∀ u : {s : Finset (Fin 6) // s.card = 2},
      kneserSixTwoAdj 1 s u * allOnes _ ℂ u t = if kneserSixTwoAdj 1 s u = 1 then 1 else 0 := by
    intro u
    simp [kneserSixTwoAdj]
  simp_rw [hterm]
  simp only [Finset.sum_boole]
  exact_mod_cast hrow

/-- `kneserSixTwoAdj` is a symmetric class-2 association scheme on $15$ vertices. -/
theorem isSymmAssociationScheme_kneserSixTwoAdj :
    IsSymmAssociationScheme (0 : Fin 3) kneserSixTwoAdj := by
  have hzo : ∀ i : Fin 3, IsZeroOneMatrix (kneserSixTwoAdj i) := fun i s t ↦ by
    rcases fin_three_cases i with rfl | rfl | rfl
    · exact IsZeroOneMatrix.one s t
    · simp only [kneserSixTwoAdj, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
    · simp only [kneserSixTwoAdj, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
  have hne : ∀ i : Fin 3, kneserSixTwoAdj i ≠ 0 := fun i h0 ↦ by
    let s0 : {s : Finset (Fin 6) // s.card = 2} := ⟨{0, 1}, by decide⟩
    let s1 : {s : Finset (Fin 6) // s.card = 2} := ⟨{2, 3}, by decide⟩
    let s2 : {s : Finset (Fin 6) // s.card = 2} := ⟨{1, 2}, by decide⟩
    rcases fin_three_cases i with rfl | rfl | rfl
    · have h := congr_fun (congr_fun h0 s0) s0
      simp [kneserSixTwoAdj] at h
    · have h := congr_fun (congr_fun h0 s0) s1
      have hdj : Disjoint s0.1 s1.1 := by decide
      rw [(kneserSixTwoAdj_one_apply_one s0 s1).mpr hdj] at h
      exact one_ne_zero h
    · have h := congr_fun (congr_fun h0 s0) s2
      have hadj : (SimpleGraph.johnsonGraph (Fin 6) 2).Adj s0 s2 := by
        rw [SimpleGraph.johnsonGraph_adj]; decide
      simp only [kneserSixTwoAdj, SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte,
        Matrix.zero_apply] at h
      exact one_ne_zero h
  have hsum : ∑ i : Fin 3, kneserSixTwoAdj i = allOnes _ ℂ := by
    rw [Fin.sum_univ_three]
    ext s t
    simp only [Matrix.add_apply, kneserSixTwoAdj, Matrix.one_apply, SimpleGraph.adjMatrix_apply,
      allOnes_apply]
    by_cases hst : s = t
    · subst hst; simp
    · have hc : (SimpleGraph.kneserGraph (Fin 6) 2)ᶜ = SimpleGraph.johnsonGraph (Fin 6) 2 :=
        SimpleGraph.compl_kneserGraph_two (Fin 6)
      by_cases hadj1 : (SimpleGraph.kneserGraph (Fin 6) 2).Adj s t
      · have hadj2 : ¬ (SimpleGraph.johnsonGraph (Fin 6) 2).Adj s t := by
          rw [← hc, SimpleGraph.compl_adj]; exact fun h ↦ h.2 hadj1
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hst,
          ite_eq_left_iff.mpr fun h ↦ absurd hadj1 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hadj2]
        ring
      · have hadj2 : (SimpleGraph.johnsonGraph (Fin 6) 2).Adj s t := by
          rw [← hc, SimpleGraph.compl_adj]; exact ⟨hst, hadj1⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hst,
          ite_eq_right_iff.mpr fun h ↦ absurd h hadj1,
          ite_eq_left_iff.mpr fun h ↦ absurd hadj2 h]
        ring
  have hsym : ∀ i : Fin 3, (kneserSixTwoAdj i).IsSymm := fun i ↦ by
    rcases fin_three_cases i with rfl | rfl | rfl
    · exact Matrix.isSymm_one
    · exact SimpleGraph.isSymm_adjMatrix _
    · exact SimpleGraph.isSymm_adjMatrix _
  have hA2_eq : kneserSixTwoAdj 2 = allOnes _ ℂ - kneserSixTwoAdj 0 - kneserSixTwoAdj 1 := by
    rw [← hsum, Fin.sum_univ_three]; abel
  have hJ_sq : allOnes {s : Finset (Fin 6) // s.card = 2} ℂ * allOnes _ ℂ =
      (15 : ℂ) • allOnes _ ℂ := by
    ext s t
    simp only [Matrix.mul_apply, Matrix.smul_apply, allOnes_apply, mul_one, Finset.sum_const,
      Finset.card_univ, card_kneserSixTwoVertex, nsmul_eq_mul, smul_eq_mul]
    norm_num
  have h12 : kneserSixTwoAdj 1 * kneserSixTwoAdj 2 =
      (4 : ℂ) • kneserSixTwoAdj 1 + (3 : ℂ) • kneserSixTwoAdj 2 := by
    conv_lhs => rw [hA2_eq]
    rw [Matrix.mul_sub, Matrix.mul_sub, kneserSixTwoAdj_one_mul_allOnes,
      show kneserSixTwoAdj 0 = 1 from rfl, Matrix.mul_one, kneserSixTwoAdj_one_sq, ← hsum,
      Fin.sum_univ_three]
    ext s t
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      show kneserSixTwoAdj 0 = 1 from rfl]
    ring
  have h21 : kneserSixTwoAdj 2 * kneserSixTwoAdj 1 =
      (4 : ℂ) • kneserSixTwoAdj 1 + (3 : ℂ) • kneserSixTwoAdj 2 := by
    have ht : kneserSixTwoAdj 2 * kneserSixTwoAdj 1 =
        (kneserSixTwoAdj 1 * kneserSixTwoAdj 2)ᵀ := by
      rw [Matrix.transpose_mul, (hsym 2).eq, (hsym 1).eq]
    rw [ht, h12, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      (hsym 1).eq, (hsym 2).eq]
  have h2mulJ : kneserSixTwoAdj 2 * allOnes _ ℂ = (8 : ℂ) • allOnes _ ℂ := by
    conv_lhs => rw [hA2_eq]
    rw [Matrix.sub_mul, Matrix.sub_mul, hJ_sq, show kneserSixTwoAdj 0 = 1 from rfl,
      Matrix.one_mul, kneserSixTwoAdj_one_mul_allOnes]
    ext s t; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have h22 : kneserSixTwoAdj 2 * kneserSixTwoAdj 2 =
      (8 : ℂ) • kneserSixTwoAdj 0 + (4 : ℂ) • kneserSixTwoAdj 1 +
        (4 : ℂ) • kneserSixTwoAdj 2 := by
    conv_lhs => arg 2; rw [hA2_eq]
    rw [Matrix.mul_sub, Matrix.mul_sub, h2mulJ, show kneserSixTwoAdj 0 = 1 from rfl,
      Matrix.mul_one, h21, ← hsum, Fin.sum_univ_three]
    ext s t
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      show kneserSixTwoAdj 0 = 1 from rfl]
    ring
  refine ⟨⟨hzo, hne, rfl, hsum, fun i ↦ ⟨i, (hsym i).eq⟩, fun i j ↦ ?_⟩, hsym⟩
  rcases fin_three_cases i with rfl | rfl | rfl <;>
    rcases fin_three_cases j with rfl | rfl | rfl
  · exact ⟨![1, 0, 0], by simp [Fin.sum_univ_three, kneserSixTwoAdj]⟩
  · exact ⟨![0, 1, 0], by simp [Fin.sum_univ_three, show kneserSixTwoAdj 0 = 1 from rfl]⟩
  · exact ⟨![0, 0, 1], by simp [Fin.sum_univ_three, show kneserSixTwoAdj 0 = 1 from rfl]⟩
  · exact ⟨![0, 1, 0], by simp [Fin.sum_univ_three, show kneserSixTwoAdj 0 = 1 from rfl]⟩
  · exact ⟨![6, 1, 3], by simp [Fin.sum_univ_three, kneserSixTwoAdj_one_sq]⟩
  · exact ⟨![0, 4, 3], by simp [Fin.sum_univ_three, h12]⟩
  · exact ⟨![0, 0, 1], by simp [Fin.sum_univ_three, show kneserSixTwoAdj 0 = 1 from rfl]⟩
  · exact ⟨![0, 4, 3], by simp [Fin.sum_univ_three, h21]⟩
  · exact ⟨![8, 4, 4], by simp [Fin.sum_univ_three, h22]⟩

lemma valency_kneserSixTwoAdj_one : valency kneserSixTwoAdj 1 = 6 := by
  let s0 : {s : Finset (Fin 6) // s.card = 2} := ⟨{0, 1}, by decide⟩
  have h := isSymmAssociationScheme_kneserSixTwoAdj.1.card_row_eq_valency 1 s0
  have hcard : (Finset.univ.filter fun u : {s : Finset (Fin 6) // s.card = 2} ↦
      kneserSixTwoAdj 1 s0 u = 1).card = 6 := by
    have hfilt : (Finset.univ.filter fun u : {s : Finset (Fin 6) // s.card = 2} ↦
        kneserSixTwoAdj 1 s0 u = 1) =
        Finset.univ.filter fun u : {s : Finset (Fin 6) // s.card = 2} ↦
          Disjoint s0.1 u.1 ∧ Disjoint u.1 s0.1 := by
      ext u; simp [kneserSixTwoAdj_one_apply_one, disjoint_comm]
    rw [hfilt, card_filter_disjoint_kneserSixTwo, card_compl_union_kneserSixTwo,
      Finset.inter_self, s0.2]
    decide
  omega

lemma valency_kneserSixTwoAdj_two : valency kneserSixTwoAdj 2 = 8 := by
  have h := valency_one_add_two_of_isSymm isSymmAssociationScheme_kneserSixTwoAdj.1
  rw [card_kneserSixTwoVertex, valency_kneserSixTwoAdj_one] at h
  omega

lemma intersectionNumber_kneserSixTwoAdj_112 :
    intersectionNumber kneserSixTwoAdj 1 1 2 = 3 := by
  have hp : kneserSixTwoAdj 1 * kneserSixTwoAdj 1 =
      ∑ k : Fin 3, (![6, 1, 3] k : ℂ) • kneserSixTwoAdj k := by
    rw [kneserSixTwoAdj_one_sq, Fin.sum_univ_three]
    simp
  have h2 := isSymmAssociationScheme_kneserSixTwoAdj.1.eq_intersectionNumber_of_mul_eq_sum hp 2
  exact Nat.cast_injective (by simpa using h2.symm)

lemma kneserSixTwo_hk2μ :
    valency kneserSixTwoAdj 1 = 2 * intersectionNumber kneserSixTwoAdj 1 1 2 := by
  rw [valency_kneserSixTwoAdj_one, intersectionNumber_kneserSixTwoAdj_112]

/-- **Standing-hypothesis disproof of `\eqref{taylor}` (`main.tex:429, 450-451`)**: on `15` points,
`kneserSixTwoAdj` is a symmetric class-2 association scheme with `k₁ = 6 = 2 * 3 = 2μ`, so
`taylorGraph` is a Taylor graph on `32` vertices with parameters `(15, 8, 1; 1, 8, 15)` (`15, 8`),
yet no primitive idempotent basis (even up to arbitrary row and column permutations) realizes
`taylorLiteralEigenmatrix 15`. -/
theorem not_exists_perm_firstEigenmatrix_eq_taylorLiteral_kneserSixTwo :
    Fintype.card (EDCVertex {s : Finset (Fin 6) // s.card = 2}) = 32 ∧
    (taylorGraph isSymmAssociationScheme_kneserSixTwoAdj kneserSixTwo_hk2μ).IsTaylorGraph
      (taylorArray 8 15) 15 8 ∧
    ∀ {j₀ : Fin 4} {E' : Fin 4 → Matrix (EDCVertex {s : Finset (Fin 6) // s.card = 2})
        (EDCVertex {s : Finset (Fin 6) // s.card = 2}) ℂ},
      (isSymmAssociationScheme_taylorAdj isSymmAssociationScheme_kneserSixTwoAdj
        kneserSixTwo_hk2μ).1.IsPrimitiveIdempotentBasis j₀ E' →
      ∀ (σ τ : Fin 4 ≃ Fin 4),
        (firstEigenmatrix (taylorAdj kneserSixTwoAdj) (E' ∘ σ)).submatrix id τ ≠
          taylorLiteralEigenmatrix 15 := by
  have hm15 : Fintype.card {s : Finset (Fin 6) // s.card = 2} = 15 := card_kneserSixTwoVertex
  have hcard : Fintype.card (EDCVertex {s : Finset (Fin 6) // s.card = 2}) = 32 := by
    rw [card_edcVertex, hm15]
  have hT := isTaylorGraph_taylorGraph isSymmAssociationScheme_kneserSixTwoAdj kneserSixTwo_hk2μ
  rw [valency_kneserSixTwoAdj_two, hm15] at hT
  refine ⟨hcard, hT, fun hE' σ τ ↦ ?_⟩
  have hne : valency kneserSixTwoAdj 1 ≠ valency kneserSixTwoAdj 2 := by
    rw [valency_kneserSixTwoAdj_one, valency_kneserSixTwoAdj_two]; decide
  have hdis := not_exists_perm_firstEigenmatrix_eq_taylorLiteral_of_valency_ne
    isSymmAssociationScheme_kneserSixTwoAdj kneserSixTwo_hk2μ hne hE' σ τ
  rw [hm15] at hdis
  exact hdis

end ConcreteWitnesses

end Papers.arxiv_2109_14810
