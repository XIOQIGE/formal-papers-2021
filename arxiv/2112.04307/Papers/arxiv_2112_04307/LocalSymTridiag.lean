module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Baddoo, Benjamin Herrmann,
   Beverley J. McKeon, J. Nathan Kutz, Steven L. Brunton, "Physics-informed dynamic mode
   decomposition (piDMD)", arXiv:2112.04307 (v1), https://arxiv.org/abs/2112.04307. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04307.Defs
public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Symmetric Tridiagonal piDMD (`arXiv:2112.04307v1`, Appendices C.3–C.4)

This module formalizes symmetric tridiagonal physics-informed dynamic mode decomposition (piDMD)
(`appendices.tex`, `Ap:localSym`, `Eq:symtrisys`, `Ap:localTLS`) under standard Lean axioms (see
`Local.lean` for Section 4.4 and Appendices C.1, C.2, C.4, and C.5):

1. **Symmetric tridiagonal parametrization**: characterizes `A.IsSymm ∧ A.IsTridiagonal` using the
   canonical `Matrix.symTridiag (k + 1) a b` carrier from
   `PaperLib.Analysis.Matrix.TridiagonalSpectrum`.
2. **Block-tridiagonal normal system** `T *ᵥ c = d` (`symTridiagGram`, `symTridiagRHS`) built from
   the repaired Gram blocks `symTridiagBlock₁`, `symTridiagBlock₂`, and `symTridiagBlock₃`
   (unfolded via `symTridiagBlock₁_def`, `symTridiagBlock₂_def`, `symTridiagBlock₃_def`): exact
   quadratic objective expansion, positive semidefiniteness of `T`, optimality characterization
   `isPiDMDMin_symTridiag_iff`, consistency, and closed-form solution via `T.pinv *ᵥ d`.
3. **Unbiasedness under zero-mean noise in `Y`** (`Ap:localTLS`): entrywise expectation
   `∫ ω, symTridiagPiDMD X (E ω) i j ∂P = 0` and `∫ ω, symTridiagPiDMD X (Y + E ω) i j ∂P =
   symTridiagPiDMD X Y i j` for deterministic `X` and integrable zero-mean noise `E`.
4. **Formalization Note #4 counterexample** (`erratum_symTridiag_printed_blocks_counterexample`):
   compares the literal printed `4 × 3` and `3 × 3` blocks `symTridiagPaperBlock₂` and
   `symTridiagPaperBlock₃` (`symTridiagPaperBlock₂_def`, `symTridiagPaperBlock₃_def`) on an
   invertible `4 × 4` matrix `X`, proving failure of positive semidefiniteness and of the printed
   normal equations.
5. **Non-vacuity witness** (`exists_symTridiagPiDMD_witness`).
-/

namespace Papers.arxiv_2112_04307

open Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder

public section

/-! ### 1. Symmetric Tridiagonal Parametrization and Normal Equations (`Ap:localSym`) -/

/-- Every `Matrix.symTridiag (k + 1) a b` matrix is tridiagonal. -/
theorem symTridiag_isTridiagonal {k : ℕ} (a : Fin (k + 1) → ℝ) (b : Fin k → ℝ) :
    (Matrix.symTridiag (k + 1) a b).IsTridiagonal := by
  rw [Matrix.isTridiagonal_iff]
  intro i j hij
  apply Matrix.symTridiag_eq_zero_of_dist_gt_one
  · intro h; subst h; omega
  · omega
  · omega

/-- A real `(k + 1) × (k + 1)` matrix is symmetric and tridiagonal iff it has the form
`Matrix.symTridiag (k + 1) a b`. -/
theorem isSymm_and_isTridiagonal_iff_exists_symTridiag {k : ℕ}
    {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} :
    (A.IsSymm ∧ A.IsTridiagonal) ↔
      ∃ (a : Fin (k + 1) → ℝ) (b : Fin k → ℝ), A = Matrix.symTridiag (k + 1) a b := by
  constructor
  · rintro ⟨hSym, hTri⟩
    refine ⟨fun i ↦ A i i, fun j ↦ A j.castSucc j.succ, ?_⟩
    ext i j
    rw [Matrix.symTridiag_def]
    simp only [Matrix.of_apply]
    split_ifs with h1 h2 h3
    · subst h1; rfl
    · have hi : (⟨i.1, by omega⟩ : Fin k).castSucc = i := Fin.ext rfl
      have hj : (⟨i.1, by omega⟩ : Fin k).succ = j := Fin.ext h2
      rw [hi, hj]
    · have hj : (⟨j.1, by omega⟩ : Fin k).castSucc = j := Fin.ext rfl
      have hi : (⟨j.1, by omega⟩ : Fin k).succ = i := Fin.ext h3
      rw [hj, hi]
      exact (congrFun (congrFun hSym i) j).symm
    · have hgt : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := by
        have hne : i.1 ≠ j.1 := fun h ↦ h1 (Fin.ext h)
        omega
      exact (Matrix.isTridiagonal_iff.mp hTri) i j hgt
  · rintro ⟨a, b, rfl⟩
    exact ⟨Matrix.isSymm_symTridiag (k + 1) a b, symTridiag_isTridiagonal a b⟩

/-- Diagonal Gram block `T₁ = diag(‖x̃₁‖², ..., ‖x̃ₙ‖²)` of the symmetric tridiagonal normal
system (`Eq:symtrisys`). -/
def symTridiagBlock₁ {k : ℕ} {m : Type*} [Fintype m]
    (X : Matrix (Fin (k + 1)) m ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.diagonal fun i ↦ (X * Xᵀ) i i

/-- Definitional unfolding of `symTridiagBlock₁`. -/
theorem symTridiagBlock₁_def {k : ℕ} {m : Type*} [Fintype m] (X : Matrix (Fin (k + 1)) m ℝ) :
    symTridiagBlock₁ X = Matrix.diagonal fun i ↦ (X * Xᵀ) i i := by
  rfl

/-- Entry formula for `symTridiagBlock₁`. -/
@[simp]
theorem symTridiagBlock₁_apply {k : ℕ} {m : Type*} [Fintype m] (X : Matrix (Fin (k + 1)) m ℝ)
    (i j : Fin (k + 1)) :
    symTridiagBlock₁ X i j = if i = j then (X * Xᵀ) i i else 0 := by
  simp [symTridiagBlock₁_def, Matrix.diagonal_apply]

/-- Repaired cross Gram block `T₂` of the symmetric tridiagonal normal system (`Eq:symtrisys`),
correcting the printed `(3, 2)` index typo in `appendices.tex`. Column `j` carries
`(X * Xᵀ) j.castSucc j.succ` in rows `j.castSucc` and `j.succ`. -/
def symTridiagBlock₂ {k : ℕ} {m : Type*} [Fintype m]
    (X : Matrix (Fin (k + 1)) m ℝ) : Matrix (Fin (k + 1)) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if i = j.castSucc ∨ i = j.succ then (X * Xᵀ) j.castSucc j.succ else 0

/-- Definitional unfolding of `symTridiagBlock₂`. -/
theorem symTridiagBlock₂_def {k : ℕ} {m : Type*} [Fintype m] (X : Matrix (Fin (k + 1)) m ℝ) :
    symTridiagBlock₂ X = Matrix.of fun i j ↦
      if i = j.castSucc ∨ i = j.succ then (X * Xᵀ) j.castSucc j.succ else 0 := by
  rfl

/-- Entry formula for `symTridiagBlock₂`. -/
@[simp]
theorem symTridiagBlock₂_apply {k : ℕ} {m : Type*} [Fintype m] (X : Matrix (Fin (k + 1)) m ℝ)
    (i : Fin (k + 1)) (j : Fin k) :
    symTridiagBlock₂ X i j =
      if i = j.castSucc ∨ i = j.succ then (X * Xᵀ) j.castSucc j.succ else 0 := by
  rfl

/-- Repaired lower-right tridiagonal Gram block `T₃` of the symmetric tridiagonal normal system
(`Eq:symtrisys`), correcting the printed `(n - 2, n - 1)` and `(n - 1, n - 1)` typos in
`appendices.tex`. -/
def symTridiagBlock₃ {k : ℕ} {m : Type*} [Fintype m]
    (X : Matrix (Fin (k + 1)) m ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (X * Xᵀ) i.succ i.succ + (X * Xᵀ) i.castSucc i.castSucc
    else if i.1 + 1 = j.1 then (X * Xᵀ) i.castSucc j.succ
    else if j.1 + 1 = i.1 then (X * Xᵀ) i.succ j.castSucc
    else 0

/-- Definitional unfolding of `symTridiagBlock₃`. -/
theorem symTridiagBlock₃_def {k : ℕ} {m : Type*} [Fintype m] (X : Matrix (Fin (k + 1)) m ℝ) :
    symTridiagBlock₃ X = Matrix.of fun i j ↦
      if i = j then (X * Xᵀ) i.succ i.succ + (X * Xᵀ) i.castSucc i.castSucc
      else if i.1 + 1 = j.1 then (X * Xᵀ) i.castSucc j.succ
      else if j.1 + 1 = i.1 then (X * Xᵀ) i.succ j.castSucc
      else 0 := by
  rfl

/-- Entry formula for `symTridiagBlock₃`. -/
@[simp]
theorem symTridiagBlock₃_apply {k : ℕ} {m : Type*} [Fintype m] (X : Matrix (Fin (k + 1)) m ℝ)
    (i j : Fin k) :
    symTridiagBlock₃ X i j =
      if i = j then (X * Xᵀ) i.succ i.succ + (X * Xᵀ) i.castSucc i.castSucc
      else if i.1 + 1 = j.1 then (X * Xᵀ) i.castSucc j.succ
      else if j.1 + 1 = i.1 then (X * Xᵀ) i.succ j.castSucc
      else 0 := by
  rfl

/-- Full block-tridiagonal Gram matrix `T = [T₁, T₂; T₂ᵀ, T₃]` for symmetric tridiagonal piDMD
(`Eq:symtrisys`). -/
def symTridiagGram {k : ℕ} {m : Type*} [Fintype m] (X : Matrix (Fin (k + 1)) m ℝ) :
    Matrix (Fin (k + 1) ⊕ Fin k) (Fin (k + 1) ⊕ Fin k) ℝ :=
  Matrix.fromBlocks (symTridiagBlock₁ X) (symTridiagBlock₂ X)
    (symTridiagBlock₂ X)ᵀ (symTridiagBlock₃ X)

/-- Definitional unfolding of `symTridiagGram`. -/
theorem symTridiagGram_def {k : ℕ} {m : Type*} [Fintype m] (X : Matrix (Fin (k + 1)) m ℝ) :
    symTridiagGram X = Matrix.fromBlocks (symTridiagBlock₁ X) (symTridiagBlock₂ X)
      (symTridiagBlock₂ X)ᵀ (symTridiagBlock₃ X) := by
  rfl

/-- Right-hand-side vector `d` for the symmetric tridiagonal normal system (`Eq:symtrisys`). -/
def symTridiagRHS {k : ℕ} {m : Type*} [Fintype m]
    (X Y : Matrix (Fin (k + 1)) m ℝ) : Fin (k + 1) ⊕ Fin k → ℝ :=
  Sum.elim (fun i ↦ (X * Yᵀ) i i)
    (fun j ↦ (X * Yᵀ) j.castSucc j.succ + (X * Yᵀ) j.succ j.castSucc)

/-- Definitional unfolding of `symTridiagRHS`. -/
theorem symTridiagRHS_def {k : ℕ} {m : Type*} [Fintype m] (X Y : Matrix (Fin (k + 1)) m ℝ) :
    symTridiagRHS X Y = Sum.elim (fun i ↦ (X * Yᵀ) i i)
      (fun j ↦ (X * Yᵀ) j.castSucc j.succ + (X * Yᵀ) j.succ j.castSucc) := by
  rfl

/-- Evaluation of `symTridiagRHS` on diagonal indices. -/
@[simp]
theorem symTridiagRHS_inl {k : ℕ} {m : Type*} [Fintype m] (X Y : Matrix (Fin (k + 1)) m ℝ)
    (i : Fin (k + 1)) :
    symTridiagRHS X Y (Sum.inl i) = (X * Yᵀ) i i := by
  rfl

/-- Evaluation of `symTridiagRHS` on off-diagonal indices. -/
@[simp]
theorem symTridiagRHS_inr {k : ℕ} {m : Type*} [Fintype m] (X Y : Matrix (Fin (k + 1)) m ℝ)
    (j : Fin k) :
    symTridiagRHS X Y (Sum.inr j) = (X * Yᵀ) j.castSucc j.succ + (X * Yᵀ) j.succ j.castSucc := by
  rfl

private def symTridiagDesign {k : ℕ} {m : Type*} (X : Matrix (Fin (k + 1)) m ℝ) :
    Matrix (Fin (k + 1) × m) (Fin (k + 1) ⊕ Fin k) ℝ :=
  Matrix.of fun rt p ↦ match p with
    | Sum.inl i => if rt.1 = i then X i rt.2 else 0
    | Sum.inr j =>
        (if rt.1 = j.castSucc then X j.succ rt.2 else 0) +
        (if rt.1 = j.succ then X j.castSucc rt.2 else 0)

private lemma symTridiag_mul_eq_design_mulVec {k : ℕ} {m : Type*}
    (X : Matrix (Fin (k + 1)) m ℝ) (a : Fin (k + 1) → ℝ) (b : Fin k → ℝ)
    (r : Fin (k + 1)) (t : m) :
    (Matrix.symTridiag (k + 1) a b * X) r t = (symTridiagDesign X *ᵥ Sum.elim a b) (r, t) := by
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, symTridiagDesign,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  have h1 : (∑ i : Fin (k + 1), (if r = i then X i t else 0) * a i) = a r * X r t := by
    rw [Finset.sum_eq_single r]
    · simp [mul_comm]
    · intro i _ hi; simp [hi.symm]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have h2 : (∑ j : Fin k,
      ((if r = j.castSucc then X j.succ t else 0) +
       (if r = j.succ then X j.castSucc t else 0)) * b j) =
      (∑ j : Fin k, if r = j.castSucc then b j * X j.succ t else 0) +
      (∑ j : Fin k, if r = j.succ then b j * X j.castSucc t else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [h1, h2]
  have hL : (∑ j : Fin (k + 1), Matrix.symTridiag (k + 1) a b r j * X j t) =
      a r * X r t +
      (∑ j : Fin (k + 1),
        if r.1 + 1 = j.1 then Matrix.symTridiag (k + 1) a b r j * X j t else 0) +
      (∑ j : Fin (k + 1),
        if j.1 + 1 = r.1 then Matrix.symTridiag (k + 1) a b r j * X j t else 0) := by
    have hdiag : (∑ j : Fin (k + 1), if r = j then a r * X r t else 0) = a r * X r t := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [← hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.symTridiag_def]
    simp only [Matrix.of_apply]
    by_cases hEq : r = j
    · subst hEq; simp
    · by_cases hUp : r.1 + 1 = j.1
      · have hDn : j.1 + 1 ≠ r.1 := by omega
        simp [hEq, hUp, hDn]
      · by_cases hDn : j.1 + 1 = r.1
        · simp [hEq, hUp, hDn]
        · simp [hEq, hUp, hDn]
  rw [hL, add_assoc]
  congr 1
  congr 1
  · by_cases hr : r.1 < k
    · set j0 : Fin k := ⟨r.1, hr⟩
      have hcast : j0.castSucc = r := Fin.ext rfl
      rw [Finset.sum_eq_single j0.succ, Finset.sum_eq_single j0]
      · rw [Matrix.symTridiag_def]
        simp only [hcast, ↓reduceIte, Matrix.of_apply]
        have hne : r ≠ j0.succ := by
          intro h; have := congrArg Fin.val h; simp [j0] at this
        have hup : r.1 + 1 = j0.succ.1 := rfl
        have hidx : (⟨r.1, by omega⟩ : Fin k) = j0 := Fin.ext rfl
        simp [hne, hup, hidx]
      · intro j _ hj
        have hne : r ≠ j.castSucc := fun h ↦ hj (Fin.ext (congrArg Fin.val h).symm)
        simp [hne]
      · intro hj; exact absurd (Finset.mem_univ j0) hj
      · intro j _ hj
        have hne : r.1 + 1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro hj; exact absurd (Finset.mem_univ j0.succ) hj
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro j _
        have hne : r ≠ j.castSucc := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      · intro j _
        have hne : r.1 + 1 ≠ j.1 := by omega
        simp [hne]
  · by_cases hr : 0 < r.1
    · set j0 : Fin k := ⟨r.1 - 1, by omega⟩
      have hsucc : j0.succ = r := Fin.ext (by simp [j0]; omega)
      rw [Finset.sum_eq_single j0.castSucc, Finset.sum_eq_single j0]
      · rw [Matrix.symTridiag_def]
        simp only [hsucc, ↓reduceIte, Matrix.of_apply]
        have hne : r ≠ j0.castSucc := by
          intro h; have := congrArg Fin.val h; simp [j0] at this; omega
        have hdn : j0.1 + 1 = r.1 := by simp [j0]; omega
        have hup : r.1 + 1 ≠ j0.1 := by omega
        simp [hne, hup, hdn]
      · intro j _ hj
        have hne : r ≠ j.succ := by
          intro h; apply hj; apply Fin.ext
          have := congrArg Fin.val h; simp [j0] at this ⊢; omega
        simp [hne]
      · intro hj; exact absurd (Finset.mem_univ j0) hj
      · intro j _ hj
        have hne : j.1 + 1 ≠ r.1 := by
          intro h; apply hj; apply Fin.ext; simp [j0]; omega
        simp [hne]
      · intro hj; exact absurd (Finset.mem_univ j0.castSucc) hj
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro j _
        have hne : r ≠ j.succ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      · intro j _
        have hne : j.1 + 1 ≠ r.1 := by omega
        simp [hne]

private lemma symTridiagDesign_transpose_mul_self {k : ℕ} {m : Type*} [Fintype m]
    (X : Matrix (Fin (k + 1)) m ℝ) :
    (symTridiagDesign X)ᵀ * symTridiagDesign X = symTridiagGram X := by
  ext p q
  cases p with
  | inl i =>
    cases q with
    | inl i' =>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, symTridiagDesign,
        Matrix.of_apply, symTridiagGram_def, Matrix.fromBlocks_apply₁₁, symTridiagBlock₁_apply]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        split_ifs with h
        · subst h; simp
        · simp
      · intro r _ hr; simp [hr]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    | inr j =>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, symTridiagDesign,
        Matrix.of_apply, symTridiagGram_def, Matrix.fromBlocks_apply₁₂, symTridiagBlock₂_apply]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        have hne : j.castSucc ≠ j.succ := by
          intro h; have := congrArg Fin.val h; simp at this
        by_cases h1 : i = j.castSucc
        · subst h1
          simp [hne]
        · by_cases h2 : i = j.succ
          · subst h2
            simp only [h1, ↓reduceIte, zero_add, or_true]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          · simp [h1, h2]
      · intro r _ hr; simp [hr]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  | inr i =>
    cases q with
    | inl j =>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, symTridiagDesign,
        Matrix.of_apply, symTridiagGram_def, Matrix.fromBlocks_apply₂₁, symTridiagBlock₂_apply]
      rw [Finset.sum_comm]
      trans (∑ r : Fin (k + 1), ∑ t : m,
        (if r = j then X j t else 0) *
          ((if r = i.castSucc then X i.succ t else 0) +
           (if r = i.succ then X i.castSucc t else 0)))
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      · rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          have hne : i.castSucc ≠ i.succ := by
            intro h; have := congrArg Fin.val h; simp at this
          by_cases h1 : j = i.castSucc
          · subst h1
            simp [hne]
          · by_cases h2 : j = i.succ
            · subst h2
              simp only [h1, ↓reduceIte, zero_add, or_true]
              exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
            · simp [h1, h2]
        · intro r _ hr; simp [hr]
        · intro hj; exact absurd (Finset.mem_univ j) hj
    | inr j =>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, symTridiagDesign,
        Matrix.of_apply, symTridiagGram_def, Matrix.fromBlocks_apply₂₂, symTridiagBlock₃_apply]
      have hsplit : ∀ r : Fin (k + 1), ∀ t : m,
          ((if r = i.castSucc then X i.succ t else 0) +
            (if r = i.succ then X i.castSucc t else 0)) *
          ((if r = j.castSucc then X j.succ t else 0) +
            (if r = j.succ then X j.castSucc t else 0)) =
          (if r = i.castSucc then if r = j.castSucc then X i.succ t * X j.succ t else 0 else 0) +
          (if r = i.castSucc then if r = j.succ then X i.succ t * X j.castSucc t else 0 else 0) +
          (if r = i.succ then if r = j.castSucc then X i.castSucc t * X j.succ t else 0 else 0) +
          (if r = i.succ then if r = j.succ then X i.castSucc t * X j.castSucc t else 0 else 0) :=
        fun r t ↦ by split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hterm : ∀ u v a b : Fin (k + 1),
          (∑ r : Fin (k + 1), ∑ t : m,
            if r = u then if r = v then X a t * X b t else 0 else 0) =
          if u = v then (X * Xᵀ) a b else 0 := by
        intro u v a b
        rw [Finset.sum_eq_single u]
        · simp only [↓reduceIte]
          split_ifs with h
          · simp [Matrix.mul_apply]
          · simp
        · intro r _ hr; simp [hr]
        · intro hu; exact absurd (Finset.mem_univ u) hu
      rw [hterm, hterm, hterm, hterm]
      have hc1 : (i.castSucc = j.castSucc) ↔ i = j := by
        simp [Fin.ext_iff]
      have hc2 : (i.succ = j.succ) ↔ i = j := by
        simp [Fin.ext_iff]
      have hc3 : (i.castSucc = j.succ) ↔ j.1 + 1 = i.1 := by
        simp [Fin.ext_iff, eq_comm]
      have hc4 : (i.succ = j.castSucc) ↔ i.1 + 1 = j.1 := by
        simp [Fin.ext_iff]
      simp only [hc1, hc2, hc3, hc4]
      split_ifs <;> try omega
      · subst ‹i = j›; simp [Matrix.mul_apply]
      · simp [Matrix.mul_apply]
      · simp [Matrix.mul_apply]
      · ring

private lemma symTridiagDesign_transpose_mulVec_eq_rhs {k : ℕ} {m : Type*} [Fintype m]
    (X Y : Matrix (Fin (k + 1)) m ℝ) :
    (symTridiagDesign X)ᵀ *ᵥ (fun rt : Fin (k + 1) × m ↦ Y rt.1 rt.2) = symTridiagRHS X Y := by
  ext p
  cases p with
  | inl i =>
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
      symTridiagDesign, Matrix.of_apply, symTridiagRHS_inl]
    rw [Finset.sum_eq_single i]
    · simp [Matrix.mul_apply]
    · intro r _ hr; simp [hr]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  | inr j =>
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
      symTridiagDesign, Matrix.of_apply, symTridiagRHS_inr]
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single j.castSucc, Finset.sum_eq_single j.succ]
    · simp only [↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply]
      rw [add_comm]
    · intro r _ hr; simp [hr]
    · intro hj; exact absurd (Finset.mem_univ j.succ) hj
    · intro r _ hr; simp [hr]
    · intro hj; exact absurd (Finset.mem_univ j.castSucc) hj

/-- Symmetry of the block-tridiagonal Gram matrix `symTridiagGram X`. -/
theorem symTridiagGram_isSymm {k : ℕ} {m : Type*} [Fintype m] (X : Matrix (Fin (k + 1)) m ℝ) :
    (symTridiagGram X).IsSymm := by
  rw [← symTridiagDesign_transpose_mul_self, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Positive semidefiniteness of the block-tridiagonal Gram matrix `symTridiagGram X`. -/
theorem symTridiagGram_posSemidef {k : ℕ} {m : Type*} [Fintype m] (X : Matrix (Fin (k + 1)) m ℝ) :
    (symTridiagGram X).PosSemidef := by
  rw [← symTridiagDesign_transpose_mul_self]
  simpa using Matrix.posSemidef_conjTranspose_mul_self (symTridiagDesign X)

/-- Exact quadratic expansion of the symmetric tridiagonal piDMD objective:
`‖Y - Matrix.symTridiag (k + 1) a b * X‖ ^ 2 = c ⬝ᵥ (T *ᵥ c) - 2 * (c ⬝ᵥ d) + ‖Y‖ ^ 2`
where `c = Sum.elim a b`, `T = symTridiagGram X`, and `d = symTridiagRHS X Y`. -/
theorem frobenius_norm_sq_sub_symTridiag_mul {k : ℕ} {m : Type*} [Fintype m]
    (X Y : Matrix (Fin (k + 1)) m ℝ) (a : Fin (k + 1) → ℝ) (b : Fin k → ℝ) :
    ‖Y - Matrix.symTridiag (k + 1) a b * X‖ ^ 2 =
      Sum.elim a b ⬝ᵥ (symTridiagGram X *ᵥ Sum.elim a b) -
        2 * (Sum.elim a b ⬝ᵥ symTridiagRHS X Y) + ‖Y‖ ^ 2 := by
  set M := symTridiagDesign X
  set c := Sum.elim a b
  set y : Fin (k + 1) × m → ℝ := fun rt ↦ Y rt.1 rt.2
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum]
  have h1 : ∑ r : Fin (k + 1), ∑ t : m, ‖(Y - Matrix.symTridiag (k + 1) a b * X) r t‖ ^ 2 =
      ∑ rt : Fin (k + 1) × m, (y rt - (M *ᵥ c) rt) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    simp [y, M, c, symTridiag_mul_eq_design_mulVec, Real.norm_eq_abs, sq_abs]
  have h2 : ∑ r : Fin (k + 1), ∑ t : m, ‖Y r t‖ ^ 2 = ∑ rt : Fin (k + 1) × m, (y rt) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    simp [y, Real.norm_eq_abs, sq_abs]
  have hQ : c ⬝ᵥ (symTridiagGram X *ᵥ c) = ∑ rt : Fin (k + 1) × m, ((M *ᵥ c) rt) ^ 2 := by
    rw [← symTridiagDesign_transpose_mul_self, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    simp [dotProduct, sq, M]
  have hL : c ⬝ᵥ symTridiagRHS X Y = ∑ rt : Fin (k + 1) × m, (M *ᵥ c) rt * y rt := by
    rw [← symTridiagDesign_transpose_mulVec_eq_rhs, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    rfl
  rw [h1, h2, hQ, hL]
  have hexp : ∑ rt : Fin (k + 1) × m, (y rt - (M *ᵥ c) rt) ^ 2 =
      (∑ rt : Fin (k + 1) × m, ((M *ᵥ c) rt) ^ 2) -
        2 * (∑ rt : Fin (k + 1) × m, (M *ᵥ c) rt * y rt) +
        (∑ rt : Fin (k + 1) × m, (y rt) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun rt _ ↦ by ring
  exact hexp

/-- Optimality characterization for symmetric tridiagonal piDMD (`Eq:symtrisys`):
`Matrix.symTridiag (k + 1) a b` minimizes `‖Y - A * X‖` over symmetric tridiagonal matrices iff
`T *ᵥ Sum.elim a b = d`. -/
theorem isPiDMDMin_symTridiag_iff {k : ℕ} {m : Type*} [Fintype m]
    (X Y : Matrix (Fin (k + 1)) m ℝ) (a : Fin (k + 1) → ℝ) (b : Fin k → ℝ) :
    IsPiDMDMin {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ | A.IsSymm ∧ A.IsTridiagonal} X Y
      (Matrix.symTridiag (k + 1) a b) ↔
      symTridiagGram X *ᵥ Sum.elim a b = symTridiagRHS X Y := by
  set T := symTridiagGram X
  set d := symTridiagRHS X Y
  set c := Sum.elim a b
  have hTsym : Tᵀ = T := symTridiagGram_isSymm X
  have hTpsd : T.PosSemidef := symTridiagGram_posSemidef X
  have hdiff : ∀ (a' : Fin (k + 1) → ℝ) (b' : Fin k → ℝ),
      ‖Y - Matrix.symTridiag (k + 1) a' b' * X‖ ^ 2 -
        ‖Y - Matrix.symTridiag (k + 1) a b * X‖ ^ 2 =
      (Sum.elim a' b' - c) ⬝ᵥ (T *ᵥ (Sum.elim a' b' - c)) +
        2 * ((Sum.elim a' b' - c) ⬝ᵥ (T *ᵥ c - d)) := by
    intro a' b'
    set c' := Sum.elim a' b'
    rw [frobenius_norm_sq_sub_symTridiag_mul X Y a' b',
      frobenius_norm_sq_sub_symTridiag_mul X Y a b]
    have hsym : c ⬝ᵥ (T *ᵥ c') = c' ⬝ᵥ (T *ᵥ c) := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hTsym]
    have h1 : (c' - c) ⬝ᵥ (T *ᵥ (c' - c)) =
        c' ⬝ᵥ (T *ᵥ c') - 2 * (c' ⬝ᵥ (T *ᵥ c)) + c ⬝ᵥ (T *ᵥ c) := by
      rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym]
      ring
    have h2 : (c' - c) ⬝ᵥ (T *ᵥ c - d) =
        c' ⬝ᵥ (T *ᵥ c) - c' ⬝ᵥ d - c ⬝ᵥ (T *ᵥ c) + c ⬝ᵥ d := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
      ring
    rw [h1, h2]
    ring
  rw [isPiDMDMin_iff]
  constructor
  · rintro ⟨_, hmin⟩
    set r := T *ᵥ c - d
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (r ⬝ᵥ (T *ᵥ r)) + 2 * t * (r ⬝ᵥ r) := by
      intro t
      set a' := fun i ↦ a i + t * r (Sum.inl i)
      set b' := fun j ↦ b j + t * r (Sum.inr j)
      have hsub : Sum.elim a' b' - c = t • r := by
        ext p
        cases p <;> simp [a', b', c]
      have hle := hmin (Matrix.symTridiag (k + 1) a' b')
        ⟨Matrix.isSymm_symTridiag (k + 1) a' b', symTridiag_isTridiagonal a' b'⟩
      have hsq : 0 ≤ ‖Y - Matrix.symTridiag (k + 1) a' b' * X‖ ^ 2 -
          ‖Y - Matrix.symTridiag (k + 1) a b * X‖ ^ 2 := by
        nlinarith [norm_nonneg (Y - Matrix.symTridiag (k + 1) a b * X),
          norm_nonneg (Y - Matrix.symTridiag (k + 1) a' b' * X)]
      rw [hdiff a' b', hsub, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, smul_eq_mul, smul_eq_mul] at hsq
      linarith
    have hrr_nn : 0 ≤ r ⬝ᵥ r :=
      Finset.sum_nonneg fun p _ ↦ mul_self_nonneg (r p)
    have hrr0 : r ⬝ᵥ r = 0 := by
      by_contra hne
      have _hpos : 0 < r ⬝ᵥ r := lt_of_le_of_ne hrr_nn (Ne.symm hne)
      have hTr_nn : 0 ≤ r ⬝ᵥ (T *ᵥ r) := by
        simpa using hTpsd.dotProduct_mulVec_nonneg r
      set t := -(r ⬝ᵥ r) / (r ⬝ᵥ (T *ᵥ r) + 1)
      have hden : 0 < r ⬝ᵥ (T *ᵥ r) + 1 := by linarith
      have ht := hquad t
      have hcalc : t ^ 2 * (r ⬝ᵥ (T *ᵥ r)) + 2 * t * (r ⬝ᵥ r) =
          -((r ⬝ᵥ r) ^ 2 * (r ⬝ᵥ (T *ᵥ r) + 2)) / (r ⬝ᵥ (T *ᵥ r) + 1) ^ 2 := by
        simp only [t]
        field_simp [hden.ne']
        ring
      rw [hcalc] at ht
      have hnum : 0 < (r ⬝ᵥ r) ^ 2 * (r ⬝ᵥ (T *ᵥ r) + 2) := by positivity
      have hden2 : 0 < (r ⬝ᵥ (T *ᵥ r) + 1) ^ 2 := by positivity
      have hneg : -((r ⬝ᵥ r) ^ 2 * (r ⬝ᵥ (T *ᵥ r) + 2)) / (r ⬝ᵥ (T *ᵥ r) + 1) ^ 2 < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden2
      linarith
    have hr0 : r = 0 := by
      ext p
      have hsum0 : ∑ q, r q * r q = 0 := hrr0
      have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ mul_self_nonneg (r q)).mp hsum0 p
        (Finset.mem_univ p)
      exact mul_self_eq_zero.mp hp0
    exact sub_eq_zero.mp hr0
  · intro hTc
    refine ⟨⟨Matrix.isSymm_symTridiag (k + 1) a b, symTridiag_isTridiagonal a b⟩, fun B hB ↦ ?_⟩
    rcases isSymm_and_isTridiagonal_iff_exists_symTridiag.mp hB with ⟨a', b', rfl⟩
    have hge : 0 ≤ ‖Y - Matrix.symTridiag (k + 1) a' b' * X‖ ^ 2 -
        ‖Y - Matrix.symTridiag (k + 1) a b * X‖ ^ 2 := by
      rw [hdiff a' b', hTc, sub_self, dotProduct_zero, mul_zero, add_zero]
      simpa using hTpsd.dotProduct_mulVec_nonneg (Sum.elim a' b' - c)
    nlinarith [norm_nonneg (Y - Matrix.symTridiag (k + 1) a b * X),
      norm_nonneg (Y - Matrix.symTridiag (k + 1) a' b' * X)]

/-- The symmetric tridiagonal normal system `symTridiagGram X *ᵥ c = symTridiagRHS X Y` is always
consistent and solved by `(symTridiagGram X).pinv *ᵥ symTridiagRHS X Y`. -/
theorem symTridiagGram_mulVec_pinv_rhs {k : ℕ} {m : Type*} [Fintype m]
    (X Y : Matrix (Fin (k + 1)) m ℝ) :
    symTridiagGram X *ᵥ ((symTridiagGram X).pinv *ᵥ symTridiagRHS X Y) = symTridiagRHS X Y := by
  rw [← (Matrix.isMoorePenroseInverse_pinv (symTridiagGram X)).isInnerInverse.exists_mulVec_eq_iff]
  set M := symTridiagDesign X
  set y : Fin (k + 1) × m → ℝ := fun rt ↦ Y rt.1 rt.2
  refine ⟨M.pinv *ᵥ y, ?_⟩
  rw [← symTridiagDesign_transpose_mul_self, ← symTridiagDesign_transpose_mulVec_eq_rhs,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hHerm : (M * M.pinv)ᵀ = M * M.pinv := by
    simpa using M.isHermitian_mul_pinv.eq
  have hMM : Mᵀ * (M * M.pinv) = Mᵀ := by
    calc
      Mᵀ * (M * M.pinv) = Mᵀ * (M * M.pinv)ᵀ := by rw [hHerm]
      _ = (M * M.pinv * M)ᵀ := by rw [← Matrix.transpose_mul]
      _ = Mᵀ := by rw [Matrix.mul_pinv_mul_self]
  rw [hMM]

/-- Closed-form symmetric tridiagonal piDMD solution constructed from
`c = (symTridiagGram X).pinv *ᵥ symTridiagRHS X Y`. -/
noncomputable def symTridiagPiDMD {k : ℕ} {m : Type*} [Fintype m]
    (X Y : Matrix (Fin (k + 1)) m ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  let c := (symTridiagGram X).pinv *ᵥ symTridiagRHS X Y
  Matrix.symTridiag (k + 1) (c ∘ Sum.inl) (c ∘ Sum.inr)

/-- Definitional unfolding of `symTridiagPiDMD`. -/
theorem symTridiagPiDMD_def {k : ℕ} {m : Type*} [Fintype m] (X Y : Matrix (Fin (k + 1)) m ℝ) :
    symTridiagPiDMD X Y =
      Matrix.symTridiag (k + 1) (((symTridiagGram X).pinv *ᵥ symTridiagRHS X Y) ∘ Sum.inl)
        (((symTridiagGram X).pinv *ᵥ symTridiagRHS X Y) ∘ Sum.inr) := by
  rfl

/-- `symTridiagPiDMD X Y` solves the symmetric tridiagonal piDMD problem (`Ap:localSym`). -/
theorem isPiDMDMin_symTridiagPiDMD {k : ℕ} {m : Type*} [Fintype m]
    (X Y : Matrix (Fin (k + 1)) m ℝ) :
    IsPiDMDMin {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ | A.IsSymm ∧ A.IsTridiagonal} X Y
      (symTridiagPiDMD X Y) := by
  rw [symTridiagPiDMD_def, isPiDMDMin_symTridiag_iff]
  have hsum : Sum.elim (((symTridiagGram X).pinv *ᵥ symTridiagRHS X Y) ∘ Sum.inl)
      (((symTridiagGram X).pinv *ᵥ symTridiagRHS X Y) ∘ Sum.inr) =
      (symTridiagGram X).pinv *ᵥ symTridiagRHS X Y := by
    ext p; cases p <;> rfl
  rw [hsum]
  exact symTridiagGram_mulVec_pinv_rhs X Y

/-! ### 2. Unbiasedness Under Zero-Mean Noise in `Y` (`Ap:localTLS`) -/

/-- Additivity of `symTridiagRHS` in the target snapshot matrix `Y`. -/
theorem symTridiagRHS_add_right {k : ℕ} {m : Type*} [Fintype m]
    (X Y₁ Y₂ : Matrix (Fin (k + 1)) m ℝ) :
    symTridiagRHS X (Y₁ + Y₂) = symTridiagRHS X Y₁ + symTridiagRHS X Y₂ := by
  ext p
  cases p with
  | inl i =>
    simp [symTridiagRHS_inl, Matrix.transpose_add, Matrix.mul_add]
  | inr j =>
    simp only [symTridiagRHS_inr, Pi.add_apply, Matrix.transpose_add, Matrix.mul_add,
      Matrix.add_apply]
    ring

/-- Additivity of `symTridiagPiDMD` in the target snapshot matrix `Y`. -/
theorem symTridiagPiDMD_add_right {k : ℕ} {m : Type*} [Fintype m]
    (X Y₁ Y₂ : Matrix (Fin (k + 1)) m ℝ) :
    symTridiagPiDMD X (Y₁ + Y₂) = symTridiagPiDMD X Y₁ + symTridiagPiDMD X Y₂ := by
  rw [symTridiagPiDMD_def, symTridiagPiDMD_def, symTridiagPiDMD_def, Matrix.symTridiag_add,
    symTridiagRHS_add_right, Matrix.mulVec_add]
  rfl

/-- Exact recovery for symmetric tridiagonal piDMD: when `symTridiagGram X` is invertible and
`Y = Matrix.symTridiag (k + 1) a b * X`, `symTridiagPiDMD X Y = Matrix.symTridiag (k + 1) a b`. -/
theorem symTridiagPiDMD_mul_eq_self {k : ℕ} {m : Type*} [Fintype m]
    {X : Matrix (Fin (k + 1)) m ℝ} (hunit : IsUnit (symTridiagGram X))
    (a : Fin (k + 1) → ℝ) (b : Fin k → ℝ) :
    symTridiagPiDMD X (Matrix.symTridiag (k + 1) a b * X) = Matrix.symTridiag (k + 1) a b := by
  have hmin : IsPiDMDMin {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ | A.IsSymm ∧ A.IsTridiagonal}
      X (Matrix.symTridiag (k + 1) a b * X) (Matrix.symTridiag (k + 1) a b) := by
    rw [isPiDMDMin_iff]
    exact ⟨⟨Matrix.isSymm_symTridiag (k + 1) a b, symTridiag_isTridiagonal a b⟩,
      fun B _ ↦ by simp⟩
  have hnorm := (isPiDMDMin_symTridiag_iff X (Matrix.symTridiag (k + 1) a b * X) a b).mp hmin
  have hsol := symTridiagGram_mulVec_pinv_rhs X (Matrix.symTridiag (k + 1) a b * X)
  have hinv : (symTridiagGram X)⁻¹ * symTridiagGram X = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hc : (symTridiagGram X).pinv *ᵥ symTridiagRHS X (Matrix.symTridiag (k + 1) a b * X) =
      Sum.elim a b := by
    have hmul : symTridiagGram X *ᵥ
        ((symTridiagGram X).pinv *ᵥ symTridiagRHS X (Matrix.symTridiag (k + 1) a b * X)) =
        symTridiagGram X *ᵥ Sum.elim a b := hsol.trans hnorm.symm
    have h := congrArg ((symTridiagGram X)⁻¹ *ᵥ ·) hmul
    simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hinv, Matrix.one_mul,
      Matrix.one_mulVec] using h
  rw [symTridiagPiDMD_def, hc]
  rfl

private lemma integrable_and_integral_zero_symTridiagRHS {k : ℕ} {m Ω : Type*} [Fintype m]
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    (X : Matrix (Fin (k + 1)) m ℝ) {E : Ω → Matrix (Fin (k + 1)) m ℝ}
    (hInt : ∀ i j, MeasureTheory.Integrable (fun ω ↦ E ω i j) P)
    (hMean : ∀ i j, ∫ ω, E ω i j ∂P = 0) (p : Fin (k + 1) ⊕ Fin k) :
    MeasureTheory.Integrable (fun ω ↦ symTridiagRHS X (E ω) p) P ∧
      ∫ ω, symTridiagRHS X (E ω) p ∂P = 0 := by
  have hmul : ∀ u v : Fin (k + 1),
      MeasureTheory.Integrable (fun ω ↦ (X * (E ω)ᵀ) u v) P ∧
        ∫ ω, (X * (E ω)ᵀ) u v ∂P = 0 := by
    intro u v
    have hfun : (fun ω ↦ (X * (E ω)ᵀ) u v) = fun ω ↦ ∑ t : m, X u t * E ω v t := by
      ext ω; simp [Matrix.mul_apply]
    rw [hfun]
    refine ⟨MeasureTheory.integrable_finsetSum _ fun t _ ↦ (hInt v t).const_mul (X u t), ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun t _ ↦ (hInt v t).const_mul (X u t)]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, hMean v t, mul_zero]
  cases p with
  | inl i =>
    simpa only [symTridiagRHS_inl] using hmul i i
  | inr j =>
    have h1 := hmul j.castSucc j.succ
    have h2 := hmul j.succ j.castSucc
    simp only [symTridiagRHS_inr]
    exact ⟨h1.1.add h2.1, by rw [MeasureTheory.integral_add h1.1 h2.1, h1.2, h2.2, add_zero]⟩

/-- Entrywise integrability of `symTridiagPiDMD X (E ω)` when every entry of `E` is integrable
(`Ap:localTLS`). -/
theorem integrable_symTridiagPiDMD_noise {k : ℕ} {m Ω : Type*} [Fintype m]
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    (X : Matrix (Fin (k + 1)) m ℝ) {E : Ω → Matrix (Fin (k + 1)) m ℝ}
    (hInt : ∀ i j, MeasureTheory.Integrable (fun ω ↦ E ω i j) P)
    (i j : Fin (k + 1)) :
    MeasureTheory.Integrable (fun ω ↦ symTridiagPiDMD X (E ω) i j) P := by
  have hRHS : ∀ p : Fin (k + 1) ⊕ Fin k,
      MeasureTheory.Integrable (fun ω ↦ symTridiagRHS X (E ω) p) P := by
    intro p
    have hmul : ∀ u v : Fin (k + 1),
        MeasureTheory.Integrable (fun ω ↦ (X * (E ω)ᵀ) u v) P := by
      intro u v
      have hfun : (fun ω ↦ (X * (E ω)ᵀ) u v) = fun ω ↦ ∑ t : m, X u t * E ω v t := by
        ext ω; simp [Matrix.mul_apply]
      rw [hfun]
      exact MeasureTheory.integrable_finsetSum _ fun t _ ↦ (hInt v t).const_mul (X u t)
    cases p with
    | inl r => simpa only [symTridiagRHS_inl] using hmul r r
    | inr r =>
      simp only [symTridiagRHS_inr]
      exact (hmul r.castSucc r.succ).add (hmul r.succ r.castSucc)
  have hc : ∀ q : Fin (k + 1) ⊕ Fin k,
      MeasureTheory.Integrable
        (fun ω ↦ ((symTridiagGram X).pinv *ᵥ symTridiagRHS X (E ω)) q) P := by
    intro q
    have hfun : (fun ω ↦ ((symTridiagGram X).pinv *ᵥ symTridiagRHS X (E ω)) q) =
        fun ω ↦ ∑ p : Fin (k + 1) ⊕ Fin k,
          (symTridiagGram X).pinv q p * symTridiagRHS X (E ω) p := by
      ext ω; simp [Matrix.mulVec, dotProduct]
    rw [hfun]
    exact MeasureTheory.integrable_finsetSum _ fun p _ ↦ (hRHS p).const_mul _
  simp_rw [symTridiagPiDMD_def, Matrix.symTridiag_def, Matrix.of_apply]
  split_ifs with h1 h2 h3
  · exact hc (Sum.inl i)
  · exact hc (Sum.inr ⟨i.1, by omega⟩)
  · exact hc (Sum.inr ⟨j.1, by omega⟩)
  · exact MeasureTheory.integrable_zero Ω ℝ P

/-- Entrywise unbiasedness of symmetric tridiagonal piDMD under zero-mean noise in `Y`
(`Ap:localTLS`): for deterministic `X` and integrable zero-mean random noise `E`,
`∫ ω, symTridiagPiDMD X (E ω) i j ∂P = 0`. -/
theorem integral_symTridiagPiDMD_noise_eq_zero {k : ℕ} {m Ω : Type*} [Fintype m]
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    (X : Matrix (Fin (k + 1)) m ℝ) {E : Ω → Matrix (Fin (k + 1)) m ℝ}
    (hInt : ∀ i j, MeasureTheory.Integrable (fun ω ↦ E ω i j) P)
    (hMean : ∀ i j, ∫ ω, E ω i j ∂P = 0) (i j : Fin (k + 1)) :
    ∫ ω, symTridiagPiDMD X (E ω) i j ∂P = 0 := by
  have hc : ∀ q : Fin (k + 1) ⊕ Fin k,
      ∫ ω, ((symTridiagGram X).pinv *ᵥ symTridiagRHS X (E ω)) q ∂P = 0 := by
    intro q
    have hfun : (fun ω ↦ ((symTridiagGram X).pinv *ᵥ symTridiagRHS X (E ω)) q) =
        fun ω ↦ ∑ p : Fin (k + 1) ⊕ Fin k,
          (symTridiagGram X).pinv q p * symTridiagRHS X (E ω) p := by
      ext ω; simp [Matrix.mulVec, dotProduct]
    rw [hfun, MeasureTheory.integral_finsetSum _ fun p _ ↦
      (integrable_and_integral_zero_symTridiagRHS X hInt hMean p).1.const_mul _]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [MeasureTheory.integral_const_mul,
      (integrable_and_integral_zero_symTridiagRHS X hInt hMean p).2, mul_zero]
  simp_rw [symTridiagPiDMD_def, Matrix.symTridiag_def, Matrix.of_apply]
  split_ifs with h1 h2 h3
  · exact hc (Sum.inl i)
  · exact hc (Sum.inr ⟨i.1, by omega⟩)
  · exact hc (Sum.inr ⟨j.1, by omega⟩)
  · exact MeasureTheory.integral_zero Ω ℝ

/-- Entrywise unbiasedness of symmetric tridiagonal piDMD with additive zero-mean noise in `Y`
under a probability measure (`Ap:localTLS`). -/
theorem integral_symTridiagPiDMD_add_noise {k : ℕ} {m Ω : Type*} [Fintype m]
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    (X Y : Matrix (Fin (k + 1)) m ℝ) {E : Ω → Matrix (Fin (k + 1)) m ℝ}
    (hInt : ∀ i j, MeasureTheory.Integrable (fun ω ↦ E ω i j) P)
    (hMean : ∀ i j, ∫ ω, E ω i j ∂P = 0) (i j : Fin (k + 1)) :
    ∫ ω, symTridiagPiDMD X (Y + E ω) i j ∂P = symTridiagPiDMD X Y i j := by
  have hfun : (fun ω ↦ symTridiagPiDMD X (Y + E ω) i j) =
      fun ω ↦ symTridiagPiDMD X Y i j + symTridiagPiDMD X (E ω) i j := by
    ext ω; simp [symTridiagPiDMD_add_right]
  rw [hfun, MeasureTheory.integral_add (MeasureTheory.integrable_const _)
    (integrable_symTridiagPiDMD_noise X hInt i j), MeasureTheory.integral_const,
    MeasureTheory.probReal_univ, one_smul, integral_symTridiagPiDMD_noise_eq_zero X hInt hMean,
    add_zero]

/-! ### 3. Formalization Note #4 Counterexample (`Ap:localSym`) -/

/-- Literal printed `4 × 3` block `T₂` from `Ap:localSym`, which prints `x̃₄ᵀ x̃₃` instead of
`x̃₃ᵀ x̃₂` at 1-indexed entry `(3, 2)` (0-indexed `(2, 1)`). -/
def symTridiagPaperBlock₂ {m : Type*} [Fintype m] (X : Matrix (Fin 4) m ℝ) :
    Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 2 ∧ j = 1 then (X * Xᵀ) 2 3 else symTridiagBlock₂ X i j

/-- Definitional unfolding of `symTridiagPaperBlock₂`. -/
theorem symTridiagPaperBlock₂_def {m : Type*} [Fintype m] (X : Matrix (Fin 4) m ℝ) :
    symTridiagPaperBlock₂ X = Matrix.of fun i j ↦
      if i = 2 ∧ j = 1 then (X * Xᵀ) 2 3 else symTridiagBlock₂ X i j := by
  rfl

/-- Literal printed `3 × 3` block `T₃` from `Ap:localSym`, which prints `x̃₄ᵀ x̃₃` at 1-indexed
entries `(2, 3)`, `(3, 2)`, and `(3, 3)` (0-indexed `(1, 2)`, `(2, 1)`, and `(2, 2)`). -/
def symTridiagPaperBlock₃ {m : Type*} [Fintype m] (X : Matrix (Fin 4) m ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then (X * Xᵀ) 2 3
    else symTridiagBlock₃ X i j

/-- Definitional unfolding of `symTridiagPaperBlock₃`. -/
theorem symTridiagPaperBlock₃_def {m : Type*} [Fintype m] (X : Matrix (Fin 4) m ℝ) :
    symTridiagPaperBlock₃ X = Matrix.of fun i j ↦
      if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then (X * Xᵀ) 2 3
      else symTridiagBlock₃ X i j := by
  rfl

/-- Literal printed `7 × 7` block matrix `T` from `Ap:localSym` for `n = 4`. -/
def symTridiagPaperGram {m : Type*} [Fintype m] (X : Matrix (Fin 4) m ℝ) :
    Matrix (Fin 4 ⊕ Fin 3) (Fin 4 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks (symTridiagBlock₁ X) (symTridiagPaperBlock₂ X)
    (symTridiagPaperBlock₂ X)ᵀ (symTridiagPaperBlock₃ X)

/-- Definitional unfolding of `symTridiagPaperGram`. -/
theorem symTridiagPaperGram_def {m : Type*} [Fintype m] (X : Matrix (Fin 4) m ℝ) :
    symTridiagPaperGram X = Matrix.fromBlocks (symTridiagBlock₁ X) (symTridiagPaperBlock₂ X)
      (symTridiagPaperBlock₂ X)ᵀ (symTridiagPaperBlock₃ X) := by
  rfl

/-- Formalization Note #4 counterexample: on a concrete invertible `4 × 4` matrix `X`, all three
printed index typos in `T₂` and `T₃` disagree with the true Gram entries, the literal printed
matrix `symTridiagPaperGram X` fails positive semidefiniteness, and the exact zero-residual
symmetric tridiagonal minimizer fails the literal printed linear system. -/
theorem erratum_symTridiag_printed_blocks_counterexample :
    ∃ (X Y : Matrix (Fin 4) (Fin 4) ℝ) (a : Fin 4 → ℝ) (b : Fin 3 → ℝ),
      X.det ≠ 0 ∧
      symTridiagPaperBlock₂ X 2 1 ≠ symTridiagBlock₂ X 2 1 ∧
      symTridiagPaperBlock₃ X 1 2 ≠ symTridiagBlock₃ X 1 2 ∧
      symTridiagPaperBlock₃ X 2 2 ≠ symTridiagBlock₃ X 2 2 ∧
      ¬ (symTridiagPaperGram X).PosSemidef ∧
      IsPiDMDMin {A : Matrix (Fin 4) (Fin 4) ℝ | A.IsSymm ∧ A.IsTridiagonal} X Y
        (Matrix.symTridiag 4 a b) ∧
      symTridiagPaperGram X *ᵥ Sum.elim a b ≠ symTridiagRHS X Y := by
  let X : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 3, 1]]
  let a : Fin 4 → ℝ := 0
  let b : Fin 3 → ℝ := ![0, 0, 1]
  let Y : Matrix (Fin 4) (Fin 4) ℝ := Matrix.symTridiag 4 a b * X
  have hG11 : (X * Xᵀ) 1 1 = 1 := by
    simp [X, Matrix.mul_apply, Fin.sum_univ_four]
  have hG12 : (X * Xᵀ) 1 2 = 0 := by
    simp [X, Matrix.mul_apply, Fin.sum_univ_four]
  have hG13 : (X * Xᵀ) 1 3 = 0 := by
    simp [X, Matrix.mul_apply, Fin.sum_univ_four]
  have hG22 : (X * Xᵀ) 2 2 = 1 := by
    simp [X, Matrix.mul_apply, Fin.sum_univ_four]
  have hG23 : (X * Xᵀ) 2 3 = 3 := by
    simp [X, Matrix.mul_apply, Fin.sum_univ_four]
  have hG33 : (X * Xᵀ) 3 3 = 10 := by
    simp [X, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
  have hB3_12 : symTridiagBlock₃ X 1 2 = 0 := by
    rw [symTridiagBlock₃_apply]
    have hne : (1 : Fin 3) ≠ 2 := by decide
    have hup : (1 : Fin 3).1 + 1 = (2 : Fin 3).1 := rfl
    simp only [hne, ↓reduceIte, hup]
    exact hG13
  have hB3_22 : symTridiagBlock₃ X 2 2 = 11 := by
    rw [symTridiagBlock₃_apply]
    simp only [↓reduceIte]
    change (X * Xᵀ) 3 3 + (X * Xᵀ) 2 2 = 11
    rw [hG33, hG22]; norm_num
  have hPB3_11 : symTridiagPaperBlock₃ X 1 1 = 2 := by
    rw [symTridiagPaperBlock₃_def]; simp; norm_num [hG22, hG11]
  have hPB3_12 : symTridiagPaperBlock₃ X 1 2 = 3 := by
    rw [symTridiagPaperBlock₃_def]; simp [hG23]
  have hPB3_21 : symTridiagPaperBlock₃ X 2 1 = 3 := by
    rw [symTridiagPaperBlock₃_def]; simp [hG23]
  have hPB3_22 : symTridiagPaperBlock₃ X 2 2 = 3 := by
    rw [symTridiagPaperBlock₃_def]; simp [hG23]
  refine ⟨X, Y, a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have htri : X.BlockTriangular OrderDual.toDual := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [X]
    rw [Matrix.det_of_isLowerTriangular X htri]
    simp [X, Fin.prod_univ_four]
  · rw [symTridiagPaperBlock₂_def]
    simp only [Matrix.of_apply, and_self, ↓reduceIte, symTridiagBlock₂_apply]
    have hmem : (2 : Fin 4) = (1 : Fin 3).castSucc ∨ (2 : Fin 4) = (1 : Fin 3).succ := by decide
    simp only [hmem, ↓reduceIte]
    change (X * Xᵀ) 2 3 ≠ (X * Xᵀ) 1 2
    rw [hG23, hG12]; norm_num
  · rw [hPB3_12, hB3_12]; norm_num
  · rw [hPB3_22, hB3_22]; norm_num
  · intro hpsd
    let v : Fin 4 ⊕ Fin 3 → ℝ := Sum.elim 0 ![0, 1, -1]
    have hnn : 0 ≤ v ⬝ᵥ (symTridiagPaperGram X *ᵥ v) := by
      simpa using hpsd.dotProduct_mulVec_nonneg v
    have hval : v ⬝ᵥ (symTridiagPaperGram X *ᵥ v) = -1 := by
      simp only [v, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, symTridiagPaperGram_def,
        Matrix.fromBlocks_apply₂₂, Fin.sum_univ_three]
      norm_num [hPB3_11, hPB3_12, hPB3_21, hPB3_22]
    linarith
  · rw [isPiDMDMin_iff]
    refine ⟨⟨Matrix.isSymm_symTridiag 4 a b, symTridiag_isTridiagonal a b⟩, fun B _ ↦ ?_⟩
    simp [Y]
  · intro heq
    have hlast := congrFun heq (Sum.inr 2)
    have hL : (symTridiagPaperGram X *ᵥ Sum.elim a b) (Sum.inr 2) = 3 := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        a, b, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, symTridiagPaperGram_def,
        Matrix.fromBlocks_apply₂₂, Fin.sum_univ_three]
      norm_num [hPB3_22]
    have hR : symTridiagRHS X Y (Sum.inr 2) = 11 := by
      have htrue := (isPiDMDMin_symTridiag_iff X Y a b).mp (by
        rw [isPiDMDMin_iff]
        exact ⟨⟨Matrix.isSymm_symTridiag 4 a b, symTridiag_isTridiagonal a b⟩,
          fun B _ ↦ by simp [Y]⟩)
      rw [← htrue]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        a, b, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, symTridiagGram_def,
        Matrix.fromBlocks_apply₂₂, Fin.sum_univ_three]
      norm_num [hG33, hG22]
    linarith

/-! ### 4. Non-Vacuity Witness -/

/-- Non-vacuity witness for symmetric tridiagonal piDMD: a nontrivial `3 × 3` symmetric
tridiagonal matrix with nonzero off-diagonal entries satisfies `symTridiagGram X *ᵥ c = d` and
minimizes the symmetric tridiagonal piDMD objective. -/
theorem exists_symTridiagPiDMD_witness :
    ∃ (X Y : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3 → ℝ) (b : Fin 2 → ℝ),
      X ≠ 0 ∧ b 0 ≠ 0 ∧
        IsPiDMDMin {A : Matrix (Fin 3) (Fin 3) ℝ | A.IsSymm ∧ A.IsTridiagonal} X Y
          (Matrix.symTridiag 3 a b) ∧
        symTridiagGram X *ᵥ Sum.elim a b = symTridiagRHS X Y := by
  let a : Fin 3 → ℝ := ![2, -1, 3]
  let b : Fin 2 → ℝ := ![1, 2]
  let Y : Matrix (Fin 3) (Fin 3) ℝ := Matrix.symTridiag 3 a b
  refine ⟨1, Y, a, b, ?_, by simp [b], ?_, ?_⟩
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
    norm_num at h00
  · rw [isPiDMDMin_iff]
    exact ⟨⟨Matrix.isSymm_symTridiag 3 a b, symTridiag_isTridiagonal a b⟩, fun B _ ↦ by simp [Y]⟩
  · rw [← isPiDMDMin_symTridiag_iff, isPiDMDMin_iff]
    exact ⟨⟨Matrix.isSymm_symTridiag 3 a b, symTridiag_isTridiagonal a b⟩, fun B _ ↦ by simp [Y]⟩

end

end Papers.arxiv_2112_04307
