module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adolfas Dargys, Arturas Acus, "Exponentials
   of general multivector (MV) in 3D Clifford algebras", arXiv:2104.01905,
   https://arxiv.org/abs/2104.01905. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01905.Basic

import Mathlib.Tactic.Ring

/-!
# Coordinate Multiplication and Involutions in 3D Clifford Algebras

This module establishes the full coordinate multiplication rule `mkMV_mul`, basis square and
pseudoscalar identities, and coordinate formulas for `gradeInvolution`, `reversion`, and
`cliffordConjugate` in any 3D real Clifford algebra `CliffordAlgebra (TauCeti.realCliffordForm p q)`
with `p + q = 3`.

## Main declarations

- `Papers.arxiv_2104_01905.sigWeight₀`, `sigWeight₁`, `sigWeight₂`: signature weights
  `e₁^2, e₂^2, e₃^2 ∈ {1, -1}` and their values for `(0, 3)`, `(3, 0)`, `(1, 2)`, `(2, 1)`.
- `Papers.arxiv_2104_01905.mkMV_mul`: closed coordinate formula for the geometric product of two
  general multivectors in `Cl(p, q)` (`p + q = 3`).
- `Papers.arxiv_2104_01905.pseudoscalarI_sq`, `pseudoscalarI_commute`: pseudoscalar square and
  centrality in 3D Clifford algebras.
- `Papers.arxiv_2104_01905.gradeInvolution_mkMV`, `reversion_mkMV`, `cliffordConjugate_mkMV`:
  coordinate formulas for the three main Clifford involutions.
-/

public section

open CliffordAlgebra TauCeti

namespace Papers.arxiv_2104_01905

/-! ### 1. Signature Weights and Basis Squares -/

/-- Signature weight `s₁ = e₁^2` in `CliffordAlgebra (realCliffordForm p q)` (`p + q = 3`). -/
noncomputable def sigWeight₀ (p q : ℕ) (hpq : p + q = 3) : ℝ :=
  realCliffordWeight p q ((0 : Fin 3).cast hpq.symm)

theorem sigWeight₀_def (p q : ℕ) (hpq : p + q = 3) :
    sigWeight₀ p q hpq = realCliffordWeight p q ((0 : Fin 3).cast hpq.symm) := by
  unfold sigWeight₀; rfl

/-- Signature weight `s₂ = e₂^2` in `CliffordAlgebra (realCliffordForm p q)` (`p + q = 3`). -/
noncomputable def sigWeight₁ (p q : ℕ) (hpq : p + q = 3) : ℝ :=
  realCliffordWeight p q ((1 : Fin 3).cast hpq.symm)

theorem sigWeight₁_def (p q : ℕ) (hpq : p + q = 3) :
    sigWeight₁ p q hpq = realCliffordWeight p q ((1 : Fin 3).cast hpq.symm) := by
  unfold sigWeight₁; rfl

/-- Signature weight `s₃ = e₃^2` in `CliffordAlgebra (realCliffordForm p q)` (`p + q = 3`). -/
noncomputable def sigWeight₂ (p q : ℕ) (hpq : p + q = 3) : ℝ :=
  realCliffordWeight p q ((2 : Fin 3).cast hpq.symm)

theorem sigWeight₂_def (p q : ℕ) (hpq : p + q = 3) :
    sigWeight₂ p q hpq = realCliffordWeight p q ((2 : Fin 3).cast hpq.symm) := by
  unfold sigWeight₂; rfl

theorem sigWeight_03 :
    sigWeight₀ 0 3 rfl = -1 ∧ sigWeight₁ 0 3 rfl = -1 ∧ sigWeight₂ 0 3 rfl = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sigWeight₀_def]; exact realCliffordWeight_of_le (by decide)
  · rw [sigWeight₁_def]; exact realCliffordWeight_of_le (by decide)
  · rw [sigWeight₂_def]; exact realCliffordWeight_of_le (by decide)

theorem sigWeight_30 :
    sigWeight₀ 3 0 rfl = 1 ∧ sigWeight₁ 3 0 rfl = 1 ∧ sigWeight₂ 3 0 rfl = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sigWeight₀_def]; exact realCliffordWeight_of_lt (by decide)
  · rw [sigWeight₁_def]; exact realCliffordWeight_of_lt (by decide)
  · rw [sigWeight₂_def]; exact realCliffordWeight_of_lt (by decide)

theorem sigWeight_12 :
    sigWeight₀ 1 2 rfl = 1 ∧ sigWeight₁ 1 2 rfl = -1 ∧ sigWeight₂ 1 2 rfl = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sigWeight₀_def]; exact realCliffordWeight_of_lt (by decide)
  · rw [sigWeight₁_def]; exact realCliffordWeight_of_le (by decide)
  · rw [sigWeight₂_def]; exact realCliffordWeight_of_le (by decide)

theorem sigWeight_21 :
    sigWeight₀ 2 1 rfl = 1 ∧ sigWeight₁ 2 1 rfl = 1 ∧ sigWeight₂ 2 1 rfl = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sigWeight₀_def]; exact realCliffordWeight_of_lt (by decide)
  · rw [sigWeight₁_def]; exact realCliffordWeight_of_lt (by decide)
  · rw [sigWeight₂_def]; exact realCliffordWeight_of_le (by decide)

theorem sigWeight₀_sq (p q : ℕ) (hpq : p + q = 3) : sigWeight₀ p q hpq ^ 2 = 1 := by
  rw [sigWeight₀_def, sq]
  exact realCliffordWeight_mul_self p q _

theorem sigWeight₁_sq (p q : ℕ) (hpq : p + q = 3) : sigWeight₁ p q hpq ^ 2 = 1 := by
  rw [sigWeight₁_def, sq]
  exact realCliffordWeight_mul_self p q _

theorem sigWeight₂_sq (p q : ℕ) (hpq : p + q = 3) : sigWeight₂ p q hpq ^ 2 = 1 := by
  rw [sigWeight₂_def, sq]
  exact realCliffordWeight_mul_self p q _

theorem e₁_sq (p q : ℕ) (hpq : p + q = 3) :
    e₁ p q hpq * e₁ p q hpq = algebraMap ℝ _ (sigWeight₀ p q hpq) := by
  rw [e₁_def, sigWeight₀_def]
  exact basisVec_sq p q hpq 0

theorem e₂_sq (p q : ℕ) (hpq : p + q = 3) :
    e₂ p q hpq * e₂ p q hpq = algebraMap ℝ _ (sigWeight₁ p q hpq) := by
  rw [e₂_def, sigWeight₁_def]
  exact basisVec_sq p q hpq 1

theorem e₃_sq (p q : ℕ) (hpq : p + q = 3) :
    e₃ p q hpq * e₃ p q hpq = algebraMap ℝ _ (sigWeight₂ p q hpq) := by
  rw [e₃_def, sigWeight₂_def]
  exact basisVec_sq p q hpq 2

private lemma e₁_mul_e₁₂ (p q : ℕ) (hpq : p + q = 3) :
    e₁ p q hpq * e₁₂ p q hpq = sigWeight₀ p q hpq • e₂ p q hpq := by
  rw [e₁₂_def, ← mul_assoc, e₁_sq, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

private lemma e₁₂_mul_e₁ (p q : ℕ) (hpq : p + q = 3) :
    e₁₂ p q hpq * e₁ p q hpq = -sigWeight₀ p q hpq • e₂ p q hpq := by
  calc
    e₁₂ p q hpq * e₁ p q hpq = (e₁ p q hpq * e₂ p q hpq) * e₁ p q hpq := by rw [e₁₂_def]
    _ = e₁ p q hpq * (e₂ p q hpq * e₁ p q hpq) := mul_assoc _ _ _
    _ = e₁ p q hpq * (-e₁₂ p q hpq) := by rw [e₂_mul_e₁]
    _ = -(e₁ p q hpq * e₁₂ p q hpq) := mul_neg _ _
    _ = -sigWeight₀ p q hpq • e₂ p q hpq := by rw [e₁_mul_e₁₂, neg_smul]

private lemma e₁_mul_e₁₃ (p q : ℕ) (hpq : p + q = 3) :
    e₁ p q hpq * e₁₃ p q hpq = sigWeight₀ p q hpq • e₃ p q hpq := by
  rw [e₁₃_def, ← mul_assoc, e₁_sq, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

private lemma e₁₃_mul_e₁ (p q : ℕ) (hpq : p + q = 3) :
    e₁₃ p q hpq * e₁ p q hpq = -sigWeight₀ p q hpq • e₃ p q hpq := by
  calc
    e₁₃ p q hpq * e₁ p q hpq = (e₁ p q hpq * e₃ p q hpq) * e₁ p q hpq := by rw [e₁₃_def]
    _ = e₁ p q hpq * (e₃ p q hpq * e₁ p q hpq) := mul_assoc _ _ _
    _ = e₁ p q hpq * (-e₁₃ p q hpq) := by rw [e₃_mul_e₁]
    _ = -(e₁ p q hpq * e₁₃ p q hpq) := mul_neg _ _
    _ = -sigWeight₀ p q hpq • e₃ p q hpq := by rw [e₁_mul_e₁₃, neg_smul]

private lemma e₁_mul_e₂₃ (p q : ℕ) (hpq : p + q = 3) :
    e₁ p q hpq * e₂₃ p q hpq = pseudoscalarI p q hpq := by
  rw [e₂₃_def, pseudoscalarI_def, mul_assoc]

private lemma e₂₃_mul_e₁ (p q : ℕ) (hpq : p + q = 3) :
    e₂₃ p q hpq * e₁ p q hpq = pseudoscalarI p q hpq := by
  calc
    e₂₃ p q hpq * e₁ p q hpq = (e₂ p q hpq * e₃ p q hpq) * e₁ p q hpq := by rw [e₂₃_def]
    _ = e₂ p q hpq * (e₃ p q hpq * e₁ p q hpq) := mul_assoc _ _ _
    _ = e₂ p q hpq * (-e₁₃ p q hpq) := by rw [e₃_mul_e₁]
    _ = -(e₂ p q hpq * (e₁ p q hpq * e₃ p q hpq)) := by rw [mul_neg, e₁₃_def]
    _ = -((e₂ p q hpq * e₁ p q hpq) * e₃ p q hpq) := by rw [mul_assoc]
    _ = -((-e₁₂ p q hpq) * e₃ p q hpq) := by rw [e₂_mul_e₁]
    _ = e₁₂ p q hpq * e₃ p q hpq := by rw [neg_mul, neg_neg]
    _ = pseudoscalarI p q hpq := by rw [e₁₂_def, pseudoscalarI_def]

private lemma e₂_mul_e₁₂ (p q : ℕ) (hpq : p + q = 3) :
    e₂ p q hpq * e₁₂ p q hpq = -sigWeight₁ p q hpq • e₁ p q hpq := by
  calc
    e₂ p q hpq * e₁₂ p q hpq = (e₂ p q hpq * e₁ p q hpq) * e₂ p q hpq := by
      rw [e₁₂_def, mul_assoc]
    _ = (-e₁₂ p q hpq) * e₂ p q hpq := by rw [e₂_mul_e₁]
    _ = -((e₁ p q hpq * e₂ p q hpq) * e₂ p q hpq) := by rw [neg_mul, e₁₂_def]
    _ = -(e₁ p q hpq * (e₂ p q hpq * e₂ p q hpq)) := by rw [mul_assoc]
    _ = -sigWeight₁ p q hpq • e₁ p q hpq := by
      rw [e₂_sq, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, neg_smul]

private lemma e₁₂_mul_e₂ (p q : ℕ) (hpq : p + q = 3) :
    e₁₂ p q hpq * e₂ p q hpq = sigWeight₁ p q hpq • e₁ p q hpq := by
  rw [e₁₂_def, mul_assoc, e₂_sq, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

private lemma e₂_mul_e₁₃ (p q : ℕ) (hpq : p + q = 3) :
    e₂ p q hpq * e₁₃ p q hpq = -pseudoscalarI p q hpq := by
  calc
    e₂ p q hpq * e₁₃ p q hpq = (e₂ p q hpq * e₁ p q hpq) * e₃ p q hpq := by
      rw [e₁₃_def, mul_assoc]
    _ = (-e₁₂ p q hpq) * e₃ p q hpq := by rw [e₂_mul_e₁]
    _ = -pseudoscalarI p q hpq := by rw [neg_mul, e₁₂_def, pseudoscalarI_def]

private lemma e₁₃_mul_e₂ (p q : ℕ) (hpq : p + q = 3) :
    e₁₃ p q hpq * e₂ p q hpq = -pseudoscalarI p q hpq := by
  calc
    e₁₃ p q hpq * e₂ p q hpq = e₁ p q hpq * (e₃ p q hpq * e₂ p q hpq) := by
      rw [e₁₃_def, mul_assoc]
    _ = e₁ p q hpq * (-e₂₃ p q hpq) := by rw [e₃_mul_e₂]
    _ = -pseudoscalarI p q hpq := by rw [mul_neg, e₁_mul_e₂₃]

private lemma e₂_mul_e₂₃ (p q : ℕ) (hpq : p + q = 3) :
    e₂ p q hpq * e₂₃ p q hpq = sigWeight₁ p q hpq • e₃ p q hpq := by
  rw [e₂₃_def, ← mul_assoc, e₂_sq, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

private lemma e₂₃_mul_e₂ (p q : ℕ) (hpq : p + q = 3) :
    e₂₃ p q hpq * e₂ p q hpq = -sigWeight₁ p q hpq • e₃ p q hpq := by
  calc
    e₂₃ p q hpq * e₂ p q hpq = (e₂ p q hpq * e₃ p q hpq) * e₂ p q hpq := by rw [e₂₃_def]
    _ = e₂ p q hpq * (e₃ p q hpq * e₂ p q hpq) := mul_assoc _ _ _
    _ = e₂ p q hpq * (-e₂₃ p q hpq) := by rw [e₃_mul_e₂]
    _ = -(e₂ p q hpq * e₂₃ p q hpq) := mul_neg _ _
    _ = -sigWeight₁ p q hpq • e₃ p q hpq := by rw [e₂_mul_e₂₃, neg_smul]

private lemma e₃_mul_e₁₂ (p q : ℕ) (hpq : p + q = 3) :
    e₃ p q hpq * e₁₂ p q hpq = pseudoscalarI p q hpq := by
  calc
    e₃ p q hpq * e₁₂ p q hpq = (e₃ p q hpq * e₁ p q hpq) * e₂ p q hpq := by
      rw [e₁₂_def, mul_assoc]
    _ = (-e₁₃ p q hpq) * e₂ p q hpq := by rw [e₃_mul_e₁]
    _ = -(e₁₃ p q hpq * e₂ p q hpq) := neg_mul _ _
    _ = pseudoscalarI p q hpq := by rw [e₁₃_mul_e₂, neg_neg]

private lemma e₁₂_mul_e₃ (p q : ℕ) (hpq : p + q = 3) :
    e₁₂ p q hpq * e₃ p q hpq = pseudoscalarI p q hpq := by
  rw [e₁₂_def, pseudoscalarI_def]

private lemma e₃_mul_e₁₃ (p q : ℕ) (hpq : p + q = 3) :
    e₃ p q hpq * e₁₃ p q hpq = -sigWeight₂ p q hpq • e₁ p q hpq := by
  calc
    e₃ p q hpq * e₁₃ p q hpq = (e₃ p q hpq * e₁ p q hpq) * e₃ p q hpq := by
      rw [e₁₃_def, mul_assoc]
    _ = (-e₁₃ p q hpq) * e₃ p q hpq := by rw [e₃_mul_e₁]
    _ = -((e₁ p q hpq * e₃ p q hpq) * e₃ p q hpq) := by rw [neg_mul, e₁₃_def]
    _ = -(e₁ p q hpq * (e₃ p q hpq * e₃ p q hpq)) := by rw [mul_assoc]
    _ = -sigWeight₂ p q hpq • e₁ p q hpq := by
      rw [e₃_sq, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, neg_smul]

private lemma e₁₃_mul_e₃ (p q : ℕ) (hpq : p + q = 3) :
    e₁₃ p q hpq * e₃ p q hpq = sigWeight₂ p q hpq • e₁ p q hpq := by
  rw [e₁₃_def, mul_assoc, e₃_sq, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

private lemma e₃_mul_e₂₃ (p q : ℕ) (hpq : p + q = 3) :
    e₃ p q hpq * e₂₃ p q hpq = -sigWeight₂ p q hpq • e₂ p q hpq := by
  calc
    e₃ p q hpq * e₂₃ p q hpq = (e₃ p q hpq * e₂ p q hpq) * e₃ p q hpq := by
      rw [e₂₃_def, mul_assoc]
    _ = (-e₂₃ p q hpq) * e₃ p q hpq := by rw [e₃_mul_e₂]
    _ = -((e₂ p q hpq * e₃ p q hpq) * e₃ p q hpq) := by rw [neg_mul, e₂₃_def]
    _ = -(e₂ p q hpq * (e₃ p q hpq * e₃ p q hpq)) := by rw [mul_assoc]
    _ = -sigWeight₂ p q hpq • e₂ p q hpq := by
      rw [e₃_sq, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, neg_smul]

private lemma e₂₃_mul_e₃ (p q : ℕ) (hpq : p + q = 3) :
    e₂₃ p q hpq * e₃ p q hpq = sigWeight₂ p q hpq • e₂ p q hpq := by
  rw [e₂₃_def, mul_assoc, e₃_sq, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

theorem e₁₂_sq (p q : ℕ) (hpq : p + q = 3) :
    e₁₂ p q hpq * e₁₂ p q hpq =
      algebraMap ℝ _ (-(sigWeight₀ p q hpq * sigWeight₁ p q hpq)) := by
  calc
    e₁₂ p q hpq * e₁₂ p q hpq = (e₁ p q hpq * e₂ p q hpq) * e₁₂ p q hpq := by rw [e₁₂_def]
    _ = e₁ p q hpq * (e₂ p q hpq * e₁₂ p q hpq) := mul_assoc _ _ _
    _ = e₁ p q hpq * (-sigWeight₁ p q hpq • e₁ p q hpq) := by rw [e₂_mul_e₁₂]
    _ = (-sigWeight₁ p q hpq) • (e₁ p q hpq * e₁ p q hpq) := mul_smul_comm _ _ _
    _ = algebraMap ℝ _ (-(sigWeight₀ p q hpq * sigWeight₁ p q hpq)) := by
      rw [e₁_sq, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul]
      congr 1
      ring

theorem e₁₃_sq (p q : ℕ) (hpq : p + q = 3) :
    e₁₃ p q hpq * e₁₃ p q hpq =
      algebraMap ℝ _ (-(sigWeight₀ p q hpq * sigWeight₂ p q hpq)) := by
  calc
    e₁₃ p q hpq * e₁₃ p q hpq = (e₁ p q hpq * e₃ p q hpq) * e₁₃ p q hpq := by rw [e₁₃_def]
    _ = e₁ p q hpq * (e₃ p q hpq * e₁₃ p q hpq) := mul_assoc _ _ _
    _ = e₁ p q hpq * (-sigWeight₂ p q hpq • e₁ p q hpq) := by rw [e₃_mul_e₁₃]
    _ = (-sigWeight₂ p q hpq) • (e₁ p q hpq * e₁ p q hpq) := mul_smul_comm _ _ _
    _ = algebraMap ℝ _ (-(sigWeight₀ p q hpq * sigWeight₂ p q hpq)) := by
      rw [e₁_sq, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul]
      congr 1
      ring

theorem e₂₃_sq (p q : ℕ) (hpq : p + q = 3) :
    e₂₃ p q hpq * e₂₃ p q hpq =
      algebraMap ℝ _ (-(sigWeight₁ p q hpq * sigWeight₂ p q hpq)) := by
  calc
    e₂₃ p q hpq * e₂₃ p q hpq = (e₂ p q hpq * e₃ p q hpq) * e₂₃ p q hpq := by rw [e₂₃_def]
    _ = e₂ p q hpq * (e₃ p q hpq * e₂₃ p q hpq) := mul_assoc _ _ _
    _ = e₂ p q hpq * (-sigWeight₂ p q hpq • e₂ p q hpq) := by rw [e₃_mul_e₂₃]
    _ = (-sigWeight₂ p q hpq) • (e₂ p q hpq * e₂ p q hpq) := mul_smul_comm _ _ _
    _ = algebraMap ℝ _ (-(sigWeight₁ p q hpq * sigWeight₂ p q hpq)) := by
      rw [e₂_sq, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul]
      congr 1
      ring

private lemma e₁₂_mul_e₁₃ (p q : ℕ) (hpq : p + q = 3) :
    e₁₂ p q hpq * e₁₃ p q hpq = -sigWeight₀ p q hpq • e₂₃ p q hpq := by
  calc
    e₁₂ p q hpq * e₁₃ p q hpq = e₁₂ p q hpq * (e₁ p q hpq * e₃ p q hpq) := by rw [e₁₃_def]
    _ = (e₁₂ p q hpq * e₁ p q hpq) * e₃ p q hpq := (mul_assoc _ _ _).symm
    _ = (-sigWeight₀ p q hpq • e₂ p q hpq) * e₃ p q hpq := by rw [e₁₂_mul_e₁]
    _ = -sigWeight₀ p q hpq • e₂₃ p q hpq := by rw [smul_mul_assoc, e₂₃_def]

private lemma e₁₃_mul_e₁₂ (p q : ℕ) (hpq : p + q = 3) :
    e₁₃ p q hpq * e₁₂ p q hpq = sigWeight₀ p q hpq • e₂₃ p q hpq := by
  calc
    e₁₃ p q hpq * e₁₂ p q hpq = e₁₃ p q hpq * (e₁ p q hpq * e₂ p q hpq) := by rw [e₁₂_def]
    _ = (e₁₃ p q hpq * e₁ p q hpq) * e₂ p q hpq := (mul_assoc _ _ _).symm
    _ = (-sigWeight₀ p q hpq • e₃ p q hpq) * e₂ p q hpq := by rw [e₁₃_mul_e₁]
    _ = (-sigWeight₀ p q hpq) • (-e₂₃ p q hpq) := by rw [smul_mul_assoc, e₃_mul_e₂]
    _ = sigWeight₀ p q hpq • e₂₃ p q hpq := by rw [smul_neg, neg_smul, neg_neg]

private lemma e₁₂_mul_e₂₃ (p q : ℕ) (hpq : p + q = 3) :
    e₁₂ p q hpq * e₂₃ p q hpq = sigWeight₁ p q hpq • e₁₃ p q hpq := by
  calc
    e₁₂ p q hpq * e₂₃ p q hpq = e₁₂ p q hpq * (e₂ p q hpq * e₃ p q hpq) := by rw [e₂₃_def]
    _ = (e₁₂ p q hpq * e₂ p q hpq) * e₃ p q hpq := (mul_assoc _ _ _).symm
    _ = (sigWeight₁ p q hpq • e₁ p q hpq) * e₃ p q hpq := by rw [e₁₂_mul_e₂]
    _ = sigWeight₁ p q hpq • e₁₃ p q hpq := by rw [smul_mul_assoc, e₁₃_def]

private lemma e₂₃_mul_e₁₂ (p q : ℕ) (hpq : p + q = 3) :
    e₂₃ p q hpq * e₁₂ p q hpq = -sigWeight₁ p q hpq • e₁₃ p q hpq := by
  calc
    e₂₃ p q hpq * e₁₂ p q hpq = e₂₃ p q hpq * (e₁ p q hpq * e₂ p q hpq) := by rw [e₁₂_def]
    _ = (e₂₃ p q hpq * e₁ p q hpq) * e₂ p q hpq := (mul_assoc _ _ _).symm
    _ = (e₁ p q hpq * e₂₃ p q hpq) * e₂ p q hpq := by rw [e₂₃_mul_e₁, ← e₁_mul_e₂₃]
    _ = e₁ p q hpq * (e₂₃ p q hpq * e₂ p q hpq) := mul_assoc _ _ _
    _ = e₁ p q hpq * (-sigWeight₁ p q hpq • e₃ p q hpq) := by rw [e₂₃_mul_e₂]
    _ = -sigWeight₁ p q hpq • e₁₃ p q hpq := by rw [mul_smul_comm, e₁₃_def]

private lemma e₁₃_mul_e₂₃ (p q : ℕ) (hpq : p + q = 3) :
    e₁₃ p q hpq * e₂₃ p q hpq = -sigWeight₂ p q hpq • e₁₂ p q hpq := by
  have h23 : e₂₃ p q hpq = -(e₃ p q hpq * e₂ p q hpq) := by
    rw [e₃_mul_e₂, neg_neg]
  calc
    e₁₃ p q hpq * e₂₃ p q hpq = e₁₃ p q hpq * (-(e₃ p q hpq * e₂ p q hpq)) := by rw [h23]
    _ = -(e₁₃ p q hpq * (e₃ p q hpq * e₂ p q hpq)) := mul_neg _ _
    _ = -((e₁₃ p q hpq * e₃ p q hpq) * e₂ p q hpq) := by rw [mul_assoc]
    _ = -((sigWeight₂ p q hpq • e₁ p q hpq) * e₂ p q hpq) := by rw [e₁₃_mul_e₃]
    _ = -sigWeight₂ p q hpq • e₁₂ p q hpq := by rw [smul_mul_assoc, e₁₂_def, neg_smul]

private lemma e₂₃_mul_e₁₃ (p q : ℕ) (hpq : p + q = 3) :
    e₂₃ p q hpq * e₁₃ p q hpq = sigWeight₂ p q hpq • e₁₂ p q hpq := by
  calc
    e₂₃ p q hpq * e₁₃ p q hpq = e₂₃ p q hpq * (e₁ p q hpq * e₃ p q hpq) := by rw [e₁₃_def]
    _ = (e₂₃ p q hpq * e₁ p q hpq) * e₃ p q hpq := (mul_assoc _ _ _).symm
    _ = (e₁ p q hpq * e₂₃ p q hpq) * e₃ p q hpq := by rw [e₂₃_mul_e₁, ← e₁_mul_e₂₃]
    _ = e₁ p q hpq * (e₂₃ p q hpq * e₃ p q hpq) := mul_assoc _ _ _
    _ = e₁ p q hpq * (sigWeight₂ p q hpq • e₂ p q hpq) := by rw [e₂₃_mul_e₃]
    _ = sigWeight₂ p q hpq • e₁₂ p q hpq := by rw [mul_smul_comm, e₁₂_def]

private lemma e₁_mul_I (p q : ℕ) (hpq : p + q = 3) :
    e₁ p q hpq * pseudoscalarI p q hpq = sigWeight₀ p q hpq • e₂₃ p q hpq := by
  calc
    e₁ p q hpq * pseudoscalarI p q hpq = e₁ p q hpq * (e₁ p q hpq * e₂₃ p q hpq) := by
      rw [e₁_mul_e₂₃]
    _ = (e₁ p q hpq * e₁ p q hpq) * e₂₃ p q hpq := (mul_assoc _ _ _).symm
    _ = sigWeight₀ p q hpq • e₂₃ p q hpq := by
      rw [e₁_sq, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

private lemma I_mul_e₁ (p q : ℕ) (hpq : p + q = 3) :
    pseudoscalarI p q hpq * e₁ p q hpq = sigWeight₀ p q hpq • e₂₃ p q hpq := by
  calc
    pseudoscalarI p q hpq * e₁ p q hpq = (e₁ p q hpq * e₂₃ p q hpq) * e₁ p q hpq := by
      rw [e₁_mul_e₂₃]
    _ = e₁ p q hpq * (e₂₃ p q hpq * e₁ p q hpq) := mul_assoc _ _ _
    _ = e₁ p q hpq * pseudoscalarI p q hpq := by rw [e₂₃_mul_e₁]
    _ = sigWeight₀ p q hpq • e₂₃ p q hpq := e₁_mul_I p q hpq

private lemma e₂_mul_I (p q : ℕ) (hpq : p + q = 3) :
    e₂ p q hpq * pseudoscalarI p q hpq = -sigWeight₁ p q hpq • e₁₃ p q hpq := by
  calc
    e₂ p q hpq * pseudoscalarI p q hpq = e₂ p q hpq * (e₁₂ p q hpq * e₃ p q hpq) := by
      rw [e₁₂_mul_e₃]
    _ = (e₂ p q hpq * e₁₂ p q hpq) * e₃ p q hpq := (mul_assoc _ _ _).symm
    _ = (-sigWeight₁ p q hpq • e₁ p q hpq) * e₃ p q hpq := by rw [e₂_mul_e₁₂]
    _ = -sigWeight₁ p q hpq • e₁₃ p q hpq := by rw [smul_mul_assoc, e₁₃_def]

private lemma I_mul_e₂ (p q : ℕ) (hpq : p + q = 3) :
    pseudoscalarI p q hpq * e₂ p q hpq = -sigWeight₁ p q hpq • e₁₃ p q hpq := by
  calc
    pseudoscalarI p q hpq * e₂ p q hpq = (e₁ p q hpq * e₂₃ p q hpq) * e₂ p q hpq := by
      rw [e₁_mul_e₂₃]
    _ = e₁ p q hpq * (e₂₃ p q hpq * e₂ p q hpq) := mul_assoc _ _ _
    _ = e₁ p q hpq * (-sigWeight₁ p q hpq • e₃ p q hpq) := by rw [e₂₃_mul_e₂]
    _ = -sigWeight₁ p q hpq • e₁₃ p q hpq := by rw [mul_smul_comm, e₁₃_def]

private lemma e₃_mul_I (p q : ℕ) (hpq : p + q = 3) :
    e₃ p q hpq * pseudoscalarI p q hpq = sigWeight₂ p q hpq • e₁₂ p q hpq := by
  calc
    e₃ p q hpq * pseudoscalarI p q hpq = e₃ p q hpq * (e₁₂ p q hpq * e₃ p q hpq) := by
      rw [e₁₂_mul_e₃]
    _ = (e₃ p q hpq * e₁₂ p q hpq) * e₃ p q hpq := (mul_assoc _ _ _).symm
    _ = (e₁₂ p q hpq * e₃ p q hpq) * e₃ p q hpq := by rw [e₃_mul_e₁₂, ← e₁₂_mul_e₃]
    _ = e₁₂ p q hpq * (e₃ p q hpq * e₃ p q hpq) := mul_assoc _ _ _
    _ = sigWeight₂ p q hpq • e₁₂ p q hpq := by
      rw [e₃_sq, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

private lemma I_mul_e₃ (p q : ℕ) (hpq : p + q = 3) :
    pseudoscalarI p q hpq * e₃ p q hpq = sigWeight₂ p q hpq • e₁₂ p q hpq := by
  calc
    pseudoscalarI p q hpq * e₃ p q hpq = (e₁₂ p q hpq * e₃ p q hpq) * e₃ p q hpq := by
      rw [e₁₂_mul_e₃]
    _ = e₁₂ p q hpq * (e₃ p q hpq * e₃ p q hpq) := mul_assoc _ _ _
    _ = sigWeight₂ p q hpq • e₁₂ p q hpq := by
      rw [e₃_sq, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

private lemma e₁₂_mul_I (p q : ℕ) (hpq : p + q = 3) :
    e₁₂ p q hpq * pseudoscalarI p q hpq =
      -(sigWeight₀ p q hpq * sigWeight₁ p q hpq) • e₃ p q hpq := by
  calc
    e₁₂ p q hpq * pseudoscalarI p q hpq = e₁₂ p q hpq * (e₁₂ p q hpq * e₃ p q hpq) := by
      rw [e₁₂_mul_e₃]
    _ = (e₁₂ p q hpq * e₁₂ p q hpq) * e₃ p q hpq := (mul_assoc _ _ _).symm
    _ = -(sigWeight₀ p q hpq * sigWeight₁ p q hpq) • e₃ p q hpq := by
      rw [e₁₂_sq, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

private lemma I_mul_e₁₂ (p q : ℕ) (hpq : p + q = 3) :
    pseudoscalarI p q hpq * e₁₂ p q hpq =
      -(sigWeight₀ p q hpq * sigWeight₁ p q hpq) • e₃ p q hpq := by
  calc
    pseudoscalarI p q hpq * e₁₂ p q hpq = (e₁₂ p q hpq * e₃ p q hpq) * e₁₂ p q hpq := by
      rw [e₁₂_mul_e₃]
    _ = e₁₂ p q hpq * (e₃ p q hpq * e₁₂ p q hpq) := mul_assoc _ _ _
    _ = e₁₂ p q hpq * pseudoscalarI p q hpq := by rw [e₃_mul_e₁₂]
    _ = -(sigWeight₀ p q hpq * sigWeight₁ p q hpq) • e₃ p q hpq := e₁₂_mul_I p q hpq

private lemma e₁₃_mul_I (p q : ℕ) (hpq : p + q = 3) :
    e₁₃ p q hpq * pseudoscalarI p q hpq =
      (sigWeight₀ p q hpq * sigWeight₂ p q hpq) • e₂ p q hpq := by
  calc
    e₁₃ p q hpq * pseudoscalarI p q hpq = e₁₃ p q hpq * (e₁₂ p q hpq * e₃ p q hpq) := by
      rw [e₁₂_mul_e₃]
    _ = (e₁₃ p q hpq * e₁₂ p q hpq) * e₃ p q hpq := (mul_assoc _ _ _).symm
    _ = (sigWeight₀ p q hpq • e₂₃ p q hpq) * e₃ p q hpq := by rw [e₁₃_mul_e₁₂]
    _ = sigWeight₀ p q hpq • (e₂₃ p q hpq * e₃ p q hpq) := smul_mul_assoc _ _ _
    _ = (sigWeight₀ p q hpq * sigWeight₂ p q hpq) • e₂ p q hpq := by
      rw [e₂₃_mul_e₃, smul_smul]

private lemma I_mul_e₁₃ (p q : ℕ) (hpq : p + q = 3) :
    pseudoscalarI p q hpq * e₁₃ p q hpq =
      (sigWeight₀ p q hpq * sigWeight₂ p q hpq) • e₂ p q hpq := by
  calc
    pseudoscalarI p q hpq * e₁₃ p q hpq = (e₁₂ p q hpq * e₃ p q hpq) * e₁₃ p q hpq := by
      rw [e₁₂_mul_e₃]
    _ = e₁₂ p q hpq * (e₃ p q hpq * e₁₃ p q hpq) := mul_assoc _ _ _
    _ = e₁₂ p q hpq * (-sigWeight₂ p q hpq • e₁ p q hpq) := by rw [e₃_mul_e₁₃]
    _ = (-sigWeight₂ p q hpq) • (e₁₂ p q hpq * e₁ p q hpq) := mul_smul_comm _ _ _
    _ = (-sigWeight₂ p q hpq) • (-sigWeight₀ p q hpq • e₂ p q hpq) := by rw [e₁₂_mul_e₁]
    _ = (sigWeight₀ p q hpq * sigWeight₂ p q hpq) • e₂ p q hpq := by
      rw [smul_smul]
      congr 1
      ring

private lemma e₂₃_mul_I (p q : ℕ) (hpq : p + q = 3) :
    e₂₃ p q hpq * pseudoscalarI p q hpq =
      -(sigWeight₁ p q hpq * sigWeight₂ p q hpq) • e₁ p q hpq := by
  calc
    e₂₃ p q hpq * pseudoscalarI p q hpq = e₂₃ p q hpq * (e₁ p q hpq * e₂₃ p q hpq) := by
      rw [e₁_mul_e₂₃]
    _ = (e₂₃ p q hpq * e₁ p q hpq) * e₂₃ p q hpq := (mul_assoc _ _ _).symm
    _ = (e₁ p q hpq * e₂₃ p q hpq) * e₂₃ p q hpq := by rw [e₂₃_mul_e₁, ← e₁_mul_e₂₃]
    _ = e₁ p q hpq * (e₂₃ p q hpq * e₂₃ p q hpq) := mul_assoc _ _ _
    _ = -(sigWeight₁ p q hpq * sigWeight₂ p q hpq) • e₁ p q hpq := by
      rw [e₂₃_sq, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

private lemma I_mul_e₂₃ (p q : ℕ) (hpq : p + q = 3) :
    pseudoscalarI p q hpq * e₂₃ p q hpq =
      -(sigWeight₁ p q hpq * sigWeight₂ p q hpq) • e₁ p q hpq := by
  calc
    pseudoscalarI p q hpq * e₂₃ p q hpq = (e₁ p q hpq * e₂₃ p q hpq) * e₂₃ p q hpq := by
      rw [e₁_mul_e₂₃]
    _ = e₁ p q hpq * (e₂₃ p q hpq * e₂₃ p q hpq) := mul_assoc _ _ _
    _ = -(sigWeight₁ p q hpq * sigWeight₂ p q hpq) • e₁ p q hpq := by
      rw [e₂₃_sq, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

/-- Square of the pseudoscalar `I^2 = -s₁ s₂ s₃` in `Cl(p, q)` (`p + q = 3`). -/
theorem pseudoscalarI_sq (p q : ℕ) (hpq : p + q = 3) :
    pseudoscalarI p q hpq * pseudoscalarI p q hpq =
      algebraMap ℝ _ (-(sigWeight₀ p q hpq * sigWeight₁ p q hpq * sigWeight₂ p q hpq)) := by
  calc
    pseudoscalarI p q hpq * pseudoscalarI p q hpq =
        (e₁₂ p q hpq * e₃ p q hpq) * pseudoscalarI p q hpq := by rw [e₁₂_mul_e₃]
    _ = e₁₂ p q hpq * (e₃ p q hpq * pseudoscalarI p q hpq) := mul_assoc _ _ _
    _ = e₁₂ p q hpq * (sigWeight₂ p q hpq • e₁₂ p q hpq) := by rw [e₃_mul_I]
    _ = sigWeight₂ p q hpq • (e₁₂ p q hpq * e₁₂ p q hpq) := mul_smul_comm _ _ _
    _ = algebraMap ℝ _ (-(sigWeight₀ p q hpq * sigWeight₁ p q hpq * sigWeight₂ p q hpq)) := by
      rw [e₁₂_sq, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul]
      congr 1
      ring

/-- The pseudoscalar `I` is central in `Cl(p, q)` when `p + q = 3`. -/
theorem pseudoscalarI_commute (p q : ℕ) (hpq : p + q = 3)
    (x : CliffordAlgebra (realCliffordForm p q)) :
    Commute (pseudoscalarI p q hpq) x := by
  rw [eq_mkMV p q hpq x, Commute, SemiconjBy, mkMV_def]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Algebra.commutes,
    I_mul_e₁, e₁_mul_I, I_mul_e₂, e₂_mul_I, I_mul_e₃, e₃_mul_I,
    I_mul_e₁₂, e₁₂_mul_I, I_mul_e₁₃, e₁₃_mul_I, I_mul_e₂₃, e₂₃_mul_I]

/-! ### 2. Full Coordinate Product Formula `mkMV_mul` -/

/-- Closed coordinate formula for the geometric product of two general multivectors in
`CliffordAlgebra (realCliffordForm p q)` (`p + q = 3`). -/
theorem mkMV_mul (p q : ℕ) (hpq : p + q = 3)
    (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ b₀ b₁ b₂ b₃ b₁₂ b₁₃ b₂₃ b₁₂₃ : ℝ) :
    mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ *
      mkMV p q hpq b₀ b₁ b₂ b₃ b₁₂ b₁₃ b₂₃ b₁₂₃ =
    let s₁ := sigWeight₀ p q hpq
    let s₂ := sigWeight₁ p q hpq
    let s₃ := sigWeight₂ p q hpq
    mkMV p q hpq
      (a₀ * b₀ + s₁ * a₁ * b₁ + s₂ * a₂ * b₂ + s₃ * a₃ * b₃ -
        s₁ * s₂ * a₁₂ * b₁₂ - s₁ * s₃ * a₁₃ * b₁₃ - s₂ * s₃ * a₂₃ * b₂₃ -
        s₁ * s₂ * s₃ * a₁₂₃ * b₁₂₃)
      (a₀ * b₁ + a₁ * b₀ - s₂ * a₂ * b₁₂ + s₂ * a₁₂ * b₂ - s₃ * a₃ * b₁₃ + s₃ * a₁₃ * b₃ -
        s₂ * s₃ * a₂₃ * b₁₂₃ - s₂ * s₃ * a₁₂₃ * b₂₃)
      (a₀ * b₂ + a₂ * b₀ + s₁ * a₁ * b₁₂ - s₁ * a₁₂ * b₁ - s₃ * a₃ * b₂₃ + s₃ * a₂₃ * b₃ +
        s₁ * s₃ * a₁₃ * b₁₂₃ + s₁ * s₃ * a₁₂₃ * b₁₃)
      (a₀ * b₃ + a₃ * b₀ + s₁ * a₁ * b₁₃ - s₁ * a₁₃ * b₁ + s₂ * a₂ * b₂₃ - s₂ * a₂₃ * b₂ -
        s₁ * s₂ * a₁₂ * b₁₂₃ - s₁ * s₂ * a₁₂₃ * b₁₂)
      (a₀ * b₁₂ + a₁₂ * b₀ + a₁ * b₂ - a₂ * b₁ - s₃ * a₁₃ * b₂₃ + s₃ * a₂₃ * b₁₃ +
        s₃ * a₃ * b₁₂₃ + s₃ * a₁₂₃ * b₃)
      (a₀ * b₁₃ + a₁₃ * b₀ + a₁ * b₃ - a₃ * b₁ + s₂ * a₁₂ * b₂₃ - s₂ * a₂₃ * b₁₂ -
        s₂ * a₂ * b₁₂₃ - s₂ * a₁₂₃ * b₂)
      (a₀ * b₂₃ + a₂₃ * b₀ + a₂ * b₃ - a₃ * b₂ - s₁ * a₁₂ * b₁₃ + s₁ * a₁₃ * b₁₂ +
        s₁ * a₁ * b₁₂₃ + s₁ * a₁₂₃ * b₁)
      (a₀ * b₁₂₃ + a₁₂₃ * b₀ + a₁ * b₂₃ + a₂₃ * b₁ - a₂ * b₁₃ - a₁₃ * b₂ +
        a₃ * b₁₂ + a₁₂ * b₃) := by
  simp only [mkMV_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    Algebra.algebraMap_eq_smul_one, one_mul, mul_one,
    e₁_sq, e₂_sq, e₃_sq, e₁₂_sq, e₁₃_sq, e₂₃_sq, pseudoscalarI_sq,
    e₁_mul_e₂, e₂_mul_e₁, e₁_mul_e₃, e₃_mul_e₁, e₂_mul_e₃, e₃_mul_e₂,
    e₁_mul_e₁₂, e₁₂_mul_e₁, e₁_mul_e₁₃, e₁₃_mul_e₁, e₁_mul_e₂₃, e₂₃_mul_e₁,
    e₂_mul_e₁₂, e₁₂_mul_e₂, e₂_mul_e₁₃, e₁₃_mul_e₂, e₂_mul_e₂₃, e₂₃_mul_e₂,
    e₃_mul_e₁₂, e₁₂_mul_e₃, e₃_mul_e₁₃, e₁₃_mul_e₃, e₃_mul_e₂₃, e₂₃_mul_e₃,
    e₁₂_mul_e₁₃, e₁₃_mul_e₁₂, e₁₂_mul_e₂₃, e₂₃_mul_e₁₂, e₁₃_mul_e₂₃, e₂₃_mul_e₁₃,
    e₁_mul_I, I_mul_e₁, e₂_mul_I, I_mul_e₂, e₃_mul_I, I_mul_e₃,
    e₁₂_mul_I, I_mul_e₁₂, e₁₃_mul_I, I_mul_e₁₃, e₂₃_mul_I, I_mul_e₂₃]
  simp only [smul_add, smul_neg, smul_smul, add_smul, sub_smul]
  module

theorem mkMV_neg (p q : ℕ) (hpq : p + q = 3) (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    -mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ =
      mkMV p q hpq (-a₀) (-a₁) (-a₂) (-a₃) (-a₁₂) (-a₁₃) (-a₂₃) (-a₁₂₃) := by
  simp only [mkMV_def, map_neg, neg_smul]
  abel

theorem mkMV_sub (p q : ℕ) (hpq : p + q = 3)
    (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ b₀ b₁ b₂ b₃ b₁₂ b₁₃ b₂₃ b₁₂₃ : ℝ) :
    mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ -
      mkMV p q hpq b₀ b₁ b₂ b₃ b₁₂ b₁₃ b₂₃ b₁₂₃ =
    mkMV p q hpq (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) (a₃ - b₃)
      (a₁₂ - b₁₂) (a₁₃ - b₁₃) (a₂₃ - b₂₃) (a₁₂₃ - b₁₂₃) := by
  rw [sub_eq_add_neg, mkMV_neg, mkMV_add]
  rfl

/-! ### 3. Coordinate Formulas for Involutions, Adjugate, Determinant, and Inverse -/

private lemma involute_basisVec (p q : ℕ) (hpq : p + q = 3) (i : Fin 3) :
    CliffordAlgebra.involute (basisVec p q hpq i) = -basisVec p q hpq i := by
  rw [basisVec_def, CliffordAlgebra.involute_ι]

private lemma reverse_basisVec (p q : ℕ) (hpq : p + q = 3) (i : Fin 3) :
    CliffordAlgebra.reverse (basisVec p q hpq i) = basisVec p q hpq i := by
  rw [basisVec_def, CliffordAlgebra.reverse_ι]

theorem gradeInvolution_mkMV (p q : ℕ) (hpq : p + q = 3)
    (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    gradeInvolution (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      mkMV p q hpq a₀ (-a₁) (-a₂) (-a₃) a₁₂ a₁₃ a₂₃ (-a₁₂₃) := by
  simp only [gradeInvolution_def, mkMV_def, e₁_def, e₂_def, e₃_def, e₁₂_def, e₁₃_def, e₂₃_def,
    pseudoscalarI_def, map_add, map_mul, map_smul, AlgHom.commutes, involute_basisVec,
    mul_neg, neg_mul, neg_neg, smul_neg, neg_smul]

theorem reversion_mkMV (p q : ℕ) (hpq : p + q = 3)
    (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    reversion (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      mkMV p q hpq a₀ a₁ a₂ a₃ (-a₁₂) (-a₁₃) (-a₂₃) (-a₁₂₃) := by
  have h12 : CliffordAlgebra.reverse (e₁₂ p q hpq) = -e₁₂ p q hpq := by
    rw [e₁₂_def, e₁_def, e₂_def, CliffordAlgebra.reverse.map_mul, reverse_basisVec,
      reverse_basisVec, basisVec_mul_swap p q hpq (by decide : (1 : Fin 3) ≠ 0)]
  have h13 : CliffordAlgebra.reverse (e₁₃ p q hpq) = -e₁₃ p q hpq := by
    rw [e₁₃_def, e₁_def, e₃_def, CliffordAlgebra.reverse.map_mul, reverse_basisVec,
      reverse_basisVec, basisVec_mul_swap p q hpq (by decide : (2 : Fin 3) ≠ 0)]
  have h23 : CliffordAlgebra.reverse (e₂₃ p q hpq) = -e₂₃ p q hpq := by
    rw [e₂₃_def, e₂_def, e₃_def, CliffordAlgebra.reverse.map_mul, reverse_basisVec,
      reverse_basisVec, basisVec_mul_swap p q hpq (by decide : (2 : Fin 3) ≠ 1)]
  have h123 : CliffordAlgebra.reverse (pseudoscalarI p q hpq) = -pseudoscalarI p q hpq := by
    calc
      CliffordAlgebra.reverse (pseudoscalarI p q hpq) =
          CliffordAlgebra.reverse (e₁₂ p q hpq * e₃ p q hpq) := by rw [e₁₂_mul_e₃]
      _ = CliffordAlgebra.reverse (e₃ p q hpq) * CliffordAlgebra.reverse (e₁₂ p q hpq) :=
        CliffordAlgebra.reverse.map_mul _ _
      _ = e₃ p q hpq * (-e₁₂ p q hpq) := by
        rw [e₃_def, reverse_basisVec, ← e₃_def, h12]
      _ = -(e₃ p q hpq * e₁₂ p q hpq) := mul_neg _ _
      _ = -pseudoscalarI p q hpq := by rw [e₃_mul_e₁₂]
  simp only [reversion_def, mkMV_def, map_add, map_smul, CliffordAlgebra.reverse.commutes,
    h12, h13, h23, h123, smul_neg, neg_smul]
  have he1 : CliffordAlgebra.reverse (e₁ p q hpq) = e₁ p q hpq := by
    rw [e₁_def, reverse_basisVec]
  have he2 : CliffordAlgebra.reverse (e₂ p q hpq) = e₂ p q hpq := by
    rw [e₂_def, reverse_basisVec]
  have he3 : CliffordAlgebra.reverse (e₃ p q hpq) = e₃ p q hpq := by
    rw [e₃_def, reverse_basisVec]
  rw [he1, he2, he3]

theorem cliffordConjugate_mkMV (p q : ℕ) (hpq : p + q = 3)
    (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    cliffordConjugate (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) =
      mkMV p q hpq a₀ (-a₁) (-a₂) (-a₃) (-a₁₂) (-a₁₃) (-a₂₃) a₁₂₃ := by
  rw [cliffordConjugate_def, ← gradeInvolution_def, ← reversion_def, gradeInvolution_mkMV,
    reversion_mkMV]
  simp

end Papers.arxiv_2104_01905
