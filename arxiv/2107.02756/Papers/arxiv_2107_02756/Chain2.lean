module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. A. Narkuziyev, U. A. Rozikov,
   "Classification in chains of three-dimensional real evolution algebras", arXiv:2107.02756,
   https://arxiv.org/abs/2107.02756. Original paper copyright (c) 2021 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02756.Foundations

import Papers.arxiv_2107_02756.Chain1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classification of Chain 2 (`E₂^{[s,t]}`)

Classification of the two-parameter constant-row family `matrixConstRow (1 + a) (1 - b) (b - a)`
(Lemma 2), the second chain of evolution algebras `E₂^{[s,t]}` (Theorem 2), the non-isomorphism
remark excluding `E₁, E₂, E₃, E₁₀, E₁₁, E₁₂` (Remark 2), and the concrete quadratic example
partitioning `{(s, t) : 0 ≤ s ≤ t}` (Example 2).

## Main declarations

- **Two-parameter constant-row classification (Lemma 2)**:
  `Papers.arxiv_2107_02756.matrixTwoParam_equiv_E4`,
  `matrixTwoParam_equiv_E5`, `matrixTwoParam_equiv_E6`,
  `matrixTwoParam_equiv_E7`, `matrixTwoParam_equiv_E8`, `matrixTwoParam_equiv_E9`,
  `matrixTwoParam_classification`.
- **Classification of `E₂^{[s,t]}` (Theorem 2 & Remark 2)**:
  `algChain2_equiv_E4`, `algChain2_equiv_E5`, `algChain2_equiv_E6`,
  `algChain2_equiv_E7`, `algChain2_equiv_E8`, `algChain2_equiv_E9`,
  `algChain2_equiv_E0`, `algChain2_not_equiv_E1_E2_E3_E10_E11_E12`.
- **Example 2**: `example2Phi`, `example2Psi`, `example2_classification`.

## Source correspondence

- `NR-FlowAlg.tex` (`arXiv:2107.02756`, Section 2.2):
  - Lemma 2: `matrixTwoParam_equiv_E4` through `matrixTwoParam_equiv_E9`,
    `matrixTwoParam_classification`.
  - Theorem 2: `algChain2_equiv_E4` through `algChain2_equiv_E9`, `algChain2_equiv_E0`.
  - Remark 2: `algChain2_not_equiv_E1_E2_E3_E10_E11_E12`.
  - Example 2: `example2_classification`.
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2107_02756

open EvolutionAlgebra

/-! ### 1. Lemma 2: Two-parameter constant-row matrix -/

private theorem twoParam_row_sum (a b : ℝ) : (1 + a) + (1 - b) + (b - a) ≠ 0 := by
  have : (1 + a) + (1 - b) + (b - a) = 2 := by ring
  rw [this]; norm_num

/-- `OfMatrix (matrixConstRow (1 + a) (1 - b) (b - a)) ≃ₙₐ[ℝ] E₄` when `(a, b)` equals
`(1, 1)`, `(-1, -1)`, or `(-1, 1)`. -/
theorem matrixTwoParam_equiv_E4 {a b : ℝ}
    (h : (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) ∨ (a = -1 ∧ b = 1)) :
    Nonempty (OfMatrix (matrixConstRow (1 + a) (1 - b) (b - a)) ≃ₙₐ[ℝ] algE4) := by
  apply matrixConstRow_equiv_E4
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; norm_num
  · right; left; norm_num
  · right; right; norm_num

/-- `OfMatrix (matrixConstRow (1 + a) (1 - b) (b - a)) ≃ₙₐ[ℝ] E₅` when one entry vanishes and the
remaining two satisfy the `|<| 1` condition. -/
theorem matrixTwoParam_equiv_E5 {a b : ℝ}
    (h : (a = -1 ∧ |b| < 1) ∨ (b = 1 ∧ |a| < 1) ∨ (a = b ∧ |a| < 1)) :
    Nonempty (OfMatrix (matrixConstRow (1 + a) (1 - b) (b - a)) ≃ₙₐ[ℝ] algE5) := by
  apply matrixConstRow_equiv_E5 (twoParam_row_sum a b)
  rcases h with ⟨rfl, hb⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
  · left
    rcases abs_lt.mp hb with ⟨hb1, hb2⟩
    refine ⟨by norm_num, by nlinarith⟩
  · right; left
    rcases abs_lt.mp ha with ⟨ha1, ha2⟩
    refine ⟨by norm_num, by nlinarith⟩
  · right; right
    rcases abs_lt.mp ha with ⟨ha1, ha2⟩
    refine ⟨by ring, by nlinarith⟩

/-- `OfMatrix (matrixConstRow (1 + a) (1 - b) (b - a)) ≃ₙₐ[ℝ] E₆` when one entry vanishes and the
remaining two satisfy the `1 < |·|` condition. -/
theorem matrixTwoParam_equiv_E6 {a b : ℝ}
    (h : (a = -1 ∧ 1 < |b|) ∨ (b = 1 ∧ 1 < |a|) ∨ (a = b ∧ 1 < |a|)) :
    Nonempty (OfMatrix (matrixConstRow (1 + a) (1 - b) (b - a)) ≃ₙₐ[ℝ] algE6) := by
  apply matrixConstRow_equiv_E6 (twoParam_row_sum a b)
  rcases h with ⟨rfl, hb⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
  · left
    rcases lt_abs.mp hb with hb1 | hb2 <;> exact ⟨by norm_num, by nlinarith⟩
  · right; left
    rcases lt_abs.mp ha with ha1 | ha2 <;> exact ⟨by norm_num, by nlinarith⟩
  · right; right
    rcases lt_abs.mp ha with ha1 | ha2 <;> exact ⟨by ring, by nlinarith⟩

/-- `OfMatrix (matrixConstRow (1 + a) (1 - b) (b - a)) ≃ₙₐ[ℝ] E₇` when all three factors are
nonzero and both `(1 + a)(1 - b)(2 + a - b)` and `(b - a)(2 + a - b)` are positive. -/
theorem matrixTwoParam_equiv_E7 {a b : ℝ}
    (hnz : (1 + a) * (1 - b) * (b - a) ≠ 0)
    (h1 : 0 < (1 + a) * (1 - b) * (2 + a - b))
    (h2 : 0 < (b - a) * (2 + a - b)) :
    Nonempty (OfMatrix (matrixConstRow (1 + a) (1 - b) (b - a)) ≃ₙₐ[ℝ] algE7) := by
  apply matrixConstRow_equiv_E7 hnz
  · have : (1 + a) * (1 - b) * (1 + a + (1 - b)) * (1 + a + (1 - b) + (b - a)) =
        2 * ((1 + a) * (1 - b) * (2 + a - b)) := by ring
    rw [this]; linarith
  · have : (b - a) * (1 + a + (1 - b)) = (b - a) * (2 + a - b) := by ring
    rw [this]; exact h2

/-- `OfMatrix (matrixConstRow (1 + a) (1 - b) (b - a)) ≃ₙₐ[ℝ] E₈` when all three factors are
nonzero and either the sign pair has mixed signs or `2 + a - b = 0`. -/
theorem matrixTwoParam_equiv_E8 {a b : ℝ}
    (h : ((1 + a) * (1 - b) * (b - a) ≠ 0 ∧
            0 < (1 + a) * (1 - b) * (2 + a - b) ∧ (b - a) * (2 + a - b) < 0) ∨
         ((1 + a) * (1 - b) * (b - a) ≠ 0 ∧
            (1 + a) * (1 - b) * (2 + a - b) < 0 ∧ 0 < (b - a) * (2 + a - b)) ∨
         ((1 + a) * (1 - b) * (b - a) ≠ 0 ∧ 2 + a - b = 0)) :
    Nonempty (OfMatrix (matrixConstRow (1 + a) (1 - b) (b - a)) ≃ₙₐ[ℝ] algE8) := by
  apply matrixConstRow_equiv_E8
  rcases h with ⟨hnz, h1, h2⟩ | ⟨hnz, h1, h2⟩ | ⟨hnz, h0⟩
  · left
    refine ⟨hnz, ?_, ?_⟩
    · have : (1 + a) * (1 - b) * (1 + a + (1 - b)) * (1 + a + (1 - b) + (b - a)) =
          2 * ((1 + a) * (1 - b) * (2 + a - b)) := by ring
      rw [this]; linarith
    · have : (b - a) * (1 + a + (1 - b)) = (b - a) * (2 + a - b) := by ring
      rw [this]; exact h2
  · right; left
    refine ⟨hnz, ?_, ?_⟩
    · have : (1 + a) * (1 - b) * (1 + a + (1 - b)) * (1 + a + (1 - b) + (b - a)) =
          2 * ((1 + a) * (1 - b) * (2 + a - b)) := by ring
      rw [this]; linarith
    · have : (b - a) * (1 + a + (1 - b)) = (b - a) * (2 + a - b) := by ring
      rw [this]; exact h2
  · right; right
    exact ⟨hnz, by linarith⟩

/-- `OfMatrix (matrixConstRow (1 + a) (1 - b) (b - a)) ≃ₙₐ[ℝ] E₉` when all three factors are
nonzero and both `(1 + a)(1 - b)(2 + a - b)` and `(b - a)(2 + a - b)` are negative. -/
theorem matrixTwoParam_equiv_E9 {a b : ℝ}
    (hnz : (1 + a) * (1 - b) * (b - a) ≠ 0)
    (h1 : (1 + a) * (1 - b) * (2 + a - b) < 0)
    (h2 : (b - a) * (2 + a - b) < 0) :
    Nonempty (OfMatrix (matrixConstRow (1 + a) (1 - b) (b - a)) ≃ₙₐ[ℝ] algE9) := by
  apply matrixConstRow_equiv_E9 hnz
  · have : (1 + a) * (1 - b) * (1 + a + (1 - b)) * (1 + a + (1 - b) + (b - a)) =
        2 * ((1 + a) * (1 - b) * (2 + a - b)) := by ring
    rw [this]; linarith
  · have : (b - a) * (1 + a + (1 - b)) = (b - a) * (2 + a - b) := by ring
    rw [this]; exact h2

/-- Exhaustive two-parameter classification: for every `(a, b) ∈ ℝ²`, the algebra
`OfMatrix (matrixConstRow (1 + a) (1 - b) (b - a))` is isomorphic to one of
`E₄, E₅, E₆, E₇, E₈, E₉`. -/
theorem matrixTwoParam_classification (a b : ℝ) :
    Nonempty (OfMatrix (matrixConstRow (1 + a) (1 - b) (b - a)) ≃ₙₐ[ℝ] algE4) ∨
    Nonempty (OfMatrix (matrixConstRow (1 + a) (1 - b) (b - a)) ≃ₙₐ[ℝ] algE5) ∨
    Nonempty (OfMatrix (matrixConstRow (1 + a) (1 - b) (b - a)) ≃ₙₐ[ℝ] algE6) ∨
    Nonempty (OfMatrix (matrixConstRow (1 + a) (1 - b) (b - a)) ≃ₙₐ[ℝ] algE7) ∨
    Nonempty (OfMatrix (matrixConstRow (1 + a) (1 - b) (b - a)) ≃ₙₐ[ℝ] algE8) ∨
    Nonempty (OfMatrix (matrixConstRow (1 + a) (1 - b) (b - a)) ≃ₙₐ[ℝ] algE9) :=
  matrixConstRow_classification (twoParam_row_sum a b)

/-! ### 2. Theorem 2 and Remark 2: Classification of `E₂^{[s,t]}` -/

/-- Helper relating `algChain2 a φ ψ s t` (for `t < a`) to the unscaled two-parameter algebra. -/
private noncomputable def chain2EquivTwoParam {a : ℝ} {φ ψ : ℝ → ℝ} {s t : ℝ} (hta : t < a) :
    algChain2 a φ ψ s t ≃ₙₐ[ℝ] OfMatrix (matrixConstRow (1 + ψ s) (1 - φ s) (φ s - ψ s)) := by
  have hm : matrixChain2 a φ ψ s t =
      (1 / 2 : ℝ) • matrixConstRow (1 + ψ s) (1 - φ s) (φ s - ψ s) := by
    rw [matrixChain2_of_lt _ _ hta]
    ext i j
    simp only [matrixConstRow_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> ring
  exact hm ▸ equivOfMatrixScale (matrixConstRow (1 + ψ s) (1 - φ s) (φ s - ψ s)) (by norm_num)

/-- Classification of `E₂^{[s,t]}` isomorphic to `E₄` for `t < a` when `(ψ(s), φ(s))` equals
`(1, 1)`, `(-1, -1)`, or `(-1, 1)`. -/
theorem algChain2_equiv_E4 {a : ℝ} {φ ψ : ℝ → ℝ} {s t : ℝ} (hta : t < a)
    (h : (ψ s = 1 ∧ φ s = 1) ∨ (ψ s = -1 ∧ φ s = -1) ∨ (ψ s = -1 ∧ φ s = 1)) :
    Nonempty (algChain2 a φ ψ s t ≃ₙₐ[ℝ] algE4) := by
  obtain ⟨e⟩ := matrixTwoParam_equiv_E4 h
  exact ⟨(chain2EquivTwoParam hta).trans e⟩

/-- Classification of `E₂^{[s,t]}` isomorphic to `E₅` for `t < a`. -/
theorem algChain2_equiv_E5 {a : ℝ} {φ ψ : ℝ → ℝ} {s t : ℝ} (hta : t < a)
    (h : (ψ s = -1 ∧ |φ s| < 1) ∨ (φ s = 1 ∧ |ψ s| < 1) ∨ (ψ s = φ s ∧ |ψ s| < 1)) :
    Nonempty (algChain2 a φ ψ s t ≃ₙₐ[ℝ] algE5) := by
  obtain ⟨e⟩ := matrixTwoParam_equiv_E5 h
  exact ⟨(chain2EquivTwoParam hta).trans e⟩

/-- Classification of `E₂^{[s,t]}` isomorphic to `E₆` for `t < a`. -/
theorem algChain2_equiv_E6 {a : ℝ} {φ ψ : ℝ → ℝ} {s t : ℝ} (hta : t < a)
    (h : (ψ s = -1 ∧ 1 < |φ s|) ∨ (φ s = 1 ∧ 1 < |ψ s|) ∨ (ψ s = φ s ∧ 1 < |ψ s|)) :
    Nonempty (algChain2 a φ ψ s t ≃ₙₐ[ℝ] algE6) := by
  obtain ⟨e⟩ := matrixTwoParam_equiv_E6 h
  exact ⟨(chain2EquivTwoParam hta).trans e⟩

/-- Classification of `E₂^{[s,t]}` isomorphic to `E₇` for `t < a`. -/
theorem algChain2_equiv_E7 {a : ℝ} {φ ψ : ℝ → ℝ} {s t : ℝ} (hta : t < a)
    (hnz : (1 + ψ s) * (1 - φ s) * (φ s - ψ s) ≠ 0)
    (h1 : 0 < (1 + ψ s) * (1 - φ s) * (2 + ψ s - φ s))
    (h2 : 0 < (φ s - ψ s) * (2 + ψ s - φ s)) :
    Nonempty (algChain2 a φ ψ s t ≃ₙₐ[ℝ] algE7) := by
  obtain ⟨e⟩ := matrixTwoParam_equiv_E7 hnz h1 h2
  exact ⟨(chain2EquivTwoParam hta).trans e⟩

/-- Classification of `E₂^{[s,t]}` isomorphic to `E₈` for `t < a`. -/
theorem algChain2_equiv_E8 {a : ℝ} {φ ψ : ℝ → ℝ} {s t : ℝ} (hta : t < a)
    (h : ((1 + ψ s) * (1 - φ s) * (φ s - ψ s) ≠ 0 ∧
            0 < (1 + ψ s) * (1 - φ s) * (2 + ψ s - φ s) ∧
            (φ s - ψ s) * (2 + ψ s - φ s) < 0) ∨
         ((1 + ψ s) * (1 - φ s) * (φ s - ψ s) ≠ 0 ∧
            (1 + ψ s) * (1 - φ s) * (2 + ψ s - φ s) < 0 ∧
            0 < (φ s - ψ s) * (2 + ψ s - φ s)) ∨
         ((1 + ψ s) * (1 - φ s) * (φ s - ψ s) ≠ 0 ∧ 2 + ψ s - φ s = 0)) :
    Nonempty (algChain2 a φ ψ s t ≃ₙₐ[ℝ] algE8) := by
  obtain ⟨e⟩ := matrixTwoParam_equiv_E8 h
  exact ⟨(chain2EquivTwoParam hta).trans e⟩

/-- Classification of `E₂^{[s,t]}` isomorphic to `E₉` for `t < a`. -/
theorem algChain2_equiv_E9 {a : ℝ} {φ ψ : ℝ → ℝ} {s t : ℝ} (hta : t < a)
    (hnz : (1 + ψ s) * (1 - φ s) * (φ s - ψ s) ≠ 0)
    (h1 : (1 + ψ s) * (1 - φ s) * (2 + ψ s - φ s) < 0)
    (h2 : (φ s - ψ s) * (2 + ψ s - φ s) < 0) :
    Nonempty (algChain2 a φ ψ s t ≃ₙₐ[ℝ] algE9) := by
  obtain ⟨e⟩ := matrixTwoParam_equiv_E9 hnz h1 h2
  exact ⟨(chain2EquivTwoParam hta).trans e⟩

/-- For all `(s, t)` with `t ≥ a`, `E₂^{[s,t]}` is isomorphic to `E₀`. -/
theorem algChain2_equiv_E0 {a : ℝ} {φ ψ : ℝ → ℝ} {s t : ℝ} (hta : a ≤ t) :
    Nonempty (algChain2 a φ ψ s t ≃ₙₐ[ℝ] algE0) :=
  ⟨matrixChain2_of_le φ ψ hta ▸ NonUnitalAlgEquiv.refl ℝ algE0⟩

/-- For any `s, t ∈ ℝ`, `E₂^{[s,t]}` is not isomorphic to `E₁, E₂, E₃, E₁₀, E₁₁`, or `E₁₂`. -/
theorem algChain2_not_equiv_E1_E2_E3_E10_E11_E12 (a : ℝ) (φ ψ : ℝ → ℝ) (s t : ℝ) :
    IsEmpty (algChain2 a φ ψ s t ≃ₙₐ[ℝ] algE1) ∧
    IsEmpty (algChain2 a φ ψ s t ≃ₙₐ[ℝ] algE2) ∧
    IsEmpty (algChain2 a φ ψ s t ≃ₙₐ[ℝ] algE3) ∧
    IsEmpty (algChain2 a φ ψ s t ≃ₙₐ[ℝ] algE10) ∧
    IsEmpty (algChain2 a φ ψ s t ≃ₙₐ[ℝ] algE11) ∧
    IsEmpty (algChain2 a φ ψ s t ≃ₙₐ[ℝ] algE12) := by
  by_cases hta : t < a
  · have hsum : (1 + ψ s) / 2 + (1 - φ s) / 2 + (φ s - ψ s) / 2 ≠ 0 := by
      have : (1 + ψ s) / 2 + (1 - φ s) / 2 + (φ s - ψ s) / 2 = 1 := by ring
      rw [this]; norm_num
    change IsEmpty (OfMatrix (matrixChain2 a φ ψ s t) ≃ₙₐ[ℝ] algE1) ∧
      IsEmpty (OfMatrix (matrixChain2 a φ ψ s t) ≃ₙₐ[ℝ] algE2) ∧
      IsEmpty (OfMatrix (matrixChain2 a φ ψ s t) ≃ₙₐ[ℝ] algE3) ∧
      IsEmpty (OfMatrix (matrixChain2 a φ ψ s t) ≃ₙₐ[ℝ] algE10) ∧
      IsEmpty (OfMatrix (matrixChain2 a φ ψ s t) ≃ₙₐ[ℝ] algE11) ∧
      IsEmpty (OfMatrix (matrixChain2 a φ ψ s t) ≃ₙₐ[ℝ] algE12)
    rw [matrixChain2_of_lt φ ψ hta]
    exact ⟨not_equiv_E1_of_matrixConstRow hsum,
      not_equiv_E2_of_matrixConstRow hsum,
      not_equiv_E3_of_matrixConstRow hsum,
      not_equiv_E10_of_matrixConstRow hsum,
      not_equiv_E11_of_matrixConstRow hsum,
      not_equiv_E12_of_matrixConstRow hsum⟩
  · change IsEmpty (OfMatrix (matrixChain2 a φ ψ s t) ≃ₙₐ[ℝ] algE1) ∧
      IsEmpty (OfMatrix (matrixChain2 a φ ψ s t) ≃ₙₐ[ℝ] algE2) ∧
      IsEmpty (OfMatrix (matrixChain2 a φ ψ s t) ≃ₙₐ[ℝ] algE3) ∧
      IsEmpty (OfMatrix (matrixChain2 a φ ψ s t) ≃ₙₐ[ℝ] algE10) ∧
      IsEmpty (OfMatrix (matrixChain2 a φ ψ s t) ≃ₙₐ[ℝ] algE11) ∧
      IsEmpty (OfMatrix (matrixChain2 a φ ψ s t) ≃ₙₐ[ℝ] algE12)
    rw [matrixChain2_of_le φ ψ (not_lt.mp hta)]
    exact ⟨not_equiv_E0_of_exists_nonzero (i := 0) (j := 0) (by simp),
      not_equiv_E0_of_exists_nonzero (i := 0) (j := 0) (by simp),
      not_equiv_E0_of_exists_nonzero (i := 0) (j := 0) (by simp),
      not_equiv_E0_of_exists_nonzero (i := 2) (j := 0) (by simp),
      not_equiv_E0_of_exists_nonzero (i := 1) (j := 0) (by simp),
      not_equiv_E0_of_exists_nonzero (i := 1) (j := 0) (by simp)⟩

/-! ### 3. Example 2 -/

/-- Parameter function `φ(s) = s² - 8s + 13` for the explicit `E₂^{[s,t]}` time-partition. -/
def example2Phi (s : ℝ) : ℝ := s ^ 2 - 8 * s + 13

theorem example2Phi_def (s : ℝ) : example2Phi s = s ^ 2 - 8 * s + 13 := rfl

@[simp, grind =] theorem example2Phi_apply (s : ℝ) : example2Phi s = s ^ 2 - 8 * s + 13 := rfl

/-- Parameter function `ψ(s) = s² - 5` for the explicit `E₂^{[s,t]}` time-partition. -/
def example2Psi (s : ℝ) : ℝ := s ^ 2 - 5

theorem example2Psi_def (s : ℝ) : example2Psi s = s ^ 2 - 5 := rfl

@[simp, grind =] theorem example2Psi_apply (s : ℝ) : example2Psi s = s ^ 2 - 5 := rfl

/-- Complete time-domain classification of `E₂^{[s,t]}` for `φ(s) = s² - 8s + 13` and
`ψ(s) = s² - 5` on `0 ≤ s`. -/
theorem example2_classification {a s t : ℝ} (hs : 0 ≤ s) :
    (t < a →
      (s = 2 → Nonempty (algChain2 a example2Phi example2Psi s t ≃ₙₐ[ℝ] algE4)) ∧
      (s = 9 / 4 → Nonempty (algChain2 a example2Phi example2Psi s t ≃ₙₐ[ℝ] algE5)) ∧
      (s = 6 → Nonempty (algChain2 a example2Phi example2Psi s t ≃ₙₐ[ℝ] algE6)) ∧
      ((2 < s ∧ s < 9 / 4) →
        Nonempty (algChain2 a example2Phi example2Psi s t ≃ₙₐ[ℝ] algE7)) ∧
      ((9 / 4 < s ∧ s < 6) →
        Nonempty (algChain2 a example2Phi example2Psi s t ≃ₙₐ[ℝ] algE8)) ∧
      (((0 ≤ s ∧ s < 2) ∨ 6 < s) →
        Nonempty (algChain2 a example2Phi example2Psi s t ≃ₙₐ[ℝ] algE9))) ∧
    (a ≤ t → Nonempty (algChain2 a example2Phi example2Psi s t ≃ₙₐ[ℝ] algE0)) := by
  have h1 : 1 + example2Psi s = (s - 2) * (s + 2) := by dsimp [example2Psi]; ring
  have h2 : 1 - example2Phi s = -(s - 2) * (s - 6) := by dsimp [example2Phi]; ring
  have h3 : example2Phi s - example2Psi s = -2 * (4 * s - 9) := by
    dsimp [example2Phi, example2Psi]; ring
  have h4 : 2 + example2Psi s - example2Phi s = 8 * (s - 2) := by
    dsimp [example2Phi, example2Psi]; ring
  refine ⟨fun hta ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun hta ↦ algChain2_equiv_E0 hta⟩
  · intro rfl
    exact algChain2_equiv_E4 hta (Or.inr (Or.inr ⟨by norm_num [example2Psi],
      by norm_num [example2Phi]⟩))
  · intro rfl
    exact algChain2_equiv_E5 hta (Or.inr (Or.inr ⟨by norm_num [example2Phi, example2Psi],
      by norm_num [example2Psi]⟩))
  · intro rfl
    exact algChain2_equiv_E6 hta (Or.inr (Or.inl ⟨by norm_num [example2Phi],
      by norm_num [example2Psi]⟩))
  · rintro ⟨hs2, hs94⟩
    have h1p : 0 < 1 + example2Psi s := by rw [h1]; nlinarith
    have h2p : 0 < 1 - example2Phi s := by rw [h2]; nlinarith
    have h3p : 0 < example2Phi s - example2Psi s := by rw [h3]; linarith
    have h4p : 0 < 2 + example2Psi s - example2Phi s := by rw [h4]; linarith
    exact algChain2_equiv_E7 hta
      (mul_ne_zero (mul_ne_zero (ne_of_gt h1p) (ne_of_gt h2p)) (ne_of_gt h3p))
      (mul_pos (mul_pos h1p h2p) h4p)
      (mul_pos h3p h4p)
  · rintro ⟨hs94, hs6⟩
    have h1p : 0 < 1 + example2Psi s := by rw [h1]; nlinarith
    have h2p : 0 < 1 - example2Phi s := by rw [h2]; nlinarith
    have h3n : example2Phi s - example2Psi s < 0 := by rw [h3]; linarith
    have h4p : 0 < 2 + example2Psi s - example2Phi s := by rw [h4]; linarith
    exact algChain2_equiv_E8 hta (Or.inl
      ⟨mul_ne_zero (mul_ne_zero (ne_of_gt h1p) (ne_of_gt h2p)) (ne_of_lt h3n),
       mul_pos (mul_pos h1p h2p) h4p,
       mul_neg_of_neg_of_pos h3n h4p⟩)
  · rintro (⟨_, hs2⟩ | hs6)
    · have h1n : 1 + example2Psi s < 0 := by rw [h1]; nlinarith
      have h2n : 1 - example2Phi s < 0 := by rw [h2]; nlinarith
      have h3p : 0 < example2Phi s - example2Psi s := by rw [h3]; linarith
      have h4n : 2 + example2Psi s - example2Phi s < 0 := by rw [h4]; linarith
      exact algChain2_equiv_E9 hta
        (mul_ne_zero (mul_ne_zero (ne_of_lt h1n) (ne_of_lt h2n)) (ne_of_gt h3p))
        (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h1n h2n) h4n)
        (mul_neg_of_pos_of_neg h3p h4n)
    · have h1p : 0 < 1 + example2Psi s := by rw [h1]; nlinarith
      have h2n : 1 - example2Phi s < 0 := by rw [h2]; nlinarith
      have h3n : example2Phi s - example2Psi s < 0 := by rw [h3]; linarith
      have h4p : 0 < 2 + example2Psi s - example2Phi s := by rw [h4]; linarith
      exact algChain2_equiv_E9 hta
        (mul_ne_zero (mul_ne_zero (ne_of_gt h1p) (ne_of_lt h2n)) (ne_of_lt h3n))
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1p h2n) h4p)
        (mul_neg_of_neg_of_pos h3n h4p)

end Papers.arxiv_2107_02756
