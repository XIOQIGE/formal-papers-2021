module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A. Brualdi, Geir Dahl,
   "Sign-restricted matrices of 0's, 1's, and −1's", arXiv:2101.04150 (arXiv:2101.04150v1),
   https://arxiv.org/abs/2101.04150, DOI: https://doi.org/10.1016/j.laa.2021.01.001. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GaleRyser.Interchange
public import Papers.arxiv_2101_04150.Defs

/-!
# Joint Realizations, Signed Matrices, and the Anstee--Brualdi--Ross Theorem

Formalization of Section 6 ("Coda") of Brualdi and Dahl (2021), covering joint `{0, 1}`-matrix
realizations, the canonical positive/negative decomposition of `{-1, 0, 1}`-matrices and its
correspondence with joint realizations, the Anstee--Brualdi--Ross theorem, and a complete
4-point errata disproof and sharp repaired characterizations for the unit-margin corollary.

## Main declarations

* **Joint realizations & line-sum algebra**: `IsJointRealizationOf`,
  `isJointRealizationOf_def`, `isJointRealizationOf_iff`,
  `IsJointRealizationOf.isZeroOneValued_sum`, `IsJointRealizationOf.rowSum_sum`,
  `IsJointRealizationOf.colSum_sum`, `areDisjointBinary_of_isZeroOneValued_add`,
  `HasJointRealization`, `hasJointRealization_def`,
  `hasJointRealization_iff_exists`, `HasJointRealization.exists_isZeroOneValued`,
  `exists_not_hasJointRealization_of_all_nonempty`.
* **Signed-matrix decomposition & correspondence**: `signPosPart`, `signNegPart`,
  `signPosPart_def`, `signNegPart_def`, `signPosPart_apply`,
  `signNegPart_apply`, `isZeroOneValued_signPosPart`,
  `isZeroOneValued_signNegPart`, `areDisjointBinary_signPosPart_signNegPart`,
  `IsSignValued.signPosPart_sub_signNegPart`, `existsUnique_signValued_decomp`,
  `signPosPart_add_signNegPart_isZeroOneValued`, `signValuedEquivDisjointBinary`,
  `IsSignValued.isJointRealizationOf_signPosPart_signNegPart`,
  `IsJointRealizationOf.isSignValued_sub`, `IsJointRealizationOf.rowSum_sub`,
  `IsJointRealizationOf.colSum_sub`.
* **Theorem 6.1 (Anstee--Brualdi--Ross) & sharpness**: `hasJointRealization_iff`,
  `exists_isJointRealizationOf_iff`,
  `exists_counterexample_joint_without_nonneg_S₁`,
  `exists_counterexample_joint_without_row_gap`.
* **Corollary 6.2 errata disproof, repaired forms, and witnesses**: `allOnesVec`,
  `allOnesVec_def`, `allOnesVec_apply`,
  `exists_counterexample_cor_joint_disjoint`,
  `exists_zeroOne_sub_eq_allOnes_iff`,
  `hasJointRealization_allOnes_iff`,
  `hasJointRealization_allOnes_iff_exists_zeroOne_sub_le`,
  `exists_cor_joint_witness_fin3`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.04150v1`), Section 6
("Coda", lines 1322--1347):
* Lines 1326--1328: `IsJointRealizationOf`, `HasJointRealization`, and the
  sum/disjointness equivalences (`IsJointRealizationOf.isZeroOneValued_sum`,
  `areDisjointBinary_of_isZeroOneValued_add`).
* Line 1329--1330: `signPosPart`, `signNegPart`,
  `existsUnique_signValued_decomp`, `signValuedEquivDisjointBinary`, and the
  forward/reverse correspondences between `{-1, 0, 1}`-matrices and joint realizations.
* Line 1332--1333: `HasJointRealization.exists_isZeroOneValued` and
  `exists_not_hasJointRealization_of_all_nonempty`.
* Theorem 6.1 (``, lines 1334--1337): `hasJointRealization_iff`,
  `exists_isJointRealizationOf_iff`, and sharpness witnesses
  `exists_counterexample_joint_without_nonneg_S₁`,
  `exists_counterexample_joint_without_row_gap`.
* Corollary 6.2 (``, lines 1341--1346): `allOnesVec`,
  `exists_counterexample_cor_joint_disjoint`, `exists_zeroOne_sub_eq_allOnes_iff`,
  `hasJointRealization_allOnes_iff`,
  `hasJointRealization_allOnes_iff_exists_zeroOne_sub_le`, and
  `exists_cor_joint_witness_fin3`.

## Formalization Notes

* **Line 1329 (`\mathcal{A}^{\pm}(R,S)` sign-matrix joint realization prose)**: The informal
  sentence at lines 1329--1330 writes that every matrix in `\mathcal{A}^{\pm}(R,S)` gives a joint
  realization of `\mathcal{A}(R,S)`, whereas the preceding sentences correctly define the joint
  realization for `A' = A₁ + A₂ ∈ \mathcal{A}(R₁ + R₂, S₁ + S₂)` with `A = A₁ - A₂ ∈
  \mathcal{A}^{\pm}(R₁ - R₂, S₁ - S₂)`. Both line-sum pairs are explicitly distinguished in
  `IsSignValued.isJointRealizationOf_signPosPart_signNegPart` and
  `IsJointRealizationOf.isSignValued_sub`.
* **Line 1332 ("both `\mathcal{A}(R₁,S₁)` and `\mathcal{A}(R₁,S₁)`")**: Typo in the source for
  `\mathcal{A}(R₁,S₁)` and `\mathcal{A}(R₂,S₂)`.
* **Theorem 6.1 (``, lines 1334--1337)**: The theorem relies on Section 6's
  standing assumption at line 1326 that `R₁, R₂, S₁, S₂` are nonnegative integral vectors; in
  particular `0 ≤ S₁ j` is essential (`exists_counterexample_joint_without_nonneg_S₁`).
* **Corollary 6.2 (``, lines 1341--1346)**: As stated in the source, Corollary 6.2
  claims that for nonnegative `R, S` there exists `A = A₁ - A₂ ∈ \mathcal{A}^{\pm}(e, e)` with
  `A₁ ∈ \mathcal{A}(R, S)` iff `\mathcal{A}(R, S) ≠ ∅` and `\mathcal{A}(R - e, S - e) ≠ ∅`.
  Under the disjoint decomposition `A₁ ⊓ A₂ = ∅` from line 1329, this is false: for `n = 2`,
  `R = S = (2, 2)`, and `e = (1, 1)`, both `\mathcal{A}(R, S)` and `\mathcal{A}(R - e, S - e)`
  are nonempty, yet `A₁ ⊓ A₂ = ∅` forces `A₁ + A₂` `{0, 1}`-valued so `A₂ = 0` and
  `A₁ - A₂ = A₁` has row sums `(2, 2) ≠ (1, 1)` (`exists_counterexample_cor_joint_disjoint`).
  Notice also that `A₁ ∈ \mathcal{A}(R, S)` and `A₁ - A₂ ∈ \mathcal{A}^{\pm}(e, e)` would give
  `A₂` line sums `(R - e, S - e)`, whereas Theorem 6.1 at `R₁ = e, S₁ = e` decomposes `A₁` as
  `B₁ + B₂` with `B₁ ∈ \mathcal{A}(e, e)` and `B₂ ∈ \mathcal{A}(R - e, S - e)` (so `B₂ ≤ A₁`,
  and `A₁ - B₂ = B₁ ∈ \mathcal{A}(e, e)` is `{0, 1}`-valued). We prove both exact repairs:
  1. Dropping `A₁ ⊓ A₂ = ∅` (`exists_zeroOne_sub_eq_allOnes_iff`, allowing overlap `A₂`
     with `(R - e, S - e)` so `A₁ - A₂ ∈ \mathcal{A}^{\pm}(e, e)`), and
  2. Specializing Theorem 6.1 directly at `R₁ = e, S₁ = e, k = 1`
     (`hasJointRealization_allOnes_iff` and
     `hasJointRealization_allOnes_iff_exists_zeroOne_sub_le`).
-/

@[expose] public section

namespace Papers.arxiv_2101_04150

open Finset Matrix

/-! ### 1. Joint realizations of `{0, 1}`-matrices -/

section JointRealizationDefs

variable {m n : ℕ}

/-- A pair `(B₁, B₂)` of `m × n` integer matrices is an `(R₁, S₁; R₂, S₂)` **joint realization** of
`B` if `B₁` is a `{0, 1}`-matrix with line sums `(R₁, S₁)`, `B₂` is a `{0, 1}`-matrix with line
sums `(R₂, S₂)`, `B₁` and `B₂` are entrywise disjoint (`AreDisjointBinary B₁ B₂`), and
`B = B₁ + B₂`. -/
def IsJointRealizationOf (R₁ : Fin m → ℤ) (S₁ : Fin n → ℤ)
    (R₂ : Fin m → ℤ) (S₂ : Fin n → ℤ) (B₁ B₂ B : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  B₁.IsZeroOneValued ∧ B₁.rowSum = R₁ ∧ B₁.colSum = S₁ ∧
    B₂.IsZeroOneValued ∧ B₂.rowSum = R₂ ∧ B₂.colSum = S₂ ∧
    AreDisjointBinary B₁ B₂ ∧ B = B₁ + B₂

theorem isJointRealizationOf_def (R₁ : Fin m → ℤ) (S₁ : Fin n → ℤ)
    (R₂ : Fin m → ℤ) (S₂ : Fin n → ℤ) (B₁ B₂ B : Matrix (Fin m) (Fin n) ℤ) :
    IsJointRealizationOf R₁ S₁ R₂ S₂ B₁ B₂ B ↔
      B₁.IsZeroOneValued ∧ B₁.rowSum = R₁ ∧ B₁.colSum = S₁ ∧
        B₂.IsZeroOneValued ∧ B₂.rowSum = R₂ ∧ B₂.colSum = S₂ ∧
        AreDisjointBinary B₁ B₂ ∧ B = B₁ + B₂ := Iff.rfl

@[simp, grind =]
theorem isJointRealizationOf_iff {R₁ : Fin m → ℤ} {S₁ : Fin n → ℤ}
    {R₂ : Fin m → ℤ} {S₂ : Fin n → ℤ} {B₁ B₂ B : Matrix (Fin m) (Fin n) ℤ} :
    IsJointRealizationOf R₁ S₁ R₂ S₂ B₁ B₂ B ↔
      B₁.IsZeroOneValued ∧ B₁.rowSum = R₁ ∧ B₁.colSum = S₁ ∧
        B₂.IsZeroOneValued ∧ B₂.rowSum = R₂ ∧ B₂.colSum = S₂ ∧
        AreDisjointBinary B₁ B₂ ∧ B = B₁ + B₂ := Iff.rfl

/-- If `B₁ + B₂` is `{0, 1}`-valued over `ℤ`, then `B₁` and `B₂` cannot both have entry `1` at
any position (`AreDisjointBinary B₁ B₂`). -/
theorem areDisjointBinary_of_isZeroOneValued_add {α β : Type*} {B₁ B₂ : Matrix α β ℤ}
    (hsum : (B₁ + B₂).IsZeroOneValued) :
    AreDisjointBinary B₁ B₂ := by
  rw [areDisjointBinary_iff]
  intro i j ⟨h1, h2⟩
  have h12 := (isZeroOneValued_iff.mp hsum) i j
  simp only [Matrix.add_apply, h1, h2] at h12
  omega

/-- If `B₁` and `B₂` are `{0, 1}`-valued and entrywise disjoint, then `B₁ + B₂` is `{0, 1}`-valued.
-/
theorem isZeroOneValued_add_of_areDisjointBinary {α β : Type*} {B₁ B₂ : Matrix α β ℤ}
    (hB₁ : B₁.IsZeroOneValued) (hB₂ : B₂.IsZeroOneValued) (hdisj : AreDisjointBinary B₁ B₂) :
    (B₁ + B₂).IsZeroOneValued := by
  rw [isZeroOneValued_iff] at hB₁ hB₂ ⊢
  rw [areDisjointBinary_iff] at hdisj
  intro i j
  have hd := hdisj i j
  rcases hB₁ i j with h1 | h1 <;> rcases hB₂ i j with h2 | h2 <;> simp_all [Matrix.add_apply]

/-- The combined matrix `B` in a joint realization `(B₁, B₂)` is `{0, 1}`-valued. -/
theorem IsJointRealizationOf.isZeroOneValued_sum {R₁ : Fin m → ℤ} {S₁ : Fin n → ℤ}
    {R₂ : Fin m → ℤ} {S₂ : Fin n → ℤ} {B₁ B₂ B : Matrix (Fin m) (Fin n) ℤ}
    (h : IsJointRealizationOf R₁ S₁ R₂ S₂ B₁ B₂ B) : B.IsZeroOneValued := by
  rcases isJointRealizationOf_iff.mp h with ⟨hB₁, _, _, hB₂, _, _, hdisj, rfl⟩
  exact isZeroOneValued_add_of_areDisjointBinary hB₁ hB₂ hdisj

/-- The combined matrix `B` in an `(R₁, S₁; R₂, S₂)` joint realization has row sum vector
`R₁ + R₂`. -/
theorem IsJointRealizationOf.rowSum_sum {R₁ : Fin m → ℤ} {S₁ : Fin n → ℤ}
    {R₂ : Fin m → ℤ} {S₂ : Fin n → ℤ} {B₁ B₂ B : Matrix (Fin m) (Fin n) ℤ}
    (h : IsJointRealizationOf R₁ S₁ R₂ S₂ B₁ B₂ B) : B.rowSum = R₁ + R₂ := by
  rcases isJointRealizationOf_iff.mp h with ⟨_, hB₁r, _, _, hB₂r, _, _, rfl⟩
  rw [rowSum_add, hB₁r, hB₂r]

/-- The combined matrix `B` in an `(R₁, S₁; R₂, S₂)` joint realization has column sum vector
`S₁ + S₂`. -/
theorem IsJointRealizationOf.colSum_sum {R₁ : Fin m → ℤ} {S₁ : Fin n → ℤ}
    {R₂ : Fin m → ℤ} {S₂ : Fin n → ℤ} {B₁ B₂ B : Matrix (Fin m) (Fin n) ℤ}
    (h : IsJointRealizationOf R₁ S₁ R₂ S₂ B₁ B₂ B) : B.colSum = S₁ + S₂ := by
  rcases isJointRealizationOf_iff.mp h with ⟨_, _, hB₁c, _, _, hB₂c, _, rfl⟩
  rw [colSum_add, hB₁c, hB₂c]

/-- The class `𝒜(R, S)` has an `(R₁, S₁; R₂, S₂)` **joint realization** if `R = R₁ + R₂`,
`S = S₁ + S₂`, and there exist `{0, 1}`-matrices `B₁, B₂` with line sums `(R₁, S₁)` and `(R₂, S₂)`
whose sum `B₁ + B₂` is a `{0, 1}`-matrix (equivalently `AreDisjointBinary B₁ B₂`). -/
def HasJointRealization (R : Fin m → ℤ) (S : Fin n → ℤ)
    (R₁ : Fin m → ℤ) (S₁ : Fin n → ℤ) (R₂ : Fin m → ℤ) (S₂ : Fin n → ℤ) : Prop :=
  R = R₁ + R₂ ∧ S = S₁ + S₂ ∧
    ∃ B₁ B₂ : Matrix (Fin m) (Fin n) ℤ, IsJointRealizationOf R₁ S₁ R₂ S₂ B₁ B₂ (B₁ + B₂)

theorem hasJointRealization_def (R : Fin m → ℤ) (S : Fin n → ℤ)
    (R₁ : Fin m → ℤ) (S₁ : Fin n → ℤ) (R₂ : Fin m → ℤ) (S₂ : Fin n → ℤ) :
    HasJointRealization R S R₁ S₁ R₂ S₂ ↔
      R = R₁ + R₂ ∧ S = S₁ + S₂ ∧
        ∃ B₁ B₂ : Matrix (Fin m) (Fin n) ℤ, IsJointRealizationOf R₁ S₁ R₂ S₂ B₁ B₂ (B₁ + B₂) :=
  Iff.rfl

/-- Characterization of `HasJointRealization` directly in terms of entrywise disjoint `{0, 1}`
matrices `B₁, B₂` realizing `(R₁, S₁)` and `(R₂, S₂)`. -/
theorem hasJointRealization_iff_exists {R : Fin m → ℤ} {S : Fin n → ℤ}
    {R₁ : Fin m → ℤ} {S₁ : Fin n → ℤ} {R₂ : Fin m → ℤ} {S₂ : Fin n → ℤ} :
    HasJointRealization R S R₁ S₁ R₂ S₂ ↔
      R = R₁ + R₂ ∧ S = S₁ + S₂ ∧
        ∃ B₁ B₂ : Matrix (Fin m) (Fin n) ℤ,
          B₁.IsZeroOneValued ∧ B₂.IsZeroOneValued ∧ AreDisjointBinary B₁ B₂ ∧
            B₁.rowSum = R₁ ∧ B₁.colSum = S₁ ∧ B₂.rowSum = R₂ ∧ B₂.colSum = S₂ := by
  simp only [hasJointRealization_def, isJointRealizationOf_iff, and_true]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun ⟨B₁, B₂, h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨B₁, B₂, h1, h4, h7, h2, h3, h5, h6⟩,
    fun ⟨B₁, B₂, h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨B₁, B₂, h1, h4, h5, h2, h6, h7, h3⟩⟩

/-- Necessary condition for a joint realization: `𝒜(R, S)` (and `𝒜(R₁, S₁)`, `𝒜(R₂, S₂)`) must be
nonempty. -/
theorem HasJointRealization.exists_isZeroOneValued {R : Fin m → ℤ} {S : Fin n → ℤ}
    {R₁ : Fin m → ℤ} {S₁ : Fin n → ℤ} {R₂ : Fin m → ℤ} {S₂ : Fin n → ℤ}
    (h : HasJointRealization R S R₁ S₁ R₂ S₂) :
    (∃ B : Matrix (Fin m) (Fin n) ℤ, B.IsZeroOneValued ∧ B.rowSum = R ∧ B.colSum = S) ∧
      (∃ B₁ : Matrix (Fin m) (Fin n) ℤ, B₁.IsZeroOneValued ∧ B₁.rowSum = R₁ ∧ B₁.colSum = S₁) ∧
      (∃ B₂ : Matrix (Fin m) (Fin n) ℤ, B₂.IsZeroOneValued ∧ B₂.rowSum = R₂ ∧ B₂.colSum = S₂) := by
  rcases (hasJointRealization_def R S R₁ S₁ R₂ S₂).mp h with ⟨rfl, rfl, B₁, B₂, hJ⟩
  have h01 : (B₁ + B₂).IsZeroOneValued := hJ.isZeroOneValued_sum
  have hr : (B₁ + B₂).rowSum = R₁ + R₂ := hJ.rowSum_sum
  have hc : (B₁ + B₂).colSum = S₁ + S₂ := hJ.colSum_sum
  rcases isJointRealizationOf_iff.mp hJ with ⟨hB₁, hB₁r, hB₁c, hB₂, hB₂r, hB₂c, _, _⟩
  exact ⟨⟨B₁ + B₂, h01, hr, hc⟩, ⟨B₁, hB₁, hB₁r, hB₁c⟩, ⟨B₂, hB₂, hB₂r, hB₂c⟩⟩

/-- Nonemptiness of `𝒜(R₁, S₁)`, `𝒜(R₂, S₂)`, and `𝒜(R₁ + R₂, S₁ + S₂)` is not sufficient in
general for `(R₁, S₁; R₂, S₂)` joint realization: on `Fin 3 × Fin 3` with `R₁ = ![0, 1, 2]`,
`S₁ = ![0, 1, 2]`, `R₂ = ![1, 2, 0]`, `S₂ = ![2, 0, 1]`, all three classes are nonempty, yet their
unique realizations in `𝒜(R₁, S₁)` and `𝒜(R₂, S₂)` overlap at `(1, 2)`. -/
theorem exists_not_hasJointRealization_of_all_nonempty :
    ∃ R₁ R₂ : Fin 3 → ℤ, ∃ S₁ S₂ : Fin 3 → ℤ,
      (∃ B₁ : Matrix (Fin 3) (Fin 3) ℤ, B₁.IsZeroOneValued ∧ B₁.rowSum = R₁ ∧ B₁.colSum = S₁) ∧
      (∃ B₂ : Matrix (Fin 3) (Fin 3) ℤ, B₂.IsZeroOneValued ∧ B₂.rowSum = R₂ ∧ B₂.colSum = S₂) ∧
      (∃ B : Matrix (Fin 3) (Fin 3) ℤ,
        B.IsZeroOneValued ∧ B.rowSum = R₁ + R₂ ∧ B.colSum = S₁ + S₂) ∧
      ¬ HasJointRealization (R₁ + R₂) (S₁ + S₂) R₁ S₁ R₂ S₂ := by
  let R₁ : Fin 3 → ℤ := ![0, 1, 2]
  let S₁ : Fin 3 → ℤ := ![0, 1, 2]
  let R₂ : Fin 3 → ℤ := ![1, 2, 0]
  let S₂ : Fin 3 → ℤ := ![2, 0, 1]
  refine ⟨R₁, R₂, S₁, S₂, ?_, ?_, ?_, ?_⟩
  · refine ⟨Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, 1, 1]], ?_, ?_, ?_⟩
    · rw [isZeroOneValued_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp
    · ext i; fin_cases i <;> simp [R₁, rowSum_apply, Fin.sum_univ_three]
    · ext j; fin_cases j <;> simp [S₁, colSum_apply, Fin.sum_univ_three]
  · refine ⟨Matrix.of ![![1, 0, 0], ![1, 0, 1], ![0, 0, 0]], ?_, ?_, ?_⟩
    · rw [isZeroOneValued_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp
    · ext i; fin_cases i <;> simp [R₂, rowSum_apply, Fin.sum_univ_three]
    · ext j; fin_cases j <;> simp [S₂, colSum_apply, Fin.sum_univ_three]
  · refine ⟨Matrix.of ![![0, 0, 1], ![1, 1, 1], ![1, 0, 1]], ?_, ?_, ?_⟩
    · rw [isZeroOneValued_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp
    · ext i; fin_cases i <;> simp [R₁, R₂, rowSum_apply, Fin.sum_univ_three]
    · ext j; fin_cases j <;> simp [S₁, S₂, colSum_apply, Fin.sum_univ_three]
  · rw [hasJointRealization_iff_exists]
    rintro ⟨_, _, B₁, B₂, hB₁, hB₂, hdisj, hB₁r, hB₁c, hB₂r, hB₂c⟩
    have hB₁_01 := isZeroOneValued_iff.mp hB₁
    have hB₂_01 := isZeroOneValued_iff.mp hB₂
    have hB₁r0 := congr_fun hB₁r 0
    have hB₁c2 := congr_fun hB₁c 2
    have hB₂r2 := congr_fun hB₂r 2
    have hB₂c2 := congr_fun hB₂c 2
    simp only [R₁, S₁, R₂, S₂, rowSum_apply, colSum_apply, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val] at hB₁r0 hB₁c2 hB₂r2 hB₂c2
    have hB₁02 : B₁ 0 2 = 0 := by
      rcases hB₁_01 0 0 with h0 | h0 <;> rcases hB₁_01 0 1 with h1 | h1 <;>
        rcases hB₁_01 0 2 with h2 | h2 <;> omega
    have hB₁12 : B₁ 1 2 = 1 := by
      rcases hB₁_01 1 2 with h1 | h1 <;> rcases hB₁_01 2 2 with h2 | h2 <;> omega
    have hB₂22 : B₂ 2 2 = 0 := by
      rcases hB₂_01 2 0 with h0 | h0 <;> rcases hB₂_01 2 1 with h1 | h1 <;>
        rcases hB₂_01 2 2 with h2 | h2 <;> omega
    have hB₂11 : B₂ 1 1 = 0 := by
      have hB₂c1 := congr_fun hB₂c 1
      simp only [S₂, colSum_apply, Fin.sum_univ_three, Matrix.cons_val_one,
        Matrix.cons_val_zero] at hB₂c1
      rcases hB₂_01 0 1 with h01 | h01 <;> rcases hB₂_01 1 1 with h11 | h11 <;>
        rcases hB₂_01 2 1 with h21 | h21 <;> omega
    have hB₂12 : B₂ 1 2 = 1 := by
      have hB₂r1 := congr_fun hB₂r 1
      simp only [R₂, rowSum_apply, Fin.sum_univ_three, Matrix.cons_val_one,
        Matrix.cons_val_zero] at hB₂r1
      rcases hB₂_01 1 0 with h10 | h10 <;> rcases hB₂_01 1 2 with h12 | h12 <;> omega
    exact (areDisjointBinary_iff.mp hdisj) 1 2 ⟨hB₁12, hB₂12⟩

end JointRealizationDefs

/-! ### 2. Canonical decomposition of `{-1, 0, 1}`-matrices and signed/joint correspondence -/

section SignedMatrixDecomposition

variable {α β : Type*}

/-- Positive part `A₁` of an integer matrix `A`: `1` where `A i j = 1` and `0` elsewhere. -/
def signPosPart (A : Matrix α β ℤ) : Matrix α β ℤ :=
  Matrix.of fun i j ↦ if A i j = 1 then 1 else 0

/-- Negative part `A₂` of an integer matrix `A`: `1` where `A i j = -1` and `0` elsewhere. -/
def signNegPart (A : Matrix α β ℤ) : Matrix α β ℤ :=
  Matrix.of fun i j ↦ if A i j = -1 then 1 else 0

theorem signPosPart_def (A : Matrix α β ℤ) :
    (signPosPart A) = Matrix.of fun i j ↦ if A i j = 1 then 1 else 0 := rfl

theorem signNegPart_def (A : Matrix α β ℤ) :
    (signNegPart A) = Matrix.of fun i j ↦ if A i j = -1 then 1 else 0 := rfl

@[simp, grind =]
theorem signPosPart_apply (A : Matrix α β ℤ) (i : α) (j : β) :
    (signPosPart A) i j = if A i j = 1 then 1 else 0 := rfl

@[simp, grind =]
theorem signNegPart_apply (A : Matrix α β ℤ) (i : α) (j : β) :
    (signNegPart A) i j = if A i j = -1 then 1 else 0 := rfl

/-- `A.signPosPart` is always `{0, 1}`-valued. -/
theorem isZeroOneValued_signPosPart (A : Matrix α β ℤ) : (signPosPart A).IsZeroOneValued :=
  isZeroOneValued_iff.mpr fun i j ↦ by simp only [signPosPart_apply]; split_ifs <;> simp

/-- `A.signNegPart` is always `{0, 1}`-valued. -/
theorem isZeroOneValued_signNegPart (A : Matrix α β ℤ) : (signNegPart A).IsZeroOneValued :=
  isZeroOneValued_iff.mpr fun i j ↦ by simp only [signNegPart_apply]; split_ifs <;> simp

/-- `A.signPosPart` and `A.signNegPart` are always entrywise disjoint binary matrices. -/
theorem areDisjointBinary_signPosPart_signNegPart (A : Matrix α β ℤ) :
    AreDisjointBinary (signPosPart A) (signNegPart A) := by
  rw [areDisjointBinary_iff]
  intro i j ⟨h1, h2⟩
  simp only [signPosPart_apply, signNegPart_apply] at h1 h2
  split_ifs at h1 h2 <;> omega

/-- Every `{-1, 0, 1}`-valued integer matrix satisfies `A = A.signPosPart - A.signNegPart`. -/
theorem IsSignValued.signPosPart_sub_signNegPart {A : Matrix α β ℤ} (hA : (IsSignValued A)) :
    (signPosPart A) - (signNegPart A) = A := by
  ext i j
  simp only [Matrix.sub_apply, signPosPart_apply, signNegPart_apply]
  rcases (isSignValued_iff.mp hA) i j with h | h | h <;> simp [h]

/-- Whenever `A = B₁ - B₂` with `{0, 1}`-valued, entrywise disjoint `B₁, B₂`, we necessarily have
`B₁ = A.signPosPart` and `B₂ = A.signNegPart`. -/
theorem eq_signPosPart_signNegPart_of_sub {A B₁ B₂ : Matrix α β ℤ}
    (hB₁ : B₁.IsZeroOneValued) (hB₂ : B₂.IsZeroOneValued) (hdisj : AreDisjointBinary B₁ B₂)
    (hsub : A = B₁ - B₂) :
    B₁ = (signPosPart A) ∧ B₂ = (signNegPart A) := by
  rw [isZeroOneValued_iff] at hB₁ hB₂
  rw [areDisjointBinary_iff] at hdisj
  subst hsub
  constructor <;> ext i j <;> simp only [signPosPart_apply, signNegPart_apply, Matrix.sub_apply]
  · have hd := hdisj i j
    rcases hB₁ i j with h1 | h1 <;> rcases hB₂ i j with h2 | h2 <;> simp_all
  · have hd := hdisj i j
    rcases hB₁ i j with h1 | h1 <;> rcases hB₂ i j with h2 | h2 <;> simp_all

/-- Unique decomposition of a `{-1, 0, 1}`-valued matrix `A` as `A = A₁ - A₂` with `{0, 1}`-valued,
entrywise disjoint `A₁, A₂`. -/
theorem existsUnique_signValued_decomp {A : Matrix α β ℤ} (hA : (IsSignValued A)) :
    ∃! p : Matrix α β ℤ × Matrix α β ℤ,
      p.1.IsZeroOneValued ∧ p.2.IsZeroOneValued ∧ AreDisjointBinary p.1 p.2 ∧ A = p.1 - p.2 :=
  ⟨((signPosPart A), (signNegPart A)),
    ⟨isZeroOneValued_signPosPart A, isZeroOneValued_signNegPart A,
      areDisjointBinary_signPosPart_signNegPart A, hA.signPosPart_sub_signNegPart.symm⟩,
    fun _ ⟨h1, h2, hdisj, hsub⟩ ↦ Prod.ext
      (eq_signPosPart_signNegPart_of_sub h1 h2 hdisj hsub).1
      (eq_signPosPart_signNegPart_of_sub h1 h2 hdisj hsub).2⟩

/-- The sum `A.signPosPart + A.signNegPart` is always `{0, 1}`-valued (the entrywise absolute value
of `A` when `A` is `{-1, 0, 1}`-valued). -/
theorem signPosPart_add_signNegPart_isZeroOneValued (A : Matrix α β ℤ) :
    ((signPosPart A) + (signNegPart A)).IsZeroOneValued :=
  isZeroOneValued_add_of_areDisjointBinary
    (isZeroOneValued_signPosPart A) (isZeroOneValued_signNegPart A)
    (areDisjointBinary_signPosPart_signNegPart A)

/-- Bundled equivalence between `{-1, 0, 1}`-valued `α × β` integer matrices and pairs of
entrywise disjoint `{0, 1}`-valued `α × β` integer matrices. -/
def signValuedEquivDisjointBinary (α β : Type*) :
    { A : Matrix α β ℤ // (IsSignValued A) } ≃
      { p : Matrix α β ℤ × Matrix α β ℤ //
        p.1.IsZeroOneValued ∧ p.2.IsZeroOneValued ∧ AreDisjointBinary p.1 p.2 } where
  toFun A := ⟨((signPosPart A.1), (signNegPart A.1)),
    isZeroOneValued_signPosPart A.1, isZeroOneValued_signNegPart A.1,
    areDisjointBinary_signPosPart_signNegPart A.1⟩
  invFun p := ⟨p.1.1 - p.1.2, fun i j ↦ by
    have hd := (areDisjointBinary_iff.mp p.2.2.2) i j
    rcases (isZeroOneValued_iff.mp p.2.1) i j with h1 | h1 <;>
      rcases (isZeroOneValued_iff.mp p.2.2.1) i j with h2 | h2 <;> simp_all [Matrix.sub_apply]⟩
  left_inv A := Subtype.ext A.2.signPosPart_sub_signNegPart
  right_inv p := Subtype.ext (Prod.ext
    (eq_signPosPart_signNegPart_of_sub p.2.1 p.2.2.1 p.2.2.2 rfl).1.symm
    (eq_signPosPart_signNegPart_of_sub p.2.1 p.2.2.1 p.2.2.2 rfl).2.symm)

@[simp]
theorem signValuedEquivDisjointBinary_apply (A : { A : Matrix α β ℤ // (IsSignValued A) }) :
    (signValuedEquivDisjointBinary α β A).1 = ((signPosPart A.1), (signNegPart A.1)) := rfl

@[simp]
theorem signValuedEquivDisjointBinary_symm_apply
    (p : { p : Matrix α β ℤ × Matrix α β ℤ //
      p.1.IsZeroOneValued ∧ p.2.IsZeroOneValued ∧ AreDisjointBinary p.1 p.2 }) :
    ((signValuedEquivDisjointBinary α β).symm p).1 = p.1.1 - p.1.2 := rfl

section FiniteCorrespondence

variable {m n : ℕ}

private lemma rowSum_sub_int {A B : Matrix (Fin m) (Fin n) ℤ} :
    (A - B).rowSum = A.rowSum - B.rowSum := by
  ext i; simp only [rowSum_apply, Matrix.sub_apply, Pi.sub_apply, Finset.sum_sub_distrib]

private lemma colSum_sub_int {A B : Matrix (Fin m) (Fin n) ℤ} :
    (A - B).colSum = A.colSum - B.colSum := by
  ext j; simp only [colSum_apply, Matrix.sub_apply, Pi.sub_apply, Finset.sum_sub_distrib]

/-- Forward signed-matrix correspondence: for any `{-1, 0, 1}`-valued matrix `A` with line sums
`(R, S)`, `A₁ = A.signPosPart` and `A₂ = A.signNegPart` form a joint realization of the
`{0, 1}`-valued matrix `A₁ + A₂` with difference line sums `A₁.rowSum - A₂.rowSum = R` and
`A₁.colSum - A₂.colSum = S`. -/
theorem IsSignValued.isJointRealizationOf_signPosPart_signNegPart
    {A : Matrix (Fin m) (Fin n) ℤ} {R : Fin m → ℤ} {S : Fin n → ℤ}
    (hA : (IsSignValued A)) (hrow : A.rowSum = R) (hcol : A.colSum = S) :
    IsJointRealizationOf (signPosPart A).rowSum (signPosPart A).colSum
      (signNegPart A).rowSum (signNegPart A).colSum
      (signPosPart A) (signNegPart A) ((signPosPart A) + (signNegPart A)) ∧
      ((signPosPart A) + (signNegPart A)).IsZeroOneValued ∧
      (signPosPart A).rowSum - (signNegPart A).rowSum = R ∧
      (signPosPart A).colSum - (signNegPart A).colSum = S := by
  refine ⟨isJointRealizationOf_iff.mpr
      ⟨isZeroOneValued_signPosPart A, rfl, rfl, isZeroOneValued_signNegPart A, rfl, rfl,
        areDisjointBinary_signPosPart_signNegPart A, rfl⟩,
    signPosPart_add_signNegPart_isZeroOneValued A, ?_, ?_⟩
  · rw [← rowSum_sub_int, hA.signPosPart_sub_signNegPart, hrow]
  · rw [← colSum_sub_int, hA.signPosPart_sub_signNegPart, hcol]

/-- Reverse signed-matrix correspondence: for every `(R₁, S₁; R₂, S₂)` joint realization
`(B₁, B₂)`, the difference matrix `B₁ - B₂` is `{-1, 0, 1}`-valued. -/
theorem IsJointRealizationOf.isSignValued_sub
    {R₁ : Fin m → ℤ} {S₁ : Fin n → ℤ} {R₂ : Fin m → ℤ} {S₂ : Fin n → ℤ}
    {B₁ B₂ B : Matrix (Fin m) (Fin n) ℤ} (h : IsJointRealizationOf R₁ S₁ R₂ S₂ B₁ B₂ B) :
    (IsSignValued (B₁ - B₂)) := by
  rcases isJointRealizationOf_iff.mp h with ⟨hB₁, _, _, hB₂, _, _, _, _⟩
  exact fun i j ↦ by
    rcases isZeroOneValued_iff.mp hB₁ i j with h1 | h1 <;>
      rcases isZeroOneValued_iff.mp hB₂ i j with h2 | h2 <;> simp [Matrix.sub_apply, h1, h2]

/-- The difference matrix `B₁ - B₂` of an `(R₁, S₁; R₂, S₂)` joint realization has row sum
vector `R₁ - R₂`. -/
theorem IsJointRealizationOf.rowSum_sub
    {R₁ : Fin m → ℤ} {S₁ : Fin n → ℤ} {R₂ : Fin m → ℤ} {S₂ : Fin n → ℤ}
    {B₁ B₂ B : Matrix (Fin m) (Fin n) ℤ} (h : IsJointRealizationOf R₁ S₁ R₂ S₂ B₁ B₂ B) :
    (B₁ - B₂).rowSum = R₁ - R₂ := by
  rcases isJointRealizationOf_iff.mp h with ⟨_, hB₁r, _, _, hB₂r, _, _, _⟩
  rw [rowSum_sub_int, hB₁r, hB₂r]

/-- The difference matrix `B₁ - B₂` of an `(R₁, S₁; R₂, S₂)` joint realization has column sum
vector `S₁ - S₂`. -/
theorem IsJointRealizationOf.colSum_sub
    {R₁ : Fin m → ℤ} {S₁ : Fin n → ℤ} {R₂ : Fin m → ℤ} {S₂ : Fin n → ℤ}
    {B₁ B₂ B : Matrix (Fin m) (Fin n) ℤ} (h : IsJointRealizationOf R₁ S₁ R₂ S₂ B₁ B₂ B) :
    (B₁ - B₂).colSum = S₁ - S₂ := by
  rcases isJointRealizationOf_iff.mp h with ⟨_, _, hB₁c, _, _, hB₂c, _, _⟩
  rw [colSum_sub_int, hB₁c, hB₂c]

end FiniteCorrespondence

end SignedMatrixDecomposition

/-! ### 3. Theorem 6.1 (Anstee--Brualdi--Ross) and sharpness witnesses -/

section TheoremSixOne

variable {m n : ℕ}

/-- **Anstee--Brualdi--Ross joint realization criterion**: for integer vectors `R, R₁ : Fin m → ℤ`
and `S, S₁ : Fin n → ℤ` with `0 ≤ S₁ j` for all `j` and `k ≤ R₁ i ≤ k + 1` for all `i` (for some
`k : ℕ`), `𝒜(R, S)` has an `(R₁, S₁; R - R₁, S - S₁)` joint realization if and only if both
`𝒜(R, S)` and `𝒜(R - R₁, S - S₁)` are nonempty. (Nonnegativity of `R` and `S` holds automatically
on both sides from `{0, 1}`-valuedness.) -/
theorem hasJointRealization_iff {R R₁ : Fin m → ℤ} {S S₁ : Fin n → ℤ} {k : ℕ}
    (hS₁ : ∀ j, 0 ≤ S₁ j) (hR₁ : ∀ i, (k : ℤ) ≤ R₁ i ∧ R₁ i ≤ (k : ℤ) + 1) :
    HasJointRealization R S R₁ S₁ (R - R₁) (S - S₁) ↔
      (∃ A : Matrix (Fin m) (Fin n) ℤ, A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S) ∧
        (∃ C : Matrix (Fin m) (Fin n) ℤ,
          C.IsZeroOneValued ∧ C.rowSum = R - R₁ ∧ C.colSum = S - S₁) := by
  rw [hasJointRealization_iff_exists,
    ← exists_areDisjointBinary_isZeroOneValued_rowSum_colSum_iff hS₁ hR₁]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨(add_sub_cancel R₁ R).symm, (add_sub_cancel S₁ S).symm, h⟩⟩

/-- Explicit witness form of the Anstee--Brualdi--Ross joint realization criterion: when
`0 ≤ S₁ j` for all `j` and `k ≤ R₁ i ≤ k + 1` for all `i` (`k : ℕ`), existence of an
`(R₁, S₁; R - R₁, S - S₁)` joint realization `(B₁, B₂)` of some matrix `B` is equivalent to
nonemptiness of both `𝒜(R, S)` and `𝒜(R - R₁, S - S₁)`. -/
theorem exists_isJointRealizationOf_iff {R R₁ : Fin m → ℤ} {S S₁ : Fin n → ℤ} {k : ℕ}
    (hS₁ : ∀ j, 0 ≤ S₁ j) (hR₁ : ∀ i, (k : ℤ) ≤ R₁ i ∧ R₁ i ≤ (k : ℤ) + 1) :
    (∃ B₁ B₂ B : Matrix (Fin m) (Fin n) ℤ,
      IsJointRealizationOf R₁ S₁ (R - R₁) (S - S₁) B₁ B₂ B) ↔
      (∃ A : Matrix (Fin m) (Fin n) ℤ, A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S) ∧
        (∃ C : Matrix (Fin m) (Fin n) ℤ,
          C.IsZeroOneValued ∧ C.rowSum = R - R₁ ∧ C.colSum = S - S₁) := by
  rw [← hasJointRealization_iff hS₁ hR₁, hasJointRealization_def]
  constructor
  · rintro ⟨B₁, B₂, B, h⟩
    refine ⟨(add_sub_cancel R₁ R).symm, (add_sub_cancel S₁ S).symm, B₁, B₂, ?_⟩
    rcases isJointRealizationOf_iff.mp h with ⟨h1, h2, h3, h4, h5, h6, h7, _⟩
    exact isJointRealizationOf_iff.mpr ⟨h1, h2, h3, h4, h5, h6, h7, rfl⟩
  · rintro ⟨_, _, B₁, B₂, h⟩
    exact ⟨B₁, B₂, B₁ + B₂, h⟩

/-- Sharpness of the nonnegativity hypothesis `0 ≤ S₁ j` in the joint realization criterion: on
`Fin 1 × Fin 2`, there exist `R, R₁ : Fin 1 → ℤ` and `S, S₁ : Fin 2 → ℤ` with `0 ≤ R i`,
`0 ≤ S j`, and `0 ≤ R₁ i ≤ 1` (`k = 0`) such that `𝒜(R, S)` and `𝒜(R - R₁, S - S₁)` are both
nonempty, while no `(R₁, S₁; R - R₁, S - S₁)` joint realization exists (forcing `S₁` to take a
negative entry). -/
theorem exists_counterexample_joint_without_nonneg_S₁ :
    ∃ (R R₁ : Fin 1 → ℤ) (S S₁ : Fin 2 → ℤ),
      (∀ i, 0 ≤ R i) ∧ (∀ j, 0 ≤ S j) ∧
      (∀ i, (0 : ℤ) ≤ R₁ i ∧ R₁ i ≤ (0 : ℤ) + 1) ∧
      (∃ A : Matrix (Fin 1) (Fin 2) ℤ, A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S) ∧
      (∃ C : Matrix (Fin 1) (Fin 2) ℤ,
        C.IsZeroOneValued ∧ C.rowSum = R - R₁ ∧ C.colSum = S - S₁) ∧
      ¬ HasJointRealization R S R₁ S₁ (R - R₁) (S - S₁) := by
  obtain ⟨R, R₁, S, S₁, hR₁, hA, hC, hno⟩ :=
    exists_not_joint_realization_without_col_nonneg_fin2
  have hRnn : ∀ i, 0 ≤ R i := fun i ↦ by
    obtain ⟨A, hA01, hAr, _⟩ := hA
    rw [← hAr, rowSum_apply]
    exact sum_nonneg fun j _ ↦ by rcases isZeroOneValued_iff.mp hA01 i j with h | h <;> omega
  have hSnn : ∀ j, 0 ≤ S j := fun j ↦ by
    obtain ⟨A, hA01, _, hAc⟩ := hA
    rw [← hAc, colSum_apply]
    exact sum_nonneg fun i _ ↦ by rcases isZeroOneValued_iff.mp hA01 i j with h | h <;> omega
  refine ⟨R, R₁, S, S₁, hRnn, hSnn, hR₁, hA, hC, ?_⟩
  rw [hasJointRealization_iff_exists]
  rintro ⟨_, _, B₁, B₂, h1, h2, h3, h4, h5, h6, h7⟩
  exact hno ⟨B₁, B₂, h1, h2, h3, h4, h5, h6, h7⟩

/-- Sharpness of the unit-gap hypothesis `k ≤ R₁ i ≤ k + 1` in the joint realization criterion: on
`Fin 2 × Fin 2`, there exist nonnegative vectors `R, R₁, S, S₁ : Fin 2 → ℤ` such that `𝒜(R, S)`
and `𝒜(R - R₁, S - S₁)` are both nonempty, while no `(R₁, S₁; R - R₁, S - S₁)` joint
realization exists. -/
theorem exists_counterexample_joint_without_row_gap :
    ∃ (R R₁ S S₁ : Fin 2 → ℤ),
      (∀ i, 0 ≤ R i) ∧ (∀ i, 0 ≤ R₁ i) ∧ (∀ j, 0 ≤ S j) ∧ (∀ j, 0 ≤ S₁ j) ∧
      (∃ A : Matrix (Fin 2) (Fin 2) ℤ, A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = S) ∧
      (∃ C : Matrix (Fin 2) (Fin 2) ℤ,
        C.IsZeroOneValued ∧ C.rowSum = R - R₁ ∧ C.colSum = S - S₁) ∧
      ¬ HasJointRealization R S R₁ S₁ (R - R₁) (S - S₁) := by
  obtain ⟨R, R₁, S, S₁, hR, hR₁, hS, hS₁, hA, hC, hno⟩ :=
    exists_not_joint_realization_without_row_gap_fin2
  refine ⟨R, R₁, S, S₁, hR, hR₁, hS, hS₁, hA, hC, ?_⟩
  rw [hasJointRealization_iff_exists]
  rintro ⟨_, _, B₁, B₂, h1, h2, h3, h4, h5, h6, h7⟩
  exact hno ⟨B₁, B₂, h1, h2, h3, h4, h5, h6, h7⟩

end TheoremSixOne

/-! ### 4. Corollary 6.2: 4-point errata disproof, repaired corollaries, and witness -/

section CorollarySixTwo

/-- The all-ones vector `e = (1, ..., 1)` of length `n` over `ℤ`. -/
def allOnesVec (n : ℕ) : Fin n → ℤ := fun _ ↦ 1

theorem allOnesVec_def (n : ℕ) : allOnesVec n = fun _ ↦ 1 := rfl

@[simp, grind =]
theorem allOnesVec_apply (n : ℕ) (i : Fin n) : allOnesVec n i = 1 := rfl

private lemma rowSum_sub_int_fin {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    (A - B).rowSum = A.rowSum - B.rowSum := by
  ext i; simp only [rowSum_apply, Matrix.sub_apply, Pi.sub_apply, Finset.sum_sub_distrib]

private lemma colSum_sub_int_fin {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    (A - B).colSum = A.colSum - B.colSum := by
  ext j; simp only [colSum_apply, Matrix.sub_apply, Pi.sub_apply, Finset.sum_sub_distrib]

/-- On `Fin 2 × Fin 2` with `R = ![2, 2]`, `S = ![2, 2]`, and `e = allOnesVec 2`, the vectors
`R` and `S` are nonnegative and both `𝒜(R, S)` and `𝒜(R - e, S - e)` are nonempty, yet there
exist no entrywise disjoint `{0, 1}`-matrices `A₁, A₂` with `A₁ ∈ 𝒜(R, S)` and
`A₁ - A₂ ∈ 𝒜^±(e, e)`. -/
theorem exists_counterexample_cor_joint_disjoint :
    (∀ i : Fin 2, 0 ≤ (![2, 2] : Fin 2 → ℤ) i) ∧
      (∀ j : Fin 2, 0 ≤ (![2, 2] : Fin 2 → ℤ) j) ∧
      (∃ B : Matrix (Fin 2) (Fin 2) ℤ,
        B.IsZeroOneValued ∧ B.rowSum = ![2, 2] ∧ B.colSum = ![2, 2]) ∧
      (∃ C : Matrix (Fin 2) (Fin 2) ℤ,
        C.IsZeroOneValued ∧ C.rowSum = ![2, 2] - allOnesVec 2 ∧
          C.colSum = ![2, 2] - allOnesVec 2) ∧
      ¬ ∃ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℤ,
        A₁.IsZeroOneValued ∧ A₂.IsZeroOneValued ∧ AreDisjointBinary A₁ A₂ ∧
          A₁.rowSum = ![2, 2] ∧ A₁.colSum = ![2, 2] ∧
          (IsSignValued (A₁ - A₂)) ∧ (A₁ - A₂).rowSum = allOnesVec 2 ∧
          (A₁ - A₂).colSum = allOnesVec 2 := by
  refine ⟨fun i ↦ by fin_cases i <;> simp, fun j ↦ by fin_cases j <;> simp, ?_, ?_, ?_⟩
  · refine ⟨Matrix.of fun _ _ ↦ 1, isZeroOneValued_iff.mpr fun _ _ ↦ Or.inr rfl, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [rowSum_apply]
    · ext j; fin_cases j <;> simp [colSum_apply]
  · refine ⟨Matrix.of fun i j ↦ if i = j then 1 else 0, ?_, ?_, ?_⟩
    · rw [isZeroOneValued_iff]; intro i j; simp only [of_apply]; split_ifs <;> simp
    · ext i; fin_cases i <;> simp [rowSum_apply]
    · ext j; fin_cases j <;> simp [colSum_apply]
  · rintro ⟨A₁, A₂, hA₁, hA₂, hdisj, hA₁r, _, _, hsubr, _⟩
    have hA₁_all : ∀ i j, A₁ i j = 1 := fun i j ↦ by
      have h01 := isZeroOneValued_iff.mp hA₁
      have hr := congr_fun hA₁r i
      rw [rowSum_apply, Fin.sum_univ_two] at hr
      have hrow : A₁ i 0 = 1 ∧ A₁ i 1 = 1 := by
        rcases h01 i 0 with h0 | h0 <;> rcases h01 i 1 with h1 | h1 <;>
          fin_cases i <;> simp_all
      fin_cases j <;> [exact hrow.1; exact hrow.2]
    have hA₂_zero : ∀ i j, A₂ i j = 0 := fun i j ↦
      (areDisjointBinary_iff_imp_eq_zero hA₂).mp hdisj i j (hA₁_all i j)
    have hrow0 := congr_fun hsubr 0
    simp only [rowSum_apply, Matrix.sub_apply, hA₁_all, hA₂_zero, sub_zero, Fin.sum_univ_two,
      allOnesVec_apply] at hrow0
    omega

/-- For integer vectors `R, S : Fin n → ℤ` and `e = allOnesVec n`, there exist `{0, 1}`-valued
matrices `A₁ ∈ 𝒜(R, S)` and `A₂` (not required to be entrywise disjoint from `A₁`) such that
`A₁ - A₂ ∈ 𝒜^±(e, e)` if and only if both `𝒜(R, S)` and `𝒜(R - e, S - e)` are nonempty. -/
theorem exists_zeroOne_sub_eq_allOnes_iff {n : ℕ} {R S : Fin n → ℤ} :
    (∃ A₁ A₂ : Matrix (Fin n) (Fin n) ℤ,
      A₁.IsZeroOneValued ∧ A₂.IsZeroOneValued ∧
        A₁.rowSum = R ∧ A₁.colSum = S ∧
        (IsSignValued (A₁ - A₂)) ∧ (A₁ - A₂).rowSum = allOnesVec n ∧
        (A₁ - A₂).colSum = allOnesVec n) ↔
      (∃ B : Matrix (Fin n) (Fin n) ℤ, B.IsZeroOneValued ∧ B.rowSum = R ∧ B.colSum = S) ∧
        (∃ C : Matrix (Fin n) (Fin n) ℤ,
          C.IsZeroOneValued ∧ C.rowSum = R - allOnesVec n ∧ C.colSum = S - allOnesVec n) := by
  refine ⟨?_, fun ⟨⟨B, hB, hBr, hBc⟩, ⟨C, hC, hCr, hCc⟩⟩ ↦ ?_⟩
  · rintro ⟨A₁, A₂, hA₁, hA₂, hA₁r, hA₁c, _, hsubr, hsubc⟩
    refine ⟨⟨A₁, hA₁, hA₁r, hA₁c⟩, ⟨A₂, hA₂, ?_, ?_⟩⟩
    · rw [← hA₁r, ← hsubr, rowSum_sub_int_fin, sub_sub_cancel]
    · rw [← hA₁c, ← hsubc, colSum_sub_int_fin, sub_sub_cancel]
  · refine ⟨B, C, hB, hC, hBr, hBc, ?_, ?_, ?_⟩
    · intro i j
      rcases isZeroOneValued_iff.mp hB i j with h1 | h1 <;>
        rcases isZeroOneValued_iff.mp hC i j with h2 | h2 <;> simp [Matrix.sub_apply, h1, h2]
    · rw [rowSum_sub_int_fin, hBr, hCr, sub_sub_cancel]
    · rw [colSum_sub_int_fin, hBc, hCc, sub_sub_cancel]

/-- Unit-margin joint realization criterion: for integer vectors `R, S : Fin n → ℤ` and
`e = allOnesVec n`, `𝒜(R, S)` has an `(e, e; R - e, S - e)` joint realization if and only if
both `𝒜(R, S)` and `𝒜(R - e, S - e)` are nonempty. -/
theorem hasJointRealization_allOnes_iff {n : ℕ} {R S : Fin n → ℤ} :
    HasJointRealization R S (allOnesVec n) (allOnesVec n) (R - allOnesVec n) (S - allOnesVec n) ↔
      (∃ B : Matrix (Fin n) (Fin n) ℤ, B.IsZeroOneValued ∧ B.rowSum = R ∧ B.colSum = S) ∧
        (∃ C : Matrix (Fin n) (Fin n) ℤ,
          C.IsZeroOneValued ∧ C.rowSum = R - allOnesVec n ∧ C.colSum = S - allOnesVec n) :=
  hasJointRealization_iff (S₁ := allOnesVec n) (k := 1)
    (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- For integer vectors `R, S : Fin n → ℤ` and `e = allOnesVec n`, `𝒜(R, S)` has an
`(e, e; R - e, S - e)` joint realization if and only if there exist `{0, 1}`-matrices
`A₁ ∈ 𝒜(R, S)` and `A₂` with `A₂ ≤ A₁` such that `A₁ - A₂ ∈ 𝒜(e, e)`. -/
theorem hasJointRealization_allOnes_iff_exists_zeroOne_sub_le {n : ℕ} {R S : Fin n → ℤ} :
    HasJointRealization R S (allOnesVec n) (allOnesVec n) (R - allOnesVec n) (S - allOnesVec n) ↔
      ∃ A₁ A₂ : Matrix (Fin n) (Fin n) ℤ,
        A₁.IsZeroOneValued ∧ A₂.IsZeroOneValued ∧ (∀ i j, A₂ i j ≤ A₁ i j) ∧
          A₁.rowSum = R ∧ A₁.colSum = S ∧
          (A₁ - A₂).IsZeroOneValued ∧ (A₁ - A₂).rowSum = allOnesVec n ∧
          (A₁ - A₂).colSum = allOnesVec n := by
  rw [hasJointRealization_iff_exists]
  constructor
  · rintro ⟨hR, hS, B₁, B₂, hB₁, hB₂, hdisj, hB₁r, hB₁c, hB₂r, hB₂c⟩
    refine ⟨B₁ + B₂, B₂, isZeroOneValued_add_of_areDisjointBinary hB₁ hB₂ hdisj, hB₂,
      fun i j ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h01 := isZeroOneValued_iff.mp hB₁ i j
      simp only [Matrix.add_apply]
      rcases h01 with h | h <;> omega
    · rw [rowSum_add, hB₁r, hB₂r, ← hR]
    · rw [colSum_add, hB₁c, hB₂c, ← hS]
    · simpa only [add_sub_cancel_right] using hB₁
    · simpa only [add_sub_cancel_right] using hB₁r
    · simpa only [add_sub_cancel_right] using hB₁c
  · rintro ⟨A₁, A₂, hA₁, hA₂, hle, hA₁r, hA₁c, hsub01, hsubr, hsubc⟩
    refine ⟨(add_sub_cancel (allOnesVec n) R).symm, (add_sub_cancel (allOnesVec n) S).symm,
      A₁ - A₂, A₂, hsub01, hA₂, ?_, hsubr, hsubc, ?_, ?_⟩
    · rw [areDisjointBinary_iff]
      intro i j ⟨h1, h2⟩
      have ha₁ := isZeroOneValued_iff.mp hA₁ i j
      simp only [Matrix.sub_apply, h2] at h1
      rcases ha₁ with ha | ha <;> omega
    · rw [← hA₁r, ← hsubr, rowSum_sub_int_fin, sub_sub_cancel]
    · rw [← hA₁c, ← hsubc, colSum_sub_int_fin, sub_sub_cancel]

/-- Concrete non-vacuity witness on `Fin 3 × Fin 3`: for `R = ![2, 2, 2]`, `S = ![2, 2, 2]`, and
`e = allOnesVec 3`, the vectors `R` and `S` are nonnegative,
`HasJointRealization R S e e (R - e) (S - e)` holds, and there exist `{0, 1}`-matrices
`A₁ ∈ 𝒜(R, S)` and `A₂` with `A₂ ≤ A₁` such that `A₁ - A₂ ∈ 𝒜(e, e)`. -/
theorem exists_cor_joint_witness_fin3 :
    (∀ i : Fin 3, 0 ≤ (![2, 2, 2] : Fin 3 → ℤ) i) ∧
      (∀ j : Fin 3, 0 ≤ (![2, 2, 2] : Fin 3 → ℤ) j) ∧
      HasJointRealization ![2, 2, 2] ![2, 2, 2] (allOnesVec 3) (allOnesVec 3)
        (![2, 2, 2] - allOnesVec 3) (![2, 2, 2] - allOnesVec 3) ∧
      ∃ A₁ A₂ : Matrix (Fin 3) (Fin 3) ℤ,
        A₁.IsZeroOneValued ∧ A₂.IsZeroOneValued ∧ (∀ i j, A₂ i j ≤ A₁ i j) ∧
          A₁.rowSum = ![2, 2, 2] ∧ A₁.colSum = ![2, 2, 2] ∧
          (A₁ - A₂).IsZeroOneValued ∧ (A₁ - A₂).rowSum = allOnesVec 3 ∧
          (A₁ - A₂).colSum = allOnesVec 3 := by
  have hR : ∀ i : Fin 3, 0 ≤ (![2, 2, 2] : Fin 3 → ℤ) i := fun i ↦ by fin_cases i <;> simp
  have hS : ∀ j : Fin 3, 0 ≤ (![2, 2, 2] : Fin 3 → ℤ) j := fun j ↦ by fin_cases j <;> simp
  have hJ : HasJointRealization ![2, 2, 2] ![2, 2, 2] (allOnesVec 3) (allOnesVec 3)
      (![2, 2, 2] - allOnesVec 3) (![2, 2, 2] - allOnesVec 3) := by
    refine hasJointRealization_allOnes_iff.mpr ?_
    refine ⟨⟨Matrix.of fun i j ↦ if i = j then 0 else 1, ?_, ?_, ?_⟩,
      ⟨Matrix.of fun i j ↦ if i = j then 1 else 0, ?_, ?_, ?_⟩⟩
    · rw [isZeroOneValued_iff]; intro i j; simp only [of_apply]; split_ifs <;> simp
    · ext i; fin_cases i <;> simp [rowSum_apply, Fin.sum_univ_three]
    · ext j; fin_cases j <;> simp [colSum_apply, Fin.sum_univ_three]
    · rw [isZeroOneValued_iff]; intro i j; simp only [of_apply]; split_ifs <;> simp
    · ext i; fin_cases i <;> simp [rowSum_apply]
    · ext j; fin_cases j <;> simp [colSum_apply]
  exact ⟨hR, hS, hJ, hasJointRealization_allOnes_iff_exists_zeroOne_sub_le.mp hJ⟩

end CorollarySixTwo

end Papers.arxiv_2101_04150
