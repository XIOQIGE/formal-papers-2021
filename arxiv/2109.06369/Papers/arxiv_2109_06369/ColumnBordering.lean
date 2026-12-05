module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Casteels, "Scaffoldings of Totally
   Positive Matrices and Line Insertion", arXiv:2109.06369, https://arxiv.org/abs/2109.06369.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06369.Bordering

import Papers.arxiv_2109_06369.GammaMinors

/-!
# Column Bordering and Scaffolding Transposition (`arXiv:2109.06369v1`)

This module formalizes left and right column bordering from Section 4.1 ("Bordering") of Karel
Casteels, *Scaffoldings of Totally Positive Matrices and Line Insertion* (`arXiv:2109.06369v1`),
deduced from row bordering via transposition of $\Gamma$- and $\reflectbox{L}$-scaffoldings:
`gammaScaffoldingMatrix_transpose`, `lScaffoldingMatrix_transpose`, `borderLeftMatrix`,
`borderingLeftEntry`, `borderRightMatrix`, `borderingRightEntry`, and their forward, converse,
and bijective total-positivity characterizations.

## Main declarations

* Scaffolding transposition: `gammaScaffoldingMatrix_transpose`, `lScaffoldingMatrix_transpose`.
* Left column bordering: `borderLeftMatrix`, `borderLeftMatrix_def`, `borderLeftMatrix_zero`,
  `borderLeftMatrix_succ`, `borderLeftMatrix_submatrix_succ`, `borderLeftMatrix_transpose`,
  `borderingLeftEntry`, `borderingLeftEntry_def`, `borderingLeftEntry_zero`,
  `borderingLeftEntry_add`, `borderingLeftEntry_smul`,
  `gammaScaffoldingMatrix_borderLeftMatrix`, `borderingLeft_of_isTotallyPositive`,
  `isTotallyPositive_borderLeftMatrix_of_stronglyPositive`, `borderingLeft_bijOn`,
  `isTotallyPositive_borderLeftMatrix_iff`.
* Right column bordering: `borderRightMatrix`, `borderRightMatrix_def`,
  `borderRightMatrix_castSucc`, `borderRightMatrix_last`, `borderRightMatrix_submatrix_castSucc`,
  `borderRightMatrix_transpose`, `borderingRightEntry`, `borderingRightEntry_def`,
  `borderingRightEntry_zero`, `borderingRightEntry_add`, `borderingRightEntry_smul`,
  `lScaffoldingMatrix_borderRightMatrix`, `borderingRight_of_isTotallyPositive`,
  `isTotallyPositive_borderRightMatrix_of_stronglyPositive`, `borderingRight_bijOn`,
  `isTotallyPositive_borderRightMatrix_iff`.

## Source correspondence

* `casteels1.tex` (`arXiv:2109.06369v1`), Section 2 & Section 4.1:
  - Transposition compatibility of scaffoldings: `gammaScaffoldingMatrix_transpose`,
    `lScaffoldingMatrix_transpose`.
  - Left column bordering: `borderLeftMatrix`, `borderingLeftEntry`,
    `gammaScaffoldingMatrix_borderLeftMatrix`, `borderingLeft_of_isTotallyPositive`,
    `isTotallyPositive_borderLeftMatrix_of_stronglyPositive`, `borderingLeft_bijOn`,
    `isTotallyPositive_borderLeftMatrix_iff`.
  - Right column bordering: `borderRightMatrix`, `borderingRightEntry`,
    `lScaffoldingMatrix_borderRightMatrix`, `borderingRight_of_isTotallyPositive`,
    `isTotallyPositive_borderRightMatrix_of_stronglyPositive`, `borderingRight_bijOn`,
    `isTotallyPositive_borderRightMatrix_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_06369

open scoped Matrix BigOperators

/-! ### 1. Scaffolding transposition and left/right column bordering -/

section ColumnBordering

private theorem det_suffixSubmatrix_transpose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (a b : ℕ) : (suffixSubmatrix Xᵀ b a).det = (suffixSubmatrix X a b).det := by
  let e := (Fin.castOrderIso (min_comm (n - b) (m - a))).toEquiv
  rw [← Matrix.det_transpose, ← Matrix.det_submatrix_equiv_self e]
  congr 1

/-- Transposition commutes with `gammaScaffoldingMatrix` for entrywise positive matrices. -/
theorem gammaScaffoldingMatrix_transpose {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) :
    gammaScaffoldingMatrix Tᵀ = (gammaScaffoldingMatrix T)ᵀ := by
  let X := gammaScaffoldingMatrix T
  have hXT : Xᵀ.IsTotallyPositive := (gammaScaffoldingMatrix_isTotallyPositive hT).transpose
  let S := Matrix.cauchonOutput Xᵀ
  have hS : IsPositiveMatrix S := cauchonOutput_isPositiveMatrix hXT
  have hST : S = Tᵀ := by
    ext j i
    have h1 := gammaScaffolding_entry_eq_div_det hS j i
    have h2 := gammaScaffolding_entry_eq_div_det hT i j
    rw [gammaScaffoldingMatrix_cauchonOutput hXT, det_suffixSubmatrix_transpose,
      det_suffixSubmatrix_transpose] at h1
    exact h1.trans h2.symm
  rw [← hST]
  exact gammaScaffoldingMatrix_cauchonOutput hXT

/-- Transposition commutes with `lScaffoldingMatrix` for entrywise positive matrices. -/
theorem lScaffoldingMatrix_transpose {m n : ℕ} {T : Matrix (Fin m) (Fin n) ℝ}
    (hT : IsPositiveMatrix T) :
    lScaffoldingMatrix Tᵀ = (lScaffoldingMatrix T)ᵀ := by
  rw [lScaffoldingMatrix_eq_antitranspose, ← antitranspose_transpose,
    gammaScaffoldingMatrix_transpose ((isPositiveMatrix_antitranspose_iff T).mpr hT),
    lScaffoldingMatrix_eq_antitranspose, antitranspose_transpose]

/-- Border an `m × n` real matrix `X` on the left by prepending a column `c₀ : Fin m → ℝ` at
column index `0`. -/
def borderLeftMatrix {m n : ℕ} (c₀ : Fin m → ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin (n + 1)) ℝ :=
  (borderTopMatrix c₀ Xᵀ)ᵀ

theorem borderLeftMatrix_def {m n : ℕ} (c₀ : Fin m → ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    borderLeftMatrix c₀ X = (borderTopMatrix c₀ Xᵀ)ᵀ := rfl

@[simp, grind =]
theorem borderLeftMatrix_zero {m n : ℕ} (c₀ : Fin m → ℝ) (X : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) :
    borderLeftMatrix c₀ X i 0 = c₀ i := by
  simp [borderLeftMatrix]

@[simp, grind =]
theorem borderLeftMatrix_succ {m n : ℕ} (c₀ : Fin m → ℝ) (X : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    borderLeftMatrix c₀ X i j.succ = X i j := by
  simp [borderLeftMatrix]

@[simp, grind =]
theorem borderLeftMatrix_submatrix_succ {m n : ℕ} (c₀ : Fin m → ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    (borderLeftMatrix c₀ X).submatrix id Fin.succ = X := by
  ext i j; simp

theorem borderLeftMatrix_transpose {m n : ℕ} (c₀ : Fin m → ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    (borderLeftMatrix c₀ X)ᵀ = borderTopMatrix c₀ Xᵀ := rfl

theorem isPositiveMatrix_borderLeftMatrix_iff {m n : ℕ} (c₀ : Fin m → ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    IsPositiveMatrix (borderLeftMatrix c₀ X) ↔ IsStronglyPositive c₀ ∧ IsPositiveMatrix X := by
  rw [← isPositiveMatrix_transpose_iff, borderLeftMatrix_transpose,
    isPositiveMatrix_borderTopMatrix_iff, isPositiveMatrix_transpose_iff]

/-- Explicit linear formula for the `i`-th entry of the left bordering column in terms of
`borderingTopEntry Xᵀ hn c i`. -/
noncomputable def borderingLeftEntry {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (c : Fin m → ℝ) (i : Fin m) : ℝ :=
  borderingTopEntry Xᵀ hn c i

theorem borderingLeftEntry_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (c : Fin m → ℝ) (i : Fin m) :
    borderingLeftEntry X hn c i = borderingTopEntry Xᵀ hn c i := rfl

theorem borderingLeftEntry_zero {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) :
    borderingLeftEntry X hn 0 = 0 :=
  borderingTopEntry_zero Xᵀ hn

theorem borderingLeftEntry_add {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (c₁ c₂ : Fin m → ℝ) :
    borderingLeftEntry X hn (c₁ + c₂) =
      borderingLeftEntry X hn c₁ + borderingLeftEntry X hn c₂ :=
  borderingTopEntry_add Xᵀ hn c₁ c₂

theorem borderingLeftEntry_smul {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (a : ℝ) (c : Fin m → ℝ) :
    borderingLeftEntry X hn (a • c) = a • borderingLeftEntry X hn c :=
  borderingTopEntry_smul Xᵀ hn a c

/-- Appending a strongly positive column `c` to the left of the $\Gamma$-scaffolding `T` yields
the $\Gamma$-scaffolding of the left-bordered matrix
`borderLeftMatrix (borderingLeftEntry X hn c) X`. -/
theorem gammaScaffoldingMatrix_borderLeftMatrix {m n : ℕ} (hn : 0 < n)
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : IsPositiveMatrix T) {c : Fin m → ℝ}
    (hc : IsStronglyPositive c) :
    gammaScaffoldingMatrix (borderLeftMatrix c T) =
      borderLeftMatrix (borderingLeftEntry (gammaScaffoldingMatrix T) hn c)
        (gammaScaffoldingMatrix T) := by
  have hpos : IsPositiveMatrix (borderLeftMatrix c T) :=
    (isPositiveMatrix_borderLeftMatrix_iff c T).mpr ⟨hc, hT⟩
  have hXT := gammaScaffoldingMatrix_transpose hT
  have hcauch := (isTotallyPositive_borderTopMatrix_of_stronglyPositive hn
    (gammaScaffoldingMatrix_isTotallyPositive hT).transpose hc).2
  have hscaff : gammaScaffoldingMatrix (borderTopMatrix c Tᵀ) =
      borderTopMatrix (borderingLeftEntry (gammaScaffoldingMatrix T) hn c)
        (gammaScaffoldingMatrix T)ᵀ := by
    have h1 := congrArg gammaScaffoldingMatrix hcauch
    rw [gammaScaffoldingMatrix_cauchonOutput
      (isTotallyPositive_borderTopMatrix_of_stronglyPositive hn
        (gammaScaffoldingMatrix_isTotallyPositive hT).transpose hc).1] at h1
    conv_rhs at h1 => rw [← hXT, cauchonOutput_gammaScaffoldingMatrix hT.transpose]
    exact h1.symm
  rw [← Matrix.transpose_transpose (gammaScaffoldingMatrix (borderLeftMatrix c T)),
    ← gammaScaffoldingMatrix_transpose hpos, borderLeftMatrix_transpose, hscaff]
  rfl

/-- Forward left-bordering theorem: if `X` and `borderLeftMatrix c₀ X` are both totally positive
(`0 < n`), then there exists a unique strongly positive column `c` with
`c₀ = borderingLeftEntry X hn c`. -/
theorem borderingLeft_of_isTotallyPositive {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {c₀ : Fin m → ℝ} (hn : 0 < n) (hX : X.IsTotallyPositive)
    (hX' : (borderLeftMatrix c₀ X).IsTotallyPositive) :
    ∃! c : Fin m → ℝ,
      IsStronglyPositive c ∧
      borderTopMatrix c (Matrix.cauchonOutput Xᵀ) = Matrix.cauchonOutput (borderTopMatrix c₀ Xᵀ) ∧
      c₀ = borderingLeftEntry X hn c := by
  obtain ⟨c, ⟨hc, h1, _, _, h5⟩, huniq⟩ := borderingTop_of_isTotallyPositive hn
    hX.transpose (by simpa [borderLeftMatrix_transpose] using hX'.transpose)
  refine ⟨c, ⟨hc, h1, funext h5⟩, fun c' ⟨hc', h1', _⟩ ↦ huniq c' ⟨hc', h1', ?_, ?_, ?_⟩⟩
  · have hpos' : IsPositiveMatrix (borderTopMatrix c' (Matrix.cauchonOutput Xᵀ)) :=
      (isPositiveMatrix_borderTopMatrix_iff c' _).mpr
        ⟨hc', cauchonOutput_isPositiveMatrix hX.transpose⟩
    rw [h1', gammaScaffoldingMatrix_cauchonOutput
      (by simpa [borderLeftMatrix_transpose] using hX'.transpose)]
  · intro j
    have h0 := (gammaScaffoldingMatrix_borderTopMatrix_zero_row hn
      (cauchonOutput_isPositiveMatrix hX.transpose) hc' j).1
    have hscaff : gammaScaffoldingMatrix (borderTopMatrix c' (Matrix.cauchonOutput Xᵀ)) =
        borderTopMatrix c₀ Xᵀ := by
      rw [h1', gammaScaffoldingMatrix_cauchonOutput
        (by simpa [borderLeftMatrix_transpose] using hX'.transpose)]
    rw [hscaff, borderTopMatrix_zero] at h0
    simpa [h1'] using h0
  · intro j
    have h0 := (gammaScaffoldingMatrix_borderTopMatrix_zero_row hn
      (cauchonOutput_isPositiveMatrix hX.transpose) hc' j).2
    have hscaff : gammaScaffoldingMatrix (borderTopMatrix c' (Matrix.cauchonOutput Xᵀ)) =
        borderTopMatrix c₀ Xᵀ := by
      rw [h1', gammaScaffoldingMatrix_cauchonOutput
        (by simpa [borderLeftMatrix_transpose] using hX'.transpose)]
    rw [hscaff, borderTopMatrix_zero, gammaScaffoldingMatrix_cauchonOutput hX.transpose] at h0
    exact h0

/-- Converse left-bordering theorem: for totally positive `X` (`0 < n`) and strongly positive `c`,
`borderLeftMatrix (borderingLeftEntry X hn c) X` is totally positive. -/
theorem isTotallyPositive_borderLeftMatrix_of_stronglyPositive {m n : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} {c : Fin m → ℝ} (hn : 0 < n) (hX : X.IsTotallyPositive)
    (hc : IsStronglyPositive c) :
    (borderLeftMatrix (borderingLeftEntry X hn c) X).IsTotallyPositive := by
  rw [← Matrix.isTotallyPositive_transpose_iff, borderLeftMatrix_transpose]
  exact (isTotallyPositive_borderTopMatrix_of_stronglyPositive hn hX.transpose hc).1

/-- Left bordering restricts to a bijection between strongly positive vectors `c : Fin m → ℝ` and
left columns `c₀ : Fin m → ℝ` for which `borderLeftMatrix c₀ X` is totally positive. -/
theorem borderingLeft_bijOn {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} (hn : 0 < n)
    (hX : X.IsTotallyPositive) :
    Set.BijOn (borderingLeftEntry X hn)
      {c : Fin m → ℝ | IsStronglyPositive c}
      {c₀ : Fin m → ℝ | (borderLeftMatrix c₀ X).IsTotallyPositive} := by
  have hs : {c₀ : Fin m → ℝ | (borderLeftMatrix c₀ X).IsTotallyPositive} =
      {x₀ : Fin m → ℝ | (borderTopMatrix x₀ Xᵀ).IsTotallyPositive} :=
    Set.ext fun c₀ ↦ by
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← Matrix.isTotallyPositive_transpose_iff,
        borderLeftMatrix_transpose]
  change Set.BijOn (borderingTopEntry Xᵀ hn) _ _
  rw [hs]
  exact borderingTop_bijOn hn hX.transpose

/-- Characterization of totally positive left column borderings of a totally positive matrix `X`.
-/
theorem isTotallyPositive_borderLeftMatrix_iff {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hn : 0 < n) (hX : X.IsTotallyPositive) (c₀ : Fin m → ℝ) :
    (borderLeftMatrix c₀ X).IsTotallyPositive ↔
      ∃ c : Fin m → ℝ, IsStronglyPositive c ∧ c₀ = borderingLeftEntry X hn c := by
  rw [← Matrix.isTotallyPositive_transpose_iff, borderLeftMatrix_transpose]
  exact isTotallyPositive_borderTopMatrix_iff hn hX.transpose c₀

/-- Border an `m × n` real matrix `X` on the right by appending a column `c_last : Fin m → ℝ` at
column index `Fin.last n`. -/
def borderRightMatrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (c_last : Fin m → ℝ) :
    Matrix (Fin m) (Fin (n + 1)) ℝ :=
  (borderBotMatrix Xᵀ c_last)ᵀ

theorem borderRightMatrix_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (c_last : Fin m → ℝ) :
    borderRightMatrix X c_last = (borderBotMatrix Xᵀ c_last)ᵀ := rfl

@[simp, grind =]
theorem borderRightMatrix_castSucc {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (c_last : Fin m → ℝ) (i : Fin m) (j : Fin n) :
    borderRightMatrix X c_last i j.castSucc = X i j := by
  simp [borderRightMatrix]

@[simp, grind =]
theorem borderRightMatrix_last {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (c_last : Fin m → ℝ)
    (i : Fin m) :
    borderRightMatrix X c_last i (Fin.last n) = c_last i := by
  simp [borderRightMatrix]

@[simp, grind =]
theorem borderRightMatrix_submatrix_castSucc {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (c_last : Fin m → ℝ) :
    (borderRightMatrix X c_last).submatrix id Fin.castSucc = X := by
  ext i j; simp

theorem borderRightMatrix_transpose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (c_last : Fin m → ℝ) :
    (borderRightMatrix X c_last)ᵀ = borderBotMatrix Xᵀ c_last := rfl

theorem isPositiveMatrix_borderRightMatrix_iff {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (c_last : Fin m → ℝ) :
    IsPositiveMatrix (borderRightMatrix X c_last) ↔
      IsPositiveMatrix X ∧ IsStronglyPositive c_last := by
  rw [← isPositiveMatrix_transpose_iff, borderRightMatrix_transpose,
    isPositiveMatrix_borderBotMatrix_iff, isPositiveMatrix_transpose_iff]

/-- Explicit linear formula for the `i`-th entry of the right bordering column in terms of
`borderingBotEntry Xᵀ hn c i`. -/
noncomputable def borderingRightEntry {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (c : Fin m → ℝ) (i : Fin m) : ℝ :=
  borderingBotEntry Xᵀ hn c i

theorem borderingRightEntry_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (c : Fin m → ℝ) (i : Fin m) :
    borderingRightEntry X hn c i = borderingBotEntry Xᵀ hn c i := rfl

theorem borderingRightEntry_zero {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) :
    borderingRightEntry X hn 0 = 0 :=
  borderingBotEntry_zero Xᵀ hn

theorem borderingRightEntry_add {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (c₁ c₂ : Fin m → ℝ) :
    borderingRightEntry X hn (c₁ + c₂) =
      borderingRightEntry X hn c₁ + borderingRightEntry X hn c₂ :=
  borderingBotEntry_add Xᵀ hn c₁ c₂

theorem borderingRightEntry_smul {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (a : ℝ) (c : Fin m → ℝ) :
    borderingRightEntry X hn (a • c) = a • borderingRightEntry X hn c :=
  borderingBotEntry_smul Xᵀ hn a c

/-- Appending a strongly positive column `c` to the right of the $\reflectbox{L}$-scaffolding `T`
yields the $\reflectbox{L}$-scaffolding of `borderRightMatrix X (borderingRightEntry X hn c)`. -/
theorem lScaffoldingMatrix_borderRightMatrix {m n : ℕ} (hn : 0 < n)
    {T : Matrix (Fin m) (Fin n) ℝ} (hT : IsPositiveMatrix T) {c : Fin m → ℝ}
    (hc : IsStronglyPositive c) :
    lScaffoldingMatrix (borderRightMatrix T c) =
      borderRightMatrix (lScaffoldingMatrix T)
        (borderingRightEntry (lScaffoldingMatrix T) hn c) := by
  have hpos : IsPositiveMatrix (borderRightMatrix T c) :=
    (isPositiveMatrix_borderRightMatrix_iff T c).mpr ⟨hT, hc⟩
  have hXT := lScaffoldingMatrix_transpose hT
  have hcauch := (isTotallyPositive_borderBotMatrix_of_stronglyPositive hn
    (lScaffoldingMatrix_isTotallyPositive hT).transpose hc).2
  have hscaff : lScaffoldingMatrix (borderBotMatrix Tᵀ c) =
      borderBotMatrix (lScaffoldingMatrix T)ᵀ
        (borderingRightEntry (lScaffoldingMatrix T) hn c) := by
    have h1 := congrArg lScaffoldingMatrix hcauch
    rw [lScaffoldingMatrix_lCauchonOutput
      (isTotallyPositive_borderBotMatrix_of_stronglyPositive hn
        (lScaffoldingMatrix_isTotallyPositive hT).transpose hc).1] at h1
    conv_rhs at h1 => rw [← hXT, lCauchonOutput_lScaffoldingMatrix hT.transpose]
    exact h1.symm
  rw [← Matrix.transpose_transpose (lScaffoldingMatrix (borderRightMatrix T c)),
    ← lScaffoldingMatrix_transpose hpos, borderRightMatrix_transpose, hscaff]
  rfl

/-- Forward right-bordering theorem: if `X` and `borderRightMatrix X c_last` are both totally
positive (`0 < n`), then there exists a unique strongly positive column `c` with
`c_last = borderingRightEntry X hn c`. -/
theorem borderingRight_of_isTotallyPositive {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {c_last : Fin m → ℝ} (hn : 0 < n) (hX : X.IsTotallyPositive)
    (hX' : (borderRightMatrix X c_last).IsTotallyPositive) :
    ∃! c : Fin m → ℝ,
      IsStronglyPositive c ∧
      borderBotMatrix (lCauchonOutput Xᵀ) c = lCauchonOutput (borderBotMatrix Xᵀ c_last) ∧
      c_last = borderingRightEntry X hn c := by
  obtain ⟨c, ⟨hc, h1, _, _, h5⟩, huniq⟩ := borderingBot_of_isTotallyPositive hn
    hX.transpose (by simpa [borderRightMatrix_transpose] using hX'.transpose)
  refine ⟨c, ⟨hc, h1, funext h5⟩, fun c' ⟨hc', h1', _⟩ ↦ huniq c' ⟨hc', h1', ?_, ?_, ?_⟩⟩
  · have hpos' : IsPositiveMatrix (borderBotMatrix (lCauchonOutput Xᵀ) c') :=
      (isPositiveMatrix_borderBotMatrix_iff _ c').mpr
        ⟨lCauchonOutput_isPositiveMatrix hX.transpose, hc'⟩
    rw [h1', lScaffoldingMatrix_lCauchonOutput
      (by simpa [borderRightMatrix_transpose] using hX'.transpose)]
  · intro j
    have h0 := (lScaffoldingMatrix_borderBotMatrix_last_row hn
      (lCauchonOutput_isPositiveMatrix hX.transpose) hc' j).1
    have hscaff : lScaffoldingMatrix (borderBotMatrix (lCauchonOutput Xᵀ) c') =
        borderBotMatrix Xᵀ c_last := by
      rw [h1', lScaffoldingMatrix_lCauchonOutput
        (by simpa [borderRightMatrix_transpose] using hX'.transpose)]
    rw [hscaff, borderBotMatrix_last] at h0
    simpa [h1'] using h0
  · intro j
    have h0 := (lScaffoldingMatrix_borderBotMatrix_last_row hn
      (lCauchonOutput_isPositiveMatrix hX.transpose) hc' j).2
    have hscaff : lScaffoldingMatrix (borderBotMatrix (lCauchonOutput Xᵀ) c') =
        borderBotMatrix Xᵀ c_last := by
      rw [h1', lScaffoldingMatrix_lCauchonOutput
        (by simpa [borderRightMatrix_transpose] using hX'.transpose)]
    rw [hscaff, borderBotMatrix_last, lScaffoldingMatrix_lCauchonOutput hX.transpose] at h0
    exact h0

/-- Converse right-bordering theorem: for totally positive `X` (`0 < n`) and strongly positive
`c`, `borderRightMatrix X (borderingRightEntry X hn c)` is totally positive. -/
theorem isTotallyPositive_borderRightMatrix_of_stronglyPositive {m n : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} {c : Fin m → ℝ} (hn : 0 < n) (hX : X.IsTotallyPositive)
    (hc : IsStronglyPositive c) :
    (borderRightMatrix X (borderingRightEntry X hn c)).IsTotallyPositive := by
  rw [← Matrix.isTotallyPositive_transpose_iff, borderRightMatrix_transpose]
  exact (isTotallyPositive_borderBotMatrix_of_stronglyPositive hn hX.transpose hc).1

/-- Right bordering restricts to a bijection between strongly positive vectors `c : Fin m → ℝ`
and right columns `c_last : Fin m → ℝ` for which `borderRightMatrix X c_last` is totally
positive. -/
theorem borderingRight_bijOn {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} (hn : 0 < n)
    (hX : X.IsTotallyPositive) :
    Set.BijOn (borderingRightEntry X hn)
      {c : Fin m → ℝ | IsStronglyPositive c}
      {c_last : Fin m → ℝ | (borderRightMatrix X c_last).IsTotallyPositive} := by
  have hs : {c_last : Fin m → ℝ | (borderRightMatrix X c_last).IsTotallyPositive} =
      {x_last : Fin m → ℝ | (borderBotMatrix Xᵀ x_last).IsTotallyPositive} :=
    Set.ext fun c₀ ↦ by
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← Matrix.isTotallyPositive_transpose_iff,
        borderRightMatrix_transpose]
  change Set.BijOn (borderingBotEntry Xᵀ hn) _ _
  rw [hs]
  exact borderingBot_bijOn hn hX.transpose

/-- Characterization of totally positive right column borderings of a totally positive matrix `X`.
-/
theorem isTotallyPositive_borderRightMatrix_iff {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hn : 0 < n) (hX : X.IsTotallyPositive) (c_last : Fin m → ℝ) :
    (borderRightMatrix X c_last).IsTotallyPositive ↔
      ∃ c : Fin m → ℝ, IsStronglyPositive c ∧ c_last = borderingRightEntry X hn c := by
  rw [← Matrix.isTotallyPositive_transpose_iff, borderRightMatrix_transpose]
  exact isTotallyPositive_borderBotMatrix_iff hn hX.transpose c_last

end ColumnBordering

end Papers.arxiv_2109_06369
