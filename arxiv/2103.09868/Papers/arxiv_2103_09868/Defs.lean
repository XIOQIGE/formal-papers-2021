module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakytzhan Kurmanbek, Yogi Erlangga, and
   Yerlan Amanbek, "Inverse properties of a class of seven-diagonal (near) Toeplitz matrices",
   arXiv:2103.09868 (v1), https://arxiv.org/abs/2103.09868. Original paper copyright (c) 2021
   Bakytzhan Kurmanbek, Yogi Erlangga, and Yerlan Amanbek, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Centrosymmetric
public import PaperLib.LinearAlgebra.Matrix.CentrosymmetricInverse
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.InducedLpNorm
public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Core Definitions for Seven-Diagonal (Near) Toeplitz Matrices

Core definitions and entrywise rewrite rules for Kurmanbek, Erlangga, and Amanbek
(*"Inverse properties of a class of seven-diagonal (near) Toeplitz matrices"*,
`arXiv:2103.09868v1`): characteristic roots `r₁` (`r₁_def`), `r₂` (`r₂_def`) and sequences
`gamma` (`gamma_def`), `alpha` (`alpha_def`); seven-diagonal matrices `sevenDiagMat`,
`toeplitzSevenDiagMat`, `nearToeplitzSevenDiagMat`; and rank-two factorization components
`tridiagCMat`, `pentadiagBMat`, `pentadiagBTildeMat`, `cornerUMat`, `cornerVMat`, `prodDMat`,
`prodDTildeMat`, `capMMat`, `capMTildeMat`.

## Formalization notes

None in this definitions module; see `Papers/arxiv-2103.09868/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2103_09868.SevenDiagToeplitz

open scoped Matrix Real

/-- Larger root `r₁ = 4 + √15` of the tridiagonal characteristic quadratic `r² - 8r + 1 = 0`. -/
@[expose] noncomputable def r₁ : ℝ := 4 + √15

/-- Definitional expansion of `SevenDiagToeplitz.r₁`. -/
theorem r₁_def : r₁ = 4 + √15 := rfl

/-- Smaller root `r₂ = 4 - √15` of the tridiagonal characteristic quadratic `r² - 8r + 1 = 0`. -/
@[expose] noncomputable def r₂ : ℝ := 4 - √15

/-- Definitional expansion of `SevenDiagToeplitz.r₂`. -/
theorem r₂_def : r₂ = 4 - √15 := rfl

/-- Chebyshev–Lucas sequence `gamma k = (r₁ ^ k - r₂ ^ k) / (2 * √15)` over `k : ℤ`. -/
@[expose] noncomputable def gamma (k : ℤ) : ℝ := (r₁ ^ k - r₂ ^ k) / (2 * √15)

/-- Definitional expansion of `SevenDiagToeplitz.gamma`. -/
theorem gamma_def (k : ℤ) : gamma k = (r₁ ^ k - r₂ ^ k) / (2 * √15) := rfl

/-- Companion Chebyshev–Lucas sequence `alpha k = r₁ ^ k - gamma k * √15` over `k : ℤ`. -/
@[expose] noncomputable def alpha (k : ℤ) : ℝ := r₁ ^ k - gamma k * √15

/-- Definitional expansion of `SevenDiagToeplitz.alpha`. -/
theorem alpha_def (k : ℤ) : alpha k = r₁ ^ k - gamma k * √15 := rfl

/-- The `n × n` seven-diagonal near-Toeplitz matrix `A_n(a₀, a₁)` with corner diagonal entries
`a₀`, corner first-off-diagonal entries `a₁`, interior diagonal `56`, and interior band entries
`-39`, `12`, and `-1`. -/
@[expose] def sevenDiagMat (n : ℕ) (a₀ a₁ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = n then a₀ else 56
    else if ((i : ℤ) - (j : ℤ)).natAbs = 1 then
      if ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 0) ∨
          ((i : ℕ) + 2 = n ∧ (j : ℕ) + 1 = n) ∨ ((i : ℕ) + 1 = n ∧ (j : ℕ) + 2 = n) then a₁
      else -39
    else if ((i : ℤ) - (j : ℤ)).natAbs = 2 then 12
    else if ((i : ℤ) - (j : ℤ)).natAbs = 3 then -1
    else 0

/-- Definitional expansion of `SevenDiagToeplitz.sevenDiagMat`. -/
theorem sevenDiagMat_def (n : ℕ) (a₀ a₁ : ℝ) :
    sevenDiagMat n a₀ a₁ =
      Matrix.of fun (i j : Fin n) ↦
        if i = j then
          if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = n then a₀ else 56
        else if ((i : ℤ) - (j : ℤ)).natAbs = 1 then
          if ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 0) ∨
              ((i : ℕ) + 2 = n ∧ (j : ℕ) + 1 = n) ∨ ((i : ℕ) + 1 = n ∧ (j : ℕ) + 2 = n) then a₁
          else -39
        else if ((i : ℤ) - (j : ℤ)).natAbs = 2 then 12
        else if ((i : ℤ) - (j : ℤ)).natAbs = 3 then -1
        else 0 := rfl

/-- Entrywise formula for `SevenDiagToeplitz.sevenDiagMat`. -/
@[simp, grind =] theorem sevenDiagMat_apply (n : ℕ) (a₀ a₁ : ℝ) (i j : Fin n) :
    sevenDiagMat n a₀ a₁ i j =
      if i = j then
        if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = n then a₀ else 56
      else if ((i : ℤ) - (j : ℤ)).natAbs = 1 then
        if ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 0) ∨
            ((i : ℕ) + 2 = n ∧ (j : ℕ) + 1 = n) ∨ ((i : ℕ) + 1 = n ∧ (j : ℕ) + 2 = n) then a₁
        else -39
      else if ((i : ℤ) - (j : ℤ)).natAbs = 2 then 12
      else if ((i : ℤ) - (j : ℤ)).natAbs = 3 then -1
      else 0 := rfl

/-- The pure Toeplitz seven-diagonal specialization `A_n = sevenDiagMat n 56 (-39)`. -/
@[expose] def toeplitzSevenDiagMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  sevenDiagMat n 56 (-39)

/-- Definitional expansion of `SevenDiagToeplitz.toeplitzSevenDiagMat`. -/
theorem toeplitzSevenDiagMat_def (n : ℕ) :
    toeplitzSevenDiagMat n = sevenDiagMat n 56 (-39) := rfl

/-- Pure Toeplitz entrywise characterization of `toeplitzSevenDiagMat n`. -/
@[simp, grind =] theorem toeplitzSevenDiagMat_apply (n : ℕ) (i j : Fin n) :
    toeplitzSevenDiagMat n i j =
      match ((i : ℤ) - (j : ℤ)).natAbs with
      | 0 => 56
      | 1 => -39
      | 2 => 12
      | 3 => -1
      | _ => 0 := by
  rw [toeplitzSevenDiagMat_def, sevenDiagMat_apply]
  have h0 : (i = j) ↔ ((i : ℤ) - (j : ℤ)).natAbs = 0 := by simp [Fin.ext_iff]; omega
  rcases h : ((i : ℤ) - (j : ℤ)).natAbs with _ | _ | _ | _ | k <;> simp [h0, h]

/-- Clamped-beam near-Toeplitz seven-diagonal specialization `Ã_n = sevenDiagMat n 68 (-40)`. -/
@[expose] def nearToeplitzSevenDiagMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  sevenDiagMat n 68 (-40)

/-- Definitional expansion of `SevenDiagToeplitz.nearToeplitzSevenDiagMat`. -/
theorem nearToeplitzSevenDiagMat_def (n : ℕ) :
    nearToeplitzSevenDiagMat n = sevenDiagMat n 68 (-40) := rfl

/-- Entrywise formula for `SevenDiagToeplitz.nearToeplitzSevenDiagMat`. -/
@[simp, grind =] theorem nearToeplitzSevenDiagMat_apply (n : ℕ) (i j : Fin n) :
    nearToeplitzSevenDiagMat n i j =
      if i = j then
        if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = n then 68 else 56
      else if ((i : ℤ) - (j : ℤ)).natAbs = 1 then
        if ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 0) ∨
            ((i : ℕ) + 2 = n ∧ (j : ℕ) + 1 = n) ∨ ((i : ℕ) + 1 = n ∧ (j : ℕ) + 2 = n) then -40
        else -39
      else if ((i : ℤ) - (j : ℤ)).natAbs = 2 then 12
      else if ((i : ℤ) - (j : ℤ)).natAbs = 3 then -1
      else 0 := rfl

/-- The `n × n` symmetric tridiagonal Toeplitz matrix `C_n` with `8` on the diagonal and `-1` on
the first off-diagonals. -/
@[expose] def tridiagCMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 8 else if ((i : ℤ) - (j : ℤ)).natAbs = 1 then -1 else 0

/-- Definitional expansion of `SevenDiagToeplitz.tridiagCMat`. -/
theorem tridiagCMat_def (n : ℕ) :
    tridiagCMat n = Matrix.of fun (i j : Fin n) ↦
      if i = j then 8 else if ((i : ℤ) - (j : ℤ)).natAbs = 1 then -1 else 0 := rfl

/-- Entrywise formula for `SevenDiagToeplitz.tridiagCMat`. -/
@[simp, grind =] theorem tridiagCMat_apply (n : ℕ) (i j : Fin n) :
    tridiagCMat n i j =
      if i = j then 8 else if ((i : ℤ) - (j : ℤ)).natAbs = 1 then -1 else 0 := rfl

/-- The `n × n` symmetric pentadiagonal Toeplitz matrix `B_n` with `6` on the diagonal, `-4` on
the first off-diagonals, and `1` on the second off-diagonals. -/
@[expose] def pentadiagBMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 6
    else if ((i : ℤ) - (j : ℤ)).natAbs = 1 then -4
    else if ((i : ℤ) - (j : ℤ)).natAbs = 2 then 1 else 0

/-- Definitional expansion of `pentadiagBMat`. -/
theorem pentadiagBMat_def (n : ℕ) :
    pentadiagBMat n = Matrix.of fun (i j : Fin n) ↦
      if i = j then 6
      else if ((i : ℤ) - (j : ℤ)).natAbs = 1 then -4
      else if ((i : ℤ) - (j : ℤ)).natAbs = 2 then 1 else 0 := rfl

/-- Entrywise formula for `pentadiagBMat`. -/
@[simp, grind =] theorem pentadiagBMat_apply (n : ℕ) (i j : Fin n) :
    pentadiagBMat n i j =
      if i = j then 6
      else if ((i : ℤ) - (j : ℤ)).natAbs = 1 then -4
      else if ((i : ℤ) - (j : ℤ)).natAbs = 2 then 1 else 0 := rfl

/-- The `n × n` symmetric near-Toeplitz pentadiagonal matrix `B̃_n` with `7` at corners `(0, 0)` and
`(n - 1, n - 1)`, `6` on interior diagonal entries, `-4` on first, and `1` on second
off-diagonals. -/
@[expose] def pentadiagBTildeMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = n then 7 else 6
    else if ((i : ℤ) - (j : ℤ)).natAbs = 1 then -4
    else if ((i : ℤ) - (j : ℤ)).natAbs = 2 then 1 else 0

/-- Definitional expansion of `pentadiagBTildeMat`. -/
theorem pentadiagBTildeMat_def (n : ℕ) :
    pentadiagBTildeMat n = Matrix.of fun (i j : Fin n) ↦
      if i = j then if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = n then 7 else 6
      else if ((i : ℤ) - (j : ℤ)).natAbs = 1 then -4
      else if ((i : ℤ) - (j : ℤ)).natAbs = 2 then 1 else 0 := rfl

/-- Entrywise formula for `pentadiagBTildeMat`. -/
@[simp, grind =] theorem pentadiagBTildeMat_apply (n : ℕ) (i j : Fin n) :
    pentadiagBTildeMat n i j =
      if i = j then if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = n then 7 else 6
      else if ((i : ℤ) - (j : ℤ)).natAbs = 1 then -4
      else if ((i : ℤ) - (j : ℤ)).natAbs = 2 then 1 else 0 := rfl

/-- The `n × 2` corner matrix `U` with columns `(4, -1, 0, ..., 0)ᵀ` and `(0, ..., 0, -1, 4)ᵀ`. -/
@[expose] def cornerUMat (n : ℕ) : Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of fun i c ↦
    if (c : ℕ) = 0 then if (i : ℕ) = 0 then 4 else if (i : ℕ) = 1 then -1 else 0
    else if (i : ℕ) + 1 = n then 4 else if (i : ℕ) + 2 = n then -1 else 0

/-- Definitional expansion of `cornerUMat`. -/
theorem cornerUMat_def (n : ℕ) :
    cornerUMat n = Matrix.of fun (i : Fin n) (c : Fin 2) ↦
      if (c : ℕ) = 0 then if (i : ℕ) = 0 then 4 else if (i : ℕ) = 1 then -1 else 0
      else if (i : ℕ) + 1 = n then 4 else if (i : ℕ) + 2 = n then -1 else 0 := rfl

/-- Entrywise formula for `cornerUMat`. -/
@[simp, grind =] theorem cornerUMat_apply (n : ℕ) (i : Fin n) (c : Fin 2) :
    cornerUMat n i c =
      if (c : ℕ) = 0 then if (i : ℕ) = 0 then 4 else if (i : ℕ) = 1 then -1 else 0
      else if (i : ℕ) + 1 = n then 4 else if (i : ℕ) + 2 = n then -1 else 0 := rfl

/-- The `n × 2` corner matrix `V` with columns `(1, 0, ..., 0)ᵀ` and `(0, ..., 0, 1)ᵀ`. -/
@[expose] def cornerVMat (n : ℕ) : Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of fun i c ↦
    if (c : ℕ) = 0 then if (i : ℕ) = 0 then 1 else 0 else if (i : ℕ) + 1 = n then 1 else 0

/-- Definitional expansion of `cornerVMat`. -/
theorem cornerVMat_def (n : ℕ) :
    cornerVMat n = Matrix.of fun (i : Fin n) (c : Fin 2) ↦
      if (c : ℕ) = 0 then if (i : ℕ) = 0 then 1 else 0 else if (i : ℕ) + 1 = n then 1 else 0 := rfl

/-- Entrywise formula for `cornerVMat`. -/
@[simp, grind =] theorem cornerVMat_apply (n : ℕ) (i : Fin n) (c : Fin 2) :
    cornerVMat n i c =
      if (c : ℕ) = 0 then if (i : ℕ) = 0 then 1 else 0 else if (i : ℕ) + 1 = n then 1 else 0 := rfl

/-- The product matrix `D_n = B_n * C_n` in the Toeplitz rank-two factorization. -/
@[expose] def prodDMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := pentadiagBMat n * tridiagCMat n

/-- Definitional expansion of `prodDMat`. -/
theorem prodDMat_def (n : ℕ) : prodDMat n = pentadiagBMat n * tridiagCMat n := rfl

/-- The product matrix `D̃_n = B̃_n * C_n` in the near-Toeplitz rank-two factorization. -/
@[expose] def prodDTildeMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  pentadiagBTildeMat n * tridiagCMat n

/-- Definitional expansion of `prodDTildeMat`. -/
theorem prodDTildeMat_def (n : ℕ) : prodDTildeMat n = pentadiagBTildeMat n * tridiagCMat n := rfl

/-- The `2 × 2` Sherman–Morrison capacitance matrix `M_2 = I_2 + Vᵀ D_n⁻¹ U` for the Toeplitz
seven-diagonal case. -/
@[expose] noncomputable def capMMat (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 + (cornerVMat n)ᵀ * (prodDMat n)⁻¹ * cornerUMat n

/-- Definitional expansion of `capMMat`. -/
theorem capMMat_def (n : ℕ) :
    capMMat n = 1 + (cornerVMat n)ᵀ * (prodDMat n)⁻¹ * cornerUMat n := rfl

/-- The `2 × 2` Sherman–Morrison capacitance matrix `M̃ = I_2 + 2 Vᵀ D̃_n⁻¹ U` for the
near-Toeplitz seven-diagonal case. -/
@[expose] noncomputable def capMTildeMat (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 + (2 : ℝ) • ((cornerVMat n)ᵀ * (prodDTildeMat n)⁻¹ * cornerUMat n)

/-- Definitional expansion of `capMTildeMat`. -/
theorem capMTildeMat_def (n : ℕ) :
    capMTildeMat n = 1 + (2 : ℝ) • ((cornerVMat n)ᵀ * (prodDTildeMat n)⁻¹ * cornerUMat n) := rfl

end Papers.arxiv_2103_09868.SevenDiagToeplitz
