module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Damianos Iosifidis, "Solving Linear Tensor Equations II: Including Parity Odd Terms in
4-dimensions", arXiv:2112.07975 (staged 2021-12-15), https://arxiv.org/abs/2112.07975.
Original paper copyright (c) 2021 Damianos Iosifidis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Coefficient Matrices for the 30-Parameter 4D Linear Tensor Equation

This module formalizes the $4 \times 4$ trace-system matrix $\Gamma$ (`traceMatrix`) and the
$15 \times 15$ algebraic coefficient matrix $A$ (`systemMatrix`) arising from the 30-parameter
4-dimensional linear tensor equation with parity-odd Levi-Civita terms, together with the literal
printed Appendix A trace matrix (`paperTraceMatrix`), orientation-sign parity conjugation lemmas
via diagonal sign matrices (`signDiag4`, `signDiag15`), and a rational-matrix left-inverse bridge
lifting verified rational inverses to real invertibility.

## Main declarations

- `Papers.arxiv_2112_07975.traceMatrix`, `Papers.arxiv_2112_07975.traceMatrix_def`,
  `Papers.arxiv_2112_07975.traceMatrix_apply`: the corrected $4 \times 4$ trace-system matrix
  $\Gamma$.
- `Papers.arxiv_2112_07975.paperTraceMatrix`, `Papers.arxiv_2112_07975.paperTraceMatrix_def`,
  `Papers.arxiv_2112_07975.paperTraceMatrix_apply`: the literal printed Appendix A matrix
  $\Gamma$.
- `Papers.arxiv_2112_07975.systemRow`, `Papers.arxiv_2112_07975.systemRow_0`–`systemRow_14`,
  `Papers.arxiv_2112_07975.systemMatrix`, `Papers.arxiv_2112_07975.systemMatrix_def`,
  `Papers.arxiv_2112_07975.systemMatrix_apply`: the $15 \times 15$ coefficient matrix $A$
  constructed row-by-row from the $S_3$-permuted tensor equations and their three Levi-Civita dual
  contractions.
- `Papers.arxiv_2112_07975.signDiag4`, `Papers.arxiv_2112_07975.signDiag4_def`,
  `Papers.arxiv_2112_07975.signDiag4_apply`, `Papers.arxiv_2112_07975.signDiag4_mul_self`,
  `Papers.arxiv_2112_07975.signDiag4_inv`, `Papers.arxiv_2112_07975.det_signDiag4`: the
  $4 \times 4$ parity diagonal matrix $\mathrm{diag}(1, 1, 1, -1)$.
- `Papers.arxiv_2112_07975.signDiag15`, `Papers.arxiv_2112_07975.signDiag15_def`,
  `Papers.arxiv_2112_07975.signDiag15_apply`, `Papers.arxiv_2112_07975.signDiag15_mul_self`,
  `Papers.arxiv_2112_07975.signDiag15_inv`, `Papers.arxiv_2112_07975.det_signDiag15`: the
  $15 \times 15$ parity diagonal matrix $\mathrm{diag}(1^6, (-1)^9)$.
- `Papers.arxiv_2112_07975.traceMatrix_neg_pseudoScalars`,
  `Papers.arxiv_2112_07975.det_traceMatrix_neg_pseudoScalars`,
  `Papers.arxiv_2112_07975.inv_traceMatrix_neg_pseudoScalars`: conjugation, determinant
  invariance, and inverse transformation of `traceMatrix` under negating pseudo-scalar parameters.
- `Papers.arxiv_2112_07975.systemMatrix_neg_pseudoScalars`,
  `Papers.arxiv_2112_07975.det_systemMatrix_neg_pseudoScalars`,
  `Papers.arxiv_2112_07975.inv_systemMatrix_neg_pseudoScalars`: conjugation, determinant
  invariance, and inverse transformation of `systemMatrix` under negating pseudo-scalar parameters.
- `Papers.arxiv_2112_07975.det_ne_zero_of_rat_left_inv`,
  `Papers.arxiv_2112_07975.inv_of_rat_left_inv`: rational left-inverse certification lifted to
  `ℝ`.

## Source correspondence

Covers the coefficient matrices and parameter conventions in `arXiv:2112.07975`
(`Solving_Linear_Tensor_Equations_II-Including_the_Parity_Odd_Terms.tex`, `arXiv:2112.07975`):
- Section 3 (`\label{eq1}`, lines 114–151, `\label{1}`–`\label{6}`
  lines 225–230, `\label{e1}`–`\label{e3}` lines 239–257, `\label{ee1}`–`\label{ee6}` lines
  259–289): `systemRow` and `systemMatrix` encode the $15 \times 15$ system
  $A\mathcal{N} = \mathcal{B}$ with scalar parameters `a : Fin 6 → ℝ`, signature sign `sgn : ℝ`
  representing $(-1)^s$, and pseudo-scalar parameters `bmat : Fin 3 → Fin 3 → ℝ`.
- Appendix A (lines 360–368): `paperTraceMatrix` records the literal printed Appendix A matrix
  $\Gamma$, while `traceMatrix` provides the exact $\Gamma$ obtained from the four contractions
  of `\label{eq1}`.
- Appendix B (lines 371–383): first and fifteenth rows of `systemMatrix`.

## Formalization Notes

- Appendix A (lines 361–367): in the printed expression for $\Gamma$ (`paperTraceMatrix`), the
  entries of rows $0$–$2$ misorder scalar `a` combinations and misprint pseudo-scalar `bmat` terms
  in $\gamma_{14}$ and $\gamma_{24}$ relative to the four contractions of `\label{eq1}`, and
  `\gamma_{33}` is printed as `\gamma_{31}`; `traceMatrix` records the corrected entries.
- Section 3 (lines 226–227) and Appendix B (line 382): lines 226–227 misorder the $(a_4, a_5, a_6)$
  coefficients under the cyclic permutations $(\alpha,\mu,\nu) \mapsto (\nu,\alpha,\mu)$ and
  $(\mu,\nu,\alpha)$, and line 382 prints `\alpha_{15,3}=0` in place of `\alpha_{15,13}=0`;
  `systemRow` and `systemMatrix` use the permutation-consistent coefficients.
-/

@[expose] public section

namespace Papers.arxiv_2112_07975

/-- The corrected $4 \times 4$ trace-system matrix $\Gamma$ relating the four contractions of the
unknown rank-3 tensor to those of the source tensor in the 30-parameter 4D linear tensor
equation, parameterized by signature sign `sgn`, scalar coefficients `a`, trace coefficients
`a₇ a₈ a₉`, and pseudo-scalar coefficients `bmat`, `b`, `c`. -/
def traceMatrix (sgn : ℝ) (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![a 0 + a 5 + a₇ 0 + 4 * a₈ 0 + a₉ 0,
        a 2 + a 3 + a₇ 1 + 4 * a₈ 1 + a₉ 1,
        a 1 + a 4 + a₇ 2 + 4 * a₈ 2 + a₉ 2,
        c 0 + 4 * c 1 + c 2 - bmat 0 0 + bmat 0 2 + bmat 1 0 - bmat 1 2 - bmat 2 0 + bmat 2 2],
      ![a 1 + a 3 + 4 * a₇ 0 + a₈ 0 + a₉ 0,
        a 0 + a 4 + 4 * a₇ 1 + a₈ 1 + a₉ 1,
        a 2 + a 5 + 4 * a₇ 2 + a₈ 2 + a₉ 2,
        4 * c 0 + c 1 + c 2 + bmat 0 0 - bmat 0 1 - bmat 1 0 + bmat 1 1 + bmat 2 0 - bmat 2 1],
      ![a 2 + a 4 + a₇ 0 + a₈ 0 + 4 * a₉ 0,
        a 1 + a 5 + a₇ 1 + a₈ 1 + 4 * a₉ 1,
        a 0 + a 3 + a₇ 2 + a₈ 2 + 4 * a₉ 2,
        c 0 + c 1 + 4 * c 2 + bmat 0 1 - bmat 0 2 - bmat 1 1 + bmat 1 2 + bmat 2 1 - bmat 2 2],
      ![-2 * sgn * (bmat 1 0 + bmat 1 1 + bmat 1 2 + bmat 2 0 + bmat 2 1 + bmat 2 2 - 3 * b 0),
        -2 * sgn * (bmat 0 0 + bmat 0 1 + bmat 0 2 - bmat 2 0 - bmat 2 1 - bmat 2 2 - 3 * b 1),
        2 * sgn * (bmat 0 0 + bmat 0 1 + bmat 0 2 + bmat 1 0 + bmat 1 1 + bmat 1 2 + 3 * b 2),
        a 0 + a 1 + a 2 - a 3 - a 4 - a 5]]

/-- Unfolding identity for `traceMatrix` as `Matrix.of` applied to its four explicit rows. -/
theorem traceMatrix_def (sgn : ℝ) (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) :
    traceMatrix sgn a a₇ a₈ a₉ bmat b c =
      Matrix.of
        ![![a 0 + a 5 + a₇ 0 + 4 * a₈ 0 + a₉ 0,
            a 2 + a 3 + a₇ 1 + 4 * a₈ 1 + a₉ 1,
            a 1 + a 4 + a₇ 2 + 4 * a₈ 2 + a₉ 2,
            c 0 + 4 * c 1 + c 2 - bmat 0 0 + bmat 0 2 + bmat 1 0 - bmat 1 2 - bmat 2 0 + bmat 2 2],
          ![a 1 + a 3 + 4 * a₇ 0 + a₈ 0 + a₉ 0,
            a 0 + a 4 + 4 * a₇ 1 + a₈ 1 + a₉ 1,
            a 2 + a 5 + 4 * a₇ 2 + a₈ 2 + a₉ 2,
            4 * c 0 + c 1 + c 2 + bmat 0 0 - bmat 0 1 - bmat 1 0 + bmat 1 1 + bmat 2 0 - bmat 2 1],
          ![a 2 + a 4 + a₇ 0 + a₈ 0 + 4 * a₉ 0,
            a 1 + a 5 + a₇ 1 + a₈ 1 + 4 * a₉ 1,
            a 0 + a 3 + a₇ 2 + a₈ 2 + 4 * a₉ 2,
            c 0 + c 1 + 4 * c 2 + bmat 0 1 - bmat 0 2 - bmat 1 1 + bmat 1 2 + bmat 2 1 - bmat 2 2],
          ![-2 * sgn * (bmat 1 0 + bmat 1 1 + bmat 1 2 + bmat 2 0 + bmat 2 1 + bmat 2 2 - 3 * b 0),
            -2 * sgn * (bmat 0 0 + bmat 0 1 + bmat 0 2 - bmat 2 0 - bmat 2 1 - bmat 2 2 - 3 * b 1),
            2 * sgn * (bmat 0 0 + bmat 0 1 + bmat 0 2 + bmat 1 0 + bmat 1 1 + bmat 1 2 + 3 * b 2),
            a 0 + a 1 + a 2 - a 3 - a 4 - a 5]] :=
  rfl

@[simp, grind =]
theorem traceMatrix_apply (sgn : ℝ) (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) (i j : Fin 4) :
    traceMatrix sgn a a₇ a₈ a₉ bmat b c i j =
      ![![a 0 + a 5 + a₇ 0 + 4 * a₈ 0 + a₉ 0,
          a 2 + a 3 + a₇ 1 + 4 * a₈ 1 + a₉ 1,
          a 1 + a 4 + a₇ 2 + 4 * a₈ 2 + a₉ 2,
          c 0 + 4 * c 1 + c 2 - bmat 0 0 + bmat 0 2 + bmat 1 0 - bmat 1 2 - bmat 2 0 + bmat 2 2],
        ![a 1 + a 3 + 4 * a₇ 0 + a₈ 0 + a₉ 0,
          a 0 + a 4 + 4 * a₇ 1 + a₈ 1 + a₉ 1,
          a 2 + a 5 + 4 * a₇ 2 + a₈ 2 + a₉ 2,
          4 * c 0 + c 1 + c 2 + bmat 0 0 - bmat 0 1 - bmat 1 0 + bmat 1 1 + bmat 2 0 - bmat 2 1],
        ![a 2 + a 4 + a₇ 0 + a₈ 0 + 4 * a₉ 0,
          a 1 + a 5 + a₇ 1 + a₈ 1 + 4 * a₉ 1,
          a 0 + a 3 + a₇ 2 + a₈ 2 + 4 * a₉ 2,
          c 0 + c 1 + 4 * c 2 + bmat 0 1 - bmat 0 2 - bmat 1 1 + bmat 1 2 + bmat 2 1 - bmat 2 2],
        ![-2 * sgn * (bmat 1 0 + bmat 1 1 + bmat 1 2 + bmat 2 0 + bmat 2 1 + bmat 2 2 - 3 * b 0),
          -2 * sgn * (bmat 0 0 + bmat 0 1 + bmat 0 2 - bmat 2 0 - bmat 2 1 - bmat 2 2 - 3 * b 1),
          2 * sgn * (bmat 0 0 + bmat 0 1 + bmat 0 2 + bmat 1 0 + bmat 1 1 + bmat 1 2 + 3 * b 2),
          a 0 + a 1 + a 2 - a 3 - a 4 - a 5]] i j :=
  rfl

/-- Alternative $4 \times 4$ trace-system matrix recording the misordered row $0$–$2$ parameter
combinations for comparison against `traceMatrix`. -/
def paperTraceMatrix (sgn : ℝ) (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![a 0 + a 2 + a₇ 0 + 4 * a₈ 0 + a₉ 0,
        a 1 + a 3 + a₇ 1 + 4 * a₈ 1 + a₉ 1,
        a 4 + a 5 + a₇ 2 + 4 * a₈ 2 + a₉ 2,
        c 0 + 4 * c 1 + c 2 - bmat 0 1 - bmat 0 2 - bmat 1 0 - bmat 1 2 - bmat 2 0 - bmat 2 2],
      ![a 1 + a 4 + 4 * a₇ 0 + a₈ 0 + a₉ 0,
        a 0 + a 5 + 4 * a₇ 1 + a₈ 1 + a₉ 1,
        a 2 + a 3 + 4 * a₇ 2 + a₈ 2 + a₉ 2,
        4 * c 0 + c 1 + c 2 + bmat 0 0 + bmat 1 1 - bmat 0 1 - bmat 1 0 - bmat 2 0 - bmat 2 1],
      ![a 4 + a 5 + a₇ 0 + a₈ 0 + 4 * a₉ 0,
        a 2 + a 3 + a₇ 1 + a₈ 1 + 4 * a₉ 1,
        a 0 + a 1 + a₇ 2 + a₈ 2 + 4 * a₉ 2,
        c 0 + c 1 + 4 * c 2 + bmat 0 1 - bmat 0 2 - bmat 1 1 + bmat 1 2 + bmat 2 1 - bmat 2 2],
      ![-2 * sgn * (bmat 1 0 + bmat 1 1 + bmat 1 2 + bmat 2 0 + bmat 2 1 + bmat 2 2 - 3 * b 0),
        -2 * sgn * (bmat 0 0 + bmat 0 1 + bmat 0 2 - bmat 2 0 - bmat 2 1 - bmat 2 2 - 3 * b 1),
        2 * sgn * (bmat 0 0 + bmat 0 1 + bmat 0 2 + bmat 1 0 + bmat 1 1 + bmat 1 2 + 3 * b 2),
        a 0 + a 1 + a 2 - a 3 - a 4 - a 5]]

/-- Unfolding identity for `paperTraceMatrix` as `Matrix.of` applied to its four explicit rows. -/
theorem paperTraceMatrix_def (sgn : ℝ) (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) :
    paperTraceMatrix sgn a a₇ a₈ a₉ bmat b c =
      Matrix.of
        ![![a 0 + a 2 + a₇ 0 + 4 * a₈ 0 + a₉ 0,
            a 1 + a 3 + a₇ 1 + 4 * a₈ 1 + a₉ 1,
            a 4 + a 5 + a₇ 2 + 4 * a₈ 2 + a₉ 2,
            c 0 + 4 * c 1 + c 2 - bmat 0 1 - bmat 0 2 - bmat 1 0 - bmat 1 2 - bmat 2 0 - bmat 2 2],
          ![a 1 + a 4 + 4 * a₇ 0 + a₈ 0 + a₉ 0,
            a 0 + a 5 + 4 * a₇ 1 + a₈ 1 + a₉ 1,
            a 2 + a 3 + 4 * a₇ 2 + a₈ 2 + a₉ 2,
            4 * c 0 + c 1 + c 2 + bmat 0 0 + bmat 1 1 - bmat 0 1 - bmat 1 0 - bmat 2 0 - bmat 2 1],
          ![a 4 + a 5 + a₇ 0 + a₈ 0 + 4 * a₉ 0,
            a 2 + a 3 + a₇ 1 + a₈ 1 + 4 * a₉ 1,
            a 0 + a 1 + a₇ 2 + a₈ 2 + 4 * a₉ 2,
            c 0 + c 1 + 4 * c 2 + bmat 0 1 - bmat 0 2 - bmat 1 1 + bmat 1 2 + bmat 2 1 - bmat 2 2],
          ![-2 * sgn * (bmat 1 0 + bmat 1 1 + bmat 1 2 + bmat 2 0 + bmat 2 1 + bmat 2 2 - 3 * b 0),
            -2 * sgn * (bmat 0 0 + bmat 0 1 + bmat 0 2 - bmat 2 0 - bmat 2 1 - bmat 2 2 - 3 * b 1),
            2 * sgn * (bmat 0 0 + bmat 0 1 + bmat 0 2 + bmat 1 0 + bmat 1 1 + bmat 1 2 + 3 * b 2),
            a 0 + a 1 + a 2 - a 3 - a 4 - a 5]] :=
  rfl

@[simp, grind =]
theorem paperTraceMatrix_apply (sgn : ℝ) (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) (i j : Fin 4) :
    paperTraceMatrix sgn a a₇ a₈ a₉ bmat b c i j =
      ![![a 0 + a 2 + a₇ 0 + 4 * a₈ 0 + a₉ 0,
          a 1 + a 3 + a₇ 1 + 4 * a₈ 1 + a₉ 1,
          a 4 + a 5 + a₇ 2 + 4 * a₈ 2 + a₉ 2,
          c 0 + 4 * c 1 + c 2 - bmat 0 1 - bmat 0 2 - bmat 1 0 - bmat 1 2 - bmat 2 0 - bmat 2 2],
        ![a 1 + a 4 + 4 * a₇ 0 + a₈ 0 + a₉ 0,
          a 0 + a 5 + 4 * a₇ 1 + a₈ 1 + a₉ 1,
          a 2 + a 3 + 4 * a₇ 2 + a₈ 2 + a₉ 2,
          4 * c 0 + c 1 + c 2 + bmat 0 0 + bmat 1 1 - bmat 0 1 - bmat 1 0 - bmat 2 0 - bmat 2 1],
        ![a 4 + a 5 + a₇ 0 + a₈ 0 + 4 * a₉ 0,
          a 2 + a 3 + a₇ 1 + a₈ 1 + 4 * a₉ 1,
          a 0 + a 1 + a₇ 2 + a₈ 2 + 4 * a₉ 2,
          c 0 + c 1 + 4 * c 2 + bmat 0 1 - bmat 0 2 - bmat 1 1 + bmat 1 2 + bmat 2 1 - bmat 2 2],
        ![-2 * sgn * (bmat 1 0 + bmat 1 1 + bmat 1 2 + bmat 2 0 + bmat 2 1 + bmat 2 2 - 3 * b 0),
          -2 * sgn * (bmat 0 0 + bmat 0 1 + bmat 0 2 - bmat 2 0 - bmat 2 1 - bmat 2 2 - 3 * b 1),
          2 * sgn * (bmat 0 0 + bmat 0 1 + bmat 0 2 + bmat 1 0 + bmat 1 1 + bmat 1 2 + 3 * b 2),
          a 0 + a 1 + a 2 - a 3 - a 4 - a 5]] i j :=
  rfl

/-- Row `i` of the $15 \times 15$ linear system matrix $A$ for the $S_3$-permuted tensor equations
(rows `0`–`5`) and their three Levi-Civita dual contractions (rows `6`–`14`). -/
def systemRow (sgn : ℝ) (a : Fin 6 → ℝ) (bmat : Fin 3 → Fin 3 → ℝ) (i : Fin 15) :
    Fin 15 → ℝ :=
  let c₁ := sgn * (2 * bmat 0 1 - bmat 0 0 - bmat 0 2)
  let c₂ := sgn * (2 * bmat 1 1 - bmat 1 0 - bmat 1 2)
  let c₃ := sgn * (2 * bmat 2 1 - bmat 2 0 - bmat 2 2)
  let d₁ := sgn * (bmat 0 0 + bmat 0 1 - 2 * bmat 0 2)
  let d₂ := sgn * (bmat 1 0 + bmat 1 1 - 2 * bmat 1 2)
  let d₃ := sgn * (bmat 2 0 + bmat 2 1 - 2 * bmat 2 2)
  let e₁ := sgn * (2 * bmat 0 0 - bmat 0 1 - bmat 0 2)
  let e₂ := sgn * (2 * bmat 1 0 - bmat 1 1 - bmat 1 2)
  let e₃ := sgn * (2 * bmat 2 0 - bmat 2 1 - bmat 2 2)
  match i with
  | 0 => ![a 0, a 1, a 2, a 3, a 4, a 5, bmat 0 0, bmat 0 1, bmat 0 2, bmat 1 0, bmat 1 1,
      bmat 1 2, bmat 2 0, bmat 2 1, bmat 2 2]
  | 1 => ![a 2, a 0, a 1, a 5, a 3, a 4, bmat 0 2, bmat 0 0, bmat 0 1, bmat 1 2, bmat 1 0,
      bmat 1 1, bmat 2 2, bmat 2 0, bmat 2 1]
  | 2 => ![a 1, a 2, a 0, a 4, a 5, a 3, bmat 0 1, bmat 0 2, bmat 0 0, bmat 1 1, bmat 1 2,
      bmat 1 0, bmat 2 1, bmat 2 2, bmat 2 0]
  | 3 => ![a 3, a 5, a 4, a 0, a 2, a 1, -bmat 0 0, -bmat 0 2, -bmat 0 1, -bmat 1 0, -bmat 1 2,
      -bmat 1 1, -bmat 2 0, -bmat 2 2, -bmat 2 1]
  | 4 => ![a 4, a 3, a 5, a 1, a 0, a 2, -bmat 0 1, -bmat 0 0, -bmat 0 2, -bmat 1 1, -bmat 1 0,
      -bmat 1 2, -bmat 2 1, -bmat 2 0, -bmat 2 2]
  | 5 => ![a 5, a 4, a 3, a 2, a 1, a 0, -bmat 0 2, -bmat 0 1, -bmat 0 0, -bmat 1 2, -bmat 1 1,
      -bmat 1 0, -bmat 2 2, -bmat 2 1, -bmat 2 0]
  | 6 => ![c₁, c₃, -c₂, c₂, -c₃, -c₁, 0, a 0 - a 5, 0, 0, a 3 - a 2, 0, 0, a 1 - a 4, 0]
  | 7 => ![c₃, -c₂, c₁, -c₃, -c₁, c₂, a 0 - a 5, 0, 0, a 3 - a 2, 0, 0, a 1 - a 4, 0, 0]
  | 8 => ![-c₂, c₁, c₃, -c₁, c₂, -c₃, 0, 0, a 0 - a 5, 0, 0, a 3 - a 2, 0, 0, a 1 - a 4]
  | 9 => ![d₂, -d₁, -d₃, d₁, -d₂, d₃, 0, 0, -(a 3 - a 1), 0, 0, -(a 0 - a 4), 0, 0,
      -(a 5 - a 2)]
  | 10 => ![-d₁, -d₃, d₂, -d₂, d₃, d₁, 0, -(a 3 - a 1), 0, 0, -(a 0 - a 4), 0, 0,
      -(a 5 - a 2), 0]
  | 11 => ![-d₃, d₂, -d₁, d₃, d₁, -d₂, -(a 3 - a 1), 0, 0, -(a 0 - a 4), 0, 0,
      -(a 5 - a 2), 0, 0]
  | 12 => ![e₃, -e₂, e₁, -e₃, -e₁, e₂, a 2 - a 4, 0, 0, a 5 - a 1, 0, 0, a 0 - a 3, 0, 0]
  | 13 => ![-e₂, e₁, e₃, -e₁, e₂, -e₃, 0, 0, a 2 - a 4, 0, 0, a 5 - a 1, 0, 0, a 0 - a 3]
  | 14 => ![e₁, e₃, -e₂, e₂, -e₃, -e₁, 0, a 2 - a 4, 0, 0, a 5 - a 1, 0, 0, a 0 - a 3, 0]

@[simp, grind =]
theorem systemRow_0 (sgn : ℝ) (a : Fin 6 → ℝ) (bmat : Fin 3 → Fin 3 → ℝ) :
    systemRow sgn a bmat 0 = ![a 0, a 1, a 2, a 3, a 4, a 5, bmat 0 0, bmat 0 1, bmat 0 2,
      bmat 1 0, bmat 1 1, bmat 1 2, bmat 2 0, bmat 2 1, bmat 2 2] :=
  rfl

@[simp, grind =]
theorem systemRow_1 (sgn : ℝ) (a : Fin 6 → ℝ) (bmat : Fin 3 → Fin 3 → ℝ) :
    systemRow sgn a bmat 1 = ![a 2, a 0, a 1, a 5, a 3, a 4, bmat 0 2, bmat 0 0, bmat 0 1,
      bmat 1 2, bmat 1 0, bmat 1 1, bmat 2 2, bmat 2 0, bmat 2 1] :=
  rfl

@[simp, grind =]
theorem systemRow_2 (sgn : ℝ) (a : Fin 6 → ℝ) (bmat : Fin 3 → Fin 3 → ℝ) :
    systemRow sgn a bmat 2 = ![a 1, a 2, a 0, a 4, a 5, a 3, bmat 0 1, bmat 0 2, bmat 0 0,
      bmat 1 1, bmat 1 2, bmat 1 0, bmat 2 1, bmat 2 2, bmat 2 0] :=
  rfl

@[simp, grind =]
theorem systemRow_3 (sgn : ℝ) (a : Fin 6 → ℝ) (bmat : Fin 3 → Fin 3 → ℝ) :
    systemRow sgn a bmat 3 = ![a 3, a 5, a 4, a 0, a 2, a 1, -bmat 0 0, -bmat 0 2, -bmat 0 1,
      -bmat 1 0, -bmat 1 2, -bmat 1 1, -bmat 2 0, -bmat 2 2, -bmat 2 1] :=
  rfl

@[simp, grind =]
theorem systemRow_4 (sgn : ℝ) (a : Fin 6 → ℝ) (bmat : Fin 3 → Fin 3 → ℝ) :
    systemRow sgn a bmat 4 = ![a 4, a 3, a 5, a 1, a 0, a 2, -bmat 0 1, -bmat 0 0, -bmat 0 2,
      -bmat 1 1, -bmat 1 0, -bmat 1 2, -bmat 2 1, -bmat 2 0, -bmat 2 2] :=
  rfl

@[simp, grind =]
theorem systemRow_5 (sgn : ℝ) (a : Fin 6 → ℝ) (bmat : Fin 3 → Fin 3 → ℝ) :
    systemRow sgn a bmat 5 = ![a 5, a 4, a 3, a 2, a 1, a 0, -bmat 0 2, -bmat 0 1, -bmat 0 0,
      -bmat 1 2, -bmat 1 1, -bmat 1 0, -bmat 2 2, -bmat 2 1, -bmat 2 0] :=
  rfl

@[simp, grind =]
theorem systemRow_6 (sgn : ℝ) (a : Fin 6 → ℝ) (bmat : Fin 3 → Fin 3 → ℝ) :
    systemRow sgn a bmat 6 =
      let c₁ := sgn * (2 * bmat 0 1 - bmat 0 0 - bmat 0 2)
      let c₂ := sgn * (2 * bmat 1 1 - bmat 1 0 - bmat 1 2)
      let c₃ := sgn * (2 * bmat 2 1 - bmat 2 0 - bmat 2 2)
      ![c₁, c₃, -c₂, c₂, -c₃, -c₁, 0, a 0 - a 5, 0, 0, a 3 - a 2, 0, 0, a 1 - a 4, 0] :=
  rfl

@[simp, grind =]
theorem systemRow_7 (sgn : ℝ) (a : Fin 6 → ℝ) (bmat : Fin 3 → Fin 3 → ℝ) :
    systemRow sgn a bmat 7 =
      let c₁ := sgn * (2 * bmat 0 1 - bmat 0 0 - bmat 0 2)
      let c₂ := sgn * (2 * bmat 1 1 - bmat 1 0 - bmat 1 2)
      let c₃ := sgn * (2 * bmat 2 1 - bmat 2 0 - bmat 2 2)
      ![c₃, -c₂, c₁, -c₃, -c₁, c₂, a 0 - a 5, 0, 0, a 3 - a 2, 0, 0, a 1 - a 4, 0, 0] :=
  rfl

@[simp, grind =]
theorem systemRow_8 (sgn : ℝ) (a : Fin 6 → ℝ) (bmat : Fin 3 → Fin 3 → ℝ) :
    systemRow sgn a bmat 8 =
      let c₁ := sgn * (2 * bmat 0 1 - bmat 0 0 - bmat 0 2)
      let c₂ := sgn * (2 * bmat 1 1 - bmat 1 0 - bmat 1 2)
      let c₃ := sgn * (2 * bmat 2 1 - bmat 2 0 - bmat 2 2)
      ![-c₂, c₁, c₃, -c₁, c₂, -c₃, 0, 0, a 0 - a 5, 0, 0, a 3 - a 2, 0, 0, a 1 - a 4] :=
  rfl

@[simp, grind =]
theorem systemRow_9 (sgn : ℝ) (a : Fin 6 → ℝ) (bmat : Fin 3 → Fin 3 → ℝ) :
    systemRow sgn a bmat 9 =
      let d₁ := sgn * (bmat 0 0 + bmat 0 1 - 2 * bmat 0 2)
      let d₂ := sgn * (bmat 1 0 + bmat 1 1 - 2 * bmat 1 2)
      let d₃ := sgn * (bmat 2 0 + bmat 2 1 - 2 * bmat 2 2)
      ![d₂, -d₁, -d₃, d₁, -d₂, d₃, 0, 0, -(a 3 - a 1), 0, 0, -(a 0 - a 4), 0, 0,
        -(a 5 - a 2)] :=
  rfl

@[simp, grind =]
theorem systemRow_10 (sgn : ℝ) (a : Fin 6 → ℝ) (bmat : Fin 3 → Fin 3 → ℝ) :
    systemRow sgn a bmat 10 =
      let d₁ := sgn * (bmat 0 0 + bmat 0 1 - 2 * bmat 0 2)
      let d₂ := sgn * (bmat 1 0 + bmat 1 1 - 2 * bmat 1 2)
      let d₃ := sgn * (bmat 2 0 + bmat 2 1 - 2 * bmat 2 2)
      ![-d₁, -d₃, d₂, -d₂, d₃, d₁, 0, -(a 3 - a 1), 0, 0, -(a 0 - a 4), 0, 0,
        -(a 5 - a 2), 0] :=
  rfl

@[simp, grind =]
theorem systemRow_11 (sgn : ℝ) (a : Fin 6 → ℝ) (bmat : Fin 3 → Fin 3 → ℝ) :
    systemRow sgn a bmat 11 =
      let d₁ := sgn * (bmat 0 0 + bmat 0 1 - 2 * bmat 0 2)
      let d₂ := sgn * (bmat 1 0 + bmat 1 1 - 2 * bmat 1 2)
      let d₃ := sgn * (bmat 2 0 + bmat 2 1 - 2 * bmat 2 2)
      ![-d₃, d₂, -d₁, d₃, d₁, -d₂, -(a 3 - a 1), 0, 0, -(a 0 - a 4), 0, 0,
        -(a 5 - a 2), 0, 0] :=
  rfl

@[simp, grind =]
theorem systemRow_12 (sgn : ℝ) (a : Fin 6 → ℝ) (bmat : Fin 3 → Fin 3 → ℝ) :
    systemRow sgn a bmat 12 =
      let e₁ := sgn * (2 * bmat 0 0 - bmat 0 1 - bmat 0 2)
      let e₂ := sgn * (2 * bmat 1 0 - bmat 1 1 - bmat 1 2)
      let e₃ := sgn * (2 * bmat 2 0 - bmat 2 1 - bmat 2 2)
      ![e₃, -e₂, e₁, -e₃, -e₁, e₂, a 2 - a 4, 0, 0, a 5 - a 1, 0, 0, a 0 - a 3, 0, 0] :=
  rfl

@[simp, grind =]
theorem systemRow_13 (sgn : ℝ) (a : Fin 6 → ℝ) (bmat : Fin 3 → Fin 3 → ℝ) :
    systemRow sgn a bmat 13 =
      let e₁ := sgn * (2 * bmat 0 0 - bmat 0 1 - bmat 0 2)
      let e₂ := sgn * (2 * bmat 1 0 - bmat 1 1 - bmat 1 2)
      let e₃ := sgn * (2 * bmat 2 0 - bmat 2 1 - bmat 2 2)
      ![-e₂, e₁, e₃, -e₁, e₂, -e₃, 0, 0, a 2 - a 4, 0, 0, a 5 - a 1, 0, 0, a 0 - a 3] :=
  rfl

@[simp, grind =]
theorem systemRow_14 (sgn : ℝ) (a : Fin 6 → ℝ) (bmat : Fin 3 → Fin 3 → ℝ) :
    systemRow sgn a bmat 14 =
      let e₁ := sgn * (2 * bmat 0 0 - bmat 0 1 - bmat 0 2)
      let e₂ := sgn * (2 * bmat 1 0 - bmat 1 1 - bmat 1 2)
      let e₃ := sgn * (2 * bmat 2 0 - bmat 2 1 - bmat 2 2)
      ![e₁, e₃, -e₂, e₂, -e₃, -e₁, 0, a 2 - a 4, 0, 0, a 5 - a 1, 0, 0, a 0 - a 3, 0] :=
  rfl

/-- The $15 \times 15$ coefficient matrix $A$ of the trace-eliminated linear tensor system
parameterized by signature sign `sgn`, scalar coefficients `a`, and pseudo-scalar coefficients
`bmat`. -/
def systemMatrix (sgn : ℝ) (a : Fin 6 → ℝ) (bmat : Fin 3 → Fin 3 → ℝ) :
    Matrix (Fin 15) (Fin 15) ℝ :=
  Matrix.of (systemRow sgn a bmat)

/-- Unfolding identity for `systemMatrix` in terms of `systemRow`. -/
theorem systemMatrix_def (sgn : ℝ) (a : Fin 6 → ℝ) (bmat : Fin 3 → Fin 3 → ℝ) :
    systemMatrix sgn a bmat = Matrix.of (systemRow sgn a bmat) :=
  rfl

@[simp, grind =]
theorem systemMatrix_apply (sgn : ℝ) (a : Fin 6 → ℝ) (bmat : Fin 3 → Fin 3 → ℝ)
    (i j : Fin 15) :
    systemMatrix sgn a bmat i j = systemRow sgn a bmat i j :=
  rfl

/-- The $4 \times 4$ diagonal parity matrix $\mathrm{diag}(1, 1, 1, -1)$ acting on trace vectors
$(N^{(1)}, N^{(2)}, N^{(3)}, M)$ by negating the pseudo-trace component. -/
def signDiag4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, 1, 1, -1]

/-- Unfolding identity for `signDiag4` as a diagonal matrix. -/
theorem signDiag4_def : signDiag4 = Matrix.diagonal ![1, 1, 1, -1] :=
  rfl

@[simp, grind =]
theorem signDiag4_apply (i j : Fin 4) :
    signDiag4 i j = Matrix.diagonal ![1, 1, 1, -1] i j :=
  rfl

/-- The $15 \times 15$ diagonal parity matrix $\mathrm{diag}(1^6, (-1)^9)$ acting on the
$15$-component system vector $(N_{\text{perm}}, M^{(1)}, M^{(2)}, M^{(3)})$ by negating the nine
parity-odd components. -/
def signDiag15 : Matrix (Fin 15) (Fin 15) ℝ :=
  Matrix.diagonal (fun i : Fin 15 ↦ if (i : ℕ) < 6 then 1 else -1)

/-- Unfolding identity for `signDiag15` as a diagonal matrix. -/
theorem signDiag15_def :
    signDiag15 = Matrix.diagonal (fun i : Fin 15 ↦ if (i : ℕ) < 6 then 1 else -1) :=
  rfl

@[simp, grind =]
theorem signDiag15_apply (i j : Fin 15) :
    signDiag15 i j = Matrix.diagonal (fun k : Fin 15 ↦ if (k : ℕ) < 6 then 1 else -1) i j :=
  rfl

/-- Squaring `signDiag4` yields the $4 \times 4$ identity matrix. -/
theorem signDiag4_mul_self : signDiag4 * signDiag4 = 1 := by
  rw [signDiag4_def, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> norm_num

/-- `signDiag4` is self-inverse. -/
@[simp]
theorem signDiag4_inv : signDiag4⁻¹ = signDiag4 :=
  Matrix.inv_eq_left_inv signDiag4_mul_self

/-- The determinant of `signDiag4` equals `-1`. -/
theorem det_signDiag4 : signDiag4.det = -1 := by
  rw [signDiag4_def, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

/-- Squaring `signDiag15` yields the $15 \times 15$ identity matrix. -/
theorem signDiag15_mul_self : signDiag15 * signDiag15 = 1 := by
  rw [signDiag15_def, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  by_cases hi : (i : ℕ) < 6 <;> simp [hi]

/-- `signDiag15` is self-inverse. -/
@[simp]
theorem signDiag15_inv : signDiag15⁻¹ = signDiag15 :=
  Matrix.inv_eq_left_inv signDiag15_mul_self

/-- The determinant of `signDiag15` equals `-1`. -/
theorem det_signDiag15 : signDiag15.det = -1 := by
  rw [signDiag15_def, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]

/-- Negating the pseudo-scalar parameters `(bmat, b, c)` conjugates `traceMatrix` by
`signDiag4`. -/
theorem traceMatrix_neg_pseudoScalars (sgn : ℝ) (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) :
    traceMatrix sgn a a₇ a₈ a₉ (-bmat) (-b) (-c) =
      signDiag4 * traceMatrix sgn a a₇ a₈ a₉ bmat b c * signDiag4 := by
  ext i j
  rw [signDiag4_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The determinant of `traceMatrix` is invariant under negating the pseudo-scalar parameters
`(bmat, b, c)`. -/
theorem det_traceMatrix_neg_pseudoScalars (sgn : ℝ) (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) :
    (traceMatrix sgn a a₇ a₈ a₉ (-bmat) (-b) (-c)).det =
      (traceMatrix sgn a a₇ a₈ a₉ bmat b c).det := by
  rw [traceMatrix_neg_pseudoScalars, Matrix.det_mul, Matrix.det_mul, det_signDiag4]
  ring

/-- The inverse of `traceMatrix` conjugates by `signDiag4` under negating the pseudo-scalar
parameters `(bmat, b, c)`. -/
theorem inv_traceMatrix_neg_pseudoScalars (sgn : ℝ) (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) :
    (traceMatrix sgn a a₇ a₈ a₉ (-bmat) (-b) (-c))⁻¹ =
      signDiag4 * (traceMatrix sgn a a₇ a₈ a₉ bmat b c)⁻¹ * signDiag4 := by
  rw [traceMatrix_neg_pseudoScalars, Matrix.mul_inv_rev, Matrix.mul_inv_rev, signDiag4_inv,
    Matrix.mul_assoc]

/-- Negating the pseudo-scalar parameters `bmat` conjugates `systemMatrix` by `signDiag15`. -/
theorem systemMatrix_neg_pseudoScalars (sgn : ℝ) (a : Fin 6 → ℝ) (bmat : Fin 3 → Fin 3 → ℝ) :
    systemMatrix sgn a (-bmat) = signDiag15 * systemMatrix sgn a bmat * signDiag15 := by
  ext i j
  rw [signDiag15_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The determinant of `systemMatrix` is invariant under negating the pseudo-scalar parameters
`bmat`. -/
theorem det_systemMatrix_neg_pseudoScalars (sgn : ℝ) (a : Fin 6 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) :
    (systemMatrix sgn a (-bmat)).det = (systemMatrix sgn a bmat).det := by
  rw [systemMatrix_neg_pseudoScalars, Matrix.det_mul, Matrix.det_mul, det_signDiag15]
  ring

/-- The inverse of `systemMatrix` conjugates by `signDiag15` under negating the pseudo-scalar
parameters `bmat`. -/
theorem inv_systemMatrix_neg_pseudoScalars (sgn : ℝ) (a : Fin 6 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) :
    (systemMatrix sgn a (-bmat))⁻¹ = signDiag15 * (systemMatrix sgn a bmat)⁻¹ * signDiag15 := by
  rw [systemMatrix_neg_pseudoScalars, Matrix.mul_inv_rev, Matrix.mul_inv_rev, signDiag15_inv,
    Matrix.mul_assoc]

private lemma rat_map_left_inv {n : ℕ} {Q M : Matrix (Fin n) (Fin n) ℚ} (h : Q * M = 1) :
    Q.map ((↑) : ℚ → ℝ) * M.map ((↑) : ℚ → ℝ) = 1 := by
  have hmul := congrArg (fun X ↦ X.map ((↑) : ℚ → ℝ)) h
  change (Q * M).map (Rat.castHom ℝ) = (1 : Matrix (Fin n) (Fin n) ℚ).map (Rat.castHom ℝ) at hmul
  rw [Matrix.map_mul, Matrix.map_one (Rat.castHom ℝ) (map_zero _) (map_one _)] at hmul
  exact hmul

/-- If a rational matrix `M` has a rational left inverse `Q`, then the real cast of `M` has
nonzero determinant. -/
theorem det_ne_zero_of_rat_left_inv {n : ℕ} {Q M : Matrix (Fin n) (Fin n) ℚ} (h : Q * M = 1) :
    (M.map ((↑) : ℚ → ℝ)).det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (rat_map_left_inv h)

/-- If a rational matrix `M` has a rational left inverse `Q`, then the inverse of the real cast of
`M` equals the real cast of `Q`. -/
theorem inv_of_rat_left_inv {n : ℕ} {Q M : Matrix (Fin n) (Fin n) ℚ} (h : Q * M = 1) :
    (M.map ((↑) : ℚ → ℝ))⁻¹ = Q.map (↑) :=
  Matrix.inv_eq_left_inv (rat_map_left_inv h)

end Papers.arxiv_2112_07975
