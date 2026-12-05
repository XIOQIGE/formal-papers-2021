module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Marquette, C. Quesne, "Algebraic
   construction of associated functions of nondiagonalizable models with anharmonic oscillator
   complex interaction", arXiv:2111.01617 (v3), https://arxiv.org/abs/2111.01617. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01617.QuarticLowLevels

/-!
# Quartic Anharmonic Oscillator: Fifth Excited State Definitions and Jordan Chains (Section 8.2)

This module defines the `n = 5` quartic eigenfunction `Ψ_{5,0}`, the repaired associated
functions `Ψ_{5,1}, …, Ψ_{5,5}` (Section 8.2, Eqs. (66)–(70) of `arXiv:2111.01617v3`), and
their literal printed versions from `main.tex:628, 640, 657–685`, and proves `P₂T` invariance and
the Jordan-chain relations `(H - E₅) Ψ_{5,m+1} = Ψ_{5,m}`.

## Main declarations

- `quarticPsi50`, `quarticPsi51`, `quarticPsi52`, `quarticPsi53`, `quarticPsi54`, `quarticPsi55`,
  `quarticPsi5`: repaired fifth-level eigenfunction and associated functions.
- `quarticPsi52Printed`, `quarticPsi54Printed`, `quarticPsi55Printed`: literal printed states
  from `main.tex:625–685`.
- `hamiltonianOp_sub_energyLevel_quarticPsi5`: unified Jordan-chain equation for `n = 5`.
- `p2TOp_quarticPsi5`: `P₂T` invariance of `quarticPsi5` for real parameters.

## Source correspondence

- `main.tex`, Section 8.2 (Appendix, `main.tex:619–686`, Eqs. (66)–(70)).

## Formalization Notes

- Section 8.2 Eq. (67) `Ψ_{5,2}` (`main.tex:628`): prints `(3ω - 2b)` instead of `(3ω - 2b²)` in
  `(A⁺)⁷`.
- Section 8.2 Eq. (69) `Ψ_{5,4}` (`main.tex:640`): prints `1368 b⁴ ω² + 192 b⁶ ω` instead of
  `396 b⁴ ω² + 48 b⁶ ω` in `(A⁺)⁵`.
- Section 8.2 Eq. (70) `Ψ_{5,5}` (`main.tex:657–685`): prints `b⁴` instead of `b⁸` in
  `(A⁺)⁴ B⁺`, `8 b⁴` instead of `4 b⁴` in `(A⁺)⁸ B⁺`, and shifted polynomials in `(A⁺)⁵`,
  `(A⁺)⁴ B⁺`, `(A⁺)⁷`.
-/

public section

namespace Papers.arxiv_2111_01617

open Complex Polynomial MeasureTheory
open scoped ComplexConjugate Topology Real

/-! ### Explicit `n = 5` states (Section 8.2, Eqs. (66)–(70)) -/

/-- Fifth excited eigenfunction `Ψ_{5,0} = c \bar z⁵ Ψ₀` of the quartic oscillator. -/
noncomputable def quarticPsi50 (a b ω c : ℂ) : SmoothPlane := psiEig a (quarticF b ω) c 5

/-- Associated function `Ψ_{5,1}` of the quartic oscillator (Section 8.2, Eq. (66)). -/
noncomputable def quarticPsi51 (a b ω c : ℂ) : SmoothPlane :=
  (c / (256 * a ^ 5 * b)) •
    (-((3 * ω - b ^ 2) / (a * b)) • quarticWord a b ω 5 0 -
      quarticWord a b ω 4 1 + ((3 * ω) / (4 * a ^ 3)) • quarticWord a b ω 7 0)

/-- Repaired associated function `Ψ_{5,2}` of the quartic oscillator (Section 8.2, Eq. (67) with
`3ω - 2b` repaired to `3ω - 2b²` in `(A⁺)⁷`). -/
noncomputable def quarticPsi52 (a b ω c : ℂ) : SmoothPlane :=
  (c / (256 * a ^ 5 * b)) •
    (((9 * ω ^ 2 + 18 * b ^ 2 * ω - 4 * b ^ 4) / (64 * a ^ 2 * b ^ 3)) •
        quarticWord a b ω 5 0 -
      ((3 * ω - 2 * b ^ 2) / (16 * a * b ^ 2)) • quarticWord a b ω 4 1 -
      (1 / (16 * b)) • quarticWord a b ω 3 2 +
      ((3 * ω * (3 * ω - 2 * b ^ 2)) / (64 * a ^ 4 * b ^ 2)) • quarticWord a b ω 7 0 +
      ((3 * ω) / (32 * a ^ 3 * b)) • quarticWord a b ω 6 1 -
      ((9 * ω ^ 2) / (256 * a ^ 6 * b)) • quarticWord a b ω 9 0)

/-- Literally printed `Ψ_{5,2}` (`main.tex:625–629`, with `3ω - 2b` in `(A⁺)⁷`). -/
noncomputable def quarticPsi52Printed (a b ω c : ℂ) : SmoothPlane :=
  (c / (256 * a ^ 5 * b)) •
    (((9 * ω ^ 2 + 18 * b ^ 2 * ω - 4 * b ^ 4) / (64 * a ^ 2 * b ^ 3)) •
        quarticWord a b ω 5 0 -
      ((3 * ω - 2 * b ^ 2) / (16 * a * b ^ 2)) • quarticWord a b ω 4 1 -
      (1 / (16 * b)) • quarticWord a b ω 3 2 +
      ((3 * ω * (3 * ω - 2 * b)) / (64 * a ^ 4 * b ^ 2)) • quarticWord a b ω 7 0 +
      ((3 * ω) / (32 * a ^ 3 * b)) • quarticWord a b ω 6 1 -
      ((9 * ω ^ 2) / (256 * a ^ 6 * b)) • quarticWord a b ω 9 0)

/-- Associated function `Ψ_{5,3}` of the quartic oscillator (Section 8.2, Eq. (68)). -/
noncomputable def quarticPsi53 (a b ω c : ℂ) : SmoothPlane :=
  (c / (256 * a ^ 5 * b)) •
    (-(ω / (64 * a * b ^ 2)) • quarticWord a b ω 3 0 -
      ((81 * ω ^ 3 + 27 * b ^ 2 * ω ^ 2 + 18 * b ^ 4 * ω - 4 * b ^ 6) /
        (1536 * a ^ 3 * b ^ 5)) • quarticWord a b ω 5 0 +
      ((9 * ω ^ 2 + 6 * b ^ 2 * ω - 4 * b ^ 4) / (512 * a ^ 2 * b ^ 4)) •
        quarticWord a b ω 4 1 +
      (1 / (128 * a * b)) • quarticWord a b ω 3 2 -
      (1 / (384 * b ^ 2)) • quarticWord a b ω 2 3 -
      ((3 * ω * (9 * ω ^ 2 + 6 * b ^ 2 * ω - 4 * b ^ 4)) / (2048 * a ^ 5 * b ^ 4)) •
        quarticWord a b ω 7 0 -
      ((3 * ω) / (256 * a ^ 4 * b)) • quarticWord a b ω 6 1 +
      ((3 * ω) / (512 * a ^ 3 * b ^ 2)) • quarticWord a b ω 5 2 +
      ((9 * ω ^ 2) / (2048 * a ^ 7 * b)) • quarticWord a b ω 9 0 -
      ((9 * ω ^ 2) / (2048 * a ^ 6 * b ^ 2)) • quarticWord a b ω 8 1 +
      ((9 * ω ^ 3) / (8192 * a ^ 9 * b ^ 2)) • quarticWord a b ω 11 0)

/-- Repaired associated function `Ψ_{5,4}` (Section 8.2, Eq. (69) with `1368 b⁴ ω² + 192 b⁶ ω`
repaired to `396 b⁴ ω² + 48 b⁶ ω`). -/
noncomputable def quarticPsi54 (a b ω c : ℂ) : SmoothPlane :=
  (c / (256 * a ^ 5 * b)) •
    (((ω * (3 * ω + 2 * b ^ 2)) / (1024 * a ^ 2 * b ^ 4)) • quarticWord a b ω 3 0 -
      (ω / (512 * a * b ^ 3)) • quarticWord a b ω 2 1 +
      ((4131 * ω ^ 4 + 972 * b ^ 2 * ω ^ 3 + 396 * b ^ 4 * ω ^ 2 + 48 * b ^ 6 * ω -
        16 * b ^ 8) / (196608 * a ^ 4 * b ^ 7)) • quarticWord a b ω 5 0 -
      ((81 * ω ^ 3 - 8 * b ^ 6) / (24576 * a ^ 3 * b ^ 6)) • quarticWord a b ω 4 1 -
      ((9 * ω ^ 2 + 6 * b ^ 2 * ω + 4 * b ^ 4) / (8192 * a ^ 2 * b ^ 5)) •
        quarticWord a b ω 3 2 +
      ((3 * ω + 2 * b ^ 2) / (6144 * a * b ^ 4)) • quarticWord a b ω 2 3 -
      (1 / (12288 * b ^ 3)) • quarticWord a b ω 1 4 +
      ((ω * (81 * ω ^ 3 - 8 * b ^ 6)) / (32768 * a ^ 6 * b ^ 6)) • quarticWord a b ω 7 0 +
      ((3 * ω * (9 * ω ^ 2 + 6 * b ^ 2 * ω + 4 * b ^ 4)) / (16384 * a ^ 5 * b ^ 5)) •
        quarticWord a b ω 6 1 -
      ((3 * ω * (3 * ω + 2 * b ^ 2)) / (8192 * a ^ 4 * b ^ 4)) • quarticWord a b ω 5 2 +
      (ω / (4096 * a ^ 3 * b ^ 3)) • quarticWord a b ω 4 3 -
      ((9 * ω ^ 2 * (9 * ω ^ 2 + 6 * b ^ 2 * ω + 4 * b ^ 4)) / (131072 * a ^ 8 * b ^ 5)) •
        quarticWord a b ω 9 0 +
      ((9 * ω ^ 2 * (3 * ω + 2 * b ^ 2)) / (32768 * a ^ 7 * b ^ 4)) • quarticWord a b ω 8 1 -
      ((9 * ω ^ 2) / (32768 * a ^ 6 * b ^ 3)) • quarticWord a b ω 7 2 -
      ((9 * ω ^ 3 * (3 * ω + 2 * b ^ 2)) / (131072 * a ^ 10 * b ^ 4)) •
        quarticWord a b ω 11 0 +
      ((9 * ω ^ 3) / (65536 * a ^ 9 * b ^ 3)) • quarticWord a b ω 10 1 -
      ((27 * ω ^ 4) / (1048576 * a ^ 12 * b ^ 3)) • quarticWord a b ω 13 0)

/-- Literally printed `Ψ_{5,4}` (`main.tex:638–654`, with `1368 b⁴ ω² + 192 b⁶ ω`). -/
noncomputable def quarticPsi54Printed (a b ω c : ℂ) : SmoothPlane :=
  (c / (256 * a ^ 5 * b)) •
    (((ω * (3 * ω + 2 * b ^ 2)) / (1024 * a ^ 2 * b ^ 4)) • quarticWord a b ω 3 0 -
      (ω / (512 * a * b ^ 3)) • quarticWord a b ω 2 1 +
      ((4131 * ω ^ 4 + 972 * b ^ 2 * ω ^ 3 + 1368 * b ^ 4 * ω ^ 2 + 192 * b ^ 6 * ω -
        16 * b ^ 8) / (196608 * a ^ 4 * b ^ 7)) • quarticWord a b ω 5 0 -
      ((81 * ω ^ 3 - 8 * b ^ 6) / (24576 * a ^ 3 * b ^ 6)) • quarticWord a b ω 4 1 -
      ((9 * ω ^ 2 + 6 * b ^ 2 * ω + 4 * b ^ 4) / (8192 * a ^ 2 * b ^ 5)) •
        quarticWord a b ω 3 2 +
      ((3 * ω + 2 * b ^ 2) / (6144 * a * b ^ 4)) • quarticWord a b ω 2 3 -
      (1 / (12288 * b ^ 3)) • quarticWord a b ω 1 4 +
      ((ω * (81 * ω ^ 3 - 8 * b ^ 6)) / (32768 * a ^ 6 * b ^ 6)) • quarticWord a b ω 7 0 +
      ((3 * ω * (9 * ω ^ 2 + 6 * b ^ 2 * ω + 4 * b ^ 4)) / (16384 * a ^ 5 * b ^ 5)) •
        quarticWord a b ω 6 1 -
      ((3 * ω * (3 * ω + 2 * b ^ 2)) / (8192 * a ^ 4 * b ^ 4)) • quarticWord a b ω 5 2 +
      (ω / (4096 * a ^ 3 * b ^ 3)) • quarticWord a b ω 4 3 -
      ((9 * ω ^ 2 * (9 * ω ^ 2 + 6 * b ^ 2 * ω + 4 * b ^ 4)) / (131072 * a ^ 8 * b ^ 5)) •
        quarticWord a b ω 9 0 +
      ((9 * ω ^ 2 * (3 * ω + 2 * b ^ 2)) / (32768 * a ^ 7 * b ^ 4)) • quarticWord a b ω 8 1 -
      ((9 * ω ^ 2) / (32768 * a ^ 6 * b ^ 3)) • quarticWord a b ω 7 2 -
      ((9 * ω ^ 3 * (3 * ω + 2 * b ^ 2)) / (131072 * a ^ 10 * b ^ 4)) •
        quarticWord a b ω 11 0 +
      ((9 * ω ^ 3) / (65536 * a ^ 9 * b ^ 3)) • quarticWord a b ω 10 1 -
      ((27 * ω ^ 4) / (1048576 * a ^ 12 * b ^ 3)) • quarticWord a b ω 13 0)

/-- Repaired associated function `Ψ_{5,5}` of the quartic oscillator (Section 8.2, Eq. (70)
with repaired `(5,0)`, `(4,1)`, `(7,0)`, and `(8,1)` terms). -/
noncomputable def quarticPsi55 (a b ω c : ℂ) : SmoothPlane :=
  (c / (256 * a ^ 5 * b)) •
    (-((ω * (45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4)) / (32768 * a ^ 3 * b ^ 6)) •
        quarticWord a b ω 3 0 +
      ((ω * (3 * ω + b ^ 2)) / (4096 * a ^ 2 * b ^ 5)) • quarticWord a b ω 2 1 -
      (ω / (8192 * a * b ^ 4)) • quarticWord a b ω 1 2 -
      ((69255 * ω ^ 5 + 10935 * b ^ 2 * ω ^ 4 + 4320 * b ^ 4 * ω ^ 3 + 1260 * b ^ 6 * ω ^ 2 -
        16 * b ^ 10) / (7864320 * a ^ 5 * b ^ 9)) • quarticWord a b ω 5 0 +
      ((243 * ω ^ 4 - 972 * b ^ 2 * ω ^ 3 - 36 * b ^ 4 * ω ^ 2 - 48 * b ^ 6 * ω -
        16 * b ^ 8) / (1572864 * a ^ 4 * b ^ 8)) • quarticWord a b ω 4 1 +
      ((162 * ω ^ 3 + 81 * b ^ 2 * ω ^ 2 + 18 * b ^ 4 * ω + 4 * b ^ 6) /
        (196608 * a ^ 3 * b ^ 7)) • quarticWord a b ω 3 2 -
      ((45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4) / (196608 * a ^ 2 * b ^ 6)) •
        quarticWord a b ω 2 3 +
      ((3 * ω + b ^ 2) / (98304 * a * b ^ 5)) • quarticWord a b ω 1 4 -
      (1 / (491520 * b ^ 4)) • quarticWord a b ω 0 5 -
      ((ω * (243 * ω ^ 4 - 972 * b ^ 2 * ω ^ 3 - 180 * b ^ 4 * ω ^ 2 - 48 * b ^ 6 * ω -
        16 * b ^ 8)) / (2097152 * a ^ 7 * b ^ 8)) • quarticWord a b ω 7 0 -
      ((ω * (162 * ω ^ 3 + 81 * b ^ 2 * ω ^ 2 + 18 * b ^ 4 * ω + 4 * b ^ 6)) /
        (131072 * a ^ 6 * b ^ 7)) • quarticWord a b ω 6 1 +
      ((3 * ω * (45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4)) / (262144 * a ^ 5 * b ^ 6)) •
        quarticWord a b ω 5 2 -
      ((ω * (3 * ω + b ^ 2)) / (32768 * a ^ 4 * b ^ 5)) • quarticWord a b ω 4 3 +
      (ω / (131072 * a ^ 3 * b ^ 4)) • quarticWord a b ω 3 4 +
      ((3 * ω ^ 2 * (162 * ω ^ 3 + 81 * b ^ 2 * ω ^ 2 + 18 * b ^ 4 * ω + 4 * b ^ 6)) /
        (1048576 * a ^ 9 * b ^ 7)) • quarticWord a b ω 9 0 -
      ((9 * ω ^ 2 * (45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4)) / (1048576 * a ^ 8 * b ^ 6)) •
        quarticWord a b ω 8 1 +
      ((9 * ω ^ 2 * (3 * ω + b ^ 2)) / (262144 * a ^ 7 * b ^ 5)) • quarticWord a b ω 7 2 -
      ((3 * ω ^ 2) / (262144 * a ^ 6 * b ^ 4)) • quarticWord a b ω 6 3 +
      ((9 * ω ^ 3 * (45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4)) / (4194304 * a ^ 11 * b ^ 6)) •
        quarticWord a b ω 11 0 -
      ((9 * ω ^ 3 * (3 * ω + b ^ 2)) / (524288 * a ^ 10 * b ^ 5)) • quarticWord a b ω 10 1 +
      ((9 * ω ^ 3) / (1048576 * a ^ 9 * b ^ 4)) • quarticWord a b ω 9 2 +
      ((27 * ω ^ 4 * (3 * ω + b ^ 2)) / (8388608 * a ^ 13 * b ^ 5)) • quarticWord a b ω 13 0 -
      ((27 * ω ^ 4) / (8388608 * a ^ 12 * b ^ 4)) • quarticWord a b ω 12 1 +
      ((81 * ω ^ 5) / (167772160 * a ^ 15 * b ^ 4)) • quarticWord a b ω 15 0)

/-- Literally printed `Ψ_{5,5}` (`main.tex:657–685`). -/
noncomputable def quarticPsi55Printed (a b ω c : ℂ) : SmoothPlane :=
  (c / (256 * a ^ 5 * b)) •
    (-((ω * (45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4)) / (32768 * a ^ 3 * b ^ 6)) •
        quarticWord a b ω 3 0 +
      ((ω * (3 * ω + b ^ 2)) / (4096 * a ^ 2 * b ^ 5)) • quarticWord a b ω 2 1 -
      (ω / (8192 * a * b ^ 4)) • quarticWord a b ω 1 2 -
      ((69255 * ω ^ 5 + 10935 * b ^ 2 * ω ^ 4 - 12420 * b ^ 4 * ω ^ 3 + 4680 * b ^ 6 * ω ^ 2 +
        720 * b ^ 8 * ω - 16 * b ^ 10) / (7864320 * a ^ 5 * b ^ 9)) • quarticWord a b ω 5 0 +
      ((243 * ω ^ 4 - 972 * b ^ 2 * ω ^ 3 + 936 * b ^ 4 * ω ^ 2 + 96 * b ^ 6 * ω -
        16 * b ^ 8) / (1572864 * a ^ 4 * b ^ 4)) • quarticWord a b ω 4 1 +
      ((162 * ω ^ 3 + 81 * b ^ 2 * ω ^ 2 + 18 * b ^ 4 * ω + 4 * b ^ 6) /
        (196608 * a ^ 3 * b ^ 7)) • quarticWord a b ω 3 2 -
      ((45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4) / (196608 * a ^ 2 * b ^ 6)) •
        quarticWord a b ω 2 3 +
      ((3 * ω + b ^ 2) / (98304 * a * b ^ 5)) • quarticWord a b ω 1 4 -
      (1 / (491520 * b ^ 4)) • quarticWord a b ω 0 5 -
      ((ω * (243 * ω ^ 4 - 972 * b ^ 2 * ω ^ 3 + 792 * b ^ 4 * ω ^ 2 + 96 * b ^ 6 * ω -
        16 * b ^ 8)) / (2097152 * a ^ 7 * b ^ 8)) • quarticWord a b ω 7 0 -
      ((ω * (162 * ω ^ 3 + 81 * b ^ 2 * ω ^ 2 + 18 * b ^ 4 * ω + 4 * b ^ 6)) /
        (131072 * a ^ 6 * b ^ 7)) • quarticWord a b ω 6 1 +
      ((3 * ω * (45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4)) / (262144 * a ^ 5 * b ^ 6)) •
        quarticWord a b ω 5 2 -
      ((ω * (3 * ω + b ^ 2)) / (32768 * a ^ 4 * b ^ 5)) • quarticWord a b ω 4 3 +
      (ω / (131072 * a ^ 3 * b ^ 4)) • quarticWord a b ω 3 4 +
      ((3 * ω ^ 2 * (162 * ω ^ 3 + 81 * b ^ 2 * ω ^ 2 + 18 * b ^ 4 * ω + 4 * b ^ 6)) /
        (1048576 * a ^ 9 * b ^ 7)) • quarticWord a b ω 9 0 -
      ((9 * ω ^ 2 * (45 * ω ^ 2 + 18 * b ^ 2 * ω + 8 * b ^ 4)) / (1048576 * a ^ 8 * b ^ 6)) •
        quarticWord a b ω 8 1 +
      ((9 * ω ^ 2 * (3 * ω + b ^ 2)) / (262144 * a ^ 7 * b ^ 5)) • quarticWord a b ω 7 2 -
      ((3 * ω ^ 2) / (262144 * a ^ 6 * b ^ 4)) • quarticWord a b ω 6 3 +
      ((9 * ω ^ 3 * (45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4)) / (4194304 * a ^ 11 * b ^ 6)) •
        quarticWord a b ω 11 0 -
      ((9 * ω ^ 3 * (3 * ω + b ^ 2)) / (524288 * a ^ 10 * b ^ 5)) • quarticWord a b ω 10 1 +
      ((9 * ω ^ 3) / (1048576 * a ^ 9 * b ^ 4)) • quarticWord a b ω 9 2 +
      ((27 * ω ^ 4 * (3 * ω + b ^ 2)) / (8388608 * a ^ 13 * b ^ 5)) • quarticWord a b ω 13 0 -
      ((27 * ω ^ 4) / (8388608 * a ^ 12 * b ^ 4)) • quarticWord a b ω 12 1 +
      ((81 * ω ^ 5) / (167772160 * a ^ 15 * b ^ 4)) • quarticWord a b ω 15 0)

/-- Indexed fifth-level Jordan-basis state `Ψ_{5, m}` (`0 ≤ m ≤ 5`). -/
noncomputable def quarticPsi5 (a b ω c : ℂ) : ℕ → SmoothPlane
  | 0 => quarticPsi50 a b ω c
  | 1 => quarticPsi51 a b ω c
  | 2 => quarticPsi52 a b ω c
  | 3 => quarticPsi53 a b ω c
  | 4 => quarticPsi54 a b ω c
  | 5 => quarticPsi55 a b ω c
  | _ => 0

@[simp] lemma quarticPsi5_zero (a b ω c : ℂ) :
    quarticPsi5 a b ω c 0 = quarticPsi50 a b ω c := by rfl
@[simp] lemma quarticPsi5_one (a b ω c : ℂ) :
    quarticPsi5 a b ω c 1 = quarticPsi51 a b ω c := by rfl
@[simp] lemma quarticPsi5_two (a b ω c : ℂ) :
    quarticPsi5 a b ω c 2 = quarticPsi52 a b ω c := by rfl
@[simp] lemma quarticPsi5_three (a b ω c : ℂ) :
    quarticPsi5 a b ω c 3 = quarticPsi53 a b ω c := by rfl
@[simp] lemma quarticPsi5_four (a b ω c : ℂ) :
    quarticPsi5 a b ω c 4 = quarticPsi54 a b ω c := by rfl
@[simp] lemma quarticPsi5_five (a b ω c : ℂ) :
    quarticPsi5 a b ω c 5 = quarticPsi55 a b ω c := by rfl

lemma quarticPsi51_def (a b ω c : ℂ) :
    quarticPsi51 a b ω c =
      (c / (256 * a ^ 5 * b)) •
        (-((3 * ω - b ^ 2) / (a * b)) • quarticWord a b ω 5 0 -
          quarticWord a b ω 4 1 + ((3 * ω) / (4 * a ^ 3)) • quarticWord a b ω 7 0) := by rfl

lemma quarticPsi52_def (a b ω c : ℂ) :
    quarticPsi52 a b ω c =
      (c / (256 * a ^ 5 * b)) •
        (((9 * ω ^ 2 + 18 * b ^ 2 * ω - 4 * b ^ 4) / (64 * a ^ 2 * b ^ 3)) •
            quarticWord a b ω 5 0 -
          ((3 * ω - 2 * b ^ 2) / (16 * a * b ^ 2)) • quarticWord a b ω 4 1 -
          (1 / (16 * b)) • quarticWord a b ω 3 2 +
          ((3 * ω * (3 * ω - 2 * b ^ 2)) / (64 * a ^ 4 * b ^ 2)) • quarticWord a b ω 7 0 +
          ((3 * ω) / (32 * a ^ 3 * b)) • quarticWord a b ω 6 1 -
          ((9 * ω ^ 2) / (256 * a ^ 6 * b)) • quarticWord a b ω 9 0) := by rfl

lemma quarticPsi53_def (a b ω c : ℂ) :
    quarticPsi53 a b ω c =
      (c / (256 * a ^ 5 * b)) •
        (-(ω / (64 * a * b ^ 2)) • quarticWord a b ω 3 0 -
          ((81 * ω ^ 3 + 27 * b ^ 2 * ω ^ 2 + 18 * b ^ 4 * ω - 4 * b ^ 6) /
            (1536 * a ^ 3 * b ^ 5)) • quarticWord a b ω 5 0 +
          ((9 * ω ^ 2 + 6 * b ^ 2 * ω - 4 * b ^ 4) / (512 * a ^ 2 * b ^ 4)) •
            quarticWord a b ω 4 1 +
          (1 / (128 * a * b)) • quarticWord a b ω 3 2 -
          (1 / (384 * b ^ 2)) • quarticWord a b ω 2 3 -
          ((3 * ω * (9 * ω ^ 2 + 6 * b ^ 2 * ω - 4 * b ^ 4)) / (2048 * a ^ 5 * b ^ 4)) •
            quarticWord a b ω 7 0 -
          ((3 * ω) / (256 * a ^ 4 * b)) • quarticWord a b ω 6 1 +
          ((3 * ω) / (512 * a ^ 3 * b ^ 2)) • quarticWord a b ω 5 2 +
          ((9 * ω ^ 2) / (2048 * a ^ 7 * b)) • quarticWord a b ω 9 0 -
          ((9 * ω ^ 2) / (2048 * a ^ 6 * b ^ 2)) • quarticWord a b ω 8 1 +
          ((9 * ω ^ 3) / (8192 * a ^ 9 * b ^ 2)) • quarticWord a b ω 11 0) := by rfl

lemma quarticPsi54_def (a b ω c : ℂ) :
    quarticPsi54 a b ω c =
      (c / (256 * a ^ 5 * b)) •
        (((ω * (3 * ω + 2 * b ^ 2)) / (1024 * a ^ 2 * b ^ 4)) • quarticWord a b ω 3 0 -
          (ω / (512 * a * b ^ 3)) • quarticWord a b ω 2 1 +
          ((4131 * ω ^ 4 + 972 * b ^ 2 * ω ^ 3 + 396 * b ^ 4 * ω ^ 2 + 48 * b ^ 6 * ω -
            16 * b ^ 8) / (196608 * a ^ 4 * b ^ 7)) • quarticWord a b ω 5 0 -
          ((81 * ω ^ 3 - 8 * b ^ 6) / (24576 * a ^ 3 * b ^ 6)) • quarticWord a b ω 4 1 -
          ((9 * ω ^ 2 + 6 * b ^ 2 * ω + 4 * b ^ 4) / (8192 * a ^ 2 * b ^ 5)) •
            quarticWord a b ω 3 2 +
          ((3 * ω + 2 * b ^ 2) / (6144 * a * b ^ 4)) • quarticWord a b ω 2 3 -
          (1 / (12288 * b ^ 3)) • quarticWord a b ω 1 4 +
          ((ω * (81 * ω ^ 3 - 8 * b ^ 6)) / (32768 * a ^ 6 * b ^ 6)) • quarticWord a b ω 7 0 +
          ((3 * ω * (9 * ω ^ 2 + 6 * b ^ 2 * ω + 4 * b ^ 4)) / (16384 * a ^ 5 * b ^ 5)) •
            quarticWord a b ω 6 1 -
          ((3 * ω * (3 * ω + 2 * b ^ 2)) / (8192 * a ^ 4 * b ^ 4)) • quarticWord a b ω 5 2 +
          (ω / (4096 * a ^ 3 * b ^ 3)) • quarticWord a b ω 4 3 -
          ((9 * ω ^ 2 * (9 * ω ^ 2 + 6 * b ^ 2 * ω + 4 * b ^ 4)) / (131072 * a ^ 8 * b ^ 5)) •
            quarticWord a b ω 9 0 +
          ((9 * ω ^ 2 * (3 * ω + 2 * b ^ 2)) / (32768 * a ^ 7 * b ^ 4)) • quarticWord a b ω 8 1 -
          ((9 * ω ^ 2) / (32768 * a ^ 6 * b ^ 3)) • quarticWord a b ω 7 2 -
          ((9 * ω ^ 3 * (3 * ω + 2 * b ^ 2)) / (131072 * a ^ 10 * b ^ 4)) •
            quarticWord a b ω 11 0 +
          ((9 * ω ^ 3) / (65536 * a ^ 9 * b ^ 3)) • quarticWord a b ω 10 1 -
          ((27 * ω ^ 4) / (1048576 * a ^ 12 * b ^ 3)) • quarticWord a b ω 13 0) := by rfl

lemma quarticPsi55_def (a b ω c : ℂ) :
    quarticPsi55 a b ω c =
      (c / (256 * a ^ 5 * b)) •
        (-((ω * (45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4)) / (32768 * a ^ 3 * b ^ 6)) •
            quarticWord a b ω 3 0 +
          ((ω * (3 * ω + b ^ 2)) / (4096 * a ^ 2 * b ^ 5)) • quarticWord a b ω 2 1 -
          (ω / (8192 * a * b ^ 4)) • quarticWord a b ω 1 2 -
          ((69255 * ω ^ 5 + 10935 * b ^ 2 * ω ^ 4 + 4320 * b ^ 4 * ω ^ 3 + 1260 * b ^ 6 * ω ^ 2 -
            16 * b ^ 10) / (7864320 * a ^ 5 * b ^ 9)) • quarticWord a b ω 5 0 +
          ((243 * ω ^ 4 - 972 * b ^ 2 * ω ^ 3 - 36 * b ^ 4 * ω ^ 2 - 48 * b ^ 6 * ω -
            16 * b ^ 8) / (1572864 * a ^ 4 * b ^ 8)) • quarticWord a b ω 4 1 +
          ((162 * ω ^ 3 + 81 * b ^ 2 * ω ^ 2 + 18 * b ^ 4 * ω + 4 * b ^ 6) /
            (196608 * a ^ 3 * b ^ 7)) • quarticWord a b ω 3 2 -
          ((45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4) / (196608 * a ^ 2 * b ^ 6)) •
            quarticWord a b ω 2 3 +
          ((3 * ω + b ^ 2) / (98304 * a * b ^ 5)) • quarticWord a b ω 1 4 -
          (1 / (491520 * b ^ 4)) • quarticWord a b ω 0 5 -
          ((ω * (243 * ω ^ 4 - 972 * b ^ 2 * ω ^ 3 - 180 * b ^ 4 * ω ^ 2 - 48 * b ^ 6 * ω -
            16 * b ^ 8)) / (2097152 * a ^ 7 * b ^ 8)) • quarticWord a b ω 7 0 -
          ((ω * (162 * ω ^ 3 + 81 * b ^ 2 * ω ^ 2 + 18 * b ^ 4 * ω + 4 * b ^ 6)) /
            (131072 * a ^ 6 * b ^ 7)) • quarticWord a b ω 6 1 +
          ((3 * ω * (45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4)) / (262144 * a ^ 5 * b ^ 6)) •
            quarticWord a b ω 5 2 -
          ((ω * (3 * ω + b ^ 2)) / (32768 * a ^ 4 * b ^ 5)) • quarticWord a b ω 4 3 +
          (ω / (131072 * a ^ 3 * b ^ 4)) • quarticWord a b ω 3 4 +
          ((3 * ω ^ 2 * (162 * ω ^ 3 + 81 * b ^ 2 * ω ^ 2 + 18 * b ^ 4 * ω + 4 * b ^ 6)) /
            (1048576 * a ^ 9 * b ^ 7)) • quarticWord a b ω 9 0 -
          ((9 * ω ^ 2 * (45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4)) / (1048576 * a ^ 8 * b ^ 6)) •
            quarticWord a b ω 8 1 +
          ((9 * ω ^ 2 * (3 * ω + b ^ 2)) / (262144 * a ^ 7 * b ^ 5)) • quarticWord a b ω 7 2 -
          ((3 * ω ^ 2) / (262144 * a ^ 6 * b ^ 4)) • quarticWord a b ω 6 3 +
          ((9 * ω ^ 3 * (45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4)) / (4194304 * a ^ 11 * b ^ 6)) •
            quarticWord a b ω 11 0 -
          ((9 * ω ^ 3 * (3 * ω + b ^ 2)) / (524288 * a ^ 10 * b ^ 5)) • quarticWord a b ω 10 1 +
          ((9 * ω ^ 3) / (1048576 * a ^ 9 * b ^ 4)) • quarticWord a b ω 9 2 +
          ((27 * ω ^ 4 * (3 * ω + b ^ 2)) / (8388608 * a ^ 13 * b ^ 5)) • quarticWord a b ω 13 0 -
          ((27 * ω ^ 4) / (8388608 * a ^ 12 * b ^ 4)) • quarticWord a b ω 12 1 +
          ((81 * ω ^ 5) / (167772160 * a ^ 15 * b ^ 4)) • quarticWord a b ω 15 0) := by rfl

lemma quarticPsi50_eq_quarticWord {a : ℂ} (ha : a ≠ 0) (b ω c : ℂ) :
    quarticPsi50 a b ω c = (-c / (32 * a ^ 5)) • quarticWord a b ω 5 0 := by
  have ha2 : (-2 * a) ^ 5 ≠ 0 := pow_ne_zero 5 (mul_ne_zero (by norm_num) ha)
  ext z
  simp only [quarticPsi50, psiEig_apply, quarticWord_def, pow_zero, mul_one, apOp_pow_psiZero,
    SmoothPlane.coe_smul, SmoothPlane.coe_mul, SmoothPlane.coe_pow, zBarCoord_apply]
  field_simp [ha2]; ring

lemma isPolyGaussian_quarticPsi5 (a b ω c : ℂ) (m : ℕ) :
    IsPolyGaussian a (quarticF b ω) (quarticPsi5 a b ω c m) := by
  rcases m with _ | _ | _ | _ | _ | _ | m <;>
    dsimp [quarticPsi5, quarticPsi50, quarticPsi51, quarticPsi52, quarticPsi53,
      quarticPsi54, quarticPsi55] <;>
    repeat (first | apply isPolyGaussian_add | apply isPolyGaussian_sub |
      apply isPolyGaussian_smul | exact isPolyGaussian_psiEig _ _ _ _ |
      exact isPolyGaussian_quarticWord _ _ _ _ _ | exact isPolyGaussian_zero _ _)

lemma isPolyGaussian_quarticPsi52Printed (a b ω c : ℂ) :
    IsPolyGaussian a (quarticF b ω) (quarticPsi52Printed a b ω c) := by
  dsimp [quarticPsi52Printed]
  repeat (first | apply isPolyGaussian_add | apply isPolyGaussian_sub |
    apply isPolyGaussian_smul | exact isPolyGaussian_quarticWord _ _ _ _ _)

lemma isPolyGaussian_quarticPsi54Printed (a b ω c : ℂ) :
    IsPolyGaussian a (quarticF b ω) (quarticPsi54Printed a b ω c) := by
  dsimp [quarticPsi54Printed]
  repeat (first | apply isPolyGaussian_add | apply isPolyGaussian_sub |
    apply isPolyGaussian_smul | exact isPolyGaussian_quarticWord _ _ _ _ _)

lemma isPolyGaussian_quarticPsi55Printed (a b ω c : ℂ) :
    IsPolyGaussian a (quarticF b ω) (quarticPsi55Printed a b ω c) := by
  dsimp [quarticPsi55Printed]
  repeat (first | apply isPolyGaussian_add | apply isPolyGaussian_sub |
    apply isPolyGaussian_smul | exact isPolyGaussian_quarticWord _ _ _ _ _)

/-- Exact relation between printed `Ψ_{5,2}^{pr}` (`main.tex:628`) and repaired `Ψ_{5,2}`. -/
theorem quarticPsi52Printed_eq {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω c : ℂ) :
    quarticPsi52Printed a b ω c = quarticPsi52 a b ω c +
      ((3 * c * ω * (b ^ 2 - b)) / (8192 * a ^ 9 * b ^ 3)) • quarticWord a b ω 7 0 := by
  dsimp only [quarticPsi52Printed, quarticPsi52]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
  field_simp [ha, hb]; ring

/-- Exact relation between printed `Ψ_{5,4}^{pr}` (`main.tex:640`) and repaired `Ψ_{5,4}`. -/
theorem quarticPsi54Printed_eq {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω c : ℂ) :
    quarticPsi54Printed a b ω c = quarticPsi54 a b ω c -
      ((3 * ω * (27 * ω + 4 * b ^ 2)) / (131072 * a ^ 4 * b ^ 4)) • quarticPsi50 a b ω c := by
  rw [quarticPsi50_eq_quarticWord ha b ω c]
  dsimp only [quarticPsi54Printed, quarticPsi54]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
  field_simp [ha, hb]; ring

/-- Exact decomposition relating literally printed `Ψ_{5,5}^{pr}` (`main.tex:657–685`) to the
repaired `quarticPsi55`. -/
theorem quarticPsi55Printed_eq {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω c : ℂ) :
    quarticPsi55Printed a b ω c = quarticPsi55 a b ω c +
      (c / (256 * a ^ 5 * b)) •
        (((3 * ω * (3 * ω - b ^ 2) * (4 * b ^ 2 + 31 * ω)) / (131072 * a ^ 5 * b ^ 5)) •
            quarticWord a b ω 5 0 +
          ((-16 * b ^ 12 + 96 * b ^ 10 * ω + 936 * b ^ 8 * ω ^ 2 + 16 * b ^ 8 -
              972 * b ^ 6 * ω ^ 3 + 48 * b ^ 6 * ω + 243 * b ^ 4 * ω ^ 4 + 36 * b ^ 4 * ω ^ 2 +
              972 * b ^ 2 * ω ^ 3 - 243 * ω ^ 4) / (1572864 * a ^ 4 * b ^ 8)) •
            quarticWord a b ω 4 1 -
          ((9 * ω ^ 2 * (4 * b ^ 2 + 27 * ω)) / (524288 * a ^ 7 * b ^ 4)) •
            quarticWord a b ω 7 0 -
          ((9 * ω ^ 2) / (262144 * a ^ 8 * b ^ 2)) • quarticWord a b ω 8 1) := by
  have h50 : (69255 * ω ^ 5 + 10935 * b ^ 2 * ω ^ 4 - 12420 * b ^ 4 * ω ^ 3 +
      4680 * b ^ 6 * ω ^ 2 + 720 * b ^ 8 * ω - 16 * b ^ 10) / (7864320 * a ^ 5 * b ^ 9) =
      (69255 * ω ^ 5 + 10935 * b ^ 2 * ω ^ 4 + 4320 * b ^ 4 * ω ^ 3 + 1260 * b ^ 6 * ω ^ 2 -
        16 * b ^ 10) / (7864320 * a ^ 5 * b ^ 9) -
        (3 * ω * (3 * ω - b ^ 2) * (4 * b ^ 2 + 31 * ω)) / (131072 * a ^ 5 * b ^ 5) := by
    field_simp [ha, hb]; ring
  have h41 : (243 * ω ^ 4 - 972 * b ^ 2 * ω ^ 3 + 936 * b ^ 4 * ω ^ 2 + 96 * b ^ 6 * ω -
      16 * b ^ 8) / (1572864 * a ^ 4 * b ^ 4) =
      (243 * ω ^ 4 - 972 * b ^ 2 * ω ^ 3 - 36 * b ^ 4 * ω ^ 2 - 48 * b ^ 6 * ω -
        16 * b ^ 8) / (1572864 * a ^ 4 * b ^ 8) +
        (-16 * b ^ 12 + 96 * b ^ 10 * ω + 936 * b ^ 8 * ω ^ 2 + 16 * b ^ 8 -
          972 * b ^ 6 * ω ^ 3 + 48 * b ^ 6 * ω + 243 * b ^ 4 * ω ^ 4 + 36 * b ^ 4 * ω ^ 2 +
          972 * b ^ 2 * ω ^ 3 - 243 * ω ^ 4) / (1572864 * a ^ 4 * b ^ 8) := by
    field_simp [ha, hb]; ring
  have h70 : (ω * (243 * ω ^ 4 - 972 * b ^ 2 * ω ^ 3 + 792 * b ^ 4 * ω ^ 2 + 96 * b ^ 6 * ω -
      16 * b ^ 8)) / (2097152 * a ^ 7 * b ^ 8) =
      (ω * (243 * ω ^ 4 - 972 * b ^ 2 * ω ^ 3 - 180 * b ^ 4 * ω ^ 2 - 48 * b ^ 6 * ω -
        16 * b ^ 8)) / (2097152 * a ^ 7 * b ^ 8) +
        (9 * ω ^ 2 * (4 * b ^ 2 + 27 * ω)) / (524288 * a ^ 7 * b ^ 4) := by
    field_simp [ha, hb]; ring
  have h81 : (9 * ω ^ 2 * (45 * ω ^ 2 + 18 * b ^ 2 * ω + 8 * b ^ 4)) / (1048576 * a ^ 8 * b ^ 6) =
      (9 * ω ^ 2 * (45 * ω ^ 2 + 18 * b ^ 2 * ω + 4 * b ^ 4)) / (1048576 * a ^ 8 * b ^ 6) +
        (9 * ω ^ 2) / (262144 * a ^ 8 * b ^ 2) := by
    field_simp [ha, hb]; ring
  dsimp only [quarticPsi55Printed]
  rw [h50, h41, h70, h81]
  dsimp only [quarticPsi55]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]; ring

/-- `P₂T` invariance of `quarticPsi5 a b ω c m` when `a, b, ω, c ∈ ℝ`. -/
theorem p2TOp_quarticPsi5 {a b ω c : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hω : ω.im = 0)
    (hc : c.im = 0) (m : ℕ) : p2TOp (quarticPsi5 a b ω c m) = quarticPsi5 a b ω c m := by
  have hF := quarticF_coeff_im_zero hb hω
  rcases m with _ | _ | _ | _ | _ | _ | m
  · exact p2TOp_psiEig ha hF hc 5
  · simp only [quarticPsi5, quarticPsi51, p2TOp_add, p2TOp_sub, p2TOp_smul,
      p2TOp_quarticWord ha hb hω, map_sub, map_mul, map_div₀, map_pow, map_neg, map_ofNat,
      Complex.conj_eq_iff_im.mpr ha, Complex.conj_eq_iff_im.mpr hb,
      Complex.conj_eq_iff_im.mpr hω, Complex.conj_eq_iff_im.mpr hc]
  · simp only [quarticPsi5, quarticPsi52, p2TOp_add, p2TOp_sub, p2TOp_smul,
      p2TOp_quarticWord ha hb hω, map_add, map_sub, map_mul, map_div₀, map_pow,
      map_ofNat, map_one, Complex.conj_eq_iff_im.mpr ha, Complex.conj_eq_iff_im.mpr hb,
      Complex.conj_eq_iff_im.mpr hω, Complex.conj_eq_iff_im.mpr hc]
  · simp only [quarticPsi5, quarticPsi53, p2TOp_add, p2TOp_sub, p2TOp_smul,
      p2TOp_quarticWord ha hb hω, map_add, map_sub, map_mul, map_div₀, map_pow, map_neg,
      map_ofNat, map_one, Complex.conj_eq_iff_im.mpr ha, Complex.conj_eq_iff_im.mpr hb,
      Complex.conj_eq_iff_im.mpr hω, Complex.conj_eq_iff_im.mpr hc]
  · simp only [quarticPsi5, quarticPsi54, p2TOp_add, p2TOp_sub, p2TOp_smul,
      p2TOp_quarticWord ha hb hω, map_add, map_sub, map_mul, map_div₀, map_pow,
      map_ofNat, map_one, Complex.conj_eq_iff_im.mpr ha, Complex.conj_eq_iff_im.mpr hb,
      Complex.conj_eq_iff_im.mpr hω, Complex.conj_eq_iff_im.mpr hc]
  · simp only [quarticPsi5, quarticPsi55, p2TOp_add, p2TOp_sub, p2TOp_smul,
      p2TOp_quarticWord ha hb hω, map_add, map_sub, map_mul, map_div₀, map_pow, map_neg,
      map_ofNat, map_one, Complex.conj_eq_iff_im.mpr ha, Complex.conj_eq_iff_im.mpr hb,
      Complex.conj_eq_iff_im.mpr hω, Complex.conj_eq_iff_im.mpr hc]
  · simp only [quarticPsi5]; ext z; simp

theorem p2TOp_quarticPsi54Printed {a b ω c : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hω : ω.im = 0)
    (hc : c.im = 0) : p2TOp (quarticPsi54Printed a b ω c) = quarticPsi54Printed a b ω c := by
  simp only [quarticPsi54Printed, p2TOp_add, p2TOp_sub, p2TOp_smul, p2TOp_quarticWord ha hb hω,
    map_add, map_sub, map_mul, map_div₀, map_pow, map_ofNat, map_one,
    Complex.conj_eq_iff_im.mpr ha, Complex.conj_eq_iff_im.mpr hb,
    Complex.conj_eq_iff_im.mpr hω, Complex.conj_eq_iff_im.mpr hc]

/-- `P₂T` invariance of literally printed `Ψ_{5,2}^{pr}` when `a, b, ω, c ∈ ℝ`. -/
theorem p2TOp_quarticPsi52Printed {a b ω c : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hω : ω.im = 0)
    (hc : c.im = 0) : p2TOp (quarticPsi52Printed a b ω c) = quarticPsi52Printed a b ω c := by
  simp only [quarticPsi52Printed, p2TOp_add, p2TOp_sub, p2TOp_smul, p2TOp_quarticWord ha hb hω,
    map_add, map_sub, map_mul, map_div₀, map_pow, map_ofNat, map_one,
    Complex.conj_eq_iff_im.mpr ha, Complex.conj_eq_iff_im.mpr hb,
    Complex.conj_eq_iff_im.mpr hω, Complex.conj_eq_iff_im.mpr hc]

/-- `P₂T` invariance of literally printed `Ψ_{5,5}^{pr}` when `a, b, ω, c ∈ ℝ`. -/
theorem p2TOp_quarticPsi55Printed {a b ω c : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hω : ω.im = 0)
    (hc : c.im = 0) : p2TOp (quarticPsi55Printed a b ω c) = quarticPsi55Printed a b ω c := by
  simp only [quarticPsi55Printed, p2TOp_add, p2TOp_sub, p2TOp_smul, p2TOp_quarticWord ha hb hω,
    map_add, map_sub, map_mul, map_div₀, map_pow, map_neg, map_ofNat, map_one,
    Complex.conj_eq_iff_im.mpr ha, Complex.conj_eq_iff_im.mpr hb,
    Complex.conj_eq_iff_im.mpr hω, Complex.conj_eq_iff_im.mpr hc]

/-- Eigenvalue equation `H Ψ_{5,0} = E₅ Ψ_{5,0}`. -/
theorem hamiltonianOp_quarticPsi50 (a b ω c : ℂ) :
    hamiltonianOp a (quarticF b ω) (quarticPsi50 a b ω c) =
      energyLevel a 5 • quarticPsi50 a b ω c :=
  hamiltonianOp_psiEig _ _ _ _

private lemma hW5_sub_0 {a : ℂ} (ha : a ≠ 0) (b ω : ℂ) (n i : ℕ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a n • 1) (quarticWord a b ω i 0) =
      (4 * a * ((i : ℂ) - (n : ℂ))) • quarticWord a b ω i 0 := by
  rw [hamiltonianOp_sub_energyLevel_quarticWord ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul]; push_cast; ring

private lemma hW5_sub_1 {a : ℂ} (ha : a ≠ 0) (b ω : ℂ) (n i : ℕ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a n • 1) (quarticWord a b ω i 1) =
      (4 * a * (((i + 1 : ℕ) : ℂ) - (n : ℂ))) • quarticWord a b ω i 1 +
        (8 * b) • quarticWord a b ω (i + 1) 0 +
        ((6 * ω) / a ^ 2) • quarticWord a b ω (i + 3) 0 := by
  rw [hamiltonianOp_sub_energyLevel_quarticWord ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul]; push_cast; ring

private lemma hW5_sub_2 {a : ℂ} (ha : a ≠ 0) (b ω : ℂ) (n i : ℕ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a n • 1) (quarticWord a b ω i 2) =
      (4 * a * (((i + 2 : ℕ) : ℂ) - (n : ℂ))) • quarticWord a b ω i 2 +
        (16 * b) • quarticWord a b ω (i + 1) 1 + ((12 * ω) / a ^ 2) • quarticWord a b ω (i + 3) 1 +
        ((24 * ω) / a) • quarticWord a b ω (i + 2) 0 := by
  rw [hamiltonianOp_sub_energyLevel_quarticWord ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul]; push_cast; ring

private lemma hW5_sub_3 {a : ℂ} (ha : a ≠ 0) (b ω : ℂ) (n i : ℕ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a n • 1) (quarticWord a b ω i 3) =
      (4 * a * (((i + 3 : ℕ) : ℂ) - (n : ℂ))) • quarticWord a b ω i 3 +
        (24 * b) • quarticWord a b ω (i + 1) 2 + ((18 * ω) / a ^ 2) • quarticWord a b ω (i + 3) 2 +
        ((72 * ω) / a) • quarticWord a b ω (i + 2) 1 + (48 * ω) • quarticWord a b ω (i + 1) 0 := by
  rw [hamiltonianOp_sub_energyLevel_quarticWord ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul]; push_cast; ring

private lemma hW5_sub_4 {a : ℂ} (ha : a ≠ 0) (b ω : ℂ) (n i : ℕ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a n • 1) (quarticWord a b ω i 4) =
      (4 * a * (((i + 4 : ℕ) : ℂ) - (n : ℂ))) • quarticWord a b ω i 4 +
        (32 * b) • quarticWord a b ω (i + 1) 3 + ((24 * ω) / a ^ 2) • quarticWord a b ω (i + 3) 3 +
        ((144 * ω) / a) • quarticWord a b ω (i + 2) 2 +
        (192 * ω) • quarticWord a b ω (i + 1) 1 := by
  rw [hamiltonianOp_sub_energyLevel_quarticWord ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul]; push_cast; ring

private lemma hW5_sub_5 {a : ℂ} (ha : a ≠ 0) (b ω : ℂ) (n i : ℕ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a n • 1) (quarticWord a b ω i 5) =
      (4 * a * (((i + 5 : ℕ) : ℂ) - (n : ℂ))) • quarticWord a b ω i 5 +
        (40 * b) • quarticWord a b ω (i + 1) 4 + ((30 * ω) / a ^ 2) • quarticWord a b ω (i + 3) 4 +
        ((240 * ω) / a) • quarticWord a b ω (i + 2) 3 +
        (480 * ω) • quarticWord a b ω (i + 1) 2 := by
  rw [hamiltonianOp_sub_energyLevel_quarticWord ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul]; push_cast; ring

/-- Jordan chain step `(H - E₅) Ψ_{5,1} = Ψ_{5,0}`. -/
theorem hamiltonianOp_sub_energyLevel_quarticPsi51 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω c : ℂ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a 5 • 1) (quarticPsi51 a b ω c) =
      quarticPsi50 a b ω c := by
  simp only [quarticPsi51, quarticPsi50_eq_quarticWord ha, map_add, map_sub, map_smul,
    hW5_sub_0 ha, hW5_sub_1 ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
  push_cast; field_simp [ha, hb]; ring

/-- Jordan chain step `(H - E₅) Ψ_{5,2} = Ψ_{5,1}`. -/
theorem hamiltonianOp_sub_energyLevel_quarticPsi52 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω c : ℂ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a 5 • 1) (quarticPsi52 a b ω c) =
      quarticPsi51 a b ω c := by
  simp only [quarticPsi52, quarticPsi51, map_add, map_sub, map_smul,
    hW5_sub_0 ha, hW5_sub_1 ha, hW5_sub_2 ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
  push_cast; field_simp [ha, hb]; ring

/-- Jordan chain step `(H - E₅) Ψ_{5,3} = Ψ_{5,2}`. -/
theorem hamiltonianOp_sub_energyLevel_quarticPsi53 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω c : ℂ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a 5 • 1) (quarticPsi53 a b ω c) =
      quarticPsi52 a b ω c := by
  simp only [quarticPsi53, quarticPsi52, map_add, map_sub, map_smul,
    hW5_sub_0 ha, hW5_sub_1 ha, hW5_sub_2 ha, hW5_sub_3 ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
  push_cast; field_simp [ha, hb]; ring

/-- Jordan chain step `(H - E₅) Ψ_{5,4} = Ψ_{5,3}`. -/
theorem hamiltonianOp_sub_energyLevel_quarticPsi54 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω c : ℂ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a 5 • 1) (quarticPsi54 a b ω c) =
      quarticPsi53 a b ω c := by
  simp only [quarticPsi54, quarticPsi53, map_add, map_sub, map_smul,
    hW5_sub_0 ha, hW5_sub_1 ha, hW5_sub_2 ha, hW5_sub_3 ha, hW5_sub_4 ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
  push_cast; field_simp [ha, hb]; ring

/-- Jordan chain step `(H - E₅) Ψ_{5,5} = Ψ_{5,4}`. -/
theorem hamiltonianOp_sub_energyLevel_quarticPsi55 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω c : ℂ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a 5 • 1) (quarticPsi55 a b ω c) =
      quarticPsi54 a b ω c := by
  simp only [quarticPsi55, quarticPsi54, map_add, map_sub, map_smul,
    hW5_sub_0 ha, hW5_sub_1 ha, hW5_sub_2 ha, hW5_sub_3 ha, hW5_sub_4 ha, hW5_sub_5 ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
  push_cast; field_simp [ha, hb]; ring

/-- Unified Jordan chain equation `(H - E₅) Ψ_{5, m+1} = Ψ_{5, m}` for `m < 5`. -/
theorem hamiltonianOp_sub_energyLevel_quarticPsi5 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω c : ℂ)
    {m : ℕ} (hm : m < 5) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a 5 • (1 : Module.End ℂ SmoothPlane))
        (quarticPsi5 a b ω c (m + 1)) = quarticPsi5 a b ω c m := by
  rcases m with _ | _ | _ | _ | _ | m
  · exact hamiltonianOp_sub_energyLevel_quarticPsi51 ha hb ω c
  · exact hamiltonianOp_sub_energyLevel_quarticPsi52 ha hb ω c
  · exact hamiltonianOp_sub_energyLevel_quarticPsi53 ha hb ω c
  · exact hamiltonianOp_sub_energyLevel_quarticPsi54 ha hb ω c
  · exact hamiltonianOp_sub_energyLevel_quarticPsi55 ha hb ω c
  · omega

/-- Printed `Ψ_{5,4}^{pr}` (`main.tex:640`) also satisfies `(H - E₅) Ψ_{5,4}^{pr} = Ψ_{5,3}`. -/
theorem hamiltonianOp_sub_energyLevel_quarticPsi54Printed {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ω c : ℂ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a 5 • (1 : Module.End ℂ SmoothPlane))
        (quarticPsi54Printed a b ω c) = quarticPsi53 a b ω c := by
  rw [quarticPsi54Printed_eq ha hb ω c, map_sub, map_smul,
    hamiltonianOp_sub_energyLevel_quarticPsi54 ha hb ω c,
    LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    hamiltonianOp_quarticPsi50, sub_self, smul_zero, sub_zero]

end Papers.arxiv_2111_01617
