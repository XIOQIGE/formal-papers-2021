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
# Quartic Anharmonic Oscillator: Fourth Excited State (`n = 4`, Section 8.1)

This module formalizes Section 8.1 (Appendix) of I. Marquette and C. Quesne, *Algebraic
construction of associated functions of nondiagonalizable models with anharmonic oscillator
complex interaction* (`arXiv:2111.01617v3`), constructing the eigenstate `Ψ_{4,0}` and repaired
associated functions `Ψ_{4,1}, …, Ψ_{4,4}`, proving the Jordan chain `(H - E₄) Ψ_{4,m+1} = Ψ_{4,m}`,
proving full intra-level and `0 ≤ n, n' ≤ 4` biorthogonality under both `polarBilinear` and
`polarPairing`, and disproving self-orthogonality of the literally printed `Ψ_{4,4}` from
`main.tex:598`.

## Main declarations

- `quarticPsi40`, `quarticPsi41`, `quarticPsi42`, `quarticPsi43`, `quarticPsi44`, `quarticPsi4`:
  exact fourth-level eigenfunction and associated functions (Eqs. (62)–(65), repaired).
- `quarticPsi44Printed`, `erratum_psi44_literal_ne`: literal printed `Ψ_{4,4}` (`main.tex:598`)
  and counterexample showing it fails self-orthogonality `⟨⟨Ψ_{4,4} | Ψ_{4,4}⟩⟩ = 0`.
- `hamiltonianOp_sub_energyLevel_quarticPsi4`: unified Jordan-chain relations for `n = 4`.
- `polarBilinear_quarticPsi4_orthonormal`, `polarPairing_quarticPsi4_orthonormal`:
  exact biorthogonality for `n = 4`.

## Source correspondence

- `main.tex`, Section 8.1 (Appendix, `main.tex:579–615`, Eqs. (62)–(65)).

## Formalization Notes

- Section 8.1 Eq. (65) `Ψ_{4,4}` (`main.tex:598`): the `(A⁺)^4` numerator prints `2208 b⁴ ω²`
  instead of `3744 b⁴ ω²`; the printed function satisfies `(H - E₄) Ψ_{4,4}^{pr} = Ψ_{4,3}` and
  `⟨⟨Ψ_{4,k} | Ψ_{4,4}^{pr}⟩⟩ = δ_{k,0}` for `k ≤ 3`, but
  `⟨⟨Ψ_{4,4}^{pr} | Ψ_{4,4}^{pr}⟩⟩ = ω² / (8192 a⁴ b⁴) ≠ 0`.
-/

public section

namespace Papers.arxiv_2111_01617

open Complex Polynomial MeasureTheory
open scoped ComplexConjugate Topology Real

/-! ### Explicit `n = 4` states (Section 8.1, Eqs. (62)–(65)) -/

/-- Fourth excited eigenfunction `Ψ_{4,0} = c \bar z⁴ Ψ₀` of the quartic oscillator. -/
noncomputable def quarticPsi40 (a b ω c : ℂ) : SmoothPlane := psiEig a (quarticF b ω) c 4

/-- Associated function `Ψ_{4,1}` of the quartic oscillator (Section 8.1, Eq. (62)). -/
noncomputable def quarticPsi41 (a b ω c : ℂ) : SmoothPlane :=
  (c / (128 * a ^ 4 * b)) •
    (((9 * ω - 4 * b ^ 2) / (4 * a * b)) • quarticWord a b ω 4 0 +
      quarticWord a b ω 3 1 - ((3 * ω) / (4 * a ^ 3)) • quarticWord a b ω 6 0)

/-- Associated function `Ψ_{4,2}` of the quartic oscillator (Section 8.1, Eq. (63)). -/
noncomputable def quarticPsi42 (a b ω c : ℂ) : SmoothPlane :=
  (c / (128 * a ^ 4 * b)) •
    ((-((3 * ω + 4 * b ^ 2) * (15 * ω - 4 * b ^ 2)) / (256 * a ^ 2 * b ^ 3)) •
        quarticWord a b ω 4 0 +
      ((3 * ω - 4 * b ^ 2) / (32 * a * b ^ 2)) • quarticWord a b ω 3 1 +
      (1 / (16 * b)) • quarticWord a b ω 2 2 -
      ((3 * ω * (3 * ω - 4 * b ^ 2)) / (128 * a ^ 4 * b ^ 2)) • quarticWord a b ω 6 0 -
      ((3 * ω) / (32 * a ^ 3 * b)) • quarticWord a b ω 5 1 +
      ((9 * ω ^ 2) / (256 * a ^ 6 * b)) • quarticWord a b ω 8 0)

/-- Associated function `Ψ_{4,3}` of the quartic oscillator (Section 8.1, Eq. (64)). -/
noncomputable def quarticPsi43 (a b ω c : ℂ) : SmoothPlane :=
  (c / (128 * a ^ 4 * b)) •
    ((ω / (64 * a * b ^ 2)) • quarticWord a b ω 2 0 +
      ((1215 * ω ^ 3 + 324 * b ^ 2 * ω ^ 2 + 144 * b ^ 4 * ω - 64 * b ^ 6) /
        (24576 * a ^ 3 * b ^ 5)) • quarticWord a b ω 4 0 -
      (((3 * ω + 4 * b ^ 2) * (3 * ω - 4 * b ^ 2)) / (2048 * a ^ 2 * b ^ 4)) •
        quarticWord a b ω 3 1 -
      ((3 * ω + 4 * b ^ 2) / (512 * a * b ^ 3)) • quarticWord a b ω 2 2 +
      (1 / (384 * b ^ 2)) • quarticWord a b ω 1 3 +
      ((3 * ω * (3 * ω + 4 * b ^ 2) * (3 * ω - 4 * b ^ 2)) / (8192 * a ^ 5 * b ^ 4)) •
        quarticWord a b ω 6 0 +
      ((3 * ω * (3 * ω + 4 * b ^ 2)) / (1024 * a ^ 4 * b ^ 3)) • quarticWord a b ω 5 1 -
      ((3 * ω) / (512 * a ^ 3 * b ^ 2)) • quarticWord a b ω 4 2 -
      ((9 * ω ^ 2 * (3 * ω + 4 * b ^ 2)) / (8192 * a ^ 7 * b ^ 3)) • quarticWord a b ω 8 0 +
      ((9 * ω ^ 2) / (2048 * a ^ 6 * b ^ 2)) • quarticWord a b ω 7 1 -
      ((9 * ω ^ 3) / (8192 * a ^ 9 * b ^ 2)) • quarticWord a b ω 10 0)

/-- Repaired associated function `Ψ_{4,4}` of the quartic oscillator (Section 8.1, Eq. (65) with
`2208 b⁴ ω²` repaired to `3744 b⁴ ω²`). -/
noncomputable def quarticPsi44 (a b ω c : ℂ) : SmoothPlane :=
  (c / (128 * a ^ 4 * b)) •
    (-((ω * (9 * ω + 4 * b ^ 2)) / (2048 * a ^ 2 * b ^ 4)) • quarticWord a b ω 2 0 +
      (ω / (512 * a * b ^ 3)) • quarticWord a b ω 1 1 -
      ((49815 * ω ^ 4 + 5184 * b ^ 2 * ω ^ 3 + 3744 * b ^ 4 * ω ^ 2 - 256 * b ^ 8) /
        (3145728 * a ^ 4 * b ^ 7)) • quarticWord a b ω 4 0 -
      ((567 * ω ^ 3 + 540 * b ^ 2 * ω ^ 2 + 144 * b ^ 4 * ω + 64 * b ^ 6) /
        (196608 * a ^ 3 * b ^ 6)) • quarticWord a b ω 3 1 +
      ((99 * ω ^ 2 + 48 * b ^ 2 * ω + 16 * b ^ 4) / (32768 * a ^ 2 * b ^ 5)) •
        quarticWord a b ω 2 2 -
      ((9 * ω + 4 * b ^ 2) / (12288 * a * b ^ 4)) • quarticWord a b ω 1 3 +
      (1 / (12288 * b ^ 3)) • quarticWord a b ω 0 4 +
      ((ω * (567 * ω ^ 3 + 540 * b ^ 2 * ω ^ 2 + 144 * b ^ 4 * ω + 64 * b ^ 6)) /
        (262144 * a ^ 6 * b ^ 6)) • quarticWord a b ω 6 0 -
      ((3 * ω * (99 * ω ^ 2 + 48 * b ^ 2 * ω + 16 * b ^ 4)) / (65536 * a ^ 5 * b ^ 5)) •
        quarticWord a b ω 5 1 +
      ((3 * ω * (9 * ω + 4 * b ^ 2)) / (16384 * a ^ 4 * b ^ 4)) • quarticWord a b ω 4 2 -
      (ω / (4096 * a ^ 3 * b ^ 3)) • quarticWord a b ω 3 3 +
      ((9 * ω ^ 2 * (99 * ω ^ 2 + 48 * b ^ 2 * ω + 16 * b ^ 4)) / (524288 * a ^ 8 * b ^ 5)) •
        quarticWord a b ω 8 0 -
      ((9 * ω ^ 2 * (9 * ω + 4 * b ^ 2)) / (65536 * a ^ 7 * b ^ 4)) • quarticWord a b ω 7 1 +
      ((9 * ω ^ 2) / (32768 * a ^ 6 * b ^ 3)) • quarticWord a b ω 6 2 +
      ((9 * ω ^ 3 * (9 * ω + 4 * b ^ 2)) / (262144 * a ^ 10 * b ^ 4)) •
        quarticWord a b ω 10 0 -
      ((9 * ω ^ 3) / (65536 * a ^ 9 * b ^ 3)) • quarticWord a b ω 9 1 +
      ((27 * ω ^ 4) / (1048576 * a ^ 12 * b ^ 3)) • quarticWord a b ω 12 0)

/-- Literally printed expression for `Ψ_{4,4}` in `main.tex:594–614` (`2208 b⁴ ω²`). -/
noncomputable def quarticPsi44Printed (a b ω c : ℂ) : SmoothPlane :=
  (c / (128 * a ^ 4 * b)) •
    (-((ω * (9 * ω + 4 * b ^ 2)) / (2048 * a ^ 2 * b ^ 4)) • quarticWord a b ω 2 0 +
      (ω / (512 * a * b ^ 3)) • quarticWord a b ω 1 1 -
      ((49815 * ω ^ 4 + 5184 * b ^ 2 * ω ^ 3 + 2208 * b ^ 4 * ω ^ 2 - 256 * b ^ 8) /
        (3145728 * a ^ 4 * b ^ 7)) • quarticWord a b ω 4 0 -
      ((567 * ω ^ 3 + 540 * b ^ 2 * ω ^ 2 + 144 * b ^ 4 * ω + 64 * b ^ 6) /
        (196608 * a ^ 3 * b ^ 6)) • quarticWord a b ω 3 1 +
      ((99 * ω ^ 2 + 48 * b ^ 2 * ω + 16 * b ^ 4) / (32768 * a ^ 2 * b ^ 5)) •
        quarticWord a b ω 2 2 -
      ((9 * ω + 4 * b ^ 2) / (12288 * a * b ^ 4)) • quarticWord a b ω 1 3 +
      (1 / (12288 * b ^ 3)) • quarticWord a b ω 0 4 +
      ((ω * (567 * ω ^ 3 + 540 * b ^ 2 * ω ^ 2 + 144 * b ^ 4 * ω + 64 * b ^ 6)) /
        (262144 * a ^ 6 * b ^ 6)) • quarticWord a b ω 6 0 -
      ((3 * ω * (99 * ω ^ 2 + 48 * b ^ 2 * ω + 16 * b ^ 4)) / (65536 * a ^ 5 * b ^ 5)) •
        quarticWord a b ω 5 1 +
      ((3 * ω * (9 * ω + 4 * b ^ 2)) / (16384 * a ^ 4 * b ^ 4)) • quarticWord a b ω 4 2 -
      (ω / (4096 * a ^ 3 * b ^ 3)) • quarticWord a b ω 3 3 +
      ((9 * ω ^ 2 * (99 * ω ^ 2 + 48 * b ^ 2 * ω + 16 * b ^ 4)) / (524288 * a ^ 8 * b ^ 5)) •
        quarticWord a b ω 8 0 -
      ((9 * ω ^ 2 * (9 * ω + 4 * b ^ 2)) / (65536 * a ^ 7 * b ^ 4)) • quarticWord a b ω 7 1 +
      ((9 * ω ^ 2) / (32768 * a ^ 6 * b ^ 3)) • quarticWord a b ω 6 2 +
      ((9 * ω ^ 3 * (9 * ω + 4 * b ^ 2)) / (262144 * a ^ 10 * b ^ 4)) •
        quarticWord a b ω 10 0 -
      ((9 * ω ^ 3) / (65536 * a ^ 9 * b ^ 3)) • quarticWord a b ω 9 1 +
      ((27 * ω ^ 4) / (1048576 * a ^ 12 * b ^ 3)) • quarticWord a b ω 12 0)

/-- Indexed fourth-level Jordan-basis state `Ψ_{4, m}` (`0 ≤ m ≤ 4`). -/
noncomputable def quarticPsi4 (a b ω c : ℂ) : ℕ → SmoothPlane
  | 0 => quarticPsi40 a b ω c
  | 1 => quarticPsi41 a b ω c
  | 2 => quarticPsi42 a b ω c
  | 3 => quarticPsi43 a b ω c
  | 4 => quarticPsi44 a b ω c
  | _ => 0

@[simp] lemma quarticPsi4_zero (a b ω c : ℂ) :
    quarticPsi4 a b ω c 0 = quarticPsi40 a b ω c := by rfl
@[simp] lemma quarticPsi4_one (a b ω c : ℂ) :
    quarticPsi4 a b ω c 1 = quarticPsi41 a b ω c := by rfl
@[simp] lemma quarticPsi4_two (a b ω c : ℂ) :
    quarticPsi4 a b ω c 2 = quarticPsi42 a b ω c := by rfl
@[simp] lemma quarticPsi4_three (a b ω c : ℂ) :
    quarticPsi4 a b ω c 3 = quarticPsi43 a b ω c := by rfl
@[simp] lemma quarticPsi4_four (a b ω c : ℂ) :
    quarticPsi4 a b ω c 4 = quarticPsi44 a b ω c := by rfl

lemma quarticPsi41_def (a b ω c : ℂ) :
    quarticPsi41 a b ω c =
      (c / (128 * a ^ 4 * b)) •
        (((9 * ω - 4 * b ^ 2) / (4 * a * b)) • quarticWord a b ω 4 0 +
          quarticWord a b ω 3 1 - ((3 * ω) / (4 * a ^ 3)) • quarticWord a b ω 6 0) := by rfl

lemma quarticPsi42_def (a b ω c : ℂ) :
    quarticPsi42 a b ω c =
      (c / (128 * a ^ 4 * b)) •
        ((-((3 * ω + 4 * b ^ 2) * (15 * ω - 4 * b ^ 2)) / (256 * a ^ 2 * b ^ 3)) •
            quarticWord a b ω 4 0 +
          ((3 * ω - 4 * b ^ 2) / (32 * a * b ^ 2)) • quarticWord a b ω 3 1 +
          (1 / (16 * b)) • quarticWord a b ω 2 2 -
          ((3 * ω * (3 * ω - 4 * b ^ 2)) / (128 * a ^ 4 * b ^ 2)) • quarticWord a b ω 6 0 -
          ((3 * ω) / (32 * a ^ 3 * b)) • quarticWord a b ω 5 1 +
          ((9 * ω ^ 2) / (256 * a ^ 6 * b)) • quarticWord a b ω 8 0) := by rfl

lemma quarticPsi43_def (a b ω c : ℂ) :
    quarticPsi43 a b ω c =
      (c / (128 * a ^ 4 * b)) •
        ((ω / (64 * a * b ^ 2)) • quarticWord a b ω 2 0 +
          ((1215 * ω ^ 3 + 324 * b ^ 2 * ω ^ 2 + 144 * b ^ 4 * ω - 64 * b ^ 6) /
            (24576 * a ^ 3 * b ^ 5)) • quarticWord a b ω 4 0 -
          (((3 * ω + 4 * b ^ 2) * (3 * ω - 4 * b ^ 2)) / (2048 * a ^ 2 * b ^ 4)) •
            quarticWord a b ω 3 1 -
          ((3 * ω + 4 * b ^ 2) / (512 * a * b ^ 3)) • quarticWord a b ω 2 2 +
          (1 / (384 * b ^ 2)) • quarticWord a b ω 1 3 +
          ((3 * ω * (3 * ω + 4 * b ^ 2) * (3 * ω - 4 * b ^ 2)) / (8192 * a ^ 5 * b ^ 4)) •
            quarticWord a b ω 6 0 +
          ((3 * ω * (3 * ω + 4 * b ^ 2)) / (1024 * a ^ 4 * b ^ 3)) • quarticWord a b ω 5 1 -
          ((3 * ω) / (512 * a ^ 3 * b ^ 2)) • quarticWord a b ω 4 2 -
          ((9 * ω ^ 2 * (3 * ω + 4 * b ^ 2)) / (8192 * a ^ 7 * b ^ 3)) • quarticWord a b ω 8 0 +
          ((9 * ω ^ 2) / (2048 * a ^ 6 * b ^ 2)) • quarticWord a b ω 7 1 -
          ((9 * ω ^ 3) / (8192 * a ^ 9 * b ^ 2)) • quarticWord a b ω 10 0) := by rfl

lemma quarticPsi44_def (a b ω c : ℂ) :
    quarticPsi44 a b ω c =
      (c / (128 * a ^ 4 * b)) •
        (-((ω * (9 * ω + 4 * b ^ 2)) / (2048 * a ^ 2 * b ^ 4)) • quarticWord a b ω 2 0 +
          (ω / (512 * a * b ^ 3)) • quarticWord a b ω 1 1 -
          ((49815 * ω ^ 4 + 5184 * b ^ 2 * ω ^ 3 + 3744 * b ^ 4 * ω ^ 2 - 256 * b ^ 8) /
            (3145728 * a ^ 4 * b ^ 7)) • quarticWord a b ω 4 0 -
          ((567 * ω ^ 3 + 540 * b ^ 2 * ω ^ 2 + 144 * b ^ 4 * ω + 64 * b ^ 6) /
            (196608 * a ^ 3 * b ^ 6)) • quarticWord a b ω 3 1 +
          ((99 * ω ^ 2 + 48 * b ^ 2 * ω + 16 * b ^ 4) / (32768 * a ^ 2 * b ^ 5)) •
            quarticWord a b ω 2 2 -
          ((9 * ω + 4 * b ^ 2) / (12288 * a * b ^ 4)) • quarticWord a b ω 1 3 +
          (1 / (12288 * b ^ 3)) • quarticWord a b ω 0 4 +
          ((ω * (567 * ω ^ 3 + 540 * b ^ 2 * ω ^ 2 + 144 * b ^ 4 * ω + 64 * b ^ 6)) /
            (262144 * a ^ 6 * b ^ 6)) • quarticWord a b ω 6 0 -
          ((3 * ω * (99 * ω ^ 2 + 48 * b ^ 2 * ω + 16 * b ^ 4)) / (65536 * a ^ 5 * b ^ 5)) •
            quarticWord a b ω 5 1 +
          ((3 * ω * (9 * ω + 4 * b ^ 2)) / (16384 * a ^ 4 * b ^ 4)) • quarticWord a b ω 4 2 -
          (ω / (4096 * a ^ 3 * b ^ 3)) • quarticWord a b ω 3 3 +
          ((9 * ω ^ 2 * (99 * ω ^ 2 + 48 * b ^ 2 * ω + 16 * b ^ 4)) / (524288 * a ^ 8 * b ^ 5)) •
            quarticWord a b ω 8 0 -
          ((9 * ω ^ 2 * (9 * ω + 4 * b ^ 2)) / (65536 * a ^ 7 * b ^ 4)) • quarticWord a b ω 7 1 +
          ((9 * ω ^ 2) / (32768 * a ^ 6 * b ^ 3)) • quarticWord a b ω 6 2 +
          ((9 * ω ^ 3 * (9 * ω + 4 * b ^ 2)) / (262144 * a ^ 10 * b ^ 4)) •
            quarticWord a b ω 10 0 -
          ((9 * ω ^ 3) / (65536 * a ^ 9 * b ^ 3)) • quarticWord a b ω 9 1 +
          ((27 * ω ^ 4) / (1048576 * a ^ 12 * b ^ 3)) • quarticWord a b ω 12 0) := by rfl

lemma quarticPsi40_eq_quarticWord {a : ℂ} (ha : a ≠ 0) (b ω c : ℂ) :
    quarticPsi40 a b ω c = (c / (16 * a ^ 4)) • quarticWord a b ω 4 0 := by
  have ha2 : (-2 * a) ^ 4 ≠ 0 := pow_ne_zero 4 (mul_ne_zero (by norm_num) ha)
  ext z
  simp only [quarticPsi40, psiEig_apply, quarticWord_def, pow_zero, mul_one, apOp_pow_psiZero,
    SmoothPlane.coe_smul, SmoothPlane.coe_mul, SmoothPlane.coe_pow, zBarCoord_apply]
  field_simp [ha2]; ring

lemma isPolyGaussian_quarticPsi4 (a b ω c : ℂ) (m : ℕ) :
    IsPolyGaussian a (quarticF b ω) (quarticPsi4 a b ω c m) := by
  rcases m with _ | _ | _ | _ | _ | m <;>
    dsimp [quarticPsi4, quarticPsi40, quarticPsi41, quarticPsi42, quarticPsi43, quarticPsi44] <;>
    repeat (first | apply isPolyGaussian_add | apply isPolyGaussian_sub |
      apply isPolyGaussian_smul | exact isPolyGaussian_psiEig _ _ _ _ |
      exact isPolyGaussian_quarticWord _ _ _ _ _ | exact isPolyGaussian_zero _ _)

lemma isPolyGaussian_quarticPsi44Printed (a b ω c : ℂ) :
    IsPolyGaussian a (quarticF b ω) (quarticPsi44Printed a b ω c) := by
  dsimp [quarticPsi44Printed]
  repeat (first | apply isPolyGaussian_add | apply isPolyGaussian_sub |
    apply isPolyGaussian_smul | exact isPolyGaussian_quarticWord _ _ _ _ _)

/-- Exact decomposition relating printed `Ψ_{4,4}^{pr}` (`main.tex:598`) to the repaired
`quarticPsi44`. -/
theorem quarticPsi44Printed_eq {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω c : ℂ) :
    quarticPsi44Printed a b ω c =
      quarticPsi44 a b ω c + (ω ^ 2 / (16384 * a ^ 4 * b ^ 4)) • quarticPsi40 a b ω c := by
  rw [quarticPsi40_eq_quarticWord ha b ω c]
  dsimp only [quarticPsi44Printed, quarticPsi44]
  ext z
  simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
  field_simp [ha, hb]; ring

/-! ### `P₂T` invariance and `n = 4` Jordan chains -/

/-- `P₂T` invariance of `quarticPsi4 a b ω c m` when `a, b, ω, c ∈ ℝ`. -/
theorem p2TOp_quarticPsi4 {a b ω c : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hω : ω.im = 0)
    (hc : c.im = 0) (m : ℕ) : p2TOp (quarticPsi4 a b ω c m) = quarticPsi4 a b ω c m := by
  have hF := quarticF_coeff_im_zero hb hω
  rcases m with _ | _ | _ | _ | _ | m
  · exact p2TOp_psiEig ha hF hc 4
  · simp only [quarticPsi4, quarticPsi41, p2TOp_add, p2TOp_sub, p2TOp_smul,
      p2TOp_quarticWord ha hb hω, map_sub, map_mul, map_div₀, map_pow, map_ofNat,
      Complex.conj_eq_iff_im.mpr ha, Complex.conj_eq_iff_im.mpr hb,
      Complex.conj_eq_iff_im.mpr hω, Complex.conj_eq_iff_im.mpr hc]
  · simp only [quarticPsi4, quarticPsi42, p2TOp_add, p2TOp_sub, p2TOp_smul,
      p2TOp_quarticWord ha hb hω, map_add, map_sub, map_mul, map_div₀, map_pow, map_neg,
      map_ofNat, map_one, Complex.conj_eq_iff_im.mpr ha, Complex.conj_eq_iff_im.mpr hb,
      Complex.conj_eq_iff_im.mpr hω, Complex.conj_eq_iff_im.mpr hc]
  · simp only [quarticPsi4, quarticPsi43, p2TOp_add, p2TOp_sub, p2TOp_smul,
      p2TOp_quarticWord ha hb hω, map_add, map_sub, map_mul, map_div₀, map_pow,
      map_ofNat, map_one, Complex.conj_eq_iff_im.mpr ha, Complex.conj_eq_iff_im.mpr hb,
      Complex.conj_eq_iff_im.mpr hω, Complex.conj_eq_iff_im.mpr hc]
  · simp only [quarticPsi4, quarticPsi44, p2TOp_add, p2TOp_sub, p2TOp_smul,
      p2TOp_quarticWord ha hb hω, map_add, map_sub, map_mul, map_div₀, map_pow, map_neg,
      map_ofNat, map_one, Complex.conj_eq_iff_im.mpr ha, Complex.conj_eq_iff_im.mpr hb,
      Complex.conj_eq_iff_im.mpr hω, Complex.conj_eq_iff_im.mpr hc]
  · simp only [quarticPsi4]; ext z; simp

theorem p2TOp_quarticPsi44Printed {a b ω c : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hω : ω.im = 0)
    (hc : c.im = 0) : p2TOp (quarticPsi44Printed a b ω c) = quarticPsi44Printed a b ω c := by
  simp only [quarticPsi44Printed, p2TOp_add, p2TOp_sub, p2TOp_smul, p2TOp_quarticWord ha hb hω,
    map_add, map_sub, map_mul, map_div₀, map_pow, map_neg, map_ofNat, map_one,
    Complex.conj_eq_iff_im.mpr ha, Complex.conj_eq_iff_im.mpr hb,
    Complex.conj_eq_iff_im.mpr hω, Complex.conj_eq_iff_im.mpr hc]

/-- Eigenvalue equation `H Ψ_{4,0} = E₄ Ψ_{4,0}`. -/
theorem hamiltonianOp_quarticPsi40 (a b ω c : ℂ) :
    hamiltonianOp a (quarticF b ω) (quarticPsi40 a b ω c) =
      energyLevel a 4 • quarticPsi40 a b ω c :=
  hamiltonianOp_psiEig _ _ _ _

private lemma hW4_sub_0 {a : ℂ} (ha : a ≠ 0) (b ω : ℂ) (n i : ℕ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a n • 1) (quarticWord a b ω i 0) =
      (4 * a * ((i : ℂ) - (n : ℂ))) • quarticWord a b ω i 0 := by
  rw [hamiltonianOp_sub_energyLevel_quarticWord ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul]; push_cast; ring

private lemma hW4_sub_1 {a : ℂ} (ha : a ≠ 0) (b ω : ℂ) (n i : ℕ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a n • 1) (quarticWord a b ω i 1) =
      (4 * a * (((i + 1 : ℕ) : ℂ) - (n : ℂ))) • quarticWord a b ω i 1 +
        (8 * b) • quarticWord a b ω (i + 1) 0 +
        ((6 * ω) / a ^ 2) • quarticWord a b ω (i + 3) 0 := by
  rw [hamiltonianOp_sub_energyLevel_quarticWord ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul]; push_cast; ring

private lemma hW4_sub_2 {a : ℂ} (ha : a ≠ 0) (b ω : ℂ) (n i : ℕ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a n • 1) (quarticWord a b ω i 2) =
      (4 * a * (((i + 2 : ℕ) : ℂ) - (n : ℂ))) • quarticWord a b ω i 2 +
        (16 * b) • quarticWord a b ω (i + 1) 1 + ((12 * ω) / a ^ 2) • quarticWord a b ω (i + 3) 1 +
        ((24 * ω) / a) • quarticWord a b ω (i + 2) 0 := by
  rw [hamiltonianOp_sub_energyLevel_quarticWord ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul]; push_cast; ring

private lemma hW4_sub_3 {a : ℂ} (ha : a ≠ 0) (b ω : ℂ) (n i : ℕ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a n • 1) (quarticWord a b ω i 3) =
      (4 * a * (((i + 3 : ℕ) : ℂ) - (n : ℂ))) • quarticWord a b ω i 3 +
        (24 * b) • quarticWord a b ω (i + 1) 2 + ((18 * ω) / a ^ 2) • quarticWord a b ω (i + 3) 2 +
        ((72 * ω) / a) • quarticWord a b ω (i + 2) 1 + (48 * ω) • quarticWord a b ω (i + 1) 0 := by
  rw [hamiltonianOp_sub_energyLevel_quarticWord ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul]; push_cast; ring

private lemma hW4_sub_4 {a : ℂ} (ha : a ≠ 0) (b ω : ℂ) (n i : ℕ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a n • 1) (quarticWord a b ω i 4) =
      (4 * a * (((i + 4 : ℕ) : ℂ) - (n : ℂ))) • quarticWord a b ω i 4 +
        (32 * b) • quarticWord a b ω (i + 1) 3 + ((24 * ω) / a ^ 2) • quarticWord a b ω (i + 3) 3 +
        ((144 * ω) / a) • quarticWord a b ω (i + 2) 2 +
        (192 * ω) • quarticWord a b ω (i + 1) 1 := by
  rw [hamiltonianOp_sub_energyLevel_quarticWord ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_smul]; push_cast; ring

/-- Jordan chain step `(H - E₄) Ψ_{4,1} = Ψ_{4,0}`. -/
theorem hamiltonianOp_sub_energyLevel_quarticPsi41 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω c : ℂ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a 4 • 1) (quarticPsi41 a b ω c) =
      quarticPsi40 a b ω c := by
  simp only [quarticPsi41, quarticPsi40_eq_quarticWord ha, map_add, map_sub, map_smul,
    hW4_sub_0 ha, hW4_sub_1 ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
  push_cast; field_simp [ha, hb]; ring

/-- Jordan chain step `(H - E₄) Ψ_{4,2} = Ψ_{4,1}`. -/
theorem hamiltonianOp_sub_energyLevel_quarticPsi42 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω c : ℂ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a 4 • 1) (quarticPsi42 a b ω c) =
      quarticPsi41 a b ω c := by
  simp only [quarticPsi42, quarticPsi41, map_add, map_sub, map_smul,
    hW4_sub_0 ha, hW4_sub_1 ha, hW4_sub_2 ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
  push_cast; field_simp [ha, hb]; ring

/-- Jordan chain step `(H - E₄) Ψ_{4,3} = Ψ_{4,2}`. -/
theorem hamiltonianOp_sub_energyLevel_quarticPsi43 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω c : ℂ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a 4 • 1) (quarticPsi43 a b ω c) =
      quarticPsi42 a b ω c := by
  simp only [quarticPsi43, quarticPsi42, map_add, map_sub, map_smul,
    hW4_sub_0 ha, hW4_sub_1 ha, hW4_sub_2 ha, hW4_sub_3 ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
  push_cast; field_simp [ha, hb]; ring

/-- Jordan chain step `(H - E₄) Ψ_{4,4} = Ψ_{4,3}` for the repaired `quarticPsi44`. -/
theorem hamiltonianOp_sub_energyLevel_quarticPsi44 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω c : ℂ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a 4 • 1) (quarticPsi44 a b ω c) =
      quarticPsi43 a b ω c := by
  simp only [quarticPsi44, quarticPsi43, map_add, map_sub, map_smul,
    hW4_sub_0 ha, hW4_sub_1 ha, hW4_sub_2 ha, hW4_sub_3 ha, hW4_sub_4 ha]
  ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
  push_cast; field_simp [ha, hb]; ring

/-- Unified Jordan chain equation `(H - E₄) Ψ_{4, m+1} = Ψ_{4, m}` for `m < 4`. -/
theorem hamiltonianOp_sub_energyLevel_quarticPsi4 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (ω c : ℂ)
    {m : ℕ} (hm : m < 4) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a 4 • (1 : Module.End ℂ SmoothPlane))
        (quarticPsi4 a b ω c (m + 1)) = quarticPsi4 a b ω c m := by
  rcases m with _ | _ | _ | _ | m
  · exact hamiltonianOp_sub_energyLevel_quarticPsi41 ha hb ω c
  · exact hamiltonianOp_sub_energyLevel_quarticPsi42 ha hb ω c
  · exact hamiltonianOp_sub_energyLevel_quarticPsi43 ha hb ω c
  · exact hamiltonianOp_sub_energyLevel_quarticPsi44 ha hb ω c
  · omega

/-- The printed `Ψ_{4,4}^{pr}` (`main.tex:598`) also satisfies `(H - E₄) Ψ_{4,4}^{pr} = Ψ_{4,3}`. -/
theorem hamiltonianOp_sub_energyLevel_quarticPsi44Printed {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ω c : ℂ) :
    (hamiltonianOp a (quarticF b ω) - energyLevel a 4 • (1 : Module.End ℂ SmoothPlane))
        (quarticPsi44Printed a b ω c) = quarticPsi43 a b ω c := by
  rw [quarticPsi44Printed_eq ha hb ω c, map_add, map_smul,
    hamiltonianOp_sub_energyLevel_quarticPsi44 ha hb ω c,
    LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    hamiltonianOp_quarticPsi40, sub_self, smul_zero, add_zero]

/-! ### Biorthogonality for `n = 4` and joint `0 ≤ n, n' ≤ 4` -/

private noncomputable def evalWordList4 (a b ω : ℂ) (ts : List (ℂ × ℕ × ℕ)) : SmoothPlane :=
  (ts.map fun t ↦ t.1 • quarticWord a b ω t.2.1 t.2.2).sum

private lemma isPolyGaussian_evalWordList4 (a b ω : ℂ) (ts : List (ℂ × ℕ × ℕ)) :
    IsPolyGaussian a (quarticF b ω) (evalWordList4 a b ω ts) := by
  induction ts with
  | nil => simpa [evalWordList4] using isPolyGaussian_zero a _
  | cons t ts ih =>
    simpa [evalWordList4] using
      isPolyGaussian_add (isPolyGaussian_smul t.1 (isPolyGaussian_quarticWord a b ω t.2.1 t.2.2)) ih

private lemma polarBilinear_evalWordList4_left {a : ℂ} (ha : 0 < a.re) (b ω : ℂ)
    (ts : List (ℂ × ℕ × ℕ)) {g : SmoothPlane} (hg : IsPolyGaussian a (quarticF b ω) g) :
    polarBilinear (evalWordList4 a b ω ts) g =
      (ts.map fun t ↦ t.1 * polarBilinear (quarticWord a b ω t.2.1 t.2.2) g).sum := by
  induction ts with | nil => simp [evalWordList4] | cons t ts ih =>
    change polarBilinear (t.1 • quarticWord a b ω t.2.1 t.2.2 + evalWordList4 a b ω ts) g = _
    rw [polarBilinear_add_left ha (isPolyGaussian_smul _ (isPolyGaussian_quarticWord _ _ _ _ _))
      (isPolyGaussian_evalWordList4 a b ω ts) hg, polarBilinear_smul_left, ih]; rfl

private lemma polarBilinear_evalWordList4_right {a : ℂ} (ha : 0 < a.re) (b ω : ℂ)
    {f : SmoothPlane} (hf : IsPolyGaussian a (quarticF b ω) f) (ts : List (ℂ × ℕ × ℕ)) :
    polarBilinear f (evalWordList4 a b ω ts) =
      (ts.map fun t ↦ t.1 * polarBilinear f (quarticWord a b ω t.2.1 t.2.2)).sum := by
  rw [polarBilinear_symm, polarBilinear_evalWordList4_left ha b ω ts hf]
  congr 1; exact List.map_congr_left fun t _ ↦ by rw [polarBilinear_symm]

private noncomputable def quarticPsi4Terms (a b ω : ℂ) : ℕ → List (ℂ × ℕ × ℕ)
  | 1 =>
    [((9 * ω - 4 * b ^ 2) / (4 * a * b), 4, 0),
     (1, 3, 1),
     (-((3 * ω) / (4 * a ^ 3)), 6, 0)]
  | 2 =>
    [(-((3 * ω + 4 * b ^ 2) * (15 * ω - 4 * b ^ 2)) / (256 * a ^ 2 * b ^ 3), 4, 0),
     ((3 * ω - 4 * b ^ 2) / (32 * a * b ^ 2), 3, 1),
     (1 / (16 * b), 2, 2),
     (-((3 * ω * (3 * ω - 4 * b ^ 2)) / (128 * a ^ 4 * b ^ 2)), 6, 0),
     (-((3 * ω) / (32 * a ^ 3 * b)), 5, 1),
     ((9 * ω ^ 2) / (256 * a ^ 6 * b), 8, 0)]
  | 3 =>
    [(ω / (64 * a * b ^ 2), 2, 0),
     ((1215 * ω ^ 3 + 324 * b ^ 2 * ω ^ 2 + 144 * b ^ 4 * ω - 64 * b ^ 6) /
       (24576 * a ^ 3 * b ^ 5), 4, 0),
     (-(((3 * ω + 4 * b ^ 2) * (3 * ω - 4 * b ^ 2)) / (2048 * a ^ 2 * b ^ 4)), 3, 1),
     (-((3 * ω + 4 * b ^ 2) / (512 * a * b ^ 3)), 2, 2),
     (1 / (384 * b ^ 2), 1, 3),
     ((3 * ω * (3 * ω + 4 * b ^ 2) * (3 * ω - 4 * b ^ 2)) / (8192 * a ^ 5 * b ^ 4), 6, 0),
     ((3 * ω * (3 * ω + 4 * b ^ 2)) / (1024 * a ^ 4 * b ^ 3), 5, 1),
     (-((3 * ω) / (512 * a ^ 3 * b ^ 2)), 4, 2),
     (-((9 * ω ^ 2 * (3 * ω + 4 * b ^ 2)) / (8192 * a ^ 7 * b ^ 3)), 8, 0),
     ((9 * ω ^ 2) / (2048 * a ^ 6 * b ^ 2), 7, 1),
     (-((9 * ω ^ 3) / (8192 * a ^ 9 * b ^ 2)), 10, 0)]
  | 4 =>
    [(-((ω * (9 * ω + 4 * b ^ 2)) / (2048 * a ^ 2 * b ^ 4)), 2, 0),
     (ω / (512 * a * b ^ 3), 1, 1),
     (-((49815 * ω ^ 4 + 5184 * b ^ 2 * ω ^ 3 + 3744 * b ^ 4 * ω ^ 2 - 256 * b ^ 8) /
       (3145728 * a ^ 4 * b ^ 7)), 4, 0),
     (-((567 * ω ^ 3 + 540 * b ^ 2 * ω ^ 2 + 144 * b ^ 4 * ω + 64 * b ^ 6) /
       (196608 * a ^ 3 * b ^ 6)), 3, 1),
     ((99 * ω ^ 2 + 48 * b ^ 2 * ω + 16 * b ^ 4) / (32768 * a ^ 2 * b ^ 5), 2, 2),
     (-((9 * ω + 4 * b ^ 2) / (12288 * a * b ^ 4)), 1, 3),
     (1 / (12288 * b ^ 3), 0, 4),
     ((ω * (567 * ω ^ 3 + 540 * b ^ 2 * ω ^ 2 + 144 * b ^ 4 * ω + 64 * b ^ 6)) /
       (262144 * a ^ 6 * b ^ 6), 6, 0),
     (-((3 * ω * (99 * ω ^ 2 + 48 * b ^ 2 * ω + 16 * b ^ 4)) / (65536 * a ^ 5 * b ^ 5)), 5, 1),
     ((3 * ω * (9 * ω + 4 * b ^ 2)) / (16384 * a ^ 4 * b ^ 4), 4, 2),
     (-(ω / (4096 * a ^ 3 * b ^ 3)), 3, 3),
     ((9 * ω ^ 2 * (99 * ω ^ 2 + 48 * b ^ 2 * ω + 16 * b ^ 4)) / (524288 * a ^ 8 * b ^ 5), 8, 0),
     (-((9 * ω ^ 2 * (9 * ω + 4 * b ^ 2)) / (65536 * a ^ 7 * b ^ 4)), 7, 1),
     ((9 * ω ^ 2) / (32768 * a ^ 6 * b ^ 3), 6, 2),
     ((9 * ω ^ 3 * (9 * ω + 4 * b ^ 2)) / (262144 * a ^ 10 * b ^ 4), 10, 0),
     (-((9 * ω ^ 3) / (65536 * a ^ 9 * b ^ 3)), 9, 1),
     ((27 * ω ^ 4) / (1048576 * a ^ 12 * b ^ 3), 12, 0)]
  | _ => []

private lemma quarticPsi4_eq_evalWordList4 (a b ω c : ℂ) {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    quarticPsi4 a b ω c k =
      (c / (128 * a ^ 4 * b)) • evalWordList4 a b ω (quarticPsi4Terms a b ω k) := by
  interval_cases k <;>
    (dsimp only [quarticPsi4, quarticPsi41, quarticPsi42, quarticPsi43, quarticPsi44,
       quarticPsi4Terms, evalWordList4]
     simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
     congr 1; ext z; simp only [SmoothPlane.coe_add, SmoothPlane.coe_sub, SmoothPlane.coe_smul]
     ring)

private noncomputable def quarticWordPsi44 (a b ω c : ℂ) : ℕ → ℕ → ℂ
  | 4, 0 => c / (4096 * b ^ 4)
  | 3, 1 => c * (4 * b ^ 2 - 9 * ω) / (16384 * a * b ^ 5)
  | 2, 2 => c * (16 * b ^ 4 - 48 * b ^ 2 * ω + 99 * ω ^ 2) / (65536 * a ^ 2 * b ^ 6)
  | 1, 3 => c * (64 * b ^ 6 - 144 * b ^ 4 * ω + 540 * b ^ 2 * ω ^ 2 - 567 * ω ^ 3) /
      (262144 * a ^ 3 * b ^ 7)
  | 1, 1 => 3 * c * ω / (16384 * a ^ 3 * b ^ 4)
  | 0, 4 => c * (256 * b ^ 8 - 3744 * b ^ 4 * ω ^ 2 + 5184 * b ^ 2 * ω ^ 3 - 49815 * ω ^ 4) /
      (1048576 * a ^ 4 * b ^ 8)
  | 3, 3 => -(3 * c * ω) / (2048 * a * b ^ 4)
  | _, _ => 0

private lemma polarBilinear_quarticWord_table4 {a : ℂ} (ha : 0 < a.re) (b ω : ℂ)
    (i j i' j' : ℕ) (hj : j ≤ 5) (hj' : j' ≤ 5) :
    polarBilinear (quarticWord a b ω i j) (quarticWord a b ω i' j') =
      (if i' ≤ j ∧ i ≤ j' then
        (2 * a) ^ (i + i') * (j.descFactorial i' : ℂ) * (j'.descFactorial i : ℂ) *
          quarticKernelTable b ω (j - i') (j' - i)
      else 0) * ((Real.pi : ℂ) / (2 * a)) := by
  split_ifs with h
  · exact polarBilinear_quarticWord_table ha b ω h.1 h.2 hj hj'
  · rw [polarBilinear_quarticWord_eq ha, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h), zero_mul]

private lemma quarticKernelTable_simps (b ω : ℂ) (u v : ℕ) :
    quarticKernelTable b ω u v =
      if u = 0 ∧ v = 0 then 1
      else if u = 1 ∧ v = 1 then 4 * b
      else if u = 1 ∧ v = 3 then 24 * ω
      else if u = 3 ∧ v = 1 then 24 * ω
      else if u = 2 ∧ v = 2 then 8 * (4 * b ^ 2 + 3 * ω)
      else if u = 2 ∧ v = 4 then 768 * b * ω
      else if u = 4 ∧ v = 2 then 768 * b * ω
      else if u = 3 ∧ v = 3 then 96 * b * (4 * b ^ 2 + 9 * ω)
      else if u = 3 ∧ v = 5 then 5760 * ω * (4 * b ^ 2 + 3 * ω)
      else if u = 5 ∧ v = 3 then 5760 * ω * (4 * b ^ 2 + 3 * ω)
      else if u = 4 ∧ v = 4 then 384 * (16 * b ^ 4 + 72 * b ^ 2 * ω + 51 * ω ^ 2)
      else if u = 5 ∧ v = 5 then 7680 * b * (16 * b ^ 4 + 120 * b ^ 2 * ω + 255 * ω ^ 2)
      else 0 := by
  by_cases h : (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
      (u = 2 ∧ v = 2) ∨ (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 3 ∧ v = 3) ∨
      (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨ (u = 4 ∧ v = 4) ∨ (u = 5 ∧ v = 5)
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp
  · rw [quarticKernelTable_eq_zero b ω h]
    simp only [not_or] at h
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ↓reduceIte]

private lemma polarBilinear_quarticWord_psi44 {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0) (ω c : ℂ)
    {i j : ℕ} (hij : 4 < i ∨ (i = 4 ∧ j = 0) ∨ (i = 3 ∧ j = 1) ∨ (i = 2 ∧ j = 0) ∨
      (i = 2 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 4 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨
      (i = 0 ∧ j = 4) ∨ (i = 3 ∧ j = 3)) :
    polarBilinear (quarticWord a b ω i j) (quarticPsi44 a b ω c) =
      quarticWordPsi44 a b ω c i j * ((Real.pi : ℂ) / (2 * a)) := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  rw [← quarticPsi4_four, quarticPsi4_eq_evalWordList4 a b ω c (by decide) le_rfl,
    polarBilinear_smul_right,
    polarBilinear_evalWordList4_right ha b ω (isPolyGaussian_quarticWord _ _ _ _ _)]
  rcases hij with hi | hij
  · have hq : quarticWordPsi44 a b ω c i j = 0 := by
      rcases i with _ | _ | _ | _ | _ | i <;> first | omega | rfl
    rw [hq, zero_mul]
    simp (disch := omega) only [quarticPsi4Terms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, polarBilinear_quarticWord_eq_zero_of_lt_right ha b ω, mul_zero]
  · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (simp only [quarticWordPsi44, quarticPsi4Terms, List.map_cons, List.map_nil, List.sum_cons,
         List.sum_nil, add_zero]
       simp (disch := decide) only [polarBilinear_quarticWord_table4 ha b ω]
       simp only [Nat.reduceLeDiff, Nat.reduceSub, Nat.reduceAdd, Nat.descFactorial_succ,
         Nat.descFactorial_zero, quarticKernelTable_simps, Nat.reduceEqDiff, and_true, and_false,
         and_self, ite_true, ite_false]
       push_cast; field_simp [ha_ne, hb]; ring)

private lemma polarBilinear_quarticPsi4_right_edge {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0)
    (ω c : ℂ) {k : ℕ} (hk : k ≤ 4) :
    polarBilinear (quarticPsi4 a b ω c k) (quarticPsi4 a b ω c 4) =
      if k = 0 then (c ^ 2 / (16 * a * b) ^ 4) * ((Real.pi : ℂ) / (2 * a)) else 0 := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hpg : IsPolyGaussian a (quarticF b ω) (quarticPsi44 a b ω c) :=
    isPolyGaussian_quarticPsi4 a b ω c 4
  rcases k with _ | k
  · simp only [↓reduceIte, quarticPsi4_zero, quarticPsi4_four, quarticPsi40_eq_quarticWord ha_ne,
      polarBilinear_smul_left]
    simp (disch := decide) only [polarBilinear_quarticWord_psi44 ha hb ω c, quarticWordPsi44]
    field_simp [ha_ne, hb]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]
    nth_rw 1 [quarticPsi4_eq_evalWordList4 a b ω c (Nat.succ_pos k) hk]
    rw [quarticPsi4_four, polarBilinear_smul_left, polarBilinear_evalWordList4_left ha b ω _ hpg]
    have hk3 : k ≤ 3 := by omega
    interval_cases k <;>
      (simp only [quarticPsi4Terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
         add_zero]
       simp (disch := decide) only [polarBilinear_quarticWord_psi44 ha hb ω c, quarticWordPsi44]
       field_simp [ha_ne, hb]; ring)

private lemma polarBilinear_quarticPsi4_left_edge {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0)
    (ω c : ℂ) {k : ℕ} (hk : k < 4) :
    polarBilinear (quarticPsi4 a b ω c k) (quarticPsi4 a b ω c 0) = 0 := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have h1 := isPolyGaussian_quarticPsi4 a b ω c (k + 1)
  have h0 := isPolyGaussian_quarticPsi4 a b ω c 0
  rw [← hamiltonianOp_sub_energyLevel_quarticPsi4 ha_ne hb ω c hk]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
  rw [polarBilinear_sub_left ha (isPolyGaussian_hamiltonianOp h1) (isPolyGaussian_smul _ h1) h0,
    polarBilinear_hamiltonianOp_left ha h1 h0, polarBilinear_smul_left, quarticPsi4_zero,
    hamiltonianOp_quarticPsi40, polarBilinear_smul_right, sub_self]

/-- Intra-level `polarBilinear` pairing of `quarticPsi4` (`0 ≤ m, m' ≤ 4`). -/
theorem polarBilinear_quarticPsi4_eq {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0) (ω c : ℂ)
    {m m' : ℕ} (hm : m ≤ 4) (hm' : m' ≤ 4) :
    polarBilinear (quarticPsi4 a b ω c m) (quarticPsi4 a b ω c m') =
      if m + m' = 4 then (c ^ 2 / (16 * a * b) ^ 4) * ((Real.pi : ℂ) / (2 * a)) else 0 := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hpg (k : ℕ) (_ : k ≤ 4) := isPolyGaussian_quarticPsi4 a b ω c k
  have hJ (k : ℕ) (hk : k < 4) := hamiltonianOp_sub_energyLevel_quarticPsi4 ha_ne hb ω c hk
  have hshift {k k' r : ℕ} (hk' : k' ≤ 4) (hkr : k + r ≤ 4) (hr : r ≤ k') :=
    polarBilinear_jordanChain_shift ha (energyLevel a 4) _ _ hpg hpg hJ hJ hk' hkr hr
  by_cases hlt : m + m' < 4
  · rw [ite_eq_right_iff.mpr fun h ↦ by omega, hshift hm' (by omega) le_rfl, Nat.sub_self]
    exact polarBilinear_quarticPsi4_left_edge ha hb ω c hlt
  · have hs := hshift (k := m + m' - 4) (k' := 4) (r := 4 - m') le_rfl (by omega) (by omega)
    rw [show m + m' - 4 + (4 - m') = m by omega, show 4 - (4 - m') = m' by omega] at hs
    rw [← hs, polarBilinear_quarticPsi4_right_edge ha hb ω c (by omega)]
    by_cases heq : m + m' = 4 <;> simp [heq, show m + m' - 4 = 0 ↔ m + m' = 4 by omega]

/-- Orthonormal intra-level `polarBilinear` pairing for `quarticPsi4` (`0 ≤ m, m' ≤ 4`). -/
theorem polarBilinear_quarticPsi4_orthonormal {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0) (ω c : ℂ)
    (hc : c ^ 2 * ((Real.pi : ℂ) / (2 * a)) = (16 * a * b) ^ 4)
    {m m' : ℕ} (hm : m ≤ 4) (hm' : m' ≤ 4) :
    polarBilinear (quarticPsi4 a b ω c m) (quarticPsi4 a b ω c m') =
      if m + m' = 4 then 1 else 0 := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  rw [polarBilinear_quarticPsi4_eq ha hb ω c hm hm']
  split_ifs with h
  · rw [div_mul_eq_mul_div, div_eq_one_iff_eq (pow_ne_zero 4 (by simp [ha_ne, hb])), hc]
  · rfl

/-- Orthonormal intra-level `P₂T` pairing `polarPairing` for `quarticPsi4` (`0 ≤ m, m' ≤ 4`). -/
theorem polarPairing_quarticPsi4_orthonormal {a b : ℂ} (ha_pos : 0 < a.re) (ha_im : a.im = 0)
    (hb : b ≠ 0) (hb_im : b.im = 0) {ω c : ℂ} (hω_im : ω.im = 0) (hc_im : c.im = 0)
    (hc : c ^ 2 * ((Real.pi : ℂ) / (2 * a)) = (16 * a * b) ^ 4)
    {m m' : ℕ} (hm : m ≤ 4) (hm' : m' ≤ 4) :
    polarPairing (quarticPsi4 a b ω c m) (quarticPsi4 a b ω c m') =
      if m + m' = 4 then 1 else 0 := by
  rw [polarPairing_eq_polarBilinear_of_p2TOp (p2TOp_quarticPsi4 ha_im hb_im hω_im hc_im m)]
  exact polarBilinear_quarticPsi4_orthonormal ha_pos hb ω c hc hm hm'

/-- Inter-level orthogonality between `quarticPsi4` (`n = 4`) and `quarticPsi` (`n' ≤ 3`). -/
theorem polarBilinear_quarticPsi4_quarticPsi_eq_zero {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0)
    (ω c₄ c' : ℂ) {n' m m' : ℕ} (hn' : n' ≤ 3) (hm : m ≤ 4) (hm' : m' ≤ n') :
    polarBilinear (quarticPsi4 a b ω c₄ m) (quarticPsi a b ω c' n' m') = 0 := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hE : energyLevel a 4 ≠ energyLevel a n' := fun h ↦ by
    simp only [energyLevel_def] at h
    have h4 : (4 : ℕ) = n' := Nat.cast_injective <| sub_eq_zero.mp <|
      (mul_eq_zero.mp (by linear_combination h : 4 * a * ((4 : ℂ) - (n' : ℂ)) = 0)).resolve_left
        (by simp [ha_ne])
    omega
  exact polarBilinear_jordanChain_eq_zero_of_ne ha hE _ _
    (fun k _ ↦ isPolyGaussian_quarticPsi4 a b ω c₄ k)
    (fun k _ ↦ isPolyGaussian_quarticPsi a b ω c' n' k)
    (hamiltonianOp_quarticPsi40 a b ω c₄)
    (fun k hk ↦ hamiltonianOp_sub_energyLevel_quarticPsi4 ha_ne hb ω c₄ hk)
    (hamiltonianOp_quarticPsi_zero a b ω c' n')
    (fun k hk ↦ hamiltonianOp_sub_energyLevel_quarticPsi ha_ne hb ω c' hn' hk) m m' hm hm'

/-! ### Printed `Ψ_{4,4}` note (`main.tex:598`) -/

/-- Exact self-pairing of the literally printed `Ψ_{4,4}^{pr}` (`main.tex:598`):
`⟪Ψ_{4,4}^{pr} | Ψ_{4,4}^{pr}⟫ = (c² / (16ab)⁴) (π / (2a)) (ω² / (8192 a⁴ b⁴))`. -/
theorem polarBilinear_quarticPsi44Printed_self {a b : ℂ} (ha : 0 < a.re) (hb : b ≠ 0) (ω c : ℂ) :
    polarBilinear (quarticPsi44Printed a b ω c) (quarticPsi44Printed a b ω c) =
      (c ^ 2 / (16 * a * b) ^ 4) * ((Real.pi : ℂ) / (2 * a)) *
        (ω ^ 2 / (8192 * a ^ 4 * b ^ 4)) := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have h40 : IsPolyGaussian a (quarticF b ω) (quarticPsi40 a b ω c) :=
    isPolyGaussian_quarticPsi4 a b ω c 0
  have h44 : IsPolyGaussian a (quarticF b ω) (quarticPsi44 a b ω c) :=
    isPolyGaussian_quarticPsi4 a b ω c 4
  rw [quarticPsi44Printed_eq ha_ne hb ω c,
    polarBilinear_add_left ha h44 (isPolyGaussian_smul _ h40) (isPolyGaussian_add h44
      (isPolyGaussian_smul _ h40)),
    polarBilinear_add_right ha h44 h44 (isPolyGaussian_smul _ h40),
    polarBilinear_add_right ha (isPolyGaussian_smul _ h40) h44 (isPolyGaussian_smul _ h40),
    polarBilinear_smul_left, polarBilinear_smul_right, polarBilinear_smul_left,
    polarBilinear_smul_right]
  have h44_44 : polarBilinear (quarticPsi44 a b ω c) (quarticPsi44 a b ω c) = 0 := by
    simpa using polarBilinear_quarticPsi4_eq ha hb ω c (m := 4) (m' := 4) le_rfl le_rfl
  have h40_40 : polarBilinear (quarticPsi40 a b ω c) (quarticPsi40 a b ω c) = 0 := by
    simpa using polarBilinear_quarticPsi4_eq ha hb ω c (m := 0) (m' := 0) (by decide) (by decide)
  have h40_44 : polarBilinear (quarticPsi40 a b ω c) (quarticPsi44 a b ω c) =
      (c ^ 2 / (16 * a * b) ^ 4) * ((Real.pi : ℂ) / (2 * a)) := by
    simpa using polarBilinear_quarticPsi4_eq ha hb ω c (m := 0) (m' := 4) (by decide) le_rfl
  rw [polarBilinear_symm (quarticPsi44 a b ω c) (quarticPsi40 a b ω c), h44_44, h40_40, h40_44]
  ring

/-- Counterexample showing the literally printed `Ψ_{4,4}` (`main.tex:598`, `2208 b⁴ ω²`) fails
self-orthogonality `⟪Ψ_{4,4} | Ψ_{4,4}⟫ = 0` under all standing and normalization hypotheses,
even though it satisfies `(H - E₄) Ψ_{4,4}^{pr} = Ψ_{4,3}` and `⟪Ψ_{4,k} | Ψ_{4,4}^{pr}⟫ = δ_{k,0}`
for `k ≤ 3`. -/
theorem erratum_psi44_literal_ne :
    let a : ℂ := 1; let b : ℂ := 1; let ω : ℂ := 1
    let c : ℂ := ((Real.sqrt (2 * (16 : ℝ) ^ 4 / Real.pi) : ℝ) : ℂ)
    0 < a.re ∧ a.im = 0 ∧ b ≠ 0 ∧ b.im = 0 ∧ ω.im = 0 ∧ c.im = 0 ∧
      c ^ 2 * polarBilinear (psiZero a (quarticF b ω)) (psiZero a (quarticF b ω)) =
        (16 * a * b) ^ 4 ∧
      (hamiltonianOp a (quarticF b ω) - energyLevel a 4 • 1) (quarticPsi44Printed a b ω c) =
        quarticPsi43 a b ω c ∧
      (∀ k ≤ 3, polarPairing (quarticPsi4 a b ω c k) (quarticPsi44Printed a b ω c) =
        if k = 0 then 1 else 0) ∧
      polarPairing (quarticPsi44Printed a b ω c) (quarticPsi44Printed a b ω c) ≠ 0 := by
  intro a b ω c
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc_norm : c ^ 2 * ((Real.pi : ℂ) / (2 * a)) = (16 * a * b) ^ 4 := by
    have hsq : Real.sqrt (2 * (16 : ℝ) ^ 4 / Real.pi) ^ 2 = 2 * (16 : ℝ) ^ 4 / Real.pi :=
      Real.sq_sqrt (by positivity)
    dsimp only [c]; rw [← Complex.ofReal_pow, hsq]; push_cast; field_simp [hpi]; simp [a, b]
  have h_step := hamiltonianOp_sub_energyLevel_quarticPsi44Printed (a := a) (b := b)
    (by simp [a]) (by simp [b]) ω c
  have h_lower : ∀ k ≤ 3, polarPairing (quarticPsi4 a b ω c k) (quarticPsi44Printed a b ω c) =
      if k = 0 then 1 else 0 := fun k hk ↦ by
    rw [polarPairing_eq_polarBilinear_of_p2TOp
        (p2TOp_quarticPsi4 (c := c) (by simp [a]) (by simp [b]) (by simp [ω])
          (Complex.ofReal_im _) k),
      quarticPsi44Printed_eq (by simp [a]) (by simp [b]) ω c,
      ← quarticPsi4_four a b ω c, ← quarticPsi4_zero a b ω c,
      polarBilinear_add_right (by simp [a]) (isPolyGaussian_quarticPsi4 a b ω c k)
        (isPolyGaussian_quarticPsi4 a b ω c 4)
        (isPolyGaussian_smul _ (isPolyGaussian_quarticPsi4 a b ω c 0)),
      polarBilinear_smul_right,
      polarBilinear_quarticPsi4_orthonormal (by simp [a]) (by simp [b]) ω c hc_norm (by omega)
        le_rfl,
      polarBilinear_quarticPsi4_eq (by simp [a]) (by simp [b]) ω c (by omega) (by decide),
      ite_eq_right (show k + 0 ≠ 4 by omega), mul_zero, add_zero]
    simp
  have h_self : polarPairing (quarticPsi44Printed a b ω c) (quarticPsi44Printed a b ω c) ≠ 0 := by
    rw [polarPairing_eq_polarBilinear_of_p2TOp
        (p2TOp_quarticPsi44Printed (by simp [a]) (by simp [b]) (by simp [ω]) (Complex.ofReal_im _)),
      polarBilinear_quarticPsi44Printed_self (by simp [a]) (by simp [b]) ω c,
      div_mul_eq_mul_div, hc_norm, div_self (by norm_num [a, b])]
    norm_num [ω]
  refine ⟨by simp [a], by simp [a], by simp [b], by simp [b], by simp [ω], Complex.ofReal_im _,
    ?_, h_step, h_lower, h_self⟩
  rw [polarBilinear_quartic_psiZero_self (by simp [a])]; exact hc_norm

end Papers.arxiv_2111_01617
