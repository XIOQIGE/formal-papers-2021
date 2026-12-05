module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li and Lu Yan,
"The reciprocals of tails of the alternating Riemann zeta function",
arXiv:2106.10001v1, https://arxiv.org/abs/2106.10001. Original paper copyright
(c) 2021 Zhonghua Li and Lu Yan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Rat.Defs

/-!
# Bounding Polynomials for Alternating Riemann Zeta Tails ($1 \le s \le 4$)

Definitions and evaluation lemmas for the eight rational bounding polynomials $f_s, g_s \in
\mathbb{Q}[X]$
($s \in \{1, 2, 3, 4\}$) introduced in Section 2 (``, lines 211–395) of Zhonghua Li
and Lu Yan, *The reciprocals of tails of the alternating Riemann zeta function*
(`arXiv:2106.10001v1`, `main.tex`).

## Main declarations

- `Papers.arxiv_2106_10001.evenBoundPoly1`, `Papers.arxiv_2106_10001.oddBoundPoly1` ($s = 1$),
- `Papers.arxiv_2106_10001.evenBoundPoly2`, `Papers.arxiv_2106_10001.oddBoundPoly2` ($s = 2$),
- `Papers.arxiv_2106_10001.evenBoundPoly3`, `Papers.arxiv_2106_10001.oddBoundPoly3` ($s = 3$),
- `Papers.arxiv_2106_10001.evenBoundPoly4`, `Papers.arxiv_2106_10001.oddBoundPoly4` ($s = 4$),
together with defining equations `*_def` and `@[simp, grind =]` evaluation lemmas `*_eval`.
-/

public section

open Polynomial
open scoped Polynomial

namespace Papers.arxiv_2106_10001

/-- The rational polynomial $f_1(X) = -4X \in \mathbb{Q}[X]$ bounding even-indexed paired terms of
the alternating harmonic tail ($s = 1$, Lemma 2.1, ``). -/
@[expose] noncomputable def evenBoundPoly1 : ℚ[X] := -4 * X

theorem evenBoundPoly1_def : evenBoundPoly1 = -4 * X := rfl

@[simp, grind =]
theorem evenBoundPoly1_eval (q : ℚ) : evenBoundPoly1.eval q = -4 * q := by
  simp [evenBoundPoly1_def]

/-- The rational polynomial $g_1(X) = 4X - 3 \in \mathbb{Q}[X]$ bounding odd-indexed paired terms
of the alternating harmonic tail ($s = 1$, Lemma 2.1, ``). -/
@[expose] noncomputable def oddBoundPoly1 : ℚ[X] := 4 * X - 3

theorem oddBoundPoly1_def : oddBoundPoly1 = 4 * X - 3 := rfl

@[simp, grind =]
theorem oddBoundPoly1_eval (q : ℚ) : oddBoundPoly1.eval q = 4 * q - 3 := by
  simp [oddBoundPoly1_def]

/-- The rational polynomial $f_2(X) = -2(2X - \tfrac{1}{2})^2 - \tfrac{3}{2} \in \mathbb{Q}[X]$
bounding even-indexed paired terms of the alternating zeta tail at $s = 2$
(Lemma 2.2, ``). -/
@[expose] noncomputable def evenBoundPoly2 : ℚ[X] := -2 * (2 * X - C (1 / 2)) ^ 2 - C (3 / 2)

theorem evenBoundPoly2_def : evenBoundPoly2 = -2 * (2 * X - C (1 / 2)) ^ 2 - C (3 / 2) := rfl

@[simp, grind =]
theorem evenBoundPoly2_eval (q : ℚ) :
    evenBoundPoly2.eval q = -2 * (2 * q - 1 / 2) ^ 2 - 3 / 2 := by
  simp [evenBoundPoly2_def]

/-- The rational polynomial $g_2(X) = 2(2X - \tfrac{3}{2})^2 + \tfrac{1}{2} \in \mathbb{Q}[X]$
bounding odd-indexed paired terms of the alternating zeta tail at $s = 2$
(Lemma 2.2, ``). -/
@[expose] noncomputable def oddBoundPoly2 : ℚ[X] := 2 * (2 * X - C (3 / 2)) ^ 2 + C (1 / 2)

theorem oddBoundPoly2_def : oddBoundPoly2 = 2 * (2 * X - C (3 / 2)) ^ 2 + C (1 / 2) := rfl

@[simp, grind =]
theorem oddBoundPoly2_eval (q : ℚ) :
    oddBoundPoly2.eval q = 2 * (2 * q - 3 / 2) ^ 2 + 1 / 2 := by
  simp [oddBoundPoly2_def]

/-- The rational polynomial $f_3(X) = -16X^3 + 12X^2 - 9X + 1 \in \mathbb{Q}[X]$ bounding
even-indexed paired terms of the alternating zeta tail at $s = 3$
(Lemma 2.3, ``). -/
@[expose] noncomputable def evenBoundPoly3 : ℚ[X] := -16 * X ^ 3 + 12 * X ^ 2 - 9 * X + 1

theorem evenBoundPoly3_def : evenBoundPoly3 = -16 * X ^ 3 + 12 * X ^ 2 - 9 * X + 1 := rfl

@[simp, grind =]
theorem evenBoundPoly3_eval (q : ℚ) :
    evenBoundPoly3.eval q = -16 * q ^ 3 + 12 * q ^ 2 - 9 * q + 1 := by
  simp [evenBoundPoly3_def]

/-- The rational polynomial $g_3(X) = 16X^3 - 36X^2 + 33X - 12 \in \mathbb{Q}[X]$ bounding
odd-indexed paired terms of the alternating zeta tail at $s = 3$
(Lemma 2.4, ``). -/
@[expose] noncomputable def oddBoundPoly3 : ℚ[X] := 16 * X ^ 3 - 36 * X ^ 2 + 33 * X - 12

theorem oddBoundPoly3_def : oddBoundPoly3 = 16 * X ^ 3 - 36 * X ^ 2 + 33 * X - 12 := rfl

@[simp, grind =]
theorem oddBoundPoly3_eval (q : ℚ) :
    oddBoundPoly3.eval q = 16 * q ^ 3 - 36 * q ^ 2 + 33 * q - 12 := by
  simp [oddBoundPoly3_def]

/-- The rational polynomial $f_4(X) = -32X^4 + 32X^3 - 32X^2 + 12X + 7 \in \mathbb{Q}[X]$ bounding
even-indexed paired terms of the alternating zeta tail at $s = 4$
(Lemma 2.5, ``). -/
@[expose] noncomputable def evenBoundPoly4 : ℚ[X] :=
  -32 * X ^ 4 + 32 * X ^ 3 - 32 * X ^ 2 + 12 * X + 7

theorem evenBoundPoly4_def :
    evenBoundPoly4 = -32 * X ^ 4 + 32 * X ^ 3 - 32 * X ^ 2 + 12 * X + 7 := rfl

@[simp, grind =]
theorem evenBoundPoly4_eval (q : ℚ) :
    evenBoundPoly4.eval q = -32 * q ^ 4 + 32 * q ^ 3 - 32 * q ^ 2 + 12 * q + 7 := by
  simp [evenBoundPoly4_def]

/-- The rational polynomial $g_4(X) = 32X^4 - 96X^3 + 128X^2 - 84X + 12 \in \mathbb{Q}[X]$
bounding odd-indexed paired terms of the alternating zeta tail at $s = 4$
(Lemma 2.6, ``). -/
@[expose] noncomputable def oddBoundPoly4 : ℚ[X] :=
  32 * X ^ 4 - 96 * X ^ 3 + 128 * X ^ 2 - 84 * X + 12

theorem oddBoundPoly4_def :
    oddBoundPoly4 = 32 * X ^ 4 - 96 * X ^ 3 + 128 * X ^ 2 - 84 * X + 12 := rfl

@[simp, grind =]
theorem oddBoundPoly4_eval (q : ℚ) :
    oddBoundPoly4.eval q = 32 * q ^ 4 - 96 * q ^ 3 + 128 * q ^ 2 - 84 * q + 12 := by
  simp [oddBoundPoly4_def]

end Papers.arxiv_2106_10001
