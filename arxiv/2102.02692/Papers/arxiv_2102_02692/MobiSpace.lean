module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. P. Fatelo, N. Martins-Ferreira,
   "Mobility spaces and geodesics for the n-sphere", arXiv:2102.02692v1,
   https://arxiv.org/abs/2102.02692v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2102_02692.MobiAlgebra
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Mobi Spaces and Affine Mobi Spaces

This module formalizes Section 3 (`\label{sec_mobi_space}`) of Fatelo and Martins-Ferreira,
*Mobility spaces and geodesics for the n-sphere* (`arXiv:2102.02692v1`), defining `A`-mobi spaces,
affine `A`-mobi spaces, Proposition 3.1 (`(Y1)`–`(Y10)`), the self-action of a mobi algebra as
an affine mobi space, the midpoint algebra induced on an affine mobi space, and the motivating
counterexamples showing why trigonometric/quadratic interpolations fail `(X2)`, `(X3)`, or `(X5)`.

## Main declarations

- `Papers.arxiv_2102_02692.MobiSpace`: typeclass for an `A`-mobi space `(X, q)` satisfying
  `(X1)`–`(X5)` (`\label{mobi_space}`).
- `Papers.arxiv_2102_02692.AffineMobiSpace`: typeclass extending `MobiSpace A X` with the
  mediality/affineness law (`\label{affine}`).
- `Papers.arxiv_2102_02692.instAffineMobiSpaceSelf`: every mobi algebra `A` is an affine
  `A`-mobi space over itself.
- `Papers.arxiv_2102_02692.MobiSpace.q_comm_compl`, `q_half_comm`, `q_right_mobiMul`,
  `q_left_mobiCirc`, `q_midpointOp`, `q_half_comm_left`, `q_symm_midpointOp`, `q_triple_midpoint`,
  `eq_q_half_of_q_comm`, `q_p_of_q_eq`: properties `(Y1)`–`(Y10)` of Proposition 3.1
  (`\label{properties_space}`).
- `Papers.arxiv_2102_02692.not_mobiSpace_cos_sin`, `not_mobiSpace_cos_sin_half_pi`,
  `not_mobiSpace_cos_sq_sin_sq`, `not_mobiSpace_quadratic`: counterexamples from Section 3.

## Source correspondence

- Definition 3.1 (`\label{mobi_space}`, `\label{space_0}`..`\label{space_homo}`)
- Equation (18) (`\label{affine}`)
- Proposition 3.1 (`\label{properties_space}`, `\label{Y1}`..`\label{Y10}`)
- Section 3 counterexamples (Equation (19), `\label{trying}`, and accompanying formulas)
-/

@[expose] public section

namespace Papers.arxiv_2102_02692

open MobiAlgebra

/-- An `A`-mobi space `(X, q)` over a mobi algebra `A` consists of a carrier `X` and a ternary
operation `q : X → A → X → X` satisfying axioms `(X1)`–`(X5)` (`\label{mobi_space}`). -/
class MobiSpace (A : Type*) [MobiAlgebra A] (X : Type*) where
  /-- The ternary geodesic/interpolation operation `q(x, a, y)`. -/
  q : X → A → X → X
  /-- Axiom `(X1)`: `q(x, 0, y) = x`. -/
  space_0 (x y : X) : q x zero y = x
  /-- Axiom `(X2)`: `q(x, 1, y) = y`. -/
  space_1 (x y : X) : q x one y = y
  /-- Axiom `(X3)`: `q(x, a, x) = x`. -/
  space_idem (x : X) (a : A) : q x a x = x
  /-- Axiom `(X4)`: right cancellation at `half`,
  `q(x, 1/2, y₁) = q(x, 1/2, y₂) → y₁ = y₂`. -/
  space_cancel {x y₁ y₂ : X} : q x half y₁ = q x half y₂ → y₁ = y₂
  /-- Axiom `(X5)`: compatibility with `p`,
  `q(q(x, a, y), b, q(x, c, y)) = q(x, p(a, b, c), y)`. -/
  space_homo (x y : X) (a b c : A) :
    q (q x a y) b (q x c y) = q x (p a b c) y

attribute [local simp] MobiSpace.space_0 MobiSpace.space_1 MobiSpace.space_idem

/-- An affine `A`-mobi space (`\label{affine}`) is an `A`-mobi space `(X, q)` satisfying
`q(q(x₁, a, y₁), 1/2, q(x₂, a, y₂)) = q(q(x₁, 1/2, x₂), a, q(y₁, 1/2, y₂))`. -/
class AffineMobiSpace (A : Type*) [MobiAlgebra A] (X : Type*) extends MobiSpace A X where
  /-- Affineness / mediality law (`\label{affine}`). -/
  space_affine (x₁ x₂ y₁ y₂ : X) (a : A) :
    q (q x₁ a y₁) half (q x₂ a y₂) = q (q x₁ half x₂) a (q y₁ half y₂)

/-- Every mobi algebra `(A, p)` is an affine `A`-mobi space over itself (`\label{sec_mobi_alg}`). -/
instance instAffineMobiSpaceSelf (A : Type*) [MobiAlgebra A] : AffineMobiSpace A A where
  q := p
  space_0 := alg_0
  space_1 := alg_1
  space_idem := alg_idem
  space_cancel := alg_cancel
  space_homo x y a b c := (alg_homo x y a b c).symm
  space_affine x₁ x₂ y₁ y₂ a := alg_medial x₁ x₂ y₁ y₂ a

namespace MobiSpace

section Properties

variable {A : Type*} [MobiAlgebra A] {X : Type*} [MobiSpace A X]

local notation "q(" x ", " a ", " y ")" => MobiSpace.q (A := A) x a y

/-- Proposition 3.1 `(Y1)` (`\label{Y1}`): `q(y, a, x) = q(x, \overline{a}, y)`. -/
theorem q_comm_compl (x y : X) (a : A) :
    q(y, a, x) = q(x, compl a, y) := by
  calc
    q(y, a, x) = q(q(x, one, y), a, q(x, zero, y)) := by simp only [space_1, space_0]
    _ = q(x, p one a zero, y) := space_homo x y one a zero
    _ = q(x, compl a, y) := by rw [compl_def]

/-- Proposition 3.1 `(Y2)` (`\label{Y2}`): `q(y, 1/2, x) = q(x, 1/2, y)`. -/
theorem q_half_comm (x y : X) :
    q(y, half, x) = q(x, half, y) := by
  rw [q_comm_compl, compl_half]

/-- Left cancellation at `half` in any `A`-mobi space:
`q(x₁, 1/2, y) = q(x₂, 1/2, y) → x₁ = x₂`. -/
theorem space_cancel_left {x₁ x₂ y : X} (h : q(x₁, half, y) = q(x₂, half, y)) :
    x₁ = x₂ := by
  rw [← q_half_comm x₁ y, ← q_half_comm x₂ y] at h
  exact space_cancel h

/-- Proposition 3.1 `(Y3)` (`\label{Y3}`): `q(x, a, q(x, b, y)) = q(x, a · b, y)`. -/
theorem q_right_mobiMul (x y : X) (a b : A) :
    q(x, a, q(x, b, y)) = q(x, mobiMul a b, y) := by
  calc
    q(x, a, q(x, b, y)) = q(q(x, zero, y), a, q(x, b, y)) := by simp only [space_0]
    _ = q(x, p zero a b, y) := space_homo x y zero a b
    _ = q(x, mobiMul a b, y) := by rw [mobiMul_def]

/-- Proposition 3.1 `(Y4)` (`\label{Y4}`): `q(q(x, a, y), b, y) = q(x, a ∘ b, y)`. -/
theorem q_left_mobiCirc (x y : X) (a b : A) :
    q(q(x, a, y), b, y) = q(x, mobiCirc a b, y) := by
  calc
    q(q(x, a, y), b, y) = q(y, compl b, q(x, a, y)) := q_comm_compl y (q(x, a, y)) b
    _ = q(y, compl b, q(y, compl a, x)) := by rw [q_comm_compl y x a]
    _ = q(y, mobiMul (compl b) (compl a), x) := q_right_mobiMul y x (compl b) (compl a)
    _ = q(y, compl (mobiCirc a b), x) := by rw [compl_mobiCirc]
    _ = q(x, mobiCirc a b, y) := (q_comm_compl y x (mobiCirc a b)).symm

/-- Proposition 3.1 `(Y5)` (`\label{Y7}`):
`q(q(x, a, y), 1/2, q(x, b, y)) = q(x, a ⊕ b, y)`. -/
theorem q_midpointOp (x y : X) (a b : A) :
    q(q(x, a, y), half, q(x, b, y)) = q(x, midpointOp a b, y) := by
  rw [midpointOp_def, space_homo]

/-- Proposition 3.1 `(Y6)` (`\label{Y6}`):
`q(x, 1/2, q(x, a, y)) = q(x, a, q(x, 1/2, y))`. -/
theorem q_half_comm_left (x y : X) (a : A) :
    q(x, half, q(x, a, y)) = q(x, a, q(x, half, y)) := by
  calc
    q(x, half, q(x, a, y)) = q(q(x, zero, y), half, q(x, a, y)) := by simp only [space_0]
    _ = q(x, p zero half a, y) := space_homo x y zero half a
    _ = q(x, p zero a half, y) := by
      rw [← mobiMul_def, ← mobiMul_def, mobiMul_half_eq_half_mobiMul]
    _ = q(q(x, zero, y), a, q(x, half, y)) := (space_homo x y zero a half).symm
    _ = q(x, a, q(x, half, y)) := by simp only [space_0]

/-- Proposition 3.1 `(Y7)` (`\label{Y5}`):
`q(q(x, a, y), 1/2, q(y, a, x)) = q(x, 1/2, y)`. -/
theorem q_symm_midpointOp (x y : X) (a : A) :
    q(q(x, a, y), half, q(y, a, x)) = q(x, half, y) := by
  calc
    q(q(x, a, y), half, q(y, a, x)) = q(q(x, a, y), half, q(x, compl a, y)) := by
      rw [q_comm_compl x y a]
    _ = q(x, p a half (compl a), y) := space_homo x y a half (compl a)
    _ = q(x, p (compl a) half a, y) := by
      rw [p_comm_compl (compl a) half a, compl_half]
    _ = q(x, half, y) := by rw [p_compl_half_self]

/-- Proposition 3.1 `(Y8)` (`\label{Y8}`):
`q(q(q(x, a, y), b, x), 1/2, q(x, b, q(x, c, y))) = q(x, 1/2, q(x, p(a, b, c), y))`. -/
theorem q_triple_midpoint (x y : X) (a b c : A) :
    q(q(q(x, a, y), b, x), half, q(x, b, q(x, c, y))) = q(x, half, q(x, p a b c, y)) := by
  have h1 : q(x, mobiMul half (p a b c), y) =
      q(x, midpointOp (mobiMul (compl b) a) (mobiMul b c), y) := by
    rw [half_mobiMul_p]
  rw [← q_right_mobiMul, ← q_midpointOp, ← q_right_mobiMul, ← q_right_mobiMul,
    ← q_comm_compl x (q(x, a, y)) b] at h1
  exact h1.symm

/-- Proposition 3.1 `(Y9)` (`\label{Y9}`):
`q(x, a, y) = q(y, a, x) → q(x, a, y) = q(x, 1/2, y)`. -/
theorem eq_q_half_of_q_comm {x y : X} {a : A} (h : q(x, a, y) = q(y, a, x)) :
    q(x, a, y) = q(x, half, y) := by
  have h1 := q_symm_midpointOp x y a
  rw [← h, space_idem] at h1
  exact h1

/-- Proposition 3.1 `(Y10)` (`\label{Y10}`):
`q(x, a, y) = q(x, b, y) → q(x, p(a, t, b), y) = q(x, a, y)` for all `t`. -/
theorem q_p_of_q_eq {x y : X} {a b : A} (h : q(x, a, y) = q(x, b, y)) (t : A) :
    q(x, p a t b, y) = q(x, a, y) := by
  rw [← space_homo, ← h, space_idem]

end Properties

section AffineMidpoint

variable {A : Type*} [MobiAlgebra A] {X : Type*} [AffineMobiSpace A X]

local notation "q(" x ", " a ", " y ")" => MobiSpace.q (A := A) x a y

/-- In an affine `A`-mobi space, the midpoint operation `(x, y) ↦ q(x, 1/2, y)` satisfies the
medial law `(x ⊕ y) ⊕ (z ⊕ w) = (x ⊕ z) ⊕ (y ⊕ w)` (`\label{medial}`). -/
theorem affine_midpoint_medial (x y z w : X) :
    q(q(x, half, y), half, q(z, half, w)) = q(q(x, half, z), half, q(y, half, w)) :=
  AffineMobiSpace.space_affine x z y w half

end AffineMidpoint

section Counterexamples

/-- Section 3 counterexample 1: `q(x, t, y) = x cos t + y sin t` on `ℝ` over `[0, 1]` fails
axiom `(X2)` (`q(0, 1, 1) = sin 1 ≠ 1`). -/
theorem not_mobiSpace_cos_sin :
    ¬ ∃ inst : MobiSpace unitInterval ℝ,
      ∀ (x y : ℝ) (t : unitInterval), inst.q x t y = x * Real.cos t + y * Real.sin t := by
  rintro ⟨inst, hq⟩
  have h1 := inst.space_1 0 1
  rw [hq] at h1
  have hsin : Real.sin 1 = 1 := by
    change 0 * Real.cos (1 : ℝ) + 1 * Real.sin (1 : ℝ) = 1 at h1
    linarith
  have hlt : Real.sin 1 < 1 := by
    have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hle : Real.sin 1 ≤ 1 := Real.sin_le_one 1
    by_contra hge
    have heq : Real.sin 1 = 1 := le_antisymm hle (not_lt.mp hge)
    have hcos : Real.cos 1 = 0 := by
      have hsq := Real.sin_sq_add_cos_sq 1
      rw [heq] at hsq
      nlinarith
    have hpos : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, hpi⟩
    linarith
  linarith

/-- Section 3 counterexample 2: `q(x, t, y) = x cos(t π / 2) + y sin(t π / 2)` on `ℝ` over `[0, 1]`
fails idempotency `(X3)` (`q(1, 1/2, 1) = √2 ≠ 1`). -/
theorem not_mobiSpace_cos_sin_half_pi :
    ¬ ∃ inst : MobiSpace unitInterval ℝ,
      ∀ (x y : ℝ) (t : unitInterval),
        inst.q x t y =
          x * Real.cos ((t : ℝ) * Real.pi / 2) + y * Real.sin ((t : ℝ) * Real.pi / 2) := by
  rintro ⟨inst, hq⟩
  have h1 := inst.space_idem 1 half
  rw [hq] at h1
  have harg : (((half : unitInterval) : ℝ) * Real.pi / 2) = Real.pi / 4 := by
    rw [unitInterval_mobiHalf_val]
    ring
  rw [harg, Real.cos_pi_div_four, Real.sin_pi_div_four] at h1
  have hsq2 : Real.sqrt 2 = 1 := by linarith
  have h2 : (2 : ℝ) = 1 := by
    calc
      (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ = 1 ^ 2 := by rw [hsq2]
      _ = 1 := one_pow 2
  norm_num at h2

/-- Section 3 counterexample 3 (`\label{trying}`):
`q(x, t, y) = x cos²(t π / 2) + y sin²(t π / 2)` on `ℝ` over `[0, 1]` fails axiom `(X5)`
at `x = 1, y = 0, r = 1/3, t = 1/3, s = 1`. -/
theorem not_mobiSpace_cos_sq_sin_sq :
    ¬ ∃ inst : MobiSpace unitInterval ℝ,
      ∀ (x y : ℝ) (t : unitInterval),
        inst.q x t y =
          x * Real.cos ((t : ℝ) * Real.pi / 2) ^ 2 + y * Real.sin ((t : ℝ) * Real.pi / 2) ^ 2 := by
  rintro ⟨inst, hq⟩
  let r : unitInterval := ⟨1 / 3, by norm_num⟩
  have h5 := inst.space_homo 1 0 r r 1
  simp only [hq] at h5
  have hp : ((p r r 1 : unitInterval) : ℝ) = 5 / 9 := by
    change (1 - (1 / 3 : ℝ)) * (1 / 3 : ℝ) + (1 / 3 : ℝ) * 1 = 5 / 9
    norm_num
  rw [hp] at h5
  have harg1 : ((1 : unitInterval) : ℝ) * Real.pi / 2 = Real.pi / 2 := by
    change (1 : ℝ) * Real.pi / 2 = Real.pi / 2
    ring
  rw [harg1, Real.cos_pi_div_two, Real.sin_pi_div_two] at h5
  have hr_arg : ((r : unitInterval) : ℝ) * Real.pi / 2 = Real.pi / 6 := by
    change (1 / 3 : ℝ) * Real.pi / 2 = Real.pi / 6
    ring
  rw [hr_arg, Real.cos_pi_div_six, Real.sin_pi_div_six] at h5
  have h59_arg : (5 / 9 : ℝ) * Real.pi / 2 = 5 * Real.pi / 18 := by ring
  rw [h59_arg] at h5
  have hcos_sq : Real.cos (5 * Real.pi / 18) ^ 2 = 9 / 16 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hcos_double : Real.cos (5 * Real.pi / 9) = 1 / 8 := by
    have hd := Real.cos_two_mul' (5 * Real.pi / 18)
    rw [show 2 * (5 * Real.pi / 18) = 5 * Real.pi / 9 by ring] at hd
    linarith [Real.sin_sq_add_cos_sq (5 * Real.pi / 18), hcos_sq]
  have hcos_upper : Real.cos (5 * Real.pi / 9) < 0 := by
    apply Real.cos_neg_of_pi_div_two_lt_of_lt
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  linarith

/-- Section 3 counterexample 4: `q(x, t, y) = x + (y - x) t²` on `ℝ` over `[0, 1]` fails
axiom `(X5)` at `x = 0, y = 1, a = 1/2, b = 1/2, c = 1`. -/
theorem not_mobiSpace_quadratic :
    ¬ ∃ inst : MobiSpace unitInterval ℝ,
      ∀ (x y : ℝ) (t : unitInterval), inst.q x t y = x + (y - x) * (t : ℝ) ^ 2 := by
  rintro ⟨inst, hq⟩
  have h5 := inst.space_homo 0 1 half half 1
  simp only [hq] at h5
  have hp : ((p half half 1 : unitInterval) : ℝ) = 3 / 4 := by
    change (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) + (1 / 2 : ℝ) * 1 = 3 / 4
    norm_num
  rw [hp] at h5
  change 0 + (1 - 0) * (1 / 2 : ℝ) ^ 2 +
      ((0 + (1 - 0) * (1 : ℝ) ^ 2) - (0 + (1 - 0) * (1 / 2 : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ 2 =
    0 + (1 - 0) * (3 / 4 : ℝ) ^ 2 at h5
  norm_num at h5

end Counterexamples

end MobiSpace

end Papers.arxiv_2102_02692

end
