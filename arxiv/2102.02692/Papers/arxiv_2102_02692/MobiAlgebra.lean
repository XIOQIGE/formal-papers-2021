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

public import Mathlib.Topology.UnitInterval

/-!
# Mobi Algebras

This module formalizes Section 2 (`\label{sec_mobi_alg}`) of Fatelo and Martins-Ferreira,
*Mobility spaces and geodesics for the n-sphere* (`arXiv:2102.02692v1`), defining mobi algebras,
their derived unary and binary operations, fundamental algebraic identities, the induced midpoint
algebra structure, and the canonical mobi algebra on the closed unit interval `[0, 1]`.

## Main declarations

- `Papers.arxiv_2102_02692.MobiAlgebra`: typeclass for a mobi algebra `(A, p, 0, half, 1)`
  satisfying axioms `(A1)`–`(A8)` (`\label{mobi_algebra}`).
- `Papers.arxiv_2102_02692.MobiAlgebra.compl`, `mobiMul`, `midpointOp`, `mobiCirc`: derived
  operations (`\label{binary_definition}`).
- `Papers.arxiv_2102_02692.MobiAlgebra.compl_half`, `mobiMul_half_eq_zero_midpointOp`,
  `half_mobiMul_injective`, `compl_midpointOp_self`, `eq_half_of_compl_eq`, `compl_p`,
  `p_comm_compl`, `compl_mobiCirc`, `half_mobiMul_p`: algebraic identities (`\label{Bmuu}`–
  `\label{important}`).
- `Papers.arxiv_2102_02692.MobiAlgebra.midpointOp_idem`, `midpointOp_comm`,
  `midpointOp_cancel_right`, `midpointOp_medial`: midpoint algebra axioms (equations (14)–(17),
  `\label{medial}`).
- `Papers.arxiv_2102_02692.instMobiAlgebraUnitInterval`: canonical mobi algebra on
  `unitInterval`.

## Source correspondence

- Definition 2.1 (`\label{mobi_algebra}`, `\label{alg_mu}`..`\label{alg_medial}`)
- Definition 2.2 (`\label{binary_definition}`, `\label{def_complementar}`..`\label{def_oplus}`)
- Equations (5)–(13) (`\label{Bmuu}`..`\label{important}`)
- Equations (14)–(17): midpoint algebra properties (`\label{medial}`)
-/

@[expose] public section

namespace Papers.arxiv_2102_02692

/-- A mobi algebra `(A, p, 0, half, 1)` consists of a carrier `A`, a ternary operation `p`, and
distinguished constants `zero`, `half`, and `one` satisfying axioms `(A1)`–`(A8)`
(`\label{mobi_algebra}`). -/
class MobiAlgebra (A : Type*) where
  /-- The ternary interpolation operation `p(a, b, c)`. -/
  p : A → A → A → A
  /-- The bottom/zero scalar `0`. -/
  zero : A
  /-- The midpoint scalar `1/2`. -/
  half : A
  /-- The top/unit scalar `1`. -/
  one : A
  /-- Axiom `(A1)`: `p(1, 1/2, 0) = 1/2`. -/
  alg_mu : p one half zero = half
  /-- Axiom `(A2)`: `p(0, a, 1) = a`. -/
  alg_01 (a : A) : p zero a one = a
  /-- Axiom `(A3)`: `p(a, b, a) = a`. -/
  alg_idem (a b : A) : p a b a = a
  /-- Axiom `(A4)`: `p(a, 0, b) = a`. -/
  alg_0 (a b : A) : p a zero b = a
  /-- Axiom `(A5)`: `p(a, 1, b) = b`. -/
  alg_1 (a b : A) : p a one b = b
  /-- Axiom `(A6)`: right cancellation at the midpoint,
  `p(a, 1/2, b₁) = p(a, 1/2, b₂) → b₁ = b₂`. -/
  alg_cancel {a b₁ b₂ : A} : p a half b₁ = p a half b₂ → b₁ = b₂
  /-- Axiom `(A7)`: self-distributivity,
  `p(a, p(c₁, c₂, c₃), b) = p(p(a, c₁, b), c₂, p(a, c₃, b))`. -/
  alg_homo (a b c₁ c₂ c₃ : A) :
    p a (p c₁ c₂ c₃) b = p (p a c₁ b) c₂ (p a c₃ b)
  /-- Axiom `(A8)`: mediality at `half`,
  `p(p(a₁, c, b₁), 1/2, p(a₂, c, b₂)) = p(p(a₁, 1/2, a₂), c, p(b₁, 1/2, b₂))`. -/
  alg_medial (a₁ a₂ b₁ b₂ c : A) :
    p (p a₁ c b₁) half (p a₂ c b₂) = p (p a₁ half a₂) c (p b₁ half b₂)

attribute [local simp] MobiAlgebra.alg_mu MobiAlgebra.alg_01 MobiAlgebra.alg_idem
  MobiAlgebra.alg_0 MobiAlgebra.alg_1

namespace MobiAlgebra

variable {A : Type*} [MobiAlgebra A]

/-- Complement operation `\overline{a} = p(1, a, 0)` (`\label{def_complementar}`). -/
def compl (a : A) : A :=
  p one a zero

/-- Definition of `MobiAlgebra.compl`. -/
theorem compl_def (a : A) : compl a = p one a zero :=
  rfl

/-- Product operation `a · b = p(0, a, b)` (`\label{def_product}`). -/
def mobiMul (a b : A) : A :=
  p zero a b

/-- Definition of `MobiAlgebra.mobiMul`. -/
theorem mobiMul_def (a b : A) : mobiMul a b = p zero a b :=
  rfl

/-- Midpoint operation `a ⊕ b = p(a, 1/2, b)` (`\label{def_star}`). -/
def midpointOp (a b : A) : A :=
  p a half b

/-- Definition of `MobiAlgebra.midpointOp`. -/
theorem midpointOp_def (a b : A) : midpointOp a b = p a half b :=
  rfl

/-- Circle composition `a ∘ b = p(a, b, 1)` (`\label{def_oplus}`). -/
def mobiCirc (a b : A) : A :=
  p a b one

/-- Definition of `MobiAlgebra.mobiCirc`. -/
theorem mobiCirc_def (a b : A) : mobiCirc a b = p a b one :=
  rfl

/-- Complement of `zero` is `one`. -/
@[simp]
theorem compl_zero : compl (zero : A) = one := by
  rw [compl_def, alg_0]

/-- Complement of `one` is `zero`. -/
@[simp]
theorem compl_one : compl (one : A) = zero := by
  rw [compl_def, alg_1]

/-- Equation (5) (`\label{Bmuu}`): `\overline{1/2} = 1/2`. -/
@[simp]
theorem compl_half : compl (half : A) = half := by
  rw [compl_def, alg_mu]

/-- Equation (6) (`\label{B130}`), right-hand identity: `1/2 · a = 0 ⊕ a`. -/
theorem half_mobiMul_eq_zero_midpointOp (a : A) :
    mobiMul half a = midpointOp zero a :=
  rfl

/-- Equation (6) (`\label{B130}`), commutativity with `half`: `a · 1/2 = 1/2 · a`. -/
theorem mobiMul_half_eq_half_mobiMul (a : A) :
    mobiMul a half = mobiMul half a := by
  rw [mobiMul_def, mobiMul_def]
  calc
    p zero a half = p (p zero half zero) a (p zero half one) := by simp
    _ = p (p zero a zero) half (p zero a one) := (alg_medial zero zero zero one a).symm
    _ = p zero half a := by simp

/-- Equation (6) (`\label{B130}`), left-hand identity: `a · 1/2 = 0 ⊕ a`. -/
theorem mobiMul_half_eq_zero_midpointOp (a : A) :
    mobiMul a half = midpointOp zero a :=
  (mobiMul_half_eq_half_mobiMul a).trans (half_mobiMul_eq_zero_midpointOp a)

/-- Equation (7) (`\label{cancell-muu}`): left multiplication by `1/2` is injective. -/
theorem half_mobiMul_injective {a a' : A} (h : mobiMul half a = mobiMul half a') :
    a = a' :=
  alg_cancel h

/-- Equation (8) (`\label{B7}`): `p(\overline{a}, 1/2, a) = 1/2`. -/
@[simp]
theorem p_compl_half_self (a : A) :
    p (compl a) half a = half := by
  calc
    p (compl a) half a = p (p one a zero) half (p zero a one) := by rw [compl_def, alg_01]
    _ = p (p one half zero) a (p zero half one) := alg_medial one zero zero one a
    _ = half := by simp

/-- Midpoint of `\overline{a}` and `a` is `1/2`. -/
@[simp]
theorem compl_midpointOp_self (a : A) :
    midpointOp (compl a) a = half :=
  p_compl_half_self a

/-- Equation (9) (`\label{Boverlinea}`): if `\overline{a} = a`, then `a = 1/2`. -/
theorem eq_half_of_compl_eq {a : A} (h : compl a = a) : a = half := by
  have h1 := p_compl_half_self a
  rw [h, alg_idem] at h1
  exact h1

/-- Equation (10) (`\label{complementary-p}`):
`\overline{p(a, b, c)} = p(\overline{a}, b, \overline{c})`. -/
theorem compl_p (a b c : A) :
    compl (p a b c) = p (compl a) b (compl c) := by
  rw [compl_def, compl_def, compl_def, alg_homo]

/-- Equation (11) (`\label{commut}`): `p(c, b, a) = p(a, \overline{b}, c)`. -/
theorem p_comm_compl (a b c : A) :
    p c b a = p a (compl b) c := by
  rw [compl_def, alg_homo, alg_1, alg_0]

/-- Complement is an involution: `\overline{\overline{a}} = a`. -/
@[simp]
theorem compl_compl (a : A) : compl (compl a) = a := by
  rw [compl_def, compl_def, alg_homo, alg_1, alg_0, alg_01]

/-- Equation (12) (`\label{circ_cdot}`): `\overline{a ∘ b} = \overline{b} · \overline{a}`. -/
theorem compl_mobiCirc (a b : A) :
    compl (mobiCirc a b) = mobiMul (compl b) (compl a) := by
  rw [mobiCirc_def, compl_p, compl_one, mobiMul_def, p_comm_compl]

/-- Equation (13) (`\label{important}`):
`1/2 · p(a, b, c) = (\overline{b} · a) ⊕ (b · c)`. -/
theorem half_mobiMul_p (a b c : A) :
    mobiMul half (p a b c) = midpointOp (mobiMul (compl b) a) (mobiMul b c) := by
  have h1 : p (p zero b zero) half (p a b c) = p (p zero half a) b (p zero half c) :=
    alg_medial zero a zero c b
  rw [alg_idem] at h1
  have h2 : p (p a b zero) half (p zero b c) = p (p a half zero) b (p zero half c) :=
    alg_medial a zero zero c b
  have h3 : p zero (compl b) a = p a b zero := by
    rw [p_comm_compl, compl_compl]
  have h4 : p a half zero = p zero half a := by
    rw [p_comm_compl, compl_half]
  rw [mobiMul_def, midpointOp_def, mobiMul_def, mobiMul_def, h1, h3, h2, h4]

/-- Midpoint idempotency: `x ⊕ x = x`. -/
@[simp]
theorem midpointOp_idem (x : A) : midpointOp x x = x :=
  alg_idem x half

/-- Midpoint commutativity: `x ⊕ y = y ⊕ x`. -/
theorem midpointOp_comm (x y : A) : midpointOp x y = midpointOp y x := by
  rw [midpointOp_def, midpointOp_def, p_comm_compl, compl_half]

/-- Left cancellation for midpoint: `x ⊕ y₁ = x ⊕ y₂ → y₁ = y₂`. -/
theorem midpointOp_cancel_left {x y₁ y₂ : A} (h : midpointOp x y₁ = midpointOp x y₂) :
    y₁ = y₂ :=
  alg_cancel h

/-- Right cancellation for midpoint: `x₁ ⊕ y = x₂ ⊕ y → x₁ = x₂`. -/
theorem midpointOp_cancel_right {x₁ x₂ y : A} (h : midpointOp x₁ y = midpointOp x₂ y) :
    x₁ = x₂ := by
  rw [midpointOp_comm x₁ y, midpointOp_comm x₂ y] at h
  exact alg_cancel h

/-- Midpoint mediality (Equation (17), `\label{medial}`):
`(x ⊕ y) ⊕ (z ⊕ w) = (x ⊕ z) ⊕ (y ⊕ w)`. -/
theorem midpointOp_medial (x y z w : A) :
    midpointOp (midpointOp x y) (midpointOp z w) =
      midpointOp (midpointOp x z) (midpointOp y w) :=
  alg_medial x z y w half

end MobiAlgebra

/-- The canonical mobi algebra on the closed unit interval `[0, 1]` (`unitInterval`), with
`p(a, b, c) = (1 - b) * a + b * c`, `zero = 0`, `half = 1/2`, and `one = 1`. -/
noncomputable instance instMobiAlgebraUnitInterval : MobiAlgebra unitInterval where
  p a b c :=
    ⟨(1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ), by
      have ha0 : 0 ≤ (a : ℝ) := a.2.1
      have ha1 : (a : ℝ) ≤ 1 := a.2.2
      have hb0 : 0 ≤ (b : ℝ) := b.2.1
      have hb1 : (b : ℝ) ≤ 1 := b.2.2
      have hc0 : 0 ≤ (c : ℝ) := c.2.1
      have hc1 : (c : ℝ) ≤ 1 := c.2.2
      constructor
      · nlinarith
      · nlinarith⟩
  zero := 0
  half := ⟨1 / 2, by norm_num⟩
  one := 1
  alg_mu := by
    apply Subtype.ext
    norm_num
  alg_01 a := by
    apply Subtype.ext
    change (1 - (a : ℝ)) * 0 + (a : ℝ) * 1 = (a : ℝ)
    ring
  alg_idem a b := by
    apply Subtype.ext
    change (1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (a : ℝ) = (a : ℝ)
    ring
  alg_0 a b := by
    apply Subtype.ext
    change (1 - (0 : ℝ)) * (a : ℝ) + (0 : ℝ) * (b : ℝ) = (a : ℝ)
    ring
  alg_1 a b := by
    apply Subtype.ext
    change (1 - (1 : ℝ)) * (a : ℝ) + (1 : ℝ) * (b : ℝ) = (b : ℝ)
    ring
  alg_cancel {a b₁ b₂} h := by
    apply Subtype.ext
    have hval := congrArg Subtype.val h
    change (1 - (1 / 2 : ℝ)) * (a : ℝ) + (1 / 2 : ℝ) * (b₁ : ℝ) =
      (1 - (1 / 2 : ℝ)) * (a : ℝ) + (1 / 2 : ℝ) * (b₂ : ℝ) at hval
    linarith
  alg_homo a b c₁ c₂ c₃ := by
    apply Subtype.ext
    change (1 - ((1 - (c₂ : ℝ)) * (c₁ : ℝ) + (c₂ : ℝ) * (c₃ : ℝ))) * (a : ℝ) +
        ((1 - (c₂ : ℝ)) * (c₁ : ℝ) + (c₂ : ℝ) * (c₃ : ℝ)) * (b : ℝ) =
      (1 - (c₂ : ℝ)) * ((1 - (c₁ : ℝ)) * (a : ℝ) + (c₁ : ℝ) * (b : ℝ)) +
        (c₂ : ℝ) * ((1 - (c₃ : ℝ)) * (a : ℝ) + (c₃ : ℝ) * (b : ℝ))
    ring
  alg_medial a₁ a₂ b₁ b₂ c := by
    apply Subtype.ext
    change (1 - (1 / 2 : ℝ)) * ((1 - (c : ℝ)) * (a₁ : ℝ) + (c : ℝ) * (b₁ : ℝ)) +
        (1 / 2 : ℝ) * ((1 - (c : ℝ)) * (a₂ : ℝ) + (c : ℝ) * (b₂ : ℝ)) =
      (1 - (c : ℝ)) * ((1 - (1 / 2 : ℝ)) * (a₁ : ℝ) + (1 / 2 : ℝ) * (a₂ : ℝ)) +
        (c : ℝ) * ((1 - (1 / 2 : ℝ)) * (b₁ : ℝ) + (1 / 2 : ℝ) * (b₂ : ℝ))
    ring

/-- Evaluation of the canonical mobi operation `MobiAlgebra.p` on `unitInterval`. -/
@[simp]
theorem unitInterval_mobiP_val (a b c : unitInterval) :
    ((MobiAlgebra.p a b c : unitInterval) : ℝ) =
      (1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ) :=
  rfl

/-- Evaluation of `MobiAlgebra.zero` on `unitInterval`. -/
@[simp]
theorem unitInterval_mobiZero_val :
    ((MobiAlgebra.zero : unitInterval) : ℝ) = 0 :=
  rfl

/-- Evaluation of `MobiAlgebra.one` on `unitInterval`. -/
@[simp]
theorem unitInterval_mobiOne_val :
    ((MobiAlgebra.one : unitInterval) : ℝ) = 1 :=
  rfl

/-- Evaluation of `MobiAlgebra.half` on `unitInterval`. -/
@[simp]
theorem unitInterval_mobiHalf_val :
    ((MobiAlgebra.half : unitInterval) : ℝ) = 1 / 2 :=
  rfl

/-- Evaluation of `MobiAlgebra.compl` on `unitInterval`. -/
@[simp]
theorem unitInterval_mobiCompl_val (a : unitInterval) :
    ((MobiAlgebra.compl a : unitInterval) : ℝ) = 1 - (a : ℝ) := by
  change (1 - (a : ℝ)) * 1 + (a : ℝ) * 0 = 1 - (a : ℝ)
  ring

end Papers.arxiv_2102_02692

end
