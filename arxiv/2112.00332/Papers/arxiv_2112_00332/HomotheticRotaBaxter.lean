module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomasz Brzeziński, "Homothetic Rota-Baxter systems and Dyck^m-algebras", arXiv:2112.00332 (v1),
https://arxiv.org/abs/2112.00332v1. Original paper copyright (c) 2021 Tomasz Brzeziński, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2112_00332.DyckAlgebra
public import Papers.arxiv_2112_00332.Homothetism
public import Papers.arxiv_2112_00332.RotaBaxterSystem

/-!
# Homothetic Rota–Baxter Systems and Induced $\mathrm{Dyck}^m$-Algebras

This module formalizes homothetic Rota–Baxter systems and the construction of
$\mathrm{Dyck}^m$-algebras from Subsection 2.2 (lines 195–209) and Section 3
(Theorem 1, lines 241–319) of Tomasz Brzeziński,
*Homothetic Rota-Baxter systems and Dyck$^m$-algebras* (`arXiv:2112.00332v1`).

A *homothetic Rota–Baxter system* $(A, R, S, \sigma)$ enriches a Rota–Baxter system $(A, R, S)$ on
an associative algebra $A$ with a double homothetism $\sigma = (\vec{\sigma},
\overleftarrow{\sigma})$ constrained by
$$S(a)\sigma - \sigma R(a) = \sigma a \sigma \qquad (\forall\, a \in A).$$
Every generalized Rota–Baxter operator $\bar{R}$ of weights $(\alpha, \beta)$ with Vieta
factorization $\alpha = \lambda + \mu$, $\beta = \lambda \mu$ lifts to a homothetic Rota–Baxter
system $(A, \bar{R} + \lambda\,\mathrm{id}, \bar{R} + \mu\,\mathrm{id}, \mu - \lambda)$ whose
scalar rescaling weight $\gamma = \mu - \lambda$ satisfies $\gamma^2 = \alpha^2 - 4\beta$. For
every integer $m \ge 1$, any homothetic Rota–Baxter system $(A, R, S, \sigma)$ induces $m + 1$
bilinear operations $\ast_0, \ldots, \ast_m$ forming a $\mathrm{Dyck}^m$-algebra splitting the
associative total product $R(a)b + aS(b)$, recovering Loday's dendriform algebra at $m = 1$ and the
Martinez–Reyes–Ronco weights $(3, 2)$ construction when $\lambda = 1$, $\mu = 2$, $\sigma = 1$.

## Main declarations

- `IsHomotheticRotaBaxterSystem`, `HomotheticRotaBaxterSystem`,
  `RotaBaxterSystem.toHomotheticZero`, `HomotheticRotaBaxterSystem.prod`: unbundled predicate and
  bundled carrier for homothetic Rota–Baxter systems $(A, R, S, \sigma)$ satisfying
  $S(a)\sigma - \sigma R(a) = \sigma a \sigma$, equipped with `Zero`, `Inhabited`, `MulAction R`,
  zero-homothetism embedding, and direct products.
- `IsGenRotaBaxterOperator.isHomotheticRotaBaxterSystem`,
  `GenRotaBaxterOperator.toHomotheticRotaBaxterSystem`,
  `IsGenRotaBaxterOperator.isHomotheticRotaBaxterSystem_of_sq_eq`,
  `IsGenRotaBaxterOperator.isHomotheticRotaBaxterSystem_field_of_sq_eq`,
  `IsGenRotaBaxterOperator.isHomotheticRotaBaxterSystem_real_sqrt_of_le`,
  `IsGenRotaBaxterOperator.isHomotheticRotaBaxterSystem_real_neg_sqrt_of_le`: embeddings of
  generalized Rota–Baxter operators via Vieta roots and discriminant square roots $\gamma =
  \pm\sqrt{\alpha^2 - 4\beta}$.
- `HomotheticRotaBaxterSystem.dyckOps`, `HomotheticRotaBaxterSystem.middleMul_fstOp_mul_eq`,
  `HomotheticRotaBaxterSystem.middleMul_fstOp_mul_add_middleMul_eq`,
  `HomotheticRotaBaxterSystem.isDyckAlgebra`, `IsHomotheticRotaBaxterSystem.isDyckAlgebra`,
  `HomotheticRotaBaxterSystem.dyckAlgebra`, `HomotheticRotaBaxterSystem.dyckAlgebraSucc`:
  the $(m + 1)$-tuple of bilinear operations $\ast_0, \ldots, \ast_m$ and proof that they form a
  $\mathrm{Dyck}^m$-algebra for all $m \ge 1$, together with `dyckAlgebra_totalMul_apply`,
  `oneEquivDendriform_dyckAlgebra_one`, `fstDyckAssocMulHom`, and `sndDyckAssocMulHom`.
- `IsGenRotaBaxterOperator.isHomotheticRotaBaxterSystem_three_two`,
  `GenRotaBaxterOperator.toHomotheticThreeTwo`, `GenRotaBaxterOperator.dyckAlgebraThreeTwo`:
  specialization to generalized Rota–Baxter operators of weights $(3, 2)$.
- `HomotheticRotaBaxterSystem.matTwoThreeTwo`, `HomotheticRotaBaxterSystem.matTwoNonScalar`,
  `HomotheticRotaBaxterSystem.zeroMulNonInner`,
  `HomotheticRotaBaxterSystem.matTwoProdZeroCounterexample`,
  `HomotheticRotaBaxterSystem.not_literal_odd_eq_matTwoThreeTwo`: noncommutative $M_2(\mathbb{Q})$
  witnesses (including a strictly non-scalar homothetism $\overline{E_{00}}$), non-inner corona
  witness on `ZeroMulPair ℚ`, and formal counterexamples over $\mathbb{Q}$ for $m = 0$ and the
  printed odd-$i$ intermediate display.

## Source correspondence

- `main.tex` (`arXiv:2112.00332v1`):
  - Subsection 2.2, Definition 1 and Eq. (9) (lines 196–201):
    `IsHomotheticRotaBaxterSystem`, `isHomotheticRotaBaxterSystem_iff`,
    `HomotheticRotaBaxterSystem`, `RotaBaxterSystem.toHomotheticZero`.
  - Subsection 2.2, discriminant homothetism $\gamma = \pm\sqrt{\alpha^2 - 4\beta}$ for generalized
    Rota–Baxter operators (lines 204–209):
    `IsGenRotaBaxterOperator.sub_sq_eq_discriminant`,
    `IsGenRotaBaxterOperator.isHomotheticRotaBaxterSystem`,
    `GenRotaBaxterOperator.toHomotheticRotaBaxterSystem`,
    `IsGenRotaBaxterOperator.isHomotheticRotaBaxterSystem_of_sq_eq`,
    `IsGenRotaBaxterOperator.isHomotheticRotaBaxterSystem_field_of_sq_eq`,
    `IsGenRotaBaxterOperator.isHomotheticRotaBaxterSystem_real_sqrt_of_le`,
    `IsGenRotaBaxterOperator.isHomotheticRotaBaxterSystem_real_neg_sqrt_of_le`.
  - Section 3, Theorem 1 (lines 244–316), including Eq. (12) (line 276) and Eq. (13) (line 284):
    `HomotheticRotaBaxterSystem.dyckOps`, `HomotheticRotaBaxterSystem.dyckOps_last_eq_div_two`,
    `HomotheticRotaBaxterSystem.middleMul_fstOp_mul_eq`,
    `HomotheticRotaBaxterSystem.middleMul_fstOp_mul_add_middleMul_eq`,
    `HomotheticRotaBaxterSystem.isDyckAlgebra`, `IsHomotheticRotaBaxterSystem.isDyckAlgebra`,
    `HomotheticRotaBaxterSystem.dyckAlgebra`, `HomotheticRotaBaxterSystem.dyckAlgebraSucc`,
    `HomotheticRotaBaxterSystem.dyckAlgebra_totalMul_apply`,
    `HomotheticRotaBaxterSystem.oneEquivDendriform_dyckAlgebra_one`,
    `HomotheticRotaBaxterSystem.fstDyckAssocMulHom`,
    `HomotheticRotaBaxterSystem.sndDyckAssocMulHom`.
  - Section 3, weights $(3, 2)$ specialization recovering Martinez–Reyes–Ronco Theorem 20 and
    Proposition 21 (line 318): `IsGenRotaBaxterOperator.isHomotheticRotaBaxterSystem_three_two`,
    `GenRotaBaxterOperator.toHomotheticThreeTwo`, `GenRotaBaxterOperator.dyckAlgebraThreeTwo`.

## Implementation notes

`HomotheticRotaBaxterSystem.isDyckAlgebra` requires `1 ≤ m` so that the $i = 0$ and $i = m$
boundary operations are distinct; at $m = 0$,
`HomotheticRotaBaxterSystem.matTwoProdZeroCounterexample` witnesses on
$M_2(\mathbb{Q}) \times M_2(\mathbb{Q})$ that the two boundary formulas disagree and neither is
associative. In the odd-$m$, odd-$i$ step corresponding to Eq. (13),
`HomotheticRotaBaxterSystem.middleMul_fstOp_mul_add_middleMul_eq` proves the identity
$a\sigma(R(b)c + b\sigma c) = (aS(b))\sigma c$ used in the proof of Theorem 1, while
`HomotheticRotaBaxterSystem.not_literal_odd_eq_matTwoThreeTwo` records the behavior of the literal
display with $R(a)$ in place of $a\sigma$. See `README.md` for full formalization notes.
-/

@[expose] public section

namespace Papers.arxiv_2112_00332

/-! ### 1. Homothetic Rota–Baxter systems -/

section IsHomotheticRotaBaxterSystem

variable {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A] [Module R A]

/-- A triple `(P, Q, σ)` consisting of two $R$-linear endomorphisms $P, Q : A \to_R A$ and a double
homothetism $\sigma$ on $A$ is a *homothetic Rota–Baxter system* if `(P, Q)` is a Rota–Baxter
system and $Q(a)\sigma - \sigma P(a) = \sigma a \sigma$ for all $a \in A$. -/
def IsHomotheticRotaBaxterSystem (P Q : A →ₗ[R] A) (σ : DoubleHomothetism R A) : Prop :=
  IsRotaBaxterSystem P Q ∧ ∀ a : A, σ.rightOp (Q a) - σ.leftOp (P a) = σ.sandwichOp a

lemma isHomotheticRotaBaxterSystem_def (P Q : A →ₗ[R] A) (σ : DoubleHomothetism R A) :
    IsHomotheticRotaBaxterSystem P Q σ =
      (IsRotaBaxterSystem P Q ∧ ∀ a : A, σ.rightOp (Q a) - σ.leftOp (P a) = σ.sandwichOp a) := rfl

@[simp, grind =]
lemma isHomotheticRotaBaxterSystem_iff {P Q : A →ₗ[R] A} {σ : DoubleHomothetism R A} :
    IsHomotheticRotaBaxterSystem P Q σ ↔
      IsRotaBaxterSystem P Q ∧ ∀ a : A, σ.rightOp (Q a) - σ.leftOp (P a) = σ.sandwichOp a :=
  Iff.rfl

/-- The trivial triple `(0, 0, 0)` is a homothetic Rota–Baxter system on $A$. -/
theorem isHomotheticRotaBaxterSystem_zero :
    IsHomotheticRotaBaxterSystem (0 : A →ₗ[R] A) 0 (0 : DoubleHomothetism R A) :=
  ⟨isRotaBaxterSystem_zero, fun _ ↦ sub_zero 0⟩

/-- Every Rota–Baxter system `(P, Q)` forms a homothetic Rota–Baxter system with the zero double
homothetism `0`. -/
theorem IsRotaBaxterSystem.isHomotheticRotaBaxterSystem_zero {P Q : A →ₗ[R] A}
    (h : IsRotaBaxterSystem P Q) :
    IsHomotheticRotaBaxterSystem P Q (0 : DoubleHomothetism R A) :=
  ⟨h, fun _ ↦ sub_zero 0⟩

namespace IsHomotheticRotaBaxterSystem

lemma isRotaBaxterSystem {P Q : A →ₗ[R] A} {σ : DoubleHomothetism R A}
    (h : IsHomotheticRotaBaxterSystem P Q σ) : IsRotaBaxterSystem P Q := h.1

lemma homothetic_cond {P Q : A →ₗ[R] A} {σ : DoubleHomothetism R A}
    (h : IsHomotheticRotaBaxterSystem P Q σ) (a : A) :
    σ.rightOp (Q a) - σ.leftOp (P a) = σ.sandwichOp a := h.2 a

/-- Rearranged homothetic identity $Q(a)\sigma = \sigma P(a) + \sigma a \sigma$. -/
theorem rightOp_snd_eq {P Q : A →ₗ[R] A} {σ : DoubleHomothetism R A}
    (h : IsHomotheticRotaBaxterSystem P Q σ) (a : A) :
    σ.rightOp (Q a) = σ.leftOp (P a) + σ.sandwichOp a := by
  rw [← h.homothetic_cond a, add_comm, sub_add_cancel]

/-- Shifted homothetic identity $(Q(a) - \sigma a)\sigma = \sigma P(a)$. -/
theorem rightOp_sub_leftOp_eq {P Q : A →ₗ[R] A} {σ : DoubleHomothetism R A}
    (h : IsHomotheticRotaBaxterSystem P Q σ) (a : A) :
    σ.rightOp (Q a - σ.leftOp a) = σ.leftOp (P a) := by
  rw [map_sub, h.rightOp_snd_eq a, DoubleHomothetism.sandwichOp_apply, add_sub_cancel_right]

end IsHomotheticRotaBaxterSystem

end IsHomotheticRotaBaxterSystem

section IsHomotheticSMul

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Simultaneously scaling `P`, `Q`, and `σ` by $c \in R$ preserves
`IsHomotheticRotaBaxterSystem`. -/
theorem IsHomotheticRotaBaxterSystem.smul {P Q : A →ₗ[R] A} {σ : DoubleHomothetism R A}
    (h : IsHomotheticRotaBaxterSystem P Q σ) (c : R) :
    IsHomotheticRotaBaxterSystem (c • P) (c • Q) (c • σ) := by
  refine ⟨h.isRotaBaxterSystem.smul c, fun a ↦ ?_⟩
  simp only [DoubleHomothetism.smul_rightOp, DoubleHomothetism.smul_leftOp,
    DoubleHomothetism.sandwichOp_apply, LinearMap.smul_apply, map_smul, ← smul_sub,
    h.homothetic_cond a]

end IsHomotheticSMul

/-- Bundled homothetic Rota–Baxter system $(A, R, S, \sigma)$ on a (not necessarily unital or
associative) $R$-ring $A$, extending `RotaBaxterSystem R A` by a `DoubleHomothetism R A` satisfying
$S(a)\sigma - \sigma R(a) = \sigma a \sigma$ for all $a \in A$. -/
@[ext]
structure HomotheticRotaBaxterSystem (R A : Type*) [Semiring R] [NonUnitalNonAssocRing A]
    [Module R A] extends RotaBaxterSystem R A where
  /-- The constraining double homothetism $\sigma$ on $A$. -/
  homothetism : DoubleHomothetism R A
  /-- Homothetic compatibility condition $S(a)\sigma - \sigma R(a) = \sigma a \sigma$. -/
  homothetic_cond' : ∀ a : A,
    homothetism.rightOp (sndOp a) - homothetism.leftOp (fstOp a) = homothetism.sandwichOp a

namespace HomotheticRotaBaxterSystem

section Base

variable {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A] [Module R A]

lemma homothetic_cond (H : HomotheticRotaBaxterSystem R A) (a : A) :
    H.homothetism.rightOp (H.sndOp a) - H.homothetism.leftOp (H.fstOp a) =
      H.homothetism.sandwichOp a :=
  H.homothetic_cond' a

/-- Every bundled `HomotheticRotaBaxterSystem` satisfies `IsHomotheticRotaBaxterSystem`. -/
theorem isHomotheticRotaBaxterSystem (H : HomotheticRotaBaxterSystem R A) :
    IsHomotheticRotaBaxterSystem H.fstOp H.sndOp H.homothetism :=
  ⟨H.isRotaBaxterSystem, H.homothetic_cond'⟩

/-- Rearranged homothetic identity $S(a)\sigma = \sigma R(a) + \sigma a \sigma$. -/
theorem rightOp_snd_eq (H : HomotheticRotaBaxterSystem R A) (a : A) :
    H.homothetism.rightOp (H.sndOp a) =
      H.homothetism.leftOp (H.fstOp a) + H.homothetism.sandwichOp a :=
  H.isHomotheticRotaBaxterSystem.rightOp_snd_eq a

/-- Shifted homothetic identity $(S(a) - \sigma a)\sigma = \sigma R(a)$. -/
theorem rightOp_sub_leftOp_eq (H : HomotheticRotaBaxterSystem R A) (a : A) :
    H.homothetism.rightOp (H.sndOp a - H.homothetism.leftOp a) =
      H.homothetism.leftOp (H.fstOp a) :=
  H.isHomotheticRotaBaxterSystem.rightOp_sub_leftOp_eq a

/-- Construct a bundled `HomotheticRotaBaxterSystem` from `(P, Q, σ)` satisfying
`IsHomotheticRotaBaxterSystem`. -/
def ofIsHomotheticRotaBaxterSystem (P Q : A →ₗ[R] A) (σ : DoubleHomothetism R A)
    (h : IsHomotheticRotaBaxterSystem P Q σ) : HomotheticRotaBaxterSystem R A :=
  ⟨RotaBaxterSystem.ofIsRotaBaxterSystem P Q h.1, σ, h.2⟩

lemma ofIsHomotheticRotaBaxterSystem_def (P Q : A →ₗ[R] A) (σ : DoubleHomothetism R A)
    (h : IsHomotheticRotaBaxterSystem P Q σ) :
    ofIsHomotheticRotaBaxterSystem P Q σ h =
      ⟨RotaBaxterSystem.ofIsRotaBaxterSystem P Q h.1, σ, h.2⟩ := rfl

@[simp, grind =]
lemma ofIsHomotheticRotaBaxterSystem_fstOp (P Q : A →ₗ[R] A) (σ : DoubleHomothetism R A)
    (h : IsHomotheticRotaBaxterSystem P Q σ) :
    (ofIsHomotheticRotaBaxterSystem P Q σ h).fstOp = P := rfl

@[simp, grind =]
lemma ofIsHomotheticRotaBaxterSystem_sndOp (P Q : A →ₗ[R] A) (σ : DoubleHomothetism R A)
    (h : IsHomotheticRotaBaxterSystem P Q σ) :
    (ofIsHomotheticRotaBaxterSystem P Q σ h).sndOp = Q := rfl

@[simp, grind =]
lemma ofIsHomotheticRotaBaxterSystem_homothetism (P Q : A →ₗ[R] A) (σ : DoubleHomothetism R A)
    (h : IsHomotheticRotaBaxterSystem P Q σ) :
    (ofIsHomotheticRotaBaxterSystem P Q σ h).homothetism = σ := rfl

/-- Trivial homothetic Rota–Baxter system `(0, 0, 0)` on $A$. -/
instance instZero : Zero (HomotheticRotaBaxterSystem R A) :=
  ⟨ofIsHomotheticRotaBaxterSystem 0 0 0 isHomotheticRotaBaxterSystem_zero⟩

/-- Default `Inhabited` instance on `HomotheticRotaBaxterSystem R A` given by `(0, 0, 0)`. -/
instance instInhabited : Inhabited (HomotheticRotaBaxterSystem R A) := ⟨0⟩

@[simp, grind =] lemma zero_fstOp : (0 : HomotheticRotaBaxterSystem R A).fstOp = 0 := rfl
@[simp, grind =] lemma zero_sndOp : (0 : HomotheticRotaBaxterSystem R A).sndOp = 0 := rfl
@[simp, grind =]
lemma zero_homothetism : (0 : HomotheticRotaBaxterSystem R A).homothetism = 0 := rfl

end Base

end HomotheticRotaBaxterSystem

section DoubleHomothetismProduct

variable {R A B : Type*} [Semiring R] [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]
  [Module R A] [Module R B]

/-- Coordinatewise direct product of two double homothetisms on $A \times B$. -/
def DoubleHomothetism.prod (σ₁ : DoubleHomothetism R A) (σ₂ : DoubleHomothetism R B) :
    DoubleHomothetism R (A × B) :=
  DoubleHomothetism.ofIsDoubleHomothetism (σ₁.leftOp.prodMap σ₂.leftOp)
    (σ₁.rightOp.prodMap σ₂.rightOp)
    ⟨⟨fun x y ↦ Prod.ext (σ₁.leftOp_mul x.1 y.1) (σ₂.leftOp_mul x.2 y.2),
      fun x y ↦ Prod.ext (σ₁.rightOp_mul x.1 y.1) (σ₂.rightOp_mul x.2 y.2),
      fun x y ↦ Prod.ext (σ₁.mul_leftOp_eq_rightOp_mul x.1 y.1)
        (σ₂.mul_leftOp_eq_rightOp_mul x.2 y.2)⟩,
     fun x ↦ Prod.ext (σ₁.rightOp_leftOp x.1) (σ₂.rightOp_leftOp x.2)⟩

@[simp, grind =]
lemma DoubleHomothetism.prod_leftOp_apply (σ₁ : DoubleHomothetism R A)
    (σ₂ : DoubleHomothetism R B) (x : A × B) :
    (σ₁.prod σ₂).leftOp x = (σ₁.leftOp x.1, σ₂.leftOp x.2) := rfl

@[simp, grind =]
lemma DoubleHomothetism.prod_rightOp_apply (σ₁ : DoubleHomothetism R A)
    (σ₂ : DoubleHomothetism R B) (x : A × B) :
    (σ₁.prod σ₂).rightOp x = (σ₁.rightOp x.1, σ₂.rightOp x.2) := rfl

end DoubleHomothetismProduct

namespace HomotheticRotaBaxterSystem

section Product

variable {R A B : Type*} [Semiring R] [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]
  [Module R A] [Module R B]

/-- Coordinatewise direct product of two homothetic Rota–Baxter systems on $A \times B$. -/
def prod (H₁ : HomotheticRotaBaxterSystem R A) (H₂ : HomotheticRotaBaxterSystem R B) :
    HomotheticRotaBaxterSystem R (A × B) :=
  ofIsHomotheticRotaBaxterSystem (H₁.fstOp.prodMap H₂.fstOp) (H₁.sndOp.prodMap H₂.sndOp)
    (H₁.homothetism.prod H₂.homothetism)
    ⟨⟨fun x y ↦ Prod.ext (H₁.fstOp_mul_fstOp x.1 y.1) (H₂.fstOp_mul_fstOp x.2 y.2),
      fun x y ↦ Prod.ext (H₁.sndOp_mul_sndOp x.1 y.1) (H₂.sndOp_mul_sndOp x.2 y.2)⟩,
     fun x ↦ Prod.ext (H₁.homothetic_cond x.1) (H₂.homothetic_cond x.2)⟩

@[simp, grind =]
lemma prod_fstOp_apply (H₁ : HomotheticRotaBaxterSystem R A)
    (H₂ : HomotheticRotaBaxterSystem R B) (x : A × B) :
    (H₁.prod H₂).fstOp x = (H₁.fstOp x.1, H₂.fstOp x.2) := rfl

@[simp, grind =]
lemma prod_sndOp_apply (H₁ : HomotheticRotaBaxterSystem R A)
    (H₂ : HomotheticRotaBaxterSystem R B) (x : A × B) :
    (H₁.prod H₂).sndOp x = (H₁.sndOp x.1, H₂.sndOp x.2) := rfl

@[simp, grind =]
lemma prod_homothetism (H₁ : HomotheticRotaBaxterSystem R A)
    (H₂ : HomotheticRotaBaxterSystem R B) :
    (H₁.prod H₂).homothetism = H₁.homothetism.prod H₂.homothetism := rfl

end Product

section MulAction

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Scalar action of $R$ on `HomotheticRotaBaxterSystem R A` scaling `fstOp`, `sndOp`, and
`homothetism` simultaneously by $c \in R$. -/
instance instMulAction : MulAction R (HomotheticRotaBaxterSystem R A) where
  smul c H := ofIsHomotheticRotaBaxterSystem (c • H.fstOp) (c • H.sndOp) (c • H.homothetism)
    (H.isHomotheticRotaBaxterSystem.smul c)
  one_smul H := HomotheticRotaBaxterSystem.ext (one_smul R H.fstOp) (one_smul R H.sndOp)
    (one_smul R H.homothetism)
  mul_smul c₁ c₂ H := HomotheticRotaBaxterSystem.ext (mul_smul c₁ c₂ H.fstOp)
    (mul_smul c₁ c₂ H.sndOp) (mul_smul c₁ c₂ H.homothetism)

@[simp, grind =] lemma smul_fstOp (c : R) (H : HomotheticRotaBaxterSystem R A) :
    (c • H).fstOp = c • H.fstOp := rfl
@[simp, grind =] lemma smul_sndOp (c : R) (H : HomotheticRotaBaxterSystem R A) :
    (c • H).sndOp = c • H.sndOp := rfl
@[simp, grind =] lemma smul_homothetism (c : R) (H : HomotheticRotaBaxterSystem R A) :
    (c • H).homothetism = c • H.homothetism := rfl

end MulAction

end HomotheticRotaBaxterSystem

/-- Embed any `RotaBaxterSystem` as a `HomotheticRotaBaxterSystem` with zero homothetism `0`. -/
def RotaBaxterSystem.toHomotheticZero {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A]
    [Module R A] (S : RotaBaxterSystem R A) : HomotheticRotaBaxterSystem R A :=
  ⟨S, 0, fun _ ↦ sub_zero 0⟩

@[simp, grind =]
lemma RotaBaxterSystem.toHomotheticZero_fstOp {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A]
    [Module R A] (S : RotaBaxterSystem R A) : S.toHomotheticZero.fstOp = S.fstOp := rfl

@[simp, grind =]
lemma RotaBaxterSystem.toHomotheticZero_sndOp {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A]
    [Module R A] (S : RotaBaxterSystem R A) : S.toHomotheticZero.sndOp = S.sndOp := rfl

@[simp, grind =]
lemma RotaBaxterSystem.toHomotheticZero_homothetism {R A : Type*} [Semiring R]
    [NonUnitalNonAssocRing A] [Module R A] (S : RotaBaxterSystem R A) :
    S.toHomotheticZero.homothetism = 0 := rfl

/-! ### 2. Generalized Rota–Baxter operators and discriminant homothetisms -/

section DiscriminantHomothetism

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Vieta discriminant relation $(\mu - \lambda)^2 = \alpha^2 - 4\beta$ for $\alpha = \lambda + \mu$
and $\beta = \lambda \mu$. -/
theorem IsGenRotaBaxterOperator.sub_sq_eq_discriminant {α β lam mu : R}
    (hα : α = lam + mu) (hβ : β = lam * mu) :
    (mu - lam) ^ 2 = α ^ 2 - 4 * β := by
  subst hα hβ; ring

/-- Any generalized Rota–Baxter operator $P$ of weights $(\alpha, \beta)$ with Vieta factorization
$\alpha = \lambda + \mu$, $\beta = \lambda \mu$ induces a homothetic Rota–Baxter system
$(P + \lambda\,\mathrm{id}_A, P + \mu\,\mathrm{id}_A, \mu - \lambda)$. -/
theorem IsGenRotaBaxterOperator.isHomotheticRotaBaxterSystem {α β lam mu : R} {P : A →ₗ[R] A}
    (hP : IsGenRotaBaxterOperator α β P) (hα : α = lam + mu) (hβ : β = lam * mu) :
    IsHomotheticRotaBaxterSystem (P + lam • LinearMap.id) (P + mu • LinearMap.id)
      (DoubleHomothetism.scalar (mu - lam)) := by
  refine ⟨hP.isRotaBaxterSystem hα hβ, fun a ↦ ?_⟩
  simp only [DoubleHomothetism.scalar_rightOp_apply, DoubleHomothetism.scalar_leftOp_apply,
    DoubleHomothetism.scalar_sandwichOp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, ← smul_sub]
  have hsub : P a + mu • a - (P a + lam • a) = (mu - lam) • a := by
    rw [sub_smul]; abel
  rw [hsub, mul_smul]

/-- Bundled `HomotheticRotaBaxterSystem` induced by a generalized Rota–Baxter operator $P$ of
weights $(\alpha, \beta)$ with $\alpha = \lambda + \mu$ and $\beta = \lambda \mu$. -/
def GenRotaBaxterOperator.toHomotheticRotaBaxterSystem {α β : R} (P : GenRotaBaxterOperator α β A)
    (lam mu : R) (hα : α = lam + mu) (hβ : β = lam * mu) :
    HomotheticRotaBaxterSystem R A :=
  HomotheticRotaBaxterSystem.ofIsHomotheticRotaBaxterSystem
    (P.toLinearMap + lam • LinearMap.id) (P.toLinearMap + mu • LinearMap.id)
    (DoubleHomothetism.scalar (mu - lam))
    (P.isGenRotaBaxterOperator.isHomotheticRotaBaxterSystem hα hβ)

@[simp, grind =]
lemma GenRotaBaxterOperator.toHomotheticRotaBaxterSystem_fstOp {α β : R}
    (P : GenRotaBaxterOperator α β A) (lam mu : R) (hα : α = lam + mu) (hβ : β = lam * mu) :
    (P.toHomotheticRotaBaxterSystem lam mu hα hβ).fstOp = P.toLinearMap + lam • LinearMap.id := rfl

@[simp, grind =]
lemma GenRotaBaxterOperator.toHomotheticRotaBaxterSystem_sndOp {α β : R}
    (P : GenRotaBaxterOperator α β A) (lam mu : R) (hα : α = lam + mu) (hβ : β = lam * mu) :
    (P.toHomotheticRotaBaxterSystem lam mu hα hβ).sndOp = P.toLinearMap + mu • LinearMap.id := rfl

@[simp, grind =]
lemma GenRotaBaxterOperator.toHomotheticRotaBaxterSystem_homothetism {α β : R}
    (P : GenRotaBaxterOperator α β A) (lam mu : R) (hα : α = lam + mu) (hβ : β = lam * mu) :
    (P.toHomotheticRotaBaxterSystem lam mu hα hβ).homothetism =
      DoubleHomothetism.scalar (mu - lam) := rfl

end DiscriminantHomothetism

section InvertibleTwoDiscriminant

variable {R A : Type*} [CommRing R] [Invertible (2 : R)] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Over a commutative ring in which $2$ is invertible, any square root $\gamma \in R$ of the
discriminant $\alpha^2 - 4\beta$ yields Vieta roots $\lambda = \frac{1}{2}(\alpha - \gamma)$ and
$\mu = \frac{1}{2}(\alpha + \gamma)$ with $\alpha = \lambda + \mu$, $\beta = \lambda \mu$, and
$\mu - \lambda = \gamma$. -/
theorem vieta_of_sq_eq_discriminant {α β γ : R} (hγ : γ ^ 2 = α ^ 2 - 4 * β) :
    let lam := ⅟(2 : R) * (α - γ)
    let mu := ⅟(2 : R) * (α + γ)
    α = lam + mu ∧ β = lam * mu ∧ mu - lam = γ := by
  have h2 : ⅟(2 : R) * (2 : R) = 1 := invOf_mul_self (2 : R)
  refine ⟨?_, ?_, ?_⟩
  · calc α = 1 * α := (one_mul α).symm
      _ = (⅟(2 : R) * 2) * α := by rw [h2]
      _ = ⅟(2 : R) * (α - γ) + ⅟(2 : R) * (α + γ) := by ring
  · calc β = 1 * (1 * β) := by ring
      _ = (⅟(2 : R) * 2) * ((⅟(2 : R) * 2) * β) := by rw [h2]
      _ = (⅟(2 : R) * ⅟(2 : R)) * (4 * β) := by ring
      _ = (⅟(2 : R) * ⅟(2 : R)) * (α ^ 2 - (α ^ 2 - 4 * β)) := by ring
      _ = (⅟(2 : R) * ⅟(2 : R)) * (α ^ 2 - γ ^ 2) := by rw [hγ]
      _ = (⅟(2 : R) * (α - γ)) * (⅟(2 : R) * (α + γ)) := by ring
  · calc ⅟(2 : R) * (α + γ) - ⅟(2 : R) * (α - γ)
        = (⅟(2 : R) * 2) * γ := by ring
      _ = γ := by rw [h2, one_mul]

/-- When $2$ is invertible in $R$ and $\gamma^2 = \alpha^2 - 4\beta$, any generalized Rota–Baxter
operator $P$ of weights $(\alpha, \beta)$ lifts to a homothetic Rota–Baxter system with scalar
homothetism $\gamma$. -/
theorem IsGenRotaBaxterOperator.isHomotheticRotaBaxterSystem_of_sq_eq {α β γ : R} {P : A →ₗ[R] A}
    (hP : IsGenRotaBaxterOperator α β P) (hγ : γ ^ 2 = α ^ 2 - 4 * β) :
    IsHomotheticRotaBaxterSystem
      (P + (⅟(2 : R) * (α - γ)) • LinearMap.id)
      (P + (⅟(2 : R) * (α + γ)) • LinearMap.id)
      (DoubleHomothetism.scalar γ) := by
  obtain ⟨hα, hβ, hdiff⟩ := vieta_of_sq_eq_discriminant hγ
  have h := hP.isHomotheticRotaBaxterSystem hα hβ
  rwa [hdiff] at h

/-- Bundled `HomotheticRotaBaxterSystem` constructed directly from a discriminant root
$\gamma^2 = \alpha^2 - 4\beta$ when $2$ is invertible in $R$. -/
def GenRotaBaxterOperator.toHomotheticOfSqEq {α β : R} (P : GenRotaBaxterOperator α β A) (γ : R)
    (hγ : γ ^ 2 = α ^ 2 - 4 * β) : HomotheticRotaBaxterSystem R A :=
  HomotheticRotaBaxterSystem.ofIsHomotheticRotaBaxterSystem
    (P.toLinearMap + (⅟(2 : R) * (α - γ)) • LinearMap.id)
    (P.toLinearMap + (⅟(2 : R) * (α + γ)) • LinearMap.id)
    (DoubleHomothetism.scalar γ)
    (P.isGenRotaBaxterOperator.isHomotheticRotaBaxterSystem_of_sq_eq hγ)

end InvertibleTwoDiscriminant

section FieldAndRealDiscriminant

/-- Over a field $K$ of characteristic $\ne 2$, any square root $\gamma \in K$ of
$\alpha^2 - 4\beta$ lifts a generalized Rota–Baxter operator $P$ to the homothetic Rota–Baxter
system $(P + \frac{\alpha - \gamma}{2}\mathrm{id}, P + \frac{\alpha + \gamma}{2}\mathrm{id},
\gamma)$. -/
theorem IsGenRotaBaxterOperator.isHomotheticRotaBaxterSystem_field_of_sq_eq
    {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    {α β γ : K} {P : A →ₗ[K] A} (h2 : (2 : K) ≠ 0)
    (hP : IsGenRotaBaxterOperator α β P) (hγ : γ ^ 2 = α ^ 2 - 4 * β) :
    IsHomotheticRotaBaxterSystem
      (P + ((α - γ) / 2) • LinearMap.id)
      (P + ((α + γ) / 2) • LinearMap.id)
      (DoubleHomothetism.scalar γ) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  have hsub : (α - γ) / 2 = ⅟(2 : K) * (α - γ) := by rw [invOf_eq_inv, div_eq_inv_mul]
  have hadd : (α + γ) / 2 = ⅟(2 : K) * (α + γ) := by rw [invOf_eq_inv, div_eq_inv_mul]
  rw [hsub, hadd]
  exact hP.isHomotheticRotaBaxterSystem_of_sq_eq hγ

section RealSqrt

variable {A : Type*} [NonUnitalRing A] [Module ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]

/-- Over $\mathbb{R}$, when $\alpha = \lambda + \mu$, $\beta = \lambda \mu$, and $\lambda \le \mu$,
we have $\mu - \lambda = +\sqrt{\alpha^2 - 4\beta}$ and $(P + \lambda\,\mathrm{id},
P + \mu\,\mathrm{id}, +\sqrt{\alpha^2 - 4\beta})$ is a homothetic Rota–Baxter system. -/
theorem IsGenRotaBaxterOperator.isHomotheticRotaBaxterSystem_real_sqrt_of_le
    {α β lam mu : ℝ} {P : A →ₗ[ℝ] A} (hP : IsGenRotaBaxterOperator α β P)
    (hα : α = lam + mu) (hβ : β = lam * mu) (hle : lam ≤ mu) :
    mu - lam = Real.sqrt (α ^ 2 - 4 * β) ∧
      IsHomotheticRotaBaxterSystem (P + lam • LinearMap.id) (P + mu • LinearMap.id)
        (DoubleHomothetism.scalar (Real.sqrt (α ^ 2 - 4 * β))) := by
  have hsq : α ^ 2 - 4 * β = (mu - lam) ^ 2 :=
    (IsGenRotaBaxterOperator.sub_sq_eq_discriminant hα hβ).symm
  have hrt : mu - lam = Real.sqrt (α ^ 2 - 4 * β) := by
    rw [hsq, Real.sqrt_sq (sub_nonneg.mpr hle)]
  exact ⟨hrt, hrt ▸ hP.isHomotheticRotaBaxterSystem hα hβ⟩

/-- Over $\mathbb{R}$, when $\alpha = \lambda + \mu$, $\beta = \lambda \mu$, and $\mu \le \lambda$,
we have $\mu - \lambda = -\sqrt{\alpha^2 - 4\beta}$ and $(P + \lambda\,\mathrm{id},
P + \mu\,\mathrm{id}, -\sqrt{\alpha^2 - 4\beta})$ is a homothetic Rota–Baxter system. -/
theorem IsGenRotaBaxterOperator.isHomotheticRotaBaxterSystem_real_neg_sqrt_of_le
    {α β lam mu : ℝ} {P : A →ₗ[ℝ] A} (hP : IsGenRotaBaxterOperator α β P)
    (hα : α = lam + mu) (hβ : β = lam * mu) (hle : mu ≤ lam) :
    mu - lam = -Real.sqrt (α ^ 2 - 4 * β) ∧
      IsHomotheticRotaBaxterSystem (P + lam • LinearMap.id) (P + mu • LinearMap.id)
        (DoubleHomothetism.scalar (-Real.sqrt (α ^ 2 - 4 * β))) := by
  have hsq : α ^ 2 - 4 * β = (mu - lam) ^ 2 :=
    (IsGenRotaBaxterOperator.sub_sq_eq_discriminant hα hβ).symm
  have hrt : mu - lam = -Real.sqrt (α ^ 2 - 4 * β) := by
    rw [hsq, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle), neg_neg]
  exact ⟨hrt, hrt ▸ hP.isHomotheticRotaBaxterSystem hα hβ⟩

end RealSqrt

end FieldAndRealDiscriminant

/-! ### 3. $\mathrm{Dyck}^m$-algebras from homothetic Rota–Baxter systems -/

namespace HomotheticRotaBaxterSystem

section DyckConstruction

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The $(m + 1)$-tuple of $R$-bilinear operations $\ast_0, \ldots, \ast_m : A \to_R A \to_R A$
associated to a homothetic Rota–Baxter system $H = (A, R, S, \sigma)$:
- $a \ast_0 b = R(a) b$,
- $a \ast_i b = (-1)^{i+1} (a \sigma b)$ for $0 < i < m$,
- $a \ast_m b = a S(b) - a \sigma b$ if $m$ is even ($m \ge 1$), and $a S(b)$ if $m$ is odd. -/
def dyckOps (H : HomotheticRotaBaxterSystem R A) (m : ℕ) (i : Fin (m + 1)) :
    A →ₗ[R] A →ₗ[R] A :=
  if i.val = 0 then
    H.toRotaBaxterSystem.dendriformAlgebra.succ
  else if i.val < m then
    ((-1 : R) ^ (i.val + 1)) • H.homothetism.middleMul
  else if Even m then
    H.toRotaBaxterSystem.dendriformAlgebra.prec - H.homothetism.middleMul
  else
    H.toRotaBaxterSystem.dendriformAlgebra.prec

@[simp, grind =]
lemma dyckOps_zero_apply (H : HomotheticRotaBaxterSystem R A) (m : ℕ) (a b : A) :
    H.dyckOps m 0 a b = H.fstOp a * b := rfl

/-- Evaluation of `dyckOps` at an interior index $0 < i < m$. -/
@[grind =]
theorem dyckOps_mid_apply (H : HomotheticRotaBaxterSystem R A) {m : ℕ} {i : Fin (m + 1)}
    (hi₀ : (0 : Fin (m + 1)) < i) (hiₘ : i < Fin.last m) (a b : A) :
    H.dyckOps m i a b = ((-1 : R) ^ (i.val + 1)) • H.homothetism.middleMul a b := by
  have hne : i.val ≠ 0 := Nat.ne_of_gt hi₀
  have hlt : i.val < m := hiₘ
  simp only [dyckOps, hne, ↓reduceIte, hlt, LinearMap.smul_apply]

/-- Evaluation of `dyckOps` at `Fin.last m` when $1 \le m$. -/
theorem dyckOps_last_apply (H : HomotheticRotaBaxterSystem R A) {m : ℕ} (hm : 1 ≤ m) (a b : A) :
    H.dyckOps m (Fin.last m) a b =
      if Even m then a * H.sndOp b - H.homothetism.middleMul a b else a * H.sndOp b := by
  have hne : (Fin.last m).val ≠ 0 := Nat.ne_of_gt hm
  have hlt : ¬ (Fin.last m).val < m := Nat.lt_irrefl m
  simp only [dyckOps, hne, ↓reduceIte, hlt]
  split_ifs <;> rfl

/-- Evaluation of `dyckOps` at `Fin.last m` when $m$ is odd. -/
@[grind =]
theorem dyckOps_last_apply_of_odd (H : HomotheticRotaBaxterSystem R A) {m : ℕ} (hm : Odd m)
    (a b : A) :
    H.dyckOps m (Fin.last m) a b = a * H.sndOp b := by
  have hm1 : 1 ≤ m := by obtain ⟨k, rfl⟩ := hm; omega
  rw [H.dyckOps_last_apply hm1 a b, ite_eq_right (Nat.not_even_iff_odd.mpr hm)]

/-- Evaluation of `dyckOps` at `Fin.last m` when $1 \le m$ and $m$ is even. -/
@[grind =]
theorem dyckOps_last_apply_of_even (H : HomotheticRotaBaxterSystem R A) {m : ℕ} (hm : 1 ≤ m)
    (he : Even m) (a b : A) :
    H.dyckOps m (Fin.last m) a b = a * H.sndOp b - H.homothetism.middleMul a b := by
  rw [H.dyckOps_last_apply hm a b, ite_eq_left he]

/-- Over a field $K$ of characteristic $\ne 2$, `dyckOps` at `Fin.last m` ($1 \le m$) agrees with
the half-integer formula $a S(b) - \frac{1 + (-1)^m}{2} (a \sigma b)$. -/
theorem dyckOps_last_eq_div_two {K B : Type*} [Field K] [NonUnitalRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B] (H : HomotheticRotaBaxterSystem K B) {m : ℕ}
    (h2 : (2 : K) ≠ 0) (hm : 1 ≤ m) (a b : B) :
    H.dyckOps m (Fin.last m) a b =
      a * H.sndOp b - ((1 + (-1 : K) ^ m) / 2) • H.homothetism.middleMul a b := by
  rcases Nat.even_or_odd m with he | ho
  · rw [H.dyckOps_last_apply_of_even hm he, he.neg_one_pow]
    have h11 : ((1 : K) + 1) / 2 = 1 := by
      rw [show (1 : K) + 1 = 2 by ring, div_self h2]
    rw [h11, one_smul]
  · rw [H.dyckOps_last_apply_of_odd ho, ho.neg_one_pow, add_neg_cancel, zero_div, zero_smul,
      sub_zero]

/-- Key homothetic middle-product identity $a \sigma (R(b) c) = (a S(b) - a \sigma b) \sigma c$. -/
theorem middleMul_fstOp_mul_eq (H : HomotheticRotaBaxterSystem R A) (a b c : A) :
    H.homothetism.middleMul a (H.fstOp b * c) =
      H.homothetism.middleMul (a * H.sndOp b - H.homothetism.middleMul a b) c := by
  calc H.homothetism.middleMul a (H.fstOp b * c)
      = a * H.homothetism.leftOp (H.fstOp b * c) :=
        H.homothetism.middleMul_eq_mul_leftOp a (H.fstOp b * c)
    _ = (a * H.homothetism.leftOp (H.fstOp b)) * c := by
        rw [H.homothetism.leftOp_mul, mul_assoc]
    _ = (a * H.homothetism.rightOp (H.sndOp b - H.homothetism.leftOp b)) * c := by
        rw [H.rightOp_sub_leftOp_eq b]
    _ = H.homothetism.rightOp (a * (H.sndOp b - H.homothetism.leftOp b)) * c := by
        rw [H.homothetism.rightOp_mul]
    _ = H.homothetism.middleMul (a * H.sndOp b - H.homothetism.middleMul a b) c := by
        rw [mul_sub, ← H.homothetism.middleMul_eq_mul_leftOp a b]; rfl

/-- Key odd-index middle-product identity
$a \sigma (R(b) c + b \sigma c) = (a S(b)) \sigma c$. -/
theorem middleMul_fstOp_mul_add_middleMul_eq (H : HomotheticRotaBaxterSystem R A) (a b c : A) :
    H.homothetism.middleMul a (H.fstOp b * c + H.homothetism.middleMul b c) =
      H.homothetism.middleMul (a * H.sndOp b) c := by
  rw [map_add, H.middleMul_fstOp_mul_eq a b c, H.homothetism.middleMul_assoc a b c,
    ← LinearMap.map_add₂, sub_add_cancel]

private lemma sum_Ico_neg_one_pow_succ (u v : ℕ) (huv : u ≤ v) :
    (∑ k ∈ Finset.Ico u v, (-1 : R) ^ (k + 1)) =
      if Odd (v - u) then (-1 : R) ^ (u + 1) else 0 := by
  induction v, huv using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, Nat.sub_self, Nat.not_odd_zero, ↓reduceIte]
  | succ k huk ih =>
    rw [Finset.sum_Ico_succ_top huk, ih, Nat.succ_sub huk, Nat.succ_eq_add_one]
    have hk : k + 1 = (u + 1) + (k - u) := by omega
    rw [hk, pow_add (-1 : R) (u + 1) (k - u)]
    rcases Nat.even_or_odd (k - u) with he | ho
    · rw [ite_eq_right (Nat.not_odd_iff_even.mpr he), ite_eq_left he.add_one, he.neg_one_pow,
        mul_one, zero_add]
    · rw [ite_eq_left ho, ite_eq_right (Nat.not_odd_iff_even.mpr ho.add_one), ho.neg_one_pow]
      ring

private lemma sum_dyckOps_univ (H : HomotheticRotaBaxterSystem R A) {m : ℕ} (hm : 1 ≤ m)
    (a b : A) :
    (∑ i : Fin (m + 1), H.dyckOps m i a b) = H.fstOp a * b + a * H.sndOp b := by
  have h0_ne : (0 : Fin (m + 1)) ≠ Fin.last m := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at hv; omega
  have hlast_mem : Fin.last m ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0 :=
    Finset.mem_erase.mpr ⟨h0_ne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1))),
    ← Finset.add_sum_erase _ _ hlast_mem]
  let S₀ : Finset (Fin (m + 1)) :=
    ((Finset.univ : Finset (Fin (m + 1))).erase 0).erase (Fin.last m)
  have hmid : (∑ k ∈ S₀, H.dyckOps m k a b) =
      (∑ k ∈ S₀, (-1 : R) ^ (k.val + 1)) • H.homothetism.middleMul a b := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_ne_last : k ≠ Fin.last m := (Finset.mem_erase.mp hk).1
    have hk_ne_zero : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    exact H.dyckOps_mid_apply (Fin.pos_iff_ne_zero.mpr hk_ne_zero)
      (lt_of_le_of_ne (Fin.le_last k) hk_ne_last) a b
  have hmap : S₀.map Fin.valEmbedding = Finset.Ico 1 m := by
    ext n
    simp only [S₀, Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨k, ⟨hk_last, hk_zero⟩, rfl⟩
      have h1 : k.val ≠ m := fun h ↦ hk_last (Fin.ext h)
      have h2 : k.val ≠ 0 := fun h ↦ hk_zero (Fin.ext h)
      have h3 : k.val < m + 1 := k.isLt
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨⟨n, by omega⟩, ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩, rfl⟩
  have hcoef : (∑ k ∈ S₀, (-1 : R) ^ (k.val + 1)) = if Odd (m - 1) then 1 else 0 := by
    have hsum_eq : (∑ k ∈ S₀, (-1 : R) ^ (k.val + 1)) =
        ∑ n ∈ S₀.map Fin.valEmbedding, (-1 : R) ^ (n + 1) :=
      (Finset.sum_map S₀ Fin.valEmbedding (fun n ↦ (-1 : R) ^ (n + 1))).symm
    rw [hsum_eq, hmap, sum_Ico_neg_one_pow_succ 1 m hm]
    norm_num
  change H.dyckOps m 0 a b + (H.dyckOps m (Fin.last m) a b + ∑ k ∈ S₀, H.dyckOps m k a b) = _
  rw [H.dyckOps_zero_apply, hmid, hcoef]
  rcases Nat.even_or_odd m with he | ho
  · have hod : Odd (m - 1) := by obtain ⟨t, ht⟩ := he; refine ⟨t - 1, ?_⟩; omega
    rw [H.dyckOps_last_apply_of_even hm he, ite_eq_left hod, one_smul, sub_add_cancel]
  · have hnod : ¬ Odd (m - 1) := by
      obtain ⟨t, ht⟩ := ho; rw [Nat.not_odd_iff_even]; exact ⟨t, by omega⟩
    rw [H.dyckOps_last_apply_of_odd ho, ite_eq_right hnod, zero_smul, add_zero]

private lemma sum_dyckOps_Iic (H : HomotheticRotaBaxterSystem R A) {m : ℕ} {i : Fin (m + 1)}
    (hiₘ : i < Fin.last m) (b c : A) :
    (∑ k ∈ Finset.Iic i, H.dyckOps m k b c) =
      if Odd i.val then H.fstOp b * c + H.homothetism.middleMul b c else H.fstOp b * c := by
  have h0_mem : (0 : Fin (m + 1)) ∈ Finset.Iic i := Finset.mem_Iic.mpr (Fin.zero_le i)
  rw [← Finset.add_sum_erase _ _ h0_mem]
  let S₁ : Finset (Fin (m + 1)) := (Finset.Iic i).erase 0
  have hmid : (∑ k ∈ S₁, H.dyckOps m k b c) =
      (∑ k ∈ S₁, (-1 : R) ^ (k.val + 1)) • H.homothetism.middleMul b c := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_ne_zero : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hk_le : k ≤ i := Finset.mem_Iic.mp (Finset.mem_erase.mp hk).2
    exact H.dyckOps_mid_apply (Fin.pos_iff_ne_zero.mpr hk_ne_zero) (lt_of_le_of_lt hk_le hiₘ) b c
  have hmap : S₁.map Fin.valEmbedding = Finset.Ico 1 (i.val + 1) := by
    ext n
    simp only [S₁, Finset.mem_map, Finset.mem_erase, Finset.mem_Iic, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    constructor
    · rintro ⟨k, ⟨hk0, hki⟩, rfl⟩
      have hne : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      have hle : k.val ≤ i.val := hki
      omega
    · rintro ⟨h1, h2⟩
      have hi_lt : i.val < m + 1 := i.isLt
      exact ⟨⟨n, by omega⟩, ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
        Nat.lt_succ_iff.mp h2⟩, rfl⟩
  have h1le : 1 ≤ i.val + 1 := Nat.le_add_left 1 i.val
  have hcoef : (∑ k ∈ S₁, (-1 : R) ^ (k.val + 1)) = if Odd i.val then 1 else 0 := by
    have hsum_eq : (∑ k ∈ S₁, (-1 : R) ^ (k.val + 1)) =
        ∑ n ∈ S₁.map Fin.valEmbedding, (-1 : R) ^ (n + 1) :=
      (Finset.sum_map S₁ Fin.valEmbedding (fun n ↦ (-1 : R) ^ (n + 1))).symm
    rw [hsum_eq, hmap, sum_Ico_neg_one_pow_succ 1 (i.val + 1) h1le, Nat.add_sub_cancel]
    norm_num
  change H.dyckOps m 0 b c + ∑ k ∈ S₁, H.dyckOps m k b c = _
  rw [H.dyckOps_zero_apply, hmid, hcoef]
  split_ifs
  · rw [one_smul]
  · rw [zero_smul, add_zero]

private lemma sum_dyckOps_Ici (H : HomotheticRotaBaxterSystem R A) {m : ℕ} {i : Fin (m + 1)}
    (hi₀ : (0 : Fin (m + 1)) < i) (hiₘ : i < Fin.last m) (a b : A) :
    (∑ k ∈ Finset.Ici i, H.dyckOps m k a b) =
      if Odd i.val then a * H.sndOp b else a * H.sndOp b - H.homothetism.middleMul a b := by
  have hm : 1 ≤ m := by have : 0 < i.val := hi₀; have : i.val < m := hiₘ; omega
  have hlast_mem : Fin.last m ∈ Finset.Ici i := Finset.mem_Ici.mpr (Fin.le_last i)
  rw [← Finset.add_sum_erase _ _ hlast_mem]
  let S₂ : Finset (Fin (m + 1)) := (Finset.Ici i).erase (Fin.last m)
  have hmid : (∑ k ∈ S₂, H.dyckOps m k a b) =
      (∑ k ∈ S₂, (-1 : R) ^ (k.val + 1)) • H.homothetism.middleMul a b := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_ne_last : k ≠ Fin.last m := (Finset.mem_erase.mp hk).1
    have hk_ge : i ≤ k := Finset.mem_Ici.mp (Finset.mem_erase.mp hk).2
    exact H.dyckOps_mid_apply (lt_of_lt_of_le hi₀ hk_ge)
      (lt_of_le_of_ne (Fin.le_last k) hk_ne_last) a b
  have hmap : S₂.map Fin.valEmbedding = Finset.Ico i.val m := by
    ext n
    simp only [S₂, Finset.mem_map, Finset.mem_erase, Finset.mem_Ici, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    constructor
    · rintro ⟨k, ⟨hkl, hki⟩, rfl⟩
      have hne : k.val ≠ m := fun h ↦ hkl (Fin.ext h)
      have hlt : k.val < m + 1 := k.isLt
      have hge : i.val ≤ k.val := hki
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨⟨n, by omega⟩,
        ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, h1⟩, rfl⟩
  have hile : i.val ≤ m := Nat.le_of_lt hiₘ
  have hcoef : (∑ k ∈ S₂, (-1 : R) ^ (k.val + 1)) =
      if Odd (m - i.val) then (-1 : R) ^ (i.val + 1) else 0 := by
    have hsum_eq : (∑ k ∈ S₂, (-1 : R) ^ (k.val + 1)) =
        ∑ n ∈ S₂.map Fin.valEmbedding, (-1 : R) ^ (n + 1) :=
      (Finset.sum_map S₂ Fin.valEmbedding (fun n ↦ (-1 : R) ^ (n + 1))).symm
    rw [hsum_eq, hmap, sum_Ico_neg_one_pow_succ i.val m hile]
  change H.dyckOps m (Fin.last m) a b + ∑ k ∈ S₂, H.dyckOps m k a b = _
  rw [hmid, hcoef]
  rcases Nat.even_or_odd m with he | ho <;> rcases Nat.even_or_odd i.val with hei | hoi
  · have hnod : ¬ Odd (m - i.val) := by
      rw [Nat.not_odd_iff_even]
      obtain ⟨s, hs⟩ := he; obtain ⟨t, ht⟩ := hei
      exact ⟨s - t, by omega⟩
    rw [H.dyckOps_last_apply_of_even hm he, ite_eq_right hnod,
      ite_eq_right (Nat.not_odd_iff_even.mpr hei), zero_smul, add_zero]
  · have hod : Odd (m - i.val) := by
      obtain ⟨s, hs⟩ := he; obtain ⟨t, ht⟩ := hoi
      exact ⟨s - t - 1, by omega⟩
    rw [H.dyckOps_last_apply_of_even hm he, ite_eq_left hod, ite_eq_left hoi,
      hoi.add_one.neg_one_pow, one_smul, sub_add_cancel]
  · have hod : Odd (m - i.val) := by
      obtain ⟨s, hs⟩ := ho; obtain ⟨t, ht⟩ := hei
      exact ⟨s - t, by omega⟩
    rw [H.dyckOps_last_apply_of_odd ho, ite_eq_left hod,
      ite_eq_right (Nat.not_odd_iff_even.mpr hei), hei.add_one.neg_one_pow, neg_one_smul,
      sub_eq_add_neg]
  · have hnod : ¬ Odd (m - i.val) := by
      rw [Nat.not_odd_iff_even]
      obtain ⟨s, hs⟩ := ho; obtain ⟨t, ht⟩ := hoi
      exact ⟨s - t, by omega⟩
    rw [H.dyckOps_last_apply_of_odd ho, ite_eq_right hnod, ite_eq_left hoi, zero_smul, add_zero]

/-- Brzeziński's $\mathrm{Dyck}^m$-algebra theorem: for every homothetic Rota–Baxter system $H$ on
an associative $R$-ring $A$ and every integer $m \ge 1$, the operations `H.dyckOps m` satisfy all
four $\mathrm{Dyck}^m$-algebra axiom families. -/
theorem isDyckAlgebra (H : HomotheticRotaBaxterSystem R A) {m : ℕ} (hm : 1 ≤ m) :
    IsDyckAlgebra m (H.dyckOps m) := by
  rw [isDyckAlgebra_iff]
  refine ⟨fun i j hij a b c ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_, fun i hi₀ hiₘ a b c ↦ ?_⟩
  · have hj₀ : (0 : Fin (m + 1)) < j := lt_of_le_of_lt (Fin.zero_le i) hij
    have hiₘ : i < Fin.last m := lt_of_lt_of_le hij (Fin.le_last j)
    by_cases hi₀ : i = 0
    · subst hi₀
      by_cases hjₘ : j = Fin.last m
      · subst hjₘ
        rcases Nat.even_or_odd m with he | ho
        · rw [H.dyckOps_zero_apply, H.dyckOps_last_apply_of_even hm he,
            H.dyckOps_last_apply_of_even hm he, H.dyckOps_zero_apply, mul_sub, mul_assoc,
            H.homothetism.mul_middleMul]
        · rw [H.dyckOps_zero_apply, H.dyckOps_last_apply_of_odd ho,
            H.dyckOps_last_apply_of_odd ho, H.dyckOps_zero_apply, mul_assoc]
      · have hj_lt : j < Fin.last m := lt_of_le_of_ne (Fin.le_last j) hjₘ
        rw [H.dyckOps_zero_apply, H.dyckOps_mid_apply hj₀ hj_lt, H.dyckOps_mid_apply hj₀ hj_lt,
          H.dyckOps_zero_apply, mul_smul_comm, H.homothetism.mul_middleMul]
    · have hi_pos : (0 : Fin (m + 1)) < i := Fin.pos_iff_ne_zero.mpr hi₀
      by_cases hjₘ : j = Fin.last m
      · subst hjₘ
        rcases Nat.even_or_odd m with he | ho
        · rw [H.dyckOps_mid_apply hi_pos hiₘ, H.dyckOps_last_apply_of_even hm he,
            H.dyckOps_last_apply_of_even hm he, H.dyckOps_mid_apply hi_pos hiₘ, map_sub,
            smul_mul_assoc, LinearMap.map_smul₂, H.homothetism.middleMul_mul,
            H.homothetism.middleMul_assoc, smul_sub]
        · rw [H.dyckOps_mid_apply hi_pos hiₘ, H.dyckOps_last_apply_of_odd ho,
            H.dyckOps_last_apply_of_odd ho, H.dyckOps_mid_apply hi_pos hiₘ, smul_mul_assoc,
            H.homothetism.middleMul_mul]
      · have hj_lt : j < Fin.last m := lt_of_le_of_ne (Fin.le_last j) hjₘ
        rw [H.dyckOps_mid_apply hi_pos hiₘ, H.dyckOps_mid_apply hj₀ hj_lt,
          H.dyckOps_mid_apply hj₀ hj_lt, H.dyckOps_mid_apply hi_pos hiₘ, map_smul,
          LinearMap.map_smul₂, smul_smul, smul_smul, mul_comm ((-1 : R) ^ (i.val + 1)),
          H.homothetism.middleMul_assoc]
  · rw [H.sum_dyckOps_univ hm a b, H.dyckOps_zero_apply, H.dyckOps_zero_apply,
      H.dyckOps_zero_apply, ← mul_assoc, H.fstOp_mul_fstOp a b]
  · rw [H.sum_dyckOps_univ hm b c]
    rcases Nat.even_or_odd m with he | ho
    · rw [H.dyckOps_last_apply_of_even hm he, H.dyckOps_last_apply_of_even hm he,
        H.dyckOps_last_apply_of_even hm he, ← H.sndOp_mul_sndOp b c, map_add,
        H.middleMul_fstOp_mul_eq a b c, sub_mul, ← mul_assoc,
        H.homothetism.middleMul_mul a b (H.sndOp c)]
      abel
    · rw [H.dyckOps_last_apply_of_odd ho, H.dyckOps_last_apply_of_odd ho,
        H.dyckOps_last_apply_of_odd ho, ← H.sndOp_mul_sndOp b c, mul_assoc]
  · rw [H.dyckOps_mid_apply hi₀ hiₘ, H.dyckOps_mid_apply hi₀ hiₘ,
      H.sum_dyckOps_Iic hiₘ b c, H.sum_dyckOps_Ici hi₀ hiₘ a b]
    split_ifs with hoi
    · exact congrArg ((-1 : R) ^ (i.val + 1) • ·) (H.middleMul_fstOp_mul_add_middleMul_eq a b c)
    · exact congrArg ((-1 : R) ^ (i.val + 1) • ·) (H.middleMul_fstOp_mul_eq a b c)

/-- Bundled `DyckAlgebra R m A` associated to a homothetic Rota–Baxter system $H$ for $1 \le m$. -/
def dyckAlgebra (H : HomotheticRotaBaxterSystem R A) (m : ℕ) (hm : 1 ≤ m) : DyckAlgebra R m A :=
  DyckAlgebra.ofIsDyckAlgebra (H.dyckOps m) (H.isDyckAlgebra hm)

@[simp, grind =]
lemma dyckAlgebra_ops (H : HomotheticRotaBaxterSystem R A) (m : ℕ) (hm : 1 ≤ m) :
    (H.dyckAlgebra m hm).ops = H.dyckOps m := rfl

/-- Successor-indexed `DyckAlgebra R (n + 1) A` induced by $H$ for any $n \in \mathbb{N}$. -/
def dyckAlgebraSucc (H : HomotheticRotaBaxterSystem R A) (n : ℕ) : DyckAlgebra R (n + 1) A :=
  H.dyckAlgebra (n + 1) (Nat.le_add_left 1 n)

@[simp, grind =]
lemma dyckAlgebraSucc_ops (H : HomotheticRotaBaxterSystem R A) (n : ℕ) :
    (H.dyckAlgebraSucc n).ops = H.dyckOps (n + 1) := rfl

/-- For every $m \ge 1$, the total associative product $\sum_{i=0}^m a \ast_i b$ of
`H.dyckAlgebra m hm` equals $R(a) b + a S(b)$, independent of $m$ and $\sigma$. -/
@[grind =]
theorem dyckAlgebra_totalMul_apply (H : HomotheticRotaBaxterSystem R A) {m : ℕ} (hm : 1 ≤ m)
    (a b : A) :
    (H.dyckAlgebra m hm).totalMul a b = H.fstOp a * b + a * H.sndOp b := by
  rw [DyckAlgebra.totalMul_apply]
  exact H.sum_dyckOps_univ hm a b

/-- At $m = 1$, `DyckAlgebra.oneEquivDendriform` identifies `H.dyckAlgebra 1 le_rfl` with the
dendriform algebra `H.toRotaBaxterSystem.dendriformAlgebra` ($a \prec b = a S(b)$,
$a \succ b = R(a) b$). -/
@[simp, grind =]
theorem oneEquivDendriform_dyckAlgebra_one (H : HomotheticRotaBaxterSystem R A) :
    DyckAlgebra.oneEquivDendriform (H.dyckAlgebra 1 le_rfl) =
      H.toRotaBaxterSystem.dendriformAlgebra := by
  ext a b
  · change H.dyckOps 1 (Fin.last 1) a b = a * H.sndOp b
    exact H.dyckOps_last_apply_of_odd ⟨0, rfl⟩ a b
  · rfl

/-- Non-unital ring homomorphism `(H.dyckAlgebra m hm).Assoc →ₙ+* A` induced by `H.fstOp`. -/
def fstDyckAssocMulHom (H : HomotheticRotaBaxterSystem R A) (m : ℕ) (hm : 1 ≤ m) :
    (H.dyckAlgebra m hm).Assoc →ₙ+* A where
  toFun x := H.fstOp x.val
  map_mul' x y := by
    rw [DyckAlgebra.Assoc.mul_val, H.dyckAlgebra_totalMul_apply hm, ← H.fstOp_mul_fstOp]
  map_zero' := map_zero H.fstOp
  map_add' x y := map_add H.fstOp x.val y.val

@[simp, grind =]
lemma fstDyckAssocMulHom_apply (H : HomotheticRotaBaxterSystem R A) (m : ℕ) (hm : 1 ≤ m)
    (x : (H.dyckAlgebra m hm).Assoc) :
    H.fstDyckAssocMulHom m hm x = H.fstOp x.val := rfl

/-- Non-unital ring homomorphism `(H.dyckAlgebra m hm).Assoc →ₙ+* A` induced by `H.sndOp`. -/
def sndDyckAssocMulHom (H : HomotheticRotaBaxterSystem R A) (m : ℕ) (hm : 1 ≤ m) :
    (H.dyckAlgebra m hm).Assoc →ₙ+* A where
  toFun x := H.sndOp x.val
  map_mul' x y := by
    rw [DyckAlgebra.Assoc.mul_val, H.dyckAlgebra_totalMul_apply hm, ← H.sndOp_mul_sndOp]
  map_zero' := map_zero H.sndOp
  map_add' x y := map_add H.sndOp x.val y.val

@[simp, grind =]
lemma sndDyckAssocMulHom_apply (H : HomotheticRotaBaxterSystem R A) (m : ℕ) (hm : 1 ≤ m)
    (x : (H.dyckAlgebra m hm).Assoc) :
    H.sndDyckAssocMulHom m hm x = H.sndOp x.val := rfl

end DyckConstruction

end HomotheticRotaBaxterSystem

/-- Unbundled version of Brzeziński's $\mathrm{Dyck}^m$-algebra theorem for `(P, Q, σ)` satisfying
`IsHomotheticRotaBaxterSystem` and $1 \le m$. -/
theorem IsHomotheticRotaBaxterSystem.isDyckAlgebra {R A : Type*} [CommRing R] [NonUnitalRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    {P Q : A →ₗ[R] A} {σ : DoubleHomothetism R A} (h : IsHomotheticRotaBaxterSystem P Q σ)
    {m : ℕ} (hm : 1 ≤ m) :
    IsDyckAlgebra m
      ((HomotheticRotaBaxterSystem.ofIsHomotheticRotaBaxterSystem P Q σ h).dyckOps m) :=
  (HomotheticRotaBaxterSystem.ofIsHomotheticRotaBaxterSystem P Q σ h).isDyckAlgebra hm

/-! ### 4. Weights $(3, 2)$ specialization -/

section ThreeTwoSpecialization

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Every generalized Rota–Baxter operator $P : A \to_R A$ of weights $(3, 2)$ induces a homothetic
Rota–Baxter system $(P + \mathrm{id}_A, P + 2\,\mathrm{id}_A, 1)$ constrained by the identity
double homothetism `1`. -/
theorem IsGenRotaBaxterOperator.isHomotheticRotaBaxterSystem_three_two {P : A →ₗ[R] A}
    (hP : IsGenRotaBaxterOperator (3 : R) (2 : R) P) :
    IsHomotheticRotaBaxterSystem (P + LinearMap.id) (P + (2 : R) • LinearMap.id) 1 := by
  have h := hP.isHomotheticRotaBaxterSystem (lam := (1 : R)) (mu := (2 : R)) (by ring) (by ring)
  have h21 : (2 : R) - 1 = 1 := by ring
  rwa [one_smul, h21, DoubleHomothetism.scalar_one] at h

/-- Bundled `HomotheticRotaBaxterSystem` $(P + \mathrm{id}_A, P + 2\,\mathrm{id}_A, 1)$ induced by
a generalized Rota–Baxter operator of weights $(3, 2)$. -/
def GenRotaBaxterOperator.toHomotheticThreeTwo
    (P : GenRotaBaxterOperator (3 : R) (2 : R) A) : HomotheticRotaBaxterSystem R A :=
  HomotheticRotaBaxterSystem.ofIsHomotheticRotaBaxterSystem
    (P.toLinearMap + LinearMap.id) (P.toLinearMap + (2 : R) • LinearMap.id) 1
    P.isGenRotaBaxterOperator.isHomotheticRotaBaxterSystem_three_two

@[simp, grind =]
lemma GenRotaBaxterOperator.toHomotheticThreeTwo_fstOp
    (P : GenRotaBaxterOperator (3 : R) (2 : R) A) :
    P.toHomotheticThreeTwo.fstOp = P.toLinearMap + LinearMap.id := rfl

@[simp, grind =]
lemma GenRotaBaxterOperator.toHomotheticThreeTwo_sndOp
    (P : GenRotaBaxterOperator (3 : R) (2 : R) A) :
    P.toHomotheticThreeTwo.sndOp = P.toLinearMap + (2 : R) • LinearMap.id := rfl

@[simp, grind =]
lemma GenRotaBaxterOperator.toHomotheticThreeTwo_homothetism
    (P : GenRotaBaxterOperator (3 : R) (2 : R) A) :
    P.toHomotheticThreeTwo.homothetism = 1 := rfl

/-- Bundled $\mathrm{Dyck}^m$-algebra ($m \ge 1$) associated to a generalized Rota–Baxter operator
$P$ of weights $(3, 2)$, recovering the Martinez–Reyes–Ronco construction. -/
def GenRotaBaxterOperator.dyckAlgebraThreeTwo
    (P : GenRotaBaxterOperator (3 : R) (2 : R) A) (m : ℕ) (hm : 1 ≤ m) : DyckAlgebra R m A :=
  P.toHomotheticThreeTwo.dyckAlgebra m hm

@[grind =]
lemma GenRotaBaxterOperator.dyckAlgebraThreeTwo_ops_zero_apply
    (P : GenRotaBaxterOperator (3 : R) (2 : R) A) {m : ℕ} (hm : 1 ≤ m) (a b : A) :
    (P.dyckAlgebraThreeTwo m hm).ops 0 a b = P a * b + a * b := by
  change P.toHomotheticThreeTwo.dyckOps m 0 a b = _
  simp only [HomotheticRotaBaxterSystem.dyckOps_zero_apply, toHomotheticThreeTwo_fstOp,
    LinearMap.add_apply, LinearMap.id_apply, toLinearMap_apply, add_mul]

@[grind =]
lemma GenRotaBaxterOperator.dyckAlgebraThreeTwo_ops_mid_apply
    (P : GenRotaBaxterOperator (3 : R) (2 : R) A) {m : ℕ} (hm : 1 ≤ m) {i : Fin (m + 1)}
    (hi₀ : (0 : Fin (m + 1)) < i) (hiₘ : i < Fin.last m) (a b : A) :
    (P.dyckAlgebraThreeTwo m hm).ops i a b = ((-1 : R) ^ (i.val + 1)) • (a * b) := by
  change P.toHomotheticThreeTwo.dyckOps m i a b = _
  rw [P.toHomotheticThreeTwo.dyckOps_mid_apply hi₀ hiₘ, toHomotheticThreeTwo_homothetism,
    DoubleHomothetism.middleMul_apply, DoubleHomothetism.one_rightOp, LinearMap.id_apply]

@[grind =]
lemma GenRotaBaxterOperator.dyckAlgebraThreeTwo_ops_last_apply_of_odd
    (P : GenRotaBaxterOperator (3 : R) (2 : R) A) {m : ℕ} (hm : 1 ≤ m) (ho : Odd m) (a b : A) :
    (P.dyckAlgebraThreeTwo m hm).ops (Fin.last m) a b = a * P b + (2 : R) • (a * b) := by
  change P.toHomotheticThreeTwo.dyckOps m (Fin.last m) a b = _
  rw [P.toHomotheticThreeTwo.dyckOps_last_apply_of_odd ho, toHomotheticThreeTwo_sndOp]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, toLinearMap_apply,
    mul_add, mul_smul_comm]

@[grind =]
lemma GenRotaBaxterOperator.dyckAlgebraThreeTwo_ops_last_apply_of_even
    (P : GenRotaBaxterOperator (3 : R) (2 : R) A) {m : ℕ} (hm : 1 ≤ m) (he : Even m) (a b : A) :
    (P.dyckAlgebraThreeTwo m hm).ops (Fin.last m) a b = a * P b + a * b := by
  change P.toHomotheticThreeTwo.dyckOps m (Fin.last m) a b = _
  rw [P.toHomotheticThreeTwo.dyckOps_last_apply_of_even hm he, toHomotheticThreeTwo_sndOp,
    toHomotheticThreeTwo_homothetism]
  simp only [LinearMap.add_apply, LinearMap.id_apply, toLinearMap_apply, mul_add,
    DoubleHomothetism.middleMul_apply, DoubleHomothetism.one_rightOp, two_smul]
  abel

@[grind =]
theorem GenRotaBaxterOperator.dyckAlgebraThreeTwo_totalMul_apply
    (P : GenRotaBaxterOperator (3 : R) (2 : R) A) {m : ℕ} (hm : 1 ≤ m) (a b : A) :
    (P.dyckAlgebraThreeTwo m hm).totalMul a b = P a * b + a * P b + (3 : R) • (a * b) := by
  change (P.toHomotheticThreeTwo.dyckAlgebra m hm).totalMul a b = _
  rw [P.toHomotheticThreeTwo.dyckAlgebra_totalMul_apply hm, toHomotheticThreeTwo_fstOp,
    toHomotheticThreeTwo_sndOp]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, toLinearMap_apply,
    add_mul, mul_add, mul_smul_comm]
  have h3 : a * b + (2 : R) • (a * b) = (3 : R) • (a * b) := by
    rw [show (3 : R) = 1 + 2 by ring, add_smul, one_smul]
  rw [← h3]
  abel

end ThreeTwoSpecialization

/-! ### 5. Noncommutative matrix witnesses, non-inner corona witness, and Section 3 boundary and
display counterexamples -/

namespace HomotheticRotaBaxterSystem

section MatrixWitnesses

/-- Concrete noncommutative homothetic Rota–Baxter system on $M_2(\mathbb{Q})$ induced by
`GenRotaBaxterOperator.matTwoThreeTwo`, with `fstOp X = -E_{00} X`,
`sndOp X = -E_{00} X + X`, and `homothetism = 1`. -/
def matTwoThreeTwo : HomotheticRotaBaxterSystem ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  GenRotaBaxterOperator.matTwoThreeTwo.toHomotheticThreeTwo

@[simp, grind =]
lemma matTwoThreeTwo_fstOp_apply (X : Matrix (Fin 2) (Fin 2) ℚ) :
    matTwoThreeTwo.fstOp X = -Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) * X := by
  simp only [matTwoThreeTwo, GenRotaBaxterOperator.toHomotheticThreeTwo_fstOp,
    LinearMap.add_apply, LinearMap.id_apply, GenRotaBaxterOperator.toLinearMap_apply,
    GenRotaBaxterOperator.matTwoThreeTwo_apply, sub_add_cancel]

@[simp, grind =]
lemma matTwoThreeTwo_sndOp_apply (X : Matrix (Fin 2) (Fin 2) ℚ) :
    matTwoThreeTwo.sndOp X = -Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) * X + X := by
  ext i j
  simp only [matTwoThreeTwo, GenRotaBaxterOperator.toHomotheticThreeTwo_sndOp,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    GenRotaBaxterOperator.toLinearMap_apply, GenRotaBaxterOperator.matTwoThreeTwo_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

@[simp, grind =]
lemma matTwoThreeTwo_homothetism : matTwoThreeTwo.homothetism = 1 := rfl

/-- All three components of `matTwoThreeTwo` are nonzero and `fstOp ≠ sndOp`. -/
theorem matTwoThreeTwo_nontrivial :
    matTwoThreeTwo.fstOp ≠ 0 ∧ matTwoThreeTwo.sndOp ≠ 0 ∧
      matTwoThreeTwo.fstOp ≠ matTwoThreeTwo.sndOp ∧ matTwoThreeTwo.homothetism ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h00 := congrFun (congrFun (LinearMap.congr_fun h 1) 0) 0
    simp only [matTwoThreeTwo_fstOp_apply, mul_one, Matrix.neg_apply, Matrix.single_apply,
      and_self, ↓reduceIte, LinearMap.zero_apply, Matrix.zero_apply] at h00
    norm_num at h00
  · have h11 := congrFun (congrFun (LinearMap.congr_fun h 1) 1) 1
    simp only [matTwoThreeTwo_sndOp_apply, mul_one, Matrix.add_apply, Matrix.neg_apply,
      Matrix.single_apply, Matrix.one_apply_eq, LinearMap.zero_apply, Matrix.zero_apply] at h11
    rw [ite_eq_right (by decide : ¬ ((0 : Fin 2) = 1 ∧ (0 : Fin 2) = 1))] at h11
    norm_num at h11
  · have h00 := congrFun (congrFun (LinearMap.congr_fun h 1) 0) 0
    simp only [matTwoThreeTwo_fstOp_apply, matTwoThreeTwo_sndOp_apply, mul_one, Matrix.add_apply,
      Matrix.neg_apply, Matrix.single_apply, and_self, ↓reduceIte, Matrix.one_apply_eq] at h00
    norm_num at h00
  · have h00 := congrFun (congrFun
      (LinearMap.congr_fun (congrArg DoubleOperator.leftOp
        (congrArg Bimultiplication.toDoubleOperator
          (congrArg DoubleHomothetism.toBimultiplication h))) 1) 0) 0
    simp only [matTwoThreeTwo_homothetism, DoubleHomothetism.one_leftOp, LinearMap.id_apply,
      DoubleHomothetism.zero_leftOp, LinearMap.zero_apply, Matrix.one_apply_eq,
      Matrix.zero_apply] at h00
    norm_num at h00

/-- On $M_2(\mathbb{Q})$, the induced $\mathrm{Dyck}^2$-algebra of `matTwoThreeTwo` has distinct
operations $\ast_0 \ne \ast_1$ and noncommutative interior operation $\ast_1$. -/
theorem matTwoThreeTwo_dyckAlgebra_two_noncomm :
    (matTwoThreeTwo.dyckAlgebra 2 (by decide)).ops 0 ≠
        (matTwoThreeTwo.dyckAlgebra 2 (by decide)).ops 1 ∧
      ∃ X Y : Matrix (Fin 2) (Fin 2) ℚ,
        (matTwoThreeTwo.dyckAlgebra 2 (by decide)).ops 1 X Y ≠
          (matTwoThreeTwo.dyckAlgebra 2 (by decide)).ops 1 Y X := by
  refine ⟨fun h ↦ ?_, ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun h ↦ ?_⟩⟩
  · have h00 := congrFun (congrFun (LinearMap.congr_fun (LinearMap.congr_fun h 1) 1) 0) 0
    have h01 : (0 : Fin 3) < 1 := by decide
    have h12 : (1 : Fin 3) < Fin.last 2 := by decide
    change matTwoThreeTwo.dyckOps 2 0 1 1 0 0 = matTwoThreeTwo.dyckOps 2 1 1 1 0 0 at h00
    rw [matTwoThreeTwo.dyckOps_zero_apply, matTwoThreeTwo.dyckOps_mid_apply h01 h12] at h00
    simp only [matTwoThreeTwo_fstOp_apply, mul_one, matTwoThreeTwo_homothetism,
      DoubleHomothetism.middleMul_apply, DoubleHomothetism.one_rightOp, LinearMap.id_apply,
      Fin.val_one, Matrix.neg_apply, Matrix.single_apply, and_self, ↓reduceIte,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] at h00
    norm_num at h00
  · have h01 : (0 : Fin 3) < 1 := by decide
    have h12 : (1 : Fin 3) < Fin.last 2 := by decide
    have h00 := congrFun (congrFun h 0) 0
    change matTwoThreeTwo.dyckOps 2 1 (Matrix.single 0 1 1) (Matrix.single 1 0 1) 0 0 =
      matTwoThreeTwo.dyckOps 2 1 (Matrix.single 1 0 1) (Matrix.single 0 1 1) 0 0 at h00
    rw [matTwoThreeTwo.dyckOps_mid_apply h01 h12, matTwoThreeTwo.dyckOps_mid_apply h01 h12] at h00
    simp only [matTwoThreeTwo_homothetism, DoubleHomothetism.middleMul_apply,
      DoubleHomothetism.one_rightOp, LinearMap.id_apply, Fin.val_one,
      Matrix.single_mul_single_same, one_mul, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul] at h00
    rw [ite_eq_left ⟨trivial, trivial⟩,
      ite_eq_right (by decide : ¬ ((1 : Fin 2) = 0 ∧ (1 : Fin 2) = 0))] at h00
    norm_num at h00

private lemma matTwo_e00_add_e11 :
    Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) +
      Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℚ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, and_self, ↓reduceIte, zero_ne_one, one_ne_zero, and_false, false_and,
      add_zero, zero_add]

/-- `(X ↦ -E_{11} X, X ↦ E_{00} X, matTwoE00)` satisfies `IsHomotheticRotaBaxterSystem` on
$M_2(\mathbb{Q})$. -/
theorem isHomotheticRotaBaxterSystem_matTwoNonScalar :
    IsHomotheticRotaBaxterSystem
      (LinearMap.mulLeft ℚ (-Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℚ)))
      (LinearMap.mulLeft ℚ (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ)))
      DoubleHomothetism.matTwoE00 := by
  set e00 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 0 1
  set e11 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 1 1
  have he11 : e11 * e11 = e11 := by simp only [e11, Matrix.single_mul_single_same, mul_one]
  have he01 : e00 * e11 = 0 :=
    Matrix.single_mul_single_of_ne 1 (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (by decide) 1
  have he00_eq : e00 = 1 - e11 := eq_sub_of_add_eq matTwo_e00_add_e11
  refine ⟨⟨fun X Y ↦ ?_, fun X Y ↦ ?_⟩, fun X ↦ ?_⟩
  · simp only [LinearMap.mulLeft_apply, neg_mul, mul_neg, neg_neg, mul_add, ← mul_assoc]
    rw [he11, he00_eq, mul_sub, mul_one, sub_mul]
    abel
  · simp only [LinearMap.mulLeft_apply, neg_mul, mul_add, mul_neg, ← mul_assoc, he01, zero_mul,
      neg_zero, zero_add]
  · change (DoubleHomothetism.inner (R := ℚ) e00).rightOp (e00 * X) -
        (DoubleHomothetism.inner (R := ℚ) e00).leftOp (-e11 * X) =
      (DoubleHomothetism.inner (R := ℚ) e00).sandwichOp X
    rw [DoubleHomothetism.inner_rightOp_apply, DoubleHomothetism.inner_leftOp_apply,
      DoubleHomothetism.inner_sandwichOp_apply, neg_mul, mul_neg, ← mul_assoc e00 e11 X, he01,
      zero_mul, neg_zero, sub_zero]

/-- Strictly non-scalar homothetic Rota–Baxter system on $M_2(\mathbb{Q})$ with
`fstOp X = -E_{11} X`, `sndOp X = E_{00} X`, and inner non-scalar homothetism
$\sigma = \overline{E_{00}}$, witnessing that homothetic Rota–Baxter systems strictly generalize
scalar-weight generalized Rota–Baxter operators. -/
def matTwoNonScalar : HomotheticRotaBaxterSystem ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  ofIsHomotheticRotaBaxterSystem
    (LinearMap.mulLeft ℚ (-Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℚ)))
    (LinearMap.mulLeft ℚ (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ)))
    DoubleHomothetism.matTwoE00
    isHomotheticRotaBaxterSystem_matTwoNonScalar

/-- `matTwoNonScalar` has nonzero distinct operators and its homothetism is not equal to
`DoubleHomothetism.scalar c` for any $c \in \mathbb{Q}$. -/
theorem matTwoNonScalar_not_scalar :
    matTwoNonScalar.fstOp ≠ 0 ∧ matTwoNonScalar.sndOp ≠ 0 ∧
      matTwoNonScalar.fstOp ≠ matTwoNonScalar.sndOp ∧
      ∀ c : ℚ, matTwoNonScalar.homothetism ≠ DoubleHomothetism.scalar c := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, DoubleHomothetism.matTwoE00_ne_scalar⟩
  · have h11 := congrFun (congrFun (LinearMap.congr_fun h 1) 1) 1
    simp only [matTwoNonScalar, ofIsHomotheticRotaBaxterSystem_fstOp, LinearMap.mulLeft_apply,
      mul_one, Matrix.neg_apply, Matrix.single_apply, and_self, ↓reduceIte, LinearMap.zero_apply,
      Matrix.zero_apply] at h11
    norm_num at h11
  · have h00 := congrFun (congrFun (LinearMap.congr_fun h 1) 0) 0
    simp only [matTwoNonScalar, ofIsHomotheticRotaBaxterSystem_sndOp, LinearMap.mulLeft_apply,
      mul_one, Matrix.single_apply, and_self, ↓reduceIte, LinearMap.zero_apply,
      Matrix.zero_apply] at h00
    norm_num at h00
  · have h00 := congrFun (congrFun (LinearMap.congr_fun h 1) 0) 0
    simp only [matTwoNonScalar, ofIsHomotheticRotaBaxterSystem_fstOp,
      ofIsHomotheticRotaBaxterSystem_sndOp, LinearMap.mulLeft_apply, mul_one,
      Matrix.neg_apply, Matrix.single_apply] at h00
    rw [ite_eq_right (by decide : ¬ ((1 : Fin 2) = 0 ∧ (1 : Fin 2) = 0)),
      ite_eq_left ⟨trivial, trivial⟩] at h00
    norm_num at h00

end MatrixWitnesses

section NonInnerWitness

/-- Homothetic Rota–Baxter system `(-id, 0, 1)` on the non-unital algebra `ZeroMulPair ℚ`, whose
constraining homothetism `1` has nonzero class in `CoronaAlgebra ℚ (ZeroMulPair ℚ)`. -/
def zeroMulNonInner : HomotheticRotaBaxterSystem ℚ (ZeroMulPair ℚ) :=
  ofIsHomotheticRotaBaxterSystem (-LinearMap.id) 0 1
    ⟨⟨fun _ _ ↦ by simp only [ZeroMulPair.mul_eq_zero, add_zero, map_zero],
      fun _ _ ↦ by simp only [LinearMap.zero_apply, ZeroMulPair.mul_eq_zero]⟩,
     fun a ↦ by
       simp only [DoubleHomothetism.one_rightOp, DoubleHomothetism.one_leftOp,
         DoubleHomothetism.sandwichOp_apply, LinearMap.zero_apply, LinearMap.neg_apply,
         LinearMap.id_apply, zero_sub, neg_neg]⟩

/-- The homothetism of `zeroMulNonInner` represents a nonzero class in
`CoronaAlgebra ℚ (ZeroMulPair ℚ)` (hence is not inner). -/
theorem zeroMulNonInner_corona_ne_zero :
    CoronaAlgebra.mkAlgHom zeroMulNonInner.homothetism.toBimultiplication ≠ 0 := by
  change CoronaAlgebra.mkAlgHom (1 : Bimultiplication ℚ (ZeroMulPair ℚ)) ≠ 0
  rw [map_one]
  exact ZeroMulPair.coronaAlgebra_one_ne_zero

end NonInnerWitness

section BoundaryCounterexamples

/-- `(X ↦ -X E_{11}, X ↦ X - X E_{11}, 1)` satisfies `IsHomotheticRotaBaxterSystem` on
$M_2(\mathbb{Q})$. -/
theorem isHomotheticRotaBaxterSystem_matTwoRight :
    IsHomotheticRotaBaxterSystem
      (LinearMap.mulRight ℚ (-Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℚ)))
      (LinearMap.id - LinearMap.mulRight ℚ (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℚ)))
      (1 : DoubleHomothetism ℚ (Matrix (Fin 2) (Fin 2) ℚ)) := by
  set e11 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 1 1
  have he11 : e11 * e11 = e11 := by simp only [e11, Matrix.single_mul_single_same, mul_one]
  refine ⟨⟨fun X Y ↦ ?_, fun X Y ↦ ?_⟩, fun X ↦ ?_⟩
  · simp only [LinearMap.mulRight_apply, LinearMap.sub_apply, LinearMap.id_apply, mul_neg, neg_mul,
      neg_neg, mul_sub, sub_mul, add_mul, mul_assoc, he11]
    abel
  · simp only [LinearMap.mulRight_apply, LinearMap.sub_apply, LinearMap.id_apply, mul_neg, neg_mul,
      mul_sub, sub_mul, add_mul, mul_assoc, he11]
    abel
  · simp only [DoubleHomothetism.one_rightOp, DoubleHomothetism.one_leftOp,
      DoubleHomothetism.sandwichOp_apply, LinearMap.id_apply, LinearMap.sub_apply,
      LinearMap.mulRight_apply, mul_neg]
    abel

/-- Right-acting homothetic Rota–Baxter system `(X ↦ -X E_{11}, X ↦ X - X E_{11}, 1)` on
$M_2(\mathbb{Q})$. -/
def matTwoRight : HomotheticRotaBaxterSystem ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  ofIsHomotheticRotaBaxterSystem
    (LinearMap.mulRight ℚ (-Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℚ)))
    (LinearMap.id - LinearMap.mulRight ℚ (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℚ)))
    1
    isHomotheticRotaBaxterSystem_matTwoRight

/-- Product homothetic Rota–Baxter system on $M_2(\mathbb{Q}) \times M_2(\mathbb{Q})$ witnessing the
$m = 0$ boundary discrepancy in Section 3. -/
def matTwoProdZeroCounterexample :
    HomotheticRotaBaxterSystem ℚ
      (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) :=
  matTwoThreeTwo.prod matTwoRight

/-- At $m = 0$, the $i = 0$ clause `(a, b) ↦ R(a) b` and the $i = m = 0$ clause
`(a, b) ↦ a S(b) - a σ b` disagree on `matTwoProdZeroCounterexample`. -/
theorem matTwoProdZeroCounterexample_zero_clauses_ne :
    ∃ a b : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ,
      matTwoProdZeroCounterexample.fstOp a * b ≠
        a * matTwoProdZeroCounterexample.sndOp b -
          matTwoProdZeroCounterexample.homothetism.middleMul a b := by
  refine ⟨(Matrix.single 0 1 1, 0), (Matrix.single 1 0 1, 0), fun h ↦ ?_⟩
  have hne10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
  have h00 := congrFun (congrFun (congrArg Prod.fst h) 0) 0
  simp only [matTwoProdZeroCounterexample, prod_fstOp_apply, prod_sndOp_apply, prod_homothetism,
    DoubleHomothetism.middleMul_apply, DoubleHomothetism.prod_rightOp_apply,
    matTwoThreeTwo_fstOp_apply, matTwoThreeTwo_sndOp_apply, matTwoThreeTwo_homothetism,
    DoubleHomothetism.one_rightOp, LinearMap.id_apply, Prod.fst_mul, Prod.fst_sub, neg_mul,
    Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hne10.symm, one_mul,
    neg_zero, zero_add, sub_self, Matrix.neg_apply, Matrix.single_apply, and_self, ↓reduceIte,
    Matrix.zero_apply] at h00
  norm_num at h00

/-- On `matTwoProdZeroCounterexample`, the $i = 0$ bilinear operation `(a, b) ↦ R(a) b` fails to
form a $\mathrm{Dyck}^0$-algebra. -/
theorem matTwoProdZeroCounterexample_not_isDyckAlgebra_zero_fst :
    ¬ IsDyckAlgebra 0
      (fun _ : Fin 1 ↦ matTwoProdZeroCounterexample.toRotaBaxterSystem.dendriformAlgebra.succ) := by
  intro h
  rw [isDyckAlgebra_zero_iff] at h
  have hne10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
  have h00 := congrFun (congrFun (congrArg Prod.fst
    (h (Matrix.single 0 1 1, 0) (Matrix.single 1 0 1, 0) (1, 0))) 0) 0
  simp only [RotaBaxterSystem.dendriformAlgebra_succ_apply, matTwoProdZeroCounterexample,
    prod_fstOp_apply, matTwoThreeTwo_fstOp_apply, Prod.fst_mul, mul_one, neg_mul, mul_neg, neg_neg,
    Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hne10.symm, neg_zero,
    mul_zero, Matrix.zero_apply, Matrix.single_apply_same] at h00
  norm_num at h00

private lemma matTwoRight_prec_sub_rightOp (X Y : Matrix (Fin 2) (Fin 2) ℚ) :
    X * matTwoRight.sndOp Y - matTwoRight.homothetism.rightOp X * Y =
      -(X * (Y * Matrix.single 1 1 1)) := by
  simp only [matTwoRight, ofIsHomotheticRotaBaxterSystem_sndOp,
    ofIsHomotheticRotaBaxterSystem_homothetism, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.mulRight_apply, DoubleHomothetism.one_rightOp, mul_sub]
  abel

/-- On `matTwoProdZeroCounterexample`, the $i = m = 0$ bilinear operation
`(a, b) ↦ a S(b) - a σ b` also fails to form a $\mathrm{Dyck}^0$-algebra. -/
theorem matTwoProdZeroCounterexample_not_isDyckAlgebra_zero_last :
    ¬ IsDyckAlgebra 0
      (fun _ : Fin 1 ↦
        matTwoProdZeroCounterexample.toRotaBaxterSystem.dendriformAlgebra.prec -
          matTwoProdZeroCounterexample.homothetism.middleMul) := by
  intro h
  rw [isDyckAlgebra_zero_iff] at h
  let f := matTwoProdZeroCounterexample.toRotaBaxterSystem.dendriformAlgebra.prec -
    matTwoProdZeroCounterexample.homothetism.middleMul
  have hf : ∀ p q : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ,
      (f p q).2 = -(p.2 * (q.2 * Matrix.single 1 1 1)) := fun p q ↦ by
    simp only [f, LinearMap.sub_apply, RotaBaxterSystem.dendriformAlgebra_prec_apply,
      DoubleHomothetism.middleMul_apply, matTwoProdZeroCounterexample, prod_sndOp_apply,
      prod_homothetism, DoubleHomothetism.prod_rightOp_apply, Prod.snd_sub, Prod.snd_mul,
      matTwoRight_prec_sub_rightOp]
  have he10_11 :
      Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ) *
        Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℚ) = 0 :=
    Matrix.single_mul_single_of_ne 1 (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (by decide) 1
  have hsnd :
      (f (0, 1) (f (0, Matrix.single 1 0 1) (0, Matrix.single 0 1 1))).2 =
        (f (f (0, 1) (0, Matrix.single 1 0 1)) (0, Matrix.single 0 1 1)).2 :=
    congrArg Prod.snd (h (0, 1) (0, Matrix.single 1 0 1) (0, Matrix.single 0 1 1))
  rw [hf, hf, hf, hf] at hsnd
  dsimp only at hsnd
  simp only [one_mul, he10_11, neg_zero, zero_mul, neg_mul, neg_neg,
    Matrix.single_mul_single_same] at hsnd
  have h11 := congrFun (congrFun hsnd 1) 1
  simp only [Matrix.single_apply, and_self, ↓reduceIte, Matrix.zero_apply] at h11
  norm_num at h11

/-- On $M_2(\mathbb{Q})$, the literal printed odd-index display
$R(a)(R(b)c + b\sigma c) = (a S(b))\sigma c$ fails for `matTwoThreeTwo` at $a = b = c = I_2$. -/
theorem not_literal_odd_eq_matTwoThreeTwo :
    ∃ a b c : Matrix (Fin 2) (Fin 2) ℚ,
      matTwoThreeTwo.fstOp a *
          (matTwoThreeTwo.fstOp b * c + matTwoThreeTwo.homothetism.middleMul b c) ≠
        matTwoThreeTwo.homothetism.middleMul (a * matTwoThreeTwo.sndOp b) c := by
  refine ⟨1, 1, 1, fun h ↦ ?_⟩
  have h11 := congrFun (congrFun h 1) 1
  simp only [matTwoThreeTwo_fstOp_apply, matTwoThreeTwo_sndOp_apply, matTwoThreeTwo_homothetism,
    DoubleHomothetism.middleMul_apply, DoubleHomothetism.one_rightOp, LinearMap.id_apply, mul_one,
    one_mul, neg_add_eq_sub, mul_sub, neg_mul, sub_neg_eq_add,
    Matrix.single_mul_single_same, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.single_apply, Matrix.one_apply_eq] at h11
  rw [ite_eq_right (by decide : ¬ ((0 : Fin 2) = 1 ∧ (0 : Fin 2) = 1))] at h11
  norm_num at h11

end BoundaryCounterexamples

end HomotheticRotaBaxterSystem

end Papers.arxiv_2112_00332
