module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyin Chen, Marjan Sheibani, "Generalized
   Cline's formula and Jacobson's lemma in a ring", arXiv:2110.00922 (v1),
   https://arxiv.org/abs/2110.00922. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic
public import PaperLib.RingTheory.GeneralizedInverse.SpectralIdempotent

import PaperLib.Algebra.Ring.IdempotentCayley
import PaperLib.RingTheory.Nilpotent.NilpotencyClass

/-!
# Ring-Theoretic Quasinilpotents, Generalized Drazin Inverses, and Banach Algebra Bridges

Foundational definitions and algebraic/analytic infrastructure for generalized Drazin inverses in
unital associative rings and complex Banach algebras, formalizing the prerequisites and core API of
Chen and Sheibani, *"Generalized Cline's formula and Jacobson's lemma in a ring"*
(`arXiv:2110.00922v1`), under standard Lean axioms.

## Main declarations

* Commutants and double commutants: `commutant`, `bicommutant`, `mem_commutant_iff`,
  `mem_bicommutant_iff`, `commute_self_of_mem_bicommutant`, `commute_of_mem_bicommutant`,
  `ringInverse_mem_commutant`, `ringInverse_mem_bicommutant`.
* Ring-theoretic quasinilpotents ($R^{\mathrm{qnil}}$): `IsRingQuasinilpotent`,
  `isRingQuasinilpotent_iff`, `isRingQuasinilpotent_iff_sub`, `isNilpotent_isRingQuasinilpotent`,
  `isUnit_one_sub_mul_comm_iff`, `isUnit_one_add_mul_comm_iff`,
  `isUnit_one_sub_of_commute_of_isUnit_one_sub_pow`, `isRingQuasinilpotent_mul_comm`.
* Generalized Drazin inverse and spectral idempotent ($R^d$, $a^d$, $a^\pi$):
  `IsGDrazinInverseOf`, `IsGDrazinInvertible`, `IsGDrazinInverseOf.unique`, `gDrazinInverse`,
  `gDrazinSpectralIdempotent`, `gDrazinInverse_mem_bicommutant`, `gDrazinInverse_mul_self`,
  `gDrazinSpectralIdempotent_mul_gDrazinInverse`,
  `IsGDrazinInvertible.isRingQuasinilpotent_mul_gDrazinSpectralIdempotent`.
* Bridges to algebraic Drazin and group inverses ($R^D$, $R^\#$):
  `isDrazinInvertible_iff_bicommutant_isNilpotent`, `isGDrazinInvertible_of_isDrazinInvertible`,
  `gDrazinInverse_eq_drazinInverse_of_isDrazinInvertible`,
  `gDrazinSpectralIdempotent_eq_drazinSpectralIdempotent_of_isDrazinInvertible`,
  `isDrazinInvertible_iff_isGDrazinInvertible_and_isNilpotent`,
  `isGroupInvertible_iff_isDrazinInvertible_and_mul_drazinSpectralIdempotent_eq_zero`.
* Complex Banach algebra bridges and Mosić's square characterization:
  `isRingQuasinilpotent_iff_isQuasinilpotent`, `mem_bicommutant_of_commute_of_isQuasinilpotent`,
  `isGDrazinInverseOf_iff_isQuasinilpotent`, `isGDrazinInvertible_sq_iff`,
  `gDrazinInverse_sq_of_isGDrazinInvertible`,
  `gDrazinInverse_eq_gDrazinInverse_sq_mul_of_isGDrazinInvertible`.

## Source correspondence

* Section 1 (`main.tex`, lines 50–86): `commutant`, `bicommutant`, `IsRingQuasinilpotent`,
  `IsGDrazinInverseOf`, `IsGDrazinInvertible`, `IsGDrazinInverseOf.unique`, `gDrazinInverse`, and
  the double-commutant nilpotent characterization `isDrazinInvertible_iff_bicommutant_isNilpotent`.
* Section 2 (`main.tex`, line 89): cyclic shift `isRingQuasinilpotent_mul_comm` and power-unit
  criterion `isUnit_one_sub_of_commute_of_isUnit_one_sub_pow`.
* Section 3 (`main.tex`, lines 222–240): complex Banach algebra bridges and Mosić's square
  equivalence `isGDrazinInvertible_sq_iff` and
  `gDrazinInverse_eq_gDrazinInverse_sq_mul_of_isGDrazinInvertible`.
* Section 4 (`main.tex`, lines 321–322, 475–504): spectral idempotent `gDrazinSpectralIdempotent`
  and bridges to `IsDrazinInvertible` and `IsGroupInvertible`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2110_00922

/-! ### 1. Commutant and double commutant -/

section Commutant

variable {R : Type*} [Ring R]

/-- The commutant $\mathrm{comm}(a) = \{x \in R \mid x a = a x\}$ of an element $a$ in a ring. -/
def commutant (a : R) : Set R := {x : R | Commute x a}

/-- Definitional unfolding of `commutant`. -/
theorem commutant_def (a : R) : commutant a = {x : R | Commute x a} := rfl

/-- Membership in `commutant a` holds if and only if `Commute x a`. -/
@[simp, grind =]
theorem mem_commutant_iff {a x : R} : x ∈ commutant a ↔ Commute x a := Iff.rfl

/-- Membership in `commutant a` holds if and only if $x a = a x$. -/
theorem mem_commutant_iff_mul_eq {a x : R} : x ∈ commutant a ↔ x * a = a * x := Iff.rfl

/-- Every ring element belongs to its own commutant. -/
theorem self_mem_commutant (a : R) : a ∈ commutant a := Commute.refl a

/-- Zero belongs to the commutant of every element. -/
theorem zero_mem_commutant (a : R) : 0 ∈ commutant a := Commute.zero_left a

/-- One belongs to the commutant of every element. -/
theorem one_mem_commutant (a : R) : 1 ∈ commutant a := Commute.one_left a

/-- The commutant of $a$ is closed under negation. -/
theorem neg_mem_commutant {a x : R} (hx : x ∈ commutant a) : -x ∈ commutant a := hx.neg_left

/-- The commutant of $a$ is closed under addition. -/
theorem add_mem_commutant {a x y : R} (hx : x ∈ commutant a) (hy : y ∈ commutant a) :
    x + y ∈ commutant a := hx.add_left hy

/-- The commutant of $a$ is closed under subtraction. -/
theorem sub_mem_commutant {a x y : R} (hx : x ∈ commutant a) (hy : y ∈ commutant a) :
    x - y ∈ commutant a := hx.sub_left hy

/-- The commutant of $a$ is closed under multiplication. -/
theorem mul_mem_commutant {a x y : R} (hx : x ∈ commutant a) (hy : y ∈ commutant a) :
    x * y ∈ commutant a := hx.mul_left hy

/-- The commutant of $a$ is closed under natural powers. -/
theorem pow_mem_commutant {a x : R} (hx : x ∈ commutant a) (n : ℕ) : x ^ n ∈ commutant a :=
  hx.pow_left n

/-- If $x$ commutes with $y$ in a ring, then `Ring.inverse x` commutes with $y$. -/
theorem commute_ringInverse_left {x y : R} (h : Commute x y) : Commute (Ring.inverse x) y := by
  by_cases hu : IsUnit x
  · rcases hu with ⟨u, rfl⟩
    rw [Ring.inverse_unit]
    exact h.units_inv_left
  · rw [Ring.inverse_non_unit x hu]
    exact Commute.zero_left y

/-- If $x$ commutes with $y$ in a ring, then $x$ commutes with `Ring.inverse y`. -/
theorem commute_ringInverse_right {x y : R} (h : Commute x y) : Commute x (Ring.inverse y) :=
  (commute_ringInverse_left h.symm).symm

/-- The commutant of $a$ is closed under `Ring.inverse`. -/
theorem ringInverse_mem_commutant {a x : R} (hx : x ∈ commutant a) :
    Ring.inverse x ∈ commutant a :=
  commute_ringInverse_left hx

/-- The double commutant $\mathrm{comm}^2(a) = \{x \in R \mid \forall y \in \mathrm{comm}(a),\,
x y = y x\}$ of an element $a$ in a ring. -/
def bicommutant (a : R) : Set R := {x : R | ∀ y ∈ commutant a, Commute x y}

/-- Definitional unfolding of `bicommutant`. -/
theorem bicommutant_def (a : R) : bicommutant a = {x : R | ∀ y ∈ commutant a, Commute x y} := rfl

/-- Membership in `bicommutant a` holds iff $x$ commutes with every element commuting with $a$. -/
@[simp, grind =]
theorem mem_bicommutant_iff {a x : R} :
    x ∈ bicommutant a ↔ ∀ y, Commute y a → Commute x y := Iff.rfl

/-- Every element of the double commutant $\mathrm{comm}^2(a)$ belongs to $\mathrm{comm}(a)$. -/
theorem mem_commutant_of_mem_bicommutant {a x : R} (hx : x ∈ bicommutant a) : x ∈ commutant a :=
  hx a (self_mem_commutant a)

/-- If $x \in \mathrm{comm}^2(a)$, then $a$ commutes with $x$. -/
theorem commute_self_of_mem_bicommutant {a x : R} (hx : x ∈ bicommutant a) : Commute a x :=
  (mem_commutant_of_mem_bicommutant hx).symm

/-- Any two elements of the double commutant $\mathrm{comm}^2(a)$ commute with each other. -/
theorem commute_of_mem_bicommutant {a x y : R} (hx : x ∈ bicommutant a) (hy : y ∈ bicommutant a) :
    Commute x y :=
  hx y (mem_commutant_of_mem_bicommutant hy)

/-- Every ring element belongs to its own double commutant. -/
theorem self_mem_bicommutant (a : R) : a ∈ bicommutant a := fun _ hy ↦ hy.symm

/-- Zero belongs to the double commutant of every element. -/
theorem zero_mem_bicommutant (a : R) : 0 ∈ bicommutant a := fun y _ ↦ Commute.zero_left y

/-- One belongs to the double commutant of every element. -/
theorem one_mem_bicommutant (a : R) : 1 ∈ bicommutant a := fun y _ ↦ Commute.one_left y

/-- The double commutant of $a$ is closed under negation. -/
theorem neg_mem_bicommutant {a x : R} (hx : x ∈ bicommutant a) : -x ∈ bicommutant a :=
  fun y hy ↦ (hx y hy).neg_left

/-- The double commutant of $a$ is closed under addition. -/
theorem add_mem_bicommutant {a x y : R} (hx : x ∈ bicommutant a) (hy : y ∈ bicommutant a) :
    x + y ∈ bicommutant a :=
  fun z hz ↦ (hx z hz).add_left (hy z hz)

/-- The double commutant of $a$ is closed under subtraction. -/
theorem sub_mem_bicommutant {a x y : R} (hx : x ∈ bicommutant a) (hy : y ∈ bicommutant a) :
    x - y ∈ bicommutant a :=
  fun z hz ↦ (hx z hz).sub_left (hy z hz)

/-- The double commutant of $a$ is closed under multiplication. -/
theorem mul_mem_bicommutant {a x y : R} (hx : x ∈ bicommutant a) (hy : y ∈ bicommutant a) :
    x * y ∈ bicommutant a :=
  fun z hz ↦ (hx z hz).mul_left (hy z hz)

/-- The double commutant of $a$ is closed under natural powers. -/
theorem pow_mem_bicommutant {a x : R} (hx : x ∈ bicommutant a) (n : ℕ) : x ^ n ∈ bicommutant a :=
  fun z hz ↦ (hx z hz).pow_left n

/-- The double commutant of $a$ is closed under `Ring.inverse`. -/
theorem ringInverse_mem_bicommutant {a x : R} (hx : x ∈ bicommutant a) :
    Ring.inverse x ∈ bicommutant a :=
  fun z hz ↦ commute_ringInverse_left (hx z hz)

end Commutant

/-! ### 2. Ring-theoretic quasinilpotents -/

section RingQuasinilpotent

variable {R : Type*} [Ring R]

/-- An element $a$ of a unital ring $R$ is *ring-quasinilpotent* ($a \in R^{\mathrm{qnil}}$) if
$1 + a x \in R^\times$ for every $x \in \mathrm{comm}(a)$. -/
def IsRingQuasinilpotent (a : R) : Prop := ∀ x ∈ commutant a, IsUnit (1 + a * x)

/-- Definitional unfolding of `IsRingQuasinilpotent`. -/
theorem isRingQuasinilpotent_def {a : R} :
    IsRingQuasinilpotent a ↔ ∀ x ∈ commutant a, IsUnit (1 + a * x) := Iff.rfl

/-- Characterization of `IsRingQuasinilpotent` directly in terms of `Commute`. -/
@[grind =]
theorem isRingQuasinilpotent_iff {a : R} :
    IsRingQuasinilpotent a ↔ ∀ x, Commute x a → IsUnit (1 + a * x) := Iff.rfl

/-- Subtraction characterization: $a \in R^{\mathrm{qnil}}$ iff $1 - a x \in R^\times$ for every
$x$ commuting with $a$. -/
theorem isRingQuasinilpotent_iff_sub {a : R} :
    IsRingQuasinilpotent a ↔ ∀ x, Commute x a → IsUnit (1 - a * x) := by
  refine ⟨fun ha x hx ↦ ?_, fun ha x hx ↦ ?_⟩
  · simpa only [mul_neg, ← sub_eq_add_neg] using ha (-x) hx.neg_left
  · simpa only [mul_neg, sub_neg_eq_add] using ha (-x) hx.neg_left

/-- If $a \in R^{\mathrm{qnil}}$ and $x$ commutes with $a$, then $1 + a x$ is a unit. -/
theorem IsRingQuasinilpotent.isUnit_one_add {a x : R} (ha : IsRingQuasinilpotent a)
    (hx : Commute x a) : IsUnit (1 + a * x) := ha x hx

/-- If $a \in R^{\mathrm{qnil}}$ and $x$ commutes with $a$, then $1 - a x$ is a unit. -/
theorem IsRingQuasinilpotent.isUnit_one_sub {a x : R} (ha : IsRingQuasinilpotent a)
    (hx : Commute x a) : IsUnit (1 - a * x) := isRingQuasinilpotent_iff_sub.mp ha x hx

/-- If $a \in R^{\mathrm{qnil}}$ and $x$ commutes with $a$, then $1 + x a$ is a unit. -/
theorem IsRingQuasinilpotent.isUnit_one_add_mul_left {a x : R} (ha : IsRingQuasinilpotent a)
    (hx : Commute x a) : IsUnit (1 + x * a) := by
  rw [hx.eq]
  exact ha.isUnit_one_add hx

/-- If $a \in R^{\mathrm{qnil}}$ and $x$ commutes with $a$, then $1 - x a$ is a unit. -/
theorem IsRingQuasinilpotent.isUnit_one_sub_mul_left {a x : R} (ha : IsRingQuasinilpotent a)
    (hx : Commute x a) : IsUnit (1 - x * a) := by
  rw [hx.eq]
  exact ha.isUnit_one_sub hx

/-- Zero is ring-quasinilpotent in any ring. -/
@[simp]
theorem isRingQuasinilpotent_zero : IsRingQuasinilpotent (0 : R) := fun _ _ ↦ by simp

/-- Negation preserves ring-quasinilpotence. -/
theorem IsRingQuasinilpotent.neg {a : R} (ha : IsRingQuasinilpotent a) :
    IsRingQuasinilpotent (-a) := by
  intro x hx
  rw [mem_commutant_iff] at hx
  have hxa : Commute x a := by simpa only [Commute, SemiconjBy, mul_neg, neg_mul, neg_inj] using hx
  simpa only [neg_mul, ← sub_eq_add_neg] using ha.isUnit_one_sub hxa

/-- Every nilpotent element of a ring is ring-quasinilpotent. -/
theorem isNilpotent_isRingQuasinilpotent {a : R} (ha : IsNilpotent a) :
    IsRingQuasinilpotent a := fun _ hx ↦
  let hnil := (mem_commutant_iff.mp hx).symm.isNilpotent_mul_right ha
  ⟨hnil.oneAddUnit, hnil.val_oneAddUnit⟩

/-- Jacobson's lemma for units: $1 - a b \in R^\times$ if and only if $1 - b a \in R^\times$. -/
theorem isUnit_one_sub_mul_comm_iff (a b : R) : IsUnit (1 - a * b) ↔ IsUnit (1 - b * a) :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨PaperLib.Units.oneSubMulSwap a b u hu, rfl⟩,
    fun ⟨u, hu⟩ ↦ ⟨PaperLib.Units.oneSubMulSwap b a u hu, rfl⟩⟩

/-- Additive Jacobson's lemma for units: $1 + a b \in R^\times$ iff $1 + b a \in R^\times$. -/
theorem isUnit_one_add_mul_comm_iff (a b : R) : IsUnit (1 + a * b) ↔ IsUnit (1 + b * a) := by
  simpa only [neg_mul, mul_neg, sub_neg_eq_add] using isUnit_one_sub_mul_comm_iff (-a) b

/-- If $x$ and $y$ commute in $R$ and $1 - x^n y^n \in R^\times$ for $n \ge 1$, then
$1 - x y \in R^\times$. -/
theorem isUnit_one_sub_of_commute_of_isUnit_one_sub_pow {x y : R} {n : ℕ} (hn : 1 ≤ n)
    (hxy : Commute x y) (hu : IsUnit (1 - x ^ n * y ^ n)) : IsUnit (1 - x * y) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [← hxy.mul_pow] at hu
  rcases hu with ⟨u, hu_eq⟩
  let s : R := ∑ i ∈ Finset.range (m + 1), (x * y) ^ i
  have h1 : (1 - x * y) * (s * ↑u⁻¹) = 1 := by
    rw [← mul_assoc, mul_neg_geom_sum, ← hu_eq, u.mul_inv]
  have h2 : (↑u⁻¹ * s) * (1 - x * y) = 1 := by
    rw [mul_assoc, geom_sum_mul_neg, ← hu_eq, u.inv_mul]
  have hlr : ↑u⁻¹ * s = s * ↑u⁻¹ := by
    calc ↑u⁻¹ * s = (↑u⁻¹ * s) * ((1 - x * y) * (s * ↑u⁻¹)) := by rw [h1, mul_one]
      _ = ((↑u⁻¹ * s) * (1 - x * y)) * (s * ↑u⁻¹) := by simp only [mul_assoc]
      _ = s * ↑u⁻¹ := by rw [h2, one_mul]
  exact ⟨⟨1 - x * y, s * ↑u⁻¹, h1, hlr ▸ h2⟩, rfl⟩

private lemma isRingQuasinilpotent_mul_comm_aux {a b : R} (hab : IsRingQuasinilpotent (a * b)) :
    IsRingQuasinilpotent (b * a) := by
  refine isRingQuasinilpotent_iff_sub.mpr fun x hx ↦ ?_
  have hx2 : x ^ 2 * (b * a) = (b * a) * x ^ 2 := (hx.pow_left 2).eq
  have hcomm : Commute (a * x ^ 2 * b) (a * b) := by
    calc (a * x ^ 2 * b) * (a * b)
        = a * (x ^ 2 * (b * a)) * b := by simp only [mul_assoc]
      _ = a * ((b * a) * x ^ 2) * b := by rw [hx2]
      _ = (a * b) * (a * x ^ 2 * b) := by simp only [mul_assoc]
  have hu1 : IsUnit (1 - a * (b * a * x ^ 2 * b)) := by
    simpa only [mul_assoc] using hab.isUnit_one_sub hcomm
  have hu2 : IsUnit (1 - (b * a) ^ 2 * x ^ 2) := by
    have hu_swap := (isUnit_one_sub_mul_comm_iff a (b * a * x ^ 2 * b)).mp hu1
    have hsq : (b * a * x ^ 2 * b) * a = (b * a) ^ 2 * x ^ 2 := by
      calc (b * a * x ^ 2 * b) * a
          = (b * a) * (x ^ 2 * (b * a)) := by simp only [mul_assoc]
        _ = (b * a) * ((b * a) * x ^ 2) := by rw [hx2]
        _ = (b * a) ^ 2 * x ^ 2 := by rw [sq (b * a)]; simp only [mul_assoc]
    rwa [hsq] at hu_swap
  exact isUnit_one_sub_of_commute_of_isUnit_one_sub_pow (by decide : 1 ≤ 2) hx.symm hu2

/-- Cyclic symmetry of ring-quasinilpotence: $a b \in R^{\mathrm{qnil}}$ if and only if
$b a \in R^{\mathrm{qnil}}$. -/
theorem isRingQuasinilpotent_mul_comm (a b : R) :
    IsRingQuasinilpotent (a * b) ↔ IsRingQuasinilpotent (b * a) :=
  ⟨isRingQuasinilpotent_mul_comm_aux, isRingQuasinilpotent_mul_comm_aux⟩

end RingQuasinilpotent

/-! ### 3. Generalized Drazin inverse and spectral idempotent in a ring -/

section GDrazinRing

variable {R : Type*} [Ring R]

/-- An element $b \in R$ is a *generalized Drazin inverse* (g-Drazin inverse) of $a \in R$ if
$b = b a b$, $b \in \mathrm{comm}^2(a)$, and $a - a^2 b \in R^{\mathrm{qnil}}$. -/
def IsGDrazinInverseOf (a b : R) : Prop :=
  b = b * a * b ∧ b ∈ bicommutant a ∧ IsRingQuasinilpotent (a - a ^ 2 * b)

/-- Definitional unfolding of `IsGDrazinInverseOf`. -/
theorem isGDrazinInverseOf_def {a b : R} :
    IsGDrazinInverseOf a b ↔
      b = b * a * b ∧ b ∈ bicommutant a ∧ IsRingQuasinilpotent (a - a ^ 2 * b) := Iff.rfl

/-- Equational characterization of `IsGDrazinInverseOf`. -/
@[grind =]
theorem isGDrazinInverseOf_iff {a b : R} :
    IsGDrazinInverseOf a b ↔
      b = b * a * b ∧ b ∈ bicommutant a ∧ IsRingQuasinilpotent (a - a ^ 2 * b) := Iff.rfl

/-- If $b$ is a g-Drazin inverse of $a$, then $b = b a b$. -/
theorem IsGDrazinInverseOf.eq_mul_self {a b : R} (h : IsGDrazinInverseOf a b) : b = b * a * b :=
  h.1

/-- If $b$ is a g-Drazin inverse of $a$, then $b a b = b$. -/
theorem IsGDrazinInverseOf.mul_self_eq {a b : R} (h : IsGDrazinInverseOf a b) : b * a * b = b :=
  h.1.symm

/-- If $b$ is a g-Drazin inverse of $a$, then $b \in \mathrm{comm}^2(a)$. -/
theorem IsGDrazinInverseOf.mem_bicommutant {a b : R} (h : IsGDrazinInverseOf a b) :
    b ∈ bicommutant a := h.2.1

/-- Any g-Drazin inverse $b$ of $a$ commutes with $a$. -/
theorem IsGDrazinInverseOf.commute {a b : R} (h : IsGDrazinInverseOf a b) : Commute a b :=
  commute_self_of_mem_bicommutant h.2.1

/-- Any g-Drazin inverse $b$ of $a$ commutes with every element commuting with $a$. -/
theorem IsGDrazinInverseOf.commute_of_commute {a b y : R} (h : IsGDrazinInverseOf a b)
    (hy : Commute y a) : Commute b y :=
  h.2.1 y hy

/-- If $b$ is a g-Drazin inverse of $a$, then $a - a^2 b \in R^{\mathrm{qnil}}$. -/
theorem IsGDrazinInverseOf.isRingQuasinilpotent_sub {a b : R} (h : IsGDrazinInverseOf a b) :
    IsRingQuasinilpotent (a - a ^ 2 * b) := h.2.2

/-- Symmetric defect characterization of `IsGDrazinInverseOf` via $b a b = b$,
$b \in \mathrm{comm}^2(a)$, and $a - a b a \in R^{\mathrm{qnil}}$. -/
theorem isGDrazinInverseOf_iff_sub_mul_self {a b : R} :
    IsGDrazinInverseOf a b ↔
      b * a * b = b ∧ b ∈ bicommutant a ∧ IsRingQuasinilpotent (a - a * b * a) := by
  refine ⟨fun h ↦ ⟨h.mul_self_eq, h.mem_bicommutant, ?_⟩, fun ⟨hb, hbic, hq⟩ ↦ ⟨hb.symm, hbic, ?_⟩⟩
  · have heq : a * b * a = a ^ 2 * b := by
      rw [mul_assoc, h.commute.symm.eq, ← mul_assoc, ← sq]
    rw [heq]
    exact h.isRingQuasinilpotent_sub
  · have hc : Commute a b := commute_self_of_mem_bicommutant hbic
    have heq : a * b * a = a ^ 2 * b := by
      rw [mul_assoc, hc.symm.eq, ← mul_assoc, ← sq]
    rwa [← heq]

/-- An element $a \in R$ is *generalized Drazin invertible* ($a \in R^d$) if it admits a
generalized Drazin inverse in $R$. -/
def IsGDrazinInvertible (a : R) : Prop := ∃ b : R, IsGDrazinInverseOf a b

/-- Definitional unfolding of `IsGDrazinInvertible`. -/
theorem isGDrazinInvertible_def {a : R} :
    IsGDrazinInvertible a ↔ ∃ b : R, IsGDrazinInverseOf a b := Iff.rfl

/-- Existential characterization of `IsGDrazinInvertible`. -/
@[grind =]
theorem isGDrazinInvertible_iff {a : R} :
    IsGDrazinInvertible a ↔ ∃ b : R, IsGDrazinInverseOf a b := Iff.rfl

private lemma mul_eq_of_isGDrazinInverseOf {a b₁ b₂ : R}
    (h₁ : IsGDrazinInverseOf a b₁) (h₂ : IsGDrazinInverseOf a b₂) :
    a * b₂ = a * b₁ * (a * b₂) := by
  have hab₁ : Commute a b₁ := h₁.commute
  have hab₂ : Commute a b₂ := h₂.commute
  have hb₁b₂ : Commute b₁ b₂ := h₁.commute_of_commute hab₂.symm
  let q₁ : R := a - a ^ 2 * b₁
  have hb₂q₁ : Commute b₂ q₁ :=
    hab₂.symm.sub_right ((hab₂.symm.pow_right 2).mul_right hb₁b₂.symm)
  have hu : IsUnit (1 - q₁ * b₂) := h₁.isRingQuasinilpotent_sub.isUnit_one_sub hb₂q₁
  let p₁ : R := 1 - a * b₁
  let e₂ : R := a * b₂
  have hp₁ : IsIdempotentElem p₁ := (isIdempotentElem_mul_of_mul_self h₁.mul_self_eq).one_sub
  have he₂ : IsIdempotentElem e₂ := isIdempotentElem_mul_of_mul_self h₂.mul_self_eq
  have hab₁_e₂ : Commute (a * b₁) e₂ :=
    ((Commute.refl a).mul_right hab₂).mul_left (hab₁.symm.mul_right hb₁b₂)
  have hp₁e₂ : Commute p₁ e₂ := (Commute.one_left e₂).sub_left hab₁_e₂
  have hqb : q₁ * b₂ = p₁ * e₂ := by
    calc q₁ * b₂ = a * b₂ - a * (a * b₁) * b₂ := by dsimp [q₁]; rw [sub_mul, sq, mul_assoc a a b₁]
      _ = a * b₂ - a * (b₁ * a) * b₂ := by rw [hab₁.eq]
      _ = p₁ * e₂ := by dsimp [p₁, e₂]; rw [sub_mul, one_mul]; simp only [mul_assoc]
  have hidem : IsIdempotentElem (q₁ * b₂) := by
    rw [hqb, IsIdempotentElem, mul_assoc p₁ e₂ (p₁ * e₂), ← mul_assoc e₂ p₁ e₂, hp₁e₂.symm.eq,
      mul_assoc p₁ e₂ e₂, he₂.eq, ← mul_assoc, hp₁.eq]
  rcases hu with ⟨u, hu_eq⟩
  have he0 : q₁ * b₂ = 0 := by
    calc q₁ * b₂ = (q₁ * b₂) * ((u : R) * ↑u⁻¹) := by rw [u.mul_inv, mul_one]
      _ = ((q₁ * b₂) * (1 - q₁ * b₂)) * ↑u⁻¹ := by rw [hu_eq, ← mul_assoc]
      _ = 0 := by rw [hidem.mul_one_sub_self, zero_mul]
  rw [hqb] at he0
  exact sub_eq_zero.mp (by simpa only [p₁, e₂, sub_mul, one_mul] using he0)

/-- Uniqueness of the generalized Drazin inverse in a ring: any two g-Drazin inverses of $a$ are
equal. -/
theorem IsGDrazinInverseOf.unique {a b₁ b₂ : R}
    (h₁ : IsGDrazinInverseOf a b₁) (h₂ : IsGDrazinInverseOf a b₂) : b₁ = b₂ := by
  have h12 : a * b₂ = a * b₁ * (a * b₂) := mul_eq_of_isGDrazinInverseOf h₁ h₂
  have h21 : a * b₁ = a * b₂ * (a * b₁) := mul_eq_of_isGDrazinInverseOf h₂ h₁
  have hb₁b₂ : Commute b₁ b₂ := h₁.commute_of_commute h₂.commute.symm
  have hc : Commute (a * b₁) (a * b₂) :=
    ((Commute.refl a).mul_right h₂.commute).mul_left (h₁.commute.symm.mul_right hb₁b₂)
  have hab_eq : a * b₁ = a * b₂ := h21.trans (hc.symm.eq.trans h12.symm)
  calc b₁ = b₁ * (a * b₁) := by rw [← mul_assoc, h₁.mul_self_eq]
    _ = (b₁ * a) * b₂ := by rw [hab_eq, mul_assoc]
    _ = (a * b₂) * b₂ := by rw [h₁.commute.symm.eq, hab_eq]
    _ = b₂ * a * b₂ := by rw [h₂.commute.eq]
    _ = b₂ := h₂.mul_self_eq

/-- The *generalized Drazin inverse* $a^d$ of $a \in R$ when $a$ is generalized Drazin invertible,
and $0$ otherwise. -/
noncomputable def gDrazinInverse (a : R) : R := by
  classical exact if h : IsGDrazinInvertible a then Classical.choose h else 0

/-- Definitional unfolding of `gDrazinInverse`. -/
theorem gDrazinInverse_def (a : R) :
    gDrazinInverse a =
      (by classical exact if h : IsGDrazinInvertible a then Classical.choose h else 0) := rfl

/-- The *generalized Drazin spectral idempotent* $a^\pi = 1 - a a^d$ of $a \in R$. -/
noncomputable def gDrazinSpectralIdempotent (a : R) : R := 1 - a * gDrazinInverse a

/-- Definitional unfolding of `gDrazinSpectralIdempotent`. -/
theorem gDrazinSpectralIdempotent_def (a : R) :
    gDrazinSpectralIdempotent a = 1 - a * gDrazinInverse a := rfl

/-- Any g-Drazin inverse $b$ of $a$ equals `gDrazinInverse a`. -/
theorem IsGDrazinInverseOf.eq_gDrazinInverse {a b : R} (h : IsGDrazinInverseOf a b) :
    b = gDrazinInverse a := by
  have hd : IsGDrazinInvertible a := ⟨b, h⟩
  simp only [gDrazinInverse, hd, ↓reduceDIte]
  exact h.unique (Classical.choose_spec hd)

/-- If $a \in R^d$, then `gDrazinInverse a` satisfies `IsGDrazinInverseOf a (gDrazinInverse a)`. -/
theorem IsGDrazinInvertible.isGDrazinInverseOf_gDrazinInverse {a : R}
    (ha : IsGDrazinInvertible a) : IsGDrazinInverseOf a (gDrazinInverse a) := by
  simp only [gDrazinInverse, ha, ↓reduceDIte]
  exact Classical.choose_spec ha

/-- When $a \notin R^d$, `gDrazinInverse a` takes the default value $0$. -/
theorem gDrazinInverse_eq_zero_of_not_isGDrazinInvertible {a : R} (ha : ¬ IsGDrazinInvertible a) :
    gDrazinInverse a = 0 := by
  simp only [gDrazinInverse, ha, ↓reduceDIte]

/-- For every $a \in R$, `gDrazinInverse a` belongs unconditionally to $\mathrm{comm}^2(a)$. -/
theorem gDrazinInverse_mem_bicommutant (a : R) : gDrazinInverse a ∈ bicommutant a := by
  by_cases ha : IsGDrazinInvertible a
  · exact ha.isGDrazinInverseOf_gDrazinInverse.mem_bicommutant
  · rw [gDrazinInverse_eq_zero_of_not_isGDrazinInvertible ha]
    exact zero_mem_bicommutant a

/-- Unconditional commutation $a a^d = a^d a$ for every $a \in R$. -/
theorem commute_gDrazinInverse (a : R) : Commute a (gDrazinInverse a) :=
  commute_self_of_mem_bicommutant (gDrazinInverse_mem_bicommutant a)

/-- Unconditional double-commutant property: if $y$ commutes with $a$, then $a^d$ commutes with
$y$. -/
theorem commute_gDrazinInverse_of_commute {a y : R} (hy : Commute y a) :
    Commute (gDrazinInverse a) y :=
  gDrazinInverse_mem_bicommutant a y hy

/-- Rewriting identity $1 - a a^d = a^\pi$. -/
theorem one_sub_mul_gDrazinInverse_eq (a : R) :
    1 - a * gDrazinInverse a = gDrazinSpectralIdempotent a := rfl

/-- Rewriting identity $1 - a^d a = a^\pi$. -/
theorem one_sub_gDrazinInverse_mul_eq (a : R) :
    1 - gDrazinInverse a * a = gDrazinSpectralIdempotent a := by
  rw [(commute_gDrazinInverse a).symm.eq, gDrazinSpectralIdempotent_def]

/-- Unconditional outer-inverse absorption $a^d a a^d = a^d$ in any ring. -/
@[simp, grind =]
theorem gDrazinInverse_mul_self (a : R) :
    gDrazinInverse a * a * gDrazinInverse a = gDrazinInverse a := by
  by_cases ha : IsGDrazinInvertible a
  · exact ha.isGDrazinInverseOf_gDrazinInverse.mul_self_eq
  · simp [gDrazinInverse_eq_zero_of_not_isGDrazinInvertible ha]

/-- Unconditional power-absorption law $a^d = a^n (a^d)^{n+1}$ for all $n \in \mathbb{N}$. -/
theorem eq_pow_mul_pow_succ_gDrazinInverse (a : R) (n : ℕ) :
    gDrazinInverse a = a ^ n * gDrazinInverse a ^ (n + 1) :=
  eq_pow_mul_pow_succ_of_commute_of_mul_self (commute_gDrazinInverse a)
    (gDrazinInverse_mul_self a) n

/-- Unconditional power-absorption law $a^d = (a^d)^{n+1} a^n$ for all $n \in \mathbb{N}$. -/
theorem eq_pow_succ_mul_pow_gDrazinInverse (a : R) (n : ℕ) :
    gDrazinInverse a = gDrazinInverse a ^ (n + 1) * a ^ n :=
  eq_pow_succ_mul_pow_of_commute_of_mul_self (commute_gDrazinInverse a)
    (gDrazinInverse_mul_self a) n

/-- Higher power-absorption law $(a^d)^k = (a^d)^{k+n} a^n$ for $k \ge 1$ and $n \in \mathbb{N}$. -/
theorem pow_gDrazinInverse_eq_pow_add_mul_pow (a : R) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    gDrazinInverse a ^ k = gDrazinInverse a ^ (k + n) * a ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  calc gDrazinInverse a ^ (m + 1)
      = gDrazinInverse a ^ m * (gDrazinInverse a ^ (n + 1) * a ^ n) := by
        rw [pow_succ, ← eq_pow_succ_mul_pow_gDrazinInverse a n]
    _ = gDrazinInverse a ^ (m + 1 + n) * a ^ n := by
        rw [← mul_assoc, ← pow_add, show m + (n + 1) = m + 1 + n by omega]

/-- Higher power-absorption law $(a^d)^k = a^n (a^d)^{k+n}$ for $k \ge 1$ and $n \in \mathbb{N}$. -/
theorem pow_gDrazinInverse_eq_mul_pow_pow_add (a : R) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    gDrazinInverse a ^ k = a ^ n * gDrazinInverse a ^ (k + n) :=
  (pow_gDrazinInverse_eq_pow_add_mul_pow a hk n).trans
    ((commute_gDrazinInverse a).symm.pow_pow (k + n) n).eq

/-- Unconditional idempotent power law $a^n (a^d)^n = a a^d$ for every $n \ge 1$. -/
theorem pow_mul_pow_gDrazinInverse (a : R) {n : ℕ} (hn : 1 ≤ n) :
    a ^ n * gDrazinInverse a ^ n = a * gDrazinInverse a :=
  pow_mul_pow_eq_mul_of_commute_of_mul_self (commute_gDrazinInverse a)
    (gDrazinInverse_mul_self a) hn

/-- Unconditional idempotent power law $(a^d)^n a^n = a a^d$ for every $n \ge 1$. -/
theorem pow_gDrazinInverse_mul_pow (a : R) {n : ℕ} (hn : 1 ≤ n) :
    gDrazinInverse a ^ n * a ^ n = a * gDrazinInverse a :=
  ((commute_gDrazinInverse a).symm.pow_pow n n).eq.trans (pow_mul_pow_gDrazinInverse a hn)

/-- For every $a \in R$, the core projection $a a^d$ is idempotent. -/
theorem isIdempotentElem_mul_gDrazinInverse (a : R) :
    IsIdempotentElem (a * gDrazinInverse a) :=
  isIdempotentElem_mul_of_mul_self (gDrazinInverse_mul_self a)

/-- For every $a \in R$, the spectral idempotent $a^\pi = 1 - a a^d$ is idempotent. -/
theorem isIdempotentElem_gDrazinSpectralIdempotent (a : R) :
    IsIdempotentElem (gDrazinSpectralIdempotent a) :=
  (isIdempotentElem_mul_gDrazinInverse a).one_sub

/-- For every $a \in R$, the spectral idempotent $a^\pi$ belongs to $\mathrm{comm}^2(a)$. -/
theorem gDrazinSpectralIdempotent_mem_bicommutant (a : R) :
    gDrazinSpectralIdempotent a ∈ bicommutant a :=
  sub_mem_bicommutant (one_mem_bicommutant a)
    (mul_mem_bicommutant (self_mem_bicommutant a) (gDrazinInverse_mem_bicommutant a))

/-- Unconditional commutation $a a^\pi = a^\pi a$ for every $a \in R$. -/
theorem commute_gDrazinSpectralIdempotent (a : R) :
    Commute a (gDrazinSpectralIdempotent a) :=
  commute_self_of_mem_bicommutant (gDrazinSpectralIdempotent_mem_bicommutant a)

/-- If $y$ commutes with $a$, then $a^\pi$ commutes with $y$. -/
theorem commute_gDrazinSpectralIdempotent_of_commute {a y : R} (hy : Commute y a) :
    Commute (gDrazinSpectralIdempotent a) y :=
  gDrazinSpectralIdempotent_mem_bicommutant a y hy

/-- Left annihilation $a^\pi a^d = 0$ for every $a \in R$. -/
@[simp, grind =]
theorem gDrazinSpectralIdempotent_mul_gDrazinInverse (a : R) :
    gDrazinSpectralIdempotent a * gDrazinInverse a = 0 := by
  rw [gDrazinSpectralIdempotent_def, sub_mul, one_mul, (commute_gDrazinInverse a).eq,
    gDrazinInverse_mul_self, sub_self]

/-- Right annihilation $a^d a^\pi = 0$ for every $a \in R$. -/
@[simp, grind =]
theorem gDrazinInverse_mul_gDrazinSpectralIdempotent (a : R) :
    gDrazinInverse a * gDrazinSpectralIdempotent a = 0 := by
  rw [(commute_gDrazinSpectralIdempotent_of_commute (commute_gDrazinInverse a).symm).symm.eq,
    gDrazinSpectralIdempotent_mul_gDrazinInverse]

/-- Defect expansion $a a^\pi = a - a^2 a^d$ for every $a \in R$. -/
theorem mul_gDrazinSpectralIdempotent_eq (a : R) :
    a * gDrazinSpectralIdempotent a = a - a ^ 2 * gDrazinInverse a := by
  rw [gDrazinSpectralIdempotent_def, mul_sub, mul_one, sq, mul_assoc]

/-- Symmetric defect expansion $a^\pi a = a - a^2 a^d$ for every $a \in R$. -/
theorem gDrazinSpectralIdempotent_mul_eq (a : R) :
    gDrazinSpectralIdempotent a * a = a - a ^ 2 * gDrazinInverse a :=
  (commute_gDrazinSpectralIdempotent a).symm.eq.trans (mul_gDrazinSpectralIdempotent_eq a)

/-- If $a \in R^d$, then $a - a^2 a^d \in R^{\mathrm{qnil}}$. -/
theorem IsGDrazinInvertible.isRingQuasinilpotent_sub_sq_mul {a : R}
    (ha : IsGDrazinInvertible a) : IsRingQuasinilpotent (a - a ^ 2 * gDrazinInverse a) :=
  ha.isGDrazinInverseOf_gDrazinInverse.isRingQuasinilpotent_sub

/-- If $a \in R^d$, then $a a^\pi \in R^{\mathrm{qnil}}$. -/
theorem IsGDrazinInvertible.isRingQuasinilpotent_mul_gDrazinSpectralIdempotent {a : R}
    (ha : IsGDrazinInvertible a) : IsRingQuasinilpotent (a * gDrazinSpectralIdempotent a) := by
  rw [mul_gDrazinSpectralIdempotent_eq]
  exact ha.isRingQuasinilpotent_sub_sq_mul

/-- If $a \in R^d$, then $a^\pi a \in R^{\mathrm{qnil}}$. -/
theorem IsGDrazinInvertible.isRingQuasinilpotent_gDrazinSpectralIdempotent_mul {a : R}
    (ha : IsGDrazinInvertible a) : IsRingQuasinilpotent (gDrazinSpectralIdempotent a * a) := by
  rw [gDrazinSpectralIdempotent_mul_eq]
  exact ha.isRingQuasinilpotent_sub_sq_mul

/-- Every ring-quasinilpotent element $a \in R^{\mathrm{qnil}}$ has g-Drazin inverse $0$. -/
theorem IsRingQuasinilpotent.isGDrazinInverseOf_zero {a : R} (ha : IsRingQuasinilpotent a) :
    IsGDrazinInverseOf a 0 :=
  ⟨by simp, zero_mem_bicommutant a, by simpa using ha⟩

/-- Every ring-quasinilpotent element $a \in R^{\mathrm{qnil}}$ is generalized Drazin invertible. -/
theorem IsRingQuasinilpotent.isGDrazinInvertible {a : R} (ha : IsRingQuasinilpotent a) :
    IsGDrazinInvertible a :=
  ⟨0, ha.isGDrazinInverseOf_zero⟩

/-- Every ring-quasinilpotent element $a \in R^{\mathrm{qnil}}$ satisfies $a^d = 0$. -/
theorem IsRingQuasinilpotent.gDrazinInverse_eq_zero {a : R} (ha : IsRingQuasinilpotent a) :
    gDrazinInverse a = 0 :=
  ha.isGDrazinInverseOf_zero.eq_gDrazinInverse.symm

/-- Zero is generalized Drazin invertible in any ring. -/
theorem isGDrazinInvertible_zero : IsGDrazinInvertible (0 : R) :=
  isRingQuasinilpotent_zero.isGDrazinInvertible

/-- The generalized Drazin inverse of $0$ is $0$. -/
@[simp, grind =]
theorem gDrazinInverse_zero : gDrazinInverse (0 : R) = 0 :=
  isRingQuasinilpotent_zero.gDrazinInverse_eq_zero

/-- The generalized Drazin spectral idempotent of $0$ is $1$. -/
@[simp, grind =]
theorem gDrazinSpectralIdempotent_zero : gDrazinSpectralIdempotent (0 : R) = 1 := by
  rw [gDrazinSpectralIdempotent_def, zero_mul, sub_zero]

/-- Every idempotent $e \in R$ is its own generalized Drazin inverse. -/
theorem isIdempotentElem_isGDrazinInverseOf_self {e : R} (he : IsIdempotentElem e) :
    IsGDrazinInverseOf e e :=
  ⟨by rw [he.eq, he.eq], self_mem_bicommutant e, by
    rw [sq, he.eq, he.eq, sub_self]; exact isRingQuasinilpotent_zero⟩

/-- Every idempotent $e \in R$ is generalized Drazin invertible. -/
theorem isIdempotentElem_isGDrazinInvertible {e : R} (he : IsIdempotentElem e) :
    IsGDrazinInvertible e :=
  ⟨e, isIdempotentElem_isGDrazinInverseOf_self he⟩

/-- Every idempotent $e \in R$ satisfies $e^d = e$. -/
theorem isIdempotentElem_gDrazinInverse_eq_self {e : R} (he : IsIdempotentElem e) :
    gDrazinInverse e = e :=
  (isIdempotentElem_isGDrazinInverseOf_self he).eq_gDrazinInverse.symm

/-- One is generalized Drazin invertible in any ring. -/
theorem isGDrazinInvertible_one : IsGDrazinInvertible (1 : R) :=
  isIdempotentElem_isGDrazinInvertible IsIdempotentElem.one

/-- The generalized Drazin inverse of $1$ is $1$. -/
@[simp, grind =]
theorem gDrazinInverse_one : gDrazinInverse (1 : R) = 1 :=
  isIdempotentElem_gDrazinInverse_eq_self IsIdempotentElem.one

/-- The generalized Drazin spectral idempotent of $1$ is $0$. -/
@[simp, grind =]
theorem gDrazinSpectralIdempotent_one : gDrazinSpectralIdempotent (1 : R) = 0 := by
  rw [gDrazinSpectralIdempotent_def, gDrazinInverse_one, mul_one, sub_self]

private lemma isUnit_isGDrazinInverseOf_ringInverse {a : R} (ha : IsUnit a) :
    IsGDrazinInverseOf a (Ring.inverse a) := by
  rcases ha with ⟨u, rfl⟩
  rw [Ring.inverse_unit]
  refine ⟨by simp, mem_bicommutant_iff.mpr fun _ hy ↦ hy.units_inv_right.symm, ?_⟩
  rw [sq, mul_assoc, Units.mul_inv, mul_one, sub_self]
  exact isRingQuasinilpotent_zero

/-- Every unit $a \in R^\times$ is generalized Drazin invertible. -/
theorem IsUnit.isGDrazinInvertible {a : R} (ha : IsUnit a) : IsGDrazinInvertible a :=
  ⟨Ring.inverse a, isUnit_isGDrazinInverseOf_ringInverse ha⟩

/-- Every unit $a \in R^\times$ has generalized Drazin inverse `Ring.inverse a`. -/
theorem IsUnit.gDrazinInverse_eq_ringInverse {a : R} (ha : IsUnit a) :
    gDrazinInverse a = Ring.inverse a :=
  (isUnit_isGDrazinInverseOf_ringInverse ha).eq_gDrazinInverse.symm

/-- Every unit $a \in R^\times$ has generalized Drazin spectral idempotent $0$. -/
theorem IsUnit.gDrazinSpectralIdempotent_eq_zero {a : R} (ha : IsUnit a) :
    gDrazinSpectralIdempotent a = 0 := by
  rw [gDrazinSpectralIdempotent_def, IsUnit.gDrazinInverse_eq_ringInverse ha,
    Ring.mul_inverse_cancel a ha, sub_self]

end GDrazinRing

/-! ### 4. Bridges to algebraic Drazin and group inverses -/

section DrazinBridges

variable {R : Type*} [Ring R]

/-- Double-commutant nilpotent characterization of Drazin invertibility in a ring: $a \in R^D$ iff
there exists $b \in R$ with $b = b a b$, $b \in \mathrm{comm}^2(a)$, and
$a - a^2 b \in R^{\mathrm{nil}}$. -/
theorem isDrazinInvertible_iff_bicommutant_isNilpotent {a : R} :
    IsDrazinInvertible a ↔
      ∃ b : R, b = b * a * b ∧ b ∈ bicommutant a ∧ IsNilpotent (a - a ^ 2 * b) := by
  refine ⟨fun ⟨b, _, hb⟩ ↦ ⟨b, hb.mul_self.symm,
    mem_bicommutant_iff.mpr fun _ hy ↦ hb.commute_of_commute hy.symm,
    hb.isNilpotent_sub_sq_mul⟩, fun ⟨b, hbab, hbic, hnil⟩ ↦ ?_⟩
  exact isDrazinInvertible_iff_exists_isNilpotent.mpr
    ⟨b, commute_self_of_mem_bicommutant hbic, hbab.symm, hnil⟩

/-- Every algebraic Drazin inverse $b$ of $a$ of index $k$ is also a generalized Drazin inverse of
$a$. -/
theorem isGDrazinInverseOf_of_isDrazinInverseOf {a b : R} {k : ℕ} (h : IsDrazinInverseOf a b k) :
    IsGDrazinInverseOf a b :=
  ⟨h.mul_self.symm, mem_bicommutant_iff.mpr fun _ hy ↦ h.commute_of_commute hy.symm,
    isNilpotent_isRingQuasinilpotent h.isNilpotent_sub_sq_mul⟩

/-- Every Drazin-invertible element $a \in R^D$ is generalized Drazin invertible ($a \in R^d$). -/
theorem isGDrazinInvertible_of_isDrazinInvertible {a : R} (ha : IsDrazinInvertible a) :
    IsGDrazinInvertible a := by
  rcases ha with ⟨b, _, hb⟩
  exact ⟨b, isGDrazinInverseOf_of_isDrazinInverseOf hb⟩

/-- When $a \in R$ is Drazin invertible, its generalized Drazin inverse agrees with its algebraic
Drazin inverse: $a^d = a^D$. -/
theorem gDrazinInverse_eq_drazinInverse_of_isDrazinInvertible {a : R}
    (ha : IsDrazinInvertible a) : gDrazinInverse a = drazinInverse a := by
  have hgd := isGDrazinInverseOf_of_isDrazinInverseOf ha.isDrazinInverseOf_drazinInverse
  exact hgd.eq_gDrazinInverse.symm

/-- When $a \in R$ is Drazin invertible, `gDrazinSpectralIdempotent a` agrees with
`drazinSpectralIdempotent a`. -/
theorem gDrazinSpectralIdempotent_eq_drazinSpectralIdempotent_of_isDrazinInvertible {a : R}
    (ha : IsDrazinInvertible a) : gDrazinSpectralIdempotent a = drazinSpectralIdempotent a := by
  rw [gDrazinSpectralIdempotent_def, drazinSpectralIdempotent_def,
    gDrazinInverse_eq_drazinInverse_of_isDrazinInvertible ha]

/-- An element $a \in R$ is Drazin invertible iff it is generalized Drazin invertible and its
spectral defect $a a^\pi$ is nilpotent. -/
theorem isDrazinInvertible_iff_isGDrazinInvertible_and_isNilpotent {a : R} :
    IsDrazinInvertible a ↔
      IsGDrazinInvertible a ∧ IsNilpotent (a * gDrazinSpectralIdempotent a) := by
  refine ⟨fun ha ↦ ⟨isGDrazinInvertible_of_isDrazinInvertible ha, ?_⟩, fun ⟨_, hnil⟩ ↦ ?_⟩
  · rw [gDrazinSpectralIdempotent_eq_drazinSpectralIdempotent_of_isDrazinInvertible ha]
    exact ha.isNilpotent_mul_drazinSpectralIdempotent
  · rw [mul_gDrazinSpectralIdempotent_eq] at hnil
    exact isDrazinInvertible_iff_exists_isNilpotent.mpr
      ⟨gDrazinInverse a, commute_gDrazinInverse a, gDrazinInverse_mul_self a, hnil⟩

/-- For any group-invertible element $a \in R^\#$, the spectral defect $a p_D(a)$ vanishes. -/
theorem mul_drazinSpectralIdempotent_eq_zero_of_isGroupInvertible {a : R}
    (ha : IsGroupInvertible a) : a * drazinSpectralIdempotent a = 0 := by
  rcases ha with ⟨b, hb⟩
  have ha2b : a ^ 2 * b = a := by simpa using hb.pow_succ_mul_eq_pow le_rfl
  rw [hb.drazinSpectralIdempotent_eq, mul_sub, mul_one, ← mul_assoc, ← sq, ha2b, sub_self]

/-- For any group-invertible element $a \in R^\#$, $p_D(a) a = 0$. -/
theorem drazinSpectralIdempotent_mul_eq_zero_of_isGroupInvertible {a : R}
    (ha : IsGroupInvertible a) : drazinSpectralIdempotent a * a = 0 :=
  (commute_drazinSpectralIdempotent a).symm.eq.trans
    (mul_drazinSpectralIdempotent_eq_zero_of_isGroupInvertible ha)

/-- An element $a \in R$ is group invertible iff it is Drazin invertible and $a p_D(a) = 0$. -/
theorem isGroupInvertible_iff_isDrazinInvertible_and_mul_drazinSpectralIdempotent_eq_zero {a : R} :
    IsGroupInvertible a ↔ IsDrazinInvertible a ∧ a * drazinSpectralIdempotent a = 0 := by
  refine ⟨fun ha ↦ ⟨ha.isDrazinInvertible,
    mul_drazinSpectralIdempotent_eq_zero_of_isGroupInvertible ha⟩, fun ⟨_, h0⟩ ↦ ?_⟩
  rw [mul_drazinSpectralIdempotent_eq_sub_sq_mul_drazinInverse] at h0
  exact ⟨drazinInverse a, (isDrazinInverseOf_iff_pow_sub_sq_mul_eq_zero (le_refl 1)).mpr
    ⟨commute_drazinInverse a, drazinInverse_mul_self a, by rw [pow_one, h0]⟩⟩

end DrazinBridges

/-! ### 5. Complex Banach algebra bridges and Mosić's square theorem -/

section NormedRingBicommutant

variable {A : Type*} [NormedRing A]

/-- Koliha's double-commutant theorem in a normed ring: if $a b = b a$, $b a b = b$, and
$a - a^2 b$ is analytic-quasinilpotent, then $b \in \mathrm{comm}^2(a)$. -/
theorem mem_bicommutant_of_commute_of_isQuasinilpotent {a b : A} (hc : Commute a b)
    (hb : b * a * b = b) (hq : IsQuasinilpotent (a - a ^ 2 * b)) : b ∈ bicommutant a := by
  let p : A := 1 - a * b
  let q : A := a - a ^ 2 * b
  have hp : IsIdempotentElem p := (isIdempotentElem_mul_of_mul_self hb).one_sub
  have hcp : Commute p a :=
    (Commute.one_left a).sub_left ((Commute.refl a).mul_left hc.symm)
  have hpa : p * a = q := by
    dsimp [p, q]
    rw [sub_mul, one_mul, mul_assoc, hc.symm.eq, ← mul_assoc, sq]
  have hpa_pow : ∀ m : ℕ, p * a ^ (m + 1) = q ^ (m + 1) := by
    intro m
    induction m with
    | zero => simpa using hpa
    | succ m ih =>
      calc p * a ^ (m + 2)
          = (p * p) * (a ^ (m + 1) * a) := by rw [hp.eq, pow_succ]
        _ = p * (p * a ^ (m + 1)) * a := by simp only [mul_assoc]
        _ = p * (a ^ (m + 1) * p) * a := by rw [(hcp.pow_right (m + 1)).eq]
        _ = (p * a ^ (m + 1)) * (p * a) := by simp only [mul_assoc]
        _ = q ^ (m + 2) := by rw [ih, hpa, ← pow_succ]
  have hap_pow : ∀ m : ℕ, a ^ (m + 1) * p = q ^ (m + 1) := fun m ↦
    (hcp.pow_right (m + 1)).symm.eq.trans (hpa_pow m)
  let r : ℝ := (2 * (‖b‖ + 1))⁻¹
  have hb1_pos : 0 < ‖b‖ + 1 := by positivity
  have hr_pos : 0 < r := by dsimp [r]; positivity
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt q (r := r)
    (by rw [isQuasinilpotent_iff.mp hq]; exact hr_pos)
  have hrb : r * (‖b‖ + 1) = (2⁻¹ : ℝ) := by
    dsimp [r]
    field_simp [hb1_pos.ne']
  have hexp : ∀ m : ℕ, r ^ (m + 1) * (‖b‖ + 1) ^ (m + 2) =
      (‖b‖ + 1) * 2⁻¹ * (2⁻¹ : ℝ) ^ m := fun m ↦ by
    calc r ^ (m + 1) * (‖b‖ + 1) ^ (m + 2)
        = (‖b‖ + 1) * (r ^ (m + 1) * (‖b‖ + 1) ^ (m + 1)) := by
            rw [pow_succ (‖b‖ + 1) (m + 1)]; ring
      _ = (‖b‖ + 1) * (r * (‖b‖ + 1)) ^ (m + 1) := by rw [← mul_pow]
      _ = (‖b‖ + 1) * 2⁻¹ * (2⁻¹ : ℝ) ^ m := by rw [hrb, pow_succ']; ring
  intro y hy
  rw [mem_commutant_iff] at hy
  let K : ℝ := C * ‖y‖ * (‖b‖ + 1) * 2⁻¹
  have htend : Tendsto (fun m : ℕ ↦ K * (2⁻¹ : ℝ) ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul K
  have hpyb : p * y * b = 0 := by
    apply norm_eq_zero.mp
    refine tendsto_nhds_unique (tendsto_const_nhds (x := ‖p * y * b‖))
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) htend)
    have hid : p * y * b = q ^ (m + 1) * y * b ^ (m + 2) := by
      conv_lhs => rw [eq_pow_mul_pow_succ_of_commute_of_mul_self hc hb (m + 1)]
      calc p * y * (a ^ (m + 1) * b ^ (m + 2))
          = p * (y * a ^ (m + 1)) * b ^ (m + 2) := by simp only [mul_assoc]
        _ = (p * a ^ (m + 1)) * y * b ^ (m + 2) := by
            rw [(hy.pow_right (m + 1)).eq]; simp only [mul_assoc]
        _ = q ^ (m + 1) * y * b ^ (m + 2) := by rw [hpa_pow m]
    have hbm : ‖b ^ (m + 2)‖ ≤ (‖b‖ + 1) ^ (m + 2) :=
      (norm_pow_le' b (Nat.succ_pos (m + 1))).trans
        (pow_le_pow_left₀ (norm_nonneg b) (by linarith) (m + 2))
    calc ‖p * y * b‖ = ‖q ^ (m + 1) * y * b ^ (m + 2)‖ := by rw [hid]
      _ ≤ ‖q ^ (m + 1) * y‖ * ‖b ^ (m + 2)‖ := norm_mul_le _ _
      _ ≤ (‖q ^ (m + 1)‖ * ‖y‖) * ‖b ^ (m + 2)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ((C * r ^ (m + 1)) * ‖y‖) * (‖b‖ + 1) ^ (m + 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hC (m + 1)) (norm_nonneg y)) hbm
            (norm_nonneg _) (by positivity)
      _ = C * ‖y‖ * (r ^ (m + 1) * (‖b‖ + 1) ^ (m + 2)) := by ring
      _ = K * (2⁻¹ : ℝ) ^ m := by rw [hexp m]; dsimp [K]; ring
  have hbyp : b * y * p = 0 := by
    apply norm_eq_zero.mp
    refine tendsto_nhds_unique (tendsto_const_nhds (x := ‖b * y * p‖))
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) htend)
    have hid : b * y * p = b ^ (m + 2) * y * q ^ (m + 1) := by
      conv_lhs => rw [eq_pow_succ_mul_pow_of_commute_of_mul_self hc hb (m + 1)]
      calc (b ^ (m + 2) * a ^ (m + 1)) * y * p
          = b ^ (m + 2) * (a ^ (m + 1) * y) * p := by simp only [mul_assoc]
        _ = b ^ (m + 2) * y * (a ^ (m + 1) * p) := by
            rw [(hy.pow_right (m + 1)).symm.eq]; simp only [mul_assoc]
        _ = b ^ (m + 2) * y * q ^ (m + 1) := by rw [hap_pow m]
    have hbm : ‖b ^ (m + 2)‖ ≤ (‖b‖ + 1) ^ (m + 2) :=
      (norm_pow_le' b (Nat.succ_pos (m + 1))).trans
        (pow_le_pow_left₀ (norm_nonneg b) (by linarith) (m + 2))
    calc ‖b * y * p‖ = ‖b ^ (m + 2) * y * q ^ (m + 1)‖ := by rw [hid]
      _ ≤ ‖b ^ (m + 2) * y‖ * ‖q ^ (m + 1)‖ := norm_mul_le _ _
      _ ≤ (‖b ^ (m + 2)‖ * ‖y‖) * ‖q ^ (m + 1)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ((‖b‖ + 1) ^ (m + 2) * ‖y‖) * (C * r ^ (m + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hbm (norm_nonneg y)) (hC (m + 1))
            (norm_nonneg _) (by positivity)
      _ = C * ‖y‖ * (r ^ (m + 1) * (‖b‖ + 1) ^ (m + 2)) := by ring
      _ = K * (2⁻¹ : ℝ) ^ m := by rw [hexp m]; dsimp [K]; ring
  have hyb : y * b = b * y * (a * b) := by
    calc y * b = (a * b) * y * b := sub_eq_zero.mp (by simpa only [p, sub_mul, one_mul] using hpyb)
      _ = b * (a * y) * b := by rw [hc.eq]; simp only [mul_assoc]
      _ = b * y * (a * b) := by rw [hy.symm.eq]; simp only [mul_assoc]
  have hby : b * y = b * y * (a * b) :=
    sub_eq_zero.mp (by simpa only [p, mul_sub, mul_one] using hbyp)
  exact hby.trans hyb.symm

end NormedRingBicommutant

section ComplexBanachAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- In a complex Banach algebra, ring-theoretic quasinilpotence coincides with analytic
quasinilpotence ($\lim_{n \to \infty} \|a^n\|^{1/n} = 0$). -/
theorem isRingQuasinilpotent_iff_isQuasinilpotent {a : A} :
    IsRingQuasinilpotent a ↔ IsQuasinilpotent a := by
  refine ⟨fun ha ↦ isQuasinilpotent_iff_spectrum_subset_singleton_zero.mpr fun μ hmem ↦ ?_,
    fun ha x hx ↦ ?_⟩
  · by_contra hμ
    have hμ0 : μ ≠ 0 := hμ
    have hx : Commute (algebraMap ℂ A (-μ⁻¹)) a := Algebra.commutes (-μ⁻¹) a
    have hu1 : IsUnit (1 + a * algebraMap ℂ A (-μ⁻¹)) := ha.isUnit_one_add hx
    have huμ : IsUnit (algebraMap ℂ A μ) := (Units.mk0 μ hμ0).isUnit.map (algebraMap ℂ A)
    have heq : algebraMap ℂ A μ * (1 + a * algebraMap ℂ A (-μ⁻¹)) = algebraMap ℂ A μ - a := by
      rw [mul_add, mul_one, ← mul_assoc, Algebra.commutes μ a, mul_assoc, ← map_mul,
        mul_neg, mul_inv_cancel₀ hμ0, map_neg, map_one, mul_neg, mul_one, sub_eq_add_neg]
    exact spectrum.mem_iff.mp hmem (heq ▸ huμ.mul hu1)
  · simpa only [mul_neg, sub_neg_eq_add] using
      ((mem_commutant_iff.mp hx).symm.neg_right.isQuasinilpotent_mul_left ha).isUnit_one_sub

/-- Koliha characterization of `IsGDrazinInverseOf` in a complex Banach algebra via single
commutation $a b = b a$, outer-inverse absorption $b a b = b$, and analytic quasinilpotence of
$a - a^2 b$. -/
theorem isGDrazinInverseOf_iff_isQuasinilpotent {a b : A} :
    IsGDrazinInverseOf a b ↔ Commute a b ∧ b * a * b = b ∧ IsQuasinilpotent (a - a ^ 2 * b) :=
  ⟨fun h ↦ ⟨h.commute, h.mul_self_eq,
    isRingQuasinilpotent_iff_isQuasinilpotent.mp h.isRingQuasinilpotent_sub⟩,
  fun ⟨hc, hb, hq⟩ ↦ ⟨hb.symm, mem_bicommutant_of_commute_of_isQuasinilpotent hc hb hq,
    isRingQuasinilpotent_iff_isQuasinilpotent.mpr hq⟩⟩

private lemma isGDrazinInverseOf_sq {a b : A} (h : IsGDrazinInverseOf a b) :
    IsGDrazinInverseOf (a ^ 2) (b ^ 2) := by
  obtain ⟨hc, hb, hq⟩ := isGDrazinInverseOf_iff_isQuasinilpotent.mp h
  refine isGDrazinInverseOf_iff_isQuasinilpotent.mpr ⟨hc.pow_pow 2 2, ?_, ?_⟩
  · calc b ^ 2 * a ^ 2 * b ^ 2
        = b ^ 2 * (a ^ 2 * b ^ 2) := mul_assoc _ _ _
      _ = b * (b * a * b) := by
          rw [pow_mul_pow_eq_mul_of_commute_of_mul_self hc hb (by decide : 1 ≤ 2), sq b,
            mul_assoc b b (a * b), ← mul_assoc b a b]
      _ = b ^ 2 := by rw [hb, sq]
  · have hdef : a ^ 2 - (a ^ 2) ^ 2 * b ^ 2 = (a - a ^ 2 * b) ^ 2 := by
      rw [sub_sq_mul_pow_eq_of_commute_of_mul_self hc hb (by decide : 1 ≤ 2),
        ← pow_mul, show 2 * 2 = 2 + 2 from rfl, pow_add a 2 2, mul_assoc (a ^ 2),
        pow_mul_pow_eq_mul_of_commute_of_mul_self hc hb (by decide : 1 ≤ 2),
        hc.eq, ← mul_assoc]
    rw [hdef]
    exact hq.pow (by decide : 2 ≠ 0)

private lemma isGDrazinInverseOf_of_sq {a H : A} (hH : IsGDrazinInverseOf (a ^ 2) H) :
    IsGDrazinInverseOf a (H * a) := by
  obtain ⟨hcH, hbH, hqH⟩ := isGDrazinInverseOf_iff_isQuasinilpotent.mp hH
  have hHa : Commute H a := hH.commute_of_commute ((Commute.refl a).pow_right 2)
  have hcab : Commute a (H * a) := hHa.symm.mul_right (Commute.refl a)
  have hbab : (H * a) * a * (H * a) = H * a := by
    calc (H * a) * a * (H * a) = (H * a ^ 2 * H) * a := by rw [sq]; simp only [mul_assoc]
      _ = H * a := by rw [hbH]
  refine isGDrazinInverseOf_iff_isQuasinilpotent.mpr ⟨hcab, hbab, ?_⟩
  have hdef : (a - a ^ 2 * (H * a)) ^ 2 = a ^ 2 - (a ^ 2) ^ 2 * H := by
    rw [sub_sq_mul_pow_eq_of_commute_of_mul_self hcab hbab (by decide : 1 ≤ 2),
      mul_assoc (a ^ 2) (H * a) a, mul_assoc H a a, ← sq a, hcH.symm.eq, ← mul_assoc, ← sq (a ^ 2)]
  have hq2 : IsQuasinilpotent ((a - a ^ 2 * (H * a)) ^ 2) := by rwa [hdef]
  rw [isQuasinilpotent_iff, gelfandRadius_pow_of_ne_zero _ (by decide : 2 ≠ 0),
    pow_eq_zero_iff (by decide : 2 ≠ 0)] at hq2
  exact isQuasinilpotent_iff.mpr hq2

/-- Mosić's square characterization in a complex Banach algebra: $a^2$ is generalized Drazin
invertible if and only if $a$ is generalized Drazin invertible. -/
theorem isGDrazinInvertible_sq_iff {a : A} :
    IsGDrazinInvertible (a ^ 2) ↔ IsGDrazinInvertible a :=
  ⟨fun ⟨H, hH⟩ ↦ ⟨H * a, isGDrazinInverseOf_of_sq hH⟩,
    fun ⟨b, hb⟩ ↦ ⟨b ^ 2, isGDrazinInverseOf_sq hb⟩⟩

/-- In a complex Banach algebra, if $a \in A^d$, then $(a^2)^d = (a^d)^2$. -/
theorem gDrazinInverse_sq_of_isGDrazinInvertible {a : A} (ha : IsGDrazinInvertible a) :
    gDrazinInverse (a ^ 2) = gDrazinInverse a ^ 2 :=
  (isGDrazinInverseOf_sq ha.isGDrazinInverseOf_gDrazinInverse).eq_gDrazinInverse.symm

/-- In a complex Banach algebra, if $a$ is generalized Drazin invertible, then
$a^d = (a^2)^d a$. -/
theorem gDrazinInverse_eq_gDrazinInverse_sq_mul_of_isGDrazinInvertible {a : A}
    (ha : IsGDrazinInvertible a) : gDrazinInverse a = gDrazinInverse (a ^ 2) * a :=
  (isGDrazinInverseOf_of_sq
    (isGDrazinInvertible_sq_iff.mpr ha).isGDrazinInverseOf_gDrazinInverse).eq_gDrazinInverse.symm

end ComplexBanachAlgebra

end Papers.arxiv_2110_00922
