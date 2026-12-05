module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szabolcs Tengely, Maciej Ulas, "Diophantine
   problems related to cyclic cubic and quartic fields", arXiv:2106.14558,
   https://arxiv.org/abs/2106.14558v1, DOI: https://doi.org/10.1016/j.jnt.2022.01.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Polynomial Congruence Definitions and Structural Lemmas

This module formalizes the foundational polynomial congruence predicates, normalization
conditions, degree bounds, and parametric polynomial families from Sections 1–3 of
Tengely and Ulas, *Diophantine problems related to cyclic cubic and quartic fields*
(`arXiv:2106.14558`).

## Main declarations

* `IsCubicCongSol`, `IsCubicCongSystem`, `isCubicCongSol_iff_system`, `cubicLambda`:
  cubic polynomial congruence $f^3 + g^3 + 1 \equiv 0 \pmod{fg}$ and its system form.
* `IsQuarticCongSol`, `IsQuarticCongSystem`, `isQuarticCongSol_iff_system`, `quarticL`:
  quartic polynomial congruence $f^4 - 4g^2 + 4 \equiv 0 \pmod{fg}$, sign symmetries, and
  its system form.
* `affineSub`, `AffineEquivSol`: affine reparametrizations $t \mapsto ut + v$ and equivalence.
* `IsDepressed`, `exists_affine_shift_isDepressed`: vanishing of the subleading coefficient.
* `IsPrimitivePair`: non-existence of nontrivial common right-composition factors.
* `HasPowerFreeLeadingCoeff`, `exists_affine_scale_hasPowerFreeLeadingCoeff`: $p$-adic
  valuation bound $|\nu_p(a_m)| < m$ on the leading coefficient.
* `IsNonTrivialCubicSol`, `IsNonTrivialQuarticSol`: combined non-triviality predicates,
  degree bounds, and `even_natDegree_of_dvd_quarticAddFour` showing every rational divisor of
  $f^4 + 4$ has even degree.
* `shanksCubicPoly`, `baladyCubicPoly`, `baladyWashingtonPoly`: parametric cyclic cubic
  and quartic polynomials from Section 1.
-/

public section

open Polynomial

namespace Papers.arxiv_2106_14558

private lemma C_four : (4 : ℚ[X]) = C 4 := (C_ofNat 4).symm

private lemma four_mul_C_quarter : (4 : ℚ[X]) * C (1 / 4 : ℚ) = 1 := by
  rw [C_four, ← C_mul]
  norm_num

/-! ## Cubic and Quartic Congruence Predicates -/

/-- A pair of nonzero polynomials `(f, g)` over `ℚ` satisfies the cubic congruence
$f^3 + g^3 + 1 \equiv 0 \pmod{fg}$. -/
def IsCubicCongSol (f g : ℚ[X]) : Prop :=
  f ≠ 0 ∧ g ≠ 0 ∧ f * g ∣ f ^ 3 + g ^ 3 + 1

lemma isCubicCongSol_iff (f g : ℚ[X]) :
    IsCubicCongSol f g ↔ f ≠ 0 ∧ g ≠ 0 ∧ f * g ∣ f ^ 3 + g ^ 3 + 1 :=
  Iff.rfl

lemma IsCubicCongSol.ne_zero_left {f g : ℚ[X]} (h : IsCubicCongSol f g) : f ≠ 0 := h.1

lemma IsCubicCongSol.ne_zero_right {f g : ℚ[X]} (h : IsCubicCongSol f g) : g ≠ 0 := h.2.1

lemma IsCubicCongSol.dvd {f g : ℚ[X]} (h : IsCubicCongSol f g) :
    f * g ∣ f ^ 3 + g ^ 3 + 1 :=
  h.2.2

/-- Symmetry of the cubic congruence solution predicate under swapping `f` and `g`. -/
theorem IsCubicCongSol.symm {f g : ℚ[X]} (h : IsCubicCongSol f g) : IsCubicCongSol g f := by
  refine ⟨h.2.1, h.1, ?_⟩
  rw [mul_comm g f, add_comm (g ^ 3) (f ^ 3)]
  exact h.2.2

theorem isCubicCongSol_comm (f g : ℚ[X]) : IsCubicCongSol f g ↔ IsCubicCongSol g f :=
  ⟨IsCubicCongSol.symm, IsCubicCongSol.symm⟩

/-- The equivalent system form of the cubic congruence: `f ≠ 0`, `g ≠ 0`,
`g ∣ f ^ 3 + 1`, and `f ∣ g ^ 3 + 1`. -/
def IsCubicCongSystem (f g : ℚ[X]) : Prop :=
  f ≠ 0 ∧ g ≠ 0 ∧ g ∣ f ^ 3 + 1 ∧ f ∣ g ^ 3 + 1

lemma isCubicCongSystem_iff (f g : ℚ[X]) :
    IsCubicCongSystem f g ↔ f ≠ 0 ∧ g ≠ 0 ∧ g ∣ f ^ 3 + 1 ∧ f ∣ g ^ 3 + 1 :=
  Iff.rfl

theorem IsCubicCongSystem.symm {f g : ℚ[X]} (h : IsCubicCongSystem f g) :
    IsCubicCongSystem g f :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Equivalence between the single cubic congruence modulo `f * g` and the simultaneous
divisibility system `g ∣ f ^ 3 + 1` and `f ∣ g ^ 3 + 1`. -/
theorem isCubicCongSol_iff_system (f g : ℚ[X]) :
    IsCubicCongSol f g ↔ IsCubicCongSystem f g := by
  constructor
  · rintro ⟨hf, hg, hdvd⟩
    refine ⟨hf, hg, ?_, ?_⟩
    · have hgsum : g ∣ (f ^ 3 + 1) + g ^ 3 := by
        simpa [add_assoc, add_comm, add_left_comm] using dvd_trans (dvd_mul_left g f) hdvd
      exact (dvd_add_left (dvd_pow_self g (by decide))).mp hgsum
    · have hfsum : f ∣ (g ^ 3 + 1) + f ^ 3 := by
        simpa [add_assoc, add_comm, add_left_comm] using dvd_trans (dvd_mul_right f g) hdvd
      exact (dvd_add_left (dvd_pow_self f (by decide))).mp hfsum
  · rintro ⟨hf, hg, ⟨q, hq⟩, ⟨p, hp⟩⟩
    refine ⟨hf, hg, ?_⟩
    have hcop : IsCoprime f g := ⟨-f ^ 2, q, by linear_combination -hq⟩
    have hfdvd : f ∣ f ^ 3 + g ^ 3 + 1 := by
      rw [show f ^ 3 + g ^ 3 + 1 = f ^ 3 + (g ^ 3 + 1) by ring]
      exact dvd_add (dvd_pow_self f (by decide)) ⟨p, hp⟩
    have hgdvd : g ∣ f ^ 3 + g ^ 3 + 1 := by
      rw [show f ^ 3 + g ^ 3 + 1 = (f ^ 3 + 1) + g ^ 3 by ring]
      exact dvd_add ⟨q, hq⟩ (dvd_pow_self g (by decide))
    exact hcop.mul_dvd hfdvd hgdvd

theorem IsCubicCongSol.dvd_left_cube_add_one {f g : ℚ[X]} (h : IsCubicCongSol f g) :
    g ∣ f ^ 3 + 1 :=
  ((isCubicCongSol_iff_system f g).mp h).2.2.1

theorem IsCubicCongSol.dvd_right_cube_add_one {f g : ℚ[X]} (h : IsCubicCongSol f g) :
    f ∣ g ^ 3 + 1 :=
  ((isCubicCongSol_iff_system f g).mp h).2.2.2

theorem IsCubicCongSol.isCoprime {f g : ℚ[X]} (h : IsCubicCongSol f g) : IsCoprime f g := by
  obtain ⟨q, hq⟩ := h.dvd_left_cube_add_one
  exact ⟨-f ^ 2, q, by linear_combination -hq⟩

/-- A pair of nonzero polynomials `(f, g)` over `ℚ` satisfies the quartic congruence
$f^4 - 4g^2 + 4 \equiv 0 \pmod{fg}$. -/
def IsQuarticCongSol (f g : ℚ[X]) : Prop :=
  f ≠ 0 ∧ g ≠ 0 ∧ f * g ∣ f ^ 4 - 4 * g ^ 2 + 4

lemma isQuarticCongSol_iff (f g : ℚ[X]) :
    IsQuarticCongSol f g ↔ f ≠ 0 ∧ g ≠ 0 ∧ f * g ∣ f ^ 4 - 4 * g ^ 2 + 4 :=
  Iff.rfl

lemma IsQuarticCongSol.ne_zero_left {f g : ℚ[X]} (h : IsQuarticCongSol f g) : f ≠ 0 := h.1

lemma IsQuarticCongSol.ne_zero_right {f g : ℚ[X]} (h : IsQuarticCongSol f g) : g ≠ 0 := h.2.1

lemma IsQuarticCongSol.dvd {f g : ℚ[X]} (h : IsQuarticCongSol f g) :
    f * g ∣ f ^ 4 - 4 * g ^ 2 + 4 :=
  h.2.2

/-- The equivalent system form of the quartic congruence: `f ≠ 0`, `g ≠ 0`,
`g ∣ f ^ 4 + 4`, and `f ∣ 4 - 4 * g ^ 2`. -/
def IsQuarticCongSystem (f g : ℚ[X]) : Prop :=
  f ≠ 0 ∧ g ≠ 0 ∧ g ∣ f ^ 4 + 4 ∧ f ∣ 4 - 4 * g ^ 2

lemma isQuarticCongSystem_iff (f g : ℚ[X]) :
    IsQuarticCongSystem f g ↔ f ≠ 0 ∧ g ≠ 0 ∧ g ∣ f ^ 4 + 4 ∧ f ∣ 4 - 4 * g ^ 2 :=
  Iff.rfl

/-- Equivalence between the single quartic congruence modulo `f * g` and the simultaneous
divisibility system `g ∣ f ^ 4 + 4` and `f ∣ 4 - 4 * g ^ 2`. -/
theorem isQuarticCongSol_iff_system (f g : ℚ[X]) :
    IsQuarticCongSol f g ↔ IsQuarticCongSystem f g := by
  constructor
  · rintro ⟨hf, hg, hdvd⟩
    refine ⟨hf, hg, ?_, ?_⟩
    · have hgsum : g ∣ (f ^ 4 + 4) - 4 * g ^ 2 := by
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
          dvd_trans (dvd_mul_left g f) hdvd
      have hgpow : g ∣ 4 * g ^ 2 := dvd_mul_of_dvd_right (dvd_pow_self g (by decide)) 4
      exact (dvd_sub_left hgpow).mp hgsum
    · have hfsum : f ∣ (4 - 4 * g ^ 2) + f ^ 4 := by
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
          dvd_trans (dvd_mul_right f g) hdvd
      exact (dvd_add_left (dvd_pow_self f (by decide))).mp hfsum
  · rintro ⟨hf, hg, ⟨q, hq⟩, ⟨p, hp⟩⟩
    refine ⟨hf, hg, ?_⟩
    have hcop : IsCoprime f g := by
      refine ⟨-C (1 / 4 : ℚ) * f ^ 3, C (1 / 4 : ℚ) * q, ?_⟩
      calc
        (-C (1 / 4 : ℚ) * f ^ 3) * f + (C (1 / 4 : ℚ) * q) * g
            = C (1 / 4 : ℚ) * (g * q - f ^ 4) := by ring
        _ = C (1 / 4 : ℚ) * 4 := by linear_combination -C (1 / 4 : ℚ) * hq
        _ = 1 := by linear_combination four_mul_C_quarter
    have hfdvd : f ∣ f ^ 4 - 4 * g ^ 2 + 4 := by
      rw [show f ^ 4 - 4 * g ^ 2 + 4 = f ^ 4 + (4 - 4 * g ^ 2) by ring]
      exact dvd_add (dvd_pow_self f (by decide)) ⟨p, hp⟩
    have hgdvd : g ∣ f ^ 4 - 4 * g ^ 2 + 4 := by
      rw [show f ^ 4 - 4 * g ^ 2 + 4 = (f ^ 4 + 4) - 4 * g ^ 2 by ring]
      exact dvd_sub ⟨q, hq⟩ (dvd_mul_of_dvd_right (dvd_pow_self g (by decide)) 4)
    exact hcop.mul_dvd hfdvd hgdvd

theorem IsQuarticCongSol.dvd_quartic_add_four {f g : ℚ[X]} (h : IsQuarticCongSol f g) :
    g ∣ f ^ 4 + 4 :=
  ((isQuarticCongSol_iff_system f g).mp h).2.2.1

theorem IsQuarticCongSol.dvd_four_sub_four_sq {f g : ℚ[X]} (h : IsQuarticCongSol f g) :
    f ∣ 4 - 4 * g ^ 2 :=
  ((isQuarticCongSol_iff_system f g).mp h).2.2.2

theorem IsQuarticCongSol.isCoprime {f g : ℚ[X]} (h : IsQuarticCongSol f g) : IsCoprime f g := by
  obtain ⟨q, hq⟩ := h.dvd_quartic_add_four
  refine ⟨-C (1 / 4 : ℚ) * f ^ 3, C (1 / 4 : ℚ) * q, ?_⟩
  calc
    (-C (1 / 4 : ℚ) * f ^ 3) * f + (C (1 / 4 : ℚ) * q) * g
        = C (1 / 4 : ℚ) * (g * q - f ^ 4) := by ring
    _ = C (1 / 4 : ℚ) * 4 := by linear_combination -C (1 / 4 : ℚ) * hq
    _ = 1 := by linear_combination four_mul_C_quarter

/-- Sign symmetry of the quartic congruence in the first argument: `(f, g) ↦ (-f, g)`. -/
theorem IsQuarticCongSol.neg_left {f g : ℚ[X]} (h : IsQuarticCongSol f g) :
    IsQuarticCongSol (-f) g := by
  refine ⟨neg_ne_zero.mpr h.1, h.2.1, ?_⟩
  rw [neg_mul, neg_dvd, Even.neg_pow (by decide : Even 4)]
  exact h.2.2

@[simp]
theorem isQuarticCongSol_neg_left_iff (f g : ℚ[X]) :
    IsQuarticCongSol (-f) g ↔ IsQuarticCongSol f g :=
  ⟨fun h => by simpa using h.neg_left, IsQuarticCongSol.neg_left⟩

/-- Sign symmetry of the quartic congruence in the second argument: `(f, g) ↦ (f, -g)`. -/
theorem IsQuarticCongSol.neg_right {f g : ℚ[X]} (h : IsQuarticCongSol f g) :
    IsQuarticCongSol f (-g) := by
  refine ⟨h.1, neg_ne_zero.mpr h.2.1, ?_⟩
  rw [mul_neg, neg_dvd, neg_sq]
  exact h.2.2

@[simp]
theorem isQuarticCongSol_neg_right_iff (f g : ℚ[X]) :
    IsQuarticCongSol f (-g) ↔ IsQuarticCongSol f g :=
  ⟨fun h => by simpa using h.neg_right, IsQuarticCongSol.neg_right⟩

/-- The cubic quotient polynomial $\lambda(t) = (f^3 + g^3 + 1)/(fg)$ associated with a
cubic congruence solution `(f, g)`. -/
@[expose] noncomputable def cubicLambda (f g : ℚ[X]) : ℚ[X] :=
  (f ^ 3 + g ^ 3 + 1) / (f * g)

lemma cubicLambda_def (f g : ℚ[X]) :
    cubicLambda f g = (f ^ 3 + g ^ 3 + 1) / (f * g) :=
  rfl

theorem cubicLambda_symm (f g : ℚ[X]) : cubicLambda f g = cubicLambda g f := by
  simp only [cubicLambda_def, add_comm (f ^ 3) (g ^ 3), mul_comm f g]

theorem mul_cubicLambda_eq {f g : ℚ[X]} (h : IsCubicCongSol f g) :
    f * g * cubicLambda f g = f ^ 3 + g ^ 3 + 1 := by
  rw [cubicLambda_def]
  exact EuclideanDomain.mul_div_cancel' (mul_ne_zero h.1 h.2.1) h.2.2

theorem eval_cubicLambda_of_ne_zero {f g : ℚ[X]} (h : IsCubicCongSol f g) {x : ℚ}
    (hfx : f.eval x ≠ 0) (hgx : g.eval x ≠ 0) :
    (cubicLambda f g).eval x = (f.eval x ^ 3 + g.eval x ^ 3 + 1) / (f.eval x * g.eval x) := by
  have hev : (f * g * cubicLambda f g).eval x = (f ^ 3 + g ^ 3 + 1).eval x :=
    congrArg (eval x) (mul_cubicLambda_eq h)
  simp only [eval_mul, eval_add, eval_pow, eval_one] at hev
  exact eq_div_of_mul_eq (mul_ne_zero hfx hgx) (by linear_combination hev)

/-- The quartic quotient polynomial $L(t) = (f^4 - 4g^2 + 4)/(4fg)$ associated with a
quartic congruence solution `(f, g)`. -/
@[expose] noncomputable def quarticL (f g : ℚ[X]) : ℚ[X] :=
  (f ^ 4 - 4 * g ^ 2 + 4) / (4 * f * g)

lemma quarticL_def (f g : ℚ[X]) :
    quarticL f g = (f ^ 4 - 4 * g ^ 2 + 4) / (4 * f * g) :=
  rfl

theorem four_mul_mul_quarticL_eq {f g : ℚ[X]} (h : IsQuarticCongSol f g) :
    4 * f * g * quarticL f g = f ^ 4 - 4 * g ^ 2 + 4 := by
  rw [quarticL_def]
  have hfour_ne : (4 : ℚ[X]) ≠ 0 := by
    rw [C_four]
    exact C_ne_zero.mpr (by norm_num)
  have hdiv : 4 * f * g ∣ f ^ 4 - 4 * g ^ 2 + 4 := by
    rcases h.2.2 with ⟨q, hq⟩
    refine ⟨C (1 / 4 : ℚ) * q, ?_⟩
    calc
      f ^ 4 - 4 * g ^ 2 + 4 = (f * g) * q := hq
      _ = 1 * (f * g) * q := by ring
      _ = (4 * C (1 / 4 : ℚ)) * (f * g) * q := by rw [four_mul_C_quarter]
      _ = 4 * f * g * (C (1 / 4 : ℚ) * q) := by ring
  exact EuclideanDomain.mul_div_cancel' (mul_ne_zero (mul_ne_zero hfour_ne h.1) h.2.1) hdiv

theorem quarticL_neg_left {f g : ℚ[X]} (h : IsQuarticCongSol f g) :
    quarticL (-f) g = -quarticL f g := by
  have hfour_ne : (4 : ℚ[X]) ≠ 0 := by
    rw [C_four]
    exact C_ne_zero.mpr (by norm_num)
  have hne : 4 * (-f) * g ≠ 0 :=
    mul_ne_zero (mul_ne_zero hfour_ne (neg_ne_zero.mpr h.1)) h.2.1
  apply mul_left_cancel₀ hne
  rw [four_mul_mul_quarticL_eq h.neg_left]
  have hmul : 4 * (-f) * g * (-quarticL f g) = 4 * f * g * quarticL f g := by ring
  rw [hmul, four_mul_mul_quarticL_eq h, Even.neg_pow (by decide : Even 4)]

theorem quarticL_neg_right {f g : ℚ[X]} (h : IsQuarticCongSol f g) :
    quarticL f (-g) = -quarticL f g := by
  have hfour_ne : (4 : ℚ[X]) ≠ 0 := by
    rw [C_four]
    exact C_ne_zero.mpr (by norm_num)
  have hne : 4 * f * (-g) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hfour_ne h.1) (neg_ne_zero.mpr h.2.1)
  apply mul_left_cancel₀ hne
  rw [four_mul_mul_quarticL_eq h.neg_right]
  have hmul : 4 * f * (-g) * (-quarticL f g) = 4 * f * g * quarticL f g := by ring
  rw [hmul, four_mul_mul_quarticL_eq h, neg_sq]

theorem eval_quarticL_of_ne_zero {f g : ℚ[X]} (h : IsQuarticCongSol f g) {x : ℚ}
    (hfx : f.eval x ≠ 0) (hgx : g.eval x ≠ 0) :
    (quarticL f g).eval x =
      (f.eval x ^ 4 - 4 * g.eval x ^ 2 + 4) / (4 * f.eval x * g.eval x) := by
  have hev : (4 * f * g * quarticL f g).eval x = (f ^ 4 - 4 * g ^ 2 + 4).eval x :=
    congrArg (eval x) (four_mul_mul_quarticL_eq h)
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_ofNat] at hev
  exact eq_div_of_mul_eq (mul_ne_zero (mul_ne_zero (by norm_num) hfx) hgx)
    (by linear_combination hev)

/-! ## Affine Substitution and Equivalence -/

/-- Affine substitution $f(u X + v)$ on `ℚ[X]`. -/
@[expose] noncomputable def affineSub (u v : ℚ) (f : ℚ[X]) : ℚ[X] :=
  f.comp (C u * X + C v)

lemma affineSub_def (u v : ℚ) (f : ℚ[X]) :
    affineSub u v f = f.comp (C u * X + C v) :=
  rfl

@[simp]
lemma affineSub_add (u v : ℚ) (f g : ℚ[X]) :
    affineSub u v (f + g) = affineSub u v f + affineSub u v g :=
  add_comp

@[simp]
lemma affineSub_sub (u v : ℚ) (f g : ℚ[X]) :
    affineSub u v (f - g) = affineSub u v f - affineSub u v g :=
  sub_comp

@[simp]
lemma affineSub_neg (u v : ℚ) (f : ℚ[X]) :
    affineSub u v (-f) = -affineSub u v f :=
  neg_comp

@[simp]
lemma affineSub_mul (u v : ℚ) (f g : ℚ[X]) :
    affineSub u v (f * g) = affineSub u v f * affineSub u v g :=
  mul_comp f g (C u * X + C v)

@[simp]
lemma affineSub_pow (u v : ℚ) (f : ℚ[X]) (n : ℕ) :
    affineSub u v (f ^ n) = affineSub u v f ^ n :=
  pow_comp f (C u * X + C v) n

@[simp]
lemma affineSub_zero (u v : ℚ) : affineSub u v 0 = 0 :=
  zero_comp

@[simp]
lemma affineSub_one (u v : ℚ) : affineSub u v 1 = 1 :=
  one_comp

@[simp]
lemma affineSub_C (u v c : ℚ) : affineSub u v (C c) = C c :=
  C_comp

@[simp]
lemma affineSub_natCast (u v : ℚ) (n : ℕ) : affineSub u v n = n := by
  simp [affineSub_def]

@[simp]
lemma affineSub_ofNat (u v : ℚ) (n : ℕ) [n.AtLeastTwo] :
    affineSub u v ofNat(n) = ofNat(n) :=
  affineSub_natCast u v n

@[simp]
lemma affineSub_X (u v : ℚ) : affineSub u v X = C u * X + C v :=
  X_comp

@[simp]
lemma affineSub_one_zero (f : ℚ[X]) : affineSub 1 0 f = f := by
  simp [affineSub_def]

theorem affineSub_comp (u₁ v₁ u₂ v₂ : ℚ) (f : ℚ[X]) :
    affineSub u₁ v₁ (affineSub u₂ v₂ f) = affineSub (u₂ * u₁) (u₂ * v₁ + v₂) f := by
  simp only [affineSub_def, comp_assoc, add_comp, mul_comp, C_comp, X_comp]
  congr 1
  simp only [C_mul, C_add]
  ring

theorem affineSub_comp_inv {u : ℚ} (hu : u ≠ 0) (v : ℚ) (f : ℚ[X]) :
    (affineSub u v f).comp (C u⁻¹ * X - C (v / u)) = f := by
  rw [sub_eq_add_neg, ← C_neg, ← neg_div]
  change affineSub u⁻¹ (-v / u) (affineSub u v f) = f
  rw [affineSub_comp, mul_inv_cancel₀ hu, show u * (-v / u) + v = 0 by field_simp; ring]
  exact affineSub_one_zero f

theorem affineSub_inv_cancel {u : ℚ} (hu : u ≠ 0) (v : ℚ) (f : ℚ[X]) :
    affineSub u⁻¹ (-v / u) (affineSub u v f) = f := by
  rw [affineSub_def, neg_div, C_neg, ← sub_eq_add_neg]
  exact affineSub_comp_inv hu v f

theorem affineSub_cancel_inv {u : ℚ} (hu : u ≠ 0) (v : ℚ) (f : ℚ[X]) :
    affineSub u v (affineSub u⁻¹ (-v / u) f) = f := by
  rw [affineSub_comp, inv_mul_cancel₀ hu, show u⁻¹ * v + -v / u = 0 by field_simp; ring]
  exact affineSub_one_zero f

private lemma natDegree_C_mul_X_add_C {u : ℚ} (hu : u ≠ 0) (v : ℚ) :
    (C u * X + C v).natDegree = 1 := by
  have h1 : (C u * X).natDegree = 1 := by simp [natDegree_C_mul hu]
  have h0 : (C v).natDegree = 0 := natDegree_C v
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [h1, h0]; decide), h1]

private lemma leadingCoeff_C_mul_X_add_C {u : ℚ} (hu : u ≠ 0) (v : ℚ) :
    (C u * X + C v).leadingCoeff = u := by
  rw [leadingCoeff, natDegree_C_mul_X_add_C hu v]
  simp

theorem affineSub_natDegree {u : ℚ} (hu : u ≠ 0) (v : ℚ) (f : ℚ[X]) :
    (affineSub u v f).natDegree = f.natDegree := by
  rw [affineSub_def, natDegree_comp, natDegree_C_mul_X_add_C hu v, mul_one]

theorem affineSub_leadingCoeff {u : ℚ} (hu : u ≠ 0) (v : ℚ) (f : ℚ[X]) :
    (affineSub u v f).leadingCoeff = f.leadingCoeff * u ^ f.natDegree := by
  rw [affineSub_def, leadingCoeff_comp (by rw [natDegree_C_mul_X_add_C hu v]; decide),
    leadingCoeff_C_mul_X_add_C hu v]

@[simp]
theorem affineSub_eq_zero_iff {u : ℚ} (hu : u ≠ 0) (v : ℚ) (f : ℚ[X]) :
    affineSub u v f = 0 ↔ f = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, affineSub_zero]⟩
  have hinv := congrArg (affineSub u⁻¹ (-v / u)) h
  rwa [affineSub_inv_cancel hu v f, affineSub_zero] at hinv

theorem affineSub_ne_zero_iff {u : ℚ} (hu : u ≠ 0) (v : ℚ) (f : ℚ[X]) :
    affineSub u v f ≠ 0 ↔ f ≠ 0 :=
  (affineSub_eq_zero_iff hu v f).not

theorem affineSub_ne_zero {u : ℚ} (hu : u ≠ 0) (v : ℚ) {f : ℚ[X]} (hf : f ≠ 0) :
    affineSub u v f ≠ 0 :=
  (affineSub_ne_zero_iff hu v f).mpr hf

theorem affineSub_dvd_iff {u : ℚ} (hu : u ≠ 0) (v : ℚ) (f g : ℚ[X]) :
    affineSub u v f ∣ affineSub u v g ↔ f ∣ g := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨affineSub u⁻¹ (-v / u) q, ?_⟩
    have h := congrArg (affineSub u⁻¹ (-v / u)) hq
    simpa [affineSub_mul, affineSub_inv_cancel hu v] using h
  · rintro ⟨q, rfl⟩
    exact ⟨affineSub u v q, by rw [affineSub_mul]⟩

theorem affineSub_eval (u v : ℚ) (f : ℚ[X]) (x : ℚ) :
    (affineSub u v f).eval x = f.eval (u * x + v) := by
  simp [affineSub_def, eval_comp]

/-- Affine reparametrization preserves cubic congruence solutions. -/
theorem IsCubicCongSol.affineSub {f g : ℚ[X]} (u v : ℚ) (hu : u ≠ 0)
    (h : IsCubicCongSol f g) :
    IsCubicCongSol (arxiv_2106_14558.affineSub u v f)
      (arxiv_2106_14558.affineSub u v g) := by
  refine ⟨affineSub_ne_zero hu v h.1, affineSub_ne_zero hu v h.2.1, ?_⟩
  rcases h.2.2 with ⟨q, hq⟩
  refine ⟨arxiv_2106_14558.affineSub u v q, ?_⟩
  have hsub := congrArg (arxiv_2106_14558.affineSub u v) hq
  simpa only [affineSub_add, affineSub_pow, affineSub_one, affineSub_mul] using hsub

theorem IsCubicCongSol.affineSub_iff {f g : ℚ[X]} (u v : ℚ) (hu : u ≠ 0) :
    IsCubicCongSol (arxiv_2106_14558.affineSub u v f)
      (arxiv_2106_14558.affineSub u v g) ↔ IsCubicCongSol f g := by
  refine ⟨fun h => ?_, IsCubicCongSol.affineSub u v hu⟩
  have h' := h.affineSub u⁻¹ (-v / u) (inv_ne_zero hu)
  rwa [affineSub_inv_cancel hu v f, affineSub_inv_cancel hu v g] at h'

/-- Affine reparametrization preserves quartic congruence solutions. -/
theorem IsQuarticCongSol.affineSub {f g : ℚ[X]} (u v : ℚ) (hu : u ≠ 0)
    (h : IsQuarticCongSol f g) :
    IsQuarticCongSol (arxiv_2106_14558.affineSub u v f)
      (arxiv_2106_14558.affineSub u v g) := by
  refine ⟨affineSub_ne_zero hu v h.1, affineSub_ne_zero hu v h.2.1, ?_⟩
  rcases h.2.2 with ⟨q, hq⟩
  refine ⟨arxiv_2106_14558.affineSub u v q, ?_⟩
  have hsub := congrArg (arxiv_2106_14558.affineSub u v) hq
  have hfour : arxiv_2106_14558.affineSub u v (4 : ℚ[X]) = 4 := by
    rw [C_four, affineSub_C]
  simpa only [affineSub_add, affineSub_sub, affineSub_mul, affineSub_pow, hfour] using hsub

theorem IsQuarticCongSol.affineSub_iff {f g : ℚ[X]} (u v : ℚ) (hu : u ≠ 0) :
    IsQuarticCongSol (arxiv_2106_14558.affineSub u v f)
      (arxiv_2106_14558.affineSub u v g) ↔ IsQuarticCongSol f g := by
  refine ⟨fun h => ?_, IsQuarticCongSol.affineSub u v hu⟩
  have h' := h.affineSub u⁻¹ (-v / u) (inv_ne_zero hu)
  rwa [affineSub_inv_cancel hu v f, affineSub_inv_cancel hu v g] at h'

theorem cubicLambda_affineSub {f g : ℚ[X]} (u v : ℚ) (hu : u ≠ 0)
    (h : IsCubicCongSol f g) :
    cubicLambda (affineSub u v f) (affineSub u v g) = affineSub u v (cubicLambda f g) := by
  have hsol := h.affineSub u v hu
  have hne : affineSub u v f * affineSub u v g ≠ 0 := mul_ne_zero hsol.1 hsol.2.1
  apply mul_left_cancel₀ hne
  have hmul := congrArg (affineSub u v) (mul_cubicLambda_eq h)
  rw [affineSub_mul, affineSub_mul, affineSub_add, affineSub_add,
    affineSub_pow, affineSub_pow, affineSub_one] at hmul
  rw [mul_cubicLambda_eq hsol, ← hmul]

theorem quarticL_affineSub {f g : ℚ[X]} (u v : ℚ) (hu : u ≠ 0)
    (h : IsQuarticCongSol f g) :
    quarticL (affineSub u v f) (affineSub u v g) = affineSub u v (quarticL f g) := by
  have hsol := h.affineSub u v hu
  have hfour_ne : (4 : ℚ[X]) ≠ 0 := by
    rw [C_four]
    exact C_ne_zero.mpr (by norm_num)
  have hne : 4 * affineSub u v f * affineSub u v g ≠ 0 :=
    mul_ne_zero (mul_ne_zero hfour_ne hsol.1) hsol.2.1
  apply mul_left_cancel₀ hne
  rw [four_mul_mul_quarticL_eq hsol]
  have hsub := congrArg (affineSub u v) (four_mul_mul_quarticL_eq h)
  have hfour : affineSub u v (4 : ℚ[X]) = 4 := by
    rw [C_four, affineSub_C]
  simpa only [affineSub_mul, affineSub_add, affineSub_sub, affineSub_pow, hfour] using hsub.symm

/-- Two polynomial pairs `(f₁, g₁)` and `(f₂, g₂)` are affine equivalent if they differ by a
non-degenerate affine change of variables $t \mapsto u t + v$ with $u \neq 0$. -/
def AffineEquivSol (f₁ g₁ f₂ g₂ : ℚ[X]) : Prop :=
  ∃ u v : ℚ, u ≠ 0 ∧ f₁ = affineSub u v f₂ ∧ g₁ = affineSub u v g₂

lemma affineEquivSol_iff (f₁ g₁ f₂ g₂ : ℚ[X]) :
    AffineEquivSol f₁ g₁ f₂ g₂ ↔
      ∃ u v : ℚ, u ≠ 0 ∧ f₁ = affineSub u v f₂ ∧ g₁ = affineSub u v g₂ :=
  Iff.rfl

theorem AffineEquivSol.refl (f g : ℚ[X]) : AffineEquivSol f g f g :=
  ⟨1, 0, one_ne_zero, (affineSub_one_zero f).symm, (affineSub_one_zero g).symm⟩

theorem AffineEquivSol.symm {f₁ g₁ f₂ g₂ : ℚ[X]} (h : AffineEquivSol f₁ g₁ f₂ g₂) :
    AffineEquivSol f₂ g₂ f₁ g₁ := by
  rcases h with ⟨u, v, hu, rfl, rfl⟩
  exact ⟨u⁻¹, -v / u, inv_ne_zero hu,
    (affineSub_inv_cancel hu v f₂).symm, (affineSub_inv_cancel hu v g₂).symm⟩

theorem AffineEquivSol.trans {f₁ g₁ f₂ g₂ f₃ g₃ : ℚ[X]}
    (h₁₂ : AffineEquivSol f₁ g₁ f₂ g₂) (h₂₃ : AffineEquivSol f₂ g₂ f₃ g₃) :
    AffineEquivSol f₁ g₁ f₃ g₃ := by
  rcases h₁₂ with ⟨u₁, v₁, hu₁, rfl, rfl⟩
  rcases h₂₃ with ⟨u₂, v₂, hu₂, rfl, rfl⟩
  exact ⟨u₂ * u₁, u₂ * v₁ + v₂, mul_ne_zero hu₂ hu₁,
    affineSub_comp u₁ v₁ u₂ v₂ f₃, affineSub_comp u₁ v₁ u₂ v₂ g₃⟩

theorem AffineEquivSol.isCubicCongSol_iff {f₁ g₁ f₂ g₂ : ℚ[X]}
    (h : AffineEquivSol f₁ g₁ f₂ g₂) :
    IsCubicCongSol f₁ g₁ ↔ IsCubicCongSol f₂ g₂ := by
  rcases h with ⟨u, v, hu, rfl, rfl⟩
  exact IsCubicCongSol.affineSub_iff u v hu

theorem AffineEquivSol.isQuarticCongSol_iff {f₁ g₁ f₂ g₂ : ℚ[X]}
    (h : AffineEquivSol f₁ g₁ f₂ g₂) :
    IsQuarticCongSol f₁ g₁ ↔ IsQuarticCongSol f₂ g₂ := by
  rcases h with ⟨u, v, hu, rfl, rfl⟩
  exact IsQuarticCongSol.affineSub_iff u v hu

/-! ## Depressed Form, Primitivity, and Power-Free Leading Coefficient -/

/-- A polynomial `f : ℚ[X]` is in depressed form if whenever `1 ≤ f.natDegree`, its
subleading coefficient `f.coeff (f.natDegree - 1)` vanishes. -/
def IsDepressed (f : ℚ[X]) : Prop :=
  1 ≤ f.natDegree → f.coeff (f.natDegree - 1) = 0

lemma isDepressed_iff (f : ℚ[X]) :
    IsDepressed f ↔ (1 ≤ f.natDegree → f.coeff (f.natDegree - 1) = 0) :=
  Iff.rfl

theorem isDepressed_of_natDegree_eq_zero {f : ℚ[X]} (hf : f.natDegree = 0) : IsDepressed f :=
  fun h => absurd (hf ▸ h) (by decide)

theorem isDepressed_X : IsDepressed (X : ℚ[X]) := by
  intro _
  simp

theorem isDepressed_C (c : ℚ) : IsDepressed (C c) :=
  isDepressed_of_natDegree_eq_zero (natDegree_C c)

private lemma hasseDeriv_sub_one_eval (f : ℚ[X]) (hf : 1 ≤ f.natDegree) (v : ℚ) :
    (hasseDeriv (f.natDegree - 1) f).eval v =
      f.coeff (f.natDegree - 1) + (f.natDegree : ℚ) * f.leadingCoeff * v := by
  set m := f.natDegree
  have hm_eq : (m - 1) + 1 = m := Nat.sub_add_cancel hf
  have hdeg : (hasseDeriv (m - 1) f).natDegree ≤ 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [hasseDeriv_coeff]
    have hgt : m < n + (m - 1) := by omega
    rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, mul_one, pow_one, hasseDeriv_coeff, zero_add, Nat.choose_self,
    Nat.cast_one, one_mul]
  have h1 : (1 + (m - 1)).choose (m - 1) = m := by
    rw [add_comm, hm_eq, Nat.choose_symm_of_eq_add hm_eq.symm, Nat.choose_one_right]
  rw [h1, add_comm 1 (m - 1), hm_eq]
  change f.coeff (m - 1) + (m : ℚ) * f.leadingCoeff * v =
    f.coeff (m - 1) + (m : ℚ) * f.leadingCoeff * v
  rfl

/-- Explicit affine shift `t ↦ t + v` placing `f` into depressed form, using
$v = -a_{m-1} / (m a_m)$. -/
theorem isDepressed_affineSub_one_shift (f : ℚ[X]) :
    IsDepressed
      (affineSub 1 (-f.coeff (f.natDegree - 1) / (f.natDegree * f.leadingCoeff)) f) := by
  intro hdeg
  have hf_deg : 1 ≤ f.natDegree := by
    simpa [affineSub_natDegree one_ne_zero] using hdeg
  set v : ℚ := -f.coeff (f.natDegree - 1) / ((f.natDegree : ℚ) * f.leadingCoeff)
  have hshift : affineSub 1 v f = taylor v f := by
    simp [affineSub_def, taylor_apply]
  rw [affineSub_natDegree one_ne_zero, hshift, taylor_coeff,
    hasseDeriv_sub_one_eval f hf_deg v]
  have hf_ne : f ≠ 0 := fun h0 => by simp [h0] at hf_deg
  have hm_ne : (f.natDegree : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl_ne : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf_ne
  dsimp [v]
  field_simp [hm_ne, hl_ne]
  ring

/-- Over `ℚ`, every polynomial can be translated into depressed form by a shift `t ↦ t + v`. -/
theorem exists_affine_shift_isDepressed (f : ℚ[X]) :
    ∃ v : ℚ, IsDepressed (affineSub 1 v f) :=
  ⟨-f.coeff (f.natDegree - 1) / (f.natDegree * f.leadingCoeff),
    isDepressed_affineSub_one_shift f⟩

/-- Scaling `t ↦ u * t` (`u ≠ 0`) preserves depressed form. -/
theorem IsDepressed.affineSub_scale {f : ℚ[X]} (u : ℚ) (hu : u ≠ 0) (hf : IsDepressed f) :
    IsDepressed (affineSub u 0 f) := by
  intro hdeg
  rw [affineSub_natDegree hu] at hdeg ⊢
  have hsub : affineSub u 0 f = f.comp (C u * X) := by simp [affineSub_def]
  rw [hsub]
  have hcoeff : ∀ (p : ℚ[X]) (k : ℕ), (p.comp (C u * X)).coeff k = p.coeff k * u ^ k := by
    intro p k
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [add_comp, hp, hq, add_mul]
    | monomial n a =>
      simp only [monomial_comp, coeff_monomial]
      rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial, coeff_monomial]
      rw [Finsupp.single_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; ring
      · simp
  rw [hcoeff, hf hdeg, zero_mul]

/-- A pair `(f, g)` of polynomials is primitive (condition (a) of non-triviality) if `f` and
`g` cannot be written as `f₁ ∘ h` and `g₁ ∘ h` for any polynomial `h` of degree `≥ 2`. -/
def IsPrimitivePair (f g : ℚ[X]) : Prop :=
  ¬ ∃ f₁ g₁ h : ℚ[X], 2 ≤ h.natDegree ∧ f = f₁.comp h ∧ g = g₁.comp h

lemma isPrimitivePair_iff (f g : ℚ[X]) :
    IsPrimitivePair f g ↔ ¬ ∃ f₁ g₁ h : ℚ[X], 2 ≤ h.natDegree ∧ f = f₁.comp h ∧ g = g₁.comp h :=
  Iff.rfl

theorem IsPrimitivePair.symm {f g : ℚ[X]} (h : IsPrimitivePair f g) : IsPrimitivePair g f := by
  rintro ⟨g₁, f₁, h₀, hh, hg, hf⟩
  exact h ⟨f₁, g₁, h₀, hh, hf, hg⟩

theorem isPrimitivePair_comm (f g : ℚ[X]) : IsPrimitivePair f g ↔ IsPrimitivePair g f :=
  ⟨IsPrimitivePair.symm, IsPrimitivePair.symm⟩

theorem isPrimitivePair_of_natDegree_eq_one_left {f g : ℚ[X]} (hf : f.natDegree = 1) :
    IsPrimitivePair f g := by
  rintro ⟨f₁, _, h, hh, hcomp, -⟩
  have hdeg : 1 = f₁.natDegree * h.natDegree := by
    rw [← hf, hcomp, natDegree_comp]
  have hle : h.natDegree ≤ 1 := by
    rcases Nat.eq_zero_or_pos f₁.natDegree with h0 | hpos
    · simp [h0] at hdeg
    · nlinarith
  omega

theorem isPrimitivePair_of_natDegree_eq_one_right {f g : ℚ[X]} (hg : g.natDegree = 1) :
    IsPrimitivePair f g :=
  (isPrimitivePair_of_natDegree_eq_one_left hg).symm

theorem isPrimitivePair_of_coprime_natDegree {f g : ℚ[X]}
    (hcop : Nat.Coprime f.natDegree g.natDegree) : IsPrimitivePair f g := by
  rintro ⟨f₁, g₁, h, hh, hf, hg⟩
  have hdf : h.natDegree ∣ f.natDegree := ⟨f₁.natDegree, by rw [hf, natDegree_comp, mul_comm]⟩
  have hdg : h.natDegree ∣ g.natDegree := ⟨g₁.natDegree, by rw [hg, natDegree_comp, mul_comm]⟩
  have h1 : h.natDegree ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdf hdg
  have hle : h.natDegree ≤ 1 := Nat.le_of_dvd Nat.one_pos h1
  omega

theorem IsPrimitivePair.affineSub {f g : ℚ[X]} (u v : ℚ) (hu : u ≠ 0)
    (h : IsPrimitivePair f g) :
    IsPrimitivePair (arxiv_2106_14558.affineSub u v f)
      (arxiv_2106_14558.affineSub u v g) := by
  rintro ⟨f₁, g₁, h₀, hh, hf, hg⟩
  have hcomp_f : f = f₁.comp (arxiv_2106_14558.affineSub u⁻¹ (-v / u) h₀) := by
    have := congrArg (arxiv_2106_14558.affineSub u⁻¹ (-v / u)) hf
    rw [affineSub_inv_cancel hu v f, affineSub_def, comp_assoc] at this
    exact this
  have hcomp_g : g = g₁.comp (arxiv_2106_14558.affineSub u⁻¹ (-v / u) h₀) := by
    have := congrArg (arxiv_2106_14558.affineSub u⁻¹ (-v / u)) hg
    rw [affineSub_inv_cancel hu v g, affineSub_def, comp_assoc] at this
    exact this
  have hh' : 2 ≤ (arxiv_2106_14558.affineSub u⁻¹ (-v / u) h₀).natDegree := by
    rwa [affineSub_natDegree (inv_ne_zero hu)]
  exact h ⟨f₁, g₁, arxiv_2106_14558.affineSub u⁻¹ (-v / u) h₀, hh', hcomp_f, hcomp_g⟩

theorem IsPrimitivePair.affineSub_iff {f g : ℚ[X]} (u v : ℚ) (hu : u ≠ 0) :
    IsPrimitivePair (arxiv_2106_14558.affineSub u v f)
      (arxiv_2106_14558.affineSub u v g) ↔ IsPrimitivePair f g := by
  refine ⟨fun h => ?_, IsPrimitivePair.affineSub u v hu⟩
  have h' := h.affineSub u⁻¹ (-v / u) (inv_ne_zero hu)
  rwa [affineSub_inv_cancel hu v f, affineSub_inv_cancel hu v g] at h'

theorem AffineEquivSol.isPrimitivePair_iff {f₁ g₁ f₂ g₂ : ℚ[X]}
    (h : AffineEquivSol f₁ g₁ f₂ g₂) :
    IsPrimitivePair f₁ g₁ ↔ IsPrimitivePair f₂ g₂ := by
  rcases h with ⟨u, v, hu, rfl, rfl⟩
  exact IsPrimitivePair.affineSub_iff u v hu

/-- Condition (b) of non-triviality: for every prime `p`, the $p$-adic valuation of the
leading coefficient of `f` satisfies $|\nu_p(a_m)| < m$, where $m = \deg f$. -/
def HasPowerFreeLeadingCoeff (f : ℚ[X]) : Prop :=
  ∀ p : ℕ, p.Prime → |padicValRat p f.leadingCoeff| < (f.natDegree : ℤ)

lemma hasPowerFreeLeadingCoeff_iff (f : ℚ[X]) :
    HasPowerFreeLeadingCoeff f ↔
      ∀ p : ℕ, p.Prime → |padicValRat p f.leadingCoeff| < (f.natDegree : ℤ) :=
  Iff.rfl

theorem HasPowerFreeLeadingCoeff.natDegree_pos {f : ℚ[X]} (h : HasPowerFreeLeadingCoeff f) :
    0 < f.natDegree := by
  have h2 := h 2 Nat.prime_two
  have hnonneg : (0 : ℤ) ≤ |padicValRat 2 f.leadingCoeff| := abs_nonneg _
  have hlt : (0 : ℤ) < (f.natDegree : ℤ) := lt_of_le_of_lt hnonneg h2
  exact Nat.cast_pos.mp hlt

theorem HasPowerFreeLeadingCoeff.ne_zero {f : ℚ[X]} (h : HasPowerFreeLeadingCoeff f) : f ≠ 0 :=
  ne_zero_of_natDegree_gt h.natDegree_pos

theorem hasPowerFreeLeadingCoeff_of_leadingCoeff_eq_one {f : ℚ[X]} (hdeg : 1 ≤ f.natDegree)
    (hl : f.leadingCoeff = 1) : HasPowerFreeLeadingCoeff f := by
  intro p _
  rw [hl, padicValRat.one, abs_zero]
  omega

theorem hasPowerFreeLeadingCoeff_of_leadingCoeff_eq_neg_one {f : ℚ[X]} (hdeg : 1 ≤ f.natDegree)
    (hl : f.leadingCoeff = -1) : HasPowerFreeLeadingCoeff f := by
  intro p _
  rw [hl, padicValRat.neg, padicValRat.one, abs_zero]
  omega

private lemma padicValRat_prod_prime_zpow (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime)
    (k : ℕ → ℤ) {p : ℕ} (hp : p.Prime) :
    padicValRat p (∏ q ∈ s, (q : ℚ) ^ k q) = if p ∈ s then k p else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_prime : a.Prime := hs a (Finset.mem_insert_self a s)
    have ha_ne : ((a : ℚ) ^ k a) ≠ 0 :=
      zpow_ne_zero _ (Nat.cast_ne_zero.mpr ha_prime.ne_zero)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hprod_ne : (∏ q ∈ s, (q : ℚ) ^ k q) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun q hq => ?_
      exact zpow_ne_zero _ (Nat.cast_ne_zero.mpr (hs_prime q hq).ne_zero)
    have : Fact p.Prime := ⟨hp⟩
    rw [Finset.prod_insert ha, padicValRat.mul ha_ne hprod_ne, ih hs_prime,
      padicValRat.zpow]
    by_cases hap : a = p
    · subst hap
      simp [padicValRat.self hp.one_lt, ha]
    · have hzero : padicValRat p (a : ℚ) = 0 := by
        rw [padicValRat.of_nat, Nat.cast_eq_zero]
        exact multiplicity_eq_zero_of_not_dvd fun hdvd =>
          hap ((Nat.Prime.dvd_iff_eq ha_prime hp.ne_one).mp hdvd)
      simp [hzero, Ne.symm hap]

/-- Every polynomial of degree `m ≥ 1` admits a non-zero rational scaling `t ↦ u * t`
whose leading coefficient satisfies the $m$-th-power-free condition `HasPowerFreeLeadingCoeff`. -/
theorem exists_affine_scale_hasPowerFreeLeadingCoeff (f : ℚ[X]) (hf : 1 ≤ f.natDegree) :
    ∃ u : ℚ, u ≠ 0 ∧ HasPowerFreeLeadingCoeff (affineSub u 0 f) := by
  classical
  set a : ℚ := f.leadingCoeff
  set m : ℕ := f.natDegree
  have hf_ne : f ≠ 0 := ne_zero_of_natDegree_gt hf
  have ha_ne : a ≠ 0 := leadingCoeff_ne_zero.mpr hf_ne
  set s : Finset ℕ := a.num.natAbs.primeFactors ∪ a.den.primeFactors
  set u : ℚ := ∏ q ∈ s, (q : ℚ) ^ (-(padicValRat q a / (m : ℤ)))
  have hs_prime : ∀ q ∈ s, q.Prime := by
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · exact Nat.prime_of_mem_primeFactors hq
    · exact Nat.prime_of_mem_primeFactors hq
  have hu_ne : u ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun q hq => ?_
    exact zpow_ne_zero _ (Nat.cast_ne_zero.mpr (hs_prime q hq).ne_zero)
  refine ⟨u, hu_ne, fun p hp => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [affineSub_natDegree hu_ne, affineSub_leadingCoeff hu_ne]
  change |padicValRat p (a * u ^ m)| < (m : ℤ)
  rw [padicValRat.mul ha_ne (pow_ne_zero m hu_ne), padicValRat.pow,
    padicValRat_prod_prime_zpow s hs_prime _ hp]
  by_cases hps : p ∈ s
  · simp only [hps, ite_true]
    set z : ℤ := padicValRat p a
    have hm_pos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hf
    have hmod : z + (m : ℤ) * -(z / (m : ℤ)) = z % (m : ℤ) := by
      have hdiv := Int.mul_ediv_add_emod z (m : ℤ)
      linarith
    rw [hmod, abs_of_nonneg (Int.emod_nonneg z hm_pos.ne')]
    exact Int.emod_lt_of_pos z hm_pos
  · simp only [hps, ite_false, mul_zero, add_zero]
    have hnot_num : ¬ p ∣ a.num.natAbs := by
      intro hdvd
      apply hps
      exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr
        ⟨hp, hdvd, Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr ha_ne)⟩)
    have hnot_den : ¬ p ∣ a.den := by
      intro hdvd
      apply hps
      exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hdvd, Rat.den_nz a⟩)
    have hz : padicValRat p a = 0 := by
      rw [padicValRat.multiplicity_sub_multiplicity]
      have hmn : multiplicity (p : ℤ) a.num = 0 := by
        apply multiplicity_eq_zero_of_not_dvd
        intro hdvd
        exact hnot_num (Int.natCast_dvd.mp hdvd)
      have hmd : multiplicity p a.den = 0 := multiplicity_eq_zero_of_not_dvd hnot_den
      simp [hmn, hmd]
    rw [hz, abs_zero]
    exact Nat.cast_pos.mpr hf

/-- A pair `(f, g)` is a non-trivial cubic congruence solution if it solves the cubic
congruence, `f` is depressed, `(f, g)` is primitive, and `f` has power-free leading
coefficient. -/
def IsNonTrivialCubicSol (f g : ℚ[X]) : Prop :=
  IsCubicCongSol f g ∧ IsDepressed f ∧ IsPrimitivePair f g ∧ HasPowerFreeLeadingCoeff f

lemma isNonTrivialCubicSol_iff (f g : ℚ[X]) :
    IsNonTrivialCubicSol f g ↔
      IsCubicCongSol f g ∧ IsDepressed f ∧ IsPrimitivePair f g ∧ HasPowerFreeLeadingCoeff f :=
  Iff.rfl

lemma IsNonTrivialCubicSol.isCubicCongSol {f g : ℚ[X]} (h : IsNonTrivialCubicSol f g) :
    IsCubicCongSol f g := h.1

lemma IsNonTrivialCubicSol.isDepressed {f g : ℚ[X]} (h : IsNonTrivialCubicSol f g) :
    IsDepressed f := h.2.1

lemma IsNonTrivialCubicSol.isPrimitivePair {f g : ℚ[X]} (h : IsNonTrivialCubicSol f g) :
    IsPrimitivePair f g := h.2.2.1

lemma IsNonTrivialCubicSol.hasPowerFreeLeadingCoeff {f g : ℚ[X]}
    (h : IsNonTrivialCubicSol f g) : HasPowerFreeLeadingCoeff f := h.2.2.2

lemma IsNonTrivialCubicSol.natDegree_left_pos {f g : ℚ[X]} (h : IsNonTrivialCubicSol f g) :
    0 < f.natDegree :=
  h.hasPowerFreeLeadingCoeff.natDegree_pos

/-- A pair `(f, g)` is a non-trivial quartic congruence solution if it solves the quartic
congruence, `f` is depressed, `(f, g)` is primitive, and `f` has power-free leading
coefficient. -/
def IsNonTrivialQuarticSol (f g : ℚ[X]) : Prop :=
  IsQuarticCongSol f g ∧ IsDepressed f ∧ IsPrimitivePair f g ∧ HasPowerFreeLeadingCoeff f

lemma isNonTrivialQuarticSol_iff (f g : ℚ[X]) :
    IsNonTrivialQuarticSol f g ↔
      IsQuarticCongSol f g ∧ IsDepressed f ∧ IsPrimitivePair f g ∧ HasPowerFreeLeadingCoeff f :=
  Iff.rfl

lemma IsNonTrivialQuarticSol.isQuarticCongSol {f g : ℚ[X]} (h : IsNonTrivialQuarticSol f g) :
    IsQuarticCongSol f g := h.1

lemma IsNonTrivialQuarticSol.isDepressed {f g : ℚ[X]} (h : IsNonTrivialQuarticSol f g) :
    IsDepressed f := h.2.1

lemma IsNonTrivialQuarticSol.isPrimitivePair {f g : ℚ[X]} (h : IsNonTrivialQuarticSol f g) :
    IsPrimitivePair f g := h.2.2.1

lemma IsNonTrivialQuarticSol.hasPowerFreeLeadingCoeff {f g : ℚ[X]}
    (h : IsNonTrivialQuarticSol f g) : HasPowerFreeLeadingCoeff f := h.2.2.2

lemma IsNonTrivialQuarticSol.natDegree_left_pos {f g : ℚ[X]} (h : IsNonTrivialQuarticSol f g) :
    0 < f.natDegree :=
  h.hasPowerFreeLeadingCoeff.natDegree_pos

/-- Any primitive cubic congruence solution `(f, g)` with `1 ≤ f.natDegree` is affine
equivalent to a non-trivial cubic congruence solution `(f', g')`. -/
theorem exists_affineEquiv_isNonTrivialCubicSol {f g : ℚ[X]} (hsol : IsCubicCongSol f g)
    (hprim : IsPrimitivePair f g) (hf : 1 ≤ f.natDegree) :
    ∃ f' g' : ℚ[X], AffineEquivSol f' g' f g ∧ IsNonTrivialCubicSol f' g' := by
  obtain ⟨v, hv⟩ := exists_affine_shift_isDepressed f
  set f₁ := affineSub 1 v f
  set g₁ := affineSub 1 v g
  have hf₁_deg : 1 ≤ f₁.natDegree := by simpa [f₁, affineSub_natDegree one_ne_zero] using hf
  obtain ⟨u, hu, hpf⟩ := exists_affine_scale_hasPowerFreeLeadingCoeff f₁ hf₁_deg
  refine ⟨affineSub u 0 f₁, affineSub u 0 g₁, ?_, ?_, hv.affineSub_scale u hu, ?_, hpf⟩
  · exact AffineEquivSol.trans ⟨u, 0, hu, rfl, rfl⟩ ⟨1, v, one_ne_zero, rfl, rfl⟩
  · exact (hsol.affineSub 1 v one_ne_zero).affineSub u 0 hu
  · exact (hprim.affineSub 1 v one_ne_zero).affineSub u 0 hu

/-- Any primitive quartic congruence solution `(f, g)` with `1 ≤ f.natDegree` is affine
equivalent to a non-trivial quartic congruence solution `(f', g')`. -/
theorem exists_affineEquiv_isNonTrivialQuarticSol {f g : ℚ[X]} (hsol : IsQuarticCongSol f g)
    (hprim : IsPrimitivePair f g) (hf : 1 ≤ f.natDegree) :
    ∃ f' g' : ℚ[X], AffineEquivSol f' g' f g ∧ IsNonTrivialQuarticSol f' g' := by
  obtain ⟨v, hv⟩ := exists_affine_shift_isDepressed f
  set f₁ := affineSub 1 v f
  set g₁ := affineSub 1 v g
  have hf₁_deg : 1 ≤ f₁.natDegree := by simpa [f₁, affineSub_natDegree one_ne_zero] using hf
  obtain ⟨u, hu, hpf⟩ := exists_affine_scale_hasPowerFreeLeadingCoeff f₁ hf₁_deg
  refine ⟨affineSub u 0 f₁, affineSub u 0 g₁, ?_, ?_, hv.affineSub_scale u hu, ?_, hpf⟩
  · exact AffineEquivSol.trans ⟨u, 0, hu, rfl, rfl⟩ ⟨1, v, one_ne_zero, rfl, rfl⟩
  · exact (hsol.affineSub 1 v one_ne_zero).affineSub u 0 hu
  · exact (hprim.affineSub 1 v one_ne_zero).affineSub u 0 hu

/-! ## Degree Bounds and the Even-Degree Lemma -/

/-- For a cubic congruence solution `(f, g)` with `1 ≤ f.natDegree`, we have
`g.natDegree ≤ 3 * f.natDegree`. -/
theorem IsCubicCongSol.natDegree_le_three_mul {f g : ℚ[X]} (h : IsCubicCongSol f g)
    (hf : 1 ≤ f.natDegree) : g.natDegree ≤ 3 * f.natDegree := by
  have hlt : (1 : ℚ[X]).natDegree < (f ^ 3).natDegree := by
    rw [natDegree_one, natDegree_pow]
    omega
  have hdeg : (f ^ 3 + 1).natDegree = 3 * f.natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_pow]
  have hne : f ^ 3 + 1 ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  exact (natDegree_le_of_dvd h.dvd_left_cube_add_one hne).trans_eq hdeg

theorem IsCubicCongSol.natDegree_left_le_three_mul {f g : ℚ[X]} (h : IsCubicCongSol f g)
    (hg : 1 ≤ g.natDegree) : f.natDegree ≤ 3 * g.natDegree :=
  h.symm.natDegree_le_three_mul hg

/-- For every quartic congruence solution `(f, g)`, we have `g.natDegree ≤ 4 * f.natDegree`
(unconditionally, since `f ^ 4 + 4 ≠ 0`). -/
theorem IsQuarticCongSol.natDegree_le_four_mul {f g : ℚ[X]} (h : IsQuarticCongSol f g) :
    g.natDegree ≤ 4 * f.natDegree := by
  have hne : f ^ 4 + 4 ≠ 0 := by
    intro h0
    have hev := congrArg (eval 0) h0
    simp only [eval_add, eval_pow, eval_ofNat, eval_zero] at hev
    have hnonneg : (0 : ℚ) ≤ (f.eval 0) ^ 4 := by
      have : (f.eval 0) ^ 4 = ((f.eval 0) ^ 2) ^ 2 := by ring
      rw [this]
      exact sq_nonneg _
    linarith
  have hle : g.natDegree ≤ (f ^ 4 + 4).natDegree :=
    natDegree_le_of_dvd h.dvd_quartic_add_four hne
  have hmax : (f ^ 4 + 4).natDegree ≤ 4 * f.natDegree := by
    refine (natDegree_add_le _ _).trans ?_
    rw [natDegree_pow, C_four, natDegree_C]
    simp
  exact hle.trans hmax

/-- For a quartic congruence solution `(f, g)` with `1 ≤ g.natDegree`, we have
`f.natDegree ≤ 2 * g.natDegree`. -/
theorem IsQuarticCongSol.natDegree_le_two_mul {f g : ℚ[X]} (h : IsQuarticCongSol f g)
    (hg : 1 ≤ g.natDegree) : f.natDegree ≤ 2 * g.natDegree := by
  have hfour_ne : (4 : ℚ) ≠ 0 := by norm_num
  have h4g : (4 * g ^ 2).natDegree = 2 * g.natDegree := by
    rw [C_four, natDegree_C_mul hfour_ne, natDegree_pow]
  have h4deg : (4 : ℚ[X]).natDegree = 0 := by
    rw [C_four, natDegree_C]
  have hlt : (4 : ℚ[X]).natDegree < (4 * g ^ 2).natDegree := by
    rw [h4deg, h4g]
    omega
  have hdeg : (4 - 4 * g ^ 2).natDegree = 2 * g.natDegree := by
    rw [natDegree_sub_eq_right_of_natDegree_lt hlt, h4g]
  have hne : 4 - 4 * g ^ 2 ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  exact (natDegree_le_of_dvd h.dvd_four_sub_four_sq hne).trans_eq hdeg

theorem IsQuarticCongSol.one_le_natDegree_left {f g : ℚ[X]} (h : IsQuarticCongSol f g)
    (hg : 1 ≤ g.natDegree) : 1 ≤ f.natDegree := by
  have := h.natDegree_le_four_mul
  omega

/-- Every rational polynomial divisor `g` of `f ^ 4 + 4` has even degree, since `f ^ 4 + 4`
has no real roots. -/
theorem even_natDegree_of_dvd_quarticAddFour (f g : ℚ[X]) (hg : g ∣ f ^ 4 + 4) :
    Even g.natDegree := by
  by_contra hnot
  have hodd : Odd g.natDegree := Nat.not_even_iff_odd.mp hnot
  let φ : ℚ →+* ℝ := algebraMap ℚ ℝ
  have hoddR : Odd (g.map φ).natDegree := by
    rwa [natDegree_map_eq_of_injective φ.injective]
  obtain ⟨x, hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hoddR
  have hx0 : (g.map φ).eval x = 0 := hx
  have hdvdR : g.map φ ∣ (f.map φ) ^ 4 + 4 := by
    simpa [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_ofNat] using
      Polynomial.map_dvd φ hg
  rcases hdvdR with ⟨q, hq⟩
  have hev := congrArg (eval x) hq
  simp only [eval_add, eval_pow, eval_ofNat, eval_mul, hx0, zero_mul] at hev
  have hpos : 0 < ((f.map φ).eval x) ^ 4 + 4 := by positivity
  linarith

theorem IsQuarticCongSol.even_natDegree_right {f g : ℚ[X]} (h : IsQuarticCongSol f g) :
    Even g.natDegree :=
  even_natDegree_of_dvd_quarticAddFour f g h.dvd_quartic_add_four

/-! ## Parametric Cyclic Cubic and Quartic Polynomials -/

/-- Shanks' one-parameter family of cyclic cubic polynomials
$h_n(X) = X^3 + (n + 3)X^2 + nX - 1$. -/
@[expose] noncomputable def shanksCubicPoly (n : ℚ) : ℚ[X] :=
  X ^ 3 + C (n + 3) * X ^ 2 + C n * X - 1

lemma shanksCubicPoly_def (n : ℚ) :
    shanksCubicPoly n = X ^ 3 + C (n + 3) * X ^ 2 + C n * X - 1 :=
  rfl

/-- Balady's one-parameter family of cyclic cubic polynomials associated with a polynomial pair
`(f, g)`:
$P_{f,g}(X) = X^3 + a(n)X^2 + \lambda(n)X - 1$, where
$a(n) = 3(f(n)^2 + g(n)^2 - f(n)g(n)) - \lambda(n)(f(n) + g(n))$ and
$\lambda = (f^3 + g^3 + 1)/(fg)$. -/
@[expose] noncomputable def baladyCubicPoly (f g : ℚ[X]) (n : ℚ) : ℚ[X] :=
  let lam := (cubicLambda f g).eval n
  let fn := f.eval n
  let gn := g.eval n
  let a := 3 * (fn ^ 2 + gn ^ 2 - fn * gn) - lam * (fn + gn)
  X ^ 3 + C a * X ^ 2 + C lam * X - 1

lemma baladyCubicPoly_def (f g : ℚ[X]) (n : ℚ) :
    baladyCubicPoly f g n =
      X ^ 3 +
        C (3 * (f.eval n ^ 2 + g.eval n ^ 2 - f.eval n * g.eval n) -
          (cubicLambda f g).eval n * (f.eval n + g.eval n)) * X ^ 2 +
        C ((cubicLambda f g).eval n) * X - 1 :=
  rfl

/-- Balady and Washington's parametric quartic polynomial
$X^4 + (2s^3 + Ls^2 - 4ps + 2Lp)X^3 - (3s^2 + 3Ls - 6p)X^2 + 2LX + 1$. -/
@[expose] noncomputable def baladyWashingtonPoly (s p L : ℚ) : ℚ[X] :=
  X ^ 4 + C (2 * s ^ 3 + L * s ^ 2 - 4 * p * s + 2 * L * p) * X ^ 3 -
    C (3 * s ^ 2 + 3 * L * s - 6 * p) * X ^ 2 + C (2 * L) * X + 1

lemma baladyWashingtonPoly_def (s p L : ℚ) :
    baladyWashingtonPoly s p L =
      X ^ 4 + C (2 * s ^ 3 + L * s ^ 2 - 4 * p * s + 2 * L * p) * X ^ 3 -
        C (3 * s ^ 2 + 3 * L * s - 6 * p) * X ^ 2 + C (2 * L) * X + 1 :=
  rfl

/-! ## Non-Vacuity Witnesses -/

/-- Canonical non-trivial cubic congruence solution `(t, -t - 1)`. -/
theorem isNonTrivialCubicSol_X_neg_X_sub_one : IsNonTrivialCubicSol X (-X - 1) := by
  refine ⟨⟨X_ne_zero, ?_, ?_⟩, isDepressed_X,
    isPrimitivePair_of_natDegree_eq_one_left natDegree_X,
    hasPowerFreeLeadingCoeff_of_leadingCoeff_eq_one (by simp) leadingCoeff_X⟩
  · intro h0
    have hev := congrArg (eval 0) h0
    norm_num at hev
  · refine ⟨3, ?_⟩
    ring

/-- Canonical non-trivial quartic congruence solution `(t, (t^2 + 2t + 2)/2)`. -/
theorem isNonTrivialQuarticSol_X_half_quad :
    IsNonTrivialQuarticSol X (C (1 / 2 : ℚ) * (X ^ 2 + 2 * X + 2)) := by
  refine ⟨⟨X_ne_zero, ?_, ?_⟩, isDepressed_X,
    isPrimitivePair_of_natDegree_eq_one_left natDegree_X,
    hasPowerFreeLeadingCoeff_of_leadingCoeff_eq_one (by simp) leadingCoeff_X⟩
  · intro h0
    have hev := congrArg (eval 0) h0
    norm_num at hev
  · refine ⟨-8, ?_⟩
    have h1 : (4 : ℚ[X]) * (C (1 / 2 : ℚ)) ^ 2 = 1 := by
      rw [C_four, ← C_pow, ← C_mul]
      norm_num
    have h2 : (-8 : ℚ[X]) * C (1 / 2 : ℚ) = -4 := by
      rw [show (-8 : ℚ[X]) = -(C (8 : ℚ)) by rw [C_ofNat], neg_mul, ← C_mul,
        show (8 : ℚ) * (1 / 2 : ℚ) = 4 by norm_num, C_ofNat]
    calc
      X ^ 4 - 4 * (C (1 / 2 : ℚ) * (X ^ 2 + 2 * X + 2)) ^ 2 + 4
          = X ^ 4 - (4 * (C (1 / 2 : ℚ)) ^ 2) * (X ^ 2 + 2 * X + 2) ^ 2 + 4 := by ring
      _ = X ^ 4 - (X ^ 2 + 2 * X + 2) ^ 2 + 4 := by rw [h1, one_mul]
      _ = (-4 : ℚ[X]) * X * (X ^ 2 + 2 * X + 2) := by ring
      _ = ((-8 : ℚ[X]) * C (1 / 2 : ℚ)) * X * (X ^ 2 + 2 * X + 2) := by rw [h2]
      _ = X * (C (1 / 2 : ℚ) * (X ^ 2 + 2 * X + 2)) * (-8) := by ring

end Papers.arxiv_2106_14558
