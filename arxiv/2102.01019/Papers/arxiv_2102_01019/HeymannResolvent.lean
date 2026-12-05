module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Leonardo Solanilla, Erick S. Barreto, and
Viviana Morales, "A Brief Account of Klein's Icosahedral Extensions", arXiv:2102.01019 (v1),
https://arxiv.org/abs/2102.01019. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Heymann's Resolvents for the Principal Quintic

This module develops the algebraic theory of Heymann's resolvents for the principal quintic
$y^5 + 5 \alpha y^2 + 5 \beta y + \gamma = 0$ from Section 3 of Leonardo Solanilla, Erick S.
Barreto, and Viviana Morales, *"A Brief Account of Klein's Icosahedral Extensions"*,
`arXiv:2102.01019v1` (`https://arxiv.org/abs/2102.01019`).

## Main declarations

* `principalQuintic`, `principalQuinticDiscrCore`, `principalQuinticDiscr`,
  `discr_principalQuintic`: the principal quintic $X^5 + 5 \alpha X^2 + 5 \beta X + \gamma$ and its
  exact `Polynomial.discr` formula over any commutative ring.
* `heymannSymmetricTransform`, `eval_heymannSymmetricTransform_of_mul_eq_add`,
  `coeff_four_and_three_heymannSymmetricTransform_eq_zero_iff`: the transformed quintic under
  $y z = y + z$ and the vanishing criterion $\alpha = \gamma / 3$, $\beta = -\gamma / 2$.
* `heymannEtaPoly`, `sub_one_pow_five_mul_eval_heymannEtaPoly`, `heymann_eta_pow_four_mul`,
  `separable_heymannEtaPoly_iff`, `separable_heymannEtaPoly`: Heymann's $\eta$-resolvent polynomial
  $h X^5 - 10 X^2 + 15 X - 6$, symmetric root transfer, degree reduction, and separability.
* `heymannM`, `heymannN`, `heymannP`, `heymannQ`, `heymannR`,
  `mul_eval_principalQuintic_eq_heymann_resolvent`: Heymann's simultaneous resolvent coefficients
  and evaluation identity over any commutative ring.
* `heymannAlpha`, `heymannBeta`, `heymannGamma`, `heymann_linear_rel`, `heymann_quadratic_rel`,
  `heymann_quadratic_discr`, `heymann_product_rel`: the forward parameter map
  $(p, q, h_1, h_2) \mapsto (\alpha, \beta, \gamma)$ and its algebraic syzygies.
* `heymannH1OfRS`, `heymannH2OfRS`, `heymannKappa`, `heymannJ`,
  `heymannH1OfRS_add_heymannH2OfRS`, `heymannKappa_sq_mul`, `heymann_converse_recovery`: the
  converse parameterization from $(\alpha, \beta, \gamma)$ via $(r, s)$ and the icosahedral
  parameter $J$.
* `eval_two_mul_s_of_heymannJ_eq_one`, `exists_heymann_valid_root`, `prod_X_sub_C_heymann_roots`:
  reducibility at $J = 1$, existence of a valid root $r \in F$ for irreducible principal quintics
  with square discriminant core, and five-root factorization.

## Source correspondence

* Section 1, equation `\label{pri_qui}` (`main.tex`, lines 52–54) and Section 3 (`main.tex`,
  lines 216–218): `principalQuintic`, `principalQuinticDiscrCore`, `principalQuinticDiscr`,
  `discr_principalQuintic`.
* Section 3, *Heymann's resolvents*, equation `\label{hey_eta}` (`main.tex`, lines 220–232):
  `heymannSymmetricTransform`, `eval_heymannSymmetricTransform_of_mul_eq_add`,
  `coeff_four_and_three_heymannSymmetricTransform_eq_zero_iff`, `heymannEtaPoly`,
  `C_mul_principalQuintic_eq_heymannEtaPoly`, `C_mul_heymannSymmetricTransform_eq_heymannEtaPoly`,
  `heymann_eta_pow_four_mul`, `separable_heymannEtaPoly`.
* Section 3, *The first form of the solution*, equations `\label{fir_sol}`, `\label{abg_pqh}`,
  `\label{hhf_pqa}`, `\label{rsh_abg}`, `\label{qua_equ}`, `\label{pro_hhh}` (`main.tex`,
  lines 234–272): `heymannM`, `heymannN`, `heymannP`, `heymannQ`, `heymannR`,
  `mul_eval_principalQuintic_eq_heymann_resolvent`, `heymannAlpha`, `heymannBeta`, `heymannGamma`,
  `heymann_h1_eq_div`, `heymann_h2_eq_div`, `heymann_linear_rel`, `heymann_quadratic_rel`,
  `heymann_quadratic_discr`, `heymann_product_rel`, `heymann_product_eq_div`.
* Section 3, *Eulerian resolvents and icosahedral invariants forms*, equations `\label{R}` and
  `\label{dif_hhi}` (`main.tex`, lines 299–310): `heymannH1OfRS`, `heymannH2OfRS`,
  `heymannKappa`, `heymannJ`, `heymannH1OfRS_sub_heymannH2OfRS`, `heymann_denom_prod_eq`,
  `heymannH1OfRS_add_heymannH2OfRS`, `heymannH1OfRS_mul_heymannH2OfRS`, `heymannKappa_sq_mul`,
  `heymann_converse_recovery`, `exists_heymann_valid_root`, `prod_X_sub_C_heymann_roots`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_01019

open Finset Polynomial

/-! ### 1. The Principal Quintic and Its Discriminant -/

section PrincipalQuintic

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The monic principal quintic polynomial $X^5 + 5 \alpha X^2 + 5 \beta X + \gamma$ over $R$. -/
noncomputable def principalQuintic (α β γ : R) : R[X] :=
  X ^ 5 + C (5 * α) * X ^ 2 + C (5 * β) * X + C γ

theorem principalQuintic_def (α β γ : R) :
    principalQuintic α β γ = X ^ 5 + C (5 * α) * X ^ 2 + C (5 * β) * X + C γ := rfl

@[simp, grind =] theorem eval_principalQuintic (α β γ y : R) :
    (principalQuintic α β γ).eval y = y ^ 5 + 5 * α * y ^ 2 + 5 * β * y + γ := by
  simp [principalQuintic]

@[simp, grind =] theorem aeval_principalQuintic {A : Type*} [CommRing A] [Algebra R A]
    (α β γ : R) (y : A) :
    aeval y (principalQuintic α β γ) =
      y ^ 5 + 5 * algebraMap R A α * y ^ 2 + 5 * algebraMap R A β * y + algebraMap R A γ := by
  simp [principalQuintic, map_ofNat]

@[simp] theorem map_principalQuintic (φ : R →+* S) (α β γ : R) :
    (principalQuintic α β γ).map φ = principalQuintic (φ α) (φ β) (φ γ) := by
  simp [principalQuintic, map_ofNat]

@[simp, grind =] theorem coeff_principalQuintic_zero (α β γ : R) :
    (principalQuintic α β γ).coeff 0 = γ := by simp [principalQuintic, mul_assoc]
@[simp, grind =] theorem coeff_principalQuintic_one (α β γ : R) :
    (principalQuintic α β γ).coeff 1 = 5 * β := by simp [principalQuintic, mul_assoc]
@[simp, grind =] theorem coeff_principalQuintic_two (α β γ : R) :
    (principalQuintic α β γ).coeff 2 = 5 * α := by simp [principalQuintic, mul_assoc]
@[simp, grind =] theorem coeff_principalQuintic_three (α β γ : R) :
    (principalQuintic α β γ).coeff 3 = 0 := by simp [principalQuintic, mul_assoc]
@[simp, grind =] theorem coeff_principalQuintic_four (α β γ : R) :
    (principalQuintic α β γ).coeff 4 = 0 := by simp [principalQuintic, mul_assoc]
@[simp, grind =] theorem coeff_principalQuintic_five (α β γ : R) :
    (principalQuintic α β γ).coeff 5 = 1 := by simp [principalQuintic, mul_assoc]

/-- All coefficients of `Polynomial.principalQuintic` in degree strictly above $5$ vanish. -/
theorem coeff_principalQuintic_of_gt {n : ℕ} (hn : 5 < n) (α β γ : R) :
    (principalQuintic α β γ).coeff n = 0 := by
  simp only [principalQuintic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  grind [mul_zero, add_zero]

/-- `principalQuintic` is monic over every commutative ring. -/
theorem monic_principalQuintic (α β γ : R) : (principalQuintic α β γ).Monic := by
  nontriviality R
  have hdeg : (C (5 * α) * X ^ 2 + C (5 * β) * X + C γ : R[X]).degree < 5 := by compute_degree!
  simpa only [principalQuintic, add_assoc] using monic_X_pow_add hdeg

/-- Over any nontrivial commutative ring, `principalQuintic` has natural degree $5$. -/
@[simp] theorem natDegree_principalQuintic [Nontrivial R] (α β γ : R) :
    (principalQuintic α β γ).natDegree = 5 := by rw [principalQuintic]; compute_degree!

/-- The formal derivative of `principalQuintic` factors as
$5 (X^4 + 2 \alpha X + \beta)$. -/
theorem derivative_principalQuintic (α β γ : R) :
    (principalQuintic α β γ).derivative = C 5 * (X ^ 4 + C (2 * α) * X + C β) := by
  simp only [principalQuintic, derivative_add, derivative_X_pow, derivative_C_mul, derivative_C,
    derivative_X]
  simp only [C_mul, C_ofNat, map_natCast]
  ring

/-- The unscaled discriminant core
$108 \alpha^5 \gamma - 135 \alpha^4 \beta^2 + 90 \alpha^2 \beta \gamma^2 -
320 \alpha \beta^3 \gamma + 256 \beta^5 + \gamma^4$ of the principal quintic. -/
def principalQuinticDiscrCore (α β γ : R) : R :=
  108 * α ^ 5 * γ - 135 * α ^ 4 * β ^ 2 + 90 * α ^ 2 * β * γ ^ 2 -
    320 * α * β ^ 3 * γ + 256 * β ^ 5 + γ ^ 4

theorem principalQuinticDiscrCore_def (α β γ : R) :
    principalQuinticDiscrCore α β γ =
      108 * α ^ 5 * γ - 135 * α ^ 4 * β ^ 2 + 90 * α ^ 2 * β * γ ^ 2 -
        320 * α * β ^ 3 * γ + 256 * β ^ 5 + γ ^ 4 := rfl

@[simp] theorem map_principalQuinticDiscrCore (φ : R →+* S) (α β γ : R) :
    φ (principalQuinticDiscrCore α β γ) = principalQuinticDiscrCore (φ α) (φ β) (φ γ) := by
  simp [principalQuinticDiscrCore, map_ofNat]

/-- The discriminant $3125 \cdot \Delta_0(\alpha, \beta, \gamma)$ of the principal quintic. -/
def principalQuinticDiscr (α β γ : R) : R := 3125 * principalQuinticDiscrCore α β γ

theorem principalQuinticDiscr_def (α β γ : R) :
    principalQuinticDiscr α β γ = 3125 * principalQuinticDiscrCore α β γ := rfl

@[simp] theorem map_principalQuinticDiscr (φ : R →+* S) (α β γ : R) :
    φ (principalQuinticDiscr α β γ) = principalQuinticDiscr (φ α) (φ β) (φ γ) := by
  simp [principalQuinticDiscr, map_ofNat]

private theorem discr_principalQuintic_universal :
    let a : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
    let b : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
    let c : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
    (principalQuintic a b c).discr = principalQuinticDiscr a b c := by
  intro a b c
  set f : (MvPolynomial (Fin 3) ℤ)[X] := principalQuintic a b c
  set h : (MvPolynomial (Fin 3) ℤ)[X] := X ^ 4 + C (2 * a) * X + C b
  have hh_deg : h.natDegree = 4 := by dsimp [h]; compute_degree!
  have hh_c4 : h.coeff 4 = 1 := by simp [h, mul_assoc]
  set u : MvPolynomial (Fin 3) ℤ := 3 * a
  set v : MvPolynomial (Fin 3) ℤ := 4 * b
  have hu : u ≠ 0 := fun hu0 ↦ by
    have hev := congr_arg (MvPolynomial.eval ![1, 0, 0]) hu0; simp [u, a] at hev
  set r₁ : (MvPolynomial (Fin 3) ℤ)[X] := C u * X ^ 2 + C v * X + C c
  have hr₁_deg : r₁.natDegree ≤ 2 := by dsimp [r₁]; compute_degree!
  have hr₁_c2 : r₁.coeff 2 = u := by simp [r₁]
  have hf_decomp : f = r₁ + h * X := by
    simp only [f, principalQuintic, r₁, h, u, v, map_mul, map_ofNat]; ring
  set A₁ : MvPolynomial (Fin 3) ℤ := 2 * a * u ^ 3 - (v ^ 3 - 2 * u * v * c)
  set A₀ : MvPolynomial (Fin 3) ℤ := b * u ^ 3 - c * (v ^ 2 - u * c)
  have hA₁ : A₁ ≠ 0 := fun h0 ↦ by
    have hev := congr_arg (MvPolynomial.eval ![1, 0, 0]) h0; simp [A₁, u, v, a, b, c] at hev
  set r₂ : (MvPolynomial (Fin 3) ℤ)[X] := C A₁ * X + C A₀
  set q₁ : (MvPolynomial (Fin 3) ℤ)[X] :=
    C (u ^ 2) * X ^ 2 - C (u * v) * X + C (v ^ 2 - u * c)
  have hr₂_deg : r₂.natDegree ≤ 1 := by dsimp [r₂]; compute_degree!
  have hq₁_deg : q₁.natDegree ≤ 2 := by dsimp [q₁]; compute_degree!
  have hh_decomp : C (u ^ 3) * h = r₂ + r₁ * q₁ := by
    simp only [h, r₂, r₁, q₁, A₁, A₀, C_sub, C_mul, C_pow, map_ofNat]; ring
  set rem : MvPolynomial (Fin 3) ℤ := u * A₀ ^ 2 - v * A₁ * A₀ + c * A₁ ^ 2
  set q₂ : (MvPolynomial (Fin 3) ℤ)[X] := C (u * A₁) * X + C (v * A₁ - u * A₀)
  have hq₂_deg : q₂.natDegree ≤ 1 := by dsimp [q₂]; compute_degree!
  have hr₁_decomp : C (A₁ ^ 2) * r₁ = C rem + r₂ * q₂ := by
    simp only [r₁, r₂, q₂, rem, C_add, C_sub, C_mul, C_pow]; ring
  have hres12 : r₁.resultant r₂ 2 1 = rem := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hA₁)
    calc A₁ ^ 2 * r₁.resultant r₂ 2 1
        = (C (A₁ ^ 2) * r₁).resultant r₂ 2 1 := by rw [resultant_C_mul_left, pow_one]
      _ = (C rem).resultant r₂ 2 1 := by
            rw [hr₁_decomp, resultant_add_mul_left _ _ _ _ _ (by omega) hr₂_deg]
      _ = A₁ ^ 2 * rem := by rw [resultant_C_left, show r₂.coeff 1 = A₁ by simp [r₂]]; ring
  have hres_h_r1 : h.resultant r₁ 4 2 = principalQuinticDiscrCore a b c := by
    apply mul_left_cancel₀ (pow_ne_zero 6 hu)
    calc u ^ 6 * h.resultant r₁ 4 2
        = (C (u ^ 3) * h).resultant r₁ 4 2 := by rw [resultant_C_mul_left]; ring
      _ = r₂.resultant r₁ (1 + 3) 2 := by
            rw [hh_decomp, resultant_add_mul_left _ _ _ _ _ (by omega) hr₁_deg]
      _ = u ^ 3 * r₁.resultant r₂ 2 1 := by
            rw [resultant_add_left_deg _ _ _ _ _ hr₂_deg, hr₁_c2, resultant_comm]; ring
      _ = u ^ 6 * principalQuinticDiscrCore a b c := by
            rw [hres12]; simp only [rem, A₁, A₀, u, v, principalQuinticDiscrCore]; ring
  have hdisc := (monic_principalQuintic a b c).resultant_deriv
  rw [natDegree_principalQuintic a b c,
    show (-1 : MvPolynomial (Fin 3) ℤ) ^ (5 * (5 - 1) / 2) = 1 by norm_num, one_mul] at hdisc
  change f.resultant f.derivative 5 (5 - 1) = f.discr at hdisc
  rw [← hdisc, show (5 - 1 : ℕ) = 4 from rfl, show f.derivative = C 5 * h from
      derivative_principalQuintic a b c, resultant_C_mul_right, hf_decomp,
    resultant_add_mul_left _ _ _ _ _ (by rw [natDegree_X]) hh_deg.le,
    show (5 : ℕ) = 2 + 3 from rfl, resultant_add_left_deg _ _ _ _ _ hr₁_deg, hh_c4,
    resultant_comm, hres_h_r1, principalQuinticDiscr]
  ring

/-- Over any commutative ring $R$, `Polynomial.discr` of `principalQuintic α β γ` equals
`principalQuinticDiscr α β γ`. -/
theorem discr_principalQuintic (α β γ : R) :
    (principalQuintic α β γ).discr = principalQuinticDiscr α β γ := by
  let φ : MvPolynomial (Fin 3) ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![α, β, γ]
  let a : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
  let b : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
  let c : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
  have hmap : (principalQuintic a b c).map φ = principalQuintic α β γ := by
    simp [map_principalQuintic, φ, a, b, c]
  rw [← hmap, (monic_principalQuintic a b c).discr_map φ, discr_principalQuintic_universal,
    map_principalQuinticDiscr]
  simp [φ]

/-- Over a characteristic-zero field, `principalQuintic α β γ` is separable iff its discriminant
core is nonzero. -/
theorem separable_principalQuintic_iff {F : Type*} [Field F] [CharZero F] (α β γ : F) :
    (principalQuintic α β γ).Separable ↔ principalQuinticDiscrCore α β γ ≠ 0 := by
  rw [← (monic_principalQuintic α β γ).discr_ne_zero_iff, discr_principalQuintic,
    principalQuinticDiscr, mul_ne_zero_iff]
  simp

end PrincipalQuintic

/-! ### 2. The Symmetric Relation $y z = y + z$ and Heymann's $\eta$-Resolvents -/

section HeymannEtaResolvents

variable {R : Type*} [CommRing R]

/-- Transformed quintic polynomial in $z$ obtained from `principalQuintic α β γ` under
$y z = y + z$. -/
noncomputable def heymannSymmetricTransform (α β γ : R) : R[X] :=
  C (1 + 5 * α + 5 * β + γ) * X ^ 5 - C (5 * (3 * α + 4 * β + γ)) * X ^ 4 +
    C (5 * (3 * α + 6 * β + 2 * γ)) * X ^ 3 - C (5 * (α + 4 * β + 2 * γ)) * X ^ 2 +
    C (5 * (β + γ)) * X - C γ

theorem heymannSymmetricTransform_def (α β γ : R) :
    heymannSymmetricTransform α β γ =
      C (1 + 5 * α + 5 * β + γ) * X ^ 5 - C (5 * (3 * α + 4 * β + γ)) * X ^ 4 +
        C (5 * (3 * α + 6 * β + 2 * γ)) * X ^ 3 - C (5 * (α + 4 * β + 2 * γ)) * X ^ 2 +
        C (5 * (β + γ)) * X - C γ := rfl

@[simp, grind =] theorem eval_heymannSymmetricTransform (α β γ z : R) :
    (heymannSymmetricTransform α β γ).eval z =
      (1 + 5 * α + 5 * β + γ) * z ^ 5 - 5 * (3 * α + 4 * β + γ) * z ^ 4 +
        5 * (3 * α + 6 * β + 2 * γ) * z ^ 3 - 5 * (α + 4 * β + 2 * γ) * z ^ 2 +
        5 * (β + γ) * z - γ := by simp [heymannSymmetricTransform]

@[simp, grind =] theorem coeff_heymannSymmetricTransform_zero (α β γ : R) :
    (heymannSymmetricTransform α β γ).coeff 0 = -γ := by
  simp [heymannSymmetricTransform, mul_assoc]
@[simp, grind =] theorem coeff_heymannSymmetricTransform_one (α β γ : R) :
    (heymannSymmetricTransform α β γ).coeff 1 = 5 * (β + γ) := by
  simp [heymannSymmetricTransform, add_mul, mul_assoc]
@[simp, grind =] theorem coeff_heymannSymmetricTransform_two (α β γ : R) :
    (heymannSymmetricTransform α β γ).coeff 2 = -5 * (α + 4 * β + 2 * γ) := by
  simp [heymannSymmetricTransform, add_mul, mul_assoc]
@[simp, grind =] theorem coeff_heymannSymmetricTransform_three (α β γ : R) :
    (heymannSymmetricTransform α β γ).coeff 3 = 5 * (3 * α + 6 * β + 2 * γ) := by
  simp [heymannSymmetricTransform, add_mul, mul_assoc]
@[simp, grind =] theorem coeff_heymannSymmetricTransform_four (α β γ : R) :
    (heymannSymmetricTransform α β γ).coeff 4 = -5 * (3 * α + 4 * β + γ) := by
  simp [heymannSymmetricTransform, add_mul, mul_assoc]
@[simp, grind =] theorem coeff_heymannSymmetricTransform_five (α β γ : R) :
    (heymannSymmetricTransform α β γ).coeff 5 = 1 + 5 * α + 5 * β + γ := by
  simp [heymannSymmetricTransform, add_mul, mul_assoc]

/-- Over any commutative ring $R$, if $y z = y + z$, then
$(z - 1)^5 (y^5 + 5 \alpha y^2 + 5 \beta y + \gamma)$ equals `heymannSymmetricTransform α β γ`
evaluated at $z$. -/
theorem eval_heymannSymmetricTransform_of_mul_eq_add {α β γ y z : R} (hyz : y * z = y + z) :
    (z - 1) ^ 5 * (principalQuintic α β γ).eval y =
      (heymannSymmetricTransform α β γ).eval z := by
  have hy : y * (z - 1) = z := by linear_combination hyz
  rw [eval_principalQuintic, eval_heymannSymmetricTransform]
  calc (z - 1) ^ 5 * (y ^ 5 + 5 * α * y ^ 2 + 5 * β * y + γ)
      = (y * (z - 1)) ^ 5 + 5 * α * (y * (z - 1)) ^ 2 * (z - 1) ^ 3 +
          5 * β * (y * (z - 1)) * (z - 1) ^ 4 + γ * (z - 1) ^ 5 := by ring
    _ = z ^ 5 + 5 * α * z ^ 2 * (z - 1) ^ 3 + 5 * β * z * (z - 1) ^ 4 +
          γ * (z - 1) ^ 5 := by rw [hy]
    _ = _ := by ring

/-- Over a characteristic-zero field, the degree-$4$ and degree-$3$ coefficients of
`heymannSymmetricTransform α β γ` vanish iff $\alpha = \gamma / 3$ and $\beta = -\gamma / 2$. -/
theorem coeff_four_and_three_heymannSymmetricTransform_eq_zero_iff
    {F : Type*} [Field F] [CharZero F] (α β γ : F) :
    (heymannSymmetricTransform α β γ).coeff 4 = 0 ∧
      (heymannSymmetricTransform α β γ).coeff 3 = 0 ↔ α = γ / 3 ∧ β = -γ / 2 := by
  rw [coeff_heymannSymmetricTransform_four, coeff_heymannSymmetricTransform_three]
  exact ⟨fun ⟨h4, h3⟩ ↦ ⟨by linear_combination -1 / 5 * h4 - 2 / 15 * h3,
      by linear_combination 1 / 10 * h4 + 1 / 10 * h3⟩,
    by rintro ⟨rfl, rfl⟩; exact ⟨by ring, by ring⟩⟩

/-- Heymann's $\eta$-resolvent polynomial $h X^5 - 10 X^2 + 15 X - 6$ over $R$. -/
noncomputable def heymannEtaPoly (h : R) : R[X] :=
  C h * X ^ 5 - C 10 * X ^ 2 + C 15 * X - C 6

theorem heymannEtaPoly_def (h : R) :
    heymannEtaPoly h = C h * X ^ 5 - C 10 * X ^ 2 + C 15 * X - C 6 := rfl

@[simp, grind =] theorem eval_heymannEtaPoly (h η : R) :
    (heymannEtaPoly h).eval η = h * η ^ 5 - 10 * η ^ 2 + 15 * η - 6 := by simp [heymannEtaPoly]
@[simp, grind =] theorem coeff_heymannEtaPoly_zero (h : R) :
    (heymannEtaPoly h).coeff 0 = -6 := by simp [heymannEtaPoly]
@[simp, grind =] theorem coeff_heymannEtaPoly_one (h : R) :
    (heymannEtaPoly h).coeff 1 = 15 := by simp [heymannEtaPoly]
@[simp, grind =] theorem coeff_heymannEtaPoly_two (h : R) :
    (heymannEtaPoly h).coeff 2 = -10 := by simp [heymannEtaPoly]
@[simp, grind =] theorem coeff_heymannEtaPoly_three (h : R) :
    (heymannEtaPoly h).coeff 3 = 0 := by simp [heymannEtaPoly]
@[simp, grind =] theorem coeff_heymannEtaPoly_four (h : R) :
    (heymannEtaPoly h).coeff 4 = 0 := by simp [heymannEtaPoly]
@[simp, grind =] theorem coeff_heymannEtaPoly_five (h : R) :
    (heymannEtaPoly h).coeff 5 = h := by simp [heymannEtaPoly]

/-- All coefficients of `heymannEtaPoly` in degree strictly above $5$ vanish. -/
theorem coeff_heymannEtaPoly_of_gt {n : ℕ} (hn : 5 < n) (h : R) :
    (heymannEtaPoly h).coeff n = 0 := by
  simp only [heymannEtaPoly, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  grind [mul_zero, add_zero, sub_zero]

/-- Whenever $h \neq 0$, `heymannEtaPoly h` has natural degree $5$. -/
theorem natDegree_heymannEtaPoly {h : R} (hh : h ≠ 0) :
    (heymannEtaPoly h).natDegree = 5 :=
  le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun _ hn ↦ coeff_heymannEtaPoly_of_gt hn h)
    (le_natDegree_of_ne_zero (by simpa using hh))

/-- Formal derivative of `heymannEtaPoly`. -/
theorem derivative_heymannEtaPoly (h : R) :
    (heymannEtaPoly h).derivative = C (5 * h) * X ^ 4 - C 20 * X + C 15 := by
  simp only [heymannEtaPoly, derivative_sub, derivative_add, derivative_C_mul, derivative_C,
    derivative_X_pow, derivative_X]
  simp only [C_mul, C_ofNat, map_natCast]
  ring

/-- Under $\alpha = \gamma / 3$, $\beta = -\gamma / 2$, and $h_1 = -6 / \gamma$ with
$\gamma \neq 0$, scaling `principalQuintic α β γ` by $h_1$ gives `heymannEtaPoly h₁`. -/
theorem C_mul_principalQuintic_eq_heymannEtaPoly {F : Type*} [Field F] [CharZero F]
    {α β γ h₁ : F} (hα : α = γ / 3) (hβ : β = -γ / 2) (hh₁ : h₁ = -6 / γ) (hγ : γ ≠ 0) :
    C h₁ * principalQuintic α β γ = heymannEtaPoly h₁ := by
  subst hα hβ hh₁
  have hc2 : (-6 / γ) * (5 * (γ / 3)) = -10 := by field_simp; ring
  have hc1 : (-6 / γ) * (5 * (-γ / 2)) = 15 := by field_simp; ring
  have hc0 : (-6 / γ) * γ = -6 := by field_simp
  calc C (-6 / γ) * principalQuintic (γ / 3) (-γ / 2) γ
      = C (-6 / γ) * X ^ 5 + C ((-6 / γ) * (5 * (γ / 3))) * X ^ 2 +
          C ((-6 / γ) * (5 * (-γ / 2))) * X + C ((-6 / γ) * γ) := by
            simp only [principalQuintic, C_mul]; ring
    _ = heymannEtaPoly (-6 / γ) := by
          rw [hc2, hc1, hc0, heymannEtaPoly, C_neg, C_neg]; ring

/-- Under $\alpha = \gamma / 3$, $\beta = -\gamma / 2$, $h_1 = -6 / \gamma$, and $h_2 = 1 - h_1$
with $\gamma \neq 0$, $h_1 + h_2 = 1$ and scaling `heymannSymmetricTransform α β γ` by $6 / \gamma$
gives `heymannEtaPoly h₂`. -/
theorem C_mul_heymannSymmetricTransform_eq_heymannEtaPoly {F : Type*} [Field F] [CharZero F]
    {α β γ h₁ h₂ : F} (hα : α = γ / 3) (hβ : β = -γ / 2) (hh₁ : h₁ = -6 / γ)
    (hh₂ : h₂ = 1 - h₁) (hγ : γ ≠ 0) :
    h₁ + h₂ = 1 ∧ C (6 / γ) * heymannSymmetricTransform α β γ = heymannEtaPoly h₂ := by
  subst hα hβ hh₁ hh₂
  refine ⟨by ring, ?_⟩
  have hk5 : 6 / γ * (1 + 5 * (γ / 3) + 5 * (-γ / 2) + γ) = 1 - -6 / γ := by field_simp; ring
  have hk4 : 6 / γ * (5 * (3 * (γ / 3) + 4 * (-γ / 2) + γ)) = 0 := by field_simp; ring
  have hk3 : 6 / γ * (5 * (3 * (γ / 3) + 6 * (-γ / 2) + 2 * γ)) = 0 := by field_simp; ring
  have hk2 : 6 / γ * (5 * (γ / 3 + 4 * (-γ / 2) + 2 * γ)) = 10 := by field_simp; ring
  have hk1 : 6 / γ * (5 * (-γ / 2 + γ)) = 15 := by field_simp; ring
  have hk0 : 6 / γ * γ = 6 := by field_simp
  calc C (6 / γ) * heymannSymmetricTransform (γ / 3) (-γ / 2) γ
      = C (6 / γ * (1 + 5 * (γ / 3) + 5 * (-γ / 2) + γ)) * X ^ 5 -
          C (6 / γ * (5 * (3 * (γ / 3) + 4 * (-γ / 2) + γ))) * X ^ 4 +
          C (6 / γ * (5 * (3 * (γ / 3) + 6 * (-γ / 2) + 2 * γ))) * X ^ 3 -
          C (6 / γ * (5 * (γ / 3 + 4 * (-γ / 2) + 2 * γ))) * X ^ 2 +
          C (6 / γ * (5 * (-γ / 2 + γ))) * X - C (6 / γ * γ) := by
            simp only [heymannSymmetricTransform, C_mul]; ring
    _ = heymannEtaPoly (1 - -6 / γ) := by
          rw [hk5, hk4, hk3, hk2, hk1, hk0, heymannEtaPoly, C_0]; ring

/-- Over any commutative ring $R$, if $\eta_1 \eta_2 = \eta_1 + \eta_2$ and $h_1 + h_2 = 1$, then
$(\eta_2 - 1)^5 \mathrm{eval}_{\eta_1}(\mathrm{heymannEtaPoly}\, h_1) =
-\mathrm{eval}_{\eta_2}(\mathrm{heymannEtaPoly}\, h_2)$. -/
theorem sub_one_pow_five_mul_eval_heymannEtaPoly {h₁ h₂ η₁ η₂ : R}
    (hη : η₁ * η₂ = η₁ + η₂) (hh : h₁ + h₂ = 1) :
    (η₂ - 1) ^ 5 * (heymannEtaPoly h₁).eval η₁ = -(heymannEtaPoly h₂).eval η₂ := by
  have hprod : η₁ * (η₂ - 1) = η₂ := by linear_combination hη
  rw [eval_heymannEtaPoly, eval_heymannEtaPoly]
  calc (η₂ - 1) ^ 5 * (h₁ * η₁ ^ 5 - 10 * η₁ ^ 2 + 15 * η₁ - 6)
      = h₁ * (η₁ * (η₂ - 1)) ^ 5 - 10 * (η₁ * (η₂ - 1)) ^ 2 * (η₂ - 1) ^ 3 +
          15 * (η₁ * (η₂ - 1)) * (η₂ - 1) ^ 4 - 6 * (η₂ - 1) ^ 5 := by ring
    _ = h₁ * η₂ ^ 5 - 10 * η₂ ^ 2 * (η₂ - 1) ^ 3 +
          15 * η₂ * (η₂ - 1) ^ 4 - 6 * (η₂ - 1) ^ 5 := by rw [hprod]
    _ = -(h₂ * η₂ ^ 5 - 10 * η₂ ^ 2 + 15 * η₂ - 6) := by linear_combination η₂ ^ 5 * hh

/-- Under $\eta_1 \eta_2 = \eta_1 + \eta_2$ and $h_1 + h_2 = 1$, $\eta_1$ is a root of
`heymannEtaPoly h₁` iff $\eta_2$ is a root of `heymannEtaPoly h₂`. -/
theorem eval_heymannEtaPoly_eq_zero_iff_of_mul_eq_add {h₁ h₂ η₁ η₂ : R}
    (hη : η₁ * η₂ = η₁ + η₂) (hh : h₁ + h₂ = 1) :
    (heymannEtaPoly h₁).eval η₁ = 0 ↔ (heymannEtaPoly h₂).eval η₂ = 0 := by
  refine ⟨fun he₁ ↦ ?_, fun he₂ ↦ ?_⟩
  · have h := sub_one_pow_five_mul_eval_heymannEtaPoly hη hh
    rwa [he₁, mul_zero, eq_comm, neg_eq_zero] at h
  · have h := sub_one_pow_five_mul_eval_heymannEtaPoly
      (by linear_combination hη : η₂ * η₁ = η₂ + η₁) (by linear_combination hh : h₂ + h₁ = 1)
    rwa [he₂, mul_zero, eq_comm, neg_eq_zero] at h

/-- Heymann's degree reduction $h_1 \eta_1^4 \eta_2 = 10 \eta_1 + \eta_2 - 6$ from
$\eta_1 \eta_2 = \eta_1 + \eta_2$ and `(heymannEtaPoly h₁).eval η₁ = 0`. -/
theorem heymann_eta_pow_four_mul {h₁ η₁ η₂ : R} (hη : η₁ * η₂ = η₁ + η₂)
    (he₁ : (heymannEtaPoly h₁).eval η₁ = 0) :
    h₁ * η₁ ^ 4 * η₂ = 10 * η₁ + η₂ - 6 := by
  rw [eval_heymannEtaPoly] at he₁
  linear_combination (η₂ - 1) * he₁ - (h₁ * η₁ ^ 4 - 10 * η₁ + 5) * hη

/-- Higher degree reduction $h_1 \eta_1^3 \eta_2^2 = \eta_2^2 + 3 \eta_2 + 6$ from
$\eta_1 \eta_2 = \eta_1 + \eta_2$ and `(heymannEtaPoly h₁).eval η₁ = 0`. -/
theorem heymann_eta_pow_three_mul_sq {h₁ η₁ η₂ : R} (hη : η₁ * η₂ = η₁ + η₂)
    (he₁ : (heymannEtaPoly h₁).eval η₁ = 0) :
    h₁ * η₁ ^ 3 * η₂ ^ 2 = η₂ ^ 2 + 3 * η₂ + 6 := by
  have h4 := heymann_eta_pow_four_mul hη he₁
  linear_combination (η₂ - 1) * h4 - (h₁ * η₁ ^ 3 * η₂ - 10) * hη

/-- Euclidean combination $5 P - X P' = -30 (X - 1)^2$ for `P = heymannEtaPoly h`. -/
theorem five_mul_heymannEtaPoly_sub_X_mul_derivative (h : R) :
    C 5 * heymannEtaPoly h - X * (heymannEtaPoly h).derivative = C (-30) * (X - 1) ^ 2 := by
  rw [derivative_heymannEtaPoly, heymannEtaPoly_def]
  simp only [map_mul, map_neg, map_ofNat]; ring

/-- Over a characteristic-zero field, `heymannEtaPoly h` is separable iff $h \neq 1$. -/
theorem separable_heymannEtaPoly_iff {F : Type*} [Field F] [CharZero F] {h : F} :
    (heymannEtaPoly h).Separable ↔ h ≠ 1 := by
  constructor
  · rintro ⟨u, v, huv⟩ rfl
    have hev := congr_arg (eval 1) huv
    rw [derivative_heymannEtaPoly] at hev; simp at hev; norm_num at hev
  · intro hh1
    set Q₁ : F[X] := C h * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) - C 10 * X + C 5
    have hdiv : heymannEtaPoly h = (X - 1) * Q₁ + C (h - 1) := by
      simp only [heymannEtaPoly_def, Q₁, map_sub, map_one, map_ofNat]; ring
    have hhm1 : h - 1 ≠ 0 := sub_ne_zero.mpr hh1
    have hcop1 : IsCoprime (heymannEtaPoly h) (X - 1) :=
      ⟨C (h - 1)⁻¹, -C (h - 1)⁻¹ * Q₁, by
        calc C (h - 1)⁻¹ * heymannEtaPoly h + -C (h - 1)⁻¹ * Q₁ * (X - 1)
            = C (h - 1)⁻¹ * C (h - 1) := by rw [hdiv]; ring
          _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hhm1, C_1]⟩
    rcases hcop1.pow_right (n := 2) with ⟨a, b, hab⟩
    refine ⟨a + C (-1 / 30 : F) * b * C 5, -C (-1 / 30 : F) * b * X, ?_⟩
    have hid := five_mul_heymannEtaPoly_sub_X_mul_derivative h
    have h30 : (-1 / 30 : F) * (-30) = 1 := by norm_num
    calc (a + C (-1 / 30 : F) * b * C 5) * heymannEtaPoly h +
          (-C (-1 / 30 : F) * b * X) * (heymannEtaPoly h).derivative
        = a * heymannEtaPoly h + C (-1 / 30 : F) * b *
            (C 5 * heymannEtaPoly h - X * (heymannEtaPoly h).derivative) := by ring
      _ = a * heymannEtaPoly h + C ((-1 / 30 : F) * (-30)) * b * (X - 1) ^ 2 := by
          rw [hid]; simp only [C_mul]; ring
      _ = 1 := by rw [h30, C_1, one_mul, hab]

/-- Over a characteristic-zero field, `heymannEtaPoly h` is separable whenever $h \neq 1$. -/
theorem separable_heymannEtaPoly {F : Type*} [Field F] [CharZero F] {h : F} (hh₁ : h ≠ 1) :
    (heymannEtaPoly h).Separable := separable_heymannEtaPoly_iff.mpr hh₁

/-- Over a characteristic-zero field, when $h \neq 0$ and $h \neq 1$, the monic normalized
resolvent $X^5 - \frac{10}{h} X^2 + \frac{15}{h} X - \frac{6}{h}$ is separable. -/
theorem separable_monic_heymannEtaPoly {F : Type*} [Field F] [CharZero F] {h : F}
    (hh₀ : h ≠ 0) (hh₁ : h ≠ 1) :
    (X ^ 5 - C (10 / h) * X ^ 2 + C (15 / h) * X - C (6 / h)).Separable := by
  have heq : X ^ 5 - C (10 / h) * X ^ 2 + C (15 / h) * X - C (6 / h) =
      C h⁻¹ * heymannEtaPoly h := by
    have hch : C h⁻¹ * C h = (1 : F[X]) := by rw [← C_mul, inv_mul_cancel₀ hh₀, C_1]
    simp only [heymannEtaPoly_def, div_eq_mul_inv, C_mul]
    linear_combination -X ^ 5 * hch
  rw [heq]
  rcases separable_heymannEtaPoly hh₁ with ⟨a, b, hab⟩
  refine ⟨C h * a, C h * b, ?_⟩
  have hch : C h * C h⁻¹ = (1 : F[X]) := by rw [← C_mul, mul_inv_cancel₀ hh₀, C_1]
  rw [derivative_C_mul]
  calc C h * a * (C h⁻¹ * heymannEtaPoly h) + C h * b * (C h⁻¹ * (heymannEtaPoly h).derivative)
      = (C h * C h⁻¹) * (a * heymannEtaPoly h + b * (heymannEtaPoly h).derivative) := by ring
    _ = 1 := by rw [hch, hab, one_mul]

end HeymannEtaResolvents

/-! ### 3. Simultaneous Resolvent and Forward Parameter Map -/

section SimultaneousResolvent

variable {R : Type*} [CommRing R]

/-- Coefficient $M$ of $\eta_1^2$ in Heymann's simultaneous resolvent. -/
def heymannM (α p q h₁ h₂ : R) : R := 5 * p ^ 2 * (2 * h₂ * p ^ 3 + 2 * h₁ * q ^ 3 + α * h₁ * h₂)
theorem heymannM_def (α p q h₁ h₂ : R) :
    heymannM α p q h₁ h₂ = 5 * p ^ 2 * (2 * h₂ * p ^ 3 + 2 * h₁ * q ^ 3 + α * h₁ * h₂) := rfl

/-- Coefficient $N$ of $\eta_2^2$ in Heymann's simultaneous resolvent. -/
def heymannN (α p q h₁ h₂ : R) : R := 5 * q ^ 2 * (2 * h₁ * q ^ 3 + 2 * h₂ * p ^ 3 + α * h₁ * h₂)
theorem heymannN_def (α p q h₁ h₂ : R) :
    heymannN α p q h₁ h₂ = 5 * q ^ 2 * (2 * h₁ * q ^ 3 + 2 * h₂ * p ^ 3 + α * h₁ * h₂) := rfl

/-- Coefficient $P$ of $\eta_1$ in Heymann's simultaneous resolvent. -/
def heymannP (α β p q h₁ h₂ : R) : R :=
  5 * p * (-3 * h₂ * p ^ 4 + 10 * h₂ * p ^ 3 * q + 6 * h₁ * p * q ^ 3 +
    h₁ * q ^ 4 + 2 * α * h₁ * h₂ * q + β * h₁ * h₂)
theorem heymannP_def (α β p q h₁ h₂ : R) :
    heymannP α β p q h₁ h₂ =
      5 * p * (-3 * h₂ * p ^ 4 + 10 * h₂ * p ^ 3 * q + 6 * h₁ * p * q ^ 3 +
        h₁ * q ^ 4 + 2 * α * h₁ * h₂ * q + β * h₁ * h₂) := rfl

/-- Coefficient $Q$ of $\eta_2$ in Heymann's simultaneous resolvent. -/
def heymannQ (α β p q h₁ h₂ : R) : R :=
  5 * q * (-3 * h₁ * q ^ 4 + 10 * h₁ * q ^ 3 * p + 6 * h₂ * q * p ^ 3 +
    h₂ * p ^ 4 + 2 * α * h₁ * h₂ * p + β * h₁ * h₂)
theorem heymannQ_def (α β p q h₁ h₂ : R) :
    heymannQ α β p q h₁ h₂ =
      5 * q * (-3 * h₁ * q ^ 4 + 10 * h₁ * q ^ 3 * p + 6 * h₂ * q * p ^ 3 +
        h₂ * p ^ 4 + 2 * α * h₁ * h₂ * p + β * h₁ * h₂) := rfl

/-- Constant term $R$ in Heymann's simultaneous resolvent. -/
def heymannR (γ p q h₁ h₂ : R) : R :=
  6 * (h₂ * p ^ 5 - 5 * h₂ * p ^ 4 * q + 10 * h₂ * q ^ 2 * p ^ 3 +
    10 * h₁ * p ^ 2 * q ^ 3 - 5 * h₁ * p * q ^ 4 + h₁ * q ^ 5) + γ * h₁ * h₂
theorem heymannR_def (γ p q h₁ h₂ : R) :
    heymannR γ p q h₁ h₂ =
      6 * (h₂ * p ^ 5 - 5 * h₂ * p ^ 4 * q + 10 * h₂ * q ^ 2 * p ^ 3 +
        10 * h₁ * p ^ 2 * q ^ 3 - 5 * h₁ * p * q ^ 4 + h₁ * q ^ 5) + γ * h₁ * h₂ := rfl

/-- Heymann's simultaneous resolvent identity over any commutative ring $R$: when
$\eta_1 \eta_2 = \eta_1 + \eta_2$, `(heymannEtaPoly h₁).eval η₁ = 0`, and
`(heymannEtaPoly h₂).eval η₂ = 0`, $h_1 h_2$ times `principalQuintic α β γ` at
$p \eta_1 + q \eta_2$ equals $M \eta_1^2 + N \eta_2^2 + P \eta_1 + Q \eta_2 + R$. -/
theorem mul_eval_principalQuintic_eq_heymann_resolvent {α β γ p q h₁ h₂ η₁ η₂ : R}
    (hη : η₁ * η₂ = η₁ + η₂) (he₁ : (heymannEtaPoly h₁).eval η₁ = 0)
    (he₂ : (heymannEtaPoly h₂).eval η₂ = 0) :
    h₁ * h₂ * (principalQuintic α β γ).eval (p * η₁ + q * η₂) =
      heymannM α p q h₁ h₂ * η₁ ^ 2 + heymannN α p q h₁ h₂ * η₂ ^ 2 +
        heymannP α β p q h₁ h₂ * η₁ + heymannQ α β p q h₁ h₂ * η₂ +
        heymannR γ p q h₁ h₂ := by
  have hη' : η₂ * η₁ = η₂ + η₁ := by linear_combination hη
  have hr41 := heymann_eta_pow_four_mul hη he₁
  have hr32 := heymann_eta_pow_three_mul_sq hη he₁
  have hr14 := heymann_eta_pow_four_mul hη' he₂
  have hr23 := heymann_eta_pow_three_mul_sq hη' he₂
  rw [eval_heymannEtaPoly] at he₁ he₂
  rw [eval_principalQuintic, heymannM_def, heymannN_def, heymannP_def, heymannQ_def, heymannR_def]
  linear_combination
    p ^ 5 * h₂ * he₁ + 5 * p ^ 4 * q * h₂ * hr41 + 10 * p ^ 3 * q ^ 2 * h₂ * hr32 +
      10 * p ^ 2 * q ^ 3 * h₁ * hr23 + 5 * p * q ^ 4 * h₁ * hr14 + q ^ 5 * h₁ * he₂ +
      10 * α * p * q * h₁ * h₂ * hη

/-- Single-resolvent form of Heymann's simultaneous resolvent identity when $h_1 + h_2 = 1$. -/
theorem mul_eval_principalQuintic_eq_heymann_resolvent_of_add_eq_one {α β γ p q h₁ h₂ η₁ η₂ : R}
    (hη : η₁ * η₂ = η₁ + η₂) (hh : h₁ + h₂ = 1) (he₁ : (heymannEtaPoly h₁).eval η₁ = 0) :
    h₁ * h₂ * (principalQuintic α β γ).eval (p * η₁ + q * η₂) =
      heymannM α p q h₁ h₂ * η₁ ^ 2 + heymannN α p q h₁ h₂ * η₂ ^ 2 +
        heymannP α β p q h₁ h₂ * η₁ + heymannQ α β p q h₁ h₂ * η₂ +
        heymannR γ p q h₁ h₂ :=
  mul_eval_principalQuintic_eq_heymann_resolvent hη he₁
    ((eval_heymannEtaPoly_eq_zero_iff_of_mul_eq_add hη hh).mp he₁)

/-- Quadratic discriminant identity for Heymann's central quadratic equation in $12 r$. -/
theorem heymann_quadratic_discr (α β γ : R) :
    (2 * α ^ 3 * γ + 11 * α ^ 2 * β ^ 2 + β * γ ^ 2) ^ 2 -
      4 * (α ^ 4 + α * β * γ - β ^ 3) * (α * γ - 8 * β ^ 2) ^ 2 =
      β ^ 2 * principalQuinticDiscrCore α β γ := by
  rw [principalQuinticDiscrCore_def]; ring

end SimultaneousResolvent

section ForwardParameterMap

variable {F : Type*} [Field F]

/-- Heymann's forward formula $\alpha = -2 (p^3 h_1^{-1} + q^3 h_2^{-1})$. -/
def heymannAlpha (p q h₁ h₂ : F) : F := -2 * (p ^ 3 * h₁⁻¹ + q ^ 3 * h₂⁻¹)
theorem heymannAlpha_def (p q h₁ h₂ : F) :
    heymannAlpha p q h₁ h₂ = -2 * (p ^ 3 * h₁⁻¹ + q ^ 3 * h₂⁻¹) := rfl

/-- Heymann's forward formula $\beta = 3 (p^3 h_1^{-1} (p - 2 q) - q^3 h_2^{-1} (2 p - q))$. -/
def heymannBeta (p q h₁ h₂ : F) : F :=
  3 * (p ^ 3 * h₁⁻¹ * (p - 2 * q) - q ^ 3 * h₂⁻¹ * (2 * p - q))
theorem heymannBeta_def (p q h₁ h₂ : F) :
    heymannBeta p q h₁ h₂ = 3 * (p ^ 3 * h₁⁻¹ * (p - 2 * q) - q ^ 3 * h₂⁻¹ * (2 * p - q)) := rfl

/-- Heymann's forward formula
$\gamma = -6 (p^3 h_1^{-1} (p^2 - 5 p q + 10 q^2) + q^3 h_2^{-1} (10 p^2 - 5 p q + q^2))$. -/
def heymannGamma (p q h₁ h₂ : F) : F :=
  -6 * (p ^ 3 * h₁⁻¹ * (p ^ 2 - 5 * p * q + 10 * q ^ 2) +
    q ^ 3 * h₂⁻¹ * (10 * p ^ 2 - 5 * p * q + q ^ 2))
theorem heymannGamma_def (p q h₁ h₂ : F) :
    heymannGamma p q h₁ h₂ =
      -6 * (p ^ 3 * h₁⁻¹ * (p ^ 2 - 5 * p * q + 10 * q ^ 2) +
        q ^ 3 * h₂⁻¹ * (10 * p ^ 2 - 5 * p * q + q ^ 2)) := rfl

@[simp] theorem heymannM_heymannAlpha_eq_zero {p q h₁ h₂ : F} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) :
    heymannM (heymannAlpha p q h₁ h₂) p q h₁ h₂ = 0 := by
  rw [heymannM_def, heymannAlpha_def]; field_simp; ring
@[simp] theorem heymannN_heymannAlpha_eq_zero {p q h₁ h₂ : F} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) :
    heymannN (heymannAlpha p q h₁ h₂) p q h₁ h₂ = 0 := by
  rw [heymannN_def, heymannAlpha_def]; field_simp; ring
@[simp] theorem heymannP_heymannAlpha_heymannBeta_eq_zero {p q h₁ h₂ : F}
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) :
    heymannP (heymannAlpha p q h₁ h₂) (heymannBeta p q h₁ h₂) p q h₁ h₂ = 0 := by
  rw [heymannP_def, heymannAlpha_def, heymannBeta_def]; field_simp; ring
@[simp] theorem heymannQ_heymannAlpha_heymannBeta_eq_zero {p q h₁ h₂ : F}
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) :
    heymannQ (heymannAlpha p q h₁ h₂) (heymannBeta p q h₁ h₂) p q h₁ h₂ = 0 := by
  rw [heymannQ_def, heymannAlpha_def, heymannBeta_def]; field_simp; ring
@[simp] theorem heymannR_heymannGamma_eq_zero {p q h₁ h₂ : F} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) :
    heymannR (heymannGamma p q h₁ h₂) p q h₁ h₂ = 0 := by
  rw [heymannR_def, heymannGamma_def]; field_simp; ring

/-- Under the simultaneous resolvent hypotheses with $h_1 \neq 0$ and $h_2 \neq 0$,
$p \eta_1 + q \eta_2$ is a root of the principal quintic parameterized by
`heymannAlpha`, `heymannBeta`, `heymannGamma`. -/
theorem eval_principalQuintic_heymann_eq_zero {p q h₁ h₂ η₁ η₂ : F}
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (hη : η₁ * η₂ = η₁ + η₂)
    (he₁ : (heymannEtaPoly h₁).eval η₁ = 0) (he₂ : (heymannEtaPoly h₂).eval η₂ = 0) :
    (principalQuintic (heymannAlpha p q h₁ h₂) (heymannBeta p q h₁ h₂)
      (heymannGamma p q h₁ h₂)).eval (p * η₁ + q * η₂) = 0 := by
  apply mul_left_cancel₀ (mul_ne_zero hh₁ hh₂)
  rw [mul_eval_principalQuintic_eq_heymann_resolvent hη he₁ he₂, mul_zero]
  simp [hh₁, hh₂]

/-- Division-free inverse $h_1$ formula from `heymannAlpha` and `heymannBeta`. -/
theorem heymann_mul_h1_eq {p q h₁ h₂ : F} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) :
    (3 * heymannAlpha p q h₁ h₂ * (2 * p - q) - 2 * heymannBeta p q h₁ h₂) * h₁ =
      -18 * p ^ 3 * (p - q) := by
  rw [heymannAlpha_def, heymannBeta_def]; field_simp; ring

/-- Inverse formula $h_1 = -\frac{18 p^3 (p - q)}{3 \alpha (2 p - q) - 2 \beta}$ when the
denominator is nonzero. -/
theorem heymann_h1_eq_div {p q h₁ h₂ : F} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (hden : 3 * heymannAlpha p q h₁ h₂ * (2 * p - q) - 2 * heymannBeta p q h₁ h₂ ≠ 0) :
    h₁ = -18 * p ^ 3 * (p - q) /
      (3 * heymannAlpha p q h₁ h₂ * (2 * p - q) - 2 * heymannBeta p q h₁ h₂) := by
  rw [eq_div_iff hden, mul_comm]; exact heymann_mul_h1_eq hh₁ hh₂

/-- Division-free inverse $h_2$ formula from `heymannAlpha` and `heymannBeta`. -/
theorem heymann_mul_h2_eq {p q h₁ h₂ : F} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) :
    (3 * heymannAlpha p q h₁ h₂ * (p - 2 * q) + 2 * heymannBeta p q h₁ h₂) * h₂ =
      -18 * q ^ 3 * (p - q) := by
  rw [heymannAlpha_def, heymannBeta_def]; field_simp; ring

/-- Inverse formula $h_2 = -\frac{18 q^3 (p - q)}{3 \alpha (p - 2 q) + 2 \beta}$ when the
denominator is nonzero. -/
theorem heymann_h2_eq_div {p q h₁ h₂ : F} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (hden : 3 * heymannAlpha p q h₁ h₂ * (p - 2 * q) + 2 * heymannBeta p q h₁ h₂ ≠ 0) :
    h₂ = -18 * q ^ 3 * (p - q) /
      (3 * heymannAlpha p q h₁ h₂ * (p - 2 * q) + 2 * heymannBeta p q h₁ h₂) := by
  rw [eq_div_iff hden, mul_comm]; exact heymann_mul_h2_eq hh₁ hh₂

/-- Heymann's linear relation $12 \alpha r + 6 \beta s - \gamma = 0$ for $r = (p - q)^2$ and
$s = p + q$. -/
theorem heymann_linear_rel {p q h₁ h₂ : F} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) :
    12 * heymannAlpha p q h₁ h₂ * (p - q) ^ 2 +
      6 * heymannBeta p q h₁ h₂ * (p + q) - heymannGamma p q h₁ h₂ = 0 := by
  rw [heymannAlpha_def, heymannBeta_def, heymannGamma_def]; field_simp; ring

/-- Heymann's central quadratic relation for $r = (p - q)^2$ when $h_1 \neq 0$, $h_2 \neq 0$, and
$h_1 + h_2 = 1$. -/
theorem heymann_quadratic_rel {p q h₁ h₂ : F} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (hh : h₁ + h₂ = 1) :
    let α := heymannAlpha p q h₁ h₂
    let β := heymannBeta p q h₁ h₂
    let γ := heymannGamma p q h₁ h₂
    let r := (p - q) ^ 2
    (α ^ 4 + α * β * γ - β ^ 3) * (12 * r) ^ 2 -
      (2 * α ^ 3 * γ + 11 * α ^ 2 * β ^ 2 + β * γ ^ 2) * (12 * r) +
      (α * γ - 8 * β ^ 2) ^ 2 = 0 := by
  dsimp only
  have hh₂_eq : h₂ = 1 - h₁ := by linear_combination hh
  have h1_sub : 1 - h₁ ≠ 0 := hh₂_eq ▸ hh₂
  rw [heymannAlpha_def, heymannBeta_def, heymannGamma_def, hh₂_eq]; field_simp; ring

/-- Division-free form of Heymann's product formula
$(12 (\alpha \gamma - \beta^2) r - \gamma^2) h_1 h_2 = 432 \beta p^3 q^3$. -/
theorem heymann_product_rel {p q h₁ h₂ : F} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (hh : h₁ + h₂ = 1) :
    let α := heymannAlpha p q h₁ h₂
    let β := heymannBeta p q h₁ h₂
    let γ := heymannGamma p q h₁ h₂
    let r := (p - q) ^ 2
    (12 * (α * γ - β ^ 2) * r - γ ^ 2) * (h₁ * h₂) = 432 * β * p ^ 3 * q ^ 3 := by
  dsimp only
  have hh₂_eq : h₂ = 1 - h₁ := by linear_combination hh
  have h1_sub : 1 - h₁ ≠ 0 := hh₂_eq ▸ hh₂
  rw [heymannAlpha_def, heymannBeta_def, heymannGamma_def, hh₂_eq]; field_simp; ring

/-- Division form of Heymann's product formula when $12 (\alpha \gamma - \beta^2) r - \gamma^2
\neq 0$. -/
theorem heymann_product_eq_div {p q h₁ h₂ : F} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (hh : h₁ + h₂ = 1)
    (hD : 12 * (heymannAlpha p q h₁ h₂ * heymannGamma p q h₁ h₂ -
      heymannBeta p q h₁ h₂ ^ 2) * (p - q) ^ 2 - heymannGamma p q h₁ h₂ ^ 2 ≠ 0) :
    h₁ * h₂ =
      432 * heymannBeta p q h₁ h₂ * p ^ 3 * q ^ 3 /
        (12 * (heymannAlpha p q h₁ h₂ * heymannGamma p q h₁ h₂ -
          heymannBeta p q h₁ h₂ ^ 2) * (p - q) ^ 2 - heymannGamma p q h₁ h₂ ^ 2) := by
  rw [eq_div_iff hD, mul_comm]; exact heymann_product_rel hh₁ hh₂ hh

end ForwardParameterMap

/-! ### 4. Converse Parameterization, Non-Degeneracy, and Valid-Root Existence -/

section ConverseParameterMap

variable {F : Type*} [Field F]

/-- Converse parameter formula $h_1 = -\frac{9 (s + w)^3 w}{6 \alpha (s + 3 w) - 8 \beta}$. -/
def heymannH1OfRS (α β s w : F) : F := -9 * (s + w) ^ 3 * w / (6 * α * (s + 3 * w) - 8 * β)
theorem heymannH1OfRS_def (α β s w : F) :
    heymannH1OfRS α β s w = -9 * (s + w) ^ 3 * w / (6 * α * (s + 3 * w) - 8 * β) := rfl

/-- Converse parameter formula $h_2 = \frac{9 (s - w)^3 w}{6 \alpha (s - 3 w) - 8 \beta}$. -/
def heymannH2OfRS (α β s w : F) : F := 9 * (s - w) ^ 3 * w / (6 * α * (s - 3 * w) - 8 * β)
theorem heymannH2OfRS_def (α β s w : F) :
    heymannH2OfRS α β s w = 9 * (s - w) ^ 3 * w / (6 * α * (s - 3 * w) - 8 * β) := rfl

@[simp] theorem heymannH1OfRS_neg (α β s w : F) :
    heymannH1OfRS α β s (-w) = heymannH2OfRS α β s w := by
  rw [heymannH1OfRS_def, heymannH2OfRS_def]; congr 1 <;> ring
@[simp] theorem heymannH2OfRS_neg (α β s w : F) :
    heymannH2OfRS α β s (-w) = heymannH1OfRS α β s w := by rw [← heymannH1OfRS_neg, neg_neg]

/-- Rational function $\kappa(\alpha, \beta, r, s)$ satisfying $h_1 - h_2 = \kappa \cdot w$ for
$w^2 = r$. -/
def heymannKappa (α β r s : F) : F :=
  (-18 * s * (6 * α * s - 8 * β) * (s ^ 2 + 3 * r) + 324 * α * r * (3 * s ^ 2 + r)) /
    ((6 * α * s - 8 * β) ^ 2 - 324 * α ^ 2 * r)
theorem heymannKappa_def (α β r s : F) :
    heymannKappa α β r s =
      (-18 * s * (6 * α * s - 8 * β) * (s ^ 2 + 3 * r) + 324 * α * r * (3 * s ^ 2 + r)) /
        ((6 * α * s - 8 * β) ^ 2 - 324 * α ^ 2 * r) := rfl

/-- Whenever $w^2 = r$ and the denominator product is nonzero,
`heymannH1OfRS α β s w - heymannH2OfRS α β s w = heymannKappa α β r s * w`. -/
theorem heymannH1OfRS_sub_heymannH2OfRS {α β r s w : F} (hw : w ^ 2 = r)
    (hden : (6 * α * (s + 3 * w) - 8 * β) * (6 * α * (s - 3 * w) - 8 * β) ≠ 0) :
    heymannH1OfRS α β s w - heymannH2OfRS α β s w = heymannKappa α β r s * w := by
  have hd1 : 6 * α * (s + 3 * w) - 8 * β ≠ 0 := left_ne_zero_of_mul hden
  have hd2 : 6 * α * (s - 3 * w) - 8 * β ≠ 0 := right_ne_zero_of_mul hden
  have hden_eq : (6 * α * s - 8 * β) ^ 2 - 324 * α ^ 2 * r =
      (6 * α * (s + 3 * w) - 8 * β) * (6 * α * (s - 3 * w) - 8 * β) := by rw [← hw]; ring
  rw [heymannH1OfRS_def, heymannH2OfRS_def, heymannKappa_def, hden_eq,
    div_sub_div _ _ hd1 hd2, div_mul_eq_mul_div, div_eq_div_iff hden hden]
  congr 1; rw [← hw]; ring

/-- Heymann's icosahedral rational parameter
$J = 4 \cdot \frac{432 \beta ((s^2 - r) / 4)^3}{12 (\alpha \gamma - \beta^2) r - \gamma^2}$. -/
def heymannJ (α β γ r s : F) : F :=
  4 * (432 * β * ((s ^ 2 - r) / 4) ^ 3 / (12 * (α * γ - β ^ 2) * r - γ ^ 2))
theorem heymannJ_def (α β γ r s : F) :
    heymannJ α β γ r s =
      4 * (432 * β * ((s ^ 2 - r) / 4) ^ 3 / (12 * (α * γ - β ^ 2) * r - γ ^ 2)) := rfl

section ConverseCharZero

variable [CharZero F]

/-- Simplified form $J = \frac{27 \beta (s^2 - r)^3}{12 (\alpha \gamma - \beta^2) r - \gamma^2}$
in characteristic zero. -/
theorem heymannJ_eq (α β γ r s : F) :
    heymannJ α β γ r s =
      27 * β * (s ^ 2 - r) ^ 3 / (12 * (α * γ - β ^ 2) * r - γ ^ 2) := by
  rw [heymannJ_def, ← mul_div_assoc]; congr 1; field_simp; ring

private theorem heymann_beta_sq_mul_den_kappa {α β γ r : F} (hβ : β ≠ 0) :
    let s := (γ - 12 * α * r) / (6 * β)
    let D := 12 * (α * γ - β ^ 2) * r - γ ^ 2
    β ^ 2 * ((6 * α * s - 8 * β) ^ 2 - 324 * α ^ 2 * r) + 12 * β * r * D =
      (α ^ 4 + α * β * γ - β ^ 3) * (12 * r) ^ 2 -
        (2 * α ^ 3 * γ + 11 * α ^ 2 * β ^ 2 + β * γ ^ 2) * (12 * r) +
        (α * γ - 8 * β ^ 2) ^ 2 := by dsimp only; field_simp; ring

private theorem heymann_beta_sq_mul_num_sum {α β γ r : F} (hβ : β ≠ 0) :
    let s := (γ - 12 * α * r) / (6 * β)
    β ^ 2 * ((-18 * r * (6 * α * s - 8 * β) * (3 * s ^ 2 + r) +
        324 * α * r * s * (s ^ 2 + 3 * r)) - ((6 * α * s - 8 * β) ^ 2 - 324 * α ^ 2 * r)) =
      -((α ^ 4 + α * β * γ - β ^ 3) * (12 * r) ^ 2 -
        (2 * α ^ 3 * γ + 11 * α ^ 2 * β ^ 2 + β * γ ^ 2) * (12 * r) +
        (α * γ - 8 * β ^ 2) ^ 2) := by dsimp only; field_simp; ring

/-- Denominator product identity $\beta (6 \alpha (s + 3 w) - 8 \beta)
(6 \alpha (s - 3 w) - 8 \beta) = -12 r (12 (\alpha \gamma - \beta^2) r - \gamma^2)$ for any root
$r$ of Heymann's central quadratic equation with $\beta \neq 0$ and $w^2 = r$. -/
theorem heymann_denom_prod_eq {α β γ r w : F}
    (hqua : (α ^ 4 + α * β * γ - β ^ 3) * (12 * r) ^ 2 -
      (2 * α ^ 3 * γ + 11 * α ^ 2 * β ^ 2 + β * γ ^ 2) * (12 * r) +
      (α * γ - 8 * β ^ 2) ^ 2 = 0)
    (hβ : β ≠ 0) (hw : w ^ 2 = r) :
    let s := (γ - 12 * α * r) / (6 * β)
    β * (6 * α * (s + 3 * w) - 8 * β) * (6 * α * (s - 3 * w) - 8 * β) =
      -12 * r * (12 * (α * γ - β ^ 2) * r - γ ^ 2) := by
  dsimp only
  set s := (γ - 12 * α * r) / (6 * β)
  have hprod : (6 * α * (s + 3 * w) - 8 * β) * (6 * α * (s - 3 * w) - 8 * β) =
      (6 * α * s - 8 * β) ^ 2 - 324 * α ^ 2 * r := by rw [← hw]; ring
  have hid := heymann_beta_sq_mul_den_kappa (α := α) (γ := γ) (r := r) hβ
  dsimp only at hid; rw [hqua] at hid
  apply mul_left_cancel₀ hβ
  calc β * (β * (6 * α * (s + 3 * w) - 8 * β) * (6 * α * (s - 3 * w) - 8 * β))
      = β ^ 2 * ((6 * α * s - 8 * β) ^ 2 - 324 * α ^ 2 * r) := by rw [← hprod]; ring
    _ = β * (-12 * r * (12 * (α * γ - β ^ 2) * r - γ ^ 2)) := by linear_combination hid

/-- Nonvanishing of $(6 \alpha (s + 3 w) - 8 \beta) (6 \alpha (s - 3 w) - 8 \beta)$ when
$\beta \neq 0$, $r \neq 0$, and $12 (\alpha \gamma - \beta^2) r - \gamma^2 \neq 0$. -/
theorem heymann_denom_prod_ne_zero {α β γ r w : F}
    (hqua : (α ^ 4 + α * β * γ - β ^ 3) * (12 * r) ^ 2 -
      (2 * α ^ 3 * γ + 11 * α ^ 2 * β ^ 2 + β * γ ^ 2) * (12 * r) +
      (α * γ - 8 * β ^ 2) ^ 2 = 0)
    (hβ : β ≠ 0) (hr : r ≠ 0) (hD : 12 * (α * γ - β ^ 2) * r - γ ^ 2 ≠ 0) (hw : w ^ 2 = r) :
    let s := (γ - 12 * α * r) / (6 * β)
    (6 * α * (s + 3 * w) - 8 * β) * (6 * α * (s - 3 * w) - 8 * β) ≠ 0 := by
  dsimp only; intro h0
  have h := heymann_denom_prod_eq hqua hβ hw; dsimp only at h
  rw [mul_assoc, h0, mul_zero] at h
  exact mul_ne_zero (mul_ne_zero (by norm_num) hr) hD h.symm

/-- Converse sum identity `heymannH1OfRS α β s w + heymannH2OfRS α β s w = 1`. -/
theorem heymannH1OfRS_add_heymannH2OfRS {α β γ r w : F}
    (hqua : (α ^ 4 + α * β * γ - β ^ 3) * (12 * r) ^ 2 -
      (2 * α ^ 3 * γ + 11 * α ^ 2 * β ^ 2 + β * γ ^ 2) * (12 * r) +
      (α * γ - 8 * β ^ 2) ^ 2 = 0)
    (hβ : β ≠ 0) (hr : r ≠ 0) (hD : 12 * (α * γ - β ^ 2) * r - γ ^ 2 ≠ 0) (hw : w ^ 2 = r) :
    let s := (γ - 12 * α * r) / (6 * β)
    heymannH1OfRS α β s w + heymannH2OfRS α β s w = 1 := by
  dsimp only
  have hden := heymann_denom_prod_ne_zero hqua hβ hr hD hw; dsimp only at hden
  set s := (γ - 12 * α * r) / (6 * β)
  have hnum_sub := heymann_beta_sq_mul_num_sum (α := α) (γ := γ) (r := r) hβ
  dsimp only at hnum_sub; rw [hqua, neg_zero] at hnum_sub
  have h0 := (mul_eq_zero.mp hnum_sub).resolve_left (pow_ne_zero 2 hβ)
  rw [heymannH1OfRS_def, heymannH2OfRS_def,
    div_add_div _ _ (left_ne_zero_of_mul hden) (right_ne_zero_of_mul hden), div_eq_one_iff_eq hden]
  change (-18 * r * (6 * α * s - 8 * β) * (3 * s ^ 2 + r) +
      324 * α * r * s * (s ^ 2 + 3 * r)) - ((6 * α * s - 8 * β) ^ 2 - 324 * α ^ 2 * r) = 0 at h0
  generalize (γ - 12 * α * r) / (6 * β) = s₀ at h0 ⊢
  rw [← hw] at h0
  linear_combination h0

/-- Converse product identity
`heymannH1OfRS α β s w * heymannH2OfRS α β s w = 432 * β * p ^ 3 * q ^ 3 / D`. -/
theorem heymannH1OfRS_mul_heymannH2OfRS {α β γ r w : F}
    (hqua : (α ^ 4 + α * β * γ - β ^ 3) * (12 * r) ^ 2 -
      (2 * α ^ 3 * γ + 11 * α ^ 2 * β ^ 2 + β * γ ^ 2) * (12 * r) +
      (α * γ - 8 * β ^ 2) ^ 2 = 0)
    (hβ : β ≠ 0) (hr : r ≠ 0) (hD : 12 * (α * γ - β ^ 2) * r - γ ^ 2 ≠ 0) (hw : w ^ 2 = r) :
    let s := (γ - 12 * α * r) / (6 * β)
    let p := (s + w) / 2
    let q := (s - w) / 2
    heymannH1OfRS α β s w * heymannH2OfRS α β s w =
      432 * β * p ^ 3 * q ^ 3 / (12 * (α * γ - β ^ 2) * r - γ ^ 2) := by
  dsimp only
  have hden_eq := heymann_denom_prod_eq hqua hβ hw
  have hden_ne := heymann_denom_prod_ne_zero hqua hβ hr hD hw
  dsimp only at hden_eq hden_ne
  set s := (γ - 12 * α * r) / (6 * β)
  rw [heymannH1OfRS_def, heymannH2OfRS_def, div_mul_div_comm, div_eq_div_iff hden_ne hD]
  have hnum : (-9 * (s + w) ^ 3 * w) * (9 * (s - w) ^ 3 * w) =
      -5184 * r * ((s + w) / 2) ^ 3 * ((s - w) / 2) ^ 3 := by rw [← hw]; ring
  rw [hnum]
  linear_combination -432 * ((s + w) / 2) ^ 3 * ((s - w) / 2) ^ 3 * hden_eq

/-- Under the converse parameterization hypotheses, $4 h_1 h_2 = \mathrm{heymannJ}$. -/
theorem four_mul_heymannH1OfRS_mul_heymannH2OfRS {α β γ r w : F}
    (hqua : (α ^ 4 + α * β * γ - β ^ 3) * (12 * r) ^ 2 -
      (2 * α ^ 3 * γ + 11 * α ^ 2 * β ^ 2 + β * γ ^ 2) * (12 * r) +
      (α * γ - 8 * β ^ 2) ^ 2 = 0)
    (hβ : β ≠ 0) (hr : r ≠ 0) (hD : 12 * (α * γ - β ^ 2) * r - γ ^ 2 ≠ 0) (hw : w ^ 2 = r) :
    let s := (γ - 12 * α * r) / (6 * β)
    4 * (heymannH1OfRS α β s w * heymannH2OfRS α β s w) = heymannJ α β γ r s := by
  dsimp only
  rw [heymannH1OfRS_mul_heymannH2OfRS hqua hβ hr hD hw, heymannJ_def]
  set s := (γ - 12 * α * r) / (6 * β)
  have hpq : (s + w) / 2 * ((s - w) / 2) = (s ^ 2 - r) / 4 := by rw [← hw]; ring
  congr 2
  calc 432 * β * ((s + w) / 2) ^ 3 * ((s - w) / 2) ^ 3
      = 432 * β * ((s + w) / 2 * ((s - w) / 2)) ^ 3 := by ring
    _ = 432 * β * ((s ^ 2 - r) / 4) ^ 3 := by rw [hpq]

/-- Rational square identity $\kappa(\alpha, \beta, r, s)^2 r = 1 - J(\alpha, \beta, \gamma, r, s)$
when $r$ solves Heymann's central quadratic equation with $\beta \neq 0$, $r \neq 0$, $D \neq 0$. -/
theorem heymannKappa_sq_mul {α β γ r : F}
    (hqua : (α ^ 4 + α * β * γ - β ^ 3) * (12 * r) ^ 2 -
      (2 * α ^ 3 * γ + 11 * α ^ 2 * β ^ 2 + β * γ ^ 2) * (12 * r) +
      (α * γ - 8 * β ^ 2) ^ 2 = 0)
    (hβ : β ≠ 0) (hr : r ≠ 0) (hD : 12 * (α * γ - β ^ 2) * r - γ ^ 2 ≠ 0) :
    let s := (γ - 12 * α * r) / (6 * β)
    heymannKappa α β r s ^ 2 * r = 1 - heymannJ α β γ r s := by
  dsimp only
  set s := (γ - 12 * α * r) / (6 * β)
  set D := 12 * (α * γ - β ^ 2) * r - γ ^ 2
  set den := (6 * α * s - 8 * β) ^ 2 - 324 * α ^ 2 * r
  set numS := -18 * r * (6 * α * s - 8 * β) * (3 * s ^ 2 + r) + 324 * α * r * s * (s ^ 2 + 3 * r)
  set numK := -18 * s * (6 * α * s - 8 * β) * (s ^ 2 + 3 * r) + 324 * α * r * (3 * s ^ 2 + r)
  have hden_rel : β * den = -12 * r * D := by
    have hid := heymann_beta_sq_mul_den_kappa (α := α) (γ := γ) (r := r) hβ
    dsimp only at hid; rw [hqua] at hid
    exact mul_left_cancel₀ hβ (by linear_combination hid)
  have hden_ne : den ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hden_rel
    exact mul_ne_zero (mul_ne_zero (by norm_num) hr) hD hden_rel.symm
  have hnumS_sub := heymann_beta_sq_mul_num_sum (α := α) (γ := γ) (r := r) hβ
  dsimp only at hnumS_sub; rw [hqua, neg_zero] at hnumS_sub
  have hnumS_eq : numS = den :=
    sub_eq_zero.mp ((mul_eq_zero.mp hnumS_sub).resolve_left (pow_ne_zero 2 hβ))
  have halg : numS ^ 2 - numK ^ 2 * r = -324 * (s ^ 2 - r) ^ 3 * r * den := by
    dsimp only [numS, numK, den]; ring
  rw [hnumS_eq] at halg
  rw [heymannKappa_def, heymannJ_eq, div_pow, div_mul_eq_mul_div, eq_sub_iff_add_eq,
    div_add_div _ _ (pow_ne_zero 2 hden_ne) hD,
    div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero 2 hden_ne) hD)]
  change numK ^ 2 * r * D + den ^ 2 * (27 * β * (s ^ 2 - r) ^ 3) = den ^ 2 * D
  linear_combination -D * halg + 27 * (s ^ 2 - r) ^ 3 * den * hden_rel

/-- Converse recovery theorem: if $(\alpha, \beta, \gamma, r)$ solves Heymann's central quadratic
equation with $\beta \neq 0$, $r \neq 0$, $12 (\alpha \gamma - \beta^2) r - \gamma^2 \neq 0$, and
$s^2 \neq r$ for $s = (\gamma - 12 \alpha r) / (6 \beta)$, then for $w^2 = r$,
`heymannAlpha`, `heymannBeta`, `heymannGamma` recover $(\alpha, \beta, \gamma)$ with
$h_1 \neq 0$ and $h_2 \neq 0$. -/
theorem heymann_converse_recovery {α β γ r w : F}
    (hqua : (α ^ 4 + α * β * γ - β ^ 3) * (12 * r) ^ 2 -
      (2 * α ^ 3 * γ + 11 * α ^ 2 * β ^ 2 + β * γ ^ 2) * (12 * r) +
      (α * γ - 8 * β ^ 2) ^ 2 = 0)
    (hβ : β ≠ 0) (hr : r ≠ 0) (hD : 12 * (α * γ - β ^ 2) * r - γ ^ 2 ≠ 0) (hw : w ^ 2 = r)
    (hsr : ((γ - 12 * α * r) / (6 * β)) ^ 2 ≠ r) :
    let s := (γ - 12 * α * r) / (6 * β)
    let p := (s + w) / 2
    let q := (s - w) / 2
    let h₁ := heymannH1OfRS α β s w
    let h₂ := heymannH2OfRS α β s w
    h₁ ≠ 0 ∧ h₂ ≠ 0 ∧
      heymannAlpha p q h₁ h₂ = α ∧ heymannBeta p q h₁ h₂ = β ∧ heymannGamma p q h₁ h₂ = γ := by
  dsimp only
  have hden := heymann_denom_prod_ne_zero hqua hβ hr hD hw; dsimp only at hden
  set s := (γ - 12 * α * r) / (6 * β)
  have hd1 : 6 * α * (s + 3 * w) - 8 * β ≠ 0 := left_ne_zero_of_mul hden
  have hd2 : 6 * α * (s - 3 * w) - 8 * β ≠ 0 := right_ne_zero_of_mul hden
  have hw0 : w ≠ 0 := by rintro rfl; rw [zero_pow (by positivity)] at hw; exact hr hw.symm
  have hsw_prod : (s + w) * (s - w) ≠ 0 := fun h0 ↦ hsr (by linear_combination h0 + hw)
  have hsw1 : s + w ≠ 0 := left_ne_zero_of_mul hsw_prod
  have hsw2 : s - w ≠ 0 := right_ne_zero_of_mul hsw_prod
  have hh1 : heymannH1OfRS α β s w ≠ 0 := by
    rw [heymannH1OfRS_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hsw1)) hw0) hd1
  have hh2 : heymannH2OfRS α β s w ≠ 0 := by
    rw [heymannH2OfRS_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hsw2)) hw0) hd2
  have hu : ((s + w) / 2) ^ 3 * (heymannH1OfRS α β s w)⁻¹ =
      -(6 * α * (s + 3 * w) - 8 * β) / (72 * w) := by
    rw [heymannH1OfRS_def, inv_div]; field_simp; ring
  have hv : ((s - w) / 2) ^ 3 * (heymannH2OfRS α β s w)⁻¹ =
      (6 * α * (s - 3 * w) - 8 * β) / (72 * w) := by
    rw [heymannH2OfRS_def, inv_div]; field_simp; ring
  refine ⟨hh1, hh2, by rw [heymannAlpha_def, hu, hv]; field_simp; ring,
    by rw [heymannBeta_def, hu, hv]; field_simp; ring, ?_⟩
  rw [heymannGamma_def, hu, hv]
  have hgamma_lin : 12 * α * w ^ 2 + 6 * β * s = γ := by rw [hw]; dsimp only [s]; field_simp; ring
  calc -6 * (-(6 * α * (s + 3 * w) - 8 * β) / (72 * w) *
          (((s + w) / 2) ^ 2 - 5 * ((s + w) / 2) * ((s - w) / 2) + 10 * ((s - w) / 2) ^ 2) +
        (6 * α * (s - 3 * w) - 8 * β) / (72 * w) *
          (10 * ((s + w) / 2) ^ 2 - 5 * ((s + w) / 2) * ((s - w) / 2) + ((s - w) / 2) ^ 2))
      = 12 * α * w ^ 2 + 6 * β * s := by field_simp; ring
    _ = γ := hgamma_lin

/-- When $h_1 = 1 / 2$ and $h_2 = 1 / 2$, $2 (p + q)$ is a root of the principal quintic
parameterized by `heymannAlpha`, `heymannBeta`, `heymannGamma`. -/
theorem eval_two_mul_add_heymann_half_eq_zero (p q : F) :
    (principalQuintic (heymannAlpha p q (1 / 2) (1 / 2))
      (heymannBeta p q (1 / 2) (1 / 2))
      (heymannGamma p q (1 / 2) (1 / 2))).eval (2 * (p + q)) = 0 := by
  have hh : (1 / 2 : F) ≠ 0 := by norm_num
  have he : (heymannEtaPoly (1 / 2 : F)).eval 2 = 0 := by rw [eval_heymannEtaPoly]; norm_num
  rw [show 2 * (p + q) = p * 2 + q * 2 by ring]
  exact eval_principalQuintic_heymann_eq_zero hh hh (by norm_num) he he

/-- Non-degeneracy at $J = 1$: if $(\alpha, \beta, \gamma, r)$ solves Heymann's central quadratic
equation with $\beta \neq 0$, $r \neq 0$, $D \neq 0$, and `heymannJ α β γ r s = 1`, then $2 s$ is
a root of `principalQuintic α β γ`. -/
theorem eval_two_mul_s_of_heymannJ_eq_one {α β γ r : F}
    (hqua : (α ^ 4 + α * β * γ - β ^ 3) * (12 * r) ^ 2 -
      (2 * α ^ 3 * γ + 11 * α ^ 2 * β ^ 2 + β * γ ^ 2) * (12 * r) +
      (α * γ - 8 * β ^ 2) ^ 2 = 0)
    (hβ : β ≠ 0) (hr : r ≠ 0) (hD : 12 * (α * γ - β ^ 2) * r - γ ^ 2 ≠ 0)
    (hJ : heymannJ α β γ r ((γ - 12 * α * r) / (6 * β)) = 1) :
    (principalQuintic α β γ).eval (2 * ((γ - 12 * α * r) / (6 * β))) = 0 := by
  set s := (γ - 12 * α * r) / (6 * β)
  set D := 12 * (α * γ - β ^ 2) * r - γ ^ 2
  have hkap_sq := heymannKappa_sq_mul hqua hβ hr hD; dsimp only at hkap_sq
  rw [hJ, sub_self] at hkap_sq
  have hkap0 : heymannKappa α β r s = 0 :=
    eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hkap_sq).resolve_right hr)
  have hden_ne : (6 * α * s - 8 * β) ^ 2 - 324 * α ^ 2 * r ≠ 0 := fun h0 ↦ by
    have hid := heymann_beta_sq_mul_den_kappa (α := α) (γ := γ) (r := r) hβ
    dsimp only at hid; rw [h0, mul_zero, zero_add, hqua] at hid
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hβ) hr) hD hid
  rw [heymannKappa_def, div_eq_zero_iff] at hkap0
  have hE_kap : -3 * α * (s ^ 4 - 6 * s ^ 2 * r - 3 * r ^ 2) +
      4 * β * s * (s ^ 2 + 3 * r) = 0 := by linear_combination 1 / 36 * hkap0.resolve_right hden_ne
  have hgamma : γ = 12 * α * r + 6 * β * s := by dsimp only [s]; field_simp; ring
  have hD_eq : D = -12 * β * (6 * α * r * s + 3 * β * s ^ 2 + β * r) := by
    dsimp only [D]; rw [hgamma]; ring
  have hJ_eq := hJ; rw [heymannJ_eq, div_eq_one_iff_eq hD] at hJ_eq
  have hE_J : 9 * (s ^ 2 - r) ^ 3 + 4 * (6 * α * r * s + 3 * β * s ^ 2 + β * r) = 0 :=
    mul_left_cancel₀ hβ (by linear_combination 1 / 3 * hJ_eq + 1 / 3 * hD_eq)
  have hsr_ne : (s ^ 2 - r) ^ 3 ≠ 0 := fun h0 ↦
    hD (by rw [h0, mul_zero] at hJ_eq; exact hJ_eq.symm)
  rw [eval_principalQuintic, hgamma]
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (9 : F) ≠ 0) hsr_ne)
  linear_combination 32 * s ^ 5 * hE_J + 4 * (-15 * s ^ 4 + 10 * s ^ 2 * r - 3 * r ^ 2) * hE_kap

/-- Existence of a valid non-degenerate root $r \in F$ of Heymann's central quadratic equation for
any irreducible principal quintic over $F$ with $\beta \neq 0$,
$\alpha^4 + \alpha \beta \gamma - \beta^3 \neq 0$, and square discriminant core in $F$. -/
theorem exists_heymann_valid_root {α β γ : F}
    (hirr : Irreducible (principalQuintic α β γ))
    (hβ : β ≠ 0) (hA : α ^ 4 + α * β * γ - β ^ 3 ≠ 0)
    (hsq : IsSquare (principalQuinticDiscrCore α β γ)) :
    ∃ r : F,
      (α ^ 4 + α * β * γ - β ^ 3) * (12 * r) ^ 2 -
        (2 * α ^ 3 * γ + 11 * α ^ 2 * β ^ 2 + β * γ ^ 2) * (12 * r) +
        (α * γ - 8 * β ^ 2) ^ 2 = 0 ∧
      r ≠ 0 ∧
      12 * (α * γ - β ^ 2) * r - γ ^ 2 ≠ 0 ∧
      ((γ - 12 * α * r) / (6 * β)) ^ 2 ≠ r ∧
      heymannJ α β γ r ((γ - 12 * α * r) / (6 * β)) ≠ 0 ∧
      heymannJ α β γ r ((γ - 12 * α * r) / (6 * β)) ≠ 1 ∧
      heymannKappa α β r ((γ - 12 * α * r) / (6 * β)) ≠ 0 := by
  have hγ : γ ≠ 0 := by
    rintro rfl
    have hfac : principalQuintic α β 0 = X * (X ^ 4 + C (5 * α) * X + C (5 * β)) := by
      simp only [principalQuintic, C_0]; ring
    rcases hirr.isUnit_or_isUnit hfac with hu | hu
    · exact absurd (natDegree_eq_zero_of_isUnit hu) (by simp)
    · have hdeg4 : (X ^ 4 + C (5 * α) * X + C (5 * β) : F[X]).natDegree = 4 := by compute_degree!
      exact absurd (natDegree_eq_zero_of_isUnit hu) (by omega)
  have hcore_ne : principalQuinticDiscrCore α β γ ≠ 0 :=
    (separable_principalQuintic_iff α β γ).mp hirr.separable
  rcases hsq with ⟨d, hd⟩
  have hd_ne : d ≠ 0 := by rintro rfl; rw [mul_zero] at hd; exact hcore_ne hd
  set A := α ^ 4 + α * β * γ - β ^ 3
  set B := 2 * α ^ 3 * γ + 11 * α ^ 2 * β ^ 2 + β * γ ^ 2
  set C₀ := (α * γ - 8 * β ^ 2) ^ 2
  have hqdisc : B ^ 2 - 4 * A * C₀ = (β * d) ^ 2 :=
    (heymann_quadratic_discr α β γ).trans (by rw [hd]; ring)
  have h24A : 24 * A ≠ 0 := mul_ne_zero (by norm_num) hA
  set r₁ := (B + β * d) / (24 * A)
  set r₂ := (B - β * d) / (24 * A)
  have hr12_ne : r₁ ≠ r₂ := fun heq ↦ by
    dsimp only [r₁, r₂] at heq; rw [div_eq_div_iff h24A h24A] at heq
    have hsub := sub_eq_zero.mpr (mul_right_cancel₀ h24A heq)
    exact mul_ne_zero (by norm_num) (mul_ne_zero hβ hd_ne)
      (by linear_combination hsub : 2 * (β * d) = 0)
  have hqua_of_pm : ∀ u : F, u ^ 2 = (β * d) ^ 2 →
      A * (12 * ((B + u) / (24 * A))) ^ 2 - B * (12 * ((B + u) / (24 * A))) + C₀ = 0 := by
    intro u hu
    have h12 : 12 * ((B + u) / (24 * A)) = (B + u) / (2 * A) := by field_simp; ring
    have h2A : 2 * A ≠ 0 := mul_ne_zero (by norm_num) hA
    rw [h12]; apply mul_left_cancel₀ (pow_ne_zero 2 h2A)
    calc (2 * A) ^ 2 * (A * ((B + u) / (2 * A)) ^ 2 - B * ((B + u) / (2 * A)) + C₀)
        = A * (2 * A * ((B + u) / (2 * A))) ^ 2 - 2 * A * B * (2 * A * ((B + u) / (2 * A))) +
            4 * A ^ 2 * C₀ := by ring
      _ = A * (B + u) ^ 2 - 2 * A * B * (B + u) + 4 * A ^ 2 * C₀ := by
            rw [mul_div_cancel₀ _ h2A]
      _ = (2 * A) ^ 2 * 0 := by linear_combination A * hu - A * hqdisc
  have hqua₁ : A * (12 * r₁) ^ 2 - B * (12 * r₁) + C₀ = 0 := hqua_of_pm (β * d) rfl
  have hqua₂ : A * (12 * r₂) ^ 2 - B * (12 * r₂) + C₀ = 0 := by
    simpa only [r₂, sub_eq_add_neg] using hqua_of_pm (-(β * d)) (neg_sq _)
  have hbad_dichot : ∀ r : F,
      A * (12 * r) ^ 2 - B * (12 * r) + C₀ = 0 →
      (r = 0 ∨ 12 * (α * γ - β ^ 2) * r - γ ^ 2 = 0 ∨ ((γ - 12 * α * r) / (6 * β)) ^ 2 = r) →
      (α * γ = 8 * β ^ 2 ∧ r = 0) ∨ (3 * α * γ = 4 * β ^ 2 ∧ 4 * β ^ 2 * r = γ ^ 2) := by
    intro r hq hr_bad
    rcases hr_bad with rfl | hD0 | hsr0
    · simp only [C₀, mul_zero, zero_pow (by positivity : 2 ≠ 0), sub_zero, zero_add,
        sq_eq_zero_iff, sub_eq_zero] at hq
      exact Or.inl ⟨hq, rfl⟩
    · right
      have hcube_id :
          (α * γ - β ^ 2) ^ 2 * (A * (12 * r) ^ 2 - B * (12 * r) + C₀) +
            β ^ 2 * (3 * α * γ - 4 * β ^ 2) ^ 3 =
          (12 * (α * γ - β ^ 2) * r - γ ^ 2) *
            (A * ((α * γ - β ^ 2) * (12 * r) + γ ^ 2) - (α * γ - β ^ 2) * B) := by
        dsimp only [A, B, C₀]; ring
      rw [hq, hD0, mul_zero, zero_add, zero_mul] at hcube_id
      have h34 : 3 * α * γ = 4 * β ^ 2 := sub_eq_zero.mp
        (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hcube_id).resolve_left (pow_ne_zero 2 hβ)))
      exact ⟨h34, by linear_combination hD0 - 4 * r * h34⟩
    · right
      set s := (γ - 12 * α * r) / (6 * β)
      have hgamma_s : γ = 12 * α * s ^ 2 + 6 * β * s := by
        rw [hsr0]; dsimp only [s]; field_simp; ring
      have hq_fac : -32 * β ^ 2 * (3 * α * s + 2 * β) * (9 * s ^ 4 + 3 * α * s - β) = 0 := by
        calc -32 * β ^ 2 * (3 * α * s + 2 * β) * (9 * s ^ 4 + 3 * α * s - β)
            = A * (12 * r) ^ 2 - B * (12 * r) + C₀ := by
                dsimp only [A, B, C₀]; rw [← hsr0, hgamma_s]; ring
          _ = 0 := hq
      rcases mul_eq_zero.mp hq_fac with h1 | h9
      · have h32 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hβ))
        have hgs : γ = -2 * β * s := by linear_combination hgamma_s + 4 * s * h32
        exact ⟨by linear_combination 3 * α * hgs - 2 * β * h32,
          by linear_combination -4 * β ^ 2 * hsr0 - (γ - 2 * β * s) * hgs⟩
      · exfalso
        have hbeta_eq : β = 9 * s ^ 4 + 3 * α * s := by linear_combination -h9
        have hpq_fac : principalQuintic α β γ =
            (X ^ 2 + C (3 * s) * X + C (6 * s ^ 2)) *
              (X ^ 3 - C (3 * s) * X ^ 2 + C (3 * s ^ 2) * X + C (9 * s ^ 3 + 5 * α)) := by
          simp only [principalQuintic, hgamma_s, hbeta_eq, map_add, map_mul, map_pow, map_ofNat]
          ring
        rcases hirr.isUnit_or_isUnit hpq_fac with hu | hu
        · have hdeg2 : (X ^ 2 + C (3 * s) * X + C (6 * s ^ 2) : F[X]).natDegree = 2 := by
            compute_degree!
          exact absurd (natDegree_eq_zero_of_isUnit hu) (by omega)
        · have hdeg3 : (X ^ 3 - C (3 * s) * X ^ 2 + C (3 * s ^ 2) * X +
              C (9 * s ^ 3 + 5 * α) : F[X]).natDegree = 3 := by compute_degree!
          exact absurd (natDegree_eq_zero_of_isUnit hu) (by omega)
  have hnot_both : ¬ ((r₁ = 0 ∨ 12 * (α * γ - β ^ 2) * r₁ - γ ^ 2 = 0 ∨
        ((γ - 12 * α * r₁) / (6 * β)) ^ 2 = r₁) ∧
      (r₂ = 0 ∨ 12 * (α * γ - β ^ 2) * r₂ - γ ^ 2 = 0 ∨
        ((γ - 12 * α * r₂) / (6 * β)) ^ 2 = r₂)) := by
    rintro ⟨hb₁, hb₂⟩
    rcases hbad_dichot r₁ hqua₁ hb₁ with ⟨hag₁, hr₁0⟩ | ⟨hag₁, hr₁eq⟩ <;>
      rcases hbad_dichot r₂ hqua₂ hb₂ with ⟨hag₂, hr₂0⟩ | ⟨hag₂, hr₂eq⟩
    · exact hr12_ne (hr₁0.trans hr₂0.symm)
    · exact pow_ne_zero 2 hβ (by linear_combination -3 / 20 * hag₁ + 1 / 20 * hag₂)
    · exact pow_ne_zero 2 hβ (by linear_combination 1 / 20 * hag₁ - 3 / 20 * hag₂)
    · exact hr12_ne (mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hβ))
        (hr₁eq.trans hr₂eq.symm))
  obtain ⟨r, hqua, hr_ne, hD_ne, hsr_ne⟩ : ∃ r : F,
      A * (12 * r) ^ 2 - B * (12 * r) + C₀ = 0 ∧ r ≠ 0 ∧
      12 * (α * γ - β ^ 2) * r - γ ^ 2 ≠ 0 ∧ ((γ - 12 * α * r) / (6 * β)) ^ 2 ≠ r := by
    by_cases hb₁ : r₁ = 0 ∨ 12 * (α * γ - β ^ 2) * r₁ - γ ^ 2 = 0 ∨
        ((γ - 12 * α * r₁) / (6 * β)) ^ 2 = r₁
    · have hb₂ : ¬ (r₂ = 0 ∨ 12 * (α * γ - β ^ 2) * r₂ - γ ^ 2 = 0 ∨
          ((γ - 12 * α * r₂) / (6 * β)) ^ 2 = r₂) := fun h ↦ hnot_both ⟨hb₁, h⟩
      push Not at hb₂; exact ⟨r₂, hqua₂, hb₂.1, hb₂.2.1, hb₂.2.2⟩
    · push Not at hb₁; exact ⟨r₁, hqua₁, hb₁.1, hb₁.2.1, hb₁.2.2⟩
  set s := (γ - 12 * α * r) / (6 * β)
  have hJ_ne_zero : heymannJ α β γ r s ≠ 0 := by
    rw [heymannJ_eq]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) hβ) (pow_ne_zero 3 (sub_ne_zero.mpr hsr_ne))) hD_ne
  have hJ_ne_one : heymannJ α β γ r s ≠ 1 := fun hJ1 ↦ by
    have hroot := eval_two_mul_s_of_heymannJ_eq_one hqua hβ hr_ne hD_ne hJ1
    rcases dvd_iff_isRoot.mpr hroot with ⟨q, hq_fac⟩
    rcases hirr.isUnit_or_isUnit hq_fac with hu | hu
    · exact absurd (natDegree_eq_zero_of_isUnit hu) (by rw [natDegree_X_sub_C]; norm_num)
    · have hdeg5 := natDegree_principalQuintic α β γ
      rw [hq_fac, natDegree_mul (X_sub_C_ne_zero _) hu.ne_zero, natDegree_X_sub_C,
        natDegree_eq_zero_of_isUnit hu] at hdeg5
      omega
  have hkap_ne : heymannKappa α β r s ≠ 0 := fun hkap0 ↦ by
    have hksq := heymannKappa_sq_mul hqua hβ hr_ne hD_ne; dsimp only at hksq
    rw [hkap0, zero_pow (by positivity), zero_mul] at hksq
    exact hJ_ne_one (sub_eq_zero.mp hksq.symm).symm
  exact ⟨r, hqua, hr_ne, hD_ne, hsr_ne, hJ_ne_zero, hJ_ne_one, hkap_ne⟩

end ConverseCharZero

end ConverseParameterMap

/-! ### 5. The Five-Root Factorization Theorem -/

section FiveRootFactorization

variable {E : Type*} [Field E]

private def esymm1Five (v : Fin 5 → E) : E := v 0 + v 1 + v 2 + v 3 + v 4
private def esymm2Five (v : Fin 5 → E) : E :=
  v 0 * v 1 + v 0 * v 2 + v 0 * v 3 + v 0 * v 4 + v 1 * v 2 + v 1 * v 3 + v 1 * v 4 +
    v 2 * v 3 + v 2 * v 4 + v 3 * v 4
private def esymm3Five (v : Fin 5 → E) : E :=
  v 0 * v 1 * v 2 + v 0 * v 1 * v 3 + v 0 * v 1 * v 4 + v 0 * v 2 * v 3 + v 0 * v 2 * v 4 +
    v 0 * v 3 * v 4 + v 1 * v 2 * v 3 + v 1 * v 2 * v 4 + v 1 * v 3 * v 4 + v 2 * v 3 * v 4
private def esymm4Five (v : Fin 5 → E) : E :=
  v 0 * v 1 * v 2 * v 3 + v 0 * v 1 * v 2 * v 4 + v 0 * v 1 * v 3 * v 4 +
    v 0 * v 2 * v 3 * v 4 + v 1 * v 2 * v 3 * v 4
private def esymm5Five (v : Fin 5 → E) : E := v 0 * v 1 * v 2 * v 3 * v 4

private theorem prod_fin_five_X_sub_C_expand (v : Fin 5 → E) :
    ∏ i : Fin 5, (X - C (v i)) =
      X ^ 5 - C (esymm1Five v) * X ^ 4 + C (esymm2Five v) * X ^ 3 -
        C (esymm3Five v) * X ^ 2 + C (esymm4Five v) * X - C (esymm5Five v) := by
  rw [Fin.prod_univ_five, esymm1Five, esymm2Five, esymm3Five, esymm4Five, esymm5Five]
  simp only [map_add, map_mul]; ring

private theorem sum_pow_of_prod_fin_five_X_sub_C {v : Fin 5 → E} {c₂ c₁ c₀ : E}
    (hprod : ∏ i : Fin 5, (X - C (v i)) = X ^ 5 + C c₂ * X ^ 2 + C c₁ * X + C c₀) :
    (∑ i : Fin 5, v i) = 0 ∧ (∑ i : Fin 5, v i ^ 2) = 0 ∧
      (∑ i : Fin 5, v i ^ 3) = -3 * c₂ ∧ (∑ i : Fin 5, v i ^ 4) = -4 * c₁ := by
  rw [prod_fin_five_X_sub_C_expand] at hprod
  have he₁ : esymm1Five v = 0 := neg_eq_zero.mp (by simpa using congr_arg (fun p ↦ p.coeff 4) hprod)
  have he₂ : esymm2Five v = 0 := by simpa using congr_arg (fun p ↦ p.coeff 3) hprod
  have he₃ : -esymm3Five v = c₂ := by simpa using congr_arg (fun p ↦ p.coeff 2) hprod
  have he₄ : esymm4Five v = c₁ := by simpa using congr_arg (fun p ↦ p.coeff 1) hprod
  set s₂ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2
  set s₃ := v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 + v 3 ^ 3 + v 4 ^ 3
  set s₄ := v 0 ^ 4 + v 1 ^ 4 + v 2 ^ 4 + v 3 ^ 4 + v 4 ^ 4
  have hn2 : s₂ = esymm1Five v * esymm1Five v - 2 * esymm2Five v := by
    dsimp only [s₂, esymm1Five, esymm2Five]; ring
  have hn3 : s₃ = esymm1Five v * s₂ - esymm2Five v * esymm1Five v + 3 * esymm3Five v := by
    dsimp only [s₂, s₃, esymm1Five, esymm2Five, esymm3Five]; ring
  have hn4 : s₄ = esymm1Five v * s₃ - esymm2Five v * s₂ + esymm3Five v * esymm1Five v -
      4 * esymm4Five v := by
    dsimp only [s₂, s₃, s₄, esymm1Five, esymm2Five, esymm3Five, esymm4Five]; ring
  have hs₂ : s₂ = 0 := by rw [hn2, he₁, he₂]; ring
  have hs₃ : s₃ = -3 * c₂ := by rw [hn3, he₁, he₂]; linear_combination -3 * he₃
  have hs₄ : s₄ = -4 * c₁ := by rw [hn4, he₁, he₂, he₄]; ring
  simp only [Fin.sum_univ_five]
  exact ⟨he₁, hs₂, hs₃, hs₄⟩

/-- When $h_1 + h_2 = 1$, $h_1 \neq 0$, $h_2 \neq 0$, and $\eta_1 : \mathrm{Fin}\, 5 \to E$ lists
the five roots of $X^5 - \frac{10}{h_1} X^2 + \frac{15}{h_1} X - \frac{6}{h_1}$, none of the roots
$\eta_1(\nu)$ equals $1$. -/
theorem eta_ne_one_of_prod_X_sub_C {h₁ h₂ : E} {η₁ : Fin 5 → E}
    (hh : h₁ + h₂ = 1) (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (hη₁ : ∏ ν : Fin 5, (X - C (η₁ ν)) =
      X ^ 5 - C (10 / h₁) * X ^ 2 + C (15 / h₁) * X - C (6 / h₁)) :
    ∀ ν : Fin 5, η₁ ν ≠ 1 := by
  intro ν h1
  have hev := congr_arg (eval (1 : E)) hη₁
  rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ ν) (by simp [h1])] at hev
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, one_pow, mul_one] at hev
  have hh2_eq : 1 - 10 / h₁ + 15 / h₁ - 6 / h₁ = -h₂ / h₁ := by
    have hh2' : h₂ = 1 - h₁ := by linear_combination hh
    rw [hh2']; field_simp; ring
  rw [hh2_eq] at hev
  exact div_ne_zero (neg_ne_zero.mpr hh₂) hh₁ hev.symm

variable [CharZero E]

private theorem prod_fin_five_X_sub_C_of_sum_eq_zero {v : Fin 5 → E}
    (hs1 : (∑ i : Fin 5, v i) = 0) (hs2 : (∑ i : Fin 5, v i ^ 2) = 0) :
    ∏ i : Fin 5, (X - C (v i)) =
      X ^ 5 - C ((∑ i : Fin 5, v i ^ 3) / 3) * X ^ 2 -
        C ((∑ i : Fin 5, v i ^ 4) / 4) * X - C ((∑ i : Fin 5, v i ^ 5) / 5) := by
  rw [prod_fin_five_X_sub_C_expand]
  simp only [Fin.sum_univ_five] at hs1 hs2 ⊢
  change esymm1Five v = 0 at hs1
  set s₂ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2
  set s₃ := v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 + v 3 ^ 3 + v 4 ^ 3
  set s₄ := v 0 ^ 4 + v 1 ^ 4 + v 2 ^ 4 + v 3 ^ 4 + v 4 ^ 4
  set s₅ := v 0 ^ 5 + v 1 ^ 5 + v 2 ^ 5 + v 3 ^ 5 + v 4 ^ 5
  have hn2 : 2 * esymm2Five v = esymm1Five v * esymm1Five v - s₂ := by
    dsimp only [s₂, esymm1Five, esymm2Five]; ring
  have hn3 : 3 * esymm3Five v = s₃ - esymm1Five v * s₂ + esymm2Five v * esymm1Five v := by
    dsimp only [s₂, s₃, esymm1Five, esymm2Five, esymm3Five]; ring
  have hn4 : 4 * esymm4Five v = esymm1Five v * s₃ - esymm2Five v * s₂ +
      esymm3Five v * esymm1Five v - s₄ := by
    dsimp only [s₂, s₃, s₄, esymm1Five, esymm2Five, esymm3Five, esymm4Five]; ring
  have hn5 : 5 * esymm5Five v = s₅ - esymm1Five v * s₄ + esymm2Five v * s₃ -
      esymm3Five v * s₂ + esymm4Five v * esymm1Five v := by
    dsimp only [s₂, s₃, s₄, s₅, esymm1Five, esymm2Five, esymm3Five, esymm4Five, esymm5Five]; ring
  have he₂ : esymm2Five v = 0 := by rw [hs1, hs2] at hn2; linear_combination 1 / 2 * hn2
  have he₃ : esymm3Five v = s₃ / 3 := by rw [hs1, hs2] at hn3; linear_combination 1 / 3 * hn3
  have he₄ : esymm4Five v = -(s₄ / 4) := by rw [hs1, hs2] at hn4; linear_combination 1 / 4 * hn4
  have he₅ : esymm5Five v = s₅ / 5 := by rw [hs1, hs2, he₂] at hn5; linear_combination 1 / 5 * hn5
  rw [hs1, he₂, he₃, he₄, he₅, C_0, C_neg]; ring

/-- Five-root factorization theorem for Heymann's resolvents: over any characteristic-zero field
$E$, if $h_1 + h_2 = 1$ with $h_1 \neq 0$, $h_2 \neq 0$, and $\eta_1 : \mathrm{Fin}\, 5 \to E$
factors $X^5 - \frac{10}{h_1} X^2 + \frac{15}{h_1} X - \frac{6}{h_1}$, then
$\eta_2(\nu) = \frac{\eta_1(\nu)}{\eta_1(\nu) - 1}$ factors
$X^5 - \frac{10}{h_2} X^2 + \frac{15}{h_2} X - \frac{6}{h_2}$ and
$y(\nu) = p \eta_1(\nu) + q \eta_2(\nu)$ factors `principalQuintic (heymannAlpha p q h₁ h₂)
(heymannBeta p q h₁ h₂) (heymannGamma p q h₁ h₂)`. -/
theorem prod_X_sub_C_heymann_roots {h₁ h₂ p q : E} {η₁ : Fin 5 → E}
    (hh : h₁ + h₂ = 1) (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (hη₁ : ∏ ν : Fin 5, (X - C (η₁ ν)) =
      X ^ 5 - C (10 / h₁) * X ^ 2 + C (15 / h₁) * X - C (6 / h₁)) :
    let η₂ : Fin 5 → E := fun ν ↦ η₁ ν / (η₁ ν - 1)
    let y : Fin 5 → E := fun ν ↦ p * η₁ ν + q * η₂ ν
    (∏ ν : Fin 5, (X - C (η₂ ν)) =
        X ^ 5 - C (10 / h₂) * X ^ 2 + C (15 / h₂) * X - C (6 / h₂)) ∧
      (∏ ν : Fin 5, (X - C (y ν)) =
        principalQuintic (heymannAlpha p q h₁ h₂) (heymannBeta p q h₁ h₂)
          (heymannGamma p q h₁ h₂)) := by
  dsimp only
  set η₂ : Fin 5 → E := fun ν ↦ η₁ ν / (η₁ ν - 1)
  set y : Fin 5 → E := fun ν ↦ p * η₁ ν + q * η₂ ν
  have hne1 : ∀ ν : Fin 5, η₁ ν ≠ 1 := eta_ne_one_of_prod_X_sub_C hh hh₁ hh₂ hη₁
  have hsymm : ∀ ν : Fin 5, η₁ ν * η₂ ν = η₁ ν + η₂ ν := fun ν ↦ by
    have hsub : η₁ ν - 1 ≠ 0 := sub_ne_zero.mpr (hne1 ν)
    dsimp only [η₂]; field_simp; ring
  have heval1 : ∀ ν : Fin 5, (heymannEtaPoly h₁).eval (η₁ ν) = 0 := fun ν ↦ by
    have hev := congr_arg (eval (η₁ ν)) hη₁
    rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ ν) (by simp)] at hev
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hev
    rw [eval_heymannEtaPoly]; field_simp at hev; linear_combination -hev
  have heval2 : ∀ ν : Fin 5, (heymannEtaPoly h₂).eval (η₂ ν) = 0 := fun ν ↦
    (eval_heymannEtaPoly_eq_zero_iff_of_mul_eq_add (hsymm ν) hh).mp (heval1 ν)
  have hh₁_ne_one : h₁ ≠ 1 := by rintro rfl; exact hh₂ (by linear_combination hh)
  have hdiscr_ne : (∏ ν : Fin 5, (X - C (η₁ ν))).discr ≠ 0 :=
    (monic_prod_X_sub_C η₁ univ).discr_ne_zero_iff.mpr
      (hη₁ ▸ separable_monic_heymannEtaPoly hh₁ hh₁_ne_one)
  rw [discr_prod_X_sub_C] at hdiscr_ne
  have hinj1 : Function.Injective η₁ := fun i j hij ↦ by
    by_contra hne
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hdiscr_ne (Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by simp [hij])))
    · exact hne rfl
    · exact hdiscr_ne (Finset.prod_eq_zero (Finset.mem_univ j)
        (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt) (by simp [hij])))
  have hinj2 : Function.Injective η₂ := fun i j hij ↦ by
    have hrec : ∀ ν : Fin 5, η₁ ν = η₂ ν / (η₂ ν - 1) := fun ν ↦ by
      have hsub : η₁ ν - 1 ≠ 0 := sub_ne_zero.mpr (hne1 ν)
      have hsub2 : η₂ ν - 1 = 1 / (η₁ ν - 1) := by dsimp only [η₂]; field_simp; ring
      rw [eq_div_iff (hsub2 ▸ one_div_ne_zero hsub)]; linear_combination hsymm ν
    exact hinj1 ((hrec i).trans (hij ▸ (hrec j).symm))
  set f₂ : E[X] := X ^ 5 - C (10 / h₂) * X ^ 2 + C (15 / h₂) * X - C (6 / h₂)
  have hf₂_mon : f₂.Monic := by
    have hdeg : (-C (10 / h₂) * X ^ 2 + C (15 / h₂) * X - C (6 / h₂) : E[X]).degree < 5 := by
      compute_degree!
    exact (show f₂ = X ^ 5 + (-C (10 / h₂) * X ^ 2 + C (15 / h₂) * X - C (6 / h₂)) by
      dsimp only [f₂]; ring) ▸ monic_X_pow_add hdeg
  have hf₂_deg : f₂.natDegree = 5 := by dsimp only [f₂]; compute_degree!
  have hdvd_f₂ : (∏ ν : Fin 5, (X - C (η₂ ν))) ∣ f₂ := by
    refine Fintype.prod_dvd_of_isRelPrime
      (fun i j hij ↦ (pairwise_coprime_X_sub_C hinj2 hij).isRelPrime) (fun ν ↦ ?_)
    rw [dvd_iff_isRoot, IsRoot.def]
    have he2 := heval2 ν; rw [eval_heymannEtaPoly] at he2
    dsimp only [f₂]; simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    field_simp; linear_combination he2
  rcases hdvd_f₂ with ⟨u, hu_eq⟩
  have hu_ne : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu_eq; exact hf₂_mon.ne_zero hu_eq
  have hdeg_p2 : (∏ ν : Fin 5, (X - C (η₂ ν))).natDegree = 5 := by simp
  have hu_deg : u.natDegree = 0 := by
    have h := hf₂_deg
    rw [hu_eq, natDegree_mul (monic_prod_X_sub_C η₂ univ).ne_zero hu_ne, hdeg_p2] at h; omega
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hu_deg
  have hc1 : c = 1 := by
    have hlc := congr_arg leadingCoeff hu_eq
    rwa [hf₂_mon.leadingCoeff, leadingCoeff_mul, (monic_prod_X_sub_C η₂ univ).leadingCoeff,
      leadingCoeff_C, one_mul, eq_comm] at hlc
  subst hc1; rw [C_1, mul_one] at hu_eq
  have hprod_η₂ : ∏ ν : Fin 5, (X - C (η₂ ν)) = f₂ := hu_eq.symm
  have hη₁_std : ∏ ν : Fin 5, (X - C (η₁ ν)) =
      X ^ 5 + C (-10 / h₁) * X ^ 2 + C (15 / h₁) * X + C (-6 / h₁) := by
    rw [hη₁]; simp only [neg_div, C_neg]; ring
  have hη₂_std : ∏ ν : Fin 5, (X - C (η₂ ν)) =
      X ^ 5 + C (-10 / h₂) * X ^ 2 + C (15 / h₂) * X + C (-6 / h₂) := by
    rw [hprod_η₂]; dsimp only [f₂]; simp only [neg_div, C_neg]; ring
  obtain ⟨hs1_1, hs1_2, hs1_3, hs1_4⟩ := sum_pow_of_prod_fin_five_X_sub_C hη₁_std
  obtain ⟨hs2_1, hs2_2, hs2_3, hs2_4⟩ := sum_pow_of_prod_fin_five_X_sub_C hη₂_std
  have hy_1 : (∑ ν : Fin 5, y ν) = 0 := by
    simp_rw [show ∀ ν, y ν = p * η₁ ν + q * η₂ ν from fun _ ↦ rfl, Finset.sum_add_distrib,
      ← Finset.mul_sum, hs1_1, hs2_1, mul_zero, add_zero]
  have hy_2 : (∑ ν : Fin 5, y ν ^ 2) = 0 := by
    have hsq_step : ∀ ν : Fin 5,
        y ν ^ 2 = p ^ 2 * η₁ ν ^ 2 + 2 * p * q * η₁ ν + 2 * p * q * η₂ ν + q ^ 2 * η₂ ν ^ 2 :=
      fun ν ↦ by dsimp only [y]; linear_combination 2 * p * q * hsymm ν
    simp_rw [hsq_step, Finset.sum_add_distrib, ← Finset.mul_sum, hs1_1, hs1_2, hs2_1, hs2_2,
      mul_zero, add_zero]
  have hy_3 : (∑ ν : Fin 5, y ν ^ 3) = -15 * heymannAlpha p q h₁ h₂ := by
    have hcub_step : ∀ ν : Fin 5,
        y ν ^ 3 = p ^ 3 * η₁ ν ^ 3 + q ^ 3 * η₂ ν ^ 3 +
          3 * p ^ 2 * q * η₁ ν ^ 2 + 3 * p * q ^ 2 * η₂ ν ^ 2 +
          (3 * p ^ 2 * q + 3 * p * q ^ 2) * η₁ ν + (3 * p ^ 2 * q + 3 * p * q ^ 2) * η₂ ν :=
      fun ν ↦ by
        dsimp only [y]
        linear_combination (3 * p ^ 2 * q * (η₁ ν + 1) + 3 * p * q ^ 2 * (η₂ ν + 1)) * hsymm ν
    simp_rw [hcub_step, Finset.sum_add_distrib, ← Finset.mul_sum, hs1_1, hs1_2, hs1_3,
      hs2_1, hs2_2, hs2_3]
    rw [heymannAlpha_def]; field_simp; ring
  have hy_4 : (∑ ν : Fin 5, y ν ^ 4) = -20 * heymannBeta p q h₁ h₂ := by
    have hpow4_step : ∀ ν : Fin 5,
        y ν ^ 4 = p ^ 4 * η₁ ν ^ 4 + 4 * p ^ 3 * q * η₁ ν ^ 3 +
          4 * p * q ^ 3 * η₂ ν ^ 3 + q ^ 4 * η₂ ν ^ 4 +
          (4 * p ^ 3 * q + 6 * p ^ 2 * q ^ 2) * η₁ ν ^ 2 +
          (4 * p * q ^ 3 + 6 * p ^ 2 * q ^ 2) * η₂ ν ^ 2 +
          (4 * p ^ 3 * q + 12 * p ^ 2 * q ^ 2 + 4 * p * q ^ 3) * η₁ ν +
          (4 * p ^ 3 * q + 12 * p ^ 2 * q ^ 2 + 4 * p * q ^ 3) * η₂ ν := fun ν ↦ by
      dsimp only [y]
      linear_combination
        (4 * p ^ 3 * q * (η₁ ν ^ 2 + η₁ ν + 1) +
          6 * p ^ 2 * q ^ 2 * (η₁ ν * η₂ ν + η₁ ν + η₂ ν + 2) +
          4 * p * q ^ 3 * (η₂ ν ^ 2 + η₂ ν + 1)) * hsymm ν
    simp_rw [hpow4_step, Finset.sum_add_distrib, ← Finset.mul_sum, hs1_1, hs1_2, hs1_3, hs1_4,
      hs2_1, hs2_2, hs2_3, hs2_4]
    rw [heymannBeta_def]; field_simp; ring
  have hy_5 : (∑ ν : Fin 5, y ν ^ 5) = -5 * heymannGamma p q h₁ h₂ := by
    set α := heymannAlpha p q h₁ h₂
    set β := heymannBeta p q h₁ h₂
    set γ := heymannGamma p q h₁ h₂
    have hy_root : ∀ ν : Fin 5, y ν ^ 5 = -(5 * α) * y ν ^ 2 + -(5 * β) * y ν + -γ := fun ν ↦ by
      have h0 := eval_principalQuintic_heymann_eq_zero (p := p) (q := q) hh₁ hh₂
        (hsymm ν) (heval1 ν) (heval2 ν)
      rw [eval_principalQuintic] at h0; dsimp only [y]; linear_combination h0
    simp_rw [hy_root, Finset.sum_add_distrib, ← Finset.mul_sum, hy_2, hy_1, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    ring
  refine ⟨hprod_η₂, ?_⟩
  rw [prod_fin_five_X_sub_C_of_sum_eq_zero hy_1 hy_2, hy_3, hy_4, hy_5, principalQuintic_def]
  have hca : (-15 * heymannAlpha p q h₁ h₂) / 3 = -(5 * heymannAlpha p q h₁ h₂) := by ring
  have hcb : (-20 * heymannBeta p q h₁ h₂) / 4 = -(5 * heymannBeta p q h₁ h₂) := by ring
  have hcg : (-5 * heymannGamma p q h₁ h₂) / 5 = -heymannGamma p q h₁ h₂ := by ring
  rw [hca, hcb, hcg, C_neg, C_neg, C_neg]; ring

end FiveRootFactorization

end Papers.arxiv_2102_01019
