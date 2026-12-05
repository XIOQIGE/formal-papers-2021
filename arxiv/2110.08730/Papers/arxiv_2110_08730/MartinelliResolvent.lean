module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo José Martinelli Biglia Andrade, "A
   general formula to solve quintic equation", arXiv:2110.08730 (v1),
   https://arxiv.org/abs/2110.08730. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree

/-!
# Martinelli's Degree-10 Resolvent Polynomial for Depressed Quintics

This module defines the depressed quintic polynomial $X^5 + C X^3 + D X^2 + E X + F$, the
quadratic and cubic factors $(X^2 - k X + n)$ and $(X^3 + k X^2 + l X + m)$, and Martinelli's
degree-10 resolvent polynomial in both its factored form and its expanded form over any
commutative ring `R`.

## Main declarations

* `Papers.arxiv_2110_08730.depressedQuintic`: the monic depressed quintic
  $X^5 + C X^3 + D X^2 + E X + F$.
* `Papers.arxiv_2110_08730.quadraticFactor`: the monic quadratic factor $X^2 - k X + n$.
* `Papers.arxiv_2110_08730.cubicFactor`: the monic cubic factor $X^3 + k X^2 + l X + m$.
* `Papers.arxiv_2110_08730.auxiliaryCubicFactor`: the specialized cubic $X^3 + k X^2 + k X + m$.
* `Papers.arxiv_2110_08730.quadraticFactor_mul_auxiliaryCubicFactor`: Table 1 expansion of
  $(X^2 - k X + n)(X^3 + k X^2 + k X + m)$.
* `Papers.arxiv_2110_08730.quadraticFactor_mul_cubicFactor`: Table 2 expansion of
  $(X^2 - k X + n)(X^3 + k X^2 + l X + m)$.
* `Papers.arxiv_2110_08730.depressedQuintic_eq_quadraticFactor_mul_cubicFactor_iff`:
  coefficient matching characterization of a quadratic-cubic splitting.
* `Papers.arxiv_2110_08730.martinelliFactoredPoly`: Martinelli's degree-10 resolvent in factored
  form.
* `Papers.arxiv_2110_08730.martinelliExpandedPoly`: Martinelli's degree-10 resolvent in expanded
  form.
* `Papers.arxiv_2110_08730.martinelliFactoredPoly_eq_martinelliExpandedPoly`: algebraic identity
  equating the factored and expanded forms over any commutative ring.

## Source correspondence

* `General_formula_to_solve_quintic_equation.tex`, Section 3, Equations (1)–(2) and Tables 1–2
  (lines 97–129), Equation (8) (lines 189–194), and Section 4, Equation (9) (lines 195–202)
  of `arXiv:2110.08730v1`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_08730

open Polynomial

public section

section Definitions

variable {R : Type*} [CommRing R]

/-- The monic depressed quintic polynomial $X^5 + C X^3 + D X^2 + E X + F$ over a commutative
ring `R`. -/
noncomputable def depressedQuintic (c d e f : R) : R[X] :=
  X ^ 5 + C c * X ^ 3 + C d * X ^ 2 + C e * X + C f

/-- The monic quadratic factor $X^2 - k X + n$ over a commutative ring `R`. -/
noncomputable def quadraticFactor (k n : R) : R[X] :=
  X ^ 2 - C k * X + C n

/-- The monic cubic factor $X^3 + k X^2 + l X + m$ over a commutative ring `R`. -/
noncomputable def cubicFactor (k l m : R) : R[X] :=
  X ^ 3 + C k * X ^ 2 + C l * X + C m

/-- The specialized auxiliary cubic factor $X^3 + k X^2 + k X + m$ used to derive the
coefficient differences in Martinelli's elimination step. -/
noncomputable def auxiliaryCubicFactor (k m : R) : R[X] :=
  cubicFactor k k m

/-- Martinelli's degree-10 resolvent polynomial in factored algebraic form over a commutative
ring `R`:
$$(2(X^5 + C X^3 + D X^2 + E X) - F)
  (13 X^5 + 6 C X^3 - 5 D X^2 + (-2 E + C^2) X + F - D C)
  - (X^4 + C X^2 + D X + E)(5 X^3 + C X - D)^2.$$ -/
noncomputable def martinelliFactoredPoly (c d e f : R) : R[X] :=
  (C 2 * (X ^ 5 + C c * X ^ 3 + C d * X ^ 2 + C e * X) - C f) *
      (C 13 * X ^ 5 + C (6 * c) * X ^ 3 - C (5 * d) * X ^ 2 +
        C (-2 * e + c ^ 2) * X + C (f - d * c)) -
    (X ^ 4 + C c * X ^ 2 + C d * X + C e) * (C 5 * X ^ 3 + C c * X - C d) ^ 2

/-- Martinelli's degree-10 resolvent polynomial in expanded form over a commutative ring `R`:
$$X^{10} + 3 C X^8 + D X^7 + (3 C^2 - 3 E) X^6 + (2 D C - 11 F) X^5
  + (C^3 - D^2 - 2 C E) X^4 + (D C^2 - 4 D E - 4 C F) X^3
  + (7 D F - C D^2 - 4 E^2 + E C^2) X^2 + (4 E F - F C^2 - D^3) X
  - F^2 + F D C - D^2 E.$$ -/
noncomputable def martinelliExpandedPoly (c d e f : R) : R[X] :=
  X ^ 10 + C (3 * c) * X ^ 8 + C d * X ^ 7 + C (3 * c ^ 2 - 3 * e) * X ^ 6 +
    C (2 * d * c - 11 * f) * X ^ 5 + C (c ^ 3 - d ^ 2 - 2 * c * e) * X ^ 4 +
    C (d * c ^ 2 - 4 * d * e - 4 * c * f) * X ^ 3 +
    C (7 * d * f - c * d ^ 2 - 4 * e ^ 2 + e * c ^ 2) * X ^ 2 +
    C (4 * e * f - f * c ^ 2 - d ^ 3) * X + C (-f ^ 2 + f * d * c - d ^ 2 * e)

/-- Definitional unfolding lemma for `depressedQuintic`. -/
theorem depressedQuintic_def (c d e f : R) :
    depressedQuintic c d e f =
      X ^ 5 + C c * X ^ 3 + C d * X ^ 2 + C e * X + C f := by
  rfl

/-- Definitional unfolding lemma for `quadraticFactor`. -/
theorem quadraticFactor_def (k n : R) :
    quadraticFactor k n = X ^ 2 - C k * X + C n := by
  rfl

/-- Definitional unfolding lemma for `cubicFactor`. -/
theorem cubicFactor_def (k l m : R) :
    cubicFactor k l m = X ^ 3 + C k * X ^ 2 + C l * X + C m := by
  rfl

/-- Definitional unfolding lemma for `martinelliExpandedPoly`. -/
theorem martinelliExpandedPoly_def (c d e f : R) :
    martinelliExpandedPoly c d e f =
      X ^ 10 + C (3 * c) * X ^ 8 + C d * X ^ 7 + C (3 * c ^ 2 - 3 * e) * X ^ 6 +
        C (2 * d * c - 11 * f) * X ^ 5 + C (c ^ 3 - d ^ 2 - 2 * c * e) * X ^ 4 +
        C (d * c ^ 2 - 4 * d * e - 4 * c * f) * X ^ 3 +
        C (7 * d * f - c * d ^ 2 - 4 * e ^ 2 + e * c ^ 2) * X ^ 2 +
        C (4 * e * f - f * c ^ 2 - d ^ 3) * X + C (-f ^ 2 + f * d * c - d ^ 2 * e) := by
  rfl

/-- Ring-homomorphism map lemma for `martinelliExpandedPoly`. -/
theorem map_martinelliExpandedPoly {S : Type*} [CommRing S] (φ : R →+* S) (c d e f : R) :
    (martinelliExpandedPoly c d e f).map φ =
      martinelliExpandedPoly (φ c) (φ d) (φ e) (φ f) := by
  rw [martinelliExpandedPoly_def, martinelliExpandedPoly_def]
  simp [map_ofNat]

end Definitions

section EvaluationAPI

variable {R : Type*} [CommRing R]

/-- Evaluation of `depressedQuintic c d e f` at `x`. -/
@[simp]
theorem eval_depressedQuintic (c d e f x : R) :
    (depressedQuintic c d e f).eval x = x ^ 5 + c * x ^ 3 + d * x ^ 2 + e * x + f := by
  simp [depressedQuintic]

/-- Evaluation of `quadraticFactor k n` at `x`. -/
@[simp]
theorem eval_quadraticFactor (k n x : R) :
    (quadraticFactor k n).eval x = x ^ 2 - k * x + n := by
  simp [quadraticFactor]

/-- Evaluation of `cubicFactor k l m` at `x`. -/
@[simp]
theorem eval_cubicFactor (k l m x : R) :
    (cubicFactor k l m).eval x = x ^ 3 + k * x ^ 2 + l * x + m := by
  simp [cubicFactor]

/-- Evaluation of `auxiliaryCubicFactor k m` at `x`. -/
@[simp]
theorem eval_auxiliaryCubicFactor (k m x : R) :
    (auxiliaryCubicFactor k m).eval x = x ^ 3 + k * x ^ 2 + k * x + m := by
  simp [auxiliaryCubicFactor]

/-- Evaluation of `martinelliFactoredPoly c d e f` at `k`. -/
@[simp]
theorem eval_martinelliFactoredPoly (c d e f k : R) :
    (martinelliFactoredPoly c d e f).eval k =
      (2 * (k ^ 5 + c * k ^ 3 + d * k ^ 2 + e * k) - f) *
          (13 * k ^ 5 + 6 * c * k ^ 3 - 5 * d * k ^ 2 + (-2 * e + c ^ 2) * k + f - d * c) -
        (k ^ 4 + c * k ^ 2 + d * k + e) * (5 * k ^ 3 + c * k - d) ^ 2 := by
  simp only [martinelliFactoredPoly, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C]
  ring

/-- Evaluation of `martinelliExpandedPoly c d e f` at `k`. -/
@[simp]
theorem eval_martinelliExpandedPoly (c d e f k : R) :
    (martinelliExpandedPoly c d e f).eval k =
      k ^ 10 + 3 * c * k ^ 8 + d * k ^ 7 + (3 * c ^ 2 - 3 * e) * k ^ 6 +
        (2 * d * c - 11 * f) * k ^ 5 + (c ^ 3 - d ^ 2 - 2 * c * e) * k ^ 4 +
        (d * c ^ 2 - 4 * d * e - 4 * c * f) * k ^ 3 +
        (7 * d * f - c * d ^ 2 - 4 * e ^ 2 + e * c ^ 2) * k ^ 2 +
        (4 * e * f - f * c ^ 2 - d ^ 3) * k - f ^ 2 + f * d * c - d ^ 2 * e := by
  simp only [martinelliExpandedPoly, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

end EvaluationAPI

section StructuralProperties

variable {R : Type*} [CommRing R]

private lemma map_depressedQuintic {S : Type*} [CommRing S] (φ : R →+* S) (c d e f : R) :
    (depressedQuintic c d e f).map φ = depressedQuintic (φ c) (φ d) (φ e) (φ f) := by
  simp [depressedQuintic]

private lemma map_quadraticFactor {S : Type*} [CommRing S] (φ : R →+* S) (k n : R) :
    (quadraticFactor k n).map φ = quadraticFactor (φ k) (φ n) := by
  simp [quadraticFactor]

private lemma map_cubicFactor {S : Type*} [CommRing S] (φ : R →+* S) (k l m : R) :
    (cubicFactor k l m).map φ = cubicFactor (φ k) (φ l) (φ m) := by
  simp [cubicFactor]

private lemma map_martinelliFactoredPoly {S : Type*} [CommRing S] (φ : R →+* S) (c d e f : R) :
    (martinelliFactoredPoly c d e f).map φ =
      martinelliFactoredPoly (φ c) (φ d) (φ e) (φ f) := by
  simp [martinelliFactoredPoly, map_ofNat]

private lemma eval₂Hom_X (f : ℤ →+* R) (g : Fin 4 → R) (i : Fin 4) :
    MvPolynomial.eval₂Hom f g (@MvPolynomial.X ℤ (Fin 4) _ i) = g i :=
  MvPolynomial.eval₂_X _ _ _

/-- Table 2 expansion: multiplying $(X^2 - k X + n)$ and $(X^3 + k X^2 + l X + m)$ produces
the depressed quintic with coefficients $C = l + n - k^2$, $D = n k - l k + m$,
$E = n l - k m$, and $F = m n$. -/
theorem quadraticFactor_mul_cubicFactor (k l m n : R) :
    quadraticFactor k n * cubicFactor k l m =
      depressedQuintic (l + n - k ^ 2) (n * k - l * k + m) (n * l - k * m) (m * n) := by
  let uk : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
  let ul : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
  let um : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
  let un : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
  have huniv : quadraticFactor uk un * cubicFactor uk ul um =
      depressedQuintic (ul + un - uk ^ 2) (un * uk - ul * uk + um)
        (un * ul - uk * um) (um * un) := by
    apply Polynomial.funext
    intro x
    simp only [eval_mul, eval_quadraticFactor, eval_cubicFactor, eval_depressedQuintic]
    ring
  have hmap := congrArg
    (Polynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom R) ![k, l, m, n])) huniv
  simpa [Polynomial.map_mul, map_quadraticFactor, map_cubicFactor, map_depressedQuintic,
    uk, ul, um, un, eval₂Hom_X] using hmap

/-- Table 1 expansion: multiplying $(X^2 - k X + n)$ and $(X^3 + k X^2 + k X + m)$ produces
the depressed quintic with coefficients $C_2 = k + n - k^2$, $D_2 = -k^2 + k n + m$,
$E_2 = k n - k m$, and $F = m n$. -/
theorem quadraticFactor_mul_auxiliaryCubicFactor (k m n : R) :
    quadraticFactor k n * auxiliaryCubicFactor k m =
      depressedQuintic (k + n - k ^ 2) (-k ^ 2 + k * n + m) (k * n - k * m) (m * n) := by
  rw [auxiliaryCubicFactor, quadraticFactor_mul_cubicFactor]
  congr 1 <;> ring

/-- Exact coefficient characterization of a quadratic-cubic factorization of a depressed
quintic over any commutative ring `R`. -/
theorem depressedQuintic_eq_quadraticFactor_mul_cubicFactor_iff {c d e f k l m n : R} :
    depressedQuintic c d e f = quadraticFactor k n * cubicFactor k l m ↔
      l + n - k ^ 2 = c ∧ n * k - l * k + m = d ∧ n * l - k * m = e ∧ m * n = f := by
  rw [quadraticFactor_mul_cubicFactor]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hc := congrArg (fun p : R[X] ↦ p.coeff 3) h
      simp only [depressedQuintic, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
        coeff_C] at hc
      norm_num at hc; exact hc.symm
    · have hd := congrArg (fun p : R[X] ↦ p.coeff 2) h
      simp only [depressedQuintic, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
        coeff_C] at hd
      norm_num at hd; exact hd.symm
    · have he := congrArg (fun p : R[X] ↦ p.coeff 1) h
      simp only [depressedQuintic, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
        coeff_C] at he
      norm_num at he; exact he.symm
    · have hf := congrArg (fun p : R[X] ↦ p.coeff 0) h
      simp only [depressedQuintic, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
        coeff_C] at hf
      norm_num at hf; exact hf.symm
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Exact polynomial identity equating Martinelli's factored degree-10 resolvent and its
expanded degree-10 form over any commutative ring `R`. -/
theorem martinelliFactoredPoly_eq_martinelliExpandedPoly (c d e f : R) :
    martinelliFactoredPoly c d e f = martinelliExpandedPoly c d e f := by
  let uc : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
  let ud : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
  let ue : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
  let uf : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
  have huniv : martinelliFactoredPoly uc ud ue uf = martinelliExpandedPoly uc ud ue uf := by
    apply Polynomial.funext
    intro x
    simp only [eval_martinelliFactoredPoly, eval_martinelliExpandedPoly]
    ring
  have hmap := congrArg
    (Polynomial.map (MvPolynomial.eval₂Hom (Int.castRingHom R) ![c, d, e, f])) huniv
  simpa [map_martinelliFactoredPoly, map_martinelliExpandedPoly,
    uc, ud, ue, uf, eval₂Hom_X] using hmap

/-- The depressed quintic $X^5 + C X^3 + D X^2 + E X + F$ is monic over any commutative ring `R`. -/
theorem monic_depressedQuintic (c d e f : R) :
    (depressedQuintic c d e f).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 5
  · unfold depressedQuintic
    compute_degree!
  · simp only [depressedQuintic, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num

/-- The depressed quintic has natural degree 5 over any nontrivial commutative ring `R`. -/
theorem natDegree_depressedQuintic [Nontrivial R] (c d e f : R) :
    (depressedQuintic c d e f).natDegree = 5 := by
  unfold depressedQuintic
  compute_degree!

/-- Martinelli's expanded resolvent polynomial is monic over any commutative ring `R`. -/
theorem monic_martinelliExpandedPoly (c d e f : R) :
    (martinelliExpandedPoly c d e f).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 10
  · unfold martinelliExpandedPoly
    compute_degree!
  · simp only [martinelliExpandedPoly, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
      coeff_C]
    norm_num

/-- Martinelli's expanded resolvent polynomial has natural degree 10 over any nontrivial
commutative ring `R`. -/
theorem natDegree_martinelliExpandedPoly [Nontrivial R] (c d e f : R) :
    (martinelliExpandedPoly c d e f).natDegree = 10 := by
  unfold martinelliExpandedPoly
  compute_degree!

end StructuralProperties

end

end Papers.arxiv_2110_08730
