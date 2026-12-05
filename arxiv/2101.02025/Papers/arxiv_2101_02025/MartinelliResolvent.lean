module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Jose Martinelli Biglia Andrade, "A
   formula to solve sextic degree equation", arXiv:2101.02025 (v1),
   https://arxiv.org/abs/2101.02025. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.AbelRuffini
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Galois Preliminaries and Martinelli's Degree-10 Quintic Resolvent

This module formalizes the Galois-theoretic preliminaries and the algebraic derivation of
Martinelli's degree-10 resolvent polynomial for a depressed monic quintic polynomial
$X^5 + C X^3 + D X^2 + E X + F$.

## Main declarations

- `Papers.arxiv_2101_02025.galois_intermediate_subgroups`: the order-reversing Galois
  correspondence between intermediate fields of a finite Galois extension and subgroups of its
  Galois group.
- `Papers.arxiv_2101_02025.depressedQuintic`: the depressed monic quintic polynomial
  $X^5 + C X^3 + D X^2 + E X + F$.
- `Papers.arxiv_2101_02025.quinticAnsatzOne`,
  `Papers.arxiv_2101_02025.quinticAnsatzTwo`: the two quadratic-cubic product ansätze used in
  the elimination derivation.
- `Papers.arxiv_2101_02025.martinelliFactoredExpr`,
  `Papers.arxiv_2101_02025.martinelliPoly`: the determinantal/factored form and expanded
  monic degree-10 form of Martinelli's quintic resolvent polynomial.
- `Papers.arxiv_2101_02025.eval_martinelliPoly_eq_zero_of_factorization`: every quadratic-cubic
  factorization $(X^2 - k X + n)(X^3 + k X^2 + l X + m) = X^5 + C X^3 + D X^2 + E X + F$
  forces $k$ to be a root of `martinelliPoly C D E F` over any commutative ring.
- `Papers.arxiv_2101_02025.martinelliPoly_eq_pairSumResolvent5`: when a depressed quintic splits
  into linear factors $\prod_{i=0}^{4} (X - r_i)$, Martinelli's polynomial splits as the product
  of $X - (r_i + r_j)$ over all ten unordered pairs $i < j$.

## Source correspondence

Formalizes Section 2 (``) and Section 3 (Equations (1)–(8), Tables 1–2, and
Equation (11)) of `A_formula_to_solve_sextic_degree_equation.tex` (`arXiv:2101.02025v1`).

## Formalization Notes

Equations (4)–(7) in the source perform rational divisions by $3k^2 - n + C$, $n$, $2k$, and
$5k^3 + Ck - D$ without explicitly listing non-vanishing conditions during the elimination step;
the formalization provides both the conditional rational identities under explicit non-vanishing
hypotheses and the unconditional polynomial elimination identity over any commutative ring.
-/

public section

namespace Papers.arxiv_2101_02025

open Polynomial

section GaloisPreliminaries

/-- For a finite Galois extension $E / F$, there is an order-reversing isomorphism between
intermediate fields of $E / F$ and subgroups of the Galois group $\mathrm{Gal}(E / F)$. -/
noncomputable def galois_intermediate_subgroups (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] :
    IntermediateField F E ≃o (Subgroup (E ≃ₐ[F] E))ᵒᵈ :=
  IsGalois.intermediateFieldEquivSubgroup

end GaloisPreliminaries

section PolynomialDefinitions

variable {R : Type*} [CommRing R]

/-- The depressed monic quintic polynomial $X^5 + C X^3 + D X^2 + E X + F$ over a commutative
ring $R$. -/
@[expose] noncomputable def depressedQuintic (C D E F : R) : R[X] :=
  X ^ 5 + Polynomial.C C * X ^ 3 + Polynomial.C D * X ^ 2 + Polynomial.C E * X + Polynomial.C F

/-- Definition of `depressedQuintic` as an explicit polynomial sum. -/
theorem depressedQuintic_def (C D E F : R) :
    depressedQuintic C D E F =
      X ^ 5 + Polynomial.C C * X ^ 3 + Polynomial.C D * X ^ 2 +
        Polynomial.C E * X + Polynomial.C F :=
  rfl

/-- Evaluation of `depressedQuintic C D E F` at $x \in R$. -/
@[simp]
theorem eval_depressedQuintic (C D E F x : R) :
    (depressedQuintic C D E F).eval x = x ^ 5 + C * x ^ 3 + D * x ^ 2 + E * x + F := by
  rw [depressedQuintic_def]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]

/-- The auxiliary quadratic-cubic product $(X^2 - k X + n)(X^3 + k X^2 + k X + m)$ used to
compare coefficients with the general quadratic-cubic factorization of a depressed quintic. -/
@[expose] noncomputable def quinticAnsatzOne (k m n : R) : R[X] :=
  (X ^ 2 - Polynomial.C k * X + Polynomial.C n) *
    (X ^ 3 + Polynomial.C k * X ^ 2 + Polynomial.C k * X + Polynomial.C m)

/-- Definition of `quinticAnsatzOne`. -/
theorem quinticAnsatzOne_def (k m n : R) :
    quinticAnsatzOne k m n =
      (X ^ 2 - Polynomial.C k * X + Polynomial.C n) *
        (X ^ 3 + Polynomial.C k * X ^ 2 + Polynomial.C k * X + Polynomial.C m) :=
  rfl

/-- Expanded form of $(X^2 - k X + n)(X^3 + k X^2 + k X + m)$ showing suppression of the $X^4$
term and explicit $X^3, X^2, X^1, X^0$ coefficients. -/
theorem quinticAnsatzOne_eq (k m n : R) :
    quinticAnsatzOne k m n =
      depressedQuintic (k + n - k ^ 2) (-k ^ 2 + k * n + m) (k * n - k * m) (m * n) := by
  rw [quinticAnsatzOne_def, depressedQuintic_def]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow]
  ring

/-- The general quadratic-cubic product $(X^2 - k X + n)(X^3 + k X^2 + l X + m)$ of a depressed
quintic having a quadratic factor $X^2 - k X + n$. -/
@[expose] noncomputable def quinticAnsatzTwo (k l m n : R) : R[X] :=
  (X ^ 2 - Polynomial.C k * X + Polynomial.C n) *
    (X ^ 3 + Polynomial.C k * X ^ 2 + Polynomial.C l * X + Polynomial.C m)

/-- Definition of `quinticAnsatzTwo`. -/
theorem quinticAnsatzTwo_def (k l m n : R) :
    quinticAnsatzTwo k l m n =
      (X ^ 2 - Polynomial.C k * X + Polynomial.C n) *
        (X ^ 3 + Polynomial.C k * X ^ 2 + Polynomial.C l * X + Polynomial.C m) :=
  rfl

/-- Expanded form of $(X^2 - k X + n)(X^3 + k X^2 + l X + m)$ as a depressed quintic. -/
theorem quinticAnsatzTwo_eq (k l m n : R) :
    quinticAnsatzTwo k l m n =
      depressedQuintic (l + n - k ^ 2) (n * k - l * k + m) (n * l - k * m) (m * n) := by
  rw [quinticAnsatzTwo_def, depressedQuintic_def]
  simp only [map_add, map_sub, map_mul, map_pow]
  ring

/-- The unexpanded determinantal expression defining Martinelli's degree-10 resolvent polynomial
for $X^5 + C X^3 + D X^2 + E X + F$. -/
@[expose] noncomputable def martinelliFactoredExpr (C D E F : R) : R[X] :=
  (Polynomial.C (2 : R) * (X ^ 5 + Polynomial.C C * X ^ 3 +
    Polynomial.C D * X ^ 2 + Polynomial.C E * X) - Polynomial.C F) *
    (Polynomial.C (13 : R) * X ^ 5 + Polynomial.C (6 * C) * X ^ 3 -
      Polynomial.C (5 * D) * X ^ 2 + Polynomial.C (-2 * E + C ^ 2) * X +
      Polynomial.C (F - D * C)) -
  (X ^ 4 + Polynomial.C C * X ^ 2 + Polynomial.C D * X + Polynomial.C E) *
    (Polynomial.C (5 : R) * X ^ 3 + Polynomial.C C * X - Polynomial.C D) ^ 2

/-- Definition of `martinelliFactoredExpr`. -/
theorem martinelliFactoredExpr_def (C D E F : R) :
    martinelliFactoredExpr C D E F =
      (Polynomial.C (2 : R) * (X ^ 5 + Polynomial.C C * X ^ 3 +
        Polynomial.C D * X ^ 2 + Polynomial.C E * X) - Polynomial.C F) *
        (Polynomial.C (13 : R) * X ^ 5 + Polynomial.C (6 * C) * X ^ 3 -
          Polynomial.C (5 * D) * X ^ 2 + Polynomial.C (-2 * E + C ^ 2) * X +
          Polynomial.C (F - D * C)) -
      (X ^ 4 + Polynomial.C C * X ^ 2 + Polynomial.C D * X + Polynomial.C E) *
        (Polynomial.C (5 : R) * X ^ 3 + Polynomial.C C * X - Polynomial.C D) ^ 2 :=
  rfl

/-- Martinelli's degree-10 monic resolvent polynomial for the depressed quintic
$X^5 + C X^3 + D X^2 + E X + F$, whose roots are the ten pairwise sums of roots of the
quintic. -/
@[expose] noncomputable def martinelliPoly (C D E F : R) : R[X] :=
  X ^ 10 +
  Polynomial.C (3 * C) * X ^ 8 +
  Polynomial.C D * X ^ 7 +
  Polynomial.C (3 * C ^ 2 - 3 * E) * X ^ 6 +
  Polynomial.C (2 * D * C - 11 * F) * X ^ 5 +
  Polynomial.C (C ^ 3 - D ^ 2 - 2 * C * E) * X ^ 4 +
  Polynomial.C (D * C ^ 2 - 4 * D * E - 4 * C * F) * X ^ 3 +
  Polynomial.C (7 * D * F - C * D ^ 2 - 4 * E ^ 2 + E * C ^ 2) * X ^ 2 +
  Polynomial.C (4 * E * F - F * C ^ 2 - D ^ 3) * X +
  Polynomial.C (-F ^ 2 + F * D * C - D ^ 2 * E)

/-- Definition of `martinelliPoly`. -/
theorem martinelliPoly_def (C D E F : R) :
    martinelliPoly C D E F =
      X ^ 10 +
      Polynomial.C (3 * C) * X ^ 8 +
      Polynomial.C D * X ^ 7 +
      Polynomial.C (3 * C ^ 2 - 3 * E) * X ^ 6 +
      Polynomial.C (2 * D * C - 11 * F) * X ^ 5 +
      Polynomial.C (C ^ 3 - D ^ 2 - 2 * C * E) * X ^ 4 +
      Polynomial.C (D * C ^ 2 - 4 * D * E - 4 * C * F) * X ^ 3 +
      Polynomial.C (7 * D * F - C * D ^ 2 - 4 * E ^ 2 + E * C ^ 2) * X ^ 2 +
      Polynomial.C (4 * E * F - F * C ^ 2 - D ^ 3) * X +
      Polynomial.C (-F ^ 2 + F * D * C - D ^ 2 * E) :=
  rfl

/-- Evaluation of `martinelliPoly C D E F` at $k \in R$. -/
@[simp]
theorem eval_martinelliPoly (C D E F k : R) :
    (martinelliPoly C D E F).eval k =
      k ^ 10 +
      3 * C * k ^ 8 +
      D * k ^ 7 +
      (3 * C ^ 2 - 3 * E) * k ^ 6 +
      (2 * D * C - 11 * F) * k ^ 5 +
      (C ^ 3 - D ^ 2 - 2 * C * E) * k ^ 4 +
      (D * C ^ 2 - 4 * D * E - 4 * C * F) * k ^ 3 +
      (7 * D * F - C * D ^ 2 - 4 * E ^ 2 + E * C ^ 2) * k ^ 2 +
      (4 * E * F - F * C ^ 2 - D ^ 3) * k +
      (-F ^ 2 + F * D * C - D ^ 2 * E) := by
  rw [martinelliPoly_def]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]

/-- The determinantal expression `martinelliFactoredExpr C D E F` expands identically to the
monic degree-10 polynomial `martinelliPoly C D E F`. -/
theorem martinelliFactoredExpr_eq_martinelliPoly (C D E F : R) :
    martinelliFactoredExpr C D E F = martinelliPoly C D E F := by
  rw [martinelliFactoredExpr_def, martinelliPoly_def]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  ring

/-- Evaluation of `martinelliFactoredExpr C D E F` at $k \in R$. -/
@[simp]
theorem eval_martinelliFactoredExpr (C D E F k : R) :
    (martinelliFactoredExpr C D E F).eval k =
      (2 * (k ^ 5 + C * k ^ 3 + D * k ^ 2 + E * k) - F) *
        (13 * k ^ 5 + 6 * C * k ^ 3 - 5 * D * k ^ 2 + (-2 * E + C ^ 2) * k + F - D * C) -
      (k ^ 4 + C * k ^ 2 + D * k + E) * (5 * k ^ 3 + C * k - D) ^ 2 := by
  rw [martinelliFactoredExpr_def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  ring

end PolynomialDefinitions

section EliminationDerivation

variable {R : Type*} [CommRing R]

/-- First cleared-denominator elimination relation: if $(C, D, E, F)$ are the coefficients of
$(X^2 - k X + n)(X^3 + k X^2 + l X + m)$, then $n(3k^2 - n + C) = k^4 + C k^2 + D k + E$. -/
theorem martinelli_quadratic_elimination_ring {k l m n C D E F : R}
    (hC : C = l + n - k ^ 2) (hD : D = n * k - l * k + m)
    (hE : E = n * l - k * m) (hF : F = m * n) :
    n * (3 * k ^ 2 - n + C) = k ^ 4 + C * k ^ 2 + D * k + E := by
  have _ := hF
  subst hC hD hE
  ring

/-- Second cleared-denominator elimination relation: under the coefficient relations of
`quinticAnsatzTwo`, $2 k n^2 = n k^3 + C n k - F + D n$. -/
theorem martinelli_n_sq_elimination_ring {k l m n C D E F : R}
    (hC : C = l + n - k ^ 2) (hD : D = n * k - l * k + m)
    (hE : E = n * l - k * m) (hF : F = m * n) :
    2 * k * n ^ 2 = n * k ^ 3 + C * n * k - F + D * n := by
  have _ := hE
  subst hC hD hF
  ring

/-- Linear elimination relation for $n$: under the coefficient relations of `quinticAnsatzTwo`,
$(5 k^3 + C k - D) n = 2(k^5 + C k^3 + D k^2 + E k) - F$. -/
theorem martinelli_linear_elimination_ring {k l m n C D E F : R}
    (hC : C = l + n - k ^ 2) (hD : D = n * k - l * k + m)
    (hE : E = n * l - k * m) (hF : F = m * n) :
    (5 * k ^ 3 + C * k - D) * n = 2 * (k ^ 5 + C * k ^ 3 + D * k ^ 2 + E * k) - F := by
  subst hC hD hE hF
  ring

/-- If $(X^2 - k X + n)(X^3 + k X^2 + l X + m) = X^5 + C X^3 + D X^2 + E X + F$ over any
commutative ring $R$, then $k$ is a root of `martinelliPoly C D E F`. -/
theorem eval_martinelliPoly_eq_zero_of_coeffs {k l m n C D E F : R}
    (hC : C = l + n - k ^ 2) (hD : D = n * k - l * k + m)
    (hE : E = n * l - k * m) (hF : F = m * n) :
    (martinelliPoly C D E F).eval k = 0 := by
  rw [eval_martinelliPoly]
  subst hC hD hE hF
  ring

/-- Polynomial-level root membership: if `quinticAnsatzTwo k l m n = depressedQuintic C D E F`
over a commutative ring $R$, then $k$ is a root of `martinelliPoly C D E F`. -/
theorem eval_martinelliPoly_eq_zero_of_factorization {k l m n C D E F : R}
    (h : quinticAnsatzTwo k l m n = depressedQuintic C D E F) :
    (martinelliPoly C D E F).eval k = 0 := by
  rw [quinticAnsatzTwo_eq, depressedQuintic_def, depressedQuintic_def] at h
  have hC : l + n - k ^ 2 = C := by
    have hc := congr_arg (fun p : R[X] => p.coeff 3) h
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X] at hc
    norm_num at hc
    exact hc
  have hD : n * k - l * k + m = D := by
    have hd := congr_arg (fun p : R[X] => p.coeff 2) h
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X] at hd
    norm_num at hd
    exact hd
  have hE : n * l - k * m = E := by
    have he := congr_arg (fun p : R[X] => p.coeff 1) h
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X] at he
    norm_num at he
    exact he
  have hF : m * n = F := by
    have hf := congr_arg (fun p : R[X] => p.coeff 0) h
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hf
    norm_num at hf
    exact hf
  exact eval_martinelliPoly_eq_zero_of_coeffs hC.symm hD.symm hE.symm hF.symm

end EliminationDerivation

section FieldElimination

variable {K : Type*} [Field K]

/-- Rational form of the first elimination relation over a field $K$ when
$3k^2 - n + C \neq 0$. -/
theorem martinelli_n_eq_rational_one {k l m n C D E F : K}
    (hC : C = l + n - k ^ 2) (hD : D = n * k - l * k + m)
    (hE : E = n * l - k * m) (hF : F = m * n)
    (hden : 3 * k ^ 2 - n + C ≠ 0) :
    n = (k ^ 4 + C * k ^ 2 + D * k + E) / (3 * k ^ 2 - n + C) := by
  have h1 := martinelli_quadratic_elimination_ring hC hD hE hF
  exact eq_div_of_mul_eq hden h1

/-- Rational form of the quadratic relation for $n^2$ over a field $K$ when $n \neq 0$ and
$2k \neq 0$. -/
theorem martinelli_n_sq_eq_rational {k l m n C D E F : K}
    (hC : C = l + n - k ^ 2) (hD : D = n * k - l * k + m)
    (hE : E = n * l - k * m) (hF : F = m * n)
    (hn : n ≠ 0) (hk2 : 2 * k ≠ 0) :
    n * k - (k ^ 2 - n + C) * k + F / n = D ∧
      n ^ 2 = (n * k ^ 3 + C * n * k - F + D * n) / (2 * k) := by
  constructor
  · have hm : F / n = m := by rw [hF]; exact mul_div_cancel_right₀ m hn
    rw [hm, hC, hD]
    ring
  · have h2 := martinelli_n_sq_elimination_ring hC hD hE hF
    rw [mul_comm (2 * k) (n ^ 2)] at h2
    exact eq_div_of_mul_eq hk2 h2

/-- Rational expression for $n$ in terms of $k$ alone over a field $K$ when
$5k^3 + C k - D \neq 0$. -/
theorem martinelli_n_eq_rational_two {k l m n C D E F : K}
    (hC : C = l + n - k ^ 2) (hD : D = n * k - l * k + m)
    (hE : E = n * l - k * m) (hF : F = m * n)
    (hden : 5 * k ^ 3 + C * k - D ≠ 0) :
    n = (2 * (k ^ 5 + C * k ^ 3 + D * k ^ 2 + E * k) - F) / (5 * k ^ 3 + C * k - D) := by
  have h3 := martinelli_linear_elimination_ring hC hD hE hF
  rw [mul_comm] at h3
  exact eq_div_of_mul_eq hden h3

end FieldElimination

section RootSumCharacterization

variable {R : Type*} [CommRing R]

/-- The product of $X - (r_i + r_j)$ over all ten unordered pairs $0 \le i < j \le 4$ for five
elements $r_0, r_1, r_2, r_3, r_4 \in R$. -/
@[expose] noncomputable def pairSumResolvent5 (r₀ r₁ r₂ r₃ r₄ : R) : R[X] :=
  (X - Polynomial.C (r₀ + r₁)) * (X - Polynomial.C (r₀ + r₂)) *
  (X - Polynomial.C (r₀ + r₃)) * (X - Polynomial.C (r₀ + r₄)) *
  (X - Polynomial.C (r₁ + r₂)) * (X - Polynomial.C (r₁ + r₃)) *
  (X - Polynomial.C (r₁ + r₄)) * (X - Polynomial.C (r₂ + r₃)) *
  (X - Polynomial.C (r₂ + r₄)) * (X - Polynomial.C (r₃ + r₄))

/-- Definition of `pairSumResolvent5`. -/
theorem pairSumResolvent5_def (r₀ r₁ r₂ r₃ r₄ : R) :
    pairSumResolvent5 r₀ r₁ r₂ r₃ r₄ =
      (X - Polynomial.C (r₀ + r₁)) * (X - Polynomial.C (r₀ + r₂)) *
      (X - Polynomial.C (r₀ + r₃)) * (X - Polynomial.C (r₀ + r₄)) *
      (X - Polynomial.C (r₁ + r₂)) * (X - Polynomial.C (r₁ + r₃)) *
      (X - Polynomial.C (r₁ + r₄)) * (X - Polynomial.C (r₂ + r₃)) *
      (X - Polynomial.C (r₂ + r₄)) * (X - Polynomial.C (r₃ + r₄)) :=
  rfl

private lemma prod_five_linear_factors (r₀ r₁ r₂ r₃ r₄ : R) :
    (X - Polynomial.C r₀) * (X - Polynomial.C r₁) * (X - Polynomial.C r₂) *
      (X - Polynomial.C r₃) * (X - Polynomial.C r₄) =
    X ^ 5 + Polynomial.C (-(r₀ + r₁ + r₂ + r₃ + r₄)) * X ^ 4 +
      Polynomial.C (r₀ * r₁ + r₀ * r₂ + r₀ * r₃ + r₀ * r₄ +
        r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄) * X ^ 3 +
      Polynomial.C (-(r₀ * r₁ * r₂ + r₀ * r₁ * r₃ + r₀ * r₁ * r₄ + r₀ * r₂ * r₃ +
        r₀ * r₂ * r₄ + r₀ * r₃ * r₄ + r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ +
        r₂ * r₃ * r₄)) * X ^ 2 +
      Polynomial.C (r₀ * r₁ * r₂ * r₃ + r₀ * r₁ * r₂ * r₄ + r₀ * r₁ * r₃ * r₄ +
        r₀ * r₂ * r₃ * r₄ + r₁ * r₂ * r₃ * r₄) * X +
      Polynomial.C (-(r₀ * r₁ * r₂ * r₃ * r₄)) := by
  simp only [map_add, map_neg, map_mul]
  ring

/-- If a depressed quintic $X^5 + C X^3 + D X^2 + E X + F$ factors completely as
$\prod_{i=0}^{4} (X - r_i)$ over a commutative ring $R$, then Martinelli's degree-10 polynomial
`martinelliPoly C D E F` splits identically as $\prod_{0 \le i < j \le 4} (X - (r_i + r_j))$. -/
theorem martinelliPoly_eq_pairSumResolvent5 {C D E F r₀ r₁ r₂ r₃ r₄ : R}
    (hsplit : depressedQuintic C D E F =
      (X - Polynomial.C r₀) * (X - Polynomial.C r₁) * (X - Polynomial.C r₂) *
        (X - Polynomial.C r₃) * (X - Polynomial.C r₄)) :
    martinelliPoly C D E F = pairSumResolvent5 r₀ r₁ r₂ r₃ r₄ := by
  rw [depressedQuintic_def, prod_five_linear_factors] at hsplit
  have h4 := congr_arg (fun p : R[X] => p.coeff 4) hsplit
  have h3 := congr_arg (fun p : R[X] => p.coeff 3) hsplit
  have h2 := congr_arg (fun p : R[X] => p.coeff 2) hsplit
  have h1 := congr_arg (fun p : R[X] => p.coeff 1) hsplit
  have h0 := congr_arg (fun p : R[X] => p.coeff 0) hsplit
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h4 h3 h2 h1 h0
  norm_num at h4 h3 h2 h1 h0
  have hr4 : r₄ = -(r₀ + r₁ + r₂ + r₃) := by linear_combination h4
  rw [martinelliPoly_def, pairSumResolvent5_def, h3, h2, h1, h0, hr4]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  ring

end RootSumCharacterization

end Papers.arxiv_2101_02025

end
