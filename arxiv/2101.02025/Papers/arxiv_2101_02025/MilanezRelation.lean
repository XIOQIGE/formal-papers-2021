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

public import Papers.arxiv_2101_02025.MartinelliResolvent
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Milanez's Relationship, Factorization of Martinelli's Polynomial, and Solvability by Radicals

This module formalizes the factorization of Martinelli's degree-10 resolvent polynomial when the
underlying depressed quintic factors into a monic quadratic and a monic cubic with suppressed
$X^4$ term, together with Milanez's sextic polynomial, its characterization as the polynomial of
cross-factor root sums, and solvability by radicals of every sextic satisfying Milanez's relation.

## Main declarations

- `Papers.arxiv_2101_02025.splittableQuinticFactor2`,
  `Papers.arxiv_2101_02025.splittableQuinticFactor3`: the quadratic factor $X^2 - a X + b$
  and cubic factor $X^3 + a X^2 + c X + d$ of a splittable depressed quintic.
- `Papers.arxiv_2101_02025.milanezQuartic`,
  `Papers.arxiv_2101_02025.milanezPoly`: the degree-4 and degree-6 factors of Martinelli's
  resolvent polynomial under the quadratic-cubic splitting substitution.
- `Papers.arxiv_2101_02025.HasMilanezRelation`: predicate asserting that a sextic polynomial
  equals `milanezPoly a b c d` for parameters $a, b, c, d$.
- `Papers.arxiv_2101_02025.martinelliPoly_milanez_factorization`: exact polynomial identity
  factoring `martinelliPoly (-a^2 + b + c) (a*b - a*c + d) (b*c - a*d) (b*d)` into
  `milanezQuartic a c d * milanezPoly a b c d`.
- `Papers.arxiv_2101_02025.milanezPoly_eq_crossSumSextic`: when $X^2 - a X + b$ splits as
  $(X - u_1)(X - u_2)$ and $X^3 + a X^2 + c X + d$ splits as $(X - v_1)(X - v_2)(X - v_3)$,
  `milanezPoly a b c d` splits as $\prod_{i=1}^{2} \prod_{j=1}^{3} (X - (u_i + v_j))$.
- `Papers.arxiv_2101_02025.milanezPoly_root_mem_solvableByRad_of_isAlgClosed`,
  `Papers.arxiv_2101_02025.milanezPoly_root_mem_solvableByRad_algClosure`: every root of a
  sextic satisfying Milanez's relation over a field $F$ of characteristic $\neq 2, 3$ is
  solvable by radicals over $F$.

## Source correspondence

Formalizes Section 1 (solvability by radicals claim for sextics satisfying Milanez's relation),
Section 4 (Equations (9)–(12) and Milanez's relation), and Section 6 (Remark) of
`A_formula_to_solve_sextic_degree_equation.tex` (`arXiv:2101.02025v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_02025

open Polynomial

section MilanezDefinitions

variable {R : Type*} [CommRing R]

/-- The quadratic factor $X^2 - a X + b$ in a quadratic-cubic splitting of a depressed
quintic. -/
@[expose] noncomputable def splittableQuinticFactor2 (a b : R) : R[X] :=
  X ^ 2 - Polynomial.C a * X + Polynomial.C b

/-- Definition of `splittableQuinticFactor2`. -/
theorem splittableQuinticFactor2_def (a b : R) :
    splittableQuinticFactor2 a b = X ^ 2 - Polynomial.C a * X + Polynomial.C b :=
  rfl

/-- Evaluation of `splittableQuinticFactor2 a b` at $x \in R$. -/
@[simp]
theorem eval_splittableQuinticFactor2 (a b x : R) :
    (splittableQuinticFactor2 a b).eval x = x ^ 2 - a * x + b := by
  rw [splittableQuinticFactor2_def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]

/-- The cubic factor $X^3 + a X^2 + c X + d$ in a quadratic-cubic splitting of a depressed
quintic. -/
@[expose] noncomputable def splittableQuinticFactor3 (a c d : R) : R[X] :=
  X ^ 3 + Polynomial.C a * X ^ 2 + Polynomial.C c * X + Polynomial.C d

/-- Definition of `splittableQuinticFactor3`. -/
theorem splittableQuinticFactor3_def (a c d : R) :
    splittableQuinticFactor3 a c d =
      X ^ 3 + Polynomial.C a * X ^ 2 + Polynomial.C c * X + Polynomial.C d :=
  rfl

/-- Evaluation of `splittableQuinticFactor3 a c d` at $x \in R$. -/
@[simp]
theorem eval_splittableQuinticFactor3 (a c d x : R) :
    (splittableQuinticFactor3 a c d).eval x = x ^ 3 + a * x ^ 2 + c * x + d := by
  rw [splittableQuinticFactor3_def]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]

/-- Expansion of $(X^2 - a X + b)(X^3 + a X^2 + c X + d)$ into a depressed monic quintic with
coefficients $C = -a^2 + b + c$, $D = ab - ac + d$, $E = bc - ad$, and $F = bd$. -/
theorem splittableQuintic_prod_eq (a b c d : R) :
    splittableQuinticFactor2 a b * splittableQuinticFactor3 a c d =
      depressedQuintic (-a ^ 2 + b + c) (a * b - a * c + d) (b * c - a * d) (b * d) := by
  rw [splittableQuinticFactor2_def, splittableQuinticFactor3_def, depressedQuintic_def]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow]
  ring

/-- The degree-4 factor $k^4 + a k^3 + (c - a^2) k^2 + (-a^3 - d) k + (ad - a^2 c)$ appearing in
the factorization of Martinelli's polynomial for a splittable quintic. -/
@[expose] noncomputable def milanezQuartic (a c d : R) : R[X] :=
  X ^ 4 +
  Polynomial.C a * X ^ 3 +
  Polynomial.C (c - a ^ 2) * X ^ 2 +
  Polynomial.C (-a ^ 3 - d) * X +
  Polynomial.C (a * d - a ^ 2 * c)

/-- Definition of `milanezQuartic`. -/
theorem milanezQuartic_def (a c d : R) :
    milanezQuartic a c d =
      X ^ 4 +
      Polynomial.C a * X ^ 3 +
      Polynomial.C (c - a ^ 2) * X ^ 2 +
      Polynomial.C (-a ^ 3 - d) * X +
      Polynomial.C (a * d - a ^ 2 * c) :=
  rfl

/-- Evaluation of `milanezQuartic a c d` at $k \in R$. -/
@[simp]
theorem eval_milanezQuartic (a c d k : R) :
    (milanezQuartic a c d).eval k =
      k ^ 4 + a * k ^ 3 + (c - a ^ 2) * k ^ 2 + (-a ^ 3 - d) * k + (a * d - a ^ 2 * c) := by
  rw [milanezQuartic_def]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]

/-- Milanez's monic degree-6 polynomial associated to parameters $(a, b, c, d)$, arising as the
sextic factor of Martinelli's resolvent polynomial for $(X^2 - aX + b)(X^3 + aX^2 + cX + d)$. -/
@[expose] noncomputable def milanezPoly (a b c d : R) : R[X] :=
  X ^ 6 +
  Polynomial.C (-a) * X ^ 5 +
  Polynomial.C (-a ^ 2 + 3 * b + 2 * c) * X ^ 4 +
  Polynomial.C (a ^ 3 - 2 * a * b - 2 * a * c + 2 * d) * X ^ 3 +
  Polynomial.C (-a ^ 2 * b + c ^ 2 + 3 * b ^ 2 - a * d) * X ^ 2 +
  Polynomial.C (-a * c ^ 2 - a * b ^ 2 + a ^ 2 * d + 2 * a * b * c - 6 * b * d + 2 * d * c) * X +
  Polynomial.C (a * d * b - a * d * c - 2 * b ^ 2 * c + d ^ 2 + b ^ 3 + b * c ^ 2)

/-- Definition of `milanezPoly`. -/
theorem milanezPoly_def (a b c d : R) :
    milanezPoly a b c d =
      X ^ 6 +
      Polynomial.C (-a) * X ^ 5 +
      Polynomial.C (-a ^ 2 + 3 * b + 2 * c) * X ^ 4 +
      Polynomial.C (a ^ 3 - 2 * a * b - 2 * a * c + 2 * d) * X ^ 3 +
      Polynomial.C (-a ^ 2 * b + c ^ 2 + 3 * b ^ 2 - a * d) * X ^ 2 +
      Polynomial.C
        (-a * c ^ 2 - a * b ^ 2 + a ^ 2 * d + 2 * a * b * c - 6 * b * d + 2 * d * c) * X +
      Polynomial.C (a * d * b - a * d * c - 2 * b ^ 2 * c + d ^ 2 + b ^ 3 + b * c ^ 2) :=
  rfl

/-- Evaluation of `milanezPoly a b c d` at $k \in R$. -/
@[simp]
theorem eval_milanezPoly (a b c d k : R) :
    (milanezPoly a b c d).eval k =
      k ^ 6 +
      (-a) * k ^ 5 +
      (-a ^ 2 + 3 * b + 2 * c) * k ^ 4 +
      (a ^ 3 - 2 * a * b - 2 * a * c + 2 * d) * k ^ 3 +
      (-a ^ 2 * b + c ^ 2 + 3 * b ^ 2 - a * d) * k ^ 2 +
      (-a * c ^ 2 - a * b ^ 2 + a ^ 2 * d + 2 * a * b * c - 6 * b * d + 2 * d * c) * k +
      (a * d * b - a * d * c - 2 * b ^ 2 * c + d ^ 2 + b ^ 3 + b * c ^ 2) := by
  rw [milanezPoly_def]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]

/-- Predicate asserting that a polynomial $P \in R[X]$ satisfies Milanez's coefficient relation
for parameters $a, b, c, d \in R$, i.e., $P = \mathrm{milanezPoly}(a, b, c, d)$. -/
@[expose] def HasMilanezRelation (P : R[X]) (a b c d : R) : Prop :=
  P = milanezPoly a b c d

/-- Unfolding characterization of `HasMilanezRelation`. -/
@[simp]
theorem hasMilanezRelation_iff (P : R[X]) (a b c d : R) :
    HasMilanezRelation P a b c d ↔ P = milanezPoly a b c d :=
  Iff.rfl

/-- Explicit coefficient equivalence for a monic sextic polynomial
$X^6 + p_5 X^5 + p_4 X^4 + p_3 X^3 + p_2 X^2 + p_1 X + p_0$ to satisfy Milanez's relation with
parameters $(a, b, c, d)$. -/
theorem hasMilanezRelation_monic_sextic_iff (p₅ p₄ p₃ p₂ p₁ p₀ a b c d : R) :
    HasMilanezRelation
        (X ^ 6 + Polynomial.C p₅ * X ^ 5 + Polynomial.C p₄ * X ^ 4 +
          Polynomial.C p₃ * X ^ 3 + Polynomial.C p₂ * X ^ 2 +
          Polynomial.C p₁ * X + Polynomial.C p₀) a b c d ↔
      p₅ = -a ∧
      p₄ = -a ^ 2 + 3 * b + 2 * c ∧
      p₃ = a ^ 3 - 2 * a * b - 2 * a * c + 2 * d ∧
      p₂ = -a ^ 2 * b + c ^ 2 + 3 * b ^ 2 - a * d ∧
      p₁ = -a * c ^ 2 - a * b ^ 2 + a ^ 2 * d + 2 * a * b * c - 6 * b * d + 2 * d * c ∧
      p₀ = a * d * b - a * d * c - 2 * b ^ 2 * c + d ^ 2 + b ^ 3 + b * c ^ 2 := by
  rw [hasMilanezRelation_iff, milanezPoly_def]
  constructor
  · intro h
    have c5 := congr_arg (fun q : R[X] => q.coeff 5) h
    have c4 := congr_arg (fun q : R[X] => q.coeff 4) h
    have c3 := congr_arg (fun q : R[X] => q.coeff 3) h
    have c2 := congr_arg (fun q : R[X] => q.coeff 2) h
    have c1 := congr_arg (fun q : R[X] => q.coeff 1) h
    have c0 := congr_arg (fun q : R[X] => q.coeff 0) h
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at c5 c4 c3 c2 c1 c0
    norm_num at c5 c4 c3 c2 c1 c0
    exact ⟨c5, c4, c3, by linear_combination c2, by linear_combination c1, c0⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl

/-- Factorization of Martinelli's degree-10 resolvent polynomial into `milanezQuartic a c d`
and `milanezPoly a b c d` when the depressed quintic splits as
$(X^2 - a X + b)(X^3 + a X^2 + c X + d)$. -/
theorem martinelliPoly_milanez_factorization (a b c d : R) :
    martinelliPoly (-a ^ 2 + b + c) (a * b - a * c + d) (b * c - a * d) (b * d) =
      milanezQuartic a c d * milanezPoly a b c d := by
  rw [martinelliPoly_def, milanezQuartic_def, milanezPoly_def]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
  ring

end MilanezDefinitions

section CrossSumCharacterization

variable {R : Type*} [CommRing R]

/-- The monic sextic polynomial $\prod_{i=1}^{2} \prod_{j=1}^{3} (X - (u_i + v_j))$ whose roots
are the six pairwise sums of roots $(u_1, u_2)$ and $(v_1, v_2, v_3)$. -/
@[expose] noncomputable def crossSumSextic (u₁ u₂ v₁ v₂ v₃ : R) : R[X] :=
  (X - Polynomial.C (u₁ + v₁)) * (X - Polynomial.C (u₁ + v₂)) * (X - Polynomial.C (u₁ + v₃)) *
  (X - Polynomial.C (u₂ + v₁)) * (X - Polynomial.C (u₂ + v₂)) * (X - Polynomial.C (u₂ + v₃))

/-- Definition of `crossSumSextic`. -/
theorem crossSumSextic_def (u₁ u₂ v₁ v₂ v₃ : R) :
    crossSumSextic u₁ u₂ v₁ v₂ v₃ =
      (X - Polynomial.C (u₁ + v₁)) * (X - Polynomial.C (u₁ + v₂)) *
        (X - Polynomial.C (u₁ + v₃)) *
      (X - Polynomial.C (u₂ + v₁)) * (X - Polynomial.C (u₂ + v₂)) *
        (X - Polynomial.C (u₂ + v₃)) :=
  rfl

private lemma prod_two_linear_factors (u₁ u₂ : R) :
    (X - Polynomial.C u₁) * (X - Polynomial.C u₂) =
      X ^ 2 + Polynomial.C (-(u₁ + u₂)) * X + Polynomial.C (u₁ * u₂) := by
  simp only [map_add, map_neg, map_mul]
  ring

private lemma prod_three_linear_factors (v₁ v₂ v₃ : R) :
    (X - Polynomial.C v₁) * (X - Polynomial.C v₂) * (X - Polynomial.C v₃) =
      X ^ 3 + Polynomial.C (-(v₁ + v₂ + v₃)) * X ^ 2 +
        Polynomial.C (v₁ * v₂ + v₁ * v₃ + v₂ * v₃) * X + Polynomial.C (-(v₁ * v₂ * v₃)) := by
  simp only [map_add, map_neg, map_mul]
  ring

/-- When $X^2 - a X + b = (X - u_1)(X - u_2)$ and $X^3 + a X^2 + c X + d =
(X - v_1)(X - v_2)(X - v_3)$ over a commutative ring $R$, Milanez's sextic polynomial
`milanezPoly a b c d` splits identically into the six linear factors $X - (u_i + v_j)$. -/
theorem milanezPoly_eq_crossSumSextic {a b c d u₁ u₂ v₁ v₂ v₃ : R}
    (hq : splittableQuinticFactor2 a b = (X - Polynomial.C u₁) * (X - Polynomial.C u₂))
    (hc : splittableQuinticFactor3 a c d =
      (X - Polynomial.C v₁) * (X - Polynomial.C v₂) * (X - Polynomial.C v₃)) :
    milanezPoly a b c d = crossSumSextic u₁ u₂ v₁ v₂ v₃ := by
  rw [splittableQuinticFactor2_def, prod_two_linear_factors] at hq
  rw [splittableQuinticFactor3_def, prod_three_linear_factors] at hc
  have hq1 := congr_arg (fun p : R[X] => p.coeff 1) hq
  have hq0 := congr_arg (fun p : R[X] => p.coeff 0) hq
  have hc2 := congr_arg (fun p : R[X] => p.coeff 2) hc
  have hc1 := congr_arg (fun p : R[X] => p.coeff 1) hc
  have hc0 := congr_arg (fun p : R[X] => p.coeff 0) hc
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hq1 hq0 hc2 hc1 hc0
  norm_num at hq1 hq0 hc2 hc1 hc0
  have ha : a = u₁ + u₂ := by linear_combination -hq1
  have hv3 : v₃ = -a - v₁ - v₂ := by linear_combination hc2
  rw [milanezPoly_def, crossSumSextic_def, hq0, hc1, hc0, hv3, ha]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  ring

/-- If $u$ is a root of $X^2 - a X + b$ and $v$ is a root of $X^3 + a X^2 + c X + d$ over any
commutative ring $R$, then $u + v$ is a root of `milanezPoly a b c d`. -/
theorem eval_milanezPoly_eq_zero_of_add_roots {a b c d u v : R}
    (hu : u ^ 2 - a * u + b = 0) (hv : v ^ 3 + a * v ^ 2 + c * v + d = 0) :
    (milanezPoly a b c d).eval (u + v) = 0 := by
  have hb : b = a * u - u ^ 2 := by linear_combination hu
  have hd : d = -(v ^ 3 + a * v ^ 2 + c * v) := by linear_combination hv
  rw [eval_milanezPoly, hb, hd]
  ring

end CrossSumCharacterization

section SolvabilityByRadicals

private lemma quadratic_root_mem_solvableByRad {F E : Type*} [Field F] [Field E] [Algebra F E]
    [NeZero (2 : F)] (a b : F) {u : E}
    (hu : (splittableQuinticFactor2 (algebraMap F E a) (algebraMap F E b)).eval u = 0) :
    u ∈ solvableByRad F E := by
  rw [eval_splittableQuinticFactor2] at hu
  have h2ne : (2 : E) ≠ 0 := by
    have h := (map_ne_zero_iff (algebraMap F E) (RingHom.injective _)).mpr (NeZero.ne (2 : F))
    simpa only [map_ofNat] using h
  have hsq : (2 * u - algebraMap F E a) ^ 2 = algebraMap F E (a ^ 2 - 4 * b) := by
    rw [map_sub, map_pow, map_mul, map_ofNat]
    linear_combination 4 * hu
  have hmem_sq : (2 * u - algebraMap F E a) ^ 2 ∈ solvableByRad F E := by
    rw [hsq]
    exact algebraMap_mem (solvableByRad F E) _
  have hmem_lin : 2 * u - algebraMap F E a ∈ solvableByRad F E :=
    solvableByRad.rad_mem (by decide : 2 ≠ 0) hmem_sq
  have ha_mem : algebraMap F E a ∈ solvableByRad F E := algebraMap_mem _ a
  have h2_mem : (2 : E) ∈ solvableByRad F E := by
    simpa only [map_ofNat] using algebraMap_mem (solvableByRad F E) (2 : F)
  have hu2 : 2 * u ∈ solvableByRad F E := by
    simpa only [sub_add_cancel] using add_mem hmem_lin ha_mem
  have hu_eq : u = (2 * u) / 2 := (mul_div_cancel_left₀ u h2ne).symm
  rw [hu_eq]
  exact div_mem hu2 h2_mem

private lemma cubic_root_mem_solvableByRad {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsAlgClosed E] [NeZero (2 : F)] [NeZero (3 : F)] (a c d : F) {v : E}
    (hv : (splittableQuinticFactor3 (algebraMap F E a)
      (algebraMap F E c) (algebraMap F E d)).eval v = 0) :
    v ∈ solvableByRad F E := by
  rw [eval_splittableQuinticFactor3] at hv
  have h2ne : (2 : E) ≠ 0 := by
    have h := (map_ne_zero_iff (algebraMap F E) (RingHom.injective _)).mpr (NeZero.ne (2 : F))
    simpa only [map_ofNat] using h
  have h3ne : (3 : E) ≠ 0 := by
    have h := (map_ne_zero_iff (algebraMap F E) (RingHom.injective _)).mpr (NeZero.ne (3 : F))
    simpa only [map_ofNat] using h
  have h4ne : (4 : E) ≠ 0 := by
    have : (4 : E) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2ne h2ne
  let α : E := algebraMap F E a
  let γ : E := algebraMap F E c
  let δ : E := algebraMap F E d
  let p : E := algebraMap F E (3 * c - a ^ 2)
  let q : E := algebraMap F E (2 * a ^ 3 - 9 * a * c + 27 * d)
  let y : E := 3 * v + α
  have hp_mem : p ∈ solvableByRad F E := algebraMap_mem _ _
  have hq_mem : q ∈ solvableByRad F E := algebraMap_mem _ _
  have hy_eq : y ^ 3 + 3 * p * y + q = 0 := by
    dsimp only [y, p, q, α, γ, δ]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    linear_combination 27 * hv
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (q ^ 2 + 4 * p ^ 3) (by decide : 0 < 2)
  have hw_mem : w ∈ solvableByRad F E := by
    refine solvableByRad.rad_mem (by decide : 2 ≠ 0) ?_
    rw [hw]
    exact add_mem (pow_mem hq_mem 2) (mul_mem (by norm_num) (pow_mem hp_mem 3))
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((-q + w) / 2) (by decide : 0 < 3)
  have hz_mem : z ∈ solvableByRad F E := by
    refine solvableByRad.rad_mem (by decide : 3 ≠ 0) ?_
    rw [hz]
    exact div_mem (add_mem (neg_mem hq_mem) hw_mem) (by norm_num)
  have hy_mem : y ∈ solvableByRad F E := by
    by_cases hz0 : z = 0
    · have hqw : (-q + w) / 2 = 0 := by rw [← hz, hz0]; norm_num
      have hwq : w = q := by
        have h1 : -q + w = 0 := (div_eq_zero_iff.mp hqw).resolve_right h2ne
        linear_combination h1
      have hp3 : 4 * p ^ 3 = 0 := by
        have h1 : q ^ 2 = q ^ 2 + 4 * p ^ 3 := hwq ▸ hw
        linear_combination -h1
      have hp0 : p = 0 := by
        by_contra hp
        exact mul_ne_zero h4ne (pow_ne_zero 3 hp) hp3
      have hy3 : y ^ 3 = -q := by linear_combination hy_eq - 3 * y * hp0
      refine solvableByRad.rad_mem (by decide : 3 ≠ 0) ?_
      rw [hy3]
      exact neg_mem hq_mem
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : E) (by decide : 0 < 2)
      have hs_mem : s ∈ solvableByRad F E := by
        refine solvableByRad.rad_mem (by decide : 2 ≠ 0) ?_
        rw [hs]
        exact neg_mem (by norm_num)
      let ω : E := (-1 + s) / 2
      have hω_mem : ω ∈ solvableByRad F E :=
        div_mem (add_mem (neg_mem (one_mem (solvableByRad F E))) hs_mem) (by norm_num)
      have hω_quad : ω ^ 2 + ω + 1 = 0 := by
        dsimp only [ω]
        field_simp [h2ne]
        linear_combination hs
      let z' : E := -p / z
      have hz'_mem : z' ∈ solvableByRad F E := div_mem (neg_mem hp_mem) hz_mem
      have hzz' : z * z' = -p := mul_div_cancel₀ (-p) hz0
      have hz3_ne : z ^ 3 ≠ 0 := pow_ne_zero 3 hz0
      have hsum3 : z ^ 3 + z' ^ 3 = -q := by
        have hmul4 : 4 * (z ^ 3 * (z ^ 3 + z' ^ 3 + q)) = 0 := by
          have hz'3 : (z * z') ^ 3 = (-p) ^ 3 := congr_arg (· ^ 3) hzz'
          have h1 : 2 * z ^ 3 = -q + w := by
            have := congr_arg (2 * ·) hz
            simpa only [mul_div_cancel₀ _ h2ne] using this
          have h2 : w = 2 * z ^ 3 + q := by linear_combination -h1
          have h3 : (2 * z ^ 3 + q) ^ 2 = q ^ 2 + 4 * p ^ 3 := h2 ▸ hw
          linear_combination h3 + 4 * hz'3
        have hmul : z ^ 3 * (z ^ 3 + z' ^ 3 + q) = 0 := (mul_eq_zero.mp hmul4).resolve_left h4ne
        have hsum0 : z ^ 3 + z' ^ 3 + q = 0 := (mul_eq_zero.mp hmul).resolve_left hz3_ne
        linear_combination hsum0
      have hfactor : (y - (z + z')) * (y - (ω * z + ω ^ 2 * z')) *
          (y - (ω ^ 2 * z + ω * z')) = 0 := by
        have hsum0 : z ^ 3 + z' ^ 3 + q = 0 := by linear_combination hsum3
        have hzz'0 : z * z' + p = 0 := by linear_combination hzz'
        have hf1 : y - (ω * z + ω ^ 2 * z') =
            (y + z' - ω * (z - z')) - (ω ^ 2 + ω + 1) * z' := by ring
        have hf2 : y - (ω ^ 2 * z + ω * z') =
            (y + z + ω * (z - z')) - (ω ^ 2 + ω + 1) * z := by ring
        rw [hf1, hf2, hω_quad]
        simp only [zero_mul, sub_zero]
        calc (y - (z + z')) * (y + z' - ω * (z - z')) * (y + z + ω * (z - z'))
            = (y ^ 3 + 3 * p * y + q) - (z ^ 3 + z' ^ 3 + q) - 3 * y * (z * z' + p) -
                (y - (z + z')) * (z - z') ^ 2 * (ω ^ 2 + ω + 1) := by ring
          _ = 0 := by rw [hy_eq, hsum0, hzz'0, hω_quad]; ring
      rcases mul_eq_zero.mp hfactor with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · have hy1 : y = z + z' := sub_eq_zero.mp h1
          rw [hy1]
          exact add_mem hz_mem hz'_mem
        · have hy2 : y = ω * z + ω ^ 2 * z' := sub_eq_zero.mp h2
          rw [hy2]
          exact add_mem (mul_mem hω_mem hz_mem) (mul_mem (pow_mem hω_mem 2) hz'_mem)
      · have hy3 : y = ω ^ 2 * z + ω * z' := sub_eq_zero.mp h3
        rw [hy3]
        exact add_mem (mul_mem (pow_mem hω_mem 2) hz_mem) (mul_mem hω_mem hz'_mem)
  have hv_eq : v = (y - α) / 3 := by
    dsimp only [y]
    rw [add_sub_cancel_right]
    exact (mul_div_cancel_left₀ v h3ne).symm
  rw [hv_eq]
  exact div_mem (sub_mem hy_mem (algebraMap_mem _ a)) (by norm_num)

private lemma exists_quadratic_roots_of_isAlgClosed {E : Type*} [Field E] [IsAlgClosed E]
    (α β : E) :
    ∃ u₁ u₂ : E, splittableQuinticFactor2 α β = (X - Polynomial.C u₁) * (X - Polynomial.C u₂) := by
  have hdeg : (splittableQuinticFactor2 α β).degree ≠ 0 := by
    rw [splittableQuinticFactor2_def]
    intro h
    have h0 : (X ^ 2 - Polynomial.C α * X + Polynomial.C β).natDegree = 0 :=
      Polynomial.natDegree_eq_of_degree_eq_some h
    have hc : (X ^ 2 - Polynomial.C α * X + Polynomial.C β).coeff 2 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
    norm_num at hc
  obtain ⟨u₁, hu₁⟩ :=
    IsAlgClosed.exists_aeval_eq_zero (k := E) (splittableQuinticFactor2 α β) hdeg
  have hu₁' : u₁ ^ 2 - α * u₁ + β = 0 := by simpa using hu₁
  refine ⟨u₁, α - u₁, ?_⟩
  rw [splittableQuinticFactor2_def, prod_two_linear_factors]
  have hb : β = u₁ * (α - u₁) := by linear_combination hu₁'
  rw [hb]
  simp only [map_add, map_sub, map_neg, map_mul]
  ring

private lemma exists_cubic_roots_of_isAlgClosed {E : Type*} [Field E] [IsAlgClosed E]
    (α γ δ : E) :
    ∃ v₁ v₂ v₃ : E, splittableQuinticFactor3 α γ δ =
      (X - Polynomial.C v₁) * (X - Polynomial.C v₂) * (X - Polynomial.C v₃) := by
  have hdeg3 : (splittableQuinticFactor3 α γ δ).degree ≠ 0 := by
    rw [splittableQuinticFactor3_def]
    intro h
    have h0 :
        (X ^ 3 + Polynomial.C α * X ^ 2 + Polynomial.C γ * X + Polynomial.C δ).natDegree = 0 :=
      Polynomial.natDegree_eq_of_degree_eq_some h
    have hc :
        (X ^ 3 + Polynomial.C α * X ^ 2 + Polynomial.C γ * X + Polynomial.C δ).coeff 3 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
    norm_num at hc
  obtain ⟨v₁, hv₁⟩ :=
    IsAlgClosed.exists_aeval_eq_zero (k := E) (splittableQuinticFactor3 α γ δ) hdeg3
  have hv₁' : v₁ ^ 3 + α * v₁ ^ 2 + γ * v₁ + δ = 0 := by simpa using hv₁
  obtain ⟨v₂, v₃, hquad⟩ := exists_quadratic_roots_of_isAlgClosed (-(α + v₁)) (γ + α * v₁ + v₁ ^ 2)
  refine ⟨v₁, v₂, v₃, ?_⟩
  rw [splittableQuinticFactor2_def] at hquad
  have hq_exp : X ^ 2 + Polynomial.C (α + v₁) * X + Polynomial.C (γ + α * v₁ + v₁ ^ 2) =
      (X - Polynomial.C v₂) * (X - Polynomial.C v₃) := by
    calc X ^ 2 + Polynomial.C (α + v₁) * X + Polynomial.C (γ + α * v₁ + v₁ ^ 2)
        = X ^ 2 - Polynomial.C (-(α + v₁)) * X + Polynomial.C (γ + α * v₁ + v₁ ^ 2) := by
          simp only [map_neg]
          ring
      _ = (X - Polynomial.C v₂) * (X - Polynomial.C v₃) := hquad
  rw [mul_assoc, ← hq_exp, splittableQuinticFactor3_def]
  have hd : δ = -(v₁ * (γ + α * v₁ + v₁ ^ 2)) := by linear_combination hv₁'
  rw [hd]
  simp only [map_add, map_mul, map_pow, map_neg]
  ring

/-- Every root $r \in E$ of a monic sextic polynomial satisfying Milanez's relation over a field
$F$ ($\mathrm{char}(F) \neq 2, 3$) inside an algebraically closed extension $E / F$ belongs to
`solvableByRad F E`. -/
theorem milanezPoly_root_mem_solvableByRad_of_isAlgClosed {F E : Type*} [Field F] [Field E]
    [Algebra F E] [IsAlgClosed E] [NeZero (2 : F)] [NeZero (3 : F)]
    {P : F[X]} {a b c d : F} (hrel : HasMilanezRelation P a b c d)
    {r : E} (hr : P.aeval r = 0) :
    r ∈ solvableByRad F E := by
  rw [hasMilanezRelation_iff] at hrel
  subst hrel
  let α : E := algebraMap F E a
  let β : E := algebraMap F E b
  let γ : E := algebraMap F E c
  let δ : E := algebraMap F E d
  obtain ⟨u₁, u₂, hq⟩ := exists_quadratic_roots_of_isAlgClosed α β
  obtain ⟨v₁, v₂, v₃, hc⟩ := exists_cubic_roots_of_isAlgClosed α γ δ
  have hu₁ : u₁ ∈ solvableByRad F E := by
    apply quadratic_root_mem_solvableByRad a b
    rw [hq]
    simp
  have hu₂ : u₂ ∈ solvableByRad F E := by
    apply quadratic_root_mem_solvableByRad a b
    rw [hq]
    simp
  have hv₁ : v₁ ∈ solvableByRad F E := by
    apply cubic_root_mem_solvableByRad a c d
    rw [hc]
    simp
  have hv₂ : v₂ ∈ solvableByRad F E := by
    apply cubic_root_mem_solvableByRad a c d
    rw [hc]
    simp
  have hv₃ : v₃ ∈ solvableByRad F E := by
    apply cubic_root_mem_solvableByRad a c d
    rw [hc]
    simp
  have hmap : (milanezPoly a b c d).map (algebraMap F E) = milanezPoly α β γ δ := by
    rw [milanezPoly_def, milanezPoly_def]
    dsimp only [α, β, γ, δ]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat,
      map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
  rw [aeval_def, eval₂_eq_eval_map, hmap, milanezPoly_eq_crossSumSextic hq hc,
    crossSumSextic_def] at hr
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hr
  rcases hr with (((((h | h) | h) | h) | h) | h) <;> rw [h]
  · exact add_mem hu₁ hv₁
  · exact add_mem hu₁ hv₂
  · exact add_mem hu₁ hv₃
  · exact add_mem hu₂ hv₁
  · exact add_mem hu₂ hv₂
  · exact add_mem hu₂ hv₃

/-- For any field extension $E / F$ ($\mathrm{char}(F) \neq 2, 3$) and any root $r \in E$ of a
sextic satisfying Milanez's relation over $F$, its image in `AlgebraicClosure E` lies in
`solvableByRad F (AlgebraicClosure E)`. -/
theorem milanezPoly_root_mem_solvableByRad_algClosure {F E : Type*} [Field F] [Field E]
    [Algebra F E] [NeZero (2 : F)] [NeZero (3 : F)]
    {P : F[X]} {a b c d : F} (hrel : HasMilanezRelation P a b c d)
    {r : E} (hr : P.aeval r = 0) :
    algebraMap E (AlgebraicClosure E) r ∈ solvableByRad F (AlgebraicClosure E) := by
  have hr' : P.aeval (algebraMap E (AlgebraicClosure E) r) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map] at hr
    rw [aeval_def, IsScalarTower.algebraMap_eq F E (AlgebraicClosure E),
      ← Polynomial.eval₂_map, Polynomial.eval₂_at_apply, hr, map_zero]
  exact milanezPoly_root_mem_solvableByRad_of_isAlgClosed hrel hr'

end SolvabilityByRadicals

end Papers.arxiv_2101_02025

end
