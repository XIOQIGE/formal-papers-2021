module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashi Chourasiya, Md Kashif Jamal,
   Bibekananda Maji, "A new Ramanujan-type identity for $L(2k+1,\chi_1)$", arXiv:2112.09322,
   https://arxiv.org/abs/2112.09322, DOI: https://doi.org/10.1007/s11139-022-00661-6. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Ramanujan-Type Polynomials and Their Root Structure

This module formalizes under standard Lean axioms the classical Ramanujan polynomial
$R_{2k+1}(z)$, the Ramanujan-type polynomial $\mathfrak{R}_{2k+1,p}(z)$ associated with a modulus
$p$, its reciprocal symmetry, coefficient sign pattern, root multiplicity at the origin, absence
of nonzero real roots, explicit special evaluations, and an unconditional proof characterizing all
common complex roots of $\mathfrak{R}_{2k+1,p}(z)$ and $(pz)^{2k} - 1$.

## Main declarations

- `Papers.arxiv_2112_09322.ramanujanPolynomial`: classical Ramanujan polynomial $R_{2k+1}(z)$.
- `Papers.arxiv_2112_09322.ramanujanTypePoly`: Ramanujan-type polynomial $\mathfrak{R}_{2k+1,p}$.
- `Papers.arxiv_2112_09322.ramanujanTypeScaledPoly`: rescaled polynomial
  $\mathfrak{R}_{2k+1,p}(z/p)$.
- `Papers.arxiv_2112_09322.ramanujanTypeScaledPoly_reciprocal`: reciprocal functional equation.
- `Papers.arxiv_2112_09322.natDegree_ramanujanTypePoly`,
  `Papers.arxiv_2112_09322.rootMultiplicity_zero_ramanujanTypePoly`,
  `Papers.arxiv_2112_09322.aeval_real_ramanujanTypePoly_eq_zero_iff`: degree $2k$, double root
  at $0$, and absence of nonzero real roots for $p \ge 2$ and $k \ge 1$.
- `Papers.arxiv_2112_09322.RamanujanTypePolyRootConjecture`: unimodular simple-root conjecture,
  together with unconditional proofs for $k = 1$ and $k = 2$.
- `Papers.arxiv_2112_09322.ramanujanTypePoly_common_roots_even`,
  `Papers.arxiv_2112_09322.ramanujanTypePoly_common_roots_odd`,
  `Papers.arxiv_2112_09322.ramanujanTypePoly_common_roots_uhp`: unconditional determination in
  standard Lean axioms of the common roots of $\mathfrak{R}_{2k+1,p}(z)$ and $(pz)^{2k} - 1$.

## Source correspondence

- Equation (1.6): `ramanujanPolynomial`.
- Equation (2.14): `ramanujanTypePoly` and
  `ramanujanTypeScaledPoly`.
- Section 5 reciprocal property (`main.tex`, line 726): `coeff_ramanujanTypeScaledPoly_symm` and
  `ramanujanTypeScaledPoly_reciprocal`.
- Conjecture 2.9: `RamanujanTypePolyRootConjecture`,
  `ramanujanTypePolyRootConjecture_one`, and `ramanujanTypePolyRootConjecture_two`.
- Conjecture 2.10: `ramanujanTypePoly_common_roots_even`,
  `ramanujanTypePoly_common_roots_odd`, and `ramanujanTypePoly_common_roots_uhp`.
- Section 5, Table 1 (`\label{Numerical_Zeros}`, lines 743--755):
  `ramanujanTypeScaledPoly_two_one` through `ramanujanTypeScaledPoly_seven_four`.

## Formalization Notes

- In `arXiv:2112.09322`, Conjecture 2.10 (`main.tex`, line 405) reads: "and if $2 \nmid k$, they
  do have any common roots", omitting "not" by typographical slip (compare `main.tex`, line 714:
  "if $2 \nmid k$, they do not have any common roots"). The theorem
  `not_exists_common_root_two_one` witnesses on $(p, k) = (2, 1)$ that $\mathfrak{R}_{3,2}(z)$ and
  $(2z)^2 - 1$ have no common complex roots, and `ramanujanTypePoly_common_roots_odd` establishes
  the intended statement for all $p \ge 2$ and odd $k \ge 1$.
-/

@[expose] public section

namespace Papers.arxiv_2112_09322

/-! ### Classical Ramanujan polynomial and Ramanujan-type polynomials -/

/-- Classical Ramanujan polynomial
$R_{2k+1}(z) = \sum_{j=0}^{k+1} \frac{B_{2j}}{(2j)!}\frac{B_{2k+2-2j}}{(2k+2-2j)!} z^{2k+2-2j}$. -/
noncomputable def ramanujanPolynomial (k : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (k + 2),
    Polynomial.C ((bernoulli (2 * j) / (2 * j).factorial) *
      (bernoulli (2 * k + 2 - 2 * j) / (2 * k + 2 - 2 * j).factorial)) *
    Polynomial.X ^ (2 * k + 2 - 2 * j)

/-- Unfolding lemma for `ramanujanPolynomial`. -/
theorem ramanujanPolynomial_def (k : ℕ) :
    ramanujanPolynomial k = ∑ j ∈ Finset.range (k + 2),
      Polynomial.C ((bernoulli (2 * j) / (2 * j).factorial) *
        (bernoulli (2 * k + 2 - 2 * j) / (2 * k + 2 - 2 * j).factorial)) *
      Polynomial.X ^ (2 * k + 2 - 2 * j) := rfl

/-- Evaluation of `ramanujanPolynomial` in any $\mathbb{Q}$-algebra. -/
@[simp, grind =]
theorem aeval_ramanujanPolynomial {A : Type*} [CommSemiring A] [Algebra ℚ A] (k : ℕ) (z : A) :
    Polynomial.aeval z (ramanujanPolynomial k) = ∑ j ∈ Finset.range (k + 2),
      algebraMap ℚ A ((bernoulli (2 * j) / (2 * j).factorial) *
        (bernoulli (2 * k + 2 - 2 * j) / (2 * k + 2 - 2 * j).factorial)) *
      z ^ (2 * k + 2 - 2 * j) := by
  rw [ramanujanPolynomial, map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]

/-- Ramanujan-type polynomial associated with modulus $p$ and parameter $k$. -/
noncomputable def ramanujanTypePoly (p k : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.Icc 1 k,
    Polynomial.C (((p : ℚ) ^ (2 * j) - 1) * ((p : ℚ) ^ (2 * k + 2 - 2 * j) - 1) *
      (bernoulli (2 * j) / (2 * j).factorial) *
      (bernoulli (2 * k + 2 - 2 * j) / (2 * k + 2 - 2 * j).factorial) *
      (p : ℚ) ^ (2 * k + 2 - 2 * j)) *
    Polynomial.X ^ (2 * k + 2 - 2 * j)

/-- Unfolding lemma for `ramanujanTypePoly`. -/
theorem ramanujanTypePoly_def (p k : ℕ) :
    ramanujanTypePoly p k = ∑ j ∈ Finset.Icc 1 k,
      Polynomial.C (((p : ℚ) ^ (2 * j) - 1) * ((p : ℚ) ^ (2 * k + 2 - 2 * j) - 1) *
        (bernoulli (2 * j) / (2 * j).factorial) *
        (bernoulli (2 * k + 2 - 2 * j) / (2 * k + 2 - 2 * j).factorial) *
        (p : ℚ) ^ (2 * k + 2 - 2 * j)) *
      Polynomial.X ^ (2 * k + 2 - 2 * j) := rfl

/-- Evaluation of `ramanujanTypePoly` in any $\mathbb{Q}$-algebra. -/
@[simp, grind =]
theorem aeval_ramanujanTypePoly {A : Type*} [CommSemiring A] [Algebra ℚ A] (p k : ℕ) (z : A) :
    Polynomial.aeval z (ramanujanTypePoly p k) = ∑ j ∈ Finset.Icc 1 k,
      algebraMap ℚ A (((p : ℚ) ^ (2 * j) - 1) * ((p : ℚ) ^ (2 * k + 2 - 2 * j) - 1) *
        (bernoulli (2 * j) / (2 * j).factorial) *
        (bernoulli (2 * k + 2 - 2 * j) / (2 * k + 2 - 2 * j).factorial) *
        (p : ℚ) ^ (2 * k + 2 - 2 * j)) *
      z ^ (2 * k + 2 - 2 * j) := by
  rw [ramanujanTypePoly, map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]

/-- Rescaled Ramanujan-type polynomial $\mathfrak{R}_{2k+1,p}(z/p)$. -/
noncomputable def ramanujanTypeScaledPoly (p k : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.Icc 1 k,
    Polynomial.C (((p : ℚ) ^ (2 * j) - 1) * ((p : ℚ) ^ (2 * k + 2 - 2 * j) - 1) *
      (bernoulli (2 * j) / (2 * j).factorial) *
      (bernoulli (2 * k + 2 - 2 * j) / (2 * k + 2 - 2 * j).factorial)) *
    Polynomial.X ^ (2 * k + 2 - 2 * j)

/-- Unfolding lemma for `ramanujanTypeScaledPoly`. -/
theorem ramanujanTypeScaledPoly_def (p k : ℕ) :
    ramanujanTypeScaledPoly p k = ∑ j ∈ Finset.Icc 1 k,
      Polynomial.C (((p : ℚ) ^ (2 * j) - 1) * ((p : ℚ) ^ (2 * k + 2 - 2 * j) - 1) *
        (bernoulli (2 * j) / (2 * j).factorial) *
        (bernoulli (2 * k + 2 - 2 * j) / (2 * k + 2 - 2 * j).factorial)) *
      Polynomial.X ^ (2 * k + 2 - 2 * j) := rfl

/-- Evaluation of `ramanujanTypeScaledPoly` in any $\mathbb{Q}$-algebra. -/
@[simp, grind =]
theorem aeval_ramanujanTypeScaledPoly {A : Type*} [CommSemiring A] [Algebra ℚ A]
    (p k : ℕ) (z : A) :
    Polynomial.aeval z (ramanujanTypeScaledPoly p k) = ∑ j ∈ Finset.Icc 1 k,
      algebraMap ℚ A (((p : ℚ) ^ (2 * j) - 1) * ((p : ℚ) ^ (2 * k + 2 - 2 * j) - 1) *
        (bernoulli (2 * j) / (2 * j).factorial) *
        (bernoulli (2 * k + 2 - 2 * j) / (2 * k + 2 - 2 * j).factorial)) *
      z ^ (2 * k + 2 - 2 * j) := by
  rw [ramanujanTypeScaledPoly, map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]

/-- Evaluating `ramanujanTypePoly p k` at $z$ equals evaluating `ramanujanTypeScaledPoly p k` at
$p z$. -/
theorem aeval_ramanujanTypePoly_eq_aeval_scaled {A : Type*} [CommSemiring A] [Algebra ℚ A]
    (p k : ℕ) (z : A) :
    Polynomial.aeval z (ramanujanTypePoly p k) =
      Polynomial.aeval ((p : A) * z) (ramanujanTypeScaledPoly p k) := by
  rw [aeval_ramanujanTypePoly, aeval_ramanujanTypeScaledPoly]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [map_mul (algebraMap ℚ A), map_pow, map_natCast, mul_pow, mul_assoc]

/-! ### Reciprocal symmetry and coefficient signs -/

private theorem sum_Icc_reflect {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.Icc a b, f j = ∑ j ∈ Finset.Icc a b, f (a + b - j) := by
  refine Finset.sum_bij (fun j _ => a + b - j) ?_ ?_ ?_ ?_
  · intro j hj; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i hi j hj _; have := (Finset.mem_Icc.mp hi).2; have := (Finset.mem_Icc.mp hj).2; omega
  · intro j hj; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj
    exact ⟨a + b - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj
    rw [show a + b - (a + b - j) = j by omega]

private noncomputable def scaledTermCoeff (p k j : ℕ) : ℚ :=
  ((p : ℚ) ^ (2 * j) - 1) * ((p : ℚ) ^ (2 * k + 2 - 2 * j) - 1) *
    (bernoulli (2 * j) / (2 * j).factorial) *
    (bernoulli (2 * k + 2 - 2 * j) / (2 * k + 2 - 2 * j).factorial)

private theorem scaledTermCoeff_symm {p k j : ℕ} (hj : j ∈ Finset.Icc 1 k) :
    scaledTermCoeff p k (k + 1 - j) = scaledTermCoeff p k j := by
  obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
  unfold scaledTermCoeff
  rw [show 2 * k + 2 - 2 * (k + 1 - j) = 2 * j by omega,
    show 2 * (k + 1 - j) = 2 * k + 2 - 2 * j by omega]; ring

private theorem coeff_sum_Icc_even (k : ℕ) (f : ℕ → ℚ) {j : ℕ} (hj : j ∈ Finset.Icc 1 k) :
    (∑ i ∈ Finset.Icc 1 k, Polynomial.C (f i) * Polynomial.X ^ (2 * k + 2 - 2 * i)).coeff
        (2 * k + 2 - 2 * j) = f j := by
  rw [Polynomial.finsetSum_coeff]
  have hsum : ∀ i ∈ Finset.Icc 1 k,
      (Polynomial.C (f i) * Polynomial.X ^ (2 * k + 2 - 2 * i)).coeff (2 * k + 2 - 2 * j) =
        if i = j then f i else 0 := by
    intro i hi
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have := (Finset.mem_Icc.mp hi).2; have := (Finset.mem_Icc.mp hj).2
    split_ifs <;> [ring; omega; omega; ring]
  rw [Finset.sum_congr rfl hsum, Finset.sum_ite_eq' (Finset.Icc 1 k) j]
  simp [hj]

/-- Explicit formula for the even-degree coefficients of `ramanujanTypeScaledPoly`. -/
theorem coeff_ramanujanTypeScaledPoly_even {p k j : ℕ} (hj : j ∈ Finset.Icc 1 k) :
    (ramanujanTypeScaledPoly p k).coeff (2 * k + 2 - 2 * j) =
      ((p : ℚ) ^ (2 * j) - 1) * ((p : ℚ) ^ (2 * k + 2 - 2 * j) - 1) *
        (bernoulli (2 * j) / (2 * j).factorial) *
        (bernoulli (2 * k + 2 - 2 * j) / (2 * k + 2 - 2 * j).factorial) :=
  coeff_sum_Icc_even k (scaledTermCoeff p k) hj

/-- Explicit formula for the even-degree coefficients of `ramanujanTypePoly`. -/
theorem coeff_ramanujanTypePoly_even {p k j : ℕ} (hj : j ∈ Finset.Icc 1 k) :
    (ramanujanTypePoly p k).coeff (2 * k + 2 - 2 * j) =
      (ramanujanTypeScaledPoly p k).coeff (2 * k + 2 - 2 * j) *
        (p : ℚ) ^ (2 * k + 2 - 2 * j) := by
  rw [coeff_ramanujanTypeScaledPoly_even hj]
  exact coeff_sum_Icc_even k (fun i => scaledTermCoeff p k i * (p : ℚ) ^ (2 * k + 2 - 2 * i)) hj

/-- Reciprocal symmetry of the coefficients of `ramanujanTypeScaledPoly`. -/
theorem coeff_ramanujanTypeScaledPoly_symm {p k j : ℕ} (hj : j ∈ Finset.Icc 1 k) :
    (ramanujanTypeScaledPoly p k).coeff (2 * k + 2 - 2 * j) =
      (ramanujanTypeScaledPoly p k).coeff (2 * j) := by
  obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
  have hj' : k + 1 - j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h1 : (ramanujanTypeScaledPoly p k).coeff (2 * k + 2 - 2 * j) = scaledTermCoeff p k j :=
    coeff_ramanujanTypeScaledPoly_even hj
  have h2 : (ramanujanTypeScaledPoly p k).coeff (2 * j) = scaledTermCoeff p k (k + 1 - j) := by
    rw [show 2 * j = 2 * k + 2 - 2 * (k + 1 - j) by omega]
    exact coeff_ramanujanTypeScaledPoly_even hj'
  rw [h1, h2, scaledTermCoeff_symm hj]

/-- Functional equation expressing the reciprocal symmetry of `ramanujanTypeScaledPoly`. -/
theorem ramanujanTypeScaledPoly_reciprocal {p k : ℕ} {w : ℂ} (hw : w ≠ 0) :
    w ^ (2 * k + 2) * Polynomial.aeval w⁻¹ (ramanujanTypeScaledPoly p k) =
      Polynomial.aeval w (ramanujanTypeScaledPoly p k) := by
  rw [aeval_ramanujanTypeScaledPoly, aeval_ramanujanTypeScaledPoly, Finset.mul_sum,
    sum_Icc_reflect 1 k]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
  have hpow : w ^ (2 * k + 2) * (w⁻¹) ^ (2 * k + 2 - 2 * (1 + k - j)) =
      w ^ (2 * k + 2 - 2 * j) := by
    have hadd : 2 * k + 2 = (2 * k + 2 - 2 * j) + (2 * k + 2 - 2 * (1 + k - j)) := by omega
    conv_lhs => lhs; rw [hadd, pow_add]
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hw, one_pow, mul_one]
  change w ^ (2 * k + 2) * (algebraMap ℚ ℂ (scaledTermCoeff p k (1 + k - j)) *
      (w⁻¹) ^ (2 * k + 2 - 2 * (1 + k - j))) =
    algebraMap ℚ ℂ (scaledTermCoeff p k j) * w ^ (2 * k + 2 - 2 * j)
  rw [show 1 + k - j = k + 1 - j by omega] at hpow ⊢
  rw [scaledTermCoeff_symm hj, ← mul_assoc, mul_comm (w ^ (2 * k + 2)), mul_assoc, hpow]

private noncomputable def zetaEven (r : ℕ) : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * r)

private theorem one_le_zetaEven {r : ℕ} (hr : 1 ≤ r) : 1 ≤ zetaEven r := by
  have hsum := hasSum_zeta_nat (k := r) (by omega)
  rw [zetaEven, hsum.tsum_eq]
  simpa using sum_le_hasSum ({1} : Finset ℕ) (fun n _ => by positivity) hsum

private theorem bernoulli_even_div_factorial_eq_zetaEven {r : ℕ} (hr : 1 ≤ r) :
    (-1 : ℝ) ^ (r - 1) * ((bernoulli (2 * r) : ℝ) / (2 * r).factorial) =
      2 * zetaEven r / (2 * Real.pi) ^ (2 * r) := by
  have hsum := (hasSum_zeta_nat (k := r) (by omega)).tsum_eq
  have hsign : (-1 : ℝ) ^ (r + 1) = (-1 : ℝ) ^ (r - 1) := by
    rw [show r + 1 = (r - 1) + 2 by omega, pow_add]; norm_num
  have htwo : (2 : ℝ) ^ (2 * r - 1) = (2 : ℝ) ^ (2 * r) / 2 := by
    rw [show (2 : ℝ) ^ (2 * r) = (2 : ℝ) ^ (2 * r - 1) * 2 by rw [← pow_succ]; congr 1; omega]; ring
  rw [eq_div_iff (pow_ne_zero _ (by positivity))]
  change (-1 : ℝ) ^ (r - 1) * ((bernoulli (2 * r) : ℝ) / (2 * r).factorial) *
      (2 * Real.pi) ^ (2 * r) = 2 * ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * r)
  rw [hsum, hsign, htwo, mul_pow]; ring

/-- Alternating strict positivity of even-indexed Bernoulli numbers:
$(-1)^{m-1} B_{2m} > 0$ for all $m \ge 1$. -/
theorem mul_bernoulli_even_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < (-1 : ℚ) ^ (m - 1) * bernoulli (2 * m) := by
  have hzeta : 0 < zetaEven m := lt_of_lt_of_le zero_lt_one (one_le_zetaEven hm)
  have hfact : 0 < ((2 * m).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * m)
  have hreal : 0 < (-1 : ℝ) ^ (m - 1) * ((bernoulli (2 * m) : ℝ) / (2 * m).factorial) := by
    rw [bernoulli_even_div_factorial_eq_zetaEven hm]; positivity
  have hmul : 0 < (-1 : ℝ) ^ (m - 1) * (bernoulli (2 * m) : ℝ) := by
    have := mul_pos hreal hfact; rwa [mul_assoc, div_mul_cancel₀ _ hfact.ne'] at this
  have hcast : (((-1 : ℚ) ^ (m - 1) * bernoulli (2 * m) : ℚ) : ℝ) =
      (-1 : ℝ) ^ (m - 1) * (bernoulli (2 * m) : ℝ) := by push_cast; rfl
  exact Rat.cast_pos.mp (hcast ▸ hmul)

/-- All active coefficients of `ramanujanTypeScaledPoly p k` carry the strict sign $(-1)^{k-1}$
for $p \ge 2$ and $j \in [1, k]$. -/
theorem sign_mul_coeff_ramanujanTypeScaledPoly_pos {p k j : ℕ}
    (hp : 2 ≤ p) (hj : j ∈ Finset.Icc 1 k) :
    0 < (-1 : ℚ) ^ (k - 1) * (ramanujanTypeScaledPoly p k).coeff (2 * k + 2 - 2 * j) := by
  obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
  rw [coeff_ramanujanTypeScaledPoly_even hj]
  have hb1 := mul_bernoulli_even_pos hj1
  have hb2 := mul_bernoulli_even_pos (m := k + 1 - j) (by omega)
  rw [show k + 1 - j - 1 = k - j by omega,
    show 2 * (k + 1 - j) = 2 * k + 2 - 2 * j by omega] at hb2
  have hp_ge : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp1 : 0 < (p : ℚ) ^ (2 * j) - 1 := by
    have : (1 : ℚ) < (2 : ℚ) ^ (2 * j) := one_lt_pow₀ (by norm_num) (by omega)
    linarith [pow_le_pow_left₀ (by norm_num) hp_ge (2 * j)]
  have hp2 : 0 < (p : ℚ) ^ (2 * k + 2 - 2 * j) - 1 := by
    have : (1 : ℚ) < (2 : ℚ) ^ (2 * k + 2 - 2 * j) := one_lt_pow₀ (by norm_num) (by omega)
    linarith [pow_le_pow_left₀ (by norm_num) hp_ge (2 * k + 2 - 2 * j)]
  have hsign : (-1 : ℚ) ^ (k - 1) = (-1 : ℚ) ^ (j - 1) * (-1 : ℚ) ^ (k - j) := by
    rw [← pow_add]; congr 1; omega
  have hrew : (-1 : ℚ) ^ (k - 1) *
      (((p : ℚ) ^ (2 * j) - 1) * ((p : ℚ) ^ (2 * k + 2 - 2 * j) - 1) *
        (bernoulli (2 * j) / (2 * j).factorial) *
        (bernoulli (2 * k + 2 - 2 * j) / (2 * k + 2 - 2 * j).factorial)) =
    ((p : ℚ) ^ (2 * j) - 1) * ((p : ℚ) ^ (2 * k + 2 - 2 * j) - 1) *
      (((-1 : ℚ) ^ (j - 1) * bernoulli (2 * j)) / (2 * j).factorial) *
      (((-1 : ℚ) ^ (k - j) * bernoulli (2 * k + 2 - 2 * j)) /
        (2 * k + 2 - 2 * j).factorial) := by rw [hsign]; ring
  rw [hrew]; positivity

/-! ### Degree, root multiplicity at zero, and real roots -/

private theorem coeff_two_mul_ramanujanTypePoly_ne_zero {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    (ramanujanTypePoly p k).coeff (2 * k) ≠ 0 := by
  have hj : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
  have hcpos := sign_mul_coeff_ramanujanTypeScaledPoly_pos (p := p) (k := k) hp hj
  simp only [Nat.mul_one, Nat.add_sub_cancel] at hcpos
  have hcne : (ramanujanTypeScaledPoly p k).coeff (2 * k) ≠ 0 := fun hc0 => by simp [hc0] at hcpos
  have hcoeff := coeff_ramanujanTypePoly_even (p := p) hj
  simp only [Nat.mul_one, Nat.add_sub_cancel] at hcoeff
  rw [hcoeff]
  exact mul_ne_zero hcne (pow_ne_zero _ (by exact_mod_cast (by omega : p ≠ 0)))

/-- For $p \ge 2$ and $k \ge 1$, `ramanujanTypePoly p k` is nonzero. -/
theorem ramanujanTypePoly_ne_zero {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    ramanujanTypePoly p k ≠ 0 :=
  fun hzero => coeff_two_mul_ramanujanTypePoly_ne_zero hp hk (by simp [hzero])

/-- For $p \ge 2$ and $k \ge 1$, `ramanujanTypePoly p k` has degree $2k$. -/
theorem natDegree_ramanujanTypePoly {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    (ramanujanTypePoly p k).natDegree = 2 * k := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_
    (coeff_two_mul_ramanujanTypePoly_ne_zero hp hk)
  rw [ramanujanTypePoly]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

private noncomputable def ramanujanTypeDivXSq (p k : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.Icc 1 k,
    Polynomial.C (scaledTermCoeff p k j * (p : ℚ) ^ (2 * k + 2 - 2 * j)) *
      Polynomial.X ^ (2 * k - 2 * j)

private theorem ramanujanTypePoly_eq_divXSq_mul_X_sq (p k : ℕ) :
    ramanujanTypePoly p k = ramanujanTypeDivXSq p k * Polynomial.X ^ 2 := by
  rw [ramanujanTypePoly, ramanujanTypeDivXSq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
  change Polynomial.C (scaledTermCoeff p k j * (p : ℚ) ^ (2 * k + 2 - 2 * j)) *
      Polynomial.X ^ (2 * k + 2 - 2 * j) =
    Polynomial.C (scaledTermCoeff p k j * (p : ℚ) ^ (2 * k + 2 - 2 * j)) *
      Polynomial.X ^ (2 * k - 2 * j) * Polynomial.X ^ 2
  conv_lhs => rhs; rw [show 2 * k + 2 - 2 * j = (2 * k - 2 * j) + 2 by omega, pow_add]
  rw [mul_assoc]

private theorem eval_zero_ramanujanTypeDivXSq_ne_zero {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    (ramanujanTypeDivXSq p k).eval 0 ≠ 0 := by
  rw [ramanujanTypeDivXSq, ← Polynomial.coe_evalRingHom, map_sum]
  have hsum : ∀ j ∈ Finset.Icc 1 k,
      (Polynomial.evalRingHom 0) (Polynomial.C (scaledTermCoeff p k j *
        (p : ℚ) ^ (2 * k + 2 - 2 * j)) * Polynomial.X ^ (2 * k - 2 * j)) =
      if j = k then scaledTermCoeff p k k * (p : ℚ) ^ 2 else 0 := by
    intro j hj
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    split_ifs with h
    · subst h; simp
    · rw [zero_pow (by omega), mul_zero]
  have hk_mem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hk, le_rfl⟩
  rw [Finset.sum_congr rfl hsum, Finset.sum_ite_eq' (Finset.Icc 1 k) k]
  simp only [hk_mem, ↓reduceIte]
  have hcpos := sign_mul_coeff_ramanujanTypeScaledPoly_pos (p := p) (k := k) hp hk_mem
  rw [coeff_ramanujanTypeScaledPoly_even hk_mem] at hcpos
  have hcne : scaledTermCoeff p k k ≠ 0 := fun hc0 => by
    unfold scaledTermCoeff at hc0; rw [hc0, mul_zero] at hcpos; exact lt_irrefl 0 hcpos
  exact mul_ne_zero hcne (pow_ne_zero 2 (by exact_mod_cast (by omega : p ≠ 0)))

/-- Factorization $\mathfrak{R}_{2k+1,p}(X) = X Q(X)$ with $\deg Q = 2k - 1$ for $p \ge 2$ and
$k \ge 1$. -/
theorem exists_eq_X_mul_ramanujanTypePoly {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    ∃ Q : Polynomial ℚ,
      ramanujanTypePoly p k = Polynomial.X * Q ∧ Q ≠ 0 ∧ Q.natDegree = 2 * k - 1 := by
  have hQne : ramanujanTypeDivXSq p k * Polynomial.X ≠ 0 := fun hQ =>
    ramanujanTypePoly_ne_zero hp hk
      (by rw [ramanujanTypePoly_eq_divXSq_mul_X_sq, sq, ← mul_assoc, hQ, zero_mul])
  have hfac : ramanujanTypePoly p k = Polynomial.X * (ramanujanTypeDivXSq p k * Polynomial.X) := by
    rw [ramanujanTypePoly_eq_divXSq_mul_X_sq]; ring
  refine ⟨ramanujanTypeDivXSq p k * Polynomial.X, hfac, hQne, ?_⟩
  have hdeg := natDegree_ramanujanTypePoly hp hk
  rw [hfac, Polynomial.natDegree_X_mul hQne] at hdeg; omega

/-- Over $\mathbb{C}$, the origin $0$ is a root of multiplicity $2$ of `ramanujanTypePoly p k`
for all $p \ge 2$ and $k \ge 1$. -/
theorem rootMultiplicity_zero_ramanujanTypePoly {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    Polynomial.rootMultiplicity 0 ((ramanujanTypePoly p k).map (algebraMap ℚ ℂ)) = 2 := by
  let QC : Polynomial ℂ := (ramanujanTypeDivXSq p k).map (algebraMap ℚ ℂ)
  have heval : QC.eval 0 ≠ 0 := by
    rw [Polynomial.eval_map, ← map_zero (algebraMap ℚ ℂ), Polynomial.eval₂_at_apply, map_zero]
    exact (map_ne_zero (algebraMap ℚ ℂ)).mpr (eval_zero_ramanujanTypeDivXSq_ne_zero hp hk)
  have hQC_ne : QC ≠ 0 := fun h => heval (by simp [h])
  have hfac :
      (ramanujanTypePoly p k).map (algebraMap ℚ ℂ) = QC * (Polynomial.X - Polynomial.C 0) ^ 2 := by
    rw [ramanujanTypePoly_eq_divXSq_mul_X_sq]; simp [QC]
  rw [hfac, Polynomial.rootMultiplicity_mul_X_sub_C_pow hQC_ne,
    Polynomial.rootMultiplicity_eq_zero heval, zero_add]

/-- Over $\mathbb{R}$, $x = 0$ is the unique real root of `ramanujanTypePoly p k` for $p \ge 2$
and $k \ge 1$. -/
theorem aeval_real_ramanujanTypePoly_eq_zero_iff {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) (x : ℝ) :
    Polynomial.aeval x (ramanujanTypePoly p k) = 0 ↔ x = 0 := by
  constructor
  · intro hx
    by_contra hx0
    have hw0 : (p : ℝ) * x ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : p ≠ 0)) hx0
    rw [aeval_ramanujanTypePoly_eq_aeval_scaled] at hx
    have hmul : (-1 : ℝ) ^ (k - 1) *
        Polynomial.aeval ((p : ℝ) * x) (ramanujanTypeScaledPoly p k) = 0 := by rw [hx, mul_zero]
    rw [aeval_ramanujanTypeScaledPoly, Finset.mul_sum] at hmul
    have hpos : 0 < ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (k - 1) *
        (algebraMap ℚ ℝ (((p : ℚ) ^ (2 * j) - 1) * ((p : ℚ) ^ (2 * k + 2 - 2 * j) - 1) *
          (bernoulli (2 * j) / (2 * j).factorial) *
          (bernoulli (2 * k + 2 - 2 * j) / (2 * k + 2 - 2 * j).factorial)) *
          ((p : ℝ) * x) ^ (2 * k + 2 - 2 * j)) := by
      refine Finset.sum_pos (fun j hj => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
      have hc := sign_mul_coeff_ramanujanTypeScaledPoly_pos (p := p) (k := k) hp hj
      rw [coeff_ramanujanTypeScaledPoly_even hj] at hc
      have hcR : 0 < (-1 : ℝ) ^ (k - 1) * algebraMap ℚ ℝ (scaledTermCoeff p k j) := by
        have hcast : (((-1 : ℚ) ^ (k - 1) * scaledTermCoeff p k j : ℚ) : ℝ) =
            (-1 : ℝ) ^ (k - 1) * algebraMap ℚ ℝ (scaledTermCoeff p k j) := by simp [eq_ratCast]
        exact hcast ▸ Rat.cast_pos.mpr hc
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      have hw_pos : 0 < ((p : ℝ) * x) ^ (2 * k + 2 - 2 * j) := by
        rw [show 2 * k + 2 - 2 * j = 2 * (k + 1 - j) by omega, pow_mul]
        exact pow_pos (sq_pos_of_ne_zero hw0) _
      change 0 < (-1 : ℝ) ^ (k - 1) *
        (algebraMap ℚ ℝ (scaledTermCoeff p k j) * ((p : ℝ) * x) ^ (2 * k + 2 - 2 * j))
      linarith [mul_pos hcR hw_pos]
    exact hpos.ne' hmul
  · rintro rfl
    rw [aeval_ramanujanTypePoly]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    rw [zero_pow (by omega), mul_zero]

/-! ### Unimodular simple-root conjecture, small-$k$ proofs, and explicit evaluations -/

/-- Predicate asserting that $\mathfrak{R}_{2k+1,p}(z)$ has double root $0$, no nonzero real roots,
and all nonzero complex roots non-real, simple, and lying on the circle $|z| = 1/p$. -/
def RamanujanTypePolyRootConjecture (p k : ℕ) : Prop :=
  let P : Polynomial ℂ := (ramanujanTypePoly p k).map (algebraMap ℚ ℂ)
  Polynomial.rootMultiplicity 0 P = 2 ∧
    (∀ x : ℝ, Polynomial.aeval x (ramanujanTypePoly p k) = 0 → x = 0) ∧
    (∀ z : ℂ, z ≠ 0 → Polynomial.aeval z (ramanujanTypePoly p k) = 0 →
      z.im ≠ 0 ∧ ‖z‖ = 1 / (p : ℝ) ∧ Polynomial.rootMultiplicity z P = 1)

/-- Unfolding lemma for `RamanujanTypePolyRootConjecture`. -/
theorem ramanujanTypePolyRootConjecture_def (p k : ℕ) :
    RamanujanTypePolyRootConjecture p k =
      (let P : Polynomial ℂ := (ramanujanTypePoly p k).map (algebraMap ℚ ℂ)
       Polynomial.rootMultiplicity 0 P = 2 ∧
         (∀ x : ℝ, Polynomial.aeval x (ramanujanTypePoly p k) = 0 → x = 0) ∧
         (∀ z : ℂ, z ≠ 0 → Polynomial.aeval z (ramanujanTypePoly p k) = 0 →
           z.im ≠ 0 ∧ ‖z‖ = 1 / (p : ℝ) ∧ Polynomial.rootMultiplicity z P = 1)) := rfl

/-- Characterization of `RamanujanTypePolyRootConjecture`. -/
@[simp, grind =]
theorem ramanujanTypePolyRootConjecture_iff (p k : ℕ) :
    RamanujanTypePolyRootConjecture p k ↔
      Polynomial.rootMultiplicity 0 ((ramanujanTypePoly p k).map (algebraMap ℚ ℂ)) = 2 ∧
        (∀ x : ℝ, Polynomial.aeval x (ramanujanTypePoly p k) = 0 → x = 0) ∧
        (∀ z : ℂ, z ≠ 0 → Polynomial.aeval z (ramanujanTypePoly p k) = 0 →
          z.im ≠ 0 ∧ ‖z‖ = 1 / (p : ℝ) ∧
            Polynomial.rootMultiplicity z ((ramanujanTypePoly p k).map (algebraMap ℚ ℂ)) = 1) :=
  Iff.rfl

private theorem bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]

private theorem bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose] at h
  rw [bernoulli_zero, bernoulli_one, bernoulli_two, hb3, bernoulli_four_eq, hb5] at h
  norm_num at h; linarith

private theorem bernoulli_eight_eq : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose] at h
  rw [bernoulli_zero, bernoulli_one, bernoulli_two, hb3, bernoulli_four_eq, hb5,
    bernoulli_six_eq, hb7] at h
  norm_num at h; linarith

private theorem mul_sq_eq_neg_one_iff {p : ℕ} (hp : 2 ≤ p) {z : ℂ} :
    ((p : ℂ) * z) ^ 2 = -1 ↔ z = Complex.I / (p : ℂ) ∨ z = -Complex.I / (p : ℂ) := by
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  constructor
  · intro hw
    have hfac : ((p : ℂ) * z - Complex.I) * ((p : ℂ) * z + Complex.I) = 0 := by
      calc
        ((p : ℂ) * z - Complex.I) * ((p : ℂ) * z + Complex.I) = ((p : ℂ) * z) ^ 2 - Complex.I ^ 2 :=
          by ring
        _ = -1 - (-1) := by rw [hw, Complex.I_sq]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (by rw [eq_div_iff hpC, mul_comm]; exact sub_eq_zero.mp h1)
    · exact Or.inr (by rw [eq_div_iff hpC, mul_comm]; exact eq_neg_of_add_eq_zero_left h2)
  · rintro (rfl | rfl) <;> (rw [mul_div_cancel₀ _ hpC]; simp [Complex.I_sq])

/-- Unconditional proof of `RamanujanTypePolyRootConjecture p 1` for all $p \ge 2$. -/
theorem ramanujanTypePolyRootConjecture_one {p : ℕ} (hp : 2 ≤ p) :
    RamanujanTypePolyRootConjecture p 1 := by
  refine ⟨rootMultiplicity_zero_ramanujanTypePoly hp le_rfl,
    fun x hx => (aeval_real_ramanujanTypePoly_eq_zero_iff hp le_rfl x).mp hx, ?_⟩
  intro z hz hroot
  rw [aeval_ramanujanTypePoly, show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton] at hroot
  have hcne : algebraMap ℚ ℂ (((p : ℚ) ^ (2 * 1) - 1) * ((p : ℚ) ^ (2 * 1 + 2 - 2 * 1) - 1) *
      (bernoulli (2 * 1) / (2 * 1).factorial) *
      (bernoulli (2 * 1 + 2 - 2 * 1) / (2 * 1 + 2 - 2 * 1).factorial) *
      (p : ℚ) ^ (2 * 1 + 2 - 2 * 1)) ≠ 0 := by
    rw [map_ne_zero]
    have hp_ge : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    have hp1 : 0 < (p : ℚ) ^ 2 - 1 := by nlinarith
    have hp2 : 0 < (p : ℚ) ^ 2 := by positivity
    have hpos : (0 : ℚ) < ((p : ℚ) ^ 2 - 1) * ((p : ℚ) ^ 2 - 1) *
        (bernoulli 2 / 2) * (bernoulli 2 / 2) * (p : ℚ) ^ 2 := by rw [bernoulli_two]; positivity
    simpa [Nat.factorial] using hpos.ne'
  exact False.elim
    (hz ((pow_eq_zero_iff (by decide)).mp ((mul_eq_zero.mp hroot).resolve_left hcne)))

/-- Unconditional proof of `RamanujanTypePolyRootConjecture p 2` for all $p \ge 2$. -/
theorem ramanujanTypePolyRootConjecture_two {p : ℕ} (hp : 2 ≤ p) :
    RamanujanTypePolyRootConjecture p 2 := by
  have hk : 1 ≤ 2 := by decide
  refine ⟨rootMultiplicity_zero_ramanujanTypePoly hp hk,
    fun x hx => (aeval_real_ramanujanTypePoly_eq_zero_iff hp hk x).mp hx, ?_⟩
  let c : ℚ := -(((p : ℚ) ^ 2 - 1) * ((p : ℚ) ^ 4 - 1) / 8640)
  have hc_ne : c ≠ 0 := by
    have hp_ge : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    have hp2 : 0 < (p : ℚ) ^ 2 - 1 := by nlinarith
    have hp4 : 0 < (p : ℚ) ^ 4 - 1 := by
      have : (1 : ℚ) < (2 : ℚ) ^ 4 := by norm_num
      linarith [pow_le_pow_left₀ (by norm_num) hp_ge 4]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hp2.ne' hp4.ne') (by norm_num))
  have hpoly : ramanujanTypePoly p 2 =
      Polynomial.C (c * (p : ℚ) ^ 4) * Polynomial.X ^ 4 +
        Polynomial.C (c * (p : ℚ) ^ 2) * Polynomial.X ^ 2 := by
    rw [ramanujanTypePoly, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.factorial,
      bernoulli_two, bernoulli_four_eq]
    congr 2 <;> congr 1 <;> (dsimp [c]; ring)
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hcC : algebraMap ℚ ℂ c ≠ 0 := (map_ne_zero (algebraMap ℚ ℂ)).mpr hc_ne
  intro z hz hroot
  have hroot' : algebraMap ℚ ℂ c * ((p : ℂ) * z) ^ 2 * (((p : ℂ) * z) ^ 2 + 1) = 0 := by
    have haeval : Polynomial.aeval z (ramanujanTypePoly p 2) =
        algebraMap ℚ ℂ (c * (p : ℚ) ^ 4) * z ^ 4 + algebraMap ℚ ℂ (c * (p : ℚ) ^ 2) * z ^ 2 := by
      rw [hpoly, Polynomial.aeval_add, Polynomial.aeval_mul, Polynomial.aeval_mul,
        Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X_pow, Polynomial.aeval_X_pow]
    rw [haeval] at hroot
    calc
      algebraMap ℚ ℂ c * ((p : ℂ) * z) ^ 2 * (((p : ℂ) * z) ^ 2 + 1)
        = algebraMap ℚ ℂ (c * (p : ℚ) ^ 4) * z ^ 4 +
            algebraMap ℚ ℂ (c * (p : ℚ) ^ 2) * z ^ 2 := by
          simp only [map_mul, map_pow, map_natCast]; ring
      _ = 0 := hroot
  have hw2 : ((p : ℂ) * z) ^ 2 = -1 := eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp hroot').resolve_left (mul_ne_zero hcC (pow_ne_zero 2 (mul_ne_zero hpC hz))))
  have hz_cases := (mul_sq_eq_neg_one_iff hp).mp hw2
  have hpR_pos : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have him_ne : z.im ≠ 0 := by
    rcases hz_cases with rfl | rfl
    · rw [← Complex.ofReal_natCast, Complex.div_ofReal_im, Complex.I_im]; positivity
    · rw [← Complex.ofReal_natCast, Complex.div_ofReal_im, Complex.neg_im, Complex.I_im, neg_div]
      exact neg_ne_zero.mpr (by positivity)
  have hnorm : ‖z‖ = 1 / (p : ℝ) := by rcases hz_cases with rfl | rfl <;> simp
  have hmult :
      Polynomial.rootMultiplicity z ((ramanujanTypePoly p 2).map (algebraMap ℚ ℂ)) = 1 := by
    let a4 : ℂ := algebraMap ℚ ℂ (c * (p : ℚ) ^ 4)
    let a2 : ℂ := algebraMap ℚ ℂ (c * (p : ℚ) ^ 2)
    let Qz : Polynomial ℂ := Polynomial.C a4 * Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C z)
    have hz_sq : z ^ 2 = -(1 / (p : ℂ) ^ 2) := by
      rcases hz_cases with rfl | rfl <;> (rw [div_pow]; simp [Complex.I_sq, neg_div])
    have ha4_ne : a4 ≠ 0 := by
      dsimp [a4]; rw [map_mul, map_pow, map_natCast]; exact mul_ne_zero hcC (pow_ne_zero 4 hpC)
    have ha_rel : a4 * z ^ 2 = -a2 := by
      dsimp [a4, a2]; rw [hz_sq, map_mul, map_mul, map_pow, map_pow, map_natCast]; field_simp [hpC]
    have hPfac : (ramanujanTypePoly p 2).map (algebraMap ℚ ℂ) =
        Qz * (Polynomial.X - Polynomial.C z) ^ 1 := by
      rw [hpoly, pow_one, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_pow,
        Polynomial.map_X]
      change Polynomial.C a4 * Polynomial.X ^ 4 + Polynomial.C a2 * Polynomial.X ^ 2 =
        Polynomial.C a4 * Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C z) *
          (Polynomial.X - Polynomial.C z)
      calc
        Polynomial.C a4 * Polynomial.X ^ 4 + Polynomial.C a2 * Polynomial.X ^ 2
          = Polynomial.C a4 * Polynomial.X ^ 4 -
              (Polynomial.C a4 * Polynomial.C z ^ 2) * Polynomial.X ^ 2 := by
            rw [← map_pow Polynomial.C z 2, ← Polynomial.C_mul, ha_rel, Polynomial.C_neg]; ring
        _ = Polynomial.C a4 * Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C z) *
              (Polynomial.X - Polynomial.C z) := by ring
    have hQz_eval : Qz.eval z ≠ 0 := by
      simp only [Qz, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_add, Polynomial.eval_C, ← two_mul]
      exact mul_ne_zero (mul_ne_zero ha4_ne (pow_ne_zero 2 hz)) (mul_ne_zero two_ne_zero hz)
    have hQz_ne : Qz ≠ 0 := fun h => hQz_eval (by simp [h])
    rw [hPfac, Polynomial.rootMultiplicity_mul_X_sub_C_pow hQz_ne,
      Polynomial.rootMultiplicity_eq_zero hQz_eval, zero_add]
  exact ⟨him_ne, hnorm, hmult⟩

private theorem scaledPoly_eq_sum (p k : ℕ) :
    ramanujanTypeScaledPoly p k =
      ∑ j ∈ Finset.Icc 1 k, Polynomial.C (scaledTermCoeff p k j) *
        Polynomial.X ^ (2 * k + 2 - 2 * j) := rfl

private theorem sum_Icc_three {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 3, f j = f 1 + f 2 + f 3 := by
  rw [show Finset.Icc 1 3 = insert 1 {2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), add_assoc]

private theorem sum_Icc_four {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 4, f j = f 1 + f 2 + f 3 + f 4 := by
  rw [show Finset.Icc 1 4 = insert 4 (Finset.Icc 1 3) by decide, Finset.sum_insert (by decide),
    sum_Icc_three, add_comm (f 4)]

private theorem scaledPoly_three_eq {p : ℕ} {a b : ℚ}
    (ha : scaledTermCoeff p 3 1 = a) (hb : scaledTermCoeff p 3 2 = b) :
    ramanujanTypeScaledPoly p 3 =
      Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X ^ 4 +
        Polynomial.C a * Polynomial.X ^ 6 := by
  have hc3 : scaledTermCoeff p 3 3 = a := (scaledTermCoeff_symm (j := 1) (by decide)).trans ha
  rw [scaledPoly_eq_sum, sum_Icc_three, ha, hb, hc3]; ring

private theorem scaledPoly_four_neg_eq {p : ℕ} {a b : ℚ}
    (ha : scaledTermCoeff p 4 1 = -a) (hb : scaledTermCoeff p 4 2 = -b) :
    ramanujanTypeScaledPoly p 4 =
      -Polynomial.C a * Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X ^ 4 -
        Polynomial.C b * Polynomial.X ^ 6 - Polynomial.C a * Polynomial.X ^ 8 := by
  have hc3 : scaledTermCoeff p 4 3 = -b := (scaledTermCoeff_symm (j := 2) (by decide)).trans hb
  have hc4 : scaledTermCoeff p 4 4 = -a := (scaledTermCoeff_symm (j := 1) (by decide)).trans ha
  rw [scaledPoly_eq_sum, sum_Icc_four, ha, hb, hc3, hc4, Polynomial.C_neg, Polynomial.C_neg]; ring

/-- Explicit evaluation $\mathfrak{R}_{3,2}(z/2) = \frac{1}{16} z^2$. -/
theorem ramanujanTypeScaledPoly_two_one :
    ramanujanTypeScaledPoly 2 1 = Polynomial.C (1 / 16) * Polynomial.X ^ 2 := by
  rw [scaledPoly_eq_sum, show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]
  have c1 : scaledTermCoeff 2 1 1 = 1 / 16 := by norm_num [scaledTermCoeff, Nat.factorial]
  rw [c1]

/-- Explicit evaluation $\mathfrak{R}_{5,2}(z/2) = -\frac{1}{192} z^2 - \frac{1}{192} z^4$. -/
theorem ramanujanTypeScaledPoly_two_two :
    ramanujanTypeScaledPoly 2 2 =
      -Polynomial.C (1 / 192) * Polynomial.X ^ 2 - Polynomial.C (1 / 192) * Polynomial.X ^ 4 := by
  rw [scaledPoly_eq_sum, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  have c1 : scaledTermCoeff 2 2 1 = -(1 / 192) := by
    norm_num [scaledTermCoeff, Nat.factorial, bernoulli_four_eq]
  have c2 : scaledTermCoeff 2 2 2 = -(1 / 192) :=
    (scaledTermCoeff_symm (j := 1) (by decide)).trans c1
  rw [c1, c2, Polynomial.C_neg]; ring

/-- Explicit evaluation
$\mathfrak{R}_{9,3}(z/3) = -\frac{41}{11340} z^2 - \frac{13}{4860} z^4
  - \frac{13}{4860} z^6 - \frac{41}{11340} z^8$. -/
theorem ramanujanTypeScaledPoly_three_four :
    ramanujanTypeScaledPoly 3 4 =
      -Polynomial.C (41 / 11340) * Polynomial.X ^ 2 -
        Polynomial.C (13 / 4860) * Polynomial.X ^ 4 -
        Polynomial.C (13 / 4860) * Polynomial.X ^ 6 -
        Polynomial.C (41 / 11340) * Polynomial.X ^ 8 :=
  scaledPoly_four_neg_eq (by norm_num [scaledTermCoeff, Nat.factorial, bernoulli_eight_eq])
    (by norm_num [scaledTermCoeff, Nat.factorial, bernoulli_four_eq, bernoulli_six_eq])

/-- Explicit evaluation
$\mathfrak{R}_{7,5}(z/5) = \frac{31}{30} z^2 + \frac{169}{225} z^4 + \frac{31}{30} z^6$. -/
theorem ramanujanTypeScaledPoly_five_three :
    ramanujanTypeScaledPoly 5 3 =
      Polynomial.C (31 / 30) * Polynomial.X ^ 2 +
        Polynomial.C (169 / 225) * Polynomial.X ^ 4 +
        Polynomial.C (31 / 30) * Polynomial.X ^ 6 :=
  scaledPoly_three_eq (by norm_num [scaledTermCoeff, Nat.factorial, bernoulli_six_eq])
    (by norm_num [scaledTermCoeff, Nat.factorial, bernoulli_four_eq])

/-- Explicit evaluation
$\mathfrak{R}_{9,5}(z/5) = -\frac{4069}{6300} z^2 - \frac{403}{900} z^4
  - \frac{403}{900} z^6 - \frac{4069}{6300} z^8$. -/
theorem ramanujanTypeScaledPoly_five_four :
    ramanujanTypeScaledPoly 5 4 =
      -Polynomial.C (4069 / 6300) * Polynomial.X ^ 2 -
        Polynomial.C (403 / 900) * Polynomial.X ^ 4 -
        Polynomial.C (403 / 900) * Polynomial.X ^ 6 -
        Polynomial.C (4069 / 6300) * Polynomial.X ^ 8 :=
  scaledPoly_four_neg_eq (by norm_num [scaledTermCoeff, Nat.factorial, bernoulli_eight_eq])
    (by norm_num [scaledTermCoeff, Nat.factorial, bernoulli_four_eq, bernoulli_six_eq])

/-- Explicit evaluation
$\mathfrak{R}_{7,7}(z/7) = \frac{1634}{105} z^2 + \frac{100}{9} z^4 + \frac{1634}{105} z^6$. -/
theorem ramanujanTypeScaledPoly_seven_three :
    ramanujanTypeScaledPoly 7 3 =
      Polynomial.C (1634 / 105) * Polynomial.X ^ 2 +
        Polynomial.C (100 / 9) * Polynomial.X ^ 4 +
        Polynomial.C (1634 / 105) * Polynomial.X ^ 6 :=
  scaledPoly_three_eq (by norm_num [scaledTermCoeff, Nat.factorial, bernoulli_six_eq])
    (by norm_num [scaledTermCoeff, Nat.factorial, bernoulli_four_eq])

/-- Explicit evaluation
$\mathfrak{R}_{9,7}(z/7) = -\frac{1201}{63} z^2 - \frac{817}{63} z^4
  - \frac{817}{63} z^6 - \frac{1201}{63} z^8$. -/
theorem ramanujanTypeScaledPoly_seven_four :
    ramanujanTypeScaledPoly 7 4 =
      -Polynomial.C (1201 / 63) * Polynomial.X ^ 2 -
        Polynomial.C (817 / 63) * Polynomial.X ^ 4 -
        Polynomial.C (817 / 63) * Polynomial.X ^ 6 -
        Polynomial.C (1201 / 63) * Polynomial.X ^ 8 :=
  scaledPoly_four_neg_eq (by norm_num [scaledTermCoeff, Nat.factorial, bernoulli_eight_eq])
    (by norm_num [scaledTermCoeff, Nat.factorial, bernoulli_four_eq, bernoulli_six_eq])

/-! ### Common roots with $(pz)^{2k} - 1$ -/

private noncomputable def dCoeff (p k m : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k - 1) *
    (((p : ℝ) ^ (2 * m + 2) - 1) * ((p : ℝ) ^ (2 * k - 2 * m) - 1) *
      ((bernoulli (2 * m + 2) : ℝ) / (2 * m + 2).factorial) *
      ((bernoulli (2 * k - 2 * m) : ℝ) / (2 * k - 2 * m).factorial))

private noncomputable def tdCoeff (p k m : ℕ) : ℝ :=
  (1 - ((p : ℝ) ^ (2 * m + 2))⁻¹) * (1 - ((p : ℝ) ^ (2 * k - 2 * m))⁻¹) *
    zetaEven (m + 1) * zetaEven (k - m)

private theorem dCoeff_symm {p k m : ℕ} (hm : m < k) :
    dCoeff p k (k - 1 - m) = dCoeff p k m := by
  unfold dCoeff
  rw [show 2 * k - 2 * (k - 1 - m) = 2 * m + 2 by omega,
    show 2 * (k - 1 - m) + 2 = 2 * k - 2 * m by omega]; ring

private theorem tdCoeff_symm {p k m : ℕ} (hm : m < k) :
    tdCoeff p k (k - 1 - m) = tdCoeff p k m := by
  unfold tdCoeff
  rw [show 2 * k - 2 * (k - 1 - m) = 2 * m + 2 by omega,
    show 2 * (k - 1 - m) + 2 = 2 * k - 2 * m by omega,
    show k - (k - 1 - m) = m + 1 by omega, show k - 1 - m + 1 = k - m by omega]; ring

private theorem dCoeff_pos {p k m : ℕ} (hp : 2 ≤ p) (hm : m < k) :
    0 < dCoeff p k m := by
  have hj : k - m ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hpos := sign_mul_coeff_ramanujanTypeScaledPoly_pos (p := p) (k := k) hp hj
  rw [coeff_ramanujanTypeScaledPoly_even hj,
    show 2 * k + 2 - 2 * (k - m) = 2 * m + 2 by omega,
    show 2 * (k - m) = 2 * k - 2 * m by omega] at hpos
  have hposR : 0 < (((-1 : ℚ) ^ (k - 1) *
      (((p : ℚ) ^ (2 * k - 2 * m) - 1) * ((p : ℚ) ^ (2 * m + 2) - 1) *
        (bernoulli (2 * k - 2 * m) / (2 * k - 2 * m).factorial) *
        (bernoulli (2 * m + 2) / (2 * m + 2).factorial)) : ℚ) : ℝ) := Rat.cast_pos.mpr hpos
  push_cast at hposR; unfold dCoeff; linarith

private theorem dCoeff_eq_scale_mul_tdCoeff {p k m : ℕ} (hp : 2 ≤ p) (hm : m < k) :
    dCoeff p k m =
      (4 * (p : ℝ) ^ (2 * k + 2) / (2 * Real.pi) ^ (2 * k + 2)) * tdCoeff p k m := by
  have hb1 := bernoulli_even_div_factorial_eq_zetaEven (r := m + 1) (by omega)
  have hb2 := bernoulli_even_div_factorial_eq_zetaEven (r := k - m) (by omega)
  rw [show 2 * (m + 1) = 2 * m + 2 by omega, show m + 1 - 1 = m by omega] at hb1
  rw [show 2 * (k - m) = 2 * k - 2 * m by omega, show k - m - 1 = k - 1 - m by omega] at hb2
  have hsign : (-1 : ℝ) ^ (k - 1) = (-1 : ℝ) ^ m * (-1 : ℝ) ^ (k - 1 - m) := by
    rw [← pow_add]; congr 1; omega
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hp_split : (p : ℝ) ^ (2 * k + 2) = (p : ℝ) ^ (2 * m + 2) * (p : ℝ) ^ (2 * k - 2 * m) := by
    rw [← pow_add]; congr 1; omega
  have hpi_split : (2 * Real.pi) ^ (2 * k + 2) =
      (2 * Real.pi) ^ (2 * m + 2) * (2 * Real.pi) ^ (2 * k - 2 * m) := by
    rw [← pow_add]; congr 1; omega
  have hp_fac1 : (p : ℝ) ^ (2 * m + 2) * (1 - ((p : ℝ) ^ (2 * m + 2))⁻¹) =
      (p : ℝ) ^ (2 * m + 2) - 1 := by rw [mul_sub, mul_one, mul_inv_cancel₀ (pow_ne_zero _ hp_ne)]
  have hp_fac2 : (p : ℝ) ^ (2 * k - 2 * m) * (1 - ((p : ℝ) ^ (2 * k - 2 * m))⁻¹) =
      (p : ℝ) ^ (2 * k - 2 * m) - 1 := by
    rw [mul_sub, mul_one, mul_inv_cancel₀ (pow_ne_zero _ hp_ne)]
  unfold dCoeff tdCoeff
  have hrearr : (-1 : ℝ) ^ (k - 1) *
      (((p : ℝ) ^ (2 * m + 2) - 1) * ((p : ℝ) ^ (2 * k - 2 * m) - 1) *
        ((bernoulli (2 * m + 2) : ℝ) / (2 * m + 2).factorial) *
        ((bernoulli (2 * k - 2 * m) : ℝ) / (2 * k - 2 * m).factorial)) =
    ((p : ℝ) ^ (2 * m + 2) - 1) * ((p : ℝ) ^ (2 * k - 2 * m) - 1) *
      ((-1 : ℝ) ^ m * ((bernoulli (2 * m + 2) : ℝ) / (2 * m + 2).factorial)) *
      ((-1 : ℝ) ^ (k - 1 - m) * ((bernoulli (2 * k - 2 * m) : ℝ) / (2 * k - 2 * m).factorial)) := by
    rw [hsign]; ring
  rw [hrearr, hb1, hb2, hp_split, hpi_split, ← hp_fac1, ← hp_fac2]; ring

private theorem aeval_scaled_eq_dCoeff_sum (p k : ℕ) (w : ℂ) :
    Polynomial.aeval w (ramanujanTypeScaledPoly p k) =
      (-1 : ℂ) ^ (k - 1) * w ^ 2 *
        ∑ m ∈ Finset.range k, ((dCoeff p k m : ℝ) : ℂ) * (w ^ 2) ^ m := by
  rw [aeval_ramanujanTypeScaledPoly, Finset.mul_sum]
  refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
  · intro j hj; obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj; exact Finset.mem_range.mpr (by omega)
  · intro i hi j hj _; have := (Finset.mem_Icc.mp hi).2; have := (Finset.mem_Icc.mp hj).2; omega
  · intro m hm; have := Finset.mem_range.mp hm
    exact ⟨k - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    have h1 : 2 * (k - j) + 2 = 2 * k + 2 - 2 * j := by omega
    have h2 : 2 * k - 2 * (k - j) = 2 * j := by omega
    have hw_pow : w ^ 2 * (w ^ 2) ^ (k - j) = w ^ (2 * k + 2 - 2 * j) := by
      rw [← pow_succ', ← pow_mul]; congr 1
    have hsign_sq : (-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ (k - 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    unfold dCoeff; rw [h2, h1, eq_ratCast]; push_cast
    calc
      ((p : ℂ) ^ (2 * j) - 1) * ((p : ℂ) ^ (2 * k + 2 - 2 * j) - 1) *
          ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
          ((bernoulli (2 * k + 2 - 2 * j) : ℂ) / (2 * k + 2 - 2 * j).factorial) *
          w ^ (2 * k + 2 - 2 * j)
        = ((-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ (k - 1)) *
            (((p : ℂ) ^ (2 * j) - 1) * ((p : ℂ) ^ (2 * k + 2 - 2 * j) - 1) *
              ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
              ((bernoulli (2 * k + 2 - 2 * j) : ℂ) / (2 * k + 2 - 2 * j).factorial)) *
            (w ^ 2 * (w ^ 2) ^ (k - j)) := by rw [hsign_sq, one_mul, hw_pow]
      _ = _ := by ring

/-! ### Zeta bounds and pairing identity on the unit circle -/

private theorem zetaEven_one_eq : zetaEven 1 = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
private theorem zetaEven_two_eq : zetaEven 2 = Real.pi ^ 4 / 90 := hasSum_zeta_four.tsum_eq

private theorem zetaEven_three_eq : zetaEven 3 = Real.pi ^ 6 / 945 := by
  unfold zetaEven
  rw [(hasSum_zeta_nat (k := 3) (by decide)).tsum_eq, bernoulli_six_eq]
  norm_num [Nat.factorial]; ring

private theorem zetaEven_le_of_three_le {r : ℕ} (hr : 3 ≤ r) :
    zetaEven r ≤ 1 + (7 / 5 : ℝ) * (1 / 4 : ℝ) ^ r := by
  have htelescope : ∀ M : ℕ, ∑ n ∈ Finset.range (M + 3), 1 / (n : ℝ) ^ (2 * r) ≤
      1 + (1 / 4 : ℝ) ^ r + (1 / 9 : ℝ) ^ (r - 1) * (1 / 2 - 1 / (M + 2 : ℝ)) := by
    intro M; induction M with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat]
      rw [zero_pow (by omega), div_zero,
        show (1 : ℝ) / (2 : ℝ) ^ (2 * r) = (1 / 4 : ℝ) ^ r by rw [one_div_pow, pow_mul]; norm_num]
      norm_num
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have hterm : 1 / ((M + 3 : ℕ) : ℝ) ^ (2 * r) ≤
          (1 / 9 : ℝ) ^ (r - 1) * (1 / (M + 2 : ℝ) - 1 / (M + 3 : ℝ)) := by
        have hm2_pos : (0 : ℝ) < (M + 2 : ℝ) := by positivity
        have hm3_pos : (0 : ℝ) < (M + 3 : ℝ) := by positivity
        have hsub : 1 / (M + 2 : ℝ) - 1 / (M + 3 : ℝ) = 1 / ((M + 2 : ℝ) * (M + 3 : ℝ)) := by
          field_simp; ring
        have hpow_split : ((M + 3 : ℕ) : ℝ) ^ (2 * r) =
            (((M : ℝ) + 3) ^ 2) ^ (r - 1) * ((M : ℝ) + 3) ^ 2 := by
          rw [show ((M + 3 : ℕ) : ℝ) = (M : ℝ) + 3 by push_cast; ring, ← pow_mul, ← pow_add]
          congr 1; omega
        have hprod : (9 : ℝ) ^ (r - 1) * (((M : ℝ) + 2) * ((M : ℝ) + 3)) ≤
            (((M : ℝ) + 3) ^ 2) ^ (r - 1) * ((M : ℝ) + 3) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (by nlinarith) _) (by nlinarith)
            (by positivity) (by positivity)
        rw [hsub, one_div_pow, div_mul_div_comm, one_mul, hpow_split]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) hprod
      have hstep : 1 / 2 - 1 / (M + 2 : ℝ) + (1 / (M + 2 : ℝ) - 1 / (M + 3 : ℝ)) =
          1 / 2 - 1 / ((M + 1 : ℕ) + 2 : ℝ) := by push_cast; ring
      have hnonneg : 0 ≤ (1 / 9 : ℝ) ^ (r - 1) := by positivity
      nlinarith
  have htail : (1 / 9 : ℝ) ^ (r - 1) * (1 / 2) ≤ (2 / 5 : ℝ) * (1 / 4 : ℝ) ^ r := by
    have hsplit : (1 / 9 : ℝ) ^ (r - 1) * (1 / 2) =
        2 * (4 / 9 : ℝ) ^ (r - 1) * (1 / 4 : ℝ) ^ r := by
      conv_rhs => rhs; rw [show r = (r - 1) + 1 by omega, pow_succ]
      rw [show (1 / 9 : ℝ) = (4 / 9 : ℝ) * (1 / 4 : ℝ) by norm_num, mul_pow]; ring
    rw [hsplit]
    have h49 : (4 / 9 : ℝ) ^ (r - 1) ≤ (4 / 9 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h4pos : 0 ≤ (1 / 4 : ℝ) ^ r := by positivity
    nlinarith
  refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun N => ?_
  rcases lt_or_ge N 3 with hN | hN
  · interval_cases N
    · rw [Finset.range_zero, Finset.sum_empty]; positivity
    · rw [Finset.sum_range_one, Nat.cast_zero, zero_pow (by omega), div_zero]; positivity
    · rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_zero, zero_pow (by omega),
        div_zero, zero_add, Nat.cast_one, one_pow, div_one]
      linarith [show 0 ≤ (7 / 5 : ℝ) * (1 / 4 : ℝ) ^ r by positivity]
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 3 := ⟨N - 3, by omega⟩
    linarith [htelescope M, show 0 ≤ (1 / 9 : ℝ) ^ (r - 1) * (1 / (M + 2 : ℝ)) by positivity]

private theorem norm_pow_sub_conj_pow_le {u : ℂ} (hu : ‖u‖ = 1) (m : ℕ) :
    ‖u ^ m - (starRingEnd ℂ u) ^ m‖ ≤ (m : ℝ) * ‖u - starRingEnd ℂ u‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : u ^ (m + 1) - (starRingEnd ℂ u) ^ (m + 1) =
        u * (u ^ m - (starRingEnd ℂ u) ^ m) + (u - starRingEnd ℂ u) * (starRingEnd ℂ u) ^ m := by
      ring
    calc
      ‖u ^ (m + 1) - (starRingEnd ℂ u) ^ (m + 1)‖
        ≤ ‖u * (u ^ m - (starRingEnd ℂ u) ^ m)‖ +
            ‖(u - starRingEnd ℂ u) * (starRingEnd ℂ u) ^ m‖ := by rw [hsplit]; exact norm_add_le _ _
      _ = ‖u ^ m - (starRingEnd ℂ u) ^ m‖ + ‖u - starRingEnd ℂ u‖ := by
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj, hu, one_pow, one_mul, mul_one]
      _ ≤ ((m + 1 : ℕ) : ℝ) * ‖u - starRingEnd ℂ u‖ := by push_cast; linarith

private theorem unit_root_pairing_identity {k : ℕ} (hk : 1 ≤ k) {t : ℕ → ℝ}
    (hsym : ∀ m < k, t (k - 1 - m) = t m) {u : ℂ} (huk : u ^ k = 1) :
    (u - 1) * (∑ m ∈ Finset.range k, (t m : ℂ) * u ^ m) =
      ∑ m ∈ Finset.Icc 1 ((k - 1) / 2),
        ((t (m - 1) - t m : ℝ) : ℂ) * (u ^ m - (starRingEnd ℂ u) ^ m) := by
  have hu_ne : u ≠ 0 := fun h0 => zero_ne_one (by rwa [h0, zero_pow (by omega)] at huk)
  have hu_norm : ‖u‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg u) (by omega : k ≠ 0)).mp
      (by rw [← norm_pow, huk, norm_one])
  have hconj_mul : starRingEnd ℂ u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; norm_num
  have hpow_conj : ∀ m ≤ k, u ^ (k - m) = (starRingEnd ℂ u) ^ m := fun m hmk =>
    mul_right_cancel₀ (pow_ne_zero m hu_ne)
      (by rw [← pow_add, Nat.sub_add_cancel hmk, huk, ← mul_pow, hconj_mul, one_pow])
  have hstep1 : (u - 1) * (∑ m ∈ Finset.range k, (t m : ℂ) * u ^ m) =
      ∑ m ∈ Finset.Icc 1 (k - 1), ((t (m - 1) - t m : ℝ) : ℂ) * u ^ m := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [pow_one] at huk; simp [huk]
    · have hk_eq : k = (k - 1) + 1 := by omega
      have hmul_u : u * (∑ m ∈ Finset.range k, (t m : ℂ) * u ^ m) =
          (∑ m ∈ Finset.Icc 1 (k - 1), (t (m - 1) : ℂ) * u ^ m) + (t 0 : ℂ) := by
        conv_lhs => rw [hk_eq, Finset.sum_range_succ]
        rw [mul_add, Finset.mul_sum]
        have ht0 : t (k - 1) = t 0 := by simpa using hsym 0 (by omega)
        have hlast : u * ((t (k - 1) : ℂ) * u ^ (k - 1)) = (t 0 : ℂ) := by
          rw [mul_comm u, mul_assoc, ← pow_succ, ← hk_eq, huk, mul_one, ht0]
        rw [hlast]; congr 1
        refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
        · intro m hm; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩
        · intro a _ b _ _; omega
        · intro m hm; obtain ⟨hm1, hmk⟩ := Finset.mem_Icc.mp hm
          exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro m _; simp only [Nat.add_sub_cancel]; ring
      have hmul_one : (∑ m ∈ Finset.range k, (t m : ℂ) * u ^ m) =
          (∑ m ∈ Finset.Icc 1 (k - 1), (t m : ℂ) * u ^ m) + (t 0 : ℂ) := by
        rw [show Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) by
          ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
          Finset.sum_insert (by simp), pow_zero, mul_one, add_comm]
      rw [sub_mul, one_mul, hmul_u, hmul_one, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by push_cast; ring
  rw [hstep1]
  let f : ℕ → ℂ := fun m => ((t (m - 1) - t m : ℝ) : ℂ) * u ^ m
  let g : ℕ → ℂ := fun m => ((t (m - 1) - t m : ℝ) : ℂ) * (u ^ m - (starRingEnd ℂ u) ^ m)
  have ht_pair : ∀ m, 1 ≤ m → m ≤ k - 1 → t (k - m - 1) = t m ∧ t (k - m) = t (m - 1) :=
    fun m hm1 hmk => ⟨by rw [show k - m - 1 = k - 1 - m by omega]; exact hsym m (by omega),
      by rw [show k - m = k - 1 - (m - 1) by omega]; exact hsym (m - 1) (by omega)⟩
  have hdouble : 2 * (∑ m ∈ Finset.Icc 1 (k - 1), f m) = ∑ m ∈ Finset.Icc 1 (k - 1), g m := by
    rw [two_mul]
    conv_lhs => rhs; rw [sum_Icc_reflect 1 (k - 1)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨hm1, hmk⟩ := Finset.mem_Icc.mp hm
    obtain ⟨ht1, ht2⟩ := ht_pair m hm1 hmk
    dsimp [f, g]; rw [show 1 + (k - 1) - m = k - m by omega, ht1, ht2, hpow_conj m (by omega)]
    push_cast; ring
  have hsplit_half :
      ∑ m ∈ Finset.Icc 1 (k - 1), g m = 2 * ∑ m ∈ Finset.Icc 1 ((k - 1) / 2), g m := by
    let S1 := Finset.Icc 1 ((k - 1) / 2)
    let S2 := Finset.Icc (k - (k - 1) / 2) (k - 1)
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      have := (Finset.mem_Icc.mp hm1).2; have := (Finset.mem_Icc.mp hm2).1; omega
    have hS2_eq : ∑ m ∈ S2, g m = ∑ m ∈ S1, g m := by
      refine (Finset.sum_bij (fun m _ => k - m) ?_ ?_ ?_ ?_).symm
      · intro m hm; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hm
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb _; have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hb).2; omega
      · intro m hm; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hm
        exact ⟨k - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm; obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
        obtain ⟨ht1, ht2⟩ := ht_pair m hm1 (by omega)
        have hu2 : (starRingEnd ℂ u) ^ (k - m) = u ^ m := by
          simpa [map_pow, Complex.conj_conj] using congrArg (starRingEnd ℂ) (hpow_conj m (by omega))
        dsimp [g]; rw [ht1, ht2, hpow_conj m (by omega), hu2]; push_cast; ring
    rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
    · have hmid_zero : g q = 0 := by
        have ht : t (q - 1) = t q := by
          simpa [show 2 * q - 1 - q = q - 1 by omega] using hsym q (by omega)
        dsimp [g]; rw [ht, sub_self, Complex.ofReal_zero, zero_mul]
      have hunion : Finset.Icc 1 (2 * q - 1) = insert q (S1 ∪ S2) := by
        ext m; simp only [S1, S2, Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
      have hnotmem : q ∉ S1 ∪ S2 := by
        simp only [S1, S2, Finset.mem_union, Finset.mem_Icc]; omega
      rw [hunion, Finset.sum_insert hnotmem, hmid_zero, zero_add,
        Finset.sum_union hdisj, hS2_eq, two_mul]
    · have hunion : Finset.Icc 1 (2 * q + 1 - 1) = S1 ∪ S2 := by
        ext m; simp only [S1, S2, Finset.mem_Icc, Finset.mem_union]; omega
      rw [hunion, Finset.sum_union hdisj, hS2_eq, two_mul]
  exact mul_left_cancel₀ (two_ne_zero' ℂ) (hdouble.trans hsplit_half)

private theorem sum_m_mul_quarter_pow_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 4 M, (m : ℝ) * (1 / 4 : ℝ) ^ m ≤ 13 / 576 := by
  let F : ℕ → ℝ := fun m => ((4 / 3 : ℝ) * (m : ℝ) + 4 / 9) * (1 / 4 : ℝ) ^ m
  have hstep : ∀ m : ℕ, (m : ℝ) * (1 / 4 : ℝ) ^ m = F m - F (m + 1) := fun m => by
    dsimp [F]; rw [pow_succ]; push_cast; ring
  rcases lt_or_ge M 4 with hM | hM
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · obtain ⟨N, rfl⟩ : ∃ N, M = N + 4 := ⟨M - 4, by omega⟩
    have htele : ∀ n : ℕ, ∑ m ∈ Finset.Icc 4 (n + 4), (m : ℝ) * (1 / 4 : ℝ) ^ m =
        F 4 - F (n + 5) := fun n => by
      induction n with
      | zero => simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton]; exact hstep 4
      | succ n ih =>
        rw [show Finset.Icc 4 (n + 1 + 4) = insert (n + 5) (Finset.Icc 4 (n + 4)) by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ih, hstep (n + 5)]; ring
    rw [htele N]
    linarith [show F 4 = 13 / 576 by dsimp [F]; norm_num,
      show 0 ≤ F (N + 5) by dsimp [F]; positivity]

private theorem tdCoeff_bounds {p q k m a b : ℕ} {z1_lo z1_hi z2_lo z2_hi : ℝ}
    (hq : 2 ≤ q) (hpq : q ≤ p) (ha : a ≤ 2 * m + 2) (hb : b ≤ 2 * k - 2 * m)
    (hz1_lo : z1_lo ≤ zetaEven (m + 1)) (hz1_hi : zetaEven (m + 1) ≤ z1_hi)
    (hz2_lo : z2_lo ≤ zetaEven (k - m)) (hz2_hi : zetaEven (k - m) ≤ z2_hi)
    (hz1_nn : 0 ≤ z1_lo) (hz2_nn : 0 ≤ z2_lo) :
    (1 - ((q : ℝ) ^ a)⁻¹) * (1 - ((q : ℝ) ^ b)⁻¹) * (z1_lo * z2_lo) ≤ tdCoeff p k m ∧
      tdCoeff p k m ≤ (1 - ((p : ℝ) ^ (2 * m + 2))⁻¹) * (z1_hi * z2_hi) := by
  have hq_ge : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hpq_R : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpq
  have hinv1 : ((p : ℝ) ^ (2 * m + 2))⁻¹ ≤ ((q : ℝ) ^ a)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) a)
      ((pow_le_pow_right₀ (by linarith) ha).trans (pow_le_pow_left₀ (by linarith) hpq_R _))
  have hinv2 : ((p : ℝ) ^ (2 * k - 2 * m))⁻¹ ≤ ((q : ℝ) ^ b)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) b)
      ((pow_le_pow_right₀ (by linarith) hb).trans (pow_le_pow_left₀ (by linarith) hpq_R _))
  have hqa_le1 : ((q : ℝ) ^ a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hqb_le1 : ((q : ℝ) ^ b)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hp2_nn : 0 ≤ ((p : ℝ) ^ (2 * k - 2 * m))⁻¹ := by positivity
  unfold tdCoeff; rw [mul_assoc (_ * _) (zetaEven _)]
  refine ⟨mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
    (mul_le_mul hz1_lo hz2_lo hz2_nn (by linarith)) (mul_nonneg hz1_nn hz2_nn)
    (mul_nonneg (by linarith) (by linarith)), ?_⟩
  exact mul_le_mul (mul_le_of_le_one_right (by linarith) (by linarith))
    (mul_le_mul hz1_hi hz2_hi (by linarith) (by linarith))
    (mul_nonneg (by linarith) (by linarith)) (by linarith)

private theorem tdCoeff_tail_diff_le {p k m : ℕ} (hp : 2 ≤ p) (hm4 : 4 ≤ m)
    (hm_half : m ≤ (k - 1) / 2) :
    |tdCoeff p k (m - 1) - tdCoeff p k m| ≤ (7 / 2 : ℝ) * (1 / 4 : ℝ) ^ m := by
  have hbounds : ∀ r : ℕ, 3 ≤ r → r ≤ (k - 1) / 2 →
      1 - (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ r ≤ tdCoeff p k r ∧
        tdCoeff p k r ≤ 1 + (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ r := by
    intro r hr3 hr_half
    have hz1_hi : zetaEven (r + 1) ≤ 1 + (7 / 20 : ℝ) * (1 / 4 : ℝ) ^ r := by
      have h := zetaEven_le_of_three_le (r := r + 1) (by omega); rw [pow_succ] at h; linarith
    have hz2_hi : zetaEven (k - r) ≤ 1 + (7 / 20 : ℝ) * (1 / 4 : ℝ) ^ r := by
      have h := zetaEven_le_of_three_le (r := k - r) (by omega)
      have hp4 : (1 / 4 : ℝ) ^ (k - r) ≤ (1 / 4 : ℝ) ^ (r + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [pow_succ] at hp4; linarith
    obtain ⟨hlo, hhi⟩ := tdCoeff_bounds (p := p) (q := 2) (k := k) (m := r) (a := 2 * r + 2)
      (b := 2 * r + 2) le_rfl hp le_rfl (by omega) (one_le_zetaEven (by omega)) hz1_hi
      (one_le_zetaEven (by omega)) hz2_hi zero_le_one zero_le_one
    have h2r : ((2 : ℝ) ^ (2 * r + 2))⁻¹ = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ r := by
      rw [show 2 * r + 2 = 2 * (r + 1) by omega, pow_mul, ← inv_pow, pow_succ]; norm_num; ring
    have hy_pos : 0 ≤ (1 / 4 : ℝ) ^ r := by positivity
    have hy_le : (1 / 4 : ℝ) ^ r ≤ 1 / 64 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr3).trans (by norm_num)
    have hp_inv_nn : 0 ≤ ((p : ℝ) ^ (2 * r + 2))⁻¹ := by positivity
    norm_num only [Nat.cast_ofNat] at hlo
    rw [h2r] at hlo
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hlo1, hhi1⟩ := hbounds (m - 1) (by omega) (by omega)
  obtain ⟨hlo2, hhi2⟩ := hbounds m (by omega) hm_half
  rw [show (1 / 4 : ℝ) ^ (m - 1) = 4 * (1 / 4 : ℝ) ^ m by
    conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    ring] at hlo1 hhi1
  rw [abs_le]; constructor <;> linarith

private theorem dCoeff_zero_gt_one_three {p : ℕ} (hp : 2 ≤ p) :
    dCoeff p 3 1 < dCoeff p 3 0 := by
  have hp_ge : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
  unfold dCoeff
  simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.factorial,
    bernoulli_two, bernoulli_four_eq, bernoulli_six_eq]; push_cast
  have hdiff : (-1 : ℝ) ^ 2 *
      (((p : ℝ) ^ 2 - 1) * ((p : ℝ) ^ 6 - 1) * (6⁻¹ / 2) * ((1 / 42) / 720)) -
    (-1 : ℝ) ^ 2 * (((p : ℝ) ^ 4 - 1) * ((p : ℝ) ^ 4 - 1) * ((-1 / 30) / 24) * ((-1 / 30) / 24)) =
    (((p : ℝ) ^ 2 - 1) ^ 2 * (3 * ((p : ℝ) ^ 2 - 2 / 3) ^ 2 + 5 / 3)) / 3628800 := by ring
  linarith [show 0 < (((p : ℝ) ^ 2 - 1) ^ 2 * (3 * ((p : ℝ) ^ 2 - 2 / 3) ^ 2 + 5 / 3)) / 3628800
    by positivity]

private theorem dCoeff_zero_gt_one_four {p : ℕ} (hp : 2 ≤ p) :
    dCoeff p 4 1 < dCoeff p 4 0 := by
  have hp_ge : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
  unfold dCoeff
  simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.factorial,
    bernoulli_two, bernoulli_four_eq, bernoulli_six_eq, bernoulli_eight_eq]; push_cast
  have hdiff : (-1 : ℝ) ^ 3 *
      (((p : ℝ) ^ 2 - 1) * ((p : ℝ) ^ 8 - 1) * (6⁻¹ / 2) * ((-1 / 30) / 40320)) -
    (-1 : ℝ) ^ 3 * (((p : ℝ) ^ 4 - 1) * ((p : ℝ) ^ 6 - 1) * ((-1 / 30) / 24) * ((1 / 42) / 720)) =
    (((p : ℝ) ^ 2 - 1) ^ 4 * ((p : ℝ) ^ 2 + 1)) / 43545600 := by ring
  linarith [show 0 < (((p : ℝ) ^ 2 - 1) ^ 4 * ((p : ℝ) ^ 2 + 1)) / 43545600 by positivity]

private theorem tdCoeff_dominates_tail {p k : ℕ} (hp : 2 ≤ p) (hk : 5 ≤ k) :
    ∑ m ∈ Finset.Icc 2 ((k - 1) / 2), (m : ℝ) * |tdCoeff p k (m - 1) - tdCoeff p k m| <
      tdCoeff p k 0 - tdCoeff p k 1 := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by
    simpa [show (3.1415 : ℝ) = 31415 / 10000 by norm_num] using Real.pi_gt_d4
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by
    simpa [show (3.1416 : ℝ) = 31416 / 10000 by norm_num] using Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hz1_lo : (31415 / 10000 : ℝ) ^ 2 / 6 ≤ zetaEven 1 := by rw [zetaEven_one_eq]; gcongr
  have hz2_lo : (31415 / 10000 : ℝ) ^ 4 / 90 ≤ zetaEven 2 := by rw [zetaEven_two_eq]; gcongr
  have hz2_hi : zetaEven 2 ≤ (31416 / 10000 : ℝ) ^ 4 / 90 := by rw [zetaEven_two_eq]; gcongr
  have hz3_lo : (31415 / 10000 : ℝ) ^ 6 / 945 ≤ zetaEven 3 := by rw [zetaEven_three_eq]; gcongr
  have hz3_hi : zetaEven 3 ≤ (31416 / 10000 : ℝ) ^ 6 / 945 := by rw [zetaEven_three_eq]; gcongr
  have hz_ge4_hi : ∀ r : ℕ, 4 ≤ r → zetaEven r ≤ 1 + (7 / 5 : ℝ) * (1 / 256 : ℝ) := fun r hr => by
    have h1 := zetaEven_le_of_three_le (r := r) (by omega)
    have h2 : (1 / 4 : ℝ) ^ r ≤ (1 / 4 : ℝ) ^ 4 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
    norm_num at h2; linarith
  have hzk2_5 : zetaEven (k - 2) ≤ (31416 / 10000 : ℝ) ^ 6 / 945 := by
    rcases eq_or_lt_of_le hk with rfl | hk6
    · exact hz3_hi
    · linarith [hz_ge4_hi (k - 2) (by omega)]
  have htail_sum : ∑ m ∈ Finset.Icc 4 ((k - 1) / 2),
      (m : ℝ) * |tdCoeff p k (m - 1) - tdCoeff p k m| ≤ (7 / 2 : ℝ) * (13 / 576) := by
    calc
      ∑ m ∈ Finset.Icc 4 ((k - 1) / 2), (m : ℝ) * |tdCoeff p k (m - 1) - tdCoeff p k m|
        ≤ ∑ m ∈ Finset.Icc 4 ((k - 1) / 2), (m : ℝ) * ((7 / 2 : ℝ) * (1 / 4 : ℝ) ^ m) :=
          Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left
            (tdCoeff_tail_diff_le hp (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2)
            (Nat.cast_nonneg m)
      _ = (7 / 2 : ℝ) * ∑ m ∈ Finset.Icc 4 ((k - 1) / 2), (m : ℝ) * (1 / 4 : ℝ) ^ m := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (7 / 2 : ℝ) * (13 / 576) :=
          mul_le_mul_of_nonneg_left (sum_m_mul_quarter_pow_le _) (by norm_num)
  rcases eq_or_lt_of_le hp with rfl | hp3
  · have h0 := (tdCoeff_bounds (p := 2) (q := 2) (k := k) (m := 0) (a := 2) (b := 10)
      le_rfl le_rfl le_rfl (by omega) hz1_lo le_rfl (one_le_zetaEven (by omega)) le_rfl
      (by norm_num) zero_le_one).1
    obtain ⟨h1_lo, h1_hi⟩ := tdCoeff_bounds (p := 2) (q := 2) (k := k) (m := 1) (a := 4) (b := 8)
      le_rfl le_rfl le_rfl (by omega) hz2_lo hz2_hi (one_le_zetaEven (by omega))
      (hz_ge4_hi (k - 1) (by omega)) (by norm_num) zero_le_one
    obtain ⟨h2_lo, h2_hi⟩ := tdCoeff_bounds (p := 2) (q := 2) (k := k) (m := 2) (a := 6) (b := 6)
      le_rfl le_rfl le_rfl (by omega) hz3_lo hz3_hi (one_le_zetaEven (by omega)) hzk2_5
      (by norm_num) zero_le_one
    have hd12 : |tdCoeff 2 k 1 - tdCoeff 2 k 2| ≤ 37 / 1000 := by
      rw [abs_le]; norm_num at h1_lo h1_hi h2_lo h2_hi; constructor <;> linarith
    rcases lt_or_ge k 7 with hk7 | hk7
    · rw [show (k - 1) / 2 = 2 by omega, Finset.Icc_self, Finset.sum_singleton]
      norm_num at h0 h1_hi ⊢; linarith
    · obtain ⟨h2_lo7, h2_hi7⟩ := tdCoeff_bounds (p := 2) (q := 2) (k := k) (m := 2) (a := 6)
        (b := 8) le_rfl le_rfl le_rfl (by omega) hz3_lo hz3_hi (one_le_zetaEven (by omega))
        (hz_ge4_hi (k - 2) (by omega)) (by norm_num) zero_le_one
      obtain ⟨h3_lo7, h3_hi7⟩ := tdCoeff_bounds (p := 2) (q := 2) (k := k) (m := 3) (a := 8)
        (b := 8) le_rfl le_rfl le_rfl (by omega) (one_le_zetaEven (by omega))
        (hz_ge4_hi 4 (by decide)) (one_le_zetaEven (by omega)) (hz_ge4_hi (k - 3) (by omega))
        zero_le_one zero_le_one
      have hd23 : |tdCoeff 2 k 2 - tdCoeff 2 k 3| ≤ 16 / 1000 := by
        rw [abs_le]; norm_num at h2_lo7 h2_hi7 h3_lo7 h3_hi7; constructor <;> linarith
      rw [show Finset.Icc 2 ((k - 1) / 2) = insert 2 (insert 3 (Finset.Icc 4 ((k - 1) / 2))) by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      norm_num at h0 h1_hi htail_sum ⊢; linarith
  · have hp_pos_inv : ∀ m : ℕ, 1 - ((p : ℝ) ^ (2 * m + 2))⁻¹ ≤ 1 := fun m => by
      linarith [show 0 ≤ ((p : ℝ) ^ (2 * m + 2))⁻¹ by positivity]
    have h0 := (tdCoeff_bounds (p := p) (q := 3) (k := k) (m := 0) (a := 2) (b := 10)
      (by decide) hp3 le_rfl (by omega) hz1_lo le_rfl (one_le_zetaEven (by omega)) le_rfl
      (by norm_num) zero_le_one).1
    obtain ⟨h1_lo, h1_hi'⟩ := tdCoeff_bounds (p := p) (q := 3) (k := k) (m := 1) (a := 4) (b := 8)
      (by decide) hp3 le_rfl (by omega) hz2_lo hz2_hi (one_le_zetaEven (by omega))
      (hz_ge4_hi (k - 1) (by omega)) (by norm_num) zero_le_one
    have h1_hi : tdCoeff p k 1 ≤
        ((31416 / 10000 : ℝ) ^ 4 / 90) * (1 + (7 / 5 : ℝ) * (1 / 256)) :=
      h1_hi'.trans (mul_le_of_le_one_left (by norm_num) (hp_pos_inv 1))
    obtain ⟨h2_lo, h2_hi'⟩ := tdCoeff_bounds (p := p) (q := 3) (k := k) (m := 2) (a := 6) (b := 6)
      (by decide) hp3 le_rfl (by omega) hz3_lo hz3_hi (one_le_zetaEven (by omega)) hzk2_5
      (by norm_num) zero_le_one
    have h2_hi : tdCoeff p k 2 ≤
        ((31416 / 10000 : ℝ) ^ 6 / 945) * ((31416 / 10000 : ℝ) ^ 6 / 945) :=
      h2_hi'.trans (mul_le_of_le_one_left (by norm_num) (hp_pos_inv 2))
    have hd12 : |tdCoeff p k 1 - tdCoeff p k 2| ≤ 76 / 1000 := by
      rw [abs_le]; norm_num at h1_lo h1_hi h2_lo h2_hi; constructor <;> linarith
    rcases lt_or_ge k 7 with hk7 | hk7
    · rw [show (k - 1) / 2 = 2 by omega, Finset.Icc_self, Finset.sum_singleton]
      norm_num at h0 h1_hi ⊢; linarith
    · obtain ⟨h3_lo, h3_hi'⟩ := tdCoeff_bounds (p := p) (q := 3) (k := k) (m := 3) (a := 8)
        (b := 8) (by decide) hp3 le_rfl (by omega) (one_le_zetaEven (by omega))
        (hz_ge4_hi 4 (by decide)) (one_le_zetaEven (by omega)) (hz_ge4_hi (k - 3) (by omega))
        zero_le_one zero_le_one
      have h3_hi : tdCoeff p k 3 ≤
          (1 + (7 / 5 : ℝ) * (1 / 256)) * (1 + (7 / 5 : ℝ) * (1 / 256)) :=
        h3_hi'.trans (mul_le_of_le_one_left (by norm_num) (hp_pos_inv 3))
      have hd23 : |tdCoeff p k 2 - tdCoeff p k 3| ≤ 38 / 1000 := by
        rw [abs_le]; norm_num at h2_lo h2_hi h3_lo h3_hi; constructor <;> linarith
      rw [show Finset.Icc 2 ((k - 1) / 2) = insert 2 (insert 3 (Finset.Icc 4 ((k - 1) / 2))) by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      norm_num at h0 h1_hi htail_sum ⊢; linarith

private theorem common_root_implies_u_eq_neg_one {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k)
    {u : ℂ} (huk : u ^ k = 1)
    (hsum : ∑ m ∈ Finset.range k, ((dCoeff p k m : ℝ) : ℂ) * u ^ m = 0) : u = -1 := by
  by_contra hu_neg1
  have hu_ne1 : u ≠ 1 := by
    rintro rfl
    have hreal : ∑ m ∈ Finset.range k, dCoeff p k m = 0 := by simpa using congrArg Complex.re hsum
    exact (Finset.sum_pos (fun m hm => dCoeff_pos hp (Finset.mem_range.mp hm))
      ⟨0, Finset.mem_range.mpr (by omega)⟩).ne' hreal
  have hu_norm : ‖u‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg u) (by omega : k ≠ 0)).mp
      (by rw [← norm_pow, huk, norm_one])
  have hu_im_ne : u - starRingEnd ℂ u ≠ 0 := by
    intro hsub
    have him0 : u.im = 0 := Complex.conj_eq_iff_im.mp (sub_eq_zero.mp hsub).symm
    have hre_eq : u = (u.re : ℂ) := Complex.ext rfl (by simp [him0])
    have habs : |u.re| = 1 := by
      rw [hre_eq, Complex.norm_real, Real.norm_eq_abs] at hu_norm; exact hu_norm
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp habs with hre1 | hre_neg1
    · exact hu_ne1 (by rw [hre_eq, hre1, Complex.ofReal_one])
    · exact hu_neg1 (by rw [hre_eq, hre_neg1, Complex.ofReal_neg, Complex.ofReal_one])
  have hdiff_pos : 0 < ‖u - starRingEnd ℂ u‖ := norm_pos_iff.mpr hu_im_ne
  rcases lt_or_ge k 5 with hk5 | hk5
  · interval_cases k
    · exact hu_ne1 (by simpa using huk)
    · rcases mul_eq_zero.mp (show (u - 1) * (u + 1) = 0 by linear_combination huk) with h1 | h2
      · exact hu_ne1 (sub_eq_zero.mp h1)
      · exact hu_neg1 (eq_neg_of_add_eq_zero_left h2)
    · have hpair := unit_root_pairing_identity (by decide : 1 ≤ 3)
        (fun m hm => dCoeff_symm (p := p) hm) huk
      rw [hsum, mul_zero, show Finset.Icc 1 ((3 - 1) / 2) = {1} by decide,
        Finset.sum_singleton, pow_one, pow_one] at hpair
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
        (sub_ne_zero.mpr (dCoeff_zero_gt_one_three hp).ne')) hu_im_ne hpair.symm
    · have hpair := unit_root_pairing_identity (by decide : 1 ≤ 4)
        (fun m hm => dCoeff_symm (p := p) hm) huk
      rw [hsum, mul_zero, show Finset.Icc 1 ((4 - 1) / 2) = {1} by decide,
        Finset.sum_singleton, pow_one, pow_one] at hpair
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
        (sub_ne_zero.mpr (dCoeff_zero_gt_one_four hp).ne')) hu_im_ne hpair.symm
  · let Cpk : ℝ := 4 * (p : ℝ) ^ (2 * k + 2) / (2 * Real.pi) ^ (2 * k + 2)
    have hCpk_pos : 0 < Cpk := by
      dsimp [Cpk]; have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      positivity
    have htd_sum : ∑ m ∈ Finset.range k, ((tdCoeff p k m : ℝ) : ℂ) * u ^ m = 0 := by
      have hrew : ∑ m ∈ Finset.range k, ((dCoeff p k m : ℝ) : ℂ) * u ^ m =
          (Cpk : ℂ) * ∑ m ∈ Finset.range k, ((tdCoeff p k m : ℝ) : ℂ) * u ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hsc : dCoeff p k m = Cpk * tdCoeff p k m :=
          dCoeff_eq_scale_mul_tdCoeff hp (Finset.mem_range.mp hm)
        rw [hsc, Complex.ofReal_mul, mul_assoc]
      rw [hrew] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left (Complex.ofReal_ne_zero.mpr hCpk_pos.ne')
    have hpair := unit_root_pairing_identity hk (fun m hm => tdCoeff_symm (p := p) hm) huk
    rw [htd_sum, mul_zero, show Finset.Icc 1 ((k - 1) / 2) = insert 1 (Finset.Icc 2 ((k - 1) / 2))
      by ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), pow_one, pow_one] at hpair
    have hdom := tdCoeff_dominates_tail hp hk5
    have hlead_eq := eq_neg_of_add_eq_zero_left hpair.symm
    have hlead_pos : 0 < tdCoeff p k 0 - tdCoeff p k 1 :=
      lt_of_le_of_lt
        (Finset.sum_nonneg fun m _ => mul_nonneg (Nat.cast_nonneg m) (abs_nonneg _)) hdom
    have hnorm_lhs :
        ‖((tdCoeff p k 0 - tdCoeff p k 1 : ℝ) : ℂ) * (u - starRingEnd ℂ u)‖ =
          (tdCoeff p k 0 - tdCoeff p k 1) * ‖u - starRingEnd ℂ u‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlead_pos.le]
    have hnorm_rhs :
        ‖-(∑ m ∈ Finset.Icc 2 ((k - 1) / 2),
            ((tdCoeff p k (m - 1) - tdCoeff p k m : ℝ) : ℂ) *
              (u ^ m - (starRingEnd ℂ u) ^ m))‖ ≤
          (∑ m ∈ Finset.Icc 2 ((k - 1) / 2),
            (m : ℝ) * |tdCoeff p k (m - 1) - tdCoeff p k m|) * ‖u - starRingEnd ℂ u‖ := by
      rw [norm_neg, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        |tdCoeff p k (m - 1) - tdCoeff p k m| * ‖u ^ m - (starRingEnd ℂ u) ^ m‖
          ≤ |tdCoeff p k (m - 1) - tdCoeff p k m| * ((m : ℝ) * ‖u - starRingEnd ℂ u‖) :=
            mul_le_mul_of_nonneg_left (norm_pow_sub_conj_pow_le hu_norm m) (abs_nonneg _)
        _ = (m : ℝ) * |tdCoeff p k (m - 1) - tdCoeff p k m| * ‖u - starRingEnd ℂ u‖ := by ring
    exact (mul_lt_mul_of_pos_right hdom hdiff_pos).not_ge
      (hnorm_lhs ▸ (congrArg norm hlead_eq).le.trans hnorm_rhs)

/-- Unconditional characterization of the common complex roots of `ramanujanTypePoly p k` and
$(pz)^{2k} - 1$ for even $k \ge 1$ and $p \ge 2$: the common roots are precisely $\pm i / p$. -/
theorem ramanujanTypePoly_common_roots_even {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k)
    (heven : 2 ∣ k) (z : ℂ) :
    (Polynomial.aeval z (ramanujanTypePoly p k) = 0 ∧ ((p : ℂ) * z) ^ (2 * k) - 1 = 0) ↔
      (z = Complex.I / (p : ℂ) ∨ z = -Complex.I / (p : ℂ)) := by
  rw [← mul_sq_eq_neg_one_iff hp]
  constructor
  · rintro ⟨hpoly, hroot⟩
    have huk : (((p : ℂ) * z) ^ 2) ^ k = 1 := by
      rw [← pow_mul]; exact sub_eq_zero.mp hroot
    have hu_ne0 : ((p : ℂ) * z) ^ 2 ≠ 0 :=
      fun h0 => zero_ne_one (by rwa [h0, zero_pow (by omega)] at huk)
    rw [aeval_ramanujanTypePoly_eq_aeval_scaled, aeval_scaled_eq_dCoeff_sum] at hpoly
    exact common_root_implies_u_eq_neg_one hp hk huk
      ((mul_eq_zero.mp hpoly).resolve_left (mul_ne_zero (pow_ne_zero _ (by norm_num)) hu_ne0))
  · intro hw_sq
    obtain ⟨q, rfl⟩ := heven
    refine ⟨?_, by rw [pow_mul ((p : ℂ) * z) 2 (2 * q), hw_sq, pow_mul (-1 : ℂ) 2 q]; norm_num⟩
    rw [aeval_ramanujanTypePoly_eq_aeval_scaled, aeval_scaled_eq_dCoeff_sum, hw_sq]
    suffices hsum : ∑ m ∈ Finset.range (2 * q), ((dCoeff p (2 * q) m : ℝ) : ℂ) * (-1) ^ m = 0 by
      rw [hsum, mul_zero]
    have hdouble :
        2 * (∑ m ∈ Finset.range (2 * q), ((dCoeff p (2 * q) m : ℝ) : ℂ) * (-1) ^ m) = 0 := by
      have hrev : ∑ m ∈ Finset.range (2 * q), ((dCoeff p (2 * q) m : ℝ) : ℂ) * (-1) ^ m =
          ∑ m ∈ Finset.range (2 * q),
            ((dCoeff p (2 * q) (2 * q - 1 - m) : ℝ) : ℂ) * (-1) ^ (2 * q - 1 - m) := by
        refine Finset.sum_bij (fun m _ => 2 * q - 1 - m) ?_ ?_ ?_ ?_
        · intro m hm; have := Finset.mem_range.mp hm; exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb _; have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
        · intro m hm; have := Finset.mem_range.mp hm
          exact ⟨2 * q - 1 - m, Finset.mem_range.mpr (by omega), by omega⟩
        · intro m hm; have := Finset.mem_range.mp hm
          rw [show 2 * q - 1 - (2 * q - 1 - m) = m by omega]
      rw [two_mul]
      conv_lhs => rhs; rw [hrev]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmk : m < 2 * q := Finset.mem_range.mp hm
      have hodd : Odd (2 * q - 1) := ⟨q - 1, by omega⟩
      have hprod : (-1 : ℂ) ^ (2 * q - 1 - m) * (-1 : ℂ) ^ m = -1 := by
        rw [← pow_add, show 2 * q - 1 - m + m = 2 * q - 1 by omega]; exact hodd.neg_one_pow
      have hm_inv : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hpar : (-1 : ℂ) ^ (2 * q - 1 - m) = -((-1 : ℂ) ^ m) := by
        calc
          (-1 : ℂ) ^ (2 * q - 1 - m)
            = ((-1 : ℂ) ^ (2 * q - 1 - m) * (-1 : ℂ) ^ m) * (-1 : ℂ) ^ m := by
              rw [mul_assoc, hm_inv, mul_one]
          _ = -((-1 : ℂ) ^ m) := by rw [hprod, neg_one_mul]
      rw [dCoeff_symm hmk, hpar]; ring
    exact (mul_eq_zero.mp hdouble).resolve_left two_ne_zero

/-- Unconditional proof that `ramanujanTypePoly p k` and $(pz)^{2k} - 1$ have no common complex
roots when $2 \nmid k$, $p \ge 2$, and $k \ge 1$. -/
theorem ramanujanTypePoly_common_roots_odd {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k)
    (hodd : ¬ 2 ∣ k) (z : ℂ) :
    ¬ (Polynomial.aeval z (ramanujanTypePoly p k) = 0 ∧ ((p : ℂ) * z) ^ (2 * k) - 1 = 0) := by
  rintro ⟨hpoly, hroot⟩
  have huk : (((p : ℂ) * z) ^ 2) ^ k = 1 := by rw [← pow_mul]; exact sub_eq_zero.mp hroot
  have hu_ne0 : ((p : ℂ) * z) ^ 2 ≠ 0 :=
    fun h0 => zero_ne_one (by rwa [h0, zero_pow (by omega)] at huk)
  rw [aeval_ramanujanTypePoly_eq_aeval_scaled, aeval_scaled_eq_dCoeff_sum] at hpoly
  have hu_eq := common_root_implies_u_eq_neg_one hp hk huk
    ((mul_eq_zero.mp hpoly).resolve_left (mul_ne_zero (pow_ne_zero _ (by norm_num)) hu_ne0))
  rw [hu_eq] at huk
  have hk_odd : Odd k := Nat.not_even_iff_odd.mp (fun he => hodd (even_iff_two_dvd.mp he))
  rw [hk_odd.neg_one_pow] at huk
  exact (by norm_num : (-1 : ℂ) ≠ 1) huk

/-- In the upper half-plane $\mathrm{Im}(z) > 0$, `ramanujanTypePoly p k` and $(pz)^{2k} - 1$ have
a common root if and only if $2 \mid k$ and $z = i / p$. -/
theorem ramanujanTypePoly_common_roots_uhp {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k)
    {z : ℂ} (hz : 0 < z.im) :
    (Polynomial.aeval z (ramanujanTypePoly p k) = 0 ∧ ((p : ℂ) * z) ^ (2 * k) - 1 = 0) ↔
      (2 ∣ k ∧ z = Complex.I / (p : ℂ)) := by
  by_cases heven : 2 ∣ k
  · rw [ramanujanTypePoly_common_roots_even hp hk heven]
    refine ⟨?_, fun ⟨_, h⟩ => Or.inl h⟩
    rintro (rfl | rfl)
    · exact ⟨heven, rfl⟩
    · have hpR_pos : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_im, Complex.neg_im,
        Complex.I_im, neg_div] at hz
      linarith [show 0 < 1 / (p : ℝ) by positivity]
  · exact ⟨fun h => False.elim (ramanujanTypePoly_common_roots_odd hp hk heven z h),
      fun ⟨h, _⟩ => False.elim (heven h)⟩

/-- Specialization of `ramanujanTypePoly_common_roots_even` to prime modulus $p$. -/
theorem ramanujanTypePoly_common_roots_even_prime {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (heven : 2 ∣ k) (z : ℂ) :
    (Polynomial.aeval z (ramanujanTypePoly p k) = 0 ∧ ((p : ℂ) * z) ^ (2 * k) - 1 = 0) ↔
      (z = Complex.I / (p : ℂ) ∨ z = -Complex.I / (p : ℂ)) :=
  ramanujanTypePoly_common_roots_even (Fact.out : p.Prime).two_le hk heven z

/-- Specialization of `ramanujanTypePoly_common_roots_odd` to prime modulus $p$. -/
theorem ramanujanTypePoly_common_roots_odd_prime {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (hodd : ¬ 2 ∣ k) (z : ℂ) :
    ¬ (Polynomial.aeval z (ramanujanTypePoly p k) = 0 ∧ ((p : ℂ) * z) ^ (2 * k) - 1 = 0) :=
  ramanujanTypePoly_common_roots_odd (Fact.out : p.Prime).two_le hk hodd z

/-- Specialization of `ramanujanTypePoly_common_roots_uhp` to prime modulus $p$. -/
theorem ramanujanTypePoly_common_roots_uhp_prime {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {z : ℂ} (hz : 0 < z.im) :
    (Polynomial.aeval z (ramanujanTypePoly p k) = 0 ∧ ((p : ℂ) * z) ^ (2 * k) - 1 = 0) ↔
      (2 ∣ k ∧ z = Complex.I / (p : ℂ)) :=
  ramanujanTypePoly_common_roots_uhp (Fact.out : p.Prime).two_le hk hz

/-- Concrete witness for $(p, k) = (2, 1)$ showing that $\mathfrak{R}_{3,2}(z)$ and $(2z)^2 - 1$
have no common complex roots. -/
theorem not_exists_common_root_two_one :
    ¬ ∃ z : ℂ, Polynomial.aeval z (ramanujanTypePoly 2 1) = 0 ∧ ((2 : ℂ) * z) ^ 2 - 1 = 0 :=
  fun ⟨z, hz⟩ => ramanujanTypePoly_common_roots_odd (by decide) (by decide) (by decide) z hz

end Papers.arxiv_2112_09322
