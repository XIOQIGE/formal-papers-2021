module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Takao Komatsu,
   "Generalized hypergeometric Bernoulli numbers", arXiv:2103.16124,
   https://arxiv.org/abs/2103.16124, DOI: https://doi.org/10.1007/s13398-021-01042-2. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Papers.arxiv_2103_16124.Basic
import Mathlib.Data.Fin.Rev

/-!
# Glaisher-Type Upper-Hessenberg Determinants for Generalized Hypergeometric Bernoulli Numbers

This module formalizes Section 6 of Chakraborty and Komatsu, *Generalized hypergeometric Bernoulli
numbers* (`main.tex`, `arXiv:2103.16124`, lines 511–630):

1. **Shifted character power sums**: `shiftedPowerSum` ($\widehat{S}_n$) and `shiftedPowerSumPoly`
   ($\widehat{S}_n(X)$), their ring-homomorphism functoriality, evaluations, and decompositions in
   terms of `powerSum` ($S_0$, $S_n$) and `powerSumPoly` ($S_n(X)$).
2. **Solved recurrences**: explicit solved recurrences expressing $B_{N, n, \chi}(x)$,
   $B_{N, n, \chi}(X)$, $B_{N, n, \chi}$, and $B_{N, n, \chi}(x) / n!$ in terms of lower-index
   values and character power sums.
3. **Glaisher upper-Hessenberg determinants**: `hypergeomGlaisherMatrix` and its general
   recurrence-to-determinant evaluation via reversal-and-sign conjugation to
   `Matrix.unitHessenbergColMatrix`, giving the determinant formulas for Howard's numbers
   `Bernoulli.bernoulliHypergeom`, generalized hypergeometric Bernoulli numbers
   `hypergeomBernoulli`, and generalized hypergeometric Bernoulli polynomials
   `hypergeomBernoulliPoly` for $1 \le n$.
4. **Modulus-one repairs, counterexamples, and $n = 0$ sharpness**: exact evaluation of
   $\widehat{S}_n$ and the determinant representation of $B_{N, n, \mathbf{1}}$ at modulus $f = 1$,
   explicit $\mathbb{Q}$-counterexamples at $N = 1, n = 1$ to the unshifted modulus-one remark, and
   sharpness of the hypothesis $1 \le n$ at $n = 0$ for nontrivial characters.

## Main declarations

- `Papers.arxiv_2103_16124.shiftedPowerSum`,
  `Papers.arxiv_2103_16124.shiftedPowerSum_eq_mul_powerSum_sub`,
  `Papers.arxiv_2103_16124.shiftedPowerSum_of_ne_one`,
  `Papers.arxiv_2103_16124.shiftedPowerSumPoly`,
  `Papers.arxiv_2103_16124.eval_shiftedPowerSumPoly_eq_mul_powerSum_sub`
- `Papers.arxiv_2103_16124.eval_hypergeomBernoulliPoly_eq_sub_sum`,
  `Papers.arxiv_2103_16124.hypergeomBernoulliPoly_eq_sub_sum`,
  `Papers.arxiv_2103_16124.hypergeomBernoulli_eq_sub_sum`,
  `Papers.arxiv_2103_16124.div_factorial_eval_hypergeomBernoulliPoly_eq_sub_sum`
- `Papers.arxiv_2103_16124.hypergeomGlaisherMatrix`,
  `Papers.arxiv_2103_16124.det_hypergeomGlaisherMatrix_eq`,
  `Papers.arxiv_2103_16124.bernoulliHypergeom_eq_det`,
  `Papers.arxiv_2103_16124.hypergeomBernoulliDetMatrix`,
  `Papers.arxiv_2103_16124.hypergeomBernoulliPolyDetMatrix`,
  `Papers.arxiv_2103_16124.hypergeomBernoulli_eq_det`,
  `Papers.arxiv_2103_16124.hypergeomBernoulliPoly_eq_det`,
  `Papers.arxiv_2103_16124.eval_hypergeomBernoulliPoly_eq_det`
- `Papers.arxiv_2103_16124.shiftedPowerSum_one_modOne`,
  `Papers.arxiv_2103_16124.shiftedPowerSum_one_modOne_ne`,
  `Papers.arxiv_2103_16124.hypergeomBernoulli_one_modOne_eq_det`,
  `Papers.arxiv_2103_16124.hypergeomBernoulli_one_modOne_ne_det`,
  `Papers.arxiv_2103_16124.hypergeomBernoulliDetMatrix_zero_det_ne_of_ne_one`

## Source correspondence

- `main.tex` (`arXiv:2103.16124`), Section 6:
  - Eq. (6.1) (`main.tex:515`), Eq. (6.5) (`main.tex:591`), and
    polynomial factorial-divided recurrence (`main.tex:623–627`):
    `eval_hypergeomBernoulliPoly_eq_sub_sum`, `hypergeomBernoulliPoly_eq_sub_sum`,
    `hypergeomBernoulli_eq_sub_sum`, `div_factorial_eval_hypergeomBernoulliPoly_eq_sub_sum`
  - Definitions and decompositions of $\widehat{S}_n$ and $\widehat{S}_n(x)$
    (`main.tex:534`, `main.tex:549`, `main.tex:576`):
    `shiftedPowerSum`, `shiftedPowerSum_eq_mul_powerSum_sub`, `shiftedPowerSum_of_ne_one`,
    `shiftedPowerSumPoly`, `eval_shiftedPowerSumPoly_eq_mul_powerSum_sub`
  - Theorem 3 (Eqs. (6.2)–(6.3), `main.tex:520–552`) and `[AK1, Theorem 1]` (`main.tex:558–566`):
    `hypergeomGlaisherMatrix`, `det_hypergeomGlaisherMatrix_eq`, `bernoulliHypergeom_eq_det`,
    `hypergeomBernoulliDetMatrix`, `hypergeomBernoulliPolyDetMatrix`, `hypergeomBernoulli_eq_det`,
    `hypergeomBernoulliPoly_eq_det`, `eval_hypergeomBernoulliPoly_eq_det`
  - Section 6 Remark at modulus $1$ (`main.tex:555–566`) and $n = 0$ boundary:
    `shiftedPowerSum_one_modOne`, `shiftedPowerSum_one_modOne_ne`,
    `hypergeomBernoulli_one_modOne_eq_det`, `hypergeomBernoulli_one_modOne_ne_det`,
    `hypergeomBernoulliDetMatrix_zero_det_ne_of_ne_one`

## Formalization notes

- Section 6 Remark (`main.tex:555–566`) states that when $\chi = \mathbf{1}$ is the trivial
  character of conductor $1$, $\widehat{S}_n = N! / (N + n)!$ and hence Eq. (6.2) reduces
  to the `[AK1, Theorem 1]` determinant with bottom row $N! / (N + k)!$. By the definition on
  `main.tex:534`, at $f = 1$ we have $\widehat{S}_n = N! / (N + n)! - 1 / n!$
  (`shiftedPowerSum_one_modOne`), so `[AK1, Theorem 1]` evaluates Howard's number $B_{N, n}$
  (`bernoulliHypergeom_eq_det`) rather than $B_{N, n, \mathbf{1}}$
  (`hypergeomBernoulli_one_modOne_eq_det`). At $N = 1, n = 1$ over $\mathbb{Q}$,
  $\widehat{S}_1 = -1 / 2 \ne 1 / 2$ (`shiftedPowerSum_one_modOne_ne`) and
  $B_{1, 1, \mathbf{1}} = 1 / 2 \ne -1 / 2 = B_{1, 1}$ (`hypergeomBernoulli_one_modOne_ne_det`).
- While Eq. (6.1) also holds at $n = 0$, the hypothesis $1 \le n$ in Theorem 3 is sharp:
  for any nontrivial character $\chi \ne \mathbf{1}$ over an integral domain, the $0 \times 0$
  determinant is $1 \ne 0 = B_{N, 0, \chi}$ (`hypergeomBernoulliDetMatrix_zero_det_ne_of_ne_one`).
-/

public section

namespace Papers.arxiv_2103_16124

open Finset

section ShiftedPowerSums

variable {f : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Shifted character power sum appearing in the bottom row of the generalized hypergeometric
Bernoulli determinant:
$\widehat{S}_n = f^{-N} \sum_{a=1}^f \chi(a) \left(\frac{N!}{(N + n)!} f^n - \frac{a^n}{n!}\right)$.
-/
@[nolint unusedArguments]
def shiftedPowerSum [NeZero f] (χ : DirichletCharacter R f) (N n : ℕ) : R :=
  algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) *
    ∑ a ∈ Finset.Icc 1 f, χ (a : ZMod f) *
      (algebraMap ℚ R ((N.factorial : ℚ) / ((N + n).factorial : ℚ) * (f : ℚ) ^ n) -
        algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (a : R) ^ n)

/-- Definitional formula for `shiftedPowerSum`. -/
theorem shiftedPowerSum_def [NeZero f] (χ : DirichletCharacter R f) (N n : ℕ) :
    shiftedPowerSum χ N n =
      algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) *
        ∑ a ∈ Finset.Icc 1 f, χ (a : ZMod f) *
          (algebraMap ℚ R ((N.factorial : ℚ) / ((N + n).factorial : ℚ) * (f : ℚ) ^ n) -
            algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (a : R) ^ n) := by
  rfl

/-- Ring homomorphisms of commutative `ℚ`-algebras preserve `shiftedPowerSum`. -/
@[simp, grind =]
theorem map_shiftedPowerSum [NeZero f] {S : Type*} [CommRing S] [Algebra ℚ S]
    (χ : DirichletCharacter R f) (φ : R →+* S) (N n : ℕ) :
    φ (shiftedPowerSum χ N n) = shiftedPowerSum (χ.ringHomComp φ) N n := by
  simp [shiftedPowerSum_def, RingHom.map_rat_algebraMap]

/-- Decomposition of `shiftedPowerSum χ N n` in terms of `powerSum χ 0` and `powerSum χ n`:
$\widehat{S}_n = \frac{N! f^n}{(N + n)!} \frac{S_0}{f^N} - \frac{S_n}{f^N n!}$. -/
theorem shiftedPowerSum_eq_mul_powerSum_sub [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) :
    shiftedPowerSum χ N n =
      algebraMap ℚ R ((N.factorial : ℚ) / ((N + n).factorial : ℚ) * (f : ℚ) ^ n) *
          (algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) * powerSum χ 0) -
        algebraMap ℚ R ((f : ℚ)⁻¹ ^ N * (n.factorial : ℚ)⁻¹) * powerSum χ n := by
  rw [shiftedPowerSum_def, powerSum_def, powerSum_def]
  simp_rw [pow_zero, mul_one, mul_sub]
  rw [Finset.sum_sub_distrib, mul_sub]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [map_mul]
  ring

/-- For a nontrivial character `χ ≠ 1` over an integral domain,
$\widehat{S}_n = -f^{-N} (n!)^{-1} S_n$. -/
theorem shiftedPowerSum_of_ne_one [NeZero f] [IsDomain R]
    {χ : DirichletCharacter R f} (hχ : χ ≠ 1) (N n : ℕ) :
    shiftedPowerSum χ N n =
      -algebraMap ℚ R ((f : ℚ)⁻¹ ^ N * (n.factorial : ℚ)⁻¹) * powerSum χ n := by
  rw [shiftedPowerSum_eq_mul_powerSum_sub, powerSum_zero_of_ne_one hχ, mul_zero, mul_zero,
    zero_sub, neg_mul]

/-- Shifted polynomial character power sum appearing in the bottom row of the generalized
hypergeometric Bernoulli polynomial determinant:
$\widehat{S}_n(X) = f^{-N} \sum_{a=1}^f \chi(a)
\left(\frac{N!}{(N + n)!} f^n - \frac{(X + a)^n}{n!}\right)$. -/
@[nolint unusedArguments]
noncomputable def shiftedPowerSumPoly [NeZero f] (χ : DirichletCharacter R f) (N n : ℕ) :
    Polynomial R :=
  Polynomial.C (algebraMap ℚ R ((f : ℚ)⁻¹ ^ N)) *
    ∑ a ∈ Finset.Icc 1 f, Polynomial.C (χ (a : ZMod f)) *
      (Polynomial.C
          (algebraMap ℚ R ((N.factorial : ℚ) / ((N + n).factorial : ℚ) * (f : ℚ) ^ n)) -
        Polynomial.C (algebraMap ℚ R (n.factorial : ℚ)⁻¹) *
          (Polynomial.X + Polynomial.C (a : R)) ^ n)

/-- Definitional formula for `shiftedPowerSumPoly`. -/
theorem shiftedPowerSumPoly_def [NeZero f] (χ : DirichletCharacter R f) (N n : ℕ) :
    shiftedPowerSumPoly χ N n =
      Polynomial.C (algebraMap ℚ R ((f : ℚ)⁻¹ ^ N)) *
        ∑ a ∈ Finset.Icc 1 f, Polynomial.C (χ (a : ZMod f)) *
          (Polynomial.C
              (algebraMap ℚ R ((N.factorial : ℚ) / ((N + n).factorial : ℚ) * (f : ℚ) ^ n)) -
            Polynomial.C (algebraMap ℚ R (n.factorial : ℚ)⁻¹) *
              (Polynomial.X + Polynomial.C (a : R)) ^ n) := by
  rfl

/-- Evaluating `shiftedPowerSumPoly χ N n` at `x`. -/
@[simp, grind =]
theorem eval_shiftedPowerSumPoly [NeZero f] (χ : DirichletCharacter R f)
    (N n : ℕ) (x : R) :
    (shiftedPowerSumPoly χ N n).eval x =
      algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) *
        ∑ a ∈ Finset.Icc 1 f, χ (a : ZMod f) *
          (algebraMap ℚ R ((N.factorial : ℚ) / ((N + n).factorial : ℚ) * (f : ℚ) ^ n) -
            algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (x + (a : R)) ^ n) := by
  rw [shiftedPowerSumPoly_def, ← Polynomial.coe_evalRingHom, map_mul, map_sum]
  simp only [Polynomial.coe_evalRingHom, map_mul, map_sub, map_pow, map_add,
    Polynomial.eval_C, Polynomial.eval_X]

/-- Evaluating `shiftedPowerSumPoly χ N n` at `0` recovers `shiftedPowerSum χ N n`. -/
@[grind =]
theorem eval_zero_shiftedPowerSumPoly [NeZero f] (χ : DirichletCharacter R f) (N n : ℕ) :
    (shiftedPowerSumPoly χ N n).eval 0 = shiftedPowerSum χ N n := by
  simp [shiftedPowerSum_def]

/-- Ring homomorphisms of commutative `ℚ`-algebras preserve `shiftedPowerSumPoly`. -/
@[simp, grind =]
theorem map_shiftedPowerSumPoly [NeZero f] {S : Type*} [CommRing S] [Algebra ℚ S]
    (χ : DirichletCharacter R f) (φ : R →+* S) (N n : ℕ) :
    (shiftedPowerSumPoly χ N n).map φ = shiftedPowerSumPoly (χ.ringHomComp φ) N n := by
  rw [shiftedPowerSumPoly_def, shiftedPowerSumPoly_def, ← Polynomial.coe_mapRingHom φ]
  simp only [map_mul, map_sub, map_add, map_pow, map_sum, map_natCast,
    RingHom.map_rat_algebraMap, Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_X,
    MulChar.ringHomComp_apply]

/-- Decomposition of `(shiftedPowerSumPoly χ N n).eval x` in terms of `powerSum χ 0` and
`(powerSumPoly χ n).eval x`. -/
theorem eval_shiftedPowerSumPoly_eq_mul_powerSum_sub [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) (x : R) :
    (shiftedPowerSumPoly χ N n).eval x =
      algebraMap ℚ R ((N.factorial : ℚ) / ((N + n).factorial : ℚ) * (f : ℚ) ^ n) *
          (algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) * powerSum χ 0) -
        algebraMap ℚ R ((f : ℚ)⁻¹ ^ N * (n.factorial : ℚ)⁻¹) * (powerSumPoly χ n).eval x := by
  rw [eval_shiftedPowerSumPoly, powerSum_def, eval_powerSumPoly]
  simp_rw [pow_zero, mul_one, mul_sub]
  rw [Finset.sum_sub_distrib, mul_sub]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [map_mul]
  ring

end ShiftedPowerSums

section SolvedRecurrences

variable {f : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma inv_choose_mul_sum_eval_hypergeomBernoulliPoly_aux [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) (x : R) :
    algebraMap ℚ R ((N + n).choose n : ℚ)⁻¹ *
        ∑ i ∈ Finset.range (n + 1),
          ((N + n).choose i : R) * (hypergeomBernoulliPoly χ N i).eval x *
            (f : R) ^ (N + n - i) =
      (powerSumPoly χ n).eval x := by
  have hcleared :
      ∑ i ∈ Finset.range (n + 1),
          ((N + n).choose i : R) * (hypergeomBernoulliPoly χ N i).eval x *
            (f : R) ^ (N + n - i) =
        ((N + n).choose n : R) * (powerSumPoly χ n).eval x := by
    have hterm : ∀ i ∈ Finset.range (n + 1),
        ((N + n).choose i : R) * (hypergeomBernoulliPoly χ N i).eval x *
            (f : R) ^ (N + n - i) =
          ∑ a ∈ Finset.Icc 1 f,
            χ (a : ZMod f) * ((f : R) ^ n * (((N + n).choose i : R) *
              Polynomial.aeval (algebraMap ℚ R (f : ℚ)⁻¹ * (x + (a : R)))
                (Polynomial.bernoulliHypergeom N i))) := by
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [eval_hypergeomBernoulliPoly_eq_sum_aeval_bernoulliHypergeom]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hf : algebraMap ℚ R ((f : ℚ) ^ ((i : ℤ) - N)) * (f : R) ^ (N + n - i) =
          (f : R) ^ n := by
        have hf0 : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
        rw [← map_natCast (algebraMap ℚ R) f, ← map_pow, ← map_mul, ← zpow_natCast (f : ℚ),
          ← zpow_add₀ hf0, show ((i : ℤ) - N + ((N + n - i : ℕ) : ℤ)) = (n : ℤ) by omega,
          zpow_natCast, map_pow, map_natCast]
      calc
        ((N + n).choose i : R) * (algebraMap ℚ R ((f : ℚ) ^ ((i : ℤ) - N)) *
              (χ (a : ZMod f) * Polynomial.aeval (algebraMap ℚ R (f : ℚ)⁻¹ * (x + (a : R)))
                (Polynomial.bernoulliHypergeom N i))) * (f : R) ^ (N + n - i)
            = χ (a : ZMod f) *
                ((algebraMap ℚ R ((f : ℚ) ^ ((i : ℤ) - N)) * (f : R) ^ (N + n - i)) *
                  (((N + n).choose i : R) *
                    Polynomial.aeval (algebraMap ℚ R (f : ℚ)⁻¹ * (x + (a : R)))
                      (Polynomial.bernoulliHypergeom N i))) := by ring
        _ = _ := by rw [hf]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm, eval_powerSumPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, Polynomial.sum_choose_add_aeval_bernoulliHypergeom,
      mul_pow]
    have hf_mul : (f : R) ^ n * (algebraMap ℚ R (f : ℚ)⁻¹) ^ n = 1 := by
      rw [← mul_pow, ← map_natCast (algebraMap ℚ R), ← map_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne f)), map_one, one_pow]
    calc
      χ (a : ZMod f) * ((f : R) ^ n * (((N + n).choose n : R) *
            ((algebraMap ℚ R (f : ℚ)⁻¹) ^ n * (x + (a : R)) ^ n)))
          = ((N + n).choose n : R) * (χ (a : ZMod f) *
              (((f : R) ^ n * (algebraMap ℚ R (f : ℚ)⁻¹) ^ n) * (x + (a : R)) ^ n)) := by ring
      _ = ((N + n).choose n : R) * (χ (a : ZMod f) * (x + (a : R)) ^ n) := by
            rw [hf_mul, one_mul]
  have hpos : ((N + n).choose n : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left n N)).ne'
  rw [hcleared, ← mul_assoc, ← map_natCast (algebraMap ℚ R) ((N + n).choose n), ← map_mul,
    inv_mul_cancel₀ hpos, map_one, one_mul]

private lemma rat_inv_choose_mul_choose_mul_pow (N n i f : ℕ) (hi : i ≤ n) (hf : f ≠ 0) :
    ((N + n).choose n : ℚ)⁻¹ * ((N + n).choose i : ℚ) * (f : ℚ) ^ (N + n - i) *
        ((f : ℚ)⁻¹ ^ N) =
      ((N.factorial * n.factorial : ℚ) /
        (((N + n - i).factorial * i.factorial : ℕ) : ℚ)) * (f : ℚ) ^ (n - i) := by
  have h1 : ((N + n).choose n * N.factorial * n.factorial : ℕ) = (N + n).factorial := by
    simpa [Nat.add_sub_cancel, mul_comm, mul_left_comm, mul_assoc] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n N)
  have h2 : ((N + n).choose i * i.factorial * (N + n - i).factorial : ℕ) =
      (N + n).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ N + n)
  have h1q : ((N + n).choose n : ℚ) * (N.factorial : ℚ) * (n.factorial : ℚ) =
      ((N + n).factorial : ℚ) := by exact_mod_cast h1
  have h2q : ((N + n).choose i : ℚ) * (i.factorial : ℚ) * ((N + n - i).factorial : ℚ) =
      ((N + n).factorial : ℚ) := by exact_mod_cast h2
  have hch_eq : ((N + n).choose n : ℚ)⁻¹ * ((N + n).choose i : ℚ) =
      (N.factorial : ℚ) * (n.factorial : ℚ) /
        (((N + n - i).factorial * i.factorial : ℕ) : ℚ) := by
    have hNn : ((N + n).choose n : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left n N)).ne'
    have hif : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
    have hNni : ((N + n - i).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (N + n - i).factorial_ne_zero
    rw [← h1q] at h2q
    push_cast
    field_simp [hNn, hif, hNni]
    linear_combination h2q
  have hf_ne : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hf
  have hpow : (f : ℚ) ^ (N + n - i) * (f : ℚ)⁻¹ ^ N = (f : ℚ) ^ (n - i) := by
    rw [show N + n - i = N + (n - i) by omega, pow_add, inv_pow]
    field_simp [hf_ne]
  rw [mul_assoc _ _ ((f : ℚ)⁻¹ ^ N), hpow, hch_eq]

/-- Solved recurrence for evaluations of `hypergeomBernoulliPoly`:
$B_{N, n, \chi}(x) = f^{-N} S_n(x) -
\sum_{i=0}^{n-1} \frac{N!\, n!\, f^{n - i}}{(N + n - i)!\, i!} B_{N, i, \chi}(x)$. -/
theorem eval_hypergeomBernoulliPoly_eq_sub_sum [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) (x : R) :
    (hypergeomBernoulliPoly χ N n).eval x =
      algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) * (powerSumPoly χ n).eval x -
        ∑ i ∈ Finset.range n,
          algebraMap ℚ R
              ((N.factorial * n.factorial : ℚ) /
                (((N + n - i).factorial * i.factorial : ℕ) : ℚ) * (f : ℚ) ^ (n - i)) *
            (hypergeomBernoulliPoly χ N i).eval x := by
  have hrec := inv_choose_mul_sum_eval_hypergeomBernoulliPoly_aux χ N n x
  rw [Finset.sum_range_succ, Nat.add_sub_cancel, mul_add, Finset.mul_sum] at hrec
  replace hrec := congr_arg (algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) * ·) hrec
  rw [mul_add, Finset.mul_sum] at hrec
  have hmain :
      algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) *
          (algebraMap ℚ R ((N + n).choose n : ℚ)⁻¹ *
            (((N + n).choose n : R) * (hypergeomBernoulliPoly χ N n).eval x * (f : R) ^ N)) =
        (hypergeomBernoulliPoly χ N n).eval x := by
    have hNn : ((N + n).choose n : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left n N)).ne'
    have hf0 : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
    have hq : algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) *
          algebraMap ℚ R ((N + n).choose n : ℚ)⁻¹ *
          ((N + n).choose n : R) * (f : R) ^ N = 1 := by
      rw [← map_natCast (algebraMap ℚ R) ((N + n).choose n),
        ← map_natCast (algebraMap ℚ R) f, ← map_pow, ← map_mul, ← map_mul, ← map_mul]
      convert map_one (algebraMap ℚ R)
      rw [inv_pow]
      field_simp [hNn, hf0]
    linear_combination (hypergeomBernoulliPoly χ N n).eval x * hq
  have htail :
      ∑ i ∈ Finset.range n,
          algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) *
            (algebraMap ℚ R ((N + n).choose n : ℚ)⁻¹ *
              (((N + n).choose i : R) * (hypergeomBernoulliPoly χ N i).eval x *
                (f : R) ^ (N + n - i))) =
        ∑ i ∈ Finset.range n,
          algebraMap ℚ R
              ((N.factorial * n.factorial : ℚ) /
                (((N + n - i).factorial * i.factorial : ℕ) : ℚ) * (f : ℚ) ^ (n - i)) *
            (hypergeomBernoulliPoly χ N i).eval x := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := (Finset.mem_range.mp hi).le
    have hmap := congr_arg (algebraMap ℚ R)
      (rat_inv_choose_mul_choose_mul_pow N n i f hin (NeZero.ne f))
    simp only [map_mul, map_natCast, map_pow] at hmap ⊢
    linear_combination (hypergeomBernoulliPoly χ N i).eval x * hmap
  rw [hmain, htail, add_comm] at hrec
  exact eq_sub_iff_add_eq.mpr hrec

/-- Solved recurrence in `Polynomial R` for `hypergeomBernoulliPoly`. -/
theorem hypergeomBernoulliPoly_eq_sub_sum [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) :
    hypergeomBernoulliPoly χ N n =
      algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) • powerSumPoly χ n -
        ∑ i ∈ Finset.range n,
          algebraMap ℚ R
              ((N.factorial * n.factorial : ℚ) /
                (((N + n - i).factorial * i.factorial : ℕ) : ℚ) * (f : ℚ) ^ (n - i)) •
            hypergeomBernoulliPoly χ N i := by
  have h := eval_hypergeomBernoulliPoly_eq_sub_sum
    (χ.ringHomComp Polynomial.C) N n Polynomial.X
  simp_rw [← map_hypergeomBernoulliPoly χ Polynomial.C, ← map_powerSumPoly χ Polynomial.C,
    Polynomial.eval_map, Polynomial.eval₂_C_X] at h
  rw [h]
  congr 1
  · rw [Polynomial.smul_eq_C_mul, ← RingHom.map_rat_algebraMap (Polynomial.C : R →+* Polynomial R)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.smul_eq_C_mul, ← RingHom.map_rat_algebraMap (Polynomial.C : R →+* Polynomial R)]

/-- Solved recurrence for `hypergeomBernoulli`:
$B_{N, n, \chi} = f^{-N} S_n -
\sum_{i=0}^{n-1} \frac{N!\, n!\, f^{n - i}}{(N + n - i)!\, i!} B_{N, i, \chi}$. -/
theorem hypergeomBernoulli_eq_sub_sum [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) :
    hypergeomBernoulli χ N n =
      algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) * powerSum χ n -
        ∑ i ∈ Finset.range n,
          algebraMap ℚ R
              ((N.factorial * n.factorial : ℚ) /
                (((N + n - i).factorial * i.factorial : ℕ) : ℚ) * (f : ℚ) ^ (n - i)) *
            hypergeomBernoulli χ N i := by
  simpa only [eval_zero_hypergeomBernoulliPoly, eval_zero_powerSumPoly] using
    eval_hypergeomBernoulliPoly_eq_sub_sum χ N n 0

/-- Factorial-divided recurrence for evaluations of `hypergeomBernoulliPoly`:
$\frac{B_{N, n, \chi}(x)}{n!} = \frac{S_n(x)}{f^N n!} -
\sum_{i=0}^{n-1} \frac{N!\, f^{n - i}}{(N + n - i)!} \frac{B_{N, i, \chi}(x)}{i!}$. -/
theorem div_factorial_eval_hypergeomBernoulliPoly_eq_sub_sum [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) (x : R) :
    algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (hypergeomBernoulliPoly χ N n).eval x =
      algebraMap ℚ R ((f : ℚ)⁻¹ ^ N * (n.factorial : ℚ)⁻¹) * (powerSumPoly χ n).eval x -
        ∑ i ∈ Finset.range n,
          algebraMap ℚ R ((N.factorial : ℚ) / ((N + n - i).factorial : ℚ) * (f : ℚ) ^ (n - i)) *
            (algebraMap ℚ R (i.factorial : ℚ)⁻¹ * (hypergeomBernoulliPoly χ N i).eval x) := by
  have h := congr_arg (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * ·)
    (eval_hypergeomBernoulliPoly_eq_sub_sum χ N n x)
  rw [mul_sub, Finset.mul_sum] at h
  rw [h]
  congr 1
  · rw [← mul_assoc, ← map_mul, mul_comm ((n.factorial : ℚ)⁻¹)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hif : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
    have hq :
        (n.factorial : ℚ)⁻¹ *
            ((N.factorial * n.factorial : ℚ) /
              (((N + n - i).factorial * i.factorial : ℕ) : ℚ) * (f : ℚ) ^ (n - i)) =
          ((N.factorial : ℚ) / ((N + n - i).factorial : ℚ) * (f : ℚ) ^ (n - i)) *
            (i.factorial : ℚ)⁻¹ := by
      push_cast
      field_simp [hnf, hif]
    have hm := congr_arg (algebraMap ℚ R) hq
    rw [map_mul (algebraMap ℚ R) (n.factorial : ℚ)⁻¹ _,
      map_mul (algebraMap ℚ R) _ (i.factorial : ℚ)⁻¹] at hm
    rw [← mul_assoc, hm, mul_assoc]

end SolvedRecurrences

section GlaisherDeterminants

variable {f : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The `n × n` Glaisher-type upper-Hessenberg matrix parameterized by bottom row `b n, …, b 1`,
superdiagonal entries `1`, and lower-triangular Toeplitz entries
$\alpha_k = \frac{N!}{(N + k)!} f^k$. -/
def hypergeomGlaisherMatrix (b : ℕ → R) (N f n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if (i : ℕ) + 1 = n then b (n - (j : ℕ))
    else if (j : ℕ) ≤ (i : ℕ) then
      algebraMap ℚ R
        ((N.factorial : ℚ) / ((N + ((i : ℕ) - (j : ℕ) + 1)).factorial : ℚ) *
          (f : ℚ) ^ ((i : ℕ) - (j : ℕ) + 1))
    else if (j : ℕ) = (i : ℕ) + 1 then 1
    else 0

/-- Definitional formula for `hypergeomGlaisherMatrix`. -/
theorem hypergeomGlaisherMatrix_def (b : ℕ → R) (N f n : ℕ) :
    hypergeomGlaisherMatrix b N f n =
      Matrix.of fun i j : Fin n ↦
        if (i : ℕ) + 1 = n then b (n - (j : ℕ))
        else if (j : ℕ) ≤ (i : ℕ) then
          algebraMap ℚ R
            ((N.factorial : ℚ) / ((N + ((i : ℕ) - (j : ℕ) + 1)).factorial : ℚ) *
              (f : ℚ) ^ ((i : ℕ) - (j : ℕ) + 1))
        else if (j : ℕ) = (i : ℕ) + 1 then 1
        else 0 := by
  rfl

/-- Entrywise evaluation of `hypergeomGlaisherMatrix`. -/
@[simp, grind =]
theorem hypergeomGlaisherMatrix_apply (b : ℕ → R) (N f : ℕ) {n : ℕ} (i j : Fin n) :
    hypergeomGlaisherMatrix b N f n i j =
      if (i : ℕ) + 1 = n then b (n - (j : ℕ))
      else if (j : ℕ) ≤ (i : ℕ) then
        algebraMap ℚ R
          ((N.factorial : ℚ) / ((N + ((i : ℕ) - (j : ℕ) + 1)).factorial : ℚ) *
            (f : ℚ) ^ ((i : ℕ) - (j : ℕ) + 1))
      else if (j : ℕ) = (i : ℕ) + 1 then 1
      else 0 := by
  rfl

/-- Ring homomorphisms of commutative `ℚ`-algebras preserve `hypergeomGlaisherMatrix`. -/
@[simp, grind =]
theorem map_hypergeomGlaisherMatrix {S : Type*} [CommRing S] [Algebra ℚ S]
    (φ : R →+* S) (b : ℕ → R) (N f n : ℕ) :
    (hypergeomGlaisherMatrix b N f n).map φ =
      hypergeomGlaisherMatrix (fun k ↦ φ (b k)) N f n := by
  ext i j
  rw [Matrix.map_apply, hypergeomGlaisherMatrix_apply, hypergeomGlaisherMatrix_apply]
  split_ifs <;> simp [RingHom.map_rat_algebraMap]

private lemma hypergeomGlaisherMatrix_conj_eq_unitHessenbergColMatrix
    (b : ℕ → R) (N f n : ℕ) :
    Matrix.diagonal (fun i : Fin n ↦ (-1 : R) ^ (i : ℕ)) *
        (hypergeomGlaisherMatrix b N f n).submatrix Fin.revPerm Fin.revPerm *
        Matrix.diagonal (fun i : Fin n ↦ (-1 : R) ^ (i : ℕ)) =
      Matrix.unitHessenbergColMatrix
        (fun j i ↦
          if i = 0 then (-1 : R) ^ j * b (j + 1)
          else (-1 : R) ^ (i + j) *
            algebraMap ℚ R
              ((N.factorial : ℚ) / ((N + (j - i + 1)).factorial : ℚ) *
                (f : ℚ) ^ (j - i + 1)))
        n := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply, Fin.revPerm_apply,
    Fin.revPerm_apply, hypergeomGlaisherMatrix_apply, Matrix.unitHessenbergColMatrix_apply]
  have hi_rev : ((Fin.rev i : Fin n) : ℕ) = n - ((i : ℕ) + 1) := Fin.val_rev i
  have hj_rev : ((Fin.rev j : Fin n) : ℕ) = n - ((j : ℕ) + 1) := Fin.val_rev j
  have hi_lt : (i : ℕ) < n := i.isLt
  have hj_lt : (j : ℕ) < n := j.isLt
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · simp only [hij, ↓reduceIte]
    by_cases hi0 : (i : ℕ) = 0
    · have hrev_last : ((Fin.rev i : Fin n) : ℕ) + 1 = n := by omega
      have hsub : n - ((Fin.rev j : Fin n) : ℕ) = (j : ℕ) + 1 := by omega
      simp only [hi0, ↓reduceIte, hrev_last, hsub]
      ring
    · have hrev_not_last : ((Fin.rev i : Fin n) : ℕ) + 1 ≠ n := by omega
      have hrev_le : ((Fin.rev j : Fin n) : ℕ) ≤ ((Fin.rev i : Fin n) : ℕ) := by omega
      have hsub : ((Fin.rev i : Fin n) : ℕ) - ((Fin.rev j : Fin n) : ℕ) + 1 =
          (j : ℕ) - (i : ℕ) + 1 := by omega
      simp only [hi0, ↓reduceIte, hrev_not_last, hrev_le, hsub]
      ring
  · simp only [hij, ↓reduceIte]
    have hrev_not_last : ((Fin.rev i : Fin n) : ℕ) + 1 ≠ n := by omega
    have hrev_not_le : ¬ ((Fin.rev j : Fin n) : ℕ) ≤ ((Fin.rev i : Fin n) : ℕ) := by omega
    by_cases hisucc : (i : ℕ) = (j : ℕ) + 1
    · have hj_rev_succ : ((Fin.rev j : Fin n) : ℕ) = ((Fin.rev i : Fin n) : ℕ) + 1 := by omega
      simp only [hisucc, ↓reduceIte, hrev_not_last, hj_rev_succ, Nat.not_succ_le_self, mul_one]
      rw [← pow_add, show ((j : ℕ) + 1 + (j : ℕ)) = 2 * (j : ℕ) + 1 by omega, pow_add, pow_mul]
      norm_num
    · have hj_rev_ne : ((Fin.rev j : Fin n) : ℕ) ≠ ((Fin.rev i : Fin n) : ℕ) + 1 := by omega
      simp only [hisucc, ↓reduceIte, hrev_not_last, hrev_not_le, hj_rev_ne, mul_zero, zero_mul]

/-- Recurrence-based evaluation of `hypergeomGlaisherMatrix`: if `u` satisfies `u 1 = b 1` and the
alternating column recurrence from bottom row `b` and Toeplitz coefficients
$\alpha_k = \frac{N!}{(N + k)!} f^k$, then `(hypergeomGlaisherMatrix b N f n).det = u n` for
`1 ≤ n`. -/
theorem det_hypergeomGlaisherMatrix_eq {b u : ℕ → R} {N f n : ℕ} (hn : 1 ≤ n)
    (h1 : u 1 = b 1)
    (hrec : ∀ j, 1 ≤ j → j < n →
      u (j + 1) = (-1 : R) ^ j * b (j + 1) +
        ∑ i ∈ Finset.Ico 1 (j + 1),
          (-1 : R) ^ (i + j) *
            algebraMap ℚ R
              ((N.factorial : ℚ) / ((N + (j - i + 1)).factorial : ℚ) *
                (f : ℚ) ^ (j - i + 1)) * u i) :
    (hypergeomGlaisherMatrix b N f n).det = u n := by
  let p : ℕ → ℕ → R := fun j i ↦
    if i = 0 then (-1 : R) ^ j * b (j + 1)
    else (-1 : R) ^ (i + j) *
      algebraMap ℚ R
        ((N.factorial : ℚ) / ((N + (j - i + 1)).factorial : ℚ) *
          (f : ℚ) ^ (j - i + 1))
  let d : Fin n → R := fun i ↦ (-1 : R) ^ (i : ℕ)
  have hdet_conj :
      (hypergeomGlaisherMatrix b N f n).det = (Matrix.unitHessenbergColMatrix p n).det := by
    have hconj := congr_arg Matrix.det
      (hypergeomGlaisherMatrix_conj_eq_unitHessenbergColMatrix b N f n)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_diagonal]
      at hconj
    have hsq :
        (∏ i : Fin n, d i) * (hypergeomGlaisherMatrix b N f n).det * (∏ i : Fin n, d i) =
          (hypergeomGlaisherMatrix b N f n).det := by
      calc
        (∏ i : Fin n, d i) * (hypergeomGlaisherMatrix b N f n).det * (∏ i : Fin n, d i)
            = ((∏ i : Fin n, d i) * (∏ i : Fin n, d i)) *
                (hypergeomGlaisherMatrix b N f n).det := by ring
        _ = (∏ i : Fin n, (d i * d i)) * (hypergeomGlaisherMatrix b N f n).det := by
              rw [Finset.prod_mul_distrib]
        _ = (∏ _ : Fin n, (1 : R)) * (hypergeomGlaisherMatrix b N f n).det := by
              refine congr_arg (· * _) (Finset.prod_congr rfl fun i _ ↦ ?_)
              dsimp only [d]
              rw [← mul_pow]
              norm_num
        _ = (hypergeomGlaisherMatrix b N f n).det := by simp
    exact hsq.symm.trans hconj
  let u' : ℕ → R := fun k ↦ if k = 0 then 1 else u k
  have hu' : (Matrix.unitHessenbergColMatrix p n).det = u' n := by
    refine Matrix.det_unitHessenbergColMatrix_eq_of_rec_one (u := u') rfl fun j hj ↦ ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simp only [zero_add, one_ne_zero, ↓reduceIte, Finset.sum_range_one, p, u',
        pow_zero, one_mul, mul_one, h1]
    · have hsum :
          ∑ i ∈ Finset.range (j + 1), p j i * u' i =
            p j 0 * u' 0 + ∑ i ∈ Finset.Ico 1 (j + 1), p j i * u' i :=
        Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ j + 1)
      have htail :
          ∑ i ∈ Finset.Ico 1 (j + 1), p j i * u' i =
            ∑ i ∈ Finset.Ico 1 (j + 1),
              (-1 : R) ^ (i + j) *
                algebraMap ℚ R
                  ((N.factorial : ℚ) / ((N + (j - i + 1)).factorial : ℚ) *
                    (f : ℚ) ^ (j - i + 1)) * u i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi0 : i ≠ 0 := by have := (Finset.mem_Ico.mp hi).1; omega
        simp [p, u', hi0]
      rw [hsum, htail]
      simp only [u', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, p, mul_one,
        hrec j hj1 hj]
  rw [hdet_conj, hu']
  have hn0 : n ≠ 0 := by omega
  simp [u', hn0]

private lemma neg_one_pow_sub_eq_add {A : Type*} [Ring A] {j i : ℕ} (hi : i ≤ j + 1) :
    -(-1 : A) ^ (j + 1 - i) = (-1 : A) ^ (i + j) := by
  have h1 : (-1 : A) ^ (j + 1 - i) * (-1 : A) ^ (i + j) = -1 := by
    rw [← pow_add, show j + 1 - i + (i + j) = 2 * j + 1 by omega, pow_add, pow_mul]
    norm_num
  have h3 : (-1 : A) ^ (i + j) * (-1 : A) ^ (i + j) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    -(-1 : A) ^ (j + 1 - i)
        = -((-1 : A) ^ (j + 1 - i) * 1) := by rw [mul_one]
    _ = -((-1 : A) ^ (j + 1 - i) * ((-1 : A) ^ (i + j) * (-1 : A) ^ (i + j))) := by rw [h3]
    _ = -(((-1 : A) ^ (j + 1 - i) * (-1 : A) ^ (i + j)) * (-1 : A) ^ (i + j)) := by
          rw [mul_assoc]
    _ = -((-1 : A) * (-1 : A) ^ (i + j)) := by rw [h1]
    _ = (-1 : A) ^ (i + j) := by simp

/-- Upper-Hessenberg Glaisher determinant expression for Howard's hypergeometric Bernoulli numbers
(`1 ≤ n`), with bottom row $N! / (N + k)!$ and $f = 1$. -/
theorem bernoulliHypergeom_eq_det (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    algebraMap ℚ R (Bernoulli.bernoulliHypergeom N n) =
      (-1 : R) ^ n * (n.factorial : R) *
        (hypergeomGlaisherMatrix
          (fun k ↦ algebraMap ℚ R ((N.factorial : ℚ) / ((N + k).factorial : ℚ))) N 1 n).det := by
  let b : ℕ → R := fun k ↦ algebraMap ℚ R ((N.factorial : ℚ) / ((N + k).factorial : ℚ))
  let u : ℕ → R := fun k ↦
    (-1 : R) ^ k * algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
      algebraMap ℚ R (Bernoulli.bernoulliHypergeom N k)
  have hrec_all (m : ℕ) (hm : 1 ≤ m) :
      algebraMap ℚ R ((m.factorial : ℚ)⁻¹ * Bernoulli.bernoulliHypergeom N m) =
        -∑ i ∈ Finset.range m,
          algebraMap ℚ R ((N.factorial : ℚ) / ((N + (m - i)).factorial : ℚ)) *
            algebraMap ℚ R ((i.factorial : ℚ)⁻¹ * Bernoulli.bernoulliHypergeom N i) := by
    have hq := Bernoulli.bernoulliHypergeom_eq_neg_sum (N := N) hm
    have hqm := congr_arg ((m.factorial : ℚ)⁻¹ * ·) hq
    rw [mul_neg, Finset.mul_sum] at hqm
    have hrhs :
        -∑ i ∈ Finset.range m,
            (m.factorial : ℚ)⁻¹ *
              (((N.factorial * m.factorial : ℕ) : ℚ) /
                (((N + m - i).factorial * i.factorial : ℕ) : ℚ) *
                  Bernoulli.bernoulliHypergeom N i) =
          -∑ i ∈ Finset.range m,
            ((N.factorial : ℚ) / ((N + (m - i)).factorial : ℚ)) *
              ((i.factorial : ℚ)⁻¹ * Bernoulli.bernoulliHypergeom N i) := by
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := (Finset.mem_range.mp hi).le
      have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      push_cast
      rw [show N + m - i = N + (m - i) by omega]
      field_simp [hmf]
    rw [hrhs] at hqm
    simpa only [map_mul, map_neg, map_sum] using congr_arg (algebraMap ℚ R) hqm
  have h1 : u 1 = b 1 := by
    have h := congr_arg ((-1 : R) * ·) (hrec_all 1 le_rfl)
    simpa [u, b, Finset.sum_range_one] using h
  have hrec : ∀ j, 1 ≤ j → j < n →
      u (j + 1) = (-1 : R) ^ j * b (j + 1) +
        ∑ i ∈ Finset.Ico 1 (j + 1),
          (-1 : R) ^ (i + j) *
            algebraMap ℚ R
              ((N.factorial : ℚ) / ((N + (j - i + 1)).factorial : ℚ) *
                ((1 : ℕ) : ℚ) ^ (j - i + 1)) * u i := by
    intro j _ _
    have hm := congr_arg ((-1 : R) ^ (j + 1) * ·) (hrec_all (j + 1) (by omega))
    rw [mul_neg, Finset.mul_sum, Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ j + 1), neg_add]
      at hm
    have hu_lhs : (-1 : R) ^ (j + 1) *
        algebraMap ℚ R (((j + 1).factorial : ℚ)⁻¹ * Bernoulli.bernoulliHypergeom N (j + 1)) =
        u (j + 1) := by
      simp only [u, map_mul, mul_assoc]
    have h0 :
        -((-1 : R) ^ (j + 1) *
            (algebraMap ℚ R ((N.factorial : ℚ) / ((N + (j + 1 - 0)).factorial : ℚ)) *
              algebraMap ℚ R (((0 : ℕ).factorial : ℚ)⁻¹ * Bernoulli.bernoulliHypergeom N 0))) =
          (-1 : R) ^ j * b (j + 1) := by
      simp only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
        Bernoulli.bernoulliHypergeom_zero_right, mul_one, map_one, pow_succ]
      dsimp only [b]
      ring
    have htail :
        -∑ i ∈ Finset.Ico 1 (j + 1),
            (-1 : R) ^ (j + 1) *
              (algebraMap ℚ R ((N.factorial : ℚ) / ((N + (j + 1 - i)).factorial : ℚ)) *
                algebraMap ℚ R ((i.factorial : ℚ)⁻¹ * Bernoulli.bernoulliHypergeom N i)) =
          ∑ i ∈ Finset.Ico 1 (j + 1),
            (-1 : R) ^ (i + j) *
              algebraMap ℚ R
                ((N.factorial : ℚ) / ((N + (j - i + 1)).factorial : ℚ) *
                  ((1 : ℕ) : ℚ) ^ (j - i + 1)) * u i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
      have hsign : -(-1 : R) ^ (j + 1) = (-1 : R) ^ (i + j) * (-1 : R) ^ i := by
        rw [← neg_one_pow_sub_eq_add (A := R) (by omega : i ≤ j + 1), neg_mul, ← pow_add,
          show j + 1 - i + i = j + 1 by omega]
      rw [show j + 1 - i = j - i + 1 by omega]
      simp only [Nat.cast_one, one_pow, mul_one, map_mul, u]
      linear_combination
        (algebraMap ℚ R ((N.factorial : ℚ) / ((N + (j - i + 1)).factorial : ℚ)) *
          (algebraMap ℚ R (i.factorial : ℚ)⁻¹ *
            algebraMap ℚ R (Bernoulli.bernoulliHypergeom N i))) * hsign
    rw [hu_lhs, h0, htail] at hm
    exact hm
  have hdet := det_hypergeomGlaisherMatrix_eq (b := b) (u := u) (N := N) (f := 1) hn h1 hrec
  rw [hdet]
  have hf : (n.factorial : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), map_one]
  have hsq : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  calc
    algebraMap ℚ R (Bernoulli.bernoulliHypergeom N n)
        = ((-1 : R) ^ n * (-1 : R) ^ n) *
            ((n.factorial : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹) *
            algebraMap ℚ R (Bernoulli.bernoulliHypergeom N n) := by
          rw [hsq, hf, one_mul, one_mul]
    _ = (-1 : R) ^ n * (n.factorial : R) * u n := by dsimp only [u]; ring

/-- The `n × n` upper-Hessenberg determinant matrix representing `hypergeomBernoulli χ N n`. -/
def hypergeomBernoulliDetMatrix [NeZero f] (χ : DirichletCharacter R f) (N n : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  hypergeomGlaisherMatrix (shiftedPowerSum χ N) N f n

/-- Definitional formula for `hypergeomBernoulliDetMatrix`. -/
theorem hypergeomBernoulliDetMatrix_def [NeZero f] (χ : DirichletCharacter R f) (N n : ℕ) :
    hypergeomBernoulliDetMatrix χ N n =
      hypergeomGlaisherMatrix (shiftedPowerSum χ N) N f n := by
  rfl

/-- Entrywise evaluation of `hypergeomBernoulliDetMatrix`. -/
@[simp, grind =]
theorem hypergeomBernoulliDetMatrix_apply [NeZero f] (χ : DirichletCharacter R f)
    (N : ℕ) {n : ℕ} (i j : Fin n) :
    hypergeomBernoulliDetMatrix χ N n i j =
      if (i : ℕ) + 1 = n then shiftedPowerSum χ N (n - (j : ℕ))
      else if (j : ℕ) ≤ (i : ℕ) then
        algebraMap ℚ R
          ((N.factorial : ℚ) / ((N + ((i : ℕ) - (j : ℕ) + 1)).factorial : ℚ) *
            (f : ℚ) ^ ((i : ℕ) - (j : ℕ) + 1))
      else if (j : ℕ) = (i : ℕ) + 1 then 1
      else 0 := by
  rfl

/-- Ring homomorphisms of commutative `ℚ`-algebras preserve `hypergeomBernoulliDetMatrix`. -/
@[simp, grind =]
theorem map_hypergeomBernoulliDetMatrix [NeZero f] {S : Type*} [CommRing S] [Algebra ℚ S]
    (χ : DirichletCharacter R f) (φ : R →+* S) (N n : ℕ) :
    (hypergeomBernoulliDetMatrix χ N n).map φ =
      hypergeomBernoulliDetMatrix (χ.ringHomComp φ) N n := by
  simp [hypergeomBernoulliDetMatrix_def]

/-- The `n × n` upper-Hessenberg polynomial determinant matrix representing
`hypergeomBernoulliPoly χ N n`. -/
noncomputable def hypergeomBernoulliPolyDetMatrix [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) :
    Matrix (Fin n) (Fin n) (Polynomial R) :=
  hypergeomGlaisherMatrix (shiftedPowerSumPoly χ N) N f n

/-- Definitional formula for `hypergeomBernoulliPolyDetMatrix`. -/
theorem hypergeomBernoulliPolyDetMatrix_def [NeZero f] (χ : DirichletCharacter R f) (N n : ℕ) :
    hypergeomBernoulliPolyDetMatrix χ N n =
      hypergeomGlaisherMatrix (shiftedPowerSumPoly χ N) N f n := by
  rfl

/-- Entrywise evaluation of `hypergeomBernoulliPolyDetMatrix`. -/
@[grind =]
theorem hypergeomBernoulliPolyDetMatrix_apply [NeZero f] (χ : DirichletCharacter R f)
    (N : ℕ) {n : ℕ} (i j : Fin n) :
    hypergeomBernoulliPolyDetMatrix χ N n i j =
      if (i : ℕ) + 1 = n then shiftedPowerSumPoly χ N (n - (j : ℕ))
      else if (j : ℕ) ≤ (i : ℕ) then
        Polynomial.C
          (algebraMap ℚ R
            ((N.factorial : ℚ) / ((N + ((i : ℕ) - (j : ℕ) + 1)).factorial : ℚ) *
              (f : ℚ) ^ ((i : ℕ) - (j : ℕ) + 1)))
      else if (j : ℕ) = (i : ℕ) + 1 then 1
      else 0 := by
  rw [hypergeomBernoulliPolyDetMatrix_def, hypergeomGlaisherMatrix_apply]
  split_ifs
  · rfl
  · rw [← RingHom.map_rat_algebraMap (Polynomial.C : R →+* Polynomial R)]
  · rfl
  · rfl

/-- Ring homomorphisms of commutative `ℚ`-algebras preserve `hypergeomBernoulliPolyDetMatrix`. -/
@[simp, grind =]
theorem map_hypergeomBernoulliPolyDetMatrix [NeZero f] {S : Type*} [CommRing S] [Algebra ℚ S]
    (χ : DirichletCharacter R f) (φ : R →+* S) (N n : ℕ) :
    (hypergeomBernoulliPolyDetMatrix χ N n).map (Polynomial.map φ) =
      hypergeomBernoulliPolyDetMatrix (χ.ringHomComp φ) N n := by
  rw [hypergeomBernoulliPolyDetMatrix_def, ← Polynomial.coe_mapRingHom φ,
    map_hypergeomGlaisherMatrix, hypergeomBernoulliPolyDetMatrix_def]
  congr 1
  funext k
  exact map_shiftedPowerSumPoly χ φ N k

private lemma det_hypergeomGlaisherMatrix_eval_poly [NeZero f]
    (χ : DirichletCharacter R f) (N : ℕ) {n : ℕ} (hn : 1 ≤ n) (x : R) :
    (hypergeomBernoulliPoly χ N n).eval x =
      (-1 : R) ^ n * (n.factorial : R) *
        (hypergeomGlaisherMatrix
          (fun k ↦ (shiftedPowerSumPoly χ N k).eval x) N f n).det := by
  let b : ℕ → R := fun k ↦ (shiftedPowerSumPoly χ N k).eval x
  let u : ℕ → R := fun k ↦
    (-1 : R) ^ k * algebraMap ℚ R (k.factorial : ℚ)⁻¹ * (hypergeomBernoulliPoly χ N k).eval x
  have h0_eval : (hypergeomBernoulliPoly χ N 0).eval x =
      algebraMap ℚ R ((f : ℚ)⁻¹ ^ N) * powerSum χ 0 := by
    rw [hypergeomBernoulliPoly_zero_right, Polynomial.eval_C, powerSum_def]
    simp_rw [pow_zero, mul_one]
  have h1 : u 1 = b 1 := by
    have hrec1 := div_factorial_eval_hypergeomBernoulliPoly_eq_sub_sum χ N 1 x
    rw [Finset.sum_range_one] at hrec1
    simp only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_mul, h0_eval]
      at hrec1
    have hsign := congr_arg ((-1 : R) * ·) hrec1
    dsimp only [u, b]
    rw [eval_shiftedPowerSumPoly_eq_mul_powerSum_sub]
    simp only [mul_sub, pow_one] at hsign ⊢
    linear_combination hsign
  have hrec : ∀ j, 1 ≤ j → j < n →
      u (j + 1) = (-1 : R) ^ j * b (j + 1) +
        ∑ i ∈ Finset.Ico 1 (j + 1),
          (-1 : R) ^ (i + j) *
            algebraMap ℚ R
              ((N.factorial : ℚ) / ((N + (j - i + 1)).factorial : ℚ) *
                (f : ℚ) ^ (j - i + 1)) * u i := by
    intro j _ _
    have hdiv := congr_arg ((-1 : R) ^ (j + 1) * ·)
      (div_factorial_eval_hypergeomBernoulliPoly_eq_sub_sum χ N (j + 1) x)
    rw [mul_sub, Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ j + 1), mul_add] at hdiv
    have hb : (-1 : R) ^ (j + 1) *
        (algebraMap ℚ R ((f : ℚ)⁻¹ ^ N * ((j + 1).factorial : ℚ)⁻¹) *
          (powerSumPoly χ (j + 1)).eval x) -
        (-1 : R) ^ (j + 1) *
          (algebraMap ℚ R ((N.factorial : ℚ) / ((N + (j + 1) - 0).factorial : ℚ) *
            (f : ℚ) ^ (j + 1 - 0)) *
            (algebraMap ℚ R ((0 : ℕ).factorial : ℚ)⁻¹ * (hypergeomBernoulliPoly χ N 0).eval x)) =
        (-1 : R) ^ j * b (j + 1) := by
      dsimp only [b]
      rw [eval_shiftedPowerSumPoly_eq_mul_powerSum_sub, Nat.sub_zero, Nat.sub_zero,
        Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_mul, h0_eval, pow_succ]
      ring
    have htail :
        -((-1 : R) ^ (j + 1) *
            ∑ i ∈ Finset.Ico 1 (j + 1),
              algebraMap ℚ R ((N.factorial : ℚ) / ((N + (j + 1) - i).factorial : ℚ) *
                (f : ℚ) ^ (j + 1 - i)) *
                (algebraMap ℚ R (i.factorial : ℚ)⁻¹ * (hypergeomBernoulliPoly χ N i).eval x)) =
          ∑ i ∈ Finset.Ico 1 (j + 1),
            (-1 : R) ^ (i + j) *
              algebraMap ℚ R
                ((N.factorial : ℚ) / ((N + (j - i + 1)).factorial : ℚ) *
                  (f : ℚ) ^ (j - i + 1)) * u i := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
      have hsign : -(-1 : R) ^ (j + 1) = (-1 : R) ^ (i + j) * (-1 : R) ^ i := by
        have h := neg_one_pow_sub_eq_add (A := R) (j := j) (i := i) (by omega)
        calc
          -(-1 : R) ^ (j + 1) = -(-1 : R) ^ (j + 1 - i) * (-1 : R) ^ i := by
            rw [neg_mul, ← pow_add, show j + 1 - i + i = j + 1 by omega]
          _ = (-1 : R) ^ (i + j) * (-1 : R) ^ i := by rw [h]
      rw [show N + (j + 1) - i = N + (j - i + 1) by omega,
        show j + 1 - i = j - i + 1 by omega]
      dsimp only [u]
      linear_combination
        (algebraMap ℚ R ((N.factorial : ℚ) / ((N + (j - i + 1)).factorial : ℚ) *
          (f : ℚ) ^ (j - i + 1)) *
          (algebraMap ℚ R (i.factorial : ℚ)⁻¹ * (hypergeomBernoulliPoly χ N i).eval x)) * hsign
    dsimp only [u]
    linear_combination hdiv + hb + htail
  have hdet := det_hypergeomGlaisherMatrix_eq (b := b) (u := u) hn h1 hrec
  rw [hdet]
  have hf : (n.factorial : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), map_one]
  have hsq : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  calc
    (hypergeomBernoulliPoly χ N n).eval x
        = ((-1 : R) ^ n * (-1 : R) ^ n) *
            ((n.factorial : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹) *
            (hypergeomBernoulliPoly χ N n).eval x := by rw [hsq, hf, one_mul, one_mul]
    _ = (-1 : R) ^ n * (n.factorial : R) * u n := by dsimp only [u]; ring

/-- Determinant expression for generalized hypergeometric Bernoulli numbers (`1 ≤ n`):
$B_{N, n, \chi} = (-1)^n n!\, \det(\mathrm{hypergeomBernoulliDetMatrix}\ \chi\ N\ n)$. -/
theorem hypergeomBernoulli_eq_det [NeZero f] (χ : DirichletCharacter R f)
    (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    hypergeomBernoulli χ N n =
      (-1 : R) ^ n * (n.factorial : R) * (hypergeomBernoulliDetMatrix χ N n).det := by
  simpa only [eval_zero_hypergeomBernoulliPoly, eval_zero_shiftedPowerSumPoly,
    hypergeomBernoulliDetMatrix_def] using
    det_hypergeomGlaisherMatrix_eval_poly χ N hn 0

/-- Determinant expression in `Polynomial R` for generalized hypergeometric Bernoulli polynomials
(`1 ≤ n`):
$B_{N, n, \chi}(X) = ((-1)^n n!) \cdot \det(\mathrm{hypergeomBernoulliPolyDetMatrix}\ \chi\ N\ n)$.
-/
theorem hypergeomBernoulliPoly_eq_det [NeZero f] (χ : DirichletCharacter R f)
    (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    hypergeomBernoulliPoly χ N n =
      ((-1 : R) ^ n * (n.factorial : R)) • (hypergeomBernoulliPolyDetMatrix χ N n).det := by
  have h := det_hypergeomGlaisherMatrix_eval_poly (χ.ringHomComp Polynomial.C) N hn Polynomial.X
  rw [← map_hypergeomBernoulliPoly χ Polynomial.C, Polynomial.eval_map, Polynomial.eval₂_C_X] at h
  have hmat :
      hypergeomGlaisherMatrix
          (fun k ↦ (shiftedPowerSumPoly (χ.ringHomComp Polynomial.C) N k).eval Polynomial.X)
          N f n =
        hypergeomBernoulliPolyDetMatrix χ N n := by
    rw [hypergeomBernoulliPolyDetMatrix_def]
    congr 1
    funext k
    rw [← map_shiftedPowerSumPoly χ Polynomial.C, Polynomial.eval_map, Polynomial.eval₂_C_X]
  rw [hmat] at h
  rw [h, Polynomial.smul_eq_C_mul, map_mul, map_pow, map_neg, map_one, map_natCast Polynomial.C]

/-- Determinant expression for evaluations of generalized hypergeometric Bernoulli polynomials
(`1 ≤ n`) at `x : R`. -/
theorem eval_hypergeomBernoulliPoly_eq_det [NeZero f] (χ : DirichletCharacter R f)
    (N : ℕ) {n : ℕ} (hn : 1 ≤ n) (x : R) :
    (hypergeomBernoulliPoly χ N n).eval x =
      (-1 : R) ^ n * (n.factorial : R) *
        (hypergeomGlaisherMatrix
          (fun k ↦ (shiftedPowerSumPoly χ N k).eval x) N f n).det :=
  det_hypergeomGlaisherMatrix_eval_poly χ N hn x

end GlaisherDeterminants

section Section6ModOneRepairs

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Evaluation of `shiftedPowerSum` for the trivial character of modulus `1`:
$\widehat{S}_n = \frac{N!}{(N + n)!} - \frac{1}{n!}$. -/
theorem shiftedPowerSum_one_modOne (N n : ℕ) :
    shiftedPowerSum (1 : DirichletCharacter R 1) N n =
      algebraMap ℚ R ((N.factorial : ℚ) / ((N + n).factorial : ℚ) - (n.factorial : ℚ)⁻¹) := by
  have h1 : (1 : DirichletCharacter R 1) (0 : ZMod 1) = 1 := by
    rw [Subsingleton.elim (0 : ZMod 1) 1, map_one]
  simp [shiftedPowerSum_def, h1, map_sub]

/-- Counterexample in `ℚ` at `N = 1, n = 1` showing that
`shiftedPowerSum (1 : DirichletCharacter ℚ 1) 1 1 = -1 / 2 ≠ 1 / 2 = 1! / 2!`. -/
theorem shiftedPowerSum_one_modOne_ne :
    shiftedPowerSum (1 : DirichletCharacter ℚ 1) 1 1 ≠
      ((1 : ℕ).factorial : ℚ) / ((1 + 1 : ℕ).factorial : ℚ) := by
  rw [shiftedPowerSum_one_modOne]
  norm_num

/-- Determinant formula for `hypergeomBernoulli (1 : DirichletCharacter R 1) N n` (`1 ≤ n`), with
bottom row $N! / (N + k)! - 1 / k!$. -/
theorem hypergeomBernoulli_one_modOne_eq_det (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    hypergeomBernoulli (1 : DirichletCharacter R 1) N n =
      (-1 : R) ^ n * (n.factorial : R) *
        (hypergeomGlaisherMatrix
          (fun k ↦ algebraMap ℚ R
            ((N.factorial : ℚ) / ((N + k).factorial : ℚ) - (k.factorial : ℚ)⁻¹)) N 1 n).det := by
  rw [hypergeomBernoulli_eq_det (1 : DirichletCharacter R 1) N hn]
  congr 2
  rw [hypergeomBernoulliDetMatrix_def]
  congr 1
  funext k
  exact shiftedPowerSum_one_modOne N k

/-- Counterexample in `ℚ` at `N = 1, n = 1` showing that $B_{1, 1, \mathbf{1}} = 1 / 2$ differs
from the determinant for Howard's number $B_{1, 1} = -1 / 2$ with unshifted bottom row
$N! / (N + k)!$. -/
theorem hypergeomBernoulli_one_modOne_ne_det :
    hypergeomBernoulli (1 : DirichletCharacter ℚ 1) 1 1 ≠
      (-1 : ℚ) ^ 1 * ((1 : ℕ).factorial : ℚ) *
        (hypergeomGlaisherMatrix
          (fun k ↦ ((1 : ℕ).factorial : ℚ) / ((1 + k).factorial : ℚ)) 1 1 1).det := by
  have hdet := bernoulliHypergeom_eq_det (R := ℚ) 1 (n := 1) le_rfl
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hdet
  rw [← hdet, hypergeomBernoulli_one_one_modOne, Bernoulli.bernoulliHypergeom_one_right]
  norm_num

/-- Sharpness of `1 ≤ n` in the determinant expression: for any nontrivial character `χ ≠ 1` over
an integral domain, the `0 × 0` determinant is `1 ≠ 0 = hypergeomBernoulli χ N 0`. -/
theorem hypergeomBernoulliDetMatrix_zero_det_ne_of_ne_one {f : ℕ} [NeZero f] [IsDomain R]
    {χ : DirichletCharacter R f} (hχ : χ ≠ 1) (N : ℕ) :
    (hypergeomBernoulliDetMatrix χ N 0).det ≠ hypergeomBernoulli χ N 0 := by
  rw [Matrix.det_isEmpty, hypergeomBernoulli_zero_right_of_ne_one hχ]
  exact one_ne_zero

end Section6ModOneRepairs

end Papers.arxiv_2103_16124
