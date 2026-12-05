module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabiullah Khan, Saddam Husain, "Analysis of
   Bell based Euler polynomials and thier application", arXiv:2104.09129,
   https://arxiv.org/abs/2104.09129. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.ApostolPolynomial
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2104_09129.Defs

import Mathlib.Algebra.Polynomial.Taylor
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Formal Umbral Calculus, Umbral Operators, and Sheffer/Appell Sequences

This module formalizes the general formal umbral calculus framework of Section 6 of Nabiullah Khan
and Saddam Husain, *Analysis of Bell Based Euler polynomial and their Application*
(`arXiv:2104.09129`), over arbitrary commutative $\mathbb{Q}$-algebras $R$:

* Umbral linear functionals `umbralFunctional` associated to formal power series
  $g \in R\llbracket X \rrbracket$, and the $R$-linear isomorphism
  `umbralEquiv : R⟦X⟧ ≃ₗ[R] (R[X] →ₗ[R] R)` (Eqs. (6.1)–(6.6), (6.8));
* Invertible series (`isUnit_iff_order_eq_zero`), delta series `IsDeltaSeries`
  (`isDeltaSeries_iff_order_eq_one`), and the umbral multinomial product formula
  `umbralFunctional_prod_X_pow`;
* The umbral operator algebra homomorphism `umbralOp : R⟦X⟧ →ₐ[R] Module.End R R[X]`, including
  `umbralOp_X_pow`, shift operators `umbralOp_rescale_exp`, the adjoint identity
  `umbralFunctional_mul`, polynomial expansion `polynomial_eq_sum_umbralFunctional_X_pow`, and
  higher-derivative evaluation at $0$ (Eqs. (6.7), (6.9)–(6.12));
* Sheffer sequences `IsShefferFor` and Appell sequences `IsAppellFor`, canonical construction
  `shefferEgf` / `shefferSeq`, existence, uniqueness, degree, generating-series and polynomial
  expansion theorems, generating-function equivalence, and Appell characterizations
  (Eqs. (6.13)–(6.17)).

## Main declarations

- `Papers.arxiv_2104_09129.umbralFunctional`,
  `Papers.arxiv_2104_09129.umbralEquiv`,
  `Papers.arxiv_2104_09129.umbralFunctional_rescale_exp`,
  `Papers.arxiv_2104_09129.eq_egf_umbralFunctional`: umbral linear functionals and isomorphism
- `Papers.arxiv_2104_09129.isUnit_iff_order_eq_zero`,
  `Papers.arxiv_2104_09129.IsDeltaSeries`,
  `Papers.arxiv_2104_09129.isDeltaSeries_iff_order_eq_one`,
  `Papers.arxiv_2104_09129.umbralFunctional_prod_X_pow`: order criteria, delta series, and
  umbral multinomial product formula
- `Papers.arxiv_2104_09129.umbralOpFun`,
  `Papers.arxiv_2104_09129.umbralOp`,
  `Papers.arxiv_2104_09129.umbralOp_X_pow`,
  `Papers.arxiv_2104_09129.umbralOp_rescale_exp`,
  `Papers.arxiv_2104_09129.umbralFunctional_mul`,
  `Papers.arxiv_2104_09129.polynomial_eq_sum_umbralFunctional_X_pow`,
  `Papers.arxiv_2104_09129.eval_zero_iterate_derivative`: umbral operator algebra and identities
- `Papers.arxiv_2104_09129.IsShefferFor`,
  `Papers.arxiv_2104_09129.IsAppellFor`,
  `Papers.arxiv_2104_09129.shefferEgf`,
  `Papers.arxiv_2104_09129.shefferSeq`,
  `Papers.arxiv_2104_09129.isShefferFor_shefferSeq`,
  `Papers.arxiv_2104_09129.eq_of_isShefferFor`,
  `Papers.arxiv_2104_09129.natDegree_eq_of_isShefferFor`,
  `Papers.arxiv_2104_09129.eq_subst_egf_of_isShefferFor`,
  `Papers.arxiv_2104_09129.polynomial_eq_sum_sheffer`,
  `Papers.arxiv_2104_09129.isShefferFor_iff_egf`,
  `Papers.arxiv_2104_09129.isAppellFor_eq_umbralOp_inv`,
  `Papers.arxiv_2104_09129.isAppellFor_derivative`,
  `Papers.arxiv_2104_09129.isAppellFor_iff_umbralOp_inv`: Sheffer and Appell sequence theory

## Source correspondence

- `main.tex`, Section 6 (`\label{6.1}`–`\label{6.17}`)

## Formalization notes

- Eq. (6.9) prints $t^k$ at the end of the right-hand side instead of $x^k$; formalized in
  repaired form as `polynomial_eq_sum_umbralFunctional_X_pow`.
- Eq. (6.10) writes $\sum_{k \ge 0}$ with $l$ in the summand instead of $\sum_{l \ge k}$ (and
  denotes $D^k \mathfrak{q}(x)$ as $\mathfrak{q}^k(x)$).
- The unnumbered multinomial product display preceding Eq. (6.7) separates the power series
  factors with commas instead of multiplication; formalized as `umbralFunctional_prod_X_pow`.
-/

@[expose] public section

namespace Papers.arxiv_2104_09129

open Finset
open scoped Polynomial PowerSeries

section UmbralFunctionalRing

variable {R : Type*} [CommRing R]

private lemma polynomial_linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : R[X] →ₗ[R] M} (h : ∀ n : ℕ, f (Polynomial.X ^ n) = g (Polynomial.X ^ n)) :
    f = g := by
  ext n
  simp only [LinearMap.comp_apply, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul, h]

/-- The $R$-linear umbral functional $R[X] \to R$ attached to a formal power series
$g \in R\llbracket X \rrbracket$, sending $X^n \mapsto n!\, [t^n] g(t)$. -/
noncomputable def umbralFunctional (g : R⟦X⟧) : R[X] →ₗ[R] R :=
  Polynomial.umbralEval (fun n ↦ (n.factorial : R) * PowerSeries.coeff n g)

/-- Definitional formula for `umbralFunctional`. -/
theorem umbralFunctional_def (g : R⟦X⟧) :
    umbralFunctional g =
      Polynomial.umbralEval (fun n ↦ (n.factorial : R) * PowerSeries.coeff n g) := rfl

/-- Evaluating `umbralFunctional g` on $X^n$ yields $n!\, [t^n] g(t)$. -/
@[simp]
theorem umbralFunctional_X_pow (g : R⟦X⟧) (n : ℕ) :
    umbralFunctional g (Polynomial.X ^ n) = (n.factorial : R) * PowerSeries.coeff n g :=
  Polynomial.umbralEval_X_pow _ n

/-- Evaluating `umbralFunctional g` on $c X^n$ yields $c \cdot n!\, [t^n] g(t)$. -/
@[simp]
theorem umbralFunctional_monomial (g : R⟦X⟧) (n : ℕ) (c : R) :
    umbralFunctional g (Polynomial.monomial n c) =
      c * ((n.factorial : R) * PowerSeries.coeff n g) :=
  Polynomial.umbralEval_monomial _ n c

/-- Evaluating `umbralFunctional g` on a constant polynomial $C(c)$ yields $c \cdot g(0)$. -/
@[simp]
theorem umbralFunctional_C (g : R⟦X⟧) (c : R) :
    umbralFunctional g (Polynomial.C c) = c * PowerSeries.constantCoeff g := by
  rw [umbralFunctional_def, Polynomial.umbralEval_C, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff]

/-- Evaluating `umbralFunctional g` on $1 \in R[X]$ yields $g(0)$. -/
@[simp]
theorem umbralFunctional_one (g : R⟦X⟧) :
    umbralFunctional g (1 : R[X]) = PowerSeries.constantCoeff g := by
  rw [umbralFunctional_def, Polynomial.umbralEval_one, Nat.factorial_zero, Nat.cast_one,
    one_mul, PowerSeries.coeff_zero_eq_constantCoeff]

/-- Umbral pairing of $t^k$ against $x^n$: $\langle t^k \mid x^n \rangle = n!\, \delta_{n, k}$. -/
theorem umbralFunctional_X_pow_left (k n : ℕ) :
    umbralFunctional (PowerSeries.X ^ k : R⟦X⟧) (Polynomial.X ^ n) =
      if n = k then (n.factorial : R) else 0 := by
  rw [umbralFunctional_X_pow, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]

end UmbralFunctionalRing

section UmbralFunctionalQAlg

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma factorial_mul_rat_inv_factorial (n : ℕ) :
    (n.factorial : R) * algebraMap ℚ R (1 / (n.factorial : ℚ)) = 1 := by
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_one_div_cancel hn0, map_one]

private lemma rat_inv_factorial_mul_factorial (n : ℕ) :
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.factorial : R) = 1 := by
  rw [mul_comm, factorial_mul_rat_inv_factorial]

/-- Evaluating `umbralFunctional (PowerSeries.egf c)` on $X^n$ recovers $c_n$. -/
@[simp high]
theorem umbralFunctional_egf_X_pow (c : ℕ → R) (n : ℕ) :
    umbralFunctional (PowerSeries.egf c) (Polynomial.X ^ n) = c n := by
  rw [umbralFunctional_X_pow, PowerSeries.coeff_egf, ← mul_assoc,
    factorial_mul_rat_inv_factorial, one_mul]

/-- $R$-linear isomorphism between formal power series $R\llbracket X \rrbracket$ and linear
functionals $R[X] \to_R R$ via $g \mapsto \langle g \mid \cdot \rangle$ and
$T \mapsto \sum_{k \ge 0} \langle T \mid X^k \rangle \frac{t^k}{k!}$. -/
noncomputable def umbralEquiv : R⟦X⟧ ≃ₗ[R] (R[X] →ₗ[R] R) where
  toFun := umbralFunctional
  map_add' f g := by
    ext n
    simp [mul_add]
  map_smul' r f := by
    ext n
    simp
    ring
  invFun T := PowerSeries.egf (fun k ↦ T (Polynomial.X ^ k))
  left_inv g := by
    ext n
    rw [PowerSeries.coeff_egf, umbralFunctional_X_pow, ← mul_assoc,
      rat_inv_factorial_mul_factorial, one_mul]
  right_inv T := by
    ext n
    simp only [LinearMap.comp_apply, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul,
      umbralFunctional_egf_X_pow]

/-- Forward application of `umbralEquiv` equals `umbralFunctional`. -/
@[simp]
theorem umbralEquiv_apply (g : R⟦X⟧) : umbralEquiv g = umbralFunctional g := rfl

/-- Inverse application of `umbralEquiv` sends a functional $T$ to
$\sum_{k \ge 0} T(X^k) \frac{t^k}{k!}$. -/
@[simp]
theorem umbralEquiv_symm_apply (T : R[X] →ₗ[R] R) :
    umbralEquiv.symm T = PowerSeries.egf (fun k ↦ T (Polynomial.X ^ k)) := rfl

/-- `umbralFunctional` is additive in the power series argument. -/
theorem umbralFunctional_add (f g : R⟦X⟧) :
    umbralFunctional (f + g) = umbralFunctional f + umbralFunctional g :=
  umbralEquiv.map_add f g

/-- `umbralFunctional` is $R$-homogeneous in the power series argument. -/
theorem umbralFunctional_smul (r : R) (g : R⟦X⟧) :
    umbralFunctional (r • g) = r • umbralFunctional g :=
  umbralEquiv.map_smul r g

/-- Distinct formal power series induce distinct umbral linear functionals. -/
theorem umbralFunctional_injective : Function.Injective (umbralFunctional (R := R)) :=
  umbralEquiv.injective

/-- Evaluation of the exponential functional $\langle e^{yt} \mid x^n \rangle = y^n$. -/
theorem umbralFunctional_rescale_exp_X_pow (y : R) (n : ℕ) :
    umbralFunctional (PowerSeries.rescale y (PowerSeries.exp R)) (Polynomial.X ^ n) = y ^ n := by
  rw [umbralFunctional_X_pow, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    mul_left_comm (n.factorial : R), factorial_mul_rat_inv_factorial, mul_one]

/-- Evaluation of the exponential functional on any polynomial:
$\langle e^{yt} \mid \mathfrak{q}(x) \rangle = \mathfrak{q}(y)$. -/
theorem umbralFunctional_rescale_exp (y : R) (q : R[X]) :
    umbralFunctional (PowerSeries.rescale y (PowerSeries.exp R)) q = q.eval y := by
  have h : umbralFunctional (PowerSeries.rescale y (PowerSeries.exp R)) =
      (Polynomial.aeval (R := R) y).toLinearMap := by
    refine polynomial_linearMap_ext fun n ↦ ?_
    rw [umbralFunctional_rescale_exp_X_pow, AlgHom.toLinearMap_apply, map_pow, Polynomial.aeval_X]
  simpa using LinearMap.congr_fun h q

/-- Expansion of any formal power series via its umbral pairing on monomials:
$g(t) = \sum_{k \ge 0} \langle g(t) \mid x^k \rangle \frac{t^k}{k!}$. -/
theorem eq_egf_umbralFunctional (g : R⟦X⟧) :
    g = PowerSeries.egf (fun k ↦ umbralFunctional g (Polynomial.X ^ k)) :=
  (umbralEquiv.left_inv g).symm

end UmbralFunctionalQAlg

/-! ### Order criteria, delta series, and umbral multinomial product formula -/

section OrderDeltaMultinomial

/-- Over any field $K$, a formal power series is invertible if and only if its order is zero. -/
theorem isUnit_iff_order_eq_zero {K : Type*} [Field K] (g : K⟦X⟧) :
    IsUnit g ↔ g.order = 0 := by
  refine ⟨PowerSeries.order_zero_of_isUnit, fun h ↦ ?_⟩
  have hg0 : g ≠ 0 := fun hz ↦ by simp [hz] at h
  have hc0 : PowerSeries.constantCoeff g ≠ 0 := by
    simpa [← PowerSeries.coeff_zero_eq_constantCoeff, h] using PowerSeries.coeff_order hg0
  exact PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hc0)

/-- A formal power series $g \in R\llbracket X \rrbracket$ is a *delta series* if $g(0) = 0$ and
its linear coefficient $[X^1] g$ is a unit in $R$. -/
def IsDeltaSeries {R : Type*} [CommRing R] (g : R⟦X⟧) : Prop :=
  PowerSeries.constantCoeff g = 0 ∧ IsUnit (PowerSeries.coeff 1 g)

/-- Definitional formula for `IsDeltaSeries`. -/
theorem isDeltaSeries_def {R : Type*} [CommRing R] (g : R⟦X⟧) :
    IsDeltaSeries g = (PowerSeries.constantCoeff g = 0 ∧ IsUnit (PowerSeries.coeff 1 g)) := rfl

/-- Characterization of `IsDeltaSeries`. -/
@[simp, grind =]
theorem isDeltaSeries_iff {R : Type*} [CommRing R] {g : R⟦X⟧} :
    IsDeltaSeries g ↔ PowerSeries.constantCoeff g = 0 ∧ IsUnit (PowerSeries.coeff 1 g) :=
  Iff.rfl

/-- Constant coefficient of a delta series vanishes. -/
theorem IsDeltaSeries.constantCoeff_eq_zero {R : Type*} [CommRing R] {g : R⟦X⟧}
    (hg : IsDeltaSeries g) : PowerSeries.constantCoeff g = 0 := hg.1

/-- Linear coefficient of a delta series is a unit. -/
theorem IsDeltaSeries.isUnit_coeff_one {R : Type*} [CommRing R] {g : R⟦X⟧}
    (hg : IsDeltaSeries g) : IsUnit (PowerSeries.coeff 1 g) := hg.2

/-- Any delta series is substitutable into formal power series. -/
theorem IsDeltaSeries.hasSubst {R : Type*} [CommRing R] {g : R⟦X⟧} (hg : IsDeltaSeries g) :
    PowerSeries.HasSubst g :=
  PowerSeries.HasSubst.of_constantCoeff_zero' hg.1

/-- The indeterminate $X$ is a delta series over any commutative ring $R$. -/
theorem IsDeltaSeries.X {R : Type*} [CommRing R] : IsDeltaSeries (PowerSeries.X : R⟦X⟧) :=
  ⟨PowerSeries.constantCoeff_X, by simp⟩

/-- Over any field $K$, a formal power series $g \in K\llbracket X \rrbracket$ is a delta series if
and only if its order equals $1$. -/
theorem isDeltaSeries_iff_order_eq_one {K : Type*} [Field K] (g : K⟦X⟧) :
    IsDeltaSeries g ↔ g.order = 1 := by
  rw [isDeltaSeries_iff, ← Nat.cast_one (R := ℕ∞), PowerSeries.order_eq_nat, isUnit_iff_ne_zero]
  refine ⟨fun ⟨h0, h1⟩ ↦ ⟨h1, fun i hi ↦ ?_⟩, fun ⟨h1, h0⟩ ↦ ⟨?_, h1⟩⟩
  · obtain rfl : i = 0 := by omega
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0
  · simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0 0 Nat.zero_lt_one

section Multinomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma multinomial_univ_cons {k i j : ℕ} {x : Fin k → ℕ} (hx : ∑ r : Fin k, x r = j) :
    Nat.multinomial (Finset.univ : Finset (Fin (k + 1))) (Fin.cons (α := fun _ ↦ ℕ) i x) =
      (i + j).choose i * Nat.multinomial (Finset.univ : Finset (Fin k)) x := by
  let y : Fin (k + 1) → ℕ := Fin.cons i x
  change Nat.multinomial Finset.univ y = _
  have hpos : 0 < i.factorial * ∏ r : Fin k, (x r).factorial :=
    Nat.mul_pos (Nat.factorial_pos i) (Finset.prod_pos fun r _ ↦ Nat.factorial_pos (x r))
  apply Nat.eq_of_mul_eq_mul_left hpos
  have hspec1 := Nat.multinomial_spec (Finset.univ : Finset (Fin (k + 1))) y
  have hp : (∏ r : Fin (k + 1), (y r).factorial) =
      i.factorial * ∏ r : Fin k, (x r).factorial := by
    rw [Fin.prod_univ_succ]; rfl
  have hs : (∑ r : Fin (k + 1), y r) = i + j := by
    rw [Fin.sum_univ_succ, ← hx]; rfl
  rw [hp, hs] at hspec1
  have hspec2 := Nat.multinomial_spec (Finset.univ : Finset (Fin k)) x
  rw [hx] at hspec2
  have hch : (i + j).choose i * i.factorial * j.factorial = (i + j).factorial := by
    rw [Nat.choose_symm_add]
    exact Nat.add_choose_mul_factorial_mul_factorial i j
  calc
    (i.factorial * ∏ r : Fin k, (x r).factorial) * Nat.multinomial Finset.univ y =
        (i + j).factorial := hspec1
    _ = (i + j).choose i * i.factorial * j.factorial := hch.symm
    _ = (i + j).choose i * i.factorial *
          ((∏ r : Fin k, (x r).factorial) * Nat.multinomial Finset.univ x) := by rw [hspec2]
    _ = (i.factorial * ∏ r : Fin k, (x r).factorial) *
          ((i + j).choose i * Nat.multinomial Finset.univ x) := by ring

private lemma sum_antidiagonalTuple_succ {M : Type*} [AddCommMonoid M] (k n : ℕ)
    (F : (Fin (k + 1) → ℕ) → M) :
    ∑ l ∈ Finset.Nat.antidiagonalTuple (k + 1) n, F l =
      ∑ p ∈ Finset.antidiagonal n,
        ∑ x ∈ Finset.Nat.antidiagonalTuple k p.2, F (Fin.cons p.1 x) := by
  refine (Finset.sum_bij (fun s _ ↦ Fin.cons (α := fun _ ↦ ℕ) s.1.1 s.2) ?_ ?_ ?_
      fun _ _ ↦ rfl).symm.trans
    (Finset.sum_sigma (Finset.antidiagonal n) (fun p ↦ Finset.Nat.antidiagonalTuple k p.2)
      (fun s ↦ F (Fin.cons s.1.1 s.2)))
  · rintro ⟨⟨i, j⟩, x⟩ hs
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at hs
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ, Fin.cons_zero]
    dsimp only at hs ⊢
    have htail : (∑ r : Fin k, Fin.cons (α := fun _ ↦ ℕ) i x r.succ) = ∑ r : Fin k, x r := rfl
    omega
  · rintro ⟨⟨i₁, j₁⟩, x₁⟩ hs₁ ⟨⟨i₂, j₂⟩, x₂⟩ hs₂ heq
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at hs₁ hs₂
    obtain ⟨rfl, rfl⟩ := Fin.cons_inj.mp heq
    have hj : j₁ = j₂ := hs₁.2.symm.trans hs₂.2
    subst hj; rfl
  · intro l hl
    rw [Finset.Nat.mem_antidiagonalTuple] at hl
    refine ⟨⟨(l 0, ∑ r : Fin k, l r.succ), Fin.tail l⟩, ?_, Fin.cons_self_tail l⟩
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple]
    exact ⟨by simpa [Fin.sum_univ_succ] using hl, rfl⟩

private lemma factorial_mul_coeff_prod_egf (m n : ℕ) (a : Fin m → ℕ → R) :
    (n.factorial : R) * PowerSeries.coeff n (∏ j : Fin m, PowerSeries.egf (a j)) =
      ∑ l ∈ Finset.Nat.antidiagonalTuple m n,
        (Nat.multinomial Finset.univ l : R) * ∏ j : Fin m, a j (l j) := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp [Finset.Nat.antidiagonalTuple_zero_zero]
    | succ n =>
      simp [Finset.Nat.antidiagonalTuple_zero_succ, PowerSeries.coeff_one]
  | succ m ih =>
    rw [Fin.prod_univ_succ, PowerSeries.coeff_mul, Finset.mul_sum, sum_antidiagonalTuple_succ]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases p with ⟨i, j⟩
    have hij : i + j = n := Finset.mem_antidiagonal.mp hp
    have hfac : ((i + j).factorial : ℚ) * (1 / (i.factorial : ℚ)) =
        ((i + j).choose i : ℚ) * (j.factorial : ℚ) := by
      have hch : ((i + j).choose i : ℚ) * (i.factorial : ℚ) * (j.factorial : ℚ) =
          ((i + j).factorial : ℚ) := by
        rw [Nat.choose_symm_add]
        exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)]
      linarith
    have hfacR := congrArg (algebraMap ℚ R) hfac
    simp only [map_mul, map_natCast] at hfacR
    subst hij
    calc
      ((i + j).factorial : R) *
          (PowerSeries.coeff i (PowerSeries.egf (a 0)) *
            PowerSeries.coeff j (∏ r : Fin m, PowerSeries.egf (fun k ↦ a r.succ k)))
          = (((i + j).factorial : R) * algebraMap ℚ R (1 / (i.factorial : ℚ))) *
              a 0 i *
              PowerSeries.coeff j (∏ r : Fin m, PowerSeries.egf (fun k ↦ a r.succ k)) := by
            rw [PowerSeries.coeff_egf]; ring
      _ = ((i + j).choose i : R) * a 0 i *
            ((j.factorial : R) *
              PowerSeries.coeff j (∏ r : Fin m, PowerSeries.egf (fun k ↦ a r.succ k))) := by
            rw [hfacR]; ring
      _ = ∑ x ∈ Finset.Nat.antidiagonalTuple m j,
            (Nat.multinomial Finset.univ (Fin.cons (α := fun _ ↦ ℕ) i x) : R) *
              ∏ r : Fin (m + 1), a r (Fin.cons (α := fun _ ↦ ℕ) i x r) := by
            rw [ih j (fun r ↦ a r.succ), Finset.mul_sum]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hxsum : ∑ r : Fin m, x r = j := Finset.Nat.mem_antidiagonalTuple.mp hx
            have hprod : (∏ r : Fin (m + 1), a r (Fin.cons (α := fun _ ↦ ℕ) i x r)) =
                a 0 i * ∏ r : Fin m, a r.succ (x r) := by
              rw [Fin.prod_univ_succ]; rfl
            rw [multinomial_univ_cons hxsum, hprod, Nat.cast_mul]; ring

/-- Umbral multinomial formula for a finite product of power series:
$\langle g_1 \cdots g_m \mid x^n \rangle =
\sum_{i_1 + \cdots + i_m = n} \binom{n}{i_1, \dots, i_m}
\prod_{j=1}^m \langle g_j \mid x^{i_j} \rangle$. -/
theorem umbralFunctional_prod_X_pow (m n : ℕ) (g : Fin m → R⟦X⟧) :
    umbralFunctional (∏ j : Fin m, g j) (Polynomial.X ^ n) =
      ∑ l ∈ Finset.Nat.antidiagonalTuple m n,
        (Nat.multinomial Finset.univ l : R) *
          ∏ j : Fin m, umbralFunctional (g j) (Polynomial.X ^ (l j)) := by
  have hprod : ∏ j : Fin m, g j =
      ∏ j : Fin m, PowerSeries.egf (fun k ↦ umbralFunctional (g j) (Polynomial.X ^ k)) :=
    Finset.prod_congr rfl fun j _ ↦ eq_egf_umbralFunctional (g j)
  rw [umbralFunctional_X_pow, hprod, factorial_mul_coeff_prod_egf]

end Multinomial

end OrderDeltaMultinomial

/-! ### Umbral operator algebra and derivative identities (Eqs. (6.7), (6.9)–(6.12)) -/

section UmbralOpRing

variable {R : Type*} [CommRing R]

/-- Action of a formal power series $g \in R\llbracket X \rrbracket$ as a differential operator
$\sum_{k \ge 0} [t^k] g(t) \, D^k$ on polynomials $q \in R[X]$. -/
noncomputable def umbralOpFun (g : R⟦X⟧) (q : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (q.natDegree + 1),
    (PowerSeries.coeff k g) • ((Polynomial.derivative)^[k] q)

/-- Definitional formula for `umbralOpFun`. -/
theorem umbralOpFun_def (g : R⟦X⟧) (q : R[X]) :
    umbralOpFun g q =
      ∑ k ∈ Finset.range (q.natDegree + 1),
        (PowerSeries.coeff k g) • ((Polynomial.derivative)^[k] q) := rfl

/-- Truncation invariance of `umbralOpFun` for any upper bound $N \ge \deg q$. -/
theorem umbralOpFun_eq_sum_of_le (g : R⟦X⟧) {q : R[X]} {N : ℕ} (hN : q.natDegree ≤ N) :
    ∑ k ∈ Finset.range (N + 1), (PowerSeries.coeff k g) • ((Polynomial.derivative)^[k] q) =
      umbralOpFun g q := by
  rw [umbralOpFun_def]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun k _ hk ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hk
  rw [Polynomial.iterate_derivative_eq_zero hk, smul_zero]

/-- Additivity of `umbralOpFun` in the polynomial argument. -/
theorem umbralOpFun_add (g : R⟦X⟧) (p q : R[X]) :
    umbralOpFun g (p + q) = umbralOpFun g p + umbralOpFun g q := by
  let N := max p.natDegree q.natDegree
  have hpq : (p + q).natDegree ≤ N := (Polynomial.natDegree_add_le p q).trans le_rfl
  rw [← umbralOpFun_eq_sum_of_le g hpq, ← umbralOpFun_eq_sum_of_le g (le_max_left _ _),
    ← umbralOpFun_eq_sum_of_le g (le_max_right _ _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [← pow_apply_eq_iterate, map_add, smul_add]

/-- $R$-homogeneity of `umbralOpFun` in the polynomial argument. -/
theorem umbralOpFun_smul (g : R⟦X⟧) (r : R) (q : R[X]) :
    umbralOpFun g (r • q) = r • umbralOpFun g q := by
  rw [← umbralOpFun_eq_sum_of_le g (Polynomial.natDegree_smul_le r q), umbralOpFun_def,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.iterate_derivative_smul, smul_comm]

/-- Identity law for `umbralOpFun 1`. -/
theorem umbralOpFun_one (q : R[X]) : umbralOpFun (1 : R⟦X⟧) q = q := by
  rw [umbralOpFun_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [PowerSeries.coeff_one, ite_eq_right hk]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hmem

/-- Zero law for `umbralOpFun 0`. -/
theorem umbralOpFun_zero_left (q : R[X]) : umbralOpFun (0 : R⟦X⟧) q = 0 := by
  simp [umbralOpFun_def]

/-- Additivity of `umbralOpFun` in the power series argument. -/
theorem umbralOpFun_add_left (f g : R⟦X⟧) (q : R[X]) :
    umbralOpFun (f + g) q = umbralOpFun f q + umbralOpFun g q := by
  simp only [umbralOpFun_def, map_add, add_smul, Finset.sum_add_distrib]

/-- Scalar multiplication law for `umbralOpFun (PowerSeries.C r)`. -/
theorem umbralOpFun_C (r : R) (q : R[X]) : umbralOpFun (PowerSeries.C r) q = r • q := by
  rw [umbralOpFun_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [PowerSeries.coeff_C, ite_eq_right hk]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hmem

/-- Multiplicativity of `umbralOpFun`: `umbralOpFun (f * g) q = umbralOpFun f (umbralOpFun g q)`. -/
theorem umbralOpFun_mul (f g : R⟦X⟧) (q : R[X]) :
    umbralOpFun (f * g) q = umbralOpFun f (umbralOpFun g q) := by
  let N := q.natDegree
  have hsum : umbralOpFun f (umbralOpFun g q) =
      ∑ j ∈ Finset.range (N + 1), PowerSeries.coeff j g •
        ∑ i ∈ Finset.range (N + 1),
          PowerSeries.coeff i f • ((Polynomial.derivative)^[i + j] q) := by
    rw [umbralOpFun_def]
    let L : R[X] →ₗ[R] R[X] :=
      { toFun := umbralOpFun f
        map_add' := umbralOpFun_add f
        map_smul' := umbralOpFun_smul f }
    change L (∑ j ∈ Finset.range (N + 1), PowerSeries.coeff j g •
      ((Polynomial.derivative)^[j] q)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul]
    congr 1
    dsimp [L]
    rw [← umbralOpFun_eq_sum_of_le f ((Polynomial.natDegree_iterate_derivative q j).trans
      (Nat.sub_le _ _))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Function.iterate_add_apply]
  rw [hsum]
  have hpair : (∑ j ∈ Finset.range (N + 1), PowerSeries.coeff j g •
        ∑ i ∈ Finset.range (N + 1),
          PowerSeries.coeff i f • ((Polynomial.derivative)^[i + j] q)) =
      ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)),
        (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) •
          ((Polynomial.derivative)^[p.1 + p.2] q) := by
    simp_rw [Finset.smul_sum, smul_smul, mul_comm (PowerSeries.coeff _ g)]
    rw [Finset.sum_comm, ← Finset.sum_product']
  rw [hpair]
  have hfilt : (∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)),
        (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) •
          ((Polynomial.derivative)^[p.1 + p.2] q)) =
      ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
          (fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ N),
        (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) •
          ((Polynomial.derivative)^[p.1 + p.2] q) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hp
    · rfl
    · rw [Polynomial.iterate_derivative_eq_zero (not_le.mp hp), smul_zero]
  rw [hfilt]
  have hbij : (∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
          (fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ N),
        (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) •
          ((Polynomial.derivative)^[p.1 + p.2] q)) =
      ∑ k ∈ Finset.range (N + 1), ∑ ij ∈ Finset.antidiagonal k,
        (PowerSeries.coeff ij.1 f * PowerSeries.coeff ij.2 g) •
          ((Polynomial.derivative)^[k] q) := by
    refine (Finset.sum_bij (fun s _ ↦ s.2) ?_ ?_ ?_ ?_).symm.trans
      (Finset.sum_sigma (Finset.range (N + 1)) Finset.antidiagonal (fun s ↦
        (PowerSeries.coeff s.2.1 f * PowerSeries.coeff s.2.2 g) •
          ((Polynomial.derivative)^[s.1] q)))
    · rintro ⟨k, ij⟩ hs
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hs
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨k₁, ij₁⟩ hs₁ ⟨k₂, ij₂⟩ hs₂ heq
      rw [Finset.mem_sigma, Finset.mem_antidiagonal] at hs₁ hs₂
      dsimp only at hs₁ hs₂ heq
      have hk : k₁ = k₂ := by rw [← hs₁.2, ← hs₂.2, heq]
      subst hk; rw [heq]
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      refine ⟨⟨p.1 + p.2, p⟩, ?_, rfl⟩
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
      exact ⟨Nat.lt_succ_of_le hp.2, rfl⟩
    · rintro ⟨k, ij⟩ hs
      rw [Finset.mem_sigma, Finset.mem_antidiagonal] at hs
      rw [hs.2]
  rw [hbij, umbralOpFun_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_smul, PowerSeries.coeff_mul]

/-- The $R$-algebra homomorphism $R\llbracket X \rrbracket \to_{\mathrm{Alg}} \mathrm{End}_R(R[X])$
realizing each formal power series $g$ as the differential operator $\sum_{k \ge 0} g_k D^k$. -/
noncomputable def umbralOp : R⟦X⟧ →ₐ[R] Module.End R R[X] where
  toFun g :=
    { toFun := umbralOpFun g
      map_add' := umbralOpFun_add g
      map_smul' := umbralOpFun_smul g }
  map_one' := LinearMap.ext fun q ↦ umbralOpFun_one q
  map_mul' f g := LinearMap.ext fun q ↦ umbralOpFun_mul f g q
  map_zero' := LinearMap.ext fun q ↦ umbralOpFun_zero_left q
  map_add' f g := LinearMap.ext fun q ↦ umbralOpFun_add_left f g q
  commutes' r := LinearMap.ext fun q ↦ by
    change umbralOpFun (PowerSeries.C r) q = algebraMap R (Module.End R R[X]) r q
    rw [Module.algebraMap_end_apply]
    exact umbralOpFun_C r q

/-- Evaluation of `umbralOp g` on a polynomial $q$ equals `umbralOpFun g q`. -/
@[simp]
theorem umbralOp_apply (g : R⟦X⟧) (q : R[X]) : umbralOp g q = umbralOpFun g q := rfl

/-- Action of `PowerSeries.X ^ k` via `umbralOp`:
$t^k \mathfrak{q}(x) = D^k \mathfrak{q}(x)$. -/
theorem umbralOp_X_pow (k : ℕ) (q : R[X]) :
    umbralOp (PowerSeries.X ^ k : R⟦X⟧) q = (Polynomial.derivative)^[k] q := by
  rw [umbralOp_apply, umbralOpFun_def]
  by_cases hk : k ≤ q.natDegree
  · rw [Finset.sum_eq_single k]
    · simp [PowerSeries.coeff_X_pow]
    · intro j _ hjk
      simp [PowerSeries.coeff_X_pow, ite_eq_right hjk]
    · intro hkmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hkmem
  · push Not at hk
    rw [Polynomial.iterate_derivative_eq_zero hk]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≠ k := by
      have := Finset.mem_range.mp hj
      omega
    simp [PowerSeries.coeff_X_pow, ite_eq_right hjk]

/-- Action of `PowerSeries.X` via `umbralOp` equals `Polynomial.derivative`. -/
theorem umbralOp_X (q : R[X]) :
    umbralOp (PowerSeries.X : R⟦X⟧) q = Polynomial.derivative q := by
  simpa only [pow_one, Function.iterate_one] using umbralOp_X_pow 1 q

/-- Umbral adjoint identity: $\langle f(t) g(t) \mid \mathfrak{q}(x) \rangle =
\langle f(t) \mid g(t) \mathfrak{q}(x) \rangle$. -/
theorem umbralFunctional_mul (f g : R⟦X⟧) (q : R[X]) :
    umbralFunctional (f * g) q = umbralFunctional f (umbralOp g q) := by
  have hlin : umbralFunctional (f * g) = (umbralFunctional f).comp (umbralOp g) := by
    refine polynomial_linearMap_ext fun n ↦ ?_
    rw [umbralFunctional_X_pow, LinearMap.comp_apply, umbralOp_apply,
      ← umbralOpFun_eq_sum_of_le g (Polynomial.natDegree_X_pow_le n), map_sum]
    have hrhs : (∑ k ∈ Finset.range (n + 1),
        umbralFunctional f (PowerSeries.coeff k g • ((Polynomial.derivative)^[k]
          (Polynomial.X ^ n : R[X])))) =
        (n.factorial : R) * ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff (n - k) f * PowerSeries.coeff k g := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [LinearMap.map_smul, Polynomial.iterate_derivative_X_pow_eq_smul, LinearMap.map_smul,
        umbralFunctional_X_pow, smul_eq_mul, smul_eq_mul]
      have hfac : (n.descFactorial k : R) * ((n - k).factorial : R) = (n.factorial : R) := by
        rw [← Nat.cast_mul, Nat.mul_comm, Nat.factorial_mul_descFactorial hle]
      calc
        PowerSeries.coeff k g * ((n.descFactorial k : R) *
            (((n - k).factorial : R) * PowerSeries.coeff (n - k) f))
            = ((n.descFactorial k : R) * ((n - k).factorial : R)) *
                PowerSeries.coeff (n - k) f * PowerSeries.coeff k g := by ring
        _ = (n.factorial : R) * (PowerSeries.coeff (n - k) f * PowerSeries.coeff k g) := by
            rw [hfac, mul_assoc]
    rw [hrhs, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← Finset.sum_range_reflect]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.sub_sub_self hle, mul_comm]
  exact LinearMap.congr_fun hlin q

/-- Symmetric umbral adjoint identity: $\langle f(t) g(t) \mid \mathfrak{q}(x) \rangle =
\langle g(t) \mid f(t) \mathfrak{q}(x) \rangle$. -/
theorem umbralFunctional_mul_right (f g : R⟦X⟧) (q : R[X]) :
    umbralFunctional (f * g) q = umbralFunctional g (umbralOp f q) := by
  rw [mul_comm, umbralFunctional_mul]

/-- The umbral functional attached to $1 \in R\llbracket X \rrbracket$ is evaluation at $0$. -/
theorem umbralFunctional_one_apply (q : R[X]) :
    umbralFunctional (1 : R⟦X⟧) q = q.eval 0 := by
  have hlin : umbralFunctional (1 : R⟦X⟧) = (Polynomial.aeval (R := R) 0).toLinearMap := by
    refine polynomial_linearMap_ext fun n ↦ ?_
    rw [umbralFunctional_X_pow, PowerSeries.coeff_one, AlgHom.toLinearMap_apply, map_pow,
      Polynomial.aeval_X]
    cases n with
    | zero => simp
    | succ n => simp
  simpa using LinearMap.congr_fun hlin q

/-- Umbral evaluation of the $k$-th derivative at $0$:
$(D^k \mathfrak{q})(0) = \langle t^k \mid \mathfrak{q}(x) \rangle$. -/
theorem eval_zero_iterate_derivative (k : ℕ) (q : R[X]) :
    ((Polynomial.derivative)^[k] q).eval 0 = umbralFunctional (PowerSeries.X ^ k : R⟦X⟧) q := by
  rw [← umbralFunctional_one_apply, ← umbralOp_X_pow, ← umbralFunctional_mul, one_mul]

/-- Umbral evaluation of the $k$-th derivative at $0$ via $1$:
$(D^k \mathfrak{q})(0) = \langle 1 \mid D^k \mathfrak{q}(x) \rangle$. -/
theorem eval_zero_iterate_derivative_eq_umbralFunctional_one (k : ℕ) (q : R[X]) :
    ((Polynomial.derivative)^[k] q).eval 0 =
      umbralFunctional (1 : R⟦X⟧) ((Polynomial.derivative)^[k] q) :=
  (umbralFunctional_one_apply _).symm

end UmbralOpRing

section UmbralOpQAlg

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Shift operator formula: `umbralOp (PowerSeries.rescale z (PowerSeries.exp R)) q` equals
$\mathfrak{q}(X + z)$. -/
theorem umbralOp_rescale_exp (z : R) (q : R[X]) :
    umbralOp (PowerSeries.rescale z (PowerSeries.exp R)) q =
      q.comp (Polynomial.X + Polynomial.C z) := by
  have hlin : umbralOp (PowerSeries.rescale z (PowerSeries.exp R)) = Polynomial.taylor z := by
    refine polynomial_linearMap_ext fun n ↦ ?_
    rw [umbralOp_apply, ← umbralOpFun_eq_sum_of_le _ (Polynomial.natDegree_X_pow_le n),
      Polynomial.taylor_X_pow, add_comm Polynomial.X (Polynomial.C z), add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      Polynomial.iterate_derivative_X_pow_eq_smul, smul_smul]
    have hdesc : algebraMap ℚ R (1 / (k.factorial : ℚ)) * (n.descFactorial k : R) =
        (n.choose k : R) := by
      have hnat : (n.descFactorial k : R) = (k.factorial : R) * (n.choose k : R) := by
        rw [← Nat.cast_mul, Nat.descFactorial_eq_factorial_mul_choose]
      rw [hnat, ← mul_assoc, rat_inv_factorial_mul_factorial, one_mul]
    calc
      (z ^ k * algebraMap ℚ R (1 / (k.factorial : ℚ)) * (n.descFactorial k : R)) •
          (Polynomial.X ^ (n - k) : R[X])
          = (z ^ k * (n.choose k : R)) • (Polynomial.X ^ (n - k) : R[X]) := by
            rw [mul_assoc (z ^ k), hdesc]
      _ = Polynomial.C z ^ k * Polynomial.X ^ (n - k) * (n.choose k : R[X]) := by
            rw [Polynomial.smul_eq_C_mul, ← map_pow, ← Polynomial.C_eq_natCast, map_mul]; ring
  have h := LinearMap.congr_fun hlin q
  simpa [Polynomial.taylor_apply] using h

/-- Polynomial expansion in the monomial basis via umbral pairing:
$\mathfrak{q}(x) = \sum_{k=0}^{\deg \mathfrak{q}}
\frac{\langle t^k \mid \mathfrak{q}(x) \rangle}{k!} x^k$. -/
theorem polynomial_eq_sum_umbralFunctional_X_pow (q : R[X]) :
    q = ∑ k ∈ Finset.range (q.natDegree + 1),
      (algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        umbralFunctional (PowerSeries.X ^ k : R⟦X⟧) q) • (Polynomial.X ^ k : R[X]) := by
  have hq : q = ∑ k ∈ Finset.range (q.natDegree + 1),
      q.coeff k • (Polynomial.X ^ k : R[X]) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow q]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.smul_eq_C_mul]
  conv_lhs => rw [hq]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  congr 1
  have hcoeff : umbralFunctional (PowerSeries.X ^ k : R⟦X⟧) q =
      q.coeff k * (k.factorial : R) := by
    conv_lhs => rw [hq]
    rw [map_sum, Finset.sum_eq_single k]
    · rw [LinearMap.map_smul, umbralFunctional_X_pow_left, ite_eq_left rfl, smul_eq_mul]
    · intro j _ hjk
      rw [LinearMap.map_smul, umbralFunctional_X_pow_left, ite_eq_right hjk, smul_zero]
    · intro hkmem
      exact absurd hk hkmem
  rw [hcoeff, mul_comm (q.coeff k), ← mul_assoc, rat_inv_factorial_mul_factorial, one_mul]

/-- Iterated derivative expansion of a polynomial via umbral pairing in the monomial basis. -/
theorem iterate_derivative_eq_sum_umbralFunctional_X_pow (k : ℕ) (q : R[X]) :
    (Polynomial.derivative)^[k] q =
      ∑ l ∈ Finset.range (q.natDegree + 1),
        (algebraMap ℚ R (1 / (l.factorial : ℚ)) *
          umbralFunctional (PowerSeries.X ^ l : R⟦X⟧) q *
            (l.descFactorial k : R)) • (Polynomial.X ^ (l - k) : R[X]) := by
  conv_lhs => rw [polynomial_eq_sum_umbralFunctional_X_pow q]
  rw [← pow_apply_eq_iterate, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [LinearMap.map_smul, pow_apply_eq_iterate, Polynomial.iterate_derivative_X_pow_eq_smul,
    smul_smul]

end UmbralOpQAlg

/-! ### Sheffer and Appell sequences (Eqs. (6.13)–(6.17)) -/

section ShefferDefsRing

variable {R : Type*} [CommRing R]

/-- A polynomial sequence $S : \mathbb{N} \to R[X]$ is a *Sheffer sequence* for the pair
$(h, g)$ of an invertible series $h$ and a delta series $g$ if
$\langle h(t) g(t)^k \mid S_n(x) \rangle = n!\, \delta_{n, k}$ for all $n, k \in \mathbb{N}$. -/
def IsShefferFor (S : ℕ → R[X]) (h g : R⟦X⟧) : Prop :=
  IsUnit (PowerSeries.constantCoeff h) ∧ IsDeltaSeries g ∧
    ∀ n k : ℕ, umbralFunctional (h * g ^ k) (S n) = if n = k then (n.factorial : R) else 0

/-- Definitional formula for `IsShefferFor`. -/
theorem isShefferFor_def (S : ℕ → R[X]) (h g : R⟦X⟧) :
    IsShefferFor S h g =
      (IsUnit (PowerSeries.constantCoeff h) ∧ IsDeltaSeries g ∧
        ∀ n k : ℕ, umbralFunctional (h * g ^ k) (S n) = if n = k then (n.factorial : R) else 0) :=
  rfl

/-- Characterization of `IsShefferFor`. -/
theorem isShefferFor_iff (S : ℕ → R[X]) (h g : R⟦X⟧) :
    IsShefferFor S h g ↔
      IsUnit (PowerSeries.constantCoeff h) ∧ IsDeltaSeries g ∧
        ∀ n k : ℕ, umbralFunctional (h * g ^ k) (S n) = if n = k then (n.factorial : R) else 0 :=
  Iff.rfl

/-- Constant term of the invertible series $h$ of a Sheffer sequence is a unit. -/
theorem IsShefferFor.isUnit_constantCoeff {S : ℕ → R[X]} {h g : R⟦X⟧}
    (hS : IsShefferFor S h g) : IsUnit (PowerSeries.constantCoeff h) := hS.1

/-- Second component $g$ of a Sheffer pair $(h, g)$ is a delta series. -/
theorem IsShefferFor.isDeltaSeries {S : ℕ → R[X]} {h g : R⟦X⟧}
    (hS : IsShefferFor S h g) : IsDeltaSeries g := hS.2.1

/-- Orthogonality pairing of a Sheffer sequence:
$\langle h(t) g(t)^k \mid S_n(x) \rangle = n!\, \delta_{n, k}$. -/
theorem IsShefferFor.umbralFunctional_eq {S : ℕ → R[X]} {h g : R⟦X⟧}
    (hS : IsShefferFor S h g) (n k : ℕ) :
    umbralFunctional (h * g ^ k) (S n) = if n = k then (n.factorial : R) else 0 :=
  hS.2.2 n k

/-- A polynomial sequence $S : \mathbb{N} \to R[X]$ is an *Appell sequence* for $h$ if it is a
Sheffer sequence for $(h, X)$. -/
def IsAppellFor (S : ℕ → R[X]) (h : R⟦X⟧) : Prop :=
  IsShefferFor S h PowerSeries.X

/-- Definitional formula for `IsAppellFor`. -/
theorem isAppellFor_def (S : ℕ → R[X]) (h : R⟦X⟧) :
    IsAppellFor S h = IsShefferFor S h PowerSeries.X := rfl

/-- Characterization of `IsAppellFor`. -/
theorem isAppellFor_iff (S : ℕ → R[X]) (h : R⟦X⟧) :
    IsAppellFor S h ↔ IsShefferFor S h PowerSeries.X := Iff.rfl

/-- An Appell sequence for $h$ is a Sheffer sequence for $(h, X)$. -/
theorem IsAppellFor.isShefferFor {S : ℕ → R[X]} {h : R⟦X⟧} (hS : IsAppellFor S h) :
    IsShefferFor S h PowerSeries.X := hS

/-- Constant term of $h$ for an Appell sequence is a unit. -/
theorem IsAppellFor.isUnit_constantCoeff {S : ℕ → R[X]} {h : R⟦X⟧} (hS : IsAppellFor S h) :
    IsUnit (PowerSeries.constantCoeff h) := hS.1

/-- Orthogonality pairing of an Appell sequence:
$\langle h(t) t^k \mid S_n(x) \rangle = n!\, \delta_{n, k}$. -/
theorem IsAppellFor.umbralFunctional_eq {S : ℕ → R[X]} {h : R⟦X⟧}
    (hS : IsAppellFor S h) (n k : ℕ) :
    umbralFunctional (h * PowerSeries.X ^ k) (S n) = if n = k then (n.factorial : R) else 0 :=
  hS.2.2 n k

private lemma coeff_eq_zero_of_lt_of_isDeltaSeries {h g : R⟦X⟧} (hg : IsDeltaSeries g)
    {i k : ℕ} (hik : i < k) : PowerSeries.coeff i (h * g ^ k) = 0 := by
  have hkord : (k : ℕ∞) ≤ (g ^ k).order :=
    PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hg.1
  have hord : (i : ℕ∞) < (h * g ^ k).order := by
    refine (Nat.cast_lt.mpr hik).trans_le (hkord.trans ?_)
    exact (le_add_self (a := (g ^ k).order)).trans (PowerSeries.le_order_mul h (g ^ k))
  exact PowerSeries.coeff_of_lt_order i hord

private lemma coeff_pow_self_of_constantCoeff_zero {g : R⟦X⟧}
    (hg0 : PowerSeries.constantCoeff g = 0) (k : ℕ) :
    PowerSeries.coeff k (g ^ k) = PowerSeries.coeff 1 g ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', PowerSeries.coeff_mul, Finset.sum_eq_single (1, k)]
    · rw [ih, pow_succ']
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      rcases eq_or_ne i 0 with rfl | hi0
      · simp [PowerSeries.coeff_zero_eq_constantCoeff, hg0]
      · have hjlt : j < k := by
          by_contra hj
          have hi1 : i = 1 := by omega
          have hj1 : j = k := by omega
          exact hne (Prod.ext hi1 hj1)
        have hord : (j : ℕ∞) < (g ^ k).order :=
          (Nat.cast_lt.mpr hjlt).trans_le
            (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hg0)
        rw [PowerSeries.coeff_of_lt_order j hord, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.mpr (add_comm 1 k)) hmem

private lemma coeff_mul_pow_self_of_isDeltaSeries {h g : R⟦X⟧} (hg : IsDeltaSeries g) (k : ℕ) :
    PowerSeries.coeff k (h * g ^ k) =
      PowerSeries.constantCoeff h * PowerSeries.coeff 1 g ^ k := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, k)]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, coeff_pow_self_of_constantCoeff_zero hg.1 k]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hjlt : j < k := by
      by_contra hj
      exact hne (Prod.ext (by omega) (by omega))
    have hord : (j : ℕ∞) < (g ^ k).order :=
      (Nat.cast_lt.mpr hjlt).trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hg.1)
    rw [PowerSeries.coeff_of_lt_order j hord, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) hmem

private lemma umbralFunctional_mul_pow_eq_zero_of_natDegree_lt {h g : R⟦X⟧}
    (hg : IsDeltaSeries g) {p : R[X]} {m : ℕ} (hm : p.natDegree < m) :
    umbralFunctional (h * g ^ m) p = 0 := by
  have hp : p = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • (Polynomial.X ^ i : R[X]) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.smul_eq_C_mul]
  rw [hp, map_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have him : i < m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans_lt hm
  rw [LinearMap.map_smul, umbralFunctional_X_pow, coeff_eq_zero_of_lt_of_isDeltaSeries hg him,
    mul_zero, smul_zero]

end ShefferDefsRing

section ShefferAppell

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Canonical bivariate exponential generating series of the Sheffer sequence for $(h, g)$:
$\frac{1}{h(\bar{g}(t))} e^{X \bar{g}(t)} \in R[X]\llbracket t \rrbracket$, where $\bar{g}$ is
the compositional inverse of $g$. -/
noncomputable def shefferEgf (h g : R⟦X⟧) (hg : IsDeltaSeries g) : R[X]⟦X⟧ :=
  let gbar := g.substInvOfIsUnit hg.isUnit_coeff_one
  PowerSeries.map Polynomial.C ((Ring.inverse h).subst gbar) *
    (PowerSeries.exp R[X]).subst
      (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C gbar)

/-- Definitional formula for `shefferEgf`. -/
theorem shefferEgf_def (h g : R⟦X⟧) (hg : IsDeltaSeries g) :
    shefferEgf h g hg =
      PowerSeries.map Polynomial.C
          ((Ring.inverse h).subst (g.substInvOfIsUnit hg.isUnit_coeff_one)) *
        (PowerSeries.exp R[X]).subst
          (PowerSeries.C Polynomial.X *
            PowerSeries.map Polynomial.C (g.substInvOfIsUnit hg.isUnit_coeff_one)) := rfl

/-- The canonical Sheffer polynomial sequence associated to $(h, g)$:
$S_n(X) = n!\, [t^n] \mathrm{shefferEgf}(h, g)$. -/
noncomputable def shefferSeq (h g : R⟦X⟧) (hg : IsDeltaSeries g) (n : ℕ) : R[X] :=
  (n.factorial : R[X]) * PowerSeries.coeff n (shefferEgf h g hg)

/-- Definitional formula for `shefferSeq`. -/
theorem shefferSeq_def (h g : R⟦X⟧) (hg : IsDeltaSeries g) (n : ℕ) :
    shefferSeq h g hg n = (n.factorial : R[X]) * PowerSeries.coeff n (shefferEgf h g hg) := rfl

/-- The exponential generating series of `shefferSeq h g hg` is `shefferEgf h g hg`. -/
theorem egf_shefferSeq (h g : R⟦X⟧) (hg : IsDeltaSeries g) :
    PowerSeries.egf (shefferSeq h g hg) = shefferEgf h g hg := by
  ext n
  rw [PowerSeries.coeff_egf, shefferSeq_def, ← mul_assoc,
    rat_inv_factorial_mul_factorial (R := R[X]), one_mul]

private lemma umbralFunctional_coeff_mul_exp_subst (f A gbar : R⟦X⟧)
    (hgbar : PowerSeries.constantCoeff gbar = 0) (n : ℕ) :
    umbralFunctional f
      (PowerSeries.coeff n
        (PowerSeries.map Polynomial.C A *
          (PowerSeries.exp R[X]).subst
            (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C gbar))) =
      PowerSeries.coeff n (A * f.subst gbar) := by
  let E : R[X]⟦X⟧ := PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C gbar
  have hE0 : PowerSeries.constantCoeff E = 0 := by
    simp only [E, map_mul, PowerSeries.constantCoeff_C]
    have hgc : PowerSeries.constantCoeff (PowerSeries.map Polynomial.C gbar) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hgbar, Polynomial.C_0]
    rw [hgc, mul_zero]
  rw [PowerSeries.coeff_mul, map_sum, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [PowerSeries.coeff_map, ← Polynomial.smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul]
  congr 1
  rw [PowerSeries.coeff_subst_eq_sum_range _ hE0 ij.2, map_sum,
    PowerSeries.coeff_subst_eq_sum_range f hgbar ij.2]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hEm : E ^ m =
      PowerSeries.C (Polynomial.X ^ m) * PowerSeries.map Polynomial.C (gbar ^ m) := by
    rw [mul_pow, ← map_pow (PowerSeries.C (R := R[X])), ← map_pow (PowerSeries.map Polynomial.C)]
  rw [hEm, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_exp, one_div,
    smul_eq_mul, smul_eq_mul]
  have halg : algebraMap ℚ R[X] ((m.factorial : ℚ)⁻¹) =
      Polynomial.C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) := by
    rw [IsScalarTower.algebraMap_eq ℚ R R[X], RingHom.comp_apply, Polynomial.algebraMap_apply]
    rfl
  rw [halg]
  have hterm : Polynomial.C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) *
        (Polynomial.X ^ m * Polynomial.C (PowerSeries.coeff ij.2 (gbar ^ m))) =
      (algebraMap ℚ R (1 / (m.factorial : ℚ)) * PowerSeries.coeff ij.2 (gbar ^ m)) •
        (Polynomial.X ^ m : R[X]) := by
    rw [Polynomial.smul_eq_C_mul, map_mul, one_div]; ring
  rw [hterm, LinearMap.map_smul, umbralFunctional_X_pow, smul_eq_mul]
  calc
    (algebraMap ℚ R (1 / (m.factorial : ℚ)) * PowerSeries.coeff ij.2 (gbar ^ m)) *
        ((m.factorial : R) * PowerSeries.coeff m f)
        = (algebraMap ℚ R (1 / (m.factorial : ℚ)) * (m.factorial : R)) *
            (PowerSeries.coeff m f * PowerSeries.coeff ij.2 (gbar ^ m)) := by ring
    _ = PowerSeries.coeff m f * PowerSeries.coeff ij.2 (gbar ^ m) := by
        rw [rat_inv_factorial_mul_factorial, one_mul]

private lemma eq_zero_of_forall_umbralFunctional_mul_pow_eq_zero {h g : R⟦X⟧}
    (hh : IsUnit (PowerSeries.constantCoeff h)) (hg : IsDeltaSeries g) {p : R[X]}
    (hp : ∀ k : ℕ, umbralFunctional (h * g ^ k) p = 0) : p = 0 := by
  by_contra hp0
  let k := p.natDegree
  have hsum : p = ∑ i ∈ Finset.range (k + 1), p.coeff i • (Polynomial.X ^ i : R[X]) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.smul_eq_C_mul]
  have hpk := hp k
  conv_lhs at hpk => rw [hsum]
  rw [map_sum, Finset.sum_eq_single k] at hpk
  · rw [LinearMap.map_smul, umbralFunctional_X_pow, coeff_mul_pow_self_of_isDeltaSeries hg k,
      smul_eq_mul] at hpk
    have hk_unit : IsUnit (k.factorial : R) :=
      IsUnit.of_mul_eq_one _ (factorial_mul_rat_inv_factorial k)
    have hunit : IsUnit ((k.factorial : R) *
        (PowerSeries.constantCoeff h * PowerSeries.coeff 1 g ^ k)) :=
      hk_unit.mul (hh.mul (hg.2.pow k))
    have hlead : p.coeff k = 0 := hunit.mul_left_eq_zero.mp hpk
    exact hp0 (Polynomial.leadingCoeff_eq_zero.mp hlead)
  · intro i hi hik
    have hik_lt : i < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hik
    rw [LinearMap.map_smul, umbralFunctional_X_pow,
      coeff_eq_zero_of_lt_of_isDeltaSeries hg hik_lt, mul_zero, smul_zero]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hmem

/-- Existence of Sheffer sequences: `shefferSeq h g hg` is a Sheffer sequence for $(h, g)$
whenever $h(0) \in R^\times$ and $g$ is a delta series. -/
theorem isShefferFor_shefferSeq {h g : R⟦X⟧} (hh : IsUnit (PowerSeries.constantCoeff h))
    (hg : IsDeltaSeries g) : IsShefferFor (shefferSeq h g hg) h g := by
  refine ⟨hh, hg, fun n k ↦ ?_⟩
  let gbar := g.substInvOfIsUnit hg.isUnit_coeff_one
  have hgbar0 : PowerSeries.constantCoeff gbar = 0 :=
    PowerSeries.constantCoeff_substInvOfIsUnit g hg.isUnit_coeff_one
  have hgbars : PowerSeries.HasSubst gbar :=
    PowerSeries.HasSubst.substInvOfIsUnit g hg.isUnit_coeff_one
  have hsubst_g : g.subst gbar = PowerSeries.X :=
    PowerSeries.subst_substInvOfIsUnit_right g hg.1 hg.isUnit_coeff_one
  have hu : IsUnit h := PowerSeries.isUnit_iff_constantCoeff.mpr hh
  have hinv : (Ring.inverse h).subst gbar * h.subst gbar = 1 := by
    rw [← PowerSeries.subst_mul hgbars, Ring.inverse_mul_cancel h hu, PowerSeries.subst_one]
  have hprod : (Ring.inverse h).subst gbar * (h * g ^ k).subst gbar = PowerSeries.X ^ k := by
    rw [PowerSeries.subst_mul hgbars, PowerSeries.subst_pow hgbars, hsubst_g, ← mul_assoc,
      hinv, one_mul]
  rw [shefferSeq_def, ← Polynomial.C_eq_natCast, ← Polynomial.smul_eq_C_mul, LinearMap.map_smul,
    shefferEgf_def]
  change (n.factorial : R) • umbralFunctional (h * g ^ k)
      (PowerSeries.coeff n (PowerSeries.map Polynomial.C ((Ring.inverse h).subst gbar) *
        (PowerSeries.exp R[X]).subst
          (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C gbar))) = _
  rw [umbralFunctional_coeff_mul_exp_subst (h * g ^ k) _ gbar hgbar0 n, hprod,
    smul_eq_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]

/-- Characterization of `shefferSeq` as the unique Sheffer sequence for $(h, g)$. -/
theorem eq_shefferSeq_of_isShefferFor {S : ℕ → R[X]} {h g : R⟦X⟧}
    (hS : IsShefferFor S h g) (n : ℕ) : S n = shefferSeq h g hS.isDeltaSeries n := by
  have hcan := isShefferFor_shefferSeq hS.isUnit_constantCoeff hS.isDeltaSeries
  have hdiff : S n - shefferSeq h g hS.isDeltaSeries n = 0 := by
    refine eq_zero_of_forall_umbralFunctional_mul_pow_eq_zero
      hS.isUnit_constantCoeff hS.isDeltaSeries fun k ↦ ?_
    rw [map_sub, hS.umbralFunctional_eq n k, hcan.umbralFunctional_eq n k, sub_self]
  exact sub_eq_zero.mp hdiff

/-- Uniqueness of Sheffer sequences: any two Sheffer sequences for the same pair $(h, g)$ are
equal. -/
theorem eq_of_isShefferFor {S₁ S₂ : ℕ → R[X]} {h g : R⟦X⟧}
    (h₁ : IsShefferFor S₁ h g) (h₂ : IsShefferFor S₂ h g) : S₁ = S₂ := by
  funext n
  rw [eq_shefferSeq_of_isShefferFor h₁ n, eq_shefferSeq_of_isShefferFor h₂ n]

/-- Degree upper bound for `shefferSeq h g hg n`. -/
theorem natDegree_shefferSeq_le (h g : R⟦X⟧) (hg : IsDeltaSeries g) (n : ℕ) :
    (shefferSeq h g hg n).natDegree ≤ n := by
  let gbar := g.substInvOfIsUnit hg.isUnit_coeff_one
  have hgbar0 : PowerSeries.constantCoeff gbar = 0 :=
    PowerSeries.constantCoeff_substInvOfIsUnit g hg.isUnit_coeff_one
  let E : R[X]⟦X⟧ := PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C gbar
  have hE0 : PowerSeries.constantCoeff E = 0 := by
    simp only [E, map_mul, PowerSeries.constantCoeff_C]
    have hgc : PowerSeries.constantCoeff (PowerSeries.map Polynomial.C gbar) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hgbar0, Polynomial.C_0]
    rw [hgc, mul_zero]
  rw [shefferSeq_def, shefferEgf_def]
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_natCast, zero_add, PowerSeries.coeff_mul]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun ij hij ↦ ?_
  have hij_le : ij.2 ≤ n := by
    have := Finset.mem_antidiagonal.mp hij
    omega
  rw [PowerSeries.coeff_map]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  change (PowerSeries.coeff ij.2 ((PowerSeries.exp R[X]).subst E)).natDegree ≤ n
  rw [PowerSeries.coeff_subst_eq_sum_range _ hE0 ij.2]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  have hm_le : m ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hij_le
  have hEm : E ^ m =
      PowerSeries.C (Polynomial.X ^ m) * PowerSeries.map Polynomial.C (gbar ^ m) := by
    rw [mul_pow, ← map_pow (PowerSeries.C (R := R[X])), ← map_pow (PowerSeries.map Polynomial.C)]
  rw [hEm, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, smul_eq_mul, PowerSeries.coeff_exp]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have halg : algebraMap ℚ R[X] (1 / (m.factorial : ℚ)) =
      Polynomial.C (algebraMap ℚ R (1 / (m.factorial : ℚ))) := by
    rw [IsScalarTower.algebraMap_eq ℚ R R[X], RingHom.comp_apply, Polynomial.algebraMap_apply]
    rfl
  rw [halg, Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, add_zero]
  exact (Polynomial.natDegree_X_pow_le m).trans hm_le

/-- Exact degree of a Sheffer sequence over any nontrivial commutative $\mathbb{Q}$-algebra:
$\deg S_n = n$. -/
theorem natDegree_eq_of_isShefferFor [Nontrivial R] {S : ℕ → R[X]} {h g : R⟦X⟧}
    (hS : IsShefferFor S h g) (n : ℕ) : (S n).natDegree = n := by
  refine le_antisymm ?_ ?_
  · rw [eq_shefferSeq_of_isShefferFor hS n]
    exact natDegree_shefferSeq_le h g hS.isDeltaSeries n
  · by_contra hlt
    push Not at hlt
    have hzero := umbralFunctional_mul_pow_eq_zero_of_natDegree_lt (h := h) hS.isDeltaSeries hlt
    rw [hS.umbralFunctional_eq n n, ite_eq_left rfl] at hzero
    exact (IsUnit.of_mul_eq_one _ (factorial_mul_rat_inv_factorial n)).ne_zero hzero

/-- Generating-series expansion theorem for a Sheffer sequence:
$f(t) = h(t) \sum_{k=0}^\infty \frac{\langle f(t) \mid S_k(x) \rangle}{k!} g(t)^k$. -/
theorem eq_subst_egf_of_isShefferFor {S : ℕ → R[X]} {h g : R⟦X⟧}
    (hS : IsShefferFor S h g) (f : R⟦X⟧) :
    f = h * (PowerSeries.egf (fun k ↦ umbralFunctional f (S k))).subst g := by
  let hg := hS.isDeltaSeries
  let gbar := g.substInvOfIsUnit hg.isUnit_coeff_one
  have hgbar0 : PowerSeries.constantCoeff gbar = 0 :=
    PowerSeries.constantCoeff_substInvOfIsUnit g hg.isUnit_coeff_one
  have hegf : PowerSeries.egf (fun k ↦ umbralFunctional f (S k)) =
      ((Ring.inverse h).subst gbar) * f.subst gbar := by
    ext n
    rw [PowerSeries.coeff_egf, eq_shefferSeq_of_isShefferFor hS n, shefferSeq_def,
      ← Polynomial.C_eq_natCast, ← Polynomial.smul_eq_C_mul, LinearMap.map_smul, shefferEgf_def]
    change algebraMap ℚ R (1 / (n.factorial : ℚ)) * ((n.factorial : R) •
        umbralFunctional f (PowerSeries.coeff n
          (PowerSeries.map Polynomial.C ((Ring.inverse h).subst gbar) *
            (PowerSeries.exp R[X]).subst
              (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C gbar)))) = _
    rw [umbralFunctional_coeff_mul_exp_subst f _ gbar hgbar0 n, smul_eq_mul,
      ← mul_assoc, rat_inv_factorial_mul_factorial, one_mul]
  have hgbars : PowerSeries.HasSubst gbar :=
    PowerSeries.HasSubst.substInvOfIsUnit g hg.isUnit_coeff_one
  have hgs : PowerSeries.HasSubst g := hg.hasSubst
  have hcomp : gbar.subst g = PowerSeries.X :=
    PowerSeries.subst_substInvOfIsUnit_left g hg.1 hg.isUnit_coeff_one
  have hu : IsUnit h := PowerSeries.isUnit_iff_constantCoeff.mpr hS.isUnit_constantCoeff
  rw [hegf, PowerSeries.subst_mul hgs, PowerSeries.subst_comp_subst_apply hgbars hgs,
    PowerSeries.subst_comp_subst_apply hgbars hgs, hcomp, PowerSeries.X_subst,
    PowerSeries.X_subst, ← mul_assoc, Ring.mul_inverse_cancel h hu, one_mul]

/-- Coefficient extraction from the Sheffer generating-series expansion. -/
theorem coeff_eq_sum_umbralFunctional_sheffer {S : ℕ → R[X]} {h g : R⟦X⟧}
    (hS : IsShefferFor S h g) (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n f =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (1 / (k.factorial : ℚ)) * umbralFunctional f (S k) *
          PowerSeries.coeff n (h * g ^ k) := by
  conv_lhs => rw [eq_subst_egf_of_isShefferFor hS f]
  rw [PowerSeries.coeff_mul]
  simp_rw [PowerSeries.coeff_subst_eq_sum_range _ hS.isDeltaSeries.1, PowerSeries.coeff_egf,
    smul_eq_mul]
  have hsub : ∀ j ≤ n,
      (∑ k ∈ Finset.range (j + 1),
        (algebraMap ℚ R (1 / (k.factorial : ℚ)) * umbralFunctional f (S k)) *
          PowerSeries.coeff j (g ^ k)) =
      ∑ k ∈ Finset.range (n + 1),
        (algebraMap ℚ R (1 / (k.factorial : ℚ)) * umbralFunctional f (S k)) *
          PowerSeries.coeff j (g ^ k) := fun j hj ↦ by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hj)) fun k _ hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    have hord : (j : ℕ∞) < (g ^ k).order :=
      (Nat.cast_lt.mpr hk).trans_le
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hS.isDeltaSeries.1)
    rw [PowerSeries.coeff_of_lt_order j hord, mul_zero]
  have hcongr : (∑ ij ∈ Finset.antidiagonal n,
      PowerSeries.coeff ij.1 h *
        ∑ k ∈ Finset.range (ij.2 + 1),
          (algebraMap ℚ R (1 / (k.factorial : ℚ)) * umbralFunctional f (S k)) *
            PowerSeries.coeff ij.2 (g ^ k)) =
      ∑ ij ∈ Finset.antidiagonal n,
        ∑ k ∈ Finset.range (n + 1),
          (algebraMap ℚ R (1 / (k.factorial : ℚ)) * umbralFunctional f (S k)) *
            (PowerSeries.coeff ij.1 h * PowerSeries.coeff ij.2 (g ^ k)) := by
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij_le : ij.2 ≤ n := by
      have := Finset.mem_antidiagonal.mp hij
      omega
    rw [hsub ij.2 hij_le, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcongr, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, PowerSeries.coeff_mul]

/-- Polynomial expansion in a Sheffer basis:
$\mathfrak{q}(x) = \sum_{k=0}^{\deg \mathfrak{q}}
\frac{\langle h(t) g(t)^k \mid \mathfrak{q}(x) \rangle}{k!} S_k(x)$. -/
theorem polynomial_eq_sum_sheffer {S : ℕ → R[X]} {h g : R⟦X⟧}
    (hS : IsShefferFor S h g) (q : R[X]) :
    q = ∑ k ∈ Finset.range (q.natDegree + 1),
      (algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        umbralFunctional (h * g ^ k) q) • S k := by
  let q' : R[X] := ∑ k ∈ Finset.range (q.natDegree + 1),
    (algebraMap ℚ R (1 / (k.factorial : ℚ)) * umbralFunctional (h * g ^ k) q) • S k
  suffices hdiff : q' - q = 0 from (sub_eq_zero.mp hdiff).symm
  refine eq_zero_of_forall_umbralFunctional_mul_pow_eq_zero
    hS.isUnit_constantCoeff hS.isDeltaSeries fun m ↦ ?_
  rw [map_sub, sub_eq_zero]
  dsimp only [q']
  rw [map_sum]
  by_cases hm : m ≤ q.natDegree
  · rw [Finset.sum_eq_single m]
    · rw [LinearMap.map_smul, hS.umbralFunctional_eq m m, ite_eq_left rfl, smul_eq_mul,
        mul_assoc, mul_comm (umbralFunctional (h * g ^ m) q), ← mul_assoc,
        rat_inv_factorial_mul_factorial, one_mul]
    · intro k _ hkm
      rw [LinearMap.map_smul, hS.umbralFunctional_eq k m, ite_eq_right hkm, smul_zero]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hmem
  · push Not at hm
    rw [umbralFunctional_mul_pow_eq_zero_of_natDegree_lt hS.isDeltaSeries hm]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkm : k ≠ m := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      omega
    rw [LinearMap.map_smul, hS.umbralFunctional_eq k m, ite_eq_right hkm, smul_zero]

omit [Algebra ℚ R] in
private lemma polynomial_taylor_one_coeff_pred {p : R[X]} {m : ℕ} (hm : p.natDegree = m + 1) :
    (p.taylor 1).coeff m = p.coeff m + p.coeff (m + 1) * ((m + 1 : ℕ) : R) := by
  have hp : p = ∑ i ∈ Finset.range (m + 2), Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p, hm]
  have ht : p.taylor 1 =
      ∑ i ∈ Finset.range (m + 2), Polynomial.C (p.coeff i) * (Polynomial.X + 1) ^ i := by
    change (Polynomial.taylorAlgHom 1) p = _
    conv_lhs => rw [hp, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow]
    change Polynomial.taylor 1 (Polynomial.C (p.coeff i)) *
        (Polynomial.taylor 1 Polynomial.X) ^ i = _
    rw [Polynomial.taylor_C, Polynomial.taylor_X, Polynomial.C_1]
  have hpow : ∀ i : ℕ, ((Polynomial.X + 1 : R[X]) ^ i).coeff m = (i.choose m : R) := fun i ↦ by
    rw [add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ b : ℕ,
        (Polynomial.X ^ b * (1 : R[X]) ^ (i - b) * (i.choose b : R[X])).coeff m =
          if b = m then (i.choose b : R) else 0 := fun b ↦ by
      rw [one_pow, mul_one, ← Polynomial.C_eq_natCast, mul_comm, Polynomial.coeff_C_mul_X_pow]
      simp_rw [eq_comm]
    simp_rw [hterm, Finset.sum_ite_eq']
    split_ifs with hmi
    · rfl
    · rw [Finset.mem_range, not_lt] at hmi
      rw [Nat.choose_eq_zero_of_lt hmi, Nat.cast_zero]
  rw [ht, Polynomial.finsetSum_coeff, Finset.sum_range_succ, Finset.sum_range_succ]
  have hlt : ∑ i ∈ Finset.range m,
      (Polynomial.C (p.coeff i) * (Polynomial.X + 1) ^ i).coeff m = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Polynomial.coeff_C_mul, hpow i,
      Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, mul_zero]
  rw [hlt, zero_add, Polynomial.coeff_C_mul, hpow m, Nat.choose_self, Nat.cast_one, mul_one,
    Polynomial.coeff_C_mul, hpow (m + 1), Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]

private lemma polynomial_eq_zero_of_forall_eval_eq_zero (d : ℕ) :
    ∀ p : R[X], p.natDegree ≤ d → (∀ y : R, p.eval y = 0) → p = 0 := by
  induction d with
  | zero =>
    intro p hp hpeval
    have hp0 : p.natDegree = 0 := Nat.le_zero.mp hp
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp0]
    have h0 := hpeval 0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, Polynomial.eval_C] at h0
    rw [h0, Polynomial.C_0]
  | succ d ih =>
    intro p hp hpeval
    let q := p.taylor 1 - p
    have hq_deg : q.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      rw [Polynomial.coeff_sub, sub_eq_zero]
      have hmd : p.natDegree ≤ m := hp.trans hm
      rcases eq_or_lt_of_le hmd with hmeq | hmlt
      · rw [← hmeq, Polynomial.coeff_taylor_natDegree, Polynomial.leadingCoeff]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hmlt,
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rwa [Polynomial.natDegree_taylor])]
    have hq_eval : ∀ y : R, q.eval y = 0 := fun y ↦ by
      dsimp only [q]
      rw [Polynomial.eval_sub, Polynomial.taylor_eval, hpeval (y + 1), hpeval y, sub_zero]
    have hq0 : q = 0 := ih q hq_deg hq_eval
    have htaylor : p.taylor 1 = p := sub_eq_zero.mp hq0
    by_cases hpdeg : p.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hpdeg]
      have h0 := hpeval 0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hpdeg, Polynomial.eval_C] at h0
      rw [h0, Polynomial.C_0]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hpdeg
      have hmcoeff := congrArg (fun r : R[X] ↦ r.coeff m) htaylor
      rw [polynomial_taylor_one_coeff_pred hm, add_eq_left] at hmcoeff
      have hu : IsUnit ((m + 1 : ℕ) : R) := by
        refine IsUnit.of_mul_eq_one (algebraMap ℚ R (1 / ((m + 1 : ℕ) : ℚ))) ?_
        have hm0 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_one_div_cancel hm0, map_one]
      have hlead : p.coeff (m + 1) = 0 := hu.mul_left_eq_zero.mp hmcoeff
      rw [← hm] at hlead
      exact Polynomial.leadingCoeff_eq_zero.mp hlead

/-- Polynomial-level generating-function characterization of Sheffer sequences:
`S` is a Sheffer sequence for `(h, g)` if and only if `shefferEgf h g hg = PowerSeries.egf S`. -/
theorem isShefferFor_iff_shefferEgf {S : ℕ → R[X]} {h g : R⟦X⟧}
    (hh : IsUnit (PowerSeries.constantCoeff h)) (hg : IsDeltaSeries g) :
    IsShefferFor S h g ↔ shefferEgf h g hg = PowerSeries.egf S := by
  constructor
  · intro hS
    rw [← egf_shefferSeq h g hg]
    congr 1
    funext n
    exact (eq_shefferSeq_of_isShefferFor hS n).symm
  · intro hEgf
    have hSeq : S = shefferSeq h g hg := by
      apply PowerSeries.egf_injective
      rw [← hEgf, egf_shefferSeq]
    rw [hSeq]
    exact isShefferFor_shefferSeq hh hg

private lemma powerSeries_map_subst {A B : Type*} [CommRing A] [CommRing B]
    {a : A⟦X⟧} (ha : PowerSeries.HasSubst a) {φ : A →+* B} (f : A⟦X⟧) :
    PowerSeries.map φ (f.subst a) = (PowerSeries.map φ f).subst (PowerSeries.map φ a) :=
  PowerSeries.map_subst ha f

/-- Scalar-evaluation generating-function characterization of Sheffer sequences:
`S` is a Sheffer sequence for `(h, g)` if and only if
$\frac{1}{h(\bar{g}(t))} e^{y \bar{g}(t)} = \sum_{k=0}^\infty S_k(y) \frac{t^k}{k!}$ for all
$y \in R$. -/
theorem isShefferFor_iff_egf {S : ℕ → R[X]} {h g : R⟦X⟧}
    (hh : IsUnit (PowerSeries.constantCoeff h)) (hg : IsDeltaSeries g) :
    IsShefferFor S h g ↔
      ∀ y : R,
        (Ring.inverse h).subst (g.substInvOfIsUnit hg.isUnit_coeff_one) *
            (PowerSeries.exp R).subst
              (PowerSeries.C y * g.substInvOfIsUnit hg.isUnit_coeff_one) =
          PowerSeries.egf (fun k ↦ (S k).eval y) := by
  let gbar := g.substInvOfIsUnit hg.isUnit_coeff_one
  have heval_sheffer : ∀ y : R,
      PowerSeries.map (Polynomial.evalRingHom y) (shefferEgf h g hg) =
        (Ring.inverse h).subst gbar * (PowerSeries.exp R).subst (PowerSeries.C y * gbar) := by
    intro y
    rw [shefferEgf_def, map_mul]
    congr 1
    · ext k
      rw [PowerSeries.coeff_map, PowerSeries.coeff_map, Polynomial.coe_evalRingHom,
        Polynomial.eval_C]
    · have hEs : PowerSeries.HasSubst
          (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C gbar) := by
        apply PowerSeries.HasSubst.of_constantCoeff_zero'
        rw [map_mul, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.constantCoeff_substInvOfIsUnit, Polynomial.C_0, mul_zero]
      change PowerSeries.map (Polynomial.evalRingHom y)
          ((PowerSeries.exp R[X]).subst
            (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C gbar)) = _
      rw [powerSeries_map_subst hEs, PowerSeries.map_exp]
      congr 1
      rw [map_mul, PowerSeries.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_X]
      congr 1
      ext k
      rw [PowerSeries.coeff_map, PowerSeries.coeff_map, Polynomial.coe_evalRingHom,
        Polynomial.eval_C]
  have heval_egf : ∀ (T : ℕ → R[X]) (y : R),
      PowerSeries.map (Polynomial.evalRingHom y) (PowerSeries.egf T) =
        PowerSeries.egf (fun k ↦ (T k).eval y) := fun T y ↦ by
    ext k
    rw [PowerSeries.coeff_map, PowerSeries.coeff_egf, PowerSeries.coeff_egf, map_mul,
      RingHom.map_rat_algebraMap, Polynomial.coe_evalRingHom]
  rw [isShefferFor_iff_shefferEgf hh hg]
  constructor
  · intro hEgf y
    rw [← heval_sheffer y, hEgf, heval_egf S y]
  · intro hy
    rw [← egf_shefferSeq h g hg, PowerSeries.egf_eq_iff]
    funext n
    refine sub_eq_zero.mp (polynomial_eq_zero_of_forall_eval_eq_zero
      (shefferSeq h g hg n - S n).natDegree _ le_rfl fun y ↦ ?_)
    rw [Polynomial.eval_sub, sub_eq_zero]
    have hEval : PowerSeries.egf (fun k ↦ (shefferSeq h g hg k).eval y) =
        PowerSeries.egf (fun k ↦ (S k).eval y) := by
      rw [← heval_egf (shefferSeq h g hg) y, egf_shefferSeq, heval_sheffer y, hy y]
    exact congrFun (PowerSeries.egf_injective hEval) n

/-- Appell operator representation: if $S$ is an Appell sequence for $h$, then
$S_n(x) = \frac{1}{h(t)} x^n$ for every $n \in \mathbb{N}$. -/
theorem isAppellFor_eq_umbralOp_inv {S : ℕ → R[X]} {h : R⟦X⟧}
    (hS : IsAppellFor S h) (n : ℕ) :
    S n = umbralOp (Ring.inverse h) (Polynomial.X ^ n) := by
  let T : ℕ → R[X] := fun k ↦ umbralOp (Ring.inverse h) (Polynomial.X ^ k)
  have hu : IsUnit h := PowerSeries.isUnit_iff_constantCoeff.mpr hS.isUnit_constantCoeff
  have hT : IsAppellFor T h := by
    refine ⟨hS.isUnit_constantCoeff, IsDeltaSeries.X, fun m k ↦ ?_⟩
    dsimp only [T]
    rw [← umbralFunctional_mul, mul_assoc, mul_comm (PowerSeries.X ^ k), ← mul_assoc,
      Ring.mul_inverse_cancel h hu, one_mul, umbralFunctional_X_pow_left]
  exact congrFun (eq_of_isShefferFor hS.isShefferFor hT.isShefferFor) n

/-- Appell derivative identity: if $S$ is an Appell sequence for $h$, then
$S_n'(x) = n S_{n-1}(x)$ for every $n \in \mathbb{N}$. -/
theorem isAppellFor_derivative {S : ℕ → R[X]} {h : R⟦X⟧}
    (hS : IsAppellFor S h) (n : ℕ) :
    Polynomial.derivative (S n) = (n : R[X]) * S (n - 1) := by
  cases n with
  | zero =>
    rw [isAppellFor_eq_umbralOp_inv hS 0, pow_zero, umbralOp_apply, umbralOpFun_def]
    simp
  | succ m =>
    rw [isAppellFor_eq_umbralOp_inv hS (m + 1), Nat.add_sub_cancel,
      isAppellFor_eq_umbralOp_inv hS m, ← umbralOp_X, ← mul_apply_eq_comp, ← map_mul,
      mul_comm PowerSeries.X (Ring.inverse h), map_mul, mul_apply_eq_comp, umbralOp_X,
      Polynomial.derivative_X_pow, Nat.add_sub_cancel, ← Polynomial.smul_eq_C_mul,
      LinearMap.map_smul, Polynomial.smul_eq_C_mul, Polynomial.C_eq_natCast]

/-- Characterization of Appell sequences via the inverse umbral operator:
given $h(0) \in R^\times$, $S$ is an Appell sequence for $h$ if and only if
$S_n(x) = \frac{1}{h(t)} x^n$ for all $n \in \mathbb{N}$. -/
theorem isAppellFor_iff_umbralOp_inv {S : ℕ → R[X]} {h : R⟦X⟧}
    (hh : IsUnit (PowerSeries.constantCoeff h)) :
    IsAppellFor S h ↔ ∀ n : ℕ, S n = umbralOp (Ring.inverse h) (Polynomial.X ^ n) := by
  refine ⟨isAppellFor_eq_umbralOp_inv, fun hT ↦ ?_⟩
  have hu : IsUnit h := PowerSeries.isUnit_iff_constantCoeff.mpr hh
  refine ⟨hh, IsDeltaSeries.X, fun n k ↦ ?_⟩
  rw [hT n, ← umbralFunctional_mul, mul_assoc, mul_comm (PowerSeries.X ^ k), ← mul_assoc,
    Ring.mul_inverse_cancel h hu, one_mul, umbralFunctional_X_pow_left]

/-- Scalar-evaluation generating-function characterization of Appell sequences:
given $h(0) \in R^\times$, `IsAppellFor S h` holds if and only if
$h(t)^{-1} e^{yt} = \sum_{k=0}^\infty S_k(y) \frac{t^k}{k!}$ for all $y \in R$. -/
theorem isAppellFor_iff_egf {S : ℕ → R[X]} {h : R⟦X⟧}
    (hh : IsUnit (PowerSeries.constantCoeff h)) :
    IsAppellFor S h ↔
      ∀ y : R, Ring.inverse h * PowerSeries.rescale y (PowerSeries.exp R) =
        PowerSeries.egf (fun k ↦ (S k).eval y) := by
  have hXbar : (PowerSeries.X : R⟦X⟧).substInvOfIsUnit IsDeltaSeries.X.isUnit_coeff_one =
      PowerSeries.X := by
    symm
    exact PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X PowerSeries.X
      PowerSeries.constantCoeff_X IsDeltaSeries.X.isUnit_coeff_one
      PowerSeries.HasSubst.X' (PowerSeries.X_subst PowerSeries.X)
  rw [isAppellFor_iff, isShefferFor_iff_egf hh IsDeltaSeries.X]
  simp only [hXbar, PowerSeries.X_subst]
  refine forall_congr' fun y ↦ ?_
  rw [PowerSeries.rescale_eq_subst, PowerSeries.smul_eq_C_mul]

end ShefferAppell

end Papers.arxiv_2104_09129
