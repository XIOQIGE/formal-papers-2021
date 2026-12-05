module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakir Farhi, "On the sum of the values of a
   polynomial at natural numbers which form a decreasing arithmetic progression",
   arXiv:2110.07400 (v1), https://arxiv.org/abs/2110.07400. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07400.StructureAndBasis
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi
public import PaperLib.NumberTheory.BernoulliPolynomial.GenocchiIntegrality

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.PNat.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Step $d = 2$: Euler Polynomials at Zero, Genocchi Numbers, and Dyadic Denominators

This module formalizes the detailed analysis of the step-$2$ progression subspace
$\mathscr{E}_2 \subseteq \mathbb{R}[X]$ from Bakir Farhi, *"On the sum of the values of a
polynomial at natural numbers which form a decreasing arithmetic progression"*
(`arXiv:2110.07400v1`). All results are proved under standard Lean axioms.

## Main Definitions

* `Papers.«arxiv-2110.07400».stepTwoConst`: the unique real sequence $(c_n)_{n \in \mathbb{N}}$
  such that $X^n - c_n \in \mathscr{E}_2$ for every $n \in \mathbb{N}$.
* `Papers.«arxiv-2110.07400».stepTwoConstRat`: the rational counterpart
  $\frac{G_{n+1}}{n+1} \in \mathbb{Q}$ casting to `stepTwoConst n` in $\mathbb{R}$.
* `Papers.«arxiv-2110.07400».stepTwoEulerBasis` and
  `Papers.«arxiv-2110.07400».stepTwoEulerBasisNat`: the simpler $\mathbb{R}$-basis
  $(X^k - E_k(0))_{k \ge 1}$ of $\mathscr{E}_2$.

## Main Results

* Standing Bernoulli, Euler, and Genocchi identities:
  * `Papers.«arxiv-2110.07400».bernoulliFun_add_one_sub` and
    `Papers.«arxiv-2110.07400».map_bernoulli_comp_X_add_one_sub`:
    $B_n(x + 1) - B_n(x) = n x^{n - 1}$,
  * `Papers.«arxiv-2110.07400».bernoulliFun_one_half` and
    `Papers.«arxiv-2110.07400».bernoulliFun_succ_one_half`:
    $B_n(1 / 2) = (2^{1 - n} - 1) B_n$,
  * `Papers.«arxiv-2110.07400».genocchiNumber_eq_bernoulli_and_eulerFun_zero`:
    $G_n = 2 (1 - 2^n) B_n = n E_{n - 1}(0)$ for $n \ge 1$.
* Direct-sum decomposition $\mathbb{R}[X] = \mathscr{E}_2 \oplus \mathbb{R}_0[X]$ and uniqueness of
  the sequence $(c_n)_{n \in \mathbb{N}}$ with $X^n - c_n \in \mathscr{E}_2$, together with
  $c_{2n} = 0$ for every $n \ge 1$ via both the symmetric reflection identity and odd Genocchi
  vanishing (`Papers.«arxiv-2110.07400».genocchiNumber_odd_ge_three`).
* Farhi's Euclidean-division proof of $c_n = E_n(0) = \frac{G_{n + 1}}{n + 1}$ via division of
  $\frac{2^n}{n + 1} B_{n + 1}(X)$ by $\binom{2 X}{2} = X (2 X - 1)$.
* Simpler monomial-minus-constant basis $(X^k - E_k(0))_{k \in \mathbb{N}^*}$ of $\mathscr{E}_2$.
* Dyadic-rationality of $c_n$: $c_n = a / 2^e$ with $a \in \mathbb{Z}$, $e \in \mathbb{N}$, and
  $e \le v_2(n + 1)$, as well as $\mathrm{den}(c_n) \mid 2^{v_2(n + 1)}$.
* Exact values of $c_0, c_1, \dots, c_{15}$.
-/

public section

namespace Papers.arxiv_2110_07400

open Polynomial Finset

/-! ### Standing Bernoulli, Euler, and Genocchi identities -/

/-- Forward difference identity for real Bernoulli polynomials:
$B_n(x + 1) - B_n(x) = n x^{n - 1}$ for all $n \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem bernoulliFun_add_one_sub (n : ℕ) (x : ℝ) :
    bernoulliFun n (x + 1) - bernoulliFun n x = (n : ℝ) * x ^ (n - 1) := by
  linarith [bernoulliFun_add_one n x]

/-- Polynomial forward difference identity for Bernoulli polynomials lifted to $\mathbb{R}[X]$:
$B_n(X + 1) - B_n(X) = n X^{n - 1}$ for all $n \in \mathbb{N}$. -/
theorem map_bernoulli_comp_X_add_one_sub (n : ℕ) :
    ((Polynomial.bernoulli n).map (algebraMap ℚ ℝ)).comp (X + 1) -
        (Polynomial.bernoulli n).map (algebraMap ℚ ℝ) =
      (n : ℝ[X]) * X ^ (n - 1) := by
  have hq : (Polynomial.bernoulli n).comp (X + 1) - Polynomial.bernoulli n =
      (n : ℚ[X]) * X ^ (n - 1) := by
    rw [add_comm X 1, Polynomial.bernoulli_comp_one_add_X, nsmul_eq_mul, add_sub_cancel_left]
  have hm := congrArg (Polynomial.map (algebraMap ℚ ℝ)) hq
  simpa [Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_natCast] using hm

/-- Midpoint identity for real Bernoulli polynomials:
$B_n(1 / 2) = (2^{1 - n} - 1) B_n = ((2 : \mathbb{R})^{-((n : \mathbb{Z}) - 1)} - 1) B_n$
for all $n \in \mathbb{N}$. -/
theorem bernoulliFun_one_half (n : ℕ) :
    bernoulliFun n (1 / 2) =
      ((2 : ℝ) ^ (-((n : ℤ) - 1)) - 1) * (_root_.bernoulli n : ℝ) := by
  have hdup := bernoulliFun_duplication n 0
  rw [zero_div, zero_add, bernoulliFun_eval_zero] at hdup
  have h2pow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hpow : (2 : ℝ) ^ n * (2 : ℝ) ^ (-((n : ℤ) - 1)) = 2 := by
    rw [← zpow_natCast (2 : ℝ) n, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : (n : ℤ) + -((n : ℤ) - 1) = 1 := by ring
    rw [hexp, zpow_one]
  apply mul_left_cancel₀ h2pow
  calc
    (2 : ℝ) ^ n * bernoulliFun n (1 / 2)
        = (2 - (2 : ℝ) ^ n) * (_root_.bernoulli n : ℝ) := by linarith
    _ = ((2 : ℝ) ^ n * (2 : ℝ) ^ (-((n : ℤ) - 1)) - (2 : ℝ) ^ n) *
          (_root_.bernoulli n : ℝ) := by rw [hpow]
    _ = (2 : ℝ) ^ n * (((2 : ℝ) ^ (-((n : ℤ) - 1)) - 1) * (_root_.bernoulli n : ℝ)) := by ring

/-- Successor midpoint identity for real Bernoulli polynomials in natural-power form:
$B_{n + 1}(1 / 2) = (1 / 2^n - 1) B_{n + 1}$ for all $n \in \mathbb{N}$. -/
theorem bernoulliFun_succ_one_half (n : ℕ) :
    bernoulliFun (n + 1) (1 / 2) =
      (1 / (2 : ℝ) ^ n - 1) * (_root_.bernoulli (n + 1) : ℝ) := by
  rw [bernoulliFun_one_half (n + 1)]
  have hexp : -(((n + 1 : ℕ) : ℤ) - 1) = -(n : ℤ) := by push_cast; ring
  rw [hexp, zpow_neg, zpow_natCast, one_div]

/-- Relation between Genocchi numbers, Bernoulli numbers, and Euler polynomials at the origin:
for every positive integer $n \ge 1$, $G_n = 2 (1 - 2^n) B_n$ and $G_n = n E_{n - 1}(0)$. -/
theorem genocchiNumber_eq_bernoulli_and_eulerFun_zero {n : ℕ} (hn : 1 ≤ n) :
    (genocchiNumber n : ℝ) = 2 * (1 - (2 : ℝ) ^ n) * (_root_.bernoulli n : ℝ) ∧
      (genocchiNumber n : ℝ) = (n : ℝ) * eulerFun (n - 1) 0 := by
  constructor
  · exact_mod_cast genocchiNumber_eq_mul_bernoulli n
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    simp only [Nat.add_sub_cancel]
    have h := Bernoulli.eulerFun_zero_eq_genocchiNumber_div m
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one, h, mul_div_cancel₀ _ hm1]

/-! ### Step $d = 2$ telescoping, worked polynomials $e_k$, and complement $\mathbb{R}_0[X]$ -/

/-- Explicit step-$2$ binomial polynomial: $\binom{X}{2} = \frac{1}{2} X (X - 1)$. -/
theorem binomPoly_two : binomPoly 2 = C (1 / 2 : ℝ) * X * (X - 1) := by
  apply eq_of_forall_nat_eval_eq
  intro n
  rw [eval_binomPoly]
  simp only [prod_range_succ, prod_range_zero, one_mul, Nat.cast_zero, sub_zero, Nat.cast_one,
    Nat.factorial, Nat.succ_eq_add_one, zero_add, mul_one, eval_mul, eval_sub, eval_C, eval_X,
    eval_one]
  push_cast
  ring

/-- Doubling substitution in $\binom{X}{2}$: $\binom{2 X}{2} = X (2 X - 1)$. -/
theorem binomPoly_two_comp_two_mul_X :
    (binomPoly 2).comp (2 * X) = X * (2 * X - 1) := by
  apply eq_of_forall_nat_eval_eq
  intro n
  rw [binomPoly_two]
  simp only [eval_comp, eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_ofNat]
  ring

/-- Strict tail progression sum of `binomShiftDiff 2 f` telescopes to $\binom{n}{2} f(n)$. -/
theorem shiftedProgSum_binomShiftDiff_two (f : ℝ[X]) (n : ℕ) :
    shiftedProgSum (binomShiftDiff 2 f) 2 n =
      (Nat.choose n 2 : ℝ) * f.eval (n : ℝ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases lt_or_ge n 2 with hlt | hge
    · rw [shiftedProgSum_of_lt hlt, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hge).symm⟩
      rw [shiftedProgSum_add_step (by decide : 0 < 2), progSum_eq_eval_add_shiftedProgSum,
        ih m (by omega), eval_binomShiftDiff_nat]
      ring

/-- Full progression sum of `binomShiftDiff 2 f` telescopes to $\binom{n + 2}{2} f(n + 2)$. -/
theorem progSum_binomShiftDiff_two (f : ℝ[X]) (n : ℕ) :
    progSum (binomShiftDiff 2 f) 2 n =
      (Nat.choose (n + 2) 2 : ℝ) * f.eval (((n + 2 : ℕ) : ℝ)) := by
  rw [progSum_eq_eval_add_shiftedProgSum, shiftedProgSum_binomShiftDiff_two,
    eval_binomShiftDiff_nat]
  ring

/-- Every polynomial of the form `binomShiftDiff 2 f` belongs to $\mathscr{E}_2$. -/
theorem binomShiftDiff_two_mem_progPolySubspace (f : ℝ[X]) :
    binomShiftDiff 2 f ∈ progPolySubspace 2 := by
  rw [mem_progPolySubspace_iff]
  refine ⟨(binomPoly 2).comp (X + 2) * f.comp (X + 2), fun n ↦ ?_⟩
  rw [progSum_binomShiftDiff_two]
  have hn2 : (n : ℝ) + 2 = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
  simp only [eval_mul, eval_comp, eval_add, eval_X, eval_ofNat, hn2, eval_binomPoly_nat]

/-- Explicit expansion $e_k(X) = \binom{X + 2}{2} (X + 2)^k - \binom{X}{2} X^k$. -/
@[simp, grind =]
theorem stepTwoBasisElem_apply (k : ℕ) :
    stepTwoBasisElem k =
      (binomPoly 2).comp (X + 2) * (X + 2) ^ k - binomPoly 2 * X ^ k := by
  rw [stepTwoBasisElem_def, progBasisElem_def, binomShiftDiff_def, Nat.cast_ofNat, C_ofNat,
    pow_comp, X_comp]

/-- Every $e_k$ belongs to $\mathscr{E}_2$. -/
theorem stepTwoBasisElem_mem_progPolySubspace (k : ℕ) :
    stepTwoBasisElem k ∈ progPolySubspace 2 := by
  rw [stepTwoBasisElem_def, progBasisElem_def]
  exact binomShiftDiff_two_mem_progPolySubspace (X ^ k)

/-- Progression sum of a constant polynomial at step $2$:
$S_{C(c), 2}(n) = (\lfloor n / 2 \rfloor + 1) c$. -/
theorem progSum_C_two (c : ℝ) (n : ℕ) :
    progSum (C c) 2 n = (((n / 2 : ℕ) : ℝ) + 1) * c := by
  simp [progSum_def]

/-- A constant polynomial $C(c)$ belongs to $\mathscr{E}_2$ if and only if $c = 0$. -/
@[grind =]
theorem C_mem_progPolySubspace_two_iff (c : ℝ) :
    (C c : ℝ[X]) ∈ progPolySubspace 2 ↔ c = 0 := by
  constructor
  · rw [mem_progPolySubspace_iff]
    rintro ⟨S, hS⟩
    let Seven : ℝ[X] := (C (1 / 2 : ℝ) * X + 1) * C c
    have heven : ∀ k : ℕ, S.eval ((2 * k : ℕ) : ℝ) = Seven.eval ((2 * k : ℕ) : ℝ) := by
      intro k
      rw [← hS (2 * k), progSum_C_two]
      have hd : (2 * k) / 2 = k := by omega
      rw [hd]
      simp only [Seven, eval_mul, eval_add, eval_C, eval_X, eval_one, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hinj : Function.Injective (fun k : ℕ ↦ ((2 * k : ℕ) : ℝ)) := by
      intro a b hab
      have hab' : 2 * a = 2 * b := Nat.cast_injective hab
      omega
    have hEq : S = Seven := by
      refine Polynomial.eq_of_infinite_eval_eq S Seven ?_
      refine (Set.infinite_range_of_injective hinj).mono ?_
      rintro _ ⟨k, rfl⟩
      exact heven k
    have h1 := hS 1
    rw [hEq, progSum_C_two] at h1
    have hd1 : (1 : ℕ) / 2 = 0 := by decide
    rw [hd1] at h1
    simp only [Seven, Nat.cast_zero, zero_add, one_mul, Nat.cast_one, eval_mul, eval_add,
      eval_C, eval_X, eval_one] at h1
    linarith
  · rintro rfl
    simp [(progPolySubspace 2).zero_mem]

/-! ### Euclidean division of scaled Bernoulli polynomials by $\binom{2 X}{2} = X (2 X - 1)$ -/

/-- Auxiliary polynomial $P^*_n(X) = \frac{2^n}{n + 1} B_{n + 1}(X) \in \mathbb{R}[X]$
satisfying $P^*_n(X + 1) - P^*_n(X) = (2 X)^n$. -/
private noncomputable def scaledBernoulliPoly (n : ℕ) : ℝ[X] :=
  C ((2 : ℝ) ^ n / ((n : ℝ) + 1)) * (Polynomial.bernoulli (n + 1)).map (algebraMap ℚ ℝ)

private theorem eval_scaledBernoulliPoly (n : ℕ) (x : ℝ) :
    (scaledBernoulliPoly n).eval x =
      (2 : ℝ) ^ n / ((n : ℝ) + 1) * bernoulliFun (n + 1) x := by
  simp [scaledBernoulliPoly, bernoulliFun]

private theorem scaledBernoulliPoly_comp_X_add_one_sub (n : ℕ) :
    (scaledBernoulliPoly n).comp (X + 1) - scaledBernoulliPoly n = (2 * X) ^ n := by
  apply eq_of_forall_nat_eval_eq
  intro k
  rw [eval_sub, eval_comp, eval_scaledBernoulliPoly, eval_scaledBernoulliPoly, eval_add,
    eval_X, eval_one, eval_pow, eval_mul, eval_ofNat, eval_X]
  have hdiff := bernoulliFun_add_one_sub (n + 1) (k : ℝ)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hdiff
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  calc
    (2 : ℝ) ^ n / ((n : ℝ) + 1) * bernoulliFun (n + 1) ((k : ℝ) + 1) -
        (2 : ℝ) ^ n / ((n : ℝ) + 1) * bernoulliFun (n + 1) (k : ℝ)
        = (2 : ℝ) ^ n / ((n : ℝ) + 1) *
            (bernoulliFun (n + 1) ((k : ℝ) + 1) - bernoulliFun (n + 1) (k : ℝ)) := by ring
    _ = (2 : ℝ) ^ n / ((n : ℝ) + 1) * (((n : ℝ) + 1) * (k : ℝ) ^ n) := by rw [hdiff]
    _ = (2 * (k : ℝ)) ^ n := by
        rw [mul_pow]
        field_simp [hn1]

/-- Euclidean division of $P^*_n(X) = \frac{2^n}{n + 1} B_{n + 1}(X)$ by
$\binom{2 X}{2} = X (2 X - 1)$ in $\mathbb{R}[X]$:
$\frac{2^n}{n + 1} B_{n + 1}(X) = X (2 X - 1) q(X) + a X + b$, together with the exact coefficient
evaluations $b = \frac{2^n}{n + 1} B_{n + 1}$ and
$a = \frac{2 (1 - 2^{n + 1})}{n + 1} B_{n + 1} = E_n(0) = \frac{G_{n + 1}}{n + 1}$. -/
theorem exists_bernoulli_div_binom_two_mul_X (n : ℕ) :
    ∃ (q : ℝ[X]) (a b : ℝ),
      C ((2 : ℝ) ^ n / ((n : ℝ) + 1)) *
          (Polynomial.bernoulli (n + 1)).map (algebraMap ℚ ℝ) =
        X * (2 * X - 1) * q + C a * X + C b ∧
      b = (2 : ℝ) ^ n / ((n : ℝ) + 1) * (_root_.bernoulli (n + 1) : ℝ) ∧
      a = 2 * (1 - (2 : ℝ) ^ (n + 1)) / ((n : ℝ) + 1) * (_root_.bernoulli (n + 1) : ℝ) ∧
      a = eulerFun n 0 ∧
      a = (genocchiNumber (n + 1) : ℝ) / ((n : ℝ) + 1) := by
  let g : ℝ[X] := X * (X - C (1 / 2 : ℝ))
  have hg_monic : g.Monic := by
    have hX : (X : ℝ[X]).Monic := monic_X
    have hXsub : (X - C (1 / 2 : ℝ)).Monic := monic_X_sub_C (1 / 2 : ℝ)
    exact hX.mul hXsub
  have hg_deg : g.natDegree = 2 := by
    have hX : (X : ℝ[X]).Monic := monic_X
    have hXsub : (X - C (1 / 2 : ℝ)).Monic := monic_X_sub_C (1 / 2 : ℝ)
    rw [hX.natDegree_mul hXsub, natDegree_X, natDegree_X_sub_C]
  have hg_ne_one : g ≠ 1 := by
    intro h1
    have := congrArg natDegree h1
    rw [hg_deg, natDegree_one] at this
    omega
  let q₀ : ℝ[X] := scaledBernoulliPoly n /ₘ g
  let r : ℝ[X] := scaledBernoulliPoly n %ₘ g
  have hdiv : r + g * q₀ = scaledBernoulliPoly n := modByMonic_add_div (scaledBernoulliPoly n) g
  have hr_deg : r.natDegree < 2 := by
    rw [← hg_deg]
    exact natDegree_modByMonic_lt (scaledBernoulliPoly n) hg_monic hg_ne_one
  let a : ℝ := r.coeff 1
  let b : ℝ := r.coeff 0
  have hr_eq : r = C a * X + C b := by
    ext k
    rcases k with _ | _ | k
    · simp [a, b]
    · simp [a, b]
    · have hk0 : r.coeff (k + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hk0]
  have hg_two : X * (2 * X - 1) * (C (1 / 2 : ℝ) * q₀) = g * q₀ := by
    apply eq_of_forall_nat_eval_eq
    intro k
    simp only [g, eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_ofNat]
    ring
  have hpoly : scaledBernoulliPoly n =
      X * (2 * X - 1) * (C (1 / 2 : ℝ) * q₀) + C a * X + C b := by
    rw [← hdiv, hr_eq, hg_two]
    ring
  have hb : b = (2 : ℝ) ^ n / ((n : ℝ) + 1) * (_root_.bernoulli (n + 1) : ℝ) := by
    have hev0 := congrArg (Polynomial.eval (0 : ℝ)) hpoly
    rw [eval_scaledBernoulliPoly, bernoulliFun_eval_zero] at hev0
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one, eval_ofNat,
      zero_mul, mul_zero, zero_add] at hev0
    exact hev0.symm
  have ha_half : a / 2 + b =
      (1 - (2 : ℝ) ^ n) / ((n : ℝ) + 1) * (_root_.bernoulli (n + 1) : ℝ) := by
    have hevh := congrArg (Polynomial.eval (1 / 2 : ℝ)) hpoly
    rw [eval_scaledBernoulliPoly, bernoulliFun_succ_one_half] at hevh
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one, eval_ofNat] at hevh
    have h2pow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hpow_simp :
        (2 : ℝ) ^ n / ((n : ℝ) + 1) *
            ((1 / (2 : ℝ) ^ n - 1) * (_root_.bernoulli (n + 1) : ℝ)) =
          (1 - (2 : ℝ) ^ n) / ((n : ℝ) + 1) * (_root_.bernoulli (n + 1) : ℝ) := by
      field_simp [h2pow]
    linarith [hevh, hpow_simp]
  have ha_bern :
      a = 2 * (1 - (2 : ℝ) ^ (n + 1)) / ((n : ℝ) + 1) * (_root_.bernoulli (n + 1) : ℝ) := by
    have hstep : a = 2 * ((a / 2 + b) - b) := by ring
    rw [hstep, ha_half, hb, pow_succ]
    ring
  have ha_gen : a = (genocchiNumber (n + 1) : ℝ) / ((n : ℝ) + 1) := by
    have hgen := (genocchiNumber_eq_bernoulli_and_eulerFun_zero (n := n + 1) (by omega)).1
    rw [ha_bern, hgen]
    ring
  have ha_euler : a = eulerFun n 0 := by
    rw [ha_gen, Bernoulli.eulerFun_zero_eq_genocchiNumber_div]
  exact ⟨C (1 / 2 : ℝ) * q₀, a, b, hpoly, hb, ha_bern, ha_euler, ha_gen⟩

/-- For every natural number $n$, $X^n - E_n(0)$ lies in the image of `binomShiftDiff 2`, hence
belongs to $\mathscr{E}_2$. -/
theorem exists_binomShiftDiff_two_eq_X_pow_sub_eulerFun_zero (n : ℕ) :
    ∃ f : ℝ[X], binomShiftDiff 2 f = X ^ n - C (eulerFun n 0) := by
  obtain ⟨q, a, b, hpoly, -, -, ha_euler, -⟩ := exists_bernoulli_div_binom_two_mul_X n
  refine ⟨q.comp (C (1 / 2 : ℝ) * X), ?_⟩
  apply eq_of_forall_nat_eval_eq
  intro k
  have hdiff := congrArg (Polynomial.eval ((k : ℝ) / 2)) (scaledBernoulliPoly_comp_X_add_one_sub n)
  have hpoly_eq : scaledBernoulliPoly n = (binomPoly 2).comp (2 * X) * q + C a * X + C b := by
    rwa [binomPoly_two_comp_two_mul_X]
  rw [hpoly_eq] at hdiff
  simp only [eval_sub, eval_comp, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one,
    eval_ofNat] at hdiff
  rw [eval_binomShiftDiff, eval_sub, eval_pow, eval_X, eval_C, eval_comp, eval_mul, eval_C,
    eval_X, eval_comp, eval_mul, eval_C, eval_X, ← ha_euler]
  have harg1 : 2 * ((k : ℝ) / 2 + 1) = (k : ℝ) + (2 : ℕ) := by push_cast; ring
  have harg2 : 2 * ((k : ℝ) / 2) = (k : ℝ) := by ring
  have harg3 : (1 / 2 : ℝ) * ((k : ℝ) + (2 : ℕ)) = (k : ℝ) / 2 + 1 := by push_cast; ring
  have harg4 : (1 / 2 : ℝ) * (k : ℝ) = (k : ℝ) / 2 := by ring
  rw [harg1, harg2] at hdiff
  rw [harg3, harg4]
  linarith

/-- Membership $X^n - E_n(0) \in \mathscr{E}_2$ for every natural number $n$. -/
theorem X_pow_sub_eulerFun_zero_mem_progPolySubspace_two (n : ℕ) :
    (X ^ n - C (eulerFun n 0) : ℝ[X]) ∈ progPolySubspace 2 := by
  obtain ⟨f, hf⟩ := exists_binomShiftDiff_two_eq_X_pow_sub_eulerFun_zero n
  rw [← hf]
  exact binomShiftDiff_two_mem_progPolySubspace f

/-! ### Direct-sum complement $\mathscr{E}_2 \oplus \mathbb{R}_0[X]$ and Corollary 2.4 -/

/-- Every polynomial $P \in \mathbb{R}[X]$ decomposes into an element of $\mathscr{E}_2$ plus a
constant polynomial. -/
theorem exists_mem_progPolySubspace_two_add_C (P : ℝ[X]) :
    ∃ (Q : ℝ[X]) (c : ℝ), Q ∈ progPolySubspace 2 ∧ P = Q + C c := by
  refine ⟨∑ k ∈ range (P.natDegree + 1), P.coeff k • (X ^ k - C (eulerFun k 0)),
    ∑ k ∈ range (P.natDegree + 1), P.coeff k * eulerFun k 0, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (X_pow_sub_eulerFun_zero_mem_progPolySubspace_two k)
  · conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    rw [map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [smul_sub, smul_eq_C_mul, map_mul]
    ring

/-- The constant-polynomial subspace $\mathbb{R}_0[X] = \mathrm{degreeLE}\ \mathbb{R}\ 0$ is a
direct-sum complement of $\mathscr{E}_2$ in $\mathbb{R}[X]$:
$\mathbb{R}[X] = \mathscr{E}_2 \oplus \mathbb{R}_0[X]$. -/
theorem isCompl_progPolySubspace_two_degreeLE_zero :
    IsCompl (progPolySubspace 2) (Polynomial.degreeLE ℝ 0) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro P hP
    obtain ⟨hP2, hdeg⟩ := Submodule.mem_inf.mp hP
    rw [Polynomial.mem_degreeLE] at hdeg
    have hC : P = C (P.coeff 0) := Polynomial.eq_C_of_degree_le_zero hdeg
    rw [hC] at hP2 ⊢
    have hc0 : P.coeff 0 = 0 := (C_mem_progPolySubspace_two_iff (P.coeff 0)).mp hP2
    simp [hc0]
  · rw [eq_top_iff]
    intro P _
    obtain ⟨Q, c, hQ, rfl⟩ := exists_mem_progPolySubspace_two_add_C P
    refine Submodule.add_mem_sup hQ ?_
    rw [Polynomial.mem_degreeLE]
    exact Polynomial.degree_C_le

/-- Equivalent `degreeLT ℝ 1` formulation of $\mathbb{R}[X] = \mathscr{E}_2 \oplus \mathbb{R}_0[X]$,
matching `degreeLT_pred_eq_degreeLE` at $d = 2$. -/
theorem isCompl_progPolySubspace_two_degreeLT_one :
    IsCompl (progPolySubspace 2) (Polynomial.degreeLT ℝ 1) := by
  have h := degreeLT_pred_eq_degreeLE (d := 2) (by decide)
  simpa using h.symm ▸ isCompl_progPolySubspace_two_degreeLE_zero

/-- For every $n \in \mathbb{N}$, there is a unique real constant $c \in \mathbb{R}$ such that
$X^n - c \in \mathscr{E}_2$. -/
theorem existsUnique_X_pow_sub_C_mem_progPolySubspace_two (n : ℕ) :
    ∃! c : ℝ, (X ^ n - C c : ℝ[X]) ∈ progPolySubspace 2 := by
  refine ⟨eulerFun n 0, X_pow_sub_eulerFun_zero_mem_progPolySubspace_two n, fun c hc ↦ ?_⟩
  have hdiff : C (eulerFun n 0 - c) ∈ progPolySubspace 2 := by
    have hsub := (progPolySubspace 2).sub_mem
      (X_pow_sub_eulerFun_zero_mem_progPolySubspace_two n) hc
    have heq : (X ^ n - C (eulerFun n 0) : ℝ[X]) - (X ^ n - C c) = C (c - eulerFun n 0) := by
      rw [map_sub]; ring
    rw [heq] at hsub
    have hneg := (progPolySubspace 2).neg_mem hsub
    rwa [← map_neg, neg_sub] at hneg
  have hzero := (C_mem_progPolySubspace_two_iff (eulerFun n 0 - c)).mp hdiff
  linarith

/-- Existence and uniqueness of the real sequence $(c_n)_{n \in \mathbb{N}}$: there is a unique
sequence $c : \mathbb{N} \to \mathbb{R}$ such that $(X^n - c_n) \in \mathscr{E}_2$ for all
$n \in \mathbb{N}$. -/
theorem existsUnique_seq_X_pow_sub_C_mem_progPolySubspace_two :
    ∃! c : ℕ → ℝ, ∀ n : ℕ, (X ^ n - C (c n) : ℝ[X]) ∈ progPolySubspace 2 := by
  refine ⟨fun n ↦ eulerFun n 0, X_pow_sub_eulerFun_zero_mem_progPolySubspace_two, fun c hc ↦ ?_⟩
  funext n
  exact ((existsUnique_X_pow_sub_C_mem_progPolySubspace_two n).unique
    (hc n) (X_pow_sub_eulerFun_zero_mem_progPolySubspace_two n))

/-- The unique real constant $c_n \in \mathbb{R}$ for which $X^n - c_n \in \mathscr{E}_2$,
defined via the canonical existence-uniqueness witness. -/
noncomputable def stepTwoConst (n : ℕ) : ℝ :=
  (existsUnique_X_pow_sub_C_mem_progPolySubspace_two n).choose

/-- Unapplied unfolding equation for `stepTwoConst`. -/
theorem stepTwoConst_def (n : ℕ) :
    stepTwoConst n = (existsUnique_X_pow_sub_C_mem_progPolySubspace_two n).choose := by
  rfl

/-- Defining membership property of `stepTwoConst`: $(X^n - c_n) \in \mathscr{E}_2$ for all
$n \in \mathbb{N}$. -/
theorem X_pow_sub_stepTwoConst_mem (n : ℕ) :
    (X ^ n - C (stepTwoConst n) : ℝ[X]) ∈ progPolySubspace 2 :=
  (existsUnique_X_pow_sub_C_mem_progPolySubspace_two n).choose_spec.1

/-- Uniqueness characterization of `stepTwoConst`: $(X^n - c) \in \mathscr{E}_2$ if and only if
$c = c_n$. -/
@[grind =]
theorem X_pow_sub_C_mem_progPolySubspace_two_iff (n : ℕ) (c : ℝ) :
    (X ^ n - C c : ℝ[X]) ∈ progPolySubspace 2 ↔ c = stepTwoConst n := by
  constructor
  · intro hc
    exact (existsUnique_X_pow_sub_C_mem_progPolySubspace_two n).unique hc
      (X_pow_sub_stepTwoConst_mem n)
  · rintro rfl
    exact X_pow_sub_stepTwoConst_mem n

/-- Uniqueness elimination rule: if $X^n - C(c) \in \mathscr{E}_2$, then $c = c_n$. -/
theorem eq_stepTwoConst_of_X_pow_sub_C_mem {n : ℕ} {c : ℝ}
    (hc : (X ^ n - C c : ℝ[X]) ∈ progPolySubspace 2) :
    c = stepTwoConst n :=
  (X_pow_sub_C_mem_progPolySubspace_two_iff n c).mp hc

/-- Every positive even power $X^{2 n}$ ($n \ge 1$) belongs to $\mathscr{E}_2$, proved via the
symmetric reflection identity $S_{X^{2n}, 2}(N) = \frac{1}{2} \sum_{k=0}^N (N - 2 k)^{2 n}$. -/
theorem X_pow_two_mul_mem_progPolySubspace_two {n : ℕ} (hn : 0 < n) :
    (X ^ (2 * n) : ℝ[X]) ∈ progPolySubspace 2 := by
  have hexp : ∀ N : ℕ,
      (∑ k ∈ range (N + 1), ((N : ℝ) - 2 * (k : ℝ)) ^ (2 * n)) =
        ∑ j ∈ range (2 * n + 1),
          ((2 * n).choose j : ℝ) * (-2 : ℝ) ^ j * (N : ℝ) ^ (2 * n - j) *
            ∑ k ∈ range (N + 1), (k : ℝ) ^ j := by
    intro N
    calc
      (∑ k ∈ range (N + 1), ((N : ℝ) - 2 * (k : ℝ)) ^ (2 * n))
          = ∑ k ∈ range (N + 1),
              ∑ j ∈ range (2 * n + 1),
                ((2 * n).choose j : ℝ) * (-2 * (k : ℝ)) ^ j * (N : ℝ) ^ (2 * n - j) := by
            refine sum_congr rfl fun k _ ↦ ?_
            have hsub : (N : ℝ) - 2 * (k : ℝ) = (-2 * (k : ℝ)) + (N : ℝ) := by ring
            rw [hsub, add_pow]
            refine sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j ∈ range (2 * n + 1),
            ∑ k ∈ range (N + 1),
              ((2 * n).choose j : ℝ) * (-2 : ℝ) ^ j * (N : ℝ) ^ (2 * n - j) * (k : ℝ) ^ j := by
            rw [sum_comm]
            refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
            rw [mul_pow]; ring
      _ = ∑ j ∈ range (2 * n + 1),
            ((2 * n).choose j : ℝ) * (-2 : ℝ) ^ j * (N : ℝ) ^ (2 * n - j) *
              ∑ k ∈ range (N + 1), (k : ℝ) ^ j := by
            refine sum_congr rfl fun j _ ↦ ?_
            rw [← mul_sum]
  choose S hS using fun j : ℕ ↦ exists_eval_eq_sum_range_succ (X ^ j)
  rw [mem_progPolySubspace_iff]
  refine ⟨C (1 / 2 : ℝ) * ∑ j ∈ range (2 * n + 1),
    C (((2 * n).choose j : ℝ) * (-2 : ℝ) ^ j) * X ^ (2 * n - j) * S j, fun N ↦ ?_⟩
  rw [progSum_X_pow_two_mul_two_eq_half_sum hn N, hexp N]
  simp only [eval_mul, eval_C, eval_finsetSum]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  have hj := hS j N
  simp only [eval_pow, eval_X] at hj ⊢
  rw [hj]

/-- Vanishing at positive even indices (via the symmetric reflection identity):
$c_{2 n} = 0$ for every positive integer $n$. -/
theorem stepTwoConst_two_mul {n : ℕ} (hn : 0 < n) :
    stepTwoConst (2 * n) = 0 := by
  symm
  refine eq_stepTwoConst_of_X_pow_sub_C_mem ?_
  simpa using X_pow_two_mul_mem_progPolySubspace_two hn

/-! ### Theorem 2.5: Euler-polynomial and Genocchi-number formulas for $c_n$ -/

/-- Euler-polynomial formula for $c_n$: for every natural number $n$, $c_n = E_n(0)$. -/
theorem stepTwoConst_eq_eulerFun_zero (n : ℕ) :
    stepTwoConst n = eulerFun n 0 :=
  (eq_stepTwoConst_of_X_pow_sub_C_mem
    (X_pow_sub_eulerFun_zero_mem_progPolySubspace_two n)).symm

/-- Algebra-evaluation form of the Euler-polynomial identity:
$c_n = \mathrm{aeval}_0(E_n)$ for every $n \in \mathbb{N}$. -/
theorem stepTwoConst_eq_aeval_euler_zero (n : ℕ) :
    stepTwoConst n = Polynomial.aeval (0 : ℝ) (Polynomial.euler n) := by
  rw [stepTwoConst_eq_eulerFun_zero, eulerFun_def]

/-- Genocchi-number formula for $c_n$: for every natural number $n$,
$c_n = \frac{G_{n + 1}}{n + 1}$. -/
theorem stepTwoConst_eq_genocchiNumber_div (n : ℕ) :
    stepTwoConst n = (genocchiNumber (n + 1) : ℝ) / ((n : ℝ) + 1) := by
  rw [stepTwoConst_eq_eulerFun_zero, Bernoulli.eulerFun_zero_eq_genocchiNumber_div]

/-- Integer Genocchi-number form of the formula for $c_n$: for every natural number $n$,
$c_n = \frac{G_{n + 1}}{n + 1}$ with $G_{n + 1} = \mathrm{intGenocchi}(n + 1) \in \mathbb{Z}$. -/
theorem stepTwoConst_eq_intGenocchi_div (n : ℕ) :
    stepTwoConst n = (Bernoulli.intGenocchi (n + 1) : ℝ) / ((n : ℝ) + 1) := by
  rw [stepTwoConst_eq_genocchiNumber_div, Bernoulli.cast_intGenocchi]
  rfl

/-- Explicit Bernoulli-number formula for $c_n$:
$c_n = \frac{2 (1 - 2^{n + 1})}{n + 1} B_{n + 1}$. -/
theorem stepTwoConst_eq_bernoulli (n : ℕ) :
    stepTwoConst n =
      2 * (1 - (2 : ℝ) ^ (n + 1)) / ((n : ℝ) + 1) * (_root_.bernoulli (n + 1) : ℝ) := by
  rw [stepTwoConst_eq_genocchiNumber_div]
  have hgen := (genocchiNumber_eq_bernoulli_and_eulerFun_zero (n := n + 1) (by omega)).1
  rw [hgen]
  ring

/-! ### Simpler basis $(X^k - E_k(0))_{k \in \mathbb{N}^*}$ of $\mathscr{E}_2$ -/

/-- The family of polynomials $(X^k - E_k(0))_{k \in \mathbb{N}^*}$ in $\mathscr{E}_2$, indexed by
`ℕ+`. -/
noncomputable def stepTwoEulerFamily (k : ℕ+) : progPolySubspace 2 :=
  ⟨X ^ (k : ℕ) - C (eulerFun (k : ℕ) 0),
    X_pow_sub_eulerFun_zero_mem_progPolySubspace_two (k : ℕ)⟩

/-- Unapplied unfolding equation for `stepTwoEulerFamily`. -/
theorem stepTwoEulerFamily_def (k : ℕ+) :
    stepTwoEulerFamily k =
      ⟨X ^ (k : ℕ) - C (eulerFun (k : ℕ) 0),
        X_pow_sub_eulerFun_zero_mem_progPolySubspace_two (k : ℕ)⟩ := by
  rfl

/-- Coercion to $\mathbb{R}[X]$ of `stepTwoEulerFamily k` is $X^k - E_k(0)$. -/
@[simp, grind =]
theorem coe_stepTwoEulerFamily_apply (k : ℕ+) :
    (stepTwoEulerFamily k : ℝ[X]) = X ^ (k : ℕ) - C (eulerFun (k : ℕ) 0) := by
  rfl

/-- Linear independence over $\mathbb{R}$ of the family $(X^k - E_k(0))_{k \in \mathbb{N}^*}$ in
$\mathscr{E}_2$. -/
theorem linearIndependent_stepTwoEulerFamily :
    LinearIndependent ℝ stepTwoEulerFamily := by
  rw [linearIndependent_iff']
  intro s g hg k hk
  have hgval : (∑ i ∈ s, g i • (stepTwoEulerFamily i : ℝ[X])) = 0 := by
    simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hg
  have hcoeff := congrArg (fun P : ℝ[X] ↦ P.coeff (k : ℕ)) hgval
  have hk_ne_zero : (k : ℕ) ≠ 0 := k.ne_zero
  simp only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply,
    coe_stepTwoEulerFamily_apply, coeff_sub, coeff_X_pow, coeff_C,
    hk_ne_zero, ↓reduceIte, sub_zero, smul_eq_mul, coeff_zero] at hcoeff
  have hsum :
      (∑ i ∈ s, g i * (if (k : ℕ) = (i : ℕ) then (1 : ℝ) else 0)) = g k := by
    have hcongr :
        (∑ i ∈ s, g i * (if (k : ℕ) = (i : ℕ) then (1 : ℝ) else 0)) =
          ∑ i ∈ s, if i = k then g i else 0 := by
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hik : i = k
      · subst hik; simp
      · have hne : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hik (PNat.eq h.symm)
        simp [hik, hne]
    rw [hcongr, sum_ite_eq' s k g, ite_eq_left_iff.mpr fun h ↦ (h hk).elim]
  linarith

/-- The family $(X^k - E_k(0))_{k \in \mathbb{N}^*}$ spans $\mathscr{E}_2$ over $\mathbb{R}$. -/
theorem span_stepTwoEulerFamily :
    Submodule.span ℝ (Set.range stepTwoEulerFamily) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨P, hP⟩ _
  have hsplit :
      P = C (P.coeff 0 + ∑ j ∈ range P.natDegree, P.coeff (j + 1) * eulerFun (j + 1) 0) +
            ∑ j ∈ range P.natDegree, P.coeff (j + 1) •
              (X ^ (j + 1) - C (eulerFun (j + 1) 0) : ℝ[X]) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    rw [sum_range_succ']
    simp only [pow_zero, mul_one, map_add, map_sum, smul_sub, smul_eq_C_mul, map_mul]
    rw [add_comm _ (C (P.coeff 0)), add_assoc]
    congr 1
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  have hsum_mem :
      (∑ j ∈ range P.natDegree, P.coeff (j + 1) •
          (X ^ (j + 1) - C (eulerFun (j + 1) 0) : ℝ[X])) ∈ progPolySubspace 2 :=
    Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (X_pow_sub_eulerFun_zero_mem_progPolySubspace_two (j + 1))
  have hC_mem :
      C (P.coeff 0 + ∑ j ∈ range P.natDegree, P.coeff (j + 1) * eulerFun (j + 1) 0) ∈
        progPolySubspace 2 := by
    have hsub := (progPolySubspace 2).sub_mem hP hsum_mem
    have heq :
        P - ∑ j ∈ range P.natDegree, P.coeff (j + 1) •
              (X ^ (j + 1) - C (eulerFun (j + 1) 0) : ℝ[X]) =
          C (P.coeff 0 + ∑ j ∈ range P.natDegree, P.coeff (j + 1) * eulerFun (j + 1) 0) := by
      linear_combination hsplit
    rwa [heq] at hsub
  have hc0 : P.coeff 0 + ∑ j ∈ range P.natDegree, P.coeff (j + 1) * eulerFun (j + 1) 0 = 0 :=
    (C_mem_progPolySubspace_two_iff _).mp hC_mem
  have hPeq :
      (⟨P, hP⟩ : progPolySubspace 2) =
        ∑ j ∈ range P.natDegree,
          P.coeff (j + 1) • stepTwoEulerFamily ⟨j + 1, Nat.succ_pos j⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    conv_lhs => rw [hsplit]
    rw [hc0, map_zero, zero_add]
    rfl
  rw [hPeq]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self (⟨j + 1, Nat.succ_pos j⟩ : ℕ+)))

/-- The family of polynomials $(X^k - E_k(0))_{k \in \mathbb{N}^*}$ indexed by positive integers
`ℕ+` forms a basis of the $\mathbb{R}$-vector space $\mathscr{E}_2$. -/
noncomputable def stepTwoEulerBasis : Module.Basis ℕ+ ℝ (progPolySubspace 2) :=
  Module.Basis.mk linearIndependent_stepTwoEulerFamily span_stepTwoEulerFamily.ge

/-- Unapplied unfolding equation for `stepTwoEulerBasis`. -/
theorem stepTwoEulerBasis_def :
    stepTwoEulerBasis =
      Module.Basis.mk linearIndependent_stepTwoEulerFamily span_stepTwoEulerFamily.ge := by
  rfl

/-- Coercion to $\mathbb{R}[X]$ of the $k$-th basis vector in `stepTwoEulerBasis`
($k \in \mathbb{N}^*$) is $X^k - E_k(0)$. -/
@[simp, grind =]
theorem coe_stepTwoEulerBasis_apply (k : ℕ+) :
    (stepTwoEulerBasis k : ℝ[X]) = X ^ (k : ℕ) - C (eulerFun (k : ℕ) 0) := by
  simp [stepTwoEulerBasis]

/-- Canonical equivalence `ℕ+ ≃ ℕ` sending $k \in \mathbb{N}^*$ to $k - 1 \in \mathbb{N}$ and
$n \in \mathbb{N}$ to $n + 1 \in \mathbb{N}^*$. -/
def pnatPredEquiv : ℕ+ ≃ ℕ where
  toFun k := (k : ℕ) - 1
  invFun := Nat.succPNat
  left_inv k := PNat.eq (Nat.sub_add_cancel k.pos)
  right_inv _ := rfl

/-- Unapplied unfolding equation for `pnatPredEquiv`. -/
theorem pnatPredEquiv_def :
    pnatPredEquiv =
      { toFun := fun k ↦ (k : ℕ) - 1
        invFun := Nat.succPNat
        left_inv := fun k ↦ PNat.eq (Nat.sub_add_cancel k.pos)
        right_inv := fun _ ↦ rfl } := by
  rfl

/-- Forward evaluation of `pnatPredEquiv` sends $k \in \mathbb{N}^*$ to $k - 1$. -/
@[simp, grind =]
theorem pnatPredEquiv_apply (k : ℕ+) : pnatPredEquiv k = (k : ℕ) - 1 := by
  rfl

/-- Inverse evaluation of `pnatPredEquiv` sends $n \in \mathbb{N}$ to `Nat.succPNat n`. -/
@[simp, grind =]
theorem pnatPredEquiv_symm_apply (n : ℕ) :
    pnatPredEquiv.symm n = Nat.succPNat n := by
  rfl

/-- Reindexed `ℕ`-indexed version of `stepTwoEulerBasis` sending $k \in \mathbb{N}$ to
$X^{k + 1} - E_{k + 1}(0) \in \mathscr{E}_2$. -/
noncomputable def stepTwoEulerBasisNat : Module.Basis ℕ ℝ (progPolySubspace 2) :=
  stepTwoEulerBasis.reindex pnatPredEquiv

/-- Unapplied unfolding equation for `stepTwoEulerBasisNat`. -/
theorem stepTwoEulerBasisNat_def :
    stepTwoEulerBasisNat = stepTwoEulerBasis.reindex pnatPredEquiv := by
  rfl

/-- Coercion to $\mathbb{R}[X]$ of the $k$-th basis vector in `stepTwoEulerBasisNat` is
$X^{k + 1} - E_{k + 1}(0)$. -/
@[simp, grind =]
theorem coe_stepTwoEulerBasisNat_apply (k : ℕ) :
    (stepTwoEulerBasisNat k : ℝ[X]) = X ^ (k + 1) - C (eulerFun (k + 1) 0) := by
  rw [stepTwoEulerBasisNat_def, Module.Basis.reindex_apply, pnatPredEquiv_symm_apply,
    coe_stepTwoEulerBasis_apply, Nat.succPNat_coe]

/-! ### Remarks 2.6: Odd Genocchi vanishing and dyadic denominators of $c_n$ -/

/-- Every odd-indexed Genocchi number $G_n$ with $n \ge 3$ vanishes. -/
theorem genocchiNumber_odd_ge_three {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    genocchiNumber n = 0 :=
  genocchiNumber_eq_zero_of_odd hodd (by omega)

/-- Alternative derivation of $c_{2 m} = 0$ for $m \ge 1$ directly from $c_n = G_{n + 1} / (n + 1)$
and the vanishing of odd Genocchi numbers $G_{2 m + 1} = 0$. -/
theorem stepTwoConst_two_mul_via_genocchi {m : ℕ} (hm : 1 ≤ m) :
    stepTwoConst (2 * m) = 0 := by
  rw [stepTwoConst_eq_genocchiNumber_div]
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  rw [genocchiNumber_odd_ge_three hodd (by omega), Rat.cast_zero, zero_div]

/-- Rational counterpart of `stepTwoConst`:
$c_n^{\mathbb{Q}} = \frac{G_{n + 1}}{n + 1} \in \mathbb{Q}$. -/
def stepTwoConstRat (n : ℕ) : ℚ :=
  genocchiNumber (n + 1) / (n + 1 : ℚ)

/-- Unapplied unfolding equation for `stepTwoConstRat`. -/
theorem stepTwoConstRat_def (n : ℕ) :
    stepTwoConstRat n = genocchiNumber (n + 1) / (n + 1 : ℚ) := by
  rfl

/-- `stepTwoConstRat n` agrees with `(Polynomial.euler n).eval 0` in $\mathbb{Q}$. -/
@[grind =]
theorem stepTwoConstRat_eq_eval_euler_zero (n : ℕ) :
    stepTwoConstRat n = (Polynomial.euler n).eval 0 :=
  (Polynomial.eval_euler_zero_eq_genocchiNumber_div n).symm

/-- Casting `stepTwoConstRat n` from $\mathbb{Q}$ to $\mathbb{R}$ recovers `stepTwoConst n`. -/
@[simp, grind =]
theorem cast_stepTwoConstRat (n : ℕ) :
    (stepTwoConstRat n : ℝ) = stepTwoConst n := by
  rw [stepTwoConstRat_def, stepTwoConst_eq_genocchiNumber_div]
  push_cast
  rfl

/-- Explicit rational Bernoulli-number formula for `stepTwoConstRat`:
$c_n^{\mathbb{Q}} = \frac{2 (1 - 2^{n + 1})}{n + 1} B_{n + 1}$. -/
theorem stepTwoConstRat_eq_bernoulli (n : ℕ) :
    stepTwoConstRat n =
      2 * (1 - (2 : ℚ) ^ (n + 1)) / ((n : ℚ) + 1) * _root_.bernoulli (n + 1) := by
  rw [stepTwoConstRat_def, genocchiNumber_eq_mul_bernoulli]
  ring

/-- Vanishing of `stepTwoConstRat` at positive even indices: $c_{2 m}^{\mathbb{Q}} = 0$ for
$m \ge 1$. -/
theorem stepTwoConstRat_two_mul {m : ℕ} (hm : 1 ≤ m) :
    stepTwoConstRat (2 * m) = 0 := by
  rw [stepTwoConstRat_def, genocchiNumber_odd_ge_three ⟨m, rfl⟩ (by omega), zero_div]

/-- The reduced denominator of $c_n^{\mathbb{Q}}$ divides $2^{v_2(n + 1)}$. -/
theorem den_stepTwoConstRat_dvd_two_pow (n : ℕ) :
    (stepTwoConstRat n).den ∣ 2 ^ (n + 1).factorization 2 := by
  rw [stepTwoConstRat_def]
  exact Bernoulli.den_genocchiNumber_div_dvd_two_pow n

/-- Dyadic rationality of $c_n^{\mathbb{Q}}$: for every $n \in \mathbb{N}$, there exist
$a \in \mathbb{Z}$ and $e \in \mathbb{N}$ with $e \le v_2(n + 1)$ such that
$c_n^{\mathbb{Q}} = a / 2^e$. -/
theorem exists_dyadic_stepTwoConstRat (n : ℕ) :
    ∃ (a : ℤ) (e : ℕ),
      e ≤ (n + 1).factorization 2 ∧ stepTwoConstRat n = (a : ℚ) / (2 : ℚ) ^ e := by
  rw [stepTwoConstRat_def]
  exact Bernoulli.exists_dyadic_genocchiNumber_div n

/-- Dyadic rationality of $c_n$: for every $n \in \mathbb{N}$, there exist $a \in \mathbb{Z}$ and
$e \in \mathbb{N}$ with $e \le v_2(n + 1)$ such that $c_n = a / 2^e$. -/
theorem exists_dyadic_stepTwoConst (n : ℕ) :
    ∃ (a : ℤ) (e : ℕ),
      e ≤ (n + 1).factorization 2 ∧ stepTwoConst n = (a : ℝ) / (2 : ℝ) ^ e := by
  obtain ⟨a, e, he, hq⟩ := exists_dyadic_stepTwoConstRat n
  refine ⟨a, e, he, ?_⟩
  rw [← cast_stepTwoConstRat, hq]
  push_cast
  rfl

/-! ### Table of exact values of $c_0, c_1, \dots, c_{15}$ -/

private lemma bernoulli_three_priv : _root_.bernoulli 3 = 0 :=
  bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by decide)

private lemma bernoulli_four_priv : _root_.bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]

private lemma bernoulli_five_priv : _root_.bernoulli 5 = 0 :=
  bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by decide)

private lemma bernoulli_six_priv : _root_.bernoulli 6 = 1 / 42 := by
  have h := _root_.sum_bernoulli 7
  have hc : Nat.choose 7 0 = 1 ∧ Nat.choose 7 1 = 7 ∧ Nat.choose 7 2 = 21 ∧
      Nat.choose 7 4 = 35 ∧ Nat.choose 7 6 = 7 := by decide
  simp only [sum_range_succ, sum_range_zero, zero_add, _root_.bernoulli_zero, _root_.bernoulli_one,
    bernoulli_two, bernoulli_three_priv, bernoulli_four_priv, bernoulli_five_priv,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2] at h
  norm_num at h
  linarith

private lemma bernoulli_seven_priv : _root_.bernoulli 7 = 0 :=
  bernoulli_eq_zero_of_odd ⟨3, rfl⟩ (by decide)

private lemma bernoulli_eight_priv : _root_.bernoulli 8 = -1 / 30 := by
  have h := _root_.sum_bernoulli 9
  have hc : Nat.choose 9 0 = 1 ∧ Nat.choose 9 1 = 9 ∧ Nat.choose 9 2 = 36 ∧
      Nat.choose 9 4 = 126 ∧ Nat.choose 9 6 = 84 ∧ Nat.choose 9 8 = 9 := by decide
  simp only [sum_range_succ, sum_range_zero, zero_add, _root_.bernoulli_zero, _root_.bernoulli_one,
    bernoulli_two, bernoulli_three_priv, bernoulli_four_priv, bernoulli_five_priv,
    bernoulli_six_priv, bernoulli_seven_priv,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2] at h
  norm_num at h
  linarith

private lemma bernoulli_nine_priv : _root_.bernoulli 9 = 0 :=
  bernoulli_eq_zero_of_odd ⟨4, rfl⟩ (by decide)

private lemma bernoulli_ten_priv : _root_.bernoulli 10 = 5 / 66 := by
  have h := _root_.sum_bernoulli 11
  have hc : Nat.choose 11 0 = 1 ∧ Nat.choose 11 1 = 11 ∧ Nat.choose 11 2 = 55 ∧
      Nat.choose 11 4 = 330 ∧ Nat.choose 11 6 = 462 ∧ Nat.choose 11 8 = 165 ∧
      Nat.choose 11 10 = 11 := by decide
  simp only [sum_range_succ, sum_range_zero, zero_add, _root_.bernoulli_zero, _root_.bernoulli_one,
    bernoulli_two, bernoulli_three_priv, bernoulli_four_priv, bernoulli_five_priv,
    bernoulli_six_priv, bernoulli_seven_priv, bernoulli_eight_priv, bernoulli_nine_priv,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2] at h
  norm_num at h
  linarith

private lemma bernoulli_eleven_priv : _root_.bernoulli 11 = 0 :=
  bernoulli_eq_zero_of_odd ⟨5, rfl⟩ (by decide)

private lemma bernoulli_twelve_priv : _root_.bernoulli 12 = -691 / 2730 := by
  have h := _root_.sum_bernoulli 13
  have hc : Nat.choose 13 0 = 1 ∧ Nat.choose 13 1 = 13 ∧ Nat.choose 13 2 = 78 ∧
      Nat.choose 13 4 = 715 ∧ Nat.choose 13 6 = 1716 ∧ Nat.choose 13 8 = 1287 ∧
      Nat.choose 13 10 = 286 ∧ Nat.choose 13 12 = 13 := by decide
  simp only [sum_range_succ, sum_range_zero, zero_add, _root_.bernoulli_zero, _root_.bernoulli_one,
    bernoulli_two, bernoulli_three_priv, bernoulli_four_priv, bernoulli_five_priv,
    bernoulli_six_priv, bernoulli_seven_priv, bernoulli_eight_priv, bernoulli_nine_priv,
    bernoulli_ten_priv, bernoulli_eleven_priv, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
    hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2] at h
  norm_num at h
  linarith

private lemma bernoulli_thirteen_priv : _root_.bernoulli 13 = 0 :=
  bernoulli_eq_zero_of_odd ⟨6, rfl⟩ (by decide)

private lemma bernoulli_fourteen_priv : _root_.bernoulli 14 = 7 / 6 := by
  have h := _root_.sum_bernoulli 15
  have hc : Nat.choose 15 0 = 1 ∧ Nat.choose 15 1 = 15 ∧ Nat.choose 15 2 = 105 ∧
      Nat.choose 15 4 = 1365 ∧ Nat.choose 15 6 = 5005 ∧ Nat.choose 15 8 = 6435 ∧
      Nat.choose 15 10 = 3003 ∧ Nat.choose 15 12 = 455 ∧ Nat.choose 15 14 = 15 := by decide
  simp only [sum_range_succ, sum_range_zero, zero_add, _root_.bernoulli_zero, _root_.bernoulli_one,
    bernoulli_two, bernoulli_three_priv, bernoulli_four_priv, bernoulli_five_priv,
    bernoulli_six_priv, bernoulli_seven_priv, bernoulli_eight_priv, bernoulli_nine_priv,
    bernoulli_ten_priv, bernoulli_eleven_priv, bernoulli_twelve_priv, bernoulli_thirteen_priv,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2] at h
  norm_num at h
  linarith

private lemma bernoulli_fifteen_priv : _root_.bernoulli 15 = 0 :=
  bernoulli_eq_zero_of_odd ⟨7, rfl⟩ (by decide)

private lemma bernoulli_sixteen_priv : _root_.bernoulli 16 = -3617 / 510 := by
  have h := _root_.sum_bernoulli 17
  have hc : Nat.choose 17 0 = 1 ∧ Nat.choose 17 1 = 17 ∧ Nat.choose 17 2 = 136 ∧
      Nat.choose 17 4 = 2380 ∧ Nat.choose 17 6 = 12376 ∧ Nat.choose 17 8 = 24310 ∧
      Nat.choose 17 10 = 19448 ∧ Nat.choose 17 12 = 6188 ∧ Nat.choose 17 14 = 680 ∧
      Nat.choose 17 16 = 17 := by decide
  simp only [sum_range_succ, sum_range_zero, zero_add, _root_.bernoulli_zero, _root_.bernoulli_one,
    bernoulli_two, bernoulli_three_priv, bernoulli_four_priv, bernoulli_five_priv,
    bernoulli_six_priv, bernoulli_seven_priv, bernoulli_eight_priv, bernoulli_nine_priv,
    bernoulli_ten_priv, bernoulli_eleven_priv, bernoulli_twelve_priv, bernoulli_thirteen_priv,
    bernoulli_fourteen_priv, bernoulli_fifteen_priv, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
    hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2] at h
  norm_num at h
  linarith

/-- Table value $c_0 = 1$. -/
@[simp, grind =]
theorem stepTwoConst_zero : stepTwoConst 0 = 1 := by
  rw [stepTwoConst_eq_bernoulli, _root_.bernoulli_one]
  norm_num

/-- Table value $c_1 = -1 / 2$. -/
@[simp, grind =]
theorem stepTwoConst_one : stepTwoConst 1 = -1 / 2 := by
  rw [stepTwoConst_eq_bernoulli, bernoulli_two]
  norm_num

/-- Table value $c_2 = 0$. -/
@[simp, grind =]
theorem stepTwoConst_two : stepTwoConst 2 = 0 :=
  stepTwoConst_two_mul (n := 1) (by decide)

/-- Table value $c_3 = 1 / 4$. -/
@[simp, grind =]
theorem stepTwoConst_three : stepTwoConst 3 = 1 / 4 := by
  rw [stepTwoConst_eq_bernoulli, bernoulli_four_priv]
  norm_num

/-- Table value $c_4 = 0$. -/
@[simp, grind =]
theorem stepTwoConst_four : stepTwoConst 4 = 0 :=
  stepTwoConst_two_mul (n := 2) (by decide)

/-- Table value $c_5 = -1 / 2$. -/
@[simp, grind =]
theorem stepTwoConst_five : stepTwoConst 5 = -1 / 2 := by
  rw [stepTwoConst_eq_bernoulli, bernoulli_six_priv]
  norm_num

/-- Table value $c_6 = 0$. -/
@[simp, grind =]
theorem stepTwoConst_six : stepTwoConst 6 = 0 :=
  stepTwoConst_two_mul (n := 3) (by decide)

/-- Table value $c_7 = 17 / 8$. -/
@[simp, grind =]
theorem stepTwoConst_seven : stepTwoConst 7 = 17 / 8 := by
  rw [stepTwoConst_eq_bernoulli, bernoulli_eight_priv]
  norm_num

/-- Table value $c_8 = 0$. -/
@[simp, grind =]
theorem stepTwoConst_eight : stepTwoConst 8 = 0 :=
  stepTwoConst_two_mul (n := 4) (by decide)

/-- Table value $c_9 = -31 / 2$. -/
@[simp, grind =]
theorem stepTwoConst_nine : stepTwoConst 9 = -31 / 2 := by
  rw [stepTwoConst_eq_bernoulli, bernoulli_ten_priv]
  norm_num

/-- Table value $c_{10} = 0$. -/
@[simp, grind =]
theorem stepTwoConst_ten : stepTwoConst 10 = 0 :=
  stepTwoConst_two_mul (n := 5) (by decide)

/-- Table value $c_{11} = 691 / 4$. -/
@[simp, grind =]
theorem stepTwoConst_eleven : stepTwoConst 11 = 691 / 4 := by
  rw [stepTwoConst_eq_bernoulli, bernoulli_twelve_priv]
  norm_num

/-- Table value $c_{12} = 0$. -/
@[simp, grind =]
theorem stepTwoConst_twelve : stepTwoConst 12 = 0 :=
  stepTwoConst_two_mul (n := 6) (by decide)

/-- Table value $c_{13} = -5461 / 2$. -/
@[simp, grind =]
theorem stepTwoConst_thirteen : stepTwoConst 13 = -5461 / 2 := by
  rw [stepTwoConst_eq_bernoulli, bernoulli_fourteen_priv]
  norm_num

/-- Table value $c_{14} = 0$. -/
@[simp, grind =]
theorem stepTwoConst_fourteen : stepTwoConst 14 = 0 :=
  stepTwoConst_two_mul (n := 7) (by decide)

/-- Table value $c_{15} = 929569 / 16$. -/
@[simp, grind =]
theorem stepTwoConst_fifteen : stepTwoConst 15 = 929569 / 16 := by
  rw [stepTwoConst_eq_bernoulli, bernoulli_sixteen_priv]
  norm_num

end Papers.arxiv_2110_07400
