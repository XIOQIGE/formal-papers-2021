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

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.RingTheory.Polynomial.Binomial.Basis

/-!
# Decreasing Arithmetic Progression Sums of Polynomials: Definitions and Motivating Identities

This module formalizes the foundational definitions, linear-algebraic conventions, and explicit
motivating identities from Section 1 of Bakir Farhi, *"On the sum of the values of a polynomial at
natural numbers which form a decreasing arithmetic progression"* (`arXiv:2110.07400v1`). All
results are proved under standard Lean axioms.

## Main Definitions

* `Papers.«arxiv-2110.07400».binomPoly`: the real binomial polynomial
  $\binom{X}{d} = \frac{X(X - 1)\cdots(X - d + 1)}{d!} \in \mathbb{R}[X]$, defined canonically via
  `Ring.choose (Polynomial.X : ℝ[X]) d`.
* `Papers.«arxiv-2110.07400».binomShiftDiff` and
  `Papers.«arxiv-2110.07400».binomShiftDiffLinearMap`: the shifted binomial difference operator
  $f(X) \mapsto \binom{X + d}{d} f(X + d) - \binom{X}{d} f(X)$ on $\mathbb{R}[X]$.
* `Papers.«arxiv-2110.07400».progSum`: the decreasing arithmetic progression sum
  $S_{P, d}(n) = \sum_{0 \le k \le n / d} P(n - k d)$.
* `Papers.«arxiv-2110.07400».shiftedProgSum`: the strict tail sum
  $\sum_{1 \le k \le n / d} P(n - k d) = P(n - d) + P(n - 2 d) + \dots$.
* `Papers.«arxiv-2110.07400».progPolySubspace`: the $\mathbb{R}$-linear subspace
  $\mathscr{E}_d \subseteq \mathbb{R}[X]$ of real polynomials $P$ for which
  $n \mapsto S_{P, d}(n)$ agrees on $\mathbb{N}$ with a real polynomial.

## Main Results

* Bounded-degree subspace and codimension bridges connecting `Polynomial.degreeLT ℝ (d - 1)`,
  `Polynomial.degreeLE ℝ`, and `Submodule.quotientEquivOfIsCompl` (with `FiniteDimensional`
  witnesses guarding `Module.finrank`).
* Polynomial antidifference existence over $\mathbb{R}$ (`exists_comp_X_add_one_sub_eq`) and the
  trivial step-$1$ identity $\mathscr{E}_1 = \mathbb{R}[X]$ (`progPolySubspace_one`).
* Classical power-sum formulas (al-Karaji, Ibn al-Haytham, Jacob Bernoulli) cited in Section 1.
* Explicit progression-sum formulas and membership/non-membership witnesses from Section 1:
  * $n + (n - 2) + \dots = \lfloor\frac{n+1}{2}\rfloor(\lfloor\frac{n}{2}\rfloor + 1)$ and
    $X \notin \mathscr{E}_2$.
  * Ibn al-Banna's triangular-number decomposition, closed form
    $n^2 + (n - 2)^2 + \dots = \frac{n(n+1)(n+2)}{6}$, reflection identity
    $\frac{1}{2}\sum_{k=0}^n (n - 2k)^2$, and $X^2 \in \mathscr{E}_2$.
  * Farhi's step-$3$ cubic formula
    $n(n^2 + 1) + (n - 3)((n - 3)^2 + 1) + \dots = \frac{n(n+1)(n+2)(n+3)}{12}$ and
    $X(X^2 + 1) \in \mathscr{E}_3$.
  * Farhi's step-$3$ quadratic formula for $P_0(X) = 3X^2 + 3X + 2$ giving
    $\frac{(n+1)(n+2)(n+3)}{3}$ and $3X^2 + 3X + 2 \in \mathscr{E}_3$.
-/

public section

namespace Papers.arxiv_2110_07400

open Polynomial Finset

/-! ### Binomial polynomials and the shifted binomial difference operator -/

/-- The real binomial polynomial $\binom{X}{d} \in \mathbb{R}[X]$, defined via `Ring.choose`. -/
noncomputable def binomPoly (d : ℕ) : ℝ[X] :=
  Ring.choose (X : ℝ[X]) d

/-- Unapplied unfolding equation for `binomPoly`. -/
theorem binomPoly_def (d : ℕ) : binomPoly d = Ring.choose (X : ℝ[X]) d := by
  rfl

@[simp, grind =]
theorem binomPoly_zero : binomPoly 0 = 1 := by
  exact Ring.choose_zero_right (X : ℝ[X])

@[simp, grind =]
theorem binomPoly_one : binomPoly 1 = X := by
  exact Ring.choose_one_right (X : ℝ[X])

/-- Multiplying `binomPoly d` by $d!$ yields the descending Pochhammer polynomial. -/
theorem factorial_smul_binomPoly (d : ℕ) :
    (d.factorial : ℝ) • binomPoly d = descPochhammer ℝ d := by
  rw [binomPoly_def, Nat.cast_smul_eq_nsmul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    ← Polynomial.eval₂_smulOneHom_eq_smeval, RingHom.eq_intCast' RingHom.smulOneHom]
  have hX : (X : ℝ[X]) = (Polynomial.mapRingHom (Int.castRingHom ℝ)) X := by
    simp
  rw [hX, Polynomial.eval₂_intCastRingHom_X]
  simp [descPochhammer_map]

/-- Explicit scalar formula $\binom{X}{d} = (d!)^{-1} \cdot X(X - 1)\cdots(X - d + 1)$. -/
theorem binomPoly_eq_inv_factorial_smul_descPochhammer (d : ℕ) :
    binomPoly d = ((d.factorial : ℝ))⁻¹ • descPochhammer ℝ d := by
  have hfac : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [← factorial_smul_binomPoly d, inv_smul_smul₀ hfac]

/-- Evaluating `binomPoly d` at $x \in \mathbb{R}$ gives `Ring.choose x d`. -/
theorem eval_binomPoly_eq_ringChoose (d : ℕ) (x : ℝ) :
    (binomPoly d).eval x = Ring.choose x d := by
  have h := Ring.map_choose (evalRingHom x) (X : ℝ[X]) d
  simpa [binomPoly] using h

/-- Explicit product formula $\binom{x}{d} = \frac{x(x - 1)\cdots(x - d + 1)}{d!}$ on
$\mathbb{R}$. -/
theorem eval_binomPoly (d : ℕ) (x : ℝ) :
    (binomPoly d).eval x = (∏ i ∈ range d, (x - (i : ℝ))) / (d.factorial : ℝ) := by
  have hfac : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [eq_div_iff hfac, mul_comm]
  have hsmul := congrArg (Polynomial.eval x) (factorial_smul_binomPoly d)
  simpa [Polynomial.eval_smul, smul_eq_mul, descPochhammer_eval_eq_prod_range] using hsmul

@[simp, grind =]
theorem eval_binomPoly_nat (d n : ℕ) :
    (binomPoly d).eval (n : ℝ) = (Nat.choose n d : ℝ) := by
  rw [eval_binomPoly_eq_ringChoose, Ring.choose_natCast]

/-- The binomial polynomial $\binom{X}{d}$ vanishes at every natural number $r < d$. -/
theorem eval_binomPoly_of_lt {r d : ℕ} (h : r < d) :
    (binomPoly d).eval (r : ℝ) = 0 := by
  rw [eval_binomPoly_nat, Nat.choose_eq_zero_of_lt h, Nat.cast_zero]

/-- Composing `binomPoly d` with any polynomial $Q \in \mathbb{R}[X]$ gives `Ring.choose Q d`. -/
theorem binomPoly_comp (d : ℕ) (Q : ℝ[X]) :
    (binomPoly d).comp Q = Ring.choose Q d := by
  have h := Ring.map_choose (aeval Q) (X : ℝ[X]) d
  rw [aeval_X] at h
  rwa [binomPoly, comp_eq_aeval]

/-- Discrete forward difference of consecutive binomial polynomials:
$\binom{X + 1}{k + 1} - \binom{X}{k + 1} = \binom{X}{k}$. -/
theorem binomPoly_succ_comp_X_add_one_sub (k : ℕ) :
    (binomPoly (k + 1)).comp (X + 1) - binomPoly (k + 1) = binomPoly k := by
  rw [binomPoly_comp, binomPoly, binomPoly, Ring.choose_succ_succ, add_sub_cancel_right]

@[simp]
theorem degree_binomPoly (d : ℕ) : (binomPoly d).degree = d := by
  have hinv : ((d.factorial : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  rw [binomPoly_eq_inv_factorial_smul_descPochhammer, smul_eq_C_mul, degree_C_mul hinv,
    TauCeti.descPochhammer_degree]

@[simp]
theorem natDegree_binomPoly (d : ℕ) : (binomPoly d).natDegree = d :=
  natDegree_eq_of_degree_eq_some (degree_binomPoly d)

/-- The polynomial `binomPoly d` lies in the bounded-degree subspace `degreeLE ℝ d`. -/
theorem binomPoly_mem_degreeLE (d : ℕ) : binomPoly d ∈ Polynomial.degreeLE ℝ d := by
  rw [Polynomial.mem_degreeLE, degree_binomPoly]

@[simp]
theorem binomPoly_ne_zero (d : ℕ) : binomPoly d ≠ 0 :=
  degree_ne_bot.mp (by rw [degree_binomPoly]; exact WithBot.coe_ne_bot)

@[simp]
theorem leadingCoeff_binomPoly (d : ℕ) :
    (binomPoly d).leadingCoeff = ((d.factorial : ℝ))⁻¹ := by
  rw [binomPoly_eq_inv_factorial_smul_descPochhammer, smul_eq_C_mul,
    leadingCoeff_mul_monic (monic_descPochhammer ℝ d), leadingCoeff_C]

/-- The shifted binomial difference operator
$f(X) \mapsto \binom{X + d}{d} f(X + d) - \binom{X}{d} f(X)$ on $\mathbb{R}[X]$. -/
noncomputable def binomShiftDiff (d : ℕ) (f : ℝ[X]) : ℝ[X] :=
  (binomPoly d).comp (X + C (d : ℝ)) * f.comp (X + C (d : ℝ)) - binomPoly d * f

/-- Unapplied unfolding equation for `binomShiftDiff`. -/
theorem binomShiftDiff_def (d : ℕ) (f : ℝ[X]) :
    binomShiftDiff d f =
      (binomPoly d).comp (X + C (d : ℝ)) * f.comp (X + C (d : ℝ)) - binomPoly d * f := by
  rfl

@[simp]
theorem binomShiftDiff_zero (d : ℕ) : binomShiftDiff d 0 = 0 := by
  simp [binomShiftDiff]

/-- Additivity of the shifted binomial difference operator `binomShiftDiff`. -/
theorem binomShiftDiff_add (d : ℕ) (f g : ℝ[X]) :
    binomShiftDiff d (f + g) = binomShiftDiff d f + binomShiftDiff d g := by
  simp only [binomShiftDiff, add_comp]
  ring

/-- `binomShiftDiff` preserves subtraction of polynomials. -/
theorem binomShiftDiff_sub (d : ℕ) (f g : ℝ[X]) :
    binomShiftDiff d (f - g) = binomShiftDiff d f - binomShiftDiff d g := by
  simp only [binomShiftDiff, sub_comp]
  ring

/-- Scalar homogeneity of the shifted binomial difference operator `binomShiftDiff`. -/
theorem binomShiftDiff_smul (d : ℕ) (c : ℝ) (f : ℝ[X]) :
    binomShiftDiff d (c • f) = c • binomShiftDiff d f := by
  simp only [binomShiftDiff, smul_eq_C_mul, mul_comp, C_comp]
  ring

/-- `binomShiftDiff d` packaged as an $\mathbb{R}$-linear endomorphism of $\mathbb{R}[X]$. -/
noncomputable def binomShiftDiffLinearMap (d : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun := binomShiftDiff d
  map_add' := binomShiftDiff_add d
  map_smul' := binomShiftDiff_smul d

/-- Unapplied unfolding equation for `binomShiftDiffLinearMap`. -/
theorem binomShiftDiffLinearMap_def (d : ℕ) :
    binomShiftDiffLinearMap d =
      { toFun := binomShiftDiff d
        map_add' := binomShiftDiff_add d
        map_smul' := binomShiftDiff_smul d } := by
  rfl

@[simp, grind =]
theorem binomShiftDiffLinearMap_apply (d : ℕ) (f : ℝ[X]) :
    binomShiftDiffLinearMap d f = binomShiftDiff d f := by
  rfl

/-- Pointwise evaluation of `binomShiftDiff d f` at any $x \in \mathbb{R}$. -/
theorem eval_binomShiftDiff (d : ℕ) (f : ℝ[X]) (x : ℝ) :
    (binomShiftDiff d f).eval x =
      (binomPoly d).eval (x + (d : ℝ)) * f.eval (x + (d : ℝ)) -
        (binomPoly d).eval x * f.eval x := by
  simp [binomShiftDiff, eval_comp]

@[simp, grind =]
theorem eval_binomShiftDiff_nat (d : ℕ) (f : ℝ[X]) (n : ℕ) :
    (binomShiftDiff d f).eval (n : ℝ) =
      (Nat.choose (n + d) d : ℝ) * f.eval ((n + d : ℕ) : ℝ) -
        (Nat.choose n d : ℝ) * f.eval (n : ℝ) := by
  rw [eval_binomShiftDiff, ← Nat.cast_add, eval_binomPoly_nat, eval_binomPoly_nat]

/-! ### Bounded-degree subspaces and codimension bridges -/

/-- Convention $\mathbb{R}_{-1}[X] = \{0\}$: polynomials of degree $\le \bot$ form the zero
submodule. -/
theorem degreeLE_bot : Polynomial.degreeLE ℝ ⊥ = ⊥ := by
  ext P
  simp [Polynomial.mem_degreeLE]

/-- Polynomials of degree strictly less than $0$ form the zero submodule. -/
theorem degreeLT_zero : Polynomial.degreeLT ℝ 0 = ⊥ := by
  ext P
  simp [Polynomial.mem_degreeLT]

/-- For every integer $d \ge 2$, `degreeLT ℝ (d - 1)` coincides with `degreeLE ℝ (d - 2)`,
while at $d = 1$ it reduces to `⊥` ($\mathbb{R}_{-1}[X] = \{0\}$). -/
theorem degreeLT_pred_eq_degreeLE {d : ℕ} (hd : 2 ≤ d) :
    Polynomial.degreeLT ℝ (d - 1) = Polynomial.degreeLE ℝ ((d - 2 : ℕ) : WithBot ℕ) := by
  have hsub : d - 1 = (d - 2) + 1 := by omega
  rw [hsub, Polynomial.degreeLT_succ_eq_degreeLE]

/-- Every bounded-degree subspace `Polynomial.degreeLT ℝ n` is finite-dimensional over
$\mathbb{R}$. -/
theorem finiteDimensional_degreeLT (n : ℕ) :
    FiniteDimensional ℝ (Polynomial.degreeLT ℝ n) :=
  (Polynomial.degreeLTEquiv ℝ n).symm.finiteDimensional

/-- The dimension of `Polynomial.degreeLT ℝ n` over $\mathbb{R}$ is $n$. -/
private lemma finrank_degreeLT (n : ℕ) :
    Module.finrank ℝ (Polynomial.degreeLT ℝ n) = n := by
  rw [(Polynomial.degreeLTEquiv ℝ n).finrank_eq, Module.finrank_fin_fun]

/-- Any submodule $F \subseteq \mathbb{R}[X]$ complementary to `degreeLT ℝ (d - 1)` has
finite-dimensional quotient $\mathbb{R}[X] / F$ (guarding `Module.finrank` against its
infinite-dimensional default value). -/
theorem finiteDimensional_quotient_of_isCompl_degreeLT {F : Submodule ℝ ℝ[X]} {d : ℕ}
    (h : IsCompl F (Polynomial.degreeLT ℝ (d - 1))) :
    FiniteDimensional ℝ (ℝ[X] ⧸ F) :=
  let e := F.quotientEquivOfIsCompl (Polynomial.degreeLT ℝ (d - 1)) h
  have : FiniteDimensional ℝ (Polynomial.degreeLT ℝ (d - 1)) :=
    finiteDimensional_degreeLT (d - 1)
  e.symm.finiteDimensional

/-- Any submodule $F \subseteq \mathbb{R}[X]$ complementary to `degreeLT ℝ (d - 1)` has
codimension $\dim_{\mathbb{R}}(\mathbb{R}[X] / F) = d - 1$. -/
theorem finrank_quotient_of_isCompl_degreeLT {F : Submodule ℝ ℝ[X]} {d : ℕ}
    (h : IsCompl F (Polynomial.degreeLT ℝ (d - 1))) :
    Module.finrank ℝ (ℝ[X] ⧸ F) = d - 1 := by
  rw [(F.quotientEquivOfIsCompl (Polynomial.degreeLT ℝ (d - 1)) h).finrank_eq,
    finrank_degreeLT]

/-- Cardinal rank version of codimension: if $F \oplus \mathbb{R}_{d-2}[X] = \mathbb{R}[X]$,
then $\mathrm{rank}_{\mathbb{R}}(\mathbb{R}[X] / F) = d - 1$. -/
theorem rank_quotient_of_isCompl_degreeLT {F : Submodule ℝ ℝ[X]} {d : ℕ}
    (h : IsCompl F (Polynomial.degreeLT ℝ (d - 1))) :
    Module.rank ℝ (ℝ[X] ⧸ F) = (d - 1 : ℕ) := by
  have : FiniteDimensional ℝ (ℝ[X] ⧸ F) := finiteDimensional_quotient_of_isCompl_degreeLT h
  rw [← Module.finrank_eq_rank, finrank_quotient_of_isCompl_degreeLT h]

/-! ### Decreasing arithmetic progression sums $S_{P, d}(n)$ -/

/-- Sum of the values of $P \in \mathbb{R}[X]$ along the decreasing arithmetic progression
$n, n - d, n - 2d, \dots$ down to $n \bmod d$:
$S_{P, d}(n) = \sum_{k = 0}^{\lfloor n / d \rfloor} P(n - k d)$. -/
noncomputable def progSum (P : ℝ[X]) (d n : ℕ) : ℝ :=
  ∑ k ∈ range (n / d + 1), P.eval (((n - k * d : ℕ) : ℝ))

/-- Unapplied unfolding equation for `progSum`. -/
theorem progSum_def (P : ℝ[X]) (d n : ℕ) :
    progSum P d n = ∑ k ∈ range (n / d + 1), P.eval (((n - k * d : ℕ) : ℝ)) := by
  rfl

/-- Every index $k \le n / d$ satisfies $k d \le n$, so natural-number subtraction in `progSum`
coincides with real subtraction $(n : \mathbb{R}) - k d$. -/
theorem progSum_eq_sum_sub (P : ℝ[X]) (d n : ℕ) :
    progSum P d n = ∑ k ∈ range (n / d + 1), P.eval ((n : ℝ) - (k : ℝ) * (d : ℝ)) := by
  rw [progSum_def]
  refine sum_congr rfl fun k hk ↦ ?_
  have hle : k * d ≤ n := by
    have hk' : k ≤ n / d := Nat.lt_succ_iff.mp (mem_range.mp hk)
    exact (Nat.mul_le_mul_right d hk').trans (Nat.div_mul_le_self n d)
  rw [Nat.cast_sub hle, Nat.cast_mul]

@[simp]
theorem progSum_zero_right (P : ℝ[X]) (d : ℕ) : progSum P d 0 = P.eval 0 := by
  simp [progSum]

/-- When $n < d$, the progression stops immediately at $n$, so $S_{P, d}(n) = P(n)$. -/
theorem progSum_of_lt {d n : ℕ} (h : n < d) (P : ℝ[X]) :
    progSum P d n = P.eval (n : ℝ) := by
  simp [progSum, Nat.div_eq_of_lt h]

/-- Step-$d$ recurrence $S_{P, d}(n + d) = P(n + d) + S_{P, d}(n)$ for $d > 0$. -/
theorem progSum_add_step {d : ℕ} (hd : 0 < d) (P : ℝ[X]) (n : ℕ) :
    progSum P d (n + d) = P.eval (((n + d : ℕ) : ℝ)) + progSum P d n := by
  rw [progSum_def, Nat.add_div_right n hd, sum_range_succ', add_comm]
  simp only [zero_mul, Nat.sub_zero]
  congr 1
  rw [progSum_def]
  refine sum_congr rfl fun k _ ↦ ?_
  have hsub : n + d - (k + 1) * d = n - k * d := by
    rw [Nat.succ_mul, Nat.add_sub_add_right]
  rw [hsub]

@[simp]
theorem progSum_zero (d n : ℕ) : progSum 0 d n = 0 := by
  simp [progSum]

/-- Additivity of `progSum` in the polynomial argument. -/
theorem progSum_add (P Q : ℝ[X]) (d n : ℕ) :
    progSum (P + Q) d n = progSum P d n + progSum Q d n := by
  simp [progSum, sum_add_distrib]

/-- `progSum` preserves subtraction in the polynomial argument. -/
theorem progSum_sub (P Q : ℝ[X]) (d n : ℕ) :
    progSum (P - Q) d n = progSum P d n - progSum Q d n := by
  simp [progSum, sum_sub_distrib]

/-- `progSum` commutes with negation in the polynomial argument. -/
theorem progSum_neg (P : ℝ[X]) (d n : ℕ) :
    progSum (-P) d n = -progSum P d n := by
  simp [progSum, sum_neg_distrib]

/-- Scalar homogeneity of `progSum` in the polynomial argument. -/
theorem progSum_smul (c : ℝ) (P : ℝ[X]) (d n : ℕ) :
    progSum (c • P) d n = c * progSum P d n := by
  simp [progSum, mul_sum]

/-- At step $d = 1$, $S_{P, 1}(n) = \sum_{m = 0}^{n} P(m)$. -/
theorem progSum_one_eq_sum_range (P : ℝ[X]) (n : ℕ) :
    progSum P 1 n = ∑ m ∈ range (n + 1), P.eval (m : ℝ) := by
  rw [progSum_def, Nat.div_one]
  simpa only [mul_one, Nat.add_one_sub_one] using
    (sum_range_reflect (fun m : ℕ ↦ P.eval (m : ℝ)) (n + 1))

/-- The strict tail progression sum
$P(n - d) + P(n - 2d) + \dots = \sum_{k=1}^{\lfloor n/d \rfloor} P(n - k d)$. -/
noncomputable def shiftedProgSum (P : ℝ[X]) (d n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 (n / d), P.eval (((n - k * d : ℕ) : ℝ))

/-- Unapplied unfolding equation for `shiftedProgSum`. -/
theorem shiftedProgSum_def (P : ℝ[X]) (d n : ℕ) :
    shiftedProgSum P d n = ∑ k ∈ Icc 1 (n / d), P.eval (((n - k * d : ℕ) : ℝ)) := by
  rfl

/-- Real-subtraction form of `shiftedProgSum`. -/
theorem shiftedProgSum_eq_sum_sub (P : ℝ[X]) (d n : ℕ) :
    shiftedProgSum P d n = ∑ k ∈ Icc 1 (n / d), P.eval ((n : ℝ) - (k : ℝ) * (d : ℝ)) := by
  rw [shiftedProgSum_def]
  refine sum_congr rfl fun k hk ↦ ?_
  have hle : k * d ≤ n := by
    have hk' : k ≤ n / d := (mem_Icc.mp hk).2
    exact (Nat.mul_le_mul_right d hk').trans (Nat.div_mul_le_self n d)
  rw [Nat.cast_sub hle, Nat.cast_mul]

/-- Decomposition $S_{P, d}(n) = P(n) + \sum_{k=1}^{\lfloor n/d \rfloor} P(n - k d)$. -/
theorem progSum_eq_eval_add_shiftedProgSum (P : ℝ[X]) (d n : ℕ) :
    progSum P d n = P.eval (n : ℝ) + shiftedProgSum P d n := by
  rw [progSum_def, shiftedProgSum_def]
  have hsplit : ∀ q : ℕ, range (q + 1) = insert 0 (Icc 1 q) := by
    intro q
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [hsplit (n / d), sum_insert (by simp)]
  simp

/-- When $n < d$, the strict tail sum `shiftedProgSum P d n` is empty and vanishes. -/
theorem shiftedProgSum_of_lt {d n : ℕ} (h : n < d) (P : ℝ[X]) :
    shiftedProgSum P d n = 0 := by
  simp [shiftedProgSum, Nat.div_eq_of_lt h]

/-- Shifting `shiftedProgSum` by $d$ recovers the full progression sum $S_{P, d}(n)$. -/
theorem shiftedProgSum_add_step {d : ℕ} (hd : 0 < d) (P : ℝ[X]) (n : ℕ) :
    shiftedProgSum P d (n + d) = progSum P d n := by
  have h1 := progSum_add_step hd P n
  have h2 := progSum_eq_eval_add_shiftedProgSum P d (n + d)
  linarith

/-! ### The subspace $\mathscr{E}_d$ and polynomial uniqueness on $\mathbb{N}$ -/

/-- Two real polynomials agreeing at every natural number are equal. -/
theorem eq_of_forall_nat_eval_eq {S₁ S₂ : ℝ[X]}
    (h : ∀ n : ℕ, S₁.eval (n : ℝ) = S₂.eval (n : ℝ)) : S₁ = S₂ := by
  refine Polynomial.eq_of_infinite_eval_eq S₁ S₂ ?_
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
  rintro _ ⟨n, rfl⟩
  exact h n

/-- The $\mathbb{R}$-linear subspace $\mathscr{E}_d \subseteq \mathbb{R}[X]$ consisting of all
real polynomials $P$ whose decreasing progression sum $n \mapsto S_{P, d}(n)$ is polynomial in
$n$. -/
noncomputable def progPolySubspace (d : ℕ) : Submodule ℝ ℝ[X] where
  carrier := {P : ℝ[X] | ∃ S : ℝ[X], ∀ n : ℕ, progSum P d n = S.eval (n : ℝ)}
  zero_mem' := ⟨0, fun n ↦ by simp⟩
  add_mem' := by
    rintro P Q ⟨S₁, h₁⟩ ⟨S₂, h₂⟩
    exact ⟨S₁ + S₂, fun n ↦ by rw [progSum_add, h₁, h₂, eval_add]⟩
  smul_mem' := by
    rintro c P ⟨S, h⟩
    exact ⟨c • S, fun n ↦ by rw [progSum_smul, h, eval_smul, smul_eq_mul]⟩

@[simp, grind =]
theorem mem_progPolySubspace_iff {d : ℕ} {P : ℝ[X]} :
    P ∈ progPolySubspace d ↔ ∃ S : ℝ[X], ∀ n : ℕ, progSum P d n = S.eval (n : ℝ) := by
  rfl

/-- For every $P \in \mathscr{E}_d$, the polynomial $S \in \mathbb{R}[X]$ representing
$n \mapsto S_{P, d}(n)$ on $\mathbb{N}$ is unique. -/
theorem existsUnique_eval_eq_progSum_of_mem {d : ℕ} {P : ℝ[X]} (hP : P ∈ progPolySubspace d) :
    ∃! S : ℝ[X], ∀ n : ℕ, progSum P d n = S.eval (n : ℝ) := by
  obtain ⟨S, hS⟩ := mem_progPolySubspace_iff.mp hP
  exact ⟨S, hS, fun S' hS' ↦ eq_of_forall_nat_eval_eq fun n ↦ (hS' n).symm.trans (hS n)⟩

/-! ### Polynomial antidifferences over $\mathbb{R}$ and $\mathscr{E}_1 = \mathbb{R}[X]$ -/

/-- Forward-difference linear operator $Q(X) \mapsto Q(X + 1) - Q(X)$ on $\mathbb{R}[X]$. -/
private noncomputable def realFwdDiffMap : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun Q := Q.comp (X + 1) - Q
  map_add' P Q := by simp only [add_comp]; ring
  map_smul' c P := by simp only [smul_comp, RingHom.id_apply]; module

/-- Right-inverse antidifference linear map sending $\binom{X}{k}$ to $\binom{X}{k + 1}$. -/
private noncomputable def realAntidiffMap : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  (TauCeti.binomialPolynomialBasis ℝ).constr ℝ (fun k : ℕ ↦ binomPoly (k + 1))

private theorem binomialPolynomialBasis_eq_binomPoly (k : ℕ) :
    TauCeti.binomialPolynomialBasis ℝ k = binomPoly k := by
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← inv_smul_smul₀ hfac (TauCeti.binomialPolynomialBasis ℝ k),
    TauCeti.binomialPolynomialBasis_apply,
    TauCeti.factorial_smul_ringChoose_X_eq_descPochhammer ℝ k,
    ← binomPoly_eq_inv_factorial_smul_descPochhammer]

private theorem realFwdDiffMap_realAntidiffMap :
    realFwdDiffMap.comp realAntidiffMap = LinearMap.id := by
  refine (TauCeti.binomialPolynomialBasis ℝ).ext fun k ↦ ?_
  rw [LinearMap.comp_apply, realAntidiffMap, Module.Basis.constr_basis,
    LinearMap.id_apply, binomialPolynomialBasis_eq_binomPoly]
  exact binomPoly_succ_comp_X_add_one_sub k

/-- For every polynomial $P \in \mathbb{R}[X]$, there exists $Q \in \mathbb{R}[X]$ satisfying
$Q(X + 1) - Q(X) = P(X)$. -/
theorem exists_comp_X_add_one_sub_eq (P : ℝ[X]) :
    ∃ Q : ℝ[X], Q.comp (X + 1) - Q = P := by
  refine ⟨realAntidiffMap P, ?_⟩
  have h := LinearMap.congr_fun realFwdDiffMap_realAntidiffMap P
  simpa [realFwdDiffMap] using h

/-- For every polynomial $P \in \mathbb{R}[X]$, there exists $S \in \mathbb{R}[X]$ such that
$\sum_{m = 0}^{n} P(m) = S(n)$ for all $n \in \mathbb{N}$. -/
theorem exists_eval_eq_sum_range_succ (P : ℝ[X]) :
    ∃ S : ℝ[X], ∀ n : ℕ, (∑ m ∈ range (n + 1), P.eval (m : ℝ)) = S.eval (n : ℝ) := by
  obtain ⟨Q, hQ⟩ := exists_comp_X_add_one_sub_eq P
  refine ⟨Q.comp (X + 1) - C (Q.eval 0), fun n ↦ ?_⟩
  have hstep : ∀ m : ℕ, Q.eval ((m + 1 : ℕ) : ℝ) - Q.eval (m : ℝ) = P.eval (m : ℝ) := by
    intro m
    have hm := congrArg (Polynomial.eval (m : ℝ)) hQ
    simpa [eval_sub, eval_comp, Nat.cast_add] using hm
  have htel : ∀ k : ℕ, (∑ m ∈ range k, P.eval (m : ℝ)) = Q.eval (k : ℝ) - Q.eval 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, ← hstep k]
      ring
  have hn := htel (n + 1)
  simpa [eval_sub, eval_comp, eval_C, Nat.cast_add] using hn

/-- At step $d = 1$, every real polynomial belongs to $\mathscr{E}_1$, i.e.,
$\mathscr{E}_1 = \mathbb{R}[X]$. -/
@[simp]
theorem progPolySubspace_one : progPolySubspace 1 = ⊤ := by
  rw [eq_top_iff]
  intro P _
  rw [mem_progPolySubspace_iff]
  obtain ⟨S, hS⟩ := exists_eval_eq_sum_range_succ P
  exact ⟨S, fun n ↦ (progSum_one_eq_sum_range P n).trans (hS n)⟩

/-! ### Classical power-sum identities from Section 1 -/

/-- Al-Karaji's sum of squares: $1^2 + 2^2 + \dots + n^2 = \frac{n(n + 1)(2n + 1)}{6}$. -/
theorem alKaraji_sum_sq (n : ℕ) :
    (∑ k ∈ Icc 1 n, (k : ℝ) ^ 2) = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos n), ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Al-Karaji's sum of cubes: $1^3 + 2^3 + \dots + n^3 = \frac{n^2(n + 1)^2}{4}$. -/
theorem alKaraji_sum_cube (n : ℕ) :
    (∑ k ∈ Icc 1 n, (k : ℝ) ^ 3) = (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos n), ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Ibn al-Haytham's sum of fourth powers:
$1^4 + 2^4 + \dots + n^4 = \frac{n(n + 1)(2n + 1)(3n^2 + 3n - 1)}{30}$. -/
theorem ibnAlHaytham_sum_fourth (n : ℕ) :
    (∑ k ∈ Icc 1 n, (k : ℝ) ^ 4) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) *
        (3 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 1) / 30 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos n), ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Jacob Bernoulli's power-sum formula:
$0^k + 1^k + \dots + n^k = \frac{1}{k + 1} \sum_{i = 0}^{k} \binom{k + 1}{i} B_i n^{k + 1 - i}
+ n^k$ for all $k, n \in \mathbb{N}$. -/
theorem jacobBernoulli_sum_pow (k n : ℕ) :
    (∑ m ∈ range (n + 1), (m : ℝ) ^ k) =
      (1 / ((k : ℝ) + 1)) *
        (∑ i ∈ range (k + 1),
          ((k + 1).choose i : ℝ) * (_root_.bernoulli i : ℝ) * (n : ℝ) ^ (k + 1 - i)) +
        (n : ℝ) ^ k := by
  rw [sum_range_succ]
  congr 1
  have hq := sum_range_pow n k
  have hr := congrArg (algebraMap ℚ ℝ) hq
  simp only [eq_ratCast, Rat.cast_sum, Rat.cast_pow, Rat.cast_natCast, Rat.cast_div,
    Rat.cast_mul, Rat.cast_add, Rat.cast_one] at hr
  rw [hr, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

/-! ### Motivating progression-sum formulas and membership examples from Section 1 -/

/-- Explicit non-polynomial closed form for $n + (n - 2) + (n - 4) + \dots$ using integer
division: $S_{X, 2}(n) = \lfloor\frac{n + 1}{2}\rfloor (\lfloor\frac{n}{2}\rfloor + 1)$. -/
theorem progSum_X_two (n : ℕ) :
    progSum X 2 n = (((n + 1) / 2 : ℕ) : ℝ) * (((n / 2 : ℕ) : ℝ) + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [progSum_def]
    · simp [progSum_def]
    · rw [show m + 2 = m + 2 from rfl, progSum_add_step (by decide : 0 < 2) X m,
        ih m (by omega), eval_X]
      have h1 : (m + 2 + 1) / 2 = (m + 1) / 2 + 1 := by omega
      have h2 : (m + 2) / 2 = m / 2 + 1 := by omega
      have hsum : (m + 1) / 2 + m / 2 = m := by omega
      have hsumR : (((m + 1) / 2 : ℕ) : ℝ) + ((m / 2 : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast hsum
      rw [h1, h2]
      push_cast
      linarith [hsumR]

/-- Real floor version of $n + (n - 2) + (n - 4) + \dots =
\lfloor\frac{n + 1}{2}\rfloor (\lfloor\frac{n}{2}\rfloor + 1)$. -/
theorem progSum_X_two_eq_floor (n : ℕ) :
    progSum X 2 n =
      (⌊((n : ℝ) + 1) / 2⌋ : ℝ) * ((⌊(n : ℝ) / 2⌋ : ℝ) + 1) := by
  have hf1 : ⌊((n : ℝ) + 1) / 2⌋ = (((n + 1) / 2 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]
    constructor
    · have hle : ((n + 1) / 2) * 2 ≤ n + 1 := Nat.div_mul_le_self (n + 1) 2
      have hleR : ((((n + 1) / 2 : ℕ) : ℝ)) * 2 ≤ (n : ℝ) + 1 := by exact_mod_cast hle
      linarith
    · have hlt : n + 1 < ((n + 1) / 2 + 1) * 2 := by omega
      have hltR : (n : ℝ) + 1 < ((((n + 1) / 2 : ℕ) : ℝ) + 1) * 2 := by exact_mod_cast hlt
      linarith
  have hf2 : ⌊(n : ℝ) / 2⌋ = ((n / 2 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]
    constructor
    · have hle : (n / 2) * 2 ≤ n := Nat.div_mul_le_self n 2
      have hleR : (((n / 2 : ℕ) : ℝ)) * 2 ≤ (n : ℝ) := by exact_mod_cast hle
      linarith
    · have hlt : n < (n / 2 + 1) * 2 := by omega
      have hltR : (n : ℝ) < (((n / 2 : ℕ) : ℝ) + 1) * 2 := by exact_mod_cast hlt
      linarith
  rw [progSum_X_two, hf1, hf2]
  norm_cast

/-- The progression sum $n + (n - 2) + (n - 4) + \dots$ is not polynomial in $n$, so
$X \notin \mathscr{E}_2$. -/
theorem X_not_mem_progPolySubspace_two : (X : ℝ[X]) ∉ progPolySubspace 2 := by
  rw [mem_progPolySubspace_iff]
  rintro ⟨S, hS⟩
  let Seven : ℝ[X] := (C (1 / 2 : ℝ) * X) * (C (1 / 2 : ℝ) * X + 1)
  have heven : ∀ k : ℕ, S.eval ((2 * k : ℕ) : ℝ) = Seven.eval ((2 * k : ℕ) : ℝ) := by
    intro k
    rw [← hS (2 * k), progSum_X_two]
    have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k) / 2 = k := by omega
    rw [h1, h2]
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
  rw [hEq, progSum_X_two] at h1
  norm_num [Seven] at h1

/-- Ibn al-Banna telescoping principle: if $d > 0$, $P(x) = \sum_{j=0}^{d-1} \alpha(x - j)$ for
all $x \in \mathbb{R}$, and $\alpha(-1) = \dots = \alpha(-(d - 1)) = 0$, then
$S_{P, d}(n) = \sum_{k = 0}^{n} \alpha(k)$ for all $n \in \mathbb{N}$. -/
theorem progSum_eq_sum_range_of_vanish_neg {d : ℕ} (hd : 0 < d) {P : ℝ[X]} {α : ℝ → ℝ}
    (hdecomp : ∀ x : ℝ, P.eval x = ∑ j ∈ range d, α (x - (j : ℝ)))
    (hvanish : ∀ j : ℕ, 1 ≤ j → j < d → α (-(j : ℝ)) = 0) (n : ℕ) :
    progSum P d n = ∑ k ∈ range (n + 1), α (k : ℝ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < d
    · rw [progSum_of_lt hlt, hdecomp]
      have hsplit : d = (n + 1) + (d - (n + 1)) := by omega
      rw [hsplit, sum_range_add]
      have htail : ∑ j ∈ range (d - (n + 1)), α ((n : ℝ) - ((n + 1 + j : ℕ) : ℝ)) = 0 := by
        refine sum_eq_zero fun j hj ↦ ?_
        have hj' : j < d - (n + 1) := mem_range.mp hj
        have harg : (n : ℝ) - ((n + 1 + j : ℕ) : ℝ) = -(((j + 1 : ℕ) : ℝ)) := by
          push_cast
          ring
        rw [harg]
        exact hvanish (j + 1) (by omega) (by omega)
      rw [htail, add_zero]
      conv_rhs => rw [← sum_range_reflect (fun k : ℕ ↦ α (k : ℝ)) (n + 1)]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [Nat.add_one_sub_one, Nat.cast_sub hjle]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + d :=
        ⟨n - d, (Nat.sub_add_cancel (le_of_not_gt hlt)).symm⟩
      rw [progSum_add_step hd P m, ih m (by omega), hdecomp]
      have hhead :
          ∑ j ∈ range d, α (((m + d : ℕ) : ℝ) - (j : ℝ)) =
            ∑ j ∈ range d, α (((m + 1 + j : ℕ) : ℝ)) := by
        conv_rhs => rw [← sum_range_reflect (fun j : ℕ ↦ α (((m + 1 + j : ℕ) : ℝ))) d]
        refine sum_congr rfl fun j hj ↦ ?_
        have hjlt : j < d := mem_range.mp hj
        have heq : ((m + d : ℕ) : ℝ) - (j : ℝ) = ((m + 1 + (d - 1 - j) : ℕ) : ℝ) := by
          have hnat : m + 1 + (d - 1 - j) + j = m + d := by omega
          have hreal : (((m + 1 + (d - 1 - j) : ℕ) : ℝ)) + (j : ℝ) = ((m + d : ℕ) : ℝ) := by
            exact_mod_cast hnat
          linarith
        rw [heq]
      rw [hhead, add_comm, ← sum_range_add (fun k : ℕ ↦ α (k : ℝ)) (m + 1) d,
        show m + 1 + d = m + d + 1 by omega]

/-- Real triangular-number function $T(x) = \frac{x(x + 1)}{2}$. -/
noncomputable def triangularReal (x : ℝ) : ℝ :=
  x * (x + 1) / 2

/-- Unapplied unfolding equation for `triangularReal`. -/
theorem triangularReal_def (x : ℝ) : triangularReal x = x * (x + 1) / 2 := by
  rfl

@[simp]
theorem triangularReal_neg_one : triangularReal (-1) = 0 := by
  norm_num [triangularReal]

/-- Ibn al-Banna's decomposition of a square into two consecutive triangular numbers:
$x^2 = T(x) + T(x - 1)$. -/
theorem sq_eq_triangularReal_add_prev (x : ℝ) :
    x ^ 2 = triangularReal x + triangularReal (x - 1) := by
  simp only [triangularReal]
  ring

/-- Ibn al-Banna's intermediate identity reducing $n^2 + (n - 2)^2 + \dots$ to the sum of the
first $n$ triangular numbers $\sum_{k=0}^{n} \frac{k(k + 1)}{2}$. -/
theorem ibnAlBanna_sum_triangular (n : ℕ) :
    progSum (X ^ 2) 2 n = ∑ k ∈ range (n + 1), triangularReal (k : ℝ) := by
  refine progSum_eq_sum_range_of_vanish_neg (by decide : 0 < 2)
    (fun x ↦ ?_) (fun j hj1 hj2 ↦ ?_) n
  · simp [sum_range_succ, sq_eq_triangularReal_add_prev]
  · have hj : j = 1 := by omega
    subst hj
    simp

/-- Ibn al-Banna's closed-form formula:
$n^2 + (n - 2)^2 + (n - 4)^2 + \dots = \frac{n(n + 1)(n + 2)}{6}$ for all $n \in \mathbb{N}$. -/
theorem ibnAlBanna_formula (n : ℕ) :
    progSum (X ^ 2) 2 n = (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 6 := by
  rw [ibnAlBanna_sum_triangular]
  induction n with
  | zero => simp [triangularReal]
  | succ n ih =>
    rw [sum_range_succ, ih, triangularReal, Nat.cast_add, Nat.cast_one]
    ring

/-- Even-power reflection identity for step $d = 2$: for every positive integer $m$ and every
$n \in \mathbb{N}$, $S_{X^{2m}, 2}(n) = \frac{1}{2} \sum_{k = 0}^{n} (n - 2k)^{2m}$. -/
theorem progSum_X_pow_two_mul_two_eq_half_sum {m : ℕ} (hm : 0 < m) (n : ℕ) :
    progSum (X ^ (2 * m)) 2 n =
      (1 / 2 : ℝ) * ∑ k ∈ range (n + 1), ((n : ℝ) - 2 * (k : ℝ)) ^ (2 * m) := by
  rw [progSum_eq_sum_sub, Nat.cast_ofNat]
  let f : ℕ → ℝ := fun k ↦ ((n : ℝ) - 2 * (k : ℝ)) ^ (2 * m)
  have hprog :
      (∑ k ∈ range (n / 2 + 1), ((X : ℝ[X]) ^ (2 * m)).eval ((n : ℝ) - (k : ℝ) * 2)) =
        ∑ k ∈ range (n / 2 + 1), f k := by
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [f, eval_pow, eval_X]
    ring
  rw [hprog]
  have hsymm : ∀ j : ℕ, j ≤ n → f (n - j) = f j := by
    intro j hj
    simp only [f, Nat.cast_sub hj]
    have hneg : (n : ℝ) - 2 * ((n : ℝ) - (j : ℝ)) = -((n : ℝ) - 2 * (j : ℝ)) := by ring
    rw [hneg, pow_mul, pow_mul, neg_sq]
  have hsplit : n + 1 = (n / 2 + 1) + (n - n / 2) := by omega
  have hsum :
      (∑ k ∈ range (n + 1), f k) =
        (∑ k ∈ range (n / 2 + 1), f k) + ∑ j ∈ range (n - n / 2), f j := by
    rw [hsplit, sum_range_add]
    congr 1
    rw [← sum_range_reflect f (n - n / 2)]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < n - n / 2 := mem_range.mp hj
    have hidx : n / 2 + 1 + j = n - (n - n / 2 - 1 - j) := by omega
    have hle : n - n / 2 - 1 - j ≤ n := by omega
    rw [hidx, hsymm _ hle]
  have htail : (∑ j ∈ range (n - n / 2), f j) = ∑ k ∈ range (n / 2 + 1), f k := by
    rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
    · have hd1 : (2 * q) / 2 = q := by omega
      have hd2 : 2 * q - q = q := by omega
      rw [hd1, hd2, sum_range_succ]
      have hzero : f q = 0 := by
        simp only [f, Nat.cast_mul, Nat.cast_ofNat, sub_self]
        exact zero_pow (by omega)
      rw [hzero, add_zero]
    · have hd1 : (2 * q + 1) / 2 = q := by omega
      have hd2 : 2 * q + 1 - q = q + 1 := by omega
      rw [hd1, hd2]
  linarith

/-- Symmetric reflection explanation of Ibn al-Banna's sum:
$n^2 + (n - 2)^2 + \dots = \frac{1}{2} \sum_{k = 0}^{n} (n - 2k)^2$. -/
theorem progSum_X_sq_two_eq_half_sum (n : ℕ) :
    progSum (X ^ 2) 2 n = (1 / 2 : ℝ) * ∑ k ∈ range (n + 1), ((n : ℝ) - 2 * (k : ℝ)) ^ 2 := by
  simpa using progSum_X_pow_two_mul_two_eq_half_sum (by decide : 0 < 1) n

/-- Membership $X^2 \in \mathscr{E}_2$ from Ibn al-Banna's formula. -/
theorem X_sq_mem_progPolySubspace_two : (X ^ 2 : ℝ[X]) ∈ progPolySubspace 2 := by
  rw [mem_progPolySubspace_iff]
  refine ⟨C (1 / 6 : ℝ) * X * (X + 1) * (X + 2), fun n ↦ ?_⟩
  rw [ibnAlBanna_formula]
  simp only [eval_mul, eval_add, eval_C, eval_X, eval_one, eval_ofNat]
  ring

/-- Farhi's step-$3$ cubic progression formula:
$n(n^2 + 1) + (n - 3)((n - 3)^2 + 1) + \dots = \frac{n(n + 1)(n + 2)(n + 3)}{12}$. -/
theorem farhi_cubic_step_three_formula (n : ℕ) :
    progSum (X * (X ^ 2 + 1)) 3 n =
      (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) / 12 := by
  let α : ℝ → ℝ := fun x ↦ x * (x + 1) * (x + 2) / 3
  have hsum : progSum (X * (X ^ 2 + 1)) 3 n = ∑ k ∈ range (n + 1), α (k : ℝ) := by
    refine progSum_eq_sum_range_of_vanish_neg (by decide : 0 < 3)
      (fun x ↦ ?_) (fun j hj1 hj2 ↦ ?_) n
    · simp only [α, sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, eval_mul, eval_add, eval_pow, eval_X, eval_one]
      ring
    · have hj : j = 1 ∨ j = 2 := by omega
      rcases hj with rfl | rfl <;> norm_num [α]
  rw [hsum]
  clear hsum
  induction n with
  | zero => simp [α]
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp only [α, Nat.cast_add, Nat.cast_one]
    ring

/-- Membership $X(X^2 + 1) \in \mathscr{E}_3$. -/
theorem X_mul_X_sq_add_one_mem_progPolySubspace_three :
    (X * (X ^ 2 + 1) : ℝ[X]) ∈ progPolySubspace 3 := by
  rw [mem_progPolySubspace_iff]
  refine ⟨C (1 / 12 : ℝ) * X * (X + 1) * (X + 2) * (X + 3), fun n ↦ ?_⟩
  rw [farhi_cubic_step_three_formula]
  simp only [eval_mul, eval_add, eval_C, eval_X, eval_one, eval_ofNat]
  ring

/-- Farhi's step-$3$ quadratic progression formula for $P_0(X) = 3X^2 + 3X + 2$:
$P_0(n) + P_0(n - 3) + P_0(n - 6) + \dots = \frac{(n + 1)(n + 2)(n + 3)}{3}$. -/
theorem farhi_quad_step_three_formula (n : ℕ) :
    progSum (3 * X ^ 2 + 3 * X + 2) 3 n =
      ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) / 3 := by
  let α : ℝ → ℝ := fun x ↦ (x + 1) * (x + 2)
  have hsum : progSum (3 * X ^ 2 + 3 * X + 2) 3 n = ∑ k ∈ range (n + 1), α (k : ℝ) := by
    refine progSum_eq_sum_range_of_vanish_neg (by decide : 0 < 3)
      (fun x ↦ ?_) (fun j hj1 hj2 ↦ ?_) n
    · simp only [α, sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
      ring
    · have hj : j = 1 ∨ j = 2 := by omega
      rcases hj with rfl | rfl <;> norm_num [α]
  rw [hsum]
  clear hsum
  induction n with
  | zero => norm_num [α]
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp only [α, Nat.cast_add, Nat.cast_one]
    ring

/-- Membership $3X^2 + 3X + 2 \in \mathscr{E}_3$. -/
theorem three_X_sq_add_three_X_add_two_mem_progPolySubspace_three :
    (3 * X ^ 2 + 3 * X + 2 : ℝ[X]) ∈ progPolySubspace 3 := by
  rw [mem_progPolySubspace_iff]
  refine ⟨C (1 / 3 : ℝ) * (X + 1) * (X + 2) * (X + 3), fun n ↦ ?_⟩
  rw [farhi_quad_step_three_formula]
  simp only [eval_mul, eval_add, eval_C, eval_X, eval_one, eval_ofNat]
  ring

end Papers.arxiv_2110_07400
