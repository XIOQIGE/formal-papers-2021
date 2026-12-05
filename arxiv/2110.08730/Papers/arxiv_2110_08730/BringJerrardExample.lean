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

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2110_08730.DerivationAndSplitting
public import Papers.arxiv_2110_08730.MartinelliResolvent

/-!
# Bring–Jerrard Example $x^5 + x + 3 = 0$ and Hypergeometric Resolvent Analysis

This module formalizes Section 5 ("Solving a quintic equation as an example") of
`arXiv:2110.08730v1`:

1. **Specializing Martinelli's polynomial to $x^5 + x + 3 = 0$ (`exampleQuintic`,
   `exampleMartinelliPoly`)**: specializes $(C, D, E, F) = (0, 0, 1, 3)$ (Eq. 10) to obtain
   Martinelli's degree-10 resolvent $k^{10} - 3k^6 - 33k^5 - 4k^2 + 12k - 9 = 0$ (Eq. 11).
2. **Non-degeneracy and explicit quadratic–cubic factorization (Eq. 13)**: proves that over any
   field `K` with $(5 : K) \neq 0$ and $(6 : K) \neq 0$, every root $k$ of `exampleMartinelliPoly`
   satisfies $k \neq 0$ and $2(k^5 + k) - 3 \neq 0$, yielding the explicit factorization
   $$
   x^5 + x + 3 = \left(x^2 - kx + \frac{2(k^5 + k) - 3}{5k^3}\right)
     \left(x^3 + kx^2 + \left(k^2 - \frac{2(k^5 + k) - 3}{5k^3}\right)x
       + \frac{15k^3}{2(k^5 + k) - 3}\right).
   $$
3. **Real root localization and complex-conjugate root sum structure**: locates the positive real
   resolvent root $k_* \in (2.083759, 2.083760)$ via the Intermediate Value Theorem and shows that
   since $x^5 + x + 3$ has a unique real root in $(-1.133, -1.1329)$, any positive real resolvent
   root arises as a sum of two non-real complex roots of $x^5 + x + 3$.
4. **Generalized hypergeometric ${}_4 F_3$ series (Eq. 12)**: defines the general ${}_p F_q$
   formal power series on top of Mathlib's `ascPochhammer` and `FormalMultilinearSeries.ofScalars`,
   instantiates the three ${}_4 F_3$ parameter tuples of Eq. (12) at $z = -253125/256$, and proves
   that the raw power series diverges at $z = -253125/256$ ($|z| > 1$), requiring analytic
   continuation outside the unit disk.
-/

@[expose] public section

namespace Papers.arxiv_2110_08730

open Polynomial

section PolynomialExample

/-- The Bring–Jerrard quintic $x^5 + x + 3$ from Equation (10) of `arXiv:2110.08730v1`,
obtained by setting $(C, D, E, F) = (0, 0, 1, 3)$ in `depressedQuintic`. -/
noncomputable def exampleQuintic {R : Type*} [CommRing R] : R[X] :=
  depressedQuintic 0 0 1 3

/-- Evaluation of `exampleQuintic` at $x \in R$. -/
@[simp]
theorem eval_exampleQuintic {R : Type*} [CommRing R] (x : R) :
    exampleQuintic.eval x = x ^ 5 + x + 3 := by
  rw [exampleQuintic, eval_depressedQuintic]
  ring

/-- Expanded form $X^5 + X + 3$ of `exampleQuintic` (Equation 10). -/
theorem exampleQuintic_eq {R : Type*} [CommRing R] :
    (exampleQuintic : R[X]) = X ^ 5 + X + 3 := by
  rw [exampleQuintic, depressedQuintic_def]
  simp only [map_zero, map_one, map_ofNat]
  ring

/-- Martinelli's degree-10 resolvent polynomial for $x^5 + x + 3 = 0$ from Equation (11) of
`arXiv:2110.08730v1`, obtained by setting $(C, D, E, F) = (0, 0, 1, 3)$ in
`martinelliExpandedPoly`. -/
noncomputable def exampleMartinelliPoly {R : Type*} [CommRing R] : R[X] :=
  martinelliExpandedPoly 0 0 1 3

/-- Evaluation of `exampleMartinelliPoly` at $k \in R$. -/
@[simp]
theorem eval_exampleMartinelliPoly {R : Type*} [CommRing R] (k : R) :
    exampleMartinelliPoly.eval k =
      k ^ 10 - 3 * k ^ 6 - 33 * k ^ 5 - 4 * k ^ 2 + 12 * k - 9 := by
  rw [exampleMartinelliPoly, eval_martinelliExpandedPoly]
  ring

private theorem exampleMartinelliPoly_int_eq :
    (exampleMartinelliPoly : ℤ[X]) =
      X ^ 10 - 3 * X ^ 6 - 33 * X ^ 5 - 4 * X ^ 2 + 12 * X - 9 := by
  apply Polynomial.funext
  intro k
  simp only [eval_exampleMartinelliPoly, eval_sub, eval_add, eval_pow, eval_mul, eval_X,
    eval_ofNat]

/-- Expanded form $X^{10} - 3 X^6 - 33 X^5 - 4 X^2 + 12 X - 9$ of `exampleMartinelliPoly`
(Equation 11). -/
theorem exampleMartinelliPoly_eq {R : Type*} [CommRing R] :
    (exampleMartinelliPoly : R[X]) =
      X ^ 10 - 3 * X ^ 6 - 33 * X ^ 5 - 4 * X ^ 2 + 12 * X - 9 := by
  have h := congrArg (Polynomial.map (Int.castRingHom R)) exampleMartinelliPoly_int_eq
  rw [exampleMartinelliPoly, map_martinelliExpandedPoly] at h
  simpa only [exampleMartinelliPoly, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_mul, Polynomial.map_X, Polynomial.map_ofNat, map_zero, map_one,
    eq_intCast, Int.cast_ofNat] using h

/-- Every root $k$ of `exampleMartinelliPoly` over a field `K` with $(3 : K) \neq 0$ is
nonzero (since evaluating at $0$ yields $-9 \neq 0$). -/
theorem exampleMartinelliPoly_root_ne_zero {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    {k : K} (hk : exampleMartinelliPoly.eval k = 0) : k ≠ 0 := by
  intro hk0
  rw [hk0, eval_exampleMartinelliPoly] at hk
  have h9 : (-9 : K) = -(3 * 3) := by ring
  rw [show (0 : K) ^ 10 - 3 * 0 ^ 6 - 33 * 0 ^ 5 - 4 * 0 ^ 2 + 12 * 0 - 9 = (-9 : K) by ring,
    h9, neg_eq_zero, mul_self_eq_zero] at hk
  exact h3 hk

/-- Every root $k$ of `exampleMartinelliPoly` over a field `K` with $(5 : K) \neq 0$ and
$(6 : K) \neq 0$ satisfies $2(k^5 + k) - 3 \neq 0$, so the constant term
$\frac{15k^3}{2(k^5 + k) - 3}$ in Equation (13) has nonzero denominator. -/
theorem exampleMartinelliPoly_root_denom_ne_zero {K : Type*} [Field K]
    (h5 : (5 : K) ≠ 0) (h6 : (6 : K) ≠ 0)
    {k : K} (hk : exampleMartinelliPoly.eval k = 0) :
    2 * (k ^ 5 + k) - 3 ≠ 0 := by
  intro hden
  have hbezout :
      4 * exampleMartinelliPoly.eval k =
        (2 * k ^ 5 - 8 * k - 63) * (2 * (k ^ 5 + k) - 3) + 75 * (2 * k - 3) := by
    rw [eval_exampleMartinelliPoly]
    ring
  rw [hk, hden] at hbezout
  have h75 : (75 : K) = 3 * 5 * 5 := by norm_num
  have h6_3 : (6 : K) = 2 * 3 := by norm_num
  have h3 : (3 : K) ≠ 0 := fun h30 ↦ h6 (by rw [h6_3, h30, mul_zero])
  have h75_ne : (75 : K) ≠ 0 := by
    rw [h75]
    exact mul_ne_zero (mul_ne_zero h3 h5) h5
  have h2k : 2 * k - 3 = 0 := by
    have hmul : 75 * (2 * k - 3) = 0 := by linear_combination -hbezout
    exact (mul_eq_zero.mp hmul).resolve_left h75_ne
  have h486 : (486 : K) = 0 := by
    calc
      (486 : K) = 32 * (2 * (k ^ 5 + k) - 3) -
          (2 * (2 * k) ^ 4 + 6 * (2 * k) ^ 3 + 18 * (2 * k) ^ 2 + 54 * (2 * k) + 194) *
            (2 * k - 3) := by ring
      _ = 0 := by rw [hden, h2k]; ring
  have h486_fac : (486 : K) = 6 * 3 * 3 * 3 * 3 := by norm_num
  rw [h486_fac] at h486
  have h6_34 : (6 : K) * 3 * 3 * 3 * 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h6 h3) h3) h3) h3
  exact h6_34 h486

/-- **Equation (13) of `arXiv:2110.08730v1`**: for any root $k$ of
$k^{10} - 3k^6 - 33k^5 - 4k^2 + 12k - 9 = 0$ over a field `K` with $(5 : K) \neq 0$ and
$(6 : K) \neq 0$, the quintic $x^5 + x + 3$ factors explicitly into the quadratic and cubic
polynomials of Equation (13). -/
theorem exampleQuintic_eq_mul_of_martinelli_root {K : Type*} [Field K]
    (h5 : (5 : K) ≠ 0) (h6 : (6 : K) ≠ 0)
    {k : K} (hk : exampleMartinelliPoly.eval k = 0) :
    exampleQuintic =
      (X ^ 2 - C k * X + C ((2 * (k ^ 5 + k) - 3) / (5 * k ^ 3))) *
        (X ^ 3 + C k * X ^ 2 + C (k ^ 2 - (2 * (k ^ 5 + k) - 3) / (5 * k ^ 3)) * X +
          C (15 * k ^ 3 / (2 * (k ^ 5 + k) - 3))) := by
  have h6_3 : (6 : K) = 2 * 3 := by norm_num
  have h3 : (3 : K) ≠ 0 := fun h30 ↦ h6 (by rw [h6_3, h30, mul_zero])
  have hk_ne : k ≠ 0 := exampleMartinelliPoly_root_ne_zero h3 hk
  have h5k3 : 5 * k ^ 3 ≠ 0 := mul_ne_zero h5 (pow_ne_zero 3 hk_ne)
  have hden : 2 * (k ^ 5 + k) - 3 ≠ 0 := exampleMartinelliPoly_root_denom_ne_zero h5 h6 hk
  have h5k3' : 5 * k ^ 3 + 0 * k - 0 ≠ 0 := by
    simpa only [zero_mul, add_zero, sub_zero] using h5k3
  have hsplit := (depressedQuintic_splits_from_martinelli_root
    (c := (0 : K)) (d := (0 : K)) (e := (1 : K)) (f := (3 : K)) hk h5k3').1
  rw [exampleQuintic]
  refine hsplit.trans ?_
  rw [quadraticFactor_def, cubicFactor_def]
  have hn : (2 * (k ^ 5 + 0 * k ^ 3 + 0 * k ^ 2 + 1 * k) - 3) / (5 * k ^ 3 + 0 * k - 0) =
      (2 * (k ^ 5 + k) - 3) / (5 * k ^ 3) := by
    congr 1 <;> ring
  have hm : 0 - (2 * (k ^ 5 + k) - 3) / (5 * k ^ 3) * k +
      (0 - (2 * (k ^ 5 + k) - 3) / (5 * k ^ 3) + k ^ 2) * k =
        15 * k ^ 3 / (2 * (k ^ 5 + k) - 3) := by
    have hev : k ^ 10 - 3 * k ^ 6 - 33 * k ^ 5 - 4 * k ^ 2 + 12 * k - 9 = 0 := by
      simpa only [eval_exampleMartinelliPoly] using hk
    apply mul_right_cancel₀ (mul_ne_zero h5k3 hden)
    calc
      (0 - (2 * (k ^ 5 + k) - 3) / (5 * k ^ 3) * k +
          (0 - (2 * (k ^ 5 + k) - 3) / (5 * k ^ 3) + k ^ 2) * k) *
          (5 * k ^ 3 * (2 * (k ^ 5 + k) - 3))
        = (0 - ((2 * (k ^ 5 + k) - 3) / (5 * k ^ 3)) * (5 * k ^ 3) * k +
            (0 - ((2 * (k ^ 5 + k) - 3) / (5 * k ^ 3)) * (5 * k ^ 3) +
              k ^ 2 * (5 * k ^ 3)) * k) * (2 * (k ^ 5 + k) - 3) := by ring
      _ = (0 - (2 * (k ^ 5 + k) - 3) * k +
            (0 - (2 * (k ^ 5 + k) - 3) + k ^ 2 * (5 * k ^ 3)) * k) *
            (2 * (k ^ 5 + k) - 3) := by rw [div_mul_cancel₀ _ h5k3]
      _ = 15 * k ^ 3 * (5 * k ^ 3) := by linear_combination (2 * k) * hev
      _ = ((15 * k ^ 3 / (2 * (k ^ 5 + k) - 3)) * (2 * (k ^ 5 + k) - 3)) * (5 * k ^ 3) := by
            rw [div_mul_cancel₀ _ hden]
      _ = (15 * k ^ 3 / (2 * (k ^ 5 + k) - 3)) * (5 * k ^ 3 * (2 * (k ^ 5 + k) - 3)) := by ring
  rw [hn, hm]
  have hl : (0 - (2 * (k ^ 5 + k) - 3) / (5 * k ^ 3) + k ^ 2 : K) =
      k ^ 2 - (2 * (k ^ 5 + k) - 3) / (5 * k ^ 3) := by ring
  rw [hl]

/-- Root equivalence for $x^5 + x + 3 = 0$ via Equation (13). -/
theorem exampleQuintic_root_iff_of_martinelli_root {K : Type*} [Field K]
    (h5 : (5 : K) ≠ 0) (h6 : (6 : K) ≠ 0)
    {k : K} (hk : exampleMartinelliPoly.eval k = 0) (x : K) :
    x ^ 5 + x + 3 = 0 ↔
      (x ^ 2 - k * x + (2 * (k ^ 5 + k) - 3) / (5 * k ^ 3) = 0 ∨
        x ^ 3 + k * x ^ 2 + (k ^ 2 - (2 * (k ^ 5 + k) - 3) / (5 * k ^ 3)) * x +
          15 * k ^ 3 / (2 * (k ^ 5 + k) - 3) = 0) := by
  have hfac :=
    congrArg (fun p : K[X] ↦ p.eval x) (exampleQuintic_eq_mul_of_martinelli_root h5 h6 hk)
  simp only [eval_exampleQuintic, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C] at hfac
  rw [hfac, mul_eq_zero]

end PolynomialExample

section RealAndComplexRoots

/-- **Real resolvent root localization (Section 5, p. 5)**: the resolvent polynomial
$k^{10} - 3k^6 - 33k^5 - 4k^2 + 12k - 9$ has a real root $k_* \in (2.083759, 2.083760)$
(matching the paper's $2.0837590792241645736\dots$). -/
theorem exists_real_root_exampleMartinelliPoly :
    ∃ k ∈ Set.Ioo (2083759 / 1000000 : ℝ) (2083760 / 1000000 : ℝ),
      exampleMartinelliPoly.eval k = 0 := by
  have hab : (2083759 / 1000000 : ℝ) ≤ (2083760 / 1000000 : ℝ) := by norm_num
  have hfa : exampleMartinelliPoly.eval (2083759 / 1000000 : ℝ) < 0 := by
    rw [eval_exampleMartinelliPoly]
    norm_num
  have hfb : 0 < exampleMartinelliPoly.eval (2083760 / 1000000 : ℝ) := by
    rw [eval_exampleMartinelliPoly]
    norm_num
  have h0 : (0 : ℝ) ∈ Set.Ioo (exampleMartinelliPoly.eval (2083759 / 1000000 : ℝ))
      (exampleMartinelliPoly.eval (2083760 / 1000000 : ℝ)) := ⟨hfa, hfb⟩
  obtain ⟨k, hk_mem, hk_eq⟩ :=
    intermediate_value_Ioo hab exampleMartinelliPoly.continuousOn h0
  exact ⟨k, hk_mem, hk_eq⟩

/-- The real polynomial $x \mapsto x^5 + x + 3$ is strictly monotone on `ℝ`, so $x^5 + x + 3 = 0$
has at most one real root. -/
theorem strictMono_eval_exampleQuintic :
    StrictMono (fun x : ℝ ↦ exampleQuintic.eval x) := by
  have hmono : StrictMono (fun x : ℝ ↦ x ^ 5 + x + 3) :=
    ((Odd.strictMono_pow (by decide : Odd 5)).add strictMono_id).add_const 3
  simpa only [eval_exampleQuintic] using hmono

/-- Existence and uniqueness of the real root of $x^5 + x + 3 = 0$ in $(-1.133, -1.1329)$
(and globally on `ℝ`). -/
theorem exists_unique_real_root_exampleQuintic :
    ∃! r : ℝ, r ∈ Set.Ioo (-1133 / 1000 : ℝ) (-11329 / 10000 : ℝ) ∧
      exampleQuintic.eval r = 0 := by
  have hab : (-1133 / 1000 : ℝ) ≤ (-11329 / 10000 : ℝ) := by norm_num
  have hfa : exampleQuintic.eval (-1133 / 1000 : ℝ) < 0 := by
    rw [eval_exampleQuintic]
    norm_num
  have hfb : 0 < exampleQuintic.eval (-11329 / 10000 : ℝ) := by
    rw [eval_exampleQuintic]
    norm_num
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    intermediate_value_Ioo hab exampleQuintic.continuousOn ⟨hfa, hfb⟩
  refine ⟨r, ⟨hr_mem, hr_eq⟩, ?_⟩
  rintro y ⟨_, hy_eq⟩
  exact strictMono_eval_exampleQuintic.injective (hy_eq.trans hr_eq.symm)

/-- **Complex-conjugate root sum structure (Section 5)**: if $r_0, \dots, r_4 \in \mathbb{C}$ are
the five complex roots of $x^5 + x + 3 = 0$ and $k > 0$ is a positive real root of Martinelli's
resolvent (such as $k_* \in (2.083759, 2.083760)$), then $k$ equals the sum $r_i + r_j$ of two
non-real complex roots of $x^5 + x + 3$ (and each non-real root pairs with its complex
conjugate $\overline{r_i}$ among $\{r_0, \dots, r_4\}$). -/
theorem complex_roots_exampleQuintic_nonreal_sum {r : Fin 5 → ℂ}
    (hsum : ∑ i : Fin 5, r i = 0)
    (hroots : (exampleQuintic : ℂ[X]) = ∏ i : Fin 5, (X - C (r i)))
    {k : ℝ} (hk_pos : 0 < k) (hk_root : exampleMartinelliPoly.eval k = 0) :
    ∃ i j : Fin 5, i ≠ j ∧ (r i).im ≠ 0 ∧ (r j).im ≠ 0 ∧
      r i + r j = (k : ℂ) ∧ ∃ m : Fin 5, m ≠ i ∧ r m = star (r i) := by
  have hkC : (exampleMartinelliPoly : ℂ[X]).eval (k : ℂ) = 0 := by
    rw [eval_exampleMartinelliPoly]
    norm_cast
    rw [← eval_exampleMartinelliPoly]
    exact hk_root
  have hprod := martinelliExpandedPoly_eq_prod_pair_sums
    (c := (0 : ℂ)) (d := (0 : ℂ)) (e := (1 : ℂ)) (f := (3 : ℂ)) hsum hroots
  change (exampleMartinelliPoly : ℂ[X]) = _ at hprod
  rw [hprod, eval_prod] at hkC
  obtain ⟨p, hp_mem, hp_zero⟩ := Finset.prod_eq_zero_iff.mp hkC
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hp_zero
  have hij : p.1 ≠ p.2 := ne_of_lt ((mem_quinticPairIndexSet p).mp hp_mem)
  have h_is_root : ∀ idx : Fin 5, (r idx) ^ 5 + r idx + 3 = 0 := by
    intro idx
    have hidx := congrArg (fun q : ℂ[X] ↦ q.eval (r idx)) hroots
    rw [eval_exampleQuintic, eval_prod] at hidx
    rw [hidx]
    exact Finset.prod_eq_zero (Finset.mem_univ idx) (by simp)
  have h_real_bound : ∀ idx : Fin 5, (r idx).im = 0 → (r idx).re < 0 := by
    intro idx him
    have hre : (r idx).re ^ 5 + (r idx).re + 3 = 0 := by
      have h5 : r idx = ((r idx).re : ℂ) := Complex.ext rfl him
      have hroot_re := h_is_root idx
      rw [h5] at hroot_re
      exact_mod_cast hroot_re
    by_contra! hge
    have hpos : (0 : ℝ) < (r idx).re ^ 5 + (r idx).re + 3 := by positivity
    linarith
  have him_sum : (r p.1).im + (r p.2).im = 0 := by
    have him := congrArg Complex.im hp_zero
    simpa only [Complex.add_im, Complex.ofReal_im, eq_comm] using him
  have him1 : (r p.1).im ≠ 0 := by
    intro h1
    have h2 : (r p.2).im = 0 := by linarith
    have hre_eq : (r p.1).re + (r p.2).re = k := by
      have hre := congrArg Complex.re hp_zero
      simpa only [Complex.add_re, Complex.ofReal_re, eq_comm] using hre
    have hr1_neg := h_real_bound p.1 h1
    have hr2_neg := h_real_bound p.2 h2
    linarith
  have him2 : (r p.2).im ≠ 0 := by
    intro h2
    exact him1 (by linarith)
  have hconj_root : (exampleQuintic : ℂ[X]).eval (star (r p.1)) = 0 := by
    rw [eval_exampleQuintic]
    have h1 := congrArg star (h_is_root p.1)
    simpa only [star_add, star_pow, star_ofNat, star_zero] using h1
  rw [hroots, eval_prod] at hconj_root
  obtain ⟨m, _, hm_zero⟩ := Finset.prod_eq_zero_iff.mp hconj_root
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hm_zero
  have hmi : m ≠ p.1 := by
    intro hmeq
    rw [hmeq] at hm_zero
    have him_conj : (star (r p.1)).im = -(r p.1).im := Complex.conj_im (r p.1)
    rw [hm_zero] at him_conj
    exact him1 (by linarith)
  exact ⟨p.1, p.2, hij, him1, him2, hp_zero.symm, m, hmi, hm_zero.symm⟩

end RealAndComplexRoots

section HypergeometricSeries

/-- Generalized hypergeometric series coefficient
$$
\frac{\prod_{i=1}^p (a_i)_n}{n! \prod_{j=1}^q (b_j)_n}
$$
defined via Mathlib's ascending Pochhammer polynomial `ascPochhammer`. -/
noncomputable def genHypergeomCoefficient {𝕂 : Type*} [Field 𝕂] {p q : ℕ}
    (a : Fin p → 𝕂) (b : Fin q → 𝕂) (n : ℕ) : 𝕂 :=
  ((n.factorial : 𝕂)⁻¹) * (∏ i : Fin p, (ascPochhammer 𝕂 n).eval (a i)) *
    (∏ j : Fin q, (ascPochhammer 𝕂 n).eval (b j))⁻¹

/-- Generalized hypergeometric formal power series
${}_p F_q(a_1, \dots, a_p; b_1, \dots, b_q; \cdot)$ as a `FormalMultilinearSeries` over a
`𝕂`-algebra `𝔸`, generalizing Mathlib's `ordinaryHypergeometricSeries` (${}_2 F_1$). -/
noncomputable def genHypergeomSeries {𝕂 : Type*} (𝔸 : Type*) [Field 𝕂] [Ring 𝔸] [Algebra 𝕂 𝔸]
    [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] {p q : ℕ} (a : Fin p → 𝕂) (b : Fin q → 𝕂) :
    FormalMultilinearSeries 𝕂 𝔸 𝔸 :=
  FormalMultilinearSeries.ofScalars 𝔸 (genHypergeomCoefficient a b)

/-- Generalized hypergeometric function ${}_p F_q(a; b; z)$ defined as the infinite series sum
$\sum_{n=0}^{\infty} \frac{\prod_{i=1}^p (a_i)_n}{n! \prod_{j=1}^q (b_j)_n} z^n$ in a topological
`𝕂`-algebra `𝔸`. -/
noncomputable def genHypergeom {𝕂 : Type*} {𝔸 : Type*} [Field 𝕂] [Ring 𝔸] [Algebra 𝕂 𝔸]
    [TopologicalSpace 𝔸] {p q : ℕ} (a : Fin p → 𝕂) (b : Fin q → 𝕂) (z : 𝔸) : 𝔸 :=
  ∑' n : ℕ, genHypergeomCoefficient a b n • z ^ n

@[simp]
theorem genHypergeom_zero {𝕂 : Type*} {𝔸 : Type*} [Field 𝕂] [Ring 𝔸] [Algebra 𝕂 𝔸]
    [TopologicalSpace 𝔸] {p q : ℕ} (a : Fin p → 𝕂) (b : Fin q → 𝕂) :
    genHypergeom a b (0 : 𝔸) = 1 := by
  have hsingle : ∀ n : ℕ, genHypergeomCoefficient a b n • (0 : 𝔸) ^ n =
      Pi.single (M := fun _ ↦ 𝔸) 0 1 n := by
    intro n
    rw [genHypergeomCoefficient]
    cases n <;> simp
  unfold genHypergeom
  simp_rw [hsingle]
  exact tsum_pi_single 0 (1 : 𝔸)

/-- First ${}_4 F_3$ parameter tuple in Equation (12) of `arXiv:2110.08730v1`:
numerator $(-1/20, 3/20, 7/20, 11/20)$, denominator $(1/4, 1/2, 3/4)$. -/
def martinelliExampleNum₁ : Fin 4 → ℚ := ![-1 / 20, 3 / 20, 7 / 20, 11 / 20]

/-- Denominator parameters $(1/4, 1/2, 3/4)$ of the first ${}_4 F_3$ series in Equation (12). -/
def martinelliExampleDen₁ : Fin 3 → ℚ := ![1 / 4, 1 / 2, 3 / 4]

/-- Second ${}_4 F_3$ numerator parameters $(-9/20, 13/20, 17/20, 21/20)$ as written in
Equation (12) of `arXiv:2110.08730v1` (where classical Bring–Jerrard / Glasser–Birkeland
formulas have $+9/20$; see `README.md#formalization-notes`). -/
def martinelliExampleNum₂ : Fin 4 → ℚ := ![-9 / 20, 13 / 20, 17 / 20, 21 / 20]

/-- Denominator parameters $(3/4, 5/4, 3/2)$ of the second ${}_4 F_3$ series in Equation (12). -/
def martinelliExampleDen₂ : Fin 3 → ℚ := ![3 / 4, 5 / 4, 3 / 2]

/-- Third ${}_4 F_3$ numerator parameters $(1/5, 2/5, 3/5, 4/5)$ in Equation (12). -/
def martinelliExampleNum₃ : Fin 4 → ℚ := ![1 / 5, 2 / 5, 3 / 5, 4 / 5]

/-- Denominator parameters $(1/2, 3/4, 5/4)$ of the third ${}_4 F_3$ series in Equation (12). -/
def martinelliExampleDen₃ : Fin 3 → ℚ := ![1 / 2, 3 / 4, 5 / 4]

/-- Evaluation point $z = -253125 / 256$ in Equation (12) of `arXiv:2110.08730v1`. -/
def martinelliExampleHypergeomArg : ℚ := -253125 / 256

/-- The $n$-th real term of the first ${}_4 F_3$ series in Equation (12) at
$z = -253125 / 256$. -/
noncomputable def martinelliExampleHypergeomTerm₁ (n : ℕ) : ℝ :=
  ((genHypergeomCoefficient martinelliExampleNum₁ martinelliExampleDen₁ n *
    martinelliExampleHypergeomArg ^ n : ℚ) : ℝ)

private theorem ascPochhammer_eval_ne_zero_of_pos {x : ℚ} (hx : 0 < x) (n : ℕ) :
    (ascPochhammer ℚ n).eval x ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero ih (by positivity)

private theorem ascPochhammer_eval_neg_one_twentieth_ne_zero (n : ℕ) :
    (ascPochhammer ℚ n).eval (-1 / 20 : ℚ) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    refine mul_ne_zero ih ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      linarith

/-- **Divergence of the raw ${}_4 F_3$ power series at $z = -253125 / 256$**: because
$|z| = 253125 / 256 > 988 > 1$ exceeds the unit radius of convergence of ${}_4 F_3$, the raw
power series terms grow without bound (`|term (n + 1)| ≥ |term n|` for all $n \ge 1$) and the
series is not summable on `ℝ`. Thus Equation (12) represents the resolvent root via analytic
continuation of ${}_4 F_3$ outside the unit disk rather than direct power-series summation. -/
theorem not_summable_martinelliExampleHypergeomTerm₁ :
    ¬ Summable martinelliExampleHypergeomTerm₁ := by
  have hterm1_ne : martinelliExampleHypergeomTerm₁ 1 ≠ 0 := by
    simp only [martinelliExampleHypergeomTerm₁, genHypergeomCoefficient,
      martinelliExampleNum₁, martinelliExampleDen₁, martinelliExampleHypergeomArg,
      Fin.prod_univ_four, Fin.prod_univ_three, ascPochhammer_one, eval_X]
    norm_num
  have hstep : ∀ n : ℕ, 1 ≤ n →
      |martinelliExampleHypergeomTerm₁ n| ≤ |martinelliExampleHypergeomTerm₁ (n + 1)| := by
    intro n hn
    have h_a0 : (ascPochhammer ℚ n).eval (martinelliExampleNum₁ 0) ≠ 0 :=
      ascPochhammer_eval_neg_one_twentieth_ne_zero n
    have h_a1 : (ascPochhammer ℚ n).eval (martinelliExampleNum₁ 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_pos (by norm_num [martinelliExampleNum₁]) n
    have h_a2 : (ascPochhammer ℚ n).eval (martinelliExampleNum₁ 2) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_pos (by norm_num [martinelliExampleNum₁]) n
    have h_a3 : (ascPochhammer ℚ n).eval (martinelliExampleNum₁ 3) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_pos (by norm_num [martinelliExampleNum₁]) n
    have h_b0 : (ascPochhammer ℚ n).eval (martinelliExampleDen₁ 0) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_pos (by norm_num [martinelliExampleDen₁]) n
    have h_b1 : (ascPochhammer ℚ n).eval (martinelliExampleDen₁ 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_pos (by norm_num [martinelliExampleDen₁]) n
    have h_b2 : (ascPochhammer ℚ n).eval (martinelliExampleDen₁ 2) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_pos (by norm_num [martinelliExampleDen₁]) n
    have hratio_q :
        genHypergeomCoefficient martinelliExampleNum₁ martinelliExampleDen₁ (n + 1) *
          martinelliExampleHypergeomArg ^ (n + 1) =
        (genHypergeomCoefficient martinelliExampleNum₁ martinelliExampleDen₁ n *
          martinelliExampleHypergeomArg ^ n) *
          (((martinelliExampleNum₁ 0 + n) * (martinelliExampleNum₁ 1 + n) *
            (martinelliExampleNum₁ 2 + n) * (martinelliExampleNum₁ 3 + n) *
            martinelliExampleHypergeomArg) /
            (((n + 1 : ℕ) : ℚ) * (martinelliExampleDen₁ 0 + n) *
              (martinelliExampleDen₁ 1 + n) * (martinelliExampleDen₁ 2 + n))) := by
      simp only [genHypergeomCoefficient, Fin.prod_univ_four, Fin.prod_univ_three,
        ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, mul_inv, pow_succ]
      have hfact : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hb0_s : martinelliExampleDen₁ 0 + (n : ℚ) ≠ 0 := by
        have h0 : (0 : ℚ) < martinelliExampleDen₁ 0 := by norm_num [martinelliExampleDen₁]
        positivity
      have hb1_s : martinelliExampleDen₁ 1 + (n : ℚ) ≠ 0 := by
        have h1 : (0 : ℚ) < martinelliExampleDen₁ 1 := by norm_num [martinelliExampleDen₁]
        positivity
      have hb2_s : martinelliExampleDen₁ 2 + (n : ℚ) ≠ 0 := by
        have h2 : (0 : ℚ) < martinelliExampleDen₁ 2 := by norm_num [martinelliExampleDen₁]
        positivity
      field_simp [hfact, hn1, h_a0, h_a1, h_a2, h_a3, h_b0, h_b1, h_b2, hb0_s, hb1_s, hb2_s]
    have hfac_ge :
        (1 : ℝ) ≤
          |((((martinelliExampleNum₁ 0 + n) * (martinelliExampleNum₁ 1 + n) *
              (martinelliExampleNum₁ 2 + n) * (martinelliExampleNum₁ 3 + n) *
              martinelliExampleHypergeomArg) /
              (((n + 1 : ℕ) : ℚ) * (martinelliExampleDen₁ 0 + n) *
                (martinelliExampleDen₁ 1 + n) * (martinelliExampleDen₁ 2 + n)) : ℚ) : ℝ)| := by
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnum_pos :
          (0 : ℝ) < ((-1 / 20 : ℝ) + n) * ((3 / 20 : ℝ) + n) * ((7 / 20 : ℝ) + n) *
            ((11 / 20 : ℝ) + n) * (253125 / 256 : ℝ) := by
        have h1 : (0 : ℝ) < (-1 / 20 : ℝ) + n := by linarith
        have h2 : (0 : ℝ) < (3 / 20 : ℝ) + n := by linarith
        have h3 : (0 : ℝ) < (7 / 20 : ℝ) + n := by linarith
        have h4 : (0 : ℝ) < (11 / 20 : ℝ) + n := by linarith
        positivity
      have hden_pos :
          (0 : ℝ) < ((n : ℝ) + 1) * ((1 / 4 : ℝ) + n) * ((1 / 2 : ℝ) + n) * ((3 / 4 : ℝ) + n) := by
        positivity
      have hnum_lb :
          (19 / 20 : ℝ) * (n : ℝ) ^ 4 * (253125 / 256 : ℝ) ≤
            ((-1 / 20 : ℝ) + n) * ((3 / 20 : ℝ) + n) * ((7 / 20 : ℝ) + n) *
              ((11 / 20 : ℝ) + n) * (253125 / 256 : ℝ) := by
        have h1 : (19 / 20 : ℝ) * (n : ℝ) ≤ (-1 / 20 : ℝ) + (n : ℝ) := by linarith
        have h2 : (n : ℝ) ≤ (3 / 20 : ℝ) + (n : ℝ) := by linarith
        have h3 : (n : ℝ) ≤ (7 / 20 : ℝ) + (n : ℝ) := by linarith
        have h4 : (n : ℝ) ≤ (11 / 20 : ℝ) + (n : ℝ) := by linarith
        have h12 : (19 / 20 : ℝ) * (n : ℝ) ^ 2 ≤ ((-1 / 20 : ℝ) + n) * ((3 / 20 : ℝ) + n) := by
          nlinarith
        have h123 : (19 / 20 : ℝ) * (n : ℝ) ^ 3 ≤
            ((-1 / 20 : ℝ) + n) * ((3 / 20 : ℝ) + n) * ((7 / 20 : ℝ) + n) := by
          nlinarith
        have h1234 : (19 / 20 : ℝ) * (n : ℝ) ^ 4 ≤
            ((-1 / 20 : ℝ) + n) * ((3 / 20 : ℝ) + n) * ((7 / 20 : ℝ) + n) *
              ((11 / 20 : ℝ) + n) := by
          nlinarith
        nlinarith
      have hden_ub :
          ((n : ℝ) + 1) * ((1 / 4 : ℝ) + n) * ((1 / 2 : ℝ) + n) * ((3 / 4 : ℝ) + n) ≤
            16 * (n : ℝ) ^ 4 := by
        have d1 : ((n : ℝ) + 1) ≤ 2 * (n : ℝ) := by linarith
        have d2 : ((1 / 4 : ℝ) + n) ≤ 2 * (n : ℝ) := by linarith
        have d3 : ((1 / 2 : ℝ) + n) ≤ 2 * (n : ℝ) := by linarith
        have d4 : ((3 / 4 : ℝ) + n) ≤ 2 * (n : ℝ) := by linarith
        have d12 : ((n : ℝ) + 1) * ((1 / 4 : ℝ) + n) ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
        have d123 : ((n : ℝ) + 1) * ((1 / 4 : ℝ) + n) * ((1 / 2 : ℝ) + n) ≤ 8 * (n : ℝ) ^ 3 := by
          nlinarith
        nlinarith
      have hn4_pos : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
      have hcast :
          ((((martinelliExampleNum₁ 0 + n) * (martinelliExampleNum₁ 1 + n) *
              (martinelliExampleNum₁ 2 + n) * (martinelliExampleNum₁ 3 + n) *
              martinelliExampleHypergeomArg) /
              (((n + 1 : ℕ) : ℚ) * (martinelliExampleDen₁ 0 + n) *
                (martinelliExampleDen₁ 1 + n) * (martinelliExampleDen₁ 2 + n)) : ℚ) : ℝ) =
            -(((-1 / 20 : ℝ) + n) * ((3 / 20 : ℝ) + n) * ((7 / 20 : ℝ) + n) *
              ((11 / 20 : ℝ) + n) * (253125 / 256 : ℝ)) /
              (((n : ℝ) + 1) * ((1 / 4 : ℝ) + n) * ((1 / 2 : ℝ) + n) * ((3 / 4 : ℝ) + n)) := by
        have hq_vals :
            martinelliExampleNum₁ 0 = -1 / 20 ∧ martinelliExampleNum₁ 1 = 3 / 20 ∧
            martinelliExampleNum₁ 2 = 7 / 20 ∧ martinelliExampleNum₁ 3 = 11 / 20 ∧
            martinelliExampleDen₁ 0 = 1 / 4 ∧ martinelliExampleDen₁ 1 = 1 / 2 ∧
            martinelliExampleDen₁ 2 = 3 / 4 ∧
            martinelliExampleHypergeomArg = -253125 / 256 := by
          norm_num [martinelliExampleNum₁, martinelliExampleDen₁, martinelliExampleHypergeomArg]
        rcases hq_vals with ⟨ha0, ha1, ha2, ha3, hb0, hb1, hb2, hz⟩
        rw [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hz]
        push_cast
        ring
      rw [hcast, neg_div, abs_neg, abs_of_pos (div_pos hnum_pos hden_pos), one_le_div hden_pos]
      nlinarith
    have hmul_abs :
        |martinelliExampleHypergeomTerm₁ (n + 1)| =
          |martinelliExampleHypergeomTerm₁ n| *
            |((((martinelliExampleNum₁ 0 + n) * (martinelliExampleNum₁ 1 + n) *
                (martinelliExampleNum₁ 2 + n) * (martinelliExampleNum₁ 3 + n) *
                martinelliExampleHypergeomArg) /
                (((n + 1 : ℕ) : ℚ) * (martinelliExampleDen₁ 0 + n) *
                  (martinelliExampleDen₁ 1 + n) * (martinelliExampleDen₁ 2 + n)) : ℚ) : ℝ)| := by
      rw [martinelliExampleHypergeomTerm₁, hratio_q, Rat.cast_mul, abs_mul]
      rfl
    rw [hmul_abs]
    exact le_mul_of_one_le_right (abs_nonneg _) hfac_ge
  intro hsum
  have htend := hsum.tendsto_atTop_zero.norm
  have hpos : (0 : ℝ) < |martinelliExampleHypergeomTerm₁ 1| := abs_pos.mpr hterm1_ne
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (|martinelliExampleHypergeomTerm₁ 1| / 2) (half_pos hpos)
  have hge_all : ∀ m : ℕ,
      |martinelliExampleHypergeomTerm₁ 1| ≤ |martinelliExampleHypergeomTerm₁ (m + 1)| := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (hstep (k + 1) (by omega))
  have hge := hge_all N
  have hlt := hN (N + 1) (Nat.le_add_right N 1)
  simp only [Real.dist_eq, norm_zero, sub_zero, Real.norm_eq_abs, abs_abs] at hlt
  linarith

end HypergeometricSeries

end Papers.arxiv_2110_08730
