module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. H. Bingham, Tasmin L. Symons, "Integral
   Representations of Ultraspherical Polynomials II", arXiv:2101.11809 (v1),
   https://arxiv.org/abs/2101.11809v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Gegenbauer
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import Mathlib.MeasureTheory.Measure.WithDensity

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerGenerating
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Preliminaries on Bochner-Normalized Ultraspherical Polynomials

Develops the preliminary analytical and probabilistic infrastructure under standard Lean axioms
for N. H. Bingham and Tasmin L. Symons, "Integral Representations of Ultraspherical Polynomials II"
(`arXiv:2101.11809v1`): Bochner-normalized ultraspherical polynomials $W_n^\lambda$, the
ultraspherical probability measure $G_\mu$ and normalization weights $\omega_n^\nu$, repaired
$L^2(G_\nu)$ orthogonality, the ultraspherical Poisson kernel generating function, the Sonine
Beta-type probability measure $H_\nu^\lambda$ and Sonine's first finite Bessel integral, and
explicit counterexample witnesses for four typographical discrepancies in §1–§2 of the source.

## Main declarations

* `Papers.«arxiv-2101.11809».ultrasphericalW`: Bochner-normalized ultraspherical polynomials
  $W_n^\lambda(X) \in \mathbb{R}[X]$ normalized by $W_n^\lambda(1) = 1$, together with degree,
  parity, Chebyshev ($\lambda = 0$) and classical Gegenbauer ($\lambda > 0$) bridges, normalized
  three-term recurrence, second-order differential equation, and uniform $[-1, 1]$ bound.
* `Papers.«arxiv-2101.11809».ultrasphericalDensity`,
  `Papers.«arxiv-2101.11809».ultrasphericalMeasure`,
  `Papers.«arxiv-2101.11809».ultrasphericalWeight`: ultraspherical probability measure $G_\mu$ for
  $\mu > -1/2$, normalization weights $\omega_n^\nu$, and $L^2(G_\nu)$ orthogonality
  `integral_ultrasphericalW_mul`.
* `Papers.«arxiv-2101.11809».hasSum_ultraspherical_poissonKernel`,
  `Papers.«arxiv-2101.11809».tsum_ultraspherical_poissonKernel`,
  `Papers.«arxiv-2101.11809».summable_ultrasphericalWeight_mul_pow`: ultraspherical Poisson kernel
  and coefficient summability.
* `Papers.«arxiv-2101.11809».sonineDensity`, `Papers.«arxiv-2101.11809».sonineMeasure`,
  `Papers.«arxiv-2101.11809».normalizedBesselLambda`,
  `Papers.«arxiv-2101.11809».sonine_bessel_integral`: Sonine probability measure $H_\nu^\lambda$
  and Sonine's first finite Bessel integral.

## Source correspondence

* `intrep_new.tex` (`arXiv:2101.11809v1`, §1–§2):
  - §1 (Section 1): `ultrasphericalW`, `ultrasphericalDensity`, `ultrasphericalMeasure`,
    `ultrasphericalWeight`, `integral_ultrasphericalW_mul`.
  - §2 (Section 2, Eq. (2.1), Eq. (2.8)):
    `hasSum_ultraspherical_poissonKernel`, `sonineDensity`, `sonineMeasure`,
    `normalizedBesselLambda`, `sonine_bessel_integral`.

## Formalization Notes

Four minor typographical discrepancies in §1–§2 of `arXiv:2101.11809v1` are repaired in the main
statements and documented by explicit witnesses under `0 < ν < lam`:
1. In the displayed orthogonality relation of §1 (Eqs. (1.1)–(1.2)), the squared $L^2(G_\nu)$ norm
   of $W_n^\nu$ is $(\omega_n^\nu)^{-1}$ rather than $\omega_n^\nu$
   (`orthogonality_printed_rhs_counterexample`).
2. In Eq. (2.1), the quadratic denominator is $(1 - 2rx + r^2)^{\nu + 1}$ rather than
   $(1 - 2rx + x^2)^{\nu + 1}$ (`poissonKernel_printed_denom_counterexample`).
3. In the display defining $H_\nu^\lambda$ (Eq. (2.6)), the exponent of $(1 - x^2)$ is
   $\lambda - \nu - 1$ (matching Eq. (2.10)) rather than $\lambda - \nu - 1/2$
   (`sonine_printed_exponent_not_prob_counterexample`).
4. In the display defining $\Lambda_\mu(t)$ (Eq. (2.7)) before Eq. (2.8), the Gamma factor and
   Bessel order depend on $\mu$ ($\Gamma(\mu + 1) J_\mu(t) (t/2)^{-\mu}$) rather than fixing $\nu$
   (`besselLambda_printed_order_counterexample`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2101_11809

/-! ### 1. Bochner-normalized ultraspherical polynomials $W_n^\lambda$ -/

/-- Bochner-normalized ultraspherical polynomial $W_n^\lambda(X) \in \mathbb{R}[X]$, obtained by
normalizing `Polynomial.ultrasphericalPoly ℝ lam n` so that $W_n^\lambda(1) = 1$ for
$\lambda > -1/2$. -/
def ultrasphericalW (lam : ℝ) (n : ℕ) : Polynomial ℝ :=
  Polynomial.C ((Polynomial.ultrasphericalPoly ℝ lam n).eval 1)⁻¹ *
    Polynomial.ultrasphericalPoly ℝ lam n

/-- Definitional expansion of `ultrasphericalW`. -/
theorem ultrasphericalW_def (lam : ℝ) (n : ℕ) :
    ultrasphericalW lam n =
      Polynomial.C ((Polynomial.ultrasphericalPoly ℝ lam n).eval 1)⁻¹ *
        Polynomial.ultrasphericalPoly ℝ lam n := by
  rfl

@[simp, grind =]
theorem ultrasphericalW_zero (lam : ℝ) : ultrasphericalW lam 0 = 1 := by
  simp [ultrasphericalW_def]

/-- Degree-one Bochner-normalized ultraspherical polynomial $W_1^\lambda(X) = X$ for
$-1/2 < \lambda$. -/
theorem ultrasphericalW_one {lam : ℝ} (hlam : -1 / 2 < lam) :
    ultrasphericalW lam 1 = Polynomial.X := by
  have hne : lam + 2⁻¹ ≠ 0 := by norm_num at hlam ⊢; linarith
  rw [ultrasphericalW_def, Polynomial.ultrasphericalPoly_one, eval_mul, eval_C, eval_X, mul_one,
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]

/-- Degree-two Bochner-normalized ultraspherical polynomial
$W_2^\lambda(X) = \frac{2\lambda + 2}{2\lambda + 1} X^2 - \frac{1}{2\lambda + 1}$ for
$-1/2 < \lambda$. -/
theorem ultrasphericalW_two {lam : ℝ} (hlam : -1 / 2 < lam) :
    ultrasphericalW lam 2 =
      Polynomial.C ((2 * lam + 2) / (2 * lam + 1)) * Polynomial.X ^ 2 -
        Polynomial.C (1 / (2 * lam + 1)) := by
  have h1 : 2 * lam + 1 ≠ 0 := by linarith
  have h2 : 2 * lam + 3 ≠ 0 := by linarith
  rw [ultrasphericalW_def, Polynomial.ultrasphericalPoly_two]
  have hev : (Polynomial.C ((lam + 1) * (lam + 3 / 2) / 2) * Polynomial.X ^ 2 -
      Polynomial.C ((lam + 3 / 2) / 4)).eval 1 = (2 * lam + 1) * (2 * lam + 3) / 8 := by
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]; ring
  rw [hev, mul_sub, ← mul_assoc, ← map_mul, ← map_mul]
  congr 1
  · congr 2; field_simp [h1, h2]; ring
  · congr 1; field_simp [h1, h2]; ring

/-- Normalization at $1$: $W_n^\lambda(1) = 1$ for $-1/2 < \lambda$. -/
@[simp, grind =]
theorem eval_one_ultrasphericalW {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) :
    (ultrasphericalW lam n).eval 1 = 1 := by
  rw [ultrasphericalW_def, eval_mul, eval_C,
    inv_mul_cancel₀ (Polynomial.eval_one_ultrasphericalPoly_pos hlam n).ne']

/-- Polynomial parity symmetry $W_n^\lambda(-X) = (-1)^n W_n^\lambda(X)$. -/
theorem ultrasphericalW_comp_neg_X (lam : ℝ) (n : ℕ) :
    (ultrasphericalW lam n).comp (-Polynomial.X) =
      Polynomial.C ((-1 : ℝ) ^ n) * ultrasphericalW lam n := by
  rw [ultrasphericalW_def, mul_comp, C_comp, Polynomial.ultrasphericalPoly_comp_neg_X]
  ring

/-- Pointwise parity symmetry $W_n^\lambda(-x) = (-1)^n W_n^\lambda(x)$. -/
theorem eval_neg_ultrasphericalW (lam : ℝ) (n : ℕ) (x : ℝ) :
    (ultrasphericalW lam n).eval (-x) = (-1 : ℝ) ^ n * (ultrasphericalW lam n).eval x := by
  simpa [eval_comp] using congrArg (Polynomial.eval x) (ultrasphericalW_comp_neg_X lam n)

/-- Value at $-1$: $W_n^\lambda(-1) = (-1)^n$ for $-1/2 < \lambda$. -/
@[simp, grind =]
theorem eval_neg_one_ultrasphericalW {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) :
    (ultrasphericalW lam n).eval (-1) = (-1 : ℝ) ^ n := by
  rw [eval_neg_ultrasphericalW, eval_one_ultrasphericalW hlam, mul_one]

/-- Odd-degree Bochner-normalized ultraspherical polynomials vanish at $0$. -/
theorem eval_zero_ultrasphericalW_of_odd (lam : ℝ) {n : ℕ} (hn : Odd n) :
    (ultrasphericalW lam n).eval 0 = 0 := by
  rw [ultrasphericalW_def, eval_mul, eval_C,
    Polynomial.eval_zero_ultrasphericalPoly_of_odd ℝ lam hn, mul_zero]

/-- Natural degree upper bound $\deg(W_n^\lambda) \le n$. -/
theorem natDegree_ultrasphericalW_le (lam : ℝ) (n : ℕ) :
    (ultrasphericalW lam n).natDegree ≤ n :=
  (natDegree_C_mul_le _ _).trans (Polynomial.natDegree_ultrasphericalPoly_le ℝ lam n)

/-- Exact natural degree $\deg(W_n^\lambda) = n$ for $-1/2 < \lambda$. -/
theorem natDegree_ultrasphericalW {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) :
    (ultrasphericalW lam n).natDegree = n := by
  rw [ultrasphericalW_def,
    natDegree_C_mul (inv_ne_zero (Polynomial.eval_one_ultrasphericalPoly_pos hlam n).ne'),
    Polynomial.natDegree_ultrasphericalPoly hlam n]

/-- Nonvanishing $W_n^\lambda \ne 0$ for $-1/2 < \lambda$. -/
theorem ultrasphericalW_ne_zero {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) :
    ultrasphericalW lam n ≠ 0 := by
  rw [ultrasphericalW_def]
  exact mul_ne_zero
    (C_ne_zero.mpr (inv_ne_zero (Polynomial.eval_one_ultrasphericalPoly_pos hlam n).ne'))
    (Polynomial.ultrasphericalPoly_ne_zero hlam n)

/-- Polynomial bridge to `Polynomial.gegenbauerPoly` for $0 < \lambda$:
$W_n^\lambda = C_n^\lambda(1)^{-1} C_n^\lambda$. -/
theorem ultrasphericalW_eq_C_inv_mul_gegenbauerPoly {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    ultrasphericalW lam n =
      Polynomial.C ((Polynomial.gegenbauerPoly ℝ lam n).eval 1)⁻¹ *
        Polynomial.gegenbauerPoly ℝ lam n := by
  set r := Ring.choose ((n : ℝ) + 2 * lam - 1) n / Ring.choose ((n : ℝ) + lam - 1 / 2) n
  have hbridge : Polynomial.gegenbauerPoly ℝ lam n =
      Polynomial.C r * Polynomial.ultrasphericalPoly ℝ lam n := by
    rw [Polynomial.ultrasphericalPoly_def, ← one_div]
    exact Polynomial.gegenbauerPoly_eq_C_mul_jacobiPoly hlam n
  have hev1 := congrArg (Polynomial.eval (1 : ℝ)) hbridge
  simp only [eval_mul, eval_C] at hev1
  have hg_pos : 0 < (Polynomial.gegenbauerPoly ℝ lam n).eval 1 :=
    Polynomial.eval_one_gegenbauerPoly_pos hlam n
  have hr_ne : r ≠ 0 := fun hr0 ↦ by rw [hr0, zero_mul] at hev1; exact hg_pos.ne' hev1
  rw [ultrasphericalW_def, hev1, hbridge, ← mul_assoc, ← map_mul, mul_inv, mul_comm r⁻¹,
    mul_assoc, inv_mul_cancel₀ hr_ne, mul_one]

/-- Pointwise bridge $W_n^\lambda(x) = C_n^\lambda(x) / C_n^\lambda(1)$ for $0 < \lambda$. -/
theorem eval_ultrasphericalW_eq_div_gegenbauerPoly {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (x : ℝ) :
    (ultrasphericalW lam n).eval x =
      (Polynomial.gegenbauerPoly ℝ lam n).eval x / (Polynomial.gegenbauerPoly ℝ lam n).eval 1 := by
  rw [ultrasphericalW_eq_C_inv_mul_gegenbauerPoly hlam n, eval_mul, eval_C, inv_mul_eq_div]

private lemma natDegree_chebyshev_T_le (m : ℕ) :
    (Polynomial.Chebyshev.T ℝ m).natDegree ≤ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 | 1 => simp
    | k + 2 =>
      have hT := Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)
      rw [show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by omega,
        show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega] at hT
      rw [hT]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ((ih k (by omega)).trans (by omega)))
      have h2X : (2 * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
        rw [← C_ofNat]; exact natDegree_mul_le.trans (by simp)
      exact natDegree_mul_le.trans ((add_le_add h2X (ih (k + 1) (by omega))).trans (by omega))

private lemma chebyshev_T_ode (n : ℕ) :
    (1 - Polynomial.X ^ 2) * (Polynomial.Chebyshev.T ℝ n).derivative.derivative -
      Polynomial.X * (Polynomial.Chebyshev.T ℝ n).derivative +
      Polynomial.C ((n : ℝ) ^ 2) * Polynomial.Chebyshev.T ℝ n = 0 := by
  set P : Polynomial ℝ := Polynomial.Chebyshev.T ℝ n
  set Q : Polynomial ℝ :=
    (1 - Polynomial.X ^ 2) * P.derivative.derivative - Polynomial.X * P.derivative +
      Polynomial.C ((n : ℝ) ^ 2) * P
  have hQ_cos : ∀ θ : ℝ, Q.eval (Real.cos θ) = 0 := fun θ ↦ by
    have hd1 : ∀ u : ℝ, HasDerivAt (fun t ↦ P.eval (Real.cos t))
        (-P.derivative.eval (Real.cos u) * Real.sin u) u := fun u ↦
      ((P.hasDerivAt (Real.cos u)).comp u (Real.hasDerivAt_cos u)).congr_deriv (by ring)
    have hcos_eq : (fun t : ℝ ↦ P.eval (Real.cos t)) = fun t ↦ Real.cos ((n : ℝ) * t) := by
      ext t; simp [P, Polynomial.Chebyshev.T_real_cos]
    have hd1_rhs : ∀ u : ℝ, HasDerivAt (fun t ↦ Real.cos ((n : ℝ) * t))
        (-(n : ℝ) * Real.sin ((n : ℝ) * u)) u := fun u ↦
      (((hasDerivAt_id' u).const_mul (n : ℝ)).cos).congr_deriv (by ring)
    have hfirst : ∀ u : ℝ, -P.derivative.eval (Real.cos u) * Real.sin u =
        -(n : ℝ) * Real.sin ((n : ℝ) * u) := fun u ↦ by
      have h := hd1 u
      rw [hcos_eq] at h
      exact h.unique (hd1_rhs u)
    have hd2_lhs : HasDerivAt (fun u : ℝ ↦ -P.derivative.eval (Real.cos u) * Real.sin u)
        ((P.derivative.derivative.eval (Real.cos θ) * Real.sin θ) * Real.sin θ -
          P.derivative.eval (Real.cos θ) * Real.cos θ) θ := by
      have hp' : HasDerivAt (fun u : ℝ ↦ -P.derivative.eval (Real.cos u))
          (P.derivative.derivative.eval (Real.cos θ) * Real.sin θ) θ :=
        (((P.derivative.hasDerivAt (Real.cos θ)).comp θ
          (Real.hasDerivAt_cos θ)).neg).congr_deriv (by ring)
      exact (hp'.mul (Real.hasDerivAt_sin θ)).congr_deriv (by ring)
    have hd2_rhs : HasDerivAt (fun u : ℝ ↦ -(n : ℝ) * Real.sin ((n : ℝ) * u))
        (-((n : ℝ) ^ 2) * Real.cos ((n : ℝ) * θ)) θ :=
      ((((hasDerivAt_id' θ).const_mul (n : ℝ)).sin).const_mul (-(n : ℝ))).congr_deriv (by ring)
    have hsecond : (P.derivative.derivative.eval (Real.cos θ) * Real.sin θ) * Real.sin θ -
        P.derivative.eval (Real.cos θ) * Real.cos θ =
        -((n : ℝ) ^ 2) * P.eval (Real.cos θ) := by
      rw [funext hfirst] at hd2_lhs
      have heq := hd2_lhs.unique hd2_rhs
      have hPθ : P.eval (Real.cos θ) = Real.cos ((n : ℝ) * θ) := congrFun hcos_eq θ
      rw [hPθ]; exact heq
    have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    dsimp only [Q]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
    linear_combination hsecond - P.derivative.derivative.eval (Real.cos θ) * hsin2
  by_contra hQ_ne
  have hfin : (Icc (-1 : ℝ) 1).Finite := by
    refine (Q.roots.toFinset.finite_toSet).subset fun x hx ↦ ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
    rw [← Real.cos_arccos hx.1 hx.2]
    exact hQ_cos (Real.arccos x)
  exact (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)) hfin

/-- Specialization at $\lambda = 0$ recovers the Chebyshev polynomials of the first kind:
$W_n^0 = T_n$. -/
theorem ultrasphericalW_zero_param (n : ℕ) :
    ultrasphericalW 0 n = Polynomial.Chebyshev.T ℝ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hreg : ∀ k < n, (k : ℝ) + (n : ℝ) + (-2⁻¹ : ℝ) + (-2⁻¹ : ℝ) + 1 ≠ 0 := fun k _ ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hode : (1 - Polynomial.X ^ 2) * (Polynomial.Chebyshev.T ℝ n).derivative.derivative +
        (Polynomial.C ((-2⁻¹ : ℝ) - (-2⁻¹ : ℝ)) -
          Polynomial.C ((-2⁻¹ : ℝ) + (-2⁻¹ : ℝ) + 2) * Polynomial.X) *
          (Polynomial.Chebyshev.T ℝ n).derivative +
        Polynomial.C ((n : ℝ) * ((n : ℝ) + (-2⁻¹ : ℝ) + (-2⁻¹ : ℝ) + 1)) *
          Polynomial.Chebyshev.T ℝ n = 0 := by
      have hc := chebyshev_T_ode n
      rw [sub_self, map_zero, zero_sub, show (-2⁻¹ : ℝ) + (-2⁻¹ : ℝ) + 2 = 1 by norm_num,
        map_one, one_mul, show (n : ℝ) + (-2⁻¹ : ℝ) + (-2⁻¹ : ℝ) + 1 = (n : ℝ) by ring, ← sq]
      linear_combination hc
    have huniq := Polynomial.eq_C_mul_jacobiPoly_of_ode (-2⁻¹ : ℝ) (-2⁻¹ : ℝ) n hreg
      (natDegree_chebyshev_T_le n) hode
    have hT1 : (Polynomial.Chebyshev.T ℝ n).eval 1 = 1 := by simp
    have hev := congrArg (Polynomial.eval (1 : ℝ)) huniq
    rw [hT1, eval_mul, eval_C] at hev
    have hc_eq : (Polynomial.Chebyshev.T ℝ n).coeff n /
        (Polynomial.jacobiPoly ℝ (-2⁻¹) (-2⁻¹) n).coeff n =
        ((Polynomial.jacobiPoly ℝ (-2⁻¹) (-2⁻¹) n).eval 1)⁻¹ :=
      eq_inv_of_mul_eq_one_left hev.symm
    rw [hc_eq] at huniq
    rw [ultrasphericalW_def, Polynomial.ultrasphericalPoly_def, zero_sub]
    exact huniq.symm

/-- Cosine evaluation at $\lambda = 0$: $W_n^0(\cos \theta) = \cos(n \theta)$. -/
theorem eval_cos_ultrasphericalW_zero (n : ℕ) (θ : ℝ) :
    (ultrasphericalW 0 n).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ) := by
  rw [ultrasphericalW_zero_param]
  simp [Polynomial.Chebyshev.T_real_cos]

/-- Normalized three-term recurrence for $W_k^\lambda$ ($0 \le \lambda$):
$(k + 1 + 2\lambda) W_{k+2}^\lambda(x) = 2(k + 1 + \lambda) x W_{k+1}^\lambda(x) -
(k + 1) W_k^\lambda(x)$. -/
theorem eval_ultrasphericalW_recurrence {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) (x : ℝ) :
    ((k : ℝ) + 1 + 2 * lam) * (ultrasphericalW lam (k + 2)).eval x =
      2 * ((k : ℝ) + 1 + lam) * x * (ultrasphericalW lam (k + 1)).eval x -
        ((k : ℝ) + 1) * (ultrasphericalW lam k).eval x := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp only [ultrasphericalW_zero_param, mul_zero, add_zero]
    have hT := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.T_add_two ℝ (k : ℤ))
    rw [show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by omega,
      show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega] at hT
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hT
    linear_combination ((k : ℝ) + 1) * hT
  · simp only [eval_ultrasphericalW_eq_div_gegenbauerPoly hlam_pos]
    have hc_step (n : ℕ) :
        ((n : ℝ) + 1) * (Polynomial.gegenbauerPoly ℝ lam (n + 1)).eval 1 =
          ((n : ℝ) + 2 * lam) * (Polynomial.gegenbauerPoly ℝ lam n).eval 1 := by
      rw [Polynomial.eval_one_gegenbauerPoly, Polynomial.eval_one_gegenbauerPoly,
        show ((n + 1 : ℕ) : ℝ) + 2 * lam - 1 = (n : ℝ) + 2 * lam by push_cast; ring]
      simpa [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right] using
        Ring.choose_smul_choose ((n : ℝ) + 2 * lam) (show 1 ≤ n + 1 by omega)
    have hc0 : (Polynomial.gegenbauerPoly ℝ lam k).eval 1 ≠ 0 :=
      (Polynomial.eval_one_gegenbauerPoly_pos hlam_pos k).ne'
    have hc1 : (Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval 1 ≠ 0 :=
      (Polynomial.eval_one_gegenbauerPoly_pos hlam_pos (k + 1)).ne'
    have hc2 : (Polynomial.gegenbauerPoly ℝ lam (k + 2)).eval 1 ≠ 0 :=
      (Polynomial.eval_one_gegenbauerPoly_pos hlam_pos (k + 2)).ne'
    have hs0 := hc_step k
    have hs1 := hc_step (k + 1)
    rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring,
      show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring] at hs1
    have hrec := Polynomial.eval_gegenbauerPoly_recurrence ℝ lam k x
    apply mul_left_cancel₀ hc1
    have h1 : (Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval 1 *
        (((k : ℝ) + 1 + 2 * lam) *
          ((Polynomial.gegenbauerPoly ℝ lam (k + 2)).eval x /
            (Polynomial.gegenbauerPoly ℝ lam (k + 2)).eval 1)) =
        ((k : ℝ) + 2) * (Polynomial.gegenbauerPoly ℝ lam (k + 2)).eval x := by
      field_simp [hc2]
      linear_combination -(Polynomial.gegenbauerPoly ℝ lam (k + 2)).eval x * hs1
    have h2 : (Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval 1 *
        (2 * ((k : ℝ) + 1 + lam) * x *
          ((Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval x /
            (Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval 1)) =
        2 * ((k : ℝ) + 1 + lam) * x * (Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval x := by
      field_simp [hc1]
    have h3 : (Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval 1 *
        (((k : ℝ) + 1) * ((Polynomial.gegenbauerPoly ℝ lam k).eval x /
          (Polynomial.gegenbauerPoly ℝ lam k).eval 1)) =
        ((k : ℝ) + 2 * lam) * (Polynomial.gegenbauerPoly ℝ lam k).eval x := by
      field_simp [hc0]
      linear_combination (Polynomial.gegenbauerPoly ℝ lam k).eval x * hs0
    rw [mul_sub, h1, h2, h3]
    linear_combination -hrec

/-- Second-order ultraspherical differential equation for $W_n^\lambda$:
$(1 - X^2) (W_n^\lambda)'' - (2\lambda + 1) X (W_n^\lambda)' + n(n + 2\lambda) W_n^\lambda = 0$. -/
theorem ultrasphericalW_ode (lam : ℝ) (n : ℕ) :
    (1 - Polynomial.X ^ 2) * (ultrasphericalW lam n).derivative.derivative -
      Polynomial.C (2 * lam + 1) * Polynomial.X * (ultrasphericalW lam n).derivative +
      Polynomial.C ((n : ℝ) * ((n : ℝ) + 2 * lam)) * ultrasphericalW lam n = 0 := by
  have h := congrArg (Polynomial.C ((Polynomial.ultrasphericalPoly ℝ lam n).eval 1)⁻¹ * ·)
    (Polynomial.ultrasphericalPoly_ode ℝ lam n)
  simp only [mul_zero] at h
  rw [ultrasphericalW_def, derivative_C_mul, derivative_C_mul]
  linear_combination h

/-- Uniform bound $|W_n^\lambda(x)| \le 1$ on $[-1, 1]$ for all $0 \le \lambda$. -/
theorem abs_eval_ultrasphericalW_le_one {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(ultrasphericalW lam n).eval x| ≤ 1 := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · rw [← Real.cos_arccos hx.1 hx.2, eval_cos_ultrasphericalW_zero]
    exact Real.abs_cos_le_one _
  · rw [eval_ultrasphericalW_eq_div_gegenbauerPoly hlam_pos, abs_div,
      abs_of_pos (Polynomial.eval_one_gegenbauerPoly_pos hlam_pos n),
      div_le_one (Polynomial.eval_one_gegenbauerPoly_pos hlam_pos n)]
    exact Polynomial.abs_gegenbauerPoly_eval_le_eval_one hlam_pos n hx

/-- Continuity of $x \mapsto W_n^\lambda(x)$ on $\mathbb{R}$. -/
theorem continuous_eval_ultrasphericalW (lam : ℝ) (n : ℕ) :
    Continuous fun x : ℝ ↦ (ultrasphericalW lam n).eval x :=
  (ultrasphericalW lam n).continuous

/-! ### 2. Ultraspherical probability measure $G_\mu$, weights $\omega_n^\nu$, and orthogonality -/

/-- Probability density of the ultraspherical law $G_\mu$ on $(-1, 1)$:
$\frac{\Gamma(\mu + 1)}{\sqrt{\pi}\,\Gamma(\mu + 1/2)} (1 - y^2)^{\mu - 1/2}$. -/
def ultrasphericalDensity (μ y : ℝ) : ℝ :=
  (Real.Gamma (μ + 1) / (Real.sqrt Real.pi * Real.Gamma (μ + 1 / 2))) * (1 - y ^ 2) ^ (μ - 1 / 2)

/-- Definitional expansion of `ultrasphericalDensity`. -/
theorem ultrasphericalDensity_def (μ y : ℝ) :
    ultrasphericalDensity μ y =
      (Real.Gamma (μ + 1) / (Real.sqrt Real.pi * Real.Gamma (μ + 1 / 2))) *
        (1 - y ^ 2) ^ (μ - 1 / 2) := by
  rfl

/-- The ultraspherical measure $G_\mu$ on $\mathbb{R}$, supported on $(-1, 1)$ with density
`ultrasphericalDensity μ`. -/
def ultrasphericalMeasure (μ : ℝ) : MeasureTheory.Measure ℝ :=
  (MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)).withDensity
    (fun y ↦ ENNReal.ofReal (ultrasphericalDensity μ y))

/-- Definitional expansion of `ultrasphericalMeasure`. -/
theorem ultrasphericalMeasure_def (μ : ℝ) :
    ultrasphericalMeasure μ =
      (MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)).withDensity
        (fun y ↦ ENNReal.ofReal (ultrasphericalDensity μ y)) := by
  rfl

private lemma measurable_ultrasphericalDensity (μ : ℝ) :
    Measurable (ultrasphericalDensity μ) := by
  unfold ultrasphericalDensity
  exact measurable_const.mul ((continuous_const.sub (continuous_pow 2)).measurable.pow_const _)

/-- Nonnegativity of `ultrasphericalDensity μ y` for $-1/2 < \mu$ and $y \in (-1, 1)$. -/
theorem ultrasphericalDensity_nonneg {μ y : ℝ} (hμ : -1 / 2 < μ) (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    0 ≤ ultrasphericalDensity μ y := by
  rw [ultrasphericalDensity_def]
  have h1 : 0 < Real.Gamma (μ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (μ + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  exact mul_nonneg (div_nonneg h1.le (mul_nonneg (Real.sqrt_nonneg _) h2.le))
    (Real.rpow_nonneg h3 _)

/-- `ultrasphericalMeasure μ` is a probability measure whenever $-1/2 < \mu$. -/
theorem isProbabilityMeasure_ultrasphericalMeasure {μ : ℝ} (hμ : -1 / 2 < μ) :
    MeasureTheory.IsProbabilityMeasure (ultrasphericalMeasure μ) := by
  constructor
  rw [ultrasphericalMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : IntegrableOn (ultrasphericalDensity μ) (Ioo (-1 : ℝ) 1) volume := by
    have h0 := TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := μ + 1 / 2) (by linarith)
    rw [show μ + 1 / 2 - 1 = μ - 1 / 2 by ring] at h0
    exact h0.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun y hy ↦ ultrasphericalDensity_nonneg hμ hy))]
  have hval : ∫ y in Ioo (-1 : ℝ) 1, ultrasphericalDensity μ y = 1 := by
    simp only [ultrasphericalDensity_def]
    rw [integral_const_mul,
      show μ - 1 / 2 = (μ + 1 / 2) - 1 by ring,
      TauCeti.integral_Ioo_one_sub_sq_rpow (by linarith : 0 < μ + 1 / 2),
      ProbabilityTheory.beta, Real.Gamma_one_half_eq,
      show (1 / 2 : ℝ) + (μ + 1 / 2) = μ + 1 by ring]
    set G1 := Real.Gamma (μ + 1)
    set G2 := Real.Gamma (μ + 1 / 2)
    set sp := Real.sqrt Real.pi
    have hG1 : G1 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2 : G2 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hpi : sp ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hG1, hG2, hpi]
  rw [hval, ENNReal.ofReal_one]

/-- `ultrasphericalMeasure μ` is absolutely continuous with respect to Lebesgue measure. -/
theorem ultrasphericalMeasure_absolutelyContinuous (μ : ℝ) :
    ultrasphericalMeasure μ ≪ MeasureTheory.volume :=
  (withDensity_absolutelyContinuous _ _).trans (Measure.restrict_le_self.absolutelyContinuous)

/-- `ultrasphericalMeasure μ` assigns mass $0$ to the complement of $(-1, 1)$. -/
@[simp, grind =]
theorem ultrasphericalMeasure_compl_Ioo (μ : ℝ) :
    ultrasphericalMeasure μ (Set.Ioo (-1 : ℝ) 1)ᶜ = 0 := by
  rw [ultrasphericalMeasure_def, withDensity_apply _ measurableSet_Ioo.compl]
  refine setLIntegral_measure_zero _ _ ?_
  rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]

/-- `ultrasphericalMeasure μ` assigns mass $0$ to the complement of $[-1, 1]$. -/
@[simp, grind =]
theorem ultrasphericalMeasure_compl_Icc (μ : ℝ) :
    ultrasphericalMeasure μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr Ioo_subset_Icc_self)
    (ultrasphericalMeasure_compl_Ioo μ)

/-- `ultrasphericalMeasure μ` has no atoms (`ultrasphericalMeasure μ {x} = 0`). -/
@[simp, grind =]
theorem ultrasphericalMeasure_singleton (μ x : ℝ) :
    ultrasphericalMeasure μ {x} = 0 :=
  (ultrasphericalMeasure_absolutelyContinuous μ) (by simp)

/-- Bochner integral against `ultrasphericalMeasure μ` as a set integral over $(-1, 1)$ for
$-1/2 < \mu$. -/
theorem integral_ultrasphericalMeasure_eq_setIntegral {μ : ℝ} (hμ : -1 / 2 < μ) (g : ℝ → ℝ) :
    ∫ y, g y ∂ultrasphericalMeasure μ =
      ∫ y in Set.Ioo (-1 : ℝ) 1, ultrasphericalDensity μ y * g y := by
  rw [ultrasphericalMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_ultrasphericalDensity μ).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal (ultrasphericalDensity_nonneg hμ hy)]

/-- Bochner integral against `ultrasphericalMeasure μ` as an interval integral on $[-1, 1]$ for
$-1/2 < \mu$. -/
theorem integral_ultrasphericalMeasure_eq_intervalIntegral {μ : ℝ} (hμ : -1 / 2 < μ)
    (g : ℝ → ℝ) :
    ∫ y, g y ∂ultrasphericalMeasure μ =
      (Real.Gamma (μ + 1) / (Real.sqrt Real.pi * Real.Gamma (μ + 1 / 2))) *
        ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ (μ - 1 / 2) * g y := by
  rw [integral_ultrasphericalMeasure_eq_setIntegral hμ,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
  rw [ultrasphericalDensity_def, mul_assoc]

/-- Every function continuous on $[-1, 1]$ is integrable with respect to `ultrasphericalMeasure μ`
for $-1/2 < \mu$. -/
theorem integrable_ultrasphericalMeasure_of_continuousOn {μ : ℝ} (hμ : -1 / 2 < μ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    MeasureTheory.Integrable g (ultrasphericalMeasure μ) := by
  have : IsProbabilityMeasure (ultrasphericalMeasure μ) :=
    isProbabilityMeasure_ultrasphericalMeasure hμ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hae : ∀ᵐ y ∂ultrasphericalMeasure μ, y ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc μ
  have haesm : AEStronglyMeasurable g (ultrasphericalMeasure μ) := by
    refine AEStronglyMeasurable.congr (f := Set.indicator (Icc (-1 : ℝ) 1) g)
      ((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
        (hg.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [hae] with y hy
    simp [hy]
  refine Integrable.of_bound haesm C ?_
  filter_upwards [hae] with y hy
  exact hC y hy

/-- Ultraspherical normalization weight
$\omega_n^\nu = \frac{n + \nu}{\nu}\,\frac{\Gamma(n + 2\nu)}{n!\,\Gamma(2\nu)}$. -/
def ultrasphericalWeight (ν : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + ν) / ν * (Real.Gamma ((n : ℝ) + 2 * ν) / ((n.factorial : ℝ) * Real.Gamma (2 * ν)))

/-- Definitional expansion of `ultrasphericalWeight`. -/
theorem ultrasphericalWeight_def (ν : ℝ) (n : ℕ) :
    ultrasphericalWeight ν n =
      ((n : ℝ) + ν) / ν *
        (Real.Gamma ((n : ℝ) + 2 * ν) / ((n.factorial : ℝ) * Real.Gamma (2 * ν))) := by
  rfl

@[simp, grind =]
theorem ultrasphericalWeight_zero {ν : ℝ} (hν : 0 < ν) : ultrasphericalWeight ν 0 = 1 := by
  rw [ultrasphericalWeight_def]
  simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul]
  rw [div_self hν.ne', div_self (Real.Gamma_pos_of_pos (by linarith)).ne', mul_one]

/-- Degree-one normalization weight $\omega_1^\nu = 2\nu + 2$ for $0 < \nu$. -/
theorem ultrasphericalWeight_one {ν : ℝ} (hν : 0 < ν) :
    ultrasphericalWeight ν 1 = 2 * ν + 2 := by
  rw [ultrasphericalWeight_def]
  simp only [Nat.cast_one, Nat.factorial_one, one_mul]
  rw [show (1 : ℝ) + 2 * ν = 2 * ν + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hG : Real.Gamma (2 * ν) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hν.ne', hG]
  ring

/-- Bridge relating `ultrasphericalWeight` and `C_n^ν(1)` for $0 < \nu$:
$\omega_n^\nu = \frac{n + \nu}{\nu}\,C_n^\nu(1)$. -/
theorem ultrasphericalWeight_eq_mul_eval_one_gegenbauerPoly {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    ultrasphericalWeight ν n = ((n : ℝ) + ν) / ν * (Polynomial.gegenbauerPoly ℝ ν n).eval 1 := by
  rw [ultrasphericalWeight_def, Polynomial.eval_one_gegenbauerPoly_eq_gamma hν n]

/-- Strict positivity $0 < \omega_n^\nu$ for $0 < \nu$ and all $n \in \mathbb{N}$. -/
theorem ultrasphericalWeight_pos {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    0 < ultrasphericalWeight ν n := by
  rw [ultrasphericalWeight_eq_mul_eval_one_gegenbauerPoly hν n]
  exact mul_pos (div_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) hν)
    (Polynomial.eval_one_gegenbauerPoly_pos hν n)

/-- Product identity $\omega_n^\nu W_n^\nu(x) = \frac{n + \nu}{\nu}\,C_n^\nu(x)$ for $0 < \nu$. -/
theorem ultrasphericalWeight_mul_eval_ultrasphericalW {ν : ℝ} (hν : 0 < ν) (n : ℕ) (x : ℝ) :
    ultrasphericalWeight ν n * (ultrasphericalW ν n).eval x =
      ((n : ℝ) + ν) / ν * (Polynomial.gegenbauerPoly ℝ ν n).eval x := by
  rw [ultrasphericalWeight_eq_mul_eval_one_gegenbauerPoly hν n,
    eval_ultrasphericalW_eq_div_gegenbauerPoly hν n x, mul_assoc,
    mul_div_cancel₀ _ (Polynomial.eval_one_gegenbauerPoly_pos hν n).ne']

/-- Orthogonality of distinct Bochner-normalized ultraspherical polynomials in $L^2(G_\nu)$ for
$0 < \nu$. -/
theorem integral_ultrasphericalW_mul_eq_zero {ν : ℝ} (hν : 0 < ν) {m n : ℕ} (hmn : m ≠ n) :
    ∫ x, (ultrasphericalW ν m).eval x * (ultrasphericalW ν n).eval x ∂ultrasphericalMeasure ν =
      0 := by
  rw [integral_ultrasphericalMeasure_eq_intervalIntegral (by linarith)]
  have hcongr : (fun y : ℝ ↦ (1 - y ^ 2) ^ (ν - 1 / 2) *
      ((ultrasphericalW ν m).eval y * (ultrasphericalW ν n).eval y)) =
      fun y ↦ ((Polynomial.gegenbauerPoly ℝ ν m).eval 1 *
          (Polynomial.gegenbauerPoly ℝ ν n).eval 1)⁻¹ *
        ((1 - y ^ 2) ^ (ν - 1 / 2) *
          (Polynomial.gegenbauerPoly ℝ ν m).eval y *
          (Polynomial.gegenbauerPoly ℝ ν n).eval y) := by
    ext y
    rw [eval_ultrasphericalW_eq_div_gegenbauerPoly hν m y,
      eval_ultrasphericalW_eq_div_gegenbauerPoly hν n y]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    Polynomial.integral_gegenbauerPoly_mul_eq_zero hν hmn, mul_zero, mul_zero]

/-- Squared $L^2(G_\nu)$ norm of $W_n^\nu$ ($0 < \nu$):
$\int W_n^\nu(x)^2\,G_\nu(\mathrm{d}x) = (\omega_n^\nu)^{-1}$. -/
theorem integral_ultrasphericalW_sq {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    ∫ x, ((ultrasphericalW ν n).eval x) ^ 2 ∂ultrasphericalMeasure ν =
      (ultrasphericalWeight ν n)⁻¹ := by
  rw [integral_ultrasphericalMeasure_eq_intervalIntegral (by linarith)]
  have hcongr : (fun y : ℝ ↦ (1 - y ^ 2) ^ (ν - 1 / 2) * ((ultrasphericalW ν n).eval y) ^ 2) =
      fun y ↦ (((Polynomial.gegenbauerPoly ℝ ν n).eval 1) ^ 2)⁻¹ *
        ((1 - y ^ 2) ^ (ν - 1 / 2) * ((Polynomial.gegenbauerPoly ℝ ν n).eval y) ^ 2) := by
    ext y
    rw [eval_ultrasphericalW_eq_div_gegenbauerPoly hν n y]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul, Polynomial.integral_gegenbauerPoly_sq hν n,
    Polynomial.eval_one_gegenbauerPoly_eq_gamma hν n, ultrasphericalWeight_def,
    Real.Gamma_add_one hν.ne']
  have hdup := Real.Gamma_mul_Gamma_add_half ν
  set Gν := Real.Gamma ν
  set Ghalf := Real.Gamma (ν + 1 / 2)
  set G2ν := Real.Gamma (2 * ν)
  set Gn2ν := Real.Gamma ((n : ℝ) + 2 * ν)
  set p2 := (2 : ℝ) ^ (1 - 2 * ν)
  set sp := Real.sqrt Real.pi
  have hpi_sq : Real.pi = sp ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
  rw [hpi_sq]
  have hGν : Gν ≠ 0 := (Real.Gamma_pos_of_pos hν).ne'
  have hGhalf : Ghalf ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2ν : G2ν ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGn2ν : Gn2ν ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hnν : (n : ℝ) + ν ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpi : sp ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hν.ne', hGν, hGhalf, hG2ν, hGn2ν, hnf, hnν, hpi]
  linear_combination -hdup

/-- Kronecker-delta $L^2(G_\nu)$ orthogonality identity for $W_m^\nu$ and $W_n^\nu$ ($0 < \nu$). -/
theorem integral_ultrasphericalW_mul {ν : ℝ} (hν : 0 < ν) (m n : ℕ) :
    ∫ x, (ultrasphericalW ν m).eval x * (ultrasphericalW ν n).eval x ∂ultrasphericalMeasure ν =
      if m = n then (ultrasphericalWeight ν n)⁻¹ else 0 := by
  split_ifs with hmn
  · subst hmn
    simpa only [sq] using integral_ultrasphericalW_sq hν m
  · exact integral_ultrasphericalW_mul_eq_zero hν hmn

/-! ### 3. Ultraspherical Poisson kernel -/

private lemma summable_eval_one_gegenbauer_pow (ν : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ (Polynomial.gegenbauerPoly ℝ ν k).eval 1 * r ^ k) := by
  have hball : -r ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg hr0]
    exact ENNReal.ofReal_lt_one.mpr hr1
  refine ((Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -(2 * ν))).hasSum
    hball).summable.congr fun k ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    Polynomial.eval_one_gegenbauerPoly]
  have hneg := Ring.choose_neg (2 * ν) k
  rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast] at hneg
  rw [hneg, neg_eq_neg_one_mul r, mul_pow,
    show 2 * ν + (k : ℝ) - 1 = (k : ℝ) + 2 * ν - 1 by ring]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination (Ring.choose ((k : ℝ) + 2 * ν - 1) k * r ^ k) * hsign

private lemma summable_succ_mul_eval_one_gegenbauer_pow {ν r : ℝ} (hν : 0 < ν)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) *
      (Polynomial.gegenbauerPoly ℝ ν (k + 1)).eval 1 * r ^ k) := by
  refine ((summable_eval_one_gegenbauer_pow (ν + 1 / 2) hr0 hr1).mul_left (2 * ν)).congr fun k ↦ ?_
  rw [Polynomial.eval_one_gegenbauerPoly_eq_gamma hν (k + 1),
    Polynomial.eval_one_gegenbauerPoly_eq_gamma (show 0 < ν + 1 / 2 by linarith) k,
    show 2 * (ν + 1 / 2) = 2 * ν + 1 by ring, Real.Gamma_add_one (by linarith),
    show (k : ℝ) + (2 * ν + 1) = ((k + 1 : ℕ) : ℝ) + 2 * ν by push_cast; ring,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero, (by positivity : ((k : ℝ) + 1) ≠ 0),
    (Real.Gamma_pos_of_pos (by linarith : 0 < 2 * ν)).ne', hν.ne']

/-- Coefficient summability $\sum_{n=0}^\infty \omega_n^\nu r^n < \infty$ for $0 < \nu$ and
$0 \le r < 1$. -/
theorem summable_ultrasphericalWeight_mul_pow {ν r : ℝ} (hν : 0 < ν) (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ultrasphericalWeight ν n * r ^ n) := by
  have h1 := summable_eval_one_gegenbauer_pow ν hr0 hr1
  have h2 : Summable (fun n : ℕ ↦ (n : ℝ) * (Polynomial.gegenbauerPoly ℝ ν n).eval 1 * r ^ n) := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_succ_mul_eval_one_gegenbauer_pow hν hr0 hr1).mul_left r).congr fun k ↦ by
      rw [Nat.cast_add, Nat.cast_one, pow_succ]; ring
  refine (h1.add (h2.mul_left ν⁻¹)).congr fun n ↦ ?_
  rw [ultrasphericalWeight_eq_mul_eval_one_gegenbauerPoly hν n]
  field_simp [hν.ne']; ring

/-- **Ultraspherical Poisson kernel** (`HasSum` form): for $0 < \nu$, $x \in [-1, 1]$, and
$r \in (-1, 1)$,
$\sum_{n=0}^\infty \omega_n^\nu r^n W_n^\nu(x) = \frac{1 - r^2}{(1 - 2rx + r^2)^{\nu + 1}}$. -/
theorem hasSum_ultraspherical_poissonKernel {ν x r : ℝ} (hν : 0 < ν)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ ultrasphericalWeight ν n * r ^ n * (ultrasphericalW ν n).eval x)
      ((1 - r ^ 2) / (1 - 2 * r * x + r ^ 2) ^ (ν + 1)) := by
  have hr_abs : |r| < 1 := abs_lt.mpr hr
  set R : ℝ := (|r| + 1) / 2 with hR_def
  have hR0 : 0 < R := by rw [hR_def]; positivity
  have hR1 : R < 1 := by rw [hR_def]; linarith
  have hrR : r ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, hR_def]; linarith
  let g' : ℕ → ℝ → ℝ := fun k u ↦ (k : ℝ) * (Polynomial.gegenbauerPoly ℝ ν k).eval x * u ^ (k - 1)
  let bnd : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | m + 1 => ((m : ℝ) + 1) * (Polynomial.gegenbauerPoly ℝ ν (m + 1)).eval 1 * R ^ m
  have hbnd : Summable bnd := (summable_nat_add_iff 1).mp <|
    summable_succ_mul_eval_one_gegenbauer_pow hν hR0.le hR1
  have hg_le : ∀ k w, w ∈ Metric.ball (0 : ℝ) R → ‖g' k w‖ ≤ bnd k := by
    intro k w hw; rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hw
    cases k with
    | zero => simp [g', bnd]
    | succ m =>
      dsimp only [g', bnd]
      rw [Nat.add_sub_cancel, Nat.cast_succ, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (Polynomial.abs_gegenbauerPoly_eval_le_eval_one hν (m + 1) hx)
          (by positivity))
        (pow_le_pow_left₀ (abs_nonneg w) hw.le m) (by positivity)
        (mul_nonneg (by positivity) (Polynomial.eval_one_gegenbauerPoly_pos hν (m + 1)).le)
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℝ) R) (y₀ := 0) hbnd
    Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
    (fun k w _ ↦ ((hasDerivAt_pow k w).const_mul
      ((Polynomial.gegenbauerPoly ℝ ν k).eval x)).congr_deriv (by dsimp only [g']; ring))
    hg_le (Metric.mem_ball_self hR0)
    ((Polynomial.hasSum_gegenbauerPoly_mul_pow hν hx (by simp : |(0 : ℝ)| < 1)).summable) hrR
  have hQ_pos : ∀ u : ℝ, |u| < 1 → 0 < 1 - 2 * x * u + u ^ 2 := fun u hu ↦ by
    have hxu : x * u ≤ |u| := (le_abs_self _).trans <| by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (abs_le.mpr hx) (abs_nonneg u)).trans_eq (one_mul _)
    have hsq : (1 - |u|) ^ 2 = 1 - 2 * |u| + u ^ 2 := by rw [sub_sq, sq_abs]; ring
    nlinarith [sq_pos_of_pos (sub_pos.mpr hu)]
  have hev_eq : (fun u : ℝ ↦ ∑' k : ℕ, (Polynomial.gegenbauerPoly ℝ ν k).eval x * u ^ k) =ᶠ[𝓝 r]
      fun u ↦ (1 - 2 * x * u + u ^ 2) ^ (-ν) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hrR] with u hu
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
    exact Polynomial.tsum_gegenbauerPoly_mul_pow hν hx (hu.trans hR1)
  have hd_rhs : HasDerivAt (fun u : ℝ ↦ (1 - 2 * x * u + u ^ 2) ^ (-ν))
      ((-ν) * (1 - 2 * x * r + r ^ 2) ^ (-ν - 1) * (-2 * x + 2 * r)) r := by
    have hqd : HasDerivAt (fun u : ℝ ↦ 1 - 2 * x * u + u ^ 2) (-2 * x + 2 * r) r :=
      (((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id r).const_mul (2 * x))).add
        (hasDerivAt_pow 2 r)).congr_deriv (by ring)
    exact (hqd.rpow_const (Or.inl (hQ_pos r hr_abs).ne')).congr_deriv (by ring)
  have hderiv_val : ∑' k : ℕ, g' k r =
      (-ν) * (1 - 2 * x * r + r ^ 2) ^ (-ν - 1) * (-2 * x + 2 * r) :=
    (hd_tsum.congr_of_eventuallyEq hev_eq.symm).unique hd_rhs
  have hg'_sum : HasSum (fun k ↦ g' k r)
      ((-ν) * (1 - 2 * x * r + r ^ 2) ^ (-ν - 1) * (-2 * x + 2 * r)) :=
    hderiv_val ▸ (Summable.of_norm_bounded hbnd fun k ↦ hg_le k r hrR).hasSum
  have hr_g' : HasSum (fun n : ℕ ↦ (n : ℝ) * (Polynomial.gegenbauerPoly ℝ ν n).eval x * r ^ n)
      (r * ((-ν) * (1 - 2 * x * r + r ^ 2) ^ (-ν - 1) * (-2 * x + 2 * r))) := by
    refine (hg'_sum.mul_left r).congr_fun fun n ↦ ?_
    rcases n with _ | m
    · simp [g']
    · dsimp only [g']
      rw [Nat.add_sub_cancel, pow_succ]
      ring
  have hS0 := Polynomial.hasSum_gegenbauerPoly_mul_pow hν hx hr_abs
  have hcomb := hS0.add (hr_g'.mul_left ν⁻¹)
  refine (hcomb.congr_fun fun n ↦ ?_).trans_eq ?_
  · rw [show ultrasphericalWeight ν n * r ^ n * (ultrasphericalW ν n).eval x =
      (ultrasphericalWeight ν n * (ultrasphericalW ν n).eval x) * r ^ n by ring,
      ultrasphericalWeight_mul_eval_ultrasphericalW hν n x]
    field_simp [hν.ne']; ring
  · have hQr : 0 < 1 - 2 * r * x + r ^ 2 := by
      rw [show 1 - 2 * r * x + r ^ 2 = 1 - 2 * x * r + r ^ 2 by ring]
      exact hQ_pos r hr_abs
    rw [show 1 - 2 * x * r + r ^ 2 = 1 - 2 * r * x + r ^ 2 by ring]
    have hP : (1 - 2 * r * x + r ^ 2) ^ (ν + 1) ≠ 0 :=
      (Real.rpow_pos_of_pos hQr (ν + 1)).ne'
    have h1 : (1 - 2 * r * x + r ^ 2) ^ (-ν) =
        (1 - 2 * r * x + r ^ 2) / (1 - 2 * r * x + r ^ 2) ^ (ν + 1) := by
      rw [eq_div_iff hP, ← Real.rpow_add hQr,
        show -ν + (ν + 1) = 1 by ring, Real.rpow_one]
    have h2 : (1 - 2 * r * x + r ^ 2) ^ (-ν - 1) =
        1 / (1 - 2 * r * x + r ^ 2) ^ (ν + 1) := by
      rw [show -ν - 1 = -(ν + 1) by ring, Real.rpow_neg hQr.le, one_div]
    rw [h1, h2]
    congr 1
    field_simp [hν.ne', hP]
    ring

/-- **Ultraspherical Poisson kernel** (`tsum` form): for $0 < \nu$, $x \in [-1, 1]$, and
$r \in (-1, 1)$,
$\sum_{n=0}^\infty \omega_n^\nu r^n W_n^\nu(x) = \frac{1 - r^2}{(1 - 2rx + r^2)^{\nu + 1}}$. -/
theorem tsum_ultraspherical_poissonKernel {ν x r : ℝ} (hν : 0 < ν)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    ∑' n : ℕ, ultrasphericalWeight ν n * r ^ n * (ultrasphericalW ν n).eval x =
      (1 - r ^ 2) / (1 - 2 * r * x + r ^ 2) ^ (ν + 1) :=
  (hasSum_ultraspherical_poissonKernel hν hx hr).tsum_eq

/-! ### 4. Sonine probability measure $H_\nu^\lambda$ and Sonine's first finite Bessel integral -/

/-- Density of the Sonine Beta-type law $H_\nu^\lambda$ on $(0, 1)$:
$\frac{2\,\Gamma(\lambda + 1/2)}{\Gamma(\nu + 1/2)\,\Gamma(\lambda - \nu)}
u^{2\nu} (1 - u^2)^{\lambda - \nu - 1}$. -/
def sonineDensity (ν lam u : ℝ) : ℝ :=
  (2 * Real.Gamma (lam + 1 / 2) / (Real.Gamma (ν + 1 / 2) * Real.Gamma (lam - ν))) *
    u ^ (2 * ν) * (1 - u ^ 2) ^ (lam - ν - 1)

/-- Definitional expansion of `sonineDensity`. -/
theorem sonineDensity_def (ν lam u : ℝ) :
    sonineDensity ν lam u =
      (2 * Real.Gamma (lam + 1 / 2) / (Real.Gamma (ν + 1 / 2) * Real.Gamma (lam - ν))) *
        u ^ (2 * ν) * (1 - u ^ 2) ^ (lam - ν - 1) := by
  rfl

/-- The Sonine Beta-type measure $H_\nu^\lambda$ on $\mathbb{R}$, supported on $(0, 1)$ with
density `sonineDensity ν lam`. -/
def sonineMeasure (ν lam : ℝ) : MeasureTheory.Measure ℝ :=
  (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
    (fun u ↦ ENNReal.ofReal (sonineDensity ν lam u))

/-- Definitional expansion of `sonineMeasure`. -/
theorem sonineMeasure_def (ν lam : ℝ) :
    sonineMeasure ν lam =
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
        (fun u ↦ ENNReal.ofReal (sonineDensity ν lam u)) := by
  rfl

private lemma measurable_sonineDensity (ν lam : ℝ) : Measurable (sonineDensity ν lam) := by
  unfold sonineDensity
  exact (measurable_const.mul (measurable_id.pow_const _)).mul
    ((continuous_const.sub (continuous_pow 2)).measurable.pow_const _)

/-- Nonnegativity of `sonineDensity ν lam u` for $-1/2 < \nu < \lambda$ and $u \in (0, 1)$. -/
theorem sonineDensity_nonneg {ν lam u : ℝ} (hν : -1 / 2 < ν) (hlam : ν < lam)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ sonineDensity ν lam u := by
  rw [sonineDensity_def]
  have h1 : 0 < Real.Gamma (lam + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (ν + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.Gamma (lam - ν) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 ≤ u ^ (2 * ν) := Real.rpow_nonneg hu.1.le _
  have h5 : 0 ≤ (1 - u ^ 2) ^ (lam - ν - 1) := Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _
  positivity

private lemma integrableOn_rpow_mul_one_sub_sq_rpow {q b : ℝ} (hq : -1 < q) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ u ^ q * (1 - u ^ 2) ^ (b - 1)) (Ioo 0 1) volume := by
  set a := (q + 1) / 2
  have ha : 0 < a := by dsimp only [a]; linarith
  have himg : (fun u : ℝ ↦ u ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext t; simp only [mem_image, Set.mem_Ioo]
    refine ⟨fun ⟨u, ⟨hu0, hu1⟩, hut⟩ ↦ hut ▸ ⟨by positivity, by nlinarith⟩,
      fun ⟨ht0, ht1⟩ ↦ ⟨Real.sqrt t, ⟨Real.sqrt_pos.mpr ht0, ?_⟩, Real.sq_sqrt ht0.le⟩⟩
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht0.le ht1
  have hinj : InjOn (fun u : ℝ ↦ u ^ 2) (Ioo (0 : ℝ) 1) := fun u hu v hv huv ↦ by
    nlinarith [sq_nonneg (u - v), hu.1, hv.1]
  have hbeta_int : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1))
      ((fun u : ℝ ↦ u ^ 2) '' Ioo (0 : ℝ) 1) volume := by
    rw [himg]; exact TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb⟩
  have hcomp := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun u _ ↦ (hasDerivAt_pow 2 u).hasDerivWithinAt) hinj
    (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1))).mp hbeta_int
  refine IntegrableOn.congr_fun (hcomp.const_mul 2⁻¹) (fun u hu ↦ ?_) measurableSet_Ioo
  have hu0 : 0 < u := hu.1
  have hpow : u * (u ^ 2) ^ (a - 1) = u ^ q := by
    rw [← Real.rpow_two, ← Real.rpow_mul hu0.le]
    nth_rw 1 [← Real.rpow_one u]
    rw [← Real.rpow_add hu0]; congr 1; dsimp only [a]; ring
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one, smul_eq_mul,
    abs_of_pos (mul_pos two_pos hu0)]
  linear_combination (1 - u ^ 2) ^ (b - 1) * hpow

private lemma setIntegral_rpow_mul_one_sub_sq_rpow {q b : ℝ} (hq : -1 < q) (hb : 0 < b) :
    ∫ u in Ioo (0 : ℝ) 1, u ^ q * (1 - u ^ 2) ^ (b - 1) =
      ProbabilityTheory.beta ((q + 1) / 2) b / 2 := by
  set a := (q + 1) / 2
  have ha : 0 < a := by dsimp only [a]; linarith
  have himg : (fun u : ℝ ↦ u ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext t; simp only [mem_image, Set.mem_Ioo]
    refine ⟨fun ⟨u, ⟨hu0, hu1⟩, hut⟩ ↦ hut ▸ ⟨by positivity, by nlinarith⟩,
      fun ⟨ht0, ht1⟩ ↦ ⟨Real.sqrt t, ⟨Real.sqrt_pos.mpr ht0, ?_⟩, Real.sq_sqrt ht0.le⟩⟩
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht0.le ht1
  have hinj : InjOn (fun u : ℝ ↦ u ^ 2) (Ioo (0 : ℝ) 1) := fun u hu v hv huv ↦ by
    nlinarith [sq_nonneg (u - v), hu.1, hv.1]
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u _ ↦ (hasDerivAt_pow 2 u).hasDerivWithinAt) hinj
    (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1))
  rw [himg, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow ha hb] at hsub
  have hcongr : ∫ u in Ioo (0 : ℝ) 1, |((2 : ℕ) : ℝ) * u ^ (2 - 1)| •
        ((u ^ 2) ^ (a - 1) * (1 - u ^ 2) ^ (b - 1)) =
      2 * ∫ u in Ioo (0 : ℝ) 1, u ^ q * (1 - u ^ 2) ^ (b - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : 0 < u := hu.1
    have hpow : u * (u ^ 2) ^ (a - 1) = u ^ q := by
      rw [← Real.rpow_two, ← Real.rpow_mul hu0.le]
      nth_rw 1 [← Real.rpow_one u]
      rw [← Real.rpow_add hu0]; congr 1; dsimp only [a]; ring
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one, smul_eq_mul,
      abs_of_pos (mul_pos two_pos hu0)]
    linear_combination 2 * (1 - u ^ 2) ^ (b - 1) * hpow
  rw [hcongr] at hsub
  linarith

/-- `sonineMeasure ν lam` is a probability measure whenever $-1/2 < \nu < \lambda$. -/
theorem isProbabilityMeasure_sonineMeasure {ν lam : ℝ} (hν : -1 / 2 < ν) (hlam : ν < lam) :
    MeasureTheory.IsProbabilityMeasure (sonineMeasure ν lam) := by
  constructor
  rw [sonineMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : IntegrableOn (sonineDensity ν lam) (Ioo (0 : ℝ) 1) volume := by
    have h0 := integrableOn_rpow_mul_one_sub_sq_rpow (q := 2 * ν) (b := lam - ν)
      (by linarith) (by linarith)
    exact IntegrableOn.congr_fun
      (h0.const_mul
        (2 * Real.Gamma (lam + 1 / 2) / (Real.Gamma (ν + 1 / 2) * Real.Gamma (lam - ν))))
      (fun u _ ↦ by rw [sonineDensity_def, mul_assoc]) measurableSet_Ioo
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun u hu ↦ sonineDensity_nonneg hν hlam hu))]
  have hval : ∫ u in Ioo (0 : ℝ) 1, sonineDensity ν lam u = 1 := by
    have hcongr : ∫ u in Ioo (0 : ℝ) 1, sonineDensity ν lam u =
        (2 * Real.Gamma (lam + 1 / 2) / (Real.Gamma (ν + 1 / 2) * Real.Gamma (lam - ν))) *
          ∫ u in Ioo (0 : ℝ) 1, u ^ (2 * ν) * (1 - u ^ 2) ^ (lam - ν - 1) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by rw [sonineDensity_def, mul_assoc]
    rw [hcongr, setIntegral_rpow_mul_one_sub_sq_rpow (by linarith) (by linarith : 0 < lam - ν),
      ProbabilityTheory.beta, show (2 * ν + 1) / 2 = ν + 1 / 2 by ring,
      show ν + 1 / 2 + (lam - ν) = lam + 1 / 2 by ring]
    set Gl := Real.Gamma (lam + 1 / 2)
    set Gv := Real.Gamma (ν + 1 / 2)
    set Gd := Real.Gamma (lam - ν)
    have hGl : Gl ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGv : Gv ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGd : Gd ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hGl, hGv, hGd]
  rw [hval, ENNReal.ofReal_one]

/-- `sonineMeasure ν lam` assigns mass $0$ to the complement of $(0, 1)$. -/
@[simp, grind =]
theorem sonineMeasure_compl_Ioo (ν lam : ℝ) :
    sonineMeasure ν lam (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
  rw [sonineMeasure_def, withDensity_apply _ measurableSet_Ioo.compl]
  refine setLIntegral_measure_zero _ _ ?_
  rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]

/-- `sonineMeasure ν lam` assigns mass $0$ to the complement of $[0, 1]$. -/
@[simp, grind =]
theorem sonineMeasure_compl_Icc (ν lam : ℝ) :
    sonineMeasure ν lam (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr Ioo_subset_Icc_self) (sonineMeasure_compl_Ioo ν lam)

/-- Bochner integral against `sonineMeasure ν lam` as a set integral over $(0, 1)$ for
$-1/2 < \nu < \lambda$. -/
theorem integral_sonineMeasure_eq_setIntegral {ν lam : ℝ} (hν : -1 / 2 < ν) (hlam : ν < lam)
    (g : ℝ → ℝ) :
    ∫ u, g u ∂sonineMeasure ν lam =
      ∫ u in Set.Ioo (0 : ℝ) 1, sonineDensity ν lam u * g u := by
  rw [sonineMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_sonineDensity ν lam).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal (sonineDensity_nonneg hν hlam hu)]

/-- Bochner integral against `sonineMeasure ν lam` as an interval integral on $[0, 1]$ for
$-1/2 < \nu < \lambda$. -/
theorem integral_sonineMeasure_eq_intervalIntegral {ν lam : ℝ} (hν : -1 / 2 < ν)
    (hlam : ν < lam) (g : ℝ → ℝ) :
    ∫ u, g u ∂sonineMeasure ν lam =
      (2 * Real.Gamma (lam + 1 / 2) / (Real.Gamma (ν + 1 / 2) * Real.Gamma (lam - ν))) *
        ∫ u in (0 : ℝ)..1, u ^ (2 * ν) * (1 - u ^ 2) ^ (lam - ν - 1) * g u := by
  rw [integral_sonineMeasure_eq_setIntegral hν hlam,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  rw [sonineDensity_def]; ring

/-- Every function continuous on $[0, 1]$ is integrable with respect to `sonineMeasure ν lam` for
$-1/2 < \nu < \lambda$. -/
theorem integrable_sonineMeasure_of_continuousOn {ν lam : ℝ} (hν : -1 / 2 < ν) (hlam : ν < lam)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    MeasureTheory.Integrable g (sonineMeasure ν lam) := by
  have : IsProbabilityMeasure (sonineMeasure ν lam) := isProbabilityMeasure_sonineMeasure hν hlam
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hae : ∀ᵐ u ∂sonineMeasure ν lam, u ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]; exact sonineMeasure_compl_Icc ν lam
  have haesm : AEStronglyMeasurable g (sonineMeasure ν lam) := by
    refine AEStronglyMeasurable.congr (f := Set.indicator (Icc (0 : ℝ) 1) g)
      ((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
        (hg.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [hae] with u hu
    simp [hu]
  refine Integrable.of_bound haesm C ?_
  filter_upwards [hae] with u hu
  exact hC u hu

/-- Real power moments of `sonineMeasure ν lam`: for $-1/2 < \nu < \lambda$ and $-2\nu - 1 < p$,
$\int u^p\,H_\nu^\lambda(\mathrm{d}u) =
\frac{\Gamma(\lambda + 1/2)\,\Gamma(\nu + (p + 1)/2)}{\Gamma(\nu + 1/2)\,
\Gamma(\lambda + (p + 1)/2)}$. -/
theorem integral_rpow_sonineMeasure {ν lam p : ℝ} (hν : -1 / 2 < ν) (hlam : ν < lam)
    (hp : -2 * ν - 1 < p) :
    ∫ u, u ^ p ∂sonineMeasure ν lam =
      (Real.Gamma (lam + 1 / 2) * Real.Gamma (ν + (p + 1) / 2)) /
        (Real.Gamma (ν + 1 / 2) * Real.Gamma (lam + (p + 1) / 2)) := by
  rw [integral_sonineMeasure_eq_setIntegral hν hlam]
  have hcongr : ∫ u in Ioo (0 : ℝ) 1, sonineDensity ν lam u * u ^ p =
      (2 * Real.Gamma (lam + 1 / 2) / (Real.Gamma (ν + 1 / 2) * Real.Gamma (lam - ν))) *
        ∫ u in Ioo (0 : ℝ) 1, u ^ (2 * ν + p) * (1 - u ^ 2) ^ (lam - ν - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [sonineDensity_def, mul_right_comm _ ((1 - u ^ 2) ^ (lam - ν - 1)),
      mul_assoc _ (u ^ (2 * ν)), ← Real.rpow_add hu.1]
    ring
  rw [hcongr, setIntegral_rpow_mul_one_sub_sq_rpow (by linarith) (by linarith : 0 < lam - ν),
    ProbabilityTheory.beta, show (2 * ν + p + 1) / 2 = ν + (p + 1) / 2 by ring,
    show ν + (p + 1) / 2 + (lam - ν) = lam + (p + 1) / 2 by ring]
  set Gl := Real.Gamma (lam + 1 / 2)
  set Gv := Real.Gamma (ν + 1 / 2)
  set Gd := Real.Gamma (lam - ν)
  set Gvp := Real.Gamma (ν + (p + 1) / 2)
  set Glp := Real.Gamma (lam + (p + 1) / 2)
  have hGv : Gv ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGd : Gd ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGlp : Glp ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hGv, hGd, hGlp]

/-- Even-power moments $\int u^{2j}\,H_\nu^\lambda(\mathrm{d}u)$ for $-1/2 < \nu < \lambda$. -/
theorem integral_pow_even_sonineMeasure {ν lam : ℝ} (hν : -1 / 2 < ν) (hlam : ν < lam) (j : ℕ) :
    ∫ u, u ^ (2 * j) ∂sonineMeasure ν lam =
      (Real.Gamma (lam + 1 / 2) * Real.Gamma (ν + (j : ℝ) + 1 / 2)) /
        (Real.Gamma (ν + 1 / 2) * Real.Gamma (lam + (j : ℝ) + 1 / 2)) := by
  have heq : ∫ u, u ^ (2 * j) ∂sonineMeasure ν lam =
      ∫ u, u ^ ((2 * j : ℕ) : ℝ) ∂sonineMeasure ν lam := by
    refine integral_congr_ae ?_
    have hae : ∀ᵐ u ∂sonineMeasure ν lam, u ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_iff]; exact sonineMeasure_compl_Ioo ν lam
    filter_upwards [hae] with u _
    rw [Real.rpow_natCast]
  rw [heq, integral_rpow_sonineMeasure hν hlam (by linarith [Nat.cast_nonneg (α := ℝ) (2 * j)]),
    show (((2 * j : ℕ) : ℝ) + 1) / 2 = (j : ℝ) + 1 / 2 by push_cast; ring, ← add_assoc,
    ← add_assoc]

/-- Normalized entire Bessel function $\Lambda_\mu(t) = \Gamma(\mu + 1)\,\tilde{J}_\mu(t^2)$,
satisfying $\Lambda_\mu(0) = 1$ for $\mu > -1$ and
$\Lambda_\mu(t) = \Gamma(\mu + 1)\,J_\mu(t)\,(t / 2)^{-\mu}$ for $t > 0$. -/
def normalizedBesselLambda (μ t : ℝ) : ℝ :=
  Real.Gamma (μ + 1) * Real.besselJOrderReduced μ (t ^ 2)

/-- Definitional expansion of `normalizedBesselLambda`. -/
theorem normalizedBesselLambda_def (μ t : ℝ) :
    normalizedBesselLambda μ t = Real.Gamma (μ + 1) * Real.besselJOrderReduced μ (t ^ 2) := by
  rfl

/-- Normalization at the origin: $\Lambda_\mu(0) = 1$ for $-1 < \mu$. -/
@[simp, grind =]
theorem normalizedBesselLambda_zero {μ : ℝ} (hμ : -1 < μ) :
    normalizedBesselLambda μ 0 = 1 := by
  rw [normalizedBesselLambda_def, zero_pow two_ne_zero, Real.besselJOrderReduced_zero,
    mul_inv_cancel₀ (Real.Gamma_pos_of_pos (by linarith)).ne']

/-- Positive-argument expression $\Lambda_\mu(t) = \Gamma(\mu + 1)\,J_\mu(t)\,(t / 2)^{-\mu}$
for $0 < t$. -/
theorem normalizedBesselLambda_of_pos (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    normalizedBesselLambda μ t = Real.Gamma (μ + 1) * Real.besselJ μ t * (t / 2) ^ (-μ) := by
  have ht2 : 0 < t / 2 := half_pos ht
  rw [normalizedBesselLambda_def, Real.besselJ_eq_rpow_mul_besselJOrderReduced]
  have hcancel : (t / 2) ^ μ * (t / 2) ^ (-μ) = 1 := by
    rw [← Real.rpow_add ht2, add_neg_cancel, Real.rpow_zero]
  linear_combination -Real.Gamma (μ + 1) * Real.besselJOrderReduced μ (t ^ 2) * hcancel

/-- Continuity of $t \mapsto \Lambda_\mu(t)$ on $\mathbb{R}$. -/
theorem continuous_normalizedBesselLambda (μ : ℝ) : Continuous (normalizedBesselLambda μ) := by
  have hfun : normalizedBesselLambda μ =
      fun t : ℝ ↦ Real.Gamma (μ + 1) * Real.besselJOrderReduced μ (t ^ 2) :=
    funext (normalizedBesselLambda_def μ)
  rw [hfun]
  exact continuous_const.mul ((Real.contDiff_besselJOrderReduced μ).continuous.comp
    (continuous_pow 2))

private lemma hasSum_normalizedBesselLambda (μ t : ℝ) :
    HasSum (fun j : ℕ ↦
        Real.Gamma (μ + 1) * ((-1 : ℝ) ^ j * (t / 2) ^ (2 * j) /
          ((j.factorial : ℝ) * Real.Gamma (μ + 1 + (j : ℝ)))))
      (normalizedBesselLambda μ t) := by
  have h0 := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (μ + 1) (-((t / 2) ^ 2))
  have hre : (Complex.regularizedHGFun 0 {((μ + 1 : ℝ) : ℂ)} ((-((t / 2) ^ 2) : ℝ) : ℂ)).re =
      Real.besselJOrderReduced μ (t ^ 2) := by
    rw [Real.besselJOrderReduced_def]
    congr 2
    · congr 1; push_cast; ring
    · push_cast; ring
  rw [hre] at h0
  rw [normalizedBesselLambda_def]
  refine (h0.mul_left (Real.Gamma (μ + 1))).congr_fun fun j ↦ ?_
  congr 1
  rw [show (-((t / 2) ^ 2)) ^ j = (-1 : ℝ) ^ j * (t / 2) ^ (2 * j) by
    rw [show -((t / 2) ^ 2) = (-1 : ℝ) * (t / 2) ^ 2 by ring, mul_pow, ← pow_mul]]

/-- **Sonine's first finite integral for the Bessel function**: for $0 < \nu < \lambda$ and
$t \in \mathbb{R}$,
$\Lambda_{\lambda - 1/2}(t) = \int \Lambda_{\nu - 1/2}(u t)\,H_\nu^\lambda(\mathrm{d}u)$. -/
theorem sonine_bessel_integral {ν lam : ℝ} (hν : 0 < ν) (hlam : ν < lam) (t : ℝ) :
    normalizedBesselLambda (lam - 1 / 2) t =
      ∫ u, normalizedBesselLambda (ν - 1 / 2) (u * t) ∂sonineMeasure ν lam := by
  have hprob : IsProbabilityMeasure (sonineMeasure ν lam) :=
    isProbabilityMeasure_sonineMeasure (by linarith) hlam
  let c : ℕ → ℝ := fun j ↦
    Real.Gamma (ν + 1 / 2) * ((-1 : ℝ) ^ j * (t / 2) ^ (2 * j) /
      ((j.factorial : ℝ) * Real.Gamma (ν + 1 / 2 + (j : ℝ))))
  let F : ℕ → ℝ → ℝ := fun j u ↦ c j * u ^ (2 * j)
  let bnd : ℕ → ℝ → ℝ := fun j _ ↦ |c j|
  have hc_abs_sum : Summable (fun j : ℕ ↦ |c j|) := by
    obtain ⟨C, hC⟩ := Real.exists_abs_inv_Gamma_le (ν + 1 / 2)
    have hG0 : 0 < Real.Gamma (ν + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (ν + 1 / 2) le_rfl)
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_)
      ((Real.summable_pow_div_factorial ((t / 2) ^ 2)).mul_left (Real.Gamma (ν + 1 / 2) * C))
    dsimp only [c]
    have hGj : 0 < Real.Gamma (ν + 1 / 2 + (j : ℝ)) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hCj := hC (ν + 1 / 2 + (j : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    rw [abs_of_pos (inv_pos.mpr hGj)] at hCj
    rw [abs_mul, abs_of_pos hG0, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_pow, pow_mul, sq_abs, abs_mul, Nat.abs_cast, abs_of_pos hGj]
    calc Real.Gamma (ν + 1 / 2) * (((t / 2) ^ 2) ^ j / ((j.factorial : ℝ) *
            Real.Gamma (ν + 1 / 2 + (j : ℝ))))
        = Real.Gamma (ν + 1 / 2) * (((t / 2) ^ 2) ^ j * (j.factorial : ℝ)⁻¹ *
            (Real.Gamma (ν + 1 / 2 + (j : ℝ)))⁻¹) := by
          field_simp [Nat.cast_ne_zero.mpr j.factorial_ne_zero, hGj.ne']
      _ ≤ Real.Gamma (ν + 1 / 2) * (((t / 2) ^ 2) ^ j * (j.factorial : ℝ)⁻¹ * C) := by gcongr
      _ = Real.Gamma (ν + 1 / 2) * C * (((t / 2) ^ 2) ^ j / (j.factorial : ℝ)) := by ring
  have hae_Ioo : ∀ᵐ u ∂sonineMeasure ν lam, u ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_iff]; exact sonineMeasure_compl_Ioo ν lam
  have hF_meas : ∀ j : ℕ, AEStronglyMeasurable (F j) (sonineMeasure ν lam) := fun j ↦
    (continuous_const.mul (continuous_pow (2 * j))).aestronglyMeasurable
  have hF_le : ∀ j : ℕ, ∀ᵐ u ∂sonineMeasure ν lam, ‖F j u‖ ≤ bnd j u := fun j ↦ by
    filter_upwards [hae_Ioo] with u hu
    dsimp only [F, bnd]
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hu.1]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hu.1.le hu.2.le)
  have hsum_bnd : ∀ᵐ u ∂sonineMeasure ν lam, Summable (fun j ↦ bnd j u) :=
    Eventually.of_forall fun _ ↦ hc_abs_sum
  have hbnd_int : Integrable (fun u ↦ ∑' j, bnd j u) (sonineMeasure ν lam) :=
    integrable_const (∑' j, |c j|)
  have hlim : ∀ᵐ u ∂sonineMeasure ν lam,
      HasSum (fun j ↦ F j u) (normalizedBesselLambda (ν - 1 / 2) (u * t)) := by
    refine Eventually.of_forall fun u ↦ ?_
    refine (hasSum_normalizedBesselLambda (ν - 1 / 2) (u * t)).congr_fun fun j ↦ ?_
    dsimp only [F, c]
    rw [show ν - 1 / 2 + 1 = ν + 1 / 2 by ring,
      show (u * t) / 2 = u * (t / 2) by ring, mul_pow]
    ring
  have hdom := hasSum_integral_of_dominated_convergence bnd hF_meas hF_le hsum_bnd hbnd_int hlim
  refine (hasSum_normalizedBesselLambda (lam - 1 / 2) t).unique (hdom.congr_fun fun j ↦ ?_)
  dsimp only [F, c]
  rw [integral_const_mul, integral_pow_even_sonineMeasure (by linarith) hlam j,
    show lam - 1 / 2 + 1 = lam + 1 / 2 by ring,
    show ν + (j : ℝ) + 1 / 2 = ν + 1 / 2 + (j : ℝ) by ring,
    show lam + (j : ℝ) + 1 / 2 = lam + 1 / 2 + (j : ℝ) by ring]
  set Gv := Real.Gamma (ν + 1 / 2)
  set Gvj := Real.Gamma (ν + 1 / 2 + (j : ℝ))
  set Gl := Real.Gamma (lam + 1 / 2)
  set Glj := Real.Gamma (lam + 1 / 2 + (j : ℝ))
  have hGv : Gv ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGvj : Gvj ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne'
  have hGlj : Glj ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne'
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  field_simp [hGv, hGvj, hGlj, hjf]

/-! ### 5. Source discrepancy counterexample witnesses -/

/-- Counterexample witness for the printed squared-norm formula: for every $0 < \nu$, at
degree $n = 1$ we have $\int W_1^\nu(x)^2\,G_\nu(\mathrm{d}x) = (2\nu + 2)^{-1} \ne 2\nu + 2 =
\omega_1^\nu$. -/
theorem orthogonality_printed_rhs_counterexample {ν : ℝ} (hν : 0 < ν) :
    ∫ x, ((ultrasphericalW ν 1).eval x) ^ 2 ∂ultrasphericalMeasure ν ≠
      ultrasphericalWeight ν 1 := by
  rw [integral_ultrasphericalW_sq hν 1, ultrasphericalWeight_one hν]
  intro h
  have hgt : 1 < 2 * ν + 2 := by linarith
  have hlt : (2 * ν + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
  linarith

/-- Counterexample witness for the printed denominator in the Poisson kernel: for every $0 < \nu$,
at $x = 0 \in [-1, 1]$ and $r = 1/2 \in (-1, 1)$ we have
$\sum_{n=0}^\infty \omega_n^\nu r^n W_n^\nu(x) \ne \frac{1 - r^2}{(1 - 2rx + x^2)^{\nu + 1}}$. -/
theorem poissonKernel_printed_denom_counterexample {ν : ℝ} (hν : 0 < ν) :
    ∑' n : ℕ, ultrasphericalWeight ν n * (1 / 2 : ℝ) ^ n * (ultrasphericalW ν n).eval 0 ≠
      (1 - (1 / 2 : ℝ) ^ 2) / (1 - 2 * (1 / 2 : ℝ) * 0 + (0 : ℝ) ^ 2) ^ (ν + 1) := by
  rw [tsum_ultraspherical_poissonKernel hν ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩]
  have h1 : 1 - (1 / 2 : ℝ) ^ 2 = 3 / 4 := by norm_num
  have h2 : 1 - 2 * (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) ^ 2 = 5 / 4 := by norm_num
  have h3 : 1 - 2 * (1 / 2 : ℝ) * 0 + (0 : ℝ) ^ 2 = 1 := by norm_num
  rw [h1, h2, h3, Real.one_rpow, div_one]
  intro heq
  have hp : 1 < ((5 / 4 : ℝ) ^ (ν + 1)) := Real.one_lt_rpow (by norm_num) (by linarith)
  have hlt : (3 / 4 : ℝ) / (5 / 4 : ℝ) ^ (ν + 1) < 3 / 4 :=
    div_lt_self (by norm_num) hp
  linarith

/-- Counterexample witness for the printed exponent $\lambda - \nu - 1/2$ in the definition of
$H_\nu^\lambda$: for every $0 < \nu < \lambda$, integrating the printed expression over $(0, 1)$
is strictly less than $1$ (and hence not a probability density). -/
theorem sonine_printed_exponent_not_prob_counterexample {ν lam : ℝ} (hν : 0 < ν)
    (hlam : ν < lam) :
    ∫ u in Set.Ioo (0 : ℝ) 1,
        (2 * Real.Gamma (lam + 1 / 2) / (Real.Gamma (ν + 1 / 2) * Real.Gamma (lam - ν))) *
          u ^ (2 * ν) * (1 - u ^ 2) ^ (lam - ν - 1 / 2) ≠ 1 := by
  set c := 2 * Real.Gamma (lam + 1 / 2) / (Real.Gamma (ν + 1 / 2) * Real.Gamma (lam - ν))
  have hc_pos : 0 < c := by
    dsimp only [c]
    have := Real.Gamma_pos_of_pos (by linarith : 0 < lam + 1 / 2)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < ν + 1 / 2)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < lam - ν)
    positivity
  have h1 : ∫ u in Ioo (0 : ℝ) 1, sonineDensity ν lam u = 1 := by
    have hprob := (isProbabilityMeasure_sonineMeasure (by linarith) hlam).measure_univ
    rw [sonineMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hprob
    have hint : IntegrableOn (sonineDensity ν lam) (Ioo (0 : ℝ) 1) volume := by
      have h0 := integrableOn_rpow_mul_one_sub_sq_rpow (q := 2 * ν) (b := lam - ν)
        (by linarith) (by linarith)
      exact IntegrableOn.congr_fun (h0.const_mul c)
        (fun u _ ↦ by rw [sonineDensity_def, mul_assoc]) measurableSet_Ioo
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioo
        (fun u hu ↦ sonineDensity_nonneg (by linarith) hlam hu))] at hprob
    have hnn : 0 ≤ ∫ u in Ioo (0 : ℝ) 1, sonineDensity ν lam u :=
      setIntegral_nonneg measurableSet_Ioo fun u hu ↦ sonineDensity_nonneg (by linarith) hlam hu
    exact ENNReal.ofReal_eq_one.mp hprob
  have hint_true : IntegrableOn (sonineDensity ν lam) (Ioo (0 : ℝ) 1) volume := by
    have h0 := integrableOn_rpow_mul_one_sub_sq_rpow (q := 2 * ν) (b := lam - ν)
      (by linarith) (by linarith)
    exact IntegrableOn.congr_fun (h0.const_mul c)
      (fun u _ ↦ by rw [sonineDensity_def, mul_assoc]) measurableSet_Ioo
  have hint_printed : IntegrableOn
      (fun u : ℝ ↦ c * u ^ (2 * ν) * (1 - u ^ 2) ^ (lam - ν - 1 / 2))
      (Ioo (0 : ℝ) 1) volume := by
    have h0 := integrableOn_rpow_mul_one_sub_sq_rpow (q := 2 * ν) (b := lam - ν + 1 / 2)
      (by linarith) (by linarith)
    exact IntegrableOn.congr_fun (h0.const_mul c)
      (fun u _ ↦ by rw [show lam - ν + 1 / 2 - 1 = lam - ν - 1 / 2 by ring, mul_assoc])
      measurableSet_Ioo
  have hdiff_pos : 0 < ∫ u in Ioo (0 : ℝ) 1,
      (sonineDensity ν lam u - c * u ^ (2 * ν) * (1 - u ^ 2) ^ (lam - ν - 1 / 2)) := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support
          (fun u : ℝ ↦ sonineDensity ν lam u -
            c * u ^ (2 * ν) * (1 - u ^ 2) ^ (lam - ν - 1 / 2)) := fun u hu ↦ by
        rw [Function.mem_support, sonineDensity_def, sub_ne_zero]
        have hu_pos : 0 < c * u ^ (2 * ν) := mul_pos hc_pos (Real.rpow_pos_of_pos hu.1 _)
        have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have h1u_lt : 1 - u ^ 2 < 1 := by nlinarith [sq_pos_of_pos hu.1]
        exact (mul_lt_mul_of_pos_left
          (Real.rpow_lt_rpow_of_exponent_gt h1u h1u_lt (by linarith)) hu_pos).ne'
      rw [Measure.restrict_apply' measurableSet_Ioo]
      exact lt_of_lt_of_le (by simp [Real.volume_Ioo] : (0 : ENNReal) < volume (Ioo (0 : ℝ) 1))
        (measure_mono (subset_inter hsub Subset.rfl))
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
      dsimp only [Pi.zero_apply]
      rw [sonineDensity_def, sub_nonneg]
      have hu_nn : 0 ≤ c * u ^ (2 * ν) := mul_nonneg hc_pos.le (Real.rpow_nonneg hu.1.le _)
      have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have h1u_le : 1 - u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge h1u h1u_le (by linarith)) hu_nn
    · exact hint_true.sub hint_printed
  rw [integral_sub hint_true hint_printed, h1] at hdiff_pos
  linarith

/-- Counterexample witness for the printed order $\nu$ in the definition of $\Lambda_\mu(t)$:
for every $0 < \nu < \lambda$, there exists $t > 0$ at which $\Lambda_{\lambda - 1/2}(t)$ differs
from the printed expression $\Gamma((\nu - 1/2) + 1) J_{\nu - 1/2}(t) (t/2)^{-(\lambda - 1/2)}$. -/
theorem besselLambda_printed_order_counterexample {ν lam : ℝ} (hν : 0 < ν) (hlam : ν < lam) :
    ∃ t : ℝ, 0 < t ∧
      normalizedBesselLambda (lam - 1 / 2) t ≠
        Real.Gamma ((ν - 1 / 2) + 1) * Real.besselJ (ν - 1 / 2) t *
          (t / 2) ^ (-(lam - 1 / 2)) := by
  by_contra h_all
  push Not at h_all
  have hlim_lam : Tendsto (normalizedBesselLambda (lam - 1 / 2)) (𝓝[>] 0) (𝓝 1) := by
    have h := (continuous_normalizedBesselLambda (lam - 1 / 2)).continuousAt (x := 0).tendsto
    rw [normalizedBesselLambda_zero (by linarith : -1 < lam - 1 / 2)] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  have hlim_nu : Tendsto (normalizedBesselLambda (ν - 1 / 2)) (𝓝[>] 0) (𝓝 1) := by
    have h := (continuous_normalizedBesselLambda (ν - 1 / 2)).continuousAt (x := 0).tendsto
    rw [normalizedBesselLambda_zero (by linarith : -1 < ν - 1 / 2)] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 / 2 < normalizedBesselLambda (ν - 1 / 2) t :=
    hlim_nu.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), normalizedBesselLambda (lam - 1 / 2) t < 2 :=
    hlim_lam.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hev3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (t / 2) ^ (lam - ν) < 1 / 4 := by
    have ht0 : Tendsto (fun t : ℝ ↦ (t / 2) ^ (lam - ν)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ (t / 2) ^ (lam - ν)) :=
        (continuous_id.div_const (2 : ℝ)).rpow_const fun _ ↦ Or.inr (by linarith)
      have h := hc.continuousAt (x := 0).tendsto
      rw [zero_div, Real.zero_rpow (by linarith : lam - ν ≠ 0)] at h
      exact tendsto_nhdsWithin_of_tendsto_nhds h
    exact ht0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht_pos, h1, h2, h3⟩ :=
    ((hev_pos.and (hev1.and (hev2.and hev3))).frequently).exists
  have heq := h_all t ht_pos
  have h_rel : Real.Gamma ((ν - 1 / 2) + 1) * Real.besselJ (ν - 1 / 2) t *
        (t / 2) ^ (-(lam - 1 / 2)) * (t / 2) ^ (lam - ν) =
      normalizedBesselLambda (ν - 1 / 2) t := by
    rw [normalizedBesselLambda_of_pos (ν - 1 / 2) ht_pos, mul_assoc,
      ← Real.rpow_add (half_pos ht_pos),
      show -(lam - 1 / 2) + (lam - ν) = -(ν - 1 / 2) by ring]
  rw [← heq] at h_rel
  have hrp_pos : 0 < (t / 2) ^ (lam - ν) := Real.rpow_pos_of_pos (half_pos ht_pos) _
  have hlam_pos : 0 < normalizedBesselLambda (lam - 1 / 2) t := by
    by_contra hle; push Not at hle
    have : normalizedBesselLambda (lam - 1 / 2) t * (t / 2) ^ (lam - ν) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hrp_pos.le
    linarith
  nlinarith

end Papers.arxiv_2101_11809
