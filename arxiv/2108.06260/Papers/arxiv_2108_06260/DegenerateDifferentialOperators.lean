module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, Hyunseok Lee,
   Seongho Park, "Some new properties on degenerate Bell polynomials", arXiv:2108.06260,
   https://arxiv.org/abs/2108.06260. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2108_06260.DegenerateBell

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Degenerate Differential Operators, Lemma 1, Theorem 3, Proposition 10, and Theorem 11

Real-analytic differential identities for degenerate Bell polynomials and the degenerate Euler-type
differential operator $x^{1 - \lambda} \frac{d}{dx}$:

- **Lemma 1** (`main.tex:166--171`, Equation `(15)`):
  $\frac{d^n}{dt^n} e^{a e_\lambda(t)} = \frac{1}{(1 + \lambda t)^n}
  \mathrm{Bel}_{n, \lambda}(a e_\lambda(t)) e^{a e_\lambda(t)}$ for $1 + \lambda t > 0$.
- **Equation `(34)`** (`main.tex:326`):
  $x^{1 - \lambda} \frac{d}{dx}\bigl(x^{-n\lambda} \mathrm{Bel}_{n, \lambda}(x) e^x\bigr) =
  x^{-(n + 1)\lambda} \mathrm{Bel}_{n + 1, \lambda}(x) e^x$.
- **Theorem 11** (`main.tex:407--413`):
  $\bigl(x^{1 - \lambda} D\bigr)^n f = \sum_{k=0}^n S_{2, \lambda}(n, k) x^{k - n\lambda} D^k f$
  for any $f \in C^\infty(\mathbb{R}, \mathbb{R})$ and $x > 0$.
- **Equation `(17)`** (`main.tex:178`) and **Theorem 3** (`main.tex:222--227`, Equation `(22)`):
  $\bigl(x^{1 - \lambda} D\bigr)^n e^{ax} = x^{-n\lambda} \mathrm{Bel}_{n, \lambda}(ax) e^{ax}$
  and $\bigl(x^{1 - \lambda} D\bigr)^n e^x = \sum_{k=0}^\infty \frac{(k)_{n, \lambda}}{k!}
  x^{k - n\lambda} = x^{-n\lambda} \mathrm{Bel}_{n, \lambda}(x) e^x$.
- **Equation `(44)`** (`main.tex:433`) and **Equation `(45)`** (`main.tex:437`):
  $\bigl(x^{1 - \lambda} D\bigr)^n x^\alpha = (\alpha)_{n, \lambda} x^{\alpha - n\lambda}$ and the
  Leibniz rule for $\bigl(x^{1 - \lambda} D\bigr)^n (fg)$.
- **Proposition 10** (`main.tex:385--391`, Equation `(41)`):
  $x^{n\lambda} \bigl(x^{1 - \lambda} D\bigr)^n e^{a x^p} =
  p^n \mathrm{Bel}_{n, \lambda / p}(a x^p) e^{a x^p}$.

## Main declarations

- `Papers.arxiv_2108_06260.degEulerOp`: the degenerate differential operator
  $f \mapsto \bigl(x \mapsto x^{1 - \lambda} f'(x)\bigr)$.
- `Papers.arxiv_2108_06260.iteratedDeriv_exp_mul_degenerateExp`: Lemma 1 (Equation `(15)`).
- `Papers.arxiv_2108_06260.degEulerOp_rpow_mul_degBell_mul_exp`: Equation `(34)`.
- `Papers.arxiv_2108_06260.degEulerOp_iter_eq_sum`: Theorem 11.
- `Papers.arxiv_2108_06260.degEulerOp_iter_exp_mul`: Equation `(17)`.
- `Papers.arxiv_2108_06260.degEulerOp_iter_exp`,
  `Papers.arxiv_2108_06260.hasSum_degEulerOp_iter_exp`,
  `Papers.arxiv_2108_06260.degEulerOp_iter_exp_eq_tsum`: Theorem 3 (Equation `(22)`).
- `Papers.arxiv_2108_06260.degEulerOp_iter_rpow`,
  `Papers.arxiv_2108_06260.degEulerOp_iter_mul`: Equations `(44)` and `(45)`.
- `Papers.arxiv_2108_06260.prop10_degEulerOp_iter_exp_rpow`: Proposition 10 (Equation `(41)`).

## Source correspondence

Source file: `main.tex`:

- Lemma 1 (`main.tex:166--171`, Equation `(15)`): `iteratedDeriv_exp_mul_degenerateExp`.
- Equation `(17)` (`main.tex:178`): `degEulerOp_iter_exp_mul`.
- Theorem 3 (`main.tex:222--227`, Equation `(22)`): `degEulerOp_iter_exp`,
  `hasSum_degEulerOp_iter_exp`, `degEulerOp_iter_exp_eq_tsum`.
- Equation `(34)` (`main.tex:326`): `degEulerOp_rpow_mul_degBell_mul_exp`.
- Proposition 10 (`main.tex:385--391`, Equation `(41)`): `prop10_degEulerOp_iter_exp_rpow`.
- Theorem 11 (`main.tex:407--413`): `degEulerOp_iter_eq_sum`.
- Equations `(44)`--`(45)` (`main.tex:431--438`): `degEulerOp_iter_rpow`, `degEulerOp_iter_mul`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Finset Filter
open scoped Topology ContDiff

namespace Papers.arxiv_2108_06260

/-! ### Lemma 1: Repeated derivatives of $e^{a e_\lambda(t)}$ -/

section Lemma1

/-- Derivative of $t \mapsto e_\lambda(t)$ on the open half-line $\{t \in \mathbb{R} \mid
1 + \lambda t > 0\}$: $\frac{d}{dt} e_\lambda(t) = (1 + \lambda t)^{-1} e_\lambda(t)$. -/
theorem hasDerivAt_degenerateExp_one {lam t : ℝ} (ht : 0 < 1 + lam * t) :
    HasDerivAt (fun s : ℝ ↦ Real.degenerateExp lam 1 s)
      ((1 + lam * t)⁻¹ * Real.degenerateExp lam 1 t) t := by
  by_cases hlam : lam = 0
  · subst hlam
    have hfun : (fun s : ℝ ↦ Real.degenerateExp 0 1 s) = Real.exp := by
      ext s
      simp [Real.degenerateExp_zero_left]
    rw [hfun]
    simpa [Real.degenerateExp_zero_left] using Real.hasDerivAt_exp t
  · have hlin : HasDerivAt (fun s : ℝ ↦ 1 + lam * s) lam t := by
      simpa using ((hasDerivAt_id t).const_mul lam).const_add 1
    have hrpow :
        HasDerivAt (fun s : ℝ ↦ (1 + lam * s) ^ ((1 : ℝ) / lam))
          ((1 / lam) * (1 + lam * t) ^ ((1 : ℝ) / lam - 1) * lam) t := by
      convert hlin.rpow_const (p := (1 : ℝ) / lam) (Or.inl ht.ne') using 1
      ring
    have hopen : IsOpen {s : ℝ | 0 < 1 + lam * s} :=
      isOpen_lt continuous_const (by fun_prop)
    have hev : (fun s : ℝ ↦ Real.degenerateExp lam 1 s) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (1 + lam * s) ^ ((1 : ℝ) / lam) := by
      filter_upwards [hopen.mem_nhds ht] with s hs
      exact Real.degenerateExp_of_ne_zero hlam 1 s
    refine (hrpow.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [Real.degenerateExp_of_ne_zero hlam, Real.rpow_sub ht, Real.rpow_one]
    have hlam0 : lam ≠ 0 := hlam
    field_simp [hlam0, ht.ne']

/-- **Lemma 1** (`main.tex:166--171`, Equation `(15)`):
For every $n \in \mathbb{N}$ and all $\lambda, a, t \in \mathbb{R}$ with $1 + \lambda t > 0$,
$\frac{d^n}{dt^n} e^{a e_\lambda(t)} = \frac{1}{(1 + \lambda t)^n}
\mathrm{Bel}_{n, \lambda}(a e_\lambda(t)) e^{a e_\lambda(t)}$. -/
theorem iteratedDeriv_exp_mul_degenerateExp {lam a t : ℝ} (ht : 0 < 1 + lam * t) (n : ℕ) :
    iteratedDeriv n (fun s : ℝ ↦ Real.exp (a * Real.degenerateExp lam 1 s)) t =
      (1 + lam * t)⁻¹ ^ n * degBell lam (a * Real.degenerateExp lam 1 t) n *
        Real.exp (a * Real.degenerateExp lam 1 t) := by
  let U : Set ℝ := {s : ℝ | 0 < 1 + lam * s}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  induction n generalizing t with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ n ih =>
    have hev : iteratedDeriv n (fun s : ℝ ↦ Real.exp (a * Real.degenerateExp lam 1 s)) =ᶠ[𝓝 t]
        fun s : ℝ ↦
          (1 + lam * s)⁻¹ ^ n * degBell lam (a * Real.degenerateExp lam 1 s) n *
            Real.exp (a * Real.degenerateExp lam 1 s) := by
      filter_upwards [hU.mem_nhds ht] with s hs
      exact ih hs
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hd_lin : HasDerivAt (fun s : ℝ ↦ 1 + lam * s) lam t := by
      simpa using ((hasDerivAt_id t).const_mul lam).const_add 1
    have hd_inv :
        HasDerivAt (fun s : ℝ ↦ (1 + lam * s)⁻¹ ^ n)
          ((n : ℝ) * (1 + lam * t)⁻¹ ^ (n - 1) * (-lam / (1 + lam * t) ^ 2)) t :=
      (hd_lin.inv ht.ne').pow n
    have hd_arg :
        HasDerivAt (fun s : ℝ ↦ a * Real.degenerateExp lam 1 s)
          (a * ((1 + lam * t)⁻¹ * Real.degenerateExp lam 1 t)) t :=
      (hasDerivAt_degenerateExp_one ht).const_mul a
    have hd_bell :
        HasDerivAt (fun s : ℝ ↦ degBell lam (a * Real.degenerateExp lam 1 s) n)
          ((Polynomial.derivative (degBellPoly ℝ lam n)).eval (a * Real.degenerateExp lam 1 t) *
            (a * ((1 + lam * t)⁻¹ * Real.degenerateExp lam 1 t))) t := by
      have hp := (degBellPoly ℝ lam n).hasDerivAt (a * Real.degenerateExp lam 1 t)
      simpa only [Function.comp_def, eval_degBellPoly] using hp.comp t hd_arg
    have hd_exp :
        HasDerivAt (fun s : ℝ ↦ Real.exp (a * Real.degenerateExp lam 1 s))
          (Real.exp (a * Real.degenerateExp lam 1 t) *
            (a * ((1 + lam * t)⁻¹ * Real.degenerateExp lam 1 t))) t :=
      hd_arg.exp
    have hd_prod :
        HasDerivAt
          (fun s : ℝ ↦ (1 + lam * s)⁻¹ ^ n * degBell lam (a * Real.degenerateExp lam 1 s) n *
            Real.exp (a * Real.degenerateExp lam 1 s))
          (((n : ℝ) * (1 + lam * t)⁻¹ ^ (n - 1) * (-lam / (1 + lam * t) ^ 2) *
              degBell lam (a * Real.degenerateExp lam 1 t) n +
            (1 + lam * t)⁻¹ ^ n *
              ((Polynomial.derivative (degBellPoly ℝ lam n)).eval
                  (a * Real.degenerateExp lam 1 t) *
                (a * ((1 + lam * t)⁻¹ * Real.degenerateExp lam 1 t)))) *
            Real.exp (a * Real.degenerateExp lam 1 t) +
          (1 + lam * t)⁻¹ ^ n * degBell lam (a * Real.degenerateExp lam 1 t) n *
            (Real.exp (a * Real.degenerateExp lam 1 t) *
              (a * ((1 + lam * t)⁻¹ * Real.degenerateExp lam 1 t)))) t :=
      (hd_inv.mul hd_bell).mul hd_exp
    rw [hd_prod.deriv, degBell_succ_eq_deriv_add]
    have hinv_pow : (n : ℝ) * (1 + lam * t)⁻¹ ^ (n - 1) * (-lam / (1 + lam * t) ^ 2) =
        -((n : ℝ) * lam) * (1 + lam * t)⁻¹ ^ (n + 1) := by
      cases n with
      | zero => simp
      | succ n =>
        rw [Nat.add_sub_cancel, div_eq_mul_inv, sq, mul_inv_rev,
          pow_succ, pow_succ, inv_pow]
        ring
    rw [hinv_pow, pow_succ]
    ring

end Lemma1

/-! ### The degenerate differential operator $x^{1 - \lambda} \frac{d}{dx}$ -/

section DegEulerOp

/-- The degenerate differential operator
$(x^{1 - \lambda} D)(f)(x) = x^{1 - \lambda} f'(x)$ on $\mathbb{R} \to \mathbb{R}$. -/
noncomputable def degEulerOp (lam : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x ^ (1 - lam) * deriv f x

/-- Unfolding identity for `degEulerOp`. -/
theorem degEulerOp_def (lam : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    degEulerOp lam f x = x ^ (1 - lam) * deriv f x := rfl

/-- Local congruence of `degEulerOp`: if $f = g$ near $x$, then
$(x^{1 - \lambda} D)(f)(x) = (x^{1 - \lambda} D)(g)(x)$. -/
theorem degEulerOp_congr_nhds {lam x : ℝ} {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 x] g) :
    degEulerOp lam f x = degEulerOp lam g x := by
  simp only [degEulerOp_def, h.deriv_eq]

/-- Open-set congruence for iterates of `degEulerOp`: if $U \subseteq \mathbb{R}$ is open,
$x \in U$, and $f = g$ on $U$, then $(x^{1 - \lambda} D)^n f(x) = (x^{1 - \lambda} D)^n g(x)$
for all $n \in \mathbb{N}$. -/
theorem degEulerOp_iter_congr_open {lam : ℝ} {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hfg : ∀ y ∈ U, f y = g y) (n : ℕ) {x : ℝ} (hx : x ∈ U) :
    (degEulerOp lam)^[n] f x = (degEulerOp lam)^[n] g x := by
  induction n generalizing x with
  | zero => exact hfg x hx
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine degEulerOp_congr_nhds ?_
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ih hy

/-- **Equation `(34)`** (`main.tex:326`):
$x^{1 - \lambda} \frac{d}{dx}\bigl(x^{-n\lambda} \mathrm{Bel}_{n, \lambda}(x) e^x\bigr) =
x^{-(n + 1)\lambda} \mathrm{Bel}_{n + 1, \lambda}(x) e^x$ for all $x > 0$ and $n \in \mathbb{N}$. -/
theorem degEulerOp_rpow_mul_degBell_mul_exp (lam : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    degEulerOp lam (fun y : ℝ ↦ y ^ (-(n : ℝ) * lam) * degBell lam y n * Real.exp y) x =
      x ^ (-((n + 1 : ℕ) : ℝ) * lam) * degBell lam x (n + 1) * Real.exp x := by
  rw [degEulerOp_def]
  have hd_pow :
      HasDerivAt (fun y : ℝ ↦ y ^ (-(n : ℝ) * lam))
        ((-(n : ℝ) * lam) * x ^ (-(n : ℝ) * lam - 1)) x := by
    simpa using (hasDerivAt_id x).rpow_const (p := -(n : ℝ) * lam) (Or.inl hx.ne')
  have hd_bell :
      HasDerivAt (fun y : ℝ ↦ degBell lam y n)
        ((Polynomial.derivative (degBellPoly ℝ lam n)).eval x) x := by
    simpa only [eval_degBellPoly] using (degBellPoly ℝ lam n).hasDerivAt x
  have hd_exp : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have hd :
      HasDerivAt (fun y : ℝ ↦ y ^ (-(n : ℝ) * lam) * degBell lam y n * Real.exp y)
        (((-(n : ℝ) * lam) * x ^ (-(n : ℝ) * lam - 1) * degBell lam x n +
            x ^ (-(n : ℝ) * lam) * (Polynomial.derivative (degBellPoly ℝ lam n)).eval x) *
          Real.exp x +
        x ^ (-(n : ℝ) * lam) * degBell lam x n * Real.exp x) x :=
    (hd_pow.mul hd_bell).mul hd_exp
  rw [hd.deriv, degBell_succ_eq_deriv_add]
  have hp1 : x ^ (1 - lam) * x ^ (-(n : ℝ) * lam - 1) = x ^ (-((n + 1 : ℕ) : ℝ) * lam) := by
    rw [← Real.rpow_add hx]
    congr 1
    push_cast
    ring
  have hp2 : x ^ (1 - lam) * x ^ (-(n : ℝ) * lam) = x * x ^ (-((n + 1 : ℕ) : ℝ) * lam) := by
    calc
      x ^ (1 - lam) * x ^ (-(n : ℝ) * lam) = x ^ (1 + (-((n + 1 : ℕ) : ℝ) * lam)) := by
        rw [← Real.rpow_add hx]
        congr 1
        push_cast
        ring
      _ = x ^ (1 : ℝ) * x ^ (-((n + 1 : ℕ) : ℝ) * lam) := Real.rpow_add hx _ _
      _ = x * x ^ (-((n + 1 : ℕ) : ℝ) * lam) := by rw [Real.rpow_one]
  calc
    x ^ (1 - lam) *
        ((-(n : ℝ) * lam * x ^ (-(n : ℝ) * lam - 1) * degBell lam x n +
            x ^ (-(n : ℝ) * lam) * (Polynomial.derivative (degBellPoly ℝ lam n)).eval x) *
          Real.exp x +
        x ^ (-(n : ℝ) * lam) * degBell lam x n * Real.exp x)
        = (x ^ (1 - lam) * x ^ (-(n : ℝ) * lam - 1)) * (-(n : ℝ) * lam * degBell lam x n) *
            Real.exp x +
          (x ^ (1 - lam) * x ^ (-(n : ℝ) * lam)) *
            ((Polynomial.derivative (degBellPoly ℝ lam n)).eval x + degBell lam x n) *
            Real.exp x := by ring
    _ = x ^ (-((n + 1 : ℕ) : ℝ) * lam) *
          (x * ((Polynomial.derivative (degBellPoly ℝ lam n)).eval x + degBell lam x n) -
            (n : ℝ) * lam * degBell lam x n) * Real.exp x := by
          rw [hp1, hp2]; ring

/-- **Theorem 11** (`main.tex:407--413`):
For any infinitely differentiable function $f \in C^\infty(\mathbb{R}, \mathbb{R})$, any
$\lambda \in \mathbb{R}$, any $n \in \mathbb{N}$, and all $x > 0$,
$\bigl(x^{1 - \lambda} D\bigr)^n f(x) = \sum_{k=0}^n S_{2, \lambda}(n, k) x^{k - n\lambda}
f^{(k)}(x)$. -/
theorem degEulerOp_iter_eq_sum (lam : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (degEulerOp lam)^[n] f x =
      ∑ k ∈ Finset.range (n + 1),
        degStirlingSecond lam n k * x ^ ((k : ℝ) - (n : ℝ) * lam) * iteratedDeriv k f x := by
  induction n generalizing x with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ n ih =>
    have hev : (degEulerOp lam)^[n] f =ᶠ[𝓝 x]
        fun y : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
          degStirlingSecond lam n k * y ^ ((k : ℝ) - (n : ℝ) * lam) * iteratedDeriv k f y := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact ih hy
    rw [Function.iterate_succ_apply', degEulerOp_def, hev.deriv_eq]
    have hterm_deriv : ∀ k ∈ Finset.range (n + 1),
        HasDerivAt
          (fun y : ℝ ↦ degStirlingSecond lam n k * y ^ ((k : ℝ) - (n : ℝ) * lam) *
            iteratedDeriv k f y)
          (degStirlingSecond lam n k *
            (((k : ℝ) - (n : ℝ) * lam) * x ^ ((k : ℝ) - (n : ℝ) * lam - 1)) *
              iteratedDeriv k f x +
            degStirlingSecond lam n k * x ^ ((k : ℝ) - (n : ℝ) * lam) *
              iteratedDeriv (k + 1) f x) x := by
      intro k _
      have hd_pow :
          HasDerivAt (fun y : ℝ ↦ y ^ ((k : ℝ) - (n : ℝ) * lam))
            (((k : ℝ) - (n : ℝ) * lam) * x ^ ((k : ℝ) - (n : ℝ) * lam - 1)) x := by
        simpa using (hasDerivAt_id x).rpow_const (p := (k : ℝ) - (n : ℝ) * lam) (Or.inl hx.ne')
      have hd_it : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
        rw [iteratedDeriv_succ]
        exact
          (hf.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top k) x).hasDerivAt
      exact (hd_pow.const_mul (degStirlingSecond lam n k)).mul hd_it
    have hsum_deriv :
        HasDerivAt
          (fun y : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
            degStirlingSecond lam n k * y ^ ((k : ℝ) - (n : ℝ) * lam) * iteratedDeriv k f y)
          (∑ k ∈ Finset.range (n + 1),
            (degStirlingSecond lam n k *
              (((k : ℝ) - (n : ℝ) * lam) * x ^ ((k : ℝ) - (n : ℝ) * lam - 1)) *
                iteratedDeriv k f x +
              degStirlingSecond lam n k * x ^ ((k : ℝ) - (n : ℝ) * lam) *
                iteratedDeriv (k + 1) f x)) x :=
      HasDerivAt.fun_sum hterm_deriv
    rw [hsum_deriv.deriv, Finset.mul_sum,
      Finset.sum_congr rfl fun k _ ↦ mul_add _ _ _, Finset.sum_add_distrib]
    have hpart1 :
        (∑ k ∈ Finset.range (n + 1),
          x ^ (1 - lam) * (degStirlingSecond lam n k *
            (((k : ℝ) - (n : ℝ) * lam) * x ^ ((k : ℝ) - (n : ℝ) * lam - 1)) *
              iteratedDeriv k f x)) =
        ∑ k ∈ Finset.range (n + 2),
          degStirlingSecond lam n k * ((k : ℝ) - (n : ℝ) * lam) *
            x ^ ((k : ℝ) - ((n + 1 : ℕ) : ℝ) * lam) * iteratedDeriv k f x := by
      rw [Finset.sum_range_succ _ (n + 1),
        degStirlingSecond_eq_zero_of_lt lam (Nat.lt_succ_self n)]
      simp only [zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hp : x ^ (1 - lam) * x ^ ((k : ℝ) - (n : ℝ) * lam - 1) =
          x ^ ((k : ℝ) - ((n + 1 : ℕ) : ℝ) * lam) := by
        rw [← Real.rpow_add hx]
        congr 1
        push_cast
        ring
      calc
        x ^ (1 - lam) * (degStirlingSecond lam n k *
            (((k : ℝ) - (n : ℝ) * lam) * x ^ ((k : ℝ) - (n : ℝ) * lam - 1)) *
              iteratedDeriv k f x)
            = degStirlingSecond lam n k * ((k : ℝ) - (n : ℝ) * lam) *
                (x ^ (1 - lam) * x ^ ((k : ℝ) - (n : ℝ) * lam - 1)) *
                iteratedDeriv k f x := by ring
        _ = degStirlingSecond lam n k * ((k : ℝ) - (n : ℝ) * lam) *
              x ^ ((k : ℝ) - ((n + 1 : ℕ) : ℝ) * lam) * iteratedDeriv k f x := by rw [hp]
    have hpart2 :
        (∑ k ∈ Finset.range (n + 1),
          x ^ (1 - lam) * (degStirlingSecond lam n k * x ^ ((k : ℝ) - (n : ℝ) * lam) *
            iteratedDeriv (k + 1) f x)) =
        ∑ k ∈ Finset.range (n + 2),
          (if k = 0 then 0 else degStirlingSecond lam n (k - 1)) *
            x ^ ((k : ℝ) - ((n + 1 : ℕ) : ℝ) * lam) * iteratedDeriv k f x := by
      rw [Finset.sum_range_succ' _ (n + 1)]
      simp only [↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k), Nat.add_sub_cancel]
      have hp : x ^ (1 - lam) * x ^ ((k : ℝ) - (n : ℝ) * lam) =
          x ^ (((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * lam) := by
        rw [← Real.rpow_add hx]
        congr 1
        push_cast
        ring
      calc
        x ^ (1 - lam) * (degStirlingSecond lam n k * x ^ ((k : ℝ) - (n : ℝ) * lam) *
            iteratedDeriv (k + 1) f x)
            = degStirlingSecond lam n k * (x ^ (1 - lam) * x ^ ((k : ℝ) - (n : ℝ) * lam)) *
                iteratedDeriv (k + 1) f x := by ring
        _ = degStirlingSecond lam n k *
              x ^ (((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * lam) *
              iteratedDeriv (k + 1) f x := by rw [hp]
    rw [hpart1, hpart2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [degStirlingSecond_succ_eq_ite]
    ring

/-- Differentiability of `(degEulerOp lam)^[n] f` at every $x > 0$ when $f \in C^\infty$. -/
theorem differentiableAt_degEulerOp_iter (lam : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ ((degEulerOp lam)^[n] f) x := by
  have hev : (degEulerOp lam)^[n] f =ᶠ[𝓝 x]
      fun y : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        degStirlingSecond lam n k * y ^ ((k : ℝ) - (n : ℝ) * lam) * iteratedDeriv k f y := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact degEulerOp_iter_eq_sum lam hf n hy
  rw [hev.differentiableAt_iff]
  refine DifferentiableAt.fun_sum fun k _ ↦ ?_
  have hd_pow : DifferentiableAt ℝ (fun y : ℝ ↦ y ^ ((k : ℝ) - (n : ℝ) * lam)) x :=
    (differentiableAt_id).rpow_const (Or.inl hx.ne')
  have hd_it : DifferentiableAt ℝ (iteratedDeriv k f) x :=
    hf.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top k) x
  exact (hd_pow.const_mul _).mul hd_it

/-- Iterated derivative of $y \mapsto e^{ay}$. -/
private theorem iteratedDeriv_exp_const_mul (a x : ℝ) (k : ℕ) :
    iteratedDeriv k (fun y : ℝ ↦ Real.exp (a * y)) x = a ^ k * Real.exp (a * x) := by
  induction k generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    have hfun : iteratedDeriv k (fun y : ℝ ↦ Real.exp (a * y)) =
        fun y : ℝ ↦ a ^ k * Real.exp (a * y) := funext fun y ↦ ih y
    rw [iteratedDeriv_succ, hfun]
    have hd : HasDerivAt (fun y : ℝ ↦ a ^ k * Real.exp (a * y))
        (a ^ k * (Real.exp (a * x) * a)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (a * y)) (Real.exp (a * x) * a) x := by
        simpa using ((hasDerivAt_id x).const_mul a).exp
      exact h1.const_mul (a ^ k)
    rw [hd.deriv, pow_succ]
    ring

/-- **Equation `(17)`** (`main.tex:178`):
$\bigl(x^{1 - \lambda} \frac{d}{dx}\bigr)^n e^{ax} = x^{-n\lambda} \mathrm{Bel}_{n, \lambda}(ax)
e^{ax}$ for all $\lambda, a \in \mathbb{R}$, $n \in \mathbb{N}$, and $x > 0$. -/
theorem degEulerOp_iter_exp_mul (lam a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (degEulerOp lam)^[n] (fun y : ℝ ↦ Real.exp (a * y)) x =
      x ^ (-(n : ℝ) * lam) * degBell lam (a * x) n * Real.exp (a * x) := by
  have hf : ContDiff ℝ ∞ (fun y : ℝ ↦ Real.exp (a * y)) := by fun_prop
  rw [degEulerOp_iter_eq_sum lam hf n hx, degBell_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_exp_const_mul]
  have hp : x ^ ((k : ℝ) - (n : ℝ) * lam) = x ^ (-(n : ℝ) * lam) * x ^ k := by
    rw [← Real.rpow_natCast x k, ← Real.rpow_add hx]
    congr 1
    ring
  rw [hp, mul_pow]
  ring

/-- **Theorem 3 (closed-form evaluation, Equation `(22)`)** (`main.tex:222--227`):
$\bigl(x^{1 - \lambda} \frac{d}{dx}\bigr)^n e^x = x^{-n\lambda} \mathrm{Bel}_{n, \lambda}(x) e^x$
for all $\lambda \in \mathbb{R}$, $n \in \mathbb{N}$, and $x > 0$. -/
theorem degEulerOp_iter_exp (lam : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (degEulerOp lam)^[n] Real.exp x =
      x ^ (-(n : ℝ) * lam) * degBell lam x n * Real.exp x := by
  have h := degEulerOp_iter_exp_mul lam 1 n hx
  simpa only [one_mul] using h

/-- **Theorem 3 (series identity, `HasSum` form, Equation `(22)`)**:
$\sum_{k=0}^\infty \frac{(k)_{n, \lambda}}{k!} x^{k - n\lambda} =
\bigl(x^{1 - \lambda} \frac{d}{dx}\bigr)^n e^x$ for all $x > 0$. -/
theorem hasSum_degEulerOp_iter_exp (lam : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasSum
      (fun k : ℕ ↦ degenerateDescFactorial lam (k : ℝ) n / (k.factorial : ℝ) *
        x ^ ((k : ℝ) - (n : ℝ) * lam))
      ((degEulerOp lam)^[n] Real.exp x) := by
  rw [degEulerOp_iter_exp lam n hx]
  have hd := (hasSum_degBell_dobinski lam x n).mul_left (x ^ (-(n : ℝ) * lam))
  have hrhs : x ^ (-(n : ℝ) * lam) * (Real.exp x * degBell lam x n) =
      x ^ (-(n : ℝ) * lam) * degBell lam x n * Real.exp x := by ring
  rw [hrhs] at hd
  refine hd.congr_fun fun k ↦ ?_
  have hp : x ^ ((k : ℝ) - (n : ℝ) * lam) = x ^ (-(n : ℝ) * lam) * x ^ k := by
    rw [← Real.rpow_natCast x k, ← Real.rpow_add hx]
    congr 1
    ring
  rw [hp]
  ring

/-- **Theorem 3 (series identity, `tsum` form, Equation `(22)`)**:
$\bigl(x^{1 - \lambda} \frac{d}{dx}\bigr)^n e^x =
\sum_{k=0}^\infty \frac{(k)_{n, \lambda}}{k!} x^{k - n\lambda}$ for all $x > 0$. -/
theorem degEulerOp_iter_exp_eq_tsum (lam : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (degEulerOp lam)^[n] Real.exp x =
      ∑' k : ℕ, degenerateDescFactorial lam (k : ℝ) n / (k.factorial : ℝ) *
        x ^ ((k : ℝ) - (n : ℝ) * lam) :=
  (hasSum_degEulerOp_iter_exp lam n hx).tsum_eq.symm

/-- **Equation `(44)`** (`main.tex:433`):
$\bigl(x^{1 - \lambda} D\bigr)^n x^\alpha = (\alpha)_{n, \lambda} x^{\alpha - n\lambda}$
for all $\lambda, \alpha \in \mathbb{R}$, $n \in \mathbb{N}$, and $x > 0$. -/
theorem degEulerOp_iter_rpow (lam alpha : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (degEulerOp lam)^[n] (fun y : ℝ ↦ y ^ alpha) x =
      degenerateDescFactorial lam alpha n * x ^ (alpha - (n : ℝ) * lam) := by
  induction n generalizing x with
  | zero =>
    simp
  | succ n ih =>
    have hev : (degEulerOp lam)^[n] (fun y : ℝ ↦ y ^ alpha) =ᶠ[𝓝 x]
        fun y : ℝ ↦ degenerateDescFactorial lam alpha n * y ^ (alpha - (n : ℝ) * lam) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact ih hy
    rw [Function.iterate_succ_apply', degEulerOp_def, hev.deriv_eq]
    have hd :
        HasDerivAt
          (fun y : ℝ ↦ degenerateDescFactorial lam alpha n * y ^ (alpha - (n : ℝ) * lam))
          (degenerateDescFactorial lam alpha n *
            ((alpha - (n : ℝ) * lam) * x ^ (alpha - (n : ℝ) * lam - 1))) x := by
      have hp0 :
          HasDerivAt (fun y : ℝ ↦ y ^ (alpha - (n : ℝ) * lam))
            ((alpha - (n : ℝ) * lam) * x ^ (alpha - (n : ℝ) * lam - 1)) x := by
        simpa using (hasDerivAt_id x).rpow_const (p := alpha - (n : ℝ) * lam) (Or.inl hx.ne')
      exact hp0.const_mul _
    rw [hd.deriv, degenerateDescFactorial_succ]
    have hp : x ^ (1 - lam) * x ^ (alpha - (n : ℝ) * lam - 1) =
        x ^ (alpha - ((n + 1 : ℕ) : ℝ) * lam) := by
      rw [← Real.rpow_add hx]
      congr 1
      push_cast
      ring
    calc
      x ^ (1 - lam) * (degenerateDescFactorial lam alpha n *
          ((alpha - (n : ℝ) * lam) * x ^ (alpha - (n : ℝ) * lam - 1)))
          = degenerateDescFactorial lam alpha n * (alpha - (n : ℝ) * lam) *
              (x ^ (1 - lam) * x ^ (alpha - (n : ℝ) * lam - 1)) := by ring
      _ = degenerateDescFactorial lam alpha n * (alpha - (n : ℝ) * lam) *
            x ^ (alpha - ((n + 1 : ℕ) : ℝ) * lam) := by rw [hp]

/-- **Equation `(45)` (Leibniz rule for `(degEulerOp lam)^[n]`)** (`main.tex:437`):
$\bigl(x^{1 - \lambda} D\bigr)^n (fg)(x) = \sum_{l=0}^n \binom{n}{l}
\bigl[(x^{1 - \lambda} D)^{n - l} f\bigr](x) \bigl[(x^{1 - \lambda} D)^l g\bigr](x)$
for all $f, g \in C^\infty(\mathbb{R}, \mathbb{R})$ and $x > 0$. -/
theorem degEulerOp_iter_mul (lam : ℝ) {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (degEulerOp lam)^[n] (fun y : ℝ ↦ f y * g y) x =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℝ) * (degEulerOp lam)^[n - l] f x * (degEulerOp lam)^[l] g x := by
  induction n generalizing x with
  | zero =>
    simp
  | succ n ih =>
    have hev : (degEulerOp lam)^[n] (fun y : ℝ ↦ f y * g y) =ᶠ[𝓝 x]
        fun y : ℝ ↦ ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) * (degEulerOp lam)^[n - l] f y * (degEulerOp lam)^[l] g y := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact ih hy
    rw [Function.iterate_succ_apply', degEulerOp_def, hev.deriv_eq]
    have hterm_deriv : ∀ l ∈ Finset.range (n + 1),
        HasDerivAt
          (fun y : ℝ ↦ (n.choose l : ℝ) * (degEulerOp lam)^[n - l] f y *
            (degEulerOp lam)^[l] g y)
          ((n.choose l : ℝ) *
            (deriv ((degEulerOp lam)^[n - l] f) x * (degEulerOp lam)^[l] g x +
              (degEulerOp lam)^[n - l] f x * deriv ((degEulerOp lam)^[l] g) x)) x := by
      intro l _
      have hdf := (differentiableAt_degEulerOp_iter lam hf (n - l) hx).hasDerivAt
      have hdg := (differentiableAt_degEulerOp_iter lam hg l hx).hasDerivAt
      simpa only [Pi.mul_apply, mul_assoc] using (hdf.mul hdg).const_mul (n.choose l : ℝ)
    rw [(HasDerivAt.fun_sum hterm_deriv).deriv, Finset.mul_sum]
    have hsplit : ∀ l ∈ Finset.range (n + 1),
        x ^ (1 - lam) * ((n.choose l : ℝ) *
          (deriv ((degEulerOp lam)^[n - l] f) x * (degEulerOp lam)^[l] g x +
            (degEulerOp lam)^[n - l] f x * deriv ((degEulerOp lam)^[l] g) x)) =
        (n.choose l : ℝ) * (degEulerOp lam)^[n - l + 1] f x * (degEulerOp lam)^[l] g x +
          (n.choose l : ℝ) * (degEulerOp lam)^[n - l] f x * (degEulerOp lam)^[l + 1] g x := by
      intro l _
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', degEulerOp_def,
        degEulerOp_def]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hL1 :
        (∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) * (degEulerOp lam)^[n - l + 1] f x * (degEulerOp lam)^[l] g x) =
        (∑ l ∈ Finset.range n,
          (n.choose (l + 1) : ℝ) * (degEulerOp lam)^[n - (l + 1) + 1] f x *
            (degEulerOp lam)^[l + 1] g x) +
          (degEulerOp lam)^[n + 1] f x * (degEulerOp lam)^[0] g x := by
      rw [Finset.sum_range_succ']
      simp
    have hL2 :
        (∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℝ) * (degEulerOp lam)^[n - l] f x * (degEulerOp lam)^[l + 1] g x) =
        (∑ l ∈ Finset.range n,
          (n.choose l : ℝ) * (degEulerOp lam)^[n - l] f x * (degEulerOp lam)^[l + 1] g x) +
          (degEulerOp lam)^[0] f x * (degEulerOp lam)^[n + 1] g x := by
      rw [Finset.sum_range_succ]
      simp
    have hR :
        (∑ l ∈ Finset.range (n + 2),
          ((n + 1).choose l : ℝ) * (degEulerOp lam)^[n + 1 - l] f x * (degEulerOp lam)^[l] g x) =
        (∑ l ∈ Finset.range n,
          ((n + 1).choose (l + 1) : ℝ) * (degEulerOp lam)^[n + 1 - (l + 1)] f x *
            (degEulerOp lam)^[l + 1] g x) +
          (degEulerOp lam)^[0] f x * (degEulerOp lam)^[n + 1] g x +
          (degEulerOp lam)^[n + 1] f x * (degEulerOp lam)^[0] g x := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp [add_comm]
    have hmid :
        (∑ l ∈ Finset.range n,
          (n.choose (l + 1) : ℝ) * (degEulerOp lam)^[n - (l + 1) + 1] f x *
            (degEulerOp lam)^[l + 1] g x) +
        ∑ l ∈ Finset.range n,
          (n.choose l : ℝ) * (degEulerOp lam)^[n - l] f x *
            (degEulerOp lam)^[l + 1] g x =
        ∑ l ∈ Finset.range n,
          ((n + 1).choose (l + 1) : ℝ) * (degEulerOp lam)^[n + 1 - (l + 1)] f x *
            (degEulerOp lam)^[l + 1] g x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl_lt : l < n := Finset.mem_range.mp hl
      have hidx : n - (l + 1) + 1 = n + 1 - (l + 1) := by omega
      have hidx2 : n - l = n + 1 - (l + 1) := by omega
      rw [hidx, hidx2, Nat.choose_succ_succ, Nat.cast_add]
      ring
    rw [hL1, hL2, hR]
    linear_combination hmid

/-! ### Proposition 10: Power substitution $y = x^p$ -/

/-- Positive iterates of `degEulerOp` annihilate constant functions. -/
private theorem degEulerOp_iter_const (lam c : ℝ) (n : ℕ) (x : ℝ) :
    (degEulerOp lam)^[n + 1] (fun _ : ℝ ↦ c) x = 0 := by
  induction n generalizing x with
  | zero =>
    simp [degEulerOp_def]
  | succ n ih =>
    have hfun : (degEulerOp lam)^[n + 1] (fun _ : ℝ ↦ c) = fun _ : ℝ ↦ 0 := funext ih
    rw [Function.iterate_succ_apply', hfun]
    simp [degEulerOp_def]

/-- Power-substitution commutation on $\{x > 0\}$ for $p \neq 0$:
$\bigl(x^{1 - \lambda} D\bigr)^n (g \circ (y \mapsto y^p))(x) =
p^n \bigl(u^{1 - \lambda / p} D_u\bigr)^n g(x^p)$. -/
theorem degEulerOp_iter_comp_rpow {lam p : ℝ} (hp : p ≠ 0) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (degEulerOp lam)^[n] (fun y : ℝ ↦ g (y ^ p)) x =
      p ^ n * (degEulerOp (lam / p))^[n] g (x ^ p) := by
  induction n generalizing x with
  | zero =>
    simp
  | succ n ih =>
    have hev : (degEulerOp lam)^[n] (fun y : ℝ ↦ g (y ^ p)) =ᶠ[𝓝 x]
        fun y : ℝ ↦ p ^ n * (degEulerOp (lam / p))^[n] g (y ^ p) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact ih hy
    rw [Function.iterate_succ_apply', degEulerOp_def, hev.deriv_eq]
    have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
    have hd_pow : HasDerivAt (fun y : ℝ ↦ y ^ p) (p * x ^ (p - 1)) x := by
      simpa using (hasDerivAt_id x).rpow_const (p := p) (Or.inl hx.ne')
    have hd_g : HasDerivAt ((degEulerOp (lam / p))^[n] g)
        (deriv ((degEulerOp (lam / p))^[n] g) (x ^ p)) (x ^ p) :=
      (differentiableAt_degEulerOp_iter (lam / p) hg n hxp).hasDerivAt
    have hd_comp :
        HasDerivAt (fun y : ℝ ↦ p ^ n * (degEulerOp (lam / p))^[n] g (y ^ p))
          (p ^ n * (deriv ((degEulerOp (lam / p))^[n] g) (x ^ p) * (p * x ^ (p - 1)))) x :=
      (hd_g.comp x hd_pow).const_mul (p ^ n)
    rw [hd_comp.deriv, Function.iterate_succ_apply', degEulerOp_def, pow_succ]
    have hpow_eq : x ^ (1 - lam) * x ^ (p - 1) = (x ^ p) ^ (1 - lam / p) := by
      rw [← Real.rpow_add hx, ← Real.rpow_mul hx.le]
      congr 1
      field_simp [hp]
      ring
    calc
      x ^ (1 - lam) *
          (p ^ n * (deriv ((degEulerOp (lam / p))^[n] g) (x ^ p) * (p * x ^ (p - 1))))
          = p ^ n * p * ((x ^ (1 - lam) * x ^ (p - 1)) *
              deriv ((degEulerOp (lam / p))^[n] g) (x ^ p)) := by ring
      _ = p ^ n * p * ((x ^ p) ^ (1 - lam / p) *
            deriv ((degEulerOp (lam / p))^[n] g) (x ^ p)) := by rw [hpow_eq]

/-- **Proposition 10** (`main.tex:385--391`, Equation `(41)`):
For all $\lambda, a, p \in \mathbb{R}$, $n \in \mathbb{N}$, and $x > 0$,
$x^{n\lambda} \bigl(x^{1 - \lambda} D\bigr)^n e^{a x^p} =
p^n \mathrm{Bel}_{n, \lambda / p}(a x^p) e^{a x^p}$. -/
theorem prop10_degEulerOp_iter_exp_rpow (lam a p : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ ((n : ℝ) * lam) * (degEulerOp lam)^[n] (fun y : ℝ ↦ Real.exp (a * y ^ p)) x =
      p ^ n * degBell (lam / p) (a * x ^ p) n * Real.exp (a * x ^ p) := by
  by_cases hp : p = 0
  · subst hp
    cases n with
    | zero => simp
    | succ n =>
      have hcongr : (degEulerOp lam)^[n + 1] (fun y : ℝ ↦ Real.exp (a * y ^ (0 : ℝ))) x =
          (degEulerOp lam)^[n + 1] (fun _ : ℝ ↦ Real.exp a) x := by
        refine degEulerOp_iter_congr_open isOpen_Ioi (fun y _ ↦ by simp) (n + 1) hx
      rw [hcongr, degEulerOp_iter_const]
      simp
  · have hg : ContDiff ℝ ∞ (fun u : ℝ ↦ Real.exp (a * u)) := by fun_prop
    have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
    rw [degEulerOp_iter_comp_rpow hp hg n hx, degEulerOp_iter_exp_mul (lam / p) a n hxp]
    have hcancel : x ^ ((n : ℝ) * lam) * (x ^ p) ^ (-(n : ℝ) * (lam / p)) = 1 := by
      rw [← Real.rpow_mul hx.le, ← Real.rpow_add hx]
      have hexp0 : (n : ℝ) * lam + p * (-(n : ℝ) * (lam / p)) = 0 := by
        field_simp [hp]
        ring
      rw [hexp0, Real.rpow_zero]
    calc
      x ^ ((n : ℝ) * lam) *
          (p ^ n * ((x ^ p) ^ (-(n : ℝ) * (lam / p)) * degBell (lam / p) (a * x ^ p) n *
            Real.exp (a * x ^ p)))
          = p ^ n * (x ^ ((n : ℝ) * lam) * (x ^ p) ^ (-(n : ℝ) * (lam / p))) *
              degBell (lam / p) (a * x ^ p) n * Real.exp (a * x ^ p) := by ring
      _ = p ^ n * degBell (lam / p) (a * x ^ p) n * Real.exp (a * x ^ p) := by
            rw [hcancel]; ring

end DegEulerOp

end Papers.arxiv_2108_06260
