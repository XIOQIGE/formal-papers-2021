module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Haritha, K. V. S. Shiv Chaitanya,
   "Random Matrices and Quantum Hamilton-Jacobi Method", arXiv:2107.06494 (v1),
   https://arxiv.org/abs/2107.06494, DOI: https://doi.org/10.1140/epjs/s11734-021-00363-y.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06494.Defs
public import PaperLib.Analysis.OrthogonalPolynomials.StieltjesElectrostatic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Stieltjes Electrostatic Equilibrium and Complex Burgers Pole Dynamics

Formalizes (under standard Lean axioms) the Stieltjes electrostatic variational characterization
of Jacobi and Hermite zeros (Section 2), the Cole–Hopf derivation of the stationary complex
Burgers equation from the quantum Hamilton–Jacobi Riccati equation (Section 4), and the
Choodnovsky–Choodnovsky moving-pole expansion for the time-dependent complex Burgers equation
(Section 4) from *Random Matrices and Quantum Hamilton-Jacobi Method* (`arXiv:2107.06494v1`).

## Main declarations

* Stieltjes electrostatic model and Hermite Dyson equilibrium:
  `theorem1_stieltjes_jacobi_minimum`, `stieltjes_polynomial_logDeriv`,
  `dyson_hermite_equilibrium_iff`, `dyson_nodal_hermite_ode_at_roots`,
  `physicistsHermiteR_ode_complex`, `literal_hor_refuted`.
* Cole–Hopf transformation to the stationary complex Burgers equation:
  `coleHopf_stationary_burgers`, `coleHopf_stationary_burgers_u_neg`, `literal_bugy_refuted`.
* Time-dependent complex Burgers moving-pole expansion and Calogero–Kirchhoff system:
  `burgersPoleAnsatz_hasDerivAt_t`, `burgersPoleAnsatz_hasDerivAt_z`,
  `burgersPoleAnsatz_second_deriv_z`, `burgersPoleAnsatz_residue_expansion`,
  `burgersPoleExpansion_iff_calogeroKirchhoff`, `literal_ufie_refuted`.

## Source correspondence

Corresponds to `arXiv:2107.06494v1`:
* Eqs. (14)–(17), (19) (Section 2, Theorem 1): Stieltjes electrostatic minimum for Jacobi zeros,
  nodal logarithmic derivative identity, Hermite equilibrium, and the Hermite ODE solution.
* Eq. (31) (Section 4, Theorem 5): differentiation of the QHJ Riccati equation (Eq. (6)) to the
  stationary complex Burgers equation.
* Eqs. (32)–(33) (Section 4, Theorem 6): moving-pole ansatz for the time-dependent complex
  Burgers equation and its Calogero–Kirchhoff pole-velocity equivalence.
-/

public section

namespace Papers.arxiv_2107_06494

open scoped Topology

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun u : ℝ ↦ (f u : ℂ)) (f' : ℂ) x := by
  have h := (Complex.ofRealCLM.hasDerivAt (x := f x)).scomp x hf
  simpa [Function.comp_def] using h

private lemma deriv_deriv_ofReal_comp {f : ℝ → ℝ} {x : ℝ}
    (hf₁ : ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ f u) (hf₂ : DifferentiableAt ℝ (deriv f) x) :
    deriv (deriv (fun u : ℝ ↦ (f u : ℂ))) x = ((deriv (deriv f) x : ℝ) : ℂ) := by
  have hd1 : (fun u : ℝ ↦ deriv (fun y : ℝ ↦ (f y : ℂ)) u) =ᶠ[𝓝 x]
      fun u : ℝ ↦ ((deriv f u : ℝ) : ℂ) :=
    hf₁.mono fun u hu ↦ (hasDerivAt_ofReal_comp hu.hasDerivAt).deriv
  exact ((hasDerivAt_ofReal_comp hf₂.hasDerivAt).congr_of_eventuallyEq hd1).deriv

/-! ### 1. Stieltjes Electrostatic Model and Hermite Dyson Equilibrium -/

section StieltjesAndHermite

/-- Variational characterization of Jacobi zeros: for `p > 0` and `q > 0`, a point
`x : Fin n → ℝ` lies in `Polynomial.stieltjesSimplex n` and minimizes the logarithmic
electrostatic energy `Polynomial.stieltjesJacobiEnergy p q` on `Polynomial.stieltjesSimplex n`
if and only if `x = Polynomial.jacobiZero (2 * p - 1) (2 * q - 1) n`. -/
theorem theorem1_stieltjes_jacobi_minimum {n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (x : Fin n → ℝ) :
    (x ∈ Polynomial.stieltjesSimplex n ∧
        IsMinOn (Polynomial.stieltjesJacobiEnergy p q)
          (Polynomial.stieltjesSimplex n) x) ↔
      x = Polynomial.jacobiZero (2 * p - 1) (2 * q - 1) n :=
  Polynomial.stieltjesJacobiEnergy_isMinOn_iff_jacobiZero hp hq x

/-- Stieltjes nodal logarithmic-derivative identity: for an injective tuple `x : Fin n → K` over
a characteristic-zero field and `f = ∏ k, (X - C (x k))`, at every node `x j` we have
`f''(x j) / (2 * f'(x j)) = ∑ k ∈ Finset.univ.erase j, (x j - x k)⁻¹`. -/
theorem stieltjes_polynomial_logDeriv {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {x : Fin n → K} (hx : Function.Injective x) (j : Fin n) :
    (∏ k : Fin n, (Polynomial.X - Polynomial.C (x k))).derivative.derivative.eval (x j) /
        (2 * (∏ k : Fin n, (Polynomial.X - Polynomial.C (x k))).derivative.eval (x j)) =
      ∑ k ∈ Finset.univ.erase j, (x j - x k)⁻¹ :=
  Polynomial.stieltjes_logDeriv_eq_second_deriv_div hx j

/-- Dyson log-gas equilibrium characterization: a strictly increasing `n`-tuple `x : Fin n → ℝ`
satisfies `∑ k ∈ Finset.univ.erase j, (x j - x k)⁻¹ - x j = 0` for all `j : Fin n` if and only
if `x = Polynomial.hermiteZero n`. -/
theorem dyson_hermite_equilibrium_iff {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    (∀ j : Fin n, (∑ k ∈ Finset.univ.erase j, (x j - x k)⁻¹) - x j = 0) ↔
      x = Polynomial.hermiteZero n :=
  Polynomial.hermiteEquilibrium_iff_hermiteZero hx

/-- Equivalence between the Dyson force-balance equation at an injective configuration
`x : Fin n → ℝ` and the Hermite-type nodal condition `f''(x j) - 2 * x j * f'(x j) = 0` for
`f = ∏ k, (X - C (x k))`. -/
theorem dyson_nodal_hermite_ode_at_roots {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (j : Fin n) :
    (∑ k ∈ Finset.univ.erase j, (x j - x k)⁻¹) - x j = 0 ↔
      (∏ k : Fin n, (Polynomial.X - Polynomial.C (x k))).derivative.derivative.eval (x j) -
        2 * x j * (∏ k : Fin n, (Polynomial.X - Polynomial.C (x k))).derivative.eval (x j) =
          0 := by
  let f : Polynomial ℝ := ∏ k : Fin n, (Polynomial.X - Polynomial.C (x k))
  have hf'_ne : f.derivative.eval (x j) ≠ 0 :=
    Polynomial.eval_derivative_prod_X_sub_C_ne_zero hx j
  have hlog : f.derivative.derivative.eval (x j) / (2 * f.derivative.eval (x j)) =
      ∑ k ∈ Finset.univ.erase j, (x j - x k)⁻¹ :=
    stieltjes_polynomial_logDeriv hx j
  have hfac : f.derivative.derivative.eval (x j) - 2 * x j * f.derivative.eval (x j) =
      (2 * f.derivative.eval (x j)) *
        ((∑ k ∈ Finset.univ.erase j, (x j - x k)⁻¹) - x j) := by
    rw [← hlog]
    field_simp [hf'_ne]
  rw [hfac, mul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero hf'_ne)]

/-- Complexified solution of the physicists' Hermite differential equation: for every `n : ℕ`,
`c : ℂ`, and `x : ℝ`, the scalar multiple `f(y) = c * H_n(y)` satisfies
`f''(x) - 2 * x * f'(x) + 2 * n * f(x) = 0`. -/
theorem physicistsHermiteR_ode_complex (n : ℕ) (c : ℂ) (x : ℝ) :
    let f : ℝ → ℂ := fun y ↦ c * (((Polynomial.physicistsHermiteR n).eval y : ℝ) : ℂ)
    deriv (deriv f) x - 2 * (x : ℂ) * deriv f x + 2 * (n : ℂ) * f x = 0 := by
  intro f
  let P : Polynomial ℝ := Polynomial.physicistsHermiteR n
  have hf_eq : f = fun y : ℝ ↦ c * ((P.eval y : ℝ) : ℂ) := rfl
  have hd1 : ∀ y : ℝ, deriv f y = c * ((P.derivative.eval y : ℝ) : ℂ) := fun y ↦ by
    rw [hf_eq]
    exact ((hasDerivAt_ofReal_comp (P.hasDerivAt y)).const_mul c).deriv
  have hd2 : deriv (deriv f) x = c * ((P.derivative.derivative.eval x : ℝ) : ℂ) := by
    rw [funext hd1]
    exact ((hasDerivAt_ofReal_comp (P.derivative.hasDerivAt x)).const_mul c).deriv
  have hode := congrArg (Polynomial.eval x) (Polynomial.physicistsHermiteR_ode n)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero] at hode
  have hC := congrArg (fun r : ℝ ↦ c * (r : ℂ)) hode
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_zero, mul_zero] at hC
  rw [hd2, hd1 x, hf_eq]
  change c * ((P.derivative.derivative.eval x : ℝ) : ℂ) -
      2 * (x : ℂ) * (c * ((P.derivative.eval x : ℝ) : ℂ)) +
      2 * (n : ℂ) * (c * ((P.eval x : ℝ) : ℂ)) = 0
  linear_combination hC

/-- Explicit counterexample at `n = 0`, `x = 1` refuting the Gaussian-weighted formula
`c * exp(-x^2 / 2) * H_0(x)` as a solution to `f''(x) - 2 x f'(x) + 2 * 0 * f(x) = 0`:
since `H_0 = 1`, `f(x) = c * Complex.exp (-((x : ℂ) ^ 2 / 2))` (`c ≠ 0`) evaluates to
`2 * c * Complex.exp (-(1 / 2 : ℂ)) ≠ 0` at `x = 1` (and fails for every `λ : ℂ` on `ℝ`). -/
theorem literal_hor_refuted {c : ℂ} (hc : c ≠ 0) :
    let f : ℝ → ℂ := fun x ↦ c * Complex.exp (-((x : ℂ) ^ 2 / 2))
    deriv (deriv f) 1 - 2 * (1 : ℂ) * deriv f 1 + 2 * (0 : ℂ) * f 1 =
      2 * c * Complex.exp (-(1 / 2 : ℂ)) ∧
      deriv (deriv f) 1 - 2 * (1 : ℂ) * deriv f 1 + 2 * (0 : ℂ) * f 1 ≠ 0 ∧
      ∀ lam : ℂ, ¬ ∀ x : ℝ,
        deriv (deriv f) x - 2 * (x : ℂ) * deriv f x + 2 * lam * f x = 0 := by
  intro f
  have hsq : ∀ y : ℝ, HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ 2) (2 * (y : ℂ)) y := fun y ↦ by
    simpa [pow_one] using (hasDerivAt_ofReal_comp (hasDerivAt_id y)).fun_pow 2
  have hd1 : ∀ y : ℝ, HasDerivAt f (-(y : ℂ) * f y) y := fun y ↦ by
    have hexp := ((hsq y).div_const 2).fun_neg.cexp.const_mul c
    refine hexp.congr_deriv ?_
    dsimp only [f]
    ring
  have hd1_eq : deriv f = fun y : ℝ ↦ -(y : ℂ) * f y := funext fun y ↦ (hd1 y).deriv
  have hd2 : ∀ x : ℝ, deriv (deriv f) x = ((x : ℂ) ^ 2 - 1) * f x := fun x ↦ by
    rw [hd1_eq]
    have hneg : HasDerivAt (fun y : ℝ ↦ -(y : ℂ)) (-1) x := by
      simpa using (hasDerivAt_ofReal_comp (hasDerivAt_id x)).fun_neg
    refine (hneg.fun_mul (hd1 x)).deriv.trans ?_
    ring
  have heval1 : deriv (deriv f) 1 - 2 * (1 : ℂ) * deriv f 1 + 2 * (0 : ℂ) * f 1 =
      2 * c * Complex.exp (-(1 / 2 : ℂ)) := by
    rw [hd2 1, hd1_eq]
    dsimp only [f]
    norm_num
    ring
  have hne1 : 2 * c * Complex.exp (-(1 / 2 : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hc) (Complex.exp_ne_zero _)
  refine ⟨heval1, heval1 ▸ hne1, fun lam hall ↦ ?_⟩
  have h0 := hall 0
  have h1 := hall 1
  rw [hd2 0, hd1_eq] at h0
  rw [hd2 1, hd1_eq] at h1
  dsimp only [f] at h0 h1
  simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, neg_zero, Complex.exp_zero, mul_one, zero_sub, neg_mul, mul_neg, sub_neg_eq_add,
    zero_mul, Complex.ofReal_one, one_pow, one_mul] at h0 h1
  have h0' : (2 * lam - 1) * c = 0 := by linear_combination h0
  have h1' : (2 * lam + 2) * (c * Complex.exp (-(1 / 2 : ℂ))) = 0 := by
    linear_combination h1
  have hl0 : 2 * lam - 1 = 0 := (mul_eq_zero.mp h0').resolve_right hc
  have hl1 : 2 * lam + 2 = 0 :=
    (mul_eq_zero.mp h1').resolve_right (mul_ne_zero hc (Complex.exp_ne_zero _))
  have h3 : (3 : ℂ) = 0 := by linear_combination hl1 - hl0
  norm_num at h3

end StieltjesAndHermite

/-! ### 2. Cole–Hopf Transformation to the Stationary Complex Burgers Equation -/

section StationaryBurgers

/-- Differentiation of the QHJ Riccati equation yields the stationary complex Burgers equation:
if `qhjRiccatiOp m hbar V E p =ᶠ[𝓝 x] 0`, `p` is twice differentiable at `x`, and `V` is
differentiable at `x`, then `stationaryBurgersResidual m hbar V p x = 0`. -/
theorem coleHopf_stationary_burgers {m hbar : ℂ} {V : ℝ → ℂ} {E : ℂ} {p : ℝ → ℂ} {x : ℝ}
    (hp : DifferentiableAt ℝ p x) (hp' : DifferentiableAt ℝ (deriv p) x)
    (hV : DifferentiableAt ℝ V x) (hqhj : qhjRiccatiOp m hbar V E p =ᶠ[𝓝 x] 0) :
    stationaryBurgersResidual m hbar V p x = 0 := by
  have hric : HasDerivAt (qhjRiccatiOp m hbar V E p)
      (stationaryBurgersResidual m hbar V p x) x := by
    rw [qhjRiccatiOp_def, stationaryBurgersResidual_apply]
    have hp2 : HasDerivAt (fun y : ℝ ↦ p y ^ 2) (2 * p x * deriv p x) x := by
      simpa [pow_one, mul_assoc] using hp.hasDerivAt.fun_pow 2
    have hdp : HasDerivAt (fun y : ℝ ↦ Complex.I * hbar * deriv p y)
        (Complex.I * hbar * deriv (deriv p) x) x :=
      hp'.hasDerivAt.const_mul (Complex.I * hbar)
    have hV2 : HasDerivAt (fun y : ℝ ↦ 2 * m * (E - V y)) (-(2 * m * deriv V x)) x := by
      have hsub : HasDerivAt (fun y : ℝ ↦ E - V y) (-deriv V x) x := by
        simpa using (hasDerivAt_const x E).fun_sub hV.hasDerivAt
      simpa [mul_neg] using hsub.const_mul (2 * m)
    exact ((hp2.fun_sub hdp).fun_sub hV2).congr_deriv (by ring)
  have hzero : HasDerivAt (fun _ : ℝ ↦ (0 : ℂ)) (stationaryBurgersResidual m hbar V p x) x :=
    hric.congr_of_eventuallyEq hqhj.symm
  exact hzero.unique (hasDerivAt_const x (0 : ℂ))

/-- Negated-momentum form `u = -p` of `coleHopf_stationary_burgers`, yielding
`i ℏ u''(x) + 2 u(x) u'(x) + 2m V'(x) = 0`. -/
theorem coleHopf_stationary_burgers_u_neg {m hbar : ℂ} {V : ℝ → ℂ} {E : ℂ} {p : ℝ → ℂ}
    {x : ℝ} (hp : DifferentiableAt ℝ p x) (hp' : DifferentiableAt ℝ (deriv p) x)
    (hV : DifferentiableAt ℝ V x) (hqhj : qhjRiccatiOp m hbar V E p =ᶠ[𝓝 x] 0) :
    let u : ℝ → ℂ := -p
    Complex.I * hbar * deriv (deriv u) x + 2 * u x * deriv u x + 2 * m * deriv V x = 0 := by
  intro u
  have hburg := coleHopf_stationary_burgers hp hp' hV hqhj
  rw [stationaryBurgersResidual_apply] at hburg
  have hu1 : deriv u = fun y ↦ -deriv p y := by
    change deriv (-p) = fun y ↦ -deriv p y
    exact deriv.neg'
  have hu2 : deriv (deriv u) x = -deriv (deriv p) x := by
    rw [hu1]
    exact hp'.hasDerivAt.fun_neg.deriv
  have hu0 : u x = -p x := rfl
  have hu1x : deriv u x = -deriv p x := congrFun hu1 x
  rw [hu2, hu0, hu1x]
  linear_combination hburg

/-- Explicit witness refuting the literal stationary Burgers sign `-i ℏ p'' - 2 p p' + V' = 0`:
for `V = 0`, `hbar = 1`, `m = 1 / 2`, `E = 0`, and `p(x) = -i / x`, `p` solves the QHJ Riccati
equation everywhere away from `0` and has vanishing `stationaryBurgersResidual` at `x = 1`, yet
`literalBurgersResidual 1 V p 1 = -4 ≠ 0`. -/
theorem literal_bugy_refuted :
    let V : ℝ → ℂ := fun _ ↦ 0
    let p : ℝ → ℂ := fun x ↦ -Complex.I / (x : ℂ)
    (∀ x : ℝ, x ≠ 0 → qhjRiccatiOp (1 / 2) 1 V 0 p x = 0) ∧
      stationaryBurgersResidual (1 / 2) 1 V p 1 = 0 ∧
      literalBurgersResidual 1 V p 1 = -4 ∧
      literalBurgersResidual 1 V p 1 ≠ 0 := by
  intro V p
  have hofR : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 y := fun y ↦
    hasDerivAt_ofReal_comp (hasDerivAt_id y)
  have hp_hd : ∀ y : ℝ, y ≠ 0 → HasDerivAt p (Complex.I / (y : ℂ) ^ 2) y := fun y hy ↦ by
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
    have hinv : HasDerivAt (fun t : ℝ ↦ (t : ℂ)⁻¹) (-((y : ℂ) ^ 2)⁻¹) y :=
      ((hofR y).fun_inv hyC).congr_deriv (by ring)
    have hmul := hinv.const_mul (-Complex.I)
    refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · dsimp only [p]; rw [div_eq_mul_inv]
    · simp only [neg_mul, mul_neg, neg_neg, div_eq_mul_inv]
  have hp_diff : ∀ y : ℝ, y ≠ 0 → DifferentiableAt ℝ p y := fun y hy ↦
    (hp_hd y hy).differentiableAt
  have hric : ∀ x : ℝ, x ≠ 0 → qhjRiccatiOp (1 / 2) 1 V 0 p x = 0 := fun x hx ↦ by
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    rw [qhjRiccatiOp_apply, (hp_hd x hx).deriv]
    dsimp only [V, p]
    field_simp [hxC]
    rw [Complex.I_sq]
    ring
  have hd1_ev : deriv p =ᶠ[𝓝 (1 : ℝ)] fun y : ℝ ↦ Complex.I / (y : ℂ) ^ 2 := by
    filter_upwards [compl_singleton_mem_nhds (one_ne_zero (α := ℝ))] with y hy
    exact (hp_hd y hy).deriv
  have hd2_1 : HasDerivAt (fun y : ℝ ↦ Complex.I / (y : ℂ) ^ 2) (-2 * Complex.I) 1 := by
    have hsq : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ 2) 2 1 := by
      simpa [Complex.ofReal_one] using (hofR 1).fun_pow 2
    have hinv : HasDerivAt (fun y : ℝ ↦ ((y : ℂ) ^ 2)⁻¹) (-2) 1 := by
      have h := hsq.fun_inv (by norm_num : ((1 : ℝ) : ℂ) ^ 2 ≠ 0)
      simpa [Complex.ofReal_one] using h
    refine (hinv.const_mul Complex.I).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_) |>.congr_deriv (by ring)
    rw [div_eq_mul_inv]
  have hp' : DifferentiableAt ℝ (deriv p) 1 :=
    (hd2_1.congr_of_eventuallyEq hd1_ev).differentiableAt
  have hd2_val : deriv (deriv p) 1 = -2 * Complex.I :=
    (hd2_1.congr_of_eventuallyEq hd1_ev).deriv
  have hqhj_ev : qhjRiccatiOp (1 / 2) 1 V 0 p =ᶠ[𝓝 (1 : ℝ)] 0 := by
    filter_upwards [compl_singleton_mem_nhds (one_ne_zero (α := ℝ))] with y hy
    exact hric y hy
  have hstat : stationaryBurgersResidual (1 / 2) 1 V p 1 = 0 :=
    coleHopf_stationary_burgers (hp_diff 1 one_ne_zero) hp' (differentiableAt_const (0 : ℂ))
      hqhj_ev
  have hlit : literalBurgersResidual 1 V p 1 = -4 := by
    rw [literalBurgersResidual_apply, hd2_val, (hp_hd 1 one_ne_zero).deriv]
    have hV' : deriv V 1 = 0 := deriv_const 1 (0 : ℂ)
    rw [hV']
    dsimp only [p]
    simp only [Complex.ofReal_one, one_pow, div_one, mul_one, add_zero]
    linear_combination 4 * Complex.I_sq
  refine ⟨hric, hstat, hlit, ?_⟩
  rw [hlit]
  norm_num

end StationaryBurgers

/-! ### 3. Time-Dependent Complex Burgers Moving-Pole Expansion -/

section BurgersPoleExpansion

/-- Time derivative of the moving-pole ansatz `burgersPoleAnsatz hbar poles z ·` at `t` when
`z` avoids the pole set and each `poles k` is differentiable at `t`. -/
theorem burgersPoleAnsatz_hasDerivAt_t {n : ℕ} (hbar : ℂ) (poles : Fin n → ℝ → ℂ)
    {z : ℂ} {t : ℝ} (hz : z ∉ Set.range (fun k ↦ poles k t))
    (hp : ∀ k : Fin n, DifferentiableAt ℝ (poles k) t) :
    HasDerivAt (fun τ ↦ burgersPoleAnsatz hbar poles z τ)
      (∑ k : Fin n, (-Complex.I * hbar) * deriv (poles k) t / (z - poles k t) ^ 2) t := by
  have hterm : ∀ k : Fin n,
      HasDerivAt (fun τ : ℝ ↦ (-Complex.I * hbar) / (z - poles k τ))
        ((-Complex.I * hbar) * deriv (poles k) t / (z - poles k t) ^ 2) t := by
    intro k
    have hne : z - poles k t ≠ 0 := sub_ne_zero.mpr fun h ↦ hz ⟨k, h.symm⟩
    have hsub : HasDerivAt (fun τ : ℝ ↦ z - poles k τ) (-deriv (poles k) t) t := by
      simpa using (hasDerivAt_const t z).fun_sub (hp k).hasDerivAt
    have hinv : HasDerivAt (fun τ : ℝ ↦ (z - poles k τ)⁻¹)
        (-(-deriv (poles k) t) / (z - poles k t) ^ 2) t :=
      hsub.fun_inv hne
    refine (hinv.const_mul (-Complex.I * hbar)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ ?_) |>.congr_deriv ?_
    · rw [div_eq_mul_inv]
    · ring
  refine (HasDerivAt.fun_sum fun k _ ↦ hterm k).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ ?_)
  dsimp only
  rw [burgersPoleAnsatz_apply]

/-- First spatial derivative of `burgersPoleAnsatz hbar poles · t` at `z` away from the poles. -/
theorem burgersPoleAnsatz_hasDerivAt_z {n : ℕ} (hbar : ℂ) (poles : Fin n → ℝ → ℂ)
    {z : ℂ} {t : ℝ} (hz : z ∉ Set.range (fun k ↦ poles k t)) :
    HasDerivAt (fun w ↦ burgersPoleAnsatz hbar poles w t)
      (∑ k : Fin n, Complex.I * hbar / (z - poles k t) ^ 2) z := by
  have hterm : ∀ k : Fin n,
      HasDerivAt (fun w : ℂ ↦ (-Complex.I * hbar) / (w - poles k t))
        (Complex.I * hbar / (z - poles k t) ^ 2) z := by
    intro k
    have hne : z - poles k t ≠ 0 := sub_ne_zero.mpr fun h ↦ hz ⟨k, h.symm⟩
    have hsub : HasDerivAt (fun w : ℂ ↦ w - poles k t) 1 z :=
      (hasDerivAt_id z).sub_const (poles k t)
    have hinv : HasDerivAt (fun w : ℂ ↦ (w - poles k t)⁻¹)
        (-(1 : ℂ) / (z - poles k t) ^ 2) z :=
      hsub.fun_inv hne
    refine (hinv.const_mul (-Complex.I * hbar)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ ?_) |>.congr_deriv ?_
    · rw [div_eq_mul_inv]
    · ring
  refine (HasDerivAt.fun_sum fun k _ ↦ hterm k).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [burgersPoleAnsatz_apply]

/-- Second spatial derivative of `burgersPoleAnsatz hbar poles · t` at `z` away from the
poles. -/
theorem burgersPoleAnsatz_second_deriv_z {n : ℕ} (hbar : ℂ) (poles : Fin n → ℝ → ℂ)
    {z : ℂ} {t : ℝ} (hz : z ∉ Set.range (fun k ↦ poles k t)) :
    deriv (deriv (fun w ↦ burgersPoleAnsatz hbar poles w t)) z =
      ∑ k : Fin n, (-2 * Complex.I * hbar) / (z - poles k t) ^ 3 := by
  have hnhds : ∀ᶠ w in 𝓝 z, w ∉ Set.range (fun k ↦ poles k t) := by
    have hmem : ∀ k : Fin n, ∀ᶠ w in 𝓝 z, w ≠ poles k t := fun k ↦
      compl_singleton_mem_nhds fun h ↦ hz ⟨k, h.symm⟩
    exact (Filter.eventually_all.mpr hmem).mono fun w hw ⟨k, hk⟩ ↦ hw k hk.symm
  have hev : deriv (fun w ↦ burgersPoleAnsatz hbar poles w t) =ᶠ[𝓝 z]
      fun w ↦ ∑ k : Fin n, Complex.I * hbar / (w - poles k t) ^ 2 :=
    hnhds.mono fun w hw ↦ (burgersPoleAnsatz_hasDerivAt_z hbar poles hw).deriv
  have hterm : ∀ k : Fin n,
      HasDerivAt (fun w : ℂ ↦ Complex.I * hbar / (w - poles k t) ^ 2)
        ((-2 * Complex.I * hbar) / (z - poles k t) ^ 3) z := by
    intro k
    have hne : z - poles k t ≠ 0 := sub_ne_zero.mpr fun h ↦ hz ⟨k, h.symm⟩
    have hne2 : (z - poles k t) ^ 2 ≠ 0 := pow_ne_zero 2 hne
    have hsq : HasDerivAt (fun w : ℂ ↦ (w - poles k t) ^ 2) (2 * (z - poles k t)) z := by
      simpa [pow_one] using ((hasDerivAt_id z).sub_const (poles k t)).fun_pow 2
    have hinv : HasDerivAt (fun w : ℂ ↦ ((w - poles k t) ^ 2)⁻¹)
        (-(2 * (z - poles k t)) / ((z - poles k t) ^ 2) ^ 2) z :=
      hsq.fun_inv hne2
    refine (hinv.const_mul (Complex.I * hbar)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ ?_) |>.congr_deriv ?_
    · rw [div_eq_mul_inv]
    · field_simp [hne]
  exact ((HasDerivAt.fun_sum fun k _ ↦ hterm k).congr_of_eventuallyEq hev).deriv

private lemma partial_fraction_double_pole {z a b : ℂ} (hza : z ≠ a) (hzb : z ≠ b)
    (hab : a ≠ b) :
    ((z - b) * (z - a) ^ 2)⁻¹ + ((z - a) * (z - b) ^ 2)⁻¹ =
      (a - b)⁻¹ / (z - a) ^ 2 + (b - a)⁻¹ / (z - b) ^ 2 := by
  have h1 : z - a ≠ 0 := sub_ne_zero.mpr hza
  have h2 : z - b ≠ 0 := sub_ne_zero.mpr hzb
  have h3 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h4 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  field_simp [h1, h2, h3, h4]
  ring

private lemma sum_erase_swap {α : Type*} [AddCommMonoid α] {n : ℕ} (g : Fin n → Fin n → α) :
    ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, g k j =
      ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, g j k := by
  classical
  have hrewrite : ∀ (h : Fin n → Fin n → α),
      (∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, h k j) =
        ∑ k : Fin n, ∑ j : Fin n, if k = j then 0 else h k j := by
    intro h
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if k = j then 0 else h k j)
      (Finset.mem_univ k), ite_eq_left_iff.mpr (fun hk ↦ absurd rfl hk), zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right_iff.mpr (fun hk ↦ absurd hk.symm (Finset.mem_erase.mp hj).1)]
  rw [hrewrite g, Finset.sum_comm]
  symm
  rw [hrewrite (fun k j ↦ g j k)]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hkj : j = k
  · subst hkj; simp
  · simp [hkj, Ne.symm hkj]

/-- Exact partial-fraction residue expansion of `timeDepBurgersResidual` evaluated on the
moving-pole ansatz `burgersPoleAnsatz hbar poles`. -/
theorem burgersPoleAnsatz_residue_expansion {n : ℕ} (hbar : ℂ) (poles : Fin n → ℝ → ℂ)
    {z : ℂ} {t : ℝ} (hz : z ∉ Set.range (fun k ↦ poles k t))
    (hdist : ∀ j k : Fin n, j ≠ k → poles j t ≠ poles k t)
    (hp : ∀ k : Fin n, DifferentiableAt ℝ (poles k) t) :
    timeDepBurgersResidual hbar (burgersPoleAnsatz hbar poles) z t =
      ∑ k : Fin n,
        (-Complex.I * hbar) *
          (deriv (poles k) t +
            2 * Complex.I * hbar *
              ∑ j ∈ Finset.univ.erase k, (poles k t - poles j t)⁻¹) /
          (z - poles k t) ^ 2 := by
  rw [timeDepBurgersResidual_apply,
    (burgersPoleAnsatz_hasDerivAt_t hbar poles hz hp).deriv,
    (burgersPoleAnsatz_hasDerivAt_z hbar poles hz).deriv,
    burgersPoleAnsatz_second_deriv_z hbar poles hz,
    burgersPoleAnsatz_apply]
  have hmul :
      2 * (∑ j : Fin n, (-Complex.I * hbar) / (z - poles j t)) *
          (∑ k : Fin n, Complex.I * hbar / (z - poles k t) ^ 2) =
        ∑ k : Fin n, (2 * hbar ^ 2 / (z - poles k t) ^ 3 +
          2 * hbar ^ 2 *
            ∑ j ∈ Finset.univ.erase k, ((z - poles j t) * (z - poles k t) ^ 2)⁻¹) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    congr 1
    · have hne : z - poles k t ≠ 0 := sub_ne_zero.mpr fun h ↦ hz ⟨k, h.symm⟩
      field_simp [hne]
      rw [Complex.I_sq]
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc 2 * ((-Complex.I * hbar) / (z - poles j t)) *
              (Complex.I * hbar / (z - poles k t) ^ 2)
          = 2 * ((-Complex.I * Complex.I) * hbar ^ 2) *
              ((z - poles j t) * (z - poles k t) ^ 2)⁻¹ := by
              rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
        _ = 2 * hbar ^ 2 * ((z - poles j t) * (z - poles k t) ^ 2)⁻¹ := by
            rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hdisp :
      Complex.I * hbar * ∑ k : Fin n, (-2 * Complex.I * hbar) / (z - poles k t) ^ 3 =
        ∑ k : Fin n, 2 * hbar ^ 2 / (z - poles k t) ^ 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc Complex.I * hbar * ((-2 * Complex.I * hbar) / (z - poles k t) ^ 3)
        = (-2 * (Complex.I * Complex.I) * hbar ^ 2) / (z - poles k t) ^ 3 := by ring
      _ = 2 * hbar ^ 2 / (z - poles k t) ^ 3 := by
          rw [Complex.I_mul_I]; ring
  have hpf :
      2 * hbar ^ 2 * ∑ k : Fin n,
          ∑ j ∈ Finset.univ.erase k, ((z - poles j t) * (z - poles k t) ^ 2)⁻¹ =
        2 * hbar ^ 2 * ∑ k : Fin n,
          ∑ j ∈ Finset.univ.erase k, (poles k t - poles j t)⁻¹ / (z - poles k t) ^ 2 := by
    let F : Fin n → Fin n → ℂ := fun k j ↦ ((z - poles j t) * (z - poles k t) ^ 2)⁻¹
    let G : Fin n → Fin n → ℂ := fun k j ↦ (poles k t - poles j t)⁻¹ / (z - poles k t) ^ 2
    have h1 : 2 * ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, F k j =
        ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, (F k j + F j k) := by
      calc 2 * ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, F k j
          = (∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, F k j) +
              ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, F k j := two_mul _
        _ = (∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, F k j) +
              ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, F j k := by
              congr 1; exact sum_erase_swap F
        _ = ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, (F k j + F j k) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_add_distrib).symm
    have h2 : ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, (F k j + F j k) =
        ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, (G k j + G j k) := by
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      have hzk : z ≠ poles k t := fun h ↦ hz ⟨k, h.symm⟩
      have hzj : z ≠ poles j t := fun h ↦ hz ⟨j, h.symm⟩
      exact partial_fraction_double_pole hzk hzj (hdist k j hjk.symm)
    have h3 : ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, (G k j + G j k) =
        2 * ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, G k j := by
      rw [two_mul]
      calc ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, (G k j + G j k)
          = (∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, G k j) +
              ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, G j k := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_add_distrib
        _ = (∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, G k j) +
              ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, G k j := by
              congr 1; exact (sum_erase_swap G).symm
    calc 2 * hbar ^ 2 * ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, F k j
        = hbar ^ 2 * (2 * ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, F k j) := by ring
      _ = hbar ^ 2 * (2 * ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, G k j) := by
          rw [h1, h2, h3]
      _ = 2 * hbar ^ 2 * ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, G k j := by ring
  rw [hmul, hdisp, Finset.sum_add_distrib, ← Finset.mul_sum, sub_eq_add_neg, add_assoc,
    add_right_comm (∑ k : Fin n, 2 * hbar ^ 2 / (z - poles k t) ^ 3),
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  simp_rw [add_neg_cancel, Finset.sum_const_zero, zero_add]
  rw [hpf, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfac : (-Complex.I * hbar) * (2 * Complex.I * hbar) = 2 * hbar ^ 2 := by
    calc (-Complex.I * hbar) * (2 * Complex.I * hbar)
        = -2 * (Complex.I * Complex.I) * hbar ^ 2 := by ring
      _ = 2 * hbar ^ 2 := by rw [Complex.I_mul_I]; ring
  rw [mul_add, add_div, ← mul_assoc (-Complex.I * hbar), hfac, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Choodnovsky–Choodnovsky equivalence for the complex Burgers pole expansion: for `hbar ≠ 0`
and pairwise distinct differentiable pole curves `poles : Fin n → ℝ → ℂ` at `t`, the ansatz
`burgersPoleAnsatz hbar poles` solves the time-dependent complex Burgers equation at `t` away
from the poles if and only if the Calogero–Kirchhoff pole-velocity system
`deriv (poles k) t = -2 * I * hbar * ∑ j ≠ k, (poles k t - poles j t)⁻¹` holds for every `k`. -/
theorem burgersPoleExpansion_iff_calogeroKirchhoff {n : ℕ} {hbar : ℂ} (hhbar : hbar ≠ 0)
    (poles : Fin n → ℝ → ℂ) {t : ℝ}
    (hdist : ∀ j k : Fin n, j ≠ k → poles j t ≠ poles k t)
    (hp : ∀ k : Fin n, DifferentiableAt ℝ (poles k) t) :
    (∀ z : ℂ, (∀ k : Fin n, z ≠ poles k t) →
        timeDepBurgersResidual hbar (burgersPoleAnsatz hbar poles) z t = 0) ↔
      (∀ k : Fin n, deriv (poles k) t =
        -2 * Complex.I * hbar *
          ∑ j ∈ Finset.univ.erase k, (poles k t - poles j t)⁻¹) := by
  constructor
  · intro hres k₀
    let c : Fin n → ℂ := fun k ↦
      (-Complex.I * hbar) *
        (deriv (poles k) t +
          2 * Complex.I * hbar * ∑ j ∈ Finset.univ.erase k, (poles k t - poles j t)⁻¹)
    let g : ℂ → ℂ := fun z ↦
      c k₀ + ∑ k ∈ Finset.univ.erase k₀, c k * ((z - poles k₀ t) ^ 2 / (z - poles k t) ^ 2)
    have hg_zero : ∀ᶠ z in 𝓝[≠] (poles k₀ t), g z = 0 := by
      have hall : ∀ᶠ z in 𝓝[≠] (poles k₀ t), ∀ k : Fin n, z ≠ poles k t := by
        rw [Filter.eventually_all]
        intro k
        by_cases hk : k = k₀
        · subst hk; exact self_mem_nhdsWithin
        · exact nhdsWithin_le_nhds (compl_singleton_mem_nhds (hdist k₀ k (Ne.symm hk)))
      refine hall.mono fun z hz ↦ ?_
      have hz_range : z ∉ Set.range (fun k ↦ poles k t) := fun ⟨k, hk⟩ ↦ hz k hk.symm
      have hexp := burgersPoleAnsatz_residue_expansion hbar poles hz_range hdist hp
      rw [hres z hz] at hexp
      have hmul := congrArg (· * (z - poles k₀ t) ^ 2) hexp.symm
      rw [zero_mul, Finset.sum_mul,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)] at hmul
      have hne0 : (z - poles k₀ t) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (hz k₀))
      dsimp only [g]
      rw [← hmul]
      congr 1
      · exact (div_mul_cancel₀ (c k₀) hne0).symm
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [c]; ring
    have hg_tendsto : Filter.Tendsto g (𝓝[≠] (poles k₀ t)) (𝓝 (c k₀)) := by
      have hterm : ∀ k ∈ Finset.univ.erase k₀,
          Filter.Tendsto (fun z : ℂ ↦ c k * ((z - poles k₀ t) ^ 2 / (z - poles k t) ^ 2))
            (𝓝[≠] (poles k₀ t)) (𝓝 0) := by
        intro k hk
        have hne : poles k₀ t - poles k t ≠ 0 :=
          sub_ne_zero.mpr (hdist k₀ k (Finset.mem_erase.mp hk).1.symm)
        have hcont : ContinuousAt
            (fun z : ℂ ↦ c k * ((z - poles k₀ t) ^ 2 / (z - poles k t) ^ 2)) (poles k₀ t) := by
          refine ContinuousAt.mul continuousAt_const (ContinuousAt.div ?_ ?_ (pow_ne_zero 2 hne))
          · exact (continuousAt_id.sub continuousAt_const).pow 2
          · exact (continuousAt_id.sub continuousAt_const).pow 2
        have hval : c k * ((poles k₀ t - poles k₀ t) ^ 2 / (poles k₀ t - poles k t) ^ 2) = 0 := by
          simp
        rw [← hval]
        exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hsum : Filter.Tendsto
          (fun z : ℂ ↦
            ∑ k ∈ Finset.univ.erase k₀, c k * ((z - poles k₀ t) ^ 2 / (z - poles k t) ^ 2))
          (𝓝[≠] (poles k₀ t)) (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.univ.erase k₀) hterm
      simpa [g] using tendsto_const_nhds.add hsum
    have hg_tendsto0 : Filter.Tendsto g (𝓝[≠] (poles k₀ t)) (𝓝 0) :=
      tendsto_const_nhds.congr' (hg_zero.mono fun _ hz ↦ hz.symm)
    have hc0 : c k₀ = 0 := tendsto_nhds_unique hg_tendsto hg_tendsto0
    have hcoeff : -Complex.I * hbar ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hhbar
    have hinner : deriv (poles k₀) t +
        2 * Complex.I * hbar *
          ∑ j ∈ Finset.univ.erase k₀, (poles k₀ t - poles j t)⁻¹ = 0 :=
      (mul_eq_zero.mp hc0).resolve_left hcoeff
    linear_combination hinner
  · intro hck z hz
    have hz_range : z ∉ Set.range (fun k ↦ poles k t) := fun ⟨k, hk⟩ ↦ hz k hk.symm
    rw [burgersPoleAnsatz_residue_expansion hbar poles hz_range hdist hp]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hck k]
    simp

/-- Explicit 2-pole counterexample refuting the literal pole-velocity equation
`x_k' = ∑_{j ≠ k} (x_j - x_k)⁻¹` (and `x_k' = ∑_{j ≠ k} (x_k - x_j)⁻¹`): for `hbar = 1`,
`poles 0 τ = -1 + i τ` and `poles 1 τ = 1 - i τ` satisfy the Calogero–Kirchhoff system and
solve `timeDepBurgersResidual 1 (burgersPoleAnsatz 1 poles) z 0 = 0` for all `z ∉ {-1, 1}`,
whereas `deriv (poles 0) 0 = i` equals neither `1 / 2` nor `-1 / 2`. -/
theorem literal_ufie_refuted :
    let poles : Fin 2 → ℝ → ℂ := fun k τ ↦
      if k.val = 0 then -1 + Complex.I * (τ : ℂ) else 1 - Complex.I * (τ : ℂ)
    (∀ j k : Fin 2, j ≠ k → poles j 0 ≠ poles k 0) ∧
      (∀ k : Fin 2, DifferentiableAt ℝ (poles k) 0) ∧
      (∀ z : ℂ, (∀ k : Fin 2, z ≠ poles k 0) →
        timeDepBurgersResidual 1 (burgersPoleAnsatz 1 poles) z 0 = 0) ∧
      deriv (poles 0) 0 ≠ ∑ j ∈ Finset.univ.erase 0, (poles j 0 - poles 0 0)⁻¹ ∧
      deriv (poles 0) 0 ≠ ∑ j ∈ Finset.univ.erase 0, (poles 0 0 - poles j 0)⁻¹ := by
  intro poles
  have hofR : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 0 :=
    hasDerivAt_ofReal_comp (hasDerivAt_id 0)
  have hd0 : HasDerivAt (poles 0) Complex.I 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (-1 : ℂ)).add (hofR.const_mul Complex.I)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_) |>.congr_deriv ?_
    · simp [poles]
    · ring
  have hd1 : HasDerivAt (poles 1) (-Complex.I) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℂ)).sub (hofR.const_mul Complex.I)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_) |>.congr_deriv ?_
    · simp [poles]
    · ring
  have hdist : ∀ j k : Fin 2, j ≠ k → poles j 0 ≠ poles k 0 := by
    intro j k hjk
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · simp [poles]; norm_num
    · simp [poles]; norm_num
    · exact absurd rfl hjk
  have hp_diff : ∀ k : Fin 2, DifferentiableAt ℝ (poles k) 0 := by
    intro k
    fin_cases k
    · exact hd0.differentiableAt
    · exact hd1.differentiableAt
  have hck : ∀ k : Fin 2, deriv (poles k) 0 =
      -2 * Complex.I * 1 * ∑ j ∈ Finset.univ.erase k, (poles k 0 - poles j 0)⁻¹ := by
    have hck0 : deriv (poles 0) 0 =
        -2 * Complex.I * 1 * ∑ j ∈ Finset.univ.erase (0 : Fin 2), (poles 0 0 - poles j 0)⁻¹ := by
      rw [hd0.deriv]
      have her0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [her0, Finset.sum_singleton]
      simp [poles]
      ring
    have hck1 : deriv (poles 1) 0 =
        -2 * Complex.I * 1 * ∑ j ∈ Finset.univ.erase (1 : Fin 2), (poles 1 0 - poles j 0)⁻¹ := by
      rw [hd1.deriv]
      have her1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [her1, Finset.sum_singleton]
      simp [poles]
      ring
    intro k
    fin_cases k
    · exact hck0
    · exact hck1
  have hres : ∀ z : ℂ, (∀ k : Fin 2, z ≠ poles k 0) →
      timeDepBurgersResidual 1 (burgersPoleAnsatz 1 poles) z 0 = 0 :=
    (burgersPoleExpansion_iff_calogeroKirchhoff one_ne_zero poles hdist hp_diff).mpr hck
  have hne_swap : deriv (poles 0) 0 ≠
      ∑ j ∈ Finset.univ.erase 0, (poles j 0 - poles 0 0)⁻¹ := by
    rw [hd0.deriv]
    have her0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [her0, Finset.sum_singleton]
    intro heq
    dsimp only [poles] at heq
    norm_num at heq
    have him := congrArg Complex.im heq
    norm_num at him
  have hne_same : deriv (poles 0) 0 ≠
      ∑ j ∈ Finset.univ.erase 0, (poles 0 0 - poles j 0)⁻¹ := by
    rw [hd0.deriv]
    have her0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [her0, Finset.sum_singleton]
    intro heq
    dsimp only [poles] at heq
    norm_num at heq
    have him := congrArg Complex.im heq
    norm_num at him
  exact ⟨hdist, hp_diff, hres, hne_swap, hne_same⟩

end BurgersPoleExpansion

end Papers.arxiv_2107_06494
