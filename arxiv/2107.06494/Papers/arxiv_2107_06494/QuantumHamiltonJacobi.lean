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
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
public import TauCeti.Analysis.Contour.Argument.Cycle

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quantum Hamilton–Jacobi, Action Quantization, SUSY, and Bound-State Illustrations

Formalizes (under standard Lean axioms) the 1D stationary and time-dependent Cole–Hopf / QHJ
equivalences, exact contour action quantization, supersymmetric partner factorization, and exact
bound-state / weight-function illustrations from *Random Matrices and Quantum Hamilton-Jacobi
Method* (`arXiv:2107.06494v1`).

## Main declarations

* Stationary Cole–Hopf and QHJ Riccati equivalence: `coleHopfWave_hasDerivAt`,
  `coleHopfWave_deriv`, `coleHopfWave_second_deriv`, `schrodingerOp_coleHopfWave_eq`,
  `coleHopf_schrodinger_iff_qhj`, `logDeriv_coleHopfWave_eq`, `literal_lg1_eq_neg_deriv`,
  `literal_lg1_refuted`.
* Exact contour action quantization: `contourActionAngle_eq_winding_sum`,
  `contourActionAngle_circle_roots_mul_cexp`, `contourActionAngle_circle_pow`.
* Time-dependent Cole–Hopf / QHJ separation: `timeDepSchrodingerResidual_coleHopf_eq`,
  `timeDepColeHopf_schrodinger_iff_qhj`, `timeDepQhj_stationary_separation`.
* Supersymmetric quantum mechanics factorization: `susyRaising_susyLowering_eq`,
  `susyLowering_susyRaising_eq`, `schrodingerOp_eq_susyRaising_susyLowering`.
* Bound-state illustrations and classical orthogonal polynomial ODE bridges:
  `harmonicOscillator_susyPartnerPlus`, `hermiteFunction_zero_susyLowering`,
  `hermiteFunction_schrodinger_ode_real`, `hermiteFunction_schrodinger_ode`,
  `coulombWeight_logDeriv`, `coulombRadial_ode_real`, `coulombRadial_schrodinger_ode`,
  `jacobiWeight_logDeriv`, `jacobiPoly_ode_with_weightLogDeriv`,
  `jacobiWeight_schrodinger_ode_real`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.06494v1`):
* `\label{sc}`, `\label{lg1}`:
  Section 1 stationary Cole–Hopf and QHJ Riccati equivalence.
* `\label{act}`: Section 1 exact contour action quantization rule.
* `\label{hp}`, `\label{qhji}`: Appendix 7.1 time-dependent Cole–Hopf and
  stationary separation.
* `\label{eq:A}`, `\label{gh}`: Appendix 7.2 SUSY factorization.
* `\label{wio}` and Section 6: Harmonic oscillator (`TauCeti.hermiteFunction`), Coulomb /
  generalized Laguerre radial ODE (`Polynomial.genLaguerre_ode`), and Jacobi weight /
  Jacobi ODE bridge (`Polynomial.jacobiPoly_ode`).

## Formalization Notes

* Equation `\label{lg1}` (`main.tex:59`) writes `p = i \hbar \frac{d}{dx} \ln \psi(x)`, which has
  the opposite sign from `\psi = \exp(i S / \hbar)` and `p = S'(x)`;
  the exact identity is `p = -i \hbar \psi' / \psi` (`logDeriv_coleHopfWave_eq`), matching
  `\label{uf4}` and `\label{act}`, while the literal `+i\hbar` formula is refuted by
  `literal_lg1_refuted`.
-/

public section

namespace Papers.arxiv_2107_06494

open scoped Topology Real Interval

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

/-! ### 1. Stationary Cole–Hopf and QHJ Riccati Equivalence -/

section StationaryColeHopf

/-- First derivative of the Cole–Hopf wave function `coleHopfWave hbar S` at `x` from a
`HasDerivAt` witness for `S` (holds uniformly for all `hbar : ℂ` by scalar-multiple
differentiation of `Complex.I / hbar • S`). -/
theorem coleHopfWave_hasDerivAt {hbar : ℂ} {S : ℝ → ℂ} {s' : ℂ} {x : ℝ}
    (hS : HasDerivAt S s' x) :
    HasDerivAt (coleHopfWave hbar S) ((Complex.I * s' / hbar) * coleHopfWave hbar S x) x := by
  have h1 : HasDerivAt (fun y ↦ Complex.exp (Complex.I * S y / hbar))
      ((Complex.I * s' / hbar) * Complex.exp (Complex.I * S x / hbar)) x := by
    simpa [mul_comm] using ((hS.const_mul Complex.I).div_const hbar).cexp
  rw [← coleHopfWave_def, ← coleHopfWave_apply] at h1; exact h1

/-- Pointwise `deriv` of `coleHopfWave hbar S` when `S` is differentiable at `x` (holds uniformly
for all `hbar : ℂ`). -/
theorem coleHopfWave_deriv {hbar : ℂ} {S : ℝ → ℂ} {x : ℝ} (hS : DifferentiableAt ℝ S x) :
    deriv (coleHopfWave hbar S) x = (Complex.I * deriv S x / hbar) * coleHopfWave hbar S x :=
  (coleHopfWave_hasDerivAt hS.hasDerivAt).deriv

/-- Second derivative of `coleHopfWave hbar S` at `x` when `S` is differentiable near `x` and
`deriv S` is differentiable at `x` (`hbar ≠ 0`). -/
theorem coleHopfWave_second_deriv {hbar : ℂ} (hhbar : hbar ≠ 0) {S : ℝ → ℂ} {x : ℝ}
    (hS₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ S y) (hS₂ : DifferentiableAt ℝ (deriv S) x) :
    deriv (deriv (coleHopfWave hbar S)) x =
      ((Complex.I * hbar * deriv (deriv S) x - deriv S x ^ 2) / hbar ^ 2) *
        coleHopfWave hbar S x := by
  have heq : deriv (coleHopfWave hbar S) =ᶠ[𝓝 x]
      fun y ↦ (Complex.I * deriv S y / hbar) * coleHopfWave hbar S y :=
    hS₁.mono fun y hy ↦ coleHopfWave_deriv hy
  have hd_fac : HasDerivAt (fun y ↦ Complex.I * deriv S y / hbar)
      (Complex.I * deriv (deriv S) x / hbar) x :=
    (hS₂.hasDerivAt.const_mul Complex.I).div_const hbar
  have hd_wave := coleHopfWave_hasDerivAt (hbar := hbar) hS₁.self_of_nhds.hasDerivAt
  rw [((hd_fac.fun_mul hd_wave).congr_of_eventuallyEq heq).deriv]
  field_simp [hhbar]; ring_nf; rw [Complex.I_sq]; ring

/-- Exact factorized identity relating the stationary Schrödinger operator on
`coleHopfWave hbar S` to the QHJ Riccati operator on `deriv S`. -/
theorem schrodingerOp_coleHopfWave_eq {m hbar : ℂ} (hm : m ≠ 0) (hhbar : hbar ≠ 0)
    (V : ℝ → ℂ) (E : ℂ) {S : ℝ → ℂ} {x : ℝ}
    (hS₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ S y) (hS₂ : DifferentiableAt ℝ (deriv S) x) :
    schrodingerOp m hbar V E (coleHopfWave hbar S) x =
      (2 * m)⁻¹ * coleHopfWave hbar S x * qhjRiccatiOp m hbar V E (deriv S) x := by
  rw [schrodingerOp_apply, qhjRiccatiOp_apply, coleHopfWave_second_deriv hhbar hS₁ hS₂]
  have h2m : (2 : ℂ) * m ≠ 0 := mul_ne_zero two_ne_zero hm
  field_simp [hhbar, h2m]; ring

/-- Equivalence between the stationary Schrödinger equation for `coleHopfWave hbar S` and the
quantum Hamilton–Jacobi Riccati equation for `deriv S`. -/
theorem coleHopf_schrodinger_iff_qhj {m hbar : ℂ} (hm : m ≠ 0) (hhbar : hbar ≠ 0)
    (V : ℝ → ℂ) (E : ℂ) {S : ℝ → ℂ} {x : ℝ}
    (hS₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ S y) (hS₂ : DifferentiableAt ℝ (deriv S) x) :
    schrodingerOp m hbar V E (coleHopfWave hbar S) x = 0 ↔
      qhjRiccatiOp m hbar V E (deriv S) x = 0 := by
  rw [schrodingerOp_coleHopfWave_eq hm hhbar V E hS₁ hS₂]
  have hfac : (2 * m)⁻¹ * coleHopfWave hbar S x ≠ 0 := by
    refine mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero hm)) ?_
    rw [coleHopfWave_apply]; exact Complex.exp_ne_zero _
  exact mul_eq_zero.trans (or_iff_right hfac)

/-- Exact logarithmic-derivative momentum identity `-i \hbar \psi'(x)/\psi(x) = S'(x)` for the
Cole–Hopf wave function `coleHopfWave hbar S`. -/
theorem logDeriv_coleHopfWave_eq {hbar : ℂ} (hhbar : hbar ≠ 0) {S : ℝ → ℂ} {x : ℝ}
    (hS : DifferentiableAt ℝ S x) :
    -Complex.I * hbar * (deriv (coleHopfWave hbar S) x / coleHopfWave hbar S x) = deriv S x := by
  rw [coleHopfWave_deriv hS]
  have hw : coleHopfWave hbar S x ≠ 0 := by rw [coleHopfWave_apply]; exact Complex.exp_ne_zero _
  field_simp [hhbar, hw]; rw [Complex.I_sq]; ring

/-- The literal expression `i \hbar \psi'(x)/\psi(x)` evaluates to `-S'(x)` for
`coleHopfWave hbar S`. -/
theorem literal_lg1_eq_neg_deriv {hbar : ℂ} (hhbar : hbar ≠ 0) {S : ℝ → ℂ} {x : ℝ}
    (hS : DifferentiableAt ℝ S x) :
    Complex.I * hbar * (deriv (coleHopfWave hbar S) x / coleHopfWave hbar S x) = -deriv S x := by
  linear_combination -(logDeriv_coleHopfWave_eq hhbar hS)

/-- Explicit counterexample refuting the literal `+i\hbar \psi'(x)/\psi(x) = S'(x)` formula on a
genuine stationary Schrödinger solution (`m = 1/2`, `hbar = 1`, `V = 0`, `E = 1`, `S(y) = y`). -/
theorem literal_lg1_refuted :
    ∃ (m hbar : ℂ) (V : ℝ → ℂ) (E : ℂ) (S : ℝ → ℂ) (x : ℝ),
      m ≠ 0 ∧ hbar ≠ 0 ∧ DifferentiableAt ℝ S x ∧
        schrodingerOp m hbar V E (coleHopfWave hbar S) x = 0 ∧
        Complex.I * hbar * (deriv (coleHopfWave hbar S) x / coleHopfWave hbar S x) ≠
          deriv S x := by
  let S : ℝ → ℂ := fun y ↦ (y : ℂ)
  have hS : ∀ y : ℝ, DifferentiableAt ℝ S y := fun y ↦
    (hasDerivAt_ofReal_comp (hasDerivAt_id y)).differentiableAt
  have hderiv : ∀ y : ℝ, deriv S y = 1 := fun y ↦
    (hasDerivAt_ofReal_comp (hasDerivAt_id y)).deriv
  have hS₂ : DifferentiableAt ℝ (deriv S) 0 := by
    rw [funext hderiv]; exact differentiableAt_const 1
  have hd2 : deriv (deriv S) 0 = 0 := by rw [funext hderiv, deriv_const]
  refine ⟨1 / 2, 1, 0, 1, S, 0, by norm_num, one_ne_zero, hS 0, ?_, ?_⟩
  · rw [coleHopf_schrodinger_iff_qhj (by norm_num) one_ne_zero 0 1
      (Filter.Eventually.of_forall hS) hS₂, qhjRiccatiOp_apply, hderiv 0, hd2]
    norm_num
  · rw [literal_lg1_eq_neg_deriv one_ne_zero (hS 0), hderiv 0]; norm_num

end StationaryColeHopf

/-! ### 2. Contour Action Quantization -/

section ContourActionQuantization

/-- Exact action-angle contour quantization for an analytic wave function `ψ` along a closed
piecewise-`C¹` loop `γ` null-homologous in `U` avoiding the zeros of `ψ`. -/
theorem contourActionAngle_eq_winding_sum (hbar : ℂ) {ψ : ℂ → ℂ} {S : Finset ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hψ : AnalyticOnNhd ℂ ψ U)
    (hzeros : ∀ z ∈ U, ψ z = 0 → z ∈ S) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hγoff : ∀ t ∈ Set.uIcc a b, ψ (γ t) ≠ 0)
    (hnull : TauCeti.Contour.IsNullHomologous γ a b U) :
    (2 * (Real.pi : ℂ))⁻¹ *
        ∫ t in a..b, (-Complex.I * hbar * (deriv ψ (γ t) / ψ (γ t))) * deriv γ t =
      (∑ z ∈ S, TauCeti.Contour.windingNumber γ a b z * (analyticOrderNatAt ψ z : ℂ)) *
        hbar := by
  have hint :
      (fun t : ℝ ↦ (-Complex.I * hbar * (deriv ψ (γ t) / ψ (γ t))) * deriv γ t) =
        fun t : ℝ ↦ (-Complex.I * hbar) * (deriv γ t • logDeriv ψ (γ t)) := by
    ext t; rw [logDeriv_apply, smul_eq_mul]; ring
  have harg := TauCeti.Contour.argumentPrinciple_nullHomologous_of_analyticOnNhd
    hU hψ hzeros hγ hγU hclosed hγoff hnull
  rw [hint, intervalIntegral.integral_const_mul, harg]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [hpi]; rw [Complex.I_sq]; ring

private lemma logDeriv_roots_mul_cexp {n : ℕ} (roots : Fin n → ℂ) {U : ℂ → ℂ} {z : ℂ}
    (hroots : ∀ k, z ≠ roots k) (hU : DifferentiableAt ℂ U z) :
    deriv (fun w ↦ (∏ k : Fin n, (w - roots k)) * Complex.exp (-U w)) z /
        ((∏ k : Fin n, (z - roots k)) * Complex.exp (-U z)) =
      (∑ k : Fin n, (z - roots k)⁻¹) - deriv U z := by
  have hprod_ne : (∏ k : Fin n, (z - roots k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hroots k)
  have hprod_diff : DifferentiableAt ℂ (fun w ↦ ∏ k : Fin n, (w - roots k)) z :=
    DifferentiableAt.fun_finsetProd fun k _ ↦ differentiableAt_id.sub_const (roots k)
  have hmul := logDeriv_fun_mul (f := fun w ↦ ∏ k : Fin n, (w - roots k))
    (g := fun w ↦ Complex.exp (-U w)) z hprod_ne (Complex.exp_ne_zero _) hprod_diff hU.neg.cexp
  have hprod := logDeriv_fun_prod (s := Finset.univ) (f := fun k w ↦ w - roots k) (x := z)
    (fun k _ ↦ sub_ne_zero.mpr (hroots k)) (fun k _ ↦ differentiableAt_id.sub_const (roots k))
  have hterm : ∀ k : Fin n, logDeriv (fun w ↦ w - roots k) z = (z - roots k)⁻¹ := fun k ↦ by
    rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
  have hexp : logDeriv (fun w ↦ Complex.exp (-U w)) z = -deriv U z := by
    have hd : HasDerivAt (fun w ↦ Complex.exp (-U w)) (-deriv U z * Complex.exp (-U z)) z := by
      simpa [mul_comm] using hU.hasDerivAt.neg.cexp
    rw [logDeriv_apply, hd.deriv, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  rw [← logDeriv_apply, hmul, hprod, Finset.sum_congr rfl fun k _ ↦ hterm k, hexp, sub_eq_add_neg]

/-- Exact contour action quantization `J = n * \hbar` on a circle around `n` zeros inside the
disk, for a wave function of the form `(\prod_k (z - z_k)) \exp(-U(z))`. -/
theorem contourActionAngle_circle_roots_mul_cexp (hbar : ℂ) {c : ℂ} {R : ℝ} (hR : 0 < R)
    {n : ℕ} (roots : Fin n → ℂ) (hroots : ∀ k, roots k ∈ Metric.ball c R)
    {U : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) (hcV : Metric.closedBall c R ⊆ V)
    (hU : DifferentiableOn ℂ U V) :
    (2 * (Real.pi : ℂ))⁻¹ *
        ∫ t in (0 : ℝ)..1,
          (-Complex.I * hbar *
            (deriv (fun w ↦ (∏ k : Fin n, (w - roots k)) * Complex.exp (-U w))
                (c + (R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)) /
              ((∏ k : Fin n,
                  (c + (R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) - roots k)) *
                Complex.exp (-U (c + (R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)))))) *
            deriv (fun τ : ℝ ↦ c + (R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * τ)) t =
      (n : ℂ) * hbar := by
  let γ : ℝ → ℂ := fun t ↦ c + (R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)
  have hγ_eq : ∀ t : ℝ, γ t = circleMap c R (2 * Real.pi * t) := fun t ↦ by
    simp only [γ, circleMap]; congr 2; push_cast; ring
  have hγ_deriv : ∀ t : ℝ,
      deriv γ t = (2 * Real.pi : ℂ) * deriv (circleMap c R) (2 * Real.pi * t) := fun t ↦ by
    have hd0 : HasDerivAt (fun τ : ℝ ↦ (2 * Real.pi * Complex.I) * (τ : ℂ))
        (2 * Real.pi * Complex.I) t := by
      simpa using (hasDerivAt_ofReal_comp (hasDerivAt_id t)).const_mul (2 * Real.pi * Complex.I)
    have hd : HasDerivAt γ
        ((R : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * t) * (2 * Real.pi * Complex.I)))
        t := by
      simpa [γ, mul_assoc] using ((hd0.cexp).const_mul (R : ℂ)).const_add c
    rw [hd.deriv, deriv_circleMap]; simp only [circleMap, zero_add]; push_cast; ring
  let g : ℂ → ℂ := fun z ↦ (∑ k : Fin n, (z - roots k)⁻¹) - deriv U z
  have hg_eq : ∀ z ∈ Metric.sphere c R,
      deriv (fun w ↦ (∏ k : Fin n, (w - roots k)) * Complex.exp (-U w)) z /
        ((∏ k : Fin n, (z - roots k)) * Complex.exp (-U z)) = g z := fun z hz ↦ by
    have hzne : ∀ k, z ≠ roots k := fun k hzk ↦ by
      have h1 := Metric.mem_sphere.mp hz
      have h2 := Metric.mem_ball.mp (hroots k)
      rw [hzk] at h1; linarith
    exact logDeriv_roots_mul_cexp roots hzne
      (hU.differentiableAt (hV.mem_nhds (hcV (Metric.sphere_subset_closedBall hz))))
  have hint_eq : ∀ t : ℝ,
      (-Complex.I * hbar *
          (deriv (fun w ↦ (∏ k : Fin n, (w - roots k)) * Complex.exp (-U w)) (γ t) /
            ((∏ k : Fin n, (γ t - roots k)) * Complex.exp (-U (γ t))))) *
          deriv γ t =
        (-Complex.I * hbar) * ((2 * Real.pi : ℂ) *
          (deriv (circleMap c R) (2 * Real.pi * t) * g (circleMap c R (2 * Real.pi * t)))) :=
    fun t ↦ by
      have hmem : γ t ∈ Metric.sphere c R := by rw [hγ_eq]; exact circleMap_mem_sphere c hR.le _
      rw [hg_eq (γ t) hmem, hγ_eq, hγ_deriv]; ring
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (c := 2 * Real.pi)
    (f := fun θ ↦ (2 * Real.pi : ℂ) * (deriv (circleMap c R) θ * g (circleMap c R θ)))
    Real.two_pi_pos.ne'
  rw [mul_zero, mul_one] at hcomp
  have hcircle :
      (∫ t in (0 : ℝ)..1, (2 * Real.pi : ℂ) *
          (deriv (circleMap c R) (2 * Real.pi * t) * g (circleMap c R (2 * Real.pi * t)))) =
        ∮ z in C(c, R), g z := by
    rw [hcomp, intervalIntegral.integral_const_mul, Complex.real_smul]
    have h2pi : ((2 * Real.pi)⁻¹ : ℂ) * (2 * Real.pi : ℂ) = 1 := by field_simp [hpi]
    push_cast; rw [← mul_assoc, h2pi, one_mul]; rfl
  have hsum_int : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      CircleIntegrable (fun z ↦ (z - roots k)⁻¹) c R := fun k _ ↦ by
    rw [circleIntegrable_sub_inv_iff]; right; intro hk
    have hz' : dist (roots k) c = R := by simpa [abs_of_pos hR] using Metric.mem_sphere.mp hk
    linarith [Metric.mem_ball.mp (hroots k)]
  have hderivU_diff : DifferentiableOn ℂ (deriv U) V := hU.deriv hV
  have hderivU_ci : CircleIntegrable (deriv U) c R :=
    (hderivU_diff.continuousOn.mono (by
      simpa [abs_of_pos hR] using Metric.sphere_subset_closedBall.trans hcV)).circleIntegrable'
  have hderivU_zero : (∮ z in C(c, R), deriv U z) = 0 := DiffContOnCl.circleIntegral_eq_zero hR.le
    ((hderivU_diff.mono (by rw [closure_ball c hR.ne']; exact hcV)).diffContOnCl)
  have hg_val : (∮ z in C(c, R), g z) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    change (∮ z in C(c, R), (∑ k : Fin n, (z - roots k)⁻¹) - deriv U z) = _
    rw [circleIntegral.integral_sub (CircleIntegrable.fun_sum Finset.univ hsum_int) hderivU_ci,
      hderivU_zero, sub_zero, circleIntegral.integral_fun_sum hsum_int]
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        (∮ z in C(c, R), (z - roots k)⁻¹) = 2 * Real.pi * Complex.I :=
      fun k _ ↦ circleIntegral.integral_sub_inv_of_mem_ball (hroots k)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  change (2 * (Real.pi : ℂ))⁻¹ *
      ∫ t in (0 : ℝ)..1,
        (-Complex.I * hbar *
          (deriv (fun w ↦ (∏ k : Fin n, (w - roots k)) * Complex.exp (-U w)) (γ t) /
            ((∏ k : Fin n, (γ t - roots k)) * Complex.exp (-U (γ t))))) *
          deriv γ t = (n : ℂ) * hbar
  simp_rw [hint_eq]
  rw [intervalIntegral.integral_const_mul, hcircle, hg_val]
  field_simp [hpi]; rw [Complex.I_sq]; ring

/-- Exact contour action quantization `J = n * \hbar` on a centered circle for `\psi(z) = z^n`. -/
theorem contourActionAngle_circle_pow (hbar : ℂ) {R : ℝ} (hR : 0 < R) (n : ℕ) :
    (2 * (Real.pi : ℂ))⁻¹ *
        ∫ t in (0 : ℝ)..1,
          (-Complex.I * hbar *
            (deriv (fun w : ℂ ↦ w ^ n) ((R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)) /
              ((R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)) ^ n)) *
            deriv (fun τ : ℝ ↦ (R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * τ)) t =
      (n : ℂ) * hbar := by
  have h := contourActionAngle_circle_roots_mul_cexp hbar hR (c := 0) (n := n)
    (roots := fun _ ↦ 0) (fun _ ↦ Metric.mem_ball_self hR) (U := fun _ ↦ 0) (V := Set.univ)
    isOpen_univ (Set.subset_univ _) (differentiableOn_const 0)
  simpa only [sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin, neg_zero,
    Complex.exp_zero, mul_one, zero_add] using h

end ContourActionQuantization

/-! ### 3. Time-Dependent Cole–Hopf and Stationary Separation (Appendix 7.1) -/

section TimeDependentColeHopf

/-- Exact factorized identity relating the time-dependent Schrödinger residual on
`timeDepColeHopfWave hbar S` to the time-dependent QHJ residual on `S`. -/
theorem timeDepSchrodingerResidual_coleHopf_eq {m hbar : ℂ} (hm : m ≠ 0) (hhbar : hbar ≠ 0)
    (V : ℝ → ℝ → ℂ) {S : ℝ → ℝ → ℂ} {x t : ℝ}
    (hSt : DifferentiableAt ℝ (fun τ ↦ S x τ) t)
    (hSx₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun u ↦ S u t) y)
    (hSx₂ : DifferentiableAt ℝ (deriv (fun u ↦ S u t)) x) :
    timeDepSchrodingerResidual m hbar V (timeDepColeHopfWave hbar S) x t =
      -(2 * m)⁻¹ * timeDepColeHopfWave hbar S x t * timeDepQhjResidual m hbar V S x t := by
  rw [timeDepSchrodingerResidual_apply, timeDepQhjResidual_apply]
  have hfun_t : (fun τ ↦ timeDepColeHopfWave hbar S x τ) = coleHopfWave hbar (fun τ ↦ S x τ) := by
    ext τ; rw [timeDepColeHopfWave_apply, coleHopfWave_apply]
  have hfun_x : (fun y ↦ timeDepColeHopfWave hbar S y t) = coleHopfWave hbar (fun y ↦ S y t) := by
    ext y; rw [timeDepColeHopfWave_apply, coleHopfWave_apply]
  rw [hfun_t, hfun_x, coleHopfWave_deriv hSt, coleHopfWave_second_deriv hhbar hSx₁ hSx₂,
    coleHopfWave_apply, coleHopfWave_apply, ← timeDepColeHopfWave_apply]
  have h2m : (2 : ℂ) * m ≠ 0 := mul_ne_zero two_ne_zero hm
  field_simp [hhbar, h2m, Complex.I_ne_zero]; ring_nf
  rw [show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]; ring

/-- Equivalence between the time-dependent Schrödinger equation for `timeDepColeHopfWave hbar S`
and the time-dependent QHJ equation for `S`. -/
theorem timeDepColeHopf_schrodinger_iff_qhj {m hbar : ℂ} (hm : m ≠ 0) (hhbar : hbar ≠ 0)
    (V : ℝ → ℝ → ℂ) {S : ℝ → ℝ → ℂ} {x t : ℝ}
    (hSt : DifferentiableAt ℝ (fun τ ↦ S x τ) t)
    (hSx₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun u ↦ S u t) y)
    (hSx₂ : DifferentiableAt ℝ (deriv (fun u ↦ S u t)) x) :
    timeDepSchrodingerResidual m hbar V (timeDepColeHopfWave hbar S) x t = 0 ↔
      timeDepQhjResidual m hbar V S x t = 0 := by
  rw [timeDepSchrodingerResidual_coleHopf_eq hm hhbar V hSt hSx₁ hSx₂]
  have hfac : -(2 * m)⁻¹ * timeDepColeHopfWave hbar S x t ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero hm))) ?_
    rw [timeDepColeHopfWave_apply]; exact Complex.exp_ne_zero _
  exact mul_eq_zero.trans (or_iff_right hfac)

/-- Separation of variables `S(x, t) = S₀(x) - E t` reduces the time-dependent QHJ residual for a
time-independent potential `V₀` to the stationary QHJ Riccati operator on `deriv S₀`. -/
theorem timeDepQhj_stationary_separation (m hbar : ℂ) (V₀ : ℝ → ℂ) (E : ℂ)
    (S₀ : ℝ → ℂ) (x t : ℝ) :
    timeDepQhjResidual m hbar (fun y _ ↦ V₀ y) (fun y τ ↦ S₀ y - E * τ) x t =
      qhjRiccatiOp m hbar V₀ E (deriv S₀) x := by
  rw [timeDepQhjResidual_apply, qhjRiccatiOp_apply]
  have hd_t : HasDerivAt (fun τ : ℝ ↦ S₀ x - E * (τ : ℂ)) (-E) t := by
    have hτ : HasDerivAt (fun τ : ℝ ↦ E * (τ : ℂ)) E t := by
      simpa using (hasDerivAt_ofReal_comp (hasDerivAt_id t)).const_mul E
    simpa using (hasDerivAt_const t (S₀ x)).fun_sub hτ
  have hd_x : deriv (fun u ↦ S₀ u - E * (t : ℂ)) = deriv S₀ := by
    ext y; exact deriv_sub_const (E * (t : ℂ))
  have hdivI : hbar / Complex.I = -Complex.I * hbar := by
    field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  rw [hd_t.deriv, hd_x, hdivI]; ring

end TimeDependentColeHopf

/-! ### 4. Supersymmetric Factorization (Appendix 7.2) -/

section SupersymmetryFactorization

/-- SUSY factorization identity `\hat{A}^\dagger \hat{A} \psi = -\psi'' + (V^+ - E)\psi`. -/
theorem susyRaising_susyLowering_eq {W ψ : ℝ → ℂ} (E : ℂ) {x : ℝ}
    (hW : DifferentiableAt ℝ W x) (hψ₁ : DifferentiableAt ℝ ψ x)
    (hψ₂ : DifferentiableAt ℝ (deriv ψ) x) :
    susyRaising W (susyLowering W ψ) x =
      -deriv (deriv ψ) x + (susyPartnerPlus W E x - E) * ψ x := by
  have hd : HasDerivAt (susyLowering W ψ)
      (deriv (deriv ψ) x + (deriv W x * ψ x + W x * deriv ψ x)) x := by
    rw [susyLowering_def]; exact hψ₂.hasDerivAt.add (hW.hasDerivAt.mul hψ₁.hasDerivAt)
  rw [susyRaising_apply, susyLowering_apply, susyPartnerPlus_apply, hd.deriv]; ring

/-- SUSY factorization identity `\hat{A} \hat{A}^\dagger \psi = -\psi'' + (V^- - E)\psi`. -/
theorem susyLowering_susyRaising_eq {W ψ : ℝ → ℂ} (E : ℂ) {x : ℝ}
    (hW : DifferentiableAt ℝ W x) (hψ₁ : DifferentiableAt ℝ ψ x)
    (hψ₂ : DifferentiableAt ℝ (deriv ψ) x) :
    susyLowering W (susyRaising W ψ) x =
      -deriv (deriv ψ) x + (susyPartnerMinus W E x - E) * ψ x := by
  have hd : HasDerivAt (susyRaising W ψ)
      (-deriv (deriv ψ) x + (deriv W x * ψ x + W x * deriv ψ x)) x := by
    rw [susyRaising_def]; exact hψ₂.hasDerivAt.neg.add (hW.hasDerivAt.mul hψ₁.hasDerivAt)
  rw [susyLowering_apply, susyRaising_apply, susyPartnerMinus_apply, hd.deriv]; ring

/-- Bridge expressing the `2m = 1, \hbar = 1` stationary Schrödinger operator for
`susyPartnerPlus` as `\hat{A}^\dagger \hat{A}`. -/
theorem schrodingerOp_eq_susyRaising_susyLowering {W ψ : ℝ → ℂ} (E : ℂ) {x : ℝ}
    (hW : DifferentiableAt ℝ W x) (hψ₁ : DifferentiableAt ℝ ψ x)
    (hψ₂ : DifferentiableAt ℝ (deriv ψ) x) :
    schrodingerOp (1 / 2) 1 (susyPartnerPlus W E) E ψ x =
      susyRaising W (susyLowering W ψ) x := by
  rw [schrodingerOp_apply, susyRaising_susyLowering_eq E hW hψ₁ hψ₂]; norm_num; ring

end SupersymmetryFactorization

/-! ### 5. Section 6 Illustrations and Exact Bound-State Verification -/

section Illustrations

/-- For the harmonic oscillator superpotential `W(x) = x`, the SUSY partner potential is
`V^+(x) = x^2 - 1 + E`. -/
theorem harmonicOscillator_susyPartnerPlus (E : ℂ) (x : ℝ) :
    susyPartnerPlus (fun y : ℝ ↦ (y : ℂ)) E x = (x : ℂ) ^ 2 - 1 + E := by
  have hd : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := by
    simpa using hasDerivAt_ofReal_comp (hasDerivAt_id x)
  rw [susyPartnerPlus_apply, hd.deriv]

private lemma hasDerivAt_hermiteFunction_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (TauCeti.hermiteFunction k) (deriv (TauCeti.hermiteFunction k) x) x := by
  rw [TauCeti.deriv_hermiteFunction k x]; exact TauCeti.hasDerivAt_hermiteFunction k x

/-- The harmonic oscillator ground state `TauCeti.hermiteFunction 0` is annihilated by the
lowering operator `susyLowering (fun y ↦ y)`. -/
theorem hermiteFunction_zero_susyLowering (x : ℝ) :
    susyLowering (fun y : ℝ ↦ (y : ℂ))
      (fun y ↦ (TauCeti.hermiteFunction 0 y : ℂ)) x = 0 := by
  rw [susyLowering_apply, (hasDerivAt_ofReal_comp (hasDerivAt_hermiteFunction_deriv 0 x)).deriv]
  have hmul := TauCeti.mul_add_deriv_hermiteFunction 0 x
  simp only [Nat.cast_zero, mul_zero, Real.sqrt_zero, zero_mul] at hmul
  exact_mod_cast (by simpa [add_comm] using hmul :
    deriv (TauCeti.hermiteFunction 0) x + x * TauCeti.hermiteFunction 0 x = 0)

/-- Exact 1D quantum harmonic oscillator eigenvalue ODE for `TauCeti.hermiteFunction n`:
`-(1/2) \psi_n''(x) + (1/2) x^2 \psi_n(x) = (n + 1/2) \psi_n(x)`. -/
theorem hermiteFunction_schrodinger_ode_real (n : ℕ) (x : ℝ) :
    -(1 / 2 : ℝ) * deriv (deriv (TauCeti.hermiteFunction n)) x +
        (1 / 2 : ℝ) * x ^ 2 * TauCeti.hermiteFunction n x =
      ((n : ℝ) + 1 / 2) * TauCeti.hermiteFunction n x := by
  have hd1 : HasDerivAt (deriv (TauCeti.hermiteFunction n))
      (Real.sqrt ((n : ℝ) / 2) * deriv (TauCeti.hermiteFunction (n - 1)) x -
        Real.sqrt (((n : ℝ) + 1) / 2) * deriv (TauCeti.hermiteFunction (n + 1)) x) x := by
    have hfun : deriv (TauCeti.hermiteFunction n) = fun y ↦
        Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) y -
          Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) y :=
      funext (TauCeti.deriv_hermiteFunction n)
    rw [hfun]
    have hA := (TauCeti.hasDerivAt_hermiteFunction (n - 1) x).const_mul (Real.sqrt ((n : ℝ) / 2))
    have hB :=
      (TauCeti.hasDerivAt_hermiteFunction (n + 1) x).const_mul (Real.sqrt (((n : ℝ) + 1) / 2))
    simpa [TauCeti.deriv_hermiteFunction] using hA.fun_sub hB
  cases n with
  | zero =>
    have hann : ∀ y : ℝ,
        y * TauCeti.hermiteFunction 0 y + deriv (TauCeti.hermiteFunction 0) y = 0 :=
      fun y ↦ by simpa using TauCeti.mul_add_deriv_hermiteFunction 0 y
    have hd_ann : HasDerivAt
        (fun y : ℝ ↦ y * TauCeti.hermiteFunction 0 y + deriv (TauCeti.hermiteFunction 0) y)
        (TauCeti.hermiteFunction 0 x + x * deriv (TauCeti.hermiteFunction 0) x +
          deriv (deriv (TauCeti.hermiteFunction 0)) x) x := by
      simpa [hd1.deriv] using
        ((hasDerivAt_id x).fun_mul (hasDerivAt_hermiteFunction_deriv 0 x)).fun_add hd1
    have hz : TauCeti.hermiteFunction 0 x + x * deriv (TauCeti.hermiteFunction 0) x +
        deriv (deriv (TauCeti.hermiteFunction 0)) x = 0 := by
      have hfun : (fun y : ℝ ↦ y * TauCeti.hermiteFunction 0 y +
          deriv (TauCeti.hermiteFunction 0) y) = fun _ ↦ 0 := funext hann
      have := hd_ann.deriv; rw [hfun, deriv_const] at this; exact this.symm
    have hderiv0 : deriv (TauCeti.hermiteFunction 0) x = -x * TauCeti.hermiteFunction 0 x := by
      linarith [hann x]
    rw [hderiv0] at hz; simp only [Nat.cast_zero, zero_add]; linarith
  | succ m =>
    have hann : ∀ y : ℝ,
        y * TauCeti.hermiteFunction (m + 1) y + deriv (TauCeti.hermiteFunction (m + 1)) y =
          Real.sqrt (2 * ((m : ℝ) + 1)) * TauCeti.hermiteFunction m y := fun y ↦ by
      simpa using TauCeti.mul_add_deriv_hermiteFunction (m + 1) y
    have hd_lhs : HasDerivAt
        (fun y : ℝ ↦
          y * TauCeti.hermiteFunction (m + 1) y + deriv (TauCeti.hermiteFunction (m + 1)) y)
        (TauCeti.hermiteFunction (m + 1) x + x * deriv (TauCeti.hermiteFunction (m + 1)) x +
          deriv (deriv (TauCeti.hermiteFunction (m + 1))) x) x := by
      simpa [hd1.deriv] using
        ((hasDerivAt_id x).fun_mul (hasDerivAt_hermiteFunction_deriv (m + 1) x)).fun_add hd1
    have hd_rhs : HasDerivAt
        (fun y : ℝ ↦ Real.sqrt (2 * ((m : ℝ) + 1)) * TauCeti.hermiteFunction m y)
        (Real.sqrt (2 * ((m : ℝ) + 1)) * deriv (TauCeti.hermiteFunction m) x) x :=
      (hasDerivAt_hermiteFunction_deriv m x).const_mul _
    have heq_deriv :
        TauCeti.hermiteFunction (m + 1) x + x * deriv (TauCeti.hermiteFunction (m + 1)) x +
          deriv (deriv (TauCeti.hermiteFunction (m + 1))) x =
          Real.sqrt (2 * ((m : ℝ) + 1)) * deriv (TauCeti.hermiteFunction m) x := by
      rw [← hd_lhs.deriv, ← hd_rhs.deriv, funext hann]
    have hcomb :
        x * (x * TauCeti.hermiteFunction (m + 1) x + deriv (TauCeti.hermiteFunction (m + 1)) x) -
          (TauCeti.hermiteFunction (m + 1) x + x * deriv (TauCeti.hermiteFunction (m + 1)) x +
            deriv (deriv (TauCeti.hermiteFunction (m + 1))) x) =
          Real.sqrt (2 * ((m : ℝ) + 1)) *
            (x * TauCeti.hermiteFunction m x - deriv (TauCeti.hermiteFunction m) x) := by
      rw [hann x, heq_deriv]; ring
    rw [TauCeti.mul_sub_deriv_hermiteFunction m x, ← mul_assoc,
      Real.mul_self_sqrt (by positivity)] at hcomb
    push_cast; linarith

/-- Complex `schrodingerOp` formulation of the harmonic oscillator eigenvalue ODE for
`TauCeti.hermiteFunction n`. -/
theorem hermiteFunction_schrodinger_ode (n : ℕ) (x : ℝ) :
    schrodingerOp 1 1 (fun y : ℝ ↦ (1 / 2 : ℂ) * (y : ℂ) ^ 2) ((n : ℂ) + 1 / 2)
      (fun y ↦ (TauCeti.hermiteFunction n y : ℂ)) x = 0 := by
  rw [schrodingerOp_apply]
  have hd1_real : DifferentiableAt ℝ (deriv (TauCeti.hermiteFunction n)) x := by
    have hfun : deriv (TauCeti.hermiteFunction n) = fun y ↦
        Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) y -
          Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) y :=
      funext (TauCeti.deriv_hermiteFunction n)
    rw [hfun]
    exact ((TauCeti.hasDerivAt_hermiteFunction (n - 1) x).differentiableAt.const_mul _).sub
      ((TauCeti.hasDerivAt_hermiteFunction (n + 1) x).differentiableAt.const_mul _)
  have hf₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (TauCeti.hermiteFunction n) y :=
    Filter.Eventually.of_forall fun y ↦
      (TauCeti.hasDerivAt_hermiteFunction n y).differentiableAt
  rw [deriv_deriv_ofReal_comp hf₁ hd1_real]; norm_num
  have hreal :
      -((1 / 2 : ℝ) * deriv (deriv (TauCeti.hermiteFunction n)) x) +
          (1 / 2 : ℝ) * x ^ 2 * TauCeti.hermiteFunction n x -
          ((n : ℝ) + 1 / 2) * TauCeti.hermiteFunction n x = 0 := by
    have h := hermiteFunction_schrodinger_ode_real n x; linarith
  have hC := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
  push_cast at hC; exact hC

private lemma hasDerivAt_deriv_weight_mul_poly {U : Set ℝ} (hU : IsOpen U) {w A : ℝ → ℝ}
    (P : Polynomial ℝ) {x a' : ℝ} (hx : x ∈ U)
    (hw : ∀ {u : ℝ}, u ∈ U → HasDerivAt w (A u * w u) u) (hA : HasDerivAt A a' x) :
    HasDerivAt (deriv (fun u ↦ w u * P.eval u))
      (w x * (P.derivative.derivative.eval x + 2 * A x * P.derivative.eval x +
        (a' + A x ^ 2) * P.eval x)) x := by
  have hev : deriv (fun u ↦ w u * P.eval u) =ᶠ[𝓝 x]
      fun u ↦ w u * (P.derivative.eval u + A u * P.eval u) := by
    filter_upwards [hU.mem_nhds hx] with u hu
    exact (((hw hu).mul (P.hasDerivAt u)).congr_deriv (by ring)).deriv
  have hinner : HasDerivAt (fun u ↦ P.derivative.eval u + A u * P.eval u)
      (P.derivative.derivative.eval x + (a' * P.eval x + A x * P.derivative.eval x)) x :=
    (P.derivative.hasDerivAt x).add (hA.mul (P.hasDerivAt x))
  refine (((hw hx).mul hinner).congr_of_eventuallyEq hev).congr_deriv ?_
  ring

private lemma coulombWeight_hasDerivAt (l : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun y : ℝ ↦ y ^ (l + 1) * Real.exp (-y / 2))
      (((l + 1) / u - 1 / 2) * (u ^ (l + 1) * Real.exp (-u / 2))) u := by
  have hp : HasDerivAt (fun y : ℝ ↦ y ^ (l + 1)) ((l + 1) * u ^ l) u := by
    simpa [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := l + 1) (Or.inl hu.ne')
  have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-y / 2)) (-(1 / 2) * Real.exp (-u / 2)) u := by
    simpa [neg_div, mul_comm] using ((hasDerivAt_id u).neg.div_const 2).exp
  have hu' : u ^ (l + 1) = u * u ^ l := by rw [Real.rpow_add hu, Real.rpow_one, mul_comm]
  refine (hp.mul he).congr_deriv ?_
  rw [hu']; field_simp [hu.ne']; ring

private lemma coulombLogDeriv_hasDerivAt (l : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ (l + 1) / u - 1 / 2) (-(l + 1) / r ^ 2) r := by
  have hinv := ((hasDerivAt_inv hr).const_mul (l + 1)).sub_const (1 / 2 : ℝ)
  rw [show (fun u : ℝ ↦ (l + 1) * u⁻¹ - 1 / 2) = fun u ↦ (l + 1) / u - 1 / 2 by
    ext u; ring] at hinv
  exact hinv.congr_deriv (by ring)

/-- Logarithmic derivative of the Coulomb weight `r^{α + 1} e^{-r / 2}` for `r > 0`. -/
theorem coulombWeight_logDeriv (α : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (fun u : ℝ ↦ Real.log (u ^ (α + 1) * Real.exp (-u / 2))) r = (α + 1) / r - 1 / 2 := by
  have hev : (fun u : ℝ ↦ Real.log (u ^ (α + 1) * Real.exp (-u / 2))) =ᶠ[𝓝 r]
      fun u : ℝ ↦ (α + 1) * Real.log u - u / 2 := by
    filter_upwards [Ioi_mem_nhds hr] with u hu
    rw [Real.log_mul (Real.rpow_pos_of_pos hu _).ne' (Real.exp_pos _).ne',
      Real.log_rpow hu, Real.log_exp]; ring
  have hd : HasDerivAt (fun u : ℝ ↦ (α + 1) * Real.log u - u / 2) ((α + 1) / r - 1 / 2) r := by
    simpa [div_eq_mul_inv] using
      ((Real.hasDerivAt_log hr.ne').const_mul (α + 1)).fun_sub ((hasDerivAt_id r).div_const 2)
  exact (hd.congr_of_eventuallyEq hev).deriv

/-- Exact radial Schrödinger ODE satisfied by the Coulomb/generalized-Laguerre wave function
`\psi(r) = r^{l + 1} e^{-r / 2} L_n^{(2l + 1)}(r)` for `r > 0`, derived from
`Polynomial.genLaguerre_ode`. -/
theorem coulombRadial_ode_real (l : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    let ψ : ℝ → ℝ :=
      fun u ↦ u ^ (l + 1) * Real.exp (-u / 2) * (Polynomial.genLaguerre ℝ (2 * l + 1) n).eval u;
    -deriv (deriv ψ) r + (l * (l + 1) / r ^ 2 - ((n : ℝ) + l + 1) / r) * ψ r =
      -(1 / 4 : ℝ) * ψ r := by
  intro ψ
  let P := Polynomial.genLaguerre ℝ (2 * l + 1) n
  let w : ℝ → ℝ := fun u ↦ u ^ (l + 1) * Real.exp (-u / 2)
  let A : ℝ → ℝ := fun u ↦ (l + 1) / u - 1 / 2
  have hd2 := hasDerivAt_deriv_weight_mul_poly isOpen_Ioi P hr
    (fun {_} hu ↦ coulombWeight_hasDerivAt l hu) (coulombLogDeriv_hasDerivAt l hr.ne')
  have hode := congrArg (Polynomial.eval r) (Polynomial.genLaguerre_ode ℝ (2 * l + 1) n)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at hode
  have halg :
      -(w r * (P.derivative.derivative.eval r + 2 * A r * P.derivative.eval r +
          (-(l + 1) / r ^ 2 + A r ^ 2) * P.eval r)) +
        (l * (l + 1) / r ^ 2 - ((n : ℝ) + l + 1) / r) * (w r * P.eval r) +
        (1 / 4 : ℝ) * (w r * P.eval r) =
      -(w r / r) * (r * P.derivative.derivative.eval r +
        (2 * l + 1 + 1 - r) * P.derivative.eval r + (n : ℝ) * P.eval r) := by
    dsimp only [A]; field_simp [hr.ne', pow_ne_zero 2 hr.ne']; ring
  have hmain :
      -(w r * (P.derivative.derivative.eval r + 2 * A r * P.derivative.eval r +
          (-(l + 1) / r ^ 2 + A r ^ 2) * P.eval r)) +
        (l * (l + 1) / r ^ 2 - ((n : ℝ) + l + 1) / r) * (w r * P.eval r) +
        (1 / 4 : ℝ) * (w r * P.eval r) = 0 := by rw [halg, hode, mul_zero]
  have hderiv2 : deriv (deriv ψ) r =
      w r * (P.derivative.derivative.eval r + 2 * A r * P.derivative.eval r +
        (-(l + 1) / r ^ 2 + A r ^ 2) * P.eval r) := hd2.deriv
  rw [hderiv2]; dsimp only [ψ, P, w, A] at hmain ⊢; linarith

/-- Complex `schrodingerOp` formulation of `coulombRadial_ode_real`. -/
theorem coulombRadial_schrodinger_ode (l : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    let ψ : ℝ → ℝ :=
      fun u ↦ u ^ (l + 1) * Real.exp (-u / 2) * (Polynomial.genLaguerre ℝ (2 * l + 1) n).eval u;
    schrodingerOp (1 / 2) 1
      (fun u : ℝ ↦ ((l * (l + 1) / u ^ 2 - ((n : ℝ) + l + 1) / u : ℝ) : ℂ))
      (-(1 / 4 : ℂ)) (fun u ↦ (ψ u : ℂ)) r = 0 := by
  intro ψ
  rw [schrodingerOp_apply]
  let P := Polynomial.genLaguerre ℝ (2 * l + 1) n
  have hf₁ : ∀ᶠ u in 𝓝 r, DifferentiableAt ℝ ψ u := by
    filter_upwards [Ioi_mem_nhds hr] with u hu
    exact (coulombWeight_hasDerivAt l hu).differentiableAt.mul P.differentiableAt
  have hf₂ : DifferentiableAt ℝ (deriv ψ) r :=
    (hasDerivAt_deriv_weight_mul_poly isOpen_Ioi P hr
      (fun {_} hu ↦ coulombWeight_hasDerivAt l hu)
      (coulombLogDeriv_hasDerivAt l hr.ne')).differentiableAt
  rw [deriv_deriv_ofReal_comp hf₁ hf₂]; norm_num
  have hreal : -deriv (deriv ψ) r +
      (l * (l + 1) / r ^ 2 - ((n : ℝ) + l + 1) / r) * ψ r + (1 / 4 : ℝ) * ψ r = 0 := by
    have h := coulombRadial_ode_real l n hr; dsimp only [ψ] at h ⊢; linarith
  have hC := congrArg (fun t : ℝ ↦ (t : ℂ)) hreal
  push_cast at hC; exact hC

/-- Logarithmic derivative of the Jacobi weight `(1 - x)^α (1 + x)^β` for `x ∈ (-1, 1)`. -/
theorem jacobiWeight_logDeriv (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (fun u : ℝ ↦ Real.log ((1 - u) ^ α * (1 + u) ^ β)) x =
      β / (1 + x) - α / (1 - x) := by
  have h1 : 0 < 1 - x := sub_pos.mpr hx.2
  have h2 : 0 < 1 + x := by linarith [hx.1]
  have hev : (fun u : ℝ ↦ Real.log ((1 - u) ^ α * (1 + u) ^ β)) =ᶠ[𝓝 x]
      fun u : ℝ ↦ α * Real.log (1 - u) + β * Real.log (1 + u) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have hu2 : 0 < 1 + u := by linarith [hu.1]
    rw [Real.log_mul (Real.rpow_pos_of_pos hu1 _).ne' (Real.rpow_pos_of_pos hu2 _).ne',
      Real.log_rpow hu1, Real.log_rpow hu2]
  have hd1 : HasDerivAt (fun u : ℝ ↦ α * Real.log (1 - u)) (α * (-1 / (1 - x))) x := by
    simpa [div_eq_mul_inv] using (((hasDerivAt_id x).const_sub 1).log h1.ne').const_mul α
  have hd2 : HasDerivAt (fun u : ℝ ↦ β * Real.log (1 + u)) (β * (1 / (1 + x))) x := by
    simpa [div_eq_mul_inv] using (((hasDerivAt_id x).const_add 1).log h2.ne').const_mul β
  rw [((hd1.add hd2).congr_of_eventuallyEq hev).deriv]; ring

/-- Bridge expressing the first-order coefficient of `Polynomial.jacobiPoly_ode` on `(-1, 1)`
in terms of the Jacobi weight logarithmic derivative `jacobiWeight_logDeriv`. -/
theorem jacobiPoly_ode_with_weightLogDeriv (α β : ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    let P := fun u : ℝ ↦ (Polynomial.jacobiPoly ℝ α β n).eval u;
    let W := fun u : ℝ ↦ deriv (fun v : ℝ ↦ Real.log ((1 - v) ^ α * (1 + v) ^ β)) u;
    (1 - x ^ 2) * deriv (deriv P) x + ((1 - x ^ 2) * W x - 2 * x) * deriv P x +
        (n : ℝ) * ((n : ℝ) + α + β + 1) * P x = 0 := by
  intro P W
  have h1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have h2 : 1 + x ≠ 0 := by linarith [hx.1]
  have hW : (1 - x ^ 2) * W x - 2 * x = (β - α) - (α + β + 2) * x := by
    dsimp only [W]; rw [jacobiWeight_logDeriv α β hx]; field_simp [h1, h2]; ring
  have hd1 : deriv P = fun u : ℝ ↦ (Polynomial.jacobiPoly ℝ α β n).derivative.eval u :=
    funext fun u ↦ (Polynomial.jacobiPoly ℝ α β n).hasDerivAt u |>.deriv
  have hd2 : deriv (deriv P) x =
      (Polynomial.jacobiPoly ℝ α β n).derivative.derivative.eval x := by
    rw [hd1]; exact ((Polynomial.jacobiPoly ℝ α β n).derivative.hasDerivAt x).deriv
  have hode := congrArg (Polynomial.eval x) (Polynomial.jacobiPoly_ode ℝ α β n)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_zero] at hode
  rw [hW, hd2, hd1]; exact hode

private lemma jacobiHalfWeight_hasDerivAt (α β : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y : ℝ ↦ (1 - y) ^ ((α + 1) / 2) * (1 + y) ^ ((β + 1) / 2))
      (((β + 1) / (2 * (1 + u)) - (α + 1) / (2 * (1 - u))) *
        ((1 - u) ^ ((α + 1) / 2) * (1 + u) ^ ((β + 1) / 2))) u := by
  have h1 : 0 < 1 - u := sub_pos.mpr hu.2
  have h2 : 0 < 1 + u := by linarith [hu.1]
  have hd1 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ ((α + 1) / 2))
      (-((α + 1) / 2) * (1 - u) ^ ((α + 1) / 2 - 1)) u := by
    simpa [Function.comp_def, mul_comm, neg_mul] using
      (Real.hasDerivAt_rpow_const (p := (α + 1) / 2) (Or.inl h1.ne')).comp u
        ((hasDerivAt_id u).const_sub 1)
  have hd2 : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ ((β + 1) / 2))
      (((β + 1) / 2) * (1 + u) ^ ((β + 1) / 2 - 1)) u := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (p := (β + 1) / 2) (Or.inl h2.ne')).comp u
        ((hasDerivAt_id u).const_add 1)
  refine (hd1.mul hd2).congr_deriv ?_
  have hr1 : (1 - u) ^ ((α + 1) / 2) = (1 - u) * (1 - u) ^ ((α + 1) / 2 - 1) := by
    conv_lhs => rw [show (α + 1) / 2 = 1 + ((α + 1) / 2 - 1) by ring,
      Real.rpow_add h1, Real.rpow_one]
  have hr2 : (1 + u) ^ ((β + 1) / 2) = (1 + u) * (1 + u) ^ ((β + 1) / 2 - 1) := by
    conv_lhs => rw [show (β + 1) / 2 = 1 + ((β + 1) / 2 - 1) by ring,
      Real.rpow_add h2, Real.rpow_one]
  rw [hr1, hr2]; field_simp [h1.ne', h2.ne']; ring

/-- Conjugated Sturm–Liouville / Schrödinger ODE satisfied on `(-1, 1)` by
`\psi(x) = (1 - x)^{(\alpha + 1)/2} (1 + x)^{(\beta + 1)/2} P_n^{(\alpha, \beta)}(x)`,
derived from `Polynomial.jacobiPoly_ode`. -/
theorem jacobiWeight_schrodinger_ode_real (α β : ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    let ψ : ℝ → ℝ := fun u ↦
      (1 - u) ^ ((α + 1) / 2) * (1 + u) ^ ((β + 1) / 2) *
        (Polynomial.jacobiPoly ℝ α β n).eval u;
    -deriv (deriv ψ) x +
        ((α ^ 2 - 1) / (4 * (1 - x) ^ 2) + (β ^ 2 - 1) / (4 * (1 + x) ^ 2) -
          ((α + 1) * (β + 1) + 2 * (n : ℝ) * ((n : ℝ) + α + β + 1)) /
            (2 * (1 - x ^ 2))) * ψ x = 0 := by
  intro ψ
  let P := Polynomial.jacobiPoly ℝ α β n
  let w : ℝ → ℝ := fun u ↦ (1 - u) ^ ((α + 1) / 2) * (1 + u) ^ ((β + 1) / 2)
  let A : ℝ → ℝ := fun u ↦ (β + 1) / (2 * (1 + u)) - (α + 1) / (2 * (1 - u))
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hx2 : 0 < 1 + x := by linarith [hx.1]
  have h1x2 : 1 - x ^ 2 ≠ 0 := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]; exact mul_ne_zero h1x.ne' hx2.ne'
  have hA_deriv : HasDerivAt A
      (-(β + 1) / (2 * (1 + x) ^ 2) - (α + 1) / (2 * (1 - x) ^ 2)) x := by
    have d1 := ((hasDerivAt_inv hx2.ne').comp x ((hasDerivAt_id x).const_add 1)).const_mul
      ((β + 1) / 2)
    have d2 := ((hasDerivAt_inv h1x.ne').comp x ((hasDerivAt_id x).const_sub 1)).const_mul
      ((α + 1) / 2)
    rw [show A = fun u ↦ ((β + 1) / 2) * (1 + u)⁻¹ - ((α + 1) / 2) * (1 - u)⁻¹ by
      ext u; dsimp only [A]; simp only [div_eq_mul_inv, mul_inv]; ring]
    refine (d1.sub d2).congr_deriv ?_; field_simp [h1x.ne', hx2.ne']
  have hd2 := hasDerivAt_deriv_weight_mul_poly isOpen_Ioo P hx
    (fun {_} hu ↦ jacobiHalfWeight_hasDerivAt α β hu) hA_deriv
  have hode := congrArg (Polynomial.eval x) (Polynomial.jacobiPoly_ode ℝ α β n)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_zero] at hode
  have halg :
      -(w x * (P.derivative.derivative.eval x + 2 * A x * P.derivative.eval x +
          ((-(β + 1) / (2 * (1 + x) ^ 2) - (α + 1) / (2 * (1 - x) ^ 2)) + A x ^ 2) *
            P.eval x)) +
        ((α ^ 2 - 1) / (4 * (1 - x) ^ 2) + (β ^ 2 - 1) / (4 * (1 + x) ^ 2) -
          ((α + 1) * (β + 1) + 2 * (n : ℝ) * ((n : ℝ) + α + β + 1)) /
            (2 * (1 - x ^ 2))) * (w x * P.eval x) =
      -(w x / (1 - x ^ 2)) * ((1 - x ^ 2) * P.derivative.derivative.eval x +
        ((β - α) - (α + β + 2) * x) * P.derivative.eval x +
        (n : ℝ) * ((n : ℝ) + α + β + 1) * P.eval x) := by
    dsimp only [A]; field_simp [h1x.ne', hx2.ne', pow_ne_zero 2 h1x.ne', pow_ne_zero 2 hx2.ne',
      h1x2]; ring
  rw [show deriv (deriv ψ) x = _ from hd2.deriv]
  change -(w x * _) + _ = 0
  rw [halg, hode, mul_zero]

end Illustrations

end Papers.arxiv_2107_06494
