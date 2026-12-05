module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sradharam Swain, Bikash Sahoo, and Manjit
   Singh, "Group invariant solutions and Conservation laws of the nonlinear Gardner-Kawahara
   equation", arXiv:2104.01427 (2021-04-03), https://arxiv.org/abs/2104.01427. Original paper
   copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Papers.arxiv_2104_01427.Equation

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Tanh Method, Exact Solitary Wave Solutions, and Integrated ODE Reduction

This module formalizes Section 4 of Swain, Sahoo, and Singh (`arXiv:2104.01427`), developing the
polynomial $\tanh$-differentiation calculus, the homogeneous balancing argument fixing $M = 2$,
the repaired fourth-order integrated traveling-wave ODE, the quadratic algebraic system, the three
exact solution families (Sets 1–3), the six figure parameter specializations, asymptotic decay and
sharp pointwise bounds, and a compiling counterexample to literal Eq. `(34)`.

## Main declarations

- Tanh polynomial calculus: `Papers.arxiv_2104_01427.tanhDeriv`,
  `Papers.arxiv_2104_01427.tanhPolyFun`,
  `Papers.arxiv_2104_01427.contDiff_tanhPolyFun`,
  `Papers.arxiv_2104_01427.hasDerivAt_tanhPolyFun`,
  `Papers.arxiv_2104_01427.iteratedDeriv_tanhPolyFun`, `Papers.arxiv_2104_01427.tanhQuadPoly`.
- Balancing and integrated ODE: `Papers.arxiv_2104_01427.natDegree_tanhDeriv_eq`,
  `Papers.arxiv_2104_01427.natDegree_tanhDeriv_iterate`,
  `Papers.arxiv_2104_01427.tanh_balance_degree_eq_two`,
  `Papers.arxiv_2104_01427.nlgkIntegratedOdeResidual`,
  `Papers.arxiv_2104_01427.IsNlgkIntegratedOdeSolution`,
  `Papers.arxiv_2104_01427.isNlgkOdeSolution_of_isNlgkIntegratedOdeSolution`,
  `Papers.arxiv_2104_01427.tanhOde4Poly`.
- Exact solution families (Sets 1–3) and quadratic classification:
  `Papers.arxiv_2104_01427.tanhSet1Profile`, `Papers.arxiv_2104_01427.tanhSet1Wave`,
  `Papers.arxiv_2104_01427.isNlgkSolution_tanhSet1`, `Papers.arxiv_2104_01427.tanhSet2Profile`,
  `Papers.arxiv_2104_01427.tanhSet2Wave`, `Papers.arxiv_2104_01427.isNlgkSolution_tanhSet2`,
  `Papers.arxiv_2104_01427.tanhSet3Profile`, `Papers.arxiv_2104_01427.tanhSet3Wave`,
  `Papers.arxiv_2104_01427.isNlgkSolution_tanhSet3`,
  `Papers.arxiv_2104_01427.tanh_quad_classify`.
- Figure specializations and qualitative properties: `Papers.arxiv_2104_01427.fig1Wave`,
  `Papers.arxiv_2104_01427.isNlgkSolution_fig1`, `Papers.arxiv_2104_01427.fig1Wave_bounds`,
  `Papers.arxiv_2104_01427.fig3Wave`, `Papers.arxiv_2104_01427.isNlgkSolution_fig3`,
  `Papers.arxiv_2104_01427.fig3Wave_bounds`, `Papers.arxiv_2104_01427.fig5Wave`,
  `Papers.arxiv_2104_01427.isNlgkSolution_fig5`, `Papers.arxiv_2104_01427.fig5Wave_bounds`,
  `Papers.arxiv_2104_01427.tendsto_tanhSet3Profile_atTop`,
  `Papers.arxiv_2104_01427.tendsto_tanhSet3Profile_atBot`.
- Source discrepancy witness: `Papers.arxiv_2104_01427.paperLiteralEq34Residual`,
  `Papers.arxiv_2104_01427.paperLiteralEq34Residual_set1_fig1_ne_zero`.

## Source correspondence

Cites `mat-template.tex`:
- Section 4.1 (`\label{29}`–`\label{33}`): `Papers.arxiv_2104_01427.tanhDeriv`,
  `Papers.arxiv_2104_01427.tanhPolyFun`, `Papers.arxiv_2104_01427.iteratedDeriv_tanhPolyFun`,
  `Papers.arxiv_2104_01427.iteratedDeriv_one_tanhPolyFun`,
  `Papers.arxiv_2104_01427.iteratedDeriv_two_tanhPolyFun`.
- Section 4.2 (`\label{34}`–`\label{35}`): `Papers.arxiv_2104_01427.natDegree_tanhDeriv_iterate`,
  `Papers.arxiv_2104_01427.tanh_balance_degree_eq_two`,
  `Papers.arxiv_2104_01427.nlgkIntegratedOdeResidual`,
  `Papers.arxiv_2104_01427.IsNlgkIntegratedOdeSolution`, `Papers.arxiv_2104_01427.tanhQuadPoly`,
  `Papers.arxiv_2104_01427.tanhOde4Poly`, `Papers.arxiv_2104_01427.tanh_quad_classify`.
- Section 4.2, Set 1 and Figs. 1–2: `Papers.arxiv_2104_01427.tanhSet1Profile`,
  `Papers.arxiv_2104_01427.tanhSet1Wave`, `Papers.arxiv_2104_01427.isNlgkSolution_tanhSet1`,
  `Papers.arxiv_2104_01427.fig1Wave`, `Papers.arxiv_2104_01427.isNlgkSolution_fig1`,
  `Papers.arxiv_2104_01427.fig1Wave_bounds`, `Papers.arxiv_2104_01427.fig2Profile`.
- Section 4.2, Set 2 and Figs. 3–4: `Papers.arxiv_2104_01427.tanhSet2Profile`,
  `Papers.arxiv_2104_01427.tanhSet2Wave`, `Papers.arxiv_2104_01427.isNlgkSolution_tanhSet2`,
  `Papers.arxiv_2104_01427.fig3Wave`, `Papers.arxiv_2104_01427.isNlgkSolution_fig3`,
  `Papers.arxiv_2104_01427.fig3Wave_bounds`, `Papers.arxiv_2104_01427.fig4Profile`.
- Section 4.2, Set 3 and Figs. 5–6: `Papers.arxiv_2104_01427.tanhSet3Profile`,
  `Papers.arxiv_2104_01427.tanhSet3Wave`, `Papers.arxiv_2104_01427.isNlgkSolution_tanhSet3`,
  `Papers.arxiv_2104_01427.fig5Wave`, `Papers.arxiv_2104_01427.isNlgkSolution_fig5`,
  `Papers.arxiv_2104_01427.fig5Wave_bounds`, `Papers.arxiv_2104_01427.fig6Profile`,
  `Papers.arxiv_2104_01427.tendsto_tanhSet3Profile_atTop`,
  `Papers.arxiv_2104_01427.tendsto_tanhSet3Profile_atBot`.

## Source notes

- Section 4.2, Eq. `(34)` (line 272): Integrating Eq. `(2.17)` once with respect to $z$ gives
  $\beta U^{(4)} + \mu U'' - \frac{\alpha}{3} U^3 + \frac{\lambda}{2} U^2 + (a - c) U = C_0$
  (with integration constant $C_0 = 0$ for Sets 1–3). Eq. `(34)` prints the higher-order terms as
  $\mu U''' + \beta U^{(5)}$ rather than $\mu U'' + \beta U^{(4)}$.
  `Papers.arxiv_2104_01427.paperLiteralEq34Residual_set1_fig1_ne_zero` proves that the Set 1 /
  Fig. 1 solution does not satisfy literal Eq. `(34)` at $z = \mathrm{artanh}(1/2)$, whereas it
  satisfies both the repaired fourth-order equation and the fifth-order ODE `(2.17)` identically.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_01427

open Filter Polynomial Set

/-! ### Tanh differentiation operator and polynomial calculus -/

/-- Algebraic differentiation operator $P(Y) \mapsto (1 - Y^2) P'(Y)$ representing $\frac{d}{dz}$
in the hyperbolic tangent variable $Y = \tanh(z)$. -/
def tanhDeriv (P : ℝ[X]) : ℝ[X] :=
  (1 - X ^ 2) * P.derivative

/-- Definitional formula for `Papers.arxiv_2104_01427.tanhDeriv`. -/
lemma tanhDeriv_def (P : ℝ[X]) : tanhDeriv P = (1 - X ^ 2) * P.derivative :=
  rfl

/-- Evaluation of `tanhDeriv P` at a scalar `y : ℝ`. -/
@[simp, grind =] lemma eval_tanhDeriv (P : ℝ[X]) (y : ℝ) :
    (tanhDeriv P).eval y = (1 - y ^ 2) * P.derivative.eval y := by
  simp [tanhDeriv_def]

/-- `tanhDeriv` annihilates constant polynomials. -/
@[simp] lemma tanhDeriv_C (r : ℝ) : tanhDeriv (C r) = 0 := by
  simp [tanhDeriv_def]

/-- `tanhDeriv` maps `X` to `1 - X ^ 2`. -/
@[simp] lemma tanhDeriv_X : tanhDeriv (X : ℝ[X]) = 1 - X ^ 2 := by
  simp [tanhDeriv_def]

/-- Additivity of `tanhDeriv`. -/
@[simp] lemma tanhDeriv_add (P Q : ℝ[X]) : tanhDeriv (P + Q) = tanhDeriv P + tanhDeriv Q := by
  simp [tanhDeriv_def, mul_add]

/-- Scalar-linearity of `tanhDeriv`. -/
@[simp] lemma tanhDeriv_C_mul (r : ℝ) (P : ℝ[X]) :
    tanhDeriv (C r * P) = C r * tanhDeriv P := by
  simp [tanhDeriv_def]
  ring

/-- Leibniz product rule for `tanhDeriv`. -/
lemma tanhDeriv_mul (P Q : ℝ[X]) :
    tanhDeriv (P * Q) = tanhDeriv P * Q + P * tanhDeriv Q := by
  simp only [tanhDeriv_def, derivative_mul]
  ring

/-- Real-valued function $z \mapsto P(\tanh z)$ associated with a polynomial
$P \in \mathbb{R}[Y]$. -/
def tanhPolyFun (P : ℝ[X]) (z : ℝ) : ℝ :=
  P.eval (Real.tanh z)

/-- Definitional formula for `Papers.arxiv_2104_01427.tanhPolyFun`. -/
lemma tanhPolyFun_def (P : ℝ[X]) : tanhPolyFun P = fun z ↦ P.eval (Real.tanh z) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.tanhPolyFun`. -/
@[simp, grind =] lemma tanhPolyFun_apply (P : ℝ[X]) (z : ℝ) :
    tanhPolyFun P z = P.eval (Real.tanh z) :=
  rfl

/-- Every polynomial in $\tanh(z)$ is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_tanhPolyFun (P : ℝ[X]) : ContDiff ℝ ⊤ (tanhPolyFun P) := by
  have hpoly : ContDiff ℝ ⊤ (fun y : ℝ ↦ P.eval y) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [eval_add]
      exact hp.add hq
    | monomial n r =>
      simp only [eval_monomial]
      fun_prop
  exact hpoly.comp Real.contDiff_tanh

/-- Chain-rule formula for the derivative of $z \mapsto P(\tanh z)$ at `z`. -/
theorem hasDerivAt_tanhPolyFun (P : ℝ[X]) (z : ℝ) :
    HasDerivAt (tanhPolyFun P) ((tanhDeriv P).eval (Real.tanh z)) z := by
  have h1 : HasDerivAt (fun y : ℝ ↦ P.eval y) (P.derivative.eval (Real.tanh z)) (Real.tanh z) :=
    P.hasDerivAt (Real.tanh z)
  have h2 := h1.comp z (Real.hasDerivAt_tanh z)
  have heq : P.derivative.eval (Real.tanh z) * (1 / Real.cosh z ^ 2) =
      (tanhDeriv P).eval (Real.tanh z) := by
    rw [eval_tanhDeriv, ← Real.one_sub_tanh_sq z]
    ring
  exact h2.congr_deriv heq

/-- Ordinary derivative of `tanhPolyFun P` equals `tanhPolyFun (tanhDeriv P)`. -/
lemma deriv_tanhPolyFun (P : ℝ[X]) :
    deriv (tanhPolyFun P) = tanhPolyFun (tanhDeriv P) :=
  funext fun z ↦ (hasDerivAt_tanhPolyFun P z).deriv

/-- Iterated derivative of order `k` of $z \mapsto P(\tanh z)$ is given by iterating `tanhDeriv`
`k` times and evaluating at $\tanh z$. -/
theorem iteratedDeriv_tanhPolyFun (k : ℕ) (P : ℝ[X]) (z : ℝ) :
    iteratedDeriv k (tanhPolyFun P) z = (tanhDeriv^[k] P).eval (Real.tanh z) := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', deriv_tanhPolyFun, ih (tanhDeriv P), Function.iterate_succ_apply]

/-- Explicit first-order $\tanh$-derivative formula. -/
theorem iteratedDeriv_one_tanhPolyFun (P : ℝ[X]) (z : ℝ) :
    iteratedDeriv 1 (tanhPolyFun P) z =
      (1 - Real.tanh z ^ 2) * P.derivative.eval (Real.tanh z) := by
  rw [iteratedDeriv_tanhPolyFun, Function.iterate_one, eval_tanhDeriv]

/-- Explicit second-order $\tanh$-derivative formula. -/
theorem iteratedDeriv_two_tanhPolyFun (P : ℝ[X]) (z : ℝ) :
    iteratedDeriv 2 (tanhPolyFun P) z =
      (1 - Real.tanh z ^ 2) *
        (-2 * Real.tanh z * P.derivative.eval (Real.tanh z) +
          (1 - Real.tanh z ^ 2) * P.derivative.derivative.eval (Real.tanh z)) := by
  rw [iteratedDeriv_tanhPolyFun, Function.iterate_succ_apply', Function.iterate_one, eval_tanhDeriv,
    tanhDeriv_def, derivative_mul, derivative_sub, derivative_one, derivative_X_sq]
  simp only [zero_sub, eval_add, eval_mul, eval_neg, eval_C, eval_X, eval_sub, eval_one, eval_pow]
  ring

/-! ### Degree growth and homogeneous balancing -/

/-- If `1 ≤ P.natDegree`, applying `tanhDeriv` raises the polynomial degree by exactly `1`. -/
theorem natDegree_tanhDeriv_eq {P : ℝ[X]} (hdeg : 1 ≤ P.natDegree) :
    (tanhDeriv P).natDegree = P.natDegree + 1 := by
  have hd_ne : P.derivative ≠ 0 := by
    intro h0
    have hdeg0 : P.natDegree = 0 := Polynomial.derivative_eq_zero.mp h0
    omega
  have h1x_ne : (1 - X ^ 2 : ℝ[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun q : ℝ[X] ↦ q.eval 0) h0
    norm_num at this
  have h1x_deg : (1 - X ^ 2 : ℝ[X]).natDegree = 2 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt] <;> simp
  have hd_deg : P.derivative.natDegree = P.natDegree - 1 :=
    natDegree_derivative P
  rw [tanhDeriv_def, natDegree_mul h1x_ne hd_ne, h1x_deg, hd_deg]
  omega

/-- Iterating `tanhDeriv` `k` times on a polynomial of degree `M ≥ 1` yields a polynomial of
degree `M + k`. -/
theorem natDegree_tanhDeriv_iterate {P : ℝ[X]} (hdeg : 1 ≤ P.natDegree) (k : ℕ) :
    (tanhDeriv^[k] P).natDegree = P.natDegree + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', natDegree_tanhDeriv_eq (by omega), ih]
    omega

/-- Homogeneous balancing of the fourth-order derivative against the cubic nonlinearity in Eq.
`(34)` forces a nonconstant polynomial `P` in $\tanh(z)$ to have degree `M = 2`. -/
theorem tanh_balance_degree_eq_two {P : ℝ[X]} (hdeg : 1 ≤ P.natDegree)
    (hbal : (tanhDeriv^[4] P).natDegree = (P ^ 3).natDegree) :
    P.natDegree = 2 := by
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  rw [natDegree_tanhDeriv_iterate hdeg 4, natDegree_pow' (by simp [hP0])] at hbal
  omega

/-! ### Integrated fourth-order traveling-wave ODE and quadratic ansatz -/

/-- Pointwise residual of the integrated fourth-order traveling-wave ODE
$\beta U^{(4)} + \mu U'' - \frac{\alpha}{3} U^3 + \frac{\lambda}{2} U^2 + (a - c) U - C_0$. -/
def nlgkIntegratedOdeResidual (a lam al mu be c C₀ : ℝ) (U : ℝ → ℝ) (z : ℝ) : ℝ :=
  be * iteratedDeriv 4 U z + mu * iteratedDeriv 2 U z - (al / 3) * U z ^ 3 +
    (lam / 2) * U z ^ 2 + (a - c) * U z - C₀

/-- Definitional formula for `Papers.arxiv_2104_01427.nlgkIntegratedOdeResidual`. -/
lemma nlgkIntegratedOdeResidual_def (a lam al mu be c C₀ : ℝ) (U : ℝ → ℝ) :
    nlgkIntegratedOdeResidual a lam al mu be c C₀ U = fun z ↦
      be * iteratedDeriv 4 U z + mu * iteratedDeriv 2 U z - (al / 3) * U z ^ 3 +
        (lam / 2) * U z ^ 2 + (a - c) * U z - C₀ :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.nlgkIntegratedOdeResidual`. -/
@[simp, grind =] lemma nlgkIntegratedOdeResidual_apply (a lam al mu be c C₀ : ℝ) (U : ℝ → ℝ)
    (z : ℝ) :
    nlgkIntegratedOdeResidual a lam al mu be c C₀ U z =
      be * iteratedDeriv 4 U z + mu * iteratedDeriv 2 U z - (al / 3) * U z ^ 3 +
        (lam / 2) * U z ^ 2 + (a - c) * U z - C₀ :=
  rfl

/-- Global classical solution predicate for the integrated fourth-order traveling-wave ODE. -/
def IsNlgkIntegratedOdeSolution (a lam al mu be c C₀ : ℝ) (U : ℝ → ℝ) : Prop :=
  (∀ z : ℝ, ContDiffAt ℝ 5 U z) ∧
    (∀ z : ℝ, nlgkIntegratedOdeResidual a lam al mu be c C₀ U z = 0)

/-- Definitional characterization of `Papers.arxiv_2104_01427.IsNlgkIntegratedOdeSolution`. -/
lemma isNlgkIntegratedOdeSolution_def (a lam al mu be c C₀ : ℝ) (U : ℝ → ℝ) :
    IsNlgkIntegratedOdeSolution a lam al mu be c C₀ U =
      ((∀ z : ℝ, ContDiffAt ℝ 5 U z) ∧
        (∀ z : ℝ, nlgkIntegratedOdeResidual a lam al mu be c C₀ U z = 0)) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2104_01427.IsNlgkIntegratedOdeSolution`. -/
@[simp, grind =] lemma isNlgkIntegratedOdeSolution_iff {a lam al mu be c C₀ : ℝ} {U : ℝ → ℝ} :
    IsNlgkIntegratedOdeSolution a lam al mu be c C₀ U ↔
      (∀ z : ℝ, ContDiffAt ℝ 5 U z) ∧
        (∀ z : ℝ, nlgkIntegratedOdeResidual a lam al mu be c C₀ U z = 0) :=
  Iff.rfl

/-- Helper: if `U` is `C^5` at `z`, `iteratedDeriv k U` is differentiable with derivative
`iteratedDeriv (k + 1) U z` for `k ≤ 4`. -/
private lemma hasDerivAt_iteratedDeriv_of_contDiffAt {U : ℝ → ℝ} {k : ℕ} {z : ℝ}
    (hk : k ≤ 4) (hU : ContDiffAt ℝ 5 U z) :
    HasDerivAt (iteratedDeriv k U) (iteratedDeriv (k + 1) U z) z := by
  have hlt : (k : WithTop ℕ∞) < 5 := by exact_mod_cast (by omega : k < 5)
  have hu : UniqueDiffOn ℝ (insert z Set.univ) := by
    rw [Set.insert_eq_of_mem (Set.mem_univ z)]
    exact uniqueDiffOn_univ
  have hdiff : DifferentiableAt ℝ (iteratedDeriv k U) z := by
    simpa only [iteratedDerivWithin_univ, differentiableWithinAt_univ] using
      hU.contDiffWithinAt.differentiableWithinAt_iteratedDerivWithin hlt hu
  rw [iteratedDeriv_succ]
  exact hdiff.hasDerivAt

/-- Differentiating any global $C^5$ solution of the fourth-order integrated traveling-wave ODE
yields a global classical solution of the fifth-order traveling-wave ODE. -/
theorem isNlgkOdeSolution_of_isNlgkIntegratedOdeSolution {a lam al mu be c C₀ : ℝ}
    {U : ℝ → ℝ} (hU : IsNlgkIntegratedOdeSolution a lam al mu be c C₀ U) :
    IsNlgkOdeSolution a lam al mu be c U := by
  refine isNlgkOdeSolution_iff.mpr ⟨hU.1, fun z ↦ ?_⟩
  have hz := hU.1 z
  have h0 : HasDerivAt U (deriv U z) z := (hz.differentiableAt (by norm_num)).hasDerivAt
  have h2 : HasDerivAt (iteratedDeriv 2 U) (iteratedDeriv 3 U z) z :=
    hasDerivAt_iteratedDeriv_of_contDiffAt (by norm_num) hz
  have h4 : HasDerivAt (iteratedDeriv 4 U) (iteratedDeriv 5 U z) z :=
    hasDerivAt_iteratedDeriv_of_contDiffAt (by norm_num) hz
  have hpow3 : HasDerivAt (fun w ↦ (al / 3) * U w ^ 3) ((al / 3) * (3 * U z ^ 2 * deriv U z)) z :=
    ((h0.pow 3).const_mul (al / 3)).congr_deriv (by ring)
  have hpow2 : HasDerivAt (fun w ↦ (lam / 2) * U w ^ 2) ((lam / 2) * (2 * U z * deriv U z)) z :=
    ((h0.pow 2).const_mul (lam / 2)).congr_deriv (by ring)
  have hlin : HasDerivAt (fun w ↦ (a - c) * U w) ((a - c) * deriv U z) z :=
    h0.const_mul (a - c)
  have htot := ((((h4.const_mul be).add (h2.const_mul mu)).sub hpow3).add hpow2).add hlin
    |>.sub (hasDerivAt_const z C₀)
  have hzero : nlgkIntegratedOdeResidual a lam al mu be c C₀ U = fun _ ↦ (0 : ℝ) :=
    funext hU.2
  have hderiv_zero :
      deriv (nlgkIntegratedOdeResidual a lam al mu be c C₀ U) z = 0 := by
    rw [hzero]
    simp
  have hderiv_val : deriv (nlgkIntegratedOdeResidual a lam al mu be c C₀ U) z =
      be * iteratedDeriv 5 U z + mu * iteratedDeriv 3 U z -
        (al / 3) * (3 * U z ^ 2 * deriv U z) + (lam / 2) * (2 * U z * deriv U z) +
        (a - c) * deriv U z - 0 :=
    htot.deriv
  rw [hderiv_zero] at hderiv_val
  rw [nlgkOdeResidual_apply]
  linarith

/-- Quadratic $\tanh$-method ansatz polynomial $a_0 + a_1 Y + a_2 Y^2$. -/
def tanhQuadPoly (a₀ a₁ a₂ : ℝ) : ℝ[X] :=
  C a₀ + C a₁ * X + C a₂ * X ^ 2

/-- Definitional formula for `Papers.arxiv_2104_01427.tanhQuadPoly`. -/
lemma tanhQuadPoly_def (a₀ a₁ a₂ : ℝ) :
    tanhQuadPoly a₀ a₁ a₂ = C a₀ + C a₁ * X + C a₂ * X ^ 2 :=
  rfl

/-- Evaluation of `tanhQuadPoly` at `y : ℝ`. -/
@[simp, grind =] lemma eval_tanhQuadPoly (a₀ a₁ a₂ y : ℝ) :
    (tanhQuadPoly a₀ a₁ a₂).eval y = a₀ + a₁ * y + a₂ * y ^ 2 := by
  simp [tanhQuadPoly_def]

/-- Polynomial in $Y = \tanh(z)$ obtained by applying the integrated fourth-order ODE operator to
a polynomial ansatz `P`. -/
def tanhOde4Poly (a lam al mu be c C₀ : ℝ) (P : ℝ[X]) : ℝ[X] :=
  C be * (tanhDeriv^[4] P) + C mu * (tanhDeriv^[2] P) - C (al / 3) * P ^ 3 +
    C (lam / 2) * P ^ 2 + C (a - c) * P - C C₀

/-- Definitional formula for `Papers.arxiv_2104_01427.tanhOde4Poly`. -/
lemma tanhOde4Poly_def (a lam al mu be c C₀ : ℝ) (P : ℝ[X]) :
    tanhOde4Poly a lam al mu be c C₀ P =
      C be * (tanhDeriv^[4] P) + C mu * (tanhDeriv^[2] P) - C (al / 3) * P ^ 3 +
        C (lam / 2) * P ^ 2 + C (a - c) * P - C C₀ :=
  rfl

/-- Pointwise evaluation of `nlgkIntegratedOdeResidual` on `tanhPolyFun P` equals evaluating
`tanhOde4Poly` at `Real.tanh z`. -/
theorem nlgkIntegratedOdeResidual_tanhPolyFun (a lam al mu be c C₀ : ℝ) (P : ℝ[X]) (z : ℝ) :
    nlgkIntegratedOdeResidual a lam al mu be c C₀ (tanhPolyFun P) z =
      (tanhOde4Poly a lam al mu be c C₀ P).eval (Real.tanh z) := by
  rw [nlgkIntegratedOdeResidual_apply, iteratedDeriv_tanhPolyFun 4, iteratedDeriv_tanhPolyFun 2,
    tanhPolyFun_apply, tanhOde4Poly_def]
  simp [eval_sub, eval_add, eval_mul, eval_pow, eval_C]

/-- Any polynomial `P` solving `tanhOde4Poly a lam al mu be c C₀ P = 0` yields a global classical
traveling-wave solution `u(x, t) = P(tanh(x - c t))` of the NLGK equation. -/
theorem isNlgkSolution_of_tanhOde4Poly_eq_zero {a lam al mu be c C₀ : ℝ} {P : ℝ[X]}
    (hpoly : tanhOde4Poly a lam al mu be c C₀ P = 0) :
    IsNlgkSolution a lam al mu be (fun p ↦ tanhPolyFun P (p.1 - c * p.2)) := by
  have hint : IsNlgkIntegratedOdeSolution a lam al mu be c C₀ (tanhPolyFun P) := by
    refine isNlgkIntegratedOdeSolution_iff.mpr ⟨fun z ↦ (contDiff_tanhPolyFun P).contDiffAt.of_le
      (by simp), fun z ↦ ?_⟩
    rw [nlgkIntegratedOdeResidual_tanhPolyFun, hpoly, eval_zero]
  exact isNlgkSolution_comp_sub_iff.mpr (isNlgkOdeSolution_of_isNlgkIntegratedOdeSolution hint)

/-- Explicit evaluation of `tanhDeriv^[2] (tanhQuadPoly a₀ a₁ a₂)` at `y : ℝ`. -/
private lemma eval_tanhDeriv_two_quad (a₀ a₁ a₂ y : ℝ) :
    (tanhDeriv^[2] (tanhQuadPoly a₀ a₁ a₂)).eval y =
      2 * a₂ - 2 * a₁ * y - 8 * a₂ * y ^ 2 + 2 * a₁ * y ^ 3 + 6 * a₂ * y ^ 4 := by
  have h1 : tanhDeriv (tanhQuadPoly a₀ a₁ a₂) =
      C a₁ + C (2 * a₂) * X + C (-a₁) * X ^ 2 + C (-2 * a₂) * X ^ 3 := by
    apply Polynomial.funext
    intro w
    rw [eval_tanhDeriv, tanhQuadPoly_def]
    simp only [derivative_add, derivative_C, zero_add, derivative_C_mul_X,
      derivative_C_mul_X_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  rw [Function.iterate_succ_apply', Function.iterate_one, h1, eval_tanhDeriv]
  simp only [derivative_add, derivative_C, zero_add, derivative_C_mul_X,
    derivative_C_mul_X_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring

/-- Helper: `tanhDeriv` on a degree-4 polynomial evaluates cleanly. -/
private lemma tanhDeriv_deg4 (b₀ b₁ b₂ b₃ b₄ : ℝ) :
    tanhDeriv (C b₀ + C b₁ * X + C b₂ * X ^ 2 + C b₃ * X ^ 3 + C b₄ * X ^ 4) =
      C b₁ + C (2 * b₂) * X + C (3 * b₃ - b₁) * X ^ 2 +
        C (4 * b₄ - 2 * b₂) * X ^ 3 + C (-3 * b₃) * X ^ 4 + C (-4 * b₄) * X ^ 5 := by
  apply Polynomial.funext
  intro y
  rw [eval_tanhDeriv]
  simp only [derivative_add, derivative_C, zero_add, derivative_C_mul_X,
    derivative_C_mul_X_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring

/-- Helper: algebraic identity evaluating `tanhDeriv^[4] (tanhQuadPoly a₀ a₁ a₂)` at `y : ℝ`. -/
private lemma eval_tanhDeriv_four_quad (a₀ a₁ a₂ y : ℝ) :
    (tanhDeriv^[4] (tanhQuadPoly a₀ a₁ a₂)).eval y =
      -16 * a₂ + 16 * a₁ * y + 136 * a₂ * y ^ 2 - 40 * a₁ * y ^ 3 - 240 * a₂ * y ^ 4 +
        24 * a₁ * y ^ 5 + 120 * a₂ * y ^ 6 := by
  have h2 : tanhDeriv^[2] (tanhQuadPoly a₀ a₁ a₂) =
      C (2 * a₂) + C (-2 * a₁) * X + C (-8 * a₂) * X ^ 2 +
        C (2 * a₁) * X ^ 3 + C (6 * a₂) * X ^ 4 := by
    apply Polynomial.funext
    intro w
    rw [eval_tanhDeriv_two_quad]
    simp
    ring
  rw [show (4 : ℕ) = 2 + 2 by rfl, Function.iterate_add_apply, h2,
    Function.iterate_succ_apply', Function.iterate_one, tanhDeriv_deg4, eval_tanhDeriv]
  simp only [derivative_add, derivative_C, zero_add, derivative_C_mul_X,
    derivative_C_mul_X_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring

/-- Explicit evaluation formula for `tanhOde4Poly a lam al mu be c C₀ (tanhQuadPoly a₀ a₁ a₂)`. -/
theorem eval_tanhOde4Poly_quad (a lam al mu be c C₀ a₀ a₁ a₂ y : ℝ) :
    (tanhOde4Poly a lam al mu be c C₀ (tanhQuadPoly a₀ a₁ a₂)).eval y =
      ((a - c) * a₀ + lam / 2 * a₀ ^ 2 - al / 3 * a₀ ^ 3 + 2 * mu * a₂ - 16 * be * a₂ - C₀) +
        ((a - c) * a₁ + lam * a₀ * a₁ - al * a₀ ^ 2 * a₁ - 2 * mu * a₁ + 16 * be * a₁) * y +
        ((a - c) * a₂ + lam * a₀ * a₂ + lam / 2 * a₁ ^ 2 - al * a₀ ^ 2 * a₂ - al * a₀ * a₁ ^ 2 -
          8 * mu * a₂ + 136 * be * a₂) * y ^ 2 +
        (lam * a₁ * a₂ - 2 * al * a₀ * a₁ * a₂ - al / 3 * a₁ ^ 3 + 2 * mu * a₁ - 40 * be * a₁) *
          y ^ 3 +
        (lam / 2 * a₂ ^ 2 - al * a₀ * a₂ ^ 2 - al * a₁ ^ 2 * a₂ + 6 * mu * a₂ - 240 * be * a₂) *
          y ^ 4 +
        (-al * a₁ * a₂ ^ 2 + 24 * be * a₁) * y ^ 5 +
        (-al / 3 * a₂ ^ 3 + 120 * be * a₂) * y ^ 6 := by
  rw [tanhOde4Poly_def]
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_tanhQuadPoly,
    eval_tanhDeriv_four_quad, eval_tanhDeriv_two_quad]
  ring

/-- Coefficient vanishing conditions for a quadratic $\tanh$-ansatz polynomial
$a_0 + a_1 Y + a_2 Y^2$ solving `tanhOde4Poly = 0` with $C_0 = 0$: when $\alpha \neq 0$ and
$a_2 \neq 0$, we necessarily have $\beta = \alpha a_2^2 / 360$ and $a_1 = 0$, and the three
families Sets 1–3 arise from $a_0 = 0$, $a_2 = -2 a_0$, and $a_2 = -a_0$, respectively. -/
theorem tanh_quad_classify {a lam al mu be c a₀ a₁ a₂ : ℝ}
    (hpoly : tanhOde4Poly a lam al mu be c 0 (tanhQuadPoly a₀ a₁ a₂) = 0)
    (hal : al ≠ 0) (ha₂ : a₂ ≠ 0) :
    be = al * a₂ ^ 2 / 360 ∧ a₁ = 0 ∧
      ((a₀ = 0 →
          mu = al * a₂ ^ 2 / 45 ∧ lam = 16 * al * a₂ / 15 ∧ c = (5 * a + al * a₂ ^ 2) / 5) ∧
        (a₂ = -2 * a₀ →
          al = 15 * (a - c) / (7 * a₀ ^ 2) ∧ be = (a - c) / 42 ∧
            lam = 4 * (a - c) / (7 * a₀) ∧ mu = (a - c) / 3) ∧
        (a₂ = -a₀ →
          c = (45 * a + 15 * lam * a₀ - 8 * al * a₀ ^ 2) / 45 ∧
            be = al * a₀ ^ 2 / 360 ∧ mu = (3 * lam * a₀ - 2 * al * a₀ ^ 2) / 36)) := by
  have hev : ∀ y : ℝ, (tanhOde4Poly a lam al mu be c 0 (tanhQuadPoly a₀ a₁ a₂)).eval y = 0 :=
    fun y ↦ by rw [hpoly, eval_zero]
  let c0 := (a - c) * a₀ + lam / 2 * a₀ ^ 2 - al / 3 * a₀ ^ 3 + 2 * mu * a₂ - 16 * be * a₂
  let c1 := (a - c) * a₁ + lam * a₀ * a₁ - al * a₀ ^ 2 * a₁ - 2 * mu * a₁ + 16 * be * a₁
  let c2 := (a - c) * a₂ + lam * a₀ * a₂ + lam / 2 * a₁ ^ 2 - al * a₀ ^ 2 * a₂ -
    al * a₀ * a₁ ^ 2 - 8 * mu * a₂ + 136 * be * a₂
  let c3 := lam * a₁ * a₂ - 2 * al * a₀ * a₁ * a₂ - al / 3 * a₁ ^ 3 + 2 * mu * a₁ - 40 * be * a₁
  let c4 := lam / 2 * a₂ ^ 2 - al * a₀ * a₂ ^ 2 - al * a₁ ^ 2 * a₂ + 6 * mu * a₂ - 240 * be * a₂
  let c5 := -al * a₁ * a₂ ^ 2 + 24 * be * a₁
  let c6 := -al / 3 * a₂ ^ 3 + 120 * be * a₂
  have hQ : (C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 +
      C c4 * X ^ 4 + C c5 * X ^ 5 + C c6 * X ^ 6 : ℝ[X]) = 0 := by
    apply Polynomial.funext
    intro y
    have := hev y
    rw [eval_tanhOde4Poly_quad] at this
    simp only [sub_zero] at this
    simpa [c0, c1, c2, c3, c4, c5, c6] using this
  have hcoeff : ∀ k, (C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 +
      C c4 * X ^ 4 + C c5 * X ^ 5 + C c6 * X ^ 6 : ℝ[X]).coeff k = 0 := fun k ↦ by
    rw [hQ, coeff_zero]
  have hc0 : c0 = 0 := by simpa using hcoeff 0
  have hc2 : c2 = 0 := by simpa using hcoeff 2
  have hc4 : c4 = 0 := by simpa using hcoeff 4
  have hc5 : c5 = 0 := by simpa using hcoeff 5
  have hc6 : c6 = 0 := by simpa using hcoeff 6
  have hbe : be = al * a₂ ^ 2 / 360 := by
    dsimp [c6] at hc6
    have hmul : a₂ * (120 * be - al * a₂ ^ 2 / 3) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd h ha₂
    · linarith
  have ha1 : a₁ = 0 := by
    dsimp [c5] at hc5
    rw [hbe] at hc5
    have hmul : a₁ * (al * a₂ ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · exact h
    · exact absurd h (mul_ne_zero hal (pow_ne_zero 2 ha₂))
  refine ⟨hbe, ha1, ?_, ?_, ?_⟩
  · rintro rfl
    dsimp only [c0, c2, c4] at hc0 hc2 hc4
    rw [ha1] at hc2 hc4
    rw [hbe] at hc0 hc2 hc4
    have hmu : mu = al * a₂ ^ 2 / 45 := by
      have hmul : a₂ * (2 * mu - 2 * al * a₂ ^ 2 / 45) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd h ha₂
      · linarith
    have hlam : lam = 16 * al * a₂ / 15 := by
      rw [hmu] at hc4
      have hmul : a₂ ^ 2 * (lam / 2 - 8 * al * a₂ / 15) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd h (pow_ne_zero 2 ha₂)
      · linarith
    have hc : c = (5 * a + al * a₂ ^ 2) / 5 := by
      rw [hmu] at hc2
      have hmul : a₂ * (a - c + al * a₂ ^ 2 / 5) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd h ha₂
      · linarith
    exact ⟨hmu, hlam, hc⟩
  · intro ha2_eq
    have ha₀ : a₀ ≠ 0 := by
      intro h0
      simp only [h0, mul_zero] at ha2_eq
      exact ha₂ ha2_eq
    subst ha2_eq
    dsimp only [c0, c2, c4] at hc0 hc2 hc4
    rw [ha1] at hc2 hc4
    rw [hbe] at hc0 hc2 hc4
    have hEqA : (a - c) + lam * a₀ / 2 - 4 * mu + al * a₀ ^ 2 / 45 = 0 := by
      have hmul : a₀ * ((a - c) + lam * a₀ / 2 - 4 * mu + al * a₀ ^ 2 / 45) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left ha₀
    have hEqB : (a - c) + lam * a₀ - 8 * mu + 23 / 45 * (al * a₀ ^ 2) = 0 := by
      have hmul : (-2 * a₀) * ((a - c) + lam * a₀ - 8 * mu + 23 / 45 * (al * a₀ ^ 2)) = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left (by simp [ha₀])
    have hEqC : 2 * (lam * a₀) - 12 * mu + 4 / 3 * (al * a₀ ^ 2) = 0 := by
      have hmul : a₀ * (2 * (lam * a₀) - 12 * mu + 4 / 3 * (al * a₀ ^ 2)) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left ha₀
    have hprod : al * a₀ ^ 2 = 15 * (a - c) / 7 := by linarith
    have hal' : al = 15 * (a - c) / (7 * a₀ ^ 2) := by
      rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha₀))]
      linarith
    have hbe' : be = (a - c) / 42 := by
      rw [hbe]
      have : (-2 * a₀) ^ 2 = 4 * a₀ ^ 2 := by ring
      rw [this]
      linarith
    have hmu' : mu = (a - c) / 3 := by linarith
    have hlam' : lam = 4 * (a - c) / (7 * a₀) := by
      have hwa : lam * a₀ = 4 * (a - c) / 7 := by linarith
      rw [eq_div_iff (mul_ne_zero (by norm_num) ha₀)]
      linarith
    exact ⟨hal', hbe', hlam', hmu'⟩
  · intro ha2_eq
    have ha₀ : a₀ ≠ 0 := by
      intro h0
      simp only [h0, neg_zero] at ha2_eq
      exact ha₂ ha2_eq
    subst ha2_eq
    dsimp only [c2, c4] at hc2 hc4
    rw [ha1, hbe] at hc2 hc4
    have hbe' : be = al * a₀ ^ 2 / 360 := by rw [hbe]; ring
    have hmu' : mu = (3 * lam * a₀ - 2 * al * a₀ ^ 2) / 36 := by
      have hmul : (-a₀) * (-lam * a₀ / 2 + al * a₀ ^ 2 / 3 + 6 * mu) = 0 := by linarith
      have h0 : -lam * a₀ / 2 + al * a₀ ^ 2 / 3 + 6 * mu = 0 :=
        (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr ha₀)
      linarith
    have hc' : c = (45 * a + 15 * lam * a₀ - 8 * al * a₀ ^ 2) / 45 := by
      rw [hmu'] at hc2
      have hmul : (-a₀) * ((a - c) + lam * a₀ / 3 - 8 / 45 * (al * a₀ ^ 2)) = 0 := by linarith
      have h0 : (a - c) + lam * a₀ / 3 - 8 / 45 * (al * a₀ ^ 2) = 0 :=
        (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr ha₀)
      linarith
    exact ⟨hc', hbe', hmu'⟩

/-! ### Exact traveling-wave solution families (Sets 1–3) -/

/-- Set 1 traveling-wave profile $U(z) = a_2 \tanh^2(z)$. -/
def tanhSet1Profile (a₂ z : ℝ) : ℝ :=
  a₂ * Real.tanh z ^ 2

/-- Definitional formula for `Papers.arxiv_2104_01427.tanhSet1Profile`. -/
lemma tanhSet1Profile_def (a₂ z : ℝ) : tanhSet1Profile a₂ z = a₂ * Real.tanh z ^ 2 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.tanhSet1Profile`. -/
@[simp, grind =] lemma tanhSet1Profile_apply (a₂ z : ℝ) :
    tanhSet1Profile a₂ z = a₂ * Real.tanh z ^ 2 :=
  rfl

/-- Set 1 solitary wave solution
$u(x, t) = a_2 \tanh^2\bigl(x - \frac{5a + \alpha a_2^2}{5} t\bigr)$. -/
def tanhSet1Wave (a al a₂ x t : ℝ) : ℝ :=
  tanhSet1Profile a₂ (x - ((5 * a + al * a₂ ^ 2) / 5) * t)

/-- Definitional formula for `Papers.arxiv_2104_01427.tanhSet1Wave`. -/
lemma tanhSet1Wave_def (a al a₂ x t : ℝ) :
    tanhSet1Wave a al a₂ x t = tanhSet1Profile a₂ (x - ((5 * a + al * a₂ ^ 2) / 5) * t) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.tanhSet1Wave`. -/
@[simp, grind =] lemma tanhSet1Wave_apply (a al a₂ x t : ℝ) :
    tanhSet1Wave a al a₂ x t =
      a₂ * Real.tanh (x - ((5 * a + al * a₂ ^ 2) / 5) * t) ^ 2 :=
  rfl

/-- Polynomial annihilation for Set 1 (`Eq. (36)`). -/
theorem tanhOde4Poly_set1 (a al a₂ : ℝ) :
    tanhOde4Poly a (16 * al * a₂ / 15) al (al * a₂ ^ 2 / 45) (al * a₂ ^ 2 / 360)
      ((5 * a + al * a₂ ^ 2) / 5) 0 (tanhQuadPoly 0 0 a₂) = 0 := by
  apply Polynomial.funext
  intro y
  rw [eval_tanhOde4Poly_quad, eval_zero]
  ring

/-- Set 1 satisfies the integrated fourth-order ODE (`Eq. (34)` repaired, $C_0 = 0$) globally. -/
theorem isNlgkIntegratedOdeSolution_tanhSet1 (a al a₂ : ℝ) :
    IsNlgkIntegratedOdeSolution a (16 * al * a₂ / 15) al (al * a₂ ^ 2 / 45)
      (al * a₂ ^ 2 / 360) ((5 * a + al * a₂ ^ 2) / 5) 0 (tanhSet1Profile a₂) := by
  have hfun : tanhSet1Profile a₂ = tanhPolyFun (tanhQuadPoly 0 0 a₂) := by
    ext z
    simp
  rw [hfun]
  refine isNlgkIntegratedOdeSolution_iff.mpr ⟨fun z ↦ (contDiff_tanhPolyFun _).contDiffAt.of_le
    (by simp), fun z ↦ ?_⟩
  rw [nlgkIntegratedOdeResidual_tanhPolyFun, tanhOde4Poly_set1, eval_zero]

/-- Set 1 solves the reduced fifth-order ODE (`Eq. (2.17)`) globally for all $a, \alpha, a_2$. -/
theorem isNlgkOdeSolution_tanhSet1 (a al a₂ : ℝ) :
    IsNlgkOdeSolution a (16 * al * a₂ / 15) al (al * a₂ ^ 2 / 45)
      (al * a₂ ^ 2 / 360) ((5 * a + al * a₂ ^ 2) / 5) (tanhSet1Profile a₂) :=
  isNlgkOdeSolution_of_isNlgkIntegratedOdeSolution (isNlgkIntegratedOdeSolution_tanhSet1 a al a₂)

/-- **Set 1 (`Eq. (36)`)**: for arbitrary $a, \alpha, a_2 \in \mathbb{R}$, `tanhSet1Wave` is a
global classical solution of the NLGK equation with $\lambda = \frac{16\alpha a_2}{15}$,
$\mu = \frac{\alpha a_2^2}{45}$, and $\beta = \frac{\alpha a_2^2}{360}$. -/
theorem isNlgkSolution_tanhSet1 (a al a₂ : ℝ) :
    IsNlgkSolution a (16 * al * a₂ / 15) al (al * a₂ ^ 2 / 45) (al * a₂ ^ 2 / 360)
      (fun p ↦ tanhSet1Wave a al a₂ p.1 p.2) :=
  isNlgkSolution_comp_sub_iff.mpr (isNlgkOdeSolution_tanhSet1 a al a₂)

/-- Set 2 traveling-wave profile $U(z) = a_0 - 2 a_0 \tanh^2(z)$. -/
def tanhSet2Profile (a₀ z : ℝ) : ℝ :=
  a₀ - 2 * a₀ * Real.tanh z ^ 2

/-- Definitional formula for `Papers.arxiv_2104_01427.tanhSet2Profile`. -/
lemma tanhSet2Profile_def (a₀ z : ℝ) :
    tanhSet2Profile a₀ z = a₀ - 2 * a₀ * Real.tanh z ^ 2 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.tanhSet2Profile`. -/
@[simp, grind =] lemma tanhSet2Profile_apply (a₀ z : ℝ) :
    tanhSet2Profile a₀ z = a₀ - 2 * a₀ * Real.tanh z ^ 2 :=
  rfl

/-- Set 2 solitary wave solution $u(x, t) = a_0 - 2 a_0 \tanh^2(x - c t)$. -/
def tanhSet2Wave (a₀ c x t : ℝ) : ℝ :=
  tanhSet2Profile a₀ (x - c * t)

/-- Definitional formula for `Papers.arxiv_2104_01427.tanhSet2Wave`. -/
lemma tanhSet2Wave_def (a₀ c x t : ℝ) :
    tanhSet2Wave a₀ c x t = tanhSet2Profile a₀ (x - c * t) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.tanhSet2Wave`. -/
@[simp, grind =] lemma tanhSet2Wave_apply (a₀ c x t : ℝ) :
    tanhSet2Wave a₀ c x t = a₀ - 2 * a₀ * Real.tanh (x - c * t) ^ 2 :=
  rfl

/-- Polynomial annihilation for Set 2 (`Eq. (37)`) whenever `a₀ ≠ 0`. -/
theorem tanhOde4Poly_set2 {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (a c : ℝ) :
    tanhOde4Poly a (4 * (a - c) / (7 * a₀)) (15 * (a - c) / (7 * a₀ ^ 2))
      ((a - c) / 3) ((a - c) / 42) c 0 (tanhQuadPoly a₀ 0 (-2 * a₀)) = 0 := by
  apply Polynomial.funext
  intro y
  rw [eval_tanhOde4Poly_quad, eval_zero]
  field_simp [ha₀]
  ring

/-- Set 2 satisfies the integrated fourth-order ODE (`Eq. (34)` repaired, $C_0 = 0$) globally
whenever `a₀ ≠ 0`. -/
theorem isNlgkIntegratedOdeSolution_tanhSet2 {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (a c : ℝ) :
    IsNlgkIntegratedOdeSolution a (4 * (a - c) / (7 * a₀)) (15 * (a - c) / (7 * a₀ ^ 2))
      ((a - c) / 3) ((a - c) / 42) c 0 (tanhSet2Profile a₀) := by
  have hfun : tanhSet2Profile a₀ = tanhPolyFun (tanhQuadPoly a₀ 0 (-2 * a₀)) := by
    ext z
    simp [tanhQuadPoly_def]
    ring
  rw [hfun]
  refine isNlgkIntegratedOdeSolution_iff.mpr ⟨fun z ↦ (contDiff_tanhPolyFun _).contDiffAt.of_le
    (by simp), fun z ↦ ?_⟩
  rw [nlgkIntegratedOdeResidual_tanhPolyFun, tanhOde4Poly_set2 ha₀ a c, eval_zero]

/-- Set 2 solves the reduced fifth-order ODE (`Eq. (2.17)`) globally whenever `a₀ ≠ 0`. -/
theorem isNlgkOdeSolution_tanhSet2 {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (a c : ℝ) :
    IsNlgkOdeSolution a (4 * (a - c) / (7 * a₀)) (15 * (a - c) / (7 * a₀ ^ 2))
      ((a - c) / 3) ((a - c) / 42) c (tanhSet2Profile a₀) :=
  isNlgkOdeSolution_of_isNlgkIntegratedOdeSolution (isNlgkIntegratedOdeSolution_tanhSet2 ha₀ a c)

/-- **Set 2 (`Eq. (37)`)**: for arbitrary $a, c \in \mathbb{R}$ and $a_0 \neq 0$, `tanhSet2Wave` is
a global classical solution of the NLGK equation with $\lambda = \frac{4(a-c)}{7 a_0}$,
$\alpha = \frac{15(a-c)}{7 a_0^2}$, $\mu = \frac{a-c}{3}$, and $\beta = \frac{a-c}{42}$. -/
theorem isNlgkSolution_tanhSet2 {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (a c : ℝ) :
    IsNlgkSolution a (4 * (a - c) / (7 * a₀)) (15 * (a - c) / (7 * a₀ ^ 2))
      ((a - c) / 3) ((a - c) / 42) (fun p ↦ tanhSet2Wave a₀ c p.1 p.2) :=
  isNlgkSolution_comp_sub_iff.mpr (isNlgkOdeSolution_tanhSet2 ha₀ a c)

/-- Set 3 traveling-wave profile $U(z) = a_0 - a_0 \tanh^2(z) = a_0 \mathrm{sech}^2(z)$. -/
def tanhSet3Profile (a₀ z : ℝ) : ℝ :=
  a₀ - a₀ * Real.tanh z ^ 2

/-- Definitional formula for `Papers.arxiv_2104_01427.tanhSet3Profile`. -/
lemma tanhSet3Profile_def (a₀ z : ℝ) :
    tanhSet3Profile a₀ z = a₀ - a₀ * Real.tanh z ^ 2 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.tanhSet3Profile`. -/
@[simp, grind =] lemma tanhSet3Profile_apply (a₀ z : ℝ) :
    tanhSet3Profile a₀ z = a₀ - a₀ * Real.tanh z ^ 2 :=
  rfl

/-- Hyperbolic secant representation $a_0 - a_0 \tanh^2(z) = a_0 / \cosh^2(z)$ for Set 3. -/
theorem tanhSet3Profile_eq_div_cosh_sq (a₀ z : ℝ) :
    tanhSet3Profile a₀ z = a₀ / Real.cosh z ^ 2 := by
  calc
    tanhSet3Profile a₀ z = a₀ * (1 - Real.tanh z ^ 2) := by
      rw [tanhSet3Profile_apply]
      ring
    _ = a₀ * (1 / Real.cosh z ^ 2) := by rw [Real.one_sub_tanh_sq z]
    _ = a₀ / Real.cosh z ^ 2 := by ring

/-- Set 3 solitary wave solution
$u(x, t) = a_0 - a_0 \tanh^2\bigl(x - \frac{45a + 15\lambda a_0 - 8\alpha a_0^2}{45} t\bigr)$. -/
def tanhSet3Wave (a lam al a₀ x t : ℝ) : ℝ :=
  tanhSet3Profile a₀ (x - ((45 * a + 15 * lam * a₀ - 8 * al * a₀ ^ 2) / 45) * t)

/-- Definitional formula for `Papers.arxiv_2104_01427.tanhSet3Wave`. -/
lemma tanhSet3Wave_def (a lam al a₀ x t : ℝ) :
    tanhSet3Wave a lam al a₀ x t =
      tanhSet3Profile a₀ (x - ((45 * a + 15 * lam * a₀ - 8 * al * a₀ ^ 2) / 45) * t) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.tanhSet3Wave`. -/
@[simp, grind =] lemma tanhSet3Wave_apply (a lam al a₀ x t : ℝ) :
    tanhSet3Wave a lam al a₀ x t =
      a₀ - a₀ * Real.tanh (x - ((45 * a + 15 * lam * a₀ - 8 * al * a₀ ^ 2) / 45) * t) ^ 2 :=
  rfl

/-- Polynomial annihilation for Set 3 (`Eq. (38)`). -/
theorem tanhOde4Poly_set3 (a lam al a₀ : ℝ) :
    tanhOde4Poly a lam al ((3 * lam * a₀ - 2 * al * a₀ ^ 2) / 36) (al * a₀ ^ 2 / 360)
      ((45 * a + 15 * lam * a₀ - 8 * al * a₀ ^ 2) / 45) 0 (tanhQuadPoly a₀ 0 (-a₀)) = 0 := by
  apply Polynomial.funext
  intro y
  rw [eval_tanhOde4Poly_quad, eval_zero]
  ring

/-- Set 3 satisfies the integrated fourth-order ODE (`Eq. (34)` repaired, $C_0 = 0$) globally. -/
theorem isNlgkIntegratedOdeSolution_tanhSet3 (a lam al a₀ : ℝ) :
    IsNlgkIntegratedOdeSolution a lam al ((3 * lam * a₀ - 2 * al * a₀ ^ 2) / 36)
      (al * a₀ ^ 2 / 360) ((45 * a + 15 * lam * a₀ - 8 * al * a₀ ^ 2) / 45) 0
      (tanhSet3Profile a₀) := by
  have hfun : tanhSet3Profile a₀ = tanhPolyFun (tanhQuadPoly a₀ 0 (-a₀)) := by
    ext z
    simp [tanhQuadPoly_def]
    ring
  rw [hfun]
  refine isNlgkIntegratedOdeSolution_iff.mpr ⟨fun z ↦ (contDiff_tanhPolyFun _).contDiffAt.of_le
    (by simp), fun z ↦ ?_⟩
  rw [nlgkIntegratedOdeResidual_tanhPolyFun, tanhOde4Poly_set3, eval_zero]

/-- Set 3 solves the reduced fifth-order ODE (`Eq. (2.17)`) globally. -/
theorem isNlgkOdeSolution_tanhSet3 (a lam al a₀ : ℝ) :
    IsNlgkOdeSolution a lam al ((3 * lam * a₀ - 2 * al * a₀ ^ 2) / 36) (al * a₀ ^ 2 / 360)
      ((45 * a + 15 * lam * a₀ - 8 * al * a₀ ^ 2) / 45) (tanhSet3Profile a₀) :=
  isNlgkOdeSolution_of_isNlgkIntegratedOdeSolution
    (isNlgkIntegratedOdeSolution_tanhSet3 a lam al a₀)

/-- **Set 3 (`Eq. (38)`)**: for arbitrary $a, \lambda, \alpha, a_0 \in \mathbb{R}$, `tanhSet3Wave`
is a global classical solution of the NLGK equation with
$\mu = \frac{3\lambda a_0 - 2\alpha a_0^2}{36}$ and $\beta = \frac{\alpha a_0^2}{360}$. -/
theorem isNlgkSolution_tanhSet3 (a lam al a₀ : ℝ) :
    IsNlgkSolution a lam al ((3 * lam * a₀ - 2 * al * a₀ ^ 2) / 36) (al * a₀ ^ 2 / 360)
      (fun p ↦ tanhSet3Wave a lam al a₀ p.1 p.2) :=
  isNlgkSolution_comp_sub_iff.mpr (isNlgkOdeSolution_tanhSet3 a lam al a₀)

/-! ### Figure 1–6 specializations and qualitative wave bounds -/

/-- Wave profile of Figures 1–2 (`Eq. (36)` with $a_2 = 1, a = 1, \alpha = 2$, so $c = 7/5$). -/
def fig1Wave (x t : ℝ) : ℝ :=
  tanhSet1Wave 1 2 1 x t

/-- Definitional formula for `Papers.arxiv_2104_01427.fig1Wave`. -/
lemma fig1Wave_def (x t : ℝ) : fig1Wave x t = tanhSet1Wave 1 2 1 x t :=
  rfl

/-- 2D spatial profile of Figure 2 ($t = 1$, $a_2 = 1, a = 1, \alpha = 2$). -/
def fig2Profile (x : ℝ) : ℝ :=
  fig1Wave x 1

/-- Definitional formula for `Papers.arxiv_2104_01427.fig2Profile`. -/
lemma fig2Profile_def (x : ℝ) : fig2Profile x = fig1Wave x 1 :=
  rfl

/-- Figure 1–2 specialization solves the NLGK equation with $a = 1, \lambda = 32/15, \alpha = 2,
\mu = 2/45, \beta = 1/180$. -/
theorem isNlgkSolution_fig1 :
    IsNlgkSolution 1 (32 / 15) 2 (2 / 45) (1 / 180) (fun p ↦ fig1Wave p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ fig1Wave p.1 p.2) = fun p ↦ tanhSet1Wave 1 2 1 p.1 p.2 := rfl
  rw [heq]
  convert isNlgkSolution_tanhSet1 1 2 1 using 1 <;> norm_num

/-- Global amplitude bounds $0 \le u(x, t) < 1$ and trough at $x = \frac{7}{5} t$ for Figure 1. -/
theorem fig1Wave_bounds (x t : ℝ) :
    0 ≤ fig1Wave x t ∧ fig1Wave x t < 1 ∧ fig1Wave ((7 / 5) * t) t = 0 := by
  have hlt : |Real.tanh (x - ((5 * 1 + 2 * 1 ^ 2) / 5) * t)| < 1 :=
    abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  have hsq : Real.tanh (x - ((5 * 1 + 2 * 1 ^ 2) / 5) * t) ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (Real.tanh (x - ((5 * 1 + 2 * 1 ^ 2) / 5) * t))]
  refine ⟨by simp [fig1Wave, sq_nonneg], by simpa [fig1Wave] using hsq, ?_⟩
  simp [fig1Wave]
  ring_nf
  simp

/-- Wave profile of Figures 3–4 (`Eq. (37)` with $a_0 = 1, c = 7/5$). -/
def fig3Wave (x t : ℝ) : ℝ :=
  tanhSet2Wave 1 (7 / 5) x t

/-- Definitional formula for `Papers.arxiv_2104_01427.fig3Wave`. -/
lemma fig3Wave_def (x t : ℝ) : fig3Wave x t = tanhSet2Wave 1 (7 / 5) x t :=
  rfl

/-- 2D spatial profile of Figure 4 ($t = 1$, $a_0 = 1, c = 7/5$). -/
def fig4Profile (x : ℝ) : ℝ :=
  fig3Wave x 1

/-- Definitional formula for `Papers.arxiv_2104_01427.fig4Profile`. -/
lemma fig4Profile_def (x : ℝ) : fig4Profile x = fig3Wave x 1 :=
  rfl

/-- Figure 3–4 specialization solves the NLGK equation for any background drift $a \in \mathbb{R}$
with parameters determined by $a_0 = 1, c = 7/5$. -/
theorem isNlgkSolution_fig3 (a : ℝ) :
    IsNlgkSolution a (4 * (a - 7 / 5) / 7) (15 * (a - 7 / 5) / 7)
      ((a - 7 / 5) / 3) ((a - 7 / 5) / 42) (fun p ↦ fig3Wave p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ fig3Wave p.1 p.2) = fun p ↦ tanhSet2Wave 1 (7 / 5) p.1 p.2 := rfl
  rw [heq]
  simpa using isNlgkSolution_tanhSet2 (a₀ := 1) one_ne_zero a (7 / 5)

/-- Global amplitude bounds $-1 < u(x, t) \le 1$ and crest at $x = \frac{7}{5} t$ for Figure 3. -/
theorem fig3Wave_bounds (x t : ℝ) :
    -1 < fig3Wave x t ∧ fig3Wave x t ≤ 1 ∧ fig3Wave ((7 / 5) * t) t = 1 := by
  have hlt : |Real.tanh (x - 7 / 5 * t)| < 1 :=
    abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  have hsq : Real.tanh (x - 7 / 5 * t) ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (Real.tanh (x - 7 / 5 * t))]
  refine ⟨?_, ?_, ?_⟩
  · simp only [fig3Wave, tanhSet2Wave_apply, mul_one]
    linarith
  · simp only [fig3Wave, tanhSet2Wave_apply, mul_one]
    nlinarith [sq_nonneg (Real.tanh (x - 7 / 5 * t))]
  · simp [fig3Wave]

/-- Wave profile of Figures 5–6 (`Eq. (38)` with $a_0 = 1, a = 1, \lambda = 1$). -/
def fig5Wave (al x t : ℝ) : ℝ :=
  tanhSet3Wave 1 1 al 1 x t

/-- Definitional formula for `Papers.arxiv_2104_01427.fig5Wave`. -/
lemma fig5Wave_def (al x t : ℝ) : fig5Wave al x t = tanhSet3Wave 1 1 al 1 x t :=
  rfl

/-- 2D spatial profile of Figure 6 ($t = 1$, $a_0 = 1, a = 1, \lambda = 1$). -/
def fig6Profile (al x : ℝ) : ℝ :=
  fig5Wave al x 1

/-- Definitional formula for `Papers.arxiv_2104_01427.fig6Profile`. -/
lemma fig6Profile_def (al x : ℝ) : fig6Profile al x = fig5Wave al x 1 :=
  rfl

/-- Figure 5–6 specialization solves the NLGK equation for any cubic parameter $\alpha \in
\mathbb{R}$ with $a_0 = 1, a = 1, \lambda = 1, \mu = \frac{3 - 2\alpha}{36}, \beta =
\frac{\alpha}{360}$. -/
theorem isNlgkSolution_fig5 (al : ℝ) :
    IsNlgkSolution 1 1 al ((3 - 2 * al) / 36) (al / 360) (fun p ↦ fig5Wave al p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ fig5Wave al p.1 p.2) = fun p ↦ tanhSet3Wave 1 1 al 1 p.1 p.2 := rfl
  rw [heq]
  simpa using isNlgkSolution_tanhSet3 1 1 al 1

/-- Global positivity and solitary-wave peak bounds $0 < u(x, t) \le 1$ for Figure 5. -/
theorem fig5Wave_bounds (al x t : ℝ) :
    0 < fig5Wave al x t ∧ fig5Wave al x t ≤ 1 ∧
      fig5Wave al (((60 - 8 * al) / 45) * t) t = 1 := by
  have hlt : |Real.tanh (x - ((45 * 1 + 15 * 1 * 1 - 8 * al * 1 ^ 2) / 45) * t)| < 1 :=
    abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  have hsq : Real.tanh (x - ((45 * 1 + 15 * 1 * 1 - 8 * al * 1 ^ 2) / 45) * t) ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (Real.tanh (x - ((45 * 1 + 15 * 1 * 1 - 8 * al * 1 ^ 2) / 45) * t))]
  refine ⟨?_, ?_, ?_⟩
  · simp only [fig5Wave, tanhSet3Wave_apply]
    linarith
  · simp only [fig5Wave, tanhSet3Wave_apply]
    nlinarith [sq_nonneg (Real.tanh (x - ((45 * 1 + 15 * 1 * 1 - 8 * al * 1 ^ 2) / 45) * t))]
  · simp only [fig5Wave, tanhSet3Wave_apply]
    have hzero : ((60 - 8 * al) / 45) * t -
        ((45 * 1 + 15 * 1 * 1 - 8 * al * 1 ^ 2) / 45) * t = 0 := by
      ring
    rw [hzero, Real.tanh_zero]
    norm_num

/-- Spatial decay to zero as $z \to +\infty$ for the bright solitary wave profile of Set 3. -/
theorem tendsto_tanhSet3Profile_atTop (a₀ : ℝ) :
    Tendsto (tanhSet3Profile a₀) atTop (nhds 0) := by
  have h1 : Tendsto (fun z : ℝ ↦ a₀ - a₀ * Real.tanh z ^ 2) atTop
      (nhds (a₀ - a₀ * (1 : ℝ) ^ 2)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (Real.tendsto_tanh_atTop.pow 2))
  have h0 : a₀ - a₀ * (1 : ℝ) ^ 2 = 0 := by ring
  rw [h0] at h1
  rw [show tanhSet3Profile a₀ = fun z : ℝ ↦ a₀ - a₀ * Real.tanh z ^ 2 from funext fun _ ↦ rfl]
  exact h1

/-- Spatial decay to zero as $z \to -\infty$ for the bright solitary wave profile of Set 3. -/
theorem tendsto_tanhSet3Profile_atBot (a₀ : ℝ) :
    Tendsto (tanhSet3Profile a₀) atBot (nhds 0) := by
  have h1 : Tendsto (fun z : ℝ ↦ a₀ - a₀ * Real.tanh z ^ 2) atBot
      (nhds (a₀ - a₀ * (-1 : ℝ) ^ 2)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (Real.tendsto_tanh_atBot.pow 2))
  have h0 : a₀ - a₀ * (-1 : ℝ) ^ 2 = 0 := by ring
  rw [h0] at h1
  rw [show tanhSet3Profile a₀ = fun z : ℝ ↦ a₀ - a₀ * Real.tanh z ^ 2 from funext fun _ ↦ rfl]
  exact h1

/-! ### Source discrepancy witness for literal Eq. `(34)` -/

/-- Literal printed expression of Eq. `(34)` (line 272 of `mat-template.tex`), using third and
fifth derivatives in the last two terms in place of second and fourth derivatives. -/
def paperLiteralEq34Residual (a lam al mu be c : ℝ) (U : ℝ → ℝ) (z : ℝ) : ℝ :=
  (a - c) * U z + (lam / 2) * U z ^ 2 - (al / 3) * U z ^ 3 +
    mu * iteratedDeriv 3 U z + be * iteratedDeriv 5 U z

/-- Definitional formula for `Papers.arxiv_2104_01427.paperLiteralEq34Residual`. -/
lemma paperLiteralEq34Residual_def (a lam al mu be c : ℝ) (U : ℝ → ℝ) :
    paperLiteralEq34Residual a lam al mu be c U = fun z ↦
      (a - c) * U z + (lam / 2) * U z ^ 2 - (al / 3) * U z ^ 3 +
        mu * iteratedDeriv 3 U z + be * iteratedDeriv 5 U z :=
  rfl

/-- Counterexample refuting literal Eq. `(34)`: the Set 1 / Figure 1 solution ($a = 1, \alpha = 2,
a_2 = 1$) satisfies the fifth-order ODE `(2.17)` and the repaired fourth-order equation identically,
yet yields $-1/20 \neq 0$ in `paperLiteralEq34Residual` at $z = \mathrm{artanh}(1/2)$. -/
theorem paperLiteralEq34Residual_set1_fig1_ne_zero :
    paperLiteralEq34Residual 1 (32 / 15) 2 (2 / 45) (1 / 180) (7 / 5)
        (tanhSet1Profile 1) (Real.artanh (1 / 2)) = -1 / 20 ∧
      paperLiteralEq34Residual 1 (32 / 15) 2 (2 / 45) (1 / 180) (7 / 5)
        (tanhSet1Profile 1) (Real.artanh (1 / 2)) ≠ 0 := by
  have hfun : tanhSet1Profile 1 = tanhPolyFun (X ^ 2) := by
    ext z
    simp
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have htanh : Real.tanh (Real.artanh (1 / 2)) = 1 / 2 := Real.tanh_artanh hmem
  have hx2 : (X ^ 2 : ℝ[X]) = tanhQuadPoly 0 0 1 := by simp [tanhQuadPoly_def]
  have hd3 : iteratedDeriv 3 (tanhPolyFun (X ^ 2)) (Real.artanh (1 / 2)) = -15 / 4 := by
    rw [iteratedDeriv_tanhPolyFun, Function.iterate_succ_apply', eval_tanhDeriv]
    have h2eq : tanhDeriv^[2] (tanhQuadPoly 0 0 1) =
        C 2 + C (-8) * X ^ 2 + C 6 * X ^ 4 := by
      apply Polynomial.funext
      intro w
      rw [eval_tanhDeriv_two_quad]
      simp
      ring
    rw [hx2, h2eq]
    simp only [derivative_add, derivative_C, zero_add, derivative_C_mul_X_pow,
      Nat.cast_ofNat, Nat.reduceSub, pow_one]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, htanh]
    norm_num
  have hd5 : iteratedDeriv 5 (tanhPolyFun (X ^ 2)) (Real.artanh (1 / 2)) = 231 / 8 := by
    rw [iteratedDeriv_tanhPolyFun, Function.iterate_succ_apply', eval_tanhDeriv]
    have h4eq : tanhDeriv^[4] (tanhQuadPoly 0 0 1) =
        C (-16) + C 136 * X ^ 2 + C (-240) * X ^ 4 + C 120 * X ^ 6 := by
      apply Polynomial.funext
      intro w
      rw [eval_tanhDeriv_four_quad]
      simp
      ring
    rw [hx2, h4eq]
    simp only [derivative_add, derivative_C, zero_add, derivative_C_mul_X_pow,
      Nat.cast_ofNat, Nat.reduceSub]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, htanh]
    norm_num
  have hval : paperLiteralEq34Residual 1 (32 / 15) 2 (2 / 45) (1 / 180) (7 / 5)
      (tanhSet1Profile 1) (Real.artanh (1 / 2)) = -1 / 20 := by
    rw [paperLiteralEq34Residual_def]
    dsimp only
    rw [hfun, hd3, hd5, tanhPolyFun_apply]
    simp only [eval_pow, eval_X, htanh]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

end Papers.arxiv_2104_01427

end
