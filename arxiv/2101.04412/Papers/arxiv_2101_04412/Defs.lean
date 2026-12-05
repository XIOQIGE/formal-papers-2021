module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, "Quantum confinement in
   $\alpha$-Grushin planes", arXiv:2101.04412 (v1), https://arxiv.org/abs/2101.04412. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Grushin Manifolds, Unitary Gauge Reduction, and Fiber Differential Expressions

This module formalizes Section 1 (`Grushin manifolds`) and the fiber Sturm–Liouville differential
expressions of Sections 2–4 of Eugenio Pozzoli, *Quantum confinement in $\alpha$-Grushin planes*
(`arXiv:2101.04412v1`).

## Main definitions

* `Papers.«arxiv-2101.04412».grushinHalfPlane`: the open right half-plane
  $M = \{(x, y) \in \mathbb{R}^2 \mid x > 0\} = \mathbb{R}^+ \times \mathbb{R}$.
* `Papers.«arxiv-2101.04412».grushinMetricMatrix`: the $2 \times 2$ Riemannian metric matrix
  $g_\alpha(x) = \mathrm{diag}(1, x^{-2\alpha})$ on $M_\alpha$.
* `Papers.«arxiv-2101.04412».grushinVolumeDensity`: the Riemannian volume density
  $\sqrt{\det g_\alpha(x)} = x^{-\alpha}$ of $\omega_\alpha = x^{-\alpha}\,\mathrm{d}x \wedge
  \mathrm{d}y$.
* `Papers.«arxiv-2101.04412».grushinCurvature`: the Gaussian curvature
  $K_\alpha(x) = -\frac{\alpha(\alpha + 1)}{x^2}$ of $M_\alpha$.
* `Papers.«arxiv-2101.04412».grushinFiberPotential`: the effective 1D Sturm–Liouville potential
  $V_{\alpha,\xi}(x) = -\xi^2 x^{2\alpha} - \frac{\alpha(2 + \alpha)}{4 x^2}$.
* `Papers.«arxiv-2101.04412».grushinFiberDiffExpr`: the fiber Sturm–Liouville differential
  expression $A_\alpha(\xi)\phi(x) = \phi''(x) + V_{\alpha,\xi}(x)\phi(x)$ on $\mathbb{R}^+$.
* `Papers.«arxiv-2101.04412».grushinReducedDiffExpr`: the gauge-transformed fiber differential
  expression $\psi''(x) - \xi^2 x^{2\alpha}\psi(x) - \frac{\alpha}{x}\psi'(x)$ of Equation (6).
* `Papers.«arxiv-2101.04412».grushinGaugeMap` and `Papers.«arxiv-2101.04412».grushinGaugeInvMap`:
  the unitary multiplier transformations $\psi \mapsto x^{-\alpha/2}\psi$ and
  $\phi \mapsto x^{\alpha/2}\phi$ between $L^2(\mathbb{R}^+, x^{-\alpha}\,\mathrm{d}x)$ and
  $L^2(\mathbb{R}^+, \mathrm{d}x)$.
* `Papers.«arxiv-2101.04412».IsFiberODESolution` and
  `Papers.«arxiv-2101.04412».IsReducedODESolution`: classical $C^2$ solutions on $(0, \infty)$ of
  the fiber Sturm–Liouville ODE (line 433) and the reduced ODE (Equation (6), line 440).
* `Papers.«arxiv-2101.04412».wronskian`: the scalar Wronskian
  $W(u, v)(x) = u(x) v'(x) - u'(x) v(x)$.

## Main results

* `Papers.«arxiv-2101.04412».det_grushinMetricMatrix` and
  `Papers.«arxiv-2101.04412».sqrt_det_grushinMetricMatrix`: $\det g_\alpha(x) = x^{-2\alpha}$ and
  $\sqrt{\det g_\alpha(x)} = x^{-\alpha}$ for $x > 0$.
* `Papers.«arxiv-2101.04412».grushinCurvature_eq_zero_iff` and
  `Papers.«arxiv-2101.04412».grushinCurvature_one_ne_zero`: for $x > 0$,
  $K_\alpha(x) = 0 \leftrightarrow \alpha = 0 \lor \alpha = -1$ (recording both the sharp repair
  and the counterexample $\alpha = 1$ to the prose slip $\alpha = 0, 1$ at
  `Quantum_confinement.tex:301`).
* `Papers.«arxiv-2101.04412».grushinFiberDiffExpr_grushinGaugeMap`: the exact differential
  intertwining identity
  $A_\alpha(\xi)(x^{-\alpha/2}\psi)(x) = x^{-\alpha/2}\bigl(\psi''(x) - \xi^2 x^{2\alpha}\psi(x)
  - \frac{\alpha}{x}\psi'(x)\bigr)$ on $(0, \infty)$.
* `Papers.«arxiv-2101.04412».isFiberODESolution_grushinGaugeMap_iff`: $\phi = x^{-\alpha/2}\psi$
  solves the Sturm–Liouville fiber ODE on $(0, \infty)$ if and only if $\psi$ solves the reduced
  ODE (Equation (6)) on $(0, \infty)$.
* `Papers.«arxiv-2101.04412».integrableOn_grushinGaugeMap_sq_iff`: for any measurable
  $S \subseteq (0, \infty)$,
  $x^{-\alpha/2}\psi \in L^2(S, \mathrm{d}x) \leftrightarrow
  \psi \in L^2(S, x^{-\alpha}\,\mathrm{d}x)$.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2101_04412

/-! ### Section 1: The $\alpha$-Grushin Half-Plane, Metric, Volume Form, and Curvature -/

/-- The open right half-plane $M := \{(x, y) \in \mathbb{R}^2 \mid x > 0\} = \mathbb{R}^+ \times
\mathbb{R}$ (`Quantum_confinement.tex:295`). -/
def grushinHalfPlane : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1}

theorem grushinHalfPlane_def : grushinHalfPlane = {p : ℝ × ℝ | 0 < p.1} := by rfl

@[simp]
theorem mem_grushinHalfPlane_iff {p : ℝ × ℝ} : p ∈ grushinHalfPlane ↔ 0 < p.1 := by rfl

theorem grushinHalfPlane_eq_prod : grushinHalfPlane = Ioi (0 : ℝ) ×ˢ univ := by
  ext ⟨x, y⟩
  simp [grushinHalfPlane]

/-- The $2 \times 2$ Riemannian metric matrix
$g_\alpha(x) = \begin{pmatrix} 1 & 0 \\ 0 & x^{-2\alpha} \end{pmatrix}$ of the $\alpha$-Grushin
plane $M_\alpha$ (`Quantum_confinement.tex:295-298`). -/
noncomputable def grushinMetricMatrix (α x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, x ^ (-2 * α)]

theorem grushinMetricMatrix_def (α x : ℝ) :
    grushinMetricMatrix α x = !![1, 0; 0, x ^ (-2 * α)] := by rfl

@[simp]
theorem grushinMetricMatrix_zero_zero (α x : ℝ) : grushinMetricMatrix α x 0 0 = 1 := by rfl

@[simp]
theorem grushinMetricMatrix_zero_one (α x : ℝ) : grushinMetricMatrix α x 0 1 = 0 := by rfl

@[simp]
theorem grushinMetricMatrix_one_zero (α x : ℝ) : grushinMetricMatrix α x 1 0 = 0 := by rfl

@[simp]
theorem grushinMetricMatrix_one_one (α x : ℝ) :
    grushinMetricMatrix α x 1 1 = x ^ (-2 * α) := by rfl

/-- The metric matrix $g_\alpha(x)$ is symmetric (`Quantum_confinement.tex:284, 295`). -/
theorem isSymm_grushinMetricMatrix (α x : ℝ) : (grushinMetricMatrix α x).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The determinant of the Grushin metric matrix is $\det g_\alpha(x) = x^{-2\alpha}$
(`Quantum_confinement.tex:303`). -/
@[simp]
theorem det_grushinMetricMatrix (α x : ℝ) :
    (grushinMetricMatrix α x).det = x ^ (-2 * α) := by
  simp [grushinMetricMatrix, Matrix.det_fin_two]

/-- For $x > 0$, $\det g_\alpha(x) > 0$. -/
theorem det_grushinMetricMatrix_pos (α : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < (grushinMetricMatrix α x).det := by
  rw [det_grushinMetricMatrix]
  exact Real.rpow_pos_of_pos hx (-2 * α)

/-- The Riemannian volume density $\omega_\alpha(x) = x^{-\alpha}$ of the Grushin volume form
$\omega_\alpha = x^{-\alpha}\,\mathrm{d}x \wedge \mathrm{d}y$ (`Quantum_confinement.tex:303`). -/
noncomputable def grushinVolumeDensity (α x : ℝ) : ℝ :=
  x ^ (-α)

theorem grushinVolumeDensity_def (α x : ℝ) : grushinVolumeDensity α x = x ^ (-α) := by rfl

@[simp]
theorem grushinVolumeDensity_apply (α x : ℝ) : grushinVolumeDensity α x = x ^ (-α) := by rfl

theorem grushinVolumeDensity_pos (α : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < grushinVolumeDensity α x :=
  Real.rpow_pos_of_pos hx (-α)

/-- For $x > 0$, the volume density $\sqrt{\det g_\alpha(x)}$ equals $x^{-\alpha}$
(`Quantum_confinement.tex:303`). -/
theorem sqrt_det_grushinMetricMatrix (α : ℝ) {x : ℝ} (hx : 0 < x) :
    Real.sqrt (grushinMetricMatrix α x).det = grushinVolumeDensity α x := by
  rw [det_grushinMetricMatrix, grushinVolumeDensity_def]
  have hsq : x ^ (-2 * α) = (x ^ (-α)) ^ 2 := by
    rw [← Real.rpow_natCast (x ^ (-α)) 2, ← Real.rpow_mul hx.le]
    ring_nf
  rw [hsq, Real.sqrt_sq (Real.rpow_pos_of_pos hx (-α)).le]

/-- The Gaussian curvature $K_\alpha(x) = -\frac{\alpha(\alpha + 1)}{x^2}$ of the $\alpha$-Grushin
manifold $M_\alpha$ (`Quantum_confinement.tex:301`). -/
noncomputable def grushinCurvature (α x : ℝ) : ℝ :=
  -(α * (α + 1)) / x ^ 2

theorem grushinCurvature_def (α x : ℝ) :
    grushinCurvature α x = -(α * (α + 1)) / x ^ 2 := by rfl

@[simp]
theorem grushinCurvature_apply (α x : ℝ) :
    grushinCurvature α x = -(α * (α + 1)) / x ^ 2 := by rfl

/-- Sharp repair for `Quantum_confinement.tex:301`: for $x > 0$, the Gaussian curvature
$K_\alpha(x) = -\frac{\alpha(\alpha + 1)}{x^2}$ vanishes if and only if $\alpha = 0$ or
$\alpha = -1$. -/
theorem grushinCurvature_eq_zero_iff {α x : ℝ} (hx : 0 < x) :
    grushinCurvature α x = 0 ↔ α = 0 ∨ α = -1 := by
  rw [grushinCurvature_def, div_eq_zero_iff, neg_eq_zero, mul_eq_zero]
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
  simp only [hx2, or_false]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · rintro (rfl | rfl) <;> simp

/-- Counterexample to the prose slip at `Quantum_confinement.tex:301` ("except for
$\alpha = 0, 1$"): at $\alpha = 1$, the curvature $K_1(x) = -2 / x^2$ is strictly negative for all
$x > 0$ (whereas $K_{-1}(x) = 0$). -/
theorem grushinCurvature_one_ne_zero {x : ℝ} (hx : 0 < x) :
    grushinCurvature 1 x ≠ 0 ∧ grushinCurvature (-1) x = 0 := by
  refine ⟨?_, ?_⟩
  · rw [ne_eq, grushinCurvature_eq_zero_iff hx]
    norm_num
  · rw [grushinCurvature_eq_zero_iff hx]
    exact Or.inr rfl

/-! ### The Grushin Laplace–Beltrami Operator, Unitary Gauge Map, and Fiber Expressions -/

/-- The 2D Grushin Laplace–Beltrami differential expression
$\Delta_\alpha u(x, y) = \partial_x^2 u(x, y) + x^{2\alpha}\partial_y^2 u(x, y) -
\frac{\alpha}{x}\partial_x u(x, y)$ (`Quantum_confinement.tex:306`, Equation (2)). -/
noncomputable def grushinLaplaceBeltramiExpr (α : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (deriv (fun s ↦ u s y)) x +
    x ^ (2 * α) * deriv (deriv (fun t ↦ u x t)) y -
    (α / x) * deriv (fun s ↦ u s y) x

theorem grushinLaplaceBeltramiExpr_def (α : ℝ) (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    grushinLaplaceBeltramiExpr α u x y =
      deriv (deriv (fun s ↦ u s y)) x +
        x ^ (2 * α) * deriv (deriv (fun t ↦ u x t)) y -
        (α / x) * deriv (fun s ↦ u s y) x := by rfl

/-- The effective 1D Sturm–Liouville potential
$V_{\alpha,\xi}(x) := -\xi^2 x^{2\alpha} - \frac{\alpha(2 + \alpha)}{4 x^2}$
(`Quantum_confinement.tex:314, 335, 429`). -/
noncomputable def grushinFiberPotential (α ξ x : ℝ) : ℝ :=
  -ξ ^ 2 * x ^ (2 * α) - α * (2 + α) / (4 * x ^ 2)

theorem grushinFiberPotential_def (α ξ x : ℝ) :
    grushinFiberPotential α ξ x = -ξ ^ 2 * x ^ (2 * α) - α * (2 + α) / (4 * x ^ 2) := by rfl

@[simp]
theorem grushinFiberPotential_zero_freq (α x : ℝ) :
    grushinFiberPotential α 0 x = -(α * (2 + α) / (4 * x ^ 2)) := by
  simp [grushinFiberPotential]

@[simp]
theorem grushinFiberPotential_neg_freq (α ξ x : ℝ) :
    grushinFiberPotential α (-ξ) x = grushinFiberPotential α ξ x := by
  simp [grushinFiberPotential]

/-- The 1D fiber Sturm–Liouville differential expression
$A_\alpha(\xi)\phi(x) := \phi''(x) + V_{\alpha,\xi}(x)\phi(x) =
\phi''(x) - \xi^2 x^{2\alpha}\phi(x) - \frac{\alpha(2 + \alpha)}{4 x^2}\phi(x)$
(`Quantum_confinement.tex:335, 429`). -/
noncomputable def grushinFiberDiffExpr (α ξ : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv φ) x + grushinFiberPotential α ξ x * φ x

theorem grushinFiberDiffExpr_def (α ξ : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    grushinFiberDiffExpr α ξ φ x =
      deriv (deriv φ) x + grushinFiberPotential α ξ x * φ x := by rfl

/-- The reduced 1D fiber differential expression
$L_{\alpha,\xi}\psi(x) := \psi''(x) - \xi^2 x^{2\alpha}\psi(x) - \frac{\alpha}{x}\psi'(x)$
obtained after the unitary transformation $U_\alpha$ (`Quantum_confinement.tex:440`, Equation
(6)). -/
noncomputable def grushinReducedDiffExpr (α ξ : ℝ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv ψ) x - ξ ^ 2 * x ^ (2 * α) * ψ x - (α / x) * deriv ψ x

theorem grushinReducedDiffExpr_def (α ξ : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    grushinReducedDiffExpr α ξ ψ x =
      deriv (deriv ψ) x - ξ ^ 2 * x ^ (2 * α) * ψ x - (α / x) * deriv ψ x := by rfl

/-- The unitary gauge transformation $U_\alpha : \psi \mapsto x^{-\alpha/2}\psi$ mapping
$L^2(\mathbb{R}^+, x^{-\alpha}\,\mathrm{d}x)$ onto $L^2(\mathbb{R}^+, \mathrm{d}x)$
(`Quantum_confinement.tex:317, 437`). -/
noncomputable def grushinGaugeMap (α : ℝ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  x ^ (-α / 2) * ψ x

theorem grushinGaugeMap_def (α : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    grushinGaugeMap α ψ x = x ^ (-α / 2) * ψ x := by rfl

@[simp]
theorem grushinGaugeMap_apply (α : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    grushinGaugeMap α ψ x = x ^ (-α / 2) * ψ x := by rfl

/-- The inverse unitary gauge transformation $U_\alpha^{-1} : \phi \mapsto x^{\alpha/2}\phi$
mapping $L^2(\mathbb{R}^+, \mathrm{d}x)$ onto $L^2(\mathbb{R}^+, x^{-\alpha}\,\mathrm{d}x)$
(`Quantum_confinement.tex:437`). -/
noncomputable def grushinGaugeInvMap (α : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  x ^ (α / 2) * φ x

theorem grushinGaugeInvMap_def (α : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    grushinGaugeInvMap α φ x = x ^ (α / 2) * φ x := by rfl

@[simp]
theorem grushinGaugeInvMap_apply (α : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    grushinGaugeInvMap α φ x = x ^ (α / 2) * φ x := by rfl

/-- On $\mathbb{R}^+$, `grushinGaugeInvMap α` and `grushinGaugeMap α` are pointwise inverses. -/
theorem grushinGaugeInvMap_grushinGaugeMap (α : ℝ) (ψ : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    grushinGaugeInvMap α (grushinGaugeMap α ψ) x = ψ x := by
  simp only [grushinGaugeInvMap_apply, grushinGaugeMap_apply, ← mul_assoc]
  rw [← Real.rpow_add hx, neg_div, add_neg_cancel, Real.rpow_zero, one_mul]

theorem grushinGaugeMap_grushinGaugeInvMap (α : ℝ) (φ : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    grushinGaugeMap α (grushinGaugeInvMap α φ) x = φ x := by
  simp only [grushinGaugeMap_apply, grushinGaugeInvMap_apply, ← mul_assoc]
  rw [← Real.rpow_add hx, neg_div, neg_add_cancel, Real.rpow_zero, one_mul]

/-! ### Classical ODE Solutions, Wronskian, and the Gauge Intertwining Theorem -/

/-- A function $\phi : \mathbb{R} \to \mathbb{R}$ is a classical $C^2$ solution on
$\mathbb{R}^+ = (0, \infty)$ of the Sturm–Liouville fiber ODE
$\phi''(x) - \xi^2 x^{2\alpha}\phi(x) - \frac{\alpha(2 + \alpha)}{4 x^2}\phi(x) = 0$
(`Quantum_confinement.tex:433`). -/
def IsFiberODESolution (α ξ : ℝ) (φ : ℝ → ℝ) : Prop :=
  (∀ x > 0, DifferentiableAt ℝ φ x) ∧
    (∀ x > 0, DifferentiableAt ℝ (deriv φ) x) ∧
    ∀ x > 0, grushinFiberDiffExpr α ξ φ x = 0

theorem isFiberODESolution_def (α ξ : ℝ) (φ : ℝ → ℝ) :
    IsFiberODESolution α ξ φ =
      ((∀ x > 0, DifferentiableAt ℝ φ x) ∧
        (∀ x > 0, DifferentiableAt ℝ (deriv φ) x) ∧
        ∀ x > 0, grushinFiberDiffExpr α ξ φ x = 0) := by rfl

/-- A function $\psi : \mathbb{R} \to \mathbb{R}$ is a classical $C^2$ solution on
$\mathbb{R}^+ = (0, \infty)$ of the reduced fiber ODE
$\psi''(x) - \xi^2 x^{2\alpha}\psi(x) - \frac{\alpha}{x}\psi'(x) = 0$
(`Quantum_confinement.tex:440`, Equation (6)). -/
def IsReducedODESolution (α ξ : ℝ) (ψ : ℝ → ℝ) : Prop :=
  (∀ x > 0, DifferentiableAt ℝ ψ x) ∧
    (∀ x > 0, DifferentiableAt ℝ (deriv ψ) x) ∧
    ∀ x > 0, grushinReducedDiffExpr α ξ ψ x = 0

theorem isReducedODESolution_def (α ξ : ℝ) (ψ : ℝ → ℝ) :
    IsReducedODESolution α ξ ψ =
      ((∀ x > 0, DifferentiableAt ℝ ψ x) ∧
        (∀ x > 0, DifferentiableAt ℝ (deriv ψ) x) ∧
        ∀ x > 0, grushinReducedDiffExpr α ξ ψ x = 0) := by rfl

/-- The scalar Wronskian $W(u, v)(x) = u(x) v'(x) - u'(x) v(x)$ of two functions
$u, v : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def wronskian (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x * deriv v x - deriv u x * v x

theorem wronskian_def (u v : ℝ → ℝ) (x : ℝ) :
    wronskian u v x = u x * deriv v x - deriv u x * v x := by rfl

@[simp]
theorem wronskian_apply (u v : ℝ → ℝ) (x : ℝ) :
    wronskian u v x = u x * deriv v x - deriv u x * v x := by rfl

/-- First derivative of the gauge-transformed function $\phi(x) = x^{-\alpha/2}\psi(x)$ for
$x > 0$. -/
theorem hasDerivAt_grushinGaugeMap (α : ℝ) {ψ : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hψ : DifferentiableAt ℝ ψ x) :
    HasDerivAt (grushinGaugeMap α ψ)
      ((-α / 2) * x ^ (-α / 2 - 1) * ψ x + x ^ (-α / 2) * deriv ψ x) x :=
  (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).mul hψ.hasDerivAt

theorem deriv_grushinGaugeMap (α : ℝ) {ψ : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hψ : DifferentiableAt ℝ ψ x) :
    deriv (grushinGaugeMap α ψ) x =
      (-α / 2) * x ^ (-α / 2 - 1) * ψ x + x ^ (-α / 2) * deriv ψ x :=
  (hasDerivAt_grushinGaugeMap α hx hψ).deriv

/-- The Wronskian of the gauge-transformed pair $(x^{-\alpha/2}\psi_1, x^{-\alpha/2}\psi_2)$
scales by $x^{-\alpha}$ for $x > 0$. -/
theorem wronskian_grushinGaugeMap (α : ℝ) {ψ₁ ψ₂ : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (h₁ : DifferentiableAt ℝ ψ₁ x) (h₂ : DifferentiableAt ℝ ψ₂ x) :
    wronskian (grushinGaugeMap α ψ₁) (grushinGaugeMap α ψ₂) x =
      x ^ (-α) * wronskian ψ₁ ψ₂ x := by
  rw [wronskian_apply, wronskian_apply, deriv_grushinGaugeMap α hx h₁,
    deriv_grushinGaugeMap α hx h₂, grushinGaugeMap_apply, grushinGaugeMap_apply]
  have hpow : x ^ (-α / 2) * x ^ (-α / 2) = x ^ (-α) := by
    rw [← Real.rpow_add hx]
    ring_nf
  calc
    x ^ (-α / 2) * ψ₁ x * (-α / 2 * x ^ (-α / 2 - 1) * ψ₂ x + x ^ (-α / 2) * deriv ψ₂ x) -
        (-α / 2 * x ^ (-α / 2 - 1) * ψ₁ x + x ^ (-α / 2) * deriv ψ₁ x) * (x ^ (-α / 2) * ψ₂ x)
      = (x ^ (-α / 2) * x ^ (-α / 2)) * (ψ₁ x * deriv ψ₂ x - deriv ψ₁ x * ψ₂ x) := by ring
    _ = x ^ (-α) * (ψ₁ x * deriv ψ₂ x - deriv ψ₁ x * ψ₂ x) := by rw [hpow]

/-- Exact differential intertwining identity for the unitary gauge transformation
$U_\alpha : \psi \mapsto x^{-\alpha/2}\psi$ (`Quantum_confinement.tex:313-317, 433-441`):
for every $C^2$ function $\psi$ on $(0, \infty)$ and $x > 0$,
$$A_\alpha(\xi)(x^{-\alpha/2}\psi)(x) =
  x^{-\alpha/2}\left(\psi''(x) - \xi^2 x^{2\alpha}\psi(x) - \frac{\alpha}{x}\psi'(x)\right).$$ -/
theorem grushinFiberDiffExpr_grushinGaugeMap (α ξ : ℝ) {ψ : ℝ → ℝ}
    (hψ₁ : ∀ y > 0, DifferentiableAt ℝ ψ y)
    (hψ₂ : ∀ y > 0, DifferentiableAt ℝ (deriv ψ) y)
    {x : ℝ} (hx : 0 < x) :
    grushinFiberDiffExpr α ξ (grushinGaugeMap α ψ) x =
      x ^ (-α / 2) * grushinReducedDiffExpr α ξ ψ x := by
  have hderiv_eq :
      deriv (grushinGaugeMap α ψ) =ᶠ[nhds x]
        fun y ↦ (-α / 2) * y ^ (-α / 2 - 1) * ψ y + y ^ (-α / 2) * deriv ψ y := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact deriv_grushinGaugeMap α hy (hψ₁ y hy)
  have hd1 :
      HasDerivAt (fun y ↦ (-α / 2) * y ^ (-α / 2 - 1) * ψ y)
        ((-α / 2) * ((-α / 2 - 1) * x ^ (-α / 2 - 1 - 1)) * ψ x +
          (-α / 2) * x ^ (-α / 2 - 1) * deriv ψ x) x := by
    have hr : HasDerivAt (fun y : ℝ ↦ y ^ (-α / 2 - 1))
        ((-α / 2 - 1) * x ^ (-α / 2 - 1 - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    exact (hr.const_mul (-α / 2)).mul (hψ₁ x hx).hasDerivAt
  have hd2 :
      HasDerivAt (fun y ↦ y ^ (-α / 2) * deriv ψ y)
        ((-α / 2) * x ^ (-α / 2 - 1) * deriv ψ x +
          x ^ (-α / 2) * deriv (deriv ψ) x) x := by
    have hr : HasDerivAt (fun y : ℝ ↦ y ^ (-α / 2)) ((-α / 2) * x ^ (-α / 2 - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    exact hr.mul (hψ₂ x hx).hasDerivAt
  have hd_second :
      deriv (deriv (grushinGaugeMap α ψ)) x =
        (-α / 2) * ((-α / 2 - 1) * x ^ (-α / 2 - 1 - 1)) * ψ x +
          (-α / 2) * x ^ (-α / 2 - 1) * deriv ψ x +
          ((-α / 2) * x ^ (-α / 2 - 1) * deriv ψ x +
            x ^ (-α / 2) * deriv (deriv ψ) x) := by
    rw [Filter.EventuallyEq.deriv_eq hderiv_eq]
    exact (hd1.add hd2).deriv
  have hrpow1 : x ^ (-α / 2 - 1) = x ^ (-α / 2) * x⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one]
  have hrpow2 : x ^ (-α / 2 - 1 - 1) = x ^ (-α / 2) * (x ^ 2)⁻¹ := by
    have hsub : -α / 2 - 1 - 1 = -α / 2 + (-2 : ℝ) := by ring
    rw [hsub, Real.rpow_add hx, Real.rpow_neg hx.le]
    norm_num
  rw [grushinFiberDiffExpr_def, grushinReducedDiffExpr_def, grushinFiberPotential_def,
    grushinGaugeMap_apply, hd_second, hrpow1, hrpow2]
  have hx_ne : x ≠ 0 := hx.ne'
  field_simp [hx_ne]
  ring

/-- A function $\psi$ solves the reduced fiber ODE (Equation (6)) on $(0, \infty)$ if and only
if $\phi = x^{-\alpha/2}\psi$ solves the Sturm–Liouville fiber ODE on $(0, \infty)$
(`Quantum_confinement.tex:433-442`). -/
theorem isFiberODESolution_grushinGaugeMap_iff (α ξ : ℝ) (ψ : ℝ → ℝ) :
    IsFiberODESolution α ξ (grushinGaugeMap α ψ) ↔ IsReducedODESolution α ξ ψ := by
  constructor
  · rintro ⟨hφ₁, hφ₂, hφ₃⟩
    have hψ₁ : ∀ x > 0, DifferentiableAt ℝ ψ x := by
      intro x hx
      have h_eq : ψ =ᶠ[nhds x] grushinGaugeInvMap α (grushinGaugeMap α ψ) := by
        filter_upwards [lt_mem_nhds hx] with y hy
        exact (grushinGaugeInvMap_grushinGaugeMap α ψ hy).symm
      exact ((Real.differentiableAt_rpow_const_of_ne (α / 2) hx.ne').mul
        (hφ₁ x hx)).congr_of_eventuallyEq h_eq
    have hψ₂ : ∀ x > 0, DifferentiableAt ℝ (deriv ψ) x := by
      intro x hx
      have h_eq :
          deriv ψ =ᶠ[nhds x]
            fun y ↦ (α / 2) * y ^ (α / 2 - 1) * grushinGaugeMap α ψ y +
              y ^ (α / 2) * deriv (grushinGaugeMap α ψ) y := by
        filter_upwards [lt_mem_nhds hx] with y hy
        have h_inv : ψ =ᶠ[nhds y] grushinGaugeInvMap α (grushinGaugeMap α ψ) := by
          filter_upwards [lt_mem_nhds hy] with z hz
          exact (grushinGaugeInvMap_grushinGaugeMap α ψ hz).symm
        rw [Filter.EventuallyEq.deriv_eq h_inv]
        exact (((Real.hasDerivAt_rpow_const (Or.inl hy.ne')).mul
          (hφ₁ y hy).hasDerivAt).deriv)
      have hd1 : DifferentiableAt ℝ
          (fun y ↦ (α / 2) * y ^ (α / 2 - 1) * grushinGaugeMap α ψ y) x :=
        ((differentiableAt_const (α / 2)).mul
          (Real.differentiableAt_rpow_const_of_ne (α / 2 - 1) hx.ne')).mul (hφ₁ x hx)
      have hd2 : DifferentiableAt ℝ
          (fun y ↦ y ^ (α / 2) * deriv (grushinGaugeMap α ψ) y) x :=
        (Real.differentiableAt_rpow_const_of_ne (α / 2) hx.ne').mul (hφ₂ x hx)
      exact (hd1.add hd2).congr_of_eventuallyEq h_eq
    refine ⟨hψ₁, hψ₂, fun x hx ↦ ?_⟩
    have hint := grushinFiberDiffExpr_grushinGaugeMap α ξ hψ₁ hψ₂ hx
    rw [hφ₃ x hx] at hint
    exact (mul_eq_zero.mp hint.symm).resolve_left (Real.rpow_pos_of_pos hx (-α / 2)).ne'
  · rintro ⟨hψ₁, hψ₂, hψ₃⟩
    have hφ₁ : ∀ x > 0, DifferentiableAt ℝ (grushinGaugeMap α ψ) x := fun x hx ↦
      (Real.differentiableAt_rpow_const_of_ne (-α / 2) hx.ne').mul (hψ₁ x hx)
    have hφ₂ : ∀ x > 0, DifferentiableAt ℝ (deriv (grushinGaugeMap α ψ)) x := by
      intro x hx
      have h_eq :
          deriv (grushinGaugeMap α ψ) =ᶠ[nhds x]
            fun y ↦ (-α / 2) * y ^ (-α / 2 - 1) * ψ y + y ^ (-α / 2) * deriv ψ y := by
        filter_upwards [lt_mem_nhds hx] with y hy
        exact deriv_grushinGaugeMap α hy (hψ₁ y hy)
      have hd1 : DifferentiableAt ℝ (fun y ↦ (-α / 2) * y ^ (-α / 2 - 1) * ψ y) x :=
        ((differentiableAt_const (-α / 2)).mul
          (Real.differentiableAt_rpow_const_of_ne (-α / 2 - 1) hx.ne')).mul (hψ₁ x hx)
      have hd2 : DifferentiableAt ℝ (fun y ↦ y ^ (-α / 2) * deriv ψ y) x :=
        (Real.differentiableAt_rpow_const_of_ne (-α / 2) hx.ne').mul (hψ₂ x hx)
      exact (hd1.add hd2).congr_of_eventuallyEq h_eq
    refine ⟨hφ₁, hφ₂, fun x hx ↦ ?_⟩
    rw [grushinFiberDiffExpr_grushinGaugeMap α ξ hψ₁ hψ₂ hx, hψ₃ x hx, mul_zero]

/-- Pointwise square identity for the unitary gauge transformation: for $x > 0$,
$(x^{-\alpha/2}\psi(x))^2 = \psi(x)^2 x^{-\alpha}$ (`Quantum_confinement.tex:317, 437`). -/
theorem grushinGaugeMap_sq (α : ℝ) (ψ : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    (grushinGaugeMap α ψ x) ^ 2 = (ψ x) ^ 2 * x ^ (-α) := by
  rw [grushinGaugeMap_apply, mul_pow, ← Real.rpow_natCast (x ^ (-α / 2)) 2,
    ← Real.rpow_mul hx.le]
  ring_nf

/-- Weighted-to-unweighted $L^2$ integrability equivalence under the unitary gauge map $U_\alpha$
(`Quantum_confinement.tex:435-442`): for any measurable subset $S \subseteq (0, \infty)$ (in
particular $S = (0, 1)$ and $S = (1, \infty)$), $x^{-\alpha/2}\psi \in L^2(S, \mathrm{d}x)$ if and
only if $\psi \in L^2(S, x^{-\alpha}\,\mathrm{d}x)$. -/
theorem integrableOn_grushinGaugeMap_sq_iff (α : ℝ) (ψ : ℝ → ℝ) {S : Set ℝ}
    (hS : S ⊆ Ioi 0) (hS_meas : MeasurableSet S) :
    IntegrableOn (fun x ↦ (grushinGaugeMap α ψ x) ^ 2) S volume ↔
      IntegrableOn (fun x ↦ (ψ x) ^ 2 * x ^ (-α)) S volume :=
  integrableOn_congr_fun (fun _ hx ↦ grushinGaugeMap_sq α ψ (hS hx)) hS_meas

end Papers.arxiv_2101_04412
