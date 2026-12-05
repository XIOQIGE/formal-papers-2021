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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2101_04412.Defs

/-!
# Explicit Fundamental Solutions of the Grushin Fiber ODEs

This module formalizes the four explicit fundamental solution pairs $(\psi_1, \psi_2)$ of the
reduced fiber differential equation (Equation (6))
$$\psi''(x) - \xi^2 x^{2\alpha}\psi(x) - \frac{\alpha}{x}\psi'(x) = 0$$
and their unitary gauge-transformed Sturm–Liouville counterparts
$(\phi_1, \phi_2) = (x^{-\alpha/2}\psi_1, x^{-\alpha/2}\psi_2)$ solving
$$\phi''(x) - \xi^2 x^{2\alpha}\phi(x) - \frac{\alpha(2 + \alpha)}{4 x^2}\phi(x) = 0$$
on $(0, \infty)$ across all parameter regimes $(\alpha, \xi) \in \mathbb{R}^2$, together with their
exact Wronskians and linear independence on $(0, \infty)$, from Section 4 of Eugenio Pozzoli,
*Quantum confinement in $\alpha$-Grushin planes* (`arXiv:2101.04412v1`,
`Quantum_confinement.tex:431-450`).

## Main definitions

* `Papers.«arxiv-2101.04412».reducedSolZero1`, `Papers.«arxiv-2101.04412».reducedSolZero2`:
  the fundamental solutions $\psi_1(x) = 1$ and $\psi_2(x) = x^{1+\alpha}$ for $\xi = 0$,
  $\alpha \neq -1$ (`Quantum_confinement.tex:443`).
* `Papers.«arxiv-2101.04412».reducedSolZeroCrit1`, `Papers.«arxiv-2101.04412».reducedSolZeroCrit2`:
  the fundamental solutions $\psi_1(x) = 1$ and $\psi_2(x) = \log x$ for $\xi = 0$, $\alpha = -1$
  (`Quantum_confinement.tex:443`).
* `Papers.«arxiv-2101.04412».reducedSolNonzero1`, `Papers.«arxiv-2101.04412».reducedSolNonzero2`:
  the fundamental solutions $\psi_1(x) = \exp\bigl(\frac{\xi x^{1+\alpha}}{1+\alpha}\bigr)$ and
  $\psi_2(x) = \exp\bigl(-\frac{\xi x^{1+\alpha}}{1+\alpha}\bigr)$ for $\xi \neq 0$,
  $\alpha \neq -1$ (`Quantum_confinement.tex:448`).
* `Papers.«arxiv-2101.04412».reducedSolCrit1`, `Papers.«arxiv-2101.04412».reducedSolCrit2`:
  the fundamental solutions $\psi_1(x) = x^\xi$ and $\psi_2(x) = x^{-\xi}$ for $\xi \neq 0$,
  $\alpha = -1$ (`Quantum_confinement.tex:450`).
* `Papers.«arxiv-2101.04412».grushinReducedSol1`, `Papers.«arxiv-2101.04412».grushinReducedSol2`:
  unified fundamental solution pair of the reduced ODE (Equation (6)) for all
  $(\alpha, \xi) \in \mathbb{R}^2$.
* `Papers.«arxiv-2101.04412».grushinFiberSol1`, `Papers.«arxiv-2101.04412».grushinFiberSol2`:
  unified fundamental solution pair of the Sturm–Liouville fiber ODE for all
  $(\alpha, \xi) \in \mathbb{R}^2$.

## Main results

* `Papers.«arxiv-2101.04412».isReducedODESolution_reducedSolZero1`,
  `Papers.«arxiv-2101.04412».isReducedODESolution_reducedSolZero2`,
  `Papers.«arxiv-2101.04412».wronskian_reducedSolZero`,
  `Papers.«arxiv-2101.04412».wronskian_reducedSolZero_ne_zero`: ODE verification and Wronskian
  $W(\psi_1, \psi_2)(x) = (1 + \alpha)x^\alpha \neq 0$ in Regime 1 ($\xi = 0, \alpha \neq -1$).
* `Papers.«arxiv-2101.04412».isReducedODESolution_reducedSolZeroCrit1`,
  `Papers.«arxiv-2101.04412».isReducedODESolution_reducedSolZeroCrit2`,
  `Papers.«arxiv-2101.04412».wronskian_reducedSolZeroCrit`,
  `Papers.«arxiv-2101.04412».wronskian_reducedSolZeroCrit_ne_zero`: ODE verification and Wronskian
  $W(\psi_1, \psi_2)(x) = x^{-1} \neq 0$ in Regime 2 ($\xi = 0, \alpha = -1$).
* `Papers.«arxiv-2101.04412».isReducedODESolution_reducedSolNonzero1`,
  `Papers.«arxiv-2101.04412».isReducedODESolution_reducedSolNonzero2`,
  `Papers.«arxiv-2101.04412».wronskian_reducedSolNonzero`,
  `Papers.«arxiv-2101.04412».wronskian_reducedSolNonzero_ne_zero`: ODE verification and Wronskian
  $W(\psi_1, \psi_2)(x) = -2\xi x^\alpha \neq 0$ in Regime 3 ($\xi \neq 0, \alpha \neq -1$).
* `Papers.«arxiv-2101.04412».isReducedODESolution_reducedSolCrit1`,
  `Papers.«arxiv-2101.04412».isReducedODESolution_reducedSolCrit2`,
  `Papers.«arxiv-2101.04412».wronskian_reducedSolCrit`,
  `Papers.«arxiv-2101.04412».wronskian_reducedSolCrit_ne_zero`: ODE verification and Wronskian
  $W(\psi_1, \psi_2)(x) = -2\xi x^{-1} \neq 0$ in Regime 4 ($\xi \neq 0, \alpha = -1$).
* `Papers.«arxiv-2101.04412».isReducedODESolution_grushinReducedSol1`,
  `Papers.«arxiv-2101.04412».isReducedODESolution_grushinReducedSol2`,
  `Papers.«arxiv-2101.04412».isFiberODESolution_grushinFiberSol1`,
  `Papers.«arxiv-2101.04412».isFiberODESolution_grushinFiberSol2`,
  `Papers.«arxiv-2101.04412».wronskian_grushinReducedSol_ne_zero`,
  `Papers.«arxiv-2101.04412».wronskian_grushinFiberSol_ne_zero`: unified ODE satisfaction and
  non-vanishing Wronskian on $(0, \infty)$ for all $(\alpha, \xi) \in \mathbb{R}^2$.
-/

public section

namespace Papers.arxiv_2101_04412

/-! ### Helper invariance under frequency negation -/

private theorem grushinReducedDiffExpr_neg_freq (α ξ : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    grushinReducedDiffExpr α (-ξ) ψ x = grushinReducedDiffExpr α ξ ψ x := by
  simp [grushinReducedDiffExpr_def]

private theorem isReducedODESolution_neg_freq_iff (α ξ : ℝ) (ψ : ℝ → ℝ) :
    IsReducedODESolution α (-ξ) ψ ↔ IsReducedODESolution α ξ ψ := by
  simp only [isReducedODESolution_def, grushinReducedDiffExpr_neg_freq]

/-! ### Regime 1: Zero Fourier Mode and Generic Parameter ($\xi = 0, \alpha \neq -1$) -/

/-- First fundamental solution $\psi_1(x) = 1$ of the reduced fiber ODE `\eqref{equazione}` for
$\xi = 0$ (`Quantum_confinement.tex:443`). -/
def reducedSolZero1 : ℝ → ℝ :=
  fun _ ↦ 1

theorem reducedSolZero1_def : reducedSolZero1 = fun _ ↦ 1 := by rfl

@[simp]
theorem reducedSolZero1_apply (x : ℝ) : reducedSolZero1 x = 1 := by rfl

/-- Second fundamental solution $\psi_2(x) = x^{1+\alpha}$ of the reduced fiber ODE
`\eqref{equazione}` for $\xi = 0$ and $\alpha \neq -1$ (`Quantum_confinement.tex:443`). -/
noncomputable def reducedSolZero2 (α : ℝ) : ℝ → ℝ :=
  fun x ↦ x ^ (1 + α)

theorem reducedSolZero2_def (α : ℝ) : reducedSolZero2 α = fun x ↦ x ^ (1 + α) := by rfl

@[simp]
theorem reducedSolZero2_apply (α x : ℝ) : reducedSolZero2 α x = x ^ (1 + α) := by rfl

theorem hasDerivAt_reducedSolZero1 (x : ℝ) : HasDerivAt reducedSolZero1 0 x :=
  hasDerivAt_const x 1

@[simp]
theorem deriv_reducedSolZero1 : deriv reducedSolZero1 = fun _ ↦ 0 := by
  ext x
  exact (hasDerivAt_reducedSolZero1 x).deriv

theorem hasDerivAt_reducedSolZero2 (α : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (reducedSolZero2 α) ((1 + α) * x ^ α) x := by
  have h := Real.hasDerivAt_rpow_const (p := 1 + α) (x := x) (Or.inl hx.ne')
  rw [add_sub_cancel_left] at h
  exact h

theorem deriv_reducedSolZero2 (α : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (reducedSolZero2 α) x = (1 + α) * x ^ α :=
  (hasDerivAt_reducedSolZero2 α hx).deriv

/-- The constant function $\psi_1(x) = 1$ solves the reduced fiber ODE `\eqref{equazione}` for
$\xi = 0$ and every $\alpha \in \mathbb{R}$ (`Quantum_confinement.tex:443`). -/
theorem isReducedODESolution_reducedSolZero1 (α : ℝ) :
    IsReducedODESolution α 0 reducedSolZero1 := by
  rw [isReducedODESolution_def]
  refine ⟨fun x _ ↦ (hasDerivAt_reducedSolZero1 x).differentiableAt, ?_, ?_⟩
  · intro x _
    rw [deriv_reducedSolZero1]
    exact differentiableAt_const 0
  · intro x _
    rw [grushinReducedDiffExpr_def, deriv_reducedSolZero1]
    simp

/-- The power function $\psi_2(x) = x^{1+\alpha}$ solves the reduced fiber ODE `\eqref{equazione}`
for $\xi = 0$ and every $\alpha \in \mathbb{R}$ (`Quantum_confinement.tex:443`). -/
theorem isReducedODESolution_reducedSolZero2 (α : ℝ) :
    IsReducedODESolution α 0 (reducedSolZero2 α) := by
  rw [isReducedODESolution_def]
  have hderiv_eq : ∀ x > 0,
      deriv (reducedSolZero2 α) =ᶠ[nhds x] fun y ↦ (1 + α) * y ^ α := by
    intro x hx
    filter_upwards [lt_mem_nhds hx] with y hy
    exact deriv_reducedSolZero2 α hy
  refine ⟨fun x hx ↦ (hasDerivAt_reducedSolZero2 α hx).differentiableAt, ?_, ?_⟩
  · intro x hx
    have hd : DifferentiableAt ℝ (fun y : ℝ ↦ (1 + α) * y ^ α) x :=
      (differentiableAt_const (1 + α)).mul (Real.differentiableAt_rpow_const_of_ne α hx.ne')
    exact hd.congr_of_eventuallyEq (hderiv_eq x hx)
  · intro x hx
    have hd2 : HasDerivAt (fun y : ℝ ↦ (1 + α) * y ^ α) ((1 + α) * (α * x ^ (α - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (1 + α)
    have hdd : deriv (deriv (reducedSolZero2 α)) x = (1 + α) * (α * x ^ (α - 1)) := by
      rw [Filter.EventuallyEq.deriv_eq (hderiv_eq x hx)]
      exact hd2.deriv
    have hrpow : x ^ (α - 1) = x ^ α * x⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one]
    rw [grushinReducedDiffExpr_def, hdd, deriv_reducedSolZero2 α hx, hrpow]
    have hx_ne : x ≠ 0 := hx.ne'
    field_simp [hx_ne]
    ring

/-- For $x > 0$, the Wronskian of $\psi_1(x) = 1$ and $\psi_2(x) = x^{1+\alpha}$ is
$W(\psi_1, \psi_2)(x) = (1 + \alpha)x^\alpha$ (`Quantum_confinement.tex:443`). -/
theorem wronskian_reducedSolZero (α : ℝ) {x : ℝ} (hx : 0 < x) :
    wronskian reducedSolZero1 (reducedSolZero2 α) x = (1 + α) * x ^ α := by
  rw [wronskian_apply, deriv_reducedSolZero2 α hx, deriv_reducedSolZero1,
    reducedSolZero1_apply, reducedSolZero2_apply]
  ring

/-- For $\alpha \neq -1$ and $x > 0$, the Wronskian of $\psi_1(x) = 1$ and
$\psi_2(x) = x^{1+\alpha}$ is non-zero (`Quantum_confinement.tex:443`). -/
theorem wronskian_reducedSolZero_ne_zero {α x : ℝ} (hα : α ≠ -1) (hx : 0 < x) :
    wronskian reducedSolZero1 (reducedSolZero2 α) x ≠ 0 := by
  rw [wronskian_reducedSolZero α hx]
  refine mul_ne_zero ?_ (Real.rpow_pos_of_pos hx α).ne'
  intro h
  apply hα
  linarith

/-! ### Regime 2: Zero Fourier Mode and Critical Parameter ($\xi = 0, \alpha = -1$) -/

/-- First fundamental solution $\psi_1(x) = 1$ of the reduced fiber ODE `\eqref{equazione}` for
$\xi = 0$ and $\alpha = -1$ (`Quantum_confinement.tex:443`). -/
def reducedSolZeroCrit1 : ℝ → ℝ :=
  fun _ ↦ 1

theorem reducedSolZeroCrit1_def : reducedSolZeroCrit1 = fun _ ↦ 1 := by rfl

@[simp]
theorem reducedSolZeroCrit1_apply (x : ℝ) : reducedSolZeroCrit1 x = 1 := by rfl

/-- Second fundamental solution $\psi_2(x) = \log x$ of the reduced fiber ODE `\eqref{equazione}`
for $\xi = 0$ and $\alpha = -1$ (`Quantum_confinement.tex:443`). -/
noncomputable def reducedSolZeroCrit2 : ℝ → ℝ :=
  Real.log

theorem reducedSolZeroCrit2_def : reducedSolZeroCrit2 = Real.log := by rfl

@[simp]
theorem reducedSolZeroCrit2_apply (x : ℝ) : reducedSolZeroCrit2 x = Real.log x := by rfl

theorem hasDerivAt_reducedSolZeroCrit2 {x : ℝ} (hx : 0 < x) :
    HasDerivAt reducedSolZeroCrit2 x⁻¹ x :=
  Real.hasDerivAt_log hx.ne'

@[simp]
theorem deriv_reducedSolZeroCrit1 : deriv reducedSolZeroCrit1 = fun _ ↦ 0 :=
  deriv_reducedSolZero1

@[simp]
theorem deriv_reducedSolZeroCrit2 : deriv reducedSolZeroCrit2 = Inv.inv :=
  Real.deriv_log'

/-- The constant function $\psi_1(x) = 1$ solves the reduced fiber ODE `\eqref{equazione}` for
$\alpha = -1$ and $\xi = 0$ (`Quantum_confinement.tex:443`). -/
theorem isReducedODESolution_reducedSolZeroCrit1 :
    IsReducedODESolution (-1) 0 reducedSolZeroCrit1 :=
  isReducedODESolution_reducedSolZero1 (-1)

/-- The logarithmic function $\psi_2(x) = \log x$ solves the reduced fiber ODE `\eqref{equazione}`
for $\alpha = -1$ and $\xi = 0$ (`Quantum_confinement.tex:443`). -/
theorem isReducedODESolution_reducedSolZeroCrit2 :
    IsReducedODESolution (-1) 0 reducedSolZeroCrit2 := by
  rw [isReducedODESolution_def]
  refine ⟨fun x hx ↦ (hasDerivAt_reducedSolZeroCrit2 hx).differentiableAt, ?_, ?_⟩
  · intro x hx
    rw [deriv_reducedSolZeroCrit2]
    exact differentiableAt_inv hx.ne'
  · intro x hx
    rw [grushinReducedDiffExpr_def, deriv_reducedSolZeroCrit2, deriv_inv]
    have hx_ne : x ≠ 0 := hx.ne'
    field_simp [hx_ne]
    ring

/-- For $x > 0$, the Wronskian of $\psi_1(x) = 1$ and $\psi_2(x) = \log x$ is
$W(\psi_1, \psi_2)(x) = x^{-1}$ (`Quantum_confinement.tex:443`). -/
theorem wronskian_reducedSolZeroCrit {x : ℝ} (hx : 0 < x) :
    wronskian reducedSolZeroCrit1 reducedSolZeroCrit2 x = x⁻¹ := by
  rw [wronskian_apply, (hasDerivAt_reducedSolZeroCrit2 hx).deriv, deriv_reducedSolZeroCrit1,
    reducedSolZeroCrit1_apply]
  ring

/-- For $x > 0$, the Wronskian of $\psi_1(x) = 1$ and $\psi_2(x) = \log x$ is non-zero
(`Quantum_confinement.tex:443`). -/
theorem wronskian_reducedSolZeroCrit_ne_zero {x : ℝ} (hx : 0 < x) :
    wronskian reducedSolZeroCrit1 reducedSolZeroCrit2 x ≠ 0 := by
  rw [wronskian_reducedSolZeroCrit hx]
  exact inv_ne_zero hx.ne'

/-! ### Regime 3: Nonzero Fourier Mode and Generic Parameter ($\xi \neq 0, \alpha \neq -1$) -/

/-- First fundamental solution
$\psi_1(x) = \exp\bigl(\frac{\xi x^{1+\alpha}}{1+\alpha}\bigr)$ of the reduced fiber ODE
`\eqref{equazione}` for $\xi \neq 0$ and $\alpha \neq -1$ (`Quantum_confinement.tex:448`). -/
noncomputable def reducedSolNonzero1 (α ξ : ℝ) : ℝ → ℝ :=
  fun x ↦ Real.exp (ξ * x ^ (1 + α) / (1 + α))

theorem reducedSolNonzero1_def (α ξ : ℝ) :
    reducedSolNonzero1 α ξ = fun x ↦ Real.exp (ξ * x ^ (1 + α) / (1 + α)) := by rfl

@[simp]
theorem reducedSolNonzero1_apply (α ξ x : ℝ) :
    reducedSolNonzero1 α ξ x = Real.exp (ξ * x ^ (1 + α) / (1 + α)) := by rfl

/-- Second fundamental solution
$\psi_2(x) = \exp\bigl(-\frac{\xi x^{1+\alpha}}{1+\alpha}\bigr)$ of the reduced fiber ODE
`\eqref{equazione}` for $\xi \neq 0$ and $\alpha \neq -1$ (`Quantum_confinement.tex:448`). -/
noncomputable def reducedSolNonzero2 (α ξ : ℝ) : ℝ → ℝ :=
  fun x ↦ Real.exp (-(ξ * x ^ (1 + α) / (1 + α)))

theorem reducedSolNonzero2_def (α ξ : ℝ) :
    reducedSolNonzero2 α ξ = fun x ↦ Real.exp (-(ξ * x ^ (1 + α) / (1 + α))) := by rfl

@[simp]
theorem reducedSolNonzero2_apply (α ξ x : ℝ) :
    reducedSolNonzero2 α ξ x = Real.exp (-(ξ * x ^ (1 + α) / (1 + α))) := by rfl

theorem reducedSolNonzero2_eq_neg_freq (α ξ : ℝ) :
    reducedSolNonzero2 α ξ = reducedSolNonzero1 α (-ξ) := by
  ext x
  simp [neg_mul, neg_div]

theorem reducedSolNonzero1_mul_reducedSolNonzero2 (α ξ x : ℝ) :
    reducedSolNonzero1 α ξ x * reducedSolNonzero2 α ξ x = 1 := by
  rw [reducedSolNonzero1_apply, reducedSolNonzero2_apply, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero]

theorem hasDerivAt_reducedSolNonzero1 {α : ℝ} (hα : α ≠ -1) (ξ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (reducedSolNonzero1 α ξ) (ξ * x ^ α * reducedSolNonzero1 α ξ x) x := by
  have h1α : 1 + α ≠ 0 := by
    intro h
    apply hα
    linarith
  have hrpow : HasDerivAt (fun y : ℝ ↦ y ^ (1 + α)) ((1 + α) * x ^ α) x := by
    have h := Real.hasDerivAt_rpow_const (p := 1 + α) (x := x) (Or.inl hx.ne')
    rw [add_sub_cancel_left] at h
    exact h
  have harg : HasDerivAt (fun y : ℝ ↦ ξ * y ^ (1 + α) / (1 + α)) (ξ * x ^ α) x := by
    have h := (hrpow.const_mul ξ).div_const (1 + α)
    have hsimp : ξ * ((1 + α) * x ^ α) / (1 + α) = ξ * x ^ α := by
      field_simp [h1α]
    rwa [hsimp] at h
  have hexp := harg.exp
  rw [mul_comm] at hexp
  exact hexp

theorem deriv_reducedSolNonzero1 {α : ℝ} (hα : α ≠ -1) (ξ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (reducedSolNonzero1 α ξ) x = ξ * x ^ α * reducedSolNonzero1 α ξ x :=
  (hasDerivAt_reducedSolNonzero1 hα ξ hx).deriv

theorem hasDerivAt_reducedSolNonzero2 {α : ℝ} (hα : α ≠ -1) (ξ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (reducedSolNonzero2 α ξ) (-ξ * x ^ α * reducedSolNonzero2 α ξ x) x := by
  rw [reducedSolNonzero2_eq_neg_freq]
  exact hasDerivAt_reducedSolNonzero1 hα (-ξ) hx

theorem deriv_reducedSolNonzero2 {α : ℝ} (hα : α ≠ -1) (ξ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (reducedSolNonzero2 α ξ) x = -ξ * x ^ α * reducedSolNonzero2 α ξ x :=
  (hasDerivAt_reducedSolNonzero2 hα ξ hx).deriv

/-- For $\alpha \neq -1$, $\psi_1(x) = \exp\bigl(\frac{\xi x^{1+\alpha}}{1+\alpha}\bigr)$ solves
the reduced fiber ODE `\eqref{equazione}` on $(0, \infty)$ (`Quantum_confinement.tex:448`). -/
theorem isReducedODESolution_reducedSolNonzero1 {α : ℝ} (hα : α ≠ -1) (ξ : ℝ) :
    IsReducedODESolution α ξ (reducedSolNonzero1 α ξ) := by
  rw [isReducedODESolution_def]
  have hderiv_eq : ∀ x > 0,
      deriv (reducedSolNonzero1 α ξ) =ᶠ[nhds x]
        fun y ↦ (ξ * y ^ α) * reducedSolNonzero1 α ξ y := by
    intro x hx
    filter_upwards [lt_mem_nhds hx] with y hy
    exact deriv_reducedSolNonzero1 hα ξ hy
  refine ⟨fun x hx ↦ (hasDerivAt_reducedSolNonzero1 hα ξ hx).differentiableAt, ?_, ?_⟩
  · intro x hx
    have hd1 : DifferentiableAt ℝ (fun y : ℝ ↦ ξ * y ^ α) x :=
      (differentiableAt_const ξ).mul (Real.differentiableAt_rpow_const_of_ne α hx.ne')
    have hd2 : DifferentiableAt ℝ (reducedSolNonzero1 α ξ) x :=
      (hasDerivAt_reducedSolNonzero1 hα ξ hx).differentiableAt
    exact (hd1.mul hd2).congr_of_eventuallyEq (hderiv_eq x hx)
  · intro x hx
    have hd_factor : HasDerivAt (fun y : ℝ ↦ ξ * y ^ α) (ξ * (α * x ^ (α - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul ξ
    have hd2 := hd_factor.mul (hasDerivAt_reducedSolNonzero1 hα ξ hx)
    have hdd :
        deriv (deriv (reducedSolNonzero1 α ξ)) x =
          ξ * (α * x ^ (α - 1)) * reducedSolNonzero1 α ξ x +
            ξ * x ^ α * (ξ * x ^ α * reducedSolNonzero1 α ξ x) := by
      rw [Filter.EventuallyEq.deriv_eq (hderiv_eq x hx)]
      exact hd2.deriv
    have hrpow1 : x ^ (α - 1) = x ^ α * x⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one]
    have hrpow2 : x ^ (2 * α) = x ^ α * x ^ α := by
      rw [← Real.rpow_add hx, two_mul]
    rw [grushinReducedDiffExpr_def, hdd, deriv_reducedSolNonzero1 hα ξ hx, hrpow1, hrpow2]
    have hx_ne : x ≠ 0 := hx.ne'
    field_simp [hx_ne]
    ring

/-- For $\alpha \neq -1$, $\psi_2(x) = \exp\bigl(-\frac{\xi x^{1+\alpha}}{1+\alpha}\bigr)$ solves
the reduced fiber ODE `\eqref{equazione}` on $(0, \infty)$ (`Quantum_confinement.tex:448`). -/
theorem isReducedODESolution_reducedSolNonzero2 {α : ℝ} (hα : α ≠ -1) (ξ : ℝ) :
    IsReducedODESolution α ξ (reducedSolNonzero2 α ξ) := by
  rw [reducedSolNonzero2_eq_neg_freq, ← isReducedODESolution_neg_freq_iff]
  exact isReducedODESolution_reducedSolNonzero1 hα (-ξ)

/-- For $\alpha \neq -1$ and $x > 0$, the Wronskian of
$\psi_1(x) = \exp\bigl(\frac{\xi x^{1+\alpha}}{1+\alpha}\bigr)$ and
$\psi_2(x) = \exp\bigl(-\frac{\xi x^{1+\alpha}}{1+\alpha}\bigr)$ is
$W(\psi_1, \psi_2)(x) = -2\xi x^\alpha$ (`Quantum_confinement.tex:448`). -/
theorem wronskian_reducedSolNonzero {α : ℝ} (hα : α ≠ -1) (ξ : ℝ) {x : ℝ} (hx : 0 < x) :
    wronskian (reducedSolNonzero1 α ξ) (reducedSolNonzero2 α ξ) x = -2 * ξ * x ^ α := by
  rw [wronskian_apply, deriv_reducedSolNonzero1 hα ξ hx, deriv_reducedSolNonzero2 hα ξ hx]
  calc
    reducedSolNonzero1 α ξ x * (-ξ * x ^ α * reducedSolNonzero2 α ξ x) -
        ξ * x ^ α * reducedSolNonzero1 α ξ x * reducedSolNonzero2 α ξ x
      = -2 * ξ * x ^ α * (reducedSolNonzero1 α ξ x * reducedSolNonzero2 α ξ x) := by ring
    _ = -2 * ξ * x ^ α * 1 := by rw [reducedSolNonzero1_mul_reducedSolNonzero2]
    _ = -2 * ξ * x ^ α := by ring

/-- For $\alpha \neq -1$, $\xi \neq 0$, and $x > 0$, the Wronskian of `reducedSolNonzero1 α ξ` and
`reducedSolNonzero2 α ξ` is non-zero (`Quantum_confinement.tex:448`). -/
theorem wronskian_reducedSolNonzero_ne_zero {α ξ x : ℝ} (hα : α ≠ -1) (hξ : ξ ≠ 0)
    (hx : 0 < x) :
    wronskian (reducedSolNonzero1 α ξ) (reducedSolNonzero2 α ξ) x ≠ 0 := by
  rw [wronskian_reducedSolNonzero hα ξ hx]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hξ) (Real.rpow_pos_of_pos hx α).ne'

/-! ### Regime 4: Nonzero Fourier Mode and Critical Parameter ($\xi \neq 0, \alpha = -1$) -/

/-- First fundamental solution $\psi_1(x) = x^\xi$ of the reduced fiber ODE `\eqref{equazione}` for
$\alpha = -1$ and $\xi \neq 0$ (`Quantum_confinement.tex:450`). -/
noncomputable def reducedSolCrit1 (ξ : ℝ) : ℝ → ℝ :=
  fun x ↦ x ^ ξ

theorem reducedSolCrit1_def (ξ : ℝ) : reducedSolCrit1 ξ = fun x ↦ x ^ ξ := by rfl

@[simp]
theorem reducedSolCrit1_apply (ξ x : ℝ) : reducedSolCrit1 ξ x = x ^ ξ := by rfl

/-- Second fundamental solution $\psi_2(x) = x^{-\xi}$ of the reduced fiber ODE `\eqref{equazione}`
for $\alpha = -1$ and $\xi \neq 0$ (`Quantum_confinement.tex:450`). -/
noncomputable def reducedSolCrit2 (ξ : ℝ) : ℝ → ℝ :=
  fun x ↦ x ^ (-ξ)

theorem reducedSolCrit2_def (ξ : ℝ) : reducedSolCrit2 ξ = fun x ↦ x ^ (-ξ) := by rfl

@[simp]
theorem reducedSolCrit2_apply (ξ x : ℝ) : reducedSolCrit2 ξ x = x ^ (-ξ) := by rfl

theorem reducedSolCrit2_eq_neg_freq (ξ : ℝ) :
    reducedSolCrit2 ξ = reducedSolCrit1 (-ξ) := by rfl

theorem hasDerivAt_reducedSolCrit1 (ξ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (reducedSolCrit1 ξ) (ξ * x ^ (ξ - 1)) x :=
  Real.hasDerivAt_rpow_const (Or.inl hx.ne')

theorem deriv_reducedSolCrit1 (ξ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (reducedSolCrit1 ξ) x = ξ * x ^ (ξ - 1) :=
  (hasDerivAt_reducedSolCrit1 ξ hx).deriv

theorem hasDerivAt_reducedSolCrit2 (ξ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (reducedSolCrit2 ξ) (-ξ * x ^ (-ξ - 1)) x :=
  hasDerivAt_reducedSolCrit1 (-ξ) hx

theorem deriv_reducedSolCrit2 (ξ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (reducedSolCrit2 ξ) x = -ξ * x ^ (-ξ - 1) :=
  (hasDerivAt_reducedSolCrit2 ξ hx).deriv

/-- For every $\xi \in \mathbb{R}$, $\psi_1(x) = x^\xi$ solves the reduced fiber ODE
`\eqref{equazione}` for $\alpha = -1$ on $(0, \infty)$ (`Quantum_confinement.tex:450`). -/
theorem isReducedODESolution_reducedSolCrit1 (ξ : ℝ) :
    IsReducedODESolution (-1) ξ (reducedSolCrit1 ξ) := by
  rw [isReducedODESolution_def]
  have hderiv_eq : ∀ x > 0,
      deriv (reducedSolCrit1 ξ) =ᶠ[nhds x] fun y ↦ ξ * y ^ (ξ - 1) := by
    intro x hx
    filter_upwards [lt_mem_nhds hx] with y hy
    exact deriv_reducedSolCrit1 ξ hy
  refine ⟨fun x hx ↦ (hasDerivAt_reducedSolCrit1 ξ hx).differentiableAt, ?_, ?_⟩
  · intro x hx
    have hd : DifferentiableAt ℝ (fun y : ℝ ↦ ξ * y ^ (ξ - 1)) x :=
      (differentiableAt_const ξ).mul (Real.differentiableAt_rpow_const_of_ne (ξ - 1) hx.ne')
    exact hd.congr_of_eventuallyEq (hderiv_eq x hx)
  · intro x hx
    have hd2 : HasDerivAt (fun y : ℝ ↦ ξ * y ^ (ξ - 1)) (ξ * ((ξ - 1) * x ^ (ξ - 1 - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul ξ
    have hdd : deriv (deriv (reducedSolCrit1 ξ)) x = ξ * ((ξ - 1) * x ^ (ξ - 1 - 1)) := by
      rw [Filter.EventuallyEq.deriv_eq (hderiv_eq x hx)]
      exact hd2.deriv
    have hrpow1 : x ^ (ξ - 1) = x ^ ξ * x⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one]
    have hrpow2 : x ^ (ξ - 1 - 1) = x ^ ξ * (x ^ 2)⁻¹ := by
      have hsub : ξ - 1 - 1 = ξ + (-2 : ℝ) := by ring
      rw [hsub, Real.rpow_add hx, Real.rpow_neg hx.le]
      norm_num
    have hrpow3 : x ^ (2 * (-1 : ℝ)) = (x ^ 2)⁻¹ := by
      have hmul : (2 : ℝ) * (-1 : ℝ) = -2 := by ring
      rw [hmul, Real.rpow_neg hx.le]
      norm_num
    rw [grushinReducedDiffExpr_def, hdd, deriv_reducedSolCrit1 ξ hx, reducedSolCrit1_apply,
      hrpow1, hrpow2, hrpow3]
    have hx_ne : x ≠ 0 := hx.ne'
    field_simp [hx_ne]
    ring

/-- For every $\xi \in \mathbb{R}$, $\psi_2(x) = x^{-\xi}$ solves the reduced fiber ODE
`\eqref{equazione}` for $\alpha = -1$ on $(0, \infty)$ (`Quantum_confinement.tex:450`). -/
theorem isReducedODESolution_reducedSolCrit2 (ξ : ℝ) :
    IsReducedODESolution (-1) ξ (reducedSolCrit2 ξ) := by
  rw [reducedSolCrit2_eq_neg_freq, ← isReducedODESolution_neg_freq_iff]
  exact isReducedODESolution_reducedSolCrit1 (-ξ)

/-- For $x > 0$, the Wronskian of $\psi_1(x) = x^\xi$ and $\psi_2(x) = x^{-\xi}$ is
$W(\psi_1, \psi_2)(x) = -2\xi x^{-1}$ (`Quantum_confinement.tex:450`). -/
theorem wronskian_reducedSolCrit (ξ : ℝ) {x : ℝ} (hx : 0 < x) :
    wronskian (reducedSolCrit1 ξ) (reducedSolCrit2 ξ) x = -2 * ξ * x⁻¹ := by
  rw [wronskian_apply, deriv_reducedSolCrit1 ξ hx, deriv_reducedSolCrit2 ξ hx,
    reducedSolCrit1_apply, reducedSolCrit2_apply]
  have hr1 : x ^ (ξ - 1) = x ^ ξ * x⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one]
  have hr2 : x ^ (-ξ - 1) = x ^ (-ξ) * x⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one]
  have hmul : x ^ ξ * x ^ (-ξ) = 1 := by
    rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
  rw [hr1, hr2]
  calc
    x ^ ξ * (-ξ * (x ^ (-ξ) * x⁻¹)) - ξ * (x ^ ξ * x⁻¹) * x ^ (-ξ)
      = -2 * ξ * x⁻¹ * (x ^ ξ * x ^ (-ξ)) := by ring
    _ = -2 * ξ * x⁻¹ * 1 := by rw [hmul]
    _ = -2 * ξ * x⁻¹ := by ring

/-- For $\xi \neq 0$ and $x > 0$, the Wronskian of $\psi_1(x) = x^\xi$ and $\psi_2(x) = x^{-\xi}$
is non-zero (`Quantum_confinement.tex:450`). -/
theorem wronskian_reducedSolCrit_ne_zero {ξ x : ℝ} (hξ : ξ ≠ 0) (hx : 0 < x) :
    wronskian (reducedSolCrit1 ξ) (reducedSolCrit2 ξ) x ≠ 0 := by
  rw [wronskian_reducedSolCrit ξ hx]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hξ) (inv_ne_zero hx.ne')

/-! ### Unified Fundamental Solutions for All $(\alpha, \xi) \in \mathbb{R}^2$ -/

/-- First unified fundamental solution $\psi_1(\alpha, \xi)$ of the reduced fiber ODE
`\eqref{equazione}` across all parameter regimes $(\alpha, \xi) \in \mathbb{R}^2$
(`Quantum_confinement.tex:443-450`). -/
noncomputable def grushinReducedSol1 (α ξ : ℝ) : ℝ → ℝ := by
  classical
  exact
    if ξ = 0 then
      if α = -1 then reducedSolZeroCrit1 else reducedSolZero1
    else
      if α = -1 then reducedSolCrit1 ξ else reducedSolNonzero1 α ξ

/-- Second unified fundamental solution $\psi_2(\alpha, \xi)$ of the reduced fiber ODE
`\eqref{equazione}` across all parameter regimes $(\alpha, \xi) \in \mathbb{R}^2$
(`Quantum_confinement.tex:443-450`). -/
noncomputable def grushinReducedSol2 (α ξ : ℝ) : ℝ → ℝ := by
  classical
  exact
    if ξ = 0 then
      if α = -1 then reducedSolZeroCrit2 else reducedSolZero2 α
    else
      if α = -1 then reducedSolCrit2 ξ else reducedSolNonzero2 α ξ

@[simp]
theorem grushinReducedSol1_zero_freq (α : ℝ) :
    grushinReducedSol1 α 0 = reducedSolZero1 := by
  classical
  unfold grushinReducedSol1
  simp only [↓reduceIte]
  split_ifs <;> rfl

@[simp]
theorem grushinReducedSol2_zero_of_ne_neg_one {α : ℝ} (hα : α ≠ -1) :
    grushinReducedSol2 α 0 = reducedSolZero2 α := by
  classical
  unfold grushinReducedSol2
  simp [hα]

@[simp]
theorem grushinReducedSol2_zero_neg_one :
    grushinReducedSol2 (-1) 0 = reducedSolZeroCrit2 := by
  classical
  unfold grushinReducedSol2
  simp

@[simp]
theorem grushinReducedSol1_nonzero_of_ne_neg_one {α ξ : ℝ} (hα : α ≠ -1) (hξ : ξ ≠ 0) :
    grushinReducedSol1 α ξ = reducedSolNonzero1 α ξ := by
  classical
  unfold grushinReducedSol1
  simp [hα, hξ]

@[simp]
theorem grushinReducedSol2_nonzero_of_ne_neg_one {α ξ : ℝ} (hα : α ≠ -1) (hξ : ξ ≠ 0) :
    grushinReducedSol2 α ξ = reducedSolNonzero2 α ξ := by
  classical
  unfold grushinReducedSol2
  simp [hα, hξ]

@[simp]
theorem grushinReducedSol1_nonzero_neg_one {ξ : ℝ} (hξ : ξ ≠ 0) :
    grushinReducedSol1 (-1) ξ = reducedSolCrit1 ξ := by
  classical
  unfold grushinReducedSol1
  simp [hξ]

@[simp]
theorem grushinReducedSol2_nonzero_neg_one {ξ : ℝ} (hξ : ξ ≠ 0) :
    grushinReducedSol2 (-1) ξ = reducedSolCrit2 ξ := by
  classical
  unfold grushinReducedSol2
  simp [hξ]

/-- First unified fundamental solution $\phi_1(\alpha, \xi) = x^{-\alpha/2}\psi_1(\alpha, \xi)$ of
the Sturm–Liouville fiber ODE across all parameter regimes $(\alpha, \xi) \in \mathbb{R}^2$
(`Quantum_confinement.tex:433-450`). -/
noncomputable def grushinFiberSol1 (α ξ : ℝ) : ℝ → ℝ :=
  grushinGaugeMap α (grushinReducedSol1 α ξ)

theorem grushinFiberSol1_def (α ξ : ℝ) :
    grushinFiberSol1 α ξ = grushinGaugeMap α (grushinReducedSol1 α ξ) := by rfl

@[simp]
theorem grushinFiberSol1_apply (α ξ x : ℝ) :
    grushinFiberSol1 α ξ x = x ^ (-α / 2) * grushinReducedSol1 α ξ x := by
  rw [grushinFiberSol1_def, grushinGaugeMap_apply]

/-- Second unified fundamental solution $\phi_2(\alpha, \xi) = x^{-\alpha/2}\psi_2(\alpha, \xi)$ of
the Sturm–Liouville fiber ODE across all parameter regimes $(\alpha, \xi) \in \mathbb{R}^2$
(`Quantum_confinement.tex:433-450`). -/
noncomputable def grushinFiberSol2 (α ξ : ℝ) : ℝ → ℝ :=
  grushinGaugeMap α (grushinReducedSol2 α ξ)

theorem grushinFiberSol2_def (α ξ : ℝ) :
    grushinFiberSol2 α ξ = grushinGaugeMap α (grushinReducedSol2 α ξ) := by rfl

@[simp]
theorem grushinFiberSol2_apply (α ξ x : ℝ) :
    grushinFiberSol2 α ξ x = x ^ (-α / 2) * grushinReducedSol2 α ξ x := by
  rw [grushinFiberSol2_def, grushinGaugeMap_apply]

/-- For all $(\alpha, \xi) \in \mathbb{R}^2$, `grushinReducedSol1 α ξ` is a classical $C^2$
solution of the reduced fiber ODE `\eqref{equazione}` on $(0, \infty)$
(`Quantum_confinement.tex:443-450`). -/
theorem isReducedODESolution_grushinReducedSol1 (α ξ : ℝ) :
    IsReducedODESolution α ξ (grushinReducedSol1 α ξ) := by
  by_cases hξ : ξ = 0
  · subst hξ
    rw [grushinReducedSol1_zero_freq]
    exact isReducedODESolution_reducedSolZero1 α
  · by_cases hα : α = -1
    · subst hα
      rw [grushinReducedSol1_nonzero_neg_one hξ]
      exact isReducedODESolution_reducedSolCrit1 ξ
    · rw [grushinReducedSol1_nonzero_of_ne_neg_one hα hξ]
      exact isReducedODESolution_reducedSolNonzero1 hα ξ

/-- For all $(\alpha, \xi) \in \mathbb{R}^2$, `grushinReducedSol2 α ξ` is a classical $C^2$
solution of the reduced fiber ODE `\eqref{equazione}` on $(0, \infty)$
(`Quantum_confinement.tex:443-450`). -/
theorem isReducedODESolution_grushinReducedSol2 (α ξ : ℝ) :
    IsReducedODESolution α ξ (grushinReducedSol2 α ξ) := by
  by_cases hξ : ξ = 0
  · subst hξ
    by_cases hα : α = -1
    · subst hα
      rw [grushinReducedSol2_zero_neg_one]
      exact isReducedODESolution_reducedSolZeroCrit2
    · rw [grushinReducedSol2_zero_of_ne_neg_one hα]
      exact isReducedODESolution_reducedSolZero2 α
  · by_cases hα : α = -1
    · subst hα
      rw [grushinReducedSol2_nonzero_neg_one hξ]
      exact isReducedODESolution_reducedSolCrit2 ξ
    · rw [grushinReducedSol2_nonzero_of_ne_neg_one hα hξ]
      exact isReducedODESolution_reducedSolNonzero2 hα ξ

/-- For all $(\alpha, \xi) \in \mathbb{R}^2$, `grushinFiberSol1 α ξ` is a classical $C^2$ solution
of the Sturm–Liouville fiber ODE on $(0, \infty)$ (`Quantum_confinement.tex:433-450`). -/
theorem isFiberODESolution_grushinFiberSol1 (α ξ : ℝ) :
    IsFiberODESolution α ξ (grushinFiberSol1 α ξ) :=
  (isFiberODESolution_grushinGaugeMap_iff α ξ (grushinReducedSol1 α ξ)).mpr
    (isReducedODESolution_grushinReducedSol1 α ξ)

/-- For all $(\alpha, \xi) \in \mathbb{R}^2$, `grushinFiberSol2 α ξ` is a classical $C^2$ solution
of the Sturm–Liouville fiber ODE on $(0, \infty)$ (`Quantum_confinement.tex:433-450`). -/
theorem isFiberODESolution_grushinFiberSol2 (α ξ : ℝ) :
    IsFiberODESolution α ξ (grushinFiberSol2 α ξ) :=
  (isFiberODESolution_grushinGaugeMap_iff α ξ (grushinReducedSol2 α ξ)).mpr
    (isReducedODESolution_grushinReducedSol2 α ξ)

/-- For all $(\alpha, \xi) \in \mathbb{R}^2$ and $x > 0$, the Wronskian of the fundamental
reduced solutions `grushinReducedSol1 α ξ` and `grushinReducedSol2 α ξ` is non-zero
(`Quantum_confinement.tex:443-450`). -/
theorem wronskian_grushinReducedSol_ne_zero (α ξ : ℝ) {x : ℝ} (hx : 0 < x) :
    wronskian (grushinReducedSol1 α ξ) (grushinReducedSol2 α ξ) x ≠ 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    by_cases hα : α = -1
    · subst hα
      rw [grushinReducedSol1_zero_freq, grushinReducedSol2_zero_neg_one]
      exact wronskian_reducedSolZeroCrit_ne_zero hx
    · rw [grushinReducedSol1_zero_freq, grushinReducedSol2_zero_of_ne_neg_one hα]
      exact wronskian_reducedSolZero_ne_zero hα hx
  · by_cases hα : α = -1
    · subst hα
      rw [grushinReducedSol1_nonzero_neg_one hξ, grushinReducedSol2_nonzero_neg_one hξ]
      exact wronskian_reducedSolCrit_ne_zero hξ hx
    · rw [grushinReducedSol1_nonzero_of_ne_neg_one hα hξ,
        grushinReducedSol2_nonzero_of_ne_neg_one hα hξ]
      exact wronskian_reducedSolNonzero_ne_zero hα hξ hx

/-- For all $(\alpha, \xi) \in \mathbb{R}^2$ and $x > 0$, the Wronskian of the fundamental
Sturm–Liouville fiber solutions `grushinFiberSol1 α ξ` and `grushinFiberSol2 α ξ` scales by
$x^{-\alpha}$ relative to the reduced Wronskian. -/
theorem wronskian_grushinFiberSol (α ξ : ℝ) {x : ℝ} (hx : 0 < x) :
    wronskian (grushinFiberSol1 α ξ) (grushinFiberSol2 α ξ) x =
      x ^ (-α) * wronskian (grushinReducedSol1 α ξ) (grushinReducedSol2 α ξ) x := by
  have h1 := ((isReducedODESolution_def α ξ (grushinReducedSol1 α ξ)).mp
    (isReducedODESolution_grushinReducedSol1 α ξ)).1 x hx
  have h2 := ((isReducedODESolution_def α ξ (grushinReducedSol2 α ξ)).mp
    (isReducedODESolution_grushinReducedSol2 α ξ)).1 x hx
  exact wronskian_grushinGaugeMap α hx h1 h2

/-- For all $(\alpha, \xi) \in \mathbb{R}^2$ and $x > 0$, the Wronskian of the fundamental
Sturm–Liouville fiber solutions `grushinFiberSol1 α ξ` and `grushinFiberSol2 α ξ` is non-zero
(`Quantum_confinement.tex:433-450`). -/
theorem wronskian_grushinFiberSol_ne_zero (α ξ : ℝ) {x : ℝ} (hx : 0 < x) :
    wronskian (grushinFiberSol1 α ξ) (grushinFiberSol2 α ξ) x ≠ 0 := by
  rw [wronskian_grushinFiberSol α ξ hx]
  exact mul_ne_zero (Real.rpow_pos_of_pos hx (-α)).ne'
    (wronskian_grushinReducedSol_ne_zero α ξ hx)

end Papers.arxiv_2101_04412
