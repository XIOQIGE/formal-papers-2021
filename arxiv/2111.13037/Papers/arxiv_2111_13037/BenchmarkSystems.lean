module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonghyeon Lee, Edward De Brouwer,
   Boumediene Hamzi, Houman Owhadi, "Learning dynamical systems from data: A simple
   cross-validation perspective, part III: Irregularly-Sampled Time Series", arXiv:2111.13037
   (v2), https://arxiv.org/abs/2111.13037, DOI: https://doi.org/10.1016/j.physd.2023.133853.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark Dynamical Systems: Hénon Map, Van der Pol Oscillator, and Lorenz System

This module formalizes the three benchmark dynamical systems studied in Section 3 of
Lee, De Brouwer, Hamzi, and Owhadi (`arXiv:2111.13037v2`, `submitted2.tex`) under standard Lean
axioms, including exact Fréchet derivative (`HasFDerivAt`) proofs verifying each Jacobian matrix:

1. **Hénon map** (`submitted2.tex`, Section 3.1): $(x, y) \mapsto (1 - a x^2 + y, b x)$ with
   $(a, b) = (1.4, 0.3)$, exact Fréchet derivative and Jacobian matrix, constant determinant $-b$,
   explicit global inverse for $b \ne 0$, and fixed-point classification.
2. **Van der Pol oscillator** (`submitted2.tex`, Section 3.2):
   $\dot{x} = \epsilon^{-1}(y - \frac{27}{4} x^2 (x + 1))$, $\dot{y} = -\frac{1}{2} - x$ with
   $\epsilon = 0.01$, unique equilibrium $(-\frac{1}{2}, \frac{27}{32})$, exact Fréchet
   derivative and Jacobian matrix, and Jacobian trace and determinant.
3. **Lorenz system** (`submitted2.tex`, Section 3.3):
   $\dot{x} = \sigma(y - x)$, $\dot{y} = x(\rho - z) - y$, $\dot{z} = x y - \beta z$ with
   $(\sigma, \rho, \beta) = (10, 28, \frac{8}{3})$, $\mathbb{Z}_2$-equivariance, exact Fréchet
   derivative and Jacobian matrix, constant divergence $-(\sigma + 1 + \beta) = -\frac{41}{3}$,
   and equilibrium classification.
-/

namespace Papers.arxiv_2111_13037

open scoped Matrix

public noncomputable section

/-! ### Benchmark dynamical system 1: Hénon map -/

/-- Standard Hénon parameter $a = 1.4 = \frac{7}{5}$. -/
def henonA : ℝ := 1.4

/-- Standard Hénon parameter $b = 0.3 = \frac{3}{10}$. -/
def henonB : ℝ := 0.3

/-- The two-dimensional Hénon map $(x, y) \mapsto (1 - a x^2 + y, b x)$. -/
def henonMap (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 - a * p.1 ^ 2 + p.2, b * p.1)

/-- Definitional unfolding of `henonMap`. -/
theorem henonMap_def (a b : ℝ) (p : ℝ × ℝ) :
    henonMap a b p = (1 - a * p.1 ^ 2 + p.2, b * p.1) := by rfl

@[simp, grind =]
theorem henonMap_fst (a b : ℝ) (p : ℝ × ℝ) :
    (henonMap a b p).1 = 1 - a * p.1 ^ 2 + p.2 := by rfl

@[simp, grind =]
theorem henonMap_snd (a b : ℝ) (p : ℝ × ℝ) :
    (henonMap a b p).2 = b * p.1 := by rfl

/-- Jacobian matrix $\begin{pmatrix} -2 a x & 1 \\ b & 0 \end{pmatrix}$ of the Hénon map at
$(x, y)$. -/
def henonJacobianMatrix (a b x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-2 * a * x, 1], ![b, 0]]

/-- Continuous linear map representing the Fréchet derivative of the Hénon map at $(x, y)$:
$(dx, dy) \mapsto (-2 a x \, dx + dy, b \, dx)$. -/
def henonFDeriv (a b x : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((-2 * a * x) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (b • ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Evaluation formula for `henonFDeriv`. -/
@[simp, grind =]
theorem henonFDeriv_apply (a b x : ℝ) (v : ℝ × ℝ) :
    henonFDeriv a b x v = (-2 * a * x * v.1 + v.2, b * v.1) := by
  simp [henonFDeriv]

/-- The linear map `henonFDeriv a b x` is represented in the standard basis of $\mathbb{R}^2$ by
`henonJacobianMatrix a b x`. -/
theorem henonFDeriv_eq_mulVec (a b x : ℝ) (v : ℝ × ℝ) :
    ![(henonFDeriv a b x v).1, (henonFDeriv a b x v).2] =
      henonJacobianMatrix a b x *ᵥ ![v.1, v.2] := by
  funext i
  fin_cases i <;>
    simp [henonJacobianMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The Hénon map has exact Fréchet derivative `henonFDeriv a b p.1` at every point
$p \in \mathbb{R}^2$. -/
theorem hasFDerivAt_henonMap (a b : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (henonMap a b) (henonFDeriv a b p.1) p := by
  have hx : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hy : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - a * q.1 ^ 2 + q.2) _ p :=
    ((hasFDerivAt_const (1 : ℝ) p).sub ((hx.pow 2).const_mul a)).add hy
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ b * q.1) _ p := hx.const_mul b
  have h : HasFDerivAt (henonMap a b) _ p := h1.prodMk h2
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_)
  · simp [henonFDeriv]
    ring
  · simp [henonFDeriv]

/-- The Fréchet derivative `fderiv ℝ (henonMap a b) p` equals `henonFDeriv a b p.1`. -/
theorem fderiv_henonMap (a b : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (henonMap a b) p = henonFDeriv a b p.1 :=
  (hasFDerivAt_henonMap a b p).fderiv

/-- The Jacobian determinant of the Hénon map is the constant $-b$ at every point $(x, y)$. -/
@[simp, grind =]
theorem det_henonJacobianMatrix (a b x : ℝ) :
    (henonJacobianMatrix a b x).det = -b := by
  simp [henonJacobianMatrix, Matrix.det_fin_two]

/-- For the benchmark Hénon parameters $(a, b) = (1.4, 0.3)$, the Jacobian determinant has constant
magnitude $|\det J| = \frac{3}{10} < 1$, confirming uniform area contraction. -/
theorem abs_det_henonJacobianMatrix_paper (x : ℝ) :
    |(henonJacobianMatrix henonA henonB x).det| = 3 / 10 ∧
      |(henonJacobianMatrix henonA henonB x).det| < 1 := by
  rw [det_henonJacobianMatrix]
  dsimp [henonB]
  constructor <;> norm_num

/-- Explicit inverse map $(u, v) \mapsto (v / b, u - 1 + a (v / b)^2)$ of the Hénon map when
$b \ne 0$. -/
def henonInverse (a b : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.2 / b, q.1 - 1 + a * (q.2 / b) ^ 2)

/-- Definitional unfolding of `henonInverse`. -/
theorem henonInverse_def (a b : ℝ) (q : ℝ × ℝ) :
    henonInverse a b q = (q.2 / b, q.1 - 1 + a * (q.2 / b) ^ 2) := by rfl

/-- `henonInverse` is a left inverse of `henonMap` whenever $b \ne 0$. -/
@[simp, grind =]
theorem henonInverse_henonMap (a b : ℝ) (hb : b ≠ 0) (p : ℝ × ℝ) :
    henonInverse a b (henonMap a b p) = p := by
  ext
  · dsimp [henonInverse, henonMap]
    exact mul_div_cancel_left₀ p.1 hb
  · dsimp [henonInverse, henonMap]
    rw [mul_div_cancel_left₀ p.1 hb]
    ring

/-- `henonInverse` is a right inverse of `henonMap` whenever $b \ne 0$. -/
@[simp, grind =]
theorem henonMap_henonInverse (a b : ℝ) (hb : b ≠ 0) (q : ℝ × ℝ) :
    henonMap a b (henonInverse a b q) = q := by
  ext
  · dsimp [henonInverse, henonMap]
    ring
  · dsimp [henonInverse, henonMap]
    exact mul_div_cancel₀ q.2 hb

/-- The Hénon map as a global bijection on $\mathbb{R}^2$ whenever $b \ne 0$. -/
def henonEquiv (a b : ℝ) (hb : b ≠ 0) : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun := henonMap a b
  invFun := henonInverse a b
  left_inv := henonInverse_henonMap a b hb
  right_inv := henonMap_henonInverse a b hb

@[simp, grind =]
theorem henonEquiv_apply (a b : ℝ) (hb : b ≠ 0) (p : ℝ × ℝ) :
    henonEquiv a b hb p = henonMap a b p := by rfl

@[simp, grind =]
theorem henonEquiv_symm_apply (a b : ℝ) (hb : b ≠ 0) (q : ℝ × ℝ) :
    (henonEquiv a b hb).symm q = henonInverse a b q := by rfl

/-- Characterization of the fixed points of the Hénon map: $(x, y)$ is fixed if and only if
$y = b x$ and $a x^2 + (1 - b) x - 1 = 0$. -/
theorem henonMap_eq_self_iff (a b : ℝ) (p : ℝ × ℝ) :
    henonMap a b p = p ↔ p.2 = b * p.1 ∧ a * p.1 ^ 2 + (1 - b) * p.1 - 1 = 0 := by
  rw [Prod.ext_iff]
  dsimp [henonMap]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2.symm, ?_⟩
    linarith
  · rintro ⟨h2, h1⟩
    refine ⟨?_, h2.symm⟩
    linarith

/-- For the benchmark parameters $(a, b) = (1.4, 0.3)$, the Hénon map admits two distinct real
fixed points. -/
theorem exists_two_fixedPts_henonMap_paper :
    ∃ pPos pNeg : ℝ × ℝ, pPos ≠ pNeg ∧
      henonMap henonA henonB pPos = pPos ∧ henonMap henonA henonB pNeg = pNeg := by
  let r := Real.sqrt (609 / 100)
  let xPos := (-7 / 10 + r) / (14 / 5)
  let xNeg := (-7 / 10 - r) / (14 / 5)
  have hr2 : r ^ 2 = 609 / 100 := Real.sq_sqrt (by norm_num)
  refine ⟨(xPos, henonB * xPos), (xNeg, henonB * xNeg), ?_, ?_, ?_⟩
  · intro hEq
    have hx : xPos = xNeg := congrArg Prod.fst hEq
    have hrpos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
    dsimp [xPos, xNeg] at hx
    linarith
  · rw [henonMap_eq_self_iff]
    refine ⟨rfl, ?_⟩
    have hcalc : (1.4 : ℝ) * ((-7 / 10 + r) / (14 / 5)) ^ 2 +
        (1 - 0.3) * ((-7 / 10 + r) / (14 / 5)) - 1 =
        (5 / 28 : ℝ) * (r ^ 2 - 609 / 100) := by ring
    dsimp [henonA, henonB, xPos]
    rw [hcalc, hr2]
    ring
  · rw [henonMap_eq_self_iff]
    refine ⟨rfl, ?_⟩
    have hcalc : (1.4 : ℝ) * ((-7 / 10 - r) / (14 / 5)) ^ 2 +
        (1 - 0.3) * ((-7 / 10 - r) / (14 / 5)) - 1 =
        (5 / 28 : ℝ) * (r ^ 2 - 609 / 100) := by ring
    dsimp [henonA, henonB, xNeg]
    rw [hcalc, hr2]
    ring

/-! ### Benchmark dynamical system 2: Van der Pol oscillator -/

/-- Singular perturbation parameter $\epsilon = 0.01$ for the benchmark Van der Pol system. -/
def vanDerPolEps : ℝ := 0.01

/-- Cubic nullcline function $f(x, y) = y - \frac{27}{4} x^2 (x + 1)$ of the Van der Pol system. -/
def vanDerPolF (x y : ℝ) : ℝ :=
  y - (27 / 4 : ℝ) * x ^ 2 * (x + 1)

/-- Definitional unfolding of `vanDerPolF`. -/
theorem vanDerPolF_def (x y : ℝ) :
    vanDerPolF x y = y - (27 / 4 : ℝ) * x ^ 2 * (x + 1) := by rfl

/-- Linear recovery function $g(x) = -\frac{1}{2} - x$ of the Van der Pol system. -/
def vanDerPolG (x : ℝ) : ℝ :=
  -(1 / 2 : ℝ) - x

/-- Definitional unfolding of `vanDerPolG`. -/
theorem vanDerPolG_def (x : ℝ) :
    vanDerPolG x = -(1 / 2 : ℝ) - x := by rfl

/-- Planar vector field $(\epsilon^{-1} f(x, y), g(x))$ of the Van der Pol oscillator. -/
def vanDerPolVectorField (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (ε⁻¹ * vanDerPolF p.1 p.2, vanDerPolG p.1)

/-- Definitional unfolding of `vanDerPolVectorField`. -/
theorem vanDerPolVectorField_def (ε : ℝ) (p : ℝ × ℝ) :
    vanDerPolVectorField ε p = (ε⁻¹ * vanDerPolF p.1 p.2, vanDerPolG p.1) := by rfl

/-- The unique equilibrium point $(-\frac{1}{2}, \frac{27}{32})$ of the Van der Pol oscillator. -/
def vanDerPolEquilibrium : ℝ × ℝ :=
  (-1 / 2, 27 / 32)

/-- Definitional unfolding of `vanDerPolEquilibrium`. -/
theorem vanDerPolEquilibrium_def :
    vanDerPolEquilibrium = (-1 / 2, 27 / 32) := by rfl

/-- For any $\epsilon \ne 0$, the Van der Pol vector field vanishes at $p \in \mathbb{R}^2$ if and
only if $p = (-\frac{1}{2}, \frac{27}{32})$. -/
theorem vanDerPolVectorField_eq_zero_iff {ε : ℝ} (hε : ε ≠ 0) (p : ℝ × ℝ) :
    vanDerPolVectorField ε p = (0, 0) ↔ p = vanDerPolEquilibrium := by
  rcases p with ⟨x, y⟩
  rw [Prod.ext_iff, Prod.ext_iff]
  dsimp [vanDerPolVectorField, vanDerPolF, vanDerPolG, vanDerPolEquilibrium]
  have hεinv : ε⁻¹ ≠ 0 := inv_ne_zero hε
  rw [mul_eq_zero, or_iff_right hεinv]
  constructor
  · rintro ⟨hy, hx⟩
    have hx' : x = -1 / 2 := by linarith
    refine ⟨hx', ?_⟩
    rw [hx'] at hy
    linarith
  · rintro ⟨rfl, rfl⟩
    constructor <;> norm_num

/-- Jacobian matrix
$\begin{pmatrix} -\epsilon^{-1} \frac{27}{4} x (3 x + 2) & \epsilon^{-1} \\ -1 & 0 \end{pmatrix}$
of the Van der Pol vector field at $(x, y)$. -/
def vanDerPolJacobianMatrix (ε x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-ε⁻¹ * (27 / 4 : ℝ) * x * (3 * x + 2), ε⁻¹], ![-1, 0]]

/-- Continuous linear map representing the Fréchet derivative of the Van der Pol vector field at
$(x, y)$: $(dx, dy) \mapsto (-\epsilon^{-1} \frac{27}{4} x (3 x + 2) dx + \epsilon^{-1} dy, -dx)$.
-/
def vanDerPolFDeriv (ε x : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((-ε⁻¹ * (27 / 4 : ℝ) * x * (3 * x + 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    ε⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Evaluation formula for `vanDerPolFDeriv`. -/
@[simp, grind =]
theorem vanDerPolFDeriv_apply (ε x : ℝ) (v : ℝ × ℝ) :
    vanDerPolFDeriv ε x v =
      (-ε⁻¹ * (27 / 4 : ℝ) * x * (3 * x + 2) * v.1 + ε⁻¹ * v.2, -v.1) := by
  simp [vanDerPolFDeriv]

/-- The linear map `vanDerPolFDeriv ε x` is represented in the standard basis of $\mathbb{R}^2$ by
`vanDerPolJacobianMatrix ε x`. -/
theorem vanDerPolFDeriv_eq_mulVec (ε x : ℝ) (v : ℝ × ℝ) :
    ![(vanDerPolFDeriv ε x v).1, (vanDerPolFDeriv ε x v).2] =
      vanDerPolJacobianMatrix ε x *ᵥ ![v.1, v.2] := by
  funext i
  fin_cases i <;>
    simp [vanDerPolJacobianMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The Van der Pol vector field has exact Fréchet derivative `vanDerPolFDeriv ε p.1` at every
point $p \in \mathbb{R}^2$. -/
theorem hasFDerivAt_vanDerPolVectorField (ε : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (vanDerPolVectorField ε) (vanDerPolFDeriv ε p.1) p := by
  have hx : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hy : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hpoly : HasFDerivAt (fun q : ℝ × ℝ ↦ (27 / 4 : ℝ) * q.1 ^ 2 * (q.1 + 1)) _ p :=
    ((hx.pow 2).const_mul (27 / 4 : ℝ)).mul (hx.add (hasFDerivAt_const (1 : ℝ) p))
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ ε⁻¹ * vanDerPolF q.1 q.2) _ p :=
    (hy.sub hpoly).const_mul ε⁻¹
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ vanDerPolG q.1) _ p :=
    (hasFDerivAt_const (-(1 / 2 : ℝ)) p).sub hx
  have h : HasFDerivAt (vanDerPolVectorField ε) _ p := h1.prodMk h2
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_)
  · simp [vanDerPolFDeriv]
    ring
  · simp [vanDerPolFDeriv]

/-- The Fréchet derivative `fderiv ℝ (vanDerPolVectorField ε) p` equals
`vanDerPolFDeriv ε p.1`. -/
theorem fderiv_vanDerPolVectorField (ε : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (vanDerPolVectorField ε) p = vanDerPolFDeriv ε p.1 :=
  (hasFDerivAt_vanDerPolVectorField ε p).fderiv

/-- Determinant of the Van der Pol Jacobian matrix is $\epsilon^{-1}$ everywhere. -/
@[simp, grind =]
theorem det_vanDerPolJacobianMatrix (ε x : ℝ) :
    (vanDerPolJacobianMatrix ε x).det = ε⁻¹ := by
  simp [vanDerPolJacobianMatrix, Matrix.det_fin_two]

/-- Trace (divergence) of the Van der Pol Jacobian matrix at the unique equilibrium
$x = -\frac{1}{2}$ equals $\frac{27}{16} \epsilon^{-1}$. -/
@[simp, grind =]
theorem trace_vanDerPolJacobianMatrix_equilibrium (ε : ℝ) :
    Matrix.trace (vanDerPolJacobianMatrix ε vanDerPolEquilibrium.1) = (27 / 16 : ℝ) * ε⁻¹ := by
  simp [vanDerPolJacobianMatrix, vanDerPolEquilibrium, Matrix.trace, Fin.sum_univ_two]
  ring

/-- At the benchmark parameter $\epsilon = 0.01$, the equilibrium Jacobian of the Van der Pol
oscillator has positive trace $\frac{675}{4} = 168.75 > 0$ and positive determinant $100 > 0$,
reflecting the repelling finite equilibrium inside the relaxation-oscillation limit cycle. -/
theorem vanDerPol_equilibrium_jacobian_paper :
    Matrix.trace (vanDerPolJacobianMatrix vanDerPolEps vanDerPolEquilibrium.1) = 675 / 4 ∧
      (vanDerPolJacobianMatrix vanDerPolEps vanDerPolEquilibrium.1).det = 100 := by
  rw [trace_vanDerPolJacobianMatrix_equilibrium, det_vanDerPolJacobianMatrix]
  dsimp [vanDerPolEps]
  constructor <;> norm_num

/-! ### Benchmark dynamical system 3: Lorenz system -/

/-- Standard Lorenz Prandtl number $\sigma = 10$. -/
def lorenzSigma : ℝ := 10

/-- Standard Lorenz Rayleigh parameter $\rho = 28$. -/
def lorenzRho : ℝ := 28

/-- Standard Lorenz geometric parameter $\beta = \frac{8}{3}$. -/
def lorenzBeta : ℝ := 8 / 3

/-- The three-dimensional Lorenz vector field
$(x, y, z) \mapsto (\sigma(y - x), x(\rho - z) - y, x y - \beta z)$. -/
def lorenzVectorField (σ ρ β : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (σ * (p.2.1 - p.1), p.1 * (ρ - p.2.2) - p.2.1, p.1 * p.2.1 - β * p.2.2)

/-- Definitional unfolding of `lorenzVectorField`. -/
theorem lorenzVectorField_def (σ ρ β : ℝ) (p : ℝ × ℝ × ℝ) :
    lorenzVectorField σ ρ β p =
      (σ * (p.2.1 - p.1), p.1 * (ρ - p.2.2) - p.2.1, p.1 * p.2.1 - β * p.2.2) := by rfl

@[simp, grind =]
theorem lorenzVectorField_zero (σ ρ β : ℝ) :
    lorenzVectorField σ ρ β (0, 0, 0) = (0, 0, 0) := by
  simp [lorenzVectorField]

/-- Rotational $\mathbb{Z}_2$-symmetry $(x, y, z) \mapsto (-x, -y, z)$ about the $z$-axis. -/
def lorenzSymmetry (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-p.1, -p.2.1, p.2.2)

/-- Definitional unfolding of `lorenzSymmetry`. -/
theorem lorenzSymmetry_def (p : ℝ × ℝ × ℝ) :
    lorenzSymmetry p = (-p.1, -p.2.1, p.2.2) := by rfl

/-- `lorenzSymmetry` is an involution. -/
@[simp, grind =]
theorem lorenzSymmetry_involutive (p : ℝ × ℝ × ℝ) :
    lorenzSymmetry (lorenzSymmetry p) = p := by
  rcases p with ⟨x, y, z⟩
  simp [lorenzSymmetry]

/-- The Lorenz vector field is equivariant with respect to the $\mathbb{Z}_2$-symmetry
$(x, y, z) \mapsto (-x, -y, z)$. -/
theorem lorenzVectorField_lorenzSymmetry (σ ρ β : ℝ) (p : ℝ × ℝ × ℝ) :
    lorenzVectorField σ ρ β (lorenzSymmetry p) =
      lorenzSymmetry (lorenzVectorField σ ρ β p) := by
  rcases p with ⟨x, y, z⟩
  ext <;> dsimp [lorenzVectorField, lorenzSymmetry] <;> ring

/-- Jacobian matrix
$\begin{pmatrix} -\sigma & \sigma & 0 \\ \rho - z & -1 & -x \\ y & x & -\beta \end{pmatrix}$
of the Lorenz vector field at $p = (x, y, z)$. -/
def lorenzJacobianMatrix (σ ρ β : ℝ) (p : ℝ × ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-σ, σ, 0], ![ρ - p.2.2, -1, -p.1], ![p.2.1, p.1, -β]]

/-- Continuous linear map representing the Fréchet derivative of the Lorenz vector field at
$p = (x, y, z)$. -/
def lorenzFDeriv (σ ρ β : ℝ) (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  let dx := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let dy := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let dz := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  ((-σ) • dx + σ • dy).prod
    (((ρ - p.2.2) • dx + (-1 : ℝ) • dy + (-p.1) • dz).prod
      (p.2.1 • dx + p.1 • dy + (-β) • dz))

/-- Evaluation formula for `lorenzFDeriv`. -/
@[simp, grind =]
theorem lorenzFDeriv_apply (σ ρ β : ℝ) (p v : ℝ × ℝ × ℝ) :
    lorenzFDeriv σ ρ β p v =
      (-σ * v.1 + σ * v.2.1,
        (ρ - p.2.2) * v.1 - v.2.1 - p.1 * v.2.2,
        p.2.1 * v.1 + p.1 * v.2.1 - β * v.2.2) := by
  simp only [lorenzFDeriv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, smul_apply,
    smul_eq_mul]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- The linear map `lorenzFDeriv σ ρ β p` is represented in the standard basis of $\mathbb{R}^3$
by `lorenzJacobianMatrix σ ρ β p`. -/
theorem lorenzFDeriv_eq_mulVec (σ ρ β : ℝ) (p v : ℝ × ℝ × ℝ) :
    ![(lorenzFDeriv σ ρ β p v).1, (lorenzFDeriv σ ρ β p v).2.1, (lorenzFDeriv σ ρ β p v).2.2] =
      lorenzJacobianMatrix σ ρ β p *ᵥ ![v.1, v.2.1, v.2.2] := by
  funext i
  fin_cases i <;>
    simp [lorenzJacobianMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- The Lorenz vector field has exact Fréchet derivative `lorenzFDeriv σ ρ β p` at every point
$p \in \mathbb{R}^3$. -/
theorem hasFDerivAt_lorenzVectorField (σ ρ β : ℝ) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (lorenzVectorField σ ρ β) (lorenzFDeriv σ ρ β p) p := by
  have hx : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_fst
  have hy : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have hz : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ σ * (q.2.1 - q.1)) _ p :=
    (hy.sub hx).const_mul σ
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1 * (ρ - q.2.2) - q.2.1) _ p :=
    (hx.mul ((hasFDerivAt_const ρ p).sub hz)).sub hy
  have h3 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1 * q.2.1 - β * q.2.2) _ p :=
    (hx.mul hy).sub (hz.const_mul β)
  have h : HasFDerivAt (lorenzVectorField σ ρ β) _ p := h1.prodMk (h2.prodMk h3)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp [lorenzFDeriv]
    ring
  · simp [lorenzFDeriv]
    ring
  · simp [lorenzFDeriv]
    ring

/-- The Fréchet derivative `fderiv ℝ (lorenzVectorField σ ρ β) p` equals
`lorenzFDeriv σ ρ β p`. -/
theorem fderiv_lorenzVectorField (σ ρ β : ℝ) (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (lorenzVectorField σ ρ β) p = lorenzFDeriv σ ρ β p :=
  (hasFDerivAt_lorenzVectorField σ ρ β p).fderiv

/-- The trace (phase-space divergence) of the Lorenz Jacobian matrix is the constant
$-(\sigma + 1 + \beta)$ at every point $p \in \mathbb{R}^3$. -/
@[simp, grind =]
theorem trace_lorenzJacobianMatrix (σ ρ β : ℝ) (p : ℝ × ℝ × ℝ) :
    Matrix.trace (lorenzJacobianMatrix σ ρ β p) = -(σ + 1 + β) := by
  simp [lorenzJacobianMatrix, Matrix.trace, Fin.sum_univ_three]
  ring

/-- For the benchmark Lorenz parameters $(\sigma, \rho, \beta) = (10, 28, \frac{8}{3})$, the phase
space divergence is the negative constant $-\frac{41}{3} < 0$ everywhere. -/
theorem trace_lorenzJacobianMatrix_paper (p : ℝ × ℝ × ℝ) :
    Matrix.trace (lorenzJacobianMatrix lorenzSigma lorenzRho lorenzBeta p) = -41 / 3 := by
  rw [trace_lorenzJacobianMatrix]
  dsimp [lorenzSigma, lorenzBeta]
  norm_num

/-- Algebraic characterization of the equilibria of the Lorenz vector field for $\sigma \ne 0$:
$(x, y, z)$ is an equilibrium if and only if $y = x$, $\beta z = x^2$, and
$x(\rho - 1 - z) = 0$. -/
theorem lorenzVectorField_eq_zero_iff {σ ρ β : ℝ} (hσ : σ ≠ 0) (p : ℝ × ℝ × ℝ) :
    lorenzVectorField σ ρ β p = (0, 0, 0) ↔
      p.2.1 = p.1 ∧ β * p.2.2 = p.1 ^ 2 ∧ p.1 * (ρ - 1 - p.2.2) = 0 := by
  rcases p with ⟨x, y, z⟩
  simp only [lorenzVectorField, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hyx : y - x = 0 := (mul_eq_zero.mp h1).resolve_left hσ
    have hy : y = x := sub_eq_zero.mp hyx
    refine ⟨hy, ?_, ?_⟩
    · rw [hy] at h3
      linarith
    · rw [hy] at h2
      linarith
  · rintro ⟨hy, hbz, hxz⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hy, sub_self, mul_zero]
    · rw [hy]
      linarith
    · rw [hy]
      linarith

/-- Positive-branch non-origin Lorenz equilibrium
$C_+ = (\sqrt{\beta(\rho - 1)}, \sqrt{\beta(\rho - 1)}, \rho - 1)$. -/
def lorenzEquilibriumPos (ρ β : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sqrt (β * (ρ - 1)), Real.sqrt (β * (ρ - 1)), ρ - 1)

/-- Negative-branch non-origin Lorenz equilibrium
$C_- = (-\sqrt{\beta(\rho - 1)}, -\sqrt{\beta(\rho - 1)}, \rho - 1)$. -/
def lorenzEquilibriumNeg (ρ β : ℝ) : ℝ × ℝ × ℝ :=
  (-Real.sqrt (β * (ρ - 1)), -Real.sqrt (β * (ρ - 1)), ρ - 1)

/-- The $\mathbb{Z}_2$-symmetry exchanges the two non-origin Lorenz equilibria $C_+$ and $C_-$. -/
@[simp, grind =]
theorem lorenzSymmetry_lorenzEquilibriumPos (ρ β : ℝ) :
    lorenzSymmetry (lorenzEquilibriumPos ρ β) = lorenzEquilibriumNeg ρ β := by rfl

/-- When $0 \le \beta$ and $1 \le \rho$, $C_+$ is an exact equilibrium of the Lorenz system. -/
theorem lorenzVectorField_equilibriumPos (σ ρ β : ℝ) (hβ : 0 ≤ β) (hρ : 1 ≤ ρ) :
    lorenzVectorField σ ρ β (lorenzEquilibriumPos ρ β) = (0, 0, 0) := by
  have hnonneg : 0 ≤ β * (ρ - 1) := mul_nonneg hβ (sub_nonneg.mpr hρ)
  have hsq : Real.sqrt (β * (ρ - 1)) * Real.sqrt (β * (ρ - 1)) = β * (ρ - 1) :=
    Real.mul_self_sqrt hnonneg
  dsimp [lorenzVectorField, lorenzEquilibriumPos]
  ext
  · ring
  · ring
  · linarith

/-- When $0 \le \beta$ and $1 \le \rho$, $C_-$ is an exact equilibrium of the Lorenz system. -/
theorem lorenzVectorField_equilibriumNeg (σ ρ β : ℝ) (hβ : 0 ≤ β) (hρ : 1 ≤ ρ) :
    lorenzVectorField σ ρ β (lorenzEquilibriumNeg ρ β) = (0, 0, 0) := by
  rw [← lorenzSymmetry_lorenzEquilibriumPos, lorenzVectorField_lorenzSymmetry,
    lorenzVectorField_equilibriumPos σ ρ β hβ hρ]
  simp [lorenzSymmetry]

/-- Complete three-equilibrium classification for the Lorenz system when $\sigma \ne 0$,
$\beta > 0$, and $\rho \ge 1$: an equilibrium is either the origin $(0, 0, 0)$ or one of the two
symmetric equilibria $C_+$, $C_-$. -/
theorem lorenzVectorField_eq_zero_classification {σ ρ β : ℝ}
    (hσ : σ ≠ 0) (hβ : 0 < β) (hρ : 1 ≤ ρ) (p : ℝ × ℝ × ℝ) :
    lorenzVectorField σ ρ β p = (0, 0, 0) ↔
      p = (0, 0, 0) ∨ p = lorenzEquilibriumPos ρ β ∨ p = lorenzEquilibriumNeg ρ β := by
  constructor
  · intro hp
    rw [lorenzVectorField_eq_zero_iff hσ] at hp
    rcases p with ⟨x, y, z⟩
    rcases hp with ⟨hy, hbz, hxz⟩
    dsimp at hy hbz hxz
    rcases mul_eq_zero.mp hxz with hx0 | hz
    · left
      have hz0 : z = 0 := by
        rw [hx0, sq, mul_zero] at hbz
        exact (mul_eq_zero.mp hbz).resolve_left (ne_of_gt hβ)
      simp only [Prod.mk.injEq]
      exact ⟨hx0, hy.trans hx0, hz0⟩
    · right
      have hz' : z = ρ - 1 := by linarith
      have hx2 : x ^ 2 = Real.sqrt (β * (ρ - 1)) ^ 2 := by
        rw [Real.sq_sqrt (mul_nonneg (le_of_lt hβ) (sub_nonneg.mpr hρ)), ← hz', hbz]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2 with hxpos | hxneg
      · left
        dsimp [lorenzEquilibriumPos]
        simp only [Prod.mk.injEq]
        exact ⟨hxpos, hy.trans hxpos, hz'⟩
      · right
        dsimp [lorenzEquilibriumNeg]
        simp only [Prod.mk.injEq]
        exact ⟨hxneg, hy.trans hxneg, hz'⟩
  · rintro (rfl | rfl | rfl)
    · exact lorenzVectorField_zero σ ρ β
    · exact lorenzVectorField_equilibriumPos σ ρ β (le_of_lt hβ) hρ
    · exact lorenzVectorField_equilibriumNeg σ ρ β (le_of_lt hβ) hρ

/-- At the benchmark Lorenz parameters $(\sigma, \rho, \beta) = (10, 28, \frac{8}{3})$, the
non-origin equilibrium coordinate $\sqrt{\beta(\rho - 1)}$ simplifies to $\sqrt{72} = 6\sqrt{2}$. -/
theorem lorenzEquilibriumPos_paper_fst :
    (lorenzEquilibriumPos lorenzRho lorenzBeta).1 = 6 * Real.sqrt 2 ∧
      (lorenzEquilibriumPos lorenzRho lorenzBeta).2.2 = 27 := by
  dsimp [lorenzEquilibriumPos, lorenzRho, lorenzBeta]
  refine ⟨?_, by norm_num⟩
  have h72 : (8 / 3 : ℝ) * (28 - 1) = 6 ^ 2 * 2 := by norm_num
  rw [h72, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

end

end Papers.arxiv_2111_13037
