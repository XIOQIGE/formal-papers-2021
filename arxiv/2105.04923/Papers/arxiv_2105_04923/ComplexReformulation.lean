module

/- Source paper attribution (adapted work):
   Adapted from: Lyle Muller, Ján Mináč, Tung T. Nguyen, "An algebraic approach to the Kuramoto
   model", arXiv:2105.04923 (2021-05-11; Phys. Rev. E 104, L022201, Aug. 2021),
   https://arxiv.org/abs/2105.04923, DOI: 10.1103/PhysRevE.104.L022201. Copyright © 2021
   Lyle Muller, Ján Mináč, Tung T. Nguyen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/;
   https://creativecommons.org/licenses/by/4.0/legalcode), provided as-is without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors or publisher is implied.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import PaperLib.Dynamics.Flow.CoupledOscillator.Kuramoto
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.ODE.Caratheodory

/-!
# Complex Reformulation and Matrix-Exponential Solution of the Kuramoto Model

This module formalizes the complex-valued reformulation of the finite-network Kuramoto model, its
algebraic equivalence with a linear matrix differential equation, its exact matrix-exponential
solution, diagonalization for undirected graphs, real/imaginary phase-amplitude decomposition, and
a concrete non-vacuity witness on the complete graph $K_2$.

## Main declarations

- **Real Kuramoto model and rotating frame**:
  `Papers.arxiv_2105_04923.IsRealKuramotoSol`,
  `Papers.arxiv_2105_04923.IsRealKuramotoSolOn`,
  `Papers.arxiv_2105_04923.isRealKuramotoSol_adjMatrix_iff_isKuramotoSolution`,
  `Papers.arxiv_2105_04923.rotatingFrame`,
  `Papers.arxiv_2105_04923.isRealKuramotoSol_rotatingFrame_iff`,
  `Papers.arxiv_2105_04923.isRealKuramotoSolOn_rotatingFrame_iff`.
- **Complex Kuramoto model and matrix-exponential equivalence**:
  `Papers.arxiv_2105_04923.couplingGamma`,
  `Papers.arxiv_2105_04923.IsComplexKuramotoSol`,
  `Papers.arxiv_2105_04923.IsComplexKuramotoSolOn`,
  `Papers.arxiv_2105_04923.euler_interaction_identity`,
  `Papers.arxiv_2105_04923.diag_exp_neg_mul_diag_exp`,
  `Papers.arxiv_2105_04923.diag_exp_mul_diag_exp_neg`,
  `Papers.arxiv_2105_04923.hasDerivAt_exp_I_mul`,
  `Papers.arxiv_2105_04923.eqDiag_of_isComplexKuramotoSolOn`,
  `Papers.arxiv_2105_04923.eqMatrix_of_isComplexKuramotoSolOn`,
  `Papers.arxiv_2105_04923.eqMatrix_of_isComplexKuramotoSol`,
  `Papers.arxiv_2105_04923.eqDiag_of_isComplexKuramotoSol`,
  `Papers.arxiv_2105_04923.isComplexKuramotoSol_iff_hasDerivAt_exp`,
  `Papers.arxiv_2105_04923.isComplexKuramotoSolOn_iff_hasDerivAt_exp`,
  `Papers.arxiv_2105_04923.complexKuramotoState`,
  `Papers.arxiv_2105_04923.complexKuramotoState_zero`,
  `Papers.arxiv_2105_04923.complexKuramotoState_eq_exp_mul`,
  `Papers.arxiv_2105_04923.hasDerivAt_complexKuramotoState`,
  `Papers.arxiv_2105_04923.exp_mulVec_of_isComplexKuramotoSol`,
  `Papers.arxiv_2105_04923.exp_mulVec_of_isComplexKuramotoSolOn`,
  `Papers.arxiv_2105_04923.isComplexKuramotoSol_of_exp_eq`,
  `Papers.arxiv_2105_04923.isComplexKuramotoSolOn_of_exp_eq`,
  `Papers.arxiv_2105_04923.exists_open_ball_isComplexKuramotoSolOn`.
- **Diagonalization and undirected graphs**:
  `Papers.arxiv_2105_04923.complexKuramotoState_eq_of_conj`,
  `Papers.arxiv_2105_04923.undirectedGraph_adjMatrix_diagonalization`.
- **Real/imaginary decomposition and comparison with the real model**:
  `Papers.arxiv_2105_04923.complexExp_re_im_decomp`,
  `Papers.arxiv_2105_04923.norm_complexExp_I_mul`,
  `Papers.arxiv_2105_04923.exp_I_mul_arg_eq_of_complexExp`,
  `Papers.arxiv_2105_04923.arg_complexExp_eq_re`,
  `Papers.arxiv_2105_04923.hasDerivAt_re_im_of_isComplexKuramotoSol`,
  `Papers.arxiv_2105_04923.hasDerivAt_re_im_of_isComplexKuramotoSolOn`.
- **Complete graph $K_2$ witness**:
  `Papers.arxiv_2105_04923.k2RealKuramotoWitness`,
  `Papers.arxiv_2105_04923.isRealKuramotoSol_k2Witness`,
  `Papers.arxiv_2105_04923.isKuramotoSolution_k2Witness`,
  `Papers.arxiv_2105_04923.k2ComplexKuramotoWitness`,
  `Papers.arxiv_2105_04923.complexKuramotoState_k2`,
  `Papers.arxiv_2105_04923.exp_k2ComplexKuramotoWitness`,
  `Papers.arxiv_2105_04923.isComplexKuramotoSol_k2Witness`,
  `Papers.arxiv_2105_04923.arg_k2ComplexKuramotoState`,
  `Papers.arxiv_2105_04923.isRealKuramotoSol_re_k2ComplexKuramotoWitness`.

## Source correspondence

Corresponds to `ko1.tex` (lines 105--192):
- Equation (1) (``): `Papers.arxiv_2105_04923.IsRealKuramotoSol`,
  `Papers.arxiv_2105_04923.IsRealKuramotoSolOn`,
  `Papers.arxiv_2105_04923.isRealKuramotoSol_adjMatrix_iff_isKuramotoSolution`,
  `Papers.arxiv_2105_04923.isKuramotoSolution_k2Witness`.
- Rotating frame (`lines 121--122`): `Papers.arxiv_2105_04923.rotatingFrame`,
  `Papers.arxiv_2105_04923.isRealKuramotoSol_rotatingFrame_iff`,
  `Papers.arxiv_2105_04923.isRealKuramotoSolOn_rotatingFrame_iff`.
- Equation (2) (``, `line 127`): `Papers.arxiv_2105_04923.couplingGamma`,
  `Papers.arxiv_2105_04923.IsComplexKuramotoSol`,
  `Papers.arxiv_2105_04923.IsComplexKuramotoSolOn`.
- Equations (3)--(7) (``): `Papers.arxiv_2105_04923.euler_interaction_identity`,
  `Papers.arxiv_2105_04923.diag_exp_neg_mul_diag_exp`,
  `Papers.arxiv_2105_04923.diag_exp_mul_diag_exp_neg`,
  `Papers.arxiv_2105_04923.hasDerivAt_exp_I_mul`,
  `Papers.arxiv_2105_04923.eqDiag_of_isComplexKuramotoSolOn`,
  `Papers.arxiv_2105_04923.eqMatrix_of_isComplexKuramotoSolOn`,
  `Papers.arxiv_2105_04923.eqMatrix_of_isComplexKuramotoSol`,
  `Papers.arxiv_2105_04923.eqDiag_of_isComplexKuramotoSol`,
  `Papers.arxiv_2105_04923.isComplexKuramotoSol_iff_hasDerivAt_exp`,
  `Papers.arxiv_2105_04923.isComplexKuramotoSolOn_iff_hasDerivAt_exp`.
- Equations (8)--(10) (``): `Papers.arxiv_2105_04923.complexKuramotoState`,
  `Papers.arxiv_2105_04923.hasDerivAt_complexKuramotoState`,
  `Papers.arxiv_2105_04923.exp_mulVec_of_isComplexKuramotoSol`,
  `Papers.arxiv_2105_04923.exp_mulVec_of_isComplexKuramotoSolOn`,
  `Papers.arxiv_2105_04923.isComplexKuramotoSol_of_exp_eq`,
  `Papers.arxiv_2105_04923.isComplexKuramotoSolOn_of_exp_eq`,
  `Papers.arxiv_2105_04923.exists_open_ball_isComplexKuramotoSolOn`.
- Equation (11) & undirected-graph diagonalization (`lines 177--183`):
  `Papers.arxiv_2105_04923.complexKuramotoState_eq_of_conj`,
  `Papers.arxiv_2105_04923.undirectedGraph_adjMatrix_diagonalization`.
- Equation (12) & real/imaginary decomposition (`lines 185--191`):
  `Papers.arxiv_2105_04923.complexExp_re_im_decomp`,
  `Papers.arxiv_2105_04923.norm_complexExp_I_mul`,
  `Papers.arxiv_2105_04923.exp_I_mul_arg_eq_of_complexExp`,
  `Papers.arxiv_2105_04923.arg_complexExp_eq_re`,
  `Papers.arxiv_2105_04923.hasDerivAt_re_im_of_isComplexKuramotoSol`,
  `Papers.arxiv_2105_04923.hasDerivAt_re_im_of_isComplexKuramotoSolOn`.

## Formalization notes

See `Papers/arxiv_2105_04923/README.md` (`## Formalization Notes`) and
`Papers.arxiv_2105_04923.RealComplexComparison` regarding the literal real-vs.-complex phrasing
at `ko1.tex:84,127` (where the real part $\theta_{j,\mathrm{re}} = \arg(x_j)$ satisfies an
amplitude-modulated Kuramoto equation rather than the constant-coupling real Kuramoto ODE for
general non-uniform amplitudes) and notation conventions at `ko1.tex:147,231`.
-/

@[expose] public section

namespace Papers.arxiv_2105_04923

open Matrix NormedSpace PaperLib

/-! ### Real Kuramoto ODE and rotating coordinate frame -/

section RealKuramoto

/-- A trajectory `θ : ℝ → V → ℝ` is a global solution to the real Kuramoto model with coupling
matrix `A`, intrinsic angular frequencies `ω`, and coupling strength `κ` if at every time `t` and
node `i`, $\dot{\theta}_i(t) = \omega_i + \kappa \sum_j A_{ij} \sin(\theta_j(t) - \theta_i(t))$. -/
def IsRealKuramotoSol {V : Type*} [Fintype V] (A : Matrix V V ℝ) (ω : V → ℝ) (κ : ℝ)
    (θ : ℝ → V → ℝ) : Prop :=
  ∀ t : ℝ, ∀ i : V,
    HasDerivAt (fun s ↦ θ s i) (ω i + κ * ∑ j : V, A i j * Real.sin (θ t j - θ t i)) t

theorem isRealKuramotoSol_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) (ω : V → ℝ) (κ : ℝ)
    (θ : ℝ → V → ℝ) : IsRealKuramotoSol A ω κ θ = (∀ t : ℝ, ∀ i : V,
      HasDerivAt (fun s ↦ θ s i) (ω i + κ * ∑ j : V, A i j * Real.sin (θ t j - θ t i)) t) := rfl

@[simp, grind =]
theorem isRealKuramotoSol_iff {V : Type*} [Fintype V] (A : Matrix V V ℝ) (ω : V → ℝ) (κ : ℝ)
    (θ : ℝ → V → ℝ) : IsRealKuramotoSol A ω κ θ ↔ ∀ t : ℝ, ∀ i : V,
      HasDerivAt (fun s ↦ θ s i) (ω i + κ * ∑ j : V, A i j * Real.sin (θ t j - θ t i)) t :=
  Iff.rfl

/-- A trajectory `θ : ℝ → V → ℝ` satisfies the real Kuramoto ODE on `I : Set ℝ` if the
derivative equation holds at every `t ∈ I`. -/
def IsRealKuramotoSolOn {V : Type*} [Fintype V] (A : Matrix V V ℝ) (ω : V → ℝ) (κ : ℝ)
    (I : Set ℝ) (θ : ℝ → V → ℝ) : Prop :=
  ∀ t ∈ I, ∀ i : V,
    HasDerivAt (fun s ↦ θ s i) (ω i + κ * ∑ j : V, A i j * Real.sin (θ t j - θ t i)) t

theorem isRealKuramotoSolOn_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) (ω : V → ℝ) (κ : ℝ)
    (I : Set ℝ) (θ : ℝ → V → ℝ) : IsRealKuramotoSolOn A ω κ I θ = (∀ t ∈ I, ∀ i : V,
      HasDerivAt (fun s ↦ θ s i) (ω i + κ * ∑ j : V, A i j * Real.sin (θ t j - θ t i)) t) := rfl

@[simp, grind =]
theorem isRealKuramotoSolOn_iff {V : Type*} [Fintype V] (A : Matrix V V ℝ) (ω : V → ℝ) (κ : ℝ)
    (I : Set ℝ) (θ : ℝ → V → ℝ) : IsRealKuramotoSolOn A ω κ I θ ↔ ∀ t ∈ I, ∀ i : V,
      HasDerivAt (fun s ↦ θ s i) (ω i + κ * ∑ j : V, A i j * Real.sin (θ t j - θ t i)) t :=
  Iff.rfl

theorem isRealKuramotoSolOn_univ {V : Type*} [Fintype V] (A : Matrix V V ℝ) (ω : V → ℝ) (κ : ℝ)
    (θ : ℝ → V → ℝ) : IsRealKuramotoSolOn A ω κ Set.univ θ ↔ IsRealKuramotoSol A ω κ θ := by
  simp [isRealKuramotoSolOn_iff, isRealKuramotoSol_iff]

/-- Change to a rotating coordinate frame moving at constant angular frequency `ω`:
$(\mathrm{rotatingFrame}\,\omega\,\theta)(t, i) = \theta(t, i) - \omega t$. -/
def rotatingFrame {V : Type*} (ω : ℝ) (θ : ℝ → V → ℝ) (t : ℝ) (i : V) : ℝ :=
  θ t i - ω * t

theorem rotatingFrame_def {V : Type*} (ω : ℝ) (θ : ℝ → V → ℝ) (t : ℝ) (i : V) :
    rotatingFrame ω θ t i = θ t i - ω * t := rfl

@[simp, grind =]
theorem rotatingFrame_apply {V : Type*} (ω : ℝ) (θ : ℝ → V → ℝ) (t : ℝ) (i : V) :
    rotatingFrame ω θ t i = θ t i - ω * t := rfl

@[simp]
theorem rotatingFrame_zero {V : Type*} (θ : ℝ → V → ℝ) : rotatingFrame 0 θ = θ := by
  ext t i; simp

@[simp]
theorem rotatingFrame_neg_rotatingFrame {V : Type*} (ω : ℝ) (θ : ℝ → V → ℝ) :
    rotatingFrame (-ω) (rotatingFrame ω θ) = θ := by
  ext t i; simp [sub_eq_add_neg, add_assoc]

/-- For homogeneous intrinsic frequency `fun _ ↦ ω`, a trajectory solves the real Kuramoto ODE on
`I` if and only if its rotating-frame transform solves the zero-frequency real Kuramoto ODE on
`I`. -/
theorem isRealKuramotoSolOn_rotatingFrame_iff {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (ω κ : ℝ) (I : Set ℝ) (θ : ℝ → V → ℝ) :
    IsRealKuramotoSolOn A (fun _ ↦ ω) κ I θ ↔
      IsRealKuramotoSolOn A 0 κ I (rotatingFrame ω θ) := by
  have hrot (t : ℝ) : HasDerivAt (fun s ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  refine ⟨fun h t ht i ↦ ((h t ht i).sub (hrot t)).congr_deriv (by simp [rotatingFrame_apply]),
    fun h t ht i ↦ ?_⟩
  have hsum := ((h t ht i).add (hrot t)).congr_deriv (by simp [rotatingFrame_apply, add_comm] :
    (0 : V → ℝ) i + κ * ∑ j : V, A i j * Real.sin (rotatingFrame ω θ t j -
      rotatingFrame ω θ t i) + ω =
    (fun _ ↦ ω) i + κ * ∑ j : V, A i j * Real.sin (θ t j - θ t i))
  have hfun : ((fun s ↦ rotatingFrame ω θ s i) + fun s ↦ ω * s) = fun s ↦ θ s i := by
    ext s; simp [rotatingFrame_apply]
  rwa [hfun] at hsum

/-- For homogeneous intrinsic frequency `fun _ ↦ ω`, a trajectory solves the real Kuramoto ODE
globally if and only if its rotating-frame transform solves the zero-frequency real Kuramoto ODE
globally. -/
theorem isRealKuramotoSol_rotatingFrame_iff {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (ω κ : ℝ) (θ : ℝ → V → ℝ) :
    IsRealKuramotoSol A (fun _ ↦ ω) κ θ ↔ IsRealKuramotoSol A 0 κ (rotatingFrame ω θ) := by
  simpa only [← isRealKuramotoSolOn_univ] using
    isRealKuramotoSolOn_rotatingFrame_iff A ω κ Set.univ θ

/-- Equivalence between `IsRealKuramotoSol (G.adjMatrix ℝ) ω κ θ` and the canonical
`Dynamics.IsKuramotoSolution G κ ω θ` predicate on a finite simple graph `G`. -/
theorem isRealKuramotoSol_adjMatrix_iff_isKuramotoSolution {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : V → ℝ) (κ : ℝ) (θ : ℝ → V → ℝ) :
    IsRealKuramotoSol (G.adjMatrix ℝ) ω κ θ ↔ Dynamics.IsKuramotoSolution G κ ω θ := by
  rw [isRealKuramotoSol_iff, Dynamics.isKuramotoSolution_def]
  refine forall₂_congr fun t i ↦ ?_
  have hsum : ω i + κ * ∑ j : V, G.adjMatrix ℝ i j * Real.sin (θ t j - θ t i) =
      Dynamics.kuramotoVectorField G κ ω (θ t) i := by
    rw [Dynamics.kuramotoVectorField_apply, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [SimpleGraph.adjMatrix_apply]
    split_ifs <;> ring
  rw [hsum]

end RealKuramoto

/-! ### Complex Kuramoto ODE and matrix-exponential equivalence -/

section ComplexKuramoto

/-- Rescaled coupling constant $\gamma = 2 \kappa / \pi$ used in the complex-valued Kuramoto
model. -/
noncomputable def couplingGamma (κ : ℝ) : ℝ := 2 * κ / Real.pi

theorem couplingGamma_def (κ : ℝ) : couplingGamma κ = 2 * κ / Real.pi := rfl

@[simp]
theorem couplingGamma_zero : couplingGamma 0 = 0 := by simp [couplingGamma_def]

/-- A trajectory `θ : ℝ → V → ℂ` is a global solution to the complex Kuramoto ODE with coupling
matrix `A` and coupling constant `γ` if at every time `t` and node `i`,
$\dot{\theta}_i(t) = \gamma \sum_j A_{ij} (\sin(\theta_j(t) - \theta_i(t)) -
\mathrm{i}\cos(\theta_j(t) - \theta_i(t)))$. -/
def IsComplexKuramotoSol {V : Type*} [Fintype V] (A : Matrix V V ℂ) (γ : ℂ)
    (θ : ℝ → V → ℂ) : Prop :=
  ∀ t : ℝ, ∀ i : V, HasDerivAt (fun s ↦ θ s i) (γ * ∑ j : V, A i j *
    (Complex.sin (θ t j - θ t i) - Complex.I * Complex.cos (θ t j - θ t i))) t

theorem isComplexKuramotoSol_def {V : Type*} [Fintype V] (A : Matrix V V ℂ) (γ : ℂ)
    (θ : ℝ → V → ℂ) : IsComplexKuramotoSol A γ θ = (∀ t : ℝ, ∀ i : V,
      HasDerivAt (fun s ↦ θ s i) (γ * ∑ j : V, A i j *
        (Complex.sin (θ t j - θ t i) - Complex.I * Complex.cos (θ t j - θ t i))) t) := rfl

@[simp, grind =]
theorem isComplexKuramotoSol_iff {V : Type*} [Fintype V] (A : Matrix V V ℂ) (γ : ℂ)
    (θ : ℝ → V → ℂ) : IsComplexKuramotoSol A γ θ ↔ ∀ t : ℝ, ∀ i : V,
      HasDerivAt (fun s ↦ θ s i) (γ * ∑ j : V, A i j *
        (Complex.sin (θ t j - θ t i) - Complex.I * Complex.cos (θ t j - θ t i))) t := Iff.rfl

/-- A trajectory `θ : ℝ → V → ℂ` satisfies the complex Kuramoto ODE on `s : Set ℝ` if the
derivative equation holds at every `t ∈ s`. -/
def IsComplexKuramotoSolOn {V : Type*} [Fintype V] (A : Matrix V V ℂ) (γ : ℂ) (s : Set ℝ)
    (θ : ℝ → V → ℂ) : Prop :=
  ∀ t ∈ s, ∀ i : V, HasDerivAt (fun u ↦ θ u i) (γ * ∑ j : V, A i j *
    (Complex.sin (θ t j - θ t i) - Complex.I * Complex.cos (θ t j - θ t i))) t

theorem isComplexKuramotoSolOn_def {V : Type*} [Fintype V] (A : Matrix V V ℂ) (γ : ℂ) (s : Set ℝ)
    (θ : ℝ → V → ℂ) : IsComplexKuramotoSolOn A γ s θ = (∀ t ∈ s, ∀ i : V,
      HasDerivAt (fun u ↦ θ u i) (γ * ∑ j : V, A i j *
        (Complex.sin (θ t j - θ t i) - Complex.I * Complex.cos (θ t j - θ t i))) t) := rfl

@[simp, grind =]
theorem isComplexKuramotoSolOn_iff {V : Type*} [Fintype V] (A : Matrix V V ℂ) (γ : ℂ) (s : Set ℝ)
    (θ : ℝ → V → ℂ) : IsComplexKuramotoSolOn A γ s θ ↔ ∀ t ∈ s, ∀ i : V,
      HasDerivAt (fun u ↦ θ u i) (γ * ∑ j : V, A i j *
        (Complex.sin (θ t j - θ t i) - Complex.I * Complex.cos (θ t j - θ t i))) t := Iff.rfl

theorem isComplexKuramotoSolOn_univ {V : Type*} [Fintype V] (A : Matrix V V ℂ) (γ : ℂ)
    (θ : ℝ → V → ℂ) : IsComplexKuramotoSolOn A γ Set.univ θ ↔ IsComplexKuramotoSol A γ θ := by
  simp [isComplexKuramotoSolOn_iff, isComplexKuramotoSol_iff]

/-- Euler-formula interaction identity:
$\mathrm{i}(\sin(w - z) - \mathrm{i}\cos(w - z)) = e^{-\mathrm{i} z} e^{\mathrm{i} w}$. -/
theorem euler_interaction_identity (z w : ℂ) :
    Complex.I * (Complex.sin (w - z) - Complex.I * Complex.cos (w - z)) =
      Complex.exp (-Complex.I * z) * Complex.exp (Complex.I * w) := by
  have hlhs : Complex.I * (Complex.sin (w - z) - Complex.I * Complex.cos (w - z)) =
      Complex.cos (w - z) + Complex.sin (w - z) * Complex.I := by
    linear_combination -Complex.cos (w - z) * Complex.I_mul_I
  rw [hlhs, ← Complex.exp_mul_I, ← Complex.exp_add]; congr 1; ring

private lemma exp_I_mul_cancel (z w : ℂ) :
    Complex.exp (Complex.I * z) * (Complex.exp (-Complex.I * z) * Complex.exp (Complex.I * w)) =
      Complex.exp (Complex.I * w) := by
  rw [← mul_assoc, ← Complex.exp_add]
  have hzero : Complex.I * z + -Complex.I * z = 0 := by ring
  rw [hzero, Complex.exp_zero, one_mul]

private lemma neg_I_mul_I_mul (z : ℂ) : -Complex.I * (Complex.I * z) = z := by
  linear_combination -z * Complex.I_mul_I

/-- Inverse diagonal matrix identity:
$\mathrm{diag}(e^{-\mathrm{i}\theta})\,\mathrm{diag}(e^{\mathrm{i}\theta}) = 1$. -/
theorem diag_exp_neg_mul_diag_exp {V : Type*} [Fintype V] [DecidableEq V] (θ : V → ℂ) :
    Matrix.diagonal (fun i ↦ Complex.exp (-Complex.I * θ i)) *
      Matrix.diagonal (fun i ↦ Complex.exp (Complex.I * θ i)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]; simp [← Complex.exp_add]

/-- Commuted inverse diagonal matrix identity:
$\mathrm{diag}(e^{\mathrm{i}\theta})\,\mathrm{diag}(e^{-\mathrm{i}\theta}) = 1$. -/
theorem diag_exp_mul_diag_exp_neg {V : Type*} [Fintype V] [DecidableEq V] (θ : V → ℂ) :
    Matrix.diagonal (fun i ↦ Complex.exp (Complex.I * θ i)) *
      Matrix.diagonal (fun i ↦ Complex.exp (-Complex.I * θ i)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]; simp [← Complex.exp_add]

/-- Differentiation identity for the exponential lift $s \mapsto e^{\mathrm{i}\theta_i(s)}$:
from $\dot{\theta}_i(t) = d\theta$, the exponential derivative equals
$\mathrm{i} e^{\mathrm{i}\theta_i(t)}\,d\theta$. -/
theorem hasDerivAt_exp_I_mul {V : Type*} {θ : ℝ → V → ℂ} {i : V} {dθ : ℂ} {t : ℝ}
    (hθ : HasDerivAt (fun s ↦ θ s i) dθ t) :
    HasDerivAt (fun s ↦ Complex.exp (Complex.I * θ s i))
      (Complex.I * Complex.exp (Complex.I * θ t i) * dθ) t :=
  (hθ.const_mul Complex.I).cexp.congr_deriv (by ring)

/-- Local diagonal-premultiplied matrix form of the complex Kuramoto ODE on `s : Set ℝ`: if `θ`
solves the complex Kuramoto ODE on `s`, `t ∈ s`, and `dθ i` is the derivative of `θ · i` at `t`,
then $\mathrm{diag}(e^{\mathrm{i}\theta(t)})\,d\theta =
\frac{\gamma}{\mathrm{i}} A e^{\mathrm{i}\theta(t)}$. -/
theorem eqDiag_of_isComplexKuramotoSolOn {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} {γ : ℂ} {s : Set ℝ} {θ : ℝ → V → ℂ}
    (hθ : IsComplexKuramotoSolOn A γ s θ) {t : ℝ} (ht : t ∈ s) {dθ : V → ℂ}
    (hdθ : ∀ i : V, HasDerivAt (fun u ↦ θ u i) (dθ i) t) :
    Matrix.diagonal (fun i ↦ Complex.exp (Complex.I * θ t i)) *ᵥ dθ =
      (-Complex.I * γ) • (A *ᵥ (fun i ↦ Complex.exp (Complex.I * θ t i))) := by
  ext i
  rw [Matrix.mulVec_diagonal, (hdθ i).unique (hθ t ht i)]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum, Finset.mul_sum]
  calc
    ∑ j : V, Complex.exp (Complex.I * θ t i) * (γ * (A i j *
        (Complex.sin (θ t j - θ t i) - Complex.I * Complex.cos (θ t j - θ t i))))
        = ∑ j : V, -Complex.I * γ * (A i j * (Complex.exp (Complex.I * θ t i) *
            (Complex.I * (Complex.sin (θ t j - θ t i) -
              Complex.I * Complex.cos (θ t j - θ t i))))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← neg_I_mul_I_mul (Complex.exp (Complex.I * θ t i) *
        (γ * (A i j * (Complex.sin (θ t j - θ t i) - Complex.I * Complex.cos (θ t j - θ t i)))))]
      ring
    _ = -Complex.I * γ * ∑ j : V, A i j * Complex.exp (Complex.I * θ t j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [euler_interaction_identity, exp_I_mul_cancel]

/-- Local direct matrix form of the complex Kuramoto ODE on `s : Set ℝ`: if `θ` solves the complex
Kuramoto ODE on `s`, `t ∈ s`, and `dθ i` is the derivative of `θ · i` at `t`, then
$d\theta = \frac{\gamma}{\mathrm{i}}\,\mathrm{diag}(e^{-\mathrm{i}\theta(t)})\,A\,
e^{\mathrm{i}\theta(t)}$. -/
theorem eqMatrix_of_isComplexKuramotoSolOn {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} {γ : ℂ} {s : Set ℝ} {θ : ℝ → V → ℂ}
    (hθ : IsComplexKuramotoSolOn A γ s θ) {t : ℝ} (ht : t ∈ s) {dθ : V → ℂ}
    (hdθ : ∀ i : V, HasDerivAt (fun u ↦ θ u i) (dθ i) t) :
    dθ = (-Complex.I * γ) •
      (Matrix.diagonal (fun i ↦ Complex.exp (-Complex.I * θ t i)) *ᵥ
        (A *ᵥ (fun i ↦ Complex.exp (Complex.I * θ t i)))) := by
  have h6 := congrArg (fun v ↦ Matrix.diagonal (fun i ↦ Complex.exp (-Complex.I * θ t i)) *ᵥ v)
    (eqDiag_of_isComplexKuramotoSolOn hθ ht hdθ)
  simpa only [Matrix.mulVec_mulVec, diag_exp_neg_mul_diag_exp, Matrix.one_mulVec,
    Matrix.mulVec_smul] using h6

/-- Diagonal-premultiplied matrix form of the complex Kuramoto ODE: if `θ` solves the complex
Kuramoto ODE and `dθ i` is the derivative of `θ · i` at `t`, then
$\mathrm{diag}(e^{\mathrm{i}\theta(t)})\,d\theta =
\frac{\gamma}{\mathrm{i}} A e^{\mathrm{i}\theta(t)}$. -/
theorem eqDiag_of_isComplexKuramotoSol {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} {γ : ℂ} {θ : ℝ → V → ℂ} (hθ : IsComplexKuramotoSol A γ θ)
    {t : ℝ} {dθ : V → ℂ} (hdθ : ∀ i : V, HasDerivAt (fun s ↦ θ s i) (dθ i) t) :
    Matrix.diagonal (fun i ↦ Complex.exp (Complex.I * θ t i)) *ᵥ dθ =
      (-Complex.I * γ) • (A *ᵥ (fun i ↦ Complex.exp (Complex.I * θ t i))) :=
  eqDiag_of_isComplexKuramotoSolOn ((isComplexKuramotoSolOn_univ _ _ _).mpr hθ)
    (Set.mem_univ t) hdθ

/-- Direct matrix form of the complex Kuramoto ODE: if `θ` solves the complex Kuramoto ODE and
`dθ i` is the derivative of `θ · i` at `t`, then
$d\theta = \frac{\gamma}{\mathrm{i}}\,\mathrm{diag}(e^{-\mathrm{i}\theta(t)})\,A\,
e^{\mathrm{i}\theta(t)}$. -/
theorem eqMatrix_of_isComplexKuramotoSol {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} {γ : ℂ} {θ : ℝ → V → ℂ} (hθ : IsComplexKuramotoSol A γ θ)
    {t : ℝ} {dθ : V → ℂ} (hdθ : ∀ i : V, HasDerivAt (fun s ↦ θ s i) (dθ i) t) :
    dθ = (-Complex.I * γ) •
      (Matrix.diagonal (fun i ↦ Complex.exp (-Complex.I * θ t i)) *ᵥ
        (A *ᵥ (fun i ↦ Complex.exp (Complex.I * θ t i)))) :=
  eqMatrix_of_isComplexKuramotoSolOn ((isComplexKuramotoSolOn_univ _ _ _).mpr hθ)
    (Set.mem_univ t) hdθ

private lemma hasDerivAt_of_hasDerivAt_exp_I_mul_of_continuousAt {f : ℝ → ℂ} {t : ℝ} {d : ℂ}
    (hf : ContinuousAt f t)
    (hexp : HasDerivAt (fun s ↦ Complex.exp (Complex.I * f s)) d t) :
    HasDerivAt f (-Complex.I * Complex.exp (-Complex.I * f t) * d) t := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * f s) * Complex.exp (-Complex.I * f t)
  have hg_val : g t = 1 := by
    simp only [g, ← Complex.exp_add]
    have hzero : Complex.I * f t + -Complex.I * f t = 0 := by ring
    rw [hzero, Complex.exp_zero]
  have hmem : g t ∈ Complex.slitPlane := by rw [hg_val]; exact Complex.one_mem_slitPlane
  have hlog_deriv : HasDerivAt (fun s ↦ Complex.log (g s))
      (d * Complex.exp (-Complex.I * f t)) t := by
    refine ((hexp.mul_const (Complex.exp (-Complex.I * f t))).clog_real hmem).congr_deriv ?_
    change d * Complex.exp (-Complex.I * f t) / g t = d * Complex.exp (-Complex.I * f t)
    rw [hg_val, div_one]
  have hev_lt : ∀ᶠ s in nhds t, ‖Complex.I * (f s - f t)‖ < Real.pi :=
    (((hf.sub continuousAt_const).const_mul Complex.I).norm).tendsto.eventually
      (gt_mem_nhds (by simpa using Real.pi_pos))
  have hev_eq : (fun s ↦ Complex.log (g s)) =ᶠ[nhds t] fun s ↦ Complex.I * (f s - f t) := by
    filter_upwards [hev_lt] with s hs
    have him_bounds := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hs)
    have hg_eq : g s = Complex.exp (Complex.I * (f s - f t)) := by
      simp only [g, ← Complex.exp_add]; congr 1; ring
    rw [hg_eq, Complex.log_exp him_bounds.1 him_bounds.2.le]
  have hmul := ((hlog_deriv.congr_of_eventuallyEq hev_eq.symm).const_mul (-Complex.I)).add_const
    (f t)
  have hfun : (fun s ↦ -Complex.I * (Complex.I * (f s - f t)) + f t) = f := by
    ext s; rw [neg_I_mul_I_mul]; ring
  rw [hfun] at hmul
  exact hmul.congr_deriv (by ring)

/-- Forward direction of the complex Kuramoto to linear exponential ODE equivalence on any set
`s : Set ℝ`. -/
theorem IsComplexKuramotoSolOn.hasDerivAt_exp {V : Type*} [Fintype V] {A : Matrix V V ℂ} {γ : ℂ}
    {s : Set ℝ} {θ : ℝ → V → ℂ} (hθ : IsComplexKuramotoSolOn A γ s θ) :
    let x : ℝ → V → ℂ := fun t i ↦ Complex.exp (Complex.I * θ t i)
    ∀ t ∈ s, HasDerivAt x (γ • (A *ᵥ x t)) t := by
  intro x t ht; rw [hasDerivAt_pi]; intro i
  refine (hasDerivAt_exp_I_mul (hθ t ht i)).congr_deriv ?_
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, x]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc Complex.I * Complex.exp (Complex.I * θ t i) * (γ * (A i j *
      (Complex.sin (θ t j - θ t i) - Complex.I * Complex.cos (θ t j - θ t i))))
      = γ * (A i j * (Complex.exp (Complex.I * θ t i) * (Complex.I *
          (Complex.sin (θ t j - θ t i) - Complex.I * Complex.cos (θ t j - θ t i))))) := by ring
    _ = γ * (A i j * Complex.exp (Complex.I * θ t j)) := by
      rw [euler_interaction_identity, exp_I_mul_cancel]

/-- Local equivalence on an arbitrary set `s : Set ℝ` between the nonlinear complex Kuramoto ODE
for `θ` (assuming `θ` is continuous at every point of `s`) and the linear ODE
$\dot{\boldsymbol{x}} = \gamma A \boldsymbol{x}$ for
$\boldsymbol{x}(t) = e^{\mathrm{i}\theta(t)}$. -/
theorem isComplexKuramotoSolOn_iff_hasDerivAt_exp {V : Type*} [Fintype V] (A : Matrix V V ℂ)
    (γ : ℂ) (s : Set ℝ) {θ : ℝ → V → ℂ} (hθ : ∀ t ∈ s, ContinuousAt θ t) :
    let x : ℝ → V → ℂ := fun t i ↦ Complex.exp (Complex.I * θ t i)
    IsComplexKuramotoSolOn A γ s θ ↔ ∀ t ∈ s, HasDerivAt x (γ • (A *ᵥ x t)) t := by
  intro x; refine ⟨fun h ↦ h.hasDerivAt_exp, fun hx t ht i ↦ ?_⟩
  have hxi := (hasDerivAt_pi.mp (hx t ht)) i
  refine (hasDerivAt_of_hasDerivAt_exp_I_mul_of_continuousAt
    ((continuousAt_pi.mp (hθ t ht)) i) hxi).congr_deriv ?_
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, x]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc -Complex.I * Complex.exp (-Complex.I * θ t i) *
      (γ * (A i j * Complex.exp (Complex.I * θ t j)))
      = γ * (A i j * (-Complex.I * (Complex.exp (-Complex.I * θ t i) *
          Complex.exp (Complex.I * θ t j)))) := by ring
    _ = γ * (A i j * (Complex.sin (θ t j - θ t i) - Complex.I * Complex.cos (θ t j - θ t i))) := by
      rw [← euler_interaction_identity (θ t i) (θ t j), neg_I_mul_I_mul]

/-- Global equivalence between the nonlinear complex Kuramoto ODE for a continuous curve `θ` and
the linear ODE $\dot{\boldsymbol{x}} = \gamma A \boldsymbol{x}$ with
$\boldsymbol{x}(t) = e^{\mathrm{i}\theta(t)}$. -/
theorem isComplexKuramotoSol_iff_hasDerivAt_exp {V : Type*} [Fintype V] (A : Matrix V V ℂ)
    (γ : ℂ) {θ : ℝ → V → ℂ} (hθ : Continuous θ) :
    let x : ℝ → V → ℂ := fun t i ↦ Complex.exp (Complex.I * θ t i)
    IsComplexKuramotoSol A γ θ ↔ ∀ t : ℝ, HasDerivAt x (γ • (A *ᵥ x t)) t := by
  refine (isComplexKuramotoSolOn_univ A γ θ).symm.trans ?_
  refine (isComplexKuramotoSolOn_iff_hasDerivAt_exp A γ Set.univ
    fun _ _ ↦ hθ.continuousAt).trans ?_
  simp

/-- Explicit matrix-exponential state $\boldsymbol{x}(t) = \exp(\gamma t A)\,\boldsymbol{x}_0$
solving the lifted linear complex Kuramoto ODE. -/
noncomputable def complexKuramotoState {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (γ : ℂ) (x₀ : V → ℂ) (t : ℝ) : V → ℂ :=
  NormedSpace.exp ((t : ℂ) • (γ • A)) *ᵥ x₀

theorem complexKuramotoState_def {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (γ : ℂ) (x₀ : V → ℂ) (t : ℝ) :
    complexKuramotoState A γ x₀ t = NormedSpace.exp ((t : ℂ) • (γ • A)) *ᵥ x₀ := rfl

@[simp]
theorem complexKuramotoState_zero {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (γ : ℂ) (x₀ : V → ℂ) :
    complexKuramotoState A γ x₀ 0 = x₀ := by
  simp [complexKuramotoState_def, NormedSpace.exp_zero]

/-- Rewriting `complexKuramotoState` with combined scalar `(γ * (t : ℂ)) • A`. -/
theorem complexKuramotoState_eq_exp_mul {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (γ : ℂ) (x₀ : V → ℂ) (t : ℝ) :
    complexKuramotoState A γ x₀ t = NormedSpace.exp ((γ * (t : ℂ)) • A) *ᵥ x₀ := by
  rw [complexKuramotoState_def, smul_smul, mul_comm]

section MatrixActionCLM

open scoped Matrix.Norms.Operator

private noncomputable def mulVecEvalCLM {V : Type*} [Fintype V] (x₀ : V → ℂ) :
    Matrix V V ℂ →L[ℝ] (V → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M *ᵥ x₀
      map_add' := fun M N ↦ Matrix.add_mulVec M N x₀
      map_smul' := fun r M ↦ by simp [Matrix.smul_mulVec] }
    ‖x₀‖
    (fun M ↦ by simpa [mul_comm] using Matrix.linfty_opNorm_mulVec M x₀)

private noncomputable def linearMatrixActionCLM {V : Type*} [Fintype V]
    (A : Matrix V V ℂ) (γ : ℂ) : (V → ℂ) →L[ℝ] (V → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ γ • (A *ᵥ v)
      map_add' := fun u v ↦ by simp [Matrix.mulVec_add, smul_add]
      map_smul' := fun r v ↦ by
        ext i
        simp only [RingHom.id_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
          Matrix.mulVec_smul]
        ring }
    (‖γ‖ * ‖A‖)
    (fun v ↦ by
      calc ‖γ • (A *ᵥ v)‖ = ‖γ‖ * ‖A *ᵥ v‖ := norm_smul _ _
        _ ≤ ‖γ‖ * (‖A‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec A v) (norm_nonneg γ)
        _ = ‖γ‖ * ‖A‖ * ‖v‖ := (mul_assoc _ _ _).symm)

private theorem hasDerivAt_complexKuramotoState_aux {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (γ : ℂ) (x₀ : V → ℂ) (t : ℝ) :
    HasDerivAt (complexKuramotoState A γ x₀) (γ • (A *ᵥ complexKuramotoState A γ x₀ t)) t := by
  have hexp := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (γ • A) t
  have hmul := (mulVecEvalCLM x₀).hasFDerivAt.comp_hasDerivAt t hexp
  convert hmul using 1
  · ext s i
    change complexKuramotoState A γ x₀ s i = (NormedSpace.exp (s • (γ • A)) *ᵥ x₀) i
    simp [complexKuramotoState_def]
  · change _ = ((γ • A) * NormedSpace.exp (t • (γ • A))) *ᵥ x₀
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
    simp [complexKuramotoState_def]

private noncomputable def mulVecLeftCLM {V : Type*} [Fintype V] (M : Matrix V V ℂ) :
    (V → ℂ) →L[ℝ] (V → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ M *ᵥ v
      map_add' := fun u v ↦ Matrix.mulVec_add M u v
      map_smul' := fun r v ↦ Matrix.mulVec_smul M r v }
    ‖M‖
    (fun v ↦ Matrix.linfty_opNorm_mulVec M v)

private noncomputable def mulVecCLM {V : Type*} [Fintype V] :
    Matrix V V ℂ →L[ℝ] ((V → ℂ) →L[ℝ] (V → ℂ)) :=
  LinearMap.mkContinuous
    { toFun := mulVecLeftCLM
      map_add' := fun M N ↦ ContinuousLinearMap.ext fun v ↦ Matrix.add_mulVec M N v
      map_smul' := fun r M ↦ ContinuousLinearMap.ext fun v ↦ Matrix.smul_mulVec r M v }
    1
    (fun M ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
      (Matrix.linfty_opNorm_mulVec M v).trans_eq (by rw [one_mul]))

private theorem hasDerivAt_exp_neg_smul_mulVec_aux {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (γ : ℂ) (x : ℝ → V → ℂ) {t : ℝ}
    (hx : HasDerivAt x (γ • (A *ᵥ x t)) t) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-((s : ℂ) • (γ • A))) *ᵥ x s) 0 t := by
  have hsmul (s : ℝ) : s • (-(γ • A)) = -((s : ℂ) • (γ • A)) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.neg_apply, Complex.real_smul, smul_eq_mul]
    ring
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-(γ • A))))
      (NormedSpace.exp (t • (-(γ • A))) * (-(γ • A))) t :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) (-(γ • A)) t
  have hclm : HasDerivAt (fun s : ℝ ↦ mulVecCLM (NormedSpace.exp (s • (-(γ • A)))))
      (mulVecCLM (NormedSpace.exp (t • (-(γ • A))) * (-(γ • A)))) t :=
    mulVecCLM.hasFDerivAt.comp_hasDerivAt t hexp
  have hprod := hclm.clm_apply hx
  have hfun : (fun s : ℝ ↦ mulVecCLM (NormedSpace.exp (s • (-(γ • A)))) (x s)) =
      fun s : ℝ ↦ NormedSpace.exp (-((s : ℂ) • (γ • A))) *ᵥ x s := by
    funext s; change NormedSpace.exp (s • (-(γ • A))) *ᵥ x s = _; rw [hsmul s]
  rw [hfun] at hprod
  refine hprod.congr_deriv ?_
  change (NormedSpace.exp (t • (-(γ • A))) * (-(γ • A))) *ᵥ x t +
      NormedSpace.exp (t • (-(γ • A))) *ᵥ (γ • (A *ᵥ x t)) = 0
  rw [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_add, neg_add_cancel, Matrix.mulVec_zero]

end MatrixActionCLM

private theorem hasDerivAt_exp_neg_smul_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (γ : ℂ) (x : ℝ → V → ℂ) {t : ℝ}
    (hx : HasDerivAt x (γ • (A *ᵥ x t)) t) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-((s : ℂ) • (γ • A))) *ᵥ x s) 0 t :=
  hasDerivAt_exp_neg_smul_mulVec_aux A γ x hx

/-- The matrix-exponential trajectory `complexKuramotoState A γ x₀` satisfies the linear ODE
$\dot{\boldsymbol{x}}(t) = \gamma A \boldsymbol{x}(t)$ at every `t : ℝ`. -/
theorem hasDerivAt_complexKuramotoState {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (γ : ℂ) (x₀ : V → ℂ) (t : ℝ) :
    HasDerivAt (complexKuramotoState A γ x₀) (γ • (A *ᵥ complexKuramotoState A γ x₀ t)) t :=
  hasDerivAt_complexKuramotoState_aux A γ x₀ t

/-- Uniqueness of the lifted state: every global solution `θ` of the complex Kuramoto ODE
satisfies $e^{\mathrm{i}\theta(t)} = \exp(\gamma t A)\,e^{\mathrm{i}\theta(0)}$ at all times `t`. -/
theorem exp_mulVec_of_isComplexKuramotoSol {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} {γ : ℂ} {θ : ℝ → V → ℂ} (hθ : IsComplexKuramotoSol A γ θ) :
    ∀ t : ℝ, ∀ i : V,
      Complex.exp (Complex.I * θ t i) =
        complexKuramotoState A γ (fun j ↦ Complex.exp (Complex.I * θ 0 j)) t i := by
  let x : ℝ → V → ℂ := fun t i ↦ Complex.exp (Complex.I * θ t i)
  let x₀ : V → ℂ := fun j ↦ Complex.exp (Complex.I * θ 0 j)
  let L : ℝ → (V → ℂ) →L[ℝ] (V → ℂ) := fun _ ↦ linearMatrixActionCLM A γ
  have hx : ∀ t : ℝ, HasDerivAt x (L t (x t)) t := fun t ↦ by
    simpa [L, linearMatrixActionCLM, x] using
      ((isComplexKuramotoSolOn_univ A γ θ).mpr hθ).hasDerivAt_exp t (Set.mem_univ t)
  have hy : ∀ t : ℝ, HasDerivAt (complexKuramotoState A γ x₀)
      (L t (complexKuramotoState A γ x₀ t)) t := fun t ↦ by
    simpa [L, linearMatrixActionCLM] using hasDerivAt_complexKuramotoState A γ x₀ t
  have heq : x = complexKuramotoState A γ x₀ :=
    (continuous_const (y := linearMatrixActionCLM A γ)).eq_of_hasDerivAt_clm_apply
      hx hy (t₀ := 0) (by simp [x, x₀])
  intro t i
  exact congrArg (fun f : ℝ → V → ℂ ↦ f t i) heq

/-- Local uniqueness of the lifted state: on any preconnected set `s : Set ℝ` containing `0`,
every local solution `θ` of the complex Kuramoto ODE satisfies
$e^{\mathrm{i}\theta(t)} = \exp(\gamma t A)\,e^{\mathrm{i}\theta(0)}$ for all `t ∈ s`. -/
theorem exp_mulVec_of_isComplexKuramotoSolOn {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} {γ : ℂ} {s : Set ℝ} (hs : IsPreconnected s) (h0 : (0 : ℝ) ∈ s)
    {θ : ℝ → V → ℂ} (hθ : IsComplexKuramotoSolOn A γ s θ) :
    ∀ t ∈ s, ∀ i : V,
      Complex.exp (Complex.I * θ t i) =
        complexKuramotoState A γ (fun j ↦ Complex.exp (Complex.I * θ 0 j)) t i := by
  let x : ℝ → V → ℂ := fun t i ↦ Complex.exp (Complex.I * θ t i)
  let x₀ : V → ℂ := fun j ↦ Complex.exp (Complex.I * θ 0 j)
  let y : ℝ → V → ℂ := fun t ↦ NormedSpace.exp (-((t : ℂ) • (γ • A))) *ᵥ x t
  have hx : ∀ t ∈ s, HasDerivAt x (γ • (A *ᵥ x t)) t := hθ.hasDerivAt_exp
  have hy_deriv : ∀ t ∈ s, HasDerivAt y 0 t := fun t ht ↦
    hasDerivAt_exp_neg_smul_mulVec A γ x (hx t ht)
  have hy_const : ∀ t ∈ s, y t = x₀ := fun t ht ↦ by
    have hnorm : ‖y t - y 0‖ ≤ 0 * ‖t - 0‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu ↦ (hy_deriv u hu).hasDerivWithinAt)
        (fun _ _ ↦ norm_zero.le)
        hs.ordConnected.convex h0 ht
    have hyt : y t = y 0 :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
        (hnorm.trans_eq (zero_mul _)) (norm_nonneg _)))
    have hy0 : y 0 = x₀ := by
      change NormedSpace.exp (-(((0 : ℝ) : ℂ) • (γ • A))) *ᵥ x 0 = x₀
      rw [Complex.ofReal_zero, zero_smul, neg_zero, NormedSpace.exp_zero, Matrix.one_mulVec]
    exact hyt.trans hy0
  intro t ht i
  have hmul : x t = complexKuramotoState A γ x₀ t := by
    let M : Matrix V V ℂ := (t : ℂ) • (γ • A)
    calc x t
        = (1 : Matrix V V ℂ) *ᵥ x t := (Matrix.one_mulVec (x t)).symm
      _ = NormedSpace.exp (M + -M) *ᵥ x t := by rw [add_neg_cancel, NormedSpace.exp_zero]
      _ = (NormedSpace.exp M * NormedSpace.exp (-M)) *ᵥ x t :=
        congrArg (· *ᵥ x t) (Matrix.exp_add_of_commute M (-M) (Commute.neg_right (Commute.refl M)))
      _ = NormedSpace.exp M *ᵥ (NormedSpace.exp (-M) *ᵥ x t) :=
        (Matrix.mulVec_mulVec _ _ _).symm
      _ = NormedSpace.exp M *ᵥ x₀ := congrArg (NormedSpace.exp M *ᵥ ·) (hy_const t ht)
      _ = complexKuramotoState A γ x₀ t := (complexKuramotoState_def A γ x₀ t).symm
  exact congrArg (fun f : V → ℂ ↦ f i) hmul

/-- Converse on an open set `s : Set ℝ`: if `θ` is continuous on `s` and
$e^{\mathrm{i}\theta(t)} = \mathrm{complexKuramotoState}\,A\,\gamma\,x_0\,t$ on `s`, then `θ` solves
the complex Kuramoto ODE on `s`. -/
theorem isComplexKuramotoSolOn_of_exp_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} {γ : ℂ} {s : Set ℝ} (hs : IsOpen s) {x₀ : V → ℂ} {θ : ℝ → V → ℂ}
    (hθ : ContinuousOn θ s)
    (hexp : ∀ t ∈ s, ∀ i : V, Complex.exp (Complex.I * θ t i) = complexKuramotoState A γ x₀ t i) :
    IsComplexKuramotoSolOn A γ s θ := by
  refine (isComplexKuramotoSolOn_iff_hasDerivAt_exp A γ s
    fun t ht ↦ hθ.continuousAt (hs.mem_nhds ht)).mpr fun t ht ↦ ?_
  have hev : (fun u i ↦ Complex.exp (Complex.I * θ u i)) =ᶠ[nhds t]
      complexKuramotoState A γ x₀ := by
    filter_upwards [hs.mem_nhds ht] with u hu
    ext i; exact hexp u hu i
  have hderiv := (hasDerivAt_complexKuramotoState A γ x₀ t).congr_of_eventuallyEq hev
  have hxt : (fun i ↦ Complex.exp (Complex.I * θ t i)) = complexKuramotoState A γ x₀ t := by
    ext i; exact hexp t ht i
  exact hderiv.congr_deriv (by congr 2; exact hxt.symm)

/-- Global converse: if `θ` is continuous on `ℝ` and
$e^{\mathrm{i}\theta(t)} = \mathrm{complexKuramotoState}\,A\,\gamma\,x_0\,t$ everywhere, then `θ` is
a global solution to the complex Kuramoto ODE. -/
theorem isComplexKuramotoSol_of_exp_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} {γ : ℂ} {x₀ : V → ℂ} {θ : ℝ → V → ℂ} (hθ : Continuous θ)
    (hexp : ∀ t : ℝ, ∀ i : V, Complex.exp (Complex.I * θ t i) = complexKuramotoState A γ x₀ t i) :
    IsComplexKuramotoSol A γ θ := by
  rw [← isComplexKuramotoSolOn_univ]
  exact isComplexKuramotoSolOn_of_exp_eq isOpen_univ hθ.continuousOn (fun t _ i ↦ hexp t i)

/-- Local phase-lifting existence theorem: for any initial phase vector `θ₀ : V → ℂ`, there
exists `δ > 0` such that the principal-logarithm lift around `θ₀` stays in the slit plane on
`Metric.ball 0 δ`, satisfies `θ 0 = θ₀`, solves the complex Kuramoto ODE on `Metric.ball 0 δ`,
and satisfies $e^{\mathrm{i}\theta(t)} = \exp(\gamma t A)\,e^{\mathrm{i}\theta_0}$ on the ball. -/
theorem exists_open_ball_isComplexKuramotoSolOn {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (γ : ℂ) (θ₀ : V → ℂ) :
    ∃ δ > (0 : ℝ),
      let x₀ : V → ℂ := fun j ↦ Complex.exp (Complex.I * θ₀ j)
      let θ : ℝ → V → ℂ := fun t i ↦
        θ₀ i - Complex.I * Complex.log
          (complexKuramotoState A γ x₀ t i / Complex.exp (Complex.I * θ₀ i))
      θ 0 = θ₀ ∧
      IsComplexKuramotoSolOn A γ (Metric.ball 0 δ) θ ∧
      ∀ t ∈ Metric.ball 0 δ, ∀ i : V,
        Complex.exp (Complex.I * θ t i) = complexKuramotoState A γ x₀ t i := by
  let x₀ : V → ℂ := fun j ↦ Complex.exp (Complex.I * θ₀ j)
  let q : V → ℝ → ℂ := fun i t ↦ complexKuramotoState A γ x₀ t i / Complex.exp (Complex.I * θ₀ i)
  have hstate_cont : Continuous (complexKuramotoState A γ x₀) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_complexKuramotoState A γ x₀ t).continuousAt
  have hq_cont : ∀ i : V, Continuous (q i) := fun i ↦
    ((continuous_apply i).comp hstate_cont).div_const _
  let S : Set ℝ := ⋂ i : V, q i ⁻¹' Complex.slitPlane
  have hS_open : IsOpen S :=
    isOpen_iInter_of_finite fun i ↦ Complex.isOpen_slitPlane.preimage (hq_cont i)
  have h0_mem : (0 : ℝ) ∈ S := by
    simp only [S, Set.mem_iInter, Set.mem_preimage]
    intro i
    have hq0 : q i 0 = 1 := by
      simp only [q, complexKuramotoState_zero]; exact div_self (Complex.exp_ne_zero _)
    rw [hq0]; exact Complex.one_mem_slitPlane
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hS_open 0 h0_mem
  let θ : ℝ → V → ℂ := fun t i ↦ θ₀ i - Complex.I * Complex.log (q i t)
  have hθ0 : θ 0 = θ₀ := by
    ext i; simp [θ, q, complexKuramotoState_zero, x₀, Complex.exp_ne_zero _]
  have hexp_eq : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ i : V,
      Complex.exp (Complex.I * θ t i) = complexKuramotoState A γ x₀ t i := by
    intro t ht i
    have hqt_ne : q i t ≠ 0 := Complex.slitPlane_ne_zero ((Set.mem_iInter.mp (hball_sub ht)) i)
    have hmul_I : Complex.I * θ t i = Complex.I * θ₀ i + Complex.log (q i t) := by
      calc
        Complex.I * θ t i
            = Complex.I * θ₀ i - (Complex.I * Complex.I) * Complex.log (q i t) := by
          simp only [θ]; ring
        _ = Complex.I * θ₀ i + Complex.log (q i t) := by rw [Complex.I_mul_I]; ring
    rw [hmul_I, Complex.exp_add, Complex.exp_log hqt_ne]
    exact mul_div_cancel₀ _ (Complex.exp_ne_zero _)
  have hθ_cont : ContinuousOn θ (Metric.ball 0 δ) := by
    rw [continuousOn_pi]
    intro i t ht
    have hlog_at := (continuousAt_clog ((Set.mem_iInter.mp (hball_sub ht)) i)).comp
      (hq_cont i).continuousAt
    exact (continuousAt_const.sub (continuousAt_const.mul hlog_at)).continuousWithinAt
  exact ⟨δ, hδ_pos, hθ0, isComplexKuramotoSolOn_of_exp_eq Metric.isOpen_ball hθ_cont hexp_eq,
    hexp_eq⟩

end ComplexKuramoto

/-! ### Diagonalization and undirected graphs -/

section Diagonalization

/-- If $A = V D V^{-1}$ with $V$ invertible, then the matrix-exponential state satisfies
$\mathrm{complexKuramotoState}\,A\,\gamma\,\boldsymbol{x}_0\,t =
V \mathrm{diag}(e^{\gamma t D_r})\, V^{-1}\boldsymbol{x}_0$. -/
theorem complexKuramotoState_eq_of_conj {V : Type*} [Fintype V] [DecidableEq V]
    {A Vmat : Matrix V V ℂ} {d : V → ℂ} (hV : IsUnit Vmat)
    (hA : A = Vmat * Matrix.diagonal d * Vmat⁻¹) (γ : ℂ) (x₀ : V → ℂ) (t : ℝ) :
    complexKuramotoState A γ x₀ t =
      Vmat *ᵥ (Matrix.diagonal (fun r ↦ Complex.exp (γ * (t : ℂ) * d r)) *ᵥ (Vmat⁻¹ *ᵥ x₀)) := by
  rw [complexKuramotoState_eq_exp_mul, hA]
  have hsmul : (γ * (t : ℂ)) • (Vmat * Matrix.diagonal d * Vmat⁻¹) =
      Vmat * Matrix.diagonal (fun r ↦ γ * (t : ℂ) * d r) * Vmat⁻¹ := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]; rfl
  rw [hsmul, Matrix.exp_conj Vmat _ hV, Matrix.exp_diagonal]
  have hexp_pi : NormedSpace.exp (fun r ↦ γ * (t : ℂ) * d r) =
      fun r ↦ Complex.exp (γ * (t : ℂ) * d r) := by ext r; simp [Complex.exp_eq_exp_ℂ]
  rw [hexp_pi, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Spectral diagonalization of the complex Kuramoto evolution on an arbitrary finite undirected
graph `G : SimpleGraph V`: the adjacency matrix `G.adjMatrix ℂ` is Hermitian and unitarily
diagonalizable, reducing `complexKuramotoState (G.adjMatrix ℂ) γ x₀ t` to scalar exponentials of
the real graph eigenvalues. -/
theorem undirectedGraph_adjMatrix_diagonalization {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℂ) (x₀ : V → ℂ) (t : ℝ) :
    let hH := G.isHermitian_adjMatrix ℂ
    let U : Matrix V V ℂ := hH.eigenvectorUnitary
    U * Uᴴ = 1 ∧
    G.adjMatrix ℂ = U * Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues) * Uᴴ ∧
    complexKuramotoState (G.adjMatrix ℂ) γ x₀ t =
      U *ᵥ (Matrix.diagonal (fun r ↦ Complex.exp (γ * (t : ℂ) * (hH.eigenvalues r : ℂ))) *ᵥ
        (Uᴴ *ᵥ x₀)) := by
  intro hH U
  have hunit : IsUnit U := ⟨Unitary.toUnits hH.eigenvectorUnitary, rfl⟩
  have hUUH : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2)
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hUUH
  have hspec : G.adjMatrix ℂ = U * Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have hconj_inv : G.adjMatrix ℂ =
      U * Matrix.diagonal (Complex.ofReal ∘ hH.eigenvalues) * U⁻¹ := by rwa [hinv]
  have hstate := complexKuramotoState_eq_of_conj hunit hconj_inv γ x₀ t
  rw [hinv] at hstate
  exact ⟨hUUH, hspec, hstate⟩

end Diagonalization

/-! ### Real/imaginary decomposition and comparison with real KM -/

section RealImagDecomp

/-- Polar amplitude-phase factorization of $e^{\mathrm{i}z}$:
$e^{\mathrm{i} z} = e^{-\mathrm{Im}(z)} e^{\mathrm{i}\,\mathrm{Re}(z)}$. -/
theorem complexExp_re_im_decomp (z : ℂ) :
    Complex.exp (Complex.I * z) =
      Complex.ofReal (Real.exp (-z.im)) * Complex.exp (Complex.I * (z.re : ℂ)) := by
  have hdecomp : Complex.I * z = ((-z.im : ℝ) : ℂ) + Complex.I * (z.re : ℂ) := by
    apply Complex.ext <;> simp
  rw [hdecomp, Complex.exp_add, Complex.ofReal_exp]

/-- Modulus identity $\lVert e^{\mathrm{i} z} \rVert = e^{-\mathrm{Im}(z)}$. -/
theorem norm_complexExp_I_mul (z : ℂ) :
    ‖Complex.exp (Complex.I * z)‖ = Real.exp (-z.im) := by
  rw [Complex.norm_exp]; simp

/-- Unit-circle argument consistency:
$e^{\mathrm{i}\,\arg(e^{\mathrm{i} z})} = e^{\mathrm{i}\,\mathrm{Re}(z)}$ unconditionally for every
$z \in \mathbb{C}$. -/
theorem exp_I_mul_arg_eq_of_complexExp (z : ℂ) :
    Complex.exp (Complex.I * (Complex.arg (Complex.exp (Complex.I * z)) : ℂ)) =
      Complex.exp (Complex.I * (z.re : ℂ)) := by
  have hpolar := Complex.norm_mul_exp_arg_mul_I (Complex.exp (Complex.I * z))
  rw [norm_complexExp_I_mul] at hpolar
  nth_rw 2 [complexExp_re_im_decomp z] at hpolar
  have hcancel := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) hpolar
  simpa [mul_comm Complex.I] using hcancel

/-- On the principal strip $\mathrm{Re}(z) \in (-\pi, \pi]$, the principal argument of
$e^{\mathrm{i} z}$ recovers $\mathrm{Re}(z)$ exactly. -/
theorem arg_complexExp_eq_re {z : ℂ} (hz : z.re ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.arg (Complex.exp (Complex.I * z)) = z.re := by
  rw [Complex.arg_exp]
  simp only [Complex.I_mul_im]
  exact (toIocMod_eq_self Real.two_pi_pos).2 (by simpa [two_mul] using hz)

private lemma complex_interaction_re_im (z w : ℂ) :
    (Complex.sin (w - z) - Complex.I * Complex.cos (w - z)).re =
        Real.exp (z.im - w.im) * Real.sin (w.re - z.re) ∧
      (Complex.sin (w - z) - Complex.I * Complex.cos (w - z)).im =
        -(Real.exp (z.im - w.im) * Real.cos (w.re - z.re)) := by
  have hid : Complex.sin (w - z) - Complex.I * Complex.cos (w - z) =
      -Complex.I * Complex.exp (Complex.I * (w - z)) := by
    have heul := euler_interaction_identity z w
    have hadd : -Complex.I * z + Complex.I * w = Complex.I * (w - z) := by ring
    rw [← Complex.exp_add, hadd] at heul
    rw [← neg_I_mul_I_mul (Complex.sin (w - z) - Complex.I * Complex.cos (w - z)), heul]
  rw [hid, complexExp_re_im_decomp (w - z)]
  have him : -(w - z).im = z.im - w.im := by simp
  have hcos : Complex.exp (Complex.I * ((w - z).re : ℂ)) =
      (Real.cos (w.re - z.re) : ℂ) + (Real.sin (w.re - z.re) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.sub_re, Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin]
  rw [him, hcos]
  constructor <;>
  · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

/-- Real and imaginary part ODE system on an arbitrary set `s : Set ℝ` for a solution of the
complex Kuramoto model with real adjacency matrix `A` and real coupling constant `γ`:
$\dot{\theta}_{i,\mathrm{re}} = \gamma \sum_j A_{ij} e^{\theta_{i,\mathrm{im}} -
\theta_{j,\mathrm{im}}} \sin(\theta_{j,\mathrm{re}} - \theta_{i,\mathrm{re}})$ and
$\dot{\theta}_{i,\mathrm{im}} = -\gamma \sum_j A_{ij} e^{\theta_{i,\mathrm{im}} -
\theta_{j,\mathrm{im}}} \cos(\theta_{j,\mathrm{re}} - \theta_{i,\mathrm{re}})$. -/
theorem hasDerivAt_re_im_of_isComplexKuramotoSolOn {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} {γ : ℝ} {s : Set ℝ} {θ : ℝ → V → ℂ}
    (hθ : IsComplexKuramotoSolOn (A.map Complex.ofReal) (γ : ℂ) s θ) :
    ∀ t ∈ s, ∀ i : V,
      HasDerivAt (fun u ↦ (θ u i).re)
        (γ * ∑ j : V, A i j * Real.exp ((θ t i).im - (θ t j).im) *
          Real.sin ((θ t j).re - (θ t i).re)) t ∧
      HasDerivAt (fun u ↦ (θ u i).im)
        (-γ * ∑ j : V, A i j * Real.exp ((θ t i).im - (θ t j).im) *
          Real.cos ((θ t j).re - (θ t i).re)) t := by
  intro t ht i
  have hderiv := hθ t ht i
  refine ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hderiv).congr_deriv ?_,
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hderiv).congr_deriv ?_⟩
  · simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_sum, Matrix.map_apply, zero_mul, sub_zero]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(complex_interaction_re_im (θ t i) (θ t j)).1, mul_assoc]
  · simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.im_sum, Matrix.map_apply, zero_mul, add_zero]
    simp_rw [(complex_interaction_re_im (θ t i) _).2]
    simp [mul_neg, Finset.sum_neg_distrib, mul_assoc]

/-- Real and imaginary part ODE system for a global solution of the complex Kuramoto model with
real adjacency matrix `A` and real coupling constant `γ`. -/
theorem hasDerivAt_re_im_of_isComplexKuramotoSol {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} {γ : ℝ} {θ : ℝ → V → ℂ}
    (hθ : IsComplexKuramotoSol (A.map Complex.ofReal) (γ : ℂ) θ) :
    ∀ t : ℝ, ∀ i : V,
      HasDerivAt (fun s ↦ (θ s i).re)
        (γ * ∑ j : V, A i j * Real.exp ((θ t i).im - (θ t j).im) *
          Real.sin ((θ t j).re - (θ t i).re)) t ∧
      HasDerivAt (fun s ↦ (θ s i).im)
        (-γ * ∑ j : V, A i j * Real.exp ((θ t i).im - (θ t j).im) *
          Real.cos ((θ t j).re - (θ t i).re)) t :=
  fun t i ↦ hasDerivAt_re_im_of_isComplexKuramotoSolOn
    ((isComplexKuramotoSolOn_univ _ _ _).mpr hθ) t (Set.mem_univ t) i

end RealImagDecomp

/-! ### Concrete non-vacuity witness on the complete graph $K_2$ -/

section K2Witness

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

/-- Explicit non-synchronized real Kuramoto trajectory on the two-vertex complete graph $K_2$
with homogeneous intrinsic frequency `ω` and coupling `κ`, starting at $(-\pi/4, \pi/4)$:
$\theta_0(t) = \omega t - \arctan(e^{-2\kappa t})$,
$\theta_1(t) = \omega t + \arctan(e^{-2\kappa t})$. -/
noncomputable def k2RealKuramotoWitness (ω κ : ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ![ω * t - Real.arctan (Real.exp (-2 * κ * t)),
    ω * t + Real.arctan (Real.exp (-2 * κ * t))]

theorem k2RealKuramotoWitness_def (ω κ t : ℝ) :
    k2RealKuramotoWitness ω κ t =
      ![ω * t - Real.arctan (Real.exp (-2 * κ * t)),
        ω * t + Real.arctan (Real.exp (-2 * κ * t))] := rfl

theorem k2RealKuramotoWitness_apply_zero (ω κ t : ℝ) :
    k2RealKuramotoWitness ω κ t 0 = ω * t - Real.arctan (Real.exp (-2 * κ * t)) := rfl

theorem k2RealKuramotoWitness_apply_one (ω κ t : ℝ) :
    k2RealKuramotoWitness ω κ t 1 = ω * t + Real.arctan (Real.exp (-2 * κ * t)) := rfl

@[simp]
theorem k2RealKuramotoWitness_zero (ω κ : ℝ) :
    k2RealKuramotoWitness ω κ 0 = ![-(Real.pi / 4), Real.pi / 4] := by
  ext i; fin_cases i <;> simp [k2RealKuramotoWitness]

private lemma real_sin_two_arctan (u : ℝ) :
    Real.sin (2 * Real.arctan u) = 2 * u / (1 + u ^ 2) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, mul_assoc, div_mul_div_comm,
    Real.mul_self_sqrt (by positivity)]
  ring

private lemma hasDerivAt_arctan_exp (κ t : ℝ) :
    HasDerivAt (fun s ↦ Real.arctan (Real.exp (-2 * κ * s)))
      (-2 * κ * Real.exp (-2 * κ * t) / (1 + (Real.exp (-2 * κ * t)) ^ 2)) t := by
  have hlin : HasDerivAt (fun s ↦ -2 * κ * s) (-2 * κ) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 * κ)
  refine ((Real.hasDerivAt_arctan (Real.exp (-2 * κ * t))).comp t hlin.exp).congr_deriv ?_
  ring

/-- The explicit $K_2$ trajectory `k2RealKuramotoWitness ω κ` solves the real Kuramoto ODE with
homogeneous frequency `fun _ ↦ ω`, and its rotating-frame transform solves the zero-frequency
Kuramoto ODE on $K_2$. -/
theorem isRealKuramotoSol_k2Witness (ω κ : ℝ) :
    IsRealKuramotoSol ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) (fun _ ↦ ω) κ
        (k2RealKuramotoWitness ω κ) ∧
      IsRealKuramotoSol ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) 0 κ
        (rotatingFrame ω (k2RealKuramotoWitness ω κ)) := by
  have hsol : IsRealKuramotoSol ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) (fun _ ↦ ω) κ
      (k2RealKuramotoWitness ω κ) := by
    intro t i
    have hlin : HasDerivAt (fun s ↦ ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    have harctan := hasDerivAt_arctan_exp κ t
    have hsum0 : ∑ j : Fin 2, ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) 0 j *
        Real.sin (k2RealKuramotoWitness ω κ t j - k2RealKuramotoWitness ω κ t 0) =
        Real.sin (2 * Real.arctan (Real.exp (-2 * κ * t))) := by
      simp [Fin.sum_univ_two, SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj,
        k2RealKuramotoWitness]
      ring_nf
    have hsum1 : ∑ j : Fin 2, ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) 1 j *
        Real.sin (k2RealKuramotoWitness ω κ t j - k2RealKuramotoWitness ω κ t 1) =
        -Real.sin (2 * Real.arctan (Real.exp (-2 * κ * t))) := by
      simp [Fin.sum_univ_two, SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj,
        k2RealKuramotoWitness, ← Real.sin_neg]
      ring_nf
    rcases fin_two_cases i with rfl | rfl
    · refine (hlin.sub harctan).congr_deriv ?_; rw [hsum0, real_sin_two_arctan]; ring
    · refine (hlin.add harctan).congr_deriv ?_; rw [hsum1, real_sin_two_arctan]; ring
  exact ⟨hsol, (isRealKuramotoSol_rotatingFrame_iff _ ω κ _).mp hsol⟩

/-- Closed-form matrix-exponential trajectory on $K_2$ for initial phase vector
$\theta_0 = (-\pi/4, \pi/4)$ and real coupling constant $\gamma$:
$x_0(t) = \frac{\sqrt{2}}{2}(e^{\gamma t} - \mathrm{i} e^{-\gamma t})$ and
$x_1(t) = \frac{\sqrt{2}}{2}(e^{\gamma t} + \mathrm{i} e^{-\gamma t})$. -/
theorem complexKuramotoState_k2 (γ : ℝ) (t : ℝ) :
    let θ₀ : Fin 2 → ℂ := ![(-(Real.pi / 4) : ℂ), (Real.pi / 4 : ℂ)]
    let x₀ : Fin 2 → ℂ := fun j ↦ Complex.exp (Complex.I * θ₀ j)
    complexKuramotoState ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℂ) (γ : ℂ) x₀ t =
      ![((Real.sqrt 2 / 2 : ℝ) : ℂ) *
          (Complex.exp (γ * t) - Complex.I * Complex.exp (-γ * t)),
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
          (Complex.exp (γ * t) + Complex.I * Complex.exp (-γ * t))] := by
  intro θ₀ x₀
  let c : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  let y : ℝ → Fin 2 → ℂ := fun s ↦
    ![c * (Complex.exp (γ * s) - Complex.I * Complex.exp (-γ * s)),
      c * (Complex.exp (γ * s) + Complex.I * Complex.exp (-γ * s))]
  have hpi4 : (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; rfl
  have hcos : Complex.cos (Real.pi / 4 : ℂ) = c := by
    rw [hpi4, ← Complex.ofReal_cos, Real.cos_pi_div_four]
  have hsin : Complex.sin (Real.pi / 4 : ℂ) = c := by
    rw [hpi4, ← Complex.ofReal_sin, Real.sin_pi_div_four]
  have hy0 : y 0 = x₀ := by
    ext i
    rcases fin_two_cases i with rfl | rfl
    · change c * (Complex.exp (γ * (0 : ℝ)) - Complex.I * Complex.exp (-γ * (0 : ℝ))) =
        Complex.exp (Complex.I * (-(Real.pi / 4 : ℂ)))
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        mul_comm Complex.I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, hcos, hsin]
      ring
    · change c * (Complex.exp (γ * (0 : ℝ)) + Complex.I * Complex.exp (-γ * (0 : ℝ))) =
        Complex.exp (Complex.I * (Real.pi / 4 : ℂ))
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        mul_comm Complex.I, Complex.exp_mul_I, hcos, hsin]
      ring
  let A := (⊤ : SimpleGraph (Fin 2)).adjMatrix ℂ
  let L : ℝ → (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) := fun _ ↦ linearMatrixActionCLM A (γ : ℂ)
  have hy_deriv : ∀ s : ℝ, HasDerivAt y (L s (y s)) s := by
    intro s; rw [hasDerivAt_pi]
    have hof : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) (1 : ℂ) s := (hasDerivAt_id s).ofReal_comp
    have hpos : HasDerivAt (fun u : ℝ ↦ Complex.exp ((γ : ℂ) * (u : ℂ)))
        ((γ : ℂ) * Complex.exp ((γ : ℂ) * (s : ℂ))) s :=
      (hof.const_mul (γ : ℂ)).cexp.congr_deriv (by ring)
    have hneg : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(γ : ℂ) * (u : ℂ)))
        (-(γ : ℂ) * Complex.exp (-(γ : ℂ) * (s : ℂ))) s :=
      (hof.const_mul (-(γ : ℂ))).cexp.congr_deriv (by ring)
    have hA0 : (A *ᵥ y s) 0 = y s 1 := by simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hA1 : (A *ᵥ y s) 1 = y s 0 := by simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    intro i; rcases fin_two_cases i with rfl | rfl
    · refine ((hpos.sub (hneg.const_mul Complex.I)).const_mul c).congr_deriv ?_
      change _ = (γ : ℂ) * (A *ᵥ y s) 0; rw [hA0]; dsimp [y]; ring
    · refine ((hpos.add (hneg.const_mul Complex.I)).const_mul c).congr_deriv ?_
      change _ = (γ : ℂ) * (A *ᵥ y s) 1; rw [hA1]; dsimp [y]; ring
  have heq : complexKuramotoState A (γ : ℂ) x₀ = y :=
    (continuous_const (y := linearMatrixActionCLM A (γ : ℂ))).eq_of_hasDerivAt_clm_apply
      (fun s ↦ by simpa [L, linearMatrixActionCLM] using hasDerivAt_complexKuramotoState A γ x₀ s)
      hy_deriv (t₀ := 0) (by simp [hy0])
  exact congrFun heq t

/-- Explicit global complex Kuramoto trajectory on $K_2$ starting at $(-\pi/4, \pi/4)$:
$\theta_0(t) = -\arctan(e^{-2\gamma t}) - \mathrm{i}\log\sqrt{(e^{2\gamma t}+e^{-2\gamma t})/2}$,
$\theta_1(t) = \arctan(e^{-2\gamma t}) - \mathrm{i}\log\sqrt{(e^{2\gamma t}+e^{-2\gamma t})/2}$. -/
noncomputable def k2ComplexKuramotoWitness (γ : ℝ) (t : ℝ) : Fin 2 → ℂ :=
  let imPart := Real.log (Real.sqrt ((Real.exp (2 * γ * t) + Real.exp (-2 * γ * t)) / 2))
  ![((-Real.arctan (Real.exp (-2 * γ * t)) : ℝ) : ℂ) - Complex.I * (imPart : ℂ),
    ((Real.arctan (Real.exp (-2 * γ * t)) : ℝ) : ℂ) - Complex.I * (imPart : ℂ)]

theorem k2ComplexKuramotoWitness_def (γ t : ℝ) :
    k2ComplexKuramotoWitness γ t =
      let imPart := Real.log (Real.sqrt ((Real.exp (2 * γ * t) + Real.exp (-2 * γ * t)) / 2))
      ![((-Real.arctan (Real.exp (-2 * γ * t)) : ℝ) : ℂ) - Complex.I * (imPart : ℂ),
        ((Real.arctan (Real.exp (-2 * γ * t)) : ℝ) : ℂ) - Complex.I * (imPart : ℂ)] := rfl

theorem k2ComplexKuramotoWitness_apply_zero (γ t : ℝ) :
    k2ComplexKuramotoWitness γ t 0 =
      ((-Real.arctan (Real.exp (-2 * γ * t)) : ℝ) : ℂ) -
        Complex.I *
          (Real.log (Real.sqrt ((Real.exp (2 * γ * t) + Real.exp (-2 * γ * t)) / 2)) : ℂ) := rfl

theorem k2ComplexKuramotoWitness_apply_one (γ t : ℝ) :
    k2ComplexKuramotoWitness γ t 1 =
      ((Real.arctan (Real.exp (-2 * γ * t)) : ℝ) : ℂ) -
        Complex.I *
          (Real.log (Real.sqrt ((Real.exp (2 * γ * t) + Real.exp (-2 * γ * t)) / 2)) : ℂ) := rfl

@[simp]
theorem k2ComplexKuramotoWitness_zero (γ : ℝ) :
    k2ComplexKuramotoWitness γ 0 = ![(-(Real.pi / 4) : ℂ), (Real.pi / 4 : ℂ)] := by
  ext i; fin_cases i <;> simp [k2ComplexKuramotoWitness]

private lemma k2_ratio_eq (γ t : ℝ) :
    let u := Real.exp (-2 * γ * t)
    let r := Real.sqrt ((Real.exp (2 * γ * t) + Real.exp (-2 * γ * t)) / 2)
    r / Real.sqrt (1 + u ^ 2) = Real.sqrt 2 / 2 * Real.exp (γ * t) := by
  intro u r
  have hsq : (r / Real.sqrt (1 + u ^ 2)) ^ 2 = (Real.sqrt 2 / 2 * Real.exp (γ * t)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_pow, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp1 : Real.exp (2 * γ * t) = (Real.exp (γ * t)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp2 : Real.exp (-2 * γ * t) = (Real.exp (γ * t))⁻¹ ^ 2 := by
      rw [← Real.exp_neg, sq, ← Real.exp_add]; congr 1; ring
    change ((Real.exp (2 * γ * t) + Real.exp (-2 * γ * t)) / 2) /
        (1 + (Real.exp (-2 * γ * t)) ^ 2) = _
    rw [hexp1, hexp2]; field_simp [Real.exp_ne_zero _]
  have h1 : 0 ≤ r / Real.sqrt (1 + u ^ 2) := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h2 : 0 ≤ Real.sqrt 2 / 2 * Real.exp (γ * t) := by positivity
  nlinarith

private lemma cexp_I_sub_I_log {r : ℝ} (hr : 0 < r) (a : ℝ) :
    Complex.exp (Complex.I * ((a : ℂ) - Complex.I * (Real.log r : ℂ))) =
      (r : ℂ) * ((Real.cos a : ℂ) + (Real.sin a : ℂ) * Complex.I) := by
  have him_eq : Complex.I * (Complex.I * (Real.log r : ℂ)) = ((-Real.log r : ℝ) : ℂ) := by
    calc
      Complex.I * (Complex.I * (Real.log r : ℂ))
          = (Complex.I * Complex.I) * (Real.log r : ℂ) := by ring
      _ = ((-Real.log r : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring
  rw [mul_sub, Complex.exp_sub, mul_comm Complex.I (a : ℂ), Complex.exp_mul_I, him_eq,
    ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hr, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Complex.ofReal_inv, div_inv_eq_mul, mul_comm _ (r : ℂ)]

/-- The exponential lift of `k2ComplexKuramotoWitness γ` equals the matrix-exponential state
`complexKuramotoState` on $K_2$ for all `t : ℝ`. -/
theorem exp_k2ComplexKuramotoWitness (γ : ℝ) (t : ℝ) :
    let θ₀ : Fin 2 → ℂ := ![(-(Real.pi / 4) : ℂ), (Real.pi / 4 : ℂ)]
    let x₀ : Fin 2 → ℂ := fun j ↦ Complex.exp (Complex.I * θ₀ j)
    ∀ i : Fin 2, Complex.exp (Complex.I * k2ComplexKuramotoWitness γ t i) =
      complexKuramotoState ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℂ) (γ : ℂ) x₀ t i := by
  intro θ₀ x₀ i
  let u := Real.exp (-2 * γ * t)
  let r := Real.sqrt ((Real.exp (2 * γ * t) + Real.exp (-2 * γ * t)) / 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hratio := k2_ratio_eq γ t
  have hratio_u : r / Real.sqrt (1 + u ^ 2) * u = Real.sqrt 2 / 2 * Real.exp (-γ * t) := by
    rw [hratio, mul_assoc]; congr 1; rw [← Real.exp_add]; congr 1; ring
  have hre1 : (r : ℂ) * ((1 / Real.sqrt (1 + u ^ 2) : ℝ) : ℂ) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.exp (γ * t) := by
    rw [← Complex.ofReal_mul, one_div, ← div_eq_mul_inv, hratio, Complex.ofReal_mul,
      Complex.ofReal_exp]; push_cast; rfl
  have hre2 : (r : ℂ) * ((u / Real.sqrt (1 + u ^ 2) : ℝ) : ℂ) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.exp (-γ * t) := by
    rw [← Complex.ofReal_mul, show r * (u / Real.sqrt (1 + u ^ 2)) =
      r / Real.sqrt (1 + u ^ 2) * u by ring, hratio_u, Complex.ofReal_mul, Complex.ofReal_exp]
    push_cast; rfl
  rw [complexKuramotoState_k2 γ t]
  rcases fin_two_cases i with rfl | rfl
  · change Complex.exp (Complex.I * (((-Real.arctan u : ℝ) : ℂ) - Complex.I * (Real.log r : ℂ))) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (Complex.exp (γ * t) - Complex.I * Complex.exp (-γ * t))
    rw [cexp_I_sub_I_log hr_pos (-Real.arctan u), Real.cos_neg, Real.sin_neg, Real.cos_arctan,
      Real.sin_arctan, Complex.ofReal_neg]
    linear_combination hre1 - Complex.I * hre2
  · change Complex.exp (Complex.I * (((Real.arctan u : ℝ) : ℂ) - Complex.I * (Real.log r : ℂ))) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (Complex.exp (γ * t) + Complex.I * Complex.exp (-γ * t))
    rw [cexp_I_sub_I_log hr_pos (Real.arctan u), Real.cos_arctan, Real.sin_arctan]
    linear_combination hre1 + Complex.I * hre2

/-- `k2ComplexKuramotoWitness γ` is a global solution to the complex Kuramoto ODE on $K_2$
for all `t : ℝ`. -/
theorem isComplexKuramotoSol_k2Witness (γ : ℝ) :
    IsComplexKuramotoSol ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℂ) (γ : ℂ)
      (k2ComplexKuramotoWitness γ) := by
  have hcont : Continuous (k2ComplexKuramotoWitness γ) := by
    rw [continuous_pi_iff]
    have harctan : Continuous fun t : ℝ ↦ Real.arctan (Real.exp (-2 * γ * t)) := by fun_prop
    have him : Continuous fun t : ℝ ↦
        Real.log (Real.sqrt ((Real.exp (2 * γ * t) + Real.exp (-2 * γ * t)) / 2)) :=
      Continuous.log (by fun_prop) fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    intro i; fin_cases i
    · exact (Complex.continuous_ofReal.comp harctan.neg).sub
        (continuous_const.mul (Complex.continuous_ofReal.comp him))
    · exact (Complex.continuous_ofReal.comp harctan).sub
        (continuous_const.mul (Complex.continuous_ofReal.comp him))
  exact isComplexKuramotoSol_of_exp_eq hcont (exp_k2ComplexKuramotoWitness γ)

/-- For the $K_2$ witness, the principal argument of `complexKuramotoState` agrees globally with
the real part of `k2ComplexKuramotoWitness γ`. -/
theorem arg_k2ComplexKuramotoState (γ : ℝ) (t : ℝ) (i : Fin 2) :
    let θ₀ : Fin 2 → ℂ := ![(-(Real.pi / 4) : ℂ), (Real.pi / 4 : ℂ)]
    let x₀ : Fin 2 → ℂ := fun j ↦ Complex.exp (Complex.I * θ₀ j)
    Complex.arg (complexKuramotoState ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℂ) (γ : ℂ) x₀ t i) =
      (k2ComplexKuramotoWitness γ t i).re := by
  intro θ₀ x₀
  rw [← exp_k2ComplexKuramotoWitness γ t i]
  refine arg_complexExp_eq_re ?_
  have hlo := Real.neg_pi_div_two_lt_arctan (Real.exp (-2 * γ * t))
  have hhi := Real.arctan_lt_pi_div_two (Real.exp (-2 * γ * t))
  rcases fin_two_cases i with rfl | rfl <;>
  · simp only [k2ComplexKuramotoWitness, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- For the $K_2$ witness, the real part of `k2ComplexKuramotoWitness γ` equals the zero-frequency
real Kuramoto trajectory `k2RealKuramotoWitness 0 γ` and satisfies the real Kuramoto ODE. -/
theorem isRealKuramotoSol_re_k2ComplexKuramotoWitness (γ : ℝ) :
    (fun t i ↦ (k2ComplexKuramotoWitness γ t i).re) = k2RealKuramotoWitness 0 γ ∧
      IsRealKuramotoSol ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) 0 γ
        (fun t i ↦ (k2ComplexKuramotoWitness γ t i).re) := by
  have heq : (fun t i ↦ (k2ComplexKuramotoWitness γ t i).re) = k2RealKuramotoWitness 0 γ := by
    ext t i; fin_cases i <;> simp [k2ComplexKuramotoWitness, k2RealKuramotoWitness]
  refine ⟨heq, ?_⟩
  rw [heq]; simpa using (isRealKuramotoSol_k2Witness 0 γ).2

/-- `k2RealKuramotoWitness ω κ` solves `Dynamics.IsKuramotoSolution` on $K_2$ and agrees for
all `t : ℝ` with the canonical `Dynamics.kuramotoFlow` starting at
`![-(Real.pi / 4), Real.pi / 4]`. -/
theorem isKuramotoSolution_k2Witness (ω κ : ℝ) :
    Dynamics.IsKuramotoSolution (⊤ : SimpleGraph (Fin 2)) κ (fun _ ↦ ω)
        (k2RealKuramotoWitness ω κ) ∧
      ∀ t : ℝ, k2RealKuramotoWitness ω κ t =
        Dynamics.kuramotoFlow (⊤ : SimpleGraph (Fin 2)) κ (fun _ ↦ ω) t
          ![-(Real.pi / 4), Real.pi / 4] := by
  have hsol :
      Dynamics.IsKuramotoSolution (⊤ : SimpleGraph (Fin 2)) κ (fun _ ↦ ω)
        (k2RealKuramotoWitness ω κ) :=
    (isRealKuramotoSol_adjMatrix_iff_isKuramotoSolution (⊤ : SimpleGraph (Fin 2))
      (fun _ ↦ ω) κ (k2RealKuramotoWitness ω κ)).mp (isRealKuramotoSol_k2Witness ω κ).1
  refine ⟨hsol, fun t ↦ ?_⟩
  have heq := Dynamics.kuramoto_solution_unique (⊤ : SimpleGraph (Fin 2)) κ (fun _ ↦ ω)
    (t₀ := 0) hsol
    (Dynamics.kuramotoFlow_isKuramotoSolution (⊤ : SimpleGraph (Fin 2)) κ (fun _ ↦ ω)
      ![-(Real.pi / 4), Real.pi / 4])
    (by simp [k2RealKuramotoWitness_zero, Dynamics.kuramotoFlow_zero])
  exact congrFun heq t

end K2Witness

end Papers.arxiv_2105_04923
