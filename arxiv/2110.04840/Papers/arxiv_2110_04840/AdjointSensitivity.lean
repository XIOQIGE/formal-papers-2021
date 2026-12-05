module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedi Xia, Vai Suliafu, Hangjie Ji, Tan M.
   Nguyen, Andrea L. Bertozzi, Stanley J. Osher, Bao Wang, "Heavy Ball Neural Ordinary
   Differential Equations", arXiv:2110.04840 (v1), https://arxiv.org/abs/2110.04840. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Adjoint Sensitivity Equations for NODE, SONODE, HBNODE, and GHBNODE

This module formalizes the continuous-time adjoint sensitivity theory for Neural Ordinary
Differential Equations (NODEs), Second-Order Neural ODEs (SONODEs), Heavy Ball Neural ODEs
(HBNODEs), and Generalized Heavy Ball Neural ODEs (GHBNODEs) from `arXiv:2110.04840v1`.
All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_04840.IsMatrixAdjointSolution`,
  `Papers.arxiv_2110_04840.IsVectorAdjointSolution`,
  `Papers.arxiv_2110_04840.vectorAdjointOfMatrix`,
  `Papers.arxiv_2110_04840.IsStateSensitivitySolution`: First-order matrix/vector adjoint ODEs
  and forward state-sensitivity variational ODE.
* `Papers.arxiv_2110_04840.hasDerivAt_comp_matrixAdjoint_sensitivity`,
  `Papers.arxiv_2110_04840.sensitivity_terminal_eq`,
  `Papers.arxiv_2110_04840.initialState_sensitivity_terminal_eq`,
  `Papers.arxiv_2110_04840.param_sensitivity_terminal_eq`,
  `Papers.arxiv_2110_04840.loss_initialState_grad_eq_adjoint`,
  `Papers.arxiv_2110_04840.loss_param_grad_eq_integral_adjoint`: Differentiation-approach
  first-order adjoint sensitivity formulas for initial states, parameters, and scalar losses.
* `Papers.arxiv_2110_04840.sonodeBlockJacobian`,
  `Papers.arxiv_2110_04840.hasFDerivAt_sonodeVectorField`,
  `Papers.arxiv_2110_04840.pairCovector`,
  `Papers.arxiv_2110_04840.sonodeMatrixAdjoint_blocks_iff`,
  `Papers.arxiv_2110_04840.sonode_vectorAdjoint_blocks_eq`,
  `Papers.arxiv_2110_04840.sonode_adjoint_sign_counterexample`,
  `Papers.arxiv_2110_04840.sonode_block_adjoint_iff`,
  `Papers.arxiv_2110_04840.sonode_second_order_adjoint`: Coupled first-order and reduced
  second-order adjoint equations for SONODE, including the Appendix A.2 sign counterexample.
* `Papers.arxiv_2110_04840.IsHBNODESecondOrderAdjoint`,
  `Papers.arxiv_2110_04840.prop_adjoint_hbnode_second_order`,
  `Papers.arxiv_2110_04840.timeReversedAdjoint`,
  `Papers.arxiv_2110_04840.remark_adjoint_hbnode_time_reversed`: Second-order HBNODE
  adjoint equation on open intervals and time-reversal invariance of the damping parameter $\gamma$.
* `Papers.arxiv_2110_04840.IsHBNODEFirstOrderAdjoint`,
  `Papers.arxiv_2110_04840.hbnodeBlockJacobian`,
  `Papers.arxiv_2110_04840.hasFDerivAt_hbnodeVectorField`,
  `Papers.arxiv_2110_04840.prop_adjoint_hbnode_first_order`,
  `Papers.arxiv_2110_04840.remark_adjoint_hbnode_first_order`: First-order coupled HBNODE
  adjoint system and its equivalence to a backward first-order heavy ball ODE system.
* `Papers.arxiv_2110_04840.IsGHBNODEAdjoint`,
  `Papers.arxiv_2110_04840.ghbnodeBlockJacobian`,
  `Papers.arxiv_2110_04840.hasFDerivAt_ghbnodeVectorField`,
  `Papers.arxiv_2110_04840.prop_adjoint_ghbnode`: First-order coupled GHBNODE adjoint
  system with gating derivative $\sigma'(\bm{m})$ and skip-connection parameter $\xi$.

## Source correspondence

* Section 1 and Appendix A.1.1: `IsMatrixAdjointSolution`,
  `IsVectorAdjointSolution`, `vectorAdjointOfMatrix`, `IsStateSensitivitySolution`,
  `hasDerivAt_comp_matrixAdjoint_sensitivity`, `matrixAdjoint_comp_sensitivity_sub_eq_integral`,
  `sensitivity_terminal_eq`, `initialState_sensitivity_terminal_eq`,
  `param_sensitivity_terminal_eq`, `loss_initialState_grad_eq_adjoint`,
  `loss_param_grad_eq_integral_adjoint`.
* Appendix A.2: `sonodeBlockJacobian`,
  `hasFDerivAt_sonodeVectorField`, `pairCovector`, `sonodeMatrixAdjoint_blocks_iff`,
  `sonodeMatrixAdjoint_terminal_blocks_iff`, `sonode_vectorAdjoint_blocks_eq`,
  `sonode_vectorAdjoint_blocks_terminal`, `sonode_adjoint_sign_counterexample`,
  `sonode_block_adjoint_iff`, `sonodeBlockParamJacobian`, `sonode_param_grad_integrand_eq`,
  `sonode_param_grad_integral_eq`, `sonode_second_order_adjoint`,
  `sonode_second_order_adjoint_terminal`.
* Section 2.2 Proposition 1,
  Remark 1, and
  Appendix B.1: `IsHBNODESecondOrderAdjoint`,
  `prop_adjoint_hbnode_second_order`, `hbnode_second_order_adjoint_terminal`,
  `prop_adjoint_hbnode_second_order_position_adjoint_counterexample`,
  `timeReversedAdjoint`, `deriv_timeReversedAdjoint`, `deriv_deriv_timeReversedAdjoint`,
  `remark_adjoint_hbnode_time_reversed`, `isHBNODESecondOrderAdjoint_iff_timeReversed`.
* Section 2.2 Proposition 2,
  Remark 2, and
  Appendix B.2: `IsHBNODEFirstOrderAdjoint`,
  `hbnodeBlockJacobian`, `hasFDerivAt_hbnodeVectorField`, `prop_adjoint_hbnode_first_order`,
  `remark_adjoint_hbnode_first_order`, `isHBNODEFirstOrderAdjoint_of_momentum_system`.
* Section 3 Proposition 3
  and Appendix B.3: `IsGHBNODEAdjoint`,
  `ghbnodeBlockJacobian`, `hasFDerivAt_ghbnodeVectorField`, `prop_adjoint_ghbnode`,
  `isGHBNODEAdjoint_zero_id_iff_isHBNODEFirstOrderAdjoint`.

## Formalization Notes

* In `arXiv:2110.04840v1`, Proposition 1 (`main.tex` line 756)
  labels the second-order adjoint state as $\bm{a}(t) := \partial\mathcal{L}/\partial\bm{h}(t)$,
  whereas its proof in Appendix B.1 (`main.tex` lines 2823–2837) applies the SONODE
  velocity-adjoint equation `\eqref{eq:254}`–`\eqref{eq:255}` to the momentum adjoint
  $\bm{a}_{\bm{m}}(t) = \partial\mathcal{L}/\partial\bm{m}(t)$ (with terminal conditions
  $\bm{a}_{\bm{m}}(T) = 0$ and $\bm{a}_{\bm{m}}'(T) = -d\mathcal{L}/d\bm{h}_T$). For
  time-varying Jacobians $\bm{J}_h(t)$, the position adjoint $\bm{a}_{\bm{h}}$ does not satisfy
  `\eqref{eq:adjoint-HBNODE-2nd}`, as shown by
  `prop_adjoint_hbnode_second_order_position_adjoint_counterexample`, while the momentum adjoint
  $\bm{a}_{\bm{m}}$ satisfies `\eqref{eq:adjoint-HBNODE-2nd}` (`prop_adjoint_hbnode_second_order`).
* In `arXiv:2110.04840v1`, Appendix A.2 (`main.tex` lines 2769–2771) writes
  $\bm{a}_{\bm{h}}(t) = (d\mathcal{L}/d\bm{z}_T)\bm{A}_{\bm{h}}(t)$ and
  $\bm{a}_{\bm{v}}(t) = (d\mathcal{L}/d\bm{z}_T)\bm{A}_{\bm{v}}(t)$, omitting the leading minus
  sign present in $\bm{a}(t) = -(d\mathcal{L}/d\bm{z}_T)\bm{A}(t)$ (`main.tex` line 2745) and
  restored in `\eqref{eq:255}` (`main.tex` line 2804). The sign discrepancy at $t = T$ is
  exhibited in `sonode_adjoint_sign_counterexample`, and the corrected block relations are proved
  in `sonode_vectorAdjoint_blocks_eq` and `sonode_vectorAdjoint_blocks_terminal`.
-/

public section

namespace Papers.arxiv_2110_04840

variable {E Θ Φ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-! ### First-Order Adjoint Sensitivity Equations -/

/-- A time-indexed operator family `A : ℝ → E →L[ℝ] E` satisfies the first-order matrix adjoint
ordinary differential equation associated with state Jacobian `Jh : ℝ → E →L[ℝ] E` on a time set
`I` if $\frac{d\bm{A}}{dt}(t) = -\bm{A}(t)\,\bm{J}_h(t)$ for all $t \in I$. -/
def IsMatrixAdjointSolution (Jh : ℝ → E →L[ℝ] E) (A : ℝ → E →L[ℝ] E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt A (-(A t).comp (Jh t)) t

@[simp, grind =]
theorem isMatrixAdjointSolution_iff (Jh : ℝ → E →L[ℝ] E) (A : ℝ → E →L[ℝ] E) (I : Set ℝ) :
    IsMatrixAdjointSolution Jh A I ↔ ∀ t ∈ I, HasDerivAt A (-(A t).comp (Jh t)) t := by
  rfl

/-- A time-indexed covector family `a : ℝ → E →L[ℝ] ℝ` satisfies the first-order vector adjoint
ordinary differential equation associated with state Jacobian `Jh : ℝ → E →L[ℝ] E` on a time set
`I` if $\frac{d\bm{a}}{dt}(t) = -\bm{a}(t)\,\bm{J}_h(t)$ for all $t \in I$. -/
def IsVectorAdjointSolution (Jh : ℝ → E →L[ℝ] E) (a : ℝ → E →L[ℝ] ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt a (-(a t).comp (Jh t)) t

@[simp, grind =]
theorem isVectorAdjointSolution_iff (Jh : ℝ → E →L[ℝ] E) (a : ℝ → E →L[ℝ] ℝ) (I : Set ℝ) :
    IsVectorAdjointSolution Jh a I ↔ ∀ t ∈ I, HasDerivAt a (-(a t).comp (Jh t)) t := by
  rfl

/-- The covector adjoint trajectory $\bm{a}(t) = -\frac{d\mathcal{L}}{d\bm{h}_T}\bm{A}(t)$ induced
by a terminal loss differential `dL_T : E →L[ℝ] ℝ` and a matrix adjoint trajectory
`A : ℝ → E →L[ℝ] E`. -/
def vectorAdjointOfMatrix (dL_T : E →L[ℝ] ℝ) (A : ℝ → E →L[ℝ] E) (t : ℝ) : E →L[ℝ] ℝ :=
  -dL_T.comp (A t)

@[simp, grind =]
theorem vectorAdjointOfMatrix_apply (dL_T : E →L[ℝ] ℝ) (A : ℝ → E →L[ℝ] E) (t : ℝ) :
    vectorAdjointOfMatrix dL_T A t = -dL_T.comp (A t) := by
  rfl

/-- When the matrix adjoint satisfies the terminal condition $\bm{A}(T) = -\bm{I}$, the induced
covector adjoint satisfies the terminal condition $\bm{a}(T) = \frac{d\mathcal{L}}{d\bm{h}_T}$. -/
theorem vectorAdjointOfMatrix_terminal (dL_T : E →L[ℝ] ℝ) (A : ℝ → E →L[ℝ] E) (T : ℝ)
    (hAT : A T = -ContinuousLinearMap.id ℝ E) :
    vectorAdjointOfMatrix dL_T A T = dL_T := by
  simp [vectorAdjointOfMatrix, hAT]

/-- If `A` satisfies the matrix adjoint differential equation on `I`, then for any terminal loss
differential `dL_T`, the induced covector trajectory `vectorAdjointOfMatrix dL_T A` satisfies the
vector adjoint differential equation on `I`. -/
theorem isVectorAdjointSolution_vectorAdjointOfMatrix (dL_T : E →L[ℝ] ℝ)
    (Jh : ℝ → E →L[ℝ] E) (A : ℝ → E →L[ℝ] E) (I : Set ℝ)
    (hA : IsMatrixAdjointSolution Jh A I) :
    IsVectorAdjointSolution Jh (vectorAdjointOfMatrix dL_T A) I := by
  intro t ht
  have hAt : HasDerivAt A (-(A t).comp (Jh t)) t := hA t ht
  have hcomp :
      HasDerivAt (fun s ↦ (ContinuousLinearMap.compL ℝ E E ℝ dL_T) (A s))
        ((ContinuousLinearMap.compL ℝ E E ℝ dL_T) (-(A t).comp (Jh t))) t :=
    (ContinuousLinearMap.compL ℝ E E ℝ dL_T).hasFDerivAt.comp_hasDerivAt t hAt
  have heq : -((ContinuousLinearMap.compL ℝ E E ℝ dL_T) (-(A t).comp (Jh t))) =
      -(vectorAdjointOfMatrix dL_T A t).comp (Jh t) := by
    ext x
    simp [vectorAdjointOfMatrix]
  rw [← heq]
  exact hcomp.neg

/-- A time-indexed linear operator family `Sφ : ℝ → Φ →L[ℝ] E` (representing the sensitivity
$\partial \bm{h}(t)/\partial \phi$ with respect to $\phi \in \{\theta, \bm{h}_{t_0}\}$) satisfies
the forward state-sensitivity variational equation on `I` if
$\frac{\partial}{\partial t} S_\phi(t) =
\bm{J}_\theta(t)\,D_\phi\theta + \bm{J}_h(t)\,S_\phi(t)$ for all $t \in I$. -/
def IsStateSensitivitySolution (Jh : ℝ → E →L[ℝ] E) (Jθ : ℝ → Θ →L[ℝ] E)
    (Dφθ : Φ →L[ℝ] Θ) (Sφ : ℝ → Φ →L[ℝ] E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt Sφ ((Jθ t).comp Dφθ + (Jh t).comp (Sφ t)) t

@[simp, grind =]
theorem isStateSensitivitySolution_iff (Jh : ℝ → E →L[ℝ] E) (Jθ : ℝ → Θ →L[ℝ] E)
    (Dφθ : Φ →L[ℝ] Θ) (Sφ : ℝ → Φ →L[ℝ] E) (I : Set ℝ) :
    IsStateSensitivitySolution Jh Jθ Dφθ Sφ I ↔
      ∀ t ∈ I, HasDerivAt Sφ ((Jθ t).comp Dφθ + (Jh t).comp (Sφ t)) t := by
  rfl

/-- Algebraic cancellation identity for the product of the matrix adjoint derivative and the
state sensitivity derivative:
$\bm{A}(t)(\bm{J}_\theta(t)\,D_\phi\theta + \bm{J}_h(t)\,S_\phi(t)) +
(-\bm{A}(t)\,\bm{J}_h(t))S_\phi(t) = \bm{A}(t)\,\bm{J}_\theta(t)\,D_\phi\theta$. -/
@[grind =]
theorem integration_approach_integrand_cancel (A Jh : E →L[ℝ] E) (Jθ : Θ →L[ℝ] E)
    (Dφθ : Φ →L[ℝ] Θ) (Sφ : Φ →L[ℝ] E) :
    A.comp (Jθ.comp Dφθ + Jh.comp Sφ) + (-A.comp Jh).comp Sφ = A.comp (Jθ.comp Dφθ) := by
  ext x
  simp

/-- Differentiation approach product-rule cancellation: if `A` satisfies the matrix adjoint
equation at `t` and `Sφ` satisfies the forward sensitivity equation at `t`, then their composition
`s ↦ (A s).comp (Sφ s)` has derivative `(A t).comp ((Jθ t).comp Dφθ)` at `t`. -/
theorem hasDerivAt_comp_matrixAdjoint_sensitivity {Jh : ℝ → E →L[ℝ] E} {Jθ : ℝ → Θ →L[ℝ] E}
    {Dφθ : Φ →L[ℝ] Θ} {A : ℝ → E →L[ℝ] E} {Sφ : ℝ → Φ →L[ℝ] E} {t : ℝ}
    (hA : HasDerivAt A (-(A t).comp (Jh t)) t)
    (hS : HasDerivAt Sφ ((Jθ t).comp Dφθ + (Jh t).comp (Sφ t)) t) :
    HasDerivAt (fun s ↦ (A s).comp (Sφ s)) ((A t).comp ((Jθ t).comp Dφθ)) t := by
  have hcomp := hA.clm_comp hS
  rwa [add_comm, integration_approach_integrand_cancel] at hcomp

/-- Fundamental theorem of calculus applied to the adjoint-sensitivity product
$\bm{A}(t)\,\frac{\partial \bm{h}}{\partial \phi}(t)$ over $[T, t_0]$. -/
theorem matrixAdjoint_comp_sensitivity_sub_eq_integral [CompleteSpace (Φ →L[ℝ] E)]
    {Jh : ℝ → E →L[ℝ] E} {Jθ : ℝ → Θ →L[ℝ] E} {Dφθ : Φ →L[ℝ] Θ}
    {A : ℝ → E →L[ℝ] E} {Sφ : ℝ → Φ →L[ℝ] E} {T t₀ : ℝ}
    (hA : IsMatrixAdjointSolution Jh A (Set.uIcc T t₀))
    (hS : IsStateSensitivitySolution Jh Jθ Dφθ Sφ (Set.uIcc T t₀))
    (hint : IntervalIntegrable (fun t ↦ (A t).comp ((Jθ t).comp Dφθ))
      MeasureTheory.volume T t₀) :
    (A t₀).comp (Sφ t₀) - (A T).comp (Sφ T) =
      ∫ t in T..t₀, (A t).comp ((Jθ t).comp Dφθ) := by
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_comp_matrixAdjoint_sensitivity (hA t ht) (hS t ht)) hint

/-- Terminal state sensitivity formula under the matrix adjoint terminal condition
$\bm{A}(T) = -\bm{I}$:
$\frac{d\bm{h}_T}{d\phi} = -\bm{A}(t_0)\frac{d\bm{h}_{t_0}}{d\phi} +
\int_T^{t_0} \bm{A}(t)\frac{\partial f}{\partial \theta}(t)\frac{d\theta}{d\phi}\,dt$. -/
theorem sensitivity_terminal_eq [CompleteSpace (Φ →L[ℝ] E)]
    {Jh : ℝ → E →L[ℝ] E} {Jθ : ℝ → Θ →L[ℝ] E} {Dφθ : Φ →L[ℝ] Θ}
    {A : ℝ → E →L[ℝ] E} {Sφ : ℝ → Φ →L[ℝ] E} {T t₀ : ℝ}
    (hA : IsMatrixAdjointSolution Jh A (Set.uIcc T t₀))
    (hS : IsStateSensitivitySolution Jh Jθ Dφθ Sφ (Set.uIcc T t₀))
    (hAT : A T = -ContinuousLinearMap.id ℝ E)
    (hint : IntervalIntegrable (fun t ↦ (A t).comp ((Jθ t).comp Dφθ))
      MeasureTheory.volume T t₀) :
    Sφ T = -(A t₀).comp (Sφ t₀) + ∫ t in T..t₀, (A t).comp ((Jθ t).comp Dφθ) := by
  have hsub := matrixAdjoint_comp_sensitivity_sub_eq_integral hA hS hint
  rw [hAT, ContinuousLinearMap.neg_comp, ContinuousLinearMap.id_comp, sub_neg_eq_add] at hsub
  rw [← hsub, neg_add_cancel_left]

/-- Initial-state sensitivity formula ($\phi = \bm{h}_{t_0}$, with $S_{\bm{h}_0}(t_0) = \bm{I}_E$
and $D_{\bm{h}_0}\theta = 0$): $\frac{d\bm{h}_T}{d\bm{h}_{t_0}} = -\bm{A}(t_0)$. -/
theorem initialState_sensitivity_terminal_eq [CompleteSpace (E →L[ℝ] E)]
    {Jh : ℝ → E →L[ℝ] E} {Jθ : ℝ → Θ →L[ℝ] E}
    {A : ℝ → E →L[ℝ] E} {S_h0 : ℝ → E →L[ℝ] E} {T t₀ : ℝ}
    (hA : IsMatrixAdjointSolution Jh A (Set.uIcc T t₀))
    (hS : IsStateSensitivitySolution Jh Jθ (0 : E →L[ℝ] Θ) S_h0 (Set.uIcc T t₀))
    (hAT : A T = -ContinuousLinearMap.id ℝ E)
    (hSt0 : S_h0 t₀ = ContinuousLinearMap.id ℝ E) :
    S_h0 T = -A t₀ := by
  have hint : IntervalIntegrable (fun t ↦ (A t).comp ((Jθ t).comp (0 : E →L[ℝ] Θ)))
      MeasureTheory.volume T t₀ := by
    simp [intervalIntegrable_const]
  have hT := sensitivity_terminal_eq hA hS hAT hint
  simpa [hSt0] using hT

/-- Parameter sensitivity formula ($\phi = \theta$, with $S_\theta(t_0) = 0$ and
$D_\theta\theta = \bm{I}_\Theta$):
$\frac{d\bm{h}_T}{d\theta} = \int_T^{t_0} \bm{A}(t)\frac{\partial f}{\partial \theta}(t)\,dt$. -/
theorem param_sensitivity_terminal_eq [CompleteSpace (Θ →L[ℝ] E)]
    {Jh : ℝ → E →L[ℝ] E} {Jθ : ℝ → Θ →L[ℝ] E}
    {A : ℝ → E →L[ℝ] E} {S_θ : ℝ → Θ →L[ℝ] E} {T t₀ : ℝ}
    (hA : IsMatrixAdjointSolution Jh A (Set.uIcc T t₀))
    (hS : IsStateSensitivitySolution Jh Jθ (ContinuousLinearMap.id ℝ Θ) S_θ (Set.uIcc T t₀))
    (hAT : A T = -ContinuousLinearMap.id ℝ E)
    (hSt0 : S_θ t₀ = 0)
    (hint : IntervalIntegrable (fun t ↦ (A t).comp (Jθ t)) MeasureTheory.volume T t₀) :
    S_θ T = ∫ t in T..t₀, (A t).comp (Jθ t) := by
  have hint' : IntervalIntegrable
      (fun t ↦ (A t).comp ((Jθ t).comp (ContinuousLinearMap.id ℝ Θ)))
      MeasureTheory.volume T t₀ := by
    simpa using hint
  have hT := sensitivity_terminal_eq hA hS hAT hint'
  simpa [hSt0] using hT

/-- Loss gradient with respect to the initial state $\bm{h}_{t_0}$:
$\frac{d\mathcal{L}}{d\bm{h}_{t_0}} = \frac{d\mathcal{L}}{d\bm{h}_T}\frac{d\bm{h}_T}{d\bm{h}_{t_0}}
= \bm{a}(t_0)$. -/
theorem loss_initialState_grad_eq_adjoint [CompleteSpace (E →L[ℝ] E)]
    (dL_T : E →L[ℝ] ℝ) {Jh : ℝ → E →L[ℝ] E} {Jθ : ℝ → Θ →L[ℝ] E}
    {A : ℝ → E →L[ℝ] E} {S_h0 : ℝ → E →L[ℝ] E} {T t₀ : ℝ}
    (hA : IsMatrixAdjointSolution Jh A (Set.uIcc T t₀))
    (hS : IsStateSensitivitySolution Jh Jθ (0 : E →L[ℝ] Θ) S_h0 (Set.uIcc T t₀))
    (hAT : A T = -ContinuousLinearMap.id ℝ E)
    (hSt0 : S_h0 t₀ = ContinuousLinearMap.id ℝ E) :
    dL_T.comp (S_h0 T) = vectorAdjointOfMatrix dL_T A t₀ := by
  rw [initialState_sensitivity_terminal_eq hA hS hAT hSt0,
    ContinuousLinearMap.comp_neg, vectorAdjointOfMatrix]

/-- Loss gradient with respect to the model parameters $\theta$:
$\frac{d\mathcal{L}}{d\theta} = \frac{d\mathcal{L}}{d\bm{h}_T}\frac{d\bm{h}_T}{d\theta} =
\int_{t_0}^T \bm{a}(t)\frac{\partial f}{\partial \theta}(t)\,dt$. -/
theorem loss_param_grad_eq_integral_adjoint
    (dL_T : E →L[ℝ] ℝ) {Jh : ℝ → E →L[ℝ] E} {Jθ : ℝ → Θ →L[ℝ] E}
    {A : ℝ → E →L[ℝ] E} {S_θ : ℝ → Θ →L[ℝ] E} {T t₀ : ℝ}
    (hA : IsMatrixAdjointSolution Jh A (Set.uIcc T t₀))
    (hS : IsStateSensitivitySolution Jh Jθ (ContinuousLinearMap.id ℝ Θ) S_θ (Set.uIcc T t₀))
    (hAT : A T = -ContinuousLinearMap.id ℝ E)
    (hSt0 : S_θ t₀ = 0)
    (hint : IntervalIntegrable (fun t ↦ (vectorAdjointOfMatrix dL_T A t).comp (Jθ t))
      MeasureTheory.volume t₀ T) :
    dL_T.comp (S_θ T) = ∫ t in t₀..T, (vectorAdjointOfMatrix dL_T A t).comp (Jθ t) := by
  have hderiv : ∀ t ∈ Set.uIcc t₀ T,
      HasDerivAt (-(fun s ↦ (ContinuousLinearMap.compL ℝ Θ E ℝ dL_T) ((A s).comp (S_θ s))))
        ((vectorAdjointOfMatrix dL_T A t).comp (Jθ t)) t := by
    intro t ht
    have ht' : t ∈ Set.uIcc T t₀ := by rwa [Set.uIcc_comm]
    have hAS := hasDerivAt_comp_matrixAdjoint_sensitivity (hA t ht') (hS t ht')
    rw [ContinuousLinearMap.comp_id] at hAS
    have hL := ((ContinuousLinearMap.compL ℝ Θ E ℝ dL_T).hasFDerivAt.comp_hasDerivAt t hAS).neg
    have heq : -((ContinuousLinearMap.compL ℝ Θ E ℝ dL_T) ((A t).comp (Jθ t))) =
        (vectorAdjointOfMatrix dL_T A t).comp (Jθ t) := by
      ext x
      simp [vectorAdjointOfMatrix]
    rwa [heq] at hL
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hFTC, Pi.neg_apply, Pi.neg_apply, hAT, hSt0]
  ext x
  simp

/-! ### Second-Order SONODE Adjoint Sensitivity Equations -/

/-- The coupled first-order block Jacobian operator on `E × E` for a Second-Order Neural ODE
(SONODE) $\frac{d\bm{h}}{dt} = \bm{v}$, $\frac{d\bm{v}}{dt} = f(\bm{h}, \bm{v}, t, \theta)$:
$\begin{bmatrix} \bm{0} & \bm{I} \\ \bm{J}_h & \bm{J}_v \end{bmatrix}$ acting on $(dh, dv)$ via
$(dv, \bm{J}_h\,dh + \bm{J}_v\,dv)$. -/
def sonodeBlockJacobian (Jh Jv : E →L[ℝ] E) : (E × E) →L[ℝ] (E × E) :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.snd ℝ E E)
    (Jh.comp (ContinuousLinearMap.fst ℝ E E) + Jv.comp (ContinuousLinearMap.snd ℝ E E))

@[simp, grind =]
theorem sonodeBlockJacobian_apply (Jh Jv : E →L[ℝ] E) (z : E × E) :
    sonodeBlockJacobian Jh Jv z = (z.2, Jh z.1 + Jv z.2) := by
  rfl

/-- The Fréchet derivative of the coupled SONODE vector field `(h, v) ↦ (v, f h v)` at `(h, v)`
is `sonodeBlockJacobian Jh Jv` whenever `f` has total Fréchet derivative
`(dh, dv) ↦ Jh dh + Jv dv` at `(h, v)`. -/
theorem hasFDerivAt_sonodeVectorField {f : E → E → E} {Jh Jv : E →L[ℝ] E} {h v : E}
    (hf : HasFDerivAt (fun z : E × E ↦ f z.1 z.2)
      (Jh.comp (ContinuousLinearMap.fst ℝ E E) + Jv.comp (ContinuousLinearMap.snd ℝ E E))
      (h, v)) :
    HasFDerivAt (fun z : E × E ↦ (z.2, f z.1 z.2)) (sonodeBlockJacobian Jh Jv) (h, v) :=
  (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.prodMk hf

/-- A pair of state covectors `ah av : E →L[ℝ] ℝ` combined into a joint covector
$\begin{bmatrix} \bm{a}_{\bm{h}} & \bm{a}_{\bm{v}} \end{bmatrix}$ on the coupled state space
`E × E`. -/
def pairCovector (ah av : E →L[ℝ] ℝ) : (E × E) →L[ℝ] ℝ :=
  ah.comp (ContinuousLinearMap.fst ℝ E E) + av.comp (ContinuousLinearMap.snd ℝ E E)

@[simp, grind =]
theorem pairCovector_apply (ah av : E →L[ℝ] ℝ) (z : E × E) :
    pairCovector ah av z = ah z.1 + av z.2 := by
  rfl

@[simp, grind =]
theorem pairCovector_comp_inr (ah av : E →L[ℝ] ℝ) :
    (pairCovector ah av).comp (ContinuousLinearMap.inr ℝ E E) = av := by
  ext x
  simp [pairCovector]

@[simp, grind =]
theorem pairCovector_comp_inl (ah av : E →L[ℝ] ℝ) :
    (pairCovector ah av).comp (ContinuousLinearMap.inl ℝ E E) = ah := by
  ext x
  simp [pairCovector]

/-- Action of the negative SONODE block Jacobian on a joint covector `pairCovector ah av`:
$-\begin{bmatrix} \bm{a}_{\bm{h}} & \bm{a}_{\bm{v}} \end{bmatrix}
\begin{bmatrix} \bm{0} & \bm{I} \\ \bm{J}_h & \bm{J}_v \end{bmatrix} =
\begin{bmatrix} -\bm{a}_{\bm{v}}\bm{J}_h &
-\bm{a}_{\bm{h}} - \bm{a}_{\bm{v}}\bm{J}_v \end{bmatrix}$. -/
@[simp, grind =]
theorem neg_pairCovector_comp_sonodeBlockJacobian (ah av : E →L[ℝ] ℝ) (Jh Jv : E →L[ℝ] E) :
    -(pairCovector ah av).comp (sonodeBlockJacobian Jh Jv) =
      pairCovector (-av.comp Jh) (-ah - av.comp Jv) := by
  ext x <;> simp [pairCovector, sonodeBlockJacobian]
  ring

/-- Derivative decomposition for `pairCovector`: a time-indexed joint covector
`t ↦ pairCovector (ah s) (av s)` has derivative `pairCovector ah' av'` at `t` if and only if
`ah` has derivative `ah'` at `t` and `av` has derivative `av'` at `t`. -/
theorem hasDerivAt_pairCovector_iff {ah av : ℝ → E →L[ℝ] ℝ} {ah' av' : E →L[ℝ] ℝ} {t : ℝ} :
    HasDerivAt (fun s ↦ pairCovector (ah s) (av s)) (pairCovector ah' av') t ↔
      HasDerivAt ah ah' t ∧ HasDerivAt av av' t := by
  constructor
  · intro h
    let hL : ((E × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inl ℝ E E)
    let hR : ((E × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inr ℝ E E)
    have hinl := hL.hasFDerivAt.comp_hasDerivAt t h
    have hinr := hR.hasFDerivAt.comp_hasDerivAt t h
    have hinl1 : (⇑hL ∘ fun s ↦ pairCovector (ah s) (av s)) = ah := by
      ext s x
      simp [hL, pairCovector]
    have hinl2 : hL (pairCovector ah' av') = ah' := by
      ext x
      simp [hL, pairCovector]
    have hinr1 : (⇑hR ∘ fun s ↦ pairCovector (ah s) (av s)) = av := by
      ext s x
      simp [hR, pairCovector]
    have hinr2 : hR (pairCovector ah' av') = av' := by
      ext x
      simp [hR, pairCovector]
    rw [hinl1, hinl2] at hinl
    rw [hinr1, hinr2] at hinr
    exact ⟨hinl, hinr⟩
  · rintro ⟨hah, hav⟩
    let hL : (E →L[ℝ] ℝ) →L[ℝ] ((E × E) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip (ContinuousLinearMap.fst ℝ E E)
    let hR : (E →L[ℝ] ℝ) →L[ℝ] ((E × E) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip (ContinuousLinearMap.snd ℝ E E)
    exact (hL.hasFDerivAt.comp_hasDerivAt t hah).add
      (hR.hasFDerivAt.comp_hasDerivAt t hav)

/-- Block decomposition of the coupled SONODE vector adjoint equation:
`t ↦ pairCovector (ah t) (av t)` satisfies the first-order adjoint ODE with
`sonodeBlockJacobian (Jh t) (Jv t)` at `t` if and only if
$\frac{d\bm{a}_{\bm{h}}}{dt}(t) = -\bm{a}_{\bm{v}}(t)\bm{J}_h(t)$ and
$\frac{d\bm{a}_{\bm{v}}}{dt}(t) = -\bm{a}_{\bm{h}}(t) - \bm{a}_{\bm{v}}(t)\bm{J}_v(t)$. -/
theorem sonode_block_adjoint_iff {Jh Jv : ℝ → E →L[ℝ] E} {ah av : ℝ → E →L[ℝ] ℝ} {t : ℝ} :
    HasDerivAt (fun s ↦ pairCovector (ah s) (av s))
      (-(pairCovector (ah t) (av t)).comp (sonodeBlockJacobian (Jh t) (Jv t))) t ↔
      HasDerivAt ah (-(av t).comp (Jh t)) t ∧
        HasDerivAt av (-ah t - (av t).comp (Jv t)) t := by
  rw [neg_pairCovector_comp_sonodeBlockJacobian, hasDerivAt_pairCovector_iff]

/-- Matrix-block decomposition of the coupled SONODE matrix adjoint equation: writing
$\bm{A}_{\bm{h}}(t) = \bm{A}(t)\,\mathrm{inl}$ and $\bm{A}_{\bm{v}}(t) = \bm{A}(t)\,\mathrm{inr}$,
$\bm{A}$ solves the first-order matrix adjoint ODE with `sonodeBlockJacobian (Jh t) (Jv t)` on `I`
if and only if $\frac{d\bm{A}_{\bm{h}}}{dt} = -\bm{A}_{\bm{v}}\bm{J}_h$ and
$\frac{d\bm{A}_{\bm{v}}}{dt} = -\bm{A}_{\bm{h}} - \bm{A}_{\bm{v}}\bm{J}_v$ on `I`. -/
theorem sonodeMatrixAdjoint_blocks_iff (Jh Jv : ℝ → E →L[ℝ] E)
    (A : ℝ → (E × E) →L[ℝ] (E × E)) (I : Set ℝ) :
    IsMatrixAdjointSolution (fun t ↦ sonodeBlockJacobian (Jh t) (Jv t)) A I ↔
      ∀ t ∈ I,
        HasDerivAt (fun s ↦ (A s).comp (ContinuousLinearMap.inl ℝ E E))
          (-((A t).comp (ContinuousLinearMap.inr ℝ E E)).comp (Jh t)) t ∧
        HasDerivAt (fun s ↦ (A s).comp (ContinuousLinearMap.inr ℝ E E))
          (-((A t).comp (ContinuousLinearMap.inl ℝ E E)) -
            ((A t).comp (ContinuousLinearMap.inr ℝ E E)).comp (Jv t)) t := by
  let compInl : ((E × E) →L[ℝ] (E × E)) →L[ℝ] (E →L[ℝ] (E × E)) :=
    (ContinuousLinearMap.compL ℝ E (E × E) (E × E)).flip (ContinuousLinearMap.inl ℝ E E)
  let compInr : ((E × E) →L[ℝ] (E × E)) →L[ℝ] (E →L[ℝ] (E × E)) :=
    (ContinuousLinearMap.compL ℝ E (E × E) (E × E)).flip (ContinuousLinearMap.inr ℝ E E)
  let compFst : (E →L[ℝ] (E × E)) →L[ℝ] ((E × E) →L[ℝ] (E × E)) :=
    (ContinuousLinearMap.compL ℝ (E × E) E (E × E)).flip (ContinuousLinearMap.fst ℝ E E)
  let compSnd : (E →L[ℝ] (E × E)) →L[ℝ] ((E × E) →L[ℝ] (E × E)) :=
    (ContinuousLinearMap.compL ℝ (E × E) E (E × E)).flip (ContinuousLinearMap.snd ℝ E E)
  refine forall₂_congr fun t _ ↦ ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have h1 := compInl.hasFDerivAt.comp_hasDerivAt t h
    have h2 := compInr.hasFDerivAt.comp_hasDerivAt t h
    have e1 : compInl (-(A t).comp (sonodeBlockJacobian (Jh t) (Jv t))) =
        -((A t).comp (ContinuousLinearMap.inr ℝ E E)).comp (Jh t) := by
      ext x <;> simp [compInl, sonodeBlockJacobian]
    have e2 : compInr (-(A t).comp (sonodeBlockJacobian (Jh t) (Jv t))) =
        -((A t).comp (ContinuousLinearMap.inl ℝ E E)) -
          ((A t).comp (ContinuousLinearMap.inr ℝ E E)).comp (Jv t) := by
      apply ContinuousLinearMap.ext
      intro x
      have hdecomp : (x, Jv t x) = (x, 0) + (0, Jv t x) := by ext <;> simp
      simp only [compInr, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply, sonodeBlockJacobian_apply, neg_apply, sub_apply,
        map_zero, zero_add]
      rw [hdecomp, map_add]
      abel
    rw [e1] at h1; rw [e2] at h2
    exact ⟨h1, h2⟩
  · have hsum := (compFst.hasFDerivAt.comp_hasDerivAt t h1).add
      (compSnd.hasFDerivAt.comp_hasDerivAt t h2)
    have hfun : ((⇑compFst ∘ fun s ↦ (A s).comp (ContinuousLinearMap.inl ℝ E E)) +
        (⇑compSnd ∘ fun s ↦ (A s).comp (ContinuousLinearMap.inr ℝ E E))) = A := by
      funext s
      apply ContinuousLinearMap.ext
      intro z
      have hdecomp : z = (z.1, 0) + (0, z.2) := by ext <;> simp
      conv_rhs => rw [hdecomp, map_add]
      simp [compFst, compSnd]
    have hder : compFst (-((A t).comp (ContinuousLinearMap.inr ℝ E E)).comp (Jh t)) +
        compSnd (-((A t).comp (ContinuousLinearMap.inl ℝ E E)) -
          ((A t).comp (ContinuousLinearMap.inr ℝ E E)).comp (Jv t)) =
        -(A t).comp (sonodeBlockJacobian (Jh t) (Jv t)) := by
      apply ContinuousLinearMap.ext
      intro z
      have hdecomp : (z.2, Jh t z.1 + Jv t z.2) = (0, Jh t z.1) + ((z.2, 0) + (0, Jv t z.2)) := by
        ext <;> simp
      simp only [add_apply, neg_apply, sub_apply, ContinuousLinearMap.comp_apply, compFst, compSnd,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
        sonodeBlockJacobian_apply]
      rw [hdecomp, map_add, map_add]
      abel
    rwa [hfun, hder] at hsum

/-- Terminal condition decomposition for the SONODE matrix adjoint: $\bm{A}(T) = -\bm{I}$ holds
if and only if $\bm{A}_{\bm{h}}(T) = -\mathrm{inl}$ and $\bm{A}_{\bm{v}}(T) = -\mathrm{inr}$. -/
theorem sonodeMatrixAdjoint_terminal_blocks_iff (A : ℝ → (E × E) →L[ℝ] (E × E)) (T : ℝ) :
    A T = -ContinuousLinearMap.id ℝ (E × E) ↔
      (A T).comp (ContinuousLinearMap.inl ℝ E E) = -ContinuousLinearMap.inl ℝ E E ∧
        (A T).comp (ContinuousLinearMap.inr ℝ E E) = -ContinuousLinearMap.inr ℝ E E := by
  constructor
  · intro h
    rw [h]
    exact ⟨by ext x <;> simp, by ext x <;> simp⟩
  · rintro ⟨h1, h2⟩
    apply ContinuousLinearMap.ext
    intro z
    have h1z := congrArg (fun f : E →L[ℝ] (E × E) ↦ f z.1) h1
    have h2z := congrArg (fun f : E →L[ℝ] (E × E) ↦ f z.2) h2
    have hdecomp : z = (z.1, 0) + (0, z.2) := by ext <;> simp
    conv_lhs => rw [hdecomp, map_add]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, neg_apply] at h1z h2z
    rw [h1z, h2z]
    ext <;> simp

/-- Corrected block covector adjoint formulas induced by
$\bm{a}(t) = -(d\mathcal{L}/d\bm{z}_T)\bm{A}(t)$:
$\bm{a}_{\bm{h}}(t) = -(d\mathcal{L}/d\bm{z}_T)\bm{A}_{\bm{h}}(t)$ and
$\bm{a}_{\bm{v}}(t) = -(d\mathcal{L}/d\bm{z}_T)\bm{A}_{\bm{v}}(t)$. -/
theorem sonode_vectorAdjoint_blocks_eq (dLz_T : (E × E) →L[ℝ] ℝ)
    (A : ℝ → (E × E) →L[ℝ] (E × E)) (t : ℝ) :
    (vectorAdjointOfMatrix dLz_T A t).comp (ContinuousLinearMap.inl ℝ E E) =
        -dLz_T.comp ((A t).comp (ContinuousLinearMap.inl ℝ E E)) ∧
      (vectorAdjointOfMatrix dLz_T A t).comp (ContinuousLinearMap.inr ℝ E E) =
        -dLz_T.comp ((A t).comp (ContinuousLinearMap.inr ℝ E E)) := by
  exact ⟨by ext x; simp [vectorAdjointOfMatrix], by ext x; simp [vectorAdjointOfMatrix]⟩

/-- Terminal block covector adjoint values under $\bm{A}(T) = -\bm{I}$:
$\bm{a}_{\bm{h}}(T) = d\mathcal{L}/d\bm{h}_T$ and
$\bm{a}_{\bm{v}}(T) = d\mathcal{L}/d\bm{v}_T$. -/
theorem sonode_vectorAdjoint_blocks_terminal (dLz_T : (E × E) →L[ℝ] ℝ)
    (A : ℝ → (E × E) →L[ℝ] (E × E)) (T : ℝ)
    (hAT : A T = -ContinuousLinearMap.id ℝ (E × E)) :
    (vectorAdjointOfMatrix dLz_T A T).comp (ContinuousLinearMap.inl ℝ E E) =
        dLz_T.comp (ContinuousLinearMap.inl ℝ E E) ∧
      (vectorAdjointOfMatrix dLz_T A T).comp (ContinuousLinearMap.inr ℝ E E) =
        dLz_T.comp (ContinuousLinearMap.inr ℝ E E) := by
  rw [vectorAdjointOfMatrix_terminal dLz_T A T hAT]
  exact ⟨rfl, rfl⟩

/-- Concrete counterexample showing that omitting the leading minus sign in the SONODE block
covector formula (`dLz_T ∘ A_v` instead of `-dLz_T ∘ A_v`) yields the wrong sign at $t = T$:
for $E = \mathbb{R}$, $d\mathcal{L}/d\bm{z}_T = (0, 1)$, and $\bm{A}(T) = -\bm{I}$, the unsigned
expression evaluates to $-\mathrm{id} \neq \mathrm{id} = d\mathcal{L}/d\bm{v}_T$, whereas the
signed formula recovers $\mathrm{id}$. -/
theorem sonode_adjoint_sign_counterexample :
    let dLz_T : (ℝ × ℝ) →L[ℝ] ℝ := pairCovector (0 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ ℝ)
    let A_T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := -ContinuousLinearMap.id ℝ (ℝ × ℝ)
    let Av_T : ℝ →L[ℝ] (ℝ × ℝ) := A_T.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
    dLz_T.comp Av_T = -ContinuousLinearMap.id ℝ ℝ ∧
      dLz_T.comp Av_T ≠ dLz_T.comp (ContinuousLinearMap.inr ℝ ℝ ℝ) ∧
      -dLz_T.comp Av_T = dLz_T.comp (ContinuousLinearMap.inr ℝ ℝ ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · ext; simp [pairCovector]
  · intro h
    have h1 := congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) h
    simp [pairCovector] at h1
    linarith
  · ext; simp [pairCovector]

/-- The block parameter Jacobian
$\begin{bmatrix} \bm{0} \\ \partial f/\partial \theta \end{bmatrix}$ mapping parameter
perturbations in `Θ` into the velocity component of `E × E`. -/
def sonodeBlockParamJacobian (Jθ : Θ →L[ℝ] E) : Θ →L[ℝ] (E × E) :=
  (ContinuousLinearMap.inr ℝ E E).comp Jθ

@[simp, grind =]
theorem sonodeBlockParamJacobian_apply (Jθ : Θ →L[ℝ] E) (dθ : Θ) :
    sonodeBlockParamJacobian Jθ dθ = (0, Jθ dθ) := by
  rfl

/-- In a coupled second-order system, the parameter-gradient integrand
$\begin{bmatrix} \bm{a}_{\bm{h}} & \bm{a}_{\bm{v}} \end{bmatrix}
\begin{bmatrix} \bm{0} \\ \partial f/\partial \theta \end{bmatrix}$ depends only on the velocity
adjoint $\bm{a}_{\bm{v}}$: it reduces to $\bm{a}_{\bm{v}}\frac{\partial f}{\partial \theta}$. -/
@[simp, grind =]
theorem sonode_param_grad_integrand_eq (ah av : E →L[ℝ] ℝ) (Jθ : Θ →L[ℝ] E) :
    (pairCovector ah av).comp (sonodeBlockParamJacobian Jθ) = av.comp Jθ := by
  ext dθ
  simp [pairCovector, sonodeBlockParamJacobian]

/-- The SONODE parameter gradient integral reduces to an integral involving only the velocity
adjoint covector `av`:
$\int_{t_0}^T \begin{bmatrix} \bm{a}_{\bm{h}}(t) & \bm{a}_{\bm{v}}(t) \end{bmatrix}
\begin{bmatrix} \bm{0} \\ \bm{J}_\theta(t) \end{bmatrix} dt =
\int_{t_0}^T \bm{a}_{\bm{v}}(t)\bm{J}_\theta(t)\,dt$. -/
theorem sonode_param_grad_integral_eq (ah av : ℝ → E →L[ℝ] ℝ) (Jθ : ℝ → Θ →L[ℝ] E)
    (t₀ T : ℝ) :
    (∫ t in t₀..T, (pairCovector (ah t) (av t)).comp (sonodeBlockParamJacobian (Jθ t))) =
      ∫ t in t₀..T, (av t).comp (Jθ t) := by
  simp only [sonode_param_grad_integrand_eq]

/-- Second-order SONODE adjoint differential equation for the velocity adjoint $\bm{a}_{\bm{v}}$
on any open time set `I`:
$\frac{d^2\bm{a}_{\bm{v}}}{dt^2}(t) = \bm{a}_{\bm{v}}(t)\bm{J}_h(t) -
\frac{d}{dt}(\bm{a}_{\bm{v}}(t)\bm{J}_v(t))$. -/
theorem sonode_second_order_adjoint {Jh Jv : ℝ → E →L[ℝ] E} {ah av : ℝ → E →L[ℝ] ℝ}
    {d_avJv : E →L[ℝ] ℝ} {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ∈ I)
    (hah : HasDerivAt ah (-(av t).comp (Jh t)) t)
    (hav : ∀ s ∈ I, HasDerivAt av (-ah s - (av s).comp (Jv s)) s)
    (hd : HasDerivAt (fun s ↦ (av s).comp (Jv s)) d_avJv t) :
    HasDerivAt (deriv av) ((av t).comp (Jh t) - d_avJv) t := by
  have heq : deriv av =ᶠ[nhds t] (-ah - fun s ↦ (av s).comp (Jv s)) := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact (hav s hs).deriv
  have h1 : HasDerivAt (-ah) ((av t).comp (Jh t)) t := by
    simpa only [neg_neg] using hah.neg
  exact (h1.sub hd).congr_of_eventuallyEq heq

/-- Terminal condition for the derivative of the SONODE velocity adjoint at $t = T$:
if $\bm{a}_{\bm{h}}(T) = \frac{d\mathcal{L}}{d\bm{h}_T}$ and
$\bm{a}_{\bm{v}}(T) = \frac{d\mathcal{L}}{d\bm{v}_T}$, then
$\frac{d\bm{a}_{\bm{v}}}{dt}(T) =
-\frac{d\mathcal{L}}{d\bm{h}_T} - \frac{d\mathcal{L}}{d\bm{v}_T}\bm{J}_v(T)$. -/
theorem sonode_second_order_adjoint_terminal {Jv : ℝ → E →L[ℝ] E} {ah av : ℝ → E →L[ℝ] ℝ}
    {dLh_T dLv_T : E →L[ℝ] ℝ} {T : ℝ}
    (hav : HasDerivAt av (-ah T - (av T).comp (Jv T)) T)
    (hahT : ah T = dLh_T) (havT : av T = dLv_T) :
    deriv av T = -dLh_T - dLv_T.comp (Jv T) := by
  rw [hav.deriv, hahT, havT]

/-! ### Heavy Ball Neural ODE (HBNODE) Adjoint Sensitivity Equations -/

/-- A covector trajectory `a : ℝ → E →L[ℝ] ℝ` satisfies the second-order HBNODE adjoint equation
with damping parameter `γ : ℝ` and state Jacobian `Jh : ℝ → E →L[ℝ] E` on `I` if `a` is
differentiable on `I` and $\frac{d^2\bm{a}}{dt^2}(t) = \gamma\frac{d\bm{a}}{dt}(t) +
\bm{a}(t)\bm{J}_h(t)$ for all $t \in I$. -/
def IsHBNODESecondOrderAdjoint (γ : ℝ) (Jh : ℝ → E →L[ℝ] E) (a : ℝ → E →L[ℝ] ℝ)
    (I : Set ℝ) : Prop :=
  ∀ t ∈ I, DifferentiableAt ℝ a t ∧
    HasDerivAt (deriv a) (γ • deriv a t + (a t).comp (Jh t)) t

@[simp, grind =]
theorem isHBNODESecondOrderAdjoint_iff (γ : ℝ) (Jh : ℝ → E →L[ℝ] E) (a : ℝ → E →L[ℝ] ℝ)
    (I : Set ℝ) :
    IsHBNODESecondOrderAdjoint γ Jh a I ↔
      ∀ t ∈ I, DifferentiableAt ℝ a t ∧
        HasDerivAt (deriv a) (γ • deriv a t + (a t).comp (Jh t)) t := by
  rfl

/-- Every solution of `IsHBNODESecondOrderAdjoint γ Jh a I` satisfies the second-order heavy ball
adjoint differential equation
$\frac{d^2\bm{a}(t)}{dt^2} - \gamma\frac{d\bm{a}(t)}{dt} = \bm{a}(t)\bm{J}_h(t)$ at every
$t \in I$. -/
theorem IsHBNODESecondOrderAdjoint.deriv_deriv_sub_smul_eq {γ : ℝ} {Jh : ℝ → E →L[ℝ] E}
    {a : ℝ → E →L[ℝ] ℝ} {I : Set ℝ} (ha : IsHBNODESecondOrderAdjoint γ Jh a I)
    {t : ℝ} (ht : t ∈ I) :
    deriv (deriv a) t - γ • deriv a t = (a t).comp (Jh t) := by
  have h2 := (ha t ht).2.deriv
  rw [h2, add_sub_cancel_left]

/-- **Adjoint equation for HBNODE**: viewing HBNODE
$\frac{d^2\bm{h}}{dt^2} + \gamma\frac{d\bm{h}}{dt} = f(\bm{h}(t), t, \theta)$ as a SONODE with
velocity Jacobian $\bm{J}_v(t) = -\gamma\bm{I}$ on any open time set `I`, the adjoint state
$\bm{a}(t)$ satisfies the second-order heavy ball ODE
$\frac{d^2\bm{a}(t)}{dt^2} - \gamma\frac{d\bm{a}(t)}{dt} =
\bm{a}(t)\frac{\partial f}{\partial \bm{h}}(\bm{h}(t), t, \theta)$ with the same damping parameter
$\gamma$. -/
theorem prop_adjoint_hbnode_second_order (γ : ℝ) (Jh : ℝ → E →L[ℝ] E)
    (ah a : ℝ → E →L[ℝ] ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hah : ∀ t ∈ I, HasDerivAt ah (-(a t).comp (Jh t)) t)
    (ha : ∀ t ∈ I, HasDerivAt a (-ah t + γ • a t) t) :
    IsHBNODESecondOrderAdjoint γ Jh a I ∧
      ∀ t ∈ I, deriv (deriv a) t - γ • deriv a t = (a t).comp (Jh t) := by
  have hMain : IsHBNODESecondOrderAdjoint γ Jh a I := by
    intro t ht
    refine ⟨(ha t ht).differentiableAt, ?_⟩
    have hJv : ∀ s, -(a s).comp (-γ • ContinuousLinearMap.id ℝ E) = γ • a s := fun s ↦ by
      ext x; simp
    have hav : ∀ s ∈ I, HasDerivAt a (-ah s - (a s).comp (-γ • ContinuousLinearMap.id ℝ E)) s := by
      intro s hs
      simpa only [sub_eq_add_neg, hJv s] using ha s hs
    have hd : HasDerivAt (fun s ↦ (a s).comp (-γ • ContinuousLinearMap.id ℝ E))
        (-(γ • deriv a t)) t := by
      have hfun : (fun s ↦ (a s).comp (-γ • ContinuousLinearMap.id ℝ E)) = -(γ • a) := by
        ext s x; simp
      rw [hfun]
      exact ((ha t ht).differentiableAt.hasDerivAt.const_smul γ).neg
    have hsonode := sonode_second_order_adjoint hI ht (hah t ht) hav hd
    rw [sub_neg_eq_add, add_comm] at hsonode
    exact hsonode
  exact ⟨hMain, fun t ht ↦ hMain.deriv_deriv_sub_smul_eq ht⟩

/-- Terminal conditions for the second-order HBNODE adjoint at $t = T$: when the loss $\mathcal{L}$
depends only on the terminal position state $\bm{h}(T)$ (so $\frac{d\mathcal{L}}{d\bm{v}_T} = 0$),
the terminal conditions are $\bm{a}(T) = 0$ and
$\frac{d\bm{a}}{dt}(T) = -\frac{d\mathcal{L}}{d\bm{h}_T}$. -/
theorem hbnode_second_order_adjoint_terminal (γ : ℝ) (ah a : ℝ → E →L[ℝ] ℝ)
    (dLh_T : E →L[ℝ] ℝ) (T : ℝ)
    (ha : HasDerivAt a (-ah T + γ • a T) T)
    (hahT : ah T = dLh_T) (haT : a T = 0) :
    a T = 0 ∧ deriv a T = -dLh_T := by
  refine ⟨haT, ?_⟩
  rw [ha.deriv, hahT, haT, smul_zero, add_zero]

/-- Time-reversed adjoint trajectory $\bm{b}(\tau) := \bm{a}(T - \tau)$ with backward time variable
$\tau = T - t$. -/
def timeReversedAdjoint (T : ℝ) (a : ℝ → E →L[ℝ] ℝ) (τ : ℝ) : E →L[ℝ] ℝ :=
  a (T - τ)

@[simp, grind =]
theorem timeReversedAdjoint_apply (T : ℝ) (a : ℝ → E →L[ℝ] ℝ) (τ : ℝ) :
    timeReversedAdjoint T a τ = a (T - τ) := by
  rfl

/-- First derivative of the time-reversed adjoint trajectory:
$\frac{d\bm{b}}{d\tau}(\tau) = -\frac{d\bm{a}}{dt}(T - \tau)$. -/
theorem hasDerivAt_timeReversedAdjoint (T : ℝ) {a : ℝ → E →L[ℝ] ℝ} {a' : E →L[ℝ] ℝ} {τ : ℝ}
    (ha : HasDerivAt a a' (T - τ)) :
    HasDerivAt (timeReversedAdjoint T a) (-a') τ := by
  have hsub := (hasDerivAt_const τ T).sub (hasDerivAt_id τ)
  rw [zero_sub] at hsub
  have hcomp := ha.scomp τ hsub
  rwa [neg_one_smul] at hcomp

/-- Pointwise first derivative of `timeReversedAdjoint T a`:
`deriv (timeReversedAdjoint T a) τ = -deriv a (T - τ)`. -/
theorem deriv_timeReversedAdjoint (T : ℝ) (a : ℝ → E →L[ℝ] ℝ) (τ : ℝ) :
    deriv (timeReversedAdjoint T a) τ = -deriv a (T - τ) := by
  by_cases ha : DifferentiableAt ℝ a (T - τ)
  · exact (hasDerivAt_timeReversedAdjoint T ha.hasDerivAt).deriv
  · have hnb : ¬DifferentiableAt ℝ (timeReversedAdjoint T a) τ := by
      intro hb
      apply ha
      have hτ : T - (T - τ) = τ := sub_sub_cancel T τ
      have hb' : HasDerivAt (timeReversedAdjoint T a) (deriv (timeReversedAdjoint T a) τ)
          (T - (T - τ)) := by
        rw [hτ]
        exact hb.hasDerivAt
      have hcomp := (hasDerivAt_timeReversedAdjoint T hb').differentiableAt
      have heq : timeReversedAdjoint T (timeReversedAdjoint T a) = a := by
        ext t x
        simp [timeReversedAdjoint]
      rwa [heq] at hcomp
    rw [deriv_zero_of_not_differentiableAt ha, deriv_zero_of_not_differentiableAt hnb, neg_zero]

/-- Pointwise second derivative of `timeReversedAdjoint T a`:
`deriv (deriv (timeReversedAdjoint T a)) τ = deriv (deriv a) (T - τ)`. -/
theorem deriv_deriv_timeReversedAdjoint (T : ℝ) (a : ℝ → E →L[ℝ] ℝ) (τ : ℝ) :
    deriv (deriv (timeReversedAdjoint T a)) τ = deriv (deriv a) (T - τ) := by
  have h1 : deriv (timeReversedAdjoint T a) = -timeReversedAdjoint T (deriv a) := by
    ext s x
    simp [deriv_timeReversedAdjoint, timeReversedAdjoint]
  rw [h1, deriv.neg, deriv_timeReversedAdjoint, neg_neg]

/-- **Time-reversed HBNODE adjoint equation**: under the backward-time substitution
$\tau = T - t$ and $\bm{b}(\tau) = \bm{a}(T - \tau)$, the second-order adjoint equation
$\frac{d^2\bm{a}}{dt^2}(T - \tau) - \gamma\frac{d\bm{a}}{dt}(T - \tau) =
\bm{a}(T - \tau)\bm{J}_h(T - \tau)$ is equivalent to the forward-damped heavy ball ODE
$\frac{d^2\bm{b}}{d\tau^2}(\tau) + \gamma\frac{d\bm{b}}{d\tau}(\tau) =
\bm{b}(\tau)\bm{J}_h(T - \tau)$ with the exact same damping parameter $+\gamma$. -/
theorem remark_adjoint_hbnode_time_reversed (γ T : ℝ) (Jh : ℝ → E →L[ℝ] E)
    (a : ℝ → E →L[ℝ] ℝ) (τ : ℝ) :
    deriv (deriv (timeReversedAdjoint T a)) τ + γ • deriv (timeReversedAdjoint T a) τ =
        (timeReversedAdjoint T a τ).comp (Jh (T - τ)) ↔
      deriv (deriv a) (T - τ) - γ • deriv a (T - τ) = (a (T - τ)).comp (Jh (T - τ)) := by
  rw [deriv_deriv_timeReversedAdjoint, deriv_timeReversedAdjoint, smul_neg, ← sub_eq_add_neg,
    timeReversedAdjoint_apply]

/-- Full `HasDerivAt` equivalence for Remark 1: `a` satisfies the second-order HBNODE adjoint
equation on `I` if and only if the time-reversed trajectory `b(τ) = a(T - τ)` satisfies the
forward-damped second-order heavy ball ODE
$\frac{d^2\bm{b}}{d\tau^2}(\tau) + \gamma\frac{d\bm{b}}{d\tau}(\tau) =
\bm{b}(\tau)\bm{J}_h(T - \tau)$ for all $\tau$ with $T - \tau \in I$. -/
theorem isHBNODESecondOrderAdjoint_iff_timeReversed (γ T : ℝ) (Jh : ℝ → E →L[ℝ] E)
    (a : ℝ → E →L[ℝ] ℝ) (I : Set ℝ) :
    IsHBNODESecondOrderAdjoint γ Jh a I ↔
      ∀ τ, T - τ ∈ I →
        DifferentiableAt ℝ (timeReversedAdjoint T a) τ ∧
          HasDerivAt (deriv (timeReversedAdjoint T a))
            (-γ • deriv (timeReversedAdjoint T a) τ +
              (timeReversedAdjoint T a τ).comp (Jh (T - τ))) τ := by
  have hderiv_eq : deriv (timeReversedAdjoint T a) = -timeReversedAdjoint T (deriv a) := by
    ext s x; simp [deriv_timeReversedAdjoint, timeReversedAdjoint]
  have hinv : timeReversedAdjoint T (timeReversedAdjoint T a) = a := by
    ext s x; simp [timeReversedAdjoint]
  constructor
  · intro h τ hτ
    obtain ⟨hdiff, h2⟩ := h (T - τ) hτ
    refine ⟨(hasDerivAt_timeReversedAdjoint T hdiff.hasDerivAt).differentiableAt, ?_⟩
    rw [hderiv_eq]
    have hcomp := (hasDerivAt_timeReversedAdjoint T h2).neg
    convert hcomp using 1
    simp [Pi.neg_apply, timeReversedAdjoint_apply, smul_neg, neg_smul]
  · intro h t ht
    have ht' : T - (T - t) ∈ I := by simpa using ht
    obtain ⟨hdiff, h2⟩ := h (T - t) ht'
    refine ⟨?_, ?_⟩
    · have h1 := (hasDerivAt_timeReversedAdjoint T hdiff.hasDerivAt).differentiableAt
      rwa [hinv] at h1
    · rw [hderiv_eq] at h2
      have h2' := h2.neg
      rw [neg_neg] at h2'
      have hcomp := hasDerivAt_timeReversedAdjoint T h2'
      have hinv' : timeReversedAdjoint T (timeReversedAdjoint T (deriv a)) = deriv a := by
        ext s x; simp [timeReversedAdjoint]
      rw [hinv'] at hcomp
      convert hcomp using 1
      simp [Pi.neg_apply, timeReversedAdjoint_apply, sub_sub_cancel, smul_neg, neg_smul]

/-! ### First-Order Coupled HBNODE Adjoint System -/

/-- A pair of covector trajectories `ah am : ℝ → E →L[ℝ] ℝ` satisfies the first-order coupled
HBNODE adjoint system with damping parameter `γ : ℝ` and state Jacobian `Jh : ℝ → E →L[ℝ] E` on
`I` if $\frac{d\bm{a}_{\bm{h}}}{dt}(t) = -\bm{a}_{\bm{m}}(t)\bm{J}_h(t)$ and
$\frac{d\bm{a}_{\bm{m}}}{dt}(t) = -\bm{a}_{\bm{h}}(t) + \gamma\bm{a}_{\bm{m}}(t)$ for all
$t \in I$. -/
def IsHBNODEFirstOrderAdjoint (γ : ℝ) (Jh : ℝ → E →L[ℝ] E) (ah am : ℝ → E →L[ℝ] ℝ)
    (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt ah (-(am t).comp (Jh t)) t ∧
    HasDerivAt am (-ah t + γ • am t) t

@[simp, grind =]
theorem isHBNODEFirstOrderAdjoint_iff (γ : ℝ) (Jh : ℝ → E →L[ℝ] E) (ah am : ℝ → E →L[ℝ] ℝ)
    (I : Set ℝ) :
    IsHBNODEFirstOrderAdjoint γ Jh ah am I ↔
      ∀ t ∈ I, HasDerivAt ah (-(am t).comp (Jh t)) t ∧
        HasDerivAt am (-ah t + γ • am t) t := by
  rfl

/-- The coupled first-order HBNODE block Jacobian operator
$\begin{bmatrix} \bm{0} & \bm{I} \\ \bm{J}_h & -\gamma\bm{I} \end{bmatrix}$ on `E × E`. -/
def hbnodeBlockJacobian (γ : ℝ) (Jh : E →L[ℝ] E) : (E × E) →L[ℝ] (E × E) :=
  sonodeBlockJacobian Jh (-γ • ContinuousLinearMap.id ℝ E)

@[simp, grind =]
theorem hbnodeBlockJacobian_apply (γ : ℝ) (Jh : E →L[ℝ] E) (z : E × E) :
    hbnodeBlockJacobian γ Jh z = (z.2, Jh z.1 - γ • z.2) := by
  simp [hbnodeBlockJacobian, sonodeBlockJacobian, sub_eq_add_neg]

/-- The Fréchet derivative of the coupled first-order HBNODE vector field
`(h, m) ↦ (m, -γ • m + f h)` at `(h, m)` is `hbnodeBlockJacobian γ Jh` whenever `f` has Fréchet
derivative `Jh` at `h`. -/
theorem hasFDerivAt_hbnodeVectorField (γ : ℝ) {f : E → E} {Jh : E →L[ℝ] E} {h m : E}
    (hf : HasFDerivAt f Jh h) :
    HasFDerivAt (fun z : E × E ↦ (z.2, -γ • z.2 + f z.1))
      (hbnodeBlockJacobian γ Jh) (h, m) := by
  let L : (E × E) →L[ℝ] E := (-γ • ContinuousLinearMap.id ℝ E).comp (ContinuousLinearMap.snd ℝ E E)
  have h1 : HasFDerivAt (fun z : E × E ↦ -γ • z.2) L (h, m) :=
    (L.hasFDerivAt (x := (h, m))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp [L, neg_smul])
  have h2 : HasFDerivAt (fun z : E × E ↦ f z.1)
      (Jh.comp (ContinuousLinearMap.fst ℝ E E)) (h, m) :=
    hf.comp (h, m) (ContinuousLinearMap.fst ℝ E E).hasFDerivAt
  have hsum : HasFDerivAt (fun z : E × E ↦ -γ • z.2 + f z.1)
      (Jh.comp (ContinuousLinearMap.fst ℝ E E) + L) (h, m) := by
    rw [add_comm]
    exact h1.add h2
  exact hasFDerivAt_sonodeVectorField (f := fun h m ↦ -γ • m + f h) hsum

/-- **Adjoint equations for the first-order HBNODE system**: the joint covector trajectory
`t ↦ pairCovector (ah t) (am t)` satisfies the vector adjoint ODE with block Jacobian
`hbnodeBlockJacobian γ (Jh t)` on `I` if and only if `(ah, am)` satisfies the coupled first-order
HBNODE adjoint system `IsHBNODEFirstOrderAdjoint γ Jh ah am I`. -/
theorem prop_adjoint_hbnode_first_order (γ : ℝ) (Jh : ℝ → E →L[ℝ] E)
    (ah am : ℝ → E →L[ℝ] ℝ) (I : Set ℝ) :
    IsVectorAdjointSolution (fun t ↦ hbnodeBlockJacobian γ (Jh t))
        (fun t ↦ pairCovector (ah t) (am t)) I ↔
      IsHBNODEFirstOrderAdjoint γ Jh ah am I := by
  simp only [IsVectorAdjointSolution, IsHBNODEFirstOrderAdjoint, hbnodeBlockJacobian]
  refine forall₂_congr fun t _ ↦ ?_
  rw [sonode_block_adjoint_iff (Jv := fun _ ↦ -γ • ContinuousLinearMap.id ℝ E)]
  refine and_congr_right' ?_
  have hγ : -(am t).comp (-γ • ContinuousLinearMap.id ℝ E) = γ • am t := by
    ext x; simp
  rw [sub_eq_add_neg, hγ]

/-- **First-order HBNODE adjoint as a heavy ball ODE system**: if `(ah, am)` satisfies the
first-order HBNODE adjoint system on an open set `I`, then setting $\tilde{\bm{a}}_{\bm{m}}(t) :=
\frac{d\bm{a}_{\bm{m}}}{dt}(t)$ yields, for every $t \in I$:
1. the linear combination $\bm{a}_{\bm{h}}(t) = \gamma\bm{a}_{\bm{m}}(t) -
   \tilde{\bm{a}}_{\bm{m}}(t)$, and
2. the first-order heavy ball ODE system
   $\frac{d\bm{a}_{\bm{m}}}{dt}(t) = \tilde{\bm{a}}_{\bm{m}}(t)$,
   $\frac{d\tilde{\bm{a}}_{\bm{m}}}{dt}(t) =
   \bm{a}_{\bm{m}}(t)\bm{J}_h(t) + \gamma\tilde{\bm{a}}_{\bm{m}}(t)$. -/
theorem remark_adjoint_hbnode_first_order (γ : ℝ) (Jh : ℝ → E →L[ℝ] E)
    (ah am : ℝ → E →L[ℝ] ℝ) {I : Set ℝ} (hI : IsOpen I)
    (h : IsHBNODEFirstOrderAdjoint γ Jh ah am I) :
    (∀ t ∈ I, ah t = γ • am t - deriv am t) ∧
      (∀ t ∈ I, HasDerivAt am (deriv am t) t ∧
        HasDerivAt (deriv am) ((am t).comp (Jh t) + γ • deriv am t) t) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [(h t ht).2.deriv]
    abel
  · refine ⟨(h t ht).2.differentiableAt.hasDerivAt, ?_⟩
    have heq : deriv am =ᶠ[nhds t] (-ah + γ • am) := by
      filter_upwards [hI.mem_nhds ht] with s hs
      exact (h s hs).2.deriv
    have h1 : HasDerivAt (-ah) ((am t).comp (Jh t)) t := by
      simpa only [neg_neg] using (h t ht).1.neg
    have h2 : HasDerivAt (γ • am) (γ • deriv am t) t :=
      (h t ht).2.differentiableAt.hasDerivAt.const_smul γ
    exact (h1.add h2).congr_of_eventuallyEq heq

/-- Converse of the first-order HBNODE momentum decomposition: if `(am, amTilde)` satisfies the
first-order heavy ball ODE system
$\frac{d\bm{a}_{\bm{m}}}{dt} = \tilde{\bm{a}}_{\bm{m}}$ and
$\frac{d\tilde{\bm{a}}_{\bm{m}}}{dt} = \bm{a}_{\bm{m}}\bm{J}_h + \gamma\tilde{\bm{a}}_{\bm{m}}$,
then defining $\bm{a}_{\bm{h}}(t) := \gamma\bm{a}_{\bm{m}}(t) - \tilde{\bm{a}}_{\bm{m}}(t)$ yields
a solution of `IsHBNODEFirstOrderAdjoint γ Jh ah am I`. -/
theorem isHBNODEFirstOrderAdjoint_of_momentum_system (γ : ℝ) (Jh : ℝ → E →L[ℝ] E)
    (am amTilde : ℝ → E →L[ℝ] ℝ) (I : Set ℝ)
    (ham : ∀ t ∈ I, HasDerivAt am (amTilde t) t)
    (hTilde : ∀ t ∈ I, HasDerivAt amTilde ((am t).comp (Jh t) + γ • amTilde t) t) :
    IsHBNODEFirstOrderAdjoint γ Jh (fun t ↦ γ • am t - amTilde t) am I := by
  intro t ht
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (γ • am) (γ • amTilde t) t := (ham t ht).const_smul γ
    have h2 := h1.sub (hTilde t ht)
    have heq : γ • amTilde t - ((am t).comp (Jh t) + γ • amTilde t) =
        -(am t).comp (Jh t) := by
      abel
    rwa [heq] at h2
  · have heq : -(γ • am t - amTilde t) + γ • am t = amTilde t := by
      abel
    rw [heq]
    exact ham t ht

/-! ### Generalized Heavy Ball Neural ODE (GHBNODE) Adjoint Sensitivity Equations -/

/-- A pair of covector trajectories `ah am : ℝ → E →L[ℝ] ℝ` satisfies the first-order coupled
GHBNODE adjoint system with damping parameter `γ : ℝ`, skip-connection parameter `ξ : ℝ`,
activation Jacobian `Jσ : ℝ → E →L[ℝ] E` (representing $\sigma'(\bm{m}(t))$), and state Jacobian
`Jh : ℝ → E →L[ℝ] E` on `I` if
$\frac{d\bm{a}_{\bm{h}}}{dt}(t) = -\bm{a}_{\bm{m}}(t)(\bm{J}_h(t) - \xi\bm{I})$ and
$\frac{d\bm{a}_{\bm{m}}}{dt}(t) = -\bm{a}_{\bm{h}}(t)\bm{J}_\sigma(t) + \gamma\bm{a}_{\bm{m}}(t)$
for all $t \in I$. -/
def IsGHBNODEAdjoint (γ ξ : ℝ) (Jσ Jh : ℝ → E →L[ℝ] E) (ah am : ℝ → E →L[ℝ] ℝ)
    (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt ah (-(am t).comp (Jh t - ξ • ContinuousLinearMap.id ℝ E)) t ∧
    HasDerivAt am (-(ah t).comp (Jσ t) + γ • am t) t

@[simp, grind =]
theorem isGHBNODEAdjoint_iff (γ ξ : ℝ) (Jσ Jh : ℝ → E →L[ℝ] E) (ah am : ℝ → E →L[ℝ] ℝ)
    (I : Set ℝ) :
    IsGHBNODEAdjoint γ ξ Jσ Jh ah am I ↔
      ∀ t ∈ I, HasDerivAt ah (-(am t).comp (Jh t - ξ • ContinuousLinearMap.id ℝ E)) t ∧
        HasDerivAt am (-(ah t).comp (Jσ t) + γ • am t) t := by
  rfl

/-- The coupled first-order GHBNODE block Jacobian operator
$\begin{bmatrix} \bm{0} & \sigma'(\bm{m}) \\ \bm{J}_h - \xi\bm{I} & -\gamma\bm{I} \end{bmatrix}$
on `E × E`. -/
def ghbnodeBlockJacobian (γ ξ : ℝ) (Jσ Jh : E →L[ℝ] E) : (E × E) →L[ℝ] (E × E) :=
  ContinuousLinearMap.prod
    (Jσ.comp (ContinuousLinearMap.snd ℝ E E))
    ((Jh - ξ • ContinuousLinearMap.id ℝ E).comp (ContinuousLinearMap.fst ℝ E E) +
      (-γ • ContinuousLinearMap.id ℝ E).comp (ContinuousLinearMap.snd ℝ E E))

@[simp, grind =]
theorem ghbnodeBlockJacobian_apply (γ ξ : ℝ) (Jσ Jh : E →L[ℝ] E) (z : E × E) :
    ghbnodeBlockJacobian γ ξ Jσ Jh z =
      (Jσ z.2, (Jh - ξ • ContinuousLinearMap.id ℝ E) z.1 - γ • z.2) := by
  simp [ghbnodeBlockJacobian, sub_eq_add_neg]

/-- The Fréchet derivative of the coupled first-order GHBNODE vector field
`(h, m) ↦ (σ m, -γ • m + f h - ξ • h)` at `(h, m)` is `ghbnodeBlockJacobian γ ξ Jσ Jh` whenever
`σ` has Fréchet derivative `Jσ` at `m` and `f` has Fréchet derivative `Jh` at `h`. -/
theorem hasFDerivAt_ghbnodeVectorField (γ ξ : ℝ) {σ f : E → E} {Jσ Jh : E →L[ℝ] E} {h m : E}
    (hσ : HasFDerivAt σ Jσ m) (hf : HasFDerivAt f Jh h) :
    HasFDerivAt (fun z : E × E ↦ (σ z.2, -γ • z.2 + f z.1 - ξ • z.1))
      (ghbnodeBlockJacobian γ ξ Jσ Jh) (h, m) := by
  let Lγ : (E × E) →L[ℝ] E := (-γ • ContinuousLinearMap.id ℝ E).comp (ContinuousLinearMap.snd ℝ E E)
  let Lξ : (E × E) →L[ℝ] E := (ξ • ContinuousLinearMap.id ℝ E).comp (ContinuousLinearMap.fst ℝ E E)
  have hfst : HasFDerivAt (fun z : E × E ↦ σ z.2)
      (Jσ.comp (ContinuousLinearMap.snd ℝ E E)) (h, m) :=
    hσ.comp (h, m) (ContinuousLinearMap.snd ℝ E E).hasFDerivAt
  have hm : HasFDerivAt (fun z : E × E ↦ -γ • z.2) Lγ (h, m) :=
    (Lγ.hasFDerivAt (x := (h, m))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp [Lγ, neg_smul])
  have hf' : HasFDerivAt (fun z : E × E ↦ f z.1)
      (Jh.comp (ContinuousLinearMap.fst ℝ E E)) (h, m) :=
    hf.comp (h, m) (ContinuousLinearMap.fst ℝ E E).hasFDerivAt
  have hξ : HasFDerivAt (fun z : E × E ↦ ξ • z.1) Lξ (h, m) :=
    (Lξ.hasFDerivAt (x := (h, m))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp [Lξ])
  have hsnd := (hm.add hf').sub hξ
  have hlin : Lγ + Jh.comp (ContinuousLinearMap.fst ℝ E E) - Lξ =
      (Jh - ξ • ContinuousLinearMap.id ℝ E).comp (ContinuousLinearMap.fst ℝ E E) + Lγ := by
    apply ContinuousLinearMap.ext
    intro z
    simp [Lγ, Lξ, sub_eq_add_neg]
    abel
  rw [hlin] at hsnd
  exact hfst.prodMk hsnd

/-- Action of the negative GHBNODE block Jacobian on a joint covector `pairCovector ah am`:
$-\begin{bmatrix} \bm{a}_{\bm{h}} & \bm{a}_{\bm{m}} \end{bmatrix}
\begin{bmatrix} \bm{0} & \bm{J}_\sigma \\ \bm{J}_h - \xi\bm{I} & -\gamma\bm{I} \end{bmatrix} =
\begin{bmatrix} -\bm{a}_{\bm{m}}(\bm{J}_h - \xi\bm{I}) &
-\bm{a}_{\bm{h}}\bm{J}_\sigma + \gamma\bm{a}_{\bm{m}} \end{bmatrix}$. -/
@[simp, grind =]
theorem neg_pairCovector_comp_ghbnodeBlockJacobian (γ ξ : ℝ) (Jσ Jh : E →L[ℝ] E)
    (ah am : E →L[ℝ] ℝ) :
    -(pairCovector ah am).comp (ghbnodeBlockJacobian γ ξ Jσ Jh) =
      pairCovector (-am.comp (Jh - ξ • ContinuousLinearMap.id ℝ E))
        (-ah.comp Jσ + γ • am) := by
  ext x <;> simp [pairCovector, ghbnodeBlockJacobian]
  ring

/-- **Adjoint equations for GHBNODEs**: the joint covector trajectory
`t ↦ pairCovector (ah t) (am t)` satisfies the vector adjoint ODE with block Jacobian
`ghbnodeBlockJacobian γ ξ (Jσ t) (Jh t)` on `I` if and only if `(ah, am)` satisfies the coupled
first-order GHBNODE adjoint system `IsGHBNODEAdjoint γ ξ Jσ Jh ah am I`. -/
theorem prop_adjoint_ghbnode (γ ξ : ℝ) (Jσ Jh : ℝ → E →L[ℝ] E)
    (ah am : ℝ → E →L[ℝ] ℝ) (I : Set ℝ) :
    IsVectorAdjointSolution (fun t ↦ ghbnodeBlockJacobian γ ξ (Jσ t) (Jh t))
        (fun t ↦ pairCovector (ah t) (am t)) I ↔
      IsGHBNODEAdjoint γ ξ Jσ Jh ah am I := by
  simp only [IsVectorAdjointSolution, IsGHBNODEAdjoint,
    neg_pairCovector_comp_ghbnodeBlockJacobian, hasDerivAt_pairCovector_iff]

/-- When the skip-connection residual weight vanishes ($\xi = 0$) and the gating activation is the
identity ($\sigma'(\bm{m}) = \bm{I}$), the GHBNODE block Jacobian reduces to the HBNODE block
Jacobian. -/
@[simp, grind =]
theorem ghbnodeBlockJacobian_zero_id (γ : ℝ) (Jh : E →L[ℝ] E) :
    ghbnodeBlockJacobian γ 0 (ContinuousLinearMap.id ℝ E) Jh = hbnodeBlockJacobian γ Jh := by
  ext x <;> simp [ghbnodeBlockJacobian, hbnodeBlockJacobian, sonodeBlockJacobian]

/-- Specializing GHBNODE to $\xi = 0$ and $\sigma'(\bm{m}(t)) = \bm{I}_E$ recovers the first-order
HBNODE adjoint system. -/
theorem isGHBNODEAdjoint_zero_id_iff_isHBNODEFirstOrderAdjoint (γ : ℝ)
    (Jh : ℝ → E →L[ℝ] E) (ah am : ℝ → E →L[ℝ] ℝ) (I : Set ℝ) :
    IsGHBNODEAdjoint γ 0 (fun _ ↦ ContinuousLinearMap.id ℝ E) Jh ah am I ↔
      IsHBNODEFirstOrderAdjoint γ Jh ah am I := by
  simp [IsGHBNODEAdjoint, IsHBNODEFirstOrderAdjoint]

/-! ### Non-Degenerate Intended-Domain Witness: Linear Heavy Ball Neural ODE -/

/-- In a normed space `E` equipped with a nonzero continuous linear functional `ℓ : E →L[ℝ] ℝ`,
the exponential mode $\bm{a}_{\bm{m}}(t) = e^{\mu t}\ell$ and
$\bm{a}_{\bm{h}}(t) = (\gamma - \mu)e^{\mu t}\ell$ with characteristic root $\mu$
satisfying $\mu^2 - \gamma\mu = \kappa$ provides a concrete non-degenerate solution of
both the first-order and second-order HBNODE adjoint equations for the linear vector field
$f(\bm{h}) = \kappa\bm{h}$ ($\bm{J}_h(t) = \kappa\bm{I}_E$), as well as the GHBNODE adjoint
equation when $\kappa = c - \xi$ and $\bm{J}_\sigma(t) = \bm{I}_E$. -/
theorem linearMode_isHBNODEFirstOrderAdjoint (γ κ μ : ℝ) (hchar : μ ^ 2 - γ * μ = κ)
    (ℓ : E →L[ℝ] ℝ) :
    IsHBNODEFirstOrderAdjoint γ (fun _ ↦ κ • ContinuousLinearMap.id ℝ E)
      (fun t ↦ ((γ - μ) * Real.exp (μ * t)) • ℓ)
      (fun t ↦ Real.exp (μ * t) • ℓ) Set.univ := by
  intro t _
  have hexp : HasDerivAt (fun s ↦ Real.exp (μ * s)) (μ * Real.exp (μ * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ μ * s) μ t := by
      simpa using (hasDerivAt_id t).const_mul μ
    simpa [mul_comm] using hlin.exp
  refine ⟨?_, ?_⟩
  · have hscalar : HasDerivAt (fun s ↦ (γ - μ) * Real.exp (μ * s))
        ((γ - μ) * (μ * Real.exp (μ * t))) t := hexp.const_mul (γ - μ)
    have hsmul := hscalar.smul_const ℓ
    have heq : ((γ - μ) * (μ * Real.exp (μ * t))) • ℓ =
        -(Real.exp (μ * t) • ℓ).comp (κ • ContinuousLinearMap.id ℝ E) := by
      ext x
      have hκ : -κ = (γ - μ) * μ := by
        linarith [hchar]
      simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_smulₛₗ, RingHom.id_apply,
        ContinuousLinearMap.comp_id, neg_apply]
      calc
        (γ - μ) * (μ * Real.exp (μ * t)) * ℓ x
          = Real.exp (μ * t) * ((γ - μ) * μ) * ℓ x := by ring
        _ = Real.exp (μ * t) * (-κ) * ℓ x := by rw [← hκ]
        _ = -(κ * (Real.exp (μ * t) * ℓ x)) := by ring
    rwa [heq] at hsmul
  · have hsmul := hexp.smul_const ℓ
    have heq : (μ * Real.exp (μ * t)) • ℓ =
        -(((γ - μ) * Real.exp (μ * t)) • ℓ) + γ • (Real.exp (μ * t) • ℓ) := by
      ext x
      simp [smul_eq_mul]
      ring
    rwa [heq] at hsmul

/-- The exponential mode $\bm{a}(t) = e^{\mu t}\ell$ with $\mu^2 - \gamma\mu = \kappa$
is a non-zero solution of the second-order HBNODE adjoint equation on any space with $\ell \neq 0$,
and also satisfies the GHBNODE adjoint system for $\bm{J}_h(t) = (\kappa + \xi)\bm{I}_E$ and
$\bm{J}_\sigma(t) = \bm{I}_E$. -/
theorem linearMode_isHBNODESecondOrderAdjoint_and_isGHBNODEAdjoint
    (γ κ ξ μ : ℝ) (hchar : μ ^ 2 - γ * μ = κ) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) :
    IsHBNODESecondOrderAdjoint γ (fun _ ↦ κ • ContinuousLinearMap.id ℝ E)
        (fun t ↦ Real.exp (μ * t) • ℓ) Set.univ ∧
      IsGHBNODEAdjoint γ ξ (fun _ ↦ ContinuousLinearMap.id ℝ E)
        (fun _ ↦ (κ + ξ) • ContinuousLinearMap.id ℝ E)
        (fun t ↦ ((γ - μ) * Real.exp (μ * t)) • ℓ)
        (fun t ↦ Real.exp (μ * t) • ℓ) Set.univ ∧
      (fun t : ℝ ↦ Real.exp (μ * t) • ℓ) 0 ≠ 0 := by
  have h1st := linearMode_isHBNODEFirstOrderAdjoint γ κ μ hchar ℓ
  have h2nd := (prop_adjoint_hbnode_second_order γ
    (fun _ ↦ κ • ContinuousLinearMap.id ℝ E)
    (fun t ↦ ((γ - μ) * Real.exp (μ * t)) • ℓ)
    (fun t ↦ Real.exp (μ * t) • ℓ) isOpen_univ
    (fun t ht ↦ (h1st t ht).1)
    (fun s hs ↦ (h1st s hs).2)).1
  refine ⟨h2nd, ?_, ?_⟩
  · intro t ht
    have hsub : (κ + ξ) • ContinuousLinearMap.id ℝ E - ξ • ContinuousLinearMap.id ℝ E =
        κ • ContinuousLinearMap.id ℝ E := by
      rw [← sub_smul, add_sub_cancel_right]
    rw [hsub, ContinuousLinearMap.comp_id]
    exact h1st t ht
  · simpa using hℓ

/-- Counterexample showing that for a time-varying state Jacobian $\bm{J}_h(t)$, the position
adjoint $\bm{a}_{\bm{h}} = \partial\mathcal{L}/\partial\bm{h}$ does not satisfy the second-order
HBNODE adjoint equation `\eqref{eq:adjoint-HBNODE-2nd}`, whereas the momentum adjoint
$\bm{a}_{\bm{m}} = \partial\mathcal{L}/\partial\bm{m}$ (used in Appendix B.1) does satisfy it.
On $E = \mathbb{R}$ with $\gamma = 0$ and the smooth bounded Jacobian
$\bm{J}_h(t) = \frac{6}{1 + t^2}\bm{I}$, the exact first-order HBNODE adjoint pair
$\bm{a}_{\bm{h}}(t) = (-1 - 3 t^2)\,\mathrm{id}$, $\bm{a}_{\bm{m}}(t) = (t + t^3)\,\mathrm{id}$
satisfies the terminal conditions $\bm{a}_{\bm{m}}(0) = 0$ and
$\bm{a}_{\bm{m}}'(0) = -\bm{a}_{\bm{h}}(0) = \mathrm{id}$ (for a loss depending only on
$\bm{h}(0)$), and $\bm{a}_{\bm{m}}$ satisfies `IsHBNODESecondOrderAdjoint`, yet $\bm{a}_{\bm{h}}$
violates `\eqref{eq:adjoint-HBNODE-2nd}` at $t = 1$ ($-6 \neq -12$). -/
theorem prop_adjoint_hbnode_second_order_position_adjoint_counterexample :
    let Jh : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ (6 / (1 + t ^ 2)) • ContinuousLinearMap.id ℝ ℝ
    let ah : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ (-1 - 3 * t ^ 2) • ContinuousLinearMap.id ℝ ℝ
    let am : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ (t + t ^ 3) • ContinuousLinearMap.id ℝ ℝ
    IsHBNODEFirstOrderAdjoint 0 Jh ah am Set.univ ∧
      am 0 = 0 ∧ deriv am 0 = -ah 0 ∧
      IsHBNODESecondOrderAdjoint 0 Jh am Set.univ ∧
      ¬ IsHBNODESecondOrderAdjoint 0 Jh ah Set.univ := by
  intro Jh ah am
  have hah_deriv : ∀ t : ℝ, HasDerivAt ah ((-6 * t) • ContinuousLinearMap.id ℝ ℝ) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ -1 - 3 * s ^ 2) (-6 * t) t := by
      have hp := (hasDerivAt_pow 2 t).const_mul (3 : ℝ)
      have hs := (hasDerivAt_const t (-1 : ℝ)).sub hp
      convert hs using 1
      ring
    exact h1.smul_const (ContinuousLinearMap.id ℝ ℝ)
  have ham_deriv : ∀ t : ℝ, HasDerivAt am ((1 + 3 * t ^ 2) • ContinuousLinearMap.id ℝ ℝ) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s + s ^ 3) (1 + 3 * t ^ 2) t := by
      have hs := (hasDerivAt_id' t).fun_add (hasDerivAt_pow 3 t)
      simpa using hs
    exact h1.smul_const (ContinuousLinearMap.id ℝ ℝ)
  have h1st : IsHBNODEFirstOrderAdjoint 0 Jh ah am Set.univ := by
    intro t _
    refine ⟨?_, ?_⟩
    · convert hah_deriv t using 1
      ext
      have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
      simp only [am, Jh, neg_apply, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      field_simp [hpos]
    · convert ham_deriv t using 1
      ext
      simp only [ah, am, zero_smul, add_zero, neg_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
  have ham0 : am 0 = 0 := by
    ext; simp [am]
  have hdam0 : deriv am 0 = -ah 0 := by
    rw [(ham_deriv 0).deriv]
    ext; simp [ah]
  have ham2nd : IsHBNODESecondOrderAdjoint 0 Jh am Set.univ :=
    (prop_adjoint_hbnode_second_order 0 Jh ah am isOpen_univ
      (fun t ht ↦ (h1st t ht).1) (fun t ht ↦ (h1st t ht).2)).1
  have hnot : ¬ IsHBNODESecondOrderAdjoint 0 Jh ah Set.univ := by
    intro h2
    have hderiv_ah : deriv ah = fun s ↦ (-6 * s) • ContinuousLinearMap.id ℝ ℝ :=
      funext fun s ↦ (hah_deriv s).deriv
    have hdd : HasDerivAt (deriv ah) ((-6 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 1 := by
      rw [hderiv_ah]
      have hlin : HasDerivAt (fun s : ℝ ↦ -6 * s) (-6 : ℝ) 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).const_mul (-6 : ℝ)
      exact hlin.smul_const (ContinuousLinearMap.id ℝ ℝ)
    have heq := (h2 1 (Set.mem_univ 1)).2.unique hdd
    have hval := congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) heq
    simp only [zero_smul, zero_add, ah, Jh, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul] at hval
    norm_num at hval
  exact ⟨h1st, ham0, hdam0, ham2nd, hnot⟩

end Papers.arxiv_2110_04840
