module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Pushpak Nandanoori, Subhrajit Sinha,
   Enoch Yeung, "Data-Driven Operator Theoretic Methods for Phase Space Learning and Analysis",
   arXiv:2106.15678v1, https://arxiv.org/abs/2106.15678v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Topology.Homeomorph.Conjugacy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2106_15678.Defs
public import Papers.arxiv_2106_15678.TopologicalConjugacy

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Nonlinear Planar Dynamical Systems, Symmetry Stitching, and Conjugate Koopman Case Studies

This module formalizes Section 6 (*Simulation Study*) of Sai Pushpak Nandanoori, Subhrajit Sinha,
and Enoch Yeung, *Data-Driven Operator Theoretic Methods for Phase Space Learning and Analysis*
(`arXiv:2106.15678v1`), under standard Lean axioms:

1. **Bistable genetic toggle switch** (`Sections/Simulations.tex`, Subsection 6.1): `ℤ/2ℤ` swap
   equivariance and unique positive symmetric equilibrium for general symmetric parameters; exact
   asymmetry and non-exactness of `(2, 16/100)` for the preprint's numerical parameters
   `(1, 1, 1/2, 1/2, 355/100, 353/100)` (`toggleSwitchField_paper_params_not_symmetric`); exact
   rational bistability `(2, 1/2)` and `(1/2, 2)`, Hurwitz local exponential decay, and separatrix
   invariance for the symmetric Hill-2 specialization `(5/2, 5/2, 1, 1, 2, 2)`; and reflective
   conjugation / `Matrix.blockDiagonal'` structure of the reported 4-decimal DMD matrices.
2. **Second-order bilinear-quadratic system** (`Sections/Simulations.tex`, Subsection 6.2):
   equilibrium classification `(0, 0)`, `(±√2, 1)`, saddle instability and stable manifold at
   `(0, 0)`, Hurwitz local exponential decay at `(±√2, 1)`, invariant half-planes, and reflective
   conjugation / `Matrix.blockDiagonal'` structure of the reported 4-decimal DMD matrices.
3. **Topologically conjugate planar nonlinear systems** (`Sections/Simulations.tex`, Subsection
   6.3): parabolic homeomorphism `h(y) = (y₁, y₂ - y₁²)`, exact ODE flows and step-`Δ` conjugacy,
   dictionaries `Θ` and `Ψ = Θ ∘ h⁻¹`, zero `koopmanPredError`, closed-form `edmdSnapshotOperator`
   recovery, unique Koopman modes, and half-plane stitching.

## Main declarations

- `Papers.arxiv_2106_15678.toggleSwitchField_existsUnique_symmetric_equilibrium`,
  `Papers.arxiv_2106_15678.toggleSwitchField_paper_params_not_symmetric`,
  `Papers.arxiv_2106_15678.toggleSwitchField_localExpDecay`,
  `Papers.arxiv_2106_15678.toggleSwitchField_quadratic_separatrix_invariance`,
  `Papers.arxiv_2106_15678.toggleSwitchDmdLeft_eq_conj`
- `Papers.arxiv_2106_15678.heartField_eq_zero_iff`,
  `Papers.arxiv_2106_15678.heartField_origin_saddle`,
  `Papers.arxiv_2106_15678.heartField_origin_unstable`,
  `Papers.arxiv_2106_15678.heartField_localExpDecay`,
  `Papers.arxiv_2106_15678.heartField_halfPlane_invariance`
- `Papers.arxiv_2106_15678.parabolicHomeomorph_isTopologicalConjugacy`,
  `Papers.arxiv_2106_15678.tcNonlinearFlow_isKoopmanInvariantOn`,
  `Papers.arxiv_2106_15678.tcPsi_edmdSnapshotOperator_sample_eq_koopmanMatrix`,
  `Papers.arxiv_2106_15678.tcPsi_linearIndependent_and_modeExpansion`,
  `Papers.arxiv_2106_15678.tcNonlinearFlow_stitched_halfPlanes_isKoopmanInvariantOn`

## Source correspondence

- `Sections/Simulations.tex:10-136` (`\label{eq:bistable_toggle_switch}`): `toggleSwitchField`,
  `toggleSwitchField_eq_of_nonneg`, `toggleSwitchSwap`, `toggleSwitchSwapMatrix`,
  `toggleSwitchField_swap`, `toggleSwitchField_paper_params_not_symmetric`,
  `toggleSwitchField_existsUnique_symmetric_equilibrium`,
  `toggleSwitchEqRight`, `toggleSwitchEqLeft`, `toggleSwitchField_bistable_equilibria`,
  `toggleSwitchJacobianRight`, `toggleSwitchJacobianLeft`, `toggleSwitchJacobian_hurwitz`,
  `toggleSwitchField_localExpDecay`, `toggleSwitchField_quadratic_separatrix_invariance`,
  `toggleSwitchDmdRight`, `toggleSwitchDmdLeft`, `toggleSwitchStitchedDmd`,
  `toggleSwitchDmdLeft_eq_conj`.
- `Sections/Simulations.tex:154-262` (`\label{eq:heart_dyn_system}`): `heartField`,
  `heartSystemEqOrigin`, `heartSystemEqRight`, `heartSystemEqLeft`, `heartField_eq_zero_iff`,
  `heartSystemJacobianOrigin`, `heartField_origin_saddle`, `heartField_origin_unstable`,
  `heartSystemJacobianRight`, `heartSystemJacobianLeft`, `heartSystemJacobian_hurwitz`,
  `heartField_localExpDecay`, `heartSystemReflect`, `heartSystemReflectMatrix`,
  `heartField_reflect`, `heartField_halfPlane_invariance`, `heartSystemDmdRight`,
  `heartSystemDmdLeft`, `heartSystemStitchedDmd`, `heartSystemDmdLeft_eq_conj`.
- `Sections/Simulations.tex:264-343` (`\label{eq:homeomorphic_function}`, `\label{eq:obsvs_psi}`,
  `\label{eq:obsvs_theta}`): `tcNonlinearField`, `tcLinearField`, `parabolicHomeomorph`,
  `parabolicHomeomorph_apply`, `parabolicHomeomorph_symm_apply`, `tcLinearFlow`, `tcNonlinearFlow`,
  `tcLinearFlow_hasDerivAt`, `tcNonlinearFlow_hasDerivAt`,
  `parabolicHomeomorph_isTopologicalConjugacy`, `tcTheta`, `tcPsi`, `tcPsi_pullback_eq`,
  `tcLinearKoopmanMatrix`, `tcLinearFlow_isKoopmanInvariantOn`,
  `tcNonlinearFlow_isKoopmanInvariantOn`, `tcNonlinearFlow_koopmanPredError_eq_zero`,
  `tcPsi_edmdSnapshotOperator_eq_tcTheta`, `tcLinearSampleSnapshots`,
  `tcPsi_edmdSnapshotOperator_sample_eq_koopmanMatrix`,
  `tcPsi_linearIndependent_and_modeExpansion`,
  `tcNonlinearFlow_stitched_halfPlanes_isKoopmanInvariantOn`.

## Formalization Notes

- `Sections/Simulations.tex:30, 36, 110` (`\label{eq:bistable_toggle_switch}`):
  the preprint selects $(\alpha_1, \alpha_2, \kappa_1, \kappa_2, \beta, \gamma) =
  (1, 1, 0.5, 0.5, 3.55, 3.53)$ and states approximate equilibria $(2, 0.16), (0.16, 2)$ while
  treating $\{x_1 > x_2\}$ and $\{x_1 < x_2\}$ as reflectively symmetric across $x_1 = x_2$;
  because $\beta \neq \gamma$, exact $\mathbb{Z}/2\mathbb{Z}$ swap equivariance fails and
  $(2, 0.16)$ is not an exact equilibrium (`toggleSwitchField_paper_params_not_symmetric`).
  Exact bistable equilibrium and local-stability proofs are carried out for the symmetric Hill-2
  specialization $(5/2, 5/2, 1, 1, 2, 2)$ with exact rational equilibria $(2, 1/2), (1/2, 2)$,
  while `toggleSwitchDmdRight`/`Left` (and `heartSystemDmdRight`/`Left` in Subsection 6.2) record
  the 4-decimal empirical matrices reported in `Simulations.tex:116, 122, 244, 252` (where
  $\Delta t$ and snapshot grids are omitted in the source). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2106_15678

open Filter Function Matrix Polynomial Set Topology

private lemma exp_integral_of_hasDerivAt_mul {g u : ℝ → ℝ} (hg : Continuous g)
    (hu : ∀ t : ℝ, HasDerivAt u (g t * u t) t) (t : ℝ) :
    u t = Real.exp (∫ s in (0 : ℝ)..t, g s) * u 0 := by
  have h := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul Set.ordConnected_univ
    hg.continuousOn (fun s _ ↦ by rw [smul_eq_mul]; exact (hu s).hasDerivWithinAt)
    (mem_univ 0) (mem_univ t)
  simpa [smul_eq_mul] using h

private lemma sign_invariance_of_hasDerivAt_mul {g u : ℝ → ℝ} (hg : Continuous g)
    (hu : ∀ t : ℝ, HasDerivAt u (g t * u t) t) :
    (0 < u 0 → ∀ t : ℝ, 0 < u t) ∧ (u 0 < 0 → ∀ t : ℝ, u t < 0) ∧ (u 0 = 0 → ∀ t : ℝ, u t = 0) :=
  ⟨fun hp t ↦ exp_integral_of_hasDerivAt_mul hg hu t ▸ mul_pos (Real.exp_pos _) hp,
   fun hn t ↦ exp_integral_of_hasDerivAt_mul hg hu t ▸ mul_neg_of_pos_of_neg (Real.exp_pos _) hn,
   fun hz t ↦ by rw [exp_integral_of_hasDerivAt_mul hg hu t, hz, mul_zero]⟩

/-! ### 1. Bistable Genetic Toggle Switch (`Subsection 6.1`) -/

section BistableToggleSwitch

/-- Collins–Gardner genetic toggle switch vector field with globally positive denominators. -/
noncomputable def toggleSwitchField (α₁ α₂ κ₁ κ₂ β γ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![α₁ / (1 + |x 1| ^ β) - κ₁ * x 0, α₂ / (1 + |x 0| ^ γ) - κ₂ * x 1]

/-- On `0 ≤ x 0, 0 ≤ x 1`, `toggleSwitchField` has positive denominators and removes `|·|`. -/
theorem toggleSwitchField_eq_of_nonneg (α₁ α₂ κ₁ κ₂ β γ : ℝ) {x : Fin 2 → ℝ}
    (hx₀ : 0 ≤ x 0) (hx₁ : 0 ≤ x 1) :
    0 < 1 + x 1 ^ β ∧ 0 < 1 + x 0 ^ γ ∧ toggleSwitchField α₁ α₂ κ₁ κ₂ β γ x =
      ![α₁ / (1 + x 1 ^ β) - κ₁ * x 0, α₂ / (1 + x 0 ^ γ) - κ₂ * x 1] :=
  ⟨by linarith [Real.rpow_nonneg hx₁ β], by linarith [Real.rpow_nonneg hx₀ γ],
   by simp only [toggleSwitchField, abs_of_nonneg hx₀, abs_of_nonneg hx₁]⟩

/-- Coordinate-swap reflection `(x₁, x₂) ↦ (x₂, x₁)` across the diagonal `x₁ = x₂`. -/
def toggleSwitchSwap (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![x 1, x 0]

/-- Matrix representation `[[0, 1], [1, 0]]` of the coordinate-swap reflection `γ`. -/
def toggleSwitchSwapMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]

/-- Coordinate-swap `ℤ/2ℤ` equivariance of the symmetric toggle switch and `γ⁻¹ = γ`. -/
theorem toggleSwitchField_swap (α κ β : ℝ) (x : Fin 2 → ℝ) :
    toggleSwitchField α α κ κ β β (toggleSwitchSwap x) =
      toggleSwitchSwap (toggleSwitchField α α κ κ β β x) ∧
      toggleSwitchSwapMatrix *ᵥ x = toggleSwitchSwap x ∧
      toggleSwitchSwapMatrix⁻¹ = toggleSwitchSwapMatrix := by
  refine ⟨by ext i; fin_cases i <;> simp [toggleSwitchField, toggleSwitchSwap],
    by ext i; fin_cases i <;> simp [toggleSwitchSwapMatrix, toggleSwitchSwap, Matrix.mulVec,
      dotProduct], Matrix.inv_eq_left_inv (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [toggleSwitchSwapMatrix, Matrix.mul_apply, Fin.sum_univ_two])⟩

/-- For the preprint's numerical parameters `(1, 1, 1/2, 1/2, 355/100, 353/100)`
(`Simulations.tex:30, 36`), `β ≠ γ` breaks exact `ℤ/2ℤ` swap equivariance across `x₁ = x₂`
and `(2, 16/100)` is not an exact equilibrium. -/
theorem toggleSwitchField_paper_params_not_symmetric :
    (∃ x : Fin 2 → ℝ,
      toggleSwitchField 1 1 (1 / 2) (1 / 2) (355 / 100) (353 / 100) (toggleSwitchSwap x) ≠
        toggleSwitchSwap
          (toggleSwitchField 1 1 (1 / 2) (1 / 2) (355 / 100) (353 / 100) x)) ∧
    toggleSwitchField 1 1 (1 / 2) (1 / 2) (355 / 100) (353 / 100) ![2, 16 / 100] ≠ 0 := by
  refine ⟨⟨![2, 0], fun h ↦ ?_⟩, fun h ↦ ?_⟩
  · have h0 := congrFun h 0
    simp only [toggleSwitchField, toggleSwitchSwap, Matrix.cons_val_zero, Matrix.cons_val_one,
      abs_zero, Real.zero_rpow (by norm_num : (355 / 100 : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (353 / 100 : ℝ) ≠ 0), add_zero, div_one, mul_zero, sub_zero,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h0
    have hrpow : (2 : ℝ) ^ (353 / 100 : ℝ) < (2 : ℝ) ^ (355 / 100 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have hdiv : 1 / (1 + (2 : ℝ) ^ (355 / 100 : ℝ)) < 1 / (1 + (2 : ℝ) ^ (353 / 100 : ℝ)) :=
      div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
    linarith
  · have h0 := congrFun h 0
    simp only [toggleSwitchField, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      abs_of_pos (by norm_num : (0 : ℝ) < 16 / 100)] at h0
    have hpos : 0 < (16 / 100 : ℝ) ^ (355 / 100 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hlt : 1 / (1 + (16 / 100 : ℝ) ^ (355 / 100 : ℝ)) < 1 :=
      (div_lt_one (by linarith)).mpr (by linarith)
    linarith

/-- Unique positive symmetric equilibrium `![u, u]` (`0 < u < α / κ`) for `α, κ, β > 0`. -/
theorem toggleSwitchField_existsUnique_symmetric_equilibrium {α κ β : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hβ : 0 < β) :
    ∃! u : ℝ, 0 ≤ u ∧ toggleSwitchField α α κ κ β β ![u, u] = 0 ∧ u ∈ Ioo 0 (α / κ) := by
  let g : ℝ → ℝ := fun u ↦ α / (1 + u ^ β) - κ * u
  have hg_anti : StrictAntiOn g (Ici 0) := fun u hu v _ huv ↦ by
    have hdiv : α / (1 + v ^ β) < α / (1 + u ^ β) := div_lt_div_of_pos_left hα
      (by linarith [Real.rpow_nonneg hu β]) (by linarith [Real.rpow_lt_rpow hu huv hβ])
    dsimp only [g]; linarith [mul_lt_mul_of_pos_left huv hκ]
  have hακ : 0 < α / κ := div_pos hα hκ
  have hg_cont : ContinuousOn g (Icc 0 (α / κ)) :=
    (continuousOn_const.div
      (continuousOn_const.add (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ.le))
      fun u hu ↦ by dsimp; linarith [Real.rpow_nonneg hu.1 β]).sub
      (continuousOn_const.mul continuousOn_id)
  have hg0 : 0 < g 0 := by simp [g, Real.zero_rpow hβ.ne', hα]
  have hg_end : g (α / κ) < 0 := by
    have hlt : α / (1 + (α / κ) ^ β) < α :=
      div_lt_self hα (by linarith [Real.rpow_pos_of_pos hακ β])
    dsimp only [g]; linarith [mul_div_cancel₀ α hκ.ne']
  obtain ⟨u, huIcc, hgu⟩ := intermediate_value_Icc' hακ.le hg_cont ⟨hg_end.le, hg0.le⟩
  have heq (v : ℝ) (hv : 0 ≤ v) : toggleSwitchField α α κ κ β β ![v, v] = 0 ↔ g v = 0 := by
    rw [(toggleSwitchField_eq_of_nonneg α α κ κ β β hv hv).2.2]
    exact ⟨fun h ↦ by simpa [g] using congrFun h 0,
      fun h ↦ by ext i; fin_cases i <;> simpa [g] using h⟩
  refine ⟨u, ⟨huIcc.1, (heq u huIcc.1).mpr hgu,
    lt_of_le_of_ne huIcc.1 fun h ↦ by subst h; linarith,
    lt_of_le_of_ne huIcc.2 fun h ↦ by subst h; linarith⟩, fun v ⟨hv0, hv_eq, _⟩ ↦
      hg_anti.injOn hv0 huIcc.1 (((heq v hv0).mp hv_eq).trans hgu.symm)⟩

/-- Asymmetric high-`x₁` equilibrium `(2, 1/2)` of the symmetric Hill-2 toggle switch
`(α₁, α₂, κ₁, κ₂, β, γ) = (5/2, 5/2, 1, 1, 2, 2)`. -/
noncomputable def toggleSwitchEqRight : Fin 2 → ℝ := ![2, 1 / 2]

/-- Asymmetric high-`x₂` equilibrium `(1/2, 2)` of the symmetric Hill-2 toggle switch
`(α₁, α₂, κ₁, κ₂, β, γ) = (5/2, 5/2, 1, 1, 2, 2)`. -/
noncomputable def toggleSwitchEqLeft : Fin 2 → ℝ := ![1 / 2, 2]

private lemma toggleSwitchField_two_eq (α₁ α₂ κ₁ κ₂ : ℝ) (x : Fin 2 → ℝ) :
    toggleSwitchField α₁ α₂ κ₁ κ₂ 2 2 x =
      ![α₁ * (1 + x 1 ^ 2)⁻¹ - κ₁ * x 0, α₂ * (1 + x 0 ^ 2)⁻¹ - κ₂ * x 1] := by
  have hrpow (u : ℝ) : |u| ^ (2 : ℝ) = u ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  ext i; fin_cases i <;> simp [toggleSwitchField, hrpow, div_eq_mul_inv]

/-- Exact bistable equilibria on `x₁ > x₂` and `x₁ < x₂` for the symmetric Hill-2 specialization
`α₁ = α₂ = 5/2`, `κ₁ = κ₂ = 1`, `β = γ = 2`. -/
theorem toggleSwitchField_bistable_equilibria :
    toggleSwitchEqRight 1 < toggleSwitchEqRight 0 ∧ toggleSwitchEqLeft 0 < toggleSwitchEqLeft 1 ∧
      toggleSwitchEqLeft = toggleSwitchSwap toggleSwitchEqRight ∧
      toggleSwitchField (5 / 2) (5 / 2) 1 1 2 2 toggleSwitchEqRight = 0 ∧
      toggleSwitchField (5 / 2) (5 / 2) 1 1 2 2 toggleSwitchEqLeft = 0 :=
  ⟨by simp [toggleSwitchEqRight]; norm_num, by simp [toggleSwitchEqLeft]; norm_num,
   by ext i; fin_cases i <;> rfl,
   by rw [toggleSwitchField_two_eq]; ext i; fin_cases i <;> simp [toggleSwitchEqRight] <;> norm_num,
   by rw [toggleSwitchField_two_eq]; ext i; fin_cases i <;> simp [toggleSwitchEqLeft] <;> norm_num⟩

/-- Jacobian matrix `[[-1, -8/5], [-2/5, -1]]` of the Hill-2 toggle switch at `(2, 1/2)`. -/
noncomputable def toggleSwitchJacobianRight : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-1, -8 / 5], ![-2 / 5, -1]]

/-- Jacobian matrix `[[-1, -2/5], [-8/5, -1]]` of the Hill-2 toggle switch at `(1/2, 2)`. -/
noncomputable def toggleSwitchJacobianLeft : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-1, -2 / 5], ![-8 / 5, -1]]

private lemma hasFDerivAt_toggleSwitch_two (x₀ : Fin 2 → ℝ) :
    HasFDerivAt (toggleSwitchField (5 / 2) (5 / 2) 1 1 2 2)
      (LinearMap.toContinuousLinearMap (Matrix.of ![![-1, -5 * x₀ 1 / (1 + x₀ 1 ^ 2) ^ 2],
        ![-5 * x₀ 0 / (1 + x₀ 0 ^ 2) ^ 2, -1]]).mulVecLin) x₀ := by
  rw [funext (toggleSwitchField_two_eq (5 / 2) (5 / 2) 1 1), hasFDerivAt_pi']
  have hp (i : Fin 2) := ContinuousLinearMap.hasFDerivAt
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) (x := x₀)
  intro i; fin_cases i
  · refine (((hasDerivAt_inv (by positivity : 1 + x₀ 1 ^ 2 ≠ 0)).comp_hasFDerivAt x₀
      (((hp 1).pow 2).const_add 1)).const_mul (5 / 2 : ℝ) |>.sub ((hp 0).const_mul 1)).congr_fderiv
      (by ext v; simp [dotProduct, Fin.sum_univ_two]; ring)
  · refine (((hasDerivAt_inv (by positivity : 1 + x₀ 0 ^ 2 ≠ 0)).comp_hasFDerivAt x₀
      (((hp 0).pow 2).const_add 1)).const_mul (5 / 2 : ℝ) |>.sub ((hp 1).const_mul 1)).congr_fderiv
      (by ext v; simp [dotProduct, Fin.sum_univ_two]; ring)

/-- Fréchet derivatives, factored characteristic polynomial `(X + 1/5)(X + 9/5)`, and Hurwitz
stability at both asymmetric Hill-2 toggle-switch equilibria. -/
theorem toggleSwitchJacobian_hurwitz :
    HasFDerivAt (toggleSwitchField (5 / 2) (5 / 2) 1 1 2 2)
        (LinearMap.toContinuousLinearMap toggleSwitchJacobianRight.mulVecLin)
        toggleSwitchEqRight ∧
      HasFDerivAt (toggleSwitchField (5 / 2) (5 / 2) 1 1 2 2)
        (LinearMap.toContinuousLinearMap toggleSwitchJacobianLeft.mulVecLin)
        toggleSwitchEqLeft ∧
      toggleSwitchJacobianRight.charpoly = (X + C (1 / 5 : ℝ)) * (X + C (9 / 5 : ℝ)) ∧
      toggleSwitchJacobianRight.IsHurwitzStable ∧ toggleSwitchJacobianLeft.IsHurwitzStable := by
  refine ⟨(hasFDerivAt_toggleSwitch_two toggleSwitchEqRight).congr_fderiv ?_,
    (hasFDerivAt_toggleSwitch_two toggleSwitchEqLeft).congr_fderiv ?_, ?_, ?_, ?_⟩
  · congr 2; ext i j; fin_cases i <;> fin_cases j <;>
      simp [toggleSwitchEqRight, toggleSwitchJacobianRight] <;> norm_num
  · congr 2; ext i j; fin_cases i <;> fin_cases j <;>
      simp [toggleSwitchEqLeft, toggleSwitchJacobianLeft] <;> norm_num
  · rw [Matrix.charpoly_fin_two,
      show toggleSwitchJacobianRight.trace = -2 by
        simp [toggleSwitchJacobianRight, Matrix.trace_fin_two]; norm_num,
      show toggleSwitchJacobianRight.det = 9 / 25 by
        simp [toggleSwitchJacobianRight, Matrix.det_fin_two]; norm_num, map_neg]
    have h925 : C (1 / 5 : ℝ) * C (9 / 5 : ℝ) = C (9 / 25 : ℝ) := by rw [← C_mul]; norm_num
    have h2 : C (1 / 5 : ℝ) + C (9 / 5 : ℝ) = C (2 : ℝ) := by rw [← C_add]; norm_num
    linear_combination -h925 - X * h2
  · rw [Matrix.isHurwitzStable_fin_two_iff]
    simp [toggleSwitchJacobianRight, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num
  · rw [Matrix.isHurwitzStable_fin_two_iff]
    simp [toggleSwitchJacobianLeft, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num

/-- Nonlinear local exponential stability of both bistable attractors `(2, 1/2)` and `(1/2, 2)`
for the symmetric Hill-2 toggle switch `(5/2, 5/2, 1, 1, 2, 2)`. -/
theorem toggleSwitchField_localExpDecay {x₀ : Fin 2 → ℝ}
    (hx₀ : x₀ = toggleSwitchEqRight ∨ x₀ = toggleSwitchEqLeft) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ), ∀ x : ℝ → Fin 2 → ℝ,
      ContinuousOn x (Ici 0) → (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt x (toggleSwitchField (5 / 2) (5 / 2) 1 1 2 2 (x t)) (Ici 0) t) →
      ‖x 0 - x₀‖ < δ → ∀ t ≥ (0 : ℝ),
        ‖x t - x₀‖ < r ∧ ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖ := by
  rcases hx₀ with rfl | rfl
  · exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
      toggleSwitchField_bistable_equilibria.2.2.2.1 toggleSwitchJacobian_hurwitz.1
      toggleSwitchJacobian_hurwitz.2.2.2.1
  · exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
      toggleSwitchField_bistable_equilibria.2.2.2.2 toggleSwitchJacobian_hurwitz.2.1
      toggleSwitchJacobian_hurwitz.2.2.2.2

/-- Invariance of `{x | x₁ > x₂}`, `{x | x₁ < x₂}`, and `{x | x₁ = x₂}` for `β = γ = 2`. -/
theorem toggleSwitchField_quadratic_separatrix_invariance {α κ : ℝ} {x : ℝ → Fin 2 → ℝ}
    (hx : ∀ t : ℝ, HasDerivAt x (toggleSwitchField α α κ κ 2 2 (x t)) t) :
    (x 0 1 < x 0 0 → ∀ t : ℝ, x t 1 < x t 0) ∧ (x 0 0 < x 0 1 → ∀ t : ℝ, x t 0 < x t 1) ∧
      (x 0 0 = x 0 1 → ∀ t : ℝ, x t 0 = x t 1) := by
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx t).continuousAt
  have hx0 : Continuous fun t ↦ x t 0 := (continuous_apply 0).comp hx_cont
  have hx1 : Continuous fun t ↦ x t 1 := (continuous_apply 1).comp hx_cont
  let g : ℝ → ℝ := fun t ↦ α * (x t 0 + x t 1) / ((1 + x t 0 ^ 2) * (1 + x t 1 ^ 2)) - κ
  have hg : Continuous g := ((continuous_const.mul (hx0.add hx1)).div
    ((continuous_const.add (hx0.pow 2)).mul (continuous_const.add (hx1.pow 2)))
    fun _ ↦ by dsimp; positivity).sub continuous_const
  have hdiff (t : ℝ) : HasDerivAt (fun s ↦ x s 0 - x s 1) (g t * (x t 0 - x t 1)) t := by
    refine ((hasDerivAt_pi.mp (hx t) 0).sub (hasDerivAt_pi.mp (hx t) 1)).congr_deriv ?_
    simp only [toggleSwitchField_two_eq, Matrix.cons_val_zero, Matrix.cons_val_one, g]
    field_simp [show 1 + x t 0 ^ 2 ≠ 0 by positivity, show 1 + x t 1 ^ 2 ≠ 0 by positivity]; ring
  obtain ⟨hp, hn, hz⟩ := sign_invariance_of_hasDerivAt_mul hg hdiff
  exact ⟨fun h t ↦ sub_pos.mp (hp (sub_pos.mpr h) t),
    fun h t ↦ sub_neg.mp (hn (sub_neg.mpr h) t),
    fun h t ↦ sub_eq_zero.mp (hz (sub_eq_zero.mpr h) t)⟩

/-- Reported 4-decimal empirical DMD matrix `K_right` on `{x | x₁ > x₂}` from
`Simulations.tex:116` (the preprint omits `Δt` and the trajectory snapshot grid). -/
noncomputable def toggleSwitchDmdRight : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![6039 / 10000, 313 / 10000], ![-4784 / 10000, 10375 / 10000]]

/-- Symmetry-reflected DMD matrix `K_left` on `{x | x₁ < x₂}` from `Simulations.tex:122`. -/
noncomputable def toggleSwitchDmdLeft : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![10375 / 10000, -4784 / 10000], ![313 / 10000, 6039 / 10000]]

/-- Global 4×4 block-diagonal stitched DMD operator `diag(K_right, K_left)` of the toggle switch. -/
noncomputable def toggleSwitchStitchedDmd : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℝ :=
  Matrix.blockDiagonal' ![toggleSwitchDmdRight, toggleSwitchDmdLeft]

/-- Reflective conjugation `γ⁻¹ K_right γ = K_left` and block entries of stitched DMD. -/
theorem toggleSwitchDmdLeft_eq_conj :
    toggleSwitchSwapMatrix⁻¹ * toggleSwitchDmdRight * toggleSwitchSwapMatrix =
      toggleSwitchDmdLeft ∧ ∀ j k : Fin 2,
        toggleSwitchStitchedDmd ⟨0, j⟩ ⟨0, k⟩ = toggleSwitchDmdRight j k ∧
        toggleSwitchStitchedDmd ⟨1, j⟩ ⟨1, k⟩ = toggleSwitchDmdLeft j k ∧
        toggleSwitchStitchedDmd ⟨0, j⟩ ⟨1, k⟩ = 0 ∧ toggleSwitchStitchedDmd ⟨1, j⟩ ⟨0, k⟩ = 0 :=
  ⟨by rw [(toggleSwitchField_swap 0 0 0 0).2.2]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [toggleSwitchSwapMatrix, toggleSwitchDmdRight, toggleSwitchDmdLeft,
          Matrix.mul_apply, Fin.sum_univ_two],
   fun j k ↦ by
     simp [toggleSwitchStitchedDmd, Matrix.blockDiagonal'_apply]⟩

end BistableToggleSwitch

/-! ### 2. Second-Order System with Bilinear and Quadratic Terms (`Subsection 6.2`) -/

section HeartBilinearQuadraticSystem

/-- Vector field `[x₁ - x₁ x₂, x₁² - 2 x₂]` of the planar bilinear-quadratic dynamical system. -/
def heartField (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![x 0 - x 0 * x 1, x 0 ^ 2 - 2 * x 1]

/-- Saddle equilibrium `(0, 0)` of `heartField`. -/
def heartSystemEqOrigin : Fin 2 → ℝ := ![0, 0]

/-- Stable equilibrium `(√2, 1)` of `heartField` in `{x | x₁ > 0}`. -/
noncomputable def heartSystemEqRight : Fin 2 → ℝ := ![Real.sqrt 2, 1]

/-- Stable equilibrium `(-√2, 1)` of `heartField` in `{x | x₁ < 0}`. -/
noncomputable def heartSystemEqLeft : Fin 2 → ℝ := ![-Real.sqrt 2, 1]

/-- Complete equilibrium classification of `heartField`: `(0, 0)`, `(√2, 1)`, and `(-√2, 1)`. -/
theorem heartField_eq_zero_iff (x : Fin 2 → ℝ) :
    heartField x = 0 ↔
      x = heartSystemEqOrigin ∨ x = heartSystemEqRight ∨ x = heartSystemEqLeft := by
  refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
  · have h0 : x 0 * (1 - x 1) = 0 := by have := congrFun hx 0; simp [heartField] at this; linarith
    have h1 : x 0 ^ 2 - 2 * x 1 = 0 := by simpa [heartField] using congrFun hx 1
    rcases mul_eq_zero.mp h0 with hx0 | hx1
    · left; ext i; fin_cases i <;> simp [heartSystemEqOrigin, hx0, show x 1 = 0 by nlinarith]
    · right; have hx1' : x 1 = 1 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show x 0 ^ 2 = Real.sqrt 2 ^ 2 by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; linarith) with hr | hl
      · left; ext i; fin_cases i <;> simp [heartSystemEqRight, hr, hx1']
      · right; ext i; fin_cases i <;> simp [heartSystemEqLeft, hl, hx1']
  · rcases h with rfl | rfl | rfl <;> (ext i; fin_cases i <;>
      simp [heartField, heartSystemEqOrigin, heartSystemEqRight, heartSystemEqLeft,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])

private lemma hasFDerivAt_heartField (x₀ : Fin 2 → ℝ) :
    HasFDerivAt heartField (LinearMap.toContinuousLinearMap
      (Matrix.of ![![1 - x₀ 1, -x₀ 0], ![2 * x₀ 0, -2]]).mulVecLin) x₀ := by
  rw [hasFDerivAt_pi']
  have hp (i : Fin 2) := ContinuousLinearMap.hasFDerivAt
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) (x := x₀)
  intro i; fin_cases i
  · exact ((hp 0).sub ((hp 0).mul (hp 1))).congr_fderiv
      (by ext v; simp [dotProduct, Fin.sum_univ_two]; ring)
  · exact (((hp 0).pow 2).sub ((hp 1).const_mul 2)).congr_fderiv
      (by ext v; simp [dotProduct, Fin.sum_univ_two]; ring)

/-- Jacobian matrix `[[1, 0], [0, -2]]` of `heartField` at `(0, 0)`. -/
def heartSystemJacobianOrigin : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -2]]

/-- Saddle structure at `(0, 0)`: Fréchet derivative, eigenvalues `1` and `-2`, non-Hurwitzness,
and global stable-manifold solutions `t ↦ (0, c e^{-2t}) → (0, 0)`. -/
theorem heartField_origin_saddle (c : ℝ) :
    HasFDerivAt heartField (LinearMap.toContinuousLinearMap heartSystemJacobianOrigin.mulVecLin)
        heartSystemEqOrigin ∧
      heartSystemJacobianOrigin *ᵥ ![1, 0] = (1 : ℝ) • ![1, 0] ∧
      heartSystemJacobianOrigin *ᵥ ![0, 1] = (-2 : ℝ) • ![0, 1] ∧
      ¬ heartSystemJacobianOrigin.IsHurwitzStable ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ![(0 : ℝ), c * Real.exp (-2 * s)])
        (heartField ![(0 : ℝ), c * Real.exp (-2 * t)]) t) ∧
      Tendsto (fun s : ℝ ↦ ![(0 : ℝ), c * Real.exp (-2 * s)]) atTop (𝓝 heartSystemEqOrigin) := by
  refine ⟨(hasFDerivAt_heartField heartSystemEqOrigin).congr_fderiv (by
      congr 2; ext i j; fin_cases i <;> fin_cases j <;>
        simp [heartSystemEqOrigin, heartSystemJacobianOrigin]),
    by ext i; fin_cases i <;> simp [heartSystemJacobianOrigin, Matrix.mulVec, dotProduct],
    by ext i; fin_cases i <;> simp [heartSystemJacobianOrigin, Matrix.mulVec, dotProduct],
    by rw [Matrix.isHurwitzStable_fin_two_iff]
       simp [heartSystemJacobianOrigin, Matrix.det_fin_two],
    fun t ↦ hasDerivAt_pi.mpr fun i ↦ ?_, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
  · fin_cases i
    · simpa [heartField] using hasDerivAt_const t (0 : ℝ)
    · exact (((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp.const_mul c).congr_deriv
        (by simp [heartField]; ring)
  · fin_cases i
    · simp [heartSystemEqOrigin]
    · have hbot := Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
      simpa [heartSystemEqOrigin, mul_zero] using tendsto_const_nhds.mul hbot

/-- Horizontal reflection `(x₁, x₂) ↦ (-x₁, x₂)` across `{x | x₁ = 0}`. -/
def heartSystemReflect (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![-x 0, x 1]

/-- Matrix representation `[[-1, 0], [0, 1]]` of the horizontal reflection `γ`. -/
def heartSystemReflectMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![0, 1]]

/-- Horizontal reflection `ℤ/2ℤ` equivariance of `heartField` and `γ⁻¹ = γ`. -/
theorem heartField_reflect (x : Fin 2 → ℝ) :
    heartField (heartSystemReflect x) = heartSystemReflect (heartField x) ∧
      heartSystemReflectMatrix *ᵥ x = heartSystemReflect x ∧
      heartSystemReflectMatrix⁻¹ = heartSystemReflectMatrix :=
  ⟨by ext i; fin_cases i <;> simp [heartField, heartSystemReflect]; ring,
   by ext i; fin_cases i <;> simp [heartSystemReflectMatrix, heartSystemReflect, Matrix.mulVec,
        dotProduct],
   Matrix.inv_eq_left_inv (by ext i j; fin_cases i <;> fin_cases j <;>
     simp [heartSystemReflectMatrix, Matrix.mul_apply, Fin.sum_univ_two])⟩

/-- Invariance of `{x | x₁ > 0}`, `{x | x₁ < 0}`, and `{x | x₁ = 0}` along trajectories. -/
theorem heartField_halfPlane_invariance {x : ℝ → Fin 2 → ℝ}
    (hx : ∀ t : ℝ, HasDerivAt x (heartField (x t)) t) :
    (0 < x 0 0 → ∀ t : ℝ, 0 < x t 0) ∧ (x 0 0 < 0 → ∀ t : ℝ, x t 0 < 0) ∧
      (x 0 0 = 0 → ∀ t : ℝ, x t 0 = 0) :=
  sign_invariance_of_hasDerivAt_mul (g := fun t ↦ 1 - x t 1)
    (continuous_const.sub ((continuous_apply 1).comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hx t).continuousAt)))
    fun t ↦ (hasDerivAt_pi.mp (hx t) 0).congr_deriv (by simp [heartField]; ring)

/-- Nonlinear saddle repulsion from `(0, 0)` for trajectories starting with `x 0 0 ≠ 0`. -/
theorem heartField_origin_unstable {x : ℝ → Fin 2 → ℝ}
    (hx : ∀ t : ℝ, HasDerivAt x (heartField (x t)) t) (hx0 : x 0 0 ≠ 0) :
    ∃ t ≥ (0 : ℝ), 1 / 2 ≤ |x t 0| ∨ 1 / 2 ≤ x t 1 := by
  by_contra! hbound
  have hg : Continuous fun t : ℝ ↦ 1 - x t 1 := continuous_const.sub ((continuous_apply 1).comp
    (continuous_iff_continuousAt.mpr fun t ↦ (hx t).continuousAt))
  have hu (s : ℝ) : HasDerivAt (fun τ ↦ x τ 0) ((1 - x s 1) * x s 0) s :=
    (hasDerivAt_pi.mp (hx s) 0).congr_deriv (by simp [heartField]; ring)
  have habs : 0 < |x 0 0| := abs_pos.mpr hx0
  let T : ℝ := 2 / |x 0 0|
  have hT : 0 ≤ T := by positivity
  have hint : T / 2 ≤ ∫ s in (0 : ℝ)..T, (1 - x s 1) :=
    (show ∫ _ in (0 : ℝ)..T, (1 / 2 : ℝ) = T / 2 by simp [intervalIntegral.integral_const]; ring) ▸
      intervalIntegral.integral_mono_on hT intervalIntegrable_const (hg.intervalIntegrable 0 T)
        fun s hs ↦ by linarith [(hbound s hs.1).2]
  have hexp := mul_le_mul_of_nonneg_right
    ((Real.add_one_le_exp (T / 2)).trans (Real.exp_le_exp.mpr hint)) habs.le
  rw [← abs_of_pos (Real.exp_pos _), ← abs_mul, ← exp_integral_of_hasDerivAt_mul hg hu T] at hexp
  have hlin : 1 < (T / 2 + 1) * |x 0 0| := by dsimp only [T]; field_simp [habs.ne']; linarith
  linarith [(hbound T hT).1]

/-- Jacobian matrix `[[0, -√2], [2√2, -2]]` of `heartField` at `(√2, 1)`. -/
noncomputable def heartSystemJacobianRight : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -Real.sqrt 2], ![2 * Real.sqrt 2, -2]]

/-- Jacobian matrix `[[0, √2], [-2√2, -2]]` of `heartField` at `(-√2, 1)`. -/
noncomputable def heartSystemJacobianLeft : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, Real.sqrt 2], ![-2 * Real.sqrt 2, -2]]

private lemma charpoly_two_four_hurwitz {J : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : J.trace = -2) (hdet : J.det = 4) :
    J.charpoly = X ^ 2 + C 2 * X + C 4 ∧
      (∀ z : ℂ, aeval z J.charpoly = 0 → z.re = -1) ∧ J.IsHurwitzStable := by
  have hcp : J.charpoly = X ^ 2 + C 2 * X + C 4 := by
    rw [Matrix.charpoly_fin_two, htr, hdet]; norm_num [map_neg]
  have hre : ∀ z : ℂ, aeval z J.charpoly = 0 → z.re = -1 := fun z hz ↦ by
    rw [hcp] at hz; have hz' : z ^ 2 + 2 * z + 4 = 0 := by simpa using hz
    have hsq : (z + 1) ^ 2 = (-3 : ℂ) := by linear_combination hz'
    have him : ((z + 1) ^ 2).im = 0 := by rw [hsq]; norm_num
    have hre_neg : ((z + 1) ^ 2).re = -3 := by rw [hsq]; norm_num
    simp only [sq, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.one_re,
      Complex.add_im, Complex.one_im, add_zero] at him hre_neg
    rcases mul_eq_zero.mp (show (z.re + 1) * z.im = 0 by linarith) with h0 | him0
    · linarith
    · exfalso; rw [him0] at hre_neg; nlinarith [sq_nonneg (z.re + 1)]
  exact ⟨hcp, hre, Matrix.isHurwitzStable_iff.mpr fun z hz ↦ by linarith [hre z hz]⟩

/-- Fréchet derivatives, characteristic polynomial `X² + 2X + 4`, root real part `z.re = -1`, and
Hurwitz stability at both `(√2, 1)` and `(-√2, 1)`. -/
theorem heartSystemJacobian_hurwitz :
    HasFDerivAt heartField
        (LinearMap.toContinuousLinearMap heartSystemJacobianRight.mulVecLin) heartSystemEqRight ∧
      HasFDerivAt heartField
        (LinearMap.toContinuousLinearMap heartSystemJacobianLeft.mulVecLin) heartSystemEqLeft ∧
      heartSystemJacobianRight.charpoly = X ^ 2 + C 2 * X + C 4 ∧
      heartSystemJacobianLeft.charpoly = X ^ 2 + C 2 * X + C 4 ∧
      (∀ z : ℂ, aeval z heartSystemJacobianRight.charpoly = 0 → z.re = -1) ∧
      heartSystemJacobianRight.IsHurwitzStable ∧ heartSystemJacobianLeft.IsHurwitzStable := by
  have hr := charpoly_two_four_hurwitz (J := heartSystemJacobianRight)
    (by simp [heartSystemJacobianRight, Matrix.trace_fin_two])
    (by simp [heartSystemJacobianRight, Matrix.det_fin_two]
        linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
  have hl := charpoly_two_four_hurwitz (J := heartSystemJacobianLeft)
    (by simp [heartSystemJacobianLeft, Matrix.trace_fin_two])
    (by simp [heartSystemJacobianLeft, Matrix.det_fin_two]
        linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
  exact ⟨(hasFDerivAt_heartField heartSystemEqRight).congr_fderiv (by
      congr 2; ext i j; fin_cases i <;> fin_cases j <;>
        simp [heartSystemEqRight, heartSystemJacobianRight]),
    (hasFDerivAt_heartField heartSystemEqLeft).congr_fderiv (by
      congr 2; ext i j; fin_cases i <;> fin_cases j <;>
        simp [heartSystemEqLeft, heartSystemJacobianLeft]),
    hr.1, hl.1, hr.2.1, hr.2.2, hl.2.2⟩

/-- Nonlinear local exponential stability of both `(√2, 1)` and `(-√2, 1)` for `heartField`. -/
theorem heartField_localExpDecay {x₀ : Fin 2 → ℝ}
    (hx₀ : x₀ = heartSystemEqRight ∨ x₀ = heartSystemEqLeft) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ), ∀ x : ℝ → Fin 2 → ℝ,
      ContinuousOn x (Ici 0) →
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (heartField (x t)) (Ici 0) t) →
      ‖x 0 - x₀‖ < δ → ∀ t ≥ (0 : ℝ),
        ‖x t - x₀‖ < r ∧ ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖ := by
  rcases hx₀ with rfl | rfl
  · exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
      ((heartField_eq_zero_iff heartSystemEqRight).mpr (Or.inr (Or.inl rfl)))
      heartSystemJacobian_hurwitz.1 heartSystemJacobian_hurwitz.2.2.2.2.2.1
  · exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
      ((heartField_eq_zero_iff heartSystemEqLeft).mpr (Or.inr (Or.inr rfl)))
      heartSystemJacobian_hurwitz.2.1 heartSystemJacobian_hurwitz.2.2.2.2.2.2

/-- Reported 4-decimal empirical DMD matrix `K_right` on `{x | x₁ > 0}` from
`Simulations.tex:244` (the preprint omits `Δt` and initial conditions). -/
noncomputable def heartSystemDmdRight : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![9782 / 10000, 253 / 10000], ![7755 / 10000, -955 / 10000]]

/-- Symmetry-reflected DMD matrix `K_left` on `{x | x₁ < 0}` from `Simulations.tex:252`. -/
noncomputable def heartSystemDmdLeft : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![9782 / 10000, -253 / 10000], ![-7755 / 10000, -955 / 10000]]

/-- Global 4×4 block-diagonal stitched DMD operator `diag(K_right, K_left)` of `heartField`. -/
noncomputable def heartSystemStitchedDmd : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℝ :=
  Matrix.blockDiagonal' ![heartSystemDmdRight, heartSystemDmdLeft]

/-- Reflective conjugation `γ⁻¹ K_right γ = K_left` under `γ = diag(-1, 1)` and block entries. -/
theorem heartSystemDmdLeft_eq_conj :
    heartSystemReflectMatrix⁻¹ * heartSystemDmdRight * heartSystemReflectMatrix =
      heartSystemDmdLeft ∧ ∀ j k : Fin 2,
        heartSystemStitchedDmd ⟨0, j⟩ ⟨0, k⟩ = heartSystemDmdRight j k ∧
        heartSystemStitchedDmd ⟨1, j⟩ ⟨1, k⟩ = heartSystemDmdLeft j k ∧
        heartSystemStitchedDmd ⟨0, j⟩ ⟨1, k⟩ = 0 ∧ heartSystemStitchedDmd ⟨1, j⟩ ⟨0, k⟩ = 0 :=
  ⟨by rw [(heartField_reflect 0).2.2]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [heartSystemReflectMatrix, heartSystemDmdRight, heartSystemDmdLeft,
          Matrix.mul_apply, Fin.sum_univ_two] <;> ring,
   fun j k ↦ by
     simp [heartSystemStitchedDmd, Matrix.blockDiagonal'_apply]⟩

end HeartBilinearQuadraticSystem

/-! ### 3. Topologically Conjugate Planar Nonlinear Systems (`Subsection 6.3`) -/

section TopologicallyConjugatePlanarSystems

/-- Nonlinear quadratic planar vector field `T₁(x) = [-x₁, -x₂ + x₁²]`. -/
def tcNonlinearField (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![-x 0, -x 1 + x 0 ^ 2]

/-- Linear planar sink vector field `T₂(y) = [-y₁, -y₂]`. -/
def tcLinearField (y : Fin 2 → ℝ) : Fin 2 → ℝ := ![-y 0, -y 1]

/-- Polynomial homeomorphism `h(y) = [y₁, y₂ - y₁²]` with inverse `h⁻¹(x) = [x₁, x₂ + x₁²]`. -/
def parabolicHomeomorph : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) where
  toFun y := ![y 0, y 1 - y 0 ^ 2]
  invFun x := ![x 0, x 1 + x 0 ^ 2]
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Coordinate formula for `parabolicHomeomorph`. -/
@[simp] lemma parabolicHomeomorph_apply (y : Fin 2 → ℝ) :
    parabolicHomeomorph y = ![y 0, y 1 - y 0 ^ 2] := by rfl

/-- Coordinate formula for `parabolicHomeomorph.symm`. -/
@[simp] lemma parabolicHomeomorph_symm_apply (x : Fin 2 → ℝ) :
    parabolicHomeomorph.symm x = ![x 0, x 1 + x 0 ^ 2] := by rfl

/-- Exact continuous-time flow `Φ_linear(t, y) = [e^{-t} y₁, e^{-t} y₂]` of `tcLinearField`. -/
noncomputable def tcLinearFlow (t : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.exp (-t) * y 0, Real.exp (-t) * y 1]

/-- Exact continuous-time flow `Φ_nonlinear(t, x)` of `tcNonlinearField`. -/
noncomputable def tcNonlinearFlow (t : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.exp (-t) * x 0, Real.exp (-t) * x 1 + (Real.exp (-t) - Real.exp (-2 * t)) * x 0 ^ 2]

/-- Exact ODE flow verification for `tcLinearFlow`. -/
theorem tcLinearFlow_hasDerivAt (y₀ : Fin 2 → ℝ) :
    tcLinearFlow 0 y₀ = y₀ ∧
      ∀ t : ℝ, HasDerivAt (fun s ↦ tcLinearFlow s y₀) (tcLinearField (tcLinearFlow t y₀)) t :=
  ⟨by ext i; fin_cases i <;> simp [tcLinearFlow], fun t ↦ hasDerivAt_pi.mpr fun i ↦ by
    fin_cases i <;> exact ((hasDerivAt_id' t).neg.exp.mul_const _).congr_deriv
      (by simp [tcLinearField, tcLinearFlow])⟩

/-- Exact ODE flow verification for `tcNonlinearFlow`. -/
theorem tcNonlinearFlow_hasDerivAt (x₀ : Fin 2 → ℝ) :
    tcNonlinearFlow 0 x₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt (fun s ↦ tcNonlinearFlow s x₀)
      (tcNonlinearField (tcNonlinearFlow t x₀)) t := by
  refine ⟨by ext i; fin_cases i <;> simp [tcNonlinearFlow], fun t ↦ hasDerivAt_pi.mpr
    (Fin.forall_fin_two.mpr ⟨((hasDerivAt_id' t).neg.exp.mul_const (x₀ 0)).congr_deriv
      (by simp [tcNonlinearField, tcNonlinearFlow]), ?_⟩)⟩
  have h1 := (hasDerivAt_id' t).neg.exp
  have h2 := ((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp
  refine ((h1.mul_const (x₀ 1)).add ((h1.sub h2).mul_const (x₀ 0 ^ 2))).congr_deriv ?_
  have hsq : Real.exp (-t) ^ 2 = Real.exp (-(2 * t)) := by rw [sq, ← Real.exp_add]; ring_nf
  simp only [tcNonlinearField, tcNonlinearFlow, Pi.neg_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, neg_mul]
  linear_combination (x₀ 0 ^ 2) * hsq.symm

/-- Exact step-`Δ` topological conjugacy from `tcLinearFlow Δ` to `tcNonlinearFlow Δ`. -/
theorem parabolicHomeomorph_isTopologicalConjugacy (Δ : ℝ) :
    parabolicHomeomorph.IsTopologicalConjugacy (tcLinearFlow Δ) (tcNonlinearFlow Δ) := fun y ↦ by
  have hsq : Real.exp (-Δ) ^ 2 = Real.exp (-(2 * Δ)) := by rw [sq, ← Real.exp_add]; ring_nf
  refine funext (Fin.forall_fin_two.mpr ⟨by simp [tcLinearFlow, tcNonlinearFlow], ?_⟩)
  simp only [parabolicHomeomorph_apply, tcLinearFlow, tcNonlinearFlow, Matrix.cons_val_zero,
    Matrix.cons_val_one, neg_mul]
  linear_combination -(y 0 ^ 2) * hsq

/-- Three-observable polynomial dictionary `Θ(y) = [y₁, y₂, y₁²]` on the linear state space. -/
def tcTheta (y : Fin 2 → ℝ) : Fin 3 → ℝ := ![y 0, y 1, y 0 ^ 2]

/-- Conjugacy-transported dictionary `Ψ(x) = [x₁, x₂ + x₁², x₁²]` on the nonlinear state space. -/
def tcPsi (x : Fin 2 → ℝ) : Fin 3 → ℝ := ![x 0, x 1 + x 0 ^ 2, x 0 ^ 2]

/-- Dictionary pullback identities `Ψ = Θ ∘ h⁻¹` and `Θ = Ψ ∘ h`. -/
theorem tcPsi_pullback_eq :
    tcPsi = tcTheta ∘ ⇑parabolicHomeomorph.symm ∧ tcTheta = tcPsi ∘ ⇑parabolicHomeomorph :=
  ⟨by ext x j; fin_cases j <;> simp [tcPsi, tcTheta],
   by ext y j; fin_cases j <;> simp [tcPsi, tcTheta]⟩

/-- Exact 3×3 Koopman matrix `diag(e⁻Δ, e⁻Δ, e⁻²Δ)` shared by `tcTheta` and `tcPsi`. -/
noncomputable def tcLinearKoopmanMatrix (Δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![Real.exp (-Δ), Real.exp (-Δ), Real.exp (-2 * Δ)]

/-- Global Koopman-subspace invariance of `tcTheta` for `tcLinearFlow Δ`. -/
theorem tcLinearFlow_isKoopmanInvariantOn (Δ : ℝ) :
    IsKoopmanInvariantOn (tcLinearFlow Δ) Set.univ tcTheta (tcLinearKoopmanMatrix Δ) := by
  refine isKoopmanInvariantOn_iff.mpr ⟨IsPositivelyInvariant.univ _, fun y _ ↦ ?_⟩
  have hsq : Real.exp (-Δ) ^ 2 = Real.exp (-(2 * Δ)) := by rw [sq, ← Real.exp_add]; ring_nf
  ext j; match j with
  | 0 | 1 => simp [tcTheta, tcLinearFlow, tcLinearKoopmanMatrix, Matrix.mulVec_diagonal]
  | 2 =>
    simp only [tcTheta, tcLinearFlow, tcLinearKoopmanMatrix, Matrix.mulVec_diagonal,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_mul]
    linear_combination (y 0 ^ 2) * hsq

/-- Global Koopman-subspace invariance of `tcPsi` for `tcNonlinearFlow Δ` via conjugacy. -/
theorem tcNonlinearFlow_isKoopmanInvariantOn (Δ : ℝ) :
    IsKoopmanInvariantOn (tcNonlinearFlow Δ) Set.univ tcPsi (tcLinearKoopmanMatrix Δ) := by
  rw [isKoopmanInvariantOn_conjugacy_iff (parabolicHomeomorph_isTopologicalConjugacy Δ)
    Set.univ tcPsi (tcLinearKoopmanMatrix Δ), preimage_univ, ← tcPsi_pullback_eq.2]
  exact tcLinearFlow_isKoopmanInvariantOn Δ

private lemma koopmanPredError_univ_eq_zero_of_invariant {X : Type*} [Nonempty X] {n : Type*}
    [Fintype n] [DecidableEq n] {T : X → X} {Ψ : X → n → ℝ} {K : Matrix n n ℝ}
    (hK : IsKoopmanInvariantOn T Set.univ Ψ K) (k : ℕ) :
    koopmanPredError T Set.univ Ψ K k = 0 := by
  have hiter (t : ℕ) (x₀ : X) : Ψ (T^[t] x₀) = (K ^ t) *ᵥ Ψ x₀ := by
    induction t generalizing x₀ with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply, ih (T x₀), hK.map_apply x₀ (mem_univ x₀),
        Matrix.mulVec_mulVec, ← pow_succ]
  rw [koopmanPredError_def, show ((fun x₀ : X ↦
    ‖WithLp.toLp 2 (Ψ (T^[k] x₀) - (K ^ k) *ᵥ Ψ x₀)‖) '' Set.univ) = {(0 : ℝ)} by
      ext r; simp [hiter k], csSup_singleton]

/-- Zero multi-step Koopman prediction error across all horizons `k : ℕ` for both systems. -/
theorem tcNonlinearFlow_koopmanPredError_eq_zero (Δ : ℝ) (k : ℕ) :
    koopmanPredError (tcNonlinearFlow Δ) Set.univ tcPsi (tcLinearKoopmanMatrix Δ) k = 0 ∧
      koopmanPredError (tcLinearFlow Δ) Set.univ tcTheta (tcLinearKoopmanMatrix Δ) k = 0 :=
  ⟨koopmanPredError_univ_eq_zero_of_invariant (tcNonlinearFlow_isKoopmanInvariantOn Δ) k,
   koopmanPredError_univ_eq_zero_of_invariant (tcLinearFlow_isKoopmanInvariantOn Δ) k⟩

/-- Exact equality `K_Ψ = K_Θ` of finite-sample EDMD Koopman operators across snapshots. -/
theorem tcPsi_edmdSnapshotOperator_eq_tcTheta {m : Type*} [Fintype m] [DecidableEq m]
    (Δ : ℝ) (yPr : m → Fin 2 → ℝ) :
    edmdSnapshotOperator (⇑parabolicHomeomorph ∘ yPr)
        (tcNonlinearFlow Δ ∘ ⇑parabolicHomeomorph ∘ yPr) tcPsi =
      edmdSnapshotOperator yPr (tcLinearFlow Δ ∘ yPr) tcTheta :=
  tcPsi_pullback_eq.2 ▸ edmdSnapshotOperator_trajectory_conjugacy_eq
    (parabolicHomeomorph_isTopologicalConjugacy Δ) yPr tcPsi

/-- Sample initial conditions `(1, 0)`, `(0, 1)`, `(-1, 0)` spanning `tcTheta`. -/
def tcLinearSampleSnapshots : Fin 3 → Fin 2 → ℝ := ![(![1, 0] : Fin 2 → ℝ), ![0, 1], ![-1, 0]]

/-- Closed-form Moore–Penrose EDMD recovery `K_Ψ = K_Θ = tcLinearKoopmanMatrix Δ`. -/
theorem tcPsi_edmdSnapshotOperator_sample_eq_koopmanMatrix (Δ : ℝ) :
    edmdSnapshotOperator (⇑parabolicHomeomorph ∘ tcLinearSampleSnapshots)
        (tcNonlinearFlow Δ ∘ ⇑parabolicHomeomorph ∘ tcLinearSampleSnapshots) tcPsi =
      tcLinearKoopmanMatrix Δ ∧
    edmdSnapshotOperator tcLinearSampleSnapshots
        (tcLinearFlow Δ ∘ tcLinearSampleSnapshots) tcTheta = tcLinearKoopmanMatrix Δ := by
  suffices hlin : edmdSnapshotOperator tcLinearSampleSnapshots
      (tcLinearFlow Δ ∘ tcLinearSampleSnapshots) tcTheta = tcLinearKoopmanMatrix Δ from
    ⟨(tcPsi_edmdSnapshotOperator_eq_tcTheta Δ tcLinearSampleSnapshots).trans hlin, hlin⟩
  let YPr : Matrix (Fin 3) (Fin 3) ℝ := snapshotMatrix tcLinearSampleSnapshots tcTheta
  let YInv : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1 / 2, 0, -1 / 2], ![0, 1, 0], ![1 / 2, 0, 1 / 2]]
  have hmul₁ : YPr * YInv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [YPr, YInv, tcLinearSampleSnapshots, tcTheta,
      snapshotMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hmul₂ : YInv * YPr = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [YPr, YInv, tcLinearSampleSnapshots, tcTheta,
      snapshotMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hmp : matrixMoorePenrose YPr = YInv :=
    (eq_matrixMoorePenrose_iff.mpr ⟨by rw [hmul₁, Matrix.one_mul], by rw [hmul₂, Matrix.one_mul],
      hmul₁ ▸ Matrix.isHermitian_one, hmul₂ ▸ Matrix.isHermitian_one⟩).symm
  have hfw : snapshotMatrix (tcLinearFlow Δ ∘ tcLinearSampleSnapshots) tcTheta =
      YPr * tcLinearKoopmanMatrix Δ := by
    ext i j; rw [snapshotMatrix_apply, Function.comp_apply,
      congrFun ((tcLinearFlow_isKoopmanInvariantOn Δ).map_apply
        (tcLinearSampleSnapshots i) (mem_univ _)) j,
      tcLinearKoopmanMatrix, Matrix.mulVec_diagonal, Matrix.mul_diagonal]
    dsimp only [YPr]; rw [snapshotMatrix_apply]; ring
  rw [edmdSnapshotOperator_def, edmdOperator_def]
  change matrixMoorePenrose YPr *
      snapshotMatrix (tcLinearFlow Δ ∘ tcLinearSampleSnapshots) tcTheta = _
  rw [hmp, hfw, ← Matrix.mul_assoc, hmul₂, Matrix.one_mul]

/-- Linear independence of `tcPsi`, exact Koopman mode expansions of `id` and
`parabolicHomeomorph` with mode vectors `![[1, 0], [0, 1], [0, -1]]`, and mode uniqueness. -/
theorem tcPsi_linearIndependent_and_modeExpansion (Δ : ℝ) :
    let φ : Fin 3 → (Fin 2 → ℝ) → ℝ := fun j x ↦ tcPsi x j
    let μ : Fin 3 → ℝ := ![Real.exp (-Δ), Real.exp (-Δ), Real.exp (-2 * Δ)]
    let ϑ : Fin 3 → Fin 2 → ℝ := ![(![1, 0] : Fin 2 → ℝ), ![0, 1], ![0, -1]]
    LinearIndependent ℝ φ ∧ IsKoopmanModeExpansion (tcNonlinearFlow Δ) id μ φ ϑ ∧
      IsKoopmanModeExpansion (tcLinearFlow Δ) (⇑parabolicHomeomorph) μ
        (fun j ↦ φ j ∘ ⇑parabolicHomeomorph) ϑ ∧
      ∀ ϑ' : Fin 3 → Fin 2 → ℝ, (∀ y : Fin 2 → ℝ, parabolicHomeomorph y =
        ∑ j : Fin 3, (φ j ∘ ⇑parabolicHomeomorph) y • ϑ' j) → ϑ' = ϑ := by
  intro φ μ ϑ
  have hli : LinearIndependent ℝ φ :=
    (linearIndependent_comp_homeomorph_iff parabolicHomeomorph).mp <|
      Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
        have h1 := congrFun hc ![1, 0]; have h2 := congrFun hc ![0, 1]
        have h3 := congrFun hc ![-1, 0]; simp [Fin.sum_univ_three, φ, tcPsi] at h1 h2 h3
        match j with | 0 => linarith | 1 => linarith | 2 => linarith
  have hsum_id (x : Fin 2 → ℝ) : id x = ∑ j : Fin 3, φ j x • ϑ j := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_three, φ, ϑ, tcPsi]
  have hkmd : IsKoopmanModeExpansion (tcNonlinearFlow Δ) id μ φ ϑ :=
    ⟨fun j ↦ funext fun x ↦ by
      rw [Dynamics.Semigroup.discreteKoopmanLinearMap_apply, Pi.smul_apply, smul_eq_mul]
      simpa [φ, μ, tcLinearKoopmanMatrix, Matrix.mulVec_diagonal] using
        congrFun ((tcNonlinearFlow_isKoopmanInvariantOn Δ).map_apply x (mem_univ x)) j,
     fun _ ↦ Summable.of_finite, fun x ↦ by rw [tsum_fintype]; exact hsum_id x⟩
  exact ⟨hli, hkmd,
    (isKoopmanModeExpansion_conjugacy_iff (parabolicHomeomorph_isTopologicalConjugacy Δ)).mp hkmd,
    fun ϑ' hϑ' ↦
      ((koopmanModes_unique_of_linearIndependent parabolicHomeomorph hli hsum_id hϑ').2).symm⟩

/-- Stitched Koopman invariance across `{x | x₁ > 0}` and `{x | x₁ < 0}` of `tcNonlinearFlow Δ`,
together with `ℝˣ`-equivariance of `tcLinearFlow Δ`. -/
theorem tcNonlinearFlow_stitched_halfPlanes_isKoopmanInvariantOn (Δ : ℝ) :
    let MRight : Set (Fin 2 → ℝ) := {x | 0 < x 0}
    let MLeft : Set (Fin 2 → ℝ) := {x | x 0 < 0}
    Disjoint MRight MLeft ∧ MulAction.IsEquivariant ℝˣ (tcLinearFlow Δ) ∧
      IsKoopmanInvariantOn (tcNonlinearFlow Δ) (MRight ∪ MLeft)
        (stitchedObservable ![MRight, MLeft] ![tcPsi, tcPsi])
        (Matrix.blockDiagonal' ![tcLinearKoopmanMatrix Δ, tcLinearKoopmanMatrix Δ]) := by
  intro MRight MLeft
  have hdisj : Disjoint MRight MLeft :=
    Set.disjoint_left.mpr fun x (hxr : 0 < x 0) (hxl : x 0 < 0) ↦ lt_asymm hxr hxl
  have hinvR : IsPositivelyInvariant (tcNonlinearFlow Δ) MRight :=
    isPositivelyInvariant_iff_mapsTo.mpr fun _ hx ↦ mul_pos (Real.exp_pos _) hx
  have hinvL : IsPositivelyInvariant (tcNonlinearFlow Δ) MLeft :=
    isPositivelyInvariant_iff_mapsTo.mpr fun _ hx ↦ mul_neg_of_pos_of_neg (Real.exp_pos _) hx
  refine ⟨hdisj, fun g y ↦ by
      ext i; fin_cases i <;> simp [tcLinearFlow, Units.smul_def, smul_eq_mul, mul_left_comm],
    isKoopmanInvariantOn_iff.mpr
      ⟨isPositivelyInvariant_iff_mapsTo.mpr (hinvR.mapsTo.union_union hinvL.mapsTo), fun x hx ↦ ?_⟩⟩
  have hglobal := (tcNonlinearFlow_isKoopmanInvariantOn Δ).map_apply x (mem_univ x)
  rcases hx with hxR | hxL
  · have hxR' := hinvR.apply_mem hxR
    ext ⟨b, j⟩; fin_cases b
    · simpa [stitchedObservable_apply, Matrix.blockDiagonal'_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_sigma, hxR, hxR',
        Set.disjoint_left.mp hdisj hxR] using congrFun hglobal j
    · simp [stitchedObservable_apply, Matrix.blockDiagonal'_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_sigma,
        Set.disjoint_left.mp hdisj hxR, Set.disjoint_left.mp hdisj hxR']
  · have hxL' := hinvL.apply_mem hxL
    ext ⟨b, j⟩; fin_cases b
    · simp [stitchedObservable_apply, Matrix.blockDiagonal'_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_sigma,
        Set.disjoint_right.mp hdisj hxL, Set.disjoint_right.mp hdisj hxL']
    · simpa [stitchedObservable_apply, Matrix.blockDiagonal'_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_sigma, Set.disjoint_right.mp hdisj hxL,
        hxL, hxL'] using congrFun hglobal j

end TopologicallyConjugatePlanarSystems

end Papers.arxiv_2106_15678
