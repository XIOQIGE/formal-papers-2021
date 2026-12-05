module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Oster, Leon Sallandt, Reinhold
   Schneider, "Approximating Optimal feedback Controllers of Finite Horizon Control Problems
   Using Hierarchical Tensor Formats", arXiv:2104.06108, https://arxiv.org/abs/2104.06108, DOI:
   https://doi.org/10.1137/21m1412190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Papers.arxiv_2104_06108.BellmanValue

/-!
# Control-Affine HJB Hamiltonian, Viscosity Consistency, and Bellman Viscosity Existence

This module formalizes the control-affine Hamilton-Jacobi-Bellman (HJB) Hamiltonian, its closed
quadratic completion-of-squares formula, terminal-value viscosity subsolutions and supersolutions,
classical $C^1$ consistency, spatial local Lipschitz and joint continuity regularity, and viscosity
existence of the optimal value function $v^*$ from the Bellman dynamic programming principle under
standard Lean axioms for Section 2 of Oster, Sallandt, and Schneider (`arXiv:2104.06108`).

## Main declarations

* `Papers.arxiv_2104_06108.hjbHamiltonian`,
  `Papers.arxiv_2104_06108.existsUnique_hjbHamiltonian_maximizer`,
  `Papers.arxiv_2104_06108.hjbHamiltonian_eq_quadratic_closed_form`.
* `Papers.arxiv_2104_06108.IsHJBSubsolutionOn`,
  `Papers.arxiv_2104_06108.IsHJBSupersolutionOn`,
  `Papers.arxiv_2104_06108.IsTerminalHJBViscositySolution`,
  `Papers.arxiv_2104_06108.IsForwardSignPrintedHJBSolution`,
  `Papers.arxiv_2104_06108.isHJBSubsolutionOn_and_supersolutionOn_iff_eq_zero_of_contDiffOn`.
* `Papers.arxiv_2104_06108.isHJBSubsolutionOn_optimalValueFun`,
  `Papers.arxiv_2104_06108.isHJBSupersolutionOn_optimalValueFun`,
  `Papers.arxiv_2104_06108.isTerminalHJBViscositySolution_optimalValueFun`.

## Source correspondence

* `main.tex` (`arXiv:2104.06108`):
  - Lines 407–417 (Theorem 2, citing M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and
    Viscosity Solutions of Hamilton-Jacobi-Bellman Equations*, Birkhäuser, 1997, and M. Bardi and
    F. Da Lio, *On the Bellman equation for some unbounded control problems*, NoDEA 4 (1997),
    491–510): `hjbHamiltonian`, `IsTerminalHJBViscositySolution`,
    `isTerminalHJBViscositySolution_optimalValueFun`.

## Formalization notes

Line 414 prints $+\partial_t v^*(t, x) + \sup_u [-\nabla v^*(t, x) \cdot (f + g u) - \ell] = 0$
with terminal condition $v(T, \cdot) = c_T$; for a terminal-value minimization problem the backward
HJB equation carries $-\partial_t v^*(t, x) + H(t, x, \nabla_x v^*(t, x)) = 0$
(`IsTerminalHJBViscositySolution` vs. `IsForwardSignPrintedHJBSolution`; comparison, uniqueness,
and smooth coercive linear-quadratic counterexamples are formalized in `ViscosityHJBComparison`).
-/

public section

namespace Papers.arxiv_2104_06108

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace NNReal

/-! ### 1. Control-Affine HJB Hamiltonian and Quadratic Closed Form -/

section Hamiltonian

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Control-affine Hamilton-Jacobi-Bellman Hamiltonian
$H(t, x, p) = \sup_{u \in U} \bigl(-\langle p, f(t, x) + g(t, x) u\rangle_{\mathbb{R}}
- \ell(t, x, u)\bigr)$. -/
noncomputable def hjbHamiltonian (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (t : ℝ) (x p : E) : ℝ :=
  sSup (Set.range fun u : U ↦
    -⟪p, controlAffineRHS f g t x u⟫_ℝ - quadControlRunningCost c R t x u)

/-- Function-level unfolding of `hjbHamiltonian`. -/
theorem hjbHamiltonian_def (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) :
    hjbHamiltonian f g c R = fun t x p ↦ sSup (Set.range fun u : U ↦
      -⟪p, controlAffineRHS f g t x u⟫_ℝ - quadControlRunningCost c R t x u) := by
  rfl

@[simp, grind =]
theorem hjbHamiltonian_apply (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (t : ℝ) (x p : E) :
    hjbHamiltonian f g c R t x p = sSup (Set.range fun u : U ↦
      -⟪p, controlAffineRHS f g t x u⟫_ℝ - quadControlRunningCost c R t x u) := by
  rfl

/-- Pointwise quadratic upper bound on the HJB Hamiltonian integrand under uniform coercivity
$\ell_0 \|u\|^2 \le \langle u, R(t) u\rangle_{\mathbb{R}}$ with $\ell_0 > 0$. -/
theorem hjbHamiltonian_integrand_le {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {t ℓ₀ : ℝ} {x p : E}
    (hℓ₀ : 0 < ℓ₀) (hR : ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R t u⟫_ℝ) (u : U) :
    -⟪p, controlAffineRHS f g t x u⟫_ℝ - quadControlRunningCost c R t x u ≤
      -⟪p, f t x⟫_ℝ - c t x + ‖p‖ ^ 2 * ‖g t x‖ ^ 2 / (4 * ℓ₀) := by
  rw [controlAffineRHS_apply, quadControlRunningCost_apply, inner_add_right]
  have hlin : -⟪p, g t x u⟫_ℝ ≤ ‖p‖ * ‖g t x‖ * ‖u‖ := by
    calc -⟪p, g t x u⟫_ℝ ≤ |⟪p, g t x u⟫_ℝ| := neg_le_abs _
      _ ≤ ‖p‖ * ‖g t x u‖ := abs_real_inner_le_norm p (g t x u)
      _ ≤ ‖p‖ * (‖g t x‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left ((g t x).le_opNorm u) (norm_nonneg p)
      _ = ‖p‖ * ‖g t x‖ * ‖u‖ := by ring
  have hquad := hR u
  have hsq : 0 ≤ (2 * ℓ₀ * ‖u‖ - ‖p‖ * ‖g t x‖) ^ 2 := sq_nonneg _
  have hyoung : ‖p‖ * ‖g t x‖ * ‖u‖ - ℓ₀ * ‖u‖ ^ 2 ≤ ‖p‖ ^ 2 * ‖g t x‖ ^ 2 / (4 * ℓ₀) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Boundedness above of the HJB Hamiltonian range under uniform quadratic control coercivity. -/
theorem bddAbove_hjbHamiltonian_range {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {t ℓ₀ : ℝ} {x p : E}
    (hℓ₀ : 0 < ℓ₀) (hR : ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R t u⟫_ℝ) :
    BddAbove (Set.range fun u : U ↦
      -⟪p, controlAffineRHS f g t x u⟫_ℝ - quadControlRunningCost c R t x u) :=
  ⟨-⟪p, f t x⟫_ℝ - c t x + ‖p‖ ^ 2 * ‖g t x‖ ^ 2 / (4 * ℓ₀), by
    rintro _ ⟨u, rfl⟩
    exact hjbHamiltonian_integrand_le hℓ₀ hR u⟩

/-- Every control $u \in U$ gives a lower bound on `hjbHamiltonian` when `R t` is coercive. -/
theorem le_hjbHamiltonian {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {t ℓ₀ : ℝ} {x p : E}
    (hℓ₀ : 0 < ℓ₀) (hR : ∀ v : U, ℓ₀ * ‖v‖ ^ 2 ≤ ⟪v, R t v⟫_ℝ) (u : U) :
    -⟪p, controlAffineRHS f g t x u⟫_ℝ - quadControlRunningCost c R t x u ≤
      hjbHamiltonian f g c R t x p := by
  rw [hjbHamiltonian_apply]
  exact le_csSup (bddAbove_hjbHamiltonian_range hℓ₀ hR) ⟨u, rfl⟩

/-- Upper bound criterion for `hjbHamiltonian` (valid without coercivity since $0 \in U$). -/
theorem hjbHamiltonian_le {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {t B : ℝ} {x p : E}
    (hB : ∀ u : U, -⟪p, controlAffineRHS f g t x u⟫_ℝ - quadControlRunningCost c R t x u ≤ B) :
    hjbHamiltonian f g c R t x p ≤ B := by
  rw [hjbHamiltonian_apply]
  exact csSup_le ⟨_, ⟨0, rfl⟩⟩ (by rintro _ ⟨u, rfl⟩; exact hB u)

/-- Exact upper-bound characterization of `hjbHamiltonian` under quadratic control coercivity. -/
theorem hjbHamiltonian_le_iff {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {t ℓ₀ B : ℝ} {x p : E}
    (hℓ₀ : 0 < ℓ₀) (hR : ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R t u⟫_ℝ) :
    hjbHamiltonian f g c R t x p ≤ B ↔
      ∀ u : U, -⟪p, controlAffineRHS f g t x u⟫_ℝ - quadControlRunningCost c R t x u ≤ B := by
  constructor
  · intro h u
    exact (le_hjbHamiltonian hℓ₀ hR u).trans h
  · exact hjbHamiltonian_le

omit [InnerProductSpace ℝ U] in
/-- Superlinear running-cost coercivity $\ell_0 \|u\|^\delta$ with $1 \le \sigma < \delta$
dominates polynomial control growth $C_0 + C_1 \|u\|^\sigma$ for large $\|u\|$. -/
theorem exists_norm_bound_superlinear_coercivity {σ δ ℓ₀ C₀ C₁ B : ℝ}
    (_hσ : 1 ≤ σ) (hσδ : σ < δ) (hℓ₀ : 0 < ℓ₀) :
    ∃ M_u : ℝ, 0 ≤ M_u ∧ ∀ u : U, M_u ≤ ‖u‖ →
      B + (C₀ + |C₁| * ‖u‖ ^ σ) ≤ ℓ₀ * ‖u‖ ^ δ := by
  have hsub : 0 < δ - σ := sub_pos.mpr hσδ
  have hlim : Tendsto (fun r : ℝ ↦ ℓ₀ * r ^ δ - |C₁| * r ^ σ - C₀ - B) atTop atTop := by
    have h1 : Tendsto (fun r : ℝ ↦ r ^ σ * (ℓ₀ * r ^ (δ - σ) - |C₁|)) atTop atTop := by
      refine Tendsto.atTop_mul_atTop₀ (tendsto_rpow_atTop (by linarith)) ?_
      exact Tendsto.atTop_add (Tendsto.const_mul_atTop hℓ₀ (tendsto_rpow_atTop hsub))
        tendsto_const_nhds
    have h2 : (fun r : ℝ ↦ r ^ σ * (ℓ₀ * r ^ (δ - σ) - |C₁|) - (C₀ + B)) =ᶠ[atTop]
        fun r : ℝ ↦ ℓ₀ * r ^ δ - |C₁| * r ^ σ - C₀ - B := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hpow : r ^ σ * r ^ (δ - σ) = r ^ δ := by
        rw [← Real.rpow_add hr, add_sub_cancel]
      linarith [congrArg (ℓ₀ * ·) hpow]
    exact (Tendsto.atTop_add h1 tendsto_const_nhds).congr' h2
  obtain ⟨M, hM⟩ := (tendsto_atTop.mp hlim 0).exists_forall_of_atTop
  refine ⟨max M 0, le_max_right M 0, fun u hu ↦ ?_⟩
  have hMu : M ≤ ‖u‖ := (le_max_left M 0).trans hu
  linarith [hM ‖u‖ hMu]

end Hamiltonian

section HamiltonianClosedForm

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

omit [CompleteSpace U] in
private theorem isCoercive_innerSL_comp {R_op : U →L[ℝ] U} {ℓ₀ : ℝ}
    (hℓ₀ : 0 < ℓ₀) (hR : ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R_op u⟫_ℝ) :
    IsCoercive ((innerSL ℝ (E := U)).comp R_op) := by
  refine ⟨ℓ₀, hℓ₀, fun u ↦ ?_⟩
  simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm, sq,
    mul_assoc] using hR u

/-- Lax-Milgram continuous linear equivalence induced by a coercive operator `R_op : U →L[ℝ] U`
on a complete real Hilbert space. -/
noncomputable def coerciveOperatorEquiv {R_op : U →L[ℝ] U} {ℓ₀ : ℝ}
    (hℓ₀ : 0 < ℓ₀) (hR : ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R_op u⟫_ℝ) : U ≃L[ℝ] U :=
  (isCoercive_innerSL_comp hℓ₀ hR).continuousLinearEquivOfBilin

@[simp]
theorem coerciveOperatorEquiv_apply {R_op : U →L[ℝ] U} {ℓ₀ : ℝ}
    (hℓ₀ : 0 < ℓ₀) (hR : ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R_op u⟫_ℝ) (u : U) :
    coerciveOperatorEquiv hℓ₀ hR u = R_op u := by
  refine ext_inner_right ℝ fun w ↦ ?_
  change ⟪(isCoercive_innerSL_comp hℓ₀ hR).continuousLinearEquivOfBilin u, w⟫_ℝ = ⟪R_op u, w⟫_ℝ
  rw [IsCoercive.continuousLinearEquivOfBilin_apply]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]

@[simp]
theorem apply_coerciveOperatorEquiv_symm {R_op : U →L[ℝ] U} {ℓ₀ : ℝ}
    (hℓ₀ : 0 < ℓ₀) (hR : ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R_op u⟫_ℝ) (w : U) :
    R_op ((coerciveOperatorEquiv hℓ₀ hR).symm w) = w := by
  rw [← coerciveOperatorEquiv_apply hℓ₀ hR, ContinuousLinearEquiv.apply_symm_apply]

/-- Norm bound $\|(R(t))^{-1} w\| \le \ell_0^{-1} \|w\|$ for a coercive operator on $U$. -/
theorem norm_coerciveOperatorEquiv_symm_le {R_op : U →L[ℝ] U} {ℓ₀ : ℝ}
    (hℓ₀ : 0 < ℓ₀) (hR : ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R_op u⟫_ℝ) (w : U) :
    ‖(coerciveOperatorEquiv hℓ₀ hR).symm w‖ ≤ ℓ₀⁻¹ * ‖w‖ := by
  set u := (coerciveOperatorEquiv hℓ₀ hR).symm w
  by_cases hu : ‖u‖ = 0
  · rw [hu]; positivity
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    have h1 : ℓ₀ * ‖u‖ ^ 2 ≤ ‖u‖ * ‖w‖ := by
      calc ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R_op u⟫_ℝ := hR u
        _ = ⟪u, w⟫_ℝ := by rw [apply_coerciveOperatorEquiv_symm]
        _ ≤ ‖u‖ * ‖w‖ := real_inner_le_norm u w
    rw [inv_mul_eq_div, le_div_iff₀ hℓ₀]
    nlinarith

/-- **Completion of squares and unique maximizer of the control-affine HJB Hamiltonian.**
When $R(t)$ is symmetric and uniformly coercive ($\ell_0 > 0$), there exists a unique control
$u_{\mathrm{opt}} \in U$ solving $R(t) u_{\mathrm{opt}} = -\tfrac{1}{2} g(t, x)^* p$, satisfying
$\|u_{\mathrm{opt}}\| \le \tfrac{1}{2 \ell_0} \|g(t, x)\| \|p\|$ and attaining the closed-form
supremum
$H(t, x, p) = -\langle p, f(t, x)\rangle_{\mathbb{R}} - c(t, x)
+ \langle u_{\mathrm{opt}}, R(t) u_{\mathrm{opt}}\rangle_{\mathbb{R}}$. -/
theorem existsUnique_hjbHamiltonian_maximizer
    (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U))
    {t ℓ₀ : ℝ} (x p : E)
    (hR_symm : ∀ u w : U, ⟪R t u, w⟫_ℝ = ⟪u, R t w⟫_ℝ)
    (hℓ₀ : 0 < ℓ₀) (hR_coerc : ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R t u⟫_ℝ) :
    ∃! u_opt : U, R t u_opt = -(1 / 2 : ℝ) • (g t x).adjoint p ∧
      ‖u_opt‖ ≤ (1 / (2 * ℓ₀)) * ‖g t x‖ * ‖p‖ ∧
      (∀ u : U,
        -⟪p, controlAffineRHS f g t x u⟫_ℝ - quadControlRunningCost c R t x u =
          -⟪p, f t x⟫_ℝ - c t x + ⟪u_opt, R t u_opt⟫_ℝ - ⟪u - u_opt, R t (u - u_opt)⟫_ℝ) ∧
      hjbHamiltonian f g c R t x p = -⟪p, f t x⟫_ℝ - c t x + ⟪u_opt, R t u_opt⟫_ℝ := by
  let e := coerciveOperatorEquiv hℓ₀ hR_coerc
  let b : U := -(1 / 2 : ℝ) • (g t x).adjoint p
  let u_opt : U := e.symm b
  have hRu : R t u_opt = b := apply_coerciveOperatorEquiv_symm hℓ₀ hR_coerc b
  have hnorm : ‖u_opt‖ ≤ (1 / (2 * ℓ₀)) * ‖g t x‖ * ‖p‖ := by
    have h1 := norm_coerciveOperatorEquiv_symm_le hℓ₀ hR_coerc b
    have hb : ‖b‖ ≤ (1 / 2 : ℝ) * (‖g t x‖ * ‖p‖) := by
      dsimp only [b]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖(g t x).adjoint p‖ ≤ ‖(g t x).adjoint‖ * ‖p‖ := ((g t x).adjoint).le_opNorm p
        _ = ‖g t x‖ * ‖p‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
    calc ‖u_opt‖ ≤ ℓ₀⁻¹ * ‖b‖ := h1
      _ ≤ ℓ₀⁻¹ * ((1 / 2 : ℝ) * (‖g t x‖ * ‖p‖)) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hℓ₀.le)
      _ = (1 / (2 * ℓ₀)) * ‖g t x‖ * ‖p‖ := by field_simp
  have hcomp : ∀ u : U,
      -⟪p, controlAffineRHS f g t x u⟫_ℝ - quadControlRunningCost c R t x u =
        -⟪p, f t x⟫_ℝ - c t x + ⟪u_opt, R t u_opt⟫_ℝ - ⟪u - u_opt, R t (u - u_opt)⟫_ℝ := by
    intro u
    have hadj : ⟪p, g t x u⟫_ℝ = -2 * ⟪u, R t u_opt⟫_ℝ := by
      have h1 : ⟪u, R t u_opt⟫_ℝ = -(1 / 2 : ℝ) * ⟪p, g t x u⟫_ℝ := by
        rw [hRu]; dsimp only [b]
        rw [real_inner_smul_right, real_inner_comm, ContinuousLinearMap.adjoint_inner_left]
      linarith
    have hsymm_u : ⟪u_opt, R t u⟫_ℝ = ⟪u, R t u_opt⟫_ℝ := by
      rw [← hR_symm u_opt u, real_inner_comm]
    have hexpand : ⟪u - u_opt, R t (u - u_opt)⟫_ℝ =
        ⟪u, R t u⟫_ℝ - 2 * ⟪u, R t u_opt⟫_ℝ + ⟪u_opt, R t u_opt⟫_ℝ := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsymm_u]
      ring
    rw [controlAffineRHS_apply, quadControlRunningCost_apply, inner_add_right, hadj, hexpand]
    ring
  have hH : hjbHamiltonian f g c R t x p = -⟪p, f t x⟫_ℝ - c t x + ⟪u_opt, R t u_opt⟫_ℝ := by
    rw [hjbHamiltonian_apply]
    refine IsGreatest.csSup_eq ⟨⟨u_opt, ?_⟩, ?_⟩
    · dsimp only
      rw [hcomp u_opt, sub_self, map_zero, inner_zero_right, sub_zero]
    · rintro _ ⟨u, rfl⟩
      dsimp only
      rw [hcomp u]
      have hnn : 0 ≤ ⟪u - u_opt, R t (u - u_opt)⟫_ℝ :=
        (mul_nonneg hℓ₀.le (sq_nonneg _)).trans (hR_coerc (u - u_opt))
      linarith
  refine ⟨u_opt, ⟨hRu, hnorm, hcomp, hH⟩, fun u' hu' ↦ ?_⟩
  have heq : e u' = e u_opt := by
    rw [coerciveOperatorEquiv_apply, coerciveOperatorEquiv_apply, hu'.1, hRu]
  exact e.injective heq

/-- Closed-form quadratic formula for `hjbHamiltonian` in terms of $(R(t))^{-1}$:
$H(t, x, p) = -\langle p, f(t, x)\rangle_{\mathbb{R}} - c(t, x)
+ \tfrac{1}{4} \langle g(t, x)^* p, (R(t))^{-1} g(t, x)^* p\rangle_{\mathbb{R}}$. -/
theorem hjbHamiltonian_eq_quadratic_closed_form
    (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E)) (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U))
    {t ℓ₀ : ℝ} (x p : E)
    (hR_symm : ∀ u w : U, ⟪R t u, w⟫_ℝ = ⟪u, R t w⟫_ℝ)
    (hℓ₀ : 0 < ℓ₀) (hR_coerc : ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R t u⟫_ℝ) :
    hjbHamiltonian f g c R t x p =
      -⟪p, f t x⟫_ℝ - c t x +
        (1 / 4 : ℝ) * ⟪(g t x).adjoint p,
          (coerciveOperatorEquiv hℓ₀ hR_coerc).symm ((g t x).adjoint p)⟫_ℝ := by
  obtain ⟨u_opt, ⟨hRu, _, _, hH⟩, _⟩ :=
    existsUnique_hjbHamiltonian_maximizer f g c R x p hR_symm hℓ₀ hR_coerc
  rw [hH]
  let e := coerciveOperatorEquiv hℓ₀ hR_coerc
  have hu_eq : u_opt = -(1 / 2 : ℝ) • e.symm ((g t x).adjoint p) := by
    apply e.injective
    rw [coerciveOperatorEquiv_apply, hRu, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  rw [hRu, hu_eq, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm ((coerciveOperatorEquiv hℓ₀ hR_coerc).symm ((g t x).adjoint p))]
  ring

end HamiltonianClosedForm

/-! ### 2. Terminal-Value HJB Viscosity Definitions and Classical Consistency -/

section ViscosityDefs

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Viscosity subsolution of the backward terminal-value HJB equation
$-\partial_t v(t, x) + H(t, x, \nabla_x v(t, x)) = 0$ on $I \times \Omega$. -/
def IsHJBSubsolutionOn (H : ℝ → E → E → ℝ) (I : Set ℝ) (Ω : Set E) (v : ℝ → E → ℝ) : Prop :=
  ∀ t₀ ∈ I, ∀ x₀ ∈ Ω, ∀ φ : ℝ → E → ℝ,
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    IsLocalMax (fun q : ℝ × E ↦ v q.1 q.2 - φ q.1 q.2) (t₀, x₀) →
    -deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀) ≤ 0

/-- Definitional unfolding of `IsHJBSubsolutionOn`. -/
theorem isHJBSubsolutionOn_def (H : ℝ → E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (v : ℝ → E → ℝ) :
    IsHJBSubsolutionOn H I Ω v =
      (∀ t₀ ∈ I, ∀ x₀ ∈ Ω, ∀ φ : ℝ → E → ℝ,
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        IsLocalMax (fun q : ℝ × E ↦ v q.1 q.2 - φ q.1 q.2) (t₀, x₀) →
        -deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀) ≤ 0) := by
  rfl

@[simp, grind =]
theorem isHJBSubsolutionOn_iff {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {v : ℝ → E → ℝ} :
    IsHJBSubsolutionOn H I Ω v ↔
      ∀ t₀ ∈ I, ∀ x₀ ∈ Ω, ∀ φ : ℝ → E → ℝ,
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        IsLocalMax (fun q : ℝ × E ↦ v q.1 q.2 - φ q.1 q.2) (t₀, x₀) →
        -deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀) ≤ 0 := by
  rfl

/-- Viscosity supersolution of the backward terminal-value HJB equation
$-\partial_t v(t, x) + H(t, x, \nabla_x v(t, x)) = 0$ on $I \times \Omega$. -/
def IsHJBSupersolutionOn (H : ℝ → E → E → ℝ) (I : Set ℝ) (Ω : Set E) (v : ℝ → E → ℝ) : Prop :=
  ∀ t₀ ∈ I, ∀ x₀ ∈ Ω, ∀ ψ : ℝ → E → ℝ,
    ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) →
    IsLocalMin (fun q : ℝ × E ↦ v q.1 q.2 - ψ q.1 q.2) (t₀, x₀) →
    0 ≤ -deriv (fun t ↦ ψ t x₀) t₀ + H t₀ x₀ (gradient (ψ t₀) x₀)

/-- Definitional unfolding of `IsHJBSupersolutionOn`. -/
theorem isHJBSupersolutionOn_def (H : ℝ → E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (v : ℝ → E → ℝ) :
    IsHJBSupersolutionOn H I Ω v =
      (∀ t₀ ∈ I, ∀ x₀ ∈ Ω, ∀ ψ : ℝ → E → ℝ,
        ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) →
        IsLocalMin (fun q : ℝ × E ↦ v q.1 q.2 - ψ q.1 q.2) (t₀, x₀) →
        0 ≤ -deriv (fun t ↦ ψ t x₀) t₀ + H t₀ x₀ (gradient (ψ t₀) x₀)) := by
  rfl

@[simp, grind =]
theorem isHJBSupersolutionOn_iff {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {v : ℝ → E → ℝ} :
    IsHJBSupersolutionOn H I Ω v ↔
      ∀ t₀ ∈ I, ∀ x₀ ∈ Ω, ∀ ψ : ℝ → E → ℝ,
        ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) →
        IsLocalMin (fun q : ℝ × E ↦ v q.1 q.2 - ψ q.1 q.2) (t₀, x₀) →
        0 ≤ -deriv (fun t ↦ ψ t x₀) t₀ + H t₀ x₀ (gradient (ψ t₀) x₀) := by
  rfl

/-- Terminal-value HJB viscosity solution on $[0, T] \times E$ with terminal datum
$v(T, x) = c_T(x)$ and backward Hamiltonian equation
$-\partial_t v(t, x) + H(t, x, \nabla_x v(t, x)) = 0$ on $(0, T) \times E$. -/
def IsTerminalHJBViscositySolution (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (c_T : E → ℝ) (T : ℝ) (v : ℝ → E → ℝ) : Prop :=
  ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Set.univ) ∧
    (∀ x : E, v T x = c_T x) ∧
    IsHJBSubsolutionOn (hjbHamiltonian f g c R) (Ioo 0 T) Set.univ v ∧
    IsHJBSupersolutionOn (hjbHamiltonian f g c R) (Ioo 0 T) Set.univ v

/-- Definitional unfolding of `IsTerminalHJBViscositySolution`. -/
theorem isTerminalHJBViscositySolution_def (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (c_T : E → ℝ) (T : ℝ) (v : ℝ → E → ℝ) :
    IsTerminalHJBViscositySolution f g c R c_T T v =
      (ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Set.univ) ∧
        (∀ x : E, v T x = c_T x) ∧
        IsHJBSubsolutionOn (hjbHamiltonian f g c R) (Ioo 0 T) Set.univ v ∧
        IsHJBSupersolutionOn (hjbHamiltonian f g c R) (Ioo 0 T) Set.univ v) := by
  rfl

@[simp, grind =]
theorem isTerminalHJBViscositySolution_iff {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c_T : E → ℝ} {T : ℝ} {v : ℝ → E → ℝ} :
    IsTerminalHJBViscositySolution f g c R c_T T v ↔
      ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Set.univ) ∧
        (∀ x : E, v T x = c_T x) ∧
        IsHJBSubsolutionOn (hjbHamiltonian f g c R) (Ioo 0 T) Set.univ v ∧
        IsHJBSupersolutionOn (hjbHamiltonian f g c R) (Ioo 0 T) Set.univ v := by
  rfl

/-- Viscosity solution predicate with the forward time-derivative sign
$+\partial_t v(t, x) + H(t, x, \nabla_x v(t, x)) = 0$ and terminal condition $v(T, \cdot) = c_T$. -/
def IsForwardSignPrintedHJBSolution (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (c_T : E → ℝ) (T : ℝ) (v : ℝ → E → ℝ) : Prop :=
  ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Set.univ) ∧
    (∀ x : E, v T x = c_T x) ∧
    (∀ t₀ ∈ Ioo 0 T, ∀ x₀ : E, ∀ φ : ℝ → E → ℝ,
      ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
      IsLocalMax (fun q : ℝ × E ↦ v q.1 q.2 - φ q.1 q.2) (t₀, x₀) →
      deriv (fun t ↦ φ t x₀) t₀ + hjbHamiltonian f g c R t₀ x₀ (gradient (φ t₀) x₀) ≤ 0) ∧
    (∀ t₀ ∈ Ioo 0 T, ∀ x₀ : E, ∀ ψ : ℝ → E → ℝ,
      ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) →
      IsLocalMin (fun q : ℝ × E ↦ v q.1 q.2 - ψ q.1 q.2) (t₀, x₀) →
      0 ≤ deriv (fun t ↦ ψ t x₀) t₀ + hjbHamiltonian f g c R t₀ x₀ (gradient (ψ t₀) x₀))

/-- Definitional unfolding of `IsForwardSignPrintedHJBSolution`. -/
theorem isForwardSignPrintedHJBSolution_def (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (c_T : E → ℝ) (T : ℝ) (v : ℝ → E → ℝ) :
    IsForwardSignPrintedHJBSolution f g c R c_T T v =
      (ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Set.univ) ∧
        (∀ x : E, v T x = c_T x) ∧
        (∀ t₀ ∈ Ioo 0 T, ∀ x₀ : E, ∀ φ : ℝ → E → ℝ,
          ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
          IsLocalMax (fun q : ℝ × E ↦ v q.1 q.2 - φ q.1 q.2) (t₀, x₀) →
          deriv (fun t ↦ φ t x₀) t₀ +
            hjbHamiltonian f g c R t₀ x₀ (gradient (φ t₀) x₀) ≤ 0) ∧
        (∀ t₀ ∈ Ioo 0 T, ∀ x₀ : E, ∀ ψ : ℝ → E → ℝ,
          ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) →
          IsLocalMin (fun q : ℝ × E ↦ v q.1 q.2 - ψ q.1 q.2) (t₀, x₀) →
          0 ≤ deriv (fun t ↦ ψ t x₀) t₀ +
            hjbHamiltonian f g c R t₀ x₀ (gradient (ψ t₀) x₀))) := by
  rfl

@[simp, grind =]
theorem isForwardSignPrintedHJBSolution_iff {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)}
    {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c_T : E → ℝ} {T : ℝ} {v : ℝ → E → ℝ} :
    IsForwardSignPrintedHJBSolution f g c R c_T T v ↔
      ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Set.univ) ∧
        (∀ x : E, v T x = c_T x) ∧
        (∀ t₀ ∈ Ioo 0 T, ∀ x₀ : E, ∀ φ : ℝ → E → ℝ,
          ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
          IsLocalMax (fun q : ℝ × E ↦ v q.1 q.2 - φ q.1 q.2) (t₀, x₀) →
          deriv (fun t ↦ φ t x₀) t₀ +
            hjbHamiltonian f g c R t₀ x₀ (gradient (φ t₀) x₀) ≤ 0) ∧
        (∀ t₀ ∈ Ioo 0 T, ∀ x₀ : E, ∀ ψ : ℝ → E → ℝ,
          ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) →
          IsLocalMin (fun q : ℝ × E ↦ v q.1 q.2 - ψ q.1 q.2) (t₀, x₀) →
          0 ≤ deriv (fun t ↦ ψ t x₀) t₀ +
            hjbHamiltonian f g c R t₀ x₀ (gradient (ψ t₀) x₀)) := by
  rfl

/-- Adding an additive constant to `v` preserves `IsHJBSubsolutionOn` when `H` is independent
of the zero-order value of `v`. -/
theorem IsHJBSubsolutionOn.add_const {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {v : ℝ → E → ℝ} (hv : IsHJBSubsolutionOn H I Ω v) (C : ℝ) :
    IsHJBSubsolutionOn H I Ω (fun t x ↦ v t x + C) := by
  intro t₀ ht₀ x₀ hx₀ φ hφ hmax
  refine hv t₀ ht₀ x₀ hx₀ φ hφ ?_
  filter_upwards [hmax] with q hq
  linarith

/-- Adding an additive constant to `v` preserves `IsHJBSupersolutionOn` when `H` is independent
of the zero-order value of `v`. -/
theorem IsHJBSupersolutionOn.add_const {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {v : ℝ → E → ℝ} (hv : IsHJBSupersolutionOn H I Ω v) (C : ℝ) :
    IsHJBSupersolutionOn H I Ω (fun t x ↦ v t x + C) := by
  intro t₀ ht₀ x₀ hx₀ ψ hψ hmin
  refine hv t₀ ht₀ x₀ hx₀ ψ hψ ?_
  filter_upwards [hmin] with q hq
  linarith

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem hasDerivAt_fst_of_contDiffAt [NormedSpace ℝ E] {φ : ℝ → E → ℝ} {s : ℝ} {z : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (s, z)) :
    HasDerivAt (fun τ ↦ φ τ z) (fderiv ℝ (Function.uncurry φ) (s, z) (1, 0)) s :=
  HasFDerivAt.comp_hasDerivAt (l := Function.uncurry φ) (f := fun τ ↦ (τ, z)) s
    ((hφ.differentiableAt one_ne_zero).hasFDerivAt)
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s z))

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem hasFDerivAt_snd_of_contDiffAt [NormedSpace ℝ E] {φ : ℝ → E → ℝ} {s : ℝ} {z : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (s, z)) :
    HasFDerivAt (φ s)
      ((fderiv ℝ (Function.uncurry φ) (s, z)).comp (ContinuousLinearMap.inr ℝ ℝ E)) z :=
  HasFDerivAt.comp (g := Function.uncurry φ) z
    ((hφ.differentiableAt one_ne_zero).hasFDerivAt)
    ((hasFDerivAt_const s z).prodMk (hasFDerivAt_id z))

/-- **Classical $C^1$ consistency of HJB viscosity solutions.**
If $v$ is continuously differentiable on $(0, T) \times E$, then $v$ is both a viscosity
subsolution and a viscosity supersolution on $(0, T) \times E$ if and only if $v$ satisfies the
pointwise HJB partial differential equation
$-\partial_t v(t, x) + H(t, x, \nabla_x v(t, x)) = 0$ for all $t \in (0, T)$ and $x \in E$. -/
theorem isHJBSubsolutionOn_and_supersolutionOn_iff_eq_zero_of_contDiffOn
    {H : ℝ → E → E → ℝ} {T : ℝ} {v : ℝ → E → ℝ}
    (hv : ContDiffOn ℝ 1 (Function.uncurry v) (Ioo 0 T ×ˢ Set.univ)) :
    (IsHJBSubsolutionOn H (Ioo 0 T) Set.univ v ∧
      IsHJBSupersolutionOn H (Ioo 0 T) Set.univ v) ↔
      ∀ t ∈ Ioo 0 T, ∀ x : E, -deriv (fun τ ↦ v τ x) t + H t x (gradient (v t) x) = 0 := by
  have hv_at : ∀ t ∈ Ioo 0 T, ∀ x : E, ContDiffAt ℝ 1 (Function.uncurry v) (t, x) := fun t ht x ↦
    hv.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  constructor
  · rintro ⟨hsub, hsup⟩ t ht x
    have hmax : IsLocalMax (fun q : ℝ × E ↦ v q.1 q.2 - v q.1 q.2) (t, x) := by
      simp only [sub_self]; exact isLocalMax_const
    have hmin : IsLocalMin (fun q : ℝ × E ↦ v q.1 q.2 - v q.1 q.2) (t, x) := by
      simp only [sub_self]; exact isLocalMin_const
    linarith [hsub t ht x (mem_univ x) v (hv_at t ht x) hmax,
      hsup t ht x (mem_univ x) v (hv_at t ht x) hmin]
  · intro hpde
    constructor
    · intro t₀ ht₀ x₀ _ φ hφ hmax
      have hvt := hasDerivAt_fst_of_contDiffAt (hv_at t₀ ht₀ x₀)
      have hφt := hasDerivAt_fst_of_contDiffAt hφ
      have hvx := hasFDerivAt_snd_of_contDiffAt (hv_at t₀ ht₀ x₀)
      have hφx := hasFDerivAt_snd_of_contDiffAt hφ
      have hmax_t : IsLocalMax (fun τ ↦ v τ x₀ - φ τ x₀) t₀ :=
        (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hmax
      have hderiv_eq : deriv (fun τ ↦ φ τ x₀) t₀ = deriv (fun τ ↦ v τ x₀) t₀ := by
        have hz : deriv ((fun τ ↦ v τ x₀) - fun τ ↦ φ τ x₀) t₀ = 0 := hmax_t.deriv_eq_zero
        rw [(hvt.sub hφt).deriv] at hz
        rw [hvt.deriv, hφt.deriv]
        linarith
      have hmax_x : IsLocalMax (v t₀ - φ t₀) x₀ :=
        (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hmax
      have hgrad_eq : gradient (φ t₀) x₀ = gradient (v t₀) x₀ := by
        refine ext_inner_right ℝ fun w ↦ ?_
        rw [inner_gradient_left, inner_gradient_left, hvx.fderiv, hφx.fderiv]
        have hz := ContinuousLinearMap.ext_iff.mp hmax_x.fderiv_eq_zero w
        rw [(hvx.sub hφx).fderiv, sub_apply, zero_apply] at hz
        linarith
      rw [hderiv_eq, hgrad_eq, hpde t₀ ht₀ x₀]
    · intro t₀ ht₀ x₀ _ ψ hψ hmin
      have hvt := hasDerivAt_fst_of_contDiffAt (hv_at t₀ ht₀ x₀)
      have hψt := hasDerivAt_fst_of_contDiffAt hψ
      have hvx := hasFDerivAt_snd_of_contDiffAt (hv_at t₀ ht₀ x₀)
      have hψx := hasFDerivAt_snd_of_contDiffAt hψ
      have hmin_t : IsLocalMin (fun τ ↦ v τ x₀ - ψ τ x₀) t₀ :=
        (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hmin
      have hderiv_eq : deriv (fun τ ↦ ψ τ x₀) t₀ = deriv (fun τ ↦ v τ x₀) t₀ := by
        have hz : deriv ((fun τ ↦ v τ x₀) - fun τ ↦ ψ τ x₀) t₀ = 0 := hmin_t.deriv_eq_zero
        rw [(hvt.sub hψt).deriv] at hz
        rw [hvt.deriv, hψt.deriv]
        linarith
      have hmin_x : IsLocalMin (v t₀ - ψ t₀) x₀ :=
        (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hmin
      have hgrad_eq : gradient (ψ t₀) x₀ = gradient (v t₀) x₀ := by
        refine ext_inner_right ℝ fun w ↦ ?_
        rw [inner_gradient_left, inner_gradient_left, hvx.fderiv, hψx.fderiv]
        have hz := ContinuousLinearMap.ext_iff.mp hmin_x.fderiv_eq_zero w
        rw [(hvx.sub hψx).fderiv, sub_apply, zero_apply] at hz
        linarith
      rw [hderiv_eq, hgrad_eq, hpde t₀ ht₀ x₀]

end ViscosityDefs

/-! ### 3. Viscosity Existence and Regularity of the Optimal Value Function -/

section ViscosityExistence

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Bellman dynamic programming principle on `Set.univ` under local Lipschitz regularity,
one-sided dissipative drift, and linear state growth of the control operator. -/
theorem optimalValueFun_eq_localBellmanValue_univ_of_dissipative_linear_control
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
    {c_T : E → ℝ} {t₀ t₁ T C_f C_g : ℝ} (ht₀₁ : t₀ ≤ t₁) (ht₁T : t₁ ≤ T) (x : E)
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (hlip_f : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc t₀ T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
        ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hlip_g : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc t₀ T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
        ‖g t z₁ - g t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hdiss_f : ∀ t ∈ Icc t₀ T, ∀ z : E, ⟪z, f t z⟫_ℝ ≤ C_f * (1 + ‖z‖ ^ 2))
    (hg_lin : ∀ t ∈ Icc t₀ T, ∀ z : E, ‖g t z‖ ≤ C_g * (1 + ‖z‖))
    (hc_cont : Continuous (Function.uncurry c)) (hR_cont : Continuous R)
    (hc_nn : ∀ t ∈ Icc t₀ T, ∀ z, 0 ≤ c t z) (hR_psd : ∀ t ∈ Icc t₀ T, ∀ v : U, 0 ≤ ⟪v, R t v⟫_ℝ)
    (hcT_bdd : BddBelow (range c_T)) :
    optimalValueFun f g Set.univ c R c_T T t₀ x =
      localBellmanValue f g Set.univ c R (optimalValueFun f g Set.univ c R c_T T t₁) t₀ t₁ x :=
  optimalValueFun_eq_localBellmanValue ht₀₁ ht₁T hc_cont.continuousOn hR_cont.continuousOn
    (fun t ht z _ ↦ hc_nn t ht z) hR_psd (by simpa only [image_univ] using hcT_bdd)
    ⟨0, exists_admissibleControlTrajOn_univ_of_dissipative_linear_control ht₀₁ x hf_cont hg_cont
      (fun R₀ ↦ let ⟨L, hL0, hL⟩ := hlip_f R₀
        ⟨L, hL0, fun t ht ↦ hL t (Icc_subset_Icc_right ht₁T ht)⟩)
      (fun R₀ ↦ let ⟨L, hL0, hL⟩ := hlip_g R₀
        ⟨L, hL0, fun t ht ↦ hL t (Icc_subset_Icc_right ht₁T ht)⟩)
      (fun t ht ↦ hdiss_f t (Icc_subset_Icc_right ht₁T ht))
      (fun t ht ↦ hg_lin t (Icc_subset_Icc_right ht₁T ht)) MemLp.zero⟩
    fun _ y₁ _ ↦ ⟨0, exists_admissibleControlTrajOn_univ_of_dissipative_linear_control ht₁T (y₁ t₁)
      hf_cont hg_cont
      (fun R₀ ↦ let ⟨L, hL0, hL⟩ := hlip_f R₀
        ⟨L, hL0, fun t ht ↦ hL t (Icc_subset_Icc_left ht₀₁ ht)⟩)
      (fun R₀ ↦ let ⟨L, hL0, hL⟩ := hlip_g R₀
        ⟨L, hL0, fun t ht ↦ hL t (Icc_subset_Icc_left ht₀₁ ht)⟩)
      (fun t ht ↦ hdiss_f t (Icc_subset_Icc_left ht₀₁ ht))
      (fun t ht ↦ hg_lin t (Icc_subset_Icc_left ht₀₁ ht)) MemLp.zero⟩

omit [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup U] [InnerProductSpace ℝ U] in
private theorem deriv_add_fderiv_eq_fderiv_uncurry [NormedSpace ℝ E]
    {φ : ℝ → E → ℝ} {s : ℝ} {z w : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (s, z)) :
    deriv (fun τ ↦ φ τ z) s + fderiv ℝ (φ s) z w =
      fderiv ℝ (Function.uncurry φ) (s, z) (1, w) := by
  have ht := hasDerivAt_fst_of_contDiffAt hφ
  have hx := hasFDerivAt_snd_of_contDiffAt hφ
  have hsplit : ((1 : ℝ), w) = ((1 : ℝ), (0 : E)) + ((0 : ℝ), w) := by simp
  rw [ht.deriv, hx.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    hsplit, map_add]

omit [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup U] [InnerProductSpace ℝ U] in
private theorem exists_norm_bound_on_Icc_closedBall {F : Type*} [NormedAddCommGroup F]
    {φ : ℝ → E → F} {T R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hφ_cont : Continuous (Function.uncurry φ))
    (hlip : ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc 0 T,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
        ‖φ s z₁ - φ s z₂‖ ≤ L * ‖z₁ - z₂‖) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc 0 T, ∀ z : E, ‖z‖ ≤ R₀ → ‖φ s z‖ ≤ M := by
  obtain ⟨L, hL, hLip⟩ := hlip
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (hφ_cont.comp (continuous_id.prodMk (continuous_const (y := (0 : E))))).continuousOn
  refine ⟨max M₀ 0 + L * R₀, by positivity, fun s hs z hz ↦ ?_⟩
  have hl := hLip s hs z (mem_closedBall_zero_iff.mpr hz) 0 (Metric.mem_closedBall_self hR₀)
  rw [sub_zero] at hl
  have h0 : ‖φ s 0‖ ≤ max M₀ 0 := (hM₀ s hs).trans (le_max_left _ _)
  calc ‖φ s z‖ ≤ ‖φ s 0‖ + ‖φ s z - φ s 0‖ := norm_le_insert' (φ s z) (φ s 0)
    _ ≤ max M₀ 0 + L * R₀ := add_le_add h0 (hl.trans (mul_le_mul_of_nonneg_left hz hL))

section SharedExistence

variable {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
  {c_T : E → ℝ} {T C_f C_g ℓ₀ : ℝ}
  (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
  (hlip_f : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
    ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
      ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖)
  (hlip_g : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
    ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
      ‖g t z₁ - g t z₂‖ ≤ L * ‖z₁ - z₂‖)
  (hdiss_f : ∀ t ∈ Icc 0 T, ∀ z : E, ⟪z, f t z⟫_ℝ ≤ C_f * (1 + ‖z‖ ^ 2))
  (hg_lin : ∀ t ∈ Icc 0 T, ∀ z : E, ‖g t z‖ ≤ C_g * (1 + ‖z‖))
  (hc_cont : Continuous (Function.uncurry c)) (hR_cont : Continuous R)
  (hlip_c : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
    ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
      |c t z₁ - c t z₂| ≤ L * ‖z₁ - z₂‖)
  (hlip_cT : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧
    ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
      |c_T z₁ - c_T z₂| ≤ L * ‖z₁ - z₂‖)
  (hc_nn : ∀ t ∈ Icc 0 T, ∀ z, 0 ≤ c t z) (hR_psd : ∀ t ∈ Icc 0 T, ∀ v : U, 0 ≤ ⟪v, R t v⟫_ℝ)
  (hℓ₀ : 0 < ℓ₀) (hR_coerc : ∀ t ∈ Icc 0 T, ∀ u : U, ℓ₀ * ‖u‖ ^ 2 ≤ ⟪u, R t u⟫_ℝ)
  (hcT_nn : ∀ z, 0 ≤ c_T z)

include hf_cont hg_cont hlip_f hlip_g hdiss_f hg_lin in
private theorem exists_subinterval_traj_univ {a b : ℝ}
    (h0a : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (x : E) {u : ℝ → U}
    (hu_lp : MemLp u 2 (volume.restrict (Icc a b))) :
    ∃ y : ℝ → E, IsAdmissibleControlTrajOn f g Set.univ a b x u y :=
  exists_admissibleControlTrajOn_univ_of_dissipative_linear_control hab x hf_cont hg_cont
    (fun R₀ ↦ let ⟨L, hL0, hL⟩ := hlip_f R₀
      ⟨L, hL0, fun t ht ↦ hL t ⟨h0a.trans ht.1, ht.2.trans hbT⟩⟩)
    (fun R₀ ↦ let ⟨L, hL0, hL⟩ := hlip_g R₀
      ⟨L, hL0, fun t ht ↦ hL t ⟨h0a.trans ht.1, ht.2.trans hbT⟩⟩)
    (fun t ht ↦ hdiss_f t ⟨h0a.trans ht.1, ht.2.trans hbT⟩)
    (fun t ht ↦ hg_lin t ⟨h0a.trans ht.1, ht.2.trans hbT⟩) hu_lp

include hf_cont hg_cont hlip_f hlip_g hdiss_f hg_lin hc_nn hR_psd hcT_nn in
private theorem optimalValueFun_nonneg_on_Icc {t : ℝ} (ht : t ∈ Icc 0 T) (x : E) :
    0 ≤ optimalValueFun f g Set.univ c R c_T T t x := by
  obtain ⟨y₀, hy₀⟩ := exists_subinterval_traj_univ (u := 0) hf_cont hg_cont hlip_f hlip_g
    hdiss_f hg_lin ht.1 ht.2 le_rfl x MemLp.zero
  exact optimalValueFun_nonneg ⟨_, bolzaStageCost_mem_admissibleCostSet hy₀⟩
    (fun s hs z _ ↦ hc_nn s ⟨ht.1.trans hs.1, hs.2⟩ z)
    (fun s hs v ↦ hR_psd s ⟨ht.1.trans hs.1, hs.2⟩ v) (fun z _ ↦ hcT_nn z)

include hdiss_f hg_lin in
private theorem norm_le_of_dissipative_L1_bound {a b r I_u : ℝ} {x : E} {u : ℝ → U} {y : ℝ → E}
    (h0a : 0 ≤ a) (hbT : b ≤ T) (hr : 0 ≤ r) (hx : ‖x‖ ≤ r)
    (hy : IsAdmissibleControlTrajOn f g Set.univ a b x u y)
    (hu_L1 : (∫ s in a..b, ‖u s‖) ≤ I_u) :
    ∀ s ∈ Icc a b,
      ‖y s‖ ≤ Real.sqrt ((1 + r ^ 2) * Real.exp (2 * max C_f 0 * T + 4 * max C_g 0 * I_u)) := by
  intro s hs
  set Cf' : ℝ := max C_f 0; set Cg' : ℝ := max C_g 0
  have hen := hy.one_add_norm_sq_le_of_dissipative (le_max_right C_f 0) (le_max_right C_g 0)
    (fun τ hτ ↦ (hdiss_f τ ⟨h0a.trans hτ.1, hτ.2.trans hbT⟩ (y τ)).trans
      (mul_le_mul_of_nonneg_right (le_max_left C_f 0) (by positivity)))
    (fun τ hτ ↦ (hg_lin τ ⟨h0a.trans hτ.1, hτ.2.trans hbT⟩ (y τ)).trans
      (mul_le_mul_of_nonneg_right (le_max_left C_g 0) (by positivity))) s hs
  have hm := intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
    (Filter.Eventually.of_forall fun τ ↦ by positivity)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hy.le).mpr
      (integrableOn_affine_norm_control hy.memLp_control (2 * Cf') (4 * Cg')))
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hy.le).mpr
      ((integrableOn_norm_of_memLp_two hy.memLp_control).const_mul (4 * Cg'))),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hm
  have hint : (∫ τ in a..s, (2 * Cf' + 4 * Cg' * ‖u τ‖)) ≤ 2 * Cf' * T + 4 * Cg' * I_u := by
    nlinarith [h0a, hs.1, hs.2, hbT, le_max_right C_f 0, le_max_right C_g 0, hu_L1]
  have hx_r : ‖x‖ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [norm_nonneg x, hr]) hx
  have hsq : ‖y s‖ ^ 2 ≤ (1 + r ^ 2) * Real.exp (2 * Cf' * T + 4 * Cg' * I_u) := by
    linarith [mul_le_mul (by linarith : 1 + ‖x‖ ^ 2 ≤ 1 + r ^ 2)
      (Real.exp_le_exp.mpr hint) (Real.exp_nonneg _) (by positivity)]
  rw [← Real.sqrt_sq (norm_nonneg (y s))]; exact Real.sqrt_le_sqrt hsq

omit [CompleteSpace E] in
include hc_cont hR_cont hc_nn hℓ₀ hR_coerc in
private theorem integral_norm_control_le_of_runningCost_bound {a b B : ℝ} {x : E}
    {u : ℝ → U} {y : ℝ → E} (h0a : 0 ≤ a) (hbT : b ≤ T)
    (hy : IsAdmissibleControlTrajOn f g Set.univ a b x u y)
    (hrun_le : (∫ s in a..b, quadControlRunningCost c R s (y s) (u s)) ≤ B) :
    (∫ s in a..b, ‖u s‖) ≤ Real.sqrt (b - a) * Real.sqrt (B / ℓ₀) := by
  have hu_sq : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc a b) volume :=
    hy.memLp_control.integrable_norm_pow (by norm_num)
  have hi_run := intervalIntegrable_quadControlRunningCost hy.le hc_cont hR_cont
    hy.continuousOn hy.memLp_control
  have h1 := intervalIntegral.integral_mono_on hy.le
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hy.le).mpr (hu_sq.const_mul ℓ₀)) hi_run
    fun s hs ↦ mul_norm_sq_le_quadControlRunningCost
      (hc_nn s ⟨h0a.trans hs.1, hs.2.trans hbT⟩ (y s))
      (hR_coerc s ⟨h0a.trans hs.1, hs.2.trans hbT⟩ (u s))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hy.le,
    Measure.restrict_congr_set Ioc_ae_eq_Icc] at h1
  have hsq_le : (∫ s in Icc a b, ‖u s‖ ^ 2) ≤ B / ℓ₀ := by rw [le_div_iff₀ hℓ₀, mul_comm]; linarith
  exact (integral_norm_control_le_sqrt_mul_sqrt_integral_sq hy.le hy.memLp_control).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq_le) (Real.sqrt_nonneg _))

include hf_cont hg_cont hlip_f hlip_g hdiss_f hg_lin hc_cont hR_cont hlip_c hlip_cT hc_nn hR_psd
  hcT_nn in
private theorem exists_optimalValueFun_upper_bound_on_ball (hT0 : 0 ≤ T) {r : ℝ} (hr : 0 < r) :
    ∃ V_max : ℝ, 0 ≤ V_max ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ Metric.closedBall (0 : E) r,
      optimalValueFun f g Set.univ c R c_T T t x ≤ V_max := by
  set R_z : ℝ := Real.sqrt ((1 + r ^ 2) * Real.exp (2 * max C_f 0 * T + 4 * max C_g 0 * 0))
  obtain ⟨M_c, hMc_nn, hMc⟩ := exists_norm_bound_on_Icc_closedBall (T := T) (Real.sqrt_nonneg _)
    hc_cont (by simpa only [Real.norm_eq_abs] using hlip_c R_z)
  obtain ⟨LcT₀, hLcT₀, hLcT_z⟩ := hlip_cT R_z
  set V_max : ℝ := T * M_c + (c_T 0 + LcT₀ * R_z)
  refine ⟨V_max, by dsimp only [V_max]; have := hcT_nn 0; positivity, fun t ht x hx ↦ ?_⟩
  obtain ⟨y₀, hy₀⟩ := exists_subinterval_traj_univ (u := 0) hf_cont hg_cont hlip_f hlip_g
    hdiss_f hg_lin ht.1 ht.2 le_rfl x MemLp.zero
  have hbdd : BddBelow (admissibleCostSet f g Set.univ c R c_T t T x) :=
    bddBelow_admissibleCostSet x (fun s hs z _ ↦ hc_nn s ⟨ht.1.trans hs.1, hs.2⟩ z)
      (fun s hs v ↦ hR_psd s ⟨ht.1.trans hs.1, hs.2⟩ v)
      ⟨0, by rintro _ ⟨z, _, rfl⟩; exact hcT_nn z⟩
  have hv_le := localBellmanValue_le_of_admissible hbdd hy₀
  rw [← optimalValueFun_def, bolzaStageCost_apply] at hv_le
  have hy₀_R : ∀ s ∈ Icc t T, ‖y₀ s‖ ≤ R_z :=
    norm_le_of_dissipative_L1_bound hdiss_f hg_lin ht.1 le_rfl hr.le
      (mem_closedBall_zero_iff.mp hx) hy₀ (by simp)
  have hc_int : (∫ s in t..T, quadControlRunningCost c R s (y₀ s) ((0 : ℝ → U) s)) ≤ T * M_c := by
    have hle := intervalIntegral.integral_mono_on ht.2
      (intervalIntegrable_quadControlRunningCost ht.2 hc_cont hR_cont hy₀.continuousOn
        hy₀.memLp_control) intervalIntegrable_const (g := fun _ ↦ M_c) fun s hs ↦ by
        simp only [Pi.zero_apply, quadControlRunningCost_zero_control]
        exact (le_abs_self _).trans (hMc s ⟨ht.1.trans hs.1, hs.2⟩ (y₀ s) (hy₀_R s hs))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle; nlinarith [ht.1, ht.2, hMc_nn]
  have hcT_b : c_T (y₀ T) ≤ c_T 0 + LcT₀ * R_z := by
    have hT_R := hy₀_R T (right_mem_Icc.mpr ht.2)
    have hl := hLcT_z (y₀ T) (mem_closedBall_zero_iff.mpr hT_R) 0
      (Metric.mem_closedBall_self (Real.sqrt_nonneg _))
    rw [sub_zero] at hl; linarith [abs_le.mp hl, mul_le_mul_of_nonneg_left hT_R hLcT₀]
  dsimp only [V_max]; linarith

include hf_cont hg_cont hlip_f hlip_g hdiss_f hg_lin hc_cont hR_cont hc_nn hR_psd hcT_nn in
/-- **Viscosity subsolution property of `optimalValueFun`** on $(0, T) \times E$ from the Bellman
dynamic programming principle. -/
theorem isHJBSubsolutionOn_optimalValueFun :
    IsHJBSubsolutionOn (hjbHamiltonian f g c R) (Ioo 0 T) Set.univ
      (optimalValueFun f g Set.univ c R c_T T) := by
  set vStar := optimalValueFun f g Set.univ c R c_T T
  have hcT_bdd : BddBelow (range c_T) := ⟨0, by rintro _ ⟨z, rfl⟩; exact hcT_nn z⟩
  intro t₀ ht₀ x₀ _ φ hφ hmax
  have hsub_ineq : ∀ u₀ : U,
      -deriv (fun t ↦ φ t x₀) t₀ - ⟪gradient (φ t₀) x₀, controlAffineRHS f g t₀ x₀ u₀⟫_ℝ -
        quadControlRunningCost c R t₀ x₀ u₀ ≤ 0 := by
    intro u₀
    by_contra! hpos
    set θ : ℝ := (-deriv (fun t ↦ φ t x₀) t₀ -
      ⟪gradient (φ t₀) x₀, controlAffineRHS f g t₀ x₀ u₀⟫_ℝ -
      quadControlRunningCost c R t₀ x₀ u₀) / 2
    have hθ : 0 < θ := by positivity
    let F : ℝ × E → ℝ := fun q ↦
      fderiv ℝ (Function.uncurry φ) q (1, controlAffineRHS f g q.1 q.2 u₀) +
        quadControlRunningCost c R q.1 q.2 u₀
    have hF₀ : F (t₀, x₀) = -2 * θ := by
      dsimp only [F, θ]
      rw [← deriv_add_fderiv_eq_fderiv_uncurry hφ, ← inner_gradient_left]; ring
    have hrhs_cont : Continuous (fun q : ℝ × E ↦ ((1 : ℝ), controlAffineRHS f g q.1 q.2 u₀)) := by
      have h : (fun q : ℝ × E ↦ ((1 : ℝ), controlAffineRHS f g q.1 q.2 u₀)) =
          fun q ↦ ((1 : ℝ), Function.uncurry f q + Function.uncurry g q u₀) := by
        funext ⟨t, x⟩; simp [controlAffineRHS_apply]
      rw [h]; exact continuous_const.prodMk (hf_cont.add (hg_cont.clm_apply continuous_const))
    have hrun_cont : Continuous (fun q : ℝ × E ↦ quadControlRunningCost c R q.1 q.2 u₀) := by
      have h : (fun q : ℝ × E ↦ quadControlRunningCost c R q.1 q.2 u₀) =
          fun q ↦ Function.uncurry c q + ⟪u₀, R q.1 u₀⟫_ℝ := by
        funext ⟨t, x⟩; simp [quadControlRunningCost_apply]
      rw [h]
      exact hc_cont.add
        (continuous_const.inner ((hR_cont.comp continuous_fst).clm_apply continuous_const))
    have hF_cont : ContinuousAt F (t₀, x₀) :=
      ((hφ.continuousAt_fderiv one_ne_zero).clm_apply hrhs_cont.continuousAt).add
        hrun_cont.continuousAt
    have hev_lt : ∀ᶠ q in 𝓝 (t₀, x₀), F q < -θ :=
      hF_cont.eventually (gt_mem_nhds (by rw [hF₀]; linarith))
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp
      ((hφ.eventually (by decide)).and (hev_lt.and hmax))
    obtain ⟨y, hy⟩ := exists_subinterval_traj_univ hf_cont hg_cont hlip_f hlip_g hdiss_f hg_lin
      ht₀.1.le ht₀.2.le le_rfl x₀ (memLp_const u₀)
    have hγ_ev : ∀ᶠ s in 𝓝[Icc t₀ T] t₀, (s, y s) ∈ Metric.ball (t₀, x₀) δ := by
      have h0 : (t₀, y t₀) = (t₀, x₀) := by rw [hy.init_eq]
      exact ((continuousOn_id.prodMk hy.continuousOn) t₀ (left_mem_Icc.mpr ht₀.2.le)).eventually
        (h0 ▸ Metric.ball_mem_nhds (t₀, x₀) hδ_pos)
    obtain ⟨δ_t, hδt_pos, hδt_sub⟩ := Metric.mem_nhdsWithin_iff.mp hγ_ev
    set h : ℝ := min ((T - t₀) / 2) (δ_t / 2)
    have hh_pos : 0 < h := lt_min (by linarith [ht₀.2]) (by positivity)
    have ht₁_le : t₀ + h ≤ T := by have := min_le_left ((T - t₀) / 2) (δ_t / 2); linarith [ht₀.2]
    have hy_in : ∀ s ∈ Icc t₀ (t₀ + h), (s, y s) ∈ Metric.ball (t₀, x₀) δ := fun s hs ↦ by
      refine hδt_sub ⟨?_, ⟨hs.1, hs.2.trans ht₁_le⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have h_lt : h < δ_t :=
        (min_le_right ((T - t₀) / 2) (δ_t / 2)).trans_lt (by linarith)
      linarith [hs.2]
    have hy_h := hy.restrict_left (by linarith) ht₁_le
    have hdpp : vStar t₀ x₀ = localBellmanValue f g Set.univ c R (vStar (t₀ + h)) t₀ (t₀ + h) x₀ :=
      optimalValueFun_eq_localBellmanValue_univ_of_dissipative_linear_control
        (by linarith) ht₁_le x₀ hf_cont hg_cont
        (fun R₀ ↦ let ⟨L, hL0, hL⟩ := hlip_f R₀
          ⟨L, hL0, fun t ht ↦ hL t ⟨ht₀.1.le.trans ht.1, ht.2⟩⟩)
        (fun R₀ ↦ let ⟨L, hL0, hL⟩ := hlip_g R₀
          ⟨L, hL0, fun t ht ↦ hL t ⟨ht₀.1.le.trans ht.1, ht.2⟩⟩)
        (fun t ht ↦ hdiss_f t ⟨ht₀.1.le.trans ht.1, ht.2⟩)
        (fun t ht ↦ hg_lin t ⟨ht₀.1.le.trans ht.1, ht.2⟩) hc_cont hR_cont
        (fun t ht ↦ hc_nn t ⟨ht₀.1.le.trans ht.1, ht.2⟩)
        (fun t ht ↦ hR_psd t ⟨ht₀.1.le.trans ht.1, ht.2⟩) hcT_bdd
    have hbdd_loc : BddBelow (admissibleCostSet f g Set.univ c R (vStar (t₀ + h)) t₀ (t₀ + h) x₀) :=
      bddBelow_admissibleCostSet x₀
        (fun s hs z _ ↦ hc_nn s ⟨ht₀.1.le.trans hs.1, hs.2.trans ht₁_le⟩ z)
        (fun s hs v ↦ hR_psd s ⟨ht₀.1.le.trans hs.1, hs.2.trans ht₁_le⟩ v)
        ⟨0, fun _ ⟨z, _, hz⟩ ↦ hz ▸ optimalValueFun_nonneg_on_Icc hf_cont hg_cont hlip_f hlip_g
          hdiss_f hg_lin hc_nn hR_psd hcT_nn ⟨by linarith [ht₀.1], ht₁_le⟩ z⟩
    have hv_le := localBellmanValue_le_of_admissible hbdd_loc hy_h
    rw [← hdpp, bolzaStageCost_apply] at hv_le
    have hmax_end := (hδ_ball (hy_in (t₀ + h) (right_mem_Icc.mpr (by linarith)))).2.2
    have hφ_cd : ∀ s ∈ Icc t₀ (t₀ + h), ContDiffAt ℝ 1 (Function.uncurry φ) (s, y s) :=
      fun s hs ↦ (hδ_ball (hy_in s hs)).1
    have hftc := hy_h.sub_eq_integral_deriv_add_fderiv hφ_cd; rw [hy.init_eq] at hftc
    have hi_ftc := hy_h.intervalIntegrable_deriv_add_fderiv hφ_cd
    have hi_run := intervalIntegrable_quadControlRunningCost (by linarith) hc_cont hR_cont
      hy_h.continuousOn hy_h.memLp_control
    have hsum_le := intervalIntegral.integral_mono_on (by linarith) (hi_ftc.add hi_run)
      intervalIntegrable_const (g := fun _ ↦ -θ) fun s hs ↦ by
        have h1 := (hδ_ball (hy_in s hs)).2.1.le
        dsimp only [F] at h1
        rwa [← deriv_add_fderiv_eq_fderiv_uncurry (hφ_cd s hs)] at h1
    rw [intervalIntegral.integral_add hi_ftc hi_run, ← hftc,
      intervalIntegral.integral_const, smul_eq_mul] at hsum_le
    rw [show (t₀ + h - t₀) * (-θ) = -θ * h by ring] at hsum_le; nlinarith [hh_pos, hθ]
  linarith [hjbHamiltonian_le fun u₀ ↦ by linarith [hsub_ineq u₀]]

include hf_cont hg_cont hc_cont hR_cont hc_nn hℓ₀ hR_coerc in
private theorem exists_ball_deriv_add_runningCost_ge {t₀ θ : ℝ} {x₀ : E} {ψ : ℝ → E → ℝ}
    (ht₀ : t₀ ∈ Icc 0 T) (hθ : 0 < θ) (hψ : ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀))
    (hH_lt : -deriv (fun t ↦ ψ t x₀) t₀ + hjbHamiltonian f g c R t₀ x₀ (gradient (ψ t₀) x₀) =
      -2 * θ) :
    ∃ δ > 0, ∀ q ∈ Metric.ball (t₀, x₀) δ,
      ContDiffAt ℝ 1 (Function.uncurry ψ) q ∧
        (q.1 ∈ Icc 0 T → ∀ u : U,
          θ ≤ fderiv ℝ (Function.uncurry ψ) q (1, controlAffineRHS f g q.1 q.2 u) +
            quadControlRunningCost c R q.1 q.2 u) := by
  let Dψ : ℝ × E → ((ℝ × E) →L[ℝ] ℝ) := fderiv ℝ (Function.uncurry ψ)
  have hDψ_cont : ContinuousAt Dψ (t₀, x₀) := hψ.continuousAt_fderiv one_ne_zero
  let G : ℝ × E → U → ℝ := fun q u ↦
    Dψ q (1, controlAffineRHS f g q.1 q.2 u) + quadControlRunningCost c R q.1 q.2 u
  have hG₀ : ∀ u : U, 2 * θ ≤ G (t₀, x₀) u := fun u ↦ by
    have hle := le_hjbHamiltonian (f := f) (g := g) (c := c) (p := gradient (ψ t₀) x₀)
      (x := x₀) hℓ₀ (hR_coerc t₀ ht₀) u
    dsimp only [G, Dψ]
    rw [← deriv_add_fderiv_eq_fderiv_uncurry hψ, ← inner_gradient_left]; linarith
  set K_D : ℝ := ‖Dψ (t₀, x₀)‖ + 1; set K_f : ℝ := ‖f t₀ x₀‖ + 1; set K_g : ℝ := ‖g t₀ x₀‖ + 1
  have hKD_pos : 0 < K_D := by positivity
  have hKf_pos : 0 < K_f := by positivity
  have hKg_pos : 0 < K_g := by positivity
  set D_disc : ℝ := (K_D * K_g) ^ 2 + 4 * ℓ₀ * (K_D * (1 + K_f) + θ)
  set r_root : ℝ := (K_D * K_g + Real.sqrt D_disc) / (2 * ℓ₀)
  set M_u : ℝ := r_root + 1
  have hMu_pos : 0 < M_u := by dsimp only [M_u, r_root]; positivity
  have hlarge_u : ∀ q : ℝ × E, q.1 ∈ Icc 0 T →
      ‖Dψ q‖ ≤ K_D → ‖f q.1 q.2‖ ≤ K_f → ‖g q.1 q.2‖ ≤ K_g →
      ∀ u : U, M_u ≤ ‖u‖ → θ ≤ G q u := by
    intro q hq1 hD hf_b hg_b u hu
    have hrhs : ‖((1 : ℝ), controlAffineRHS f g q.1 q.2 u)‖ ≤ 1 + K_f + K_g * ‖u‖ := by
      rw [Prod.norm_def]
      refine max_le (by rw [norm_one]; nlinarith [hKf_pos, hKg_pos, norm_nonneg u]) ?_
      rw [controlAffineRHS_apply]
      calc ‖f q.1 q.2 + g q.1 q.2 u‖ ≤ ‖f q.1 q.2‖ + ‖g q.1 q.2 u‖ := norm_add_le _ _
        _ ≤ K_f + ‖g q.1 q.2‖ * ‖u‖ := add_le_add hf_b ((g q.1 q.2).le_opNorm u)
        _ ≤ K_f + K_g * ‖u‖ :=
            add_le_add_right (mul_le_mul_of_nonneg_right hg_b (norm_nonneg u)) _
        _ ≤ 1 + K_f + K_g * ‖u‖ := by linarith
    have hlin : -(K_D * (1 + K_f) + K_D * K_g * ‖u‖) ≤
        Dψ q (1, controlAffineRHS f g q.1 q.2 u) := by
      have h1 : ‖Dψ q (1, controlAffineRHS f g q.1 q.2 u)‖ ≤ K_D * (1 + K_f) + K_D * K_g * ‖u‖ :=
        ((Dψ q).le_opNorm _).trans
          ((mul_le_mul hD hrhs (norm_nonneg _) hKD_pos.le).trans_eq (by ring))
      rw [Real.norm_eq_abs] at h1; linarith [neg_abs_le (Dψ q (1, controlAffineRHS f g q.1 q.2 u))]
    have hrun := mul_norm_sq_le_quadControlRunningCost (hc_nn q.1 hq1 q.2) (hR_coerc q.1 hq1 u)
    have hr_le : r_root ≤ ‖u‖ := by dsimp only [M_u] at hu; linarith
    have hroot_eq : ℓ₀ * r_root ^ 2 - K_D * K_g * r_root = K_D * (1 + K_f) + θ := by
      have hsq : Real.sqrt D_disc ^ 2 = D_disc := Real.sq_sqrt (by dsimp only [D_disc]; positivity)
      dsimp only [r_root]; field_simp; dsimp only [D_disc] at hsq; nlinarith [hsq]
    have hderiv_pos : 0 ≤ ℓ₀ * (‖u‖ + r_root) - K_D * K_g := by
      have h2 : K_D * K_g ≤ 2 * ℓ₀ * r_root := by
        dsimp only [r_root]; rw [mul_div_cancel₀ _ (by positivity)]
        linarith [Real.sqrt_nonneg D_disc]
      nlinarith [hr_le, hℓ₀]
    have hdiff : (ℓ₀ * ‖u‖ ^ 2 - K_D * K_g * ‖u‖) - (ℓ₀ * r_root ^ 2 - K_D * K_g * r_root) =
        (‖u‖ - r_root) * (ℓ₀ * (‖u‖ + r_root) - K_D * K_g) := by ring
    dsimp only [G]; nlinarith [mul_nonneg (sub_nonneg.mpr hr_le) hderiv_pos, hroot_eq]
  have hf0_cont : ContinuousAt (fun q : ℝ × E ↦ Dψ q (1, f q.1 q.2) + c q.1 q.2) (t₀, x₀) :=
    (hDψ_cont.clm_apply (continuousAt_const.prodMk hf_cont.continuousAt)).add hc_cont.continuousAt
  have hev_D1 : ∀ᶠ q in 𝓝 (t₀, x₀), ‖Dψ q - Dψ (t₀, x₀)‖ < θ / (4 * (K_g * M_u + 1)) := by
    have h1 : ContinuousAt (fun q : ℝ × E ↦ ‖Dψ q - Dψ (t₀, x₀)‖) (t₀, x₀) :=
      continuous_norm.continuousAt.comp (hDψ_cont.sub continuousAt_const)
    exact h1.eventually (gt_mem_nhds (by dsimp only; rw [sub_self, norm_zero]; positivity))
  have hev_D2 : ∀ᶠ q in 𝓝 (t₀, x₀), ‖Dψ q‖ < K_D :=
    (continuous_norm.continuousAt.comp hDψ_cont).eventually
      (gt_mem_nhds (by dsimp only [Function.comp_def, K_D]; linarith))
  have hev_f : ∀ᶠ q in 𝓝 (t₀, x₀), ‖f q.1 q.2‖ < K_f :=
    hf_cont.continuousAt.norm.eventually
      (gt_mem_nhds (by dsimp only [K_f]; simp only [Function.uncurry_apply_pair]; linarith))
  have hev_g1 : ∀ᶠ q in 𝓝 (t₀, x₀), ‖g q.1 q.2 - g t₀ x₀‖ < θ / (4 * (K_D * M_u + 1)) := by
    have h1 : ContinuousAt (fun q : ℝ × E ↦ ‖g q.1 q.2 - g t₀ x₀‖) (t₀, x₀) :=
      (hg_cont.continuousAt.sub continuousAt_const).norm
    exact h1.eventually (gt_mem_nhds (by dsimp only; rw [sub_self, norm_zero]; positivity))
  have hev_g2 : ∀ᶠ q in 𝓝 (t₀, x₀), ‖g q.1 q.2‖ < K_g :=
    hg_cont.continuousAt.norm.eventually
      (gt_mem_nhds (by dsimp only [K_g]; simp only [Function.uncurry_apply_pair]; linarith))
  have hev_R : ∀ᶠ q : ℝ × E in 𝓝 (t₀, x₀), ‖R q.1 - R t₀‖ < θ / (4 * (M_u ^ 2 + 1)) := by
    have h1 : ContinuousAt (fun q : ℝ × E ↦ ‖R q.1 - R t₀‖) (t₀, x₀) :=
      ((hR_cont.continuousAt.comp continuousAt_fst).sub continuousAt_const).norm
    exact h1.eventually (gt_mem_nhds (by dsimp only; rw [sub_self, norm_zero]; positivity))
  have hev_f0 : ∀ᶠ q in 𝓝 (t₀, x₀),
      |(Dψ q (1, f q.1 q.2) + c q.1 q.2) - (Dψ (t₀, x₀) (1, f t₀ x₀) + c t₀ x₀)| < θ / 4 := by
    have h1 : ContinuousAt
        (fun q : ℝ × E ↦ |(Dψ q (1, f q.1 q.2) + c q.1 q.2) -
          (Dψ (t₀, x₀) (1, f t₀ x₀) + c t₀ x₀)|) (t₀, x₀) :=
      (hf0_cont.sub continuousAt_const).abs
    exact h1.eventually (gt_mem_nhds (by dsimp only; rw [sub_self, abs_zero]; positivity))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp
    ((hψ.eventually (by decide)).and
      (hev_D1.and (hev_D2.and (hev_f.and (hev_g1.and (hev_g2.and (hev_R.and hev_f0)))))))
  refine ⟨δ, hδ_pos, fun q hq ↦ ?_⟩
  obtain ⟨hψq, hD_sub, hD_b, hf_b, hg_sub, hg_b, hR_sub, hf0_sub⟩ := hδ_ball hq
  refine ⟨hψq, fun hq1 u ↦ ?_⟩
  by_cases hu : M_u ≤ ‖u‖
  · exact hlarge_u q hq1 hD_b.le hf_b.le hg_b.le u hu
  · push Not at hu
    have hsplit_q : ∀ p : ℝ × E, G p u = (Dψ p (1, f p.1 p.2) + c p.1 p.2) +
        Dψ p (0, g p.1 p.2 u) + ⟪u, R p.1 u⟫_ℝ := fun p ↦ by
      dsimp only [G]; rw [controlAffineRHS_apply, quadControlRunningCost_apply]
      have hs : ((1 : ℝ), f p.1 p.2 + g p.1 p.2 u) = ((1 : ℝ), f p.1 p.2) + (0, g p.1 p.2 u) := by
        simp
      rw [hs, map_add]; ring
    have hg_diff : |Dψ q (0, g q.1 q.2 u) - Dψ (t₀, x₀) (0, g t₀ x₀ u)| ≤ θ / 2 := by
      have hp : ((0 : ℝ), (g q.1 q.2 - g t₀ x₀) u) =
          ((0 : ℝ), g q.1 q.2 u) - ((0 : ℝ), g t₀ x₀ u) := by ext <;> simp
      have htri : Dψ q (0, g q.1 q.2 u) - Dψ (t₀, x₀) (0, g t₀ x₀ u) =
          Dψ q (0, (g q.1 q.2 - g t₀ x₀) u) + (Dψ q - Dψ (t₀, x₀)) (0, g t₀ x₀ u) := by
        rw [hp, map_sub, sub_apply]; ring
      rw [htri]
      have hb1 : ‖Dψ q (0, (g q.1 q.2 - g t₀ x₀) u)‖ ≤ θ / 4 := by
        calc ‖Dψ q (0, (g q.1 q.2 - g t₀ x₀) u)‖
          _ ≤ ‖Dψ q‖ * ‖(g q.1 q.2 - g t₀ x₀) u‖ := by
              simpa [Prod.norm_def] using (Dψ q).le_opNorm ((0 : ℝ), (g q.1 q.2 - g t₀ x₀) u)
          _ ≤ K_D * (‖g q.1 q.2 - g t₀ x₀‖ * ‖u‖) :=
              mul_le_mul hD_b.le ((g q.1 q.2 - g t₀ x₀).le_opNorm u) (norm_nonneg _) (by positivity)
          _ ≤ (K_D * M_u) * (θ / (4 * (K_D * M_u + 1))) := by
              have := mul_le_mul hg_sub.le hu.le (norm_nonneg _) (by positivity)
              nlinarith [hKD_pos]
          _ ≤ θ / 4 := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [hθ, mul_pos hKD_pos hMu_pos]
      have hb2 : ‖(Dψ q - Dψ (t₀, x₀)) (0, g t₀ x₀ u)‖ ≤ θ / 4 := by
        calc ‖(Dψ q - Dψ (t₀, x₀)) (0, g t₀ x₀ u)‖
          _ ≤ ‖Dψ q - Dψ (t₀, x₀)‖ * ‖g t₀ x₀ u‖ := by
              simpa [Prod.norm_def] using (Dψ q - Dψ (t₀, x₀)).le_opNorm ((0 : ℝ), g t₀ x₀ u)
          _ ≤ (θ / (4 * (K_g * M_u + 1))) * (K_g * M_u) :=
              mul_le_mul hD_sub.le (((g t₀ x₀).le_opNorm u).trans
                (mul_le_mul (by dsimp only [K_g]; linarith) hu.le (norm_nonneg _) (by positivity)))
                (norm_nonneg _) (by positivity)
          _ ≤ θ / 4 := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [hθ, mul_pos hKg_pos hMu_pos]
      rw [Real.norm_eq_abs] at hb1 hb2
      exact (abs_add_le _ _).trans (by linarith)
    have hR_diff : |⟪u, R q.1 u⟫_ℝ - ⟪u, R t₀ u⟫_ℝ| ≤ θ / 4 := by
      have heq : ⟪u, R q.1 u⟫_ℝ - ⟪u, R t₀ u⟫_ℝ = ⟪u, (R q.1 - R t₀) u⟫_ℝ := by
        rw [sub_apply, inner_sub_right]
      rw [heq]
      calc |⟪u, (R q.1 - R t₀) u⟫_ℝ| ≤ ‖u‖ * ‖(R q.1 - R t₀) u‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖R q.1 - R t₀‖ * ‖u‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_left ((R q.1 - R t₀).le_opNorm u) (norm_nonneg u)
            linarith [show ‖u‖ * (‖R q.1 - R t₀‖ * ‖u‖) = ‖R q.1 - R t₀‖ * ‖u‖ ^ 2 by ring]
        _ ≤ (θ / (4 * (M_u ^ 2 + 1))) * M_u ^ 2 :=
            mul_le_mul hR_sub.le (sq_le_sq' (by linarith [norm_nonneg u, hMu_pos]) hu.le)
              (sq_nonneg _) (by positivity)
        _ ≤ θ / 4 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [hθ, sq_nonneg M_u]
    have h0 := hG₀ u; rw [hsplit_q (t₀, x₀)] at h0
    change θ ≤ G q u; rw [hsplit_q q]
    linarith [abs_le.mp hf0_sub.le, abs_le.mp hg_diff, abs_le.mp hR_diff]

include hf_cont hg_cont hlip_f hlip_g hdiss_f hg_lin hc_cont hR_cont hc_nn hℓ₀ hR_coerc hcT_nn in
/-- **Viscosity supersolution property of `optimalValueFun`** on $(0, T) \times E$ from the Bellman
dynamic programming principle and quadratic control coercivity. -/
theorem isHJBSupersolutionOn_optimalValueFun :
    IsHJBSupersolutionOn (hjbHamiltonian f g c R) (Ioo 0 T) Set.univ
      (optimalValueFun f g Set.univ c R c_T T) := by
  set vStar := optimalValueFun f g Set.univ c R c_T T
  have hR_psd' : ∀ t ∈ Icc 0 T, ∀ v : U, 0 ≤ ⟪v, R t v⟫_ℝ := fun t ht v ↦
    (mul_nonneg hℓ₀.le (sq_nonneg _)).trans (hR_coerc t ht v)
  have hcT_bdd : BddBelow (range c_T) := ⟨0, by rintro _ ⟨z, rfl⟩; exact hcT_nn z⟩
  intro t₀ ht₀ x₀ _ ψ hψ hmin
  by_contra! hneg
  set θ : ℝ := -(-deriv (fun t ↦ ψ t x₀) t₀ +
    hjbHamiltonian f g c R t₀ x₀ (gradient (ψ t₀) x₀)) / 2
  have hθ : 0 < θ := by dsimp only [θ]; linarith
  have ht₀_mem : t₀ ∈ Icc 0 T := ⟨ht₀.1.le, ht₀.2.le⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_ball_deriv_add_runningCost_ge hf_cont hg_cont hc_cont
    hR_cont hc_nn hℓ₀ hR_coerc ht₀_mem hθ hψ (by dsimp only [θ]; ring)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp hmin
  set δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hv0_nn := optimalValueFun_nonneg_on_Icc hf_cont hg_cont hlip_f hlip_g hdiss_f hg_lin
    hc_nn hR_psd' hcT_nn ht₀_mem x₀
  set C_cost : ℝ := vStar t₀ x₀ + θ * T
  have hCcost_nn : 0 ≤ C_cost := by linarith [hv0_nn, mul_nonneg hθ.le (ht₀.1.trans ht₀.2).le]
  set I_ctrl : ℝ := Real.sqrt T * Real.sqrt (C_cost / ℓ₀)
  set R₀_tr : ℝ := Real.sqrt
    ((1 + ‖x₀‖ ^ 2) * Real.exp (2 * max C_f 0 * T + 4 * max C_g 0 * I_ctrl))
  obtain ⟨M_f, hMf_nn, hMf_b⟩ := exists_norm_bound_on_Icc_closedBall (T := T) (Real.sqrt_nonneg _)
    hf_cont (hlip_f R₀_tr)
  set M_g : ℝ := max C_g 0 * (1 + R₀_tr)
  have hMg_nn : 0 ≤ M_g := by positivity
  set S_u : ℝ := M_g * Real.sqrt (C_cost / ℓ₀) + 1
  set r_h : ℝ := min (Real.sqrt ((T - t₀) / 2)) (min (Real.sqrt (δ / 2))
    (δ / (4 * (M_f * Real.sqrt T + S_u))))
  have hrh_pos : 0 < r_h := lt_min (Real.sqrt_pos.mpr (by linarith [ht₀.2]))
    (lt_min (Real.sqrt_pos.mpr (by positivity)) (by positivity))
  set h : ℝ := r_h ^ 2
  have hh_pos : 0 < h := sq_pos_of_pos hrh_pos
  have hsqrt_h : Real.sqrt h = r_h := Real.sqrt_sq hrh_pos.le
  have hh_le_Tt : h ≤ (T - t₀) / 2 :=
    (pow_le_pow_left₀ hrh_pos.le (min_le_left _ _) 2).trans_eq (Real.sq_sqrt (by linarith [ht₀.2]))
  have ht₁_le : t₀ + h ≤ T := by linarith [ht₀.2]
  have hh_lt_δ2 : h ≤ δ / 2 :=
    (pow_le_pow_left₀ hrh_pos.le ((min_le_right _ _).trans (min_le_left _ _)) 2).trans_eq
      (Real.sq_sqrt (by positivity))
  have hh_le_T : h ≤ T := by linarith [ht₀.1]
  have hdpp : vStar t₀ x₀ = localBellmanValue f g Set.univ c R (vStar (t₀ + h)) t₀ (t₀ + h) x₀ :=
    optimalValueFun_eq_localBellmanValue_univ_of_dissipative_linear_control
      (by linarith) ht₁_le x₀ hf_cont hg_cont
      (fun R₀ ↦ let ⟨L, hL0, hL⟩ := hlip_f R₀
        ⟨L, hL0, fun t ht ↦ hL t ⟨ht₀.1.le.trans ht.1, ht.2⟩⟩)
      (fun R₀ ↦ let ⟨L, hL0, hL⟩ := hlip_g R₀
        ⟨L, hL0, fun t ht ↦ hL t ⟨ht₀.1.le.trans ht.1, ht.2⟩⟩)
      (fun t ht ↦ hdiss_f t ⟨ht₀.1.le.trans ht.1, ht.2⟩)
      (fun t ht ↦ hg_lin t ⟨ht₀.1.le.trans ht.1, ht.2⟩) hc_cont hR_cont
      (fun t ht ↦ hc_nn t ⟨ht₀.1.le.trans ht.1, ht.2⟩)
      (fun t ht ↦ hR_psd' t ⟨ht₀.1.le.trans ht.1, ht.2⟩) hcT_bdd
  obtain ⟨y₀_loc, hy₀_loc⟩ := exists_subinterval_traj_univ (u := 0) hf_cont hg_cont hlip_f hlip_g
    hdiss_f hg_lin ht₀.1.le (by linarith) ht₁_le x₀ MemLp.zero
  obtain ⟨u_h, y_h, hy_h, hopt_h⟩ := exists_admissible_lt_localBellmanValue_add
    ⟨_, bolzaStageCost_mem_admissibleCostSet hy₀_loc⟩ (ε := θ * h / 2) (by positivity)
  rw [← hdpp, bolzaStageCost_apply] at hopt_h
  have hv1_nn := optimalValueFun_nonneg_on_Icc hf_cont hg_cont hlip_f hlip_g hdiss_f hg_lin
    hc_nn hR_psd' hcT_nn ⟨by linarith [ht₀.1], ht₁_le⟩ (y_h (t₀ + h))
  have hi_run := intervalIntegrable_quadControlRunningCost (by linarith) hc_cont hR_cont
    hy_h.continuousOn hy_h.memLp_control
  have hu_L1 : (∫ s in t₀..(t₀ + h), ‖u_h s‖) ≤ r_h * Real.sqrt (C_cost / ℓ₀) := by
    have hb := integral_norm_control_le_of_runningCost_bound (B := C_cost) hc_cont hR_cont hc_nn
      hℓ₀ hR_coerc ht₀.1.le ht₁_le hy_h (by nlinarith [hθ, hh_le_T, hh_pos])
    have hsub : t₀ + h - t₀ = h := by ring
    rwa [hsub, hsqrt_h] at hb
  have hy_in_R0 : ∀ s ∈ Icc t₀ (t₀ + h), ‖y_h s‖ ≤ R₀_tr :=
    norm_le_of_dissipative_L1_bound hdiss_f hg_lin ht₀.1.le ht₁_le (norm_nonneg x₀) le_rfl hy_h
      (hu_L1.trans (mul_le_mul_of_nonneg_right
        (by rw [← hsqrt_h]; exact Real.sqrt_le_sqrt hh_le_T) (Real.sqrt_nonneg _)))
  have hy_exc : ∀ s ∈ Icc t₀ (t₀ + h), (s, y_h s) ∈ Metric.ball (t₀, x₀) δ := by
    have hex := hy_h.norm_sub_init_le_of_bound hMf_nn hMg_nn
      (fun s hs ↦ hMf_b s ⟨ht₀.1.le.trans hs.1, hs.2.trans ht₁_le⟩ (y_h s) (hy_in_R0 s hs))
      (fun s hs ↦ ((hg_lin s ⟨ht₀.1.le.trans hs.1, hs.2.trans ht₁_le⟩ (y_h s)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))).trans
        (mul_le_mul_of_nonneg_left (by linarith [hy_in_R0 s hs]) (le_max_right C_g 0)))
    intro s hs
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2, hh_lt_δ2, hδ_pos]
    rw [dist_eq_norm]
    have h1 := hex s hs; rw [show t₀ + h - t₀ = r_h ^ 2 by dsimp only [h]; ring] at h1
    have hrh_le_T : r_h ≤ Real.sqrt T := by rw [← hsqrt_h]; exact Real.sqrt_le_sqrt hh_le_T
    have hb1 : M_f * r_h ^ 2 + M_g * (r_h * Real.sqrt (C_cost / ℓ₀)) <
        r_h * (M_f * Real.sqrt T + S_u) := by
      dsimp only [S_u]
      nlinarith [mul_le_mul_of_nonneg_left hrh_le_T (mul_nonneg hMf_nn hrh_pos.le), hrh_pos]
    have hb2 : r_h * (M_f * Real.sqrt T + S_u) ≤ δ / 4 :=
      (le_div_iff₀ (by dsimp only [S_u]; positivity)).mp
        (((min_le_right _ _).trans (min_le_right _ _)).trans_eq (by rw [div_div]))
    calc ‖y_h s - x₀‖ ≤ M_f * r_h ^ 2 + M_g * ∫ τ in t₀..(t₀ + h), ‖u_h τ‖ := h1
      _ ≤ M_f * r_h ^ 2 + M_g * (r_h * Real.sqrt (C_cost / ℓ₀)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hu_L1 hMg_nn) _
      _ < δ := by linarith [hδ_pos]
  have hψ_cd : ∀ s ∈ Icc t₀ (t₀ + h), ContDiffAt ℝ 1 (Function.uncurry ψ) (s, y_h s) :=
    fun s hs ↦ (hδ₁ (s, y_h s) (Metric.ball_subset_ball (min_le_left _ _) (hy_exc s hs))).1
  have hmin_end := hδ₂ (Metric.ball_subset_ball (min_le_right _ _)
    (hy_exc (t₀ + h) (right_mem_Icc.mpr (by linarith))))
  simp only [mem_ofPred_eq] at hmin_end
  have hftc := hy_h.sub_eq_integral_deriv_add_fderiv hψ_cd; rw [hy_h.init_eq] at hftc
  have hi_ftc := hy_h.intervalIntegrable_deriv_add_fderiv hψ_cd
  have hint_ge := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
    (hi_ftc.add hi_run) (f := fun _ ↦ θ) fun s hs ↦ by
      have hG_ge := (hδ₁ (s, y_h s) (Metric.ball_subset_ball (min_le_left _ _) (hy_exc s hs))).2
        ⟨ht₀.1.le.trans hs.1, hs.2.trans ht₁_le⟩ (u_h s)
      rwa [← deriv_add_fderiv_eq_fderiv_uncurry (hψ_cd s hs)] at hG_ge
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add hi_ftc hi_run, ← hftc] at hint_ge
  rw [show (t₀ + h - t₀) * θ = θ * h by ring] at hint_ge
  nlinarith [hθ, hh_pos]

include hf_cont hg_cont hlip_f hlip_g hdiss_f hg_lin hc_cont hR_cont hlip_c hlip_cT hc_nn hℓ₀
  hR_coerc hcT_nn in
/-- **Uniform spatial local Lipschitz regularity of `optimalValueFun`** on $[0, T] \times E$
under local Lipschitz regularity of $f, g, c, c_T$, dissipative drift, linear control growth,
and quadratic control coercivity. -/
theorem locallyLipschitz_optimalValueFun :
    ∀ r : ℝ, 0 < r → ∃ L_r : ℝ≥0, ∀ t ∈ Icc 0 T,
      LipschitzOnWith L_r (optimalValueFun f g Set.univ c R c_T T t)
        (Metric.closedBall (0 : E) r) := by
  intro r hr
  by_cases hT0 : T < 0
  · exact ⟨0, fun t ht ↦ False.elim (hT0.not_ge (ht.1.trans ht.2))⟩
  push Not at hT0
  set vStar := optimalValueFun f g Set.univ c R c_T T
  have hR_psd' : ∀ t ∈ Icc 0 T, ∀ v : U, 0 ≤ ⟪v, R t v⟫_ℝ := fun t ht v ↦
    (mul_nonneg hℓ₀.le (sq_nonneg _)).trans (hR_coerc t ht v)
  obtain ⟨V_max, hVmax_nn0, hV_ub⟩ := exists_optimalValueFun_upper_bound_on_ball hf_cont hg_cont
    hlip_f hlip_g hdiss_f hg_lin hc_cont hR_cont hlip_c hlip_cT hc_nn hR_psd' hcT_nn hT0 hr
  set I_max : ℝ := Real.sqrt T * Real.sqrt ((V_max + 1) / ℓ₀)
  set R_opt : ℝ := Real.sqrt ((1 + r ^ 2) * Real.exp (2 * max C_f 0 * T + 4 * max C_g 0 * I_max))
  obtain ⟨Lf, hLf, hLf_opt⟩ := hlip_f R_opt; obtain ⟨Lg, hLg, hLg_opt⟩ := hlip_g R_opt
  obtain ⟨Lc, hLc, hLc_opt⟩ := hlip_c R_opt; obtain ⟨LcT, hLcT, hLcT_opt⟩ := hlip_cT R_opt
  set K_y : ℝ := Real.exp (Lf * T + Lg * I_max); set L_val : ℝ := (T * Lc + LcT) * K_y
  refine ⟨⟨L_val, by positivity⟩, fun t ht ↦ lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x₁ hx₁ x₂ hx₂
  have hone_side : ∀ z₁ ∈ Metric.closedBall (0 : E) r, ∀ z₂ ∈ Metric.closedBall (0 : E) r,
      vStar t z₂ - vStar t z₁ ≤ L_val * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set ε' : ℝ := min (ε / 2) 1
    have hε' : 0 < ε' := lt_min (by positivity) zero_lt_one
    have hε'_le1 : ε' ≤ 1 := min_le_right _ _
    obtain ⟨y₀, hy₀⟩ := exists_subinterval_traj_univ (u := 0) hf_cont hg_cont hlip_f hlip_g
      hdiss_f hg_lin ht.1 ht.2 le_rfl z₁ MemLp.zero
    obtain ⟨u, y₁, hy₁, hopt₁⟩ := exists_admissible_lt_localBellmanValue_add
      ⟨_, bolzaStageCost_mem_admissibleCostSet hy₀⟩ hε'
    rw [← optimalValueFun_def, bolzaStageCost_apply] at hopt₁
    obtain ⟨y₂, hy₂⟩ := exists_subinterval_traj_univ hf_cont hg_cont hlip_f hlip_g hdiss_f hg_lin
      ht.1 ht.2 le_rfl z₂ hy₁.memLp_control
    have hv₂_le := localBellmanValue_le_of_admissible
      (bddBelow_admissibleCostSet z₂ (fun s hs z _ ↦ hc_nn s ⟨ht.1.trans hs.1, hs.2⟩ z)
        (fun s hs v ↦ hR_psd' s ⟨ht.1.trans hs.1, hs.2⟩ v)
        ⟨0, by rintro _ ⟨z, _, rfl⟩; exact hcT_nn z⟩) hy₂
    rw [← optimalValueFun_def, bolzaStageCost_apply] at hv₂_le
    have hi₁ := intervalIntegrable_quadControlRunningCost ht.2 hc_cont hR_cont
      hy₁.continuousOn hy₁.memLp_control
    have hi₂ := intervalIntegrable_quadControlRunningCost ht.2 hc_cont hR_cont
      hy₂.continuousOn hy₂.memLp_control
    have hu_L1 : (∫ s in t..T, ‖u s‖) ≤ I_max :=
      (integral_norm_control_le_of_runningCost_bound (B := V_max + 1) hc_cont hR_cont hc_nn hℓ₀
        hR_coerc ht.1 le_rfl hy₁ (by linarith [hcT_nn (y₁ T), hV_ub t ht z₁ hz₁])).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [ht.1])) (Real.sqrt_nonneg _))
    have hin_ball : ∀ (z : E) (y : ℝ → E), z ∈ Metric.closedBall (0 : E) r →
        IsAdmissibleControlTrajOn f g Set.univ t T z u y →
        IsAdmissibleControlTrajOn f g (Metric.closedBall (0 : E) R_opt) t T z u y := fun z y hz hy ↦
      isAdmissibleControlTrajOn_iff.mpr ⟨hy.le, hy.continuousOn, fun s hs ↦
        mem_closedBall_zero_iff.mpr (norm_le_of_dissipative_L1_bound hdiss_f hg_lin ht.1 le_rfl
          hr.le (mem_closedBall_zero_iff.mp hz) hy hu_L1 s hs),
        hy.memLp_control, hy.integrableOn_rhs, hy.eq_add_integral⟩
    have hy₁_b := hin_ball z₁ y₁ hz₁ hy₁; have hy₂_b := hin_ball z₂ y₂ hz₂ hy₂
    have hy_diff : ∀ s ∈ Icc t T, ‖y₁ s - y₂ s‖ ≤ K_y * ‖z₁ - z₂‖ := fun s hs ↦ by
      have hgr := norm_sub_le_of_admissibleControlTrajOn_same_control hy₁_b hy₂_b hLf hLg
        (fun τ hτ ↦ hLf_opt τ ⟨ht.1.trans hτ.1, hτ.2⟩)
        (fun τ hτ ↦ hLg_opt τ ⟨ht.1.trans hτ.1, hτ.2⟩) s hs
      have hm := intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Filter.Eventually.of_forall fun τ ↦ by positivity)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
          (integrableOn_affine_norm_control hy₁.memLp_control Lf Lg))
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
          ((integrableOn_norm_of_memLp_two hy₁.memLp_control).const_mul Lg)),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hm
      exact hgr.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2, hLf, hLg, hu_L1])) (norm_nonneg _))
    have hint_diff : (∫ s in t..T, quadControlRunningCost c R s (y₂ s) (u s)) -
        (∫ s in t..T, quadControlRunningCost c R s (y₁ s) (u s)) ≤
          T * Lc * (K_y * ‖z₁ - z₂‖) := by
      rw [← intervalIntegral.integral_sub hi₂ hi₁]
      have hmono := intervalIntegral.integral_mono_on ht.2 (hi₂.sub hi₁) intervalIntegrable_const
        (g := fun _ ↦ Lc * (K_y * ‖z₁ - z₂‖)) fun s hs ↦ by
          simp only [quadControlRunningCost_apply]
          rw [show (c s (y₂ s) + ⟪u s, R s (u s)⟫_ℝ) - (c s (y₁ s) + ⟪u s, R s (u s)⟫_ℝ) =
            c s (y₂ s) - c s (y₁ s) by ring]
          exact (le_abs_self _).trans ((hLc_opt s ⟨ht.1.trans hs.1, hs.2⟩ (y₂ s)
            (hy₂_b.mem_domain s hs) (y₁ s) (hy₁_b.mem_domain s hs)).trans
            (by rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left (hy_diff s hs) hLc))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      nlinarith [ht.1, ht.2, show 0 ≤ Lc * (K_y * ‖z₁ - z₂‖) by positivity]
    have hterm_diff : c_T (y₂ T) - c_T (y₁ T) ≤ LcT * (K_y * ‖z₁ - z₂‖) :=
      (le_abs_self _).trans ((hLcT_opt (y₂ T) (hy₂_b.mem_domain T (right_mem_Icc.mpr ht.2))
        (y₁ T) (hy₁_b.mem_domain T (right_mem_Icc.mpr ht.2))).trans
        (by rw [norm_sub_rev]
            exact mul_le_mul_of_nonneg_left (hy_diff T (right_mem_Icc.mpr ht.2)) hLcT))
    have hε'_lt : ε' < ε := (min_le_left _ _).trans_lt (by linarith)
    dsimp only [L_val]; linarith
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨by rw [norm_sub_rev]; exact hone_side x₂ hx₂ x₁ hx₁, hone_side x₁ hx₁ x₂ hx₂⟩

include hf_cont hg_cont hlip_f hlip_g hdiss_f hg_lin hc_cont hR_cont hlip_c hlip_cT hc_nn hℓ₀
  hR_coerc hcT_nn in
/-- **Joint continuity of `optimalValueFun` on $[0, T] \times E$** via uniform spatial local
Lipschitz regularity and $1/2$-Hölder continuity in time on bounded balls. -/
theorem continuousOn_optimalValueFun :
    ContinuousOn (Function.uncurry (optimalValueFun f g Set.univ c R c_T T))
      (Icc 0 T ×ˢ Set.univ) := by
  set vStar := optimalValueFun f g Set.univ c R c_T T
  have hlip_v := locallyLipschitz_optimalValueFun hf_cont hg_cont hlip_f hlip_g hdiss_f hg_lin
    hc_cont hR_cont hlip_c hlip_cT hc_nn hℓ₀ hR_coerc hcT_nn
  have hR_psd' : ∀ t ∈ Icc 0 T, ∀ v : U, 0 ≤ ⟪v, R t v⟫_ℝ := fun t ht v ↦
    (mul_nonneg hℓ₀.le (sq_nonneg _)).trans (hR_coerc t ht v)
  have hcT_bdd : BddBelow (range c_T) := ⟨0, by rintro _ ⟨z, rfl⟩; exact hcT_nn z⟩
  have htime_holder : ∀ x₀ : E, ∃ H_x : ℝ, 0 ≤ H_x ∧ ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      t₁ ≤ t₂ → |vStar t₁ x₀ - vStar t₂ x₀| ≤ H_x * Real.sqrt (t₂ - t₁) := by
    intro x₀
    by_cases hT0 : T ≤ 0
    · exact ⟨0, le_rfl, fun t₁ ht₁ t₂ ht₂ _ ↦ by
        simp [show t₁ = t₂ by linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]]⟩
    push Not at hT0
    set r : ℝ := ‖x₀‖ + 1; have hr : 0 < r := by positivity
    have hx₀_r : x₀ ∈ Metric.closedBall (0 : E) r :=
      mem_closedBall_zero_iff.mpr (by dsimp only [r]; linarith)
    obtain ⟨V_x, hVx_nn, hVx_ub⟩ := exists_optimalValueFun_upper_bound_on_ball hf_cont hg_cont
      hlip_f hlip_g hdiss_f hg_lin hc_cont hR_cont hlip_c hlip_cT hc_nn hR_psd' hcT_nn hT0.le hr
    set R_z : ℝ := max r
      (Real.sqrt ((1 + r ^ 2) * Real.exp (2 * max C_f 0 * T + 4 * max C_g 0 * 0)))
    have hRz_pos : 0 < R_z := lt_max_of_lt_left hr
    obtain ⟨M_cz, hMcz_nn, hMcz⟩ := exists_norm_bound_on_Icc_closedBall (T := T) hRz_pos.le
      hc_cont (by simpa only [Real.norm_eq_abs] using hlip_c R_z)
    set I_x : ℝ := Real.sqrt T * Real.sqrt ((V_x + 1) / ℓ₀)
    set R_x : ℝ := max R_z
      (Real.sqrt ((1 + r ^ 2) * Real.exp (2 * max C_f 0 * T + 4 * max C_g 0 * I_x)))
    have hRx_pos : 0 < R_x := lt_max_of_lt_left hRz_pos
    obtain ⟨L_vRx, hLvRx⟩ := hlip_v R_x hRx_pos
    obtain ⟨M_fx, hMfx_nn, hMfx⟩ := exists_norm_bound_on_Icc_closedBall (T := T) hRx_pos.le
      hf_cont (hlip_f R_x)
    set M_gx : ℝ := max C_g 0 * (1 + R_x); have hMgx_nn : 0 ≤ M_gx := by positivity
    set H_x : ℝ := (M_cz + (L_vRx : ℝ) * M_fx) * Real.sqrt T +
      (L_vRx : ℝ) * M_gx * Real.sqrt ((V_x + 1) / ℓ₀)
    refine ⟨H_x, by positivity, fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ ?_⟩
    have hdpp : vStar t₁ x₀ = localBellmanValue f g Set.univ c R (vStar t₂) t₁ t₂ x₀ :=
      optimalValueFun_eq_localBellmanValue_univ_of_dissipative_linear_control
        ht₁₂ ht₂.2 x₀ hf_cont hg_cont
        (fun R₀ ↦ let ⟨L, hL0, hL⟩ := hlip_f R₀
          ⟨L, hL0, fun s hs ↦ hL s ⟨ht₁.1.trans hs.1, hs.2⟩⟩)
        (fun R₀ ↦ let ⟨L, hL0, hL⟩ := hlip_g R₀
          ⟨L, hL0, fun s hs ↦ hL s ⟨ht₁.1.trans hs.1, hs.2⟩⟩)
        (fun s hs ↦ hdiss_f s ⟨ht₁.1.trans hs.1, hs.2⟩)
        (fun s hs ↦ hg_lin s ⟨ht₁.1.trans hs.1, hs.2⟩) hc_cont hR_cont
        (fun s hs ↦ hc_nn s ⟨ht₁.1.trans hs.1, hs.2⟩)
        (fun s hs ↦ hR_psd' s ⟨ht₁.1.trans hs.1, hs.2⟩) hcT_bdd
    have hv₂_nn : ∀ z : E, 0 ≤ vStar t₂ z := fun z ↦
      optimalValueFun_nonneg_on_Icc hf_cont hg_cont hlip_f hlip_g hdiss_f hg_lin
        hc_nn hR_psd' hcT_nn ht₂ z
    have hdt_le_sqrt : t₂ - t₁ ≤ Real.sqrt T * Real.sqrt (t₂ - t₁) :=
      (Real.mul_self_sqrt (sub_nonneg.mpr ht₁₂)).symm.trans_le
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [ht₁.1, ht₂.2]))
          (Real.sqrt_nonneg _))
    obtain ⟨y₀, hy₀⟩ := exists_subinterval_traj_univ (u := 0) hf_cont hg_cont hlip_f hlip_g
      hdiss_f hg_lin ht₁.1 ht₁₂ ht₂.2 x₀ MemLp.zero
    have hy₀_Rz : ∀ s ∈ Icc t₁ t₂, ‖y₀ s‖ ≤ R_z := fun s hs ↦
      (norm_le_of_dissipative_L1_bound hdiss_f hg_lin ht₁.1 ht₂.2 hr.le
        (mem_closedBall_zero_iff.mp hx₀_r) hy₀ (by simp) s hs).trans (le_max_right _ _)
    have hx₀_Rx : x₀ ∈ Metric.closedBall (0 : E) R_x :=
      mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx₀_r).trans
        ((le_max_left _ _).trans (le_max_left _ _)))
    have hg_Rx : ∀ s ∈ Icc t₁ t₂, ∀ z : E, ‖z‖ ≤ R_x → ‖g s z‖ ≤ M_gx := fun s hs z hz ↦
      ((hg_lin s ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩ z).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))).trans
        (mul_le_mul_of_nonneg_left (by linarith) (le_max_right C_g 0))
    have hupper : vStar t₁ x₀ - vStar t₂ x₀ ≤ H_x * Real.sqrt (t₂ - t₁) := by
      have hv_le := localBellmanValue_le_of_admissible
        (bddBelow_admissibleCostSet x₀
          (fun s hs z _ ↦ hc_nn s ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩ z)
          (fun s hs v ↦ hR_psd' s ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩ v)
          ⟨0, by rintro _ ⟨z, _, rfl⟩; exact hv₂_nn z⟩) hy₀
      rw [← hdpp, bolzaStageCost_apply] at hv_le
      have hc_int : (∫ s in t₁..t₂, quadControlRunningCost c R s (y₀ s) ((0 : ℝ → U) s)) ≤
          M_cz * (t₂ - t₁) := by
        have hle := intervalIntegral.integral_mono_on ht₁₂
          (intervalIntegrable_quadControlRunningCost ht₁₂ hc_cont hR_cont hy₀.continuousOn
            hy₀.memLp_control) intervalIntegrable_const (g := fun _ ↦ M_cz) fun s hs ↦ by
            simp only [Pi.zero_apply, quadControlRunningCost_zero_control]
            exact (le_abs_self _).trans
              (hMcz s ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩ (y₀ s) (hy₀_Rz s hs))
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
      have hy₀_exc : ‖y₀ t₂ - x₀‖ ≤ M_fx * (t₂ - t₁) := by
        simpa using hy₀.norm_sub_init_le_of_bound hMfx_nn hMgx_nn
          (fun s hs ↦ hMfx s ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩ (y₀ s)
            ((hy₀_Rz s hs).trans (le_max_left _ _)))
          (fun s hs ↦ hg_Rx s hs (y₀ s) ((hy₀_Rz s hs).trans (le_max_left _ _)))
          t₂ (right_mem_Icc.mpr ht₁₂)
      have hv_diff : vStar t₂ (y₀ t₂) - vStar t₂ x₀ ≤ (L_vRx : ℝ) * (M_fx * (t₂ - t₁)) := by
        have hl := lipschitzOnWith_iff_norm_sub_le.mp (hLvRx t₂ ht₂)
          (mem_closedBall_zero_iff.mpr
            ((hy₀_Rz t₂ (right_mem_Icc.mpr ht₁₂)).trans (le_max_left _ _))) hx₀_Rx
        rw [Real.norm_eq_abs] at hl
        exact (le_abs_self _).trans (hl.trans (mul_le_mul_of_nonneg_left hy₀_exc L_vRx.2))
      have hprod := mul_le_mul_of_nonneg_left hdt_le_sqrt
        (show 0 ≤ M_cz + (L_vRx : ℝ) * M_fx by positivity)
      have hterm2_nn : 0 ≤ (L_vRx : ℝ) * M_gx * Real.sqrt ((V_x + 1) / ℓ₀) *
          Real.sqrt (t₂ - t₁) := by positivity
      dsimp only [H_x]; linarith
    have hlower : vStar t₂ x₀ - vStar t₁ x₀ ≤ H_x * Real.sqrt (t₂ - t₁) := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      set ε' : ℝ := min (ε / 2) 1
      have hε' : 0 < ε' := lt_min (by positivity) zero_lt_one
      have hε'_le1 : ε' ≤ 1 := min_le_right _ _
      obtain ⟨u, y, hy, hopt⟩ := exists_admissible_lt_localBellmanValue_add
        ⟨_, bolzaStageCost_mem_admissibleCostSet hy₀⟩ hε'
      rw [← hdpp, bolzaStageCost_apply] at hopt
      have hu_L1 : (∫ s in t₁..t₂, ‖u s‖) ≤ Real.sqrt (t₂ - t₁) * Real.sqrt ((V_x + 1) / ℓ₀) :=
        integral_norm_control_le_of_runningCost_bound (B := V_x + 1) hc_cont hR_cont hc_nn hℓ₀
          hR_coerc ht₁.1 ht₂.2 hy (by linarith [hv₂_nn (y t₂), hVx_ub t₁ ht₁ x₀ hx₀_r])
      have hy_Rx : ∀ s ∈ Icc t₁ t₂, ‖y s‖ ≤ R_x := fun s hs ↦
        (norm_le_of_dissipative_L1_bound hdiss_f hg_lin ht₁.1 ht₂.2 hr.le
          (mem_closedBall_zero_iff.mp hx₀_r) hy
          (hu_L1.trans (mul_le_mul_of_nonneg_right
            (Real.sqrt_le_sqrt (by linarith [ht₁.1, ht₂.2])) (Real.sqrt_nonneg _))) s hs).trans
          (le_max_right _ _)
      have hy_exc : ‖y t₂ - x₀‖ ≤
          M_fx * (t₂ - t₁) + M_gx * (Real.sqrt (t₂ - t₁) * Real.sqrt ((V_x + 1) / ℓ₀)) :=
        (hy.norm_sub_init_le_of_bound hMfx_nn hMgx_nn
          (fun s hs ↦ hMfx s ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩ (y s) (hy_Rx s hs))
          (fun s hs ↦ hg_Rx s hs (y s) (hy_Rx s hs)) t₂ (right_mem_Icc.mpr ht₁₂)).trans
          (add_le_add_right (mul_le_mul_of_nonneg_left hu_L1 hMgx_nn) _)
      have hrun_nn : 0 ≤ ∫ s in t₁..t₂, quadControlRunningCost c R s (y s) (u s) :=
        intervalIntegral.integral_nonneg ht₁₂ fun s hs ↦
          quadControlRunningCost_nonneg
            (hc_nn s ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩ (y s))
            (hR_psd' s ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩ (u s))
      have hv_diff : vStar t₂ x₀ - vStar t₂ (y t₂) ≤ (L_vRx : ℝ) * ‖y t₂ - x₀‖ := by
        have hl := lipschitzOnWith_iff_norm_sub_le.mp (hLvRx t₂ ht₂) hx₀_Rx
          (mem_closedBall_zero_iff.mpr (hy_Rx t₂ (right_mem_Icc.mpr ht₁₂)))
        rw [Real.norm_eq_abs, norm_sub_rev] at hl; exact (le_abs_self _).trans hl
      have hε'_lt : ε' < ε := (min_le_left _ _).trans_lt (by linarith)
      have hMcz_t : 0 ≤ M_cz * Real.sqrt T * Real.sqrt (t₂ - t₁) := by positivity
      have hprod := mul_le_mul_of_nonneg_left hdt_le_sqrt
        (show 0 ≤ (L_vRx : ℝ) * M_fx by positivity)
      have hlip_step : (L_vRx : ℝ) * ‖y t₂ - x₀‖ ≤ (L_vRx : ℝ) * M_fx * (t₂ - t₁) +
          (L_vRx : ℝ) * M_gx * (Real.sqrt (t₂ - t₁) * Real.sqrt ((V_x + 1) / ℓ₀)) :=
        calc (L_vRx : ℝ) * ‖y t₂ - x₀‖
          _ ≤ (L_vRx : ℝ) * (M_fx * (t₂ - t₁) +
              M_gx * (Real.sqrt (t₂ - t₁) * Real.sqrt ((V_x + 1) / ℓ₀))) :=
              mul_le_mul_of_nonneg_left hy_exc L_vRx.2
          _ = _ := by ring
      have hH_expand : H_x * Real.sqrt (t₂ - t₁) = M_cz * Real.sqrt T * Real.sqrt (t₂ - t₁) +
          (L_vRx : ℝ) * M_fx * (Real.sqrt T * Real.sqrt (t₂ - t₁)) +
          (L_vRx : ℝ) * M_gx * (Real.sqrt (t₂ - t₁) * Real.sqrt ((V_x + 1) / ℓ₀)) := by
        dsimp only [H_x]; ring
      linarith
    exact abs_sub_le_iff.mpr ⟨hupper, hlower⟩
  rw [Metric.continuousOn_iff]
  rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩ ε hε
  obtain ⟨L_r, hLr⟩ := hlip_v (‖x₀‖ + 1) (by positivity)
  obtain ⟨H_x, hHx_nn, hHx⟩ := htime_holder x₀
  set δ_x : ℝ := min 1 ((ε / 2) / ((L_r : ℝ) + 1)); set δ_t : ℝ := ((ε / 2) / (H_x + 1)) ^ 2
  refine ⟨min δ_t δ_x, lt_min (by positivity) (lt_min zero_lt_one (by positivity)), ?_⟩
  rintro ⟨t, x⟩ ⟨ht, _⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hdt : |t - t₀| < δ_t := by simpa [Real.dist_eq] using hdist.1.trans_le (min_le_left _ _)
  have hdx : ‖x - x₀‖ < δ_x := by simpa [dist_eq_norm] using hdist.2.trans_le (min_le_right _ _)
  have hx_in : x ∈ Metric.closedBall (0 : E) (‖x₀‖ + 1) := mem_closedBall_zero_iff.mpr <|
    (norm_le_insert' x x₀).trans (by linarith [hdx.trans_le (min_le_left _ _)])
  have hsp : |vStar t x - vStar t x₀| < ε / 2 := by
    have hl := lipschitzOnWith_iff_norm_sub_le.mp (hLr t ht) hx_in
      (mem_closedBall_zero_iff.mpr (by linarith))
    rw [Real.norm_eq_abs] at hl
    calc |vStar t x - vStar t x₀| ≤ (L_r : ℝ) * ((ε / 2) / ((L_r : ℝ) + 1)) :=
          hl.trans (mul_le_mul_of_nonneg_left (hdx.trans_le (min_le_right _ _)).le L_r.2)
      _ < ε / 2 := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [L_r.2, hε]
  have htm : |vStar t x₀ - vStar t₀ x₀| < ε / 2 := by
    have h1 : |vStar t x₀ - vStar t₀ x₀| ≤ H_x * Real.sqrt |t - t₀| := by
      rcases le_total t t₀ with htt | htt
      · rw [abs_of_nonpos (sub_nonpos.mpr htt), neg_sub]; exact hHx t ht t₀ ht₀ htt
      · rw [abs_of_nonneg (sub_nonneg.mpr htt)]; simpa [abs_sub_comm] using hHx t₀ ht₀ t ht htt
    have hsqrt_lt : Real.sqrt |t - t₀| < (ε / 2) / (H_x + 1) :=
      (Real.sqrt_lt_sqrt (abs_nonneg _) hdt).trans_eq (Real.sqrt_sq (by positivity))
    calc |vStar t x₀ - vStar t₀ x₀| ≤ H_x * ((ε / 2) / (H_x + 1)) :=
          h1.trans (mul_le_mul_of_nonneg_left hsqrt_lt.le hHx_nn)
      _ < ε / 2 := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [hHx_nn, hε]
  rw [Real.dist_eq]
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add hsp htm).trans_eq (add_halves ε))

include hf_cont hg_cont hlip_f hlip_g hdiss_f hg_lin hc_cont hR_cont hlip_c hlip_cT hc_nn hℓ₀
  hR_coerc hcT_nn in
/-- **Terminal-value HJB viscosity existence of `optimalValueFun`** on $[0, T] \times E$ under
standard local Lipschitz, dissipativity, and quadratic control coercivity hypotheses. -/
theorem isTerminalHJBViscositySolution_optimalValueFun :
    IsTerminalHJBViscositySolution f g c R c_T T (optimalValueFun f g Set.univ c R c_T T) :=
  isTerminalHJBViscositySolution_iff.mpr
    ⟨continuousOn_optimalValueFun hf_cont hg_cont hlip_f hlip_g hdiss_f hg_lin
        hc_cont hR_cont hlip_c hlip_cT hc_nn hℓ₀ hR_coerc hcT_nn,
      optimalValueFun_self_univ f g c R c_T T,
      isHJBSubsolutionOn_optimalValueFun hf_cont hg_cont hlip_f hlip_g hdiss_f hg_lin
        hc_cont hR_cont hc_nn
        (fun t ht v ↦ (mul_nonneg hℓ₀.le (sq_nonneg _)).trans (hR_coerc t ht v)) hcT_nn,
      isHJBSupersolutionOn_optimalValueFun hf_cont hg_cont hlip_f hlip_g hdiss_f hg_lin
        hc_cont hR_cont hc_nn hℓ₀ hR_coerc hcT_nn⟩

end SharedExistence

end ViscosityExistence

end Papers.arxiv_2104_06108
