module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arunava Naha, André Teixeira,
   Anders Ahlén, Subhrakanti Dey, "Quickest Detection of Deception Attacks in Networked
   Control Systems with Physical Watermarking", arXiv:2101.01466 (v1),
   https://arxiv.org/abs/2101.01466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01466.MisoLagrangian

import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Sub-Optimal MISO CUSUM Lagrangian, Exact Hessian, and Primal-Dual Optimization

Lean 4 formalization of the sub-optimal MISO CUSUM rank-one watermark Lagrangian, exact Fréchet
gradient, denominator-cleared polynomial stationary system, exact second-order Fréchet Hessian,
controllable/observable `Fin 2` MISO LQG counterexamples to the sub-optimal gradient and Hessian
display formulas, and termination soundness of the primal-dual multiplier algorithm from
`arXiv:2101.01466v1` (Appendix H), proved under standard Lean axioms.

## Main declarations

- **Sub-Optimal CUSUM Lagrangian, Denominator-Cleared System, Exact Hessian & Counterexample**:
  `suboptDenom`, `suboptDenom_pos`, `suboptWatermarkLagrangian`,
  `paperSuboptWatermarkLagrangian`, `paperSuboptWatermarkLagrangian_eq_sub_one`,
  `suboptLagrangianGrad`, `paperSuboptCca`, `paperSuboptCcb`, `paperSuboptCc`,
  `hasFDerivAt_suboptWatermarkLagrangian`, `hasFDerivAt_paperSuboptWatermarkLagrangian`,
  `fderiv_suboptWatermarkLagrangian_apply`, `hasDerivAt_suboptWatermarkLagrangian_dir`,
  `hasDerivAt_suboptWatermarkLagrangian_coord`, `hasDerivAt_suboptWatermarkLagrangian_mu`,
  `hasDerivAt_paperSuboptWatermarkLagrangian_mu`, `suboptDenom_smul_suboptLagrangianGrad`,
  `suboptLagrangianGrad_eq_zero_iff`, `suboptLagrangianHessian`, `paperSuboptHessian`,
  `hasFDerivAt_suboptLagrangianGrad`, `fderiv_suboptLagrangianGrad_apply`,
  `suboptDenom_smul_suboptLagrangianHessian_of_grad_eq_zero`,
  `exists_appendixH_subopt_lagrangian_discrepancy_counterexample`.
- **Primal-Dual Multiplier Update & Termination Soundness**: `primalDualMultiplierStep`,
  `primalDualRun`, `primalDualRun_eq_some_imp`, `primalDualRun_opt_sound`,
  `primalDualRun_subopt_sound`.

## Source correspondence

Compiled source `physical_watermarking_vector_case.tex`:
- `\label{apdx:opt_algo}`, `\label{enq:L_v}`, `\label{eqn:Delta_v_L}`, `\label{eqn:hessian}`:
  `suboptDenom`, `suboptWatermarkLagrangian`, `paperSuboptWatermarkLagrangian`,
  `paperSuboptWatermarkLagrangian_eq_sub_one`, `suboptLagrangianGrad`, `paperSuboptCca`,
  `paperSuboptCcb`, `paperSuboptCc`, `hasFDerivAt_suboptWatermarkLagrangian`,
  `suboptDenom_smul_suboptLagrangianGrad`, `suboptLagrangianGrad_eq_zero_iff`,
  `suboptLagrangianHessian`, `paperSuboptHessian`, `hasFDerivAt_suboptLagrangianGrad`,
  `suboptDenom_smul_suboptLagrangianHessian_of_grad_eq_zero`,
  `exists_appendixH_subopt_lagrangian_discrepancy_counterexample`.
- `\label{algo:opt_e}`: `primalDualMultiplierStep`, `primalDualRun`, `primalDualRun_eq_some_imp`,
  `primalDualRun_opt_sound`, `primalDualRun_subopt_sound`.

## Formalization notes

- In Appendix H (`\label{enq:L_v}`), negating `\label{eqn:subopt_kld_miso}` turns the constant term
  $-\frac{1}{2}$ into $+\frac{1}{2}$, whereas `\label{enq:L_v}` writes $-\frac{1}{2}$
  (`paperSuboptWatermarkLagrangian ... = suboptWatermarkLagrangian ... - 1`); this constant shift
  does not alter derivatives with respect to $v_\lambda$ or $\mu$.
- In `\label{eqn:Delta_v_L}`, the second equality equates the exact gradient
  $\nabla_{v_\lambda} L(v_\lambda, \mu)$ (`suboptLagrangianGrad`) with the denominator-cleared
  cubic vector $C_c(v_\lambda, \mu) v_\lambda$ (`paperSuboptCc`), omitting the strictly positive
  scalar factor $D(v_\lambda) = M_z \sigma_z^2 + v_\lambda^\top M_{ev} v_\lambda$: the exact
  identity is $D(v_\lambda) \nabla_{v_\lambda} L = C_c v_\lambda$, which preserves the stationary
  locus $\nabla_{v_\lambda} L = 0 \iff C_c v_\lambda = 0$.
- In `\label{eqn:hessian}`, `paperSuboptHessian` differentiates the denominator-cleared map
  $C_c v_\lambda = (C_{ca} + (v_\lambda^\top M_{ev} v_\lambda) C_{cb}) v_\lambda$ while omitting
  both the denominator factor $D(v_\lambda)$ and the product-rule term
  $(v_\lambda^\top M_{ev} v_\lambda) C_{cb}^\top$: even at stationary points satisfying
  $\nabla_{v_\lambda} L = 0$ and $v_\lambda^\top H v_\lambda = J$, `paperSuboptHessian` differs
  from both `suboptLagrangianHessian` and `D(v_\lambda) • suboptLagrangianHessian`, as witnessed on
  a controllable, observable `Fin 2` MISO LQG plant in
  `exists_appendixH_subopt_lagrangian_discrepancy_counterexample`.
-/

public section

open Filter ProbabilityTheory Set
open scoped Topology Matrix

namespace Papers.arxiv_2101_01466

section PrivateHelpers

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hS.eq, Matrix.mul_assoc]

private lemma isSymm_direct_watermark {nx np : Type*} [Fintype nx]
    (B : Matrix nx np ℝ) (C : Matrix (Fin 1) nx ℝ) : (Bᵀ * Cᵀ * C * B).IsSymm := by
  have heq : Bᵀ * Cᵀ * C * B = (C * B)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * (C * B) := by
    simp [Matrix.mul_assoc]
  exact heq ▸ isSymm_transpose_mul_mul (C * B) Matrix.isSymm_one

private lemma hasDerivAt_line_zero {np : Type*} [Finite np] (v u : np → ℝ) :
    HasDerivAt (fun t : ℝ ↦ v + t • u) u (0 : ℝ) := by
  cases nonempty_fintype np
  simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v

private lemma vecMulVec_mulVec_apply {np : Type*} [Fintype np] (w u : np → ℝ) (i : np) :
    (Matrix.vecMulVec w w *ᵥ u) i = (w ⬝ᵥ u) * w i := by
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end PrivateHelpers

/-! ### 1. Sub-Optimal CUSUM Lagrangian, Denominator-Cleared System, Exact Hessian & Notes -/

section SuboptimalCusumLagrangian
variable {nx np : Type*} [Fintype nx] [DecidableEq nx] [Fintype np]

section SuboptDefs
variable (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix (Fin 1) nx ℝ)
  (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ)

/-- Sub-optimal MISO CUSUM log-variance denominator
$D(v_\lambda) = M_z \sigma_z^2 + v_\lambda^\top M_{ev} v_\lambda$. -/
noncomputable def suboptDenom (ρ σz_sq : ℝ) (v : np → ℝ) : ℝ :=
  misoAttackGainMz A B C K L ρ * σz_sq + v ⬝ᵥ (misoWatermarkCoreMev A B C K L *ᵥ v)

/-- Definitional unfolding of `suboptDenom`. -/
theorem suboptDenom_def (ρ σz_sq : ℝ) (v : np → ℝ) :
    suboptDenom A B C K L ρ σz_sq v =
      misoAttackGainMz A B C K L ρ * σz_sq +
        v ⬝ᵥ (misoWatermarkCoreMev A B C K L *ᵥ v) := by rfl

@[simp, grind =] lemma suboptDenom_zero (ρ σz_sq : ℝ) :
    suboptDenom A B C K L ρ σz_sq 0 = misoAttackGainMz A B C K L ρ * σz_sq := by
  simp [suboptDenom_def]

/-- Direct-feedthrough cancellation on $\Sigma_e = v v^\top$:
$\sigma_{\widetilde{\gamma}}^2 - (C B (v v^\top) B^\top C^\top)_{0,0} = D(v)$. -/
theorem misoAttackInnovVar_sub_direct_vecMulVec (ρ σz_sq : ℝ) (v : np → ℝ) :
    misoAttackInnovVar A B C K L ρ σz_sq (Matrix.vecMulVec v v) -
        (C * B * Matrix.vecMulVec v v * Bᵀ * Cᵀ) 0 0 =
      suboptDenom A B C K L ρ σz_sq v := by
  rw [misoAttackInnovVar_sub_direct_eq, trace_mul_vecMulVec, suboptDenom_def]

section WithFilterAndCost
variable (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ) (H : Matrix np np ℝ)

/-- Exact sub-optimal MISO CUSUM Lagrangian
$L(v_\lambda, \mu) = -D_{\mathrm{subopt}}(v_\lambda v_\lambda^\top) +
\mu (v_\lambda^\top H v_\lambda - J)$. -/
noncomputable def suboptWatermarkLagrangian (ρ σz_sq J : ℝ) (v : np → ℝ) (μ : ℝ) : ℝ :=
  -misoSuboptKld A B C K L R P ρ σz_sq (Matrix.vecMulVec v v) + μ * (v ⬝ᵥ (H *ᵥ v) - J)

/-- Definitional unfolding of `suboptWatermarkLagrangian`. -/
theorem suboptWatermarkLagrangian_def (ρ σz_sq J : ℝ) (v : np → ℝ) (μ : ℝ) :
    suboptWatermarkLagrangian A B C K L R P H ρ σz_sq J v μ =
      -misoSuboptKld A B C K L R P ρ σz_sq (Matrix.vecMulVec v v) +
        μ * (v ⬝ᵥ (H *ᵥ v) - J) := by rfl

@[simp, grind =] lemma suboptWatermarkLagrangian_zero_right (ρ σz_sq J : ℝ) (v : np → ℝ) :
    suboptWatermarkLagrangian A B C K L R P H ρ σz_sq J v 0 =
      -misoSuboptKld A B C K L R P ρ σz_sq (Matrix.vecMulVec v v) := by
  simp [suboptWatermarkLagrangian_def]

/-- Literal sub-optimal Lagrangian display formula writing $-\frac{1}{2}$ instead of
$+\frac{1}{2}$ for the constant offset term. -/
noncomputable def paperSuboptWatermarkLagrangian (ρ σz_sq J : ℝ) (v : np → ℝ) (μ : ℝ) : ℝ :=
  let Mz := misoAttackGainMz A B C K L ρ
  let Mev := misoWatermarkCoreMev A B C K L
  let σγ := misoNormalInnovVar C R P;
  -(2⁻¹ * ((Mz * σz_sq + v ⬝ᵥ (Mev *ᵥ v) + v ⬝ᵥ ((Bᵀ * Cᵀ * C * B) *ᵥ v)) / σγ)) -
    2⁻¹ + 2⁻¹ * Real.log (Mz * σz_sq + v ⬝ᵥ (Mev *ᵥ v)) - 2⁻¹ * Real.log σγ +
    μ * (v ⬝ᵥ (H *ᵥ v) - J)

/-- Definitional unfolding of `paperSuboptWatermarkLagrangian`. -/
theorem paperSuboptWatermarkLagrangian_def (ρ σz_sq J : ℝ) (v : np → ℝ) (μ : ℝ) :
    paperSuboptWatermarkLagrangian A B C K L R P H ρ σz_sq J v μ =
      (let Mz := misoAttackGainMz A B C K L ρ
       let Mev := misoWatermarkCoreMev A B C K L
       let σγ := misoNormalInnovVar C R P;
       -(2⁻¹ * ((Mz * σz_sq + v ⬝ᵥ (Mev *ᵥ v) + v ⬝ᵥ ((Bᵀ * Cᵀ * C * B) *ᵥ v)) / σγ)) -
         2⁻¹ + 2⁻¹ * Real.log (Mz * σz_sq + v ⬝ᵥ (Mev *ᵥ v)) - 2⁻¹ * Real.log σγ +
         μ * (v ⬝ᵥ (H *ᵥ v) - J)) := by rfl

/-- Exact Fréchet gradient vector of the sub-optimal MISO CUSUM Lagrangian with respect to
$v_\lambda$:
$-(\sigma_\gamma^2)^{-1}(M_{ev} v_\lambda + B^\top C^\top C B v_\lambda) +
D(v_\lambda)^{-1} M_{ev} v_\lambda + 2 \mu H v_\lambda$. -/
noncomputable def suboptLagrangianGrad (ρ σz_sq : ℝ) (v : np → ℝ) (μ : ℝ) : np → ℝ :=
  let Mev := misoWatermarkCoreMev A B C K L
  let σγ := misoNormalInnovVar C R P
  let D := suboptDenom A B C K L ρ σz_sq v;
  (-σγ⁻¹) • (Mev *ᵥ v + (Bᵀ * Cᵀ * C * B) *ᵥ v) + D⁻¹ • (Mev *ᵥ v) + (2 * μ) • (H *ᵥ v)

/-- Definitional unfolding of `suboptLagrangianGrad`. -/
theorem suboptLagrangianGrad_def (ρ σz_sq : ℝ) (v : np → ℝ) (μ : ℝ) :
    suboptLagrangianGrad A B C K L R P H ρ σz_sq v μ =
      (let Mev := misoWatermarkCoreMev A B C K L
       let σγ := misoNormalInnovVar C R P
       let D := suboptDenom A B C K L ρ σz_sq v;
       (-σγ⁻¹) • (Mev *ᵥ v + (Bᵀ * Cᵀ * C * B) *ᵥ v) +
         D⁻¹ • (Mev *ᵥ v) + (2 * μ) • (H *ᵥ v)) := by rfl

@[simp, grind =] lemma suboptLagrangianGrad_apply (ρ σz_sq : ℝ) (v : np → ℝ) (μ : ℝ) (i : np) :
    suboptLagrangianGrad A B C K L R P H ρ σz_sq v μ i =
      -(misoNormalInnovVar C R P)⁻¹ * ((misoWatermarkCoreMev A B C K L *ᵥ v) i +
          ((Bᵀ * Cᵀ * C * B) *ᵥ v) i) +
        (suboptDenom A B C K L ρ σz_sq v)⁻¹ * (misoWatermarkCoreMev A B C K L *ᵥ v) i +
        (2 * μ) * (H *ᵥ v) i := by
  simp [suboptLagrangianGrad_def]; ring

/-- Constant-in-$v_\lambda$ polynomial block matrix $C_{ca} = (1 - M_z \sigma_z^2 / \sigma_\gamma^2)
M_{ev} - (M_z \sigma_z^2 / \sigma_\gamma^2) B^\top C^\top C B + 2 \mu M_z \sigma_z^2 H$. -/
noncomputable def paperSuboptCca (ρ σz_sq μ : ℝ) : Matrix np np ℝ :=
  let Mz := misoAttackGainMz A B C K L ρ
  let Mev := misoWatermarkCoreMev A B C K L
  let σγ := misoNormalInnovVar C R P;
  (1 - Mz * σz_sq / σγ) • Mev - (Mz * σz_sq / σγ) • (Bᵀ * Cᵀ * C * B) +
    (2 * μ * Mz * σz_sq) • H

/-- Definitional unfolding of `paperSuboptCca`. -/
theorem paperSuboptCca_def (ρ σz_sq μ : ℝ) :
    paperSuboptCca A B C K L R P H ρ σz_sq μ =
      (let Mz := misoAttackGainMz A B C K L ρ
       let Mev := misoWatermarkCoreMev A B C K L
       let σγ := misoNormalInnovVar C R P;
       (1 - Mz * σz_sq / σγ) • Mev - (Mz * σz_sq / σγ) • (Bᵀ * Cᵀ * C * B) +
         (2 * μ * Mz * σz_sq) • H) := by rfl

@[simp, grind =] lemma paperSuboptCca_apply (ρ σz_sq μ : ℝ) (i j : np) :
    paperSuboptCca A B C K L R P H ρ σz_sq μ i j =
      (1 - misoAttackGainMz A B C K L ρ * σz_sq / misoNormalInnovVar C R P) *
          misoWatermarkCoreMev A B C K L i j -
        (misoAttackGainMz A B C K L ρ * σz_sq / misoNormalInnovVar C R P) *
          (Bᵀ * Cᵀ * C * B) i j +
        (2 * μ * misoAttackGainMz A B C K L ρ * σz_sq) * H i j := by
  simp [paperSuboptCca_def]

/-- Quadratic-coefficient polynomial block matrix $C_{cb} = 2 \mu H - (\sigma_\gamma^2)^{-1} M_{ev}
- (\sigma_\gamma^2)^{-1} B^\top C^\top C B$. -/
noncomputable def paperSuboptCcb (μ : ℝ) : Matrix np np ℝ :=
  let Mev := misoWatermarkCoreMev A B C K L
  let σγ := misoNormalInnovVar C R P;
  (2 * μ) • H - σγ⁻¹ • Mev - σγ⁻¹ • (Bᵀ * Cᵀ * C * B)

/-- Definitional unfolding of `paperSuboptCcb`. -/
theorem paperSuboptCcb_def (μ : ℝ) :
    paperSuboptCcb A B C K L R P H μ =
      (let Mev := misoWatermarkCoreMev A B C K L
       let σγ := misoNormalInnovVar C R P;
       (2 * μ) • H - σγ⁻¹ • Mev - σγ⁻¹ • (Bᵀ * Cᵀ * C * B)) := by rfl

@[simp, grind =] lemma paperSuboptCcb_apply (μ : ℝ) (i j : np) :
    paperSuboptCcb A B C K L R P H μ i j =
      (2 * μ) * H i j - (misoNormalInnovVar C R P)⁻¹ * misoWatermarkCoreMev A B C K L i j -
        (misoNormalInnovVar C R P)⁻¹ * (Bᵀ * Cᵀ * C * B) i j := by
  simp [paperSuboptCcb_def]

/-- Denominator-cleared polynomial matrix $C_c(v_\lambda, \mu) = C_{ca} +
(v_\lambda^\top M_{ev} v_\lambda) C_{cb}$. -/
noncomputable def paperSuboptCc (ρ σz_sq : ℝ) (v : np → ℝ) (μ : ℝ) : Matrix np np ℝ :=
  paperSuboptCca A B C K L R P H ρ σz_sq μ +
    (v ⬝ᵥ (misoWatermarkCoreMev A B C K L *ᵥ v)) • paperSuboptCcb A B C K L R P H μ

/-- Definitional unfolding of `paperSuboptCc`. -/
theorem paperSuboptCc_def (ρ σz_sq : ℝ) (v : np → ℝ) (μ : ℝ) :
    paperSuboptCc A B C K L R P H ρ σz_sq v μ =
      paperSuboptCca A B C K L R P H ρ σz_sq μ +
        (v ⬝ᵥ (misoWatermarkCoreMev A B C K L *ᵥ v)) • paperSuboptCcb A B C K L R P H μ := by rfl

@[simp, grind =] lemma paperSuboptCc_apply (ρ σz_sq : ℝ) (v : np → ℝ) (μ : ℝ) (i j : np) :
    paperSuboptCc A B C K L R P H ρ σz_sq v μ i j =
      paperSuboptCca A B C K L R P H ρ σz_sq μ i j +
        (v ⬝ᵥ (misoWatermarkCoreMev A B C K L *ᵥ v)) *
          paperSuboptCcb A B C K L R P H μ i j := by
  simp only [paperSuboptCc_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- Exact second-order Fréchet Hessian matrix of `suboptWatermarkLagrangian` with respect to
$v_\lambda$:
$-(\sigma_\gamma^2)^{-1}(M_{ev} + B^\top C^\top C B) + D^{-1} M_{ev} -
2 D^{-2} (M_{ev} v_\lambda)(M_{ev} v_\lambda)^\top + 2 \mu H$. -/
noncomputable def suboptLagrangianHessian (ρ σz_sq : ℝ) (v : np → ℝ) (μ : ℝ) : Matrix np np ℝ :=
  let Mev := misoWatermarkCoreMev A B C K L
  let σγ := misoNormalInnovVar C R P
  let D := suboptDenom A B C K L ρ σz_sq v;
  (-σγ⁻¹) • (Mev + Bᵀ * Cᵀ * C * B) + D⁻¹ • Mev -
    (2 * D⁻¹ ^ 2) • Matrix.vecMulVec (Mev *ᵥ v) (Mev *ᵥ v) + (2 * μ) • H

/-- Definitional unfolding of `suboptLagrangianHessian`. -/
theorem suboptLagrangianHessian_def (ρ σz_sq : ℝ) (v : np → ℝ) (μ : ℝ) :
    suboptLagrangianHessian A B C K L R P H ρ σz_sq v μ =
      (let Mev := misoWatermarkCoreMev A B C K L
       let σγ := misoNormalInnovVar C R P
       let D := suboptDenom A B C K L ρ σz_sq v;
       (-σγ⁻¹) • (Mev + Bᵀ * Cᵀ * C * B) + D⁻¹ • Mev -
         (2 * D⁻¹ ^ 2) • Matrix.vecMulVec (Mev *ᵥ v) (Mev *ᵥ v) + (2 * μ) • H) := by rfl

@[simp, grind =] lemma suboptLagrangianHessian_apply (ρ σz_sq : ℝ) (v : np → ℝ) (μ : ℝ)
    (i j : np) :
    suboptLagrangianHessian A B C K L R P H ρ σz_sq v μ i j =
      -(misoNormalInnovVar C R P)⁻¹ *
          (misoWatermarkCoreMev A B C K L i j + (Bᵀ * Cᵀ * C * B) i j) +
        (suboptDenom A B C K L ρ σz_sq v)⁻¹ * misoWatermarkCoreMev A B C K L i j -
        (2 * (suboptDenom A B C K L ρ σz_sq v)⁻¹ ^ 2) *
          ((misoWatermarkCoreMev A B C K L *ᵥ v) i *
            (misoWatermarkCoreMev A B C K L *ᵥ v) j) +
        (2 * μ) * H i j := by
  simp [suboptLagrangianHessian_def, Matrix.vecMulVec_apply]; ring

/-- Literal Hessian display formula $H_s = C_{ca}^\top + 2 M_{ev} v_\lambda v_\lambda^\top
C_{cb}$. -/
noncomputable def paperSuboptHessian (ρ σz_sq : ℝ) (v : np → ℝ) (μ : ℝ) : Matrix np np ℝ :=
  let Mev := misoWatermarkCoreMev A B C K L;
  (paperSuboptCca A B C K L R P H ρ σz_sq μ)ᵀ +
    (2 : ℝ) • (Mev * Matrix.vecMulVec v v * paperSuboptCcb A B C K L R P H μ)

/-- Definitional unfolding of `paperSuboptHessian`. -/
theorem paperSuboptHessian_def (ρ σz_sq : ℝ) (v : np → ℝ) (μ : ℝ) :
    paperSuboptHessian A B C K L R P H ρ σz_sq v μ =
      (let Mev := misoWatermarkCoreMev A B C K L;
       (paperSuboptCca A B C K L R P H ρ σz_sq μ)ᵀ +
         (2 : ℝ) • (Mev * Matrix.vecMulVec v v * paperSuboptCcb A B C K L R P H μ)) := by rfl

@[simp, grind =] lemma paperSuboptHessian_apply (ρ σz_sq : ℝ) (v : np → ℝ) (μ : ℝ) (i j : np) :
    paperSuboptHessian A B C K L R P H ρ σz_sq v μ i j =
      paperSuboptCca A B C K L R P H ρ σz_sq μ j i +
        2 * (misoWatermarkCoreMev A B C K L * Matrix.vecMulVec v v *
          paperSuboptCcb A B C K L R P H μ) i j := by
  simp [paperSuboptHessian_def]

/-- Partial derivative of `suboptWatermarkLagrangian` with respect to $\mu$. -/
theorem hasDerivAt_suboptWatermarkLagrangian_mu (ρ σz_sq J : ℝ) (v : np → ℝ) (μ : ℝ) :
    HasDerivAt (fun μ' : ℝ ↦ suboptWatermarkLagrangian A B C K L R P H ρ σz_sq J v μ')
      (v ⬝ᵥ (H *ᵥ v) - J) μ := by
  simp_rw [suboptWatermarkLagrangian_def]
  simpa [one_mul] using ((hasDerivAt_id μ).mul_const (v ⬝ᵥ (H *ᵥ v) - J)).const_add
    (-misoSuboptKld A B C K L R P ρ σz_sq (Matrix.vecMulVec v v))

/-- Partial derivative of `paperSuboptWatermarkLagrangian` with respect to $\mu$. -/
theorem hasDerivAt_paperSuboptWatermarkLagrangian_mu (ρ σz_sq J : ℝ) (v : np → ℝ) (μ : ℝ) :
    HasDerivAt (fun μ' : ℝ ↦ paperSuboptWatermarkLagrangian A B C K L R P H ρ σz_sq J v μ')
      (v ⬝ᵥ (H *ᵥ v) - J) μ := by
  let c : ℝ := -(2⁻¹ * ((misoAttackGainMz A B C K L ρ * σz_sq +
      v ⬝ᵥ (misoWatermarkCoreMev A B C K L *ᵥ v) + v ⬝ᵥ ((Bᵀ * Cᵀ * C * B) *ᵥ v)) /
    misoNormalInnovVar C R P)) - 2⁻¹ +
    2⁻¹ * Real.log (misoAttackGainMz A B C K L ρ * σz_sq +
      v ⬝ᵥ (misoWatermarkCoreMev A B C K L *ᵥ v)) -
    2⁻¹ * Real.log (misoNormalInnovVar C R P)
  have hfun : (fun μ' : ℝ ↦ paperSuboptWatermarkLagrangian A B C K L R P H ρ σz_sq J v μ') =
      fun μ' : ℝ ↦ c + μ' * (v ⬝ᵥ (H *ᵥ v) - J) := by
    ext μ'; rw [paperSuboptWatermarkLagrangian_def]
  rw [hfun]
  simpa [one_mul] using ((hasDerivAt_id μ).mul_const (v ⬝ᵥ (H *ᵥ v) - J)).const_add c

end WithFilterAndCost
end SuboptDefs

section SuboptTheorems
variable {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
  {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ}

/-- Strict positivity $D(v) > 0$ for all $v$ when $\mathcal{A}$ is Schur stable, $|\rho| < 1$, and
$\sigma_z^2 > 0$. -/
theorem suboptDenom_pos {ρ σz_sq : ℝ} (hcalA : (attackFilterMatrix A B C K L).IsSchurStable)
    (hρ : |ρ| < 1) (hσz : 0 < σz_sq) (v : np → ℝ) :
    0 < suboptDenom A B C K L ρ σz_sq v := by
  rw [suboptDenom_def]
  have hquad : 0 ≤ v ⬝ᵥ (misoWatermarkCoreMev A B C K L *ᵥ v) := by
    simpa using (posSemidef_misoWatermarkCoreMev hcalA).dotProduct_mulVec_nonneg v
  exact add_pos_of_pos_of_nonneg (mul_pos (misoAttackGainMz_pos hcalA hρ) hσz) hquad

/-- Exact constant-offset relation `paperSuboptWatermarkLagrangian ... =
suboptWatermarkLagrangian ... - 1` whenever `suboptDenom ≠ 0` and `misoNormalInnovVar ≠ 0`. -/
theorem paperSuboptWatermarkLagrangian_eq_sub_one {R : Matrix (Fin 1) (Fin 1) ℝ}
    {P : Matrix nx nx ℝ} (H : Matrix np np ℝ) {ρ σz_sq : ℝ} (J : ℝ) {v : np → ℝ} (μ : ℝ)
    (hD : suboptDenom A B C K L ρ σz_sq v ≠ 0) (hSγ : misoNormalInnovVar C R P ≠ 0) :
    paperSuboptWatermarkLagrangian A B C K L R P H ρ σz_sq J v μ =
      suboptWatermarkLagrangian A B C K L R P H ρ σz_sq J v μ - 1 := by
  have hme : v ⬝ᵥ (misoWatermarkGainMe A B C K L *ᵥ v) =
      v ⬝ᵥ (misoWatermarkCoreMev A B C K L *ᵥ v) + v ⬝ᵥ ((Bᵀ * Cᵀ * C * B) *ᵥ v) := by
    rw [misoWatermarkGainMe_def, Matrix.add_mulVec, dotProduct_add]
  rw [paperSuboptWatermarkLagrangian_def, suboptWatermarkLagrangian_def, misoSuboptKld_def,
    misoAttackInnovVar_sub_direct_vecMulVec, Real.log_div hD hSγ, misoAttackInnovVar_vecMulVec,
    hme, suboptDenom_def]
  dsimp only
  ring

/-- Symmetry of `paperSuboptCca` when $\mathcal{A}$ is Schur stable and $H$ is symmetric. -/
theorem isSymm_paperSuboptCca (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ)
    {H : Matrix np np ℝ} (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hH : H.IsSymm)
    (ρ σz_sq μ : ℝ) : (paperSuboptCca A B C K L R P H ρ σz_sq μ).IsSymm := by
  rw [paperSuboptCca_def]
  exact (((isSymm_misoWatermarkCoreMev hcalA).smul _).sub
    ((isSymm_direct_watermark B C).smul _)).add (hH.smul _)

/-- Symmetry of `paperSuboptCcb` when $\mathcal{A}$ is Schur stable and $H$ is symmetric. -/
theorem isSymm_paperSuboptCcb (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ)
    {H : Matrix np np ℝ} (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hH : H.IsSymm)
    (μ : ℝ) : (paperSuboptCcb A B C K L R P H μ).IsSymm := by
  rw [paperSuboptCcb_def]
  exact ((hH.smul _).sub ((isSymm_misoWatermarkCoreMev hcalA).smul _)).sub
    ((isSymm_direct_watermark B C).smul _)

/-- Symmetry of `paperSuboptCc` when $\mathcal{A}$ is Schur stable and $H$ is symmetric. -/
theorem isSymm_paperSuboptCc (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ)
    {H : Matrix np np ℝ} (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hH : H.IsSymm)
    (ρ σz_sq : ℝ) (v : np → ℝ) (μ : ℝ) :
    (paperSuboptCc A B C K L R P H ρ σz_sq v μ).IsSymm := by
  rw [paperSuboptCc_def]
  exact (isSymm_paperSuboptCca R P hcalA hH ρ σz_sq μ).add
    ((isSymm_paperSuboptCcb R P hcalA hH μ).smul _)

/-- Symmetry of `suboptLagrangianHessian` when $\mathcal{A}$ is Schur stable and $H$ is
symmetric. -/
theorem isSymm_suboptLagrangianHessian (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ)
    {H : Matrix np np ℝ} (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hH : H.IsSymm)
    (ρ σz_sq : ℝ) (v : np → ℝ) (μ : ℝ) :
    (suboptLagrangianHessian A B C K L R P H ρ σz_sq v μ).IsSymm := by
  rw [suboptLagrangianHessian_def]
  exact (((((isSymm_misoWatermarkCoreMev hcalA).add (isSymm_direct_watermark B C)).smul _).add
    ((isSymm_misoWatermarkCoreMev hcalA).smul _)).sub
    ((isSymm_vecMulVec _).smul _)).add (hH.smul _)

/-- **Exact Fréchet derivative of `suboptWatermarkLagrangian` with respect to $v_\lambda$**:
equals `u ↦ suboptLagrangianGrad ... v μ ⬝ᵥ u`. -/
theorem hasFDerivAt_suboptWatermarkLagrangian {R : Matrix (Fin 1) (Fin 1) ℝ}
    {P : Matrix nx nx ℝ} {H : Matrix np np ℝ} {ρ σz_sq : ℝ} (J : ℝ)
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hρ : |ρ| < 1)
    (hσz : 0 < σz_sq) (hSγ : 0 < misoNormalInnovVar C R P) (hH : H.IsSymm)
    (v : np → ℝ) (μ : ℝ) :
    HasFDerivAt (fun v' : np → ℝ ↦ suboptWatermarkLagrangian A B C K L R P H ρ σz_sq J v' μ)
      ((dotProductBilin ℝ ℝ (suboptLagrangianGrad A B C K L R P H ρ σz_sq v μ))
        |>.toContinuousLinearMap) v := by
  let Mev := misoWatermarkCoreMev A B C K L
  let Me := misoWatermarkGainMe A B C K L
  let σγ := misoNormalInnovVar C R P
  let D := suboptDenom A B C K L ρ σz_sq v
  have hD_pos : 0 < D := suboptDenom_pos hcalA hρ hσz v
  have hSγ_ne : σγ ≠ 0 := hSγ.ne'
  have hMe_symm : Me.IsSymm := isSymm_misoWatermarkGainMe hcalA
  have hMev_symm : Mev.IsSymm := isSymm_misoWatermarkCoreMev hcalA
  have hfun : (fun v' : np → ℝ ↦ suboptWatermarkLagrangian A B C K L R P H ρ σz_sq J v' μ) =
      fun v' : np → ℝ ↦ -(2⁻¹ * (((misoAttackGainMz A B C K L ρ * σz_sq +
          v' ⬝ᵥ (Me *ᵥ v')) / σγ - 1) -
        Real.log (suboptDenom A B C K L ρ σz_sq v' / σγ))) + μ * (v' ⬝ᵥ (H *ᵥ v') - J) := by
    ext v'
    rw [suboptWatermarkLagrangian_def, misoSuboptKld_def, misoAttackInnovVar_sub_direct_vecMulVec,
      misoAttackInnovVar_vecMulVec]
  rw [hfun]
  have hlin : HasFDerivAt
      (fun v' : np → ℝ ↦ (misoAttackGainMz A B C K L ρ * σz_sq + v' ⬝ᵥ (Me *ᵥ v')) / σγ - 1)
      ((σγ⁻¹ : ℝ) • (dotProductBilin ℝ ℝ ((2 : ℝ) • (Me *ᵥ v))).toContinuousLinearMap) v := by
    simpa [div_eq_inv_mul] using
      (((isSymm_hasFDerivAt_dotProduct_mulVec hMe_symm v).const_add
        (misoAttackGainMz A B C K L ρ * σz_sq)).const_mul σγ⁻¹).sub_const 1
  have hD_fderiv : HasFDerivAt (fun v' : np → ℝ ↦ suboptDenom A B C K L ρ σz_sq v' / σγ)
      ((σγ⁻¹ : ℝ) • (dotProductBilin ℝ ℝ ((2 : ℝ) • (Mev *ᵥ v))).toContinuousLinearMap) v := by
    simp_rw [suboptDenom_def, div_eq_inv_mul]
    exact ((isSymm_hasFDerivAt_dotProduct_mulVec hMev_symm v).const_add
      (misoAttackGainMz A B C K L ρ * σz_sq)).const_mul σγ⁻¹
  have hlog := hD_fderiv.log (div_pos hD_pos hSγ).ne'
  have hkld := ((hlin.sub hlog).const_mul 2⁻¹).neg
  have hpen := ((isSymm_hasFDerivAt_dotProduct_mulVec hH v).sub_const J).const_mul μ
  refine (hkld.add hpen).congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  have hMe_vec : Me *ᵥ v = Mev *ᵥ v + (Bᵀ * Cᵀ * C * B) *ᵥ v := by
    dsimp only [Me, Mev]; rw [misoWatermarkGainMe_def, Matrix.add_mulVec]
  have hcancel : (D / σγ)⁻¹ * σγ⁻¹ = D⁻¹ := by field_simp [hD_pos.ne', hSγ_ne]
  simp only [add_apply, neg_apply, sub_apply, smul_apply, LinearMap.coe_toContinuousLinearMap',
    dotProductBilin_apply_apply, smul_eq_mul]
  change -(2⁻¹ * (σγ⁻¹ * (((2 : ℝ) • (Me *ᵥ v)) ⬝ᵥ u) -
        (D / σγ)⁻¹ * (σγ⁻¹ * (((2 : ℝ) • (Mev *ᵥ v)) ⬝ᵥ u)))) +
      μ * (((2 : ℝ) • (H *ᵥ v)) ⬝ᵥ u) =
    suboptLagrangianGrad A B C K L R P H ρ σz_sq v μ ⬝ᵥ u
  rw [suboptLagrangianGrad_def]
  dsimp only [Mev, σγ, D]
  rw [hMe_vec]
  simp only [smul_dotProduct, add_dotProduct, smul_eq_mul]
  calc -(2⁻¹ * (σγ⁻¹ * (2 * ((Mev *ᵥ v) ⬝ᵥ u + ((Bᵀ * Cᵀ * C * B) *ᵥ v) ⬝ᵥ u)) -
        (D / σγ)⁻¹ * (σγ⁻¹ * (2 * ((Mev *ᵥ v) ⬝ᵥ u))))) + μ * (2 * ((H *ᵥ v) ⬝ᵥ u))
      = -σγ⁻¹ * ((Mev *ᵥ v) ⬝ᵥ u + ((Bᵀ * Cᵀ * C * B) *ᵥ v) ⬝ᵥ u) +
        ((D / σγ)⁻¹ * σγ⁻¹) * ((Mev *ᵥ v) ⬝ᵥ u) + 2 * μ * ((H *ᵥ v) ⬝ᵥ u) := by ring
    _ = -σγ⁻¹ * ((Mev *ᵥ v) ⬝ᵥ u + ((Bᵀ * Cᵀ * C * B) *ᵥ v) ⬝ᵥ u) +
        D⁻¹ * ((Mev *ᵥ v) ⬝ᵥ u) + 2 * μ * ((H *ᵥ v) ⬝ᵥ u) := by rw [hcancel]

/-- `paperSuboptWatermarkLagrangian` has the exact same Fréchet derivative with respect to
$v_\lambda$ as `suboptWatermarkLagrangian`. -/
theorem hasFDerivAt_paperSuboptWatermarkLagrangian {R : Matrix (Fin 1) (Fin 1) ℝ}
    {P : Matrix nx nx ℝ} {H : Matrix np np ℝ} {ρ σz_sq : ℝ} (J : ℝ)
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hρ : |ρ| < 1)
    (hσz : 0 < σz_sq) (hSγ : 0 < misoNormalInnovVar C R P) (hH : H.IsSymm)
    (v : np → ℝ) (μ : ℝ) :
    HasFDerivAt (fun v' : np → ℝ ↦ paperSuboptWatermarkLagrangian A B C K L R P H ρ σz_sq J v' μ)
      ((dotProductBilin ℝ ℝ (suboptLagrangianGrad A B C K L R P H ρ σz_sq v μ))
        |>.toContinuousLinearMap) v := by
  have heq : (fun v' : np → ℝ ↦ paperSuboptWatermarkLagrangian A B C K L R P H ρ σz_sq J v' μ) =
      fun v' : np → ℝ ↦ suboptWatermarkLagrangian A B C K L R P H ρ σz_sq J v' μ - 1 := by
    ext v'
    exact paperSuboptWatermarkLagrangian_eq_sub_one H J μ
      (suboptDenom_pos hcalA hρ hσz v').ne' hSγ.ne'
  rw [heq]
  exact (hasFDerivAt_suboptWatermarkLagrangian J hcalA hρ hσz hSγ hH v μ).sub_const 1

/-- Evaluation of `fderiv` of `suboptWatermarkLagrangian` at direction `u`. -/
theorem fderiv_suboptWatermarkLagrangian_apply {R : Matrix (Fin 1) (Fin 1) ℝ}
    {P : Matrix nx nx ℝ} {H : Matrix np np ℝ} {ρ σz_sq : ℝ} (J : ℝ)
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hρ : |ρ| < 1)
    (hσz : 0 < σz_sq) (hSγ : 0 < misoNormalInnovVar C R P) (hH : H.IsSymm)
    (v : np → ℝ) (μ : ℝ) (u : np → ℝ) :
    fderiv ℝ (fun v' : np → ℝ ↦ suboptWatermarkLagrangian A B C K L R P H ρ σz_sq J v' μ) v u =
      suboptLagrangianGrad A B C K L R P H ρ σz_sq v μ ⬝ᵥ u := by
  rw [(hasFDerivAt_suboptWatermarkLagrangian J hcalA hρ hσz hSγ hH v μ).fderiv]; rfl

/-- Directional derivative of `suboptWatermarkLagrangian` along `t ↦ v + t • u` at `0`. -/
theorem hasDerivAt_suboptWatermarkLagrangian_dir {R : Matrix (Fin 1) (Fin 1) ℝ}
    {P : Matrix nx nx ℝ} {H : Matrix np np ℝ} {ρ σz_sq : ℝ} (J : ℝ)
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hρ : |ρ| < 1)
    (hσz : 0 < σz_sq) (hSγ : 0 < misoNormalInnovVar C R P) (hH : H.IsSymm)
    (v : np → ℝ) (μ : ℝ) (u : np → ℝ) :
    HasDerivAt (fun t : ℝ ↦ suboptWatermarkLagrangian A B C K L R P H ρ σz_sq J (v + t • u) μ)
      (suboptLagrangianGrad A B C K L R P H ρ σz_sq v μ ⬝ᵥ u) 0 := by
  have hv0 : v + (0 : ℝ) • u = v := by simp
  have hf : HasFDerivAt
      (fun v' : np → ℝ ↦ suboptWatermarkLagrangian A B C K L R P H ρ σz_sq J v' μ)
      ((dotProductBilin ℝ ℝ (suboptLagrangianGrad A B C K L R P H ρ σz_sq v μ))
        |>.toContinuousLinearMap)
      (v + (0 : ℝ) • u) := by
    rw [hv0]; exact hasFDerivAt_suboptWatermarkLagrangian J hcalA hρ hσz hSγ hH v μ
  simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap',
    dotProductBilin_apply_apply] using hf.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line_zero v u)

/-- Coordinate partial derivative of `suboptWatermarkLagrangian` along `Pi.single j 1`. -/
theorem hasDerivAt_suboptWatermarkLagrangian_coord [DecidableEq np]
    {R : Matrix (Fin 1) (Fin 1) ℝ} {P : Matrix nx nx ℝ} {H : Matrix np np ℝ}
    {ρ σz_sq : ℝ} (J : ℝ)
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hρ : |ρ| < 1)
    (hσz : 0 < σz_sq) (hSγ : 0 < misoNormalInnovVar C R P) (hH : H.IsSymm)
    (v : np → ℝ) (μ : ℝ) (j : np) :
    HasDerivAt (fun t : ℝ ↦
        suboptWatermarkLagrangian A B C K L R P H ρ σz_sq J (v + t • Pi.single j 1) μ)
      (suboptLagrangianGrad A B C K L R P H ρ σz_sq v μ j) 0 := by
  simpa [dotProduct_single, mul_one] using
    hasDerivAt_suboptWatermarkLagrangian_dir J hcalA hρ hσz hSγ hH v μ (Pi.single j 1)

/-- **Exact denominator-clearing identity**: whenever `suboptDenom ... v ≠ 0`,
$D(v) \nabla_v L(v, \mu) = C_c(v, \mu) v$. -/
theorem suboptDenom_smul_suboptLagrangianGrad (R : Matrix (Fin 1) (Fin 1) ℝ)
    (P : Matrix nx nx ℝ) (H : Matrix np np ℝ) {ρ σz_sq : ℝ} {v : np → ℝ} (μ : ℝ)
    (hD : suboptDenom A B C K L ρ σz_sq v ≠ 0) :
    suboptDenom A B C K L ρ σz_sq v • suboptLagrangianGrad A B C K L R P H ρ σz_sq v μ =
      paperSuboptCc A B C K L R P H ρ σz_sq v μ *ᵥ v := by
  let D := suboptDenom A B C K L ρ σz_sq v
  have hDD : D * D⁻¹ = 1 := mul_inv_cancel₀ hD
  ext i
  rw [Pi.smul_apply, smul_eq_mul, suboptLagrangianGrad_apply, paperSuboptCc_def,
    Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    paperSuboptCca_def, paperSuboptCcb_def]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  change D * (-(misoNormalInnovVar C R P)⁻¹ * ((misoWatermarkCoreMev A B C K L *ᵥ v) i +
        ((Bᵀ * Cᵀ * C * B) *ᵥ v) i) +
      D⁻¹ * (misoWatermarkCoreMev A B C K L *ᵥ v) i + (2 * μ) * (H *ᵥ v) i) = _
  have hD_expand : D = misoAttackGainMz A B C K L ρ * σz_sq +
      v ⬝ᵥ (misoWatermarkCoreMev A B C K L *ᵥ v) := rfl
  calc D * (-(misoNormalInnovVar C R P)⁻¹ * ((misoWatermarkCoreMev A B C K L *ᵥ v) i +
          ((Bᵀ * Cᵀ * C * B) *ᵥ v) i) +
        D⁻¹ * (misoWatermarkCoreMev A B C K L *ᵥ v) i + (2 * μ) * (H *ᵥ v) i)
      = D * (-(misoNormalInnovVar C R P)⁻¹ * ((misoWatermarkCoreMev A B C K L *ᵥ v) i +
          ((Bᵀ * Cᵀ * C * B) *ᵥ v) i) + (2 * μ) * (H *ᵥ v) i) +
        (D * D⁻¹) * (misoWatermarkCoreMev A B C K L *ᵥ v) i := by ring
    _ = _ := by rw [hDD, hD_expand]; ring

/-- **Stationary-locus equivalence**: under Schur stability of $\mathcal{A}$, $|\rho| < 1$, and
$\sigma_z^2 > 0$, `suboptLagrangianGrad ... v μ = 0` if and only if
`paperSuboptCc ... v μ *ᵥ v = 0`. -/
theorem suboptLagrangianGrad_eq_zero_iff (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ)
    (H : Matrix np np ℝ) {ρ σz_sq : ℝ} (hcalA : (attackFilterMatrix A B C K L).IsSchurStable)
    (hρ : |ρ| < 1) (hσz : 0 < σz_sq) (v : np → ℝ) (μ : ℝ) :
    suboptLagrangianGrad A B C K L R P H ρ σz_sq v μ = 0 ↔
      paperSuboptCc A B C K L R P H ρ σz_sq v μ *ᵥ v = 0 := by
  have hD : suboptDenom A B C K L ρ σz_sq v ≠ 0 := (suboptDenom_pos hcalA hρ hσz v).ne'
  rw [← suboptDenom_smul_suboptLagrangianGrad R P H μ hD, smul_eq_zero, or_iff_right hD]

/-- **Exact Fréchet derivative of `suboptLagrangianGrad` with respect to $v_\lambda$**: its
representing matrix is `suboptLagrangianHessian ... v μ`. -/
theorem hasFDerivAt_suboptLagrangianGrad (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ)
    (H : Matrix np np ℝ) {ρ σz_sq : ℝ} (hcalA : (attackFilterMatrix A B C K L).IsSchurStable)
    (hρ : |ρ| < 1) (hσz : 0 < σz_sq) (v : np → ℝ) (μ : ℝ) :
    HasFDerivAt (fun v' : np → ℝ ↦ suboptLagrangianGrad A B C K L R P H ρ σz_sq v' μ)
      (suboptLagrangianHessian A B C K L R P H ρ σz_sq v μ).mulVecLin.toContinuousLinearMap v := by
  let Mev := misoWatermarkCoreMev A B C K L
  let Mdir := Bᵀ * Cᵀ * C * B
  let σγ := misoNormalInnovVar C R P
  let D := suboptDenom A B C K L ρ σz_sq v
  have hD_pos : 0 < D := suboptDenom_pos hcalA hρ hσz v
  have hMev_symm : Mev.IsSymm := isSymm_misoWatermarkCoreMev hcalA
  have hfun : (fun v' : np → ℝ ↦ suboptLagrangianGrad A B C K L R P H ρ σz_sq v' μ) =
      fun v' : np → ℝ ↦ (((-σγ⁻¹) • (Mev + Mdir) + (2 * μ) • H) *ᵥ v') +
        (suboptDenom A B C K L ρ σz_sq v')⁻¹ • (Mev *ᵥ v') := by
    ext v' i
    rw [suboptLagrangianGrad_apply]
    simp only [Mev, Mdir, σγ, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [hfun]
  have hlin := (((-σγ⁻¹) • (Mev + Mdir) + (2 * μ) • H).mulVecLin
    |>.toContinuousLinearMap).hasFDerivAt (x := v)
  have hD_fderiv : HasFDerivAt (fun v' : np → ℝ ↦ suboptDenom A B C K L ρ σz_sq v')
      ((dotProductBilin ℝ ℝ ((2 : ℝ) • (Mev *ᵥ v))).toContinuousLinearMap) v := by
    simp_rw [suboptDenom_def]
    exact (isSymm_hasFDerivAt_dotProduct_mulVec hMev_symm v).const_add
      (misoAttackGainMz A B C K L ρ * σz_sq)
  have hinv : HasFDerivAt (fun v' : np → ℝ ↦ (suboptDenom A B C K L ρ σz_sq v')⁻¹)
      ((-(D ^ 2)⁻¹ : ℝ) •
        (dotProductBilin ℝ ℝ ((2 : ℝ) • (Mev *ᵥ v))).toContinuousLinearMap) v :=
    (hasDerivAt_inv hD_pos.ne').comp_hasFDerivAt v hD_fderiv
  have hMev_lin := (Mev.mulVecLin.toContinuousLinearMap).hasFDerivAt (x := v)
  have hquot := hinv.smul hMev_lin
  refine (hlin.add hquot).congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  ext i
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, dotProductBilin_apply_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [suboptLagrangianHessian_def]
  dsimp only [Mev, Mdir, σγ, D]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_dotProduct, inv_pow]
  rw [vecMulVec_mulVec_apply]
  ring

/-- Evaluation of `fderiv` of `suboptLagrangianGrad` on a perturbation vector `u`. -/
theorem fderiv_suboptLagrangianGrad_apply (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ)
    (H : Matrix np np ℝ) {ρ σz_sq : ℝ} (hcalA : (attackFilterMatrix A B C K L).IsSchurStable)
    (hρ : |ρ| < 1) (hσz : 0 < σz_sq) (v : np → ℝ) (μ : ℝ) (u : np → ℝ) :
    fderiv ℝ (fun v' : np → ℝ ↦ suboptLagrangianGrad A B C K L R P H ρ σz_sq v' μ) v u =
      suboptLagrangianHessian A B C K L R P H ρ σz_sq v μ *ᵥ u := by
  rw [(hasFDerivAt_suboptLagrangianGrad R P H hcalA hρ hσz v μ).fderiv]; rfl

/-- **Exact denominator-scaled Hessian identity at stationary points**: whenever
`suboptLagrangianGrad ... v μ = 0`, `H.IsSymm`, and `suboptDenom ... v ≠ 0`,
`D(v) • suboptLagrangianHessian ... v μ = (paperSuboptCc ... v μ)ᵀ +
2 • (Mev * v vᵀ * paperSuboptCcb ... μ) = paperSuboptHessian ... v μ +
(v ⬝ᵥ (Mev *ᵥ v)) • (paperSuboptCcb ... μ)ᵀ`. -/
theorem suboptDenom_smul_suboptLagrangianHessian_of_grad_eq_zero
    (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ) {H : Matrix np np ℝ}
    {ρ σz_sq : ℝ} {v : np → ℝ} {μ : ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hH : H.IsSymm)
    (hD : suboptDenom A B C K L ρ σz_sq v ≠ 0)
    (hgrad : suboptLagrangianGrad A B C K L R P H ρ σz_sq v μ = 0) :
    let Mev := misoWatermarkCoreMev A B C K L
    suboptDenom A B C K L ρ σz_sq v • suboptLagrangianHessian A B C K L R P H ρ σz_sq v μ =
      (paperSuboptCc A B C K L R P H ρ σz_sq v μ)ᵀ +
        (2 : ℝ) • (Mev * Matrix.vecMulVec v v * paperSuboptCcb A B C K L R P H μ) ∧
      suboptDenom A B C K L ρ σz_sq v • suboptLagrangianHessian A B C K L R P H ρ σz_sq v μ =
        paperSuboptHessian A B C K L R P H ρ σz_sq v μ +
          (v ⬝ᵥ (Mev *ᵥ v)) • (paperSuboptCcb A B C K L R P H μ)ᵀ := by
  intro Mev
  let D := suboptDenom A B C K L ρ σz_sq v
  let Ccb := paperSuboptCcb A B C K L R P H μ
  have hDD : D * D⁻¹ = 1 := mul_inv_cancel₀ hD
  have hCc_symm : (paperSuboptCc A B C K L R P H ρ σz_sq v μ)ᵀ =
      paperSuboptCc A B C K L R P H ρ σz_sq v μ :=
    isSymm_paperSuboptCc R P hcalA hH ρ σz_sq v μ
  have hCcb_symm : Ccbᵀ = Ccb := isSymm_paperSuboptCcb R P hcalA hH μ
  have hstat_vec : ∀ j : np, D⁻¹ * (Mev *ᵥ v) j = -(Ccb *ᵥ v) j := fun j ↦ by
    have hj := congrFun hgrad j
    rw [Pi.zero_apply, suboptLagrangianGrad_apply] at hj
    have hCcb_j : (Ccb *ᵥ v) j = (2 * μ) * (H *ᵥ v) j -
        (misoNormalInnovVar C R P)⁻¹ * (Mev *ᵥ v) j -
        (misoNormalInnovVar C R P)⁻¹ * ((Bᵀ * Cᵀ * C * B) *ᵥ v) j := by
      dsimp only [Ccb, Mev]
      rw [paperSuboptCcb_def]
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    change -(misoNormalInnovVar C R P)⁻¹ * ((Mev *ᵥ v) j + ((Bᵀ * Cᵀ * C * B) *ᵥ v) j) +
        D⁻¹ * (Mev *ᵥ v) j + (2 * μ) * (H *ᵥ v) j = 0 at hj
    linarith
  have hmain : D • suboptLagrangianHessian A B C K L R P H ρ σz_sq v μ =
      (paperSuboptCc A B C K L R P H ρ σz_sq v μ)ᵀ +
        (2 : ℝ) • (Mev * Matrix.vecMulVec v v * Ccb) := by
    rw [hCc_symm]
    ext i j
    have drank : (Mev * Matrix.vecMulVec v v * Ccb) i j =
        (Mev *ᵥ v) i * (Ccb *ᵥ v) j := by
      calc (Mev * Matrix.vecMulVec v v * Ccb) i j
          = ∑ l : np, (∑ k : np, Mev i k * (v k * v l)) * Ccb l j := by
              simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
        _ = ∑ l : np, ∑ k : np, (Mev i k * v k) * (Ccb j l * v l) := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.sum_mul, show Ccb l j = Ccb j l from congrFun (congrFun hCcb_symm j) l]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (Mev *ᵥ v) i * (Ccb *ᵥ v) j := by
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    have hquad_term : D * ((2 * D⁻¹ ^ 2) * ((Mev *ᵥ v) i * (Mev *ᵥ v) j)) =
        -(2 * ((Mev *ᵥ v) i * (Ccb *ᵥ v) j)) := by
      calc D * ((2 * D⁻¹ ^ 2) * ((Mev *ᵥ v) i * (Mev *ᵥ v) j))
          = 2 * (D * D⁻¹) * (Mev *ᵥ v) i * (D⁻¹ * (Mev *ᵥ v) j) := by ring
        _ = -(2 * ((Mev *ᵥ v) i * (Ccb *ᵥ v) j)) := by rw [hDD, hstat_vec j]; ring
    rw [Matrix.smul_apply, smul_eq_mul, suboptLagrangianHessian_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, drank, paperSuboptCc_apply, paperSuboptCca_apply,
      paperSuboptCcb_apply]
    change D * (-(misoNormalInnovVar C R P)⁻¹ * (Mev i j + (Bᵀ * Cᵀ * C * B) i j) +
        D⁻¹ * Mev i j - (2 * D⁻¹ ^ 2) * ((Mev *ᵥ v) i * (Mev *ᵥ v) j) + (2 * μ) * H i j) = _
    have hD_expand : D = misoAttackGainMz A B C K L ρ * σz_sq + v ⬝ᵥ (Mev *ᵥ v) := rfl
    calc D * (-(misoNormalInnovVar C R P)⁻¹ * (Mev i j + (Bᵀ * Cᵀ * C * B) i j) +
            D⁻¹ * Mev i j - (2 * D⁻¹ ^ 2) * ((Mev *ᵥ v) i * (Mev *ᵥ v) j) + (2 * μ) * H i j)
        = D * (-(misoNormalInnovVar C R P)⁻¹ * (Mev i j + (Bᵀ * Cᵀ * C * B) i j) +
            (2 * μ) * H i j) + (D * D⁻¹) * Mev i j -
          D * ((2 * D⁻¹ ^ 2) * ((Mev *ᵥ v) i * (Mev *ᵥ v) j)) := by ring
      _ = _ := by rw [hDD, hquad_term, hD_expand]; dsimp only [Mev, Ccb]; ring
  refine ⟨hmain, ?_⟩
  rw [hmain, paperSuboptCc_def, Matrix.transpose_add, Matrix.transpose_smul, paperSuboptHessian_def]
  dsimp only [Mev, Ccb]
  abel

end SuboptTheorems
end SuboptimalCusumLagrangian

/-! ### 2. Genuine-Carrier Counterexample on a Controllable, Observable `Fin 2` MISO Plant -/

section SuboptDiscrepancyCounterexample

private lemma posDef_diag_fin2 {d : Fin 2 → ℝ} (h0 : 0 < d 0) (h1 : 0 < d 1) :
    (Matrix.diagonal d).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal d)) fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  rcases hne with hx0 | hx1
  · nlinarith [mul_self_pos.mpr hx0, sq_nonneg (x 1)]
  · nlinarith [mul_self_pos.mpr hx1, sq_nonneg (x 0)]

private lemma matrix_inv_smul_one {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ}
    (hc : c ≠ 0) : (c • (1 : Matrix n n ℝ))⁻¹ = c⁻¹ • (1 : Matrix n n ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, Matrix.mul_one]

/-- **Counterexample to the sub-optimal Lagrangian gradient and Hessian display formulas**: there
exists a controllable, observable `Fin 2`-state, `Fin 2`-input, `Fin 1`-output MISO LQG plant with
`Q.PosDef`, `R.PosDef`, `W.PosDef`, `U.PosDef`, stabilizing filter and regulator DARE solutions `P`
and `S`, Schur-stable `calA`, `|ρ| < 1`, `0 < σz_sq`, and `0 < J` such that:
1. For `(v, μ) = (![0, 1], 0)`, `suboptLagrangianGrad ... v μ ≠ paperSuboptCc ... v μ *ᵥ v`;
2. At the feasible stationary point `(v_stat, μ_stat) = (![0, 1], 1 / 4224)` (`0 < μ_stat`,
   `suboptLagrangianGrad ... v_stat μ_stat = 0`, and `v_stat ⬝ᵥ (H *ᵥ v_stat) = J`),
   `paperSuboptHessian ... v_stat μ_stat` equals neither `suboptLagrangianHessian ... v_stat μ_stat`
   nor `suboptDenom ... v_stat • suboptLagrangianHessian ... v_stat μ_stat`. -/
theorem exists_appendixH_subopt_lagrangian_discrepancy_counterexample :
    ∃ (A B W U P S Q : Matrix (Fin 2) (Fin 2) ℝ)
      (C : Matrix (Fin 1) (Fin 2) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ)
      (ρ σz_sq J : ℝ) (v : Fin 2 → ℝ) (μ : ℝ) (v_stat : Fin 2 → ℝ) (μ_stat : ℝ),
      let K := kalmanFilterGain C R P
      let L := watermarkLqrGain A B U S
      let calA := attackFilterMatrix A B C K L
      let H := lqgWatermarkWeight A B L W U
      Matrix.IsControllable A B ∧ Matrix.IsObservable A C ∧
        Q.PosDef ∧ R.PosDef ∧ W.PosDef ∧ U.PosDef ∧
        IsStabilizingFilterDARE A C Q R P ∧ Matrix.IsStabilizingDARE A B W U S ∧
        calA.IsSchurStable ∧ |ρ| < 1 ∧ 0 < σz_sq ∧ 0 < J ∧ 0 < μ_stat ∧
        suboptLagrangianGrad A B C K L R P H ρ σz_sq v μ ≠
          paperSuboptCc A B C K L R P H ρ σz_sq v μ *ᵥ v ∧
        suboptLagrangianGrad A B C K L R P H ρ σz_sq v_stat μ_stat = 0 ∧
        v_stat ⬝ᵥ (H *ᵥ v_stat) = J ∧
        paperSuboptHessian A B C K L R P H ρ σz_sq v_stat μ_stat ≠
          suboptLagrangianHessian A B C K L R P H ρ σz_sq v_stat μ_stat ∧
        paperSuboptHessian A B C K L R P H ρ σz_sq v_stat μ_stat ≠
          suboptDenom A B C K L ρ σz_sq v_stat •
            suboptLagrangianHessian A B C K L R P H ρ σz_sq v_stat μ_stat := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 / 2 else 0
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3 / 4, 1]
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 7 / 8]
  let v₀ : Fin 2 → ℝ := ![0, 1]
  refine ⟨A, I₂, W, I₂, I₂, I₂, Q, C, I₁, 1 / 2, 2, 2, v₀, 0, v₀, 1 / 4224, ?_⟩
  dsimp only
  have hI₂_pos : I₂.PosDef := by
    simpa only [I₂, ← Matrix.diagonal_one] using posDef_diag_fin2 one_pos one_pos
  have hQ_pos : Q.PosDef := posDef_diag_fin2 (by norm_num) (by norm_num)
  have hW_pos : W.PosDef := posDef_diag_fin2 (by norm_num) (by norm_num)
  have hctrl : Matrix.IsControllable A I₂ :=
    Matrix.isControllable_iff_exists_posDef_controllabilityGramian.mpr
      ⟨1, by simpa [Matrix.controllabilityGramian_succ, Matrix.controllabilityGramian_zero, I₂]
        using hI₂_pos⟩
  have hobs : Matrix.IsObservable A C := by
    refine Matrix.isObservable_iff_exists_posDef_observabilityGramian.mpr ⟨2, ?_⟩
    have hgram : Matrix.observabilityGramian A C 2 = Matrix.diagonal ![1, 1 / 4] := by
      rw [Matrix.observabilityGramian_succ, Matrix.observabilityGramian_succ,
        Matrix.observabilityGramian_zero, zero_add, pow_zero, pow_one, Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, C, Matrix.diagonal_apply, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one]
    rw [hgram]; exact posDef_diag_fin2 (by norm_num) (by norm_num)
  have hSγ_mat : kalmanInnovCov C I₁ I₂ = (2 : ℝ) • I₁ := by
    rw [kalmanInnovCov_def]; ext i j; fin_cases i; fin_cases j
    norm_num [C, I₁, I₂, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two]
  have hSγ_inv : (kalmanInnovCov C I₁ I₂)⁻¹ = (2⁻¹ : ℝ) • I₁ := by
    rw [hSγ_mat]; exact matrix_inv_smul_one (by norm_num : (2 : ℝ) ≠ 0)
  have hSγ_val : misoNormalInnovVar C I₁ I₂ = 2 := by
    rw [misoNormalInnovVar_def, hSγ_mat]; simp [I₁]
  let K₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 / 2 else 0
  have hK_eq : kalmanFilterGain C I₁ I₂ = K₀ := by
    rw [kalmanFilterGain_eq_mul_inv_kalmanInnovCov, hSγ_inv]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [C, K₀, I₁, I₂, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Fin.sum_univ_two, Fin.sum_univ_one]
  have hhess : Matrix.lqrControlHessian I₂ I₂ I₂ = (2 : ℝ) • I₂ := by
    rw [Matrix.lqrControlHessian_def]; ext i j; fin_cases i <;> fin_cases j <;> simp [I₂] <;>
      norm_num
  have hhess_inv : (Matrix.lqrControlHessian I₂ I₂ I₂)⁻¹ = (2⁻¹ : ℝ) • I₂ := by
    rw [hhess]; exact matrix_inv_smul_one (by norm_num : (2 : ℝ) ≠ 0)
  let L₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -(1 / 4) else 0
  have hL_eq : watermarkLqrGain A I₂ I₂ I₂ = L₀ := by
    rw [watermarkLqrGain_def, Matrix.lqrGain_def, hhess_inv]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, L₀, I₂, Matrix.neg_apply,
      Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two]
  have hfdare : IsStabilizingFilterDARE A C Q I₁ I₂ := by
    rw [isStabilizingFilterDARE_iff]; refine ⟨hI₂_pos.posSemidef, ?_, ?_⟩
    · rw [kalmanCovarianceStep_def]
      have hAC : A * I₂ * Cᵀ = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, C, I₂, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two]
      rw [hAC, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Q, I₂, Matrix.add_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.one_apply,
        Matrix.of_apply, Fin.sum_univ_two]
    · rw [hK_eq]; refine IsNilpotent.isSchurStable ⟨2, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, C, K₀, sq, Matrix.mul_apply,
        Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one]
  have hdare : Matrix.IsStabilizingDARE A I₂ W I₂ I₂ := by
    rw [Matrix.isStabilizingDARE_iff]; refine ⟨hI₂_pos.posSemidef, ?_, ?_⟩
    · rw [Matrix.riccatiStep_def, hhess_inv]; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, W, I₂, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply,
          Matrix.of_apply, Fin.sum_univ_two]
    · rw [← add_mul_watermarkLqrGain, hL_eq]; refine IsNilpotent.isSchurStable ⟨2, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, L₀, I₂, sq, Matrix.add_apply,
        Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two]
  set K := kalmanFilterGain C I₁ I₂
  set L := watermarkLqrGain A I₂ I₂ I₂
  set calA := attackFilterMatrix A I₂ C K L
  set H := lqgWatermarkWeight A I₂ L W I₂
  have hH_eq : H = Matrix.diagonal ![2, 2] := by
    dsimp only [H, L]
    rw [lqgWatermarkWeight_watermarkLqrGain hW_pos.posSemidef hI₂_pos hdare, hhess]
    ext i j; fin_cases i <;> fin_cases j <;> simp [I₂, Matrix.diagonal]
  let calA₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 / 8 else 0
  have hcalA_eq : calA = calA₀ := by
    rw [show calA = attackFilterMatrix A I₂ C K L from rfl, attackFilterMatrix_def, hK_eq, hL_eq]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, C, K₀, L₀, calA₀, I₂,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
      Fin.sum_univ_two, Fin.sum_univ_one]
  have hcalA_schur : calA.IsSchurStable := by
    rw [hcalA_eq]; refine IsNilpotent.isSchurStable ⟨2, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [calA₀, sq, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
  have hMev_eq : misoWatermarkCoreMev A I₂ C K L = Matrix.diagonal ![0, 1 / 16] := by
    have hLe : misoStateCovEUnit calA A I₂ C L = Matrix.diagonal ![0, 1 / 16] := by
      symm; refine eq_misoStateCovEUnit_of_lyapunov hcalA_schur ?_
      rw [hcalA_eq, hL_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, C, L₀, calA₀, I₂, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.of_apply,
          Function.swap, Fin.sum_univ_two, Fin.sum_univ_one]
    rw [misoWatermarkCoreMev_def, show attackFilterMatrix A I₂ C K L = calA from rfl, hLe, hK_eq]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [C, K₀, I₂, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.one_apply,
      Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one]
  have hMdir_eq : I₂ᵀ * Cᵀ * C * I₂ = Matrix.diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [C, I₂, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.of_apply,
      Fin.sum_univ_two, Fin.sum_univ_one]
  have hMz_eq : misoAttackGainMz A I₂ C K L (1 / 2) = 1 := by
    have hinv : (1 - (1 / 2 : ℝ) • calA)⁻¹ = 1 + (1 / 2 : ℝ) • calA :=
      Matrix.inv_eq_right_inv (by
        rw [hcalA_eq]; ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [calA₀, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
            Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two])
    have hJ : (1 - (1 / 2 : ℝ) • calA)⁻¹ * K = K := by
      rw [hinv, hcalA_eq, hK_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [calA₀, K₀, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two]
    have hcalA_K : calA * K = 0 := by
      rw [hcalA_eq, hK_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [calA₀, K₀, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
    have hZ : misoStateCovZUnit calA K (1 / 2) = Matrix.diagonal ![1 / 4, 0] := by
      symm; refine eq_misoStateCovZUnit_of_lyapunov hcalA_schur ?_
      rw [hJ, hcalA_K, hcalA_eq, hK_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [calA₀, K₀, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.of_apply,
          Fin.sum_univ_two, Fin.sum_univ_one]
    rw [misoAttackGainMz_def]
    dsimp only
    rw [show attackFilterMatrix A I₂ C K L = calA from rfl,
      Matrix.mul_assoc (C * (A + I₂ * L)) _ K, hJ, hZ, hK_eq, hL_eq]
    norm_num [A, C, K₀, L₀, I₂, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two]
  have hD_val : suboptDenom A I₂ C K L (1 / 2) 2 v₀ = 33 / 16 := by
    rw [suboptDenom_def, hMz_eq, hMev_eq]
    simp [v₀, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; norm_num
  have hMev_v0 : misoWatermarkCoreMev A I₂ C K L *ᵥ v₀ = ![0, 1 / 16] := by
    rw [hMev_eq]; ext i; fin_cases i <;> simp [v₀, Matrix.mulVec_diagonal]
  have hgrad_v0 : suboptLagrangianGrad A I₂ C K L I₁ I₂ H (1 / 2) 2 v₀ 0 ≠
      paperSuboptCc A I₂ C K L I₁ I₂ H (1 / 2) 2 v₀ 0 *ᵥ v₀ := by
    rw [← suboptDenom_smul_suboptLagrangianGrad I₁ I₂ H 0 (by rw [hD_val]; norm_num)]
    intro heq
    have h1 := congrFun heq 1
    rw [Pi.smul_apply, smul_eq_mul, hD_val, suboptLagrangianGrad_apply, hSγ_val, hD_val, hMev_v0,
      hMdir_eq, hH_eq] at h1
    simp [v₀, Matrix.mulVec_diagonal] at h1
    norm_num at h1
  have hstat_grad : suboptLagrangianGrad A I₂ C K L I₁ I₂ H (1 / 2) 2 v₀ (1 / 4224) = 0 := by
    ext i
    rw [Pi.zero_apply, suboptLagrangianGrad_apply, hSγ_val, hD_val, hMev_v0, hMdir_eq, hH_eq]
    (fin_cases i <;> simp [v₀, Matrix.mulVec_diagonal]); norm_num
  have hstat_feas : v₀ ⬝ᵥ (H *ᵥ v₀) = 2 := by
    rw [hH_eq]; simp [v₀, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  have hhess_ne1 : paperSuboptHessian A I₂ C K L I₁ I₂ H (1 / 2) 2 v₀ (1 / 4224) ≠
      suboptLagrangianHessian A I₂ C K L I₁ I₂ H (1 / 2) 2 v₀ (1 / 4224) := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    rw [paperSuboptHessian_apply, suboptLagrangianHessian_apply, paperSuboptCca_apply,
      hMz_eq, hSγ_val, hD_val, hMev_v0, hMev_eq, hMdir_eq, hH_eq] at h00
    simp [v₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] at h00
    norm_num at h00
  have hhess_ne2 : paperSuboptHessian A I₂ C K L I₁ I₂ H (1 / 2) 2 v₀ (1 / 4224) ≠
      suboptDenom A I₂ C K L (1 / 2) 2 v₀ •
        suboptLagrangianHessian A I₂ C K L I₁ I₂ H (1 / 2) 2 v₀ (1 / 4224) := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    rw [Matrix.smul_apply, smul_eq_mul, paperSuboptHessian_apply, suboptLagrangianHessian_apply,
      paperSuboptCca_apply, hMz_eq, hSγ_val, hD_val, hMev_v0, hMev_eq, hMdir_eq, hH_eq] at h00
    simp [v₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] at h00
    norm_num at h00
  exact ⟨hctrl, hobs, hQ_pos, Matrix.PosDef.one, hW_pos, hI₂_pos, hfdare, hdare, hcalA_schur,
    by norm_num, by norm_num, by norm_num, by norm_num, hgrad_v0, hstat_grad, hstat_feas,
    hhess_ne1, hhess_ne2⟩

end SuboptDiscrepancyCounterexample

/-! ### 3. Primal-Dual Multiplier Update Step and Termination Soundness -/

section PrimalDualAlgorithm
variable {np : Type*} [Fintype np]

/-- Single-iteration multiplier update of the primal-dual rank-one watermark optimization
procedure, branching on constraint residual `v_temp ⬝ᵥ (H *ᵥ v_temp) - J ≠ 0` versus `= 0` and
positive semidefiniteness of the Hessian `Hs`. -/
noncomputable def primalDualMultiplierStep (H Hs : Matrix np np ℝ) (J s_k K_μk : ℝ)
    (v_temp : np → ℝ) (μ : ℝ) : ℝ :=
  @ite ℝ (v_temp ⬝ᵥ (H *ᵥ v_temp) - J ≠ 0) (Classical.propDecidable _)
    (μ + s_k * (v_temp ⬝ᵥ (H *ᵥ v_temp) - J))
    (@ite ℝ Hs.PosSemidef (Classical.propDecidable _) μ
      (μ + K_μk * (-(v_temp ⬝ᵥ (H *ᵥ v_temp) - J))))

/-- Definitional unfolding of `primalDualMultiplierStep`. -/
theorem primalDualMultiplierStep_def (H Hs : Matrix np np ℝ) (J s_k K_μk : ℝ)
    (v_temp : np → ℝ) (μ : ℝ) :
    primalDualMultiplierStep H Hs J s_k K_μk v_temp μ =
      @ite ℝ (v_temp ⬝ᵥ (H *ᵥ v_temp) - J ≠ 0) (Classical.propDecidable _)
        (μ + s_k * (v_temp ⬝ᵥ (H *ᵥ v_temp) - J))
        (@ite ℝ Hs.PosSemidef (Classical.propDecidable _) μ
          (μ + K_μk * (-(v_temp ⬝ᵥ (H *ᵥ v_temp) - J)))) := by rfl

@[simp, grind =] lemma primalDualMultiplierStep_of_ne_zero {H : Matrix np np ℝ}
    (Hs : Matrix np np ℝ) {J : ℝ} (s_k K_μk : ℝ) {v_temp : np → ℝ} (μ : ℝ)
    (hne : v_temp ⬝ᵥ (H *ᵥ v_temp) - J ≠ 0) :
    primalDualMultiplierStep H Hs J s_k K_μk v_temp μ =
      μ + s_k * (v_temp ⬝ᵥ (H *ᵥ v_temp) - J) := by
  classical
  rw [primalDualMultiplierStep_def]
  split_ifs; rfl

/-- Whenever the dual residual `v_temp ⬝ᵥ (H *ᵥ v_temp) - J` vanishes, both branches of the inner
Hessian check leave `μ` unchanged (`-0 = 0`). -/
@[simp, grind =] theorem primalDualMultiplierStep_of_eq_zero {H : Matrix np np ℝ}
    (Hs : Matrix np np ℝ) {J : ℝ} (s_k K_μk : ℝ) {v_temp : np → ℝ} (μ : ℝ)
    (heq : v_temp ⬝ᵥ (H *ᵥ v_temp) - J = 0) :
    primalDualMultiplierStep H Hs J s_k K_μk v_temp μ = μ := by
  classical
  rw [primalDualMultiplierStep_def]
  split_ifs <;> simp [heq]

/-- Bounded-iteration primal-dual loop executing `rem` remaining iterations from index `k` and
multiplier `μ`, returning `some (v_star, μ_star)` upon reaching the `break` branch
(`v_temp ⬝ᵥ (H *ᵥ v_temp) - J = 0` and `(hess v_temp μ).PosSemidef`). -/
noncomputable def primalDualRun (H : Matrix np np ℝ) (J : ℝ)
    (cand : ℕ → ℝ → np → ℝ) (hess : (np → ℝ) → ℝ → Matrix np np ℝ)
    (s K_μ : ℕ → ℝ) : ℕ → ℕ → ℝ → Option ((np → ℝ) × ℝ)
  | 0, _, _ => none
  | rem + 1, k, μ =>
      let v_temp := cand k μ
      let Hs := hess v_temp μ
      @ite _ (v_temp ⬝ᵥ (H *ᵥ v_temp) - J ≠ 0) (Classical.propDecidable _)
        (primalDualRun H J cand hess s K_μ rem (k + 1)
          (primalDualMultiplierStep H Hs J (s k) (K_μ k) v_temp μ))
        (@ite _ Hs.PosSemidef (Classical.propDecidable _) (some (v_temp, μ))
          (primalDualRun H J cand hess s K_μ rem (k + 1)
            (primalDualMultiplierStep H Hs J (s k) (K_μ k) v_temp μ)))

/-- Zero remaining iterations of `primalDualRun` returns `none`. -/
@[simp, grind =] lemma primalDualRun_zero (H : Matrix np np ℝ) (J : ℝ)
    (cand : ℕ → ℝ → np → ℝ) (hess : (np → ℝ) → ℝ → Matrix np np ℝ)
    (s K_μ : ℕ → ℝ) (k : ℕ) (μ : ℝ) :
    primalDualRun H J cand hess s K_μ 0 k μ = none := by rfl

/-- One-step unrolling of `primalDualRun`. -/
theorem primalDualRun_succ (H : Matrix np np ℝ) (J : ℝ)
    (cand : ℕ → ℝ → np → ℝ) (hess : (np → ℝ) → ℝ → Matrix np np ℝ)
    (s K_μ : ℕ → ℝ) (rem k : ℕ) (μ : ℝ) :
    primalDualRun H J cand hess s K_μ (rem + 1) k μ =
      let v_temp := cand k μ
      let Hs := hess v_temp μ
      @ite _ (v_temp ⬝ᵥ (H *ᵥ v_temp) - J ≠ 0) (Classical.propDecidable _)
        (primalDualRun H J cand hess s K_μ rem (k + 1)
          (primalDualMultiplierStep H Hs J (s k) (K_μ k) v_temp μ))
        (@ite _ Hs.PosSemidef (Classical.propDecidable _) (some (v_temp, μ))
          (primalDualRun H J cand hess s K_μ rem (k + 1)
            (primalDualMultiplierStep H Hs J (s k) (K_μ k) v_temp μ))) := by rfl

/-- **Break-branch invariant of `primalDualRun`**: whenever `primalDualRun` returns
`some (v_star, μ_star)`, there exists an iteration `j` (`k ≤ j < k + rem`) such that
`v_star = cand j μ_star`, `v_star ⬝ᵥ (H *ᵥ v_star) - J = 0`, and
`(hess v_star μ_star).PosSemidef`. -/
theorem primalDualRun_eq_some_imp {H : Matrix np np ℝ} {J : ℝ}
    {cand : ℕ → ℝ → np → ℝ} {hess : (np → ℝ) → ℝ → Matrix np np ℝ}
    {s K_μ : ℕ → ℝ} :
    ∀ {rem k : ℕ} {μ : ℝ} {v_star : np → ℝ} {μ_star : ℝ},
      primalDualRun H J cand hess s K_μ rem k μ = some (v_star, μ_star) →
        ∃ j : ℕ, k ≤ j ∧ j < k + rem ∧ v_star = cand j μ_star ∧
          v_star ⬝ᵥ (H *ᵥ v_star) - J = 0 ∧ (hess v_star μ_star).PosSemidef
  | 0, _, _, _, _, h => by simp at h
  | rem + 1, k, μ, v_star, μ_star, h => by
      classical
      rw [primalDualRun_succ] at h
      dsimp only at h
      split_ifs at h with hne hpsd
      · obtain ⟨j, hkj, hjlt, hcand, hfeas, hpsdj⟩ := primalDualRun_eq_some_imp h
        exact ⟨j, by omega, by omega, hcand, hfeas, hpsdj⟩
      · injection h with hpair
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact ⟨k, le_rfl, by omega, rfl, not_not.mp hne, hpsd⟩
      · obtain ⟨j, hkj, hjlt, hcand, hfeas, hpsdj⟩ := primalDualRun_eq_some_imp h
        exact ⟨j, by omega, by omega, hcand, hfeas, hpsdj⟩

section AlgorithmSoundness
variable {nx : Type*} [Fintype nx] [DecidableEq nx]

/-- **Termination soundness and global optimality of the primal-dual loop for the optimal MISO
CUSUM test**: when `primalDualRun` terminates on the `break` branch with primal stationary
candidates (`optLagrangianMatrix Hkld H μ *ᵥ cand j μ = 0`), `(v_star, μ_star)` yields a positive
semidefinite rank-one covariance `Se = v_star v_starᵀ` achieving exact LQG budget
`deltaLQG A B L W U Se = J`, vanishing primal-dual Lagrangian derivatives, positive semidefinite
Hessian, and (when `0 ≤ μ_star` and `0 < misoNormalInnovVar C R P`) global optimality over all
rank-one watermarks satisfying `deltaLQG ≤ J`. -/
theorem primalDualRun_opt_sound
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ}
    {P W : Matrix nx nx ℝ} {U : Matrix np np ℝ} {ρ σz_sq J : ℝ}
    {cand : ℕ → ℝ → np → ℝ} {s K_μ : ℕ → ℝ} {rem k : ℕ} {μ : ℝ}
    {v_star : np → ℝ} {μ_star : ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable)
    (hABL : (A + B * L).IsSchurStable) (hW : W.IsSymm) (hU : U.IsSymm)
    (hrun : primalDualRun (lqgWatermarkWeight A B L W U) J cand
      (fun _ μ' ↦ optLagrangianMatrix (misoWatermarkGainMe A B C K L)
        (lqgWatermarkWeight A B L W U) μ') s K_μ rem k μ = some (v_star, μ_star))
    (hcand_stat : ∀ j μ', optLagrangianMatrix (misoWatermarkGainMe A B C K L)
      (lqgWatermarkWeight A B L W U) μ' *ᵥ cand j μ' = 0) :
    let Hkld := misoWatermarkGainMe A B C K L
    let H := lqgWatermarkWeight A B L W U
    let Se := Matrix.vecMulVec v_star v_star
    Se.PosSemidef ∧ deltaLQG A B L W U Se = J ∧
      HasFDerivAt (fun v' ↦ optWatermarkLagrangian Hkld H J v' μ_star)
        (0 : (np → ℝ) →L[ℝ] ℝ) v_star ∧
      HasDerivAt (fun μ' ↦ optWatermarkLagrangian Hkld H J v_star μ') 0 μ_star ∧
      (optLagrangianMatrix Hkld H μ_star).PosSemidef ∧
      (0 ≤ μ_star → 0 < misoNormalInnovVar C R P →
        ∀ v : np → ℝ, deltaLQG A B L W U (Matrix.vecMulVec v v) ≤ J →
          misoOptKld A B C K L R P ρ σz_sq (Matrix.vecMulVec v v) ≤
            misoOptKld A B C K L R P ρ σz_sq Se) := by
  intro Hkld H Se
  obtain ⟨j, _, _, rfl, hfeas, hpsd⟩ := primalDualRun_eq_some_imp hrun
  have hgrad : optLagrangianMatrix Hkld H μ_star *ᵥ cand j μ_star = 0 := hcand_stat j μ_star
  have hHkld_symm : Hkld.IsSymm := isSymm_misoWatermarkGainMe hcalA
  have hH_symm : H.IsSymm := isSymm_lqgWatermarkWeight hABL hW hU
  have hfderiv0 : HasFDerivAt (fun v' ↦ optWatermarkLagrangian Hkld H J v' μ_star)
      (0 : (np → ℝ) →L[ℝ] ℝ) (cand j μ_star) := by
    refine (hasFDerivAt_optWatermarkLagrangian hHkld_symm hH_symm J (cand j μ_star) μ_star)
      |>.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    simp [hgrad]
  have hderiv_mu : HasDerivAt (fun μ' ↦ optWatermarkLagrangian Hkld H J (cand j μ_star) μ') 0
      μ_star :=
    hfeas ▸ hasDerivAt_optWatermarkLagrangian_mu Hkld H J (cand j μ_star) μ_star
  refine ⟨posSemidef_vecMulVec _, by rw [deltaLQG_vecMulVec]; exact sub_eq_zero.mp hfeas,
    hfderiv0, hderiv_mu, hpsd, fun hμ hSγ v hv ↦ ?_⟩
  exact (misoOptKld_vecMulVec_global_max_of_kkt hSγ hgrad hfeas hpsd hμ).2 v hv

/-- **Termination soundness of the primal-dual loop for the sub-optimal MISO CUSUM test**: when
`primalDualRun` (equipped with the exact Hessian `suboptLagrangianHessian`) terminates on the
`break` branch with primal stationary candidates (`suboptLagrangianGrad ... = 0`),
`(v_star, μ_star)` yields a positive semidefinite rank-one covariance `Se = v_star v_starᵀ`
achieving exact LQG budget `deltaLQG A B L W U Se = J`, vanishing exact primal-dual Lagrangian
derivatives (and `paperSuboptCc ... *ᵥ v_star = 0`), and positive semidefinite second-order Fréchet
Hessian. -/
theorem primalDualRun_subopt_sound
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ}
    {P W : Matrix nx nx ℝ} {U : Matrix np np ℝ} {ρ σz_sq J : ℝ}
    {cand : ℕ → ℝ → np → ℝ} {s K_μ : ℕ → ℝ} {rem k : ℕ} {μ : ℝ}
    {v_star : np → ℝ} {μ_star : ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable)
    (hABL : (A + B * L).IsSchurStable) (hW : W.IsSymm) (hU : U.IsSymm)
    (hρ : |ρ| < 1) (hσz : 0 < σz_sq) (hSγ : 0 < misoNormalInnovVar C R P)
    (hrun : primalDualRun (lqgWatermarkWeight A B L W U) J cand
      (suboptLagrangianHessian A B C K L R P (lqgWatermarkWeight A B L W U) ρ σz_sq)
      s K_μ rem k μ = some (v_star, μ_star))
    (hcand_stat : ∀ j μ', suboptLagrangianGrad A B C K L R P (lqgWatermarkWeight A B L W U)
      ρ σz_sq (cand j μ') μ' = 0) :
    let H := lqgWatermarkWeight A B L W U
    let Se := Matrix.vecMulVec v_star v_star
    Se.PosSemidef ∧ deltaLQG A B L W U Se = J ∧
      suboptLagrangianGrad A B C K L R P H ρ σz_sq v_star μ_star = 0 ∧
      paperSuboptCc A B C K L R P H ρ σz_sq v_star μ_star *ᵥ v_star = 0 ∧
      HasFDerivAt (fun v' ↦ suboptWatermarkLagrangian A B C K L R P H ρ σz_sq J v' μ_star)
        (0 : (np → ℝ) →L[ℝ] ℝ) v_star ∧
      HasDerivAt (fun μ' ↦ suboptWatermarkLagrangian A B C K L R P H ρ σz_sq J v_star μ')
        0 μ_star ∧
      (suboptLagrangianHessian A B C K L R P H ρ σz_sq v_star μ_star).PosSemidef := by
  intro H Se
  obtain ⟨j, _, _, rfl, hfeas, hpsd⟩ := primalDualRun_eq_some_imp hrun
  have hgrad : suboptLagrangianGrad A B C K L R P H ρ σz_sq (cand j μ_star) μ_star = 0 :=
    hcand_stat j μ_star
  have hCc : paperSuboptCc A B C K L R P H ρ σz_sq (cand j μ_star) μ_star *ᵥ cand j μ_star = 0 :=
    (suboptLagrangianGrad_eq_zero_iff R P H hcalA hρ hσz (cand j μ_star) μ_star).mp hgrad
  have hH_symm : H.IsSymm := isSymm_lqgWatermarkWeight hABL hW hU
  have hfderiv0 : HasFDerivAt
      (fun v' ↦ suboptWatermarkLagrangian A B C K L R P H ρ σz_sq J v' μ_star)
      (0 : (np → ℝ) →L[ℝ] ℝ) (cand j μ_star) := by
    refine (hasFDerivAt_suboptWatermarkLagrangian J hcalA hρ hσz hSγ hH_symm
      (cand j μ_star) μ_star).congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    simp [hgrad]
  have hderiv_mu : HasDerivAt
      (fun μ' ↦ suboptWatermarkLagrangian A B C K L R P H ρ σz_sq J (cand j μ_star) μ') 0
      μ_star :=
    hfeas ▸ hasDerivAt_suboptWatermarkLagrangian_mu A B C K L R P H ρ σz_sq J
      (cand j μ_star) μ_star
  exact ⟨posSemidef_vecMulVec _, by rw [deltaLQG_vecMulVec]; exact sub_eq_zero.mp hfeas,
    hgrad, hCc, hfderiv0, hderiv_mu, hpsd⟩

end AlgorithmSoundness
end PrimalDualAlgorithm

end Papers.arxiv_2101_01466

end
