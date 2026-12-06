module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Keil, Mario Ohlberger, "Model Reduction
   for Large Scale Systems", arXiv:2105.01433, https://arxiv.org/abs/2105.01433. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01433.TrustRegionRB
public import Papers.arxiv_2105_01433.RobinHeatModel
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Quadratic $L^2$-Misfit Elliptic Model Problem and Intended-Domain Instantiation

Formalizes Section 3.1 (`paper.tex:362–406`) of Keil and Ohlberger (`arXiv:2105.01433v1`)
together with concrete non-degenerate intended-domain instantiations of the PG-RB, TR-RB, and
Sobolev Robin heat PDE frameworks:

1. **Weighted $L^2$-misfit and Tikhonov quadratic objective**: `quadMisfitObjective`, its sharp
   decomposition into $\Theta(\mu) + j_\mu(u) + k_\mu(u, u)$
   (`quadMisfitObjective_eq_quadraticObjective`), strict positivity $\mathcal{J}(v, \mu) \ge 1 > 0$
   (`quadMisfitObjective_ge_one`), continuous linear/bilinear functional realizations on
   `MeasureTheory.Lp ℝ 2 ν` and continuously embedded Hilbert spaces (`quadMisfitLinear`,
   `quadMisfitBilinear`, `norm_quadMisfitBilinear_apply_le`), and the counterexamples
   (`quadMisfitParamTerm_paper_ne`, `quadMisfitParamTerm_paper_direct_ne`) refuting the stray
   $\sigma_d / 2$ factor and omitted `+ 1` in `paper.tex:371`.
2. **Concrete non-degenerate intended-domain instantiations**:
   - `modelElliptic_pg_witness`: two-parameter elliptic system on `V = EuclideanSpace ℝ (Fin 2)`
     over $\mathcal{P} = [1, 3]^2$ with distinct 1-dimensional Petrov–Galerkin spaces
     $V_r^{\mathrm{pr}} \neq V_r^{\mathrm{du}}$, nonzero primal and adjoint states $u_r \neq 0$,
     $p_r \neq 0$, conforming residual orthogonality (`primalResidual_pg_dual_eq_zero`), and
     Proposition 2.1 `(i)`–`(iii)` bounds.
   - `modelElliptic_tr_convergence_witness`: end-to-end instantiation of Theorem 2.2
     (`pg_tr_rb_convergence_boxParamSet`) on $\mathcal{P} = [1, 3]^2$, exercising exact PG-RB
     Riesz gradient identity (`pg_rieszGrad_exact_of_mem_subspace`).
   - `blueprintRect_robinHeatVar_misfit_witness`: joint infinite-dimensional instantiation coupling
     the variable-coefficient Sobolev $H^1(\Omega_{\mathrm{rect}})$ Robin heat formulation
     (`RobinHeatModel`) with the $L^2(D)$-misfit quadratic objective (`quadMisfitObjective`,
     `quadMisfitLinear`, `quadMisfitBilinear`) via `TauCeti.W1p.valueL` and outside temperature
     $u_{\mathrm{out}} = 5$.

## Main declarations

- `Papers.arxiv_2105_01433.quadMisfitParamTerm`,
  `Papers.arxiv_2105_01433.quadMisfitParamTermPaper`,
  `Papers.arxiv_2105_01433.quadMisfitParamTerm_paper_ne`,
  `Papers.arxiv_2105_01433.quadMisfitParamTerm_paper_direct_ne`,
  `Papers.arxiv_2105_01433.quadMisfitLinear`,
  `Papers.arxiv_2105_01433.quadMisfitBilinear`,
  `Papers.arxiv_2105_01433.norm_quadMisfitBilinear_apply_le`,
  `Papers.arxiv_2105_01433.quadMisfitObjective`,
  `Papers.arxiv_2105_01433.quadMisfitObjective_eq_quadraticObjective`,
  `Papers.arxiv_2105_01433.quadMisfitObjective_ge_one`.
- `Papers.arxiv_2105_01433.modelEllipticBilinear`,
  `Papers.arxiv_2105_01433.modelElliptic_isCoercive`,
  `Papers.arxiv_2105_01433.modelElliptic_pg_witness`,
  `Papers.arxiv_2105_01433.modelElliptic_tr_convergence_witness`,
  `Papers.arxiv_2105_01433.blueprintRect_robinHeatVar_misfit_witness`.

## Source correspondence

- `paper.tex` (`arXiv:2105.01433v1`), Section 3.1 (`paper.tex:362–406`):
  - Weighted $L^2$-misfit and Tikhonov objective functional (`paper.tex:367–373`):
    `quadMisfitObjective`, `quadMisfitObjective_eq_quadraticObjective`,
    `quadMisfitObjective_ge_one`, `quadMisfitLinear`, `quadMisfitBilinear`,
    `norm_quadMisfitBilinear_apply_le`.
  - Parameterized elliptic PDE weak formulation (`Eq. (14)`) and non-degenerate PG-RB,
    TR-RB, and Sobolev $H^1(\Omega_{\mathrm{rect}})$ witnesses: `modelEllipticBilinear`,
    `modelElliptic_isCoercive`, `modelElliptic_pg_witness`,
    `modelElliptic_tr_convergence_witness`, `blueprintRect_robinHeatVar_misfit_witness`.

## Formalization notes

- **Minor repairable algebraic typo at `paper.tex:371`**: In the decomposition of
  $\mathcal{J}(v, \mu)$ (`paper.tex:367`) into $\Theta(\mu) + j_\mu(v) + k_\mu(v, v)$,
  `paper.tex:371` writes an extraneous factor $\frac{\sigma_d}{2}$ in front of
  $\sum_{i=1}^M \sigma_i (\mu_i - \mu^{\mathrm{d}}_i)^2$ instead of $\frac{1}{2}$ (and omits
  the constant `+ 1` from `paper.tex:367`). Formalized via `quadMisfitParamTermPaper`, refuted
  by `quadMisfitParamTerm_paper_ne` and `quadMisfitParamTerm_paper_direct_ne`, and repaired in
  `quadMisfitParamTerm` and `quadMisfitObjective_eq_quadraticObjective`. See
  `README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2105_01433

/-! ### 1. Weighted $L^2$-Misfit and Tikhonov Quadratic Objective Functional -/

section L2MisfitModel

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- Sharp repaired parameter-only term of the weighted $L^2$-misfit + Tikhonov objective
(`paper.tex:367–372`):
$\Theta(\mu) = \frac{1}{2} \sum_{i=1}^P \sigma_i (\mu_i - \mu^{\mathrm{d}}_i)^2 +
\frac{\sigma_d}{2} \int_D (u^{\mathrm{d}})^2 \, d\nu + 1$. -/
noncomputable def quadMisfitParamTerm {P : ℕ} (σd : ℝ) (σ : Fin P → ℝ)
    (μd μ : EuclideanSpace ℝ (Fin P)) (D : Set Ω) (ud : Lp ℝ 2 ν) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin P, σ i * (μ i - μd i) ^ 2 +
    (σd / 2) * ∫ x in D, (ud x) ^ 2 ∂ν + 1

/-- Definitional unfolding of `quadMisfitParamTerm`. -/
lemma quadMisfitParamTerm_def {P : ℕ} (σd : ℝ) (σ : Fin P → ℝ)
    (μd μ : EuclideanSpace ℝ (Fin P)) (D : Set Ω) (ud : Lp ℝ 2 ν) :
    quadMisfitParamTerm σd σ μd μ D ud =
      (1 / 2 : ℝ) * ∑ i : Fin P, σ i * (μ i - μd i) ^ 2 +
        (σd / 2) * ∫ x in D, (ud x) ^ 2 ∂ν + 1 := by rfl

/-- Unrepaired parameter-only term printed in `paper.tex:371` with the extraneous factor
$\frac{\sigma_d}{2}$ on the Tikhonov sum (and omitting `+ 1`):
$\Theta_{\mathrm{paper}}(\mu) = \frac{\sigma_d}{2} \sum_{i=1}^P \sigma_i
(\mu_i - \mu^{\mathrm{d}}_i)^2 + \frac{\sigma_d}{2} \int_D (u^{\mathrm{d}})^2 \, d\nu$. -/
noncomputable def quadMisfitParamTermPaper {P : ℕ} (σd : ℝ) (σ : Fin P → ℝ)
    (μd μ : EuclideanSpace ℝ (Fin P)) (D : Set Ω) (ud : Lp ℝ 2 ν) : ℝ :=
  (σd / 2) * ∑ i : Fin P, σ i * (μ i - μd i) ^ 2 +
    (σd / 2) * ∫ x in D, (ud x) ^ 2 ∂ν

/-- Definitional unfolding of `quadMisfitParamTermPaper`. -/
lemma quadMisfitParamTermPaper_def {P : ℕ} (σd : ℝ) (σ : Fin P → ℝ)
    (μd μ : EuclideanSpace ℝ (Fin P)) (D : Set Ω) (ud : Lp ℝ 2 ν) :
    quadMisfitParamTermPaper σd σ μd μ D ud =
      (σd / 2) * ∑ i : Fin P, σ i * (μ i - μd i) ^ 2 +
        (σd / 2) * ∫ x in D, (ud x) ^ 2 ∂ν := by rfl

/-- Helper integral bound `|∫ x in D, f x * g x ∂ν| ≤ ‖f‖ * ‖g‖` on `Lp ℝ 2 ν`. -/
private lemma abs_setIntegral_mul_le_norm {D : Set Ω} (f g : Lp ℝ 2 ν) :
    |∫ x in D, f x * g x ∂ν| ≤ ‖f‖ * ‖g‖ := by
  have hfg : Integrable (fun x ↦ f x * g x) ν :=
    (Lp.memLp f).integrable_mul (Lp.memLp g)
  let af : Lp ℝ 2 ν := MemLp.toLp (fun x ↦ ‖f x‖) (Lp.memLp f).norm
  let ag : Lp ℝ 2 ν := MemLp.toLp (fun x ↦ ‖g x‖) (Lp.memLp g).norm
  have haf_norm : ‖af‖ = ‖f‖ := by
    dsimp only [af]
    rw [Lp.norm_toLp _ (Lp.memLp f).norm, eLpNorm_norm _ (Lp.aestronglyMeasurable f), ← Lp.norm_def]
  have hag_norm : ‖ag‖ = ‖g‖ := by
    dsimp only [ag]
    rw [Lp.norm_toLp _ (Lp.memLp g).norm, eLpNorm_norm _ (Lp.aestronglyMeasurable g), ← Lp.norm_def]
  have hae : (fun x ↦ ‖f x‖ * ‖g x‖) =ᵐ[ν] fun x ↦ af x * ag x := by
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with x hfx hgx
    rw [hfx, hgx]
  calc |∫ x in D, f x * g x ∂ν|
      ≤ ∫ x in D, |f x * g x| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ x, |f x * g x| ∂ν :=
        setIntegral_le_integral hfg.norm (Eventually.of_forall fun _ ↦ abs_nonneg _)
    _ = ∫ x, ‖f x‖ * ‖g x‖ ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ = ∫ x, af x * ag x ∂ν := integral_congr_ae hae
    _ = ⟪af, ag⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
    _ ≤ ‖af‖ * ‖ag‖ := real_inner_le_norm af ag
    _ = ‖f‖ * ‖g‖ := by rw [haf_norm, hag_norm]

/-- Continuous linear objective functional $j(u) = -\sigma_d \int_D u^{\mathrm{d}} u \, d\nu$
on $L^2(\Omega, \nu)$ pulled back along a continuous embedding `ι : V →L[ℝ] Lp ℝ 2 ν`. -/
noncomputable def quadMisfitLinear {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ι : V →L[ℝ] Lp ℝ 2 ν) (σd : ℝ) (D : Set Ω) (ud : Lp ℝ 2 ν) : V →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ -σd * ∫ x in D, ud x * (ι u) x ∂ν
      map_add' := fun u₁ u₂ ↦ by
        have h1 : IntegrableOn (fun x ↦ ud x * (ι u₁) x) D ν :=
          ((Lp.memLp ud).integrable_mul (Lp.memLp (ι u₁))).integrableOn
        have h2 : IntegrableOn (fun x ↦ ud x * (ι u₂) x) D ν :=
          ((Lp.memLp ud).integrable_mul (Lp.memLp (ι u₂))).integrableOn
        have hae : (fun x ↦ ud x * (ι (u₁ + u₂)) x) =ᶠ[ae (ν.restrict D)]
            fun x ↦ ud x * (ι u₁) x + ud x * (ι u₂) x := by
          rw [map_add]
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (ι u₁) (ι u₂))] with x hx
          rw [hx, Pi.add_apply, mul_add]
        rw [integral_congr_ae hae, integral_add h1 h2]
        ring
      map_smul' := fun c u ↦ by
        have hae : (fun x ↦ ud x * (ι (c • u)) x) =ᶠ[ae (ν.restrict D)]
            fun x ↦ c * (ud x * (ι u) x) := by
          rw [map_smul]
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (ι u))] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul]
          ring
        rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul]
        ring }
    (|σd| * ‖ud‖ * ‖ι‖)
    fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, abs_mul, abs_neg]
      calc |σd| * |∫ x in D, ud x * (ι u) x ∂ν|
          ≤ |σd| * (‖ud‖ * ‖ι u‖) :=
              mul_le_mul_of_nonneg_left (abs_setIntegral_mul_le_norm ud (ι u)) (abs_nonneg _)
        _ ≤ |σd| * (‖ud‖ * (‖ι‖ * ‖u‖)) := by
              gcongr
              exact ι.le_opNorm u
        _ = |σd| * ‖ud‖ * ‖ι‖ * ‖u‖ := by ring

/-- Evaluation of `quadMisfitLinear`. -/
@[simp]
lemma quadMisfitLinear_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ι : V →L[ℝ] Lp ℝ 2 ν) (σd : ℝ) (D : Set Ω) (ud : Lp ℝ 2 ν) (u : V) :
    quadMisfitLinear ι σd D ud u = -σd * ∫ x in D, ud x * (ι u) x ∂ν := by rfl

/-- Continuous symmetric bilinear objective form
$k(u, w) = \frac{\sigma_d}{2} \int_D u w \, d\nu$ pulled back along `ι : V →L[ℝ] Lp ℝ 2 ν`. -/
noncomputable def quadMisfitBilinear {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ι : V →L[ℝ] Lp ℝ 2 ν) (σd : ℝ) (D : Set Ω) : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun w ↦ (σd / 2) * ∫ x in D, (ι u) x * (ι w) x ∂ν
          map_add' := fun w₁ w₂ ↦ by
            have h1 : IntegrableOn (fun x ↦ (ι u) x * (ι w₁) x) D ν :=
              ((Lp.memLp (ι u)).integrable_mul (Lp.memLp (ι w₁))).integrableOn
            have h2 : IntegrableOn (fun x ↦ (ι u) x * (ι w₂) x) D ν :=
              ((Lp.memLp (ι u)).integrable_mul (Lp.memLp (ι w₂))).integrableOn
            have hae : (fun x ↦ (ι u) x * (ι (w₁ + w₂)) x) =ᶠ[ae (ν.restrict D)]
                fun x ↦ (ι u) x * (ι w₁) x + (ι u) x * (ι w₂) x := by
              rw [map_add]
              filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (ι w₁) (ι w₂))] with x hx
              rw [hx, Pi.add_apply, mul_add]
            rw [integral_congr_ae hae, integral_add h1 h2]
            ring
          map_smul' := fun c w ↦ by
            have hae : (fun x ↦ (ι u) x * (ι (c • w)) x) =ᶠ[ae (ν.restrict D)]
                fun x ↦ c * ((ι u) x * (ι w) x) := by
              rw [map_smul]
              filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (ι w))] with x hx
              rw [hx, Pi.smul_apply, smul_eq_mul]
              ring
            rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul]
            ring }
      map_add' := fun u₁ u₂ ↦ by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        have h1 : IntegrableOn (fun x ↦ (ι u₁) x * (ι w) x) D ν :=
          ((Lp.memLp (ι u₁)).integrable_mul (Lp.memLp (ι w))).integrableOn
        have h2 : IntegrableOn (fun x ↦ (ι u₂) x * (ι w) x) D ν :=
          ((Lp.memLp (ι u₂)).integrable_mul (Lp.memLp (ι w))).integrableOn
        have hae : (fun x ↦ (ι (u₁ + u₂)) x * (ι w) x) =ᶠ[ae (ν.restrict D)]
            fun x ↦ (ι u₁) x * (ι w) x + (ι u₂) x * (ι w) x := by
          rw [map_add]
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (ι u₁) (ι u₂))] with x hx
          rw [hx, Pi.add_apply, add_mul]
        rw [integral_congr_ae hae, integral_add h1 h2]
        ring
      map_smul' := fun c u ↦ by
        ext w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul]
        have hae : (fun x ↦ (ι (c • u)) x * (ι w) x) =ᶠ[ae (ν.restrict D)]
            fun x ↦ c * ((ι u) x * (ι w) x) := by
          rw [map_smul]
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (ι u))] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul]
          ring
        rw [integral_congr_ae hae, integral_const_mul]
        ring }
    (|σd / 2| * ‖ι‖ * ‖ι‖)
    fun u w ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, abs_mul]
      calc |σd / 2| * |∫ x in D, (ι u) x * (ι w) x ∂ν|
          ≤ |σd / 2| * (‖ι u‖ * ‖ι w‖) :=
              mul_le_mul_of_nonneg_left (abs_setIntegral_mul_le_norm (ι u) (ι w)) (abs_nonneg _)
        _ ≤ |σd / 2| * ((‖ι‖ * ‖u‖) * (‖ι‖ * ‖w‖)) := by
              gcongr
              · exact ι.le_opNorm u
              · exact ι.le_opNorm w
        _ = |σd / 2| * ‖ι‖ * ‖ι‖ * ‖u‖ * ‖w‖ := by ring

/-- Evaluation of `quadMisfitBilinear`. -/
@[simp]
lemma quadMisfitBilinear_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ι : V →L[ℝ] Lp ℝ 2 ν) (σd : ℝ) (D : Set Ω) (u w : V) :
    quadMisfitBilinear ι σd D u w = (σd / 2) * ∫ x in D, (ι u) x * (ι w) x ∂ν := by rfl

/-- Continuity bound `|quadMisfitBilinear ι σd D u w| ≤ (|σd / 2| * ‖ι‖ ^ 2) * ‖u‖ * ‖w‖`
giving an explicit continuity constant $\gamma_k = \frac{|\sigma_d|}{2} \|\iota\|^2$ for
Proposition 2.1 (`norm_dual_sub_pg_le` and `abs_fomObjective_sub_pgObjective_le`). -/
theorem norm_quadMisfitBilinear_apply_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ι : V →L[ℝ] Lp ℝ 2 ν) (σd : ℝ) (D : Set Ω) (u w : V) :
    |quadMisfitBilinear ι σd D u w| ≤ (|σd / 2| * ‖ι‖ ^ 2) * ‖u‖ * ‖w‖ := by
  rw [quadMisfitBilinear_apply, abs_mul]
  calc |σd / 2| * |∫ x in D, (ι u) x * (ι w) x ∂ν|
      ≤ |σd / 2| * (‖ι u‖ * ‖ι w‖) :=
          mul_le_mul_of_nonneg_left (abs_setIntegral_mul_le_norm (ι u) (ι w)) (abs_nonneg _)
    _ ≤ |σd / 2| * ((‖ι‖ * ‖u‖) * (‖ι‖ * ‖w‖)) := by
          gcongr
          · exact ι.le_opNorm u
          · exact ι.le_opNorm w
    _ = (|σd / 2| * ‖ι‖ ^ 2) * ‖u‖ * ‖w‖ := by ring

/-- Symmetry of `quadMisfitBilinear`. -/
theorem quadMisfitBilinear_symm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ι : V →L[ℝ] Lp ℝ 2 ν) (σd : ℝ) (D : Set Ω) (u w : V) :
    quadMisfitBilinear ι σd D u w = quadMisfitBilinear ι σd D w u := by
  simp only [quadMisfitBilinear_apply]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)

/-- Direct weighted $L^2$-misfit and Tikhonov functional
$\mathcal{J}(v, \mu) = \frac{\sigma_d}{2} \int_D (v - u^{\mathrm{d}})^2 \, d\nu +
\frac{1}{2} \sum_{i=1}^P \sigma_i (\mu_i - \mu^{\mathrm{d}}_i)^2 + 1$
(`paper.tex:367`). -/
noncomputable def quadMisfitObjective {P : ℕ} (σd : ℝ) (σ : Fin P → ℝ)
    (μd μ : EuclideanSpace ℝ (Fin P)) (D : Set Ω) (ud v : Lp ℝ 2 ν) : ℝ :=
  (σd / 2) * ∫ x in D, (v x - ud x) ^ 2 ∂ν +
    (1 / 2 : ℝ) * ∑ i : Fin P, σ i * (μ i - μd i) ^ 2 + 1

/-- Definitional unfolding of `quadMisfitObjective`. -/
lemma quadMisfitObjective_def {P : ℕ} (σd : ℝ) (σ : Fin P → ℝ)
    (μd μ : EuclideanSpace ℝ (Fin P)) (D : Set Ω) (ud v : Lp ℝ 2 ν) :
    quadMisfitObjective σd σ μd μ D ud v =
      (σd / 2) * ∫ x in D, (v x - ud x) ^ 2 ∂ν +
        (1 / 2 : ℝ) * ∑ i : Fin P, σ i * (μ i - μd i) ^ 2 + 1 := by rfl

/-- Strict positivity $\mathcal{J}(v, \mu) \ge 1 > 0$ whenever $\sigma_d \ge 0$ and
$\sigma_i \ge 0$ for all $i$. -/
theorem quadMisfitObjective_ge_one {P : ℕ} {σd : ℝ} {σ : Fin P → ℝ}
    (hσd : 0 ≤ σd) (hσ : ∀ i : Fin P, 0 ≤ σ i)
    (μd μ : EuclideanSpace ℝ (Fin P)) (D : Set Ω) (ud v : Lp ℝ 2 ν) :
    1 ≤ quadMisfitObjective σd σ μd μ D ud v := by
  rw [quadMisfitObjective]
  have hint : 0 ≤ ∫ x in D, (v x - ud x) ^ 2 ∂ν :=
    setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hsum : 0 ≤ ∑ i : Fin P, σ i * (μ i - μd i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hσ i) (sq_nonneg _)
  nlinarith

/-- Exact algebraic decomposition
$\mathcal{J}(\iota v, \mu) = \Theta(\mu) + j(v) + k(v, v) =
\mathrm{quadraticObjective}\ \Theta\ j\ k\ v$
on any Hilbert space continuously embedded into $L^2(\Omega, \nu)$ via `ι`. -/
theorem quadMisfitObjective_eq_quadraticObjective {P : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ι : V →L[ℝ] Lp ℝ 2 ν) (σd : ℝ) (σ : Fin P → ℝ)
    (μd μ : EuclideanSpace ℝ (Fin P)) (D : Set Ω) (ud : Lp ℝ 2 ν) (v : V) :
    quadMisfitObjective σd σ μd μ D ud (ι v) =
      quadraticObjective (quadMisfitParamTerm σd σ μd μ D ud)
        (quadMisfitLinear ι σd D ud) (quadMisfitBilinear ι σd D) v := by
  have hv_int : IntegrableOn (fun x ↦ ((ι v) x) ^ 2) D ν :=
    ((Lp.memLp (ι v)).integrable_sq).integrableOn
  have hud_int : IntegrableOn (fun x ↦ (ud x) ^ 2) D ν :=
    ((Lp.memLp ud).integrable_sq).integrableOn
  have huv_int : IntegrableOn (fun x ↦ ud x * (ι v) x) D ν :=
    ((Lp.memLp ud).integrable_mul (Lp.memLp (ι v))).integrableOn
  have hsub_int : IntegrableOn (fun x ↦ ((ι v) x) ^ 2 - 2 * (ud x * (ι v) x)) D ν :=
    hv_int.sub (huv_int.const_mul 2)
  have hsq : ∫ x in D, ((ι v) x - ud x) ^ 2 ∂ν =
      (∫ x in D, ((ι v) x) ^ 2 ∂ν) - 2 * (∫ x in D, ud x * (ι v) x ∂ν) +
        (∫ x in D, (ud x) ^ 2 ∂ν) := by
    have hpt : (fun x ↦ ((ι v) x - ud x) ^ 2) =
        (fun x ↦ ((ι v) x) ^ 2 - 2 * (ud x * (ι v) x) + (ud x) ^ 2) := by
      ext x; ring
    rw [hpt, integral_add hsub_int hud_int,
      integral_sub hv_int (huv_int.const_mul 2), integral_const_mul]
  have hvv : (∫ x in D, (ι v) x * (ι v) x ∂ν) = ∫ x in D, ((ι v) x) ^ 2 ∂ν :=
    integral_congr_ae (Eventually.of_forall fun x ↦ (sq ((ι v) x)).symm)
  rw [quadMisfitObjective, quadraticObjective_def, quadMisfitParamTerm,
    quadMisfitLinear_apply, quadMisfitBilinear_apply, hsq, hvv]
  ring

/-- **Counterexample (`paper.tex:371`, Tikhonov coefficient mismatch)**: On `Ω = Unit` with
counting measure, $\sigma_d = 4$, $\sigma_0 = 1$, $\mu^{\mathrm{d}} = 0$, $\mu = 1$,
$D = \mathrm{univ}$, and $u^{\mathrm{d}} = 0$, even after restoring the omitted `+ 1`,
`quadMisfitParamTermPaper` evaluates to `2 + 1 = 3`, whereas the true objective
`quadMisfitObjective` equals `3 / 2`. -/
theorem quadMisfitParamTerm_paper_ne :
    let σd : ℝ := 4
    let σ : Fin 1 → ℝ := fun _ ↦ 1
    let μd : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    let μ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let ud : Lp ℝ 2 (Measure.count : Measure Unit) := 0
    quadMisfitParamTermPaper σd σ μd μ Set.univ ud + 1 ≠
      quadMisfitObjective σd σ μd μ Set.univ ud (0 : Lp ℝ 2 (Measure.count : Measure Unit)) := by
  intro σd σ μd μ ud
  have hud0 : (ud : Unit → ℝ) =ᵐ[Measure.count] fun _ ↦ (0 : ℝ) :=
    Lp.coeFn_zero ℝ 2 (Measure.count : Measure Unit)
  have hint_ud : ∫ x in (Set.univ : Set Unit), (ud x) ^ 2 ∂(Measure.count : Measure Unit) = 0 :=
    setIntegral_eq_zero_of_ae_eq_zero
      (hud0.mono fun x hx _ ↦ by dsimp only [ud] at hx ⊢; rw [hx]; ring)
  have hint_diff :
      ∫ x in (Set.univ : Set Unit), ((0 : Lp ℝ 2 (Measure.count : Measure Unit)) x - ud x) ^ 2
        ∂(Measure.count : Measure Unit) = 0 :=
    setIntegral_eq_zero_of_ae_eq_zero
      (hud0.mono fun x hx _ ↦ by dsimp only [ud] at hx ⊢; rw [hx]; ring)
  rw [quadMisfitParamTermPaper, quadMisfitObjective, hint_ud, hint_diff]
  simp [σd, σ, μd, μ]
  norm_num

/-- **Counterexample (`paper.tex:371`, literal expression)**: On `Ω = Unit` with counting
measure, $\sigma_d = 4$, $\sigma_0 = 1$, $\mu^{\mathrm{d}} = 0$, $\mu = 1$, $D = \mathrm{univ}$,
and $u^{\mathrm{d}} = 0$, the literal printed formula `quadMisfitParamTermPaper` equals `2`,
whereas `quadMisfitObjective` equals `3 / 2`. -/
theorem quadMisfitParamTerm_paper_direct_ne :
    let σd : ℝ := 4
    let σ : Fin 1 → ℝ := fun _ ↦ 1
    let μd : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    let μ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let ud : Lp ℝ 2 (Measure.count : Measure Unit) := 0
    quadMisfitParamTermPaper σd σ μd μ Set.univ ud ≠
      quadMisfitObjective σd σ μd μ Set.univ ud (0 : Lp ℝ 2 (Measure.count : Measure Unit)) := by
  intro σd σ μd μ ud
  have hud0 : (ud : Unit → ℝ) =ᵐ[Measure.count] fun _ ↦ (0 : ℝ) :=
    Lp.coeFn_zero ℝ 2 (Measure.count : Measure Unit)
  have hint_ud : ∫ x in (Set.univ : Set Unit), (ud x) ^ 2 ∂(Measure.count : Measure Unit) = 0 :=
    setIntegral_eq_zero_of_ae_eq_zero
      (hud0.mono fun x hx _ ↦ by dsimp only [ud] at hx ⊢; rw [hx]; ring)
  have hint_diff :
      ∫ x in (Set.univ : Set Unit), ((0 : Lp ℝ 2 (Measure.count : Measure Unit)) x - ud x) ^ 2
        ∂(Measure.count : Measure Unit) = 0 :=
    setIntegral_eq_zero_of_ae_eq_zero
      (hud0.mono fun x hx _ ↦ by dsimp only [ud] at hx ⊢; rw [hx]; ring)
  rw [quadMisfitParamTermPaper, quadMisfitObjective, hint_ud, hint_diff]
  simp [σd, σ, μd, μ]
  norm_num

end L2MisfitModel

/-! ### 2. Concrete Non-Degenerate Elliptic PG-RB and TR-RB Witnesses -/

section ConcreteWitness

/-- Two-dimensional elliptic stiffness/Robin bilinear form
$a_\mu(u, v) = \mu_0 u_0 v_0 + \mu_1 u_1 v_1$ on $V = \mathbb{R}^2$. -/
noncomputable def modelEllipticBilinear (μ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (μ 0) • ((EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.proj (0 : Fin 2))) +
    (μ 1) • ((EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.proj (1 : Fin 2)))

/-- Evaluation of `modelEllipticBilinear`. -/
@[simp]
lemma modelEllipticBilinear_apply (μ u v : EuclideanSpace ℝ (Fin 2)) :
    modelEllipticBilinear μ u v = μ 0 * u 0 * v 0 + μ 1 * u 1 * v 1 := by
  simp [modelEllipticBilinear]
  ring

/-- Quadratic coercivity bound `1 * ‖v‖ ^ 2 ≤ modelEllipticBilinear μ v v` whenever `1 ≤ μ 0` and
`1 ≤ μ 1`. -/
theorem modelElliptic_coercive_bound {μ : EuclideanSpace ℝ (Fin 2)}
    (h0 : 1 ≤ μ 0) (h1 : 1 ≤ μ 1) (v : EuclideanSpace ℝ (Fin 2)) :
    1 * ‖v‖ ^ 2 ≤ modelEllipticBilinear μ v v := by
  rw [one_mul, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two, modelEllipticBilinear_apply]
  simp only [star_trivial]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Coercivity of `modelEllipticBilinear μ` with constant `1` whenever `1 ≤ μ 0` and `1 ≤ μ 1`. -/
theorem modelElliptic_isCoercive {μ : EuclideanSpace ℝ (Fin 2)}
    (h0 : 1 ≤ μ 0) (h1 : 1 ≤ μ 1) :
    IsCoercive (modelEllipticBilinear μ) :=
  ⟨1, zero_lt_one, fun v ↦ by
    have h := modelElliptic_coercive_bound h0 h1 v
    nlinarith [sq ‖v‖]⟩

/-- Concrete non-degenerate intended-domain witness verifying joint satisfiability of
`boxParamSet`, `IsCoercive`, `IsDiscretePrimalSolution`, `IsDiscreteDualSolution`,
`primalResidual_pg_dual_eq_zero`, Proposition 2.1 (`norm_primal_sub_pg_le`,
`norm_dual_sub_pg_le`, `abs_fomObjective_sub_pgObjective_le`), and exact PG-RB adjoint gradient
(`hasFDerivAt_pgReducedObjective`) on $V = \mathbb{R}^2$ with distinct 1-dimensional
Petrov–Galerkin spaces $V_r^{\mathrm{pr}} = \mathbb{R} \cdot (1, 0) \neq
V_r^{\mathrm{du}} = \mathbb{R} \cdot (1, 1)$ and strictly nonzero solutions
$u_h \neq 0$, $u_r \neq 0$, $p_h \neq 0$, and $p_r \neq 0$. -/
theorem modelElliptic_pg_witness :
    let μa : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let μb : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 3]
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let eDiag : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let Vrpr : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e0}
    let Vrdu : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {eDiag}
    let l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2)
    let j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := (2 : ℝ) • EuclideanSpace.proj (0 : Fin 2)
    let k : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (1 / 2 : ℝ) • innerSL ℝ
    let u_h : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let u_r : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let p_h : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5 / 4, 1 / 4]
    let p_r : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 3 / 2]
    μ ∈ boxParamSet μa μb ∧
      Vrpr ≠ Vrdu ∧
      u_r ≠ 0 ∧ p_r ≠ 0 ∧
      IsDiscretePrimalSolution (modelEllipticBilinear μ) l ⊤ ⊤ u_h ∧
      IsDiscreteDualSolution (modelEllipticBilinear μ) j k ⊤ ⊤ u_h p_h ∧
      IsDiscretePrimalSolution (modelEllipticBilinear μ) l Vrpr Vrdu u_r ∧
      IsDiscreteDualSolution (modelEllipticBilinear μ) j k Vrpr Vrdu u_r p_r ∧
      primalResidual (modelEllipticBilinear μ) l u_r p_r = 0 ∧
      ‖u_h - u_r‖ ≤
        primalErrorEst 1 (primalResidualNormOn (modelEllipticBilinear μ) l ⊤ u_r) ∧
      ‖p_h - p_r‖ ≤
        dualErrorEst 1 (1 / 2)
          (primalResidualNormOn (modelEllipticBilinear μ) l ⊤ u_r)
          (dualResidualNormOn (modelEllipticBilinear μ) j k ⊤ u_r p_r) ∧
      |quadraticObjective 2 j k u_h - quadraticObjective 2 j k u_r| ≤
        objectiveErrorEst 1 (1 / 2)
          (primalResidualNormOn (modelEllipticBilinear μ) l ⊤ u_r)
          (dualResidualNormOn (modelEllipticBilinear μ) j k ⊤ u_r p_r) := by
  intro μa μb μ e0 eDiag Vrpr Vrdu l j k u_h u_r p_h p_r
  have hμ_mem : μ ∈ boxParamSet μa μb := by
    rw [mem_boxParamSet_iff]
    intro i; fin_cases i <;> simp [μa, μb, μ] <;> norm_num
  have hne_sub : Vrpr ≠ Vrdu := by
    intro heq
    have hmem : e0 ∈ Vrdu := heq ▸ Submodule.subset_span (Set.mem_singleton e0)
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hc
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hc
    simp [e0, eDiag] at h0 h1
    linarith
  have hur_ne : u_r ≠ 0 := by
    intro h0
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    simp [u_r] at h
  have hpr_ne : p_r ≠ 0 := by
    intro h0
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    simp [p_r] at h
  have hinner : ∀ x y : EuclideanSpace ℝ (Fin 2), (innerSL ℝ) x y = ⟪x, y⟫_ℝ := fun _ _ ↦ rfl
  have hu_h : IsDiscretePrimalSolution (modelEllipticBilinear μ) l ⊤ ⊤ u_h := by
    rw [isDiscretePrimalSolution_def]
    refine ⟨trivial, fun v _ ↦ ?_⟩
    simp [modelEllipticBilinear_apply, l, μ, u_h]
  have hp_h : IsDiscreteDualSolution (modelEllipticBilinear μ) j k ⊤ ⊤ u_h p_h := by
    rw [isDiscreteDualSolution_def]
    refine ⟨trivial, fun q _ ↦ ?_⟩
    simp only [modelEllipticBilinear_apply, j, k, smul_apply, PiLp.proj_apply,
      smul_eq_mul, hinner, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      μ, u_h, p_h, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hu_r : IsDiscretePrimalSolution (modelEllipticBilinear μ) l Vrpr Vrdu u_r := by
    rw [isDiscretePrimalSolution_def]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · exact Submodule.mem_span_singleton.mpr ⟨1, by simp [e0, u_r]⟩
    · rw [Submodule.mem_span_singleton] at hv
      obtain ⟨c, rfl⟩ := hv
      simp only [modelEllipticBilinear_apply, l, μ, u_r, eDiag, add_apply,
        PiLp.proj_apply, PiLp.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
      ring
  have hp_r : IsDiscreteDualSolution (modelEllipticBilinear μ) j k Vrpr Vrdu u_r p_r := by
    rw [isDiscreteDualSolution_def]
    refine ⟨?_, fun q hq ↦ ?_⟩
    · exact Submodule.mem_span_singleton.mpr ⟨3 / 2, by
        ext i; fin_cases i <;> simp [eDiag, p_r]⟩
    · rw [Submodule.mem_span_singleton] at hq
      obtain ⟨c, rfl⟩ := hq
      simp only [modelEllipticBilinear_apply, j, k, smul_apply, PiLp.proj_apply,
        PiLp.smul_apply, μ, u_r, p_r, e0, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, hinner, PiLp.inner_apply,
        Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
      ring
  have hres0 : primalResidual (modelEllipticBilinear μ) l u_r p_r = 0 :=
    primalResidual_pg_dual_eq_zero hu_r hp_r
  have hα : ((modelEllipticBilinear μ).bilinearComp
      (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).subtypeL
      (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).subtypeL).SatisfiesInfSupWith 1 :=
    satisfiesInfSupWith_self_of_isCoercive zero_lt_one
      (modelElliptic_coercive_bound (μ := μ) (by simp [μ]) (by simp [μ])) ⊤
  have hdim_top :
      Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) =
        Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) := rfl
  have hk_symm : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 2), k w₁ w₂ = k w₂ w₁ := fun w₁ w₂ ↦ by
    change (1 / 2 : ℝ) * ⟪w₁, w₂⟫_ℝ = (1 / 2 : ℝ) * ⟪w₂, w₁⟫_ℝ
    exact congrArg ((1 / 2 : ℝ) * ·) (real_inner_comm w₂ w₁)
  have hk_bd : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 2), |k w₁ w₂| ≤ (1 / 2 : ℝ) * ‖w₁‖ * ‖w₂‖ :=
    fun w₁ w₂ ↦ by
      change |(1 / 2 : ℝ) * ⟪w₁, w₂⟫_ℝ| ≤ (1 / 2 : ℝ) * ‖w₁‖ * ‖w₂‖
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
      calc (1 / 2 : ℝ) * |⟪w₁, w₂⟫_ℝ| ≤ (1 / 2 : ℝ) * (‖w₁‖ * ‖w₂‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm w₁ w₂) (by norm_num)
        _ = (1 / 2 : ℝ) * ‖w₁‖ * ‖w₂‖ := by ring
  have hpr_bd := norm_primal_sub_pg_le (le_top : Vrpr ≤ ⊤) hu_h hu_r hα
  have hdu_bd := norm_dual_sub_pg_le hdim_top (le_top : Vrpr ≤ ⊤) (le_top : Vrdu ≤ ⊤)
    hu_h hp_h hu_r hp_r hα (by norm_num) hk_bd
  have hobj_bd := abs_fomObjective_sub_pgObjective_le (le_top : Vrpr ≤ ⊤) (le_top : Vrdu ≤ ⊤)
    2 hu_h hu_r hp_r hα hk_symm (by norm_num) hk_bd
  exact ⟨hμ_mem, hne_sub, hur_ne, hpr_ne, hu_h, hp_h, hu_r, hp_r, hres0, hpr_bd, hdu_bd, hobj_bd⟩

/-- End-to-end non-degenerate TR-RB convergence witness directly instantiating
`pg_tr_rb_convergence_boxParamSet` (Theorem 2.2) on $V = \mathbb{R}^2$ and
$\mathcal{P} = [1, 3]^2$ with distinct Petrov–Galerkin spaces
$V_r^{\mathrm{pr}} = \mathbb{R} \cdot (1/2, 1) \neq
V_r^{\mathrm{du}} = \mathbb{R} \cdot (1/2, -1)$, nonzero primal and dual solutions, and active
box-boundary first-order criticality at $\bar{\mu} = (2, 1)$ where
$\nabla \hat{\mathcal{J}}_h(\bar{\mu}) = (0, 2) \neq 0$. -/
theorem modelElliptic_tr_convergence_witness :
    let μa : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let μb : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 3]
    let μBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let ePr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1]
    let eDu : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -1]
    let Vrpr : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {ePr}
    let Vrdu : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {eDu}
    let ΘL : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (1 / 4 : ℝ) • EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2)
    let j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      EuclideanSpace.proj (0 : Fin 2) - EuclideanSpace.proj (1 : Fin 2)
    let k : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := 0
    let u_h : EuclideanSpace ℝ (Fin 2) → (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
      fun ν ↦ ⟨WithLp.toLp 2 ![(ν 0)⁻¹, (ν 1)⁻¹], trivial⟩
    let μ : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ μBar
    Vrpr ≠ Vrdu ∧
      reducedObjectiveRieszGrad (fun ν ↦ ΘL ν) (fun _ ↦ j) (fun _ ↦ k)
        (fun ν ↦ (u_h ν : EuclideanSpace ℝ (Fin 2))) μBar ≠ 0 ∧
      (Optimization.clusterSet μ).Nonempty ∧
      ∀ μStar ∈ Optimization.clusterSet μ,
        μStar ∈ boxParamSet μa μb ∧
          ‖μStar - Optimization.metricProj (boxParamSet μa μb)
            (μStar - reducedObjectiveRieszGrad (fun ν ↦ ΘL ν) (fun _ ↦ j) (fun _ ↦ k)
              (fun ν ↦ (u_h ν : EuclideanSpace ℝ (Fin 2))) μStar)‖ = 0 ∧
          Optimization.projectedGradient (boxParamSet μa μb)
            (reducedObjectiveRieszGrad (fun ν ↦ ΘL ν) (fun _ ↦ j) (fun _ ↦ k)
              (fun ν ↦ (u_h ν : EuclideanSpace ℝ (Fin 2))) μStar) μStar = 0 := by
  intro μa μb μBar ePr eDu Vrpr Vrdu ΘL j k u_h μ
  let l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2)
  let B₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.proj (0 : Fin 2))
  let B₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.proj (1 : Fin 2))
  let aL : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    (EuclideanSpace.proj (0 : Fin 2)).smulRight B₀ +
      (EuclideanSpace.proj (1 : Fin 2)).smulRight B₁
  have ha_eq : ∀ ν, aL ν = modelEllipticBilinear ν := fun _ ↦ rfl
  let u_r_sub : EuclideanSpace ℝ (Fin 2) → Vrpr :=
    fun ν ↦ ⟨((-1 / 2 : ℝ) / ((1 / 4 : ℝ) * ν 0 - ν 1)) • ePr,
      Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
  have hne_sub : Vrpr ≠ Vrdu := by
    intro heq
    have hmem : ePr ∈ Vrdu := heq ▸ Submodule.subset_span (Set.mem_singleton ePr)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hc
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hc
    simp [ePr, eDu] at h0 h1
    linarith
  have hePr_ne : ePr ≠ 0 := by
    intro h0; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0; simp [ePr] at h
  have heDu_ne : eDu ≠ 0 := by
    intro h0; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0; simp [eDu] at h
  have hdim_r : ∀ _ : ℕ, Module.finrank ℝ Vrpr = Module.finrank ℝ Vrdu := fun _ ↦ by
    simp [Vrpr, Vrdu, finrank_span_singleton hePr_ne, finrank_span_singleton heDu_ne]
  have hmem : ∀ _ : ℕ, μBar ∈ boxParamSet μa μb := by
    intro _; rw [mem_boxParamSet_iff]
    intro i; fin_cases i <;> simp [μa, μb, μBar]; norm_num
  have hα_h : ∀ _ : ℕ, ((modelEllipticBilinear μBar).bilinearComp
      (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).subtypeL
      (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).subtypeL).SatisfiesInfSupWith 1 := fun _ ↦
    satisfiesInfSupWith_self_of_isCoercive zero_lt_one
      (modelElliptic_coercive_bound (μ := μBar) (by simp [μBar]) (by simp [μBar])) ⊤
  have hePr_norm : ‖ePr‖ ≤ 5 / 4 := by
    have hsq : ‖ePr‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two]
      simp [ePr]; norm_num
    nlinarith [norm_nonneg ePr]
  have heDu_norm : ‖eDu‖ ≤ 5 / 4 := by
    have hsq : ‖eDu‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two]
      simp [eDu]; norm_num
    nlinarith [norm_nonneg eDu]
  have hα_r : ∀ _ : ℕ,
      ((modelEllipticBilinear μBar).bilinearComp Vrpr.subtypeL Vrdu.subtypeL).SatisfiesInfSupWith
        (8 / 25) := by
    intro _
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨by norm_num, fun u ↦ ?_⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp u.2
    let v : Vrdu := ⟨eDu, Submodule.subset_span rfl⟩
    have hu_norm : ‖u‖ ≤ |c| * (5 / 4) := by
      have : ‖u‖ = ‖c • ePr‖ := by rw [← Submodule.norm_coe, hc]
      rw [this, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hePr_norm (abs_nonneg c)
    have hval : |((modelEllipticBilinear μBar).bilinearComp Vrpr.subtypeL Vrdu.subtypeL) u v| =
        (1 / 2) * |c| := by
      simp only [ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL,
        Submodule.coe_subtype, ← hc, v, modelEllipticBilinear_apply, μBar, ePr, eDu,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hlin : (2 : ℝ) * (c * (1 / 2)) * (1 / 2) + 1 * (c * 1) * (-1) = (-1 / 2) * c := by ring
      rw [hlin, abs_mul]
      norm_num
    have hbd : (1 / 2) * |c| ≤
        ‖((modelEllipticBilinear μBar).bilinearComp Vrpr.subtypeL Vrdu.subtypeL) u‖ * (5 / 4) := by
      calc (1 / 2) * |c|
          = |((modelEllipticBilinear μBar).bilinearComp Vrpr.subtypeL Vrdu.subtypeL) u v| :=
              hval.symm
        _ ≤ ‖((modelEllipticBilinear μBar).bilinearComp Vrpr.subtypeL Vrdu.subtypeL) u‖ * ‖v‖ := by
              let Bh := (modelEllipticBilinear μBar).bilinearComp Vrpr.subtypeL Vrdu.subtypeL
              simpa only [Real.norm_eq_abs] using (Bh u).le_opNorm v
        _ ≤ ‖((modelEllipticBilinear μBar).bilinearComp Vrpr.subtypeL Vrdu.subtypeL) u‖ *
              (5 / 4) :=
              mul_le_mul_of_nonneg_left heDu_norm (norm_nonneg _)
    linarith
  have hu_h_sol : ∀ _ : ℕ, ∀ᶠ ν in 𝓝 μBar,
      IsDiscretePrimalSolution (modelEllipticBilinear ν) l ⊤ ⊤ (u_h ν : EuclideanSpace ℝ (Fin 2))
        := by
    intro _
    have hopen : IsOpen {ν : EuclideanSpace ℝ (Fin 2) | 0 < ν 0 ∧ 0 < ν 1} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)
    have hmem_open : μBar ∈ {ν : EuclideanSpace ℝ (Fin 2) | 0 < ν 0 ∧ 0 < ν 1} := by
      simp [μBar]
    filter_upwards [hopen.mem_nhds hmem_open] with ν ⟨hν0, hν1⟩
    rw [isDiscretePrimalSolution_def]
    refine ⟨trivial, fun v _ ↦ ?_⟩
    simp [modelEllipticBilinear_apply, l, u_h, mul_inv_cancel₀ hν0.ne', mul_inv_cancel₀ hν1.ne']
  have hp_h_sol : ∀ _ : ℕ,
      IsDiscreteDualSolution (modelEllipticBilinear μBar) j k ⊤ ⊤
        (u_h μBar : EuclideanSpace ℝ (Fin 2)) eDu := by
    intro _
    rw [isDiscreteDualSolution_def]
    refine ⟨trivial, fun q _ ↦ ?_⟩
    simp [modelEllipticBilinear_apply, j, k, μBar, eDu]
    ring
  have hu_h_mem : ∀ _ : ℕ, (u_h μBar : EuclideanSpace ℝ (Fin 2)) ∈ Vrpr := fun _ ↦
    Submodule.mem_span_singleton.mpr ⟨1, by
      ext i; fin_cases i <;> simp [u_h, μBar, ePr]⟩
  have hp_h_mem : ∀ _ : ℕ, eDu ∈ Vrdu := fun _ ↦ Submodule.subset_span rfl
  have hu_r_sol : ∀ _ : ℕ, ∀ᶠ ν in 𝓝 μBar,
      IsDiscretePrimalSolution (modelEllipticBilinear ν) l Vrpr Vrdu
        (u_r_sub ν : EuclideanSpace ℝ (Fin 2)) := by
    intro _
    have hopen : IsOpen {ν : EuclideanSpace ℝ (Fin 2) | (1 / 4 : ℝ) * ν 0 - ν 1 < 0} :=
      isOpen_lt ((continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous).sub
        (EuclideanSpace.proj (1 : Fin 2)).continuous) continuous_const
    have hmem_open : μBar ∈ {ν : EuclideanSpace ℝ (Fin 2) | (1 / 4 : ℝ) * ν 0 - ν 1 < 0} := by
      simp [μBar]; norm_num
    filter_upwards [hopen.mem_nhds hmem_open] with ν hν
    rw [isDiscretePrimalSolution_def]
    refine ⟨(u_r_sub ν).2, fun v hv ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hdenom : (1 / 4 : ℝ) * ν 0 - ν 1 ≠ 0 := hν.ne
    simp only [u_r_sub, modelEllipticBilinear_apply, l, ePr, eDu, add_apply, PiLp.proj_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hcalc : ν 0 * ((-1 / 2) / ((1 / 4) * ν 0 - ν 1) * (1 / 2)) * (d * (1 / 2)) +
        ν 1 * ((-1 / 2) / ((1 / 4) * ν 0 - ν 1) * 1) * (d * (-1)) =
        d * ((-1 / 2) * (((1 / 4) * ν 0 - ν 1) / ((1 / 4) * ν 0 - ν 1))) := by ring
    rw [hcalc, div_self hdenom]
    ring
  have hp_r_sol : ∀ _ : ℕ,
      IsDiscreteDualSolution (modelEllipticBilinear μBar) j k Vrpr Vrdu
        (u_r_sub μBar : EuclideanSpace ℝ (Fin 2)) eDu := by
    intro _
    rw [isDiscreteDualSolution_def]
    refine ⟨Submodule.subset_span rfl, fun q hq ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hq
    simp only [modelEllipticBilinear_apply, j, k, μBar, ePr, eDu, sub_apply, zero_apply,
      PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let D : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun ν ↦ (1 / 4 - ((ν 0) ^ 2)⁻¹) • p0 + (1 + ((ν 1) ^ 2)⁻¹) • p1
  have hbox_pos : ∀ ν ∈ boxParamSet μa μb, 0 < ν 0 ∧ 0 < ν 1 := by
    intro ν hν
    rw [mem_boxParamSet_iff] at hν
    have h0 := (hν 0).1
    have h1 := (hν 1).1
    simp [μa] at h0 h1
    exact ⟨by linarith, by linarith⟩
  have hderiv : ∀ ν ∈ boxParamSet μa μb,
      HasFDerivAt (fun ξ ↦ quadraticObjective (ΘL ξ) j k (u_h ξ : EuclideanSpace ℝ (Fin 2)))
        (D ν) ν := by
    intro ν hν
    obtain ⟨hν0, hν1⟩ := hbox_pos ν hν
    have hd0 : HasFDerivAt (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (ξ 0)⁻¹)
        (-((ν 0) ^ 2)⁻¹ • p0) ν :=
      (hasDerivAt_inv hν0.ne').comp_hasFDerivAt ν p0.hasFDerivAt
    have hd1 : HasFDerivAt (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (ξ 1)⁻¹)
        (-((ν 1) ^ 2)⁻¹ • p1) ν :=
      (hasDerivAt_inv hν1.ne').comp_hasFDerivAt ν p1.hasFDerivAt
    have hsum := ΘL.hasFDerivAt.add (hd0.sub hd1)
    have hfun : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        quadraticObjective (ΘL ξ) j k (u_h ξ : EuclideanSpace ℝ (Fin 2))) =
        fun ξ ↦ ΘL ξ + ((ξ 0)⁻¹ - (ξ 1)⁻¹) := by
      ext ξ
      simp [quadraticObjective_def, j, k, u_h]
    rw [hfun]
    have hD_eq : ΘL + (-((ν 0) ^ 2)⁻¹ • p0 - -((ν 1) ^ 2)⁻¹ • p1) = D ν := by
      ext w; simp [D, ΘL, p0, p1]; ring
    exact hD_eq ▸ hsum
  have hJ_cont : ContinuousOn
      (fun ν ↦ quadraticObjective (ΘL ν) j k (u_h ν : EuclideanSpace ℝ (Fin 2)))
      (boxParamSet μa μb) :=
    fun ν hν ↦ (hderiv ν hν).continuousAt.continuousWithinAt
  have hD_cont : ContinuousOn D (boxParamSet μa μb) := by
    refine ContinuousOn.add ?_ ?_
    · exact ContinuousOn.smul
        (f := fun ν : EuclideanSpace ℝ (Fin 2) ↦ 1 / 4 - ((ν 0) ^ 2)⁻¹)
        (g := fun _ ↦ p0)
        (continuousOn_const.sub (ContinuousOn.inv₀ (p0.continuous.pow 2).continuousOn
          fun ν hν ↦ pow_ne_zero 2 (hbox_pos ν hν).1.ne'))
        continuousOn_const
    · exact ContinuousOn.smul
        (f := fun ν : EuclideanSpace ℝ (Fin 2) ↦ 1 + ((ν 1) ^ 2)⁻¹)
        (g := fun _ ↦ p1)
        (continuousOn_const.add (ContinuousOn.inv₀ (p1.continuous.pow 2).continuousOn
          fun ν hν ↦ pow_ne_zero 2 (hbox_pos ν hν).2.ne'))
        continuousOn_const
  have hg_cont : ContinuousOn
      (reducedObjectiveRieszGrad (fun ν ↦ ΘL ν) (fun _ ↦ j) (fun _ ↦ k)
        (fun ν ↦ (u_h ν : EuclideanSpace ℝ (Fin 2))))
      (boxParamSet μa μb) := by
    refine (((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin 2))).symm.continuous).comp_continuousOn hD_cont).congr
        fun ν hν ↦ ?_
    rw [reducedObjectiveRieszGrad_def, (hderiv ν hν).fderiv]
    rfl
  have hgrad_μBar :
      reducedObjectiveRieszGrad (fun ν ↦ ΘL ν) (fun _ ↦ j) (fun _ ↦ k)
        (fun ν ↦ (u_h ν : EuclideanSpace ℝ (Fin 2))) μBar = WithLp.toLp 2 ![0, 2] := by
    rw [reducedObjectiveRieszGrad_def, (hderiv μBar (hmem 0)).fderiv]
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext w
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]
    simp [D, p0, p1, μBar]
    ring
  have hgrad_ne :
      reducedObjectiveRieszGrad (fun ν ↦ ΘL ν) (fun _ ↦ j) (fun _ ↦ k)
        (fun ν ↦ (u_h ν : EuclideanSpace ℝ (Fin 2))) μBar ≠ 0 := by
    rw [hgrad_μBar]
    intro h0
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0
    simp at h
  have hproj_μBar :
      Optimization.metricProj (boxParamSet μa μb) (μBar - WithLp.toLp 2 ![0, 2]) = μBar := by
    symm
    rw [Optimization.eq_metricProj_iff ⟨μBar, hmem 0⟩ (isClosed_boxParamSet μa μb)
      (convex_boxParamSet μa μb)]
    refine ⟨hmem 0, fun ν hν ↦ ?_⟩
    rw [mem_boxParamSet_iff] at hν
    have hν1 := (hν 1).1
    simp [μa] at hν1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [μBar]
    linarith
  have hcons_grad0 :
      reducedObjectiveRieszGrad (fun ν ↦ ΘL ν) (fun _ ↦ j) (fun _ ↦ k)
        (fun ν ↦ (u_r_sub ν : EuclideanSpace ℝ (Fin 2))) μBar =
      reducedObjectiveRieszGrad (fun ν ↦ ΘL ν) (fun _ ↦ j) (fun _ ↦ k)
        (fun ν ↦ (u_h ν : EuclideanSpace ℝ (Fin 2))) μBar := by
    rw [reducedObjectiveRieszGrad_def, reducedObjectiveRieszGrad_def]
    exact pg_rieszGrad_exact_of_mem_subspace rfl (hdim_r 0) le_top le_top
      ΘL.hasFDerivAt aL.hasFDerivAt (hasFDerivAt_const l μBar)
      (hasFDerivAt_const j μBar) (hasFDerivAt_const k μBar) (fun _ _ ↦ rfl)
      (hα_h 0) (hα_r 0) (hu_h_sol 0) (hp_h_sol 0) (hu_h_mem 0) (hp_h_mem 0)
      (hu_r_sol 0) (hp_r_sol 0)
  have harmijo : ∀ m : ℕ,
      (1 : ℝ) * ‖μ m - Optimization.metricProj (boxParamSet μa μb)
        (μ m - reducedObjectiveRieszGrad (fun ν ↦ ΘL ν) (fun _ ↦ j) (fun _ ↦ k)
          (fun ν ↦ (u_r_sub ν : EuclideanSpace ℝ (Fin 2))) (μ m))‖ ^ 2 ≤
        quadraticObjective (ΘL (μ m)) j k (u_r_sub (μ m) : EuclideanSpace ℝ (Fin 2)) -
          quadraticObjective (ΘL μBar) j k (u_r_sub μBar : EuclideanSpace ℝ (Fin 2)) := by
    intro _
    simp only [μ, hcons_grad0, hgrad_μBar, hproj_μBar, sub_self, norm_zero]
    norm_num
  have hsuff : ∀ m : ℕ, SatisfiesSufficientDecrease
      (fun ν ↦ quadraticObjective (ΘL ν) j k (u_r_sub ν : EuclideanSpace ℝ (Fin 2)))
      (fun ν ↦ quadraticObjective (ΘL ν) j k (u_r_sub ν : EuclideanSpace ℝ (Fin 2)))
      (μ (m + 1)) μBar := fun _ ↦ by
    rw [satisfiesSufficientDecrease_def]
  obtain ⟨hne_cl, hcrit⟩ := pg_tr_rb_convergence_boxParamSet (μa := μa) (μb := μb)
    (Vhpr := ⊤) (Vhdu := ⊤) rfl (Vrpr := fun _ ↦ Vrpr) (Vrdu := fun _ ↦ Vrdu)
    hdim_r (fun _ ↦ le_top) (fun _ ↦ le_top)
    (Θ := fun ν ↦ ΘL ν) (a := modelEllipticBilinear) (l := fun _ ↦ l) (j := fun _ ↦ j)
    (k := fun _ ↦ k) (u_h := u_h) (p_h := fun _ ↦ eDu) (u_r := fun _ ↦ u_r_sub)
    (p_r := fun _ ↦ eDu)
    μ (fun _ ↦ μBar) zero_lt_one hmem
    (fun _ ↦ ΘL.differentiableAt) (fun _ ↦ aL.differentiableAt)
    (fun _ ↦ differentiableAt_const l) (fun _ ↦ differentiableAt_const j)
    (fun _ ↦ differentiableAt_const k) (fun _ _ _ ↦ rfl)
    hα_h hα_r hu_h_sol hp_h_sol hu_h_mem hp_h_mem hu_r_sol hp_r_sol
    hJ_cont hg_cont harmijo hsuff
  exact ⟨hne_sub, hgrad_ne, hne_cl, hcrit⟩

private lemma lp_const_ne_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : 0 < μ s) {f : Lp ℝ 2 (μ.restrict s)}
    {c : ℝ} (hc0 : c ≠ 0) (hc : (f : α → ℝ) =ᵐ[μ.restrict s] fun _ ↦ c) : f ≠ 0 := by
  intro hf0
  have hae : ∀ᵐ _x ∂(μ.restrict s), False := by
    filter_upwards [hc.symm, (Lp.ext_iff.1 hf0).trans (Lp.coeFn_zero ℝ 2 _)] with _ h1 h2
    exact hc0 (h1.trans h2)
  have hbot : μ.restrict s Set.univ = 0 :=
    measure_mono_null (fun _ _ ↦ not_false) (ae_iff.1 hae)
  rw [Measure.restrict_apply_univ] at hbot
  exact hs.ne' hbot

/-- **Infinite-Dimensional Sobolev $H^1(\Omega_{\mathrm{rect}})$ Robin Heat + $L^2$-Misfit
Witness**: On the rectangular blueprint domain $\Omega_{\mathrm{rect}} = (0, 2) \times (0, 1)$,
couples the variable-coefficient Sobolev $H^1(\Omega_{\mathrm{rect}})$ Robin heat formulation
(`robinHeatVarBilinear`, `robinHeatVarRhs`) with spatially varying $\kappa(x), c(x)$, nonzero
interior source $f = 1$, and outside temperature $u_{\mathrm{out}} = 5$ to the weighted
$L^2(D)$-misfit objective (`quadMisfitObjective`, `quadMisfitLinear`, `quadMisfitBilinear`)
pulled back along `ι = TauCeti.W1p.valueL`, establishing infinite-dimensionality, coercivity,
objective positivity $\mathcal{J} \ge 1$, exact quadratic decomposition, and unique primal and
adjoint $H^1(\Omega_{\mathrm{rect}})$ solutions. -/
theorem blueprintRect_robinHeatVar_misfit_witness :
    let D : Set (WithLp 2 (ℝ × ℝ)) := blueprintRect
    let hb := blueprintRect_isBounded
    let κ : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦ 2 + (1 + ‖x‖ ^ 2)⁻¹
    let c : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) + (1 + ‖x‖ ^ 2)⁻¹
    have hκ_meas : Measurable κ :=
      (continuous_const.add (Continuous.inv₀ (continuous_const.add (continuous_norm.pow 2))
        fun x : WithLp 2 (ℝ × ℝ) ↦ ne_of_gt
          (add_pos_of_pos_of_nonneg (zero_lt_one : (0 : ℝ) < 1) (sq_nonneg ‖x‖)))).measurable
    have hc_meas : Measurable c :=
      (continuous_const.add (Continuous.inv₀ (continuous_const.add (continuous_norm.pow 2))
        fun x : WithLp 2 (ℝ × ℝ) ↦ ne_of_gt
          (add_pos_of_pos_of_nonneg (zero_lt_one : (0 : ℝ) < 1) (sq_nonneg ‖x‖)))).measurable
    have hκ_min : ∀ x ∈ D, (2 : ℝ) ≤ κ x := fun x _ ↦
      by dsimp only [κ]; linarith [inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 1 + ‖x‖ ^ 2)]
    have hκ_max : ∀ x ∈ D, κ x ≤ 3 := fun x _ ↦ by
      dsimp only [κ]
      have h1 : (1 + ‖x‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x‖])
      linarith
    have hc_min : ∀ x ∈ frontier D, (1 / 2 : ℝ) ≤ c x := fun x _ ↦
      by dsimp only [c]; linarith [inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 1 + ‖x‖ ^ 2)]
    have hc_max : ∀ x ∈ frontier D, c x ≤ 3 / 2 := fun x _ ↦ by
      dsimp only [c]
      have h1 : (1 + ‖x‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x‖])
      linarith
    let ι := TauCeti.W1p.valueL (mu := volume) (Omega := blueprintRect) (p := 2)
    let μd : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 0)
    let μ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let σ : Fin 1 → ℝ := fun _ ↦ 1
    let σd : ℝ := 2
    let ud : Lp ℝ 2 (volume.restrict D) := 0
    ¬ FiniteDimensional ℝ (TauCeti.W1p volume blueprintRect 2) ∧
      (∃ x ∈ D, ∃ y ∈ D, κ x ≠ κ y) ∧
      ∃ (L : NNReal) (hΩ : D.IsLipschitzDomainWith L)
        (f : Lp ℝ 2 (volume.restrict D))
        (uOut : Lp ℝ 2 ((μHE[Module.finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
          (frontier D))),
        f ≠ 0 ∧ uOut ≠ 0 ∧
          IsCoercive (robinHeatVarBilinear hΩ hb κ hκ_meas hκ_min hκ_max zero_lt_two
            c hc_meas hc_min hc_max one_half_pos) ∧
          (∀ v : TauCeti.W1p volume blueprintRect 2,
            1 ≤ quadMisfitObjective σd σ μd μ D ud (ι v) ∧
              quadMisfitObjective σd σ μd μ D ud (ι v) =
                quadraticObjective (quadMisfitParamTerm σd σ μd μ D ud)
                  (quadMisfitLinear ι σd D ud) (quadMisfitBilinear ι σd D) v) ∧
          (∃ u : TauCeti.W1p volume blueprintRect 2,
            IsPrimalSolution
                (robinHeatVarBilinear hΩ hb κ hκ_meas hκ_min hκ_max zero_lt_two
                  c hc_meas hc_min hc_max one_half_pos)
                (robinHeatVarRhs hΩ hb c hc_meas hc_min one_half_pos f uOut) u ∧
              (∀ u',
                IsPrimalSolution
                  (robinHeatVarBilinear hΩ hb κ hκ_meas hκ_min hκ_max zero_lt_two
                    c hc_meas hc_min hc_max one_half_pos)
                  (robinHeatVarRhs hΩ hb c hc_meas hc_min one_half_pos f uOut) u' →
                  u' = u) ∧
              ∃! p : TauCeti.W1p volume blueprintRect 2,
                IsDualSolution
                  (robinHeatVarBilinear hΩ hb κ hκ_meas hκ_min hκ_max zero_lt_two
                    c hc_meas hc_min hc_max one_half_pos)
                  (quadMisfitLinear ι σd D ud) (quadMisfitBilinear ι σd D) u p) := by
  intro D hb κ c hκ_meas hc_meas hκ_min hκ_max hc_min hc_max ι μd μ σ σd ud
  obtain ⟨hinf, L, hΩ, hcoerc, hpr, hdu⟩ := blueprintRect_robinHeatVar_witness
  have hne : D.Nonempty := blueprintRect_nonempty
  have hfin : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  let u1 : TauCeti.W1p volume blueprintRect 2 :=
    TauCeti.W1p.const (mu := volume) (Omega := blueprintRect) (p := 2) 1
  let f : Lp ℝ 2 (volume.restrict D) := TauCeti.W1p.value u1
  have hf_ae : (f : WithLp 2 (ℝ × ℝ) → ℝ) =ᵐ[volume.restrict D] fun _ ↦ (1 : ℝ) := by
    dsimp only [f, u1]
    rw [TauCeti.W1p.value_const]
    exact Lp.coeFn_const 2 (volume.restrict D) (1 : ℝ)
  have hf_ne : f ≠ 0 :=
    lp_const_ne_zero (blueprintRect.isOpen.measure_pos volume hne) one_ne_zero hf_ae
  let u5 : TauCeti.W1p volume blueprintRect 2 :=
    TauCeti.W1p.const (mu := volume) (Omega := blueprintRect) (p := 2) 5
  let uOut : Lp ℝ 2 ((μHE[Module.finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
      (frontier D)) :=
    TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u5
  have hu5_ae : TauCeti.W1p.value u5 =ᵐ[volume.restrict D] fun _ ↦ (5 : ℝ) := by
    dsimp only [u5]
    rw [TauCeti.W1p.value_const]
    exact Lp.coeFn_const 2 (volume.restrict D) (5 : ℝ)
  have huOut_ae : (uOut : WithLp 2 (ℝ × ℝ) → ℝ) =ᵐ[
      (μHE[Module.finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict (frontier D)]
        fun _ ↦ (5 : ℝ) :=
    TauCeti.W1p.frontierTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top hΩ hb
      continuousOn_const hu5_ae
  have hpos_bd := (TauCeti.frontier_nonempty_and_euclideanHausdorffMeasure_pos hΩ hb hne).2
  have huOut_ne : uOut ≠ 0 := lp_const_ne_zero hpos_bd (by norm_num) huOut_ae
  have hκ_nonconst : ∃ x ∈ D, ∃ y ∈ D, κ x ≠ κ y := by
    let x0 : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1 / 2, 1 / 2)
    let y0 : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (3 / 2, 1 / 2)
    have hx0 : x0 ∈ D := by
      dsimp only [D]
      rw [SetLike.mem_coe, mem_blueprintRect_iff]
      norm_num [x0]
    have hy0 : y0 ∈ D := by
      dsimp only [D]
      rw [SetLike.mem_coe, mem_blueprintRect_iff]
      norm_num [y0]
    refine ⟨x0, hx0, y0, hy0, fun heq ↦ ?_⟩
    have hx_norm : ‖x0‖ ^ 2 = (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [x0]
    have hy_norm : ‖y0‖ ^ 2 = (3 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [y0]
    dsimp only [κ] at heq
    rw [hx_norm, hy_norm] at heq
    norm_num at heq
  obtain ⟨u, hu_sol, hu_uniq⟩ := hpr f uOut
  exact ⟨hinf, hκ_nonconst, L, hΩ, f, uOut, hf_ne, huOut_ne, hcoerc,
    fun v ↦ ⟨quadMisfitObjective_ge_one (by norm_num) (fun _ ↦ by norm_num) μd μ D ud (ι v),
      quadMisfitObjective_eq_quadraticObjective ι σd σ μd μ D ud v⟩,
    u, hu_sol, hu_uniq, hdu (quadMisfitLinear ι σd D ud) (quadMisfitBilinear ι σd D) u⟩

end ConcreteWitness

end Papers.arxiv_2105_01433
