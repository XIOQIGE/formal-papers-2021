module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Iman Shames, "Nonuniform
   Observability for Moving Horizon Estimation and Stability with Respect to Additive
   Perturbation", arXiv:2104.12328, https://arxiv.org/abs/2104.12328, DOI:
   https://doi.org/10.1137/22m1475132. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2104_12328.ControlFlow

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.ODE.Caratheodory
import TauCeti.Analysis.ODE.Gronwall

/-!
# Banach `Lp ∞` Nemytskii, Primitive, and Linear Carathéodory Operators

Develops the Banach-space `Lp ∞` operator calculus underlying smooth variational and process-noise
perturbation theory for Carathéodory controlled differential equations (`arXiv:2104.12328`,
Sections 4.2–4.4 and Appendices A, C, F):

1. **Interval primitive and path-evaluation operators (`MHE.primCLM`, `MHE.evalPathCLM`)**:
   continuous linear maps between `Lp E ∞ (volume.restrict (Icc a b))` and `C(Icc a b, E)` with
   sharp operator-norm bounds.
2. **Smooth Nemytskii composition (`MHE.nemLp`, `MHE.contDiff_nemLp`)**:
   `C^m` smoothness (`m : ℕ`) of `(γ ↦ (τ ↦ g(γ τ, u τ)))` from `C(Icc a b, E₁)` into
   `Lp F ∞ (volume.restrict (Icc a b))` for piecewise-continuous control inputs `u`.
3. **Carathéodory linear Picard isomorphism (`MHE.picardLinearEquiv`)**:
   invertibility of `I - primCLM ∘ evalPathCLM M` on `C(Icc a b, E)` with quantitative Grönwall
   inverse norm bounds.

## Main declarations

* `MHE.ae_norm_le_lp_top`, `MHE.norm_lp_top_le_of_ae`, `MHE.integrableOn_lp_top`,
  `MHE.continuous_primitive_lp_top`, `MHE.primCLM`, `MHE.primCLM_apply`, `MHE.norm_primCLM_le`.
* `MHE.memLp_evalPath`, `MHE.evalPathCLM`, `MHE.evalPathCLM_coeFn_ae`, `MHE.norm_evalPathCLM_le`,
  `MHE.primCLM_evalPathCLM_apply`.
* `MHE.memLp_nemLp`, `MHE.nemLp`, `MHE.nemLp_coeFn_ae`, `MHE.norm_nemLp_le_of_forall`,
  `MHE.hasFDerivAt_nemLp`, `MHE.contDiff_nemLp`.
* `MHE.norm_le_mul_exp_of_eq_add_primCLM`, `MHE.picardLinear_bijective`, `MHE.picardLinearEquiv`,
  `MHE.picardLinearEquiv_apply`, `MHE.picardLinearIsInvertible`,
  `MHE.norm_picardLinearEquiv_symm_apply_le`.

## Source correspondence

- `ex_article.tex`, Sections 4.2–4.4 and Appendices A, C, F
  (`\label{lem:regular_bound_diff}`, `\label{lem:diff_process_noise}`, `\label{lem:1_2_diff_l}`,
  `\label{lem:xi_v_diff_l_perturbed}`).

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal

namespace Papers.arxiv_2104_12328.MHE

/-! ## 1. Banach `Lp ∞` Nemytskii, Primitive, and Linear Carathéodory Operators -/

section BanachOperators

/-- Almost-everywhere norm bound `‖v τ‖ ≤ ‖v‖` for `v ∈ Lp E ∞ μ`. -/
theorem ae_norm_le_lp_top {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (v : Lp E ∞ μ) : ∀ᵐ τ ∂μ, ‖v τ‖ ≤ ‖v‖ := by
  have hae : ∀ᵐ τ ∂μ, ‖v τ‖ₑ ≤ eLpNormEssSup v μ := ae_le_eLpNormEssSup
  have heq : eLpNormEssSup v μ = ENNReal.ofReal ‖v‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v),
      eLpNorm_exponent_top (Lp.aestronglyMeasurable v)]
  filter_upwards [hae] with τ hτ
  rw [heq, ← eNorm_norm, Real.eNorm_of_nonneg (norm_nonneg _)] at hτ
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg v)).mp hτ

/-- Essential-supremum `Lp ∞` norm bound from an almost-everywhere pointwise bound. -/
theorem norm_lp_top_le_of_ae {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (v : Lp E ∞ μ) {C : ℝ} (hC : 0 ≤ C) (hae : ∀ᵐ τ ∂μ, ‖v τ‖ ≤ C) :
    ‖v‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable v)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hae)).trans_eq
    (ENNReal.toReal_ofReal hC)

/-- Every element of `Lp E ∞ (volume.restrict (Icc a b))` is Bochner integrable on `Icc a b`. -/
theorem integrableOn_lp_top {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    (v : Lp E ∞ (volume.restrict (Icc a b))) : IntegrableOn v (Icc a b) volume :=
  MemLp.integrable le_top (Lp.memLp v)

/-- Continuity of the interval primitive `s ↦ ∫ τ in a..s.1, v τ` on `Icc a b` for any
`v ∈ Lp E ∞ (volume.restrict (Icc a b))`. -/
theorem continuous_primitive_lp_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) (v : Lp E ∞ (volume.restrict (Icc a b))) :
    Continuous (fun s : Icc a b ↦ ∫ τ in a..s.1, v τ) := by
  have hint : IntegrableOn v (uIcc a b) volume := by
    rw [uIcc_of_le hab]; exact integrableOn_lp_top v
  have hcont : ContinuousOn (fun x ↦ ∫ τ in a..x, v τ) (Icc a b) := by
    simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hint
  exact hcont.comp_continuous continuous_subtype_val Subtype.prop

/-- Interval primitive operator mapping `v ∈ Lp E ∞ (volume.restrict (Icc a b))` to the continuous
curve `s ↦ ∫ τ in a..s, v τ` in `C(Icc a b, E)`. -/
noncomputable def primCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) :
    Lp E ∞ (volume.restrict (Icc a b)) →L[ℝ] C(Icc a b, E) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨fun s ↦ ∫ τ in a..s.1, v τ, continuous_primitive_lp_top hab v⟩
      map_add' := fun v₁ v₂ ↦ by
        refine ContinuousMap.ext fun s ↦ ?_
        have hsub : uIoc a s.1 ⊆ Icc a b :=
          uIoc_of_le s.2.1 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right s.2.2)
        have hae : (⇑(v₁ + v₂) : ℝ → E) =ᵐ[volume.restrict (uIoc a s.1)] ⇑v₁ + ⇑v₂ :=
          ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_add v₁ v₂)
        have hi₁ : IntervalIntegrable v₁ volume a s.1 :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le s.2.1).mpr
            ((integrableOn_lp_top v₁).mono_set (Icc_subset_Icc_right s.2.2))
        have hi₂ : IntervalIntegrable v₂ volume a s.1 :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le s.2.1).mpr
            ((integrableOn_lp_top v₂).mono_set (Icc_subset_Icc_right s.2.2))
        change ∫ τ in a..s.1, (v₁ + v₂) τ = (∫ τ in a..s.1, v₁ τ) + ∫ τ in a..s.1, v₂ τ
        rw [intervalIntegral.integral_congr_ae_restrict hae]
        exact intervalIntegral.integral_add hi₁ hi₂
      map_smul' := fun c v ↦ by
        refine ContinuousMap.ext fun s ↦ ?_
        have hsub : uIoc a s.1 ⊆ Icc a b :=
          uIoc_of_le s.2.1 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right s.2.2)
        have hae : (⇑(c • v) : ℝ → E) =ᵐ[volume.restrict (uIoc a s.1)] c • ⇑v :=
          ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_smul c v)
        change ∫ τ in a..s.1, (c • v) τ = c • ∫ τ in a..s.1, v τ
        rw [intervalIntegral.integral_congr_ae_restrict hae]
        exact intervalIntegral.integral_smul c v }
    (b - a)
    fun v ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (sub_nonneg.mpr hab) (norm_nonneg v))]
      intro s
      have hsub : uIoc a s.1 ⊆ Icc a b :=
        uIoc_of_le s.2.1 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right s.2.2)
      have hae : ∀ᵐ τ ∂volume, τ ∈ uIoc a s.1 → ‖v τ‖ ≤ ‖v‖ :=
        ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset hsub (ae_norm_le_lp_top v))
      calc
        ‖∫ τ in a..s.1, v τ‖ ≤ ‖v‖ * |s.1 - a| :=
          intervalIntegral.norm_integral_le_of_norm_le_const_ae hae
        _ = (s.1 - a) * ‖v‖ := by rw [abs_of_nonneg (sub_nonneg.mpr s.2.1), mul_comm]
        _ ≤ (b - a) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (sub_le_sub_right s.2.2 a) (norm_nonneg v)

theorem primCLM_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) (v : Lp E ∞ (volume.restrict (Icc a b))) :
    primCLM E hab v = ⟨fun s ↦ ∫ τ in a..s.1, v τ, continuous_primitive_lp_top hab v⟩ := rfl

@[simp, grind =] theorem primCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) (v : Lp E ∞ (volume.restrict (Icc a b)))
    (s : Icc a b) : primCLM E hab v s = ∫ τ in a..s.1, v τ := rfl

/-- Supremum-norm bound on the interval primitive `primCLM`: `‖primCLM E hab v‖ ≤ (b - a) * ‖v‖`. -/
theorem norm_primCLM_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) (v : Lp E ∞ (volume.restrict (Icc a b))) :
    ‖primCLM E hab v‖ ≤ (b - a) * ‖v‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (sub_nonneg.mpr hab) (norm_nonneg v))]
  intro s
  have hsub : uIoc a s.1 ⊆ Icc a b :=
    uIoc_of_le s.2.1 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right s.2.2)
  have hae : ∀ᵐ τ ∂volume, τ ∈ uIoc a s.1 → ‖v τ‖ ≤ ‖v‖ :=
    ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset hsub (ae_norm_le_lp_top v))
  calc
    ‖primCLM E hab v s‖ ≤ ‖v‖ * |s.1 - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const_ae hae
    _ = (s.1 - a) * ‖v‖ := by rw [abs_of_nonneg (sub_nonneg.mpr s.2.1), mul_comm]
    _ ≤ (b - a) * ‖v‖ := mul_le_mul_of_nonneg_right (sub_le_sub_right s.2.2 a) (norm_nonneg v)

/-- Membership in `Lp F ∞ (volume.restrict (Icc a b))` for pointwise operator-path evaluation
`τ ↦ M τ (IccExtend hab δγ τ)`. -/
theorem memLp_evalPath {E₁ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} (hab : a ≤ b)
    (M : Lp (E₁ →L[ℝ] F) ∞ (volume.restrict (Icc a b))) (δγ : C(Icc a b, E₁)) :
    MemLp (fun τ ↦ M τ (IccExtend hab δγ τ)) ∞ (volume.restrict (Icc a b)) := by
  have hmeas : AEStronglyMeasurable (fun τ ↦ M τ (IccExtend hab δγ τ))
      (volume.restrict (Icc a b)) :=
    (ContinuousLinearMap.id ℝ (E₁ →L[ℝ] F)).aestronglyMeasurable_comp₂
      (Lp.aestronglyMeasurable M) δγ.continuous.Icc_extend'.aestronglyMeasurable
  refine memLp_top_of_bound hmeas (‖M‖ * ‖δγ‖) ?_
  filter_upwards [ae_norm_le_lp_top M, ae_restrict_mem measurableSet_Icc] with τ hM hτ
  rw [IccExtend_of_mem hab δγ hτ]
  exact (M τ).le_opNorm (δγ ⟨τ, hτ⟩) |>.trans
    (mul_le_mul hM (ContinuousMap.norm_coe_le_norm δγ ⟨τ, hτ⟩) (norm_nonneg _) (norm_nonneg M))

/-- Continuous bilinear path-evaluation operator pairing an essentially bounded operator family
`M ∈ Lp (E₁ →L[ℝ] F) ∞ (volume.restrict (Icc a b))` with a continuous path `δγ ∈ C(Icc a b, E₁)`
to produce `τ ↦ M τ (IccExtend hab δγ τ)` in `Lp F ∞ (volume.restrict (Icc a b))`. -/
noncomputable def evalPathCLM (E₁ F : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} (hab : a ≤ b) :
    Lp (E₁ →L[ℝ] F) ∞ (volume.restrict (Icc a b)) →L[ℝ]
      (C(Icc a b, E₁) →L[ℝ] Lp F ∞ (volume.restrict (Icc a b))) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun M δγ ↦ (memLp_evalPath hab M δγ).toLp (fun τ ↦ M τ (IccExtend hab δγ τ)))
      (fun M₁ M₂ δγ ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_evalPath hab (M₁ + M₂) δγ).coeFn_toLp,
          Lp.coeFn_add ((memLp_evalPath hab M₁ δγ).toLp _) ((memLp_evalPath hab M₂ δγ).toLp _),
          (memLp_evalPath hab M₁ δγ).coeFn_toLp, (memLp_evalPath hab M₂ δγ).coeFn_toLp,
          Lp.coeFn_add M₁ M₂] with τ h12 hadd h1 h2 hM
        have hMτ : (M₁ + M₂) τ = M₁ τ + M₂ τ := hM
        rw [h12, hadd, Pi.add_apply, h1, h2, hMτ, add_apply])
      (fun c M δγ ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_evalPath hab (c • M) δγ).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_evalPath hab M δγ).toLp _),
          (memLp_evalPath hab M δγ).coeFn_toLp, Lp.coeFn_smul c M] with τ hcm hsm h1 hM
        have hMτ : (c • M) τ = c • M τ := hM
        rw [hcm, hsm, Pi.smul_apply, h1, hMτ, smul_apply])
      (fun M δγ₁ δγ₂ ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_evalPath hab M (δγ₁ + δγ₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_evalPath hab M δγ₁).toLp _) ((memLp_evalPath hab M δγ₂).toLp _),
          (memLp_evalPath hab M δγ₁).coeFn_toLp, (memLp_evalPath hab M δγ₂).coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with τ h12 hadd h1 h2 hτ
        have hext : IccExtend hab (δγ₁ + δγ₂ : C(Icc a b, E₁)) τ =
            δγ₁ ⟨τ, hτ⟩ + δγ₂ ⟨τ, hτ⟩ := IccExtend_of_mem hab (δγ₁ + δγ₂) hτ
        rw [h12, hadd, Pi.add_apply, h1, h2, hext, IccExtend_of_mem hab δγ₁ hτ,
          IccExtend_of_mem hab δγ₂ hτ, map_add])
      (fun c M δγ ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_evalPath hab M (c • δγ)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_evalPath hab M δγ).toLp _),
          (memLp_evalPath hab M δγ).coeFn_toLp, ae_restrict_mem measurableSet_Icc]
          with τ hcm hsm h1 hτ
        have hext : IccExtend hab (c • δγ : C(Icc a b, E₁)) τ = c • δγ ⟨τ, hτ⟩ :=
          IccExtend_of_mem hab (c • δγ) hτ
        rw [hcm, hsm, Pi.smul_apply, h1, hext, IccExtend_of_mem hab δγ hτ, map_smul]))
    1
    fun M δγ ↦ by
      rw [one_mul]
      refine norm_lp_top_le_of_ae ((memLp_evalPath hab M δγ).toLp _)
        (mul_nonneg (norm_nonneg M) (norm_nonneg δγ)) ?_
      filter_upwards [(memLp_evalPath hab M δγ).coeFn_toLp, ae_norm_le_lp_top M,
        ae_restrict_mem measurableSet_Icc] with τ hcoe hM hτ
      rw [hcoe, IccExtend_of_mem hab δγ hτ]
      exact (M τ).le_opNorm (δγ ⟨τ, hτ⟩) |>.trans
        (mul_le_mul hM (ContinuousMap.norm_coe_le_norm δγ ⟨τ, hτ⟩) (norm_nonneg _) (norm_nonneg M))

theorem evalPathCLM_def (E₁ F : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} (hab : a ≤ b)
    (M : Lp (E₁ →L[ℝ] F) ∞ (volume.restrict (Icc a b))) (δγ : C(Icc a b, E₁)) :
    evalPathCLM E₁ F hab M δγ =
      (memLp_evalPath hab M δγ).toLp (fun τ ↦ M τ (IccExtend hab δγ τ)) := rfl

/-- Almost-everywhere pointwise evaluation law for `evalPathCLM`. -/
theorem evalPathCLM_coeFn_ae {E₁ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} (hab : a ≤ b)
    (M : Lp (E₁ →L[ℝ] F) ∞ (volume.restrict (Icc a b))) (δγ : C(Icc a b, E₁)) :
    ⇑(evalPathCLM E₁ F hab M δγ) =ᵐ[volume.restrict (Icc a b)]
      fun τ ↦ M τ (IccExtend hab δγ τ) :=
  (memLp_evalPath hab M δγ).coeFn_toLp

/-- Submultiplicative norm bound `‖evalPathCLM E₁ F hab M δγ‖ ≤ ‖M‖ * ‖δγ‖`. -/
theorem norm_evalPathCLM_le {E₁ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} (hab : a ≤ b)
    (M : Lp (E₁ →L[ℝ] F) ∞ (volume.restrict (Icc a b))) (δγ : C(Icc a b, E₁)) :
    ‖evalPathCLM E₁ F hab M δγ‖ ≤ ‖M‖ * ‖δγ‖ := by
  refine norm_lp_top_le_of_ae (evalPathCLM E₁ F hab M δγ)
    (mul_nonneg (norm_nonneg M) (norm_nonneg δγ)) ?_
  filter_upwards [evalPathCLM_coeFn_ae hab M δγ, ae_norm_le_lp_top M,
    ae_restrict_mem measurableSet_Icc] with τ hcoe hM hτ
  rw [hcoe, IccExtend_of_mem hab δγ hτ]
  exact (M τ).le_opNorm (δγ ⟨τ, hτ⟩) |>.trans
    (mul_le_mul hM (ContinuousMap.norm_coe_le_norm δγ ⟨τ, hτ⟩) (norm_nonneg _) (norm_nonneg M))

/-- Membership in `Lp F ∞ (volume.restrict (Icc a b))` for Nemytskii compositions
`τ ↦ g (IccExtend hab γ τ, u τ)` along a piecewise-continuous input `u`. -/
theorem memLp_nemLp {n_u : ℕ} {E₁ F : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup F]
    {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {a b : ℝ} {g : E₁ × EuclideanSpace ℝ (Fin n_u) → F}
    (hu : IsPiecewiseContinuousInput u U) (ha : 0 ≤ a) (hab : a ≤ b) (hg : Continuous g)
    (γ : C(Icc a b, E₁)) :
    MemLp (fun τ ↦ g (IccExtend hab γ τ, u τ)) ∞ (volume.restrict (Icc a b)) := by
  obtain ⟨C, _, hC⟩ := hu.bddAbove_norm_comp_Icc ha hab γ.continuous.Icc_extend'.continuousOn hg
  have hmeas : AEStronglyMeasurable (fun τ ↦ g (IccExtend hab γ τ, u τ))
      (volume.restrict (Icc a b)) :=
    hg.comp_aestronglyMeasurable
      (γ.continuous.Icc_extend'.aestronglyMeasurable.prodMk (hu.aestronglyMeasurableOn_Icc ha hab))
  refine memLp_top_of_bound hmeas C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ using hC τ hτ

/-- Nemytskii superposition operator mapping a continuous curve `γ ∈ C(Icc a b, E₁)` to the
`Lp ∞` equivalence class of `τ ↦ g (IccExtend hab γ τ, u τ)` along a piecewise-continuous input
trajectory `u`. -/
noncomputable def nemLp {n_u : ℕ} {E₁ F : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup F]
    {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {a b : ℝ} {g : E₁ × EuclideanSpace ℝ (Fin n_u) → F}
    (hu : IsPiecewiseContinuousInput u U) (ha : 0 ≤ a) (hab : a ≤ b) (hg : Continuous g)
    (γ : C(Icc a b, E₁)) : Lp F ∞ (volume.restrict (Icc a b)) :=
  (memLp_nemLp hu ha hab hg γ).toLp (fun τ ↦ g (IccExtend hab γ τ, u τ))

theorem nemLp_def {n_u : ℕ} {E₁ F : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup F]
    {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {a b : ℝ} {g : E₁ × EuclideanSpace ℝ (Fin n_u) → F}
    (hu : IsPiecewiseContinuousInput u U) (ha : 0 ≤ a) (hab : a ≤ b) (hg : Continuous g)
    (γ : C(Icc a b, E₁)) :
    nemLp hu ha hab hg γ =
      (memLp_nemLp hu ha hab hg γ).toLp (fun τ ↦ g (IccExtend hab γ τ, u τ)) := rfl

/-- Almost-everywhere pointwise specification for the Nemytskii operator `nemLp`. -/
theorem nemLp_coeFn_ae {n_u : ℕ} {E₁ F : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup F]
    {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {a b : ℝ} {g : E₁ × EuclideanSpace ℝ (Fin n_u) → F}
    (hu : IsPiecewiseContinuousInput u U) (ha : 0 ≤ a) (hab : a ≤ b) (hg : Continuous g)
    (γ : C(Icc a b, E₁)) :
    ⇑(nemLp hu ha hab hg γ) =ᵐ[volume.restrict (Icc a b)]
      fun τ ↦ g (IccExtend hab γ τ, u τ) :=
  (memLp_nemLp hu ha hab hg γ).coeFn_toLp

/-- Supremum-norm bound on `nemLp` from a pointwise bound along `(γ s, u s)` on `[a, b]`. -/
theorem norm_nemLp_le_of_forall {n_u : ℕ} {E₁ F : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup F]
    {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {a b C : ℝ} {g : E₁ × EuclideanSpace ℝ (Fin n_u) → F}
    (hu : IsPiecewiseContinuousInput u U) (ha : 0 ≤ a) (hab : a ≤ b) (hg : Continuous g)
    (γ : C(Icc a b, E₁)) (hC : 0 ≤ C) (hbound : ∀ s : Icc a b, ‖g (γ s, u s.1)‖ ≤ C) :
    ‖nemLp hu ha hab hg γ‖ ≤ C := by
  refine norm_lp_top_le_of_ae (nemLp hu ha hab hg γ) hC ?_
  filter_upwards [nemLp_coeFn_ae hu ha hab hg γ, ae_restrict_mem measurableSet_Icc] with τ hcoe hτ
  rw [hcoe, IccExtend_of_mem hab γ hτ]
  exact hbound ⟨τ, hτ⟩

private lemma continuous_nemLp {n_u : ℕ} {E₁ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [NormedAddCommGroup F]
    {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {a b : ℝ} {g : E₁ × EuclideanSpace ℝ (Fin n_u) → F}
    (hu : IsPiecewiseContinuousInput u U) (ha : 0 ≤ a) (hab : a ≤ b) (hg : Continuous g) :
    Continuous (nemLp hu ha hab hg) := by
  rw [continuous_iff_continuousAt]
  intro γ₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨Ru, _, hRu⟩ := hu.bddAbove_norm_Icc ha hab
  have hK : IsCompact (closedBall (0 : E₁) (‖γ₀‖ + 1) ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin n_u)) Ru) :=
    (ProperSpace.isCompact_closedBall 0 (‖γ₀‖ + 1)).prod (isCompact_closedBall 0 Ru)
  obtain ⟨δ, hδ, hmod⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hg.continuousOn)
      (ε / 2) (half_pos hε)
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun γ hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have hle : ‖nemLp hu ha hab hg γ - nemLp hu ha hab hg γ₀‖ ≤ ε / 2 := by
    refine norm_lp_top_le_of_ae (nemLp hu ha hab hg γ - nemLp hu ha hab hg γ₀)
      (half_pos hε).le ?_
    filter_upwards [Lp.coeFn_sub (nemLp hu ha hab hg γ) (nemLp hu ha hab hg γ₀),
      nemLp_coeFn_ae hu ha hab hg γ, nemLp_coeFn_ae hu ha hab hg γ₀,
      ae_restrict_mem measurableSet_Icc] with τ hsub h1 h2 hτ
    rw [hsub, Pi.sub_apply, h1, h2, IccExtend_of_mem hab γ hτ, IccExtend_of_mem hab γ₀ hτ]
    have hγ₀_mem : γ₀ ⟨τ, hτ⟩ ∈ closedBall (0 : E₁) (‖γ₀‖ + 1) := by
      rw [mem_closedBall_zero_iff]; linarith [ContinuousMap.norm_coe_le_norm γ₀ ⟨τ, hτ⟩]
    have hdiff_lt1 : ‖(γ - γ₀) ⟨τ, hτ⟩‖ < 1 :=
      (ContinuousMap.norm_coe_le_norm (γ - γ₀) ⟨τ, hτ⟩).trans_lt
        (hdist.trans_le (min_le_left _ _))
    have hγ_mem : γ ⟨τ, hτ⟩ ∈ closedBall (0 : E₁) (‖γ₀‖ + 1) := by
      rw [mem_closedBall_zero_iff]
      have htri : ‖γ ⟨τ, hτ⟩‖ ≤ ‖γ₀ ⟨τ, hτ⟩‖ + ‖(γ - γ₀) ⟨τ, hτ⟩‖ := by
        simpa [ContinuousMap.sub_apply] using norm_add_le (γ₀ ⟨τ, hτ⟩) (γ ⟨τ, hτ⟩ - γ₀ ⟨τ, hτ⟩)
      linarith [ContinuousMap.norm_coe_le_norm γ₀ ⟨τ, hτ⟩]
    have hu_mem : u τ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n_u)) Ru := by
      simpa only [mem_closedBall_zero_iff] using hRu τ hτ
    have hp_dist : dist (γ ⟨τ, hτ⟩, u τ) (γ₀ ⟨τ, hτ⟩, u τ) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
      exact (ContinuousMap.norm_coe_le_norm (γ - γ₀) ⟨τ, hτ⟩).trans_lt
        (hdist.trans_le (min_le_right _ _))
    rw [← dist_eq_norm]
    exact (hmod (γ ⟨τ, hτ⟩, u τ) ⟨hγ_mem, hu_mem⟩ (γ₀ ⟨τ, hτ⟩, u τ) ⟨hγ₀_mem, hu_mem⟩ hp_dist).le
  linarith

/-- Fréchet differentiability of the Nemytskii operator `nemLp` when `g` is `C¹` and `E₁` is
finite-dimensional: its derivative at `γ` is `evalPathCLM` applied to `nemLp` of the state-partial
derivative `(x, w) ↦ (fderiv ℝ g (x, w)).comp (.inl ℝ E₁ _)`. -/
theorem hasFDerivAt_nemLp {n_u : ℕ} {E₁ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {a b : ℝ} {g : E₁ × EuclideanSpace ℝ (Fin n_u) → F}
    (hu : IsPiecewiseContinuousInput u U) (ha : 0 ≤ a) (hab : a ≤ b) (hg : ContDiff ℝ 1 g)
    (γ : C(Icc a b, E₁)) :
    HasFDerivAt (nemLp hu ha hab hg.continuous)
      (evalPathCLM E₁ F hab
        (nemLp hu ha hab
          (((ContinuousLinearMap.compL ℝ E₁ (E₁ × EuclideanSpace ℝ (Fin n_u)) F).flip
            (.inl ℝ E₁ _)).continuous.comp (hg.continuous_fderiv one_ne_zero)) γ))
      γ := by
  let L_inl := ((ContinuousLinearMap.compL ℝ E₁ (E₁ × EuclideanSpace ℝ (Fin n_u)) F).flip
    (.inl ℝ E₁ _))
  let g₁ : E₁ × EuclideanSpace ℝ (Fin n_u) → (E₁ →L[ℝ] F) := fun p ↦ L_inl (fderiv ℝ g p)
  have hg₁_cont : Continuous g₁ := L_inl.continuous.comp (hg.continuous_fderiv one_ne_zero)
  change HasFDerivAt (nemLp hu ha hab hg.continuous)
    (evalPathCLM E₁ F hab (nemLp hu ha hab hg₁_cont γ)) γ
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨Ru, _, hRu⟩ := hu.bddAbove_norm_Icc ha hab
  have hK : IsCompact (closedBall (0 : E₁) (‖γ‖ + 1) ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin n_u)) Ru) :=
    (ProperSpace.isCompact_closedBall 0 (‖γ‖ + 1)).prod (isCompact_closedBall 0 Ru)
  obtain ⟨δ, hδ, hmod⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hg₁_cont.continuousOn)
      ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : C(Icc a b, E₁)) (lt_min zero_lt_one hδ)] with δγ hδγ
  rw [mem_ball_zero_iff] at hδγ
  refine norm_lp_top_le_of_ae
    (nemLp hu ha hab hg.continuous (γ + δγ) - nemLp hu ha hab hg.continuous γ -
      evalPathCLM E₁ F hab (nemLp hu ha hab hg₁_cont γ) δγ)
    (mul_nonneg hε.le (norm_nonneg δγ)) ?_
  filter_upwards [Lp.coeFn_sub (nemLp hu ha hab hg.continuous (γ + δγ) -
      nemLp hu ha hab hg.continuous γ)
      (evalPathCLM E₁ F hab (nemLp hu ha hab hg₁_cont γ) δγ),
    Lp.coeFn_sub (nemLp hu ha hab hg.continuous (γ + δγ)) (nemLp hu ha hab hg.continuous γ),
    nemLp_coeFn_ae hu ha hab hg.continuous (γ + δγ), nemLp_coeFn_ae hu ha hab hg.continuous γ,
    evalPathCLM_coeFn_ae hab (nemLp hu ha hab hg₁_cont γ) δγ,
    nemLp_coeFn_ae hu ha hab hg₁_cont γ, ae_restrict_mem measurableSet_Icc]
    with τ hsub1 hsub2 hc1 hc0 hev hcg₁ hτ
  have hext_add : IccExtend hab (γ + δγ : C(Icc a b, E₁)) τ = γ ⟨τ, hτ⟩ + δγ ⟨τ, hτ⟩ :=
    IccExtend_of_mem hab (γ + δγ) hτ
  rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hc1, hc0, hev, hcg₁, hext_add,
    IccExtend_of_mem hab γ hτ, IccExtend_of_mem hab δγ hτ]
  let x₀ := γ ⟨τ, hτ⟩
  let v := δγ ⟨τ, hτ⟩
  have hx₀_mem : x₀ ∈ closedBall (0 : E₁) (‖γ‖ + 1) := by
    rw [mem_closedBall_zero_iff]; linarith [ContinuousMap.norm_coe_le_norm γ ⟨τ, hτ⟩]
  have hv_lt1 : ‖v‖ < 1 :=
    (ContinuousMap.norm_coe_le_norm δγ ⟨τ, hτ⟩).trans_lt (hδγ.trans_le (min_le_left _ _))
  have hx₁_mem : x₀ + v ∈ closedBall (0 : E₁) (‖γ‖ + 1) := by
    rw [mem_closedBall_zero_iff]
    linarith [norm_add_le x₀ v, ContinuousMap.norm_coe_le_norm γ ⟨τ, hτ⟩]
  have hseg_sub : segment ℝ x₀ (x₀ + v) ⊆ closedBall (0 : E₁) (‖γ‖ + 1) :=
    (convex_closedBall 0 (‖γ‖ + 1)).segment_subset hx₀_mem hx₁_mem
  have hu_mem : u τ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n_u)) Ru := by
    simpa only [mem_closedBall_zero_iff] using hRu τ hτ
  have hderiv : ∀ z ∈ segment ℝ x₀ (x₀ + v),
      HasFDerivWithinAt (fun x ↦ g (x, u τ)) (g₁ (z, u τ)) (segment ℝ x₀ (x₀ + v)) z := fun z _ ↦
    ((hg.differentiable one_ne_zero (z, u τ)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (u τ) z))).hasFDerivWithinAt
  have hbound : ∀ z ∈ segment ℝ x₀ (x₀ + v), ‖g₁ (z, u τ) - g₁ (x₀, u τ)‖ ≤ ε := fun z hz ↦ by
    have hz_dist : dist z x₀ < δ := by
      rw [segment_eq_image] at hz
      obtain ⟨θ, hθ, rfl⟩ := hz
      have hsub_z : (1 - θ) • x₀ + θ • (x₀ + v) - x₀ = θ • v := by module
      rw [dist_eq_norm, hsub_z, norm_smul, Real.norm_of_nonneg hθ.1]
      calc
        θ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg v)
        _ = ‖v‖ := one_mul _
        _ ≤ ‖δγ‖ := ContinuousMap.norm_coe_le_norm δγ ⟨τ, hτ⟩
        _ < δ := hδγ.trans_le (min_le_right _ _)
    have hp_dist : dist (z, u τ) (x₀, u τ) < δ := by
      rwa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    rw [← dist_eq_norm]
    exact (hmod (z, u τ) ⟨hseg_sub hz, hu_mem⟩ (x₀, u τ) ⟨hx₀_mem, hu_mem⟩ hp_dist).le
  have hmvt := (convex_segment x₀ (x₀ + v)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    hderiv hbound (left_mem_segment ℝ x₀ (x₀ + v)) (right_mem_segment ℝ x₀ (x₀ + v))
  rw [add_sub_cancel_left] at hmvt
  exact hmvt.trans (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm δγ ⟨τ, hτ⟩) hε.le)

/-- `C^m` smoothness of the Nemytskii operator `nemLp` on `C(Icc a b, E₁)` whenever `g` is `C^m`
and `E₁` is finite-dimensional. -/
theorem contDiff_nemLp.{u} {n_u m : ℕ} {E₁ F : Type u}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {U : Set (EuclideanSpace ℝ (Fin n_u))}
    {a b : ℝ} {g : E₁ × EuclideanSpace ℝ (Fin n_u) → F}
    (hu : IsPiecewiseContinuousInput u U) (ha : 0 ≤ a) (hab : a ≤ b) (hg : ContDiff ℝ m g) :
    ContDiff ℝ m (nemLp hu ha hab hg.continuous) := by
  induction m generalizing F with
  | zero => exact contDiff_zero.mpr (continuous_nemLp hu ha hab hg.continuous)
  | succ m ih =>
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.le_add_left 1 m)
    let L_inl := ((ContinuousLinearMap.compL ℝ E₁ (E₁ × EuclideanSpace ℝ (Fin n_u)) F).flip
      (.inl ℝ E₁ _))
    have hg_succ := contDiff_succ_iff_fderiv.mp
      (by exact_mod_cast hg : ContDiff ℝ ((m : ℕ∞ω) + 1) g)
    have hg₁ : ContDiff ℝ m (fun p ↦ L_inl (fderiv ℝ g p)) := L_inl.contDiff.comp hg_succ.2.2
    have hfd : ∀ γ, HasFDerivAt (nemLp hu ha hab hg.continuous)
        (evalPathCLM E₁ F hab (nemLp hu ha hab hg₁.continuous γ)) γ :=
      hasFDerivAt_nemLp hu ha hab hg1
    change ContDiff ℝ ((m : ℕ∞ω) + 1) (nemLp hu ha hab hg.continuous)
    rw [contDiff_succ_iff_fderiv]
    refine ⟨fun γ ↦ (hfd γ).differentiableAt, fun hω ↦ by simp at hω, ?_⟩
    rw [show fderiv ℝ (nemLp hu ha hab hg.continuous) =
      fun γ ↦ evalPathCLM E₁ F hab (nemLp hu ha hab hg₁.continuous γ) from
        funext fun γ ↦ (hfd γ).fderiv]
    exact (evalPathCLM E₁ F hab).contDiff.comp (ih hg₁)

/-- Pointwise integral evaluation of `primCLM E hab (evalPathCLM E E hab M δγ)`. -/
theorem primCLM_evalPathCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b)
    (M : Lp (E →L[ℝ] E) ∞ (volume.restrict (Icc a b))) (δγ : C(Icc a b, E)) (s : Icc a b) :
    primCLM E hab (evalPathCLM E E hab M δγ) s = ∫ τ in a..s.1, M τ (IccExtend hab δγ τ) := by
  have hsub : uIoc a s.1 ⊆ Icc a b :=
    uIoc_of_le s.2.1 ▸ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right s.2.2)
  exact intervalIntegral.integral_congr_ae_restrict
    (ae_restrict_of_ae_restrict_of_subset hsub (evalPathCLM_coeFn_ae hab M δγ))

/-- Quantitative Grönwall bound for linear Carathéodory integral equations in `C(Icc a b, E)`: if
`y = w + primCLM E hab (evalPathCLM E E hab M y)` and `‖M‖ ≤ σ` (`0 ≤ σ`), then
`‖y‖ ≤ ‖w‖ * exp (σ * (b - a))`. -/
theorem norm_le_mul_exp_of_eq_add_primCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b σ : ℝ} (hab : a ≤ b) (hσ : 0 ≤ σ)
    {M : Lp (E →L[ℝ] E) ∞ (volume.restrict (Icc a b))} (hM : ‖M‖ ≤ σ)
    {y w : C(Icc a b, E)} (hy : y = w + primCLM E hab (evalPathCLM E E hab M y)) :
    ‖y‖ ≤ ‖w‖ * Real.exp (σ * (b - a)) := by
  have hφ_cont : ContinuousOn (fun τ ↦ ‖IccExtend hab y τ‖) (Icc a b) :=
    y.continuous.Icc_extend'.continuousOn.norm
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hσ (c := ‖w‖) fun t ht ↦ ?_
  · rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg w) (Real.exp_nonneg _))]
    intro s
    have h1 := hgr s.1 s.2
    rw [IccExtend_of_mem hab y s.2] at h1
    have hexp : Real.exp (σ * (s.1 - a)) ≤ Real.exp (σ * (b - a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right s.2.2 a) hσ)
    exact h1.trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg w))
  · have hyt : IccExtend hab y t = w ⟨t, ht⟩ + ∫ τ in a..t, M τ (IccExtend hab y τ) := by
      rw [IccExtend_of_mem hab y ht]
      have happ := congr_arg (fun γ : C(Icc a b, E) ↦ γ ⟨t, ht⟩) hy
      simpa only [ContinuousMap.add_apply, primCLM_evalPathCLM_apply hab M y ⟨t, ht⟩] using happ
    have hsub : Ioc a t ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hint_rhs : IntervalIntegrable (fun τ ↦ σ * ‖IccExtend hab y τ‖) volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hφ_cont.const_mul σ).mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc
    have hbound_ae : ∀ᵐ τ ∂volume, τ ∈ Ioc a t →
        ‖M τ (IccExtend hab y τ)‖ ≤ σ * ‖IccExtend hab y τ‖ := by
      refine ae_imp_of_ae_restrict ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (ae_norm_le_lp_top M)] with τ hτ
      exact (M τ).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hτ.trans hM) (norm_nonneg _))
    rw [hyt]
    calc
      ‖w ⟨t, ht⟩ + ∫ τ in a..t, M τ (IccExtend hab y τ)‖
        ≤ ‖w ⟨t, ht⟩‖ + ‖∫ τ in a..t, M τ (IccExtend hab y τ)‖ := norm_add_le _ _
      _ ≤ ‖w‖ + ∫ τ in a..t, σ * ‖IccExtend hab y τ‖ :=
        add_le_add (ContinuousMap.norm_coe_le_norm w ⟨t, ht⟩)
          (intervalIntegral.norm_integral_le_of_norm_le ht.1 hbound_ae hint_rhs)
      _ = ‖w‖ + σ * ∫ τ in a..t, ‖IccExtend hab y τ‖ := by
        rw [intervalIntegral.integral_const_mul]

/-- Bijectivity of `I - primCLM ∘ evalPathCLM M` on `C(Icc a b, E)`, proved via Carathéodory
existence and uniqueness for linear integral equations. -/
theorem picardLinear_bijective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    (M : Lp (E →L[ℝ] E) ∞ (volume.restrict (Icc a b))) :
    Function.Bijective
      (ContinuousLinearMap.id ℝ C(Icc a b, E) - (primCLM E hab).comp (evalPathCLM E E hab M)) := by
  let L := ContinuousLinearMap.id ℝ C(Icc a b, E) - (primCLM E hab).comp (evalPathCLM E E hab M)
  have hM_meas : AEStronglyMeasurable M (volume.restrict (Ioo a b)) :=
    (Lp.aestronglyMeasurable M).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hM_bound : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖M t‖ ≤ ‖M‖ :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (ae_norm_le_lp_top M)
  refine ⟨fun γ₁ γ₂ h12 ↦ ?_, fun rhs ↦ ?_⟩
  · have hker : L (γ₁ - γ₂) = 0 := by rw [map_sub, h12, sub_self]
    have heq_add : γ₁ - γ₂ = 0 + primCLM E hab (evalPathCLM E E hab M (γ₁ - γ₂)) := by
      rw [zero_add]; exact sub_eq_zero.mp hker
    have hzero := norm_le_mul_exp_of_eq_add_primCLM hab (norm_nonneg M) le_rfl heq_add
    rwa [norm_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hzero
  · let F : ℝ → E := fun τ ↦ M τ (IccExtend hab rhs τ)
    have hF_int : IntegrableOn F (Ioo a b) volume :=
      ((integrableOn_lp_top (evalPathCLM E E hab M rhs)).congr_fun_ae
        (evalPathCLM_coeFn_ae hab M rhs)).mono_set Ioo_subset_Icc_self
    obtain ⟨η, hη_cont, _, hη_sol⟩ :=
      TauCeti.exists_continuousOn_eq_forall_mem_Icc_eq_picard hM_meas hM_bound hF_int 0
    let η_map : C(Icc a b, E) := ⟨(Icc a b).domRestrict η, hη_cont.domRestrict⟩
    refine ⟨η_map + rhs, ?_⟩
    have hprim_eq : primCLM E hab (evalPathCLM E E hab M (η_map + rhs)) = η_map := by
      refine ContinuousMap.ext fun s ↦ ?_
      rw [primCLM_evalPathCLM_apply]
      have hsol := hη_sol s.1 s.2
      rw [ODE.picard_apply, zero_add] at hsol
      change (∫ τ in a..s.1, M τ (IccExtend hab (η_map + rhs : C(Icc a b, E)) τ)) = η s.1
      rw [hsol]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le s.2.1] at hτ
      have hτ_mem : τ ∈ Icc a b := ⟨hτ.1, hτ.2.trans s.2.2⟩
      have hext : IccExtend hab (η_map + rhs : C(Icc a b, E)) τ = η τ + rhs ⟨τ, hτ_mem⟩ :=
        IccExtend_of_mem hab (η_map + rhs) hτ_mem
      rw [hext, map_add]
      congr 1
      change M τ (rhs ⟨τ, hτ_mem⟩) = M τ (IccExtend hab rhs τ)
      rw [IccExtend_of_mem hab rhs hτ_mem]
    change (η_map + rhs) - primCLM E hab (evalPathCLM E E hab M (η_map + rhs)) = rhs
    rw [hprim_eq, add_sub_cancel_left]

/-- Carathéodory linear Picard isomorphism `I - primCLM ∘ evalPathCLM M` on `C(Icc a b, E)` for an
arbitrary real Banach space `E` and `M ∈ Lp (E →L[ℝ] E) ∞ (volume.restrict (Icc a b))`. -/
noncomputable def picardLinearEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    (M : Lp (E →L[ℝ] E) ∞ (volume.restrict (Icc a b))) :
    C(Icc a b, E) ≃L[ℝ] C(Icc a b, E) :=
  ContinuousLinearEquiv.ofBijective
    (ContinuousLinearMap.id ℝ C(Icc a b, E) - (primCLM E hab).comp (evalPathCLM E E hab M))
    (LinearMap.ker_eq_bot.mpr (picardLinear_bijective hab M).1)
    (LinearMap.range_eq_top.mpr (picardLinear_bijective hab M).2)

theorem picardLinearEquiv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    (M : Lp (E →L[ℝ] E) ∞ (volume.restrict (Icc a b))) :
    (picardLinearEquiv hab M : C(Icc a b, E) →L[ℝ] C(Icc a b, E)) =
      ContinuousLinearMap.id ℝ C(Icc a b, E) - (primCLM E hab).comp (evalPathCLM E E hab M) :=
  ContinuousLinearEquiv.coe_ofBijective _ _ _

@[simp, grind =] theorem picardLinearEquiv_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    (M : Lp (E →L[ℝ] E) ∞ (volume.restrict (Icc a b))) (δγ : C(Icc a b, E)) :
    picardLinearEquiv hab M δγ = δγ - primCLM E hab (evalPathCLM E E hab M δγ) := by
  rw [← ContinuousLinearEquiv.coe_coe, picardLinearEquiv_def]; rfl

/-- Invertibility of `I - primCLM ∘ evalPathCLM M` on `C(Icc a b, E)`. -/
theorem picardLinearIsInvertible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    (M : Lp (E →L[ℝ] E) ∞ (volume.restrict (Icc a b))) :
    (ContinuousLinearMap.id ℝ C(Icc a b, E) -
      (primCLM E hab).comp (evalPathCLM E E hab M)).IsInvertible :=
  ⟨picardLinearEquiv hab M, (picardLinearEquiv_def hab M).symm⟩

/-- Quantitative Grönwall bound on the inverse of `picardLinearEquiv`:
`‖(picardLinearEquiv hab M).symm w‖ ≤ ‖w‖ * exp (‖M‖ * (b - a))`. -/
theorem norm_picardLinearEquiv_symm_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a ≤ b)
    (M : Lp (E →L[ℝ] E) ∞ (volume.restrict (Icc a b))) (w : C(Icc a b, E)) :
    ‖(picardLinearEquiv hab M).symm w‖ ≤ ‖w‖ * Real.exp (‖M‖ * (b - a)) := by
  have hy : picardLinearEquiv hab M ((picardLinearEquiv hab M).symm w) = w :=
    (picardLinearEquiv hab M).apply_symm_apply w
  rw [picardLinearEquiv_apply, sub_eq_iff_eq_add] at hy
  exact norm_le_mul_exp_of_eq_add_primCLM hab (norm_nonneg M) le_rfl hy

end BanachOperators

end Papers.arxiv_2104_12328.MHE
