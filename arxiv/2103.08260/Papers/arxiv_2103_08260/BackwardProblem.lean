module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter I. Kogut, Olha P. Kupenko, Günter
   Leugering, "On Boundary Exact Controllability of One-Dimensional Wave Equations with Weak and
   Strong Interior Degeneration", arXiv:2103.08260, https://arxiv.org/abs/2103.08260, DOI:
   https://doi.org/10.1002/mma.7811. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08260.Observability

/-!
# Dual Space `V⁻¹_a(Ω)` and the Backward Homogeneous Wave Problem (`Section 4`, `(5.3)`–`(5.7b)`)

This module formalizes the functional-analytic dual framework and the backward homogeneous problem
`(5.3)`–`(5.7b)` (`main.tex:1093-1095, 1125-1175`) of `arXiv:2103.08260`:
* Dual space `V⁻¹_a(Ω)` (`V1aDual V`), injective dense pivot embedding
  `L²(Ω) ↪ V⁻¹_a(Ω)` (`pivotCLM V`), and the isometric Riesz–Friedrichs elliptic isomorphism
  `A_a : V¹_{a,0}(Ω) ≃ₗᵢ[ℝ] V⁻¹_a(Ω)` (`ellipticDualIso V`) acting as `-(a y_x)_x` on `D(A_a)`
  (`main.tex:1093-1095`).
* Component injections `StateSpace.inlL`, `StateSpace.inrL` and group adjointness
  `(waveGroup V s)* = waveGroup V (-s)`.
* Backward homogeneous wave evolution `backwardOrbit V T W_T` solving `(5.3)`–`(5.7b)`, energy
  conservation and terminal energy formula `(5.5.2)` (`waveEnergy_backwardOrbit`), backward
  hidden-regularity traces `backwardTraceLeftCLM` and `backwardTraceRightCLM`, and backward
  observability `(5.5.1)` (`backward_observability_of_constant`,
  `weighted_backward_observability_estimate`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08260

open Filter Function MeasureTheory Set TopologicalSpace TauCeti TauCeti.Semigroups
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Dual space `V⁻¹_a(Ω)`, pivot embedding `L²(Ω) ↪ V⁻¹_a(Ω)`, and `A_a` -/

section DualAndPivot

variable {D : SpatialDomain} {W : DegenerateWeight D} (V : V1a0Space D W)

/-- Dual space `V⁻¹_a(Ω) = (V¹_{a,0}(Ω))'` (`main.tex:1094`). -/
abbrev V1aDual : Type := StrongDual ℝ (V1a0Energy V)

/-- Continuous linear pivot embedding `L²(Ω) →L[ℝ] V⁻¹_a(Ω)` defined by
`⟨pivotCLM V h, v⟩ = ∫_Ω h v dx` (`main.tex:1094`). -/
def pivotCLM : Lp ℝ 2 (volume.restrict D.omega) →L[ℝ] V1aDual V :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun h v ↦ ⟪h, V1a0Energy.valueCLM V v⟫_ℝ)
      (fun h₁ h₂ v ↦ inner_add_left _ _ _)
      (fun c h v ↦ real_inner_smul_left _ _ _)
      (fun h v₁ v₂ ↦ by rw [map_add, inner_add_right])
      (fun c h v ↦ by rw [map_smul, real_inner_smul_right, smul_eq_mul]))
    ‖V1a0Energy.valueCLM V‖
    (fun h v ↦ by
      dsimp only [LinearMap.mk₂_apply]
      rw [Real.norm_eq_abs]
      calc
        |⟪h, V1a0Energy.valueCLM V v⟫_ℝ|
            ≤ ‖h‖ * ‖V1a0Energy.valueCLM V v‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖h‖ * (‖V1a0Energy.valueCLM V‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left ((V1a0Energy.valueCLM V).le_opNorm v) (norm_nonneg _)
        _ = ‖V1a0Energy.valueCLM V‖ * ‖h‖ * ‖v‖ := by ring)

@[simp]
lemma pivotCLM_apply (h : Lp ℝ 2 (volume.restrict D.omega)) (v : V1a0Energy V) :
    pivotCLM V h v = ⟪h, V1a0Energy.valueCLM V v⟫_ℝ :=
  LinearMap.mkContinuous₂_apply _ _ _ _

lemma pivotCLM_injective : Function.Injective (pivotCLM V) := by
  intro h₁ h₂ heq
  have hsub : ∀ v : V1a0Energy V, ⟪h₁ - h₂, V1a0Energy.valueCLM V v⟫_ℝ = 0 := fun v ↦ by
    have hv := congrArg (fun ℓ : V1aDual V ↦ ℓ v) heq
    rw [pivotCLM_apply, pivotCLM_apply] at hv
    rw [inner_sub_left, sub_eq_zero]
    exact hv
  have horth : ∀ g : Lp ℝ 2 (volume.restrict D.omega), ⟪h₁ - h₂, g⟫_ℝ = 0 := by
    have hcl : IsClosed { g : Lp ℝ 2 (volume.restrict D.omega) | ⟪h₁ - h₂, g⟫_ℝ = 0 } :=
      isClosed_eq ((innerSL ℝ (h₁ - h₂)).continuous) continuous_const
    intro g
    refine hcl.closure_subset_iff.2 ?_ (denseRange_valueCLM V g)
    rintro _ ⟨v, rfl⟩
    exact hsub v
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (horth (h₁ - h₂)))

/-- Isometric Riesz–Friedrichs isomorphism `A_a : V¹_{a,0}(Ω) ≃ₗᵢ[ℝ] V⁻¹_a(Ω)`
(`main.tex:1095`), extending `A_a(y) = -(a y_x)_x` from `D(A_a)` to all of `V¹_{a,0}(Ω)`. -/
def ellipticDualIso : V1a0Energy V ≃ₗᵢ[ℝ] V1aDual V :=
  InnerProductSpace.toDual ℝ (V1a0Energy V)

@[simp]
lemma ellipticDualIso_apply (y v : V1a0Energy V) :
    ellipticDualIso V y v = ⟪y, v⟫_ℝ :=
  InnerProductSpace.toDual_apply_apply

@[simp]
lemma inner_ellipticDualIso_symm (ℓ : V1aDual V) (v : V1a0Energy V) :
    ⟪(ellipticDualIso V).symm ℓ, v⟫_ℝ = ℓ v :=
  InnerProductSpace.toDual_symm_apply

/-- On `D(A_a) = { y ∈ V¹_{a,0}(Ω) : a y_x ∈ W^{1,2}(Ω) }`, the isomorphism `ellipticDualIso V`
coincides with the differential operator `A_a(y) = -(a y_x)_x` (`main.tex:1095`). -/
theorem ellipticDualIso_eq_pivot_neg_fluxDeriv {y : V1a0Energy V} (hy : HasW12Flux D W y.jet) :
    ellipticDualIso V y = pivotCLM V (-hy.fluxDeriv) := by
  ext v
  rw [ellipticDualIso_apply, pivotCLM_apply, V1a0Energy.inner_eq_integral,
    V1a0Energy.valueCLM_apply, L2.inner_def]
  have hibp := integral_fluxDeriv_mul_add_weighted_deriv_eq_boundary
    (φ := y.jet) (y := v.jet) ⟨y.jet_mem_w1a, hy⟩ v.jet_mem_w1a
  dsimp only at hibp
  have htr_d : traceRightL D W ⟨v.jet, v.jet_mem_w1a⟩ = 0 := by
    rw [← V1a0Energy.toW1a_def]; exact V1a0Energy.traceRight_eq_zero v
  have htr_c : traceLeftL D W ⟨v.jet, v.jet_mem_w1a⟩ = 0 := by
    rw [← V1a0Energy.toW1a_def]; exact V1a0Energy.traceLeft_eq_zero v
  rw [htr_d, htr_c, mul_zero, mul_zero, sub_self] at hibp
  have hint_neg : ∫ x in D.omega, ⟪(-hy.fluxDeriv : Lp ℝ 2 (volume.restrict D.omega)) x,
      v.jet.value x⟫_ℝ = -∫ x in D.omega, hy.fluxDeriv x * v.jet.value x := by
    rw [← integral_neg]
    refine integral_congr_ae ((Lp.coeFn_neg hy.fluxDeriv).mono fun x hx ↦ ?_)
    dsimp only [Pi.neg_apply] at hx ⊢
    rw [RCLike.inner_apply, conj_trivial, hx]; ring
  rw [hint_neg]
  linarith

end DualAndPivot

/-! ### State-space component injections and isometric group adjointness -/

namespace StateSpace

variable {D : SpatialDomain} {W : DegenerateWeight D} (V : V1a0Space D W)

/-- Continuous linear injection `u ↦ [u; 0]` into `StateSpace V`. -/
def inlL : V1a0Energy V →L[ℝ] StateSpace V :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ mk u 0
      map_add' := fun _ _ ↦ by apply ext <;> simp
      map_smul' := fun _ _ ↦ by apply ext <;> simp }
    1
    (fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      have hsq : ‖mk u 0‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [norm_sq_eq, disp_mk, vel_mk, norm_zero]; ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 hsq).le)

/-- Continuous linear injection `v ↦ [0; v]` into `StateSpace V`. -/
def inrL : Lp ℝ 2 (volume.restrict D.omega) →L[ℝ] StateSpace V :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ mk 0 v
      map_add' := fun _ _ ↦ by apply ext <;> simp
      map_smul' := fun _ _ ↦ by apply ext <;> simp }
    1
    (fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      have hsq : ‖mk (0 : V1a0Energy V) v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [norm_sq_eq, disp_mk, vel_mk, norm_zero]; ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 hsq).le)

@[simp]
lemma inlL_apply (u : V1a0Energy V) : inlL V u = mk u 0 :=
  LinearMap.mkContinuous_apply _ _ _ u

@[simp]
lemma inrL_apply (v : Lp ℝ 2 (volume.restrict D.omega)) : inrL V v = mk 0 v :=
  LinearMap.mkContinuous_apply _ _ _ v

lemma norm_inlL_apply (u : V1a0Energy V) : ‖inlL V u‖ = ‖u‖ := by
  have hsq : ‖inlL V u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [inlL_apply, norm_sq_eq, disp_mk, vel_mk, norm_zero]; ring
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 hsq

lemma norm_inrL_apply (v : Lp ℝ 2 (volume.restrict D.omega)) : ‖inrL V v‖ = ‖v‖ := by
  have hsq : ‖inrL V v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [inrL_apply, norm_sq_eq, disp_mk, vel_mk, norm_zero]; ring
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 hsq

lemma eq_inlL_add_inrL {V : V1a0Space D W} (U : StateSpace V) :
    U = inlL V U.disp + inrL V U.vel := by
  apply ext <;> simp

end StateSpace

section BackwardProblem

variable {D : SpatialDomain} {W : DegenerateWeight D} (V : V1a0Space D W)

/-- Inner-product preservation for `waveGroup V s` (`s ∈ ℝ`). -/
lemma inner_waveGroup_map (s : ℝ) (X Y : StateSpace V) :
    ⟪waveGroup V s X, waveGroup V s Y⟫_ℝ = ⟪X, Y⟫_ℝ := by
  have h1 := norm_add_sq_real (waveGroup V s X) (waveGroup V s Y)
  rw [← map_add (waveGroup V s) X Y, norm_waveGroup_apply, norm_waveGroup_apply,
    norm_waveGroup_apply, norm_add_sq_real] at h1
  linarith

/-- Group adjointness `(waveGroup V s)* = waveGroup V (-s)` on `\mathcal{H}_a`. -/
theorem inner_waveGroup_eq_neg (s : ℝ) (Z W_s : StateSpace V) :
    ⟪waveGroup V s Z, W_s⟫_ℝ = ⟪Z, waveGroup V (-s) W_s⟫_ℝ := by
  rw [← inner_waveGroup_map V (-s) (waveGroup V s Z) W_s,
    (waveGroup V).map_neg_apply_map_apply]

/-! ### Backward homogeneous wave problem `(5.3)`–`(5.7b)`, `(5.5.1)`, `(5.5.2)` -/

/-- Backward homogeneous `V¹_a`-mild trajectory `t ↦ [w(t); w_t(t)] = e^{(t - T)\mathcal{A}} W_T`
solving `(5.3)`–`(5.7b)` with terminal data `W_T = [w⁰_T; w¹_T]` at time `T`
(`main.tex:1125-1162`). -/
@[expose] def backwardOrbit (T : ℝ) (W_T : StateSpace V) (t : ℝ) : StateSpace V :=
  waveGroup V (t - T) W_T

lemma backwardOrbit_def (T : ℝ) (W_T : StateSpace V) (t : ℝ) :
    backwardOrbit V T W_T t = waveGroup V (t - T) W_T := by rfl

lemma backwardOrbit_eq_waveGroup (T : ℝ) (W_T : StateSpace V) (t : ℝ) :
    backwardOrbit V T W_T t = waveGroup V t (waveGroup V (-T) W_T) := by
  rw [backwardOrbit, sub_eq_add_neg, (waveGroup V).map_add_apply]

@[simp]
lemma backwardOrbit_terminal (T : ℝ) (W_T : StateSpace V) :
    backwardOrbit V T W_T T = W_T := by
  rw [backwardOrbit, sub_self, (waveGroup V).map_zero_apply]

@[simp]
lemma backwardOrbit_zero (T : ℝ) (W_T : StateSpace V) :
    backwardOrbit V T W_T 0 = waveGroup V (-T) W_T := by
  rw [backwardOrbit, zero_sub]

lemma continuous_backwardOrbit (T : ℝ) (W_T : StateSpace V) :
    Continuous (backwardOrbit V T W_T) := by
  have h : backwardOrbit V T W_T = fun t ↦ waveGroup V t (waveGroup V (-T) W_T) :=
    funext (backwardOrbit_eq_waveGroup V T W_T)
  rw [h]
  exact (waveGroup V).continuous_orbit _

/-- Classical regularity, differential equation `(5.3)`, terminal condition `(5.4)`, and domain
membership (hence boundary conditions `(5.5)` and transmission conditions `(5.6a)`–`(5.7b)` via
`waveDomain_weak_transmission` and `waveDomain_strong_transmission`) for `W_T ∈ D(\mathcal{A})`. -/
theorem isClassical_backwardOrbit (T : ℝ) (W_T : (waveOperator V).domain) :
    (∀ t : ℝ, backwardOrbit V T (W_T : StateSpace V) t ∈ waveDomain V) ∧
    (∀ t : ℝ, HasDerivAt (backwardOrbit V T (W_T : StateSpace V))
      (waveOperator V ⟨backwardOrbit V T (W_T : StateSpace V) t,
        waveGroup_mem_waveDomain V W_T (t - T)⟩) t) := by
  refine ⟨fun t ↦ waveGroup_mem_waveDomain V W_T (t - T), fun t ↦ ?_⟩
  have hsub : HasDerivAt (fun s : ℝ ↦ s - T) 1 t :=
    ((hasDerivAt_id t).sub_const T).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hd := ((isClassicalSolution_waveGroup V W_T).2.1 (t - T)).scomp t hsub
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (one_smul ℝ _)

/-- Energy conservation and terminal energy formula `(5.5.2)` (`main.tex:1168-1174`) for the
backward homogeneous `V¹_a`-mild solution. -/
theorem waveEnergy_backwardOrbit (T : ℝ) (W_T : StateSpace V) (t : ℝ) :
    waveEnergy (backwardOrbit V T W_T t) = waveEnergy W_T ∧
      waveEnergy W_T = (1 / 2 : ℝ) * (‖W_T.vel‖ ^ 2 + ‖W_T.disp‖ ^ 2) := by
  refine ⟨?_, ?_⟩
  · rw [backwardOrbit, waveEnergy_waveGroup_eq]
  · rw [waveEnergy_eq_half_norm_sq, StateSpace.norm_sq_eq, add_comm]

/-- Hidden-regularity left normal trace `W_T ↦ w_x(·, c) ∈ L²(0, T)` of the backward problem
`(5.3)`–`(5.7b)` (`main.tex:1161-1165`). -/
def backwardTraceLeftCLM {T : ℝ} (hT : 0 < T) :
    StateSpace V →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  (normalTraceLeftCLM V hT).comp (waveGroup V (-T))

/-- Hidden-regularity right normal trace `W_T ↦ w_x(·, d) ∈ L²(0, T)` of the backward problem
`(5.3)`–`(5.7b)` (`main.tex:1161-1165`). -/
def backwardTraceRightCLM {T : ℝ} (hT : 0 < T) :
    StateSpace V →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 T)) :=
  (normalTraceRightCLM V hT).comp (waveGroup V (-T))

@[simp]
lemma backwardTraceLeftCLM_apply {T : ℝ} (hT : 0 < T) (W_T : StateSpace V) :
    backwardTraceLeftCLM V hT W_T = normalTraceLeftCLM V hT (waveGroup V (-T) W_T) := by
  rw [backwardTraceLeftCLM, ContinuousLinearMap.comp_apply]

@[simp]
lemma backwardTraceRightCLM_apply {T : ℝ} (hT : 0 < T) (W_T : StateSpace V) :
    backwardTraceRightCLM V hT W_T = normalTraceRightCLM V hT (waveGroup V (-T) W_T) := by
  rw [backwardTraceRightCLM, ContinuousLinearMap.comp_apply]

lemma backwardTraceLeftCLM_ae_of_domain {T : ℝ} (hT : 0 < T) (W_T : (waveOperator V).domain) :
    (backwardTraceLeftCLM V hT (W_T : StateSpace V) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ domainTraceLeft V ⟨backwardOrbit V T (W_T : StateSpace V) t,
        waveGroup_mem_waveDomain V W_T (t - T)⟩ := by
  let U₀ : (waveOperator V).domain := ⟨waveGroup V (-T) (W_T : StateSpace V),
    waveGroup_mem_waveDomain V W_T (-T)⟩
  have hae := normalTraceLeftCLM_ae_of_domain V hT U₀
  refine hae.trans (Eventually.of_forall fun t ↦ ?_)
  dsimp only [U₀, backwardOrbit]
  rw [domainTraceLeft_def, domainTraceLeft_def]
  have heq : waveGroup V t (waveGroup V (-T) (W_T : StateSpace V)) =
      waveGroup V (t - T) (W_T : StateSpace V) :=
    (backwardOrbit_eq_waveGroup V T (W_T : StateSpace V) t).symm
  exact congrArg (· / W.a D.c)
    (HasW12Flux.fluxCont_congr _ _ (congrArg (V1a0Energy.jet ∘ StateSpace.disp) heq) D.c)

lemma backwardTraceRightCLM_ae_of_domain {T : ℝ} (hT : 0 < T) (W_T : (waveOperator V).domain) :
    (backwardTraceRightCLM V hT (W_T : StateSpace V) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ domainTraceRight V ⟨backwardOrbit V T (W_T : StateSpace V) t,
        waveGroup_mem_waveDomain V W_T (t - T)⟩ := by
  let U₀ : (waveOperator V).domain := ⟨waveGroup V (-T) (W_T : StateSpace V),
    waveGroup_mem_waveDomain V W_T (-T)⟩
  have hae := normalTraceRightCLM_ae_of_domain V hT U₀
  refine hae.trans (Eventually.of_forall fun t ↦ ?_)
  dsimp only [U₀, backwardOrbit]
  rw [domainTraceRight_def, domainTraceRight_def]
  have heq : waveGroup V t (waveGroup V (-T) (W_T : StateSpace V)) =
      waveGroup V (t - T) (W_T : StateSpace V) :=
    (backwardOrbit_eq_waveGroup V T (W_T : StateSpace V) t).symm
  exact congrArg (· / W.a D.d)
    (HasW12Flux.fluxCont_congr _ _ (congrArg (V1a0Energy.jet ∘ StateSpace.disp) heq) D.d)

/-- Backward observability inequality `(5.5.1)` (`main.tex:1163-1165`) from any forward
observability constant `C`. -/
theorem backward_observability_of_constant {T C : ℝ} (hT : 0 < T)
    (hC : IsObservabilityConstant V hT C) (W_T : StateSpace V) :
    C * waveEnergy W_T ≤
      (∫ t in Ioo 0 T, (backwardTraceLeftCLM V hT W_T t) ^ 2) +
        ∫ t in Ioo 0 T, (backwardTraceRightCLM V hT W_T t) ^ 2 := by
  rw [backwardTraceLeftCLM_apply, backwardTraceRightCLM_apply]
  have h := hC (waveGroup V (-T) W_T)
  rwa [waveEnergy_waveGroup_eq] at h

/-- Weighted backward observability estimate for `(5.3)`–`(5.7b)` inherited from `Theorem 4.1.1`
(`(4.1.7)`). -/
theorem weighted_backward_observability_estimate
    (hμ1 : W.mu1 < 2) (hμ2 : W.mu2 < 2) (hlog : HasOuterLogDerivBounds W)
    {T : ℝ} (hT : 0 < T) (W_T : StateSpace V) :
    ((2 - max W.mu1 W.mu2) * T - max 4 W.friedrichsCSq -
        min W.friedrichsD W.friedrichsC * max W.mu1 W.mu2) * waveEnergy W_T ≤
      (1 - D.c) * W.a D.c * (∫ t in Ioo 0 T, (backwardTraceLeftCLM V hT W_T t) ^ 2) +
        (D.d - 1) * W.a D.d * (∫ t in Ioo 0 T, (backwardTraceRightCLM V hT W_T t) ^ 2) := by
  rw [backwardTraceLeftCLM_apply, backwardTraceRightCLM_apply]
  have h := weighted_boundary_observability_estimate V hμ1 hμ2 hlog hT (waveGroup V (-T) W_T)
  rwa [waveEnergy_waveGroup_eq] at h

end BackwardProblem

end Papers.arxiv_2103_08260
