module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Kernel-based Impulse Response Identification with Side-Information on Steady-State Gain",
   arXiv:2111.00409 (v2), https://arxiv.org/abs/2111.00409. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00409.ContinuousTimeStability
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Continuous-Time BIBO Stability, Steady-State Representer `φ₀`, and Convolution Representers

This module formalizes the continuous-time BIBO stability equivalence `ℋ_k ⊆ L¹([0, ∞))` for
measurable positive-definite kernels (and its specialization to continuous Mercer kernels), the
Riemann-sum kernel-section vectors `f_n^{(r)}`, the continuous-time steady-state (DC) gain
representer `φ₀ ∈ H` and its section-integral and double-integral formulas, non-emptiness,
closedness, and convexity of the continuous-time steady-state constraint set
`𝒢_k([δ_low, δ_high])` (both over `ℝ` and over `EReal`), and continuous linear continuous-time
causal input-convolution functionals `L_τ^u` and their Riesz representers `φ_τ^u` from Sections
IV-A, IV-C, IV-D and Appendix A-B of Mohammad Khosravi and Roy S. Smith, *"Kernel-based Impulse
Response Identification with Side-Information on Steady-State Gain"* (`arXiv:2111.00409v2`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_00409.integrableOn_iff_isStableKernelCT` and
  `Papers.arxiv_2111_00409.integrableOn_iff_isStableKernelCT_of_continuousOn`: necessary and
  sufficient BIBO stability characterizations for continuous-time scalar RKHSs with measurable
  and continuous kernels.
* `Papers.arxiv_2111_00409.cauchySeq_riemannSectionSum`,
  `Papers.arxiv_2111_00409.truncatedIntegralSection`,
  `Papers.arxiv_2111_00409.tendsto_riemannSectionSum`,
  `Papers.arxiv_2111_00409.truncatedIntegralSection_apply`,
  `Papers.arxiv_2111_00409.norm_truncatedIntegralSection_sq`,
  `Papers.arxiv_2111_00409.inner_truncatedIntegralSection`,
  `Papers.arxiv_2111_00409.norm_truncatedIntegralSection_sub_sq`,
  `Papers.arxiv_2111_00409.exists_strictMono_cutoff_seq`,
  `Papers.arxiv_2111_00409.cauchySeq_cutoff_truncatedIntegralSection`, and
  `Papers.arxiv_2111_00409.tendsto_truncatedIntegralSection_dcRepCT`: Appendix A-B strong
  convergence of Riemann-sum kernel-section vectors `f_n^{(r)} → f^{(r)} → φ₀`.
* `Papers.arxiv_2111_00409.integrableOn_of_isIntegrableKernelCT`,
  `Papers.arxiv_2111_00409.isStableKernelCT_rkhsKernelCT_of_isIntegrableKernelCT`,
  `Papers.arxiv_2111_00409.dcRepCT`, `Papers.arxiv_2111_00409.inner_dcRepCT`,
  `Papers.arxiv_2111_00409.dcRepCT_apply`, `Papers.arxiv_2111_00409.dcRepCT_norm_sq`,
  `Papers.arxiv_2111_00409.steadyStateConstraintSet_dcRepCT_nonempty_isClosed_convex`, and
  `Papers.arxiv_2111_00409.steadyStateConstraintSetEReal_dcRepCT_nonempty_isClosed_convex`: the
  continuous-time steady-state gain representer `φ₀ ∈ H` and topological properties of `𝒢_k`.
* `Papers.arxiv_2111_00409.inputConvRep_apply_eq_convOpCT`,
  `Papers.arxiv_2111_00409.convOpCTBoundedCLM`, and
  `Papers.arxiv_2111_00409.inputConvRep_convOpCTBoundedCLM_apply`: continuous-time causal
  input-convolution continuous linear functionals `L_τ^u` and their Riesz representers `φ_τ^u`.

## Source correspondence

* `sec_04_MainOptimization.tex`, lines 17 and 53–65 (`\label{def:kernel_and_section}` and
  positive-definite BIBO stability theorem): `integrableOn_iff_isStableKernelCT`,
  `integrableOn_iff_isStableKernelCT_of_continuousOn`.
* `sec_04_MainOptimization.tex`, unified `\label{thm:dc_bounded}` (`\label{eqn:phi_0t}`, lines
  229–256, replacing `v1` labels
  `thm:dc_bounded_CT`/`eqn:phi_0t_CT`) and `sec_99_Appendix.tex`, lines 56–345:
  `cauchySeq_riemannSectionSum`, `truncatedIntegralSection`,
  `tendsto_riemannSectionSum`, `truncatedIntegralSection_apply`,
  `norm_truncatedIntegralSection_sq`, `inner_truncatedIntegralSection`,
  `norm_truncatedIntegralSection_sub_sq`, `exists_strictMono_cutoff_seq`,
  `cauchySeq_cutoff_truncatedIntegralSection`, `tendsto_truncatedIntegralSection_dcRepCT`,
  `integrableOn_of_isIntegrableKernelCT`, `isStableKernelCT_rkhsKernelCT_of_isIntegrableKernelCT`,
  `dcRepCT`, `inner_dcRepCT`, `dcGainCT_eq_inner_dcRepCT`, `dcRepCT_apply`, `dcRepCT_norm_sq`.
* `sec_04_MainOptimization.tex`, `\label{thm:G_nonempty_closed_convex}` (line 269) and
  `sec_99_Appendix.tex`, `\label{sec:appendix_proof_G_nonempty_closed_convex}` (line 348):
  `steadyStateConstraintSet_dcRepCT_nonempty_isClosed_convex`,
  `steadyStateConstraintSetEReal_dcRepCT_nonempty_isClosed_convex`.
* `sec_04_MainOptimization.tex`, lines
  288–339, and `sec_99_Appendix.tex`, line 380:
  `inputConvRep_apply_eq_convOpCT`, `convOpCTBoundedCLM`, `convOpCTBoundedCLM_apply`,
  `inputConvRep_convOpCTBoundedCLM_apply`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_00409

open scoped InnerProductSpace RealInnerProductSpace BigOperators Matrix ENNReal Topology
open MeasureTheory Filter

/-! ### Section 1: Continuous-Time BIBO Stability Characterization `ℋ_k ⊆ L¹([0, ∞))` -/

section ContinuousTimeStabilityEquiv

private noncomputable def rkhsToL1CTCLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ]
    (hH : ∀ g : H, IntegrableOn (extendIciZero g) (Set.Ici (0 : ℝ))) :
    H →L[ℝ] (ℝ →₁[volume.restrict (Set.Ici (0 : ℝ))] ℝ) := by
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  let hH' : ∀ g : H, Integrable (extendIciZero g) μ := hH
  let ι : H →ₗ[ℝ] (ℝ →₁[μ] ℝ) :=
    { toFun g := (hH' g).toL1 (extendIciZero g)
      map_add' g₁ g₂ := by
        rw [← Integrable.toL1_add]
        refine (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr (Eventually.of_forall fun s ↦ ?_)
        rw [RKHS.coe_add, extendIciZero_add]
      map_smul' c g := by
        rw [RingHom.id_apply, ← Integrable.toL1_smul']
        refine (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr (Eventually.of_forall fun s ↦ ?_)
        rw [RKHS.coe_smul, extendIciZero_smul] }
  refine ContinuousLinearMap.ofSeqClosedGraph (g := ι) fun gn g y hgn hyn ↦ ?_
  have heLp : Tendsto (fun n ↦ eLpNorm (⇑(ι (gn n)) - ⇑y) 1 μ) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (ι ∘ gn) y).mp hyn
  have hmeas : TendstoInMeasure μ (fun n ↦ ⇑(ι (gn n))) atTop ⇑y :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero heLp
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas.exists_seq_tendsto_ae
  have hcoe_all : ∀ᵐ s ∂μ, ∀ k : ℕ, (ι (gn (ns k))) s = extendIciZero (gn (ns k)) s :=
    ae_all_iff.mpr fun k ↦ (hH' (gn (ns k))).coeFn_toL1
  refine Lp.ext ?_
  filter_upwards [hns_ae, hcoe_all, (hH' g).coeFn_toL1,
    ae_restrict_mem measurableSet_Ici] with s hs_lim hs_coe hs_g hs_mem
  have hs0 : 0 ≤ s := hs_mem
  have hpt : Tendsto (fun k ↦ (ι (gn (ns k))) s) atTop (𝓝 (g ⟨s, hs0⟩)) := by
    have h := (((RKHS.continuous_eval_const ⟨s, hs0⟩).tendsto g).comp
      (hgn.comp hns_mono.tendsto_atTop))
    refine h.congr fun k ↦ ?_
    rw [hs_coe k, Function.comp_apply, Function.comp_apply, extendIciZero_of_nonneg _ hs0]
  have hy_eq : y s = g ⟨s, hs0⟩ := tendsto_nhds_unique hs_lim hpt
  have hg_eq : (ι g) s = extendIciZero (⇑g) s := hs_g
  rw [hg_eq, extendIciZero_of_nonneg (⇑g) hs0, hy_eq]

private lemma integral_abs_le_rkhsToL1CTCLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ]
    (hH : ∀ g : H, IntegrableOn (extendIciZero g) (Set.Ici (0 : ℝ))) (g : H) :
    (∫ s in Set.Ici (0 : ℝ), |extendIciZero g s|) ≤ ‖rkhsToL1CTCLM hH‖ * ‖g‖ := by
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  have hnorm : ‖rkhsToL1CTCLM hH g‖ = ∫ s, |extendIciZero g s| ∂μ := by
    let hg : Integrable (extendIciZero (⇑g)) μ := hH g
    change ‖hg.toL1 (extendIciZero (⇑g))‖ = _
    rw [Integrable.norm_toL1_eq_lintegral_norm,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
        hg.abs.aestronglyMeasurable]
    simp_rw [Real.norm_eq_abs]
  rw [← hnorm]
  exact ContinuousLinearMap.le_opNorm (rkhsToL1CTCLM hH) g

private lemma measurable_rkhsKernelCT_of_continuousOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ]
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))) :
    Measurable (Function.uncurry (rkhsKernelCT H)) := by
  have hpiece : Measurable ((Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)).indicator
      (Function.uncurry (rkhsKernelCT H))) := by
    classical
    rw [← Set.piecewise_eq_indicator]
    exact hcont.measurable_piecewise continuous_zero.continuousOn
      (measurableSet_Ici.prod measurableSet_Ici)
  have heq : Function.uncurry (rkhsKernelCT H) =
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)).indicator
        (Function.uncurry (rkhsKernelCT H)) := by
    funext p
    rcases p with ⟨s, t⟩
    by_cases hs : 0 ≤ s
    · by_cases ht : 0 ≤ t
      · rw [Set.indicator_of_mem
          (show (s, t) ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) from ⟨hs, ht⟩)]
      · have hnot : (s, t) ∉ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) := fun h ↦ ht h.2
        rw [Set.indicator_of_notMem hnot]
        change rkhsKernelCT H s t = 0
        simp [rkhsKernelCT_def, hs, ht]
    · have hnot : (s, t) ∉ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) := fun h ↦ hs h.1
      rw [Set.indicator_of_notMem hnot]
      change rkhsKernelCT H s t = 0
      simp [rkhsKernelCT_def, hs]
  rw [heq]
  exact hpiece

private lemma measurable_extendIciZero_of_measurable_rkhsKernelCT
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ]
    (hm : Measurable (Function.uncurry (rkhsKernelCT H))) (g : H) :
    Measurable (extendIciZero g) := by
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range (rkhsSection H))
  have hS_ortho : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    refine RKHS.ext fun t ↦ ?_
    have h0 : ⟪x, rkhsSection H t⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' S x).mp hx (rkhsSection H t) (Submodule.subset_span ⟨t, rfl⟩)
    rw [inner_rkhsSection] at h0
    rw [h0, RKHS.coe_zero, Pi.zero_apply]
  have hS_closure : S.topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr hS_ortho
  have hg_cl : g ∈ closure (S : Set H) := by
    rw [← Submodule.topologicalClosure_coe, hS_closure, Submodule.top_coe]
    exact Set.mem_univ g
  obtain ⟨f, hf_mem, hf_lim⟩ := mem_closure_iff_seq_limit.mp hg_cl
  have hspan_meas : ∀ u ∈ S, Measurable (extendIciZero u) := by
    intro u hu
    dsimp only [S] at hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨t, ht⟩, rfl⟩
      have heq : extendIciZero ⇑(rkhsSection H ⟨t, ht⟩) = fun s : ℝ ↦ rkhsKernelCT H t s := by
        funext s
        by_cases hs : 0 ≤ s
        · rw [extendIciZero_of_nonneg _ hs, rkhsSection_apply, rkhsScalarKernel_symm,
            rkhsKernelCT_of_nonneg H ht hs]
        · have ht0 : 0 ≤ t := ht
          simp [extendIciZero_of_neg _ (not_le.mp hs), rkhsKernelCT_def, ht0, hs]
      rw [heq]
      exact hm.comp (measurable_const (a := t) |>.prodMk measurable_id)
    | zero =>
      rw [RKHS.coe_zero, extendIciZero_zero]
      exact (measurable_const : Measurable fun _ : ℝ ↦ (0 : ℝ))
    | add x y _ _ hx hy =>
      rw [RKHS.coe_add, extendIciZero_add]
      exact hx.add hy
    | smul a x _ hx =>
      rw [RKHS.coe_smul, extendIciZero_smul]
      exact hx.const_smul a
  have hpt : ∀ s : ℝ,
      Tendsto (fun n ↦ extendIciZero (f n) s) atTop (𝓝 (extendIciZero g s)) := by
    intro s
    by_cases hs : 0 ≤ s
    · simp_rw [extendIciZero_of_nonneg _ hs]
      exact ((RKHS.continuous_eval_const (⟨s, hs⟩ : Set.Ici (0 : ℝ))).tendsto g).comp hf_lim
    · have hlt : s < 0 := not_le.mp hs
      simp_rw [extendIciZero_of_neg _ hlt]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable (fun n ↦ hspan_meas (f n) (hf_mem n))
    (tendsto_pi_nhds.mpr hpt)

/-- Continuous-time BIBO stability theorem for scalar RKHSs: when `rkhsKernelCT H` is measurable
on `ℝ × ℝ`, `ℋ_k ⊆ L¹([0, ∞))` if and only if `rkhsKernelCT H` satisfies `IsStableKernelCT`. -/
theorem integrableOn_iff_isStableKernelCT
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ]
    (hm : Measurable (Function.uncurry (rkhsKernelCT H))) :
    (∀ g : H, IntegrableOn (extendIciZero g) (Set.Ici (0 : ℝ))) ↔
      IsStableKernelCT (rkhsKernelCT H) := by
  rw [isStableKernelCT_iff]
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  constructor
  · intro hH
    have hrow : ∀ t ∈ Set.Ici (0 : ℝ),
        IntegrableOn (fun s ↦ rkhsKernelCT H t s) (Set.Ici (0 : ℝ)) := by
      intro t ht
      have ht0 : 0 ≤ t := ht
      refine (hH (rkhsSection H ⟨t, ht0⟩)).congr_fun (fun s hs ↦ ?_) measurableSet_Ici
      have hs0 : 0 ≤ s := hs
      rw [extendIciZero_of_nonneg _ hs0, rkhsSection_apply, rkhsScalarKernel_symm,
        rkhsKernelCT_of_nonneg H ht0 hs0]
    refine ⟨hrow, fun u M hu_meas hu ↦ ?_⟩
    have hM : 0 ≤ M :=
      le_trans (abs_nonneg (u 0)) (hu 0 (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl))
    let ι := rkhsToL1CTCLM hH
    have hint_ug : ∀ g : H, Integrable (fun s ↦ u s * extendIciZero g s) μ := by
      intro g
      refine ((hH g).abs.const_mul M).mono'
        (hu_meas.mul (hH g).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hu s hs) (abs_nonneg _)
    let Φlin : H →ₗ[ℝ] ℝ :=
      { toFun g := ∫ s, u s * extendIciZero g s ∂μ
        map_add' g₁ g₂ := by
          have h : (fun s ↦ u s * extendIciZero ⇑(g₁ + g₂) s) =
              fun s ↦ u s * extendIciZero g₁ s + u s * extendIciZero g₂ s := by
            ext s
            rw [RKHS.coe_add, extendIciZero_add, Pi.add_apply, mul_add]
          rw [h, integral_add (hint_ug g₁) (hint_ug g₂)]
        map_smul' c g := by
          have h : (fun s ↦ u s * extendIciZero ⇑(c • g) s) =
              fun s ↦ c * (u s * extendIciZero g s) := by
            ext s
            rw [RKHS.coe_smul, extendIciZero_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
          rw [h, integral_const_mul]
          rfl }
    let Φ : H →L[ℝ] ℝ := LinearMap.mkContinuous Φlin (M * ‖ι‖) fun g ↦ by
      rw [Real.norm_eq_abs]
      calc
        |∫ s, u s * extendIciZero g s ∂μ| ≤ ∫ s, |u s * extendIciZero g s| ∂μ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun s ↦ u s * extendIciZero (⇑g) s)
        _ ≤ ∫ s, M * |extendIciZero g s| ∂μ := by
          refine integral_mono_ae (hint_ug g).abs ((hH g).abs.const_mul M) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hu s hs) (abs_nonneg _)
        _ = M * ∫ s, |extendIciZero g s| ∂μ := integral_const_mul M _
        _ ≤ M * (‖ι‖ * ‖g‖) :=
          mul_le_mul_of_nonneg_left (integral_abs_le_rkhsToL1CTCLM hH g) hM
        _ = M * ‖ι‖ * ‖g‖ := (mul_assoc _ _ _).symm
    refine (hH (inputConvRep Φ)).congr_fun (fun t ht ↦ ?_) measurableSet_Ici
    have ht0 : 0 ≤ t := ht
    rw [extendIciZero_of_nonneg _ ht0, inputConvRep_apply]
    change ∫ s in Set.Ici (0 : ℝ), u s * extendIciZero (rkhsSection H ⟨t, ht0⟩) s = _
    refine setIntegral_congr_fun measurableSet_Ici fun s hs ↦ ?_
    have hs0 : 0 ≤ s := hs
    rw [extendIciZero_of_nonneg _ hs0, rkhsSection_apply, rkhsScalarKernel_symm,
      rkhsKernelCT_of_nonneg H ht0 hs0]
  · rintro ⟨hrow, hbibo⟩
    have hae_le_norm : ∀ u : Lp ℝ ⊤ μ, ∀ᵐ s ∂μ, |u s| ≤ ‖u‖ := by
      intro u
      have heLp : eLpNorm (u : ℝ → ℝ) ⊤ μ = ENNReal.ofReal ‖u‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable u), eLpNormEssSup] at heLp
      filter_upwards [ae_le_essSup (f := fun s ↦ ‖u s‖ₑ) (μ := μ)] with s hs
      rw [heLp, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg u),
        Real.norm_eq_abs] at hs
      exact hs
    let clampLp : Lp ℝ ⊤ μ → ℝ → ℝ := fun u s ↦ max (-‖u‖) (min ‖u‖ (u s))
    have hclamp_ae : ∀ u : Lp ℝ ⊤ μ, clampLp u =ᵐ[μ] u := by
      intro u
      filter_upwards [hae_le_norm u] with s hs
      obtain ⟨h1, h2⟩ := abs_le.mp hs
      dsimp [clampLp]
      rw [min_eq_right h2, max_eq_right h1]
    have hclamp_le : ∀ (u : Lp ℝ ⊤ μ) (s : ℝ), |clampLp u s| ≤ ‖u‖ := by
      intro u s
      dsimp [clampLp]
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (neg_le_self (norm_nonneg u)) (min_le_left _ _)⟩
    have hclamp_meas : ∀ u : Lp ℝ ⊤ μ, AEStronglyMeasurable (clampLp u) μ :=
      fun u ↦ aestronglyMeasurable_const.sup
        (aestronglyMeasurable_const.inf (Lp.aestronglyMeasurable u))
    have hint_uk : ∀ (u : Lp ℝ ⊤ μ) {t : ℝ}, t ∈ Set.Ici (0 : ℝ) →
        Integrable (fun s ↦ u s * rkhsKernelCT H t s) μ := by
      intro u t ht
      have h1 : Integrable (fun s ↦ clampLp u s * rkhsKernelCT H t s) μ := by
        refine ((hrow t ht).abs.const_mul ‖u‖).mono'
          ((hclamp_meas u).mul (hrow t ht).aestronglyMeasurable)
          (Eventually.of_forall fun s ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hclamp_le u s) (abs_nonneg _)
      exact h1.congr ((hclamp_ae u).mul EventuallyEq.rfl)
    have hint_Tu : ∀ u : Lp ℝ ⊤ μ,
        Integrable (fun t ↦ ∫ s, u s * rkhsKernelCT H t s ∂μ) μ := by
      intro u
      have h1 : Integrable (fun t ↦ ∫ s, clampLp u s * rkhsKernelCT H t s ∂μ) μ :=
        hbibo (clampLp u) ‖u‖ (hclamp_meas u) fun s _ ↦ hclamp_le u s
      refine h1.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t _
      refine integral_congr_ae ?_
      filter_upwards [hclamp_ae u] with s hs
      rw [hs]
    let Tlin : Lp ℝ ⊤ μ →ₗ[ℝ] (ℝ →₁[μ] ℝ) :=
      { toFun u := (hint_Tu u).toL1 (fun t ↦ ∫ s, u s * rkhsKernelCT H t s ∂μ)
        map_add' u₁ u₂ := by
          rw [← Integrable.toL1_add]
          refine (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
          have hae : (fun s ↦ (u₁ + u₂) s * rkhsKernelCT H t s) =ᵐ[μ]
              fun s ↦ u₁ s * rkhsKernelCT H t s + u₂ s * rkhsKernelCT H t s := by
            filter_upwards [Lp.coeFn_add u₁ u₂] with s hs
            rw [hs, Pi.add_apply, add_mul]
          rw [integral_congr_ae hae, integral_add (hint_uk u₁ ht) (hint_uk u₂ ht)]
          rfl
        map_smul' c u := by
          rw [RingHom.id_apply, ← Integrable.toL1_smul']
          refine (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ici] with t _
          have hae : (fun s ↦ (c • u) s * rkhsKernelCT H t s) =ᵐ[μ]
              fun s ↦ c * (u s * rkhsKernelCT H t s) := by
            filter_upwards [Lp.coeFn_smul c u] with s hs
            rw [hs, Pi.smul_apply, smul_eq_mul, mul_assoc]
          rw [integral_congr_ae hae, integral_const_mul]
          rfl }
    let TCLM : Lp ℝ ⊤ μ →L[ℝ] (ℝ →₁[μ] ℝ) :=
      ContinuousLinearMap.ofSeqClosedGraph (g := Tlin) fun un u y hun hyn ↦ by
        have heLp : Tendsto (fun n ↦ eLpNorm (⇑(Tlin (un n)) - ⇑y) 1 μ) atTop (𝓝 0) :=
          (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (Tlin ∘ un) y).mp hyn
        obtain ⟨ns, hns_mono, hns_ae⟩ :=
          (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero heLp).exists_seq_tendsto_ae
        have hcoe_all : ∀ᵐ t ∂μ, ∀ k : ℕ,
            (Tlin (un (ns k))) t = ∫ s, un (ns k) s * rkhsKernelCT H t s ∂μ :=
          ae_all_iff.mpr fun k ↦ (hint_Tu (un (ns k))).coeFn_toL1
        refine Lp.ext ?_
        filter_upwards [hns_ae, hcoe_all, (hint_Tu u).coeFn_toL1,
          ae_restrict_mem measurableSet_Ici] with t ht_lim ht_coe ht_u ht_mem
        have hpt : Tendsto (fun k ↦ (Tlin (un (ns k))) t) atTop
            (𝓝 (∫ s, u s * rkhsKernelCT H t s ∂μ)) := by
          have hfull : Tendsto (fun n ↦ ∫ s, un n s * rkhsKernelCT H t s ∂μ) atTop
              (𝓝 (∫ s, u s * rkhsKernelCT H t s ∂μ)) := by
            rw [← tendsto_sub_nhds_zero_iff]
            refine squeeze_zero_norm'
              (a := fun n ↦ ‖un n - u‖ * ∫ s, |rkhsKernelCT H t s| ∂μ)
              (Eventually.of_forall fun n ↦ ?_) ?_
            · rw [Real.norm_eq_abs, ← integral_sub (hint_uk (un n) ht_mem) (hint_uk u ht_mem)]
              have hae_sub : (fun s ↦ un n s * rkhsKernelCT H t s -
                  u s * rkhsKernelCT H t s) =ᵐ[μ]
                  fun s ↦ (un n - u) s * rkhsKernelCT H t s := by
                filter_upwards [Lp.coeFn_sub (un n) u] with s hs
                rw [hs, Pi.sub_apply, sub_mul]
              rw [integral_congr_ae hae_sub]
              calc
                |∫ s, (un n - u) s * rkhsKernelCT H t s ∂μ| ≤
                    ∫ s, |(un n - u) s * rkhsKernelCT H t s| ∂μ := by
                  simpa only [Real.norm_eq_abs] using
                    norm_integral_le_integral_norm (fun s ↦ (un n - u) s * rkhsKernelCT H t s)
                _ ≤ ∫ s, ‖un n - u‖ * |rkhsKernelCT H t s| ∂μ := by
                  refine integral_mono_ae (hint_uk (un n - u) ht_mem).abs
                    ((hrow t ht_mem).abs.const_mul ‖un n - u‖) ?_
                  filter_upwards [hae_le_norm (un n - u)] with s hs
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
                _ = ‖un n - u‖ * ∫ s, |rkhsKernelCT H t s| ∂μ := integral_const_mul _ _
            · simpa [zero_mul] using
                (tendsto_iff_norm_sub_tendsto_zero.mp hun).mul_const
                  (∫ s, |rkhsKernelCT H t s| ∂μ)
          exact (hfull.comp hns_mono.tendsto_atTop).congr fun k ↦ (ht_coe k).symm
        have hy_eq : y t = ∫ s, u s * rkhsKernelCT H t s ∂μ := tendsto_nhds_unique ht_lim hpt
        have hTu_eq : (Tlin u) t = ∫ s, u s * rkhsKernelCT H t s ∂μ := ht_u
        rw [hTu_eq, hy_eq]
    intro g
    let E : ℕ → Set ℝ := fun N ↦ {s ∈ Set.Icc (0 : ℝ) (N : ℝ) | rkhsKernelCT H s s ≤ (N : ℝ)}
    have hdiag_meas : Measurable (fun s : ℝ ↦ rkhsKernelCT H s s) :=
      hm.comp (measurable_id.prodMk measurable_id)
    have hE_meas : ∀ N : ℕ, MeasurableSet (E N) := fun N ↦ by
      have hEq : E N = Set.Icc (0 : ℝ) (N : ℝ) ∩
          ((fun s : ℝ ↦ rkhsKernelCT H s s) ⁻¹' Set.Iic (N : ℝ)) :=
        Set.ext fun _ ↦ Iff.rfl
      rw [hEq]
      exact measurableSet_Icc.inter (hdiag_meas measurableSet_Iic)
    have hE_mono : Monotone E := fun m n hmn s hs ↦ by
      have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      exact ⟨⟨hs.1.1, hs.1.2.trans hmn'⟩, hs.2.trans hmn'⟩
    have hg_meas : Measurable (extendIciZero g) :=
      measurable_extendIciZero_of_measurable_rkhsKernelCT hm g
    have hEN_step : ∀ N : ℕ,
        IntegrableOn (fun s ↦ |extendIciZero g s|) (E N) volume ∧
          (∫ s in E N, |extendIciZero g s|) ≤ Real.sqrt ‖TCLM‖ * ‖g‖ := by
      intro N
      have hμE_le : μ (E N) ≤ ENNReal.ofReal (N : ℝ) := by
        calc
          μ (E N) ≤ μ (Set.Icc (0 : ℝ) (N : ℝ)) := measure_mono (fun _ hs ↦ hs.1)
          _ = volume (Set.Icc (0 : ℝ) (N : ℝ)) := by
            dsimp only [μ]
            rw [Measure.restrict_apply measurableSet_Icc,
              Set.inter_eq_left.mpr Set.Icc_subset_Ici_self]
          _ = ENNReal.ofReal (N : ℝ) := by rw [Real.volume_Icc, sub_zero]
      have hμE_lt : μ (E N) < ⊤ := lt_of_le_of_lt hμE_le ENNReal.ofReal_lt_top
      have hμE_real_le : μ.real (E N) ≤ (N : ℝ) := by
        rw [Measure.real]
        exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hμE_le).trans_eq
          (ENNReal.toReal_ofReal (Nat.cast_nonneg N))
      let w : ℝ → ℝ := (E N).indicator (fun s ↦ if 0 ≤ extendIciZero g s then (1 : ℝ) else -1)
      have hw_sign_meas : Measurable (fun s : ℝ ↦ if 0 ≤ extendIciZero g s then (1 : ℝ) else -1) :=
        Measurable.ite (hg_meas measurableSet_Ici) measurable_const measurable_const
      have hw_meas : Measurable w := hw_sign_meas.indicator (hE_meas N)
      have hw_le : ∀ s : ℝ, |w s| ≤ 1 := by
        intro s
        dsimp only [w]
        by_cases hs : s ∈ E N
        · rw [Set.indicator_of_mem hs]
          split_ifs <;> norm_num
        · rw [Set.indicator_of_notMem hs]
          norm_num
      have hw_mul_g : ∀ s : ℝ, w s * extendIciZero g s =
          (E N).indicator (fun t ↦ |extendIciZero g t|) s := by
        intro s
        dsimp only [w]
        by_cases hs : s ∈ E N
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
          split_ifs with hgs
          · rw [one_mul, abs_of_nonneg hgs]
          · rw [neg_one_mul, abs_of_neg (not_le.mp hgs)]
        · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, zero_mul]
      have hwf_bound : ∀ (f : H), ∀ s ∈ E N,
          ‖w s * extendIciZero f s‖ ≤ ‖f‖ * Real.sqrt (N : ℝ) := by
        intro f s hs
        have hs0 : 0 ≤ s := hs.1.1
        rw [Real.norm_eq_abs, abs_mul, extendIciZero_of_nonneg _ hs0]
        have hcs : |f ⟨s, hs0⟩| ≤ ‖f‖ * Real.sqrt (N : ℝ) := by
          refine (abs_apply_le_norm_mul_sqrt f ⟨s, hs0⟩).trans ?_
          rw [← rkhsKernelCT_of_nonneg H hs0 hs0]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2) (norm_nonneg f)
        calc
          |w s| * |f ⟨s, hs0⟩| ≤ 1 * (‖f‖ * Real.sqrt (N : ℝ)) :=
            mul_le_mul (hw_le s) hcs (abs_nonneg _) zero_le_one
          _ = ‖f‖ * Real.sqrt (N : ℝ) := one_mul _
      have hwf_ind : ∀ (f : H), (E N).indicator (fun s ↦ w s * extendIciZero f s) =
          fun s ↦ w s * extendIciZero f s := by
        intro f
        funext s
        by_cases hs : s ∈ E N
        · rw [Set.indicator_of_mem hs]
        · rw [Set.indicator_of_notMem hs]
          dsimp only [w]
          rw [Set.indicator_of_notMem hs, zero_mul]
      have hwf_int : ∀ (f : H), Integrable (fun s ↦ w s * extendIciZero f s) μ := by
        intro f
        have hf_meas : Measurable (extendIciZero f) :=
          measurable_extendIciZero_of_measurable_rkhsKernelCT hm f
        have hwf_intOn : IntegrableOn (fun s ↦ w s * extendIciZero f s) (E N) μ := by
          refine IntegrableOn.of_bound hμE_lt (hw_meas.mul hf_meas).aestronglyMeasurable
            (‖f‖ * Real.sqrt (N : ℝ)) ?_
          filter_upwards [ae_restrict_mem (hE_meas N)] with s hs
          exact hwf_bound f s hs
        rw [← hwf_ind f]
        exact hwf_intOn.integrable_indicator (hE_meas N)
      have hwf_norm_le : ∀ (f : H), |∫ s, w s * extendIciZero f s ∂μ| ≤
          ((N : ℝ) * Real.sqrt (N : ℝ)) * ‖f‖ := by
        intro f
        have hint_eq : ∫ s, w s * extendIciZero f s ∂μ =
            ∫ s in E N, w s * extendIciZero f s ∂μ := by
          conv_lhs => rw [← hwf_ind f]
          rw [integral_indicator (hE_meas N)]
        rw [hint_eq, ← Real.norm_eq_abs]
        calc
          ‖∫ s in E N, w s * extendIciZero f s ∂μ‖ ≤
              (‖f‖ * Real.sqrt (N : ℝ)) * μ.real (E N) :=
            norm_setIntegral_le_of_norm_le_const hμE_lt (hwf_bound f)
          _ ≤ (‖f‖ * Real.sqrt (N : ℝ)) * (N : ℝ) :=
            mul_le_mul_of_nonneg_left hμE_real_le (by positivity)
          _ = ((N : ℝ) * Real.sqrt (N : ℝ)) * ‖f‖ := by ring
      let Φlin : H →ₗ[ℝ] ℝ :=
        { toFun f := ∫ s, w s * extendIciZero f s ∂μ
          map_add' f₁ f₂ := by
            have h : (fun s ↦ w s * extendIciZero ⇑(f₁ + f₂) s) =
                fun s ↦ w s * extendIciZero f₁ s + w s * extendIciZero f₂ s := by
              funext s
              rw [RKHS.coe_add, extendIciZero_add, Pi.add_apply, mul_add]
            rw [h, integral_add (hwf_int f₁) (hwf_int f₂)]
          map_smul' c f := by
            have h : (fun s ↦ w s * extendIciZero ⇑(c • f) s) =
                fun s ↦ c * (w s * extendIciZero f s) := by
              funext s
              rw [RKHS.coe_smul, extendIciZero_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
            rw [h, integral_const_mul]
            rfl }
      let Φ : H →L[ℝ] ℝ :=
        LinearMap.mkContinuous Φlin ((N : ℝ) * Real.sqrt (N : ℝ)) fun f ↦ by
          rw [Real.norm_eq_abs]
          exact hwf_norm_le f
      have huw_mem : MemLp w ⊤ μ :=
        memLp_top_of_bound hw_meas.aestronglyMeasurable 1
          (Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hw_le s)
      let uLp : Lp ℝ ⊤ μ := huw_mem.toLp w
      have huLp_norm : ‖uLp‖ ≤ 1 := by
        rw [Lp.norm_toLp, eLpNorm_exponent_top hw_meas.aestronglyMeasurable, eLpNormEssSup]
        have he : essSup (fun s ↦ ‖w s‖ₑ) μ ≤ 1 := by
          refine essSup_le_of_ae_le 1 (Eventually.of_forall fun s ↦ ?_)
          dsimp only
          rw [← ofReal_norm, Real.norm_eq_abs]
          exact (ENNReal.ofReal_le_ofReal (hw_le s)).trans_eq ENNReal.ofReal_one
        exact (ENNReal.toReal_mono ENNReal.one_ne_top he).trans_eq ENNReal.toReal_one
      let h : H := inputConvRep Φ
      have hh_eq : ∀ t ∈ Set.Ici (0 : ℝ),
          extendIciZero h t = ∫ s, uLp s * rkhsKernelCT H t s ∂μ := by
        intro t ht
        have ht0 : 0 ≤ t := ht
        dsimp only [h]
        rw [extendIciZero_of_nonneg _ ht0, inputConvRep_apply]
        change ∫ s, w s * extendIciZero (rkhsSection H ⟨t, ht0⟩) s ∂μ = _
        refine integral_congr_ae ?_
        filter_upwards [huw_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ici]
          with s hs_u hs_mem
        have hs0 : 0 ≤ s := hs_mem
        rw [hs_u, extendIciZero_of_nonneg _ hs0, rkhsSection_apply, rkhsScalarKernel_symm,
          rkhsKernelCT_of_nonneg H ht0 hs0]
      have hh_ae : extendIciZero h =ᵐ[μ] fun t ↦ ∫ s, uLp s * rkhsKernelCT H t s ∂μ := by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        exact hh_eq t ht
      have hh_int : Integrable (extendIciZero h) μ := (hint_Tu uLp).congr hh_ae.symm
      have hh_int_abs_eq : (∫ t, |extendIciZero h t| ∂μ) = ‖TCLM uLp‖ := by
        have hnorm_eq : ‖TCLM uLp‖ = ∫ t, |∫ s, uLp s * rkhsKernelCT H t s ∂μ| ∂μ := by
          change ‖(hint_Tu uLp).toL1 _‖ = _
          rw [Integrable.norm_toL1_eq_lintegral_norm,
            integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (hint_Tu uLp).abs.aestronglyMeasurable]
          simp_rw [Real.norm_eq_abs]
        rw [hnorm_eq]
        exact integral_congr_ae (hh_ae.mono fun t ht ↦ congrArg abs ht)
      have hh_norm_sq : ‖h‖ ^ 2 ≤ ‖TCLM‖ := by
        calc
          ‖h‖ ^ 2 = ⟪h, h⟫_ℝ := (real_inner_self_eq_norm_sq h).symm
          _ = Φ h := inner_inputConvRep Φ h
          _ = ∫ s, w s * extendIciZero h s ∂μ := rfl
          _ ≤ ∫ s, |extendIciZero h s| ∂μ := by
            refine integral_mono_ae (hwf_int h) hh_int.abs (Eventually.of_forall fun s ↦ ?_)
            calc
              w s * extendIciZero h s ≤ |w s * extendIciZero h s| := le_abs_self _
              _ = |w s| * |extendIciZero h s| := abs_mul _ _
              _ ≤ 1 * |extendIciZero h s| :=
                mul_le_mul_of_nonneg_right (hw_le s) (abs_nonneg _)
              _ = |extendIciZero h s| := one_mul _
          _ = ‖TCLM uLp‖ := hh_int_abs_eq
          _ ≤ ‖TCLM‖ := (ContinuousLinearMap.le_opNorm TCLM uLp).trans
            (mul_le_of_le_one_right (norm_nonneg TCLM) huLp_norm)
      have hh_norm : ‖h‖ ≤ Real.sqrt ‖TCLM‖ := by
        rw [← Real.sqrt_sq (norm_nonneg h)]
        exact Real.sqrt_le_sqrt hh_norm_sq
      have hEN_sub : E N ⊆ Set.Ici (0 : ℝ) := fun s hs ↦ hs.1.1
      have hEN_abs_int : IntegrableOn (fun s ↦ |extendIciZero g s|) (E N) volume := by
        rw [IntegrableOn, ← Measure.restrict_restrict_of_subset hEN_sub]
        exact (integrable_indicator_iff (hE_meas N)).mp
          ((hwf_int g).congr (Eventually.of_forall fun s ↦ hw_mul_g s))
      refine ⟨hEN_abs_int, ?_⟩
      have hrestrict : (∫ s in E N, |extendIciZero g s|) =
          ∫ s in E N, |extendIciZero g s| ∂μ := by
        dsimp only [μ]
        rw [Measure.restrict_restrict_of_subset hEN_sub]
      rw [hrestrict, ← integral_indicator (hE_meas N),
        integral_congr_ae (Eventually.of_forall fun s ↦ (hw_mul_g s).symm)]
      calc
        (∫ s, w s * extendIciZero g s ∂μ) = Φ g := rfl
        _ = ⟪h, g⟫_ℝ := (inner_inputConvRep Φ g).symm
        _ ≤ ‖h‖ * ‖g‖ := real_inner_le_norm h g
        _ ≤ Real.sqrt ‖TCLM‖ * ‖g‖ := mul_le_mul_of_nonneg_right hh_norm (norm_nonneg g)
    let fn : ℕ → ℝ → ℝ≥0∞ := fun N s ↦
      (E N).indicator (fun x ↦ ‖extendIciZero g x‖ₑ) s
    have hfn_mono : Monotone fn := fun N₁ N₂ hle s ↦
      Set.indicator_le_indicator_of_subset (hE_mono hle) (fun _ ↦ zero_le) s
    have hfn_meas : ∀ N, AEMeasurable (fn N) μ :=
      fun N ↦ hg_meas.aestronglyMeasurable.eNorm.indicator (hE_meas N)
    have hiSup_eq : ∀ᵐ s ∂μ, (⨆ N : ℕ, fn N s) = ‖extendIciZero g s‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      refine le_antisymm (iSup_le fun N ↦ Set.indicator_le_self _ _ s) ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (max s (rkhsKernelCT H s s))
      refine le_iSup_of_le N ?_
      have hmem : s ∈ E N := ⟨⟨hs, (le_max_left _ _).trans hN⟩, (le_max_right _ _).trans hN⟩
      dsimp only [fn]
      rw [Set.indicator_of_mem hmem]
    have hlint_le : (∫⁻ s, ‖extendIciZero g s‖ₑ ∂μ) ≤
        ENNReal.ofReal (Real.sqrt ‖TCLM‖ * ‖g‖) := by
      rw [← lintegral_congr_ae hiSup_eq,
        lintegral_iSup' hfn_meas (ae_of_all _ fun s N₁ N₂ h ↦ hfn_mono h s)]
      refine iSup_le fun N ↦ ?_
      have hEN_sub : E N ⊆ Set.Ici (0 : ℝ) := fun s hs ↦ hs.1.1
      have hrestrict : (∫⁻ s, fn N s ∂μ) = ∫⁻ s in E N, ‖extendIciZero g s‖ₑ := by
        dsimp only [fn, μ]
        rw [lintegral_indicator (hE_meas N), Measure.restrict_restrict_of_subset hEN_sub]
      rw [hrestrict]
      have heq_ofReal : (∫⁻ s in E N, ‖extendIciZero g s‖ₑ) =
          ENNReal.ofReal (∫ s in E N, |extendIciZero g s|) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hEN_step N).1
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]
        refine lintegral_congr fun s ↦ ?_
        rw [← ofReal_norm, Real.norm_eq_abs]
      rw [heq_ofReal]
      exact ENNReal.ofReal_le_ofReal (hEN_step N).2
    exact ⟨hg_meas.aestronglyMeasurable, lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top⟩

/-- Continuous-time BIBO stability theorem specialized to continuous Mercer kernels on
`[0, ∞)²`. -/
theorem integrableOn_iff_isStableKernelCT_of_continuousOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ]
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))) :
    (∀ g : H, IntegrableOn (extendIciZero g) (Set.Ici (0 : ℝ))) ↔
      IsStableKernelCT (rkhsKernelCT H) :=
  integrableOn_iff_isStableKernelCT (measurable_rkhsKernelCT_of_continuousOn hcont)

end ContinuousTimeStabilityEquiv

/-! ### Section 2: Continuous-Time Steady-State Gain Representer `φ₀` and Constraint Set -/

section ContinuousTimeDCRepresenter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ]

private lemma continuousOn_extendIciZero_Ici
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (g : H) :
    ContinuousOn (extendIciZero g) (Set.Ici (0 : ℝ)) := by
  have hg := continuous_apply_of_continuousOn_rkhsKernelCT hcont g
  have htot : Continuous fun x : ℝ ↦ g ⟨max x 0, le_max_right x 0⟩ :=
    hg.comp (Continuous.subtype_mk (continuous_id.max continuous_const) _)
  refine htot.continuousOn.congr fun x hx ↦ ?_
  have hx0 : 0 ≤ x := hx
  simp [extendIciZero_of_nonneg g hx0, max_eq_left hx0]

private lemma tendsto_riemannSum_Icc_aux {f : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (Set.Icc 0 r)) :
    Tendsto (fun n : ℕ ↦ (r / (n : ℝ)) * ∑ i ∈ Finset.range n, f ((i : ℝ) / (n : ℝ) * r))
      atTop (𝓝 (∫ s in Set.Icc 0 r, f s)) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let K : ℝ → ℝ → ℝ := fun _ s ↦ f s
    have hK : ContinuousOn (Function.uncurry K) (Set.Icc 0 r ×ˢ Set.Icc 0 r) :=
      hf.comp continuousOn_snd fun _ hp ↦ hp.2
    obtain ⟨N, hN⟩ := approx_doubleRiemannSum_Icc hr hK (mul_pos hε hr_pos)
    refine ⟨max N 1, fun m hm ↦ ?_⟩
    have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hm)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hbound := hN m ((le_max_left _ _).trans hm) m ((le_max_left _ _).trans hm)
    have hsum : (∑ _ ∈ Finset.range m, ∑ j ∈ Finset.range m,
          K ((0 : ℝ)) ((j : ℝ) / (m : ℝ) * r) * (r ^ 2 / ((m : ℝ) * (m : ℝ)))) =
        r * ((r / (m : ℝ)) * ∑ j ∈ Finset.range m, f ((j : ℝ) / (m : ℝ) * r)) := by
      dsimp only [K]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul, ← mul_assoc,
        mul_comm (m : ℝ) _, mul_assoc]
      conv_rhs => rw [← mul_assoc, mul_comm (r * (r / (m : ℝ))) _]
      congr 1
      field_simp [hm_ne]
    have hsum' : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          K ((i : ℝ) / (m : ℝ) * r) ((j : ℝ) / (m : ℝ) * r) * (r ^ 2 / ((m : ℝ) * (m : ℝ)))) =
        r * ((r / (m : ℝ)) * ∑ j ∈ Finset.range m, f ((j : ℝ) / (m : ℝ) * r)) := by
      simpa only [K] using hsum
    have hint : (∫ t in Set.Icc 0 r, ∫ s in Set.Icc 0 r, K t s) =
        r * ∫ s in Set.Icc 0 r, f s := by
      dsimp only [K]
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal hr]
    rw [hsum', hint, ← mul_sub, abs_mul, abs_of_pos hr_pos, mul_comm ε r] at hbound
    rw [Real.dist_eq]
    exact lt_of_mul_lt_mul_left hbound hr_pos.le

/-- For `0 ≤ r`, the Riemann-sum kernel-section sequence `n ↦ riemannSectionSum H r n` is a
Cauchy sequence in `H` whenever `rkhsKernelCT H` is continuous on `[0, ∞)²`. -/
theorem cauchySeq_riemannSectionSum
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    {r : ℝ} (hr : 0 ≤ r) :
    CauchySeq (riemannSectionSum H r) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let I : ℝ := ∫ t in Set.Icc 0 r, ∫ s in Set.Icc 0 r, rkhsKernelCT H t s
  have hK : ContinuousOn (Function.uncurry (rkhsKernelCT H)) (Set.Icc 0 r ×ˢ Set.Icc 0 r) :=
    hcont.mono (Set.prod_mono Set.Icc_subset_Ici_self Set.Icc_subset_Ici_self)
  obtain ⟨N, hN⟩ := approx_doubleRiemannSum_Icc hr hK (show 0 < ε ^ 2 / 4 by positivity)
  have hinner : ∀ n ≥ N, ∀ m ≥ N,
      |⟪riemannSectionSum H r n, riemannSectionSum H r m⟫_ℝ - I| < ε ^ 2 / 4 := by
    intro n hn m hm
    rw [inner_riemannSectionSum_riemannSectionSum hr n m]
    exact hN n hn m hm
  refine ⟨N, fun n hn m hm ↦ ?_⟩
  have hnn := abs_lt.mp (hinner n hn n hn)
  have hnm := abs_lt.mp (hinner n hn m hm)
  have hmm := abs_lt.mp (hinner m hm m hm)
  have hsq : ‖riemannSectionSum H r n - riemannSectionSum H r m‖ ^ 2 < ε ^ 2 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    linarith
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε.le]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq

/-- The truncated kernel-integral vector `f^{(r)} = ∫₀ʳ k(·, t) dt ∈ H` obtained as the strong
Hilbert-space limit of `riemannSectionSum H r n` as `n → ∞` (for `0 ≤ r`, and `0` otherwise). -/
noncomputable def truncatedIntegralSection
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (r : ℝ) : H :=
  if hr : 0 ≤ r then
    Classical.choose (cauchySeq_tendsto_of_complete (cauchySeq_riemannSectionSum hcont hr))
  else 0

/-- Strong Hilbert-space convergence `riemannSectionSum H r n → truncatedIntegralSection hcont r`
as `n → ∞` for `0 ≤ r`. -/
theorem tendsto_riemannSectionSum
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (riemannSectionSum H r) atTop (𝓝 (truncatedIntegralSection hcont r)) := by
  simpa [truncatedIntegralSection, hr] using
    Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchySeq_riemannSectionSum hcont hr))

/-- Pointwise evaluation of `truncatedIntegralSection hcont r` at `s ∈ [0, ∞)` for `0 ≤ r`:
`f^{(r)}(s) = ∫ t in Set.Icc 0 r, rkhsKernelCT H s.1 t`. -/
theorem truncatedIntegralSection_apply
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    {r : ℝ} (hr : 0 ≤ r) (s : Set.Ici (0 : ℝ)) :
    ⇑(truncatedIntegralSection hcont r) s = ∫ t in Set.Icc 0 r, rkhsKernelCT H s.1 t := by
  have hlim1 : Tendsto (fun n : ℕ ↦ ⇑(riemannSectionSum H r n) s) atTop
      (𝓝 (⇑(truncatedIntegralSection hcont r) s)) :=
    ((RKHS.continuous_eval_const (𝕜 := ℝ) (H := H) (X := Set.Ici (0 : ℝ)) s).tendsto
      (truncatedIntegralSection hcont r)).comp (tendsto_riemannSectionSum hcont hr)
  have hsec_cont : ContinuousOn (fun t ↦ rkhsKernelCT H s.1 t) (Set.Icc 0 r) :=
    hcont.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht ↦ ⟨s.2, Set.Icc_subset_Ici_self ht⟩
  have hlim2 : Tendsto (fun n : ℕ ↦ ⇑(riemannSectionSum H r n) s) atTop
      (𝓝 (∫ t in Set.Icc 0 r, rkhsKernelCT H s.1 t)) := by
    simpa [riemannSectionSum_apply hr _ s] using tendsto_riemannSum_Icc_aux hr hsec_cont
  exact tendsto_nhds_unique hlim1 hlim2

/-- Interval-integral form of `truncatedIntegralSection_apply`:
`f^{(r)}(s) = ∫ t in 0..r, rkhsKernelCT H s.1 t` for `0 ≤ r`. -/
theorem truncatedIntegralSection_apply_interval
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    {r : ℝ} (hr : 0 ≤ r) (s : Set.Ici (0 : ℝ)) :
    ⇑(truncatedIntegralSection hcont r) s = ∫ t in (0 : ℝ)..r, rkhsKernelCT H s.1 t := by
  rw [truncatedIntegralSection_apply hcont hr s, intervalIntegral.integral_of_le hr,
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Squared Hilbert-space norm formula for `truncatedIntegralSection hcont r`: `‖f^{(r)}‖² = ∫ t
in Set.Icc 0 r, ∫ s in Set.Icc 0 r, rkhsKernelCT H t s`
for `0 ≤ r`. -/
theorem norm_truncatedIntegralSection_sq
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    {r : ℝ} (hr : 0 ≤ r) :
    ‖truncatedIntegralSection hcont r‖ ^ 2 =
      ∫ t in Set.Icc 0 r, ∫ s in Set.Icc 0 r, rkhsKernelCT H t s := by
  have hlim1 : Tendsto (fun n : ℕ ↦ ‖riemannSectionSum H r n‖ ^ 2) atTop
      (𝓝 (‖truncatedIntegralSection hcont r‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto (truncatedIntegralSection hcont r)).comp
      (tendsto_riemannSectionSum hcont hr)
  have hlim2 : Tendsto (fun n : ℕ ↦ ‖riemannSectionSum H r n‖ ^ 2) atTop
      (𝓝 (∫ t in Set.Icc 0 r, ∫ s in Set.Icc 0 r, rkhsKernelCT H t s)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hK : ContinuousOn (Function.uncurry (rkhsKernelCT H)) (Set.Icc 0 r ×ˢ Set.Icc 0 r) :=
      hcont.mono (Set.prod_mono Set.Icc_subset_Ici_self Set.Icc_subset_Ici_self)
    obtain ⟨N, hN⟩ := approx_doubleRiemannSum_Icc hr hK hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, ← real_inner_self_eq_norm_sq,
      inner_riemannSectionSum_riemannSectionSum hr n n]
    exact hN n hn n hn
  exact tendsto_nhds_unique hlim1 hlim2

/-- Inner-product integral formula for `truncatedIntegralSection hcont r`:
`⟪f^{(r)}, g⟫_H = ∫ t in Set.Icc 0 r, extendIciZero g t` for all `g ∈ H` and `0 ≤ r`. -/
theorem inner_truncatedIntegralSection
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    {r : ℝ} (hr : 0 ≤ r) (g : H) :
    ⟪truncatedIntegralSection hcont r, g⟫_ℝ = ∫ t in Set.Icc 0 r, extendIciZero g t := by
  have hlim1 : Tendsto (fun n : ℕ ↦ ⟪riemannSectionSum H r n, g⟫_ℝ) atTop
      (𝓝 ⟪truncatedIntegralSection hcont r, g⟫_ℝ) :=
    (tendsto_riemannSectionSum hcont hr).inner tendsto_const_nhds
  have hg_cont : ContinuousOn (extendIciZero g) (Set.Icc 0 r) :=
    (continuousOn_extendIciZero_Ici hcont g).mono Set.Icc_subset_Ici_self
  have hlim2 : Tendsto (fun n : ℕ ↦ ⟪riemannSectionSum H r n, g⟫_ℝ) atTop
      (𝓝 (∫ t in Set.Icc 0 r, extendIciZero g t)) := by
    simpa [inner_riemannSectionSum hr _ g] using tendsto_riemannSum_Icc_aux hr hg_cont
  exact tendsto_nhds_unique hlim1 hlim2

/-- Squared norm of the increment `f^{(r₂)} - f^{(r₁)}` for `0 ≤ r₁ ≤ r₂`:
`‖f^{(r₂)} - f^{(r₁)}‖² = ∫ t in Set.Icc r₁ r₂, ∫ s in Set.Icc r₁ r₂, rkhsKernelCT H t s`. -/
theorem norm_truncatedIntegralSection_sub_sq
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hrr : r₁ ≤ r₂) :
    ‖truncatedIntegralSection hcont r₂ - truncatedIntegralSection hcont r₁‖ ^ 2 =
      ∫ t in Set.Icc r₁ r₂, ∫ s in Set.Icc r₁ r₂, rkhsKernelCT H t s := by
  let d : H := truncatedIntegralSection hcont r₂ - truncatedIntegralSection hcont r₁
  have hr₂ : 0 ≤ r₂ := hr₁.trans hrr
  have hsub12 : Set.Icc r₁ r₂ ⊆ Set.Ici (0 : ℝ) := fun s hs ↦ hr₁.trans hs.1
  have hd_apply : ∀ t ∈ Set.Ici (0 : ℝ),
      extendIciZero d t = ∫ s in Set.Icc r₁ r₂, rkhsKernelCT H t s := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have hk_cont : ContinuousOn (fun s ↦ rkhsKernelCT H t s) (Set.Ici (0 : ℝ)) :=
      hcont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht0, hs⟩
    have h01 : IntervalIntegrable (fun s ↦ rkhsKernelCT H t s) volume 0 r₁ :=
      (hk_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hr₁
    have h12 : IntervalIntegrable (fun s ↦ rkhsKernelCT H t s) volume r₁ r₂ :=
      (hk_cont.mono hsub12).intervalIntegrable_of_Icc hrr
    have hadj := intervalIntegral.integral_add_adjacent_intervals h01 h12
    have hdiff : ⇑d ⟨t, ht0⟩ =
        (∫ s in Set.Icc 0 r₂, rkhsKernelCT H t s) -
          ∫ s in Set.Icc 0 r₁, rkhsKernelCT H t s := by
      change (⇑(truncatedIntegralSection hcont r₂ - truncatedIntegralSection hcont r₁))
        ⟨t, ht0⟩ = _
      rw [RKHS.coe_sub, Pi.sub_apply,
        truncatedIntegralSection_apply hcont hr₂ ⟨t, ht0⟩,
        truncatedIntegralSection_apply hcont hr₁ ⟨t, ht0⟩]
    rw [extendIciZero_of_nonneg _ ht0, hdiff, MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hr₂, ← intervalIntegral.integral_of_le hr₁,
      ← intervalIntegral.integral_of_le hrr]
    linarith
  have hd_cont : ContinuousOn (extendIciZero d) (Set.Ici (0 : ℝ)) :=
    continuousOn_extendIciZero_Ici hcont d
  have hd01 : IntervalIntegrable (extendIciZero d) volume 0 r₁ :=
    (hd_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hr₁
  have hd12 : IntervalIntegrable (extendIciZero d) volume r₁ r₂ :=
    (hd_cont.mono hsub12).intervalIntegrable_of_Icc hrr
  have hd_adj := intervalIntegral.integral_add_adjacent_intervals hd01 hd12
  rw [← real_inner_self_eq_norm_sq]
  change ⟪d, d⟫_ℝ = _
  rw [show d = truncatedIntegralSection hcont r₂ - truncatedIntegralSection hcont r₁ from rfl,
    inner_sub_left, inner_truncatedIntegralSection hcont hr₂ d,
    inner_truncatedIntegralSection hcont hr₁ d,
    MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hr₂, ← intervalIntegral.integral_of_le hr₁,
    sub_eq_of_eq_add' hd_adj.symm, intervalIntegral.integral_of_le hrr,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun t ht ↦ hd_apply t (hr₁.trans ht.1)

private lemma tendsto_tail_integral_abs_atTop {k : ℝ → ℝ → ℝ} (hk : IsIntegrableKernelCT k) :
    Tendsto (fun R : ℝ ↦ ∫ p in Set.Ici R ×ˢ Set.Ici R, |k p.1 p.2|) atTop (𝓝 0) := by
  let μ := volume.restrict (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
  have hk_abs : Integrable (fun p : ℝ × ℝ ↦ |k p.1 p.2|) μ := hk.abs
  have hlim : Tendsto
      (fun R : ℝ ↦ ∫ p, (Set.Ici R ×ˢ Set.Ici R).indicator (fun q ↦ |k q.1 q.2|) p ∂μ)
      atTop (𝓝 (∫ _ : ℝ × ℝ, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p : ℝ × ℝ ↦ |k p.1 p.2|)
      (Eventually.of_forall fun R ↦
        hk_abs.aestronglyMeasurable.indicator (measurableSet_Ici.prod measurableSet_Ici))
      (Eventually.of_forall fun R ↦ Eventually.of_forall fun p ↦ ?_) hk_abs
      (Eventually.of_forall fun p ↦ ?_)
    · by_cases hp : p ∈ Set.Ici R ×ˢ Set.Ici R
      · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_abs]
      · rw [Set.indicator_of_notMem hp, norm_zero]; exact abs_nonneg _
    · have hev : (fun R : ℝ ↦ (Set.Ici R ×ˢ Set.Ici R).indicator (fun q ↦ |k q.1 q.2|) p) =ᶠ[atTop]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [eventually_gt_atTop (max p.1 p.2)] with R hR
        rw [Set.indicator_of_notMem]
        rintro ⟨hp1, _⟩
        have hp1' : R ≤ p.1 := hp1
        linarith [le_max_left p.1 p.2]
      exact tendsto_const_nhds.congr' hev.symm
  rw [integral_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [integral_indicator (measurableSet_Ici.prod measurableSet_Ici),
    Measure.restrict_restrict_of_subset
      (Set.prod_mono (Set.Ici_subset_Ici.mpr hR) (Set.Ici_subset_Ici.mpr hR))]


private lemma exists_cutoff_step {k : ℝ → ℝ → ℝ} (hk : IsIntegrableKernelCT k)
    (m : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, m ≤ r ∧ ∫ p in Set.Ici r ×ˢ Set.Ici r, |k p.1 p.2| ≤ ε := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_tail_integral_abs_atTop hk) ε hε
  refine ⟨max m N, le_max_left m N, ?_⟩
  have hlt := hN (max m N) (le_max_right m N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (setIntegral_nonneg (measurableSet_Ici.prod measurableSet_Ici) fun _ _ ↦ abs_nonneg _)] at hlt
  exact hlt.le

/-- Existence of a strictly increasing unbounded cutoff sequence `r : ℕ → ℝ` (`n ≤ r n`) satisfying
the integrable kernel tail bound `∫_{[r n, ∞)²} |rkhsKernelCT H| ≤ 1 / (n + 1)` from
Appendix A-B. -/
theorem exists_strictMono_cutoff_seq
    (hk : IsIntegrableKernelCT (rkhsKernelCT H)) :
    ∃ r : ℕ → ℝ, StrictMono r ∧ (∀ n : ℕ, (n : ℝ) ≤ r n) ∧
      ∀ n : ℕ, ∫ p in Set.Ici (r n) ×ˢ Set.Ici (r n), |rkhsKernelCT H p.1 p.2| ≤
        1 / ((n : ℝ) + 1) := by
  let P : ℕ → ℝ → Prop := fun n x ↦
    (n : ℝ) ≤ x ∧ ∫ p in Set.Ici x ×ˢ Set.Ici x, |rkhsKernelCT H p.1 p.2| ≤ 1 / ((n : ℝ) + 1)
  let build : ∀ n : ℕ, {x : ℝ // P n x} := fun n ↦
    Nat.recOn (motive := fun n ↦ {x : ℝ // P n x}) n
      (let hex := exists_cutoff_step hk 0 (show (0 : ℝ) < 1 / ((0 : ℕ) + 1 : ℝ) by positivity)
      ⟨Classical.choose hex, by simpa [P] using Classical.choose_spec hex⟩)
      (fun k ih ↦
        let hex := exists_cutoff_step hk (max ((k + 1 : ℕ) : ℝ) (ih.1 + 1))
          (show (0 : ℝ) < 1 / (((k + 1 : ℕ) : ℝ) + 1) by positivity)
        ⟨Classical.choose hex,
          ⟨(le_max_left _ _).trans (Classical.choose_spec hex).1,
            (Classical.choose_spec hex).2⟩⟩)
  let r : ℕ → ℝ := fun n ↦ (build n).1
  have hr_step : ∀ n : ℕ, r n < r (n + 1) := fun n ↦ by
    dsimp [r, build]
    have h := (Classical.choose_spec (exists_cutoff_step hk
      (max (((n + 1 : ℕ) : ℝ)) ((build n).1 + 1))
      (show (0 : ℝ) < 1 / (((n + 1 : ℕ) : ℝ) + 1) by positivity))).1
    exact lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans h)
  exact ⟨r, strictMono_nat_of_lt_succ hr_step, fun n ↦ (build n).2.1, fun n ↦ (build n).2.2⟩

/-- Appendix A-B increment bound and Cauchy sequence property along any non-decreasing cutoff
sequence `r : ℕ → ℝ` (`0 ≤ r n`) satisfying `∫_{[r n, ∞)²} |rkhsKernelCT H| ≤ 1 / (n + 1)`. -/
theorem cauchySeq_cutoff_truncatedIntegralSection
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H))
    {r : ℕ → ℝ} (hr_mono : Monotone r) (hr_nonneg : ∀ n, 0 ≤ r n)
    (hr_tail : ∀ n, ∫ p in Set.Ici (r n) ×ˢ Set.Ici (r n), |rkhsKernelCT H p.1 p.2| ≤
      1 / ((n : ℝ) + 1)) :
    (∀ {m n : ℕ}, m ≤ n →
        ‖truncatedIntegralSection hcont (r n) - truncatedIntegralSection hcont (r m)‖ ^ 2 ≤
          1 / ((m : ℝ) + 1)) ∧
      CauchySeq (fun n : ℕ ↦ truncatedIntegralSection hcont (r n)) := by
  have hbound : ∀ {m n : ℕ}, m ≤ n →
      ‖truncatedIntegralSection hcont (r n) - truncatedIntegralSection hcont (r m)‖ ^ 2 ≤
        1 / ((m : ℝ) + 1) := by
    intro m n hmn
    have hrm : 0 ≤ r m := hr_nonneg m
    have hrr : r m ≤ r n := hr_mono hmn
    rw [norm_truncatedIntegralSection_sub_sq hcont hrm hrr]
    let B : Set (ℝ × ℝ) := Set.Icc (r m) (r n) ×ˢ Set.Icc (r m) (r n)
    have hB_sub_tail : B ⊆ Set.Ici (r m) ×ˢ Set.Ici (r m) :=
      Set.prod_mono Set.Icc_subset_Ici_self Set.Icc_subset_Ici_self
    have hB_sub_ici : B ⊆ Set.Ici 0 ×ˢ Set.Ici 0 :=
      hB_sub_tail.trans (Set.prod_mono (Set.Ici_subset_Ici.mpr hrm) (Set.Ici_subset_Ici.mpr hrm))
    have hK_box : IntegrableOn (Function.uncurry (rkhsKernelCT H)) B (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hcont.mono hB_sub_ici).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hprod : (∫ t in Set.Icc (r m) (r n), ∫ s in Set.Icc (r m) (r n), rkhsKernelCT H t s) =
        ∫ p in B, rkhsKernelCT H p.1 p.2 := by
      have h := (MeasureTheory.setIntegral_prod (Function.uncurry (rkhsKernelCT H)) hK_box).symm
      simpa only [Measure.volume_eq_prod, Function.uncurry] using h
    have htail_int : IntegrableOn (fun p : ℝ × ℝ ↦ |rkhsKernelCT H p.1 p.2|)
        (Set.Ici (r m) ×ˢ Set.Ici (r m)) :=
      hk.abs.mono_set (Set.prod_mono (Set.Ici_subset_Ici.mpr hrm) (Set.Ici_subset_Ici.mpr hrm))
    calc
      (∫ t in Set.Icc (r m) (r n), ∫ s in Set.Icc (r m) (r n), rkhsKernelCT H t s) =
          ∫ p in B, rkhsKernelCT H p.1 p.2 := hprod
      _ ≤ ∫ p in B, |rkhsKernelCT H p.1 p.2| :=
          setIntegral_mono_on (by rwa [Measure.volume_eq_prod]) (htail_int.mono_set hB_sub_tail)
            (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ le_abs_self _
      _ ≤ ∫ p in Set.Ici (r m) ×ˢ Set.Ici (r m), |rkhsKernelCT H p.1 p.2| :=
          MeasureTheory.integral_mono_measure (Measure.restrict_mono hB_sub_tail le_rfl)
            (Eventually.of_forall fun _ ↦ abs_nonneg _) htail_int
      _ ≤ 1 / ((m : ℝ) + 1) := hr_tail m
  refine ⟨fun hmn ↦ hbound hmn, Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sq_pos_of_pos hε)
  refine ⟨N, fun n hn m hm ↦ ?_⟩
  have hsq : ‖truncatedIntegralSection hcont (r n) - truncatedIntegralSection hcont (r m)‖ ^ 2 <
      ε ^ 2 := by
    rcases le_total m n with hmn | hnm
    · refine lt_of_le_of_lt (hbound hmn) ?_
      refine lt_of_le_of_lt ?_ hN
      gcongr
    · rw [norm_sub_rev]
      refine lt_of_le_of_lt (hbound hnm) ?_
      refine lt_of_le_of_lt ?_ hN
      gcongr
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε.le]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq

private lemma integrableOn_and_le_of_isIntegrableKernelCT
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H)) (g : H) :
    IntegrableOn (extendIciZero g) (Set.Ici (0 : ℝ)) ∧
      (∫ s in Set.Ici (0 : ℝ), |extendIciZero g s|) ≤
        ‖g‖ * Real.sqrt (∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ),
          |rkhsKernelCT H p.1 p.2|) := by
  let Ck : ℝ := ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ), |rkhsKernelCT H p.1 p.2|
  refine integrableOn_and_le_of_quadForm_bound hcont ?_ g
  intro r hr w hw_cont hw_le
  have hw1 : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1) (Set.Icc 0 r ×ˢ Set.Icc 0 r) :=
    hw_cont.comp continuousOn_fst fun p hp ↦ hp.1
  have hw2 : ContinuousOn (fun p : ℝ × ℝ ↦ w p.2) (Set.Icc 0 r ×ˢ Set.Icc 0 r) :=
    hw_cont.comp continuousOn_snd fun p hp ↦ hp.2
  have hK_cont : ContinuousOn (Function.uncurry fun t s ↦ w t * w s * rkhsKernelCT H t s)
      (Set.Icc 0 r ×ˢ Set.Icc 0 r) :=
    (hw1.mul hw2).mul (hcont.mono (Set.prod_mono Set.Icc_subset_Ici_self Set.Icc_subset_Ici_self))
  have hprod_eq : (∫ t in Set.Icc 0 r, ∫ s in Set.Icc 0 r, w t * w s * rkhsKernelCT H t s) =
      ∫ p in Set.Icc 0 r ×ˢ Set.Icc 0 r, w p.1 * w p.2 * rkhsKernelCT H p.1 p.2 := by
    have hInt : IntegrableOn (Function.uncurry fun t s ↦ w t * w s * rkhsKernelCT H t s)
        (Set.Icc 0 r ×ˢ Set.Icc 0 r) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hK_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have h := (MeasureTheory.setIntegral_prod
      (Function.uncurry fun t s ↦ w t * w s * rkhsKernelCT H t s) hInt).symm
    simpa only [Measure.volume_eq_prod, Function.uncurry] using h
  rw [hprod_eq]
  have hk_abs : IntegrableOn (Function.uncurry fun t s ↦ |rkhsKernelCT H t s|)
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) := hk.abs
  have hsub : Set.Icc (0 : ℝ) r ×ˢ Set.Icc (0 : ℝ) r ⊆
      Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) :=
    Set.prod_mono Set.Icc_subset_Ici_self Set.Icc_subset_Ici_self
  calc
    (∫ p in Set.Icc 0 r ×ˢ Set.Icc 0 r, w p.1 * w p.2 * rkhsKernelCT H p.1 p.2) ≤
        ∫ p in Set.Icc 0 r ×ˢ Set.Icc 0 r, |rkhsKernelCT H p.1 p.2| := by
      refine setIntegral_mono_on
        (hK_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
        (hk_abs.mono_set hsub) (measurableSet_Icc.prod measurableSet_Icc) fun p hp ↦ ?_
      calc
        w p.1 * w p.2 * rkhsKernelCT H p.1 p.2 ≤
            |w p.1 * w p.2 * rkhsKernelCT H p.1 p.2| := le_abs_self _
        _ = (|w p.1| * |w p.2|) * |rkhsKernelCT H p.1 p.2| := by
          rw [abs_mul, abs_mul]
        _ ≤ (1 * 1) * |rkhsKernelCT H p.1 p.2| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hw_le p.1 hp.1) (hw_le p.2 hp.2) (abs_nonneg _) zero_le_one)
            (abs_nonneg _)
        _ = |rkhsKernelCT H p.1 p.2| := by ring
    _ ≤ Ck :=
      MeasureTheory.integral_mono_measure (Measure.restrict_mono hsub le_rfl)
        (Eventually.of_forall fun _ ↦ abs_nonneg _) hk_abs

/-- In a continuous-time scalar RKHS `H` over `[0, ∞)`, if `rkhsKernelCT H` is continuous on
`[0, ∞)²` and integrable on `[0, ∞)²`, then every `g ∈ H` is integrable on `[0, ∞)`. -/
theorem integrableOn_of_isIntegrableKernelCT
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H)) (g : H) :
    IntegrableOn (extendIciZero g) (Set.Ici (0 : ℝ)) :=
  (integrableOn_and_le_of_isIntegrableKernelCT hcont hk g).1

/-- In a continuous-time scalar RKHS `H` over `[0, ∞)`, if `rkhsKernelCT H` is continuous and
integrable on `[0, ∞)²`, then `rkhsKernelCT H` satisfies `IsStableKernelCT`. -/
theorem isStableKernelCT_rkhsKernelCT_of_isIntegrableKernelCT
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H)) :
    IsStableKernelCT (rkhsKernelCT H) :=
  (integrableOn_iff_isStableKernelCT_of_continuousOn hcont).mp
    (integrableOn_of_isIntegrableKernelCT hcont hk)

private noncomputable def dcGainCTCLM
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H)) : H →L[ℝ] ℝ := by
  let Ck : ℝ := ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ), |rkhsKernelCT H p.1 p.2|
  let Llin : H →ₗ[ℝ] ℝ :=
    { toFun g := dcGainCT (extendIciZero g)
      map_add' g₁ g₂ := by
        rw [RKHS.coe_add, extendIciZero_add]
        exact dcGainCT_add (integrableOn_of_isIntegrableKernelCT hcont hk g₁)
          (integrableOn_of_isIntegrableKernelCT hcont hk g₂)
      map_smul' c g := by
        change dcGainCT (extendIciZero ⇑(c • g)) = c * dcGainCT (extendIciZero ⇑g)
        rw [RKHS.coe_smul, extendIciZero_smul, dcGainCT_smul] }
  refine LinearMap.mkContinuous Llin (Real.sqrt Ck) fun g ↦ ?_
  rw [Real.norm_eq_abs]
  calc
    |dcGainCT (extendIciZero g)| ≤ ∫ s in Set.Ici (0 : ℝ), |extendIciZero g s| :=
      abs_dcGainCT_le _
    _ ≤ ‖g‖ * Real.sqrt Ck := (integrableOn_and_le_of_isIntegrableKernelCT hcont hk g).2
    _ = Real.sqrt Ck * ‖g‖ := mul_comm _ _

/-- The continuous-time steady-state (DC) gain representer `φ₀ ∈ H` associated with a continuous
integrable reproducing kernel `rkhsKernelCT H` on `[0, ∞)²`. -/
noncomputable def dcRepCT
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H)) : H :=
  inputConvRep (dcGainCTCLM hcont hk)

/-- Riesz representation of the continuous-time steady-state gain operator:
`⟪dcRepCT hcont hk, g⟫_H = dcGainCT (extendIciZero g)` for all `g ∈ H`. -/
@[simp, grind =]
theorem inner_dcRepCT
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H)) (g : H) :
    ⟪dcRepCT hcont hk, g⟫_ℝ = dcGainCT (extendIciZero g) :=
  inner_inputConvRep (dcGainCTCLM hcont hk) g

/-- Symmetric form `dcGainCT (extendIciZero g) = ⟪dcRepCT hcont hk, g⟫_H` of the continuous-time
steady-state gain representation. -/
theorem dcGainCT_eq_inner_dcRepCT
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H)) (g : H) :
    dcGainCT (extendIciZero g) = ⟪dcRepCT hcont hk, g⟫_ℝ :=
  (inner_dcRepCT hcont hk g).symm

/-- Pointwise kernel-integral formula
`(dcRepCT hcont hk)(t) = ∫ s in Set.Ici 0, rkhsKernelCT H t.1 s` for all `t ∈ [0, ∞)`. -/
theorem dcRepCT_apply
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H)) (t : Set.Ici (0 : ℝ)) :
    ⇑(dcRepCT hcont hk) t =
      ∫ s in Set.Ici (0 : ℝ), rkhsKernelCT H t.1 s := by
  rw [← inner_rkhsSection (dcRepCT hcont hk) t, inner_dcRepCT hcont hk, dcGainCT_def]
  refine setIntegral_congr_fun measurableSet_Ici fun s hs ↦ ?_
  have hs0 : 0 ≤ s := hs
  rw [extendIciZero_of_nonneg _ hs0, rkhsSection_apply, rkhsScalarKernel_symm,
    rkhsKernelCT_of_nonneg H t.2 hs0]

/-- Squared Hilbert-space norm formula for `dcRepCT hcont hk`, both as the double integral over
`[0, ∞) × [0, ∞)` and as the iterated integral over `[0, ∞)`. -/
theorem dcRepCT_norm_sq
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H)) :
    ‖dcRepCT hcont hk‖ ^ 2 = ⟪dcRepCT hcont hk, dcRepCT hcont hk⟫_ℝ ∧
      ‖dcRepCT hcont hk‖ ^ 2 =
        ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ), rkhsKernelCT H p.1 p.2 ∧
      ‖dcRepCT hcont hk‖ ^ 2 =
        ∫ t in Set.Ici (0 : ℝ), ∫ s in Set.Ici (0 : ℝ), rkhsKernelCT H t s := by
  have hself : ‖dcRepCT hcont hk‖ ^ 2 = ⟪dcRepCT hcont hk, dcRepCT hcont hk⟫_ℝ :=
    (real_inner_self_eq_norm_sq (dcRepCT hcont hk)).symm
  have hiter : ‖dcRepCT hcont hk‖ ^ 2 =
      ∫ t in Set.Ici (0 : ℝ), ∫ s in Set.Ici (0 : ℝ), rkhsKernelCT H t s := by
    rw [hself, inner_dcRepCT hcont hk, dcGainCT_def]
    refine setIntegral_congr_fun measurableSet_Ici fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht
    rw [extendIciZero_of_nonneg _ ht0, dcRepCT_apply hcont hk ⟨t, ht0⟩]
  have hprod : (∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ), rkhsKernelCT H p.1 p.2) =
      ∫ t in Set.Ici (0 : ℝ), ∫ s in Set.Ici (0 : ℝ), rkhsKernelCT H t s := by
    have hk' : IntegrableOn (Function.uncurry (rkhsKernelCT H))
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (isIntegrableKernelCT_iff _).mp hk
    have h := MeasureTheory.setIntegral_prod (Function.uncurry (rkhsKernelCT H)) hk'
    simpa only [Measure.volume_eq_prod, Function.uncurry] using h
  exact ⟨hself, hiter.trans hprod.symm, hiter⟩

/-- Non-vanishing of `dcRepCT hcont hk` when there exists `τ ∈ [0, ∞)` with non-zero kernel
integral `∫ s in [0, ∞), rkhsKernelCT H τ s ≠ 0`. -/
theorem dcRepCT_ne_zero
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H))
    (hne : ∃ τ ∈ Set.Ici (0 : ℝ), (∫ s in Set.Ici (0 : ℝ), rkhsKernelCT H τ s) ≠ 0) :
    dcRepCT hcont hk ≠ 0 := by
  rcases hne with ⟨τ, hτ_mem, hτ⟩
  intro hzero
  have hval := dcRepCT_apply hcont hk ⟨τ, hτ_mem⟩
  rw [hzero, RKHS.coe_zero, Pi.zero_apply] at hval
  exact hτ hval.symm

/-- Strong Hilbert-space convergence `truncatedIntegralSection hcont r → dcRepCT hcont hk` as
`r → ∞`. -/
theorem tendsto_truncatedIntegralSection_dcRepCT
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H)) :
    Tendsto (truncatedIntegralSection hcont) atTop (𝓝 (dcRepCT hcont hk)) := by
  let μ2 := volume.restrict (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
  let μ1 := volume.restrict (Set.Ici (0 : ℝ))
  let J : ℝ := ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ), rkhsKernelCT H p.1 p.2
  have hk_int : Integrable (fun p : ℝ × ℝ ↦ rkhsKernelCT H p.1 p.2) μ2 :=
    (isIntegrableKernelCT_iff _).mp hk
  have hk_abs : Integrable (fun p : ℝ × ℝ ↦ |rkhsKernelCT H p.1 p.2|) μ2 := hk.abs
  have h1 : Tendsto (fun r : ℝ ↦ ‖truncatedIntegralSection hcont r‖ ^ 2) atTop (𝓝 J) := by
    have hdct : Tendsto
        (fun r : ℝ ↦ ∫ p, (Set.Icc 0 r ×ˢ Set.Icc 0 r).indicator
          (fun q : ℝ × ℝ ↦ rkhsKernelCT H q.1 q.2) p ∂μ2)
        atTop (𝓝 J) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun p : ℝ × ℝ ↦ |rkhsKernelCT H p.1 p.2|)
        (Eventually.of_forall fun r ↦
          hk_int.aestronglyMeasurable.indicator (measurableSet_Icc.prod measurableSet_Icc))
        (Eventually.of_forall fun r ↦ Eventually.of_forall fun p ↦ ?_) hk_abs ?_
      · by_cases hp : p ∈ Set.Icc 0 r ×ˢ Set.Icc 0 r
        · rw [Set.indicator_of_mem hp, Real.norm_eq_abs]
        · rw [Set.indicator_of_notMem hp, norm_zero]; exact abs_nonneg _
      · rw [ae_restrict_iff' (measurableSet_Ici.prod measurableSet_Ici)]
        refine Eventually.of_forall fun p hp ↦ ?_
        have hev : (fun r : ℝ ↦ (Set.Icc 0 r ×ˢ Set.Icc 0 r).indicator
            (fun q : ℝ × ℝ ↦ rkhsKernelCT H q.1 q.2) p) =ᶠ[atTop]
            fun _ ↦ rkhsKernelCT H p.1 p.2 := by
          filter_upwards [eventually_ge_atTop (max p.1 p.2)] with r hr
          have hp1 : 0 ≤ p.1 := hp.1
          have hp2 : 0 ≤ p.2 := hp.2
          rw [Set.indicator_of_mem
            (show p ∈ Set.Icc (0 : ℝ) r ×ˢ Set.Icc (0 : ℝ) r from
              ⟨⟨hp1, (le_max_left p.1 p.2).trans hr⟩,
               ⟨hp2, (le_max_right p.1 p.2).trans hr⟩⟩)]
        exact tendsto_const_nhds.congr' hev.symm
    refine hdct.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    have hsub : Set.Icc (0 : ℝ) r ×ˢ Set.Icc (0 : ℝ) r ⊆ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) :=
      Set.prod_mono Set.Icc_subset_Ici_self Set.Icc_subset_Ici_self
    have hK_box : IntegrableOn (Function.uncurry (rkhsKernelCT H))
        (Set.Icc (0 : ℝ) r ×ˢ Set.Icc (0 : ℝ) r) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hcont.mono hsub).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hprod := (MeasureTheory.setIntegral_prod (Function.uncurry (rkhsKernelCT H)) hK_box).symm
    simp only [Function.uncurry] at hprod
    rw [integral_indicator (measurableSet_Icc.prod measurableSet_Icc),
      Measure.restrict_restrict_of_subset hsub, Measure.volume_eq_prod, ← hprod,
      norm_truncatedIntegralSection_sq hcont hr]
  let φ₀ : H := dcRepCT hcont hk
  have hd_int : Integrable (extendIciZero φ₀) μ1 :=
    integrableOn_of_isIntegrableKernelCT hcont hk φ₀
  have h2 : Tendsto (fun r : ℝ ↦ ⟪truncatedIntegralSection hcont r, φ₀⟫_ℝ)
      atTop (𝓝 J) := by
    have hdct : Tendsto
        (fun r : ℝ ↦ ∫ t, (Set.Icc (0 : ℝ) r).indicator
          (extendIciZero φ₀) t ∂μ1)
        atTop (𝓝 (∫ t, extendIciZero φ₀ t ∂μ1)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun t : ℝ ↦ |extendIciZero φ₀ t|)
        (Eventually.of_forall fun r ↦ hd_int.aestronglyMeasurable.indicator measurableSet_Icc)
        (Eventually.of_forall fun r ↦ Eventually.of_forall fun t ↦ ?_) hd_int.abs ?_
      · by_cases ht : t ∈ Set.Icc (0 : ℝ) r
        · rw [Set.indicator_of_mem ht, Real.norm_eq_abs]
        · rw [Set.indicator_of_notMem ht, norm_zero]; exact abs_nonneg _
      · rw [ae_restrict_iff' measurableSet_Ici]
        refine Eventually.of_forall fun t ht ↦ ?_
        have hev : (fun r : ℝ ↦ (Set.Icc (0 : ℝ) r).indicator
            (extendIciZero φ₀) t) =ᶠ[atTop]
            fun _ ↦ extendIciZero φ₀ t := by
          filter_upwards [eventually_ge_atTop t] with r hr
          rw [Set.indicator_of_mem (show t ∈ Set.Icc (0 : ℝ) r from ⟨ht, hr⟩)]
        exact tendsto_const_nhds.congr' hev.symm
    have hJ : (∫ t, extendIciZero φ₀ t ∂μ1) = J := by
      rw [← dcGainCT_def, dcGainCT_eq_inner_dcRepCT hcont hk, ← (dcRepCT_norm_sq hcont hk).1,
        (dcRepCT_norm_sq hcont hk).2.1]
    rw [hJ] at hdct
    refine hdct.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    rw [integral_indicator measurableSet_Icc,
      Measure.restrict_restrict_of_subset Set.Icc_subset_Ici_self,
      inner_truncatedIntegralSection hcont hr]
  have hsq_zero : Tendsto
      (fun r : ℝ ↦ ‖truncatedIntegralSection hcont r - dcRepCT hcont hk‖ ^ 2) atTop (𝓝 0) := by
    have h := (h1.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul h2)).add
      (tendsto_const_nhds (x := ‖dcRepCT hcont hk‖ ^ 2))
    have h0 : J - 2 * J + ‖dcRepCT hcont hk‖ ^ 2 = 0 := by
      rw [(dcRepCT_norm_sq hcont hk).2.1]; ring
    rw [h0] at h
    exact h.congr fun r ↦ (norm_sub_sq_real _ _).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun r ↦ Real.sqrt_sq (norm_nonneg _)

/-- Strong convergence `f^{(r_n)} → dcRepCT hcont hk` along any unbounded cutoff sequence
`r : ℕ → ℝ` (`Tendsto r atTop atTop`). -/
theorem tendsto_cutoff_truncatedIntegralSection_dcRepCT
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H))
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun n : ℕ ↦ truncatedIntegralSection hcont (r n)) atTop (𝓝 (dcRepCT hcont hk)) :=
  (tendsto_truncatedIntegralSection_dcRepCT hcont hk).comp hr

/-- Non-emptiness, closedness, and convexity of the continuous-time steady-state constraint set
`steadyStateConstraintSet (dcRepCT hcont hk) δ_low δ_high` under the non-zero section-integral
assumption. -/
theorem steadyStateConstraintSet_dcRepCT_nonempty_isClosed_convex
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H))
    (hne : ∃ τ ∈ Set.Ici (0 : ℝ), (∫ s in Set.Ici (0 : ℝ), rkhsKernelCT H τ s) ≠ 0)
    {δ_low δ_high : ℝ} (hδ : δ_low ≤ δ_high) :
    (steadyStateConstraintSet (dcRepCT hcont hk) δ_low δ_high).Nonempty ∧
      IsClosed (steadyStateConstraintSet (dcRepCT hcont hk) δ_low δ_high) ∧
      Convex ℝ (steadyStateConstraintSet (dcRepCT hcont hk) δ_low δ_high) :=
  steadyStateConstraintSet_nonempty_isClosed_convex (dcRepCT_ne_zero hcont hk hne) hδ

/-- Extended-real non-emptiness, closedness, and convexity of the continuous-time steady-state
constraint set `steadyStateConstraintSetEReal (dcRepCT hcont hk) δ_low δ_high` under the non-zero
section-integral assumption. -/
theorem steadyStateConstraintSetEReal_dcRepCT_nonempty_isClosed_convex
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H))
    (hne : ∃ τ ∈ Set.Ici (0 : ℝ), (∫ s in Set.Ici (0 : ℝ), rkhsKernelCT H τ s) ≠ 0)
    {δ_low δ_high : EReal} (hδ : δ_low ≤ δ_high) (hlow : δ_low ≠ ⊤) (hhigh : δ_high ≠ ⊥) :
    (steadyStateConstraintSetEReal (dcRepCT hcont hk) δ_low δ_high).Nonempty ∧
      IsClosed (steadyStateConstraintSetEReal (dcRepCT hcont hk) δ_low δ_high) ∧
      Convex ℝ (steadyStateConstraintSetEReal (dcRepCT hcont hk) δ_low δ_high) :=
  steadyStateConstraintSetEReal_nonempty_isClosed_convex
    (dcRepCT_ne_zero hcont hk hne) hδ hlow hhigh

end ContinuousTimeDCRepresenter

/-! ### Section 3: Continuous-Time Causal Input Convolution Functionals and Representers -/

section InputConvolutionCT

/-- In a continuous-time scalar RKHS `H` over `[0, ∞)`, if `L : H →L[ℝ] ℝ` represents the causal
input convolution `convOpCT u τ (extendIciZero g)`, then
`(inputConvRep L)(t) = ∫ s in [0, ∞), rkhsKernelCT H t.1 s * u (τ - s)`. -/
theorem inputConvRep_apply_eq_convOpCT
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ] (L : H →L[ℝ] ℝ) (u : ℝ → ℝ) (τ : ℝ)
    (hL : ∀ g : H, L g = convOpCT u τ (extendIciZero g)) (t : Set.Ici (0 : ℝ)) :
    ⇑(inputConvRep (H := H) L) t =
      ∫ s in Set.Ici (0 : ℝ), rkhsKernelCT H t.1 s * u (τ - s) := by
  rw [inputConvRep_apply, hL (rkhsSection H t), convOpCT_def]
  refine setIntegral_congr_fun measurableSet_Ici fun s hs ↦ ?_
  have hs0 : 0 ≤ s := hs
  rw [extendIciZero_of_nonneg _ hs0, rkhsSection_apply, rkhsScalarKernel_symm,
    rkhsKernelCT_of_nonneg H t.2 hs0]

/-- Continuous linear causal input-convolution functional `L_τ^u : H →L[ℝ] ℝ` on a continuous
integrable continuous-time RKHS `H` for any measurable bounded reversed input `s ↦ u (τ - s)`. -/
noncomputable def convOpCTBoundedCLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ]
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H))
    {u : ℝ → ℝ} {τ M : ℝ}
    (hu_meas : AEStronglyMeasurable (fun s ↦ u (τ - s)) (volume.restrict (Set.Ici (0 : ℝ))))
    (hu_bdd : ∀ s ∈ Set.Ici (0 : ℝ), |u (τ - s)| ≤ M) : H →L[ℝ] ℝ := by
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  let Ck : ℝ := ∫ p in Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ), |rkhsKernelCT H p.1 p.2|
  have hM : 0 ≤ M :=
    le_trans (abs_nonneg (u (τ - 0))) (hu_bdd 0 (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl))
  have hint_prod : ∀ g : H,
      IntegrableOn (fun s ↦ extendIciZero g s * u (τ - s)) (Set.Ici (0 : ℝ)) := by
    intro g
    have hg := integrableOn_of_isIntegrableKernelCT hcont hk g
    refine (hg.abs.const_mul M).mono' (hg.aestronglyMeasurable.mul hu_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hu_bdd s hs) (abs_nonneg _)
  let Llin : H →ₗ[ℝ] ℝ :=
    { toFun g := convOpCT u τ (extendIciZero g)
      map_add' g₁ g₂ := by
        rw [RKHS.coe_add, extendIciZero_add]
        exact convOpCT_add u τ (hint_prod g₁) (hint_prod g₂)
      map_smul' c g := by
        change convOpCT u τ (extendIciZero ⇑(c • g)) = c * convOpCT u τ (extendIciZero ⇑g)
        rw [RKHS.coe_smul, extendIciZero_smul, convOpCT_smul] }
  refine LinearMap.mkContinuous Llin (M * Real.sqrt Ck) fun g ↦ ?_
  rw [Real.norm_eq_abs]
  change |convOpCT u τ (extendIciZero g)| ≤ _
  rw [convOpCT_def]
  calc
    |∫ s, extendIciZero g s * u (τ - s) ∂μ| ≤
        ∫ s, |extendIciZero g s * u (τ - s)| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun s ↦ extendIciZero (⇑g) s * u (τ - s))
    _ ≤ ∫ s, M * |extendIciZero g s| ∂μ := by
      refine integral_mono_ae (hint_prod g).abs
        ((integrableOn_of_isIntegrableKernelCT hcont hk g).abs.const_mul M) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hu_bdd s hs) (abs_nonneg _)
    _ = M * ∫ s, |extendIciZero g s| ∂μ := integral_const_mul M _
    _ ≤ M * (‖g‖ * Real.sqrt Ck) :=
      mul_le_mul_of_nonneg_left (integrableOn_and_le_of_isIntegrableKernelCT hcont hk g).2 hM
    _ = M * Real.sqrt Ck * ‖g‖ := by ring

@[simp, grind =]
theorem convOpCTBoundedCLM_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ]
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H))
    {u : ℝ → ℝ} {τ M : ℝ}
    (hu_meas : AEStronglyMeasurable (fun s ↦ u (τ - s)) (volume.restrict (Set.Ici (0 : ℝ))))
    (hu_bdd : ∀ s ∈ Set.Ici (0 : ℝ), |u (τ - s)| ≤ M) (g : H) :
    convOpCTBoundedCLM hcont hk hu_meas hu_bdd g = convOpCT u τ (extendIciZero g) := by rfl

/-- Pointwise kernel-convolution formula for
`inputConvRep (convOpCTBoundedCLM hcont hk hu_meas hu_bdd)`. -/
theorem inputConvRep_convOpCTBoundedCLM_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (Set.Ici (0 : ℝ)) ℝ]
    (hcont : ContinuousOn (Function.uncurry (rkhsKernelCT H))
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (hk : IsIntegrableKernelCT (rkhsKernelCT H))
    {u : ℝ → ℝ} {τ M : ℝ}
    (hu_meas : AEStronglyMeasurable (fun s ↦ u (τ - s)) (volume.restrict (Set.Ici (0 : ℝ))))
    (hu_bdd : ∀ s ∈ Set.Ici (0 : ℝ), |u (τ - s)| ≤ M) (t : Set.Ici (0 : ℝ)) :
    ⇑(inputConvRep (convOpCTBoundedCLM hcont hk hu_meas hu_bdd)) t =
      ∫ s in Set.Ici (0 : ℝ), rkhsKernelCT H t.1 s * u (τ - s) :=
  inputConvRep_apply_eq_convOpCT (convOpCTBoundedCLM hcont hk hu_meas hu_bdd) u τ
    (convOpCTBoundedCLM_apply hcont hk hu_meas hu_bdd) t

end InputConvolutionCT

end Papers.arxiv_2111_00409
