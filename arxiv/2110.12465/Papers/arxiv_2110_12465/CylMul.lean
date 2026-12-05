module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Floridia, H. Takase, M. Yamamoto, "A
   Carleman estimate and an energy method for a first-order symmetric hyperbolic system",
   arXiv:2110.12465, https://arxiv.org/abs/2110.12465, DOI: https://doi.org/10.3934/ipi.2022016.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12465.AllDimGreen

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sobolev Multiplication by `C¹(closure Q)` and Smooth Mollified Approximation

Provides `C¹(closure Q)` calculus helpers, continuous linear multiplication
`w1pMulC1L` / `h1CylMulC1` on `W^{1,2}(Q)` and `H¹(Q; ℝ^N)`, and smooth `C_c^∞` mollified
approximations for functions in `C¹(closure Q)` agreeing a.e. with a `W^{1,2}(Q)` class.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_12465

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal InnerProductSpace Topology

section C1Multiplication

private theorem ae_eq_of_set_eq {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (hst : s = t) {f g : α → β} (h : f =ᵐ[μ.restrict s] g) :
    f =ᵐ[μ.restrict t] g := hst ▸ h

private theorem exists_bounds_on_closure_c1 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {S : Set E} (hS : Bornology.IsBounded S)
    {φ : E → ℝ} (hφ : IsC1OnClosure S φ) :
    ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧
      (∀ z ∈ closure S, |φ z| ≤ M₀) ∧
      (∀ z ∈ closure S, ‖fderiv ℝ φ z‖ ≤ M₁) := by
  obtain ⟨W, hW, hSW, hcd⟩ := (isC1OnClosure_iff S φ).mp hφ
  have hcpt : IsCompact (closure S) := hS.isCompact_closure
  obtain ⟨M₀, hM₀⟩ := hcpt.exists_bound_of_continuousOn (hcd.continuousOn.mono hSW)
  have hfd : ContinuousOn (fderiv ℝ φ) (closure S) :=
    (hcd.continuousOn_fderiv_of_isOpen hW le_rfl).mono hSW
  obtain ⟨M₁, hM₁⟩ := hcpt.exists_bound_of_continuousOn hfd
  refine ⟨max M₀ 0, max M₁ 0, le_max_right _ _, le_max_right _ _,
    fun z hz => ?_, fun z hz => (hM₁ z hz).trans (le_max_left _ _)⟩
  rw [← Real.norm_eq_abs]
  exact (hM₀ z hz).trans (le_max_left _ _)

private theorem exists_c1_cutoff_on_closure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (hS : Bornology.IsBounded S)
    {g : E → ℝ} (hg : IsC1OnClosure S g) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x ∈ closure S, ∀ᶠ y in 𝓝 x, χ y = 1) ∧
      HasCompactSupport χ ∧ ContDiff ℝ 1 (fun z => χ z • g z) := by
  obtain ⟨W, hW, hSW, hcd⟩ := (isC1OnClosure_iff S g).mp hg
  have hcpt : IsCompact (closure S) := hS.isCompact_closure
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cs, hχ_ts⟩ :=
    hcpt.exists_contDiff_cutoff_eventuallyEq_one hW hSW
  exact ⟨χ, hχ_cd, hχ_one, hχ_cs,
    hcd.contDiff_smul_of_tsupport_subset hW (hχ_cd.of_le (by simp)).contDiffOn hχ_ts⟩

theorem mkST_mem_closure_cylOpenSet {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : ℝ} (hT : 0 < T) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    mkST x t ∈ closure (cylOpenSet Ω T) := by
  let e : SpaceTime d ≃ₜ EuclideanSpace ℝ (Fin d) × ℝ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).toHomeomorph
  have hpre : cylOpenSet Ω T = e ⁻¹' (Ω ×ˢ Ioo 0 T) := by
    rw [cylOpenSet_def]
    rfl
  rw [hpre, ← e.preimage_closure (Ω ×ˢ Ioo 0 T), closure_prod_eq, closure_Ioo hT.ne]
  have he : e (mkST x t) = (x, t) := by
    rw [mkST_def]
    rfl
  rw [mem_preimage, he, mem_prod]
  exact ⟨hx, ht⟩

theorem isC1OnClosure_bounds {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩb : Bornology.IsBounded Ω) (T : ℝ) {φ : SpaceTime d → ℝ}
    (hφ : IsC1OnClosure (cylOpenSet Ω T) φ) :
    ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧
      (∀ z ∈ closure (cylOpenSet Ω T), |φ z| ≤ M₀) ∧
      (∀ z ∈ closure (cylOpenSet Ω T), ‖fderiv ℝ φ z‖ ≤ M₁) :=
  exists_bounds_on_closure_c1 (isBounded_cylOpenSet hΩb T) hφ

theorem isC1OnClosure_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {f g : E → ℝ} (hf : IsC1OnClosure S f) (hg : IsC1OnClosure S g) :
    IsC1OnClosure S (fun z => f z * g z) := by
  obtain ⟨Wf, hWf, hSWf, hcdf⟩ := (isC1OnClosure_iff S f).mp hf
  obtain ⟨Wg, hWg, hSWg, hcdg⟩ := (isC1OnClosure_iff S g).mp hg
  rw [isC1OnClosure_iff]
  exact ⟨Wf ∩ Wg, hWf.inter hWg, subset_inter hSWf hSWg,
    (hcdf.mono inter_subset_left).mul (hcdg.mono inter_subset_right)⟩

theorem isC1OnClosure_exp_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (s : ℝ) {φ : E → ℝ} (hφ : IsC1OnClosure S φ) :
    IsC1OnClosure S (fun z => Real.exp (s * φ z)) := by
  obtain ⟨W, hW, hSW, hcd⟩ := (isC1OnClosure_iff S φ).mp hφ
  rw [isC1OnClosure_iff]
  exact ⟨W, hW, hSW, (contDiffOn_const.mul hcd).exp⟩

theorem stDeriv_exp_mul {d : ℕ} {S : Set (SpaceTime d)} (s : ℝ) {φ : SpaceTime d → ℝ}
    (hφ : IsC1OnClosure S φ) {z : SpaceTime d} (hz : z ∈ closure S) (k : Fin (d + 1)) :
    stDeriv k (fun w => Real.exp (s * φ w)) z =
      s * stDeriv k φ z * Real.exp (s * φ z) := by
  obtain ⟨W, hW, hSW, hcd⟩ := (isC1OnClosure_iff S φ).mp hφ
  have hdiff : DifferentiableAt ℝ φ z :=
    (hcd.differentiableOn one_ne_zero z (hSW hz)).differentiableAt (hW.mem_nhds (hSW hz))
  have hmul : HasFDerivAt (fun w => s * φ w) (s • fderiv ℝ φ z) z :=
    hdiff.hasFDerivAt.const_mul s
  have hexp : HasFDerivAt (fun w => Real.exp (s * φ w))
      (Real.exp (s * φ z) • (s • fderiv ℝ φ z)) z :=
    hmul.exp
  rw [stDeriv_def, hexp.fderiv, stDeriv_def]
  simp only [smul_apply, smul_eq_mul]
  ring

theorem isC1OnClosure_testFunction {d : ℕ} (S : Set (SpaceTime d))
    (ψ : 𝓓((⊤ : Opens (SpaceTime d)), ℝ)) :
    IsC1OnClosure S (ψ : SpaceTime d → ℝ) := by
  rw [isC1OnClosure_iff]
  exact ⟨univ, isOpen_univ, subset_univ _, (ψ.contDiff.of_le (by simp)).contDiffOn⟩

private theorem w1pMulC1_aux {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} {φ : SpaceTime d → ℝ}
    (hφ : IsC1OnClosure (cylOpenSet Ω T) φ)
    (u : TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2) :
    ∃ v : TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2,
      TauCeti.W1p.value v =ᵐ[volume.restrict (cylOpen hΩ.isOpen T : Set (SpaceTime d))]
        (fun z => φ z * TauCeti.W1p.value u z) ∧
      TauCeti.W1p.gradient v =ᵐ[volume.restrict (cylOpen hΩ.isOpen T : Set (SpaceTime d))]
        (fun z => φ z • TauCeti.W1p.gradient u z +
          TauCeti.W1p.value u z • gradient φ z) := by
  let Q := cylOpen hΩ.isOpen T
  have hQeq : (Q : Set (SpaceTime d)) = cylOpenSet Ω T := coe_cylOpen hΩ.isOpen T
  obtain ⟨W, hW, hQW, hcd⟩ := (isC1OnClosure_iff (cylOpenSet Ω T) φ).mp hφ
  obtain ⟨M₀, M₁, _, _, hφ_bd, hfd_bd⟩ := isC1OnClosure_bounds hΩ.isBounded T hφ
  have hQ_meas : MeasurableSet (Q : Set (SpaceTime d)) := Q.isOpen.measurableSet
  have hcont_φQ : ContinuousOn φ (Q : Set (SpaceTime d)) :=
    hcd.continuousOn.mono (hQeq ▸ subset_closure.trans hQW)
  have hmφ : AEStronglyMeasurable φ (volume.restrict (Q : Set (SpaceTime d))) :=
    hcont_φQ.aestronglyMeasurable hQ_meas
  have hval_mem : MemLp (fun z => φ z * TauCeti.W1p.value u z) 2
      (volume.restrict (Q : Set (SpaceTime d))) := by
    have hmeas : AEStronglyMeasurable (fun z => φ z * TauCeti.W1p.value u z)
        (volume.restrict (Q : Set (SpaceTime d))) :=
      hmφ.mul (Lp.aestronglyMeasurable _)
    refine ((Lp.memLp (TauCeti.W1p.value u)).norm.const_mul M₀).mono' hmeas ?_
    filter_upwards [ae_restrict_mem hQ_meas] with z hz
    rw [hQeq] at hz
    have hle : |φ z| ≤ M₀ := hφ_bd z (subset_closure hz)
    calc
      ‖φ z * TauCeti.W1p.value u z‖
        = |φ z| * ‖TauCeti.W1p.value u z‖ := by simp [Real.norm_eq_abs]
      _ ≤ M₀ * ‖TauCeti.W1p.value u z‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have hgrad_aesm : AEStronglyMeasurable
      (fun z => φ z • TauCeti.W1p.gradient u z + TauCeti.W1p.value u z • gradient φ z)
      (volume.restrict (Q : Set (SpaceTime d))) := by
    have hm_gradφ : AEStronglyMeasurable (gradient φ)
        (volume.restrict (Q : Set (SpaceTime d))) := by
      have hcont : ContinuousOn (gradient φ) (Q : Set (SpaceTime d)) := by
        rw [hQeq]
        exact (InnerProductSpace.toDual ℝ (SpaceTime d)).symm.continuous.comp_continuousOn
          ((hcd.continuousOn_fderiv_of_isOpen hW le_rfl).mono (subset_closure.trans hQW))
      exact hcont.aestronglyMeasurable hQ_meas
    exact (hmφ.smul (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u))).add
      ((Lp.aestronglyMeasurable (TauCeti.W1p.value u)).smul hm_gradφ)
  have hgrad_mem : MemLp
      (fun z => φ z • TauCeti.W1p.gradient u z + TauCeti.W1p.value u z • gradient φ z) 2
      (volume.restrict (Q : Set (SpaceTime d))) := by
    have hbound_lp : MemLp
        (fun z => M₀ * ‖TauCeti.W1p.gradient u z‖ + M₁ * ‖TauCeti.W1p.value u z‖) 2
        (volume.restrict (Q : Set (SpaceTime d))) :=
      ((Lp.memLp (TauCeti.W1p.gradient u)).norm.const_mul M₀).add
        ((Lp.memLp (TauCeti.W1p.value u)).norm.const_mul M₁)
    refine hbound_lp.mono' hgrad_aesm ?_
    filter_upwards [ae_restrict_mem hQ_meas] with z hz
    rw [hQeq] at hz
    have h1 : |φ z| ≤ M₀ := hφ_bd z (subset_closure hz)
    have h2 : ‖gradient φ z‖ ≤ M₁ := by
      rw [gradient, LinearIsometryEquiv.norm_map]
      exact hfd_bd z (subset_closure hz)
    calc
      ‖φ z • TauCeti.W1p.gradient u z + TauCeti.W1p.value u z • gradient φ z‖
        ≤ ‖φ z • TauCeti.W1p.gradient u z‖ + ‖TauCeti.W1p.value u z • gradient φ z‖ :=
          norm_add_le _ _
      _ = |φ z| * ‖TauCeti.W1p.gradient u z‖ + ‖TauCeti.W1p.value u z‖ * ‖gradient φ z‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ M₀ * ‖TauCeti.W1p.gradient u z‖ + ‖TauCeti.W1p.value u z‖ * M₁ := by gcongr
      _ = M₀ * ‖TauCeti.W1p.gradient u z‖ + M₁ * ‖TauCeti.W1p.value u z‖ := by ring
  have hweak : TauCeti.HasWeakFDerivOn volume Q (hval_mem.toLp _)
      (fun z => innerSL ℝ ((hgrad_mem.toLp _ : _) z)) := by
    have hcdQ : ContDiffOn ℝ 1 φ (Q : Set (SpaceTime d)) :=
      hcd.mono (hQeq ▸ subset_closure.trans hQW)
    have hprod := (TauCeti.W1p.hasWeakFDerivOn u).contDiffOn_smul_of_ne_zero hcdQ one_ne_zero
    have hcongr : TauCeti.HasWeakFDerivOn volume Q (fun z => φ z • TauCeti.W1p.value u z)
        (fun z => innerSL ℝ
          (φ z • TauCeti.W1p.gradient u z + TauCeti.W1p.value u z • gradient φ z)) := by
      refine hprod.congr_ae_deriv ?_
      filter_upwards [ae_restrict_mem hQ_meas] with z hz
      rw [hQeq] at hz
      have hdiffφ : DifferentiableAt ℝ φ z :=
        (hcd.differentiableOn one_ne_zero z (hQW (subset_closure hz))).differentiableAt
          (hW.mem_nhds (hQW (subset_closure hz)))
      ext v
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, inner_add_left, real_inner_smul_left, smul_eq_mul]
      have hfg : fderiv ℝ φ z v = ⟪gradient φ z, v⟫_ℝ := by
        rw [← InnerProductSpace.toDual_apply_apply]
        congr 1
        exact (hasGradientAt_iff_hasFDerivAt.mp hdiffφ.hasGradientAt).fderiv
      rw [hfg]
      ring
    refine (hcongr.congr_ae hval_mem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hgrad_mem.coeFn_toLp] with z hz
    rw [hz]
  refine ⟨TauCeti.W1p.mk (hval_mem.toLp _) (hgrad_mem.toLp _) hweak, ?_, ?_⟩
  · rw [TauCeti.W1p.value_mk]
    exact hval_mem.coeFn_toLp
  · rw [TauCeti.W1p.gradient_mk]
    exact hgrad_mem.coeFn_toLp

private def w1pMulC1Fun {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} {φ : SpaceTime d → ℝ}
    (hφ : IsC1OnClosure (cylOpenSet Ω T) φ)
    (u : TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2) :
    TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2 :=
  (w1pMulC1_aux hΩ hφ u).choose

private theorem w1pMulC1Fun_add {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} {φ : SpaceTime d → ℝ}
    (hφ : IsC1OnClosure (cylOpenSet Ω T) φ)
    (u₁ u₂ : TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2) :
    w1pMulC1Fun hΩ hφ (u₁ + u₂) = w1pMulC1Fun hΩ hφ u₁ + w1pMulC1Fun hΩ hφ u₂ := by
  apply TauCeti.W1p.ext_value
  apply Lp.ext
  have h1 := (w1pMulC1_aux hΩ hφ (u₁ + u₂)).choose_spec.1
  have h2 := (w1pMulC1_aux hΩ hφ u₁).choose_spec.1
  have h3 := (w1pMulC1_aux hΩ hφ u₂).choose_spec.1
  have hadd := TauCeti.W1p.value_add_ae u₁ u₂
  have hadd' := TauCeti.W1p.value_add_ae (w1pMulC1Fun hΩ hφ u₁) (w1pMulC1Fun hΩ hφ u₂)
  dsimp only [w1pMulC1Fun] at hadd'
  filter_upwards [h1, h2, h3, hadd, hadd'] with z hz1 hz2 hz3 hz4 hz5
  dsimp only [w1pMulC1Fun]
  rw [hz1, hz5, Pi.add_apply, hz2, hz3, hz4, Pi.add_apply, mul_add]

private theorem w1pMulC1Fun_smul {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} {φ : SpaceTime d → ℝ}
    (hφ : IsC1OnClosure (cylOpenSet Ω T) φ) (c : ℝ)
    (u : TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2) :
    w1pMulC1Fun hΩ hφ (c • u) = c • w1pMulC1Fun hΩ hφ u := by
  apply TauCeti.W1p.ext_value
  apply Lp.ext
  have h1 := (w1pMulC1_aux hΩ hφ (c • u)).choose_spec.1
  have h2 := (w1pMulC1_aux hΩ hφ u).choose_spec.1
  have hsm := TauCeti.W1p.value_smul_ae c u
  have hsm' := TauCeti.W1p.value_smul_ae c (w1pMulC1Fun hΩ hφ u)
  dsimp only [w1pMulC1Fun] at hsm'
  filter_upwards [h1, h2, hsm, hsm'] with z hz1 hz2 hz3 hz4
  dsimp only [w1pMulC1Fun]
  rw [hz1, hz4, Pi.smul_apply, smul_eq_mul, hz2, hz3, Pi.smul_apply, smul_eq_mul]
  ring

private theorem w1pMulC1Fun_bound {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} {φ : SpaceTime d → ℝ}
    (hφ : IsC1OnClosure (cylOpenSet Ω T) φ) {M₀ M₁ : ℝ}
    (hφ_bd : ∀ z ∈ closure (cylOpenSet Ω T), |φ z| ≤ M₀)
    (hfd_bd : ∀ z ∈ closure (cylOpenSet Ω T), ‖fderiv ℝ φ z‖ ≤ M₁)
    (u : TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2) :
    ‖w1pMulC1Fun hΩ hφ u‖ ≤ Real.sqrt (2 * M₀ ^ 2 + 2 * (M₀ ^ 2 + M₁ ^ 2)) * ‖u‖ := by
  let v := w1pMulC1Fun hΩ hφ u
  have hQ_meas : MeasurableSet (cylOpen hΩ.isOpen T : Set (SpaceTime d)) :=
    (cylOpen hΩ.isOpen T).isOpen.measurableSet
  have hv_val : TauCeti.W1p.value v =ᵐ[volume.restrict (cylOpen hΩ.isOpen T : Set (SpaceTime d))]
      fun z => φ z * TauCeti.W1p.value u z :=
    (w1pMulC1_aux hΩ hφ u).choose_spec.1
  have hv_grad :
      TauCeti.W1p.gradient v =ᵐ[volume.restrict (cylOpen hΩ.isOpen T : Set (SpaceTime d))]
        fun z => φ z • TauCeti.W1p.gradient u z + TauCeti.W1p.value u z • gradient φ z :=
    (w1pMulC1_aux hΩ hφ u).choose_spec.2
  have hVsq : ‖TauCeti.W1p.value v‖ ^ 2 ≤ M₀ ^ 2 * ‖TauCeti.W1p.value u‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq v,
      ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq u, ← MeasureTheory.integral_const_mul]
    have hint1 : Integrable (fun z => (TauCeti.W1p.value v z) ^ 2)
        (volume.restrict (cylOpen hΩ.isOpen T : Set (SpaceTime d))) := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (Lp.memLp (TauCeti.W1p.value v)).integrable_norm_pow two_ne_zero
    have hint2 : Integrable (fun z => M₀ ^ 2 * (TauCeti.W1p.value u z) ^ 2)
        (volume.restrict (cylOpen hΩ.isOpen T : Set (SpaceTime d))) := by
      refine Integrable.const_mul ?_ _
      simpa [Real.norm_eq_abs, sq_abs] using
        (Lp.memLp (TauCeti.W1p.value u)).integrable_norm_pow two_ne_zero
    refine integral_mono_ae hint1 hint2 ?_
    filter_upwards [hv_val, ae_restrict_mem hQ_meas] with z hz hzq
    rw [coe_cylOpen hΩ.isOpen T] at hzq
    rw [hz]
    have hφb := hφ_bd z (subset_closure hzq)
    nlinarith [sq_nonneg (TauCeti.W1p.value u z), sq_le_sq' (abs_le.mp hφb).1 (abs_le.mp hφb).2]
  have hGsq : ‖TauCeti.W1p.gradient v‖ ^ 2 ≤
      2 * M₀ ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2 +
        2 * M₁ ^ 2 * ‖TauCeti.W1p.value u‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq v,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u,
      ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq u]
    have hint1 : Integrable (fun z => ‖TauCeti.W1p.gradient v z‖ ^ 2)
        (volume.restrict (cylOpen hΩ.isOpen T : Set (SpaceTime d))) := by
      simpa using (Lp.memLp (TauCeti.W1p.gradient v)).integrable_norm_pow two_ne_zero
    have hint_g : Integrable (fun z => ‖TauCeti.W1p.gradient u z‖ ^ 2)
        (volume.restrict (cylOpen hΩ.isOpen T : Set (SpaceTime d))) := by
      simpa using (Lp.memLp (TauCeti.W1p.gradient u)).integrable_norm_pow two_ne_zero
    have hint_u : Integrable (fun z => (TauCeti.W1p.value u z) ^ 2)
        (volume.restrict (cylOpen hΩ.isOpen T : Set (SpaceTime d))) := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (Lp.memLp (TauCeti.W1p.value u)).integrable_norm_pow two_ne_zero
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add (hint_g.const_mul _) (hint_u.const_mul _)]
    refine integral_mono_ae hint1 ((hint_g.const_mul _).add (hint_u.const_mul _)) ?_
    filter_upwards [hv_grad, ae_restrict_mem hQ_meas] with z hz hzq
    rw [coe_cylOpen hΩ.isOpen T] at hzq
    rw [hz]
    have hφb := hφ_bd z (subset_closure hzq)
    have hgb : ‖gradient φ z‖ ≤ M₁ := by
      rw [gradient, LinearIsometryEquiv.norm_map]
      exact hfd_bd z (subset_closure hzq)
    have htri : ‖φ z • TauCeti.W1p.gradient u z + TauCeti.W1p.value u z • gradient φ z‖ ≤
        M₀ * ‖TauCeti.W1p.gradient u z‖ + M₁ * |TauCeti.W1p.value u z| := by
      calc
        ‖φ z • TauCeti.W1p.gradient u z + TauCeti.W1p.value u z • gradient φ z‖
          ≤ ‖φ z • TauCeti.W1p.gradient u z‖ + ‖TauCeti.W1p.value u z • gradient φ z‖ :=
            norm_add_le _ _
        _ = |φ z| * ‖TauCeti.W1p.gradient u z‖ + |TauCeti.W1p.value u z| * ‖gradient φ z‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ M₀ * ‖TauCeti.W1p.gradient u z‖ + |TauCeti.W1p.value u z| * M₁ := by gcongr
        _ = M₀ * ‖TauCeti.W1p.gradient u z‖ + M₁ * |TauCeti.W1p.value u z| := by ring
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (M₀ * ‖TauCeti.W1p.gradient u z‖ - M₁ * |TauCeti.W1p.value u z|),
      sq_abs (TauCeti.W1p.value u z)]
  have hnorm_sq : ‖v‖ ^ 2 ≤ (2 * M₀ ^ 2 + 2 * (M₀ ^ 2 + M₁ ^ 2)) * ‖u‖ ^ 2 := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u]
    have h0 : M₀ ^ 2 * ‖TauCeti.W1p.value u‖ ^ 2 +
        (2 * M₀ ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2 + 2 * M₁ ^ 2 * ‖TauCeti.W1p.value u‖ ^ 2) ≤
        (2 * M₀ ^ 2 + 2 * (M₀ ^ 2 + M₁ ^ 2)) *
          (‖TauCeti.W1p.value u‖ ^ 2 + ‖TauCeti.W1p.gradient u‖ ^ 2) := by
      nlinarith [sq_nonneg M₀, sq_nonneg M₁, sq_nonneg ‖TauCeti.W1p.value u‖,
        sq_nonneg ‖TauCeti.W1p.gradient u‖]
    linarith
  have hsqrt_sq : (Real.sqrt (2 * M₀ ^ 2 + 2 * (M₀ ^ 2 + M₁ ^ 2)) * ‖u‖) ^ 2 =
      (2 * M₀ ^ 2 + 2 * (M₀ ^ 2 + M₁ ^ 2)) * ‖u‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [norm_nonneg v,
    mul_nonneg (Real.sqrt_nonneg (2 * M₀ ^ 2 + 2 * (M₀ ^ 2 + M₁ ^ 2))) (norm_nonneg u)]

private theorem exists_w1pMulC1Fun_opBound {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} {φ : SpaceTime d → ℝ}
    (hφ : IsC1OnClosure (cylOpenSet Ω T) φ) :
    ∃ C : ℝ, ∀ u : TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2,
      ‖w1pMulC1Fun hΩ hφ u‖ ≤ C * ‖u‖ := by
  obtain ⟨M₀, M₁, _, _, hφ_bd, hfd_bd⟩ := isC1OnClosure_bounds hΩ.isBounded T hφ
  exact ⟨Real.sqrt (2 * M₀ ^ 2 + 2 * (M₀ ^ 2 + M₁ ^ 2)),
    fun u => w1pMulC1Fun_bound hΩ hφ hφ_bd hfd_bd u⟩

/-- Continuous linear multiplication operator on `W^{1,2}(Q)` by a `C¹(closure Q)` scalar. -/
def w1pMulC1L {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} {φ : SpaceTime d → ℝ}
    (hφ : IsC1OnClosure (cylOpenSet Ω T) φ) :
    TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2 →L[ℝ]
      TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2 :=
  let f : TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2 →ₗ[ℝ]
      TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2 :=
    { toFun := w1pMulC1Fun hΩ hφ
      map_add' := w1pMulC1Fun_add hΩ hφ
      map_smul' := w1pMulC1Fun_smul hΩ hφ }
  f.mkContinuous (exists_w1pMulC1Fun_opBound hΩ hφ).choose
    (exists_w1pMulC1Fun_opBound hΩ hφ).choose_spec

theorem value_w1pMulC1L_ae {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} {φ : SpaceTime d → ℝ}
    (hφ : IsC1OnClosure (cylOpenSet Ω T) φ)
    (u : TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2) :
    TauCeti.W1p.value (w1pMulC1L hΩ hφ u) =ᵐ[volume.restrict (cylOpenSet Ω T)]
      fun z => φ z * TauCeti.W1p.value u z :=
  ae_eq_of_set_eq (coe_cylOpen hΩ.isOpen T) (w1pMulC1_aux hΩ hφ u).choose_spec.1

theorem gradient_w1pMulC1L_ae {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} {φ : SpaceTime d → ℝ}
    (hφ : IsC1OnClosure (cylOpenSet Ω T) φ)
    (u : TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2) :
    TauCeti.W1p.gradient (w1pMulC1L hΩ hφ u) =ᵐ[volume.restrict (cylOpenSet Ω T)]
      fun z => φ z • TauCeti.W1p.gradient u z + TauCeti.W1p.value u z • gradient φ z :=
  ae_eq_of_set_eq (coe_cylOpen hΩ.isOpen T) (w1pMulC1_aux hΩ hφ u).choose_spec.2

/-- Componentwise multiplication of `u ∈ H¹(Q; ℝ^N)` by a `C¹(closure Q)` scalar function. -/
def h1CylMulC1 {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} {φ : SpaceTime d → ℝ}
    (hφ : IsC1OnClosure (cylOpenSet Ω T) φ) (u : H1Cyl hΩ.isOpen T N) : H1Cyl hΩ.isOpen T N :=
  WithLp.toLp 2 fun i => w1pMulC1L hΩ hφ (u i)

theorem h1CylMulC1_def {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} {φ : SpaceTime d → ℝ}
    (hφ : IsC1OnClosure (cylOpenSet Ω T) φ) (u : H1Cyl hΩ.isOpen T N) :
    h1CylMulC1 hΩ hφ u = WithLp.toLp 2 fun i => w1pMulC1L hΩ hφ (u i) := by
  rw [h1CylMulC1]

@[simp]
theorem h1CylMulC1_apply {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} {φ : SpaceTime d → ℝ}
    (hφ : IsC1OnClosure (cylOpenSet Ω T) φ) (u : H1Cyl hΩ.isOpen T N) (i : Fin N) :
    h1CylMulC1 hΩ hφ u i = w1pMulC1L hΩ hφ (u i) := by
  rw [h1CylMulC1_def]

theorem h1ValVec_h1CylMulC1_ae {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} {φ : SpaceTime d → ℝ}
    (hφ : IsC1OnClosure (cylOpenSet Ω T) φ) (u : H1Cyl hΩ.isOpen T N) :
    h1ValVec (h1CylMulC1 hΩ hφ u) =ᵐ[volume.restrict (cylOpenSet Ω T)]
      fun z => φ z • h1ValVec u z := by
  have hcomp : ∀ i : Fin N, ∀ᵐ z ∂volume.restrict (cylOpenSet Ω T),
      TauCeti.W1p.value (w1pMulC1L hΩ hφ (u i)) z = φ z * TauCeti.W1p.value (u i) z :=
    fun i => value_w1pMulC1L_ae hΩ hφ (u i)
  rw [← Filter.eventually_all] at hcomp
  filter_upwards [hcomp] with z hz
  ext i
  rw [h1ValVec_apply, h1CylMulC1_apply, hz i, PiLp.smul_apply, smul_eq_mul, h1ValVec_apply]

theorem h1PartialVec_h1CylMulC1_ae {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} {φ : SpaceTime d → ℝ}
    (hφ : IsC1OnClosure (cylOpenSet Ω T) φ) (u : H1Cyl hΩ.isOpen T N) (k : Fin (d + 1)) :
    h1PartialVec (h1CylMulC1 hΩ hφ u) k =ᵐ[volume.restrict (cylOpenSet Ω T)]
      fun z => φ z • h1PartialVec u k z + stDeriv k φ z • h1ValVec u z := by
  obtain ⟨W, hW, hQW, hcd⟩ := (isC1OnClosure_iff (cylOpenSet Ω T) φ).mp hφ
  have hcomp : ∀ i : Fin N, ∀ᵐ z ∂volume.restrict (cylOpenSet Ω T),
      TauCeti.W1p.gradient (w1pMulC1L hΩ hφ (u i)) z =
        φ z • TauCeti.W1p.gradient (u i) z + TauCeti.W1p.value (u i) z • gradient φ z :=
    fun i => gradient_w1pMulC1L_ae hΩ hφ (u i)
  rw [← Filter.eventually_all] at hcomp
  filter_upwards [hcomp,
    ae_restrict_mem (isOpen_cylOpenSet hΩ.isOpen T).measurableSet] with z hz hzq
  have hdiffφ : DifferentiableAt ℝ φ z :=
    (hcd.differentiableOn one_ne_zero z (hQW (subset_closure hzq))).differentiableAt
      (hW.mem_nhds (hQW (subset_closure hzq)))
  have hgrad_ip : ⟪gradient φ z, stDir k⟫_ℝ = stDeriv k φ z := by
    have hfd := (hasGradientAt_iff_hasFDerivAt.mp hdiffφ.hasGradientAt).fderiv
    rw [stDeriv_def, hfd, InnerProductSpace.toDual_apply_apply]
  ext i
  rw [h1PartialVec_apply, h1CylMulC1_apply, hz i, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, hgrad_ip, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, h1PartialVec_apply, h1ValVec_apply]
  ring

theorem tendsto_toLp_of_bounded_ae_tendsto {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (M : ℝ) (hM : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ M) (hgM : ∀ᵐ x ∂μ, ‖g x‖ ≤ M)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ n, ‖(hf n).toLp (f n) - hg.toLp g‖ ^ 2 = ∫ x, (f n x - g x) ^ 2 ∂μ := fun n => by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hf n).toLp (f n)) (hg.toLp g), (hf n).coeFn_toLp,
      hg.coeFn_toLp] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2, Real.norm_eq_abs, sq_abs]
  have hlim_sq : Tendsto (fun n => ∫ x, (f n x - g x) ^ 2 ∂μ) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : α, (0 : ℝ) ∂μ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * M) ^ 2)
      (fun n => ((hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable).pow 2)
      (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [hM n, hgM] with x h1 h2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have htri : |f n x - g x| ≤ 2 * M := by
        calc
          |f n x - g x| ≤ |f n x| + |g x| := abs_sub _ _
          _ ≤ M + M := add_le_add (by simpa [Real.norm_eq_abs] using h1)
              (by simpa [Real.norm_eq_abs] using h2)
          _ = 2 * M := by ring
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) htri 2
    · filter_upwards [ht] with x hx
      have hz : (g x - g x) ^ 2 = 0 := by ring
      rw [← hz]
      exact (hx.sub tendsto_const_nhds).pow 2
  have hlim_norm : Tendsto (fun n => Real.sqrt (‖(hf n).toLp (f n) - hg.toLp g‖ ^ 2))
      atTop (𝓝 0) := by
    have hlim' : Tendsto (fun n => ‖(hf n).toLp (f n) - hg.toLp g‖ ^ 2) atTop (𝓝 0) := by
      simpa only [hsq] using hlim_sq
    simpa only [Real.sqrt_zero] using hlim'.sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hlim_norm

theorem isC1OnClosure_testApprox {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ) {g : SpaceTime d → ℝ}
    (hg : IsC1OnClosure (cylOpenSet Ω T) g)
    {u : TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2}
    (hu : TauCeti.W1p.value u =ᵐ[volume.restrict (cylOpenSet Ω T)] g) :
    ∃ (Φ : ℕ → 𝓓((⊤ : Opens (SpaceTime d)), ℝ)) (M : ℝ),
      0 ≤ M ∧
      Tendsto (fun n => TauCeti.W1p.restrictL (le_top : cylOpen hΩ.isOpen T ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (Φ n))) atTop (𝓝 u) ∧
      (∀ n z, ‖(Φ n : SpaceTime d → ℝ) z‖ ≤ M) ∧
      (∀ z ∈ closure (cylOpenSet Ω T), ‖g z‖ ≤ M) ∧
      (∀ z ∈ closure (cylOpenSet Ω T),
        Tendsto (fun n => (Φ n : SpaceTime d → ℝ) z) atTop (𝓝 (g z))) := by
  obtain ⟨χ, _, hχ_one, hχ_cs, hg₀_cd⟩ :=
    exists_c1_cutoff_on_closure (isBounded_cylOpenSet hΩ.isBounded T) hg
  let g₀ : SpaceTime d → ℝ := fun z => χ z • g z
  have hg₀_cs : HasCompactSupport g₀ := hχ_cs.smul_right
  have hmem0 : MemLp g₀ 2 volume := hg₀_cd.continuous.memLp_of_hasCompactSupport hg₀_cs
  have hmem0_top : MemLp g₀ 2
      (volume.restrict ((⊤ : Opens (SpaceTime d)) : Set (SpaceTime d))) := by
    rwa [Opens.coe_top, Measure.restrict_univ]
  have hgrad0 : MemLp (_root_.gradient g₀) 2
      (volume.restrict ((⊤ : Opens (SpaceTime d)) : Set (SpaceTime d))) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact hg₀_cs.memLp_gradient hg₀_cd
  obtain ⟨u₀, hu₀_val, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (mu := volume) (Omega := (⊤ : Opens (SpaceTime d))) (p := 2) hg₀_cd.contDiffOn
    hmem0_top hgrad0
  have hu_eq : TauCeti.W1p.restrictL (le_top : cylOpen hΩ.isOpen T ≤ ⊤) u₀ = u := by
    apply TauCeti.W1p.ext_value
    apply Lp.ext
    have hu' : TauCeti.W1p.value u =ᵐ[volume.restrict (cylOpen hΩ.isOpen T : Set (SpaceTime d))]
        g := ae_eq_of_set_eq (coe_cylOpen hΩ.isOpen T).symm hu
    have hval1 := TauCeti.W1p.value_restrictL_ae (le_top : cylOpen hΩ.isOpen T ≤ ⊤) u₀
    have hval2 : TauCeti.W1p.value u₀ =ᵐ[volume.restrict (cylOpen hΩ.isOpen T : Set (SpaceTime d))]
        g₀ :=
      ae_restrict_of_ae_restrict_of_subset
        (show (cylOpen hΩ.isOpen T : Set (SpaceTime d)) ⊆
          ((⊤ : Opens (SpaceTime d)) : Set (SpaceTime d)) from le_top) hu₀_val
    filter_upwards [hval1, hval2, hu',
      ae_restrict_mem (cylOpen hΩ.isOpen T).isOpen.measurableSet] with z hz1 hz2 hz3 hzq
    rw [coe_cylOpen hΩ.isOpen T] at hzq
    have hχz : χ z = 1 := (hχ_one z (subset_closure hzq)).self_of_nhds
    rw [hz1, hz2, hz3]
    simp [g₀, hχz]
  let b : ℕ → ContDiffBump (0 : SpaceTime d) := fun n =>
    { rIn := (n + 2 : ℝ)⁻¹
      rOut := (n + 1 : ℝ)⁻¹
      rIn_pos := by positivity
      rIn_lt_rOut := by
        rw [inv_lt_inv₀ (by positivity) (by positivity)]
        linarith }
  have hb_tend : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := by
    have hfun : (fun n : ℕ => (b n).rOut) = fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) := by
      funext n
      simp [b, one_div]
    rw [hfun]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hg₀_int : LocallyIntegrable g₀ volume := hg₀_cd.continuous.locallyIntegrable
  let Φ : ℕ → 𝓓((⊤ : Opens (SpaceTime d)), ℝ) := fun n =>
    { toFun := (b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g₀
      contDiff' := (b n).hasCompactSupport_normed.contDiff_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (b n).contDiff_normed hg₀_int
      hasCompactSupport' := (b n).hasCompactSupport_normed.convolution
        (ContinuousLinearMap.lsmul ℝ ℝ) hg₀_cs
      tsupport_subset' := subset_univ _ }
  have hΦ_eq : ∀ n, TauCeti.W1p.restrictL (le_top : cylOpen hΩ.isOpen T ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (Φ n)) =
      TauCeti.W1p.restrictL (le_top : cylOpen hΩ.isOpen T ≤ ⊤)
        (TauCeti.W1p.normedBumpL (p := 2) (by simp) (b n) u₀) := by
    intro n
    congr 1
    apply TauCeti.W1p.ext_value
    apply Lp.ext
    have h1 : TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (Φ n)) =ᵐ[
        volume.restrict ((⊤ : Opens (SpaceTime d)) : Set (SpaceTime d))]
        (Φ n : SpaceTime d → ℝ) :=
      TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) (Φ n)
    have h2 : TauCeti.W1p.value (TauCeti.W1p.normedBumpL (p := 2) (by simp) (b n) u₀) =ᵐ[
        volume.restrict ((⊤ : Opens (SpaceTime d)) : Set (SpaceTime d))]
        (Φ n : SpaceTime d → ℝ) := by
      rw [TauCeti.W1p.value_normedBumpL]
      have hu₀_eq : TauCeti.W1p.value u₀ = hmem0_top.toLp g₀ := by
        apply Lp.ext
        exact hu₀_val.trans hmem0_top.coeFn_toLp.symm
      rw [hu₀_eq]
      have hconv := TauCeti.normedBumpLp_ae_eq_convolution (by simp) (b n) hmem0_top
      have hμ_eq : volume.restrict ((⊤ : Opens (SpaceTime d)) : Set (SpaceTime d)) = volume := by
        simp
      have hfun_eq : (b n).normed (volume.restrict ((⊤ : Opens (SpaceTime d)) : Set (SpaceTime d)))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
            volume.restrict ((⊤ : Opens (SpaceTime d)) : Set (SpaceTime d))] g₀ =
          (Φ n : SpaceTime d → ℝ) := by
        simp only [hμ_eq, Φ]
        rfl
      rwa [hfun_eq] at hconv
    exact h1.trans h2.symm
  obtain ⟨M₀, hM₀⟩ := hg₀_cs.exists_bound_of_continuous hg₀_cd.continuous
  let M := 3 * max M₀ 0
  refine ⟨Φ, M, by positivity, ?_, fun n z => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have ht1 := ((TauCeti.W1p.restrictL (mu := volume) (p := 2)
      (le_top : cylOpen hΩ.isOpen T ≤ ⊤)).continuous.tendsto u₀).comp
      (TauCeti.W1p.tendsto_normedBumpL (p := 2) (by simp) hb_tend u₀)
    simpa only [Function.comp_def, hΦ_eq, hu_eq] using ht1
  · have hdist := (b n).dist_normed_convolution_le (μ := volume) (x₀ := z) (ε := 2 * max M₀ 0)
      hg₀_cd.continuous.aestronglyMeasurable fun y _ => by
      calc
        dist (g₀ y) (g₀ z) ≤ ‖g₀ y‖ + ‖g₀ z‖ := dist_le_norm_add_norm _ _
        _ ≤ max M₀ 0 + max M₀ 0 := add_le_add ((hM₀ y).trans (le_max_left _ _))
            ((hM₀ z).trans (le_max_left _ _))
        _ = 2 * max M₀ 0 := by ring
    calc
      ‖(Φ n : SpaceTime d → ℝ) z‖
        = ‖((Φ n : SpaceTime d → ℝ) z - g₀ z) + g₀ z‖ := by ring_nf
      _ ≤ ‖(Φ n : SpaceTime d → ℝ) z - g₀ z‖ + ‖g₀ z‖ := norm_add_le _ _
      _ = dist ((Φ n : SpaceTime d → ℝ) z) (g₀ z) + ‖g₀ z‖ := by rw [dist_eq_norm]
      _ ≤ 2 * max M₀ 0 + max M₀ 0 := add_le_add hdist ((hM₀ z).trans (le_max_left _ _))
      _ = M := by ring
  · have hχz : χ z = 1 := (hχ_one z hz).self_of_nhds
    have hgz : g₀ z = g z := by simp [g₀, hχz]
    rw [← hgz]
    exact (hM₀ z).trans (by
      calc M₀ ≤ max M₀ 0 := le_max_left _ _
        _ ≤ 3 * max M₀ 0 := by linarith [le_max_right M₀ 0])
  · have hχz : χ z = 1 := (hχ_one z hz).self_of_nhds
    have hgz : g₀ z = g z := by simp [g₀, hχz]
    rw [← hgz]
    exact ContDiffBump.convolution_tendsto_right_of_continuous hb_tend hg₀_cd.continuous z

end C1Multiplication

end Papers.arxiv_2110_12465
