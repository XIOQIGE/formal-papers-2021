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

public import Papers.arxiv_2110_12465.CylMul

import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Sobolev.Trace.Estimate
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Time-Slice Traces on `W^{1,2}(Q)` and `H¹(Q; ℝ^N)`

Constructs the continuous time-slice trace `γ_t : W^{1,2}(Q) →L[ℝ] L²(Ω)` for `t ∈ [0, T]`
(`0 < T`), extends it componentwise to `H¹(Q; ℝ^N)`, and proves smooth-density convergence,
evaluation on `C¹(closure Q)` representatives, continuity in `t ∈ [0, T]` (including continuity
of the `L²(Ω)` energy), and multiplicative Leibniz rules with `C¹(closure Q)` multipliers.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_12465

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Topology

section TimeTraceHelpers

private def testRestrictL {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ) :
    𝓓((⊤ : Opens (SpaceTime d)), ℝ) →ₗ[ℝ]
      TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2 :=
  (TauCeti.W1p.restrictL (le_top : cylOpen hΩ.isOpen T ≤ ⊤)).toLinearMap.comp
    (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2)

private theorem testRestrictL_denseRange {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ) :
    DenseRange (testRestrictL hΩ T) :=
  denseRange_testFunction_cylOpen hΩ T

private theorem testFunction_value_sq_integrableOn {d : ℕ}
    (S : Set (SpaceTime d)) (ψ : 𝓓((⊤ : Opens (SpaceTime d)), ℝ)) :
    IntegrableOn (fun z => |(ψ : SpaceTime d → ℝ) z| ^ 2) S volume := by
  have hcs : HasCompactSupport (fun z => |(ψ : SpaceTime d → ℝ) z| ^ 2) :=
    ψ.hasCompactSupport.mono fun z hz h0 => hz (by simp [h0])
  exact (ψ.contDiff.continuous.abs.pow 2).integrable_of_hasCompactSupport hcs |>.integrableOn

private theorem testFunction_gradient_sq_integrableOn {d : ℕ}
    (S : Set (SpaceTime d)) (ψ : 𝓓((⊤ : Opens (SpaceTime d)), ℝ)) :
    IntegrableOn (fun z => ‖_root_.gradient (ψ : SpaceTime d → ℝ) z‖ ^ 2) S volume := by
  have hgc : Continuous (_root_.gradient (ψ : SpaceTime d → ℝ)) :=
    (InnerProductSpace.toDual ℝ (SpaceTime d)).symm.continuous.comp
      (ψ.contDiff.continuous_fderiv (by simp))
  have hcs : HasCompactSupport
      (fun z => ‖_root_.gradient (ψ : SpaceTime d → ℝ) z‖ ^ 2) := by
    refine (ψ.hasCompactSupport.fderiv ℝ).mono fun z hz h0 => ?_
    have hgrad0 : _root_.gradient (ψ : SpaceTime d → ℝ) z = 0 := by
      rw [_root_.gradient, h0, map_zero]
    simp [hgrad0] at hz
  exact (hgc.norm.pow 2).integrable_of_hasCompactSupport hcs |>.integrableOn

private theorem isFiniteMeasure_timeOmega {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) :
    IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩

private theorem continuous_mkST_time {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun τ : ℝ => mkST x τ) := by
  have h : (fun τ : ℝ => mkST x τ) =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm ∘
        fun τ => (x, τ) := by
    funext τ; rw [mkST_def]; rfl
  rw [h]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ ℝ).symm.continuous.comp
    (continuous_const.prodMk continuous_id)

private theorem continuous_mkST_space {d : ℕ} (t : ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) => mkST x t) := by
  have h : (fun x : EuclideanSpace ℝ (Fin d) => mkST x t) =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm ∘
        fun x => (x, t) := by
    funext x; rw [mkST_def]; rfl
  rw [h]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ ℝ).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

private theorem hasDerivAt_mkST_time {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    HasDerivAt (fun r : ℝ => mkST x r) (stDir 0) τ := by
  have h1 : HasDerivAt (fun r : ℝ => (x, r)) ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) τ :=
    (hasDerivAt_const τ x).prodMk (hasDerivAt_id τ)
  have h2 := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
    ℝ).symm.hasFDerivAt.comp_hasDerivAt τ h1
  have h3 : (fun r : ℝ => mkST x r) =
      ⇑(WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm ∘
        fun r => (x, r) := by
    funext r; rw [mkST_def]; rfl
  rw [h3]
  refine h2.congr_deriv ?_
  rw [stDir_zero, mkST_def]; rfl

private theorem withLp_toLp_eq_sum_single {N : ℕ} (v : Fin N → ℝ) :
    WithLp.toLp 2 v = ∑ i : Fin N, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

private theorem mulBoundedLp_memLp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {a : α → ℝ} (ha_meas : AEStronglyMeasurable a μ) {M : ℝ} (hM : ∀ᵐ x ∂μ, |a x| ≤ M)
    (f : Lp ℝ 2 μ) :
    MemLp (fun x => a x * f x) 2 μ := by
  refine ((Lp.memLp f).norm.const_mul (max M 0)).mono'
    (ha_meas.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [hM] with x hx
  change |a x * f x| ≤ max M 0 * ‖f x‖
  rw [abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left _ _)) (abs_nonneg _)

private def mulBoundedLpFun {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {a : α → ℝ} (ha_meas : AEStronglyMeasurable a μ) {M : ℝ} (hM : ∀ᵐ x ∂μ, |a x| ≤ M)
    (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (mulBoundedLp_memLp μ ha_meas hM f).toLp (fun x => a x * f x)

private theorem mulBoundedLpFun_ae {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {a : α → ℝ} (ha_meas : AEStronglyMeasurable a μ) {M : ℝ} (hM : ∀ᵐ x ∂μ, |a x| ≤ M)
    (f : Lp ℝ 2 μ) :
    mulBoundedLpFun μ ha_meas hM f =ᵐ[μ] fun x => a x * f x :=
  (mulBoundedLp_memLp μ ha_meas hM f).coeFn_toLp

private theorem continuous_mulBoundedLpFun {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {a : α → ℝ} (ha_meas : AEStronglyMeasurable a μ) {M : ℝ} (hM : ∀ᵐ x ∂μ, |a x| ≤ M) :
    Continuous (mulBoundedLpFun μ ha_meas hM) := by
  rw [Metric.continuous_iff]
  intro f ε hε
  let C : ℝ := max M 0 + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun g hg => ?_⟩
  have hsq : ‖mulBoundedLpFun μ ha_meas hM g - mulBoundedLpFun μ ha_meas hM f‖ ^ 2 ≤
      (max M 0) ^ 2 * ‖g - f‖ ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq
        (mulBoundedLpFun μ ha_meas hM g - mulBoundedLpFun μ ha_meas hM f),
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (g - f),
      ← MeasureTheory.integral_const_mul]
    have hint1 : Integrable (fun x =>
        ‖(mulBoundedLpFun μ ha_meas hM g - mulBoundedLpFun μ ha_meas hM f) x‖ ^ 2) μ :=
      (Lp.memLp _).integrable_norm_pow two_ne_zero
    have hint2 : Integrable (fun x => (max M 0) ^ 2 * ‖(g - f) x‖ ^ 2) μ :=
      ((Lp.memLp _).integrable_norm_pow two_ne_zero).const_mul _
    refine integral_mono_ae hint1 hint2 ?_
    filter_upwards [Lp.coeFn_sub (mulBoundedLpFun μ ha_meas hM g) (mulBoundedLpFun μ ha_meas hM f),
      mulBoundedLpFun_ae μ ha_meas hM g, mulBoundedLpFun_ae μ ha_meas hM f,
      Lp.coeFn_sub g f, hM] with x hsub hg_ae hf_ae hgf ha_bd
    rw [hsub, Pi.sub_apply, hg_ae, hf_ae, hgf, Pi.sub_apply, Real.norm_eq_abs, sq_abs,
      Real.norm_eq_abs, sq_abs, ← mul_sub, mul_pow]
    have hle : |a x| ≤ max M 0 := ha_bd.trans (le_max_left M 0)
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg (a x), sq_le_sq' (abs_le.mp hle).1 (abs_le.mp hle).2])
      (sq_nonneg _)
  have hle : ‖mulBoundedLpFun μ ha_meas hM g - mulBoundedLpFun μ ha_meas hM f‖ ≤
      max M 0 * ‖g - f‖ := by
    have hsq_eq : (max M 0 * ‖g - f‖) ^ 2 = (max M 0) ^ 2 * ‖g - f‖ ^ 2 := by ring
    nlinarith [norm_nonneg (mulBoundedLpFun μ ha_meas hM g - mulBoundedLpFun μ ha_meas hM f),
      mul_nonneg (le_max_right M 0) (norm_nonneg (g - f))]
  rw [dist_eq_norm] at hg ⊢
  calc
    ‖mulBoundedLpFun μ ha_meas hM g - mulBoundedLpFun μ ha_meas hM f‖
      ≤ max M 0 * ‖g - f‖ := hle
    _ ≤ max M 0 * (ε / C) := mul_le_mul_of_nonneg_left hg.le (le_max_right M 0)
    _ < C * (ε / C) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε hC)
    _ = ε := by field_simp [hC.ne']

private theorem l2_integral_norm_piLp_sq_eq_sum {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {N : ℕ} (u : α → EuclideanSpace ℝ (Fin N)) (f : Fin N → Lp ℝ 2 μ)
    (hu : ∀ i : Fin N, ∀ᵐ x ∂μ, u x i = f i x) :
    ∫ x, ‖u x‖ ^ 2 ∂μ = ∑ i : Fin N, ‖f i‖ ^ 2 := by
  have hall : ∀ᵐ x ∂μ, ∀ i : Fin N, u x i = f i x := eventually_all.mpr hu
  have hcongr : ∫ x, ‖u x‖ ^ 2 ∂μ = ∫ x, ∑ i : Fin N, (f i x) ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hall] with x hx
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx i, Real.norm_eq_abs, sq_abs]
  have hint : ∀ i : Fin N, Integrable (fun x => (f i x) ^ 2) μ := fun i => by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp (f i)).integrable_norm_pow two_ne_zero
  rw [hcongr, MeasureTheory.integral_finsetSum Finset.univ fun i _ => hint i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (f i)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs]

private theorem l2_integral_norm_sub_piLp_sq_eq_sum {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {N : ℕ} (u v : α → EuclideanSpace ℝ (Fin N)) (f g : Fin N → Lp ℝ 2 μ)
    (hu : ∀ i : Fin N, ∀ᵐ x ∂μ, u x i = f i x)
    (hv : ∀ i : Fin N, ∀ᵐ x ∂μ, v x i = g i x) :
    ∫ x, ‖u x - v x‖ ^ 2 ∂μ = ∑ i : Fin N, ‖f i - g i‖ ^ 2 := by
  refine l2_integral_norm_piLp_sq_eq_sum μ (fun x => u x - v x) (fun i => f i - g i) fun i => ?_
  filter_upwards [hu i, hv i, Lp.coeFn_sub (f i) (g i)] with x hx1 hx2 hx3
  rw [PiLp.sub_apply, hx1, hx2, hx3, Pi.sub_apply]

end TimeTraceHelpers

section TimeTrace

private theorem timeSlice_memLp {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (t : ℝ) (ψ : 𝓓((⊤ : Opens (SpaceTime d)), ℝ)) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) => (ψ : SpaceTime d → ℝ) (mkST x t)) 2
      (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_timeOmega hΩ
  obtain ⟨M, hM⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.contDiff.continuous
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => (ψ : SpaceTime d → ℝ) (mkST x t)) :=
    ψ.contDiff.continuous.comp (continuous_mkST_space t)
  exact MemLp.of_bound hcont.aestronglyMeasurable M (Eventually.of_forall fun x => hM (mkST x t))

private def timeSliceTestL {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (t : ℝ) :
    𝓓((⊤ : Opens (SpaceTime d)), ℝ) →ₗ[ℝ] Lp ℝ 2 (volume.restrict Ω) where
  toFun ψ := (timeSlice_memLp hΩ t ψ).toLp _
  map_add' ψ₁ ψ₂ := by
    apply Lp.ext
    filter_upwards [(timeSlice_memLp hΩ t (ψ₁ + ψ₂)).coeFn_toLp,
      Lp.coeFn_add ((timeSlice_memLp hΩ t ψ₁).toLp _) ((timeSlice_memLp hΩ t ψ₂).toLp _),
      (timeSlice_memLp hΩ t ψ₁).coeFn_toLp, (timeSlice_memLp hΩ t ψ₂).coeFn_toLp]
      with x h12 hadd h1 h2
    rw [h12, hadd, Pi.add_apply, h1, h2]
    rfl
  map_smul' c ψ := by
    apply Lp.ext
    filter_upwards [(timeSlice_memLp hΩ t (c • ψ)).coeFn_toLp,
      Lp.coeFn_smul c ((timeSlice_memLp hΩ t ψ).toLp _), (timeSlice_memLp hΩ t ψ).coeFn_toLp]
      with x hsm hsm' h1
    rw [RingHom.id_apply, hsm, hsm', Pi.smul_apply, smul_eq_mul, h1]
    rfl

private theorem norm_timeSliceTestL_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T)
    (ψ : 𝓓((⊤ : Opens (SpaceTime d)), ℝ)) :
    ‖timeSliceTestL hΩ t ψ‖ ≤ Real.sqrt (4 / T + 1) * ‖testRestrictL hΩ T ψ‖ := by
  let u := testRestrictL hΩ T ψ
  have hv_int := testFunction_value_sq_integrableOn (cylOpenSet Ω T) ψ
  have hg_int := testFunction_gradient_sq_integrableOn (cylOpenSet Ω T) ψ
  have hf_intOn : IntegrableOn (fun z : SpaceTime d =>
      (4 / T + 1) * |(ψ : SpaceTime d → ℝ) z| ^ 2 +
        ‖_root_.gradient (ψ : SpaceTime d → ℝ) z‖ ^ 2) (cylOpenSet Ω T) volume :=
    (hv_int.const_mul (4 / T + 1)).add hg_int
  have hf_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      (4 / T + 1) * |(ψ : SpaceTime d → ℝ) (mkST p.1 p.2)| ^ 2 +
        ‖_root_.gradient (ψ : SpaceTime d → ℝ) (mkST p.1 p.2)‖ ^ 2)
      ((volume.restrict Ω).prod (volume.restrict (Ioo 0 T))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact integrableOn_cylOpenSet_iff.mp hf_intOn
  have hint_slice : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) =>
      ((ψ : SpaceTime d → ℝ) (mkST x t)) ^ 2) Ω volume := by
    rw [IntegrableOn]
    simpa [Real.norm_eq_abs, sq_abs] using
      (timeSlice_memLp hΩ t ψ).integrable_norm_pow two_ne_zero
  have hint_outer : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) =>
      ∫ τ in Ioo 0 T, (4 / T + 1) * |(ψ : SpaceTime d → ℝ) (mkST x τ)| ^ 2 +
        ‖_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x τ)‖ ^ 2) Ω volume :=
    hf_prod.integral_prod_left
  have hgc : Continuous (_root_.gradient (ψ : SpaceTime d → ℝ)) :=
    (InnerProductSpace.toDual ℝ (SpaceTime d)).symm.continuous.comp
      (ψ.contDiff.continuous_fderiv (by simp))
  have hf_cont : Continuous (fun z : SpaceTime d =>
      (4 / T + 1) * |(ψ : SpaceTime d → ℝ) z| ^ 2 +
        ‖_root_.gradient (ψ : SpaceTime d → ℝ) z‖ ^ 2) :=
    (continuous_const.mul (ψ.contDiff.continuous.abs.pow 2)).add (hgc.norm.pow 2)
  have hpt : ∀ x ∈ Ω, ((ψ : SpaceTime d → ℝ) (mkST x t)) ^ 2 ≤
      ∫ τ in Ioo 0 T, (4 / T + 1) * |(ψ : SpaceTime d → ℝ) (mkST x τ)| ^ 2 +
        ‖_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x τ)‖ ^ 2 := by
    intro x _
    let g : ℝ → ℝ := fun τ => (ψ : SpaceTime d → ℝ) (mkST x τ)
    have hmk_eq : (fun τ : ℝ => mkST x τ) =
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm ∘
          fun τ => (x, τ) := by
      funext τ; rw [mkST_def]; rfl
    have hg_cd : ContDiff ℝ ∞ g := by
      change ContDiff ℝ ∞ ((ψ : SpaceTime d → ℝ) ∘ fun τ => mkST x τ)
      rw [hmk_eq]
      exact ψ.contDiff.comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm.contDiff.comp
          (contDiff_const.prodMk contDiff_id))
    have hg_der : ∀ τ : ℝ, deriv g τ =
        ⟪_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x τ), stDir 0⟫_ℝ := fun τ => by
      have hψd : HasFDerivAt (ψ : SpaceTime d → ℝ)
          (fderiv ℝ (ψ : SpaceTime d → ℝ) (mkST x τ)) (mkST x τ) :=
        (ψ.contDiff.differentiable (by simp) _).hasFDerivAt
      have hcomp := hψd.comp_hasDerivAt τ (hasDerivAt_mkST_time x τ)
      have hfd := (hasGradientAt_iff_hasFDerivAt.mp
        (ψ.contDiff.differentiable (by simp) (mkST x τ)).hasGradientAt).fderiv
      change deriv ((ψ : SpaceTime d → ℝ) ∘ fun r => mkST x r) τ = _
      rw [hcomp.deriv, hfd, InnerProductSpace.toDual_apply_apply]
    have hsub_le : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T → T / 2 ≤ b - a →
        ‖g t‖ ^ 2 ≤ ‖g a‖ ^ 2 + ‖g b‖ ^ 2 →
        ((ψ : SpaceTime d → ℝ) (mkST x t)) ^ 2 ≤
          ∫ τ in Ioo 0 T, (4 / T + 1) * |(ψ : SpaceTime d → ℝ) (mkST x τ)| ^ 2 +
            ‖_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x τ)‖ ^ 2 := by
      intro a b ha0 hab hbT hwidth hchoose
      have htr := TauCeti.norm_sq_add_norm_sq_le_integral_norm_sq_add_norm_deriv_sq
        (fun τ _ => hg_cd.contDiffAt.of_le (by simp)) hab
      have h1 : ((ψ : SpaceTime d → ℝ) (mkST x t)) ^ 2 ≤
          ∫ τ in a..b, (2 / (b - a) + 1) * ‖g τ‖ ^ 2 + ‖deriv g τ‖ ^ 2 := by
        have hgsq : ‖g t‖ ^ 2 = ((ψ : SpaceTime d → ℝ) (mkST x t)) ^ 2 := by
          simp [g, Real.norm_eq_abs, sq_abs]
        exact hgsq ▸ hchoose.trans htr
      have hcont_sub : Continuous (fun τ : ℝ =>
          (4 / T + 1) * |(ψ : SpaceTime d → ℝ) (mkST x τ)| ^ 2 +
            ‖_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x τ)‖ ^ 2) :=
        hf_cont.comp (continuous_mkST_time x)
      have h2 : ∫ τ in a..b, (2 / (b - a) + 1) * ‖g τ‖ ^ 2 + ‖deriv g τ‖ ^ 2 ≤
          ∫ τ in a..b, (4 / T + 1) * |(ψ : SpaceTime d → ℝ) (mkST x τ)| ^ 2 +
            ‖_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x τ)‖ ^ 2 := by
        have hcd_der : Continuous (deriv g) := hg_cd.continuous_deriv (by simp)
        refine intervalIntegral.integral_mono_on hab.le
          ((Continuous.add (continuous_const.mul (hg_cd.continuous.norm.pow 2))
            (hcd_der.norm.pow 2)).intervalIntegrable a b)
          (hcont_sub.intervalIntegrable a b) fun τ _ => ?_
        have hcoeff : 2 / (b - a) + 1 ≤ 4 / T + 1 := by
          have hd2 : 2 / (b - a) ≤ 2 / (T / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hwidth
          linarith [show (2 : ℝ) / (T / 2) = 4 / T by ring]
        have hder_bd : ‖deriv g τ‖ ^ 2 ≤
            ‖_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x τ)‖ ^ 2 := by
          rw [hg_der τ, Real.norm_eq_abs, sq_abs]
          have hcs := abs_real_inner_le_norm
            (_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x τ)) (stDir 0)
          rw [norm_stDir, mul_one] at hcs
          exact sq_le_sq' (abs_le.mp hcs).1 (abs_le.mp hcs).2
        have hgsq' : ‖g τ‖ ^ 2 = |(ψ : SpaceTime d → ℝ) (mkST x τ)| ^ 2 := by
          simp [g, Real.norm_eq_abs]
        rw [hgsq']
        nlinarith [sq_nonneg |(ψ : SpaceTime d → ℝ) (mkST x τ)|]
      have h3 : ∫ τ in a..b, (4 / T + 1) * |(ψ : SpaceTime d → ℝ) (mkST x τ)| ^ 2 +
            ‖_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x τ)‖ ^ 2 ≤
          ∫ τ in Ioo 0 T, (4 / T + 1) * |(ψ : SpaceTime d → ℝ) (mkST x τ)| ^ 2 +
            ‖_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x τ)‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le hab.le, ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have hint_Ioc : IntegrableOn (fun τ : ℝ =>
            (4 / T + 1) * |(ψ : SpaceTime d → ℝ) (mkST x τ)| ^ 2 +
              ‖_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x τ)‖ ^ 2) (Ioc 0 T) volume :=
          hcont_sub.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        exact MeasureTheory.setIntegral_mono_set hint_Ioc
          (Eventually.of_forall fun τ => by positivity)
          (Eventually.of_forall (Ioc_subset_Ioc ha0 hbT))
      exact h1.trans (h2.trans h3)
    by_cases hhalf : t ≤ T / 2
    · exact hsub_le t T ht.1 (by linarith) le_rfl (by linarith)
        (le_add_of_nonneg_right (sq_nonneg _))
    · exact hsub_le 0 t le_rfl (by linarith) ht.2 (by linarith)
        (le_add_of_nonneg_left (sq_nonneg _))
  have hnorm_trace_sq : ‖timeSliceTestL hΩ t ψ‖ ^ 2 =
      ∫ x in Ω, ((ψ : SpaceTime d → ℝ) (mkST x t)) ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [(timeSlice_memLp hΩ t ψ).coeFn_toLp] with x hx
    change ‖((timeSlice_memLp hΩ t ψ).toLp _) x‖ ^ 2 = _
    rw [hx, Real.norm_eq_abs, sq_abs]
  have hrhs_eq : ∫ x in Ω, ∫ τ in Ioo 0 T,
        (4 / T + 1) * |(ψ : SpaceTime d → ℝ) (mkST x τ)| ^ 2 +
          ‖_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x τ)‖ ^ 2 =
      (4 / T + 1) * ‖TauCeti.W1p.value u‖ ^ 2 + ‖TauCeti.W1p.gradient u‖ ^ 2 := by
    rw [← setIntegral_cylOpenSet_fubini_space_time hf_intOn]
    have hv_ae : TauCeti.W1p.value u =ᵐ[volume.restrict (cylOpen hΩ.isOpen T : Set (SpaceTime d))]
        (ψ : SpaceTime d → ℝ) :=
      TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae le_top ψ
    have hg_ae : TauCeti.W1p.gradient u =ᵐ[
        volume.restrict (cylOpen hΩ.isOpen T : Set (SpaceTime d))]
        _root_.gradient (ψ : SpaceTime d → ℝ) :=
      (TauCeti.W1p.gradient_restrictL_ae (mu := volume) (p := 2) le_top
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ψ)).trans
        (ae_restrict_of_ae (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume)
          (p := 2) ψ))
    have hv_eq : ∫ z in cylOpenSet Ω T, |(ψ : SpaceTime d → ℝ) z| ^ 2 =
        ‖TauCeti.W1p.value u‖ ^ 2 := by
      rw [← coe_cylOpen hΩ.isOpen T, ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq u]
      refine integral_congr_ae ?_
      filter_upwards [hv_ae] with z hz
      rw [hz, sq_abs]
    have hg_eq : ∫ z in cylOpenSet Ω T, ‖_root_.gradient (ψ : SpaceTime d → ℝ) z‖ ^ 2 =
        ‖TauCeti.W1p.gradient u‖ ^ 2 := by
      rw [← coe_cylOpen hΩ.isOpen T, ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u]
      refine integral_congr_ae ?_
      filter_upwards [hg_ae] with z hz
      rw [hz]
    rw [MeasureTheory.integral_add (hv_int.const_mul _) hg_int,
      MeasureTheory.integral_const_mul, hv_eq, hg_eq]
  have hle_sq : ‖timeSliceTestL hΩ t ψ‖ ^ 2 ≤ (4 / T + 1) * ‖u‖ ^ 2 := by
    calc
      ‖timeSliceTestL hΩ t ψ‖ ^ 2
        ≤ ∫ x in Ω, ∫ τ in Ioo 0 T,
            (4 / T + 1) * |(ψ : SpaceTime d → ℝ) (mkST x τ)| ^ 2 +
              ‖_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x τ)‖ ^ 2 := by
          rw [hnorm_trace_sq]
          exact setIntegral_mono_on hint_slice hint_outer hΩ.isOpen.measurableSet hpt
      _ = (4 / T + 1) * ‖TauCeti.W1p.value u‖ ^ 2 + ‖TauCeti.W1p.gradient u‖ ^ 2 := hrhs_eq
      _ ≤ (4 / T + 1) * (‖TauCeti.W1p.value u‖ ^ 2 + ‖TauCeti.W1p.gradient u‖ ^ 2) := by
          nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) hT, sq_nonneg ‖TauCeti.W1p.gradient u‖]
      _ = (4 / T + 1) * ‖u‖ ^ 2 := by
          rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u]
  have hsq_eq : (Real.sqrt (4 / T + 1) * ‖u‖) ^ 2 = (4 / T + 1) * ‖u‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [norm_nonneg (timeSliceTestL hΩ t ψ),
    mul_nonneg (Real.sqrt_nonneg (4 / T + 1)) (norm_nonneg u)]

/-- Continuous time-slice trace `γ_t : W^{1,2}(Q) →L[ℝ] L²(Ω)` (used for `0 < T`, `t ∈ [0, T]`).
-/
def timeTraceL {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T t : ℝ) :
    TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2 →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  (timeSliceTestL hΩ t).extendOfNorm (testRestrictL hΩ T)

theorem opNorm_timeTraceL_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} (hT : 0 < T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖timeTraceL hΩ T t‖ ≤ Real.sqrt (4 / T + 1) :=
  LinearMap.opNorm_extendOfNorm_le (testRestrictL_denseRange hΩ T) (Real.sqrt_nonneg _)
    (fun ψ => norm_timeSliceTestL_le hΩ hT ht ψ)

theorem timeTraceL_ofTestFunction_ae {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T)
    (ψ : 𝓓((⊤ : Opens (SpaceTime d)), ℝ)) :
    timeTraceL hΩ T t (TauCeti.W1p.restrictL (le_top : cylOpen hΩ.isOpen T ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ψ)) =ᵐ[volume.restrict Ω]
        fun x => (ψ : SpaceTime d → ℝ) (mkST x t) := by
  have heq : timeTraceL hΩ T t (testRestrictL hΩ T ψ) = timeSliceTestL hΩ t ψ :=
    LinearMap.extendOfNorm_eq (testRestrictL_denseRange hΩ T)
      ⟨Real.sqrt (4 / T + 1), fun φ => norm_timeSliceTestL_le hΩ hT ht φ⟩ ψ
  change timeTraceL hΩ T t (testRestrictL hΩ T ψ) =ᵐ[volume.restrict Ω] _
  rw [heq]
  exact (timeSlice_memLp hΩ t ψ).coeFn_toLp

theorem timeTrace_eq_of_isC1OnClosure {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T)
    {g : SpaceTime d → ℝ} (hg : IsC1OnClosure (cylOpenSet Ω T) g)
    {u : TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2}
    (hu : TauCeti.W1p.value u =ᵐ[volume.restrict (cylOpenSet Ω T)] g) :
    timeTraceL hΩ T t u =ᵐ[volume.restrict Ω] fun x => g (mkST x t) := by
  obtain ⟨Φ, M, _, hΦ_tend, hΦ_bd, hg_bd, hg_tend⟩ := isC1OnClosure_testApprox hΩ T hg hu
  have htr_tend : Tendsto (fun n => timeTraceL hΩ T t (testRestrictL hΩ T (Φ n))) atTop
      (𝓝 (timeTraceL hΩ T t u)) :=
    ((timeTraceL hΩ T t).continuous.tendsto u).comp hΦ_tend
  have htr_eq : ∀ n, timeTraceL hΩ T t (testRestrictL hΩ T (Φ n)) =
      (timeSlice_memLp hΩ t (Φ n)).toLp _ := fun n =>
    LinearMap.extendOfNorm_eq (testRestrictL_denseRange hΩ T)
      ⟨Real.sqrt (4 / T + 1), fun φ => norm_timeSliceTestL_le hΩ hT ht φ⟩ (Φ n)
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_timeOmega hΩ
  have hg_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) => g (mkST x t)) (closure Ω) :=
    (isC1OnClosure_continuousOn hg).comp (continuous_mkST_space t).continuousOn
      fun x hx => mkST_mem_closure_cylOpenSet hT hx ht
  have hg_mem : MemLp (fun x : EuclideanSpace ℝ (Fin d) => g (mkST x t)) 2 (volume.restrict Ω) :=
    hg_cont.memLp_restrict_of_subset_isCompact hΩ.isCompact_closure hΩ.isOpen.measurableSet
      subset_closure 2
  have hL2_tend : Tendsto (fun n => (timeSlice_memLp hΩ t (Φ n)).toLp _) atTop
      (𝓝 (hg_mem.toLp _)) := by
    refine tendsto_toLp_of_bounded_ae_tendsto (fun n => timeSlice_memLp hΩ t (Φ n)) hg_mem M
      (fun n => Eventually.of_forall fun x => hΦ_bd n (mkST x t)) ?_ ?_
    · filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
      exact hg_bd _ (mkST_mem_closure_cylOpenSet hT (subset_closure hx) ht)
    · filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
      exact hg_tend _ (mkST_mem_closure_cylOpenSet hT (subset_closure hx) ht)
  have hlim_eq : timeTraceL hΩ T t u = hg_mem.toLp _ :=
    tendsto_nhds_unique (by simpa only [htr_eq] using htr_tend) hL2_tend
  rw [hlim_eq]
  exact hg_mem.coeFn_toLp

theorem timeTraceL_w1pMulC1L_ae {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T)
    {φ : SpaceTime d → ℝ} (hφ : IsC1OnClosure (cylOpenSet Ω T) φ)
    (u : TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2) :
    timeTraceL hΩ T t (w1pMulC1L hΩ hφ u) =ᵐ[volume.restrict Ω]
      fun x => φ (mkST x t) * timeTraceL hΩ T t u x := by
  obtain ⟨M₀, _, _, _, hφ_bd, _⟩ := isC1OnClosure_bounds hΩ.isBounded T hφ
  have ha_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) => φ (mkST x t)) Ω :=
    (isC1OnClosure_continuousOn hφ).comp (continuous_mkST_space t).continuousOn
      (fun x hx => mkST_mem_closure_cylOpenSet hT (subset_closure hx) ht)
  have ha_meas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) => φ (mkST x t))
      (volume.restrict Ω) :=
    ha_cont.aestronglyMeasurable hΩ.isOpen.measurableSet
  have ha_bd : ∀ᵐ x ∂volume.restrict Ω, |φ (mkST x t)| ≤ M₀ := by
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
    exact hφ_bd _ (mkST_mem_closure_cylOpenSet hT (subset_closure hx) ht)
  have hcont1 : Continuous (fun v => timeTraceL hΩ T t (w1pMulC1L hΩ hφ v)) :=
    (timeTraceL hΩ T t).continuous.comp (w1pMulC1L hΩ hφ).continuous
  have hcont2 : Continuous (fun v => mulBoundedLpFun (volume.restrict Ω) ha_meas ha_bd
      (timeTraceL hΩ T t v)) :=
    (continuous_mulBoundedLpFun (volume.restrict Ω) ha_meas ha_bd).comp
      (timeTraceL hΩ T t).continuous
  have hdense : (fun v => timeTraceL hΩ T t (w1pMulC1L hΩ hφ v)) =
      (fun v => mulBoundedLpFun (volume.restrict Ω) ha_meas ha_bd (timeTraceL hΩ T t v)) := by
    refine (testRestrictL_denseRange hΩ T).equalizer hcont1 hcont2 ?_
    funext ψ
    dsimp only [Function.comp_def]
    apply Lp.ext
    have hc1 : IsC1OnClosure (cylOpenSet Ω T) (fun z => φ z * (ψ : SpaceTime d → ℝ) z) :=
      isC1OnClosure_mul hφ (isC1OnClosure_testFunction _ ψ)
    have hval_ae : TauCeti.W1p.value (w1pMulC1L hΩ hφ (testRestrictL hΩ T ψ)) =ᵐ[
        volume.restrict (cylOpenSet Ω T)] fun z => φ z * (ψ : SpaceTime d → ℝ) z := by
      have h1 := value_w1pMulC1L_ae hΩ hφ (testRestrictL hΩ T ψ)
      have h2 : TauCeti.W1p.value (testRestrictL hΩ T ψ) =ᵐ[volume.restrict (cylOpenSet Ω T)]
          (ψ : SpaceTime d → ℝ) := by
        rw [← coe_cylOpen hΩ.isOpen T]
        exact TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae le_top ψ
      filter_upwards [h1, h2] with z hz1 hz2
      rw [hz1, hz2]
    have hL1 := timeTrace_eq_of_isC1OnClosure hΩ hT ht hc1 hval_ae
    have hL2a := mulBoundedLpFun_ae (volume.restrict Ω) ha_meas ha_bd
      (timeTraceL hΩ T t (testRestrictL hΩ T ψ))
    have hL2b : timeTraceL hΩ T t (testRestrictL hΩ T ψ) =ᵐ[volume.restrict Ω]
        fun x => (ψ : SpaceTime d → ℝ) (mkST x t) :=
      timeTraceL_ofTestFunction_ae hΩ hT ht ψ
    filter_upwards [hL1, hL2a, hL2b] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
  have heq := congrFun hdense u
  have hmul := mulBoundedLpFun_ae (volume.restrict Ω) ha_meas ha_bd (timeTraceL hΩ T t u)
  filter_upwards [hmul] with x hx
  rw [heq]
  exact hx

/-- Continuity in `t ∈ [0, T]` of the time-slice trace `γ_t u : L²(Ω)` for `u ∈ W^{1,2}(Q)`. -/
theorem continuous_timeTraceL {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} (hT : 0 < T)
    (u : TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2) :
    Continuous (fun t : Icc 0 T => timeTraceL hΩ T t.1 u) := by
  have hψ_cont : ∀ ψ : 𝓓((⊤ : Opens (SpaceTime d)), ℝ),
      Continuous (fun t : Icc 0 T => timeSliceTestL hΩ t.1 ψ) := by
    intro ψ
    rw [continuous_iff_seqContinuous]
    intro tₙ t₀ ht
    have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_timeOmega hΩ
    obtain ⟨M, hM⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.contDiff.continuous
    refine tendsto_toLp_of_bounded_ae_tendsto
      (fun n => timeSlice_memLp hΩ (tₙ n).1 ψ) (timeSlice_memLp hΩ t₀.1 ψ) M
      (fun n => Eventually.of_forall fun x => hM (mkST x (tₙ n).1))
      (Eventually.of_forall fun x => hM (mkST x t₀.1)) (Eventually.of_forall fun x => ?_)
    have hcont : Continuous (fun τ : ℝ => (ψ : SpaceTime d → ℝ) (mkST x τ)) :=
      ψ.contDiff.continuous.comp (continuous_mkST_time x)
    exact (hcont.continuousAt.tendsto).comp (continuous_subtype_val.continuousAt.tendsto.comp ht)
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  let C : ℝ := Real.sqrt (4 / T + 1)
  have hC : 0 < C := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨ψ, hψ⟩ := Metric.denseRange_iff.mp (testRestrictL_denseRange hΩ T) u (ε / (3 * C))
    (by positivity)
  have hψ' : dist (testRestrictL hΩ T ψ) u < ε / (3 * C) := by rwa [dist_comm] at hψ
  have hcont_ψ := (Metric.continuous_iff.mp (hψ_cont ψ)) t₀ (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hball⟩ := hcont_ψ
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hbound : ∀ (s : Icc 0 T) (v : TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2),
      ‖timeTraceL hΩ T s.1 v‖ ≤ C * ‖v‖ := fun s v =>
    (ContinuousLinearMap.le_opNorm (timeTraceL hΩ T s.1) v).trans
      (mul_le_mul_of_nonneg_right (opNorm_timeTraceL_le hΩ hT s.1 s.2) (norm_nonneg _))
  have htri1 : dist (timeTraceL hΩ T t.1 u) (timeTraceL hΩ T t.1 (testRestrictL hΩ T ψ))
      < ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    calc
      ‖timeTraceL hΩ T t.1 (u - testRestrictL hΩ T ψ)‖
        ≤ C * ‖u - testRestrictL hΩ T ψ‖ := hbound t _
      _ = C * dist (testRestrictL hΩ T ψ) u := by rw [dist_comm, dist_eq_norm]
      _ < C * (ε / (3 * C)) := mul_lt_mul_of_pos_left hψ' hC
      _ = ε / 3 := by field_simp [hC.ne']
  have htri3 : dist (timeTraceL hΩ T t₀.1 (testRestrictL hΩ T ψ))
      (timeTraceL hΩ T t₀.1 u) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    calc
      ‖timeTraceL hΩ T t₀.1 (testRestrictL hΩ T ψ - u)‖
        ≤ C * ‖testRestrictL hΩ T ψ - u‖ := hbound t₀ _
      _ = C * dist (testRestrictL hΩ T ψ) u := by rw [dist_eq_norm]
      _ < C * (ε / (3 * C)) := mul_lt_mul_of_pos_left hψ' hC
      _ = ε / 3 := by field_simp [hC.ne']
  have htri2 : dist (timeTraceL hΩ T t.1 (testRestrictL hΩ T ψ))
      (timeTraceL hΩ T t₀.1 (testRestrictL hΩ T ψ)) < ε / 3 := by
    have h1 : timeTraceL hΩ T t.1 (testRestrictL hΩ T ψ) = timeSliceTestL hΩ t.1 ψ :=
      LinearMap.extendOfNorm_eq (testRestrictL_denseRange hΩ T)
        ⟨C, fun φ => norm_timeSliceTestL_le hΩ hT t.2 φ⟩ ψ
    have h2 : timeTraceL hΩ T t₀.1 (testRestrictL hΩ T ψ) = timeSliceTestL hΩ t₀.1 ψ :=
      LinearMap.extendOfNorm_eq (testRestrictL_denseRange hΩ T)
        ⟨C, fun φ => norm_timeSliceTestL_le hΩ hT t₀.2 φ⟩ ψ
    rw [h1, h2]
    exact hball t ht
  calc
    dist (timeTraceL hΩ T t.1 u) (timeTraceL hΩ T t₀.1 u)
      ≤ dist (timeTraceL hΩ T t.1 u) (timeTraceL hΩ T t.1 (testRestrictL hΩ T ψ)) +
          dist (timeTraceL hΩ T t.1 (testRestrictL hΩ T ψ))
            (timeTraceL hΩ T t₀.1 u) := dist_triangle _ _ _
    _ ≤ dist (timeTraceL hΩ T t.1 u) (timeTraceL hΩ T t.1 (testRestrictL hΩ T ψ)) +
          (dist (timeTraceL hΩ T t.1 (testRestrictL hΩ T ψ))
              (timeTraceL hΩ T t₀.1 (testRestrictL hΩ T ψ)) +
            dist (timeTraceL hΩ T t₀.1 (testRestrictL hΩ T ψ))
              (timeTraceL hΩ T t₀.1 u)) := add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add htri1 (add_lt_add htri2 htri3)
    _ = ε := by ring

/-- Vector-valued time-slice trace `γ_t u : Ω → ℝ^N` for `u ∈ H¹(Q; ℝ^N)`. -/
def h1TimeTrace {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T t : ℝ)
    (u : H1Cyl hΩ.isOpen T N) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i => timeTraceL hΩ T t (u i) x

theorem h1TimeTrace_def {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T t : ℝ)
    (u : H1Cyl hΩ.isOpen T N) (x : EuclideanSpace ℝ (Fin d)) :
    h1TimeTrace hΩ T t u x = WithLp.toLp 2 fun i => timeTraceL hΩ T t (u i) x := by
  rw [h1TimeTrace]

@[simp]
theorem h1TimeTrace_apply {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T t : ℝ)
    (u : H1Cyl hΩ.isOpen T N) (x : EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    h1TimeTrace hΩ T t u x i = timeTraceL hΩ T t (u i) x := by
  rw [h1TimeTrace_def]

theorem h1TimeTrace_memLp {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T t : ℝ)
    (u : H1Cyl hΩ.isOpen T N) :
    MemLp (h1TimeTrace hΩ T t u) 2 (volume.restrict Ω) := by
  have hfun : h1TimeTrace hΩ T t u = fun x => ∑ i : Fin N,
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ)))
        (timeTraceL hΩ T t (u i) x) := by
    funext x
    rw [h1TimeTrace_def, withLp_toLp_eq_sum_single]
    rfl
  rw [hfun]
  refine MeasureTheory.memLp_finsetSum Finset.univ fun i _ => ?_
  exact (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).comp_memLp
    (timeTraceL hΩ T t (u i))

theorem integral_norm_sq_h1TimeTrace_eq_sum {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T t : ℝ) (u : H1Cyl hΩ.isOpen T N) :
    ∫ x in Ω, ‖h1TimeTrace hΩ T t u x‖ ^ 2 = ∑ i : Fin N, ‖timeTraceL hΩ T t (u i)‖ ^ 2 :=
  l2_integral_norm_piLp_sq_eq_sum (volume.restrict Ω) (h1TimeTrace hΩ T t u)
    (fun i => timeTraceL hΩ T t (u i)) fun i =>
      Eventually.of_forall fun x => h1TimeTrace_apply hΩ T t u x i

theorem continuous_energy_h1TimeTrace {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} (hT : 0 < T) (u : H1Cyl hΩ.isOpen T N) :
    Continuous (fun t : Icc 0 T => ∫ x in Ω, ‖h1TimeTrace hΩ T t.1 u x‖ ^ 2) := by
  have hfun : (fun t : Icc 0 T => ∫ x in Ω, ‖h1TimeTrace hΩ T t.1 u x‖ ^ 2) =
      fun t : Icc 0 T => ∑ i : Fin N, ‖timeTraceL hΩ T t.1 (u i)‖ ^ 2 := by
    funext t
    exact integral_norm_sq_h1TimeTrace_eq_sum hΩ T t.1 u
  rw [hfun]
  exact continuous_finsetSum Finset.univ fun i _ =>
    (continuous_timeTraceL hΩ hT (u i)).norm.pow 2

theorem tendsto_h1TimeTrace_L2 {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T t : ℝ)
    {uₙ : ℕ → H1Cyl hΩ.isOpen T N} {u : H1Cyl hΩ.isOpen T N}
    (hu : ∀ i : Fin N, Tendsto (fun n => uₙ n i) atTop (𝓝 (u i))) :
    Tendsto (fun n => ∫ x in Ω, ‖h1TimeTrace hΩ T t (uₙ n) x - h1TimeTrace hΩ T t u x‖ ^ 2)
      atTop (𝓝 0) := by
  have hterm : ∀ n, ∫ x in Ω,
        ‖h1TimeTrace hΩ T t (uₙ n) x - h1TimeTrace hΩ T t u x‖ ^ 2 =
      ∑ i : Fin N, ‖timeTraceL hΩ T t (uₙ n i) - timeTraceL hΩ T t (u i)‖ ^ 2 := fun n =>
    l2_integral_norm_sub_piLp_sq_eq_sum (volume.restrict Ω)
      (h1TimeTrace hΩ T t (uₙ n)) (h1TimeTrace hΩ T t u)
      (fun i => timeTraceL hΩ T t (uₙ n i)) (fun i => timeTraceL hΩ T t (u i))
      (fun i => Eventually.of_forall fun x => h1TimeTrace_apply hΩ T t (uₙ n) x i)
      (fun i => Eventually.of_forall fun x => h1TimeTrace_apply hΩ T t u x i)
  simp_rw [hterm]
  have hzero : (0 : ℝ) = ∑ _i : Fin N, (0 : ℝ) := by simp
  rw [hzero]
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  have htr := ((timeTraceL hΩ T t).continuous.tendsto (u i)).comp (hu i)
  have hnorm0 : Tendsto (fun n => ‖timeTraceL hΩ T t (uₙ n i) - timeTraceL hΩ T t (u i)‖)
      atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp htr
  simpa using hnorm0.pow 2

theorem h1TimeTrace_ofTestFunction_ae {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T)
    (ψ : Fin N → 𝓓((⊤ : Opens (SpaceTime d)), ℝ)) :
    let u : H1Cyl hΩ.isOpen T N := WithLp.toLp 2 fun i =>
      TauCeti.W1p.restrictL (le_top : cylOpen hΩ.isOpen T ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (ψ i))
    h1TimeTrace hΩ T t u =ᵐ[volume.restrict Ω]
      fun x => WithLp.toLp 2 fun i => (ψ i : SpaceTime d → ℝ) (mkST x t) := by
  intro u
  have hcomp : ∀ i : Fin N, ∀ᵐ x ∂volume.restrict Ω,
      timeTraceL hΩ T t (u i) x = (ψ i : SpaceTime d → ℝ) (mkST x t) :=
    fun i => timeTraceL_ofTestFunction_ae hΩ hT ht (ψ i)
  rw [← Filter.eventually_all] at hcomp
  filter_upwards [hcomp] with x hx
  ext i
  rw [h1TimeTrace_apply, hx i]

theorem h1TimeTrace_h1CylMulC1_ae {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T)
    {φ : SpaceTime d → ℝ} (hφ : IsC1OnClosure (cylOpenSet Ω T) φ) (u : H1Cyl hΩ.isOpen T N) :
    h1TimeTrace hΩ T t (h1CylMulC1 hΩ hφ u) =ᵐ[volume.restrict Ω]
      fun x => φ (mkST x t) • h1TimeTrace hΩ T t u x := by
  have hcomp : ∀ i : Fin N, ∀ᵐ x ∂volume.restrict Ω,
      timeTraceL hΩ T t (w1pMulC1L hΩ hφ (u i)) x =
        φ (mkST x t) * timeTraceL hΩ T t (u i) x :=
    fun i => timeTraceL_w1pMulC1L_ae hΩ hT ht hφ (u i)
  rw [← Filter.eventually_all] at hcomp
  filter_upwards [hcomp] with x hx
  ext i
  rw [h1TimeTrace_apply, h1CylMulC1_apply, hx i, PiLp.smul_apply, smul_eq_mul, h1TimeTrace_apply]

end TimeTrace

end Papers.arxiv_2110_12465
