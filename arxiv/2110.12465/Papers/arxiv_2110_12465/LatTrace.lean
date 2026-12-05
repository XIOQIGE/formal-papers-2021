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

public import Papers.arxiv_2110_12465.TimeTrace

import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Lateral Boundary Traces on `W^{1,2}(Q)` and `H¹(Q; ℝ^N)`

Constructs the continuous lateral boundary trace
`γ_lat : W^{1,2}(Q) →L[ℝ] L²((0, T) × ∂Ω)`, extends it componentwise to `H¹(Q; ℝ^N)`,
and proves smooth-density convergence, evaluation on `C¹(closure Q)` representatives, and
multiplicative Leibniz rules with `C¹(closure Q)` multipliers.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_12465

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Topology

section LateralTraceHelpers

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

private theorem continuous_mkST_space {d : ℕ} (t : ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) => mkST x t) := by
  have h : (fun x : EuclideanSpace ℝ (Fin d) => mkST x t) =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm ∘
        fun x => (x, t) := by
    funext x; rw [mkST_def]; rfl
  rw [h]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ ℝ).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

private theorem continuous_mkST_pair {d : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ => mkST p.1 p.2) := by
  have h : (fun p : EuclideanSpace ℝ (Fin d) × ℝ => mkST p.1 p.2) =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm := by
    funext p; rw [mkST_def]; rfl
  rw [h]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ ℝ).symm.continuous

private theorem hasFDerivAt_mkST_space {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => mkST y t)
      (((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
        ℝ).symm : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] SpaceTime d).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => (y, t))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have h2 := ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
    ℝ).symm : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] SpaceTime d).hasFDerivAt.comp x h1
  have h3 : (fun y : EuclideanSpace ℝ (Fin d) => mkST y t) =
      ⇑(WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm ∘
        fun y => (y, t) := by
    funext y; rw [mkST_def]; rfl
  rwa [h3]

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

private theorem l2_integral_norm_sub_piLp_sq_eq_sum {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {N : ℕ} (u v : α → EuclideanSpace ℝ (Fin N)) (f g : Fin N → Lp ℝ 2 μ)
    (hu : ∀ i : Fin N, ∀ᵐ x ∂μ, u x i = f i x)
    (hv : ∀ i : Fin N, ∀ᵐ x ∂μ, v x i = g i x) :
    ∫ x, ‖u x - v x‖ ^ 2 ∂μ = ∑ i : Fin N, ‖f i - g i‖ ^ 2 := by
  have hsub : ∀ i : Fin N, ∀ᵐ x ∂μ, (u x - v x) i = (f i - g i) x := fun i => by
    filter_upwards [hu i, hv i, Lp.coeFn_sub (f i) (g i)] with x hx1 hx2 hx3
    rw [PiLp.sub_apply, hx1, hx2, hx3, Pi.sub_apply]
  have hall : ∀ᵐ x ∂μ, ∀ i : Fin N, (u x - v x) i = (f i - g i) x := eventually_all.mpr hsub
  have hcongr : ∫ x, ‖u x - v x‖ ^ 2 ∂μ = ∫ x, ∑ i : Fin N, ((f i - g i) x) ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hall] with x hx
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx i, Real.norm_eq_abs, sq_abs]
  have hint : ∀ i : Fin N, Integrable (fun x => ((f i - g i) x) ^ 2) μ := fun i => by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (Lp.memLp (f i - g i)).integrable_norm_pow two_ne_zero
  rw [hcongr, MeasureTheory.integral_finsetSum Finset.univ fun i _ => hint i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (f i - g i)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs]

end LateralTraceHelpers

section LateralTrace

private theorem isFiniteMeasure_Ioo (T : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (Metric.isBounded_Ioo (0 : ℝ) T).measure_lt_top⟩

private theorem isFiniteMeasure_latMeasure {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ) :
    IsFiniteMeasure (latMeasure Ω T) := by
  have := isFiniteMeasure_Ioo T
  have := isFiniteMeasure_surfaceMeasure_allDim hΩ
  rw [latMeasure_def]
  infer_instance

private theorem latSlice_memLp {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ) (ψ : 𝓓((⊤ : Opens (SpaceTime d)), ℝ)) :
    MemLp (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (ψ : SpaceTime d → ℝ) (mkST p.2 p.1)) 2
      (latMeasure Ω T) := by
  have : IsFiniteMeasure (latMeasure Ω T) := isFiniteMeasure_latMeasure hΩ T
  obtain ⟨M, hM⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.contDiff.continuous
  have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      (ψ : SpaceTime d → ℝ) (mkST p.2 p.1)) :=
    ψ.contDiff.continuous.comp (continuous_mkST_pair.comp (continuous_snd.prodMk continuous_fst))
  exact MemLp.of_bound hcont.aestronglyMeasurable M
    (Eventually.of_forall fun p => hM (mkST p.2 p.1))

private def latSliceTestL {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ) :
    𝓓((⊤ : Opens (SpaceTime d)), ℝ) →ₗ[ℝ] Lp ℝ 2 (latMeasure Ω T) where
  toFun ψ := (latSlice_memLp hΩ T ψ).toLp _
  map_add' ψ₁ ψ₂ := by
    apply Lp.ext
    filter_upwards [(latSlice_memLp hΩ T (ψ₁ + ψ₂)).coeFn_toLp,
      Lp.coeFn_add ((latSlice_memLp hΩ T ψ₁).toLp _) ((latSlice_memLp hΩ T ψ₂).toLp _),
      (latSlice_memLp hΩ T ψ₁).coeFn_toLp, (latSlice_memLp hΩ T ψ₂).coeFn_toLp]
      with p h12 hadd h1 h2
    rw [h12, hadd, Pi.add_apply, h1, h2]
    rfl
  map_smul' c ψ := by
    apply Lp.ext
    filter_upwards [(latSlice_memLp hΩ T (c • ψ)).coeFn_toLp,
      Lp.coeFn_smul c ((latSlice_memLp hΩ T ψ).toLp _), (latSlice_memLp hΩ T ψ).coeFn_toLp]
      with p hsm hsm' h1
    rw [RingHom.id_apply, hsm, hsm', Pi.smul_apply, smul_eq_mul, h1]
    rfl

private theorem exists_norm_latSliceTestL_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ) :
    ∃ C : ℝ, ∀ ψ : 𝓓((⊤ : Opens (SpaceTime d)), ℝ),
      ‖latSliceTestL hΩ T ψ‖ ≤ C * ‖testRestrictL hΩ T ψ‖ := by
  obtain ⟨Next, hNext_cd, hNext_cs, hNext_norm, hNext_eq⟩ :=
    exists_smoothOutwardNormalExtension_allDim hΩ
  have hdiv_cont : Continuous (TauCeti.PDE.divVec Next) :=
    TauCeti.PDE.continuous_divVec (hNext_cd.of_le (by simp))
  have hdiv_cs : HasCompactSupport (TauCeti.PDE.divVec Next) := by
    refine HasCompactSupport.of_support_subset_isCompact hNext_cs.isCompact fun x hx => ?_
    by_contra hnt
    have hev : Next =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport Next).isOpen_compl.mem_nhds hnt] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hfd : fderiv ℝ Next x = 0 := by
      simpa using hev.fderiv_eq
    have hdiv0 : TauCeti.PDE.divVec Next x = 0 := by
      rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ), hfd]
      simp
    exact hx hdiv0
  obtain ⟨D_N, hDN⟩ := hdiv_cs.exists_bound_of_continuous hdiv_cont
  let Csq : ℝ := max (1 + D_N) 1
  have hCsq : 1 ≤ Csq := le_max_right _ _
  refine ⟨Real.sqrt Csq, fun ψ => ?_⟩
  let u := testRestrictL hΩ T ψ
  have hslice : ∀ t : ℝ, ∫ x, ((ψ : SpaceTime d → ℝ) (mkST x t)) ^ 2 ∂TauCeti.PDE.surfaceMeasure Ω ≤
      ∫ x in Ω, Csq * |(ψ : SpaceTime d → ℝ) (mkST x t)| ^ 2 +
        ‖_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x t)‖ ^ 2 := by
    intro t
    let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x => ((ψ : SpaceTime d → ℝ) (mkST x t)) ^ 2 • Next x
    have hmkX : (fun x : EuclideanSpace ℝ (Fin d) => mkST x t) =
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm ∘
          fun x => (x, t) := by
      funext x; rw [mkST_def]; rfl
    have hψt : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) =>
        (ψ : SpaceTime d → ℝ) (mkST x t)) := by
      change ContDiff ℝ ∞ ((ψ : SpaceTime d → ℝ) ∘ fun x => mkST x t)
      rw [hmkX]
      exact ψ.contDiff.comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm.contDiff.comp
          (contDiff_id.prodMk contDiff_const))
    have hf_cd : ContDiff ℝ 1 (fun x => ((ψ : SpaceTime d → ℝ) (mkST x t)) ^ 2) :=
      (hψt.pow 2).of_le (by simp)
    have hF_cd' : ContDiff ℝ 1 F := hf_cd.smul (hNext_cd.of_le (by simp))
    have hgg := gaussGreen_outward_allDim hΩ isOpen_univ (subset_univ _) hF_cd'.contDiffOn
    have hsurf_eq : ∫ x, ⟪F x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ
          ∂TauCeti.PDE.surfaceMeasure Ω =
        ∫ x, ((ψ : SpaceTime d → ℝ) (mkST x t)) ^ 2 ∂TauCeti.PDE.surfaceMeasure Ω := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hxfr
      simp only [F, real_inner_smul_left, hNext_eq x hxfr, real_inner_self_eq_norm_sq,
        norm_boundaryOutwardUnitNormal_allDim hΩ hxfr, one_pow, mul_one]
    rw [← hsurf_eq, ← hgg]
    have hdiv_le : ∀ x ∈ Ω, TauCeti.PDE.divVec F x ≤
        Csq * |(ψ : SpaceTime d → ℝ) (mkST x t)| ^ 2 +
          ‖_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x t)‖ ^ 2 := by
      intro x _
      have hdiv_prod := TauCeti.PDE.divVec_smul_fun
        (hf_cd.differentiable one_ne_zero x)
        ((hNext_cd.of_le (by simp)).differentiable one_ne_zero x)
      change TauCeti.PDE.divVec F x = _ at hdiv_prod
      rw [hdiv_prod]
      have hgrad_inner : ⟪_root_.gradient (fun y => ((ψ : SpaceTime d → ℝ) (mkST y t)) ^ 2) x,
          Next x⟫_ℝ = 2 * (ψ : SpaceTime d → ℝ) (mkST x t) *
          ⟪_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x t), mkST (Next x) 0⟫_ℝ := by
        have hψd : HasFDerivAt (ψ : SpaceTime d → ℝ)
            (fderiv ℝ (ψ : SpaceTime d → ℝ) (mkST x t)) (mkST x t) :=
          (ψ.contDiff.differentiable (by simp) _).hasFDerivAt
        have hψy := hψd.comp x (hasFDerivAt_mkST_space x t)
        have hsqd : HasFDerivAt (fun y => ((ψ : SpaceTime d → ℝ) (mkST y t)) ^ 2)
            ((2 * (ψ : SpaceTime d → ℝ) (mkST x t)) •
              ((fderiv ℝ (ψ : SpaceTime d → ℝ) (mkST x t)).comp
                (((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
                  ℝ).symm : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] SpaceTime d).comp
                  (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)))) x := by
          simpa using (hψy.pow 2)
        have hg_eq : ⟪_root_.gradient (fun y => ((ψ : SpaceTime d → ℝ) (mkST y t)) ^ 2) x,
            Next x⟫_ℝ =
            fderiv ℝ (fun y => ((ψ : SpaceTime d → ℝ) (mkST y t)) ^ 2) x (Next x) := by
          have hf1 := (hasGradientAt_iff_hasFDerivAt.mp
            ((hf_cd.differentiable one_ne_zero x).hasGradientAt)).fderiv
          rw [hf1, InnerProductSpace.toDual_apply_apply]
        rw [hg_eq, hsqd.fderiv]
        simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
          smul_eq_mul]
        have hmk : (((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
            ℝ).symm : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] SpaceTime d) (Next x, 0)) =
            mkST (Next x) 0 := by
          rw [mkST_def]; rfl
        have hfd := (hasGradientAt_iff_hasFDerivAt.mp
          (ψ.contDiff.differentiable (by simp) (mkST x t)).hasGradientAt).fderiv
        have hdual : fderiv ℝ (ψ : SpaceTime d → ℝ) (mkST x t) (mkST (Next x) 0) =
            ⟪_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x t), mkST (Next x) 0⟫_ℝ := by
          rw [hfd, InnerProductSpace.toDual_apply_apply]
        rw [hmk, hdual]
      rw [hgrad_inner]
      have hcs : |⟪_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x t), mkST (Next x) 0⟫_ℝ| ≤
          ‖_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x t)‖ := by
        have h1 := abs_real_inner_le_norm (_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x t))
          (mkST (Next x) 0)
        have h2 : ‖mkST (Next x) 0‖ = ‖Next x‖ := by
          have hsq : ‖mkST (Next x) 0‖ ^ 2 = ‖Next x‖ ^ 2 := by
            rw [mkST_def, WithLp.prod_norm_sq_eq_of_L2]; simp
          nlinarith [norm_nonneg (mkST (Next x) 0), norm_nonneg (Next x)]
        rw [h2] at h1
        exact h1.trans (mul_le_of_le_one_right (norm_nonneg _) (hNext_norm x))
      have hdiv_bd : TauCeti.PDE.divVec Next x ≤ D_N :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hDN x)
      have h1 : 2 * (ψ : SpaceTime d → ℝ) (mkST x t) *
          ⟪_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x t), mkST (Next x) 0⟫_ℝ ≤
          |(ψ : SpaceTime d → ℝ) (mkST x t)| ^ 2 +
            ‖_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x t)‖ ^ 2 := by
        have hmul : 2 * |(ψ : SpaceTime d → ℝ) (mkST x t)| *
            |⟪_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x t), mkST (Next x) 0⟫_ℝ| ≤
            |(ψ : SpaceTime d → ℝ) (mkST x t)| ^ 2 +
              |⟪_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x t), mkST (Next x) 0⟫_ℝ| ^ 2 := by
          nlinarith [sq_nonneg (|(ψ : SpaceTime d → ℝ) (mkST x t)| -
            |⟪_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x t), mkST (Next x) 0⟫_ℝ|)]
        have hsq_le := sq_le_sq' (abs_le.mp hcs).1 (abs_le.mp hcs).2
        calc
          2 * (ψ : SpaceTime d → ℝ) (mkST x t) *
              ⟪_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x t), mkST (Next x) 0⟫_ℝ
            ≤ |2 * (ψ : SpaceTime d → ℝ) (mkST x t) *
                ⟪_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x t), mkST (Next x) 0⟫_ℝ| :=
              le_abs_self _
          _ = 2 * |(ψ : SpaceTime d → ℝ) (mkST x t)| *
                |⟪_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x t), mkST (Next x) 0⟫_ℝ| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ |(ψ : SpaceTime d → ℝ) (mkST x t)| ^ 2 +
                ‖_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x t)‖ ^ 2 := by
              linarith [hmul, hsq_le,
                sq_abs ⟪_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x t), mkST (Next x) 0⟫_ℝ]
      have h2 : ((ψ : SpaceTime d → ℝ) (mkST x t)) ^ 2 * TauCeti.PDE.divVec Next x ≤
          D_N * |(ψ : SpaceTime d → ℝ) (mkST x t)| ^ 2 := by
        rw [← sq_abs ((ψ : SpaceTime d → ℝ) (mkST x t)), mul_comm]
        exact mul_le_mul_of_nonneg_right hdiv_bd (sq_nonneg _)
      have h3 : (1 + D_N) * |(ψ : SpaceTime d → ℝ) (mkST x t)| ^ 2 ≤
          Csq * |(ψ : SpaceTime d → ℝ) (mkST x t)| ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      linarith
    have hint_L : IntegrableOn (TauCeti.PDE.divVec F) Ω volume :=
      ((TauCeti.PDE.continuous_divVec hF_cd').continuousOn.mono
        subset_closure).integrableOn_compact hΩ.isCompact_closure |>.mono_set subset_closure
    have hgc : Continuous (_root_.gradient (ψ : SpaceTime d → ℝ)) :=
      (InnerProductSpace.toDual ℝ (SpaceTime d)).symm.continuous.comp
        (ψ.contDiff.continuous_fderiv (by simp))
    have hint_R : IntegrableOn (fun x => Csq * |(ψ : SpaceTime d → ℝ) (mkST x t)| ^ 2 +
        ‖_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x t)‖ ^ 2) Ω volume := by
      have hcont : Continuous (fun x => Csq * |(ψ : SpaceTime d → ℝ) (mkST x t)| ^ 2 +
          ‖_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x t)‖ ^ 2) :=
        (continuous_const.mul ((ψ.contDiff.continuous.comp
          (continuous_mkST_space t)).abs.pow 2)).add
          ((hgc.comp (continuous_mkST_space t)).norm.pow 2)
      exact (hcont.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
    exact setIntegral_mono_on hint_L hint_R hΩ.isOpen.measurableSet hdiv_le
  have hnorm_lat_sq : ‖latSliceTestL hΩ T ψ‖ ^ 2 =
      ∫ t in Ioo 0 T, ∫ x, ((ψ : SpaceTime d → ℝ) (mkST x t)) ^ 2
        ∂TauCeti.PDE.surfaceMeasure Ω := by
    have := isFiniteMeasure_Ioo T
    have := isFiniteMeasure_surfaceMeasure_allDim hΩ
    have hint_prod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        ((ψ : SpaceTime d → ℝ) (mkST p.2 p.1)) ^ 2) (latMeasure Ω T) := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (latSlice_memLp hΩ T ψ).integrable_norm_pow two_ne_zero
    have hL2 : ‖latSliceTestL hΩ T ψ‖ ^ 2 =
        ∫ p : ℝ × EuclideanSpace ℝ (Fin d), ((ψ : SpaceTime d → ℝ) (mkST p.2 p.1)) ^ 2
          ∂latMeasure Ω T := by
      rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (latSliceTestL hΩ T ψ)]
      refine integral_congr_ae ?_
      filter_upwards [(latSlice_memLp hΩ T ψ).coeFn_toLp] with p hp
      change ‖((latSlice_memLp hΩ T ψ).toLp _) p‖ ^ 2 = _
      rw [hp, Real.norm_eq_abs, sq_abs]
    rw [hL2, latMeasure_def]
    rw [latMeasure_def] at hint_prod
    exact MeasureTheory.integral_prod _ hint_prod
  have hv_int := testFunction_value_sq_integrableOn (cylOpenSet Ω T) ψ
  have hg_int := testFunction_gradient_sq_integrableOn (cylOpenSet Ω T) ψ
  have hf_intOn : IntegrableOn (fun z : SpaceTime d =>
      Csq * |(ψ : SpaceTime d → ℝ) z| ^ 2 + ‖_root_.gradient (ψ : SpaceTime d → ℝ) z‖ ^ 2)
      (cylOpenSet Ω T) volume :=
    (hv_int.const_mul Csq).add hg_int
  have hf_swap : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      Csq * |(ψ : SpaceTime d → ℝ) (mkST p.2 p.1)| ^ 2 +
        ‖_root_.gradient (ψ : SpaceTime d → ℝ) (mkST p.2 p.1)‖ ^ 2)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)) := by
    rw [Measure.prod_restrict]
    have hp := integrableOn_cylOpenSet_iff.mp hf_intOn
    rw [Measure.volume_eq_prod] at hp
    exact hp.swap
  have hint_L : IntegrableOn (fun t => ∫ x, ((ψ : SpaceTime d → ℝ) (mkST x t)) ^ 2
      ∂TauCeti.PDE.surfaceMeasure Ω) (Ioo 0 T) volume := by
    have := isFiniteMeasure_Ioo T
    have := isFiniteMeasure_surfaceMeasure_allDim hΩ
    have hint_prod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        ((ψ : SpaceTime d → ℝ) (mkST p.2 p.1)) ^ 2) (latMeasure Ω T) := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (latSlice_memLp hΩ T ψ).integrable_norm_pow two_ne_zero
    rw [latMeasure_def] at hint_prod
    exact hint_prod.integral_prod_left
  have hint_R : IntegrableOn (fun t => ∫ x in Ω, Csq * |(ψ : SpaceTime d → ℝ) (mkST x t)| ^ 2 +
      ‖_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x t)‖ ^ 2) (Ioo 0 T) volume :=
    hf_swap.integral_prod_left
  have hrhs_eq : ∫ t in Ioo 0 T, ∫ x in Ω,
        Csq * |(ψ : SpaceTime d → ℝ) (mkST x t)| ^ 2 +
          ‖_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x t)‖ ^ 2 =
      Csq * ‖TauCeti.W1p.value u‖ ^ 2 + ‖TauCeti.W1p.gradient u‖ ^ 2 := by
    rw [← setIntegral_cylOpenSet_fubini_time_space hf_intOn]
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
  have hle_sq : ‖latSliceTestL hΩ T ψ‖ ^ 2 ≤ Csq * ‖u‖ ^ 2 := by
    calc
      ‖latSliceTestL hΩ T ψ‖ ^ 2
        ≤ ∫ t in Ioo 0 T, ∫ x in Ω, Csq * |(ψ : SpaceTime d → ℝ) (mkST x t)| ^ 2 +
            ‖_root_.gradient (ψ : SpaceTime d → ℝ) (mkST x t)‖ ^ 2 := by
          rw [hnorm_lat_sq]
          exact setIntegral_mono_on hint_L hint_R measurableSet_Ioo fun t _ => hslice t
      _ = Csq * ‖TauCeti.W1p.value u‖ ^ 2 + ‖TauCeti.W1p.gradient u‖ ^ 2 := hrhs_eq
      _ ≤ Csq * (‖TauCeti.W1p.value u‖ ^ 2 + ‖TauCeti.W1p.gradient u‖ ^ 2) := by
          nlinarith [sq_nonneg ‖TauCeti.W1p.gradient u‖]
      _ = Csq * ‖u‖ ^ 2 := by
          rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u]
  have hsq_eq : (Real.sqrt Csq * ‖u‖) ^ 2 = Csq * ‖u‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  nlinarith [norm_nonneg (latSliceTestL hΩ T ψ), mul_nonneg (Real.sqrt_nonneg Csq) (norm_nonneg u)]

/-- Continuous lateral boundary trace `γ_lat : W^{1,2}(Q) →L[ℝ] L²((0, T) × ∂Ω)`. -/
def latTraceL {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ) :
    TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2 →L[ℝ] Lp ℝ 2 (latMeasure Ω T) :=
  (latSliceTestL hΩ T).extendOfNorm (testRestrictL hΩ T)

theorem latTraceL_ofTestFunction_ae {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ)
    (ψ : 𝓓((⊤ : Opens (SpaceTime d)), ℝ)) :
    latTraceL hΩ T (TauCeti.W1p.restrictL (le_top : cylOpen hΩ.isOpen T ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ψ)) =ᵐ[latMeasure Ω T]
        fun p => (ψ : SpaceTime d → ℝ) (mkST p.2 p.1) := by
  have heq : latTraceL hΩ T (testRestrictL hΩ T ψ) = latSliceTestL hΩ T ψ :=
    LinearMap.extendOfNorm_eq (testRestrictL_denseRange hΩ T)
      (exists_norm_latSliceTestL_le hΩ T) ψ
  change latTraceL hΩ T (testRestrictL hΩ T ψ) =ᵐ[latMeasure Ω T] _
  rw [heq]
  exact (latSlice_memLp hΩ T ψ).coeFn_toLp

theorem ae_latMeasure_Ioo_prod_frontier {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ) :
    ∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin d) ∂latMeasure Ω T,
      p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω := by
  have := isFiniteMeasure_Ioo T
  have := isFiniteMeasure_surfaceMeasure_allDim hΩ
  rw [latMeasure_def]
  have h1 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), t ∈ Ioo 0 T :=
    ae_restrict_mem measurableSet_Ioo
  have h2 : ∀ᵐ x ∂TauCeti.PDE.surfaceMeasure Ω, x ∈ frontier Ω :=
    TauCeti.PDE.ae_surfaceMeasure_frontier Ω
  exact (Measure.quasiMeasurePreserving_fst.ae h1).and
    (Measure.quasiMeasurePreserving_snd.ae h2)

theorem latTrace_eq_of_isC1OnClosure {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ)
    {g : SpaceTime d → ℝ} (hg : IsC1OnClosure (cylOpenSet Ω T) g)
    {u : TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2}
    (hu : TauCeti.W1p.value u =ᵐ[volume.restrict (cylOpenSet Ω T)] g) :
    latTraceL hΩ T u =ᵐ[latMeasure Ω T] fun p => g (mkST p.2 p.1) := by
  by_cases hT : 0 < T
  · obtain ⟨Φ, M, _, hΦ_tend, hΦ_bd, hg_bd, hg_tend⟩ := isC1OnClosure_testApprox hΩ T hg hu
    have htr_tend : Tendsto (fun n => latTraceL hΩ T (testRestrictL hΩ T (Φ n))) atTop
        (𝓝 (latTraceL hΩ T u)) :=
      ((latTraceL hΩ T).continuous.tendsto u).comp hΦ_tend
    have htr_eq : ∀ n, latTraceL hΩ T (testRestrictL hΩ T (Φ n)) =
        (latSlice_memLp hΩ T (Φ n)).toLp _ := fun n =>
      LinearMap.extendOfNorm_eq (testRestrictL_denseRange hΩ T)
        (exists_norm_latSliceTestL_le hΩ T) (Φ n)
    have : IsFiniteMeasure (latMeasure Ω T) := isFiniteMeasure_latMeasure hΩ T
    have hrestrict : (latMeasure Ω T).restrict (Ioo 0 T ×ˢ frontier Ω) = latMeasure Ω T :=
      Measure.restrict_eq_self_of_ae_mem (ae_latMeasure_Ioo_prod_frontier hΩ T)
    have hg_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) => g (mkST p.2 p.1))
        (Ioo 0 T ×ˢ frontier Ω) :=
      (isC1OnClosure_continuousOn hg).comp
        (continuous_mkST_pair.comp (continuous_snd.prodMk continuous_fst)).continuousOn
        fun p hp => mkST_mem_closure_cylOpenSet hT (frontier_subset_closure hp.2)
          (Ioo_subset_Icc_self hp.1)
    have hg_meas : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => g (mkST p.2 p.1))
        (latMeasure Ω T) := by
      rw [← hrestrict]
      exact hg_cont.aestronglyMeasurable (measurableSet_Ioo.prod isClosed_frontier.measurableSet)
    have hg_mem : MemLp (fun p : ℝ × EuclideanSpace ℝ (Fin d) => g (mkST p.2 p.1)) 2
        (latMeasure Ω T) := by
      refine MemLp.of_bound hg_meas M ?_
      filter_upwards [ae_latMeasure_Ioo_prod_frontier hΩ T] with p hp
      exact hg_bd _ (mkST_mem_closure_cylOpenSet hT (frontier_subset_closure hp.2)
        (Ioo_subset_Icc_self hp.1))
    have hL2_tend : Tendsto (fun n => (latSlice_memLp hΩ T (Φ n)).toLp _) atTop
        (𝓝 (hg_mem.toLp _)) := by
      refine tendsto_toLp_of_bounded_ae_tendsto (fun n => latSlice_memLp hΩ T (Φ n)) hg_mem M
        (fun n => Eventually.of_forall fun p => hΦ_bd n (mkST p.2 p.1)) ?_ ?_
      · filter_upwards [ae_latMeasure_Ioo_prod_frontier hΩ T] with p hp
        exact hg_bd _ (mkST_mem_closure_cylOpenSet hT (frontier_subset_closure hp.2)
          (Ioo_subset_Icc_self hp.1))
      · filter_upwards [ae_latMeasure_Ioo_prod_frontier hΩ T] with p hp
        exact hg_tend _ (mkST_mem_closure_cylOpenSet hT (frontier_subset_closure hp.2)
          (Ioo_subset_Icc_self hp.1))
    have hlim_eq : latTraceL hΩ T u = hg_mem.toLp _ :=
      tendsto_nhds_unique (by simpa only [htr_eq] using htr_tend) hL2_tend
    rw [hlim_eq]
    exact hg_mem.coeFn_toLp
  · filter_upwards [ae_latMeasure_Ioo_prod_frontier hΩ T] with p hp
    exact False.elim (hT (hp.1.1.trans hp.1.2))

theorem latTraceL_w1pMulC1L_ae {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ)
    {φ : SpaceTime d → ℝ} (hφ : IsC1OnClosure (cylOpenSet Ω T) φ)
    (u : TauCeti.W1p volume (cylOpen hΩ.isOpen T) 2) :
    latTraceL hΩ T (w1pMulC1L hΩ hφ u) =ᵐ[latMeasure Ω T]
      fun p => φ (mkST p.2 p.1) * latTraceL hΩ T u p := by
  by_cases hT : 0 < T
  · obtain ⟨M₀, _, _, _, hφ_bd, _⟩ := isC1OnClosure_bounds hΩ.isBounded T hφ
    have hrestrict : (latMeasure Ω T).restrict (Ioo 0 T ×ˢ frontier Ω) = latMeasure Ω T :=
      Measure.restrict_eq_self_of_ae_mem (ae_latMeasure_Ioo_prod_frontier hΩ T)
    have ha_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) => φ (mkST p.2 p.1))
        (Ioo 0 T ×ˢ frontier Ω) :=
      (isC1OnClosure_continuousOn hφ).comp
        (continuous_mkST_pair.comp (continuous_snd.prodMk continuous_fst)).continuousOn
        fun p hp => mkST_mem_closure_cylOpenSet hT (frontier_subset_closure hp.2)
          (Ioo_subset_Icc_self hp.1)
    have ha_meas : AEStronglyMeasurable
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) => φ (mkST p.2 p.1)) (latMeasure Ω T) := by
      rw [← hrestrict]
      exact ha_cont.aestronglyMeasurable (measurableSet_Ioo.prod isClosed_frontier.measurableSet)
    have ha_bd : ∀ᵐ p ∂latMeasure Ω T, |φ (mkST p.2 p.1)| ≤ M₀ := by
      filter_upwards [ae_latMeasure_Ioo_prod_frontier hΩ T] with p hp
      exact hφ_bd _ (mkST_mem_closure_cylOpenSet hT (frontier_subset_closure hp.2)
        (Ioo_subset_Icc_self hp.1))
    have hcont1 : Continuous (fun v => latTraceL hΩ T (w1pMulC1L hΩ hφ v)) :=
      (latTraceL hΩ T).continuous.comp (w1pMulC1L hΩ hφ).continuous
    have hcont2 : Continuous (fun v => mulBoundedLpFun (latMeasure Ω T) ha_meas ha_bd
        (latTraceL hΩ T v)) :=
      (continuous_mulBoundedLpFun (latMeasure Ω T) ha_meas ha_bd).comp
        (latTraceL hΩ T).continuous
    have hdense : (fun v => latTraceL hΩ T (w1pMulC1L hΩ hφ v)) =
        (fun v => mulBoundedLpFun (latMeasure Ω T) ha_meas ha_bd (latTraceL hΩ T v)) := by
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
      have hL1 := latTrace_eq_of_isC1OnClosure hΩ T hc1 hval_ae
      have hL2a := mulBoundedLpFun_ae (latMeasure Ω T) ha_meas ha_bd
        (latTraceL hΩ T (testRestrictL hΩ T ψ))
      have hL2b : latTraceL hΩ T (testRestrictL hΩ T ψ) =ᵐ[latMeasure Ω T]
          fun p => (ψ : SpaceTime d → ℝ) (mkST p.2 p.1) :=
        latTraceL_ofTestFunction_ae hΩ T ψ
      filter_upwards [hL1, hL2a, hL2b] with p hp1 hp2 hp3
      rw [hp1, hp2, hp3]
    have heq := congrFun hdense u
    have hmul := mulBoundedLpFun_ae (latMeasure Ω T) ha_meas ha_bd (latTraceL hΩ T u)
    filter_upwards [hmul] with p hp
    rw [heq]
    exact hp
  · filter_upwards [ae_latMeasure_Ioo_prod_frontier hΩ T] with p hp
    exact False.elim (hT (hp.1.1.trans hp.1.2))

/-- Vector-valued lateral boundary trace `γ_lat u : ℝ × ℝ^d → ℝ^N` for `u ∈ H¹(Q; ℝ^N)`. -/
def h1LatTrace {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ)
    (u : H1Cyl hΩ.isOpen T N) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i => latTraceL hΩ T (u i) p

theorem h1LatTrace_def {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ)
    (u : H1Cyl hΩ.isOpen T N) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    h1LatTrace hΩ T u p = WithLp.toLp 2 fun i => latTraceL hΩ T (u i) p := by
  rw [h1LatTrace]

@[simp]
theorem h1LatTrace_apply {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ)
    (u : H1Cyl hΩ.isOpen T N) (p : ℝ × EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    h1LatTrace hΩ T u p i = latTraceL hΩ T (u i) p := by
  rw [h1LatTrace_def]

theorem h1LatTrace_memLp {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ)
    (u : H1Cyl hΩ.isOpen T N) :
    MemLp (h1LatTrace hΩ T u) 2 (latMeasure Ω T) := by
  have hfun : h1LatTrace hΩ T u = fun p => ∑ i : Fin N,
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ)))
        (latTraceL hΩ T (u i) p) := by
    funext p
    rw [h1LatTrace_def, withLp_toLp_eq_sum_single]
    rfl
  rw [hfun]
  refine MeasureTheory.memLp_finsetSum Finset.univ fun i _ => ?_
  exact (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).comp_memLp
    (latTraceL hΩ T (u i))

theorem tendsto_h1LatTrace_L2 {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ)
    {uₙ : ℕ → H1Cyl hΩ.isOpen T N} {u : H1Cyl hΩ.isOpen T N}
    (hu : ∀ i : Fin N, Tendsto (fun n => uₙ n i) atTop (𝓝 (u i))) :
    Tendsto (fun n => ∫ p, ‖h1LatTrace hΩ T (uₙ n) p - h1LatTrace hΩ T u p‖ ^ 2
        ∂latMeasure Ω T)
      atTop (𝓝 0) := by
  have hterm : ∀ n, ∫ p, ‖h1LatTrace hΩ T (uₙ n) p - h1LatTrace hΩ T u p‖ ^ 2 ∂latMeasure Ω T =
      ∑ i : Fin N, ‖latTraceL hΩ T (uₙ n i) - latTraceL hΩ T (u i)‖ ^ 2 := fun n =>
    l2_integral_norm_sub_piLp_sq_eq_sum (latMeasure Ω T)
      (h1LatTrace hΩ T (uₙ n)) (h1LatTrace hΩ T u)
      (fun i => latTraceL hΩ T (uₙ n i)) (fun i => latTraceL hΩ T (u i))
      (fun i => Eventually.of_forall fun p => h1LatTrace_apply hΩ T (uₙ n) p i)
      (fun i => Eventually.of_forall fun p => h1LatTrace_apply hΩ T u p i)
  simp_rw [hterm]
  have hzero : (0 : ℝ) = ∑ _i : Fin N, (0 : ℝ) := by simp
  rw [hzero]
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  have htr := ((latTraceL hΩ T).continuous.tendsto (u i)).comp (hu i)
  have hnorm0 : Tendsto (fun n => ‖latTraceL hΩ T (uₙ n i) - latTraceL hΩ T (u i)‖)
      atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp htr
  simpa using hnorm0.pow 2

theorem h1LatTrace_ofTestFunction_ae {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ)
    (ψ : Fin N → 𝓓((⊤ : Opens (SpaceTime d)), ℝ)) :
    let u : H1Cyl hΩ.isOpen T N := WithLp.toLp 2 fun i =>
      TauCeti.W1p.restrictL (le_top : cylOpen hΩ.isOpen T ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (ψ i))
    h1LatTrace hΩ T u =ᵐ[latMeasure Ω T]
      fun p => WithLp.toLp 2 fun i => (ψ i : SpaceTime d → ℝ) (mkST p.2 p.1) := by
  intro u
  have hcomp : ∀ i : Fin N, ∀ᵐ p ∂latMeasure Ω T,
      latTraceL hΩ T (u i) p = (ψ i : SpaceTime d → ℝ) (mkST p.2 p.1) :=
    fun i => latTraceL_ofTestFunction_ae hΩ T (ψ i)
  rw [← Filter.eventually_all] at hcomp
  filter_upwards [hcomp] with p hp
  ext i
  rw [h1LatTrace_apply, hp i]

theorem h1LatTrace_h1CylMulC1_ae {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ)
    {φ : SpaceTime d → ℝ} (hφ : IsC1OnClosure (cylOpenSet Ω T) φ) (u : H1Cyl hΩ.isOpen T N) :
    h1LatTrace hΩ T (h1CylMulC1 hΩ hφ u) =ᵐ[latMeasure Ω T]
      fun p => φ (mkST p.2 p.1) • h1LatTrace hΩ T u p := by
  have hcomp : ∀ i : Fin N, ∀ᵐ p ∂latMeasure Ω T,
      latTraceL hΩ T (w1pMulC1L hΩ hφ (u i)) p = φ (mkST p.2 p.1) * latTraceL hΩ T (u i) p :=
    fun i => latTraceL_w1pMulC1L_ae hΩ T hφ (u i)
  rw [← Filter.eventually_all] at hcomp
  filter_upwards [hcomp] with p hp
  ext i
  rw [h1LatTrace_apply, h1CylMulC1_apply, hp i, PiLp.smul_apply, smul_eq_mul, h1LatTrace_apply]

end LateralTrace

end Papers.arxiv_2110_12465
