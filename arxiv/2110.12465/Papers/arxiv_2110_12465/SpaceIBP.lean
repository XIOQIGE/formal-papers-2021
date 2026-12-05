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

public import Papers.arxiv_2110_12465.TimeIBP

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial Integration by Parts `(2.10)` on the Space-Time Cylinder

Establishes `space_ibp_h1Cyl`, the spatial integration-by-parts formula `(2.10)` on
`Ω × (0, t)` for any `t ∈ (0, T]` and `u ∈ H¹(Q; ℝ^N)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_12465

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Topology

section SpaceIBP

private theorem continuous_mkST_space_sibp {d : ℕ} (τ : ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) => mkST x τ) := by
  have h : (fun x : EuclideanSpace ℝ (Fin d) => mkST x τ) =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm ∘
        fun x => (x, τ) := by
    funext x; rw [mkST_def]; rfl
  rw [h]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

private theorem contDiff_mkST_space_sibp {d : ℕ} (τ : ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) => mkST x τ) := by
  have h : (fun x : EuclideanSpace ℝ (Fin d) => mkST x τ) =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm ∘
        fun x => (x, τ) := by
    funext x; rw [mkST_def]; rfl
  rw [h]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm.contDiff.comp
    (contDiff_id.prodMk contDiff_const)

private theorem space_ibp_testFunction {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ Ioc 0 T)
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k))
    (hSymm : ∀ k : Fin (d + 1), ∀ z ∈ closure (cylOpenSet Ω T), (H k z).IsSymm)
    (ψ : Fin N → 𝓓((⊤ : Opens (SpaceTime d)), ℝ)) :
    let u : H1Cyl hΩ.isOpen T N := WithLp.toLp 2 fun i =>
      TauCeti.W1p.restrictL (le_top : cylOpen hΩ.isOpen T ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (ψ i))
    ∑ k : Fin d, ∫ z in cylOpenSet Ω t,
        ⟪(H k.succ z).toEuclideanLin (h1PartialVec u k.succ z), h1ValVec u z⟫_ℝ =
      (1 / 2 : ℝ) *
        ((∫ p, ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
            h1LatTrace hΩ T u p⟫_ℝ ∂latMeasure Ω t) -
          ∑ k : Fin d, ∫ z in cylOpenSet Ω t,
            ⟪(stMatrixDeriv k.succ (H k.succ) z).toEuclideanLin (h1ValVec u z),
              h1ValVec u z⟫_ℝ) := by
  intro u
  let ψVec : SpaceTime d → EuclideanSpace ℝ (Fin N) := fun z =>
    WithLp.toLp 2 fun i => (ψ i : SpaceTime d → ℝ) z
  let ψDk : Fin d → SpaceTime d → EuclideanSpace ℝ (Fin N) := fun k z =>
    WithLp.toLp 2 fun i => stDeriv k.succ (ψ i : SpaceTime d → ℝ) z
  have hval_ae : h1ValVec u =ᵐ[volume.restrict (cylOpenSet Ω t)] ψVec :=
    ae_restrict_of_ae_restrict_of_subset (cylOpenSet_mono_time Ω ht.2)
      (h1ValVec_ofTestFunction_ae hΩ.isOpen T ψ)
  have hpar_ae : ∀ k : Fin d, h1PartialVec u k.succ =ᵐ[volume.restrict (cylOpenSet Ω t)] ψDk k :=
    fun k => ae_restrict_of_ae_restrict_of_subset (cylOpenSet_mono_time Ω ht.2)
      (h1PartialVec_ofTestFunction_ae hΩ.isOpen T ψ k.succ)
  have hlat_ae : h1LatTrace hΩ T u =ᵐ[latMeasure Ω t] fun p => ψVec (mkST p.2 p.1) := by
    rw [← latMeasure_restrict_Ioo_eq hΩ ht.2]
    exact ae_restrict_of_ae (h1LatTrace_ofTestFunction_ae hΩ T ψ)
  choose W_H hWH_open hWH_sub hWH_cd using fun p : Fin d × Fin N × Fin N =>
    (isC1OnClosure_iff (cylOpenSet Ω T) (fun w => H p.1.succ w p.2.1 p.2.2)).mp
      ((isC1MatrixOnClosure_def _ _).mp (hH p.1.succ) p.2.1 p.2.2)
  let W : Set (SpaceTime d) := ⋂ p : Fin d × Fin N × Fin N, W_H p
  have hW_open : IsOpen W := isOpen_iInter_of_finite fun p => hWH_open p
  have hW_sub : closure (cylOpenSet Ω T) ⊆ W :=
    subset_iInter fun p => hWH_sub p
  have hH_cd : ∀ k : Fin d, ∀ i j : Fin N, ContDiffOn ℝ 1 (fun w => H k.succ w i j) W :=
    fun k i j => (hWH_cd (k, i, j)).mono (iInter_subset W_H (k, i, j))
  have hψ_cd : ContDiff ℝ ∞ ψVec := by
    have hfun : ψVec = fun z => ∑ i : Fin N,
        ((ψ i : SpaceTime d → ℝ) z) • EuclideanSpace.single i (1 : ℝ) := by
      funext z
      ext j
      simp [ψVec, Finset.sum_apply, Pi.single_apply]
    rw [hfun]
    exact ContDiff.sum fun i _ => (ψ i).contDiff.smul contDiff_const
  have hψ_der : ∀ (k : Fin d) (z : SpaceTime d), stDeriv k.succ ψVec z = ψDk k z := fun k z => by
    ext i
    rw [stDeriv_def]
    have hc := congrArg (fun f : SpaceTime d →L[ℝ] ℝ => f (stDir k.succ))
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.comp z
        ((hψ_cd.differentiable (by simp) z).hasFDerivAt)).fderiv)
    have hc' : fderiv ℝ (ψ i : SpaceTime d → ℝ) z (stDir k.succ) =
        (fderiv ℝ ψVec z (stDir k.succ)) i := hc
    rw [← hc']
    dsimp only [ψDk]
    rw [stDeriv_def]
  have hslice : ∀ τ ∈ Ioo 0 t,
      ∫ x in Ω, ∑ k : Fin d,
        (⟪(H k.succ (mkST x τ)).toEuclideanLin (ψDk k (mkST x τ)), ψVec (mkST x τ)⟫_ℝ +
          (1 / 2 : ℝ) * ⟪(stMatrixDeriv k.succ (H k.succ) (mkST x τ)).toEuclideanLin
            (ψVec (mkST x τ)), ψVec (mkST x τ)⟫_ℝ) =
      (1 / 2 : ℝ) * ∫ x, ⟪(bdryMatrix Ω H x τ).toEuclideanLin (ψVec (mkST x τ)),
        ψVec (mkST x τ)⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω := by
    intro τ hτ
    have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
    let mkX : EuclideanSpace ℝ (Fin d) → SpaceTime d := fun x => mkST x τ
    have hmkX_cont : Continuous mkX := continuous_mkST_space_sibp τ
    have hmkX_cd : ContDiff ℝ ∞ mkX := contDiff_mkST_space_sibp τ
    let U : Set (EuclideanSpace ℝ (Fin d)) := mkX ⁻¹' W
    have hU_open : IsOpen U := hW_open.preimage hmkX_cont
    have hU_sub : closure Ω ⊆ U := fun x hx =>
      hW_sub (mkST_mem_closure_cylOpenSet hT hx hτT)
    let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x =>
      ∑ k : Fin d, ((1 / 2 : ℝ) * ⟪(H k.succ (mkX x)).toEuclideanLin (ψVec (mkX x)),
        ψVec (mkX x)⟫_ℝ) • EuclideanSpace.single k (1 : ℝ)
    have hF_cd : ContDiffOn ℝ 1 F U := by
      refine ContDiffOn.sum fun k _ => ?_
      have hterm : ContDiffOn ℝ 1 (fun x =>
          ∑ i : Fin N, ∑ j : Fin N,
            H k.succ (mkX x) i j * ψVec (mkX x) j * ψVec (mkX x) i) U := by
        refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
        have hH' : ContDiffOn ℝ 1 (fun x => H k.succ (mkX x) i j) U :=
          (hH_cd k i j).comp (hmkX_cd.of_le (by simp)).contDiffOn (fun _ hx => hx)
        have hψj : ContDiffOn ℝ 1 (fun x => ψVec (mkX x) j) U :=
          (((EuclideanSpace.proj j : _ →L[ℝ] ℝ).contDiff.comp (hψ_cd.comp hmkX_cd)).of_le
            (by simp)).contDiffOn
        have hψi : ContDiffOn ℝ 1 (fun x => ψVec (mkX x) i) U :=
          (((EuclideanSpace.proj i : _ →L[ℝ] ℝ).contDiff.comp (hψ_cd.comp hmkX_cd)).of_le
            (by simp)).contDiffOn
        exact (hH'.mul hψj).mul hψi
      have heq : ∀ x, (1 / 2 : ℝ) * ⟪(H k.succ (mkX x)).toEuclideanLin (ψVec (mkX x)),
          ψVec (mkX x)⟫_ℝ = (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
            H k.succ (mkX x) i j * ψVec (mkX x) j * ψVec (mkX x) i := by
        intro x
        congr 1
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp_rw [heq]
      exact (contDiffOn_const.mul hterm).smul contDiffOn_const
    have hgg := gaussGreen_outward_allDim hΩ hU_open hU_sub hF_cd
    have hdiv_eq : ∀ x ∈ Ω, TauCeti.PDE.divVec F x = ∑ k : Fin d,
        (⟪(H k.succ (mkST x τ)).toEuclideanLin (ψDk k (mkST x τ)), ψVec (mkST x τ)⟫_ℝ +
          (1 / 2 : ℝ) * ⟪(stMatrixDeriv k.succ (H k.succ) (mkST x τ)).toEuclideanLin
            (ψVec (mkST x τ)), ψVec (mkST x τ)⟫_ℝ) := by
      intro x hx
      have hdiffF : DifferentiableAt ℝ F x :=
        (hF_cd.differentiableOn one_ne_zero x (hU_sub (subset_closure hx))).differentiableAt
          (hU_open.mem_nhds (hU_sub (subset_closure hx)))
      rw [TauCeti.PDE.divVec_eq_sum_single hdiffF]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hx_cl : mkST x τ ∈ closure (cylOpenSet Ω T) :=
        mkST_mem_closure_cylOpenSet hT (subset_closure hx) hτT
      have hdiffH : ∀ i j : Fin N, DifferentiableAt ℝ (fun y => H k.succ y i j) (mkST x τ) :=
        fun i j => ((hH_cd k i j).differentiableOn one_ne_zero _
          (hW_sub hx_cl)).differentiableAt (hW_open.mem_nhds (hW_sub hx_cl))
      have hdiffψ : DifferentiableAt ℝ ψVec (mkST x τ) :=
        hψ_cd.differentiable (by simp) (mkST x τ)
      have hdiff_sc : DifferentiableAt ℝ
          (fun y => ⟪(H k.succ y).toEuclideanLin (ψVec y), ψVec y⟫_ℝ) (mkST x τ) := by
        have heq : (fun y => ⟪(H k.succ y).toEuclideanLin (ψVec y), ψVec y⟫_ℝ) =
            fun y => ∑ i : Fin N, ∑ j : Fin N, H k.succ y i j * ψVec y j * ψVec y i := by
          funext y
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [heq]
        refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
        exact ((hdiffH i j).mul
          ((EuclideanSpace.proj j : _ →L[ℝ] ℝ).differentiableAt.comp _ hdiffψ)).mul
          ((EuclideanSpace.proj i : _ →L[ℝ] ℝ).differentiableAt.comp _ hdiffψ)
      have hF_coord : (fun y => F y k) = fun y =>
          (1 / 2 : ℝ) * ⟪(H k.succ (mkX y)).toEuclideanLin (ψVec (mkX y)), ψVec (mkX y)⟫_ℝ := by
        funext y
        simp [F, Finset.sum_apply, Pi.single_apply]
      rw [hF_coord]
      have hmkX_d : HasFDerivAt mkX
          (((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
            ℝ).symm : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] SpaceTime d).comp
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) x := by
        have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => (y, τ))
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) x :=
          (hasFDerivAt_id x).prodMk (hasFDerivAt_const τ x)
        have h2 := ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
          ℝ).symm : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] SpaceTime d).hasFDerivAt.comp x h1
        have h3 : mkX = ⇑(WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
            ℝ).symm ∘ fun y => (y, τ) := by
          funext y; dsimp only [mkX]; rw [mkST_def]; rfl
        rwa [h3]
      have hcomp := (hdiff_sc.hasFDerivAt.const_mul (1 / 2 : ℝ)).comp x hmkX_d
      have heq_comp : (fun y => (1 / 2 : ℝ) *
          ⟪(H k.succ (mkX y)).toEuclideanLin (ψVec (mkX y)), ψVec (mkX y)⟫_ℝ) =
          (fun y => (1 / 2 : ℝ) * ⟪(H k.succ y).toEuclideanLin (ψVec y), ψVec y⟫_ℝ) ∘ mkX := rfl
      rw [heq_comp, hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.inl_apply,
        smul_eq_mul]
      have hmk_dir : ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
          ℝ).symm : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] SpaceTime d)
          (EuclideanSpace.single k 1, 0) = stDir k.succ := by
        rw [stDir_succ, mkST_def]; rfl
      rw [hmk_dir, ← stDeriv_def]
      have hpt := pointwise_symm_mul_deriv_identity (hSymm k.succ _ hx_cl) hdiffH hdiffψ k.succ
      rw [hψ_der] at hpt
      linarith
    have hbdry_eq : ∀ x, ⟪F x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ =
        (1 / 2 : ℝ) * ⟪(bdryMatrix Ω H x τ).toEuclideanLin (ψVec (mkST x τ)),
          ψVec (mkST x τ)⟫_ℝ := by
      intro x
      have hF_coord : ∀ k : Fin d, F x k = (1 / 2 : ℝ) *
          ⟪(H k.succ (mkX x)).toEuclideanLin (ψVec (mkX x)), ψVec (mkX x)⟫_ℝ := fun k => by
        simp [F, Finset.sum_apply, Pi.single_apply]
      rw [PiLp.inner_apply]
      simp_rw [hF_coord, RCLike.inner_apply, conj_trivial]
      have hb_eq : ⟪(bdryMatrix Ω H x τ).toEuclideanLin (ψVec (mkST x τ)),
            ψVec (mkST x τ)⟫_ℝ =
          ∑ k : Fin d, TauCeti.PDE.boundaryOutwardUnitNormal Ω x k *
            ⟪(H k.succ (mkST x τ)).toEuclideanLin (ψVec (mkST x τ)),
              ψVec (mkST x τ)⟫_ℝ := by
        rw [bdryMatrix_def, sum_toEuclideanLin, sum_inner]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_toEuclideanLin, real_inner_smul_left]
      rw [hb_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by dsimp only [mkX]; ring
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hdiv_eq] at hgg
    simp_rw [hbdry_eq, integral_const_mul] at hgg
    exact hgg
  obtain ⟨KH, _, hKH⟩ := exists_opNorm_bound_of_isC1Matrix_family hΩ hH
  obtain ⟨Kd, _, hKd⟩ := exists_deriv_opNorm_bound_of_isC1Matrix_family hΩ hH
  obtain ⟨KB, _, hKB⟩ := exists_opNorm_bound_of_bdryMatrix hΩ hT hH
  have hKH_sub : ∀ k : Fin d, ∀ᵐ z ∂volume.restrict (cylOpenSet Ω t),
      ∀ v : EuclideanSpace ℝ (Fin N), ‖(H k.succ z).toEuclideanLin v‖ ≤ KH * ‖v‖ := fun k => by
    filter_upwards [ae_restrict_mem (isOpen_cylOpenSet hΩ.isOpen t).measurableSet] with z hz v
    exact hKH k.succ z (subset_closure (cylOpenSet_mono_time Ω ht.2 hz)) v
  have hKd_sub : ∀ k : Fin d, ∀ᵐ z ∂volume.restrict (cylOpenSet Ω t),
      ∀ v : EuclideanSpace ℝ (Fin N),
        ‖(stMatrixDeriv k.succ (H k.succ) z).toEuclideanLin v‖ ≤ Kd * ‖v‖ := fun k => by
    filter_upwards [ae_restrict_mem (isOpen_cylOpenSet hΩ.isOpen t).measurableSet] with z hz v
    exact hKd k.succ k.succ z (subset_closure (cylOpenSet_mono_time Ω ht.2 hz)) v
  have hHm : ∀ k : Fin d, ∀ i j, AEStronglyMeasurable (fun z => H k.succ z i j)
      (volume.restrict (cylOpenSet Ω t)) := fun k i j =>
    (aestronglyMeasurable_isC1Matrix_cylOpenSet hΩ (hH k.succ) i j).mono_measure
      (Measure.restrict_mono (cylOpenSet_mono_time Ω ht.2) le_rfl)
  have hdm : ∀ k : Fin d, ∀ i j,
      AEStronglyMeasurable (fun z => stMatrixDeriv k.succ (H k.succ) z i j)
        (volume.restrict (cylOpenSet Ω t)) := fun k i j =>
    (aestronglyMeasurable_deriv_isC1Matrix_cylOpenSet hΩ (hH k.succ) k.succ i j).mono_measure
      (Measure.restrict_mono (cylOpenSet_mono_time Ω ht.2) le_rfl)
  have hψ_mem : MemLp ψVec 2 (volume.restrict (cylOpenSet Ω t)) :=
    MemLp.ae_eq hval_ae
      ((h1ValVec_memLp u).mono_measure (Measure.restrict_mono (cylOpenSet_mono_time Ω ht.2) le_rfl))
  have hdk_mem : ∀ k : Fin d, MemLp (ψDk k) 2 (volume.restrict (cylOpenSet Ω t)) := fun k =>
    MemLp.ae_eq (hpar_ae k)
      ((h1PartialVec_memLp u k.succ).mono_measure
        (Measure.restrict_mono (cylOpenSet_mono_time Ω ht.2) le_rfl))
  have hL1 : ∀ k : Fin d, Integrable (fun z =>
      ⟪(H k.succ z).toEuclideanLin (ψDk k z), ψVec z⟫_ℝ)
      (volume.restrict (cylOpenSet Ω t)) := fun k =>
    integrable_inner_bounded_matrix _ (hHm k) (hKH_sub k) (hdk_mem k) hψ_mem
  have hL2 : ∀ k : Fin d, Integrable (fun z =>
      ⟪(stMatrixDeriv k.succ (H k.succ) z).toEuclideanLin (ψVec z), ψVec z⟫_ℝ)
      (volume.restrict (cylOpenSet Ω t)) := fun k =>
    integrable_inner_bounded_matrix _ (hdm k) (hKd_sub k) hψ_mem hψ_mem
  have hL12 : ∀ k : Fin d, Integrable (fun z =>
      ⟪(H k.succ z).toEuclideanLin (ψDk k z), ψVec z⟫_ℝ +
        (1 / 2 : ℝ) * ⟪(stMatrixDeriv k.succ (H k.succ) z).toEuclideanLin (ψVec z),
          ψVec z⟫_ℝ) (volume.restrict (cylOpenSet Ω t)) := fun k =>
    (hL1 k).add ((hL2 k).const_mul _)
  have hLHS_int : IntegrableOn (fun z => ∑ k : Fin d,
      (⟪(H k.succ z).toEuclideanLin (ψDk k z), ψVec z⟫_ℝ +
        (1 / 2 : ℝ) * ⟪(stMatrixDeriv k.succ (H k.succ) z).toEuclideanLin (ψVec z),
          ψVec z⟫_ℝ)) (cylOpenSet Ω t) volume :=
    MeasureTheory.integrable_finsetSum Finset.univ fun k _ => hL12 k
  have hKB_sub : ∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin d) ∂latMeasure Ω t,
      ∀ v : EuclideanSpace ℝ (Fin N), ‖(bdryMatrix Ω H p.2 p.1).toEuclideanLin v‖ ≤ KB * ‖v‖ := by
    rw [← latMeasure_restrict_Ioo_eq hΩ ht.2]
    exact ae_restrict_of_ae hKB
  have hBm_sub : ∀ i j, AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      bdryMatrix Ω H p.2 p.1 i j) (latMeasure Ω t) := fun i j => by
    rw [← latMeasure_restrict_Ioo_eq hΩ ht.2]
    exact (aestronglyMeasurable_bdryMatrix hΩ hT hH i j).mono_measure Measure.restrict_le_self
  have hlat_mem_t : MemLp (h1LatTrace hΩ T u) 2 (latMeasure Ω t) := by
    rw [← latMeasure_restrict_Ioo_eq hΩ ht.2]
    exact (h1LatTrace_memLp hΩ T u).mono_measure Measure.restrict_le_self
  have hlat_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (ψVec (mkST p.2 p.1)),
        ψVec (mkST p.2 p.1)⟫_ℝ) (latMeasure Ω t) :=
    integrable_inner_bounded_matrix _ hBm_sub hKB_sub
      (MemLp.ae_eq hlat_ae hlat_mem_t) (MemLp.ae_eq hlat_ae hlat_mem_t)
  have hfub := setIntegral_cylOpenSet_fubini_time_space hLHS_int
  have hRHS_fub : ∫ τ in Ioo 0 t, ∫ x in Ω, ∑ k : Fin d,
        (⟪(H k.succ (mkST x τ)).toEuclideanLin (ψDk k (mkST x τ)), ψVec (mkST x τ)⟫_ℝ +
          (1 / 2 : ℝ) * ⟪(stMatrixDeriv k.succ (H k.succ) (mkST x τ)).toEuclideanLin
            (ψVec (mkST x τ)), ψVec (mkST x τ)⟫_ℝ) =
      (1 / 2 : ℝ) * ∫ p, ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (ψVec (mkST p.2 p.1)),
        ψVec (mkST p.2 p.1)⟫_ℝ ∂latMeasure Ω t := by
    rw [setIntegral_congr_fun measurableSet_Ioo hslice, integral_const_mul]
    congr 1
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) t)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (Metric.isBounded_Ioo (0 : ℝ) t).measure_lt_top⟩
    have : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure Ω) :=
      isFiniteMeasure_surfaceMeasure_allDim hΩ
    rw [latMeasure_def] at hlat_int ⊢
    exact (MeasureTheory.integral_prod _ hlat_int).symm
  rw [← hfub] at hRHS_fub
  have hLHS_sum : ∫ z in cylOpenSet Ω t, ∑ k : Fin d,
        (⟪(H k.succ z).toEuclideanLin (ψDk k z), ψVec z⟫_ℝ +
          (1 / 2 : ℝ) * ⟪(stMatrixDeriv k.succ (H k.succ) z).toEuclideanLin (ψVec z),
            ψVec z⟫_ℝ) =
      (∑ k : Fin d, ∫ z in cylOpenSet Ω t, ⟪(H k.succ z).toEuclideanLin (ψDk k z), ψVec z⟫_ℝ) +
        (1 / 2 : ℝ) * ∑ k : Fin d, ∫ z in cylOpenSet Ω t,
          ⟪(stMatrixDeriv k.succ (H k.succ) z).toEuclideanLin (ψVec z), ψVec z⟫_ℝ := by
    rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ => hL12 k]
    have hsplit : ∑ k : Fin d, ∫ z in cylOpenSet Ω t,
          (⟪(H k.succ z).toEuclideanLin (ψDk k z), ψVec z⟫_ℝ +
            (1 / 2 : ℝ) * ⟪(stMatrixDeriv k.succ (H k.succ) z).toEuclideanLin (ψVec z),
              ψVec z⟫_ℝ) =
        ∑ k : Fin d, ((∫ z in cylOpenSet Ω t, ⟪(H k.succ z).toEuclideanLin (ψDk k z), ψVec z⟫_ℝ) +
          (1 / 2 : ℝ) * ∫ z in cylOpenSet Ω t,
            ⟪(stMatrixDeriv k.succ (H k.succ) z).toEuclideanLin (ψVec z), ψVec z⟫_ℝ) :=
      Finset.sum_congr rfl fun k _ => by
        rw [integral_add (hL1 k) ((hL2 k).const_mul _), integral_const_mul]
    rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hLHS_sum] at hRHS_fub
  have hI1 : ∀ k : Fin d,
      ∫ z in cylOpenSet Ω t, ⟪(H k.succ z).toEuclideanLin (h1PartialVec u k.succ z),
        h1ValVec u z⟫_ℝ =
      ∫ z in cylOpenSet Ω t, ⟪(H k.succ z).toEuclideanLin (ψDk k z), ψVec z⟫_ℝ := fun k => by
    refine integral_congr_ae ?_
    filter_upwards [hpar_ae k, hval_ae] with z h1 h2
    rw [h1, h2]
  have hI2 : ∀ k : Fin d,
      ∫ z in cylOpenSet Ω t,
        ⟪(stMatrixDeriv k.succ (H k.succ) z).toEuclideanLin (h1ValVec u z), h1ValVec u z⟫_ℝ =
      ∫ z in cylOpenSet Ω t,
        ⟪(stMatrixDeriv k.succ (H k.succ) z).toEuclideanLin (ψVec z), ψVec z⟫_ℝ := fun k => by
    refine integral_congr_ae ?_
    filter_upwards [hval_ae] with z hz
    rw [hz]
  have hI3 : ∫ p, ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
        h1LatTrace hΩ T u p⟫_ℝ ∂latMeasure Ω t =
      ∫ p, ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (ψVec (mkST p.2 p.1)),
        ψVec (mkST p.2 p.1)⟫_ℝ ∂latMeasure Ω t := by
    refine integral_congr_ae ?_
    filter_upwards [hlat_ae] with p hp
    rw [hp]
  simp_rw [hI1, hI2, hI3]
  linarith

/-- Spatial integration by parts `(2.10)` on `Ω × (0, t)` for any `t ∈ (0, T]` and
`u ∈ H¹(Q; ℝ^N)`. -/
theorem space_ibp_h1Cyl {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ Ioc 0 T)
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k))
    (hSymm : ∀ k : Fin (d + 1), ∀ z ∈ closure (cylOpenSet Ω T), (H k z).IsSymm)
    (u : H1Cyl hΩ.isOpen T N) :
    ∑ k : Fin d, ∫ z in cylOpenSet Ω t,
        ⟪(H k.succ z).toEuclideanLin (h1PartialVec u k.succ z), h1ValVec u z⟫_ℝ =
      (1 / 2 : ℝ) *
        ((∫ p, ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
            h1LatTrace hΩ T u p⟫_ℝ ∂latMeasure Ω t) -
          ∑ k : Fin d, ∫ z in cylOpenSet Ω t,
            ⟪(stMatrixDeriv k.succ (H k.succ) z).toEuclideanLin (h1ValVec u z),
              h1ValVec u z⟫_ℝ) := by
  obtain ⟨ψ, hψ⟩ := exists_testFunction_seq_tendsto_h1Cyl hΩ T u
  let uₙ : ℕ → H1Cyl hΩ.isOpen T N := fun n => WithLp.toLp 2 fun i =>
    TauCeti.W1p.restrictL (le_top : cylOpen hΩ.isOpen T ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (ψ n i))
  have huₙ : ∀ i : Fin N, Tendsto (fun n => uₙ n i) atTop (𝓝 (u i)) := hψ
  have hval_sub_tend : Tendsto (fun n => ∫ z in cylOpenSet Ω t,
      ‖h1ValVec (uₙ n) z - h1ValVec u z‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_h1ValVec_L2 huₙ) (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
    have hint : IntegrableOn (fun z => ‖h1ValVec (uₙ n) z - h1ValVec u z‖ ^ 2)
        (cylOpenSet Ω T) volume := by
      rw [IntegrableOn]
      simpa using ((h1ValVec_memLp (uₙ n)).sub (h1ValVec_memLp u)).integrable_norm_pow two_ne_zero
    exact setIntegral_mono_set hint (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (cylOpenSet_mono_time Ω ht.2))
  have hpar_sub_tend : ∀ k : Fin d, Tendsto (fun n => ∫ z in cylOpenSet Ω t,
      ‖h1PartialVec (uₙ n) k.succ z - h1PartialVec u k.succ z‖ ^ 2) atTop (𝓝 0) := fun k => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_h1PartialVec_L2 k.succ huₙ) (fun n => integral_nonneg fun _ => sq_nonneg _)
      (fun n => ?_)
    have hint : IntegrableOn (fun z =>
        ‖h1PartialVec (uₙ n) k.succ z - h1PartialVec u k.succ z‖ ^ 2)
        (cylOpenSet Ω T) volume := by
      rw [IntegrableOn]
      simpa using ((h1PartialVec_memLp (uₙ n) k.succ).sub
        (h1PartialVec_memLp u k.succ)).integrable_norm_pow two_ne_zero
    exact setIntegral_mono_set hint (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (cylOpenSet_mono_time Ω ht.2))
  have hlat_sub_tend : Tendsto (fun n => ∫ p,
      ‖h1LatTrace hΩ T (uₙ n) p - h1LatTrace hΩ T u p‖ ^ 2 ∂latMeasure Ω t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_h1LatTrace_L2 hΩ T huₙ) (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
    have hint : Integrable (fun p => ‖h1LatTrace hΩ T (uₙ n) p - h1LatTrace hΩ T u p‖ ^ 2)
        (latMeasure Ω T) := by
      simpa using ((h1LatTrace_memLp hΩ T (uₙ n)).sub
        (h1LatTrace_memLp hΩ T u)).integrable_norm_pow two_ne_zero
    rw [← latMeasure_restrict_Ioo_eq hΩ ht.2]
    exact setIntegral_le_integral hint (Eventually.of_forall fun _ => sq_nonneg _)
  obtain ⟨KH, hKH_nn, hKH⟩ := exists_opNorm_bound_of_isC1Matrix_family hΩ hH
  obtain ⟨Kd, hKd_nn, hKd⟩ := exists_deriv_opNorm_bound_of_isC1Matrix_family hΩ hH
  obtain ⟨KB, hKB_nn, hKB⟩ := exists_opNorm_bound_of_bdryMatrix hΩ hT hH
  have hKH_sub : ∀ k : Fin d, ∀ᵐ z ∂volume.restrict (cylOpenSet Ω t),
      ∀ v : EuclideanSpace ℝ (Fin N), ‖(H k.succ z).toEuclideanLin v‖ ≤ KH * ‖v‖ := fun k => by
    filter_upwards [ae_restrict_mem (isOpen_cylOpenSet hΩ.isOpen t).measurableSet] with z hz v
    exact hKH k.succ z (subset_closure (cylOpenSet_mono_time Ω ht.2 hz)) v
  have hKd_sub : ∀ k : Fin d, ∀ᵐ z ∂volume.restrict (cylOpenSet Ω t),
      ∀ v : EuclideanSpace ℝ (Fin N),
        ‖(stMatrixDeriv k.succ (H k.succ) z).toEuclideanLin v‖ ≤ Kd * ‖v‖ := fun k => by
    filter_upwards [ae_restrict_mem (isOpen_cylOpenSet hΩ.isOpen t).measurableSet] with z hz v
    exact hKd k.succ k.succ z (subset_closure (cylOpenSet_mono_time Ω ht.2 hz)) v
  have hHm : ∀ k : Fin d, ∀ i j, AEStronglyMeasurable (fun z => H k.succ z i j)
      (volume.restrict (cylOpenSet Ω t)) := fun k i j =>
    (aestronglyMeasurable_isC1Matrix_cylOpenSet hΩ (hH k.succ) i j).mono_measure
      (Measure.restrict_mono (cylOpenSet_mono_time Ω ht.2) le_rfl)
  have hdm : ∀ k : Fin d, ∀ i j,
      AEStronglyMeasurable (fun z => stMatrixDeriv k.succ (H k.succ) z i j)
        (volume.restrict (cylOpenSet Ω t)) := fun k i j =>
    (aestronglyMeasurable_deriv_isC1Matrix_cylOpenSet hΩ (hH k.succ) k.succ i j).mono_measure
      (Measure.restrict_mono (cylOpenSet_mono_time Ω ht.2) le_rfl)
  have hval_sub_mem : ∀ v : H1Cyl hΩ.isOpen T N,
      MemLp (h1ValVec v) 2 (volume.restrict (cylOpenSet Ω t)) := fun v =>
    (h1ValVec_memLp v).mono_measure (Measure.restrict_mono (cylOpenSet_mono_time Ω ht.2) le_rfl)
  have hpar_sub_mem : ∀ (k : Fin d) (v : H1Cyl hΩ.isOpen T N),
      MemLp (h1PartialVec v k.succ) 2 (volume.restrict (cylOpenSet Ω t)) := fun k v =>
    (h1PartialVec_memLp v k.succ).mono_measure
      (Measure.restrict_mono (cylOpenSet_mono_time Ω ht.2) le_rfl)
  have hKB_sub : ∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin d) ∂latMeasure Ω t,
      ∀ v : EuclideanSpace ℝ (Fin N), ‖(bdryMatrix Ω H p.2 p.1).toEuclideanLin v‖ ≤ KB * ‖v‖ := by
    rw [← latMeasure_restrict_Ioo_eq hΩ ht.2]
    exact ae_restrict_of_ae hKB
  have hBm_sub : ∀ i j, AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      bdryMatrix Ω H p.2 p.1 i j) (latMeasure Ω t) := fun i j => by
    rw [← latMeasure_restrict_Ioo_eq hΩ ht.2]
    exact (aestronglyMeasurable_bdryMatrix hΩ hT hH i j).mono_measure Measure.restrict_le_self
  have hlat_sub_mem : ∀ v : H1Cyl hΩ.isOpen T N,
      MemLp (h1LatTrace hΩ T v) 2 (latMeasure Ω t) := fun v => by
    rw [← latMeasure_restrict_Ioo_eq hΩ ht.2]
    exact (h1LatTrace_memLp hΩ T v).mono_measure Measure.restrict_le_self
  have hT_lhs : Tendsto (fun n => ∑ k : Fin d, ∫ z in cylOpenSet Ω t,
        ⟪(H k.succ z).toEuclideanLin (h1PartialVec (uₙ n) k.succ z), h1ValVec (uₙ n) z⟫_ℝ) atTop
      (𝓝 (∑ k : Fin d, ∫ z in cylOpenSet Ω t,
        ⟪(H k.succ z).toEuclideanLin (h1PartialVec u k.succ z), h1ValVec u z⟫_ℝ)) :=
    tendsto_finsetSum Finset.univ fun k _ =>
      tendsto_integral_inner_matrix (volume.restrict (cylOpenSet Ω t)) KH hKH_nn (hKH_sub k)
        (fun n => hpar_sub_mem k (uₙ n)) (fun n => hval_sub_mem (uₙ n))
        (hpar_sub_mem k u) (hval_sub_mem u) (hHm k) (hpar_sub_tend k) hval_sub_tend
  have hT_bdry : Tendsto (fun n => ∫ p,
        ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T (uₙ n) p),
          h1LatTrace hΩ T (uₙ n) p⟫_ℝ ∂latMeasure Ω t) atTop
      (𝓝 (∫ p, ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
        h1LatTrace hΩ T u p⟫_ℝ ∂latMeasure Ω t)) :=
    tendsto_integral_inner_matrix (latMeasure Ω t) KB hKB_nn hKB_sub
      (fun n => hlat_sub_mem (uₙ n)) (fun n => hlat_sub_mem (uₙ n))
      (hlat_sub_mem u) (hlat_sub_mem u) hBm_sub hlat_sub_tend hlat_sub_tend
  have hT_div : Tendsto (fun n => ∑ k : Fin d, ∫ z in cylOpenSet Ω t,
        ⟪(stMatrixDeriv k.succ (H k.succ) z).toEuclideanLin (h1ValVec (uₙ n) z),
          h1ValVec (uₙ n) z⟫_ℝ) atTop
      (𝓝 (∑ k : Fin d, ∫ z in cylOpenSet Ω t,
        ⟪(stMatrixDeriv k.succ (H k.succ) z).toEuclideanLin (h1ValVec u z),
          h1ValVec u z⟫_ℝ)) :=
    tendsto_finsetSum Finset.univ fun k _ =>
      tendsto_integral_inner_matrix (volume.restrict (cylOpenSet Ω t)) Kd hKd_nn (hKd_sub k)
        (fun n => hval_sub_mem (uₙ n)) (fun n => hval_sub_mem (uₙ n))
        (hval_sub_mem u) (hval_sub_mem u) (hdm k) hval_sub_tend hval_sub_tend
  have hT_rhs := (hT_bdry.sub hT_div).const_mul (1 / 2 : ℝ)
  have hEq : (fun n => ∑ k : Fin d, ∫ z in cylOpenSet Ω t,
        ⟪(H k.succ z).toEuclideanLin (h1PartialVec (uₙ n) k.succ z), h1ValVec (uₙ n) z⟫_ℝ) =
      fun n => (1 / 2 : ℝ) *
        ((∫ p, ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T (uₙ n) p),
            h1LatTrace hΩ T (uₙ n) p⟫_ℝ ∂latMeasure Ω t) -
          ∑ k : Fin d, ∫ z in cylOpenSet Ω t,
            ⟪(stMatrixDeriv k.succ (H k.succ) z).toEuclideanLin (h1ValVec (uₙ n) z),
              h1ValVec (uₙ n) z⟫_ℝ) := by
    funext n
    exact space_ibp_testFunction hΩ hT ht hH hSymm (ψ n)
  rw [hEq] at hT_lhs
  exact tendsto_nhds_unique hT_lhs hT_rhs

end SpaceIBP

end Papers.arxiv_2110_12465
