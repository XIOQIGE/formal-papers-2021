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

public import Papers.arxiv_2110_12465.MatrixBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pointwise Product Rule `(2.1)` and Time Integration by Parts `(2.11)`

Establishes:
* `pointwise_symm_mul_deriv_identity`: pointwise identity `(2.1)` for symmetric `C¹` matrices;
* `time_ibp_h1Cyl`: time integration by parts `(2.11)` on `Ω × (0, t)` for all `t ∈ (0, T]` and
  `u ∈ H¹(Q; ℝ^N)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_12465

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Topology

section PointwiseIdentity

/-- Pointwise symmetry/product rule `(2.1)`:
`(R(z) ∂_k w · w) = 1/2 ∂_k (Rw · w) - 1/2 ((∂_k R) w · w)` for `k = 0..d`. -/
theorem pointwise_symm_mul_deriv_identity {d N : ℕ} {z : SpaceTime d}
    {R : SpaceTime d → Matrix (Fin N) (Fin N) ℝ} (hSymm : (R z).IsSymm)
    (hR : ∀ i j : Fin N, DifferentiableAt ℝ (fun y => R y i j) z)
    {w : SpaceTime d → EuclideanSpace ℝ (Fin N)} (hw : DifferentiableAt ℝ w z)
    (k : Fin (d + 1)) :
    ⟪(R z).toEuclideanLin (stDeriv k w z), w z⟫_ℝ =
      (1 / 2 : ℝ) * stDeriv k (fun y => ⟪(R y).toEuclideanLin (w y), w y⟫_ℝ) z -
        (1 / 2 : ℝ) * ⟪(stMatrixDeriv k R z).toEuclideanLin (w z), w z⟫_ℝ := by
  have hwd : ∀ i : Fin N, DifferentiableAt ℝ (fun y => w y i) z := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).differentiableAt.comp z hw
  have hw_st : ∀ i : Fin N, stDeriv k (fun y => w y i) z = (stDeriv k w z) i := fun i => by
    rw [stDeriv_def, stDeriv_def]
    have hc : fderiv ℝ (fun y => w y i) z =
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).comp (fderiv ℝ w z) :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.comp z
        hw.hasFDerivAt).fderiv
    rw [hc]
    rfl
  have hterm : ∀ i j : Fin N, HasFDerivAt (fun y => R y i j * w y j * w y i)
      ((w z j * w z i) • fderiv ℝ (fun y => R y i j) z +
        (R z i j * w z i) • fderiv ℝ (fun y => w y j) z +
        (R z i j * w z j) • fderiv ℝ (fun y => w y i) z) z := fun i j => by
    have h1 : HasFDerivAt (fun y => R y i j * w y j)
        (R z i j • fderiv ℝ (fun y => w y j) z + w z j • fderiv ℝ (fun y => R y i j) z) z :=
      (hR i j).hasFDerivAt.mul (hwd j).hasFDerivAt
    have h2 := h1.mul (hwd i).hasFDerivAt
    convert h2 using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hsum : HasFDerivAt (fun y => ⟪(R y).toEuclideanLin (w y), w y⟫_ℝ)
      (∑ i : Fin N, ∑ j : Fin N,
        ((w z j * w z i) • fderiv ℝ (fun y => R y i j) z +
          (R z i j * w z i) • fderiv ℝ (fun y => w y j) z +
          (R z i j * w z j) • fderiv ℝ (fun y => w y i) z)) z := by
    have heq : (fun y => ⟪(R y).toEuclideanLin (w y), w y⟫_ℝ) =
        fun y => ∑ i : Fin N, ∑ j : Fin N, R y i j * w y j * w y i := by
      funext y
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [heq]
    exact HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => hterm i j
  have hst : stDeriv k (fun y => ⟪(R y).toEuclideanLin (w y), w y⟫_ℝ) z =
      ⟪(stMatrixDeriv k R z).toEuclideanLin (w z), w z⟫_ℝ +
        2 * ⟪(R z).toEuclideanLin (stDeriv k w z), w z⟫_ℝ := by
    rw [stDeriv_def, hsum.fderiv]
    simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, ← stDeriv_def,
      hw_st, Finset.sum_add_distrib]
    have hA : ∑ i : Fin N, ∑ j : Fin N, w z j * w z i * stDeriv k (fun y => R y i j) z =
        ⟪(stMatrixDeriv k R z).toEuclideanLin (w z), w z⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply,
        stMatrixDeriv_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hB : ∑ i : Fin N, ∑ j : Fin N, R z i j * w z i * (stDeriv k w z) j =
        ⟪(R z).toEuclideanLin (stDeriv k w z), w z⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hC : ∑ i : Fin N, ∑ j : Fin N, R z i j * w z j * (stDeriv k w z) i =
        ⟪w z, (R z).toEuclideanLin (stDeriv k w z)⟫_ℝ := by
      rw [Finset.sum_comm]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have hji : R z i j = R z j i := by
        simpa using congrArg (fun A : Matrix (Fin N) (Fin N) ℝ => A j i) hSymm.eq
      rw [hji]
      ring
    rw [hA, hB, hC, real_inner_comm (w z) ((R z).toEuclideanLin (stDeriv k w z))]
    ring
  rw [hst]
  ring

end PointwiseIdentity

section TimeIBP

private theorem continuous_mkST_time_ibp {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun τ : ℝ => mkST x τ) := by
  have h : (fun τ : ℝ => mkST x τ) =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm ∘
        fun τ => (x, τ) := by
    funext τ; rw [mkST_def]; rfl
  rw [h]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm.continuous.comp
    (continuous_const.prodMk continuous_id)

private theorem time_ibp_testFunction {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ Ioc 0 T)
    {R : SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hR : IsC1MatrixOnClosure (cylOpenSet Ω T) R)
    (hSymm : ∀ z ∈ closure (cylOpenSet Ω T), (R z).IsSymm)
    (ψ : Fin N → 𝓓((⊤ : Opens (SpaceTime d)), ℝ)) :
    let u : H1Cyl hΩ.isOpen T N := WithLp.toLp 2 fun i =>
      TauCeti.W1p.restrictL (le_top : cylOpen hΩ.isOpen T ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (ψ i))
    ∫ z in cylOpenSet Ω t, ⟪(R z).toEuclideanLin (h1PartialVec u 0 z), h1ValVec u z⟫_ℝ =
      (1 / 2 : ℝ) *
        ((∫ x in Ω, ⟪(R (mkST x t)).toEuclideanLin (h1TimeTrace hΩ T t u x),
            h1TimeTrace hΩ T t u x⟫_ℝ) -
          (∫ x in Ω, ⟪(R (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 u x),
            h1TimeTrace hΩ T 0 u x⟫_ℝ) -
          (∫ z in cylOpenSet Ω t,
            ⟪(stMatrixDeriv 0 R z).toEuclideanLin (h1ValVec u z), h1ValVec u z⟫_ℝ)) := by
  intro u
  let ψVec : SpaceTime d → EuclideanSpace ℝ (Fin N) := fun z =>
    WithLp.toLp 2 fun i => (ψ i : SpaceTime d → ℝ) z
  let ψDt : SpaceTime d → EuclideanSpace ℝ (Fin N) := fun z =>
    WithLp.toLp 2 fun i => stDeriv 0 (ψ i : SpaceTime d → ℝ) z
  have hval_ae : h1ValVec u =ᵐ[volume.restrict (cylOpenSet Ω t)] ψVec :=
    ae_restrict_of_ae_restrict_of_subset (cylOpenSet_mono_time Ω ht.2)
      (h1ValVec_ofTestFunction_ae hΩ.isOpen T ψ)
  have hpar_ae : h1PartialVec u 0 =ᵐ[volume.restrict (cylOpenSet Ω t)] ψDt :=
    ae_restrict_of_ae_restrict_of_subset (cylOpenSet_mono_time Ω ht.2)
      (h1PartialVec_ofTestFunction_ae hΩ.isOpen T ψ 0)
  have htr_t : h1TimeTrace hΩ T t u =ᵐ[volume.restrict Ω] fun x => ψVec (mkST x t) :=
    h1TimeTrace_ofTestFunction_ae hΩ hT ⟨ht.1.le, ht.2⟩ ψ
  have htr_0 : h1TimeTrace hΩ T 0 u =ᵐ[volume.restrict Ω] fun x => ψVec (mkST x 0) :=
    h1TimeTrace_ofTestFunction_ae hΩ hT ⟨le_rfl, hT.le⟩ ψ
  choose W_R hWR_open hWR_sub hWR_cd using fun p : Fin N × Fin N =>
    (isC1OnClosure_iff (cylOpenSet Ω T) (fun w => R w p.1 p.2)).mp
      ((isC1MatrixOnClosure_def _ _).mp hR p.1 p.2)
  let W : Set (SpaceTime d) := ⋂ p : Fin N × Fin N, W_R p
  have hW_open : IsOpen W := isOpen_iInter_of_finite fun p => hWR_open p
  have hW_sub : closure (cylOpenSet Ω T) ⊆ W :=
    subset_iInter fun p => hWR_sub p
  have hR_cd : ∀ i j : Fin N, ContDiffOn ℝ 1 (fun w => R w i j) W := fun i j =>
    (hWR_cd (i, j)).mono (iInter_subset W_R (i, j))
  have hψ_cd : ContDiff ℝ ∞ ψVec := by
    have hfun : ψVec = fun z => ∑ i : Fin N,
        ((ψ i : SpaceTime d → ℝ) z) • EuclideanSpace.single i (1 : ℝ) := by
      funext z
      ext j
      simp [ψVec, Finset.sum_apply, Pi.single_apply]
    rw [hfun]
    exact ContDiff.sum fun i _ => (ψ i).contDiff.smul contDiff_const
  have hψ_der : ∀ z : SpaceTime d, stDeriv 0 ψVec z = ψDt z := fun z => by
    ext i
    rw [stDeriv_def]
    have hc := congrArg (fun f : SpaceTime d →L[ℝ] ℝ => f (stDir 0))
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.comp z
        ((hψ_cd.differentiable (by simp) z).hasFDerivAt)).fderiv)
    have hc' : fderiv ℝ (ψ i : SpaceTime d → ℝ) z (stDir 0) = (fderiv ℝ ψVec z (stDir 0)) i := hc
    rw [← hc']
    dsimp only [ψDt]
    rw [stDeriv_def]
  have hf_slice : ∀ x ∈ Ω, ∫ τ in Ioo 0 t,
      (⟪(R (mkST x τ)).toEuclideanLin (ψDt (mkST x τ)), ψVec (mkST x τ)⟫_ℝ +
        (1 / 2 : ℝ) * ⟪(stMatrixDeriv 0 R (mkST x τ)).toEuclideanLin (ψVec (mkST x τ)),
          ψVec (mkST x τ)⟫_ℝ) =
      (1 / 2 : ℝ) * (⟪(R (mkST x t)).toEuclideanLin (ψVec (mkST x t)), ψVec (mkST x t)⟫_ℝ -
        ⟪(R (mkST x 0)).toEuclideanLin (ψVec (mkST x 0)), ψVec (mkST x 0)⟫_ℝ) := by
    intro x hx
    let f : ℝ → ℝ := fun τ =>
      (1 / 2 : ℝ) * ⟪(R (mkST x τ)).toEuclideanLin (ψVec (mkST x τ)), ψVec (mkST x τ)⟫_ℝ
    let g : ℝ → ℝ := fun τ =>
      ⟪(R (mkST x τ)).toEuclideanLin (ψDt (mkST x τ)), ψVec (mkST x τ)⟫_ℝ +
        (1 / 2 : ℝ) * ⟪(stMatrixDeriv 0 R (mkST x τ)).toEuclideanLin (ψVec (mkST x τ)),
          ψVec (mkST x τ)⟫_ℝ
    have hmk_deriv : ∀ τ : ℝ, HasDerivAt (fun r : ℝ => mkST x r) (stDir 0) τ := fun τ => by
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
    have hf_hasDeriv : ∀ τ ∈ Icc 0 t, HasDerivAt f (g τ) τ := fun τ hτ => by
      have hz_cl : mkST x τ ∈ closure (cylOpenSet Ω T) :=
        mkST_mem_closure_cylOpenSet hT (subset_closure hx) ⟨hτ.1, hτ.2.trans ht.2⟩
      have hz_W : mkST x τ ∈ W := hW_sub hz_cl
      have hdiffR : ∀ i j : Fin N, DifferentiableAt ℝ (fun y => R y i j) (mkST x τ) :=
        fun i j => ((hR_cd i j).differentiableOn one_ne_zero (mkST x τ) hz_W).differentiableAt
          (hW_open.mem_nhds hz_W)
      have hdiffψ : DifferentiableAt ℝ ψVec (mkST x τ) :=
        hψ_cd.differentiable (by simp) (mkST x τ)
      have hprod_diff : DifferentiableAt ℝ
          (fun y => ⟪(R y).toEuclideanLin (ψVec y), ψVec y⟫_ℝ) (mkST x τ) := by
        have heq : (fun y => ⟪(R y).toEuclideanLin (ψVec y), ψVec y⟫_ℝ) =
            fun y => ∑ i : Fin N, ∑ j : Fin N, R y i j * ψVec y j * ψVec y i := by
          funext y
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [heq]
        refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
        exact ((hdiffR i j).mul
          ((EuclideanSpace.proj j : _ →L[ℝ] ℝ).differentiableAt.comp _ hdiffψ)).mul
          ((EuclideanSpace.proj i : _ →L[ℝ] ℝ).differentiableAt.comp _ hdiffψ)
      have hcomp := (hprod_diff.hasFDerivAt.const_mul (1 / 2 : ℝ)).comp_hasDerivAt τ (hmk_deriv τ)
      have hpt := pointwise_symm_mul_deriv_identity (hSymm _ hz_cl) hdiffR hdiffψ 0
      rw [hψ_der] at hpt
      refine hcomp.congr_deriv ?_
      simp only [smul_apply, smul_eq_mul, ← stDeriv_def]
      dsimp only [g]
      linarith
    have hg_cont : ContinuousOn g (Icc 0 t) := by
      have hmk_cont : Continuous (fun τ : ℝ => mkST x τ) := continuous_mkST_time_ibp x
      have hsub_cl : MapsTo (fun τ : ℝ => mkST x τ) (Icc 0 t) (closure (cylOpenSet Ω T)) :=
        fun τ hτ => mkST_mem_closure_cylOpenSet hT (subset_closure hx) ⟨hτ.1, hτ.2.trans ht.2⟩
      have hR_cont : ∀ i j : Fin N, ContinuousOn (fun τ => R (mkST x τ) i j) (Icc 0 t) :=
        fun i j => ((hR_cd i j).continuousOn.mono hW_sub).comp hmk_cont.continuousOn hsub_cl
      have hdR_cont : ∀ i j : Fin N,
          ContinuousOn (fun τ => stMatrixDeriv 0 R (mkST x τ) i j) (Icc 0 t) := fun i j => by
        have hfd : ContinuousOn (fderiv ℝ (fun w => R w i j)) W :=
          (hR_cd i j).continuousOn_fderiv_of_isOpen hW_open le_rfl
        have h1 : ContinuousOn (fun w => stMatrixDeriv 0 R w i j) W :=
          ((hfd.clm_apply continuousOn_const).congr fun w _ => by
            rw [stMatrixDeriv_apply, stDeriv_def])
        exact h1.comp hmk_cont.continuousOn (hsub_cl.mono_right hW_sub)
      have hψ_cont : ∀ i : Fin N, ContinuousOn (fun τ => ψVec (mkST x τ) i) (Icc 0 t) :=
        fun i => ((ψ i).contDiff.continuous.comp hmk_cont).continuousOn
      have hdt_cont : ∀ i : Fin N, ContinuousOn (fun τ => ψDt (mkST x τ) i) (Icc 0 t) :=
        fun i => by
          have hfun : (fun w => stDeriv 0 (ψ i : SpaceTime d → ℝ) w) =
              fun w => fderiv ℝ (ψ i : SpaceTime d → ℝ) w (stDir 0) :=
            funext fun _ => stDeriv_def _ _ _
          have h1 : Continuous (fun w => stDeriv 0 (ψ i : SpaceTime d → ℝ) w) := by
            rw [hfun]
            exact ((ψ i).contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
          exact (h1.comp hmk_cont).continuousOn
      have hg_eq : ∀ τ, g τ = (∑ i : Fin N, ∑ j : Fin N,
          R (mkST x τ) i j * ψDt (mkST x τ) j * ψVec (mkST x τ) i) +
          (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
            stMatrixDeriv 0 R (mkST x τ) i j * ψVec (mkST x τ) j * ψVec (mkST x τ) i := by
        intro τ
        have h1 : ⟪(R (mkST x τ)).toEuclideanLin (ψDt (mkST x τ)), ψVec (mkST x τ)⟫_ℝ =
            ∑ i : Fin N, ∑ j : Fin N,
              R (mkST x τ) i j * ψDt (mkST x τ) j * ψVec (mkST x τ) i := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have h2 : ⟪(stMatrixDeriv 0 R (mkST x τ)).toEuclideanLin (ψVec (mkST x τ)),
              ψVec (mkST x τ)⟫_ℝ =
            ∑ i : Fin N, ∑ j : Fin N,
              stMatrixDeriv 0 R (mkST x τ) i j * ψVec (mkST x τ) j * ψVec (mkST x τ) i := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        dsimp only [g]
        rw [h1, h2]
      have hg_eq' : g = fun τ =>
          (∑ i : Fin N, ∑ j : Fin N,
            R (mkST x τ) i j * ψDt (mkST x τ) j * ψVec (mkST x τ) i) +
          (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
            stMatrixDeriv 0 R (mkST x τ) i j * ψVec (mkST x τ) j * ψVec (mkST x τ) i :=
        funext hg_eq
      rw [hg_eq']
      refine (continuousOn_finsetSum Finset.univ fun i _ =>
          continuousOn_finsetSum Finset.univ fun j _ =>
            ((hR_cont i j).mul (hdt_cont j)).mul (hψ_cont i)).add
        (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ =>
          continuousOn_finsetSum Finset.univ fun j _ =>
            ((hdR_cont i j).mul (hψ_cont j)).mul (hψ_cont i)))
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ => hf_hasDeriv τ (by rwa [uIcc_of_le ht.1.le] at hτ))
      (hg_cont.intervalIntegrable_of_Icc ht.1.le)
    rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo] at hint
    dsimp only [f, g] at hint
    linarith
  have hmem_ψ : MemLp ψVec 2 (volume.restrict (cylOpenSet Ω t)) :=
    MemLp.ae_eq hval_ae
      ((h1ValVec_memLp u).mono_measure (Measure.restrict_mono (cylOpenSet_mono_time Ω ht.2) le_rfl))
  have hmem_dt : MemLp ψDt 2 (volume.restrict (cylOpenSet Ω t)) :=
    MemLp.ae_eq hpar_ae
      ((h1PartialVec_memLp u 0).mono_measure
        (Measure.restrict_mono (cylOpenSet_mono_time Ω ht.2) le_rfl))
  obtain ⟨KR, _, hKR⟩ := exists_opNorm_bound_of_isC1Matrix hΩ hR
  obtain ⟨Kd, _, hKd⟩ := exists_deriv_opNorm_bound_of_isC1Matrix hΩ hR
  have hKR_sub : ∀ᵐ z ∂volume.restrict (cylOpenSet Ω t),
      ∀ v : EuclideanSpace ℝ (Fin N), ‖(R z).toEuclideanLin v‖ ≤ KR * ‖v‖ := by
    filter_upwards [ae_restrict_mem (isOpen_cylOpenSet hΩ.isOpen t).measurableSet] with z hz v
    exact hKR z (subset_closure (cylOpenSet_mono_time Ω ht.2 hz)) v
  have hKd_sub : ∀ᵐ z ∂volume.restrict (cylOpenSet Ω t),
      ∀ v : EuclideanSpace ℝ (Fin N), ‖(stMatrixDeriv 0 R z).toEuclideanLin v‖ ≤ Kd * ‖v‖ := by
    filter_upwards [ae_restrict_mem (isOpen_cylOpenSet hΩ.isOpen t).measurableSet] with z hz v
    exact hKd 0 z (subset_closure (cylOpenSet_mono_time Ω ht.2 hz)) v
  have hRm : ∀ i j, AEStronglyMeasurable (fun z => R z i j)
      (volume.restrict (cylOpenSet Ω t)) := fun i j =>
    (aestronglyMeasurable_isC1Matrix_cylOpenSet hΩ hR i j).mono_measure
      (Measure.restrict_mono (cylOpenSet_mono_time Ω ht.2) le_rfl)
  have hdm : ∀ i j, AEStronglyMeasurable (fun z => stMatrixDeriv 0 R z i j)
      (volume.restrict (cylOpenSet Ω t)) := fun i j =>
    (aestronglyMeasurable_deriv_isC1Matrix_cylOpenSet hΩ hR 0 i j).mono_measure
      (Measure.restrict_mono (cylOpenSet_mono_time Ω ht.2) le_rfl)
  have hL1 := integrable_inner_bounded_matrix (volume.restrict (cylOpenSet Ω t))
    hRm hKR_sub hmem_dt hmem_ψ
  have hL2 := integrable_inner_bounded_matrix (volume.restrict (cylOpenSet Ω t))
    hdm hKd_sub hmem_ψ hmem_ψ
  have hL12 : Integrable (fun z =>
      ⟪(R z).toEuclideanLin (ψDt z), ψVec z⟫_ℝ +
        (1 / 2 : ℝ) * ⟪(stMatrixDeriv 0 R z).toEuclideanLin (ψVec z), ψVec z⟫_ℝ)
      (volume.restrict (cylOpenSet Ω t)) :=
    hL1.add (hL2.const_mul (1 / 2 : ℝ))
  have hfub := setIntegral_cylOpenSet_fubini_space_time hL12
  have hRHS_congr : ∫ x in Ω, ∫ τ in Ioo 0 t,
        (⟪(R (mkST x τ)).toEuclideanLin (ψDt (mkST x τ)), ψVec (mkST x τ)⟫_ℝ +
          (1 / 2 : ℝ) * ⟪(stMatrixDeriv 0 R (mkST x τ)).toEuclideanLin (ψVec (mkST x τ)),
            ψVec (mkST x τ)⟫_ℝ) =
      (1 / 2 : ℝ) *
        ((∫ x in Ω, ⟪(R (mkST x t)).toEuclideanLin (ψVec (mkST x t)), ψVec (mkST x t)⟫_ℝ) -
          (∫ x in Ω, ⟪(R (mkST x 0)).toEuclideanLin (ψVec (mkST x 0)), ψVec (mkST x 0)⟫_ℝ)) := by
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hf_slice]
    have hint_t : Integrable (fun x =>
        ⟪(R (mkST x t)).toEuclideanLin (ψVec (mkST x t)), ψVec (mkST x t)⟫_ℝ)
        (volume.restrict Ω) := by
      refine integrable_inner_bounded_matrix (volume.restrict Ω) (K := KR)
        (fun i j => aestronglyMeasurable_isC1Matrix_timeSlice hΩ hT ⟨ht.1.le, ht.2⟩ hR i j)
        ?_ (MemLp.ae_eq htr_t (h1TimeTrace_memLp hΩ T t u))
        (MemLp.ae_eq htr_t (h1TimeTrace_memLp hΩ T t u))
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx v
      exact hKR _ (mkST_mem_closure_cylOpenSet hT (subset_closure hx) ⟨ht.1.le, ht.2⟩) v
    have hint_0 : Integrable (fun x =>
        ⟪(R (mkST x 0)).toEuclideanLin (ψVec (mkST x 0)), ψVec (mkST x 0)⟫_ℝ)
        (volume.restrict Ω) := by
      refine integrable_inner_bounded_matrix (volume.restrict Ω) (K := KR)
        (fun i j => aestronglyMeasurable_isC1Matrix_timeSlice hΩ hT ⟨le_rfl, hT.le⟩ hR i j)
        ?_ (MemLp.ae_eq htr_0 (h1TimeTrace_memLp hΩ T 0 u))
        (MemLp.ae_eq htr_0 (h1TimeTrace_memLp hΩ T 0 u))
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx v
      exact hKR _ (mkST_mem_closure_cylOpenSet hT (subset_closure hx) ⟨le_rfl, hT.le⟩) v
    rw [integral_const_mul, integral_sub hint_t hint_0]
  rw [← hfub, integral_add hL1 (hL2.const_mul (1 / 2 : ℝ)), integral_const_mul] at hRHS_congr
  have hI1 : ∫ z in cylOpenSet Ω t, ⟪(R z).toEuclideanLin (h1PartialVec u 0 z), h1ValVec u z⟫_ℝ =
      ∫ z in cylOpenSet Ω t, ⟪(R z).toEuclideanLin (ψDt z), ψVec z⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [hpar_ae, hval_ae] with z h1 h2
    rw [h1, h2]
  have hI2 : ∫ z in cylOpenSet Ω t,
        ⟪(stMatrixDeriv 0 R z).toEuclideanLin (h1ValVec u z), h1ValVec u z⟫_ℝ =
      ∫ z in cylOpenSet Ω t, ⟪(stMatrixDeriv 0 R z).toEuclideanLin (ψVec z), ψVec z⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [hval_ae] with z hz
    rw [hz]
  have hI3 : ∫ x in Ω, ⟪(R (mkST x t)).toEuclideanLin (h1TimeTrace hΩ T t u x),
        h1TimeTrace hΩ T t u x⟫_ℝ =
      ∫ x in Ω, ⟪(R (mkST x t)).toEuclideanLin (ψVec (mkST x t)), ψVec (mkST x t)⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [htr_t] with x hx
    rw [hx]
  have hI4 : ∫ x in Ω, ⟪(R (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 u x),
        h1TimeTrace hΩ T 0 u x⟫_ℝ =
      ∫ x in Ω, ⟪(R (mkST x 0)).toEuclideanLin (ψVec (mkST x 0)), ψVec (mkST x 0)⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [htr_0] with x hx
    rw [hx]
  rw [hI1, hI2, hI3, hI4]
  linarith

/-- Time integration by parts `(2.11)` on `Ω × (0, t)` for any `t ∈ (0, T]` and `u ∈ H¹(Q; ℝ^N)`.
-/
theorem time_ibp_h1Cyl {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ Ioc 0 T)
    {R : SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hR : IsC1MatrixOnClosure (cylOpenSet Ω T) R)
    (hSymm : ∀ z ∈ closure (cylOpenSet Ω T), (R z).IsSymm)
    (u : H1Cyl hΩ.isOpen T N) :
    ∫ z in cylOpenSet Ω t, ⟪(R z).toEuclideanLin (h1PartialVec u 0 z), h1ValVec u z⟫_ℝ =
      (1 / 2 : ℝ) *
        ((∫ x in Ω, ⟪(R (mkST x t)).toEuclideanLin (h1TimeTrace hΩ T t u x),
            h1TimeTrace hΩ T t u x⟫_ℝ) -
          (∫ x in Ω, ⟪(R (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 u x),
            h1TimeTrace hΩ T 0 u x⟫_ℝ) -
          (∫ z in cylOpenSet Ω t,
            ⟪(stMatrixDeriv 0 R z).toEuclideanLin (h1ValVec u z), h1ValVec u z⟫_ℝ)) := by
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
  have hpar_sub_tend : Tendsto (fun n => ∫ z in cylOpenSet Ω t,
      ‖h1PartialVec (uₙ n) 0 z - h1PartialVec u 0 z‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_h1PartialVec_L2 0 huₙ) (fun n => integral_nonneg fun _ => sq_nonneg _)
      (fun n => ?_)
    have hint : IntegrableOn (fun z => ‖h1PartialVec (uₙ n) 0 z - h1PartialVec u 0 z‖ ^ 2)
        (cylOpenSet Ω T) volume := by
      rw [IntegrableOn]
      simpa using ((h1PartialVec_memLp (uₙ n) 0).sub
        (h1PartialVec_memLp u 0)).integrable_norm_pow two_ne_zero
    exact setIntegral_mono_set hint (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (cylOpenSet_mono_time Ω ht.2))
  obtain ⟨KR, hKR_nn, hKR⟩ := exists_opNorm_bound_of_isC1Matrix hΩ hR
  obtain ⟨Kd, hKd_nn, hKd⟩ := exists_deriv_opNorm_bound_of_isC1Matrix hΩ hR
  have hKR_sub : ∀ᵐ z ∂volume.restrict (cylOpenSet Ω t),
      ∀ v : EuclideanSpace ℝ (Fin N), ‖(R z).toEuclideanLin v‖ ≤ KR * ‖v‖ := by
    filter_upwards [ae_restrict_mem (isOpen_cylOpenSet hΩ.isOpen t).measurableSet] with z hz v
    exact hKR z (subset_closure (cylOpenSet_mono_time Ω ht.2 hz)) v
  have hKd_sub : ∀ᵐ z ∂volume.restrict (cylOpenSet Ω t),
      ∀ v : EuclideanSpace ℝ (Fin N), ‖(stMatrixDeriv 0 R z).toEuclideanLin v‖ ≤ Kd * ‖v‖ := by
    filter_upwards [ae_restrict_mem (isOpen_cylOpenSet hΩ.isOpen t).measurableSet] with z hz v
    exact hKd 0 z (subset_closure (cylOpenSet_mono_time Ω ht.2 hz)) v
  have hRm_t : ∀ i j, AEStronglyMeasurable (fun z => R z i j)
      (volume.restrict (cylOpenSet Ω t)) := fun i j =>
    (aestronglyMeasurable_isC1Matrix_cylOpenSet hΩ hR i j).mono_measure
      (Measure.restrict_mono (cylOpenSet_mono_time Ω ht.2) le_rfl)
  have hdm_t : ∀ i j, AEStronglyMeasurable (fun z => stMatrixDeriv 0 R z i j)
      (volume.restrict (cylOpenSet Ω t)) := fun i j =>
    (aestronglyMeasurable_deriv_isC1Matrix_cylOpenSet hΩ hR 0 i j).mono_measure
      (Measure.restrict_mono (cylOpenSet_mono_time Ω ht.2) le_rfl)
  have hKR_slice_t : ∀ᵐ x ∂volume.restrict Ω,
      ∀ v : EuclideanSpace ℝ (Fin N), ‖(R (mkST x t)).toEuclideanLin v‖ ≤ KR * ‖v‖ := by
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx v
    exact hKR _ (mkST_mem_closure_cylOpenSet hT (subset_closure hx) ⟨ht.1.le, ht.2⟩) v
  have hKR_slice_0 : ∀ᵐ x ∂volume.restrict Ω,
      ∀ v : EuclideanSpace ℝ (Fin N), ‖(R (mkST x 0)).toEuclideanLin v‖ ≤ KR * ‖v‖ := by
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx v
    exact hKR _ (mkST_mem_closure_cylOpenSet hT (subset_closure hx) ⟨le_rfl, hT.le⟩) v
  have hval_sub_mem : ∀ v : H1Cyl hΩ.isOpen T N,
      MemLp (h1ValVec v) 2 (volume.restrict (cylOpenSet Ω t)) := fun v =>
    (h1ValVec_memLp v).mono_measure (Measure.restrict_mono (cylOpenSet_mono_time Ω ht.2) le_rfl)
  have hpar_sub_mem : ∀ v : H1Cyl hΩ.isOpen T N,
      MemLp (h1PartialVec v 0) 2 (volume.restrict (cylOpenSet Ω t)) := fun v =>
    (h1PartialVec_memLp v 0).mono_measure
      (Measure.restrict_mono (cylOpenSet_mono_time Ω ht.2) le_rfl)
  have hT1 := tendsto_integral_inner_matrix (volume.restrict (cylOpenSet Ω t)) KR hKR_nn hKR_sub
    (fun n => hpar_sub_mem (uₙ n)) (fun n => hval_sub_mem (uₙ n))
    (hpar_sub_mem u) (hval_sub_mem u) hRm_t hpar_sub_tend hval_sub_tend
  have hT2 := tendsto_integral_inner_matrix (volume.restrict Ω) KR hKR_nn hKR_slice_t
    (fun n => h1TimeTrace_memLp hΩ T t (uₙ n)) (fun n => h1TimeTrace_memLp hΩ T t (uₙ n))
    (h1TimeTrace_memLp hΩ T t u) (h1TimeTrace_memLp hΩ T t u)
    (fun i j => aestronglyMeasurable_isC1Matrix_timeSlice hΩ hT ⟨ht.1.le, ht.2⟩ hR i j)
    (tendsto_h1TimeTrace_L2 hΩ T t huₙ) (tendsto_h1TimeTrace_L2 hΩ T t huₙ)
  have hT3 := tendsto_integral_inner_matrix (volume.restrict Ω) KR hKR_nn hKR_slice_0
    (fun n => h1TimeTrace_memLp hΩ T 0 (uₙ n)) (fun n => h1TimeTrace_memLp hΩ T 0 (uₙ n))
    (h1TimeTrace_memLp hΩ T 0 u) (h1TimeTrace_memLp hΩ T 0 u)
    (fun i j => aestronglyMeasurable_isC1Matrix_timeSlice hΩ hT ⟨le_rfl, hT.le⟩ hR i j)
    (tendsto_h1TimeTrace_L2 hΩ T 0 huₙ) (tendsto_h1TimeTrace_L2 hΩ T 0 huₙ)
  have hT4 := tendsto_integral_inner_matrix (volume.restrict (cylOpenSet Ω t)) Kd hKd_nn hKd_sub
    (fun n => hval_sub_mem (uₙ n)) (fun n => hval_sub_mem (uₙ n))
    (hval_sub_mem u) (hval_sub_mem u) hdm_t hval_sub_tend hval_sub_tend
  have hT_rhs := (((hT2.sub hT3).sub hT4).const_mul (1 / 2 : ℝ))
  have hEq : (fun n => ∫ z in cylOpenSet Ω t,
        ⟪(R z).toEuclideanLin (h1PartialVec (uₙ n) 0 z), h1ValVec (uₙ n) z⟫_ℝ) =
      fun n => (1 / 2 : ℝ) *
        ((∫ x in Ω, ⟪(R (mkST x t)).toEuclideanLin (h1TimeTrace hΩ T t (uₙ n) x),
            h1TimeTrace hΩ T t (uₙ n) x⟫_ℝ) -
          (∫ x in Ω, ⟪(R (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 (uₙ n) x),
            h1TimeTrace hΩ T 0 (uₙ n) x⟫_ℝ) -
          (∫ z in cylOpenSet Ω t,
            ⟪(stMatrixDeriv 0 R z).toEuclideanLin (h1ValVec (uₙ n) z),
              h1ValVec (uₙ n) z⟫_ℝ)) := by
    funext n
    exact time_ibp_testFunction hΩ hT ht hR hSymm (ψ n)
  rw [hEq] at hT1
  exact tendsto_nhds_unique hT1 hT_rhs

end TimeIBP

end Papers.arxiv_2110_12465
