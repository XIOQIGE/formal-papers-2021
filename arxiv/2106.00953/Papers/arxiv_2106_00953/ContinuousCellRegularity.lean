module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.ContinuousCellFourier

import PaperLib.Analysis.Fourier.TorusMultiplier
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Torus.Smooth

/-!
# Fredholm Existence and $C^\infty$ Bootstrap for `arxiv-2106.00953`

Applies the Fredholm alternative on $L^2_0(\mathbb{T}^{d+1})$ to `cellK`, proves triviality of
$\ker(I + K)$ via the periodic advection skew-symmetry and parabolic coercion identity, bootstraps
parabolic Fourier decay to arbitrary Sobolev/polynomial order, and concludes existence of a
smooth solution $\tilde{u} \in C^\infty(\mathbb{T} \times \mathbb{T}^d)$ to
$\mathcal{L}\tilde{u} = -f$ (`arXiv:2106.00953v1`).

## Main declarations

* `Papers.«arxiv-2106.00953».exists_smooth_kolmogorovOp_eq_neg`
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set
open scoped ComplexConjugate ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2106_00953

section FredholmAndRegularity

private def cellK {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ} (hσ : σ ≠ 0) :
    L2Zero d →L[ℂ] L2Zero d :=
  (projZeroCLM d).comp ((cellAdvL0Inv v hσ).comp (L2Zero d).subtypeL)

private theorem isCompactOperator_cellK {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ} (hσ : σ ≠ 0) :
    IsCompactOperator (cellK v hσ) := by
  rw [cellK, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  exact ((isCompactOperator_cellAdvL0Inv v hσ).comp_clm _).clm_comp _

private theorem inner_re_cellL0Inv {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (w : L2ST d) :
    (⟪cellL0Inv hσ w, w⟫_ℂ).re = -(σ ^ 2 / 2) * ∑ i : Fin d, ‖cellDSpaceL0Inv hσ i w‖ ^ 2 := by
  have hinner : ⟪cellL0Inv hσ w, w⟫_ℂ = ∫ z, conj (cellL0Inv hσ w z) * w z := by
    rw [L2.inner_def]; exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; rw [RCLike.inner_apply, mul_comm])
  have h1 := Complex.reCLM.hasSum (hasSum_prod_mFourierCoeff_vol (cellL0Inv hσ w) w)
  rw [← hinner, Complex.reCLM_apply] at h1
  have hterm (k : Fin (d + 1) → ℤ) :
      Complex.reCLM (conj (UnitAddTorus.mFourierCoeff (cellL0Inv hσ w) k) *
        UnitAddTorus.mFourierCoeff w k) =
      -(σ ^ 2 / 2) * ∑ i : Fin d, ‖UnitAddTorus.mFourierCoeff (cellDSpaceL0Inv hσ i w) k‖ ^ 2 := by
    rw [mFourierCoeff_cellL0Inv, Complex.reCLM_apply]
    simp_rw [mFourierCoeff_cellDSpaceL0Inv, mFourierCoeff_cellL0Inv]
    by_cases hk : k = 0
    · subst hk; simp [lamInvSym_zero]
    · have hlam : UnitAddTorus.mFourierCoeff w k =
          lamSym σ k * (lamInvSym σ k * UnitAddTorus.mFourierCoeff w k) := by
        rw [← mul_assoc, mul_comm (lamSym σ k), lamInvSym_mul_lamSym hσ hk, one_mul]
      set u := lamInvSym σ k * UnitAddTorus.mFourierCoeff w k
      have hre1 : (conj u * (lamSym σ k * u)).re = (lamSym σ k).re * ‖u‖ ^ 2 := by
        rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, mul_comm (lamSym σ k),
          Complex.re_ofReal_mul, mul_comm]
      rw [hlam, hre1, lamSym_apply, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
      have hnorm (i : Fin d) :
          ‖(2 * π * I * (k i.succ : ℂ)) * u‖ ^ 2 =
            4 * π ^ 2 * (k i.succ : ℝ) ^ 2 * ‖u‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one, Complex.norm_intCast,
          mul_pow, mul_pow, sq_abs]
        ring
      simp_rw [hnorm, mul_assoc (4 * π ^ 2), ← Finset.mul_sum, ← Finset.sum_mul]
      ring
  have hsum2 := (hasSum_sum fun i (_ : i ∈ Finset.univ) ↦
    hasSum_sq_mFourierCoeff_vol (cellDSpaceL0Inv hσ i w)).mul_left (-(σ ^ 2 / 2))
  simp_rw [← hterm] at hsum2; exact h1.unique hsum2

private theorem mFourierCoeff_finsetSum_mFourier {d : ℕ} (S : Finset (Fin (d + 1) → ℤ))
    (c : (Fin (d + 1) → ℤ) → ℂ) (n : Fin (d + 1) → ℤ) :
    UnitAddTorus.mFourierCoeff (fun z ↦ ∑ k ∈ S, c k • UnitAddTorus.mFourier k z) n =
      ∑ k ∈ S, c k * (Pi.single k 1 : (Fin (d + 1) → ℤ) → ℂ) n := by
  let gs : TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1)) :=
    ∑ k ∈ S, c k • TauCeti.UnitAddTorus.mFourierSmooth k
  have hgs : (gs : UnitAddTorus (Fin (d + 1)) → ℂ) =
      fun z ↦ ∑ k ∈ S, c k • UnitAddTorus.mFourier k z := by
    ext z; simp [gs]
  rw [← hgs, ← TauCeti.UnitAddTorus.mFourierCoeffₗ_apply, map_sum]
  simp [TauCeti.UnitAddTorus.mFourierCoeff_mFourier]

private theorem not_hasEigenvalue_neg_one_cellK {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ}
    (hσ : σ ≠ 0) : ¬ Module.End.HasEigenvalue (cellK v hσ : Module.End ℂ (L2Zero d)) (-1) := by
  intro heig
  obtain ⟨w, hw⟩ := heig.exists_hasEigenvector
  have heq : w.1 + cellAdvL0Inv v hσ w.1 = 0 := by
    have hval := congrArg Subtype.val hw.apply_eq_smul
    have hmean := meanCLM_cellAdvL0Inv v hσ w.1
    change (projZeroCLM d (cellAdvL0Inv v hσ w.1) : L2ST d) = ((-1 : ℂ) • w : L2Zero d).1 at hval
    rw [coe_projZeroCLM_apply, hmean, zero_smul, sub_zero, SetLike.val_smul, neg_smul,
      one_smul] at hval
    rw [hval, add_neg_cancel]
  have hadv : (⟪cellL0Inv hσ w.1, cellAdvL0Inv v hσ w.1⟫_ℂ).re = 0 := by
    let wS (S : Finset (Fin (d + 1) → ℤ)) : L2ST d :=
      ∑ k ∈ S, UnitAddTorus.mFourierCoeff w.1 k • mFourierLpVol d k
    have htend : Tendsto wS atTop (𝓝 w.1) := by
      simpa [HasSum, SummationFilter.unconditional_filter] using hasSum_mFourier_series_L2_vol w.1
    have hcont : Continuous fun x : L2ST d ↦ (⟪cellL0Inv hσ x, cellAdvL0Inv v hσ x⟫_ℂ).re :=
      Complex.continuous_re.comp (((cellL0Inv hσ).continuous).inner (cellAdvL0Inv v hσ).continuous)
    have hzero (S : Finset (Fin (d + 1) → ℤ)) :
        (⟪cellL0Inv hσ (wS S), cellAdvL0Inv v hσ (wS S)⟫_ℂ).re = 0 := by
      let c (k : Fin (d + 1) → ℤ) : ℂ := lamInvSym σ k * UnitAddTorus.mFourierCoeff w.1 k
      let g : UnitAddTorus (Fin (d + 1)) → ℂ := fun z ↦ ∑ k ∈ S, c k • UnitAddTorus.mFourier k z
      have hg_sm : g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1)) := by
        let gs : TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1)) :=
          ∑ k ∈ S, c k • TauCeti.UnitAddTorus.mFourierSmooth k
        have hsum : g = (gs : UnitAddTorus (Fin (d + 1)) → ℂ) := by ext z; simp [gs, g]
        rw [hsum]; exact gs.2
      have hm_wS (n : Fin (d + 1) → ℤ) : UnitAddTorus.mFourierCoeff (wS S) n =
          ∑ k ∈ S, UnitAddTorus.mFourierCoeff w.1 k *
            (Pi.single k 1 : (Fin (d + 1) → ℤ) → ℂ) n :=
        mFourierCoeff_L2_finsetSum S (fun k ↦ UnitAddTorus.mFourierCoeff w.1 k) (wS S) rfl n
      have hg_ae : (cellL0Inv hσ (wS S) : UnitAddTorus (Fin (d + 1)) → ℂ) =ᵐ[volume] g := by
        have hL2 : cellL0Inv hσ (wS S) = ContinuousMap.toLp 2 volume ℂ
            ⟨g, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hg_sm⟩ := by
          refine UnitAddTorus.eq_of_mFourierCoeff_eq fun n ↦ ?_
          rw [mFourierCoeff_cellL0Inv, mFourierCoeff_toLp_vol]
          dsimp only [ContinuousMap.coe_mk]
          rw [hm_wS, mFourierCoeff_finsetSum_mFourier, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hkn : n = k
          · subst hkn; simp [c]
          · simp [Ne.symm hkn]
        rw [hL2]; exact ContinuousMap.coeFn_toLp volume _
      have hd_ae (i : Fin d) :
          (cellDSpaceL0Inv hσ i (wS S) : UnitAddTorus (Fin (d + 1)) → ℂ) =ᵐ[volume]
            UnitAddTorus.lineDeriv g (Pi.single i.succ 1) := by
        have hL2 : cellDSpaceL0Inv hσ i (wS S) = ContinuousMap.toLp 2 volume ℂ
            ⟨UnitAddTorus.lineDeriv g (Pi.single i.succ 1),
              TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
                (UnitAddTorus.lineDeriv_mem_smoothFunctions hg_sm _)⟩ := by
          refine UnitAddTorus.eq_of_mFourierCoeff_eq fun n ↦ ?_
          rw [mFourierCoeff_cellDSpaceL0Inv, mFourierCoeff_cellL0Inv, mFourierCoeff_toLp_vol]
          dsimp only [ContinuousMap.coe_mk]
          rw [mFourierCoeff_lineDeriv_single hg_sm i.succ n, hm_wS,
            mFourierCoeff_finsetSum_mFourier]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hkn : n = k
          · subst hkn; simp [c]
          · simp [Ne.symm hkn]
        rw [hL2]; exact ContinuousMap.coeFn_toLp volume _
      have hint (i : Fin d) : Integrable (fun z ↦ conj (g z) * (velContinuous v i z *
          UnitAddTorus.lineDeriv g (Pi.single i.succ 1) z)) :=
        ((continuous_conj.comp (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hg_sm)).mul
          ((velContinuous v i).continuous.mul
            (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
              (UnitAddTorus.lineDeriv_mem_smoothFunctions hg_sm _)))
          ).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hsum_eq : ⟪cellL0Inv hσ (wS S), cellAdvL0Inv v hσ (wS S)⟫_ℂ =
          ∫ z, ∑ i : Fin d, conj (g z) * (velContinuous v i z *
            UnitAddTorus.lineDeriv g (Pi.single i.succ 1) z) := by
        rw [cellAdvL0Inv_apply, inner_sum, integral_finsetSum _ fun i _ ↦ hint i]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hg_ae, mulContCLM_ae (velContinuous v i) (cellDSpaceL0Inv hσ i (wS S)),
          hd_ae i] with z hz1 hz2 hz3
        rw [RCLike.inner_apply, hz1, hz2, hz3, mul_comm]
      let gr := dropFromTorus g
      let gi := dropFromTorus ((-I) • g)
      have hgr_sm : IsSmoothSpaceTime d gr := isSmoothSpaceTime_dropFromTorus hg_sm
      have hgi_sm : IsSmoothSpaceTime d gi :=
        isSmoothSpaceTime_dropFromTorus (Submodule.smul_mem _ (-I) hg_sm)
      have hd_re (i : Fin d) (p : SpaceTimeTorus d) :
          (UnitAddTorus.lineDeriv g (Pi.single i.succ 1) (spaceTimeEquiv d p)).re =
            partialSpace i gr p := (partialSpace_dropFromTorus i hg_sm p).symm
      have hd_im (i : Fin d) (p : SpaceTimeTorus d) :
          (UnitAddTorus.lineDeriv g (Pi.single i.succ 1) (spaceTimeEquiv d p)).im =
            partialSpace i gi p := by
        have hline : UnitAddTorus.lineDeriv ((-I) • g) (Pi.single i.succ 1) (spaceTimeEquiv d p) =
            (-I) * UnitAddTorus.lineDeriv g (Pi.single i.succ 1) (spaceTimeEquiv d p) := by
          have := UnitAddTorus.hasDerivAt_lineDeriv hg_sm (Pi.single i.succ 1)
            (z := spaceTimeEquiv d p)
          exact ((this.const_smul (-I)).unique (UnitAddTorus.hasDerivAt_lineDeriv
            (Submodule.smul_mem _ (-I) hg_sm) (Pi.single i.succ 1) (z := spaceTimeEquiv d p))).symm
        rw [partialSpace_dropFromTorus i (Submodule.smul_mem _ (-I) hg_sm) p, hline]; simp
      rw [hsum_eq, show (∫ z, ∑ i : Fin d, conj (g z) * (velContinuous v i z *
          UnitAddTorus.lineDeriv g (Pi.single i.succ 1) z)).re =
          Complex.reCLM (∫ z, ∑ i : Fin d, conj (g z) * (velContinuous v i z *
            UnitAddTorus.lineDeriv g (Pi.single i.succ 1) z)) from rfl,
        ← Complex.reCLM.integral_comp_comm (integrable_finsetSum _ fun i _ ↦ hint i),
        ← integral_spaceTime_eq]
      have hpt (p : SpaceTimeTorus d) : Complex.reCLM (∑ i : Fin d, conj (g (spaceTimeEquiv d p)) *
          (velContinuous v i (spaceTimeEquiv d p) *
            UnitAddTorus.lineDeriv g (Pi.single i.succ 1) (spaceTimeEquiv d p))) =
          (gr p * ∑ i : Fin d, v.val i p * partialSpace i gr p) +
            (gi p * ∑ i : Fin d, v.val i p * partialSpace i gi p) := by
        rw [Complex.reCLM_apply, Complex.re_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hvc : velContinuous v i (spaceTimeEquiv d p) = (v.val i p : ℂ) := by
          simp [velContinuous_apply, liftToTorus_apply]
        have hgr_val : (g (spaceTimeEquiv d p)).re = gr p := (dropFromTorus_apply g p).symm
        have hgi_val : (g (spaceTimeEquiv d p)).im = gi p := by simp [gi, dropFromTorus_apply]
        rw [hvc, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.re_ofReal_mul,
          Complex.im_ofReal_mul, hd_re i p, hd_im i p, hgr_val, hgi_val]
        ring
      have hir : Integrable (fun p : SpaceTimeTorus d ↦
          gr p * ∑ i : Fin d, v.val i p * partialSpace i gr p) := integrable_of_cont_st
        (hgr_sm.continuous.mul (continuous_finsetSum _ fun i _ ↦
          (v.smooth i).continuous.mul (isSmoothSpaceTime_partialSpace i hgr_sm).continuous))
      have hii : Integrable (fun p : SpaceTimeTorus d ↦
          gi p * ∑ i : Fin d, v.val i p * partialSpace i gi p) := integrable_of_cont_st
        (hgi_sm.continuous.mul (continuous_finsetSum _ fun i _ ↦
          (v.smooth i).continuous.mul (isSmoothSpaceTime_partialSpace i hgi_sm).continuous))
      simp_rw [hpt, integral_add hir hii, integral_mul_advection_eq_zero v hgr_sm,
        integral_mul_advection_eq_zero v hgi_sm, add_zero]
    exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp htend)
      (tendsto_const_nhds.congr fun S ↦ (hzero S).symm)
  have htot : (⟪cellL0Inv hσ w.1, w.1⟫_ℂ).re + (⟪cellL0Inv hσ w.1, cellAdvL0Inv v hσ w.1⟫_ℂ).re =
      0 := by rw [← Complex.add_re, ← inner_add_right, heq, inner_zero_right, Complex.zero_re]
  rw [inner_re_cellL0Inv hσ w.1, hadv, add_zero] at htot
  have hsum_d := (mul_eq_zero.mp htot).resolve_left (neg_ne_zero.mpr (by positivity))
  have hd0 (i : Fin d) : cellDSpaceL0Inv hσ i w.1 = 0 := by
    have hle := Finset.single_le_sum (f := fun j : Fin d ↦ ‖cellDSpaceL0Inv hσ j w.1‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [hsum_d] at hle; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  have hadv0 : cellAdvL0Inv v hσ w.1 = 0 := by
    rw [cellAdvL0Inv_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hd0 i]
  rw [hadv0, add_zero] at heq; exact hw.2 (Subtype.ext heq)

private theorem exists_cellL2_sol {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ} (hσ : σ ≠ 0)
    {f : SpaceTimeTorus d → ℝ} (hf_smooth : IsSmoothSpaceTime d f)
    (hf_mean : IsMeanZeroSpace d f) :
    ∃ w : L2ST d, w + cellAdvL0Inv v hσ w = -ContinuousMap.toLp 2 volume ℂ
      ⟨liftToTorus f, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
        (liftToTorus_mem_smoothFunctions hf_smooth)⟩ := by
  let fC : C(UnitAddTorus (Fin (d + 1)), ℂ) := ⟨liftToTorus f,
    TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
      (liftToTorus_mem_smoothFunctions hf_smooth)⟩
  let fLp : L2ST d := ContinuousMap.toLp 2 volume ℂ fC
  have hf_mem : fLp ∈ L2Zero d := by
    rw [mem_L2Zero_iff, meanCLM_apply, mFourierCoeff_toLp_vol,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_zero, UnitAddTorus.mFourier_zero,
      ← integral_spaceTime_eq]
    have hpt : (fun p : SpaceTimeTorus d ↦
        (1 : C(UnitAddTorus (Fin (d + 1)), ℂ)) (spaceTimeEquiv d p) • fC (spaceTimeEquiv d p)) =
        fun p ↦ Complex.ofRealCLM (f p) := funext fun p ↦ by simp [fC, liftToTorus_apply]
    have hint_f : Integrable f (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact integrable_of_cont_st hf_smooth.continuous
    rw [hpt, Complex.ofRealCLM.integral_comp_comm (integrable_of_cont_st hf_smooth.continuous),
      Measure.volume_eq_prod, MeasureTheory.integral_prod f hint_f]
    simp [isMeanZeroSpace_iff.mp hf_mean]
  have hres := ((isCompactOperator_cellK v hσ).hasEigenvalue_or_mem_resolventSet
    (μ := (-1 : ℂ)) (by norm_num)).resolve_left (not_hasEigenvalue_neg_one_cellK v hσ)
  rw [spectrum.mem_resolventSet_iff, ← IsUnit.neg_iff, ContinuousLinearMap.isUnit_iff_bijective]
    at hres
  obtain ⟨w, hw⟩ := hres.surjective ⟨-fLp, Submodule.neg_mem _ hf_mem⟩
  refine ⟨w.1, ?_⟩
  rw [neg_apply, sub_apply, ContinuousLinearMap.algebraMap_apply, neg_smul,
    one_smul, neg_sub] at hw
  have hval := congrArg Subtype.val hw
  rw [Submodule.coe_sub, Submodule.coe_neg, sub_neg_eq_add, cellK,
    ContinuousLinearMap.comp_apply, coe_projZeroCLM_apply] at hval
  change (cellAdvL0Inv v hσ w.1 - meanCLM d (cellAdvL0Inv v hσ w.1) • mFourierLpVol d 0) + w.1 =
    -fLp at hval
  rw [meanCLM_cellAdvL0Inv, zero_smul, sub_zero] at hval
  exact (add_comm w.1 (cellAdvL0Inv v hσ w.1)).trans hval

private theorem cellSol_paraWeight_bound {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ} (hσ : σ ≠ 0)
    {f : SpaceTimeTorus d → ℝ} (hf_smooth : IsSmoothSpaceTime d f) (w : L2ST d)
    (hu_eq : ∀ k : Fin (d + 1) → ℤ, k ≠ 0 →
      UnitAddTorus.mFourierCoeff (cellL0Inv hσ w) k = lamInvSym σ k *
        (-UnitAddTorus.mFourierCoeff (liftToTorus f) k - ∑ i : Fin d, ∑' r,
          UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
            ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff (cellL0Inv hσ w) r))) :
    ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin (d + 1) → ℤ,
      Real.sqrt (paraWeight k) ^ n * ‖UnitAddTorus.mFourierCoeff (cellL0Inv hσ w) k‖ ≤ C := by
  let u := cellL0Inv hσ w
  set c := min (2 * π) (2 * π ^ 2 * σ ^ 2)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  intro n; induction n with
  | zero => exact ⟨‖u‖, norm_nonneg _, fun k ↦ by simpa using norm_mFourierCoeff_L2_le u k⟩
  | succ n ih =>
    rcases n with _ | m
    · refine ⟨3 * c⁻¹ * ‖w‖, by positivity, fun k ↦ ?_⟩
      have hs1 : Real.sqrt (paraWeight k) ≤ paraWeight k := by
        have h1 := one_le_paraWeight k
        calc Real.sqrt (paraWeight k) ≤ Real.sqrt (paraWeight k ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = paraWeight k := Real.sqrt_sq (by linarith)
      calc Real.sqrt (paraWeight k) ^ 1 * ‖UnitAddTorus.mFourierCoeff u k‖
          ≤ paraWeight k * ‖lamInvSym σ k * UnitAddTorus.mFourierCoeff w k‖ := by
            rw [pow_one, show u = cellL0Inv hσ w from rfl, mFourierCoeff_cellL0Inv]
            exact mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
        _ = (paraWeight k * ‖lamInvSym σ k‖) * ‖UnitAddTorus.mFourierCoeff w k‖ := by
            rw [norm_mul, mul_assoc]
        _ ≤ (3 * c⁻¹) * ‖w‖ := mul_le_mul (paraWeight_mul_norm_lamInvSym_le hσ k)
            (norm_mFourierCoeff_L2_le w k) (norm_nonneg _) (by positivity)
    · obtain ⟨C, hC0, hC⟩ := ih
      obtain ⟨Mf, hMf⟩ := TauCeti.UnitAddTorus.exists_derivBound
        (liftToTorus_mem_smoothFunctions hf_smooth) m
      have hMf0 : 0 ≤ Mf := hMf.nonneg
      let Bf : ℝ := Real.sqrt (d + 1 : ℝ) ^ m * (2 ^ (m + 1) * Mf)
      let Bv (i : Fin d) : ℝ :=
        (2 * π * Real.sqrt 2 ^ m * C * Real.sqrt (d + 1 : ℝ) ^ m) *
          ∑' r : Fin (d + 1) → ℤ, (1 + ‖r‖) ^ m *
            ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) r‖
      have hB0 : 0 ≤ Bf + ∑ i : Fin d, Bv i :=
        add_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity))
      refine ⟨3 * c⁻¹ * (Bf + ∑ i : Fin d, Bv i), mul_nonneg (by positivity) hB0, fun k ↦ ?_⟩
      by_cases hk : k = 0
      · subst hk; have hu0 : UnitAddTorus.mFourierCoeff u 0 = 0 := by
          rw [show u = cellL0Inv hσ w from rfl, mFourierCoeff_cellL0Inv, lamInvSym_zero, zero_mul]
        rw [hu0, norm_zero, mul_zero]; exact mul_nonneg (by positivity) hB0
      · have hs2 : Real.sqrt (paraWeight k) ^ (m + 2) =
            Real.sqrt (paraWeight k) ^ m * paraWeight k := by
          rw [pow_add, Real.sq_sqrt (by linarith [one_le_paraWeight k])]
        have hfk : Real.sqrt (paraWeight k) ^ m * ‖UnitAddTorus.mFourierCoeff (liftToTorus f) k‖ ≤
            Bf := by
          have hsk : Real.sqrt (paraWeight k) ≤ Real.sqrt (d + 1 : ℝ) * (1 + ‖k‖) := calc
            Real.sqrt (paraWeight k) ≤ Real.sqrt ((d + 1 : ℝ) * (1 + ‖k‖) ^ 2) :=
              Real.sqrt_le_sqrt (paraWeight_le_mul_one_add_norm_sq k)
            _ = Real.sqrt (d + 1 : ℝ) * (1 + ‖k‖) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith [norm_nonneg k])]
          calc Real.sqrt (paraWeight k) ^ m * ‖UnitAddTorus.mFourierCoeff (liftToTorus f) k‖
              ≤ (Real.sqrt (d + 1 : ℝ) * (1 + ‖k‖)) ^ m *
                  ‖UnitAddTorus.mFourierCoeff (liftToTorus f) k‖ :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsk m) (norm_nonneg _)
            _ = Real.sqrt (d + 1 : ℝ) ^ m * ((1 + ‖k‖) ^ m *
                  ‖UnitAddTorus.mFourierCoeff (liftToTorus f) k‖) := by rw [mul_pow]; ring
            _ ≤ Bf := mul_le_mul_of_nonneg_left
                (TauCeti.UnitAddTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le
                  ((TauCeti.UnitAddTorus.mem_smoothFunctions.1
                    (liftToTorus_mem_smoothFunctions hf_smooth)).of_le (mod_cast le_top)) hMf k)
                (by positivity)
        have hvi (i : Fin d) : Real.sqrt (paraWeight k) ^ m *
            ‖∑' r : Fin (d + 1) → ℤ, UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
              ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff u r)‖ ≤ Bv i := by
          let maj (r : Fin (d + 1) → ℤ) : ℝ :=
            (2 * π * Real.sqrt 2 ^ m * C * Real.sqrt (d + 1 : ℝ) ^ m) *
              ((1 + ‖k - r‖) ^ m * ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r)‖)
          have hmv : Summable fun r : Fin (d + 1) → ℤ ↦
              (1 + ‖r‖) ^ m * ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) r‖ := by
            simpa only [one_mul, mul_comm] using
              TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow
                (liftToTorus_mem_smoothFunctions (v.smooth i)) zero_le_one m
          have hmaj_sum : Summable maj := ((Equiv.subLeft k).summable_iff.2 hmv).mul_left _
          have hpt (r : Fin (d + 1) → ℤ) : Real.sqrt (paraWeight k) ^ m *
              ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
                ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff u r)‖ ≤ maj r := by
            have hpeet : Real.sqrt (paraWeight k) ≤
                Real.sqrt 2 * Real.sqrt (paraWeight (k - r)) * Real.sqrt (paraWeight r) := by
              have hp := paraWeight_add_le (k - r) r; rw [sub_add_cancel] at hp
              calc Real.sqrt (paraWeight k) ≤
                    Real.sqrt (2 * paraWeight (k - r) * paraWeight r) := Real.sqrt_le_sqrt hp
                _ = Real.sqrt 2 * Real.sqrt (paraWeight (k - r)) * Real.sqrt (paraWeight r) := by
                    rw [Real.sqrt_mul (by linarith [one_le_paraWeight (k - r)]),
                      Real.sqrt_mul (by positivity)]
            have hskr : Real.sqrt (paraWeight (k - r)) ≤
                Real.sqrt (d + 1 : ℝ) * (1 + ‖k - r‖) := calc
              Real.sqrt (paraWeight (k - r)) ≤
                  Real.sqrt ((d + 1 : ℝ) * (1 + ‖k - r‖) ^ 2) :=
                Real.sqrt_le_sqrt (paraWeight_le_mul_one_add_norm_sq (k - r))
              _ = Real.sqrt (d + 1 : ℝ) * (1 + ‖k - r‖) := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith [norm_nonneg (k - r)])]
            have hr_le : |(r i.succ : ℝ)| ≤ Real.sqrt (paraWeight r) := Real.abs_le_sqrt (by
              rw [paraWeight_apply]; linarith [abs_nonneg (r 0 : ℝ),
                Finset.single_le_sum (f := fun l : Fin d ↦ (r l.succ : ℝ) ^ 2)
                  (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)])
            have hn : ‖(2 * π * I * (r i.succ : ℂ))‖ ≤ 2 * π * Real.sqrt (paraWeight r) := by
              rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one, Complex.norm_intCast]
              exact mul_le_mul_of_nonneg_left hr_le (by positivity)
            have hpow_le : Real.sqrt (paraWeight k) ^ m ≤
                (Real.sqrt 2 * (Real.sqrt (d + 1 : ℝ) * (1 + ‖k - r‖)) *
                  Real.sqrt (paraWeight r)) ^ m := pow_le_pow_left₀ (Real.sqrt_nonneg _)
                (hpeet.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hskr (by positivity)) (by positivity))) m
            calc Real.sqrt (paraWeight k) ^ m *
                  ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
                    ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff u r)‖
                ≤ (Real.sqrt 2 * (Real.sqrt (d + 1 : ℝ) * (1 + ‖k - r‖)) *
                    Real.sqrt (paraWeight r)) ^ m *
                    (‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r)‖ *
                      (2 * π * Real.sqrt (paraWeight r) * ‖UnitAddTorus.mFourierCoeff u r‖)) := by
                  rw [norm_mul, norm_mul]
                  exact mul_le_mul hpow_le (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hn (norm_nonneg _)) (norm_nonneg _))
                    (by positivity) (by positivity)
              _ = (2 * π * Real.sqrt 2 ^ m * Real.sqrt (d + 1 : ℝ) ^ m) *
                    ((1 + ‖k - r‖) ^ m *
                      ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r)‖) *
                    (Real.sqrt (paraWeight r) ^ (m + 1) * ‖UnitAddTorus.mFourierCoeff u r‖) := by
                  simp only [pow_succ, mul_pow]; ring
              _ ≤ (2 * π * Real.sqrt 2 ^ m * Real.sqrt (d + 1 : ℝ) ^ m) *
                    ((1 + ‖k - r‖) ^ m *
                      ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r)‖) * C :=
                  mul_le_mul_of_nonneg_left (hC r) (by positivity)
              _ = maj r := by simp only [maj]; ring
          have hterm_sum : Summable fun r : Fin (d + 1) → ℤ ↦
              ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
                ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff u r)‖ :=
            Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦
              (le_mul_of_one_le_left (norm_nonneg _)
                (one_le_pow₀ (Real.one_le_sqrt.2 (one_le_paraWeight k)))).trans (hpt r)) hmaj_sum
          calc Real.sqrt (paraWeight k) ^ m * ‖∑' r,
                  UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
                    ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff u r)‖
              ≤ ∑' r, Real.sqrt (paraWeight k) ^ m *
                  ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
                    ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff u r)‖ := by
                rw [tsum_mul_left]
                exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hterm_sum) (by positivity)
            _ ≤ ∑' r, maj r := (hterm_sum.mul_left _).tsum_le_tsum hpt hmaj_sum
            _ = Bv i := by
                simp only [maj, tsum_mul_left, Bv]; congr 1
                exact (Equiv.subLeft k).tsum_eq fun r ↦
                  (1 + ‖r‖) ^ m * ‖UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) r‖
        let rhs : ℂ := -UnitAddTorus.mFourierCoeff (liftToTorus f) k - ∑ i : Fin d, ∑' r,
          UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
            ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff u r)
        rw [hu_eq k hk, norm_mul, hs2]
        calc Real.sqrt (paraWeight k) ^ m * paraWeight k * (‖lamInvSym σ k‖ * ‖rhs‖)
            = (paraWeight k * ‖lamInvSym σ k‖) * (Real.sqrt (paraWeight k) ^ m * ‖rhs‖) := by ring
          _ ≤ (3 * c⁻¹) * (Bf + ∑ i : Fin d, Bv i) := by
              refine mul_le_mul (paraWeight_mul_norm_lamInvSym_le hσ k) ?_ (by positivity)
                (by positivity)
              calc Real.sqrt (paraWeight k) ^ m * ‖rhs‖
                  ≤ Real.sqrt (paraWeight k) ^ m *
                      (‖UnitAddTorus.mFourierCoeff (liftToTorus f) k‖ + ∑ i : Fin d, ‖∑' r,
                        UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
                          ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff u r)‖) :=
                    mul_le_mul_of_nonneg_left
                      ((norm_sub_le _ _).trans (add_le_add (norm_neg _).le (norm_sum_le _ _)))
                      (by positivity)
                _ = Real.sqrt (paraWeight k) ^ m *
                      ‖UnitAddTorus.mFourierCoeff (liftToTorus f) k‖ +
                      ∑ i : Fin d, Real.sqrt (paraWeight k) ^ m * ‖∑' r,
                        UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
                          ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff u r)‖ := by
                    rw [mul_add, Finset.mul_sum]
                _ ≤ Bf + ∑ i : Fin d, Bv i := add_le_add hfk (Finset.sum_le_sum fun i _ ↦ hvi i)

private theorem mFourierCoeff_sum_cont {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → UnitAddTorus (Fin n) → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) (k : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (fun z ↦ ∑ i ∈ s, f i z) k =
      ∑ i ∈ s, UnitAddTorus.mFourierCoeff (f i) k := by
  simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, Finset.smul_sum]
  exact integral_finsetSum s fun i hi ↦ ((UnitAddTorus.mFourier (-k)).continuous.smul
    (hf i hi)).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem mFourierCoeff_neg_L2 {d : ℕ} (g : L2ST d) (k : Fin (d + 1) → ℤ) :
    UnitAddTorus.mFourierCoeff (-g : L2ST d) k = -UnitAddTorus.mFourierCoeff g k := by
  simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  rw [← integral_neg]
  refine integral_congr_ae ((Lp.coeFn_neg g).mono fun z hz ↦ ?_)
  dsimp only at hz ⊢; rw [hz, Pi.neg_apply, smul_neg]

private theorem mFourierCoeff_add_L2 {d : ℕ} (g₁ g₂ : L2ST d) (k : Fin (d + 1) → ℤ) :
    UnitAddTorus.mFourierCoeff (g₁ + g₂ : L2ST d) k =
      UnitAddTorus.mFourierCoeff g₁ k + UnitAddTorus.mFourierCoeff g₂ k := by
  have h := UnitAddTorus.mFourierCoeff_add ((Lp.memLp g₁).integrable one_le_two)
    ((Lp.memLp g₂).integrable one_le_two) k
  rw [← h, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine integral_congr_ae ((Lp.coeFn_add g₁ g₂).mono fun z hz ↦ ?_)
  dsimp only at hz ⊢; rw [hz, Pi.add_apply]

private theorem cellSol_smooth_of_solve {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ} (hσ : σ ≠ 0)
    {f : SpaceTimeTorus d → ℝ} (hf_smooth : IsSmoothSpaceTime d f) (hf_mean : IsMeanZeroSpace d f)
    (w : L2ST d) (fLp : L2ST d) (hfLp : fLp = ContinuousMap.toLp 2 volume ℂ
      ⟨liftToTorus f, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
        (liftToTorus_mem_smoothFunctions hf_smooth)⟩)
    (hw_eq : w + cellAdvL0Inv v hσ w = -fLp) :
    ∃ uTil : SpaceTimeTorus d → ℝ, IsSmoothSpaceTime d uTil ∧
      ∀ p, kolmogorovOp v σ uTil p = -f p := by
  let u := cellL0Inv hσ w
  have hu_eq (k : Fin (d + 1) → ℤ) (hk : k ≠ 0) :
      UnitAddTorus.mFourierCoeff u k = lamInvSym σ k *
        (-UnitAddTorus.mFourierCoeff (liftToTorus f) k - ∑ i : Fin d, ∑' r,
          UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
            ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff u r)) := by
    have h1 := congrArg (fun g : L2ST d ↦ UnitAddTorus.mFourierCoeff g k) hw_eq
    have hw_c : UnitAddTorus.mFourierCoeff w k = lamSym σ k * UnitAddTorus.mFourierCoeff u k := by
      rw [show u = cellL0Inv hσ w from rfl, mFourierCoeff_cellL0Inv, ← mul_assoc,
        mul_comm (lamSym σ k), lamInvSym_mul_lamSym hσ hk, one_mul]
    have hf_c :
        UnitAddTorus.mFourierCoeff (-fLp) k = -UnitAddTorus.mFourierCoeff (liftToTorus f) k := by
      rw [mFourierCoeff_neg_L2, hfLp, mFourierCoeff_toLp_vol]; rfl
    rw [mFourierCoeff_add_L2, hf_c, hw_c, mFourierCoeff_cellAdvL0Inv] at h1
    have hsub : lamSym σ k * UnitAddTorus.mFourierCoeff u k =
        -UnitAddTorus.mFourierCoeff (liftToTorus f) k - ∑ i : Fin d, ∑' r,
          UnitAddTorus.mFourierCoeff (liftToTorus (v.val i)) (k - r) *
            ((2 * π * I * (r i.succ : ℂ)) * UnitAddTorus.mFourierCoeff u r) := by
      linear_combination h1
    rw [← hsub, ← mul_assoc, lamInvSym_mul_lamSym hσ hk, one_mul]
  have hbound (m : ℕ) : ∃ C : ℝ, ∀ k : Fin (d + 1) → ℤ,
      ‖k‖ ^ m * ‖UnitAddTorus.mFourierCoeff u k‖ ≤ C := by
    obtain ⟨C, _, hC⟩ := cellSol_paraWeight_bound v hσ hf_smooth w hu_eq (2 * m)
    refine ⟨C, fun k ↦ (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (hC k)⟩
    rw [pow_mul, Real.sq_sqrt (by linarith [one_le_paraWeight k])]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_paraWeight k) m
  let uC : UnitAddTorus (Fin (d + 1)) → ℂ := fun z ↦ ∑' k, UnitAddTorus.mFourierCoeff u k •
    UnitAddTorus.mFourier k z
  have huC_sm : uC ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1)) :=
    TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions_of_bounded hbound
  have hcu_sum : Summable fun k ↦ ‖UnitAddTorus.mFourierCoeff u k‖ := by
    let K := Fintype.card (Fin (d + 1)) + 1
    obtain ⟨C0, hC0⟩ := hbound 0
    obtain ⟨CK, hCK⟩ := hbound K
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (TauCeti.summable_pi_int_inv_one_add_norm_pow.mul_left (2 ^ K * (C0 + CK)))
    have h0 : ‖UnitAddTorus.mFourierCoeff u k‖ ≤ C0 := by simpa using hC0 k
    have hpow : (1 + ‖k‖) ^ K ≤ 2 ^ K * (1 + ‖k‖ ^ K) :=
      (add_pow_le zero_le_one (norm_nonneg k) K).trans <| by
        rw [one_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.sub_le K 1))
          (by positivity)
    have hK : (1 + ‖k‖) ^ K * ‖UnitAddTorus.mFourierCoeff u k‖ ≤ 2 ^ K * (C0 + CK) := calc
      (1 + ‖k‖) ^ K * ‖UnitAddTorus.mFourierCoeff u k‖
          ≤ 2 ^ K * (1 + ‖k‖ ^ K) * ‖UnitAddTorus.mFourierCoeff u k‖ :=
            mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = 2 ^ K * (‖UnitAddTorus.mFourierCoeff u k‖ +
            ‖k‖ ^ K * ‖UnitAddTorus.mFourierCoeff u k‖) := by ring
      _ ≤ 2 ^ K * (C0 + CK) := by gcongr; exact hCK k
    refine (le_mul_inv_iff₀ (by positivity)).2 ?_
    simpa [K, mul_comm] using hK
  have huC_coeff (k : Fin (d + 1) → ℤ) :
      UnitAddTorus.mFourierCoeff uC k = UnitAddTorus.mFourierCoeff u k :=
    TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hcu_sum k
  let dC (i : Fin d) := UnitAddTorus.lineDeriv uC (Pi.single i.succ 1)
  have hdC_sm (i : Fin d) : dC i ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1)) :=
    UnitAddTorus.lineDeriv_mem_smoothFunctions huC_sm _
  have hdC_L2 (i : Fin d) : ContinuousMap.toLp 2 volume ℂ
      ⟨dC i, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions (hdC_sm i)⟩ =
      cellDSpaceL0Inv hσ i w := by
    refine UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ ?_
    rw [mFourierCoeff_toLp_vol]
    dsimp only [ContinuousMap.coe_mk]
    rw [mFourierCoeff_lineDeriv_single huC_sm i.succ k, huC_coeff, mFourierCoeff_cellDSpaceL0Inv]
  let resC : UnitAddTorus (Fin (d + 1)) → ℂ := fun z ↦
    UnitAddTorus.lineDeriv uC (Pi.single 0 1) z +
      (∑ i : Fin d, liftToTorus (v.val i) z * dC i z) +
      ((σ ^ 2 / 2 : ℝ) : ℂ) * (∑ i : Fin d, UnitAddTorus.lineDeriv (dC i) (Pi.single i.succ 1) z) +
      liftToTorus f z
  have hres_sm : resC ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1)) := by
    have hm (i : Fin d) : (fun z ↦ liftToTorus (v.val i) z * dC i z) ∈
        TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1)) :=
      TauCeti.UnitAddTorus.mem_smoothFunctions.2 <|
        (TauCeti.UnitAddTorus.mem_smoothFunctions.1
          (liftToTorus_mem_smoothFunctions (v.smooth i))).mul
          (TauCeti.UnitAddTorus.mem_smoothFunctions.1 (hdC_sm i))
    let s1 : TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1)) :=
      ⟨_, UnitAddTorus.lineDeriv_mem_smoothFunctions huC_sm (Pi.single 0 1)⟩
    let s2 : TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1)) := ∑ i, ⟨_, hm i⟩
    let s3 : TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1)) := ((σ ^ 2 / 2 : ℝ) : ℂ) •
      ∑ i, ⟨_, UnitAddTorus.lineDeriv_mem_smoothFunctions (hdC_sm i) (Pi.single i.succ 1)⟩
    let s4 : TauCeti.UnitAddTorus.smoothFunctions (Fin (d + 1)) :=
      ⟨_, liftToTorus_mem_smoothFunctions hf_smooth⟩
    convert (s1 + s2 + s3 + s4).2 using 1; ext z
    simp [s1, s2, s3, s4, resC]
  have hres0 : resC = 0 := by
    refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq hres_sm
      (TauCeti.UnitAddTorus.mem_smoothFunctions.2 contDiff_const) fun k ↦ ?_
    rw [show UnitAddTorus.mFourierCoeff (0 : UnitAddTorus (Fin (d + 1)) → ℂ) k = 0 from by
      simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]]
    have hc_v (i : Fin d) : Continuous fun z ↦ liftToTorus (v.val i) z * dC i z :=
      (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
        (liftToTorus_mem_smoothFunctions (v.smooth i))).mul
        (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions (hdC_sm i))
    have hc_dd (i : Fin d) : Continuous (UnitAddTorus.lineDeriv (dC i) (Pi.single i.succ 1)) :=
      TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
        (UnitAddTorus.lineDeriv_mem_smoothFunctions (hdC_sm i) _)
    have hi1 : Integrable (UnitAddTorus.lineDeriv uC (Pi.single (0 : Fin (d + 1)) 1)) :=
      TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions
        (UnitAddTorus.lineDeriv_mem_smoothFunctions huC_sm _)
    have hi2 : Integrable (fun z ↦ ∑ i : Fin d, liftToTorus (v.val i) z * dC i z) :=
      (continuous_finsetSum _ fun i _ ↦ hc_v i).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hi3 : Integrable (fun z ↦ ((σ ^ 2 / 2 : ℝ) : ℂ) *
        ∑ i : Fin d, UnitAddTorus.lineDeriv (dC i) (Pi.single i.succ 1) z) :=
      (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ hc_dd i)
        ).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hi4 : Integrable (liftToTorus f) :=
      TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions
        (liftToTorus_mem_smoothFunctions hf_smooth)
    have hlin : UnitAddTorus.mFourierCoeff resC k =
        UnitAddTorus.mFourierCoeff (UnitAddTorus.lineDeriv uC (Pi.single 0 1)) k +
        (∑ i : Fin d, UnitAddTorus.mFourierCoeff (fun z ↦ liftToTorus (v.val i) z * dC i z) k) +
        ((σ ^ 2 / 2 : ℝ) : ℂ) * (∑ i : Fin d,
          UnitAddTorus.mFourierCoeff (UnitAddTorus.lineDeriv (dC i) (Pi.single i.succ 1)) k) +
        UnitAddTorus.mFourierCoeff (liftToTorus f) k := by
      have hres_eq : resC =
          ((UnitAddTorus.lineDeriv uC (Pi.single 0 1) +
            fun z ↦ ∑ i : Fin d, liftToTorus (v.val i) z * dC i z) +
          (fun z ↦ ((σ ^ 2 / 2 : ℝ) : ℂ) *
            ∑ i : Fin d, UnitAddTorus.lineDeriv (dC i) (Pi.single i.succ 1) z)) +
          liftToTorus f := rfl
      rw [hres_eq, UnitAddTorus.mFourierCoeff_add ((hi1.add hi2).add hi3) hi4,
        UnitAddTorus.mFourierCoeff_add (hi1.add hi2) hi3, UnitAddTorus.mFourierCoeff_add hi1 hi2,
        mFourierCoeff_sum_cont Finset.univ _ (fun i _ ↦ hc_v i),
        show (fun z ↦ ((σ ^ 2 / 2 : ℝ) : ℂ) * ∑ i : Fin d,
          UnitAddTorus.lineDeriv (dC i) (Pi.single i.succ 1) z) =
          ((σ ^ 2 / 2 : ℝ) : ℂ) • fun z ↦ ∑ i : Fin d,
            UnitAddTorus.lineDeriv (dC i) (Pi.single i.succ 1) z from rfl,
        UnitAddTorus.mFourierCoeff_smul, smul_eq_mul,
        mFourierCoeff_sum_cont Finset.univ _ (fun i _ ↦ hc_dd i)]
    have hmul_c (i : Fin d) :
        UnitAddTorus.mFourierCoeff (fun z ↦ liftToTorus (v.val i) z * dC i z) k =
          UnitAddTorus.mFourierCoeff
            ((mulContCLM (velContinuous v i)) (cellDSpaceL0Inv hσ i w)) k := by
      let dCLp : L2ST d := ContinuousMap.toLp 2 volume ℂ
        ⟨dC i, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions (hdC_sm i)⟩
      rw [← hdC_L2 i, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      refine integral_congr_ae ?_
      filter_upwards [mulContCLM_ae (velContinuous v i) dCLp,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume
          ⟨dC i, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions (hdC_sm i)⟩]
        with z hz1 hz2
      change UnitAddTorus.mFourier (-k) z • (liftToTorus (v.val i) z * dC i z) =
        UnitAddTorus.mFourier (-k) z • (mulContCLM (velContinuous v i) dCLp z)
      rw [hz1, velContinuous_apply, hz2]; rfl
    rw [hlin, mFourierCoeff_lineDeriv_single huC_sm 0 k, huC_coeff]
    simp_rw [hmul_c, mFourierCoeff_lineDeriv_single (hdC_sm _) _ k, dC,
      mFourierCoeff_lineDeriv_single huC_sm _ k, huC_coeff]
    by_cases hk : k = 0
    · subst hk
      have h0_adv : (∑ i : Fin d, UnitAddTorus.mFourierCoeff
          ((mulContCLM (velContinuous v i)) (cellDSpaceL0Inv hσ i w)) 0) = 0 := by
        have hm := meanCLM_cellAdvL0Inv v hσ w
        rw [cellAdvL0Inv_apply, map_sum] at hm
        simpa [meanCLM_apply] using hm
      have h0_f : UnitAddTorus.mFourierCoeff (liftToTorus f) 0 = 0 := by
        rw [← ContinuousMap.coe_mk (liftToTorus f)
            (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
              (liftToTorus_mem_smoothFunctions hf_smooth)),
          ← mFourierCoeff_toLp_vol, ← hfLp,
          TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_zero,
          UnitAddTorus.mFourier_zero]
        have hco : (fun z ↦ (1 : C(UnitAddTorus (Fin (d + 1)), ℂ)) z • fLp z) =ᵐ[volume]
            fun z ↦ (f ((spaceTimeEquiv d).symm z) : ℂ) := by
          filter_upwards [hfLp ▸ ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume ⟨liftToTorus f,
            TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
              (liftToTorus_mem_smoothFunctions hf_smooth)⟩] with z hz
          simp [hz, liftToTorus_apply]
        rw [integral_congr_ae hco, ← integral_spaceTime_eq]
        simp only [AddEquiv.symm_apply_apply]
        have hint_f : Integrable f (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]; exact integrable_of_cont_st hf_smooth.continuous
        have hpt : (fun p : SpaceTimeTorus d ↦ (f p : ℂ)) = fun p ↦ Complex.ofRealCLM (f p) := rfl
        rw [hpt, Complex.ofRealCLM.integral_comp_comm (integrable_of_cont_st hf_smooth.continuous),
          Measure.volume_eq_prod, MeasureTheory.integral_prod f hint_f]
        simp [isMeanZeroSpace_iff.mp hf_mean]
      simp [h0_adv, h0_f]
    · have h1 := congrArg (fun g : L2ST d ↦ UnitAddTorus.mFourierCoeff g k) hw_eq
      rw [mFourierCoeff_add_L2, mFourierCoeff_neg_L2, hfLp, mFourierCoeff_toLp_vol] at h1
      dsimp only [ContinuousMap.coe_mk] at h1
      have hsum_L2 (s : Finset (Fin d)) :
          UnitAddTorus.mFourierCoeff
              (∑ i ∈ s, (mulContCLM (velContinuous v i)) (cellDSpaceL0Inv hσ i w) : L2ST d) k =
            ∑ i ∈ s, UnitAddTorus.mFourierCoeff
              ((mulContCLM (velContinuous v i)) (cellDSpaceL0Inv hσ i w)) k := by
        classical
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
          have heq0 :
              (fun z ↦ UnitAddTorus.mFourier (-k) z • ((0 : L2ST d) : _ → ℂ) z) =ᵐ[volume]
                fun _ ↦ (0 : ℂ) :=
            (Lp.coeFn_zero ℂ 2 volume).mono fun z hzz ↦ by
              dsimp only at hzz ⊢; rw [hzz, Pi.zero_apply, smul_zero]
          rw [integral_congr_ae heq0, integral_zero]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, mFourierCoeff_add_L2, ih]
      have h1a : UnitAddTorus.mFourierCoeff (cellAdvL0Inv v hσ w) k =
          ∑ i : Fin d, UnitAddTorus.mFourierCoeff
            ((mulContCLM (velContinuous v i)) (cellDSpaceL0Inv hσ i w)) k := by
        rw [cellAdvL0Inv_apply]; exact hsum_L2 Finset.univ
      have hw_eq2 :
          UnitAddTorus.mFourierCoeff w k = lamSym σ k * UnitAddTorus.mFourierCoeff u k := by
        rw [show u = cellL0Inv hσ w from rfl, mFourierCoeff_cellL0Inv, ← mul_assoc,
          mul_comm (lamSym σ k), lamInvSym_mul_lamSym hσ hk, one_mul]
      rw [h1a, hw_eq2] at h1
      have hlam_eq : (2 * π * I * (k 0 : ℂ)) * UnitAddTorus.mFourierCoeff u k +
          ((σ ^ 2 / 2 : ℝ) : ℂ) * ∑ i : Fin d, (2 * π * I * (k i.succ : ℂ)) *
            ((2 * π * I * (k i.succ : ℂ)) * UnitAddTorus.mFourierCoeff u k) =
          lamSym σ k * UnitAddTorus.mFourierCoeff u k := by
        have hterm (i : Fin d) : (2 * π * I * (k i.succ : ℂ)) *
            ((2 * π * I * (k i.succ : ℂ)) * UnitAddTorus.mFourierCoeff u k) =
            ((-4 * π ^ 2 * (k i.succ : ℝ) ^ 2 : ℝ) : ℂ) *
              UnitAddTorus.mFourierCoeff u k := by
          push_cast
          linear_combination (4 * π ^ 2 * (k i.succ : ℂ) ^ 2 *
            UnitAddTorus.mFourierCoeff u k) * I_sq
        simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum, lamSym_apply]
        rw [← mul_assoc, ← add_mul]; congr 1; push_cast; ring
      linear_combination h1 + hlam_eq
  let uTil := dropFromTorus uC
  have huTil_sm : IsSmoothSpaceTime d uTil := isSmoothSpaceTime_dropFromTorus huC_sm
  refine ⟨uTil, huTil_sm, fun p ↦ ?_⟩
  have hpt := congrArg Complex.re (congrFun hres0 (spaceTimeEquiv d p))
  have h0 : (UnitAddTorus.lineDeriv uC (Pi.single 0 1) (spaceTimeEquiv d p)).re =
      partialTau uTil p := (partialTau_dropFromTorus huC_sm p).symm
  have hi (i : Fin d) : (dC i (spaceTimeEquiv d p)).re = partialSpace i uTil p :=
    (partialSpace_dropFromTorus i huC_sm p).symm
  have hii (i : Fin d) :
      (UnitAddTorus.lineDeriv (dC i) (Pi.single i.succ 1) (spaceTimeEquiv d p)).re =
        partialSpace i (partialSpace i uTil) p := by
    rw [← partialSpace_dropFromTorus i (hdC_sm i) p]
    have heq : dropFromTorus (dC i) = partialSpace i uTil := funext fun q ↦ by
      rw [dropFromTorus_apply]; exact (partialSpace_dropFromTorus i huC_sm q).symm
    rw [heq]
  simp only [resC, Pi.zero_apply, Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul,
    liftToTorus_apply, AddEquiv.symm_apply_apply, Complex.ofReal_re, Complex.zero_re] at hpt
  simp_rw [h0, hi, hii] at hpt
  rw [kolmogorovOp_apply, laplacianSpace_apply]; linarith

/-- Existence of a $C^\infty$ space-time periodic solution $\tilde{u}$ to
$\mathcal{L} \tilde{u} = -f$ for smooth spatial mean-zero $f$ and $\sigma \neq 0$. -/
theorem exists_smooth_kolmogorovOp_eq_neg {d : ℕ} (v : GeneralVelocityField d) {σ : ℝ}
    (hσ : σ ≠ 0) {f : SpaceTimeTorus d → ℝ} (hf_smooth : IsSmoothSpaceTime d f)
    (hf_mean : IsMeanZeroSpace d f) :
    ∃ u : SpaceTimeTorus d → ℝ, IsSmoothSpaceTime d u ∧ ∀ p, kolmogorovOp v σ u p = -f p := by
  obtain ⟨w, hw_eq⟩ := exists_cellL2_sol v hσ hf_smooth hf_mean
  exact cellSol_smooth_of_solve v hσ hf_smooth hf_mean w _ rfl hw_eq

end FredholmAndRegularity

end Papers.arxiv_2106_00953
