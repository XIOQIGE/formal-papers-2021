module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Kohl, Eduardo Corona, Vani Cheruvu,
   Shravan Veerapaneni, "Fast and accurate solvers for simulating Janus particle suspensions in
   Stokes flow", arXiv:2104.14068 (v1), https://arxiv.org/abs/2104.14068. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14068.StokesMoments

import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Smooth-Ball and Eccentric-Annulus Stokes Gauss–Green Conservation Laws

Establishes Gauss–Green flux, net-force, and net-torque conservation theorems for homogeneous
Stokes solutions on smooth balls (`ball_divVec_eq_sphereIntegral`, `netForce_eq_zero_of_ball`,
`netTorque_eq_zero_of_ball`) and eccentric spherical annuli (`eccentricAnnulus`,
`eccentricAnnulus_divVec_eq_sphereIntegrals`, `isHomogeneousStokesOn_eccentricAnnulus_flux_eq`,
`netForce_eq_of_eccentricAnnulus`, `netTorque_eq_of_eccentricAnnulus`), following Section 6.2 of
`arXiv:2104.14068v1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductGeometry InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti
open TauCeti.PDE
open scoped ContDiff Gradient Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private lemma integrable_toSphere_of_continuous_bal {F : Type*} [NormedAddCommGroup F]
    {f : S² → F} (hf : Continuous f) : Integrable f (volume : Measure ℝ³).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_on_sphere_param_bal {F : Type*} [TopologicalSpace F] (c : ℝ³)
    {r : ℝ} (hr : 0 ≤ r) {f : ℝ³ → F} (hf : ContinuousOn f (Metric.sphere c r)) :
    Continuous (fun z : S² ↦ f (c + r • (z : ℝ³))) :=
  hf.comp_continuous (continuous_const.add (continuous_subtype_val.const_smul r)) fun z ↦ by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr, norm_eq_of_mem_sphere z, mul_one]

private lemma setIntegral_eq_zero_of_forall_bal {s : Set ℝ³} (hs : MeasurableSet s)
    {f : ℝ³ → ℝ} (hf : ∀ x ∈ s, f x = 0) : ∫ x in s, f x = 0 := by
  rw [setIntegral_congr_fun hs hf, integral_zero]

private def cross3CLM_bal (v : ℝ³) : ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.toContinuousLinearMap
    { toFun := cross3 v
      map_add' := fun a b ↦ InnerProductGeometry.cross3_add_right v a b
      map_smul' := fun c a ↦ InnerProductGeometry.cross3_smul_right c v a }

private lemma divVec_eq_pointwiseDiv_bal (F : ℝ³ → ℝ³) (x : ℝ³) :
    divVec F x = pointwiseDiv F x := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [divVec_eq_sum_orthonormalBasis b, pointwiseDiv_apply,
    LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [b.coe_toBasis_repr_apply, b.repr_apply_apply, real_inner_comm]; rfl

/-! ### Smooth-Ball and Eccentric-Annulus Stokes Gauss–Green Conservation Laws -/

section StokesGaussGreen

private lemma isHomogeneousStokesOn_rigid_rot (v c : ℝ³) :
    IsHomogeneousStokesOn (univ : Set ℝ³) 1 (fun x ↦ cross3 v (x - c)) 0 ∧
      ∀ x : ℝ³, cauchyStress 1 (fun y ↦ cross3 v (y - c)) 0 x = 0 := by
  let L : ℝ³ →L[ℝ] ℝ³ := cross3CLM_bal v
  have hdivL : ∀ x : ℝ³, pointwiseDiv (fun y ↦ L (y - c)) x = 0 := fun x ↦ by
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    have hfd : HasFDerivAt (fun y ↦ L (y - c)) L x := by
      have heq : (fun y ↦ L (y - c)) = fun y ↦ L y - L c := funext fun y ↦ map_sub L y c
      rw [heq]; exact L.hasFDerivAt.sub_const (L c)
    rw [pointwiseDiv_apply, hfd.fderiv, LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      b.coe_toBasis_repr_apply, b.repr_apply_apply, Fin.sum_univ_three]
    dsimp only [b, L, cross3CLM_bal]
    simp [InnerProductGeometry.cross3_def, crossProduct,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have hskew : L.adjoint = -L := by
    ext x i
    have hin : ⟪EuclideanSpace.single i (1 : ℝ), L.adjoint x⟫_ℝ =
        ⟪EuclideanSpace.single i (1 : ℝ), (-L) x⟫_ℝ := by
      have h1 : ⟪EuclideanSpace.single i (1 : ℝ), L.adjoint x⟫_ℝ =
          ⟪L (EuclideanSpace.single i 1), x⟫_ℝ :=
        ContinuousLinearMap.adjoint_inner_right L _ _
      have h2 : ⟪L (EuclideanSpace.single i (1 : ℝ)), x⟫_ℝ =
          -⟪EuclideanSpace.single i 1, L x⟫_ℝ := by
        change ⟪cross3 v (EuclideanSpace.single i 1), x⟫_ℝ =
          -⟪EuclideanSpace.single i 1, cross3 v x⟫_ℝ
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
        fin_cases i <;>
          simp [InnerProductGeometry.cross3_def, crossProduct] <;>
          ring
      rw [h1, h2]
      change -⟪EuclideanSpace.single i (1 : ℝ), cross3 v x⟫_ℝ =
        ⟪EuclideanSpace.single i (1 : ℝ), -cross3 v x⟫_ℝ
      exact (inner_neg_right _ _).symm
    simpa [EuclideanSpace.inner_single_left] using hin
  have hcd : ContDiff ℝ ∞ (fun x ↦ L (x - c)) :=
    L.contDiff.comp (contDiff_id.sub contDiff_const)
  have hlap0 : ∀ x : ℝ³, Δ (fun y ↦ L (y - c)) x = 0 := fun x ↦ by
    have heq : (fun y ↦ L (y - c)) = fun y ↦ L y - L c := funext fun y ↦ map_sub L y c
    have hfd_ev : fderiv ℝ (fun y ↦ L (y - c)) =ᶠ[𝓝 x] fun _ ↦ L := Filter.Eventually.of_forall
      fun y ↦ by rw [heq]; exact (L.hasFDerivAt.sub_const (L c)).fderiv
    rw [TauCeti.laplacian_eq_traceL, hfd_ev.fderiv_eq, fderiv_const_apply]; simp
  refine ⟨isHomogeneousStokesOn_iff.mpr (isClassicalStokesSolutionOn_iff.mpr
    ⟨hcd.contDiffOn.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞), differentiableOn_const 0,
      fun x _ ↦ hdivL x, fun x _ ↦ by
        rw [stokesResidual_def, one_smul, show Δ (fun x ↦ cross3 v (x - c)) x = 0 from hlap0 x,
          neg_zero, zero_add]
        change ∇ (fun _ : ℝ³ ↦ (0 : ℝ)) x = 0; simp [gradient]⟩),
    fun x ↦ ?_⟩
  have hfd : fderiv ℝ (fun y ↦ L (y - c)) x = L := by
    have heq : (fun y ↦ L (y - c)) = fun y ↦ L y - L c := funext fun y ↦ map_sub L y c
    rw [heq]; exact (L.hasFDerivAt.sub_const (L c)).fderiv
  change cauchyStress 1 (fun y ↦ L (y - c)) 0 x = 0
  rw [cauchyStress_def, one_smul, hfd, hskew, add_neg_cancel]
  simp

/-- Gauss–Green divergence theorem on a ball `Metric.ball x₀ R`. -/
theorem ball_divVec_eq_sphereIntegral {x₀ : ℝ³} {R : ℝ} (hR : 0 < R)
    {U : Set ℝ³} (hU : IsOpen U) (hsub : Metric.closedBall x₀ R ⊆ U)
    {F : ℝ³ → ℝ³} (hF : ContDiffOn ℝ 1 F U) :
    ∫ x in Metric.ball x₀ R, divVec F x =
      sphereIntegral x₀ R (fun x ↦ ⟪F x, particleNormal x₀ R x⟫_ℝ) := by
  have hD := TauCeti.PDE.isSmoothBoundedDomain_ball x₀ hR
  have hcl : closure (Metric.ball x₀ R) = Metric.closedBall x₀ R := closure_ball x₀ hR.ne'
  obtain ⟨G, hG_cd, -, -, -, hG_ev⟩ :=
    hF.exists_contDiff_eventuallyEq_on_isCompact hD.isCompact_closure hU (hcl ▸ hsub)
  let dFun : ℝ³ → ℝ := fun x ↦ (R ^ 2 - ‖x - x₀‖ ^ 2) / (2 * R)
  have hd_cd : ContDiff ℝ ∞ dFun :=
    (contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).div_const _
  have hd_pos : ∀ x ∈ Metric.ball x₀ R, 0 < dFun x := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    dsimp [dFun]; exact div_pos (by nlinarith [norm_nonneg (x - x₀)]) (by positivity)
  have hd_zero : ∀ x ∈ frontier (Metric.ball x₀ R), dFun x = 0 := fun x hx ↦ by
    rw [frontier_ball x₀ hR.ne', Metric.mem_sphere, dist_eq_norm] at hx
    dsimp [dFun]; rw [hx, sub_self, zero_div]
  have hd_grad : ∀ x : ℝ³, gradient dFun x = -(R⁻¹ • (x - x₀)) := fun x ↦ by
    have hgn : HasFDerivAt (fun y : ℝ³ ↦ ‖y - x₀‖ ^ 2) (toDual ℝ ℝ³ ((2 : ℝ) • (x - x₀))) x :=
      (TauCeti.hasGradientAt_norm_sq_sub x₀ x).hasFDerivAt
    have hnum : HasFDerivAt (fun y : ℝ³ ↦ R ^ 2 - ‖y - x₀‖ ^ 2)
        (-(toDual ℝ ℝ³ ((2 : ℝ) • (x - x₀)))) x :=
      (((hasFDerivAt_const (𝕜 := ℝ) (R ^ 2) x).sub hgn).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (by rw [zero_sub])
    have hfd : HasFDerivAt dFun (toDual ℝ ℝ³ (-(R⁻¹ • (x - x₀)))) x := by
      refine ((hnum.const_smul (2 * R)⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by dsimp [dFun]; ring)).congr_fderiv ?_
      ext w
      simp only [smul_apply, neg_apply, toDual_apply_apply, smul_eq_mul,
        real_inner_smul_left, inner_neg_left]
      field_simp [hR.ne']
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hd_grad1 : ∀ x ∈ frontier (Metric.ball x₀ R), ‖gradient dFun x‖ = 1 := fun x hx ↦ by
    rw [frontier_ball x₀ hR.ne', Metric.mem_sphere, dist_eq_norm] at hx
    rw [hd_grad x, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hx,
      inv_mul_cancel₀ hR.ne']
  have hgg := TauCeti.PDE.gaussGreen_smoothDomain (by decide : 2 ≤ 3) hD hd_cd hd_pos hd_zero
    hd_grad1 hG_cd
  have hdiv : ∫ x in Metric.ball x₀ R, divVec F x = ∫ x in Metric.ball x₀ R, divVec G x := by
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
    have hFd := (hF.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds (hsub (Metric.ball_subset_closedBall hx)))
    rw [divVec_eq_sum_single hFd, divVec_eq_sum_single (hG_cd.differentiable (by simp) x)]
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg (fun L : ℝ³ →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
        ((hG_ev x (subset_closure hx)).symm.fun_comp (fun v : ℝ³ ↦ v i)).fderiv_eq
  rw [hdiv, hgg, surfaceMeasure_def, frontier_ball x₀ hR.ne', ← integral_neg]
  have hbd : ∀ x ∈ Metric.sphere x₀ R,
      -(⟪G x, gradient dFun x⟫_ℝ) = ⟪F x, particleNormal x₀ R x⟫_ℝ := fun x hx ↦ by
    have hxcl : x ∈ closure (Metric.ball x₀ R) := by
      rw [hcl]; exact Metric.sphere_subset_closedBall hx
    rw [(hG_ev x hxcl).eq_of_nhds, hd_grad x, inner_neg_right, neg_neg, particleNormal_def]
  rw [setIntegral_congr_fun isClosed_sphere.measurableSet hbd,
    TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one 2 x₀ hR, sphereIntegral_def]
  congr 1
  have hmeas := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := ℝ³)
  rw [show Module.finrank ℝ ℝ³ - 1 = 2 by simp] at hmeas
  rw [hmeas, (MeasurableEmbedding.subtype_coe
    (isClosed_sphere (x := (0 : ℝ³)) (ε := 1)).measurableSet).integral_map]

/-- Flux conservation on a ball: any Stokes solution smooth on `closedBall x₀ R` has zero boundary
flux across `S(x₀, R)`. -/
theorem isHomogeneousStokesOn_ball_flux_eq_zero {x₀ : ℝ³} {R : ℝ} (hR : 0 < R)
    {U : Set ℝ³} (hU : IsOpen U) (hsub : Metric.closedBall x₀ R ⊆ U)
    {u : ℝ³ → ℝ³} {p : ℝ³ → ℝ} (hst : IsHomogeneousStokesOn U 1 u p) :
    sphereIntegral x₀ R (fun x ↦ ⟪u x, particleNormal x₀ R x⟫_ℝ) = 0 := by
  have hst' := isHomogeneousStokesOn_iff.mp hst
  rw [← ball_divVec_eq_sphereIntegral hR hU hsub (hst'.contDiffOn_vel.of_le (by simp))]
  exact setIntegral_eq_zero_of_forall_bal Metric.isOpen_ball.measurableSet fun x hx ↦ by
    rw [divVec_eq_pointwiseDiv_bal]
    exact hst'.pointwiseDiv_eq_zero (hsub (Metric.ball_subset_closedBall hx))

private lemma sphereIntegral_inner_eq_inner_sphereIntegral (r₀ : ℝ) (v : ℝ³)
    {f : S² → ℝ³} {g : S² → ℝ} (hf : Continuous f) (hpt : ∀ z : S², g z = ⟪v, f z⟫_ℝ) :
    r₀ ^ 2 * ∫ z : S², g z ∂(volume : Measure ℝ³).toSphere =
      ⟪r₀ ^ 2 • ∫ z : S², f z ∂(volume : Measure ℝ³).toSphere, v⟫_ℝ := by
  have hint := integrable_toSphere_of_continuous_bal hf
  have hcomm := ((innerSL ℝ v).integral_comp_comm hint).symm
  simp only [innerSL_apply_apply] at hcomm
  rw [real_inner_smul_left]
  conv_rhs => rw [real_inner_comm, hcomm]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ hpt z)

/-- Force balance on a ball: any Stokes solution smooth on `closedBall x₀ R` exerts zero net
force across `S(x₀, R)`. -/
theorem netForce_eq_zero_of_ball {x₀ : ℝ³} {R : ℝ} (hR : 0 < R)
    {U : Set ℝ³} (hU : IsOpen U) (hsub : Metric.closedBall x₀ R ⊆ U)
    {u : ℝ³ → ℝ³} {p : ℝ³ → ℝ} (hst : IsHomogeneousStokesOn U 1 u p) :
    netForce (cauchyStress 1 u p) x₀ R = 0 := by
  have hst' := isHomogeneousStokesOn_iff.mp hst
  have hσ_cd := contDiffOn_cauchyStress_op hU hst
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_zero_left]
  have hgg := ball_divVec_eq_sphereIntegral hR hU hsub
    (hσ_cd.clm_apply (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ³ ↦ v) U))
  have hdiv : ∫ x in Metric.ball x₀ R, divVec (fun y ↦ cauchyStress 1 u p y v) x = 0 :=
    setIntegral_eq_zero_of_forall_bal Metric.isOpen_ball.measurableSet fun x hx ↦ by
      have hxU := hsub (Metric.ball_subset_closedBall hx)
      exact divVec_cauchyStress_const_eq_zero v
        ((hst'.contDiffOn_vel x hxU).contDiffAt (hU.mem_nhds hxU))
        (hst'.differentiableOn_press.differentiableAt (hU.mem_nhds hxU))
        (Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy ↦ hst'.pointwiseDiv_eq_zero hy)
        (hst'.stokesResidual_eq hxU)
  have hsph : sphereIntegral x₀ R (fun x ↦ ⟪cauchyStress 1 u p x v, particleNormal x₀ R x⟫_ℝ) =
      ⟪netForce (cauchyStress 1 u p) x₀ R, v⟫_ℝ := by
    rw [netForce_def, sphereIntegral_def, sphereIntegral_def, smul_eq_mul]
    have hcont : Continuous fun z : S² ↦
        cauchyStress 1 u p (x₀ + R • (z : ℝ³)) (particleNormal x₀ R (x₀ + R • (z : ℝ³))) :=
      (continuous_on_sphere_param_bal x₀ hR.le
        (hσ_cd.continuousOn.mono fun x hx ↦ hsub (Metric.sphere_subset_closedBall hx))).clm_apply
        (by simp_rw [particleNormal_def, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR.ne',
              one_smul]; exact continuous_subtype_val)
    exact sphereIntegral_inner_eq_inner_sphereIntegral R v hcont fun z ↦ by
      rw [inner_cauchyStress_eq]
  linarith [hgg, hdiv, hsph]

/-- Torque balance on a ball: any Stokes solution smooth on `closedBall x₀ R` exerts zero net
torque about `x₀` across `S(x₀, R)`. -/
theorem netTorque_eq_zero_of_ball {x₀ : ℝ³} {R : ℝ} (hR : 0 < R)
    {U : Set ℝ³} (hU : IsOpen U) (hsub : Metric.closedBall x₀ R ⊆ U)
    {u : ℝ³ → ℝ³} {p : ℝ³ → ℝ} (hst : IsHomogeneousStokesOn U 1 u p) :
    netTorque (cauchyStress 1 u p) x₀ R = 0 := by
  have hst' := isHomogeneousStokesOn_iff.mp hst
  have hσ_cd := contDiffOn_cauchyStress_op hU hst
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_zero_left]
  obtain ⟨hst2, hσ2⟩ := isHomogeneousStokesOn_rigid_rot v x₀
  have hst2' := isHomogeneousStokesOn_iff.mp hst2
  have hu2_cd : ContDiffOn ℝ 1 (fun y ↦ cross3 v (y - x₀)) U :=
    (hst2'.contDiffOn_vel.mono (subset_univ _)).of_le (by simp)
  have hgg := ball_divVec_eq_sphereIntegral hR hU hsub (hσ_cd.clm_apply hu2_cd)
  have hdiv : ∫ x in Metric.ball x₀ R,
      divVec (fun y ↦ cauchyStress 1 u p y (cross3 v (y - x₀))) x = 0 :=
    setIntegral_eq_zero_of_forall_bal Metric.isOpen_ball.measurableSet fun x hx ↦ by
      have hxU := hsub (Metric.ball_subset_closedBall hx)
      have hrec := pointwise_lorentz_reciprocity
        ((hst'.contDiffOn_vel x hxU).contDiffAt (hU.mem_nhds hxU))
        ((hst2'.contDiffOn_vel x (mem_univ x)).contDiffAt (isOpen_univ.mem_nhds (mem_univ x)))
        (hst'.differentiableOn_press.differentiableAt (hU.mem_nhds hxU))
        (hst2'.differentiableOn_press.differentiableAt univ_mem)
        (Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy ↦ hst'.pointwiseDiv_eq_zero hy)
        (Filter.eventually_of_mem univ_mem fun y _ ↦ hst2'.pointwiseDiv_eq_zero (mem_univ y))
        (hst'.stokesResidual_eq hxU) (hst2'.stokesResidual_eq (mem_univ x))
      simpa [hσ2] using hrec
  have hsph : sphereIntegral x₀ R
        (fun x ↦ ⟪cauchyStress 1 u p x (cross3 v (x - x₀)), particleNormal x₀ R x⟫_ℝ) =
      ⟪netTorque (cauchyStress 1 u p) x₀ R, v⟫_ℝ := by
    rw [netTorque_def, sphereIntegral_def, sphereIntegral_def, smul_eq_mul]
    simp_rw [add_sub_cancel_left]
    have hcont : Continuous fun z : S² ↦
        cross3 (R • (z : ℝ³))
          (cauchyStress 1 u p (x₀ + R • (z : ℝ³)) (particleNormal x₀ R (x₀ + R • (z : ℝ³)))) := by
      have hσz : Continuous fun z : S² ↦
          cauchyStress 1 u p (x₀ + R • (z : ℝ³)) (particleNormal x₀ R (x₀ + R • (z : ℝ³))) :=
        (continuous_on_sphere_param_bal x₀ hR.le
          (hσ_cd.continuousOn.mono fun x hx ↦ hsub (Metric.sphere_subset_closedBall hx))).clm_apply
          (by simp_rw [particleNormal_def, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR.ne',
                one_smul]; exact continuous_subtype_val)
      have hsub_cont : Continuous fun z : S² ↦ (R • (z : ℝ³)) :=
        continuous_subtype_val.const_smul R
      have heq : (fun z : S² ↦ cross3 (R • (z : ℝ³))
          (cauchyStress 1 u p (x₀ + R • (z : ℝ³))
            (particleNormal x₀ R (x₀ + R • (z : ℝ³))))) =
          fun z : S² ↦ WithLp.toLp 2 (crossProduct (R • (z : ℝ³)).ofLp
            (cauchyStress 1 u p (x₀ + R • (z : ℝ³))
              (particleNormal x₀ R (x₀ + R • (z : ℝ³)))).ofLp) :=
        funext fun z ↦ InnerProductGeometry.cross3_def _ _
      rw [heq]; fun_prop
    exact sphereIntegral_inner_eq_inner_sphereIntegral R v hcont fun z ↦ by
      rw [inner_cauchyStress_eq, inner_cross3_swap]
  linarith [hgg, hdiv, hsph]

/-- Off-center spherical shell annulus `{x : ℝ³ | R₁ < ‖x - y‖ ∧ ‖x - c‖ < R₂}`. -/
def eccentricAnnulus (y : ℝ³) (R₁ : ℝ) (c : ℝ³) (R₂ : ℝ) : Set ℝ³ :=
  {x : ℝ³ | R₁ < ‖x - y‖ ∧ ‖x - c‖ < R₂}

theorem eccentricAnnulus_def (y : ℝ³) (R₁ : ℝ) (c : ℝ³) (R₂ : ℝ) :
    eccentricAnnulus y R₁ c R₂ = {x : ℝ³ | R₁ < ‖x - y‖ ∧ ‖x - c‖ < R₂} := by
  rw [eccentricAnnulus]

theorem isOpen_eccentricAnnulus (y : ℝ³) (R₁ : ℝ) (c : ℝ³) (R₂ : ℝ) :
    IsOpen (eccentricAnnulus y R₁ c R₂) := by
  rw [eccentricAnnulus_def]
  exact (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

theorem closure_eccentricAnnulus {y c : ℝ³} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hsep : ‖y - c‖ + R₁ < R₂) :
    closure (eccentricAnnulus y R₁ c R₂) = {x : ℝ³ | R₁ ≤ ‖x - y‖ ∧ ‖x - c‖ ≤ R₂} := by
  refine Subset.antisymm (closure_minimal (fun x hx ↦ by
    rw [eccentricAnnulus_def] at hx; exact ⟨hx.1.le, hx.2.le⟩)
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))) fun x hx ↦ ?_
  by_cases hx_in : x ∈ eccentricAnnulus y R₁ c R₂
  · exact subset_closure hx_in
  · rw [eccentricAnnulus_def, mem_ofPred_eq, not_and] at hx_in
    rw [Metric.mem_closure_iff]; intro ε hε
    by_cases h1 : R₁ = ‖x - y‖
    · have hxc : ‖x - c‖ < R₂ := by
        have ht := norm_sub_le_norm_sub_add_norm_sub x y c
        linarith
      let u : ℝ³ := R₁⁻¹ • (x - y)
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₁.le), ← h1, inv_mul_cancel₀ hR₁.ne']
      let t : ℝ := min (ε / 2) ((R₂ - ‖x - c‖) / 2)
      have ht : 0 < t := lt_min (half_pos hε) (half_pos (sub_pos.mpr hxc))
      refine ⟨x + t • u, ?_, ?_⟩
      · rw [eccentricAnnulus_def, mem_ofPred_eq]
        have hy_n : ‖(x + t • u) - y‖ = R₁ + t := by
          rw [show (x + t • u) - y = (R₁ + t) • u by
            rw [add_sub_right_comm, add_smul]; congr 1
            simp [u, smul_smul, mul_inv_cancel₀ hR₁.ne'], norm_smul,
            Real.norm_of_nonneg (by positivity), hu, mul_one]
        have hc_n : ‖(x + t • u) - c‖ ≤ ‖x - c‖ + t := by
          simpa [add_sub_right_comm, norm_smul, Real.norm_of_nonneg ht.le, hu, mul_one] using
            norm_add_le (x - c) (t • u)
        exact ⟨by linarith [hy_n, ht],
          by linarith [hc_n, min_le_right (ε / 2) ((R₂ - ‖x - c‖) / 2)]⟩
      · rw [dist_eq_norm, show x - (x + t • u) = -(t • u) by abel, norm_neg, norm_smul,
          Real.norm_of_nonneg ht.le, hu, mul_one]
        linarith [min_le_left (ε / 2) ((R₂ - ‖x - c‖) / 2)]
    · have h2 : ‖x - c‖ = R₂ :=
        le_antisymm hx.2 (not_lt.mp (hx_in (lt_of_le_of_ne hx.1 h1)))
      have hxy : R₁ < ‖x - y‖ := by
        have ht := norm_sub_le_norm_sub_add_norm_sub c y x
        rw [norm_sub_rev c y, norm_sub_rev c x, norm_sub_rev y x] at ht
        linarith
      have hR₂ : 0 < R₂ := by linarith [norm_nonneg (y - c)]
      let u : ℝ³ := R₂⁻¹ • (x - c)
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₂.le), h2, inv_mul_cancel₀ hR₂.ne']
      let t : ℝ := min (ε / 2) (min (R₂ / 2) ((‖x - y‖ - R₁) / 2))
      have ht : 0 < t := lt_min (half_pos hε) (lt_min (half_pos hR₂) (half_pos (sub_pos.mpr hxy)))
      refine ⟨x - t • u, ?_, ?_⟩
      · rw [eccentricAnnulus_def, mem_ofPred_eq]
        have hc_n : ‖(x - t • u) - c‖ = R₂ - t := by
          rw [show (x - t • u) - c = (R₂ - t) • u by
            rw [sub_right_comm, sub_smul]; congr 1
            simp [u, smul_smul, mul_inv_cancel₀ hR₂.ne'], norm_smul,
            Real.norm_of_nonneg (by
              linarith [min_le_right (ε / 2) (min (R₂ / 2) ((‖x - y‖ - R₁) / 2)),
                min_le_left (R₂ / 2) ((‖x - y‖ - R₁) / 2)]), hu, mul_one]
        have hy_n : ‖x - y‖ - t ≤ ‖(x - t • u) - y‖ := by
          have ht1 : ‖x - y‖ ≤ ‖(x - t • u) - y‖ + ‖t • u‖ := by
            simpa only [show ((x - t • u) - y) + t • u = x - y by abel] using
              norm_add_le ((x - t • u) - y) (t • u)
          rw [norm_smul, Real.norm_of_nonneg ht.le, hu, mul_one] at ht1
          linarith
        exact ⟨by linarith [hy_n, min_le_right (ε / 2) (min (R₂ / 2) ((‖x - y‖ - R₁) / 2)),
            min_le_right (R₂ / 2) ((‖x - y‖ - R₁) / 2)], by linarith [hc_n, ht]⟩
      · rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht.le, hu, mul_one]
        linarith [min_le_left (ε / 2) (min (R₂ / 2) ((‖x - y‖ - R₁) / 2))]

theorem frontier_eccentricAnnulus {y c : ℝ³} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hsep : ‖y - c‖ + R₁ < R₂) :
    frontier (eccentricAnnulus y R₁ c R₂) = Metric.sphere y R₁ ∪ Metric.sphere c R₂ := by
  rw [frontier, closure_eccentricAnnulus hR₁ hsep, (isOpen_eccentricAnnulus y R₁ c R₂).interior_eq,
    eccentricAnnulus_def]
  ext x; simp only [Set.mem_sdiff, mem_union, Metric.mem_sphere, dist_eq_norm]
  refine ⟨fun ⟨⟨h1, h2⟩, hn⟩ ↦ by_contra fun hne ↦ by
    push Not at hne; exact hn ⟨lt_of_le_of_ne h1 (Ne.symm hne.1), lt_of_le_of_ne h2 hne.2⟩, ?_⟩
  rintro (h | h)
  · have ht := norm_sub_le_norm_sub_add_norm_sub x y c
    exact ⟨⟨h.symm.le, by linarith⟩, fun ⟨hlt, _⟩ ↦ by linarith⟩
  · have ht := norm_sub_le_norm_sub_add_norm_sub c y x
    rw [norm_sub_rev c y, norm_sub_rev c x, norm_sub_rev y x] at ht
    exact ⟨⟨by linarith, h.le⟩, fun ⟨_, hlt⟩ ↦ by linarith⟩

theorem isSmoothBoundedDomain_eccentricAnnulus {y c : ℝ³} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hsep : ‖y - c‖ + R₁ < R₂) :
    IsSmoothBoundedDomain (eccentricAnnulus y R₁ c R₂) := by
  have hR₂ : 0 < R₂ := by linarith [norm_nonneg (y - c)]
  let φ : ℝ³ → ℝ := fun x ↦ (‖x - y‖ ^ 2 - R₁ ^ 2) * (‖x - c‖ ^ 2 - R₂ ^ 2)
  have hsub : eccentricAnnulus y R₁ c R₂ = {x | φ x < 0} := by
    ext x; rw [eccentricAnnulus_def, mem_ofPred_eq, mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2⟩ ↦ mul_neg_of_pos_of_neg
        (by nlinarith [norm_nonneg (x - y)]) (by nlinarith [norm_nonneg (x - c)]), fun h ↦ ?_⟩
    rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by nlinarith [norm_nonneg (x - y)], by nlinarith [norm_nonneg (x - c)]⟩
    · have ht1 : ‖x - y‖ < R₁ := by nlinarith [norm_nonneg (x - y)]
      have ht2 : R₂ < ‖x - c‖ := by nlinarith [norm_nonneg (x - c)]
      linarith [norm_sub_le_norm_sub_add_norm_sub x y c]
  have hbdd : Bornology.IsBounded (eccentricAnnulus y R₁ c R₂) :=
    (Metric.isBounded_ball (x := c) (r := R₂)).subset fun x hx ↦ by
      rw [eccentricAnnulus_def] at hx; simpa [Metric.mem_ball, dist_eq_norm] using hx.2
  rw [hsub]
  refine isSmoothBoundedDomain_of_sublevel (hsub ▸ hbdd)
    ((((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const).mul
      (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const))
    fun x hx ↦ ?_
  have hgn1 : HasFDerivAt (fun z : ℝ³ ↦ ‖z - y‖ ^ 2) (toDual ℝ ℝ³ ((2 : ℝ) • (x - y))) x :=
    (TauCeti.hasGradientAt_norm_sq_sub y x).hasFDerivAt
  have hgn2 : HasFDerivAt (fun z : ℝ³ ↦ ‖z - c‖ ^ 2) (toDual ℝ ℝ³ ((2 : ℝ) • (x - c))) x :=
    (TauCeti.hasGradientAt_norm_sq_sub c x).hasFDerivAt
  have hgp : gradient φ x =
      (2 * (‖x - c‖ ^ 2 - R₂ ^ 2)) • (x - y) + (2 * (‖x - y‖ ^ 2 - R₁ ^ 2)) • (x - c) := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr
      (((hgn1.sub (hasFDerivAt_const (R₁ ^ 2) x)).mul
        (hgn2.sub (hasFDerivAt_const (R₂ ^ 2) x))).congr_fderiv ?_)).gradient
    ext w
    simp only [add_apply, sub_apply, zero_apply, Pi.sub_apply, smul_apply, toDual_apply_apply,
      inner_add_left, real_inner_smul_left]
    ring
  rw [hgp]
  rcases mul_eq_zero.mp hx with h0 | h0
  · have hxy : ‖x - y‖ = R₁ :=
      sq_eq_sq₀ (norm_nonneg _) hR₁.le |>.mp (sub_eq_zero.mp h0)
    have hxc : ‖x - c‖ < R₂ := by linarith [norm_sub_le_norm_sub_add_norm_sub x y c]
    have hneq : ‖x - c‖ ^ 2 - R₂ ^ 2 ≠ 0 := by nlinarith [norm_nonneg (x - c)]
    rw [h0, mul_zero, zero_smul, add_zero]
    exact smul_ne_zero (mul_ne_zero two_ne_zero hneq) (norm_ne_zero_iff.mp (hxy ▸ hR₁.ne'))
  · have hxc : ‖x - c‖ = R₂ :=
      sq_eq_sq₀ (norm_nonneg _) hR₂.le |>.mp (sub_eq_zero.mp h0)
    have ht := norm_sub_le_norm_sub_add_norm_sub c y x
    rw [norm_sub_rev c y, norm_sub_rev c x, norm_sub_rev y x] at ht
    have hxy : R₁ < ‖x - y‖ := by linarith
    have hneq : ‖x - y‖ ^ 2 - R₁ ^ 2 ≠ 0 := by nlinarith [norm_nonneg (x - y)]
    rw [h0, mul_zero, zero_smul, zero_add]
    exact smul_ne_zero (mul_ne_zero two_ne_zero hneq) (norm_ne_zero_iff.mp (hxc ▸ hR₂.ne'))

private lemma integral_restrict_union_spheres_bal (y : ℝ³) {R₁ : ℝ} (hR₁ : 0 < R₁)
    (c : ℝ³) {R₂ : ℝ} (hsep : ‖y - c‖ + R₁ < R₂) (g : ℝ³ → ℝ) (hg : Continuous g) :
    ∫ x in Metric.sphere y R₁ ∪ Metric.sphere c R₂, g x ∂(μHE[2] : Measure ℝ³) =
      sphereIntegral y R₁ g + sphereIntegral c R₂ g := by
  have hR₂ : 0 < R₂ := by linarith [norm_nonneg (y - c)]
  have hdisj : Disjoint (Metric.sphere y R₁) (Metric.sphere c R₂) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by
      rw [Metric.mem_sphere, dist_eq_norm] at h1 h2
      linarith [norm_sub_le_norm_sub_add_norm_sub x y c]
  have hI : ∀ x₀ r₀, 0 < r₀ →
      IntegrableOn g (Metric.sphere x₀ r₀) (μHE[2] : Measure ℝ³) := fun x₀ r₀ hr₀ ↦ by
    have hfin : (μHE[2] : Measure ℝ³) (Metric.sphere x₀ r₀) < ⊤ := by
      have h := TauCeti.euclideanHausdorffMeasure_sphere x₀ hr₀
      rw [show Module.finrank ℝ ℝ³ - 1 = 2 by simp] at h; rw [h]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) Metric.isBounded_ball.measure_lt_top)
        (ENNReal.pow_lt_top ENNReal.coe_lt_top)
    have hfm : IsFiniteMeasure ((μHE[2] : Measure ℝ³).restrict (Metric.sphere x₀ r₀)) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hfin⟩
    obtain ⟨B, hB⟩ := (isCompact_sphere x₀ r₀).exists_bound_of_continuousOn hg.continuousOn
    exact Integrable.of_bound
      (hg.continuousOn.aestronglyMeasurable isClosed_sphere.measurableSet) B
      (by filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with x hx; exact hB x hx)
  rw [setIntegral_union hdisj isClosed_sphere.measurableSet (hI y R₁ hR₁) (hI c R₂ hR₂)]
  have hbd : ∀ x₀ r₀, 0 < r₀ →
      ∫ x in Metric.sphere x₀ r₀, g x ∂(μHE[2] : Measure ℝ³) = sphereIntegral x₀ r₀ g :=
    fun x₀ r₀ hr₀ ↦ by
      rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one 2 x₀ hr₀,
        sphereIntegral_def]
      congr 1
      have hmeas := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := ℝ³)
      rw [show Module.finrank ℝ ℝ³ - 1 = 2 by simp] at hmeas
      rw [hmeas, (MeasurableEmbedding.subtype_coe
        (isClosed_sphere (x := (0 : ℝ³)) (ε := 1)).measurableSet).integral_map]
  rw [hbd y R₁ hR₁, hbd c R₂ hR₂]

/-- Gauss–Green divergence theorem on an eccentric annulus `R₁ < ‖x - y‖ ∧ ‖x - c‖ < R₂`. -/
theorem eccentricAnnulus_divVec_eq_sphereIntegrals {y c : ℝ³} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hsep : ‖y - c‖ + R₁ < R₂) {U : Set ℝ³} (hU : IsOpen U)
    (hsub : closure (eccentricAnnulus y R₁ c R₂) ⊆ U) {F : ℝ³ → ℝ³} (hF : ContDiffOn ℝ 1 F U) :
    ∫ x in eccentricAnnulus y R₁ c R₂, divVec F x =
      sphereIntegral y R₁ (fun x ↦ -⟪F x, particleNormal y R₁ x⟫_ℝ) +
        sphereIntegral c R₂ (fun x ↦ ⟪F x, particleNormal c R₂ x⟫_ℝ) := by
  have hD := isSmoothBoundedDomain_eccentricAnnulus hR₁ hsep
  have hR₂ : 0 < R₂ := by linarith [norm_nonneg (y - c)]
  obtain ⟨dFun, hd_cd, hd_pos, hd_zero, _, hd_grad⟩ :=
    TauCeti.PDE.exists_globalSmoothDefiningFunction (by decide : 2 ≤ 3) hD
  obtain ⟨G, hG_cd, -, -, -, hG_ev⟩ :=
    hF.exists_contDiff_eventuallyEq_on_isCompact hD.isCompact_closure hU hsub
  have hgg := TauCeti.PDE.gaussGreen_smoothDomain (by decide : 2 ≤ 3) hD hd_cd hd_pos hd_zero
    (fun x hx ↦ (hd_grad x hx).1) hG_cd
  have hdiv : ∫ x in eccentricAnnulus y R₁ c R₂, divVec F x =
      ∫ x in eccentricAnnulus y R₁ c R₂, divVec G x := by
    refine setIntegral_congr_fun (isOpen_eccentricAnnulus y R₁ c R₂).measurableSet fun x hx ↦ ?_
    have hFd := (hF.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds (hsub (subset_closure hx)))
    rw [divVec_eq_sum_single hFd, divVec_eq_sum_single (hG_cd.differentiable (by simp) x)]
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg (fun L : ℝ³ →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
        ((hG_ev x (subset_closure hx)).symm.fun_comp (fun v : ℝ³ ↦ v i)).fderiv_eq
  let g : ℝ³ → ℝ := fun x ↦ -(⟪G x, gradient dFun x⟫_ℝ)
  have hg_cont : Continuous g := (hG_cd.continuous.inner
    ((InnerProductSpace.toDual ℝ ℝ³).symm.continuous.comp (hd_cd.continuous_fderiv (by simp)))).neg
  rw [hdiv, hgg, surfaceMeasure_def, frontier_eccentricAnnulus hR₁ hsep, ← integral_neg]
  change ∫ x in Metric.sphere y R₁ ∪ Metric.sphere c R₂, g x ∂(μHE[2] : Measure ℝ³) = _
  rw [integral_restrict_union_spheres_bal y hR₁ c hsep g hg_cont]
  have hinner : sphereIntegral y R₁ g =
      sphereIntegral y R₁ (fun x ↦ -⟪F x, particleNormal y R₁ x⟫_ℝ) := by
    rw [sphereIntegral_def, sphereIntegral_def]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    let x := y + R₁ • (z : ℝ³)
    have hxs : x ∈ Metric.sphere y R₁ := by
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hR₁.le, norm_eq_of_mem_sphere z, mul_one]
    have hxfr : x ∈ frontier (eccentricAnnulus y R₁ c R₂) := by
      rw [frontier_eccentricAnnulus hR₁ hsep]; exact Or.inl hxs
    have hxn : ‖x - y‖ = R₁ := by simpa [Metric.mem_sphere, dist_eq_norm] using hxs
    let δ : ℝ := (R₂ - (‖y - c‖ + R₁)) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hsep)
    let ψ : ℝ³ → ℝ := fun w ↦ R₁ ^ 2 - ‖w - y‖ ^ 2
    have hψ : ContDiff ℝ ∞ ψ :=
      contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
    have hgradψ : gradient ψ x = -((2 : ℝ) • (x - y)) := by
      have hg := hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub y x)
      exact (hasGradientAt_iff_hasFDerivAt.mpr (by
        rw [map_neg]
        exact ((hasFDerivAt_const (𝕜 := ℝ) (R₁ ^ 2) x).sub hg).congr_fderiv
          (by rw [zero_sub]))).gradient
    have hchart : Metric.ball y (R₁ + δ) ∩ eccentricAnnulus y R₁ c R₂ =
        Metric.ball y (R₁ + δ) ∩ {w | ψ w < 0} := by
      ext w; simp only [eccentricAnnulus_def, mem_inter_iff, Metric.mem_ball, dist_eq_norm,
        mem_ofPred_eq, ψ]
      refine ⟨fun ⟨hV, h1, _⟩ ↦ ⟨hV, by nlinarith [norm_nonneg (w - y)]⟩,
        fun ⟨hV, hlt⟩ ↦ ⟨hV, ?_, ?_⟩⟩
      · nlinarith [norm_nonneg (w - y)]
      · dsimp only [δ] at hV; linarith [norm_sub_le_norm_sub_add_norm_sub w y c]
    have h2nz : -((2 : ℝ) • (x - y)) ≠ 0 := by
      rw [neg_ne_zero]; intro h
      have hn := congrArg norm h
      simp [norm_smul, hxn, hR₁.ne'] at hn
    have hin := (TauCeti.PDE.hasInwardUnitNormalAt_iff_of_definingFunction (by decide : 2 ≤ 3)
      (isOpen_eccentricAnnulus y R₁ c R₂) Metric.isOpen_ball
      (by simp [Metric.mem_ball, dist_eq_norm, hxn, hδ]) hxfr hψ (by rw [hgradψ]; exact h2nz)
      hchart (gradient dFun x)).mp (((hd_grad x hxfr).2 _).mpr rfl)
    have hgd : gradient dFun x = particleNormal y R₁ x := by
      rw [hin, hgradψ, norm_neg, norm_smul, Real.norm_of_nonneg two_pos.le, hxn, smul_neg, neg_neg,
        smul_smul, particleNormal_def]
      congr 1; field_simp [hR₁.ne']
    dsimp only [g, x]
    rw [(hG_ev _ (frontier_subset_closure hxfr)).eq_of_nhds, hgd]
  have houter : sphereIntegral c R₂ g =
      sphereIntegral c R₂ (fun x ↦ ⟪F x, particleNormal c R₂ x⟫_ℝ) := by
    rw [sphereIntegral_def, sphereIntegral_def]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    let x := c + R₂ • (z : ℝ³)
    have hxs : x ∈ Metric.sphere c R₂ := by
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hR₂.le, norm_eq_of_mem_sphere z, mul_one]
    have hxfr : x ∈ frontier (eccentricAnnulus y R₁ c R₂) := by
      rw [frontier_eccentricAnnulus hR₁ hsep]; exact Or.inr hxs
    have hxn : ‖x - c‖ = R₂ := by simpa [Metric.mem_sphere, dist_eq_norm] using hxs
    let δ : ℝ := (R₂ - (‖y - c‖ + R₁)) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hsep)
    let ψ : ℝ³ → ℝ := fun w ↦ ‖w - c‖ ^ 2 - R₂ ^ 2
    have hψ : ContDiff ℝ ∞ ψ :=
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const
    have hgradψ : gradient ψ x = (2 : ℝ) • (x - c) := by
      simpa using (hasGradientAt_iff_hasFDerivAt.mpr ((hasGradientAt_iff_hasFDerivAt.mp
        (TauCeti.hasGradientAt_norm_sq_sub c x)).sub_const (R₂ ^ 2))).gradient
    have hchart : {w : ℝ³ | R₂ - δ < ‖w - c‖} ∩ eccentricAnnulus y R₁ c R₂ =
        {w : ℝ³ | R₂ - δ < ‖w - c‖} ∩ {w | ψ w < 0} := by
      ext w; simp only [eccentricAnnulus_def, mem_inter_iff, mem_ofPred_eq, ψ]
      refine ⟨fun ⟨hV, _, h2⟩ ↦ ⟨hV, by nlinarith [norm_nonneg (w - c)]⟩,
        fun ⟨hV, hlt⟩ ↦ ⟨hV, ?_, ?_⟩⟩
      · dsimp only [δ] at hV
        have ht := norm_sub_le_norm_sub_add_norm_sub c y w
        rw [norm_sub_rev c y, norm_sub_rev c w, norm_sub_rev y w] at ht
        linarith
      · nlinarith [norm_nonneg (w - c)]
    have h2nz : (2 : ℝ) • (x - c) ≠ 0 := fun h ↦ by
      have hn := congrArg norm h
      simp [norm_smul, hxn, hR₂.ne'] at hn
    have hin := (TauCeti.PDE.hasInwardUnitNormalAt_iff_of_definingFunction (by decide : 2 ≤ 3)
      (isOpen_eccentricAnnulus y R₁ c R₂)
      (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
      (show R₂ - δ < ‖x - c‖ by rw [hxn]; linarith) hxfr hψ (by rw [hgradψ]; exact h2nz)
      hchart (gradient dFun x)).mp (((hd_grad x hxfr).2 _).mpr rfl)
    have hgd : gradient dFun x = -particleNormal c R₂ x := by
      rw [hin, hgradψ, norm_smul, Real.norm_of_nonneg two_pos.le, hxn, particleNormal_def,
        neg_inj, smul_smul]
      congr 1; field_simp [hR₂.ne']
    dsimp only [g, x]
    rw [(hG_ev _ (frontier_subset_closure hxfr)).eq_of_nhds, hgd, inner_neg_right, neg_neg]
  rw [hinner, houter]

/-- Flux conservation on an eccentric annulus: Stokes velocity flux across `S(c, R₂)` equals
flux across `S(y, R₁)`. -/
theorem isHomogeneousStokesOn_eccentricAnnulus_flux_eq {y c : ℝ³} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hsep : ‖y - c‖ + R₁ < R₂) {U : Set ℝ³} (hU : IsOpen U)
    (hsub : closure (eccentricAnnulus y R₁ c R₂) ⊆ U)
    {u : ℝ³ → ℝ³} {p : ℝ³ → ℝ} (hst : IsHomogeneousStokesOn U 1 u p) :
    sphereIntegral c R₂ (fun x ↦ ⟪u x, particleNormal c R₂ x⟫_ℝ) =
      sphereIntegral y R₁ (fun x ↦ ⟪u x, particleNormal y R₁ x⟫_ℝ) := by
  have hst' := isHomogeneousStokesOn_iff.mp hst
  have hgg := eccentricAnnulus_divVec_eq_sphereIntegrals hR₁ hsep hU hsub
    (hst'.contDiffOn_vel.of_le (by simp))
  have hdiv : ∫ x in eccentricAnnulus y R₁ c R₂, divVec u x = 0 :=
    setIntegral_eq_zero_of_forall_bal (isOpen_eccentricAnnulus y R₁ c R₂).measurableSet
      fun x hx ↦ by
        rw [divVec_eq_pointwiseDiv_bal]
        exact hst'.pointwiseDiv_eq_zero (hsub (subset_closure hx))
  have hneg : sphereIntegral y R₁ (fun x ↦ -⟪u x, particleNormal y R₁ x⟫_ℝ) =
      -sphereIntegral y R₁ (fun x ↦ ⟪u x, particleNormal y R₁ x⟫_ℝ) := by
    simp only [sphereIntegral_def, integral_neg, smul_neg]
  linarith [hgg, hdiv, hneg]

/-- Force conservation on an eccentric annulus: net force across `S(c, R₂)` equals net force
across `S(y, R₁)`. -/
theorem netForce_eq_of_eccentricAnnulus {y c : ℝ³} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hsep : ‖y - c‖ + R₁ < R₂) {U : Set ℝ³} (hU : IsOpen U)
    (hsub : closure (eccentricAnnulus y R₁ c R₂) ⊆ U)
    {u : ℝ³ → ℝ³} {p : ℝ³ → ℝ} (hst : IsHomogeneousStokesOn U 1 u p) :
    netForce (cauchyStress 1 u p) c R₂ = netForce (cauchyStress 1 u p) y R₁ := by
  have hR₂ : 0 < R₂ := by linarith [norm_nonneg (y - c)]
  have hst' := isHomogeneousStokesOn_iff.mp hst
  have hσ_cd := contDiffOn_cauchyStress_op hU hst
  refine ext_inner_right ℝ fun v ↦ ?_
  have hgg := eccentricAnnulus_divVec_eq_sphereIntegrals hR₁ hsep hU hsub
    (hσ_cd.clm_apply (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ³ ↦ v) U))
  have hdiv : ∫ x in eccentricAnnulus y R₁ c R₂,
      divVec (fun w ↦ cauchyStress 1 u p w v) x = 0 :=
    setIntegral_eq_zero_of_forall_bal (isOpen_eccentricAnnulus y R₁ c R₂).measurableSet
      fun x hx ↦ by
        have hxU := hsub (subset_closure hx)
        exact divVec_cauchyStress_const_eq_zero v
          ((hst'.contDiffOn_vel x hxU).contDiffAt (hU.mem_nhds hxU))
          (hst'.differentiableOn_press.differentiableAt (hU.mem_nhds hxU))
          (Filter.eventually_of_mem (hU.mem_nhds hxU) fun w hw ↦ hst'.pointwiseDiv_eq_zero hw)
          (hst'.stokesResidual_eq hxU)
  have hsph : ∀ (x₀ : ℝ³) (r₀ : ℝ), 0 < r₀ → Metric.sphere x₀ r₀ ⊆ U →
      sphereIntegral x₀ r₀ (fun x ↦ ⟪cauchyStress 1 u p x v, particleNormal x₀ r₀ x⟫_ℝ) =
        ⟪netForce (cauchyStress 1 u p) x₀ r₀, v⟫_ℝ := fun x₀ r₀ hr₀ hsU ↦ by
    rw [netForce_def, sphereIntegral_def, sphereIntegral_def, smul_eq_mul]
    have hcont : Continuous fun z : S² ↦
        cauchyStress 1 u p (x₀ + r₀ • (z : ℝ³)) (particleNormal x₀ r₀ (x₀ + r₀ • (z : ℝ³))) :=
      (continuous_on_sphere_param_bal x₀ hr₀.le (hσ_cd.continuousOn.mono hsU)).clm_apply
        (by simp_rw [particleNormal_def, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr₀.ne',
              one_smul]; exact continuous_subtype_val)
    exact sphereIntegral_inner_eq_inner_sphereIntegral r₀ v hcont fun z ↦ by
      rw [inner_cauchyStress_eq]
  have hs1 : Metric.sphere y R₁ ⊆ U := fun x hx ↦ hsub (frontier_subset_closure
    (by rw [frontier_eccentricAnnulus hR₁ hsep]; exact Or.inl hx))
  have hs2 : Metric.sphere c R₂ ⊆ U := fun x hx ↦ hsub (frontier_subset_closure
    (by rw [frontier_eccentricAnnulus hR₁ hsep]; exact Or.inr hx))
  have hneg : sphereIntegral y R₁ (fun x ↦ -⟪cauchyStress 1 u p x v, particleNormal y R₁ x⟫_ℝ) =
      -sphereIntegral y R₁ (fun x ↦ ⟪cauchyStress 1 u p x v, particleNormal y R₁ x⟫_ℝ) := by
    simp only [sphereIntegral_def, integral_neg, smul_neg]
  linarith [hgg, hdiv, hneg, hsph y R₁ hR₁ hs1, hsph c R₂ hR₂ hs2]

/-- Torque shift formula on an eccentric annulus:
`netTorque σ c R₂ = netTorque σ y R₁ + (y - c) × netForce σ y R₁`. -/
theorem netTorque_eq_of_eccentricAnnulus {y c : ℝ³} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hsep : ‖y - c‖ + R₁ < R₂) {U : Set ℝ³} (hU : IsOpen U)
    (hsub : closure (eccentricAnnulus y R₁ c R₂) ⊆ U)
    {u : ℝ³ → ℝ³} {p : ℝ³ → ℝ} (hst : IsHomogeneousStokesOn U 1 u p) :
    netTorque (cauchyStress 1 u p) c R₂ =
      netTorque (cauchyStress 1 u p) y R₁ +
        cross3 (y - c) (netForce (cauchyStress 1 u p) y R₁) := by
  have hR₂ : 0 < R₂ := by linarith [norm_nonneg (y - c)]
  have hst' := isHomogeneousStokesOn_iff.mp hst
  have hσ_cd := contDiffOn_cauchyStress_op hU hst
  refine ext_inner_right ℝ fun v ↦ ?_
  obtain ⟨hst2, hσ2⟩ := isHomogeneousStokesOn_rigid_rot v c
  have hst2' := isHomogeneousStokesOn_iff.mp hst2
  have hu2_cd : ContDiffOn ℝ 1 (fun w ↦ cross3 v (w - c)) U :=
    (hst2'.contDiffOn_vel.mono (subset_univ _)).of_le (by simp)
  have hgg := eccentricAnnulus_divVec_eq_sphereIntegrals hR₁ hsep hU hsub (hσ_cd.clm_apply hu2_cd)
  have hdiv : ∫ x in eccentricAnnulus y R₁ c R₂,
      divVec (fun w ↦ cauchyStress 1 u p w (cross3 v (w - c))) x = 0 :=
    setIntegral_eq_zero_of_forall_bal (isOpen_eccentricAnnulus y R₁ c R₂).measurableSet
      fun x hx ↦ by
        have hxU := hsub (subset_closure hx)
        have hrec := pointwise_lorentz_reciprocity
          ((hst'.contDiffOn_vel x hxU).contDiffAt (hU.mem_nhds hxU))
          ((hst2'.contDiffOn_vel x (mem_univ x)).contDiffAt (isOpen_univ.mem_nhds (mem_univ x)))
          (hst'.differentiableOn_press.differentiableAt (hU.mem_nhds hxU))
          (hst2'.differentiableOn_press.differentiableAt univ_mem)
          (Filter.eventually_of_mem (hU.mem_nhds hxU) fun w hw ↦ hst'.pointwiseDiv_eq_zero hw)
          (Filter.eventually_of_mem univ_mem fun w _ ↦ hst2'.pointwiseDiv_eq_zero (mem_univ w))
          (hst'.stokesResidual_eq hxU) (hst2'.stokesResidual_eq (mem_univ x))
        simpa [hσ2] using hrec
  have hs1 : Metric.sphere y R₁ ⊆ U := fun x hx ↦ hsub (frontier_subset_closure
    (by rw [frontier_eccentricAnnulus hR₁ hsep]; exact Or.inl hx))
  have hs2 : Metric.sphere c R₂ ⊆ U := fun x hx ↦ hsub (frontier_subset_closure
    (by rw [frontier_eccentricAnnulus hR₁ hsep]; exact Or.inr hx))
  have hsph (x₀ : ℝ³) (r₀ : ℝ) (hr₀ : 0 < r₀) (hsU : Metric.sphere x₀ r₀ ⊆ U) :
      sphereIntegral x₀ r₀
          (fun x ↦ ⟪cauchyStress 1 u p x (cross3 v (x - c)), particleNormal x₀ r₀ x⟫_ℝ) =
        ⟪netTorque (cauchyStress 1 u p) x₀ r₀ +
          cross3 (x₀ - c) (netForce (cauchyStress 1 u p) x₀ r₀), v⟫_ℝ := by
    have hint1 : Integrable (fun z : S² ↦
        cross3 (r₀ • (z : ℝ³))
          (cauchyStress 1 u p (x₀ + r₀ • (z : ℝ³))
            (particleNormal x₀ r₀ (x₀ + r₀ • (z : ℝ³)))))
        (volume : Measure ℝ³).toSphere := by
      have hσz : Continuous fun z : S² ↦
          cauchyStress 1 u p (x₀ + r₀ • (z : ℝ³)) (particleNormal x₀ r₀ (x₀ + r₀ • (z : ℝ³))) :=
        (continuous_on_sphere_param_bal x₀ hr₀.le (hσ_cd.continuousOn.mono hsU)).clm_apply
          (by simp_rw [particleNormal_def, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr₀.ne',
                one_smul]; exact continuous_subtype_val)
      have hsub_cont : Continuous fun z : S² ↦ (r₀ • (z : ℝ³)) :=
        continuous_subtype_val.const_smul r₀
      have hcont : Continuous fun z : S² ↦ cross3 (r₀ • (z : ℝ³))
          (cauchyStress 1 u p (x₀ + r₀ • (z : ℝ³))
            (particleNormal x₀ r₀ (x₀ + r₀ • (z : ℝ³)))) := by
        have heq : (fun z : S² ↦ cross3 (r₀ • (z : ℝ³))
            (cauchyStress 1 u p (x₀ + r₀ • (z : ℝ³))
              (particleNormal x₀ r₀ (x₀ + r₀ • (z : ℝ³))))) =
            fun z : S² ↦ WithLp.toLp 2 (crossProduct (r₀ • (z : ℝ³)).ofLp
              (cauchyStress 1 u p (x₀ + r₀ • (z : ℝ³))
                (particleNormal x₀ r₀ (x₀ + r₀ • (z : ℝ³)))).ofLp) :=
          funext fun z ↦ InnerProductGeometry.cross3_def _ _
        rw [heq]; fun_prop
      exact integrable_toSphere_of_continuous_bal hcont
    have hint2 : Integrable (fun z : S² ↦
        cauchyStress 1 u p (x₀ + r₀ • (z : ℝ³)) (particleNormal x₀ r₀ (x₀ + r₀ • (z : ℝ³))))
        (volume : Measure ℝ³).toSphere := by
      refine integrable_toSphere_of_continuous_bal
        ((continuous_on_sphere_param_bal x₀ hr₀.le (hσ_cd.continuousOn.mono hsU)).clm_apply
          (by simp_rw [particleNormal_def, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr₀.ne',
                one_smul]; exact continuous_subtype_val))
    have hc1 := ((innerSL ℝ v).integral_comp_comm hint1).symm
    have hc2 := (((innerSL ℝ v).comp (cross3CLM_bal (x₀ - c))).integral_comp_comm hint2).symm
    simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply] at hc1 hc2
    rw [inner_add_left, netTorque_def, netForce_def, sphereIntegral_def, sphereIntegral_def,
      sphereIntegral_def]
    simp_rw [add_sub_cancel_left]
    rw [InnerProductGeometry.cross3_smul_right, smul_eq_mul, real_inner_smul_left,
      real_inner_smul_left, ← mul_add]
    conv_rhs =>
      arg 2
      arg 1
      rw [real_inner_comm, hc1]
    conv_rhs =>
      arg 2
      arg 2
      rw [real_inner_comm]
      change ⟪v, cross3CLM_bal (x₀ - c) (∫ z : S²,
        cauchyStress 1 u p (x₀ + r₀ • (z : ℝ³)) (particleNormal x₀ r₀ (x₀ + r₀ • (z : ℝ³)))
          ∂(volume : Measure ℝ³).toSphere)⟫_ℝ
      rw [hc2]
    have hsum_int := (integral_add ((innerSL ℝ v).integrable_comp hint1)
      (((innerSL ℝ v).comp (cross3CLM_bal (x₀ - c))).integrable_comp hint2)).symm
    simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply] at hsum_int
    conv_rhs => arg 2; rw [hsum_int]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have hsplit : (x₀ + r₀ • (z : ℝ³)) - c = r₀ • (z : ℝ³) + (x₀ - c) := by abel
    dsimp only
    change _ = ⟪v, cross3 (r₀ • (z : ℝ³)) _⟫_ℝ + ⟪v, cross3 (x₀ - c) _⟫_ℝ
    rw [← inner_add_right, ← InnerProductGeometry.cross3_add_left, ← hsplit,
      ← inner_cross3_swap, inner_cauchyStress_eq]
  have h1 := hsph y R₁ hR₁ hs1
  have h2 := hsph c R₂ hR₂ hs2
  rw [sub_self, InnerProductGeometry.cross3_zero_left, add_zero] at h2
  have hneg : sphereIntegral y R₁
        (fun x ↦ -⟪cauchyStress 1 u p x (cross3 v (x - c)), particleNormal y R₁ x⟫_ℝ) =
      -sphereIntegral y R₁
        (fun x ↦ ⟪cauchyStress 1 u p x (cross3 v (x - c)), particleNormal y R₁ x⟫_ℝ) := by
    simp only [sphereIntegral_def, integral_neg, smul_neg]
  linarith [hgg, hdiv, hneg, h1, h2]

end StokesGaussGreen

end Papers.arxiv_2104_14068

end
