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

public import Papers.arxiv_2104_14068.StokesJumps

import PaperLib.Analysis.Harmonic.Polyharmonic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Stokes PDE Satisfaction of Stresslet, Rotlet, and Phoretic Double-Layer Potentials

Proves that the 3D stresslet kernel (`stressletKernel`, `stressletPress`) and 3D rotlet kernel
(`rotletKernel`, zero pressure) solve the homogeneous Stokes equations away from the pole, defines
the associated double-layer and completion pressure fields (`sphereStokesDLPress`,
`shellStokesDLPress`, `stokesDLPress`, `particleCompletionPress`, `phoreticStokesAnsatzPress`),
and proves that `phoreticStokesAnsatz` (`arXiv:2104.14068v1`, Section 6.2, `eq:Phoretic_u`) solves
`IsHomogeneousStokesOn (exteriorDomain c r (some RInf)) 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductGeometry InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti
open TauCeti.PDE
open scoped ContDiff Gradient Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Stokes Kernel Calculus: Directional Differentiation, Translation, Stresslet, and Rotlet -/

section StokesKernelsPDE

/-- Pressure field associated with the 3D stresslet kernel `stressletKernel x y a b`. -/
def stressletPress (x y a b : ℝ³) : ℝ :=
  -(2 * Real.pi)⁻¹ *
    (3 * ‖x - y‖ ^ (-5 : ℝ) * ⟪x - y, a⟫_ℝ * ⟪x - y, b⟫_ℝ - ‖x - y‖ ^ (-3 : ℝ) * ⟪a, b⟫_ℝ)

theorem stressletPress_def (x y a b : ℝ³) :
    stressletPress x y a b = -(2 * Real.pi)⁻¹ * (3 * ‖x - y‖ ^ (-5 : ℝ) * ⟪x - y, a⟫_ℝ *
      ⟪x - y, b⟫_ℝ - ‖x - y‖ ^ (-3 : ℝ) * ⟪a, b⟫_ℝ) := by
  rw [stressletPress]

private lemma stressletKernel_sum_single_pde (x y a b : ℝ³) :
    stressletKernel x y a b =
      ∑ j : Fin 3, (b j) • stressletKernel x y a (EuclideanSpace.single j (1 : ℝ)) := by
  have hb : b = ∑ j : Fin 3, (b j) • EuclideanSpace.single j (1 : ℝ) := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_three]
  conv_lhs => rw [hb]
  simp_rw [stressletKernel_def, inner_sum, real_inner_smul_right, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul]; congr 1; ring

private lemma stressletPress_sum_single (x y a b : ℝ³) :
    stressletPress x y a b =
      ∑ j : Fin 3, (b j) * stressletPress x y a (EuclideanSpace.single j (1 : ℝ)) := by
  have hb : b = ∑ j : Fin 3, (b j) • EuclideanSpace.single j (1 : ℝ) := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_three]
  conv_lhs => rw [hb]
  simp_rw [stressletPress_def, inner_sum, real_inner_smul_right, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma fderiv_comp_sub_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ³ → F} {y x : ℝ³} (hg : DifferentiableAt ℝ g (x - y)) :
    fderiv ℝ (fun z ↦ g (z - y)) x = fderiv ℝ g (x - y) := by
  have hsub : HasFDerivAt (fun z : ℝ³ ↦ z - y) (ContinuousLinearMap.id ℝ ℝ³) x :=
    ((hasFDerivAt_id x).sub (hasFDerivAt_const y x)).congr_fderiv (by ext w; simp)
  rw [show (fun z ↦ g (z - y)) = g ∘ fun z ↦ z - y from rfl,
    (hg.hasFDerivAt.comp x hsub).fderiv, ContinuousLinearMap.comp_id]

/-- Translation invariance of `IsHomogeneousStokesOn` away from a singularity `y`. -/
theorem isHomogeneousStokesOn_comp_sub_right {ν : ℝ} {u : ℝ³ → ℝ³} {p : ℝ³ → ℝ}
    (hst : IsHomogeneousStokesOn ({0}ᶜ : Set ℝ³) ν u p) (y : ℝ³) :
    IsHomogeneousStokesOn ({y}ᶜ : Set ℝ³) ν (fun x ↦ u (x - y)) (fun x ↦ p (x - y)) := by
  rw [isHomogeneousStokesOn_iff, isClassicalStokesSolutionOn_iff] at hst ⊢
  have hsub : MapsTo (fun x : ℝ³ ↦ x - y) ({y}ᶜ) ({0}ᶜ) := fun _ hx ↦ sub_ne_zero.mpr hx
  refine ⟨hst.1.comp (contDiffOn_id.sub contDiffOn_const) hsub,
    hst.2.1.comp (differentiableOn_id.sub (differentiableOn_const y)) hsub, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · have hxu : x - y ∈ ({0}ᶜ : Set ℝ³) := hsub hx
    have hud := (hst.1.differentiableOn (by norm_num)).differentiableAt (isOpen_ne.mem_nhds hxu)
    rw [pointwiseDiv_apply, fderiv_comp_sub_const hud, ← pointwiseDiv_apply]
    exact hst.2.2.1 _ hxu
  · have hxu : x - y ∈ ({0}ᶜ : Set ℝ³) := hsub hx
    have hpd := hst.2.1.differentiableAt (isOpen_ne.mem_nhds hxu)
    have hlap : Δ (fun z ↦ u (z - y)) x = Δ u (x - y) := by
      have heq : (fun z ↦ u (z - y)) = fun z ↦ u (z + -y) :=
        funext fun z ↦ by rw [sub_eq_add_neg]
      rw [heq, TauCeti.laplacian_comp_add_right, sub_eq_add_neg]
    have hgrad : ∇ (fun z ↦ p (z - y)) x = ∇ p (x - y) := by
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [inner_gradient_left, inner_gradient_left, fderiv_comp_sub_const hpd]
    rw [stokesResidual_def, hlap, hgrad, ← stokesResidual_def]
    exact hst.2.2.2 _ hxu

/-- Directional differentiation preserves `IsHomogeneousStokesOn` on any open set. -/
theorem isHomogeneousStokesOn_fderiv_const {Ω : Set ℝ³} (hΩ : IsOpen Ω) {ν : ℝ}
    {u : ℝ³ → ℝ³} {p : ℝ³ → ℝ} (hu : ContDiffOn ℝ 3 u Ω) (hp : ContDiffOn ℝ 2 p Ω)
    (hst : IsHomogeneousStokesOn Ω ν u p) (v : ℝ³) :
    IsHomogeneousStokesOn Ω ν (fun x ↦ fderiv ℝ u x v) (fun x ↦ fderiv ℝ p x v) := by
  rw [isHomogeneousStokesOn_iff, isClassicalStokesSolutionOn_iff] at hst ⊢
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (((hu.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := 2) (by norm_num)).clm_apply
      contDiffAt_const).contDiffWithinAt
  · exact (((hp.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero |>.differentiableWithinAt
  · let b := EuclideanSpace.basisFun (Fin 3) ℝ
    have hu_at : ContDiffAt ℝ 3 u x := hu.contDiffAt (hΩ.mem_nhds hx)
    have hfd_cd : ContDiffAt ℝ 2 (fderiv ℝ u) x := hu_at.fderiv_right (m := 2) (by norm_num)
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) x := hfd_cd.differentiableAt (by norm_num)
    have hdiv_ev : (fun y ↦ ∑ i : Fin 3, ⟪fderiv ℝ u y (b i), b i⟫_ℝ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      have heq : ∑ i : Fin 3, ⟪fderiv ℝ u y (b i), b i⟫_ℝ = pointwiseDiv u y := by
        rw [pointwiseDiv_apply, LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
        simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
          OrthonormalBasis.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply,
          real_inner_comm]
        rfl
      rw [heq, hst.2.2.1 y hy]
    have hds_i : ∀ i : Fin 3, HasFDerivAt (fun y ↦ ⟪fderiv ℝ u y (b i), b i⟫_ℝ)
        ((innerSL ℝ (b i)).comp ((ContinuousLinearMap.apply ℝ ℝ³ (b i)).comp
          (fderiv ℝ (fderiv ℝ u) x))) x := fun i ↦
      ((innerSL ℝ (b i)).hasFDerivAt.comp x
        ((hfd_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (b i) x)).congr_fderiv
          (by ext w; simp))).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
            dsimp only [Function.comp_apply]; rw [innerSL_apply_apply, real_inner_comm])
    have hds : HasFDerivAt (fun y ↦ ∑ i : Fin 3, ⟪fderiv ℝ u y (b i), b i⟫_ℝ)
        (∑ i : Fin 3, ((innerSL ℝ (b i)).comp ((ContinuousLinearMap.apply ℝ ℝ³ (b i)).comp
          (fderiv ℝ (fderiv ℝ u) x)))) x :=
      (HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hds_i i).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp)
    have hzero_sum : ∑ i : Fin 3, ⟪fderiv ℝ (fderiv ℝ u) x v (b i), b i⟫_ℝ = 0 := by
      have hz := congrArg (fun L : ℝ³ →L[ℝ] ℝ ↦ L v) (hdiv_ev.fderiv_eq.symm.trans hds.fderiv)
      simpa [real_inner_comm] using hz.symm
    have htrace : pointwiseDiv (fun y ↦ fderiv ℝ u y v) x =
        ∑ i : Fin 3, ⟪fderiv ℝ (fun y ↦ fderiv ℝ u y v) x (b i), b i⟫_ℝ := by
      rw [pointwiseDiv_apply, LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
      simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
        OrthonormalBasis.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply,
        real_inner_comm]
      rfl
    rw [htrace, ← hzero_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : fderiv ℝ (fun y ↦ fderiv ℝ u y v) x (b i) = fderiv ℝ (fderiv ℝ u) x (b i) v := by
      rw [fderiv_clm_apply hfd_diff (differentiableAt_const v)]; simp
    rw [h1, (hu_at.isSymmSndFDerivAt (by norm_num)).eq (b i) v]
  · have hu_at : ContDiffAt ℝ 3 u x := hu.contDiffAt (hΩ.mem_nhds hx)
    have hp_at : ContDiffAt ℝ 2 p x := hp.contDiffAt (hΩ.mem_nhds hx)
    have hlap : Δ (fun y ↦ fderiv ℝ u y v) x = fderiv ℝ (Δ u) x v :=
      TauCeti.PDE.laplacian_fderiv_apply_eq hu_at v
    have hgrad : ∇ (fun y ↦ fderiv ℝ p y v) x = fderiv ℝ (∇ p) x v := by
      refine ext_inner_right ℝ fun w ↦ ?_
      have hfd_p_diff : DifferentiableAt ℝ (fderiv ℝ p) x :=
        (hp_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      rw [inner_gradient_left, fderiv_clm_apply hfd_p_diff (differentiableAt_const v),
        show fderiv ℝ (fun _ : ℝ³ ↦ v) x = 0 from fderiv_const_apply v]
      simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
      rw [(hp_at.isSymmSndFDerivAt (by norm_num)).eq w v,
        ← TauCeti.PDE.inner_fderiv_gradient_eq p x v w]
    have hev : ∇ p =ᶠ[𝓝 x] fun y ↦ ν • Δ u y := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      have hres := hst.2.2.2 y hy
      rw [stokesResidual_def] at hres
      exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact hres)
    have hΔ_diff : DifferentiableAt ℝ (Δ u) x :=
      (hu_at.laplacian (k := 1) (by norm_num)).differentiableAt one_ne_zero
    have hfd_grad : fderiv ℝ (∇ p) x v = ν • fderiv ℝ (Δ u) x v := by
      rw [hev.fderiv_eq, show (fun y ↦ ν • Δ u y) = ν • Δ u from rfl,
        fderiv_const_smul hΔ_diff ν]; rfl
    rw [stokesResidual_def, hlap, hgrad, hfd_grad, neg_add_cancel]; rfl

private lemma fderiv_stokesletVel_three {b a z : ℝ³} (hz : z ≠ 0) :
    fderiv ℝ (stokesletVel 3 1 b) z a =
      (8 * Real.pi)⁻¹ • (-(‖z‖ ^ (-3 : ℝ) * ⟪z, a⟫_ℝ) • b +
        (-3 * ‖z‖ ^ (-5 : ℝ) * ⟪z, a⟫_ℝ * ⟪z, b⟫_ℝ + ‖z‖ ^ (-3 : ℝ) * ⟪a, b⟫_ℝ) • z +
        (‖z‖ ^ (-3 : ℝ) * ⟪z, b⟫_ℝ) • a) := by
  have h1 : HasFDerivAt (fun w : ℝ³ ↦ ‖w‖ ^ (-1 : ℝ) • b)
      ((((-1 : ℝ) * ‖z‖ ^ (-3 : ℝ)) • innerSL ℝ z).smulRight b) z := by
    refine ((TauCeti.hasFDerivAt_norm_rpow_of_ne (-1 : ℝ) hz).smul_const b).congr_fderiv ?_
    ext w; simp [show (-1 : ℝ) - 2 = -3 by norm_num]
  have h2 : HasFDerivAt (fun w : ℝ³ ↦ (‖w‖ ^ (-3 : ℝ) * ⟪w, b⟫_ℝ) • w)
      ((‖z‖ ^ (-3 : ℝ) * ⟪z, b⟫_ℝ) • ContinuousLinearMap.id ℝ ℝ³ +
        (((-3 * ‖z‖ ^ (-5 : ℝ) * ⟪z, b⟫_ℝ) • innerSL ℝ z +
          ‖z‖ ^ (-3 : ℝ) • innerSL ℝ b)).smulRight z) z := by
    have hin : HasFDerivAt (fun w : ℝ³ ↦ ⟪w, b⟫_ℝ) (innerSL ℝ b) z := by
      have heq : (fun w : ℝ³ ↦ ⟪w, b⟫_ℝ) = fun w ↦ ⟪b, w⟫_ℝ := funext fun w ↦ real_inner_comm _ _
      rw [heq]; exact (innerSL ℝ b).hasFDerivAt
    have hd := (TauCeti.hasFDerivAt_norm_rpow_of_ne (-3 : ℝ) hz).mul hin
    refine (hd.smul (hasFDerivAt_id z)).congr_fderiv ?_
    ext w i
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, Pi.mul_apply, smul_eq_mul, id_eq,
      show (-3 : ℝ) - 2 = -5 by norm_num, PiLp.add_apply, PiLp.smul_apply]
    ring
  have hsum : stokesletVel 3 1 b = (8 * Real.pi)⁻¹ •
      ((fun w : ℝ³ ↦ ‖w‖ ^ (-1 : ℝ) • b) + fun w : ℝ³ ↦ (‖w‖ ^ (-3 : ℝ) * ⟪w, b⟫_ℝ) • w) := by
    ext w i
    rw [TauCeti.PDE.stokesletVel_three, mul_one]
    simp only [Pi.smul_apply, Pi.add_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      Real.rpow_neg_one]
  rw [hsum, ((h1.add h2).const_smul (8 * Real.pi)⁻¹).fderiv]
  simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]
  congr 1
  have hac : ⟪a, b⟫_ℝ = ⟪b, a⟫_ℝ := real_inner_comm _ _
  rw [hac]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma fderiv_stokesletPress_three {b a z : ℝ³} (hz : z ≠ 0) :
    fderiv ℝ (stokesletPress 3 b) z a =
      (4 * Real.pi)⁻¹ *
        (-3 * ‖z‖ ^ (-5 : ℝ) * ⟪z, a⟫_ℝ * ⟪z, b⟫_ℝ + ‖z‖ ^ (-3 : ℝ) * ⟪a, b⟫_ℝ) := by
  have hin : HasFDerivAt (fun w : ℝ³ ↦ ⟪w, b⟫_ℝ) (innerSL ℝ b) z := by
    have heq : (fun w : ℝ³ ↦ ⟪w, b⟫_ℝ) = fun w ↦ ⟪b, w⟫_ℝ := funext fun w ↦ real_inner_comm _ _
    rw [heq]; exact (innerSL ℝ b).hasFDerivAt
  have hd := ((TauCeti.hasFDerivAt_norm_rpow_of_ne (-3 : ℝ) hz).mul hin).const_mul (4 * Real.pi)⁻¹
  have hfun : stokesletPress 3 b = fun w : ℝ³ ↦ (4 * Real.pi)⁻¹ *
      (((fun y : ℝ³ ↦ ‖y‖ ^ (-3 : ℝ)) * (fun y : ℝ³ ↦ ⟪y, b⟫_ℝ)) w) :=
    funext fun w ↦ TauCeti.PDE.stokesletPress_three b w
  rw [hfun, hd.fderiv]
  simp only [smul_apply, add_apply, innerSL_apply_apply,
    smul_eq_mul, show (-3 : ℝ) - 2 = -5 by norm_num]
  have hac : ⟪b, a⟫_ℝ = ⟪a, b⟫_ℝ := real_inner_comm _ _
  rw [hac]; ring

private lemma grad_inv_norm_eq {z : ℝ³} (hz : z ≠ 0) :
    ∇ (fun w : ℝ³ ↦ ‖w‖ ^ (-1 : ℝ)) z = -(‖z‖ ^ (-3 : ℝ)) • z := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr
    ((TauCeti.hasFDerivAt_norm_rpow_of_ne (-1 : ℝ) hz).congr_fderiv ?_)).gradient
  ext w; simp [show (-1 : ℝ) - 2 = -3 by norm_num, toDual_apply_apply]

/-- Superposition formula expressing `stressletKernel` as directional derivatives of Stokeslets
plus an irrotational point sink (`z = x - y ≠ 0`). -/
theorem stressletKernel_eq_stokeslet_superposition {x y : ℝ³} (hxy : x ≠ y) (a b : ℝ³) :
    stressletKernel x y a b =
      fderiv ℝ (stokesletVel 3 1 b) (x - y) a + fderiv ℝ (stokesletVel 3 1 a) (x - y) b +
        ((4 * Real.pi)⁻¹ * ⟪a, b⟫_ℝ) • ∇ (fun w : ℝ³ ↦ ‖w‖ ^ (-1 : ℝ)) (x - y) := by
  have hz : x - y ≠ 0 := sub_ne_zero.mpr hxy
  rw [fderiv_stokesletVel_three hz, fderiv_stokesletVel_three hz, grad_inv_norm_eq hz,
    stressletKernel_def]
  have hab : ⟪b, a⟫_ℝ = ⟪a, b⟫_ℝ := real_inner_comm _ _
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hab]; ring

/-- Corresponding pressure superposition formula for `stressletPress`. -/
theorem stressletPress_eq_stokeslet_superposition {x y : ℝ³} (hxy : x ≠ y) (a b : ℝ³) :
    stressletPress x y a b =
      fderiv ℝ (stokesletPress 3 b) (x - y) a + fderiv ℝ (stokesletPress 3 a) (x - y) b := by
  have hz : x - y ≠ 0 := sub_ne_zero.mpr hxy
  rw [fderiv_stokesletPress_three hz, fderiv_stokesletPress_three hz, stressletPress_def]
  have hab : ⟪b, a⟫_ℝ = ⟪a, b⟫_ℝ := real_inner_comm _ _
  rw [hab]; ring

/-- Away from `y`, the 3D stresslet pair `(stressletKernel · y a b, stressletPress · y a b)`
solves the homogeneous classical Stokes system on `{y}ᶜ` with viscosity `1`. -/
theorem isHomogeneousStokesOn_stressletKernel (y a b : ℝ³) :
    IsHomogeneousStokesOn ({y}ᶜ : Set ℝ³) 1
      (fun x ↦ stressletKernel x y a b) (fun x ↦ stressletPress x y a b) := by
  let U₀ : ℝ³ → ℝ³ := fun z ↦
    fderiv ℝ (stokesletVel 3 1 b) z a + fderiv ℝ (stokesletVel 3 1 a) z b +
      ((4 * Real.pi)⁻¹ * ⟪a, b⟫_ℝ) • ∇ (fun w : ℝ³ ↦ ‖w‖ ^ (-1 : ℝ)) z
  let P₀ : ℝ³ → ℝ := fun z ↦
    fderiv ℝ (stokesletPress 3 b) z a + fderiv ℝ (stokesletPress 3 a) z b
  have h1 := isHomogeneousStokesOn_iff.mp (isHomogeneousStokesOn_fderiv_const isOpen_ne (ν := 1)
    ((contDiffOn_stokesletVel 3 1 b).of_le (by simp))
    ((contDiffOn_stokesletPress 3 b).of_le (by simp))
    (TauCeti.PDE.isHomogeneousStokesOn_stokeslet (by decide : 3 ≤ 3) zero_lt_one b) a)
  have h2 := isHomogeneousStokesOn_iff.mp (isHomogeneousStokesOn_fderiv_const isOpen_ne (ν := 1)
    ((contDiffOn_stokesletVel 3 1 a).of_le (by simp))
    ((contDiffOn_stokesletPress 3 a).of_le (by simp))
    (TauCeti.PDE.isHomogeneousStokesOn_stokeslet (by decide : 3 ≤ 3) zero_lt_one a) b)
  have hpow : (2 - (Module.finrank ℝ ℝ³ : ℝ)) = -1 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hhar : HarmonicOnNhd (fun w : ℝ³ ↦ ‖w‖ ^ (-1 : ℝ)) ({0}ᶜ : Set ℝ³) := fun z hz ↦ by
    have hh := TauCeti.harmonicAt_norm_rpow_two_sub_finrank (E := ℝ³)
      (mem_compl_singleton_iff.mp hz)
    rwa [hpow] at hh
  have h3 := (isHomogeneousStokesOn_iff.mp
    (TauCeti.PDE.isHomogeneousStokesOn_gradient_of_harmonicOnNhd 1 hhar)).smul isOpen_ne
    ((4 * Real.pi)⁻¹ * ⟪a, b⟫_ℝ)
  have h0 : IsHomogeneousStokesOn ({0}ᶜ : Set ℝ³) 1 U₀ P₀ := by
    have hadd := ((h1.add isOpen_ne h2).add isOpen_ne h3)
    simp only [smul_zero, add_zero] at hadd
    exact isHomogeneousStokesOn_iff.mpr hadd
  have ht := isHomogeneousStokesOn_comp_sub_right h0 y
  rw [isHomogeneousStokesOn_iff, isClassicalStokesSolutionOn_iff] at ht ⊢
  have heqU : (fun x ↦ stressletKernel x y a b) =ᶠ[𝓝ˢ ({y}ᶜ : Set ℝ³)] fun x ↦ U₀ (x - y) := by
    filter_upwards [isOpen_ne.mem_nhdsSet.mpr subset_rfl] with x hx
    exact stressletKernel_eq_stokeslet_superposition hx a b
  have heqP : (fun x ↦ stressletPress x y a b) =ᶠ[𝓝ˢ ({y}ᶜ : Set ℝ³)] fun x ↦ P₀ (x - y) := by
    filter_upwards [isOpen_ne.mem_nhdsSet.mpr subset_rfl] with x hx
    exact stressletPress_eq_stokeslet_superposition hx a b
  refine ⟨ht.1.congr fun x hx ↦ stressletKernel_eq_stokeslet_superposition hx a b,
    ht.2.1.congr fun x hx ↦ stressletPress_eq_stokeslet_superposition hx a b, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · have hx' : (fun z ↦ stressletKernel z y a b) =ᶠ[𝓝 x] fun z ↦ U₀ (z - y) :=
      heqU.filter_mono (nhds_le_nhdsSet hx)
    rw [pointwiseDiv_apply, hx'.fderiv_eq, ← pointwiseDiv_apply]
    exact ht.2.2.1 x hx
  · have hxU : (fun z ↦ stressletKernel z y a b) =ᶠ[𝓝 x] fun z ↦ U₀ (z - y) :=
      heqU.filter_mono (nhds_le_nhdsSet hx)
    have hxP : (fun z ↦ stressletPress z y a b) =ᶠ[𝓝 x] fun z ↦ P₀ (z - y) :=
      heqP.filter_mono (nhds_le_nhdsSet hx)
    have hgrad : ∇ (fun z ↦ stressletPress z y a b) x = ∇ (fun z ↦ P₀ (z - y)) x := by
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [inner_gradient_left, inner_gradient_left, hxP.fderiv_eq]
    rw [stokesResidual_def, (laplacian_congr_nhds hxU).eq_of_nhds, hgrad, ← stokesResidual_def]
    exact ht.2.2.2 x hx

private def cross3CLM_pde (q : ℝ³) : ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.toContinuousLinearMap
    { toFun := cross3 q
      map_add' := fun a b ↦ InnerProductGeometry.cross3_add_right q a b
      map_smul' := fun c a ↦ InnerProductGeometry.cross3_smul_right c q a }

/-- Away from `y`, the 3D rotlet `rotletKernel · y q` with zero pressure solves the homogeneous
classical Stokes system on `{y}ᶜ` for every viscosity `ν`. -/
theorem isHomogeneousStokesOn_rotletKernel (ν : ℝ) (y q : ℝ³) :
    IsHomogeneousStokesOn ({y}ᶜ : Set ℝ³) ν (fun x ↦ rotletKernel x y q) 0 := by
  let L : ℝ³ →L[ℝ] ℝ³ := (-(8 * Real.pi)⁻¹) • cross3CLM_pde q
  let u₀ : ℝ³ → ℝ³ := fun z ↦ L (∇ (fun w : ℝ³ ↦ ‖w‖ ^ (-1 : ℝ)) z)
  have hu₀_eq : ∀ {z : ℝ³}, z ≠ 0 → rotletKernel z 0 q = u₀ z := fun hz ↦ by
    dsimp [u₀, L]
    rw [grad_inv_norm_eq hz, smul_apply, (cross3CLM_pde q).map_smul, neg_smul, neg_smul,
      smul_neg, neg_neg, rotletKernel_def, sub_zero]
    rfl
  have hgrad_cd : ContDiffOn ℝ ∞ (∇ (fun w : ℝ³ ↦ ‖w‖ ^ (-1 : ℝ))) ({0}ᶜ : Set ℝ³) :=
    fun z (hz : z ≠ 0) ↦ ((toDual ℝ ℝ³).symm.contDiff.contDiffAt.comp z
      (((contDiffAt_norm ℝ hz).rpow_const_of_ne (norm_ne_zero_iff.mpr hz)).fderiv_right
        le_top)).contDiffWithinAt
  have hcd0 : ContDiffOn ℝ ∞ u₀ ({0}ᶜ : Set ℝ³) := L.contDiff.comp_contDiffOn hgrad_cd
  have h0 : IsHomogeneousStokesOn ({0}ᶜ : Set ℝ³) ν u₀ 0 := by
    rw [isHomogeneousStokesOn_iff, isClassicalStokesSolutionOn_iff]
    refine ⟨hcd0.of_le (by simp), differentiableOn_const 0, fun z (hz : z ≠ 0) ↦ ?_,
      fun z (hz : z ≠ 0) ↦ ?_⟩
    · have hev : u₀ =ᶠ[𝓝 z] fun w ↦ ((8 * Real.pi)⁻¹ * ‖w‖ ^ (-3 : ℝ)) • cross3 q w := by
        filter_upwards [isOpen_ne.mem_nhds hz] with w (hw : w ≠ 0)
        rw [← hu₀_eq hw, rotletKernel_def, sub_zero, smul_smul]
      have hf : DifferentiableAt ℝ (fun w : ℝ³ ↦ (8 * Real.pi)⁻¹ * ‖w‖ ^ (-3 : ℝ)) z :=
        ((TauCeti.hasFDerivAt_norm_rpow_of_ne (-3 : ℝ) hz).const_mul _).differentiableAt
      have hdiv_smul := TauCeti.PDE.pointwiseDiv_smul hf (cross3CLM_pde q).differentiableAt
      have hgrad_f : ∇ (fun w : ℝ³ ↦ (8 * Real.pi)⁻¹ * ‖w‖ ^ (-3 : ℝ)) z =
          ((8 * Real.pi)⁻¹ * (-3 * ‖z‖ ^ (-5 : ℝ))) • z := by
        refine (hasGradientAt_iff_hasFDerivAt.mpr
          (((TauCeti.hasFDerivAt_norm_rpow_of_ne (-3 : ℝ) hz).const_mul _).congr_fderiv
            ?_)).gradient
        ext w; simp [show (-3 : ℝ) - 2 = -5 by norm_num, toDual_apply_apply]; ring
      have htr : pointwiseDiv (fun w ↦ cross3 q w) z = 0 := by
        let b := EuclideanSpace.basisFun (Fin 3) ℝ
        have hlin : (fun w ↦ cross3 q w) = cross3CLM_pde q := rfl
        rw [pointwiseDiv_apply, hlin, ContinuousLinearMap.fderiv,
          LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
        simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
          OrthonormalBasis.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply,
          Fin.sum_univ_three]
        dsimp only [b]
        simp [cross3CLM_pde, InnerProductGeometry.cross3_def, crossProduct,
          EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
      rw [pointwiseDiv_apply, hev.fderiv_eq, ← pointwiseDiv_apply]
      have hfun : (fun w ↦ ((8 * Real.pi)⁻¹ * ‖w‖ ^ (-3 : ℝ)) • cross3 q w) =
          fun y ↦ ((8 * Real.pi)⁻¹ * ‖y‖ ^ (-3 : ℝ)) • cross3CLM_pde q y := rfl
      rw [hfun, hdiv_smul, hgrad_f, real_inner_smul_left, real_inner_comm,
        show (cross3CLM_pde q) z = cross3 q z from rfl,
        InnerProductGeometry.inner_cross3_right_self, mul_zero, zero_add]
      change (8 * Real.pi)⁻¹ * ‖z‖ ^ (-3 : ℝ) * pointwiseDiv (fun w ↦ cross3 q w) z = 0
      rw [htr, mul_zero]
    · have hhar : ContDiffAt ℝ ∞ (fun w : ℝ³ ↦ ‖w‖ ^ (-1 : ℝ)) z :=
        (contDiffAt_norm ℝ hz).rpow_const_of_ne (norm_ne_zero_iff.mpr hz)
      have hgrad_at : ContDiffAt ℝ 2 (∇ (fun w : ℝ³ ↦ ‖w‖ ^ (-1 : ℝ))) z :=
        hhar.gradient_right (by simp)
      have hpow : (2 - (Module.finrank ℝ ℝ³ : ℝ)) = -1 := by
        rw [finrank_euclideanSpace_fin]; norm_num
      have hΔ_grad : Δ (∇ (fun w : ℝ³ ↦ ‖w‖ ^ (-1 : ℝ))) z = 0 := by
        rw [TauCeti.PDE.laplacian_gradient_of_contDiffAt (hhar.of_le (by simp))]
        have hevΔ : Δ (fun w : ℝ³ ↦ ‖w‖ ^ (-1 : ℝ)) =ᶠ[𝓝 z] 0 := by
          filter_upwards [isOpen_ne.mem_nhds hz] with w (hw : w ≠ 0)
          have hh := (TauCeti.harmonicAt_norm_rpow_two_sub_finrank (E := ℝ³) hw).2.self_of_nhds
          rwa [hpow] at hh
        refine ext_inner_right ℝ fun w ↦ ?_
        rw [inner_gradient_left, hevΔ.fderiv_eq]; simp
      have hΔu : Δ u₀ z = 0 := by
        have hcomp : u₀ = L ∘ ∇ (fun w : ℝ³ ↦ ‖w‖ ^ (-1 : ℝ)) := rfl
        rw [hcomp, hgrad_at.laplacian_CLM_comp_left, Function.comp_apply, hΔ_grad, map_zero]
      rw [stokesResidual_def, hΔu, smul_zero, neg_zero, zero_add]
      change ∇ (fun _ : ℝ³ ↦ (0 : ℝ)) z = 0
      simp [gradient]
  have ht := isHomogeneousStokesOn_comp_sub_right h0 y
  rw [isHomogeneousStokesOn_iff, isClassicalStokesSolutionOn_iff] at ht ⊢
  have heqU : (fun x ↦ rotletKernel x y q) =ᶠ[𝓝ˢ ({y}ᶜ : Set ℝ³)] fun x ↦ u₀ (x - y) := by
    filter_upwards [isOpen_ne.mem_nhdsSet.mpr subset_rfl] with x hx
    have h1 : rotletKernel x y q = rotletKernel (x - y) 0 q := by simp [rotletKernel_def]
    rw [h1, hu₀_eq (sub_ne_zero.mpr hx)]
  refine ⟨ht.1.congr fun x hx ↦ by
      have h1 : rotletKernel x y q = rotletKernel (x - y) 0 q := by simp [rotletKernel_def]
      rw [h1, hu₀_eq (sub_ne_zero.mpr hx)],
    differentiableOn_const 0, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx' : (fun z ↦ rotletKernel z y q) =ᶠ[𝓝 x] fun z ↦ u₀ (z - y) :=
      heqU.filter_mono (nhds_le_nhdsSet hx)
    rw [pointwiseDiv_apply, hx'.fderiv_eq, ← pointwiseDiv_apply]
    exact ht.2.2.1 x hx
  · have hx' : (fun z ↦ rotletKernel z y q) =ᶠ[𝓝 x] fun z ↦ u₀ (z - y) :=
      heqU.filter_mono (nhds_le_nhdsSet hx)
    rw [stokesResidual_def, (laplacian_congr_nhds hx').eq_of_nhds, ← stokesResidual_def]
    exact ht.2.2.2 x hx

end StokesKernelsPDE

/-! ### Phoretic Stokes Layer Pressures, Smoothness, and Homogeneous Stokes PDE -/

section StokesLayerPDE

/-- Single-sphere Stokes double-layer pressure `sphereStokesDLPress c r μ x`. -/
def sphereStokesDLPress (c : ℝ³) (r : ℝ) (μ : ℝ³ → ℝ³) (x : ℝ³) : ℝ :=
  sphereIntegral c r (fun y ↦ stressletPress x y (particleNormal c r y) (μ y))

theorem sphereStokesDLPress_def (c : ℝ³) (r : ℝ) (μ : ℝ³ → ℝ³) (x : ℝ³) :
    sphereStokesDLPress c r μ x =
      sphereIntegral c r (fun y ↦ stressletPress x y (particleNormal c r y) (μ y)) := by
  rw [sphereStokesDLPress]

/-- Confining shell Stokes double-layer pressure `shellStokesDLPress RInf μInf x`. -/
def shellStokesDLPress (RInf : ℝ) (μInf : ℝ³ → ℝ³) (x : ℝ³) : ℝ :=
  sphereStokesDLPress 0 RInf μInf x

theorem shellStokesDLPress_def (RInf : ℝ) (μInf : ℝ³ → ℝ³) (x : ℝ³) :
    shellStokesDLPress RInf μInf x = sphereStokesDLPress 0 RInf μInf x := by
  rw [shellStokesDLPress]

/-- Multi-particle Stokes double-layer pressure `stokesDLPress c r μ x`. -/
def stokesDLPress {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (μ : ℝ³ → ℝ³) (x : ℝ³) : ℝ :=
  ∑ i : Fin M, sphereStokesDLPress (c i) (r i) μ x

theorem stokesDLPress_def {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (μ : ℝ³ → ℝ³) (x : ℝ³) :
    stokesDLPress c r μ x = ∑ i : Fin M, sphereStokesDLPress (c i) (r i) μ x := by
  rw [stokesDLPress]

/-- Pressure field associated with the particle completion flow `particleCompletionV`. -/
def particleCompletionPress (c : ℝ³) (r : ℝ) (μk : ℝ³ → ℝ³) (x : ℝ³) : ℝ :=
  stokesletPress 3 (sphereIntegral c r μk) (x - c)

theorem particleCompletionPress_def (c : ℝ³) (r : ℝ) (μk : ℝ³ → ℝ³) (x : ℝ³) :
    particleCompletionPress c r μk x = stokesletPress 3 (sphereIntegral c r μk) (x - c) := by
  rw [particleCompletionPress]

/-- Phoretic Stokes velocity ansatz `u(x)` (`eq:Phoretic_u`, `phoretic.tex:81`). -/
def phoreticStokesAnsatz {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (RInf : ℝ)
    (μInf μRB : ℝ³ → ℝ³) (x : ℝ³) : ℝ³ :=
  shellStokesDL RInf μInf x + stokesDL c r μRB x +
    ∑ k : Fin M, particleCompletionV (c k) (r k) μRB x

theorem phoreticStokesAnsatz_def {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (RInf : ℝ)
    (μInf μRB : ℝ³ → ℝ³) (x : ℝ³) :
    phoreticStokesAnsatz c r RInf μInf μRB x = shellStokesDL RInf μInf x + stokesDL c r μRB x +
      ∑ k : Fin M, particleCompletionV (c k) (r k) μRB x := by
  rw [phoreticStokesAnsatz]

/-- Pressure field associated with `phoreticStokesAnsatz`. -/
def phoreticStokesAnsatzPress {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (RInf : ℝ)
    (μInf μRB : ℝ³ → ℝ³) (x : ℝ³) : ℝ :=
  shellStokesDLPress RInf μInf x + stokesDLPress c r μRB x +
    ∑ k : Fin M, particleCompletionPress (c k) (r k) μRB x

theorem phoreticStokesAnsatzPress_def {M : ℕ} (c : Fin M → ℝ³) (r : Fin M → ℝ) (RInf : ℝ)
    (μInf μRB : ℝ³ → ℝ³) (x : ℝ³) :
    phoreticStokesAnsatzPress c r RInf μInf μRB x =
      shellStokesDLPress RInf μInf x + stokesDLPress c r μRB x +
        ∑ k : Fin M, particleCompletionPress (c k) (r k) μRB x := by
  rw [phoreticStokesAnsatzPress]

private def pdeOffDiagPairs : Set (ℝ³ × ℝ³) := {p : ℝ³ × ℝ³ | p.1 ≠ p.2}

private lemma isOpen_pdeOffDiagPairs : IsOpen pdeOffDiagPairs := by
  rw [show pdeOffDiagPairs = (fun p : ℝ³ × ℝ³ ↦ p.1 - p.2) ⁻¹' ({0}ᶜ : Set ℝ³) from by
    ext p; simp [pdeOffDiagPairs, sub_ne_zero]]
  exact isOpen_ne.preimage (continuous_fst.sub continuous_snd)

private def pdeSphereMap (c : ℝ³) (r : ℝ) (z : S²) : ℝ³ := c + r • (z : ℝ³)

private lemma continuous_pdeSphereMap (c : ℝ³) (r : ℝ) : Continuous (pdeSphereMap c r) :=
  continuous_const.add (continuous_subtype_val.const_smul r)

private lemma pdeSphereMap_mem_sphere (c : ℝ³) {r : ℝ} (hr : 0 ≤ r) (z : S²) :
    pdeSphereMap c r z ∈ Metric.sphere c r := by
  rw [Metric.mem_sphere, dist_eq_norm, pdeSphereMap, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hr, norm_eq_of_mem_sphere z, mul_one]

private lemma integrable_toSphere_of_continuous_pde {F : Type*} [NormedAddCommGroup F]
    {f : S² → F} (hf : Continuous f) : Integrable f (volume : Measure ℝ³).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma contDiffOn_stressletKernel_prod_pde (c : ℝ³) (r : ℝ) (b : ℝ³) :
    ContDiffOn ℝ ∞
      (fun p : ℝ³ × ℝ³ ↦ stressletKernel p.1 p.2 (particleNormal c r p.2) b)
      pdeOffDiagPairs := by
  refine isOpen_pdeOffDiagPairs.contDiffOn_iff.mpr fun p (hp : p.1 ≠ p.2) ↦ ?_
  have hsub : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
  have hn : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ ‖q.1 - q.2‖) p :=
    (contDiffAt_norm ℝ hsub).comp p (contDiff_fst.sub contDiff_snd).contDiffAt
  have hrp : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ ‖q.1 - q.2‖ ^ (-5 : ℝ)) p :=
    hn.rpow_const_of_ne (norm_ne_zero_iff.mpr hsub)
  have hnormVec : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ r⁻¹ • (q.2 - c)) p :=
    ((contDiff_snd.sub contDiff_const).const_smul r⁻¹).contDiffAt
  have ha : ContDiffAt ℝ ∞
      (fun q : ℝ³ × ℝ³ ↦ ⟪q.1 - q.2, particleNormal c r q.2⟫_ℝ) p := by
    simpa [particleNormal_def] using (contDiff_fst.sub contDiff_snd).contDiffAt.inner ℝ hnormVec
  have hb : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ ⟪q.1 - q.2, b⟫_ℝ) p :=
    (contDiff_fst.sub contDiff_snd).contDiffAt.inner ℝ contDiffAt_const
  have hsc : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ -(3 / (4 * Real.pi)) *
      ‖q.1 - q.2‖ ^ (-5 : ℝ) * ⟪q.1 - q.2, particleNormal c r q.2⟫_ℝ * ⟪q.1 - q.2, b⟫_ℝ) p :=
    (((contDiffAt_const.mul hrp).mul ha).mul hb)
  have heq : (fun q : ℝ³ × ℝ³ ↦ stressletKernel q.1 q.2 (particleNormal c r q.2) b) =
      fun q ↦ (-(3 / (4 * Real.pi)) * ‖q.1 - q.2‖ ^ (-5 : ℝ) *
        ⟪q.1 - q.2, particleNormal c r q.2⟫_ℝ * ⟪q.1 - q.2, b⟫_ℝ) • (q.1 - q.2) :=
    funext fun q ↦ stressletKernel_def _ _ _ _
  rw [heq]
  exact hsc.smul (contDiff_fst.sub contDiff_snd).contDiffAt

private lemma contDiffOn_stressletPress_prod_pde (c : ℝ³) (r : ℝ) (b : ℝ³) :
    ContDiffOn ℝ ∞
      (fun p : ℝ³ × ℝ³ ↦ stressletPress p.1 p.2 (particleNormal c r p.2) b)
      pdeOffDiagPairs := by
  refine isOpen_pdeOffDiagPairs.contDiffOn_iff.mpr fun p (hp : p.1 ≠ p.2) ↦ ?_
  have hsub : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
  have hn : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ ‖q.1 - q.2‖) p :=
    (contDiffAt_norm ℝ hsub).comp p (contDiff_fst.sub contDiff_snd).contDiffAt
  have hrp5 : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ ‖q.1 - q.2‖ ^ (-5 : ℝ)) p :=
    hn.rpow_const_of_ne (norm_ne_zero_iff.mpr hsub)
  have hrp3 : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ ‖q.1 - q.2‖ ^ (-3 : ℝ)) p :=
    hn.rpow_const_of_ne (norm_ne_zero_iff.mpr hsub)
  have hnormVec : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ r⁻¹ • (q.2 - c)) p :=
    ((contDiff_snd.sub contDiff_const).const_smul r⁻¹).contDiffAt
  have ha : ContDiffAt ℝ ∞
      (fun q : ℝ³ × ℝ³ ↦ ⟪q.1 - q.2, particleNormal c r q.2⟫_ℝ) p := by
    simpa [particleNormal_def] using (contDiff_fst.sub contDiff_snd).contDiffAt.inner ℝ hnormVec
  have hb : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ ⟪q.1 - q.2, b⟫_ℝ) p :=
    (contDiff_fst.sub contDiff_snd).contDiffAt.inner ℝ contDiffAt_const
  have hab : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ ⟪particleNormal c r q.2, b⟫_ℝ) p := by
    simpa [particleNormal_def] using hnormVec.inner ℝ contDiffAt_const
  have heq : (fun q : ℝ³ × ℝ³ ↦ stressletPress q.1 q.2 (particleNormal c r q.2) b) =
      fun q ↦ -(2 * Real.pi)⁻¹ *
        (3 * ‖q.1 - q.2‖ ^ (-5 : ℝ) * ⟪q.1 - q.2, particleNormal c r q.2⟫_ℝ *
          ⟪q.1 - q.2, b⟫_ℝ - ‖q.1 - q.2‖ ^ (-3 : ℝ) * ⟪particleNormal c r q.2, b⟫_ℝ) :=
    funext fun q ↦ stressletPress_def _ _ _ _
  rw [heq]
  exact contDiffAt_const.mul
    ((((contDiffAt_const.mul hrp5).mul ha).mul hb).sub (hrp3.mul hab))

private lemma integrable_and_integral_finset_sum_pde {α ι F : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨ih_int, ih_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    exact ⟨ha_int.add ih_int, by rw [integral_add ha_int ih_int, ih_eq]⟩

private lemma integral_finset_sum_pde {α ι F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ :=
  (integrable_and_integral_finset_sum_pde s hf).2

private lemma continuous_stressletPress_pdeSphereMap (c : ℝ³) {r : ℝ} (hr : 0 ≤ r) (b : ℝ³)
    {x : ℝ³} (hx : x ∉ Metric.sphere c r) :
    Continuous fun z : S² ↦
      stressletPress x (pdeSphereMap c r z) (particleNormal c r (pdeSphereMap c r z)) b := by
  have hdiff : Continuous fun z : S² ↦ x - pdeSphereMap c r z :=
    continuous_const.sub (continuous_pdeSphereMap c r)
  have hnz : ∀ z : S², ‖x - pdeSphereMap c r z‖ ≠ 0 := fun z hz ↦
    hx (sub_eq_zero.mp (norm_eq_zero.mp hz) ▸ pdeSphereMap_mem_sphere c hr z)
  have hnorm : Continuous fun z : S² ↦ r⁻¹ • (pdeSphereMap c r z - c) :=
    ((continuous_pdeSphereMap c r).sub continuous_const).const_smul r⁻¹
  simp_rw [stressletPress_def, particleNormal_def]
  exact continuous_const.mul ((((continuous_const.mul (hdiff.norm.rpow_const fun z ↦
    Or.inl (hnz z))).mul (hdiff.inner hnorm)).mul (hdiff.inner continuous_const)).sub
    ((hdiff.norm.rpow_const fun z ↦ Or.inl (hnz z)).mul (hnorm.inner continuous_const)))

private lemma tendsto_finset_sum_pde {ι α F : Type*} [AddCommMonoid F] [TopologicalSpace F]
    [ContinuousAdd F] (s : Finset ι) {f : ι → α → F} {l : Filter α} {b : ι → F}
    (hf : ∀ i ∈ s, Tendsto (fun x ↦ f i x) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Off-surface `C^∞` smoothness of `sphereStokesDLPress c r μ` on `(Metric.sphere c r)ᶜ`. -/
theorem contDiffOn_sphereStokesDLPress (c : ℝ³) {r : ℝ} (hr : 0 ≤ r) {μ : ℝ³ → ℝ³}
    (hμ : ContinuousOn μ (Metric.sphere c r)) :
    ContDiffOn ℝ ∞ (sphereStokesDLPress c r μ) (Metric.sphere c r)ᶜ := by
  have hm : Continuous (pdeSphereMap c r) := continuous_pdeSphereMap c r
  have hmem : ∀ z : S², pdeSphereMap c r z ∈ Metric.sphere c r := pdeSphereMap_mem_sphere c hr
  let term : Fin 3 → ℝ³ → ℝ := fun j x ↦
    r ^ 2 • ∫ z : S², μ (pdeSphereMap c r z) j •
      stressletPress x (pdeSphereMap c r z)
        (particleNormal c r (pdeSphereMap c r z)) (EuclideanSpace.single j 1)
      ∂(volume : Measure ℝ³).toSphere
  have hcd : ContDiffOn ℝ ∞ (fun x ↦ ∑ j : Fin 3, term j x) (Metric.sphere c r)ᶜ := by
    refine ContDiffOn.sum fun j _ ↦ ?_
    have hg : Integrable (fun z : S² ↦ μ (pdeSphereMap c r z) j)
        (volume : Measure ℝ³).toSphere :=
      integrable_toSphere_of_continuous_pde
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hμ.comp_continuous hm hmem))
    exact (TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := (⊤ : ℕ∞))
      (U := (Metric.sphere c r)ᶜ) hg hm isOpen_pdeOffDiagPairs
      (contDiffOn_stressletPress_prod_pde c r (EuclideanSpace.single j 1))
      fun x hx z (hEq : x = pdeSphereMap c r z) ↦ hx (hEq ▸ hmem z)).const_smul (r ^ 2)
  refine hcd.congr fun x hx ↦ ?_
  have hP_int (j : Fin 3) : Integrable (fun z : S² ↦ μ (pdeSphereMap c r z) j •
      stressletPress x (pdeSphereMap c r z)
        (particleNormal c r (pdeSphereMap c r z)) (EuclideanSpace.single j 1))
      (volume : Measure ℝ³).toSphere := by
    have hμc : Continuous fun z : S² ↦ μ (pdeSphereMap c r z) j :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hμ.comp_continuous hm hmem)
    exact integrable_toSphere_of_continuous_pde
      (hμc.smul (continuous_stressletPress_pdeSphereMap c hr (EuclideanSpace.single j 1) hx))
  rw [sphereStokesDLPress_def, sphereIntegral_def]
  have hid : (∑ j : Fin 3, term j x) = r ^ 2 * ∑ j : Fin 3, ∫ z : S²,
      μ (pdeSphereMap c r z) j • stressletPress x (pdeSphereMap c r z)
        (particleNormal c r (pdeSphereMap c r z)) (EuclideanSpace.single j 1)
      ∂(volume : Measure ℝ³).toSphere := by
    dsimp [term]; rw [← Finset.mul_sum]
  rw [hid, smul_eq_mul, ← integral_finset_sum_pde Finset.univ fun j _ ↦ hP_int j]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [pdeSphereMap, smul_eq_mul]
  exact stressletPress_sum_single x (c + r • (z : ℝ³))
    (particleNormal c r (c + r • (z : ℝ³))) (μ (c + r • (z : ℝ³)))

private lemma isHomogeneousStokesOn_finset_sum {ι : Type*} (s : Finset ι) {Ω : Set ℝ³}
    (hΩ : IsOpen Ω) {ν : ℝ} {u : ι → ℝ³ → ℝ³} {p : ι → ℝ³ → ℝ}
    (hst : ∀ i ∈ s, IsHomogeneousStokesOn Ω ν (u i) (p i)) :
    IsHomogeneousStokesOn Ω ν (fun x ↦ ∑ i ∈ s, u i x) (fun x ↦ ∑ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using TauCeti.PDE.isHomogeneousStokesOn_const Ω ν 0 0
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h1 := hst a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hst i (Finset.mem_insert_of_mem hi)
    have had := (isHomogeneousStokesOn_iff.mp h1).add hΩ (isHomogeneousStokesOn_iff.mp h2)
    rw [add_zero] at had
    exact isHomogeneousStokesOn_iff.mpr had

private lemma isHomogeneousStokesOn_sphereStokesDL_component (c : ℝ³) {r : ℝ} (hr : 0 ≤ r)
    {μ : ℝ³ → ℝ³} (hμ : ContinuousOn μ (Metric.sphere c r)) (j : Fin 3) :
    IsHomogeneousStokesOn (Metric.sphere c r)ᶜ 1
      (fun x ↦ ∫ z : S², μ (pdeSphereMap c r z) j •
        stressletKernel x (pdeSphereMap c r z)
          (particleNormal c r (pdeSphereMap c r z)) (EuclideanSpace.single j 1)
        ∂(volume : Measure ℝ³).toSphere)
      (fun x ↦ ∫ z : S², μ (pdeSphereMap c r z) j •
        stressletPress x (pdeSphereMap c r z)
          (particleNormal c r (pdeSphereMap c r z)) (EuclideanSpace.single j 1)
        ∂(volume : Measure ℝ³).toSphere) := by
  let Ω := (Metric.sphere c r)ᶜ
  have hΩ : IsOpen Ω := isClosed_sphere.isOpen_compl
  let hm := continuous_pdeSphereMap c r
  let hmem := pdeSphereMap_mem_sphere c hr
  let g : S² → ℝ := fun z ↦ μ (pdeSphereMap c r z) j
  let ι : S² → ℝ³ := pdeSphereMap c r
  let U : ℝ³ × ℝ³ → ℝ³ := fun p ↦
    stressletKernel p.1 p.2 (particleNormal c r p.2) (EuclideanSpace.single j 1)
  let P : ℝ³ × ℝ³ → ℝ := fun p ↦
    stressletPress p.1 p.2 (particleNormal c r p.2) (EuclideanSpace.single j 1)
  have hg : Integrable g (volume : Measure ℝ³).toSphere :=
    integrable_toSphere_of_continuous_pde
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hμ.comp_continuous hm hmem))
  have hU_cd : ContDiffOn ℝ ∞ U pdeOffDiagPairs :=
    contDiffOn_stressletKernel_prod_pde c r (EuclideanSpace.single j 1)
  have hP_cd : ContDiffOn ℝ ∞ P pdeOffDiagPairs :=
    contDiffOn_stressletPress_prod_pde c r (EuclideanSpace.single j 1)
  have hmem' : ∀ x ∈ Ω, ∀ z : S², (x, ι z) ∈ pdeOffDiagPairs := fun x hx z (hEq : x = ι z) ↦
    hx (hEq ▸ hmem z)
  have hu_cd := TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := (⊤ : ℕ∞))
    hg hm isOpen_pdeOffDiagPairs hU_cd hmem'
  have hp_cd := TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := (⊤ : ℕ∞))
    hg hm isOpen_pdeOffDiagPairs hP_cd hmem'
  let DU : ℝ³ × ℝ³ → (ℝ³ →L[ℝ] ℝ³) := fun p ↦ fderiv ℝ (fun w ↦ U (w, p.2)) p.1
  let D2U : ℝ³ × ℝ³ → (ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³) := fun p ↦ fderiv ℝ (fun w ↦ DU (w, p.2)) p.1
  let DP : ℝ³ × ℝ³ → (ℝ³ →L[ℝ] ℝ) := fun p ↦ fderiv ℝ (fun w ↦ P (w, p.2)) p.1
  have hDU_cd : ContDiffOn ℝ ∞ DU pdeOffDiagPairs := by
    have hU' : ContDiffOn ℝ (∞ + 1) U pdeOffDiagPairs := by simpa using hU_cd
    exact hU'.fderiv_partial_of_isOpen isOpen_pdeOffDiagPairs
  have hD2U_cont : ContinuousOn D2U pdeOffDiagPairs :=
    ((hDU_cd.of_le (by simp)).fderiv_partial_of_isOpen (m := 0)
      isOpen_pdeOffDiagPairs).continuousOn
  have hDU_cont : ContinuousOn DU pdeOffDiagPairs := hDU_cd.continuousOn
  have hDP_cont : ContinuousOn DP pdeOffDiagPairs :=
    ((hP_cd.of_le (by simp)).fderiv_partial_of_isOpen (m := 0)
      isOpen_pdeOffDiagPairs).continuousOn
  rw [isHomogeneousStokesOn_iff, isClassicalStokesSolutionOn_iff]
  refine ⟨hu_cd.of_le (by simp), hp_cd.differentiableOn (by simp), fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · have hfd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hg hm isOpen_pdeOffDiagPairs
      (hU_cd.of_le (by simp)) (hmem' x hx)
    have hint : Integrable (fun z : S² ↦ g z • DU (x, ι z)) (volume : Measure ℝ³).toSphere :=
      TauCeti.integrable_smul_of_continuousOn hg hm hDU_cont (hmem' x hx)
    have hfd_eq : (∫ y : S², g y • fderiv ℝ (fun w ↦ U (w, pdeSphereMap c r y)) x
        ∂(volume : Measure ℝ³).toSphere) =
        ∫ y : S², g y • DU (x, ι y) ∂(volume : Measure ℝ³).toSphere := rfl
    rw [pointwiseDiv_apply, hfd.fderiv, hfd_eq, ← TauCeti.traceCLM_apply,
      ← (TauCeti.traceCLM ℝ ℝ³).integral_comp_comm hint]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ ?_)
    have hsm : TauCeti.traceCLM ℝ ℝ³ (g z • DU (x, ι z)) =
        g z * pointwiseDiv (fun w ↦ U (w, ι z)) x := by
      rw [map_smul, smul_eq_mul, TauCeti.traceCLM_apply]; rfl
    have hstz := isHomogeneousStokesOn_iff.mp (isHomogeneousStokesOn_stressletKernel (ι z)
      (particleNormal c r (ι z)) (EuclideanSpace.single j 1))
    dsimp only
    rw [hsm, hstz.pointwiseDiv_eq_zero (hmem' x hx z), mul_zero]
    rfl
  · have hfd_u : fderiv ℝ (fun w ↦ ∫ z : S², g z • U (w, ι z) ∂(volume : Measure ℝ³).toSphere)
        =ᶠ[𝓝 x] fun w ↦ ∫ z : S², g z • DU (w, ι z) ∂(volume : Measure ℝ³).toSphere := by
      filter_upwards [hΩ.mem_nhds hx] with w hw
      exact (TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hg hm isOpen_pdeOffDiagPairs
        (hU_cd.of_le (by simp)) (hmem' w hw)).fderiv
    have hfd2 := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hg hm isOpen_pdeOffDiagPairs
      (hDU_cd.of_le (by simp)) (hmem' x hx)
    have hfd2_eq : fderiv ℝ (fderiv ℝ (fun w ↦
        ∫ z : S², g z • U (w, ι z) ∂(volume : Measure ℝ³).toSphere)) x =
        ∫ z : S², g z • D2U (x, ι z) ∂(volume : Measure ℝ³).toSphere := by
      rw [hfd_u.fderiv_eq, hfd2.fderiv]
    have hint2 : Integrable (fun z : S² ↦ g z • D2U (x, ι z)) (volume : Measure ℝ³).toSphere :=
      TauCeti.integrable_smul_of_continuousOn hg hm hD2U_cont (hmem' x hx)
    have hlap_eq : Δ (fun w ↦ ∫ z : S², g z • U (w, ι z) ∂(volume : Measure ℝ³).toSphere) x =
        ∫ z : S², g z • Δ (fun w ↦ U (w, ι z)) x ∂(volume : Measure ℝ³).toSphere := by
      rw [TauCeti.laplacian_eq_traceL, hfd2_eq, ← TauCeti.traceL.integral_comp_comm hint2]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [(TauCeti.traceL : (ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³) →L[ℝ] ℝ³).map_smul, TauCeti.laplacian_eq_traceL]
    have hfd_p := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hg hm isOpen_pdeOffDiagPairs
      (hP_cd.of_le (by simp)) (hmem' x hx)
    have hintP : Integrable (fun z : S² ↦ g z • DP (x, ι z)) (volume : Measure ℝ³).toSphere :=
      TauCeti.integrable_smul_of_continuousOn hg hm hDP_cont (hmem' x hx)
    have hfd_p_eq : fderiv ℝ (fun w ↦
        ∫ z : S², g z • P (w, ι z) ∂(volume : Measure ℝ³).toSphere) x =
        ∫ z : S², g z • DP (x, ι z) ∂(volume : Measure ℝ³).toSphere := hfd_p.fderiv
    have hgrad_eq : ∇ (fun w ↦ ∫ z : S², g z • P (w, ι z) ∂(volume : Measure ℝ³).toSphere) x =
        ∫ z : S², g z • ∇ (fun w ↦ P (w, ι z)) x ∂(volume : Measure ℝ³).toSphere := by
      change (toDual ℝ ℝ³).symm.toContinuousLinearMap (fderiv ℝ _ x) = _
      rw [hfd_p_eq, ← (toDual ℝ ℝ³).symm.toContinuousLinearMap.integral_comp_comm hintP]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only; rw [map_smul]; rfl
    have hint_Δ : Integrable (fun z : S² ↦ g z • Δ (fun w ↦ U (w, ι z)) x)
        (volume : Measure ℝ³).toSphere := by
      have heq : (fun z : S² ↦ g z • Δ (fun w ↦ U (w, ι z)) x) =
          fun z ↦ TauCeti.traceL (g z • D2U (x, ι z)) := funext fun z ↦ by
        rw [(TauCeti.traceL : (ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³) →L[ℝ] ℝ³).map_smul,
          TauCeti.laplacian_eq_traceL]
      rw [heq]; exact TauCeti.traceL.integrable_comp hint2
    have hint_g : Integrable (fun z : S² ↦ g z • ∇ (fun w ↦ P (w, ι z)) x)
        (volume : Measure ℝ³).toSphere := by
      have heq : (fun z : S² ↦ g z • ∇ (fun w ↦ P (w, ι z)) x) =
          fun z ↦ (toDual ℝ ℝ³).symm.toContinuousLinearMap (g z • DP (x, ι z)) :=
        funext fun z ↦ by dsimp only [DP, ι]; rw [map_smul]; rfl
      rw [heq]; exact (toDual ℝ ℝ³).symm.toContinuousLinearMap.integrable_comp hintP
    rw [stokesResidual_def, one_smul, hlap_eq, hgrad_eq, neg_add_eq_sub,
      ← integral_sub hint_g hint_Δ, Pi.zero_apply]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ ?_)
    have hstz := isHomogeneousStokesOn_iff.mp (isHomogeneousStokesOn_stressletKernel (ι z)
      (particleNormal c r (ι z)) (EuclideanSpace.single j 1))
    have hres := hstz.stokesResidual_eq (hmem' x hx z)
    rw [stokesResidual_def, one_smul, neg_add_eq_sub, Pi.zero_apply] at hres
    dsimp only
    rw [← smul_sub, hres, smul_zero]
    rfl

/-- Off-surface Stokes PDE satisfaction of `(sphereStokesDL c r μ, sphereStokesDLPress c r μ)`
on `(Metric.sphere c r)ᶜ`. -/
theorem isHomogeneousStokesOn_sphereStokesDL (c : ℝ³) {r : ℝ} (hr : 0 ≤ r) {μ : ℝ³ → ℝ³}
    (hμ : ContinuousOn μ (Metric.sphere c r)) :
    IsHomogeneousStokesOn (Metric.sphere c r)ᶜ 1
      (sphereStokesDL c r μ) (sphereStokesDLPress c r μ) := by
  have hΩ : IsOpen (Metric.sphere c r)ᶜ := isClosed_sphere.isOpen_compl
  have hm := continuous_pdeSphereMap c r
  have hmem := pdeSphereMap_mem_sphere c hr
  let uTerm : Fin 3 → ℝ³ → ℝ³ := fun j x ↦
    r ^ 2 • ∫ z : S², μ (pdeSphereMap c r z) j •
      stressletKernel x (pdeSphereMap c r z)
        (particleNormal c r (pdeSphereMap c r z)) (EuclideanSpace.single j 1)
      ∂(volume : Measure ℝ³).toSphere
  let pTerm : Fin 3 → ℝ³ → ℝ := fun j x ↦
    r ^ 2 • ∫ z : S², μ (pdeSphereMap c r z) j •
      stressletPress x (pdeSphereMap c r z)
        (particleNormal c r (pdeSphereMap c r z)) (EuclideanSpace.single j 1)
      ∂(volume : Measure ℝ³).toSphere
  have hsum : IsHomogeneousStokesOn (Metric.sphere c r)ᶜ 1
      (fun x ↦ ∑ j : Fin 3, uTerm j x) (fun x ↦ ∑ j : Fin 3, pTerm j x) := by
    refine isHomogeneousStokesOn_finset_sum Finset.univ hΩ fun j _ ↦ ?_
    have hc := (isHomogeneousStokesOn_iff.mp
      (isHomogeneousStokesOn_sphereStokesDL_component c hr hμ j)).smul hΩ (r ^ 2)
    rw [smul_zero] at hc
    exact isHomogeneousStokesOn_iff.mpr hc
  have hu_eq : (fun x ↦ ∑ j : Fin 3, uTerm j x) =ᶠ[𝓝ˢ (Metric.sphere c r)ᶜ]
      sphereStokesDL c r μ := by
    filter_upwards [hΩ.mem_nhdsSet.mpr subset_rfl] with x hx
    have hK_int (j : Fin 3) : Integrable (fun z : S² ↦ μ (pdeSphereMap c r z) j •
        stressletKernel x (pdeSphereMap c r z)
          (particleNormal c r (pdeSphereMap c r z)) (EuclideanSpace.single j 1))
        (volume : Measure ℝ³).toSphere := by
      have hμc : Continuous fun z : S² ↦ μ (pdeSphereMap c r z) j :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hμ.comp_continuous hm hmem)
      have hK_off : Continuous fun z : S² ↦ stressletKernel x (pdeSphereMap c r z)
          (particleNormal c r (pdeSphereMap c r z)) (EuclideanSpace.single j 1) :=
        ((contDiffOn_stressletKernel_prod_pde c r
            (EuclideanSpace.single j 1)).continuousOn.comp_continuous
          (continuous_const.prodMk hm) fun z (hEq : x = pdeSphereMap c r z) ↦ hx (hEq ▸ hmem z))
      exact integrable_toSphere_of_continuous_pde (hμc.smul hK_off)
    rw [sphereStokesDL_def, sphereIntegral_def]
    dsimp [uTerm]
    rw [← Finset.smul_sum, ← integral_finset_sum_pde Finset.univ fun j _ ↦ hK_int j]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    exact (stressletKernel_sum_single_pde x (pdeSphereMap c r z)
      (particleNormal c r (pdeSphereMap c r z)) (μ (pdeSphereMap c r z))).symm
  have hp_eq : (fun x ↦ ∑ j : Fin 3, pTerm j x) =ᶠ[𝓝ˢ (Metric.sphere c r)ᶜ]
      sphereStokesDLPress c r μ := by
    filter_upwards [hΩ.mem_nhdsSet.mpr subset_rfl] with x hx
    have hP_int (j : Fin 3) : Integrable (fun z : S² ↦ μ (pdeSphereMap c r z) j *
        stressletPress x (pdeSphereMap c r z)
          (particleNormal c r (pdeSphereMap c r z)) (EuclideanSpace.single j 1))
        (volume : Measure ℝ³).toSphere := by
      have hμc : Continuous fun z : S² ↦ μ (pdeSphereMap c r z) j :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hμ.comp_continuous hm hmem)
      exact integrable_toSphere_of_continuous_pde
        (hμc.mul (continuous_stressletPress_pdeSphereMap c hr (EuclideanSpace.single j 1) hx))
    rw [sphereStokesDLPress_def, sphereIntegral_def]
    dsimp [pTerm]
    rw [← Finset.mul_sum, ← integral_finset_sum_pde Finset.univ fun j _ ↦ hP_int j]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    exact (stressletPress_sum_single x (pdeSphereMap c r z)
      (particleNormal c r (pdeSphereMap c r z)) (μ (pdeSphereMap c r z))).symm
  rw [isHomogeneousStokesOn_iff, isClassicalStokesSolutionOn_iff] at hsum ⊢
  refine ⟨hsum.1.congr fun x hx ↦ (hu_eq.filter_mono (nhds_le_nhdsSet hx)).eq_of_nhds.symm,
    hsum.2.1.congr fun x hx ↦ (hp_eq.filter_mono (nhds_le_nhdsSet hx)).eq_of_nhds.symm,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hxU := (hu_eq.filter_mono (nhds_le_nhdsSet hx)).symm
    rw [pointwiseDiv_apply, hxU.fderiv_eq, ← pointwiseDiv_apply]; exact hsum.2.2.1 x hx
  · have hxU := (hu_eq.filter_mono (nhds_le_nhdsSet hx)).symm
    have hxP := (hp_eq.filter_mono (nhds_le_nhdsSet hx)).symm
    have hgrad : ∇ (sphereStokesDLPress c r μ) x = ∇ (fun y ↦ ∑ j : Fin 3, pTerm j y) x := by
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [inner_gradient_left, inner_gradient_left, hxP.fderiv_eq]
    rw [stokesResidual_def, (laplacian_congr_nhds hxU).eq_of_nhds, hgrad, ← stokesResidual_def]
    exact hsum.2.2.2 x hx

/-- Smoothness and homogeneous Stokes PDE satisfaction of `(particleCompletionV c r μk,
particleCompletionPress c r μk)` on `{c}ᶜ`. -/
theorem contDiffOn_particleCompletionV (c : ℝ³) (r : ℝ) (μk : ℝ³ → ℝ³) :
    ContDiffOn ℝ ∞ (particleCompletionV c r μk) ({c}ᶜ : Set ℝ³) := by
  let f : ℝ³ := sphereIntegral c r μk
  let q : ℝ³ := sphereIntegral c r (fun y ↦ cross3 (y - c) (μk y))
  have h1 : ContDiffOn ℝ ∞ (fun x ↦ stokesletKernel x c f) ({c}ᶜ : Set ℝ³) := by
    have heq : (fun x ↦ stokesletKernel x c f) = fun x ↦ stokesletVel 3 1 f (x - c) :=
      funext fun x ↦ stokesletKernel_apply_eq_stokesletVel x c f
    rw [heq]
    exact (contDiffOn_stokesletVel 3 1 f).comp (contDiffOn_id.sub contDiffOn_const)
      fun _ hx ↦ sub_ne_zero.mpr hx
  have h2 : ContDiffOn ℝ ∞ (fun x ↦ rotletKernel x c q) ({c}ᶜ : Set ℝ³) := by
    have heq : (fun w ↦ rotletKernel w c q) =
        fun w ↦ (8 * Real.pi)⁻¹ • (‖w - c‖ ^ (-3 : ℝ) • cross3CLM_pde q (w - c)) :=
      funext fun w ↦ rotletKernel_def w c q
    rw [heq]
    refine isOpen_ne.contDiffOn_iff.mpr fun x (hx : x ≠ c) ↦ ?_
    have hsub : x - c ≠ 0 := sub_ne_zero.mpr hx
    have hnorm : ContDiffAt ℝ ∞ (fun w : ℝ³ ↦ ‖w - c‖) x :=
      (contDiffAt_norm ℝ hsub).comp x (contDiff_id.sub contDiff_const).contDiffAt
    have hrp : ContDiffAt ℝ ∞ (fun w : ℝ³ ↦ ‖w - c‖ ^ (-3 : ℝ)) x :=
      hnorm.rpow_const_of_ne (norm_ne_zero_iff.mpr hsub)
    have hlin : ContDiffAt ℝ ∞ (fun w : ℝ³ ↦ cross3CLM_pde q (w - c)) x :=
      (cross3CLM_pde q).contDiff.contDiffAt.comp x (contDiff_id.sub contDiff_const).contDiffAt
    exact ((hrp.smul hlin).const_smul (8 * Real.pi)⁻¹).contDiffWithinAt
  exact (h1.add h2).congr fun x _ ↦ by
    dsimp only [f, q]
    exact particleCompletionV_def c r μk x

theorem contDiffOn_particleCompletionPress (c : ℝ³) (r : ℝ) (μk : ℝ³ → ℝ³) :
    ContDiffOn ℝ ∞ (particleCompletionPress c r μk) ({c}ᶜ : Set ℝ³) := by
  have heq : particleCompletionPress c r μk =
      fun x ↦ stokesletPress 3 (sphereIntegral c r μk) (x - c) :=
    funext (particleCompletionPress_def c r μk)
  rw [heq]
  exact (contDiffOn_stokesletPress 3 _).comp (contDiffOn_id.sub contDiffOn_const)
    fun _ hx ↦ sub_ne_zero.mpr hx

theorem isHomogeneousStokesOn_particleCompletionV (c : ℝ³) (r : ℝ) (μk : ℝ³ → ℝ³) :
    IsHomogeneousStokesOn ({c}ᶜ : Set ℝ³) 1
      (particleCompletionV c r μk) (particleCompletionPress c r μk) := by
  let f : ℝ³ := sphereIntegral c r μk
  let q : ℝ³ := sphereIntegral c r (fun y ↦ cross3 (y - c) (μk y))
  have hst0 := isHomogeneousStokesOn_comp_sub_right
    (TauCeti.PDE.isHomogeneousStokesOn_stokeslet (by decide : 3 ≤ 3) zero_lt_one f) c
  have hst : IsHomogeneousStokesOn ({c}ᶜ : Set ℝ³) 1
      (fun x ↦ stokesletKernel x c f) (fun x ↦ stokesletPress 3 f (x - c)) := by
    have heq : (fun x ↦ stokesletKernel x c f) = fun x ↦ stokesletVel 3 1 f (x - c) :=
      funext fun x ↦ stokesletKernel_apply_eq_stokesletVel x c f
    simpa only [heq] using hst0
  have hrot := isHomogeneousStokesOn_rotletKernel 1 c q
  have hcomb := (isHomogeneousStokesOn_iff.mp hst).add isOpen_ne (isHomogeneousStokesOn_iff.mp hrot)
  rw [add_zero] at hcomb
  have hu : particleCompletionV c r μk =
      (fun x ↦ stokesletKernel x c f) + fun x ↦ rotletKernel x c q :=
    funext fun x ↦ particleCompletionV_def c r μk x
  have hp : particleCompletionPress c r μk = (fun x ↦ stokesletPress 3 f (x - c)) + 0 :=
    funext fun x ↦ by rw [particleCompletionPress_def, Pi.add_apply, Pi.zero_apply, add_zero]
  rw [hu, hp]
  exact isHomogeneousStokesOn_iff.mpr hcomb

/-- Off-singularity continuity of `particleCompletionV`. -/
theorem tendsto_particleCompletionV_of_ne (c : ℝ³) (r : ℝ) (μk : ℝ³ → ℝ³)
    {x₀ : ℝ³} (hx₀ : x₀ ≠ c) :
    Tendsto (particleCompletionV c r μk) (𝓝 x₀) (𝓝 (particleCompletionV c r μk x₀)) :=
  ((contDiffOn_particleCompletionV c r μk).continuousOn.continuousAt
    (isOpen_ne.mem_nhds hx₀)).tendsto

/-- Off-surface continuity of `stokesDL`. -/
theorem tendsto_stokesDL_of_notMem {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ}
    (hr : ∀ i, 0 ≤ r i) {μ : ℝ³ → ℝ³} (hμ : ∀ i, ContinuousOn μ (particleSurface (c i) (r i)))
    {x₀ : ℝ³} (hx₀ : x₀ ∉ unionSurfaces c r) :
    Tendsto (stokesDL c r μ) (𝓝 x₀) (𝓝 (stokesDL c r μ x₀)) := by
  have hind : ∀ i : Fin M,
      Tendsto (sphereStokesDL (c i) (r i) μ) (𝓝 x₀) (𝓝 (sphereStokesDL (c i) (r i) μ x₀)) :=
    fun i ↦ tendsto_sphereStokesDL_of_notMem (c i) (hr i)
      (by simpa only [particleSurface_def] using hμ i)
      fun hm ↦ hx₀ (by
        rw [unionSurfaces_def, Set.mem_iUnion]
        exact ⟨i, by simpa only [particleSurface_def] using hm⟩)
  have heq : stokesDL c r μ = fun x ↦ ∑ i : Fin M, sphereStokesDL (c i) (r i) μ x :=
    funext (stokesDL_eq_sum_sphereStokesDL c r μ)
  rw [heq]
  exact tendsto_finset_sum_pde Finset.univ fun i _ ↦ hind i

private lemma exteriorDomain_subset_compl_confiningShell {M : ℕ} {c : Fin M → ℝ³}
    {r : Fin M → ℝ} {RInf : ℝ} :
    exteriorDomain c r (some RInf) ⊆ (confiningShell (some RInf))ᶜ := fun x hx hm ↦ by
  rw [exteriorDomain_def, shellInterior_some, Set.mem_sdiff, Metric.mem_ball, dist_zero_right] at hx
  rw [confiningShell_some, Metric.mem_sphere, dist_zero_right] at hm
  linarith [hx.1]

private lemma exteriorDomain_subset_compl_particleSurface {M : ℕ} {c : Fin M → ℝ³}
    {r : Fin M → ℝ} {RInf : ℝ} (i : Fin M) :
    exteriorDomain c r (some RInf) ⊆ (Metric.sphere (c i) (r i))ᶜ := fun x hx hm ↦ by
  rw [exteriorDomain_def, Set.mem_sdiff, Set.mem_iUnion] at hx
  exact hx.2 ⟨i, Metric.sphere_subset_closedBall hm⟩

private lemma exteriorDomain_subset_compl_center {M : ℕ} {c : Fin M → ℝ³}
    {r : Fin M → ℝ} (hr : ∀ i, 0 < r i) {RInf : ℝ} (i : Fin M) :
    exteriorDomain c r (some RInf) ⊆ ({c i}ᶜ : Set ℝ³) := fun x hx hm ↦ by
  rw [exteriorDomain_def, Set.mem_sdiff, Set.mem_iUnion] at hx
  exact hx.2 ⟨i, by rw [mem_closedBall, dist_eq_norm, hm, sub_self, norm_zero]; exact (hr i).le⟩

/-- `C^∞` smoothness of `phoreticStokesAnsatz` and `phoreticStokesAnsatzPress` on
`exteriorDomain c r (some RInf)`. -/
theorem contDiffOn_phoreticStokesAnsatz {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ} {RInf : ℝ}
    (hS : IsParticleSuspension c r (some RInf)) {μInf μRB : ℝ³ → ℝ³}
    (hμInf : ContinuousOn μInf (confiningShell (some RInf)))
    (hμRB : ∀ i, ContinuousOn μRB (particleSurface (c i) (r i))) :
    ContDiffOn ℝ ∞ (phoreticStokesAnsatz c r RInf μInf μRB)
        (exteriorDomain c r (some RInf)) ∧
      ContDiffOn ℝ ∞ (phoreticStokesAnsatzPress c r RInf μInf μRB)
        (exteriorDomain c r (some RInf)) := by
  have hr : ∀ i, 0 < r i := (isDisjointParticles_iff.mp (isParticleSuspension_iff.mp hS).1).1
  have hRInf : 0 < RInf :=
    (isConfinedParticles_some c r RInf |>.mp (isParticleSuspension_iff.mp hS).2).1
  have hμInf' : ContinuousOn μInf (Metric.sphere 0 RInf) := by
    simpa [confiningShell_some] using hμInf
  have hsh_u : ContDiffOn ℝ ∞ (shellStokesDL RInf μInf)
      (exteriorDomain c r (some RInf)) := by
    have heq : shellStokesDL RInf μInf = sphereStokesDL 0 RInf μInf :=
      funext (shellStokesDL_eq_sphereStokesDL RInf μInf)
    rw [heq]
    exact (contDiffOn_sphereStokesDL 0 hRInf.le hμInf').mono
      (by simpa [confiningShell_some] using
        exteriorDomain_subset_compl_confiningShell (c := c) (r := r) (RInf := RInf))
  have hsh_p : ContDiffOn ℝ ∞ (shellStokesDLPress RInf μInf)
      (exteriorDomain c r (some RInf)) := by
    have heq : shellStokesDLPress RInf μInf = sphereStokesDLPress 0 RInf μInf :=
      funext (shellStokesDLPress_def RInf μInf)
    rw [heq]
    exact (contDiffOn_sphereStokesDLPress 0 hRInf.le hμInf').mono
      (by simpa [confiningShell_some] using
        exteriorDomain_subset_compl_confiningShell (c := c) (r := r) (RInf := RInf))
  have hdl_u : ContDiffOn ℝ ∞ (stokesDL c r μRB) (exteriorDomain c r (some RInf)) := by
    have heq : stokesDL c r μRB = fun x ↦ ∑ i : Fin M, sphereStokesDL (c i) (r i) μRB x :=
      funext (stokesDL_eq_sum_sphereStokesDL c r μRB)
    rw [heq]
    exact ContDiffOn.sum fun i _ ↦
      (contDiffOn_sphereStokesDL (c i) (hr i).le
        (by simpa only [particleSurface_def] using hμRB i)).mono
        (exteriorDomain_subset_compl_particleSurface i)
  have hdl_p : ContDiffOn ℝ ∞ (stokesDLPress c r μRB)
      (exteriorDomain c r (some RInf)) := by
    have heq : stokesDLPress c r μRB = fun x ↦ ∑ i : Fin M, sphereStokesDLPress (c i) (r i) μRB x :=
      funext (stokesDLPress_def c r μRB)
    rw [heq]
    exact ContDiffOn.sum fun i _ ↦
      (contDiffOn_sphereStokesDLPress (c i) (hr i).le
        (by simpa only [particleSurface_def] using hμRB i)).mono
        (exteriorDomain_subset_compl_particleSurface i)
  have hcomp_u : ContDiffOn ℝ ∞ (fun x ↦ ∑ k : Fin M, particleCompletionV (c k) (r k) μRB x)
      (exteriorDomain c r (some RInf)) :=
    ContDiffOn.sum fun k _ ↦
      (contDiffOn_particleCompletionV (c k) (r k) μRB).mono
        (exteriorDomain_subset_compl_center hr k)
  have hcomp_p : ContDiffOn ℝ ∞
      (fun x ↦ ∑ k : Fin M, particleCompletionPress (c k) (r k) μRB x)
      (exteriorDomain c r (some RInf)) :=
    ContDiffOn.sum fun k _ ↦
      (contDiffOn_particleCompletionPress (c k) (r k) μRB).mono
        (exteriorDomain_subset_compl_center hr k)
  exact ⟨(hsh_u.add hdl_u).add hcomp_u, (hsh_p.add hdl_p).add hcomp_p⟩

/-- Homogeneous classical Stokes PDE satisfaction of `(phoreticStokesAnsatz,
phoreticStokesAnsatzPress)` on `exteriorDomain c r (some RInf)`. -/
theorem isHomogeneousStokesOn_phoreticStokesAnsatz {M : ℕ} {c : Fin M → ℝ³} {r : Fin M → ℝ}
    {RInf : ℝ} (hS : IsParticleSuspension c r (some RInf)) {μInf μRB : ℝ³ → ℝ³}
    (hμInf : ContinuousOn μInf (confiningShell (some RInf)))
    (hμRB : ∀ i, ContinuousOn μRB (particleSurface (c i) (r i))) :
    IsHomogeneousStokesOn (exteriorDomain c r (some RInf)) 1
      (phoreticStokesAnsatz c r RInf μInf μRB)
      (phoreticStokesAnsatzPress c r RInf μInf μRB) := by
  have hr : ∀ i, 0 < r i := (isDisjointParticles_iff.mp (isParticleSuspension_iff.mp hS).1).1
  have hRInf : 0 < RInf :=
    (isConfinedParticles_some c r RInf |>.mp (isParticleSuspension_iff.mp hS).2).1
  have hΩ := isOpen_exteriorDomain c r (some RInf)
  have hμInf' : ContinuousOn μInf (Metric.sphere 0 RInf) := by
    simpa [confiningShell_some] using hμInf
  have hsh : IsHomogeneousStokesOn (exteriorDomain c r (some RInf)) 1
      (shellStokesDL RInf μInf) (shellStokesDLPress RInf μInf) := by
    have hu : shellStokesDL RInf μInf = sphereStokesDL 0 RInf μInf :=
      funext (shellStokesDL_eq_sphereStokesDL RInf μInf)
    have hp : shellStokesDLPress RInf μInf = sphereStokesDLPress 0 RInf μInf :=
      funext (shellStokesDLPress_def RInf μInf)
    rw [hu, hp]
    exact (isHomogeneousStokesOn_sphereStokesDL 0 hRInf.le hμInf').mono
      (by simpa [confiningShell_some] using
        exteriorDomain_subset_compl_confiningShell (c := c) (r := r) (RInf := RInf))
  have hdl : IsHomogeneousStokesOn (exteriorDomain c r (some RInf)) 1
      (stokesDL c r μRB) (stokesDLPress c r μRB) := by
    have hu : stokesDL c r μRB = fun x ↦ ∑ i : Fin M, sphereStokesDL (c i) (r i) μRB x :=
      funext (stokesDL_eq_sum_sphereStokesDL c r μRB)
    have hp : stokesDLPress c r μRB = fun x ↦ ∑ i : Fin M, sphereStokesDLPress (c i) (r i) μRB x :=
      funext (stokesDLPress_def c r μRB)
    rw [hu, hp]
    exact isHomogeneousStokesOn_finset_sum Finset.univ hΩ fun i _ ↦
      (isHomogeneousStokesOn_sphereStokesDL (c i) (hr i).le
        (by simpa only [particleSurface_def] using hμRB i)).mono
        (exteriorDomain_subset_compl_particleSurface i)
  have hcomp : IsHomogeneousStokesOn (exteriorDomain c r (some RInf)) 1
      (fun x ↦ ∑ k : Fin M, particleCompletionV (c k) (r k) μRB x)
      (fun x ↦ ∑ k : Fin M, particleCompletionPress (c k) (r k) μRB x) :=
    isHomogeneousStokesOn_finset_sum Finset.univ hΩ fun k _ ↦
      (isHomogeneousStokesOn_particleCompletionV (c k) (r k) μRB).mono
        (exteriorDomain_subset_compl_center hr k)
  have hcomb :=
    ((isHomogeneousStokesOn_iff.mp hsh).add hΩ (isHomogeneousStokesOn_iff.mp hdl)).add hΩ
      (isHomogeneousStokesOn_iff.mp hcomp)
  rw [add_zero, add_zero] at hcomb
  have hu : phoreticStokesAnsatz c r RInf μInf μRB =
      shellStokesDL RInf μInf + stokesDL c r μRB +
        fun x ↦ ∑ k : Fin M, particleCompletionV (c k) (r k) μRB x :=
    funext fun x ↦ phoreticStokesAnsatz_def c r RInf μInf μRB x
  have hp : phoreticStokesAnsatzPress c r RInf μInf μRB =
      shellStokesDLPress RInf μInf + stokesDLPress c r μRB +
        fun x ↦ ∑ k : Fin M, particleCompletionPress (c k) (r k) μRB x :=
    funext fun x ↦ phoreticStokesAnsatzPress_def c r RInf μInf μRB x
  rw [hu, hp]
  exact isHomogeneousStokesOn_iff.mpr hcomb

end StokesLayerPDE

end Papers.arxiv_2104_14068

end
