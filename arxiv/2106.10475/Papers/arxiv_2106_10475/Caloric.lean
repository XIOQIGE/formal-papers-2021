module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessia E. Kogoj, Ermanno Lanconelli, "On
   the Perron solution of the caloric Dirichlet problem: an elementary approach",
   arXiv:2106.10475, https://arxiv.org/abs/2106.10475, DOI:
   https://doi.org/10.1007/s00028-022-00795-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2106_10475.Defs
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Formal Adjoint Heat Operator and Caloric Functions

This module defines the formal adjoint heat operator $H^* = \Delta_x + \partial_t$, proves
Green-type integration by parts against compactly supported smooth test functions, and defines the
predicates and $\mathbb{R}$-linear space $\mathscr{C}(\Omega)$ of caloric functions
(`arXiv:2106.10475v1`, Section 1 and Appendix A).

## Main declarations

* `Papers.arxiv_2106_10475.heatAdjointOp`: the formal adjoint operator
  $H^* = \Delta_x + \partial_t$, together with reflection identities (`heatOp_comp_sub_left`,
  `heatAdjointOp_comp_sub_left`) and integration by parts
  (`integral_heatOp_mul_eq_integral_mul_heatAdjointOp`).
* `Papers.arxiv_2106_10475.IsCaloricOn`: smooth ($C^\infty$) solutions of $H u = 0$ on $\Omega$.
* `Papers.arxiv_2106_10475.caloricSubmodule`: the $\mathbb{R}$-linear space $\mathscr{C}(\Omega)$
  of caloric functions on an open set $\Omega \subseteq \mathbb{R}^{N+1}$.

## Source correspondence

* Section 1 (`dirichlet.tex`, lines 109–110): caloric functions and the linear space
  $\mathscr{C}(\Omega)$ on open $\Omega \subseteq \mathbb{R}^{N+1}$.
* Appendix A (`dirichlet.tex`, lines 272–281): formal adjoint $H^* = \Delta + \partial_t$,
  integration by parts $\int_D (H u)\varphi = \int_D u (H^*\varphi)$, and pointwise vanishing of
  $H u$ from distributional vanishing.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_10475

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Distributions

/-! ### 1. Formal Adjoint $H^* = \Delta_x + \partial_t$ and Integration by Parts -/

/-- The formal adjoint $H^* u(x, t) = \Delta_x u(x, t) + \partial_t u(x, t)$ of the heat operator
on $\mathbb{R}^N \times \mathbb{R}$. -/
def heatAdjointOp {N : ℕ} (u : SpaceTime N → ℝ) (z : SpaceTime N) : ℝ :=
  Laplacian.laplacian (fun x ↦ u (x, z.2)) z.1 + deriv (fun t ↦ u (z.1, t)) z.2

/-- Pointwise unfolding of `heatAdjointOp` into the spatial Laplacian plus the time derivative. -/
theorem heatAdjointOp_def {N : ℕ} (u : SpaceTime N → ℝ) (z : SpaceTime N) :
    heatAdjointOp u z =
      Laplacian.laplacian (fun x ↦ u (x, z.2)) z.1 + deriv (fun t ↦ u (z.1, t)) z.2 := by
  rw [heatAdjointOp]

@[simp]
theorem heatAdjointOp_const {N : ℕ} (c : ℝ) (z : SpaceTime N) :
    heatAdjointOp (fun _ : SpaceTime N ↦ c) z = 0 := by simp [heatAdjointOp]

@[simp]
theorem heatAdjointOp_zero {N : ℕ} (z : SpaceTime N) :
    heatAdjointOp (0 : SpaceTime N → ℝ) z = 0 := heatAdjointOp_const 0 z

/-- The formal adjoint operator $H^*$ commutes with negation. -/
theorem heatAdjointOp_neg {N : ℕ} (u : SpaceTime N → ℝ) (z : SpaceTime N) :
    heatAdjointOp (-u) z = -heatAdjointOp u z := by
  rw [heatAdjointOp_def, heatAdjointOp_def]
  change Δ (-(fun x ↦ u (x, z.2))) z.1 + deriv (fun t ↦ -u (z.1, t)) z.2 = _
  rw [congrFun laplacian_neg z.1, Pi.neg_apply, deriv.fun_neg]; ring

/-- Locality of $H^*$: if $u$ and $v$ agree near $z$, then $H^* u(z) = H^* v(z)$. -/
theorem heatAdjointOp_congr_nhds {N : ℕ} {u v : SpaceTime N → ℝ} {z : SpaceTime N}
    (h : u =ᶠ[𝓝 z] v) : heatAdjointOp u z = heatAdjointOp v z := by
  have hx : (fun x ↦ u (x, z.2)) =ᶠ[𝓝 z.1] (fun x ↦ v (x, z.2)) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually h
  have ht : (fun t ↦ u (z.1, t)) =ᶠ[𝓝 z.2] (fun t ↦ v (z.1, t)) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually h
  simp only [heatAdjointOp_def, (laplacian_congr_nhds hx).eq_of_nhds, ht.deriv_eq]

/-- Outside the topological support of $u$, $H^* u$ vanishes. -/
theorem heatAdjointOp_eq_zero_of_notMem_tsupport {N : ℕ} {u : SpaceTime N → ℝ} {z : SpaceTime N}
    (hz : z ∉ tsupport u) : heatAdjointOp u z = 0 := by
  rw [heatAdjointOp_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp hz), heatAdjointOp_zero]

/-- Reflection identity: differentiating $\zeta \mapsto u(z_0 - \zeta)$ with $H$ yields $H^* u$ at
$z_0 - \zeta$. -/
theorem heatOp_comp_sub_left {N : ℕ} (u : SpaceTime N → ℝ) (z₀ z : SpaceTime N) :
    heatOp (fun w ↦ u (z₀ - w)) z = heatAdjointOp u (z₀ - z) := by
  let l : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    LinearIsometryEquiv.neg ℝ
  have hx : (fun x : EuclideanSpace ℝ (Fin N) ↦ u (z₀ - (x, z.2))) =
      (fun y ↦ u (y + z₀.1, z₀.2 - z.2)) ∘ l :=
    funext fun x ↦ congrArg (fun a ↦ u (a, z₀.2 - z.2)) (sub_eq_neg_add z₀.1 x)
  have hlap1 := congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right l
    (fun y ↦ u (y + z₀.1, z₀.2 - z.2))) z.1
  have hlap2 := congrFun (TauCeti.laplacian_comp_add_right (fun x ↦ u (x, z₀.2 - z.2)) z₀.1)
    (l z.1)
  have hder := deriv_comp_const_sub (f := fun t ↦ u (z₀.1 - z.1, t)) z₀.2 z.2
  rw [heatOp_def, heatAdjointOp_def, hx, hlap1, Function.comp_apply, hlap2]
  change Laplacian.laplacian (fun x ↦ u (x, z₀.2 - z.2)) (-z.1 + z₀.1) -
      deriv (fun t ↦ u (z₀.1 - z.1, z₀.2 - t)) z.2 =
    Laplacian.laplacian (fun x ↦ u (x, z₀.2 - z.2)) (z₀.1 - z.1) +
      deriv (fun t ↦ u (z₀.1 - z.1, t)) (z₀.2 - z.2)
  rw [← sub_eq_neg_add, hder, sub_neg_eq_add]

/-- Dual reflection identity: differentiating $\zeta \mapsto u(z_0 - \zeta)$ with $H^*$ yields
$H u$ at $z_0 - \zeta$. -/
theorem heatAdjointOp_comp_sub_left {N : ℕ} (u : SpaceTime N → ℝ) (z₀ z : SpaceTime N) :
    heatAdjointOp (fun w ↦ u (z₀ - w)) z = heatOp u (z₀ - z) := by
  have h := heatOp_comp_sub_left (fun w ↦ u (z₀ - w)) z₀ (z₀ - z)
  simp only [sub_sub_cancel] at h; exact h.symm

/-- Continuity of $H^* \varphi$ on $\mathbb{R}^N \times \mathbb{R}$ when $\varphi$ is of class
$C^2$. -/
theorem continuous_heatAdjointOp_of_contDiff {N : ℕ} {φ : SpaceTime N → ℝ}
    (hφ : ContDiff ℝ 2 φ) : Continuous (heatAdjointOp φ) := by
  have heq : heatAdjointOp φ = fun z ↦ heatOp (fun w ↦ φ (0 - w)) (0 - z) := by
    ext z; simpa using (heatOp_comp_sub_left φ 0 (0 - z)).symm
  rw [heq]
  exact (continuous_heatOp_of_contDiff
    (hφ.comp (contDiff_const.sub contDiff_id))).comp (continuous_const.sub continuous_id)

/-- If $\varphi$ has compact support, then $H^* \varphi$ also has compact support. -/
theorem hasCompactSupport_heatAdjointOp {N : ℕ} {φ : SpaceTime N → ℝ}
    (hφc : HasCompactSupport φ) : HasCompactSupport (heatAdjointOp φ) :=
  hφc.mono' fun _ hz ↦ by_contra fun hnot ↦ hz (heatAdjointOp_eq_zero_of_notMem_tsupport hnot)

private theorem isAddHaarMeasure_volume_spaceTime (N : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (SpaceTime N)) := by
  rw [Measure.volume_eq_prod (EuclideanSpace ℝ (Fin N)) ℝ]
  infer_instance

private theorem spatialLaplacian_eq_sum_fderiv {N : ℕ} {u : SpaceTime N → ℝ}
    {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) {z : SpaceTime N}
    (hz : z ∈ Ω) :
    Δ (fun x ↦ u (x, z.2)) z.1 =
      ∑ i : Fin N,
        fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.basisFun (Fin N) ℝ i, 0)) z
          (EuclideanSpace.basisFun (Fin N) ℝ i, 0) := by
  set b := EuclideanSpace.basisFun (Fin N) ℝ
  have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  have hux : ContDiffAt ℝ 2 (fun x ↦ u (x, z.2)) z.1 :=
    (hu.contDiffAt (hΩ.mem_nhds hz)).comp z.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hux1 : DifferentiableAt ℝ (fderiv ℝ fun x ↦ u (x, z.2)) z.1 :=
    (hux.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hux1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfst : (fun y ↦ fderiv ℝ (fun x ↦ u (x, z.2)) y (b i)) =ᶠ[𝓝 z.1]
      fun y ↦ fderiv ℝ u (y, z.2) (b i, 0) := by
    have hmem : ∀ᶠ y in 𝓝 z.1, (y, z.2) ∈ Ω :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (hΩ.mem_nhds hz)
    filter_upwards [hmem] with y hy
    have huy : DifferentiableAt ℝ u (y, z.2) :=
      (hu.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hy)
    have hcomp := huy.hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y z.2)
    rw [show (fun x ↦ u (x, z.2)) = u ∘ fun x ↦ (x, z.2) from rfl, hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  have hg_diff : DifferentiableAt ℝ (fun w ↦ fderiv ℝ u w (b i, 0)) z :=
    ((hu1.clm_apply contDiffOn_const).differentiableOn one_ne_zero).differentiableAt
      (hΩ.mem_nhds hz)
  have hcomp2 := hg_diff.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)
  rw [hfst.fderiv_eq,
    show (fun y ↦ fderiv ℝ u (y, z.2) (b i, 0)) =
      (fun w ↦ fderiv ℝ u w (b i, 0)) ∘ fun y ↦ (y, z.2) from rfl,
    hcomp2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]

private theorem temporalDeriv_eq_fderiv {N : ℕ} {u : SpaceTime N → ℝ} {z : SpaceTime N}
    (hu : DifferentiableAt ℝ u z) :
    deriv (fun t ↦ u (z.1, t)) z.2 = fderiv ℝ u z (0, 1) := by
  have h := (hu.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).hasDerivAt
  rw [show (fun t ↦ u (z.1, t)) = u ∘ fun t ↦ (z.1, t) from rfl, h.deriv]
  simp

/-- Integration by parts for the heat operator against a compactly supported smooth test function:
if $\Omega$ is open, $u \in C^2(\Omega)$, and $\varphi \in C_0^\infty(\Omega)$, then
$\int (H u) \varphi = \int u (H^* \varphi)$. -/
theorem integral_heatOp_mul_eq_integral_mul_heatAdjointOp {N : ℕ} {Ω : Set (SpaceTime N)}
    {u φ : SpaceTime N → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    ∫ z, heatOp u z * φ z = ∫ z, u z * heatAdjointOp φ z := by
  have : Measure.IsAddHaarMeasure (volume : Measure (SpaceTime N)) :=
    isAddHaarMeasure_volume_spaceTime N
  let U : TopologicalSpace.Opens (SpaceTime N) := ⟨Ω, hΩ⟩
  let Φ : 𝓓(U, ℝ) := ⟨φ, hφ, hφc, hφΩ⟩
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hu_loc : LocallyIntegrableOn u Ω volume :=
    hu.continuousOn.locallyIntegrableOn hΩ.measurableSet
  have hspatial_i (i : Fin N) :
      ∫ z, fderiv ℝ (fun w ↦ fderiv ℝ φ w (b i, 0)) z (b i, 0) * u z =
        ∫ z, φ z * fderiv ℝ (fun w ↦ fderiv ℝ u w (b i, 0)) z (b i, 0) :=
    hu.integral_fderiv_fderiv_smul_eq_integral_smul_fderiv_fderiv Φ (b i, 0)
  have hint_φu (i : Fin N) :
      Integrable fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ φ w (b i, 0)) z (b i, 0) * u z := by
    let ψ₁ : 𝓓(U, ℝ) := TestFunction.lineDerivCLM ℝ (b i, 0) Φ
    let ψ : 𝓓(U, ℝ) := TestFunction.lineDerivCLM ℝ (b i, 0) ψ₁
    refine (ψ.integrable_smul hu_loc).congr (ae_of_all _ fun z ↦ ?_)
    have hψ : (ψ : SpaceTime N → ℝ) z =
        fderiv ℝ (fun w ↦ fderiv ℝ φ w (b i, 0)) z (b i, 0) := by
      have h1 := congrFun (TestFunction.coe_lineDerivCLM ψ₁ (b i, 0)) z
      rw [TestFunction.coe_lineDerivCLM Φ (b i, 0),
        TestFunction.lineDeriv_lineDeriv_eq_fderiv_fderiv Φ] at h1
      exact h1
    simp only [smul_eq_mul, hψ]
  have hint_uφ (i : Fin N) :
      Integrable fun z ↦ φ z * fderiv ℝ (fun w ↦ fderiv ℝ u w (b i, 0)) z (b i, 0) := by
    have hcont : ContinuousOn (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ u w (b i, 0)) z (b i, 0)) Ω :=
      ((hu1.clm_apply contDiffOn_const).continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply
        continuousOn_const
    exact Φ.integrable_smul (hcont.locallyIntegrableOn hΩ.measurableSet)
  have hφ_zero : ∀ {z : SpaceTime N}, z ∉ Ω → φ z = 0 := fun {z} hz ↦ Φ.zero_on_compl hz
  have hspatial : ∫ z, Δ (fun x ↦ φ (x, z.2)) z.1 * u z =
      ∫ z, φ z * Δ (fun x ↦ u (x, z.2)) z.1 := by
    have hlhs : (fun z ↦ Δ (fun x ↦ φ (x, z.2)) z.1 * u z) =
        fun z ↦ ∑ i : Fin N, fderiv ℝ (fun w ↦ fderiv ℝ φ w (b i, 0)) z (b i, 0) * u z := by
      ext z
      rw [spatialLaplacian_eq_sum_fderiv isOpen_univ hφ2.contDiffOn (mem_univ z), Finset.sum_mul]
    have hrhs : (fun z ↦ φ z * Δ (fun x ↦ u (x, z.2)) z.1) =
        fun z ↦ ∑ i : Fin N, φ z * fderiv ℝ (fun w ↦ fderiv ℝ u w (b i, 0)) z (b i, 0) := by
      ext z
      by_cases hz : z ∈ Ω
      · rw [spatialLaplacian_eq_sum_fderiv hΩ hu hz, Finset.mul_sum]
      · simp [hφ_zero hz]
    rw [hlhs, hrhs, integral_finsetSum _ fun i _ ↦ hint_φu i,
      integral_finsetSum _ fun i _ ↦ hint_uφ i]
    exact Finset.sum_congr rfl fun i _ ↦ hspatial_i i
  have hdt_cont : ContinuousOn (fun z ↦ fderiv ℝ u z (0, 1)) Ω :=
    hu1.continuousOn.clm_apply continuousOn_const
  have hw_time : TauCeti.HasWeakLineDerivOn volume U u (fun z ↦ fderiv ℝ u z (0, 1)) (0, 1) :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hu_loc
      (hdt_cont.locallyIntegrableOn hΩ.measurableSet) fun z hz ↦
        ((hu.differentiableOn (by norm_num)).differentiableAt
          (hΩ.mem_nhds hz)).hasFDerivAt.hasLineDerivAt (0, 1)
  have htime_raw := hw_time.integral_lineDeriv_smul_eq_neg_integral_smul Φ
  have htime : ∫ z, deriv (fun t ↦ φ (z.1, t)) z.2 * u z =
      -∫ z, φ z * deriv (fun t ↦ u (z.1, t)) z.2 := by
    have hlhs : (fun z ↦ deriv (fun t ↦ φ (z.1, t)) z.2 * u z) =
        fun z ↦ lineDeriv ℝ (Φ : SpaceTime N → ℝ) z (0, 1) • u z := by
      ext z
      have hdφ : DifferentiableAt ℝ φ z := hφ2.differentiable (by norm_num) z
      rw [temporalDeriv_eq_fderiv hdφ, ← hdφ.lineDeriv_eq_fderiv, smul_eq_mul]; rfl
    have hrhs : (fun z ↦ φ z * deriv (fun t ↦ u (z.1, t)) z.2) =
        fun z ↦ (Φ : SpaceTime N → ℝ) z • fderiv ℝ u z (0, 1) := by
      ext z
      by_cases hz : z ∈ Ω
      · rw [temporalDeriv_eq_fderiv
          ((hu.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hz)), smul_eq_mul]
        rfl
      · change φ z * _ = φ z * _; simp [hφ_zero hz]
    rw [hlhs, hrhs]; exact htime_raw
  have hint_hu : Integrable fun z ↦ heatOp u z * φ z :=
    (Φ.integrable_smul ((continuousOn_heatOp hΩ hu).locallyIntegrableOn hΩ.measurableSet)).congr
      (ae_of_all _ fun z ↦ mul_comm (φ z) (heatOp u z))
  have hint_dtu : Integrable fun z ↦ deriv (fun t ↦ u (z.1, t)) z.2 * φ z := by
    refine (Φ.integrable_smul (hdt_cont.locallyIntegrableOn hΩ.measurableSet)).congr
      (ae_of_all _ fun z ↦ ?_)
    change φ z * fderiv ℝ u z (0, 1) = deriv (fun t ↦ u (z.1, t)) z.2 * φ z
    by_cases hz : z ∈ Ω
    · rw [temporalDeriv_eq_fderiv
        ((hu.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hz)), mul_comm]
    · simp [hφ_zero hz]
  have hint_lapu : Integrable fun z ↦ Δ (fun x ↦ u (x, z.2)) z.1 * φ z := by
    refine (hint_hu.add hint_dtu).congr (ae_of_all _ fun z ↦ ?_)
    simp only [Pi.add_apply, heatOp_def]; ring
  have hint_udtφ : Integrable fun z ↦ u z * deriv (fun t ↦ φ (z.1, t)) z.2 := by
    let ψ : 𝓓(U, ℝ) := TestFunction.lineDerivCLM ℝ (0, 1) Φ
    refine (ψ.integrable_smul hu_loc).congr (ae_of_all _ fun z ↦ ?_)
    have hdφ : DifferentiableAt ℝ φ z := hφ2.differentiable (by norm_num) z
    have hψz : (ψ : SpaceTime N → ℝ) z = lineDeriv ℝ φ z (0, 1) :=
      congrFun (TestFunction.coe_lineDerivCLM Φ (0, 1)) z
    simp only [smul_eq_mul, hψz, hdφ.lineDeriv_eq_fderiv, temporalDeriv_eq_fderiv hdφ, mul_comm]
  have hint_ulapφ : Integrable fun z ↦ u z * Δ (fun x ↦ φ (x, z.2)) z.1 := by
    have hsum : Integrable
        fun z ↦ ∑ i : Fin N, fderiv ℝ (fun w ↦ fderiv ℝ φ w (b i, 0)) z (b i, 0) * u z :=
      integrable_finsetSum Finset.univ fun i _ ↦ hint_φu i
    refine hsum.congr (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [spatialLaplacian_eq_sum_fderiv isOpen_univ hφ2.contDiffOn (mem_univ z),
      ← Finset.sum_mul, mul_comm]
  calc ∫ z, heatOp u z * φ z
      = (∫ z, Δ (fun x ↦ u (x, z.2)) z.1 * φ z) -
          ∫ z, deriv (fun t ↦ u (z.1, t)) z.2 * φ z := by
        simp_rw [heatOp_def, sub_mul]; exact integral_sub hint_lapu hint_dtu
    _ = (∫ z, u z * Δ (fun x ↦ φ (x, z.2)) z.1) +
          ∫ z, u z * deriv (fun t ↦ φ (z.1, t)) z.2 := by
        have h1 : ∫ z, Δ (fun x ↦ u (x, z.2)) z.1 * φ z =
            ∫ z, u z * Δ (fun x ↦ φ (x, z.2)) z.1 := by
          simp_rw [mul_comm _ (φ _), ← hspatial, mul_comm _ (u _)]
        have h2 : ∫ z, deriv (fun t ↦ u (z.1, t)) z.2 * φ z =
            -∫ z, u z * deriv (fun t ↦ φ (z.1, t)) z.2 := by
          have h2' : ∫ z, u z * deriv (fun t ↦ φ (z.1, t)) z.2 =
              -∫ z, deriv (fun t ↦ u (z.1, t)) z.2 * φ z := by
            simp_rw [mul_comm (u _) _, htime, mul_comm (φ _) _]
          linarith
        rw [h1, h2, sub_neg_eq_add]
    _ = ∫ z, u z * heatAdjointOp φ z := by
        rw [← integral_add hint_ulapφ hint_udtφ]; simp_rw [heatAdjointOp_def, mul_add]

/-- Set-integral form of integration by parts for the heat operator on an open set $\Omega$:
$\int_\Omega (H u) \varphi = \int_\Omega u (H^* \varphi)$ for $u \in C^2(\Omega)$ and
$\varphi \in C_0^\infty(\Omega)$. -/
theorem setIntegral_heatOp_mul_eq_setIntegral_mul_heatAdjointOp {N : ℕ}
    {Ω : Set (SpaceTime N)} {u φ : SpaceTime N → ℝ} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω) :
    ∫ z in Ω, heatOp u z * φ z = ∫ z in Ω, u z * heatAdjointOp φ z := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hφΩ h), mul_zero],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [heatAdjointOp_eq_zero_of_notMem_tsupport fun h ↦ hz (hφΩ h), mul_zero]]
  exact integral_heatOp_mul_eq_integral_mul_heatAdjointOp hΩ hu hφ hφc hφΩ

/-- Fundamental lemma of the calculus of variations for `heatOp`: if $u \in C^2(\Omega)$ on an
open set $\Omega$ satisfies $\int (H u) \varphi = 0$ for every $\varphi \in C_0^\infty(\Omega)$,
then $H u = 0$ pointwise on $\Omega$. -/
theorem heatOp_eq_zero_of_forall_integral_mul_eq_zero {N : ℕ} {Ω : Set (SpaceTime N)}
    {u : SpaceTime N → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (h : ∀ φ : SpaceTime N → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → ∫ z, heatOp u z * φ z = 0) :
    ∀ z ∈ Ω, heatOp u z = 0 := by
  have : Measure.IsAddHaarMeasure (volume : Measure (SpaceTime N)) :=
    isAddHaarMeasure_volume_spaceTime N
  have hcont : ContinuousOn (heatOp u) Ω := continuousOn_heatOp hΩ hu
  have hloc : LocallyIntegrableOn (heatOp u) Ω volume :=
    hcont.locallyIntegrableOn hΩ.measurableSet
  have hae0 := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ hφc hφΩ ↦ by
    simpa only [smul_eq_mul, mul_comm (φ _)] using h φ hφ hφc hφΩ
  have hae : heatOp u =ᵐ[volume.restrict Ω] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
    exact hae0
  exact fun z hz ↦ Measure.eqOn_open_of_ae_eq hae hΩ hcont continuousOn_const hz

/-! ### 2. Caloric Functions and the Linear Space $\mathscr{C}(\Omega)$ -/

/-- A function $u : \mathbb{R}^N \times \mathbb{R} \to \mathbb{R}$ is caloric on $\Omega$ if it is
smooth ($C^\infty$) on $\Omega$ and satisfies $H u = 0$ at every point of $\Omega$. -/
def IsCaloricOn {N : ℕ} (u : SpaceTime N → ℝ) (Ω : Set (SpaceTime N)) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) u Ω ∧ ∀ z ∈ Ω, heatOp u z = 0

/-- Definitional unfolding of `IsCaloricOn`. -/
theorem isCaloricOn_def {N : ℕ} (u : SpaceTime N → ℝ) (Ω : Set (SpaceTime N)) :
    IsCaloricOn u Ω = (ContDiffOn ℝ (⊤ : ℕ∞) u Ω ∧ ∀ z ∈ Ω, heatOp u z = 0) := by
  rw [IsCaloricOn]

@[simp, grind =]
theorem isCaloricOn_iff {N : ℕ} {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)} :
    IsCaloricOn u Ω ↔ ContDiffOn ℝ (⊤ : ℕ∞) u Ω ∧ ∀ z ∈ Ω, heatOp u z = 0 := by
  rw [IsCaloricOn]

/-- Smoothness ($C^\infty$) of a caloric function on $\Omega$. -/
theorem IsCaloricOn.contDiffOn {N : ℕ} {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)}
    (hu : IsCaloricOn u Ω) : ContDiffOn ℝ (⊤ : ℕ∞) u Ω := hu.1

/-- $C^2$ regularity of a caloric function on $\Omega$. -/
theorem IsCaloricOn.contDiffOn_two {N : ℕ} {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)}
    (hu : IsCaloricOn u Ω) : ContDiffOn ℝ 2 u Ω := hu.1.of_le (by simp)

/-- Continuity of a caloric function on $\Omega$. -/
theorem IsCaloricOn.continuousOn {N : ℕ} {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)}
    (hu : IsCaloricOn u Ω) : ContinuousOn u Ω := hu.1.continuousOn

/-- Pointwise vanishing of the heat operator on $\Omega$ for a caloric function. -/
theorem IsCaloricOn.heatOp_eq_zero {N : ℕ} {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)}
    (hu : IsCaloricOn u Ω) {z : SpaceTime N} (hz : z ∈ Ω) : heatOp u z = 0 := hu.2 z hz

/-- Restriction of a caloric function to a subset. -/
theorem IsCaloricOn.mono {N : ℕ} {u : SpaceTime N → ℝ} {Ω₁ Ω₂ : Set (SpaceTime N)}
    (hu : IsCaloricOn u Ω₂) (hsub : Ω₁ ⊆ Ω₂) : IsCaloricOn u Ω₁ :=
  ⟨hu.1.mono hsub, fun z hz ↦ hu.2 z (hsub hz)⟩

/-- Congruence of `IsCaloricOn` under equality on an open set $\Omega$. -/
theorem IsCaloricOn.congr {N : ℕ} {u v : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)}
    (hΩ : IsOpen Ω) (heq : Set.EqOn u v Ω) (hu : IsCaloricOn u Ω) : IsCaloricOn v Ω :=
  ⟨hu.1.congr heq.symm, fun z hz ↦ by
    have hnhds : v =ᶠ[𝓝 z] u :=
      Filter.eventually_of_mem (hΩ.mem_nhds hz) fun w hw ↦ (heq hw).symm
    rw [heatOp_congr_nhds hnhds, hu.2 z hz]⟩

/-- Every function is vacuously caloric on the empty set. -/
theorem isCaloricOn_empty {N : ℕ} (u : SpaceTime N → ℝ) : IsCaloricOn u ∅ :=
  ⟨contDiffOn_empty, fun _ hz ↦ False.elim hz⟩

/-- Every constant function is caloric on any subset $\Omega$. -/
theorem isCaloricOn_const {N : ℕ} (c : ℝ) (Ω : Set (SpaceTime N)) :
    IsCaloricOn (fun _ ↦ c) Ω :=
  ⟨contDiffOn_const, fun z _ ↦ heatOp_const c z⟩

/-- The zero function is caloric on any subset $\Omega$. -/
theorem isCaloricOn_zero {N : ℕ} (Ω : Set (SpaceTime N)) :
    IsCaloricOn (0 : SpaceTime N → ℝ) Ω := isCaloricOn_const 0 Ω

/-- Negation preserves caloricity. -/
theorem IsCaloricOn.neg {N : ℕ} {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)}
    (hu : IsCaloricOn u Ω) : IsCaloricOn (-u) Ω :=
  ⟨hu.1.neg, fun z hz ↦ by rw [heatOp_neg, hu.2 z hz, neg_zero]⟩

/-- Left multiplication by a constant preserves caloricity. -/
theorem IsCaloricOn.const_mul {N : ℕ} {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)}
    (hu : IsCaloricOn u Ω) (c : ℝ) : IsCaloricOn (fun z ↦ c * u z) Ω :=
  ⟨contDiffOn_const.mul hu.1, fun z hz ↦ by rw [heatOp_const_mul, hu.2 z hz, mul_zero]⟩

/-- Scalar multiplication by a real constant preserves caloricity. -/
theorem IsCaloricOn.smul {N : ℕ} {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)}
    (hu : IsCaloricOn u Ω) (c : ℝ) : IsCaloricOn (c • u) Ω := hu.const_mul c

/-- Addition preserves caloricity on an open set $\Omega$. -/
theorem IsCaloricOn.add {N : ℕ} {u v : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)}
    (hu : IsCaloricOn u Ω) (hv : IsCaloricOn v Ω) (hΩ : IsOpen Ω) : IsCaloricOn (u + v) Ω :=
  ⟨hu.1.add hv.1, fun z hz ↦ by
    rw [heatOp_add (hu.contDiffOn_two.contDiffAt (hΩ.mem_nhds hz))
      (hv.contDiffOn_two.contDiffAt (hΩ.mem_nhds hz)), hu.2 z hz, hv.2 z hz, add_zero]⟩

/-- Subtraction preserves caloricity on an open set $\Omega$. -/
theorem IsCaloricOn.sub {N : ℕ} {u v : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)}
    (hu : IsCaloricOn u Ω) (hv : IsCaloricOn v Ω) (hΩ : IsOpen Ω) : IsCaloricOn (u - v) Ω :=
  ⟨hu.1.sub hv.1, fun z hz ↦ by
    rw [heatOp_sub (hu.contDiffOn_two.contDiffAt (hΩ.mem_nhds hz))
      (hv.contDiffOn_two.contDiffAt (hΩ.mem_nhds hz)), hu.2 z hz, hv.2 z hz, sub_zero]⟩

/-- Left translation preserves caloricity on the preimage domain. -/
theorem IsCaloricOn.comp_add_left {N : ℕ} {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)}
    (hu : IsCaloricOn u Ω) (z₀ : SpaceTime N) :
    IsCaloricOn (fun z ↦ u (z₀ + z)) ((fun z ↦ z₀ + z) ⁻¹' Ω) :=
  ⟨hu.1.comp (contDiff_const.add contDiff_id).contDiffOn (mapsTo_preimage _ _),
    fun z hz ↦ by rw [heatOp_comp_add_left, hu.2 (z₀ + z) hz]⟩

/-- Right subtraction translation preserves caloricity on the preimage domain. -/
theorem IsCaloricOn.comp_sub_right {N : ℕ} {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)}
    (hu : IsCaloricOn u Ω) (z₀ : SpaceTime N) :
    IsCaloricOn (fun z ↦ u (z - z₀)) ((fun z ↦ z - z₀) ⁻¹' Ω) :=
  ⟨hu.1.comp (contDiff_id.sub contDiff_const).contDiffOn (mapsTo_preimage _ _),
    fun z hz ↦ by rw [heatOp_comp_sub_right, hu.2 (z - z₀) hz]⟩

/-- Sheaf locality of caloricity: if every point of $\Omega$ admits an open neighborhood on which
$u$ is caloric, then $u$ is caloric on $\Omega$. -/
theorem isCaloricOn_of_forall_open_nhds {N : ℕ} {u : SpaceTime N → ℝ} {Ω : Set (SpaceTime N)}
    (h : ∀ z ∈ Ω, ∃ U, IsOpen U ∧ z ∈ U ∧ IsCaloricOn u U) : IsCaloricOn u Ω := by
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨U, hU, hzU, hcal⟩ := h z hz
    exact (hcal.1.contDiffAt (hU.mem_nhds hzU)).contDiffWithinAt
  · obtain ⟨_, _, hzU, hcal⟩ := h z hz
    exact hcal.2 z hzU

/-- Distributional criterion for caloricity: a smooth function $u \in C^\infty(\Omega)$ on an open
set $\Omega$ satisfying $\int u (H^* \varphi) = 0$ for all $\varphi \in C_0^\infty(\Omega)$ is
caloric on $\Omega$. -/
theorem isCaloricOn_of_forall_integral_mul_heatAdjointOp_eq_zero {N : ℕ}
    {Ω : Set (SpaceTime N)} {u : SpaceTime N → ℝ} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u Ω)
    (h : ∀ φ : SpaceTime N → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → ∫ z, u z * heatAdjointOp φ z = 0) :
    IsCaloricOn u Ω := by
  refine ⟨hu, heatOp_eq_zero_of_forall_integral_mul_eq_zero hΩ (hu.of_le (by simp))
    fun φ hφ hφc hφΩ ↦ ?_⟩
  rw [integral_heatOp_mul_eq_integral_mul_heatAdjointOp hΩ (hu.of_le (by simp)) hφ hφc hφΩ]
  exact h φ hφ hφc hφΩ

/-- The $\mathbb{R}$-linear space $\mathscr{C}(\Omega)$ of caloric functions on an open set
$\Omega \subseteq \mathbb{R}^N \times \mathbb{R}$, realized as a submodule of
$\mathrm{SpaceTime}\,N \to \mathbb{R}$. -/
def caloricSubmodule (N : ℕ) {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω) :
    Submodule ℝ (SpaceTime N → ℝ) where
  carrier := {u | IsCaloricOn u Ω}
  zero_mem' := isCaloricOn_zero Ω
  add_mem' ha hb := ha.add hb hΩ
  smul_mem' c _ ha := ha.smul c

@[simp, grind =]
theorem mem_caloricSubmodule_iff {N : ℕ} {Ω : Set (SpaceTime N)} (hΩ : IsOpen Ω)
    {u : SpaceTime N → ℝ} :
    u ∈ caloricSubmodule N hΩ ↔ IsCaloricOn u Ω := by
  rw [caloricSubmodule]; rfl

end Papers.arxiv_2106_10475

end
