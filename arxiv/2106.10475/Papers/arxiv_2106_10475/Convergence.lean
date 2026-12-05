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

public import Papers.arxiv_2106_10475.Bowl
public import PaperLib.Analysis.ParabolicCauchyRegularity.CaloricInterior.Weyl
public import TauCeti.Analysis.PDE.HeatKernel.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity

/-!
# Gauss-Weierstrass Kernel, Caloric Disks, and Interior Kernel Representation

This module formalizes the first three parts of Appendix A of `arXiv:2106.10475v1`:
1. The Gauss-Weierstrass fundamental solution $\Gamma(x, t)$ of the heat operator $H = \Delta_x -
   \partial_t$, its smoothness off the origin, its local integrability, and the fundamental
   solution identity $\varphi(z) = -\int_{\mathbb{R}^{N+1}} \Gamma(z - \zeta) H\varphi(\zeta)\,
   d\zeta$ for $\varphi \in C_0^\infty(\mathbb{R}^{N+1})$.
2. The caloric norm $\|z\| = (|x|^4 + t^2)^{1/4}$ and caloric disks $D(z_0, r)$, including
   compactness of closures, nested doubling $\overline{D(z_0, r)} \subseteq D(z_0, 2r)$, and
   Euclidean topological basis properties.
3. The interior smooth representation formula $u(z) = \int_{2D} K_D(z, \zeta) u(\zeta)\, d\zeta$
   on caloric disks (`Theorem A1`).

## Main declarations

* `Papers.arxiv_2106_10475.gaussWeierstrassKernel`: the Gauss-Weierstrass kernel $\Gamma(x, t)$.
* `Papers.arxiv_2106_10475.contDiffOn_gaussWeierstrassKernel`,
  `Papers.arxiv_2106_10475.locallyIntegrable_gaussWeierstrassKernel`,
  `Papers.arxiv_2106_10475.eq_neg_integral_gaussWeierstrassKernel_mul_heatOp`: regularity, local
  integrability, and fundamental solution identity `\eqref{a1}`.
* `Papers.arxiv_2106_10475.caloricNorm`, `Papers.arxiv_2106_10475.caloricDisk`,
  `Papers.arxiv_2106_10475.caloricDiskBasis`, `Papers.arxiv_2106_10475.caloricDisk_basis`,
  `Papers.arxiv_2106_10475.nhds_hasBasis_caloricDisk`: caloric norm, caloric disks, and
  topological basis properties.
* `Papers.arxiv_2106_10475.exists_smooth_caloricDisk_kernel`: smooth interior representation
  kernel $K_D(z, \zeta)$ on caloric disks (`Theorem A1`).

## Source correspondence

* Appendix A (`dirichlet.tex`, lines 209–217, `\eqref{a1}`): Gauss-Weierstrass kernel $\Gamma$,
  smoothness on $\mathbb{R}^{N+1} \setminus \{0\}$, local summability, and fundamental solution
  identity.
* Appendix A (`dirichlet.tex`, lines 223–226): caloric norm and caloric disks $D(z_0, r)$.
* Appendix A (`dirichlet.tex`, lines 234–251, Theorem `\ref{A1}`): smooth kernel representation
  $u(z) = \int_{2D} K_D(z, \zeta) u(\zeta)\, d\zeta$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_10475

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TauCeti Topology
open scoped ContDiff Convolution Gradient InnerProductSpace

/-! ### 1. The Gauss-Weierstrass Kernel and Fundamental Solution Identity -/

/-- The Gauss-Weierstrass fundamental solution $\Gamma(x, t)$ of the heat operator
$H = \Delta_x - \partial_t$ on $\mathbb{R}^N \times \mathbb{R}$, equal to $0$ for $t \le 0$ and
$(4\pi t)^{-N/2} \exp(-|x|^2 / (4t))$ for $t > 0$. -/
def gaussWeierstrassKernel {N : ℕ} (z : SpaceTime N) : ℝ :=
  if z.2 ≤ 0 then 0 else TauCeti.heatKernel z.2 z.1

/-- Pointwise unfolding of `gaussWeierstrassKernel`. -/
theorem gaussWeierstrassKernel_def {N : ℕ} (z : SpaceTime N) :
    gaussWeierstrassKernel z = if z.2 ≤ 0 then 0 else TauCeti.heatKernel z.2 z.1 := by
  rw [gaussWeierstrassKernel]

@[simp, grind =]
theorem gaussWeierstrassKernel_of_nonpos {N : ℕ} {z : SpaceTime N} (hz : z.2 ≤ 0) :
    gaussWeierstrassKernel z = 0 := by
  simp [gaussWeierstrassKernel, hz]

@[simp, grind =]
theorem gaussWeierstrassKernel_of_pos {N : ℕ} {z : SpaceTime N} (hz : 0 < z.2) :
    gaussWeierstrassKernel z = TauCeti.heatKernel z.2 z.1 := by
  simp [gaussWeierstrassKernel, not_le.mpr hz]

/-- The Gauss-Weierstrass kernel is everywhere nonnegative. -/
theorem gaussWeierstrassKernel_nonneg {N : ℕ} (z : SpaceTime N) :
    0 ≤ gaussWeierstrassKernel z := by
  rcases le_or_gt z.2 0 with hz | hz
  · simp [hz]
  · rw [gaussWeierstrassKernel_of_pos hz]; exact (TauCeti.heatKernel_pos hz z.1).le

/-- Identification of `gaussWeierstrassKernel` with `TauCeti.PDE.heatKernelExt`. -/
theorem gaussWeierstrassKernel_eq_heatKernelExt {N : ℕ} (z : SpaceTime N) :
    gaussWeierstrassKernel z = TauCeti.PDE.heatKernelExt z.2 z.1 := by
  rw [gaussWeierstrassKernel_def, TauCeti.PDE.heatKernelExt_def]

/-- The Gauss-Weierstrass kernel $\Gamma$ is smooth of class $C^\infty$ on
$\mathbb{R}^{N+1} \setminus \{0\}$. -/
theorem contDiffOn_gaussWeierstrassKernel {N : ℕ} :
    ContDiffOn ℝ (⊤ : ℕ∞) (gaussWeierstrassKernel (N := N)) {z | z ≠ 0} := by
  rw [show (gaussWeierstrassKernel (N := N)) =
    fun z : SpaceTime N ↦ TauCeti.PDE.heatKernelExt z.2 z.1
    from funext gaussWeierstrassKernel_eq_heatKernelExt]
  intro z (hz : z ≠ 0)
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hx : z.1 ≠ 0
  · exact (TauCeti.PDE.contDiffOn_heatKernelExt_of_snd_ne_zero.comp
      (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hw ↦ hw).contDiffAt
      ((isOpen_ne.preimage continuous_fst).mem_nhds hx)
  · push Not at hx
    have ht : z.2 ≠ 0 := fun ht0 ↦ hz (Prod.ext hx ht0)
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hneg] with w hw
      exact TauCeti.PDE.heatKernelExt_of_nonpos (show w.2 ≤ 0 from hw.le) w.1
    · exact (TauCeti.PDE.contDiffOn_heatKernelExt_of_fst_pos.comp
        (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hw ↦ hw).contDiffAt
        ((isOpen_lt continuous_const continuous_snd).mem_nhds hpos)

private theorem measurable_gaussWeierstrassKernel {N : ℕ} :
    Measurable (gaussWeierstrassKernel (N := N)) := by
  let S : Set (SpaceTime N) := {z | 0 < z.2}
  have hS : IsOpen S := isOpen_lt continuous_const continuous_snd
  refine measurable_of_restrict_of_restrict_compl hS.measurableSet ?_ ?_
  · have hcont : Continuous (S.domRestrict (gaussWeierstrassKernel (N := N))) := by
      rw [← continuousOn_iff_continuous_domRestrict]
      exact contDiffOn_gaussWeierstrassKernel.continuousOn.mono fun z (hz : 0 < z.2) h0 ↦ by
        rw [h0] at hz; exact lt_irrefl 0 hz
    exact hcont.measurable
  · have hconst : (Sᶜ.domRestrict (gaussWeierstrassKernel (N := N))) = fun _ ↦ (0 : ℝ) := by
      ext ⟨z, hz⟩; exact gaussWeierstrassKernel_of_nonpos (not_lt.mp hz)
    rw [hconst]; exact measurable_const

private theorem integrableOn_gaussWeierstrassKernel_univ_prod_Ioo {N : ℕ} {a b : ℝ} :
    IntegrableOn (gaussWeierstrassKernel (N := N)) (univ ×ˢ Ioo a b) volume := by
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ gaussWeierstrassKernel (p.2, p.1))
      ((volume.restrict (Ioo a b)).prod volume) :=
    (measurable_gaussWeierstrassKernel.comp
      (measurable_snd.prodMk measurable_fst)).aestronglyMeasurable
  have hprod_int : Integrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ gaussWeierstrassKernel (p.2, p.1))
      ((volume.restrict (Ioo a b)).prod volume) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨ae_of_all _ fun t ↦ ?_, ?_⟩
    · rcases le_or_gt t 0 with ht | ht
      · rw [show (fun x : EuclideanSpace ℝ (Fin N) ↦ gaussWeierstrassKernel (x, t)) = 0
          from funext fun x ↦ gaussWeierstrassKernel_of_nonpos (z := (x, t)) ht]
        exact integrable_zero _ _ _
      · rw [show (fun x : EuclideanSpace ℝ (Fin N) ↦ gaussWeierstrassKernel (x, t)) =
          TauCeti.heatKernel t from funext fun x ↦ gaussWeierstrassKernel_of_pos (z := (x, t)) ht]
        exact TauCeti.integrable_heatKernel ht
    · refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono'
        hmeas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      rcases le_or_gt t 0 with ht | ht
      · have h0 : ∀ x : EuclideanSpace ℝ (Fin N), ‖gaussWeierstrassKernel (x, t)‖ = 0 :=
          fun x ↦ by simp [gaussWeierstrassKernel_of_nonpos (z := (x, t)) ht]
        simp [h0]
      · rw [show (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖gaussWeierstrassKernel (x, t)‖) =
          TauCeti.heatKernel t from funext fun x ↦ by
            rw [gaussWeierstrassKernel_of_pos (z := (x, t)) ht,
              Real.norm_of_nonneg (TauCeti.heatKernel_pos ht x).le],
          TauCeti.integral_heatKernel ht]
  have hswap : Integrable (gaussWeierstrassKernel (N := N))
      (volume.prod (volume.restrict (Ioo a b))) :=
    (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mp hprod_int
  have hvol : (volume : Measure (SpaceTime N)).restrict (univ ×ˢ Ioo a b) =
      volume.prod (volume.restrict (Ioo a b)) := by
    rw [Measure.volume_eq_prod (EuclideanSpace ℝ (Fin N)) ℝ,
      ← Measure.restrict_univ (μ := (volume : Measure (EuclideanSpace ℝ (Fin N)))),
      Measure.prod_restrict, Measure.restrict_univ]
  rw [IntegrableOn, hvol]; exact hswap

/-- The Gauss-Weierstrass kernel $\Gamma$ is locally integrable on $\mathbb{R}^{N+1}$. -/
theorem locallyIntegrable_gaussWeierstrassKernel {N : ℕ} :
    LocallyIntegrable (gaussWeierstrassKernel (N := N)) volume := fun z₀ ↦
  ⟨univ ×ˢ Ioo (z₀.2 - 1) (z₀.2 + 1),
    (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, by linarith, by linarith⟩,
    integrableOn_gaussWeierstrassKernel_univ_prod_Ioo⟩

private lemma integral_heatKernel_mul_laplacian_eq {N : ℕ} {s : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_cd : ContDiff ℝ 2 g) (hg_cpt : HasCompactSupport g) :
    ∫ y : EuclideanSpace ℝ (Fin N), TauCeti.heatKernel s y * Δ g y =
      ∫ y : EuclideanSpace ℝ (Fin N),
        Δ (TauCeti.heatKernel s : EuclideanSpace ℝ (Fin N) → ℝ) y * g y := by
  obtain ⟨R, hR⟩ := hg_cpt.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
  let R' : ℝ := max R 1
  have hR' : 0 ≤ R' := le_trans zero_le_one (le_max_right R 1)
  let η : EuclideanSpace ℝ (Fin N) → ℝ :=
    TauCeti.PDE.spatialRadialCutoff 0 (R' + 1) (R' + 2)
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η :=
    TauCeti.PDE.contDiff_spatialRadialCutoff 0 (R' + 1) (R' + 2)
  have hη_cpt : HasCompactSupport η :=
    TauCeti.PDE.hasCompactSupport_spatialRadialCutoff (by linarith) (by linarith)
  let v : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ η y * TauCeti.heatKernel s y
  have hv_cd : ContDiff ℝ 1 v := (hη_cd.of_le (by simp)).mul (TauCeti.contDiff_heatKernel s)
  have hv_cpt : HasCompactSupport v := hη_cpt.mul_right
  have hv_eq : ∀ y ∈ tsupport g,
      v =ᶠ[𝓝 y] (TauCeti.heatKernel s : EuclideanSpace ℝ (Fin N) → ℝ) := by
    intro y hy
    have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (R' + 1) := by
      have hyb := hR hy; rw [mem_closedBall] at hyb; rw [mem_ball]; linarith [le_max_left R (1 : ℝ)]
    refine Filter.mem_of_superset (isOpen_ball.mem_nhds hy_ball) fun w hw ↦ ?_
    have hη1 : η w = 1 :=
      TauCeti.PDE.spatialRadialCutoff_eq_one (by linarith) (by linarith) (ball_subset_closedBall hw)
    simp [v, hη1]
  have h1 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
    hg_cd hv_cd hv_cpt
  have h2 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
    (TauCeti.contDiff_heatKernel (k := 2) s) (hg_cd.of_le one_le_two) hg_cpt
  have hcomm : ∫ y, ⟪∇ g y, ∇ v y⟫_ℝ = ∫ y, ⟪∇ v y, ∇ g y⟫_ℝ :=
    integral_congr_ae (.of_forall fun y ↦ real_inner_comm _ _)
  have hL : ∫ y, v y * Δ g y = ∫ y, TauCeti.heatKernel s y * Δ g y := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ tsupport g
    · rw [(hv_eq y hy).self_of_nhds]
    · have hΔ0 : Δ g y = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hy (tsupport_laplacian_subset _ hm)
      simp [hΔ0]
  have hR'eq : ∫ y, ⟪∇ v y, ∇ g y⟫_ℝ =
      ∫ y, ⟪∇ (TauCeti.heatKernel s : EuclideanSpace ℝ (Fin N) → ℝ) y, ∇ g y⟫_ℝ := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ tsupport g
    · have hgrad : ∇ v y = ∇ (TauCeti.heatKernel s : EuclideanSpace ℝ (Fin N) → ℝ) y := by
        simp only [_root_.gradient, (hv_eq y hy).fderiv_eq]
      rw [hgrad]
    · have h0 : g =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hy
      have hg0 : ∇ g y = 0 := by
        simp only [_root_.gradient, h0.fderiv_eq, fderiv_const_apply, map_zero]
      simp [hg0]
  have hG : ∫ y, g y * Δ (TauCeti.heatKernel s : EuclideanSpace ℝ (Fin N) → ℝ) y =
      ∫ y, Δ (TauCeti.heatKernel s : EuclideanSpace ℝ (Fin N) → ℝ) y * g y :=
    integral_congr_ae (.of_forall fun y ↦ mul_comm _ _)
  linarith

private lemma hasDerivAt_integral_heatKernel_mul_self {N : ℕ}
    {ψ : SpaceTime N → ℝ} (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cpt : HasCompactSupport ψ)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r ↦ ∫ y : EuclideanSpace ℝ (Fin N), TauCeti.heatKernel r y * ψ (y, r))
      (∫ y : EuclideanSpace ℝ (Fin N),
        TauCeti.heatKernel s y * heatAdjointOp ψ (y, s)) s := by
  obtain ⟨R, hR⟩ := hψ_cpt.isCompact.isBounded.subset_closedBall (0 : SpaceTime N)
  let R' : ℝ := max R 1
  have hsupp_y : ∀ y r, y ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) R' → ψ (y, r) = 0 := by
    intro y r hy
    by_contra hne
    have hm : (y, r) ∈ tsupport ψ := subset_tsupport ψ (Function.mem_support.mpr hne)
    have hmb := hR hm
    rw [mem_closedBall, Prod.dist_eq] at hmb
    have hy_le : dist y 0 ≤ R := (le_max_left _ _).trans hmb
    rw [mem_closedBall] at hy
    exact hy (hy_le.trans (le_max_left R 1))
  let δ : ℝ := s / 2
  have hδ : 0 < δ := half_pos hs
  have hpos_cb : ∀ r ∈ closedBall s (δ / 2), 0 < r := fun r hr ↦ by
    rw [mem_closedBall, Real.dist_eq, abs_le] at hr
    dsimp [δ] at hr
    linarith [hr.1]
  have hdψ_eq : ∀ y r, deriv (fun q ↦ ψ (y, q)) r = fderiv ℝ ψ (y, r) (0, 1) := by
    intro y r
    have h := (hψ_cd.differentiable (by simp) (y, r)).hasFDerivAt.comp r
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) y r)
    rw [show (fun q ↦ ψ (y, q)) = ψ ∘ fun q ↦ (y, q) from rfl, h.hasDerivAt.deriv]
    simp
  have hI'_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        ((‖p.2‖ ^ 2 / (4 * p.1 ^ 2) - (N : ℝ) / (2 * p.1)) *
            TauCeti.PDE.heatKernelExt p.1 p.2) * ψ (p.2, p.1) +
          TauCeti.PDE.heatKernelExt p.1 p.2 * fderiv ℝ ψ (p.2, p.1) (0, 1))
      (closedBall s (δ / 2) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin N)) R') := by
    have hK : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ TauCeti.PDE.heatKernelExt p.1 p.2)
        (closedBall s (δ / 2) ×ˢ closedBall 0 R') :=
      TauCeti.PDE.contDiffOn_heatKernelExt_of_fst_pos.continuousOn.mono
        fun p hp ↦ hpos_cb p.1 hp.1
    have hcoef1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        ‖p.2‖ ^ 2 / (4 * p.1 ^ 2)) (closedBall s (δ / 2) ×ˢ closedBall 0 R') :=
      ((continuous_snd.norm.pow 2).continuousOn).div
        (continuousOn_const.mul (continuous_fst.pow 2).continuousOn)
        fun p hp ↦ by have := hpos_cb p.1 hp.1; positivity
    have hcoef2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        (N : ℝ) / (2 * p.1)) (closedBall s (δ / 2) ×ˢ closedBall 0 R') :=
      continuousOn_const.div (continuousOn_const.mul continuous_fst.continuousOn)
        fun p hp ↦ by have := hpos_cb p.1 hp.1; positivity
    have hψ_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ ψ (p.2, p.1))
        (closedBall s (δ / 2) ×ˢ closedBall 0 R') :=
      (hψ_cd.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousOn
    have hdψ_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ ψ (p.2, p.1) (0, 1))
        (closedBall s (δ / 2) ×ˢ closedBall 0 R') :=
      (((hψ_cd.continuous_fderiv (by simp)).comp
        (continuous_snd.prodMk continuous_fst)).clm_apply continuous_const).continuousOn
    exact (((hcoef1.sub hcoef2).mul hK).mul hψ_c).add (hK.mul hdψ_c)
  obtain ⟨B, hB⟩ := ((isCompact_closedBall s (δ / 2)).prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R')).exists_bound_of_continuousOn hI'_cont
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun r y ↦ TauCeti.heatKernel r y * ψ (y, r))
    (F' := fun r y ↦ Δ (TauCeti.heatKernel r : EuclideanSpace ℝ (Fin N) → ℝ) y * ψ (y, r) +
      TauCeti.heatKernel r y * deriv (fun q ↦ ψ (y, q)) r)
    (bound := (closedBall (0 : EuclideanSpace ℝ (Fin N)) R').indicator fun _ ↦ max B 0)
    (closedBall_mem_nhds s (half_pos hδ)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · suffices hint_eq :
        (∫ y : EuclideanSpace ℝ (Fin N),
          Δ (TauCeti.heatKernel s : EuclideanSpace ℝ (Fin N) → ℝ) y * ψ (y, s) +
            TauCeti.heatKernel s y * deriv (fun q ↦ ψ (y, q)) s) =
        ∫ y : EuclideanSpace ℝ (Fin N), TauCeti.heatKernel s y * heatAdjointOp ψ (y, s) by
      rwa [hint_eq] at hdiff
    have hψs_cd : ContDiff ℝ 2 (fun y ↦ ψ (y, s)) :=
      (hψ_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
    have hψs_cpt : HasCompactSupport (fun y ↦ ψ (y, s)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R') fun y hy ↦ by
        by_contra hnot; exact hy (hsupp_y y s hnot)
    have hi1 : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
        Δ (TauCeti.heatKernel s : EuclideanSpace ℝ (Fin N) → ℝ) y * ψ (y, s)) volume :=
      ((TauCeti.contDiff_heatKernel (k := 2) s).continuous_laplacian.mul
        hψs_cd.continuous).integrable_of_hasCompactSupport hψs_cpt.mul_left
    have hi2 : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
        TauCeti.heatKernel s y * deriv (fun q ↦ ψ (y, q)) s) volume := by
      have hd_cont : Continuous
          (fun y : EuclideanSpace ℝ (Fin N) ↦ deriv (fun q ↦ ψ (y, q)) s) := by
        simp_rw [hdψ_eq]
        exact ((hψ_cd.continuous_fderiv (by simp)).comp
          (continuous_id.prodMk continuous_const)).clm_apply continuous_const
      exact ((TauCeti.contDiff_heatKernel (k := 0) s).continuous.mul
        hd_cont).integrable_of_hasCompactSupport <|
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R') fun y hy ↦ by
          by_contra hnot
          have h0 : (fun q ↦ ψ (y, q)) = fun _ ↦ (0 : ℝ) := funext fun q ↦ hsupp_y y q hnot
          have hd0 : deriv (fun q ↦ ψ (y, q)) s = 0 := by rw [h0, deriv_const]
          exact hy (by simp [hd0])
    have hi3 : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
        TauCeti.heatKernel s y * Δ (fun w ↦ ψ (w, s)) y) volume :=
      ((TauCeti.contDiff_heatKernel (k := 0) s).continuous.mul
        hψs_cd.continuous_laplacian).integrable_of_hasCompactSupport
        (hψs_cpt.laplacian).mul_left
    rw [integral_add hi1 hi2, ← integral_heatKernel_mul_laplacian_eq hψs_cd hψs_cpt,
      ← integral_add hi3 hi2]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [heatAdjointOp_def]
    ring
  · filter_upwards [closedBall_mem_nhds s (half_pos hδ)] with r _
    exact ((TauCeti.contDiff_heatKernel (k := 0) r).continuous.mul
      (hψ_cd.continuous.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · have hψs_cpt : HasCompactSupport (fun y ↦ ψ (y, s)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R') fun y hy ↦ by
        by_contra hnot; exact hy (hsupp_y y s hnot)
    exact ((TauCeti.contDiff_heatKernel (k := 0) s).continuous.mul
      (hψ_cd.continuous.comp
        (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
      hψs_cpt.mul_left
  · have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦
        Δ (TauCeti.heatKernel s : EuclideanSpace ℝ (Fin N) → ℝ) y) :=
      (TauCeti.contDiff_heatKernel (k := 2) s).continuous_laplacian
    have h2 : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦ ψ (y, s)) :=
      hψ_cd.continuous.comp (continuous_id.prodMk continuous_const)
    have h3 : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦ TauCeti.heatKernel s y) :=
      (TauCeti.contDiff_heatKernel (k := 0) s).continuous
    have h4 : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦ deriv (fun q ↦ ψ (y, q)) s) := by
      simp_rw [hdψ_eq]
      exact ((hψ_cd.continuous_fderiv (by simp)).comp
        (continuous_id.prodMk continuous_const)).clm_apply continuous_const
    exact ((h1.mul h2).add (h3.mul h4)).aestronglyMeasurable
  · refine .of_forall fun y r hr ↦ ?_
    by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R'
    · rw [indicator_of_mem hy]
      have hr_pos := hpos_cb r hr
      have hpt := hB (r, y) ⟨hr, hy⟩
      simp only [TauCeti.laplacian_heatKernel, finrank_euclideanSpace_fin, hdψ_eq y r]
      rw [← TauCeti.PDE.heatKernelExt_of_pos hr_pos y]
      exact hpt.trans (le_max_left _ _)
    · rw [indicator_of_notMem hy]
      have h0 : ∀ q, ψ (y, q) = 0 := fun q ↦ hsupp_y y q hy
      have hd0 : deriv (fun q ↦ ψ (y, q)) r = 0 := by
        rw [show (fun q ↦ ψ (y, q)) = fun _ ↦ (0 : ℝ) from funext h0, deriv_const]
      simp [h0 r, hd0]
  · exact (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      isClosed_closedBall.measurableSet
  · refine .of_forall fun y r hr ↦ ?_
    have hr_pos := hpos_cb r hr
    have hK_d := TauCeti.hasDerivAt_heatKernel hr_pos y
    have hψ_d : HasDerivAt (fun q ↦ ψ (y, q)) (deriv (fun q ↦ ψ (y, q)) r) r := by
      have h := (hψ_cd.differentiable (by simp) (y, r)).hasFDerivAt.comp r
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) y r)
      rw [show (fun q ↦ ψ (y, q)) = ψ ∘ fun q ↦ (y, q) from rfl] at *
      exact h.hasDerivAt.congr_deriv h.hasDerivAt.deriv.symm
    exact hK_d.mul hψ_d

private lemma tendsto_integral_heatKernel_mul_zero {N : ℕ}
    {ψ : SpaceTime N → ℝ} (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cpt : HasCompactSupport ψ) :
    Tendsto (fun s : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin N), TauCeti.heatKernel s y * ψ (y, s))
      (𝓝[>] 0) (𝓝 (ψ 0)) := by
  obtain ⟨R, hR⟩ := hψ_cpt.isCompact.isBounded.subset_closedBall (0 : SpaceTime N)
  let R' : ℝ := max R 1
  have hsupp_y : ∀ y r, y ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) R' → ψ (y, r) = 0 := by
    intro y r hy
    by_contra hne
    have hm : (y, r) ∈ tsupport ψ := subset_tsupport ψ (Function.mem_support.mpr hne)
    have hmb := hR hm
    rw [mem_closedBall, Prod.dist_eq] at hmb
    have hy_le : dist y 0 ≤ R := (le_max_left _ _).trans hmb
    rw [mem_closedBall] at hy
    exact hy (hy_le.trans (le_max_left R 1))
  have hψ0_cont : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦ ψ (y, 0)) :=
    hψ_cd.continuous.comp (continuous_id.prodMk continuous_const)
  have hψ0_cpt : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin N) ↦ ψ (y, 0)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R') fun y hy ↦ by
      by_contra hnot; exact hy (hsupp_y y 0 hnot)
  obtain ⟨Mv, hMv⟩ := hψ0_cont.bounded_above_of_compact_support hψ0_cpt
  have hlim1 : Tendsto (fun s : ℝ ↦ (TauCeti.heatKernel s ⋆ fun y ↦ ψ (y, 0)) 0)
      (𝓝[>] 0) (𝓝 (ψ 0)) := by
    have hsub : Tendsto (fun s : ℝ ↦ (s, (0 : EuclideanSpace ℝ (Fin N))))
        (𝓝[>] 0) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (0 : EuclideanSpace ℝ (Fin N))) :=
      Tendsto.prodMk tendsto_id tendsto_const_nhds
    exact (TauCeti.tendsto_heatKernel_convolution hψ0_cont.aestronglyMeasurable
      (.of_forall hMv) hψ0_cont.continuousAt).comp hsub
  have hlim2 : Tendsto (fun s : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin N),
      TauCeti.heatKernel s y * (ψ (y, s) - ψ (y, 0))) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hunif : UniformContinuousOn ψ
        (closedBall (0 : EuclideanSpace ℝ (Fin N)) R' ×ˢ Icc (-1) 1) :=
      ((isCompact_closedBall 0 R').prod isCompact_Icc).uniformContinuousOn_of_continuous
        hψ_cd.continuous.continuousOn
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
    have hpos : 0 < min δ 1 := lt_min hδ one_pos
    have hmem : Ioo (0 : ℝ) (min δ 1) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT hpos
    filter_upwards [hmem] with s hs
    have hs_pos : 0 < s := hs.1
    have hdiff_le : ∀ y, |ψ (y, s) - ψ (y, 0)| ≤ ε / 2 := by
      intro y
      by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R'
      · have hs_mem : (y, s) ∈ closedBall 0 R' ×ˢ Icc (-1) 1 :=
          ⟨hy, ⟨by linarith, hs.2.le.trans (min_le_right δ 1)⟩⟩
        have h0_mem : (y, (0 : ℝ)) ∈ closedBall 0 R' ×ˢ Icc (-1) 1 :=
          ⟨hy, ⟨by norm_num, by norm_num⟩⟩
        have hdist : dist (y, s) (y, (0 : ℝ)) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, sub_zero,
            abs_of_pos hs_pos]
          exact hs.2.trans_le (min_le_left _ _)
        simpa [Real.dist_eq] using (hδ_uc (y, s) hs_mem (y, 0) h0_mem hdist).le
      · rw [hsupp_y y s hy, hsupp_y y 0 hy, sub_self, abs_zero]
        exact (half_pos hε).le
    rw [Real.dist_eq, sub_zero]
    have hint_K : Integrable (TauCeti.heatKernel s : EuclideanSpace ℝ (Fin N) → ℝ) volume :=
      TauCeti.integrable_heatKernel hs_pos
    have hle_int : ‖∫ y : EuclideanSpace ℝ (Fin N),
        TauCeti.heatKernel s y * (ψ (y, s) - ψ (y, 0))‖ ≤ ε / 2 := by
      calc ‖∫ y : EuclideanSpace ℝ (Fin N), TauCeti.heatKernel s y * (ψ (y, s) - ψ (y, 0))‖
          ≤ ∫ y : EuclideanSpace ℝ (Fin N), TauCeti.heatKernel s y * (ε / 2) := by
            refine norm_integral_le_of_norm_le (hint_K.mul_const (ε / 2)) (.of_forall fun y ↦ ?_)
            rw [norm_mul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hs_pos _).le,
              Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hdiff_le y) (TauCeti.heatKernel_pos hs_pos _).le
        _ = (∫ y : EuclideanSpace ℝ (Fin N), TauCeti.heatKernel s y) * (ε / 2) :=
            integral_mul_const _ _
        _ = ε / 2 := by rw [TauCeti.integral_heatKernel hs_pos, one_mul]
    exact (show |∫ y, TauCeti.heatKernel s y * (ψ (y, s) - ψ (y, 0))| ≤ ε / 2 from hle_int).trans_lt
      (half_lt_self hε)
  have hsum := hlim1.add hlim2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hconv_eq : (TauCeti.heatKernel s ⋆ fun y ↦ ψ (y, 0)) 0 =
      ∫ y : EuclideanSpace ℝ (Fin N), TauCeti.heatKernel s y * ψ (y, 0) := by
    rw [convolution_def, ← integral_neg_eq_self (fun z ↦
      ContinuousLinearMap.lsmul ℝ ℝ (TauCeti.heatKernel s z) (ψ (0 - z, 0))) volume]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp [TauCeti.heatKernel_neg]
  have hi1 : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
      TauCeti.heatKernel s y * ψ (y, 0)) volume :=
    ((TauCeti.contDiff_heatKernel (k := 0) s).continuous.mul
      hψ0_cont).integrable_of_hasCompactSupport hψ0_cpt.mul_left
  have hψs_cpt : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin N) ↦ ψ (y, s)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R') fun y hy ↦ by
      by_contra hnot; exact hy (hsupp_y y s hnot)
  have hi2 : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
      TauCeti.heatKernel s y * (ψ (y, s) - ψ (y, 0))) volume :=
    ((TauCeti.contDiff_heatKernel (k := 0) s).continuous.mul
      ((hψ_cd.continuous.comp
        (continuous_id.prodMk continuous_const)).sub hψ0_cont)).integrable_of_hasCompactSupport
      (hψs_cpt.sub hψ0_cpt).mul_left
  rw [hconv_eq, ← integral_add hi1 hi2]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  ring

/-- **Fundamental solution identity** (`\eqref{a1}`): for every $z \in \mathbb{R}^{N+1}$ and
every compactly supported smooth function $\varphi \in C_0^\infty(\mathbb{R}^{N+1})$,
$\varphi(z) = -\int_{\mathbb{R}^{N+1}} \Gamma(z - \zeta) H\varphi(\zeta)\, d\zeta$. -/
theorem eq_neg_integral_gaussWeierstrassKernel_mul_heatOp {N : ℕ}
    {φ : SpaceTime N → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (z : SpaceTime N) :
    φ z = -∫ ζ : SpaceTime N, gaussWeierstrassKernel (z - ζ) * heatOp φ ζ := by
  let ψ : SpaceTime N → ℝ := fun w ↦ φ (z - w)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (contDiff_const.sub contDiff_id)
  have hψ_cpt : HasCompactSupport ψ :=
    (show ψ = φ ∘ Homeomorph.subLeft z from rfl) ▸ hφc.comp_homeomorph (Homeomorph.subLeft z)
  have hrefl : ∀ w : SpaceTime N, heatOp φ (z - w) = heatAdjointOp ψ w := fun w ↦
    (heatAdjointOp_comp_sub_left φ z w).symm
  have hchange : ∫ ζ : SpaceTime N, gaussWeierstrassKernel (z - ζ) * heatOp φ ζ =
      ∫ w : SpaceTime N, gaussWeierstrassKernel w * heatAdjointOp ψ w := by
    have : Measure.IsAddHaarMeasure (volume : Measure (SpaceTime N)) := by
      rw [Measure.volume_eq_prod (EuclideanSpace ℝ (Fin N)) ℝ]; infer_instance
    rw [← integral_sub_left_eq_self (fun w ↦ gaussWeierstrassKernel w * heatAdjointOp ψ w) volume z]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    dsimp only; rw [← hrefl (z - ζ), sub_sub_self]
  rw [hchange]
  obtain ⟨R, hR⟩ := hψ_cpt.isCompact.isBounded.subset_closedBall (0 : SpaceTime N)
  let R' : ℝ := max R 1
  let T : ℝ := R' + 1
  have hT_pos : 0 < T := by dsimp [T, R']; linarith [le_max_right R (1 : ℝ)]
  have hsupp_t : ∀ (y : EuclideanSpace ℝ (Fin N)) (s : ℝ), T ≤ s → ψ (y, s) = 0 := by
    intro y s hs
    by_contra hne
    have hmb := hR (subset_tsupport ψ (Function.mem_support.mpr hne))
    rw [mem_closedBall, Prod.dist_eq] at hmb
    have hs_le : dist s 0 ≤ R := (le_max_right _ _).trans hmb
    rw [Real.dist_eq, sub_zero] at hs_le
    have : s ≤ R := (le_abs_self s).trans hs_le
    dsimp [T, R'] at hs; linarith [le_max_left R (1 : ℝ)]
  let F : ℝ → ℝ := fun s ↦ ∫ y : EuclideanSpace ℝ (Fin N), TauCeti.heatKernel s y * ψ (y, s)
  let G : ℝ → ℝ := fun s ↦
    ∫ y : EuclideanSpace ℝ (Fin N), TauCeti.heatKernel s y * heatAdjointOp ψ (y, s)
  have hFT : F T = 0 := by simp [F, hsupp_t _ T le_rfl]
  have hHψ_cont : Continuous (heatAdjointOp ψ) :=
    continuous_heatAdjointOp_of_contDiff (hψ_cd.of_le (by simp))
  have hHψ_cpt : HasCompactSupport (heatAdjointOp ψ) := hasCompactSupport_heatAdjointOp hψ_cpt
  have hG_cont : ContinuousOn G (Ioi 0) := by
    intro s₀ (hs₀ : 0 < s₀)
    refine ContinuousAt.continuousWithinAt ?_
    let δ : ℝ := s₀ / 2
    have hδ : 0 < δ := half_pos hs₀
    have hpos_cb : ∀ r ∈ closedBall s₀ (δ / 2), 0 < r := fun r hr ↦ by
      rw [mem_closedBall, Real.dist_eq, abs_le] at hr; dsimp [δ] at hr; linarith [hr.1]
    have hK_cont : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
          TauCeti.PDE.heatKernelExt p.1 p.2 * heatAdjointOp ψ (p.2, p.1))
        (closedBall s₀ (δ / 2) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin N)) R') :=
      (TauCeti.PDE.contDiffOn_heatKernelExt_of_fst_pos.continuousOn.mono
        fun p (hp : p ∈ closedBall s₀ (δ / 2) ×ˢ closedBall 0 R') ↦ hpos_cb p.1 hp.1).mul
        (hHψ_cont.comp (continuous_snd.prodMk continuous_fst)).continuousOn
    obtain ⟨B, hB⟩ := ((isCompact_closedBall s₀ (δ / 2)).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R')).exists_bound_of_continuousOn hK_cont
    refine continuousAt_of_dominated
      (bound := (closedBall (0 : EuclideanSpace ℝ (Fin N)) R').indicator fun _ ↦ max B 0)
      ?_ ?_ ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        isClosed_closedBall.measurableSet) ?_
    · filter_upwards [closedBall_mem_nhds s₀ (half_pos hδ)] with r _
      exact ((TauCeti.contDiff_heatKernel (k := 0) r).continuous.mul
        (hHψ_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    · filter_upwards [closedBall_mem_nhds s₀ (half_pos hδ)] with r hr
      refine .of_forall fun y ↦ ?_
      by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R'
      · rw [indicator_of_mem hy, ← TauCeti.PDE.heatKernelExt_of_pos (hpos_cb r hr) y]
        exact (hB (r, y) ⟨hr, hy⟩).trans (le_max_left _ _)
      · rw [indicator_of_notMem hy]
        have h0 : heatAdjointOp ψ (y, r) = 0 :=
          heatAdjointOp_eq_zero_of_notMem_tsupport fun hm ↦ by
            have hmb := hR hm; rw [mem_closedBall, Prod.dist_eq] at hmb
            have hy_le : dist y 0 ≤ R := (le_max_left _ _).trans hmb
            rw [mem_closedBall] at hy; exact hy (hy_le.trans (le_max_left R 1))
        simp [h0]
    · refine .of_forall fun y ↦ ?_
      have hev : (fun r ↦ TauCeti.heatKernel r y * heatAdjointOp ψ (y, r)) =ᶠ[𝓝 s₀]
          fun r ↦ TauCeti.PDE.heatKernelExt r y * heatAdjointOp ψ (y, r) := by
        filter_upwards [closedBall_mem_nhds s₀ (half_pos hδ)] with r hr
        rw [TauCeti.PDE.heatKernelExt_of_pos (hpos_cb r hr) y]
      have hcat : ContinuousAt
          (fun r ↦ TauCeti.PDE.heatKernelExt r y * heatAdjointOp ψ (y, r)) s₀ :=
        ((TauCeti.PDE.contDiffOn_heatKernelExt_of_fst_pos.continuousOn.continuousAt
          ((isOpen_lt continuous_const continuous_fst).mem_nhds hs₀)).comp
          (continuous_id.prodMk continuous_const).continuousAt).mul
          (hHψ_cont.comp ((continuous_const (y := y)).prodMk continuous_id)).continuousAt
      exact hcat.congr_of_eventuallyEq hev
  obtain ⟨M, hM⟩ := hHψ_cont.bounded_above_of_compact_support hHψ_cpt
  have hG_bound : ∀ s ∈ Ioc 0 T, ‖G s‖ ≤ M := by
    intro s hs
    have hs_pos : 0 < s := hs.1
    have hint_K : Integrable (TauCeti.heatKernel s : EuclideanSpace ℝ (Fin N) → ℝ) volume :=
      TauCeti.integrable_heatKernel hs_pos
    calc ‖G s‖ ≤ ∫ y : EuclideanSpace ℝ (Fin N), TauCeti.heatKernel s y * M := by
          refine norm_integral_le_of_norm_le (hint_K.mul_const M) (.of_forall fun y ↦ ?_)
          rw [norm_mul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hs_pos _).le,
            Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hM (y, s)) (TauCeti.heatKernel_pos hs_pos _).le
      _ = (∫ y : EuclideanSpace ℝ (Fin N), TauCeti.heatKernel s y) * M := integral_mul_const _ _
      _ = M := by rw [TauCeti.integral_heatKernel hs_pos, one_mul]
  have hlim_int : Tendsto (fun ε : ℝ ↦ ∫ s in ε..T, G s) (𝓝[>] 0) (𝓝 (∫ s in Ioc 0 T, G s)) := by
    have hG_int : IntegrableOn G (Ioc 0 T) volume := by
      have hmeas : AEStronglyMeasurable G (volume.restrict (Ioc 0 T)) :=
        (hG_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
      refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hG_bound s hs
    have hM0 : 0 ≤ M := (norm_nonneg (G (T / 2))).trans
      (hG_bound (T / 2) ⟨half_pos hT_pos, half_le_self hT_pos.le⟩)
    have hlim_ind : Tendsto (fun ε : ℝ ↦ ∫ s in Ioc 0 T, (Ioc ε T).indicator G s)
        (𝓝[>] 0) (𝓝 (∫ s in Ioc 0 T, G s)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      · filter_upwards [self_mem_nhdsWithin] with ε _
        exact hG_int.aestronglyMeasurable.indicator measurableSet_Ioc
      · filter_upwards [self_mem_nhdsWithin] with ε _
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        by_cases hsε : s ∈ Ioc ε T
        · rw [indicator_of_mem hsε]; exact hG_bound s hs
        · rw [indicator_of_notMem hsε, norm_zero]; exact hM0
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (Ioc ε T).indicator G s = G s := by
          filter_upwards [Ioo_mem_nhdsGT hs.1] with ε hε
          exact indicator_of_mem (⟨hε.2, hs.2⟩ : s ∈ Ioc ε T) G
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    refine hlim_ind.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hT_pos] with ε hε
    rw [intervalIntegral.integral_of_le hε.2.le, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_left hε.1.le)]
  have hlim_ftc : Tendsto (fun ε : ℝ ↦ ∫ s in ε..T, G s) (𝓝[>] 0) (𝓝 (-ψ 0)) := by
    have hsub := (tendsto_const_nhds (x := F T)).sub
      (tendsto_integral_heatKernel_mul_zero hψ_cd hψ_cpt)
    rw [hFT, zero_sub] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hT_pos] with ε hε
    have hderiv : ∀ s ∈ uIcc ε T, HasDerivAt F (G s) s := by
      rw [uIcc_of_le hε.2.le]
      intro s hs; exact hasDerivAt_integral_heatKernel_mul_self hψ_cd hψ_cpt (hε.1.trans_le hs.1)
    have hint : IntervalIntegrable G volume ε T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hε.2.le]
      exact ((hG_cont.mono fun s (hs : s ∈ Icc ε T) ↦ hε.1.trans_le hs.1).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [hftc, hFT, zero_sub]
  have hIoc_eq : ∫ s in Ioc 0 T, G s = -ψ 0 := tendsto_nhds_unique hlim_int hlim_ftc
  have hsupp_Hψ : ∀ (y : EuclideanSpace ℝ (Fin N)) (s : ℝ),
      (y, s) ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) R' ×ˢ Ioc 0 T →
      gaussWeierstrassKernel (y, s) * heatAdjointOp ψ (y, s) = 0 := by
    intro y s hw
    simp only [mem_prod, mem_Ioc, not_and_or, not_lt, not_le] at hw
    rcases hw with hy | hs0 | hsT
    · have h0 : heatAdjointOp ψ (y, s) = 0 :=
        heatAdjointOp_eq_zero_of_notMem_tsupport fun hm ↦ by
          have hmb := hR hm; rw [mem_closedBall, Prod.dist_eq] at hmb
          have hy_le : dist y 0 ≤ R := (le_max_left _ _).trans hmb
          rw [mem_closedBall] at hy; exact hy (hy_le.trans (le_max_left R 1))
      simp [h0]
    · simp [gaussWeierstrassKernel_of_nonpos (z := (y, s)) hs0]
    · have h0 : heatAdjointOp ψ (y, s) = 0 :=
        heatAdjointOp_eq_zero_of_notMem_tsupport fun hm ↦ by
          have hmb := hR hm; rw [mem_closedBall, Prod.dist_eq] at hmb
          have hs_le : dist s 0 ≤ R := (le_max_right _ _).trans hmb
          rw [Real.dist_eq, sub_zero] at hs_le
          have : s ≤ R := (le_abs_self s).trans hs_le
          dsimp [T, R'] at hsT; linarith [le_max_left R (1 : ℝ)]
      simp [h0]
  have hint_box : IntegrableOn
      (fun w : SpaceTime N ↦ gaussWeierstrassKernel w * heatAdjointOp ψ w)
      (closedBall (0 : EuclideanSpace ℝ (Fin N)) R' ×ˢ Ioc 0 T) volume := by
    have hint_cc : IntegrableOn (gaussWeierstrassKernel (N := N))
        (closedBall (0 : EuclideanSpace ℝ (Fin N)) R' ×ˢ Icc 0 T) volume :=
      (integrableOn_gaussWeierstrassKernel_univ_prod_Ioo (N := N) (a := -1) (b := T + 1)).mono_set
        (prod_mono (subset_univ _) fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    exact (hint_cc.mul_continuousOn hHψ_cont.continuousOn
      ((isCompact_closedBall 0 R').prod isCompact_Icc)).mono_set
      (prod_mono_right Ioc_subset_Icc_self)
  have hfub : ∫ w in closedBall (0 : EuclideanSpace ℝ (Fin N)) R' ×ˢ Ioc 0 T,
      gaussWeierstrassKernel w * heatAdjointOp ψ w =
      ∫ s in Ioc 0 T, ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin N)) R',
        gaussWeierstrassKernel (y, s) * heatAdjointOp ψ (y, s) := by
    have hprod_meas : (volume : Measure (SpaceTime N)).restrict
        (closedBall (0 : EuclideanSpace ℝ (Fin N)) R' ×ˢ Ioc 0 T) =
        (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin N)) R')).prod
          (volume.restrict (Ioc 0 T)) := by
      rw [Measure.volume_eq_prod (EuclideanSpace ℝ (Fin N)) ℝ, Measure.prod_restrict]
    rw [hprod_meas]; exact integral_prod_symm _ (hprod_meas ▸ hint_box)
  have hinner_eq : ∀ s ∈ Ioc 0 T,
      (∫ y in closedBall (0 : EuclideanSpace ℝ (Fin N)) R',
        gaussWeierstrassKernel (y, s) * heatAdjointOp ψ (y, s)) = G s := by
    intro s hs
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
      hsupp_Hψ y s fun hm ↦ hy hm.1]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; rw [gaussWeierstrassKernel_of_pos (z := ((y, s) : SpaceTime N)) hs.1]
  have htot : ∫ w : SpaceTime N, gaussWeierstrassKernel w * heatAdjointOp ψ w = -ψ 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ hsupp_Hψ w.1 w.2 hw,
      hfub, setIntegral_congr_fun measurableSet_Ioc hinner_eq, hIoc_eq]
  rw [htot, neg_neg]; simp [ψ]

/-! ### 2. Caloric Norm and Caloric Disks -/

/-- The caloric norm $\|z\| = (|x|^4 + t^2)^{1/4}$ of $z = (x, t) \in \mathbb{R}^N \times
\mathbb{R}$. -/
def caloricNorm {N : ℕ} (z : SpaceTime N) : ℝ :=
  (‖z.1‖ ^ 4 + z.2 ^ 2) ^ ((1 : ℝ) / 4)

/-- Pointwise unfolding of `caloricNorm`. -/
theorem caloricNorm_def {N : ℕ} (z : SpaceTime N) :
    caloricNorm z = (‖z.1‖ ^ 4 + z.2 ^ 2) ^ ((1 : ℝ) / 4) := by
  rw [caloricNorm]

@[simp, grind =]
theorem caloricNorm_apply {N : ℕ} (z : SpaceTime N) :
    caloricNorm z = (‖z.1‖ ^ 4 + z.2 ^ 2) ^ ((1 : ℝ) / 4) := by
  rw [caloricNorm]

/-- The caloric norm is everywhere nonnegative. -/
theorem caloricNorm_nonneg {N : ℕ} (z : SpaceTime N) : 0 ≤ caloricNorm z := by
  rw [caloricNorm_apply]; exact Real.rpow_nonneg (by positivity) _

/-- The caloric norm of the origin is zero. -/
theorem caloricNorm_zero (N : ℕ) : caloricNorm (0 : SpaceTime N) = 0 := by
  simp [caloricNorm_apply, Real.zero_rpow]

/-- Symmetry of the caloric norm under negation: $\|-z\| = \|z\|$. -/
theorem caloricNorm_neg {N : ℕ} (z : SpaceTime N) : caloricNorm (-z) = caloricNorm z := by
  simp [caloricNorm_apply]

/-- Fourth power of the caloric norm: $\|z\|^4 = |x|^4 + t^2$. -/
theorem caloricNorm_pow_four {N : ℕ} (z : SpaceTime N) :
    caloricNorm z ^ 4 = ‖z.1‖ ^ 4 + z.2 ^ 2 := by
  rw [caloricNorm_apply, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

/-- Definiteness of the caloric norm: $\|z\| = 0 \iff z = 0$. -/
theorem caloricNorm_eq_zero_iff {N : ℕ} (z : SpaceTime N) :
    caloricNorm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h4 : ‖z.1‖ ^ 4 + z.2 ^ 2 = 0 := by rw [← caloricNorm_pow_four, h]; norm_num
    have hx : ‖z.1‖ ^ 4 = 0 := by nlinarith [pow_nonneg (norm_nonneg z.1) 4, sq_nonneg z.2]
    have ht : z.2 ^ 2 = 0 := by nlinarith [pow_nonneg (norm_nonneg z.1) 4, sq_nonneg z.2]
    exact Prod.ext (norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num)).mp hx))
      ((pow_eq_zero_iff (by norm_num)).mp ht)
  · rintro rfl; exact caloricNorm_zero N

/-- Positivity of the caloric norm away from the origin. -/
theorem caloricNorm_pos_iff {N : ℕ} (z : SpaceTime N) :
    0 < caloricNorm z ↔ z ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, caloricNorm_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨caloricNorm_nonneg z, h⟩⟩

/-- Spatial Euclidean norm bound $|x| \le \|(x, t)\|$. -/
theorem norm_fst_le_caloricNorm {N : ℕ} (z : SpaceTime N) :
    ‖z.1‖ ≤ caloricNorm z := by
  have h4 : ‖z.1‖ ^ 4 ≤ caloricNorm z ^ 4 := by rw [caloricNorm_pow_four]; linarith [sq_nonneg z.2]
  have h2 : ‖z.1‖ ^ 2 ≤ caloricNorm z ^ 2 := by
    nlinarith [sq_nonneg ‖z.1‖, sq_nonneg (caloricNorm z)]
  nlinarith [norm_nonneg z.1, caloricNorm_nonneg z]

/-- Temporal bound $|t| \le \|(x, t)\|^2$. -/
theorem abs_snd_le_caloricNorm_sq {N : ℕ} (z : SpaceTime N) :
    |z.2| ≤ caloricNorm z ^ 2 := by
  have h4 : |z.2| ^ 2 ≤ (caloricNorm z ^ 2) ^ 2 := by
    rw [sq_abs, ← pow_mul, show 2 * 2 = 4 by norm_num, caloricNorm_pow_four]
    linarith [pow_nonneg (norm_nonneg z.1) 4]
  nlinarith [abs_nonneg z.2, sq_nonneg (caloricNorm z)]

/-- Continuity of the caloric norm on $\mathbb{R}^N \times \mathbb{R}$. -/
theorem continuous_caloricNorm {N : ℕ} : Continuous (caloricNorm (N := N)) := by
  rw [show (caloricNorm (N := N)) = fun z : SpaceTime N ↦ (‖z.1‖ ^ 4 + z.2 ^ 2) ^ ((1 : ℝ) / 4)
    from funext caloricNorm_apply]
  exact ((continuous_fst.norm.pow 4).add (continuous_snd.pow 2)).rpow_const fun _ ↦
    Or.inr (by norm_num)

/-- The caloric disk $D(z_0, r) = \{z \in \mathbb{R}^{N+1} : \|z - z_0\| < r\}$ of center
$z_0$ and radius $r$. -/
def caloricDisk {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) : Set (SpaceTime N) :=
  {z | caloricNorm (z - z₀) < r}

/-- Set-level unfolding of `caloricDisk`. -/
theorem caloricDisk_def {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    caloricDisk z₀ r = {z | caloricNorm (z - z₀) < r} := by rw [caloricDisk]

@[simp, grind =]
theorem mem_caloricDisk_iff {N : ℕ} {z₀ z : SpaceTime N} {r : ℝ} :
    z ∈ caloricDisk z₀ r ↔ caloricNorm (z - z₀) < r := by rw [caloricDisk, mem_ofPred_eq]

/-- Every caloric disk $D(z_0, r)$ is open in $\mathbb{R}^N \times \mathbb{R}$. -/
theorem isOpen_caloricDisk {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) : IsOpen (caloricDisk z₀ r) := by
  rw [caloricDisk_def]
  exact isOpen_lt (continuous_caloricNorm.comp (continuous_id.sub continuous_const))
    continuous_const

/-- The center $z_0$ lies in $D(z_0, r)$ whenever $r > 0$. -/
theorem mem_caloricDisk_self {N : ℕ} (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r) :
    z₀ ∈ caloricDisk z₀ r := by simpa using hr

/-- Every caloric disk $D(z_0, r)$ of positive radius $r > 0$ is nonempty. -/
theorem nonempty_caloricDisk {N : ℕ} (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r) :
    (caloricDisk z₀ r).Nonempty := ⟨z₀, mem_caloricDisk_self z₀ hr⟩

/-- Monotonicity of caloric disks in the radius $r$. -/
theorem caloricDisk_mono {N : ℕ} (z₀ : SpaceTime N) {r₁ r₂ : ℝ} (hle : r₁ ≤ r₂) :
    caloricDisk z₀ r₁ ⊆ caloricDisk z₀ r₂ := fun _ hz ↦ (mem_caloricDisk_iff.mp hz).trans_le hle

/-- Every caloric disk $D(z_0, r)$ is metrically bounded. -/
theorem isBounded_caloricDisk {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    Bornology.IsBounded (caloricDisk z₀ r) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨‖z₀‖ + |r| + r ^ 2, fun z hz ↦ ?_⟩
  have hlt : caloricNorm (z - z₀) < r := mem_caloricDisk_iff.mp hz
  have hx : ‖z.1 - z₀.1‖ ≤ |r| :=
    (norm_fst_le_caloricNorm (z - z₀)).trans (hlt.le.trans (le_abs_self r))
  have ht : |z.2 - z₀.2| ≤ r ^ 2 :=
    (abs_snd_le_caloricNorm_sq (z - z₀)).trans (by nlinarith [caloricNorm_nonneg (z - z₀)])
  have hsub : ‖z - z₀‖ ≤ |r| + r ^ 2 := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact max_le (hx.trans (le_add_of_nonneg_right (sq_nonneg r)))
      (ht.trans (le_add_of_nonneg_left (abs_nonneg r)))
  calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by rw [add_sub_cancel]
    _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
    _ ≤ ‖z₀‖ + |r| + r ^ 2 := by linarith

/-- The closure of any caloric disk $D(z_0, r)$ is compact. -/
theorem isCompact_closure_caloricDisk {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    IsCompact (closure (caloricDisk z₀ r)) := (isBounded_caloricDisk z₀ r).isCompact_closure

/-- Every point of $\overline{D(z_0, r)}$ satisfies $\|z - z_0\| \le r$. -/
theorem closure_caloricDisk_subset {N : ℕ} (z₀ : SpaceTime N) (r : ℝ) :
    closure (caloricDisk z₀ r) ⊆ {z | caloricNorm (z - z₀) ≤ r} :=
  closure_minimal (fun _ hz ↦ (mem_caloricDisk_iff.mp hz).le)
    (isClosed_le (continuous_caloricNorm.comp (continuous_id.sub continuous_const))
      continuous_const)

/-- For $r > 0$, $\overline{D(z_0, r)} \subseteq D(z_0, 2r)$. -/
theorem closure_caloricDisk_subset_caloricDisk_two {N : ℕ} (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r) :
    closure (caloricDisk z₀ r) ⊆ caloricDisk z₀ (2 * r) := fun z hz ↦ by
  have hle : caloricNorm (z - z₀) ≤ r := closure_caloricDisk_subset z₀ r hz
  rw [mem_caloricDisk_iff]; linarith

/-- Caloric disks centered at $z_0$ form a neighborhood basis of $z_0$ for the Euclidean
topology on $\mathbb{R}^N \times \mathbb{R}$. -/
theorem nhds_hasBasis_caloricDisk {N : ℕ} (z₀ : SpaceTime N) :
    (𝓝 z₀).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ caloricDisk z₀ r) := by
  refine ⟨fun U ↦ ?_⟩
  rw [Metric.mem_nhds_iff]
  constructor
  · rintro ⟨δ, hδ, hball⟩
    let r : ℝ := min (δ / 2) (Real.sqrt (δ / 2))
    have hr : 0 < r := lt_min (half_pos hδ) (Real.sqrt_pos.mpr (half_pos hδ))
    refine ⟨r, hr, fun z hz ↦ hball ?_⟩
    have hlt : caloricNorm (z - z₀) < r := mem_caloricDisk_iff.mp hz
    rw [mem_ball, Prod.dist_eq]
    have hx : dist z.1 z₀.1 < δ := by
      rw [dist_eq_norm]
      calc ‖z.1 - z₀.1‖ ≤ caloricNorm (z - z₀) := norm_fst_le_caloricNorm (z - z₀)
        _ < r := hlt
        _ ≤ δ / 2 := min_le_left _ _
        _ < δ := half_lt_self hδ
    have ht : dist z.2 z₀.2 < δ := by
      rw [Real.dist_eq]
      have hr_le_sqrt : r ≤ Real.sqrt (δ / 2) := min_le_right _ _
      have hr_sq : r ^ 2 ≤ δ / 2 := by
        calc r ^ 2 ≤ Real.sqrt (δ / 2) ^ 2 := by nlinarith [hr.le]
          _ = δ / 2 := Real.sq_sqrt (half_pos hδ).le
      calc |z.2 - z₀.2| ≤ caloricNorm (z - z₀) ^ 2 := abs_snd_le_caloricNorm_sq (z - z₀)
        _ ≤ r ^ 2 := by nlinarith [caloricNorm_nonneg (z - z₀)]
        _ ≤ δ / 2 := hr_sq
        _ < δ := half_lt_self hδ
    exact max_lt hx ht
  · rintro ⟨r, hr, hsub⟩
    let δ : ℝ := min (r / 2) (r ^ 2 / 2)
    have hδ : 0 < δ := lt_min (half_pos hr) (by positivity)
    refine ⟨δ, hδ, fun z hz ↦ hsub ?_⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hz
    rw [mem_caloricDisk_iff]
    have hx : ‖(z - z₀).1‖ ≤ r / 2 := (dist_eq_norm z.1 z₀.1 ▸ hz.1.le).trans (min_le_left _ _)
    have ht : |(z - z₀).2| ≤ r ^ 2 / 2 := (Real.dist_eq z.2 z₀.2 ▸ hz.2.le).trans (min_le_right _ _)
    have h4 : caloricNorm (z - z₀) ^ 4 < r ^ 4 := by
      rw [caloricNorm_pow_four]
      have hx4 : ‖(z - z₀).1‖ ^ 4 ≤ (r / 2) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hx 4
      have ht2 : (z - z₀).2 ^ 2 ≤ (r ^ 2 / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
      have hr4 : 0 < r ^ 4 := pow_pos hr 4
      linarith [show (r / 2) ^ 4 + (r ^ 2 / 2) ^ 2 = (5 / 16 : ℝ) * r ^ 4 by ring]
    by_contra hnot; push Not at hnot
    exact not_lt_of_ge (pow_le_pow_left₀ hr.le hnot 4) h4

/-- The collection $\{D(z_0, r) : z_0 \in \mathbb{R}^{N+1},\; r > 0\}$ of all caloric disks
of positive radius. -/
def caloricDiskBasis (N : ℕ) : Set (Set (SpaceTime N)) :=
  {D | ∃ (z₀ : SpaceTime N) (r : ℝ), 0 < r ∧ D = caloricDisk z₀ r}

/-- The family of caloric disks is a topological basis for the Euclidean topology on
$\mathbb{R}^N \times \mathbb{R}$. -/
theorem caloricDisk_basis (N : ℕ) :
    TopologicalSpace.IsTopologicalBasis (caloricDiskBasis N) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro D ⟨z₀, r, _, rfl⟩
    exact isOpen_caloricDisk z₀ r
  · intro z U hzU hU
    obtain ⟨r, hr, hsub⟩ := (nhds_hasBasis_caloricDisk z).mem_iff.mp (hU.mem_nhds hzU)
    exact ⟨caloricDisk z r, ⟨z, r, hr, rfl⟩, mem_caloricDisk_self z hr, hsub⟩

/-! ### 3. Interior Kernel Representation on Caloric Disks (Theorem `A1`) -/

private theorem contDiffOn_gradHeatKernelExt_spaceTime {N : ℕ} :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : SpaceTime N ↦ TauCeti.PDE.gradHeatKernelExt z.2 z.1) {z | z ≠ 0} := by
  intro z (hz : z ≠ 0)
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hx : z.1 ≠ 0
  · have hopen : IsOpen {w : SpaceTime N | w.1 ≠ 0} := isOpen_ne.preimage continuous_fst
    have hcomp : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w : SpaceTime N ↦ TauCeti.PDE.gradHeatKernelExt w.2 w.1) {w | w.1 ≠ 0} :=
      TauCeti.PDE.contDiffOn_gradHeatKernelExt_of_snd_ne_zero.comp
        (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hw ↦ hw
    exact hcomp.contDiffAt (hopen.mem_nhds hx)
  · push Not at hx
    have ht : z.2 ≠ 0 := fun ht0 ↦ hz (Prod.ext hx ht0)
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · have hopen : IsOpen {w : SpaceTime N | w.2 < 0} :=
        isOpen_lt continuous_snd continuous_const
      refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin N)))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hneg] with w (hw : w.2 < 0)
      exact TauCeti.PDE.gradHeatKernelExt_of_nonpos hw.le w.1
    · have hopen : IsOpen {w : SpaceTime N | 0 < w.2} :=
        isOpen_lt continuous_const continuous_snd
      have hcomp : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun w : SpaceTime N ↦ TauCeti.PDE.gradHeatKernelExt w.2 w.1) {w | 0 < w.2} :=
        TauCeti.PDE.contDiffOn_gradHeatKernelExt_of_fst_pos.comp
          (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hw ↦ hw
      exact hcomp.contDiffAt (hopen.mem_nhds hpos)

private theorem contDiff_spatialGradient {N : ℕ} {ψ : SpaceTime N → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ζ : SpaceTime N ↦ gradient (fun x ↦ ψ (x, ζ.2)) ζ.1) := by
  have heq : (fun ζ : SpaceTime N ↦ gradient (fun x ↦ ψ (x, ζ.2)) ζ.1) =
      fun ζ ↦ (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm
        ((fderiv ℝ ψ ζ).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ)) := by
    ext ζ
    have hcomp := ((hψ.differentiable (by simp) ζ).hasFDerivAt.comp ζ.1
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) ζ.1 ζ.2))
    rw [show (fun x ↦ ψ (x, ζ.2)) = ψ ∘ fun x ↦ (x, ζ.2) from rfl, _root_.gradient, hcomp.fderiv]
  rw [heq]
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ψ) := hψ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun ζ : SpaceTime N ↦
      (fderiv ℝ ψ ζ).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ)) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin N)) (SpaceTime N) ℝ |>.flip
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N)) ℝ)).contDiff.comp h1
  exact (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.contDiff.comp h2

private theorem contDiff_spatialLaplacian {N : ℕ} {ψ : SpaceTime N → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ζ : SpaceTime N ↦ Δ (fun x ↦ ψ (x, ζ.2)) ζ.1) := by
  have heq : (fun ζ : SpaceTime N ↦ Δ (fun x ↦ ψ (x, ζ.2)) ζ.1) =
      fun ζ ↦ heatOp ψ ζ + fderiv ℝ ψ ζ (0, 1) := by
    ext ζ
    have hd := ((hψ.differentiable (by simp) ζ).hasFDerivAt.comp ζ.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) ζ.1 ζ.2)).hasDerivAt
    rw [heatOp_def, show (fun t ↦ ψ (ζ.1, t)) = ψ ∘ fun t ↦ (ζ.1, t) from rfl, hd.deriv]
    simp
  rw [heq]
  exact (contDiff_heatOp hψ (by simp)).add
    ((hψ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const)

private lemma spatial_ibp_gaussWeierstrass {N : ℕ} {ψ u_cut : SpaceTime N → ℝ}
    (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ) (hu_cd : ContDiff ℝ (⊤ : ℕ∞) u_cut)
    (hu_cpt : HasCompactSupport u_cut) (z : SpaceTime N) (s : ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin N),
      gaussWeierstrassKernel (z - (y, s)) *
        ⟪gradient (fun y' ↦ u_cut (y', s)) y, gradient (fun y' ↦ ψ (y', s)) y⟫_ℝ =
    ∫ y : EuclideanSpace ℝ (Fin N),
      (⟪TauCeti.PDE.gradHeatKernelExt (z.2 - s) (z.1 - y),
          gradient (fun y' ↦ ψ (y', s)) y⟫_ℝ -
        gaussWeierstrassKernel (z - (y, s)) * Δ (fun y' ↦ ψ (y', s)) y) * u_cut (y, s) := by
  rcases le_or_gt (z.2 - s) 0 with hτ | hτ
  · have hK0 : ∀ y, gaussWeierstrassKernel (z - (y, s)) = 0 := fun y ↦
      gaussWeierstrassKernel_of_nonpos hτ
    have hgK0 : ∀ y, TauCeti.PDE.gradHeatKernelExt (z.2 - s) (z.1 - y) = 0 := fun y ↦
      TauCeti.PDE.gradHeatKernelExt_of_nonpos hτ _
    simp [hK0, hgK0]
  · obtain ⟨R, hR⟩ := hu_cpt.isCompact.isBounded.subset_closedBall (0 : SpaceTime N)
    let R' : ℝ := max R 1
    have hu_supp_y : ∀ y, y ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) R' → u_cut (y, s) = 0 := by
      intro y hy
      by_contra hne
      have hmb := hR (subset_tsupport u_cut (Function.mem_support.mpr hne))
      rw [mem_closedBall, Prod.dist_eq] at hmb
      have hy_le : dist y 0 ≤ R := (le_max_left _ _).trans hmb
      rw [mem_closedBall] at hy
      exact hy (hy_le.trans (le_max_left R 1))
    let u₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ψ (y, s)
    let Ky : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ TauCeti.heatKernel (z.2 - s) (z.1 - y)
    let u₂ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ u_cut (y, s)
    let v₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ Ky y * u₂ y
    have hu₁_cd : ContDiff ℝ 2 u₁ :=
      (hψ_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
    have hKy_cd : ContDiff ℝ 1 Ky :=
      (TauCeti.contDiff_heatKernel (k := 1) (z.2 - s)).comp (contDiff_const.sub contDiff_id)
    have hu₂_cd : ContDiff ℝ 1 u₂ :=
      (hu_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
    have hv₁_cd : ContDiff ℝ 1 v₁ := hKy_cd.mul hu₂_cd
    have hu₂_cpt : HasCompactSupport u₂ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R') fun y hy ↦ by
        by_contra hnot; exact hy (hu_supp_y y hnot)
    have hv₁_cpt : HasCompactSupport v₁ := hu₂_cpt.mul_left
    have hgradKy : ∀ y, ∇ Ky y = -TauCeti.PDE.gradHeatKernelExt (z.2 - s) (z.1 - y) := by
      intro y
      have hK_d : HasFDerivAt (TauCeti.heatKernel (z.2 - s) : EuclideanSpace ℝ (Fin N) → ℝ)
          ((toDual ℝ (EuclideanSpace ℝ (Fin N)))
            (TauCeti.PDE.gradHeatKernelExt (z.2 - s) (z.1 - y))) (z.1 - y) := by
        have hd := ((TauCeti.contDiff_heatKernel (k := 1) (z.2 - s)).differentiable one_ne_zero
          (z.1 - y)).hasFDerivAt
        have hg := TauCeti.PDE.gradient_heatKernel_eq hτ (z.1 - y)
        rw [_root_.gradient] at hg
        have heq : fderiv ℝ (TauCeti.heatKernel (z.2 - s) : EuclideanSpace ℝ (Fin N) → ℝ)
            (z.1 - y) =
            (toDual ℝ (EuclideanSpace ℝ (Fin N)))
              (TauCeti.PDE.gradHeatKernelExt (z.2 - s) (z.1 - y)) := by
          rw [← hg, (toDual ℝ (EuclideanSpace ℝ (Fin N))).apply_symm_apply]
        rwa [← heq]
      have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ z.1 - w)
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) y :=
        ((hasFDerivAt_const (𝕜 := ℝ) z.1 y).sub (hasFDerivAt_id (𝕜 := ℝ) y)).congr_fderiv
          (by simp)
      have hcomp : HasFDerivAt Ky
          (((toDual ℝ (EuclideanSpace ℝ (Fin N)))
            (TauCeti.PDE.gradHeatKernelExt (z.2 - s) (z.1 - y))).comp
            (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) y :=
        hK_d.comp y hsub
      have hfd : fderiv ℝ Ky y =
          (toDual ℝ (EuclideanSpace ℝ (Fin N)))
            (-TauCeti.PDE.gradHeatKernelExt (z.2 - s) (z.1 - y)) := by
        rw [hcomp.fderiv]; ext w; simp [map_neg]
      simp only [_root_.gradient, hfd]
      exact (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm_apply_apply _
    have hgradv₁ : ∀ y, ∇ v₁ y = Ky y • ∇ u₂ y + u₂ y • ∇ Ky y := by
      intro y
      have hKd := (hKy_cd.differentiable one_ne_zero y).hasFDerivAt
      have hud := (hu₂_cd.differentiable one_ne_zero y).hasFDerivAt
      have hmul : HasFDerivAt (fun w ↦ Ky w * u₂ w)
          (Ky y • fderiv ℝ u₂ y + u₂ y • fderiv ℝ Ky y) y := hKd.mul hud
      have hfd : fderiv ℝ v₁ y = Ky y • fderiv ℝ u₂ y + u₂ y • fderiv ℝ Ky y := hmul.fderiv
      simp only [_root_.gradient, hfd, map_add, map_smul, add_comm]
    have hibp := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
      hu₁_cd hv₁_cd hv₁_cpt
    have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
        Ky y * ⟪∇ u₂ y, ∇ u₁ y⟫_ℝ) volume := by
      have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦ Ky y * ⟪∇ u₂ y, ∇ u₁ y⟫_ℝ) :=
        hKy_cd.continuous.mul
          (((toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
              (hu₂_cd.continuous_fderiv one_ne_zero)).inner
            ((toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
              (hu₁_cd.continuous_fderiv (by simp))))
      refine hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R') fun y hy ↦ ?_)
      by_contra hnot
      have h0 : u₂ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := Filter.mem_of_superset
        (isClosed_closedBall.isOpen_compl.mem_nhds hnot) fun w hw ↦ hu_supp_y w hw
      have hg0 : ∇ u₂ y = 0 := by
        simp only [_root_.gradient, h0.fderiv_eq, fderiv_const_apply, map_zero]
      exact hy (by simp [hg0])
    have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
        u₂ y * ⟪∇ Ky y, ∇ u₁ y⟫_ℝ) volume := by
      have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦ u₂ y * ⟪∇ Ky y, ∇ u₁ y⟫_ℝ) :=
        hu₂_cd.continuous.mul
          (((toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
              (hKy_cd.continuous_fderiv one_ne_zero)).inner
            ((toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
              (hu₁_cd.continuous_fderiv (by simp))))
      exact hcont.integrable_of_hasCompactSupport hu₂_cpt.mul_right
    have hint3 : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ v₁ y * Δ u₁ y) volume :=
      (hv₁_cd.continuous.mul hu₁_cd.continuous_laplacian).integrable_of_hasCompactSupport
        hv₁_cpt.mul_right
    have hexp : ∫ y, ⟪∇ u₁ y, ∇ v₁ y⟫_ℝ =
        (∫ y, Ky y * ⟪∇ u₂ y, ∇ u₁ y⟫_ℝ) + ∫ y, u₂ y * ⟪∇ Ky y, ∇ u₁ y⟫_ℝ := by
      rw [← integral_add hint1 hint2]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [hgradv₁ y, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_comm (∇ u₁ y) (∇ u₂ y), real_inner_comm (∇ u₁ y) (∇ Ky y)]
    have hL_eq : ∫ y, gaussWeierstrassKernel (z - (y, s)) *
        ⟪gradient (fun y' ↦ u_cut (y', s)) y, gradient (fun y' ↦ ψ (y', s)) y⟫_ℝ =
        ∫ y, Ky y * ⟪∇ u₂ y, ∇ u₁ y⟫_ℝ := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only; rw [gaussWeierstrassKernel_of_pos (z := z - (y, s)) hτ]; rfl
    have hR_eq : ∫ y, (⟪TauCeti.PDE.gradHeatKernelExt (z.2 - s) (z.1 - y),
          gradient (fun y' ↦ ψ (y', s)) y⟫_ℝ -
        gaussWeierstrassKernel (z - (y, s)) * Δ (fun y' ↦ ψ (y', s)) y) * u_cut (y, s) =
        -(∫ y, u₂ y * ⟪∇ Ky y, ∇ u₁ y⟫_ℝ) - ∫ y, v₁ y * Δ u₁ y := by
      rw [← integral_neg, ← integral_sub (f := fun y ↦ -(u₂ y * ⟪∇ Ky y, ∇ u₁ y⟫_ℝ))
        hint2.neg hint3]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [v₁, Ky, u₁, u₂]
      rw [gaussWeierstrassKernel_of_pos (z := z - (y, s)) hτ, hgradKy y, inner_neg_left]
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    rw [hL_eq, hR_eq]
    linarith

private lemma kernel_eq_zero_of_eventuallyEq_const {N : ℕ} {ψ : SpaceTime N → ℝ}
    {ζ : SpaceTime N} {c : ℝ} (hψ : ψ =ᶠ[𝓝 ζ] fun _ ↦ c) :
    heatOp ψ ζ = 0 ∧ gradient (fun x ↦ ψ (x, ζ.2)) ζ.1 = 0 ∧
      Δ (fun x ↦ ψ (x, ζ.2)) ζ.1 = 0 := by
  have hx : (fun x ↦ ψ (x, ζ.2)) =ᶠ[𝓝 ζ.1] fun _ ↦ c :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually hψ
  refine ⟨by rw [heatOp_congr_nhds hψ, heatOp_const], ?_, ?_⟩
  · simp only [_root_.gradient, hx.fderiv_eq, fderiv_const_apply, map_zero]
  · rw [(laplacian_congr_nhds hx).self_of_nhds, laplacian_const, Pi.zero_apply]

/-- **Interior smooth representation formula on caloric disks** (`Theorem A1`): let $\Omega
\subseteq \mathbb{R}^{N+1}$ be open and let $D = D(z_0, r)$ ($r > 0$) be a caloric disk with
$\overline{2D} = \overline{D(z_0, 2r)} \subseteq \Omega$. Then there exists a kernel $K_D(z, \zeta)$
of class $C^\infty$ on an open set $U$ containing $\overline{D} \times \overline{2D}$ such that
$u(z) = \int_{2D} K_D(z, \zeta) u(\zeta)\, d\zeta$ for every $z \in D$ and every $u$ caloric in
$\Omega$. -/
theorem exists_smooth_caloricDisk_kernel {N : ℕ} {Ω : Set (SpaceTime N)}
    (hΩ : IsOpen Ω) (z₀ : SpaceTime N) {r : ℝ} (hr : 0 < r)
    (hsub : closure (caloricDisk z₀ (2 * r)) ⊆ Ω) :
    ∃ (K_D : SpaceTime N → SpaceTime N → ℝ) (U : Set (SpaceTime N × SpaceTime N)),
      IsOpen U ∧
      closure (caloricDisk z₀ r) ×ˢ closure (caloricDisk z₀ (2 * r)) ⊆ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry K_D) U ∧
      ∀ (u : SpaceTime N → ℝ), IsCaloricOn u Ω →
        ∀ z ∈ caloricDisk z₀ r, u z = ∫ ζ in caloricDisk z₀ (2 * r), K_D z ζ * u ζ := by
  classical
  let D := caloricDisk z₀ r
  let D₂ := caloricDisk z₀ (2 * r)
  obtain ⟨ψ, hψ_cd, -, hψ_one, hψ_cpt, hψ_supp⟩ :=
    (isCompact_closure_caloricDisk z₀ r).exists_contDiff_cutoff_eventuallyEq_one
      (isOpen_caloricDisk z₀ (2 * r)) (closure_caloricDisk_subset_caloricDisk_two z₀ hr)
  let W : Set (SpaceTime N) := interior {ζ : SpaceTime N | ψ ζ = 1}
  have hW_open : IsOpen W := isOpen_interior
  have hD_sub_W : closure D ⊆ W := fun ζ hζ ↦
    mem_interior_iff_mem_nhds.mpr (hψ_one ζ hζ)
  have hψ_nhds_one : ∀ ζ ∈ W, ψ =ᶠ[𝓝 ζ] fun _ ↦ (1 : ℝ) := fun _ hζ ↦
    mem_interior_iff_mem_nhds.mp hζ
  let K_D : SpaceTime N → SpaceTime N → ℝ := fun z ζ ↦
    -(gaussWeierstrassKernel (z - ζ) * heatOp ψ ζ) -
      2 * inner ℝ (TauCeti.PDE.gradHeatKernelExt (z.2 - ζ.2) (z.1 - ζ.1))
        (gradient (fun x ↦ ψ (x, ζ.2)) ζ.1) +
      2 * (gaussWeierstrassKernel (z - ζ) * Δ (fun x ↦ ψ (x, ζ.2)) ζ.1)
  let U : Set (SpaceTime N × SpaceTime N) :=
    (W ×ˢ W) ∪ {p : SpaceTime N × SpaceTime N | p.1 ≠ p.2}
  have hU_open : IsOpen U :=
    (hW_open.prod hW_open).union (isOpen_ne_fun continuous_fst continuous_snd)
  have hK_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry K_D) U := by
    rintro ⟨z, ζ⟩ (hpWW | hpne)
    · refine ContDiffAt.contDiffWithinAt ?_
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(hW_open.prod hW_open).mem_nhds hpWW] with ⟨z', ζ'⟩ ⟨_, hζ'⟩
      obtain ⟨hH0, hg0, hΔ0⟩ := kernel_eq_zero_of_eventuallyEq_const (hψ_nhds_one ζ' hζ')
      dsimp only [Function.uncurry, K_D]; rw [hH0, hg0, hΔ0]; simp
    · refine ContDiffAt.contDiffWithinAt ?_
      have hopen : IsOpen {p : SpaceTime N × SpaceTime N | p.1 ≠ p.2} :=
        isOpen_ne_fun continuous_fst continuous_snd
      have hG_cd : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun p : SpaceTime N × SpaceTime N ↦ gaussWeierstrassKernel (p.1 - p.2)) (z, ζ) :=
        (contDiffOn_gaussWeierstrassKernel.comp (contDiff_fst.sub contDiff_snd).contDiffOn
          fun _ hp ↦ sub_ne_zero.mpr hp).contDiffAt (hopen.mem_nhds hpne)
      have hgK_cd : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun p : SpaceTime N × SpaceTime N ↦
            TauCeti.PDE.gradHeatKernelExt (p.1.2 - p.2.2) (p.1.1 - p.2.1)) (z, ζ) :=
        (contDiffOn_gradHeatKernelExt_spaceTime.comp (contDiff_fst.sub contDiff_snd).contDiffOn
          fun _ hp ↦ sub_ne_zero.mpr hp).contDiffAt (hopen.mem_nhds hpne)
      have hHψ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : SpaceTime N × SpaceTime N ↦ heatOp ψ p.2) :=
        (contDiff_heatOp hψ_cd (by simp)).comp contDiff_snd
      have hgψ_cd : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : SpaceTime N × SpaceTime N ↦ gradient (fun x ↦ ψ (x, p.2.2)) p.2.1) :=
        (contDiff_spatialGradient hψ_cd).comp contDiff_snd
      have hΔψ_cd : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : SpaceTime N × SpaceTime N ↦ Δ (fun x ↦ ψ (x, p.2.2)) p.2.1) :=
        (contDiff_spatialLaplacian hψ_cd).comp contDiff_snd
      exact ((hG_cd.mul hHψ_cd.contDiffAt).neg.sub
        (contDiffAt_const.mul (hgK_cd.inner ℝ hgψ_cd.contDiffAt))).add
        (contDiffAt_const.mul (hG_cd.mul hΔψ_cd.contDiffAt))
  refine ⟨K_D, U, hU_open, ?_, hK_cd, ?_⟩
  · rintro ⟨z, ζ⟩ ⟨hz, _⟩
    by_cases hζW : ζ ∈ W
    · exact Or.inl ⟨hD_sub_W hz, hζW⟩
    · refine Or.inr fun heq ↦ hζW ?_
      dsimp only at heq
      exact heq ▸ hD_sub_W hz
  · intro u hu z hzD
    obtain ⟨χ, hχ_cd, -, hχ_one, hχ_cpt, hχ_supp⟩ :=
      hψ_cpt.isCompact.exists_contDiff_cutoff_eventuallyEq_one
        (isOpen_caloricDisk z₀ (2 * r)) hψ_supp
    have hD₂_sub_Ω : D₂ ⊆ Ω := subset_closure.trans hsub
    let u_cut : SpaceTime N → ℝ := fun ζ ↦ if ζ ∈ Ω then χ ζ * u ζ else 0
    have hu_cut_cd : ContDiff ℝ (⊤ : ℕ∞) u_cut := by
      rw [contDiff_iff_contDiffAt]
      intro ζ
      by_cases hζΩ : ζ ∈ Ω
      · refine ((hχ_cd.contDiffAt).mul
            (hu.contDiffOn.contDiffAt (hΩ.mem_nhds hζΩ))).congr_of_eventuallyEq ?_
        filter_upwards [hΩ.mem_nhds hζΩ] with w hw; simp [u_cut, hw]
      · have hnot : ζ ∉ tsupport χ := fun hm ↦ hζΩ (hD₂_sub_Ω (hχ_supp hm))
        refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with w hw; simp [u_cut, hw]
    have hu_cut_cpt : HasCompactSupport u_cut :=
      hχ_cpt.mono' fun ζ hζ ↦ by_contra fun hnot ↦ by
        have hχ0 : χ ζ = 0 := image_eq_zero_of_notMem_tsupport hnot
        simp [u_cut, hχ0] at hζ
    let v : SpaceTime N → ℝ := fun ζ ↦ ψ ζ * u_cut ζ
    have hv_cd : ContDiff ℝ (⊤ : ℕ∞) v := hψ_cd.mul hu_cut_cd
    have hv_cpt : HasCompactSupport v := hψ_cpt.mul_right
    have hvz : v z = u z := by
      have hz_cl : z ∈ closure D := subset_closure hzD
      have hψz : ψ z = 1 := (hψ_one z hz_cl).self_of_nhds
      have hχz : χ z = 1 := (hχ_one z (subset_tsupport ψ (by simp [hψz]))).self_of_nhds
      have hzΩ : z ∈ Ω := hD₂_sub_Ω (closure_caloricDisk_subset_caloricDisk_two z₀ hr hz_cl)
      simp [v, u_cut, hψz, hχz, hzΩ]
    rw [← hvz, eq_neg_integral_gaussWeierstrassKernel_mul_heatOp hv_cd hv_cpt z, ← integral_neg]
    have hK_cont : Continuous (fun ζ : SpaceTime N ↦ K_D z ζ * u_cut ζ) := by
      refine continuous_iff_continuousAt.mpr fun ζ ↦ ?_
      by_cases hζW : ζ ∈ W
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hW_open.mem_nhds hζW] with ζ' hζ'
        obtain ⟨hH0, hg0, hΔ0⟩ := kernel_eq_zero_of_eventuallyEq_const (hψ_nhds_one ζ' hζ')
        dsimp only [K_D]; rw [hH0, hg0, hΔ0]; simp
      · have hne : z ≠ ζ := fun heq ↦ hζW (heq ▸ hD_sub_W (subset_closure hzD))
        have hK_at : ContinuousAt (fun ζ' : SpaceTime N ↦ K_D z ζ') ζ := by
          have hcomp : ContinuousAt (fun ζ' : SpaceTime N ↦ Function.uncurry K_D (z, ζ')) ζ :=
            (hK_cd.continuousOn.continuousAt (hU_open.mem_nhds (Or.inr hne))).comp
              (continuous_const.prodMk continuous_id).continuousAt
          simpa only [Function.uncurry_apply_pair] using hcomp
        exact hK_at.mul hu_cut_cd.continuous.continuousAt
    have h_int2 : Integrable (fun ζ : SpaceTime N ↦ K_D z ζ * u_cut ζ) volume :=
      hK_cont.integrable_of_hasCompactSupport hu_cut_cpt.mul_left
    have hHv_cpt : HasCompactSupport (heatOp v) :=
      hv_cpt.mono' fun ζ hζ ↦ by_contra fun hn ↦ hζ (heatOp_eq_zero_of_notMem_tsupport hn)
    have hHv_cont : Continuous (heatOp v) := continuous_heatOp_of_contDiff (hv_cd.of_le (by simp))
    obtain ⟨R, hR⟩ := (hHv_cpt.isCompact.union hχ_cpt.isCompact).isBounded.subset_closedBall
      (0 : SpaceTime N)
    let R' : ℝ := max R 1
    have h_int1 : Integrable (fun ζ : SpaceTime N ↦ -(gaussWeierstrassKernel (z - ζ) * heatOp v ζ))
        volume := by
      refine Integrable.neg ?_
      have hcomp : IntegrableOn (fun ζ : SpaceTime N ↦ gaussWeierstrassKernel (z - ζ))
          (closedBall 0 R') volume := by
        have hsub_box : closedBall (0 : SpaceTime N) R' ⊆
            (fun w ↦ z - w) ⁻¹' (univ ×ˢ Ioo (z.2 - R' - 1) (z.2 + R' + 1)) := by
          intro w hw
          rw [mem_closedBall, Prod.dist_eq] at hw
          have hw2 : dist w.2 0 ≤ R' := (le_max_right _ _).trans hw
          rw [Real.dist_eq, sub_zero, abs_le] at hw2
          refine ⟨mem_univ _, ?_, ?_⟩ <;> · simp only [Prod.snd_sub]; linarith
        have : Measure.IsAddHaarMeasure (volume : Measure (SpaceTime N)) := by
          rw [Measure.volume_eq_prod (EuclideanSpace ℝ (Fin N)) ℝ]; infer_instance
        have hmp : MeasurePreserving (fun w : SpaceTime N ↦ z - w) volume volume :=
          Measure.measurePreserving_sub_left volume z
        exact ((hmp.integrableOn_comp_preimage (Homeomorph.subLeft z).measurableEmbedding).mpr
          integrableOn_gaussWeierstrassKernel_univ_prod_Ioo).mono_set hsub_box
      refine (integrableOn_iff_integrable_of_support_subset fun ζ hζ ↦ ?_).mp
        (hcomp.mul_continuousOn hHv_cont.continuousOn (isCompact_closedBall 0 R'))
      have hm : ζ ∈ tsupport (heatOp v) := subset_tsupport (heatOp v)
        (Function.mem_support.mpr fun h0 ↦ Function.mem_support.mp hζ (by simp [h0]))
      have hmb := hR (Or.inl hm)
      rw [mem_closedBall, dist_zero_right] at hmb ⊢
      exact hmb.trans (le_max_left _ _)
    have h_global_eq :
        (∫ ζ : SpaceTime N, -(gaussWeierstrassKernel (z - ζ) * heatOp v ζ)) =
        ∫ ζ : SpaceTime N, K_D z ζ * u_cut ζ := by
      rw [Measure.volume_eq_prod (EuclideanSpace ℝ (Fin N)) ℝ, integral_prod_symm _ h_int1,
        integral_prod_symm _ h_int2]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      have h_slice_leib : ∀ y : EuclideanSpace ℝ (Fin N),
          -(gaussWeierstrassKernel (z - (y, s)) * heatOp v (y, s)) =
          -(gaussWeierstrassKernel (z - (y, s)) * heatOp ψ (y, s)) * u_cut (y, s) -
            2 * (gaussWeierstrassKernel (z - (y, s)) *
              ⟪gradient (fun y' ↦ u_cut (y', s)) y, gradient (fun y' ↦ ψ (y', s)) y⟫_ℝ) := by
        intro y
        by_cases hyΩ : (y, s) ∈ Ω
        · have huc_nhds : u_cut =ᶠ[𝓝 (y, s)] fun w ↦ χ w * u w := by
            filter_upwards [hΩ.mem_nhds hyΩ] with w hw; simp [u_cut, hw]
          by_cases hχ1 : (y, s) ∈ tsupport ψ
          · have hu_eq : u_cut =ᶠ[𝓝 (y, s)] u := by
              filter_upwards [huc_nhds, hχ_one (y, s) hχ1] with w hw1 hw2; simp [hw1, hw2]
            have hnhds : v =ᶠ[𝓝 (y, s)] fun w ↦ ψ w * u w := by
              filter_upwards [hu_eq] with w hw; simp [v, hw]
            have hux_eq : (fun y' ↦ u_cut (y', s)) =ᶠ[𝓝 y] fun y' ↦ u (y', s) :=
              (continuous_id.prodMk continuous_const).continuousAt.eventually hu_eq
            have hgrad_eq : gradient (fun y' ↦ u_cut (y', s)) y =
                gradient (fun y' ↦ u (y', s)) y := by
              simp only [_root_.gradient, hux_eq.fderiv_eq]
            rw [heatOp_congr_nhds hnhds,
              heatOp_mul (hψ_cd.contDiffAt.of_le (by simp))
                (hu.contDiffOn_two.contDiffAt (hΩ.mem_nhds hyΩ)),
              hu.heatOp_eq_zero hyΩ, mul_zero, zero_add,
              real_inner_comm (gradient (fun x ↦ ψ (x, s)) y),
              hu_eq.self_of_nhds, hgrad_eq]
            ring
          · have hψ0 : ψ =ᶠ[𝓝 (y, s)] fun _ ↦ (0 : ℝ) :=
              notMem_tsupport_iff_eventuallyEq.mp hχ1
            have hv0 : v =ᶠ[𝓝 (y, s)] fun _ ↦ (0 : ℝ) := by
              filter_upwards [hψ0] with w hw; simp [v, hw]
            have hHψ0 : heatOp ψ (y, s) = 0 := by rw [heatOp_congr_nhds hψ0, heatOp_const]
            have hHv0 : heatOp v (y, s) = 0 := by rw [heatOp_congr_nhds hv0, heatOp_const]
            have hψx0 : (fun y' ↦ ψ (y', s)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
              (continuous_id.prodMk continuous_const).continuousAt.eventually hψ0
            have hgψ0 : gradient (fun y' ↦ ψ (y', s)) y = 0 := by
              simp only [_root_.gradient, hψx0.fderiv_eq, fderiv_const_apply, map_zero]
            simp [hHv0, hHψ0, hgψ0]
        · have hnot : (y, s) ∉ tsupport χ := fun hm ↦ hyΩ (hD₂_sub_Ω (hχ_supp hm))
          have huc0 : u_cut =ᶠ[𝓝 (y, s)] fun _ ↦ (0 : ℝ) := by
            filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with w hw; simp [u_cut, hw]
          have hv0 : v =ᶠ[𝓝 (y, s)] fun _ ↦ (0 : ℝ) := by
            filter_upwards [huc0] with w hw; simp [v, hw]
          have hHv0 : heatOp v (y, s) = 0 := by rw [heatOp_congr_nhds hv0, heatOp_const]
          have hucx0 : (fun y' ↦ u_cut (y', s)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
            (continuous_id.prodMk continuous_const).continuousAt.eventually huc0
          have hguc0 : gradient (fun y' ↦ u_cut (y', s)) y = 0 := by
            simp only [_root_.gradient, hucx0.fderiv_eq, fderiv_const_apply, map_zero]
          simp [u_cut, hyΩ, hHv0, hguc0]
      have huc_supp_y : ∀ y, y ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) R' →
          u_cut (y, s) = 0 := by
        intro y hy
        by_contra hne
        have hχne : χ (y, s) ≠ 0 := fun h0 ↦ by simp [u_cut, h0] at hne
        have hmb := hR (Or.inr (subset_tsupport χ (Function.mem_support.mpr hχne)))
        rw [mem_closedBall, Prod.dist_eq] at hmb
        have hy_le : dist y 0 ≤ R := (le_max_left _ _).trans hmb
        rw [mem_closedBall] at hy
        exact hy (hy_le.trans (le_max_left R 1))
      have huc_cpt_s : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin N) ↦ u_cut (y, s)) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R') fun y hy ↦ by
          by_contra hnot; exact hy (huc_supp_y y hnot)
      have hint_s1 : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
          -(gaussWeierstrassKernel (z - (y, s)) * heatOp ψ (y, s)) * u_cut (y, s)) volume := by
        have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦
            -(gaussWeierstrassKernel (z - (y, s)) * heatOp ψ (y, s)) * u_cut (y, s)) := by
          refine continuous_iff_continuousAt.mpr fun y ↦ ?_
          by_cases hyW : (y, s) ∈ W
          · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
            have hopen_y : IsOpen {y' : EuclideanSpace ℝ (Fin N) | (y', s) ∈ W} :=
              hW_open.preimage (continuous_id.prodMk continuous_const)
            filter_upwards [hopen_y.mem_nhds hyW] with y' hy'
            have hH0 : heatOp ψ (y', s) = 0 := by
              rw [heatOp_congr_nhds (hψ_nhds_one (y', s) hy'), heatOp_const]
            simp [hH0]
          · have hne : z ≠ (y, s) := fun heq ↦ hyW (heq ▸ hD_sub_W (subset_closure hzD))
            have hG_on : ContinuousOn
                (fun y' : EuclideanSpace ℝ (Fin N) ↦ gaussWeierstrassKernel (z - (y', s)))
                {y' | z ≠ (y', s)} :=
              contDiffOn_gaussWeierstrassKernel.continuousOn.comp
                (continuous_const.sub (continuous_id.prodMk continuous_const)).continuousOn
                fun _ hy' ↦ sub_ne_zero.mpr hy'
            have hG_at : ContinuousAt
                (fun y' : EuclideanSpace ℝ (Fin N) ↦ gaussWeierstrassKernel (z - (y', s))) y :=
              hG_on.continuousAt
                ((isOpen_ne_fun (continuous_const (y := z))
                  (continuous_id.prodMk continuous_const)).mem_nhds hne)
            have hH_at : ContinuousAt
                (fun y' : EuclideanSpace ℝ (Fin N) ↦ heatOp ψ (y', s)) y :=
              ((contDiff_heatOp (m := (⊤ : ℕ∞)) hψ_cd (by simp)).continuous.comp
                (continuous_id.prodMk continuous_const)).continuousAt
            have huc_at : ContinuousAt (fun y' : EuclideanSpace ℝ (Fin N) ↦ u_cut (y', s)) y :=
              (hu_cut_cd.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
            exact (hG_at.mul hH_at).neg.mul huc_at
        exact hcont.integrable_of_hasCompactSupport huc_cpt_s.mul_left
      have hint_s2 : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
          gaussWeierstrassKernel (z - (y, s)) *
            ⟪gradient (fun y' ↦ u_cut (y', s)) y, gradient (fun y' ↦ ψ (y', s)) y⟫_ℝ) volume := by
        rcases le_or_gt (z.2 - s) 0 with hτ | hτ
        · have h0 : (fun y : EuclideanSpace ℝ (Fin N) ↦
              gaussWeierstrassKernel (z - (y, s)) *
                ⟪gradient (fun y' ↦ u_cut (y', s)) y, gradient (fun y' ↦ ψ (y', s)) y⟫_ℝ) = 0 :=
            funext fun y ↦ by simp [gaussWeierstrassKernel_of_nonpos (z := z - (y, s)) hτ]
          rw [h0]; exact integrable_zero _ _ _
        · have heq : (fun y : EuclideanSpace ℝ (Fin N) ↦
              gaussWeierstrassKernel (z - (y, s)) *
                ⟪gradient (fun y' ↦ u_cut (y', s)) y, gradient (fun y' ↦ ψ (y', s)) y⟫_ℝ) =
              fun y ↦ TauCeti.heatKernel (z.2 - s) (z.1 - y) *
                ⟪gradient (fun y' ↦ u_cut (y', s)) y, gradient (fun y' ↦ ψ (y', s)) y⟫_ℝ :=
            funext fun y ↦ by rw [gaussWeierstrassKernel_of_pos (z := z - (y, s)) hτ]; rfl
          rw [heq]
          have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦
              TauCeti.heatKernel (z.2 - s) (z.1 - y) *
                ⟪gradient (fun y' ↦ u_cut (y', s)) y, gradient (fun y' ↦ ψ (y', s)) y⟫_ℝ) :=
            ((TauCeti.contDiff_heatKernel (k := 0) (z.2 - s)).continuous.comp
              (continuous_const.sub continuous_id)).mul
              (((contDiff_spatialGradient hu_cut_cd).continuous.comp
                  (continuous_id.prodMk continuous_const)).inner
                ((contDiff_spatialGradient hψ_cd).continuous.comp
                  (continuous_id.prodMk continuous_const)))
          refine hcont.integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R')
              fun y hy ↦ ?_)
          by_contra hnot
          have h0 : (fun y' ↦ u_cut (y', s)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := Filter.mem_of_superset
            (isClosed_closedBall.isOpen_compl.mem_nhds hnot) fun w hw ↦ huc_supp_y w hw
          have hg0 : gradient (fun y' ↦ u_cut (y', s)) y = 0 := by
            simp only [_root_.gradient, h0.fderiv_eq, fderiv_const_apply, map_zero]
          exact hy (by simp [hg0])
      have hint_s3 : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
          (⟪TauCeti.PDE.gradHeatKernelExt (z.2 - s) (z.1 - y),
              gradient (fun y' ↦ ψ (y', s)) y⟫_ℝ -
            gaussWeierstrassKernel (z - (y, s)) * Δ (fun y' ↦ ψ (y', s)) y) * u_cut (y, s))
          volume := by
        rcases le_or_gt (z.2 - s) 0 with hτ | hτ
        · have h0 : (fun y : EuclideanSpace ℝ (Fin N) ↦
              (⟪TauCeti.PDE.gradHeatKernelExt (z.2 - s) (z.1 - y),
                  gradient (fun y' ↦ ψ (y', s)) y⟫_ℝ -
                gaussWeierstrassKernel (z - (y, s)) * Δ (fun y' ↦ ψ (y', s)) y) * u_cut (y, s)) =
              0 :=
            funext fun y ↦ by
              simp [TauCeti.PDE.gradHeatKernelExt_of_nonpos hτ,
                gaussWeierstrassKernel_of_nonpos (z := z - (y, s)) hτ]
          rw [h0]; exact integrable_zero _ _ _
        · have heq : (fun y : EuclideanSpace ℝ (Fin N) ↦
              (⟪TauCeti.PDE.gradHeatKernelExt (z.2 - s) (z.1 - y),
                  gradient (fun y' ↦ ψ (y', s)) y⟫_ℝ -
                gaussWeierstrassKernel (z - (y, s)) * Δ (fun y' ↦ ψ (y', s)) y) * u_cut (y, s)) =
              fun y ↦ (⟪TauCeti.PDE.gradHeatKernelExt (z.2 - s) (z.1 - y),
                  gradient (fun y' ↦ ψ (y', s)) y⟫_ℝ -
                TauCeti.heatKernel (z.2 - s) (z.1 - y) * Δ (fun y' ↦ ψ (y', s)) y) * u_cut (y, s) :=
            funext fun y ↦ by rw [gaussWeierstrassKernel_of_pos (z := z - (y, s)) hτ]; rfl
          rw [heq]
          have hgK_cont : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦
              TauCeti.PDE.gradHeatKernelExt (z.2 - s) (z.1 - y)) :=
            continuous_iff_continuousAt.mpr fun y ↦
              (TauCeti.PDE.contDiffOn_gradHeatKernelExt_of_fst_pos.continuousOn.continuousAt
                ((isOpen_lt continuous_const continuous_fst).mem_nhds hτ)).comp
                (continuous_const.prodMk (continuous_const.sub continuous_id)).continuousAt
          have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦
              (⟪TauCeti.PDE.gradHeatKernelExt (z.2 - s) (z.1 - y),
                  gradient (fun y' ↦ ψ (y', s)) y⟫_ℝ -
                TauCeti.heatKernel (z.2 - s) (z.1 - y) *
                  Δ (fun y' ↦ ψ (y', s)) y) * u_cut (y, s)) :=
            ((hgK_cont.inner ((contDiff_spatialGradient hψ_cd).continuous.comp
                (continuous_id.prodMk continuous_const))).sub
              (((TauCeti.contDiff_heatKernel (k := 0) (z.2 - s)).continuous.comp
                (continuous_const.sub continuous_id)).mul
                ((contDiff_spatialLaplacian hψ_cd).continuous.comp
                  (continuous_id.prodMk continuous_const)))).mul
              (hu_cut_cd.continuous.comp (continuous_id.prodMk continuous_const))
          exact hcont.integrable_of_hasCompactSupport huc_cpt_s.mul_left
      calc ∫ y : EuclideanSpace ℝ (Fin N), -(gaussWeierstrassKernel (z - (y, s)) * heatOp v (y, s))
          = (∫ y : EuclideanSpace ℝ (Fin N),
              -(gaussWeierstrassKernel (z - (y, s)) * heatOp ψ (y, s)) * u_cut (y, s)) -
            2 * ∫ y : EuclideanSpace ℝ (Fin N),
              gaussWeierstrassKernel (z - (y, s)) *
                ⟪gradient (fun y' ↦ u_cut (y', s)) y, gradient (fun y' ↦ ψ (y', s)) y⟫_ℝ := by
              rw [show (fun y : EuclideanSpace ℝ (Fin N) ↦
                  -(gaussWeierstrassKernel (z - (y, s)) * heatOp v (y, s))) =
                fun y ↦ -(gaussWeierstrassKernel (z - (y, s)) * heatOp ψ (y, s)) * u_cut (y, s) -
                  2 * (gaussWeierstrassKernel (z - (y, s)) *
                    ⟪gradient (fun y' ↦ u_cut (y', s)) y, gradient (fun y' ↦ ψ (y', s)) y⟫_ℝ) from
                funext h_slice_leib,
                integral_sub hint_s1 (hint_s2.const_mul 2), integral_const_mul]
        _ = (∫ y : EuclideanSpace ℝ (Fin N),
              -(gaussWeierstrassKernel (z - (y, s)) * heatOp ψ (y, s)) * u_cut (y, s)) -
            2 * ∫ y : EuclideanSpace ℝ (Fin N),
              (⟪TauCeti.PDE.gradHeatKernelExt (z.2 - s) (z.1 - y),
                  gradient (fun y' ↦ ψ (y', s)) y⟫_ℝ -
                gaussWeierstrassKernel (z - (y, s)) * Δ (fun y' ↦ ψ (y', s)) y) * u_cut (y, s) := by
              rw [spatial_ibp_gaussWeierstrass hψ_cd hu_cut_cd hu_cut_cpt z s]
        _ = ∫ y : EuclideanSpace ℝ (Fin N), K_D z (y, s) * u_cut (y, s) := by
              rw [← integral_const_mul, ← integral_sub hint_s1 (hint_s3.const_mul 2)]
              refine integral_congr_ae (.of_forall fun y ↦ ?_)
              dsimp only [K_D]; ring
    rw [h_global_eq]
    have hsplit_K : ∫ ζ : SpaceTime N, K_D z ζ * u_cut ζ =
        ∫ ζ in D₂, K_D z ζ * u_cut ζ := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ ↦ ?_
      have hχ0 : χ ζ = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hζ (hχ_supp hm)
      simp [u_cut, hχ0]
    rw [hsplit_K]
    refine setIntegral_congr_fun (isOpen_caloricDisk z₀ (2 * r)).measurableSet fun ζ hζ ↦ ?_
    have hζΩ : ζ ∈ Ω := hD₂_sub_Ω hζ
    by_cases hψζ : ζ ∈ tsupport ψ
    · have hχζ : χ ζ = 1 := (hχ_one ζ hψζ).self_of_nhds
      simp [u_cut, hζΩ, hχζ]
    · obtain ⟨hH0, hg0, hΔ0⟩ :=
        kernel_eq_zero_of_eventuallyEq_const (notMem_tsupport_iff_eventuallyEq.mp hψζ)
      dsimp only [K_D]; rw [hH0, hg0, hΔ0]; simp

end Papers.arxiv_2106_10475

end
