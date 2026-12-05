module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mokhtar Kirane, Ahmad Z. Fino, Sebti
   Kerbal, "Nonexistence of global positive solutions for p-Laplacian equations with non-linear
   memory", arXiv:2110.00729, https://arxiv.org/abs/2110.00729. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00729.Preliminaries
public import Papers.arxiv_2110_00729.WeakIntegrability

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Space-Time Slice Calculus and Nonlinear Multipliers

This module formalizes the nonlinear multiplier construction and temporal slice regularity
used in Section 3 of Kirane–Fino–Kerbal (`arXiv:2110.00729v1`):

1. Admissibility and spatial weak gradient of the shifted nonlinear multiplier
   $\varphi_\varepsilon(t, x) = (u(t, x) + \varepsilon)^\alpha \varphi(t, x)$ for $\varepsilon > 0$
   and $\alpha < 0$.
2. Temporal slice regularity of $W^{1,2}((0, T), L^2_{\mathrm{loc}}(\mathbb{R}^d))$ functions: for
   almost every spatial point $x \in \Omega(B)$, $t \mapsto u(t, x)$ belongs to $W^{1,2}(0, T)$
   with weak derivative $t \mapsto \partial_t u(t, x)$.

## Main declarations

* Nonlinear spatial test functions (`Papers.«arxiv-2110.00729»`):
  `shiftedPowerTest`, `shiftedPowerGrad`, `isAdmissibleTestFun_of_contDiff_tsupport`,
  `halfSpaceWeakGrad_eq_gradient_of_contDiff_tsupport`,
  `isAdmissibleTestFun_shiftedPowerTest`, `halfSpaceWeakGrad_shiftedPowerTest_ae_eq`,
  `halfSpaceWeakGrad_shiftedPowerTest_fderiv_ae_eq`.
* Temporal slice regularity:
  `ae_hasWeakLineDerivOn_slice_of_memW12TimeL2Loc`.

## Source correspondence

* `main.tex` (`arXiv:2110.00729v1`): Section 3,
  `\label{testfunction}`, `\label{Eq1}`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2110_00729

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient NNReal Topology

/-! ### 1. Nonlinear Spatial Test Functions `(u + ε)^α * φ` -/

section NonlinearMultiplier

/-- Shifted nonlinear multiplier $(u(t, x) + \varepsilon)^\alpha \varphi(t, x)$. -/
def shiftedPowerTest {d : ℕ} (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (ε α : ℝ)
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  (u z + ε) ^ α * φ z

/-- Definitional unfolding of `shiftedPowerTest`. -/
lemma shiftedPowerTest_def {d : ℕ} (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (ε α : ℝ)
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    shiftedPowerTest u ε α φ z = (u z + ε) ^ α * φ z := rfl

/-- Spatial weak gradient candidate for `shiftedPowerTest u ε α φ` on the slab `(0, T) × ℝ^d`. -/
def shiftedPowerGrad {d : ℕ} (T : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (ε α : ℝ)
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (α * (u z + ε) ^ (α - 1) * φ z) • slabWeakGrad T u z +
    (u z + ε) ^ α • ∇ (fun y ↦ φ (z.1, y)) z.2

/-- Definitional unfolding of `shiftedPowerGrad`. -/
lemma shiftedPowerGrad_def {d : ℕ} (T : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (ε α : ℝ)
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    shiftedPowerGrad T u ε α φ z =
      (α * (u z + ε) ^ (α - 1) * φ z) • slabWeakGrad T u z +
        (u z + ε) ^ α • ∇ (fun y ↦ φ (z.1, y)) z.2 := rfl

private lemma eq_zero_of_notMem_Icc_closedBall {d : ℕ} {T B : ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : tsupport φ ⊆ Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B))
    {z : ℝ × EuclideanSpace ℝ (Fin d)}
    (hz : z ∉ Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B)) :
    φ z = 0 ∧ ∇ (fun y ↦ φ (z.1, y)) z.2 = 0 := by
  have hz_not : z ∉ tsupport φ := fun h ↦ hz (hsupp h)
  have h1 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz_not
  have hev : (fun y ↦ φ (z.1, y)) =ᶠ[𝓝 z.2] 0 := by
    have hnhds : (tsupport φ)ᶜ ∈ 𝓝 z := (isClosed_tsupport φ).isOpen_compl.mem_nhds hz_not
    have hcont : ContinuousAt (fun y ↦ (z.1, y)) z.2 :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hcont hnhds] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have h2 : ∇ (fun y ↦ φ (z.1, y)) z.2 = 0 := by
    rw [gradient, hev.fderiv_eq]
    simp
  exact ⟨h1, h2⟩

private lemma hasCompactSlabSupport_of_tsupport_Icc_closedBall {d : ℕ} {T B : ℝ} (hB : 0 < B)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : tsupport φ ⊆ Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B)) :
    HasCompactSlabSupport d T φ := by
  rw [hasCompactSlabSupport_iff_exists_radius]
  refine ⟨2 * B, by positivity, fun t _ x hx ↦ ?_⟩
  have hmem := hsupp (subset_tsupport φ hx)
  exact ⟨hmem.1.2, by simpa [Metric.mem_closedBall, dist_zero_right] using hmem.2⟩

private lemma continuous_spatialGradient_of_contDiff {d : ℕ}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∇ (fun y ↦ φ (z.1, y)) z.2) := by
  let ι₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))
  let ι₂ : (ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip ι₁
  have hfd : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ ι₂ (fderiv ℝ φ z)) :=
    ι₂.continuous.comp (hφ.continuous_fderiv (by simp))
  have heq : (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∇ (fun y ↦ φ (z.1, y)) z.2) =
      fun z ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (ι₂ (fderiv ℝ φ z)) := by
    funext z
    rw [gradient]
    congr 1
    have hcomp : (fun y ↦ φ (z.1, y)) = φ ∘ fun y ↦ (z.1, y) := rfl
    have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (z.1, y)) ι₁ z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
    rw [hcomp, fderiv_comp z.2 ((hφ.differentiable (by simp)) (z.1, z.2)) hinner.differentiableAt,
      hinner.fderiv]
    rfl
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp hfd

/-- Any smooth space-time function supported in `[0, T] × closedBall 0 (2 * B)` is an admissible
test function on `(0, T)`. -/
theorem isAdmissibleTestFun_of_contDiff_tsupport {d : ℕ} {p T B : ℝ} (hp : 1 ≤ p)
    (hB : 0 < B) {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ ∞ φ)
    (hsupp : tsupport φ ⊆ Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B)) :
    IsAdmissibleTestFun d (ENNReal.ofReal p) T φ := by
  have hK_cpt : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
      (2 * B)) := isCompact_Icc.prod (isCompact_closedBall 0 (2 * B))
  have hcs : HasCompactSupport φ := hK_cpt.of_isClosed_subset (isClosed_tsupport φ) hsupp
  let g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ ∇ (fun y ↦ φ (z.1, y)) z.2
  have hg_cont : Continuous g := continuous_spatialGradient_of_contDiff hφ
  have hg_cs : HasCompactSupport g := by
    refine hK_cpt.of_isClosed_subset (isClosed_tsupport g) (closure_minimal ?_ hK_cpt.isClosed)
    intro z hz
    by_contra hnot
    exact hz (eq_zero_of_notMem_Icc_closedBall hsupp hnot).2
  have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  refine ⟨(hφ.continuous.memLp_of_hasCompactSupport hcs (p := 2) (μ := volume)).mono_measure
      Measure.restrict_le_self,
    (hφ.continuous.memLp_of_hasCompactSupport hcs (p := ENNReal.ofReal p)
      (μ := volume)).mono_measure Measure.restrict_le_self,
    ⟨g, Eventually.of_forall fun t ↦ ?_,
      (hg_cont.memLp_of_hasCompactSupport hg_cs (p := ENNReal.ofReal p)
        (μ := volume)).mono_measure Measure.restrict_le_self⟩,
    hasCompactSlabSupport_of_tsupport_Icc_closedBall hB hsupp⟩
  have hslice : ContDiff ℝ 1 (fun y ↦ φ (t, y)) :=
    (hφ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  exact TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hslice.contDiffOn

/-- For a smooth compactly supported test function `φ`, `halfSpaceWeakGrad φ` agrees a.e. on
`(0, ∞) × ℝ^d` with the classical spatial gradient `∇ (fun y ↦ φ (z.1, y)) z.2`. -/
theorem halfSpaceWeakGrad_eq_gradient_of_contDiff_tsupport {d : ℕ} {p T B : ℝ} (hp : 1 ≤ p)
    (hB : 0 < B) {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ ∞ φ)
    (hsupp : tsupport φ ⊆ Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B)) :
    halfSpaceWeakGrad φ =ᵐ[volume.restrict (Set.Ioi 0 ×ˢ Set.univ)]
      fun z ↦ ∇ (fun y ↦ φ (z.1, y)) z.2 := by
  have hadm := isAdmissibleTestFun_of_contDiff_tsupport hp hB hφ hsupp
  refine hadm.hasHalfSpaceWeakGrad.ae_eq (Eventually.of_forall fun t ↦ ?_)
    hadm.halfSpaceWeakGrad_aestronglyMeasurable
    (continuous_spatialGradient_of_contDiff hφ).aestronglyMeasurable
  have hslice : ContDiff ℝ 1 (fun y ↦ φ (t, y)) :=
    (hφ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  exact TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hslice.contDiffOn

private lemma hasHalfSpaceWeakGrad_shiftedPowerTest {d : ℕ} {p T B ε α : ℝ} (hp : 1 < p)
    (_hB : 0 < B) (hε : 0 < ε) (hα : α < 0)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLpTimeW1pLoc d (ENNReal.ofReal p) T u)
    (hu_nonneg : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : tsupport φ ⊆ Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B)) :
    HasHalfSpaceWeakGrad (shiftedPowerTest u ε α φ) (shiftedPowerGrad T u ε α φ) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 (2 * B + 1), Metric.isOpen_ball⟩
  let V : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨{y | 2 * B < ‖y‖}, isOpen_lt continuous_const continuous_norm⟩
  have hcover : Ω ⊔ V = ⊤ := by
    ext y
    simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true, Ω, V,
      Opens.coe_mk, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq]
    by_cases hy : ‖y‖ < 2 * B + 1
    · exact Or.inl hy
    · exact Or.inr (by linarith)
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (2 * B + 1)
  have hK : IsCompact K := isCompact_closedBall 0 (2 * B + 1)
  have hΩK : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ K := Metric.ball_subset_closedBall
  have hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    lt_of_le_of_lt (measure_mono hΩK) hK.measure_lt_top
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.2 hΩ_fin.ne
  have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  have hp_ne : ENNReal.ofReal p ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hu_Lp := hu.1 K hK
  have hg_Lp := hu.slabWeakGrad_memLp hK
  have hslice_u : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      MemLp (fun y ↦ u (t, y)) (ENNReal.ofReal p) (volume.restrict K) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hu_Lp
    exact hu_Lp.ae_memLp_prod_right
  have hslice_g : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      MemLp (fun y ↦ slabWeakGrad T u (t, y)) (ENNReal.ofReal p) (volume.restrict K) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hg_Lp
    exact hg_Lp.ae_memLp_prod_right
  have hslice_nn : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      ∀ᵐ y ∂volume, 0 ≤ u (t, y) := by
    have h := hu_nonneg
    rw [spaceTimeSlab_def, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
    simpa [Measure.restrict_univ] using Measure.ae_ae_of_ae_prod h
  have hIoo : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      TauCeti.HasWeakFDerivOn volume ⊤ (fun y ↦ shiftedPowerTest u ε α φ (t, y))
        (fun y ↦ innerSL ℝ (shiftedPowerGrad T u ε α φ (t, y))) := by
    filter_upwards [hu.hasSlabWeakGrad, hslice_u, hslice_g, hslice_nn] with t hwt hut hgt hnt
    have htop : (⊤ : Opens (EuclideanSpace ℝ (Fin d))) = ⨆ b : Bool, cond b Ω V := by
      rw [iSup_bool_eq]
      exact hcover.symm
    rw [htop, TauCeti.hasWeakFDerivOn_iSup_iff]
    intro b
    cases b
    · have h0' : (fun _ : EuclideanSpace ℝ (Fin d) ↦
          innerSL ℝ (0 : EuclideanSpace ℝ (Fin d))) = 0 := by ext; simp
      have h0 : TauCeti.HasWeakFDerivOn volume V (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ))
          (fun _ ↦ innerSL ℝ (0 : EuclideanSpace ℝ (Fin d))) := by
        rw [h0']
        exact TauCeti.hasWeakFDerivOn_zero
      refine (h0.congr_ae (ae_restrict_of_forall_mem V.isOpen.measurableSet fun y hy ↦ ?_)
        ).congr_ae_deriv (ae_restrict_of_forall_mem V.isOpen.measurableSet fun y hy ↦ ?_)
      · have hnot : (t, y) ∉ Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B) := fun h ↦
          not_le_of_gt hy (by simpa [Metric.mem_closedBall, dist_zero_right] using h.2)
        obtain ⟨hφ0, _⟩ := eq_zero_of_notMem_Icc_closedBall hsupp hnot
        simp [shiftedPowerTest, hφ0]
      · have hnot : (t, y) ∉ Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B) := fun h ↦
          not_le_of_gt hy (by simpa [Metric.mem_closedBall, dist_zero_right] using h.2)
        obtain ⟨hφ0, hg0⟩ := eq_zero_of_notMem_Icc_closedBall hsupp hnot
        simp [shiftedPowerGrad, hφ0, hg0]
    · have hΩ_le : Ω ≤ ⊤ := le_top
      have hwtΩ : TauCeti.HasWeakFDerivOn volume Ω (fun y ↦ u (t, y))
          (fun y ↦ innerSL ℝ (slabWeakGrad T u (t, y))) := hwt.mono hΩ_le
      have hutΩ : MemLp (fun y ↦ u (t, y)) (ENNReal.ofReal p) (volume.restrict Ω) :=
        hut.mono_measure (Measure.restrict_mono hΩK le_rfl)
      have hgtΩ : MemLp (fun y ↦ innerSL ℝ (slabWeakGrad T u (t, y))) (ENNReal.ofReal p)
          (volume.restrict Ω) :=
        (hgt.mono_measure (Measure.restrict_mono hΩK le_rfl)).of_le
          ((innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).continuous.comp_aestronglyMeasurable
            (hgt.mono_measure (Measure.restrict_mono hΩK le_rfl)).aestronglyMeasurable)
          (Eventually.of_forall fun y ↦ by simp)
      obtain ⟨uΩ, huΩ_val, huΩ_grad⟩ :=
        TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hutΩ hgtΩ hwtΩ
      have huΩ_grad' : ⇑(TauCeti.W1p.gradient uΩ) =ᵐ[volume.restrict Ω]
          fun y ↦ slabWeakGrad T u (t, y) := by
        filter_upwards [huΩ_grad] with y hy
        rw [hy, InnerProductSpace.toDual_symm_innerSL]
      let uεΩ := uΩ + TauCeti.W1p.const ε
      have huε_val : ⇑(TauCeti.W1p.value uεΩ) =ᵐ[volume.restrict Ω] fun y ↦ u (t, y) + ε := by
        filter_upwards [TauCeti.W1p.value_add_const_ae uΩ ε, huΩ_val] with y h1 h2
        rw [h1, h2]
      have huε_grad : ⇑(TauCeti.W1p.gradient uεΩ) =ᵐ[volume.restrict Ω]
          fun y ↦ slabWeakGrad T u (t, y) := by
        simpa [uεΩ, TauCeti.W1p.gradient_add_const] using huΩ_grad'
      have huε_lb : ∀ᵐ y ∂volume.restrict Ω, ε ≤ TauCeti.W1p.value uεΩ y := by
        filter_upwards [huε_val, ae_mono Measure.restrict_le_self hnt] with y h1 h2
        rw [h1]; linarith
      obtain ⟨wΩ, hwΩ_val, hwΩ_grad⟩ :=
        TauCeti.W1p.exists_value_gradient_ae_eq_rpow hp_ne hε (hα.le.trans zero_le_one) huε_lb
      have hw_weak : TauCeti.HasWeakFDerivOn volume Ω (fun y ↦ (u (t, y) + ε) ^ α)
          (fun y ↦ innerSL ℝ ((α * (u (t, y) + ε) ^ (α - 1)) • slabWeakGrad T u (t, y))) := by
        refine ((TauCeti.W1p.hasWeakFDerivOn wΩ).congr_ae ?_).congr_ae_deriv ?_
        · filter_upwards [hwΩ_val, huε_val] with y h1 h2; rw [h1, h2]
        · filter_upwards [hwΩ_grad, huε_val, huε_grad] with y h1 h2 h3; rw [h1, h2, h3]
      have hφ_slice : ContDiffOn ℝ ∞ (fun y ↦ φ (t, y)) Ω :=
        (hφ.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
      have hprod := hw_weak.contDiffOn_smul_gradient hφ_slice
      refine (hprod.congr_ae (Eventually.of_forall fun y ↦ ?_)).congr_ae_deriv
        (Eventually.of_forall fun y ↦ ?_)
      · simp [shiftedPowerTest, smul_eq_mul, mul_comm]
      · exact congrArg (innerSL ℝ) (by
          rw [shiftedPowerGrad_def, smul_smul,
            show φ (t, y) * (α * (u (t, y) + ε) ^ (α - 1)) =
              α * (u (t, y) + ε) ^ (α - 1) * φ (t, y) by ring])
  have hIoiT : ∀ t ∈ Set.Ioi T,
      TauCeti.HasWeakFDerivOn volume ⊤ (fun y ↦ shiftedPowerTest u ε α φ (t, y))
        (fun y ↦ innerSL ℝ (shiftedPowerGrad T u ε α φ (t, y))) := by
    intro t (ht : T < t)
    have h0' : (fun _ : EuclideanSpace ℝ (Fin d) ↦
        innerSL ℝ (0 : EuclideanSpace ℝ (Fin d))) = 0 := by ext; simp
    have h0 : TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
        (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ))
        (fun _ ↦ innerSL ℝ (0 : EuclideanSpace ℝ (Fin d))) := by
      rw [h0']
      exact TauCeti.hasWeakFDerivOn_zero
    refine (h0.congr_ae (Eventually.of_forall fun y ↦ ?_)).congr_ae_deriv
      (Eventually.of_forall fun y ↦ ?_)
    · have hnot : (t, y) ∉ Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B) := fun h ↦
        not_le_of_gt ht h.1.2
      obtain ⟨hφ0, _⟩ := eq_zero_of_notMem_Icc_closedBall hsupp hnot
      simp [shiftedPowerTest, hφ0]
    · have hnot : (t, y) ∉ Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B) := fun h ↦
        not_le_of_gt ht h.1.2
      obtain ⟨hφ0, hg0⟩ := eq_zero_of_notMem_Icc_closedBall hsupp hnot
      simp [shiftedPowerGrad, hφ0, hg0]
  rw [hasHalfSpaceWeakGrad_iff, ae_restrict_iff' measurableSet_Ioi]
  rw [ae_restrict_iff' measurableSet_Ioo] at hIoo
  filter_upwards [hIoo, volume.ae_ne T] with t ht htT ht0
  rcases lt_or_gt_of_ne htT with ht_lt | ht_gt
  · exact ht ⟨ht0, ht_lt⟩
  · exact hIoiT t ht_gt

private lemma memLp_halfSpace_of_indicator_Ioo_closedBall
    {F : Type*} [NormedAddCommGroup F]
    {d : ℕ} {T B : ℝ} {r : ℝ≥0∞} {f : ℝ × EuclideanSpace ℝ (Fin d) → F}
    (hf_box : MemLp f r (volume.restrict (Set.Ioo 0 T ×ˢ Metric.closedBall 0 (2 * B))))
    (hf_zero : ∀ᵐ z ∂volume.restrict (Set.Ioi 0 ×ˢ Set.univ),
      z ∉ Set.Ioo 0 T ×ˢ Metric.closedBall 0 (2 * B) → f z = 0) :
    MemLp f r (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) := by
  let K_box : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    Set.Ioo 0 T ×ˢ Metric.closedBall 0 (2 * B)
  have hK_meas : MeasurableSet K_box := measurableSet_Ioo.prod measurableSet_closedBall
  have hK_sub : K_box ⊆ Set.Ioi 0 ×ˢ Set.univ :=
    Set.prod_mono Set.Ioo_subset_Ioi_self (Set.subset_univ _)
  have hind : MemLp (K_box.indicator f) r (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) := by
    rw [memLp_indicator_iff_restrict hK_meas.nullMeasurableSet,
      Measure.restrict_restrict_of_subset hK_sub]
    exact hf_box
  refine hind.ae_eq ?_
  filter_upwards [hf_zero] with z hz
  by_cases hmem : z ∈ K_box
  · rw [Set.indicator_of_mem hmem]
  · rw [Set.indicator_of_notMem hmem, (hz hmem).symm]

private lemma shiftedPowerTest_and_grad_memLp {d : ℕ} {p T B ε α : ℝ}
    (hT : 0 < T) (hB : 0 < B) (hε : 0 < ε) (hα : α < 0)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLpTimeW1pLoc d (ENNReal.ofReal p) T u)
    (hu_nonneg : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : tsupport φ ⊆ Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B)) :
    MemLp (shiftedPowerTest u ε α φ) 2 (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) ∧
      MemLp (shiftedPowerTest u ε α φ) (ENNReal.ofReal p)
        (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) ∧
      MemLp (shiftedPowerGrad T u ε α φ) (ENNReal.ofReal p)
        (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) := by
  let K_box : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    Set.Ioo 0 T ×ˢ Metric.closedBall 0 (2 * B)
  have hK_box_meas : MeasurableSet K_box := measurableSet_Ioo.prod measurableSet_closedBall
  have hK_box_fin : volume K_box < ⊤ := by
    change ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))) K_box < ⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) (isCompact_closedBall 0 (2 * B)).measure_lt_top
  have _ : IsFiniteMeasure (volume.restrict K_box) := isFiniteMeasure_restrict.2 hK_box_fin.ne
  have hK_box_sub : K_box ⊆ spaceTimeSlab d T := Set.prod_mono Set.Subset.rfl (Set.subset_univ _)
  have hK_cpt : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
      (2 * B)) := isCompact_Icc.prod (isCompact_closedBall 0 (2 * B))
  have hK_ne : (Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * B)
      ).Nonempty := ⟨(0, 0), left_mem_Icc.2 hT.le, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨Mφ, hMφ⟩ := hK_cpt.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨Mg, hMg⟩ :=
    hK_cpt.exists_bound_of_continuousOn (continuous_spatialGradient_of_contDiff hφ).continuousOn
  have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ _ hK_ne.some_mem)
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg _ hK_ne.some_mem)
  have hu_box_Lp := hu.1 (Metric.closedBall 0 (2 * B)) (isCompact_closedBall 0 (2 * B))
  have hg_box_Lp := hu.slabWeakGrad_memLp (isCompact_closedBall 0 (2 * B))
  have hu_box_nn : ∀ᵐ z ∂volume.restrict K_box, 0 ≤ u z :=
    ae_mono (Measure.restrict_mono hK_box_sub le_rfl) hu_nonneg
  have hnull_T :
      ∀ᵐ z ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))),
        z.1 ≠ T := by
    have hsub : (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) ∩
        {z | z.1 = T} ⊆ ({T} ×ˢ Set.univ : Set (ℝ × EuclideanSpace ℝ (Fin d))) := by
      rintro ⟨t, x⟩ ⟨_, ht⟩; exact ⟨ht, trivial⟩
    rw [ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)]
    have hzero : volume ({T} ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
      change ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d))))
        ({T} ×ˢ Set.univ) = 0
      rw [Measure.prod_prod]; simp
    have hnot : ∀ᵐ z : ℝ × EuclideanSpace ℝ (Fin d),
        z ∉ ({T} ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) := by
      rw [ae_iff]; convert hzero using 2; ext z; simp
    filter_upwards [hnot] with z hz hz1 hzT
    exact hz (hsub ⟨hz1, hzT⟩)
  have htest_zero : ∀ᵐ z ∂volume.restrict (Set.Ioi 0 ×ˢ Set.univ),
      z ∉ K_box → shiftedPowerTest u ε α φ z = 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ), hnull_T] with
      z hz0 hzT hnot
    have hnot_Icc : z ∉ Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B) := by
      rintro ⟨⟨_, htT⟩, hxB⟩
      exact hnot ⟨⟨hz0.1, lt_of_le_of_ne htT hzT⟩, hxB⟩
    obtain ⟨hφ0, _⟩ := eq_zero_of_notMem_Icc_closedBall hsupp hnot_Icc
    simp [shiftedPowerTest, hφ0]
  have hgrad_zero : ∀ᵐ z ∂volume.restrict (Set.Ioi 0 ×ˢ Set.univ),
      z ∉ K_box → shiftedPowerGrad T u ε α φ z = 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ), hnull_T] with
      z hz0 hzT hnot
    have hnot_Icc : z ∉ Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B) := by
      rintro ⟨⟨_, htT⟩, hxB⟩
      exact hnot ⟨⟨hz0.1, lt_of_le_of_ne htT hzT⟩, hxB⟩
    obtain ⟨hφ0, hg0⟩ := eq_zero_of_notMem_Icc_closedBall hsupp hnot_Icc
    simp [shiftedPowerGrad, hφ0, hg0]
  have htest_box_meas : AEStronglyMeasurable (shiftedPowerTest u ε α φ) (volume.restrict K_box) :=
    (((hu_box_Lp.aestronglyMeasurable.add aestronglyMeasurable_const).aemeasurable.pow_const
      α).aestronglyMeasurable).mul hφ.continuous.aestronglyMeasurable
  have htest_box_bd : ∀ᵐ z ∂volume.restrict K_box,
      ‖shiftedPowerTest u ε α φ z‖ ≤ ε ^ α * Mφ := by
    filter_upwards [ae_restrict_mem hK_box_meas, hu_box_nn] with z hz huz
    have hz_Icc : z ∈ Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B) := ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
    rw [shiftedPowerTest, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hε (by linarith) hα.le)
      (by simpa [Real.norm_eq_abs] using hMφ z hz_Icc) (abs_nonneg _) (Real.rpow_nonneg hε.le _)
  have hgrad_box_meas :
      AEStronglyMeasurable (shiftedPowerGrad T u ε α φ) (volume.restrict K_box) := by
    have h1 : AEStronglyMeasurable (fun z ↦ α * (u z + ε) ^ (α - 1) * φ z)
        (volume.restrict K_box) :=
      (aestronglyMeasurable_const.mul
        (((hu_box_Lp.aestronglyMeasurable.add aestronglyMeasurable_const).aemeasurable.pow_const
          (α - 1)).aestronglyMeasurable)).mul hφ.continuous.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun z ↦ (u z + ε) ^ α) (volume.restrict K_box) :=
      ((hu_box_Lp.aestronglyMeasurable.add aestronglyMeasurable_const).aemeasurable.pow_const
        α).aestronglyMeasurable
    exact (h1.smul hg_box_Lp.aestronglyMeasurable).add
      (h2.smul (continuous_spatialGradient_of_contDiff hφ).aestronglyMeasurable)
  have hgrad_box_Lp : MemLp (shiftedPowerGrad T u ε α φ) (ENNReal.ofReal p)
      (volume.restrict K_box) := by
    have hterm1 : MemLp (fun z ↦ (|α| * ε ^ (α - 1) * Mφ) • slabWeakGrad T u z)
        (ENNReal.ofReal p) (volume.restrict K_box) :=
      hg_box_Lp.const_smul (|α| * ε ^ (α - 1) * Mφ)
    have hterm2 : MemLp (fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦ ε ^ α * Mg)
        (ENNReal.ofReal p) (volume.restrict K_box) :=
      memLp_const (ε ^ α * Mg)
    refine (hterm1.norm.add hterm2).of_le hgrad_box_meas ?_
    filter_upwards [ae_restrict_mem hK_box_meas, hu_box_nn] with z hz huz
    have hz_Icc : z ∈ Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B) := ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
    have h1 : ‖(α * (u z + ε) ^ (α - 1) * φ z) • slabWeakGrad T u z‖ ≤
        (|α| * ε ^ (α - 1) * Mφ) * ‖slabWeakGrad T u z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hε (by linarith) (by linarith)) (abs_nonneg _))
        (by simpa [Real.norm_eq_abs] using hMφ z hz_Icc) (abs_nonneg _) (by positivity)
    have h2 : ‖(u z + ε) ^ α • ∇ (fun y ↦ φ (z.1, y)) z.2‖ ≤ ε ^ α * Mg := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hε (by linarith) hα.le) (hMg z hz_Icc)
        (norm_nonneg _) (Real.rpow_nonneg hε.le _)
    have hnn_sum : 0 ≤ ‖(|α| * ε ^ (α - 1) * Mφ) • slabWeakGrad T u z‖ + ε ^ α * Mg := by positivity
    rw [Pi.add_apply, Real.norm_of_nonneg hnn_sum, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ |α| * ε ^ (α - 1) * Mφ)]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  exact ⟨memLp_halfSpace_of_indicator_Ioo_closedBall
      (MemLp.of_bound htest_box_meas (ε ^ α * Mφ) htest_box_bd) htest_zero,
    memLp_halfSpace_of_indicator_Ioo_closedBall
      (MemLp.of_bound htest_box_meas (ε ^ α * Mφ) htest_box_bd) htest_zero,
    memLp_halfSpace_of_indicator_Ioo_closedBall hgrad_box_Lp hgrad_zero⟩

/-- For `1 < p`, `0 < T`, `0 < B`, `0 < ε`, `α < 0`, `u ∈ L^p(0, T; W^{1,p}_{loc})` with
`u ≥ 0` a.e. on `Q_T`, and smooth `φ` supported in `[0, T] × closedBall 0 (2 * B)`, the shifted
power multiplier `(u + ε)^α * φ` is an admissible test function on `(0, T)`. -/
theorem isAdmissibleTestFun_shiftedPowerTest {d : ℕ} {p T B ε α : ℝ} (hp : 1 < p)
    (hT : 0 < T) (hB : 0 < B) (hε : 0 < ε) (hα : α < 0)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLpTimeW1pLoc d (ENNReal.ofReal p) T u)
    (hu_nonneg : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : tsupport φ ⊆ Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B)) :
    IsAdmissibleTestFun d (ENNReal.ofReal p) T (shiftedPowerTest u ε α φ) := by
  obtain ⟨hm2, hmp, hgm⟩ := shiftedPowerTest_and_grad_memLp hT hB hε hα hu hu_nonneg hφ hsupp
  refine ⟨hm2, hmp, ⟨shiftedPowerGrad T u ε α φ,
    hasHalfSpaceWeakGrad_shiftedPowerTest hp hB hε hα hu hu_nonneg hφ hsupp, hgm⟩, ?_⟩
  rw [hasCompactSlabSupport_iff_exists_radius]
  refine ⟨2 * B, by positivity, fun t _ x hx ↦ ?_⟩
  have hφne : φ (t, x) ≠ 0 := by
    intro h0; exact hx (by simp [shiftedPowerTest, h0])
  have hmem := hsupp (subset_tsupport φ hφne)
  exact ⟨hmem.1.2, by simpa [Metric.mem_closedBall, dist_zero_right] using hmem.2⟩

/-- Almost everywhere on the localized cylinder `localizedCylinder d T B`, the spatial weak
gradient of `(u + ε)^α * φ` equals `(α * (u + ε)^(α - 1) * φ) • ∇u + (u + ε)^α • ∇φ`. -/
theorem halfSpaceWeakGrad_shiftedPowerTest_ae_eq {d : ℕ} {p T B ε α : ℝ} (hp : 1 < p)
    (hT : 0 < T) (hB : 0 < B) (hε : 0 < ε) (hα : α < 0)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLpTimeW1pLoc d (ENNReal.ofReal p) T u)
    (hu_nonneg : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : tsupport φ ⊆ Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B)) :
    ∀ᵐ z ∂volume.restrict (localizedCylinder d T B),
      halfSpaceWeakGrad (shiftedPowerTest u ε α φ) z =
        (α * (u z + ε) ^ (α - 1) * φ z) • slabWeakGrad T u z +
          (u z + ε) ^ α • ∇ (fun y ↦ φ (z.1, y)) z.2 := by
  have hadm := isAdmissibleTestFun_shiftedPowerTest hp hT hB hε hα hu hu_nonneg hφ hsupp
  have hgrad := hasHalfSpaceWeakGrad_shiftedPowerTest hp hB hε hα hu hu_nonneg hφ hsupp
  obtain ⟨_, _, hgm⟩ := shiftedPowerTest_and_grad_memLp hT hB hε hα hu hu_nonneg hφ hsupp
  have hae := hadm.hasHalfSpaceWeakGrad.ae_eq hgrad
    hadm.halfSpaceWeakGrad_aestronglyMeasurable hgm.aestronglyMeasurable
  have hsub : localizedCylinder d T B ⊆ Set.Ioi 0 ×ˢ Set.univ :=
    Set.prod_mono Set.Ioo_subset_Ioi_self (Set.subset_univ _)
  exact ae_mono (Measure.restrict_mono hsub le_rfl) hae

/-- Fréchet-dual variant of `halfSpaceWeakGrad_shiftedPowerTest_ae_eq`. -/
theorem halfSpaceWeakGrad_shiftedPowerTest_fderiv_ae_eq {d : ℕ} {p T B ε α : ℝ} (hp : 1 < p)
    (hT : 0 < T) (hB : 0 < B) (hε : 0 < ε) (hα : α < 0)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLpTimeW1pLoc d (ENNReal.ofReal p) T u)
    (hu_nonneg : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : tsupport φ ⊆ Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B)) :
    ∀ᵐ z ∂volume.restrict (localizedCylinder d T B),
      halfSpaceWeakGrad (shiftedPowerTest u ε α φ) z =
        (α * (u z + ε) ^ (α - 1) * φ z) • slabWeakGrad T u z +
          (u z + ε) ^ α •
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
              (fderiv ℝ (fun y ↦ φ (z.1, y)) z.2) :=
  halfSpaceWeakGrad_shiftedPowerTest_ae_eq hp hT hB hε hα hu hu_nonneg hφ hsupp

end NonlinearMultiplier

/-! ### 2. Temporal Slice Regularity and Integration by Parts -/

section TemporalSliceIBP

private lemma exists_countable_dense_testFunction_Ioo {T : ℝ} (hT : 0 < T) :
    ∃ φs : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ ∞ (φs n) ∧ tsupport (φs n) ⊆ Set.Ioo 0 T) ∧
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ Set.Ioo 0 T →
        ∀ ε > 0, ∃ n, ∀ t ∈ Set.Ioo 0 T, |φs n t - g t| ≤ ε := by
  let a : ℕ → ℝ := fun m ↦ T / (m + 3 : ℝ)
  let b : ℕ → ℝ := fun m ↦ T - T / (m + 3 : ℝ)
  have hab : ∀ m : ℕ, a m < b m := fun m ↦ by
    dsimp [a, b]
    have h1 : T / (m + 3 : ℝ) < T / 2 :=
      div_lt_div_of_pos_left hT zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  have ha0 : ∀ m : ℕ, 0 < a m := fun m ↦ by dsimp [a]; positivity
  have hbT : ∀ m : ℕ, b m < T := fun m ↦ by dsimp [b]; linarith [ha0 m]
  let K : ℕ → Set ℝ := fun m ↦ Set.Icc (a m) (b m)
  have hK_cpt : ∀ m : ℕ, CompactSpace (K m) := fun m ↦ isCompact_iff_compactSpace.mp isCompact_Icc
  have hS : ∀ m : ℕ, ∃ S : Set C(K m, ℝ), S.Countable ∧ Dense S := fun m ↦ by
    have _ := hK_cpt m
    exact TopologicalSpace.exists_countable_dense C(K m, ℝ)
  choose S hSc hSd using hS
  let seq : ∀ m : ℕ, ℕ → C(K m, ℝ) := fun m k ↦
    let _ : Countable (S m) := hSc m
    let enc : Encodable (S m) := Encodable.ofCountable (S m)
    let h0 : C(K m, ℝ) := ContinuousMap.const (K m) 0
    ((enc.decode k).map Subtype.val).getD h0
  have hseq_dense : ∀ (m : ℕ) (f : C(K m, ℝ)) {δ : ℝ}, 0 < δ → ∃ k, dist (seq m k) f < δ := by
    intro m f δ hδ
    let _ : Countable (S m) := hSc m
    let enc : Encodable (S m) := Encodable.ofCountable (S m)
    obtain ⟨y, hyd, hyS⟩ := Metric.dense_iff.mp (hSd m) f δ hδ
    refine ⟨enc.encode ⟨y, hyS⟩, ?_⟩
    simpa [seq, enc.encodek, dist_comm] using Metric.mem_ball.mp hyd
  let r_cut : ℕ → ℝ := fun m ↦ T / 2 - T / (2 * (m + 3 : ℝ))
  let bumpCut : ℕ → ContDiffBump (T / 2) := fun m ↦
    { rIn := T / 2 - a m
      rOut := r_cut m
      rIn_pos := by
        dsimp [a]
        have : T / (m + 3 : ℝ) < T / 2 :=
          div_lt_div_of_pos_left hT zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) m])
        linarith
      rIn_lt_rOut := by
        dsimp [a, r_cut]
        have : T / (2 * (m + 3 : ℝ)) < T / (m + 3 : ℝ) :=
          div_lt_div_of_pos_left hT (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
        linarith }
  let r_mol : ℕ → ℕ → ℝ := fun m j ↦ T / (4 * (m + 3 : ℝ) * (j + 1 : ℝ))
  have hr_mol_pos : ∀ m j, 0 < r_mol m j := fun m j ↦ by dsimp [r_mol]; positivity
  let bumpMol : ℕ → ℕ → ContDiffBump (0 : ℝ) := fun m j ↦
    { rIn := r_mol m j / 2
      rOut := r_mol m j
      rIn_pos := half_pos (hr_mol_pos m j)
      rIn_lt_rOut := half_lt_self (hr_mol_pos m j) }
  let raw : ℕ → ℕ → ℝ → ℝ := fun m k t ↦
    bumpCut m t * seq m k (projIcc (a m) (b m) (hab m).le t)
  let cand : ℕ × ℕ × ℕ → ℝ → ℝ := fun ⟨m, k, j⟩ ↦
    (bumpMol m j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] raw m k
  have hcand_props : ∀ idx : ℕ × ℕ × ℕ,
      ContDiff ℝ ∞ (cand idx) ∧ tsupport (cand idx) ⊆ Set.Ioo 0 T := by
    rintro ⟨m, k, j⟩
    have hraw_cont : Continuous (raw m k) :=
      (bumpCut m).continuous.mul ((seq m k).continuous.comp continuous_projIcc)
    have hcut_supp : tsupport (bumpCut m) ⊆ Set.Icc (T / 2 - r_cut m) (T / 2 + r_cut m) := by
      rw [(bumpCut m).tsupport_eq, Real.closedBall_eq_Icc]
    have hraw_supp : tsupport (raw m k) ⊆ Set.Icc (T / 2 - r_cut m) (T / 2 + r_cut m) :=
      (tsupport_mul_subset_left).trans hcut_supp
    have hraw_cs : HasCompactSupport (raw m k) :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hraw_supp
    refine ⟨(bumpMol m j).hasCompactSupport_normed.contDiff_convolution_left _
      (bumpMol m j).contDiff_normed hraw_cont.locallyIntegrable, ?_⟩
    have hconv_supp : Function.support (cand ⟨m, k, j⟩) ⊆
        thickening (bumpMol m j).rOut (Set.Icc (T / 2 - r_cut m) (T / 2 + r_cut m)) := by
      refine (support_convolution_subset _).trans ?_
      rw [(bumpMol m j).support_normed_eq, ← ball_add_zero]
      exact add_subset_add_left ((subset_tsupport _).trans hraw_supp)
    have hthick_sub : cthickening (bumpMol m j).rOut
        (Set.Icc (T / 2 - r_cut m) (T / 2 + r_cut m)) ⊆ Set.Ioo 0 T := by
      intro t ht
      have hrcut_pos : 0 < r_cut m := lt_trans (bumpCut m).rIn_pos (bumpCut m).rIn_lt_rOut
      have hne : (Set.Icc (T / 2 - r_cut m) (T / 2 + r_cut m)).Nonempty :=
        ⟨T / 2, ⟨by linarith, by linarith⟩⟩
      rw [TauCeti.mem_cthickening_iff_infDist_le hne (hr_mol_pos m j).le] at ht
      obtain ⟨y, hy, hyd⟩ := isCompact_Icc.exists_infDist_eq_dist hne t
      rw [hyd, Real.dist_eq, abs_le] at ht
      have hm3 : (1 : ℝ) ≤ m + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hj1 : (1 : ℝ) ≤ j + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hrm : r_mol m j ≤ T / (4 * (m + 3 : ℝ)) := by
        dsimp [r_mol]
        exact div_le_div_of_nonneg_left hT.le (by positivity) (by nlinarith)
      have hden : 0 < T / (4 * (m + 3 : ℝ)) := by positivity
      have h24 : T / (2 * (m + 3 : ℝ)) = 2 * (T / (4 * (m + 3 : ℝ))) := by
        have hm0 : (m + 3 : ℝ) ≠ 0 := by positivity
        field_simp [hm0]; ring
      dsimp [r_cut] at hy
      simp only [Set.mem_Ioo]
      constructor <;> linarith [hy.1, hy.2, ht.1, ht.2, hrm, hden, h24]
    exact (closure_minimal (hconv_supp.trans
      (Metric.thickening_subset_cthickening (bumpMol m j).rOut _))
      isClosed_cthickening).trans hthick_sub
  let enc3 : Encodable (ℕ × ℕ × ℕ) := inferInstance
  refine ⟨fun n ↦ cand (enc3.decode₂ (ℕ × ℕ × ℕ) n |>.getD (0, 0, 0)),
    fun n ↦ hcand_props _, fun g hg hgs ε hε ↦ ?_⟩
  have hgs_cpt : IsCompact (tsupport g) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport g) (hgs.trans Ioo_subset_Icc_self)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, tsupport g ⊆ Set.Ioo (a m) (b m) := by
    by_cases hemp : (tsupport g).Nonempty
    · obtain ⟨tmin, htmin_mem, htmin⟩ := hgs_cpt.exists_isMinOn hemp continuousOn_id
      obtain ⟨tmax, htmax_mem, htmax⟩ := hgs_cpt.exists_isMaxOn hemp continuousOn_id
      have htmin0 : 0 < tmin := (hgs htmin_mem).1
      have htmaxT : tmax < T := (hgs htmax_mem).2
      have hgap : 0 < min tmin (T - tmax) := lt_min htmin0 (sub_pos.mpr htmaxT)
      obtain ⟨m, hm⟩ := exists_nat_gt (T / min tmin (T - tmax))
      refine ⟨m, fun t ht ↦ ?_⟩
      have ha_lt : a m < min tmin (T - tmax) := by
        dsimp [a]
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hgap).mp hm
        linarith [mul_pos hgap (by positivity : (0 : ℝ) < 3)]
      exact ⟨lt_of_lt_of_le (lt_of_lt_of_le ha_lt (min_le_left _ _)) (htmin ht),
        lt_of_le_of_lt (htmax ht)
          (by dsimp [b]; linarith [lt_of_lt_of_le ha_lt (min_le_right _ _)])⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact ⟨0, by simp [hemp]⟩
  let gK : C(K m, ℝ) := ⟨fun x ↦ g x.1, hg.continuous.comp continuous_subtype_val⟩
  obtain ⟨k, hk⟩ := hseq_dense m gK (div_pos hε (by norm_num : (0 : ℝ) < 3))
  have hraw_dist : ∀ t : ℝ, |raw m k t - g t| ≤ ε / 3 := by
    intro t
    by_cases htK : t ∈ K m
    · have hcut1 : bumpCut m t = 1 := by
        apply (bumpCut m).one_of_mem_closedBall
        rw [Real.closedBall_eq_Icc]
        dsimp [K, bumpCut, a, b] at htK ⊢
        exact ⟨by linarith [htK.1], by linarith [htK.2]⟩
      have hproj : projIcc (a m) (b m) (hab m).le t = ⟨t, htK⟩ :=
        projIcc_of_mem (hab m).le htK
      simp only [raw, hcut1, one_mul, hproj]
      have hle := ContinuousMap.dist_apply_le_dist (x := ⟨t, htK⟩) (f := seq m k) (g := gK)
      rw [Real.dist_eq] at hle
      exact hle.trans hk.le
    · have hg0 : g t = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ htK (Ioo_subset_Icc_self (hm h))
      have ga0 : g (a m) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hm h).1.ne rfl
      have gb0 : g (b m) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hm h).2.ne rfl
      have gp0 : g (projIcc (a m) (b m) (hab m).le t) = 0 := by
        rcases le_total t (a m) with hta | hta
        · simp [projIcc_of_le_left (hab m).le hta, ga0]
        · rcases le_total (b m) t with hbt | hbt
          · simp [projIcc_of_right_le (hab m).le hbt, gb0]
          · exact absurd ⟨hta, hbt⟩ htK
      have hseq_bd : |seq m k (projIcc (a m) (b m) (hab m).le t)| ≤ ε / 3 := by
        have hle := ContinuousMap.dist_apply_le_dist (x := projIcc (a m) (b m) (hab m).le t)
          (f := seq m k) (g := gK)
        rw [Real.dist_eq] at hle
        change |seq m k (projIcc (a m) (b m) (hab m).le t) -
            g (projIcc (a m) (b m) (hab m).le t)| ≤ _ at hle
        rw [gp0, sub_zero] at hle
        exact hle.trans hk.le
      simp only [raw, hg0, sub_zero, abs_mul]
      calc |bumpCut m t| * |seq m k (projIcc (a m) (b m) (hab m).le t)|
          ≤ 1 * (ε / 3) := by
            rw [abs_of_nonneg (bumpCut m).nonneg]
            exact mul_le_mul (bumpCut m).le_one hseq_bd (abs_nonneg _) zero_le_one
        _ = ε / 3 := one_mul _
  have hraw_cont : Continuous (raw m k) :=
    (bumpCut m).continuous.mul ((seq m k).continuous.comp continuous_projIcc)
  have hcut_supp : tsupport (bumpCut m) ⊆ Set.Icc (T / 2 - r_cut m) (T / 2 + r_cut m) := by
    rw [(bumpCut m).tsupport_eq, Real.closedBall_eq_Icc]
  have hraw_cs : HasCompactSupport (raw m k) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      ((tsupport_mul_subset_left).trans hcut_supp)
  obtain ⟨δu, hδu0, hδu⟩ := Metric.uniformContinuous_iff.mp
    (hraw_cs.uniformContinuous_of_continuous hraw_cont) (ε / 3) (by positivity)
  obtain ⟨j, hj⟩ := exists_nat_gt (T / (4 * (m + 3 : ℝ) * δu))
  refine ⟨enc3.encode (m, k, j), fun t _ ↦ ?_⟩
  dsimp only
  rw [Encodable.encodek₂, Option.getD_some]
  have hr_lt : r_mol m j < δu := by
    dsimp [r_mol]
    have h4m : 0 < 4 * (m + 3 : ℝ) := by positivity
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ (mul_pos h4m hδu0)).mp hj
    nlinarith [mul_pos h4m hδu0]
  have hmol : dist (cand (m, k, j) t) (raw m k t) ≤ ε / 3 :=
    (bumpMol m j).dist_normed_convolution_le (μ := (volume : Measure ℝ))
      hraw_cont.aestronglyMeasurable
      fun y hy ↦ (hδu ((Metric.mem_ball.mp hy).trans hr_lt)).le
  rw [Real.dist_eq] at hmol
  calc |cand (m, k, j) t - g t|
      ≤ |cand (m, k, j) t - raw m k t| + |raw m k t - g t| := abs_sub_le _ _ _
    _ ≤ ε / 3 + ε / 3 := add_le_add hmol (hraw_dist t)
    _ ≤ ε := by linarith

/-- For $u \in W^{1,2}((0, T), L^2_{\mathrm{loc}}(\mathbb{R}^d))$, on almost every spatial slice
$x \in \Omega(B)$, $t \mapsto u(t, x)$ belongs to $W^{1,2}(0, T)$ with weak derivative
$t \mapsto \partial_t u(t, x)$. -/
theorem ae_hasWeakLineDerivOn_slice_of_memW12TimeL2Loc {d : ℕ} {T B : ℝ} (hT : 0 < T)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemW12TimeL2Loc d T u) :
    ∀ᵐ x ∂volume.restrict (openBall2B d B),
      MemLp (fun t ↦ u (t, x)) 2 (volume.restrict (Set.Ioo 0 T)) ∧
      MemLp (fun t ↦ slabWeakTimeDeriv T u (t, x)) 2 (volume.restrict (Set.Ioo 0 T)) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
        (fun t ↦ u (t, x)) (fun t ↦ slabWeakTimeDeriv T u (t, x)) 1 := by
  let ut := slabWeakTimeDeriv T u
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * B)
  have hK : IsCompact K := isCompact_closedBall 0 (2 * B)
  have hBK : openBall2B d B ⊆ K := Metric.ball_subset_closedBall
  have hfin_Ioo : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := ⟨by simp⟩
  have hfin_cyl : IsFiniteMeasure (volume.restrict (localizedCylinder d T B)) := by
    refine isFiniteMeasure_restrict.2 ?_
    have hlt : ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (localizedCylinder d T B) < ⊤ := by
      rw [localizedCylinder_def, Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp)
        (lt_of_le_of_lt (measure_mono hBK) hK.measure_lt_top)
    exact hlt.ne
  have hu_Lp : MemLp u 2 (volume.restrict (Set.Ioo 0 T ×ˢ K)) := hu.1 K hK
  have hut_Lp : MemLp ut 2 (volume.restrict (Set.Ioo 0 T ×ˢ K)) :=
    hu.slabWeakTimeDeriv_memLp hK
  have hu_cyl_Lp : MemLp u 2 (volume.restrict (localizedCylinder d T B)) :=
    hu_Lp.mono_measure (Measure.restrict_mono (Set.prod_mono Set.Subset.rfl hBK) le_rfl)
  have hut_cyl_Lp : MemLp ut 2 (volume.restrict (localizedCylinder d T B)) :=
    hut_Lp.mono_measure (Measure.restrict_mono (Set.prod_mono Set.Subset.rfl hBK) le_rfl)
  have hslice_u : ∀ᵐ x ∂volume.restrict (openBall2B d B),
      MemLp (fun t ↦ u (t, x)) 2 (volume.restrict (Set.Ioo 0 T)) := by
    rw [localizedCylinder_def, Measure.volume_eq_prod, ← Measure.prod_restrict] at hu_cyl_Lp
    exact (hu_cyl_Lp.comp_measurePreserving
      (Measure.measurePreserving_swap (μ := volume.restrict (openBall2B d B))
        (ν := volume.restrict (Set.Ioo 0 T)))).ae_memLp_prod_right
  have hslice_ut : ∀ᵐ x ∂volume.restrict (openBall2B d B),
      MemLp (fun t ↦ ut (t, x)) 2 (volume.restrict (Set.Ioo 0 T)) := by
    rw [localizedCylinder_def, Measure.volume_eq_prod, ← Measure.prod_restrict] at hut_cyl_Lp
    exact (hut_cyl_Lp.comp_measurePreserving
      (Measure.measurePreserving_swap (μ := volume.restrict (openBall2B d B))
        (ν := volume.restrict (Set.Ioo 0 T)))).ae_memLp_prod_right
  have hpair_zero : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Set.Ioo 0 T →
      ∀ᵐ x ∂volume.restrict (openBall2B d B),
        ∫ t in Set.Ioo 0 T, (deriv ψ t * u (t, x) + ψ t * ut (t, x)) = 0 := by
    intro ψ hψ hψs
    have hψ_cs : HasCompactSupport ψ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans Ioo_subset_Icc_self)
    have hψd_cont : Continuous (deriv ψ) := (hψ.continuous_deriv (by simp))
    have hψ_cont : Continuous ψ := hψ.continuous
    have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        deriv ψ p.2 * u (p.2, p.1) + ψ p.2 * ut (p.2, p.1))
        ((volume.restrict (openBall2B d B)).prod (volume.restrict (Set.Ioo 0 T))) := by
      have hu_cyl : IntegrableOn u (localizedCylinder d T B) volume :=
        hu_cyl_Lp.integrable one_le_two
      have hut_cyl : IntegrableOn ut (localizedCylinder d T B) volume :=
        hut_cyl_Lp.integrable one_le_two
      have hu_swap : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ u (p.2, p.1))
          ((volume.restrict (openBall2B d B)).prod (volume.restrict (Set.Ioo 0 T))) := by
        rw [IntegrableOn, localizedCylinder_def, Measure.volume_eq_prod,
          ← Measure.prod_restrict] at hu_cyl
        exact ((Measure.measurePreserving_swap (μ := volume.restrict (openBall2B d B))
          (ν := volume.restrict (Set.Ioo 0 T))).integrable_comp_emb
          (MeasurableEquiv.prodComm).measurableEmbedding).mpr hu_cyl
      have hut_swap : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ut (p.2, p.1))
          ((volume.restrict (openBall2B d B)).prod (volume.restrict (Set.Ioo 0 T))) := by
        rw [IntegrableOn, localizedCylinder_def, Measure.volume_eq_prod,
          ← Measure.prod_restrict] at hut_cyl
        exact ((Measure.measurePreserving_swap (μ := volume.restrict (openBall2B d B))
          (ν := volume.restrict (Set.Ioo 0 T))).integrable_comp_emb
          (MeasurableEquiv.prodComm).measurableEmbedding).mpr hut_cyl
      obtain ⟨M1, hM1⟩ := hψd_cont.bounded_above_of_compact_support hψ_cs.deriv
      obtain ⟨M2, hM2⟩ := hψ_cont.bounded_above_of_compact_support hψ_cs
      exact (hu_swap.bdd_mul (hψd_cont.comp continuous_snd).aestronglyMeasurable
          (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hM1 p.2)).add
        (hut_swap.bdd_mul (hψ_cont.comp continuous_snd).aestronglyMeasurable
          (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hM2 p.2))
    rw [ae_restrict_iff' (measurableSet_openBall2B d B)]
    refine (isOpen_openBall2B d B).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (IntegrableOn.locallyIntegrableOn hprod_int.integral_prod_left) fun η hη hηc hηs ↦ ?_
    let Φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ψ z.1 * η z.2
    have hΦ_cd : ContDiff ℝ ∞ Φ := (hψ.comp contDiff_fst).mul (hη.comp contDiff_snd)
    have hΦ_cs : HasCompactSupport Φ := by
      let K_Φ := Set.Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * B)
      have hK_Φ : IsCompact K_Φ := isCompact_Icc.prod (isCompact_closedBall 0 (2 * B))
      refine hK_Φ.of_isClosed_subset (isClosed_tsupport Φ) (closure_minimal ?_ hK_Φ.isClosed)
      rintro ⟨t, x⟩ hne
      have ht : ψ t ≠ 0 := fun h0 ↦ hne (by simp [Φ, h0])
      have hx : η x ≠ 0 := fun h0 ↦ hne (by simp [Φ, h0])
      exact ⟨Ioo_subset_Icc_self (hψs (subset_tsupport ψ ht)), hBK (hηs (subset_tsupport η hx))⟩
    have hΦ_supp' : tsupport Φ ⊆ localizedCylinder d T B := by
      have hK_prod : IsCompact (tsupport ψ ×ˢ tsupport η) := hψ_cs.isCompact.prod hηc.isCompact
      refine (closure_minimal ?_ hK_prod.isClosed).trans (Set.prod_mono hψs hηs)
      rintro ⟨t, x⟩ hne
      have ht : ψ t ≠ 0 := fun h0 ↦ hne (by simp [Φ, h0])
      have hx : η x ≠ 0 := fun h0 ↦ hne (by simp [Φ, h0])
      exact ⟨subset_tsupport ψ ht, subset_tsupport η hx⟩
    let Φ_tf : 𝓓(⟨spaceTimeSlab d T, isOpen_spaceTimeSlab d T⟩, ℝ) :=
      ⟨Φ, hΦ_cd, hΦ_cs, hΦ_supp'.trans (localizedCylinder_subset_spaceTimeSlab d T B)⟩
    have hline : ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
        lineDeriv ℝ Φ z (1, 0) = deriv ψ z.1 * η z.2 := fun ⟨t, x⟩ ↦ by
      have hd : HasLineDerivAt ℝ Φ (deriv ψ t * η x) (t, x) (1, 0) := by
        have h1 : HasDerivAt (fun s : ℝ ↦ Φ ((t, x) + s • (1, 0))) (deriv ψ t * η x) 0 := by
          have heq : (fun s : ℝ ↦ Φ ((t, x) + s • (1, 0))) = fun s ↦ ψ (t + s) * η x := by
            ext s; simp [Φ]
          rw [heq]
          simpa using (((hψ.differentiable (by simp)) (t + 0)).hasDerivAt.comp (0 : ℝ)
            ((hasDerivAt_id (0 : ℝ)).const_add t)).mul_const (η x)
        exact h1
      exact hd.lineDeriv
    have hw_id := hu.hasSlabWeakTimeDeriv.integral_lineDeriv_smul_eq_neg_integral_smul Φ_tf
    simp only [Φ_tf, TestFunction.coe_mk, hline, Φ, smul_eq_mul] at hw_id
    have hsum_zero : ∫ z : ℝ × EuclideanSpace ℝ (Fin d),
        (deriv ψ z.1 * η z.2 * u z + ψ z.1 * η z.2 * ut z) = 0 := by
      have hi1 : Integrable (fun z ↦ deriv ψ z.1 * η z.2 * u z) volume := by
        simpa [Φ_tf, hline, smul_eq_mul] using
          TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
            hu.hasSlabWeakTimeDeriv.locallyIntegrableOn Φ_tf (1, 0)
      have hi2 : Integrable (fun z ↦ ψ z.1 * η z.2 * ut z) volume := by
        simpa [Φ_tf, Φ, smul_eq_mul] using
          Φ_tf.integrable_smul hu.hasSlabWeakTimeDeriv.locallyIntegrableOn_deriv
      rw [integral_add hi1 hi2, hw_id, neg_add_cancel]
    have hcyl_zero : ∫ z in localizedCylinder d T B,
        (deriv ψ z.1 * η z.2 * u z + ψ z.1 * η z.2 * ut z) = 0 := by
      rw [← hsum_zero, ← integral_indicator (measurableSet_localizedCylinder d T B)]
      congr 1; ext z
      by_cases hzc : z ∈ localizedCylinder d T B
      · simp [hzc]
      · have hnot : Φ z = 0 ∧ deriv ψ z.1 * η z.2 = 0 := by
          have hzn : z ∉ tsupport Φ := fun h ↦ hzc (hΦ_supp' h)
          have h1 : Φ z = 0 := image_eq_zero_of_notMem_tsupport hzn
          have h2 : deriv ψ z.1 * η z.2 = 0 := by
            rw [← hline, TauCeti.lineDeriv_of_notMem_tsupport hzn]
          exact ⟨h1, h2⟩
        simp only [Φ] at hnot
        rw [Set.indicator_of_notMem hzc, hnot.1, hnot.2, zero_mul, zero_mul, add_zero]
    have hfub : ∫ x,
        η x * ∫ t in Set.Ioo 0 T, (deriv ψ t * u (t, x) + ψ t * ut (t, x)) =
        ∫ z in localizedCylinder d T B,
          (deriv ψ z.1 * η z.2 * u z + ψ z.1 * η z.2 * ut z) := by
      have h_eq_ball :
          (∫ x, η x * ∫ t in Set.Ioo 0 T, (deriv ψ t * u (t, x) + ψ t * ut (t, x))) =
          ∫ x in openBall2B d B,
            η x * ∫ t in Set.Ioo 0 T, (deriv ψ t * u (t, x) + ψ t * ut (t, x)) := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hηs h), zero_mul]
      have hprod_eq : ∫ z in localizedCylinder d T B,
          (deriv ψ z.1 * η z.2 * u z + ψ z.1 * η z.2 * ut z) =
          ∫ x in openBall2B d B, ∫ t in Set.Ioo 0 T,
            (deriv ψ t * η x * u (t, x) + ψ t * η x * ut (t, x)) := by
        rw [localizedCylinder_def, Measure.volume_eq_prod, ← Measure.prod_restrict]
        have hint_prod : Integrable
            (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
              deriv ψ z.1 * η z.2 * u z + ψ z.1 * η z.2 * ut z)
            ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (openBall2B d B))) := by
          obtain ⟨Mη, hMη⟩ := hη.continuous.bounded_above_of_compact_support hηc
          have h1 : Integrable
              (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
                η p.1 * (deriv ψ p.2 * u (p.2, p.1) + ψ p.2 * ut (p.2, p.1)))
              ((volume.restrict (openBall2B d B)).prod (volume.restrict (Set.Ioo 0 T))) :=
            hprod_int.bdd_mul (hη.continuous.comp continuous_fst).aestronglyMeasurable
              (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hMη p.1)
          have h2 := ((Measure.measurePreserving_swap (μ := volume.restrict (Set.Ioo 0 T))
            (ν := volume.restrict (openBall2B d B))).integrable_comp_emb
            (MeasurableEquiv.prodComm).measurableEmbedding).mpr h1
          refine h2.congr (Eventually.of_forall fun ⟨t, x⟩ ↦ ?_)
          dsimp only [Function.comp_def, Prod.swap]; ring
        rw [integral_prod_symm _ hint_prod]
      rw [h_eq_ball, hprod_eq]
      refine setIntegral_congr_fun (measurableSet_openBall2B d B) fun x _ ↦ ?_
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
    simpa [smul_eq_mul, hfub] using hcyl_zero
  let b₀ : ContDiffBump (T / 2) := ⟨T / 8, T / 4, by positivity, by linarith⟩
  let ρ₀ : ℝ → ℝ := b₀.normed volume
  have hρ₀_cd : ContDiff ℝ ∞ ρ₀ := b₀.contDiff_normed
  have hρ₀_supp : tsupport ρ₀ ⊆ Set.Ioo 0 T := by
    rw [show tsupport ρ₀ = Metric.closedBall (T / 2) (T / 4) from b₀.tsupport_normed_eq,
      Real.closedBall_eq_Icc]
    exact Icc_subset_Ioo (by linarith) (by linarith)
  obtain ⟨φs, hφs_prop, hφs_dense⟩ := exists_countable_dense_testFunction_Ioo hT
  have hprim : ∀ n : ℕ, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ Set.Ioo 0 T ∧
      deriv ψ = fun t ↦ φs n t - (∫ s in Set.Ioo 0 T, φs n s) * ρ₀ t := by
    intro n
    have hφn_cs : HasCompactSupport (φs n) :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
        ((hφs_prop n).2.trans Ioo_subset_Icc_self)
    have hρ₀_cs : HasCompactSupport ρ₀ := b₀.hasCompactSupport_normed
    let g_n : ℝ → ℝ := fun t ↦ φs n t - (∫ s in Set.Ioo 0 T, φs n s) * ρ₀ t
    have hg_cd : ContDiff ℝ ∞ g_n := (hφs_prop n).1.sub (contDiff_const.mul hρ₀_cd)
    have hg_supp : tsupport g_n ⊆ Set.Ioo 0 T :=
      (tsupport_sub _ _).trans
        (union_subset (hφs_prop n).2 (tsupport_mul_subset_right.trans hρ₀_supp))
    have hg_int : ∫ t, g_n t = 0 := by
      have hi1 : Integrable (φs n) :=
        (hφs_prop n).1.continuous.integrable_of_hasCompactSupport hφn_cs
      have hi2 : Integrable ρ₀ := hρ₀_cd.continuous.integrable_of_hasCompactSupport hρ₀_cs
      have hset_eq : (∫ s in Set.Ioo 0 T, φs n s) = ∫ s, φs n s := by
        rw [← integral_indicator measurableSet_Ioo]
        congr 1; ext s
        by_cases hs : s ∈ Set.Ioo 0 T
        · simp [hs]
        · simp [hs, image_eq_zero_of_notMem_tsupport fun h ↦ hs ((hφs_prop n).2 h)]
      dsimp [g_n]
      rw [integral_sub hi1 (hi2.const_mul _), MeasureTheory.integral_const_mul, b₀.integral_normed,
        mul_one, hset_eq, sub_self]
    exact hg_cd.exists_contDiff_deriv_eq_of_integral_eq_zero hg_supp hg_int
  choose ψs hψs_cd hψs_supp hψs_deriv using hprim
  have hae_all : ∀ᵐ x ∂volume.restrict (openBall2B d B),
      ∀ n : ℕ, ∫ t in Set.Ioo 0 T, (deriv (ψs n) t * u (t, x) + ψs n t * ut (t, x)) = 0 :=
    ae_all_iff.mpr fun n ↦ hpair_zero (ψs n) (hψs_cd n) (hψs_supp n)
  filter_upwards [hslice_u, hslice_ut, hae_all] with x hux hutx hallx
  refine ⟨hux, hutx, ?_⟩
  have hux_int : IntegrableOn (fun t ↦ u (t, x)) (Set.Ioo 0 T) volume :=
    hux.integrable one_le_two
  have hutx_int : IntegrableOn (fun t ↦ ut (t, x)) (Set.Ioo 0 T) volume :=
    hutx.integrable one_le_two
  let w : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ut (s, x)
  have hw_weak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      w (fun t ↦ ut (t, x)) 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left hutx_int
  let f : ℝ → ℝ := fun t ↦ u (t, x) - w t
  have hf_loc : LocallyIntegrableOn f (Set.Ioo 0 T) volume :=
    hux_int.locallyIntegrableOn.sub hw_weak.locallyIntegrableOn
  have hf_int : IntegrableOn f (Set.Ioo 0 T) volume := by
    refine hux_int.sub ?_
    have hcont : ContinuousOn w (Set.Icc 0 T) := by
      have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hutx_int
      simpa [uIcc_of_le hT.le] using
        (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral'
          hi (c := 0) left_mem_uIcc).continuousOn
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hf_orth_ψ : ∀ n : ℕ, ∫ t in Set.Ioo 0 T, deriv (ψs n) t * f t = 0 := by
    intro n
    have hψn_cs : HasCompactSupport (ψs n) :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
        ((hψs_supp n).trans Ioo_subset_Icc_self)
    let tf_n : 𝓓(⟨Set.Ioo 0 T, isOpen_Ioo⟩, ℝ) := ⟨ψs n, hψs_cd n, hψn_cs, hψs_supp n⟩
    have hw_pair := hw_weak.integral_lineDeriv_smul_eq_neg_integral_smul tf_n
    have hl_eq : ∫ t, lineDeriv ℝ (tf_n : ℝ → ℝ) t 1 • w t =
        ∫ t in Set.Ioo 0 T, deriv (ψs n) t * w t := by
      rw [← integral_indicator measurableSet_Ioo]
      congr 1; ext t
      by_cases ht : t ∈ Set.Ioo 0 T
      · simp [tf_n, ht, smul_eq_mul]
      · simp [tf_n, ht,
          image_eq_zero_of_notMem_tsupport fun h ↦ ht ((hψs_supp n) (tsupport_deriv_subset h))]
    have hr_eq : ∫ t, (tf_n : ℝ → ℝ) t • ut (t, x) =
        ∫ t in Set.Ioo 0 T, ψs n t * ut (t, x) := by
      rw [← integral_indicator measurableSet_Ioo]
      congr 1; ext t
      by_cases ht : t ∈ Set.Ioo 0 T
      · simp [tf_n, ht, smul_eq_mul]
      · simp [tf_n, ht, image_eq_zero_of_notMem_tsupport fun h ↦ ht ((hψs_supp n) h)]
    rw [hl_eq, hr_eq] at hw_pair
    have hi1 : IntegrableOn (fun t ↦ deriv (ψs n) t * u (t, x)) (Set.Ioo 0 T) volume := by
      obtain ⟨M, hM⟩ := ((hψs_cd n).continuous_deriv (by simp)).bounded_above_of_compact_support
        hψn_cs.deriv
      exact hux_int.bdd_mul ((hψs_cd n).continuous_deriv (by simp)).aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hM t)
    have hi2 : IntegrableOn (fun t ↦ deriv (ψs n) t * w t) (Set.Ioo 0 T) volume := by
      obtain ⟨M, hM⟩ := ((hψs_cd n).continuous_deriv (by simp)).bounded_above_of_compact_support
        hψn_cs.deriv
      exact (hf_int.sub hux_int |>.neg.congr (Eventually.of_forall fun t ↦ by simp [f])).bdd_mul
        ((hψs_cd n).continuous_deriv (by simp)).aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hM t)
    have hi3 : IntegrableOn (fun t ↦ ψs n t * ut (t, x)) (Set.Ioo 0 T) volume := by
      obtain ⟨M, hM⟩ := (hψs_cd n).continuous.bounded_above_of_compact_support hψn_cs
      exact hutx_int.bdd_mul (hψs_cd n).continuous.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hM t)
    calc ∫ t in Set.Ioo 0 T, deriv (ψs n) t * f t
        = (∫ t in Set.Ioo 0 T, deriv (ψs n) t * u (t, x)) -
            ∫ t in Set.Ioo 0 T, deriv (ψs n) t * w t := by
          rw [← integral_sub hi1 hi2]
          exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by dsimp [f]; ring
      _ = ∫ t in Set.Ioo 0 T, (deriv (ψs n) t * u (t, x) + ψs n t * ut (t, x)) := by
          rw [hw_pair, sub_neg_eq_add, ← integral_add hi1 hi3]
      _ = 0 := hallx n
  let c₀ : ℝ := ∫ s in Set.Ioo 0 T, ρ₀ s * f s
  have hφn_orth : ∀ n : ℕ, ∫ t in Set.Ioo 0 T, φs n t * (f t - c₀) = 0 := by
    intro n
    have hφn_cs : HasCompactSupport (φs n) :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
        ((hφs_prop n).2.trans Ioo_subset_Icc_self)
    obtain ⟨Mφ, hMφ⟩ := (hφs_prop n).1.continuous.bounded_above_of_compact_support hφn_cs
    have hρ₀_cs : HasCompactSupport ρ₀ := b₀.hasCompactSupport_normed
    obtain ⟨Mρ, hMρ⟩ := hρ₀_cd.continuous.bounded_above_of_compact_support hρ₀_cs
    have hi_φf : IntegrableOn (fun t ↦ φs n t * f t) (Set.Ioo 0 T) volume :=
      hf_int.bdd_mul (hφs_prop n).1.continuous.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hMφ t)
    have hi_ρf : IntegrableOn (fun t ↦ ρ₀ t * f t) (Set.Ioo 0 T) volume :=
      hf_int.bdd_mul hρ₀_cd.continuous.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hMρ t)
    have hi_φc : IntegrableOn (fun t ↦ φs n t * c₀) (Set.Ioo 0 T) volume :=
      ((hφs_prop n).1.continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self).mul_const c₀
    have h0 := hf_orth_ψ n
    rw [hψs_deriv n] at h0
    have hsplit : (∫ t in Set.Ioo 0 T, (φs n t - (∫ s in Set.Ioo 0 T, φs n s) * ρ₀ t) * f t) =
        (∫ t in Set.Ioo 0 T, φs n t * f t) - (∫ s in Set.Ioo 0 T, φs n s) * c₀ := by
      simp_rw [sub_mul, mul_assoc]
      rw [integral_sub hi_φf (hi_ρf.const_mul _), integral_const_mul]
    rw [hsplit] at h0
    simp_rw [mul_sub]
    rw [integral_sub hi_φf hi_φc, integral_mul_const]
    exact h0
  have hg_orth : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ Set.Ioo 0 T →
      ∫ t in Set.Ioo 0 T, g t * (f t - c₀) = 0 := by
    intro g hg hgs
    have hfc_int : IntegrableOn (fun t ↦ f t - c₀) (Set.Ioo 0 T) volume :=
      hf_int.sub (integrableOn_const (by simp))
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    let M : ℝ := ∫ t in Set.Ioo 0 T, |f t - c₀|
    have hM0 : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
    obtain ⟨n, hn⟩ := hφs_dense g hg hgs (ε / (M + 1)) (by positivity)
    have hφn_cs : HasCompactSupport (φs n) :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
        ((hφs_prop n).2.trans Ioo_subset_Icc_self)
    have hg_cs : HasCompactSupport g :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hgs.trans Ioo_subset_Icc_self)
    obtain ⟨Mφ, hMφ⟩ := (hφs_prop n).1.continuous.bounded_above_of_compact_support hφn_cs
    obtain ⟨Mg, hMg⟩ := hg.continuous.bounded_above_of_compact_support hg_cs
    have hi1 : IntegrableOn (fun t ↦ φs n t * (f t - c₀)) (Set.Ioo 0 T) volume :=
      hfc_int.bdd_mul (hφs_prop n).1.continuous.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hMφ t)
    have hi2 : IntegrableOn (fun t ↦ g t * (f t - c₀)) (Set.Ioo 0 T) volume :=
      hfc_int.bdd_mul hg.continuous.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hMg t)
    rw [Real.dist_eq, sub_zero]
    calc |∫ t in Set.Ioo 0 T, g t * (f t - c₀)|
        = |∫ t in Set.Ioo 0 T, (g t * (f t - c₀) - φs n t * (f t - c₀))| := by
          rw [integral_sub hi2 hi1, hφn_orth n, sub_zero]
      _ ≤ ∫ t in Set.Ioo 0 T, |g t * (f t - c₀) - φs n t * (f t - c₀)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioo 0 T, (ε / (M + 1)) * |f t - c₀| := by
          refine setIntegral_mono_on (hi2.sub hi1).abs
            (hfc_int.norm.const_mul _) measurableSet_Ioo fun t ht ↦ ?_
          rw [show g t * (f t - c₀) - φs n t * (f t - c₀) = -(φs n t - g t) * (f t - c₀) by ring,
            abs_mul, abs_neg]
          exact mul_le_mul_of_nonneg_right (hn t ht) (abs_nonneg _)
      _ = (ε / (M + 1)) * M := integral_const_mul _ _
      _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
  have hf_const : ∃ c : ℝ, f =ᵐ[volume.restrict (Set.Ioo 0 T)] fun _ ↦ c := by
    refine hf_loc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero fun ψ hψ hψs ↦ ?_
    have hψ_cs : HasCompactSupport ψ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans Ioo_subset_Icc_self)
    have hψd_cd : ContDiff ℝ ∞ (deriv ψ) := (hψ.of_le (by simp)).deriv'
    have hψd_supp : tsupport (deriv ψ) ⊆ Set.Ioo 0 T :=
      (tsupport_deriv_subset (f := ψ)).trans hψs
    have h1 := hg_orth (deriv ψ) hψd_cd hψd_supp
    have h2 : ∫ t in Set.Ioo 0 T, deriv ψ t * c₀ = 0 := by
      rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hT.le,
        intervalIntegral.integral_deriv_eq_sub
          (fun t _ ↦ (hψ.differentiable (by simp)) t)
          ((hψ.continuous_deriv (by simp)).intervalIntegrable 0 T)]
      have h0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hψs h).1.ne rfl
      have hT0 : ψ T = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hψs h).2.ne rfl
      simp [h0, hT0]
    have hi1 : IntegrableOn (fun t ↦ deriv ψ t * f t) (Set.Ioo 0 T) volume := by
      obtain ⟨M, hM⟩ := (hψ.continuous_deriv (by simp)).bounded_above_of_compact_support hψ_cs.deriv
      exact hf_int.bdd_mul (hψ.continuous_deriv (by simp)).aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hM t)
    have hi2 : IntegrableOn (fun t ↦ deriv ψ t * c₀) (Set.Ioo 0 T) volume :=
      ((hψ.continuous_deriv (by simp)).integrableOn_Icc.mono_set Ioo_subset_Icc_self).mul_const c₀
    have h3 : ∫ t in Set.Ioo 0 T, deriv ψ t * f t = 0 := by
      have heq := h1
      simp_rw [mul_sub] at heq
      rw [integral_sub hi1 hi2] at heq
      linarith [heq, h2]
    rw [← h3, ← integral_indicator measurableSet_Ioo]
    congr 1; ext t
    by_cases ht : t ∈ Set.Ioo 0 T
    · simp [ht, smul_eq_mul]
    · simp [ht, image_eq_zero_of_notMem_tsupport fun h ↦ ht (hψd_supp h)]
  obtain ⟨c, hc⟩ := hf_const
  refine (TauCeti.hasWeakLineDerivOn_Ioo_iff_exists_ae_eq_add_intervalIntegral
    hutx_int.locallyIntegrableOn ⟨half_pos hT, half_lt_self hT⟩).mpr
    ⟨c + ∫ s in (0 : ℝ)..(T / 2), ut (s, x), ?_⟩
  have hint_ut : IntervalIntegrable (fun s ↦ ut (s, x)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hutx_int
  filter_upwards [hc, ae_restrict_mem measurableSet_Ioo] with t hct ht
  have hft : u (t, x) = c + w t := sub_eq_iff_eq_add.mp hct
  rw [hft, add_assoc]
  congr 1
  dsimp [w]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hint_ut.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (uIcc_of_le hT.le ▸ ⟨(half_pos hT).le, (half_lt_self hT).le⟩)))
    (hint_ut.mono_set (uIcc_subset_uIcc
      (uIcc_of_le hT.le ▸ ⟨(half_pos hT).le, (half_lt_self hT).le⟩)
      (uIcc_of_le hT.le ▸ Ioo_subset_Icc_self ht)))).symm

end TemporalSliceIBP

end Papers.arxiv_2110_00729

end
