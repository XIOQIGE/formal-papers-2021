module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Leng, Xiaochuan Tian, Leszek Demkowicz,
   Hector Gomez, John T. Foster, "A Petrov-Galerkin method for nonlocal convection-dominated
   diffusion problems", arXiv:2107.07080v1, https://arxiv.org/abs/2107.07080v1, DOI:
   https://doi.org/10.1016/j.jcp.2021.110919. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.MinimalResidual
public import Papers.arxiv_2107_07080.OperatorLifts

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2107_07080.Adjoints

/-!
# Weak Formulation and Velocity-Stencil Assumptions

This module formalizes the velocity-stencil regimes, volume-ratio identities, and continuous weak
bilinear forms for the nonlocal convection-dominated diffusion model of `arXiv:2107.07080v1` under
standard Lean axioms:

1. **Central and hemispherical upwind velocity stencils (`IsCentralVelocity`,
   `IsHemisphericalUpwindVelocity`)**: admissibility as `IsInfluenceRegion`, $L^\infty$ velocity
   regularity, exact ball and hemisphere volume ratios (`IsCentralVelocity.volume_ratio_eq_one`,
   `volume_hemisphere_div_ball_eq_half`), and exact vanishing of the nonlocal divergence for any
   constant velocity under the hemispherical upwind stencil
   (`nlDivergence_hemispherical_const_eq_zero`, `isHemisphericalUpwindVelocity_of_const`).
2. **Continuous weak bilinear forms (`confusionBilin`, `divConfusionBilin`)**: bounded bilinear
   forms on `NonlocalPDE.NonlocalEnergySpace` for both the gradient-convection formulation
   $\varepsilon a(u, v) + (\mathbf{b} \cdot \mathcal{G}_\delta u, v)_{L^2(\Omega)}$ and the
   divergence-convection formulation
   $\varepsilon a(u, v) + (\mathcal{D}_\delta(\mathbf{b} u), v)_{L^2(\Omega)}$, linked by nonlocal
   integration by parts (`divConfusionBilin_eq_sub_convect`).

## Main declarations

* `Papers.arxiv_2107_07080.IsCentralVelocity`,
  `Papers.arxiv_2107_07080.IsCentralVelocity.isInfluenceRegion`,
  `Papers.arxiv_2107_07080.IsCentralVelocity.memLp_top`,
  `Papers.arxiv_2107_07080.IsCentralVelocity.volume_ratio_eq_one`.
* `Papers.arxiv_2107_07080.IsHemisphericalUpwindVelocity`,
  `Papers.arxiv_2107_07080.IsHemisphericalUpwindVelocity.isInfluenceRegion`,
  `Papers.arxiv_2107_07080.volume_hemisphere_div_ball_eq_half`,
  `Papers.arxiv_2107_07080.nlDivergence_hemispherical_const_eq_zero`,
  `Papers.arxiv_2107_07080.isHemisphericalUpwindVelocity_of_const`.
* `Papers.arxiv_2107_07080.confusionBilin`, `Papers.arxiv_2107_07080.confusionBilin_apply`,
  `Papers.arxiv_2107_07080.divConfusionBilin`,
  `Papers.arxiv_2107_07080.divConfusionBilin_apply`,
  `Papers.arxiv_2107_07080.divConfusionBilin_eq_sub_convect`.

## Source correspondence

* `main.tex` (`arXiv:2107.07080v1`, Section 3.1–3.3, lines 284–480):
  - Equation (14): `IsCentralVelocity.volume_ratio_eq_one`,
    `volume_hemisphere_div_ball_eq_half`, `IsHemisphericalUpwindVelocity.volume_ratio_eq_half`.
  - Equation (20) (Remark at lines 328–335): `divConfusionBilin`,
    `divConfusionBilin_apply`, `divConfusionBilin_eq_sub_convect`.
  - Equations (24) and (25): `confusionBilin`,
    `confusionBilin_apply`, `confusionBilin_eq_neg_nlDiffusion_add_convect`.
  - Assumption 3.2: `IsCentralVelocity`, `IsCentralVelocity.isInfluenceRegion`,
    `IsCentralVelocity.memLp_top`.
  - Assumption 3.3, Equations (26) and (27) (and Remark at lines 458–478):
    `IsHemisphericalUpwindVelocity`, `IsHemisphericalUpwindVelocity.isInfluenceRegion`,
    `nlDivergence_hemispherical_const_eq_zero`, `isHemisphericalUpwindVelocity_of_const`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_07080

open _root_.MeasureTheory Set NonlocalPDE ContinuousLinearMap Module
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Central and Hemispherical Upwind Velocity-Stencil Regimes -/

section CentralPredicate

variable {E : Type*} [NormedAddCommGroup E]

/-- Central velocity-stencil regime: spatially constant velocity field
$\mathbf{b} \equiv \mathbf{b}_0 \in E$ paired with the full spherical influence region
$\mathcal{H}_\delta(x) = B_\delta(x)$. -/
def IsCentralVelocity (δ : ℝ) (H : E → Set E) (b : E → E) : Prop :=
  (∃ b₀ : E, b = fun _ ↦ b₀) ∧ ∀ x, H x = Metric.ball x δ

/-- Definitional formula for `IsCentralVelocity`. -/
lemma isCentralVelocity_def (δ : ℝ) (H : E → Set E) (b : E → E) :
    IsCentralVelocity δ H b = ((∃ b₀ : E, b = fun _ ↦ b₀) ∧ ∀ x, H x = Metric.ball x δ) := by
  rfl

/-- Equivalence characterization of `IsCentralVelocity`. -/
@[simp, grind =]
lemma isCentralVelocity_iff {δ : ℝ} {H : E → Set E} {b : E → E} :
    IsCentralVelocity δ H b ↔ (∃ b₀ : E, b = fun _ ↦ b₀) ∧ ∀ x, H x = Metric.ball x δ := by
  rfl

/-- Full-ball stencil identity $\mathcal{H}_\delta(x) = B_\delta(x)$ under `IsCentralVelocity`. -/
theorem IsCentralVelocity.stencil_eq {δ : ℝ} {H : E → Set E} {b : E → E}
    (h : IsCentralVelocity δ H b) (x : E) : H x = Metric.ball x δ :=
  h.2 x

end CentralPredicate

section VelocityAssumptions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every central velocity-stencil configuration defines an admissible `IsInfluenceRegion`. -/
theorem IsCentralVelocity.isInfluenceRegion {δ : ℝ} {H : E → Set E} {b : E → E}
    (h : IsCentralVelocity δ H b) : IsInfluenceRegion δ H := by
  rw [isInfluenceRegion_iff]
  refine ⟨fun x ↦ (h.2 x).subset,
    fun x ↦ (h.2 x) ▸ Metric.isOpen_ball.measurableSet.nullMeasurableSet,
    fun x ↦ ?_, ?_⟩
  · have heq : {y : E | x ∈ H y} = Metric.ball x δ := by
      ext y; rw [Set.mem_ofPred_eq, h.2 y, Metric.mem_ball, Metric.mem_ball, dist_comm]
    rw [heq]; exact Metric.isOpen_ball.measurableSet.nullMeasurableSet
  · have heq : {p : E × E | p.2 ∈ H p.1} = {p : E × E | dist p.2 p.1 < δ} := by
      ext p; simp [h.2 p.1, Metric.mem_ball]
    rw [heq]
    exact (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
      |>.nullMeasurableSet

/-- Every spatially constant velocity field satisfying `IsCentralVelocity` belongs to
$L^\infty(E; E)$. -/
theorem IsCentralVelocity.memLp_top {δ : ℝ} {H : E → Set E} {b : E → E}
    (h : IsCentralVelocity δ H b) : MemLp b ⊤ volume := by
  rcases h.1 with ⟨b₀, rfl⟩
  exact memLp_top_of_bound aestronglyMeasurable_const ‖b₀‖
    (Filter.Eventually.of_forall fun _ ↦ le_rfl)

/-- Under `IsCentralVelocity`, the influence-region volume ratio
$|\mathcal{H}_\delta(x)| / |B_\delta(x)|$ equals $1$ at every point $x \in E$. -/
theorem IsCentralVelocity.volume_ratio_eq_one {δ : ℝ} (hδ : 0 < δ)
    {H : E → Set E} {b : E → E} (h : IsCentralVelocity δ H b) (x : E) :
    volume.real (H x) / volume.real (Metric.ball x δ) = 1 := by
  rw [h.2 x]
  have hpos : 0 < volume.real (Metric.ball x δ) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x hδ).ne' measure_ball_lt_top.ne
  exact div_self hpos.ne'

/-- Hemispherical upwind velocity-stencil regime: $\mathbf{b} \in L^\infty(E; E)$,
$\mathcal{H}_\delta(x) = \{y \in B_\delta(x) : -\langle \mathbf{b}(x), y - x \rangle > 0\}$,
and $-\mathcal{D}_\delta(\mathbf{b}) \ge 0$ almost everywhere on $\Omega$. -/
def IsHemisphericalUpwindVelocity (Ω : Set E) (γ_conv : ℝ → ℝ) (δ : ℝ)
    (H : E → Set E) (b : E → E) : Prop :=
  MemLp b ⊤ volume ∧ (∀ x, H x = {y ∈ Metric.ball x δ | 0 < -⟪b x, y - x⟫_ℝ}) ∧
    ∀ᵐ x ∂volume.restrict Ω, nlDivergence γ_conv δ H b x ≤ 0

/-- Definitional formula for `IsHemisphericalUpwindVelocity`. -/
lemma isHemisphericalUpwindVelocity_def (Ω : Set E) (γ_conv : ℝ → ℝ) (δ : ℝ)
    (H : E → Set E) (b : E → E) :
    IsHemisphericalUpwindVelocity Ω γ_conv δ H b =
      (MemLp b ⊤ volume ∧ (∀ x, H x = {y ∈ Metric.ball x δ | 0 < -⟪b x, y - x⟫_ℝ}) ∧
        ∀ᵐ x ∂volume.restrict Ω, nlDivergence γ_conv δ H b x ≤ 0) := by rfl

/-- Equivalence characterization of `IsHemisphericalUpwindVelocity`. -/
@[simp, grind =]
lemma isHemisphericalUpwindVelocity_iff {Ω : Set E} {γ_conv : ℝ → ℝ} {δ : ℝ}
    {H : E → Set E} {b : E → E} :
    IsHemisphericalUpwindVelocity Ω γ_conv δ H b ↔
      MemLp b ⊤ volume ∧ (∀ x, H x = {y ∈ Metric.ball x δ | 0 < -⟪b x, y - x⟫_ℝ}) ∧
        ∀ᵐ x ∂volume.restrict Ω, nlDivergence γ_conv δ H b x ≤ 0 := by rfl

/-- Velocity $L^\infty(E; E)$ regularity under `IsHemisphericalUpwindVelocity`. -/
theorem IsHemisphericalUpwindVelocity.memLp_top {Ω : Set E} {γ_conv : ℝ → ℝ} {δ : ℝ}
    {H : E → Set E} {b : E → E} (h : IsHemisphericalUpwindVelocity Ω γ_conv δ H b) :
    MemLp b ⊤ volume := h.1

/-- Upwind hemisphere identity under `IsHemisphericalUpwindVelocity`. -/
theorem IsHemisphericalUpwindVelocity.stencil_eq {Ω : Set E} {γ_conv : ℝ → ℝ} {δ : ℝ}
    {H : E → Set E} {b : E → E} (h : IsHemisphericalUpwindVelocity Ω γ_conv δ H b) (x : E) :
    H x = {y ∈ Metric.ball x δ | 0 < -⟪b x, y - x⟫_ℝ} := h.2.1 x

/-- Almost-everywhere nonpositivity of $\mathcal{D}_\delta(\mathbf{b})$ on $\Omega$ under
`IsHemisphericalUpwindVelocity`. -/
theorem IsHemisphericalUpwindVelocity.nlDivergence_nonpos {Ω : Set E} {γ_conv : ℝ → ℝ} {δ : ℝ}
    {H : E → Set E} {b : E → E} (h : IsHemisphericalUpwindVelocity Ω γ_conv δ H b) :
    ∀ᵐ x ∂volume.restrict Ω, nlDivergence γ_conv δ H b x ≤ 0 := h.2.2

/-- Every hemispherical upwind velocity-stencil configuration defines an admissible
`IsInfluenceRegion`. -/
theorem IsHemisphericalUpwindVelocity.isInfluenceRegion {Ω : Set E} {γ_conv : ℝ → ℝ} {δ : ℝ}
    {H : E → Set E} {b : E → E} (h : IsHemisphericalUpwindVelocity Ω γ_conv δ H b) :
    IsInfluenceRegion δ H := by
  rw [isInfluenceRegion_iff]
  refine ⟨fun x _ hy ↦ (h.2.1 x ▸ hy).1, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · have heq : H x = Metric.ball x δ ∩ {y : E | 0 < -⟪b x, y - x⟫_ℝ} := by
      ext y; simp [h.2.1 x]
    rw [heq]
    have hcont : Continuous (fun y : E ↦ -⟪b x, y - x⟫_ℝ) :=
      ((innerSL ℝ (b x)).continuous.comp (continuous_id.sub continuous_const)).neg
    exact (Metric.isOpen_ball.inter (isOpen_lt continuous_const hcont)).measurableSet
      |>.nullMeasurableSet
  · have heq : {y : E | x ∈ H y} = Metric.ball x δ ∩ {y : E | 0 < -⟪b y, x - y⟫_ℝ} := by
      ext y; simp [h.2.1 y, Metric.mem_ball, dist_comm]
    rw [heq]
    have haesm : AEStronglyMeasurable (fun y : E ↦ -⟪b y, x - y⟫_ℝ) volume :=
      (h.1.aestronglyMeasurable.inner
        (continuous_const.sub continuous_id).aestronglyMeasurable).neg
    exact Metric.isOpen_ball.measurableSet.nullMeasurableSet.inter
      (nullMeasurableSet_lt aemeasurable_const haesm.aemeasurable)
  · have heq : {p : E × E | p.2 ∈ H p.1} =
        {p : E × E | dist p.2 p.1 < δ} ∩ {p : E × E | 0 < -⟪b p.1, p.2 - p.1⟫_ℝ} := by
      ext p; simp [h.2.1 p.1, Metric.mem_ball]
    rw [heq]
    have haesm : AEStronglyMeasurable (fun p : E × E ↦ -⟪b p.1, p.2 - p.1⟫_ℝ)
        (volume.prod volume) :=
      ((h.1.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).inner
        (continuous_snd.sub continuous_fst).aestronglyMeasurable).neg
    exact (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
      |>.nullMeasurableSet.inter (nullMeasurableSet_lt aemeasurable_const haesm.aemeasurable)

/-- Exact hemisphere-to-ball volume ratio: for any horizon $\delta > 0$, center $x \in E$, and
nonzero vector $\mathbf{b}_0 \neq 0$, the open upwind hemisphere
$\{y \in B_\delta(x) : -\langle \mathbf{b}_0, y - x \rangle > 0\}$ has half the Lebesgue measure
of $B_\delta(x)$. -/
theorem volume_hemisphere_div_ball_eq_half {δ : ℝ} (hδ : 0 < δ) {b₀ : E} (hb₀ : b₀ ≠ 0)
    (x : E) :
    volume.real {y ∈ Metric.ball x δ | 0 < -⟪b₀, y - x⟫_ℝ} /
      volume.real (Metric.ball x δ) = 1 / 2 := by
  have _ : Nontrivial E := ⟨⟨b₀, 0, hb₀⟩⟩
  let Hpos : Set E := {s ∈ Metric.ball (0 : E) δ | 0 < -⟪b₀, s⟫_ℝ}
  let Hneg : Set E := {s ∈ Metric.ball (0 : E) δ | 0 < ⟪b₀, s⟫_ℝ}
  have hHneg_meas : MeasurableSet Hneg := by
    have heq : Hneg = Metric.ball (0 : E) δ ∩ {s : E | 0 < ⟪b₀, s⟫_ℝ} := by ext s; simp [Hneg]
    rw [heq]
    exact Metric.isOpen_ball.inter
      (isOpen_lt continuous_const (innerSL ℝ b₀).continuous) |>.measurableSet
  have hshift_H : {y ∈ Metric.ball x δ | 0 < -⟪b₀, y - x⟫_ℝ} =
      (fun y : E ↦ y + (-x)) ⁻¹' Hpos := by
    ext y; simp [Hpos, Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]
  have hshift_B : Metric.ball x δ = (fun y : E ↦ y + (-x)) ⁻¹' Metric.ball (0 : E) δ := by
    ext y; simp [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]
  have hvol_H : volume.real {y ∈ Metric.ball x δ | 0 < -⟪b₀, y - x⟫_ℝ} = volume.real Hpos := by
    rw [measureReal_def, measureReal_def, hshift_H, measure_preimage_add_right]
  have hvol_B : volume.real (Metric.ball x δ) = volume.real (Metric.ball (0 : E) δ) := by
    rw [measureReal_def, measureReal_def, hshift_B, measure_preimage_add_right]
  rw [hvol_H, hvol_B]
  let P : Submodule ℝ E := (ℝ ∙ b₀)ᗮ
  have hP_ne : P ≠ ⊤ := by
    intro htop
    have hmem : b₀ ∈ P := htop ▸ Submodule.mem_top
    exact hb₀ (inner_self_eq_zero.mp (hmem b₀ (Submodule.mem_span_singleton_self b₀)))
  have hP_vol : volume (P : Set E) = 0 := Measure.addHaar_submodule volume P hP_ne
  have hneg_pre : Hneg = Neg.neg ⁻¹' Hpos := by
    ext s; simp [Hpos, Hneg, Metric.mem_ball, inner_neg_right]
  have hvol_eq : volume Hneg = volume Hpos := by
    rw [hneg_pre, Measure.measure_preimage_neg]
  have hdisj : Disjoint Hpos Hneg :=
    Set.disjoint_left.mpr fun s hs1 hs2 ↦ by linarith [hs1.2, hs2.2]
  have hsub1 : Hpos ∪ Hneg ⊆ Metric.ball (0 : E) δ := by
    rintro s (hs | hs) <;> exact hs.1
  have hsub2 : Metric.ball (0 : E) δ ⊆ (Hpos ∪ Hneg) ∪ (P : Set E) := fun s hs ↦ by
    rcases lt_trichotomy ⟪b₀, s⟫_ℝ 0 with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨hs, neg_pos.mpr hlt⟩)
    · exact Or.inr (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr heq)
    · exact Or.inl (Or.inr ⟨hs, hgt⟩)
  have hball_vol : volume (Metric.ball (0 : E) δ) = volume Hpos + volume Hpos := by
    have hle1 : volume (Hpos ∪ Hneg) ≤ volume (Metric.ball (0 : E) δ) := measure_mono hsub1
    have hle2 : volume (Metric.ball (0 : E) δ) ≤ volume (Hpos ∪ Hneg) := by
      calc volume (Metric.ball (0 : E) δ)
          ≤ volume ((Hpos ∪ Hneg) ∪ (P : Set E)) := measure_mono hsub2
        _ ≤ volume (Hpos ∪ Hneg) + volume (P : Set E) := measure_union_le _ _
        _ = volume (Hpos ∪ Hneg) := by rw [hP_vol, add_zero]
    rw [le_antisymm hle2 hle1, measure_union hdisj hHneg_meas, hvol_eq]
  have hHpos_fin : volume Hpos ≠ ⊤ :=
    ((measure_mono (s := Hpos) fun _ hs ↦ hs.1).trans_lt measure_ball_lt_top).ne
  have hsum_real : volume.real (Metric.ball (0 : E) δ) = 2 * volume.real Hpos := by
    rw [measureReal_def, measureReal_def, hball_vol, ENNReal.toReal_add hHpos_fin hHpos_fin]
    ring
  have hB_pos : 0 < volume.real (Metric.ball (0 : E) δ) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) hδ).ne' measure_ball_lt_top.ne
  rw [div_eq_iff hB_pos.ne']
  linarith

/-- Under `IsHemisphericalUpwindVelocity`, at every point $x \in E$ with $\mathbf{b}(x) \neq 0$,
the influence-region volume ratio $|\mathcal{H}_\delta(x)| / |B_\delta(x)|$ equals $1 / 2$. -/
theorem IsHemisphericalUpwindVelocity.volume_ratio_eq_half {Ω : Set E} {γ_conv : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) {H : E → Set E} {b : E → E}
    (h : IsHemisphericalUpwindVelocity Ω γ_conv δ H b) {x : E} (hbx : b x ≠ 0) :
    volume.real (H x) / volume.real (Metric.ball x δ) = 1 / 2 := by
  rw [h.2.1 x]
  exact volume_hemisphere_div_ball_eq_half hδ hbx x

/-- Constant-velocity divergence cancellation: for any constant velocity $\mathbf{b} \equiv
\mathbf{b}_0$ paired with the hemispherical upwind stencil
$\mathcal{H}_\delta(x) = \{y \in B_\delta(x) : -\langle \mathbf{b}_0, y - x \rangle > 0\}$,
the nonlocal divergence $\mathcal{D}_\delta(\mathbf{b})(x)$ vanishes identically for all
$x \in E$. -/
theorem nlDivergence_hemispherical_const_eq_zero {γ_conv : ℝ → ℝ} {δ : ℝ} {H : E → Set E}
    (b₀ : E) (hH : ∀ x, H x = {y ∈ Metric.ball x δ | 0 < -⟪b₀, y - x⟫_ℝ}) (x : E) :
    nlDivergence γ_conv δ H (fun _ ↦ b₀) x = 0 := by
  rw [nlDivergence_def]
  by_cases hb0 : b₀ = 0
  · subst hb0
    have heq : (fun y ↦ ⟪(H x).indicator (fun _ ↦ (0 : E)) y +
        (H y).indicator (fun _ ↦ (0 : E)) x, unitVec (y - x)⟫_ℝ *
        nonlocalConvKernelScaled E γ_conv δ ‖y - x‖) = fun _ ↦ 0 := by
      ext y; simp
    rw [heq, integral_zero]
  · let P : Submodule ℝ E := (ℝ ∙ b₀)ᗮ
    have hP_ne : P ≠ ⊤ := by
      intro htop
      have hmem : b₀ ∈ P := htop ▸ Submodule.mem_top
      have h0 : ⟪b₀, b₀⟫_ℝ = 0 := hmem b₀ (Submodule.mem_span_singleton_self b₀)
      exact hb0 (inner_self_eq_zero.mp h0)
    have hP_vol : volume (P : Set E) = 0 := Measure.addHaar_submodule volume P hP_ne
    have hplane_vol : volume {y : E | ⟪b₀, y - x⟫_ℝ = 0} = 0 := by
      have heq : {y : E | ⟪b₀, y - x⟫_ℝ = 0} = (fun y : E ↦ y + (-x)) ⁻¹' (P : Set E) := by
        ext y
        simp [P, Submodule.mem_orthogonal_singleton_iff_inner_right, sub_eq_add_neg]
      rw [heq, measure_preimage_add_right, hP_vol]
    have hae_ne : ∀ᵐ y ∂volume, ⟪b₀, y - x⟫_ℝ ≠ 0 := by
      rwa [ae_iff, show {a | ¬⟪b₀, a - x⟫_ℝ ≠ 0} = {y : E | ⟪b₀, y - x⟫_ℝ = 0} by
        ext y; simp]
    let φ : E → ℝ := fun s ↦ ⟪b₀, unitVec s⟫_ℝ * nonlocalConvKernelScaled E γ_conv δ ‖s‖
    have hcongr : (fun y ↦ ⟪(H x).indicator (fun _ ↦ b₀) y +
          (H y).indicator (fun _ ↦ b₀) x, unitVec (y - x)⟫_ℝ *
          nonlocalConvKernelScaled E γ_conv δ ‖y - x‖) =ᵐ[volume]
        fun y ↦ (Metric.ball x δ).indicator (fun z ↦ φ (z - x)) y := by
      filter_upwards [hae_ne] with y hy0
      by_cases hyb : y ∈ Metric.ball x δ
      · have hxb : x ∈ Metric.ball y δ := by rwa [Metric.mem_ball, dist_comm, ← Metric.mem_ball]
        have hneg : -⟪b₀, x - y⟫_ℝ = ⟪b₀, y - x⟫_ℝ := by
          rw [← neg_sub y x, inner_neg_right, neg_neg]
        rcases lt_or_gt_of_ne hy0 with hlt | hgt
        · have hy1 : y ∈ H x := by rw [hH x]; exact ⟨hyb, by linarith⟩
          have hy2 : x ∉ H y := by rw [hH y]; intro h; linarith [h.2, hneg]
          rw [Set.indicator_of_mem hyb, Set.indicator_of_mem hy1,
            Set.indicator_of_notMem hy2, add_zero]
        · have hy1 : y ∉ H x := by rw [hH x]; intro h; linarith [h.2]
          have hy2 : x ∈ H y := by rw [hH y]; exact ⟨hxb, by linarith [hneg]⟩
          rw [Set.indicator_of_mem hyb, Set.indicator_of_notMem hy1,
            Set.indicator_of_mem hy2, zero_add]
      · have hxb : x ∉ Metric.ball y δ := fun h ↦ hyb (by rwa [Metric.mem_ball, dist_comm])
        have hy1 : y ∉ H x := fun h ↦ hyb (hH x ▸ h).1
        have hy2 : x ∉ H y := fun h ↦ hxb (hH y ▸ h).1
        simp [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy2,
          Set.indicator_of_notMem hyb]
    rw [integral_congr_ae hcongr]
    have hind : (fun y : E ↦ (Metric.ball x δ).indicator (fun z ↦ φ (z - x)) y) =
        fun y : E ↦ (Metric.ball (0 : E) δ).indicator φ (y - x) := by
      ext y; by_cases hy : y ∈ Metric.ball x δ
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem
          (by simpa [Metric.mem_ball, dist_eq_norm] using hy)]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem
          (by simpa [Metric.mem_ball, dist_eq_norm] using hy)]
    rw [hind]
    have hshift : ∫ y, (Metric.ball (0 : E) δ).indicator φ (y - x) =
        ∫ s, (Metric.ball (0 : E) δ).indicator φ s := by
      simpa [sub_eq_add_neg] using integral_add_right_eq_self (μ := (volume : Measure E))
        (fun s ↦ (Metric.ball (0 : E) δ).indicator φ s) (-x)
    rw [hshift]
    have hneg : ∫ s, (Metric.ball (0 : E) δ).indicator φ s =
        -(∫ s, (Metric.ball (0 : E) δ).indicator φ s) := by
      conv_lhs => rw [← integral_neg_eq_self (μ := (volume : Measure E))
        (fun s ↦ (Metric.ball (0 : E) δ).indicator φ s)]
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only
      by_cases hs : s ∈ Metric.ball (0 : E) δ
      · have hns : -s ∈ Metric.ball (0 : E) δ := by simpa [Metric.mem_ball] using hs
        rw [Set.indicator_of_mem hns, Set.indicator_of_mem hs]
        dsimp only [φ]; rw [unitVec_neg, norm_neg, inner_neg_right]; ring
      · have hns : -s ∉ Metric.ball (0 : E) δ := by simpa [Metric.mem_ball] using hs
        rw [Set.indicator_of_notMem hns, Set.indicator_of_notMem hs, neg_zero]
    linarith

/-- Every spatially constant velocity field equipped with the hemispherical upwind stencil
automatically satisfies `IsHemisphericalUpwindVelocity`. -/
theorem isHemisphericalUpwindVelocity_of_const (Ω : Set E) (γ_conv : ℝ → ℝ) {δ : ℝ}
    {H : E → Set E} (b₀ : E) (hH : ∀ x, H x = {y ∈ Metric.ball x δ | 0 < -⟪b₀, y - x⟫_ℝ}) :
    IsHemisphericalUpwindVelocity Ω γ_conv δ H (fun _ ↦ b₀) :=
  ⟨memLp_top_of_bound aestronglyMeasurable_const ‖b₀‖
      (Filter.Eventually.of_forall fun _ ↦ le_rfl),
    hH, Filter.Eventually.of_forall fun x ↦
      (nlDivergence_hemispherical_const_eq_zero b₀ hH x).le⟩

end VelocityAssumptions

/-! ### 2. Continuous Weak Bilinear Forms -/

section BilinearForm

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  (Ω : Set E) (δ η : ℝ) (γ_conv γ_diff : ℝ → ℝ) (H : E → Set E) (b : E → E)
  [Fact (MeasurableSet Ω)] [Fact (Bornology.IsBounded Ω)] [Fact (0 < δ)]
  [Fact (IsNonlocalDiffKernel E γ_diff)]

/-- Continuous bilinear form $b(u, v) = \varepsilon a(u, v) + (\mathbf{b} \cdot
\mathcal{G}_\delta u, v)_{L^2(\Omega)}$ for the nonlocal convection-diffusion problem on
$S_\delta(\Omega) \times S_\delta(\Omega)$. -/
def confusionBilin (hη : 0 < η) (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hH : IsInfluenceRegion δ H) (hb : MemLp b ⊤ volume) (ε : ℝ) :
    NonlocalEnergySpace E Ω δ γ_diff →L[ℝ] NonlocalEnergySpace E Ω δ γ_diff →L[ℝ] ℝ :=
  ε • realInnerForm (NonlocalEnergySpace E Ω δ γ_diff) +
    (realInnerForm (Lp ℝ 2 (volume.restrict Ω))).bilinearComp
      (nlConvectCLM E Ω δ η γ_conv γ_diff H b hη hrel hH hb)
      (NonlocalEnergySpace.toL2OmegaCLM E Ω δ γ_diff)

/-- Definitional formula for `confusionBilin`. -/
lemma confusionBilin_def (hη : 0 < η) (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hH : IsInfluenceRegion δ H) (hb : MemLp b ⊤ volume) (ε : ℝ) :
    confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hH hb ε =
      ε • realInnerForm (NonlocalEnergySpace E Ω δ γ_diff) +
        (realInnerForm (Lp ℝ 2 (volume.restrict Ω))).bilinearComp
          (nlConvectCLM E Ω δ η γ_conv γ_diff H b hη hrel hH hb)
          (NonlocalEnergySpace.toL2OmegaCLM E Ω δ γ_diff) := by rfl

/-- Evaluation of `confusionBilin u v` as
$\varepsilon \mathcal{E}_{\delta,\gamma}(u, v) +
(\mathbf{b} \cdot \mathcal{G}_\delta u, v)_{L^2(\Omega)}$. -/
@[simp, grind =]
theorem confusionBilin_apply (hη : 0 < η) (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hH : IsInfluenceRegion δ H) (hb : MemLp b ⊤ volume) (ε : ℝ)
    (u v : NonlocalEnergySpace E Ω δ γ_diff) :
    confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hH hb ε u v =
      ε * nonlocalEnergyForm u v + ∫ x in Ω, nlConvectField γ_conv δ H b u.toLp x * v.toLp x := by
  rw [confusionBilin_def]
  simp only [add_apply, smul_apply, smul_eq_mul, realInnerForm_apply, bilinearComp_apply,
    NonlocalEnergySpace.inner_eq_nonlocalEnergyForm]
  congr 1; rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [nlConvectCLM_ae E Ω δ η γ_conv γ_diff H b hη hrel hH hb u,
    NonlocalEnergySpace.toL2OmegaCLM_ae E Ω δ γ_diff v] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Pointwise operator representation of `confusionBilin` via $(-\mathcal{L}_\delta u, v)$:
$b(u, v) = -\varepsilon (\mathcal{L}_\delta u, v)_{L^2(\Omega)} +
(\mathbf{b} \cdot \mathcal{G}_\delta u, v)_{L^2(\Omega)}$. -/
theorem confusionBilin_eq_neg_nlDiffusion_add_convect (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hH : IsInfluenceRegion δ H) (hb : MemLp b ⊤ volume) (ε : ℝ)
    (u v : NonlocalEnergySpace E Ω δ γ_diff) :
    confusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hH hb ε u v =
      -ε * (∫ x in Ω, nlDiffusion γ_diff δ u.toLp x * v.toLp x) +
        ∫ x in Ω, nlConvectField γ_conv δ H b u.toLp x * v.toLp x := by
  rw [confusionBilin_apply,
    nonlocalEnergyForm_eq_neg_nlDiffusion Fact.out Fact.out Fact.out Fact.out]
  ring

/-- Divergence-form nonlocal convection-diffusion bilinear form
$b_{\mathrm{div}}(u, v) = \varepsilon a(u, v) +
(\mathcal{D}_\delta(\mathbf{b} u), v)_{L^2(\Omega)}$, obtained by replacing
$\mathbf{b} \cdot \mathcal{G}_\delta u$ with $\mathcal{D}_\delta(\mathbf{b} u)$. -/
def divConfusionBilin (hη : 0 < η) (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hH : IsInfluenceRegion δ H) (hb : MemLp b ⊤ volume) (ε : ℝ) :
    NonlocalEnergySpace E Ω δ γ_diff →L[ℝ] NonlocalEnergySpace E Ω δ γ_diff →L[ℝ] ℝ :=
  ε • realInnerForm (NonlocalEnergySpace E Ω δ γ_diff) +
    (realInnerForm (Lp ℝ 2 (volume.restrict Ω))).bilinearComp
      (nlDivProdLp E Ω δ η γ_conv γ_diff H b hη hrel hH hb)
      (NonlocalEnergySpace.toL2OmegaCLM E Ω δ γ_diff)

/-- Definitional formula for `divConfusionBilin`. -/
lemma divConfusionBilin_def (hη : 0 < η) (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hH : IsInfluenceRegion δ H) (hb : MemLp b ⊤ volume) (ε : ℝ) :
    divConfusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hH hb ε =
      ε • realInnerForm (NonlocalEnergySpace E Ω δ γ_diff) +
        (realInnerForm (Lp ℝ 2 (volume.restrict Ω))).bilinearComp
          (nlDivProdLp E Ω δ η γ_conv γ_diff H b hη hrel hH hb)
          (NonlocalEnergySpace.toL2OmegaCLM E Ω δ γ_diff) := by rfl

/-- Evaluation of `divConfusionBilin u v` as
$\varepsilon \mathcal{E}_{\delta,\gamma}(u, v) +
(\mathcal{D}_\delta(\mathbf{b} u), v)_{L^2(\Omega)}$. -/
@[simp, grind =]
theorem divConfusionBilin_apply (hη : 0 < η) (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hH : IsInfluenceRegion δ H) (hb : MemLp b ⊤ volume) (ε : ℝ)
    (u v : NonlocalEnergySpace E Ω δ γ_diff) :
    divConfusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hH hb ε u v =
      ε * nonlocalEnergyForm u v + ∫ x in Ω, nlDivProd γ_conv δ H b u.toLp x * v.toLp x := by
  rw [divConfusionBilin_def]
  simp only [add_apply, smul_apply, smul_eq_mul, realInnerForm_apply, bilinearComp_apply,
    NonlocalEnergySpace.inner_eq_nonlocalEnergyForm]
  congr 1; rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [nlDivProdLp_ae E Ω δ η γ_conv γ_diff H b hη hrel hH hb u,
    NonlocalEnergySpace.toL2OmegaCLM_ae E Ω δ γ_diff v] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Integration-by-parts identity expressing `divConfusionBilin` via the transposed nonlocal
convection pairing:
$b_{\mathrm{div}}(u, v) = \varepsilon \mathcal{E}_{\delta,\gamma}(u, v) -
(u, \mathbf{b} \cdot \mathcal{G}_\delta v)_{L^2(\Omega)}$. -/
theorem divConfusionBilin_eq_sub_convect (hη : 0 < η)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (hH : IsInfluenceRegion δ H) (hb : MemLp b ⊤ volume) (ε : ℝ)
    (u v : NonlocalEnergySpace E Ω δ γ_diff) :
    divConfusionBilin E Ω δ η γ_conv γ_diff H b hη hrel hH hb ε u v =
      ε * nonlocalEnergyForm u v - ∫ x in Ω, u.toLp x * nlConvectField γ_conv δ H b v.toLp x := by
  have hadj := nlConvectInner_eq_neg_nlDivProd
    (E := E) (Ω := Ω) Fact.out Fact.out Fact.out hη Fact.out hrel hH hb v u
  have hcomm1 : (∫ x in Ω, nlConvectField γ_conv δ H b v.toLp x * u.toLp x) =
      ∫ x in Ω, u.toLp x * nlConvectField γ_conv δ H b v.toLp x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hcomm2 : (∫ x in Ω, v.toLp x * nlDivProd γ_conv δ H b u.toLp x) =
      ∫ x in Ω, nlDivProd γ_conv δ H b u.toLp x * v.toLp x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [divConfusionBilin_apply]
  linarith

end BilinearForm

end Papers.arxiv_2107_07080

end
