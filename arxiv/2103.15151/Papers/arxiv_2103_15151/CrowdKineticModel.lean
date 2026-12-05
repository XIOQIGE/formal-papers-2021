module
/-
Source paper attribution (adapted work):
Authors: Daewa Kim and Annalisa Quaini.
Title: "A kinetic theory approach to model crowd dynamics with disease contagion",
arXiv:2103.15151 (arXiv:2103.15151v2), https://arxiv.org/abs/2103.15151.
Copyright (c) 2021 Daewa Kim and Annalisa Quaini, retained under CC BY 4.0:
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties of any kind (see Section 5 of CC BY 4.0, Disclaimer of Warranties).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original authors is implied.
-/

public import PaperLib.Geometry.Polygon.VectorReconstruction
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2103_15151.WalkingSpeed

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Kinetic Crowd Dynamics: Interaction Games and PDE Model

Formalization under standard Lean axioms of the two-dimensional kinetic crowd dynamics model,
wall/obstacle/pedestrian stochastic-game transitions, and macroscopic conservation law from
Sections 2.1–2.2 of Daewa Kim and Annalisa Quaini, *A kinetic theory approach to model crowd
dynamics with disease contagion* (`arXiv:2103.15151v2`).

## Main declarations

- **Exit distance, ray-wall collision, obstacle effective areas, circular metric**:
  `exitDist`, `exists_mem_exit_dist_eq_exitDist`, `IsExitMinimizer`, `unitExitVec`,
  `wallHitTimes`, `wallCollisionDist`, `wallCollisionPoint`, `rect2D`,
  `volume_rect2D_double_eq_four_mul`, `hobbyAirportConfigC_obstacle_subset_effectiveArea`,
  `angularDist`, `angularDist_triangle`.
- **Wall and pedestrian transition tables $\mathcal{A}, \mathcal{B}$**:
  `polarAngle`, `geomPreferredRaw`, `geomPreferredVec`, `exists_angle_geomPreferredVec`,
  `geomPreferredAngle`, `unitVelocityVec_geomPreferredAngle`, `transitionBeta`, `closestAdjDir`,
  `wallTransitionProb`, `sum_wallTransitionProb`, `dirDerivDensity`, `leastCongestedDir`,
  `pedPreferredRaw`, `pedPreferredVec`, `exists_angle_pedPreferredVec`, `pedPreferredAngle`,
  `unitVelocityVec_pedPreferredAngle`, `pedTransitionProb`, `sum_pedTransitionProb`.
- **Kinetic crowd balance PDE and macroscopic mass conservation**:
  `geomInteractionRate`, `pedInteractionRate`, `geomInteractionOp`, `pedInteractionOp`,
  `totalInteractionOp`, `sum_totalInteractionOp_eq_zero`, `spatialDiv2D`, `crowdFluxVec`,
  `IsCrowdKineticSolution`, `localDensity_hasDerivWithinAt_neg_div_flux`,
  `localDensity_hasDerivWithinAt_neg_div_flux_closed`,
  `localDensity_hasDerivWithinAt_neg_div_flux_closed_geom`,
  `exists_nontrivial_crowdKineticSolution`.

## Source correspondence

- Section 2.1 (`\label{modelinginteractions}`, `lines 316–527`):
  exit distance, exit minimizers, and unit exit vector (`exitDist`, `IsExitMinimizer`,
  `unitExitVec`), ray-wall collision (`wallHitTimes`, `wallCollisionDist`, `wallCollisionPoint`),
  preferred direction and angle (`\label{eq:uG}`, `polarAngle`, `geomPreferredVec`,
  `geomPreferredAngle`, `unitVelocityVec_geomPreferredAngle`), circular metric
  (`\label{eq:distance}`, `angularDist`), wall table $\mathcal{A}$ (`\label{eq:A}`,
  `wallTransitionProb`), obstacle area (`\label{sec:obstacles}`, `rect2D`,
  `volume_rect2D_double_eq_four_mul`), and pedestrian table $\mathcal{B}$ (`dirDerivDensity`,
  `leastCongestedDir`, `pedPreferredVec`, `pedPreferredAngle`, `unitVelocityVec_pedPreferredAngle`,
  `pedTransitionProb`).
- Section 2.2 (`\label{eq:model}`, `lines 529–560`):
  interaction rates and operators (`geomInteractionOp`, `pedInteractionOp`, `totalInteractionOp`),
  `IsCrowdKineticSolution`, `localDensity_hasDerivWithinAt_neg_div_flux`,
  `localDensity_hasDerivWithinAt_neg_div_flux_closed`,
  `localDensity_hasDerivWithinAt_neg_div_flux_closed_geom`, and
  `exists_nontrivial_crowdKineticSolution`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_15151

/-! ### 1. Exit Distance, Ray-Wall Collision, Obstacle Area, and Circular Angular Metric -/

section DomainGeometry

/-- Distance $d_E(\mathbf{x}) = \inf_{\mathbf{x}_E \in E} \|\mathbf{x} - \mathbf{x}_E\|$ from a
pedestrian at $\mathbf{x} \in \mathbb{R}^2$ to exit set $E \subseteq \mathbb{R}^2$. -/
noncomputable def exitDist (E : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    ℝ := Metric.infDist x E
theorem exitDist_def (E : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    exitDist E x = Metric.infDist x E := rfl

/-- The exit distance `exitDist E x` is always nonnegative. -/
theorem exitDist_nonneg (E : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ exitDist E x := Metric.infDist_nonneg

/-- Attainment of the minimum exit distance: for any nonempty compact exit set $E \subseteq
\mathbb{R}^2$ and position $\mathbf{x}$, there exists $\mathbf{x}_E \in E$ realizing
$\|\mathbf{x} - \mathbf{x}_E\| = d_E(\mathbf{x})$. -/
theorem exists_mem_exit_dist_eq_exitDist {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE_ne : E.Nonempty) (hE_comp : IsCompact E) (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ xE ∈ E, ‖x - xE‖ = exitDist E x := by
  obtain ⟨xE, hxE, hdist⟩ := hE_comp.exists_infDist_eq_dist hE_ne x
  exact ⟨xE, hxE, by simpa [exitDist_def, dist_eq_norm] using hdist.symm⟩

/-- Selector predicate characterizing an exit point $\mathbf{x}_E \in E$ minimizing the Euclidean
distance to $\mathbf{x}$: $\mathbf{x}_E \in E$ and $\|\mathbf{x} - \mathbf{x}_E\| =
d_E(\mathbf{x})$. -/
def IsExitMinimizer (E : Set (EuclideanSpace ℝ (Fin 2)))
    (x xE : EuclideanSpace ℝ (Fin 2)) : Prop :=
  xE ∈ E ∧ ‖x - xE‖ = exitDist E x

@[simp, grind =]
theorem isExitMinimizer_iff (E : Set (EuclideanSpace ℝ (Fin 2)))
    (x xE : EuclideanSpace ℝ (Fin 2)) :
    IsExitMinimizer E x xE ↔ xE ∈ E ∧ ‖x - xE‖ = exitDist E x := Iff.rfl

/-- Any exit minimizer belongs to the exit set $E$. -/
theorem IsExitMinimizer.mem {E : Set (EuclideanSpace ℝ (Fin 2))}
    {x xE : EuclideanSpace ℝ (Fin 2)} (h : IsExitMinimizer E x xE) : xE ∈ E := h.1

/-- Any exit minimizer realizes the exit distance `exitDist E x`. -/
theorem IsExitMinimizer.norm_sub_eq {E : Set (EuclideanSpace ℝ (Fin 2))}
    {x xE : EuclideanSpace ℝ (Fin 2)} (h : IsExitMinimizer E x xE) :
    ‖x - xE‖ = exitDist E x := h.2

/-- Existence of an exit minimizer for every nonempty compact exit set $E \subseteq \mathbb{R}^2$
and position $\mathbf{x}$. -/
theorem exists_isExitMinimizer {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE_ne : E.Nonempty) (hE_comp : IsCompact E) (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ xE, IsExitMinimizer E x xE :=
  exists_mem_exit_dist_eq_exitDist hE_ne hE_comp x

/-- Unit vector $\mathbf{u}_E$ pointing from pedestrian position $\mathbf{x}$ toward exit point
$\mathbf{x}_E$. -/
noncomputable def unitExitVec (x xE : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ‖xE - x‖⁻¹ • (xE - x)
theorem unitExitVec_def (x xE : EuclideanSpace ℝ (Fin 2)) :
    unitExitVec x xE = ‖xE - x‖⁻¹ • (xE - x) := rfl

/-- Whenever $\mathbf{x} \ne \mathbf{x}_E$, `unitExitVec x xE` has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_unitExitVec {x xE : EuclideanSpace ℝ (Fin 2)} (hne : x ≠ xE) :
    ‖unitExitVec x xE‖ = 1 := by
  rw [unitExitVec_def]; exact norm_smul_inv_norm (𝕜 := ℝ) (sub_ne_zero.mpr hne.symm)

/-- Set of nonnegative ray-hit parameters $s \ge 0$ along direction $\theta$ from $\mathbf{x}$
intersecting wall set $W \subseteq \mathbb{R}^2$. -/
def wallHitTimes (W : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Set ℝ := {s : ℝ | 0 ≤ s ∧ x + s • unitVelocityVec θ ∈ W}
theorem wallHitTimes_def (W : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2))
    (θ : ℝ) : wallHitTimes W x θ = {s : ℝ | 0 ≤ s ∧ x + s • unitVelocityVec θ ∈ W} := rfl

@[simp, grind =]
theorem mem_wallHitTimes_iff {W : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    {θ s : ℝ} : s ∈ wallHitTimes W x θ ↔ 0 ≤ s ∧ x + s • unitVelocityVec θ ∈ W := Iff.rfl

/-- Distance $d_W(\mathbf{x}, \theta)$ to the first collision with wall $W$ along ray
$\mathbf{x} + s\,\mathbf{u}(\theta)$, defined as `sInf (wallHitTimes W x θ)`. -/
noncomputable def wallCollisionDist (W : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : ℝ := sInf (wallHitTimes W x θ)
theorem wallCollisionDist_def (W : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    wallCollisionDist W x θ = sInf (wallHitTimes W x θ) := rfl

/-- First wall-collision point $\mathbf{x}_W(\mathbf{x}, \theta) = \mathbf{x} +
d_W(\mathbf{x}, \theta)\,\mathbf{u}(\theta)$. -/
noncomputable def wallCollisionPoint (W : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  x + wallCollisionDist W x θ • unitVelocityVec θ
theorem wallCollisionPoint_def (W : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    wallCollisionPoint W x θ = x + wallCollisionDist W x θ • unitVelocityVec θ := rfl

private lemma wallHitTimes_bddBelow (W : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : BddBelow (wallHitTimes W x θ) := ⟨0, fun _ hs ↦ hs.1⟩

private lemma wallHitTimes_isClosed {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsClosed W)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : IsClosed (wallHitTimes W x θ) := by
  have hcont : Continuous (fun s : ℝ ↦ x + s • unitVelocityVec θ) := by fun_prop
  have heq : wallHitTimes W x θ = Set.Ici 0 ∩ (fun s : ℝ ↦ x + s • unitVelocityVec θ) ⁻¹' W := by
    ext s; simp [wallHitTimes_def]
  exact heq ▸ isClosed_Ici.inter (hW.preimage hcont)

/-- When `wallHitTimes W x θ` is nonempty and $W$ is closed, `wallCollisionDist W x θ` belongs
to `wallHitTimes W x θ` and is therefore nonnegative. -/
theorem wallCollisionDist_nonneg {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsClosed W)
    {x : EuclideanSpace ℝ (Fin 2)} {θ : ℝ} (hne : (wallHitTimes W x θ).Nonempty) :
    0 ≤ wallCollisionDist W x θ :=
  ((wallHitTimes_isClosed hW x θ).csInf_mem hne (wallHitTimes_bddBelow W x θ)).1

/-- When $W$ is closed and `wallHitTimes W x θ` is nonempty, `wallCollisionPoint W x θ` lies
on the wall $W$. -/
theorem wallCollisionPoint_mem {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsClosed W)
    {x : EuclideanSpace ℝ (Fin 2)} {θ : ℝ} (hne : (wallHitTimes W x θ).Nonempty) :
    wallCollisionPoint W x θ ∈ W :=
  ((wallHitTimes_isClosed hW x θ).csInf_mem hne (wallHitTimes_bddBelow W x θ)).2

/-- When $W$ is closed and `wallHitTimes W x θ` is nonempty, the Euclidean distance from
$\mathbf{x}$ to $\mathbf{x}_W(\mathbf{x}, \theta)$ equals `wallCollisionDist W x θ`. -/
theorem norm_wallCollisionPoint_sub {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsClosed W)
    {x : EuclideanSpace ℝ (Fin 2)} {θ : ℝ} (hne : (wallHitTimes W x θ).Nonempty) :
    ‖wallCollisionPoint W x θ - x‖ = wallCollisionDist W x θ := by
  have hnonneg : 0 ≤ wallCollisionDist W x θ := wallCollisionDist_nonneg hW hne
  rw [wallCollisionPoint_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hnonneg, norm_unitVelocityVec, mul_one]

/-- Minimality of the first ray-wall collision distance: any nonnegative ray parameter $s \ge 0$
hitting $W$ satisfies `wallCollisionDist W x θ ≤ s`. -/
theorem wallCollisionDist_le {W : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} {θ s : ℝ} (hs0 : 0 ≤ s)
    (hsW : x + s • unitVelocityVec θ ∈ W) :
    wallCollisionDist W x θ ≤ s :=
  csInf_le (wallHitTimes_bddBelow W x θ) ⟨hs0, hsW⟩

end DomainGeometry

section ObstacleArea

/-- Axis-aligned 2D closed rectangle centered at `(cx, cy)` with half-widths `(hx, hy)`:
$\{ \mathbf{p} \in \mathbb{R}^2 : |p_0 - c_x| \le h_x \wedge |p_1 - c_y| \le h_y \}$. -/
def rect2D (cx cy hx hy : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | |p 0 - cx| ≤ hx ∧ |p 1 - cy| ≤ hy}
theorem rect2D_def (cx cy hx hy : ℝ) :
    rect2D cx cy hx hy = {p | |p 0 - cx| ≤ hx ∧ |p 1 - cy| ≤ hy} := rfl

@[simp, grind =]
theorem mem_rect2D_iff {cx cy hx hy : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ rect2D cx cy hx hy ↔ |p 0 - cx| ≤ hx ∧ |p 1 - cy| ≤ hy := Iff.rfl

/-- Doubling both half-widths of a rectangle produces an enclosing effective area. -/
theorem rect2D_subset_double (cx cy hx hy : ℝ) :
    rect2D cx cy hx hy ⊆ rect2D cx cy (2 * hx) (2 * hy) := fun p hp ↦
  ⟨hp.1.trans (by linarith [hp.1, abs_nonneg (p 0 - cx)]),
    hp.2.trans (by linarith [hp.2, abs_nonneg (p 1 - cy)])⟩

private lemma rect2D_preimage_Icc (cx cy hx hy : ℝ) :
    rect2D cx cy hx hy = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
      Set.Icc ![cx - hx, cy - hy] ![cx + hx, cy + hy] := by
  ext p; simp only [mem_rect2D_iff, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two,
    MeasurableEquiv.toLp_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, abs_sub_le_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

private lemma volume_rect2D {cx cy hx hy : ℝ} (hx0 : 0 ≤ hx) (hy0 : 0 ≤ hy) :
    MeasureTheory.volume (rect2D cx cy hx hy) = ENNReal.ofReal (4 * hx * hy) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  rw [rect2D_preimage_Icc, hmp.measure_preimage_emb (MeasurableEquiv.measurableEmbedding _),
    Real.volume_Icc_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show cx + hx - (cx - hx) = 2 * hx by ring, show cy + hy - (cy - hy) = 2 * hy by ring,
    ENNReal.ofReal_eq_coe_nnreal (mul_nonneg zero_le_two hx0),
    ENNReal.ofReal_eq_coe_nnreal (mul_nonneg zero_le_two hy0),
    ENNReal.ofReal_eq_coe_nnreal (mul_nonneg (mul_nonneg (by norm_num) hx0) hy0), ← ENNReal.coe_mul]
  congr 1; ext; push_cast; ring

/-- Four-times-area rule for obstacle effective areas: doubling both half-widths $(h_x, h_y) \mapsto
(2 h_x, 2 h_y)$ multiplies the 2D Lebesgue area by $4$. -/
theorem volume_rect2D_double_eq_four_mul {cx cy hx hy : ℝ} (hx0 : 0 ≤ hx) (hy0 : 0 ≤ hy) :
    MeasureTheory.volume (rect2D cx cy (2 * hx) (2 * hy)) =
      4 * MeasureTheory.volume (rect2D cx cy hx hy) := by
  rw [volume_rect2D (by linarith) (by linarith), volume_rect2D hx0 hy0,
    show (4 : ℝ) * (2 * hx) * (2 * hy) = 4 * (4 * hx * hy) by ring,
    ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- Hobby Airport Configuration `c` obstacle containment: the $9.5\,\mathrm{m} \times
4.75\,\mathrm{m}$ physical store rectangle centered at `(cx, cy)` lies strictly inside the
$15.2\,\mathrm{m} \times 15.2\,\mathrm{m}$ square effective area centered at `(cx, cy)`. -/
theorem hobbyAirportConfigC_obstacle_subset_effectiveArea (cx cy : ℝ) :
    rect2D cx cy (19 / 4) (19 / 8) ⊆ rect2D cx cy (38 / 5) (38 / 5) :=
  fun _ hp ↦ ⟨hp.1.trans (by norm_num), hp.2.trans (by norm_num)⟩

end ObstacleArea

section CircularMetric

/-- Circular angular distance $d(\theta_p, \theta_q)$ wrapping differences beyond $\pi$ around
the circle of circumference $2\pi$:
$d(\theta_p, \theta_q) = |\theta_p - \theta_q|$ if $|\theta_p - \theta_q| \le \pi$, and
$2\pi - |\theta_p - \theta_q|$ otherwise. -/
noncomputable def angularDist (θp θq : ℝ) : ℝ :=
  if |θp - θq| ≤ Real.pi then |θp - θq| else 2 * Real.pi - |θp - θq|
theorem angularDist_def (θp θq : ℝ) :
    angularDist θp θq =
      if |θp - θq| ≤ Real.pi then |θp - θq| else 2 * Real.pi - |θp - θq| := rfl

/-- Symmetry of the circular angular distance. -/
theorem angularDist_comm (θp θq : ℝ) : angularDist θp θq = angularDist θq θp := by
  simp only [angularDist_def, abs_sub_comm]

/-- Zero self-distance for `angularDist`. -/
@[simp, grind =]
theorem angularDist_self (θ : ℝ) : angularDist θ θ = 0 := by
  simp [angularDist_def, Real.pi_nonneg]

private lemma abs_sub_lt_two_pi_of_mem_Ico {θp θq : ℝ}
    (hp : θp ∈ Set.Ico 0 (2 * Real.pi)) (hq : θq ∈ Set.Ico 0 (2 * Real.pi)) :
    |θp - θq| < 2 * Real.pi :=
  abs_lt.mpr ⟨by linarith [hp.1, hp.2, hq.1, hq.2], by linarith [hp.1, hp.2, hq.1, hq.2]⟩

/-- On $[0, 2\pi)$, the circular angular distance is nonnegative. -/
theorem angularDist_nonneg {θp θq : ℝ} (hp : θp ∈ Set.Ico 0 (2 * Real.pi))
    (hq : θq ∈ Set.Ico 0 (2 * Real.pi)) : 0 ≤ angularDist θp θq := by
  rw [angularDist_def]; split_ifs with h
  · exact abs_nonneg _
  · linarith [abs_sub_lt_two_pi_of_mem_Ico hp hq]

/-- On $[0, 2\pi)$, the circular angular distance never exceeds $\pi$. -/
theorem angularDist_le_pi {θp θq : ℝ} (hp : θp ∈ Set.Ico 0 (2 * Real.pi))
    (hq : θq ∈ Set.Ico 0 (2 * Real.pi)) : angularDist θp θq ≤ Real.pi := by
  have hlt := abs_sub_lt_two_pi_of_mem_Ico hp hq
  rw [angularDist_def]; split_ifs with h <;> [exact h; linarith [not_le.mp h]]

/-- On $[0, 2\pi)$, `angularDist θp θq = 0` if and only if $\theta_p = \theta_q$. -/
theorem angularDist_eq_zero_iff {θp θq : ℝ} (hp : θp ∈ Set.Ico 0 (2 * Real.pi))
    (hq : θq ∈ Set.Ico 0 (2 * Real.pi)) :
    angularDist θp θq = 0 ↔ θp = θq := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ h ▸ angularDist_self θp⟩
  rw [angularDist_def] at hzero; split_ifs at hzero with h
  · exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
  · linarith [abs_sub_lt_two_pi_of_mem_Ico hp hq]

private lemma angularDist_eq_inf_int {θp θq : ℝ} (hp : θp ∈ Set.Ico 0 (2 * Real.pi))
    (hq : θq ∈ Set.Ico 0 (2 * Real.pi)) :
    (∀ k : ℤ, angularDist θp θq ≤ |θp - θq + k * (2 * Real.pi)|) ∧
    (∃ k : ℤ, angularDist θp θq = |θp - θq + k * (2 * Real.pi)|) := by
  have hbounds := abs_lt.mp (abs_sub_lt_two_pi_of_mem_Ico hp hq)
  have hk2 : ∀ k : ℤ, 2 ≤ k ∨ k ≤ -2 → Real.pi ≤ |θp - θq + k * (2 * Real.pi)| := by
    rintro k (hkpos | hkneg)
    · have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
      have : 2 * Real.pi ≤ θp - θq + k * (2 * Real.pi) := by nlinarith [Real.pi_pos]
      exact (by linarith [Real.pi_pos] : Real.pi ≤ 2 * Real.pi).trans (this.trans (le_abs_self _))
    · have hkr : (k : ℝ) ≤ -2 := by exact_mod_cast hkneg
      have : θp - θq + k * (2 * Real.pi) ≤ -(2 * Real.pi) := by nlinarith [Real.pi_pos]
      exact (by linarith [Real.pi_pos] : Real.pi ≤ 2 * Real.pi).trans
        ((by linarith : 2 * Real.pi ≤ -(θp - θq + k * (2 * Real.pi))).trans (neg_le_abs _))
  rw [angularDist_def]; split_ifs with h
  · refine ⟨fun k ↦ ?_, ⟨0, by simp⟩⟩
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hk1 : k = 1
      · subst hk1; simp only [Int.cast_one, one_mul]
        exact h.trans ((by linarith [abs_le.mp h] : Real.pi ≤ θp - θq + 2 * Real.pi).trans
          (le_abs_self _))
      · by_cases hkn1 : k = -1
        · subst hkn1; simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
          exact h.trans ((by linarith [abs_le.mp h] :
            Real.pi ≤ -(θp - θq + -(2 * Real.pi))).trans (neg_le_abs _))
        · exact h.trans (hk2 k (by omega))
  · have hgt : Real.pi < |θp - θq| := not_le.mp h
    have hpi_b : 2 * Real.pi - |θp - θq| ≤ Real.pi := by linarith
    rcases le_or_gt 0 (θp - θq) with hpos | hneg
    · have habs : |θp - θq| = θp - θq := abs_of_nonneg hpos
      have hm : 2 * Real.pi - |θp - θq| = |θp - θq + ((-1 : ℤ) : ℝ) * (2 * Real.pi)| := by
        rw [habs]; simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        rw [abs_of_nonpos (by linarith [hbounds.2])]; ring
      refine ⟨fun k ↦ ?_, ⟨-1, hm⟩⟩
      rcases lt_trichotomy k (-1) with hlt | rfl | hgt_k
      · exact hpi_b.trans (hk2 k (Or.inr (by omega)))
      · exact hm.le
      · by_cases hk0 : k = 0
        · subst hk0; simp only [Int.cast_zero, zero_mul, add_zero, habs]; linarith
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          exact hpi_b.trans ((by nlinarith [Real.pi_pos] :
            Real.pi ≤ θp - θq + k * (2 * Real.pi)).trans (le_abs_self _))
    · have habs : |θp - θq| = -(θp - θq) := abs_of_neg hneg
      have hm : 2 * Real.pi - |θp - θq| = |θp - θq + ((1 : ℤ) : ℝ) * (2 * Real.pi)| := by
        rw [habs]; simp only [Int.cast_one, one_mul]
        rw [abs_of_nonneg (by linarith [hbounds.1])]; ring
      refine ⟨fun k ↦ ?_, ⟨1, hm⟩⟩
      rcases lt_trichotomy k 1 with hlt | rfl | hgt_k
      · by_cases hk0 : k = 0
        · subst hk0; simp only [Int.cast_zero, zero_mul, add_zero, habs]; linarith
        · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
          exact hpi_b.trans ((by nlinarith [Real.pi_pos] :
            Real.pi ≤ -(θp - θq + k * (2 * Real.pi))).trans (neg_le_abs _))
      · exact hm.le
      · exact hpi_b.trans (hk2 k (Or.inl (by omega)))

/-- Triangle inequality for the circular angular metric `angularDist` on $[0, 2\pi)$. -/
theorem angularDist_triangle {θ₁ θ₂ θ₃ : ℝ} (h₁ : θ₁ ∈ Set.Ico 0 (2 * Real.pi))
    (h₂ : θ₂ ∈ Set.Ico 0 (2 * Real.pi)) (h₃ : θ₃ ∈ Set.Ico 0 (2 * Real.pi)) :
    angularDist θ₁ θ₃ ≤ angularDist θ₁ θ₂ + angularDist θ₂ θ₃ := by
  obtain ⟨k₁, hk₁⟩ := (angularDist_eq_inf_int h₁ h₂).2
  obtain ⟨k₂, hk₂⟩ := (angularDist_eq_inf_int h₂ h₃).2
  rw [hk₁, hk₂]; refine ((angularDist_eq_inf_int h₁ h₃).1 (k₁ + k₂)).trans ?_
  have heq : θ₁ - θ₃ + ((k₁ + k₂ : ℤ) : ℝ) * (2 * Real.pi) =
      (θ₁ - θ₂ + (k₁ : ℝ) * (2 * Real.pi)) + (θ₂ - θ₃ + (k₂ : ℝ) * (2 * Real.pi)) := by
    push_cast; ring
  exact heq ▸ abs_add_le _ _

end CircularMetric

/-! ### 2. Wall and Pedestrian Stochastic-Game Transition Tables $\mathcal{A}, \mathcal{B}$ -/

section TransitionTables

/-- Unnormalized geometrical preferred vector
$(1 - d_E)\mathbf{u}_E + (1 - d_W)\mathbf{u}_W$ balancing exit-seeking and wall-avoidance. -/
noncomputable def geomPreferredRaw (dE dW : ℝ)
    (uE uW : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 - dE) • uE + (1 - dW) • uW
theorem geomPreferredRaw_def (dE dW : ℝ) (uE uW : EuclideanSpace ℝ (Fin 2)) :
    geomPreferredRaw dE dW uE uW = (1 - dE) • uE + (1 - dW) • uW := rfl

/-- Normalized geometrical preferred direction $\mathbf{u}_G$ obtained by normalizing
`geomPreferredRaw dE dW uE uW`. -/
noncomputable def geomPreferredVec (dE dW : ℝ)
    (uE uW : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ‖geomPreferredRaw dE dW uE uW‖⁻¹ • geomPreferredRaw dE dW uE uW
theorem geomPreferredVec_def (dE dW : ℝ) (uE uW : EuclideanSpace ℝ (Fin 2)) :
    geomPreferredVec dE dW uE uW =
      ‖geomPreferredRaw dE dW uE uW‖⁻¹ • geomPreferredRaw dE dW uE uW := rfl

/-- Whenever `geomPreferredRaw dE dW uE uW ≠ 0`, `geomPreferredVec dE dW uE uW` has unit
Euclidean norm. -/
@[simp, grind =]
theorem norm_geomPreferredVec {dE dW : ℝ} {uE uW : EuclideanSpace ℝ (Fin 2)}
    (hne : geomPreferredRaw dE dW uE uW ≠ 0) :
    ‖geomPreferredVec dE dW uE uW‖ = 1 := by
  rw [geomPreferredVec_def]; exact norm_smul_inv_norm (𝕜 := ℝ) hne

/-- When $d_W = 1$ and $d_E < 1$ with unit $\mathbf{u}_E$, the geometrical preferred direction
reduces to $\mathbf{u}_E$. -/
theorem geomPreferredVec_eq_unitExitVec {dE : ℝ} {uE uW : EuclideanSpace ℝ (Fin 2)}
    (hdE : dE < 1) (huE : ‖uE‖ = 1) :
    geomPreferredVec dE 1 uE uW = uE := by
  have hpos : 0 < 1 - dE := sub_pos.mpr hdE
  rw [geomPreferredVec_def, geomPreferredRaw_def, sub_self, zero_smul, add_zero,
    norm_smul, Real.norm_eq_abs, abs_of_pos hpos, huE, mul_one, smul_smul,
    inv_mul_cancel₀ hpos.ne', one_smul]

/-- When $d_E = 1$ and $d_W < 1$ with unit $\mathbf{u}_W$, the geometrical preferred direction
reduces to $\mathbf{u}_W$. -/
theorem geomPreferredVec_eq_unitWallTangent {dW : ℝ} {uE uW : EuclideanSpace ℝ (Fin 2)}
    (hdW : dW < 1) (huW : ‖uW‖ = 1) :
    geomPreferredVec 1 dW uE uW = uW := by
  have hpos : 0 < 1 - dW := sub_pos.mpr hdW
  rw [geomPreferredVec_def, geomPreferredRaw_def, sub_self, zero_smul, zero_add,
    norm_smul, Real.norm_eq_abs, abs_of_pos hpos, huW, mul_one, smul_smul,
    inv_mul_cancel₀ hpos.ne', one_smul]

/-- Canonical polar angle in $[0, 2\pi)$ of a 2D vector $\mathbf{v} = (v_0, v_1) \in \mathbb{R}^2$,
inherited from `Polygon.polarAngle`. -/
noncomputable abbrev polarAngle (v : EuclideanSpace ℝ (Fin 2)) : ℝ := Polygon.polarAngle v
theorem polarAngle_def (v : EuclideanSpace ℝ (Fin 2)) :
    polarAngle v = Polygon.polarAngle v := rfl

/-- For every $\mathbf{v} \in \mathbb{R}^2$, `polarAngle v` lies in $[0, 2\pi)$. -/
theorem polarAngle_mem_Ico (v : EuclideanSpace ℝ (Fin 2)) :
    polarAngle v ∈ Set.Ico 0 (2 * Real.pi) :=
  ⟨Polygon.polarAngle_nonneg v, Polygon.polarAngle_lt_two_pi v⟩

/-- Any unit vector $\mathbf{v} \in \mathbb{R}^2$ ($\|\mathbf{v}\| = 1$) is recovered from its
canonical polar angle via `unitVelocityVec (polarAngle v) = v`. -/
@[simp, grind =]
theorem unitVelocityVec_polarAngle {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    unitVelocityVec (polarAngle v) = v := by
  have h := Polygon.eq_norm_smul_cos_sin_polarAngle v
  rw [hv, one_smul] at h
  exact h.symm

/-- Whenever `geomPreferredRaw dE dW uE uW ≠ 0`, `geomPreferredVec dE dW uE uW` admits an exact
polar angle representation $\theta_G \in [0, 2\pi)$. -/
theorem exists_angle_geomPreferredVec {dE dW : ℝ} {uE uW : EuclideanSpace ℝ (Fin 2)}
    (hne : geomPreferredRaw dE dW uE uW ≠ 0) :
    ∃ θG ∈ Set.Ico 0 (2 * Real.pi), geomPreferredVec dE dW uE uW = unitVelocityVec θG :=
  ⟨polarAngle _, polarAngle_mem_Ico _,
    (unitVelocityVec_polarAngle (norm_geomPreferredVec hne)).symm⟩

/-- Geometrical preferred angle $\theta_G(\mathbf{x}, \theta_h) \in [0, 2\pi)$ combining exit
distance `exitDist E x`, ray-wall collision distance `wallCollisionDist W x (discreteAngle Nd h)`,
unit exit vector `unitExitVec x (xE x)`, and wall tangent `uW x h`. -/
noncomputable def geomPreferredAngle {Nd : ℕ} (E W : Set (EuclideanSpace ℝ (Fin 2)))
    (xE : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (uW : EuclideanSpace ℝ (Fin 2) → Fin Nd → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (h : Fin Nd) : ℝ :=
  polarAngle (geomPreferredVec (exitDist E x) (wallCollisionDist W x (discreteAngle Nd h))
    (unitExitVec x (xE x)) (uW x h))
theorem geomPreferredAngle_def {Nd : ℕ} (E W : Set (EuclideanSpace ℝ (Fin 2)))
    (xE : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (uW : EuclideanSpace ℝ (Fin 2) → Fin Nd → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (h : Fin Nd) :
    geomPreferredAngle E W xE uW x h =
      polarAngle (geomPreferredVec (exitDist E x) (wallCollisionDist W x (discreteAngle Nd h))
        (unitExitVec x (xE x)) (uW x h)) := rfl

/-- `geomPreferredAngle E W xE uW x h` always lies in $[0, 2\pi)$. -/
theorem geomPreferredAngle_mem_Ico {Nd : ℕ} (E W : Set (EuclideanSpace ℝ (Fin 2)))
    (xE : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (uW : EuclideanSpace ℝ (Fin 2) → Fin Nd → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (h : Fin Nd) :
    geomPreferredAngle E W xE uW x h ∈ Set.Ico 0 (2 * Real.pi) :=
  polarAngle_mem_Ico _

/-- Whenever the unnormalized geometric preferred vector is nonzero, `unitVelocityVec` at
`geomPreferredAngle` recovers `geomPreferredVec`. -/
theorem unitVelocityVec_geomPreferredAngle {Nd : ℕ}
    {E W : Set (EuclideanSpace ℝ (Fin 2))}
    {xE : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {uW : EuclideanSpace ℝ (Fin 2) → Fin Nd → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} {h : Fin Nd}
    (hne : geomPreferredRaw (exitDist E x) (wallCollisionDist W x (discreteAngle Nd h))
      (unitExitVec x (xE x)) (uW x h) ≠ 0) :
    unitVelocityVec (geomPreferredAngle E W xE uW x h) =
      geomPreferredVec (exitDist E x) (wallCollisionDist W x (discreteAngle Nd h))
        (unitExitVec x (xE x)) (uW x h) := by
  rw [geomPreferredAngle_def]
  exact unitVelocityVec_polarAngle (norm_geomPreferredVec hne)

/-- Transition probability coefficient $\beta_h(\alpha)$ modulating direction switching by the
domain-quality parameter $\alpha$ and circular angular distance to the preferred direction. -/
noncomputable def transitionBeta (Nd : ℕ) (α θh θPref : ℝ) : ℝ :=
  if angularDist θh θPref ≥ discreteAngleStep Nd then α
  else α * (angularDist θh θPref / discreteAngleStep Nd)
theorem transitionBeta_def (Nd : ℕ) (α θh θPref : ℝ) :
    transitionBeta Nd α θh θPref =
      if angularDist θh θPref ≥ discreteAngleStep Nd then α
      else α * (angularDist θh θPref / discreteAngleStep Nd) := rfl

/-- When $N_d \ge 1$ (so $\Delta\theta > 0$), `transitionBeta Nd α θ θ = 0`. -/
@[simp, grind =]
theorem transitionBeta_self (Nd : ℕ) [NeZero Nd] (α θ : ℝ) :
    transitionBeta Nd α θ θ = 0 := by
  rw [transitionBeta_def, angularDist_self]
  have hpos : 0 < discreteAngleStep Nd := discreteAngleStep_pos Nd
  have hnot : ¬ (0 : ℝ) ≥ discreteAngleStep Nd := not_le.mpr hpos
  simp [hnot]

/-- For $\alpha \in [0, 1]$ and $\theta_h, \theta_{\mathrm{pref}} \in [0, 2\pi)$, the transition
coefficient `transitionBeta Nd α θh θPref` lies in $[0, 1]$. -/
theorem transitionBeta_mem_Icc {Nd : ℕ} [NeZero Nd] {α θh θPref : ℝ}
    (hα : α ∈ Set.Icc 0 1) (hh : θh ∈ Set.Ico 0 (2 * Real.pi))
    (hp : θPref ∈ Set.Ico 0 (2 * Real.pi)) :
    transitionBeta Nd α θh θPref ∈ Set.Icc 0 1 := by
  rw [transitionBeta_def]
  have hstep : 0 < discreteAngleStep Nd := discreteAngleStep_pos Nd
  have hd_nonneg : 0 ≤ angularDist θh θPref := angularDist_nonneg hh hp
  split_ifs with hge
  · exact hα
  · have hlt : angularDist θh θPref < discreteAngleStep Nd := not_le.mp hge
    have hdiv_mem : angularDist θh θPref / discreteAngleStep Nd ∈ Set.Icc 0 1 :=
      ⟨div_nonneg hd_nonneg hstep.le, (div_le_one hstep).mpr hlt.le⟩
    exact ⟨mul_nonneg hα.1 hdiv_mem.1,
      (mul_le_mul_of_nonneg_left hdiv_mem.2 hα.1).trans (by linarith [hα.2])⟩

/-- Closest adjacent discrete direction $s \in \{h - 1, h + 1\}$ to a preferred angle
$\theta_{\mathrm{pref}}$, with deterministic tie-breaking in favor of `adjPrev h`. -/
noncomputable def closestAdjDir {Nd : ℕ} (h : Fin Nd) (θPref : ℝ) : Fin Nd :=
  if angularDist θPref (discreteAngle Nd (adjPrev h)) ≤
      angularDist θPref (discreteAngle Nd (adjNext h))
  then adjPrev h
  else adjNext h
theorem closestAdjDir_def {Nd : ℕ} (h : Fin Nd) (θPref : ℝ) :
    closestAdjDir h θPref =
      if angularDist θPref (discreteAngle Nd (adjPrev h)) ≤
          angularDist θPref (discreteAngle Nd (adjNext h))
      then adjPrev h
      else adjNext h := rfl

/-- `closestAdjDir h θPref` is always one of the two cyclic adjacent directions `adjPrev h` or
`adjNext h`. -/
theorem closestAdjDir_mem {Nd : ℕ} (h : Fin Nd) (θPref : ℝ) :
    closestAdjDir h θPref = adjPrev h ∨ closestAdjDir h θPref = adjNext h := by
  rw [closestAdjDir_def]; split_ifs <;> simp

/-- Optimality of `closestAdjDir` against `adjPrev h`. -/
theorem angularDist_closestAdjDir_le_prev {Nd : ℕ} (h : Fin Nd) (θPref : ℝ) :
    angularDist θPref (discreteAngle Nd (closestAdjDir h θPref)) ≤
      angularDist θPref (discreteAngle Nd (adjPrev h)) := by
  rw [closestAdjDir_def]; split_ifs with hle <;> [exact le_rfl; exact (not_le.mp hle).le]

/-- Optimality of `closestAdjDir` against `adjNext h`. -/
theorem angularDist_closestAdjDir_le_next {Nd : ℕ} (h : Fin Nd) (θPref : ℝ) :
    angularDist θPref (discreteAngle Nd (closestAdjDir h θPref)) ≤
      angularDist θPref (discreteAngle Nd (adjNext h)) := by
  rw [closestAdjDir_def]; split_ifs with hle <;> [exact hle; exact le_rfl]

/-- Wall-interaction transition probability $\mathcal{A}_h(i)$ from direction $h$ to direction
$i$: probability $\beta_h(\alpha)$ of moving to `closestAdjDir h θG`, probability
$1 - \beta_h(\alpha)$ of keeping direction $h$, and zero elsewhere. -/
noncomputable def wallTransitionProb {Nd : ℕ} (α θG : ℝ) (h i : Fin Nd) : ℝ :=
  (if i = closestAdjDir h θG then transitionBeta Nd α (discreteAngle Nd h) θG else 0) +
  (if i = h then 1 - transitionBeta Nd α (discreteAngle Nd h) θG else 0)
theorem wallTransitionProb_def {Nd : ℕ} (α θG : ℝ) (h i : Fin Nd) :
    wallTransitionProb α θG h i =
      (if i = closestAdjDir h θG then transitionBeta Nd α (discreteAngle Nd h) θG else 0) +
      (if i = h then 1 - transitionBeta Nd α (discreteAngle Nd h) θG else 0) := rfl

/-- Exact row-stochasticity of the wall transition table: $\sum_{i=1}^{N_d} \mathcal{A}_h(i) = 1$
unconditionally for every $N_d$ and all parameters. -/
@[simp, grind =]
theorem sum_wallTransitionProb {Nd : ℕ} (α θG : ℝ) (h : Fin Nd) :
    ∑ i : Fin Nd, wallTransitionProb α θG h i = 1 := by
  simp_rw [wallTransitionProb_def, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]; ring

/-- Every entry `wallTransitionProb α θG h i` lies in $[0, 1]$ whenever $\alpha \in [0, 1]$ and
$\theta_G \in [0, 2\pi)$. -/
theorem wallTransitionProb_mem_Icc {Nd : ℕ} {α θG : ℝ} (hα : α ∈ Set.Icc 0 1)
    (hG : θG ∈ Set.Ico 0 (2 * Real.pi)) (h i : Fin Nd) :
    wallTransitionProb α θG h i ∈ Set.Icc 0 1 := by
  have hNd : NeZero Nd := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt h.isLt)⟩
  obtain ⟨hb0, hb1⟩ := transitionBeta_mem_Icc (Nd := Nd) hα (discreteAngle_mem_Ico h) hG
  rw [wallTransitionProb_def]; split_ifs <;> constructor <;> linarith

/-- Any direction $i \notin \{\mathrm{adjPrev}(h), h, \mathrm{adjNext}(h)\}$ receives zero
wall-transition probability. -/
theorem wallTransitionProb_eq_zero_of_not_mem {Nd : ℕ} (α θG : ℝ) {h i : Fin Nd}
    (hprev : i ≠ adjPrev h) (hself : i ≠ h) (hnext : i ≠ adjNext h) :
    wallTransitionProb α θG h i = 0 := by
  have hclosest : i ≠ closestAdjDir h θG := by
    rcases closestAdjDir_mem h θG with hc | hc <;> rw [hc] <;> assumption
  simp [wallTransitionProb_def, hclosest, hself]

/-- When the geometrical preferred direction matches the current angle $\theta_h$, the pedestrian
keeps direction $h$ with probability $1$ ($\mathcal{A}_h(i) = \delta_{h,i}$). -/
theorem wallTransitionProb_self_angle {Nd : ℕ} (α : ℝ) (h i : Fin Nd) :
    wallTransitionProb α (discreteAngle Nd h) h i = if i = h then 1 else 0 := by
  have hNd : NeZero Nd := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt h.isLt)⟩
  rw [wallTransitionProb_def, transitionBeta_self]; split_ifs <;> ring

/-- Directional derivative $\partial_j \rho(t, \mathbf{x})$ of density $\rho(t, \cdot)$ along
discrete unit direction vector $\mathbf{u}(\theta_j)$. -/
noncomputable def dirDerivDensity {Nd : ℕ}
    (ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (j : Fin Nd) : ℝ :=
  lineDeriv ℝ (ρ t) x (unitVelocityVec (discreteAngle Nd j))
theorem dirDerivDensity_def {Nd : ℕ}
    (ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (j : Fin Nd) :
    dirDerivDensity ρ t x j = lineDeriv ℝ (ρ t) x (unitVelocityVec (discreteAngle Nd j)) := rfl

/-- Three-candidate congestion-avoidance direction $C = \arg\min_{j \in \{h-1, h, h+1\}}
\partial_j \rho(t, \mathbf{x})$ pointing toward the locally least congested direction. -/
noncomputable def leastCongestedDir {Nd : ℕ}
    (ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (h : Fin Nd) : Fin Nd :=
  if dirDerivDensity ρ t x (adjPrev h) ≤ dirDerivDensity ρ t x h then
    if dirDerivDensity ρ t x (adjPrev h) ≤ dirDerivDensity ρ t x (adjNext h) then adjPrev h
    else adjNext h
  else
    if dirDerivDensity ρ t x h ≤ dirDerivDensity ρ t x (adjNext h) then h
    else adjNext h
theorem leastCongestedDir_def {Nd : ℕ}
    (ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (h : Fin Nd) :
    leastCongestedDir ρ t x h =
      if dirDerivDensity ρ t x (adjPrev h) ≤ dirDerivDensity ρ t x h then
        if dirDerivDensity ρ t x (adjPrev h) ≤ dirDerivDensity ρ t x (adjNext h) then adjPrev h
        else adjNext h
      else
        if dirDerivDensity ρ t x h ≤ dirDerivDensity ρ t x (adjNext h) then h
        else adjNext h := rfl

/-- `leastCongestedDir` always belongs to $\{ \mathrm{adjPrev}(h), h, \mathrm{adjNext}(h) \}$. -/
theorem leastCongestedDir_mem {Nd : ℕ} (ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (h : Fin Nd) :
    leastCongestedDir ρ t x h = adjPrev h ∨ leastCongestedDir ρ t x h = h ∨
      leastCongestedDir ρ t x h = adjNext h := by
  rw [leastCongestedDir_def]; split_ifs <;> simp

/-- Optimality of `leastCongestedDir` against `adjPrev h`. -/
theorem leastCongestedDir_le_prev {Nd : ℕ} (ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (h : Fin Nd) :
    dirDerivDensity ρ t x (leastCongestedDir ρ t x h) ≤ dirDerivDensity ρ t x (adjPrev h) := by
  rw [leastCongestedDir_def]; split_ifs <;> linarith

/-- Optimality of `leastCongestedDir` against keeping direction $h$. -/
theorem leastCongestedDir_le_self {Nd : ℕ} (ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (h : Fin Nd) :
    dirDerivDensity ρ t x (leastCongestedDir ρ t x h) ≤ dirDerivDensity ρ t x h := by
  rw [leastCongestedDir_def]; split_ifs <;> linarith

/-- Optimality of `leastCongestedDir` against `adjNext h`. -/
theorem leastCongestedDir_le_next {Nd : ℕ} (ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (h : Fin Nd) :
    dirDerivDensity ρ t x (leastCongestedDir ρ t x h) ≤ dirDerivDensity ρ t x (adjNext h) := by
  rw [leastCongestedDir_def]; split_ifs <;> linarith

/-- Unnormalized pedestrian interaction-based preferred vector
$\varepsilon\,\mathbf{u}_F + (1 - \varepsilon)\,\mathbf{u}_C$ balancing herding ($\varepsilon = 1$)
and congestion avoidance ($\varepsilon = 0$). -/
noncomputable def pedPreferredRaw (ε : ℝ) (uF uC : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := ε • uF + (1 - ε) • uC
theorem pedPreferredRaw_def (ε : ℝ) (uF uC : EuclideanSpace ℝ (Fin 2)) :
    pedPreferredRaw ε uF uC = ε • uF + (1 - ε) • uC := rfl

/-- Normalized pedestrian interaction-based preferred direction $\mathbf{u}_P$. -/
noncomputable def pedPreferredVec (ε : ℝ) (uF uC : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := ‖pedPreferredRaw ε uF uC‖⁻¹ • pedPreferredRaw ε uF uC
theorem pedPreferredVec_def (ε : ℝ) (uF uC : EuclideanSpace ℝ (Fin 2)) :
    pedPreferredVec ε uF uC = ‖pedPreferredRaw ε uF uC‖⁻¹ • pedPreferredRaw ε uF uC := rfl

/-- Whenever `pedPreferredRaw ε uF uC ≠ 0`, `pedPreferredVec ε uF uC` has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_pedPreferredVec {ε : ℝ} {uF uC : EuclideanSpace ℝ (Fin 2)}
    (hne : pedPreferredRaw ε uF uC ≠ 0) : ‖pedPreferredVec ε uF uC‖ = 1 := by
  rw [pedPreferredVec_def]; exact norm_smul_inv_norm (𝕜 := ℝ) hne

/-- At zero stress level $\varepsilon = 0$ (congestion avoidance prevails),
`pedPreferredVec 0 uF uC` equals $\mathbf{u}_C$ for unit $\mathbf{u}_C$. -/
theorem pedPreferredVec_zero {uF uC : EuclideanSpace ℝ (Fin 2)} (huC : ‖uC‖ = 1) :
    pedPreferredVec 0 uF uC = uC := by
  rw [pedPreferredVec_def, pedPreferredRaw_def, zero_smul, zero_add, sub_zero, one_smul, huC,
    inv_one, one_smul]

/-- At maximal stress level $\varepsilon = 1$ (herding prevails), `pedPreferredVec 1 uF uC` equals
$\mathbf{u}_F$ for unit $\mathbf{u}_F$. -/
theorem pedPreferredVec_one {uF uC : EuclideanSpace ℝ (Fin 2)} (huF : ‖uF‖ = 1) :
    pedPreferredVec 1 uF uC = uF := by
  rw [pedPreferredVec_def, pedPreferredRaw_def, sub_self, zero_smul, add_zero, one_smul, huF,
    inv_one, one_smul]

/-- Whenever `pedPreferredRaw ε uF uC ≠ 0`, `pedPreferredVec ε uF uC` admits an exact polar angle
representation $\theta_P \in [0, 2\pi)$. -/
theorem exists_angle_pedPreferredVec {ε : ℝ} {uF uC : EuclideanSpace ℝ (Fin 2)}
    (hne : pedPreferredRaw ε uF uC ≠ 0) :
    ∃ θP ∈ Set.Ico 0 (2 * Real.pi), pedPreferredVec ε uF uC = unitVelocityVec θP :=
  ⟨polarAngle _, polarAngle_mem_Ico _, (unitVelocityVec_polarAngle (norm_pedPreferredVec hne)).symm⟩

/-- Interaction-based preferred angle $\theta_P(t, \mathbf{x}, \theta_h, \theta_k) \in [0, 2\pi)$
combining herding along field direction `k` and congestion avoidance along
`leastCongestedDir ρ t x h` with stress weight $\varepsilon$. -/
noncomputable def pedPreferredAngle {Nd : ℕ} (ε : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (h k : Fin Nd) : ℝ :=
  polarAngle (pedPreferredVec ε (unitVelocityVec (discreteAngle Nd k))
    (unitVelocityVec (discreteAngle Nd (leastCongestedDir ρ t x h))))
theorem pedPreferredAngle_def {Nd : ℕ} (ε : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (h k : Fin Nd) :
    pedPreferredAngle ε ρ t x h k =
      polarAngle (pedPreferredVec ε (unitVelocityVec (discreteAngle Nd k))
        (unitVelocityVec (discreteAngle Nd (leastCongestedDir ρ t x h)))) := rfl

/-- `pedPreferredAngle ε ρ t x h k` always lies in $[0, 2\pi)$. -/
theorem pedPreferredAngle_mem_Ico {Nd : ℕ} (ε : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (h k : Fin Nd) :
    pedPreferredAngle ε ρ t x h k ∈ Set.Ico 0 (2 * Real.pi) := polarAngle_mem_Ico _

/-- Whenever the unnormalized pedestrian preferred vector is nonzero, `unitVelocityVec` at
`pedPreferredAngle` recovers `pedPreferredVec`. -/
theorem unitVelocityVec_pedPreferredAngle {Nd : ℕ} {ε : ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)} {h k : Fin Nd}
    (hne : pedPreferredRaw ε (unitVelocityVec (discreteAngle Nd k))
      (unitVelocityVec (discreteAngle Nd (leastCongestedDir ρ t x h))) ≠ 0) :
    unitVelocityVec (pedPreferredAngle ε ρ t x h k) =
      pedPreferredVec ε (unitVelocityVec (discreteAngle Nd k))
        (unitVelocityVec (discreteAngle Nd (leastCongestedDir ρ t x h))) := by
  rw [pedPreferredAngle_def]
  exact unitVelocityVec_polarAngle (norm_pedPreferredVec hne)

/-- Pedestrian-interaction transition probability $\mathcal{B}_{h k}(i)[\rho]$ for a candidate
pedestrian moving in direction $h$ interacting with a field pedestrian in direction $k$, with
interaction-preferred angle $\theta_P$. -/
noncomputable def pedTransitionProb {Nd : ℕ} (α θP ρVal : ℝ) (h i : Fin Nd) : ℝ :=
  (if i = closestAdjDir h θP then transitionBeta Nd α (discreteAngle Nd h) θP * ρVal else 0) +
  (if i = h then 1 - transitionBeta Nd α (discreteAngle Nd h) θP * ρVal else 0)
theorem pedTransitionProb_def {Nd : ℕ} (α θP ρVal : ℝ) (h i : Fin Nd) :
    pedTransitionProb α θP ρVal h i =
      (if i = closestAdjDir h θP then transitionBeta Nd α (discreteAngle Nd h) θP * ρVal else 0) +
      (if i = h then 1 - transitionBeta Nd α (discreteAngle Nd h) θP * ρVal else 0) := rfl

/-- Exact row-stochasticity of the pedestrian transition table:
$\sum_{i=1}^{N_d} \mathcal{B}_{h k}(i)[\rho] = 1$ unconditionally. -/
@[simp, grind =]
theorem sum_pedTransitionProb {Nd : ℕ} (α θP ρVal : ℝ) (h : Fin Nd) :
    ∑ i : Fin Nd, pedTransitionProb α θP ρVal h i = 1 := by
  simp_rw [pedTransitionProb_def, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]; ring

/-- Every entry `pedTransitionProb α θP ρVal h i` lies in $[0, 1]$ whenever
$\alpha, \rho \in [0, 1]$ and $\theta_P \in [0, 2\pi)$. -/
theorem pedTransitionProb_mem_Icc {Nd : ℕ} {α θP ρVal : ℝ} (hα : α ∈ Set.Icc 0 1)
    (hρ : ρVal ∈ Set.Icc 0 1) (hP : θP ∈ Set.Ico 0 (2 * Real.pi)) (h i : Fin Nd) :
    pedTransitionProb α θP ρVal h i ∈ Set.Icc 0 1 := by
  have hNd : NeZero Nd := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt h.isLt)⟩
  obtain ⟨hb0, hb1⟩ := transitionBeta_mem_Icc (Nd := Nd) hα (discreteAngle_mem_Ico h) hP
  have hmul0 := mul_nonneg hb0 hρ.1
  have hmul1 : transitionBeta Nd α (discreteAngle Nd h) θP * ρVal ≤ 1 :=
    (mul_le_mul_of_nonneg_left hρ.2 hb0).trans (by linarith)
  rw [pedTransitionProb_def]; split_ifs <;> constructor <;> linarith

/-- When the interaction preferred direction matches the current angle $\theta_h$, the pedestrian
keeps direction $h$ with probability $1$ ($\mathcal{B}_{hk}(i) = \delta_{h,i}$). -/
theorem pedTransitionProb_self_angle {Nd : ℕ} (α ρVal : ℝ) (h i : Fin Nd) :
    pedTransitionProb α (discreteAngle Nd h) ρVal h i = if i = h then 1 else 0 := by
  have hNd : NeZero Nd := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt h.isLt)⟩
  rw [pedTransitionProb_def, transitionBeta_self, zero_mul]; split_ifs <;> ring

end TransitionTables

/-! ### 3. Kinetic Crowd Balance PDE and Macroscopic Mass Conservation

Formalization of the kinetic crowd balance system (`\label{eq:model}`,
`crowd_dynamics_v2.tex:547–548`, where eq. (5) writes $n$ as the summation upper limit in place
of $N_d$) and its macroscopic mass-conservation consequence. -/

section KineticPDE

/-- Geometric interaction rate $\mu[\rho] = 1 - \rho$. -/
def geomInteractionRate (ρ : ℝ) : ℝ := 1 - ρ
theorem geomInteractionRate_def (ρ : ℝ) : geomInteractionRate ρ = 1 - ρ := rfl

/-- Pedestrian binary interaction rate $\eta[\rho] = \rho$. -/
def pedInteractionRate (ρ : ℝ) : ℝ := ρ
theorem pedInteractionRate_def (ρ : ℝ) : pedInteractionRate ρ = ρ := rfl

/-- Geometric (wall/exit/obstacle) collision operator
$\mathcal{J}_G^i[f](t, \mathbf{x}) = \mu[\rho]\bigl(\sum_h \mathcal{A}_h(i)\,f^h - f^i\bigr)$. -/
def geomInteractionOp {Nd : ℕ} (A : Fin Nd → Fin Nd → ℝ)
    (f : Fin Nd → ℝ) (i : Fin Nd) : ℝ :=
  geomInteractionRate (∑ j : Fin Nd, f j) * ((∑ h : Fin Nd, A h i * f h) - f i)
theorem geomInteractionOp_def {Nd : ℕ} (A : Fin Nd → Fin Nd → ℝ)
    (f : Fin Nd → ℝ) (i : Fin Nd) :
    geomInteractionOp A f i =
      geomInteractionRate (∑ j : Fin Nd, f j) * ((∑ h : Fin Nd, A h i * f h) - f i) := rfl

/-- Pedestrian-interaction collision operator
$\mathcal{J}_P^i[f](t, \mathbf{x}) = \eta[\rho]\bigl(\sum_{h,k} \mathcal{B}_{hk}(i)[\rho]\,f^h f^k
- f^i \rho\bigr)$. -/
def pedInteractionOp {Nd : ℕ} (B : Fin Nd → Fin Nd → Fin Nd → ℝ)
    (f : Fin Nd → ℝ) (i : Fin Nd) : ℝ :=
  let ρ := ∑ j : Fin Nd, f j
  pedInteractionRate ρ * ((∑ h : Fin Nd, ∑ k : Fin Nd, B h k i * f h * f k) - f i * ρ)
theorem pedInteractionOp_def {Nd : ℕ} (B : Fin Nd → Fin Nd → Fin Nd → ℝ)
    (f : Fin Nd → ℝ) (i : Fin Nd) :
    pedInteractionOp B f i =
      pedInteractionRate (∑ j : Fin Nd, f j) *
        ((∑ h : Fin Nd, ∑ k : Fin Nd, B h k i * f h * f k) -
          f i * (∑ j : Fin Nd, f j)) := rfl

/-- Total interaction balance $\mathcal{J}^i[f] = \mathcal{J}_G^i[f] + \mathcal{J}_P^i[f]$. -/
def totalInteractionOp {Nd : ℕ} (A : Fin Nd → Fin Nd → ℝ)
    (B : Fin Nd → Fin Nd → Fin Nd → ℝ) (f : Fin Nd → ℝ) (i : Fin Nd) : ℝ :=
  geomInteractionOp A f i + pedInteractionOp B f i
theorem totalInteractionOp_def {Nd : ℕ} (A : Fin Nd → Fin Nd → ℝ)
    (B : Fin Nd → Fin Nd → Fin Nd → ℝ) (f : Fin Nd → ℝ) (i : Fin Nd) :
    totalInteractionOp A B f i = geomInteractionOp A f i + pedInteractionOp B f i := rfl

/-- Exact mass-conservation identity for the geometric interaction operator whenever each row of
`A` sums to $1$: $\sum_i \mathcal{J}_G^i[f] = 0$. -/
theorem sum_geomInteractionOp_eq_zero {Nd : ℕ} {A : Fin Nd → Fin Nd → ℝ}
    (hA : ∀ h, ∑ i : Fin Nd, A h i = 1) (f : Fin Nd → ℝ) :
    ∑ i : Fin Nd, geomInteractionOp A f i = 0 := by
  simp_rw [geomInteractionOp_def, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  have hrow : ∑ h : Fin Nd, ∑ i : Fin Nd, A h i * f h = ∑ h : Fin Nd, f h :=
    Finset.sum_congr rfl fun h _ ↦ by rw [← Finset.sum_mul, hA h, one_mul]
  rw [hrow, sub_self, mul_zero]

/-- Exact mass-conservation identity for the pedestrian interaction operator whenever each row of
`B` sums to $1$: $\sum_i \mathcal{J}_P^i[f] = 0$. -/
theorem sum_pedInteractionOp_eq_zero {Nd : ℕ} {B : Fin Nd → Fin Nd → Fin Nd → ℝ}
    (hB : ∀ h k, ∑ i : Fin Nd, B h k i = 1) (f : Fin Nd → ℝ) :
    ∑ i : Fin Nd, pedInteractionOp B f i = 0 := by
  simp_rw [pedInteractionOp_def, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hswap : ∑ i : Fin Nd, ∑ h : Fin Nd, ∑ k : Fin Nd, B h k i * f h * f k =
      ∑ h : Fin Nd, ∑ k : Fin Nd, (∑ i : Fin Nd, B h k i) * (f h * f k) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.sum_mul]
  have hprod : ∑ h : Fin Nd, ∑ k : Fin Nd, (∑ i : Fin Nd, B h k i) * (f h * f k) =
      (∑ h : Fin Nd, f h) * (∑ k : Fin Nd, f k) := by
    simp_rw [hB, one_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hswap, hprod, sub_self, mul_zero]

/-- Exact mass-conservation identity for the total interaction operator $\mathcal{J} =
\mathcal{J}_G + \mathcal{J}_P$ for any row-stochastic transition tables `A` and `B`. -/
theorem sum_totalInteractionOp_eq_zero {Nd : ℕ} {A : Fin Nd → Fin Nd → ℝ}
    {B : Fin Nd → Fin Nd → Fin Nd → ℝ}
    (hA : ∀ h, ∑ i : Fin Nd, A h i = 1) (hB : ∀ h k, ∑ i : Fin Nd, B h k i = 1)
    (f : Fin Nd → ℝ) :
    ∑ i : Fin Nd, totalInteractionOp A B f i = 0 := by
  simp_rw [totalInteractionOp_def, Finset.sum_add_distrib]
  rw [sum_geomInteractionOp_eq_zero hA f, sum_pedInteractionOp_eq_zero hB f, add_zero]

/-- Unconditional mass conservation of `totalInteractionOp` specialized to the wall and pedestrian
transition tables `wallTransitionProb` and `pedTransitionProb`. -/
theorem sum_totalInteractionOp_wall_ped_eq_zero {Nd : ℕ} (α : ℝ) (θG : Fin Nd → ℝ)
    (θP : Fin Nd → Fin Nd → ℝ) (f : Fin Nd → ℝ) :
    ∑ i : Fin Nd, totalInteractionOp (fun h i ↦ wallTransitionProb α (θG h) h i)
      (fun h k i ↦ pedTransitionProb α (θP h k) (∑ j : Fin Nd, f j) h i) f i = 0 :=
  sum_totalInteractionOp_eq_zero (fun h ↦ sum_wallTransitionProb α (θG h) h)
    (fun h k ↦ sum_pedTransitionProb α (θP h k) (∑ j : Fin Nd, f j) h) f

/-- Spatial divergence $\nabla \cdot F(\mathbf{x}) = \partial_x F_0(\mathbf{x}) +
\partial_y F_1(\mathbf{x})$ of a 2D vector field $F : \mathbb{R}^2 \to \mathbb{R}^2$. -/
noncomputable def spatialDiv2D
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ (fun y ↦ F y 0) x (EuclideanSpace.single 0 1) +
    fderiv ℝ (fun y ↦ F y 1) x (EuclideanSpace.single 1 1)
theorem spatialDiv2D_def
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    spatialDiv2D F x =
      fderiv ℝ (fun y ↦ F y 0) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ F y 1) x (EuclideanSpace.single 1 1) := rfl

/-- Spatial divergence is additive on pairs of pointwise differentiable vector fields. -/
theorem spatialDiv2D_add {F G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    spatialDiv2D (fun y ↦ F y + G y) x = spatialDiv2D F x + spatialDiv2D G x := by
  have hF0 : DifferentiableAt ℝ (fun y ↦ F y 0) x := (differentiableAt_piLp 2).mp hF 0
  have hG0 : DifferentiableAt ℝ (fun y ↦ G y 0) x := (differentiableAt_piLp 2).mp hG 0
  have hF1 : DifferentiableAt ℝ (fun y ↦ F y 1) x := (differentiableAt_piLp 2).mp hF 1
  have hG1 : DifferentiableAt ℝ (fun y ↦ G y 1) x := (differentiableAt_piLp 2).mp hG 1
  simp only [spatialDiv2D_def, PiLp.add_apply]
  rw [fderiv_fun_add hF0 hG0, fderiv_fun_add hF1 hG1]; simp only [add_apply]; ring

/-- Spatial divergence distributes over finite sums of differentiable vector fields. -/
theorem spatialDiv2D_sum {ι : Type*} (s : Finset ι)
    {F : ι → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    spatialDiv2D (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, spatialDiv2D (F i) x := by
  have h0 : ∀ i ∈ s, DifferentiableAt ℝ (fun y ↦ F i y 0) x :=
    fun i hi ↦ (differentiableAt_piLp 2).mp (hF i hi) 0
  have h1 : ∀ i ∈ s, DifferentiableAt ℝ (fun y ↦ F i y 1) x :=
    fun i hi ↦ (differentiableAt_piLp 2).mp (hF i hi) 1
  have hsum0 : (fun y ↦ (∑ i ∈ s, F i y) 0) = fun y ↦ ∑ i ∈ s, F i y 0 := funext fun y ↦ by simp
  have hsum1 : (fun y ↦ (∑ i ∈ s, F i y) 1) = fun y ↦ ∑ i ∈ s, F i y 1 := funext fun y ↦ by simp
  rw [spatialDiv2D_def, hsum0, hsum1, fderiv_fun_sum h0, fderiv_fun_sum h1]
  simp only [FunLike.coe_sum, Finset.sum_apply, spatialDiv2D_def, Finset.sum_add_distrib]

/-- Directional pedestrian flux vector $f^i(t, \mathbf{x})\,\mathbf{v}^i[\rho](t, \mathbf{x})$
with speed `walkingSpeed α (localDensity f t x)` along direction `discreteAngle Nd i`. -/
noncomputable def crowdFluxVec {Nd : ℕ} (α : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin Nd) : EuclideanSpace ℝ (Fin 2) :=
  f t x i • velocityVec (walkingSpeed α (localDensity f t x)) (discreteAngle Nd i)
theorem crowdFluxVec_def {Nd : ℕ} (α : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin Nd) :
    crowdFluxVec α f t x i =
      f t x i • velocityVec (walkingSpeed α (localDensity f t x)) (discreteAngle Nd i) := rfl

@[simp, grind =]
theorem crowdFluxVec_apply_zero {Nd : ℕ} (α : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin Nd) :
    crowdFluxVec α f t x i 0 =
      walkingSpeed α (localDensity f t x) * Real.cos (discreteAngle Nd i) * f t x i := by
  rw [crowdFluxVec_def, PiLp.smul_apply, smul_eq_mul, velocityVec_apply_zero]; ring

@[simp, grind =]
theorem crowdFluxVec_apply_one {Nd : ℕ} (α : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin Nd) :
    crowdFluxVec α f t x i 1 =
      walkingSpeed α (localDensity f t x) * Real.sin (discreteAngle Nd i) * f t x i := by
  rw [crowdFluxVec_def, PiLp.smul_apply, smul_eq_mul, velocityVec_apply_one]; ring

/-- Solution predicate for the kinetic crowd dynamics PDE system: for every $t \in [t_0, t_1]$,
$\mathbf{x} \in \Omega$, and direction $i \in \mathrm{Fin}\,N_d$, the directional flux is
spatially differentiable and
$\partial_t f^i + \nabla \cdot (f^i \mathbf{v}^i[\rho]) = \mathcal{J}_G^i + \mathcal{J}_P^i$. -/
def IsCrowdKineticSolution {Nd : ℕ} (α : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → Fin Nd → ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → Fin Nd → Fin Nd → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (t₀ t₁ : ℝ) : Prop :=
  ∀ t ∈ Set.Icc t₀ t₁, ∀ x ∈ Ω, ∀ i : Fin Nd,
    DifferentiableAt ℝ (fun y ↦ crowdFluxVec α f t y i) x ∧
    HasDerivWithinAt (fun s ↦ f s x i)
      (-spatialDiv2D (fun y ↦ crowdFluxVec α f t y i) x +
        totalInteractionOp (A t x) (B t x) (f t x) i)
      (Set.Icc t₀ t₁) t

@[simp, grind =]
theorem isCrowdKineticSolution_iff {Nd : ℕ} (α : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → Fin Nd → ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → Fin Nd → Fin Nd → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (t₀ t₁ : ℝ) :
    IsCrowdKineticSolution α A B f Ω t₀ t₁ ↔
      ∀ t ∈ Set.Icc t₀ t₁, ∀ x ∈ Ω, ∀ i : Fin Nd,
        DifferentiableAt ℝ (fun y ↦ crowdFluxVec α f t y i) x ∧
        HasDerivWithinAt (fun s ↦ f s x i)
          (-spatialDiv2D (fun y ↦ crowdFluxVec α f t y i) x +
            totalInteractionOp (A t x) (B t x) (f t x) i)
          (Set.Icc t₀ t₁) t := Iff.rfl

/-- Macroscopic continuity equation: for any solution of `IsCrowdKineticSolution` with
row-stochastic `A` and `B`, the local density satisfies
$\partial_t \rho(t, \mathbf{x}) + \nabla \cdot \bigl(\sum_{i=1}^{N_d} f^i \mathbf{v}^i[\rho]\bigr)
= 0$ on $[t_0, t_1]$. -/
theorem localDensity_hasDerivWithinAt_neg_div_flux {Nd : ℕ} {α : ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → Fin Nd → ℝ}
    {B : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → Fin Nd → Fin Nd → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {t₀ t₁ : ℝ}
    (hsol : IsCrowdKineticSolution α A B f Ω t₀ t₁)
    (hA : ∀ t ∈ Set.Icc t₀ t₁, ∀ x ∈ Ω, ∀ h, ∑ i : Fin Nd, A t x h i = 1)
    (hB : ∀ t ∈ Set.Icc t₀ t₁, ∀ x ∈ Ω, ∀ h k, ∑ i : Fin Nd, B t x h k i = 1)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    HasDerivWithinAt (fun s ↦ localDensity f s x)
      (-spatialDiv2D (fun y ↦ ∑ i : Fin Nd, crowdFluxVec α f t y i) x)
      (Set.Icc t₀ t₁) t := by
  have hsum : HasDerivWithinAt (fun s ↦ ∑ i : Fin Nd, f s x i)
      (∑ i : Fin Nd, (-spatialDiv2D (fun y ↦ crowdFluxVec α f t y i) x +
        totalInteractionOp (A t x) (B t x) (f t x) i))
      (Set.Icc t₀ t₁) t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ (hsol t ht x hx i).2
  have hderiv_eq : (∑ i : Fin Nd, (-spatialDiv2D (fun y ↦ crowdFluxVec α f t y i) x +
      totalInteractionOp (A t x) (B t x) (f t x) i)) =
      -spatialDiv2D (fun y ↦ ∑ i : Fin Nd, crowdFluxVec α f t y i) x := by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib,
      sum_totalInteractionOp_eq_zero (hA t ht x hx) (hB t ht x hx) (f t x), add_zero,
      ← spatialDiv2D_sum Finset.univ (fun i _ ↦ (hsol t ht x hx i).1)]
  simpa only [localDensity_def, hderiv_eq] using hsum

/-- Unconditional specialization of the macroscopic continuity equation to `wallTransitionProb`
and `pedTransitionProb`. -/
theorem localDensity_hasDerivWithinAt_neg_div_flux_wall_ped {Nd : ℕ} {α : ℝ}
    {θG : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ}
    {θP : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → Fin Nd → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {t₀ t₁ : ℝ}
    (hsol : IsCrowdKineticSolution α
      (fun t x h i ↦ wallTransitionProb α (θG t x h) h i)
      (fun t x h k i ↦ pedTransitionProb α (θP t x h k) (localDensity f t x) h i)
      f Ω t₀ t₁)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    HasDerivWithinAt (fun s ↦ localDensity f s x)
      (-spatialDiv2D (fun y ↦ ∑ i : Fin Nd, crowdFluxVec α f t y i) x)
      (Set.Icc t₀ t₁) t :=
  localDensity_hasDerivWithinAt_neg_div_flux hsol
    (fun t _ x _ h ↦ sum_wallTransitionProb α (θG t x h) h)
    (fun t _ x _ h k ↦ sum_pedTransitionProb α (θP t x h k) (localDensity f t x) h)
    ht hx

/-- Closed-loop macroscopic continuity equation coupling the geometric and pedestrian preferred
angles (`geomPreferredAngle` and `pedPreferredAngle`) directly into the kinetic crowd system
`IsCrowdKineticSolution`. -/
theorem localDensity_hasDerivWithinAt_neg_div_flux_closed {Nd : ℕ} {α ε : ℝ}
    {E W : Set (EuclideanSpace ℝ (Fin 2))}
    {xE : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {uW : EuclideanSpace ℝ (Fin 2) → Fin Nd → EuclideanSpace ℝ (Fin 2)}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {t₀ t₁ : ℝ}
    (hsol : IsCrowdKineticSolution α
      (fun _ x h i ↦ wallTransitionProb α (geomPreferredAngle E W xE uW x h) h i)
      (fun t x h k i ↦
        pedTransitionProb α (pedPreferredAngle ε (localDensity f) t x h k)
          (localDensity f t x) h i)
      f Ω t₀ t₁)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    HasDerivWithinAt (fun s ↦ localDensity f s x)
      (-spatialDiv2D (fun y ↦ ∑ i : Fin Nd, crowdFluxVec α f t y i) x)
      (Set.Icc t₀ t₁) t :=
  localDensity_hasDerivWithinAt_neg_div_flux_wall_ped hsol ht hx

/-- Closed-loop macroscopic continuity theorem incorporating exit-minimizer selection
`∀ x ∈ Ω, IsExitMinimizer E x (xE x)` and unit wall-tangent normalization
`∀ x ∈ Ω, ∀ h, ‖uW x h‖ = 1` alongside the kinetic PDE balance. -/
theorem localDensity_hasDerivWithinAt_neg_div_flux_closed_geom {Nd : ℕ} {α ε : ℝ}
    {E W : Set (EuclideanSpace ℝ (Fin 2))}
    {xE : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {uW : EuclideanSpace ℝ (Fin 2) → Fin Nd → EuclideanSpace ℝ (Fin 2)}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {t₀ t₁ : ℝ}
    (hxE : ∀ x ∈ Ω, IsExitMinimizer E x (xE x))
    (huW : ∀ x ∈ Ω, ∀ h, ‖uW x h‖ = 1)
    (hsol : IsCrowdKineticSolution α
      (fun _ x h i ↦ wallTransitionProb α (geomPreferredAngle E W xE uW x h) h i)
      (fun t x h k i ↦
        pedTransitionProb α (pedPreferredAngle ε (localDensity f) t x h k)
          (localDensity f t x) h i)
      f Ω t₀ t₁)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    IsExitMinimizer E x (xE x) ∧ (∀ h, ‖uW x h‖ = 1) ∧
      HasDerivWithinAt (fun s ↦ localDensity f s x)
        (-spatialDiv2D (fun y ↦ ∑ i : Fin Nd, crowdFluxVec α f t y i) x)
        (Set.Icc t₀ t₁) t :=
  ⟨hxE x hx, huW x hx, localDensity_hasDerivWithinAt_neg_div_flux_closed hsol ht hx⟩

/-- Unconditional, non-degenerate joint-hypothesis witness for the closed-loop kinetic crowd
system (`IsCrowdKineticSolution`) on $\Omega = \mathbb{R}^2$, $[t_0, t_1] = [0, 1]$, $\alpha = 1$,
and $N_d = 8$, with strictly positive directional densities $f^i \equiv 1/16$ and macroscopic
density $\rho \equiv 1/2 \in (0, 1)$. -/
theorem exists_nontrivial_crowdKineticSolution :
    ∃ (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ)
      (θG : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ)
      (θP : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 8 → Fin 8 → ℝ),
      IsCrowdKineticSolution 1
        (fun t x h i ↦ wallTransitionProb 1 (θG t x h) h i)
        (fun t x h k i ↦ pedTransitionProb 1 (θP t x h k) (localDensity f t x) h i)
        f Set.univ 0 1 ∧
      (∀ t x, localDensity f t x = 1 / 2) ∧
      (∀ t x i, 0 < f t x i) := by
  let f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ := fun _ _ _ ↦ (1 / 16 : ℝ)
  let θG : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 8 → ℝ := fun _ _ h ↦ discreteAngle 8 h
  let θP : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 8 → Fin 8 → ℝ := fun _ _ h _ ↦ discreteAngle 8 h
  have hρ : ∀ t x, localDensity f t x = 1 / 2 := fun t x ↦ by
    simp [localDensity_def, f]; norm_num
  refine ⟨f, θG, θP, ?_, hρ, fun _ _ _ ↦ by norm_num [f]⟩
  intro t _ x _ i
  have hflux_const : (fun y ↦ crowdFluxVec 1 f t y i) =
      fun _ ↦ (1 / 16 : ℝ) • velocityVec (walkingSpeed 1 (1 / 2)) (discreteAngle 8 i) :=
    funext fun y ↦ by rw [crowdFluxVec_def, hρ t y]
  have hdiff : DifferentiableAt ℝ (fun y ↦ crowdFluxVec 1 f t y i) x := by
    rw [hflux_const]; exact differentiableAt_const _
  have hdiv : spatialDiv2D (fun y ↦ crowdFluxVec 1 f t y i) x = 0 := by
    have h0 : (fun y ↦ crowdFluxVec 1 f t y i 0) =
        fun _ ↦ ((1 / 16 : ℝ) • velocityVec (walkingSpeed 1 (1 / 2)) (discreteAngle 8 i)) 0 :=
      funext fun y ↦ congrArg (fun g ↦ g y 0) hflux_const
    have h1 : (fun y ↦ crowdFluxVec 1 f t y i 1) =
        fun _ ↦ ((1 / 16 : ℝ) • velocityVec (walkingSpeed 1 (1 / 2)) (discreteAngle 8 i)) 1 :=
      funext fun y ↦ congrArg (fun g ↦ g y 1) hflux_const
    simp only [spatialDiv2D_def, h0, h1, fderiv_const_apply, zero_apply, add_zero]
  have hop : totalInteractionOp
      (fun h j ↦ wallTransitionProb 1 (θG t x h) h j)
      (fun h k j ↦ pedTransitionProb 1 (θP t x h k) (localDensity f t x) h j) (f t x) i = 0 := by
    simp only [totalInteractionOp_def, geomInteractionOp_def, pedInteractionOp_def, θG, θP,
      wallTransitionProb_self_angle, pedTransitionProb_self_angle, f]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      sub_self, mul_zero, zero_add]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  refine ⟨hdiff, ?_⟩
  rw [hdiv, hop, neg_zero, add_zero]
  exact hasDerivWithinAt_const t (Set.Icc 0 1) (1 / 16 : ℝ)

end KineticPDE

end Papers.arxiv_2103_15151
