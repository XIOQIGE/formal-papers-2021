module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yekini Shehu, Olaniyi S. Iyiola, Xiao-Huan
   Li, Qiao-Li Dong, "Convergence Analysis of Projection Method for Variational Inequalities",
   arXiv:2101.09081 (v1), https://arxiv.org/abs/2101.09081, DOI:
   https://doi.org/10.1007/s40314-019-0955-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Optimization.GameTheory.GeneralizedMonotonicity
public import PaperLib.Optimization.GameTheory.ParametricVariationalInequality
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Operator Classes, Hilbert Metric Projections, and Convergence Preliminaries

This module formalizes Sections 1 and 2 of Yekini Shehu, Olaniyi S. Iyiola, Xiao-Huan Li, and
Qiao-Li Dong, *Convergence Analysis of Projection Method for Variational Inequalities*
(`arXiv:2101.09081v1`), establishing the operator classes, variational inequality solution sets,
metric projection identities, scalar inertial convergence recurrence, Opial's weak convergence
principle, Lipschitz sublevel-set distance lower bounds, bounded-image preservation under uniform
continuity on bounded sets, and Minty's dual characterization in real Hilbert spaces.

## Main declarations

- **Section 1 operator classes and variational inequality solution set**:
  - `GameTheory.viSolSet` (reused from
    `PaperLib.Optimization.GameTheory.ParametricVariationalInequality`),
    `Papers.arxiv_2101_09081.mem_viSolSet_iff`,
    `Papers.arxiv_2101_09081.mem_of_mem_viSolSet`,
    `Papers.arxiv_2101_09081.inner_nonneg_of_mem_viSolSet`: Stampacchia variational inequality
    solution set $\mathrm{SOL}$ for $\mathrm{VI}(F, C)$.
  - `Papers.arxiv_2101_09081.IsLipschitzOperatorOn`,
    `Papers.arxiv_2101_09081.isLipschitzOperatorOn_def`,
    `Papers.arxiv_2101_09081.isLipschitzOperatorOn_iff`,
    `Papers.arxiv_2101_09081.IsLipschitzOperatorOn.mono`,
    `Papers.arxiv_2101_09081.uniformContinuousOn_of_isLipschitzOperatorOn`:
    Lipschitz continuity on subsets with real modulus $L$.
  - `Papers.arxiv_2101_09081.IsSeqWeaklyContinuousOn`,
    `Papers.arxiv_2101_09081.isSeqWeaklyContinuousOn_def`,
    `Papers.arxiv_2101_09081.isSeqWeaklyContinuousOn_iff`,
    `Papers.arxiv_2101_09081.IsSeqWeaklyContinuousOn.mono`,
    `Papers.arxiv_2101_09081.IsSeqWeaklyContinuous`,
    `Papers.arxiv_2101_09081.isSeqWeaklyContinuous_def`,
    `Papers.arxiv_2101_09081.isSeqWeaklyContinuous_iff`,
    `Papers.arxiv_2101_09081.IsSeqWeaklyContinuous.isSeqWeaklyContinuousOn`: sequential weak
    continuity on subsets and globally on $H$.
  - `Papers.arxiv_2101_09081.IsUniformContinuousOnBounded`,
    `Papers.arxiv_2101_09081.isUniformContinuousOnBounded_def`,
    `Papers.arxiv_2101_09081.isUniformContinuousOnBounded_iff`,
    `Papers.arxiv_2101_09081.IsUniformContinuousOnBounded.mono`,
    `Papers.arxiv_2101_09081.IsLipschitzOperatorOn.isUniformContinuousOnBounded`,
    `Papers.arxiv_2101_09081.IsUniformContinuousOnBounded.continuousOn`: uniform continuity on
    bounded subsets of $C$ and resulting continuity on $C$.
- **Section 2 metric projection preliminaries and weak sequential closure**:
  - `Papers.arxiv_2101_09081.nearestPointProj_eq_hilbertProjection`,
    `Papers.arxiv_2101_09081.nearestPointProj_mem_of_isClosed_convex`,
    `Papers.arxiv_2101_09081.nearestPointProj_eq_self_of_mem`,
    `Papers.arxiv_2101_09081.lipschitzWith_one_nearestPointProj`,
    `Papers.arxiv_2101_09081.continuous_nearestPointProj`,
    `Papers.arxiv_2101_09081.norm_nearestPointProj_sub_sq_le_inner`,
    `Papers.arxiv_2101_09081.norm_nearestPointProj_sub_sq_le_sub_sq`,
    `Papers.arxiv_2101_09081.norm_sub_nearestPointProj_sq_le_inner`,
    `Papers.arxiv_2101_09081.eq_nearestPointProj_iff_inner_le_zero`,
    `Papers.arxiv_2101_09081.inner_sub_nearestPointProj_le_zero`,
    `Papers.arxiv_2101_09081.infDist_eq_norm_sub_nearestPointProj`,
    `Papers.arxiv_2101_09081.norm_nearestPointProj_sub_sq_le`,
    `Papers.arxiv_2101_09081.mem_of_tendsto_toWeakSpace_of_isClosed_convex`.
- **Section 2 inner-product, inertial, Opial, sublevel-distance, boundedness, and Minty lemmas**:
  - `Papers.arxiv_2101_09081.norm_add_sq_eq`, `Papers.arxiv_2101_09081.two_mul_inner_sub_eq`,
    `Papers.arxiv_2101_09081.norm_affine_combo_sq_eq`: inner-product norm identities.
  - `Papers.arxiv_2101_09081.alvarez_inertial_convergence`: Alvarez's scalar inertial sequence
    convergence lemma.
  - `Papers.arxiv_2101_09081.opial_existsUnique_weak_convergence`,
    `Papers.arxiv_2101_09081.opial_weak_convergence`: Opial's weak convergence lemma in
    arbitrary real Hilbert spaces.
  - `Papers.arxiv_2101_09081.inv_mul_max_le_infDist_sublevel_on`,
    `Papers.arxiv_2101_09081.inv_mul_max_le_infDist_sublevel`,
    `Papers.arxiv_2101_09081.exists_counterexample_lemma_2_4`: sharp relative and global Lipschitz
    sublevel distance bounds and a counterexample to the hybrid statement.
  - `Papers.arxiv_2101_09081.isBounded_image_of_uniformContinuousOn_bounded_convex`,
    `Papers.arxiv_2101_09081.isBounded_image_of_uniformContinuousOn_bounded`: boundedness of
    images of bounded sets under operators uniformly continuous on bounded sets.
  - `Papers.arxiv_2101_09081.mem_viSolSet_iff_minty`,
    `Papers.arxiv_2101_09081.mem_viSolSet_iff_minty_of_pseudoMonotone`,
    `Papers.arxiv_2101_09081.mem_viSolSet_iff_nearestPointProj_eq`: Minty variational inequality
    equivalences for monotone and pseudo-monotone operators and projected fixed-point
    characterization.

## Source correspondence

Anchored to `YN_Weak-PseudoVI_012018__1_.tex` (`arXiv:2101.09081v1`, Sections 1–2):

- Section 1 (`YN_Weak-PseudoVI_012018__1_.tex:98-183`):
  - Definition 1.1 (`YN_Weak-PseudoVI_012018__1_.tex:129-144`): monotonicity reuses
    `GameTheory.IsMonotoneOperatorOn` (and pseudo-monotonicity reuses
    `GameTheory.IsPseudoMonotoneOperatorOn`); Lipschitz continuity on $X$ is
    `Papers.arxiv_2101_09081.IsLipschitzOperatorOn`
    (`Papers.arxiv_2101_09081.isLipschitzOperatorOn_def`,
    `Papers.arxiv_2101_09081.isLipschitzOperatorOn_iff`,
    `Papers.arxiv_2101_09081.IsLipschitzOperatorOn.mono`,
    `Papers.arxiv_2101_09081.uniformContinuousOn_of_isLipschitzOperatorOn`); sequential weak
    continuity is `Papers.arxiv_2101_09081.IsSeqWeaklyContinuousOn` and
    `Papers.arxiv_2101_09081.IsSeqWeaklyContinuous`
    (`Papers.arxiv_2101_09081.isSeqWeaklyContinuousOn_def`,
    `Papers.arxiv_2101_09081.isSeqWeaklyContinuousOn_iff`,
    `Papers.arxiv_2101_09081.IsSeqWeaklyContinuousOn.mono`,
    `Papers.arxiv_2101_09081.isSeqWeaklyContinuous_def`,
    `Papers.arxiv_2101_09081.isSeqWeaklyContinuous_iff`,
    `Papers.arxiv_2101_09081.IsSeqWeaklyContinuous.isSeqWeaklyContinuousOn`); uniform continuity
    on bounded subsets is `Papers.arxiv_2101_09081.IsUniformContinuousOnBounded`
    (`Papers.arxiv_2101_09081.isUniformContinuousOnBounded_def`,
    `Papers.arxiv_2101_09081.isUniformContinuousOnBounded_iff`,
    `Papers.arxiv_2101_09081.IsUniformContinuousOnBounded.mono`,
    `Papers.arxiv_2101_09081.IsLipschitzOperatorOn.isUniformContinuousOnBounded`,
    `Papers.arxiv_2101_09081.IsUniformContinuousOnBounded.continuousOn`).
  - Variational inequality $\mathrm{VI}(F, C)$ (Eq. (1), `YN_Weak-PseudoVI_012018__1_.tex:107`):
    `GameTheory.viSolSet`, `Papers.arxiv_2101_09081.mem_viSolSet_iff`,
    `Papers.arxiv_2101_09081.mem_of_mem_viSolSet`,
    `Papers.arxiv_2101_09081.inner_nonneg_of_mem_viSolSet`.
- Section 2 (`YN_Weak-PseudoVI_012018__1_.tex:185-296`):
  - Metric projection $P_C$ (Eqs. (9)–(11), `YN_Weak-PseudoVI_012018__1_.tex:196-206`):
    `Papers.arxiv_2101_09081.nearestPointProj_eq_hilbertProjection`,
    `Papers.arxiv_2101_09081.nearestPointProj_mem_of_isClosed_convex`,
    `Papers.arxiv_2101_09081.nearestPointProj_eq_self_of_mem`,
    `Papers.arxiv_2101_09081.lipschitzWith_one_nearestPointProj`,
    `Papers.arxiv_2101_09081.continuous_nearestPointProj`,
    `Papers.arxiv_2101_09081.norm_nearestPointProj_sub_sq_le_inner`,
    `Papers.arxiv_2101_09081.norm_nearestPointProj_sub_sq_le_sub_sq`,
    `Papers.arxiv_2101_09081.norm_sub_nearestPointProj_sq_le_inner`,
    `Papers.arxiv_2101_09081.eq_nearestPointProj_iff_inner_le_zero`,
    `Papers.arxiv_2101_09081.inner_sub_nearestPointProj_le_zero`,
    `Papers.arxiv_2101_09081.infDist_eq_norm_sub_nearestPointProj`,
    `Papers.arxiv_2101_09081.mem_of_tendsto_toWeakSpace_of_isClosed_convex`.
  - Lemma 2.1 (`YN_Weak-PseudoVI_012018__1_.tex:212-224`):
    `Papers.arxiv_2101_09081.norm_add_sq_eq` (a),
    `Papers.arxiv_2101_09081.two_mul_inner_sub_eq` (b),
    `Papers.arxiv_2101_09081.norm_affine_combo_sq_eq` (c).
  - Lemma 2.2 (`YN_Weak-PseudoVI_012018__1_.tex:226-229`):
    `Papers.arxiv_2101_09081.alvarez_inertial_convergence`.
  - Lemma 2.3 (`YN_Weak-PseudoVI_012018__1_.tex:231-236`):
    `Papers.arxiv_2101_09081.opial_existsUnique_weak_convergence`,
    `Papers.arxiv_2101_09081.opial_weak_convergence`.
  - Lemma 2.4 (`YN_Weak-PseudoVI_012018__1_.tex:244-251`):
    `Papers.arxiv_2101_09081.inv_mul_max_le_infDist_sublevel_on`,
    `Papers.arxiv_2101_09081.inv_mul_max_le_infDist_sublevel`,
    `Papers.arxiv_2101_09081.exists_counterexample_lemma_2_4`.
  - Lemma 2.5 (Eq. (12), `YN_Weak-PseudoVI_012018__1_.tex:253-258`):
    `Papers.arxiv_2101_09081.norm_nearestPointProj_sub_sq_le`.
  - Lemma 2.6 (`YN_Weak-PseudoVI_012018__1_.tex:264-268`):
    `Papers.arxiv_2101_09081.isBounded_image_of_uniformContinuousOn_bounded_convex`,
    `Papers.arxiv_2101_09081.isBounded_image_of_uniformContinuousOn_bounded`.
  - Lemma 2.7 (`YN_Weak-PseudoVI_012018__1_.tex:275-282`):
    `Papers.arxiv_2101_09081.mem_viSolSet_iff_minty`,
    `Papers.arxiv_2101_09081.mem_viSolSet_iff_minty_of_pseudoMonotone`,
    `Papers.arxiv_2101_09081.mem_viSolSet_iff_nearestPointProj_eq`.

## Formalization notes

- **Statement discrepancy in Lemma 2.4 (`YN_Weak-PseudoVI_012018__1_.tex:244-251`)**:
  Lemma 2.4 defines $K := \{x : h(x) \le 0\}$ as an unconstrained sublevel set in the ambient
  Hilbert space $H$ while assuming that $h$ is $\theta$-Lipschitz continuous only on a nonempty
  closed convex subset $C \subseteq H$, concluding $\mathrm{dist}(x, K) \ge \theta^{-1}\max\{h(x),
  0\}$ for all $x \in C$. Because $h$ is unconstrained outside $C$, points in $K \setminus C$ may
  lie strictly closer to $x \in C$ than $\theta^{-1}\max\{h(x), 0\}$; this is witnessed on
  `EuclideanSpace ℝ (Fin 2)` by `Papers.arxiv_2101_09081.exists_counterexample_lemma_2_4`
  using $C = \{u \mid u_1 = 0\}$, $h(u) = 1 - 4 u_1^2$, $\theta = 1$, and $x = 0$, where
  $\mathrm{dist}(0, K) \le 1/2 < 1 = \theta^{-1}\max\{h(0), 0\}$. Both mathematically valid
  formulations—restricting the sublevel set to $\{z \in C \mid h(z) \le 0\}$ under Lipschitz
  continuity on $C$ (`Papers.arxiv_2101_09081.inv_mul_max_le_infDist_sublevel_on`) and assuming
  global Lipschitz continuity on $H$ as used for the affine half-space functional $h_n$ in Lemma 4.2
  (`Papers.arxiv_2101_09081.inv_mul_max_le_infDist_sublevel`)—are formalized and proved here.
-/

public section

namespace Papers.arxiv_2101_09081

open Filter Finset Set Topology
open scoped InnerProductSpace

/-! ### Section 1: Variational Inequality Solution Set and Operator Classes -/

section SolutionSetAndWeakContinuity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pointwise variational inequality characterization of `GameTheory.viSolSet`. -/
theorem mem_viSolSet_iff {C : Set H} {F : H → H} {x : H} :
    x ∈ GameTheory.viSolSet C F ↔ x ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪F x, y - x⟫_ℝ :=
  GameTheory.isVariationalInequalitySol_iff

/-- Every point in `GameTheory.viSolSet C F` belongs to the feasible set `C`. -/
theorem mem_of_mem_viSolSet {C : Set H} {F : H → H} {x : H}
    (hx : x ∈ GameTheory.viSolSet C F) : x ∈ C :=
  (mem_viSolSet_iff.mp hx).1

/-- Every point `x ∈ GameTheory.viSolSet C F` satisfies `0 ≤ ⟪F x, y - x⟫_ℝ` for all
`y ∈ C`. -/
theorem inner_nonneg_of_mem_viSolSet {C : Set H} {F : H → H} {x y : H}
    (hx : x ∈ GameTheory.viSolSet C F) (hy : y ∈ C) : 0 ≤ ⟪F x, y - x⟫_ℝ :=
  (mem_viSolSet_iff.mp hx).2 y hy

/-- Sequential weak continuity of an operator `F : H → H` on a subset `X : Set H`: for every
sequence `u : ℕ → H` in `X` converging weakly to `x ∈ X`, `F ∘ u` converges weakly to `F x`. -/
@[expose] def IsSeqWeaklyContinuousOn (X : Set H) (F : H → H) : Prop :=
  ∀ ⦃u : ℕ → H⦄ ⦃x : H⦄, (∀ n, u n ∈ X) → x ∈ X →
    Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H x)) →
    Tendsto (fun n ↦ toWeakSpace ℝ H (F (u n))) atTop (𝓝 (toWeakSpace ℝ H (F x)))

/-- Definitional equality for `Papers.arxiv_2101_09081.IsSeqWeaklyContinuousOn`. -/
theorem isSeqWeaklyContinuousOn_def (X : Set H) (F : H → H) :
    IsSeqWeaklyContinuousOn X F =
      (∀ ⦃u : ℕ → H⦄ ⦃x : H⦄, (∀ n, u n ∈ X) → x ∈ X →
        Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H x)) →
        Tendsto (fun n ↦ toWeakSpace ℝ H (F (u n))) atTop (𝓝 (toWeakSpace ℝ H (F x)))) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2101_09081.IsSeqWeaklyContinuousOn`. -/
@[simp, grind =]
theorem isSeqWeaklyContinuousOn_iff {X : Set H} {F : H → H} :
    IsSeqWeaklyContinuousOn X F ↔
      ∀ ⦃u : ℕ → H⦄ ⦃x : H⦄, (∀ n, u n ∈ X) → x ∈ X →
        Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H x)) →
        Tendsto (fun n ↦ toWeakSpace ℝ H (F (u n))) atTop (𝓝 (toWeakSpace ℝ H (F x))) :=
  Iff.rfl

/-- Sequential weak continuity on subsets is hereditary under subset inclusion. -/
theorem IsSeqWeaklyContinuousOn.mono {X₁ X₂ : Set H} {F : H → H}
    (h : IsSeqWeaklyContinuousOn X₂ F) (hX : X₁ ⊆ X₂) :
    IsSeqWeaklyContinuousOn X₁ F :=
  fun _ _ hu hx hlim ↦ h (fun n ↦ hX (hu n)) (hX hx) hlim

/-- Global sequential weak continuity of an operator `F : H → H`: whenever `u : ℕ → H` converges
weakly to `x`, `F ∘ u` converges weakly to `F x`. -/
@[expose] def IsSeqWeaklyContinuous (F : H → H) : Prop :=
  ∀ ⦃u : ℕ → H⦄ ⦃x : H⦄,
    Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H x)) →
    Tendsto (fun n ↦ toWeakSpace ℝ H (F (u n))) atTop (𝓝 (toWeakSpace ℝ H (F x)))

/-- Definitional equality for `Papers.arxiv_2101_09081.IsSeqWeaklyContinuous`. -/
theorem isSeqWeaklyContinuous_def (F : H → H) :
    IsSeqWeaklyContinuous F =
      (∀ ⦃u : ℕ → H⦄ ⦃x : H⦄,
        Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H x)) →
        Tendsto (fun n ↦ toWeakSpace ℝ H (F (u n))) atTop (𝓝 (toWeakSpace ℝ H (F x)))) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2101_09081.IsSeqWeaklyContinuous`. -/
@[simp, grind =]
theorem isSeqWeaklyContinuous_iff {F : H → H} :
    IsSeqWeaklyContinuous F ↔
      ∀ ⦃u : ℕ → H⦄ ⦃x : H⦄,
        Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H x)) →
        Tendsto (fun n ↦ toWeakSpace ℝ H (F (u n))) atTop (𝓝 (toWeakSpace ℝ H (F x))) :=
  Iff.rfl

/-- Every globally sequentially weakly continuous operator is sequentially weakly continuous on any
subset `X : Set H`. -/
theorem IsSeqWeaklyContinuous.isSeqWeaklyContinuousOn {F : H → H}
    (h : IsSeqWeaklyContinuous F) (X : Set H) :
    IsSeqWeaklyContinuousOn X F :=
  fun _ _ _ _ hlim ↦ h hlim

end SolutionSetAndWeakContinuity

section LipschitzAndBoundedUniformContinuity

/-- An operator `F : H → H` on a seminormed group `H` is `L`-Lipschitz continuous on `X : Set H`
if `‖F x - F y‖ ≤ L * ‖x - y‖` for all `x, y ∈ X`. -/
@[expose] def IsLipschitzOperatorOn {H : Type*} [SeminormedAddCommGroup H] (X : Set H) (L : ℝ)
    (F : H → H) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ L * ‖x - y‖

/-- Definitional equality for `Papers.arxiv_2101_09081.IsLipschitzOperatorOn`. -/
theorem isLipschitzOperatorOn_def {H : Type*} [SeminormedAddCommGroup H] (X : Set H) (L : ℝ)
    (F : H → H) :
    IsLipschitzOperatorOn X L F = (∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ L * ‖x - y‖) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2101_09081.IsLipschitzOperatorOn`. -/
@[simp, grind =]
theorem isLipschitzOperatorOn_iff {H : Type*} [SeminormedAddCommGroup H] {X : Set H} {L : ℝ}
    {F : H → H} :
    IsLipschitzOperatorOn X L F ↔ ∀ x ∈ X, ∀ y ∈ X, ‖F x - F y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl

/-- `L`-Lipschitz continuity on subsets is hereditary under passing to subsets. -/
theorem IsLipschitzOperatorOn.mono {H : Type*} [SeminormedAddCommGroup H] {X₁ X₂ : Set H}
    {L : ℝ} {F : H → H} (h : IsLipschitzOperatorOn X₂ L F) (hX : X₁ ⊆ X₂) :
    IsLipschitzOperatorOn X₁ L F :=
  fun x hx y hy ↦ h x (hX hx) y (hX hy)

/-- Every `L`-Lipschitz operator on `X` is uniformly continuous on `X`. -/
theorem uniformContinuousOn_of_isLipschitzOperatorOn {H : Type*} [SeminormedAddCommGroup H]
    {X : Set H} {L : ℝ} {F : H → H} (h : IsLipschitzOperatorOn X L F) :
    UniformContinuousOn F X := by
  have hlip : LipschitzOnWith (Real.toNNReal L) F X := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.coe_toNNReal', dist_eq_norm, dist_eq_norm]
    exact (h x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
  exact hlip.uniformContinuousOn

/-- A mapping `F : H₁ → H₂` is uniformly continuous on bounded subsets of `C : Set H₁` if `F` is
uniformly continuous on every bounded subset `B ⊆ C`. -/
@[expose] def IsUniformContinuousOnBounded {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁]
    [SeminormedAddCommGroup H₂] (C : Set H₁) (F : H₁ → H₂) : Prop :=
  ∀ ⦃B : Set H₁⦄, B ⊆ C → Bornology.IsBounded B → UniformContinuousOn F B

/-- Definitional equality for `Papers.arxiv_2101_09081.IsUniformContinuousOnBounded`. -/
theorem isUniformContinuousOnBounded_def {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁]
    [SeminormedAddCommGroup H₂] (C : Set H₁) (F : H₁ → H₂) :
    IsUniformContinuousOnBounded C F =
      (∀ ⦃B : Set H₁⦄, B ⊆ C → Bornology.IsBounded B → UniformContinuousOn F B) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2101_09081.IsUniformContinuousOnBounded`. -/
@[simp, grind =]
theorem isUniformContinuousOnBounded_iff {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁]
    [SeminormedAddCommGroup H₂] {C : Set H₁} {F : H₁ → H₂} :
    IsUniformContinuousOnBounded C F ↔
      ∀ ⦃B : Set H₁⦄, B ⊆ C → Bornology.IsBounded B → UniformContinuousOn F B :=
  Iff.rfl

/-- Uniform continuity on bounded subsets is hereditary under subset inclusion. -/
theorem IsUniformContinuousOnBounded.mono {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁]
    [SeminormedAddCommGroup H₂] {C₁ C₂ : Set H₁} {F : H₁ → H₂}
    (h : IsUniformContinuousOnBounded C₂ F) (hC : C₁ ⊆ C₂) :
    IsUniformContinuousOnBounded C₁ F :=
  fun _ hBC₁ hB ↦ h (hBC₁.trans hC) hB

/-- Every `L`-Lipschitz operator on `C` is uniformly continuous on bounded subsets of `C`. -/
theorem IsLipschitzOperatorOn.isUniformContinuousOnBounded {H : Type*} [SeminormedAddCommGroup H]
    {C : Set H} {L : ℝ} {F : H → H} (h : IsLipschitzOperatorOn C L F) :
    IsUniformContinuousOnBounded C F :=
  fun _ hBC _ ↦ (uniformContinuousOn_of_isLipschitzOperatorOn h).mono hBC

/-- Every operator uniformly continuous on bounded subsets of `C` is continuous on `C`. -/
theorem IsUniformContinuousOnBounded.continuousOn {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁]
    [SeminormedAddCommGroup H₂] {C : Set H₁} {F : H₁ → H₂}
    (h : IsUniformContinuousOnBounded C F) :
    ContinuousOn F C := by
  intro x hx
  set B : Set H₁ := Metric.closedBall x 1 ∩ C
  have hB_bdd : Bornology.IsBounded B := Metric.isBounded_closedBall.subset inter_subset_left
  have hB_cont : ContinuousOn F B := (h inter_subset_right hB_bdd).continuousOn
  have hxB : x ∈ B := ⟨Metric.mem_closedBall_self zero_le_one, hx⟩
  have hmem : Metric.closedBall x 1 ∈ 𝓝[C] x :=
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x one_pos)
  rw [ContinuousWithinAt, ← nhdsWithin_inter_of_mem hmem]
  exact hB_cont x hxB

end LipschitzAndBoundedUniformContinuity

/-! ### Section 2: Metric Projection Preliminaries and Weak Closure -/

section NearestPointFixed

variable {H : Type*} [NormedAddCommGroup H]

/-- Every point `x ∈ C` is fixed by `Metric.nearestPointProj C`. -/
theorem nearestPointProj_eq_self_of_mem {C : Set H} {x : H} (hx : x ∈ C) :
    Metric.nearestPointProj C x = x :=
  Metric.nearestPointProj_of_mem hx

end NearestPointFixed

section MetricProjectionBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On any nonempty complete convex subset `C` of a real inner product space `H`,
`Metric.nearestPointProj C` coincides pointwise with `GameTheory.hilbertProjection`. -/
theorem nearestPointProj_eq_hilbertProjection {C : Set H} (hC_ne : C.Nonempty)
    (hC_comp : IsComplete C) (hC_conv : Convex ℝ C) (x : H) :
    Metric.nearestPointProj C x = GameTheory.hilbertProjection C hC_ne hC_comp hC_conv x := by
  have hx : x ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isComplete_convex hC_ne hC_comp hC_conv]
    exact mem_univ x
  have hp : GameTheory.hilbertProjection C hC_ne hC_comp hC_conv x ∈ Metric.metricProjSet C x :=
    (Metric.mem_metricProjSet_iff_inner_le_zero hC_conv).mpr
      ⟨GameTheory.hilbertProjection_mem C hC_ne hC_comp hC_conv x,
        fun y hy ↦ GameTheory.inner_hilbertProjection_le_zero hC_ne hC_comp hC_conv x hy⟩
  exact (Metric.eq_nearestPointProj_of_mem_unpSet hx hp).symm

/-- Weak sequential closedness of closed convex subsets: if `C` is closed and convex, every
sequence in `C` converging weakly to `p` has `p ∈ C`. -/
theorem mem_of_tendsto_toWeakSpace_of_isClosed_convex {C : Set H} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {u : ℕ → H} {p : H} (hu : ∀ n, u n ∈ C)
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H p))) :
    p ∈ C := by
  have hp_cl : toWeakSpace ℝ H p ∈ closure (toWeakSpace ℝ H '' C) :=
    mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ mem_image_of_mem _ (hu n))
  rw [← hC_conv.toWeakSpace_closure ℝ, hC_closed.closure_eq] at hp_cl
  obtain ⟨q, hqC, hqp⟩ := hp_cl
  exact (toWeakSpace ℝ H).injective hqp ▸ hqC

end MetricProjectionBridge

section HilbertMetricProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- In a complete real inner product space `H`, the metric projection onto a nonempty closed convex
set `C` maps every `x : H` into `C`. -/
theorem nearestPointProj_mem_of_isClosed_convex {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) :
    Metric.nearestPointProj C x ∈ C := by
  rw [nearestPointProj_eq_hilbertProjection hC_ne hC_closed.isComplete hC_conv]
  exact GameTheory.hilbertProjection_mem C hC_ne hC_closed.isComplete hC_conv x

/-- Non-expansiveness (`1`-Lipschitz continuity) of `Metric.nearestPointProj C` onto a nonempty
closed convex subset `C` of a complete real inner product space. -/
theorem lipschitzWith_one_nearestPointProj {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    LipschitzWith 1 (Metric.nearestPointProj C) := by
  have heq : Metric.nearestPointProj C =
      GameTheory.hilbertProjection C hC_ne hC_closed.isComplete hC_conv :=
    funext (nearestPointProj_eq_hilbertProjection hC_ne hC_closed.isComplete hC_conv)
  rw [heq]
  exact GameTheory.lipschitzWith_one_hilbertProjection C hC_ne hC_closed.isComplete hC_conv

/-- Continuity of `Metric.nearestPointProj C` onto a nonempty closed convex subset `C` of a
complete real inner product space. -/
theorem continuous_nearestPointProj {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    Continuous (Metric.nearestPointProj C) :=
  (lipschitzWith_one_nearestPointProj hC_ne hC_closed hC_conv).continuous

/-- Firm non-expansiveness of `Metric.nearestPointProj C` in inner-product form:
`‖P_C x - P_C y‖ ^ 2 ≤ ⟪P_C x - P_C y, x - y⟫_ℝ`. -/
theorem norm_nearestPointProj_sub_sq_le_inner {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x y : H) :
    ‖Metric.nearestPointProj C x - Metric.nearestPointProj C y‖ ^ 2 ≤
      ⟪Metric.nearestPointProj C x - Metric.nearestPointProj C y, x - y⟫_ℝ := by
  rw [nearestPointProj_eq_hilbertProjection hC_ne hC_closed.isComplete hC_conv x,
    nearestPointProj_eq_hilbertProjection hC_ne hC_closed.isComplete hC_conv y,
    real_inner_comm]
  exact GameTheory.norm_hilbertProjection_sub_sq_le_inner hC_ne hC_closed.isComplete hC_conv x y

/-- Firm non-expansiveness of `Metric.nearestPointProj C` in squared-norm residual form:
`‖P_C x - P_C y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - ‖(x - P_C x) - (y - P_C y)‖ ^ 2`. -/
theorem norm_nearestPointProj_sub_sq_le_sub_sq {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x y : H) :
    ‖Metric.nearestPointProj C x - Metric.nearestPointProj C y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 -
        ‖(x - Metric.nearestPointProj C x) - (y - Metric.nearestPointProj C y)‖ ^ 2 := by
  set p := Metric.nearestPointProj C x
  set q := Metric.nearestPointProj C y
  have hfirm : ‖p - q‖ ^ 2 ≤ ⟪x - y, p - q⟫_ℝ := by
    rw [real_inner_comm]
    exact norm_nearestPointProj_sub_sq_le_inner hC_ne hC_closed hC_conv x y
  have hrew : (x - p) - (y - q) = (x - y) - (p - q) := by abel
  have hexp : ‖(x - p) - (y - q)‖ ^ 2 = ‖x - y‖ ^ 2 - 2 * ⟪x - y, p - q⟫_ℝ + ‖p - q‖ ^ 2 := by
    rw [hrew, norm_sub_sq_real]
  linarith

/-- Feasible-anchor inner-product bound for `Metric.nearestPointProj C`: for `x ∈ C` and `y : H`,
`‖x - P_C y‖ ^ 2 ≤ ⟪x - y, x - P_C y⟫_ℝ`. -/
theorem norm_sub_nearestPointProj_sq_le_inner {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {x : H} (hx : x ∈ C) (y : H) :
    ‖x - Metric.nearestPointProj C y‖ ^ 2 ≤ ⟪x - y, x - Metric.nearestPointProj C y⟫_ℝ := by
  have h := norm_nearestPointProj_sub_sq_le_inner hC_ne hC_closed hC_conv x y
  rwa [nearestPointProj_eq_self_of_mem hx, real_inner_comm] at h

/-- Variational inequality characterization of `Metric.nearestPointProj C`: `z = P_C x` if and only
if `z ∈ C` and `⟪x - z, y - z⟫_ℝ ≤ 0` for all `y ∈ C`. -/
theorem eq_nearestPointProj_iff_inner_le_zero {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {x z : H} :
    z = Metric.nearestPointProj C x ↔ z ∈ C ∧ ∀ y ∈ C, ⟪x - z, y - z⟫_ℝ ≤ 0 := by
  rw [nearestPointProj_eq_hilbertProjection hC_ne hC_closed.isComplete hC_conv x]
  exact GameTheory.eq_hilbertProjection_iff hC_ne hC_closed.isComplete hC_conv

/-- Obtuse-angle variational inequality for `Metric.nearestPointProj C`: for every `y ∈ C`,
`⟪x - P_C x, y - P_C x⟫_ℝ ≤ 0`. -/
theorem inner_sub_nearestPointProj_le_zero {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) {y : H} (hy : y ∈ C) :
    ⟪x - Metric.nearestPointProj C x, y - Metric.nearestPointProj C x⟫_ℝ ≤ 0 := by
  rw [nearestPointProj_eq_hilbertProjection hC_ne hC_closed.isComplete hC_conv x]
  exact GameTheory.inner_hilbertProjection_le_zero hC_ne hC_closed.isComplete hC_conv x hy

/-- Pythagorean contraction inequality for `Metric.nearestPointProj C`: for any `xStar ∈ C`,
`‖P_C x - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - ‖x - P_C x‖ ^ 2`. -/
theorem norm_nearestPointProj_sub_sq_le {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) {xStar : H} (hxStar : xStar ∈ C) :
    ‖Metric.nearestPointProj C x - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - ‖x - Metric.nearestPointProj C x‖ ^ 2 := by
  set p := Metric.nearestPointProj C x
  have hinner : ⟪x - p, xStar - p⟫_ℝ ≤ 0 :=
    inner_sub_nearestPointProj_le_zero hC_ne hC_closed hC_conv x hxStar
  have hexp : ‖x - xStar‖ ^ 2 =
      ‖x - p‖ ^ 2 - 2 * ⟪x - p, xStar - p⟫_ℝ + ‖xStar - p‖ ^ 2 := by
    have hsub : x - xStar = (x - p) - (xStar - p) := by abel
    rw [hsub, norm_sub_sq_real]
  rw [norm_sub_rev xStar p] at hexp
  linarith

/-- Infimal distance attainment by `Metric.nearestPointProj C`:
`Metric.infDist x C = ‖x - P_C x‖`. -/
theorem infDist_eq_norm_sub_nearestPointProj {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) :
    Metric.infDist x C = ‖x - Metric.nearestPointProj C x‖ := by
  refine le_antisymm ?_ ((Metric.le_infDist hC_ne).mpr fun y hy ↦ ?_)
  · rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem
      (nearestPointProj_mem_of_isClosed_convex hC_ne hC_closed hC_conv x)
  · rw [dist_eq_norm]
    have hsq := norm_nearestPointProj_sub_sq_le hC_ne hC_closed hC_conv x hy
    have hle : ‖x - Metric.nearestPointProj C x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      linarith [sq_nonneg ‖Metric.nearestPointProj C x - y‖]
    nlinarith [norm_nonneg (x - Metric.nearestPointProj C x), norm_nonneg (x - y)]

end HilbertMetricProjection

/-! ### Inner-Product Norm Identities -/

section InnerProductIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Squared norm of a sum in a real inner product space:
`‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2`. -/
theorem norm_add_sq_eq (x y : H) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 :=
  norm_add_sq_real x y

/-- Three-point polarization identity in a real inner product space:
`2 * ⟪x - y, x - z⟫_ℝ = ‖x - y‖ ^ 2 + ‖x - z‖ ^ 2 - ‖y - z‖ ^ 2`. -/
theorem two_mul_inner_sub_eq (x y z : H) :
    2 * ⟪x - y, x - z⟫_ℝ = ‖x - y‖ ^ 2 + ‖x - z‖ ^ 2 - ‖y - z‖ ^ 2 := by
  have hsub : y - z = (x - z) - (x - y) := by abel
  rw [hsub, norm_sub_sq_real (x - z) (x - y), real_inner_comm (x - z) (x - y)]
  ring

/-- Exact squared-norm identity for an affine combination `α • x + (1 - α) • y` with arbitrary
scalar weight `α : ℝ`:
`‖α • x + (1 - α) • y‖ ^ 2 = α * ‖x‖ ^ 2 + (1 - α) * ‖y‖ ^ 2 - α * (1 - α) * ‖x - y‖ ^ 2`. -/
theorem norm_affine_combo_sq_eq (α : ℝ) (x y : H) :
    ‖α • x + (1 - α) • y‖ ^ 2 =
      α * ‖x‖ ^ 2 + (1 - α) * ‖y‖ ^ 2 - α * (1 - α) * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
    norm_sub_sq_real]
  ring

end InnerProductIdentities

/-! ### Alvarez's Inertial Sequence Convergence Lemma -/

section AlvarezInertial

/-- Alvarez's inertial scalar sequence convergence lemma: if sequences `ψ`, `δSeq`, and `αSeq`
satisfy `0 ≤ ψ n` for all `n`, `0 ≤ δSeq n` and `0 ≤ αSeq n ≤ α < 1` for all `1 ≤ n`,
`ψ (n + 1) ≤ ψ n + αSeq n * (ψ n - ψ (n - 1)) + δSeq n` for all `1 ≤ n`, and
`Summable (fun n ↦ δSeq (n + 1))`, then `fun n ↦ max (ψ (n + 1) - ψ n) 0` is summable and `ψ`
converges to a nonnegative limit `ψStar`. -/
theorem alvarez_inertial_convergence {ψ δSeq αSeq : ℕ → ℝ} {α : ℝ}
    (hψ : ∀ n, 0 ≤ ψ n) (hδ : ∀ n, 1 ≤ n → 0 ≤ δSeq n)
    (hα₀ : ∀ n, 1 ≤ n → 0 ≤ αSeq n) (hα_le : ∀ n, 1 ≤ n → αSeq n ≤ α) (hα₁ : α < 1)
    (hrec : ∀ n, 1 ≤ n → ψ (n + 1) ≤ ψ n + αSeq n * (ψ n - ψ (n - 1)) + δSeq n)
    (hsum : Summable (fun n ↦ δSeq (n + 1))) :
    Summable (fun n ↦ max (ψ (n + 1) - ψ n) 0) ∧ ∃ ψStar ≥ 0, Tendsto ψ atTop (𝓝 ψStar) := by
  set d : ℕ → ℝ := fun n ↦ max (ψ (n + 1) - ψ n) 0
  have hd_nonneg : ∀ n, 0 ≤ d n := fun n ↦ le_max_right _ 0
  have hα_nonneg : 0 ≤ α := (hα₀ 1 le_rfl).trans (hα_le 1 le_rfl)
  have hd_step : ∀ k, d (k + 1) ≤ α * d k + δSeq (k + 1) := by
    intro k
    have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
    have hr := hrec (k + 1) hk1
    simp only [Nat.add_sub_cancel] at hr
    have hmul : αSeq (k + 1) * (ψ (k + 1) - ψ k) ≤ α * d k := calc
      αSeq (k + 1) * (ψ (k + 1) - ψ k)
          ≤ αSeq (k + 1) * d k :=
            mul_le_mul_of_nonneg_left (le_max_left _ 0) (hα₀ (k + 1) hk1)
      _ ≤ α * d k := mul_le_mul_of_nonneg_right (hα_le (k + 1) hk1) (hd_nonneg k)
    refine max_le (by linarith) ?_
    exact add_nonneg (mul_nonneg hα_nonneg (hd_nonneg k)) (hδ (k + 1) hk1)
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  set C : ℝ := (d 0 + ∑' k, δSeq (k + 1)) / (1 - α)
  have hC_nonneg : 0 ≤ C :=
    div_nonneg (add_nonneg (hd_nonneg 0)
      (tsum_nonneg fun k ↦ hδ (k + 1) (Nat.le_add_left 1 k))) h1α.le
  have hd_sum : Summable d := by
    refine summable_of_sum_range_le hd_nonneg (c := C) fun n ↦ ?_
    cases n with
    | zero => simpa using hC_nonneg
    | succ m =>
      have hsucc : ∑ k ∈ range (m + 1), d k = ∑ k ∈ range m, d (k + 1) + d 0 :=
        sum_range_succ' d m
      have hsum_step : ∑ k ∈ range m, d (k + 1) ≤
          α * ∑ k ∈ range m, d k + ∑ k ∈ range m, δSeq (k + 1) := by
        calc ∑ k ∈ range m, d (k + 1)
            ≤ ∑ k ∈ range m, (α * d k + δSeq (k + 1)) := sum_le_sum fun k _ ↦ hd_step k
          _ = α * ∑ k ∈ range m, d k + ∑ k ∈ range m, δSeq (k + 1) := by
              rw [sum_add_distrib, ← mul_sum]
      have hmono_sum : ∑ k ∈ range m, d k ≤ ∑ k ∈ range (m + 1), d k := by
        rw [sum_range_succ]
        linarith [hd_nonneg m]
      have hδ_le : ∑ k ∈ range m, δSeq (k + 1) ≤ ∑' k, δSeq (k + 1) :=
        hsum.sum_le_tsum (range m) fun k _ ↦ hδ (k + 1) (Nat.le_add_left 1 k)
      have hlin : (1 - α) * ∑ k ∈ range (m + 1), d k ≤ d 0 + ∑' k, δSeq (k + 1) := by
        nlinarith [hsucc, hsum_step, hmono_sum, hδ_le]
      exact (le_div_iff₀' h1α).mpr hlin
  have hf_anti : Antitone (fun n ↦ ψ n - ∑ k ∈ range n, d k) :=
    antitone_nat_of_succ_le fun n ↦ by
      rw [sum_range_succ]
      linarith [le_max_left (ψ (n + 1) - ψ n) 0]
  have hf_bdd : BddBelow (range (fun n ↦ ψ n - ∑ k ∈ range n, d k)) :=
    ⟨-(∑' k, d k), by
      rintro _ ⟨n, rfl⟩
      have hle := hd_sum.sum_le_tsum (range n) fun k _ ↦ hd_nonneg k
      linarith [hψ n]⟩
  have hf_lim : Tendsto (fun n ↦ ψ n - ∑ k ∈ range n, d k) atTop
      (𝓝 (⨅ n, (ψ n - ∑ k ∈ range n, d k))) :=
    tendsto_atTop_ciInf hf_anti hf_bdd
  have hsum_lim : Tendsto (fun n ↦ ∑ k ∈ range n, d k) atTop (𝓝 (∑' k, d k)) :=
    hd_sum.hasSum.tendsto_sum_nat
  have hψ_lim : Tendsto ψ atTop (𝓝 ((⨅ n, (ψ n - ∑ k ∈ range n, d k)) + ∑' k, d k)) := by
    simpa only [sub_add_cancel] using hf_lim.add hsum_lim
  exact ⟨hd_sum, _, ge_of_tendsto' hψ_lim hψ, hψ_lim⟩

end AlvarezInertial

/-! ### Opial's Weak Convergence Lemma in Arbitrary Real Hilbert Spaces -/

section OpialLemma

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma eq_of_tendsto_subseq_toWeakSpace_of_tendsto_norm
    {C : Set H} {x : ℕ → H}
    (hlim : ∀ z ∈ C, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l))
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    {z₁ z₂ : H} (hz₁ : z₁ ∈ C) (hz₂ : z₂ ∈ C)
    (hlim₁ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)))
    (hlim₂ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ H z₂))) :
    z₁ = z₂ := by
  obtain ⟨l₁, hl₁⟩ := hlim z₁ hz₁
  obtain ⟨l₂, hl₂⟩ := hlim z₂ hz₂
  have hdiff : Tendsto (fun n ↦ ‖x n - z₁‖ ^ 2 - ‖x n - z₂‖ ^ 2) atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    (hl₁.pow 2).sub (hl₂.pow 2)
  have hid (w : H) : ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ := by
    rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂]
    have hinner : ⟪w, z₁⟫_ℝ - ⟪w, z₂⟫_ℝ = ⟪z₁ - z₂, w⟫_ℝ := by
      rw [← inner_sub_right, real_inner_comm]
    linarith
  have hφ_diff : Tendsto (fun k ↦ ‖x (φ k) - z₁‖ ^ 2 - ‖x (φ k) - z₂‖ ^ 2)
      atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    hdiff.comp hφ.tendsto_atTop
  have hψ_diff : Tendsto (fun k ↦ ‖x (ψ k) - z₁‖ ^ 2 - ‖x (ψ k) - z₂‖ ^ 2)
      atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    hdiff.comp hψ.tendsto_atTop
  have hφ_inner : Tendsto (fun k ↦ ⟪z₁ - z₂, x (φ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₁⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (z₁ - z₂))
  have hψ_inner : Tendsto (fun k ↦ ⟪z₁ - z₂, x (ψ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₂⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (z₁ - z₂))
  have hφ_rhs : Tendsto (fun k ↦ ‖x (φ k) - z₁‖ ^ 2 - ‖x (φ k) - z₂‖ ^ 2)
      atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ)) :=
    (tendsto_const_nhds.sub (hφ_inner.const_mul 2)).congr fun k ↦ (hid (x (φ k))).symm
  have hψ_rhs : Tendsto (fun k ↦ ‖x (ψ k) - z₁‖ ^ 2 - ‖x (ψ k) - z₂‖ ^ 2)
      atTop (𝓝 (‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ)) :=
    (tendsto_const_nhds.sub (hψ_inner.const_mul 2)).congr fun k ↦ (hid (x (ψ k))).symm
  have heq₁ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ :=
    tendsto_nhds_unique hφ_diff hφ_rhs
  have heq₂ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ :=
    tendsto_nhds_unique hψ_diff hψ_rhs
  have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by
    rw [inner_sub_right]
    linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- Opial's weak convergence theorem with uniqueness: in a complete real inner product space `H`,
if `C ⊆ H` is nonempty, `lim_{n → ∞} ‖x n - z‖` exists for every `z ∈ C`, and every sequential
weak cluster point of `x` belongs to `C`, then `x` converges weakly to a unique point `p ∈ C`. -/
theorem opial_existsUnique_weak_convergence [CompleteSpace H]
    {C : Set H} (hC : C.Nonempty) {x : ℕ → H}
    (hlim : ∀ z ∈ C, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ p : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H p)) → p ∈ C) :
    ∃! p : H, p ∈ C ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H p)) := by
  obtain ⟨z₀, hz₀⟩ := hC
  obtain ⟨l₀, hl₀⟩ := hlim z₀ hz₀
  have hbdd : Bornology.IsBounded (range x) := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl₀ 1 one_pos
    set M := max (|l₀| + 1) (∑ k ∈ range N, ‖x k - z₀‖)
    refine isBounded_iff_forall_norm_le.mpr ⟨M + ‖z₀‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    have htri : ‖x n‖ ≤ ‖z₀‖ + ‖x n - z₀‖ := norm_le_insert' (x n) z₀
    have hxn : ‖x n - z₀‖ ≤ M := by
      rcases lt_or_ge n N with hn | hn
      · exact (single_le_sum (f := fun k ↦ ‖x k - z₀‖) (fun k _ ↦ norm_nonneg _)
          (mem_range.mpr hn)).trans (le_max_right _ _)
      · have hd := hN n hn
        rw [Real.dist_eq] at hd
        have h1 := le_abs_self (‖x n - z₀‖ - l₀)
        have h2 := le_abs_self l₀
        have habs : ‖x n - z₀‖ ≤ |l₀| + 1 := by linarith
        exact habs.trans (le_max_left _ _)
    linarith
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨p, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hp : p ∈ C := hcluster φ₀ hφ₀ p hlim₀
  have hfull : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H p)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨q, τ, hτ, hlim_q⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ x (ν (σ k))) fun k ↦ mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hq : q ∈ C := hcluster (fun k ↦ ν (σ (τ k))) hψ q hlim_q
    have hqp : q = p :=
      eq_of_tendsto_subseq_toWeakSpace_of_tendsto_norm hlim hψ hφ₀ hq hp hlim_q hlim₀
    exact ⟨fun k ↦ σ (τ k), hqp ▸ hlim_q⟩
  refine ⟨p, ⟨hp, hfull⟩, ?_⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_lim hfull)

/-- Opial's weak convergence theorem: in a complete real inner product space `H`, if `C ⊆ H` is
nonempty, `lim_{n → ∞} ‖x n - z‖` exists for every `z ∈ C`, and every sequential weak cluster
point of `x` belongs to `C`, then `x` converges weakly to a point `p ∈ C`. -/
theorem opial_weak_convergence [CompleteSpace H]
    {C : Set H} (hC : C.Nonempty) {x : ℕ → H}
    (hlim : ∀ z ∈ C, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ p : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H p)) → p ∈ C) :
    ∃ p ∈ C, Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H p)) := by
  obtain ⟨p, ⟨hp, hfull⟩, -⟩ := opial_existsUnique_weak_convergence hC hlim hcluster
  exact ⟨p, hp, hfull⟩

end OpialLemma

/-! ### Sublevel-Set Distance Lower Bounds and Hybrid-Statement Counterexample -/

section SublevelDistance

variable {H : Type*} [NormedAddCommGroup H]

/-- Relative Lipschitz sublevel distance lower bound: if `h : H → ℝ` is `θ`-Lipschitz on `C`
(`0 < θ`) and `{z ∈ C | h z ≤ 0}` is nonempty, then every `x ∈ C` satisfies
`θ⁻¹ * max (h x) 0 ≤ Metric.infDist x {z ∈ C | h z ≤ 0}`. -/
theorem inv_mul_max_le_infDist_sublevel_on {C : Set H} {h : H → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hK : {z ∈ C | h z ≤ 0}.Nonempty)
    (hlip : ∀ u ∈ C, ∀ v ∈ C, |h u - h v| ≤ θ * ‖u - v‖) {x : H} (hx : x ∈ C) :
    θ⁻¹ * max (h x) 0 ≤ Metric.infDist x {z ∈ C | h z ≤ 0} := by
  refine (Metric.le_infDist hK).mpr fun z ⟨hzC, hz0⟩ ↦ ?_
  have hmax : max (h x) 0 ≤ θ * ‖x - z‖ := by
    refine max_le ?_ (mul_nonneg hθ.le (norm_nonneg _))
    have hdiff : h x ≤ h x - h z := by linarith
    exact hdiff.trans ((le_abs_self _).trans (hlip x hx z hzC))
  calc θ⁻¹ * max (h x) 0
      ≤ θ⁻¹ * (θ * ‖x - z‖) := mul_le_mul_of_nonneg_left hmax (inv_nonneg.mpr hθ.le)
    _ = ‖x - z‖ := inv_mul_cancel_left₀ hθ.ne' _
    _ = dist x z := (dist_eq_norm x z).symm

/-- Global Lipschitz sublevel distance lower bound: if `h : H → ℝ` is globally `θ`-Lipschitz
(`0 < θ`) and `{z : H | h z ≤ 0}` is nonempty, then every `x : H` satisfies
`θ⁻¹ * max (h x) 0 ≤ Metric.infDist x {z : H | h z ≤ 0}`. -/
theorem inv_mul_max_le_infDist_sublevel {h : H → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hK : {z : H | h z ≤ 0}.Nonempty)
    (hlip : ∀ u v : H, |h u - h v| ≤ θ * ‖u - v‖) (x : H) :
    θ⁻¹ * max (h x) 0 ≤ Metric.infDist x {z : H | h z ≤ 0} := by
  have hset : {z ∈ (univ : Set H) | h z ≤ 0} = {z : H | h z ≤ 0} := by simp
  rw [← hset]
  exact inv_mul_max_le_infDist_sublevel_on hθ (hset.symm ▸ hK) (fun u _ v _ ↦ hlip u v)
    (mem_univ x)

/-- Concrete counterexample on `EuclideanSpace ℝ (Fin 2)` showing that when `h` is assumed
`θ`-Lipschitz only on a nonempty closed convex subset `C` while the sublevel set
`{z | h z ≤ 0}` is taken in the ambient space, the bound
`θ⁻¹ * max (h x) 0 ≤ Metric.infDist x {z | h z ≤ 0}` can fail for `x ∈ C`. -/
theorem exists_counterexample_lemma_2_4 :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2))) (h : EuclideanSpace ℝ (Fin 2) → ℝ)
      (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ {z | h z ≤ 0}.Nonempty ∧ 0 < θ ∧
        (∀ u ∈ C, ∀ v ∈ C, |h u - h v| ≤ θ * ‖u - v‖) ∧ x ∈ C ∧
        Metric.infDist x {z | h z ≤ 0} < θ⁻¹ * max (h x) 0 := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := {u | u 1 = 0}
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ 1 - 4 * (u 1) ^ 2
  let z₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 / 2 : ℝ)
  have hC_closed : IsClosed C :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) continuous_const
  have hC_conv : Convex ℝ C := by
    intro u hu v hv a b _ _ _
    simp only [C, mem_ofPred_eq] at hu hv ⊢
    change a * u 1 + b * v 1 = 0
    rw [hu, hv]
    ring
  have hz₀_mem : z₀ ∈ {z | h z ≤ 0} := by
    simp only [h, z₀, mem_ofPred_eq, PiLp.single_apply, ite_true]
    norm_num
  have hinf_le : Metric.infDist (0 : EuclideanSpace ℝ (Fin 2)) {z | h z ≤ 0} ≤ 1 / 2 := by
    calc Metric.infDist (0 : EuclideanSpace ℝ (Fin 2)) {z | h z ≤ 0}
        ≤ dist 0 z₀ := Metric.infDist_le_dist_of_mem hz₀_mem
      _ = ‖z₀‖ := dist_zero_left z₀
      _ = 1 / 2 := by simp [z₀]
  refine ⟨C, h, 1, 0, ⟨0, by simp [C]⟩, hC_closed, hC_conv, ⟨z₀, hz₀_mem⟩, one_pos, ?_,
    by simp [C], ?_⟩
  · intro u hu v hv
    simp only [C, mem_ofPred_eq] at hu hv
    dsimp only [h]
    rw [hu, hv, sub_self, abs_zero, one_mul]
    exact norm_nonneg _
  · have hrhs : (1 : ℝ)⁻¹ * max (h 0) 0 = 1 := by
      simp [h]
    linarith

end SublevelDistance

/-! ### Bounded Images Under Operators Uniformly Continuous on Bounded Subsets -/

section BoundedImage

variable {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [SeminormedAddCommGroup H₂]

/-- On a convex domain `C` in a real seminormed space `H₁`, every operator `F : H₁ → H₂` that is
uniformly continuous on bounded subsets of `C` maps every bounded subset `M ⊆ C` to a bounded
subset `F '' M`. -/
theorem isBounded_image_of_uniformContinuousOn_bounded_convex
    {C : Set H₁} (hC : Convex ℝ C) {F : H₁ → H₂}
    (hF : IsUniformContinuousOnBounded C F) {M : Set H₁}
    (hMC : M ⊆ C) (hM : Bornology.IsBounded M) :
    Bornology.IsBounded (F '' M) := by
  rcases M.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hM
    set R : ℝ := max R₀ 0 + ‖x₀‖
    have hdist_R : ∀ y ∈ M, ‖y - x₀‖ ≤ R := fun y hy ↦ by
      have hy_norm : ‖y‖ ≤ max R₀ 0 := (hR₀ y hy).trans (le_max_left _ 0)
      linarith [norm_sub_le y x₀]
    set S : Set H₁ := {z | ∃ y ∈ M, ∃ t ∈ Icc (0 : ℝ) 1, z = (1 - t) • x₀ + t • y}
    have hSC : S ⊆ C := by
      rintro _ ⟨y, hy, t, ⟨ht₀, ht₁⟩, rfl⟩
      exact hC (hMC hx₀) (hMC hy) (sub_nonneg.mpr ht₁) ht₀ (sub_add_cancel 1 t)
    have hS_bdd : Bornology.IsBounded S := by
      refine isBounded_iff_forall_norm_le.mpr ⟨‖x₀‖ + R, ?_⟩
      rintro _ ⟨y, hy, t, ⟨ht₀, ht₁⟩, rfl⟩
      have hrew : (1 - t) • x₀ + t • y = x₀ + t • (y - x₀) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [hrew]
      calc ‖x₀ + t • (y - x₀)‖
          ≤ ‖x₀‖ + ‖t • (y - x₀)‖ := norm_add_le _ _
        _ = ‖x₀‖ + t * ‖y - x₀‖ := by rw [norm_smul, Real.norm_of_nonneg ht₀]
        _ ≤ ‖x₀‖ + 1 * R := add_le_add_right (mul_le_mul ht₁ (hdist_R y hy) (norm_nonneg _)
            zero_le_one) ‖x₀‖
        _ = ‖x₀‖ + R := by ring
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.uniformContinuousOn_iff.mp (hF hSC hS_bdd) 1 one_pos
    obtain ⟨N, hN⟩ := exists_nat_gt (R / δ)
    set m : ℕ := N + 1
    have hm_pos : (0 : ℝ) < m := by positivity
    have hstep_lt : R / (m : ℝ) < δ := by
      have hm_gt : R / δ < (m : ℝ) := by
        calc R / δ < N := hN
          _ < (N : ℝ) + 1 := lt_add_one _
          _ = m := (Nat.cast_add_one N).symm
      exact (div_lt_iff₀ hm_pos).mpr ((div_lt_iff₀ hδ_pos).mp hm_gt |>.trans_eq (mul_comm _ _))
    refine isBounded_iff_forall_norm_le.mpr ⟨‖F x₀‖ + m, ?_⟩
    rintro _ ⟨y, hyM, rfl⟩
    let z : ℕ → H₁ := fun k ↦ (1 - (k : ℝ) / m) • x₀ + ((k : ℝ) / m) • y
    have hz_eq (j : ℕ) : z j = x₀ + ((j : ℝ) / m) • (y - x₀) := by
      dsimp only [z]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hz_mem : ∀ k ≤ m, z k ∈ S := by
      intro k hk
      have hk_le : (k : ℝ) ≤ m := Nat.cast_le.mpr hk
      exact ⟨y, hyM, (k : ℝ) / m, ⟨div_nonneg (Nat.cast_nonneg k) hm_pos.le,
        (div_le_one hm_pos).mpr hk_le⟩, rfl⟩
    have hz0 : z 0 = x₀ := by simp [z]
    have hzm : z m = y := by
      dsimp only [z]
      rw [div_self hm_pos.ne', sub_self, zero_smul, one_smul, zero_add]
    have hseg : ∀ k < m, ‖F (z (k + 1)) - F (z k)‖ ≤ 1 := by
      intro k hk
      have hdiff_z : z (k + 1) - z k = (1 / (m : ℝ)) • (y - x₀) := by
        have hcoef : ((k + 1 : ℕ) : ℝ) / m - (k : ℝ) / m = 1 / (m : ℝ) := by
          push_cast
          ring
        rw [hz_eq (k + 1), hz_eq k, add_sub_add_left_eq_sub, ← sub_smul, hcoef]
      have hdist_z : dist (z (k + 1)) (z k) < δ := by
        rw [dist_eq_norm, hdiff_z, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hm_pos.le),
          one_div_mul_eq_div]
        exact (div_le_div_of_nonneg_right (hdist_R y hyM) hm_pos.le).trans_lt hstep_lt
      have hlt1 := hδ (z (k + 1)) (hz_mem (k + 1) (Nat.succ_le_of_lt hk))
        (z k) (hz_mem k hk.le) hdist_z
      rw [dist_eq_norm] at hlt1
      exact hlt1.le
    have htel : F (z m) - F (z 0) = ∑ k ∈ range m, (F (z (k + 1)) - F (z k)) :=
      (sum_range_sub (fun k ↦ F (z k)) m).symm
    have hnorm_diff : ‖F y - F x₀‖ ≤ m := by
      rw [← hzm, ← hz0, htel]
      calc ‖∑ k ∈ range m, (F (z (k + 1)) - F (z k))‖
          ≤ ∑ k ∈ range m, ‖F (z (k + 1)) - F (z k)‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ range m, (1 : ℝ) := sum_le_sum fun k hk ↦ hseg k (mem_range.mp hk)
        _ = m := by simp
    linarith [norm_le_insert' (F y) (F x₀)]

/-- Every operator `F : H₁ → H₂` that is uniformly continuous on bounded subsets of `H₁` maps
every bounded subset `M` of `H₁` to a bounded subset `F '' M`. -/
theorem isBounded_image_of_uniformContinuousOn_bounded
    {F : H₁ → H₂}
    (hF : ∀ B : Set H₁, Bornology.IsBounded B → UniformContinuousOn F B)
    {M : Set H₁} (hM : Bornology.IsBounded M) :
    Bornology.IsBounded (F '' M) :=
  isBounded_image_of_uniformContinuousOn_bounded_convex convex_univ
    (fun B _ hB ↦ hF B hB) (subset_univ M) hM

end BoundedImage

/-! ### Minty's Variational Inequality Lemma and Projected Fixed-Point Equivalence -/

section MintyAndFixedPoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Minty's variational inequality lemma for pseudo-monotone operators: if `C` is convex, `F` is
continuous and pseudo-monotone on `C`, and `z ∈ C`, then `z ∈ GameTheory.viSolSet C F` if and only
if `0 ≤ ⟪F x, x - z⟫_ℝ` for all `x ∈ C`. -/
theorem mem_viSolSet_iff_minty_of_pseudoMonotone {C : Set H} (hC_conv : Convex ℝ C)
    {F : H → H} (hF_cont : ContinuousOn F C)
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn C F) {z : H} (hz : z ∈ C) :
    z ∈ GameTheory.viSolSet C F ↔ ∀ x ∈ C, 0 ≤ ⟪F x, x - z⟫_ℝ := by
  refine ⟨fun hz_sol x hx ↦
    hF_pmon.minty_of_isVariationalInequalitySol
      (GameTheory.mem_viSolSet_iff.mp hz_sol) hx,
    fun hminty ↦ mem_viSolSet_iff.mpr ⟨hz, fun y hy ↦ ?_⟩⟩
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let w : ℕ → H := fun n ↦ (1 - t n) • z + t n • y
  have ht_pos : ∀ n, 0 < t n := fun _ ↦ Nat.one_div_pos_of_nat
  have ht_le : ∀ n, t n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hw_mem : ∀ n, w n ∈ C := fun n ↦
    hC_conv hz hy (sub_nonneg.mpr (ht_le n)) (ht_pos n).le (sub_add_cancel 1 (t n))
  have hnonneg : ∀ n, 0 ≤ ⟪F (w n), y - z⟫_ℝ := by
    intro n
    have hsub : w n - z = t n • (y - z) := by
      dsimp only [w]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hm := hminty (w n) (hw_mem n)
    rw [hsub, real_inner_smul_right] at hm
    exact (mul_nonneg_iff_of_pos_left (ht_pos n)).mp hm
  have ht_lim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hw_lim : Tendsto w atTop (𝓝 z) := by
    have h1 : Tendsto (fun n ↦ (1 - t n) • z + t n • y) atTop
        (𝓝 ((1 - (0 : ℝ)) • z + (0 : ℝ) • y)) :=
      ((tendsto_const_nhds.sub ht_lim).smul_const z).add (ht_lim.smul_const y)
    simpa using h1
  have hw_within : Tendsto w atTop (𝓝[C] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw_lim, Eventually.of_forall hw_mem⟩
  have hF_lim : Tendsto (fun n ↦ F (w n)) atTop (𝓝 (F z)) :=
    (hF_cont z hz).tendsto.comp hw_within
  exact ge_of_tendsto' (hF_lim.inner tendsto_const_nhds) hnonneg

/-- Minty's variational inequality lemma for continuous monotone operators on a convex set `C`:
for `z ∈ C`, `z ∈ GameTheory.viSolSet C F` if and only if `0 ≤ ⟪F x, x - z⟫_ℝ` for all
`x ∈ C`. -/
theorem mem_viSolSet_iff_minty {C : Set H} (hC_conv : Convex ℝ C) {F : H → H}
    (hF_cont : ContinuousOn F C) (hF_mon : GameTheory.IsMonotoneOperatorOn C F)
    {z : H} (hz : z ∈ C) :
    z ∈ GameTheory.viSolSet C F ↔ ∀ x ∈ C, 0 ≤ ⟪F x, x - z⟫_ℝ :=
  mem_viSolSet_iff_minty_of_pseudoMonotone hC_conv hF_cont hF_mon.isPseudoMonotoneOperatorOn hz

/-- Projected fixed-point reformulation of `GameTheory.viSolSet C F` via
`Metric.nearestPointProj`: in a complete real inner product space, for a nonempty closed convex set
`C` and any step size `0 < γ`, `x ∈ GameTheory.viSolSet C F` if and only if
`Metric.nearestPointProj C (x - γ • F x) = x`. -/
theorem mem_viSolSet_iff_nearestPointProj_eq [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {F : H → H} {γ : ℝ} (hγ : 0 < γ) {x : H} :
    x ∈ GameTheory.viSolSet C F ↔ Metric.nearestPointProj C (x - γ • F x) = x := by
  rw [GameTheory.mem_viSolSet_iff,
    nearestPointProj_eq_hilbertProjection hC_ne hC_closed.isComplete hC_conv]
  exact GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hC_ne hC_closed.isComplete
    hC_conv hγ

end MintyAndFixedPoint

end Papers.arxiv_2101_09081
