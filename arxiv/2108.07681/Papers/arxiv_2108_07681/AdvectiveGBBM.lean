module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Tuan Nguyen, Nguyen Anh Tuan, Chao
   Yang, "Global well-posedness for fractional Sobolev-Galpern type equations",
   arXiv:2108.07681, https://arxiv.org/abs/2108.07681, DOI:
   https://doi.org/10.3934/dcds.2021206. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07681.MildOperators
public import Papers.arxiv_2108_07681.CaputoEnergy

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Global Well-Posedness for the Time-Fractional Advective Generalized BBM Equation

Formalizes Section 3.1 of Nguyen–Tuan–Yang (`arXiv:2108.07681v1`) on a bounded open domain
$\Omega \subset \mathbb{R}^d$, establishing global Lipschitzness of the advection operator
$H(u) = \eta \cdot \nabla u : D^1(\Omega) \to L^2(\Omega)$ (Eq. (7)), the weighted spaces
$\mathbb{Y}(a, \sigma)$, continuity and $\mathbb{Y}(\alpha, \sigma)$-membership of the Picard
sequence (Lemma 3.2), global existence of mild solutions on $[0, T]$ and $[0, \infty)$
(Theorem 3.3), continuous dependence and uniqueness via the $L^\infty$ fractional Grönwall
inequality (Theorem 3.4), and a concrete non-vacuity witness on the open unit ball $B(0, 1)$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2108_07681

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti
open scoped ENNReal InnerProductSpace Real RealInnerProductSpace Topology

/-! ### Section 1: Advective Operator $H(u) = \eta \cdot \nabla u$ and Eq. (7) -/

section AdvectiveOperator

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Continuous linear advective source operator
$H(u) = \eta \cdot \nabla u : D^1(\Omega) \to L^2(\Omega)$. -/
def advectiveSourceL (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d)) :
    DScale S 1 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ((innerSL ℝ η).compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).comp
    (W1p0.gradientL.comp (dOneEquivW1p0 S).toContinuousLinearMap)

/-- Pointwise evaluation formula for `advectiveSourceL`. -/
theorem advectiveSourceL_apply (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d))
    (u : DScale S 1) :
    advectiveSourceL S η u =
      (innerSL ℝ η).compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (W1p.gradient ((dOneEquivW1p0 S u : W1p0 volume Ω 2) : W1p volume Ω 2)) := by
  dsimp only [advectiveSourceL, ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearEquiv.coe_coe, W1p0.gradientL_apply]

/-- Almost-everywhere representation `(advectiveSourceL S η u) x = ⟪η, ∇u x⟫` on `Ω`. -/
@[simp]
theorem advectiveSourceL_ae (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d))
    (u : DScale S 1) :
    advectiveSourceL S η u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ⟪η, W1p.gradient ((dOneEquivW1p0 S u : W1p0 volume Ω 2) : W1p volume Ω 2) x⟫_ℝ := by
  rw [advectiveSourceL_apply]
  filter_upwards [(innerSL ℝ η).coeFn_compLpL
    (W1p.gradient ((dOneEquivW1p0 S u : W1p0 volume Ω 2) : W1p volume Ω 2))] with x hx
  simpa only [innerSL_apply_apply] using hx

private lemma opNorm_innerSL_le (η : EuclideanSpace ℝ (Fin d)) :
    ‖innerSL ℝ η‖ ≤ ‖η‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg η) fun x ↦ by
    rw [innerSL_apply_apply, Real.norm_eq_abs]
    exact abs_real_inner_le_norm η x

/-- Norm estimate `‖advectiveSourceL S η u‖_{L²(Ω)} ≤ ‖η‖ * ‖u‖_{D¹(Ω)}`. -/
theorem norm_advectiveSourceL_apply_le (S : DirichletSpectrum Ω)
    (η : EuclideanSpace ℝ (Fin d)) (u : DScale S 1) :
    ‖advectiveSourceL S η u‖ ≤ ‖η‖ * ‖u‖ := by
  rw [advectiveSourceL_apply]
  calc
    ‖(innerSL ℝ η).compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (W1p.gradient ((dOneEquivW1p0 S u : W1p0 volume Ω 2) : W1p volume Ω 2))‖
        ≤ ‖(innerSL ℝ η).compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))‖ *
            ‖W1p.gradient ((dOneEquivW1p0 S u : W1p0 volume Ω 2) : W1p volume Ω 2)‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖innerSL ℝ η‖ *
            ‖W1p.gradient ((dOneEquivW1p0 S u : W1p0 volume Ω 2) : W1p volume Ω 2)‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compLpL_le _) (norm_nonneg _)
    _ ≤ ‖η‖ * ‖u‖ := by
          rw [norm_gradient_dOneEquivW1p0 S u]
          exact mul_le_mul_of_nonneg_right (opNorm_innerSL_le η) (norm_nonneg u)

/-- Operator-norm bound `‖advectiveSourceL S η‖ ≤ ‖η‖`. -/
theorem norm_advectiveSourceL_le (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d)) :
    ‖advectiveSourceL S η‖ ≤ ‖η‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg η) (norm_advectiveSourceL_apply_le S η)

/-- **Eq. (7)** (`Global Lipschitzian`): global Lipschitz continuity of `advectiveSourceL`
with sharp constant `‖η‖`. -/
theorem advectiveSource_global_lipschitz (S : DirichletSpectrum Ω)
    (η : EuclideanSpace ℝ (Fin d)) (w v : DScale S 1) :
    ‖advectiveSourceL S η w - advectiveSourceL S η v‖ ≤ ‖η‖ * ‖w - v‖ := by
  rw [← map_sub]
  exact norm_advectiveSourceL_apply_le S η (w - v)

/-- Advective forcing $H(u) = \eta \cdot \nabla u : D^1(\Omega) \to L^2(\Omega)$. -/
def advectiveSource (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d))
    (u : DScale S 1) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  advectiveSourceL S η u

/-- Definitional unfolding of `advectiveSource`. -/
theorem advectiveSource_def (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d))
    (u : DScale S 1) :
    advectiveSource S η u = advectiveSourceL S η u :=
  advectiveSource.eq_1 S η u

/-- Almost-everywhere representation of `advectiveSource`. -/
@[simp]
theorem advectiveSource_ae (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d))
    (u : DScale S 1) :
    advectiveSource S η u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ⟪η, W1p.gradient ((dOneEquivW1p0 S u : W1p0 volume Ω 2) : W1p volume Ω 2) x⟫_ℝ :=
  advectiveSourceL_ae S η u

/-- `advectiveSource` vanishes at `0`. -/
@[simp]
theorem advectiveSource_zero (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d)) :
    advectiveSource S η 0 = 0 :=
  (advectiveSourceL S η).map_zero

/-- Additivity of `advectiveSource`. -/
theorem advectiveSource_add (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d))
    (w v : DScale S 1) :
    advectiveSource S η (w + v) = advectiveSource S η w + advectiveSource S η v :=
  (advectiveSourceL S η).map_add w v

/-- Subtractivity of `advectiveSource`. -/
theorem advectiveSource_sub (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d))
    (w v : DScale S 1) :
    advectiveSource S η (w - v) = advectiveSource S η w - advectiveSource S η v :=
  (advectiveSourceL S η).map_sub w v

/-- Homogeneous scaling of `advectiveSource`. -/
theorem advectiveSource_smul (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d))
    (c : ℝ) (u : DScale S 1) :
    advectiveSource S η (c • u) = c • advectiveSource S η u :=
  (advectiveSourceL S η).map_smul c u

/-- Strictly positive global Lipschitz constant $\mathscr{C}_1 = \|\eta\| + 1 > 0$ for
the advective forcing $H(u) = \eta \cdot \nabla u$. -/
def advectiveLipConst {d : ℕ} (η : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖η‖ + 1

/-- Definitional unfolding of `advectiveLipConst`. -/
theorem advectiveLipConst_def {d : ℕ} (η : EuclideanSpace ℝ (Fin d)) :
    advectiveLipConst η = ‖η‖ + 1 :=
  advectiveLipConst.eq_1 η

/-- Strict positivity of `advectiveLipConst`. -/
@[simp]
theorem advectiveLipConst_pos {d : ℕ} (η : EuclideanSpace ℝ (Fin d)) :
    0 < advectiveLipConst η := by
  rw [advectiveLipConst_def]
  positivity

/-- Global Lipschitz estimate for `advectiveSource` with strictly positive constant
`advectiveLipConst η`. -/
theorem advectiveSource_lipschitz_pos (S : DirichletSpectrum Ω)
    (η : EuclideanSpace ℝ (Fin d)) (w v : DScale S 1) :
    ‖advectiveSource S η w - advectiveSource S η v‖ ≤ advectiveLipConst η * ‖w - v‖ := by
  rw [advectiveSource_def, advectiveSource_def, advectiveLipConst_def]
  exact (advectiveSource_global_lipschitz S η w v).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- Norm bound `‖advectiveSource S η u‖ ≤ advectiveLipConst η * ‖u‖`. -/
theorem norm_advectiveSource_le (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d))
    (u : DScale S 1) :
    ‖advectiveSource S η u‖ ≤ advectiveLipConst η * ‖u‖ := by
  simpa only [advectiveSource_zero, sub_zero] using
    advectiveSource_lipschitz_pos S η u 0

/-- Exact operator norm `‖lpTwoToDNegScale S zero_le_one‖ = θ₀^{-1/2}`. -/
theorem opNorm_lpTwoToDNegScale_one_eq (S : DirichletSpectrum Ω) :
    ‖lpTwoToDNegScale S zero_le_one‖ = (S.kappa 0) ^ (-(1 : ℝ) / 2) := by
  refine le_antisymm (opNorm_lpTwoToDNegScale_le S zero_le_one) ?_
  have hb : ‖S.basis 0‖ = 1 := S.basis.orthonormal.norm_eq_one 0
  have hd : ‖dScaleBasisVec S 1 0‖ = (S.kappa 0) ^ (1 / 2 : ℝ) :=
    norm_dScaleBasisVec S 1 0
  have h1 : (1 : ℝ) ≤
      ‖lpTwoToDNegScale S zero_le_one‖ * (S.kappa 0) ^ (1 / 2 : ℝ) := by
    calc (1 : ℝ)
        = |⟪S.basis 0, S.basis 0⟫_ℝ| := by
            rw [real_inner_self_eq_norm_sq, hb, one_pow, abs_one]
      _ = ‖lpTwoToDNegScale S zero_le_one (S.basis 0) (dScaleBasisVec S 1 0)‖ := by
            rw [lpTwoToDNegScale_apply, dScaleBasisVec_val, Real.norm_eq_abs]
      _ ≤ ‖lpTwoToDNegScale S zero_le_one (S.basis 0)‖ * ‖dScaleBasisVec S 1 0‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖lpTwoToDNegScale S zero_le_one‖ * ‖S.basis 0‖) * ‖dScaleBasisVec S 1 0‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖lpTwoToDNegScale S zero_le_one‖ * (S.kappa 0) ^ (1 / 2 : ℝ) := by
            rw [hb, mul_one, hd]
  have hk_pos : 0 < (S.kappa 0) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos S.kappa_pos _
  rw [← div_le_iff₀ hk_pos] at h1
  refine le_trans ?_ h1
  rw [one_div, ← Real.rpow_neg S.kappa_pos.le, show -(1 / 2 : ℝ) = -(1 : ℝ) / 2 by ring]

/-- Strict positivity of `‖lpTwoToDNegScale S zero_le_one‖`. -/
theorem opNorm_lpTwoToDNegScale_one_pos (S : DirichletSpectrum Ω) :
    0 < ‖lpTwoToDNegScale S zero_le_one‖ := by
  rw [opNorm_lpTwoToDNegScale_one_eq]
  exact Real.rpow_pos_of_pos S.kappa_pos _

/-- Dual-scale Lipschitz bound for the lifted advective forcing in $D^{-1}(\Omega)$. -/
theorem norm_lpTwoToDNegScale_advectiveSource_sub_le (S : DirichletSpectrum Ω)
    (η : EuclideanSpace ℝ (Fin d)) (w v : DScale S 1) :
    ‖lpTwoToDNegScale S zero_le_one (advectiveSource S η w) -
        lpTwoToDNegScale S zero_le_one (advectiveSource S η v)‖ ≤
      ‖lpTwoToDNegScale S zero_le_one‖ * advectiveLipConst η * ‖w - v‖ := by
  rw [← map_sub]
  calc
    ‖lpTwoToDNegScale S zero_le_one (advectiveSource S η w - advectiveSource S η v)‖
        ≤ ‖lpTwoToDNegScale S zero_le_one‖ *
            ‖advectiveSource S η w - advectiveSource S η v‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖lpTwoToDNegScale S zero_le_one‖ * (advectiveLipConst η * ‖w - v‖) :=
          mul_le_mul_of_nonneg_left (advectiveSource_lipschitz_pos S η w v) (norm_nonneg _)
    _ = ‖lpTwoToDNegScale S zero_le_one‖ * advectiveLipConst η * ‖w - v‖ := by ring

end AdvectiveOperator

/-! ### Section 2: Mild Solutions and Weighted Space $\mathbb{Y}(a, \sigma)$ -/

section MildAndWeightedSpace

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Predicate expressing that `u : ℝ → DScale S 1` is a mild solution on `[0, T]` to the
time-fractional advective generalized BBM equation with initial datum `u₀`. -/
def IsAdvectiveMildSolution {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d)) (T : ℝ) (u₀ : DScale S 1)
    (u : ℝ → DScale S 1) : Prop :=
  ContinuousOn u (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      u t = opS hα0 hα1 S zero_le_one t u₀ +
        duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num)
          (fun τ ↦ lpTwoToDNegScale S zero_le_one (advectiveSource S η (u τ))) t

/-- Definitional unfolding of `IsAdvectiveMildSolution`. -/
theorem isAdvectiveMildSolution_def {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d)) (T : ℝ) (u₀ : DScale S 1)
    (u : ℝ → DScale S 1) :
    IsAdvectiveMildSolution hα0 hα1 S η T u₀ u ↔
      ContinuousOn u (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          u t = opS hα0 hα1 S zero_le_one t u₀ +
            duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num)
              (fun τ ↦ lpTwoToDNegScale S zero_le_one (advectiveSource S η (u τ))) t :=
  Iff.rfl

/-- Continuity on `[0, T]` of any advective mild solution. -/
theorem IsAdvectiveMildSolution.continuousOn {α : ℝ} {hα0 : 0 < α} {hα1 : α < 1}
    {S : DirichletSpectrum Ω} {η : EuclideanSpace ℝ (Fin d)} {T : ℝ} {u₀ : DScale S 1}
    {u : ℝ → DScale S 1} (hu : IsAdvectiveMildSolution hα0 hα1 S η T u₀ u) :
    ContinuousOn u (Set.Icc 0 T) :=
  hu.1

/-- Mild integral equation satisfied on `[0, T]` by any advective mild solution. -/
theorem IsAdvectiveMildSolution.mild_eq {α : ℝ} {hα0 : 0 < α} {hα1 : α < 1}
    {S : DirichletSpectrum Ω} {η : EuclideanSpace ℝ (Fin d)} {T : ℝ} {u₀ : DScale S 1}
    {u : ℝ → DScale S 1} (hu : IsAdvectiveMildSolution hα0 hα1 S η T u₀ u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    u t = opS hα0 hα1 S zero_le_one t u₀ +
      duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num)
        (fun τ ↦ lpTwoToDNegScale S zero_le_one (advectiveSource S η (u τ))) t :=
  hu.2 t ht

/-- Initial-condition evaluation `u 0 = u₀` for any advective mild solution on `[0, T]`
with `0 ≤ T`. -/
theorem IsAdvectiveMildSolution.at_zero {α : ℝ} {hα0 : 0 < α} {hα1 : α < 1}
    {S : DirichletSpectrum Ω} {η : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hT : 0 ≤ T)
    {u₀ : DScale S 1} {u : ℝ → DScale S 1}
    (hu : IsAdvectiveMildSolution hα0 hα1 S η T u₀ u) :
    u 0 = u₀ := by
  have h := hu.mild_eq ⟨le_rfl, hT⟩
  simpa only [opS_zero, ContinuousLinearMap.id_apply, duhamelOpR_zero, add_zero] using h

/-- Restriction of an advective mild solution from `[0, T₂]` to `[0, T₁]` for `T₁ ≤ T₂`. -/
theorem IsAdvectiveMildSolution.mono {α : ℝ} {hα0 : 0 < α} {hα1 : α < 1}
    {S : DirichletSpectrum Ω} {η : EuclideanSpace ℝ (Fin d)} {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    {u₀ : DScale S 1} {u : ℝ → DScale S 1}
    (hu : IsAdvectiveMildSolution hα0 hα1 S η T₂ u₀ u) :
    IsAdvectiveMildSolution hα0 hα1 S η T₁ u₀ u :=
  ⟨hu.1.mono (Icc_subset_Icc_right hT), fun t ht ↦ hu.2 t (Icc_subset_Icc_right hT ht)⟩

/-- Membership in the weighted Banach space $\mathbb{Y}(a, \sigma)$ on $[0, T]$:
continuous curves $w \in C([0, T]; D^1(\Omega))$ with $w(0) = u_0$ and
$\sup_{t \in (0, T]} t^a e^{-\sigma t} \|w(t)\|_{D^1(\Omega)} < \infty$. -/
def IsInWeightedSpaceY (S : DirichletSpectrum Ω) (T a σ : ℝ) (u₀ : DScale S 1)
    (w : ℝ → DScale S 1) : Prop :=
  ContinuousOn w (Set.Icc 0 T) ∧ w 0 = u₀ ∧
    BddAbove ((fun t : ℝ ↦ t ^ a * Real.exp (-σ * t) * ‖w t‖) '' Set.Ioc 0 T)

/-- Definitional unfolding of `IsInWeightedSpaceY`. -/
theorem isInWeightedSpaceY_def (S : DirichletSpectrum Ω) (T a σ : ℝ) (u₀ : DScale S 1)
    (w : ℝ → DScale S 1) :
    IsInWeightedSpaceY S T a σ u₀ w ↔
      ContinuousOn w (Set.Icc 0 T) ∧ w 0 = u₀ ∧
        BddAbove ((fun t : ℝ ↦ t ^ a * Real.exp (-σ * t) * ‖w t‖) '' Set.Ioc 0 T) :=
  Iff.rfl

/-- Every curve in $C([0, T]; D^1(\Omega))$ with $w(0) = u_0$ lies in $\mathbb{Y}(a, \sigma)$
whenever $a \ge 0$. -/
theorem isInWeightedSpaceY_of_continuousOn (S : DirichletSpectrum Ω) {T a : ℝ} (ha : 0 ≤ a)
    (σ : ℝ) {u₀ : DScale S 1} {w : ℝ → DScale S 1} (hw : ContinuousOn w (Set.Icc 0 T))
    (hw0 : w 0 = u₀) :
    IsInWeightedSpaceY S T a σ u₀ w := by
  refine ⟨hw, hw0, ?_⟩
  rcases le_or_gt T 0 with hT | hT
  · rw [Set.Ioc_eq_empty_of_le hT, Set.image_empty]
    exact bddAbove_empty
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
    have hM_nn : 0 ≤ M := (norm_nonneg (w 0)).trans (hM 0 ⟨le_rfl, hT.le⟩)
    refine ⟨T ^ a * max 1 (Real.exp (-σ * T)) * M, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht_pow : t ^ a ≤ T ^ a := Real.rpow_le_rpow ht.1.le ht.2 ha
    have ht_exp : Real.exp (-σ * t) ≤ max 1 (Real.exp (-σ * T)) := by
      by_cases hσ : 0 ≤ σ
      · exact (Real.exp_le_one_iff.mpr (by nlinarith [ht.1])).trans (le_max_left _ _)
      · have hle : -σ * t ≤ -σ * T := by nlinarith [ht.2]
        exact (Real.exp_le_exp.mpr hle).trans (le_max_right _ _)
    have ht_w : ‖w t‖ ≤ M := hM t (Ioc_subset_Icc_self ht)
    have hpow_nn : 0 ≤ t ^ a := Real.rpow_nonneg ht.1.le a
    have hexp_nn : 0 ≤ Real.exp (-σ * t) := (Real.exp_pos _).le
    calc
      t ^ a * Real.exp (-σ * t) * ‖w t‖
          ≤ T ^ a * max 1 (Real.exp (-σ * T)) * M :=
            mul_le_mul (mul_le_mul ht_pow ht_exp hexp_nn (Real.rpow_nonneg hT.le a)) ht_w
              (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg hT.le a) (le_trans zero_le_one
                (le_max_left _ _)))

/-- Every advective mild solution on `[0, T]` (`T ≥ 0`) belongs to $\mathbb{Y}(a, \sigma)$ for
every $a \ge 0$ and $\sigma \in \mathbb{R}$. -/
theorem IsAdvectiveMildSolution.mem_weightedSpaceY {α : ℝ} {hα0 : 0 < α} {hα1 : α < 1}
    {S : DirichletSpectrum Ω} {η : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hT : 0 ≤ T)
    {a : ℝ} (ha : 0 ≤ a) (σ : ℝ) {u₀ : DScale S 1} {u : ℝ → DScale S 1}
    (hu : IsAdvectiveMildSolution hα0 hα1 S η T u₀ u) :
    IsInWeightedSpaceY S T a σ u₀ u :=
  isInWeightedSpaceY_of_continuousOn S ha σ hu.continuousOn (hu.at_zero hT)

end MildAndWeightedSpace

/-! ### Section 3: Picard Sequence and Lemma 3.2 -/

section PicardIteration

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Inductively defined Picard sequence for the time-fractional advective GBBM equation
(zero-indexed: `n = 0` corresponds to $w_1(t) = \mathscr{S}(t) u_0$). -/
def advectivePicard {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    (η : EuclideanSpace ℝ (Fin d)) (u₀ : DScale S 1) : ℕ → ℝ → DScale S 1
  | 0, t => opS hα0 hα1 S zero_le_one t u₀
  | n + 1, t =>
    opS hα0 hα1 S zero_le_one t u₀ +
      duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num)
        (fun τ ↦ lpTwoToDNegScale S zero_le_one
          (advectiveSource S η (advectivePicard hα0 hα1 S η u₀ n τ))) t

/-- Base case (`n = 0`) of `advectivePicard`. -/
@[simp]
theorem advectivePicard_zero_iter {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d)) (u₀ : DScale S 1) (t : ℝ) :
    advectivePicard hα0 hα1 S η u₀ 0 t = opS hα0 hα1 S zero_le_one t u₀ :=
  advectivePicard.eq_1 hα0 hα1 S η u₀ t

/-- Successor recurrence of `advectivePicard`. -/
theorem advectivePicard_succ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d)) (u₀ : DScale S 1)
    (n : ℕ) (t : ℝ) :
    advectivePicard hα0 hα1 S η u₀ (n + 1) t =
      opS hα0 hα1 S zero_le_one t u₀ +
        duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num)
          (fun τ ↦ lpTwoToDNegScale S zero_le_one
            (advectiveSource S η (advectivePicard hα0 hα1 S η u₀ n τ))) t :=
  advectivePicard.eq_2 hα0 hα1 S η u₀ t n

/-- Every Picard iterate satisfies the initial condition `w_n(0) = u₀`. -/
@[simp]
theorem advectivePicard_at_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d)) (u₀ : DScale S 1) (n : ℕ) :
    advectivePicard hα0 hα1 S η u₀ n 0 = u₀ := by
  cases n with
  | zero => simp [advectivePicard_zero_iter]
  | succ n => simp [advectivePicard_succ]

private noncomputable def advectiveLiftCLM (S : DirichletSpectrum Ω)
    (η : EuclideanSpace ℝ (Fin d)) :
    DScale S 1 →L[ℝ] DNegScale S 1 :=
  (lpTwoToDNegScale S zero_le_one).comp (advectiveSourceL S η)

private lemma advectiveLiftCLM_apply (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d))
    (u : DScale S 1) :
    advectiveLiftCLM S η u = lpTwoToDNegScale S zero_le_one (advectiveSource S η u) := by
  rw [advectiveLiftCLM, ContinuousLinearMap.comp_apply, advectiveSource_def]

/-- **Lemma 3.2**: Every Picard iterate $w_n$ belongs to $C([0, T]; D^1(\Omega))$. -/
theorem lemma3_2_advectivePicard_continuousOn {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d)) (T : ℝ) (u₀ : DScale S 1)
    (n : ℕ) :
    ContinuousOn (advectivePicard hα0 hα1 S η u₀ n) (Set.Icc 0 T) := by
  induction n with
  | zero =>
    have h0 : advectivePicard hα0 hα1 S η u₀ 0 = fun t ↦ opS hα0 hα1 S zero_le_one t u₀ :=
      funext (advectivePicard_zero_iter hα0 hα1 S η u₀)
    rw [h0]
    exact (continuous_opS_apply hα0 hα1 S zero_le_one u₀).continuousOn
  | succ n ih =>
    rcases lt_or_ge T 0 with hT | hT
    · rw [Set.Icc_eq_empty_of_lt hT]
      exact continuousOn_empty _
    · let g : ℝ → DNegScale S 1 := fun τ ↦ advectiveLiftCLM S η
        (advectivePicard hα0 hα1 S η u₀ n τ)
      have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
        (advectiveLiftCLM S η).continuous.comp_continuousOn ih
      have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc 0 T)) :=
        hg_cont.aestronglyMeasurable_of_isCompact isCompact_Icc measurableSet_Icc
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
      have hduh : ContinuousOn
          (duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num) g) (Set.Icc 0 T) :=
        continuousOn_duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num) hg_meas hB
      have heq : advectivePicard hα0 hα1 S η u₀ (n + 1) =
          fun t ↦ opS hα0 hα1 S zero_le_one t u₀ +
            duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num) g t := by
        funext t
        rw [advectivePicard_succ]
        simp only [g, advectiveLiftCLM_apply]
      rw [heq]
      exact (continuous_opS_apply hα0 hα1 S zero_le_one u₀).continuousOn.add hduh

/-- Every Picard iterate $w_n$ belongs to $\mathbb{Y}(\alpha, \sigma)$ for any
$\sigma \in \mathbb{R}$. -/
theorem advectivePicard_mem_weightedSpace {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d)) (T σ : ℝ)
    (u₀ : DScale S 1) (n : ℕ) :
    IsInWeightedSpaceY S T α σ u₀ (advectivePicard hα0 hα1 S η u₀ n) :=
  isInWeightedSpaceY_of_continuousOn S hα0.le σ
    (lemma3_2_advectivePicard_continuousOn hα0 hα1 S η T u₀ n)
    (advectivePicard_at_zero hα0 hα1 S η u₀ n)

end PicardIteration

/-! ### Section 4: Theorem 3.3 (Global Existence on `[0, T]`) -/

section GlobalExistenceOn

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma integral_sub_rpow_mul_rpow_mul_exp {α σ t : ℝ} (ht : 0 < t) :
    ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * τ ^ (-α) * Real.exp (-σ * (t - τ)) =
      ∫ s in (0 : ℝ)..1, s ^ (-α) * (1 - s) ^ (α - 1) * Real.exp (-σ * t * (1 - s)) := by
  have hcomp := intervalIntegral.smul_integral_comp_mul_left
    (fun τ : ℝ ↦ (t - τ) ^ (α - 1) * τ ^ (-α) * Real.exp (-σ * (t - τ))) t
    (a := (0 : ℝ)) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul, ← intervalIntegral.integral_const_mul] at hcomp
  rw [← hcomp]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hs0 : 0 < s := hs.1
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  rw [show t - t * s = t * (1 - s) by ring,
    Real.mul_rpow ht.le hs1.le, Real.mul_rpow ht.le hs0.le]
  have hpow : t * (t ^ (α - 1) * t ^ (-α)) = 1 := by
    rw [← Real.rpow_add ht, show (α - 1) + -α = -1 by ring, Real.rpow_neg ht.le, Real.rpow_one,
      mul_inv_cancel₀ ht.ne']
  calc
    t * ((t ^ (α - 1) * (1 - s) ^ (α - 1)) * (t ^ (-α) * s ^ (-α)) *
        Real.exp (-σ * (t * (1 - s))))
        = (t * (t ^ (α - 1) * t ^ (-α))) *
            (s ^ (-α) * (1 - s) ^ (α - 1) * Real.exp (-σ * t * (1 - s))) := by
          rw [← mul_assoc (-σ) t (1 - s)]; ring
    _ = s ^ (-α) * (1 - s) ^ (α - 1) * Real.exp (-σ * t * (1 - s)) := by
          rw [hpow, one_mul]

private lemma intervalIntegrable_sub_rpow_mul_rpow {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) :
    IntervalIntegrable (fun τ : ℝ ↦ (t - τ) ^ (α - 1) * τ ^ (-α)) volume 0 t := by
  have h0 : IntervalIntegrable (fun s : ℝ ↦ s ^ (-α) * (1 - s) ^ (α - 1)) volume 0 1 := by
    simpa only [sub_sub_cancel_left, neg_sub] using
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := 1 - α) (b := α)
        (sub_pos.mpr hα1) hα0 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hcomp : IntervalIntegrable
      (fun τ : ℝ ↦ t⁻¹ * ((τ * t⁻¹) ^ (-α) * (1 - τ * t⁻¹) ^ (α - 1))) volume 0 t := by
    have h := (h0.comp_mul_right (c := t⁻¹)).const_mul t⁻¹
    rwa [zero_div, div_inv_eq_mul, one_mul] at h
  refine hcomp.congr fun τ hτ ↦ ?_
  rw [uIoc_of_le ht.le] at hτ
  have hτ0 : 0 < τ := hτ.1
  have hτt : 0 ≤ t - τ := sub_nonneg.mpr hτ.2
  have h1 : (τ * t⁻¹) ^ (-α) = t ^ α * τ ^ (-α) := by
    rw [Real.mul_rpow hτ0.le (inv_nonneg.mpr ht.le), Real.inv_rpow ht.le,
      Real.rpow_neg ht.le, inv_inv, mul_comm]
  have h2 : (1 - τ * t⁻¹) ^ (α - 1) = t ^ (1 - α) * (t - τ) ^ (α - 1) := by
    rw [show 1 - τ * t⁻¹ = (t - τ) * t⁻¹ by field_simp [ht.ne'],
      Real.mul_rpow hτt (inv_nonneg.mpr ht.le), Real.inv_rpow ht.le,
      ← Real.rpow_neg ht.le, neg_sub, mul_comm]
  have hpow : t ^ α * t ^ (1 - α) = t := by
    rw [← Real.rpow_add ht, add_sub_cancel, Real.rpow_one]
  calc
    t⁻¹ * ((τ * t⁻¹) ^ (-α) * (1 - τ * t⁻¹) ^ (α - 1))
        = t⁻¹ * ((t ^ α * t ^ (1 - α)) * ((t - τ) ^ (α - 1) * τ ^ (-α))) := by
          rw [h1, h2]; ring
    _ = (t⁻¹ * t) * ((t - τ) ^ (α - 1) * τ ^ (-α)) := by rw [hpow]; ring
    _ = (t - τ) ^ (α - 1) * τ ^ (-α) := by rw [inv_mul_cancel₀ ht.ne', one_mul]

private lemma integral_sub_rpow_mul_rpow {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * τ ^ (-α) = ProbabilityTheory.beta (1 - α) α := by
  have h := integral_sub_rpow_mul_rpow_mul_exp (α := α) (σ := 0) ht
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at h
  rw [h]
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow (a := 1 - α) (b := α)
    (sub_pos.mpr hα1) hα0
  simpa only [sub_sub_cancel_left, neg_sub] using hbeta

private lemma integrableOn_sub_rpow_mul_rpow_mul_exp {α σ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ : 0 < σ) (ht : 0 < t) :
    IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (α - 1) * τ ^ (-α) * Real.exp (σ * τ)) (Set.Ioo 0 t) := by
  have hint_base : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (α - 1) * τ ^ (-α)) (Set.Ioo 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
      (intervalIntegrable_sub_rpow_mul_rpow hα0 hα1 ht)
  have hdom : IntegrableOn
      (fun τ : ℝ ↦ Real.exp (σ * t) * ((t - τ) ^ (α - 1) * τ ^ (-α))) (Set.Ioo 0 t) :=
    hint_base.const_mul _
  have hmeas : AEStronglyMeasurable
      (fun τ : ℝ ↦ (t - τ) ^ (α - 1) * τ ^ (-α) * Real.exp (σ * τ))
      (volume.restrict (Set.Ioo 0 t)) :=
    hint_base.1.mul ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  have hnn : 0 ≤ (t - τ) ^ (α - 1) * τ ^ (-α) :=
    mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _) (Real.rpow_nonneg hτ.1.le _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (Real.exp_pos _).le), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2.le hσ.le)) hnn

private lemma norm_sub_le_sum_Ico {E : Type*} [NormedAddCommGroup E]
    (f : ℕ → E) (n k : ℕ) :
    ‖f (n + k) - f n‖ ≤ ∑ j ∈ Finset.Ico n (n + k), ‖f (j + 1) - f j‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right n k)]
    calc
      ‖f (n + k + 1) - f n‖
          = ‖(f (n + k + 1) - f (n + k)) + (f (n + k) - f n)‖ := by congr 1; abel
      _ ≤ ‖f (n + k + 1) - f (n + k)‖ + ‖f (n + k) - f n‖ := norm_add_le _ _
      _ ≤ ‖f (n + k + 1) - f (n + k)‖ + ∑ j ∈ Finset.Ico n (n + k), ‖f (j + 1) - f j‖ := by
          gcongr
      _ = (∑ j ∈ Finset.Ico n (n + k), ‖f (j + 1) - f j‖) + ‖f (n + k + 1) - f (n + k)‖ :=
          add_comm _ _

private lemma advectivePicard_weighted_step_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d)) {T σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (u₀ : DScale S 1) {D : ℝ} (n : ℕ)
    (hD_pt : ∀ {τ : ℝ}, τ ∈ Set.Ioc (0 : ℝ) T →
      τ ^ α * Real.exp (-σ₀ * τ) *
        ‖advectivePicard hα0 hα1 S η u₀ (n + 1) τ -
          advectivePicard hα0 hα1 S η u₀ n τ‖ ≤ D)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) :
    ‖advectivePicard hα0 hα1 S η u₀ (n + 2) t -
        advectivePicard hα0 hα1 S η u₀ (n + 1) t‖ ≤
      (opRBound α * ‖lpTwoToDNegScale S zero_le_one‖ * advectiveLipConst η) *
        (D * ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * τ ^ (-α) * Real.exp (σ₀ * τ)) := by
  let w := advectivePicard hα0 hα1 S η u₀
  have hg_data : ∀ k : ℕ, ∃ B : ℝ,
      AEStronglyMeasurable (fun τ ↦ advectiveLiftCLM S η (w k τ))
        (volume.restrict (Set.Icc 0 T)) ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) T, ‖advectiveLiftCLM S η (w k τ)‖ ≤ B := fun k ↦ by
    have hg_cont : ContinuousOn (fun τ ↦ advectiveLiftCLM S η (w k τ)) (Set.Icc 0 T) :=
      (advectiveLiftCLM S η).continuous.comp_continuousOn
        (lemma3_2_advectivePicard_continuousOn hα0 hα1 S η T u₀ k)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    exact ⟨B, hg_cont.aestronglyMeasurable_of_isCompact isCompact_Icc measurableSet_Icc, hB⟩
  obtain ⟨B₁, hm₁, hb₁⟩ := hg_data (n + 1)
  obtain ⟨B₀, hm₀, hb₀⟩ := hg_data n
  have hsub_duh : w (n + 2) t - w (n + 1) t =
      duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num)
        (fun τ ↦ advectiveLiftCLM S η (w (n + 1) τ)) t -
      duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num)
        (fun τ ↦ advectiveLiftCLM S η (w n τ)) t := by
    dsimp only [w]
    rw [advectivePicard_succ hα0 hα1 S η u₀ (n + 1) t,
      advectivePicard_succ hα0 hα1 S η u₀ n t]
    simp only [advectiveLiftCLM_apply]
    abel
  change ‖w (n + 2) t - w (n + 1) t‖ ≤ _
  rw [hsub_duh]
  have hduh := norm_duhamelOpR_sub_le hα0 hα1 S zero_le_one zero_le_one (by norm_num)
    ht.1.le ht.2 hm₁ hb₁ hm₀ hb₀
  have hc_l : ContinuousOn (fun τ ↦
      ‖advectiveLiftCLM S η (w (n + 1) τ) - advectiveLiftCLM S η (w n τ)‖) (Set.Icc 0 t) :=
    (((advectiveLiftCLM S η).continuous.comp_continuousOn
      ((lemma3_2_advectivePicard_continuousOn hα0 hα1 S η T u₀ (n + 1)).mono
        (Icc_subset_Icc_right ht.2))).sub
      ((advectiveLiftCLM S η).continuous.comp_continuousOn
        ((lemma3_2_advectivePicard_continuousOn hα0 hα1 S η T u₀ n).mono
          (Icc_subset_Icc_right ht.2)))).norm
  obtain ⟨BL, hBL⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_l
  have hint_ker : IntervalIntegrable (fun τ : ℝ ↦ (t - τ) ^ (α - 1)) volume 0 t := by
    simpa only [sub_sub_cancel] using
      (intervalIntegral.intervalIntegrable_rpow' (a := t - 0) (b := t - t)
        (by linarith : -1 < α - 1)).comp_sub_left t
  have hint_lhs : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (α - 1) *
      ‖advectiveLiftCLM S η (w (n + 1) τ) - advectiveLiftCLM S η (w n τ)‖) (Set.Ioo 0 t) := by
    have hdom : IntegrableOn (fun τ : ℝ ↦ BL * (t - τ) ^ (α - 1)) (Set.Ioo 0 t) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp hint_ker).const_mul BL
    have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ (t - τ) ^ (α - 1) *
        ‖advectiveLiftCLM S η (w (n + 1) τ) - advectiveLiftCLM S η (w n τ)‖)
        (volume.restrict (Set.Ioo 0 t)) :=
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp hint_ker).1).mul
        ((hc_l.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hnn : 0 ≤ (t - τ) ^ (α - 1) := Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (norm_nonneg _)), mul_comm BL]
    have hBL' : ‖advectiveLiftCLM S η (w (n + 1) τ) - advectiveLiftCLM S η (w n τ)‖ ≤ BL := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        hBL τ (Ioo_subset_Icc_self hτ)
    exact mul_le_mul_of_nonneg_left hBL' hnn
  have hint_exp := integrableOn_sub_rpow_mul_rpow_mul_exp hα0 hα1 hσ₀ ht.1
  have hint_rhs : IntegrableOn
      (fun τ : ℝ ↦ (‖lpTwoToDNegScale S zero_le_one‖ * advectiveLipConst η * D) *
        ((t - τ) ^ (α - 1) * τ ^ (-α) * Real.exp (σ₀ * τ))) (Set.Ioo 0 t) :=
    hint_exp.const_mul _
  have h_int_le :
      (∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) *
        ‖advectiveLiftCLM S η (w (n + 1) τ) - advectiveLiftCLM S η (w n τ)‖) ≤
      (‖lpTwoToDNegScale S zero_le_one‖ * advectiveLipConst η * D) *
        ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * τ ^ (-α) * Real.exp (σ₀ * τ) := by
    rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun τ hτ ↦ ?_
    have hτ_mem : τ ∈ Set.Ioc (0 : ℝ) T := ⟨hτ.1, hτ.2.le.trans ht.2⟩
    have hτ_pos : 0 < τ := hτ.1
    have hbd_D := hD_pt hτ_mem
    have hnorm_w : ‖w (n + 1) τ - w n τ‖ ≤ D * (τ ^ (-α) * Real.exp (σ₀ * τ)) := by
      have h1 : 0 < τ ^ α * Real.exp (-σ₀ * τ) :=
        mul_pos (Real.rpow_pos_of_pos hτ_pos α) (Real.exp_pos _)
      have hle := (le_div_iff₀' h1).mpr hbd_D
      refine hle.trans_eq ?_
      rw [div_eq_mul_inv, mul_inv, Real.rpow_neg hτ_pos.le, neg_mul, Real.exp_neg, inv_inv]
    have hlift : ‖advectiveLiftCLM S η (w (n + 1) τ) - advectiveLiftCLM S η (w n τ)‖ ≤
        ‖lpTwoToDNegScale S zero_le_one‖ * advectiveLipConst η *
          (D * (τ ^ (-α) * Real.exp (σ₀ * τ))) := by
      simp only [advectiveLiftCLM_apply]
      refine (norm_lpTwoToDNegScale_advectiveSource_sub_le S η _ _).trans ?_
      exact mul_le_mul_of_nonneg_left hnorm_w
        (mul_nonneg (norm_nonneg _) (advectiveLipConst_pos η).le)
    have hpow_nn : 0 ≤ (t - τ) ^ (α - 1) := Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _
    calc
      (t - τ) ^ (α - 1) *
          ‖advectiveLiftCLM S η (w (n + 1) τ) - advectiveLiftCLM S η (w n τ)‖
          ≤ (t - τ) ^ (α - 1) * (‖lpTwoToDNegScale S zero_le_one‖ * advectiveLipConst η *
              (D * (τ ^ (-α) * Real.exp (σ₀ * τ)))) :=
            mul_le_mul_of_nonneg_left hlift hpow_nn
      _ = (‖lpTwoToDNegScale S zero_le_one‖ * advectiveLipConst η * D) *
            ((t - τ) ^ (α - 1) * τ ^ (-α) * Real.exp (σ₀ * τ)) := by ring
  calc
    ‖duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num)
        (fun τ ↦ advectiveLiftCLM S η (w (n + 1) τ)) t -
      duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num)
        (fun τ ↦ advectiveLiftCLM S η (w n τ)) t‖
        ≤ opRBound α * ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) *
            ‖advectiveLiftCLM S η (w (n + 1) τ) - advectiveLiftCLM S η (w n τ)‖ := hduh
    _ ≤ opRBound α * ((‖lpTwoToDNegScale S zero_le_one‖ * advectiveLipConst η * D) *
          ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * τ ^ (-α) * Real.exp (σ₀ * τ)) :=
        mul_le_mul_of_nonneg_left h_int_le (opRBound_pos α).le
    _ = (opRBound α * ‖lpTwoToDNegScale S zero_le_one‖ * advectiveLipConst η) *
          (D * ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * τ ^ (-α) * Real.exp (σ₀ * τ)) := by
        ring

private lemma advectivePicard_unif_diff_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T)
    (u₀ : DScale S 1) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ (n : ℕ) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T →
      ‖advectivePicard hα0 hα1 S η u₀ (n + 2) t -
        advectivePicard hα0 hα1 S η u₀ (n + 1) t‖ ≤ M₀ * (3 / 4 : ℝ) ^ n := by
  let w := advectivePicard hα0 hα1 S η u₀
  let K : ℝ := opRBound α * ‖lpTwoToDNegScale S zero_le_one‖ * advectiveLipConst η
  have hK_pos : 0 < K :=
    mul_pos (mul_pos (opRBound_pos α) (opNorm_lpTwoToDNegScale_one_pos S))
      (advectiveLipConst_pos η)
  obtain ⟨σ₀, hσ₀_pos, hσ₀_bd⟩ := weighted_beta_decay_pointwise
    (h := α) (m := -α) (n := α - 1) (T := T) hα0 (by linarith) (by linarith) hT
    ((3 / 4 : ℝ) / K) (div_pos (by norm_num) hK_pos)
  let D : ℕ → ℝ := fun n ↦
    sSup ((fun t : ℝ ↦ t ^ α * Real.exp (-σ₀ * t) * ‖w (n + 1) t - w n t‖) '' Set.Ioc 0 T)
  have hbdd : ∀ n : ℕ, BddAbove
      ((fun t : ℝ ↦ t ^ α * Real.exp (-σ₀ * t) * ‖w (n + 1) t - w n t‖) '' Set.Ioc 0 T) := by
    intro n
    have hc : ContinuousOn (fun t ↦ w (n + 1) t - w n t) (Set.Icc 0 T) :=
      (lemma3_2_advectivePicard_continuousOn hα0 hα1 S η T u₀ (n + 1)).sub
        (lemma3_2_advectivePicard_continuousOn hα0 hα1 S η T u₀ n)
    exact (isInWeightedSpaceY_of_continuousOn S hα0.le σ₀ (u₀ := (0 : DScale S 1)) hc
      (by dsimp only [w]; rw [advectivePicard_at_zero, advectivePicard_at_zero, sub_self])).2.2
  have hne : ∀ n : ℕ,
      ((fun t : ℝ ↦ t ^ α * Real.exp (-σ₀ * t) * ‖w (n + 1) t - w n t‖) ''
        Set.Ioc 0 T).Nonempty :=
    fun n ↦ ⟨_, ⟨T, ⟨hT, le_rfl⟩, rfl⟩⟩
  have hD_nn : ∀ n : ℕ, 0 ≤ D n := fun n ↦ by
    have hmem : T ^ α * Real.exp (-σ₀ * T) * ‖w (n + 1) T - w n T‖ ≤ D n :=
      le_csSup (hbdd n) ⟨T, ⟨hT, le_rfl⟩, rfl⟩
    have hnn : 0 ≤ T ^ α * Real.exp (-σ₀ * T) * ‖w (n + 1) T - w n T‖ :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hT.le α) (Real.exp_pos _).le) (norm_nonneg _)
    exact hnn.trans hmem
  have hD_pt : ∀ (n : ℕ) {t : ℝ}, t ∈ Set.Ioc (0 : ℝ) T →
      t ^ α * Real.exp (-σ₀ * t) * ‖w (n + 1) t - w n t‖ ≤ D n :=
    fun n {_t} ht ↦ le_csSup (hbdd n) ⟨_t, ht, rfl⟩
  have hD_step : ∀ n : ℕ, D (n + 1) ≤ (3 / 4 : ℝ) * D n := fun n ↦ by
    refine csSup_le (hne (n + 1)) ?_
    rintro _ ⟨t, ht, rfl⟩
    have hbd := advectivePicard_weighted_step_le hα0 hα1 S η hσ₀_pos u₀ n (hD_pt n) ht
    have hexp_eq :
        Real.exp (-σ₀ * t) *
            ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * τ ^ (-α) * Real.exp (σ₀ * τ) =
          ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * τ ^ (-α) * Real.exp (-σ₀ * (t - τ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [show -σ₀ * (t - τ) = -σ₀ * t + σ₀ * τ by ring, Real.exp_add]
      ring
    have hQ := hσ₀_bd σ₀ le_rfl t ht
    rw [← integral_sub_rpow_mul_rpow_mul_exp ht.1] at hQ
    have hpow_nn : 0 ≤ t ^ α * Real.exp (-σ₀ * t) :=
      mul_nonneg (Real.rpow_nonneg ht.1.le α) (Real.exp_pos _).le
    calc
      t ^ α * Real.exp (-σ₀ * t) * ‖w (n + 2) t - w (n + 1) t‖
          ≤ t ^ α * Real.exp (-σ₀ * t) *
              (K * (D n * ∫ τ in (0 : ℝ)..t,
                (t - τ) ^ (α - 1) * τ ^ (-α) * Real.exp (σ₀ * τ))) :=
            mul_le_mul_of_nonneg_left hbd hpow_nn
      _ = K * (t ^ α * (Real.exp (-σ₀ * t) *
            ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * τ ^ (-α) * Real.exp (σ₀ * τ))) * D n := by
            ring
      _ = K * (t ^ α * ∫ τ in (0 : ℝ)..t,
            (t - τ) ^ (α - 1) * τ ^ (-α) * Real.exp (-σ₀ * (t - τ))) * D n := by
            rw [hexp_eq]
      _ ≤ K * ((3 / 4 : ℝ) / K) * D n := by gcongr; exact hD_nn n
      _ = (3 / 4 : ℝ) * D n := by rw [mul_div_cancel₀ _ hK_pos.ne']
  have hD_pow : ∀ n : ℕ, D n ≤ (3 / 4 : ℝ) ^ n * D 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        D (n + 1) ≤ (3 / 4 : ℝ) * D n := hD_step n
        _ ≤ (3 / 4 : ℝ) * ((3 / 4 : ℝ) ^ n * D 0) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (3 / 4 : ℝ) ^ (n + 1) * D 0 := by rw [pow_succ']; ring
  let M₀ : ℝ := K * Real.exp (σ₀ * T) * ProbabilityTheory.beta (1 - α) α * D 0
  have hbeta_pos : 0 < ProbabilityTheory.beta (1 - α) α :=
    ProbabilityTheory.beta_pos (sub_pos.mpr hα1) hα0
  have hM₀_nn : 0 ≤ M₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg hK_pos.le (Real.exp_pos _).le) hbeta_pos.le) (hD_nn 0)
  refine ⟨M₀, hM₀_nn, fun n {t} ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp only [advectivePicard_at_zero, sub_self, norm_zero]
    exact mul_nonneg hM₀_nn (pow_nonneg (by norm_num) n)
  · have hbd := advectivePicard_weighted_step_le hα0 hα1 S η hσ₀_pos u₀ n (hD_pt n)
      ⟨ht_pos, ht.2⟩
    have hint_base : IntervalIntegrable (fun τ : ℝ ↦ (t - τ) ^ (α - 1) * τ ^ (-α)) volume 0 t :=
      intervalIntegrable_sub_rpow_mul_rpow hα0 hα1 ht_pos
    have hint_lhs := integrableOn_sub_rpow_mul_rpow_mul_exp hα0 hα1 hσ₀_pos ht_pos
    have hint_rhs : IntegrableOn
        (fun τ : ℝ ↦ Real.exp (σ₀ * T) * ((t - τ) ^ (α - 1) * τ ^ (-α))) (Set.Ioo 0 t) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht_pos.le).mp hint_base).const_mul _
    have hexp_int :
        (∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * τ ^ (-α) * Real.exp (σ₀ * τ)) ≤
          Real.exp (σ₀ * T) * ProbabilityTheory.beta (1 - α) α := by
      rw [← integral_sub_rpow_mul_rpow hα0 hα1 ht_pos,
        intervalIntegral.integral_of_le ht_pos.le, intervalIntegral.integral_of_le ht_pos.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun τ hτ ↦ ?_
      have hnn : 0 ≤ (t - τ) ^ (α - 1) * τ ^ (-α) :=
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _) (Real.rpow_nonneg hτ.1.le _)
      rw [mul_comm (Real.exp (σ₀ * T))]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hτ.2.le.trans ht.2) hσ₀_pos.le)) hnn
    have hbeta_nn : 0 ≤ Real.exp (σ₀ * T) * ProbabilityTheory.beta (1 - α) α :=
      mul_nonneg (Real.exp_pos _).le hbeta_pos.le
    calc
      ‖w (n + 2) t - w (n + 1) t‖
          ≤ K * (D n * ∫ τ in (0 : ℝ)..t,
              (t - τ) ^ (α - 1) * τ ^ (-α) * Real.exp (σ₀ * τ)) := hbd
      _ ≤ K * (D n * (Real.exp (σ₀ * T) * ProbabilityTheory.beta (1 - α) α)) := by
          gcongr
          exact hD_nn n
      _ ≤ K * (((3 / 4 : ℝ) ^ n * D 0) *
            (Real.exp (σ₀ * T) * ProbabilityTheory.beta (1 - α) α)) := by
          gcongr
          exact hD_pow n
      _ = M₀ * (3 / 4 : ℝ) ^ n := by dsimp only [M₀]; ring

private lemma uniformCauchySeqOn_advectivePicard {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T)
    (u₀ : DScale S 1) :
    UniformCauchySeqOn (advectivePicard hα0 hα1 S η u₀) atTop (Set.Icc 0 T) := by
  obtain ⟨M₀, hM₀_nn, h_unif_step⟩ :=
    advectivePicard_unif_diff_bound hα0 hα1 S η hT u₀
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have hlim : Tendsto (fun N : ℕ ↦ 4 * M₀ * (3 / 4 : ℝ) ^ N) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (3 / 4 : ℝ) < 1)).const_mul (4 * M₀)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨N₀ + 1, fun m hm n hn t ht ↦ ?_⟩
  wlog hnm : n ≤ m generalizing m n
  · rw [dist_comm]
    exact this n hn m hm (le_of_not_ge hnm)
  have hdist :
      dist (advectivePicard hα0 hα1 S η u₀ m t) (advectivePicard hα0 hα1 S η u₀ n t) ≤
        4 * M₀ * (3 / 4 : ℝ) ^ N₀ := by
    rw [dist_eq_norm]
    have htri :
        ‖advectivePicard hα0 hα1 S η u₀ m t - advectivePicard hα0 hα1 S η u₀ n t‖ ≤
          ∑ j ∈ Finset.Ico n m,
            ‖advectivePicard hα0 hα1 S η u₀ (j + 1) t -
              advectivePicard hα0 hα1 S η u₀ j t‖ := by
      simpa only [Nat.add_sub_of_le hnm] using
        norm_sub_le_sum_Ico (fun j ↦ advectivePicard hα0 hα1 S η u₀ j t) n (m - n)
    refine htri.trans ?_
    have hterm : ∀ j ∈ Finset.Ico n m,
        ‖advectivePicard hα0 hα1 S η u₀ (j + 1) t -
          advectivePicard hα0 hα1 S η u₀ j t‖ ≤ M₀ * (3 / 4 : ℝ) ^ (j - 1) := by
      intro j hj
      have hj1 : 1 ≤ j :=
        le_trans (le_trans (Nat.le_add_left 1 N₀) hn) (Finset.mem_Ico.mp hj).1
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj1
      simpa only [Nat.add_sub_cancel] using h_unif_step j' ht
    refine (Finset.sum_le_sum hterm).trans ?_
    have hgeom : (∑ j ∈ Finset.Ico n m, M₀ * (3 / 4 : ℝ) ^ (j - 1)) ≤
        4 * M₀ * (3 / 4 : ℝ) ^ (n - 1) := by
      rw [← Finset.mul_sum]
      have hsub_sum :
          (∑ j ∈ Finset.Ico n m, (3 / 4 : ℝ) ^ (j - 1)) =
            ∑ i ∈ Finset.range (m - n), (3 / 4 : ℝ) ^ (n - 1 + i) := by
        refine Finset.sum_nbij' (fun j ↦ j - n) (fun i ↦ n + i)
          (fun j hj ↦ Finset.mem_range.mpr (Nat.sub_lt_sub_right (Finset.mem_Ico.mp hj).1
            (Finset.mem_Ico.mp hj).2))
          (fun i hi ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right n i,
            by have := Finset.mem_range.mp hi; omega⟩)
          (fun j hj ↦ Nat.add_sub_of_le (Finset.mem_Ico.mp hj).1)
          (fun i _ ↦ Nat.add_sub_cancel_left n i)
          (fun j hj ↦ by
            have hnj : n ≤ j := (Finset.mem_Ico.mp hj).1
            have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 N₀) hn
            congr 1
            omega)
      rw [hsub_sum]
      have hfac :
          (∑ i ∈ Finset.range (m - n), (3 / 4 : ℝ) ^ (n - 1 + i)) =
            (3 / 4 : ℝ) ^ (n - 1) * ∑ i ∈ Finset.range (m - n), (3 / 4 : ℝ) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_add]
      rw [hfac]
      have hgeom_id : (∑ i ∈ Finset.range (m - n), (3 / 4 : ℝ) ^ i) ≤ 4 := by
        rw [geom_sum_eq (by norm_num)]
        have hp : 0 ≤ (3 / 4 : ℝ) ^ (m - n) := pow_nonneg (by norm_num) _
        have hdiv : ((3 / 4 : ℝ) ^ (m - n) - 1) / (3 / 4 - 1) =
            4 * (1 - (3 / 4 : ℝ) ^ (m - n)) := by ring
        rw [hdiv]
        linarith
      calc
        M₀ * ((3 / 4 : ℝ) ^ (n - 1) * ∑ i ∈ Finset.range (m - n), (3 / 4 : ℝ) ^ i)
            ≤ M₀ * ((3 / 4 : ℝ) ^ (n - 1) * 4) := by gcongr
        _ = 4 * M₀ * (3 / 4 : ℝ) ^ (n - 1) := by ring
    refine hgeom.trans ?_
    have hN0_le : N₀ ≤ n - 1 := Nat.le_sub_of_add_le hn
    have hpow_le : (3 / 4 : ℝ) ^ (n - 1) ≤ (3 / 4 : ℝ) ^ N₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hN0_le
    gcongr
  have hN0_lt : 4 * M₀ * (3 / 4 : ℝ) ^ N₀ < ε := by
    have h := hN₀ N₀ le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM₀_nn)
      (pow_nonneg (by norm_num) N₀))] at h
  exact hdist.trans_lt hN0_lt

private lemma uniformLimit_advectivePicard {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T)
    (u₀ : DScale S 1) :
    ∃ u : ℝ → DScale S 1, ContinuousOn u (Set.Icc 0 T) ∧
      TendstoUniformlyOn (advectivePicard hα0 hα1 S η u₀) u atTop (Set.Icc 0 T) := by
  have : CompleteSpace (DScale S 1) := completeSpace_dScale S zero_le_one
  have h_unif := uniformCauchySeqOn_advectivePicard hα0 hα1 S η hT u₀
  have h_ex : ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ y : DScale S 1,
      Tendsto (fun n ↦ advectivePicard hα0 hα1 S η u₀ n t) atTop (𝓝 y) :=
    fun t ht ↦ cauchySeq_tendsto_of_complete (h_unif.cauchySeq ht)
  let u : ℝ → DScale S 1 := fun t ↦
    if ht : t ∈ Set.Icc (0 : ℝ) T then (h_ex t ht).choose else 0
  have h_pt : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Tendsto (fun n ↦ advectivePicard hα0 hα1 S η u₀ n t) atTop (𝓝 (u t)) := fun t ht ↦ by
    dsimp only [u]
    split_ifs
    exact (h_ex t ht).choose_spec
  have h_tu : TendstoUniformlyOn (advectivePicard hα0 hα1 S η u₀) u atTop (Set.Icc 0 T) :=
    h_unif.tendstoUniformlyOn_of_tendsto h_pt
  have hu_cont : ContinuousOn u (Set.Icc 0 T) :=
    h_tu.continuousOn (Frequently.of_forall fun n ↦
      lemma3_2_advectivePicard_continuousOn hα0 hα1 S η T u₀ n)
  exact ⟨u, hu_cont, h_tu⟩

/-- **Theorem 3.3 (Finite-Horizon Global Existence)**: for any $0 < \alpha < 1$, $T > 0$,
$\eta \in \mathbb{R}^d$, and $u_0 \in D^1(\Omega)$, there exists an advective mild solution
$u \in C([0, T]; D^1(\Omega))$ obtained as the uniform limit of `advectivePicard`. -/
theorem theorem3_3_advective_global_existence_on {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T)
    (u₀ : DScale S 1) :
    ∃ u : ℝ → DScale S 1, IsAdvectiveMildSolution hα0 hα1 S η T u₀ u := by
  let w := advectivePicard hα0 hα1 S η u₀
  obtain ⟨u, hu_cont, h_tu⟩ := uniformLimit_advectivePicard hα0 hα1 S η hT u₀
  have h_pt : ∀ t ∈ Set.Icc (0 : ℝ) T, Tendsto (fun n ↦ w n t) atTop (𝓝 (u t)) :=
    fun t ht ↦ h_tu.tendsto_at ht
  obtain ⟨Bu, hBu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  rw [Metric.tendstoUniformlyOn_iff] at h_tu
  obtain ⟨N, hN⟩ := (h_tu 1 one_pos).exists_forall_of_atTop
  have hw_unif_bd : ∃ B : ℝ, ∀ (n : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) T → ‖w n t‖ ≤ B := by
    have hfin : ∀ k : ℕ, ∃ Bk : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖w k t‖ ≤ Bk := fun k ↦
      isCompact_Icc.exists_bound_of_continuousOn
        (lemma3_2_advectivePicard_continuousOn hα0 hα1 S η T u₀ k)
    let Bk : ℕ → ℝ := fun k ↦ (hfin k).choose
    let Bfin : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun k ↦ max (Bk k) 0)
    refine ⟨max (Bu + 1) Bfin, fun n t ht ↦ ?_⟩
    by_cases hn : N ≤ n
    · have hdist := hN n hn t ht
      rw [dist_eq_norm, norm_sub_rev] at hdist
      have hsplit : w n t = u t + (w n t - u t) := by abel
      calc
        ‖w n t‖ = ‖u t + (w n t - u t)‖ := by rw [← hsplit]
        _ ≤ ‖u t‖ + ‖w n t - u t‖ := norm_add_le _ _
        _ ≤ Bu + 1 := add_le_add (hBu t ht) hdist.le
        _ ≤ max (Bu + 1) Bfin := le_max_left _ _
    · have hk : n ∈ Finset.range (N + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_lt (Nat.lt_of_not_ge hn))
      have h1 : ‖w n t‖ ≤ Bk n := (hfin n).choose_spec t ht
      have h2 : Bk n ≤ max (Bk n) 0 := le_max_left _ _
      have h3 : max (Bk n) 0 ≤ Bfin := Finset.le_sup' (fun k ↦ max (Bk k) 0) hk
      exact (h1.trans (h2.trans h3)).trans (le_max_right _ _)
  obtain ⟨Bw, hBw⟩ := hw_unif_bd
  let gₙ : ℕ → ℝ → DNegScale S 1 := fun n τ ↦ advectiveLiftCLM S η (w n τ)
  let g : ℝ → DNegScale S 1 := fun τ ↦ advectiveLiftCLM S η (u τ)
  have hgₙ_meas : ∀ n : ℕ, AEStronglyMeasurable (gₙ n) (volume.restrict (Set.Icc 0 T)) :=
    fun n ↦
      ((advectiveLiftCLM S η).continuous.comp_continuousOn
        (lemma3_2_advectivePicard_continuousOn hα0 hα1 S η T u₀
          n)).aestronglyMeasurable_of_isCompact isCompact_Icc measurableSet_Icc
  have hgₙ_bdd : ∀ n : ℕ, ∀ τ ∈ Set.Icc (0 : ℝ) T, ‖gₙ n τ‖ ≤ ‖advectiveLiftCLM S η‖ * Bw :=
    fun n τ hτ ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (hBw n τ hτ) (norm_nonneg _))
  have hg_lim : ∀ τ ∈ Set.Icc (0 : ℝ) T, Tendsto (fun n ↦ gₙ n τ) atTop (𝓝 (g τ)) :=
    fun τ hτ ↦ ((advectiveLiftCLM S η).continuous.tendsto (u τ)).comp (h_pt τ hτ)
  refine ⟨u, (isAdvectiveMildSolution_def hα0 hα1 S η T u₀ u).mpr ⟨hu_cont, fun t ht ↦ ?_⟩⟩
  have h_duh_lim := tendsto_duhamelOpR_of_dominated hα0 hα1 S zero_le_one zero_le_one (by norm_num)
    hgₙ_meas hgₙ_bdd hg_lim ht
  have hw_eq : (fun n ↦ w (n + 1) t) = fun n ↦
      opS hα0 hα1 S zero_le_one t u₀ +
        duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num) (gₙ n) t := by
    funext n
    dsimp only [w, gₙ]
    rw [advectivePicard_succ]
    simp only [advectiveLiftCLM_apply]
  have h_rhs_lim :
      Tendsto (fun n ↦ w (n + 1) t) atTop
        (𝓝 (opS hα0 hα1 S zero_le_one t u₀ +
          duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num)
            (fun τ ↦ lpTwoToDNegScale S zero_le_one (advectiveSource S η (u τ))) t)) := by
    rw [hw_eq]
    simpa only [g, advectiveLiftCLM_apply] using tendsto_const_nhds.add h_duh_lim
  have h_lhs_lim : Tendsto (fun n ↦ w (n + 1) t) atTop (𝓝 (u t)) := by
    simpa only [Function.comp_def] using (h_pt t ht).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h_lhs_lim h_rhs_lim

end GlobalExistenceOn

/-! ### Section 5: Theorem 3.4 (Uniqueness & Continuous Dependence) and `[0, ∞)` Existence -/

section UniquenessAndGlobal

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Theorem 3.4 (Continuous Dependence and Stability)**: for any two advective mild solutions
$u, w \in C([0, T]; D^1(\Omega))$ with initial data $u_0, w_0 \in D^1(\Omega)$,
$$\|u(t) - w(t)\|_{D^1(\Omega)} \le C_1 E_\alpha\bigl(\mathscr{C}_1 C_2
\|\iota_{L^2 \hookrightarrow D^{-1}}\| \Gamma(\alpha) t^\alpha\bigr)
\|u_0 - w_0\|_{D^1(\Omega)}$$
for all $t \in [0, T]$. -/
theorem theorem3_4_advective_uniqueness_stability {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T)
    {u₀ w₀ : DScale S 1} {u w : ℝ → DScale S 1}
    (hu : IsAdvectiveMildSolution hα0 hα1 S η T u₀ u)
    (hw : IsAdvectiveMildSolution hα0 hα1 S η T w₀ w) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖u t - w t‖ ≤
        opSBound α S *
          Real.mittagLefflerOne α
            (advectiveLipConst η * opRBound α * ‖lpTwoToDNegScale S zero_le_one‖ *
              Real.Gamma α * t ^ α) *
          ‖u₀ - w₀‖ := by
  let diff : ℝ → ℝ := fun t ↦ ‖u t - w t‖
  have hdiff_cont : ContinuousOn diff (Set.Icc 0 T) := (hu.continuousOn.sub hw.continuousOn).norm
  have hdiff_meas : AEStronglyMeasurable diff (volume.restrict (Set.Ioc 0 T)) :=
    (hdiff_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hdiff_cont
  have hdiff_mem : MemLp diff ∞ (volume.restrict (Set.Ioc 0 T)) :=
    memLp_top_of_bound hdiff_meas M
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hM t (Ioc_subset_Icc_self ht))
  let n : ℝ := advectiveLipConst η * opRBound α * ‖lpTwoToDNegScale S zero_le_one‖
  have hn_pos : 0 < n :=
    mul_pos (mul_pos (advectiveLipConst_pos η) (opRBound_pos α))
      (opNorm_lpTwoToDNegScale_one_pos S)
  let g_u : ℝ → DNegScale S 1 := fun τ ↦ advectiveLiftCLM S η (u τ)
  let g_w : ℝ → DNegScale S 1 := fun τ ↦ advectiveLiftCLM S η (w τ)
  have hgu_cont : ContinuousOn g_u (Set.Icc 0 T) :=
    (advectiveLiftCLM S η).continuous.comp_continuousOn hu.continuousOn
  have hgw_cont : ContinuousOn g_w (Set.Icc 0 T) :=
    (advectiveLiftCLM S η).continuous.comp_continuousOn hw.continuousOn
  have hgu_meas : AEStronglyMeasurable g_u (volume.restrict (Set.Icc 0 T)) :=
    hgu_cont.aestronglyMeasurable_of_isCompact isCompact_Icc measurableSet_Icc
  have hgw_meas : AEStronglyMeasurable g_w (volume.restrict (Set.Icc 0 T)) :=
    hgw_cont.aestronglyMeasurable_of_isCompact isCompact_Icc measurableSet_Icc
  obtain ⟨Bu, hBu⟩ := isCompact_Icc.exists_bound_of_continuousOn hgu_cont
  obtain ⟨Bw, hBw⟩ := isCompact_Icc.exists_bound_of_continuousOn hgw_cont
  have hineq_base : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      diff t ≤ opSBound α S * ‖u₀ - w₀‖ +
        n * ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * diff τ := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) T := Ioc_subset_Icc_self ht
    have hgu_eq : g_u = fun τ ↦ lpTwoToDNegScale S zero_le_one (advectiveSource S η (u τ)) :=
      funext fun τ ↦ advectiveLiftCLM_apply S η (u τ)
    have hgw_eq : g_w = fun τ ↦ lpTwoToDNegScale S zero_le_one (advectiveSource S η (w τ)) :=
      funext fun τ ↦ advectiveLiftCLM_apply S η (w τ)
    have hdiff_eq : u t - w t =
        opS hα0 hα1 S zero_le_one t (u₀ - w₀) +
          (duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num) g_u t -
            duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num) g_w t) := by
      rw [hu.mild_eq ht_icc, hw.mild_eq ht_icc, map_sub, ← hgu_eq, ← hgw_eq]
      abel
    have hduh := norm_duhamelOpR_sub_le hα0 hα1 S zero_le_one zero_le_one (by norm_num)
      ht.1.le ht.2 hgu_meas hBu hgw_meas hBw
    have hker : IntervalIntegrable (fun τ : ℝ ↦ (t - τ) ^ (α - 1)) volume 0 t := by
      simpa only [sub_sub_cancel] using
        (intervalIntegral.intervalIntegrable_rpow' (a := t - 0) (b := t - t)
          (by linarith : -1 < α - 1)).comp_sub_left t
    have hint_l : IntervalIntegrable
        (fun τ : ℝ ↦ (t - τ) ^ (α - 1) * ‖g_u τ - g_w τ‖) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
      have hdom : IntegrableOn (fun τ : ℝ ↦ (Bu + Bw) * (t - τ) ^ (α - 1)) (Set.Ioc 0 t) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp hker).const_mul _
      have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ (t - τ) ^ (α - 1) * ‖g_u τ - g_w τ‖)
          (volume.restrict (Set.Ioc 0 t)) :=
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp hker).1).mul
          ((hgu_meas.sub hgw_meas).norm.mono_measure
            (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
              le_rfl))
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτ_icc : τ ∈ Set.Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
      have hnn : 0 ≤ (t - τ) ^ (α - 1) := Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (norm_nonneg _)), mul_comm (Bu + Bw)]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (hBu τ hτ_icc) (hBw τ hτ_icc))) hnn
    have hint_r : IntervalIntegrable
        (fun τ : ℝ ↦ (‖lpTwoToDNegScale S zero_le_one‖ * advectiveLipConst η) *
          ((t - τ) ^ (α - 1) * diff τ)) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
      have hdom : IntegrableOn
          (fun τ : ℝ ↦ (‖lpTwoToDNegScale S zero_le_one‖ * advectiveLipConst η * M) *
            (t - τ) ^ (α - 1)) (Set.Ioc 0 t) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp hker).const_mul _
      have hmeas : AEStronglyMeasurable
          (fun τ : ℝ ↦ (‖lpTwoToDNegScale S zero_le_one‖ * advectiveLipConst η) *
            ((t - τ) ^ (α - 1) * diff τ)) (volume.restrict (Set.Ioc 0 t)) :=
        ((((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp hker).1).mul
          (hdiff_meas.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2)
            le_rfl))).const_mul _
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hnn : 0 ≤ (t - τ) ^ (α - 1) := Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _
      have hlip_nn : 0 ≤ ‖lpTwoToDNegScale S zero_le_one‖ * advectiveLipConst η :=
        mul_nonneg (norm_nonneg _) (advectiveLipConst_pos η).le
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hlip_nn (mul_nonneg hnn (norm_nonneg _)))]
      have hdiff_le : diff τ ≤ M := le_trans (le_abs_self _)
        (by simpa only [Real.norm_eq_abs] using hM τ ⟨hτ.1.le, hτ.2.trans ht.2⟩)
      calc
        (‖lpTwoToDNegScale S zero_le_one‖ * advectiveLipConst η) * ((t - τ) ^ (α - 1) * diff τ)
            ≤ (‖lpTwoToDNegScale S zero_le_one‖ * advectiveLipConst η) *
                ((t - τ) ^ (α - 1) * M) := by gcongr
        _ = (‖lpTwoToDNegScale S zero_le_one‖ * advectiveLipConst η * M) *
              (t - τ) ^ (α - 1) := by ring
    have hint_mono :
        (∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * ‖g_u τ - g_w τ‖) ≤
          (‖lpTwoToDNegScale S zero_le_one‖ * advectiveLipConst η) *
            ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * diff τ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht.1.le hint_l hint_r fun τ hτ ↦ ?_
      have hnn : 0 ≤ (t - τ) ^ (α - 1) := Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _
      calc
        (t - τ) ^ (α - 1) * ‖g_u τ - g_w τ‖
            ≤ (t - τ) ^ (α - 1) *
                (‖lpTwoToDNegScale S zero_le_one‖ * advectiveLipConst η * diff τ) :=
              mul_le_mul_of_nonneg_left
                (norm_lpTwoToDNegScale_advectiveSource_sub_le S η (u τ) (w τ)) hnn
        _ = (‖lpTwoToDNegScale S zero_le_one‖ * advectiveLipConst η) *
              ((t - τ) ^ (α - 1) * diff τ) := by ring
    dsimp only [diff]
    rw [hdiff_eq]
    calc
      ‖opS hα0 hα1 S zero_le_one t (u₀ - w₀) +
          (duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num) g_u t -
            duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num) g_w t)‖
          ≤ ‖opS hα0 hα1 S zero_le_one t (u₀ - w₀)‖ +
              ‖duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num) g_u t -
                duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num) g_w t‖ :=
            norm_add_le _ _
      _ ≤ opSBound α S * ‖u₀ - w₀‖ +
            opRBound α * ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * ‖g_u τ - g_w τ‖ :=
            add_le_add (norm_opS_le hα0 hα1 S zero_le_one t (u₀ - w₀)) hduh
      _ ≤ opSBound α S * ‖u₀ - w₀‖ +
            opRBound α * ((‖lpTwoToDNegScale S zero_le_one‖ * advectiveLipConst η) *
              ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * diff τ) := by
            gcongr
            exact (opRBound_pos α).le
      _ = opSBound α S * ‖u₀ - w₀‖ + n * ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * diff τ := by
            dsimp only [n]; ring
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hu.at_zero hT.le, hw.at_zero hT.le, Real.zero_rpow hα0.ne', mul_zero,
      Real.mittagLefflerOne_zero, mul_one]
    simpa only [opS_zero, ContinuousLinearMap.id_apply] using
      norm_opS_le hα0 hα1 S zero_le_one 0 (u₀ - w₀)
  · have h_eps : ∀ ε > 0, diff t ≤
        opSBound α S * Real.mittagLefflerOne α (n * Real.Gamma α * t ^ α) *
          (‖u₀ - w₀‖ + ε) := by
      intro ε hε
      let m : ℝ := opSBound α S * (‖u₀ - w₀‖ + ε)
      have hm_pos : 0 < m := mul_pos (opSBound_pos α S) (by positivity)
      have hineq_eps : ∀ r ∈ Set.Ioc (0 : ℝ) T,
          diff r ≤ m + n * ∫ τ in (0 : ℝ)..r, (r - τ) ^ (α - 1) * diff τ := fun r hr ↦ by
        have h1 := hineq_base r hr
        have hle : opSBound α S * ‖u₀ - w₀‖ ≤ m := by
          dsimp only [m]
          nlinarith [opSBound_pos α S]
        linarith
      have hgron := fractional_gronwall_linfty hα0 hα1 hm_pos hn_pos hT hdiff_mem hineq_eps t
        ⟨ht_pos, ht.2⟩
      rw [← Real.mittagLefflerOne_def] at hgron
      refine hgron.trans_eq ?_
      dsimp only [m]
      ring
    let C : ℝ := opSBound α S * Real.mittagLefflerOne α (n * Real.Gamma α * t ^ α)
    have hlim : Tendsto (fun k : ℕ ↦ C * (‖u₀ - w₀‖ + 1 / ((k : ℝ) + 1))) atTop
        (𝓝 (C * ‖u₀ - w₀‖)) := by
      have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero] using (tendsto_const_nhds.mul (tendsto_const_nhds.add h0))
    have hle_seq : ∀ k : ℕ, diff t ≤ C * (‖u₀ - w₀‖ + 1 / ((k : ℝ) + 1)) :=
      fun k ↦ h_eps (1 / ((k : ℝ) + 1)) (by positivity)
    exact ge_of_tendsto hlim (Eventually.of_forall hle_seq)

/-- Uniform continuous dependence in $C([0, T]; D^1(\Omega))$ on initial data. -/
theorem advective_continuous_dependence_on {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T)
    {u₀ w₀ : DScale S 1} {u w : ℝ → DScale S 1}
    (hu : IsAdvectiveMildSolution hα0 hα1 S η T u₀ u)
    (hw : IsAdvectiveMildSolution hα0 hα1 S η T w₀ w) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖u t - w t‖ ≤
        opSBound α S *
          Real.mittagLefflerOne α
            (advectiveLipConst η * opRBound α * ‖lpTwoToDNegScale S zero_le_one‖ *
              Real.Gamma α * T ^ α) *
          ‖u₀ - w₀‖ := by
  intro t ht
  have hst := theorem3_4_advective_uniqueness_stability hα0 hα1 S η hT hu hw t ht
  refine hst.trans ?_
  have hn_nn : 0 ≤ advectiveLipConst η * opRBound α * ‖lpTwoToDNegScale S zero_le_one‖ *
      Real.Gamma α :=
    mul_nonneg (mul_nonneg (mul_nonneg (advectiveLipConst_pos η).le (opRBound_pos α).le)
      (norm_nonneg _)) (Real.Gamma_pos_of_pos hα0).le
  have hml_mono :
      Real.mittagLefflerOne α
          (advectiveLipConst η * opRBound α * ‖lpTwoToDNegScale S zero_le_one‖ *
            Real.Gamma α * t ^ α) ≤
        Real.mittagLefflerOne α
          (advectiveLipConst η * opRBound α * ‖lpTwoToDNegScale S zero_le_one‖ *
            Real.Gamma α * T ^ α) := by
    rw [Real.mittagLefflerOne_def, Real.mittagLefflerOne_def]
    exact MeasureTheory.mittagLeffler_mono_of_nonneg hα0 zero_lt_one
      (mul_nonneg hn_nn (Real.rpow_nonneg ht.1 α))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 hα0.le) hn_nn)
  gcongr
  exact (opSBound_pos α S).le

/-- **Global uniqueness on `[0, T]`**: any two advective mild solutions with identical initial
datum coincide identically on `[0, T]`. -/
theorem advective_uniqueness_on {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T)
    {u₀ w₀ : DScale S 1} {u w : ℝ → DScale S 1}
    (hu : IsAdvectiveMildSolution hα0 hα1 S η T u₀ u)
    (hw : IsAdvectiveMildSolution hα0 hα1 S η T w₀ w)
    (hinit : u₀ = w₀) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, u t = w t := by
  intro t ht
  have hbd := theorem3_4_advective_uniqueness_stability hα0 hα1 S η hT hu hw t ht
  rw [hinit, sub_self, norm_zero, mul_zero] at hbd
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hbd)

/-- **Theorem 3.3 (Global Existence on `[0, ∞)`)**: for any $0 < \alpha < 1$,
$\eta \in \mathbb{R}^d$, and $u_0 \in D^1(\Omega)$, there exists a global curve
$u \in C([0, \infty); D^1(\Omega))$ which is an advective mild solution on $[0, T]$ for every
$T > 0$. -/
theorem theorem3_3_advective_global_existence {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d)) (u₀ : DScale S 1) :
    ∃ u : ℝ → DScale S 1,
      ContinuousOn u (Set.Ici 0) ∧
      ∀ {T : ℝ}, 0 < T → IsAdvectiveMildSolution hα0 hα1 S η T u₀ u := by
  have hex : ∀ N : ℕ, ∃ v : ℝ → DScale S 1,
      IsAdvectiveMildSolution hα0 hα1 S η ((N : ℝ) + 1) u₀ v := fun N ↦
    theorem3_3_advective_global_existence_on hα0 hα1 S η (by positivity) u₀
  let uₙ : ℕ → ℝ → DScale S 1 := fun N ↦ (hex N).choose
  have huₙ : ∀ N : ℕ, IsAdvectiveMildSolution hα0 hα1 S η ((N : ℝ) + 1) u₀ (uₙ N) :=
    fun N ↦ (hex N).choose_spec
  let u : ℝ → DScale S 1 := fun t ↦ uₙ (Nat.floor (max t 0)) t
  have hagree : ∀ (M : ℕ) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) ((M : ℝ) + 1) →
      u t = uₙ M t := by
    intro M t ht
    let k : ℕ := Nat.floor (max t 0)
    have ht_max : max t 0 = t := max_eq_left ht.1
    have hk_le_t : (k : ℝ) ≤ t := by
      dsimp only [k]
      rw [ht_max]
      exact Nat.floor_le ht.1
    have ht_lt_k1 : t < (k : ℝ) + 1 := by
      dsimp only [k]
      rw [ht_max]
      exact Nat.lt_floor_add_one t
    have hmin_pos : 0 < min ((k : ℝ) + 1) ((M : ℝ) + 1) := by positivity
    have huk :
        IsAdvectiveMildSolution hα0 hα1 S η (min ((k : ℝ) + 1) ((M : ℝ) + 1)) u₀ (uₙ k) :=
      (huₙ k).mono (min_le_left _ _)
    have huM :
        IsAdvectiveMildSolution hα0 hα1 S η (min ((k : ℝ) + 1) ((M : ℝ) + 1)) u₀ (uₙ M) :=
      (huₙ M).mono (min_le_right _ _)
    have ht_min : t ∈ Set.Icc (0 : ℝ) (min ((k : ℝ) + 1) ((M : ℝ) + 1)) :=
      ⟨ht.1, le_min ht_lt_k1.le ht.2⟩
    exact advective_uniqueness_on hα0 hα1 S η hmin_pos huk huM rfl t ht_min
  have hmild : ∀ {T : ℝ}, 0 < T → IsAdvectiveMildSolution hα0 hα1 S η T u₀ u := by
    intro T hT
    let M : ℕ := Nat.floor T
    have hTM : T ≤ (M : ℝ) + 1 := (Nat.lt_floor_add_one T).le
    have heq_on : Set.EqOn u (uₙ M) (Set.Icc 0 T) := fun t ht ↦
      hagree M (Icc_subset_Icc_right hTM ht)
    have huM_T : IsAdvectiveMildSolution hα0 hα1 S η T u₀ (uₙ M) := (huₙ M).mono hTM
    refine ⟨huM_T.continuousOn.congr heq_on, fun t ht ↦ ?_⟩
    rw [heq_on ht, huM_T.mild_eq ht]
    congr 1
    rw [duhamelOpR_def, duhamelOpR_def]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hτ
    have hτT : τ ∈ Set.Icc (0 : ℝ) T := ⟨hτ.1, hτ.2.trans ht.2⟩
    rw [heq_on hτT]
  refine ⟨u, ?_, hmild⟩
  intro t (ht : 0 ≤ t)
  have hm := (hmild (show (0 : ℝ) < t + 1 by positivity)).continuousOn
  have hmem : Set.Icc (0 : ℝ) (t + 1) ∈ 𝓝[Set.Ici 0] t := by
    refine mem_nhdsWithin.mpr ⟨Set.Iio (t + 1), isOpen_Iio, by simp, ?_⟩
    intro x hx
    exact ⟨hx.2, hx.1.le⟩
  exact (hm t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hmem

end UniquenessAndGlobal

/-! ### Section 6: Non-Vacuity Domain Witness on the Open Unit Ball $B(0, 1)$ -/

section NonVacuityWitness

/-- **Non-vacuity domain witness**: on the open unit ball $\Omega = B(0, 1) \subset \mathbb{R}^d$
(`0 < d`) with a Dirichlet Laplacian spectrum `S : DirichletSpectrum (unitBallOpen d)`,
nonzero drift vector $\eta = e_0$, nonzero smooth bump initial datum `u₀ := bumpDScaleOne S`,
fractional order $\alpha = 1/2$, and any horizon $T > 0$, all hypotheses of Theorems 3.3 and 3.4
hold jointly, producing a unique nonzero global advective mild solution $u \in C([0, \infty);
D^1(B(0, 1)))$ satisfying the continuous-dependence estimate against the zero solution. -/
theorem unitBall_advective_witness {d : ℕ} (hd : 0 < d) :
    ∃ (S : DirichletSpectrum (unitBallOpen d))
      (η : EuclideanSpace ℝ (Fin d))
      (u₀ : DScale S 1)
      (u : ℝ → DScale S 1),
      η ≠ 0 ∧ u₀ ≠ 0 ∧
      ContinuousOn u (Set.Ici 0) ∧ u 0 = u₀ ∧
      (∀ {T : ℝ}, 0 < T →
        IsAdvectiveMildSolution (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) S η T u₀ u) ∧
      (∀ {T : ℝ}, 0 < T → ∀ {w : ℝ → DScale S 1},
        IsAdvectiveMildSolution (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) S η T u₀ w →
          ∀ t ∈ Set.Icc (0 : ℝ) T, w t = u t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖u t‖ ≤
          opSBound (1 / 2) S *
            Real.mittagLefflerOne (1 / 2)
              (advectiveLipConst η * opRBound (1 / 2) * ‖lpTwoToDNegScale S zero_le_one‖ *
                Real.Gamma (1 / 2) * t ^ (1 / 2 : ℝ)) *
            ‖u₀‖) := by
  obtain ⟨S⟩ := nonempty_dirichletSpectrum hd (isBounded_unitBallOpen d) (nonempty_unitBallOpen d)
  let η : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hη_ne : η ≠ 0 := by
    intro h0
    have h1 :=
      congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ (v : Fin d → ℝ)) h0) ⟨0, hd⟩
    simp [η] at h1
  let u₀ : DScale S 1 := bumpDScaleOne S
  have hu₀_ne : u₀ ≠ 0 := bumpDScaleOne_ne_zero S
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨u, hu_cont, hu_mild⟩ := theorem3_3_advective_global_existence hα0 hα1 S η u₀
  have hzero_mild : IsAdvectiveMildSolution hα0 hα1 S η 1 (0 : DScale S 1) (fun _ ↦ 0) := by
    refine ⟨continuousOn_const, fun t _ ↦ ?_⟩
    have hg0 : (fun τ : ℝ ↦ lpTwoToDNegScale S zero_le_one (advectiveSource S η 0)) =
        fun _ ↦ 0 := by
      ext τ; simp
    have hzero :
        (fun τ : ℝ ↦ opRNeg hα0 hα1 S zero_le_one zero_le_one (by norm_num) (t - τ) 0) =
          fun _ ↦ 0 := by
      ext τ; simp
    rw [map_zero, zero_add, hg0, duhamelOpR_def, hzero, intervalIntegral.integral_zero]
  refine ⟨S, η, u₀, u, hη_ne, hu₀_ne, hu_cont, (hu_mild zero_lt_one).at_zero zero_le_one,
    hu_mild, fun hT w hw t ht ↦ advective_uniqueness_on hα0 hα1 S η hT hw (hu_mild hT) rfl t ht,
    fun t ht ↦ ?_⟩
  simpa only [Pi.sub_apply, sub_zero] using
    theorem3_4_advective_uniqueness_stability hα0 hα1 S η zero_lt_one
      (hu_mild zero_lt_one) hzero_mild t ht

end NonVacuityWitness

end Papers.arxiv_2108_07681
