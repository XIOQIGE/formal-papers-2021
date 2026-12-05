module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Thomas Beale, Christina Jones, Jillian
   Reale, Svetlana Tlupova, "A Novel Regularization for Higher Accuracy in the Solution of 3D
   Stokes Flow", arXiv:2108.13330v2, https://arxiv.org/abs/2108.13330v2, DOI:
   https://doi.org/10.2140/involve.2022.15.515. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.StokesBoundaryIntegral.StressletGauss
public import Papers.arxiv_2108_13330.SmoothingKernels

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Planar Ray Taylor Expansions, Polar Bounds, and Moment Cancellation Integrals

This module provides homogeneous ray Taylor expansions on $\mathbb{R}^2$, planar polar integral
bounds on disks, annuli, and exterior regions, and the moment-cancellation identity
$\int_{\mathbb{R}^2} P_6(\xi)\,\delta^{-5} E(\|\xi\|/\delta)\,d\xi = 0$ used in the
on-surface $O(\delta^5)$ error analysis of Beale, Jones, Reale, and Tlupova (`arXiv:2108.13330`,
Section 3).

## Main declarations

- `Papers.«arxiv-2108.13330».rayTaylorTerm`: homogeneous degree-$m$ Taylor polynomial term along a
  planar ray.
- `Papers.«arxiv-2108.13330».exists_ray_taylor_rem_bound`: uniform $O(\|\xi\|^{n+1})$ Taylor
  remainder bound on $\overline{B(0, r_1)} \subset \mathbb{R}^2$.
- `Papers.«arxiv-2108.13330».integral_ball_norm_rpow_le_pow_five`,
  `Papers.«arxiv-2108.13330».integral_annulus_norm_rpow_le_pow_five`,
  `Papers.«arxiv-2108.13330».integral_compl_ball_norm_rpow_le_pow_five`: planar polar integral
  bounds on disks, annuli, and exterior regions.
- `Papers.«arxiv-2108.13330».integral_homogeneous_six_mul_kernel_eq_zero`: exact cancellation of
  radially homogeneous degree-$6$ integrands against $\delta^{-5}(s(\|\xi\|/\delta) - 1)/
  (\|\xi\|/\delta)^5$ when $\int_0^\infty r^2(s(r) - 1)\,dr = 0$.

## Source correspondence

- `Higher_regularization_revised.tex`, Section 3
  (`\label{sec:new_regularization}`, Eqs. (11)–(13)): planar Taylor expansion and second-moment
  vanishing of the $O(\delta^4)$ error term in local boundary coordinates.

-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.PDE
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2108_13330
/-! ### Section 3: Ray Taylor Expansion and Planar Polar Coordinate Integrals -/

/-- Degree-$m$ homogeneous Taylor term $(m!)^{-1} D^m F(0)[\xi, \dots, \xi]$ along a planar ray. -/
def rayTaylorTerm (F : EuclideanSpace ℝ (Fin 2) → ℝ) (m : ℕ)
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((Nat.factorial m) : ℝ)⁻¹ * iteratedFDeriv ℝ m F 0 (fun _ : Fin m ↦ ξ)

/-- Unfolding equation for `rayTaylorTerm`. -/
theorem rayTaylorTerm_def (F : EuclideanSpace ℝ (Fin 2) → ℝ) (m : ℕ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    rayTaylorTerm F m ξ = ((Nat.factorial m) : ℝ)⁻¹ * iteratedFDeriv ℝ m F 0 (fun _ : Fin m ↦ ξ) :=
  (rfl)

/-- Radial scaling $T_m(c\xi) = c^m T_m(\xi)$ of the homogeneous Taylor term. -/
theorem rayTaylorTerm_smul (F : EuclideanSpace ℝ (Fin 2) → ℝ) (m : ℕ)
    (c : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    rayTaylorTerm F m (c • ξ) = c ^ m * rayTaylorTerm F m ξ := by
  dsimp only [rayTaylorTerm]
  have hmap := (iteratedFDeriv ℝ m F 0).map_smul_univ (fun _ : Fin m ↦ c) (fun _ : Fin m ↦ ξ)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hmap
  rw [hmap]; ring

/-- Oddness $T_m(-\xi) = -T_m(\xi)$ of odd-degree homogeneous Taylor terms. -/
theorem rayTaylorTerm_neg_of_odd (F : EuclideanSpace ℝ (Fin 2) → ℝ) {m : ℕ} (hm : Odd m)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    rayTaylorTerm F m (-ξ) = -rayTaylorTerm F m ξ := by
  rw [← neg_one_smul ℝ ξ, rayTaylorTerm_smul, hm.neg_one_pow]; ring

/-- Continuity of the homogeneous Taylor term $\xi \mapsto T_m(\xi)$. -/
theorem continuous_rayTaylorTerm (F : EuclideanSpace ℝ (Fin 2) → ℝ) (m : ℕ) :
    Continuous (rayTaylorTerm F m) :=
  continuous_const.mul ((iteratedFDeriv ℝ m F 0).cont.comp (continuous_pi fun _ ↦ continuous_id))

/-- Operator-norm bound $|T_m(\xi)| \le (m!)^{-1} \|D^m F(0)\| \|\xi\|^m$. -/
theorem abs_rayTaylorTerm_le (F : EuclideanSpace ℝ (Fin 2) → ℝ) (m : ℕ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    |rayTaylorTerm F m ξ| ≤ ((Nat.factorial m) : ℝ)⁻¹ * ‖iteratedFDeriv ℝ m F 0‖ * ‖ξ‖ ^ m := by
  dsimp only [rayTaylorTerm]; rw [abs_mul, abs_of_nonneg (by positivity), mul_assoc]
  have hle := (iteratedFDeriv ℝ m F 0).le_opNorm (fun _ : Fin m ↦ ξ)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- $i$-th radial derivative of $s \mapsto F(s\xi)$ evaluated via `iteratedFDeriv`. -/
theorem iteratedDeriv_ray_eq {F : EuclideanSpace ℝ (Fin 2) → ℝ} {k : ℕ}
    (hF : ContDiff ℝ k F) (ξ : EuclideanSpace ℝ (Fin 2)) {i : ℕ} (hi : i ≤ k) (t : ℝ) :
    iteratedDeriv i (fun s : ℝ ↦ F (s • ξ)) t =
      iteratedFDeriv ℝ i F (t • ξ) (fun _ : Fin i ↦ ξ) := by
  change iteratedDeriv i (F ∘ (ContinuousLinearMap.toSpanSingleton ℝ ξ)) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv,
    ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.toSpanSingleton ℝ ξ) hF t
      (by exact_mod_cast hi)]
  simp

private lemma taylorWithinEval_ray_eq_sum {F : EuclideanSpace ℝ (Fin 2) → ℝ} {k : ℕ}
    (hF : ContDiff ℝ k F) (ξ : EuclideanSpace ℝ (Fin 2)) {n : ℕ} (hn : n ≤ k) :
    taylorWithinEval (fun s : ℝ ↦ F (s • ξ)) n univ 0 1 =
      ∑ m ∈ Finset.range (n + 1), rayTaylorTerm F m ξ := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [iteratedDerivWithin_univ,
    iteratedDeriv_ray_eq hF ξ ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hn) 0]
  simp [rayTaylorTerm]

/-- Uniform $O(\|\xi\|^{n+1})$ Taylor remainder bound on $\overline{B(0, r_1)} \subset
\mathbb{R}^2$. -/
theorem exists_ray_taylor_rem_bound {F : EuclideanSpace ℝ (Fin 2) → ℝ} {n : ℕ}
    (hF : ContDiff ℝ (n + 1) F) (r₁ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁,
      |F ξ - ∑ m ∈ Finset.range (n + 1), rayTaylorTerm F m ξ| ≤ C * ‖ξ‖ ^ (n + 1) := by
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁).exists_bound_of_continuousOn
      (hF.continuous_iteratedFDeriv le_rfl).continuousOn
  let M : ℝ := max B 0
  refine ⟨M / ((Nat.factorial (n + 1)) : ℝ), by positivity, fun ξ hξ ↦ ?_⟩
  have hrem := TauCeti.abs_sub_taylorWithinEval_le
    (f := fun s : ℝ ↦ F (s • ξ)) (n := n) (M := M * ‖ξ‖ ^ (n + 1)) (x₀ := 0) (x := 1)
    (fun t _ ↦ (hF.comp (ContinuousLinearMap.toSpanSingleton ℝ ξ).contDiff).contDiffAt)
    fun t ht ↦ by
      rw [uIoo_of_le zero_le_one] at ht
      rw [iteratedDeriv_ray_eq hF ξ le_rfl t, ← Real.norm_eq_abs]
      have ht_mem : t • ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans (mem_closedBall_zero_iff.mp hξ)
      have hle := (iteratedFDeriv ℝ (n + 1) F (t • ξ)).le_opNorm (fun _ : Fin (n + 1) ↦ ξ)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right ((hB _ ht_mem).trans (le_max_left _ _))
        (by positivity))
  rw [one_smul, taylorWithinEval_ray_eq_sum hF ξ (Nat.le_succ n), sub_zero, abs_one, one_pow,
    mul_one] at hrem
  exact hrem.trans_eq (by ring)

/-- Vanishing of the integral of an odd function over a centered planar ball $B(0, r_1)$. -/
theorem integral_ball_eq_zero_of_odd {f : EuclideanSpace ℝ (Fin 2) → ℝ} (r₁ : ℝ)
    (hodd : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r₁, f (-ξ) = -f ξ) :
    ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) r₁, f ξ = 0 := by
  let negIso : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearIsometryEquiv.neg ℝ
  have himg : negIso '' ball (0 : EuclideanSpace ℝ (Fin 2)) r₁ = ball 0 r₁ := by
    ext ξ; refine ⟨?_, fun hξ ↦ ⟨-ξ, by simpa [mem_ball_zero_iff] using hξ, neg_neg ξ⟩⟩
    rintro ⟨η, hη, rfl⟩; simpa [negIso, mem_ball_zero_iff] using hη
  have h1 : ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) r₁, f ξ =
      ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) r₁, f (-ξ) := by
    conv_lhs => rw [← himg]
    rw [negIso.measurePreserving.setIntegral_image_emb negIso.toHomeomorph.measurableEmbedding]; rfl
  have h2 : (∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) r₁, f (-ξ)) =
      -(∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) r₁, f ξ) := by
    rw [← integral_neg]; exact setIntegral_congr_fun isOpen_ball.measurableSet fun ξ hξ ↦ hodd ξ hξ
  linarith

private def polarUnitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private lemma norm_polarUnitVec (θ : ℝ) : ‖polarUnitVec θ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
  simp [polarUnitVec, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

private lemma continuous_polarUnitVec : Continuous polarUnitVec := by
  refine (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp ?_
  rw [continuous_pi_iff]; intro i; fin_cases i <;> fun_prop

private lemma integral_euclideanTwo_eq_polar (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2), f ξ =
      ∫ q in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, q.1 * f (q.1 • polarUnitVec q.2) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).trans
      (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  rw [← he.symm.integral_comp e.symm.measurableEmbedding f,
    ← integral_comp_polarCoord_symm, polarCoord_target]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q _ ↦ ?_
  rw [smul_eq_mul]; congr 2
  ext i; fin_cases i <;> simp [e, MeasurableEquiv.finTwoArrow, polarCoord_symm_apply, polarUnitVec]

private lemma integral_polar_set {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S)
    {I : Set ℝ} (hI : MeasurableSet I) (hI_sub : I ⊆ Ioi 0)
    (hmem : ∀ r > 0, ∀ θ : ℝ, r • polarUnitVec θ ∈ S ↔ r ∈ I)
    (p : ℝ) (hint : IntegrableOn (fun r : ℝ ↦ r ^ (p + 1)) I) :
    ∫ ξ in S, ‖ξ‖ ^ p = (2 * Real.pi) * ∫ r in I, r ^ (p + 1) := by
  rw [← integral_indicator hS, integral_euclideanTwo_eq_polar]
  have hcongr : EqOn
      (fun q : ℝ × ℝ ↦ q.1 * S.indicator (fun ξ ↦ ‖ξ‖ ^ p) (q.1 • polarUnitVec q.2))
      (fun q : ℝ × ℝ ↦ (I ×ˢ Ioo (-Real.pi) Real.pi).indicator (fun q : ℝ × ℝ ↦ q.1 ^ (p + 1)) q)
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := fun q hq ↦ by
    dsimp only
    have hr : 0 < q.1 := (Set.mem_prod.mp hq).1
    have hq2 : q.2 ∈ Ioo (-Real.pi) Real.pi := (Set.mem_prod.mp hq).2
    have hnorm : ‖q.1 • polarUnitVec q.2‖ = q.1 := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_polarUnitVec, mul_one]
    by_cases hqI : q.1 ∈ I
    · rw [indicator_of_mem ((hmem q.1 hr q.2).mpr hqI),
        indicator_of_mem (Set.mk_mem_prod hqI hq2), hnorm]
      calc q.1 * q.1 ^ p = q.1 ^ (1 : ℝ) * q.1 ^ p := by rw [Real.rpow_one]
        _ = q.1 ^ ((1 : ℝ) + p) := (Real.rpow_add hr 1 p).symm
        _ = q.1 ^ (p + 1) := by ring_nf
    · rw [indicator_of_notMem (mt (hmem q.1 hr q.2).mp hqI),
        indicator_of_notMem (fun h ↦ hqI (Set.mem_prod.mp h).1), mul_zero]
  have hint_prod : IntegrableOn (fun q : ℝ × ℝ ↦ q.1 ^ (p + 1))
      (I ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact hint.comp_fst (volume.restrict (Ioo (-Real.pi) Real.pi))
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
    setIntegral_indicator (hI.prod measurableSet_Ioo),
    inter_eq_right.mpr (Set.prod_mono hI_sub Subset.rfl),
    Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
  dsimp only
  simp_rw [integral_const, smul_eq_mul]; dsimp [Measure.real]
  rw [Measure.restrict_apply_univ, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), integral_const_mul]; ring

/-- Planar polar bound $\int_{\overline{B(0, \delta)}} \|\xi\|^3\,d\xi \le \pi\delta^5$. -/
theorem integral_closedBall_norm_pow_three_le {δ : ℝ} (hδ : 0 < δ) :
    ∫ ξ in closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ, ‖ξ‖ ^ 3 ≤ Real.pi * δ ^ 5 := by
  have h1 : ∫ ξ in closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ, ‖ξ‖ ^ (3 : ℝ) =
      (2 * Real.pi) * ∫ r in Ioc (0 : ℝ) δ, r ^ ((3 : ℝ) + 1) :=
    integral_polar_set isClosed_closedBall.measurableSet measurableSet_Ioc Ioc_subset_Ioi_self
      (fun r hr θ ↦ by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le, norm_polarUnitVec,
          mul_one, mem_Ioc]
        exact ⟨fun h ↦ ⟨hr, h⟩, fun h ↦ h.2⟩)
      3 (((by fun_prop : Continuous fun r : ℝ ↦ r ^ ((3 : ℝ) + 1)).continuousOn
          |>.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
  have h3 : ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ ^ (3 : ℝ) = ‖ξ‖ ^ (3 : ℕ) := fun ξ ↦ by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp_rw [← h3]
  rw [h1, ← intervalIntegral.integral_of_le hδ.le,
    show ((3 : ℝ) + 1) = ((4 : ℕ) : ℝ) by norm_num]
  simp_rw [Real.rpow_natCast]
  rw [integral_pow]
  simp only [zero_pow (by norm_num : 4 + 1 ≠ 0), sub_zero]
  nlinarith [Real.pi_pos, pow_pos hδ 5]

/-- Planar annulus bound $\int_{\overline{B(0, r_1)} \setminus \overline{B(0, \delta)}}
\|\xi\|^{-3}\,d\xi \le 2\pi\delta^{-1}$. -/
theorem integral_annulus_norm_rpow_neg_three_le {δ r₁ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r₁) :
    ∫ ξ in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ \ closedBall 0 δ, ‖ξ‖ ^ (-3 : ℝ) ≤
      2 * Real.pi * δ⁻¹ := by
  have h1 : ∫ ξ in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ \ closedBall 0 δ, ‖ξ‖ ^ (-3 : ℝ) =
      (2 * Real.pi) * ∫ r in Ioc δ r₁, r ^ ((-3 : ℝ) + 1) :=
    integral_polar_set (isClosed_closedBall.measurableSet.diff isClosed_closedBall.measurableSet)
      measurableSet_Ioc (fun _ ht ↦ lt_trans hδ (Set.mem_Ioc.mp ht).1)
      (fun r hr θ ↦ by
        rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg hr.le, norm_polarUnitVec, mul_one, not_le, mem_Ioc]
        exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩)
      (-3) ((ContinuousOn.rpow_const continuousOn_id fun r hr ↦
        Or.inl (lt_of_lt_of_le hδ (Set.mem_Icc.mp hr).1).ne').integrableOn_compact isCompact_Icc
        |>.mono_set Ioc_subset_Icc_self)
  rw [h1, ← intervalIntegral.integral_of_le hδr,
    integral_rpow (Or.inr ⟨by norm_num, fun h ↦ by rw [uIcc_of_le hδr] at h; linarith [h.1]⟩),
    show (-3 : ℝ) + 1 + 1 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
  have hr₁_nonneg : 0 ≤ r₁⁻¹ := inv_nonneg.mpr (hδ.trans_le hδr).le
  nlinarith [Real.pi_pos]

/-- Exterior planar polar bound $\int_{B(0, r_1)^c} \|\xi\|^{-9}\,d\xi \le \frac{2\pi}{7}
r_1^{-7}$. -/
theorem integral_compl_ball_norm_rpow_neg_nine_le {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ∫ ξ in (ball (0 : EuclideanSpace ℝ (Fin 2)) r₁)ᶜ, ‖ξ‖ ^ (-9 : ℝ) ≤
      (2 * Real.pi / 7) * r₁ ^ (-7 : ℝ) := by
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ ((-9 : ℝ) + 1)) (Ici r₁) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) hr₁
  have h1 : ∫ ξ in (ball (0 : EuclideanSpace ℝ (Fin 2)) r₁)ᶜ, ‖ξ‖ ^ (-9 : ℝ) =
      (2 * Real.pi) * ∫ r in Ici r₁, r ^ ((-9 : ℝ) + 1) :=
    integral_polar_set isOpen_ball.isClosed_compl.measurableSet measurableSet_Ici
      (fun _ ht ↦ hr₁.trans_le ht)
      (fun r hr θ ↦ by
        rw [mem_compl_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le,
          norm_polarUnitVec, mul_one, not_lt, mem_Ici])
      (-9) hint
  rw [h1, integral_Ici_eq_integral_Ioi,
    integral_Ioi_rpow_of_lt (by norm_num : (-9 : ℝ) + 1 < -1) hr₁,
    show (-9 : ℝ) + 1 + 1 = -7 by norm_num]
  exact le_of_eq (by ring)

/-- Global integrability on $\mathbb{R}^2$ of a degree-$6$ homogeneous polynomial against the
scaled error quotient. -/
theorem integrable_homogSix_mul_errorQuotient
    {s : ℝ → ℝ} (hs_cont : Continuous s)
    {C_E : ℝ} (hE5 : ∀ u > 0, |(s u - 1) / u ^ 5| ≤ C_E / u ^ 5)
    (hE15 : ∀ u > 0, |(s u - 1) / u ^ 5| ≤ C_E / u ^ 15)
    {P : EuclideanSpace ℝ (Fin 2) → ℝ} (hP_cont : Continuous P)
    {C_P : ℝ} (hP_bd : ∀ ξ, |P ξ| ≤ C_P * ‖ξ‖ ^ 6)
    {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      P ξ * (δ⁻¹ ^ 5 * ((s (‖ξ‖ / δ) - 1) / (‖ξ‖ / δ) ^ 5))) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun ξ ↦ P ξ * (δ⁻¹ ^ 5 * ((s (‖ξ‖ / δ) - 1) / (‖ξ‖ / δ) ^ 5))
  have hg_meas : AEStronglyMeasurable g volume := by
    rw [(Measure.restrict_eq_self_of_ae_mem (μ := volume) (s := {(0 : EuclideanSpace ℝ (Fin 2))}ᶜ)
      (by rw [ae_iff]; simp)).symm]
    refine ContinuousOn.aestronglyMeasurable (fun ξ hξ ↦ ?_) isOpen_compl_singleton.measurableSet
    have hden : (‖ξ‖ / δ) ^ 5 ≠ 0 :=
      pow_ne_zero 5 (div_ne_zero (norm_ne_zero_iff.mpr (mem_compl_singleton_iff.mp hξ)) hδ.ne')
    exact (hP_cont.continuousAt.mul (continuousAt_const.mul
      (((hs_cont.comp (continuous_norm.div_const δ)).sub continuous_const).continuousAt.div
        ((continuous_norm.div_const δ).pow 5).continuousAt hden))).continuousWithinAt
  have h_in : IntegrableOn g (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact lt_of_le_of_lt (measure_mono (closedBall_subset_ball one_lt_two))
            measure_ball_lt_top⟩
    refine Integrable.mono' (integrable_const (|C_P| * |C_E|)) hg_meas.restrict ?_
    rw [ae_restrict_iff' isClosed_closedBall.measurableSet]
    refine Eventually.of_forall fun ξ hξ ↦ ?_
    rcases eq_or_ne ξ 0 with rfl | hξ0
    · have hg0 : ‖g 0‖ = 0 := by simp [g]
      rw [hg0]; positivity
    · have hu : 0 < ‖ξ‖ / δ := div_pos (norm_pos_iff.mpr hξ0) hδ
      have hCP : 0 ≤ C_P := nonneg_of_mul_nonneg_left
        ((abs_nonneg (P ξ)).trans (hP_bd ξ)) (pow_pos (norm_pos_iff.mpr hξ0) 6)
      have hCE : 0 ≤ C_E := nonneg_of_mul_nonneg_left
        ((abs_nonneg _).trans (hE5 (‖ξ‖ / δ) hu)) (inv_pos.mpr (pow_pos hu 5))
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) 5), abs_of_nonneg hCP, abs_of_nonneg hCE]
      calc |P ξ| * (δ⁻¹ ^ 5 * |(s (‖ξ‖ / δ) - 1) / (‖ξ‖ / δ) ^ 5|)
          ≤ (C_P * ‖ξ‖ ^ 6) * (δ⁻¹ ^ 5 * (C_E / (‖ξ‖ / δ) ^ 5)) := by
            gcongr
            · exact hP_bd ξ
            · exact hE5 _ hu
        _ = C_P * C_E * ‖ξ‖ := by
            have hne1 := hδ.ne'; have hne2 := norm_ne_zero_iff.mpr hξ0; field_simp
        _ ≤ C_P * C_E := mul_le_of_le_one_right (mul_nonneg hCP hCE) (mem_closedBall_zero_iff.mp hξ)
  have h_out : IntegrableOn g (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
    have hdom : IntegrableOn
        (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (|C_P| * |C_E| * δ ^ 10) * ‖ξ‖ ^ (-9 : ℝ))
        (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ :=
      ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := EuclideanSpace ℝ (Fin 2))
        zero_lt_one).mpr (by norm_num)).const_mul _
    refine Integrable.mono' hdom hg_meas.restrict ?_
    rw [ae_restrict_iff' isClosed_closedBall.isOpen_compl.measurableSet]
    refine Eventually.of_forall fun ξ hξ ↦ ?_
    have hξ_gt : 1 < ‖ξ‖ := by rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hξ; exact hξ
    have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hξ_gt).ne'
    have hu : 0 < ‖ξ‖ / δ := div_pos (norm_pos_iff.mpr hξ0) hδ
    have hCP : 0 ≤ C_P := nonneg_of_mul_nonneg_left
      ((abs_nonneg (P ξ)).trans (hP_bd ξ)) (pow_pos (norm_pos_iff.mpr hξ0) 6)
    have hCE : 0 ≤ C_E := nonneg_of_mul_nonneg_left
      ((abs_nonneg _).trans (hE15 (‖ξ‖ / δ) hu)) (inv_pos.mpr (pow_pos hu 15))
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) 5), abs_of_nonneg hCP, abs_of_nonneg hCE]
    calc |P ξ| * (δ⁻¹ ^ 5 * |(s (‖ξ‖ / δ) - 1) / (‖ξ‖ / δ) ^ 5|)
        ≤ (C_P * ‖ξ‖ ^ 6) * (δ⁻¹ ^ 5 * (C_E / (‖ξ‖ / δ) ^ 15)) := by
          gcongr
          · exact hP_bd ξ
          · exact hE15 _ hu
      _ = (C_P * C_E * δ ^ 10) * ‖ξ‖ ^ (-9 : ℝ) := by
          have hne1 := hδ.ne'; have hne2 := norm_ne_zero_iff.mpr hξ0
          rw [Real.rpow_neg (norm_nonneg ξ), show (9 : ℝ) = (9 : ℕ) by norm_num, Real.rpow_natCast]
          field_simp
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)]
  exact h_in.union h_out

/-- Exact vanishing $\int_{\mathbb{R}^2} P_6(\xi)\,\delta^{-5} E(\|\xi\|/\delta)\,d\xi = 0$ when
$\int_0^\infty r^2(s(r)-1)\,dr = 0$. -/
theorem integral_homogSix_mul_errorQuotient_eq_zero
    {s : ℝ → ℝ} (hs_cont : Continuous s)
    {C_tail : ℝ} {N : ℕ} (htail : ∀ u ≥ 0, |s u - 1| ≤ C_tail * (1 + u ^ N) * Real.exp (-u ^ 2))
    {C_E : ℝ} (hE5 : ∀ u > 0, |(s u - 1) / u ^ 5| ≤ C_E / u ^ 5)
    (hE15 : ∀ u > 0, |(s u - 1) / u ^ 5| ≤ C_E / u ^ 15)
    (hmom : ∫ r in Ioi (0 : ℝ), r ^ 2 * (s r - 1) = 0)
    {P : EuclideanSpace ℝ (Fin 2) → ℝ} (hP_cont : Continuous P)
    (hP_smul : ∀ (r : ℝ) (w : EuclideanSpace ℝ (Fin 2)), P (r • w) = r ^ 6 * P w)
    {C_P : ℝ} (hP_bd : ∀ ξ, |P ξ| ≤ C_P * ‖ξ‖ ^ 6)
    {δ : ℝ} (hδ : 0 < δ) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2), P ξ * (δ⁻¹ ^ 5 * ((s (‖ξ‖ / δ) - 1) / (‖ξ‖ / δ) ^ 5)) = 0 := by
  have hint := integrable_homogSix_mul_errorQuotient hs_cont hE5 hE15 hP_cont hP_bd hδ
  rw [integral_euclideanTwo_eq_polar]
  have hcongr : EqOn
      (fun q : ℝ × ℝ ↦ q.1 * (P (q.1 • polarUnitVec q.2) *
        (δ⁻¹ ^ 5 * ((s (‖q.1 • polarUnitVec q.2‖ / δ) - 1) /
          (‖q.1 • polarUnitVec q.2‖ / δ) ^ 5))))
      (fun q : ℝ × ℝ ↦ (q.1 ^ 2 * (s (q.1 / δ) - 1)) * P (polarUnitVec q.2))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := fun q hq ↦ by
    dsimp only
    have hr : 0 < q.1 := (Set.mem_prod.mp hq).1
    have hnorm : ‖q.1 • polarUnitVec q.2‖ = q.1 := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_polarUnitVec, mul_one]
    rw [hP_smul, hnorm]; have hne1 := hδ.ne'; have hne2 := hr.ne'; field_simp
  have hint_rad : IntegrableOn (fun r : ℝ ↦ r ^ 2 * (s (r / δ) - 1)) (Ioi (0 : ℝ)) := by
    let b : ℝ := δ⁻¹ ^ 2
    have hb : 0 < b := by positivity
    have hdom : IntegrableOn
        (fun r : ℝ ↦ |C_tail| * (r ^ 2 * Real.exp (-b * r ^ 2) +
          δ⁻¹ ^ N * (r ^ (2 + N) * Real.exp (-b * r ^ 2))))
        (Ioi (0 : ℝ)) := by
      have hi2 : IntegrableOn (fun r : ℝ ↦ r ^ 2 * Real.exp (-b * r ^ 2)) (Ioi 0) :=
        (integrableOn_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)).congr_fun
          (fun _ _ ↦ by simp) measurableSet_Ioi
      have h2N : -1 < (2 : ℝ) + (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
      have hiN : IntegrableOn (fun r : ℝ ↦ r ^ (2 + N) * Real.exp (-b * r ^ 2)) (Ioi 0) :=
        (integrableOn_rpow_mul_exp_neg_mul_sq hb (s := (2 : ℝ) + (N : ℝ)) h2N).congr_fun
          (fun r _ ↦ by
            rw [← Real.rpow_natCast r (2 + N), Nat.cast_add, Nat.cast_ofNat]) measurableSet_Ioi
      exact (hi2.add (hiN.const_mul _)).const_mul _
    refine hdom.mono'
      ((by fun_prop : Continuous fun r : ℝ ↦ r ^ 2 * (s (r / δ) - 1)).continuousOn
        |>.aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hCt : 0 ≤ C_tail := by
      have h0 := htail 0 le_rfl
      simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        neg_zero, Real.exp_zero, mul_one] at h0
      exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h0) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r), abs_of_nonneg hCt]
    refine (mul_le_mul_of_nonneg_left (htail (r / δ) (div_nonneg hr.out.le hδ.le))
      (sq_nonneg r)).trans_eq ?_
    rw [show Real.exp (-(r / δ) ^ 2) = Real.exp (-b * r ^ 2) by dsimp only [b]; congr 1; ring,
      show (r / δ) ^ N = δ⁻¹ ^ N * r ^ N by rw [div_pow, inv_pow]; ring, pow_add]; ring
  have hint_prod : IntegrableOn
      (fun q : ℝ × ℝ ↦ (q.1 ^ 2 * (s (q.1 / δ) - 1)) * P (polarUnitVec q.2))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable
        (fun q : ℝ × ℝ ↦ (q.1 ^ 2 * (s (q.1 / δ) - 1)) * P (polarUnitVec q.2))
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) :=
      ((by fun_prop : Continuous fun r : ℝ ↦ r ^ 2 * (s (r / δ) - 1)).aestronglyMeasurable
        |>.comp_fst).mul
        ((hP_cont.comp continuous_polarUnitVec).aestronglyMeasurable.comp_snd)
    rw [IntegrableOn, ← Measure.prod_restrict]
    refine Integrable.mono' ((hint_rad.norm.const_mul (|C_P|)).mul_prod
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ)))) hmeas ?_
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)]
    refine Eventually.of_forall fun q _ ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_one, mul_comm |C_P|]
    have hb := hP_bd (polarUnitVec q.2)
    rw [norm_polarUnitVec, one_pow, mul_one] at hb
    exact mul_le_mul_of_nonneg_left (hb.trans (le_abs_self C_P)) (abs_nonneg _)
  have hrad_zero : ∫ r in Ioi (0 : ℝ), r ^ 2 * (s (r / δ) - 1) = 0 := by
    have h1 := integral_comp_mul_right_Ioi (fun r : ℝ ↦ r ^ 2 * (s (r / δ) - 1)) 0 hδ
    rw [zero_mul] at h1
    have hfun : (fun x : ℝ ↦ (x * δ) ^ 2 * (s (x * δ / δ) - 1)) =
        fun x : ℝ ↦ δ ^ 2 * (x ^ 2 * (s x - 1)) := by
      funext x; rw [mul_div_cancel_right₀ x hδ.ne']; ring
    rw [hfun, integral_const_mul, hmom, mul_zero, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (inv_ne_zero hδ.ne')
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
    Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
  dsimp only
  simp_rw [integral_const_mul]
  rw [integral_mul_const, hrad_zero, zero_mul]

/-! ### Section 4: Error Quotient Decay and Second-Order Mean Value Bounds -/

private lemma pow_mul_exp_neg_sq_le_factorial_bound {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    u ^ k * Real.exp (-u ^ 2) ≤ 1 + ((Nat.factorial k) : ℝ) := by
  have h1 : u ^ k ≤ 1 + u ^ (2 * k) := by
    rcases eq_or_ne k 0 with rfl | _
    · simp
    · rcases le_total u 1 with hu1 | hu1
      · linarith [pow_le_one₀ (n := k) hu hu1, pow_nonneg hu (2 * k)]
      · linarith [pow_le_pow_right₀ hu1 (by omega : k ≤ 2 * k)]
  have h2 : u ^ (2 * k) * Real.exp (-u ^ 2) ≤ ((Nat.factorial k) : ℝ) := by
    have hexp := Real.pow_div_factorial_le_exp (u ^ 2) (sq_nonneg u) k
    have hfac : (0 : ℝ) < ((Nat.factorial k) : ℝ) := Nat.cast_pos.mpr k.factorial_pos
    rw [div_le_iff₀ hfac, ← pow_mul] at hexp
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-u ^ 2)).le
    rwa [mul_comm (Real.exp (u ^ 2)), mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one] at hmul
  have hexp_le : Real.exp (-u ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  linarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u ^ 2)).le]

/-- Factorial decay bound $(1 + u^N) e^{-u^2} \le (2 + m! + (m+N)!) u^{-m}$ for $u > 0$. -/
theorem gaussian_weighted_le_inv_pow {u : ℝ} (hu : 0 < u) (N m : ℕ) :
    (1 + u ^ N) * Real.exp (-u ^ 2) ≤
      (2 + ((Nat.factorial m) : ℝ) + ((Nat.factorial (m + N)) : ℝ)) / u ^ m := by
  rw [le_div_iff₀ (pow_pos hu m)]
  have h1 := pow_mul_exp_neg_sq_le_factorial_bound hu.le m
  have h2 := pow_mul_exp_neg_sq_le_factorial_bound hu.le (m + N)
  calc (1 + u ^ N) * Real.exp (-u ^ 2) * u ^ m
      = u ^ m * Real.exp (-u ^ 2) + u ^ (m + N) * Real.exp (-u ^ 2) := by rw [pow_add]; ring
    _ ≤ (1 + ((Nat.factorial m) : ℝ)) + (1 + ((Nat.factorial (m + N)) : ℝ)) := add_le_add h1 h2
    _ = 2 + ((Nat.factorial m) : ℝ) + ((Nat.factorial (m + N)) : ℝ) := by ring

/-- Inverse-power decay bounds up to $u^{-15}$ for $(s(u)-1)/u^5$ and its first two derivatives
from Gaussian bounds. -/
theorem error_quotient_high_power_bounds_of_gaussian {s : ℝ → ℝ} {N : ℕ}
    (hg : ∃ C > 0, ∀ u > 0,
      |(s u - 1) / u ^ 5| ≤ C * (1 + u ^ N) / u ^ 5 * Real.exp (-u ^ 2) ∧
        |deriv (fun t ↦ (s t - 1) / t ^ 5) u| ≤ C * (1 + u ^ N) / u ^ 6 * Real.exp (-u ^ 2) ∧
        |deriv (deriv (fun t ↦ (s t - 1) / t ^ 5)) u| ≤
          C * (1 + u ^ (N + 2)) / u ^ 7 * Real.exp (-u ^ 2)) :
    ∃ C > 0, ∀ u > 0,
      |(s u - 1) / u ^ 5| ≤ C / u ^ 5 ∧
        |(s u - 1) / u ^ 5| ≤ C / u ^ 11 ∧
        |(s u - 1) / u ^ 5| ≤ C / u ^ 15 ∧
        |deriv (fun t ↦ (s t - 1) / t ^ 5) u| ≤ C / u ^ 6 ∧
        |deriv (fun t ↦ (s t - 1) / t ^ 5) u| ≤ C / u ^ 12 ∧
        |deriv (deriv (fun t ↦ (s t - 1) / t ^ 5)) u| ≤ C / u ^ 7 ∧
        |deriv (deriv (fun t ↦ (s t - 1) / t ^ 5)) u| ≤ C / u ^ 14 := by
  obtain ⟨Cg, hCg, hgauss⟩ := hg
  let K : ℝ := 2 + ((Nat.factorial (10 + (N + 2))) : ℝ)
  have hfac_le : ∀ {a b : ℕ}, a ≤ b → ((Nat.factorial a) : ℝ) ≤ ((Nat.factorial b) : ℝ) :=
    fun h ↦ Nat.cast_le.mpr (Nat.factorial_le h)
  have hM : ∀ m ≤ 10, ∀ d ≤ N + 2, ∀ u > 0,
      (1 + u ^ d) * Real.exp (-u ^ 2) ≤ (2 * K) / u ^ m := fun m hm d hd u hu ↦ by
    refine (gaussian_weighted_le_inv_pow hu d m).trans ?_
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hu.le m)
    have h1 := hfac_le (show m ≤ 10 + (N + 2) by omega)
    have h2 := hfac_le (show m + d ≤ 10 + (N + 2) by omega)
    dsimp only [K]; linarith
  refine ⟨Cg * (2 * K), by positivity, fun u hu ↦ ?_⟩
  obtain ⟨hg0, hg1, hg2⟩ := hgauss u hu
  have hstep : ∀ {val : ℝ} (p m d : ℕ),
      val ≤ Cg * (1 + u ^ d) / u ^ p * Real.exp (-u ^ 2) →
      m ≤ 10 → d ≤ N + 2 →
      val ≤ (Cg * (2 * K)) / u ^ (p + m) := fun {val} p m d hval hm hd ↦ by
    refine hval.trans ?_
    rw [show Cg * (1 + u ^ d) / u ^ p * Real.exp (-u ^ 2) =
        (Cg * ((1 + u ^ d) * Real.exp (-u ^ 2))) / u ^ p by ring]
    calc (Cg * ((1 + u ^ d) * Real.exp (-u ^ 2))) / u ^ p
        ≤ (Cg * ((2 * K) / u ^ m)) / u ^ p :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hM m hm d hd u hu) hCg.le)
            (pow_nonneg hu.le p)
      _ = (Cg * (2 * K)) / u ^ (p + m) := by rw [pow_add]; ring
  exact ⟨hstep 5 0 N hg0 (by omega) (by omega), hstep 5 6 N hg0 (by omega) (by omega),
    hstep 5 10 N hg0 (by omega) (by omega), hstep 6 0 N hg1 (by omega) (by omega),
    hstep 6 6 N hg1 (by omega) (by omega), hstep 7 0 (N + 2) hg2 (by omega) (by omega),
    hstep 7 7 (N + 2) hg2 (by omega) (by omega)⟩

/-- Second-order Taylor remainder bound $|E(u_2) - E(u_1) - E'(u_1)(u_2 - u_1)| \le \frac{1}{2} M
(u_2 - u_1)^2$ on $(0, \infty)$. -/
theorem abs_errorQuotient_sub_taylor_le
    {E : ℝ → ℝ} (hE_cd : ContDiffOn ℝ 2 E (Ioi 0))
    {M : ℝ} {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₁₂ : u₁ ≤ u₂)
    (hE2 : ∀ u ∈ Icc u₁ u₂, |deriv (deriv E) u| ≤ M) :
    |E u₂ - E u₁ - deriv E u₁ * (u₂ - u₁)| ≤ (1 / 2) * M * (u₂ - u₁) ^ 2 := by
  have huIcc_sub : uIcc u₁ u₂ ⊆ Ioi 0 := by
    rw [uIcc_of_le hu₁₂]; exact fun t ht ↦ lt_of_lt_of_le hu₁ ht.1
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := E) (n := 1) (M := M) (x₀ := u₁) (x := u₂)
    (fun t ht ↦ hE_cd.contDiffAt (isOpen_Ioi.mem_nhds (huIcc_sub ht)))
    fun t ht ↦ by
      rw [uIoo_of_le hu₁₂] at ht
      have hid : iteratedDeriv 2 E t = deriv (deriv E) t := by simp [iteratedDeriv_succ]
      rw [hid]; exact hE2 t (Ioo_subset_Icc_self ht)
  have htay : taylorWithinEval E 1 univ u₁ u₂ = E u₁ + deriv E u₁ * (u₂ - u₁) := by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDerivWithin_univ, Nat.factorial_zero, Nat.cast_one, inv_one,
      iteratedDeriv_zero, one_mul, pow_zero, smul_eq_mul, Nat.factorial_one,
      iteratedDeriv_one, pow_one]
    ring
  rw [htay, abs_of_nonneg (sub_nonneg.mpr hu₁₂)] at hrem
  have hsub : E u₂ - (E u₁ + deriv E u₁ * (u₂ - u₁)) = E u₂ - E u₁ - deriv E u₁ * (u₂ - u₁) := by
    ring
  rw [hsub] at hrem
  refine hrem.trans_eq ?_
  norm_num [Nat.factorial_succ]; ring

end Papers.arxiv_2108_13330
end
