module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guo-Dong Hong, Chun-Yen Shen, "The Group
   Action Method and Radial Projection", arXiv:2111.12327, https://arxiv.org/abs/2111.12327.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12327.LiuRadialIdentity

import PaperLib.MeasureTheory.RadialProjection.Basic

/-!
# Radial Projections of Salem Sets (Theorem 1.4)

Formalization of the main radial-projection theorem for Salem sets (Theorem 1.4) from Guo-Dong Hong
and Chun-Yen Shen, *The Group Action Method and Radial Projection* (`arXiv:2111.12327`, Section 1,
lines 225–228, and Section 2, lines 243–363):

1. **Main radial-projection theorem (`theorem_1_4`)**: for disjoint compact Salem sets
   `E₁, E₂ ⊆ ℝ^d` with `dimH E₁ > d / 2` and `dimH E₂ > d / 2`, the `(d - 1)`-dimensional
   Hausdorff measure of the spanned unit-vector set `unitVectorSet (E₁ ∪ E₂)` is strictly
   positive.
2. **Intended-domain witness (`theorem_1_4_nonvacuous`)**: two disjoint closed unit disks in
   `ℝ²` satisfy all hypotheses and the positive Hausdorff-measure conclusion of `theorem_1_4`
   (using `le_dimH_closedBall` and `isSalemSet_closedBall` from `Basic`).

## Main declarations

- `Papers.arxiv_2111_12327.theorem_1_4`: positivity of `μH[(d : ℝ) - 1]` for
  `unitVectorSet (E₁ ∪ E₂)` when `E₁, E₂` are disjoint compact Salem sets of dimension `> d / 2`.
- `Papers.arxiv_2111_12327.theorem_1_4_nonvacuous`: concrete `ℝ²` closed-disk non-vacuity
  witness for `theorem_1_4`.

## Source correspondence

- `main.tex` (Section 1, Theorem 1.4, lines 225–228, and
  Section 2.2, lines 333–363): `theorem_1_4`, `theorem_1_4_nonvacuous`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Real FourierTransform RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2111_12327

section PrivateHelpers

private lemma mollifiedMeasureDensity_supp_dist {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hμ_supp : μ Eᶜ = 0) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hψ_ball : ∀ u, 1 < ‖u‖ → ψ u = 0) {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin d)} (hx : mollifiedMeasureDensity μ ψ ε x ≠ 0) :
    ∃ x₀ ∈ E, ‖x - x₀‖ ≤ ε := by
  rw [mollifiedMeasureDensity_def] at hx
  have hint_ne : ∫ y : EuclideanSpace ℝ (Fin d), ψ (ε⁻¹ • (x - y)) ∂μ ≠ 0 :=
    right_ne_zero_of_mul hx
  by_contra! hno
  have hae : ∀ᵐ y : EuclideanSpace ℝ (Fin d) ∂μ, ψ (ε⁻¹ • (x - y)) = 0 := by
    filter_upwards [ae_iff.mpr hμ_supp] with y hy
    apply hψ_ball
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    calc (1 : ℝ) = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
      _ < ε⁻¹ * ‖x - y‖ := mul_lt_mul_of_pos_left (hno y hy) (inv_pos.mpr hε)
  exact hint_ne (integral_eq_zero_of_ae hae)

end PrivateHelpers

section MainTheorems

/-- If `E₁, E₂ ⊆ ℝ^d` are disjoint compact Salem sets whose Hausdorff dimensions strictly exceed
`d / 2`, then the `(d - 1)`-dimensional Hausdorff measure of the spanned unit-vector set
`unitVectorSet (E₁ ∪ E₂)` is strictly positive. -/
theorem theorem_1_4 {d : ℕ} {E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hE₁ : IsCompact E₁) (hE₂ : IsCompact E₂) (hdisj : Disjoint E₁ E₂)
    (hS₁ : IsSalemSet E₁) (hS₂ : IsSalemSet E₂)
    (hdim₁ : ENNReal.ofReal ((d : ℝ) / 2) < dimH E₁)
    (hdim₂ : ENNReal.ofReal ((d : ℝ) / 2) < dimH E₂) :
    0 < μH[(d : ℝ) - 1]
      ((↑) '' unitVectorSet (E₁ ∪ E₂) : Set (EuclideanSpace ℝ (Fin d))) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hE₁_ne : E₁.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hdim₁
  have hE₂_ne : E₂.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hdim₂
  rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
  · have hd_eq : d = 0 := Nat.lt_one_iff.mp hd0
    subst hd_eq
    have hle : dimH E₁ ≤ 0 := by simpa using dimH_euclidean_le E₁
    exact absurd hdim₁ (not_lt_of_ge (hle.trans zero_le))
  · obtain ⟨x₁, hx₁⟩ := hE₁_ne
    obtain ⟨x₂, hx₂⟩ := hE₂_ne
    have hne : x₁ ≠ x₂ := hdisj.ne_of_mem hx₁ hx₂
    have hmem : EuclideanSpace.radialProj x₁ x₂ ∈
        ((↑) '' unitVectorSet (E₁ ∪ E₂) : Set (EuclideanSpace ℝ (Fin 1))) :=
      ⟨⟨EuclideanSpace.radialProj x₁ x₂, EuclideanSpace.radialProj_mem_sphere_of_ne hne.symm⟩,
        radialProj_mem_unitVectorSet (subset_union_left hx₁) (subset_union_right hx₂) hne, rfl⟩
    have hsub : ({EuclideanSpace.radialProj x₁ x₂} : Set (EuclideanSpace ℝ (Fin 1))) ⊆
        ((↑) '' unitVectorSet (E₁ ∪ E₂) : Set (EuclideanSpace ℝ (Fin 1))) :=
      singleton_subset_iff.mpr hmem
    rw [show ((1 : ℕ) : ℝ) - 1 = 0 by norm_num]
    calc (0 : ℝ≥0∞) < 1 := zero_lt_one
      _ = μH[0] ({EuclideanSpace.radialProj x₁ x₂} : Set (EuclideanSpace ℝ (Fin 1))) :=
          (Measure.hausdorffMeasure_zero_singleton _).symm
      _ ≤ μH[0] ((↑) '' unitVectorSet (E₁ ∪ E₂) : Set (EuclideanSpace ℝ (Fin 1))) :=
          measure_mono hsub
  · have hd : 2 ≤ d := hd2
    have hd1 : 1 ≤ d := by omega
    obtain ⟨p₀, hp₀, hp₀_min⟩ :=
      (hE₁.prod hE₂).exists_isMinOn (hE₁_ne.prod hE₂_ne) continuous_dist.continuousOn
    let δ : ℝ := dist p₀.1 p₀.2
    have hδ : 0 < δ := dist_pos.mpr (hdisj.ne_of_mem hp₀.1 hp₀.2)
    have hsep : ∀ x ∈ E₁, ∀ y ∈ E₂, δ ≤ dist x y :=
      fun x hx y hy ↦ isMinOn_iff.mp hp₀_min (x, y) ⟨hx, hy⟩
    obtain ⟨R', hR'⟩ := (hE₁.union hE₂).isBounded.subset_closedBall (0 : E)
    let R : ℝ := max R' 1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R' 1)
    have hE₁_ball : E₁ ⊆ closedBall (0 : E) R :=
      subset_union_left.trans (hR'.trans (closedBall_subset_closedBall (le_max_left R' 1)))
    have hE₂_ball : E₂ ⊆ closedBall (0 : E) R :=
      subset_union_right.trans (hR'.trans (closedBall_subset_closedBall (le_max_left R' 1)))
    obtain ⟨s, hs_nonneg, hs_low_enn, hs_lt_min⟩ :=
      ENNReal.lt_iff_exists_real_btwn.mp (lt_min hdim₁ hdim₂)
    have hs_low : (d : ℝ) / 2 < s :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hs_low_enn
    have hs₁ : ENNReal.ofReal s < dimH E₁ := lt_of_lt_of_le hs_lt_min (min_le_left _ _)
    have hs₂ : ENNReal.ofReal s < dimH E₂ := lt_of_lt_of_le hs_lt_min (min_le_right _ _)
    have hs_high : s < (d : ℝ) := by
      have hlt : ENNReal.ofReal s < ENNReal.ofReal (d : ℝ) := by
        rw [ENNReal.ofReal_natCast]
        exact hs₁.trans_le (dimH_euclidean_le E₁)
      exact (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr hd1)).mp hlt
    obtain ⟨μ₁, C₁, hμ₁_fin, hμ₁_ne, hμ₁_supp, _, hμ₁_dec⟩ := hS₁ s hs_nonneg hs₁
    obtain ⟨μ₂, C₂, hμ₂_fin, hμ₂_ne, hμ₂_supp, _, hμ₂_dec⟩ := hS₂ s hs_nonneg hs₂
    have hμ₁_ball : μ₁ (closedBall (0 : E) R)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hE₁_ball) hμ₁_supp
    have hμ₂_ball : μ₂ (closedBall (0 : E) R)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hE₂_ball) hμ₂_supp
    let C₀ : ℝ := max C₁ C₂
    have hμ₁_four : ∀ ξ : E, ξ ≠ 0 →
        ‖MeasureTheory.fourierMeasure μ₁ ξ‖ ≤ C₀ * ‖ξ‖ ^ (-s / 2) :=
      fun ξ hξ ↦
        (hμ₁_dec ξ hξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (norm_nonneg ξ) _))
    have hμ₂_four : ∀ ξ : E, ξ ≠ 0 →
        ‖MeasureTheory.fourierMeasure μ₂ ξ‖ ≤ C₀ * ‖ξ‖ ^ (-s / 2) :=
      fun ξ hξ ↦
        (hμ₂_dec ξ hξ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (norm_nonneg ξ) _))
    obtain ⟨ψ, hψ_cs, hψ_ball, hψ₀, hψ₁⟩ := exists_compactSupport_mollifier d
    let δ₀ : ℝ := δ / 2
    let R₀ : ℝ := R + 1
    let D : ℝ := 2 * R₀
    let a : ℝ := δ₀ / D
    let b : ℝ := D / δ₀
    have hδ₀ : 0 < δ₀ := half_pos hδ
    have hR₀ : 0 < R₀ := by linarith
    have hD : 0 < D := by dsimp [D]; linarith
    have ha : 0 < a := div_pos hδ₀ hD
    have hδ_le_D : δ ≤ D := by
      have h1 : ‖p₀.1‖ ≤ R := by
        simpa [mem_closedBall, dist_zero_right] using hE₁_ball hp₀.1
      have h2 : ‖p₀.2‖ ≤ R := by
        simpa [mem_closedBall, dist_zero_right] using hE₂_ball hp₀.2
      calc δ = dist p₀.1 p₀.2 := rfl
        _ = ‖p₀.1 - p₀.2‖ := dist_eq_norm _ _
        _ ≤ ‖p₀.1‖ + ‖p₀.2‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add h1 h2
        _ ≤ D := by dsimp [D, R₀]; linarith
    have hab : a ≤ b := by
      dsimp [a, b]
      rw [div_le_div_iff₀ hD hδ₀]
      have hδ₀_le : δ₀ ≤ D := (half_le_self hδ.le).trans hδ_le_D
      exact mul_le_mul hδ₀_le hδ₀_le hδ₀.le hD.le
    obtain ⟨M, hM⟩ := uniform_groupAction_bound_of_salemDecay hd1 hs_low hs_high μ₁ μ₂
      hμ₁_four hμ₂_four ψ hψ₀ hψ₁ ha hab (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)
    have hpos_rad : 0 < μH[(d : ℝ) - 1]
        ((fun p : E × E ↦ EuclideanSpace.radialProj p.1 p.2) '' (E₁ ×ˢ E₂)) := by
      refine liu_radialProj_hausdorffMeasure_pos hd hE₁ hE₂ hδ hsep μ₁ μ₂ hμ₁_ne hμ₂_ne
        hμ₁_supp hμ₂_supp hμ₁_ball hμ₂_ball ψ hψ_cs hψ_ball hψ₁ (M := (2 * R₀) ^ d * M)
        fun {ε} hε ↦ ?_
      let g₁ : 𝓢(E, ℝ) := mollifiedSchwartz μ₁ hμ₁_ball ψ hψ_cs hε.1
      let g₂ : 𝓢(E, ℝ) := mollifiedSchwartz μ₂ hμ₂_ball ψ hψ_cs hε.1
      have hg₁_eq : (⇑g₁ : E → ℝ) = mollifiedMeasureDensity μ₁ ψ ε :=
        funext fun x ↦ mollifiedSchwartz_apply μ₁ hμ₁_ball ψ hψ_cs hε.1 x
      have hg₂_eq : (⇑g₂ : E → ℝ) = mollifiedMeasureDensity μ₂ ψ ε :=
        funext fun y ↦ mollifiedSchwartz_apply μ₂ hμ₂_ball ψ hψ_cs hε.1 y
      have hg₁_nonneg : ∀ x, 0 ≤ g₁ x := fun x ↦ by
        rw [hg₁_eq, mollifiedMeasureDensity_def]
        exact mul_nonneg (Real.rpow_nonneg hε.1.le _) (integral_nonneg fun _ ↦ hψ₀ _)
      have hg₂_nonneg : ∀ y, 0 ≤ g₂ y := fun y ↦ by
        rw [hg₂_eq, mollifiedMeasureDensity_def]
        exact mul_nonneg (Real.rpow_nonneg hε.1.le _) (integral_nonneg fun _ ↦ hψ₀ _)
      have hsupp : ∀ x y : E, g₁ x ≠ 0 → g₂ y ≠ 0 → δ₀ ≤ dist x y ∧ ‖x‖ ≤ R₀ ∧ ‖y‖ ≤ R₀ := by
        intro x y hx hy
        obtain ⟨x₀, hx₀, hx₀_dist⟩ := mollifiedMeasureDensity_supp_dist μ₁ hμ₁_supp ψ hψ_ball
          hε.1 (by rwa [← hg₁_eq])
        obtain ⟨y₀, hy₀, hy₀_dist⟩ := mollifiedMeasureDensity_supp_dist μ₂ hμ₂_supp ψ hψ_ball
          hε.1 (by rwa [← hg₂_eq])
        have hx₀_R : ‖x₀‖ ≤ R := by
          simpa [mem_closedBall, dist_zero_right] using hE₁_ball hx₀
        have hy₀_R : ‖y₀‖ ≤ R := by
          simpa [mem_closedBall, dist_zero_right] using hE₂_ball hy₀
        have hx_le : ‖x‖ ≤ R₀ := by
          calc ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
            _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
            _ ≤ ε + R := add_le_add hx₀_dist hx₀_R
            _ ≤ 1 + R := add_le_add (hε.2.trans (min_le_left _ _)) le_rfl
            _ = R₀ := by dsimp [R₀]; ring
        have hy_le : ‖y‖ ≤ R₀ := by
          calc ‖y‖ = ‖(y - y₀) + y₀‖ := by abel_nf
            _ ≤ ‖y - y₀‖ + ‖y₀‖ := norm_add_le _ _
            _ ≤ ε + R := add_le_add hy₀_dist hy₀_R
            _ ≤ 1 + R := add_le_add (hε.2.trans (min_le_left _ _)) le_rfl
            _ = R₀ := by dsimp [R₀]; ring
        have htri : dist x₀ y₀ ≤ dist x₀ x + dist x y + dist y y₀ := dist_triangle4 x₀ x y y₀
        rw [dist_eq_norm x₀ x, norm_sub_rev x₀ x, dist_eq_norm y y₀] at htri
        have hε_δ : ε ≤ δ / 4 := hε.2.trans (min_le_right _ _)
        have hsep_xy : δ₀ ≤ dist x y := by
          have h0 : δ ≤ dist x₀ y₀ := hsep x₀ hx₀ y₀ hy₀
          dsimp [δ₀]
          linarith
        exact ⟨hsep_xy, hx_le, hy_le⟩
      have hliu := (liu_radial_l2_bounds hd1 hδ₀ hR₀ g₁ g₂ hg₁_nonneg hg₂_nonneg hsupp).2
      have hgroup : ∫ t in Icc a b, t⁻¹ *
          ∫ z : E, groupActionCorr g₁ t z * groupActionCorr g₂ t z ≤ M := by
        simpa [groupActionCorr_def, hg₁_eq, hg₂_eq] using hM hε.1
      exact hliu.trans (mul_le_mul_of_nonneg_left hgroup (pow_nonneg hD.le d))
    have hsub : ((fun p : E × E ↦ EuclideanSpace.radialProj p.1 p.2) '' (E₁ ×ˢ E₂)) ⊆
        ((↑) '' unitVectorSet (E₁ ∪ E₂) : Set E) := by
      rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      have hne : x ≠ y := hdisj.ne_of_mem hx hy
      exact ⟨⟨EuclideanSpace.radialProj x y,
          EuclideanSpace.radialProj_mem_sphere_of_ne hne.symm⟩,
        radialProj_mem_unitVectorSet (subset_union_left hx) (subset_union_right hy) hne, rfl⟩
    exact hpos_rad.trans_le (measure_mono hsub)

/-- Intended-domain non-vacuity witness: two disjoint closed unit disks in `ℝ²` satisfy every
hypothesis and the positive Hausdorff-measure conclusion of `theorem_1_4`. -/
theorem theorem_1_4_nonvacuous :
    let c₁ : EuclideanSpace ℝ (Fin 2) := 0
    let c₂ : EuclideanSpace ℝ (Fin 2) := !₂[4, 0]
    let E₁ : Set (EuclideanSpace ℝ (Fin 2)) := closedBall c₁ 1
    let E₂ : Set (EuclideanSpace ℝ (Fin 2)) := closedBall c₂ 1
    IsCompact E₁ ∧ IsCompact E₂ ∧ Disjoint E₁ E₂ ∧ IsSalemSet E₁ ∧ IsSalemSet E₂ ∧
      ENNReal.ofReal ((2 : ℝ) / 2) < dimH E₁ ∧ ENNReal.ofReal ((2 : ℝ) / 2) < dimH E₂ ∧
      0 < μH[(2 : ℝ) - 1]
        ((↑) '' unitVectorSet (E₁ ∪ E₂) : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro c₁ c₂ E₁ E₂
  have hE₁ : IsCompact E₁ := isCompact_closedBall c₁ 1
  have hE₂ : IsCompact E₂ := isCompact_closedBall c₂ 1
  have hdisj : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 : dist c₁ x ≤ 1 := by simpa [E₁, mem_closedBall, dist_comm] using hx₁
    have h2 : dist x c₂ ≤ 1 := by simpa [E₂, mem_closedBall] using hx₂
    have htri : dist c₁ c₂ ≤ dist c₁ x + dist x c₂ := dist_triangle c₁ x c₂
    have h4 : (4 : ℝ) ≤ dist c₁ c₂ := by
      have h0 := PiLp.norm_apply_le (c₂ - c₁) 0
      have hval : (c₂ - c₁) 0 = (4 : ℝ) := by simp [c₁, c₂]
      rw [hval, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        ← dist_eq_norm, dist_comm] at h0
      exact h0
    linarith
  have hS₁ : IsSalemSet E₁ := isSalemSet_closedBall c₁ zero_lt_one
  have hS₂ : IsSalemSet E₂ := isSalemSet_closedBall c₂ zero_lt_one
  have hdim₁ : ENNReal.ofReal ((2 : ℝ) / 2) < dimH E₁ := by
    have hle : (2 : ℝ≥0∞) ≤ dimH E₁ := by simpa using le_dimH_closedBall c₁ zero_lt_one
    have hlt : ENNReal.ofReal ((2 : ℝ) / 2) < (2 : ℝ≥0∞) := by
      rw [show (2 : ℝ) / 2 = 1 by norm_num, ENNReal.ofReal_one]
      exact_mod_cast (one_lt_two : (1 : ℕ) < 2)
    exact hlt.trans_le hle
  have hdim₂ : ENNReal.ofReal ((2 : ℝ) / 2) < dimH E₂ := by
    have hle : (2 : ℝ≥0∞) ≤ dimH E₂ := by simpa using le_dimH_closedBall c₂ zero_lt_one
    have hlt : ENNReal.ofReal ((2 : ℝ) / 2) < (2 : ℝ≥0∞) := by
      rw [show (2 : ℝ) / 2 = 1 by norm_num, ENNReal.ofReal_one]
      exact_mod_cast (one_lt_two : (1 : ℕ) < 2)
    exact hlt.trans_le hle
  exact ⟨hE₁, hE₂, hdisj, hS₁, hS₂, hdim₁, hdim₂,
    theorem_1_4 hE₁ hE₂ hdisj hS₁ hS₂ hdim₁ hdim₂⟩

end MainTheorems

end Papers.arxiv_2111_12327
