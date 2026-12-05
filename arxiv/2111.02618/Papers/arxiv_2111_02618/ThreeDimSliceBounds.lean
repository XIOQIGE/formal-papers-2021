module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Khalfallah, Bojana Purtić, and Miodrag
   Mateljević, "Schwarz-Pick Lemma for Harmonic and Hyperbolic Harmonic Functions",
   arXiv:2111.02618 (v1), https://arxiv.org/abs/2111.02618. Original paper copyright (c) 2021 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02618.ThreeDimSliceKernel

/-!
# Three-Dimensional Spherical Slice Kernel Pointwise and Integral Bounds

Rotation-averaged pointwise and integral estimates for the three-dimensional Möbius-reduced
spherical slice kernel `phiThree` on $[-1, 1]$:

1. **Pointwise lower bounds**:
   * `three_eighths_lt_half_phiThree_of_base_lt`, `three_eighths_lt_half_phiThree_of_le_half`,
     `three_eighths_lt_half_phiThree_of_quarter_le`, and
     `half_phiThree_gt_twenty_three_sixty_fourths_of_lt_quarter`: sharp lower bounds on
     $\frac{1}{2}\Phi_3(x, t)$ ensuring that $\Phi'(t) = 3 - 4\Phi_3(x, t) < 0$ on the critical
     right-hand regime.
2. **Rotation-averaged upper and integral bounds**:
   * `half_phiThree_le_fourteen_fifteenths_of_lt_quarter`,
     `half_phiThree_le_three_fourths_of_lt_quarter`, and
     `half_lt_P_half_of_lt_quarter`: upper bounds on $\frac{1}{2}\Phi_3(x, u)$ for
     $u \in [\frac{1}{2}, 1]$ and lower bound on $P(\frac{1}{2}) = \frac{1}{2}\int_{-1}^{1/2}
     \Phi_3(x, s)\,ds$ when $\|x\|^2 > \frac{3}{4}$ and $x_3 < \frac{1}{4}$.

## Main declarations

* `three_eighths_lt_half_phiThree_of_base_lt`, `three_eighths_lt_half_phiThree_of_le_half`,
  `three_eighths_lt_half_phiThree_of_quarter_le`.
* `half_phiThree_le_fourteen_fifteenths_of_lt_quarter`,
  `half_phiThree_le_three_fourths_of_lt_quarter`, `half_lt_P_half_of_lt_quarter`,
  `half_phiThree_gt_twenty_three_sixty_fourths_of_lt_quarter`.

## Source correspondence

* `main.tex` (`arXiv:2111.02618v1`):
  - Section 2, three-dimensional full-gradient estimate (lines 579–582), intermediate slice-kernel
    bounds: `three_eighths_lt_half_phiThree_of_base_lt`,
    `three_eighths_lt_half_phiThree_of_le_half`, `three_eighths_lt_half_phiThree_of_quarter_le`,
    `half_phiThree_le_fourteen_fifteenths_of_lt_quarter`,
    `half_phiThree_le_three_fourths_of_lt_quarter`, `half_lt_P_half_of_lt_quarter`,
    `half_phiThree_gt_twenty_three_sixty_fourths_of_lt_quarter`.

## Formalization Notes

None.
-/

public section

open InnerProductSpace MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2111_02618

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Pointwise and Integral Bounds for the Three-Dimensional Slice Kernel -/

section SliceKernelBounds

private lemma norm_sq_euclideanDropLast_two_add_sq (x : E₃) :
    ‖MeasureTheory.euclideanDropLast 2 x‖ ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    MeasureTheory.euclideanDropLast_apply, Fin.castSucc_zero, Fin.castSucc_one, star_trivial]
  ring

private lemma phiThree_base_ge_one_sub_norm_sq (x : E₃) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (ζ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (1 - ‖x‖) ^ 2 ≤
      1 + ‖x‖ ^ 2 - 2 * x 2 * t -
        2 * Real.sqrt (1 - t ^ 2) *
          ⟪MeasureTheory.euclideanDropLast 2 x, (ζ : EuclideanSpace ℝ (Fin 2))⟫ := by
  let v := MeasureTheory.euclideanDropLast 2 x
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t
  have hζ1 : ‖(ζ : EuclideanSpace ℝ (Fin 2))‖ = 1 := norm_eq_of_mem_sphere ζ
  have hcs : ⟪v, (ζ : EuclideanSpace ℝ (Fin 2))⟫ ≤ ‖v‖ := by
    simpa only [hζ1, mul_one] using real_inner_le_norm v (ζ : EuclideanSpace ℝ (Fin 2))
  have hnorm : ‖v‖ ^ 2 + x.ofLp 2 ^ 2 = ‖x‖ ^ 2 :=
    norm_sq_euclideanDropLast_two_add_sq x
  have hcs2 : (x.ofLp 2 * t + ‖v‖ * Real.sqrt (1 - t ^ 2)) ^ 2 ≤ ‖x‖ ^ 2 := by
    have hnonneg : 0 ≤ (x.ofLp 2 * Real.sqrt (1 - t ^ 2) - ‖v‖ * t) ^ 2 := sq_nonneg _
    calc
      (x.ofLp 2 * t + ‖v‖ * Real.sqrt (1 - t ^ 2)) ^ 2
          ≤ (x.ofLp 2 * t + ‖v‖ * Real.sqrt (1 - t ^ 2)) ^ 2 +
              (x.ofLp 2 * Real.sqrt (1 - t ^ 2) - ‖v‖ * t) ^ 2 := by linarith
      _ = (‖v‖ ^ 2 + x.ofLp 2 ^ 2) * (Real.sqrt (1 - t ^ 2) ^ 2 + t ^ 2) := by ring
      _ = ‖x‖ ^ 2 := by rw [hnorm, hsq]; ring
  have hlin_cs : x.ofLp 2 * t + ‖v‖ * Real.sqrt (1 - t ^ 2) ≤ ‖x‖ := by
    nlinarith [norm_nonneg x]
  have hmul : 2 * Real.sqrt (1 - t ^ 2) * ⟪v, (ζ : EuclideanSpace ℝ (Fin 2))⟫ ≤
      2 * Real.sqrt (1 - t ^ 2) * ‖v‖ :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  change (1 - ‖x‖) ^ 2 ≤ 1 + ‖x‖ ^ 2 - 2 * x.ofLp 2 * t -
    2 * Real.sqrt (1 - t ^ 2) * ⟪v, (ζ : EuclideanSpace ℝ (Fin 2))⟫
  nlinarith

private noncomputable def gThree (r₂ x₂ b t : ℝ) : ℝ :=
  (1 + r₂ - 2 * x₂ * t - 2 * b * Real.sqrt (1 - t ^ 2)) ^ (-(1 / 2 : ℝ)) +
    (1 + r₂ - 2 * x₂ * t + 2 * b * Real.sqrt (1 - t ^ 2)) ^ (-(1 / 2 : ℝ))

private lemma phiThree_eq_half_integral_antipodal {x : E₃} (hx : x ∈ ball 0 1)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    phiThree x t =
      (1 / 2) *
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          gThree (‖x‖ ^ 2) (x 2)
            |⟪MeasureTheory.euclideanDropLast 2 x, (ζ : EuclideanSpace ℝ (Fin 2))⟫| t
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let S₁ := sphere (0 : E₂) 1
  let μ₂ := TauCeti.Probability.uniformSphereMeasure E₂
  let v := MeasureTheory.euclideanDropLast 2 x
  let h : S₁ → ℝ := fun ζ ↦
    (1 + ‖x‖ ^ 2 - 2 * x 2 * t - 2 * Real.sqrt (1 - t ^ 2) * ⟪v, (ζ : E₂)⟫) ^ (-(1 / 2 : ℝ))
  let negL : E₂ ≃ₗᵢ[ℝ] E₂ := LinearIsometryEquiv.neg ℝ
  let negS : S₁ → S₁ := Subtype.map negL fun u hu ↦ by
    change -u ∈ sphere (0 : E₂) 1
    rw [mem_sphere_zero_iff_norm, norm_neg]
    exact mem_sphere_zero_iff_norm.mp hu
  have hmap : Measure.map negS μ₂ = μ₂ := negL.map_uniformSphereMeasure
  have hmeas_negS : Measurable negS := Measurable.subtype_mk (by fun_prop)
  have hh_meas : AEStronglyMeasurable h μ₂ :=
    (by fun_prop : Measurable h).aestronglyMeasurable
  have hh_meas_map : AEStronglyMeasurable h (Measure.map negS μ₂) := by
    rwa [hmap]
  have hint_neg : ∫ ζ : S₁, h (negS ζ) ∂μ₂ = ∫ ζ : S₁, h ζ ∂μ₂ := by
    rw [← MeasureTheory.integral_map hmeas_negS.aemeasurable hh_meas_map, hmap]
  have hsum : (fun ζ : S₁ ↦ h ζ + h (negS ζ)) =
      fun ζ : S₁ ↦ gThree (‖x‖ ^ 2) (x 2) |⟪v, (ζ : E₂)⟫| t := by
    ext ζ
    have hneg_in : ⟪v, (negS ζ : E₂)⟫ = -⟪v, (ζ : E₂)⟫ := by
      change ⟪v, -(ζ : E₂)⟫ = -⟪v, (ζ : E₂)⟫
      exact inner_neg_right v (ζ : E₂)
    dsimp only [h, gThree]
    rw [hneg_in]
    rcases le_total 0 ⟪v, (ζ : E₂)⟫ with h0 | h0
    · rw [abs_of_nonneg h0]; ring_nf
    · rw [abs_of_nonpos h0]; ring_nf
  have hint1 : Integrable h μ₂ := by
    have hcont : Continuous h := by
      refine Continuous.rpow_const (by fun_prop) fun ζ ↦ Or.inl ?_
      have hpos : 0 < 1 + ‖x‖ ^ 2 - 2 * x 2 * t - 2 * Real.sqrt (1 - t ^ 2) * ⟪v, (ζ : E₂)⟫ := by
        linarith [phiThree_base_ge_one_sub_norm_sq x ht ζ, sq_pos_of_pos (sub_pos.mpr hx1)]
      exact hpos.ne'
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact Integrable.of_bound hcont.aestronglyMeasurable B (ae_of_all _ fun ζ ↦ hB ζ (mem_univ _))
  have hint2 : Integrable (fun ζ : S₁ ↦ h (negS ζ)) μ₂ := by
    change Integrable (h ∘ negS) μ₂
    exact (integrable_map_measure hh_meas_map hmeas_negS.aemeasurable).mp (by rwa [hmap])
  have h2 : phiThree x t + phiThree x t =
      ∫ ζ : S₁, gThree (‖x‖ ^ 2) (x 2) |⟪v, (ζ : E₂)⟫| t ∂μ₂ := by
    rw [phiThree_def]
    change (∫ ζ : S₁, h ζ ∂μ₂) + (∫ ζ : S₁, h ζ ∂μ₂) = _
    conv_lhs => rhs; rw [← hint_neg]
    rw [← integral_add hint1 hint2, hsum]
  linarith

private noncomputable def rotIso2 :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun y ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -(y 1) else y 0)
    map_add' := fun a b ↦ by ext i; fin_cases i <;> simp [add_comm]
    map_smul' := fun r a ↦ by ext i; fin_cases i <;> simp
    invFun := fun y ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then y 1 else -(y 0))
    left_inv := fun a ↦ by ext i; fin_cases i <;> simp
    right_inv := fun a ↦ by ext i; fin_cases i <;> simp
    norm_map' := fun a ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs, add_comm] }

private lemma inner_sq_add_rotIso2_sq (v : EuclideanSpace ℝ (Fin 2))
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ⟪v, (ζ : EuclideanSpace ℝ (Fin 2))⟫ ^ 2 + ⟪v, rotIso2 (ζ : EuclideanSpace ℝ (Fin 2))⟫ ^ 2 =
      ‖v‖ ^ 2 := by
  have hζ1 : (ζ : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (ζ : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1 := by
    have hn : ‖(ζ : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [norm_eq_of_mem_sphere ζ, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [rotIso2, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, WithLp.ofLp_toLp, star_trivial, dotProduct, Fin.sum_univ_two, Fin.isValue,
    ↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * hζ1

private lemma inv_sqrt_pair_identities {M a : ℝ} (hMa : 0 < M - a) (hMb : 0 < M + a) :
    let u := (M - a) ^ (-(1 / 2 : ℝ))
    let w := (M + a) ^ (-(1 / 2 : ℝ))
    0 < u ∧ 0 < w ∧ (M - a) * u ^ 2 = 1 ∧ (M + a) * w ^ 2 = 1 ∧
      (u ^ 2 + w ^ 2) * (M ^ 2 - a ^ 2) = 2 * M ∧
      (u * w) ^ 2 * (M ^ 2 - a ^ 2) = 1 := by
  intro u w
  have hu : 0 < u := Real.rpow_pos_of_pos hMa _
  have hw : 0 < w := Real.rpow_pos_of_pos hMb _
  have hu2 : (M - a) * u ^ 2 = 1 := by
    have h1 : u ^ 2 = (M - a)⁻¹ := by
      dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hMa.le]
      norm_num [Real.rpow_neg_one]
    rw [h1, mul_inv_cancel₀ hMa.ne']
  have hw2 : (M + a) * w ^ 2 = 1 := by
    have h1 : w ^ 2 = (M + a)⁻¹ := by
      dsimp only [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul hMb.le]
      norm_num [Real.rpow_neg_one]
    rw [h1, mul_inv_cancel₀ hMb.ne']
  have hu2w2_sum : (u ^ 2 + w ^ 2) * (M ^ 2 - a ^ 2) = 2 * M := by
    calc
      (u ^ 2 + w ^ 2) * (M ^ 2 - a ^ 2) =
          ((M - a) * u ^ 2) * (M + a) + ((M + a) * w ^ 2) * (M - a) := by ring
      _ = 2 * M := by rw [hu2, hw2]; ring
  have huw_sq : (u * w) ^ 2 * (M ^ 2 - a ^ 2) = 1 := by
    calc
      (u * w) ^ 2 * (M ^ 2 - a ^ 2) = ((M - a) * u ^ 2) * ((M + a) * w ^ 2) := by ring
      _ = 1 := by rw [hu2, hw2]; ring
  exact ⟨hu, hw, hu2, hw2, hu2w2_sum, huw_sq⟩

private lemma two_rpow_neg_half_le_sum {M a : ℝ} (hMa : 0 < M - a) (hMb : 0 < M + a) :
    2 * M ^ (-(1 / 2 : ℝ)) ≤ (M - a) ^ (-(1 / 2 : ℝ)) + (M + a) ^ (-(1 / 2 : ℝ)) := by
  have hM : 0 < M := by linarith
  set u := (M - a) ^ (-(1 / 2 : ℝ))
  set w := (M + a) ^ (-(1 / 2 : ℝ))
  obtain ⟨hu, hw, hu2, hw2, _, _⟩ := inv_sqrt_pair_identities hMa hMb
  have hsq_le : (2 / (u + w)) ^ 2 ≤ M := by
    have hpoly : 8 * u ^ 2 * w ^ 2 ≤ (u + w) ^ 2 * (u ^ 2 + w ^ 2) := by
      have h0 : 0 ≤ (u - w) ^ 2 * (u ^ 2 + 4 * u * w + w ^ 2) := by positivity
      linarith
    rw [div_pow, div_le_iff₀ (by positivity)]
    have hAB_uw : (2 * M) * (u ^ 2 * w ^ 2) = u ^ 2 + w ^ 2 := by
      calc
        (2 * M) * (u ^ 2 * w ^ 2) = ((M - a) * u ^ 2) * w ^ 2 + ((M + a) * w ^ 2) * u ^ 2 := by
          ring
        _ = u ^ 2 + w ^ 2 := by rw [hu2, hw2]; ring
    have h1 : 8 * ((2 * M) * (u ^ 2 * w ^ 2)) ≤ (u + w) ^ 2 * ((2 * M) * (u ^ 2 + w ^ 2)) := by
      nlinarith
    rw [hAB_uw] at h1
    have huw2_pos : 0 < u ^ 2 + w ^ 2 := add_pos (sq_pos_of_pos hu) (sq_pos_of_pos hw)
    nlinarith
  have hsqrt_le : 2 / (u + w) ≤ Real.sqrt M := Real.le_sqrt_of_sq_le hsq_le
  have hinv_le : (Real.sqrt M)⁻¹ ≤ (u + w) / 2 := by
    have h1 := one_div_le_one_div_of_le (by positivity) hsqrt_le
    simpa [one_div, inv_div] using h1
  rw [Real.rpow_neg hM.le, ← Real.sqrt_eq_rpow]
  linarith

private lemma sum_rpow_neg_half_gt_param {M a num den sden sum_lb prod_lb tgt : ℝ}
    (hMa : 0 < M - a) (hMb : 0 < M + a)
    (hdet_lt : M ^ 2 - a ^ 2 < num / den)
    (hpoly : sden * (M ^ 2 - a ^ 2) < num * M)
    (hsum_le : sum_lb * num ≤ 2 * sden)
    (hprod_sq : prod_lb ^ 2 * (num / den) ≤ 1) (hprod_nn : 0 ≤ prod_lb)
    (htot : tgt ^ 2 ≤ sum_lb + 2 * prod_lb) (htgt_nn : 0 ≤ tgt)
    (hdet_pos : 0 < M ^ 2 - a ^ 2) (hnum_pos : 0 < num) (hden_pos : 0 < den) :
    tgt < (M - a) ^ (-(1 / 2 : ℝ)) + (M + a) ^ (-(1 / 2 : ℝ)) := by
  set u := (M - a) ^ (-(1 / 2 : ℝ))
  set w := (M + a) ^ (-(1 / 2 : ℝ))
  obtain ⟨hu, hw, _, _, hu2w2_sum, huw_sq⟩ := inv_sqrt_pair_identities hMa hMb
  have hsum_gt : sum_lb < u ^ 2 + w ^ 2 := by
    have h1 : 2 * sden / num < u ^ 2 + w ^ 2 := by
      rw [div_lt_iff₀ hnum_pos]
      have h2 : (u ^ 2 + w ^ 2) * num > 2 * sden := by nlinarith
      linarith
    have h2 : sum_lb ≤ 2 * sden / num := (le_div_iff₀ hnum_pos).mpr hsum_le
    linarith
  have hprod_gt : prod_lb < u * w := by
    have hmul : prod_lb ^ 2 < (u * w) ^ 2 := by
      have h1 : 1 / (num / den) < (u * w) ^ 2 := by
        rw [div_lt_iff₀ (div_pos hnum_pos hden_pos)]
        nlinarith
      have h2 : prod_lb ^ 2 ≤ 1 / (num / den) :=
        (le_div_iff₀ (div_pos hnum_pos hden_pos)).mpr hprod_sq
      linarith
    nlinarith [mul_pos hu hw]
  have htot_sq : tgt ^ 2 < (u + w) ^ 2 := by nlinarith
  nlinarith

private lemma sum_rpow_neg_half_gt_of_sq_gt {M a : ℝ} (hM2 : M < 2) (hMa : 0 < M - a)
    (hMb : 0 < M + a) (ha : 11 / 8 < a ^ 2) :
    8 / 5 < (M - a) ^ (-(1 / 2 : ℝ)) + (M + a) ^ (-(1 / 2 : ℝ)) := by
  have hM : 0 < M := by linarith
  have hdet_pos : 0 < M ^ 2 - a ^ 2 := by nlinarith
  have hdet_lt : M ^ 2 - a ^ 2 < 21 / 8 := by nlinarith
  have hpoly_M : 16 * (M ^ 2 - a ^ 2) < 21 * M := by nlinarith
  exact sum_rpow_neg_half_gt_param (sden := 16) (sum_lb := 32 / 21) (prod_lb := 3 / 5)
    (tgt := 8 / 5) hMa hMb hdet_lt hpoly_M (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hdet_pos (by norm_num) (by norm_num)

private lemma sum_rpow_neg_half_gt_of_sq_gt_one {M a : ℝ} (hM158 : M < 15 / 8) (hMa : 0 < M - a)
    (hMb : 0 < M + a) (ha : 1 < a ^ 2) :
    8 / 5 < (M - a) ^ (-(1 / 2 : ℝ)) + (M + a) ^ (-(1 / 2 : ℝ)) := by
  have hM : 0 < M := by linarith
  have hdet_pos : 0 < M ^ 2 - a ^ 2 := by nlinarith
  have hdet_lt : M ^ 2 - a ^ 2 < 161 / 64 := by nlinarith
  have hpoly_M : 120 * (M ^ 2 - a ^ 2) < 161 * M := by
    have hfac : (8 * M - 15) * (15 * M + 8) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    nlinarith
  exact sum_rpow_neg_half_gt_param (sden := 120) (sum_lb := 240 / 161) (prod_lb := 63 / 100)
    (tgt := 8 / 5) hMa hMb hdet_lt hpoly_M (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hdet_pos (by norm_num) (by norm_num)

private lemma sum_rpow_neg_half_gt_of_sq_gt_med {M a : ℝ} (hM2 : M < 2) (hMa : 0 < M - a)
    (hMb : 0 < M + a) (ha : 11 / 16 < a ^ 2) :
    151 / 100 < (M - a) ^ (-(1 / 2 : ℝ)) + (M + a) ^ (-(1 / 2 : ℝ)) := by
  have hM : 0 < M := by linarith
  have hdet_pos : 0 < M ^ 2 - a ^ 2 := by nlinarith
  have hdet_lt : M ^ 2 - a ^ 2 < 53 / 16 := by nlinarith
  have hpoly_M : 32 * (M ^ 2 - a ^ 2) < 53 * M := by nlinarith
  exact sum_rpow_neg_half_gt_param (sden := 32) (sum_lb := 64 / 53) (prod_lb := 109 / 200)
    (tgt := 151 / 100) hMa hMb hdet_lt hpoly_M (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hdet_pos (by norm_num) (by norm_num)

/-- Pointwise lower bound `3 / 8 < (1 / 2) * phiThree x t` whenever the base denominator
satisfies `1 + ‖x‖ ^ 2 - 2 * x 2 * t < (4 / 3) ^ 2`. -/
theorem three_eighths_lt_half_phiThree_of_base_lt {x : E₃} (hx : x ∈ ball 0 1)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (hlt : 1 + ‖x‖ ^ 2 - 2 * x 2 * t < (4 / 3 : ℝ) ^ 2) :
    3 / 8 < (1 / 2) * phiThree x t := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hbase_pos : 0 < 1 + ‖x‖ ^ 2 - 2 * x 2 * t := by
    have h1 : |x 2| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 2
    have hx2_abs := abs_le.mp h1
    nlinarith [ht.1, ht.2, norm_nonneg x]
  have hlt1 : 3 / 8 < (1 / 2) * (1 + ‖x‖ ^ 2 - 2 * x 2 * t) ^ (-(1 / 2 : ℝ)) := by
    have hsq_lt : ((4 / 3 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) <
        (1 + ‖x‖ ^ 2 - 2 * x 2 * t) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_lt_rpow_of_neg hbase_pos hlt (by norm_num)
    have h43 : ((4 / 3 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 3 / 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg_one]
    linarith
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let S₁ := sphere (0 : E₂) 1
  let μ₂ := TauCeti.Probability.uniformSphereMeasure E₂
  let v := MeasureTheory.euclideanDropLast 2 x
  have hA_pos : ∀ ζ : S₁,
      0 < 1 + ‖x‖ ^ 2 - 2 * x 2 * t - 2 * Real.sqrt (1 - t ^ 2) * ⟪v, (ζ : E₂)⟫ := fun ζ ↦ by
    linarith [phiThree_base_ge_one_sub_norm_sq x ht ζ, sq_pos_of_pos (sub_pos.mpr hx1)]
  have hB_pos : ∀ ζ : S₁,
      0 < 1 + ‖x‖ ^ 2 - 2 * x 2 * t + 2 * Real.sqrt (1 - t ^ 2) * ⟪v, (ζ : E₂)⟫ := fun ζ ↦ by
    let negζ : S₁ := ⟨-(ζ : E₂), by
      rw [mem_sphere_zero_iff_norm, norm_neg]; exact norm_eq_of_mem_sphere ζ⟩
    have h1 := phiThree_base_ge_one_sub_norm_sq x ht negζ
    have h2 : ⟪v, (negζ : E₂)⟫ = -⟪v, (ζ : E₂)⟫ := inner_neg_right v (ζ : E₂)
    rw [h2] at h1
    linarith [sq_pos_of_pos (sub_pos.mpr hx1)]
  let G : S₁ → ℝ := fun ζ ↦
    (1 + ‖x‖ ^ 2 - 2 * x 2 * t - 2 * Real.sqrt (1 - t ^ 2) * ⟪v, (ζ : E₂)⟫) ^ (-(1 / 2 : ℝ)) +
    (1 + ‖x‖ ^ 2 - 2 * x 2 * t + 2 * Real.sqrt (1 - t ^ 2) * ⟪v, (ζ : E₂)⟫) ^ (-(1 / 2 : ℝ))
  have hG_int : Integrable G μ₂ := by
    have hcont : Continuous G :=
      (Continuous.rpow_const (by fun_prop) fun ζ ↦ Or.inl (hA_pos ζ).ne').add
        (Continuous.rpow_const (by fun_prop) fun ζ ↦ Or.inl (hB_pos ζ).ne')
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact Integrable.of_bound hcont.aestronglyMeasurable B (ae_of_all _ fun ζ ↦ hB ζ (mem_univ _))
  have hphi_eq : phiThree x t = (1 / 2) * ∫ ζ : S₁, G ζ ∂μ₂ := by
    rw [phiThree_eq_half_integral_antipodal hx ht]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    dsimp only [gThree, G]
    rcases le_total 0 ⟪v, (ζ : E₂)⟫ with h0 | h0
    · rw [abs_of_nonneg h0]; ring_nf
    · rw [abs_of_nonpos h0]; ring_nf
  have hpt : ∀ ζ : S₁, 2 * (1 + ‖x‖ ^ 2 - 2 * x 2 * t) ^ (-(1 / 2 : ℝ)) ≤ G ζ := fun ζ ↦
    two_rpow_neg_half_le_sum (hA_pos ζ) (hB_pos ζ)
  have hint_ge : 2 * (1 + ‖x‖ ^ 2 - 2 * x 2 * t) ^ (-(1 / 2 : ℝ)) ≤ ∫ ζ : S₁, G ζ ∂μ₂ := by
    have hconst : ∫ _ : S₁, 2 * (1 + ‖x‖ ^ 2 - 2 * x 2 * t) ^ (-(1 / 2 : ℝ)) ∂μ₂ =
        2 * (1 + ‖x‖ ^ 2 - 2 * x 2 * t) ^ (-(1 / 2 : ℝ)) := by simp [μ₂, S₁]
    rw [← hconst]
    exact integral_mono (integrable_const _) hG_int hpt
  rw [hphi_eq]
  linarith

private lemma phiThree_eq_quarter_integral_rotSum {x : E₃} (hx : x ∈ ball 0 1)
    {t : ℝ} (ht1 : t ∈ Icc (-1 : ℝ) 1) :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let S₁ := sphere (0 : E₂) 1
    let μ₂ := TauCeti.Probability.uniformSphereMeasure E₂
    let v := MeasureTheory.euclideanDropLast 2 x
    let rotS : S₁ → S₁ := Subtype.map rotIso2 fun u hu ↦ by
      change rotIso2 u ∈ sphere (0 : E₂) 1
      rw [mem_sphere_zero_iff_norm, rotIso2.norm_map]
      exact mem_sphere_zero_iff_norm.mp hu
    let G : S₁ → ℝ := fun ζ ↦
      (1 + ‖x‖ ^ 2 - 2 * x 2 * t - 2 * Real.sqrt (1 - t ^ 2) * ⟪v, (ζ : E₂)⟫) ^ (-(1 / 2 : ℝ)) +
      (1 + ‖x‖ ^ 2 - 2 * x 2 * t + 2 * Real.sqrt (1 - t ^ 2) * ⟪v, (ζ : E₂)⟫) ^ (-(1 / 2 : ℝ))
    (∀ ζ : S₁, 0 < 1 + ‖x‖ ^ 2 - 2 * x 2 * t - 2 * Real.sqrt (1 - t ^ 2) * ⟪v, (ζ : E₂)⟫) ∧
      (∀ ζ : S₁, 0 < 1 + ‖x‖ ^ 2 - 2 * x 2 * t + 2 * Real.sqrt (1 - t ^ 2) * ⟪v, (ζ : E₂)⟫) ∧
      Continuous G ∧
      Integrable G μ₂ ∧
      Integrable (fun ζ : S₁ ↦ G (rotS ζ)) μ₂ ∧
      phiThree x t = (1 / 4) * ∫ ζ : S₁, (G ζ + G (rotS ζ)) ∂μ₂ := by
  intro E₂ S₁ μ₂ v rotS G
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hA_pos : ∀ ζ : S₁,
      0 < 1 + ‖x‖ ^ 2 - 2 * x 2 * t - 2 * Real.sqrt (1 - t ^ 2) * ⟪v, (ζ : E₂)⟫ := fun ζ ↦ by
    linarith [phiThree_base_ge_one_sub_norm_sq x ht1 ζ, sq_pos_of_pos (sub_pos.mpr hx1)]
  have hB_pos : ∀ ζ : S₁,
      0 < 1 + ‖x‖ ^ 2 - 2 * x 2 * t + 2 * Real.sqrt (1 - t ^ 2) * ⟪v, (ζ : E₂)⟫ := fun ζ ↦ by
    let negζ : S₁ := ⟨-(ζ : E₂), by
      rw [mem_sphere_zero_iff_norm, norm_neg]; exact norm_eq_of_mem_sphere ζ⟩
    have h1 := phiThree_base_ge_one_sub_norm_sq x ht1 negζ
    have h2 : ⟪v, (negζ : E₂)⟫ = -⟪v, (ζ : E₂)⟫ := inner_neg_right v (ζ : E₂)
    rw [h2] at h1
    linarith [sq_pos_of_pos (sub_pos.mpr hx1)]
  have hrot_map : Measure.map rotS μ₂ = μ₂ := rotIso2.map_uniformSphereMeasure
  have hmeas_rotS : Measurable rotS := Measurable.subtype_mk (by fun_prop)
  have hG_cont : Continuous G :=
    (Continuous.rpow_const (by fun_prop) fun ζ ↦ Or.inl (hA_pos ζ).ne').add
      (Continuous.rpow_const (by fun_prop) fun ζ ↦ Or.inl (hB_pos ζ).ne')
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hG_cont.continuousOn
  have hG_int : Integrable G μ₂ :=
    Integrable.of_bound hG_cont.aestronglyMeasurable B (ae_of_all _ fun ζ ↦ hB ζ (mem_univ _))
  have hG_rot_int : Integrable (fun ζ : S₁ ↦ G (rotS ζ)) μ₂ := by
    change Integrable (G ∘ rotS) μ₂
    exact (integrable_map_measure (by rw [hrot_map]; exact hG_cont.aestronglyMeasurable)
      hmeas_rotS.aemeasurable).mp (by rw [hrot_map]; exact hG_int)
  have hint_rot : ∫ ζ : S₁, G (rotS ζ) ∂μ₂ = ∫ ζ : S₁, G ζ ∂μ₂ := by
    rw [← MeasureTheory.integral_map hmeas_rotS.aemeasurable
      (by rw [hrot_map]; exact hG_cont.aestronglyMeasurable), hrot_map]
  have hphi_eq : phiThree x t = (1 / 4) * ∫ ζ : S₁, (G ζ + G (rotS ζ)) ∂μ₂ := by
    rw [phiThree_eq_half_integral_antipodal hx ht1]
    have h1 : (∫ ζ : S₁, gThree (‖x‖ ^ 2) (x 2) |⟪v, (ζ : E₂)⟫| t ∂μ₂) =
        ∫ ζ : S₁, G ζ ∂μ₂ := by
      refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
      dsimp only [gThree, G]
      rcases le_total 0 ⟪v, (ζ : E₂)⟫ with h0 | h0
      · rw [abs_of_nonneg h0]; ring_nf
      · rw [abs_of_nonpos h0]; ring_nf
    rw [h1, integral_add hG_int hG_rot_int, hint_rot]
    ring
  exact ⟨hA_pos, hB_pos, hG_cont, hG_int, hG_rot_int, hphi_eq⟩

private lemma two_rpow_neg_half_lt_of_lt_two {M : ℝ} (hM_pos : 0 < M) (hM2 : M < 2) :
    1414 / 1000 < 2 * M ^ (-(1 / 2 : ℝ)) := by
  have h2_lt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < M ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_lt_rpow_of_neg hM_pos hM2 (by norm_num)
  have h2_val : (707 / 1000 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow,
      lt_inv_comm₀ (by norm_num) (by positivity)]
    rw [← sq_lt_sq₀ (by positivity) (by norm_num), Real.sq_sqrt zero_le_two]
    norm_num
  linarith

private lemma rotSum_lower_bound_of_pt {x : E₃} (hx : x ∈ ball 0 1) {t : ℝ}
    (ht1 : t ∈ Icc (-1 : ℝ) 1) (lb tgt : ℝ) (hlb : tgt = (1 / 2) * ((1 / 4) * lb))
    (hpt_fn : ∀ (v : EuclideanSpace ℝ (Fin 2)) (ζ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (a1 a2 : ℝ),
      v = MeasureTheory.euclideanDropLast 2 x →
      a1 = 2 * Real.sqrt (1 - t ^ 2) * ⟪v, (ζ : EuclideanSpace ℝ (Fin 2))⟫ →
      a2 = 2 * Real.sqrt (1 - t ^ 2) * ⟪v, rotIso2 (ζ : EuclideanSpace ℝ (Fin 2))⟫ →
      0 < 1 + ‖x‖ ^ 2 - 2 * x 2 * t - a1 →
      0 < 1 + ‖x‖ ^ 2 - 2 * x 2 * t + a1 →
      0 < 1 + ‖x‖ ^ 2 - 2 * x 2 * t - a2 →
      0 < 1 + ‖x‖ ^ 2 - 2 * x 2 * t + a2 →
      a1 ^ 2 + a2 ^ 2 = 4 * (1 - t ^ 2) * ‖v‖ ^ 2 →
      2 * (1 + ‖x‖ ^ 2 - 2 * x 2 * t) ^ (-(1 / 2 : ℝ)) ≤
        (1 + ‖x‖ ^ 2 - 2 * x 2 * t - a1) ^ (-(1 / 2 : ℝ)) +
          (1 + ‖x‖ ^ 2 - 2 * x 2 * t + a1) ^ (-(1 / 2 : ℝ)) →
      2 * (1 + ‖x‖ ^ 2 - 2 * x 2 * t) ^ (-(1 / 2 : ℝ)) ≤
        (1 + ‖x‖ ^ 2 - 2 * x 2 * t - a2) ^ (-(1 / 2 : ℝ)) +
          (1 + ‖x‖ ^ 2 - 2 * x 2 * t + a2) ^ (-(1 / 2 : ℝ)) →
      lb <
        ((1 + ‖x‖ ^ 2 - 2 * x 2 * t - a1) ^ (-(1 / 2 : ℝ)) +
          (1 + ‖x‖ ^ 2 - 2 * x 2 * t + a1) ^ (-(1 / 2 : ℝ))) +
        ((1 + ‖x‖ ^ 2 - 2 * x 2 * t - a2) ^ (-(1 / 2 : ℝ)) +
          (1 + ‖x‖ ^ 2 - 2 * x 2 * t + a2) ^ (-(1 / 2 : ℝ)))) :
    tgt < (1 / 2) * phiThree x t := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let S₁ := sphere (0 : E₂) 1
  let μ₂ := TauCeti.Probability.uniformSphereMeasure E₂
  let v := MeasureTheory.euclideanDropLast 2 x
  obtain ⟨hA_pos, hB_pos, hG_cont, hG_int, hG_rot_int, hphi_eq⟩ :=
    phiThree_eq_quarter_integral_rotSum hx ht1
  set rotS : S₁ → S₁ := Subtype.map rotIso2 fun u hu ↦ by
    change rotIso2 u ∈ sphere (0 : E₂) 1
    rw [mem_sphere_zero_iff_norm, rotIso2.norm_map]
    exact mem_sphere_zero_iff_norm.mp hu
  set G : S₁ → ℝ := fun ζ ↦
    (1 + ‖x‖ ^ 2 - 2 * x 2 * t - 2 * Real.sqrt (1 - t ^ 2) * ⟪v, (ζ : E₂)⟫) ^ (-(1 / 2 : ℝ)) +
    (1 + ‖x‖ ^ 2 - 2 * x 2 * t + 2 * Real.sqrt (1 - t ^ 2) * ⟪v, (ζ : E₂)⟫) ^ (-(1 / 2 : ℝ))
  have hsqrt_sq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 :=
    Real.sq_sqrt (by nlinarith [ht1.1, ht1.2])
  have hpt : ∀ ζ : S₁, lb < G ζ + G (rotS ζ) := fun ζ ↦ by
    let a1 := 2 * Real.sqrt (1 - t ^ 2) * ⟪v, (ζ : E₂)⟫
    let a2 := 2 * Real.sqrt (1 - t ^ 2) * ⟪v, rotIso2 (ζ : E₂)⟫
    have ha_sum : a1 ^ 2 + a2 ^ 2 = 4 * (1 - t ^ 2) * ‖v‖ ^ 2 := by
      have hrot_orth := inner_sq_add_rotIso2_sq v ζ
      have hid : a1 ^ 2 + a2 ^ 2 = 4 * Real.sqrt (1 - t ^ 2) ^ 2 *
          (⟪v, (ζ : E₂)⟫ ^ 2 + ⟪v, rotIso2 (ζ : E₂)⟫ ^ 2) := by
        dsimp only [a1, a2]; ring
      rw [hid, hsqrt_sq, hrot_orth]
    exact hpt_fn v ζ a1 a2 rfl rfl rfl (hA_pos ζ) (hB_pos ζ) (hA_pos (rotS ζ))
      (hB_pos (rotS ζ)) ha_sum (two_rpow_neg_half_le_sum (hA_pos ζ) (hB_pos ζ))
      (two_rpow_neg_half_le_sum (hA_pos (rotS ζ)) (hB_pos (rotS ζ)))
  have hsum_cont : Continuous fun ζ : S₁ ↦ G ζ + G (rotS ζ) :=
    hG_cont.add (hG_cont.comp (Continuous.subtype_mk (by fun_prop) _))
  have hne_univ : (univ : Set S₁).Nonempty := by
    refine ⟨⟨WithLp.toLp 2 ![1, 0], ?_⟩, mem_univ _⟩
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  obtain ⟨ζ₀, _, hζ₀_min⟩ := isCompact_univ.exists_isMinOn hne_univ hsum_cont.continuousOn
  have hconst : ∫ _ : S₁, (G ζ₀ + G (rotS ζ₀)) ∂μ₂ = G ζ₀ + G (rotS ζ₀) := by simp [μ₂, S₁]
  have hle : G ζ₀ + G (rotS ζ₀) ≤ ∫ ζ : S₁, (G ζ + G (rotS ζ)) ∂μ₂ := by
    rw [← hconst]
    exact integral_mono (integrable_const _) (hG_int.add hG_rot_int) fun ζ ↦ hζ₀_min (mem_univ ζ)
  rw [hphi_eq, hlb]
  linarith [hpt ζ₀]

/-- Lower bound `3 / 8 < (1 / 2) * phiThree x t` on `[0, 1 / 2]` when `0 ≤ x 2 < 1 / 4` and
`3 / 4 < ‖x‖ ^ 2`. -/
theorem three_eighths_lt_half_phiThree_of_le_half {x : E₃} (hx : x ∈ ball 0 1)
    (hx2 : 0 ≤ x 2) (hx2_lt : x 2 < 1 / 4) (hnorm : 3 / 4 < ‖x‖ ^ 2)
    {t : ℝ} (ht : t ∈ Icc 0 (1 / 2)) :
    3 / 8 < (1 / 2) * phiThree x t := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hx_sq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have ht1 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hM2 : 1 + ‖x‖ ^ 2 - 2 * x 2 * t < 2 := by nlinarith [mul_nonneg hx2 ht.1]
  have hM_pos : 0 < 1 + ‖x‖ ^ 2 - 2 * x 2 * t := by nlinarith [ht.2]
  have htwo_base := two_rpow_neg_half_lt_of_lt_two hM_pos hM2
  refine rotSum_lower_bound_of_pt hx ht1 3 (3 / 8) (by norm_num)
    fun v _ a1 a2 hv _ _ hA1 hB1 hA2 hB2 ha_sum hG1_ge hG2_ge ↦ ?_
  have hv_sq : 11 / 16 < ‖v‖ ^ 2 := by
    have hnorm_v := norm_sq_euclideanDropLast_two_add_sq x
    rw [← hv] at hnorm_v
    nlinarith
  have h1t_ge : 3 / 4 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have ha_gt : 33 / 16 < a1 ^ 2 + a2 ^ 2 := by nlinarith
  rcases lt_or_ge (11 / 8 : ℝ) (a1 ^ 2) with ha1 | ha1
  · have h1 := sum_rpow_neg_half_gt_of_sq_gt hM2 hA1 hB1 ha1; linarith
  · rcases lt_or_ge (11 / 8 : ℝ) (a2 ^ 2) with ha2 | ha2
    · have h2 := sum_rpow_neg_half_gt_of_sq_gt hM2 hA2 hB2 ha2; linarith
    · have h1 := sum_rpow_neg_half_gt_of_sq_gt_med hM2 hA1 hB1 (by linarith)
      have h2 := sum_rpow_neg_half_gt_of_sq_gt_med hM2 hA2 hB2 (by linarith)
      linarith

/-- Lower bound `3 / 8 < (1 / 2) * phiThree x t` on `[x 2, 1]` when `1 / 4 ≤ x 2` and
`3 / 4 < ‖x‖ ^ 2`. -/
theorem three_eighths_lt_half_phiThree_of_quarter_le {x : E₃} (hx : x ∈ ball 0 1)
    (hx2 : 1 / 4 ≤ x 2) (hnorm : 3 / 4 < ‖x‖ ^ 2) {t : ℝ} (ht : t ∈ Icc (x 2) 1) :
    3 / 8 < (1 / 2) * phiThree x t := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hx_sq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have ht1 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  rcases le_or_gt (1 / 3 : ℝ) (x 2) with hx2_13 | hx2_13
  · refine three_eighths_lt_half_phiThree_of_base_lt hx ht1 ?_
    nlinarith [ht.1]
  rcases lt_or_ge (4 / 9 : ℝ) t with ht_49 | ht_49
  · refine three_eighths_lt_half_phiThree_of_base_lt hx ht1 ?_
    nlinarith
  have hM158 : 1 + ‖x‖ ^ 2 - 2 * x 2 * t < 15 / 8 := by nlinarith [ht.1]
  have hM_pos : 0 < 1 + ‖x‖ ^ 2 - 2 * x 2 * t := by nlinarith [ht.2]
  have htwo_base := two_rpow_neg_half_lt_of_lt_two hM_pos (by linarith)
  refine rotSum_lower_bound_of_pt hx ht1 3 (3 / 8) (by norm_num)
    fun v _ a1 a2 hv _ _ hA1 hB1 hA2 hB2 ha_sum hG1_ge hG2_ge ↦ ?_
  have hv_sq : 23 / 36 < ‖v‖ ^ 2 := by
    have hnorm_v := norm_sq_euclideanDropLast_two_add_sq x
    rw [← hv] at hnorm_v
    nlinarith
  have h1t_ge : 65 / 81 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have ha_gt : 2 < a1 ^ 2 + a2 ^ 2 := by nlinarith
  rcases lt_or_ge (1 : ℝ) (a1 ^ 2) with ha1 | ha1
  · have h1 := sum_rpow_neg_half_gt_of_sq_gt_one hM158 hA1 hB1 ha1; linarith
  · have h2 := sum_rpow_neg_half_gt_of_sq_gt_one hM158 hA2 hB2 (by linarith); linarith

private lemma avg_rpow_neg_half_sym_b1 {M x₂ u vnorm p q : ℝ}
    (hx2_lt : x₂ < 1 / 4) (hu : u ∈ Icc (1 / 2 : ℝ) 1) (hu58 : u < 5 / 8)
    (hv_sq : 11 / 16 < vnorm ^ 2) (hv_nn : 0 ≤ vnorm)
    (hM_eq : M = vnorm ^ 2 + (1 - u ^ 2) + (u - x₂) ^ 2)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hp_sq : 2 * (1 - u ^ 2) * vnorm ^ 2 ≤ p ^ 2) (hq_sq : q ^ 2 ≤ 2 * (1 - u ^ 2) * vnorm ^ 2)
    (h1_near : (M - p) ^ (-(1 / 2 : ℝ)) ≤ 1 / (u - x₂)) :
    (M - p) ^ (-(1 / 2 : ℝ)) + (M + p) ^ (-(1 / 2 : ℝ)) +
      ((M - q) ^ (-(1 / 2 : ℝ)) + (M + q) ^ (-(1 / 2 : ℝ))) ≤
      1 / (u - x₂) + 8 * (89 / 220) := by
  have hv_gt_45 : 4 / 5 < vnorm := by nlinarith only [hv_sq, hv_nn]
  have h1u_ge : 39 / 64 ≤ 1 - u ^ 2 := by nlinarith only [hu.1, hu58]
  have hux_ge : 1 / 4 < u - x₂ := by linarith [hu.1, hx2_lt]
  have hM_ge : 21 / 16 < M := by nlinarith only [hM_eq, hv_sq, h1u_ge, hux_ge]
  have hp_gt : 8 / 9 < p := by nlinarith only [hp0, hp_sq, h1u_ge, hv_sq]
  have hMp_plus : (7 / 5 : ℝ) ^ 2 ≤ M + p := by norm_num; linarith
  have hrp_p : (M + p) ^ (-(1 / 2 : ℝ)) ≤ 5 / 7 := by
    have h := Real.rpow_le_rpow_of_nonpos (by positivity) hMp_plus (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    have hv : ((7 / 5 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 5 / 7 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
    linarith
  rcases le_or_gt q (2 / 3 : ℝ) with hq23 | hq23
  · have hMq_minus : (4 / 5 : ℝ) ^ 2 ≤ M - q := by norm_num; linarith
    have hrp_qm : (M - q) ^ (-(1 / 2 : ℝ)) ≤ 5 / 4 := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hMq_minus
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hv : ((4 / 5 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 5 / 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
      linarith
    have hMq_plus : (9 / 8 : ℝ) ^ 2 ≤ M + q := by norm_num; linarith
    have hrp_qp : (M + q) ^ (-(1 / 2 : ℝ)) ≤ 8 / 9 := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hMq_plus
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hv : ((9 / 8 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 8 / 9 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
      linarith
    linarith [h1_near, hrp_p, hrp_qp, hrp_qm]
  · have hMq_plus : (7 / 5 : ℝ) ^ 2 ≤ M + q := by norm_num; linarith
    have hrp_qp : (M + q) ^ (-(1 / 2 : ℝ)) ≤ 5 / 7 := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hMq_plus
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hv : ((7 / 5 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 5 / 7 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
      linarith
    have hMq_minus : (5 / 9 : ℝ) ^ 2 ≤ M - q := by
      have h1u_le : 1 - u ^ 2 ≤ 3 / 4 := by nlinarith only [hu.1]
      have hux_sq : 1 / 16 ≤ (u - x₂) ^ 2 := by nlinarith only [hux_ge]
      have hq_le : q ≤ (5 / 4 : ℝ) * vnorm := by
        have hsq : q ^ 2 ≤ ((5 / 4 : ℝ) * vnorm) ^ 2 := by nlinarith only [hq_sq, h1u_le, hv_sq]
        nlinarith only [hq0, hv_nn, hsq]
      have h0 : 0 ≤ (vnorm - 4 / 5) * (vnorm - 9 / 20) := mul_nonneg (by linarith) (by linarith)
      norm_num
      nlinarith only [hM_eq, h1u_ge, hux_sq, hq_le, h0]
    have hrp_qm : (M - q) ^ (-(1 / 2 : ℝ)) ≤ 9 / 5 := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hMq_minus
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hv : ((5 / 9 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 9 / 5 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
      linarith
    linarith [h1_near, hrp_p, hrp_qp, hrp_qm]

private lemma avg_rpow_neg_half_sym_b2 {M x₂ u vnorm p q : ℝ}
    (hx2 : 0 ≤ x₂) (hx2_lt : x₂ < 1 / 4) (hu58 : 5 / 8 ≤ u) (hu34 : u < 3 / 4)
    (hv_sq : 11 / 16 < vnorm ^ 2) (hv_nn : 0 ≤ vnorm)
    (hM_eq : M = vnorm ^ 2 + (1 - u ^ 2) + (u - x₂) ^ 2)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hp_sq : 2 * (1 - u ^ 2) * vnorm ^ 2 ≤ p ^ 2) (hq_sq : q ^ 2 ≤ 2 * (1 - u ^ 2) * vnorm ^ 2)
    (h1_near : (M - p) ^ (-(1 / 2 : ℝ)) ≤ 1 / (u - x₂)) :
    (M - p) ^ (-(1 / 2 : ℝ)) + (M + p) ^ (-(1 / 2 : ℝ)) +
      ((M - q) ^ (-(1 / 2 : ℝ)) + (M + q) ^ (-(1 / 2 : ℝ))) ≤
      1 / (u - x₂) + 8 * (64 / 165) := by
  have hv_gt : 829 / 1000 < vnorm := by nlinarith only [hv_sq, hv_nn]
  have h1u_ge : 7 / 16 ≤ 1 - u ^ 2 := by nlinarith only [hu58, hu34]
  have hux_ge : 3 / 8 < u - x₂ := by linarith
  have hM_ge : 81 / 64 < M := by nlinarith only [hM_eq, hv_sq, h1u_ge, hux_ge]
  have hp_gt : 3 / 4 < p := by nlinarith only [hp0, hp_sq, h1u_ge, hv_sq]
  have hMp_plus : (7 / 5 : ℝ) ^ 2 ≤ M + p := by norm_num; linarith
  have hrp_p : (M + p) ^ (-(1 / 2 : ℝ)) ≤ 5 / 7 := by
    have h := Real.rpow_le_rpow_of_nonpos (by positivity) hMp_plus (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    have hv : ((7 / 5 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 5 / 7 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
    linarith
  rcases le_or_gt q (1 / 2 : ℝ) with hq12 | hq12
  · have hMq_minus : (7 / 8 : ℝ) ^ 2 ≤ M - q := by norm_num; linarith
    have hrp_qm : (M - q) ^ (-(1 / 2 : ℝ)) ≤ 8 / 7 := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hMq_minus
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hv : ((7 / 8 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 8 / 7 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
      linarith
    have hMq_plus : (9 / 8 : ℝ) ^ 2 ≤ M + q := by norm_num; linarith
    have hrp_qp : (M + q) ^ (-(1 / 2 : ℝ)) ≤ 8 / 9 := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hMq_plus
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hv : ((9 / 8 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 8 / 9 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
      linarith
    linarith [h1_near, hrp_p, hrp_qp, hrp_qm]
  · have hMq_plus : (5 / 4 : ℝ) ^ 2 ≤ M + q := by norm_num; linarith
    have hrp_qp : (M + q) ^ (-(1 / 2 : ℝ)) ≤ 4 / 5 := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hMq_plus
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hv : ((5 / 4 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 4 / 5 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
      linarith
    have hMq_minus : (13 / 20 : ℝ) ^ 2 ≤ M - q := by
      have h1u_le : 1 - u ^ 2 ≤ 39 / 64 := by nlinarith only [hu58]
      have hq_le : q ≤ (10 / 9 : ℝ) * vnorm := by
        have hsq : q ^ 2 ≤ ((10 / 9 : ℝ) * vnorm) ^ 2 := by nlinarith only [hq_sq, h1u_le, hv_sq]
        nlinarith only [hq0, hv_nn, hsq]
      have h0 : 0 ≤ (vnorm - 829 / 1000) * (vnorm - 10 / 9 + 829 / 1000) :=
        mul_nonneg (by linarith) (by linarith)
      have hrem : 11 / 16 ≤ 1 - u ^ 2 + (u - x₂) ^ 2 := by
        have hid : 1 - u ^ 2 + (u - x₂) ^ 2 = 1 - 2 * u * x₂ + x₂ ^ 2 := by ring
        nlinarith only [hid, hx2, hx2_lt, hu34]
      norm_num
      nlinarith only [hM_eq, hq_le, h0, hrem]
    have hrp_qm : (M - q) ^ (-(1 / 2 : ℝ)) ≤ 20 / 13 := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hMq_minus
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hv : ((13 / 20 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 20 / 13 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
      linarith
    linarith [h1_near, hrp_p, hrp_qp, hrp_qm]

private lemma avg_rpow_neg_half_sym_b3 {M x₂ u vnorm p q : ℝ}
    (hx2 : 0 ≤ x₂) (hx2_lt : x₂ < 1 / 4) (hu34 : 3 / 4 ≤ u) (hu78 : u < 7 / 8)
    (hv_sq : 11 / 16 < vnorm ^ 2) (hv_nn : 0 ≤ vnorm)
    (hM_eq : M = vnorm ^ 2 + (1 - u ^ 2) + (u - x₂) ^ 2)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hp_sq : 2 * (1 - u ^ 2) * vnorm ^ 2 ≤ p ^ 2) (hq_sq : q ^ 2 ≤ 2 * (1 - u ^ 2) * vnorm ^ 2)
    (h1_near : (M - p) ^ (-(1 / 2 : ℝ)) ≤ 1 / (u - x₂)) :
    (M - p) ^ (-(1 / 2 : ℝ)) + (M + p) ^ (-(1 / 2 : ℝ)) +
      ((M - q) ^ (-(1 / 2 : ℝ)) + (M + q) ^ (-(1 / 2 : ℝ))) ≤
      1 / (u - x₂) + 8 * (955 / 2464) := by
  have hv_gt_45 : 4 / 5 < vnorm := by nlinarith only [hv_sq, hv_nn]
  have h1u_ge : 15 / 64 ≤ 1 - u ^ 2 := by nlinarith only [hu34, hu78]
  have hux_ge : 1 / 2 < u - x₂ := by linarith
  have hM_ge : 75 / 64 < M := by nlinarith only [hM_eq, hv_sq, h1u_ge, hux_ge]
  have hp_gt : 56 / 100 < p := by nlinarith only [hp0, hp_sq, h1u_ge, hv_sq]
  have hMp_plus : (13 / 10 : ℝ) ^ 2 ≤ M + p := by norm_num; linarith
  have hrp_p : (M + p) ^ (-(1 / 2 : ℝ)) ≤ 10 / 13 := by
    have h := Real.rpow_le_rpow_of_nonpos (by positivity) hMp_plus (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    have hv : ((13 / 10 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 10 / 13 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
    linarith
  rcases le_or_gt q (3 / 8 : ℝ) with hq38 | hq38
  · have hMq_minus : (7 / 8 : ℝ) ^ 2 ≤ M - q := by norm_num; linarith
    have hrp_qm : (M - q) ^ (-(1 / 2 : ℝ)) ≤ 8 / 7 := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hMq_minus
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hv : ((7 / 8 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 8 / 7 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
      linarith
    have hMq_plus : (16 / 15 : ℝ) ^ 2 ≤ M + q := by norm_num; linarith
    have hrp_qp : (M + q) ^ (-(1 / 2 : ℝ)) ≤ 15 / 16 := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hMq_plus
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hv : ((16 / 15 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 15 / 16 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
      linarith
    linarith [h1_near, hrp_p, hrp_qp, hrp_qm]
  · have hMq_plus : (6 / 5 : ℝ) ^ 2 ≤ M + q := by norm_num; linarith
    have hrp_qp : (M + q) ^ (-(1 / 2 : ℝ)) ≤ 5 / 6 := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hMq_plus
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hv : ((6 / 5 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 5 / 6 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
      linarith
    have hMq_minus : (7 / 10 : ℝ) ^ 2 ≤ M - q := by
      have h1u_le : 1 - u ^ 2 ≤ 7 / 16 := by nlinarith only [hu34]
      have hq_le : q ≤ (15 / 16 : ℝ) * vnorm := by
        have hsq : q ^ 2 ≤ ((15 / 16 : ℝ) * vnorm) ^ 2 := by
          nlinarith only [hq_sq, h1u_le, hv_sq]
        nlinarith only [hq0, hv_nn, hsq]
      have hrem : 5 / 8 ≤ 1 - u ^ 2 + (u - x₂) ^ 2 := by
        have hid : 1 - u ^ 2 + (u - x₂) ^ 2 = 1 - 2 * u * x₂ + x₂ ^ 2 := by ring
        nlinarith only [hid, hx2, hx2_lt, hu78]
      have h0 : 0 ≤ (vnorm - 15 / 32) ^ 2 := sq_nonneg _
      nlinarith only [hM_eq, hq_le, hrem, h0, hv_gt_45]
    have hrp_qm : (M - q) ^ (-(1 / 2 : ℝ)) ≤ 10 / 7 := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hMq_minus
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hv : ((7 / 10 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 10 / 7 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
      linarith
    linarith [h1_near, hrp_p, hrp_qp, hrp_qm]

private lemma avg_rpow_neg_half_sym_b4 {M x₂ u vnorm p q : ℝ}
    (hx2 : 0 ≤ x₂) (hx2_lt : x₂ < 1 / 4) (hu78 : 7 / 8 ≤ u) (hu1 : u ≤ 1)
    (hv_sq : 11 / 16 < vnorm ^ 2) (hv_nn : 0 ≤ vnorm)
    (hM_eq : M = vnorm ^ 2 + (1 - u ^ 2) + (u - x₂) ^ 2)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq_sq : q ^ 2 ≤ 2 * (1 - u ^ 2) * vnorm ^ 2)
    (h1_near : (M - p) ^ (-(1 / 2 : ℝ)) ≤ 1 / (u - x₂)) :
    (M - p) ^ (-(1 / 2 : ℝ)) + (M + p) ^ (-(1 / 2 : ℝ)) +
      ((M - q) ^ (-(1 / 2 : ℝ)) + (M + q) ^ (-(1 / 2 : ℝ))) ≤
      1 / (u - x₂) + 8 * (89 / 224) := by
  have hv_gt_45 : 4 / 5 < vnorm := by nlinarith only [hv_sq, hv_nn]
  have h1u_nn : 0 ≤ 1 - u ^ 2 := by nlinarith only [hu78, hu1]
  have hux_ge : 5 / 8 < u - x₂ := by linarith
  have hM_ge : 69 / 64 < M := by nlinarith only [hM_eq, hv_sq, h1u_nn, hux_ge]
  have hMp_plus : (33 / 32 : ℝ) ^ 2 ≤ M + p := by norm_num; linarith
  have hrp_p : (M + p) ^ (-(1 / 2 : ℝ)) ≤ 32 / 33 := by
    have h := Real.rpow_le_rpow_of_nonpos (by positivity) hMp_plus (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    have hv : ((33 / 32 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 32 / 33 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
    linarith
  rcases le_or_gt q (1 / 4 : ℝ) with hq14 | hq14
  · have hMq_minus : (9 / 10 : ℝ) ^ 2 ≤ M - q := by norm_num; linarith
    have hrp_qm : (M - q) ^ (-(1 / 2 : ℝ)) ≤ 10 / 9 := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hMq_minus
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hv : ((9 / 10 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 10 / 9 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
      linarith
    have hMq_plus : (33 / 32 : ℝ) ^ 2 ≤ M + q := by norm_num; linarith
    have hrp_qp : (M + q) ^ (-(1 / 2 : ℝ)) ≤ 32 / 33 := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hMq_plus
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hv : ((33 / 32 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 32 / 33 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
      linarith
    linarith [h1_near, hrp_p, hrp_qp, hrp_qm]
  · have hMq_plus : (8 / 7 : ℝ) ^ 2 ≤ M + q := by norm_num; linarith
    have hrp_qp : (M + q) ^ (-(1 / 2 : ℝ)) ≤ 7 / 8 := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hMq_plus
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hv : ((8 / 7 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 7 / 8 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
      linarith
    have hMq_minus : (19 / 25 : ℝ) ^ 2 ≤ M - q := by
      have h1u_le : 1 - u ^ 2 ≤ 15 / 64 := by nlinarith only [hu78]
      have hq_le : q ≤ (7 / 10 : ℝ) * vnorm := by
        have hsq : q ^ 2 ≤ ((7 / 10 : ℝ) * vnorm) ^ 2 := by
          nlinarith only [hq_sq, h1u_le, hv_sq]
        nlinarith only [hq0, hv_nn, hsq]
      have hrem : 1 / 2 ≤ 1 - u ^ 2 + (u - x₂) ^ 2 := by
        have hid : 1 - u ^ 2 + (u - x₂) ^ 2 = 1 - 2 * u * x₂ + x₂ ^ 2 := by ring
        nlinarith only [hid, hx2, hx2_lt, hu1]
      have h0 : 0 ≤ (vnorm - 7 / 20) ^ 2 := sq_nonneg _
      nlinarith only [hM_eq, hq_le, hrem, h0, hv_gt_45]
    have hrp_qm : (M - q) ^ (-(1 / 2 : ℝ)) ≤ 25 / 19 := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hMq_minus
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hv : ((19 / 25 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 25 / 19 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
      linarith
    linarith [h1_near, hrp_p, hrp_qp, hrp_qm]

private lemma avg_rpow_neg_half_sym_bound {M x₂ u vnorm p q : ℝ}
    (hx2 : 0 ≤ x₂) (hx2_lt : x₂ < 1 / 4) (hu : u ∈ Icc (1 / 2 : ℝ) 1)
    (hv_sq : 11 / 16 < vnorm ^ 2) (hv_nn : 0 ≤ vnorm)
    (hM_eq : M = vnorm ^ 2 + (1 - u ^ 2) + (u - x₂) ^ 2)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hqp : q ≤ p)
    (hpq : p ^ 2 + q ^ 2 = 4 * (1 - u ^ 2) * vnorm ^ 2)
    (hpmax : p ≤ 2 * Real.sqrt (1 - u ^ 2) * vnorm) :
    (M - p) ^ (-(1 / 2 : ℝ)) + (M + p) ^ (-(1 / 2 : ℝ)) +
      ((M - q) ^ (-(1 / 2 : ℝ)) + (M + q) ^ (-(1 / 2 : ℝ))) ≤
      1 / (u - x₂) +
        8 * (if u < 5 / 8 then 89 / 220
          else if u < 3 / 4 then 64 / 165
          else if u < 7 / 8 then 955 / 2464 else 89 / 224) := by
  have hux_pos : 0 < u - x₂ := by linarith [hu.1]
  have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hsqrt_sq : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u
  have h1_near : (M - p) ^ (-(1 / 2 : ℝ)) ≤ 1 / (u - x₂) := by
    have hMc_ge : (u - x₂) ^ 2 ≤ M - p := by
      have h0 : 0 ≤ (vnorm - Real.sqrt (1 - u ^ 2)) ^ 2 := sq_nonneg _
      nlinarith
    have hrp := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hux_pos) hMc_ge
      (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    have hval : ((u - x₂) ^ 2) ^ (-(1 / 2 : ℝ)) = 1 / (u - x₂) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hux_pos.le]
      norm_num [Real.rpow_neg_one, one_div]
    linarith
  have hp_sq : 2 * (1 - u ^ 2) * vnorm ^ 2 ≤ p ^ 2 := by nlinarith
  have hq_sq : q ^ 2 ≤ 2 * (1 - u ^ 2) * vnorm ^ 2 := by nlinarith
  split_ifs with hu58 hu34 hu78
  · exact avg_rpow_neg_half_sym_b1 hx2_lt hu hu58 hv_sq hv_nn hM_eq hp0 hq0
      hp_sq hq_sq h1_near
  · exact avg_rpow_neg_half_sym_b2 hx2 hx2_lt (not_lt.mp hu58) hu34 hv_sq hv_nn hM_eq hp0 hq0
      hp_sq hq_sq h1_near
  · exact avg_rpow_neg_half_sym_b3 hx2 hx2_lt (not_lt.mp hu34) hu78 hv_sq hv_nn hM_eq hp0 hq0
      hp_sq hq_sq h1_near
  · exact avg_rpow_neg_half_sym_b4 hx2 hx2_lt (not_lt.mp hu78) hu.2 hv_sq hv_nn hM_eq hp0 hq0
      hq_sq h1_near

private lemma half_phiThree_le_avg_bound_of_lt_quarter {x : E₃} (hx : x ∈ ball 0 1)
    (hx2 : 0 ≤ x 2) (hx2_lt : x 2 < 1 / 4) (hnorm : 3 / 4 < ‖x‖ ^ 2)
    {u : ℝ} (hu : u ∈ Icc (1 / 2 : ℝ) 1) :
    (1 / 2) * phiThree x u ≤
      1 / (8 * (u - x 2)) +
        (if u < 5 / 8 then 89 / 220
          else if u < 3 / 4 then 64 / 165
          else if u < 7 / 8 then 955 / 2464 else 89 / 224) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hu1 : u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let S₁ := sphere (0 : E₂) 1
  let μ₂ := TauCeti.Probability.uniformSphereMeasure E₂
  let v := MeasureTheory.euclideanDropLast 2 x
  have hv_sq : 11 / 16 < ‖v‖ ^ 2 := by
    have hnorm_v := norm_sq_euclideanDropLast_two_add_sq x
    dsimp only [v] at hnorm_v ⊢
    nlinarith
  obtain ⟨hA_pos, hB_pos, _, hG_int, hG_rot_int, hphi_eq⟩ :=
    phiThree_eq_quarter_integral_rotSum hx hu1
  set rotS : S₁ → S₁ := Subtype.map rotIso2 fun z hz ↦ by
    change rotIso2 z ∈ sphere (0 : E₂) 1
    rw [mem_sphere_zero_iff_norm, rotIso2.norm_map]
    exact mem_sphere_zero_iff_norm.mp hz
  set G : S₁ → ℝ := fun ζ ↦
    (1 + ‖x‖ ^ 2 - 2 * x 2 * u - 2 * Real.sqrt (1 - u ^ 2) * ⟪v, (ζ : E₂)⟫) ^ (-(1 / 2 : ℝ)) +
    (1 + ‖x‖ ^ 2 - 2 * x 2 * u + 2 * Real.sqrt (1 - u ^ 2) * ⟪v, (ζ : E₂)⟫) ^ (-(1 / 2 : ℝ))
  have hnorm_v := norm_sq_euclideanDropLast_two_add_sq x
  dsimp only [v] at hnorm_v ⊢
  have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hsqrt_sq : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u
  have hM_id : 1 + ‖x‖ ^ 2 - 2 * x 2 * u = ‖v‖ ^ 2 + (1 - u ^ 2) + (u - x 2) ^ 2 := by linarith
  have h4pt : ∀ ζ : S₁,
      G ζ + G (rotS ζ) ≤
        1 / (u - x 2) +
          8 * (if u < 5 / 8 then 89 / 220
            else if u < 3 / 4 then 64 / 165
            else if u < 7 / 8 then 955 / 2464 else 89 / 224) := fun ζ ↦ by
    have hrot_orth : ⟪v, (ζ : E₂)⟫ ^ 2 + ⟪v, rotIso2 (ζ : E₂)⟫ ^ 2 = ‖v‖ ^ 2 :=
      inner_sq_add_rotIso2_sq v ζ
    let a := 2 * Real.sqrt (1 - u ^ 2) * |⟪v, (ζ : E₂)⟫|
    let b := 2 * Real.sqrt (1 - u ^ 2) * |⟪v, rotIso2 (ζ : E₂)⟫|
    let M := ‖v‖ ^ 2 + (1 - u ^ 2) + (u - x 2) ^ 2
    have ha_nn : 0 ≤ a := by positivity
    have hb_nn : 0 ≤ b := by positivity
    have hG1_eq : G ζ = (M - a) ^ (-(1 / 2 : ℝ)) + (M + a) ^ (-(1 / 2 : ℝ)) := by
      dsimp only [G, M, a]; rw [← hM_id]
      rcases le_total 0 ⟪v, (ζ : E₂)⟫ with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0]; ring_nf
    have hG2_eq : G (rotS ζ) = (M - b) ^ (-(1 / 2 : ℝ)) + (M + b) ^ (-(1 / 2 : ℝ)) := by
      dsimp only [G, M, b, rotS, Subtype.map, LinearIsometryEquiv.coe_coe]; rw [← hM_id]
      rcases le_total 0 ⟪v, rotIso2 (ζ : E₂)⟫ with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0]; ring_nf
    have hab_sum : a ^ 2 + b ^ 2 = 4 * (1 - u ^ 2) * ‖v‖ ^ 2 := by
      have hid : a ^ 2 + b ^ 2 = 4 * Real.sqrt (1 - u ^ 2) ^ 2 *
          (⟪v, (ζ : E₂)⟫ ^ 2 + ⟪v, rotIso2 (ζ : E₂)⟫ ^ 2) := by
        dsimp only [a, b]; simp only [mul_pow, sq_abs]; ring
      rw [hid, hsqrt_sq, hrot_orth]
    have hMa_pos : 0 < M - a := by
      dsimp only [M, a]; rw [← hM_id]
      rcases le_total 0 ⟪v, (ζ : E₂)⟫ with h0 | h0
      · rw [abs_of_nonneg h0]; exact hA_pos ζ
      · rw [abs_of_nonpos h0]; linarith [hB_pos ζ]
    have hMb_pos : 0 < M - b := by
      dsimp only [M, b]; rw [← hM_id]
      rcases le_total 0 ⟪v, rotIso2 (ζ : E₂)⟫ with h0 | h0
      · rw [abs_of_nonneg h0]; exact hA_pos (rotS ζ)
      · rw [abs_of_nonpos h0]
        have h1 := hB_pos (rotS ζ)
        dsimp only [rotS, Subtype.map, LinearIsometryEquiv.coe_coe] at h1
        linarith
    have ha_le_max : a ≤ 2 * Real.sqrt (1 - u ^ 2) * ‖v‖ := by
      dsimp only [a]
      have hcs : |⟪v, (ζ : E₂)⟫| ≤ ‖v‖ := by
        simpa only [norm_eq_of_mem_sphere ζ, mul_one] using abs_real_inner_le_norm v (ζ : E₂)
      exact mul_le_mul_of_nonneg_left hcs (by positivity)
    have hb_le_max : b ≤ 2 * Real.sqrt (1 - u ^ 2) * ‖v‖ := by
      dsimp only [b]
      have hcs : |⟪v, rotIso2 (ζ : E₂)⟫| ≤ ‖v‖ := by
        simpa only [rotIso2.norm_map, norm_eq_of_mem_sphere ζ, mul_one] using
          abs_real_inner_le_norm v (rotIso2 (ζ : E₂))
      exact mul_le_mul_of_nonneg_left hcs (by positivity)
    rw [hG1_eq, hG2_eq]
    rcases le_total b a with hba | hab
    · exact avg_rpow_neg_half_sym_bound hx2 hx2_lt hu hv_sq (norm_nonneg v) rfl
        ha_nn hb_nn hba hab_sum ha_le_max
    · have h := avg_rpow_neg_half_sym_bound hx2 hx2_lt hu hv_sq (norm_nonneg v) rfl
        hb_nn ha_nn hab (by linarith) hb_le_max
      linarith
  have hconst : ∫ _ : S₁,
      (1 / (u - x 2) +
        8 * (if u < 5 / 8 then 89 / 220
          else if u < 3 / 4 then 64 / 165
          else if u < 7 / 8 then 955 / 2464 else 89 / 224)) ∂μ₂ =
      1 / (u - x 2) +
        8 * (if u < 5 / 8 then 89 / 220
          else if u < 3 / 4 then 64 / 165
          else if u < 7 / 8 then 955 / 2464 else 89 / 224) := by simp [μ₂, S₁]
  have hint_le : ∫ ζ : S₁, (G ζ + G (rotS ζ)) ∂μ₂ ≤
      1 / (u - x 2) +
        8 * (if u < 5 / 8 then 89 / 220
          else if u < 3 / 4 then 64 / 165
          else if u < 7 / 8 then 955 / 2464 else 89 / 224) := by
    rw [← hconst]
    exact integral_mono (hG_int.add hG_rot_int) (integrable_const _) h4pt
  have hdiv : (1 / 8 : ℝ) * (1 / (u - x 2)) = 1 / (8 * (u - x 2)) := by
    simp only [one_div, mul_inv_rev]; ring
  rw [hphi_eq]
  linarith

/-- Upper bound `(1 / 2) * phiThree x u ≤ 14 / 15` on `[1 / 2, 3 / 4]` when `0 ≤ x 2 < 1 / 4`
and `3 / 4 < ‖x‖ ^ 2`. -/
theorem half_phiThree_le_fourteen_fifteenths_of_lt_quarter {x : E₃} (hx : x ∈ ball 0 1)
    (hx2 : 0 ≤ x 2) (hx2_lt : x 2 < 1 / 4) (hnorm : 3 / 4 < ‖x‖ ^ 2)
    {u : ℝ} (hu : u ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    (1 / 2) * phiThree x u ≤ 14 / 15 := by
  have h1 := half_phiThree_le_avg_bound_of_lt_quarter hx hx2 hx2_lt hnorm
    ⟨hu.1, by linarith [hu.2]⟩
  have hinv : 1 / (8 * (u - x 2)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by linarith) (by linarith [hu.1])
  have hu1 := hu.1; have hu2 := hu.2
  split_ifs at h1 <;> norm_num at * <;> linarith

/-- Upper bound `(1 / 2) * phiThree x u ≤ 3 / 4` on `[3 / 4, 1]` when `0 ≤ x 2 < 1 / 4` and
`3 / 4 < ‖x‖ ^ 2`. -/
theorem half_phiThree_le_three_fourths_of_lt_quarter {x : E₃} (hx : x ∈ ball 0 1)
    (hx2 : 0 ≤ x 2) (hx2_lt : x 2 < 1 / 4) (hnorm : 3 / 4 < ‖x‖ ^ 2)
    {u : ℝ} (hu : u ∈ Icc (3 / 4 : ℝ) 1) :
    (1 / 2) * phiThree x u ≤ 3 / 4 := by
  have h1 := half_phiThree_le_avg_bound_of_lt_quarter hx hx2 hx2_lt hnorm
    ⟨by linarith [hu.1], hu.2⟩
  have hinv : 1 / (8 * (u - x 2)) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by linarith) (by linarith [hu.1])
  have hu1 := hu.1
  split_ifs at h1 <;> norm_num at * <;> linarith

private lemma half_integral_phiThree_sub_le {x : E₃} (hx : x ∈ ball 0 1)
    (hx2 : 0 ≤ x 2) (hx2_lt : x 2 < 1 / 4) (hnorm : 3 / 4 < ‖x‖ ^ 2)
    (c a b c₀ : ℝ) (hxc : x 2 ≤ c) (hc14 : c ≤ 1 / 4) (ha : 1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hc₀ : ∀ u ∈ Ioo a b,
      (if u < 5 / 8 then (89 / 220 : ℝ)
        else if u < 3 / 4 then 64 / 165
        else if u < 7 / 8 then 955 / 2464 else 89 / 224) ≤ c₀) :
    (1 / 2) * ∫ u in a..b, phiThree x u ≤ (1 / (8 * (a - c)) + c₀) * (b - a) := by
  have hphi_int : IntervalIntegrable (phiThree x) volume (-1 : ℝ) 1 :=
    (continuousOn_phiThree hx).intervalIntegrable_of_Icc (by norm_num)
  have hmem_a : a ∈ uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith, hab.trans hb⟩
  have hmem_b : b ∈ uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le (by norm_num)]; exact ⟨by linarith, hb⟩
  have hi1 : IntervalIntegrable (fun u ↦ (1 / 2) * phiThree x u) volume a b :=
    (hphi_int.mono_set (uIcc_subset_uIcc hmem_a hmem_b)).const_mul _
  have hi2 : IntervalIntegrable (fun _ : ℝ ↦ 1 / (8 * (a - c)) + c₀) volume a b :=
    intervalIntegrable_const
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab]
  refine (setIntegral_mono_ae_restrict hi1.1 hi2.1 ?_).trans_eq ?_
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_iff.mpr (by simp : volume {u : ℝ | ¬u ≠ b} = 0)] with u hub hu
    have h1 := half_phiThree_le_avg_bound_of_lt_quarter hx hx2 hx2_lt hnorm
      ⟨by linarith [hu.1], hu.2.trans hb⟩
    have hinv : 1 / (8 * (u - x 2)) ≤ 1 / (8 * (a - c)) :=
      one_div_le_one_div_of_le (by linarith) (by linarith [hu.1])
    have h2 := hc₀ u ⟨hu.1, lt_of_le_of_ne hu.2 hub⟩
    linarith
  · simp [max_eq_left (sub_nonneg.mpr hab)]
    ring

private lemma half_integral_phiThree_half_three_quarters_le {x : E₃} (hx : x ∈ ball 0 1)
    (hx2 : 0 ≤ x 2) (hx2_lt : x 2 < 1 / 4) (hnorm : 3 / 4 < ‖x‖ ^ 2)
    {c : ℝ} (hxc : x 2 ≤ c) (hc14 : c ≤ 1 / 4) :
    (1 / 2) * ∫ u in (1 / 2 : ℝ)..(3 / 4 : ℝ), phiThree x u ≤
      (1 / (8 * (1 / 2 - c)) + 1 / (8 * (17 / 32 - c)) +
       1 / (8 * (9 / 16 - c)) + 1 / (8 * (19 / 32 - c)) +
       1 / (8 * (5 / 8 - c)) + 1 / (8 * (21 / 32 - c)) +
       1 / (8 * (11 / 16 - c)) + 1 / (8 * (23 / 32 - c))) * (1 / 32) +
      (89 / 220 + 64 / 165) * (1 / 8) := by
  have hphi_int : IntervalIntegrable (phiThree x) volume (-1 : ℝ) 1 :=
    (continuousOn_phiThree hx).intervalIntegrable_of_Icc (by norm_num)
  have hm : ∀ a b : ℝ, -1 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (phiThree x) volume a b := fun a b ha hab hb ↦ by
    have ha' : a ∈ uIcc (-1 : ℝ) 1 := by rw [uIcc_of_le (by norm_num)]; exact ⟨ha, hab.trans hb⟩
    have hb' : b ∈ uIcc (-1 : ℝ) 1 := by rw [uIcc_of_le (by norm_num)]; exact ⟨ha.trans hab, hb⟩
    exact hphi_int.mono_set (uIcc_subset_uIcc ha' hb')
  have h1 := half_integral_phiThree_sub_le hx hx2 hx2_lt hnorm c (1 / 2) (17 / 32) (89 / 220) hxc
    hc14 (by norm_num) (by norm_num) (by norm_num) fun u hu ↦ by
      have hu2 := hu.2; split_ifs <;> norm_num at *
  have h2 := half_integral_phiThree_sub_le hx hx2 hx2_lt hnorm c (17 / 32) (9 / 16) (89 / 220) hxc
    hc14 (by norm_num) (by norm_num) (by norm_num) fun u hu ↦ by
      have hu2 := hu.2; split_ifs <;> norm_num at *
  have h3 := half_integral_phiThree_sub_le hx hx2 hx2_lt hnorm c (9 / 16) (19 / 32) (89 / 220) hxc
    hc14 (by norm_num) (by norm_num) (by norm_num) fun u hu ↦ by
      have hu2 := hu.2; split_ifs <;> norm_num at *
  have h4 := half_integral_phiThree_sub_le hx hx2 hx2_lt hnorm c (19 / 32) (5 / 8) (89 / 220) hxc
    hc14 (by norm_num) (by norm_num) (by norm_num) fun u hu ↦ by
      have hu2 := hu.2; split_ifs <;> norm_num at *
  have h5 := half_integral_phiThree_sub_le hx hx2 hx2_lt hnorm c (5 / 8) (21 / 32) (64 / 165) hxc
    hc14 (by norm_num) (by norm_num) (by norm_num) fun u hu ↦ by
      have hu1 := hu.1; have hu2 := hu.2
      split_ifs <;> norm_num at * <;> linarith
  have h6 := half_integral_phiThree_sub_le hx hx2 hx2_lt hnorm c (21 / 32) (11 / 16) (64 / 165) hxc
    hc14 (by norm_num) (by norm_num) (by norm_num) fun u hu ↦ by
      have hu1 := hu.1; have hu2 := hu.2
      split_ifs <;> norm_num at * <;> linarith
  have h7 := half_integral_phiThree_sub_le hx hx2 hx2_lt hnorm c (11 / 16) (23 / 32) (64 / 165) hxc
    hc14 (by norm_num) (by norm_num) (by norm_num) fun u hu ↦ by
      have hu1 := hu.1; have hu2 := hu.2
      split_ifs <;> norm_num at * <;> linarith
  have h8 := half_integral_phiThree_sub_le hx hx2 hx2_lt hnorm c (23 / 32) (3 / 4) (64 / 165) hxc
    hc14 (by norm_num) (by norm_num) (by norm_num) fun u hu ↦ by
      have hu1 := hu.1; have hu2 := hu.2
      split_ifs <;> norm_num at *; linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hm (1 / 2) (23 / 32) (by norm_num) (by norm_num) (by norm_num))
        (hm (23 / 32) (3 / 4) (by norm_num) (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals
        (hm (1 / 2) (11 / 16) (by norm_num) (by norm_num) (by norm_num))
        (hm (11 / 16) (23 / 32) (by norm_num) (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals
        (hm (1 / 2) (21 / 32) (by norm_num) (by norm_num) (by norm_num))
        (hm (21 / 32) (11 / 16) (by norm_num) (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals
        (hm (1 / 2) (5 / 8) (by norm_num) (by norm_num) (by norm_num))
        (hm (5 / 8) (21 / 32) (by norm_num) (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals
        (hm (1 / 2) (19 / 32) (by norm_num) (by norm_num) (by norm_num))
        (hm (19 / 32) (5 / 8) (by norm_num) (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals
        (hm (1 / 2) (9 / 16) (by norm_num) (by norm_num) (by norm_num))
        (hm (9 / 16) (19 / 32) (by norm_num) (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals
        (hm (1 / 2) (17 / 32) (by norm_num) (by norm_num) (by norm_num))
        (hm (17 / 32) (9 / 16) (by norm_num) (by norm_num) (by norm_num))]
  linarith

private lemma half_integral_phiThree_three_quarters_one_le {x : E₃} (hx : x ∈ ball 0 1)
    (hx2 : 0 ≤ x 2) (hx2_lt : x 2 < 1 / 4) (hnorm : 3 / 4 < ‖x‖ ^ 2)
    {c : ℝ} (hxc : x 2 ≤ c) (hc14 : c ≤ 1 / 4) :
    (1 / 2) * ∫ u in (3 / 4 : ℝ)..1, phiThree x u ≤
      (1 / (8 * (3 / 4 - c)) + 1 / (8 * (25 / 32 - c)) +
       1 / (8 * (13 / 16 - c)) + 1 / (8 * (27 / 32 - c)) +
       1 / (8 * (7 / 8 - c)) + 1 / (8 * (29 / 32 - c)) +
       1 / (8 * (15 / 16 - c)) + 1 / (8 * (31 / 32 - c))) * (1 / 32) +
      (955 / 2464 + 89 / 224) * (1 / 8) := by
  have hphi_int : IntervalIntegrable (phiThree x) volume (-1 : ℝ) 1 :=
    (continuousOn_phiThree hx).intervalIntegrable_of_Icc (by norm_num)
  have hm : ∀ a b : ℝ, -1 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (phiThree x) volume a b := fun a b ha hab hb ↦ by
    have ha' : a ∈ uIcc (-1 : ℝ) 1 := by rw [uIcc_of_le (by norm_num)]; exact ⟨ha, hab.trans hb⟩
    have hb' : b ∈ uIcc (-1 : ℝ) 1 := by rw [uIcc_of_le (by norm_num)]; exact ⟨ha.trans hab, hb⟩
    exact hphi_int.mono_set (uIcc_subset_uIcc ha' hb')
  have h9 := half_integral_phiThree_sub_le hx hx2 hx2_lt hnorm c (3 / 4) (25 / 32) (955 / 2464) hxc
    hc14 (by norm_num) (by norm_num) (by norm_num) fun u hu ↦ by
      have hu1 := hu.1; have hu2 := hu.2
      split_ifs <;> norm_num at * <;> linarith
  have h10 := half_integral_phiThree_sub_le hx hx2 hx2_lt hnorm c (25 / 32) (13 / 16) (955 / 2464)
    hxc hc14 (by norm_num) (by norm_num) (by norm_num) fun u hu ↦ by
      have hu1 := hu.1; have hu2 := hu.2
      split_ifs <;> norm_num at * <;> linarith
  have h11 := half_integral_phiThree_sub_le hx hx2 hx2_lt hnorm c (13 / 16) (27 / 32) (955 / 2464)
    hxc hc14 (by norm_num) (by norm_num) (by norm_num) fun u hu ↦ by
      have hu1 := hu.1; have hu2 := hu.2
      split_ifs <;> norm_num at * <;> linarith
  have h12 := half_integral_phiThree_sub_le hx hx2 hx2_lt hnorm c (27 / 32) (7 / 8) (955 / 2464) hxc
    hc14 (by norm_num) (by norm_num) (by norm_num) fun u hu ↦ by
      have hu1 := hu.1; have hu2 := hu.2
      split_ifs <;> norm_num at * <;> linarith
  have h13 := half_integral_phiThree_sub_le hx hx2 hx2_lt hnorm c (7 / 8) (29 / 32) (89 / 224) hxc
    hc14 (by norm_num) (by norm_num) (by norm_num) fun u hu ↦ by
      have hu1 := hu.1; split_ifs <;> norm_num at *; linarith
  have h14 := half_integral_phiThree_sub_le hx hx2 hx2_lt hnorm c (29 / 32) (15 / 16) (89 / 224) hxc
    hc14 (by norm_num) (by norm_num) (by norm_num) fun u hu ↦ by
      have hu1 := hu.1; split_ifs <;> norm_num at *; linarith
  have h15 := half_integral_phiThree_sub_le hx hx2 hx2_lt hnorm c (15 / 16) (31 / 32) (89 / 224) hxc
    hc14 (by norm_num) (by norm_num) (by norm_num) fun u hu ↦ by
      have hu1 := hu.1; split_ifs <;> norm_num at *; linarith
  have h16 := half_integral_phiThree_sub_le hx hx2 hx2_lt hnorm c (31 / 32) 1 (89 / 224) hxc
    hc14 (by norm_num) (by norm_num) (by norm_num) fun u hu ↦ by
      have hu1 := hu.1; split_ifs <;> norm_num at *; linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hm (3 / 4) (31 / 32) (by norm_num) (by norm_num) (by norm_num))
        (hm (31 / 32) 1 (by norm_num) (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals
        (hm (3 / 4) (15 / 16) (by norm_num) (by norm_num) (by norm_num))
        (hm (15 / 16) (31 / 32) (by norm_num) (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals
        (hm (3 / 4) (29 / 32) (by norm_num) (by norm_num) (by norm_num))
        (hm (29 / 32) (15 / 16) (by norm_num) (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals
        (hm (3 / 4) (7 / 8) (by norm_num) (by norm_num) (by norm_num))
        (hm (7 / 8) (29 / 32) (by norm_num) (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals
        (hm (3 / 4) (27 / 32) (by norm_num) (by norm_num) (by norm_num))
        (hm (27 / 32) (7 / 8) (by norm_num) (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals
        (hm (3 / 4) (13 / 16) (by norm_num) (by norm_num) (by norm_num))
        (hm (13 / 16) (27 / 32) (by norm_num) (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals
        (hm (3 / 4) (25 / 32) (by norm_num) (by norm_num) (by norm_num))
        (hm (25 / 32) (13 / 16) (by norm_num) (by norm_num) (by norm_num))]
  linarith

private lemma half_integral_phiThree_half_one_le {x : E₃} (hx : x ∈ ball 0 1)
    (hx2 : 0 ≤ x 2) (hx2_lt : x 2 < 1 / 4) (hnorm : 3 / 4 < ‖x‖ ^ 2)
    {c : ℝ} (hxc : x 2 ≤ c) (hc14 : c ≤ 1 / 4) :
    (1 / 2) * ∫ u in (1 / 2 : ℝ)..1, phiThree x u ≤
      (1 / (8 * (1 / 2 - c)) + 1 / (8 * (17 / 32 - c)) +
       1 / (8 * (9 / 16 - c)) + 1 / (8 * (19 / 32 - c)) +
       1 / (8 * (5 / 8 - c)) + 1 / (8 * (21 / 32 - c)) +
       1 / (8 * (11 / 16 - c)) + 1 / (8 * (23 / 32 - c)) +
       1 / (8 * (3 / 4 - c)) + 1 / (8 * (25 / 32 - c)) +
       1 / (8 * (13 / 16 - c)) + 1 / (8 * (27 / 32 - c)) +
       1 / (8 * (7 / 8 - c)) + 1 / (8 * (29 / 32 - c)) +
       1 / (8 * (15 / 16 - c)) + 1 / (8 * (31 / 32 - c))) * (1 / 32) +
      (89 / 220 + 64 / 165 + 955 / 2464 + 89 / 224) * (1 / 8) := by
  have hphi_int : IntervalIntegrable (phiThree x) volume (-1 : ℝ) 1 :=
    (continuousOn_phiThree hx).intervalIntegrable_of_Icc (by norm_num)
  have hmem : (3 / 4 : ℝ) ∈ uIcc (1 / 2 : ℝ) 1 := by
    rw [uIcc_of_le (by norm_num)]; constructor <;> norm_num
  have hmem_12 : (1 / 2 : ℝ) ∈ uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le (by norm_num)]; constructor <;> norm_num
  have hsub : IntervalIntegrable (phiThree x) volume (1 / 2 : ℝ) 1 :=
    hphi_int.mono_set (uIcc_subset_uIcc_right hmem_12)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hsub.mono_set (uIcc_subset_uIcc_left hmem))
    (hsub.mono_set (uIcc_subset_uIcc_right hmem))
  have hl := half_integral_phiThree_half_three_quarters_le hx hx2 hx2_lt hnorm hxc hc14
  have hr := half_integral_phiThree_three_quarters_one_le hx hx2 hx2_lt hnorm hxc hc14
  linarith

/-- Lower bound `(11 - 2 * x 2) / 16 + 1 / 320 < (1 / 2) * ∫ s in (-1)..(1 / 2), phiThree x s` when
`0 ≤ x 2 < 1 / 4` and `3 / 4 < ‖x‖ ^ 2`. -/
theorem half_lt_P_half_of_lt_quarter {x : E₃} (hx : x ∈ ball 0 1)
    (hx2 : 0 ≤ x 2) (hx2_lt : x 2 < 1 / 4) (hnorm : 3 / 4 < ‖x‖ ^ 2) :
    (11 - 2 * x 2) / 16 + 1 / 320 < (1 / 2) * ∫ s in (-1 : ℝ)..(1 / 2 : ℝ), phiThree x s := by
  have hphi_int : IntervalIntegrable (phiThree x) volume (-1 : ℝ) 1 :=
    (continuousOn_phiThree hx).intervalIntegrable_of_Icc (by norm_num)
  obtain ⟨hmass, _⟩ := integral_phiThree_mass_and_moment hx
  have hsplit_half : 1 - (1 / 2) * ∫ s in (-1 : ℝ)..(1 / 2 : ℝ), phiThree x s =
      (1 / 2) * ∫ s in (1 / 2 : ℝ)..1, phiThree x s := by
    have hmem : (1 / 2 : ℝ) ∈ uIcc (-1 : ℝ) 1 := by
      rw [uIcc_of_le (by norm_num)]; constructor <;> norm_num
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hphi_int.mono_set (uIcc_subset_uIcc_left hmem))
      (hphi_int.mono_set (uIcc_subset_uIcc_right hmem))
    linarith
  have h1mP : 1 - (1 / 2) * ∫ s in (-1 : ℝ)..(1 / 2 : ℝ), phiThree x s <
      (5 + 2 * x 2) / 16 - 1 / 320 := by
    rcases lt_or_ge (x 2) (1 / 8 : ℝ) with hx18 | hx18
    · have hu := half_integral_phiThree_half_one_le hx hx2 hx2_lt hnorm hx18.le (by norm_num)
      rw [hsplit_half]; linarith
    · rcases lt_or_ge (x 2) (3 / 16 : ℝ) with hx316 | hx316
      · have hu := half_integral_phiThree_half_one_le hx hx2 hx2_lt hnorm hx316.le (by norm_num)
        rw [hsplit_half]; linarith
      · rcases lt_or_ge (x 2) (7 / 32 : ℝ) with hx732 | hx732
        · have hu := half_integral_phiThree_half_one_le hx hx2 hx2_lt hnorm hx732.le (by norm_num)
          rw [hsplit_half]; linarith
        · rcases lt_or_ge (x 2) (15 / 64 : ℝ) with hx1564 | hx1564
          · have hu := half_integral_phiThree_half_one_le hx hx2 hx2_lt hnorm hx1564.le
              (by norm_num)
            rw [hsplit_half]; linarith
          · rcases lt_or_ge (x 2) (31 / 128 : ℝ) with hx31128 | hx31128
            · have hu := half_integral_phiThree_half_one_le hx hx2 hx2_lt hnorm hx31128.le
                (by norm_num)
              rw [hsplit_half]; linarith
            · rcases lt_or_ge (x 2) (63 / 256 : ℝ) with hx63256 | hx63256
              · have hu := half_integral_phiThree_half_one_le hx hx2 hx2_lt hnorm hx63256.le
                  (by norm_num)
                rw [hsplit_half]; linarith
              · have hu := half_integral_phiThree_half_one_le hx hx2 hx2_lt hnorm hx2_lt.le le_rfl
                rw [hsplit_half]; linarith
  linarith

/-- Lower bound `23 / 64 < (1 / 2) * phiThree x t` on `[1 / 2, 7 / 10]` when `0 ≤ x 2 < 1 / 4`
and `3 / 4 < ‖x‖ ^ 2`. -/
theorem half_phiThree_gt_twenty_three_sixty_fourths_of_lt_quarter {x : E₃} (hx : x ∈ ball 0 1)
    (hx2 : 0 ≤ x 2) (hx2_lt : x 2 < 1 / 4) (hnorm : 3 / 4 < ‖x‖ ^ 2)
    {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) (7 / 10)) :
    23 / 64 < (1 / 2) * phiThree x t := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hx_sq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have ht1 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht_nn : 0 ≤ t := by linarith [ht.1]
  have hxt_nn : 0 ≤ x 2 * t := mul_nonneg hx2 ht_nn
  have hM2 : 1 + ‖x‖ ^ 2 - 2 * x 2 * t < 2 := by linarith
  have hM_pos : 0 < 1 + ‖x‖ ^ 2 - 2 * x 2 * t := by nlinarith [ht.2]
  have htwo_base := two_rpow_neg_half_lt_of_lt_two hM_pos hM2
  refine rotSum_lower_bound_of_pt hx ht1 (23 / 8) (23 / 64) (by norm_num)
    fun v _ a1 a2 hv _ _ hA1 hB1 hA2 hB2 ha_sum hG1_ge hG2_ge ↦ ?_
  have hv_sq : 11 / 16 < ‖v‖ ^ 2 := by
    have hnorm_v := norm_sq_euclideanDropLast_two_add_sq x
    rw [← hv] at hnorm_v
    nlinarith
  have h1t_ge : 51 / 100 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have ha_gt : 11 / 8 < a1 ^ 2 + a2 ^ 2 := by nlinarith
  rcases lt_or_ge (11 / 16 : ℝ) (a1 ^ 2) with ha1 | ha1
  · have h1 := sum_rpow_neg_half_gt_of_sq_gt_med hM2 hA1 hB1 ha1; linarith
  · have h2 := sum_rpow_neg_half_gt_of_sq_gt_med hM2 hA2 hB2 (by linarith); linarith

end SliceKernelBounds

end Papers.arxiv_2111_02618
