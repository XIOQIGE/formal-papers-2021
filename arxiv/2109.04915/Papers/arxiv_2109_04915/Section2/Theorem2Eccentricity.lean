module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel van den Berg, Andrea Malchiodi, "On
   some variational problems involving capacity, torsional rigidity, perimeter and measure",
   arXiv:2109.04915 (v2), https://arxiv.org/abs/2109.04915, DOI:
   https://doi.org/10.1515/acv-2021-0076. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04915.Section2.Theorem2

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2, Part 3: Eccentricity Bound for `G` on Ellipsoids (`arXiv:2109.04915v2`)

Formalizes Theorem 2(iii) (`the2_iii_ellipsoid_eccentricity`, `(e33)`), bounding `G(E(a))` in terms
of the ellipsoid eccentricity `ellipsoidEccentricity a` for `d ≥ 4`.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2109_04915

public section

noncomputable section

/-! ### Eccentricity Estimate: Theorem 2(iii) -/

private lemma integrableOn_shifted_ellipsoid_rpow {k : ℕ} (hk : 3 ≤ k) {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun t : ℝ ↦ (1 + v * t) ^ (-(k : ℝ) / 2)) (Set.Ioi 0) := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  let m : ℝ := min v 1
  have hm : 0 < m := lt_min hv zero_lt_one
  refine ((MeasureTheory.integrableOn_ellipsoidCapacity hk
    (fun _ : Fin k ↦ zero_lt_one)).const_mul (m ^ (-(k : ℝ) / 2))).mono'
    (Measurable.aestronglyMeasurable
      ((measurable_const.add (measurable_const.mul measurable_id)).pow_const _)).restrict ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_
  have ht1 : 0 < 1 + t := add_pos zero_lt_one ht
  have hvt1 : 0 < 1 + v * t := add_pos zero_lt_one (mul_pos hv ht)
  have hcmp : m * (1 + t) ≤ 1 + v * t := by
    have : m ≤ 1 := min_le_right _ _; have : m ≤ v := min_le_left _ _; nlinarith
  have hpow : (1 + v * t) ^ (-(k : ℝ) / 2) ≤ m ^ (-(k : ℝ) / 2) * (1 + t) ^ (-(k : ℝ) / 2) := by
    rw [← Real.mul_rpow hm.le ht1.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hm ht1) hcmp (by linarith)
  have hprod : (∏ _i : Fin k, ((1 : ℝ) ^ 2 + t)) ^ (-(1 / 2 : ℝ)) =
      (1 + t) ^ (-(k : ℝ) / 2) := by
    simp only [one_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast, ← Real.rpow_mul ht1.le]
    congr 1; ring
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hvt1.le _), hprod]
  exact hpow

private lemma integral_Ioi_scaled_error_eq {u C : ℝ} (hu : 0 < u) (hC : 1 ≤ C) :
    ∫ t in Set.Ioi (0 : ℝ), u * (1 + u * t) ^ (-(3 / 2 : ℝ)) *
        (1 + C * u * t) ^ (-(1 / 2 : ℝ)) = 2 / (1 + Real.sqrt C) := by
  let v : ℝ := C * u
  have hv : 0 < v := mul_pos (by linarith) hu
  have h_int : IntegrableOn (fun t : ℝ ↦
      u * (1 + u * t) ^ (-(3 / 2 : ℝ)) * (1 + v * t) ^ (-(1 / 2 : ℝ))) (Set.Ioi 0) := by
    refine ((integrableOn_shifted_ellipsoid_rpow (k := 3) le_rfl hu).const_mul u).mono'
      (Measurable.aestronglyMeasurable ((measurable_const.mul ((measurable_const.add
        (measurable_const.mul measurable_id)).pow_const _)).mul ((measurable_const.add
        (measurable_const.mul measurable_id)).pow_const _))).restrict ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_
    have hut : 0 < 1 + u * t := add_pos zero_lt_one (mul_pos hu ht)
    have hvt : 0 < 1 + v * t := add_pos zero_lt_one (mul_pos hv ht)
    have h1 : (1 + v * t) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [mul_nonneg hv.le ht.le]) (by norm_num)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hu.le (Real.rpow_nonneg hut.le _))
      (Real.rpow_nonneg hvt.le _))]
    calc u * (1 + u * t) ^ (-(3 / 2 : ℝ)) * (1 + v * t) ^ (-(1 / 2 : ℝ))
        ≤ u * (1 + u * t) ^ (-(3 / 2 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hu.le (Real.rpow_nonneg hut.le _))
      _ = u * (1 + u * t) ^ (-((3 : ℕ) : ℝ) / 2) := by norm_num
  rcases eq_or_lt_of_le hC with rfl | hC_gt
  · let F : ℝ → ℝ := fun t ↦ -(1 + u * t) ^ (-1 : ℝ)
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt F (u * (1 + u * t) ^ (-(3 / 2 : ℝ)) * (1 + 1 * u * t) ^ (-(1 / 2 : ℝ))) t :=
      fun t (ht : 0 ≤ t) ↦ by
        have ht1 : 0 < 1 + u * t := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hu.le ht)
        have hlin : HasDerivAt (fun s ↦ 1 + u * s) u t := by
          simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul u).const_add 1
        refine (((Real.hasDerivAt_rpow_const (Or.inl ht1.ne')).comp t hlin).neg).congr_deriv ?_
        rw [one_mul, mul_assoc u, ← Real.rpow_add ht1, show -(3 / 2 : ℝ) + -(1 / 2) = -1 - 1 by
          norm_num]; ring
    have htend : Tendsto F atTop (𝓝 0) := by
      have ht0 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp
        ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop (tendsto_id.const_mul_atTop hu))
      simpa [F, Function.comp_def] using ht0.neg
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv h_int htend]
    simp [F]; norm_num
  · let F : ℝ → ℝ := fun t ↦ (2 / (C - 1)) * Real.sqrt ((1 + v * t) / (1 + u * t))
    have hC1 : 0 < C - 1 := sub_pos.2 hC_gt
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt F (u * (1 + u * t) ^ (-(3 / 2 : ℝ)) * (1 + v * t) ^ (-(1 / 2 : ℝ))) t :=
      fun t (ht : 0 ≤ t) ↦ by
        have ht1 : 0 < 1 + u * t := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hu.le ht)
        have hvt1 : 0 < 1 + v * t := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hv.le ht)
        have hu' : HasDerivAt (fun x ↦ (1 + v * x) / (1 + u * x))
            ((u * (C - 1)) / (1 + u * t) ^ 2) t := by
          have h := (((hasDerivAt_id t).const_mul v).const_add 1).div
            (((hasDerivAt_id t).const_mul u).const_add 1) ht1.ne'
          refine h.congr_deriv ?_; simp only [id_eq, mul_one, v]; ring
        have hsq := hu'.sqrt (div_pos hvt1 ht1).ne'
        refine (hsq.const_mul (2 / (C - 1))).congr_deriv ?_
        rw [Real.sqrt_div hvt1.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        have h_pow : u * (1 + u * t) ^ (1 / 2 : ℝ) /
            ((1 + v * t) ^ (1 / 2 : ℝ) * (1 + u * t) ^ 2) =
            u * (1 + u * t) ^ (-(3 / 2 : ℝ)) * (1 + v * t) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hvt1.le, Real.rpow_neg ht1.le,
            show (1 + u * t) ^ (3 / 2 : ℝ) = (1 + u * t) ^ (2 : ℝ) / (1 + u * t) ^ (1 / 2 : ℝ) by
              rw [← Real.rpow_sub ht1]; congr 1; norm_num,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have h1 : (1 + v * t) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hvt1 _).ne'
          have h2 : (1 + u * t) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht1 _).ne'
          field_simp [h1, h2, ht1.ne']
        calc (2 / (C - 1)) * (((u * (C - 1)) / (1 + u * t) ^ 2) /
                (2 * ((1 + v * t) ^ (1 / 2 : ℝ) / (1 + u * t) ^ (1 / 2 : ℝ))))
            = u * (1 + u * t) ^ (1 / 2 : ℝ) /
                ((1 + v * t) ^ (1 / 2 : ℝ) * (1 + u * t) ^ 2) := by
              field_simp [hC1.ne', ht1.ne', (Real.rpow_pos_of_pos hvt1 _).ne',
                (Real.rpow_pos_of_pos ht1 _).ne']
          _ = _ := h_pow
    have htend : Tendsto F atTop (𝓝 ((2 / (C - 1)) * Real.sqrt C)) := by
      have hdiv : Tendsto (fun t : ℝ ↦ (1 + v * t) / (1 + u * t)) atTop (𝓝 C) := by
        have hrew : ∀ᶠ t in atTop, (1 + v * t) / (1 + u * t) = (t⁻¹ + v) / (t⁻¹ + u) := by
          filter_upwards [eventually_gt_atTop 0] with t ht; field_simp [ht.ne']
        have ht_inv : Tendsto (fun t : ℝ ↦ (t⁻¹ + v) / (t⁻¹ + u)) atTop (𝓝 ((0 + v) / (0 + u))) :=
          (tendsto_inv_atTop_zero.add tendsto_const_nhds).div
            (tendsto_inv_atTop_zero.add tendsto_const_nhds) (by linarith)
        rw [zero_add, zero_add, show v / u = C by dsimp only [v]; field_simp [hu.ne']] at ht_inv
        exact ht_inv.congr' (hrew.mono fun _ h ↦ h.symm)
      exact tendsto_const_nhds.mul hdiv.sqrt
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv h_int htend]
    simp only [F, mul_zero, add_zero, div_one, Real.sqrt_one, mul_one]
    have hsq_c : (Real.sqrt C - 1) * (Real.sqrt C + 1) = C - 1 := by
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ C)]
    have hne1 : Real.sqrt C + 1 ≠ 0 := by linarith [Real.sqrt_nonneg C]
    have hne_s1 : Real.sqrt C - 1 ≠ 0 := by
      have h1 : 1 < Real.sqrt C := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hC_gt
      linarith
    rw [← hsq_c]
    field_simp [hne1, hne_s1]
    ring

private lemma integral_Ioi_scaled_eccentricity_lb {d : ℕ} (hd : 4 ≤ d) {u C : ℝ}
    (hu : 0 < u) (hC : 1 ≤ C) :
    (2 : ℝ) / ((d : ℝ) - 3) * (1 - (1 + Real.sqrt C)⁻¹) ≤
      ∫ t in Set.Ioi (0 : ℝ), (C * u) * (1 + u * t) ^ (-(1 / 2 : ℝ)) *
        (1 + C * u * t) ^ ((1 - (d : ℝ)) / 2) := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  let v : ℝ := C * u
  have hv : 0 < v := mul_pos (by linarith) hu
  have hint_main : IntegrableOn (fun t : ℝ ↦
      v * (1 + u * t) ^ (-(1 / 2 : ℝ)) * (1 + v * t) ^ ((1 - (d : ℝ)) / 2)) (Set.Ioi 0) := by
    refine ((integrableOn_shifted_ellipsoid_rpow (k := d - 1) (by omega) hv).const_mul v).mono'
      (Measurable.aestronglyMeasurable ((measurable_const.mul ((measurable_const.add
        (measurable_const.mul measurable_id)).pow_const _)).mul ((measurable_const.add
        (measurable_const.mul measurable_id)).pow_const _))).restrict ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_
    have hut : 0 < 1 + u * t := add_pos zero_lt_one (mul_pos hu ht)
    have hvt : 0 < 1 + v * t := add_pos zero_lt_one (mul_pos hv ht)
    have h1 : (1 + u * t) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [mul_nonneg hu.le ht.le]) (by norm_num)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hv.le (Real.rpow_nonneg hut.le _))
      (Real.rpow_nonneg hvt.le _))]
    calc v * (1 + u * t) ^ (-(1 / 2 : ℝ)) * (1 + v * t) ^ ((1 - (d : ℝ)) / 2)
        ≤ v * 1 * (1 + v * t) ^ ((1 - (d : ℝ)) / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hv.le)
            (Real.rpow_nonneg hvt.le _)
      _ = v * (1 + v * t) ^ (-((d - 1 : ℕ) : ℝ) / 2) := by
          rw [mul_one, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          congr 2; ring
  have hint_err_aux : IntegrableOn (fun t : ℝ ↦
      u * (1 + u * t) ^ (-(3 / 2 : ℝ)) * (1 + v * t) ^ (-(1 / 2 : ℝ))) (Set.Ioi 0) := by
    refine ((integrableOn_shifted_ellipsoid_rpow (k := 3) le_rfl hu).const_mul u).mono'
      (Measurable.aestronglyMeasurable ((measurable_const.mul ((measurable_const.add
        (measurable_const.mul measurable_id)).pow_const _)).mul ((measurable_const.add
        (measurable_const.mul measurable_id)).pow_const _))).restrict ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_
    have hut : 0 < 1 + u * t := add_pos zero_lt_one (mul_pos hu ht)
    have hvt : 0 < 1 + v * t := add_pos zero_lt_one (mul_pos hv ht)
    have h1 : (1 + v * t) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [mul_nonneg hv.le ht.le]) (by norm_num)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hu.le (Real.rpow_nonneg hut.le _))
      (Real.rpow_nonneg hvt.le _))]
    calc u * (1 + u * t) ^ (-(3 / 2 : ℝ)) * (1 + v * t) ^ (-(1 / 2 : ℝ))
        ≤ u * (1 + u * t) ^ (-(3 / 2 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hu.le (Real.rpow_nonneg hut.le _))
      _ = u * (1 + u * t) ^ (-((3 : ℕ) : ℝ) / 2) := by norm_num
  let g : ℝ → ℝ := fun t ↦ -(2 / ((d : ℝ) - 3)) *
    ((1 + u * t) ^ (-(1 / 2 : ℝ)) * (1 + v * t) ^ ((3 - (d : ℝ)) / 2))
  let hderiv_fn : ℝ → ℝ := fun t ↦
    v * (1 + u * t) ^ (-(1 / 2 : ℝ)) * (1 + v * t) ^ ((1 - (d : ℝ)) / 2) +
      ((d : ℝ) - 3)⁻¹ * (u * (1 + u * t) ^ (-(3 / 2 : ℝ)) *
        (1 + v * t) ^ ((3 - (d : ℝ)) / 2))
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (hderiv_fn t) t := fun t (ht : 0 ≤ t) ↦ by
    have hut : 0 < 1 + u * t := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hu.le ht)
    have hvt : 0 < 1 + v * t := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hv.le ht)
    have hd1 : HasDerivAt (fun x ↦ (1 + u * x) ^ (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * (1 + u * t) ^ (-(3 / 2 : ℝ)) * u) t := by
      have h := ((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hut.ne')).comp t
        (((hasDerivAt_id t).const_mul u).const_add 1))
      refine h.congr_deriv ?_; simp only [mul_one, show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by
        norm_num]
    have hd2 : HasDerivAt (fun x ↦ (1 + v * x) ^ ((3 - (d : ℝ)) / 2))
        (((3 - (d : ℝ)) / 2) * (1 + v * t) ^ ((1 - (d : ℝ)) / 2) * v) t := by
      have h := ((Real.hasDerivAt_rpow_const (p := (3 - (d : ℝ)) / 2) (Or.inl hvt.ne')).comp t
        (((hasDerivAt_id t).const_mul v).const_add 1))
      refine h.congr_deriv ?_; simp only [mul_one,
        show (3 - (d : ℝ)) / 2 - 1 = (1 - (d : ℝ)) / 2 by ring]
    refine ((hd1.mul hd2).const_mul (-(2 / ((d : ℝ) - 3)))).congr_deriv ?_
    dsimp only [hderiv_fn]
    field_simp [(by linarith : (d : ℝ) - 3 ≠ 0)]; ring
  have h_err_pt : ∀ t ∈ Set.Ioi (0 : ℝ),
      ((d : ℝ) - 3)⁻¹ * (u * (1 + u * t) ^ (-(3 / 2 : ℝ)) * (1 + v * t) ^ ((3 - (d : ℝ)) / 2)) ≤
        ((d : ℝ) - 3)⁻¹ * (u * (1 + u * t) ^ (-(3 / 2 : ℝ)) * (1 + v * t) ^ (-(1 / 2 : ℝ))) :=
    fun t (ht : 0 < t) ↦ by
      have hut : 0 < 1 + u * t := add_pos zero_lt_one (mul_pos hu ht)
      have h1vt : 1 ≤ 1 + v * t := by linarith [mul_nonneg hv.le ht.le]
      have hpow : (1 + v * t) ^ ((3 - (d : ℝ)) / 2) ≤ (1 + v * t) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le h1vt (by linarith)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpow (mul_nonneg hu.le (Real.rpow_nonneg hut.le _)))
        (inv_nonneg.2 (by linarith))
  have hint_err : IntegrableOn (fun t : ℝ ↦
      ((d : ℝ) - 3)⁻¹ * (u * (1 + u * t) ^ (-(3 / 2 : ℝ)) * (1 + v * t) ^ ((3 - (d : ℝ)) / 2)))
      (Set.Ioi 0) := by
    refine (hint_err_aux.const_mul ((d : ℝ) - 3)⁻¹).mono'
      (Measurable.aestronglyMeasurable (measurable_const.mul ((measurable_const.mul
        ((measurable_const.add (measurable_const.mul measurable_id)).pow_const _)).mul
        ((measurable_const.add (measurable_const.mul measurable_id)).pow_const _)))).restrict ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_
    have hut : 0 < 1 + u * t := add_pos zero_lt_one (mul_pos hu ht)
    have hvt : 0 < 1 + v * t := add_pos zero_lt_one (mul_pos hv ht)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (by linarith))
      (mul_nonneg (mul_nonneg hu.le (Real.rpow_nonneg hut.le _)) (Real.rpow_nonneg hvt.le _)))]
    exact h_err_pt t ht
  have htend : Tendsto g atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ (1 + v * t) ^ ((3 - (d : ℝ)) / 2)) atTop (𝓝 0) := by
      have ht := (tendsto_rpow_neg_atTop (by linarith : 0 < ((d : ℝ) - 3) / 2)).comp
        ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop (tendsto_id.const_mul_atTop hv))
      simpa [Function.comp_def, show -(((d : ℝ) - 3) / 2) = (3 - (d : ℝ)) / 2 by ring] using ht
    have h_bdd : Tendsto (fun t : ℝ ↦ (1 + u * t) ^ (-(1 / 2 : ℝ)) *
        (1 + v * t) ^ ((3 - (d : ℝ)) / 2)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (eventually_ge_atTop 0 |>.mono fun t (ht : 0 ≤ t) ↦
          mul_nonneg (Real.rpow_nonneg (add_pos_of_pos_of_nonneg zero_lt_one
            (mul_nonneg hu.le ht)).le _)
            (Real.rpow_nonneg (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hv.le ht)).le _))
        (eventually_ge_atTop 0 |>.mono fun t (ht : 0 ≤ t) ↦ ?_)
      have h1 : (1 + u * t) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [mul_nonneg hu.le ht]) (by norm_num)
      exact mul_le_of_le_one_left (Real.rpow_nonneg
        (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hv.le ht)).le _) h1
    simpa [g, mul_zero] using h_bdd.const_mul (-(2 / ((d : ℝ) - 3)))
  have heval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (hint_main.add hint_err) htend
  simp only [g, mul_zero, add_zero, Real.one_rpow, mul_one, zero_sub, neg_neg] at heval
  rw [MeasureTheory.integral_add hint_main hint_err] at heval
  have herr_le : ∫ t in Set.Ioi (0 : ℝ), ((d : ℝ) - 3)⁻¹ *
      (u * (1 + u * t) ^ (-(3 / 2 : ℝ)) * (1 + v * t) ^ ((3 - (d : ℝ)) / 2)) ≤
      ((d : ℝ) - 3)⁻¹ * (2 / (1 + Real.sqrt C)) := by
    calc ∫ t in Set.Ioi (0 : ℝ), ((d : ℝ) - 3)⁻¹ *
            (u * (1 + u * t) ^ (-(3 / 2 : ℝ)) * (1 + v * t) ^ ((3 - (d : ℝ)) / 2))
        ≤ ∫ t in Set.Ioi (0 : ℝ), ((d : ℝ) - 3)⁻¹ *
            (u * (1 + u * t) ^ (-(3 / 2 : ℝ)) * (1 + v * t) ^ (-(1 / 2 : ℝ))) :=
          MeasureTheory.setIntegral_mono_on hint_err (hint_err_aux.const_mul ((d : ℝ) - 3)⁻¹)
            measurableSet_Ioi h_err_pt
      _ = ((d : ℝ) - 3)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
            u * (1 + u * t) ^ (-(3 / 2 : ℝ)) * (1 + v * t) ^ (-(1 / 2 : ℝ)) :=
          MeasureTheory.integral_const_mul _ _
      _ = ((d : ℝ) - 3)⁻¹ * (2 / (1 + Real.sqrt C)) := by
          rw [integral_Ioi_scaled_error_eq hu hC]
  have hdiff : (2 : ℝ) / ((d : ℝ) - 3) * (1 - (1 + Real.sqrt C)⁻¹) =
      2 / ((d : ℝ) - 3) - ((d : ℝ) - 3)⁻¹ * (2 / (1 + Real.sqrt C)) := by ring
  linarith

/-- **Theorem 2(iii) (`(e33)`)**: for `d ≥ 4` and any ellipsoid `E(a)`,
`G(E(a)) ≤ G(B_1) * (d(d-3) / ((d-1)(d-2))) * (1 - (1 + √(C(a)))⁻¹)⁻¹`. -/
theorem the2_iii_ellipsoid_eccentricity {d : ℕ} [NeZero d] (hd : 4 ≤ d) {a : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) :
    G (TorsionalRigidity.openEllipsoidOpen a) ≤
      G (TauCeti.PDE.ballOpen (d := d) 0 1) *
        ((d : ℝ) * ((d : ℝ) - 3) / (((d : ℝ) - 1) * ((d : ℝ) - 2))) *
        (1 - (1 + Real.sqrt (ellipsoidEccentricity a))⁻¹)⁻¹ := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨i_max, -, hi_max⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty a
  let σ : Equiv.Perm (Fin d) := Equiv.swap 0 i_max
  let b : Fin d → ℝ := a ∘ σ
  obtain ⟨hb, hT_p, hcap_p, hvol_p⟩ := ellipsoid_perm_eq ha σ rfl
  have hG_eq : G (TorsionalRigidity.openEllipsoidOpen a) =
      G (TorsionalRigidity.openEllipsoidOpen b) := by
    rw [G_def, G_def, hT_p, hvol_p, TorsionalRigidity.coe_openEllipsoidOpen,
      TorsionalRigidity.coe_openEllipsoidOpen, Convex.closure_openEllipsoid ha,
      Convex.closure_openEllipsoid hb, hcap_p]
  have hC_eq : ellipsoidEccentricity b = ellipsoidEccentricity a :=
    ellipsoidEccentricity_perm_eq σ rfl
  rw [hG_eq, ← hC_eq, G_openEllipsoid_eq (by omega) hb]
  have hb0_max : ∀ i : Fin d, b i ≤ b 0 := fun i ↦ by
    change a (σ i) ≤ a (σ 0)
    simp only [σ, Equiv.swap_apply_left, ← hi_max]
    exact Finset.le_sup' a (Finset.mem_univ (σ i))
  have hM_eq : Finset.univ.sup' Finset.univ_nonempty b = b 0 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ hb0_max i) (Finset.le_sup' b (Finset.mem_univ 0))
  let c : Fin d → ℝ := fun i ↦ (b i)⁻¹ ^ 2
  let Sc : ℝ := ∑ i : Fin d, c i
  let C : ℝ := ellipsoidEccentricity b
  have hc_pos : ∀ i, 0 < c i := fun i ↦ sq_pos_of_pos (inv_pos.2 (hb i))
  have hSc_pos : 0 < Sc := Finset.sum_pos (fun i _ ↦ hc_pos i) Finset.univ_nonempty
  have hC_ge : 1 ≤ C := ellipsoidEccentricity_ge_one (by omega) hb
  have hC_pos : 0 < C := by linarith
  let S : Finset (Fin d) := Finset.univ.erase 0
  have hS_card : S.card = d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
  have hsum_erase : ∑ i ∈ S, c i = ((d : ℝ) - 1) * C * c 0 := by
    have hC_def : C = ((d : ℝ) - 1)⁻¹ * (∑ i : Fin d, (b 0 / b i) ^ 2 - 1) := by
      dsimp only [C]; rw [ellipsoidEccentricity_def, hM_eq]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)] at hC_def
    have h0_one : (b 0 / b 0) ^ 2 = 1 := by rw [div_self (hb 0).ne', one_pow]
    rw [h0_one, add_sub_cancel_left] at hC_def
    have h_ratio : ∑ i ∈ S, (b 0 / b i) ^ 2 = (c 0)⁻¹ * ∑ i ∈ S, c i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [c]; field_simp [(hb 0).ne', (hb i).ne']
    rw [h_ratio] at hC_def
    have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
    have hc0_ne : c 0 ≠ 0 := (hc_pos 0).ne'
    calc ∑ i ∈ S, c i = c 0 * ((c 0)⁻¹ * ∑ i ∈ S, c i) := by field_simp [hc0_ne]
      _ = c 0 * (((d : ℝ) - 1) * C) := by
          congr 1; rw [hC_def]; field_simp [hd1]
      _ = ((d : ℝ) - 1) * C * c 0 := by ring
  have hSc_eq : Sc = (1 + ((d : ℝ) - 1) * C) * c 0 := by
    dsimp only [Sc]
    rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ 0)]
    change c 0 + ∑ i ∈ S, c i = _
    rw [hsum_erase]; ring
  have hSc_ge : ((d : ℝ) - 1) * (C * c 0) ≤ Sc := by
    rw [hSc_eq]; nlinarith [hc_pos 0]
  have h_pt : ∀ t ∈ Set.Ioi (0 : ℝ),
      ((d : ℝ) - 1) * ((C * c 0) * (1 + c 0 * t) ^ (-(1 / 2 : ℝ)) *
        (1 + C * c 0 * t) ^ ((1 - (d : ℝ)) / 2)) ≤
        Sc * ∏ i : Fin d, (1 + c i * t) ^ (-(1 / 2 : ℝ)) := fun t (ht : 0 < t) ↦ by
    have hc0t : 0 < 1 + c 0 * t := add_pos zero_lt_one (mul_pos (hc_pos 0) ht)
    have hCct : 0 < 1 + C * c 0 * t := add_pos zero_lt_one (mul_pos (mul_pos hC_pos (hc_pos 0)) ht)
    have hcit : ∀ i, 0 < 1 + c i * t := fun i ↦ add_pos zero_lt_one (mul_pos (hc_pos i) ht)
    have hprod_split : ∏ i : Fin d, (1 + c i * t) ^ (-(1 / 2 : ℝ)) =
        (1 + c 0 * t) ^ (-(1 / 2 : ℝ)) * ∏ i ∈ S, (1 + c i * t) ^ (-(1 / 2 : ℝ)) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0)).symm
    have hw_sum : ∑ _i ∈ S, ((d : ℝ) - 1)⁻¹ = 1 := by
      rw [Finset.sum_const, hS_card, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
        mul_inv_cancel₀ (by linarith : (d : ℝ) - 1 ≠ 0)]
    have ham := Real.geom_mean_le_arith_mean_weighted S (fun _ ↦ ((d : ℝ) - 1)⁻¹)
      (fun i ↦ 1 + c i * t) (fun _ _ ↦ inv_nonneg.2 (by linarith)) hw_sum
      (fun i _ ↦ (hcit i).le)
    have hsum_ar : ∑ i ∈ S, ((d : ℝ) - 1)⁻¹ * (1 + c i * t) = 1 + C * c 0 * t := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, hS_card, nsmul_eq_mul, mul_one,
        Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
        mul_inv_cancel₀ (by linarith : (d : ℝ) - 1 ≠ 0), ← Finset.mul_sum, ← Finset.sum_mul,
        hsum_erase]
      field_simp [(by linarith : (d : ℝ) - 1 ≠ 0)]
    rw [hsum_ar] at ham
    have hpow := Real.rpow_le_rpow (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hcit i).le _)
      ham (by linarith : (0 : ℝ) ≤ ((d : ℝ) - 1) / 2)
    have hlhs : (∏ i ∈ S, (1 + c i * t) ^ ((d : ℝ) - 1)⁻¹) ^ (((d : ℝ) - 1) / 2) =
        ∏ i ∈ S, (1 + c i * t) ^ (1 / 2 : ℝ) := by
      rw [← Real.finsetProd_rpow _ _ fun i _ ↦ Real.rpow_nonneg (hcit i).le _]
      congr 1; ext i
      rw [← Real.rpow_mul (hcit i).le]
      congr 1; field_simp [(by linarith : (d : ℝ) - 1 ≠ 0)]
    rw [hlhs] at hpow
    have hinv := Real.rpow_le_rpow_of_nonpos (Finset.prod_pos fun i _ ↦
      Real.rpow_pos_of_pos (hcit i) _) hpow (by norm_num : (-1 : ℝ) ≤ 0)
    have hr1 : (∏ i ∈ S, (1 + c i * t) ^ (1 / 2 : ℝ)) ^ (-1 : ℝ) =
        ∏ i ∈ S, (1 + c i * t) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg_one, ← Finset.prod_inv_distrib]
      congr 1; ext i; rw [← Real.rpow_neg (hcit i).le]
    have hr2 : ((1 + C * c 0 * t) ^ (((d : ℝ) - 1) / 2)) ^ (-1 : ℝ) =
        (1 + C * c 0 * t) ^ ((1 - (d : ℝ)) / 2) := by
      rw [← Real.rpow_mul hCct.le]; congr 1; ring
    rw [hr1, hr2] at hinv
    rw [hprod_split]
    calc ((d : ℝ) - 1) * ((C * c 0) * (1 + c 0 * t) ^ (-(1 / 2 : ℝ)) *
            (1 + C * c 0 * t) ^ ((1 - (d : ℝ)) / 2))
        = (((d : ℝ) - 1) * (C * c 0)) * ((1 + c 0 * t) ^ (-(1 / 2 : ℝ)) *
            (1 + C * c 0 * t) ^ ((1 - (d : ℝ)) / 2)) := by ring
      _ ≤ Sc * ((1 + c 0 * t) ^ (-(1 / 2 : ℝ)) * ∏ i ∈ S, (1 + c i * t) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul hSc_ge (mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hc0t.le _))
            (mul_nonneg (Real.rpow_nonneg hc0t.le _) (Real.rpow_nonneg hCct.le _)) hSc_pos.le
  have hint_lhs : IntegrableOn (fun t : ℝ ↦
      ((d : ℝ) - 1) * ((C * c 0) * (1 + c 0 * t) ^ (-(1 / 2 : ℝ)) *
        (1 + C * c 0 * t) ^ ((1 - (d : ℝ)) / 2))) (Set.Ioi 0) := by
    let v := C * c 0
    have hv : 0 < v := mul_pos hC_pos (hc_pos 0)
    refine ((integrableOn_shifted_ellipsoid_rpow (k := d - 1) (by omega) hv).const_mul
        (((d : ℝ) - 1) * v)).mono'
      (Measurable.aestronglyMeasurable (measurable_const.mul ((measurable_const.mul
        ((measurable_const.add (measurable_const.mul measurable_id)).pow_const _)).mul
        ((measurable_const.add (measurable_const.mul measurable_id)).pow_const _)))).restrict ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_
    have hc0t : 0 < 1 + c 0 * t := add_pos zero_lt_one (mul_pos (hc_pos 0) ht)
    have hvt : 0 < 1 + v * t := add_pos zero_lt_one (mul_pos hv ht)
    have h1 : (1 + c 0 * t) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [mul_nonneg (hc_pos 0).le ht.le])
        (by norm_num)
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith)
      (mul_nonneg (mul_nonneg hv.le (Real.rpow_nonneg hc0t.le _)) (Real.rpow_nonneg hvt.le _)))]
    calc ((d : ℝ) - 1) * (v * (1 + c 0 * t) ^ (-(1 / 2 : ℝ)) * (1 + v * t) ^ ((1 - (d : ℝ)) / 2))
        ≤ ((d : ℝ) - 1) * (v * 1 * (1 + v * t) ^ ((1 - (d : ℝ)) / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 hv.le) (Real.rpow_nonneg hvt.le _)) (by linarith)
      _ = (((d : ℝ) - 1) * v) * (1 + v * t) ^ (-((d - 1 : ℕ) : ℝ) / 2) := by
          rw [mul_one, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          have : (1 - (d : ℝ)) / 2 = -((d : ℝ) - 1) / 2 := by ring
          rw [this]; ring
  have hint_rhs : IntegrableOn (fun t ↦ Sc * ∏ i : Fin d, (1 + c i * t) ^ (-(1 / 2 : ℝ)))
      (Set.Ioi 0) := (integrableOn_ellipsoid_scaled (by omega) hb).const_mul Sc
  have hI_lb : ((d : ℝ) - 1) * (2 / ((d : ℝ) - 3) * (1 - (1 + Real.sqrt C)⁻¹)) ≤
      ∫ t in Set.Ioi (0 : ℝ), Sc * ∏ i : Fin d, (1 + c i * t) ^ (-(1 / 2 : ℝ)) := by
    calc ((d : ℝ) - 1) * (2 / ((d : ℝ) - 3) * (1 - (1 + Real.sqrt C)⁻¹))
        ≤ ((d : ℝ) - 1) * ∫ t in Set.Ioi (0 : ℝ), (C * c 0) * (1 + c 0 * t) ^ (-(1 / 2 : ℝ)) *
            (1 + C * c 0 * t) ^ ((1 - (d : ℝ)) / 2) :=
          mul_le_mul_of_nonneg_left (integral_Ioi_scaled_eccentricity_lb hd (hc_pos 0) hC_ge)
            (by linarith)
      _ = ∫ t in Set.Ioi (0 : ℝ), ((d : ℝ) - 1) * ((C * c 0) * (1 + c 0 * t) ^ (-(1 / 2 : ℝ)) *
            (1 + C * c 0 * t) ^ ((1 - (d : ℝ)) / 2)) :=
          (MeasureTheory.integral_const_mul _ _).symm
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), Sc * ∏ i : Fin d, (1 + c i * t) ^ (-(1 / 2 : ℝ)) :=
          MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi h_pt
  have h_fac_pos : 0 < 1 - (1 + Real.sqrt C)⁻¹ := by
    have : 1 < 1 + Real.sqrt C := by linarith [Real.sqrt_pos.2 hC_pos]
    rw [sub_pos, inv_lt_one_iff₀]; exact Or.inr this
  have h_lhs_pos : 0 < ((d : ℝ) - 1) * (2 / ((d : ℝ) - 3) * (1 - (1 + Real.sqrt C)⁻¹)) :=
    mul_pos (by linarith) (mul_pos (div_pos two_pos (by linarith)) h_fac_pos)
  have h_inv := inv_anti₀ h_lhs_pos hI_lb
  have hG1_nn : 0 ≤ G (TauCeti.PDE.ballOpen (d := d) 0 1) := G_nonneg _
  have h_eq_rhs : G (TauCeti.PDE.ballOpen (d := d) 0 1) * (2 * (d : ℝ) / ((d : ℝ) - 2)) *
      (((d : ℝ) - 1) * (2 / ((d : ℝ) - 3) * (1 - (1 + Real.sqrt C)⁻¹)))⁻¹ =
      G (TauCeti.PDE.ballOpen (d := d) 0 1) *
        ((d : ℝ) * ((d : ℝ) - 3) / (((d : ℝ) - 1) * ((d : ℝ) - 2))) *
        (1 - (1 + Real.sqrt C)⁻¹)⁻¹ := by
    have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
    have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
    have hd3 : (d : ℝ) - 3 ≠ 0 := by linarith
    field_simp [hd1, hd2, hd3, h_fac_pos.ne']
  calc G (TauCeti.PDE.ballOpen (d := d) 0 1) * (2 * (d : ℝ) / ((d : ℝ) - 2)) *
          (∫ t in Set.Ioi (0 : ℝ), Sc * ∏ i : Fin d, (1 + c i * t) ^ (-(1 / 2 : ℝ)))⁻¹
      ≤ G (TauCeti.PDE.ballOpen (d := d) 0 1) * (2 * (d : ℝ) / ((d : ℝ) - 2)) *
          (((d : ℝ) - 1) * (2 / ((d : ℝ) - 3) * (1 - (1 + Real.sqrt C)⁻¹)))⁻¹ :=
        mul_le_mul_of_nonneg_left h_inv
          (mul_nonneg hG1_nn (div_nonneg (by linarith) (by linarith)))
    _ = _ := h_eq_rhs

end

end

end Papers.arxiv_2109_04915
