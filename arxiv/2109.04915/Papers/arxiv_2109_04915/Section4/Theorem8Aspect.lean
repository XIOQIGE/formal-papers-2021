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

public import Papers.arxiv_2109_04915.Section4.Theorem8Jung

import PaperLib.Analysis.BoundedVariation.PlanarHullPerimeter
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.BoundedVariation.Convex

/-!
# Section 4, Part 4: Unconditional Aspect-Ratio Bound `(e95)` (`arXiv:2109.04915v2`)

Proves the unconditional aspect-ratio bound `the8_iii_aspect_bound` (`(e95)`) for any admissible
convex planar domain `Ω` satisfying `H_alpha α (ballOpen 0 1) ≤ H_alpha α Ω` with `0 ≤ α < 3 / 2`,
covering all three intervals `[0, 1/2]`, `(1/2, 11/8]`, and `(11/8, 3/2)` via 2D de Saint-Venant,
2D Steinhagen slab width, planar Jung's theorem, John's ellipsoid, and the rhombus bound `(a1)`.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Pointwise RealInnerProductSpace
  Topology

namespace Papers.arxiv_2109_04915

public section

noncomputable section

private lemma three_one_five_pow_seven_le : (3.15 : ℝ) ^ 7 ≤ 2 ^ 12 := by norm_num

private lemma fifty_pow_four_le : (50 : ℝ) ^ 4 ≤ 2 ^ 23 := by norm_num

/-- **Unconditional aspect-ratio bound (`(e95)`)** for any admissible convex set `Ω ⊆ ℝ²` with
`H_α(B_1) ≤ H_α(Ω)` when `0 ≤ α < 3 / 2`. -/
theorem the8_iii_aspect_bound {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 3 / 2)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : IsAdmissibleConvex Ω)
    (hH_ge : H_alpha α (TauCeti.PDE.ballOpen 0 1) ≤ H_alpha α Ω) :
    Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 2))) /
        Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≤
      (2 : ℝ) ^ ((3 + 2 * α) / (3 - 2 * α)) * Real.pi ^ 2 := by
  obtain ⟨hne, hbdd, hconv⟩ := (isAdmissibleConvex_iff Ω).1 hΩ
  set D : ℝ := Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  set r : ℝ := Convex.inradius (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  set A : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  set P : ℝ := perim (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have hr_pos : 0 < r := Convex.inradius_pos_of_isOpen Ω.isOpen hne hbdd
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) (Convex.two_mul_inradius_le_diam hbdd)
  have hA_pos : 0 < A := by
    rw [show A = volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) from rfl, measureReal_def]
    exact ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hbdd.measure_lt_top.ne
  have hfin : TauCeti.perimeter volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ∞ :=
    Convex.perimeter_lt_top hconv hbdd
  have h2D_le_P : 2 * D ≤ P := by
    have h := MeasureTheory.two_mul_diam_le_perimeter_of_isPreconnected_finTwo
      Ω.isOpen hconv.isPreconnected hbdd.measure_lt_top hfin
    simpa only [← perim_def] using h
  have hP_pos : 0 < P := by linarith
  have hA_le_rP : A ≤ r * P := by
    simpa only [← perim_def] using
      Convex.volume_real_le_inradius_mul_perimeter Ω.isOpen hbdd hconv hne
  have hrD_le_2A : r * D / 2 ≤ A := Convex.inradius_mul_diam_div_two_le_volume_real_finTwo
    Ω.isOpen hbdd hconv hne
  have hcap_le : logCap (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤ D / Real.sqrt 3 :=
    logCap_closure_le_diam_div_sqrt_three hΩ
  have hδ_pos : 0 < 3 - 2 * α := by linarith
  by_cases hα_lo : α ≤ 1 / 2
  · -- Interval 1: `0 ≤ α ≤ 1 / 2` via 2D de Saint-Venant + Jung + `A ≤ r P` + `2 D ≤ P`
    have hsv := saintVenant_normalized_repaired (d := 2) hbdd.measure_lt_top.ne
    simp only [Nat.cast_ofNat] at hsv
    have htau2 : tau 2 / omega 2 ^ (((2 : ℝ) + 2) / 2) = (8 * Real.pi)⁻¹ := by
      rw [tau_def, omega_two]; norm_num; field_simp [Real.pi_ne_zero]
    rw [htau2] at hsv
    have hT_le : Real.sqrt (T_paper Ω) ≤ A / Real.sqrt (8 * Real.pi) := by
      have h1 : T_paper Ω ≤ A ^ 2 / (8 * Real.pi) := by
        have hle := (div_le_iff₀ (Real.rpow_pos_of_pos hA_pos _)).1 hsv
        rw [show ((2 : ℝ) + 2) / 2 = (↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hle
        exact hle.trans_eq (by ring)
      refine (Real.sqrt_le_sqrt h1).trans_eq ?_
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hA_pos.le]
    have h1a : 0 < 1 - α := by linarith
    have h2a : 0 ≤ 2 - α := by linarith
    have hAP_le : (A / P) ^ (1 - α) ≤ r ^ (1 - α) :=
      Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hP_pos).2 hA_le_rP) h1a.le
    have hP_rpow : P ^ (α - 2) ≤ (2 * D) ^ (α - 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h2D_le_P (by linarith)
    have hH_ub : H_alpha α Ω ≤
        2 ^ (α - 3) * (6 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.pi ^ (-(1 / 2 : ℝ)) *
          (D / r) ^ (-(1 - α)) := by
      rw [H_alpha_def]
      have hnum : Real.sqrt (T_paper Ω) * logCap (closure (Ω : Set _)) ≤
          (A / Real.sqrt (8 * Real.pi)) * (D / Real.sqrt 3) :=
        mul_le_mul hT_le hcap_le (logCap_nonneg _) (by positivity)
      have hden_eq'' : (A ^ α * P ^ (3 - 2 * α))⁻¹ =
          A⁻¹ * (A / P) ^ (1 - α) * P ^ (α - 2) := by
        rw [Real.div_rpow hA_pos.le hP_pos.le, mul_inv]
        have hA_inv : A⁻¹ * A ^ (1 - α) = (A ^ α)⁻¹ := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hA_pos, ← Real.rpow_neg hA_pos.le]
          congr 1; ring
        have hP_inv : (P ^ (1 - α))⁻¹ * P ^ (α - 2) = (P ^ (3 - 2 * α))⁻¹ := by
          rw [← Real.rpow_neg hP_pos.le, ← Real.rpow_add hP_pos, ← Real.rpow_neg hP_pos.le]
          congr 1; ring
        calc (A ^ α)⁻¹ * (P ^ (3 - 2 * α))⁻¹
            = (A⁻¹ * A ^ (1 - α)) * ((P ^ (1 - α))⁻¹ * P ^ (α - 2)) := by rw [hA_inv, hP_inv]
          _ = _ := by ring
      rw [div_eq_mul_inv, hden_eq'']
      have hrD_prod : (A / P) ^ (1 - α) * P ^ (α - 2) ≤ r ^ (1 - α) * (2 * D) ^ (α - 2) :=
        mul_le_mul hAP_le hP_rpow (by positivity) (by positivity)
      have hstep : Real.sqrt (T_paper Ω) * logCap (closure (Ω : Set _)) *
            (A⁻¹ * (A / P) ^ (1 - α) * P ^ (α - 2)) ≤
          ((A / Real.sqrt (8 * Real.pi)) * (D / Real.sqrt 3)) *
            (A⁻¹ * (r ^ (1 - α) * (2 * D) ^ (α - 2))) := by
        refine mul_le_mul hnum ?_ (by positivity) (by positivity)
        rw [mul_assoc A⁻¹]
        exact mul_le_mul_of_nonneg_left hrD_prod (inv_nonneg.2 hA_pos.le)
      refine hstep.trans_eq ?_
      rw [Real.mul_rpow (by norm_num) hD_pos.le]
      have hA_cancel : A * A⁻¹ = 1 := mul_inv_cancel₀ hA_pos.ne'
      have hc6 : (Real.sqrt (8 * Real.pi) * Real.sqrt 3)⁻¹ * (2 : ℝ) ^ (α - 2) =
          2 ^ (α - 3) * (6 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.pi ^ (-(1 / 2 : ℝ)) := by
        have hsqrt24 : Real.sqrt (8 * Real.pi) * Real.sqrt 3 =
            2 * Real.sqrt 6 * Real.sqrt Real.pi := by
          rw [← Real.sqrt_mul (by positivity),
            show 8 * Real.pi * 3 = 4 * 6 * Real.pi by ring, Real.sqrt_mul (by norm_num),
            Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        rw [hsqrt24, Real.sqrt_eq_rpow 6, Real.sqrt_eq_rpow Real.pi, mul_inv, mul_inv,
          ← Real.rpow_neg (by norm_num), ← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_neg_one]
        have h2p : (2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ (α - 2) = (2 : ℝ) ^ (α - 3) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        calc (2 : ℝ) ^ (-1 : ℝ) * (6 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.pi ^ (-(1 / 2 : ℝ)) *
              (2 : ℝ) ^ (α - 2)
            = ((2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ (α - 2)) * (6 : ℝ) ^ (-(1 / 2 : ℝ)) *
                Real.pi ^ (-(1 / 2 : ℝ)) := by ring
          _ = _ := by rw [h2p]
      have hD_pow : D * D ^ (α - 2) = D ^ (α - 1) := by
        conv_lhs => lhs; rw [← Real.rpow_one D]
        rw [← Real.rpow_add hD_pos]; congr 1; ring
      have hDr_neg : D ^ (α - 1) * r ^ (1 - α) = (D / r) ^ (-(1 - α)) := by
        rw [Real.rpow_neg (div_pos hD_pos hr_pos).le, Real.div_rpow hD_pos.le hr_pos.le,
          inv_div, div_eq_mul_inv, ← Real.rpow_neg hD_pos.le,
          show -(1 - α) = α - 1 by ring, mul_comm]
      calc ((A / Real.sqrt (8 * Real.pi)) * (D / Real.sqrt 3)) *
            (A⁻¹ * (r ^ (1 - α) * ((2 : ℝ) ^ (α - 2) * D ^ (α - 2))))
          = (A * A⁻¹) * ((Real.sqrt (8 * Real.pi) * Real.sqrt 3)⁻¹ * (2 : ℝ) ^ (α - 2)) *
              ((D * D ^ (α - 2)) * r ^ (1 - α)) := by ring
        _ = _ := by rw [hA_cancel, one_mul, hc6, hD_pow, hDr_neg]
    have h_comp : (2 : ℝ) ^ ((4 * α - 9) / 2) * Real.pi ^ ((2 * α - 5) / 2) ≤
        2 ^ (α - 3) * (6 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.pi ^ (-(1 / 2 : ℝ)) *
          (D / r) ^ (-(1 - α)) := by
      rw [← H_alpha_ballOpen α 0 zero_lt_one]
      exact hH_ge.trans hH_ub
    have hDr_pos : 0 < D / r := div_pos hD_pos hr_pos
    have hDr_pow_pos : 0 < (D / r) ^ (1 - α) := Real.rpow_pos_of_pos hDr_pos _
    have hmul_Dr := mul_le_mul_of_nonneg_right h_comp hDr_pow_pos.le
    have hDr_cancel : (D / r) ^ (-(1 - α)) * (D / r) ^ (1 - α) = 1 := by
      rw [← Real.rpow_add hDr_pos, neg_add_cancel, Real.rpow_zero]
    conv_rhs at hmul_Dr => rw [mul_assoc, hDr_cancel, mul_one]
    have hbase_pos : 0 < (2 : ℝ) ^ ((4 * α - 9) / 2) * Real.pi ^ ((2 * α - 5) / 2) :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos Real.pi_pos _)
    have hDr_pow_le : (D / r) ^ (1 - α) ≤
        2 ^ (1 - α) * (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.pi ^ (2 - α) := by
      have hdiv := (le_div_iff₀' hbase_pos).2 hmul_Dr
      refine hdiv.trans_eq ?_
      have h6_split : (6 : ℝ) ^ (-(1 / 2 : ℝ)) =
          (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
      have h2_comb : 2 ^ (α - 3) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) / (2 : ℝ) ^ ((4 * α - 9) / 2) =
          2 ^ (1 - α) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_sub (by norm_num)]; congr 1; ring
      have hpi_comb : Real.pi ^ (-(1 / 2 : ℝ)) / Real.pi ^ ((2 * α - 5) / 2) =
          Real.pi ^ (2 - α) := by
        rw [← Real.rpow_sub Real.pi_pos]; congr 1; ring
      rw [h6_split]
      calc (2 ^ (α - 3) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ (-(1 / 2 : ℝ))) *
              Real.pi ^ (-(1 / 2 : ℝ))) /
            ((2 : ℝ) ^ ((4 * α - 9) / 2) * Real.pi ^ ((2 * α - 5) / 2))
          = (2 ^ (α - 3) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) / (2 : ℝ) ^ ((4 * α - 9) / 2)) *
              (3 : ℝ) ^ (-(1 / 2 : ℝ)) *
              (Real.pi ^ (-(1 / 2 : ℝ)) / Real.pi ^ ((2 * α - 5) / 2)) := by ring
        _ = _ := by rw [h2_comb, hpi_comb]
    have hpi_alpha : (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.pi ^ α ≤
        (2 : ℝ) ^ (4 * α * (1 - α) / (3 - 2 * α)) := by
      have hpi_le4 : Real.pi ^ α ≤ (2 : ℝ) ^ (2 * α) := by
        calc Real.pi ^ α ≤ (4 : ℝ) ^ α := Real.rpow_le_rpow Real.pi_pos.le Real.pi_lt_four.le hα0
          _ = ((2 : ℝ) ^ (2 : ℝ)) ^ α := by norm_num
          _ = (2 : ℝ) ^ (2 * α) := by rw [← Real.rpow_mul (by norm_num)]
      have h2split : (2 : ℝ) ^ (2 * α) =
          (2 : ℝ) ^ (2 * α / (3 - 2 * α)) * (2 : ℝ) ^ (4 * α * (1 - α) / (3 - 2 * α)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; field_simp [hδ_pos.ne']; ring
      have hexp_half : 2 * α / (3 - 2 * α) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hδ_pos (by norm_num)]; linarith
      have h2le3 : (2 : ℝ) ^ (2 * α / (3 - 2 * α)) ≤ (3 : ℝ) ^ (1 / 2 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_half).trans
          (Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num))
      have hprod := mul_le_mul_of_nonneg_right
        (hpi_le4.trans (h2split.trans_le
          (mul_le_mul_of_nonneg_right h2le3 (Real.rpow_nonneg (by norm_num) _))))
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-(1 / 2 : ℝ)))
      have h3cancel : (3 : ℝ) ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
      calc (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.pi ^ α
          = Real.pi ^ α * (3 : ℝ) ^ (-(1 / 2 : ℝ)) := mul_comm _ _
        _ ≤ (3 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (4 * α * (1 - α) / (3 - 2 * α)) *
              (3 : ℝ) ^ (-(1 / 2 : ℝ)) := hprod
        _ = ((3 : ℝ) ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (-(1 / 2 : ℝ))) *
              (2 : ℝ) ^ (4 * α * (1 - α) / (3 - 2 * α)) := by ring
        _ = (2 : ℝ) ^ (4 * α * (1 - α) / (3 - 2 * α)) := by rw [h3cancel, one_mul]
    have hDr_pow_target : (D / r) ^ (1 - α) ≤
        ((2 : ℝ) ^ ((3 + 2 * α) / (3 - 2 * α)) * Real.pi ^ 2) ^ (1 - α) := by
      have hstep := mul_le_mul_of_nonneg_right hpi_alpha
        (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 - α))
          (Real.rpow_nonneg Real.pi_pos.le (2 - 2 * α)))
      have hlhs_eq : (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.pi ^ α *
          (2 ^ (1 - α) * Real.pi ^ (2 - 2 * α)) =
          2 ^ (1 - α) * (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.pi ^ (2 - α) := by
        have hpi_sum : Real.pi ^ α * Real.pi ^ (2 - 2 * α) = Real.pi ^ (2 - α) := by
          rw [← Real.rpow_add Real.pi_pos]; congr 1; ring
        calc (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.pi ^ α * (2 ^ (1 - α) * Real.pi ^ (2 - 2 * α))
            = 2 ^ (1 - α) * (3 : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.pi ^ α * Real.pi ^ (2 - 2 * α)) := by
              ring
          _ = _ := by rw [hpi_sum]
      have hrhs_eq : (2 : ℝ) ^ (4 * α * (1 - α) / (3 - 2 * α)) *
          (2 ^ (1 - α) * Real.pi ^ (2 - 2 * α)) =
          ((2 : ℝ) ^ ((3 + 2 * α) / (3 - 2 * α)) * Real.pi ^ 2) ^ (1 - α) := by
        rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (sq_nonneg _),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast Real.pi 2,
          ← Real.rpow_mul Real.pi_pos.le]
        have h2_sum : (2 : ℝ) ^ (4 * α * (1 - α) / (3 - 2 * α)) * (2 : ℝ) ^ (1 - α) =
            (2 : ℝ) ^ ((3 + 2 * α) / (3 - 2 * α) * (1 - α)) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1
          conv_lhs => rhs; rw [← mul_div_cancel_right₀ (1 - α) hδ_pos.ne']
          rw [← add_div, div_mul_eq_mul_div]
          congr 1; ring
        have hpi_exp : (↑(2 : ℕ) : ℝ) * (1 - α) = 2 - 2 * α := by norm_num; ring
        rw [hpi_exp, ← mul_assoc, h2_sum]
      exact hDr_pow_le.trans (hlhs_eq ▸ hrhs_eq ▸ hstep)
    have hinv := Real.rpow_le_rpow (Real.rpow_nonneg hDr_pos.le _) hDr_pow_target (inv_pos.2 h1a).le
    rw [← Real.rpow_mul hDr_pos.le, ← Real.rpow_mul (by positivity),
      mul_inv_cancel₀ h1a.ne', Real.rpow_one, Real.rpow_one] at hinv
    exact hinv
  · have hα_gt : 1 / 2 < α := lt_of_not_ge hα_lo
    by_cases hα_mid : α ≤ 11 / 8
    · -- Interval 2: `1 / 2 < α ≤ 11 / 8` via 2D Steinhagen slab width (`w = 3 r`) + Jung
      obtain ⟨u, hu, c, hslab⟩ :=
        Convex.exists_slab_width_le_finrank_succ_mul_inradius Ω.isOpen hbdd hconv hne
      have hslab' : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          c ≤ ⟪x, u⟫_ℝ ∧ ⟪x, u⟫_ℝ ≤ c + 3 * r := fun x hx ↦ by
        have h := hslab x hx
        dsimp only [r]
        exact ⟨h.1, h.2.trans_eq (by ring)⟩
      have hT_slab := TorsionalRigidity.torsionalRigidity_le_slab_width (d := 2)
        hbdd hconv hu hslab'
      have hT_le : T_paper Ω ≤ (3 / 4 : ℝ) * r ^ 2 * A := by
        rw [T_paper_def]
        refine hT_slab.trans_eq ?_
        dsimp only [r, A]; ring
      have hT_sqrt : Real.sqrt (T_paper Ω) ≤ (Real.sqrt 3 / 2) * r * Real.sqrt A := by
        refine (Real.sqrt_le_sqrt hT_le).trans_eq ?_
        rw [show (3 / 4 : ℝ) * r ^ 2 * A = (3 * A) * (r / 2) ^ 2 by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by positivity)]
        ring
      have hnum : Real.sqrt (T_paper Ω) * logCap (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
          (1 / 2 : ℝ) * r * D * A ^ (1 / 2 : ℝ) := by
        have hm := mul_le_mul hT_sqrt hcap_le (logCap_nonneg _) (by positivity)
        refine hm.trans_eq ?_
        rw [← Real.sqrt_eq_rpow A]
        have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
        field_simp [hs3]
      have hA_exp : A ^ (1 / 2 : ℝ) * (A ^ α)⁻¹ = A ^ (1 / 2 - α) := by
        rw [← Real.rpow_neg hA_pos.le, ← Real.rpow_add hA_pos, ← sub_eq_add_neg]
      have hA_rpow : A ^ (1 / 2 - α) ≤ (r * D / 2) ^ (1 / 2 - α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hrD_le_2A (by linarith)
      have hP_rpow : (P ^ (3 - 2 * α))⁻¹ ≤ (2 * D) ^ (2 * α - 3) := by
        rw [← Real.rpow_neg hP_pos.le, show -(3 - 2 * α) = 2 * α - 3 by ring]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) h2D_le_P (by linarith)
      have hH_ub : H_alpha α Ω ≤
          (2 : ℝ) ^ ((6 * α - 9) / 2) * (D / r) ^ (-((3 - 2 * α) / 2)) := by
        rw [H_alpha_def, div_eq_mul_inv, mul_inv]
        have hstep1 : Real.sqrt (T_paper Ω) *
              logCap (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) *
              ((A ^ α)⁻¹ * (P ^ (3 - 2 * α))⁻¹) ≤
            ((1 / 2 : ℝ) * r * D * A ^ (1 / 2 : ℝ)) * ((A ^ α)⁻¹ * (2 * D) ^ (2 * α - 3)) :=
          mul_le_mul hnum
            (mul_le_mul_of_nonneg_left hP_rpow (inv_nonneg.2 (Real.rpow_nonneg hA_pos.le _)))
            (by positivity) (by positivity)
        have hrew1 : ((1 / 2 : ℝ) * r * D * A ^ (1 / 2 : ℝ)) *
              ((A ^ α)⁻¹ * (2 * D) ^ (2 * α - 3)) =
            (1 / 2 : ℝ) * r * D * A ^ (1 / 2 - α) * (2 * D) ^ (2 * α - 3) := by
          calc _ = (1 / 2 : ℝ) * r * D * (A ^ (1 / 2 : ℝ) * (A ^ α)⁻¹) *
                (2 * D) ^ (2 * α - 3) := by ring
            _ = _ := by rw [hA_exp]
        have hstep2 : (1 / 2 : ℝ) * r * D * A ^ (1 / 2 - α) * (2 * D) ^ (2 * α - 3) ≤
            (1 / 2 : ℝ) * r * D * (r * D / 2) ^ (1 / 2 - α) * (2 * D) ^ (2 * α - 3) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hA_rpow (by positivity))
            (Real.rpow_nonneg (by positivity) _)
        refine (hstep1.trans_eq hrew1 |>.trans hstep2).trans_eq ?_
        have hrD_pow : (r * D / 2) ^ (1 / 2 - α) =
            r ^ (1 / 2 - α) * D ^ (1 / 2 - α) * (2 : ℝ) ^ (-(1 / 2 - α)) := by
          have h1 : r * D / 2 = (r * D) * (2 : ℝ)⁻¹ := div_eq_mul_inv (r * D) 2
          rw [h1, Real.mul_rpow (mul_pos hr_pos hD_pos).le (by norm_num),
            Real.mul_rpow hr_pos.le hD_pos.le, Real.inv_rpow (by norm_num),
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        have h2D_pow : (2 * D) ^ (2 * α - 3) = (2 : ℝ) ^ (2 * α - 3) * D ^ (2 * α - 3) :=
          Real.mul_rpow (by norm_num) hD_pos.le
        have h2p : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 - α)) * (2 : ℝ) ^ (2 * α - 3) =
            (2 : ℝ) ^ ((6 * α - 9) / 2) := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
            ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
        have hrp : r * r ^ (1 / 2 - α) = r ^ ((3 - 2 * α) / 2) := by
          conv_lhs => lhs; rw [← Real.rpow_one r]
          rw [← Real.rpow_add hr_pos]; congr 1; ring
        have hDp : D * D ^ (1 / 2 - α) * D ^ (2 * α - 3) = D ^ (-((3 - 2 * α) / 2)) := by
          conv_lhs => lhs; lhs; rw [← Real.rpow_one D]
          rw [← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos]; congr 1; ring
        have hDrp : D ^ (-((3 - 2 * α) / 2)) * r ^ ((3 - 2 * α) / 2) =
            (D / r) ^ (-((3 - 2 * α) / 2)) := by
          rw [Real.rpow_neg (div_pos hD_pos hr_pos).le, Real.div_rpow hD_pos.le hr_pos.le,
            inv_div, div_eq_mul_inv (r ^ _), ← Real.rpow_neg hD_pos.le, mul_comm]
        calc (1 / 2 : ℝ) * r * D * (r * D / 2) ^ (1 / 2 - α) * (2 * D) ^ (2 * α - 3)
            = ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 - α)) * (2 : ℝ) ^ (2 * α - 3)) *
                ((D * D ^ (1 / 2 - α) * D ^ (2 * α - 3)) * (r * r ^ (1 / 2 - α))) := by
              rw [hrD_pow, h2D_pow]; ring
          _ = _ := by rw [h2p, hDp, hrp, hDrp]
      have h_comp : (2 : ℝ) ^ ((4 * α - 9) / 2) * Real.pi ^ ((2 * α - 5) / 2) ≤
          (2 : ℝ) ^ ((6 * α - 9) / 2) * (D / r) ^ (-((3 - 2 * α) / 2)) := by
        rw [← H_alpha_ballOpen α 0 zero_lt_one]
        exact hH_ge.trans hH_ub
      have hDr_pos : 0 < D / r := div_pos hD_pos hr_pos
      have hDr_pow_pos : 0 < (D / r) ^ ((3 - 2 * α) / 2) := Real.rpow_pos_of_pos hDr_pos _
      have hmul_Dr := mul_le_mul_of_nonneg_right h_comp hDr_pow_pos.le
      have hDr_cancel : (D / r) ^ (-((3 - 2 * α) / 2)) * (D / r) ^ ((3 - 2 * α) / 2) = 1 := by
        rw [← Real.rpow_add hDr_pos, neg_add_cancel, Real.rpow_zero]
      conv_rhs at hmul_Dr => rw [mul_assoc, hDr_cancel, mul_one]
      have hbase_pos : 0 < (2 : ℝ) ^ ((4 * α - 9) / 2) * Real.pi ^ ((2 * α - 5) / 2) :=
        mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos Real.pi_pos _)
      have hDr_pow_le : (D / r) ^ ((3 - 2 * α) / 2) ≤
          (2 : ℝ) ^ α * Real.pi ^ ((5 - 2 * α) / 2) := by
        have hdiv := (le_div_iff₀' hbase_pos).2 hmul_Dr
        refine hdiv.trans_eq ?_
        have h2_c : (2 : ℝ) ^ ((6 * α - 9) / 2) / (2 : ℝ) ^ ((4 * α - 9) / 2) = (2 : ℝ) ^ α := by
          rw [← Real.rpow_sub (by norm_num)]; congr 1; ring
        have hpi_c : (Real.pi ^ ((2 * α - 5) / 2))⁻¹ = Real.pi ^ ((5 - 2 * α) / 2) := by
          rw [← Real.rpow_neg Real.pi_pos.le]; congr 1; ring
        rw [div_eq_mul_inv ((2 : ℝ) ^ ((6 * α - 9) / 2)), mul_inv, ← mul_assoc,
          ← div_eq_mul_inv ((2 : ℝ) ^ ((6 * α - 9) / 2)), h2_c, hpi_c]
      have hpi_pow : Real.pi ^ ((2 * α - 1) / 2) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
        have hpi_ge1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
        have h1 : Real.pi ^ ((2 * α - 1) / 2) ≤ Real.pi ^ (7 / 8 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hpi_ge1 (by linarith)
        have h2 : Real.pi ^ (7 / 8 : ℝ) ≤ (3.15 : ℝ) ^ (7 / 8 : ℝ) :=
          Real.rpow_le_rpow Real.pi_pos.le Real.pi_lt_d2.le (by norm_num)
        have h3 : (3.15 : ℝ) ^ (7 / 8 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
          have hpow : (3.15 : ℝ) ^ (7 / 8 : ℝ) = ((3.15 : ℝ) ^ (7 : ℕ)) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast (3.15 : ℝ) 7, ← Real.rpow_mul (by norm_num)]
            norm_num
          have h2pow : ((2 : ℝ) ^ (12 : ℕ)) ^ (1 / 8 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_natCast (2 : ℝ) 12, ← Real.rpow_mul (by norm_num)]
            norm_num
          rw [hpow, ← h2pow]
          exact Real.rpow_le_rpow (by positivity) three_one_five_pow_seven_le (by norm_num)
        exact h1.trans (h2.trans h3)
      have hDr_pow_target : (D / r) ^ ((3 - 2 * α) / 2) ≤
          ((2 : ℝ) ^ ((3 + 2 * α) / (3 - 2 * α)) * Real.pi ^ 2) ^ ((3 - 2 * α) / 2) := by
        have hstep := mul_le_mul_of_nonneg_right hpi_pow
          (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) α)
            (Real.rpow_nonneg Real.pi_pos.le (3 - 2 * α)))
        have hlhs_eq : Real.pi ^ ((2 * α - 1) / 2) * ((2 : ℝ) ^ α * Real.pi ^ (3 - 2 * α)) =
            (2 : ℝ) ^ α * Real.pi ^ ((5 - 2 * α) / 2) := by
          have hp : Real.pi ^ ((2 * α - 1) / 2) * Real.pi ^ (3 - 2 * α) =
              Real.pi ^ ((5 - 2 * α) / 2) := by
            rw [← Real.rpow_add Real.pi_pos]; congr 1; ring
          calc Real.pi ^ ((2 * α - 1) / 2) * ((2 : ℝ) ^ α * Real.pi ^ (3 - 2 * α))
              = (2 : ℝ) ^ α * (Real.pi ^ ((2 * α - 1) / 2) * Real.pi ^ (3 - 2 * α)) := by ring
            _ = _ := by rw [hp]
        have hrhs_eq : (2 : ℝ) ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ α * Real.pi ^ (3 - 2 * α)) =
            ((2 : ℝ) ^ ((3 + 2 * α) / (3 - 2 * α)) * Real.pi ^ 2) ^ ((3 - 2 * α) / 2) := by
          rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (sq_nonneg _),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast Real.pi 2,
            ← Real.rpow_mul Real.pi_pos.le]
          have h2_sum : (2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ α =
              (2 : ℝ) ^ ((3 + 2 * α) / (3 - 2 * α) * ((3 - 2 * α) / 2)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; field_simp [hδ_pos.ne']
          have hpi_exp : (↑(2 : ℕ) : ℝ) * ((3 - 2 * α) / 2) = 3 - 2 * α := by norm_num; ring
          rw [hpi_exp, ← mul_assoc, h2_sum]
        exact hDr_pow_le.trans (hlhs_eq ▸ hrhs_eq ▸ hstep)
      have hinv := Real.rpow_le_rpow (Real.rpow_nonneg hDr_pos.le _) hDr_pow_target
        (inv_pos.2 (by positivity : 0 < (3 - 2 * α) / 2)).le
      rw [← Real.rpow_mul hDr_pos.le, ← Real.rpow_mul (by positivity),
        mul_inv_cancel₀ (by positivity : (3 - 2 * α) / 2 ≠ 0), Real.rpow_one, Real.rpow_one]
        at hinv
      exact hinv
    · -- Interval 3: `11 / 8 < α < 3 / 2` via John's ellipsoid + rhombus bound
      have hα_hi : 11 / 8 < α := lt_of_not_ge hα_mid
      obtain ⟨g, a, ha, ha_anti, h_in_set, h_out_set⟩ :=
        Convex.exists_affineIsometryEquiv_john_ellipsoid Ω.isOpen hbdd hconv hne
      let E₁ : Opens (EuclideanSpace ℝ (Fin 2)) :=
        TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen ((2 : ℝ)⁻¹ • a))
      let E₂ : Opens (EuclideanSpace ℝ (Fin 2)) :=
        TorsionalRigidity.mapOpens g (TorsionalRigidity.openEllipsoidOpen a)
      have hE₂_bdd : Bornology.IsBounded (E₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
        TorsionalRigidity.isBounded_mapOpens g (TorsionalRigidity.isBounded_openEllipsoidOpen ha)
      have h_in : E₁ ≤ Ω := fun x hx ↦ by
        rw [TorsionalRigidity.mem_mapOpens, TorsionalRigidity.mem_openEllipsoidOpen] at hx
        exact h_in_set ⟨g.symm x, by simpa [Convex.mem_openEllipsoid] using hx,
          g.apply_symm_apply x⟩
      have h_out : Ω ≤ E₂ := fun x hx ↦ by
        rw [TorsionalRigidity.mem_mapOpens, TorsionalRigidity.mem_openEllipsoidOpen]
        obtain ⟨y, hy, hyx⟩ := h_out_set hx
        rw [Convex.mem_openEllipsoid] at hy
        simpa [← hyx] using hy
      let b₁ : ℝ := a 0
      let b₂ : ℝ := a 1
      have hb₂ : 0 < b₂ := ha 1
      have hb₁₂ : b₂ ≤ b₁ := ha_anti (Fin.zero_le 1)
      have hb₁ : 0 < b₁ := lt_of_lt_of_le hb₂ hb₁₂
      have hD_le : D ≤ 2 * b₁ := by
        have h1 : D ≤ Metric.diam (E₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
          Metric.diam_mono h_out hE₂_bdd
        refine h1.trans_eq ?_
        dsimp only [E₂]
        rw [TorsionalRigidity.coe_mapOpens, g.isometry.diam_image,
          TorsionalRigidity.coe_openEllipsoidOpen, Convex.diam_openEllipsoid ha]
        congr 1
        refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (Finset.le_sup' a (Finset.mem_univ 0))
        fin_cases i
        · exact le_rfl
        · exact hb₁₂
      have hr_ge : b₂ / 2 ≤ r := by
        have h1 : Convex.inradius (E₁ : Set (EuclideanSpace ℝ (Fin 2))) ≤ r :=
          inradius_mono_of_isBounded hbdd h_in
        refine le_trans ?_ h1
        dsimp only [E₁]
        have hinr_s : Convex.inradius (Convex.openEllipsoid ((2 : ℝ)⁻¹ • a)) =
            Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ((2 : ℝ)⁻¹ • a) i) :=
          Convex.inradius_openEllipsoid (a := (2 : ℝ)⁻¹ • a)
            (fun i ↦ mul_pos (by norm_num) (ha i))
        rw [TorsionalRigidity.coe_mapOpens,
          Convex.inradius_image_of_isometry g.isometry g.bijective,
          TorsionalRigidity.coe_openEllipsoidOpen, hinr_s]
        refine Finset.le_inf' _ _ fun i _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        rcases i with ⟨_ | _ | k, hk⟩
        · change b₂ / 2 ≤ (2 : ℝ)⁻¹ * a 0; dsimp only [b₂, b₁]; linarith
        · change b₂ / 2 ≤ (2 : ℝ)⁻¹ * a 1; dsimp only [b₂]; linarith
        · omega
      have hDr_le_4 : D / r ≤ 4 * (b₁ / b₂) := by
        calc D / r ≤ (2 * b₁) / (b₂ / 2) := div_le_div₀ (by positivity) hD_le (by positivity) hr_ge
          _ = 4 * (b₁ / b₂) := by ring
      by_cases hratio : b₁ / b₂ ≤ 4
      · have hDr16 : D / r ≤ 16 := by linarith
        have hexp_ge1 : 1 ≤ (3 + 2 * α) / (3 - 2 * α) := by
          rw [one_le_div hδ_pos]; linarith
        have h2_ge : (2 : ℝ) ≤ (2 : ℝ) ^ ((3 + 2 * α) / (3 - 2 * α)) := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_ge1
        have hpi_sq : (9 : ℝ) ≤ Real.pi ^ 2 := by
          simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num] using
            pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 2
        nlinarith [sq_nonneg Real.pi]
      · have hratio_gt : 4 < b₁ / b₂ := lt_of_not_ge hratio
        have hb12_sum : b₁ + b₂ ≤ (5 / 4 : ℝ) * b₁ := by
          have h1 : 4 * b₂ < b₁ := (lt_div_iff₀ hb₂).1 hratio_gt
          linarith
        have hE₂_eq : TorsionalRigidity.openEllipsoidOpen a =
            TorsionalRigidity.openEllipsoidOpen ![b₁, b₂] := by
          ext x
          simp only [SetLike.mem_coe, TorsionalRigidity.mem_openEllipsoidOpen, Fin.sum_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, b₁, b₂]
        have ha_pair : ∀ i : Fin 2, 0 < (![b₁, b₂] : Fin 2 → ℝ) i := fun i ↦ by
          fin_cases i <;> assumption
        have hT_sqrt : Real.sqrt (T_paper Ω) ≤
            (Real.sqrt Real.pi / 2) * (b₁ * b₂) ^ ((3 : ℝ) / 2) *
              (b₁ ^ 2 + b₂ ^ 2) ^ (-(1 / 2 : ℝ)) := by
          have hT1 := Real.sqrt_le_sqrt (T_paper_mono h_out hE₂_bdd)
          rw [T_paper_mapOpens, hE₂_eq, T_paper_openEllipsoidOpen ha_pair, omega_two,
            Fin.prod_univ_two, Fin.sum_univ_two] at hT1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat] at hT1
          have hinv : (b₁⁻¹ ^ 2 + b₂⁻¹ ^ 2)⁻¹ = (b₁ ^ 2 * b₂ ^ 2) / (b₁ ^ 2 + b₂ ^ 2) := by
            field_simp [hb₁.ne', hb₂.ne']; ring
          rw [hinv, show (2 : ℝ) + 2 = 4 by norm_num] at hT1
          refine hT1.trans_eq ?_
          have hfac : Real.pi / 4 * (b₁ * b₂) * (b₁ ^ 2 * b₂ ^ 2 / (b₁ ^ 2 + b₂ ^ 2)) =
              (Real.pi * (b₁ * b₂) ^ 3) / (4 * (b₁ ^ 2 + b₂ ^ 2)) := by
            have hne : b₁ ^ 2 + b₂ ^ 2 ≠ 0 := by positivity
            field_simp [hne]
          rw [hfac, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow (b₁ ^ 2 + b₂ ^ 2),
            show (b₁ * b₂) ^ 3 = (b₁ * b₂) ^ 2 * (b₁ * b₂) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
            show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (mul_pos hb₁ hb₂),
            Real.rpow_one, ← Real.sqrt_eq_rpow (b₁ * b₂)]
          conv_lhs => rw [div_eq_mul_inv, mul_inv]
          rw [← Real.rpow_neg (by positivity : 0 ≤ b₁ ^ 2 + b₂ ^ 2)]
          ring
        have hcap_le' :
            logCap (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤ (5 / 8 : ℝ) * b₁ := by
          have h1 := logCap_mono (closure_mono h_out) hE₂_bdd.closure
          dsimp only [E₂] at h1
          have hcl : closure (g '' (TorsionalRigidity.openEllipsoidOpen a :
              Set (EuclideanSpace ℝ (Fin 2)))) =
              g '' closure (TorsionalRigidity.openEllipsoidOpen a :
                Set (EuclideanSpace ℝ (Fin 2))) :=
            (g.toHomeomorph.image_closure _).symm
          rw [TorsionalRigidity.coe_mapOpens, hcl,
            logCap_image_affineIsometryEquiv g
              (TorsionalRigidity.isBounded_openEllipsoidOpen ha).closure,
            hE₂_eq, TorsionalRigidity.coe_openEllipsoidOpen,
            logCap_closure (Convex.openEllipsoid ![b₁, b₂]),
            logCap_openEllipsoid_finTwo hb₁ hb₂] at h1
          linarith
        have hvol_ge : Real.pi * (b₁ * b₂) / 4 ≤ A := by
          have hm : volume.real (E₁ : Set (EuclideanSpace ℝ (Fin 2))) ≤
              volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
            measureReal_mono h_in hbdd.measure_lt_top.ne
          dsimp only [E₁] at hm
          rw [TorsionalRigidity.volume_real_mapOpens] at hm
          have heq1 : TorsionalRigidity.openEllipsoidOpen ((2 : ℝ)⁻¹ • a) =
              TorsionalRigidity.openEllipsoidOpen ![b₁ / 2, b₂ / 2] := by
            ext x
            simp only [SetLike.mem_coe, TorsionalRigidity.mem_openEllipsoidOpen, Fin.sum_univ_two,
              Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
              inv_mul_eq_div, b₁, b₂]
          rw [heq1, TorsionalRigidity.volume_real_openEllipsoidOpen (fun i ↦ by
              fin_cases i
              · change 0 < b₁ / 2; positivity
              · change 0 < b₂ / 2; positivity),
            ← omega_def, omega_two, Fin.prod_univ_two] at hm
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm
          dsimp only [A]; linarith
        have hper_ge : 2 * Real.sqrt (b₁ ^ 2 + b₂ ^ 2) ≤ P :=
          two_mul_sqrt_le_perim_john_ellipsoid hΩ ha (fun x hx ↦ h_in (by simpa [E₁] using hx))
        have hvol_rpow : (A ^ α)⁻¹ ≤ (Real.pi * (b₁ * b₂) / 4) ^ (-α) := by
          rw [← Real.rpow_neg hA_pos.le]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hvol_ge (by linarith)
        have hper_rpow : (P ^ (3 - 2 * α))⁻¹ ≤
            (2 * (b₁ ^ 2 + b₂ ^ 2) ^ (1 / 2 : ℝ)) ^ (2 * α - 3) := by
          rw [← Real.rpow_neg hP_pos.le, ← Real.sqrt_eq_rpow (b₁ ^ 2 + b₂ ^ 2),
            show -(3 - 2 * α) = 2 * α - 3 by ring]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hper_ge (by linarith)
        have hH_ub : H_alpha α Ω ≤
            (5 / 4 : ℝ) * (2 : ℝ) ^ (4 * α - 5) * Real.pi ^ ((1 - 2 * α) / 2) *
              (b₂ / b₁) ^ ((3 - 2 * α) / 2) := by
          rw [H_alpha_def, div_eq_mul_inv, mul_inv]
          have hnum_le := mul_le_mul hT_sqrt hcap_le' (logCap_nonneg _) (by positivity)
          have hden_le := mul_le_mul hvol_rpow hper_rpow
            (inv_nonneg.2 (Real.rpow_nonneg (perim_nonneg _) _))
            (Real.rpow_nonneg (by positivity) (-α))
          have hprod_le := mul_le_mul hnum_le hden_le
            (mul_nonneg (inv_nonneg.2 (Real.rpow_nonneg hA_pos.le _))
              (inv_nonneg.2 (Real.rpow_nonneg hP_pos.le _)))
            (by positivity)
          have hpow1 : (b₁ * b₂) ^ ((3 : ℝ) / 2) =
              b₁ ^ ((3 : ℝ) / 2) * b₂ ^ ((3 : ℝ) / 2) := Real.mul_rpow hb₁.le hb₂.le
          have hpow2 : (Real.pi * (b₁ * b₂) / 4) ^ (-α) =
              Real.pi ^ (-α) * (b₁ ^ (-α) * b₂ ^ (-α)) * (2 : ℝ) ^ (↑(2 : ℕ) * α) := by
            have h1 : Real.pi * (b₁ * b₂) / 4 = (Real.pi * (b₁ * b₂)) * (4 : ℝ)⁻¹ :=
              div_eq_mul_inv _ 4
            rw [h1, Real.mul_rpow (by positivity) (by norm_num),
              Real.mul_rpow Real.pi_pos.le (mul_pos hb₁ hb₂).le,
              Real.mul_rpow hb₁.le hb₂.le, Real.inv_rpow (by norm_num),
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), neg_neg,
              show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have hpow3 : (2 * (b₁ ^ 2 + b₂ ^ 2) ^ (1 / 2 : ℝ)) ^ (2 * α - 3) =
              (2 : ℝ) ^ (2 * α - 3) * (b₁ ^ 2 + b₂ ^ 2) ^ (α - 3 / 2) := by
            rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by positivity) _),
              ← Real.rpow_mul (by positivity : 0 ≤ b₁ ^ 2 + b₂ ^ 2),
              show (1 / 2 : ℝ) * (2 * α - 3) = α - 3 / 2 by ring]
          rw [hpow1, hpow2, hpow3] at hprod_le
          have hsum_sq : (b₁ ^ 2 + b₂ ^ 2) ^ (-(1 / 2 : ℝ)) * (b₁ ^ 2 + b₂ ^ 2) ^ (α - 3 / 2) ≤
              b₁ ^ (2 * α - 4) := by
            rw [← Real.rpow_add (by positivity), show -(1 / 2 : ℝ) + (α - 3 / 2) = α - 2 by ring]
            have h1 : (b₁ ^ 2 + b₂ ^ 2) ^ (α - 2) ≤ (b₁ ^ 2) ^ (α - 2) :=
              Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hb₁) (by linarith [sq_nonneg b₂])
                (by linarith)
            refine h1.trans_eq ?_
            rw [← Real.rpow_natCast b₁ 2, ← Real.rpow_mul hb₁.le]; congr 1; ring
          have hfac_eq :
              (Real.sqrt Real.pi / 2 * (b₁ ^ ((3 : ℝ) / 2) * b₂ ^ ((3 : ℝ) / 2)) *
                  (b₁ ^ 2 + b₂ ^ 2) ^ (-(1 / 2 : ℝ)) * ((5 / 8 : ℝ) * b₁)) *
                (Real.pi ^ (-α) * (b₁ ^ (-α) * b₂ ^ (-α)) * (2 : ℝ) ^ (↑(2 : ℕ) * α) *
                  ((2 : ℝ) ^ (2 * α - 3) * (b₁ ^ 2 + b₂ ^ 2) ^ (α - 3 / 2))) =
              ((5 / 4 : ℝ) * (2 : ℝ) ^ (4 * α - 5) * Real.pi ^ ((1 - 2 * α) / 2) *
                  (b₁ ^ (5 / 2 - α) * b₂ ^ ((3 - 2 * α) / 2))) *
                ((b₁ ^ 2 + b₂ ^ 2) ^ (-(1 / 2 : ℝ)) * (b₁ ^ 2 + b₂ ^ 2) ^ (α - 3 / 2)) := by
            have h2p : (2 : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ (↑(2 : ℕ) * α) * (2 : ℝ) ^ (2 * α - 3) =
                (2 : ℝ) ^ (4 * α - 5) := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1; norm_num; ring
            have hpip : Real.sqrt Real.pi * Real.pi ^ (-α) = Real.pi ^ ((1 - 2 * α) / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; congr 1; ring
            have hb1p : b₁ ^ ((3 : ℝ) / 2) * b₁ * b₁ ^ (-α) = b₁ ^ (5 / 2 - α) := by
              conv_lhs => lhs; rhs; rw [← Real.rpow_one b₁]
              rw [← Real.rpow_add hb₁, ← Real.rpow_add hb₁]; congr 1; ring
            have hb2p : b₂ ^ ((3 : ℝ) / 2) * b₂ ^ (-α) = b₂ ^ ((3 - 2 * α) / 2) := by
              rw [← Real.rpow_add hb₂]; congr 1; ring
            have hc516 : (1 / 2 : ℝ) * (5 / 8 : ℝ) = (5 / 4 : ℝ) * (2 : ℝ) ^ (-2 : ℝ) := by norm_num
            calc _ = ((1 / 2 : ℝ) * (5 / 8 : ℝ) * (2 : ℝ) ^ (↑(2 : ℕ) * α) *
                    (2 : ℝ) ^ (2 * α - 3)) *
                    (Real.sqrt Real.pi * Real.pi ^ (-α)) *
                    ((b₁ ^ ((3 : ℝ) / 2) * b₁ * b₁ ^ (-α)) * (b₂ ^ ((3 : ℝ) / 2) * b₂ ^ (-α))) *
                    ((b₁ ^ 2 + b₂ ^ 2) ^ (-(1 / 2 : ℝ)) * (b₁ ^ 2 + b₂ ^ 2) ^ (α - 3 / 2)) := by
                    ring
              _ = _ := by rw [hc516, mul_assoc (5 / 4 : ℝ), mul_assoc (5 / 4 : ℝ), h2p, hpip,
                    hb1p, hb2p]
          have hfin_eq :
              ((5 / 4 : ℝ) * (2 : ℝ) ^ (4 * α - 5) * Real.pi ^ ((1 - 2 * α) / 2) *
                  (b₁ ^ (5 / 2 - α) * b₂ ^ ((3 - 2 * α) / 2))) * b₁ ^ (2 * α - 4) =
              (5 / 4 : ℝ) * (2 : ℝ) ^ (4 * α - 5) * Real.pi ^ ((1 - 2 * α) / 2) *
                (b₂ / b₁) ^ ((3 - 2 * α) / 2) := by
            have hb1_comb : b₁ ^ (5 / 2 - α) * b₁ ^ (2 * α - 4) =
                (b₁ ^ ((3 - 2 * α) / 2))⁻¹ := by
              rw [← Real.rpow_add hb₁, ← Real.rpow_neg hb₁.le]; congr 1; ring
            rw [Real.div_rpow hb₂.le hb₁.le, div_eq_mul_inv (b₂ ^ _)]
            calc _ = (5 / 4 : ℝ) * (2 : ℝ) ^ (4 * α - 5) * Real.pi ^ ((1 - 2 * α) / 2) *
                  (b₂ ^ ((3 - 2 * α) / 2) * (b₁ ^ (5 / 2 - α) * b₁ ^ (2 * α - 4))) := by ring
              _ = _ := by rw [hb1_comb]
          refine (hprod_le.trans_eq hfac_eq).trans ?_
          exact (mul_le_mul_of_nonneg_left hsum_sq (by positivity)).trans_eq hfin_eq
        have h_comp : (2 : ℝ) ^ ((4 * α - 9) / 2) * Real.pi ^ ((2 * α - 5) / 2) ≤
            (5 / 4 : ℝ) * (2 : ℝ) ^ (4 * α - 5) * Real.pi ^ ((1 - 2 * α) / 2) *
              (b₂ / b₁) ^ ((3 - 2 * α) / 2) := by
          rw [← H_alpha_ballOpen α 0 zero_lt_one]
          exact hH_ge.trans hH_ub
        have hbr_pos : 0 < b₁ / b₂ := div_pos hb₁ hb₂
        have hbr_pow_pos : 0 < (b₁ / b₂) ^ ((3 - 2 * α) / 2) := Real.rpow_pos_of_pos hbr_pos _
        have hmul_br := mul_le_mul_of_nonneg_right h_comp hbr_pow_pos.le
        have hbr_cancel : (b₂ / b₁) ^ ((3 - 2 * α) / 2) * (b₁ / b₂) ^ ((3 - 2 * α) / 2) = 1 := by
          rw [← Real.mul_rpow (div_pos hb₂ hb₁).le hbr_pos.le,
            show (b₂ / b₁) * (b₁ / b₂) = 1 by field_simp [hb₁.ne', hb₂.ne'], Real.one_rpow]
        conv_rhs at hmul_br => rw [mul_assoc, hbr_cancel, mul_one]
        have hbase_pos : 0 < (2 : ℝ) ^ ((4 * α - 9) / 2) * Real.pi ^ ((2 * α - 5) / 2) :=
          mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos Real.pi_pos _)
        have hbr_pow_le : (b₁ / b₂) ^ ((3 - 2 * α) / 2) ≤
            (5 / 4 : ℝ) * (2 : ℝ) ^ ((4 * α - 1) / 2) * Real.pi ^ (3 - 2 * α) := by
          have hdiv := (le_div_iff₀' hbase_pos).2 hmul_br
          refine hdiv.trans_eq ?_
          have h2_c : (2 : ℝ) ^ (4 * α - 5) / (2 : ℝ) ^ ((4 * α - 9) / 2) =
              (2 : ℝ) ^ ((4 * α - 1) / 2) := by
            rw [← Real.rpow_sub (by norm_num)]; congr 1; ring
          have hpi_c : Real.pi ^ ((1 - 2 * α) / 2) / Real.pi ^ ((2 * α - 5) / 2) =
              Real.pi ^ (3 - 2 * α) := by
            rw [← Real.rpow_sub Real.pi_pos]; congr 1; ring
          calc (5 / 4 : ℝ) * (2 : ℝ) ^ (4 * α - 5) * Real.pi ^ ((1 - 2 * α) / 2) /
                ((2 : ℝ) ^ ((4 * α - 9) / 2) * Real.pi ^ ((2 * α - 5) / 2))
              = (5 / 4 : ℝ) * ((2 : ℝ) ^ (4 * α - 5) / (2 : ℝ) ^ ((4 * α - 9) / 2)) *
                  (Real.pi ^ ((1 - 2 * α) / 2) / Real.pi ^ ((2 * α - 5) / 2)) := by ring
            _ = _ := by rw [h2_c, hpi_c]
        have hDr_pos : 0 < D / r := div_pos hD_pos hr_pos
        have hDr_pow_le : (D / r) ^ ((3 - 2 * α) / 2) ≤
            (5 / 4 : ℝ) * (2 : ℝ) ^ (5 / 2 : ℝ) * Real.pi ^ (3 - 2 * α) := by
          have h1 : (D / r) ^ ((3 - 2 * α) / 2) ≤ (4 * (b₁ / b₂)) ^ ((3 - 2 * α) / 2) :=
            Real.rpow_le_rpow hDr_pos.le hDr_le_4 (by positivity)
          rw [Real.mul_rpow (by norm_num) hbr_pos.le,
            show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            show (↑(2 : ℕ) : ℝ) * ((3 - 2 * α) / 2) = 3 - 2 * α by norm_num; ring] at h1
          have h2 := mul_le_mul_of_nonneg_left hbr_pow_le
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 - 2 * α))
          refine (h1.trans h2).trans_eq ?_
          have h2c : (2 : ℝ) ^ (3 - 2 * α) * (2 : ℝ) ^ ((4 * α - 1) / 2) =
              (2 : ℝ) ^ (5 / 2 : ℝ) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          calc (2 : ℝ) ^ (3 - 2 * α) *
                ((5 / 4 : ℝ) * (2 : ℝ) ^ ((4 * α - 1) / 2) * Real.pi ^ (3 - 2 * α))
              = (5 / 4 : ℝ) * ((2 : ℝ) ^ (3 - 2 * α) * (2 : ℝ) ^ ((4 * α - 1) / 2)) *
                  Real.pi ^ (3 - 2 * α) := by ring
            _ = _ := by rw [h2c]
        have hc54_le : (5 / 4 : ℝ) * (2 : ℝ) ^ (5 / 2 : ℝ) ≤ (2 : ℝ) ^ ((3 + 2 * α) / 2) := by
          have hsq50 : ((5 / 4 : ℝ) * (2 : ℝ) ^ (5 / 2 : ℝ)) ^ 2 = 50 := by
            rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (5 / 2 : ℝ)) 2,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
          have h50_root : (5 / 4 : ℝ) * (2 : ℝ) ^ (5 / 2 : ℝ) = (50 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow, ← hsq50, Real.sqrt_sq (by positivity)]
          have h50_8 : (50 : ℝ) ^ (1 / 2 : ℝ) = ((50 : ℝ) ^ (4 : ℕ)) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast (50 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
            norm_num
          have h2_23 : ((2 : ℝ) ^ (23 : ℕ)) ^ (1 / 8 : ℝ) = (2 : ℝ) ^ (23 / 8 : ℝ) := by
            rw [← Real.rpow_natCast (2 : ℝ) 23, ← Real.rpow_mul (by norm_num)]
            norm_num
          have h1 : (5 / 4 : ℝ) * (2 : ℝ) ^ (5 / 2 : ℝ) ≤ (2 : ℝ) ^ (23 / 8 : ℝ) := by
            rw [h50_root, h50_8, ← h2_23]
            exact Real.rpow_le_rpow (by positivity) fifty_pow_four_le (by norm_num)
          have h2 : (2 : ℝ) ^ (23 / 8 : ℝ) ≤ (2 : ℝ) ^ ((3 + 2 * α) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
          exact h1.trans h2
        have hDr_pow_target : (D / r) ^ ((3 - 2 * α) / 2) ≤
            ((2 : ℝ) ^ ((3 + 2 * α) / (3 - 2 * α)) * Real.pi ^ 2) ^ ((3 - 2 * α) / 2) := by
          have h1 := mul_le_mul_of_nonneg_right hc54_le
            (Real.rpow_nonneg Real.pi_pos.le (3 - 2 * α))
          refine (hDr_pow_le.trans h1).trans_eq ?_
          rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (sq_nonneg _),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast Real.pi 2,
            ← Real.rpow_mul Real.pi_pos.le]
          have h2e : (3 + 2 * α) / (3 - 2 * α) * ((3 - 2 * α) / 2) = (3 + 2 * α) / 2 := by
            field_simp [hδ_pos.ne']
          have hpe : (↑(2 : ℕ) : ℝ) * ((3 - 2 * α) / 2) = 3 - 2 * α := by norm_num; ring
          rw [h2e, hpe]
        have hinv := Real.rpow_le_rpow (Real.rpow_nonneg hDr_pos.le _) hDr_pow_target
          (inv_pos.2 (by positivity : 0 < (3 - 2 * α) / 2)).le
        rw [← Real.rpow_mul hDr_pos.le, ← Real.rpow_mul (by positivity),
          mul_inv_cancel₀ (by positivity : (3 - 2 * α) / 2 ≠ 0), Real.rpow_one, Real.rpow_one]
          at hinv
        exact hinv

end

end

end Papers.arxiv_2109_04915
