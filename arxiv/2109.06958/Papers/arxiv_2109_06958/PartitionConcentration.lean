module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06958.PartitionChernoff

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Concentration of Summed Rectangular TSP Costs

This module proves `sum_tspCost_congruent_rects_aas`, giving two-sided a.a.s. concentration of
the total optimal TSP cost summed over `O(√n)` pairwise disjoint congruent rectangles inside
`[0, 1]²`, used in both `LowerBoundOPT.lean` (`lem:OPT-better`) and `LowerBoundITP.lean`
(`lem:ITP-tight`).
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

public section

namespace Papers.arxiv_2109_06958

section PartitionConcentration

/-! ### 1. Deterministic rectangle side-length and conditioned Chebyshev helpers -/

private theorem rect_dims_le_one_of_halfOpen_sub {R : Rect}
    (hw : 0 < R.w) (hh : 0 < R.h) (hsub : R.halfOpen ⊆ unitSquare) :
    R.w ≤ 1 ∧ R.h ≤ 1 := by
  have hx0_le : R.x0 + R.w ≤ 1 ∧ 0 ≤ R.x0 := by
    have hpt : ∀ t ∈ Set.Ico R.x0 (R.x0 + R.w), t ∈ Set.Icc (0 : ℝ) 1 := by
      intro t ht
      have hp : WithLp.toLp 2 ![t, R.y0] ∈ R.halfOpen := by
        rw [Rect.mem_halfOpen_iff]
        exact ⟨ht, ⟨le_rfl, by change R.y0 < R.y0 + R.h; linarith⟩⟩
      exact (mem_unitSquare_iff.mp (hsub hp)).1
    have h0 := (hpt R.x0 ⟨le_rfl, by linarith⟩).1
    have h1 : R.x0 + R.w ≤ 1 := by
      by_contra hgt; push Not at hgt
      let t := max R.x0 ((1 + (R.x0 + R.w)) / 2)
      have ht_le1 := (hpt t ⟨le_max_left _ _, max_lt (by linarith) (by linarith)⟩).2
      linarith [le_max_right R.x0 ((1 + (R.x0 + R.w)) / 2)]
    exact ⟨h1, h0⟩
  have hy0_le : R.y0 + R.h ≤ 1 ∧ 0 ≤ R.y0 := by
    have hpt : ∀ t ∈ Set.Ico R.y0 (R.y0 + R.h), t ∈ Set.Icc (0 : ℝ) 1 := by
      intro t ht
      have hp : WithLp.toLp 2 ![R.x0, t] ∈ R.halfOpen := by
        rw [Rect.mem_halfOpen_iff]
        exact ⟨⟨le_rfl, by change R.x0 < R.x0 + R.w; linarith⟩, ht⟩
      exact (mem_unitSquare_iff.mp (hsub hp)).2
    have h0 := (hpt R.y0 ⟨le_rfl, by linarith⟩).1
    have h1 : R.y0 + R.h ≤ 1 := by
      by_contra hgt; push Not at hgt
      let t := max R.y0 ((1 + (R.y0 + R.h)) / 2)
      have ht_le1 := (hpt t ⟨le_max_left _ _, max_lt (by linarith) (by linarith)⟩).2
      linarith [le_max_right R.y0 ((1 + (R.y0 + R.h)) / 2)]
    exact ⟨h1, h0⟩
  exact ⟨by linarith, by linarith⟩

private theorem rect_conditioned_tail_le
    {n K : ℕ} (hn1 : 1 ≤ n)
    (R : Fin K → Rect) {w h C_K c_A C_A h₀ η δ B₀ : ℝ}
    (hcA : 0 < c_A) (hCA : c_A ≤ C_A) (hh₀ : 0 < h₀)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4) (hδ : 0 < δ)
    (hB0_eq : B₀ = 3 * Real.sqrt (2 * C_A ^ 2) + 6)
    (hη_mul : η * (C_K * (2 * C_A) * tspBeta) ≤ δ / 4)
    (hKn : (K : ℝ) ≤ C_K * Real.sqrt (n : ℝ))
    (hw : 0 < w) (hh : 0 < h)
    (hdims : ∀ j : Fin K, (R j).w = w ∧ (R j).h = h)
    (hsub : ∀ j : Fin K, (R j).halfOpen ⊆ unitSquare)
    (harea_lo : c_A / Real.sqrt (n : ℝ) ≤ w * h)
    (harea_hi : w * h ≤ C_A / Real.sqrt (n : ℝ))
    (hγ_lo : (1 - η / 4) * Real.sqrt (w * h) ≤ w * min 1 (1 / (w * h₀ / h)) * Real.sqrt h₀)
    (hγ_hi : w * max 1 (1 / (w * h₀ / h)) * Real.sqrt h₀ ≤ (1 + η / 4) * Real.sqrt (w * h))
    {r₀ : ℕ} (hr0_n : (r₀ : ℝ) ≤ (1 / 2) * c_A * Real.sqrt (n : ℝ))
    (hr₀ : ∀ r ≥ r₀,
      |(∫ y : Fin r → Plane, tspCostFin r y
          ∂Measure.pi (fun _ : Fin r ↦
            uniformMeasure (Rect.mk 0 1 0 h₀ zero_le_one (le_of_lt hh₀)).toSet)) /
        Real.sqrt (h₀ * (r : ℝ)) - tspBeta| < η * tspBeta / 4)
    (piece : Fin (K + 1) → Set Plane)
    (hpiece_cast : ∀ j : Fin K, piece j.castSucc = (R j).halfOpen)
    (hpiece_meas : ∀ l, MeasurableSet (piece l))
    (hpiece_disj : Pairwise (fun l₁ l₂ : Fin (K + 1) ↦ Disjoint (piece l₁) (piece l₂)))
    (μPiece : Fin (K + 1) → Measure Plane)
    [∀ l, IsProbabilityMeasure (μPiece l)]
    (hμPiece_eq : ∀ l, volume (piece l) ≠ 0 → μPiece l = uniformMeasure (piece l))
    (c : Fin n → Fin (K + 1))
    (hwi_ne : ∀ i : Fin n, volume (piece (c i)) ≠ 0)
    (hc_good : ∀ j : Fin K,
      (1 / 2) * (R j).area * (n : ℝ) <
        ((Finset.univ.filter (fun i : Fin n ↦ c i = j.castSucc)).card : ℝ) ∧
      ((Finset.univ.filter (fun i : Fin n ↦ c i = j.castSucc)).card : ℝ) <
        (3 / 2) * (R j).area * (n : ℝ)) :
    (Measure.pi (fun i : Fin n ↦ μPiece (c i))).real
      { x : Fin n → Plane |
        |∑ j : Fin K,
            tspCost ((@Finset.filter (Fin n) (fun i ↦ x i ∈ (R j).halfOpen)
              (Classical.decPred _) Finset.univ).image x) -
          tspBeta * Real.sqrt (w * h) *
            ∑ j : Fin K,
              Real.sqrt ((@Finset.filter (Fin n) (fun i ↦ x i ∈ (R j).halfOpen)
                (Classical.decPred _) Finset.univ).card : ℝ)| ≤
          δ * Real.sqrt (n : ℝ) }ᶜ ≤
      C_K * B₀ ^ 2 / ((δ / 2) ^ 2 * Real.sqrt (n : ℝ)) := by
  classical
  have hbeta_pos : 0 < tspBeta := lt_trans (by rw [betaLower_eq]; norm_num) betaLower_lt_tspBeta
  have hCA_pos : 0 < C_A := lt_of_lt_of_le hcA hCA
  have hB0_nn : 0 ≤ B₀ := by rw [hB0_eq]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set Q_c : Measure (Fin n → Plane) := Measure.pi (fun i : Fin n ↦ μPiece (c i))
  have : IsProbabilityMeasure Q_c := by dsimp only [Q_c]; infer_instance
  let R₀ : Rect := ⟨0, 1, 0, h₀, zero_le_one, le_of_lt hh₀⟩
  let Ij (j : Fin K) : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ c i = j.castSucc)
  let fj (j : Fin K) (x : Fin n → Plane) : ℝ := min (tspCost ((Ij j).image x)) B₀
  have hfj_meas : ∀ j : Fin K, Measurable (fj j) := fun j ↦ by
    have heq : (fun x : Fin n → Plane ↦ tspCost ((Ij j).image x)) =
        fun x ↦ tspCostFin (Ij j).card
          (fun k : Fin (Ij j).card ↦ x ((Ij j).equivFin.symm k).1) := by
      funext x
      rw [tspCostFin_eq]
      congr 1; ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨(Ij j).equivFin ⟨i, hi⟩, by simp⟩
      · rintro ⟨k, rfl⟩; exact ⟨((Ij j).equivFin.symm k).1, ((Ij j).equivFin.symm k).2, rfl⟩
    have hcomp : Measurable (fun x : Fin n → Plane ↦ tspCost ((Ij j).image x)) := by
      rw [heq]
      exact (measurable_tspCostFin (Ij j).card).comp
        (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply ((Ij j).equivFin.symm k).1)
    exact hcomp.min measurable_const
  have hfj_bd : ∀ j x, 0 ≤ fj j x ∧ fj j x ≤ B₀ := fun j x ↦
    ⟨le_min (tspCost_nonneg _) hB0_nn, min_le_right _ _⟩
  have hfj_dep : ∀ j x y, (∀ i, c i = j.castSucc → x i = y i) → fj j x = fj j y := by
    intro j x y hxy
    dsimp only [fj]
    congr 2
    exact Finset.image_congr fun i hi ↦ hxy i (Finset.mem_filter.mp hi).2
  have hae_mem : ∀ᵐ x ∂Q_c, ∀ i : Fin n, x i ∈ piece (c i) := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have h1 : ∀ᵐ p : Plane ∂μPiece (c i), p ∈ piece (c i) := by
      rw [ae_iff]
      change μPiece (c i) (piece (c i))ᶜ = 0
      rw [hμPiece_eq (c i) (hwi_ne i), uniformMeasure_eq, smul_apply,
        Measure.restrict_apply (hpiece_meas (c i)).compl, Set.compl_inter_self,
        measure_empty, smul_zero]
    exact (measurePreserving_eval (fun i : Fin n ↦ μPiece (c i)) i).quasiMeasurePreserving.ae h1
  have hrect_le_B0 : ∀ j : Fin K, ∀ x : Fin n → Plane, (∀ i, x i ∈ piece (c i)) →
      tspCost ((Ij j).image x) ≤ B₀ := by
    intro j x hx
    have hmem : ∀ p ∈ (Ij j).image x, p ∈ (R j).toSet := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      have hci : c i = j.castSucc := (Finset.mem_filter.mp hi).2
      have h1 := hx i
      rw [hci, hpiece_cast j] at h1
      exact (R j).halfOpen_subset_toSet h1
    have hle := tspCost_rect_le hmem
    have hdim := hdims j
    have hwh_le1 : w ≤ 1 ∧ h ≤ 1 := by
      have h1 := rect_dims_le_one_of_halfOpen_sub
        (by rw [hdim.1]; exact hw) (by rw [hdim.2]; exact hh) (hsub j)
      rwa [hdim.1, hdim.2] at h1
    have hcard_le : (((Ij j).image x).card : ℝ) ≤ (3 / 2) * (w * h) * (n : ℝ) := by
      have h1 : (((Ij j).image x).card : ℝ) ≤ ((Ij j).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      have h2 := (hc_good j).2
      rw [Rect.area_eq, hdim.1, hdim.2] at h2
      linarith
    have ha2 : (w * h) ^ 2 * (n : ℝ) ≤ C_A ^ 2 := by
      have h1 : (w * h) ^ 2 ≤ (C_A / Real.sqrt (n : ℝ)) ^ 2 :=
        sq_le_sq' (by linarith [mul_pos hw hh, div_pos hCA_pos hsq_pos]) harea_hi
      rw [div_pow, Real.sq_sqrt (le_of_lt hn_pos)] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hn_pos)
      rwa [div_mul_cancel₀ _ hn_pos.ne'] at h2
    have hprod_le : w * h * (((Ij j).image x).card : ℝ) ≤ 2 * C_A ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_left hcard_le (mul_pos hw hh).le
      have h4 : w * h * (3 / 2 * (w * h) * (n : ℝ)) = (3 / 2) * ((w * h) ^ 2 * (n : ℝ)) := by ring
      nlinarith [sq_nonneg C_A]
    rw [hdim.1, hdim.2] at hle
    have hsq := Real.sqrt_le_sqrt hprod_le
    rw [hB0_eq]; linarith
  have hmean_diff : |∑ j : Fin K, (∫ x, fj j x ∂Q_c) -
      tspBeta * Real.sqrt (w * h) * ∑ j : Fin K, Real.sqrt ((Ij j).card : ℝ)| ≤
      (δ / 2) * Real.sqrt (n : ℝ) := by
    have hterm_diff : ∀ j : Fin K,
        |(∫ x, fj j x ∂Q_c) - tspBeta * Real.sqrt (w * h) * Real.sqrt ((Ij j).card : ℝ)| ≤
          η * tspBeta * Real.sqrt (w * h * ((Ij j).card : ℝ)) := by
      intro j
      set r := (Ij j).card
      have hr_ge : r₀ ≤ r := by
        have h1 := (hc_good j).1
        rw [Rect.area_eq, (hdims j).1, (hdims j).2] at h1
        have h2 : c_A * Real.sqrt (n : ℝ) ≤ w * h * (n : ℝ) := by
          have hsq := Real.mul_self_sqrt (le_of_lt hn_pos)
          calc c_A * Real.sqrt (n : ℝ)
              = (c_A / Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
                field_simp [hsq_pos.ne']
            _ = (c_A / Real.sqrt (n : ℝ)) * (n : ℝ) := by rw [hsq]
            _ ≤ w * h * (n : ℝ) := mul_le_mul_of_nonneg_right harea_lo (le_of_lt hn_pos)
        have h3 : (r₀ : ℝ) < (r : ℝ) := by linarith
        exact le_of_lt (by exact_mod_cast h3)
      have hmap_j : Q_c.map (fun (x : Fin n → Plane) (k : Fin r) ↦ x ((Ij j).equivFin.symm k).1) =
          Measure.pi (fun _ : Fin r ↦ uniformMeasure (R j).halfOpen) := by
        have hemb : Function.Injective (fun k : Fin r ↦ ((Ij j).equivFin.symm k).1) :=
          Subtype.val_injective.comp (Ij j).equivFin.symm.injective
        have hmp := TauCeti.measurePreserving_pi_comp_embedding
          (fun i : Fin n ↦ μPiece (c i)) ⟨fun k : Fin r ↦ ((Ij j).equivFin.symm k).1, hemb⟩
        have heq_μ : (fun k : Fin r ↦ μPiece (c ((Ij j).equivFin.symm k).1)) =
            fun _ : Fin r ↦ uniformMeasure (R j).halfOpen := by
          funext k
          have hci : c ((Ij j).equivFin.symm k).1 = j.castSucc :=
            (Finset.mem_filter.mp ((Ij j).equivFin.symm k).2).2
          rw [hμPiece_eq _ (hwi_ne _), hci, hpiece_cast j]
        dsimp only [Q_c]
        exact hmp.map_eq.trans (congrArg Measure.pi heq_μ)
      have hint_fj : ∫ x, fj j x ∂Q_c =
          ∫ y : Fin r → Plane, tspCostFin r y
            ∂Measure.pi (fun _ : Fin r ↦ uniformMeasure (R j).halfOpen) := by
        have hae_fj : (fun x ↦ fj j x) =ᵐ[Q_c]
            fun x ↦ tspCostFin r (fun k : Fin r ↦ x ((Ij j).equivFin.symm k).1) := by
          filter_upwards [hae_mem] with x hx
          dsimp only [fj]
          rw [min_eq_left (hrect_le_B0 j x hx), tspCostFin_eq]
          congr 1; ext p
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact ⟨(Ij j).equivFin ⟨i, hi⟩, by simp⟩
          · rintro ⟨k, rfl⟩; exact ⟨((Ij j).equivFin.symm k).1, ((Ij j).equivFin.symm k).2, rfl⟩
        rw [integral_congr_ae hae_fj, ← hmap_j,
          integral_map (measurable_pi_iff.mpr fun k ↦
            measurable_pi_apply ((Ij j).equivFin.symm k).1).aemeasurable
            (measurable_tspCostFin r).aestronglyMeasurable]
      rw [hint_fj]
      have hst := expect_tspCost_rect_stretch_bounds (R := R j)
        (by rw [(hdims j).1]; exact hw) (by rw [(hdims j).2]; exact hh) hh₀ r
      rw [(hdims j).1, (hdims j).2] at hst
      set μR0 : ℝ := ∫ y : Fin r → Plane, tspCostFin r y
        ∂Measure.pi (fun _ : Fin r ↦ uniformMeasure R₀.toSet)
      have hball := hr₀ r hr_ge
      have hr_pos : (0 : ℝ) < (r : ℝ) := by
        have h1 := (hc_good j).1
        have harea_pos : 0 < (R j).area := by
          rw [Rect.area_eq, (hdims j).1, (hdims j).2]; exact mul_pos hw hh
        linarith [mul_pos (mul_pos (show (0 : ℝ) < 1 / 2 by norm_num) harea_pos) hn_pos]
      have hsq_hr : 0 < Real.sqrt (h₀ * (r : ℝ)) := Real.sqrt_pos.mpr (mul_pos hh₀ hr_pos)
      have hμ_lo : (1 - η / 4) * tspBeta * Real.sqrt (h₀ * (r : ℝ)) ≤ μR0 := by
        have h1 : (1 - η / 4) * tspBeta < μR0 / Real.sqrt (h₀ * (r : ℝ)) := by
          have := (abs_lt.mp hball).1; linarith
        exact le_of_lt ((lt_div_iff₀ hsq_hr).mp h1)
      have hμ_hi : μR0 ≤ (1 + η / 4) * tspBeta * Real.sqrt (h₀ * (r : ℝ)) := by
        have h1 : μR0 / Real.sqrt (h₀ * (r : ℝ)) < (1 + η / 4) * tspBeta := by
          have := (abs_lt.mp hball).2; linarith
        exact le_of_lt ((div_lt_iff₀ hsq_hr).mp h1)
      have hsq1 : Real.sqrt (h₀ * (r : ℝ)) = Real.sqrt h₀ * Real.sqrt (r : ℝ) :=
        Real.sqrt_mul (le_of_lt hh₀) _
      have hsq2 : Real.sqrt (w * h * (r : ℝ)) = Real.sqrt (w * h) * Real.sqrt (r : ℝ) :=
        Real.sqrt_mul (mul_pos hw hh).le _
      have hlo_all : (1 - η) * tspBeta * Real.sqrt (w * h * (r : ℝ)) ≤
          ∫ y : Fin r → Plane, tspCostFin r y
            ∂Measure.pi (fun _ : Fin r ↦ uniformMeasure (R j).halfOpen) := by
        have h1 : (1 - η / 4) ^ 2 * tspBeta * Real.sqrt (w * h * (r : ℝ)) ≤
            w * min 1 (1 / (w * h₀ / h)) * μR0 := by
          have hmin_nn : 0 ≤ w * min 1 (1 / (w * h₀ / h)) :=
            mul_nonneg (le_of_lt hw) (le_min zero_le_one (by positivity))
          have hstep1 := mul_le_mul_of_nonneg_left hμ_lo hmin_nn
          have hstep2 := mul_le_mul_of_nonneg_right hγ_lo
            (mul_nonneg (show 0 ≤ (1 - η / 4) * tspBeta by nlinarith only [hη_le, hbeta_pos])
              (Real.sqrt_nonneg (r : ℝ)))
          rw [hsq1] at hstep1; rw [hsq2]
          have hrew1 : w * min 1 (1 / (w * h₀ / h)) *
              ((1 - η / 4) * tspBeta * (Real.sqrt h₀ * Real.sqrt (r : ℝ))) =
              (w * min 1 (1 / (w * h₀ / h)) * Real.sqrt h₀) *
              ((1 - η / 4) * tspBeta * Real.sqrt (r : ℝ)) := by ring
          have hrew2 : (1 - η / 4) * Real.sqrt (w * h) *
              ((1 - η / 4) * tspBeta * Real.sqrt (r : ℝ)) =
              (1 - η / 4) ^ 2 * tspBeta * (Real.sqrt (w * h) * Real.sqrt (r : ℝ)) := by ring
          linarith only [hstep1, hstep2, hrew1, hrew2]
        have h1m : 1 - η ≤ (1 - η / 4) ^ 2 := by nlinarith only [hη_pos, hη_le]
        exact le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1m (le_of_lt hbeta_pos)) (Real.sqrt_nonneg _))
          (h1.trans hst.1)
      have hhi_all : (∫ y : Fin r → Plane, tspCostFin r y
            ∂Measure.pi (fun _ : Fin r ↦ uniformMeasure (R j).halfOpen)) ≤
          (1 + η) * tspBeta * Real.sqrt (w * h * (r : ℝ)) := by
        have h1 : w * max 1 (1 / (w * h₀ / h)) * μR0 ≤
            (1 + η / 4) ^ 2 * tspBeta * Real.sqrt (w * h * (r : ℝ)) := by
          have hmax_nn : 0 ≤ w * max 1 (1 / (w * h₀ / h)) :=
            mul_nonneg (le_of_lt hw) (le_trans zero_le_one (le_max_left _ _))
          have hstep1 := mul_le_mul_of_nonneg_left hμ_hi hmax_nn
          have hstep2 := mul_le_mul_of_nonneg_right hγ_hi
            (mul_nonneg (show 0 ≤ (1 + η / 4) * tspBeta by positivity) (Real.sqrt_nonneg (r : ℝ)))
          rw [hsq1] at hstep1; rw [hsq2]
          have hrew1 : w * max 1 (1 / (w * h₀ / h)) *
              ((1 + η / 4) * tspBeta * (Real.sqrt h₀ * Real.sqrt (r : ℝ))) =
              (w * max 1 (1 / (w * h₀ / h)) * Real.sqrt h₀) *
              ((1 + η / 4) * tspBeta * Real.sqrt (r : ℝ)) := by ring
          have hrew2 : (1 + η / 4) * Real.sqrt (w * h) *
              ((1 + η / 4) * tspBeta * Real.sqrt (r : ℝ)) =
              (1 + η / 4) ^ 2 * tspBeta * (Real.sqrt (w * h) * Real.sqrt (r : ℝ)) := by ring
          linarith only [hstep1, hstep2, hrew1, hrew2]
        have h1p : (1 + η / 4) ^ 2 ≤ 1 + η := by nlinarith only [hη_pos, hη_le]
        exact (hst.2.trans h1).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1p (le_of_lt hbeta_pos)) (Real.sqrt_nonneg _))
      rw [abs_le, hsq2]
      rw [hsq2] at hlo_all hhi_all
      constructor <;> linarith only [hlo_all, hhi_all,
        show tspBeta * Real.sqrt (w * h) * Real.sqrt (r : ℝ) =
          tspBeta * (Real.sqrt (w * h) * Real.sqrt (r : ℝ)) by ring]
    have hsum_err :
        |∑ j : Fin K, (∫ x, fj j x ∂Q_c) -
          tspBeta * Real.sqrt (w * h) * ∑ j : Fin K, Real.sqrt ((Ij j).card : ℝ)| ≤
        ∑ j : Fin K, η * tspBeta * Real.sqrt (w * h * ((Ij j).card : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm_diff j)
    have hterm_ub : ∀ j : Fin K, Real.sqrt (w * h * ((Ij j).card : ℝ)) ≤ 2 * C_A := fun j ↦ by
      have h1 := (hc_good j).2
      rw [Rect.area_eq, (hdims j).1, (hdims j).2] at h1
      have ha2 : (w * h) ^ 2 * (n : ℝ) ≤ C_A ^ 2 := by
        have h2 : (w * h) ^ 2 ≤ (C_A / Real.sqrt (n : ℝ)) ^ 2 :=
          sq_le_sq' (by linarith [mul_pos hw hh, div_pos hCA_pos hsq_pos]) harea_hi
        rw [div_pow, Real.sq_sqrt (le_of_lt hn_pos)] at h2
        have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hn_pos)
        rwa [div_mul_cancel₀ _ hn_pos.ne'] at h3
      have hwh_le_C : w * h * ((Ij j).card : ℝ) ≤ (2 * C_A) ^ 2 := by
        have h2 := mul_le_mul_of_nonneg_left (le_of_lt h1) (mul_pos hw hh).le
        nlinarith [sq_nonneg C_A,
          show w * h * (3 / 2 * (w * h) * (n : ℝ)) = 3 / 2 * ((w * h) ^ 2 * (n : ℝ)) by ring]
      have hsq := Real.sqrt_le_sqrt hwh_le_C
      rwa [Real.sqrt_sq (by positivity)] at hsq
    calc |∑ j : Fin K, (∫ x, fj j x ∂Q_c) -
            tspBeta * Real.sqrt (w * h) * ∑ j : Fin K, Real.sqrt ((Ij j).card : ℝ)|
        ≤ ∑ j : Fin K, η * tspBeta * Real.sqrt (w * h * ((Ij j).card : ℝ)) := hsum_err
      _ ≤ ∑ _j : Fin K, η * tspBeta * (2 * C_A) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm_ub j) (by positivity)
      _ = (K : ℝ) * (η * tspBeta * (2 * C_A)) := by simp
      _ ≤ (C_K * Real.sqrt (n : ℝ)) * (η * tspBeta * (2 * C_A)) :=
          mul_le_mul_of_nonneg_right hKn (by positivity)
      _ = (η * (C_K * (2 * C_A) * tspBeta)) * Real.sqrt (n : ℝ) := by ring
      _ ≤ (δ / 4) * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right hη_mul (le_of_lt hsq_pos)
      _ ≤ (δ / 2) * Real.sqrt (n : ℝ) := by nlinarith only [hδ, hsq_pos]
  have hcheb := disjoint_block_chebyshev (fun i : Fin n ↦ μPiece (c i)) c fj hB0_nn
    (show 0 < (δ / 2) * Real.sqrt (n : ℝ) by positivity) hfj_meas hfj_bd hfj_dep
  let Sbad : Set (Fin n → Plane) := { x : Fin n → Plane |
    |∑ j : Fin K,
        tspCost ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R j).halfOpen)).image x) -
      tspBeta * Real.sqrt (w * h) *
        ∑ j : Fin K,
          Real.sqrt ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R j).halfOpen)).card : ℝ)| ≤
      δ * Real.sqrt (n : ℝ) }ᶜ
  let Scheb : Set (Fin n → Plane) := { x : Fin n → Plane |
    (δ / 2) * Real.sqrt (n : ℝ) ≤ |∑ j : Fin K, (fj j x - ∫ y, fj j y ∂Q_c)| }
  have hsub_ae : Sbad ≤ᵐ[Q_c] Scheb := by
    filter_upwards [hae_mem] with x hx hxbad
    have hfilt_eq : ∀ j : Fin K,
        Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R j).halfOpen) = Ij j := fun j ↦ by
      ext i
      simp only [Ij, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hxj
        by_contra hne
        exact Set.disjoint_left.mp (hpiece_disj hne) (hx i) (by rw [hpiece_cast j]; exact hxj)
      · intro hEq
        have h1 := hx i
        rwa [hEq, hpiece_cast j] at h1
    have hfj_eq : ∀ j : Fin K,
        fj j x = tspCost ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R j).halfOpen)).image x) :=
      fun j ↦ by
        dsimp only [fj]
        rw [hfilt_eq j, min_eq_left (hrect_le_B0 j x hx)]
    have hgt : δ * Real.sqrt (n : ℝ) <
        |∑ j : Fin K, fj j x -
          tspBeta * Real.sqrt (w * h) * ∑ j : Fin K, Real.sqrt ((Ij j).card : ℝ)| := by
      simp only [Sbad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hxbad
      have h1 : ∑ j : Fin K,
            tspCost ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R j).halfOpen)).image x) =
          ∑ j : Fin K, fj j x := Finset.sum_congr rfl fun j _ ↦ (hfj_eq j).symm
      have h2 : ∑ j : Fin K,
            Real.sqrt ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R j).halfOpen)).card : ℝ) =
          ∑ j : Fin K, Real.sqrt ((Ij j).card : ℝ) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hfilt_eq j]
      rw [h1, h2] at hxbad
      exact hxbad
    have htri : |∑ j : Fin K, fj j x -
          tspBeta * Real.sqrt (w * h) * ∑ j : Fin K, Real.sqrt ((Ij j).card : ℝ)| ≤
        |∑ j : Fin K, (fj j x - ∫ y, fj j y ∂Q_c)| +
        |∑ j : Fin K, (∫ y, fj j y ∂Q_c) -
          tspBeta * Real.sqrt (w * h) * ∑ j : Fin K, Real.sqrt ((Ij j).card : ℝ)| := by
      rw [Finset.sum_sub_distrib]
      simpa only [sub_add_sub_cancel] using abs_add_le
        (∑ j : Fin K, fj j x - ∑ j : Fin K, ∫ y, fj j y ∂Q_c)
        (∑ j : Fin K, (∫ y, fj j y ∂Q_c) -
          tspBeta * Real.sqrt (w * h) * ∑ j : Fin K, Real.sqrt ((Ij j).card : ℝ))
    change (δ / 2) * Real.sqrt (n : ℝ) ≤ |∑ j : Fin K, (fj j x - ∫ y, fj j y ∂Q_c)|
    linarith only [hgt, htri, hmean_diff]
  have hmeas_le : Q_c.real Sbad ≤ Q_c.real Scheb :=
    (ENNReal.toReal_le_toReal (measure_ne_top Q_c _) (measure_ne_top Q_c _)).mpr
      (measure_mono_ae hsub_ae)
  have hnum_le : (K : ℝ) * B₀ ^ 2 / ((δ / 2) * Real.sqrt (n : ℝ)) ^ 2 ≤
      C_K * B₀ ^ 2 / ((δ / 2) ^ 2 * Real.sqrt (n : ℝ)) := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
    have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hn_pos)
    calc (K : ℝ) * B₀ ^ 2 / ((δ / 2) ^ 2 * (n : ℝ))
        ≤ (C_K * Real.sqrt (n : ℝ)) * B₀ ^ 2 / ((δ / 2) ^ 2 * (n : ℝ)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hKn (sq_nonneg B₀)) (by positivity)
      _ = (C_K * Real.sqrt (n : ℝ)) * B₀ ^ 2 /
            ((δ / 2) ^ 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) := by rw [hsq_n]
      _ = C_K * B₀ ^ 2 / ((δ / 2) ^ 2 * Real.sqrt (n : ℝ)) := by
          field_simp [hsq_pos.ne']
  exact (hmeas_le.trans hcheb).trans hnum_le

/-! ### 2. Two-sided concentration of summed TSP costs over congruent rectangles -/

/-- Two-sided a.a.s. concentration of the total optimal TSP cost summed over `O(√n)` pairwise
disjoint congruent rectangles inside `[0, 1]²` around `tspBeta * √(w * h) * ∑_j √|V ∩ R_j|`,
together with null-measurability of the event sequence. -/
theorem sum_tspCost_congruent_rects_aas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare)
    (K : ℕ → ℕ) (R : (n : ℕ) → Fin (K n) → Rect)
    (w h : ℕ → ℝ) {C_K c_A C_A h₀ : ℝ}
    (hCK : 0 < C_K) (hcA : 0 < c_A) (hCA : c_A ≤ C_A) (hh₀ : 0 < h₀)
    (hK_le : ∀ᶠ n in atTop, (K n : ℝ) ≤ C_K * Real.sqrt (n : ℝ))
    (hwh_pos : ∀ᶠ n in atTop, 0 < w n ∧ 0 < h n)
    (hR_dims : ∀ᶠ n in atTop, ∀ j : Fin (K n), (R n j).w = w n ∧ (R n j).h = h n)
    (hR_sub : ∀ᶠ n in atTop, ∀ j : Fin (K n), (R n j).halfOpen ⊆ unitSquare)
    (hR_disj : ∀ᶠ n in atTop, ∀ i j : Fin (K n), i ≠ j →
      Disjoint (R n i).halfOpen (R n j).halfOpen)
    (harea : ∀ᶠ (n : ℕ) in atTop, c_A / Real.sqrt (n : ℝ) ≤ w n * h n ∧
      w n * h n ≤ C_A / Real.sqrt (n : ℝ))
    (haspect : Tendsto (fun n ↦ h n / w n) atTop (𝓝 h₀))
    {δ : ℝ} (hδ : 0 < δ) :
    EventAAS P (fun n ↦ { ω |
      |∑ j : Fin (K n),
          tspCost (@Finset.filter Plane (fun p ↦ p ∈ (R n j).halfOpen)
            (Classical.decPred _) (sampleFinset X n ω)) -
        tspBeta * Real.sqrt (w n * h n) *
          ∑ j : Fin (K n),
            Real.sqrt ((@Finset.filter Plane (fun p ↦ p ∈ (R n j).halfOpen)
              (Classical.decPred _) (sampleFinset X n ω)).card : ℝ)| ≤
        δ * Real.sqrt (n : ℝ) }) ∧
    (∀ n, NullMeasurableSet { ω |
      |∑ j : Fin (K n),
          tspCost (@Finset.filter Plane (fun p ↦ p ∈ (R n j).halfOpen)
            (Classical.decPred _) (sampleFinset X n ω)) -
        tspBeta * Real.sqrt (w n * h n) *
          ∑ j : Fin (K n),
            Real.sqrt ((@Finset.filter Plane (fun p ↦ p ∈ (R n j).halfOpen)
              (Classical.decPred _) (sampleFinset X n ω)).card : ℝ)| ≤
        δ * Real.sqrt (n : ℝ) } P) := by
  classical
  have hProb : IsProbabilityMeasure P := (isUniformIID_iff.mp hX).1
  have : IsProbabilityMeasure (uniformMeasure unitSquare) :=
    isProbabilityMeasure_uniformMeasure_unitSquare
  have hbeta_pos : 0 < tspBeta := lt_trans (by rw [betaLower_eq]; norm_num) betaLower_lt_tspBeta
  let rectCostFin (n : ℕ) (j : Fin (K n)) (x : Fin n → Plane) : ℝ :=
    tspCost ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen)).image x)
  have hrectCostFin_meas : ∀ n (j : Fin (K n)), Measurable (rectCostFin n j) := by
    intro n j
    let filtSet (s : Finset (Fin n)) : Set (Fin n → Plane) :=
      { y : Fin n → Plane | Finset.univ.filter (fun i : Fin n ↦ y i ∈ (R n j).halfOpen) = s }
    have hfun : rectCostFin n j = fun x ↦
        ∑ s : Finset (Fin n),
          (filtSet s).indicator
            (fun y ↦ tspCostFin s.card (fun k : Fin s.card ↦ y (s.equivFin.symm k))) x := by
      funext x
      have huniq : ∀ s : Finset (Fin n),
          s ≠ Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen) →
          (filtSet s).indicator
            (fun y ↦ tspCostFin s.card (fun k : Fin s.card ↦ y (s.equivFin.symm k))) x = 0 := by
        intro s hne
        exact Set.indicator_of_notMem (fun (h : x ∈ filtSet s) ↦ hne h.symm) _
      rw [Finset.sum_eq_single (Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen))
        (fun s _ hne ↦ huniq s hne) (by simp), Set.indicator_of_mem rfl]
      dsimp only [rectCostFin]
      rw [tspCostFin_eq]
      congr 1; ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen)).equivFin ⟨i, hi⟩,
          by simp⟩
      · rintro ⟨k, rfl⟩
        exact ⟨((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen)).equivFin.symm k).1,
          ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen)).equivFin.symm k).2, rfl⟩
    rw [hfun]
    refine Finset.measurable_sum _ fun s _ ↦ ?_
    have hset : MeasurableSet (filtSet s) := by
      have heq : filtSet s =
          ⋂ i : Fin n,
            if i ∈ s then { y : Fin n → Plane | y i ∈ (R n j).halfOpen }
            else { y : Fin n → Plane | y i ∉ (R n j).halfOpen } := by
        ext y
        simp only [filtSet, Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, Finset.mem_filter,
          Finset.mem_univ, true_and]
        refine forall_congr' fun i ↦ ?_
        by_cases hi : i ∈ s <;> simp [hi]
      rw [heq]
      refine MeasurableSet.iInter fun i ↦ ?_
      split_ifs
      · exact (measurable_pi_apply i) (R n j).measurableSet_halfOpen
      · change MeasurableSet ((fun y : Fin n → Plane ↦ y i) ⁻¹' (R n j).halfOpenᶜ)
        exact (measurable_pi_apply i) (R n j).measurableSet_halfOpen.compl
    exact ((measurable_tspCostFin s.card).comp
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (s.equivFin.symm k).1)).indicator hset
  let goodFin (n : ℕ) : Set (Fin n → Plane) := { x |
    |∑ j : Fin (K n), rectCostFin n j x -
      tspBeta * Real.sqrt (w n * h n) *
        ∑ j : Fin (K n),
          Real.sqrt ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen)).card : ℝ)| ≤
      δ * Real.sqrt (n : ℝ) }
  have hgoodFin_meas : ∀ n, MeasurableSet (goodFin n) := by
    intro n
    have hm1 : Measurable (fun x : Fin n → Plane ↦ ∑ j : Fin (K n), rectCostFin n j x) :=
      Finset.measurable_sum _ fun j _ ↦ hrectCostFin_meas n j
    have hm2 : Measurable (fun x : Fin n → Plane ↦
        tspBeta * Real.sqrt (w n * h n) * ∑ j : Fin (K n),
          Real.sqrt ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen)).card : ℝ)) := by
      refine measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        Real.continuous_sqrt.measurable.comp ?_)
      have hf : (fun x : Fin n → Plane ↦
          ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen)).card : ℝ)) =
          fun x ↦ ∑ i : Fin n, (R n j).halfOpen.indicator (fun _ ↦ (1 : ℝ)) (x i) := by
        funext x; rw [← Finset.sum_boole]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : x i ∈ (R n j).halfOpen <;> simp [Set.indicator, hi]
      rw [hf]
      exact Finset.measurable_sum _ fun i _ ↦
        (measurable_const.indicator (R n j).measurableSet_halfOpen).comp (measurable_pi_apply i)
    exact measurableSet_le (continuous_abs.measurable.comp (hm1.sub hm2)) measurable_const
  let target (n : ℕ) : Set Ω := { ω |
    |∑ j : Fin (K n),
        tspCost ((sampleFinset X n ω).filter (fun p ↦ p ∈ (R n j).halfOpen)) -
      tspBeta * Real.sqrt (w n * h n) *
        ∑ j : Fin (K n),
          Real.sqrt (((sampleFinset X n ω).filter
            (fun p ↦ p ∈ (R n j).halfOpen)).card : ℝ)| ≤
      δ * Real.sqrt (n : ℝ) }
  have hae_eq : ∀ n, ((fun ω (i : Fin n) ↦ X i.val ω) ⁻¹' goodFin n) =ᵐ[P] target n := by
    intro n
    filter_upwards [ae_injective_sample hX n] with ω hinj
    have hfilt_eq : ∀ j : Fin (K n),
        (sampleFinset X n ω).filter (fun p ↦ p ∈ (R n j).halfOpen) =
          (Finset.univ.filter (fun i : Fin n ↦ X i.val ω ∈ (R n j).halfOpen)).image
            (fun i : Fin n ↦ X i.val ω) := fun j ↦ by
      ext p
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        sampleFinset_eq_image_fin]
      constructor
      · rintro ⟨⟨i, rfl⟩, hp⟩; exact ⟨i, hp, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
    have hcard_eq : ∀ j : Fin (K n),
        ((sampleFinset X n ω).filter (fun p ↦ p ∈ (R n j).halfOpen)).card =
          (Finset.univ.filter (fun i : Fin n ↦ X i.val ω ∈ (R n j).halfOpen)).card := fun j ↦ by
      rw [hfilt_eq j, Finset.card_image_of_injective _ hinj]
    have hsum1 : ∑ j : Fin (K n), rectCostFin n j (fun i : Fin n ↦ X i.val ω) =
        ∑ j : Fin (K n),
          tspCost ((sampleFinset X n ω).filter (fun p ↦ p ∈ (R n j).halfOpen)) :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [rectCostFin]; rw [hfilt_eq j]
    have hsum2 : ∑ j : Fin (K n),
          Real.sqrt ((Finset.univ.filter (fun i : Fin n ↦ X i.val ω ∈ (R n j).halfOpen)).card : ℝ) =
        ∑ j : Fin (K n),
          Real.sqrt (((sampleFinset X n ω).filter (fun p ↦ p ∈ (R n j).halfOpen)).card : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hcard_eq j]
    change (|∑ j : Fin (K n), rectCostFin n j (fun i : Fin n ↦ X i.val ω) -
        tspBeta * Real.sqrt (w n * h n) *
          ∑ j : Fin (K n),
            Real.sqrt ((Finset.univ.filter
              (fun i : Fin n ↦ X i.val ω ∈ (R n j).halfOpen)).card : ℝ)| ≤
        δ * Real.sqrt (n : ℝ)) ↔ _
    rw [hsum1, hsum2]; rfl
  have hnull : ∀ n, NullMeasurableSet (target n) P := fun n ↦
    (nullMeasurableSet_fin_pullback hX n (hgoodFin_meas n)).1.congr (hae_eq n)
  refine ⟨?_, hnull⟩
  let R₀ : Rect := ⟨0, 1, 0, h₀, zero_le_one, le_of_lt hh₀⟩
  have hR0_area : R₀.area = h₀ := by rw [Rect.area_eq]; simp [R₀]
  have hexp_lim := tendsto_expect_tspCost_rect (R := R₀) zero_lt_one hh₀
  rw [hR0_area] at hexp_lim
  set η : ℝ := min (1 / 4) (δ / (4 * C_K * (2 * C_A) * tspBeta))
  have hη_pos : 0 < η := by
    have hCA_pos : 0 < C_A := lt_of_lt_of_le hcA hCA
    dsimp only [η]; positivity
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  have hη_mul : η * (C_K * (2 * C_A) * tspBeta) ≤ δ / 4 := by
    have h1 : η ≤ δ / (4 * C_K * (2 * C_A) * tspBeta) := min_le_right _ _
    have hCA_pos : 0 < C_A := lt_of_lt_of_le hcA hCA
    have hden_pos : 0 < 4 * C_K * (2 * C_A) * tspBeta := by positivity
    have h2 := (le_div_iff₀ hden_pos).mp h1
    linarith
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp
    (hexp_lim.eventually (Metric.ball_mem_nhds tspBeta (by positivity : 0 < η * tspBeta / 4)))
  have hγ_lim : Tendsto (fun n ↦ w n * h₀ / h n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ h₀ / (h n / w n)) atTop (𝓝 (h₀ / h₀)) :=
      tendsto_const_nhds.div haspect hh₀.ne'
    rw [div_self hh₀.ne'] at h1
    refine h1.congr' ?_
    filter_upwards [hwh_pos] with n ⟨hw, hh⟩
    field_simp [hw.ne', hh.ne']
  have hγ_ev : ∀ᶠ n in atTop,
      (1 - η / 4) * Real.sqrt (w n * h n) ≤ w n * min 1 (1 / (w n * h₀ / h n)) * Real.sqrt h₀ ∧
      w n * max 1 (1 / (w n * h₀ / h n)) * Real.sqrt h₀ ≤ (1 + η / 4) * Real.sqrt (w n * h n) := by
    have hinv : Tendsto (fun n ↦ 1 / (w n * h₀ / h n)) atTop (𝓝 1) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div hγ_lim one_ne_zero
      rwa [div_one] at h1
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (w n * h₀ / h n)) atTop (𝓝 1) := by
      have h1 := (Real.continuous_sqrt.tendsto 1).comp hγ_lim
      simpa only [Function.comp_def, Real.sqrt_one] using h1
    have hmin_t : Tendsto (fun n ↦ min 1 (1 / (w n * h₀ / h n)) * Real.sqrt (w n * h₀ / h n))
        atTop (𝓝 1) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ)).min hinv).mul hsqrt
      rwa [min_self, mul_one] at h1
    have hmax_t : Tendsto (fun n ↦ max 1 (1 / (w n * h₀ / h n)) * Real.sqrt (w n * h₀ / h n))
        atTop (𝓝 1) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ)).max hinv).mul hsqrt
      rwa [max_self, mul_one] at h1
    filter_upwards [hwh_pos,
      hmin_t.eventually (Metric.ball_mem_nhds (1 : ℝ) (by positivity : 0 < η / 4)),
      hmax_t.eventually (Metric.ball_mem_nhds (1 : ℝ) (by positivity : 0 < η / 4))] with
      n ⟨hw, hh⟩ hminB hmaxB
    rw [Real.dist_eq, abs_lt] at hminB hmaxB
    have hident : w n * Real.sqrt h₀ = Real.sqrt (w n * h n) * Real.sqrt (w n * h₀ / h n) := by
      rw [← Real.sqrt_mul (by positivity)]
      have h1 : w n * h n * (w n * h₀ / h n) = w n ^ 2 * h₀ := by field_simp [hh.ne']
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hw)]
    have hlo : 1 - η / 4 ≤ min 1 (1 / (w n * h₀ / h n)) * Real.sqrt (w n * h₀ / h n) := by
      linarith [hminB.1]
    have hhi : max 1 (1 / (w n * h₀ / h n)) * Real.sqrt (w n * h₀ / h n) ≤ 1 + η / 4 := by
      linarith [hmaxB.2]
    constructor
    · calc (1 - η / 4) * Real.sqrt (w n * h n)
          ≤ (min 1 (1 / (w n * h₀ / h n)) * Real.sqrt (w n * h₀ / h n)) *
              Real.sqrt (w n * h n) := mul_le_mul_of_nonneg_right hlo (Real.sqrt_nonneg _)
        _ = min 1 (1 / (w n * h₀ / h n)) * (Real.sqrt (w n * h n) *
              Real.sqrt (w n * h₀ / h n)) := by ring
        _ = w n * min 1 (1 / (w n * h₀ / h n)) * Real.sqrt h₀ := by rw [← hident]; ring
    · calc w n * max 1 (1 / (w n * h₀ / h n)) * Real.sqrt h₀
          = max 1 (1 / (w n * h₀ / h n)) * (w n * Real.sqrt h₀) := by ring
        _ = (max 1 (1 / (w n * h₀ / h n)) * Real.sqrt (w n * h₀ / h n)) *
              Real.sqrt (w n * h n) := by rw [hident]; ring
        _ ≤ (1 + η / 4) * Real.sqrt (w n * h n) :=
            mul_le_mul_of_nonneg_right hhi (Real.sqrt_nonneg _)
  have hcount_aas := (rect_family_counts_concentrate_aas hX K R hCK hcA
    (show 0 < (1 / 2 : ℝ) by norm_num) le_rfl hK_le hR_sub (by
      filter_upwards [hR_dims, harea] with n hdims ha j
      rw [Rect.area_eq, (hdims j).1, (hdims j).2]; exact ha.1)).1
  set B₀ : ℝ := 3 * Real.sqrt (2 * C_A ^ 2) + 6
  let pBadCount (n : ℕ) : ℝ :=
    1 - P.real { ω |
      ∀ j : Fin (K n),
        (1 - 1 / 2) * (R n j).area * (n : ℝ) <
          (((sampleFinset X n ω).filter (fun p ↦ p ∈ (R n j).halfOpen)).card : ℝ) ∧
        (((sampleFinset X n ω).filter (fun p ↦ p ∈ (R n j).halfOpen)).card : ℝ) <
          (1 + 1 / 2) * (R n j).area * (n : ℝ) }
  have hpBadCount_zero : Tendsto pBadCount atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (eventAAS_iff.mp hcount_aas)
    rwa [sub_self] at h1
  have hcheb_zero : Tendsto (fun n : ℕ ↦
      C_K * B₀ ^ 2 / ((δ / 2) ^ 2 * Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h1 := hinv.const_mul (C_K * B₀ ^ 2 / (δ / 2) ^ 2)
    rw [mul_zero] at h1
    exact h1.congr fun n ↦ by ring
  have hlb_lim : Tendsto (fun n : ℕ ↦
      1 - (pBadCount n + C_K * B₀ ^ 2 / ((δ / 2) ^ 2 * Real.sqrt (n : ℝ)))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hpBadCount_zero.add hcheb_zero)
  rw [eventAAS_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_lim tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ measureReal_le_one P (target n))
  have hr0_ev : ∀ᶠ n : ℕ in atTop, (r₀ : ℝ) ≤ (1 / 2) * c_A * Real.sqrt (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (Nat.ceil ((2 * (r₀ : ℝ) / c_A) ^ 2) + 1)] with n hn
    have hsq : (2 * (r₀ : ℝ) / c_A) ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity)] at h1
    have h2 := (div_le_iff₀ hcA).mp h1
    linarith
  filter_upwards [hK_le, hwh_pos, hR_dims, hR_sub, hR_disj, harea, hγ_ev, hr0_ev,
    eventually_ge_atTop 1] with n hKn ⟨hw, hh⟩ hdims hsub hdisj harea_n hγ_n hr0_n hn1
  have hP_eq : P.real (target n) =
      (Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare)).real (goodFin n) := by
    have h1 : P (target n) = P ((fun ω (i : Fin n) ↦ X i.val ω) ⁻¹' goodFin n) :=
      (measure_congr (hae_eq n)).symm
    rw [measureReal_def, h1, ← measureReal_def]
    exact (nullMeasurableSet_fin_pullback hX n (hgoodFin_meas n)).2
  rw [hP_eq]
  set Q_all : Measure (Fin n → Plane) := Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare)
  have : IsProbabilityMeasure Q_all := by dsimp only [Q_all]; infer_instance
  have hcompl_eq : 1 - Q_all.real (goodFin n) = Q_all.real (goodFin n)ᶜ := by
    rw [probReal_compl_eq_one_sub (hgoodFin_meas n)]
  let Rest : Set Plane := unitSquare \ ⋃ j : Fin (K n), (R n j).halfOpen
  have hRest_meas : MeasurableSet Rest :=
    measurableSet_unitSquare.diff (MeasurableSet.iUnion fun j ↦ (R n j).measurableSet_halfOpen)
  let piece : Fin (K n + 1) → Set Plane :=
    Fin.snoc (fun j : Fin (K n) ↦ (R n j).halfOpen) Rest
  have hpiece_cast : ∀ j : Fin (K n), piece j.castSucc = (R n j).halfOpen := fun j ↦ by
    simp [piece]
  have hpiece_meas : ∀ l, MeasurableSet (piece l) := fun l ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) l
    · simpa [piece] using hRest_meas
    · simpa [piece] using (R n j).measurableSet_halfOpen
  let wPiece : Fin (K n + 1) → ℝ≥0∞ := fun l ↦ volume (piece l)
  let μPiece : Fin (K n + 1) → Measure Plane := fun l ↦
    if volume (piece l) = 0 then uniformMeasure unitSquare else uniformMeasure (piece l)
  have hpiece_sub : ∀ l, piece l ⊆ unitSquare := fun l ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) l
    · simp only [piece, Fin.snoc_last, Rest]; exact Set.sdiff_subset
    · simpa [piece] using hsub j
  have hpiece_prob : ∀ l, IsProbabilityMeasure (μPiece l) := fun l ↦ by
    dsimp only [μPiece]
    split_ifs with h0
    · exact isProbabilityMeasure_uniformMeasure_unitSquare
    · exact isProbabilityMeasure_uniformMeasure h0
        (lt_of_le_of_lt (measure_mono (hpiece_sub l))
          (by rw [volume_unitSquare]; exact ENNReal.one_lt_top)).ne
  have hpiece_disj : Pairwise (fun l₁ l₂ : Fin (K n + 1) ↦ Disjoint (piece l₁) (piece l₂)) := by
    intro l₁ l₂
    refine Fin.lastCases ?_ (fun j₁ ↦ ?_) l₁
    · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j₂ _ ↦ ?_) l₂
      simp only [piece, Fin.snoc_last, Fin.snoc_castSucc, Rest, Set.disjoint_left]
      intro p hp1 hp2
      exact hp1.2 (Set.mem_iUnion.mpr ⟨j₂, hp2⟩)
    · refine Fin.lastCases (fun _ ↦ ?_) (fun j₂ hne ↦ ?_) l₂
      · simp only [piece, Fin.snoc_last, Fin.snoc_castSucc, Rest, Set.disjoint_left]
        intro p hp1 hp2
        exact hp2.2 (Set.mem_iUnion.mpr ⟨j₁, hp1⟩)
      · have hjne : j₁ ≠ j₂ := fun h ↦ hne (congrArg Fin.castSucc h)
        simpa only [piece, Fin.snoc_castSucc] using hdisj j₁ j₂ hjne
  have hpiece_union : (⋃ l : Fin (K n + 1), piece l) = unitSquare := by
    ext p
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨l, hl⟩; exact hpiece_sub l hl
    · intro hp
      by_cases hex : ∃ j : Fin (K n), p ∈ (R n j).halfOpen
      · obtain ⟨j, hj⟩ := hex
        exact ⟨j.castSucc, by simpa [piece] using hj⟩
      · exact ⟨Fin.last (K n), by
          simp only [piece, Fin.snoc_last, Rest, Set.mem_sdiff, Set.mem_iUnion]
          exact ⟨hp, hex⟩⟩
  have hu_mix : uniformMeasure unitSquare = ∑ l : Fin (K n + 1), wPiece l • μPiece l := by
    have hterm : ∀ l : Fin (K n + 1), wPiece l • μPiece l = volume.restrict (piece l) := fun l ↦ by
      dsimp only [wPiece, μPiece]
      split_ifs with h0
      · rw [h0, zero_smul, Measure.restrict_eq_zero.mpr h0]
      · rw [uniformMeasure_eq, smul_smul, ENNReal.mul_inv_cancel h0
          (lt_of_le_of_lt (measure_mono (hpiece_sub l))
            (by rw [volume_unitSquare]; exact ENNReal.one_lt_top)).ne, one_smul]
    simp_rw [hterm]
    ext s hs
    rw [uniformMeasure_unitSquare, measure_finset_sum_apply_pc, Measure.restrict_apply hs,
      ← hpiece_union, Set.inter_iUnion, measure_iUnion]
    · simp_rw [Measure.restrict_apply hs, tsum_fintype]
    · intro l₁ l₂ hne
      exact (hpiece_disj hne).mono Set.inter_subset_right Set.inter_subset_right
    · intro l
      exact hs.inter (hpiece_meas l)
  have hQ_mix : Q_all =
      ∑ c : Fin n → Fin (K n + 1),
        (∏ i : Fin n, wPiece (c i)) • Measure.pi (fun i : Fin n ↦ μPiece (c i)) := by
    dsimp only [Q_all]
    have hprob_sum : IsProbabilityMeasure (∑ l : Fin (K n + 1), wPiece l • μPiece l) := by
      rw [← hu_mix]; exact isProbabilityMeasure_uniformMeasure_unitSquare
    rw [hu_mix]
    exact measure_pi_finset_mixture wPiece μPiece n
  let GoodC : Finset (Fin n → Fin (K n + 1)) :=
    Finset.univ.filter fun c ↦
      ∀ j : Fin (K n),
        (1 / 2) * (R n j).area * (n : ℝ) <
          ((Finset.univ.filter (fun i : Fin n ↦ c i = j.castSucc)).card : ℝ) ∧
        ((Finset.univ.filter (fun i : Fin n ↦ c i = j.castSucc)).card : ℝ) <
          (3 / 2) * (R n j).area * (n : ℝ)
  have hbadC_wt :
      (∑ c ∈ Finset.univ \ GoodC, (∏ i : Fin n, wPiece (c i))).toReal ≤ pBadCount n := by
    let goodCntFin : Set (Fin n → Plane) := { x |
      ∀ j : Fin (K n),
        (1 - 1 / 2) * (R n j).area * (n : ℝ) <
          ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen)).card : ℝ) ∧
        ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen)).card : ℝ) <
          (1 + 1 / 2) * (R n j).area * (n : ℝ) }
    have hcnt_meas : MeasurableSet goodCntFin := by
      have heq : goodCntFin = ⋂ j : Fin (K n),
          ({ x : Fin n → Plane |
            (1 - 1 / 2) * (R n j).area * (n : ℝ) <
              ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen)).card : ℝ) } ∩
           { x : Fin n → Plane |
            ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen)).card : ℝ) <
              (1 + 1 / 2) * (R n j).area * (n : ℝ) }) := by
        ext x; simp [goodCntFin]
      rw [heq]
      refine MeasurableSet.iInter fun j ↦ ?_
      have hcnt : Measurable (fun x : Fin n → Plane ↦
          ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen)).card : ℝ)) := by
        have hf : (fun x : Fin n → Plane ↦
            ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen)).card : ℝ)) =
            fun x ↦ ∑ i : Fin n, (R n j).halfOpen.indicator (fun _ ↦ (1 : ℝ)) (x i) := by
          funext x; rw [← Finset.sum_boole]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : x i ∈ (R n j).halfOpen <;> simp [Set.indicator, hi]
        rw [hf]
        exact Finset.measurable_sum _ fun i _ ↦
          (measurable_const.indicator (R n j).measurableSet_halfOpen).comp (measurable_pi_apply i)
      exact (measurableSet_lt measurable_const hcnt).inter (measurableSet_lt hcnt measurable_const)
    have hpBad_eq : pBadCount n = Q_all.real goodCntFinᶜ := by
      dsimp only [pBadCount]
      have hae_c : ((fun ω (i : Fin n) ↦ X i.val ω) ⁻¹' goodCntFin) =ᵐ[P] { ω |
          ∀ j : Fin (K n),
            (1 - 1 / 2) * (R n j).area * (n : ℝ) <
              (((sampleFinset X n ω).filter (fun p ↦ p ∈ (R n j).halfOpen)).card : ℝ) ∧
            (((sampleFinset X n ω).filter (fun p ↦ p ∈ (R n j).halfOpen)).card : ℝ) <
              (1 + 1 / 2) * (R n j).area * (n : ℝ) } := by
        filter_upwards [ae_injective_sample hX n] with ω hinj
        have hcard_eq : ∀ j : Fin (K n),
            ((sampleFinset X n ω).filter (fun p ↦ p ∈ (R n j).halfOpen)).card =
              (Finset.univ.filter (fun i : Fin n ↦ X i.val ω ∈ (R n j).halfOpen)).card := fun j ↦ by
          have himg : (sampleFinset X n ω).filter (fun p ↦ p ∈ (R n j).halfOpen) =
              (Finset.univ.filter (fun i : Fin n ↦ X i.val ω ∈ (R n j).halfOpen)).image
                (fun i : Fin n ↦ X i.val ω) := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
              sampleFinset_eq_image_fin]
            constructor
            · rintro ⟨⟨i, rfl⟩, hp⟩; exact ⟨i, hp, rfl⟩
            · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
          rw [himg, Finset.card_image_of_injective _ hinj]
        simp only [Set.mem_preimage, goodCntFin, Set.mem_ofPred_eq, hcard_eq]
      have hPe : P.real { ω |
          ∀ j : Fin (K n),
            (1 - 1 / 2) * (R n j).area * (n : ℝ) <
              (((sampleFinset X n ω).filter (fun p ↦ p ∈ (R n j).halfOpen)).card : ℝ) ∧
            (((sampleFinset X n ω).filter (fun p ↦ p ∈ (R n j).halfOpen)).card : ℝ) <
              (1 + 1 / 2) * (R n j).area * (n : ℝ) } = Q_all.real goodCntFin := by
        have h1 := (measure_congr hae_c).symm
        rw [measureReal_def, h1, ← measureReal_def]
        exact (nullMeasurableSet_fin_pullback hX n hcnt_meas).2
      rw [hPe, probReal_compl_eq_one_sub hcnt_meas]
    rw [hpBad_eq, measureReal_def]
    have hle_enn : ∑ c ∈ Finset.univ \ GoodC, (∏ i : Fin n, wPiece (c i)) ≤ Q_all goodCntFinᶜ := by
      rw [hQ_mix, measure_finset_sum_apply_pc]
      calc ∑ c ∈ Finset.univ \ GoodC, (∏ i : Fin n, wPiece (c i))
          = ∑ c ∈ Finset.univ \ GoodC,
              (∏ i : Fin n, wPiece (c i)) *
                (Measure.pi (fun i : Fin n ↦ μPiece (c i))) goodCntFinᶜ := by
            refine Finset.sum_congr rfl fun c hc ↦ ?_
            by_cases hw0 : ∏ i : Fin n, wPiece (c i) = 0
            · simp [hw0]
            · have hwi_ne : ∀ i : Fin n, volume (piece (c i)) ≠ 0 := fun i h0 ↦
                hw0 (Finset.prod_eq_zero (Finset.mem_univ i) h0)
              have hae_mem : ∀ᵐ x ∂Measure.pi (fun i : Fin n ↦ μPiece (c i)),
                  ∀ i : Fin n, x i ∈ piece (c i) := by
                refine ae_all_iff.mpr fun i ↦ ?_
                have h1 : ∀ᵐ p : Plane ∂μPiece (c i), p ∈ piece (c i) := by
                  rw [ae_iff]
                  change μPiece (c i) (piece (c i))ᶜ = 0
                  simp only [μPiece, hwi_ne i, ↓reduceIte, uniformMeasure_eq, smul_apply,
                    Measure.restrict_apply (hpiece_meas (c i)).compl, Set.compl_inter_self,
                    measure_empty, smul_zero]
                exact (measurePreserving_eval (fun i : Fin n ↦ μPiece (c i))
                  i).quasiMeasurePreserving.ae h1
              have hfull : (Measure.pi (fun i : Fin n ↦ μPiece (c i))) goodCntFinᶜ = 1 := by
                have hsub_ae :
                    ∀ᵐ x ∂Measure.pi (fun i : Fin n ↦ μPiece (c i)), x ∈ goodCntFinᶜ := by
                  filter_upwards [hae_mem] with x hx
                  have hfilt : ∀ j : Fin (K n),
                      Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen) =
                        Finset.univ.filter (fun i : Fin n ↦ c i = j.castSucc) := fun j ↦ by
                    ext i
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    constructor
                    · intro hxj
                      by_contra hne
                      exact Set.disjoint_left.mp (hpiece_disj hne) (hx i)
                        (by rw [hpiece_cast j]; exact hxj)
                    · intro hEq
                      have h1 := hx i
                      rwa [hEq, hpiece_cast j] at h1
                  have hnotG : c ∉ GoodC := (Finset.mem_sdiff.mp hc).2
                  intro hgood
                  apply hnotG
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun j ↦ ?_⟩
                  have hj := hgood j
                  rw [hfilt j] at hj
                  exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
                have hzero : (Measure.pi (fun i : Fin n ↦ μPiece (c i))) goodCntFin = 0 := by
                  simpa [ae_iff] using hsub_ae
                have : IsProbabilityMeasure (Measure.pi (fun i : Fin n ↦ μPiece (c i))) :=
                  inferInstance
                rw [measure_compl hcnt_meas (measure_ne_top _ _), measure_univ, hzero, tsub_zero]
              rw [hfull, mul_one]
        _ ≤ ∑ c : Fin n → Fin (K n + 1),
              ((∏ i : Fin n, wPiece (c i)) • Measure.pi (fun i : Fin n ↦ μPiece (c i)))
                goodCntFinᶜ := by
            simp_rw [smul_apply, smul_eq_mul]
            exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    exact (ENNReal.toReal_le_toReal
      (lt_of_le_of_lt hle_enn (measure_lt_top Q_all _)).ne (measure_ne_top Q_all _)).mpr hle_enn
  have hQ_bad_le : Q_all.real (goodFin n)ᶜ ≤
      pBadCount n + C_K * B₀ ^ 2 / ((δ / 2) ^ 2 * Real.sqrt (n : ℝ)) := by
    have hsum_w_one : ∑ c : Fin n → Fin (K n + 1), (∏ i : Fin n, wPiece (c i)) = 1 := by
      have h1 := congrArg (fun m : Measure (Fin n → Plane) ↦ m Set.univ) hQ_mix
      rw [measure_univ, measure_finset_sum_apply_pc] at h1
      simp only [smul_apply, smul_eq_mul, measure_univ, mul_one] at h1
      exact h1.symm
    have hsplit_c : Q_all (goodFin n)ᶜ =
        (∑ c ∈ Finset.univ \ GoodC,
          (∏ i : Fin n, wPiece (c i)) *
            (Measure.pi (fun i : Fin n ↦ μPiece (c i))) (goodFin n)ᶜ) +
        (∑ c ∈ GoodC,
          (∏ i : Fin n, wPiece (c i)) *
            (Measure.pi (fun i : Fin n ↦ μPiece (c i))) (goodFin n)ᶜ) := by
      rw [hQ_mix, measure_finset_sum_apply_pc]
      simp_rw [smul_apply, smul_eq_mul]
      have hdisj_c : Disjoint (Finset.univ \ GoodC) GoodC := Finset.sdiff_disjoint
      have hunion_c : (Finset.univ \ GoodC) ∪ GoodC = Finset.univ :=
        Finset.sdiff_union_of_subset (Finset.subset_univ _)
      rw [← Finset.sum_union hdisj_c, hunion_c]
    have hpart1 : (∑ c ∈ Finset.univ \ GoodC,
          (∏ i : Fin n, wPiece (c i)) *
            (Measure.pi (fun i : Fin n ↦ μPiece (c i))) (goodFin n)ᶜ) ≤
        ∑ c ∈ Finset.univ \ GoodC, (∏ i : Fin n, wPiece (c i)) := by
      refine Finset.sum_le_sum fun c _ ↦ ?_
      have : IsProbabilityMeasure (Measure.pi (fun i : Fin n ↦ μPiece (c i))) := inferInstance
      exact (mul_le_mul' le_rfl prob_le_one).trans (by rw [mul_one])
    have hpart2 : (∑ c ∈ GoodC,
          (∏ i : Fin n, wPiece (c i)) *
            (Measure.pi (fun i : Fin n ↦ μPiece (c i))) (goodFin n)ᶜ) ≤
        ENNReal.ofReal (C_K * B₀ ^ 2 / ((δ / 2) ^ 2 * Real.sqrt (n : ℝ))) := by
      calc ∑ c ∈ GoodC,
              (∏ i : Fin n, wPiece (c i)) *
                (Measure.pi (fun i : Fin n ↦ μPiece (c i))) (goodFin n)ᶜ
          ≤ ∑ c ∈ GoodC,
              (∏ i : Fin n, wPiece (c i)) *
                ENNReal.ofReal (C_K * B₀ ^ 2 / ((δ / 2) ^ 2 * Real.sqrt (n : ℝ))) := by
            refine Finset.sum_le_sum fun c hc ↦ ?_
            by_cases hw0 : ∏ i : Fin n, wPiece (c i) = 0
            · simp [hw0]
            · refine mul_le_mul' le_rfl ?_
              have hwi_ne : ∀ i : Fin n, volume (piece (c i)) ≠ 0 := fun i h0 ↦
                hw0 (Finset.prod_eq_zero (Finset.mem_univ i) h0)
              have hle := rect_conditioned_tail_le hn1 (R n) hcA hCA hh₀ hη_pos hη_le hδ rfl
                hη_mul hKn hw hh hdims hsub harea_n.1 harea_n.2 hγ_n.1 hγ_n.2 hr0_n
                (fun r hr ↦ by
                  have hb := hr₀ r hr
                  rwa [Real.dist_eq] at hb)
                piece hpiece_cast hpiece_meas hpiece_disj μPiece
                (fun l hl ↦ by simp only [μPiece, hl, ↓reduceIte])
                c hwi_ne (Finset.mem_filter.mp hc).2
              have : IsProbabilityMeasure (Measure.pi (fun i : Fin n ↦ μPiece (c i))) :=
                inferInstance
              rw [measureReal_def] at hle
              rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
              exact ENNReal.ofReal_le_ofReal hle
        _ = (∑ c ∈ GoodC, (∏ i : Fin n, wPiece (c i))) *
              ENNReal.ofReal (C_K * B₀ ^ 2 / ((δ / 2) ^ 2 * Real.sqrt (n : ℝ))) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * ENNReal.ofReal (C_K * B₀ ^ 2 / ((δ / 2) ^ 2 * Real.sqrt (n : ℝ))) := by
            refine mul_le_mul' ?_ le_rfl
            rw [← hsum_w_one]
            exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = ENNReal.ofReal (C_K * B₀ ^ 2 / ((δ / 2) ^ 2 * Real.sqrt (n : ℝ))) := one_mul _
    have htot_enn : Q_all (goodFin n)ᶜ ≤
        (∑ c ∈ Finset.univ \ GoodC, (∏ i : Fin n, wPiece (c i))) +
        ENNReal.ofReal (C_K * B₀ ^ 2 / ((δ / 2) ^ 2 * Real.sqrt (n : ℝ))) := by
      rw [hsplit_c]; exact add_le_add hpart1 hpart2
    have hfin1 : (∑ c ∈ Finset.univ \ GoodC, (∏ i : Fin n, wPiece (c i))) ≠ ∞ := by
      have hle1 : (∑ c ∈ Finset.univ \ GoodC, (∏ i : Fin n, wPiece (c i))) ≤ 1 := by
        rw [← hsum_w_one]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      exact (lt_of_le_of_lt hle1 ENNReal.one_lt_top).ne
    have hto := (ENNReal.toReal_le_toReal (measure_ne_top Q_all _)
      (ENNReal.add_ne_top.mpr ⟨hfin1, ENNReal.ofReal_ne_top⟩)).mpr htot_enn
    rw [ENNReal.toReal_add hfin1 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at hto
    rw [measureReal_def]
    linarith
  linarith

end PartitionConcentration

end Papers.arxiv_2109_06958
