module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Thorpe, Bao Wang, "Robust
   Certification for Laplace Learning on Geometric Graphs", arXiv:2104.10837 (v1),
   https://arxiv.org/abs/2104.10837. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Thickening
public import Papers.arxiv_2104_10837.BallConcentration
public import Papers.arxiv_2104_10837.ContinuumOperator
public import Papers.arxiv_2104_10837.Defs
public import Papers.arxiv_2104_10837.IIDConcentration
public import Papers.arxiv_2104_10837.SampleSpace

import Papers.arxiv_2104_10837.KernelEstimates

/-!
# Concentration Bounds for Unperturbed and Perturbed Geometric Graphs

Simultaneous high-probability concentration inequalities for random geometric graphs under
adversarial feature perturbations within radius $r \le c\sqrt{\beta}\varepsilon$
(`arXiv:2104.10837v1`, Appendix A), re-exporting sample-space definitions, ball-count
concentration, and unperturbed graph concentration.

## Main declarations

* `Papers.arxiv_2104_10837.lemma_app_AdvAss`:
  simultaneous adversarial-perturbation concentration across all perturbations within radius
  $r \le c\sqrt{\beta}\varepsilon$ (`\label{lem:app:AdvAss}`).
* `Papers.arxiv_2104_10837.exists_reachable_of_labeledDegree_pos`:
  positive labeled degree guarantees reachability to a labeled vertex in the support graph.
* Re-exports `SampleSpace`, `BallConcentration`, and `IIDConcentration` (`lemma_app_BallBound`,
  `lemma_app_BallBound_uniform`, `lemma_app_iidAss`, `lemma_app_iidAss_margin`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2104.10837v1`), Appendix A
(`\label{Appendix:proof}`):
* `\label{lem:app:BallBound}`: `lemma_app_BallBound`, `lemma_app_BallBound_uniform`.
* `\label{lem:app:iidAss}`: `lemma_app_iidAss`, `lemma_app_iidAss_margin`.
* `\label{lem:app:AdvAss}`: `lemma_app_AdvAss`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_10837

open Filter MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### 5. Simultaneous Adversarial-Perturbation Concentration (`lem:app:AdvAss`) -/

section AdversarialConcentration

private lemma pow_sub_pow_le_of_nonneg {a b : ℝ} (d : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ d - a ^ d ≤ (d : ℝ) * b ^ (d - 1) * (b - a) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    have hgeom : b ^ (k + 1) - a ^ (k + 1) =
        (b - a) * ∑ i ∈ Finset.range (k + 1), b ^ i * a ^ (k - i) :=
      ((Commute.all b a).mul_geom_sum₂ (k + 1)).symm
    have hsum : ∑ i ∈ Finset.range (k + 1), b ^ i * a ^ (k - i) ≤
        ((k + 1 : ℕ) : ℝ) * b ^ k :=
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ha hab _) (pow_nonneg (ha.trans hab) _)).trans_eq (by
          have hc : ∀ i ∈ Finset.range (k + 1), b ^ i * b ^ (k - i) = b ^ k := fun i hi ↦ by
            have := Finset.mem_range.mp hi; rw [← pow_add, show i + (k - i) = k by omega]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    rw [hgeom]
    exact (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hab)).trans_eq
      (by rw [Nat.succ_sub_one]; ring)

private lemma sum_abs_rawWeight_sub_le_of_lip {d N : ℕ} {η : ℝ → ℝ}
    (hη : IsAdmissibleKernel η) {L_η : ℝ≥0} (hη_lip : LipschitzOnWith L_η η (Set.Ici 0))
    {ε r : ℝ} (hε : 0 < ε) (_hr0 : 0 ≤ r) (hrε : r ≤ ε / 2)
    {x xHat : Fin N → EuclideanSpace ℝ (Fin d)} (hdist : ∀ j, dist (x j) (xHat j) ≤ r)
    (i : Fin N) :
    ∑ j : Fin N, |rawWeight η ε xHat i j - rawWeight η ε x i j| ≤
      2 * (L_η : ℝ) * (r / ε) * (ε ^ d)⁻¹ *
        ((ballSubsetCount x Finset.univ (3 * ε) i : ℕ) : ℝ) := by
  have hsub_pt : ∀ j : Fin N, |rawWeight η ε xHat i j - rawWeight η ε x i j| ≤
      if dist (x i) (x j) ≤ 3 * ε then 2 * (L_η : ℝ) * (r / ε) * (ε ^ d)⁻¹ else 0 := by
    intro j
    by_cases h3 : dist (x i) (x j) ≤ 3 * ε
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h h3).elim), rawWeight_apply, rawWeight_apply,
        ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hε.le d))]
      have hlip := hη_lip.dist_le_mul (‖xHat i - xHat j‖ / ε)
        (div_nonneg (norm_nonneg _) hε.le) (‖x i - x j‖ / ε) (div_nonneg (norm_nonneg _) hε.le)
      rw [Real.dist_eq, Real.dist_eq] at hlip
      have htri : |‖xHat i - xHat j‖ - ‖x i - x j‖| ≤ 2 * r := by
        rw [← dist_eq_norm, ← dist_eq_norm]
        have h1 : dist (xHat i) (xHat j) ≤ dist (x i) (x j) + 2 * r :=
          calc dist (xHat i) (xHat j) ≤ dist (xHat i) (x i) + dist (x i) (xHat j) :=
                dist_triangle _ _ _
            _ ≤ dist (xHat i) (x i) + (dist (x i) (x j) + dist (x j) (xHat j)) :=
                add_le_add le_rfl (dist_triangle (x i) (x j) (xHat j))
            _ ≤ dist (x i) (x j) + 2 * r := by
                rw [dist_comm (xHat i) (x i)]; linarith [hdist i, hdist j]
        have h2 : dist (x i) (x j) ≤ dist (xHat i) (xHat j) + 2 * r :=
          calc dist (x i) (x j) ≤ dist (x i) (xHat i) + dist (xHat i) (x j) :=
                dist_triangle _ _ _
            _ ≤ dist (x i) (xHat i) + (dist (xHat i) (xHat j) + dist (xHat j) (x j)) :=
                add_le_add le_rfl (dist_triangle (xHat i) (xHat j) (x j))
            _ ≤ dist (xHat i) (xHat j) + 2 * r := by
                rw [dist_comm (xHat j) (x j)]; linarith [hdist i, hdist j]
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hdiv : |‖xHat i - xHat j‖ / ε - ‖x i - x j‖ / ε| ≤ 2 * (r / ε) := by
        rw [← sub_div, abs_div, abs_of_pos hε]
        exact (div_le_div_of_nonneg_right htri hε.le).trans_eq (by ring)
      calc (ε ^ d)⁻¹ * |η (‖xHat i - xHat j‖ / ε) - η (‖x i - x j‖ / ε)|
          ≤ (ε ^ d)⁻¹ * ((L_η : ℝ) * (2 * (r / ε))) :=
            mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left hdiv L_η.coe_nonneg))
              (inv_nonneg.mpr (pow_nonneg hε.le d))
        _ = 2 * (L_η : ℝ) * (r / ε) * (ε ^ d)⁻¹ := by ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ (h3 h).elim)]
      push Not at h3
      have h2x : 2 * ε ≤ dist (x i) (x j) := by linarith
      have h2xHat : 2 * ε ≤ dist (xHat i) (xHat j) := by
        have h1 : dist (x i) (x j) ≤ dist (xHat i) (xHat j) + 2 * r := by
          calc dist (x i) (x j) ≤ dist (x i) (xHat i) + dist (xHat i) (x j) :=
                dist_triangle _ _ _
            _ ≤ dist (x i) (xHat i) + (dist (xHat i) (xHat j) + dist (xHat j) (x j)) :=
                add_le_add le_rfl (dist_triangle (xHat i) (xHat j) (x j))
            _ ≤ dist (xHat i) (xHat j) + 2 * r := by
                rw [dist_comm (xHat j) (x j)]; linarith [hdist i, hdist j]
        linarith
      rw [rawWeight_eq_zero_of_ge_two_mul hη hε xHat h2xHat,
        rawWeight_eq_zero_of_ge_two_mul hη hε x h2x, sub_self, abs_zero]
  refine (Finset.sum_le_sum fun j _ ↦ hsub_pt j).trans_eq ?_
  rw [ballSubsetCount_def, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

private lemma sum_abs_rawWeight_sub_le_of_ind {d N : ℕ} {η : ℝ → ℝ}
    (hη_ind : ∀ t ≥ 0, η t = if t ≤ 1 then 1 else 0)
    {ε r : ℝ} (hε : 0 < ε) (hr0 : 0 ≤ r)
    {x xHat : Fin N → EuclideanSpace ℝ (Fin d)} (hdist : ∀ j, dist (x j) (xHat j) ≤ r)
    (i : Fin N) :
    ∑ j : Fin N, |rawWeight η ε xHat i j - rawWeight η ε x i j| ≤
      (ε ^ d)⁻¹ * (((ballSubsetCount x Finset.univ (ε + 2 * r) i : ℕ) : ℝ) -
        ((ballSubsetCount x Finset.univ (ε - 2 * r) i : ℕ) : ℝ)) := by
  let s₁ := Finset.univ.filter (fun j : Fin N ↦ dist (x i) (x j) ≤ ε - 2 * r)
  let s₂ := Finset.univ.filter (fun j : Fin N ↦ dist (x i) (x j) ≤ ε + 2 * r)
  have hs₁₂ : s₁ ⊆ s₂ := fun j hj ↦ by
    simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; linarith
  have hpt : ∀ j : Fin N, |rawWeight η ε xHat i j - rawWeight η ε x i j| ≤
      if j ∈ s₂ \ s₁ then (ε ^ d)⁻¹ else 0 := fun j ↦ by
    have hw_x : rawWeight η ε x i j = if dist (x i) (x j) ≤ ε then (ε ^ d)⁻¹ else 0 := by
      rw [rawWeight_apply, hη_ind _ (div_nonneg (norm_nonneg _) hε.le), ← dist_eq_norm]
      by_cases hd : dist (x i) (x j) ≤ ε
      · simp [hd, (div_le_one hε).mpr hd]
      · simp [hd, show ¬ dist (x i) (x j) / ε ≤ 1 by rwa [div_le_one hε]]
    have hw_h : rawWeight η ε xHat i j = if dist (xHat i) (xHat j) ≤ ε then (ε ^ d)⁻¹ else 0 := by
      rw [rawWeight_apply, hη_ind _ (div_nonneg (norm_nonneg _) hε.le), ← dist_eq_norm]
      by_cases hd : dist (xHat i) (xHat j) ≤ ε
      · simp [hd, (div_le_one hε).mpr hd]
      · simp [hd, show ¬ dist (xHat i) (xHat j) / ε ≤ 1 by rwa [div_le_one hε]]
    by_cases hj : j ∈ s₂ \ s₁
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hj).elim), hw_x, hw_h]
      have hinv0 : 0 ≤ (ε ^ d)⁻¹ := inv_nonneg.mpr (pow_nonneg hε.le d)
      by_cases hx : dist (x i) (x j) ≤ ε <;> by_cases hxHat : dist (xHat i) (xHat j) ≤ ε <;>
        simp [hx, hxHat, abs_of_nonneg hinv0, hε.le]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim), hw_x, hw_h]
      simp only [Finset.mem_sdiff, s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and,
        not_and, not_not] at hj
      by_cases hle : dist (x i) (x j) ≤ ε + 2 * r
      · have hle₁ : dist (x i) (x j) ≤ ε - 2 * r := hj hle
        have hx : dist (x i) (x j) ≤ ε := by linarith
        have hxHat : dist (xHat i) (xHat j) ≤ ε := by
          calc dist (xHat i) (xHat j) ≤ dist (xHat i) (x i) + dist (x i) (xHat j) :=
                dist_triangle _ _ _
            _ ≤ dist (xHat i) (x i) + (dist (x i) (x j) + dist (x j) (xHat j)) :=
                add_le_add le_rfl (dist_triangle (x i) (x j) (xHat j))
            _ ≤ r + (ε - 2 * r + r) := by rw [dist_comm (xHat i) (x i)]; linarith [hdist i, hdist j]
            _ = ε := by ring
        simp [hx, hxHat]
      · push Not at hle
        have hx : ¬ dist (x i) (x j) ≤ ε := by linarith
        have hxHat : ¬ dist (xHat i) (xHat j) ≤ ε := by
          intro hle_hat
          have hbad : dist (x i) (x j) ≤ ε + 2 * r :=
            calc dist (x i) (x j) ≤ dist (x i) (xHat i) + dist (xHat i) (x j) :=
                  dist_triangle _ _ _
              _ ≤ dist (x i) (xHat i) + (dist (xHat i) (xHat j) + dist (xHat j) (x j)) :=
                  add_le_add le_rfl (dist_triangle (xHat i) (xHat j) (x j))
              _ ≤ r + (ε + r) := by rw [dist_comm (xHat j) (x j)]; linarith [hdist i, hdist j]
              _ = ε + 2 * r := by ring
          linarith
        simp [hx, hxHat]
  refine (Finset.sum_le_sum fun j _ ↦ hpt j).trans_eq ?_
  have hcard : (s₂ \ s₁).card = s₂.card - s₁.card := Finset.card_sdiff_of_subset hs₁₂
  have hle_card : s₁.card ≤ s₂.card := Finset.card_le_card hs₁₂
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hcard,
    Nat.cast_sub hle_card, mul_comm]
  rfl

private lemma sum_abs_rawWeight_sub_adv_ind {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsAdmissibleDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsAdmissibleDensity Ω ρ)
    {η : ℝ → ℝ} (hη_ind : ∀ t ≥ 0, η t = if t ≤ 1 then 1 else 0)
    {M_ρ a_bb ε β r : ℝ} (_hM_ρ : 0 ≤ M_ρ) (ha_bb : 0 < a_bb)
    (hε_pos : 0 < ε) (hε_le_sqrtβ : ε ≤ Real.sqrt β) (hβ_pos : 0 < β)
    (hr0 : 0 ≤ r) (hr_qtr : r ≤ ε / 4) (h4r : 4 * r ≤ Real.sqrt β * ε)
    {x xHat : Fin N → EuclideanSpace ℝ (Fin d)} (hdist : ∀ j, dist (x j) (xHat j) ≤ r)
    {i : Fin N} (hiΩ : x i ∈ Ω) (hρ_xi : ρ (x i) ≤ M_ρ)
    (hi_int : x i ∈ interiorRegion Ω (2 * ε - r))
    (h1 : (1 - Real.sqrt β - a_bb * (ε - 2 * r)) *
        ballDensityVolume Ω ρ (ε - 2 * r) (x i) * N ≤
      ((ballSubsetCount x Finset.univ (ε - 2 * r) i : ℕ) : ℝ))
    (h2 : ((ballSubsetCount x Finset.univ (ε + 2 * r) i : ℕ) : ℝ) ≤
      (1 + Real.sqrt β + a_bb * (ε + 2 * r)) *
        ballDensityVolume Ω ρ (ε + 2 * r) (x i) * N) :
    let vol1 := (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)
    let C_ind := M_ρ * vol1 * ((d : ℝ) * (3 / 2 : ℝ) ^ (d - 1) +
      (1 + (3 / 2 : ℝ) * a_bb) * (3 / 2 : ℝ) ^ d + (1 + a_bb))
    ∑ j : Fin N, |rawWeight η ε xHat i j - rawWeight η ε x i j| ≤
      C_ind * N * Real.sqrt β := by
  intro vol1 C_ind
  have hd : 0 < d := hΩ.dim_pos
  have hsqrtβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  let τ₁ : ℝ := ε - 2 * r
  let τ₂ : ℝ := ε + 2 * r
  have hτ₁_pos : 0 < τ₁ := by dsimp [τ₁]; linarith
  have hτ₂_pos : 0 < τ₂ := by dsimp [τ₂]; linarith
  have hB₁ : Metric.ball (x i) τ₁ ⊆ Ω := ball_subset_of_mem_interiorRegion hΩ
    (interiorRegion_anti Ω (by dsimp [τ₁]; linarith) hi_int)
  have hB₂ : Metric.ball (x i) τ₂ ⊆ Ω := ball_subset_of_mem_interiorRegion hΩ
    (interiorRegion_anti Ω (by dsimp [τ₂]; linarith) hi_int)
  have hbv₁ : ballDensityVolume Ω ρ τ₁ (x i) = ρ (x i) * vol1 * τ₁ ^ d := by
    rw [ballDensityVolume_apply, Set.inter_eq_left.mpr hB₁, measureReal_def,
      Measure.addHaar_ball_of_pos volume (x i) hτ₁_pos, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hτ₁_pos.le _), mul_comm (τ₁ ^ d)]
    simp [vol1, measureReal_def, mul_assoc]
  have hbv₂ : ballDensityVolume Ω ρ τ₂ (x i) = ρ (x i) * vol1 * τ₂ ^ d := by
    rw [ballDensityVolume_apply, Set.inter_eq_left.mpr hB₂, measureReal_def,
      Measure.addHaar_ball_of_pos volume (x i) hτ₂_pos, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hτ₂_pos.le _), mul_comm (τ₂ ^ d)]
    simp [vol1, measureReal_def, mul_assoc]
  rw [hbv₁] at h1; rw [hbv₂] at h2
  have hstep := sum_abs_rawWeight_sub_le_of_ind hη_ind hε_pos hr0 hdist i
  have hρ_nn : 0 ≤ ρ (x i) := hρ.nonneg hiΩ
  have hτ₁_le : τ₁ ≤ ε := by dsimp [τ₁]; linarith
  have hτ₂_le : τ₂ ≤ (3 / 2 : ℝ) * ε := by dsimp [τ₂]; linarith
  have hpow_diff : τ₂ ^ d - τ₁ ^ d ≤ (d : ℝ) * (3 / 2 : ℝ) ^ (d - 1) * ε ^ d * Real.sqrt β := by
    have hpd :=
      pow_sub_pow_le_of_nonneg (a := τ₁) (b := τ₂) d hτ₁_pos.le (by dsimp [τ₁, τ₂]; linarith)
    have hpow2 : τ₂ ^ (d - 1) ≤ ((3 / 2 : ℝ) * ε) ^ (d - 1) :=
      pow_le_pow_left₀ hτ₂_pos.le hτ₂_le _
    have hmul_ε : ((3 / 2 : ℝ) * ε) ^ (d - 1) * (Real.sqrt β * ε) =
        (3 / 2 : ℝ) ^ (d - 1) * ε ^ d * Real.sqrt β := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      simp [mul_pow, pow_succ]; ring
    have hτ_nn : 0 ≤ τ₂ - τ₁ := by dsimp [τ₁, τ₂]; linarith
    have hdiff_τ : τ₂ - τ₁ ≤ Real.sqrt β * ε := by dsimp [τ₁, τ₂]; linarith
    calc τ₂ ^ d - τ₁ ^ d ≤ (d : ℝ) * τ₂ ^ (d - 1) * (τ₂ - τ₁) := hpd
      _ ≤ (d : ℝ) * ((3 / 2 : ℝ) * ε) ^ (d - 1) * (Real.sqrt β * ε) := by gcongr
      _ = (d : ℝ) * (3 / 2 : ℝ) ^ (d - 1) * ε ^ d * Real.sqrt β := by
          rw [mul_assoc (d : ℝ), hmul_ε]; ring
  have hterm2 : (Real.sqrt β + a_bb * τ₂) * τ₂ ^ d ≤
      (1 + (3 / 2 : ℝ) * a_bb) * (3 / 2 : ℝ) ^ d * ε ^ d * Real.sqrt β := by
    have ha2 : a_bb * τ₂ ≤ (3 / 2 : ℝ) * a_bb * Real.sqrt β :=
      calc a_bb * τ₂ ≤ a_bb * ((3 / 2 : ℝ) * ε) := by gcongr
        _ ≤ a_bb * ((3 / 2 : ℝ) * Real.sqrt β) := by gcongr
        _ = (3 / 2 : ℝ) * a_bb * Real.sqrt β := by ring
    have hpow2 : τ₂ ^ d ≤ (3 / 2 : ℝ) ^ d * ε ^ d :=
      (pow_le_pow_left₀ hτ₂_pos.le hτ₂_le d).trans_eq (mul_pow _ _ _)
    calc (Real.sqrt β + a_bb * τ₂) * τ₂ ^ d
        ≤ ((1 + (3 / 2 : ℝ) * a_bb) * Real.sqrt β) * ((3 / 2 : ℝ) ^ d * ε ^ d) :=
          mul_le_mul (by linarith) hpow2 (pow_nonneg hτ₂_pos.le d) (by positivity)
      _ = _ := by ring
  have hterm1 : (Real.sqrt β + a_bb * τ₁) * τ₁ ^ d ≤ (1 + a_bb) * ε ^ d * Real.sqrt β := by
    have ha1 : a_bb * τ₁ ≤ a_bb * Real.sqrt β :=
      calc a_bb * τ₁ ≤ a_bb * ε := by gcongr
        _ ≤ a_bb * Real.sqrt β := by gcongr
    calc (Real.sqrt β + a_bb * τ₁) * τ₁ ^ d
        ≤ ((1 + a_bb) * Real.sqrt β) * ε ^ d :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ hτ₁_pos.le hτ₁_le d)
            (pow_nonneg hτ₁_pos.le d) (by positivity)
      _ = _ := by ring
  have hdiff_cnt : ((ballSubsetCount x Finset.univ τ₂ i : ℕ) : ℝ) -
      ((ballSubsetCount x Finset.univ τ₁ i : ℕ) : ℝ) ≤ C_ind * N * ε ^ d * Real.sqrt β := by
    have h12 : ((ballSubsetCount x Finset.univ τ₂ i : ℕ) : ℝ) -
        ((ballSubsetCount x Finset.univ τ₁ i : ℕ) : ℝ) ≤
        (ρ (x i) * vol1 * N) *
          ((τ₂ ^ d - τ₁ ^ d) + (Real.sqrt β + a_bb * τ₂) * τ₂ ^ d +
            (Real.sqrt β + a_bb * τ₁) * τ₁ ^ d) := by
      dsimp [τ₁, τ₂] at h1 h2 ⊢; linarith
    have hcoeff : ρ (x i) * vol1 * (N : ℝ) ≤ M_ρ * vol1 * (N : ℝ) := by
      have hv0 : 0 ≤ vol1 := ENNReal.toReal_nonneg; gcongr
    have hvol1_nn : 0 ≤ vol1 := ENNReal.toReal_nonneg
    have hbr_nn : 0 ≤ (d : ℝ) * (3 / 2 : ℝ) ^ (d - 1) * ε ^ d * Real.sqrt β +
        (1 + (3 / 2 : ℝ) * a_bb) * (3 / 2 : ℝ) ^ d * ε ^ d * Real.sqrt β +
        (1 + a_bb) * ε ^ d * Real.sqrt β := by positivity
    calc ((ballSubsetCount x Finset.univ τ₂ i : ℕ) : ℝ) -
          ((ballSubsetCount x Finset.univ τ₁ i : ℕ) : ℝ)
        ≤ (ρ (x i) * vol1 * N) *
            ((d : ℝ) * (3 / 2 : ℝ) ^ (d - 1) * ε ^ d * Real.sqrt β +
              (1 + (3 / 2 : ℝ) * a_bb) * (3 / 2 : ℝ) ^ d * ε ^ d * Real.sqrt β +
              (1 + a_bb) * ε ^ d * Real.sqrt β) :=
            h12.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ ≤ (M_ρ * vol1 * N) *
            ((d : ℝ) * (3 / 2 : ℝ) ^ (d - 1) * ε ^ d * Real.sqrt β +
              (1 + (3 / 2 : ℝ) * a_bb) * (3 / 2 : ℝ) ^ d * ε ^ d * Real.sqrt β +
              (1 + a_bb) * ε ^ d * Real.sqrt β) :=
            mul_le_mul_of_nonneg_right hcoeff hbr_nn
      _ = C_ind * N * ε ^ d * Real.sqrt β := by dsimp [C_ind]; ring
  calc ∑ j : Fin N, |rawWeight η ε xHat i j - rawWeight η ε x i j|
      ≤ (ε ^ d)⁻¹ * (C_ind * N * ε ^ d * Real.sqrt β) :=
        hstep.trans (mul_le_mul_of_nonneg_left hdiff_cnt (inv_nonneg.mpr (pow_nonneg hε_pos.le d)))
    _ = C_ind * N * Real.sqrt β := by field_simp [pow_ne_zero d hε_pos.ne']

private lemma abs_div_graphLaplacian_perturbation_le {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsAdmissibleDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {C_L C_w C_iid M_ρ ε β r : ℝ} (hC_L_pos : 0 < C_L) (hC_iid : 0 < C_iid) (hM_ρ : 0 ≤ M_ρ)
    (hC_L : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsC3OnClosure Ω φ →
      ∀ x ∈ Ω, |continuumLaplacian η ρ φ x| ≤ C_L * c3Norm Ω φ)
    (hε_pos : 0 < ε) (hε_lt_3 : ε < 1 / 3) (hβ_pos : 0 < β) (hβ_le : β ≤ 1)
    (hε_le_sqrtβ : ε ≤ Real.sqrt β)
    (hr_qtr : r ≤ ε / 4) (hr_esb : r ≤ ε * Real.sqrt β) (hN_pos : 0 < N)
    {x xHat : Fin N → EuclideanSpace ℝ (Fin d)} (hmem : ∀ j, x j ∈ Ω)
    (hdist : ∀ j, dist (x j) (xHat j) ≤ r) (hρ_bd : ∀ j, ρ (x j) ≤ M_ρ)
    {i : Fin N} (hiHat : xHat i ∈ interiorRegion Ω (2 * ε))
    (hw_diff : ∑ j : Fin N, |rawWeight η ε xHat i j - rawWeight η ε x i j| ≤ C_w * N * Real.sqrt β)
    (hdeg_i :
      |nodeDegree η ε x i - etaMassConst (d := d) η * N * ρ (x i)| ≤ C_iid * N * Real.sqrt β)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : IsC3OnClosure (Metric.thickening 1 Ω) φ)
    (hlap_i : |(1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε x (fun k ↦ φ (x k)) i -
        continuumLaplacian η ρ φ (x i)| ≤
      C_iid * c3Norm (Metric.thickening 1 Ω) φ * (Real.sqrt β / ε)) :
    |(1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε xHat (fun k ↦ φ (xHat k)) i -
        continuumLaplacian η ρ φ (xHat i)| ≤
      (C_iid + 3 * C_w + 2 * (etaMassConst (d := d) η * M_ρ + C_iid) + 2 * C_L) *
        c3Norm (Metric.thickening 1 Ω) φ * (Real.sqrt β / ε) := by
  have hone_le_ratio : 1 ≤ Real.sqrt β / ε := (one_le_div hε_pos).mpr hε_le_sqrtβ
  have hthick_bdd := thickening_one_isBounded hΩ.isBounded
  have hc3_nn := c3Norm_nonneg (Metric.thickening 1 Ω) φ
  have hφ_pt : ∀ k : Fin N, |φ (xHat k) - φ (x k)| ≤
      c3Norm (Metric.thickening 1 Ω) φ * r := fun k ↦ by
    have hseg_k : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        x k + t • (xHat k - x k) ∈ closure (Metric.thickening 1 Ω) := fun t ht ↦ by
      refine subset_closure ?_
      rw [Metric.thickening_eq_biUnion_ball]
      refine Set.mem_biUnion (hmem k) ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1, ← dist_eq_norm, dist_comm]
      have : t * dist (x k) (xHat k) ≤ 1 * r :=
        mul_le_mul ht.2 (hdist k) dist_nonneg zero_le_one
      linarith
    have hmv := abs_sub_le_c3Norm_of_segment hthick_bdd hφ hseg_k
    rw [← dist_eq_norm, dist_comm] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left (hdist k) hc3_nn)
  have hφ_hat : ∀ j : Fin N, rawWeight η ε xHat i j - rawWeight η ε x i j ≠ 0 →
      |φ (xHat i) - φ (xHat j)| ≤ c3Norm (Metric.thickening 1 Ω) φ * (3 * ε) := by
    intro j hjne
    have hdist_hat : dist (xHat i) (xHat j) ≤ 3 * ε := by
      by_contra hgt; push Not at hgt
      have h2xHat : 2 * ε ≤ dist (xHat i) (xHat j) := by linarith
      have h2x : 2 * ε ≤ dist (x i) (x j) := by
        have h1 : dist (xHat i) (xHat j) ≤ dist (x i) (x j) + 2 * r :=
          calc dist (xHat i) (xHat j) ≤ dist (xHat i) (x i) + dist (x i) (xHat j) :=
                dist_triangle _ _ _
            _ ≤ dist (xHat i) (x i) + (dist (x i) (x j) + dist (x j) (xHat j)) :=
                add_le_add le_rfl (dist_triangle (x i) (x j) (xHat j))
            _ ≤ dist (x i) (x j) + 2 * r := by
                rw [dist_comm (xHat i) (x i)]; linarith [hdist i, hdist j]
        linarith
      exact hjne (by rw [rawWeight_eq_zero_of_ge_two_mul hη hε_pos xHat h2xHat,
        rawWeight_eq_zero_of_ge_two_mul hη hε_pos x h2x, sub_self])
    have hseg_ij : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        xHat i + t • (xHat j - xHat i) ∈ closure (Metric.thickening 1 Ω) := fun t ht ↦ by
      refine subset_closure ?_
      rw [Metric.thickening_eq_biUnion_ball]
      refine Set.mem_biUnion (interiorRegion_subset Ω (2 * ε) hiHat) ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1, ← dist_eq_norm, dist_comm]
      have : t * dist (xHat i) (xHat j) ≤ 1 * (3 * ε) :=
        mul_le_mul ht.2 hdist_hat dist_nonneg zero_le_one
      linarith
    have hmv := abs_sub_le_c3Norm_of_segment hthick_bdd hφ hseg_ij
    rw [abs_sub_comm, ← dist_eq_norm, dist_comm] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left hdist_hat hc3_nn)
  have hgl_diff : |graphLaplacian η ε xHat (fun k ↦ φ (xHat k)) i -
      graphLaplacian η ε x (fun k ↦ φ (x k)) i| ≤
      (3 * C_w + 2 * (etaMassConst (d := d) η * M_ρ + C_iid)) *
        c3Norm (Metric.thickening 1 Ω) φ * (N : ℝ) * ε * Real.sqrt β := by
    rw [graphLaplacian_eq_sum_rawWeight, graphLaplacian_eq_sum_rawWeight, ← Finset.sum_sub_distrib]
    have hpt_split : ∀ j : Fin N,
        rawWeight η ε xHat i j * (φ (xHat i) - φ (xHat j)) -
          rawWeight η ε x i j * (φ (x i) - φ (x j)) =
        (rawWeight η ε xHat i j - rawWeight η ε x i j) * (φ (xHat i) - φ (xHat j)) +
          rawWeight η ε x i j * ((φ (xHat i) - φ (x i)) - (φ (xHat j) - φ (x j))) :=
      fun j ↦ by ring
    simp_rw [hpt_split, Finset.sum_add_distrib]
    have hA : |∑ j : Fin N, (rawWeight η ε xHat i j - rawWeight η ε x i j) *
        (φ (xHat i) - φ (xHat j))| ≤
        3 * C_w * c3Norm (Metric.thickening 1 Ω) φ * (N : ℝ) * ε * Real.sqrt β := by
      calc |∑ j : Fin N, (rawWeight η ε xHat i j - rawWeight η ε x i j) *
            (φ (xHat i) - φ (xHat j))|
          ≤ ∑ j : Fin N, |rawWeight η ε xHat i j - rawWeight η ε x i j| *
              |φ (xHat i) - φ (xHat j)| := by
            simp_rw [← abs_mul]; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin N, |rawWeight η ε xHat i j - rawWeight η ε x i j| *
              (c3Norm (Metric.thickening 1 Ω) φ * (3 * ε)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hj : rawWeight η ε xHat i j - rawWeight η ε x i j = 0
            · rw [hj, abs_zero, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left (hφ_hat j hj) (abs_nonneg _)
        _ = (∑ j : Fin N, |rawWeight η ε xHat i j - rawWeight η ε x i j|) *
              (c3Norm (Metric.thickening 1 Ω) φ * (3 * ε)) := by rw [← Finset.sum_mul]
        _ ≤ (C_w * N * Real.sqrt β) * (c3Norm (Metric.thickening 1 Ω) φ * (3 * ε)) := by gcongr
        _ = 3 * C_w * c3Norm (Metric.thickening 1 Ω) φ * (N : ℝ) * ε * Real.sqrt β := by ring
    have hmass_nn : 0 ≤ etaMassConst (d := d) η := etaMassConst_nonneg hη.1
    have hnd_x : nodeDegree η ε x i ≤ (etaMassConst (d := d) η * M_ρ + C_iid) * N := by
      have h1 : nodeDegree η ε x i ≤
          etaMassConst (d := d) η * N * ρ (x i) + C_iid * N * Real.sqrt β := by
        linarith [(abs_le.mp hdeg_i).2]
      have hρi := hρ_bd i
      have hsb : Real.sqrt β ≤ 1 := Real.sqrt_le_one.mpr hβ_le
      have hmN : 0 ≤ etaMassConst (d := d) η * (N : ℝ) := mul_nonneg hmass_nn (Nat.cast_nonneg N)
      have ht1 : etaMassConst (d := d) η * (N : ℝ) * ρ (x i) ≤
          etaMassConst (d := d) η * (N : ℝ) * M_ρ := mul_le_mul_of_nonneg_left hρi hmN
      have ht2 : C_iid * (N : ℝ) * Real.sqrt β ≤ C_iid * (N : ℝ) :=
        (mul_le_mul_of_nonneg_left hsb (mul_nonneg hC_iid.le (Nat.cast_nonneg N))).trans_eq
          (mul_one _)
      linarith
    have hr0 : 0 ≤ r := dist_nonneg.trans (hdist ⟨0, hN_pos⟩)
    have hB : |∑ j : Fin N, rawWeight η ε x i j *
        ((φ (xHat i) - φ (x i)) - (φ (xHat j) - φ (x j)))| ≤
        2 * (etaMassConst (d := d) η * M_ρ + C_iid) *
          c3Norm (Metric.thickening 1 Ω) φ * (N : ℝ) * ε * Real.sqrt β := by
      calc |∑ j : Fin N, rawWeight η ε x i j * ((φ (xHat i) - φ (x i)) - (φ (xHat j) - φ (x j)))|
          ≤ ∑ j : Fin N, rawWeight η ε x i j *
              |(φ (xHat i) - φ (x i)) - (φ (xHat j) - φ (x j))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg (rawWeight_nonneg hη hε_pos x i j)]
        _ ≤ ∑ j : Fin N, rawWeight η ε x i j * (2 * c3Norm (Metric.thickening 1 Ω) φ * r) := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
              (rawWeight_nonneg hη hε_pos x i j)
            have htri := (abs_sub _ _).trans (add_le_add (hφ_pt i) (hφ_pt j)); linarith
        _ = nodeDegree η ε x i * (2 * c3Norm (Metric.thickening 1 Ω) φ * r) := by
            rw [← Finset.sum_mul, nodeDegree_def]
        _ ≤ ((etaMassConst (d := d) η * M_ρ + C_iid) * N) *
              (2 * c3Norm (Metric.thickening 1 Ω) φ * (ε * Real.sqrt β)) := by
            exact mul_le_mul hnd_x (mul_le_mul_of_nonneg_left hr_esb (by positivity))
              (by positivity) (by positivity)
        _ = 2 * (etaMassConst (d := d) η * M_ρ + C_iid) *
              c3Norm (Metric.thickening 1 Ω) φ * (N : ℝ) * ε * Real.sqrt β := by ring
    exact ((abs_add_le _ _).trans (add_le_add hA hB)).trans_eq (by ring)
  have hdiv_diff : |(1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε xHat (fun k ↦ φ (xHat k)) i -
      (1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε x (fun k ↦ φ (x k)) i| ≤
      (3 * C_w + 2 * (etaMassConst (d := d) η * M_ρ + C_iid)) *
        c3Norm (Metric.thickening 1 Ω) φ * (Real.sqrt β / ε) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / ((N : ℝ) * ε ^ 2))]
    have hden_pos : 0 < (N : ℝ) * ε ^ 2 := by positivity
    rw [one_div, inv_mul_le_iff₀ hden_pos]
    exact hgl_diff.trans_eq (by field_simp [hε_pos.ne'])
  have hφ_mono := c3Norm_mono (subset_thickening_one Ω) hΩ.nonempty hthick_bdd hφ
  have hcont_diff : |continuumLaplacian η ρ φ (x i) - continuumLaplacian η ρ φ (xHat i)| ≤
      2 * C_L * c3Norm (Metric.thickening 1 Ω) φ * (Real.sqrt β / ε) := by
    have h1 := hC_L φ hφ_mono.1 (x i) (hmem i)
    have h2 := hC_L φ hφ_mono.1 (xHat i) (interiorRegion_subset Ω (2 * ε) hiHat)
    have hle : |continuumLaplacian η ρ φ (x i) - continuumLaplacian η ρ φ (xHat i)| ≤
        2 * C_L * c3Norm (Metric.thickening 1 Ω) φ := by
      have htri := (abs_sub _ _).trans (add_le_add h1 h2)
      have hCL_mono : C_L * c3Norm Ω φ ≤ C_L * c3Norm (Metric.thickening 1 Ω) φ :=
        mul_le_mul_of_nonneg_left hφ_mono.2 hC_L_pos.le
      linarith
    exact hle.trans (le_mul_of_one_le_right (by positivity) hone_le_ratio)
  have htot := (abs_sub_le
    ((1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε xHat (fun k ↦ φ (xHat k)) i)
    ((1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε x (fun k ↦ φ (x k)) i)
    (continuumLaplacian η ρ φ (xHat i))).trans
    (add_le_add hdiv_diff ((abs_sub_le
      ((1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε x (fun k ↦ φ (x k)) i)
      (continuumLaplacian η ρ φ (x i)) (continuumLaplacian η ρ φ (xHat i))).trans
      (add_le_add hlap_i hcont_diff)))
  linarith

private lemma abs_div_graphLaplacian_perturbation_on_domain_le {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsAdmissibleDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {C_L C_w C_iid M_ρ R_t ε β r : ℝ} (hC_L_pos : 0 < C_L) (hC_w0 : 0 ≤ C_w)
    (hC_iid : 0 < C_iid) (hM_ρ : 0 ≤ M_ρ) (hR_t_pos : 0 < R_t)
    (hthick_ball : Metric.thickening 1 Ω ⊆ Metric.ball 0 R_t)
    (hC_L : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsC3OnClosure Ω φ →
      ∀ x ∈ Ω, |continuumLaplacian η ρ φ x| ≤ C_L * c3Norm Ω φ)
    (hε_pos : 0 < ε) (hε_lt_3 : ε < 1 / 3) (hβ_pos : 0 < β) (hβ_le : β ≤ 1)
    (hε_sq : ε ^ 2 ≤ β) (hr_qtr : r ≤ ε / 4) (hr_esb : r ≤ ε * Real.sqrt β) (hN_pos : 0 < N)
    {x xHat : Fin N → EuclideanSpace ℝ (Fin d)} (hmem : ∀ j, x j ∈ Ω)
    (hdist : ∀ j, dist (x j) (xHat j) ≤ r) (hρ_bd : ∀ j, ρ (x j) ≤ M_ρ)
    {i : Fin N} (hiHat : xHat i ∈ interiorRegion Ω (2 * ε))
    (hw_diff : ∑ j : Fin N, |rawWeight η ε xHat i j - rawWeight η ε x i j| ≤ C_w * N * Real.sqrt β)
    (hdeg_i :
      |nodeDegree η ε x i - etaMassConst (d := d) η * N * ρ (x i)| ≤ C_iid * N * Real.sqrt β)
    (hlap_coord : ∀ k : Fin d,
      |(1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε x (fun m ↦ x m k) i -
          continuumLaplacian η ρ (fun y ↦ y k) (x i)| ≤
        C_iid * c3Norm (Metric.thickening 1 Ω) (fun y ↦ y k) * (Real.sqrt β / ε))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : IsC3OnClosure Ω φ) :
    let C_lap_hat := C_iid + 3 * C_w + 2 * (etaMassConst (d := d) η * M_ρ + C_iid) + 2 * C_L
    let D₀_hat := etaMassConst (d := d) η * M_ρ + C_iid + C_w
    let D₁_hat := (C_lap_hat + C_L) * (R_t + 1)
    let D₂_hat := 4 * D₀_hat
    |(1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε xHat (fun k ↦ φ (xHat k)) i -
        continuumLaplacian η ρ φ (xHat i)| ≤
      ((d : ℝ) * D₁_hat + (1 / 2 : ℝ) * (d : ℝ) ^ 2 * D₂_hat + (4 / 3 : ℝ) * D₀_hat + C_L) *
        c3Norm Ω φ * (Real.sqrt β / ε) := by
  intro C_lap_hat D₀_hat D₁_hat D₂_hat
  have hε_lt_1 : ε < 1 := hε_lt_3.trans (by norm_num)
  have hsqrtβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hsqrtβ_le : Real.sqrt β ≤ 1 := Real.sqrt_le_one.mpr hβ_le
  have hε_le_sqrtβ : ε ≤ Real.sqrt β :=
    (Real.sqrt_sq hε_pos.le).symm.trans_le (Real.sqrt_le_sqrt hε_sq)
  have hone_le_ratio : 1 ≤ Real.sqrt β / ε := (one_le_div hε_pos).mpr hε_le_sqrtβ
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hiHatΩ : xHat i ∈ Ω := interiorRegion_subset Ω (2 * ε) hiHat
  have hball_sub : Metric.ball (xHat i) (2 * ε) ⊆ Ω :=
    ball_subset_of_le_infDist_frontier hΩ.isOpen hiHat.1 hiHat.2
  have hnd_diff : |nodeDegree η ε xHat i - nodeDegree η ε x i| ≤ C_w * N * Real.sqrt β := by
    calc |nodeDegree η ε xHat i - nodeDegree η ε x i|
        = |∑ j : Fin N, (rawWeight η ε xHat i j - rawWeight η ε x i j)| := by
            rw [nodeDegree_def, nodeDegree_def, Finset.sum_sub_distrib]
      _ ≤ ∑ j : Fin N, |rawWeight η ε xHat i j - rawWeight η ε x i j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ C_w * N * Real.sqrt β := hw_diff
  have hdeg_hat_up : nodeDegree η ε xHat i ≤ D₀_hat * N := by
    have h1 : nodeDegree η ε xHat i ≤ nodeDegree η ε x i + C_w * N * Real.sqrt β := by
      linarith [(abs_le.mp hnd_diff).2]
    have h2 : nodeDegree η ε x i ≤
        etaMassConst (d := d) η * N * ρ (x i) + C_iid * N * Real.sqrt β := by
      linarith [(abs_le.mp hdeg_i).2]
    have h3 : etaMassConst (d := d) η * N * ρ (x i) ≤ etaMassConst (d := d) η * M_ρ * N := by
      have hm0 : 0 ≤ etaMassConst (d := d) η * N :=
        mul_nonneg (etaMassConst_nonneg hη.1) (Nat.cast_nonneg N)
      calc etaMassConst (d := d) η * N * ρ (x i)
          ≤ etaMassConst (d := d) η * N * M_ρ := mul_le_mul_of_nonneg_left (hρ_bd i) hm0
        _ = etaMassConst (d := d) η * M_ρ * N := by ring
    have h4 : C_iid * N * Real.sqrt β ≤ C_iid * N :=
      (mul_le_mul_of_nonneg_left hsqrtβ_le (by positivity)).trans_eq (mul_one _)
    have h5 : C_w * N * Real.sqrt β ≤ C_w * N :=
      (mul_le_mul_of_nonneg_left hsqrtβ_le (by positivity)).trans_eq (mul_one _)
    dsimp only [D₀_hat]
    linarith
  have h1_bd : ∀ k : Fin d, |∑ j : Fin N, rawWeight η ε xHat i j * (xHat j k - xHat i k)| ≤
      D₁_hat * N * ε * Real.sqrt β := fun k ↦ by
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ y k
    have hψ_thick : IsC3OnClosure (Metric.thickening 1 Ω) ψ :=
      isC3OnClosure_coordProj k (Metric.thickening 1 Ω)
    have hψ_Ω : IsC3OnClosure Ω ψ := isC3OnClosure_coordProj k Ω
    have hc3_thick : c3Norm (Metric.thickening 1 Ω) ψ ≤ R_t + 1 :=
      c3Norm_coordProj_le hR_t_pos hthick_ball k
    have hc3_Ω : c3Norm Ω ψ ≤ R_t + 1 :=
      c3Norm_coordProj_le hR_t_pos ((subset_thickening_one Ω).trans hthick_ball) k
    have hpert_k := abs_div_graphLaplacian_perturbation_le hΩ hη hC_L_pos hC_iid hM_ρ hC_L
      hε_pos hε_lt_3 hβ_pos hβ_le hε_le_sqrtβ hr_qtr hr_esb hN_pos hmem hdist hρ_bd hiHat
      hw_diff hdeg_i ψ hψ_thick (hlap_coord k)
    have hcont_k : |continuumLaplacian η ρ ψ (xHat i)| ≤
        C_L * (R_t + 1) * (Real.sqrt β / ε) :=
      (hC_L ψ hψ_Ω (xHat i) hiHatΩ).trans
        ((mul_le_mul_of_nonneg_left hc3_Ω hC_L_pos.le).trans
          (le_mul_of_one_le_right (by positivity) hone_le_ratio))
    have hC_lap_nn : 0 ≤ C_lap_hat := by
      have hm := etaMassConst_nonneg (d := d) hη.1
      dsimp only [C_lap_hat]; positivity
    have hgl_norm : |(1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε xHat (fun m ↦ xHat m k) i| ≤
        D₁_hat * (Real.sqrt β / ε) := by
      have h1 : |(1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε xHat (fun m ↦ xHat m k) i| ≤
          |(1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε xHat (fun m ↦ xHat m k) i -
            continuumLaplacian η ρ ψ (xHat i)| + |continuumLaplacian η ρ ψ (xHat i)| := by
        have := abs_add_le ((1 / ((N : ℝ) * ε ^ 2)) *
          graphLaplacian η ε xHat (fun m ↦ xHat m k) i -
          continuumLaplacian η ρ ψ (xHat i)) (continuumLaplacian η ρ ψ (xHat i))
        simpa only [sub_add_cancel] using this
      have h2 : C_lap_hat * c3Norm (Metric.thickening 1 Ω) ψ * (Real.sqrt β / ε) ≤
          C_lap_hat * (R_t + 1) * (Real.sqrt β / ε) := by gcongr
      calc |(1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε xHat (fun m ↦ xHat m k) i|
          ≤ C_lap_hat * (R_t + 1) * (Real.sqrt β / ε) +
              C_L * (R_t + 1) * (Real.sqrt β / ε) := h1.trans (add_le_add (hpert_k.trans h2)
                hcont_k)
        _ = D₁_hat * (Real.sqrt β / ε) := by dsimp only [D₁_hat]; ring
    have hden_pos : 0 < (N : ℝ) * ε ^ 2 := by positivity
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hden_pos), one_div, inv_mul_le_iff₀ hden_pos]
      at hgl_norm
    have hsum_neg : ∑ j : Fin N, rawWeight η ε xHat i j * (xHat j k - xHat i k) =
        -graphLaplacian η ε xHat (fun m ↦ xHat m k) i := by
      rw [graphLaplacian_eq_sum_rawWeight, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_neg, abs_neg]
    exact hgl_norm.trans_eq (by field_simp [hε_pos.ne'])
  have h2_bd : ∀ k l : Fin d,
      |∑ j : Fin N, rawWeight η ε xHat i j * ((xHat j k - xHat i k) * (xHat j l - xHat i l))| ≤
      D₂_hat * N * ε ^ 2 := fun k l ↦ by
    have hterm : ∀ j : Fin N,
        |rawWeight η ε xHat i j * ((xHat j k - xHat i k) * (xHat j l - xHat i l))| ≤
        rawWeight η ε xHat i j * (4 * ε ^ 2) := fun j ↦ by
      by_cases hdist2 : dist (xHat i) (xHat j) < 2 * ε
      · have hk : |xHat j k - xHat i k| ≤ 2 * ε := by
          have hle : |xHat j k - xHat i k| ≤ ‖xHat j - xHat i‖ :=
            PiLp.norm_apply_le (xHat j - xHat i) k
          rw [← dist_eq_norm, dist_comm] at hle
          exact hle.trans hdist2.le
        have hl : |xHat j l - xHat i l| ≤ 2 * ε := by
          have hle : |xHat j l - xHat i l| ≤ ‖xHat j - xHat i‖ :=
            PiLp.norm_apply_le (xHat j - xHat i) l
          rw [← dist_eq_norm, dist_comm] at hle
          exact hle.trans hdist2.le
        rw [abs_mul, abs_of_nonneg (rawWeight_nonneg hη hε_pos xHat i j), abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (rawWeight_nonneg hη hε_pos xHat i j)
        calc |xHat j k - xHat i k| * |xHat j l - xHat i l|
            ≤ (2 * ε) * (2 * ε) := mul_le_mul hk hl (abs_nonneg _) (by positivity)
          _ = 4 * ε ^ 2 := by ring
      · have hw0 : rawWeight η ε xHat i j = 0 :=
          rawWeight_eq_zero_of_ge_two_mul hη hε_pos xHat (not_lt.mp hdist2)
        rw [hw0]; simp
    calc |∑ j : Fin N, rawWeight η ε xHat i j *
            ((xHat j k - xHat i k) * (xHat j l - xHat i l))|
        ≤ ∑ j : Fin N, |rawWeight η ε xHat i j *
            ((xHat j k - xHat i k) * (xHat j l - xHat i l))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin N, rawWeight η ε xHat i j * (4 * ε ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
      _ = nodeDegree η ε xHat i * (4 * ε ^ 2) := by rw [← Finset.sum_mul, ← nodeDegree_def]
      _ ≤ (D₀_hat * N) * (4 * ε ^ 2) := mul_le_mul_of_nonneg_right hdeg_hat_up (by positivity)
      _ = D₂_hat * N * ε ^ 2 := by dsimp only [D₂_hat]; ring
  have hD₀_nn : 0 ≤ D₀_hat := by
    have hm := etaMassConst_nonneg (d := d) hη.1
    dsimp only [D₀_hat]; positivity
  have hD₂_nn : 0 ≤ D₂_hat := by dsimp only [D₂_hat]; positivity
  exact abs_div_graphLaplacian_sub_continuumLaplacian_le hΩ Set.Subset.rfl hΩ.isBounded hη hC_L
    hε_pos hε_lt_1.le hε_sq hN_pos hiHatΩ hball_sub hdeg_hat_up h1_bd h2_bd hD₀_nn hD₂_nn
    hC_L_pos.le hφ

/-- Simultaneous high-probability concentration for all perturbed point clouds
$\hat{\Omega}_N$ within radius $r \in (0, c\sqrt{\beta}\varepsilon]$ on
$\hat{\Omega}_N \setminus \partial_{2\varepsilon}\Omega$, with $C^3(\overline{\Omega})$ test
functions evaluated on $\Omega$. -/
theorem lemma_app_AdvAss {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleDomain Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsAdmissibleDensity Ω ρ) {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    [MeasureTheory.IsProbabilityMeasure (densityMeasure Ω ρ)] :
    ∃ ε₀ > 0, ∃ C > 0, ∃ c > 0, c < C ∧ ∀ (N : ℕ) {ε β r : ℝ},
      ε ∈ Set.Ioo (0 : ℝ) ε₀ → β ∈ Set.Icc (ε ^ 2) 1 →
      r ∈ Set.Ioc (0 : ℝ) (c * Real.sqrt β * ε) →
        (sampleMeasure (densityMeasure Ω ρ) β N).real
          {ω | ∀ xHat : Fin N → EuclideanSpace ℝ (Fin d),
            (∀ j, dist (samplePoints ω j) (xHat j) ≤ r) →
            (∀ i, xHat i ∈ Metric.thickening 1 Ω) ∧
            (∀ i, xHat i ∈ interiorRegion Ω (2 * ε) →
              |nodeDegree η ε xHat i - etaMassConst (d := d) η * N * ρ (xHat i)| ≤
                C * N * Real.sqrt β) ∧
            (∀ i, xHat i ∈ interiorRegion Ω (2 * ε) → c * N ≤ nodeDegree η ε xHat i) ∧
            (∀ i, xHat i ∈ interiorRegion Ω (2 * ε) →
              c * N * β ≤ labeledDegree η ε xHat (sampleLabels ω) i) ∧
            (∀ i, xHat i ∈ interiorRegion Ω (2 * ε) →
              ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsC3OnClosure Ω φ →
                |(1 / ((N : ℝ) * ε ^ 2)) *
                    graphLaplacian η ε xHat (fun k ↦ φ (xHat k)) i -
                  continuumLaplacian η ρ φ (xHat i)| ≤
                  C * c3Norm Ω φ * (Real.sqrt β / ε))} ≥
          1 - C * N * Real.exp (-c * N * β * ε ^ d) := by
  have hd : 0 < d := hΩ.dim_pos
  obtain ⟨C_iid, hC_iid, c_iid, hc_iid, hcC_iid, hcore⟩ := lemma_app_iidAss_core hΩ hρ hη
  obtain ⟨τ₀_u, hτ₀_u, C₁_u, hC₁_u, C₂_u, hC₂_u, C_u, hC_u, c_u, hc_u, hball_u⟩ :=
    lemma_app_BallBound_univ_uniform hΩ hρ
  obtain ⟨τ₀_l, hτ₀_l, C₁_l, hC₁_l, _, _, C_l, hC_l, c_l, hc_l, _, hball_l⟩ :=
    lemma_app_BallBound_uniform hΩ hρ
  obtain ⟨a_bb, ha_bb, C_bb, hC_bb, c_bb, hc_bb, hball_ind⟩ :=
    lemma_app_BallBound_univ_indicator hΩ hρ
  obtain ⟨M_raw, hbd_raw, hlip_raw⟩ := hρ.exists_upperBound
  let M_ρ : ℝ := max M_raw 1
  have hM_ρ_pos : 0 < M_ρ := lt_of_lt_of_le zero_lt_one (le_max_right M_raw 1)
  have hρ_bd1 : ∀ k ≤ 1, ∀ y ∈ Ω, ‖iteratedFDeriv ℝ k ρ y‖ ≤ M_ρ := fun k hk y hy ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
        (hbd_raw y hy).1.trans (le_max_left M_raw 1)
    · simpa only [norm_iteratedFDeriv_one] using (hbd_raw y hy).2.1.trans (le_max_left M_raw 1)
  have hρ_lip : ∀ x ∈ Ω, ∀ y ∈ Ω, |ρ x - ρ y| ≤ M_ρ * ‖x - y‖ := fun x hx y hy ↦
    (hlip_raw x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left M_raw 1) (norm_nonneg _))
  obtain ⟨C_L, hC_L_pos, hC_L⟩ := abs_continuumLaplacian_le η hΩ.isOpen hΩ.isBounded
    (hρ.contDiffOn.of_le (by norm_num)) hρ_bd1
  obtain ⟨R_t0, hRt0⟩ := (thickening_one_isBounded hΩ.isBounded).subset_ball
    (0 : EuclideanSpace ℝ (Fin d))
  let R_t : ℝ := max R_t0 1
  have hR_t_pos : 0 < R_t := lt_of_lt_of_le zero_lt_one (le_max_right R_t0 1)
  have hthick_ball : Metric.thickening 1 Ω ⊆ Metric.ball 0 R_t :=
    hRt0.trans (Metric.ball_subset_ball (le_max_left R_t0 1))
  let ε₀ : ℝ := min (1 / 3) (min (τ₀_u / 3) (τ₀_l * 2))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  let c_deg_u : ℝ := C₁_u / 2 ^ d
  let c_deg_l : ℝ := C₁_l / 2 ^ d
  let c_p_u : ℝ := min (c_u / 2 ^ d) (c_u * 3 ^ d)
  let c_p_l : ℝ := c_l / 2 ^ d
  let c_p_bb : ℝ := c_bb / 2 ^ d
  let c : ℝ := min (1 / 4) (min (min c_deg_u c_deg_l) (min c_iid (min c_p_u (min c_p_l c_p_bb))))
  have hc_pos : 0 < c := by positivity
  let vol1 : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)
  have hvol1 : 0 ≤ vol1 := ENNReal.toReal_nonneg
  let C_ind : ℝ := M_ρ * vol1 * ((d : ℝ) * (3 / 2 : ℝ) ^ (d - 1) +
    (1 + (3 / 2 : ℝ) * a_bb) * (3 / 2 : ℝ) ^ d + (1 + a_bb))
  let C_lip_w : ℝ := by
    classical exact if h : ∃ L : ℝ≥0, LipschitzOnWith L η (Set.Ici 0) then
      2 * (h.choose : ℝ) * C₂_u * 3 ^ d else 0
  let C_w : ℝ := max C_lip_w C_ind
  have hC_w0 : 0 ≤ C_w := by positivity
  let C_deg_hat : ℝ := C_w + C_iid + etaMassConst (d := d) η * M_ρ
  let C_lap_hat : ℝ := C_iid + 3 * C_w + 2 * (etaMassConst (d := d) η * M_ρ + C_iid) + 2 * C_L
  let D₀_hat : ℝ := etaMassConst (d := d) η * M_ρ + C_iid + C_w
  let D₁_hat : ℝ := (C_lap_hat + C_L) * (R_t + 1)
  let D₂_hat : ℝ := 4 * D₀_hat
  let C_lap_Ω : ℝ :=
    (d : ℝ) * D₁_hat + (1 / 2 : ℝ) * (d : ℝ) ^ 2 * D₂_hat + (4 / 3 : ℝ) * D₀_hat + C_L
  let C_prob : ℝ := C_iid + 2 * C_u + C_l + 2 * C_bb
  let C : ℝ := max (c + 1) (max C_deg_hat (max C_lap_Ω C_prob))
  have hC_pos : 0 < C := by positivity
  have hc_lt_C : c < C := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨ε₀, hε₀_pos, C, hC_pos, c, hc_pos, hc_lt_C, fun N {ε β r} hε hβ hr ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt_3 : ε < 1 / 3 := hε.2.trans_le (min_le_left _ _)
  have hε_lt_1 : ε < 1 := hε_lt_3.trans (by norm_num)
  have hε_Ioo_1 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε_pos, hε_lt_1⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le (sq_pos_of_pos hε_pos) hβ.1
  have hβ_le : β ≤ 1 := hβ.2
  have hβ_Icc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ_pos.le, hβ_le⟩
  have hsqrtβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hsqrtβ_le : Real.sqrt β ≤ 1 := Real.sqrt_le_one.mpr hβ_le
  have hε_le_sqrtβ : ε ≤ Real.sqrt β :=
    (Real.sqrt_sq hε_pos.le).symm.trans_le (Real.sqrt_le_sqrt hβ.1)
  have hone_le_ratio : 1 ≤ Real.sqrt β / ε := (one_le_div hε_pos).mpr hε_le_sqrtβ
  have hr0 : 0 ≤ r := hr.1.le
  have hrc : r ≤ c * Real.sqrt β * ε := hr.2
  have hr_qtr : r ≤ ε / 4 := calc
    r ≤ c * Real.sqrt β * ε := hrc
    _ ≤ (1 / 4 : ℝ) * 1 * ε := by gcongr; exact min_le_left _ _
    _ = ε / 4 := by ring
  have hr_marg : r ≤ min (ε / 2) (ε * Real.sqrt β) := le_min (by linarith) (by
    calc r ≤ c * Real.sqrt β * ε := hrc
      _ ≤ 1 * Real.sqrt β * ε := by gcongr; linarith [show c ≤ 1 / 4 from min_le_left _ _]
      _ = ε * Real.sqrt β := by ring)
  let μ := densityMeasure Ω ρ
  have : IsProbabilityMeasure (sampleMeasure μ β N) := isProbabilityMeasure_sampleMeasure μ hβ_Icc N
  have hseg : ∀ x ∈ interiorRegion Ω (2 * ε - r), Metric.ball x (2 * ε) ⊆ Metric.thickening 1 Ω :=
    fun x hx y hy ↦ by
      rw [Metric.thickening_eq_biUnion_ball]
      refine Set.mem_biUnion (interiorRegion_subset Ω (2 * ε - r) hx) ?_
      rw [Metric.mem_ball, dist_comm] at hy ⊢; linarith
  obtain ⟨E_iid, hE_iid_meas, hE_iid_prob, hE_iid_good⟩ :=
    hcore (Metric.thickening 1 Ω) (subset_thickening_one Ω) (thickening_one_isBounded hΩ.isBounded)
      N hε_Ioo_1 hβ hr0 hr_marg hseg
  have hε2_Ioo : ε / 2 ∈ Set.Ioo (0 : ℝ) τ₀_u :=
    ⟨half_pos hε_pos, by linarith [hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))]⟩
  have h3ε_Ioo : 3 * ε ∈ Set.Ioo (0 : ℝ) τ₀_u :=
    ⟨by positivity, by
      have : ε < τ₀_u / 3 := hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      linarith⟩
  have hε2l_Ioo : ε / 2 ∈ Set.Ioo (0 : ℝ) τ₀_l :=
    ⟨half_pos hε_pos, by
      have : ε < τ₀_l * 2 := hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      linarith⟩
  obtain ⟨Eu2, hEu2_meas, hEu2_prob, hEu2_good⟩ := hball_u N hβ_Icc hε2_Ioo
  obtain ⟨Eu3, hEu3_meas, hEu3_prob, hEu3_good⟩ := hball_u N hβ_Icc h3ε_Ioo
  let El2 : Set (SampleSpace d N) := {ω | ∀ i : Fin N,
    C₁_l * N * β * (ε / 2) ^ d ≤
      ((ballSubsetCount (samplePoints ω) (sampleLabels ω) (ε / 2) i : ℕ) : ℝ)}
  have hEl2_meas : MeasurableSet El2 := by
    rw [show El2 = ⋂ i : Fin N, {ω : SampleSpace d N | C₁_l * N * β * (ε / 2) ^ d ≤
        ((ballSubsetCount (samplePoints ω) (sampleLabels ω) (ε / 2) i : ℕ) : ℝ)} from
      by ext ω; simp [El2]]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le measurable_const (measurable_ballSubsetCount_sampleLabels (ε / 2) i)
  have hEl2_prob : (sampleMeasure μ β N).real El2 ≥
      1 - C_l * N * Real.exp (-c_l * N * β * (ε / 2) ^ d) :=
    (hball_l N hβ_Icc hε2l_Ioo).trans (measureReal_mono (fun ω h i ↦ (h i).1) (measure_ne_top _ _))
  let τ₁ : ℝ := ε - 2 * r
  let τ₂ : ℝ := ε + 2 * r
  have hτ₁_Ioc : τ₁ ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hτ₂_Ioc : τ₂ ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hϑ_Ioc : Real.sqrt β ∈ Set.Ioc (0 : ℝ) 1 := ⟨hsqrtβ_pos, hsqrtβ_le⟩
  obtain ⟨E_bb1, hE_bb1_meas, hE_bb1_prob, hE_bb1_good⟩ := hball_ind N hβ_Icc hτ₁_Ioc hϑ_Ioc
  obtain ⟨E_bb2, hE_bb2_meas, hE_bb2_prob, hE_bb2_good⟩ := hball_ind N hβ_Icc hτ₂_Ioc hϑ_Ioc
  obtain ⟨hEa_meas, hEa_prob⟩ := exists_goodSet_inter hE_iid_meas hEu2_meas hE_iid_prob hEu2_prob
  obtain ⟨hEb_meas, hEb_prob⟩ := exists_goodSet_inter hEa_meas hEu3_meas hEa_prob hEu3_prob
  obtain ⟨hEc_meas, hEc_prob⟩ := exists_goodSet_inter hEb_meas hEl2_meas hEb_prob hEl2_prob
  obtain ⟨hEd_meas, hEd_prob⟩ := exists_goodSet_inter hEc_meas hE_bb1_meas hEc_prob hE_bb1_prob
  obtain ⟨hE_all_meas, hE_all_prob⟩ :=
    exists_goodSet_inter hEd_meas hE_bb2_meas hEd_prob hE_bb2_prob
  let E_all := ((((E_iid ∩ Eu2) ∩ Eu3) ∩ El2) ∩ E_bb1) ∩ E_bb2
  have hE_all_final : (sampleMeasure μ β N).real E_all ≥
      1 - C * N * Real.exp (-c * N * β * ε ^ d) := by
    have hc_iid_le : c ≤ c_iid :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have hc_u2_le : c * (N : ℝ) * β * ε ^ d ≤ c_u * (N : ℝ) * (ε / 2) ^ d := by
      have hc1 : c ≤ c_u / 2 ^ d := (((min_le_right _ _).trans (min_le_right _ _)).trans
        (min_le_right _ _)).trans ((min_le_left _ _).trans (min_le_left _ _))
      calc c * (N : ℝ) * β * ε ^ d
          ≤ (c_u / 2 ^ d) * (N : ℝ) * 1 * ε ^ d :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg N)) hβ_le
                hβ_pos.le (by positivity)) (pow_nonneg hε_pos.le d)
        _ = c_u * (N : ℝ) * (ε / 2) ^ d := by rw [div_pow]; ring
    have hc_u3_le : c * (N : ℝ) * β * ε ^ d ≤ c_u * (N : ℝ) * (3 * ε) ^ d := by
      have hc1 : c ≤ c_u * 3 ^ d := (((min_le_right _ _).trans (min_le_right _ _)).trans
        (min_le_right _ _)).trans ((min_le_left _ _).trans (min_le_right _ _))
      calc c * (N : ℝ) * β * ε ^ d
          ≤ (c_u * 3 ^ d) * (N : ℝ) * 1 * ε ^ d :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg N)) hβ_le
                hβ_pos.le (by positivity)) (pow_nonneg hε_pos.le d)
        _ = c_u * (N : ℝ) * (3 * ε) ^ d := by rw [mul_pow]; ring
    have hc_l2_le : c * (N : ℝ) * β * ε ^ d ≤ c_l * (N : ℝ) * β * (ε / 2) ^ d := by
      have hc1 : c ≤ c_l / 2 ^ d := (((min_le_right _ _).trans (min_le_right _ _)).trans
        (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_left _ _))
      calc c * (N : ℝ) * β * ε ^ d
          ≤ (c_l / 2 ^ d) * (N : ℝ) * β * ε ^ d :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg N))
                hβ_pos.le) (pow_nonneg hε_pos.le d)
        _ = c_l * (N : ℝ) * β * (ε / 2) ^ d := by rw [div_pow]; ring
    have hc_bb1_le : c * (N : ℝ) * β * ε ^ d ≤ c_bb * (N : ℝ) * τ₁ ^ d * Real.sqrt β ^ 2 := by
      have hc1 : c ≤ c_bb / 2 ^ d := (((min_le_right _ _).trans (min_le_right _ _)).trans
        (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hτ₁_ge : ε / 2 ≤ τ₁ := by dsimp [τ₁]; linarith
      rw [Real.sq_sqrt hβ_pos.le]
      calc c * (N : ℝ) * β * ε ^ d
          ≤ (c_bb / 2 ^ d) * (N : ℝ) * β * ε ^ d :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg N))
                hβ_pos.le) (pow_nonneg hε_pos.le d)
        _ = c_bb * (N : ℝ) * (ε / 2) ^ d * β := by rw [div_pow]; ring
        _ ≤ c_bb * (N : ℝ) * τ₁ ^ d * β :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hε_pos).le hτ₁_ge d)
                (mul_nonneg hc_bb.le (Nat.cast_nonneg N))) hβ_pos.le
    have hc_bb2_le : c * (N : ℝ) * β * ε ^ d ≤ c_bb * (N : ℝ) * τ₂ ^ d * Real.sqrt β ^ 2 := by
      have hc1 : c ≤ c_bb / 2 ^ d := (((min_le_right _ _).trans (min_le_right _ _)).trans
        (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hτ₂_ge : ε / 2 ≤ τ₂ := by dsimp [τ₂]; linarith
      rw [Real.sq_sqrt hβ_pos.le]
      calc c * (N : ℝ) * β * ε ^ d
          ≤ (c_bb / 2 ^ d) * (N : ℝ) * β * ε ^ d :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg N))
                hβ_pos.le) (pow_nonneg hε_pos.le d)
        _ = c_bb * (N : ℝ) * (ε / 2) ^ d * β := by rw [div_pow]; ring
        _ ≤ c_bb * (N : ℝ) * τ₂ ^ d * β :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hε_pos).le hτ₂_ge d)
                (mul_nonneg hc_bb.le (Nat.cast_nonneg N))) hβ_pos.le
    have hC_ge : C_prob ≤ C :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h1_exp : c * (N : ℝ) * β * ε ^ d ≤ c_iid * (N : ℝ) * β * ε ^ d :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_iid_le (Nat.cast_nonneg N))
          hβ_pos.le) (pow_nonneg hε_pos.le d)
    have h1 : C_iid * N * Real.exp (-c_iid * N * β * ε ^ d) ≤
        C_iid * N * Real.exp (-c * N * β * ε ^ d) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    have h2 : C_u * N * Real.exp (-c_u * N * (ε / 2) ^ d) ≤
        C_u * N * Real.exp (-c * N * β * ε ^ d) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    have h3 : C_u * N * Real.exp (-c_u * N * (3 * ε) ^ d) ≤
        C_u * N * Real.exp (-c * N * β * ε ^ d) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    have h4 : C_l * N * Real.exp (-c_l * N * β * (ε / 2) ^ d) ≤
        C_l * N * Real.exp (-c * N * β * ε ^ d) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    have h5 : C_bb * N * Real.exp (-c_bb * N * τ₁ ^ d * Real.sqrt β ^ 2) ≤
        C_bb * N * Real.exp (-c * N * β * ε ^ d) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    have h6 : C_bb * N * Real.exp (-c_bb * N * τ₂ ^ d * Real.sqrt β ^ 2) ≤
        C_bb * N * Real.exp (-c * N * β * ε ^ d) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    dsimp only [C_prob] at hC_ge
    have hprob_sum : (C_iid + 2 * C_u + C_l + 2 * C_bb) * N * Real.exp (-c * N * β * ε ^ d) ≤
        C * N * Real.exp (-c * N * β * ε ^ d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (Nat.cast_nonneg N))
        (Real.exp_pos _).le
    linarith [hE_all_prob]
  have hsub : {ω : SampleSpace d N | ∀ i : Fin N, samplePoints ω i ∈ Ω} ∩ E_all ⊆
      {ω | ∀ xHat : Fin N → EuclideanSpace ℝ (Fin d),
        (∀ j, dist (samplePoints ω j) (xHat j) ≤ r) →
        (∀ i, xHat i ∈ Metric.thickening 1 Ω) ∧
        (∀ i, xHat i ∈ interiorRegion Ω (2 * ε) →
          |nodeDegree η ε xHat i - etaMassConst (d := d) η * N * ρ (xHat i)| ≤
            C * N * Real.sqrt β) ∧
        (∀ i, xHat i ∈ interiorRegion Ω (2 * ε) → c * N ≤ nodeDegree η ε xHat i) ∧
        (∀ i, xHat i ∈ interiorRegion Ω (2 * ε) →
          c * N * β ≤ labeledDegree η ε xHat (sampleLabels ω) i) ∧
        (∀ i, xHat i ∈ interiorRegion Ω (2 * ε) →
          ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsC3OnClosure Ω φ →
            |(1 / ((N : ℝ) * ε ^ 2)) *
                graphLaplacian η ε xHat (fun k ↦ φ (xHat k)) i -
              continuumLaplacian η ρ φ (xHat i)| ≤
              C * c3Norm Ω φ * (Real.sqrt β / ε))} := by
    intro ω ⟨hmem, hω⟩ xHat hdist
    rcases hω with ⟨⟨⟨⟨⟨hiid, hu2⟩, hu3⟩, hl2⟩, hbb1⟩, hbb2⟩
    have hthick : ∀ i, xHat i ∈ Metric.thickening 1 Ω := fun i ↦ by
      rw [Metric.thickening_eq_biUnion_ball]
      refine Set.mem_biUnion (hmem i) ?_
      rw [Metric.mem_ball, dist_comm]; exact (hdist i).trans_lt (by linarith)
    have hi_int_of : ∀ i, xHat i ∈ interiorRegion Ω (2 * ε) →
        samplePoints ω i ∈ interiorRegion Ω (2 * ε - r) := fun i hiHat ↦
      ⟨hmem i, by
        have htri : Metric.infDist (xHat i) (frontier Ω) ≤
            Metric.infDist (samplePoints ω i) (frontier Ω) + dist (xHat i) (samplePoints ω i) :=
          Metric.infDist_le_infDist_add_dist
        rw [dist_comm] at htri
        linarith [hiHat.2, hdist i]⟩
    have hw_diff_of : ∀ i, xHat i ∈ interiorRegion Ω (2 * ε) →
        ∑ j : Fin N, |rawWeight η ε xHat i j - rawWeight η ε (samplePoints ω) i j| ≤
          C_w * N * Real.sqrt β := fun i hiHat ↦ by
      have hi_int := hi_int_of i hiHat
      rcases hη.2.2.2.2 with hlip_ex | h_ind
      · have hC_lip_eq : C_lip_w = 2 * (hlip_ex.choose : ℝ) * C₂_u * 3 ^ d := by
          classical
          dsimp [C_lip_w]
          split_ifs
          rfl
        have hstep := sum_abs_rawWeight_sub_le_of_lip hη hlip_ex.choose_spec hε_pos hr0
          (by linarith) hdist i
        have hball_le : ((ballSubsetCount (samplePoints ω) Finset.univ (3 * ε) i : ℕ) : ℝ) ≤
            C₂_u * N * (3 * ε) ^ d := (hEu3_good ω hu3 i).2
        have hrε : r / ε ≤ Real.sqrt β := (div_le_iff₀ hε_pos).mpr (by
          have := hr_marg.trans (min_le_right _ _); linarith)
        have hCW_ge : 2 * (hlip_ex.choose : ℝ) * C₂_u * 3 ^ d ≤ C_w :=
          hC_lip_eq ▸ le_max_left C_lip_w C_ind
        calc ∑ j : Fin N, |rawWeight η ε xHat i j - rawWeight η ε (samplePoints ω) i j|
            ≤ 2 * (hlip_ex.choose : ℝ) * (r / ε) * (ε ^ d)⁻¹ *
                ((ballSubsetCount (samplePoints ω) Finset.univ (3 * ε) i : ℕ) : ℝ) :=
              hstep
          _ ≤ 2 * (hlip_ex.choose : ℝ) * (r / ε) * (ε ^ d)⁻¹ * (C₂_u * N * (3 * ε) ^ d) := by
              gcongr
          _ = (2 * (hlip_ex.choose : ℝ) * C₂_u * 3 ^ d) * N * (r / ε) := by
              rw [mul_pow]; field_simp [pow_ne_zero d hε_pos.ne']
          _ ≤ C_w * N * Real.sqrt β :=
              mul_le_mul (mul_le_mul_of_nonneg_right hCW_ge (Nat.cast_nonneg N)) hrε
                (div_nonneg hr0 hε_pos.le) (by positivity)
      · have hρ_xi : ρ (samplePoints ω i) ≤ M_ρ :=
          (le_abs_self _).trans ((hbd_raw _ (hmem i)).1.trans (le_max_left M_raw 1))
        have h4r : 4 * r ≤ Real.sqrt β * ε := by
          have hc4 : c ≤ 1 / 4 := min_le_left _ _
          have : c * Real.sqrt β * ε ≤ (1 / 4) * Real.sqrt β * ε := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc4 hsqrtβ_pos.le)
              hε_pos.le
          linarith
        exact (sum_abs_rawWeight_sub_adv_ind hΩ hρ h_ind hM_ρ_pos.le ha_bb hε_pos hε_le_sqrtβ
          hβ_pos hr0 hr_qtr h4r hdist (hmem i) hρ_xi hi_int
          (hE_bb1_good ω hbb1 i (hmem i)).1 (hE_bb2_good ω hbb2 i (hmem i)).2).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C_lip_w C_ind)
            (Nat.cast_nonneg N)) hsqrtβ_pos.le)
    refine ⟨hthick, ?_, ?_, ?_, ?_⟩
    · intro i hiHat
      have hi_int := hi_int_of i hiHat
      have hiid_i := hE_iid_good ω hiid hmem i hi_int
      have hw_diff := hw_diff_of i hiHat
      have hnd_diff : |nodeDegree η ε xHat i - nodeDegree η ε (samplePoints ω) i| ≤
          C_w * N * Real.sqrt β := by
        rw [nodeDegree_def, nodeDegree_def, ← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans hw_diff
      have hρ_diff : |etaMassConst (d := d) η * N * ρ (xHat i) -
          etaMassConst (d := d) η * N * ρ (samplePoints ω i)| ≤
          etaMassConst (d := d) η * M_ρ * N * Real.sqrt β := by
        rw [show etaMassConst (d := d) η * N * ρ (xHat i) -
            etaMassConst (d := d) η * N * ρ (samplePoints ω i) =
            etaMassConst (d := d) η * N * (ρ (xHat i) - ρ (samplePoints ω i)) by ring,
          abs_mul, abs_mul, abs_of_nonneg (etaMassConst_nonneg hη.1),
          abs_of_nonneg (Nat.cast_nonneg N)]
        have hlip := hρ_lip (xHat i) (interiorRegion_subset Ω (2 * ε) hiHat)
          (samplePoints ω i) (hmem i)
        rw [← dist_eq_norm, dist_comm] at hlip
        have hr_sb : r ≤ Real.sqrt β := (hr_marg.trans (min_le_right _ _)).trans
          (mul_le_of_le_one_left hsqrtβ_pos.le hε_lt_1.le)
        have hlip_r : |ρ (xHat i) - ρ (samplePoints ω i)| ≤ M_ρ * r :=
          hlip.trans (mul_le_mul_of_nonneg_left (hdist i) hM_ρ_pos.le)
        have hm0 : 0 ≤ etaMassConst (d := d) η * N :=
          mul_nonneg (etaMassConst_nonneg hη.1) (Nat.cast_nonneg N)
        calc etaMassConst (d := d) η * N * |ρ (xHat i) - ρ (samplePoints ω i)|
            ≤ etaMassConst (d := d) η * N * (M_ρ * r) := mul_le_mul_of_nonneg_left hlip_r hm0
          _ ≤ etaMassConst (d := d) η * N * (M_ρ * Real.sqrt β) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_sb hM_ρ_pos.le) hm0
          _ = etaMassConst (d := d) η * M_ρ * N * Real.sqrt β := by ring
      have hC_ge : C_deg_hat ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      have htot := (abs_sub_le (nodeDegree η ε xHat i) (nodeDegree η ε (samplePoints ω) i)
        (etaMassConst (d := d) η * N * ρ (xHat i))).trans (add_le_add hnd_diff
        ((abs_sub_le (nodeDegree η ε (samplePoints ω) i)
          (etaMassConst (d := d) η * N * ρ (samplePoints ω i))
          (etaMassConst (d := d) η * N * ρ (xHat i))).trans (add_le_add hiid_i.1
          (by simpa [abs_sub_comm] using hρ_diff))))
      dsimp [C_deg_hat] at hC_ge
      calc |nodeDegree η ε xHat i - etaMassConst (d := d) η * N * ρ (xHat i)|
          ≤ C_deg_hat * N * Real.sqrt β := by linarith
        _ ≤ C * N * Real.sqrt β :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (Nat.cast_nonneg N))
              hsqrtβ_pos.le
    · intro i _
      have hsub_sum : ((ballSubsetCount (samplePoints ω) Finset.univ (ε / 2) i : ℕ) : ℝ) *
            (ε ^ d)⁻¹ ≤ nodeDegree η ε xHat i := by
        rw [nodeDegree_def, ballSubsetCount_def, Finset.card_eq_sum_ones, Nat.cast_sum,
          Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs with hdist_ij
        · have hdist_hat : dist (xHat i) (xHat j) ≤ ε :=
            calc dist (xHat i) (xHat j) ≤ dist (xHat i) (samplePoints ω i) +
                  dist (samplePoints ω i) (xHat j) := dist_triangle _ _ _
              _ ≤ dist (xHat i) (samplePoints ω i) +
                  (dist (samplePoints ω i) (samplePoints ω j) +
                    dist (samplePoints ω j) (xHat j)) :=
                  add_le_add le_rfl (dist_triangle (samplePoints ω i) (samplePoints ω j) (xHat j))
              _ ≤ r + (ε / 2 + r) := by
                  rw [dist_comm (xHat i) (samplePoints ω i)]; linarith [hdist i, hdist j]
              _ ≤ ε := by linarith
          simpa using rawWeight_ge_inv_pow_of_le hη hε_pos xHat hdist_hat
        · simpa using rawWeight_nonneg hη hε_pos xHat i j
      have hc1 : c ≤ c_deg_u :=
        ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
      calc c * (N : ℝ) ≤ (C₁_u / 2 ^ d) * (N : ℝ) :=
            (mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg N)).trans_eq rfl
        _ = (C₁_u * (N : ℝ) * (ε / 2) ^ d) * (ε ^ d)⁻¹ := by
            rw [div_pow]; field_simp [pow_ne_zero d hε_pos.ne']
        _ ≤ ((ballSubsetCount (samplePoints ω) Finset.univ (ε / 2) i : ℕ) : ℝ) * (ε ^ d)⁻¹ :=
            mul_le_mul_of_nonneg_right (hEu2_good ω hu2 i).1
              (inv_nonneg.mpr (pow_nonneg hε_pos.le d))
        _ ≤ nodeDegree η ε xHat i := hsub_sum
    · intro i _
      have hsub_sum : ((ballSubsetCount (samplePoints ω) (sampleLabels ω) (ε / 2) i : ℕ) : ℝ) *
            (ε ^ d)⁻¹ ≤ labeledDegree η ε xHat (sampleLabels ω) i := by
        rw [labeledDegree_def, ballSubsetCount_def, Finset.card_eq_sum_ones, Nat.cast_sum,
          Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs with hdist_ij
        · have hdist_hat : dist (xHat i) (xHat j) ≤ ε :=
            calc dist (xHat i) (xHat j) ≤ dist (xHat i) (samplePoints ω i) +
                  dist (samplePoints ω i) (xHat j) := dist_triangle _ _ _
              _ ≤ dist (xHat i) (samplePoints ω i) +
                  (dist (samplePoints ω i) (samplePoints ω j) +
                    dist (samplePoints ω j) (xHat j)) :=
                  add_le_add le_rfl (dist_triangle (samplePoints ω i) (samplePoints ω j) (xHat j))
              _ ≤ r + (ε / 2 + r) := by
                  rw [dist_comm (xHat i) (samplePoints ω i)]; linarith [hdist i, hdist j]
              _ ≤ ε := by linarith
          simpa using rawWeight_ge_inv_pow_of_le hη hε_pos xHat hdist_hat
        · simpa using rawWeight_nonneg hη hε_pos xHat i j
      have hc1 : c ≤ c_deg_l :=
        ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
      calc c * (N : ℝ) * β ≤ (C₁_l / 2 ^ d) * (N : ℝ) * β :=
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg N))
              hβ_pos.le).trans_eq rfl
        _ = (C₁_l * (N : ℝ) * β * (ε / 2) ^ d) * (ε ^ d)⁻¹ := by
            rw [div_pow]; field_simp [pow_ne_zero d hε_pos.ne']
        _ ≤ ((ballSubsetCount (samplePoints ω) (sampleLabels ω) (ε / 2) i : ℕ) : ℝ) * (ε ^ d)⁻¹ :=
            mul_le_mul_of_nonneg_right (hl2 i) (inv_nonneg.mpr (pow_nonneg hε_pos.le d))
        _ ≤ labeledDegree η ε xHat (sampleLabels ω) i := hsub_sum
    · intro i hiHat φ hφ
      rcases Nat.eq_zero_or_pos N with rfl | hN_pos
      · exact i.elim0
      have hiid_i := hE_iid_good ω hiid hmem i (hi_int_of i hiHat)
      have hρ_bd_j : ∀ j, ρ (samplePoints ω j) ≤ M_ρ := fun j ↦
        (le_abs_self _).trans ((hbd_raw _ (hmem j)).1.trans (le_max_left M_raw 1))
      have hlap := abs_div_graphLaplacian_perturbation_on_domain_le hΩ hη hC_L_pos hC_w0 hC_iid
        hM_ρ_pos.le hR_t_pos hthick_ball hC_L hε_pos hε_lt_3 hβ_pos hβ_le hβ.1 hr_qtr
        (hr_marg.trans (min_le_right _ _)) hN_pos hmem hdist hρ_bd_j hiHat (hw_diff_of i hiHat)
        hiid_i.1 (fun k ↦ hiid_i.2.2.2 (fun y ↦ y k)
          (isC3OnClosure_coordProj k (Metric.thickening 1 Ω))) φ hφ
      have hC_ge : C_lap_Ω ≤ C :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hc3 := c3Norm_nonneg Ω φ
      dsimp only [C_lap_Ω, D₁_hat, D₂_hat, D₀_hat, C_lap_hat] at hC_ge
      exact hlap.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hc3)
        (div_nonneg hsqrtβ_pos.le hε_pos.le))
  have hinter : (sampleMeasure μ β N).real
      ({ω : SampleSpace d N | ∀ i : Fin N, samplePoints ω i ∈ Ω} ∩ E_all) =
      (sampleMeasure μ β N).real E_all := by
    refine measureReal_congr (Filter.eventuallyEqSet_iff.mpr ?_)
    filter_upwards [ae_samplePoints_mem hΩ ρ hβ_Icc] with ω hω
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hω, h⟩⟩
  exact hE_all_final.trans (by rw [← hinter]; exact measureReal_mono hsub (measure_ne_top _ _))

/-- Positive labeled degree guarantees that vertex $i$ is reachable from some labeled vertex in
$Z$ in the support graph of `adjWeight η ε x`. -/
theorem exists_reachable_of_labeledDegree_pos {d N : ℕ} {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {ε : ℝ} (hε : 0 < ε) {x : Fin N → EuclideanSpace ℝ (Fin d)} {Z : Finset (Fin N)}
    {i : Fin N} (hpos : 0 < labeledDegree η ε x Z i) :
    ∃ z ∈ Z, (WeightedGraph.supportGraph (adjWeight η ε x)
      (isGraphWeight_adjWeight hη hε x)).Reachable i z := by
  rw [labeledDegree_def] at hpos
  obtain ⟨z, hzZ, hzw⟩ : ∃ z ∈ Z, 0 < rawWeight η ε x i z := by
    by_contra hno; push Not at hno
    exact hpos.not_ge (Finset.sum_nonpos fun z hz ↦ hno z hz)
  refine ⟨z, hzZ, ?_⟩
  by_cases hiz : i = z
  · subst hiz; exact SimpleGraph.Reachable.refl i
  · exact SimpleGraph.Adj.reachable
      ((WeightedGraph.supportGraph_adj _ _ i z).mpr (by rwa [adjWeight_of_ne η ε x hiz]))

end AdversarialConcentration

end Papers.arxiv_2104_10837
