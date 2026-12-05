module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adem Kaya, "Multigrid as an exact solver",
   arXiv:2101.12005 (v1), https://arxiv.org/abs/2101.12005. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import «Papers».arxiv_2101_12005.TwoGridExactSolver
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Oscillatory Smoother Comparison and Figure 1 Spectrum Bounds (`n = 33`)

Formalizes the Section 3 source discrepancy resolution and Figure 1 spectrum bounds for
`arXiv:2101.12005v1` (`manuscript.tex`, `manuscript.tex:532-538`
and Figure 1 ``, `exactjacobi.png`) on `n = 33` (`p = 15`) under
standard Lean axioms:

- `Papers.arxiv_2101_12005.oscillatory_smoother_n33_comparison`: sharp comparison of
  oscillatory-mode (`16 ≤ k ≤ 31`, 0-based `15 ≤ k.1 < 31`) eigenvalues for `S_J(1, 1 / 2)`
  versus `S_J(2 / 3, 2 / 3)` on `n = 33`.
- `Papers.arxiv_2101_12005.smoother_n33_sign_and_range`: full-spectrum `[0, 1)` range for
  `S_J(2 / 3, 2 / 3)` and sign profile (positive on smooth modes `k.1 < 15`, zero at `k.1 = 15`,
  negative on strictly oscillatory modes `15 < k.1`) for `S_J(1, 1 / 2)`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2101_12005

private lemma smootherEig_two_thirds_eq (p : ℕ) (k : Fin (2 * p + 1)) :
    weightedJacobiSmootherEig p [2 / 3, 2 / 3] k =
      (1 - (4 / 3 : ℝ) * Real.sin (modeAngle p k) ^ 2) ^ 2 := by
  simp only [weightedJacobiSmootherEig_cons, weightedJacobiSmootherEig_nil, mul_one,
    weightedJacobiStepEig_def]; ring

private lemma smootherEig_exact_weights_eq (p : ℕ) (k : Fin (2 * p + 1)) :
    weightedJacobiSmootherEig p [1, 1 / 2] k =
      -(1 / 8 - 1 / 2 * (Real.cos (2 * modeAngle p k) + 1 / 2) ^ 2) := by
  simp only [weightedJacobiSmootherEig_cons, weightedJacobiSmootherEig_nil, mul_one,
    weightedJacobiStepEig_def]
  have hcos : Real.cos (2 * modeAngle p k) = 1 - 2 * Real.sin (modeAngle p k) ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']; ring
  rw [hcos]; ring

private lemma modeAngle_fifteen (k : Fin 31) :
    modeAngle 15 k = ((k.1 + 1 : ℝ) * Real.pi) / 64 := by rw [modeAngle_def]; norm_num

private lemma sin_sq_modeAngle_fifteen_bounds (k : Fin 31) (hk : 15 ≤ k.1) :
    1 / 2 ≤ Real.sin (modeAngle 15 k) ^ 2 ∧ Real.sin (modeAngle 15 k) ^ 2 < 1 := by
  rw [modeAngle_fifteen]
  have hlo_ang : Real.pi / 4 ≤ ((k.1 + 1 : ℝ) * Real.pi) / 64 := by
    rw [div_le_div_iff₀ four_pos (by positivity)]
    have hk_real : (16 : ℝ) ≤ (k.1 : ℝ) + 1 := by exact_mod_cast (by omega : 16 ≤ k.1 + 1)
    nlinarith [Real.pi_pos]
  have hhi_ang : ((k.1 + 1 : ℝ) * Real.pi) / 64 < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hk_real : (k.1 : ℝ) + 1 < 32 := by exact_mod_cast (by omega : k.1 + 1 < 32)
    nlinarith [Real.pi_pos]
  have hsin_lo : Real.sqrt 2 / 2 ≤ Real.sin (((k.1 + 1 : ℝ) * Real.pi) / 64) := by
    rw [← Real.sin_pi_div_four]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (le_of_lt hhi_ang) hlo_ang
  have hsin_hi : Real.sin (((k.1 + 1 : ℝ) * Real.pi) / 64) < 1 := by
    conv_rhs => rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) le_rfl hhi_ang
  have hsin_nonneg : 0 ≤ Real.sin (((k.1 + 1 : ℝ) * Real.pi) / 64) :=
    le_trans (by positivity) hsin_lo
  have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hsq_lo : (Real.sqrt 2 / 2) ^ 2 ≤ Real.sin (((k.1 + 1 : ℝ) * Real.pi) / 64) ^ 2 := by gcongr
  have hsq_hi : Real.sin (((k.1 + 1 : ℝ) * Real.pi) / 64) ^ 2 < 1 ^ 2 := by gcongr
  refine ⟨by linarith, by linarith⟩

private lemma osc_n33_two_thirds (k : Fin 31) (hk : 15 ≤ k.1) :
    0 ≤ weightedJacobiSmootherEig 15 [2 / 3, 2 / 3] k ∧
      weightedJacobiSmootherEig 15 [2 / 3, 2 / 3] k ≤ 1 / 9 := by
  rw [smootherEig_two_thirds_eq]
  obtain ⟨hlo, hhi⟩ := sin_sq_modeAngle_fifteen_bounds k hk
  refine ⟨sq_nonneg _, ?_⟩
  have habs : |1 - (4 / 3 : ℝ) * Real.sin (modeAngle 15 k) ^ 2| ≤ 1 / 3 := by
    rw [abs_le]; constructor <;> linarith
  nlinarith [abs_nonneg (1 - (4 / 3 : ℝ) * Real.sin (modeAngle 15 k) ^ 2),
    sq_abs (1 - (4 / 3 : ℝ) * Real.sin (modeAngle 15 k) ^ 2)]

private lemma osc_n33_exact_k20_and_k21 :
    let y20 := Real.cos (2 * modeAngle 15 ⟨20, by omega⟩) + 1 / 2
    let y21 := Real.cos (2 * modeAngle 15 ⟨21, by omega⟩) + 1 / 2
    (0.0283 : ℝ) < y20 ∧ y20 < 0.02861 ∧ y21 < -y20 := by
  intro y20 y21
  let δ : ℝ := Real.pi / 96
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hδ_lo : (0.0327239 : ℝ) < δ := by dsimp only [δ]; linarith
  have hδ_hi : δ < (0.032725 : ℝ) := by dsimp only [δ]; linarith
  have hδ_pos : 0 < δ := by linarith
  have hsqrt3_lo : (1.732 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt3_hi : Real.sqrt 3 < (1.7321 : ℝ) := by rw [Real.sqrt_lt' (by positivity)]; norm_num
  have hang20 : 2 * modeAngle 15 ⟨20, by omega⟩ = Real.pi - (Real.pi / 3 + δ) := by
    rw [modeAngle_fifteen]; dsimp only [δ]; ring
  have hy20_eq : y20 = Real.sin (δ / 2) ^ 2 + Real.sqrt 3 / 2 * Real.sin δ := by
    dsimp only [y20]
    rw [hang20, Real.cos_pi_sub, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hcos_half : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
      have h2 : δ = 2 * (δ / 2) := by ring
      conv_lhs => rw [h2, Real.cos_two_mul, Real.cos_sq']
      ring_nf
    rw [hcos_half]; ring
  have hsin_δ_hi : Real.sin δ < 0.032725 :=
    lt_of_le_of_lt (Real.sin_le (le_of_lt hδ_pos)) hδ_hi
  have hsin_δ_lo : (0.032718 : ℝ) < Real.sin δ := by
    have hgt := Real.sin_gt_sub_cube hδ_pos
    have hcube : δ ^ 3 / 6 < (0.032725 : ℝ) ^ 3 / 6 := by gcongr
    linarith
  have hsin_half_sq_hi : Real.sin (δ / 2) ^ 2 < (0.032725 : ℝ) ^ 2 / 4 := by
    have hnonneg : 0 ≤ Real.sin (δ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hle : Real.sin (δ / 2) ≤ δ / 2 := Real.sin_le (by linarith)
    have hsq : Real.sin (δ / 2) ^ 2 ≤ (δ / 2) ^ 2 := by nlinarith
    have hbound : (δ / 2) ^ 2 < (0.032725 : ℝ) ^ 2 / 4 := by nlinarith
    linarith
  have hy20_lo : (0.0283 : ℝ) < y20 := by
    rw [hy20_eq]; have hsq_nonneg : 0 ≤ Real.sin (δ / 2) ^ 2 := sq_nonneg _; nlinarith
  have hy20_hi : y20 < (0.02861 : ℝ) := by rw [hy20_eq]; nlinarith
  have hang21 : 2 * modeAngle 15 ⟨21, by omega⟩ = Real.pi - (Real.pi / 3 - 2 * δ) := by
    rw [modeAngle_fifteen]; dsimp only [δ]; ring
  have hy21_eq : y21 = Real.sin δ ^ 2 - Real.sqrt 3 / 2 * Real.sin (2 * δ) := by
    dsimp only [y21]
    rw [hang21, Real.cos_pi_sub, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three,
      Real.cos_two_mul, Real.cos_sq']; ring
  have hsin_2δ_lo : (0.0654 : ℝ) < Real.sin (2 * δ) := by
    have hgt := Real.sin_gt_sub_cube (by linarith : 0 < 2 * δ)
    have hcube : (2 * δ) ^ 3 / 6 < (2 * (0.032725 : ℝ)) ^ 3 / 6 := by gcongr
    linarith
  have hsin_δ_sq_hi : Real.sin δ ^ 2 < (0.032725 : ℝ) ^ 2 := by
    have hnonneg : 0 ≤ Real.sin δ :=
      Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hδ_pos) (by linarith)
    nlinarith
  exact ⟨hy20_lo, hy20_hi, by rw [hy21_eq]; nlinarith⟩

/-- **Source discrepancy resolution (`manuscript.tex:532-538` & Figure 1)**: oscillatory-mode
(`16 ≤ k ≤ 31`, 0-based `15 ≤ k.1 < 31`) smoother comparison for `n = 33` (`p = 15`). -/
theorem oscillatory_smoother_n33_comparison :
    weightedJacobiSmootherEig 15 [1, 1 / 2] ⟨20, by omega⟩ ≠ 0 ∧
    (∀ k : Fin 31, 15 ≤ k.1 →
      |weightedJacobiSmootherEig 15 [1, 1 / 2] k| ≤
        |weightedJacobiSmootherEig 15 [1, 1 / 2] ⟨20, by omega⟩|) ∧
    ((0.12459 : ℝ) < |weightedJacobiSmootherEig 15 [1, 1 / 2] ⟨20, by omega⟩| ∧
      |weightedJacobiSmootherEig 15 [1, 1 / 2] ⟨20, by omega⟩| < 0.12460) ∧
    ((∀ k : Fin 31, 15 ≤ k.1 →
      0 ≤ weightedJacobiSmootherEig 15 [2 / 3, 2 / 3] k ∧
        weightedJacobiSmootherEig 15 [2 / 3, 2 / 3] k ≤ 1 / 9) ∧
      weightedJacobiSmootherEig 15 [2 / 3, 2 / 3] ⟨15, by omega⟩ = 1 / 9 ∧
      weightedJacobiSmootherEig 15 [2 / 3, 2 / 3] ⟨30, by omega⟩ < 1 / 9) ∧
    weightedJacobiSmootherEig 15 [1, 1 / 2] ⟨30, by omega⟩ < 0 ∧
    (∀ k : Fin 31, 15 ≤ k.1 →
      |weightedJacobiSmootherEig 15 [2 / 3, 2 / 3] k| <
        |weightedJacobiSmootherEig 15 [1, 1 / 2] ⟨20, by omega⟩|) := by
  obtain ⟨hy20_lo, hy20_hi, hy21_hi⟩ := osc_n33_exact_k20_and_k21
  have hk20_eq : weightedJacobiSmootherEig 15 [1, 1 / 2] ⟨20, by omega⟩ =
      -(1 / 8 - 1 / 2 * (Real.cos (2 * modeAngle 15 ⟨20, by omega⟩) + 1 / 2) ^ 2) :=
    smootherEig_exact_weights_eq 15 ⟨20, by omega⟩
  have hk20_pos :
      0 < 1 / 8 - 1 / 2 * (Real.cos (2 * modeAngle 15 ⟨20, by omega⟩) + 1 / 2) ^ 2 := by nlinarith
  have hk20_abs : |weightedJacobiSmootherEig 15 [1, 1 / 2] ⟨20, by omega⟩| =
      1 / 8 - 1 / 2 * (Real.cos (2 * modeAngle 15 ⟨20, by omega⟩) + 1 / 2) ^ 2 := by
    rw [hk20_eq, abs_neg, abs_of_pos hk20_pos]
  have hk20_bounds :
      (0.12459 : ℝ) < |weightedJacobiSmootherEig 15 [1, 1 / 2] ⟨20, by omega⟩| ∧
        |weightedJacobiSmootherEig 15 [1, 1 / 2] ⟨20, by omega⟩| < 0.12460 := by
    rw [hk20_abs]; constructor <;> nlinarith
  have hk20_ne : weightedJacobiSmootherEig 15 [1, 1 / 2] ⟨20, by omega⟩ ≠ 0 := by
    intro h; rw [h, abs_zero] at hk20_bounds; linarith
  have hmax_k20 : ∀ k : Fin 31, 15 ≤ k.1 →
      |weightedJacobiSmootherEig 15 [1, 1 / 2] k| ≤
        |weightedJacobiSmootherEig 15 [1, 1 / 2] ⟨20, by omega⟩| := by
    intro k hk
    rw [smootherEig_exact_weights_eq, hk20_abs, abs_neg]
    have hphi_nonneg : 0 ≤ 2 * modeAngle 15 k := by rw [modeAngle_fifteen]; positivity
    have hphi_ge : Real.pi / 2 ≤ 2 * modeAngle 15 k := by
      rw [modeAngle_fifteen]
      have hk_real : (16 : ℝ) ≤ (k.1 : ℝ) + 1 := by exact_mod_cast (by omega : 16 ≤ k.1 + 1)
      nlinarith [Real.pi_pos]
    have hphi_le_pi : 2 * modeAngle 15 k ≤ Real.pi := by
      rw [modeAngle_fifteen]
      have hk_real : (k.1 : ℝ) + 1 ≤ 31 := by exact_mod_cast (by omega : k.1 + 1 ≤ 31)
      nlinarith [Real.pi_pos]
    have hcos_nonpos : Real.cos (2 * modeAngle 15 k) ≤ 0 := by
      rw [← Real.cos_pi_div_two]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hphi_le_pi hphi_ge
    have hcos_ge : -1 ≤ Real.cos (2 * modeAngle 15 k) := Real.neg_one_le_cos _
    have hnonneg :
        0 ≤ 1 / 8 - 1 / 2 * (Real.cos (2 * modeAngle 15 k) + 1 / 2) ^ 2 := by nlinarith
    rw [abs_of_nonneg hnonneg]
    have hk20_val : ((⟨20, by omega⟩ : Fin 31).1 : ℝ) = 20 := by norm_num
    have hk21_val : ((⟨21, by omega⟩ : Fin 31).1 : ℝ) = 21 := by norm_num
    have hsq_le : (Real.cos (2 * modeAngle 15 ⟨20, by omega⟩) + 1 / 2) ^ 2 ≤
        (Real.cos (2 * modeAngle 15 k) + 1 / 2) ^ 2 := by
      by_cases hk20 : k.1 ≤ 20
      · have hle : 2 * modeAngle 15 k ≤ 2 * modeAngle 15 ⟨20, by omega⟩ := by
          rw [modeAngle_fifteen, modeAngle_fifteen, hk20_val]
          have hk_real : (k.1 : ℝ) + 1 ≤ 21 := by exact_mod_cast (by omega : k.1 + 1 ≤ 21)
          nlinarith [Real.pi_pos]
        have hpi20 : 2 * modeAngle 15 ⟨20, by omega⟩ ≤ Real.pi := by
          rw [modeAngle_fifteen, hk20_val]; nlinarith [Real.pi_pos]
        have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hphi_nonneg hpi20 hle
        nlinarith
      · have hle : 2 * modeAngle 15 ⟨21, by omega⟩ ≤ 2 * modeAngle 15 k := by
          rw [modeAngle_fifteen, modeAngle_fifteen, hk21_val]
          have hk_real : (22 : ℝ) ≤ (k.1 : ℝ) + 1 := by exact_mod_cast (by omega : 22 ≤ k.1 + 1)
          nlinarith [Real.pi_pos]
        have hnonneg21 : 0 ≤ 2 * modeAngle 15 ⟨21, by omega⟩ := by
          rw [modeAngle_fifteen]; positivity
        have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hnonneg21 hphi_le_pi hle
        nlinarith
    linarith
  have hk15_val : weightedJacobiSmootherEig 15 [2 / 3, 2 / 3] ⟨15, by omega⟩ = 1 / 9 := by
    rw [smootherEig_two_thirds_eq, modeAngle_fifteen]
    have hval15 : ((⟨15, by omega⟩ : Fin 31).1 : ℝ) = 15 := by norm_num
    have hang : (((15 + 1 : ℝ) * Real.pi) / 64) = Real.pi / 4 := by ring
    rw [hval15, hang, Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    calc (1 - (4 / 3 : ℝ) * (Real.sqrt 2 / 2) ^ 2) ^ 2
        = (1 - (4 / 3 : ℝ) * (Real.sqrt 2 ^ 2 / 4)) ^ 2 := by ring
      _ = 1 / 9 := by rw [hsq]; norm_num
  have hk30_sin_gt : 1 / 2 < Real.sin (modeAngle 15 ⟨30, by omega⟩) ^ 2 := by
    rw [modeAngle_fifteen]
    have hval30 : ((⟨30, by omega⟩ : Fin 31).1 : ℝ) = 30 := by norm_num
    rw [hval30]
    have hsin_lt : Real.sqrt 2 / 2 < Real.sin (((30 + 1 : ℝ) * Real.pi) / 64) := by
      rw [← Real.sin_pi_div_four]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
    have hsq_lt : (Real.sqrt 2 / 2) ^ 2 < Real.sin (((30 + 1 : ℝ) * Real.pi) / 64) ^ 2 := by gcongr
    linarith
  have hk30_two_thirds : weightedJacobiSmootherEig 15 [2 / 3, 2 / 3] ⟨30, by omega⟩ < 1 / 9 := by
    rw [smootherEig_two_thirds_eq]
    have hhi := (sin_sq_modeAngle_fifteen_bounds ⟨30, by omega⟩ (by decide)).2
    have habs : |1 - (4 / 3 : ℝ) * Real.sin (modeAngle 15 ⟨30, by omega⟩) ^ 2| < 1 / 3 := by
      rw [abs_lt]; constructor <;> linarith
    nlinarith [abs_nonneg (1 - (4 / 3 : ℝ) * Real.sin (modeAngle 15 ⟨30, by omega⟩) ^ 2),
      sq_abs (1 - (4 / 3 : ℝ) * Real.sin (modeAngle 15 ⟨30, by omega⟩) ^ 2)]
  have hk30_exact_neg : weightedJacobiSmootherEig 15 [1, 1 / 2] ⟨30, by omega⟩ < 0 := by
    simp only [weightedJacobiSmootherEig_cons, weightedJacobiSmootherEig_nil, mul_one,
      weightedJacobiStepEig_def]
    have hhi := (sin_sq_modeAngle_fifteen_bounds ⟨30, by omega⟩ (by decide)).2
    nlinarith
  have hcomp_max : ∀ k : Fin 31, 15 ≤ k.1 →
      |weightedJacobiSmootherEig 15 [2 / 3, 2 / 3] k| <
        |weightedJacobiSmootherEig 15 [1, 1 / 2] ⟨20, by omega⟩| := by
    intro k hk; obtain ⟨h0, hle⟩ := osc_n33_two_thirds k hk
    rw [abs_of_nonneg h0]; linarith [hk20_bounds.1]
  exact ⟨hk20_ne, hmax_k20, hk20_bounds, ⟨osc_n33_two_thirds, hk15_val, hk30_two_thirds⟩,
    hk30_exact_neg, hcomp_max⟩

/-- Full-spectrum Figure 1 (`exactjacobi.png`, `n = 33`, `p = 15`) properties:
`λ_k(S_J(2/3, 2/3)) ∈ [0, 1)` for all `1 ≤ k ≤ 31`, while `λ_k(S_J(1, 1/2))` is strictly
positive for smooth modes `1 ≤ k ≤ 15` (`k.1 < 15`), zero at `k = 16` (`k.1 = 15`), and
strictly negative for strictly oscillatory modes `17 ≤ k ≤ 31` (`15 < k.1`). -/
theorem smoother_n33_sign_and_range :
    (∀ k : Fin 31,
      0 ≤ weightedJacobiSmootherEig 15 [2 / 3, 2 / 3] k ∧
        weightedJacobiSmootherEig 15 [2 / 3, 2 / 3] k < 1) ∧
    (∀ k : Fin 31, k.1 < 15 → 0 < weightedJacobiSmootherEig 15 [1, 1 / 2] k) ∧
    weightedJacobiSmootherEig 15 [1, 1 / 2] ⟨15, by omega⟩ = 0 ∧
    (∀ k : Fin 31, 15 < k.1 → weightedJacobiSmootherEig 15 [1, 1 / 2] k < 0) := by
  -- Full-spectrum bounds on `sin (modeAngle 15 k) ^ 2`
  have hsin_bounds : ∀ k : Fin 31,
      0 < Real.sin (modeAngle 15 k) ^ 2 ∧ Real.sin (modeAngle 15 k) ^ 2 < 1 := by
    intro k
    rw [modeAngle_fifteen]
    have hpos : 0 < ((k.1 + 1 : ℝ) * Real.pi) / 64 := by positivity
    have hlt : ((k.1 + 1 : ℝ) * Real.pi) / 64 < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      have hk_real : (k.1 : ℝ) + 1 < 32 := by exact_mod_cast (by omega : k.1 + 1 < 32)
      nlinarith [Real.pi_pos]
    have hs_pos : 0 < Real.sin (((k.1 + 1 : ℝ) * Real.pi) / 64) :=
      Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])
    have hs_lt : Real.sin (((k.1 + 1 : ℝ) * Real.pi) / 64) < 1 := by
      conv_rhs => rw [← Real.sin_pi_div_two]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos]) le_rfl hlt
    refine ⟨sq_pos_of_pos hs_pos, ?_⟩
    nlinarith
  refine ⟨fun k ↦ ?_, fun k hk ↦ ?_, ?_, fun k hk ↦ ?_⟩
  · rw [smootherEig_two_thirds_eq]
    obtain ⟨_, h1⟩ := hsin_bounds k
    refine ⟨sq_nonneg _, ?_⟩
    have hlo : -1 < 1 - (4 / 3 : ℝ) * Real.sin (modeAngle 15 k) ^ 2 := by linarith
    have hhi : 1 - (4 / 3 : ℝ) * Real.sin (modeAngle 15 k) ^ 2 < 1 := by linarith
    nlinarith
  · simp only [weightedJacobiSmootherEig_cons, weightedJacobiSmootherEig_nil, mul_one,
      weightedJacobiStepEig_def]
    obtain ⟨_, h1⟩ := hsin_bounds k
    have hhi_ang : modeAngle 15 k < Real.pi / 4 := by
      rw [modeAngle_fifteen, div_lt_div_iff₀ (by positivity) four_pos]
      have hk_real : (k.1 : ℝ) + 1 < 16 := by exact_mod_cast (by omega : k.1 + 1 < 16)
      nlinarith [Real.pi_pos]
    have hpos_ang : 0 ≤ modeAngle 15 k := by rw [modeAngle_fifteen]; positivity
    have hsin_lt : Real.sin (modeAngle 15 k) < Real.sqrt 2 / 2 := by
      rw [← Real.sin_pi_div_four]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hhi_ang
    have hsin_nn : 0 ≤ Real.sin (modeAngle 15 k) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hpos_ang (by linarith [Real.pi_pos])
    have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
    have hsq_lt : Real.sin (modeAngle 15 k) ^ 2 < 1 / 2 := by
      rw [← hsq2]; gcongr
    have hfac1 : 0 < 1 - 2 * Real.sin (modeAngle 15 k) ^ 2 := by linarith
    have hfac2 : 0 < 1 - 2 * (1 / 2 : ℝ) * Real.sin (modeAngle 15 k) ^ 2 := by linarith
    exact mul_pos hfac1 hfac2
  · simp only [weightedJacobiSmootherEig_cons, weightedJacobiSmootherEig_nil, mul_one,
      weightedJacobiStepEig_def, modeAngle_fifteen]
    have hval15 : ((⟨15, by omega⟩ : Fin 31).1 : ℝ) = 15 := by norm_num
    have hang : (((15 + 1 : ℝ) * Real.pi) / 64) = Real.pi / 4 := by ring
    rw [hval15, hang, Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    calc (1 - 2 * (Real.sqrt 2 / 2) ^ 2) * (1 - 2 * (1 / 2 : ℝ) * (Real.sqrt 2 / 2) ^ 2)
        = (1 - Real.sqrt 2 ^ 2 / 2) * (1 - Real.sqrt 2 ^ 2 / 4) := by ring
      _ = 0 := by rw [hsq]; norm_num
  · simp only [weightedJacobiSmootherEig_cons, weightedJacobiSmootherEig_nil, mul_one,
      weightedJacobiStepEig_def]
    obtain ⟨_, h1⟩ := hsin_bounds k
    have hlo_ang : Real.pi / 4 < modeAngle 15 k := by
      rw [modeAngle_fifteen, div_lt_div_iff₀ four_pos (by positivity)]
      have hk_real : (16 : ℝ) < (k.1 : ℝ) + 1 := by exact_mod_cast (by omega : 16 < k.1 + 1)
      nlinarith [Real.pi_pos]
    have hhi_ang : modeAngle 15 k ≤ Real.pi / 2 := by
      rw [modeAngle_fifteen, div_le_div_iff₀ (by positivity) two_pos]
      have hk_real : (k.1 : ℝ) + 1 ≤ 32 := by exact_mod_cast (by omega : k.1 + 1 ≤ 32)
      nlinarith [Real.pi_pos]
    have hsin_gt : Real.sqrt 2 / 2 < Real.sin (modeAngle 15 k) := by
      rw [← Real.sin_pi_div_four]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos]) hhi_ang hlo_ang
    have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
    have hsq_gt : 1 / 2 < Real.sin (modeAngle 15 k) ^ 2 := by
      rw [← hsq2]; gcongr
    have hfac1 : 1 - 2 * Real.sin (modeAngle 15 k) ^ 2 < 0 := by linarith
    have hfac2 : 0 < 1 - 2 * (1 / 2 : ℝ) * Real.sin (modeAngle 15 k) ^ 2 := by linarith
    exact mul_neg_of_neg_of_pos hfac1 hfac2

end Papers.arxiv_2101_12005
