module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Garibaldi, Irene Inoquio-Renteria,
   "A Ruelle–Perron–Frobenius theorem for expanding circle maps with an indifferent fixed
   point", arXiv:2111.12882, https://arxiv.org/abs/2111.12882, DOI:
   https://doi.org/10.1007/s11005-022-01573-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12882.LiftAndDual
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import all Papers.arxiv_2111_12882.Defs
import PaperLib.Dynamics.Circle.MapLift
import PaperLib.Dynamics.Circle.OrderCocycle
import Mathlib.Topology.Order.IntermediateValue

/-!
# Local Expansion, Topological Exactness, and Sufficient $T$-Compatibility (`arXiv:2111.12882`)

Formalizes Section 2 (`main.tex:265-363`), topological exactness (`main.tex:109-110`),
dynamic-ball injectivity, and the Birkhoff variation bound (`main.tex:560-565`, eq. (6)):
- `exists_expanding_radius_props`, `lemma_expanding_dist`, and `lemma_expanding_dist_inFamilyF`:
  quantitative local expansion (Lemma 1, `desigualdade distancia`), preimage separation, and
  unique local inverse branches.
- `topologicallyExact_circleMapOfCoeff`, `topologicallyExact_inFamilyF`, and
  `injOn_iterate_dynamicBall`: topological exactness and injectivity of iterates on dynamic balls.
- `proposition_sufficient_compatibility_with_radius` and `proposition_sufficient_compatibility`:
  sufficient condition for $T$-compatibility (Proposition 2, `compatibilidadesuficiente`).
- `isTCompatibleWith_variation_bound`: Birkhoff sum distortion bound along paired pre-orbits.
-/

public section

namespace Papers.arxiv_2111_12882

open scoped Topology ENNReal NNReal BigOperators
open Filter Function Set

/-! ### Expansion API for `IsTCompatibleWith` -/

lemma isTCompatibleWith_iff {T : UnitAddCircle → UnitAddCircle} {ω Ω : ℝ → ℝ} {ϱ₁ C₁ : ℝ} :
    IsTCompatibleWith T ω Ω ϱ₁ C₁ ↔
      0 < ϱ₁ ∧ 0 < C₁ ∧
        (∀ (x : ℕ → UnitAddCircle) (y₀ : UnitAddCircle),
          (∀ k : ℕ, T (x (k + 1)) = x k) →
          dist (x 0) y₀ < ϱ₁ →
          ∃! y : ℕ → UnitAddCircle,
            y 0 = y₀ ∧
            (∀ k : ℕ, T (y (k + 1)) = y k) ∧
            (∀ k ≥ 1, dist (x k) (y k) ≤ dist (x 0) y₀ ∧ dist (x k) (y k) < ϱ₁) ∧
            (∀ k ≥ 1, Ω (dist (x k) (y k)) + C₁ * ∑ j ∈ Finset.Icc 1 k, ω (dist (x j) (y j)) ≤
              Ω (dist (x 0) y₀))) ∧
        (∀ (x₁ x₂ : ℕ → UnitAddCircle) (y₀ : UnitAddCircle) (y₁ y₂ : ℕ → UnitAddCircle),
          (∀ k : ℕ, T (x₁ (k + 1)) = x₁ k) → (∀ k : ℕ, T (x₂ (k + 1)) = x₂ k) →
          x₁ 0 = x₂ 0 → dist (x₁ 0) y₀ < ϱ₁ →
          y₁ 0 = y₀ → y₂ 0 = y₀ →
          (∀ k : ℕ, T (y₁ (k + 1)) = y₁ k) → (∀ k : ℕ, T (y₂ (k + 1)) = y₂ k) →
          (∀ k ≥ 1, dist (x₁ k) (y₁ k) ≤ dist (x₁ 0) y₀ ∧ dist (x₁ k) (y₁ k) < ϱ₁ ∧
            Ω (dist (x₁ k) (y₁ k)) + C₁ * ∑ j ∈ Finset.Icc 1 k, ω (dist (x₁ j) (y₁ j)) ≤
              Ω (dist (x₁ 0) y₀)) →
          (∀ k ≥ 1, dist (x₂ k) (y₂ k) ≤ dist (x₂ 0) y₀ ∧ dist (x₂ k) (y₂ k) < ϱ₁ ∧
            Ω (dist (x₂ k) (y₂ k)) + C₁ * ∑ j ∈ Finset.Icc 1 k, ω (dist (x₂ j) (y₂ j)) ≤
              Ω (dist (x₂ 0) y₀)) →
          y₁ = y₂ → x₁ = x₂) :=
  Iff.rfl

/-! ### Lemma 1 (`desigualdade distancia`) and Local Expansion Bundle -/

private lemma liftOfCoeff_eq_on_unit {V : ℝ → ℝ} {k : ℤ} {x : ℝ}
    (hx : (k : ℝ) ≤ x) (hx1 : x ≤ (k : ℝ) + 1) :
    liftOfCoeff V x = (k : ℝ) * (1 + V 1) + (x - k) * (1 + V (x - k)) := by
  rcases eq_or_lt_of_le hx1 with hx_eq1 | hx_lt1
  · have hsub1 : x - (k : ℝ) = 1 := by linarith
    calc
      liftOfCoeff V x = liftOfCoeff V (0 + ((k + 1 : ℤ) : ℝ)) := by congr 1; push_cast; linarith
      _ = ((k + 1 : ℤ) : ℝ) * (1 + V 1) := by rw [liftOfCoeff_add_int, liftOfCoeff_zero, zero_add]
      _ = (k : ℝ) * (1 + V 1) + (x - k) * (1 + V (x - k)) := by rw [hsub1]; push_cast; ring
  · have hmem : x - (k : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr hx, sub_lt_iff_lt_add'.mpr hx_lt1⟩
    calc
      liftOfCoeff V x = liftOfCoeff V ((x - k) + k) := by congr 1; ring
      _ = liftOfCoeff V (x - k) + (k : ℝ) * (1 + V 1) := liftOfCoeff_add_int V (x - k) k
      _ = (k : ℝ) * (1 + V 1) + (x - k) * (1 + V (x - k)) := by
        rw [liftOfCoeff_eq_of_mem_Ico V hmem]; ring

private lemma unitLift_sub_ge {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * (1 + V (b - a)) ≤ b * (1 + V b) - a * (1 + V a) := by
  have h1 : V a ≤ V b := hV.monotoneOn ha (ha.trans hab) hab
  have h2 : V (b - a) ≤ V b :=
    hV.monotoneOn (sub_nonneg.mpr hab) (ha.trans hab) (sub_le_self b ha)
  calc
    (b - a) * (1 + V (b - a)) ≤ (b - a) * (1 + V b) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (sub_nonneg.mpr hab)
    _ ≤ (b - a) * (1 + V b) + a * (V b - V a) :=
      le_add_of_nonneg_right (mul_nonneg ha (sub_nonneg.mpr h1))
    _ = b * (1 + V b) - a * (1 + V a) := by ring

private lemma liftOfCoeff_sub_le_half_exists {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) :
    ∃ ϱ_V ∈ Set.Ioo (0 : ℝ) (1 / 4),
      ∀ a b : ℝ, |a - b| < ϱ_V → |liftOfCoeff V a - liftOfCoeff V b| < 1 / 2 := by
  have huc : UniformContinuousOn (liftOfCoeff V) (Set.Icc (0 : ℝ) 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (continuous_liftOfCoeff hV).continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (1 / 2) (by norm_num)
  let ϱ_V : ℝ := min (δ / 2) (1 / 5)
  have hϱ_lt : ϱ_V < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨ϱ_V, ⟨lt_min (half_pos hδ_pos) (by norm_num), hϱ_lt⟩, fun a b hab ↦ ?_⟩
  let k : ℤ := ⌊min a b⌋
  have hk_le : (k : ℝ) ≤ min a b := Int.floor_le _
  have hk_gt : min a b < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hab_lt1 : |a - b| < 1 := hab.trans (hϱ_lt.trans (by norm_num))
  have ha_mem : a - k ∈ Set.Icc (0 : ℝ) 2 := by
    refine ⟨by linarith [min_le_left a b], ?_⟩
    rcases le_total a b with h | h
    · linarith [min_eq_left h, abs_nonneg (a - b)]
    · linarith [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
  have hb_mem : b - k ∈ Set.Icc (0 : ℝ) 2 := by
    refine ⟨by linarith [min_le_right a b], ?_⟩
    rcases le_total a b with h | h
    · linarith [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    · linarith [min_eq_right h, abs_nonneg (a - b)]
  have hdist : dist (a - k) (b - k) < δ := by
    rw [Real.dist_eq, show a - k - (b - k) = a - b by ring]
    exact hab.trans ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
  have hGdiff : liftOfCoeff V a - liftOfCoeff V b =
      liftOfCoeff V (a - k) - liftOfCoeff V (b - k) := by
    rw [show a = (a - k) + k by ring, show b = (b - k) + k by ring,
      liftOfCoeff_add_int, liftOfCoeff_add_int]
    ring
  rw [hGdiff]
  simpa [Real.dist_eq] using hδ (a - k) ha_mem (b - k) hb_mem hdist

private lemma exists_regVar_half_bound {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ γ ∈ Set.Ico (0 : ℝ) δ₁,
      V γ / (2 : ℝ) ^ (σ + 1) ≤ V (γ / 2) := by
  have htend := hV.isRegularlyVaryingAtZero.tendsto_div (by norm_num : (0 : ℝ) < 1 / 2)
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ σ := Real.rpow_pos_of_pos (by norm_num) σ
  have hpow_lt : (1 / 2 : ℝ) ^ (σ + 1) < (1 / 2 : ℝ) ^ σ := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_one]; linarith
  have hev : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) ^ (σ + 1) < V ((1 / 2) * γ) / V γ :=
    htend.eventually (Ioi_mem_nhds hpow_lt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hev
  refine ⟨δ₁, hδ₁_pos, fun γ hγ ↦ ?_⟩
  rcases eq_or_lt_of_le hγ.1 with rfl | hγ_pos
  · simp [hV.map_zero]
  · have hlt := hδ₁ (by rw [Real.dist_eq, sub_zero, abs_of_pos hγ_pos]; exact hγ.2) hγ_pos
    have hmul := (lt_div_iff₀ (hV.pos_of_pos hγ_pos)).mp hlt
    have hinv : (1 / 2 : ℝ) ^ (σ + 1) = ((2 : ℝ) ^ (σ + 1))⁻¹ := by
      rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show γ / 2 = (1 / 2) * γ by ring, div_eq_mul_inv, mul_comm, ← hinv]
    exact hmul.le

private lemma liftOfCoeff_sub_expanding {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) {δ₁ : ℝ}
    (hreg : ∀ γ ∈ Set.Ico (0 : ℝ) δ₁, V γ / (2 : ℝ) ^ (σ + 1) ≤ V (γ / 2))
    {a b : ℝ} (hab : a ≤ b) (hba_lt : b - a < min δ₁ 1) :
    (b - a) * (1 + V (b - a) / (2 : ℝ) ^ (σ + 2)) ≤ liftOfCoeff V b - liftOfCoeff V a := by
  let k : ℤ := ⌊a⌋
  let u : ℝ := a - k
  let v : ℝ := b - k
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le a)
  have hu1 : u < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one a)
  have huv : u ≤ v := sub_le_sub_right hab _
  have hd_eq : v - u = b - a := by dsimp [u, v]; ring
  have hd_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hd2_nn : 0 ≤ (b - a) / 2 := by linarith
  have hGdiff : liftOfCoeff V b - liftOfCoeff V a = liftOfCoeff V v - liftOfCoeff V u := by
    rw [show a = u + k by dsimp [u]; ring, show b = v + k by dsimp [v]; ring,
      liftOfCoeff_add_int, liftOfCoeff_add_int]; ring
  rw [hGdiff]
  have h2pow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (σ + 2) :=
    Real.one_le_rpow (by norm_num) (by linarith [hV.nonneg_index])
  have hGu : liftOfCoeff V u = u * (1 + V u) :=
    liftOfCoeff_eq_of_mem_Ico V ⟨hu0, hu1⟩
  by_cases hv1 : v ≤ 1
  · have hGv : liftOfCoeff V v = v * (1 + V v) := by
      simpa using liftOfCoeff_eq_on_unit (V := V) (k := 0) (x := v)
        (by push_cast; linarith) (by push_cast; linarith)
    rw [hGu, hGv]
    have hbase := unitLift_sub_ge hV hu0 huv
    rw [hd_eq] at hbase
    have hdiv_le : V (b - a) / (2 : ℝ) ^ (σ + 2) ≤ V (b - a) :=
      div_le_self (hV.nonneg hd_nn) h2pow_ge
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiv_le) hd_nn).trans hbase
  · push Not at hv1
    have hba1 : b - a < 1 := hba_lt.trans_le (min_le_right _ _)
    have hGv : liftOfCoeff V v = (1 + V 1) + (v - 1) * (1 + V (v - 1)) := by
      have h := liftOfCoeff_eq_on_unit (V := V) (k := 1) (x := v)
        (by push_cast; linarith) (by push_cast; linarith)
      push_cast at h; linarith
    have h1u : (1 - u) * (1 + V (1 - u)) ≤ liftOfCoeff V 1 - liftOfCoeff V u := by
      rw [hGu, liftOfCoeff_one]
      have := unitLift_sub_ge hV hu0 hu1.le
      linarith
    have hv1_diff : (v - 1) * (1 + V (v - 1)) ≤ liftOfCoeff V v - liftOfCoeff V 1 := by
      rw [hGv, liftOfCoeff_one]; linarith
    let α : ℝ := 1 - u
    let β : ℝ := v - 1
    have hα_nn : 0 ≤ α := sub_nonneg.mpr hu1.le
    have hβ_nn : 0 ≤ β := sub_nonneg.mpr hv1.le
    have hαβ : α + β = b - a := by dsimp [α, β]; linarith
    let m : ℝ := max α β
    have hm_ge : (b - a) / 2 ≤ m := by
      dsimp [m]
      rcases le_total α β with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have hm_le_sum : m * V m ≤ α * V α + β * V β := by
      dsimp [m]
      rcases le_total α β with h | h
      · rw [max_eq_right h]; linarith [mul_nonneg hα_nn (hV.nonneg hα_nn)]
      · rw [max_eq_left h]; linarith [mul_nonneg hβ_nn (hV.nonneg hβ_nn)]
    have hpow_step : (2 : ℝ) ^ (σ + 2) = (2 : ℝ) ^ (σ + 1) * 2 := by
      rw [show σ + 2 = (σ + 1) + 1 by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_one]
    have hmain : (b - a) * (V (b - a) / (2 : ℝ) ^ (σ + 2)) ≤ α * V α + β * V β :=
      calc
        (b - a) * (V (b - a) / (2 : ℝ) ^ (σ + 2))
          = (b - a) / 2 * (V (b - a) / (2 : ℝ) ^ (σ + 1)) := by rw [hpow_step]; ring
        _ ≤ (b - a) / 2 * V ((b - a) / 2) :=
              mul_le_mul_of_nonneg_left (hreg (b - a) ⟨hd_nn, hba_lt.trans_le (min_le_left _ _)⟩)
                hd2_nn
        _ ≤ m * V m := mul_le_mul hm_ge (hV.monotoneOn hd2_nn (hd2_nn.trans hm_ge) hm_ge)
              (hV.nonneg hd2_nn) (hd2_nn.trans hm_ge)
        _ ≤ α * V α + β * V β := hm_le_sum
    have hsum_ge : α * (1 + V α) + β * (1 + V β) ≤ liftOfCoeff V v - liftOfCoeff V u := by
      dsimp [α, β]; linarith
    nlinarith

/-- Quantitative local expansion, preimage separation, and unique local inverse branches for
$T(x) = x(1 + V(x)) \bmod 1$ (`main.tex`, Lemma 1 `desigualdade distancia`, lines 276–314,
and Section 2). -/
theorem exists_expanding_radius_props {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) :
    ∃ ϱ₀ : ℝ, 0 < ϱ₀ ∧ ϱ₀ ≤ 1 / 4 ∧
      (∀ x y : UnitAddCircle, dist x y < ϱ₀ →
        dist (circleMapOfCoeff V x) (circleMapOfCoeff V y) ≥
          dist x y * (1 + V (dist x y) / (2 : ℝ) ^ (σ + 2))) ∧
      (∀ z₁ z₂ : UnitAddCircle, circleMapOfCoeff V z₁ = circleMapOfCoeff V z₂ →
        z₁ ≠ z₂ → ϱ₀ ≤ dist z₁ z₂) ∧
      (∀ x₀ x₁ y₀ : UnitAddCircle, circleMapOfCoeff V x₁ = x₀ → dist x₀ y₀ < ϱ₀ →
        ∃! y₁ : UnitAddCircle, circleMapOfCoeff V y₁ = y₀ ∧ dist x₁ y₁ < ϱ₀) ∧
      (∀ x₀ x₁ y₀ y₁ : UnitAddCircle, circleMapOfCoeff V x₁ = x₀ →
        circleMapOfCoeff V y₁ = y₀ → dist x₀ y₀ < ϱ₀ → dist x₁ y₁ < ϱ₀ →
        dist x₁ y₁ ≤ dist x₀ y₀ ∧
          dist x₁ y₁ * (1 + V (dist x₁ y₁) / (2 : ℝ) ^ (σ + 2)) ≤ dist x₀ y₀) := by
  obtain ⟨ϱ_V, hϱ_V_mem, hϱ_V⟩ := liftOfCoeff_sub_le_half_exists hV
  obtain ⟨δ₁, hδ₁_pos, hreg⟩ := exists_regVar_half_bound hV
  let ϱ₀ : ℝ := min (ϱ_V / 2) (min (δ₁ / 2) (1 / 4))
  have hϱ₀_pos : 0 < ϱ₀ := lt_min (half_pos hϱ_V_mem.1) (lt_min (half_pos hδ₁_pos) (by norm_num))
  have hϱ₀_le_quarter : ϱ₀ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have h2ϱ₀_le_ϱV : 2 * ϱ₀ ≤ ϱ_V := by linarith [min_le_left (ϱ_V / 2) (min (δ₁ / 2) (1 / 4))]
  have hϱ₀_lt_δ₁ : ϱ₀ < δ₁ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁_pos)
  have hexpand : ∀ x y : UnitAddCircle, dist x y < ϱ₀ →
      dist (circleMapOfCoeff V x) (circleMapOfCoeff V y) ≥
        dist x y * (1 + V (dist x y) / (2 : ℝ) ^ (σ + 2)) := by
    intro x y hxy
    let u : ℝ := circleRep x
    let v : ℝ := Dynamics.circleNearestLift u y
    have hux : (u : UnitAddCircle) = x := coe_circleRep x
    have hvy : (v : UnitAddCircle) = y := Dynamics.coe_circleNearestLift u y
    have huv_abs : |v - u| = dist x y := by
      have hd := Dynamics.dist_circleNearestLift_self u y
      rw [hux, Real.dist_eq, dist_comm] at hd; exact hd
    let a : ℝ := min u v
    let b : ℝ := max u v
    have hba_eq : b - a = dist x y := by
      dsimp [a, b]; rw [← huv_abs]
      rcases le_total u v with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    have hG_lt_half : |liftOfCoeff V u - liftOfCoeff V v| < 1 / 2 :=
      hϱ_V u v (by rw [abs_sub_comm, huv_abs]; linarith)
    have hdist_T : dist (circleMapOfCoeff V x) (circleMapOfCoeff V y) =
        liftOfCoeff V b - liftOfCoeff V a := by
      rw [← hux, ← hvy, ← coe_liftOfCoeff hV u, ← coe_liftOfCoeff hV v,
        UnitAddCircle.dist_coe_eq_abs_of_le_half hG_lt_half.le]
      dsimp [a, b]
      rcases le_total u v with h | h
      · rw [max_eq_right h, min_eq_left h,
          abs_of_nonpos (sub_nonpos.mpr ((strictMono_liftOfCoeff hV).monotone h))]; ring
      · rw [max_eq_left h, min_eq_right h,
          abs_of_nonneg (sub_nonneg.mpr ((strictMono_liftOfCoeff hV).monotone h))]
    rw [hdist_T, ← hba_eq]
    exact liftOfCoeff_sub_expanding hV hreg min_le_max
      (by rw [hba_eq]; exact lt_min (hxy.trans hϱ₀_lt_δ₁) (by linarith))
  have hsep_two : ∀ z₁ z₂ : UnitAddCircle, circleMapOfCoeff V z₁ = circleMapOfCoeff V z₂ →
      z₁ ≠ z₂ → 2 * ϱ₀ ≤ dist z₁ z₂ := by
    intro z₁ z₂ hTz hne
    by_contra hlt
    push Not at hlt
    let u : ℝ := circleRep z₁
    let v : ℝ := Dynamics.circleNearestLift u z₂
    have hu : (u : UnitAddCircle) = z₁ := coe_circleRep z₁
    have hv : (v : UnitAddCircle) = z₂ := Dynamics.coe_circleNearestLift u z₂
    have huv : |v - u| = dist z₁ z₂ := by
      have hd := Dynamics.dist_circleNearestLift_self u z₂
      rw [hu, Real.dist_eq, dist_comm] at hd; exact hd
    have hG_lt : |liftOfCoeff V u - liftOfCoeff V v| < 1 / 2 :=
      hϱ_V u v (by rw [abs_sub_comm, huv]; exact hlt.trans_le h2ϱ₀_le_ϱV)
    have hdist0 : |liftOfCoeff V u - liftOfCoeff V v| = 0 := by
      rw [← UnitAddCircle.dist_coe_eq_abs_of_le_half hG_lt.le,
        coe_liftOfCoeff hV, coe_liftOfCoeff hV, hu, hv, hTz, dist_self]
    have huveq : u = v :=
      (strictMono_liftOfCoeff hV).injective (sub_eq_zero.mp (abs_eq_zero.mp hdist0))
    exact hne (by rw [← hu, ← hv, huveq])
  have hsep : ∀ z₁ z₂ : UnitAddCircle, circleMapOfCoeff V z₁ = circleMapOfCoeff V z₂ →
      z₁ ≠ z₂ → ϱ₀ ≤ dist z₁ z₂ :=
    fun z₁ z₂ hTz hne ↦ (by linarith : ϱ₀ ≤ 2 * ϱ₀).trans (hsep_two z₁ z₂ hTz hne)
  have huniq_pre : ∀ x₀ x₁ y₀ : UnitAddCircle, circleMapOfCoeff V x₁ = x₀ → dist x₀ y₀ < ϱ₀ →
      ∃! y₁ : UnitAddCircle, circleMapOfCoeff V y₁ = y₀ ∧ dist x₁ y₁ < ϱ₀ := by
    intro x₀ x₁ y₀ hx₁ hxy₀
    let u₁ : ℝ := circleRep x₁
    have hu₁ : (u₁ : UnitAddCircle) = x₁ := coe_circleRep x₁
    have hGu₁ : ((liftOfCoeff V u₁ : ℝ) : UnitAddCircle) = x₀ := by
      rw [coe_liftOfCoeff hV, hu₁, hx₁]
    let w₀ : ℝ := Dynamics.circleNearestLift (liftOfCoeff V u₁) y₀
    have hw₀ : (w₀ : UnitAddCircle) = y₀ := Dynamics.coe_circleNearestLift _ y₀
    have hw₀_dist : |w₀ - liftOfCoeff V u₁| = dist x₀ y₀ := by
      have hd := Dynamics.dist_circleNearestLift_self (liftOfCoeff V u₁) y₀
      rw [hGu₁, Real.dist_eq, dist_comm] at hd; exact hd
    let v₁ : ℝ := invLiftOfCoeff V w₀
    let y₁ : UnitAddCircle := (v₁ : UnitAddCircle)
    have hTy₁ : circleMapOfCoeff V y₁ = y₀ := by
      dsimp [y₁, v₁]; rw [← coe_liftOfCoeff hV, liftOfCoeff_invLiftOfCoeff hV, hw₀]
    have hv₁_dist : |u₁ - v₁| ≤ dist x₀ y₀ := by
      rw [← invLiftOfCoeff_liftOfCoeff hV u₁]
      exact (abs_invLiftOfCoeff_sub_le hV _ _).trans (by rw [abs_sub_comm, hw₀_dist])
    have hdist_x₁y₁ : dist x₁ y₁ < ϱ₀ := by
      rw [← hu₁]; dsimp [y₁]
      rw [UnitAddCircle.dist_coe_eq_abs_of_le_half (by linarith)]
      exact hv₁_dist.trans_lt hxy₀
    refine ⟨y₁, ⟨hTy₁, hdist_x₁y₁⟩, fun y₁' ⟨hTy₁', hdist'⟩ ↦ ?_⟩
    by_contra hne
    have hge := hsep_two y₁' y₁ (hTy₁'.trans hTy₁.symm) hne
    have htri := dist_triangle y₁' x₁ y₁
    rw [dist_comm y₁' x₁] at htri
    linarith
  have hcontract : ∀ x₀ x₁ y₀ y₁ : UnitAddCircle, circleMapOfCoeff V x₁ = x₀ →
      circleMapOfCoeff V y₁ = y₀ → dist x₀ y₀ < ϱ₀ → dist x₁ y₁ < ϱ₀ →
      dist x₁ y₁ ≤ dist x₀ y₀ ∧
        dist x₁ y₁ * (1 + V (dist x₁ y₁) / (2 : ℝ) ^ (σ + 2)) ≤ dist x₀ y₀ := by
    intro x₀ x₁ y₀ y₁ hx₁ hy₁ _ hxy₁
    have hge := hexpand x₁ y₁ hxy₁
    rw [hx₁, hy₁] at hge
    have hVnn : 0 ≤ V (dist x₁ y₁) / (2 : ℝ) ^ (σ + 2) :=
      div_nonneg (hV.nonneg dist_nonneg) (Real.rpow_pos_of_pos (by norm_num) _).le
    exact ⟨by nlinarith [dist_nonneg (x := x₁) (y := y₁)], hge⟩
  exact ⟨ϱ₀, hϱ₀_pos, hϱ₀_le_quarter, hexpand, hsep, huniq_pre, hcontract⟩

/-- Lemma 1 (`desigualdade distancia`, `main.tex:276-281`): quantitative local expansion on
`UnitAddCircle` for $T(x) = x(1 + V(x)) \bmod 1$. -/
theorem lemma_expanding_dist {T : UnitAddCircle → UnitAddCircle} {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) (hT : T = circleMapOfCoeff V) :
    ∃ ϱ₀ : ℝ, 0 < ϱ₀ ∧ ∀ x y : UnitAddCircle, dist x y < ϱ₀ →
      dist (T x) (T y) ≥ dist x y * (1 + V (dist x y) / (2 : ℝ) ^ (σ + 2)) := by
  subst hT
  obtain ⟨ϱ₀, hϱ₀_pos, _, hexpand, _, _, _⟩ := exists_expanding_radius_props hV
  exact ⟨ϱ₀, hϱ₀_pos, hexpand⟩

/-- Corollary of Lemma 1 (`desigualdade distancia`) for an arbitrary $T \in \mathscr{F}$. -/
theorem lemma_expanding_dist_inFamilyF {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T) :
    ∃ V σ, IsIndifferentExpandingCoeff V σ ∧ T = circleMapOfCoeff V ∧
      ∃ ϱ₀ : ℝ, 0 < ϱ₀ ∧ ∀ x y : UnitAddCircle, dist x y < ϱ₀ →
        dist (T x) (T y) ≥ dist x y * (1 + V (dist x y) / (2 : ℝ) ^ (σ + 2)) := by
  obtain ⟨V, σ, hV, hTeq⟩ := inFamilyF_iff.mp hT
  exact ⟨V, σ, hV, hTeq, lemma_expanding_dist hV hTeq⟩

/-! ### Topological Exactness (`main.tex:109-110`) and Dynamic-Ball Injectivity -/

private lemma image_circleMapOfCoeff_circleIoo {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) (a b : ℝ) :
    circleMapOfCoeff V '' Dynamics.circleIoo a b =
      Dynamics.circleIoo (liftOfCoeff V a) (liftOfCoeff V b) := by
  have hG_img : liftOfCoeff V '' Set.Ioo a b = Set.Ioo (liftOfCoeff V a) (liftOfCoeff V b) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨x, ⟨hax, hxb⟩, rfl⟩
      exact ⟨strictMono_liftOfCoeff hV hax, strictMono_liftOfCoeff hV hxb⟩
    · rintro ⟨hay, hyb⟩
      refine ⟨invLiftOfCoeff V y, ⟨?_, ?_⟩, liftOfCoeff_invLiftOfCoeff hV y⟩
      · simpa [invLiftOfCoeff_liftOfCoeff hV] using strictMono_invLiftOfCoeff hV hay
      · simpa [invLiftOfCoeff_liftOfCoeff hV] using strictMono_invLiftOfCoeff hV hyb
  rw [Dynamics.circleIoo_def, Dynamics.circleIoo_def, ← Set.image_comp, ← hG_img,
    ← Set.image_comp]
  have hcomp : circleMapOfCoeff V ∘ ((↑) : ℝ → UnitAddCircle) =
      ((↑) : ℝ → UnitAddCircle) ∘ liftOfCoeff V := funext fun x ↦ (coe_liftOfCoeff hV x).symm
  rw [hcomp]

private lemma iterate_image_circleMapOfCoeff_circleIoo {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) (a b : ℝ) (n : ℕ) :
    (circleMapOfCoeff V)^[n] '' Dynamics.circleIoo a b =
      Dynamics.circleIoo ((liftOfCoeff V)^[n] a) ((liftOfCoeff V)^[n] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ',
      Set.image_comp, ih]
    exact image_circleMapOfCoeff_circleIoo hV _ _

private lemma liftOfCoeff_sub_ge_unit_pos {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) {k : ℤ} {p q ε : ℝ}
    (hp : (k : ℝ) ≤ p) (hpq : p ≤ q) (hq : q ≤ (k : ℝ) + 1)
    (hε_nn : 0 ≤ ε) (hε : ε ≤ p - k) :
    (q - p) + (q - p) * V ε ≤ liftOfCoeff V q - liftOfCoeff V p := by
  rw [liftOfCoeff_eq_on_unit hp (hpq.trans hq), liftOfCoeff_eq_on_unit (hp.trans hpq) hq]
  let u : ℝ := p - k
  let v : ℝ := q - k
  have hu : 0 ≤ u := sub_nonneg.mpr hp
  have huv : u ≤ v := sub_le_sub_right hpq _
  have hVu_le : V u ≤ V v := hV.monotoneOn hu (hu.trans huv) huv
  have hVε_le : V ε ≤ V v := hV.monotoneOn hε_nn (hu.trans huv) (hε.trans huv)
  have hvu : v - u = q - p := by dsimp [u, v]; ring
  calc
    (q - p) + (q - p) * V ε = (v - u) * (1 + V ε) := by rw [← hvu]; ring
    _ ≤ (v - u) * (1 + V v) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hVε_le) (sub_nonneg.mpr huv)
    _ ≤ (v - u) * (1 + V v) + u * (V v - V u) :=
      le_add_of_nonneg_right (mul_nonneg hu (sub_nonneg.mpr hVu_le))
    _ = ((k : ℝ) * (1 + V 1) + v * (1 + V v)) - ((k : ℝ) * (1 + V 1) + u * (1 + V u)) := by ring

private lemma liftOfCoeff_sub_ge_add_const {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) {L₀ : ℝ} (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ 1 / 2)
    {u v : ℝ} (huv : L₀ ≤ v - u) :
    (v - u) + (L₀ / 4) * V (L₀ / 4) ≤ liftOfCoeff V v - liftOfCoeff V u := by
  let w : ℝ := u + L₀
  have hvw := liftOfCoeff_sub_ge hV (by dsimp [w]; linarith : w ≤ v)
  suffices hstep : L₀ + (L₀ / 4) * V (L₀ / 4) ≤ liftOfCoeff V w - liftOfCoeff V u by
    have : v - u = (v - w) + L₀ := by dsimp [w]; ring
    linarith
  let k : ℤ := ⌊u⌋
  have hu_ge : (k : ℝ) ≤ u := Int.floor_le u
  have hu_lt : u < (k : ℝ) + 1 := Int.lt_floor_add_one u
  have hL4_nn : 0 ≤ L₀ / 4 := by linarith
  by_cases hw1 : w ≤ (k : ℝ) + 1
  · have h1 := liftOfCoeff_sub_ge hV (by linarith : u ≤ u + L₀ / 2)
    have h2 := liftOfCoeff_sub_ge_unit_pos hV (k := k) (p := u + L₀ / 2) (q := w) (ε := L₀ / 4)
      (by linarith) (by dsimp [w]; linarith) hw1 hL4_nn (by linarith)
    have hVnn : 0 ≤ V (L₀ / 4) := hV.nonneg hL4_nn
    dsimp [w] at h2; nlinarith
  · push Not at hw1
    by_cases hright : L₀ / 2 ≤ w - ((k : ℝ) + 1)
    · have h1 := liftOfCoeff_sub_ge hV (by linarith : u ≤ (k : ℝ) + 1 + L₀ / 4)
      have h2 := liftOfCoeff_sub_ge_unit_pos hV (k := k + 1)
        (p := (k : ℝ) + 1 + L₀ / 4) (q := (k : ℝ) + 1 + L₀ / 2) (ε := L₀ / 4)
        (by push_cast; linarith) (by linarith) (by push_cast; linarith)
        hL4_nn (by push_cast; linarith)
      have h3 := liftOfCoeff_sub_ge hV (by linarith : (k : ℝ) + 1 + L₀ / 2 ≤ w)
      dsimp [w] at h3; linarith
    · have h1 := liftOfCoeff_sub_ge hV
        (by dsimp [w] at hright; linarith : u ≤ (k : ℝ) + 1 - L₀ / 2)
      have h2 := liftOfCoeff_sub_ge_unit_pos hV (k := k)
        (p := (k : ℝ) + 1 - L₀ / 2) (q := (k : ℝ) + 1 - L₀ / 4) (ε := L₀ / 4)
        (by linarith) (by linarith) (by linarith) hL4_nn (by linarith)
      have h3 := liftOfCoeff_sub_ge hV (by linarith : (k : ℝ) + 1 - L₀ / 4 ≤ w)
      dsimp [w] at h3; linarith

private lemma exists_circleIoo_subset_of_isOpen {U : Set UnitAddCircle}
    (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ a b : ℝ, a < b ∧ b - a ≤ 1 / 2 ∧ Dynamics.circleIoo a b ⊆ U := by
  obtain ⟨z₀, hz₀⟩ := hUne
  let x₀ : ℝ := circleRep z₀
  have hpre_open : IsOpen (((↑) : ℝ → UnitAddCircle) ⁻¹' U) :=
    hU.preimage continuous_quotient_mk'
  have hx₀_mem : x₀ ∈ ((↑) : ℝ → UnitAddCircle) ⁻¹' U := by
    change ((x₀ : ℝ) : UnitAddCircle) ∈ U; rwa [coe_circleRep]
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hpre_open x₀ hx₀_mem
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (by norm_num)
  have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε_pos)
  have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
  refine ⟨x₀ - δ, x₀ + δ, by linarith, by linarith, fun z hz ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := (Dynamics.mem_circleIoo_iff (x₀ - δ) (x₀ + δ) z).mp hz
  refine hball ?_
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Topological exactness (`main.tex:109-110`): every nonempty open subset $U \subset \mathbb{T}$
satisfies $T^M(U) = \mathbb{T}$ for some $M \ge 1$. -/
theorem topologicallyExact_circleMapOfCoeff {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) {U : Set UnitAddCircle}
    (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ M : ℕ, 1 ≤ M ∧ (circleMapOfCoeff V)^[M] '' U = Set.univ := by
  obtain ⟨a, b, hab, hba_le, hsub⟩ := exists_circleIoo_subset_of_isOpen hU hUne
  let L₀ : ℝ := b - a
  have hL₀_pos : 0 < L₀ := sub_pos.mpr hab
  let δ₀ : ℝ := (L₀ / 4) * V (L₀ / 4)
  have hδ₀_pos : 0 < δ₀ := mul_pos (by linarith) (hV.pos_of_pos (by linarith))
  have hgrowth : ∀ n : ℕ, L₀ + (n : ℝ) * δ₀ ≤
      (liftOfCoeff V)^[n] b - (liftOfCoeff V)^[n] a := by
    intro n
    induction n with
    | zero => simp [L₀]
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hge : L₀ ≤ (liftOfCoeff V)^[n] b - (liftOfCoeff V)^[n] a := by
        linarith [mul_nonneg (Nat.cast_nonneg n) hδ₀_pos.le]
      have hstep := liftOfCoeff_sub_ge_add_const hV hL₀_pos hba_le hge
      push_cast; dsimp [δ₀] at ih ⊢; linarith
  let M : ℕ := Nat.floor (1 / δ₀) + 2
  have hM_gt : 1 < (M : ℝ) * δ₀ := by
    have hfl : 1 / δ₀ < (Nat.floor (1 / δ₀) : ℝ) + 1 := Nat.lt_floor_add_one (1 / δ₀)
    have hM_cast : (M : ℝ) = (Nat.floor (1 / δ₀) : ℝ) + 2 := by dsimp [M]; push_cast; ring
    exact (div_lt_iff₀ hδ₀_pos).mp (by linarith)
  have hlen_gt : 1 < (liftOfCoeff V)^[M] b - (liftOfCoeff V)^[M] a := by linarith [hgrowth M]
  refine ⟨M, by omega, Set.eq_univ_of_subset (Set.image_mono hsub) ?_⟩
  rw [iterate_image_circleMapOfCoeff_circleIoo hV a b M,
    Dynamics.circleIoo_eq_univ_of_one_lt hlen_gt]

/-- Topological exactness (`main.tex:109-110`) for an arbitrary $T \in \mathscr{F}$. -/
theorem topologicallyExact_inFamilyF {T : UnitAddCircle → UnitAddCircle} (hT : InFamilyF T)
    {U : Set UnitAddCircle} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ M : ℕ, 1 ≤ M ∧ T^[M] '' U = Set.univ := by
  obtain ⟨V, σ, hV, rfl⟩ := inFamilyF_iff.mp hT
  exact topologicallyExact_circleMapOfCoeff hV hU hUne

/-- Injectivity of $T^n$ on a dynamic ball $B(x, n, r)$ whenever $r \le \varrho_0 / 2$ and
distinct preimages under $T$ are separated by at least $\varrho_0$. -/
theorem injOn_iterate_dynamicBall {T : UnitAddCircle → UnitAddCircle} {ϱ₀ r : ℝ}
    (hsep : ∀ z₁ z₂ : UnitAddCircle, T z₁ = T z₂ → z₁ ≠ z₂ → ϱ₀ ≤ dist z₁ z₂)
    (hr : r ≤ ϱ₀ / 2) (x : UnitAddCircle) (n : ℕ) :
    Set.InjOn (T^[n]) (dynamicBall T x n r) := by
  induction n with
  | zero => intro z₁ _ z₂ _ hz; simpa using hz
  | succ n ih =>
    intro z₁ hz₁ z₂ hz₂ hz
    rw [mem_dynamicBall_iff] at hz₁ hz₂
    have hTn : T (T^[n] z₁) = T (T^[n] z₂) := by simpa [Function.iterate_succ_apply'] using hz
    have hdist_lt : dist (T^[n] z₁) (T^[n] z₂) < ϱ₀ := by
      have htri := dist_triangle (T^[n] z₁) (T^[n] x) (T^[n] z₂)
      rw [dist_comm (T^[n] z₁) (T^[n] x)] at htri
      linarith [hz₁ n (Nat.le_succ n), hz₂ n (Nat.le_succ n)]
    have hEq_n : T^[n] z₁ = T^[n] z₂ := by
      by_contra hne; linarith [hsep _ _ hTn hne]
    exact ih (mem_dynamicBall_iff.mpr fun j hj ↦ hz₁ j (hj.trans (Nat.le_succ n)))
      (mem_dynamicBall_iff.mpr fun j hj ↦ hz₂ j (hj.trans (Nat.le_succ n))) hEq_n

/-! ### Proposition 2 (`compatibilidadesuficiente`) and Birkhoff Variation Bound -/

private lemma exists_pos_bound_of_pos_liminf {g : ℝ → ℝ}
    (hpos : (0 : EReal) < Filter.liminf (fun x : ℝ ↦ ((g x : ℝ) : EReal)) (𝓝[>] 0)) :
    ∃ C₁ δ₂ : ℝ, 0 < C₁ ∧ 0 < δ₂ ∧ ∀ x ∈ Set.Ioo (0 : ℝ) δ₂, C₁ < g x := by
  let L : EReal := Filter.liminf (fun x : ℝ ↦ ((g x : ℝ) : EReal)) (𝓝[>] 0)
  change (0 : EReal) < L at hpos
  have hC_exists : ∃ C₁ : ℝ, 0 < C₁ ∧ ((C₁ : ℝ) : EReal) < L := by
    cases hL : L with
    | bot => rw [hL] at hpos; exact absurd hpos (not_lt_of_ge bot_le)
    | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
    | coe r =>
      rw [hL] at hpos
      have hr : (0 : ℝ) < r := by exact_mod_cast hpos
      exact ⟨r / 2, half_pos hr, EReal.coe_lt_coe_iff.mpr (half_lt_self hr)⟩
  obtain ⟨C₁, hC₁_pos, hC₁_lt⟩ := hC_exists
  have hev : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), ((C₁ : ℝ) : EReal) < ((g x : ℝ) : EReal) :=
    Filter.eventually_lt_of_lt_liminf hC₁_lt
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hev
  refine ⟨C₁, δ₂, hC₁_pos, hδ₂_pos, fun x hx ↦ ?_⟩
  exact EReal.coe_lt_coe_iff.mp
    (hδ₂ (by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hx.2) hx.1)

private lemma exists_V_le_one_near_zero {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) :
    ∃ δ₃ : ℝ, 0 < δ₃ ∧ ∀ x ∈ Set.Ico (0 : ℝ) δ₃, V x ≤ 1 := by
  have htend : Tendsto V (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    simpa [hV.map_zero] using (hV.continuousOn 0 (Set.mem_Ici.mpr le_rfl)).tendsto
  have hev : ∀ᶠ x : ℝ in 𝓝[≥] (0 : ℝ), V x < 1 := htend.eventually (Iio_mem_nhds zero_lt_one)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := hev
  exact ⟨δ₃, hδ₃_pos, fun x hx ↦
    (hδ₃ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; exact hx.2) hx.1).le⟩

/-- Proposition 2 (`compatibilidadesuficiente`, `main.tex:318-363`) with explicit upper bound
`ϱ₁ ≤ ϱ_max` on the compatibility radius. -/
theorem proposition_sufficient_compatibility_with_radius {V : ℝ → ℝ} {σ : ℝ}
    {ω Ω : ℝ → ℝ} (hV : IsIndifferentExpandingCoeff V σ)
    (hω : IsConcaveModulus ω) (hΩ : IsConcaveModulus Ω)
    (hlim : ∃ c₀ > 0, ∀ c ∈ Set.Ioo 0 c₀,
      (0 : EReal) < Filter.liminf
        (fun x : ℝ ↦ ((V x / ω x * (Ω ((1 + c) * x) - Ω x) : ℝ) : EReal)) (𝓝[>] 0))
    {ϱ_max : ℝ} (hϱ_max : 0 < ϱ_max) :
    ∃ ϱ₁ C₁ : ℝ, ϱ₁ ≤ ϱ_max ∧ IsTCompatibleWith (circleMapOfCoeff V) ω Ω ϱ₁ C₁ := by
  classical
  obtain ⟨ϱ₀, hϱ₀_pos, _, _, hsep, huniq_pre, hcontract⟩ := exists_expanding_radius_props hV
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hlim
  let c : ℝ := min (c₀ / 2) (1 / (2 : ℝ) ^ (σ + 2))
  have hc_pos : 0 < c :=
    lt_min (half_pos hc₀_pos) (one_div_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _))
  have hc_lt : c < c₀ := (min_le_left _ _).trans_lt (half_lt_self hc₀_pos)
  obtain ⟨C₁, δ₂, hC₁_pos, hδ₂_pos, hδ₂⟩ := exists_pos_bound_of_pos_liminf (hc₀ c ⟨hc_pos, hc_lt⟩)
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := exists_V_le_one_near_zero hV
  let ϱ₁ : ℝ := min ϱ_max (min (ϱ₀ / 2) (min δ₂ δ₃))
  have hϱ₁_pos : 0 < ϱ₁ := lt_min hϱ_max (lt_min (half_pos hϱ₀_pos) (lt_min hδ₂_pos hδ₃_pos))
  have hϱ₁_le_half : ϱ₁ ≤ ϱ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hϱ₁_lt_ϱ₀ : ϱ₁ < ϱ₀ := hϱ₁_le_half.trans_lt (half_lt_self hϱ₀_pos)
  have hϱ₁_le_δ₂ : ϱ₁ ≤ δ₂ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hϱ₁_le_δ₃ : ϱ₁ ≤ δ₃ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hV_ineq : ∀ γ ∈ Set.Ico (0 : ℝ) ϱ₁, C₁ * ω γ ≤ V γ * (Ω ((1 + c) * γ) - Ω γ) := by
    intro γ hγ
    rcases eq_or_lt_of_le hγ.1 with rfl | hγ_pos
    · simp [hω.map_zero, hV.map_zero]
    · have hgt := hδ₂ γ ⟨hγ_pos, hγ.2.trans_le hϱ₁_le_δ₂⟩
      have hω_ne : ω γ ≠ 0 := by intro h0; rw [h0, div_zero, zero_mul] at hgt; linarith
      have hω_pos : 0 < ω γ := lt_of_le_of_ne (hω.nonneg hγ.1) (Ne.symm hω_ne)
      rw [div_mul_eq_mul_div] at hgt
      exact ((lt_div_iff₀ hω_pos).mp hgt).le
  have hclose_eq : ∀ u v w : UnitAddCircle, circleMapOfCoeff V u = circleMapOfCoeff V v →
      dist w u < ϱ₁ → dist w v < ϱ₁ → u = v := by
    intro u v w hTuv hwu hwv
    by_contra hne
    have htri := dist_triangle u w v; rw [dist_comm u w] at htri
    linarith [hsep u v hTuv hne]
  have hone_step : ∀ x₀ x₁ y₀ : UnitAddCircle,
      circleMapOfCoeff V x₁ = x₀ → dist x₀ y₀ < ϱ₁ →
      ∃! y₁ : UnitAddCircle,
        circleMapOfCoeff V y₁ = y₀ ∧ dist x₁ y₁ ≤ dist x₀ y₀ ∧ dist x₁ y₁ < ϱ₁ ∧
        Ω (dist x₁ y₁) + C₁ * ω (dist x₁ y₁) ≤ Ω (dist x₀ y₀) := by
    intro x₀ x₁ y₀ hx₁ hxy₀
    obtain ⟨y₁, ⟨hTy₁, hxy₁_lt⟩, hy₁_uniq⟩ := huniq_pre x₀ x₁ y₀ hx₁ (hxy₀.trans hϱ₁_lt_ϱ₀)
    obtain ⟨hxy₁_le, hexp⟩ := hcontract x₀ x₁ y₀ y₁ hx₁ hTy₁ (hxy₀.trans hϱ₁_lt_ϱ₀) hxy₁_lt
    have hxy₁_lt1 : dist x₁ y₁ < ϱ₁ := hxy₁_le.trans_lt hxy₀
    let γ : ℝ := dist x₁ y₁
    have hγ_nn : 0 ≤ γ := dist_nonneg
    have hVγ_nn : 0 ≤ V γ := hV.nonneg hγ_nn
    have hVγ_le1 : V γ ≤ 1 := hδ₃ γ ⟨hγ_nn, hxy₁_lt1.trans_le hϱ₁_le_δ₃⟩
    have hc_mul : γ * (1 + c * V γ) ≤ dist x₀ y₀ := by
      have hc_le : c ≤ 1 / (2 : ℝ) ^ (σ + 2) := min_le_right _ _
      have h1 : c * V γ ≤ V γ / (2 : ℝ) ^ (σ + 2) := by
        have := mul_le_mul_of_nonneg_right hc_le hVγ_nn
        linarith [show (1 / (2 : ℝ) ^ (σ + 2)) * V γ = V γ / (2 : ℝ) ^ (σ + 2) by ring]
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) hγ_nn).trans hexp
    have hΩ_mono : Ω (γ * (1 + c * V γ)) ≤ Ω (dist x₀ y₀) :=
      hΩ.monotoneOn (mul_nonneg hγ_nn (by nlinarith)) dist_nonneg hc_mul
    have hΩ_conc : Ω γ + V γ * (Ω ((1 + c) * γ) - Ω γ) ≤ Ω (γ * (1 + c * V γ)) := by
      have hconc := hΩ.concaveOn.2 (Set.mem_Ici.mpr hγ_nn)
        (Set.mem_Ici.mpr (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + c) hγ_nn))
        (sub_nonneg.mpr hVγ_le1) hVγ_nn (by ring)
      have hcomb : (1 - V γ) • γ + V γ • ((1 + c) * γ) = γ * (1 + c * V γ) := by
        simp only [smul_eq_mul]; ring
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc; linarith
    have hΩ_step : Ω (dist x₁ y₁) + C₁ * ω (dist x₁ y₁) ≤ Ω (dist x₀ y₀) := by
      have hVi := hV_ineq γ ⟨hγ_nn, hxy₁_lt1⟩; dsimp [γ] at hΩ_mono hΩ_conc hVi; linarith
    refine ⟨y₁, ⟨hTy₁, hxy₁_le, hxy₁_lt1, hΩ_step⟩, fun y₁' ⟨hTy₁', _, hlt', _⟩ ↦
      hy₁_uniq y₁' ⟨hTy₁', hlt'.trans hϱ₁_lt_ϱ₀⟩⟩
  refine ⟨ϱ₁, C₁, min_le_left _ _, isTCompatibleWith_iff.mpr ⟨hϱ₁_pos, hC₁_pos, ?_, ?_⟩⟩
  · intro x y₀ hx h0
    let step : UnitAddCircle → UnitAddCircle → UnitAddCircle := fun x₁ z₀ ↦
      if h : ∃ y₁ : UnitAddCircle, circleMapOfCoeff V y₁ = z₀ ∧ dist x₁ y₁ < ϱ₀ then
        h.choose
      else z₀
    let y : ℕ → UnitAddCircle := Nat.rec y₀ (fun k prev ↦ step (x (k + 1)) prev)
    have hstep_props : ∀ k : ℕ,
        dist (x k) (y k) ≤ dist (x 0) y₀ ∧ dist (x k) (y k) < ϱ₁ ∧
        (∀ j < k, circleMapOfCoeff V (y (j + 1)) = y j ∧
          Ω (dist (x (j + 1)) (y (j + 1))) + C₁ * ω (dist (x (j + 1)) (y (j + 1))) ≤
            Ω (dist (x j) (y j))) := by
      intro k
      induction k with
      | zero => exact ⟨le_rfl, h0, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
      | succ k ih =>
        obtain ⟨hk_le, hk_lt, hk_prev⟩ := ih
        obtain ⟨y₁, ⟨hTy₁, hle₁, hlt₁, hΩ₁⟩, _⟩ := hone_step (x k) (x (k + 1)) (y k) (hx k) hk_lt
        have hex : ∃ z : UnitAddCircle, circleMapOfCoeff V z = y k ∧ dist (x (k + 1)) z < ϱ₀ :=
          ⟨y₁, hTy₁, hlt₁.trans hϱ₁_lt_ϱ₀⟩
        have hy_succ : y (k + 1) = y₁ := by
          change step (x (k + 1)) (y k) = y₁; dsimp only [step]
          rw [dite_eq_left_of_eq_true (eq_true hex)]
          obtain ⟨_, _, hu⟩ := huniq_pre (x k) (x (k + 1)) (y k) (hx k) (hk_lt.trans hϱ₁_lt_ϱ₀)
          exact (hu _ hex.choose_spec).trans (hu y₁ ⟨hTy₁, hlt₁.trans hϱ₁_lt_ϱ₀⟩).symm
        rw [hy_succ]
        refine ⟨hle₁.trans hk_le, hlt₁, fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hk_prev j hlt
        · rw [hy_succ]; exact ⟨hTy₁, hΩ₁⟩
    have hy_pre : ∀ k : ℕ, circleMapOfCoeff V (y (k + 1)) = y k :=
      fun k ↦ ((hstep_props (k + 1)).2.2 k (Nat.lt_succ_self k)).1
    have hy_dist : ∀ k ≥ 1, dist (x k) (y k) ≤ dist (x 0) y₀ ∧ dist (x k) (y k) < ϱ₁ :=
      fun k _ ↦ ⟨(hstep_props k).1, (hstep_props k).2.1⟩
    have hy_sum_all : ∀ k : ℕ,
        Ω (dist (x k) (y k)) + C₁ * ∑ j ∈ Finset.Icc 1 k, ω (dist (x j) (y j)) ≤
          Ω (dist (x 0) y₀) := by
      intro k
      induction k with
      | zero => simp [y]
      | succ k ih =>
        have hstep := ((hstep_props (k + 1)).2.2 k (Nat.lt_succ_self k)).2
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), mul_add]; linarith
    refine ⟨y, ⟨rfl, hy_pre, hy_dist, fun k _ ↦ hy_sum_all k⟩,
      fun y' ⟨hy'0, hy'_pre, hy'_dist, _⟩ ↦ funext fun k ↦ ?_⟩
    induction k with
    | zero => exact hy'0
    | succ k ih =>
      exact hclose_eq _ _ (x (k + 1)) (by rw [hy'_pre k, hy_pre k, ih])
        (hy'_dist (k + 1) (Nat.succ_pos k)).2 (hy_dist (k + 1) (Nat.succ_pos k)).2
  · intro x₁ x₂ y₀ y₁ y₂ hx₁ hx₂ hx0 _ _ _ _ _ h1 h2 hy_eq
    subst hy_eq
    refine funext fun k ↦ ?_
    induction k with
    | zero => exact hx0
    | succ k ih =>
      exact hclose_eq _ _ (y₁ (k + 1)) (by rw [hx₁ k, hx₂ k, ih])
        (by rw [dist_comm]; exact (h1 (k + 1) (Nat.succ_pos k)).2.1)
        (by rw [dist_comm]; exact (h2 (k + 1) (Nat.succ_pos k)).2.1)

/-- Proposition 2 (`compatibilidadesuficiente`, `main.tex:318-324`): condition (1) guarantees
$T$-compatibility of $\Omega$ with respect to $\omega$. -/
theorem proposition_sufficient_compatibility {T : UnitAddCircle → UnitAddCircle}
    {V : ℝ → ℝ} {σ : ℝ} {ω Ω : ℝ → ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) (hT : T = circleMapOfCoeff V)
    (hω : IsConcaveModulus ω) (hΩ : IsConcaveModulus Ω)
    (hlim : ∃ c₀ > 0, ∀ c ∈ Set.Ioo 0 c₀,
      (0 : EReal) < Filter.liminf
        (fun x : ℝ ↦ ((V x / ω x * (Ω ((1 + c) * x) - Ω x) : ℝ) : EReal)) (𝓝[>] 0)) :
    IsTCompatible T ω Ω := by
  subst hT
  obtain ⟨ϱ₁, C₁, _, hcompat⟩ :=
    proposition_sufficient_compatibility_with_radius hV hω hΩ hlim zero_lt_one
  exact isTCompatible_iff.mpr ⟨ϱ₁, C₁, hcompat⟩

private lemma iterate_preorbit_eq {T : UnitAddCircle → UnitAddCircle} {x : ℕ → UnitAddCircle}
    {n : ℕ} (hx : ∀ k < n, T (x (k + 1)) = x k) :
    ∀ j ≤ n, T^[j] (x n) = x (n - j) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hsub : n - j = (n - (j + 1)) + 1 := by omega
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj), hsub, hx _ (by omega)]

/-- Birkhoff variation bound (`main.tex:560-565`, eq. (6)): along paired pre-orbits satisfying
the $T$-compatibility inequality up to step `n`, the Birkhoff sums of $f \in \mathscr{C}_\omega$
satisfy $|S_n f(x_n) - S_n f(y_n)| \le \kappa_f (\Omega(d(x_0, y_0)) - \Omega(d(x_n, y_n)))
\le \kappa_f \Omega(d(x_0, y_0))$, where $\kappa_f = |f|_\omega / C_1$. -/
theorem isTCompatibleWith_variation_bound {T : UnitAddCircle → UnitAddCircle}
    {ω Ω : ℝ → ℝ} {ϱ₁ C₁ : ℝ} (hcompat : IsTCompatibleWith T ω Ω ϱ₁ C₁)
    (hω : IsConcaveModulus ω) (hΩ : IsConcaveModulus Ω)
    {f : UnitAddCircle → ℝ} (hf : HasModulus ω f)
    {x y : ℕ → UnitAddCircle} {n : ℕ}
    (hx : ∀ k < n, T (x (k + 1)) = x k) (hy : ∀ k < n, T (y (k + 1)) = y k)
    (hsum : 1 ≤ n →
      Ω (dist (x n) (y n)) + C₁ * ∑ j ∈ Finset.Icc 1 n, ω (dist (x j) (y j)) ≤
        Ω (dist (x 0) (y 0))) :
    |birkhoffSum T f n (x n) - birkhoffSum T f n (y n)| ≤
      (modulusSeminorm ω f / C₁) * (Ω (dist (x 0) (y 0)) - Ω (dist (x n) (y n))) ∧
    (modulusSeminorm ω f / C₁) * (Ω (dist (x 0) (y 0)) - Ω (dist (x n) (y n))) ≤
      (modulusSeminorm ω f / C₁) * Ω (dist (x 0) (y 0)) := by
  have hC₁_pos : 0 < C₁ := (isTCompatibleWith_iff.mp hcompat).2.1
  have hsemi_nn : 0 ≤ modulusSeminorm ω f := modulusSeminorm_nonneg hω f
  have hκ_nn : 0 ≤ modulusSeminorm ω f / C₁ := div_nonneg hsemi_nn hC₁_pos.le
  refine ⟨?_, mul_le_mul_of_nonneg_left (sub_le_self _ (hΩ.nonneg dist_nonneg)) hκ_nn⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · have hsum_reidx :
        ∑ j ∈ Finset.range n, ω (dist (T^[j] (x n)) (T^[j] (y n))) =
          ∑ m ∈ Finset.Icc 1 n, ω (dist (x m) (y m)) := by
      refine Finset.sum_nbij (fun j ↦ n - j)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by
          rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂; dsimp only at heq; omega)
        (fun m hm ↦ by
          rw [Finset.mem_coe, Finset.mem_Icc] at hm
          exact ⟨n - m, by rw [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩)
        (fun j hj ↦ by
          rw [Finset.mem_range] at hj
          rw [iterate_preorbit_eq hx j hj.le, iterate_preorbit_eq hy j hj.le])
    have hsum_le : ∑ m ∈ Finset.Icc 1 n, ω (dist (x m) (y m)) ≤
        (Ω (dist (x 0) (y 0)) - Ω (dist (x n) (y n))) / C₁ :=
      (le_div_iff₀' hC₁_pos).mpr (by linarith [hsum hn_pos])
    calc
      |birkhoffSum T f n (x n) - birkhoffSum T f n (y n)|
        = |∑ j ∈ Finset.range n, (f (T^[j] (x n)) - f (T^[j] (y n)))| := by
            simp only [birkhoffSum, Finset.sum_sub_distrib]
      _ ≤ ∑ j ∈ Finset.range n, |f (T^[j] (x n)) - f (T^[j] (y n))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range n,
            modulusSeminorm ω f * ω (dist (T^[j] (x n)) (T^[j] (y n))) :=
            Finset.sum_le_sum fun j _ ↦ abs_sub_le_modulusSeminorm_mul hω hf _ _
      _ = modulusSeminorm ω f * ∑ m ∈ Finset.Icc 1 n, ω (dist (x m) (y m)) := by
            rw [← Finset.mul_sum, hsum_reidx]
      _ ≤ modulusSeminorm ω f * ((Ω (dist (x 0) (y 0)) - Ω (dist (x n) (y n))) / C₁) :=
            mul_le_mul_of_nonneg_left hsum_le hsemi_nn
      _ = (modulusSeminorm ω f / C₁) * (Ω (dist (x 0) (y 0)) - Ω (dist (x n) (y n))) := by ring

end Papers.arxiv_2111_12882
