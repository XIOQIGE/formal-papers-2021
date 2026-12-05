module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingya Long, Zhengbang Li, Wei Zhang,
   Qizhai Li, "The Cauchy Combination Test under Arbitrary Dependence Structures",
   arXiv:2107.06040 (v4), https://arxiv.org/abs/2107.06040. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_06040.CopulaConditions

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Verification of (D1)/(D2) for AMH and Survival Copulas, and Boundary Counterexamples

Supplementary Materials verification of conditions (D1) and (D2) (Theorems 2 and 4 in v4) for the
Ali–Mikhail–Haq (AMH) and Survival (Gumbel–Barnett) copula families, together with formal
counterexamples for boundary failures (`θ = 1` for Cuadras–Augé and AMH under `(D1)`, and
`γ = 1` for Cuadras–Augé under `(D2)`).

## Main declarations

- `Papers.arxiv_2107_06040.amhCopula_satisfiesCondD1`,
  `Papers.arxiv_2107_06040.amhCopula_satisfiesCondD2`,
  `Papers.arxiv_2107_06040.amhCopula_uniformWeights_satisfiesCondD2`
- `Papers.arxiv_2107_06040.survivalGBCopula_satisfiesCondD1`,
  `Papers.arxiv_2107_06040.survivalGBCopula_satisfiesCondD2`,
  `Papers.arxiv_2107_06040.survivalGBCopula_uniformWeights_satisfiesCondD2`
- `Papers.arxiv_2107_06040.cuadrasAugeCopula_one_not_satisfiesCondD1`,
  `Papers.arxiv_2107_06040.amhCopula_one_not_satisfiesCondD1`,
  `Papers.arxiv_2107_06040.cuadrasAugeCopula_not_satisfiesCondD2_at_one`

## Source correspondence

- `TSA-MAIN-With-Details-With_supp.tex` (`arXiv:2107.06040v4`), Section 2.1–2.2 (Theorems 2 and 4,
  lines 213–238, 277–279) and Supplementary Materials proofs.

## Formalization notes

- At `θ = 1`, `(D1)` fails for Cuadras–Augé (`C(u, v) = min(u, v)`) and AMH
  (`C(u, v) = u v / (u + v - u v)`).
- At `γ = 1` with `m(t) = ⌊t^{1/2}⌋₊` and equal weights, `(D2)` fails for Cuadras–Augé
  (`θ ∈ (0, 1)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2107_06040

open Filter MeasureTheory ProbabilityTheory Real Set Asymptotics TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 8. Verification of (D1) and (D2) for AMH and Survival Copulas -/

private theorem amhCopula_quadrant_le {θ : ℝ} (hθ₀ : -1 ≤ θ) (hθ₁ : θ < 1)
    {a b a' : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (ha' : a' ∈ Icc (0 : ℝ) 1) :
    let hθ : θ ∈ Icc (-1 : ℝ) 1 := ⟨hθ₀, hθ₁.le⟩
    amhCopula θ hθ ⟨a, ha⟩ ⟨b, hb⟩ ≤ max 2 (1 - θ)⁻¹ * (a * b) ∧
      a' - amhCopula θ hθ ⟨a', ha'⟩
        ⟨1 - b, ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩⟩ ≤ max 2 (1 - θ)⁻¹ * (a' * b) := by
  intro hθ
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have h1a : 1 - a ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ha.2, sub_le_self 1 ha.1⟩
  have h1b : 1 - b ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩
  have h1a' : 1 - a' ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ha'.2, sub_le_self 1 ha'.1⟩
  have hab0 : 0 ≤ a * b := mul_nonneg ha.1 hb.1
  have ha'b0 : 0 ≤ a' * b := mul_nonneg ha'.1 hb.1
  have hmin_pos : 0 < min 1 (1 - θ) := lt_min zero_lt_one h1θ
  have hden1 : min 1 (1 - θ) ≤ 1 - θ * (1 - a) * (1 - b) := by
    have hp1 : (1 - a) * (1 - b) ≤ 1 := (mul_le_of_le_one_left h1b.1 h1a.2).trans h1b.2
    have hp0 : 0 ≤ (1 - a) * (1 - b) := mul_nonneg h1a.1 h1b.1
    rcases le_total 0 θ with hnn | hnp
    · have hmul : θ * ((1 - a) * (1 - b)) ≤ θ := mul_le_of_le_one_right hnn hp1
      have heq : θ * (1 - a) * (1 - b) = θ * ((1 - a) * (1 - b)) := by ring
      exact (min_le_right _ _).trans (by linarith)
    · have hp2 : 0 ≤ -θ * ((1 - a) * (1 - b)) := mul_nonneg (neg_nonneg.mpr hnp) hp0
      have heq : -θ * ((1 - a) * (1 - b)) = -(θ * (1 - a) * (1 - b)) := by ring
      exact (min_le_left _ _).trans (by linarith)
  have hden2 : min 1 (1 - θ) ≤ 1 - θ * (1 - a') * b := by
    have hp1 : (1 - a') * b ≤ 1 := (mul_le_of_le_one_left hb.1 h1a'.2).trans hb.2
    have hp0 : 0 ≤ (1 - a') * b := mul_nonneg h1a'.1 hb.1
    rcases le_total 0 θ with hnn | hnp
    · have hmul : θ * ((1 - a') * b) ≤ θ := mul_le_of_le_one_right hnn hp1
      have heq : θ * (1 - a') * b = θ * ((1 - a') * b) := by ring
      exact (min_le_right _ _).trans (by linarith)
    · have hp2 : 0 ≤ -θ * ((1 - a') * b) := mul_nonneg (neg_nonneg.mpr hnp) hp0
      have heq : -θ * ((1 - a') * b) = -(θ * (1 - a') * b) := by ring
      exact (min_le_left _ _).trans (by linarith)
  refine ⟨?_, ?_⟩
  · rw [amhCopula_apply θ hθ, div_eq_mul_inv]
    have hinv_le : (min 1 (1 - θ))⁻¹ ≤ max 2 (1 - θ)⁻¹ := by
      rcases le_total 1 (1 - θ) with hle | hge
      · rw [min_eq_left hle, inv_one]; exact (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
      · rw [min_eq_right hge]; exact le_max_right _ _
    calc (a * b) * (1 - θ * (1 - a) * (1 - b))⁻¹ ≤ (a * b) * (min 1 (1 - θ))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hmin_pos hden1) hab0
      _ = (min 1 (1 - θ))⁻¹ * (a * b) := mul_comm _ _
      _ ≤ max 2 (1 - θ)⁻¹ * (a * b) := mul_le_mul_of_nonneg_right hinv_le hab0
  · rw [amhCopula_apply θ hθ]
    have hden2_pos : 0 < 1 - θ * (1 - a') * b := hmin_pos.trans_le hden2
    have h11b : 1 - (1 - b) = b := by ring
    have heq : a' - a' * (1 - b) / (1 - θ * (1 - a') * (1 - (1 - b))) =
        (a' * b) * ((1 - θ * (1 - a')) / (1 - θ * (1 - a') * b)) := by
      rw [h11b]
      calc a' - a' * (1 - b) / (1 - θ * (1 - a') * b)
          = (a' * (1 - θ * (1 - a') * b) - a' * (1 - b)) / (1 - θ * (1 - a') * b) :=
            sub_div' hden2_pos.ne'
        _ = (a' * b) * ((1 - θ * (1 - a')) / (1 - θ * (1 - a') * b)) := by ring
    rw [heq]
    have hfrac : (1 - θ * (1 - a')) / (1 - θ * (1 - a') * b) ≤ 2 := by
      rw [div_le_iff₀ hden2_pos]
      have hprod_le : θ * (1 - a') * b ≤ 1 := by
        have hp1 : (1 - a') * b ≤ 1 := (mul_le_of_le_one_left hb.1 h1a'.2).trans hb.2
        have hp0 : 0 ≤ (1 - a') * b := mul_nonneg h1a'.1 hb.1
        calc θ * (1 - a') * b = θ * ((1 - a') * b) := by ring
          _ ≤ 1 * ((1 - a') * b) := mul_le_mul_of_nonneg_right hθ₁.le hp0
          _ ≤ 1 := by linarith
      have hsub1 : -θ * (1 - a') ≤ 1 := by
        calc -θ * (1 - a') = (-θ) * (1 - a') := by ring
          _ ≤ 1 * (1 - a') := mul_le_mul_of_nonneg_right (by linarith) h1a'.1
          _ ≤ 1 := by linarith [h1a'.2]
      rcases le_total 0 θ with hnn | hnp
      · have h1 : 0 ≤ θ * (1 - a') := mul_nonneg hnn h1a'.1
        have h2 : θ * (1 - a') * b ≤ θ * (1 - a') := mul_le_of_le_one_right h1 hb.2
        linarith
      · have hx0 : 0 ≤ -θ * (1 - a') := mul_nonneg (neg_nonneg.mpr hnp) h1a'.1
        have hy0 : 0 ≤ -θ * (1 - a') * b := mul_nonneg hx0 hb.1
        have heq1 : 1 - θ * (1 - a') = 1 + (-θ * (1 - a')) := by ring
        have heq2 : 1 - θ * (1 - a') * b = 1 + (-θ * (1 - a') * b) := by ring
        rw [heq1, heq2]; linarith
    exact (mul_le_mul_of_nonneg_left (hfrac.trans (le_max_left _ _)) ha'b0).trans_eq (mul_comm _ _)

/-- **AMH copula satisfies (D1)** (`ArkivCCT.tex:621–672`) for all `θ ∈ [-1, 1)`. -/
theorem amhCopula_satisfiesCondD1 {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ω : Fin m → ℝ} {p : Fin m → Ω → ℝ}
    {θ : ℝ} (hθ₀ : -1 ≤ θ) (hθ₁ : θ < 1)
    (hω : IsCctWeights ω)
    (hC : HasPairwiseCopulas P p (fun _ _ ↦ amhCopula θ ⟨hθ₀, hθ₁.le⟩)) :
    SatisfiesCondD1 P ω p := by
  refine satisfiesCondD1_of_sq_div_bound (c := max 2 (1 - θ)⁻¹) hω hC ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht i j _ ha hb ha'
  obtain ⟨hb1, hb2⟩ := prod_thresh_le hω ht (Real.rpow_pos_of_pos ht _) i j
  obtain ⟨hq1, hq2⟩ := amhCopula_quadrant_le hθ₀ hθ₁ ha hb ha'
  have hc0 : 0 ≤ max 2 (1 - θ)⁻¹ := zero_le_two.trans (le_max_left _ _)
  exact ⟨hq1.trans (mul_le_mul_of_nonneg_left hb1 hc0),
    hq2.trans (mul_le_mul_of_nonneg_left hb2 hc0)⟩

/-- **AMH copula satisfies (D2)** (`ArkivCCT.tex:641–646, 667–672`) for `θ ∈ [-1, 1)`,
`0 < γ < 1 / 2`, and `m(t) = O(t^{γ/2})`. -/
theorem amhCopula_satisfiesCondD2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ : ℝ} {m : ℝ → ℕ}
    {ω : ∀ t, Fin (m t) → ℝ} {p : ∀ t, Fin (m t) → Ω → ℝ}
    {θ : ℝ} (hθ₀ : -1 ≤ θ) (hθ₁ : θ < 1)
    (hγ0 : 0 < γ) (hγ_half : γ < 1 / 2)
    (hm : (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2)))
    (hω : ∀ᶠ t in atTop, IsCctWeights (ω t))
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t) (fun _ _ ↦ amhCopula θ ⟨hθ₀, hθ₁.le⟩)) :
    SatisfiesCondD2 P γ m ω p := by
  have hc0 : 0 ≤ max 2 (1 - θ)⁻¹ := zero_le_two.trans (le_max_left _ _)
  refine satisfiesCondD2_of_sq_div_bound hc0 hγ0 hγ_half hm hω hC ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hω] with t ht hωt i j _ ha hb ha'
  obtain ⟨hb1, hb2⟩ := prod_thresh_le hωt ht (Real.rpow_pos_of_pos ht _) i j
  obtain ⟨hq1, hq2⟩ := amhCopula_quadrant_le hθ₀ hθ₁ ha hb ha'
  exact ⟨hq1.trans (mul_le_mul_of_nonneg_left hb1 hc0),
    hq2.trans (mul_le_mul_of_nonneg_left hb2 hc0)⟩

/-- **AMH copula satisfies (D2)** under equal weights `ω_i = 1 / m` for `θ ∈ [-1, 1)` and
`0 < γ < 1`. -/
theorem amhCopula_uniformWeights_satisfiesCondD2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ : ℝ} {m : ℝ → ℕ} {p : ∀ t, Fin (m t) → Ω → ℝ}
    {θ : ℝ} (hθ₀ : -1 ≤ θ) (hθ₁ : θ < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hm_pos : ∀ᶠ t in atTop, 0 < m t)
    (hm : (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2)))
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t) (fun _ _ ↦ amhCopula θ ⟨hθ₀, hθ₁.le⟩)) :
    SatisfiesCondD2 P γ m (fun t ↦ uniformCctWeights (m t)) p := by
  have hc0 : 0 ≤ max 2 (1 - θ)⁻¹ := zero_le_two.trans (le_max_left _ _)
  refine satisfiesCondD2_uniform_of_inv_bound hc0 hγ0 hγ1 hm_pos hm hC ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht i j _ ha hb ha'
  obtain ⟨hb1, hb2⟩ := prod_thresh_uniform_le ht (Real.rpow_pos_of_pos ht _) i j
  obtain ⟨hq1, hq2⟩ := amhCopula_quadrant_le hθ₀ hθ₁ ha hb ha'
  exact ⟨hq1.trans (mul_le_mul_of_nonneg_left hb1 hc0),
    hq2.trans (mul_le_mul_of_nonneg_left hb2 hc0)⟩

private theorem neg_log_one_sub_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx_half : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp
  · let g : ℝ → ℝ := fun u ↦ -Real.log (1 - u)
    have hg_deriv : ∀ u ∈ Ioo (0 : ℝ) x, HasDerivAt g ((1 - u)⁻¹) u := fun u hu ↦ by
      have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      refine ((Real.hasDerivAt_log (by linarith [hu.2, hx_half])).comp u hsub).neg.congr_deriv ?_
      ring
    have hg_cont : ContinuousOn g (Icc 0 x) := fun u hu ↦
      ((Real.continuousAt_log (by linarith [hu.2, hx_half])).comp
        (Continuous.continuousAt (by fun_prop) :
          ContinuousAt (fun y : ℝ ↦ 1 - y) u)).neg.continuousWithinAt
    obtain ⟨c, ⟨_, hcx⟩, hmv⟩ := exists_hasDerivAt_eq_slope g (fun u ↦ (1 - u)⁻¹) hx_pos
      hg_cont hg_deriv
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero, eq_div_iff hx_pos.ne'] at hmv
    have hinv_le : (1 - c)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) zero_lt_two]; linarith
    nlinarith

private theorem monotoneOn_mul_neg_log :
    MonotoneOn (fun x : ℝ ↦ x * (-Real.log x)) (Ioc 0 (Real.exp (-1))) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (Real.exp (-1))) ?_ ?_ ?_
  · intro x hx
    exact (continuousAt_id.mul (Real.continuousAt_log hx.1.ne').neg).continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact ((hasDerivAt_id x).mul
      ((Real.hasDerivAt_log hx.1.ne').neg)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hderiv : HasDerivAt (fun y : ℝ ↦ y * (-Real.log y)) (-Real.log x - 1) x := by
      refine ((hasDerivAt_id x).mul ((Real.hasDerivAt_log hx.1.ne').neg)).congr_deriv ?_
      simp [mul_inv_cancel₀ hx.1.ne']; ring
    rw [hderiv.deriv]
    have hlog : Real.log x ≤ -1 := (Real.log_le_iff_le_exp hx.1).mpr hx.2.le
    linarith

private theorem survivalGBCopula_quadrant_le {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    {a b a' : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (ha' : a' ∈ Icc (0 : ℝ) 1)
    (hb_half : b ≤ 1 / 2) {R : ℝ} (hR : 1 ≤ R)
    (ha'_log : 0 < a' → 1 + 2 * (-Real.log a') ≤ R) :
    survivalGBCopula θ hθ ⟨a, ha⟩ ⟨b, hb⟩ ≤ R * (a * b) ∧
      a' - survivalGBCopula θ hθ ⟨a', ha'⟩
        ⟨1 - b, ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩⟩ ≤ R * (a' * b) := by
  have hR_nn : 0 ≤ R := zero_le_one.trans hR
  have hab0 : 0 ≤ a * b := mul_nonneg ha.1 hb.1
  have ha'b0 : 0 ≤ a' * b := mul_nonneg ha'.1 hb.1
  have h1b : 1 - b ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩
  refine ⟨?_, ?_⟩
  · rcases ha.1.eq_or_lt with ha0 | ha_pos
    · have : (⟨a, ha⟩ : unitInterval) = 0 := Subtype.ext ha0.symm
      rw [this, Copula.zero_left]; positivity
    · rcases hb.1.eq_or_lt with hb0 | hb_pos
      · have : (⟨b, hb⟩ : unitInterval) = 0 := Subtype.ext hb0.symm
        rw [this, Copula.zero_right]; positivity
      · rw [survivalGBCopula_apply_of_pos θ hθ ha_pos hb_pos]
        have hla : Real.log a ≤ 0 := Real.log_nonpos ha.1 ha.2
        have hlb : Real.log b ≤ 0 := Real.log_nonpos hb.1 hb.2
        have hprod : 0 ≤ θ * ((-Real.log a) * (-Real.log b)) :=
          mul_nonneg hθ.1 (mul_nonneg (neg_nonneg.mpr hla) (neg_nonneg.mpr hlb))
        have hexp1 : Real.exp (-θ * Real.log a * Real.log b) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [show -θ * Real.log a * Real.log b =
            -(θ * ((-Real.log a) * (-Real.log b))) by ring])
        calc a * b * Real.exp (-θ * Real.log a * Real.log b) ≤ a * b * 1 :=
              mul_le_mul_of_nonneg_left hexp1 hab0
          _ = 1 * (a * b) := by ring
          _ ≤ R * (a * b) := mul_le_mul_of_nonneg_right hR hab0
  · rcases ha'.1.eq_or_lt with ha'0 | ha'_pos
    · have : (⟨a', ha'⟩ : unitInterval) = 0 := Subtype.ext ha'0.symm
      rw [this, Copula.zero_left, ← ha'0]; simp
    · rcases hb.1.eq_or_lt with hb0 | hb_pos
      · have : (⟨1 - b, h1b⟩ : unitInterval) = 1 := by ext; simp [← hb0]
        rw [this, Copula.one_right, sub_self]; positivity
      · have h1b_pos : 0 < 1 - b := by linarith
        rw [survivalGBCopula_apply_of_pos θ hθ ha'_pos h1b_pos]
        set z := -θ * Real.log a' * Real.log (1 - b)
        have hexp_ge : 1 + z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
        have h1_sub : 1 - (1 - b) * Real.exp z ≤ b - z := by
          have hmul : (1 - b) * (1 + z) ≤ (1 - b) * Real.exp z :=
            mul_le_mul_of_nonneg_left hexp_ge h1b.1
          have hz_np : z ≤ 0 := by
            have hla' : Real.log a' ≤ 0 := Real.log_nonpos ha'.1 ha'.2
            have hl1b : Real.log (1 - b) ≤ 0 := Real.log_nonpos h1b.1 h1b.2
            have hprod : 0 ≤ θ * ((-Real.log a') * (-Real.log (1 - b))) :=
              mul_nonneg hθ.1 (mul_nonneg (neg_nonneg.mpr hla') (neg_nonneg.mpr hl1b))
            have hz_eq : z = -(θ * ((-Real.log a') * (-Real.log (1 - b)))) := by
              dsimp only [z]; ring
            linarith
          nlinarith [hb.1, hb.2]
        have hz_neg_le : -z ≤ 2 * (-Real.log a') * b := by
          have hla'_nn : 0 ≤ -Real.log a' := neg_nonneg.mpr (Real.log_nonpos ha'.1 ha'.2)
          have hl1b_le : -Real.log (1 - b) ≤ 2 * b := neg_log_one_sub_le_two_mul hb.1 hb_half
          have hz_eq : -z = θ * (-Real.log a') * (-Real.log (1 - b)) := by dsimp only [z]; ring
          rw [hz_eq]
          calc θ * (-Real.log a') * (-Real.log (1 - b))
              ≤ 1 * (-Real.log a') * (2 * b) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hθ.2 hla'_nn) hl1b_le
                  (neg_nonneg.mpr (Real.log_nonpos h1b.1 h1b.2)) (mul_nonneg zero_le_one hla'_nn)
            _ = 2 * (-Real.log a') * b := by ring
        calc a' - a' * (1 - b) * Real.exp z = a' * (1 - (1 - b) * Real.exp z) := by ring
          _ ≤ a' * (b + 2 * (-Real.log a') * b) :=
              mul_le_mul_of_nonneg_left (by linarith) ha'.1
          _ = (1 + 2 * (-Real.log a')) * (a' * b) := by ring
          _ ≤ R * (a' * b) := mul_le_mul_of_nonneg_right (ha'_log ha'_pos) ha'b0

private theorem survivalGBCopula_majorant_le {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    {a b a' u t : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (ha' : a' ∈ Icc (0 : ℝ) 1)
    (hb_half : b ≤ 1 / 2) (ht1 : 1 ≤ t) (hu_lb : 1 / t ≤ u) (hu_exp : u ≤ Real.exp (-1))
    (hau : a ≤ u) (ha'u : a' ≤ u) :
    survivalGBCopula θ hθ ⟨a, ha⟩ ⟨b, hb⟩ ≤ (1 + 2 * Real.log t) * (u * b) ∧
      a' - survivalGBCopula θ hθ ⟨a', ha'⟩
        ⟨1 - b, ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩⟩ ≤ (1 + 2 * Real.log t) * (u * b) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hu0 : 0 < u := (one_div_pos.mpr ht0).trans_le hu_lb
  have hlog_u : -Real.log u ≤ Real.log t := by
    have h1 : Real.log (1 / t) ≤ Real.log u := Real.log_le_log (one_div_pos.mpr ht0) hu_lb
    rw [one_div, Real.log_inv] at h1; linarith
  have hL_ge1 : 1 ≤ 1 + 2 * Real.log t := by
    have := Real.log_nonneg ht1; linarith
  have hub0 : 0 ≤ u * b := mul_nonneg hu0.le hb.1
  have h1b : 1 - b ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hb.2, sub_le_self 1 hb.1⟩
  refine ⟨?_, ?_⟩
  · rcases ha.1.eq_or_lt with ha0 | ha_pos
    · have : (⟨a, ha⟩ : unitInterval) = 0 := Subtype.ext ha0.symm
      rw [this, Copula.zero_left]; positivity
    · rcases hb.1.eq_or_lt with hb0 | hb_pos
      · have : (⟨b, hb⟩ : unitInterval) = 0 := Subtype.ext hb0.symm
        rw [this, Copula.zero_right]; positivity
      · rw [survivalGBCopula_apply_of_pos θ hθ ha_pos hb_pos]
        have hla : Real.log a ≤ 0 := Real.log_nonpos ha.1 ha.2
        have hlb : Real.log b ≤ 0 := Real.log_nonpos hb.1 hb.2
        have hprod : 0 ≤ θ * ((-Real.log a) * (-Real.log b)) :=
          mul_nonneg hθ.1 (mul_nonneg (neg_nonneg.mpr hla) (neg_nonneg.mpr hlb))
        have hexp1 : Real.exp (-θ * Real.log a * Real.log b) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [show -θ * Real.log a * Real.log b =
            -(θ * ((-Real.log a) * (-Real.log b))) by ring])
        have hab_le : a * b ≤ u * b := mul_le_mul_of_nonneg_right hau hb.1
        calc a * b * Real.exp (-θ * Real.log a * Real.log b) ≤ 1 * (a * b) := by
              nlinarith [mul_nonneg ha.1 hb.1]
          _ ≤ 1 * (u * b) := by linarith
          _ ≤ (1 + 2 * Real.log t) * (u * b) := mul_le_mul_of_nonneg_right hL_ge1 hub0
  · rcases ha'.1.eq_or_lt with ha'0 | ha'_pos
    · have hzero : (⟨a', ha'⟩ : unitInterval) = 0 := Subtype.ext ha'0.symm
      have hsub0 : a' - survivalGBCopula θ hθ ⟨a', ha'⟩ ⟨1 - b, h1b⟩ = 0 := by
        rw [hzero, Copula.zero_left, ← ha'0, sub_zero]
      rw [hsub0]; positivity
    · have hR1 : 1 ≤ 1 + 2 * (-Real.log a') := by
        have := Real.log_nonpos ha'.1 ha'.2; linarith
      obtain ⟨_, hq2⟩ := survivalGBCopula_quadrant_le hθ ha hb ha' hb_half hR1 (fun _ ↦ le_rfl)
      have hmono := monotoneOn_mul_neg_log ⟨ha'_pos, ha'u.trans hu_exp⟩ ⟨hu0, hu_exp⟩ ha'u
      have ha'_prod : a' * (1 + 2 * (-Real.log a')) ≤ u * (1 + 2 * Real.log t) := by
        calc a' * (1 + 2 * (-Real.log a')) = a' + 2 * (a' * (-Real.log a')) := by ring
          _ ≤ u + 2 * (u * (-Real.log u)) := by linarith
          _ = u * (1 + 2 * (-Real.log u)) := by ring
          _ ≤ u * (1 + 2 * Real.log t) := mul_le_mul_of_nonneg_left (by linarith) hu0.le
      calc a' - survivalGBCopula θ hθ ⟨a', ha'⟩ ⟨1 - b, h1b⟩
          ≤ (1 + 2 * (-Real.log a')) * (a' * b) := hq2
        _ = (a' * (1 + 2 * (-Real.log a'))) * b := by ring
        _ ≤ (u * (1 + 2 * Real.log t)) * b := mul_le_mul_of_nonneg_right ha'_prod hb.1
        _ = (1 + 2 * Real.log t) * (u * b) := by ring

private theorem one_add_two_log_eventually_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, 1 + 2 * Real.log t ≤ t ^ ε := by
  have h1 : (fun t : ℝ ↦ (1 : ℝ)) =o[atTop] (fun t : ℝ ↦ t ^ ε) :=
    (isLittleO_rpow_of_lt hε).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; rw [Real.rpow_zero])
      EventuallyEq.rfl
  have ho : (fun t : ℝ ↦ 1 + 2 * Real.log t) =o[atTop] (fun t : ℝ ↦ t ^ ε) :=
    h1.add ((isLittleO_log_rpow_atTop hε).const_mul_left 2)
  filter_upwards [ho.def zero_lt_one, eventually_gt_atTop (1 : ℝ)] with t hbound ht1
  have ht0 : 0 < t := zero_lt_one.trans ht1
  rw [Real.norm_of_nonneg (by have := Real.log_nonneg ht1.le; linarith),
    Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), one_mul] at hbound
  exact hbound

/-- **Survival (Gumbel–Barnett) copula satisfies (D1)** (`ArkivCCT.tex:673–691`) for all
`θ ∈ [0, 1]`. -/
theorem survivalGBCopula_satisfiesCondD1 {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ω : Fin m → ℝ} {p : Fin m → Ω → ℝ}
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hω : IsCctWeights ω)
    (hC : HasPairwiseCopulas P p (fun _ _ ↦ survivalGBCopula θ hθ)) :
    SatisfiesCondD1 P ω p := by
  let δ : ℝ → ℝ := fun t ↦ t ^ (-(1 / 2 : ℝ))
  let B : ℝ → ℝ := fun t ↦ t ^ (1 / 4 : ℝ) * ((m : ℝ) ^ 2 / (δ t * t ^ 2))
  have hδt_lim : Tendsto (fun t : ℝ ↦ δ t * t) atTop atTop :=
    tendsto_rpow_mul_self_atTop (by norm_num : 0 < -(1 / 2 : ℝ) + 1)
  have hB_o : B =o[atTop] (fun t : ℝ ↦ 1 / t) := by
    have hbase : (fun t : ℝ ↦ t ^ (-(5 / 4 : ℝ))) =o[atTop] (fun t : ℝ ↦ 1 / t) :=
      (isLittleO_rpow_one_div (by norm_num : -(5 / 4 : ℝ) < -(1 : ℝ))).congr
        (fun _ ↦ rfl) (fun _ ↦ by rw [Real.rpow_one])
    refine (hbase.const_mul_left ((m : ℝ) ^ 2)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hden : δ t * t ^ 2 = t ^ (3 / 2 : ℝ) := by
      dsimp only [δ]; rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]; norm_num
    have hpow : (m : ℝ) ^ 2 / t ^ (3 / 2 : ℝ) = (m : ℝ) ^ 2 * t ^ (-(3 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, Real.rpow_neg ht.le]
    dsimp only [B]
    rw [hden, hpow, mul_left_comm, ← Real.rpow_add ht]
    congr 2; norm_num
  refine satisfiesCondD1_of_explicit_bound hω hC
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact Real.rpow_pos_of_pos ht _)
    (tendsto_rpow_neg_atTop (by norm_num)) hδt_lim hB_o ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), one_add_two_log_eventually_le_rpow
      (by norm_num : (0 : ℝ) < 1 / 4),
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (Iic_mem_nhds (Real.exp_pos (-1))),
    (tendsto_const_nhds.div_atTop hδt_lim).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    t ht1 hlog_le hu_exp hm_half i j _ ha hb ha'
  have ht : 0 < t := zero_lt_one.trans ht1
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have ha0 : (⟨_, ha⟩ : unitInterval) = 0 := by ext; simp
    have ha'0 : (⟨_, ha'⟩ : unitInterval) = 0 := by ext; simp
    rw [ha0, ha'0, Copula.zero_left]; simp [B]
  · have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
    have hwi : ω i / π ≤ 1 := div_le_one_of_le₀ ((hω.le_one i).trans hpi1) pi_pos.le
    have hwj : ω j / π ≤ 1 := div_le_one_of_le₀ ((hω.le_one j).trans hpi1) pi_pos.le
    have hδ : 0 < δ t := Real.rpow_pos_of_pos ht _
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_pos
    obtain ⟨hq1, hq2⟩ := survivalGBCopula_majorant_le hθ ha hb ha'
      ((mul_le_of_le_one_left (by positivity) hwj).trans hm_half) ht1.le
      (div_le_div_of_nonneg_right hm1 ht.le) hu_exp
      (mul_le_of_le_one_left (by positivity) hwi)
      ((mul_le_mul hwi (div_le_div_of_nonneg_left (Nat.cast_nonneg m) ht (by nlinarith))
        (by positivity) zero_le_one).trans_eq (one_mul _))
    have hub : ((m : ℝ) / t) * ((ω j / π) * ((m : ℝ) / (δ t * t))) ≤
        (m : ℝ) ^ 2 / (δ t * t ^ 2) := by
      have h1 : (ω j / π) * ((m : ℝ) / (δ t * t)) ≤ (m : ℝ) / (δ t * t) :=
        mul_le_of_le_one_left (by positivity) hwj
      have heq : ((m : ℝ) / t) * ((m : ℝ) / (δ t * t)) = (m : ℝ) ^ 2 / (δ t * t ^ 2) := by
        field_simp [ht.ne', hδ.ne']
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq heq
    have hB_ge : (1 + 2 * Real.log t) * ((m : ℝ) ^ 2 / (δ t * t ^ 2)) ≤ B t :=
      mul_le_mul_of_nonneg_right hlog_le (by positivity)
    have hlog_nn : 0 ≤ 1 + 2 * Real.log t := by have := Real.log_nonneg ht1.le; linarith
    exact ⟨hq1.trans ((mul_le_mul_of_nonneg_left hub hlog_nn).trans hB_ge),
      hq2.trans ((mul_le_mul_of_nonneg_left hub hlog_nn).trans hB_ge)⟩

/-- **Survival (Gumbel–Barnett) copula satisfies (D2)** (`ArkivCCT.tex:692–697`) for general
weights when `θ ∈ [0, 1]`, `0 < γ < 1 / 2`, and `m(t) = O(t^{γ/2})`. -/
theorem survivalGBCopula_satisfiesCondD2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ : ℝ} {m : ℝ → ℕ}
    {ω : ∀ t, Fin (m t) → ℝ} {p : ∀ t, Fin (m t) → Ω → ℝ}
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hγ0 : 0 < γ) (hγ_half : γ < 1 / 2)
    (hm : (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2)))
    (hω : ∀ᶠ t in atTop, IsCctWeights (ω t))
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t) (fun _ _ ↦ survivalGBCopula θ hθ)) :
    SatisfiesCondD2 P γ m ω p := by
  set ε : ℝ := (1 / 2 - γ) / 2
  have hε0 : 0 < ε := by dsimp only [ε]; linarith
  let δ : ℝ → ℝ := fun t ↦ t ^ (γ - 1 / 2)
  let B : ℝ → ℝ := fun t ↦ t ^ ε * ((m t : ℝ) ^ 2 / (δ t * t ^ 2))
  have hδt_lim : Tendsto (fun t : ℝ ↦ δ t * t) atTop atTop :=
    tendsto_rpow_mul_self_atTop (by linarith : 0 < (γ - 1 / 2) + 1)
  have hm_t_lim : Tendsto (fun t : ℝ ↦ (m t : ℝ) / t) atTop (𝓝 0) :=
    (tendsto_div_rpow_zero hm (by linarith : γ / 2 < 1)).congr (fun _ ↦ by rw [Real.rpow_one])
  have hm_δt_lim : Tendsto (fun t : ℝ ↦ (m t : ℝ) / (δ t * t)) atTop (𝓝 0) :=
    (tendsto_div_rpow_zero hm (by linarith : γ / 2 < (γ - 1 / 2) + 1)).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [δ]; rw [rpow_mul_self_eq ht])
  have hB_o : B =o[atTop] (fun t : ℝ ↦ 1 / t ^ (1 + γ)) := by
    obtain ⟨C, hC_pos, hC_bound⟩ := hm.exists_pos
    have hbig : B =O[atTop] (fun t : ℝ ↦ t ^ (ε - 3 / 2)) := by
      refine Asymptotics.IsBigO.of_bound (C ^ 2) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), hC_bound.bound] with t ht hmt
      have hmt' : (m t : ℝ) ≤ C * t ^ (γ / 2) := by
        rwa [Real.norm_of_nonneg (Nat.cast_nonneg _),
          Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)] at hmt
      have hsq : (m t : ℝ) ^ 2 ≤ C ^ 2 * t ^ γ := by
        have hm0 : (0 : ℝ) ≤ m t := Nat.cast_nonneg _
        have hr0 : 0 ≤ C * t ^ (γ / 2) := mul_nonneg hC_pos.le (Real.rpow_nonneg ht.le _)
        calc (m t : ℝ) ^ 2 ≤ (C * t ^ (γ / 2)) ^ 2 := sq_le_sq' (by linarith) hmt'
          _ = C ^ 2 * t ^ γ := by
              rw [mul_pow, ← Real.rpow_natCast (t ^ (γ / 2)) 2, ← Real.rpow_mul ht.le]; norm_num
      have hden : δ t * t ^ 2 = t ^ (γ + 3 / 2) := by
        dsimp only [δ]; rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]; ring_nf
      have hpow_eq : t ^ ε * (t ^ γ / t ^ (γ + 3 / 2)) = t ^ (ε - 3 / 2) := by
        rw [← Real.rpow_sub ht, ← Real.rpow_add ht]; ring_nf
      rw [Real.norm_of_nonneg (by dsimp only [B]; positivity),
        Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
      dsimp only [B]
      calc t ^ ε * ((m t : ℝ) ^ 2 / (δ t * t ^ 2))
          ≤ t ^ ε * ((C ^ 2 * t ^ γ) / t ^ (γ + 3 / 2)) := by
            rw [hden]; gcongr
        _ = C ^ 2 * t ^ (ε - 3 / 2) := by
            rw [mul_div_assoc', mul_left_comm, ← hpow_eq]; ring
    exact hbig.trans_isLittleO (isLittleO_rpow_one_div (by dsimp only [ε]; linarith))
  have hB_nn : ∀ᶠ t in atTop, 0 ≤ B t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; dsimp only [B]; positivity
  refine satisfiesCondD2_of_explicit_bound hω hC
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact Real.rpow_pos_of_pos ht _)
    ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 - γ)).congr (fun _ ↦ by congr 1; ring))
    hδt_lim hm_t_lim hm_δt_lim hB_nn hB_o ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hω, one_add_two_log_eventually_le_rpow hε0,
    hm_t_lim.eventually (Iic_mem_nhds (Real.exp_pos (-1))),
    hm_δt_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    t ht1 hωt hlog_le hu_exp hm_half i j _ ha hb ha'
  have ht : 0 < t := zero_lt_one.trans ht1
  rcases Nat.eq_zero_or_pos (m t) with hm0 | hm_pos
  · have ha0 : (⟨_, ha⟩ : unitInterval) = 0 := by ext; simp [hm0]
    have ha'0 : (⟨_, ha'⟩ : unitInterval) = 0 := by ext; simp [hm0]
    have hm_zero : ((m t : ℕ) : ℝ) = 0 := by simp [hm0]
    rw [ha0, ha'0, Copula.zero_left, Copula.zero_left]
    simp [B, hm_zero]
  · have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
    have hwi : ω t i / π ≤ 1 := div_le_one_of_le₀ ((hωt.le_one i).trans hpi1) pi_pos.le
    have hwj : ω t j / π ≤ 1 := div_le_one_of_le₀ ((hωt.le_one j).trans hpi1) pi_pos.le
    have hδ : 0 < δ t := Real.rpow_pos_of_pos ht _
    have hm1 : (1 : ℝ) ≤ m t := Nat.one_le_cast.mpr hm_pos
    obtain ⟨hq1, hq2⟩ := survivalGBCopula_majorant_le hθ ha hb ha'
      ((mul_le_of_le_one_left (by positivity) hwj).trans hm_half) ht1.le
      (div_le_div_of_nonneg_right hm1 ht.le) hu_exp
      (mul_le_of_le_one_left (by positivity) hwi)
      ((mul_le_mul hwi (div_le_div_of_nonneg_left (Nat.cast_nonneg _) ht (by nlinarith))
        (by positivity) zero_le_one).trans_eq (one_mul _))
    have hub : ((m t : ℝ) / t) * ((ω t j / π) * ((m t : ℝ) / (δ t * t))) ≤
        (m t : ℝ) ^ 2 / (δ t * t ^ 2) := by
      have h1 : (ω t j / π) * ((m t : ℝ) / (δ t * t)) ≤ (m t : ℝ) / (δ t * t) :=
        mul_le_of_le_one_left (by positivity) hwj
      have heq : ((m t : ℝ) / t) * ((m t : ℝ) / (δ t * t)) = (m t : ℝ) ^ 2 / (δ t * t ^ 2) := by
        field_simp [ht.ne', hδ.ne']
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq heq
    have hB_ge : (1 + 2 * Real.log t) * ((m t : ℝ) ^ 2 / (δ t * t ^ 2)) ≤ B t :=
      mul_le_mul_of_nonneg_right hlog_le (by positivity)
    have hlog_nn : 0 ≤ 1 + 2 * Real.log t := by have := Real.log_nonneg ht1.le; linarith
    exact ⟨hq1.trans ((mul_le_mul_of_nonneg_left hub hlog_nn).trans hB_ge),
      hq2.trans ((mul_le_mul_of_nonneg_left hub hlog_nn).trans hB_ge)⟩

/-- **Survival (Gumbel–Barnett) copula satisfies (D2)** under equal weights `ω_i = 1 / m` for
`θ ∈ [0, 1]`, `0 < γ < 1`, and `m(t) = O(t^{γ/2})`. -/
theorem survivalGBCopula_uniformWeights_satisfiesCondD2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ : ℝ} {m : ℝ → ℕ} {p : ∀ t, Fin (m t) → Ω → ℝ}
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hm_pos : ∀ᶠ t in atTop, 0 < m t)
    (hm : (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2)))
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t) (fun _ _ ↦ survivalGBCopula θ hθ)) :
    SatisfiesCondD2 P γ m (fun t ↦ uniformCctWeights (m t)) p := by
  set ε : ℝ := (1 - γ) / 4
  have hε0 : 0 < ε := by dsimp only [ε]; linarith
  let δ : ℝ → ℝ := fun t ↦ t ^ ((γ - 1) / 2)
  let B : ℝ → ℝ := fun t ↦ t ^ ε * (1 / (δ t * t ^ 2))
  have hδt_lim : Tendsto (fun t : ℝ ↦ δ t * t) atTop atTop :=
    tendsto_rpow_mul_self_atTop (by linarith : 0 < (γ - 1) / 2 + 1)
  have hm_t_lim : Tendsto (fun t : ℝ ↦ (m t : ℝ) / t) atTop (𝓝 0) :=
    (tendsto_div_rpow_zero hm (by linarith : γ / 2 < 1)).congr (fun _ ↦ by rw [Real.rpow_one])
  have hm_δt_lim : Tendsto (fun t : ℝ ↦ (m t : ℝ) / (δ t * t)) atTop (𝓝 0) :=
    (tendsto_div_rpow_zero hm (by linarith : γ / 2 < (γ - 1) / 2 + 1)).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [δ]; rw [rpow_mul_self_eq ht])
  have hB_o : B =o[atTop] (fun t : ℝ ↦ 1 / t ^ (1 + γ)) := by
    refine (isLittleO_rpow_one_div (by dsimp only [ε]; linarith :
      ε - (γ + 3) / 2 < -(1 + γ))).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hden : δ t * t ^ 2 = t ^ ((γ + 3) / 2) := by
      dsimp only [δ]; rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]; ring_nf
    dsimp only [B]; rw [hden, one_div, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]; ring_nf
  have hω : ∀ᶠ t in atTop, IsCctWeights (uniformCctWeights (m t)) := by
    filter_upwards [hm_pos] with t hmt
    have : NeZero (m t) := ⟨hmt.ne'⟩
    exact (isPosCctWeights_uniformCctWeights (m t)).isCctWeights
  have hB_nn : ∀ᶠ t in atTop, 0 ≤ B t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; dsimp only [B]; positivity
  refine satisfiesCondD2_of_explicit_bound hω hC
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; exact Real.rpow_pos_of_pos ht _)
    ((tendsto_rpow_neg_atTop (by linarith : 0 < (1 - γ) / 2)).congr (fun _ ↦ by congr 1; ring))
    hδt_lim hm_t_lim hm_δt_lim hB_nn hB_o ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hm_pos, one_add_two_log_eventually_le_rpow hε0,
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (Iic_mem_nhds (Real.exp_pos (-1))),
    (tendsto_const_nhds.div_atTop hδt_lim).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    t ht1 hmt_pos hlog_le hu_exp hb_half i j _ ha hb ha'
  have ht : 0 < t := zero_lt_one.trans ht1
  have hδ : 0 < δ t := Real.rpow_pos_of_pos ht _
  have hm_ne : ((m t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmt_pos.ne'
  have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have ha_le : (uniformCctWeights (m t) i / π) * ((m t : ℝ) / t) ≤ 1 / t := by
    simp only [uniformCctWeights_apply]; field_simp [hm_ne, pi_ne_zero, ht.ne']
    nlinarith [Real.pi_gt_three]
  have ha'_le : (uniformCctWeights (m t) i / π) * ((m t : ℝ) / ((1 + δ t) * t)) ≤ 1 / t := by
    simp only [uniformCctWeights_apply]
    field_simp [hm_ne, pi_ne_zero, ht.ne', (show 1 + δ t ≠ 0 by linarith)]
    nlinarith [Real.pi_gt_three, hδ]
  have hb_le : (uniformCctWeights (m t) j / π) * ((m t : ℝ) / (δ t * t)) ≤ 1 / (δ t * t) := by
    simp only [uniformCctWeights_apply]; field_simp [hm_ne, pi_ne_zero, hδ.ne', ht.ne']
    nlinarith [Real.pi_gt_three]
  obtain ⟨hq1, hq2⟩ := survivalGBCopula_majorant_le hθ ha hb ha' (hb_le.trans hb_half)
    ht1.le le_rfl hu_exp ha_le ha'_le
  have hub : (1 / t) * ((uniformCctWeights (m t) j / π) * ((m t : ℝ) / (δ t * t))) ≤
      1 / (δ t * t ^ 2) := by
    have heq : (1 / t) * (1 / (δ t * t)) = 1 / (δ t * t ^ 2) := by field_simp [ht.ne', hδ.ne']
    exact (mul_le_mul_of_nonneg_left hb_le (by positivity)).trans_eq heq
  have hB_ge : (1 + 2 * Real.log t) * (1 / (δ t * t ^ 2)) ≤ B t :=
    mul_le_mul_of_nonneg_right hlog_le (by positivity)
  have hlog_nn : 0 ≤ 1 + 2 * Real.log t := by have := Real.log_nonneg ht1.le; linarith
  exact ⟨hq1.trans ((mul_le_mul_of_nonneg_left hub hlog_nn).trans hB_ge),
    hq2.trans ((mul_le_mul_of_nonneg_left hub hlog_nn).trans hB_ge)⟩

/-! ### 9. Boundary Counterexamples (`README.md#formalization-notes`) -/

private lemma one_div_pi_mul_mem_Icc {x : ℝ} (hx0 : 0 < x) (hx1 : 1 / x ≤ 1) :
    1 / (π * x) ∈ Icc (0 : ℝ) 1 := by
  have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  refine ⟨by positivity, ?_⟩
  calc 1 / (π * x) ≤ 1 / x :=
        div_le_div_of_nonneg_left zero_le_one hx0 (le_mul_of_one_le_left hx0.le hpi1)
    _ ≤ 1 := hx1

/-- **Boundary failure of (D1) at `θ = 1` for the Cuadras–Augé copula**:
at `θ = 1`, `C(u, v) = min(u, v)` has `P(0 < p_0 < a_t, 0 < p_1 < b_t) = min(a_t, b_t) = 1 / (π t)`
for equal weights in dimension `m = 2`, which is not `o(1 / t)`. -/
theorem cuadrasAugeCopula_one_not_satisfiesCondD1 :
    let h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    let C := cuadrasAugeCopula 1 h1
    let p : Fin 2 → ℝ × ℝ → ℝ := fun i ↦ if i = 0 then Prod.fst else Prod.snd
    IsPosCctWeights (uniformCctWeights 2) ∧
      HasPairwiseCopulas C.measure p (fun _ _ ↦ C) ∧
      ¬ SatisfiesCondD1 C.measure (uniformCctWeights 2) p := by
  intro h1 C p
  have hswap : C.swap = C := by
    ext u v; simp [C, Copula.swap_apply, min_comm]
  have hC : HasPairwiseCopulas C.measure p (fun _ _ ↦ C) := hasPairwiseCopulas_two_of_swap_eq hswap
  refine ⟨isPosCctWeights_uniformCctWeights 2, hC, fun hD1 ↦ ?_⟩
  rw [satisfiesCondD1_iff] at hD1
  obtain ⟨δ, hδ_pos, hδ_zero, hδt, hpair⟩ := hD1
  have hij : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have ho := Asymptotics.isLittleO_iff.mp (hpair hij).1 (by positivity : (0 : ℝ) < 1 / (2 * π))
  have hev : ∀ᶠ t : ℝ in atTop, False := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hδ_pos,
      hδ_zero.eventually (Iic_mem_nhds zero_lt_one),
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hδt).eventually (Iic_mem_nhds zero_lt_one),
      ho] with t ht1 hδ hδ1 hδt1 hbd
    have ht : 0 < t := zero_lt_one.trans ht1
    have ha_eq : (uniformCctWeights 2 0 / π) * ((2 : ℕ) / t) = 1 / (π * t) := by
      simp [uniformCctWeights_apply]; field_simp [pi_ne_zero, ht.ne']
    have hb_eq : (uniformCctWeights 2 1 / π) * ((2 : ℕ) / (δ t * t)) = 1 / (π * (δ t * t)) := by
      simp [uniformCctWeights_apply]; field_simp [pi_ne_zero, hδ.ne', ht.ne']
    have ha : (uniformCctWeights 2 0 / π) * ((2 : ℕ) / t) ∈ Icc (0 : ℝ) 1 := by
      rw [ha_eq]; exact ⟨by positivity, div_le_one_of_le₀ (by nlinarith) (by positivity)⟩
    have hb : (uniformCctWeights 2 1 / π) * ((2 : ℕ) / (δ t * t)) ∈ Icc (0 : ℝ) 1 := by
      rw [hb_eq]; exact one_div_pi_mul_mem_Icc (mul_pos hδ ht) hδt1
    rw [hC.measureReal_Ioo_copula hij ha hb,
      Real.norm_of_nonneg (C.nonneg _ _), Real.norm_of_nonneg (by positivity)] at hbd
    have hval : C ⟨_, ha⟩ ⟨_, hb⟩ = 1 / (π * t) := by
      dsimp only [C]; rw [cuadrasAugeCopula_apply 1 h1]
      have hmin : min ((uniformCctWeights 2 0 / π) * ((2 : ℕ) / t))
          ((uniformCctWeights 2 1 / π) * ((2 : ℕ) / (δ t * t))) = 1 / (π * t) := by
        rw [ha_eq, hb_eq]
        exact min_eq_left (div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht.le hδ1) pi_pos.le))
      rw [hmin]; simp
    rw [hval] at hbd
    have hlt : (1 / (2 * π)) * t⁻¹ < 1 / (π * t) := by
      have : (1 / (2 * π)) * t⁻¹ = 1 / (2 * π * t) := by ring
      rw [this]
      exact div_lt_div_of_pos_left zero_lt_one (by positivity) (by nlinarith [pi_pos, ht])
    linarith
  exact hev.exists.choose_spec

/-- **Boundary failure of (D1) at `θ = 1` for the AMH copula**:
at `θ = 1`, `C(u, v) = u v / (u + v - u v)` satisfies `C(a_t, b_t) ≥ 1 / (2 π t)` for equal
weights in dimension `m = 2`, which is not `o(1 / t)`. -/
theorem amhCopula_one_not_satisfiesCondD1 :
    let h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    let C := amhCopula 1 h1
    let p : Fin 2 → ℝ × ℝ → ℝ := fun i ↦ if i = 0 then Prod.fst else Prod.snd
    IsPosCctWeights (uniformCctWeights 2) ∧
      HasPairwiseCopulas C.measure p (fun _ _ ↦ C) ∧
      ¬ SatisfiesCondD1 C.measure (uniformCctWeights 2) p := by
  intro h1 C p
  have hC : HasPairwiseCopulas C.measure p (fun _ _ ↦ C) :=
    hasPairwiseCopulas_two_of_swap_eq (swap_amhCopula 1 h1)
  refine ⟨isPosCctWeights_uniformCctWeights 2, hC, fun hD1 ↦ ?_⟩
  rw [satisfiesCondD1_iff] at hD1
  obtain ⟨δ, hδ_pos, hδ_zero, hδt, hpair⟩ := hD1
  have hij : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have ho := Asymptotics.isLittleO_iff.mp (hpair hij).1 (by positivity : (0 : ℝ) < 1 / (4 * π))
  have hev : ∀ᶠ t : ℝ in atTop, False := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hδ_pos,
      hδ_zero.eventually (Iic_mem_nhds zero_lt_one),
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hδt).eventually (Iic_mem_nhds zero_lt_one),
      ho] with t ht1 hδ hδ1 hδt1 hbd
    have ht : 0 < t := zero_lt_one.trans ht1
    have ha_eq : (uniformCctWeights 2 0 / π) * ((2 : ℕ) / t) = 1 / (π * t) := by
      simp [uniformCctWeights_apply]; field_simp [pi_ne_zero, ht.ne']
    have hb_eq : (uniformCctWeights 2 1 / π) * ((2 : ℕ) / (δ t * t)) = 1 / (π * (δ t * t)) := by
      simp [uniformCctWeights_apply]; field_simp [pi_ne_zero, hδ.ne', ht.ne']
    have ha : (uniformCctWeights 2 0 / π) * ((2 : ℕ) / t) ∈ Icc (0 : ℝ) 1 := by
      rw [ha_eq]; exact ⟨by positivity, div_le_one_of_le₀ (by nlinarith) (by positivity)⟩
    have hb : (uniformCctWeights 2 1 / π) * ((2 : ℕ) / (δ t * t)) ∈ Icc (0 : ℝ) 1 := by
      rw [hb_eq]; exact one_div_pi_mul_mem_Icc (mul_pos hδ ht) hδt1
    rw [hC.measureReal_Ioo_copula hij ha hb,
      Real.norm_of_nonneg (C.nonneg _ _), Real.norm_of_nonneg (by positivity)] at hbd
    set a := 1 / (π * t)
    set b := 1 / (π * (δ t * t))
    have ha_pos : 0 < a := by dsimp only [a]; positivity
    have hb_pos : 0 < b := by dsimp only [b]; positivity
    have ha_lt1 : a < 1 := by dsimp only [a]; rw [div_lt_one (by positivity)]; nlinarith
    have hden_pos : 0 < 1 - 1 * (1 - a) * (1 - b) := by nlinarith
    have hden_le : 1 - 1 * (1 - a) * (1 - b) ≤ a + b := by nlinarith
    have hval : 1 / (2 * π * t) ≤ C ⟨_, ha⟩ ⟨_, hb⟩ := by
      dsimp only [C]; rw [amhCopula_apply 1 h1]; dsimp only
      rw [ha_eq, hb_eq]
      have h1 : (a * b) / (a + b) ≤ (a * b) / (1 - 1 * (1 - a) * (1 - b)) :=
        div_le_div_of_nonneg_left (mul_nonneg ha_pos.le hb_pos.le) hden_pos hden_le
      have h2 : (a * b) / (a + b) = 1 / (π * (1 + δ t) * t) := by
        dsimp only [a, b]; field_simp [pi_ne_zero, ht.ne', hδ.ne', (show 1 + δ t ≠ 0 by linarith)]
        ring
      have h3 : 1 / (2 * π * t) ≤ 1 / (π * (1 + δ t) * t) := by
        have hpit : 0 ≤ π * t := by positivity
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      linarith
    have hlt : (1 / (4 * π)) * t⁻¹ < 1 / (2 * π * t) := by
      have : (1 / (4 * π)) * t⁻¹ = 1 / (4 * π * t) := by ring
      rw [this]
      exact div_lt_div_of_pos_left zero_lt_one (by positivity) (by nlinarith [pi_pos, ht])
    linarith
  exact hev.exists.choose_spec

/-- **Boundary failure of (D2) at `γ = 1` for the Cuadras–Augé copula**:
for `θ ∈ (0, 1)`, `γ = 1`, and `m(t) = ⌊t^{1/2}⌋₊` with equal weights `ω_i = 1 / m(t)`, any
pairwise Cuadras–Augé family violates `(D2)` since the bivariate lower tail scales at least as
`π^{-(2 - θ)} t^{-(2 - θ)}`, which is not `o(t^{-2})`. -/
theorem cuadrasAugeCopula_not_satisfiesCondD2_at_one {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ∀ t : ℝ, Fin ⌊t ^ (1 / 2 : ℝ)⌋₊ → Ω → ℝ}
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t)
      (fun _ _ ↦ cuadrasAugeCopula θ ⟨hθ₀.le, hθ₁.le⟩)) :
    ¬ SatisfiesCondD2 P 1 (fun t : ℝ ↦ ⌊t ^ (1 / 2 : ℝ)⌋₊)
      (fun t : ℝ ↦ uniformCctWeights ⌊t ^ (1 / 2 : ℝ)⌋₊) p := by
  intro hD2
  let hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ₀.le, hθ₁.le⟩
  rw [satisfiesCondD2_iff] at hD2
  obtain ⟨δ, hδ_pos, hδ_zero, hδt, hsup_o, _⟩ := hD2
  have hm_lim : Tendsto (fun t : ℝ ↦ ⌊t ^ (1 / 2 : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  have ho_target : (fun t : ℝ ↦ (t ^ (1 + (1 : ℝ)))⁻¹) =o[atTop]
      (fun t : ℝ ↦ π ^ (-(2 - θ)) * t ^ (-(2 - θ))) := by
    have h1 : (fun t : ℝ ↦ (t ^ (1 + (1 : ℝ)))⁻¹) =o[atTop] (fun t : ℝ ↦ t ^ (-(2 - θ))) :=
      (isLittleO_rpow_of_lt (by linarith : (-2 : ℝ) < -(2 - θ))).congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [Real.rpow_neg ht.le]; norm_num) EventuallyEq.rfl
    exact h1.const_mul_right (by positivity : π ^ (-(2 - θ)) ≠ 0)
  have ho := Asymptotics.isLittleO_iff.mp (hsup_o.trans ho_target)
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hev : ∀ᶠ t : ℝ in atTop, False := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hC, hδ_pos,
      hδ_zero.eventually (Iic_mem_nhds zero_lt_one),
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hδt).eventually (Iic_mem_nhds zero_lt_one),
      hm_lim.eventually (eventually_ge_atTop 2), ho] with
      t ht1 hCt hδ hδ1 hδt1 hm2 hbd
    have ht : 0 < t := zero_lt_one.trans ht1
    let i : Fin ⌊t ^ (1 / 2 : ℝ)⌋₊ := ⟨0, by omega⟩
    let j : Fin ⌊t ^ (1 / 2 : ℝ)⌋₊ := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
    have hm_ne : ((⌊t ^ (1 / 2 : ℝ)⌋₊ : ℕ) : ℝ) ≠ 0 := by positivity
    have ha_eq : (uniformCctWeights ⌊t ^ (1 / 2 : ℝ)⌋₊ i / π) *
        ((⌊t ^ (1 / 2 : ℝ)⌋₊ : ℝ) / t) = 1 / (π * t) := by
      simp [uniformCctWeights_apply]; field_simp [hm_ne, pi_ne_zero, ht.ne']
    have hb_eq : (uniformCctWeights ⌊t ^ (1 / 2 : ℝ)⌋₊ j / π) *
        ((⌊t ^ (1 / 2 : ℝ)⌋₊ : ℝ) / (δ t * t)) = 1 / (π * (δ t * t)) := by
      simp [uniformCctWeights_apply]; field_simp [hm_ne, pi_ne_zero, hδ.ne', ht.ne']
    have ha : (uniformCctWeights ⌊t ^ (1 / 2 : ℝ)⌋₊ i / π) *
        ((⌊t ^ (1 / 2 : ℝ)⌋₊ : ℝ) / t) ∈ Icc (0 : ℝ) 1 := by
      rw [ha_eq]; exact ⟨by positivity, div_le_one_of_le₀ (by nlinarith) (by positivity)⟩
    have hb : (uniformCctWeights ⌊t ^ (1 / 2 : ℝ)⌋₊ j / π) *
        ((⌊t ^ (1 / 2 : ℝ)⌋₊ : ℝ) / (δ t * t)) ∈ Icc (0 : ℝ) 1 := by
      rw [hb_eq]; exact one_div_pi_mul_mem_Icc (mul_pos hδ ht) hδt1
    have : IsProbabilityMeasure P :=
      (((hasPairwiseCopulas_def P _ _).mp hCt).1 i).isProbabilityMeasure
    have hsup_ge : P.real {ω | 0 < p t i ω ∧ p t i ω < 1 / (π * t) ∧
        0 < p t j ω ∧ p t j ω < 1 / (π * (δ t * t))} ≤
        sSup (Set.range fun q : {q : Fin ⌊t ^ (1 / 2 : ℝ)⌋₊ × Fin ⌊t ^ (1 / 2 : ℝ)⌋₊ //
          q.1 ≠ q.2} ↦ P.real {ω | 0 < p t q.1.1 ω ∧
            p t q.1.1 ω < (uniformCctWeights ⌊t ^ (1 / 2 : ℝ)⌋₊ q.1.1 / π) *
              ((⌊t ^ (1 / 2 : ℝ)⌋₊ : ℝ) / t) ∧
            0 < p t q.1.2 ω ∧
            p t q.1.2 ω < (uniformCctWeights ⌊t ^ (1 / 2 : ℝ)⌋₊ q.1.2 / π) *
              ((⌊t ^ (1 / 2 : ℝ)⌋₊ : ℝ) / (δ t * t))}) := by
      have hmem := le_csSup (s := Set.range fun q : {q : Fin ⌊t ^ (1 / 2 : ℝ)⌋₊ ×
          Fin ⌊t ^ (1 / 2 : ℝ)⌋₊ // q.1 ≠ q.2} ↦ P.real {ω | 0 < p t q.1.1 ω ∧
            p t q.1.1 ω < (uniformCctWeights ⌊t ^ (1 / 2 : ℝ)⌋₊ q.1.1 / π) *
              ((⌊t ^ (1 / 2 : ℝ)⌋₊ : ℝ) / t) ∧
            0 < p t q.1.2 ω ∧
            p t q.1.2 ω < (uniformCctWeights ⌊t ^ (1 / 2 : ℝ)⌋₊ q.1.2 / π) *
              ((⌊t ^ (1 / 2 : ℝ)⌋₊ : ℝ) / (δ t * t))})
        ⟨1, by rintro _ ⟨_, rfl⟩; exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
        ⟨⟨(i, j), hij⟩, rfl⟩
      simpa only [ha_eq, hb_eq] using hmem
    have hpair_val : P.real {ω | 0 < p t i ω ∧ p t i ω < 1 / (π * t) ∧
        0 < p t j ω ∧ p t j ω < 1 / (π * (δ t * t))} =
        (cuadrasAugeCopula θ hθ) ⟨_, ha⟩ ⟨_, hb⟩ := by
      have hquad := hCt.measureReal_Ioo_copula hij ha hb
      simpa only [ha_eq, hb_eq] using hquad
    have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ₁
    have hca_ge : π ^ (-(2 - θ)) * t ^ (-(2 - θ)) ≤
        (cuadrasAugeCopula θ hθ) ⟨_, ha⟩ ⟨_, hb⟩ := by
      rw [cuadrasAugeCopula_apply θ hθ]; dsimp only
      rw [ha_eq, hb_eq]
      have hmin : min (1 / (π * t)) (1 / (π * (δ t * t))) = 1 / (π * t) :=
        min_eq_left (div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht.le hδ1) pi_pos.le))
      rw [hmin, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc,
        ← Real.rpow_add_of_nonneg (by positivity) hθ₀.le h1θ0.le]
      have hexp1 : θ + (1 - θ) = 1 := by ring
      rw [hexp1, Real.rpow_one]
      have hb_ge : 1 / (π * t) ≤ 1 / (π * (δ t * t)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht.le hδ1) pi_pos.le)
      have hb_rpow : (1 / (π * t)) ^ (1 - θ) ≤ (1 / (π * (δ t * t))) ^ (1 - θ) :=
        Real.rpow_le_rpow (by positivity) hb_ge h1θ0.le
      calc π ^ (-(2 - θ)) * t ^ (-(2 - θ)) = (π * t) ^ (-(2 - θ)) := by
            rw [Real.mul_rpow pi_pos.le ht.le]
        _ = (1 / (π * t)) * (1 / (π * t)) ^ (1 - θ) := by
            rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
              ← Real.rpow_neg_one (π * t), ← Real.rpow_add (by positivity)]
            congr 1; ring
        _ ≤ (1 / (π * t)) * (1 / (π * (δ t * t))) ^ (1 - θ) :=
            mul_le_mul_of_nonneg_left hb_rpow (by positivity)
    have hpos : 0 < π ^ (-(2 - θ)) * t ^ (-(2 - θ)) := by positivity
    rw [Real.norm_of_nonneg (hpos.le.trans (hca_ge.trans (hpair_val ▸ hsup_ge))),
      Real.norm_of_nonneg hpos.le] at hbd
    linarith
  exact hev.exists.choose_spec

end Papers.arxiv_2107_06040
