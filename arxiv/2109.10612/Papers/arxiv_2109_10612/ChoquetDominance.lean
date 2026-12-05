module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Law of Large Numbers for
   Risk Measures", arXiv:2109.10612, https://arxiv.org/abs/2109.10612. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_10612.ChoquetDistortion

import Mathlib.Analysis.Convex.Continuous

/-!
# Convex Dominance Characterization of Core Scenario Sets

This module formalizes the convex dominance equivalence from Section 4 (`line 316`) of Freddy
Delbaen's *Law of Large Numbers for Risk Measures* (`arXiv:2109.10612`): a nonnegative random
variable `h` on `(Ω, P)` lies in the Schmeidler core `choquetScenarioSet P hf` if and only if
`β ∘ h ∈ L¹(P)` and `∫ ω, β (h ω) ∂P ≤ ∫ t, β (distortionDeriv f t) ∂unitProbMeasure` for every
convex function `β : [0, ∞) → ℝ` satisfying `β ∘ f' ∈ L¹(0, 1)`.

## Main declarations

* `Papers.arxiv_2109_10612.integral_comp_le_of_mem_choquetScenarioSet`
* `Papers.arxiv_2109_10612.mem_choquetScenarioSet_iff_convex_dominance`

## Source correspondence

* `main.tex`, Section 4 (`line 316`).

## Formalization notes

None.
-/

public noncomputable section

open Filter Function MeasureTheory Set Topology intervalIntegral
open scoped ENNReal NNReal

namespace Papers.arxiv_2109_10612

section ConvexDominance

private lemma monotone_convex_zero_intercept_nonincreasing {β : ℝ → ℝ}
    (hβ : ConvexOn ℝ (Ici (0 : ℝ)) β) :
    let s : ℝ → ℝ := fun x ↦ derivWithin β (Ioi x) x
    ∀ {x y : ℝ}, 0 < x → x ≤ y → β y - y * s y ≤ β x - x * s x := by
  intro s x y hx hxy
  have hx_int : x ∈ interior (Ici (0 : ℝ)) := by rw [interior_Ici]; exact hx
  have hy_int : y ∈ interior (Ici (0 : ℝ)) := by rw [interior_Ici]; exact hx.trans_le hxy
  have hs_le : s x ≤ s y := by
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    have h1 := hβ.rightDeriv_le_slope_of_mem_interior hx_int (mem_Ici.mpr (hx.trans_le hxy).le) hlt
    have h2 := hβ.slope_le_leftDeriv_of_mem_interior (mem_Ici.mpr hx.le) hy_int hlt
    have h3 := hβ.leftDeriv_le_rightDeriv_of_mem_interior hy_int
    exact h1.trans (h2.trans h3)
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  have hslope := hβ.slope_le_leftDeriv_of_mem_interior (mem_Ici.mpr hx.le) hy_int hlt
  have hlr := hβ.leftDeriv_le_rightDeriv_of_mem_interior hy_int
  have hyx_pos : 0 < y - x := sub_pos.mpr hlt
  have hdiv : (β y - β x) / (y - x) ≤ s y := by
    have hsl : slope β x y = (β y - β x) / (y - x) := slope_def_field β x y
    rw [← hsl]
    exact hslope.trans hlr
  have hmul : β y - β x ≤ s y * (y - x) := (div_le_iff₀ hyx_pos).mp hdiv
  have hxs : x * s x ≤ x * s y := mul_le_mul_of_nonneg_left hs_le hx.le
  linarith

private lemma zero_intercept_le_zero {β : ℝ → ℝ} (hβ : ConvexOn ℝ (Ici (0 : ℝ)) β)
    {x : ℝ} (hx : 0 < x) :
    β x - x * derivWithin β (Ioi x) x ≤ β 0 := by
  have hx_int : x ∈ interior (Ici (0 : ℝ)) := by rw [interior_Ici]; exact hx
  have hslope := hβ.slope_le_leftDeriv_of_mem_interior (mem_Ici.mpr le_rfl) hx_int hx
  have hlr := hβ.leftDeriv_le_rightDeriv_of_mem_interior hx_int
  have hdiv : (β x - β 0) / x ≤ derivWithin β (Ioi x) x := by
    have hsl : slope β 0 x = (β x - β 0) / x := by rw [slope_def_field, sub_zero]
    rw [← hsl]
    exact hslope.trans hlr
  linarith [(div_le_iff₀ hx).mp hdiv]

private lemma setIntegral_max_sub_le_of_mem_unit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} (hf : IsConvexDistortion f)
    {h : Ω → ℝ} (hh : h ∈ (choquetScenarioSet P hf).densities)
    (a b : ℝ) (ha : 0 ≤ a) :
    Integrable (fun ω ↦ max (a * h ω + b) 0) P ∧
    Integrable (fun t ↦ max (a * distortionDeriv f t + b) 0) unitProbMeasure ∧
    ∫ ω, max (a * h ω + b) 0 ∂P ≤
      ∫ t, max (a * distortionDeriv f t + b) 0 ∂unitProbMeasure := by
  have hh_int : Integrable h P := (choquetScenarioSet P hf).mem_L1 h hh
  have hint_h : Integrable (fun ω ↦ max (a * h ω + b) 0) P :=
    ((hh_int.const_mul a).add (integrable_const b)).sup (integrable_zero Ω ℝ P)
  have hint_f : Integrable (fun t ↦ max (a * distortionDeriv f t + b) 0) unitProbMeasure :=
    ((hf.integrable_distortionDeriv_unit.const_mul a).add (integrable_const b)).sup
      (integrable_zero ℝ ℝ unitProbMeasure)
  refine ⟨hint_h, hint_f, ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul, zero_add]
    rw [MeasureTheory.integral_const, MeasureTheory.integral_const,
      smul_eq_mul, smul_eq_mul, probReal_univ, probReal_univ]
  · have hEq_h : (fun ω ↦ max (a * h ω + b) 0) = fun ω ↦ a * max (h ω - (-b / a)) 0 := by
      ext ω
      symm
      rw [mul_max_of_nonneg _ _ ha_pos.le, mul_zero]
      congr 1; field_simp [ha_pos.ne']; ring
    have hEq_f : (fun t ↦ max (a * distortionDeriv f t + b) 0) =
        fun t ↦ a * max (distortionDeriv f t - (-b / a)) 0 := by
      ext t
      symm
      rw [mul_max_of_nonneg _ _ ha_pos.le, mul_zero]
      congr 1; field_simp [ha_pos.ne']; ring
    rw [hEq_h, hEq_f, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_max_sub_le_of_mem_choquetScenarioSet hf hh (-b / a)) ha_pos.le

/-- Forward convex dominance inequality: if `h ∈ choquetScenarioSet P hf` and `β : ℝ → ℝ` is
convex on `[0, ∞)` with `β ∘ f' ∈ L¹(0, 1)`, then `β ∘ h ∈ L¹(P)` and
$\mathbb{E}[\beta(h)] \le \int_0^1 \beta(f'(t))\,dt$. -/
theorem integral_comp_le_of_mem_choquetScenarioSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} (hf : IsConvexDistortion f)
    {h : Ω → ℝ} (hh : h ∈ (choquetScenarioSet P hf).densities)
    {β : ℝ → ℝ} (hβ : ConvexOn ℝ (Ici (0 : ℝ)) β)
    (hβ_f : Integrable (fun t ↦ β (distortionDeriv f t)) unitProbMeasure) :
    Integrable (fun ω ↦ β (h ω)) P ∧
      ∫ ω, β (h ω) ∂P ≤ ∫ t, β (distortionDeriv f t) ∂unitProbMeasure := by
  have hh_int : Integrable h P := (choquetScenarioSet P hf).mem_L1 h hh
  let h' : Ω → ℝ := hh_int.1.mk h
  have hh'_m : Measurable h' := hh_int.1.stronglyMeasurable_mk.measurable
  have hh'_ae : h =ᵐ[P] h' := hh_int.1.ae_eq_mk
  have hh' : h' ∈ (choquetScenarioSet P hf).densities :=
    (choquetScenarioSet P hf).mem_of_ae_eq hh hh'_ae
  -- Enforce `hpos ω ≥ 0` everywhere on `Ω` by replacing negative null values with `0`
  let hpos : Ω → ℝ := fun ω ↦ max (h' ω) 0
  have hhpos_m : Measurable hpos := hh'_m.max measurable_const
  have hhpos_ae : h' =ᵐ[P] hpos := by
    filter_upwards [(choquetScenarioSet P hf).nonneg h' hh'] with ω h0
    change 0 ≤ h' ω at h0
    dsimp only [hpos]
    exact (max_eq_left h0).symm
  have hhpos : hpos ∈ (choquetScenarioSet P hf).densities :=
    (choquetScenarioSet P hf).mem_of_ae_eq hh' hhpos_ae
  have hhpos_nn : ∀ ω, 0 ≤ hpos ω := fun ω ↦ le_max_right _ _
  obtain ⟨hhpos_int, hhpos_one, hhpos_core⟩ :=
    (mem_choquetScenarioSet_iff_without_nonneg P hf).mp hhpos
  -- Right-derivative slope and supporting tangent lines on `(0, ∞)`
  let s : ℝ → ℝ := fun x ↦ derivWithin β (Ioi x) x
  let ell : ℝ → ℝ → ℝ := fun x t ↦ β x + s x * (t - x)
  have hs_mono : MonotoneOn s (Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    have hx_int : x ∈ interior (Ici (0 : ℝ)) := by rw [interior_Ici]; exact hx
    have hy_int : y ∈ interior (Ici (0 : ℝ)) := by rw [interior_Ici]; exact hy
    have h1 := hβ.rightDeriv_le_slope_of_mem_interior hx_int (mem_Ici.mpr hy.le) hlt
    have h2 := hβ.slope_le_leftDeriv_of_mem_interior (mem_Ici.mpr hx.le) hy_int hlt
    have h3 := hβ.leftDeriv_le_rightDeriv_of_mem_interior hy_int
    exact h1.trans (h2.trans h3)
  have hell_le : ∀ {x t : ℝ}, 0 < x → 0 ≤ t → ell x t ≤ β t := by
    intro x t hx ht
    have hx_int : x ∈ interior (Ici (0 : ℝ)) := by rw [interior_Ici]; exact hx
    rcases lt_trichotomy t x with htx | rfl | hxt
    · have hslope := hβ.slope_le_leftDeriv_of_mem_interior (mem_Ici.mpr ht) hx_int htx
      have hlr := hβ.leftDeriv_le_rightDeriv_of_mem_interior hx_int
      have hpos : 0 < x - t := sub_pos.mpr htx
      have hdiv : (β x - β t) / (x - t) ≤ s x := by
        have hsl : slope β t x = (β x - β t) / (x - t) := slope_def_field β t x
        rw [← hsl]
        exact hslope.trans hlr
      have hmul : β x - β t ≤ s x * (x - t) := (div_le_iff₀ hpos).mp hdiv
      dsimp only [ell]; linarith
    · dsimp only [ell]; linarith
    · have hslope := hβ.rightDeriv_le_slope_of_mem_interior hx_int (mem_Ici.mpr ht) hxt
      have hpos : 0 < t - x := sub_pos.mpr hxt
      have hdiv : s x ≤ (β t - β x) / (t - x) := by
        have hsl : slope β x t = (β t - β x) / (t - x) := slope_def_field β x t
        rwa [← hsl]
      have hmul : s x * (t - x) ≤ β t - β x := (le_div_iff₀ hpos).mp hdiv
      dsimp only [ell]; linarith
  -- Finite upper envelope of tangent lines at strictly increasing points `0 < x₀ < ... < xₙ`:
  -- prove integrability, top-segment coincidence, and Choquet dominance by induction on `n`.
  have hgrid_step : ∀ (n : ℕ) (x : Fin (n + 1) → ℝ),
      (∀ k, 0 < x k) → StrictMono x →
      let α : ℝ → ℝ := fun t ↦ ⨆ k : Fin (n + 1), ell (x k) t
      (∀ t, x (Fin.last n) ≤ t → α t = ell (x (Fin.last n)) t) ∧
      Integrable (fun ω ↦ α (hpos ω)) P ∧
      Integrable (fun t ↦ α (distortionDeriv f t)) unitProbMeasure ∧
      ∫ ω, α (hpos ω) ∂P ≤ ∫ t, α (distortionDeriv f t) ∂unitProbMeasure := by
    intro n
    induction n with
    | zero =>
      intro x hx_pos _
      dsimp only
      have hsup_eq : ∀ t : ℝ, (⨆ k : Fin 1, ell (x k) t) = ell (x 0) t := fun _ ↦ ciSup_unique
      simp_rw [hsup_eq]
      have hconst_h : Integrable (fun ω ↦ (β (x 0) - s (x 0) * x 0) + s (x 0) * hpos ω) P :=
        (integrable_const _).add (hhpos_int.const_mul _)
      have hconst_f : Integrable
          (fun t ↦ (β (x 0) - s (x 0) * x 0) + s (x 0) * distortionDeriv f t) unitProbMeasure :=
        (integrable_const _).add (hf.integrable_distortionDeriv_unit.const_mul _)
      have hell_eq_h : (fun ω ↦ ell (x 0) (hpos ω)) =
          fun ω ↦ (β (x 0) - s (x 0) * x 0) + s (x 0) * hpos ω := by
        ext ω; dsimp only [ell]; ring
      have hell_eq_f : (fun t ↦ ell (x 0) (distortionDeriv f t)) =
          fun t ↦ (β (x 0) - s (x 0) * x 0) + s (x 0) * distortionDeriv f t := by
        ext t; dsimp only [ell]; ring
      refine ⟨fun _ _ ↦ rfl, by rwa [hell_eq_h], by rwa [hell_eq_f], ?_⟩
      rw [hell_eq_h, hell_eq_f, integral_add (integrable_const _) (hhpos_int.const_mul _),
        integral_add (integrable_const _) (hf.integrable_distortionDeriv_unit.const_mul _),
        MeasureTheory.integral_const, MeasureTheory.integral_const,
        smul_eq_mul, smul_eq_mul, probReal_univ, probReal_univ,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        hhpos_one, hf.integral_distortionDeriv_unit]
    | succ m ih =>
      intro x hx_pos hx_mono
      dsimp only
      let x₀ : Fin (m + 1) → ℝ := fun k ↦ x k.castSucc
      have hx₀_pos : ∀ k, 0 < x₀ k := fun k ↦ hx_pos k.castSucc
      have hx₀_mono : StrictMono x₀ := fun a b hab ↦ hx_mono (Fin.castSucc_lt_castSucc_iff.mpr hab)
      obtain ⟨ih_top, ih_h_int, ih_f_int, ih_le⟩ := ih x₀ hx₀_pos hx₀_mono
      let α₀ : ℝ → ℝ := fun t ↦ ⨆ k : Fin (m + 1), ell (x₀ k) t
      let xm : ℝ := x (Fin.last m).castSucc
      let xm1 : ℝ := x (Fin.last (m + 1))
      have hxm_lt : xm < xm1 := hx_mono (Fin.castSucc_lt_last (Fin.last m))
      have hxm_pos : 0 < xm := hx_pos _
      have hs_ge : s xm ≤ s xm1 := hs_mono hxm_pos (hxm_pos.trans hxm_lt) hxm_lt.le
      have hsup_split : ∀ t : ℝ, (⨆ k : Fin (m + 2), ell (x k) t) = max (α₀ t) (ell xm1 t) := by
        intro t
        refine le_antisymm ?_ ?_
        · refine ciSup_le fun k ↦ ?_
          refine Fin.lastCases (le_max_right _ _) (fun j ↦ ?_) k
          exact (le_ciSup (Finite.bddAbove_range (fun j : Fin (m + 1) ↦ ell (x₀ j) t)) j).trans
            (le_max_left _ _)
        · refine max_le (ciSup_le fun j ↦ ?_) ?_
          · exact le_ciSup (Finite.bddAbove_range (fun k : Fin (m + 2) ↦ ell (x k) t)) j.castSucc
          · exact le_ciSup (Finite.bddAbove_range (fun k : Fin (m + 2) ↦ ell (x k) t))
              (Fin.last (m + 1))
      -- At `t ≤ xm`, `ell xm1 t ≤ ell xm t ≤ α₀ t`; at `xm ≤ t`, `α₀ t = ell xm t`.
      have hcomp_le : ∀ t : ℝ, t ≤ xm → ell xm1 t ≤ ell xm t := by
        intro t htm
        have hval : ell xm1 xm ≤ ell xm xm := by
          have h1 := hell_le (hxm_pos.trans hxm_lt) hxm_pos.le (x := xm1) (t := xm)
          have h2 : ell xm xm = β xm := by dsimp only [ell]; ring
          exact h1.trans_eq h2.symm
        dsimp only [ell] at hval ⊢
        nlinarith [sub_nonpos.mpr htm]
      have hα_decomp : ∀ t : ℝ,
          max (α₀ t) (ell xm1 t) = α₀ t + max ((s xm1 - s xm) * t +
            ((β xm1 - s xm1 * xm1) - (β xm - s xm * xm))) 0 := by
        intro t
        have hlin : (s xm1 - s xm) * t + ((β xm1 - s xm1 * xm1) - (β xm - s xm * xm)) =
            ell xm1 t - ell xm t := by
          dsimp only [ell]; ring
        rw [hlin]
        rcases le_or_gt t xm with htm | hmt
        · have h1 := hcomp_le t htm
          have h2 : ell xm t ≤ α₀ t :=
            le_ciSup (Finite.bddAbove_range (fun k : Fin (m + 1) ↦ ell (x₀ k) t)) (Fin.last m)
          have h3 : ell xm1 t - ell xm t ≤ 0 := sub_nonpos.mpr h1
          rw [max_eq_left (h1.trans h2), max_eq_right h3, add_zero]
        · have htop : α₀ t = ell xm t := ih_top t hmt.le
          rw [htop]
          rcases le_or_gt (ell xm1 t) (ell xm t) with hle | hlt
          · rw [max_eq_left hle, max_eq_right (sub_nonpos.mpr hle), add_zero]
          · rw [max_eq_right hlt.le, max_eq_left (sub_nonneg.mpr hlt.le)]
            ring
      have hα_top : ∀ t : ℝ, xm1 ≤ t → max (α₀ t) (ell xm1 t) = ell xm1 t := by
        intro t ht
        have htop : α₀ t = ell xm t := ih_top t (hxm_lt.le.trans ht)
        have hval : ell xm xm1 ≤ ell xm1 xm1 := by
          have h1 := hell_le hxm_pos (hxm_pos.trans hxm_lt).le (x := xm) (t := xm1)
          have h2 : ell xm1 xm1 = β xm1 := by dsimp only [ell]; ring
          exact h1.trans_eq h2.symm
        have hcomp_ge : ell xm t ≤ ell xm1 t := by
          dsimp only [ell] at hval ⊢
          nlinarith [sub_nonneg.mpr ht]
        rw [htop, max_eq_right hcomp_ge]
      let a := s xm1 - s xm
      let b := (β xm1 - s xm1 * xm1) - (β xm - s xm * xm)
      obtain ⟨hint_pos_h, hint_pos_f, hpos_le⟩ :=
        setIntegral_max_sub_le_of_mem_unit hf hhpos a b (sub_nonneg.mpr hs_ge)
      have hfull_h : (fun ω ↦ ⨆ k : Fin (m + 2), ell (x k) (hpos ω)) =
          fun ω ↦ α₀ (hpos ω) + max (a * hpos ω + b) 0 := by
        ext ω; rw [hsup_split, hα_decomp]
      have hfull_f : (fun t ↦ ⨆ k : Fin (m + 2), ell (x k) (distortionDeriv f t)) =
          fun t ↦ α₀ (distortionDeriv f t) + max (a * distortionDeriv f t + b) 0 := by
        ext t; rw [hsup_split, hα_decomp]
      refine ⟨fun t ht ↦ ?_, ?_, ?_, ?_⟩
      · rw [hsup_split]; exact hα_top t ht
      · rw [hfull_h]; exact ih_h_int.add hint_pos_h
      · rw [hfull_f]; exact ih_f_int.add hint_pos_f
      · rw [hfull_h, hfull_f, integral_add ih_h_int hint_pos_h,
          integral_add ih_f_int hint_pos_f]
        exact add_le_add ih_le hpos_le
  -- Dyadic grids `G n` of `(0, ∞)` of length `N_n = (n + 1) * 2^(n + 1)`:
  -- `x_n k = (k + 1) / 2^(n + 1)` for `k : Fin ((n + 1) * 2^(n + 1))`.
  let len : ℕ → ℕ := fun n ↦ (n + 1) * 2 ^ (n + 1)
  have hlen_pos : ∀ n, 0 < len n := fun n ↦ Nat.mul_pos (Nat.succ_pos n) (by positivity)
  let grid : ∀ n : ℕ, Fin (len n) → ℝ := fun n k ↦ ((k.1 : ℝ) + 1) / (2 : ℝ) ^ (n + 1)
  have hgrid_pos : ∀ n k, 0 < grid n k := fun n k ↦ by dsimp only [grid]; positivity
  have hgrid_mono : ∀ n, StrictMono (grid n) := by
    intro n a b hab
    dsimp only [grid]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    exact_mod_cast Nat.add_lt_add_right hab 1
  let env : ℕ → ℝ → ℝ := fun n t ↦ ⨆ k : Fin (len n), ell (grid n k) t
  -- Compare `env n t` vs `env (n + 1) t`: every point of `grid n` lies in `grid (n + 1)`.
  have hgrid_sub : ∀ (n : ℕ) (k : Fin (len n)), ∃ k' : Fin (len (n + 1)),
      grid n k = grid (n + 1) k' := by
    intro n k
    have hk' : 2 * k.1 + 1 < len (n + 1) := by
      let m : ℕ := k.1
      have hm : m < (n + 1) * 2 ^ (n + 1) := k.2
      change 2 * m + 1 < (n + 1 + 1) * (2 ^ (n + 1) * 2)
      nlinarith [hm, Nat.one_le_pow (n + 1) 2 (by norm_num)]
    refine ⟨⟨2 * k.1 + 1, hk'⟩, ?_⟩
    dsimp only [grid]
    push_cast
    rw [pow_succ]
    ring
  have henv_mono : ∀ n t, env n t ≤ env (n + 1) t := by
    intro n t
    refine ciSup_le fun k ↦ ?_
    obtain ⟨k', hk'⟩ := hgrid_sub n k
    rw [hk']
    exact le_ciSup (Finite.bddAbove_range (fun j : Fin (len (n + 1)) ↦ ell (grid (n + 1) j) t)) k'
  have henv_le_β : ∀ n (t : ℝ), 0 ≤ t → env n t ≤ β t := fun n t ht ↦
    ciSup_le fun k ↦ hell_le (hgrid_pos n k) ht
  -- Lower baseline tangent line `ell 1`: integrable on `hpos` and `f'`.
  have hint_ell1_h : Integrable (fun ω ↦ ell 1 (hpos ω)) P := by
    have heq : (fun ω ↦ ell 1 (hpos ω)) = fun ω ↦ (β 1 - s 1 * 1) + s 1 * hpos ω := by
      ext ω; dsimp only [ell]; ring
    rw [heq]
    exact (integrable_const _).add (hhpos_int.const_mul _)
  have hint_ell1_f : Integrable (fun t ↦ ell 1 (distortionDeriv f t)) unitProbMeasure := by
    have heq : (fun t ↦ ell 1 (distortionDeriv f t)) =
        fun t ↦ (β 1 - s 1 * 1) + s 1 * distortionDeriv f t := by
      ext t; dsimp only [ell]; ring
    rw [heq]
    exact (integrable_const _).add (hf.integrable_distortionDeriv_unit.const_mul _)
  have hell1_le_env : ∀ n t, ell 1 t ≤ env n t := by
    intro n t
    have hk_lt : 2 ^ (n + 1) - 1 < len n := by
      dsimp only [len]
      have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ (n + 1) ≤ (n + 1) * 2 ^ (n + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
      omega
    let k1 : Fin (len n) := ⟨2 ^ (n + 1) - 1, hk_lt⟩
    have hgrid_eq : grid n k1 = 1 := by
      dsimp only [grid, k1]
      have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat]
      have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      field_simp [h2]; ring
    rw [← hgrid_eq]
    exact le_ciSup (Finite.bddAbove_range (fun j : Fin (len n) ↦ ell (grid n j) t)) k1
  -- Pointwise convergence of `env n t` to `β t` for `t > 0` and to `L₀` at `t = 0`
  have henv_tend_pos : ∀ {t : ℝ}, 0 < t → Tendsto (fun n ↦ env n t) atTop (𝓝 (β t)) := by
    intro t ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
      (Eventually.of_forall fun _ ↦ le_rfl) (Eventually.of_forall fun n ↦ henv_le_β n t ht.le)
    have hcont_β : ContinuousAt β t :=
      (ConvexOn.continuousOn isOpen_Ioi
        (hβ.subset Ioi_subset_Ici_self (convex_Ioi (0 : ℝ)))).continuousAt (Ioi_mem_nhds ht)
    let M : ℝ := max |s (t / 2)| |s (t + 1)|
    have hM_bound : ∀ {x : ℝ}, t / 2 ≤ x → x ≤ t + 1 → |s x| ≤ M := by
      intro x hx1 hx2
      have h1 : s (t / 2) ≤ s x := hs_mono (half_pos ht) (lt_of_lt_of_le (half_pos ht) hx1) hx1
      have h2 : s x ≤ s (t + 1) :=
        hs_mono (lt_of_lt_of_le (half_pos ht) hx1) (lt_add_of_pos_of_le ht zero_le_one) hx2
      have hmax1 : |s (t / 2)| ≤ M := le_max_left _ _
      have h1' : -M ≤ s (t / 2) := (abs_le.mp hmax1).1
      have h2' : s (t + 1) ≤ M := (abs_le.mp (le_max_right _ _)).2
      rw [abs_le]
      exact ⟨h1'.trans h1, h2.trans h2'⟩
    have hstep_seq : ∀ᶠ n : ℕ in atTop,
        ∃ k : Fin (len n), |grid n k - t| ≤ 1 / (2 : ℝ) ^ (n + 1) ∧
          t / 2 ≤ grid n k ∧ grid n k ≤ t + 1 := by
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (t + 1)
      obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos ht)
      rw [eventually_atTop]
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have h2_ge : (n + 1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        have h1 : n + 1 ≤ 2 ^ (n + 1) := Nat.lt_pow_self (by norm_num : 1 < 2) |>.le
        exact_mod_cast h1
      have hinv_lt : 1 / (2 : ℝ) ^ (n + 1) < t / 2 := by
        have h1 : (N₂ : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) := by
          have : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
          have : (N₂ : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right this 1
          exact this.trans h2_ge
        exact (one_div_le_one_div_of_le (by positivity) h1).trans_lt hN₂
      have ht_ge1 : (1 : ℝ) / (2 : ℝ) ^ (n + 1) < t := by linarith
      have hfloor_pos : 1 ≤ Nat.floor (t * (2 : ℝ) ^ (n + 1)) := by
        rw [Nat.one_le_floor_iff]
        rw [div_lt_iff₀ (by positivity)] at ht_ge1
        linarith
      let m_nat : ℕ := Nat.floor (t * (2 : ℝ) ^ (n + 1)) - 1
      have hm_lt_len : m_nat < len n := by
        have hfl : (Nat.floor (t * (2 : ℝ) ^ (n + 1)) : ℝ) ≤ t * (2 : ℝ) ^ (n + 1) :=
          Nat.floor_le (by positivity)
        have hN1_lt : t ≤ (n : ℝ) := by
          have : (N₁ : ℝ) ≤ n := by exact_mod_cast (le_max_left N₁ N₂).trans hn
          linarith
        have hlt_real : (m_nat : ℝ) < ((len n : ℕ) : ℝ) := by
          dsimp only [len, m_nat]
          rw [Nat.cast_sub hfloor_pos]
          push_cast
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (n + 1) from by positivity]
        exact Nat.cast_lt.mp hlt_real
      have h1 : (Nat.floor (t * (2 : ℝ) ^ (n + 1)) : ℝ) ≤ t * (2 : ℝ) ^ (n + 1) :=
        Nat.floor_le (by positivity)
      have h2 : t * (2 : ℝ) ^ (n + 1) < (Nat.floor (t * (2 : ℝ) ^ (n + 1)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hden : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      refine ⟨⟨m_nat, hm_lt_len⟩, ?_, ?_, ?_⟩
      · dsimp only [grid, m_nat]
        rw [Nat.cast_sub hfloor_pos, Nat.cast_one, sub_add_cancel, abs_le]
        constructor
        · rw [neg_le_sub_iff_le_add]
          have hdiv : t ≤ ((Nat.floor (t * (2 : ℝ) ^ (n + 1)) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) := by
            rw [le_div_iff₀ hden]; linarith
          have hsplit : ((Nat.floor (t * (2 : ℝ) ^ (n + 1)) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) =
              (Nat.floor (t * (2 : ℝ) ^ (n + 1)) : ℝ) / (2 : ℝ) ^ (n + 1) +
                1 / (2 : ℝ) ^ (n + 1) := by ring
          linarith
        · rw [sub_le_iff_le_add]
          have hdiv : (Nat.floor (t * (2 : ℝ) ^ (n + 1)) : ℝ) / (2 : ℝ) ^ (n + 1) ≤ t := by
            rw [div_le_iff₀ hden]; linarith
          have hpos_inv : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (n + 1) := by positivity
          linarith
      · dsimp only [grid, m_nat]
        rw [Nat.cast_sub hfloor_pos, Nat.cast_one, sub_add_cancel, le_div_iff₀ hden]
        have hinv' : 1 < (t / 2) * (2 : ℝ) ^ (n + 1) := by
          rw [div_lt_iff₀ hden] at hinv_lt; linarith
        nlinarith
      · dsimp only [grid, m_nat]
        rw [Nat.cast_sub hfloor_pos, Nat.cast_one, sub_add_cancel, div_le_iff₀ hden]
        nlinarith [hden]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_β (ε / 2) (half_pos hε)
    have hpow_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
          (tendsto_add_atTop_nat 1))
    have hM_nn : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hstep_seq
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (hpow_tend.eventually (gt_mem_nhds hδ_pos))
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
      (hpow_tend.eventually (gt_mem_nhds (div_pos (half_pos hε) (by linarith : 0 < M + 1))))
    refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
    obtain ⟨k, hk_dist, hk_lb, hk_ub⟩ := hN₁ n ((le_max_left _ _).trans hn)
    have h1 := hN₂ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
    have h2 := hN₃ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
    have hdist_x : dist (grid n k) t < δ := by
      rw [Real.dist_eq]; exact hk_dist.trans_lt h1
    have hβ_close : |β (grid n k) - β t| < ε / 2 := by
      simpa [Real.dist_eq] using hδ hdist_x
    have hs_close : |s (grid n k) * (t - grid n k)| < ε / 2 := by
      rw [abs_mul, abs_sub_comm]
      calc |s (grid n k)| * |grid n k - t|
          ≤ M * (1 / (2 : ℝ) ^ (n + 1)) :=
            mul_le_mul (hM_bound hk_lb hk_ub) hk_dist (abs_nonneg _) hM_nn
        _ ≤ (M + 1) * (1 / (2 : ℝ) ^ (n + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ < ε / 2 := by
            have := (lt_div_iff₀ (by linarith : 0 < M + 1)).mp h2
            linarith
    have hle_env : ell (grid n k) t ≤ env n t :=
      le_ciSup (Finite.bddAbove_range (fun j : Fin (len n) ↦ ell (grid n j) t)) k
    have hell_lb : β t - ε < ell (grid n k) t := by
      dsimp only [ell]
      have h1' := (abs_lt.mp hβ_close).1
      have h2' := (abs_lt.mp hs_close).1
      linarith
    have hlt_left : β t - ε < env n t := hell_lb.trans_le hle_env
    have hle_right : env n t ≤ β t := henv_le_β n t ht.le
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  -- Analyze `t = 0`: `env n 0` is increasing and bounded by `β 0`, converging to
  -- `L₀ := ⨆ n, env n 0`.
  have henv_zero_bdd : BddAbove (range fun n : ℕ ↦ env n 0) :=
    ⟨β 0, by rintro _ ⟨n, rfl⟩; exact henv_le_β n 0 le_rfl⟩
  let L₀ : ℝ := ⨆ n : ℕ, env n 0
  have hL₀_le : L₀ ≤ β 0 := ciSup_le fun n ↦ henv_le_β n 0 le_rfl
  have henv_zero_tend : Tendsto (fun n ↦ env n 0) atTop (𝓝 L₀) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ henv_mono n 0) henv_zero_bdd
  -- Compare `P {ω | hpos ω = 0}` with `unitProbMeasure {t | distortionDeriv f t = 0}`
  have hzero_mass_le : P.real {ω | hpos ω = 0} ≤
      unitProbMeasure.real {t | distortionDeriv f t = 0} := by
    let Z : Set Ω := {ω | hpos ω = 0}
    have hZ_m : MeasurableSet Z := measurableSet_eq_fun hhpos_m measurable_const
    have hfZ : f (P.real Z) = 0 := by
      have hle1 : f (P.real Z) ≤ ∫ ω in Z, hpos ω ∂P := hhpos_core Z hZ_m
      have hint0 : ∫ ω in Z, hpos ω ∂P = 0 := by
        calc ∫ ω in Z, hpos ω ∂P = ∫ _ in Z, (0 : ℝ) ∂P :=
              setIntegral_congr_fun hZ_m fun _ hω ↦ hω
          _ = 0 := MeasureTheory.integral_zero _ _
      rw [hint0] at hle1
      exact le_antisymm hle1 (hf.nonneg_on_Icc ⟨measureReal_nonneg, measureReal_le_one⟩)
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := P) (s := Z)) with hZ0 | hZ_pos
    · rw [← hZ0]; exact measureReal_nonneg
    · have hpt_f' : ∀ t ∈ Ioo (0 : ℝ) (P.real Z), distortionDeriv f t = 0 := by
        intro t ht
        have hf'_int : IntegrableOn (distortionDeriv f) (Ioo (0 : ℝ) (P.real Z)) volume := by
          have hu : IntegrableOn (distortionDeriv f) (Ioo (0 : ℝ) 1) volume := by
            have h1 := hf.integrable_distortionDeriv_unit
            rw [unitProbMeasure_def] at h1
            exact h1
          exact hu.mono_set (Ioo_subset_Ioo_right measureReal_le_one)
        have hf'_Ioo : ∫ x in Ioo (0 : ℝ) (P.real Z), distortionDeriv f x = 0 := by
          have hint_ivl : IntervalIntegrable (distortionDeriv f) volume 0 (P.real Z) := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le measureReal_nonneg,
              integrableOn_Ioc_iff_integrableOn_Ioo]
            exact hf'_int
          rw [← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le measureReal_nonneg,
            hf.integral_distortionDeriv_eq ⟨measureReal_nonneg, measureReal_le_one⟩, hfZ]
        have hae0 : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) (P.real Z))),
            distortionDeriv f x = 0 :=
          (integral_eq_zero_iff_of_nonneg_ae
            (Eventually.of_forall fun x ↦ hf.distortionDeriv_nonneg x) hf'_int).mp hf'_Ioo
        rcases eq_or_lt_of_le (hf.distortionDeriv_nonneg t) with h0 | hpos
        · exact h0.symm
        · have hsub : Ioo t (P.real Z) ⊆ Ioo (0 : ℝ) (P.real Z) := Ioo_subset_Ioo_left ht.1.le
          have hvol_pos : (0 : ℝ≥0∞) < volume (Ioo t (P.real Z)) := by
            rw [Real.volume_Ioo, ENNReal.ofReal_pos]; exact sub_pos.mpr ht.2
          have hae_sub : ∀ᵐ x ∂(volume.restrict (Ioo t (P.real Z))),
              distortionDeriv f x = 0 :=
            ae_restrict_of_ae_restrict_of_subset hsub hae0
          have hfreq : ∃ x ∈ Ioo t (P.real Z), distortionDeriv f x = 0 := by
            by_contra hnone
            push Not at hnone
            have hmem : ∀ᵐ x ∂(volume.restrict (Ioo t (P.real Z))),
                x ∈ Ioo t (P.real Z) := ae_restrict_mem measurableSet_Ioo
            have hfalse : ∀ᵐ _ ∂(volume.restrict (Ioo t (P.real Z))), False := by
              filter_upwards [hae_sub, hmem] with x hx0 hxm
              exact hnone x hxm hx0
            have h0 : volume (Ioo t (P.real Z)) = 0 := by
              have h1 : (volume.restrict (Ioo t (P.real Z))) univ = 0 := by
                simpa using ae_iff.mp hfalse
              rwa [Measure.restrict_apply_univ] at h1
            exact hvol_pos.ne' h0
          obtain ⟨x, hx, hx0⟩ := hfreq
          have hle := hf.monotoneOn_distortionDeriv ⟨ht.1, ht.2.trans_le measureReal_le_one⟩
            ⟨ht.1.trans hx.1, hx.2.trans_le measureReal_le_one⟩ hx.1.le
          linarith
      have hsub : Ioo (0 : ℝ) (P.real Z) ⊆ {t | distortionDeriv f t = 0} ∩ Ioo (0 : ℝ) 1 := by
        intro t ht
        exact ⟨hpt_f' t ht, ⟨ht.1, ht.2.trans_le measureReal_le_one⟩⟩
      have hmeas_zf : MeasurableSet {t | distortionDeriv f t = 0} :=
        measurableSet_eq_fun hf.measurable_distortionDeriv measurable_const
      rw [unitProbMeasure_def, Measure.real, Measure.real, Measure.restrict_apply hmeas_zf]
      have hle_meas : volume (Ioo (0 : ℝ) (P.real Z)) ≤
          volume ({t | distortionDeriv f t = 0} ∩ Ioo (0 : ℝ) 1) := measure_mono hsub
      have hfin : volume ({t | distortionDeriv f t = 0} ∩ Ioo (0 : ℝ) 1) ≠ ⊤ := by
        refine ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) ?_)
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top
      have htoReal := ENNReal.toReal_mono hfin hle_meas
      rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal measureReal_nonneg] at htoReal
      exact htoReal
  let β₀ : ℝ → ℝ := fun t ↦ if t = 0 then L₀ else β t
  have hβ₀_eq : ∀ t : ℝ, β t = β₀ t + (β 0 - L₀) * ({(0 : ℝ)} : Set ℝ).indicator 1 t := by
    intro t
    by_cases ht : t = 0
    · subst ht; simp [β₀]
    · simp [β₀, ht, indicator_of_notMem]
  have hβ₀_f_int : Integrable (fun t ↦ β₀ (distortionDeriv f t)) unitProbMeasure := by
    let Zf : Set ℝ := {t | distortionDeriv f t = 0}
    have hZf_m : MeasurableSet Zf :=
      measurableSet_eq_fun hf.measurable_distortionDeriv measurable_const
    have hind_int : Integrable (fun t ↦ (β 0 - L₀) * Zf.indicator (fun _ ↦ (1 : ℝ)) t)
        unitProbMeasure :=
      ((integrable_const (1 : ℝ)).indicator hZf_m).const_mul (β 0 - L₀)
    have heq : (fun t ↦ β₀ (distortionDeriv f t)) =
        fun t ↦ β (distortionDeriv f t) - (β 0 - L₀) * Zf.indicator (fun _ ↦ (1 : ℝ)) t := by
      ext t
      have h1 := hβ₀_eq (distortionDeriv f t)
      have h2 : ({(0 : ℝ)} : Set ℝ).indicator 1 (distortionDeriv f t) =
          Zf.indicator (fun _ ↦ (1 : ℝ)) t := by
        by_cases ht : distortionDeriv f t = 0 <;> simp [Zf, ht]
      rw [h1, h2]; ring
    rw [heq]
    exact hβ_f.sub hind_int
  have henv_le_β₀ : ∀ n (t : ℝ), 0 ≤ t → env n t ≤ β₀ t := by
    intro n t ht
    by_cases ht0 : t = 0
    · subst ht0
      dsimp only [β₀]; rw [ite_eq_left rfl]
      exact le_ciSup henv_zero_bdd n
    · dsimp only [β₀]; rw [ite_eq_right ht0]; exact henv_le_β n t ht
  have henv_tend_β₀ : ∀ {t : ℝ}, 0 ≤ t → Tendsto (fun n ↦ env n t) atTop (𝓝 (β₀ t)) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simpa [β₀] using henv_zero_tend
    · dsimp only [β₀]; rw [ite_eq_right hpos.ne']; exact henv_tend_pos hpos
  have hgrid_int_le : ∀ n : ℕ,
      Integrable (fun ω ↦ env n (hpos ω)) P ∧
      Integrable (fun t ↦ env n (distortionDeriv f t)) unitProbMeasure ∧
      ∫ ω, env n (hpos ω) ∂P ≤ ∫ t, env n (distortionDeriv f t) ∂unitProbMeasure := by
    intro n
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hlen_pos n)
    have heq : len n = m + 1 := by omega
    let x' : Fin (m + 1) → ℝ := fun k ↦ grid n (k.cast heq.symm)
    have hx'_pos : ∀ k, 0 < x' k := fun k ↦ hgrid_pos n _
    have hx'_mono : StrictMono x' := fun a b hab ↦ hgrid_mono n hab
    obtain ⟨_, hh_int', hf_int', hle'⟩ := hgrid_step m x' hx'_pos hx'_mono
    have heq_env : ∀ t, env n t = ⨆ k : Fin (m + 1), ell (x' k) t := fun t ↦ by
      dsimp only [env, x']
      refine Equiv.iSup_congr (finCongr heq) fun k ↦ rfl
    simpa only [heq_env] using ⟨hh_int', hf_int', hle'⟩
  have hβ₀_h_int : Integrable (fun ω ↦ β₀ (hpos ω)) P := by
    have hβ₀_h_asm : AEStronglyMeasurable (fun ω ↦ β₀ (hpos ω)) P :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hgrid_int_le n).1.1)
        (ae_of_all _ fun ω ↦ henv_tend_β₀ (hhpos_nn ω))
    have hdiff_nn : ∀ ω : Ω, 0 ≤ β₀ (hpos ω) - ell 1 (hpos ω) := fun ω ↦
      sub_nonneg.mpr ((hell1_le_env 0 (hpos ω)).trans (henv_le_β₀ 0 (hpos ω) (hhpos_nn ω)))
    have hdiff_asm : AEStronglyMeasurable (fun ω ↦ β₀ (hpos ω) - ell 1 (hpos ω)) P :=
      hβ₀_h_asm.sub hint_ell1_h.1
    have hdiff_int : Integrable (fun ω ↦ β₀ (hpos ω) - ell 1 (hpos ω)) P := by
      refine (lintegral_ofReal_ne_top_iff_integrable hdiff_asm (ae_of_all _ hdiff_nn)).mp ?_
      have hmeas_seq : ∀ n : ℕ,
          AEMeasurable (fun ω ↦ ENNReal.ofReal (env n (hpos ω) - ell 1 (hpos ω))) P :=
        fun n ↦ ENNReal.measurable_ofReal.comp_aemeasurable
          ((hgrid_int_le n).1.1.sub hint_ell1_h.1).aemeasurable
      have hmono_seq : ∀ᵐ ω ∂P,
          Monotone (fun n ↦ ENNReal.ofReal (env n (hpos ω) - ell 1 (hpos ω))) := by
        refine ae_of_all _ fun ω n m hnm ↦ ENNReal.ofReal_le_ofReal ?_
        exact sub_le_sub_right
          ((monotone_nat_of_le_succ fun k ↦ henv_mono k (hpos ω)) hnm) _
      have hsup_eq :
          (⨆ n : ℕ, ∫⁻ ω, ENNReal.ofReal (env n (hpos ω) - ell 1 (hpos ω)) ∂P) =
            ∫⁻ ω, ENNReal.ofReal (β₀ (hpos ω) - ell 1 (hpos ω)) ∂P := by
        rw [← lintegral_iSup' hmeas_seq hmono_seq]
        refine lintegral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        have hmono_ω :
            Monotone (fun n : ℕ ↦ ENNReal.ofReal (env n (hpos ω) - ell 1 (hpos ω))) :=
          fun n m hnm ↦ ENNReal.ofReal_le_ofReal
            (sub_le_sub_right ((monotone_nat_of_le_succ fun k ↦ henv_mono k (hpos ω)) hnm) _)
        have htend_ω :
            Tendsto (fun n : ℕ ↦ ENNReal.ofReal (env n (hpos ω) - ell 1 (hpos ω))) atTop
              (𝓝 (ENNReal.ofReal (β₀ (hpos ω) - ell 1 (hpos ω)))) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            ((henv_tend_β₀ (hhpos_nn ω)).sub_const _)
        exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_ω) htend_ω
      rw [← hsup_eq]
      have hell1_eq :
          ∫ ω, ell 1 (hpos ω) ∂P = ∫ t, ell 1 (distortionDeriv f t) ∂unitProbMeasure := by
        have h1 : (fun ω ↦ ell 1 (hpos ω)) = fun ω ↦ (β 1 - s 1 * 1) + s 1 * hpos ω := by
          ext ω; dsimp only [ell]; ring
        have h2 : (fun t ↦ ell 1 (distortionDeriv f t)) =
            fun t ↦ (β 1 - s 1 * 1) + s 1 * distortionDeriv f t := by
          ext t; dsimp only [ell]; ring
        rw [h1, h2, integral_add (integrable_const _) (hhpos_int.const_mul _),
          integral_add (integrable_const _) (hf.integrable_distortionDeriv_unit.const_mul _),
          MeasureTheory.integral_const, MeasureTheory.integral_const,
          smul_eq_mul, smul_eq_mul, probReal_univ, probReal_univ,
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          hhpos_one, hf.integral_distortionDeriv_unit]
      have htop_le :
          (⨆ n : ℕ, ∫⁻ ω, ENNReal.ofReal (env n (hpos ω) - ell 1 (hpos ω)) ∂P) ≤
            ENNReal.ofReal (∫ t, (β₀ (distortionDeriv f t) - ell 1 (distortionDeriv f t))
              ∂unitProbMeasure) := by
        refine iSup_le fun n ↦ ?_
        have hdiff_n : Integrable (fun ω ↦ env n (hpos ω) - ell 1 (hpos ω)) P :=
          (hgrid_int_le n).1.sub hint_ell1_h
        have hnn_ae : ∀ᵐ ω ∂P, 0 ≤ env n (hpos ω) - ell 1 (hpos ω) :=
          ae_of_all _ fun ω ↦ sub_nonneg.mpr (hell1_le_env n (hpos ω))
        rw [← ofReal_integral_eq_lintegral_ofReal hdiff_n hnn_ae]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_sub (hgrid_int_le n).1 hint_ell1_h,
          integral_sub hβ₀_f_int hint_ell1_f, hell1_eq]
        refine sub_le_sub_right ((hgrid_int_le n).2.2.trans ?_) _
        exact integral_mono (hgrid_int_le n).2.1 hβ₀_f_int
          fun t ↦ henv_le_β₀ n (distortionDeriv f t) (hf.distortionDeriv_nonneg t)
      exact ne_of_lt (lt_of_le_of_lt htop_le ENNReal.ofReal_lt_top)
    have heq_add :
        (fun ω ↦ β₀ (hpos ω)) = fun ω ↦ (β₀ (hpos ω) - ell 1 (hpos ω)) + ell 1 (hpos ω) := by
      ext ω; ring
    rw [heq_add]
    exact hdiff_int.add hint_ell1_h
  have hβ_hpos : Integrable (fun ω ↦ β (hpos ω)) P := by
    let Z : Set Ω := {ω | hpos ω = 0}
    have hZ_m : MeasurableSet Z := measurableSet_eq_fun hhpos_m measurable_const
    have hind_int : Integrable (fun ω ↦ (β 0 - L₀) * Z.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      ((integrable_const (1 : ℝ)).indicator hZ_m).const_mul (β 0 - L₀)
    have heq : (fun ω ↦ β (hpos ω)) =
        fun ω ↦ β₀ (hpos ω) + (β 0 - L₀) * Z.indicator (fun _ ↦ (1 : ℝ)) ω := by
      ext ω
      have h1 := hβ₀_eq (hpos ω)
      have h2 : ({(0 : ℝ)} : Set ℝ).indicator 1 (hpos ω) = Z.indicator (fun _ ↦ (1 : ℝ)) ω := by
        by_cases hω : hpos ω = 0 <;> simp [Z, hω]
      rw [h1, h2]
    rw [heq]
    exact hβ₀_h_int.add hind_int
  have hmon_tend : Tendsto (fun n ↦ ∫ ω, (env n (hpos ω) - ell 1 (hpos ω)) ∂P) atTop
      (𝓝 (∫ ω, (β₀ (hpos ω) - ell 1 (hpos ω)) ∂P)) := by
    refine integral_tendsto_of_tendsto_of_monotone ?_ ?_ ?_ ?_
    · exact fun n ↦ (hgrid_int_le n).1.sub hint_ell1_h
    · exact hβ₀_h_int.sub hint_ell1_h
    · refine ae_of_all _ fun ω n m hnm ↦ ?_
      exact sub_le_sub_right
        ((monotone_nat_of_le_succ fun k ↦ henv_mono k (hpos ω)) hnm) _
    · refine ae_of_all _ fun ω ↦ ?_
      exact (henv_tend_β₀ (hhpos_nn ω)).sub_const _
  have henv_int_tend : Tendsto (fun n ↦ ∫ ω, env n (hpos ω) ∂P) atTop
      (𝓝 (∫ ω, β₀ (hpos ω) ∂P)) := by
    have hadd := hmon_tend.add_const (∫ ω, ell 1 (hpos ω) ∂P)
    rw [integral_sub hβ₀_h_int hint_ell1_h, sub_add_cancel] at hadd
    refine hadd.congr fun n ↦ ?_
    rw [integral_sub (hgrid_int_le n).1 hint_ell1_h, sub_add_cancel]
  have hβ₀_le : ∫ ω, β₀ (hpos ω) ∂P ≤ ∫ t, β₀ (distortionDeriv f t) ∂unitProbMeasure := by
    refine le_of_tendsto henv_int_tend (Eventually.of_forall fun n ↦ ?_)
    calc ∫ ω, env n (hpos ω) ∂P
        ≤ ∫ t, env n (distortionDeriv f t) ∂unitProbMeasure := (hgrid_int_le n).2.2
      _ ≤ ∫ t, β₀ (distortionDeriv f t) ∂unitProbMeasure :=
          integral_mono (hgrid_int_le n).2.1 hβ₀_f_int
            fun t ↦ henv_le_β₀ n (distortionDeriv f t) (hf.distortionDeriv_nonneg t)
  -- Add the atomic jump at `0`
  have hsplit_h : ∫ ω, β (hpos ω) ∂P =
      (∫ ω, β₀ (hpos ω) ∂P) + (β 0 - L₀) * P.real {ω | hpos ω = 0} := by
    let Z : Set Ω := {ω | hpos ω = 0}
    have hZ_m : MeasurableSet Z := measurableSet_eq_fun hhpos_m measurable_const
    have hind_int : Integrable (fun ω ↦ (β 0 - L₀) * Z.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      ((integrable_const (1 : ℝ)).indicator hZ_m).const_mul (β 0 - L₀)
    have heq : (fun ω ↦ β (hpos ω)) =
        fun ω ↦ β₀ (hpos ω) + (β 0 - L₀) * Z.indicator (fun _ ↦ (1 : ℝ)) ω := by
      ext ω
      have h1 := hβ₀_eq (hpos ω)
      have h2 : ({(0 : ℝ)} : Set ℝ).indicator 1 (hpos ω) = Z.indicator (fun _ ↦ (1 : ℝ)) ω := by
        by_cases hω : hpos ω = 0 <;> simp [Z, hω]
      rw [h1, h2]
    rw [heq, integral_add hβ₀_h_int hind_int, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_indicator hZ_m, setIntegral_const, smul_eq_mul, mul_one]
  have hsplit_f : ∫ t, β (distortionDeriv f t) ∂unitProbMeasure =
      (∫ t, β₀ (distortionDeriv f t) ∂unitProbMeasure) +
        (β 0 - L₀) * unitProbMeasure.real {t | distortionDeriv f t = 0} := by
    let Zf : Set ℝ := {t | distortionDeriv f t = 0}
    have hZf_m : MeasurableSet Zf :=
      measurableSet_eq_fun hf.measurable_distortionDeriv measurable_const
    have hind_int : Integrable (fun t ↦ (β 0 - L₀) * Zf.indicator (fun _ ↦ (1 : ℝ)) t)
        unitProbMeasure :=
      ((integrable_const (1 : ℝ)).indicator hZf_m).const_mul (β 0 - L₀)
    have heq : (fun t ↦ β (distortionDeriv f t)) =
        fun t ↦ β₀ (distortionDeriv f t) + (β 0 - L₀) * Zf.indicator (fun _ ↦ (1 : ℝ)) t := by
      ext t
      have h1 := hβ₀_eq (distortionDeriv f t)
      have h2 : ({(0 : ℝ)} : Set ℝ).indicator 1 (distortionDeriv f t) =
          Zf.indicator (fun _ ↦ (1 : ℝ)) t := by
        by_cases ht : distortionDeriv f t = 0 <;> simp [Zf, ht]
      rw [h1, h2]
    rw [heq, integral_add hβ₀_f_int hind_int, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_indicator hZf_m, setIntegral_const, smul_eq_mul, mul_one]
  have hβ_h' : Integrable (fun ω ↦ β (h' ω)) P :=
    hβ_hpos.congr (hhpos_ae.symm.mono fun ω hω ↦ by simp [hω])
  have hβ_h : Integrable (fun ω ↦ β (h ω)) P :=
    hβ_h'.congr (hh'_ae.symm.mono fun ω hω ↦ by simp [hω])
  refine ⟨hβ_h, ?_⟩
  have hh_eq_hpos : ∫ ω, β (h ω) ∂P = ∫ ω, β (hpos ω) ∂P :=
    integral_congr_ae ((hh'_ae.trans hhpos_ae).mono fun ω hω ↦ by simp [hω])
  rw [hh_eq_hpos, hsplit_h, hsplit_f]
  exact add_le_add hβ₀_le (mul_le_mul_of_nonneg_left hzero_mass_le (sub_nonneg.mpr hL₀_le))

/-- **Delbaen Section 4 (`line 316`, Convex Dominance Characterization)**:
A nonnegative random variable `h` on `(Ω, P)` lies in `choquetScenarioSet P hf` if and only if
for every convex function $\beta : [0, \infty) \to \mathbb{R}$ with $\beta \circ f' \in L^1(0, 1)$,
one has $\beta \circ h \in L^1(P)$ and $\mathbb{E}[\beta(h)] \le \int_0^1 \beta(f'(t))\,dt$. -/
theorem mem_choquetScenarioSet_iff_convex_dominance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} (hf : IsConvexDistortion f)
    {h : Ω → ℝ} (hh_nn : ∀ᵐ ω ∂P, 0 ≤ h ω) :
    h ∈ (choquetScenarioSet P hf).densities ↔
      ∀ β : ℝ → ℝ, ConvexOn ℝ (Ici (0 : ℝ)) β →
        Integrable (fun t ↦ β (distortionDeriv f t)) unitProbMeasure →
        Integrable (fun ω ↦ β (h ω)) P ∧
          ∫ ω, β (h ω) ∂P ≤ ∫ t, β (distortionDeriv f t) ∂unitProbMeasure := by
  constructor
  · intro hh β hβ hβ_f
    exact integral_comp_le_of_mem_choquetScenarioSet hf hh hβ hβ_f
  · intro hdom
    have h_id := hdom id (convexOn_id (convex_Ici (0 : ℝ))) hf.integrable_distortionDeriv_unit
    have hh_int : Integrable h P := h_id.1
    have hh_le_one : ∫ ω, h ω ∂P ≤ 1 := by
      simpa only [id_eq, hf.integral_distortionDeriv_unit] using h_id.2
    have h_neg := hdom (fun x ↦ -x) (concaveOn_id (convex_Ici (0 : ℝ))).neg
      hf.integrable_distortionDeriv_unit.neg
    have hh_ge_one : 1 ≤ ∫ ω, h ω ∂P := by
      have hneg := h_neg.2
      rw [MeasureTheory.integral_neg, MeasureTheory.integral_neg,
        hf.integral_distortionDeriv_unit] at hneg
      linarith
    have hh_one : ∫ ω, h ω ∂P = 1 := le_antisymm hh_le_one hh_ge_one
    rw [mem_choquetScenarioSet_iff_without_nonneg]
    refine ⟨hh_int, hh_one, fun A hA ↦ ?_⟩
    let u : ℝ := P.real A
    have hu : u ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    rcases eq_or_lt_of_le hu.1 with hu0 | hu_pos
    · rw [show P.real A = 0 from hu0.symm, hf.map_zero]
      exact setIntegral_nonneg_ae hA (hh_nn.mono fun _ h0 _ ↦ h0)
    rcases eq_or_lt_of_le hu.2 with hu1 | hu_lt1
    · have hAc0 : P Aᶜ = 0 := by
        have h1 : P.real A + P.real Aᶜ = 1 := by
          rw [← measureReal_union disjoint_compl_right hA.compl, union_compl_self, probReal_univ]
        have h2 : P.real Aᶜ = 0 := by dsimp only [u] at hu1; linarith
        exact (measureReal_eq_zero_iff (measure_ne_top P Aᶜ)).mp h2
      have hA_int : ∫ ω in A, h ω ∂P = 1 := by
        rw [← hh_one, ← MeasureTheory.integral_add_compl hA hh_int,
          setIntegral_measure_zero _ hAc0, add_zero]
      rw [show P.real A = 1 from hu1, hf.map_one, hA_int]
    let c : ℝ := distortionDeriv f u
    let β : ℝ → ℝ := fun x ↦ max (x - c) 0
    have hβ_conv : ConvexOn ℝ (Ici (0 : ℝ)) β :=
      (convexOn_id (convex_Ici (0 : ℝ)) |>.sub (concaveOn_const c (convex_Ici (0 : ℝ)))).sup
        (convexOn_const 0 (convex_Ici (0 : ℝ)))
    have hβ_h : Integrable (fun ω ↦ β (h ω)) P :=
      (hh_int.sub (integrable_const c)).sup (integrable_zero Ω ℝ P)
    have hβ_f : Integrable (fun t ↦ β (distortionDeriv f t)) unitProbMeasure :=
      (hf.integrable_distortionDeriv_unit.sub (integrable_const c)).sup
        (integrable_zero ℝ ℝ unitProbMeasure)
    have hdom_c := (hdom β hβ_conv hβ_f).2
    have hrhs_eq : ∫ t, β (distortionDeriv f t) ∂unitProbMeasure = (1 - f u) - c * (1 - u) := by
      have hsub1 : ∫ t in Ioo (0 : ℝ) u, β (distortionDeriv f t) ∂volume = 0 := by
        have h0 : ∫ t in Ioo (0 : ℝ) u, β (distortionDeriv f t) ∂volume =
            ∫ _ in Ioo (0 : ℝ) u, (0 : ℝ) ∂volume := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          have hle : distortionDeriv f t ≤ c :=
            hf.monotoneOn_distortionDeriv ⟨ht.1, ht.2.trans hu_lt1⟩ ⟨hu_pos, hu_lt1⟩ ht.2.le
          exact max_eq_right (sub_nonpos.mpr hle)
        rw [h0, MeasureTheory.integral_zero]
      have hsub2 : ∫ t in Ioo u 1, β (distortionDeriv f t) ∂volume =
          (1 - f u) - c * (1 - u) := by
        have h1 : ∫ t in Ioo u 1, β (distortionDeriv f t) ∂volume =
            ∫ t in Ioo u 1, (distortionDeriv f t - c) ∂volume := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          have hge : c ≤ distortionDeriv f t :=
            hf.monotoneOn_distortionDeriv ⟨hu_pos, hu_lt1⟩ ⟨hu_pos.trans ht.1, ht.2⟩ ht.1.le
          exact max_eq_left (sub_nonneg.mpr hge)
        have hf'_ioo : IntegrableOn (distortionDeriv f) (Ioo u 1) volume := by
          have hunit_ioo : IntegrableOn (distortionDeriv f) (Ioo (0 : ℝ) 1) volume := by
            have h1 := hf.integrable_distortionDeriv_unit
            rw [unitProbMeasure_def] at h1
            exact h1
          exact hunit_ioo.mono_set (Ioo_subset_Ioo_left hu_pos.le)
        rw [h1, MeasureTheory.integral_sub hf'_ioo
            (integrableOn_const (hs := by simp [Real.volume_Ioo])),
          hf.setIntegral_distortionDeriv_Ioo ⟨hu_pos.le, hu_lt1.le⟩, setIntegral_const,
          smul_eq_mul, Real.volume_real_Ioo_of_le hu_lt1.le, mul_comm c]
      have hIoc_l : ∫ t in Ioc (0 : ℝ) u, β (distortionDeriv f t) ∂volume =
          ∫ t in Ioo (0 : ℝ) u, β (distortionDeriv f t) ∂volume :=
        integral_Ioc_eq_integral_Ioo
      have hIoc_r : ∫ t in Ioc u 1, β (distortionDeriv f t) ∂volume =
          ∫ t in Ioo u 1, β (distortionDeriv f t) ∂volume :=
        integral_Ioc_eq_integral_Ioo
      have hint_01 : IntervalIntegrable (fun t ↦ β (distortionDeriv f t)) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
          integrableOn_Ioc_iff_integrableOn_Ioo]
        rw [unitProbMeasure_def] at hβ_f
        exact hβ_f
      have hsplit_ivl := intervalIntegral.integral_add_adjacent_intervals
        (hint_01.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ⟨hu_pos.le, hu_lt1.le⟩)))
        (hint_01.mono_set
          (uIcc_subset_uIcc (Icc_subset_uIcc ⟨hu_pos.le, hu_lt1.le⟩) right_mem_uIcc))
      rw [intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le hu_pos.le,
        intervalIntegral.integral_of_le hu_lt1.le,
        hIoc_l, hIoc_r, hsub1, hsub2, zero_add,
        integral_Ioc_eq_integral_Ioo] at hsplit_ivl
      rw [unitProbMeasure_def, ← hsplit_ivl]
    have hAc_bound : ∫ ω in Aᶜ, h ω ∂P ≤ 1 - f u := by
      have hAc_int : ∫ ω in Aᶜ, h ω ∂P =
          (∫ ω in Aᶜ, (h ω - c) ∂P) + c * P.real Aᶜ := by
        rw [MeasureTheory.integral_sub hh_int.integrableOn
            (integrableOn_const (hs := measure_ne_top P Aᶜ)),
          setIntegral_const, smul_eq_mul, mul_comm c]
        ring
      have hAc_le : ∫ ω in Aᶜ, (h ω - c) ∂P ≤ ∫ ω, β (h ω) ∂P :=
        (setIntegral_mono_on (hh_int.sub (integrable_const c)).integrableOn
          hβ_h.integrableOn hA.compl fun _ _ ↦ le_max_left _ _).trans
          (setIntegral_le_integral hβ_h (Eventually.of_forall fun _ ↦ le_max_right _ _))
      have hAc_mass : P.real Aᶜ = 1 - u := by
        have h1 : P.real A + P.real Aᶜ = 1 := by
          rw [← measureReal_union disjoint_compl_right hA.compl, union_compl_self, probReal_univ]
        dsimp only [u]; linarith
      rw [hAc_mass] at hAc_int
      rw [hrhs_eq] at hdom_c
      linarith
    have hcompl : (∫ ω in A, h ω ∂P) + ∫ ω in Aᶜ, h ω ∂P = 1 := by
      rw [MeasureTheory.integral_add_compl hA hh_int, hh_one]
    dsimp only [u] at hAc_bound ⊢
    linarith

end ConvexDominance

end Papers.arxiv_2109_10612
