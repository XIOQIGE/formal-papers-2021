module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Cieliebak, Urs Frauenfelder, Martin
   Schwingenheuer, "On Langmuir's periodic orbit", arXiv:2108.13762,
   https://arxiv.org/abs/2108.13762, DOI: https://doi.org/10.1007/s00013-022-01709-1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13762.Step1

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Negative Vertical Velocity Near `h = 7/2` (STEP 2)

Formalization of Section 3 (Existence of a Langmuir orbit), Subsection 3.3 (STEP 2,
lines 691--694 and 805--857) of Cieliebak--Frauenfelder--Schwingenheuer,
*On Langmuir's periodic orbit*
(`arXiv:2108.13762`):

- **Explicit near-axis threshold `δ` (`Langmuir.step2Delta`)**: defines an explicit
  `δ ∈ (0, 7/2)` near `7/2` in terms of `tMaxNegOne`.
- **Negative vertical velocity and shooting angle (`Langmuir.step2_momY_neg`,
  `Langmuir.step2_dotY_neg`, `Langmuir.step2_alpha_neg`, `Langmuir.step2_exists_delta`)**:
  proves that for every `h ∈ [7/2 - δ, 7/2)` and every `t ∈ (0, tHit h]`,
  `momY (langmuirFlow t (langmuirInit (-1) h)) < 0`, and hence `2 * momY (...) < 0` and
  `alpha h < 0`.
- **Quantitative energy + magical-line proof**: avoids collision-time limit arguments by combining
  the first vanishing time `t₀` of `momY`, the last crossing `s₀` of the magical line
  `√3 y = x`, the differential inequality `accelY + (64 / √3) * accelX ≤ 0` on `[s₀, t₀]`, and
  energy conservation at `s₀`.
- **Counterexample for the Hill-region potential claim (`Langmuir.qSeq`,
  `Langmuir.hillRegion_neg_one_tendsto_zero_potential_eq_neg_one`)**: exhibits a sequence
  `qSeq n ∈ hillRegion (-1)` converging to `0` along which `potential (qSeq n) = -1`.

## Main declarations

* `Langmuir.step2Delta`, `Langmuir.step2Delta_def`, `Langmuir.step2Delta_pos`,
  `Langmuir.step2Delta_lt`
* `Langmuir.step2_momY_neg`, `Langmuir.step2_dotY_neg`, `Langmuir.step2_alpha_neg`,
  `Langmuir.step2_exists_delta`
* `Langmuir.qSeq`, `Langmuir.qSeq_def`,
  `Langmuir.hillRegion_neg_one_tendsto_zero_potential_eq_neg_one`

## Source correspondence

* Section 3, Subsection 3.1 (lines 691--694) and Subsection 3.3 (STEP 2, lines 805--857):
  `Langmuir.step2_exists_delta`, `Langmuir.step2_dotY_neg`, `Langmuir.step2_alpha_neg`
* Section 3, Subsection 3.3 (lines 847--848): `Langmuir.qSeq`,
  `Langmuir.hillRegion_neg_one_tendsto_zero_potential_eq_neg_one`

## Formalization notes

* Section 3, Subsection 3.3 (STEP 2, lines 847--848 of `arXiv:2108.13762`): the proof-step claim
  that `(x_n, y_n) ∈ \mathcal{H}_{-1}` and `(x_n, y_n) → (0, 0)` alone imply `V(x_n, y_n) → -∞`
  does not hold in general, because the singular terms `-4/‖q‖` and `1/(2y)` can cancel near the
  boundary `V = -1`, as witnessed by `Langmuir.qSeq`
  (`Langmuir.hillRegion_neg_one_tendsto_zero_potential_eq_neg_one`), where
  `qSeq n ∈ hillRegion (-1)` and `qSeq n → 0` while `potential (qSeq n) = -1` for every `n`.
* Section 3, Subsection 3.3 (STEP 2, line 834 of `arXiv:2108.13762`): deducing `t_* ≤ t_L(7/2)`
  from `t_n < t_L(h_n)`, `h_n → 7/2`, and `t_n → t_*` relies on upper semicontinuity of
  `h ↦ t_L(h)` at `7/2` (from finite-time collision `y_{7/2}(t) → 0` as `t ↗ t_L(7/2)`), rather
  than the lower semicontinuity noted in STEP 1.
* Both proof-step issues are bypassed here by proving `STEP 2` quantitatively via energy
  conservation and crossing of the magical line `√3 y = x`.
-/

@[expose] public section

open Filter Set Topology
open scoped Topology

namespace Papers.arxiv_2108_13762

namespace Langmuir

/-! ### 1. Explicit Threshold and Quantitative Helper Lemmas -/

private theorem posX_eq_fst_zero (z : Phase) : posX z = z.1 0 := rfl
private theorem posY_eq_fst_one (z : Phase) : posY z = z.1 1 := rfl
private theorem momX_eq_snd_zero (z : Phase) : momX z = z.2 0 := rfl
private theorem momY_eq_snd_one (z : Phase) : momY z = z.2 1 := rfl

private theorem continuousOn_posX_flow {z₀ : Phase} (hz₀ : z₀ ∈ domain) {a b : ℝ}
    (hab : Icc a b ⊆ flowInterval z₀) :
    ContinuousOn (fun t ↦ posX (langmuirFlow t z₀)) (Icc a b) :=
  posXCLM.continuous.comp_continuousOn ((isLangmuirSolOn_langmuirFlow z₀ hz₀).mono hab).continuousOn

private theorem continuousOn_posY_flow {z₀ : Phase} (hz₀ : z₀ ∈ domain) {a b : ℝ}
    (hab : Icc a b ⊆ flowInterval z₀) :
    ContinuousOn (fun t ↦ posY (langmuirFlow t z₀)) (Icc a b) :=
  posYCLM.continuous.comp_continuousOn ((isLangmuirSolOn_langmuirFlow z₀ hz₀).mono hab).continuousOn

private theorem continuousOn_momY_flow {z₀ : Phase} (hz₀ : z₀ ∈ domain) {a b : ℝ}
    (hab : Icc a b ⊆ flowInterval z₀) :
    ContinuousOn (fun t ↦ momY (langmuirFlow t z₀)) (Icc a b) :=
  momYCLM.continuous.comp_continuousOn ((isLangmuirSolOn_langmuirFlow z₀ hz₀).mono hab).continuousOn

/-- Explicit uniform threshold `δ > 0` below `7/2` for STEP 2. -/
noncomputable def step2Delta : ℝ :=
  min (7 / 4) ((7 / 16) * (min 1 (3 * √3 / (4 * tMaxNegOne * 400))) ^ 2)

theorem step2Delta_def :
    step2Delta = min (7 / 4) ((7 / 16) * (min 1 (3 * √3 / (4 * tMaxNegOne * 400))) ^ 2) := rfl

/-- The explicit STEP 2 threshold `step2Delta` is strictly positive. -/
theorem step2Delta_pos : 0 < step2Delta := by
  rw [step2Delta_def]
  have htmax := tMaxNegOne_pos
  have hc : 0 < min (1 : ℝ) (3 * √3 / (4 * tMaxNegOne * 400)) :=
    lt_min zero_lt_one (by positivity)
  exact lt_min (by norm_num) (by positivity)

/-- The explicit STEP 2 threshold `step2Delta` satisfies `step2Delta < 7 / 2`. -/
theorem step2Delta_lt : step2Delta < 7 / 2 := by
  rw [step2Delta_def]
  exact (min_le_left _ _).trans_lt (by norm_num)

private theorem accelY_langmuirInit_neg {h : ℝ} (hh : 0 < h) :
    accelY (langmuirInit (-1) h).1 = -7 / h ^ 2 := by
  have hnorm : ‖(langmuirInit (-1) h).1‖ = h := by
    rw [plane_norm_eq, ← posX_eq_fst_zero, ← posY_eq_fst_one, posX_langmuirInit,
      posY_langmuirInit]
    simp [Real.sqrt_sq hh.le]
  rw [accelY_eq, ← posY_eq_fst_one, posY_langmuirInit, hnorm]
  field_simp [hh.ne']
  ring

private theorem eventually_momY_neg_nhdsGT {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2)) :
    ∃ ε ∈ Ioo 0 (tHit h), ∀ t ∈ Ioc 0 ε, momY (langmuirFlow t (langmuirInit (-1) h)) < 0 := by
  let z₀ := langmuirInit (-1) h
  have hz₀ : z₀ ∈ domain := langmuirInit_mem_domain hh.1
  have hderiv := (isLangmuirSolOn_langmuirFlow z₀ hz₀).hasDerivAt_two_mul_momY
    ((flowInterval_isOpen z₀).mem_nhds (zero_mem_flowInterval hz₀))
  rw [langmuirFlow_zero, accelY_langmuirInit_neg hh.1] at hderiv
  have hslope : ∀ᶠ t in 𝓝[>] 0, slope (fun r ↦ 2 * momY (langmuirFlow r z₀)) 0 t < 0 :=
    ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht)).eventually
      (Iio_mem_nhds (div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hh.1)))
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhdsWithin_iff.mp hslope
  let ε := min (d / 2) (tHit h / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hd) (half_pos (tHit_pos hh))
  have hε_lt : ε < tHit h := (min_le_right _ _).trans_lt (half_lt_self (tHit_pos hh))
  refine ⟨ε, ⟨hε_pos, hε_lt⟩, fun t ht ↦ ?_⟩
  have hmem : t ∈ Metric.ball 0 d ∩ Ioi 0 := by
    refine ⟨Metric.mem_ball.mpr ?_, ht.1⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hd))
  have hs : slope (fun r ↦ 2 * momY (langmuirFlow r z₀)) 0 t < 0 := hball hmem
  rw [slope_def_field, sub_zero, langmuirFlow_zero, momY_langmuirInit, mul_zero, sub_zero] at hs
  have h2py : 2 * momY (langmuirFlow t z₀) < 0 :=
    (div_neg_iff.mp hs).elim (fun hgt ↦ (hgt.2.not_gt ht.1).elim) (fun hlt ↦ hlt.1)
  linarith

private theorem exists_first_zero_momY {h t₁ : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2))
    (ht₁ : t₁ ∈ Ioc 0 (tHit h)) (hpy : 0 ≤ momY (langmuirFlow t₁ (langmuirInit (-1) h))) :
    ∃ t₀ ∈ Ioc 0 t₁,
      momY (langmuirFlow t₀ (langmuirInit (-1) h)) = 0 ∧
      (∀ t ∈ Ioo 0 t₀, momY (langmuirFlow t (langmuirInit (-1) h)) < 0) ∧
      √3 * posY (langmuirFlow t₀ (langmuirInit (-1) h)) ≤
        posX (langmuirFlow t₀ (langmuirInit (-1) h)) := by
  let z₀ := langmuirInit (-1) h
  have hz₀ : z₀ ∈ domain := langmuirInit_mem_domain hh.1
  have hIcc := Icc_subset_flowInterval_of_mem hz₀ (tHit_mem_flowInterval hh)
  obtain ⟨ε, hε, hε_neg⟩ := eventually_momY_neg_nhdsGT hh
  have hε_lt_t₁ : ε < t₁ := not_le.mp fun hle ↦ (hε_neg t₁ ⟨ht₁.1, hle⟩).not_ge hpy
  let py : ℝ → ℝ := fun t ↦ momY (langmuirFlow t z₀)
  let S₀ : Set ℝ := Icc ε t₁ ∩ py ⁻¹' Ici 0
  have hS₀_bdd : BddBelow S₀ := ⟨ε, fun _ ht ↦ ht.1.1⟩
  have hcont_py := continuousOn_momY_flow hz₀ hIcc
  have ht₁_sub : Icc ε t₁ ⊆ Icc 0 (tHit h) :=
    fun _ ht ↦ ⟨hε.1.le.trans ht.1, ht.2.trans ht₁.2⟩
  let t₀ := sInf S₀
  have ht₀_mem : t₀ ∈ S₀ :=
    ((hcont_py.mono ht₁_sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t₁, ⟨hε_lt_t₁.le, le_rfl⟩, hpy⟩ hS₀_bdd
  have ht₀_pos : 0 < t₀ := hε.1.trans_le ht₀_mem.1.1
  have ht₀_le : t₀ ≤ t₁ := ht₀_mem.1.2
  have hpy_neg : ∀ t ∈ Ioo 0 t₀, py t < 0 := by
    intro t ht
    rcases le_or_gt t ε with hte | hte
    · exact hε_neg t ⟨ht.1, hte⟩
    · by_contra hge
      push Not at hge
      exact ht.2.not_ge (csInf_le hS₀_bdd ⟨⟨hte.le, ht.2.le.trans ht₀_le⟩, hge⟩)
  have hpy_zero : py t₀ = 0 := by
    have hsub₀ : Icc 0 t₀ ⊆ Icc 0 (tHit h) := fun _ ht ↦ ⟨ht.1, ht.2.trans (ht₀_le.trans ht₁.2)⟩
    have htend : Tendsto py (𝓝[<] t₀) (𝓝 (py t₀)) :=
      ((hcont_py.mono hsub₀) t₀ (right_mem_Icc.mpr ht₀_pos.le)).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT ht₀_pos) Ioo_subset_Icc_self))
    have hle : py t₀ ≤ 0 := le_of_tendsto htend
      (mem_of_superset (Ioo_mem_nhdsLT ht₀_pos) fun t ht ↦ (hpy_neg t ht).le)
    exact le_antisymm hle ht₀_mem.2
  have ht₀_flow : t₀ ∈ flowInterval z₀ := hIcc ⟨ht₀_pos.le, ht₀_le.trans ht₁.2⟩
  have hderiv := (isLangmuirSolOn_langmuirFlow z₀ hz₀).hasDerivAt_two_mul_momY
    ((flowInterval_isOpen z₀).mem_nhds ht₀_flow)
  have hslope_tend : Tendsto (slope (fun r ↦ 2 * py r) t₀) (𝓝[<] t₀)
      (𝓝 (accelY (langmuirFlow t₀ z₀).1)) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsWithin_mono _ fun _ ht ↦ ne_of_lt ht)
  have hslope_nn : ∀ᶠ t in 𝓝[<] t₀, 0 ≤ slope (fun r ↦ 2 * py r) t₀ t := by
    filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with t ht
    rw [slope_def_field, hpy_zero, mul_zero, sub_zero]
    exact div_nonneg_of_nonpos (by linarith [hpy_neg t ht]) (sub_neg.mpr ht.2).le
  have hacc_nn : 0 ≤ accelY (langmuirFlow t₀ z₀).1 := ge_of_tendsto hslope_tend hslope_nn
  have hy_pos : 0 < posY (langmuirFlow t₀ z₀) := posY_langmuirFlow_pos hz₀
  have hnot_lt : ¬ accelY (langmuirFlow t₀ z₀).1 < 0 := not_lt.mpr hacc_nn
  rw [accelY_neg_iff (by rwa [← posY_eq_fst_one]), not_lt, ← posX_eq_fst_zero,
    ← posY_eq_fst_one] at hnot_lt
  have hx_pos : 0 < posX (langmuirFlow t₀ z₀) :=
    posX_langmuirFlow_pos_of_le_tHit hh ⟨ht₀_pos, ht₀_le.trans ht₁.2⟩
  rw [abs_of_pos hx_pos] at hnot_lt
  exact ⟨t₀, ⟨ht₀_pos, ht₀_le⟩, hpy_zero, hpy_neg, hnot_lt⟩

private theorem exists_magicalLine_crossing {h t₀ : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2))
    (ht₀ : t₀ ∈ Ioc 0 (tHit h))
    (hcross : √3 * posY (langmuirFlow t₀ (langmuirInit (-1) h)) ≤
      posX (langmuirFlow t₀ (langmuirInit (-1) h))) :
    ∃ s₀ ∈ Ioc 0 t₀,
      posX (langmuirFlow s₀ (langmuirInit (-1) h)) =
        √3 * posY (langmuirFlow s₀ (langmuirInit (-1) h)) ∧
      ∀ t ∈ Icc s₀ t₀,
        √3 * posY (langmuirFlow t (langmuirInit (-1) h)) ≤
          posX (langmuirFlow t (langmuirInit (-1) h)) := by
  let z₀ := langmuirInit (-1) h
  have hz₀ : z₀ ∈ domain := langmuirInit_mem_domain hh.1
  have hIcc := Icc_subset_flowInterval_of_mem hz₀ (tHit_mem_flowInterval hh)
  have hsub : Icc 0 t₀ ⊆ Icc 0 (tHit h) := fun _ ht ↦ ⟨ht.1, ht.2.trans ht₀.2⟩
  let x : ℝ → ℝ := fun t ↦ posX (langmuirFlow t z₀)
  let y : ℝ → ℝ := fun t ↦ posY (langmuirFlow t z₀)
  let g : ℝ → ℝ := fun t ↦ √3 * y t - x t
  have hg_cont : ContinuousOn g (Icc 0 t₀) :=
    (continuousOn_const.mul (continuousOn_posY_flow hz₀ (hsub.trans hIcc))).sub
      (continuousOn_posX_flow hz₀ (hsub.trans hIcc))
  have hg0 : 0 < g 0 := by
    simp only [g, x, y, z₀, langmuirFlow_zero, posX_langmuirInit, posY_langmuirInit, sub_zero]
    exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) hh.1
  let S₁ : Set ℝ := Icc 0 t₀ ∩ g ⁻¹' Ici 0
  have hS₁_bdd : BddAbove S₁ := ⟨t₀, fun _ ht ↦ ht.1.2⟩
  let s₀ := sSup S₁
  have hs₀_mem : s₀ ∈ S₁ :=
    (hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csSup_mem
      ⟨0, left_mem_Icc.mpr ht₀.1.le, hg0.le⟩ hS₁_bdd
  have hs₀_pos : 0 < s₀ := by
    obtain ⟨d, hd, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hg_cont 0 (left_mem_Icc.mpr ht₀.1.le)) (Ioi_mem_nhds hg0))
    let r := min (d / 2) t₀
    have hr_pos : 0 < r := lt_min (half_pos hd) ht₀.1
    have hr_mem : r ∈ Icc 0 t₀ := ⟨hr_pos.le, min_le_right _ _⟩
    have hr_ball : r ∈ Metric.ball 0 d ∩ Icc 0 t₀ := by
      refine ⟨Metric.mem_ball.mpr ?_, hr_mem⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hd)
    exact hr_pos.trans_le (le_csSup hS₁_bdd ⟨hr_mem, (hball hr_ball : 0 < g r).le⟩)
  have hs₀_le : s₀ ≤ t₀ := hs₀_mem.1.2
  have hg_ge : 0 ≤ g s₀ := mem_Ici.mp hs₀_mem.2
  have hg_nonpos : ∀ t ∈ Ioc s₀ t₀, g t < 0 := fun t ht ↦ not_le.mp fun hge ↦
    ht.1.not_ge (le_csSup hS₁_bdd ⟨⟨hs₀_mem.1.1.trans ht.1.le, ht.2⟩, hge⟩)
  rcases eq_or_lt_of_le hs₀_le with hs₀_eq | hs₀_lt
  · have hxs : x s₀ = √3 * y s₀ := by
      have hcr : √3 * y s₀ ≤ x s₀ := by rw [hs₀_eq]; exact hcross
      dsimp only [g] at hg_ge
      linarith
    refine ⟨s₀, ⟨hs₀_pos, hs₀_le⟩, hxs, fun t ht ↦ ?_⟩
    rw [le_antisymm ht.2 (ht.1.trans' hs₀_eq.ge)]
    exact hcross
  · have htend : Tendsto g (𝓝[>] s₀) (𝓝 (g s₀)) :=
      (hg_cont s₀ hs₀_mem.1).mono_left (nhdsWithin_le_iff.mpr (mem_of_superset
        (Ioc_mem_nhdsGT hs₀_lt) fun _ ht ↦ ⟨hs₀_mem.1.1.trans ht.1.le, ht.2⟩))
    have hg_le : g s₀ ≤ 0 :=
      le_of_tendsto htend (mem_of_superset (Ioc_mem_nhdsGT hs₀_lt) fun t ht ↦ (hg_nonpos t ht).le)
    have hxs : x s₀ = √3 * y s₀ := by
      dsimp only [g] at hg_ge hg_le
      linarith
    refine ⟨s₀, ⟨hs₀_pos, hs₀_lt.le⟩, hxs, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · exact hxs.ge
    · linarith [hg_nonpos t ⟨hlt, ht.2⟩]

private theorem two_mul_momX_bounds_of_le_tHit {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2))
    {t : ℝ} (ht : t ∈ Icc 0 (tHit h)) :
    0 ≤ 2 * momX (langmuirFlow t (langmuirInit (-1) h)) ∧
      2 * momX (langmuirFlow t (langmuirInit (-1) h)) ≤ 2 * √(7 / (2 * h) - 1) := by
  let z₀ := langmuirInit (-1) h
  have hz₀ : z₀ ∈ domain := langmuirInit_mem_domain hh.1
  have hIcc := Icc_subset_flowInterval_of_mem hz₀ (tHit_mem_flowInterval hh)
  have hsol := (isLangmuirSolOn_langmuirFlow z₀ hz₀).mono hIcc
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rw [momX_langmuirFlow_tHit hh, mul_zero]
    · linarith [momX_langmuirFlow_pos_of_lt_tHit hh ⟨ht.1, hlt⟩]
  · have hcont : ContinuousOn (fun r ↦ 2 * momX (langmuirFlow r z₀)) (Icc 0 (tHit h)) :=
      continuousOn_const.mul (momXCLM.continuous.comp_continuousOn hsol.continuousOn)
    have hanti : AntitoneOn (fun r ↦ 2 * momX (langmuirFlow r z₀)) (Icc 0 (tHit h)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (tHit h)) hcont
        (fun r hr ↦ (hsol.hasDerivWithinAt_two_mul_momX (interior_subset hr)).mono
          interior_subset) fun r hr ↦ ?_
      rw [interior_Icc] at hr
      have hx_pos : 0 < posX (langmuirFlow r z₀) :=
        posX_langmuirFlow_pos_of_le_tHit hh ⟨hr.1, hr.2.le⟩
      have hr_pos : 0 < ‖(langmuirFlow r z₀).1‖ := norm_pos_of_posY (posY_langmuirFlow_pos hz₀)
      rw [accelX_eq, ← posX_eq_fst_zero, neg_div, neg_nonpos]
      positivity
    have hle := hanti (left_mem_Icc.mpr (tHit_pos hh).le) ht ht.1
    dsimp only at hle
    rw [langmuirFlow_zero, momX_langmuirInit,
      show 7 / (2 * h) + (-1 : ℝ) = 7 / (2 * h) - 1 by ring] at hle
    exact hle

private theorem posX_le_mul_of_le_tHit {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2))
    {t : ℝ} (ht : t ∈ Icc 0 (tHit h)) :
    posX (langmuirFlow t (langmuirInit (-1) h)) ≤ 2 * √(7 / (2 * h) - 1) * t := by
  let z₀ := langmuirInit (-1) h
  let v₀ : ℝ := 2 * √(7 / (2 * h) - 1)
  have hz₀ : z₀ ∈ domain := langmuirInit_mem_domain hh.1
  have hIcc := Icc_subset_flowInterval_of_mem hz₀ (tHit_mem_flowInterval hh)
  have hsol := (isLangmuirSolOn_langmuirFlow z₀ hz₀).mono hIcc
  have hcont : ContinuousOn (fun r ↦ posX (langmuirFlow r z₀) - v₀ * r) (Icc 0 (tHit h)) :=
    (continuousOn_posX_flow hz₀ hIcc).sub (continuousOn_const.mul continuousOn_id)
  have hanti : AntitoneOn (fun r ↦ posX (langmuirFlow r z₀) - v₀ * r) (Icc 0 (tHit h)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (tHit h)) hcont
      (fun r hr ↦ ((hsol.hasDerivWithinAt_posX (interior_subset hr)).sub
        ((hasDerivAt_id' r).const_mul v₀).hasDerivWithinAt).mono interior_subset) fun r hr ↦ ?_
    have hbd := (two_mul_momX_bounds_of_le_tHit hh (interior_subset hr)).2
    linarith
  have hle := hanti (left_mem_Icc.mpr (tHit_pos hh).le) ht ht.1
  simp only [z₀, langmuirFlow_zero, posX_langmuirInit, mul_zero, sub_zero] at hle
  linarith

private theorem accelY_add_const_mul_accelX_nonpos {q : Plane} (hq : q ∈ hillRegion (-1))
    (hcone : √3 * q 1 ≤ q 0) : accelY q + (64 / √3) * accelX q ≤ 0 := by
  obtain ⟨hy, _, _, hnorm_lt⟩ := mem_hillRegion_bounds (by norm_num : (-1 : ℝ) < 0) hq
  have hr_pos : 0 < ‖q‖ := norm_pos_of_posY hy
  have hs3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : accelY q ≤ 1 / q 1 ^ 2 := by
    rw [accelY_eq, neg_div]
    have hnonneg : 0 ≤ 8 * q 1 / ‖q‖ ^ 3 := by positivity
    linarith
  have hcube : ‖q‖ ^ 3 ≤ (8 * q 1) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hnorm_lt.le 3
  have hinv : 1 / (8 * q 1) ^ 3 ≤ 1 / ‖q‖ ^ 3 :=
    div_le_div_of_nonneg_left zero_le_one (pow_pos hr_pos 3) hcube
  have hx_ge : 8 * (√3 * q 1) ≤ 8 * q 0 := by linarith
  have hquot : 8 * (√3 * q 1) / (8 * q 1) ^ 3 ≤ 8 * q 0 / ‖q‖ ^ 3 := by
    calc
      8 * (√3 * q 1) / (8 * q 1) ^ 3 = 8 * (√3 * q 1) * (1 / (8 * q 1) ^ 3) := by ring
      _ ≤ 8 * (√3 * q 1) * (1 / ‖q‖ ^ 3) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ 8 * q 0 * (1 / ‖q‖ ^ 3) := mul_le_mul_of_nonneg_right hx_ge (by positivity)
      _ = 8 * q 0 / ‖q‖ ^ 3 := by ring
  have hid : (64 / √3) * (8 * (√3 * q 1) / (8 * q 1) ^ 3) = 1 / q 1 ^ 2 := by
    field_simp [hs3.ne', hy.ne']
    ring
  have h2 : (64 / √3) * accelX q ≤ -(1 / q 1 ^ 2) := by
    rw [accelX_eq, neg_div]
    have hmul := mul_le_mul_of_nonneg_left hquot (by positivity : 0 ≤ 64 / √3)
    linarith
  linarith

private theorem neg_momY_le_of_crossing {h s₀ t₀ : ℝ} (hh : h ∈ Ioo (0 : ℝ) (7 / 2))
    (hs₀ : s₀ ∈ Ioc 0 t₀) (ht₀ : t₀ ∈ Ioc 0 (tHit h))
    (hpy_zero : momY (langmuirFlow t₀ (langmuirInit (-1) h)) = 0)
    (hcone : ∀ t ∈ Icc s₀ t₀,
      √3 * posY (langmuirFlow t (langmuirInit (-1) h)) ≤
        posX (langmuirFlow t (langmuirInit (-1) h))) :
    -(momY (langmuirFlow s₀ (langmuirInit (-1) h))) ≤
      (32 / √3) * (2 * √(7 / (2 * h) - 1)) := by
  let z₀ := langmuirInit (-1) h
  let v₀ : ℝ := 2 * √(7 / (2 * h) - 1)
  have hz₀ : z₀ ∈ domain := langmuirInit_mem_domain hh.1
  have hIcc := Icc_subset_flowInterval_of_mem hz₀ (tHit_mem_flowInterval hh)
  have hsol := (isLangmuirSolOn_langmuirFlow z₀ hz₀).mono hIcc
  have h1 : 1 < 7 / (2 * h) := by rw [lt_div_iff₀ (by linarith [hh.1])]; linarith [hh.2]
  have hH0 : hamiltonian z₀ = -1 := hamiltonian_langmuirInit hh.1 (by linarith)
  let g : ℝ → ℝ := fun r ↦
    2 * momY (langmuirFlow r z₀) + (64 / √3) * (2 * momX (langmuirFlow r z₀))
  have hsub_s₀ : Icc s₀ t₀ ⊆ Icc 0 (tHit h) :=
    fun _ hr ↦ ⟨hs₀.1.le.trans hr.1, hr.2.trans ht₀.2⟩
  have hg_cont : ContinuousOn g (Icc s₀ t₀) :=
    (continuousOn_const.mul ((continuousOn_momY_flow hz₀ hIcc).mono hsub_s₀)).add
      (continuousOn_const.mul (continuousOn_const.mul
        (momXCLM.continuous.comp_continuousOn (hsol.mono hsub_s₀).continuousOn)))
  have hg_anti : AntitoneOn g (Icc s₀ t₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun r ↦ accelY (langmuirFlow r z₀).1 + (64 / √3) * accelX (langmuirFlow r z₀).1)
      (convex_Icc s₀ t₀) hg_cont ?_ ?_
    · intro r hr
      have hr_hit : r ∈ Icc 0 (tHit h) := hsub_s₀ (interior_subset hr)
      exact ((hsol.hasDerivWithinAt_two_mul_momY hr_hit).fun_add
        ((hsol.hasDerivWithinAt_two_mul_momX hr_hit).const_mul (64 / √3))).mono
          (interior_subset.trans hsub_s₀)
    · intro r hr
      have hr_s₀t₀ : r ∈ Icc s₀ t₀ := interior_subset hr
      have hr_hit : r ∈ Icc 0 (tHit h) := hsub_s₀ hr_s₀t₀
      have hhill : (langmuirFlow r z₀).1 ∈ hillRegion (-1) :=
        mem_hillRegion_of_isLangmuirSolOn hsol (convex_Icc 0 (tHit h))
          (left_mem_Icc.mpr (tHit_pos hh).le) (by simpa [langmuirFlow_zero] using hH0) hr_hit
      exact accelY_add_const_mul_accelX_nonpos hhill
        (by simpa only [← posX_eq_fst_zero, ← posY_eq_fst_one] using hcone r hr_s₀t₀)
  have hg_le := hg_anti (left_mem_Icc.mpr hs₀.2) (right_mem_Icc.mpr hs₀.2) hs₀.2
  have hpx_t₀_nn := (two_mul_momX_bounds_of_le_tHit hh ⟨ht₀.1.le, ht₀.2⟩).1
  have hpx_s₀_le := (two_mul_momX_bounds_of_le_tHit hh ⟨hs₀.1.le, hs₀.2.trans ht₀.2⟩).2
  have hgt : g t₀ ≥ 0 := by
    dsimp only [g]
    rw [hpy_zero, mul_zero, zero_add]
    exact mul_nonneg (by positivity) hpx_t₀_nn
  have hgs₀ : g s₀ ≤ 2 * momY (langmuirFlow s₀ z₀) + (64 / √3) * v₀ := by
    dsimp only [g]
    linarith [mul_le_mul_of_nonneg_left hpx_s₀_le (by positivity : 0 ≤ 64 / √3)]
  have htwo : (64 / √3) * v₀ = 2 * ((32 / √3) * v₀) := by ring
  linarith [hg_le]

/-! ### 2. Main Theorems of STEP 2 -/

/-- For every `h ∈ [7/2 - step2Delta, 7/2)` and every `t ∈ (0, tHit h]`, the vertical momentum
`momY (langmuirFlow t (langmuirInit (-1) h))` is strictly negative. -/
theorem step2_momY_neg {h t : ℝ} (hh_mem : h ∈ Ici (7 / 2 - step2Delta) ∩ Iio (7 / 2))
    (ht₁ : t ∈ Ioc 0 (tHit h)) :
    momY (langmuirFlow t (langmuirInit (-1) h)) < 0 := by
  have hdelta_le_74 : step2Delta ≤ 7 / 4 := by
    rw [step2Delta_def]
    exact min_le_left _ _
  have hh_l : 7 / 2 - step2Delta ≤ h := mem_Ici.mp hh_mem.1
  have hh_r : h < 7 / 2 := mem_Iio.mp hh_mem.2
  have hh_ge : 7 / 4 ≤ h := by linarith
  have hh : h ∈ Ioo (0 : ℝ) (7 / 2) := ⟨by linarith, hh_r⟩
  let z₀ := langmuirInit (-1) h
  have hz₀ : z₀ ∈ domain := langmuirInit_mem_domain hh.1
  have hIcc := Icc_subset_flowInterval_of_mem hz₀ (tHit_mem_flowInterval hh)
  have hsol := (isLangmuirSolOn_langmuirFlow z₀ hz₀).mono hIcc
  have h1 : 1 < 7 / (2 * h) := by rw [lt_div_iff₀ (by linarith [hh.1])]; linarith [hh.2]
  have hH0 : hamiltonian z₀ = -1 := hamiltonian_langmuirInit hh.1 (by linarith)
  by_contra hpy_ge
  push Not at hpy_ge
  obtain ⟨t₀, ht₀, hpy_zero, hpy_neg, hcross⟩ := exists_first_zero_momY hh ht₁ hpy_ge
  have ht₀_hit : t₀ ∈ Ioc 0 (tHit h) := ⟨ht₀.1, ht₀.2.trans ht₁.2⟩
  obtain ⟨s₀, hs₀, hxs₀, hcone⟩ := exists_magicalLine_crossing hh ht₀_hit hcross
  have hs₀_hit : s₀ ∈ Icc 0 (tHit h) := ⟨hs₀.1.le, hs₀.2.trans ht₀_hit.2⟩
  have hpy_s₀_le : momY (langmuirFlow s₀ z₀) ≤ 0 := by
    rcases eq_or_lt_of_le hs₀.2 with rfl | hs₀_lt
    · exact hpy_zero.le
    · exact (hpy_neg s₀ ⟨hs₀.1, hs₀_lt⟩).le
  let c : ℝ := min 1 (3 * √3 / (4 * tMaxNegOne * 400))
  let v₀ : ℝ := 2 * √(7 / (2 * h) - 1)
  have htmax := tMaxNegOne_pos
  have hc_pos : 0 < c := lt_min zero_lt_one (by positivity)
  have hv₀_pos : 0 < v₀ := mul_pos two_pos (Real.sqrt_pos.mpr (by linarith))
  have hdelta_le_c : step2Delta ≤ (7 / 16) * c ^ 2 := by
    rw [step2Delta_def]
    exact min_le_right _ _
  have hv₀_sq : v₀ ^ 2 ≤ c ^ 2 := by
    have hvsq : v₀ ^ 2 * h = 4 * (7 / 2 - h) := by
      dsimp only [v₀]
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      field_simp [hh.1.ne']
      ring
    have h4 : 4 * (7 / 2 - h) ≤ c ^ 2 * h := by
      calc
        4 * (7 / 2 - h) ≤ 4 * step2Delta := by linarith
        _ ≤ 4 * ((7 / 16) * c ^ 2) := by linarith [hdelta_le_c]
        _ = c ^ 2 * (7 / 4) := by ring
        _ ≤ c ^ 2 * h := mul_le_mul_of_nonneg_left hh_ge (sq_nonneg c)
    rw [← hvsq] at h4
    exact le_of_mul_le_mul_right h4 hh.1
  have hv₀_le_c : v₀ ≤ c := (sq_le_sq₀ hv₀_pos.le hc_pos.le).mp hv₀_sq
  have hv₀_le_one : v₀ ≤ 1 := hv₀_le_c.trans (min_le_left _ _)
  have hpx_s₀_nn := (two_mul_momX_bounds_of_le_tHit hh hs₀_hit).1
  have hpx_s₀_le := (two_mul_momX_bounds_of_le_tHit hh hs₀_hit).2
  have hs3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hpy_s₀_bound : -(momY (langmuirFlow s₀ z₀)) ≤ (32 / √3) * v₀ :=
    neg_momY_le_of_crossing hh hs₀ ht₀_hit hpy_zero hcone
  have hy_s₀_pos : 0 < posY (langmuirFlow s₀ z₀) := posY_langmuirFlow_pos hz₀
  have hnorm_s₀ : ‖(langmuirFlow s₀ z₀).1‖ = 2 * posY (langmuirFlow s₀ z₀) := by
    have hsq : ‖(langmuirFlow s₀ z₀).1‖ ^ 2 = (2 * posY (langmuirFlow s₀ z₀)) ^ 2 := by
      rw [plane_norm_sq, ← posX_eq_fst_zero, ← posY_eq_fst_one, hxs₀, mul_pow,
        Real.sq_sqrt (by norm_num)]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hH_s₀ := hamiltonian_const_of_isLangmuirSolOn hsol (convex_Icc 0 (tHit h))
    (left_mem_Icc.mpr (tHit_pos hh).le) hs₀_hit
  rw [langmuirFlow_zero, hH0, hamiltonian_def, potential_def, hnorm_s₀, ← posY_eq_fst_one,
    plane_norm_sq, ← momX_eq_snd_zero, ← momY_eq_snd_one] at hH_s₀
  have hpot_s₀ :
      -4 / (2 * posY (langmuirFlow s₀ z₀)) + 1 / (2 * posY (langmuirFlow s₀ z₀)) =
        -(3 / (2 * posY (langmuirFlow s₀ z₀))) := by
    field_simp [hy_s₀_pos.ne']
    ring
  rw [hpot_s₀] at hH_s₀
  have hpx_sq : momX (langmuirFlow s₀ z₀) ^ 2 ≤ (1 / 4) * v₀ ^ 2 := by
    have hp : 0 ≤ momX (langmuirFlow s₀ z₀) := by linarith
    have hp_le : momX (langmuirFlow s₀ z₀) ≤ v₀ / 2 := by linarith
    nlinarith
  have hpy_sq : momY (langmuirFlow s₀ z₀) ^ 2 ≤ (1024 / 3) * v₀ ^ 2 := by
    have hneg : 0 ≤ -momY (langmuirFlow s₀ z₀) := neg_nonneg.mpr hpy_s₀_le
    have hsq := sq_le_sq' (by linarith) hpy_s₀_bound
    have h3 : (-(momY (langmuirFlow s₀ z₀))) ^ 2 = momY (langmuirFlow s₀ z₀) ^ 2 := by ring
    have hr : ((32 / √3) * v₀) ^ 2 = (1024 / 3) * v₀ ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  have hv₀_sq_le_one : v₀ ^ 2 ≤ 1 := by nlinarith
  have hupper : 3 / (2 * posY (langmuirFlow s₀ z₀)) < 350 := by
    have heq : 3 / (2 * posY (langmuirFlow s₀ z₀)) =
        1 + momX (langmuirFlow s₀ z₀) ^ 2 + momY (langmuirFlow s₀ z₀) ^ 2 := by linarith
    linarith
  have hx_s₀_le : posX (langmuirFlow s₀ z₀) ≤ v₀ * tMaxNegOne :=
    (posX_le_mul_of_le_tHit hh hs₀_hit).trans
      (mul_le_mul_of_nonneg_left (hs₀_hit.2.trans (tHit_le_tMaxNegOne hh)) hv₀_pos.le)
  have hy_s₀_le : posY (langmuirFlow s₀ z₀) ≤ 3 / 1600 := by
    have hc_le : c ≤ 3 * √3 / (4 * tMaxNegOne * 400) := min_le_right _ _
    have hprod : v₀ * tMaxNegOne ≤ 3 * √3 / 1600 := by
      calc
        v₀ * tMaxNegOne ≤ c * tMaxNegOne := mul_le_mul_of_nonneg_right hv₀_le_c htmax.le
        _ ≤ (3 * √3 / (4 * tMaxNegOne * 400)) * tMaxNegOne :=
          mul_le_mul_of_nonneg_right hc_le htmax.le
        _ = 3 * √3 / 1600 := by field_simp [htmax.ne']; ring
    have hsqrt_le : √3 * posY (langmuirFlow s₀ z₀) ≤ √3 * (3 / 1600) := by
      rw [← hxs₀]
      exact hx_s₀_le.trans (hprod.trans_eq (by ring))
    exact le_of_mul_le_mul_left hsqrt_le hs3
  have hlower : 800 ≤ 3 / (2 * posY (langmuirFlow s₀ z₀)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- For every `h ∈ [7/2 - step2Delta, 7/2)` and every `t ∈ (0, tHit h]`,
`\dot{y}_h(t) = 2 * momY (langmuirFlow t (langmuirInit (-1) h)) < 0`. -/
theorem step2_dotY_neg {h t : ℝ} (hh : h ∈ Ici (7 / 2 - step2Delta) ∩ Iio (7 / 2))
    (ht : t ∈ Ioc 0 (tHit h)) :
    2 * momY (langmuirFlow t (langmuirInit (-1) h)) < 0 := by
  linarith [step2_momY_neg hh ht]

/-- For every `h ∈ [7/2 - step2Delta, 7/2)`, the shooting vertical velocity satisfies
`alpha h < 0`. -/
theorem step2_alpha_neg {h : ℝ} (hh : h ∈ Ici (7 / 2 - step2Delta) ∩ Iio (7 / 2)) :
    alpha h < 0 := by
  have hdelta_le : step2Delta ≤ 7 / 4 := by
    rw [step2Delta_def]
    exact min_le_left _ _
  have hh_l : 7 / 2 - step2Delta ≤ h := mem_Ici.mp hh.1
  have hh_ioo : h ∈ Ioo (0 : ℝ) (7 / 2) := ⟨by linarith, mem_Iio.mp hh.2⟩
  rw [alpha_def]
  exact step2_dotY_neg hh (right_mem_Ioc.mpr (tHit_pos hh_ioo))

/-- Main existential theorem of STEP 2: there exists `δ ∈ (0, 7/2)` such that
`momY (langmuirFlow t (langmuirInit (-1) h)) < 0` for all `h ∈ [7/2 - δ, 7/2)` and
`t ∈ (0, tHit h]`. -/
theorem step2_exists_delta :
    ∃ δ > 0, δ < 7 / 2 ∧
      ∀ h ∈ Ici (7 / 2 - δ) ∩ Iio (7 / 2), ∀ t ∈ Ioc 0 (tHit h),
        momY (langmuirFlow t (langmuirInit (-1) h)) < 0 :=
  ⟨step2Delta, step2Delta_pos, step2Delta_lt, fun _ hh _ ht ↦ step2_momY_neg hh ht⟩

/-! ### 3. Counterexample to the STEP 2 Potential Limit Claim -/

/-- Sequence along the boundary `V = -1` of Hill's region `\mathcal{H}_{-1}` converging to `0`:
`y_n = 1/(n+1)` and `x_n = √((8 y_n / (2 y_n + 1))² - y_n²)`. -/
noncomputable def qSeq (n : ℕ) : Plane :=
  mkPlane
    (√((8 * (1 / (n + 1 : ℝ)) / (2 * (1 / (n + 1 : ℝ)) + 1)) ^ 2 - (1 / (n + 1 : ℝ)) ^ 2))
    (1 / (n + 1 : ℝ))

theorem qSeq_def (n : ℕ) :
    qSeq n =
      mkPlane
        (√((8 * (1 / (n + 1 : ℝ)) / (2 * (1 / (n + 1 : ℝ)) + 1)) ^ 2 - (1 / (n + 1 : ℝ)) ^ 2))
        (1 / (n + 1 : ℝ)) := rfl

private theorem norm_qSeq (n : ℕ) :
    ‖qSeq n‖ = 8 * (1 / (n + 1 : ℝ)) / (2 * (1 / (n + 1 : ℝ)) + 1) := by
  let y : ℝ := 1 / (n + 1 : ℝ)
  let r : ℝ := 8 * y / (2 * y + 1)
  have hy_pos : 0 < y := by positivity
  have hy_le : y ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hr_pos : 0 < r := by positivity
  have hy_lt_r : y < r := by
    have hdiff : r - y = y * (7 - 2 * y) / (2 * y + 1) := by
      dsimp only [r]
      field_simp
      ring
    have hpos : 0 < y * (7 - 2 * y) / (2 * y + 1) := by
      refine div_pos (mul_pos hy_pos (by linarith)) (by positivity)
    linarith
  have hdiff_nn : 0 ≤ r ^ 2 - y ^ 2 := by nlinarith
  have hsq : ‖qSeq n‖ ^ 2 = r ^ 2 := by
    rw [qSeq_def, plane_norm_sq, mkPlane_apply_zero, mkPlane_apply_one]
    change (√(r ^ 2 - y ^ 2)) ^ 2 + y ^ 2 = r ^ 2
    rw [Real.sq_sqrt hdiff_nn]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) hr_pos.le).mp hsq

/-- Counterexample refuting the proof-step claim in STEP 2 that `(x_n, y_n) ∈ \mathcal{H}_{-1}`
and `(x_n, y_n) → 0` alone forces `V(x_n, y_n) → -∞`: every `qSeq n` lies in `hillRegion (-1)`,
`qSeq n → 0`, and `potential (qSeq n) = -1` for all `n`. -/
theorem hillRegion_neg_one_tendsto_zero_potential_eq_neg_one :
    (∀ n : ℕ, qSeq n ∈ hillRegion (-1)) ∧
      (∀ n : ℕ, potential (qSeq n) = -1) ∧
      Tendsto qSeq atTop (𝓝 0) := by
  have hpot : ∀ n : ℕ, potential (qSeq n) = -1 := fun n ↦ by
    let y : ℝ := 1 / (n + 1 : ℝ)
    have hy_pos : 0 < y := by positivity
    rw [potential_def, norm_qSeq n, qSeq_def, mkPlane_apply_one]
    change -4 / (8 * y / (2 * y + 1)) + 1 / (2 * y) = -1
    have hden : 2 * y + 1 ≠ 0 := by positivity
    field_simp [hy_pos.ne', hden]
    ring
  have hmem : ∀ n : ℕ, qSeq n ∈ hillRegion (-1) := fun n ↦ by
    rw [mem_hillRegion_iff, hpot n, qSeq_def, mkPlane_apply_one]
    exact ⟨by positivity, le_rfl⟩
  have hy_tend : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hr_tend : Tendsto (fun n : ℕ ↦ ‖qSeq n‖) atTop (𝓝 0) := by
    have hfun : (fun n : ℕ ↦ ‖qSeq n‖) =
        fun n : ℕ ↦ 8 * (1 / (n + 1 : ℝ)) / (2 * (1 / (n + 1 : ℝ)) + 1) :=
      funext norm_qSeq
    rw [hfun]
    have hnum : Tendsto (fun n : ℕ ↦ 8 * (1 / (n + 1 : ℝ))) atTop (𝓝 (8 * 0)) :=
      tendsto_const_nhds.mul hy_tend
    have hden : Tendsto (fun n : ℕ ↦ 2 * (1 / (n + 1 : ℝ)) + 1) atTop (𝓝 (2 * 0 + 1)) :=
      (tendsto_const_nhds.mul hy_tend).add tendsto_const_nhds
    simpa only [Pi.div_def, mul_zero, zero_add, div_one] using hnum.div hden (by norm_num)
  exact ⟨hmem, hpot, tendsto_zero_iff_norm_tendsto_zero.mpr hr_tend⟩

end Langmuir

end Papers.arxiv_2108_13762
