module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Woo Jang, Robert M. Strain, Tak Kwong
   Wong, "Magnetic confinement for the 2D axisymmetric relativistic Vlasov-Maxwell system in an
   annulus", arXiv:2111.04583, https://arxiv.org/abs/2111.04583, DOI:
   https://doi.org/10.3934/krm.2021039. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04583.ReflectedCharacteristics

import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Pointwise Characteristic Cone and Reflected Wave Estimates

This module formalizes the intermediate characteristic wave bounds `\eqref{prop2.6}` and
`\eqref{P+estimates1}`–`\eqref{P+estimates4}` from Section 2.2 of Jang, Strain, and Wong
(`arXiv:2111.04583`) under standard Lean axioms, along with continuity and boundary-trace helpers
used to close the energy-flux and Grönwall estimates.

## Main declarations

- `Papers.«arxiv-2111.04583».abs_line_integral_le`,
  `Papers.«arxiv-2111.04583».maxwell_initial_and_boundary_bounds`,
  `Papers.«arxiv-2111.04583».abs_char_initial_le`,
  `Papers.«arxiv-2111.04583».boundarySupNorm_mono_of_maxwell`,
  `Papers.«arxiv-2111.04583».supNormIcc_slice_continuousOn`:
  characteristic line-integral bounds, Maxwell regularity/trace bounds, and uniform-continuity
  slice regularity for $L^\infty([r_1, r_2])$.
- `Papers.«arxiv-2111.04583».abs_B_le_charPlus_sum`,
  `Papers.«arxiv-2111.04583».abs_Eθ_le_charPlus_diff`:
  pointwise characteristic cone estimates `\eqref{prop2.6}` for $|B(t, r)|$ and
  $|E_\theta(t, r)|$.
- `Papers.«arxiv-2111.04583».abs_charPlus_apexLeft_even`,
  `Papers.«arxiv-2111.04583».abs_charPlus_apexLeft_odd`,
  `Papers.«arxiv-2111.04583».abs_charPlus_apexRight_even`,
  `Papers.«arxiv-2111.04583».abs_charPlus_apexRight_odd`:
  reflected wave apex estimates `\eqref{P+estimates1}`–`\eqref{P+estimates4}` for
  $|P_+(t_1(t, r), r - t + t_1(t, r))|$ and $|P_+(t_2(t, r), r + t - t_2(t, r))|$.

## Source correspondence

- Source file: `mainNoColors.tex` (`arXiv:2111.04583`).
- `\eqref{prop2.6}`: `abs_B_le_charPlus_sum`, `abs_Eθ_le_charPlus_diff`.
- `\eqref{P+estimates1}`–`\eqref{P+estimates4}`: `abs_charPlus_apexLeft_even`,
  `abs_charPlus_apexLeft_odd`, `abs_charPlus_apexRight_even`, `abs_charPlus_apexRight_odd`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function MeasureTheory Metric Real Set Topology
open scoped BigOperators ContDiff

/-! ### 1. Characteristic line-integral, initial/boundary, and slice-continuity helpers -/

theorem abs_line_integral_le {r₁ r₂ T a b : ℝ} {f : ℝ → ℝ → Vec2 → ℝ} {B : ℝ → ℝ → ℝ}
    {ρ : ℝ → ℝ}
    (hr₁ : 0 < r₁) (hB_cont : ContinuousOn (fun q : ℝ × ℝ ↦ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hj_cont : ContinuousOn (fun q : ℝ × ℝ ↦ angularCurrent f q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hab : a ≤ b) (hsub : Icc a b ⊆ Icc 0 T) (hρ_mem : ∀ τ ∈ Icc a b, ρ τ ∈ Icc r₁ r₂)
    (hρ_cont : ContinuousOn ρ (Icc a b)) :
    |∫ τ in a..b, (B τ (ρ τ) - ρ τ * angularCurrent f τ (ρ τ))| ≤
      ∫ τ in a..b, (|B τ (ρ τ)| + ρ τ * |angularCurrent f τ (ρ τ)|) := by
  have hcurve : MapsTo (fun τ : ℝ ↦ (τ, ρ τ)) (Icc a b) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    fun τ hτ ↦ ⟨hsub hτ, hρ_mem τ hτ⟩
  have hc1 := ((hB_cont.comp (continuousOn_id.prodMk hρ_cont) hcurve).sub
    (hρ_cont.fun_mul (hj_cont.comp (continuousOn_id.prodMk hρ_cont) hcurve))).abs
  have hc2 := (hB_cont.comp (continuousOn_id.prodMk hρ_cont) hcurve).abs.add
    (hρ_cont.fun_mul (hj_cont.comp (continuousOn_id.prodMk hρ_cont) hcurve).abs)
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
    (intervalIntegral.integral_mono_on hab (hc1.intervalIntegrable_of_Icc (μ := volume) hab)
      (hc2.intervalIntegrable_of_Icc (μ := volume) hab) fun τ hτ ↦ ?_)
  have h1 := abs_sub (B τ (ρ τ)) (ρ τ * angularCurrent f τ (ρ τ))
  rw [abs_mul, abs_of_nonneg (hr₁.le.trans (hρ_mem τ hτ).1)] at h1; exact h1

theorem maxwell_initial_and_boundary_bounds {r₁ r₂ T : ℝ} {Eθ₀ B₀ : ℝ → ℝ}
    {Eb : ℝ → ℝ → ℝ} {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr : r₁ < r₂) (hT : 0 < T) (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hEθ₀ : ∀ r ∈ Icc r₁ r₂, Eθ 0 r = Eθ₀ r) (hB₀ : ∀ r ∈ Icc r₁ r₂, B 0 r = B₀ r)
    (hbdry_Eθ : ∀ t ∈ Icc 0 T, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂) :
    ContinuousOn Eθ₀ (Icc r₁ r₂) ∧ ContinuousOn B₀ (Icc r₁ r₂) ∧
    ContinuousOn (fun q : ℝ × ℝ ↦ angularCurrent f q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) ∧
    (∀ s ∈ Icc 0 T,
      ContinuousOn (fun τ ↦ Eb τ r₁) (Icc 0 s) ∧
      ContinuousOn (fun τ ↦ Eb τ r₂) (Icc 0 s) ∧
      ∀ τ ∈ Icc 0 s,
        |Eb τ r₁| ≤ boundarySupNorm r₁ r₂ Eb s ∧ |Eb τ r₂| ≤ boundarySupNorm r₁ r₂ Eb s) := by
  have hmw := hmaxwell; rw [isMaxwellSolutionOn_def] at hmw
  obtain ⟨_, hEθ_c1, hB_c1, _, _, hamp_θ, _⟩ := hmw
  refine ⟨?_, ?_, ?_, fun s hs ↦ ?_⟩
  · exact (hEθ_c1.continuousOn.comp ((continuousOn_const (c := (0 : ℝ))).prodMk continuousOn_id)
      fun s' hs' ↦ ⟨⟨le_rfl, hT.le⟩, hs'⟩).congr fun s' hs' ↦ (hEθ₀ s' hs').symm
  · exact (hB_c1.continuousOn.comp ((continuousOn_const (c := (0 : ℝ))).prodMk continuousOn_id)
      fun s' hs' ↦ ⟨⟨le_rfl, hT.le⟩, hs'⟩).congr fun s' hs' ↦ (hB₀ s' hs').symm
  · exact ((continuousOn_derivWithin_fst_of_contDiffOn_prod hT hr hEθ_c1).neg.sub
      (continuousOn_derivWithin_snd_of_contDiffOn_prod hT hr hB_c1)).congr fun ⟨τ, s'⟩ hq ↦ by
        simp only [Pi.sub_apply, Pi.neg_apply]; linarith [hamp_θ τ hq.1 s' hq.2]
  · have hc1 : ContinuousOn (fun τ ↦ Eb τ r₁) (Icc 0 s) :=
      (hEθ_c1.continuousOn.comp (continuousOn_id.prodMk (continuousOn_const (c := r₁)))
        (fun τ (hτ : τ ∈ Icc 0 s) ↦ ⟨⟨hτ.1, hτ.2.trans hs.2⟩, ⟨le_rfl, hr.le⟩⟩)).congr
        fun τ (hτ : τ ∈ Icc 0 s) ↦ (hbdry_Eθ τ ⟨hτ.1, hτ.2.trans hs.2⟩).1.symm
    have hc2 : ContinuousOn (fun τ ↦ Eb τ r₂) (Icc 0 s) :=
      (hEθ_c1.continuousOn.comp (continuousOn_id.prodMk (continuousOn_const (c := r₂)))
        (fun τ (hτ : τ ∈ Icc 0 s) ↦ ⟨⟨hτ.1, hτ.2.trans hs.2⟩, ⟨hr.le, le_rfl⟩⟩)).congr
        fun τ (hτ : τ ∈ Icc 0 s) ↦ (hbdry_Eθ τ ⟨hτ.1, hτ.2.trans hs.2⟩).2.symm
    exact ⟨hc1, hc2, fun τ hτ ↦ ⟨(le_supNormIcc_of_continuousOn hc1 hτ).trans (le_max_left _ _),
      (le_supNormIcc_of_continuousOn hc2 hτ).trans (le_max_right _ _)⟩⟩

theorem maxwell_boundary_mag_continuousOn {r₁ r₂ T : ℝ} {B : ℝ → ℝ → ℝ}
    (hr : r₁ < r₂)
    (hB_cont : ContinuousOn (fun q : ℝ × ℝ ↦ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂)) :
    ContinuousOn (fun τ ↦ B τ r₁) (Icc 0 T) ∧ ContinuousOn (fun τ ↦ B τ r₂) (Icc 0 T) :=
  ⟨hB_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := r₁)))
      fun _ hτ ↦ ⟨hτ, ⟨le_rfl, hr.le⟩⟩,
    hB_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := r₂)))
      fun _ hτ ↦ ⟨hτ, ⟨hr.le, le_rfl⟩⟩⟩

private theorem abs_field_le_charPlus_combination {r₁ r₂ T : ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂) :
    |r * Eθ t r + r * B t r| + |r * Eθ t r - r * B t r| ≤
      |charPlus Eθ B (charHitTimeLeft r₁ t r) (r - t + charHitTimeLeft r₁ t r)| +
        |charPlus Eθ B (charHitTimeRight r₂ t r) (r + t - charHitTimeRight r₂ t r)| +
        2 * r₂ * |Eθ (charHitTimeRight r₂ t r) (r + t - charHitTimeRight r₂ t r)| +
        (∫ τ in charHitTimeLeft r₁ t r..t,
          (|B τ (r - t + τ)| + (r - t + τ) * |angularCurrent f τ (r - t + τ)|)) +
        ∫ τ in charHitTimeRight r₂ t r..t,
          (|B τ (r + t - τ)| + (r + t - τ) * |angularCurrent f τ (r + t - τ)|) := by
  have hP1 := charPlus_eq_charFormula hr₁ hr hT hmaxwell t ht r hr_mem
  have hP2 := charMinus_eq_charFormula hr₁ hr hT hmaxwell t ht r hr_mem
  set t₁ : ℝ := charHitTimeLeft r₁ t r
  set t₂ : ℝ := charHitTimeRight r₂ t r
  have ht₁_mem := charHitTimeLeft_mem_Icc ht.1 hr_mem.1
  have ht₂_mem := charHitTimeRight_mem_Icc ht.1 hr_mem.2
  have hmw := hmaxwell; rw [isMaxwellSolutionOn_def] at hmw
  obtain ⟨_, _, hB_c1, _, _, _, _⟩ := hmw
  obtain ⟨_, _, hjθ_cont, _⟩ := maxwell_initial_and_boundary_bounds hr hT hmaxwell
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ ⟨rfl, rfl⟩)
  have hint1 := abs_line_integral_le hr₁ hB_c1.continuousOn hjθ_cont ht₁_mem.2
    (fun _ hτ ↦ ⟨ht₁_mem.1.trans hτ.1, hτ.2.trans ht.2⟩)
    (fun _ hτ ↦ radius_along_left_mem_Icc hr_mem hτ)
    ((continuousOn_const (c := r - t)).add continuousOn_id)
  have hint2 := abs_line_integral_le hr₁ hB_c1.continuousOn hjθ_cont ht₂_mem.2
    (fun _ hτ ↦ ⟨ht₂_mem.1.trans hτ.1, hτ.2.trans ht.2⟩)
    (fun _ hτ ↦ radius_along_right_mem_Icc hr_mem hτ)
    ((continuousOn_const (c := r + t)).sub continuousOn_id)
  have hP2_rel : |charMinus Eθ B t₂ (r + t - t₂)| ≤
      |charPlus Eθ B t₂ (r + t - t₂)| + 2 * r₂ * |Eθ t₂ (r + t - t₂)| := by
    have h_id : charMinus Eθ B t₂ (r + t - t₂) =
        2 * (r + t - t₂) * Eθ t₂ (r + t - t₂) - charPlus Eθ B t₂ (r + t - t₂) := by
      rw [charPlus_apply, charMinus_apply]; ring
    have hs2 : r + t - t₂ ∈ Icc r₁ r₂ := radius_along_right_mem_Icc hr_mem ⟨le_rfl, ht₂_mem.2⟩
    rw [h_id]
    have htri := abs_sub (2 * (r + t - t₂) * Eθ t₂ (r + t - t₂)) (charPlus Eθ B t₂ (r + t - t₂))
    have h2 : |2 * (r + t - t₂) * Eθ t₂ (r + t - t₂)| ≤ 2 * r₂ * |Eθ t₂ (r + t - t₂)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (hr₁.le.trans hs2.1)]
      exact mul_le_mul_of_nonneg_right (by linarith [hs2.2]) (abs_nonneg _)
    linarith only [htri, h2]
  have hP1_abs : |r * Eθ t r + r * B t r| ≤ |charPlus Eθ B t₁ (r - t + t₁)| +
      ∫ τ in t₁..t, (|B τ (r - t + τ)| + (r - t + τ) * |angularCurrent f τ (r - t + τ)|) := by
    rw [← charPlus_apply, hP1]; exact (abs_add_le _ _).trans (add_le_add_right hint1 _)
  have hP2_abs : |r * Eθ t r - r * B t r| ≤
      |charPlus Eθ B t₂ (r + t - t₂)| + 2 * r₂ * |Eθ t₂ (r + t - t₂)| +
        ∫ τ in t₂..t, (|B τ (r + t - τ)| + (r + t - τ) * |angularCurrent f τ (r + t - τ)|) := by
    rw [← charMinus_apply, hP2]; exact (abs_add_le _ _).trans (add_le_add hP2_rel hint2)
  linarith only [hP1_abs, hP2_abs]

/-- Pointwise characteristic cone estimate for $|B(t, r)|$. -/
theorem abs_B_le_charPlus_sum {r₁ r₂ T : ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂) :
    |B t r| ≤ (1 / (2 * r₁)) *
      (|charPlus Eθ B (charHitTimeLeft r₁ t r) (r - t + charHitTimeLeft r₁ t r)| +
        |charPlus Eθ B (charHitTimeRight r₂ t r) (r + t - charHitTimeRight r₂ t r)| +
        2 * r₂ * |Eθ (charHitTimeRight r₂ t r) (r + t - charHitTimeRight r₂ t r)| +
        (∫ τ in charHitTimeLeft r₁ t r..t,
          (|B τ (r - t + τ)| + (r - t + τ) * |angularCurrent f τ (r - t + τ)|)) +
        ∫ τ in charHitTimeRight r₂ t r..t,
          (|B τ (r + t - τ)| + (r + t - τ) * |angularCurrent f τ (r + t - τ)|)) := by
  have h2B : 2 * r * |B t r| ≤ |r * Eθ t r + r * B t r| + |r * Eθ t r - r * B t r| := by
    have h1 := congrArg abs (show 2 * r * B t r =
      (r * Eθ t r + r * B t r) - (r * Eθ t r - r * B t r) by ring)
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (hr₁.trans_le hr_mem.1).le] at h1
    rw [h1]; exact abs_sub _ _
  have hcomb := abs_field_le_charPlus_combination hr₁ hr hT hmaxwell ht hr_mem
  have h2r : 2 * r₁ * |B t r| ≤ 2 * r * |B t r| := by nlinarith [hr_mem.1, abs_nonneg (B t r)]
  rw [one_div, inv_mul_eq_div, le_div_iff₀' (by positivity)]; linarith only [h2B, hcomb, h2r]

/-- Pointwise characteristic cone estimate for $|E_\theta(t, r)|$. -/
theorem abs_Eθ_le_charPlus_diff {r₁ r₂ T : ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂) :
    |Eθ t r| ≤ (1 / (2 * r₁)) *
      (|charPlus Eθ B (charHitTimeLeft r₁ t r) (r - t + charHitTimeLeft r₁ t r)| +
        |charPlus Eθ B (charHitTimeRight r₂ t r) (r + t - charHitTimeRight r₂ t r)| +
        2 * r₂ * |Eθ (charHitTimeRight r₂ t r) (r + t - charHitTimeRight r₂ t r)| +
        (∫ τ in charHitTimeLeft r₁ t r..t,
          (|B τ (r - t + τ)| + (r - t + τ) * |angularCurrent f τ (r - t + τ)|)) +
        ∫ τ in charHitTimeRight r₂ t r..t,
          (|B τ (r + t - τ)| + (r + t - τ) * |angularCurrent f τ (r + t - τ)|)) := by
  have h2E : 2 * r * |Eθ t r| ≤ |r * Eθ t r + r * B t r| + |r * Eθ t r - r * B t r| := by
    have h1 := congrArg abs (show 2 * r * Eθ t r =
      (r * Eθ t r + r * B t r) + (r * Eθ t r - r * B t r) by ring)
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (hr₁.trans_le hr_mem.1).le] at h1
    rw [h1]; exact abs_add_le _ _
  have hcomb := abs_field_le_charPlus_combination hr₁ hr hT hmaxwell ht hr_mem
  have h2r : 2 * r₁ * |Eθ t r| ≤ 2 * r * |Eθ t r| := by nlinarith [hr_mem.1, abs_nonneg (Eθ t r)]
  rw [one_div, inv_mul_eq_div, le_div_iff₀' (by positivity)]; linarith only [h2E, hcomb, h2r]

theorem abs_char_initial_le {r₁ r₂ : ℝ} {Eθ₀ B₀ : ℝ → ℝ}
    {Eθ B : ℝ → ℝ → ℝ} (hr₁ : 0 < r₁)
    (hEθ₀ : ∀ r ∈ Icc r₁ r₂, Eθ 0 r = Eθ₀ r) (hB₀ : ∀ r ∈ Icc r₁ r₂, B 0 r = B₀ r)
    (hEθ₀_cont : ContinuousOn Eθ₀ (Icc r₁ r₂)) (hB₀_cont : ContinuousOn B₀ (Icc r₁ r₂))
    {s : ℝ} (hs : s ∈ Icc r₁ r₂) :
    |charPlus Eθ B 0 s| ≤ r₂ * (supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂) ∧
    |charMinus Eθ B 0 s| ≤ r₂ * (supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂) := by
  have hs_pos : 0 < s := hr₁.trans_le hs.1
  have hsup := add_le_add (le_supNormIcc_of_continuousOn hEθ₀_cont hs)
    (le_supNormIcc_of_continuousOn hB₀_cont hs)
  have hmul : s * (|Eθ₀ s| + |B₀ s|) ≤ r₂ * (supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂) :=
    mul_le_mul hs.2 hsup (by positivity) (hs_pos.le.trans hs.2)
  constructor
  · rw [charPlus_apply, hEθ₀ s hs, hB₀ s hs]
    have h := abs_add_le (s * Eθ₀ s) (s * B₀ s)
    rw [abs_mul, abs_mul, abs_of_nonneg hs_pos.le] at h; linarith
  · rw [charMinus_apply, hEθ₀ s hs, hB₀ s hs]
    have h := abs_sub (s * Eθ₀ s) (s * B₀ s)
    rw [abs_mul, abs_mul, abs_of_nonneg hs_pos.le] at h; linarith

private theorem abs_crossing_sums_le {r₁ r₂ T s : ℝ} {f : ℝ → ℝ → Vec2 → ℝ} {B : ℝ → ℝ → ℝ}
    {n₁ n₂ : ℕ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hB_cont : ContinuousOn (fun q : ℝ × ℝ ↦ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hj_cont : ContinuousOn (fun q : ℝ × ℝ ↦ angularCurrent f q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂))
    (hs_T : s ∈ Icc 0 T) (hn₁ : ∀ k < n₁, ((2 * (k + 1) : ℕ) : ℝ) * (r₂ - r₁) ≤ s)
    (hn₂ : ∀ k < n₂, ((2 * k + 1 : ℕ) : ℝ) * (r₂ - r₁) ≤ s) :
    let L : ℝ := r₂ - r₁
    |∑ k ∈ Finset.range n₁,
        ∫ τ in (s - (2 * (k + 1) : ℕ) * L)..(s - (2 * k + 1 : ℕ) * L),
          (B τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ) -
            (r₂ - s + (2 * k + 1 : ℕ) * L + τ) *
              angularCurrent f τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ))| ≤
      (∑ k ∈ Finset.range n₁,
        ∫ τ in (s - (2 * (k + 1) : ℕ) * L)..(s - (2 * k + 1 : ℕ) * L),
          (|B τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ)| +
            (r₂ - s + (2 * k + 1 : ℕ) * L + τ) *
              |angularCurrent f τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ)|)) ∧
    |∑ k ∈ Finset.range n₂,
        ∫ τ in (s - (2 * k + 1 : ℕ) * L)..(s - (2 * k : ℕ) * L),
          (B τ (r₁ + s - (2 * k : ℕ) * L - τ) -
            (r₁ + s - (2 * k : ℕ) * L - τ) *
              angularCurrent f τ (r₁ + s - (2 * k : ℕ) * L - τ))| ≤
      ∑ k ∈ Finset.range n₂,
        ∫ τ in (s - (2 * k + 1 : ℕ) * L)..(s - (2 * k : ℕ) * L),
          (|B τ (r₁ + s - (2 * k : ℕ) * L - τ)| +
            (r₁ + s - (2 * k : ℕ) * L - τ) *
              |angularCurrent f τ (r₁ + s - (2 * k : ℕ) * L - τ)|) := by
  have hL : 0 < r₂ - r₁ := sub_pos.mpr hr
  constructor
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hle := hn₁ k (Finset.mem_range.mp hk); push_cast at hle
    have hnn_k : 0 ≤ (2 * (k : ℝ) + 1) * (r₂ - r₁) := by positivity
    refine abs_line_integral_le (a := s - (2 * (k + 1) : ℕ) * (r₂ - r₁))
      (b := s - (2 * k + 1 : ℕ) * (r₂ - r₁))
      (ρ := fun τ ↦ r₂ - s + (2 * k + 1 : ℕ) * (r₂ - r₁) + τ)
      hr₁ hB_cont hj_cont (by push_cast; linarith)
      (fun _ hτ ↦ ⟨by push_cast at hτ; linarith [hτ.1],
        by push_cast at hτ; linarith [hτ.2, hs_T.2]⟩)
      (fun _ hτ ↦ ⟨by push_cast at hτ ⊢; linarith [hτ.1],
        by push_cast at hτ ⊢; linarith [hτ.2]⟩)
      ((continuousOn_const (c := r₂ - s + (2 * k + 1 : ℕ) * (r₂ - r₁))).add continuousOn_id)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hle := hn₂ k (Finset.mem_range.mp hk); push_cast at hle
    have hnn_k : 0 ≤ 2 * (k : ℝ) * (r₂ - r₁) := by positivity
    refine abs_line_integral_le (a := s - (2 * k + 1 : ℕ) * (r₂ - r₁))
      (b := s - (2 * k : ℕ) * (r₂ - r₁))
      (ρ := fun τ ↦ r₁ + s - (2 * k : ℕ) * (r₂ - r₁) - τ)
      hr₁ hB_cont hj_cont (by push_cast; linarith)
      (fun _ hτ ↦ ⟨by push_cast at hτ; linarith [hτ.1],
        by push_cast at hτ; linarith [hτ.2, hs_T.2]⟩)
      (fun _ hτ ↦ ⟨by push_cast at hτ ⊢; linarith [hτ.2],
        by push_cast at hτ ⊢; linarith [hτ.1]⟩)
      ((continuousOn_const (c := r₁ + s - (2 * k : ℕ) * (r₂ - r₁))).sub continuousOn_id)

theorem boundarySupNorm_mono_of_maxwell {r₁ r₂ T : ℝ} {Eb : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr : r₁ < r₂) (hT : 0 < T) (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hbdry_Eθ : ∀ t ∈ Icc 0 T, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ T) :
    boundarySupNorm r₁ r₂ Eb s₁ ≤ boundarySupNorm r₁ r₂ Eb s₂ := by
  obtain ⟨_, _, _, hbnd_all⟩ := maxwell_initial_and_boundary_bounds
    hr hT hmaxwell (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hbdry_Eθ
  obtain ⟨hc1, hc2, _⟩ := hbnd_all s₂ ⟨hs₁.trans hs₁₂, hs₂⟩
  exact max_le_max
    (csSup_le_csSup (isCompact_Icc.bddAbove_image hc1.abs)
      ⟨|Eb 0 r₁|, ⟨0, ⟨le_rfl, hs₁⟩, rfl⟩⟩ (image_mono (Icc_subset_Icc_right hs₁₂)))
    (csSup_le_csSup (isCompact_Icc.bddAbove_image hc2.abs)
      ⟨|Eb 0 r₂|, ⟨0, ⟨le_rfl, hs₁⟩, rfl⟩⟩ (image_mono (Icc_subset_Icc_right hs₁₂)))

/-! ### 2. Reflected wave apex estimates (`\eqref{P+estimates1}`–`\eqref{P+estimates4}`) -/

/-- Reflected wave bound for $|P_+(t_1(t, r), r - t + t_1(t, r))|$ when $M_1 = \lfloor t_1(t, r) /
(r_2 - r_1) \rfloor$ is even. -/
theorem abs_charPlus_apexLeft_even {r₁ r₂ T : ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hEθ₀ : ∀ r ∈ Icc r₁ r₂, Eθ 0 r = Eθ₀ r) (hB₀ : ∀ r ∈ Icc r₁ r₂, B 0 r = B₀ r)
    (hbdry_Eθ : ∀ t ∈ Icc 0 T, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂)
    (heven : Even (reflectionCount r₁ r₂ (charHitTimeLeft r₁ t r))) :
    let L : ℝ := r₂ - r₁
    let s : ℝ := charHitTimeLeft r₁ t r
    let M₁ : ℕ := reflectionCount r₁ r₂ s
    |charPlus Eθ B s (r - t + s)| ≤
      r₂ * (supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂) +
        4 * r₂ * ((M₁ : ℝ) + 1) * boundarySupNorm r₁ r₂ Eb s +
        (∫ τ in (0 : ℝ)..(s - (M₁ : ℝ) * L),
          (|B τ (r₁ + s - (M₁ : ℝ) * L - τ)| +
            (r₁ + s - (M₁ : ℝ) * L - τ) *
              |angularCurrent f τ (r₁ + s - (M₁ : ℝ) * L - τ)|)) +
        (∑ k ∈ Finset.range (M₁ / 2),
          ∫ τ in (s - (2 * (k + 1) : ℕ) * L)..(s - (2 * k + 1 : ℕ) * L),
            (|B τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ)| +
              (r₂ - s + (2 * k + 1 : ℕ) * L + τ) *
                |angularCurrent f τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ)|)) +
        ∑ k ∈ Finset.range (M₁ / 2),
          ∫ τ in (s - (2 * k + 1 : ℕ) * L)..(s - (2 * k : ℕ) * L),
            (|B τ (r₁ + s - (2 * k : ℕ) * L - τ)| +
              (r₁ + s - (2 * k : ℕ) * L - τ) *
                |angularCurrent f τ (r₁ + s - (2 * k : ℕ) * L - τ)|) := by
  dsimp only
  set s : ℝ := charHitTimeLeft r₁ t r
  set L : ℝ := r₂ - r₁
  set M₁ : ℕ := reflectionCount r₁ r₂ s
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hs_mem : s ∈ Icc 0 t := charHitTimeLeft_mem_Icc ht.1 hr_mem.1
  have hs_T : s ∈ Icc 0 T := ⟨hs_mem.1, hs_mem.2.trans ht.2⟩
  have hmw := hmaxwell; rw [isMaxwellSolutionOn_def] at hmw
  obtain ⟨_, _, hB_c1, _, _, _, _⟩ := hmw
  obtain ⟨hEθ₀_cont, hB₀_cont, hjθ_cont, hbnd_all⟩ :=
    maxwell_initial_and_boundary_bounds hr hT hmaxwell hEθ₀ hB₀ hbdry_Eθ
  obtain ⟨_, _, hbnd_le⟩ := hbnd_all s hs_T
  have hL : 0 < L := sub_pos.mpr hr
  have hM_le : (M₁ : ℝ) * L ≤ s := reflectionCount_mul_le hr hs_mem.1
  have hM_lt : s < ((M₁ + 1 : ℕ) : ℝ) * L := lt_succ_reflectionCount_mul hr hs_mem.1
  rcases eq_or_lt_of_le hs_mem.1 with hs0 | hs_pos
  · have hM0 : M₁ = 0 := by dsimp only [M₁]; rw [← hs0, reflectionCount_apply]; simp
    have hinit : |charPlus Eθ B s (r - t + s)| ≤
        r₂ * (supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂) := by
      have hm : r - t + s ∈ Icc r₁ r₂ := radius_along_left_mem_Icc hr_mem ⟨le_rfl, hs_mem.2⟩
      rw [← hs0] at hm ⊢
      exact (abs_char_initial_le hr₁ hEθ₀ hB₀ hEθ₀_cont hB₀_cont hm).1
    rw [hM0]; rw [← hs0] at hinit ⊢
    rw [add_zero] at hinit
    simp only [Nat.cast_zero, zero_mul, sub_zero, intervalIntegral.integral_same, add_zero,
      Nat.zero_div, Finset.range_zero, Finset.sum_empty]
    have hbn := boundarySupNorm_nonneg r₁ r₂ Eb (le_refl (0 : ℝ))
    nlinarith only [hinit, hbn, hr₂]
  · have hs_eq : r - t + s = r₁ := by
      have hm : s = t - r + r₁ := by
        dsimp only [s] at hs_pos ⊢; rw [charHitTimeLeft_apply, max_eq_right_iff]
        by_contra hle; push Not at hle
        rw [charHitTimeLeft_apply, max_eq_left hle.le] at hs_pos; exact lt_irrefl 0 hs_pos
      linarith
    rw [hs_eq, charPlus_r1_even hr₁ hr hT hmaxwell hbdry_Eθ hs_T heven]
    obtain ⟨m, hm⟩ := heven; have hM_eq : M₁ = 2 * m := by dsimp only [M₁]; omega
    have hML_nn : 0 ≤ (M₁ : ℝ) * L := by positivity
    have hinit := (abs_char_initial_le hr₁ hEθ₀ hB₀ hEθ₀_cont hB₀_cont
      (s := s - (M₁ : ℝ) * L + r₁)
      ⟨by linarith, by push_cast at hM_lt; dsimp only [L] at hM_lt ⊢; linarith⟩).2
    have hint0 := abs_line_integral_le (a := 0) (b := s - (M₁ : ℝ) * L)
      (ρ := fun τ ↦ r₁ + s - (M₁ : ℝ) * L - τ) hr₁ hB_c1.continuousOn hjθ_cont (by linarith)
      (fun _ hτ ↦ ⟨hτ.1, by linarith [hτ.2, hs_T.2]⟩)
      (fun _ hτ ↦ ⟨by linarith [hτ.2],
        by push_cast at hM_lt; dsimp only [L] at hM_lt ⊢; linarith [hτ.1]⟩)
      ((continuousOn_const (c := r₁ + s - (M₁ : ℝ) * L)).sub continuousOn_id)
    have hsum1 : |∑ k ∈ Finset.range (M₁ / 2 + 1), Eb (s - (2 * k : ℕ) * L) r₁| ≤
        ((M₁ / 2 + 1 : ℕ) : ℝ) * boundarySupNorm r₁ r₂ Eb s := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hb : ∀ k ∈ Finset.range (M₁ / 2 + 1),
          |Eb (s - (2 * k : ℕ) * L) r₁| ≤ boundarySupNorm r₁ r₂ Eb s := fun k hk ↦ by
        have hk' : 2 * k ≤ M₁ := by rw [Finset.mem_range] at hk; omega
        have hnn : 0 ≤ ((2 * k : ℕ) : ℝ) * L := by positivity
        exact (hbnd_le _ ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr hk') hL.le).trans hM_le), by linarith⟩).1
      simpa using Finset.sum_le_sum hb
    have hsum2 : |∑ k ∈ Finset.range (M₁ / 2), Eb (s - (2 * k + 1 : ℕ) * L) r₂| ≤
        ((M₁ / 2 : ℕ) : ℝ) * boundarySupNorm r₁ r₂ Eb s := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hb : ∀ k ∈ Finset.range (M₁ / 2),
          |Eb (s - (2 * k + 1 : ℕ) * L) r₂| ≤ boundarySupNorm r₁ r₂ Eb s := fun k hk ↦ by
        have hk' : 2 * k + 1 ≤ M₁ := by rw [Finset.mem_range] at hk; omega
        have hnn : 0 ≤ ((2 * k + 1 : ℕ) : ℝ) * L := by positivity
        exact (hbnd_le _ ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr hk') hL.le).trans hM_le), by linarith⟩).2
      simpa using Finset.sum_le_sum hb
    obtain ⟨hint_k1, hint_k2⟩ := abs_crossing_sums_le hr₁ hr hB_c1.continuousOn hjθ_cont hs_T
      (n₁ := M₁ / 2) (n₂ := M₁ / 2)
      (fun k hk ↦ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hL.le).trans hM_le)
      (fun k hk ↦ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hL.le).trans hM_le)
    have hbn := boundarySupNorm_nonneg r₁ r₂ Eb hs_mem.1
    have hM_cnt : (2 * r₁) * ((M₁ / 2 + 1 : ℕ) : ℝ) + (2 * r₂) * ((M₁ / 2 : ℕ) : ℝ) ≤
        4 * r₂ * ((M₁ : ℝ) + 1) := by
      have h1r : ((M₁ / 2 + 1 : ℕ) : ℝ) ≤ (M₁ : ℝ) + 1 := by
        exact_mod_cast (show M₁ / 2 + 1 ≤ M₁ + 1 by omega)
      have h2r : ((M₁ / 2 : ℕ) : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (show M₁ / 2 ≤ M₁ by omega)
      nlinarith
    have htri : |-charMinus Eθ B 0 (s - (M₁ : ℝ) * L + r₁) -
        (∫ τ in (0 : ℝ)..(s - (M₁ : ℝ) * L),
          (B τ (r₁ + s - (M₁ : ℝ) * L - τ) -
            (r₁ + s - (M₁ : ℝ) * L - τ) * angularCurrent f τ (r₁ + s - (M₁ : ℝ) * L - τ))) +
        2 * r₁ * (∑ k ∈ Finset.range (M₁ / 2 + 1), Eb (s - (2 * k : ℕ) * L) r₁) -
        2 * r₂ * (∑ k ∈ Finset.range (M₁ / 2), Eb (s - (2 * k + 1 : ℕ) * L) r₂) +
        (∑ k ∈ Finset.range (M₁ / 2),
          ∫ τ in (s - (2 * (k + 1) : ℕ) * L)..(s - (2 * k + 1 : ℕ) * L),
            (B τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ) -
              (r₂ - s + (2 * k + 1 : ℕ) * L + τ) *
                angularCurrent f τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ))) -
        ∑ k ∈ Finset.range (M₁ / 2),
          ∫ τ in (s - (2 * k + 1 : ℕ) * L)..(s - (2 * k : ℕ) * L),
            (B τ (r₁ + s - (2 * k : ℕ) * L - τ) -
              (r₁ + s - (2 * k : ℕ) * L - τ) *
                angularCurrent f τ (r₁ + s - (2 * k : ℕ) * L - τ))| ≤
        |charMinus Eθ B 0 (s - (M₁ : ℝ) * L + r₁)| +
        |∫ τ in (0 : ℝ)..(s - (M₁ : ℝ) * L),
          (B τ (r₁ + s - (M₁ : ℝ) * L - τ) -
            (r₁ + s - (M₁ : ℝ) * L - τ) * angularCurrent f τ (r₁ + s - (M₁ : ℝ) * L - τ))| +
        2 * r₁ * |∑ k ∈ Finset.range (M₁ / 2 + 1), Eb (s - (2 * k : ℕ) * L) r₁| +
        2 * r₂ * |∑ k ∈ Finset.range (M₁ / 2), Eb (s - (2 * k + 1 : ℕ) * L) r₂| +
        |∑ k ∈ Finset.range (M₁ / 2),
          ∫ τ in (s - (2 * (k + 1) : ℕ) * L)..(s - (2 * k + 1 : ℕ) * L),
            (B τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ) -
              (r₂ - s + (2 * k + 1 : ℕ) * L + τ) *
                angularCurrent f τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ))| +
        |∑ k ∈ Finset.range (M₁ / 2),
          ∫ τ in (s - (2 * k + 1 : ℕ) * L)..(s - (2 * k : ℕ) * L),
            (B τ (r₁ + s - (2 * k : ℕ) * L - τ) -
              (r₁ + s - (2 * k : ℕ) * L - τ) *
                angularCurrent f τ (r₁ + s - (2 * k : ℕ) * L - τ))| := by
      have h1 := abs_sub
        (-charMinus Eθ B 0 (s - (M₁ : ℝ) * L + r₁) -
          (∫ τ in (0 : ℝ)..(s - (M₁ : ℝ) * L),
            (B τ (r₁ + s - (M₁ : ℝ) * L - τ) -
              (r₁ + s - (M₁ : ℝ) * L - τ) * angularCurrent f τ (r₁ + s - (M₁ : ℝ) * L - τ))) +
          2 * r₁ * (∑ k ∈ Finset.range (M₁ / 2 + 1), Eb (s - (2 * k : ℕ) * L) r₁) -
          2 * r₂ * (∑ k ∈ Finset.range (M₁ / 2), Eb (s - (2 * k + 1 : ℕ) * L) r₂) +
          ∑ k ∈ Finset.range (M₁ / 2),
            ∫ τ in (s - (2 * (k + 1) : ℕ) * L)..(s - (2 * k + 1 : ℕ) * L),
              (B τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ) -
                (r₂ - s + (2 * k + 1 : ℕ) * L + τ) *
                  angularCurrent f τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ)))
        (∑ k ∈ Finset.range (M₁ / 2),
          ∫ τ in (s - (2 * k + 1 : ℕ) * L)..(s - (2 * k : ℕ) * L),
            (B τ (r₁ + s - (2 * k : ℕ) * L - τ) -
              (r₁ + s - (2 * k : ℕ) * L - τ) *
                angularCurrent f τ (r₁ + s - (2 * k : ℕ) * L - τ)))
      have h2 := abs_add_le
        (-charMinus Eθ B 0 (s - (M₁ : ℝ) * L + r₁) -
          (∫ τ in (0 : ℝ)..(s - (M₁ : ℝ) * L),
            (B τ (r₁ + s - (M₁ : ℝ) * L - τ) -
              (r₁ + s - (M₁ : ℝ) * L - τ) * angularCurrent f τ (r₁ + s - (M₁ : ℝ) * L - τ))) +
          2 * r₁ * (∑ k ∈ Finset.range (M₁ / 2 + 1), Eb (s - (2 * k : ℕ) * L) r₁) -
          2 * r₂ * (∑ k ∈ Finset.range (M₁ / 2), Eb (s - (2 * k + 1 : ℕ) * L) r₂))
        (∑ k ∈ Finset.range (M₁ / 2),
          ∫ τ in (s - (2 * (k + 1) : ℕ) * L)..(s - (2 * k + 1 : ℕ) * L),
            (B τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ) -
              (r₂ - s + (2 * k + 1 : ℕ) * L + τ) *
                angularCurrent f τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ)))
      have h3 := abs_sub
        (-charMinus Eθ B 0 (s - (M₁ : ℝ) * L + r₁) -
          (∫ τ in (0 : ℝ)..(s - (M₁ : ℝ) * L),
            (B τ (r₁ + s - (M₁ : ℝ) * L - τ) -
              (r₁ + s - (M₁ : ℝ) * L - τ) * angularCurrent f τ (r₁ + s - (M₁ : ℝ) * L - τ))) +
          2 * r₁ * (∑ k ∈ Finset.range (M₁ / 2 + 1), Eb (s - (2 * k : ℕ) * L) r₁))
        (2 * r₂ * (∑ k ∈ Finset.range (M₁ / 2), Eb (s - (2 * k + 1 : ℕ) * L) r₂))
      have h4 := abs_add_le
        (-charMinus Eθ B 0 (s - (M₁ : ℝ) * L + r₁) -
          ∫ τ in (0 : ℝ)..(s - (M₁ : ℝ) * L),
            (B τ (r₁ + s - (M₁ : ℝ) * L - τ) -
              (r₁ + s - (M₁ : ℝ) * L - τ) * angularCurrent f τ (r₁ + s - (M₁ : ℝ) * L - τ)))
        (2 * r₁ * (∑ k ∈ Finset.range (M₁ / 2 + 1), Eb (s - (2 * k : ℕ) * L) r₁))
      have h5 := abs_sub (-charMinus Eθ B 0 (s - (M₁ : ℝ) * L + r₁))
        (∫ τ in (0 : ℝ)..(s - (M₁ : ℝ) * L),
          (B τ (r₁ + s - (M₁ : ℝ) * L - τ) -
            (r₁ + s - (M₁ : ℝ) * L - τ) * angularCurrent f τ (r₁ + s - (M₁ : ℝ) * L - τ)))
      rw [abs_neg] at h5
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hr₂.le] at h3
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hr₁.le] at h4
      linarith only [h1, h2, h3, h4, h5]
    have hb_prod : (2 * r₁) * |∑ k ∈ Finset.range (M₁ / 2 + 1), Eb (s - (2 * k : ℕ) * L) r₁| +
        (2 * r₂) * |∑ k ∈ Finset.range (M₁ / 2), Eb (s - (2 * k + 1 : ℕ) * L) r₂| ≤
        4 * r₂ * ((M₁ : ℝ) + 1) * boundarySupNorm r₁ r₂ Eb s := by
      calc (2 * r₁) * |∑ k ∈ Finset.range (M₁ / 2 + 1), Eb (s - (2 * k : ℕ) * L) r₁| +
            (2 * r₂) * |∑ k ∈ Finset.range (M₁ / 2), Eb (s - (2 * k + 1 : ℕ) * L) r₂|
          ≤ (2 * r₁) * (((M₁ / 2 + 1 : ℕ) : ℝ) * boundarySupNorm r₁ r₂ Eb s) +
              (2 * r₂) * (((M₁ / 2 : ℕ) : ℝ) * boundarySupNorm r₁ r₂ Eb s) :=
            add_le_add (mul_le_mul_of_nonneg_left hsum1 (by positivity))
              (mul_le_mul_of_nonneg_left hsum2 (by positivity))
        _ = ((2 * r₁) * ((M₁ / 2 + 1 : ℕ) : ℝ) + (2 * r₂) * ((M₁ / 2 : ℕ) : ℝ)) *
              boundarySupNorm r₁ r₂ Eb s := by ring
        _ ≤ (4 * r₂ * ((M₁ : ℝ) + 1)) * boundarySupNorm r₁ r₂ Eb s :=
            mul_le_mul_of_nonneg_right hM_cnt hbn
    dsimp only [M₁, L] at htri hinit hint0 hb_prod hint_k1 hint_k2 ⊢
    linarith only [htri, hinit, hint0, hb_prod, hint_k1, hint_k2]

/-- Reflected wave bound for $|P_+(t_1(t, r), r - t + t_1(t, r))|$ when $M_1 = \lfloor t_1(t, r) /
(r_2 - r_1) \rfloor$ is odd. -/
theorem abs_charPlus_apexLeft_odd {r₁ r₂ T : ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hEθ₀ : ∀ r ∈ Icc r₁ r₂, Eθ 0 r = Eθ₀ r) (hB₀ : ∀ r ∈ Icc r₁ r₂, B 0 r = B₀ r)
    (hbdry_Eθ : ∀ t ∈ Icc 0 T, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂)
    (hodd : Odd (reflectionCount r₁ r₂ (charHitTimeLeft r₁ t r))) :
    let L : ℝ := r₂ - r₁
    let s : ℝ := charHitTimeLeft r₁ t r
    let M₁ : ℕ := reflectionCount r₁ r₂ s
    |charPlus Eθ B s (r - t + s)| ≤
      r₂ * (supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂) +
        4 * r₂ * ((M₁ : ℝ) + 1) * boundarySupNorm r₁ r₂ Eb s +
        (∫ τ in (0 : ℝ)..(s - (M₁ : ℝ) * L),
          (|B τ (r₂ - s + (M₁ : ℝ) * L + τ)| +
            (r₂ - s + (M₁ : ℝ) * L + τ) *
              |angularCurrent f τ (r₂ - s + (M₁ : ℝ) * L + τ)|)) +
        (∑ k ∈ Finset.range ((M₁ - 1) / 2),
          ∫ τ in (s - (2 * (k + 1) : ℕ) * L)..(s - (2 * k + 1 : ℕ) * L),
            (|B τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ)| +
              (r₂ - s + (2 * k + 1 : ℕ) * L + τ) *
                |angularCurrent f τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ)|)) +
        ∑ k ∈ Finset.range ((M₁ - 1) / 2 + 1),
          ∫ τ in (s - (2 * k + 1 : ℕ) * L)..(s - (2 * k : ℕ) * L),
            (|B τ (r₁ + s - (2 * k : ℕ) * L - τ)| +
              (r₁ + s - (2 * k : ℕ) * L - τ) *
                |angularCurrent f τ (r₁ + s - (2 * k : ℕ) * L - τ)|) := by
  dsimp only
  set s : ℝ := charHitTimeLeft r₁ t r
  set L : ℝ := r₂ - r₁
  set M₁ : ℕ := reflectionCount r₁ r₂ s
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hs_mem : s ∈ Icc 0 t := charHitTimeLeft_mem_Icc ht.1 hr_mem.1
  have hs_T : s ∈ Icc 0 T := ⟨hs_mem.1, hs_mem.2.trans ht.2⟩
  obtain ⟨m, hm⟩ := hodd; have hM_eq : M₁ = 2 * m + 1 := by dsimp only [M₁]; omega
  have hL : 0 < L := sub_pos.mpr hr
  have hM_le : (M₁ : ℝ) * L ≤ s := reflectionCount_mul_le hr hs_mem.1
  have hM_lt : s < ((M₁ + 1 : ℕ) : ℝ) * L := lt_succ_reflectionCount_mul hr hs_mem.1
  have hML_nn : 0 ≤ (M₁ : ℝ) * L := by positivity
  have hs_pos : 0 < s := by
    have : (1 : ℝ) * L ≤ (M₁ : ℝ) * L :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1 ≤ M₁ by omega)) hL.le
    linarith
  have hs_eq : r - t + s = r₁ := by
    have hm' : s = t - r + r₁ := by
      dsimp only [s] at hs_pos ⊢; rw [charHitTimeLeft_apply, max_eq_right_iff]
      by_contra hle; push Not at hle
      rw [charHitTimeLeft_apply, max_eq_left hle.le] at hs_pos; exact lt_irrefl 0 hs_pos
    linarith
  have hmw := hmaxwell; rw [isMaxwellSolutionOn_def] at hmw
  obtain ⟨_, _, hB_c1, _, _, _, _⟩ := hmw
  obtain ⟨hEθ₀_cont, hB₀_cont, hjθ_cont, hbnd_all⟩ :=
    maxwell_initial_and_boundary_bounds hr hT hmaxwell hEθ₀ hB₀ hbdry_Eθ
  obtain ⟨_, _, hbnd_le⟩ := hbnd_all s hs_T
  rw [hs_eq, charPlus_r1_odd hr₁ hr hT hmaxwell hbdry_Eθ hs_T ⟨m, hm⟩]
  have hinit := (abs_char_initial_le hr₁ hEθ₀ hB₀ hEθ₀_cont hB₀_cont
    (s := r₂ - s + (M₁ : ℝ) * L)
    ⟨by push_cast at hM_lt; dsimp only [L] at hM_lt ⊢; linarith, by linarith⟩).1
  have hint0 := abs_line_integral_le (a := 0) (b := s - (M₁ : ℝ) * L)
    (ρ := fun τ ↦ r₂ - s + (M₁ : ℝ) * L + τ) hr₁ hB_c1.continuousOn hjθ_cont (by linarith)
    (fun _ hτ ↦ ⟨hτ.1, by linarith [hτ.2, hs_T.2]⟩)
    (fun _ hτ ↦ ⟨by push_cast at hM_lt; dsimp only [L] at hM_lt ⊢; linarith [hτ.1],
      by linarith [hτ.2]⟩)
    ((continuousOn_const (c := r₂ - s + (M₁ : ℝ) * L)).add continuousOn_id)
  have hsum1 : |∑ k ∈ Finset.range ((M₁ - 1) / 2 + 1), Eb (s - (2 * k : ℕ) * L) r₁| ≤
      (((M₁ - 1) / 2 + 1 : ℕ) : ℝ) * boundarySupNorm r₁ r₂ Eb s := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hb : ∀ k ∈ Finset.range ((M₁ - 1) / 2 + 1),
        |Eb (s - (2 * k : ℕ) * L) r₁| ≤ boundarySupNorm r₁ r₂ Eb s := fun k hk ↦ by
      have hk' : 2 * k ≤ M₁ := by rw [Finset.mem_range] at hk; omega
      have hnn : 0 ≤ ((2 * k : ℕ) : ℝ) * L := by positivity
      exact (hbnd_le _ ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hk') hL.le).trans hM_le), by linarith⟩).1
    simpa using Finset.sum_le_sum hb
  have hsum2 : |∑ k ∈ Finset.range ((M₁ - 1) / 2 + 1), Eb (s - (2 * k + 1 : ℕ) * L) r₂| ≤
      (((M₁ - 1) / 2 + 1 : ℕ) : ℝ) * boundarySupNorm r₁ r₂ Eb s := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hb : ∀ k ∈ Finset.range ((M₁ - 1) / 2 + 1),
        |Eb (s - (2 * k + 1 : ℕ) * L) r₂| ≤ boundarySupNorm r₁ r₂ Eb s := fun k hk ↦ by
      have hk' : 2 * k + 1 ≤ M₁ := by rw [Finset.mem_range] at hk; omega
      have hnn : 0 ≤ ((2 * k + 1 : ℕ) : ℝ) * L := by positivity
      exact (hbnd_le _ ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hk') hL.le).trans hM_le), by linarith⟩).2
    simpa using Finset.sum_le_sum hb
  obtain ⟨hint_k1, hint_k2⟩ := abs_crossing_sums_le hr₁ hr hB_c1.continuousOn hjθ_cont hs_T
    (n₁ := (M₁ - 1) / 2) (n₂ := (M₁ - 1) / 2 + 1)
    (fun k hk ↦ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hL.le).trans hM_le)
    (fun k hk ↦ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hL.le).trans hM_le)
  have hbn := boundarySupNorm_nonneg r₁ r₂ Eb hs_mem.1
  have hM_cnt : (2 * r₁) * (((M₁ - 1) / 2 + 1 : ℕ) : ℝ) +
      (2 * r₂) * (((M₁ - 1) / 2 + 1 : ℕ) : ℝ) ≤ 4 * r₂ * ((M₁ : ℝ) + 1) := by
    have h1r : (((M₁ - 1) / 2 + 1 : ℕ) : ℝ) ≤ (M₁ : ℝ) + 1 := by
      exact_mod_cast (show (M₁ - 1) / 2 + 1 ≤ M₁ + 1 by omega)
    nlinarith
  have htri : |charPlus Eθ B 0 (r₂ - s + (M₁ : ℝ) * L) +
      (∫ τ in (0 : ℝ)..(s - (M₁ : ℝ) * L),
        (B τ (r₂ - s + (M₁ : ℝ) * L + τ) -
          (r₂ - s + (M₁ : ℝ) * L + τ) * angularCurrent f τ (r₂ - s + (M₁ : ℝ) * L + τ))) +
      2 * r₁ * (∑ k ∈ Finset.range ((M₁ - 1) / 2 + 1), Eb (s - (2 * k : ℕ) * L) r₁) -
      2 * r₂ * (∑ k ∈ Finset.range ((M₁ - 1) / 2 + 1), Eb (s - (2 * k + 1 : ℕ) * L) r₂) +
      (∑ k ∈ Finset.range ((M₁ - 1) / 2),
        ∫ τ in (s - (2 * (k + 1) : ℕ) * L)..(s - (2 * k + 1 : ℕ) * L),
          (B τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ) -
            (r₂ - s + (2 * k + 1 : ℕ) * L + τ) *
              angularCurrent f τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ))) -
      ∑ k ∈ Finset.range ((M₁ - 1) / 2 + 1),
        ∫ τ in (s - (2 * k + 1 : ℕ) * L)..(s - (2 * k : ℕ) * L),
          (B τ (r₁ + s - (2 * k : ℕ) * L - τ) -
            (r₁ + s - (2 * k : ℕ) * L - τ) *
              angularCurrent f τ (r₁ + s - (2 * k : ℕ) * L - τ))| ≤
      |charPlus Eθ B 0 (r₂ - s + (M₁ : ℝ) * L)| +
      |∫ τ in (0 : ℝ)..(s - (M₁ : ℝ) * L),
        (B τ (r₂ - s + (M₁ : ℝ) * L + τ) -
          (r₂ - s + (M₁ : ℝ) * L + τ) * angularCurrent f τ (r₂ - s + (M₁ : ℝ) * L + τ))| +
      2 * r₁ * |∑ k ∈ Finset.range ((M₁ - 1) / 2 + 1), Eb (s - (2 * k : ℕ) * L) r₁| +
      2 * r₂ * |∑ k ∈ Finset.range ((M₁ - 1) / 2 + 1), Eb (s - (2 * k + 1 : ℕ) * L) r₂| +
      |∑ k ∈ Finset.range ((M₁ - 1) / 2),
        ∫ τ in (s - (2 * (k + 1) : ℕ) * L)..(s - (2 * k + 1 : ℕ) * L),
          (B τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ) -
            (r₂ - s + (2 * k + 1 : ℕ) * L + τ) *
              angularCurrent f τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ))| +
      |∑ k ∈ Finset.range ((M₁ - 1) / 2 + 1),
        ∫ τ in (s - (2 * k + 1 : ℕ) * L)..(s - (2 * k : ℕ) * L),
          (B τ (r₁ + s - (2 * k : ℕ) * L - τ) -
            (r₁ + s - (2 * k : ℕ) * L - τ) *
              angularCurrent f τ (r₁ + s - (2 * k : ℕ) * L - τ))| := by
    have h1 := abs_sub
      (charPlus Eθ B 0 (r₂ - s + (M₁ : ℝ) * L) +
        (∫ τ in (0 : ℝ)..(s - (M₁ : ℝ) * L),
          (B τ (r₂ - s + (M₁ : ℝ) * L + τ) -
            (r₂ - s + (M₁ : ℝ) * L + τ) * angularCurrent f τ (r₂ - s + (M₁ : ℝ) * L + τ))) +
        2 * r₁ * (∑ k ∈ Finset.range ((M₁ - 1) / 2 + 1), Eb (s - (2 * k : ℕ) * L) r₁) -
        2 * r₂ * (∑ k ∈ Finset.range ((M₁ - 1) / 2 + 1), Eb (s - (2 * k + 1 : ℕ) * L) r₂) +
        ∑ k ∈ Finset.range ((M₁ - 1) / 2),
          ∫ τ in (s - (2 * (k + 1) : ℕ) * L)..(s - (2 * k + 1 : ℕ) * L),
            (B τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ) -
              (r₂ - s + (2 * k + 1 : ℕ) * L + τ) *
                angularCurrent f τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ)))
      (∑ k ∈ Finset.range ((M₁ - 1) / 2 + 1),
        ∫ τ in (s - (2 * k + 1 : ℕ) * L)..(s - (2 * k : ℕ) * L),
          (B τ (r₁ + s - (2 * k : ℕ) * L - τ) -
            (r₁ + s - (2 * k : ℕ) * L - τ) *
              angularCurrent f τ (r₁ + s - (2 * k : ℕ) * L - τ)))
    have h2 := abs_add_le
      (charPlus Eθ B 0 (r₂ - s + (M₁ : ℝ) * L) +
        (∫ τ in (0 : ℝ)..(s - (M₁ : ℝ) * L),
          (B τ (r₂ - s + (M₁ : ℝ) * L + τ) -
            (r₂ - s + (M₁ : ℝ) * L + τ) * angularCurrent f τ (r₂ - s + (M₁ : ℝ) * L + τ))) +
        2 * r₁ * (∑ k ∈ Finset.range ((M₁ - 1) / 2 + 1), Eb (s - (2 * k : ℕ) * L) r₁) -
        2 * r₂ * (∑ k ∈ Finset.range ((M₁ - 1) / 2 + 1), Eb (s - (2 * k + 1 : ℕ) * L) r₂))
      (∑ k ∈ Finset.range ((M₁ - 1) / 2),
        ∫ τ in (s - (2 * (k + 1) : ℕ) * L)..(s - (2 * k + 1 : ℕ) * L),
          (B τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ) -
            (r₂ - s + (2 * k + 1 : ℕ) * L + τ) *
              angularCurrent f τ (r₂ - s + (2 * k + 1 : ℕ) * L + τ)))
    have h3 := abs_sub
      (charPlus Eθ B 0 (r₂ - s + (M₁ : ℝ) * L) +
        (∫ τ in (0 : ℝ)..(s - (M₁ : ℝ) * L),
          (B τ (r₂ - s + (M₁ : ℝ) * L + τ) -
            (r₂ - s + (M₁ : ℝ) * L + τ) * angularCurrent f τ (r₂ - s + (M₁ : ℝ) * L + τ))) +
        2 * r₁ * (∑ k ∈ Finset.range ((M₁ - 1) / 2 + 1), Eb (s - (2 * k : ℕ) * L) r₁))
      (2 * r₂ * (∑ k ∈ Finset.range ((M₁ - 1) / 2 + 1), Eb (s - (2 * k + 1 : ℕ) * L) r₂))
    have h4 := abs_add_le
      (charPlus Eθ B 0 (r₂ - s + (M₁ : ℝ) * L) +
        ∫ τ in (0 : ℝ)..(s - (M₁ : ℝ) * L),
          (B τ (r₂ - s + (M₁ : ℝ) * L + τ) -
            (r₂ - s + (M₁ : ℝ) * L + τ) * angularCurrent f τ (r₂ - s + (M₁ : ℝ) * L + τ)))
      (2 * r₁ * (∑ k ∈ Finset.range ((M₁ - 1) / 2 + 1), Eb (s - (2 * k : ℕ) * L) r₁))
    have h5 := abs_add_le (charPlus Eθ B 0 (r₂ - s + (M₁ : ℝ) * L))
      (∫ τ in (0 : ℝ)..(s - (M₁ : ℝ) * L),
        (B τ (r₂ - s + (M₁ : ℝ) * L + τ) -
          (r₂ - s + (M₁ : ℝ) * L + τ) * angularCurrent f τ (r₂ - s + (M₁ : ℝ) * L + τ)))
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hr₂.le] at h3
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hr₁.le] at h4
    linarith only [h1, h2, h3, h4, h5]
  have hb_prod : (2 * r₁) * |∑ k ∈ Finset.range ((M₁ - 1) / 2 + 1), Eb (s - (2 * k : ℕ) * L) r₁| +
      (2 * r₂) * |∑ k ∈ Finset.range ((M₁ - 1) / 2 + 1), Eb (s - (2 * k + 1 : ℕ) * L) r₂| ≤
      4 * r₂ * ((M₁ : ℝ) + 1) * boundarySupNorm r₁ r₂ Eb s := by
    calc (2 * r₁) * |∑ k ∈ Finset.range ((M₁ - 1) / 2 + 1), Eb (s - (2 * k : ℕ) * L) r₁| +
          (2 * r₂) * |∑ k ∈ Finset.range ((M₁ - 1) / 2 + 1), Eb (s - (2 * k + 1 : ℕ) * L) r₂|
        ≤ (2 * r₁) * (((M₁ - 1) / 2 + 1 : ℕ) : ℝ) * boundarySupNorm r₁ r₂ Eb s +
            (2 * r₂) * (((M₁ - 1) / 2 + 1 : ℕ) : ℝ) * boundarySupNorm r₁ r₂ Eb s :=
          add_le_add
            ((mul_le_mul_of_nonneg_left hsum1 (by positivity)).trans_eq (by ring))
            ((mul_le_mul_of_nonneg_left hsum2 (by positivity)).trans_eq (by ring))
      _ = ((2 * r₁) * (((M₁ - 1) / 2 + 1 : ℕ) : ℝ) +
            (2 * r₂) * (((M₁ - 1) / 2 + 1 : ℕ) : ℝ)) * boundarySupNorm r₁ r₂ Eb s := by ring
      _ ≤ (4 * r₂ * ((M₁ : ℝ) + 1)) * boundarySupNorm r₁ r₂ Eb s :=
          mul_le_mul_of_nonneg_right hM_cnt hbn
  dsimp only [M₁, L] at htri hinit hint0 hb_prod hint_k1 hint_k2 ⊢
  linarith only [htri, hinit, hint0, hb_prod, hint_k1, hint_k2]

/-- Reflected wave bound for $|P_+(t_2(t, r), r + t - t_2(t, r))|$ when $M_2 = \lfloor t_2(t, r) /
(r_2 - r_1) \rfloor$ is even. -/
theorem abs_charPlus_apexRight_even {r₁ r₂ T : ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hEθ₀ : ∀ r ∈ Icc r₁ r₂, Eθ 0 r = Eθ₀ r) (hB₀ : ∀ r ∈ Icc r₁ r₂, B 0 r = B₀ r)
    (hbdry_Eθ : ∀ t ∈ Icc 0 T, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂)
    (heven : Even (reflectionCount r₁ r₂ (charHitTimeRight r₂ t r))) :
    let L : ℝ := r₂ - r₁
    let s : ℝ := charHitTimeRight r₂ t r
    let M₂ : ℕ := reflectionCount r₁ r₂ s
    |charPlus Eθ B s (r + t - s)| ≤
      r₂ * (supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂) +
        4 * r₂ * ((M₂ : ℝ) + 1) * boundarySupNorm r₁ r₂ Eb s +
        (∫ τ in (0 : ℝ)..(s - (M₂ : ℝ) * L),
          (|B τ (r₂ - s + (M₂ : ℝ) * L + τ)| +
            (r₂ - s + (M₂ : ℝ) * L + τ) *
              |angularCurrent f τ (r₂ - s + (M₂ : ℝ) * L + τ)|)) +
        (∑ k ∈ Finset.range (M₂ / 2),
          ∫ τ in (s - (2 * k + 1 : ℕ) * L)..(s - (2 * k : ℕ) * L),
            (|B τ (r₂ - s + (2 * k : ℕ) * L + τ)| +
              (r₂ - s + (2 * k : ℕ) * L + τ) *
                |angularCurrent f τ (r₂ - s + (2 * k : ℕ) * L + τ)|)) +
        ∑ k ∈ Finset.range (M₂ / 2),
          ∫ τ in (s - (2 * (k + 1) : ℕ) * L)..(s - (2 * k + 1 : ℕ) * L),
            (|B τ (r₁ + s - (2 * k + 1 : ℕ) * L - τ)| +
              (r₁ + s - (2 * k + 1 : ℕ) * L - τ) *
                |angularCurrent f τ (r₁ + s - (2 * k + 1 : ℕ) * L - τ)|) := by
  dsimp only
  set s : ℝ := charHitTimeRight r₂ t r
  set L : ℝ := r₂ - r₁
  set M₂ : ℕ := reflectionCount r₁ r₂ s
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hs_mem : s ∈ Icc 0 t := charHitTimeRight_mem_Icc ht.1 hr_mem.2
  have hs_T : s ∈ Icc 0 T := ⟨hs_mem.1, hs_mem.2.trans ht.2⟩
  obtain ⟨m, hm⟩ := heven; have hM_eq : M₂ = 2 * m := by dsimp only [M₂]; omega
  have hmw := hmaxwell; rw [isMaxwellSolutionOn_def] at hmw
  obtain ⟨_, _, hB_c1, _, _, _, _⟩ := hmw
  obtain ⟨hEθ₀_cont, hB₀_cont, hjθ_cont, _⟩ :=
    maxwell_initial_and_boundary_bounds hr hT hmaxwell hEθ₀ hB₀ hbdry_Eθ
  rcases eq_or_lt_of_le hs_mem.1 with hs0 | hs_pos
  · have hM0 : M₂ = 0 := by dsimp only [M₂]; rw [← hs0, reflectionCount_apply]; simp
    have hinit : |charPlus Eθ B s (r + t - s)| ≤
        r₂ * (supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂) := by
      have hm : r + t - s ∈ Icc r₁ r₂ := radius_along_right_mem_Icc hr_mem ⟨le_rfl, hs_mem.2⟩
      rw [← hs0] at hm ⊢
      exact (abs_char_initial_le hr₁ hEθ₀ hB₀ hEθ₀_cont hB₀_cont hm).1
    rw [hM0]; rw [← hs0] at hinit ⊢
    rw [sub_zero] at hinit
    simp only [Nat.cast_zero, zero_mul, sub_zero, intervalIntegral.integral_same, add_zero,
      Nat.zero_div, Finset.range_zero, Finset.sum_empty]
    have hbn := boundarySupNorm_nonneg r₁ r₂ Eb (le_refl (0 : ℝ))
    nlinarith only [hinit, hbn, hr₂]
  · have hL : 0 < L := sub_pos.mpr hr
    have hs_eq : r + t - s = r₂ := by
      have hm' : s = t - r₂ + r := by
        dsimp only [s] at hs_pos ⊢; rw [charHitTimeRight_apply, max_eq_right_iff]
        by_contra hle; push Not at hle
        rw [charHitTimeRight_apply, max_eq_left hle.le] at hs_pos; exact lt_irrefl 0 hs_pos
      linarith
    have hM_le : (M₂ : ℝ) * L ≤ s := reflectionCount_mul_le hr hs_mem.1
    have hM_lt : s < ((M₂ + 1 : ℕ) : ℝ) * L := lt_succ_reflectionCount_mul hr hs_mem.1
    by_cases h2_le : 2 ≤ M₂
    · have h1L : L ≤ s := by
        have : (1 : ℝ) * L ≤ (M₂ : ℝ) * L :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1 ≤ M₂ by omega)) hL.le
        linarith
      have hs1 : s - L ∈ Icc 0 T := ⟨by linarith, by linarith [hs_T.2]⟩
      have hw : reflectionCount r₁ r₂ (s - L) + 1 = M₂ := reflectionCount_sub_width hr h1L
      have ht1 : charHitTimeLeft r₁ (s - L) r₁ = s - L := by
        rw [charHitTimeLeft_apply, max_eq_right (by linarith [hs1.1])]; ring
      have hleft := abs_charPlus_apexLeft_odd hr₁ hr hT hmaxwell hEθ₀ hB₀ hbdry_Eθ
        hs1 ⟨le_rfl, hr.le⟩ (by rw [ht1]; refine ⟨m - 1, by omega⟩)
      dsimp only at hleft; rw [ht1, show r₁ - (s - L) + (s - L) = r₁ by ring,
        show reflectionCount r₁ r₂ (s - L) = M₂ - 1 by omega] at hleft
      rw [hs_eq, charPlus_r2_of_ge hr₁ hr hT hmaxwell hs_T h1L]
      have hr₂ : 0 < r₂ := hr₁.trans hr
      have hint_top := abs_line_integral_le (a := s - L) (b := s) (ρ := fun τ ↦ r₂ - s + τ)
        hr₁ hB_c1.continuousOn hjθ_cont (by linarith)
        (fun _ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2, hs_T.2]⟩)
        (fun _ hτ ↦ ⟨by dsimp only [L] at hτ ⊢; linarith [hτ.1], by linarith [hτ.2]⟩)
        ((continuousOn_const (c := r₂ - s)).add continuousOn_id)
      change _ ≤ _ + _ + (∫ τ in (0 : ℝ)..(s - L - ((M₂ - 1 : ℕ) : ℝ) * L),
          (|B τ (r₂ - (s - L) + ((M₂ - 1 : ℕ) : ℝ) * L + τ)| +
            (r₂ - (s - L) + ((M₂ - 1 : ℕ) : ℝ) * L + τ) *
              |angularCurrent f τ (r₂ - (s - L) + ((M₂ - 1 : ℕ) : ℝ) * L + τ)|)) +
        (∑ k ∈ Finset.range ((M₂ - 1 - 1) / 2),
          ∫ τ in (s - L - (2 * (k + 1) : ℕ) * L)..(s - L - (2 * k + 1 : ℕ) * L),
            (|B τ (r₂ - (s - L) + (2 * k + 1 : ℕ) * L + τ)| +
              (r₂ - (s - L) + (2 * k + 1 : ℕ) * L + τ) *
                |angularCurrent f τ (r₂ - (s - L) + (2 * k + 1 : ℕ) * L + τ)|)) +
        ∑ k ∈ Finset.range ((M₂ - 1 - 1) / 2 + 1),
          ∫ τ in (s - L - (2 * k + 1 : ℕ) * L)..(s - L - (2 * k : ℕ) * L),
            (|B τ (r₁ + (s - L) - (2 * k : ℕ) * L - τ)| +
              (r₁ + (s - L) - (2 * k : ℕ) * L - τ) *
                |angularCurrent f τ (r₁ + (s - L) - (2 * k : ℕ) * L - τ)|) at hleft
      have hcast_M : ((M₂ - 1 : ℕ) : ℝ) + 1 = (M₂ : ℝ) := by
        exact_mod_cast (show M₂ - 1 + 1 = M₂ by omega)
      have hM_div : M₂ / 2 = (M₂ - 1 - 1) / 2 + 1 := by omega
      rw [hM_div, Finset.sum_range_succ' (fun k ↦
        ∫ τ in (s - (2 * k + 1 : ℕ) * L)..(s - (2 * k : ℕ) * L),
          (|B τ (r₂ - s + (2 * k : ℕ) * L + τ)| +
            (r₂ - s + (2 * k : ℕ) * L + τ) *
              |angularCurrent f τ (r₂ - s + (2 * k : ℕ) * L + τ)|))]
      have hshift : ∀ n : ℕ, s - L - (n : ℝ) * L = s - ((n + 1 : ℕ) : ℝ) * L :=
        fun n ↦ by push_cast; ring
      have ha1 : ∀ (n : ℕ) (τ : ℝ),
          r₂ - (s - L) + (n : ℝ) * L + τ = r₂ - s + ((n + 1 : ℕ) : ℝ) * L + τ :=
        fun n τ ↦ by push_cast; ring
      have ha2 : ∀ (n : ℕ) (τ : ℝ),
          r₁ + (s - L) - (n : ℝ) * L - τ = r₁ + s - ((n + 1 : ℕ) : ℝ) * L - τ :=
        fun n τ ↦ by push_cast; ring
      have hi3 : ∀ k : ℕ, 2 * k + 1 + 1 = 2 * (k + 1) := fun k ↦ by omega
      rw [show s - L - ((M₂ - 1 : ℕ) : ℝ) * L = s - (M₂ : ℝ) * L by nlinarith,
        show r₂ - (s - L) + ((M₂ - 1 : ℕ) : ℝ) * L = r₂ - s + (M₂ : ℝ) * L by nlinarith] at hleft
      simp_rw [hshift, ha1, ha2, hi3] at hleft
      simp only [mul_zero, Nat.cast_zero, zero_mul, sub_zero, add_zero, zero_add, Nat.cast_one,
        one_mul]
      have hbn_le :=
        boundarySupNorm_mono_of_maxwell hr hT hmaxwell hbdry_Eθ hs1.1 (by linarith) hs_T.2
      have hbnd_prod : 4 * r₂ * (((M₂ - 1 : ℕ) : ℝ) + 1) * boundarySupNorm r₁ r₂ Eb (s - L) ≤
          4 * r₂ * ((M₂ : ℝ) + 1) * boundarySupNorm r₁ r₂ Eb s :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hbn_le
          (boundarySupNorm_nonneg r₁ r₂ Eb hs1.1) (by positivity)
      have htri := (abs_add_le _ _).trans (add_le_add hleft hint_top)
      change |charPlus Eθ B (s - (r₂ - r₁)) r₁ + _| ≤ _ at htri
      linarith only [htri, hbnd_prod]
    · have hr₂ : 0 < r₂ := hr₁.trans hr
      have hM0 : M₂ = 0 := by omega
      have hlt_L : s < L := by rw [hM0] at hM_lt; push_cast at hM_lt; linarith
      rw [hs_eq, charPlus_r2_of_lt hr₁ hr hT hmaxwell hs_T hlt_L, hM0]
      simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero, Nat.zero_div, Finset.range_zero,
        Finset.sum_empty]
      have hinit := (abs_char_initial_le hr₁ hEθ₀ hB₀ hEθ₀_cont hB₀_cont
        (s := r₂ - s) ⟨by dsimp only [L] at hlt_L; linarith, by linarith⟩).1
      have hint0 := abs_line_integral_le (a := 0) (b := s) (ρ := fun τ ↦ r₂ - s + τ)
        hr₁ hB_c1.continuousOn hjθ_cont hs_mem.1
        (fun _ hτ ↦ ⟨hτ.1, hτ.2.trans hs_T.2⟩)
        (fun _ hτ ↦ ⟨by dsimp only [L] at hlt_L; linarith [hτ.1], by linarith [hτ.2]⟩)
        ((continuousOn_const (c := r₂ - s)).add continuousOn_id)
      have htri := (abs_add_le _ _).trans (add_le_add hinit hint0)
      have hpos : 0 ≤ 4 * r₂ * ((0 : ℝ) + 1) * boundarySupNorm r₁ r₂ Eb s :=
        mul_nonneg (by positivity) (boundarySupNorm_nonneg r₁ r₂ Eb hs_mem.1)
      linarith only [htri, hpos]

/-- Reflected wave bound for $|P_+(t_2(t, r), r + t - t_2(t, r))|$ when $M_2 = \lfloor t_2(t, r) /
(r_2 - r_1) \rfloor$ is odd. -/
theorem abs_charPlus_apexRight_odd {r₁ r₂ T : ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hEθ₀ : ∀ r ∈ Icc r₁ r₂, Eθ 0 r = Eθ₀ r) (hB₀ : ∀ r ∈ Icc r₁ r₂, B 0 r = B₀ r)
    (hbdry_Eθ : ∀ t ∈ Icc 0 T, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂)
    (hodd : Odd (reflectionCount r₁ r₂ (charHitTimeRight r₂ t r))) :
    let L : ℝ := r₂ - r₁
    let s : ℝ := charHitTimeRight r₂ t r
    let M₂ : ℕ := reflectionCount r₁ r₂ s
    |charPlus Eθ B s (r + t - s)| ≤
      r₂ * (supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂) +
        4 * r₂ * ((M₂ : ℝ) + 1) * boundarySupNorm r₁ r₂ Eb s +
        (∫ τ in (0 : ℝ)..(s - (M₂ : ℝ) * L),
          (|B τ (r₁ + s - (M₂ : ℝ) * L - τ)| +
            (r₁ + s - (M₂ : ℝ) * L - τ) *
              |angularCurrent f τ (r₁ + s - (M₂ : ℝ) * L - τ)|)) +
        (∑ k ∈ Finset.range ((M₂ - 1) / 2 + 1),
          ∫ τ in (s - (2 * k + 1 : ℕ) * L)..(s - (2 * k : ℕ) * L),
            (|B τ (r₂ - s + (2 * k : ℕ) * L + τ)| +
              (r₂ - s + (2 * k : ℕ) * L + τ) *
                |angularCurrent f τ (r₂ - s + (2 * k : ℕ) * L + τ)|)) +
        ∑ k ∈ Finset.range ((M₂ - 1) / 2),
          ∫ τ in (s - (2 * (k + 1) : ℕ) * L)..(s - (2 * k + 1 : ℕ) * L),
            (|B τ (r₁ + s - (2 * k + 1 : ℕ) * L - τ)| +
              (r₁ + s - (2 * k + 1 : ℕ) * L - τ) *
                |angularCurrent f τ (r₁ + s - (2 * k + 1 : ℕ) * L - τ)|) := by
  dsimp only
  set s : ℝ := charHitTimeRight r₂ t r
  set L : ℝ := r₂ - r₁
  set M₂ : ℕ := reflectionCount r₁ r₂ s
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hs_mem : s ∈ Icc 0 t := charHitTimeRight_mem_Icc ht.1 hr_mem.2
  have hs_T : s ∈ Icc 0 T := ⟨hs_mem.1, hs_mem.2.trans ht.2⟩
  obtain ⟨m, hm⟩ := hodd; have hM_eq : M₂ = 2 * m + 1 := by dsimp only [M₂]; omega
  have hL : 0 < L := sub_pos.mpr hr
  have hM_le : (M₂ : ℝ) * L ≤ s := reflectionCount_mul_le hr hs_mem.1
  have h1L : L ≤ s := by
    have : (1 : ℝ) * L ≤ (M₂ : ℝ) * L :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1 ≤ M₂ by omega)) hL.le
    linarith
  have hs_pos : 0 < s := hL.trans_le h1L
  have hs_eq : r + t - s = r₂ := by
    have hm' : s = t - r₂ + r := by
      dsimp only [s] at hs_pos ⊢; rw [charHitTimeRight_apply, max_eq_right_iff]
      by_contra hle; push Not at hle
      rw [charHitTimeRight_apply, max_eq_left hle.le] at hs_pos; exact lt_irrefl 0 hs_pos
    linarith
  have hmw := hmaxwell; rw [isMaxwellSolutionOn_def] at hmw
  obtain ⟨_, _, hB_c1, _, _, _, _⟩ := hmw
  obtain ⟨_, _, hjθ_cont, _⟩ :=
    maxwell_initial_and_boundary_bounds hr hT hmaxwell hEθ₀ hB₀ hbdry_Eθ
  have hs1 : s - L ∈ Icc 0 T := ⟨by linarith, by linarith [hs_T.2]⟩
  have hw : reflectionCount r₁ r₂ (s - L) + 1 = M₂ := reflectionCount_sub_width hr h1L
  have ht1 : charHitTimeLeft r₁ (s - L) r₁ = s - L := by
    rw [charHitTimeLeft_apply, max_eq_right (by linarith [hs1.1])]; ring
  have hleft := abs_charPlus_apexLeft_even hr₁ hr hT hmaxwell hEθ₀ hB₀ hbdry_Eθ
    hs1 ⟨le_rfl, hr.le⟩ (by rw [ht1]; refine ⟨m, by omega⟩)
  dsimp only at hleft; rw [ht1, show r₁ - (s - L) + (s - L) = r₁ by ring,
    show reflectionCount r₁ r₂ (s - L) = M₂ - 1 by omega] at hleft
  rw [hs_eq, charPlus_r2_of_ge hr₁ hr hT hmaxwell hs_T h1L]
  have hint_top := abs_line_integral_le (a := s - L) (b := s) (ρ := fun τ ↦ r₂ - s + τ)
    hr₁ hB_c1.continuousOn hjθ_cont (by linarith)
    (fun _ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2, hs_T.2]⟩)
    (fun _ hτ ↦ ⟨by dsimp only [L] at hτ ⊢; linarith [hτ.1], by linarith [hτ.2]⟩)
    ((continuousOn_const (c := r₂ - s)).add continuousOn_id)
  change _ ≤ _ + _ + (∫ τ in (0 : ℝ)..(s - L - ((M₂ - 1 : ℕ) : ℝ) * L),
      (|B τ (r₁ + (s - L) - ((M₂ - 1 : ℕ) : ℝ) * L - τ)| +
        (r₁ + (s - L) - ((M₂ - 1 : ℕ) : ℝ) * L - τ) *
          |angularCurrent f τ (r₁ + (s - L) - ((M₂ - 1 : ℕ) : ℝ) * L - τ)|)) +
    (∑ k ∈ Finset.range ((M₂ - 1) / 2),
      ∫ τ in (s - L - (2 * (k + 1) : ℕ) * L)..(s - L - (2 * k + 1 : ℕ) * L),
        (|B τ (r₂ - (s - L) + (2 * k + 1 : ℕ) * L + τ)| +
          (r₂ - (s - L) + (2 * k + 1 : ℕ) * L + τ) *
            |angularCurrent f τ (r₂ - (s - L) + (2 * k + 1 : ℕ) * L + τ)|)) +
    ∑ k ∈ Finset.range ((M₂ - 1) / 2),
      ∫ τ in (s - L - (2 * k + 1 : ℕ) * L)..(s - L - (2 * k : ℕ) * L),
        (|B τ (r₁ + (s - L) - (2 * k : ℕ) * L - τ)| +
          (r₁ + (s - L) - (2 * k : ℕ) * L - τ) *
            |angularCurrent f τ (r₁ + (s - L) - (2 * k : ℕ) * L - τ)|) at hleft
  have hcast_M : ((M₂ - 1 : ℕ) : ℝ) + 1 = (M₂ : ℝ) := by
    exact_mod_cast (show M₂ - 1 + 1 = M₂ by omega)
  rw [Finset.sum_range_succ' (fun k ↦
    ∫ τ in (s - (2 * k + 1 : ℕ) * L)..(s - (2 * k : ℕ) * L),
      (|B τ (r₂ - s + (2 * k : ℕ) * L + τ)| +
        (r₂ - s + (2 * k : ℕ) * L + τ) *
          |angularCurrent f τ (r₂ - s + (2 * k : ℕ) * L + τ)|))]
  have hshift : ∀ n : ℕ, s - L - (n : ℝ) * L = s - ((n + 1 : ℕ) : ℝ) * L :=
    fun n ↦ by push_cast; ring
  have ha1 : ∀ (n : ℕ) (τ : ℝ),
      r₂ - (s - L) + (n : ℝ) * L + τ = r₂ - s + ((n + 1 : ℕ) : ℝ) * L + τ :=
    fun n τ ↦ by push_cast; ring
  have ha2 : ∀ (n : ℕ) (τ : ℝ),
      r₁ + (s - L) - (n : ℝ) * L - τ = r₁ + s - ((n + 1 : ℕ) : ℝ) * L - τ :=
    fun n τ ↦ by push_cast; ring
  have hi3 : ∀ k : ℕ, 2 * k + 1 + 1 = 2 * (k + 1) := fun k ↦ by omega
  rw [show s - L - ((M₂ - 1 : ℕ) : ℝ) * L = s - (M₂ : ℝ) * L by nlinarith,
    show r₁ + (s - L) - ((M₂ - 1 : ℕ) : ℝ) * L = r₁ + s - (M₂ : ℝ) * L by nlinarith] at hleft
  simp_rw [hshift, ha1, ha2, hi3] at hleft
  simp only [mul_zero, Nat.cast_zero, zero_mul, sub_zero, add_zero, zero_add, Nat.cast_one,
    one_mul]
  have hbn_le :=
    boundarySupNorm_mono_of_maxwell hr hT hmaxwell hbdry_Eθ hs1.1 (by linarith) hs_T.2
  have hbnd_prod : 4 * r₂ * (((M₂ - 1 : ℕ) : ℝ) + 1) * boundarySupNorm r₁ r₂ Eb (s - L) ≤
      4 * r₂ * ((M₂ : ℝ) + 1) * boundarySupNorm r₁ r₂ Eb s :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hbn_le
      (boundarySupNorm_nonneg r₁ r₂ Eb hs1.1) (by positivity)
  have htri := (abs_add_le _ _).trans (add_le_add hleft hint_top)
  change |charPlus Eθ B (s - (r₂ - r₁)) r₁ + _| ≤ _ at htri
  linarith only [htri, hbnd_prod]

theorem supNormIcc_slice_continuousOn {a b c d : ℝ} (_hab : a ≤ b) (hcd : c ≤ d)
    {u : ℝ → ℝ → ℝ} (hu : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun τ ↦ supNormIcc (fun r ↦ u τ r) c d) (Icc a b) := by
  have hunif : UniformContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (Icc a b ×ˢ Icc c d) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hu
  rw [Metric.continuousOn_iff]
  intro τ₀ hτ₀ ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun τ hτ hdτ ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 : supNormIcc (fun r ↦ u τ r) c d ≤ supNormIcc (fun r ↦ u τ₀ r) c d + ε / 2 := by
    refine csSup_le ⟨|u τ c|, ⟨c, left_mem_Icc.mpr hcd, rfl⟩⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    have hdiff : |u τ r - u τ₀ r| < ε / 2 := by
      simpa [Real.dist_eq] using hdist (τ, r) ⟨hτ, hr⟩ (τ₀, r) ⟨hτ₀, hr⟩
        (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hdτ, by simpa using hδ⟩)
    have hr0 : |u τ₀ r| ≤ supNormIcc (fun r' ↦ u τ₀ r') c d := le_supNormIcc_of_continuousOn
      (hu.comp ((continuousOn_const (c := τ₀)).prodMk continuousOn_id) fun s hs ↦ ⟨hτ₀, hs⟩) hr
    have habs : |u τ r| - |u τ₀ r| ≤ |u τ r - u τ₀ r| := abs_sub_abs_le_abs_sub _ _
    dsimp only; linarith
  have h2 : supNormIcc (fun r ↦ u τ₀ r) c d ≤ supNormIcc (fun r ↦ u τ r) c d + ε / 2 := by
    refine csSup_le ⟨|u τ₀ c|, ⟨c, left_mem_Icc.mpr hcd, rfl⟩⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    have hdiff : |u τ₀ r - u τ r| < ε / 2 := by
      simpa [Real.dist_eq] using hdist (τ₀, r) ⟨hτ₀, hr⟩ (τ, r) ⟨hτ, hr⟩
        (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨by rwa [dist_comm], by simpa using hδ⟩)
    have hr1 : |u τ r| ≤ supNormIcc (fun r' ↦ u τ r') c d := le_supNormIcc_of_continuousOn
      (hu.comp ((continuousOn_const (c := τ)).prodMk continuousOn_id) fun s hs ↦ ⟨hτ, hs⟩) hr
    have habs : |u τ₀ r| - |u τ r| ≤ |u τ₀ r - u τ r| := abs_sub_abs_le_abs_sub _ _
    dsimp only; linarith
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2111_04583
