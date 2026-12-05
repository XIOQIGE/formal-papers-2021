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

public import Papers.arxiv_2111_04583.ReflectedWaveEstimates

/-!
# Energy-Flux Cone Estimates Along Reflected Characteristics

This module formalizes the energy-flux bounds along backward light cones and multi-bounce
reflected characteristics (`\eqref{2.23}`) from Section 2.2 of Jang, Strain, and Wong
(`arXiv:2111.04583`) under standard Lean axioms, providing the clean boundary-characteristic and
remainder-triangle inequalities consumed by the Grönwall $L^\infty$ estimates.

## Main declarations

- `Papers.«arxiv-2111.04583».initial_energy_integral_le`:
  quadratic upper bound for the initial radial energy $\int_{r_1}^{r_2} r\,e(0, r)\,dr$.
- `Papers.«arxiv-2111.04583».energy_slice_le_init_add_flux`:
  slice energy bound by initial energy plus boundary Poynting flux.
- `Papers.«arxiv-2111.04583».remainder_triangle_bounds`,
  `Papers.«arxiv-2111.04583».full_bounce_cone_bounds`:
  Poynting-cone bounds on single-crossing and remainder-triangle angular current integrals.
- `Papers.«arxiv-2111.04583».abs_char_boundary_le`:
  inductive $M$-bounce bound on $|P_+(s, r_1)|$ and $|P_+(s, r_2)|$ (`\eqref{2.23}`).

## Source correspondence

- Source file: `mainNoColors.tex` (`arXiv:2111.04583`).
- `\eqref{2.23}`: `abs_char_boundary_le`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function MeasureTheory Metric Real Set Topology
open scoped BigOperators ContDiff

/-! ### 1. Initial energy and boundary-flux slice bounds -/

/-- Quadratic upper bound on the initial radial energy $\int_{r_1}^{r_2} r\,e(0, r)\,dr$. -/
theorem initial_energy_integral_le {r₁ r₂ T lam : ℝ} {f₀ : ℝ → Vec2 → ℝ}
    {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb Bext f Er Eθ B)
    (hnonneg : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p)
    (hsupp : ∃ Rp ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    (hbdry : ∀ t ∈ Icc 0 T, ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0) :
    (∫ r' in r₁..r₂, r' * localEnergyDensity f Er Eθ B 0 r') ≤
      (1 / 2) * (r₂ ^ 2 *
        (radialFieldBound r₁ r₂ lam f₀ ^ 2 + supNormIcc Eθ₀ r₁ r₂ ^ 2 +
          supNormIcc B₀ r₁ r₂ ^ 2)) +
        radialEnergyL1 r₁ r₂ f₀ := by
  have hib := hibvp; rw [isVlasovMaxwellIBVPOn_iff] at hib
  obtain ⟨hvlasov, hmaxwell, hf₀, hEθ₀, hB₀, _, hbdry_Eθ, _⟩ := hib
  have hvl := hvlasov; rw [isVlasovSolutionOn_def] at hvl; obtain ⟨hf_c1, _⟩ := hvl
  have hmw := hmaxwell; rw [isMaxwellSolutionOn_def] at hmw
  obtain ⟨hEr_c1, hEθ_c1, hB_c1, _, _, _, _⟩ := hmw
  obtain ⟨hEθ₀_cont, hB₀_cont, _, _⟩ :=
    maxwell_initial_and_boundary_bounds hr hT hmaxwell hEθ₀ hB₀ hbdry_Eθ
  obtain ⟨Rp, hRp, hRp_supp⟩ := hsupp
  have hEr_bnd := abs_radialElectricField_le hr₁ hr hT hibvp hnonneg ⟨Rp, hRp, hRp_supp⟩ hbdry
    0 ⟨le_rfl, hT.le⟩
  have hEr_nn : 0 ≤ radialFieldBound r₁ r₂ lam f₀ :=
    (abs_nonneg _).trans (hEr_bnd r₁ ⟨le_rfl, hr.le⟩)
  have hkin_cont : ContinuousOn (fun r' ↦ ∫ p : Vec2, MeasureTheory.lorentzFactor p * f 0 r' p)
      (Icc r₁ r₂) := by
    refine (continuousOn_integral_vec2_param
      (H := fun t r' p ↦ MeasureTheory.lorentzFactor p * f t r' p) ?_ hRp
      fun t ht r' hr' p hp ↦ by rw [hRp_supp t ht r' hr' p hp, mul_zero]).comp
      ((continuousOn_const (c := (0 : ℝ))).prodMk continuousOn_id)
      fun r' hr' ↦ ⟨⟨le_rfl, hT.le⟩, hr'⟩
    exact (contDiff_lorentzFactor_vec2.continuous.comp
      continuous_snd.snd).continuousOn.fun_mul hf_c1.continuousOn
  have hkin_eq : (∫ r' in r₁..r₂, r' * ∫ p : Vec2, MeasureTheory.lorentzFactor p * f 0 r' p) =
      radialEnergyL1 r₁ r₂ f₀ := by
    rw [radialEnergyL1_apply]
    refine intervalIntegral.integral_congr fun r' hr' ↦ ?_
    rw [uIcc_of_le hr.le] at hr'
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext p
    rw [hf₀ r' hr' p, abs_of_nonneg (hf₀ r' hr' p ▸ hnonneg 0 ⟨le_rfl, hT.le⟩ r' hr' p)]
    ring
  set M_f : ℝ := radialFieldBound r₁ r₂ lam f₀ ^ 2 +
    supNormIcc Eθ₀ r₁ r₂ ^ 2 + supNormIcc B₀ r₁ r₂ ^ 2
  have hM_nn : 0 ≤ M_f := by positivity
  have hf1 : ContinuousOn
      (fun r' ↦ r' * ((1 / 2) * (Er 0 r' ^ 2 + Eθ 0 r' ^ 2 + B 0 r' ^ 2))) (Icc r₁ r₂) :=
    continuousOn_id.fun_mul ((continuousOn_const (c := (1 / 2 : ℝ))).fun_mul
      ((((hEr_c1.continuousOn.pow 2).add (hEθ_c1.continuousOn.pow 2)).add
        (hB_c1.continuousOn.pow 2)).comp
        ((continuousOn_const (c := (0 : ℝ))).prodMk continuousOn_id)
        fun r' hr' ↦ ⟨⟨le_rfl, hT.le⟩, hr'⟩))
  have hsplit : (∫ r' in r₁..r₂, r' * localEnergyDensity f Er Eθ B 0 r') =
      (∫ r' in r₁..r₂, r' * ((1 / 2) * (Er 0 r' ^ 2 + Eθ 0 r' ^ 2 + B 0 r' ^ 2))) +
        ∫ r' in r₁..r₂, r' * ∫ p : Vec2, MeasureTheory.lorentzFactor p * f 0 r' p := by
    have hi1 : IntervalIntegrable
        (fun r' ↦ r' * ((1 / 2) * (Er 0 r' ^ 2 + Eθ 0 r' ^ 2 + B 0 r' ^ 2))) volume r₁ r₂ :=
      hf1.intervalIntegrable_of_Icc (μ := volume) hr.le
    have hi2 : IntervalIntegrable
        (fun r' ↦ r' * ∫ p : Vec2, MeasureTheory.lorentzFactor p * f 0 r' p) volume r₁ r₂ :=
      (continuousOn_id.fun_mul hkin_cont).intervalIntegrable_of_Icc (μ := volume) hr.le
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun r' _ ↦ by rw [localEnergyDensity_apply]; ring
  have hfld_le : (∫ r' in r₁..r₂, r' * ((1 / 2) * (Er 0 r' ^ 2 + Eθ 0 r' ^ 2 + B 0 r' ^ 2))) ≤
      ∫ r' in r₁..r₂, r' * ((1 / 2) * M_f) := by
    refine intervalIntegral.integral_mono_on hr.le
      (hf1.intervalIntegrable_of_Icc (μ := volume) hr.le)
      ((continuousOn_id.fun_mul
        (continuousOn_const (c := (1 / 2) * M_f))).intervalIntegrable_of_Icc (μ := volume) hr.le)
      fun r' hr' ↦ mul_le_mul_of_nonneg_left ?_ (hr₁.le.trans hr'.1)
    have h1 : Er 0 r' ^ 2 ≤ radialFieldBound r₁ r₂ lam f₀ ^ 2 := by
      rw [← sq_abs (Er 0 r')]
      exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hEr_nn]; exact hEr_bnd r' hr')
    have h2 : Eθ 0 r' ^ 2 ≤ supNormIcc Eθ₀ r₁ r₂ ^ 2 := by
      rw [hEθ₀ r' hr', ← sq_abs (Eθ₀ r')]
      exact sq_le_sq.mpr (by
        rw [abs_abs, abs_of_nonneg (supNormIcc_nonneg hr.le)]
        exact le_supNormIcc_of_continuousOn hEθ₀_cont hr')
    have h3 : B 0 r' ^ 2 ≤ supNormIcc B₀ r₁ r₂ ^ 2 := by
      rw [hB₀ r' hr', ← sq_abs (B₀ r')]
      exact sq_le_sq.mpr (by
        rw [abs_abs, abs_of_nonneg (supNormIcc_nonneg hr.le)]
        exact le_supNormIcc_of_continuousOn hB₀_cont hr')
    dsimp only [M_f]; linarith only [h1, h2, h3]
  have hquad : (∫ r' in r₁..r₂, r' * ((1 / 2) * M_f)) ≤ (1 / 2) * (r₂ ^ 2 * M_f) := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    have hsq_le : (r₂ ^ 2 - r₁ ^ 2) / 2 ≤ r₂ ^ 2 / 2 := by nlinarith [sq_nonneg r₁]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) hM_nn]
  rw [hsplit, hkin_eq]
  linarith only [hfld_le, hquad]

/-- Energy at slice time $s \in [0, t]$ bounded by initial energy plus boundary Poynting flux. -/
theorem energy_slice_le_init_add_flux {r₁ r₂ T : ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hvlasov : IsVlasovSolutionOn r₁ r₂ T Bext f Er Eθ B)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hsupp : ∃ Rp ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    (hbdry_f : ∀ t ∈ Icc 0 T, ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0)
    (hbdry_Eθ : ∀ t ∈ Icc 0 T, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 t) :
    (∫ r' in r₁..r₂, r' * localEnergyDensity f Er Eθ B s r') ≤
      (∫ r' in r₁..r₂, r' * localEnergyDensity f Er Eθ B 0 r') +
        r₂ * ∫ τ in (0 : ℝ)..t, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|) := by
  have hs_T : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  rw [radial_energy_identity hr₁ hr hT hvlasov hmaxwell hsupp hbdry_f hbdry_Eθ s hs_T]
  have hmw := hmaxwell; rw [isMaxwellSolutionOn_def] at hmw
  obtain ⟨_, _, hB_c1, _, _, _, _⟩ := hmw
  obtain ⟨_, _, _, hbnd_all⟩ :=
    maxwell_initial_and_boundary_bounds hr hT hmaxwell (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hbdry_Eθ
  obtain ⟨hc1, hc2, _⟩ := hbnd_all T ⟨hT.le, le_rfl⟩
  obtain ⟨hB1, hB2⟩ := maxwell_boundary_mag_continuousOn hr hB_c1.continuousOn
  have hg_cont : ContinuousOn (fun τ ↦ |Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|) (Icc 0 T) :=
    (hc1.abs.fun_mul hB1.abs).add (hc2.abs.fun_mul hB2.abs)
  have hf_cont : ContinuousOn (fun τ ↦ r₂ * Eb τ r₂ * B τ r₂ - r₁ * Eb τ r₁ * B τ r₁) (Icc 0 T) :=
    (((continuousOn_const (c := r₂)).fun_mul hc2).fun_mul hB2).sub
      (((continuousOn_const (c := r₁)).fun_mul hc1).fun_mul hB1)
  have h1 : -(∫ τ in (0 : ℝ)..s, (r₂ * Eb τ r₂ * B τ r₂ - r₁ * Eb τ r₁ * B τ r₁)) ≤
      ∫ τ in (0 : ℝ)..s, r₂ * (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|) := by
    refine (neg_le_abs _).trans ((intervalIntegral.abs_integral_le_integral_abs hs.1).trans ?_)
    refine intervalIntegral.integral_mono_on hs.1
      ((hf_cont.mono (Icc_subset_Icc_right hs_T.2)).abs.intervalIntegrable_of_Icc
        (μ := volume) hs.1)
      (((continuousOn_const (c := r₂)).fun_mul
        (hg_cont.mono (Icc_subset_Icc_right hs_T.2))).intervalIntegrable_of_Icc
        (μ := volume) hs.1) fun τ _ ↦ ?_
    have htri := abs_sub (r₂ * Eb τ r₂ * B τ r₂) (r₁ * Eb τ r₁ * B τ r₁)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hr₁.le.trans hr.le),
      abs_of_nonneg hr₁.le] at htri
    have hr_prod : r₁ * |Eb τ r₁| * |B τ r₁| ≤ r₂ * |Eb τ r₁| * |B τ r₁| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr.le (abs_nonneg _)) (abs_nonneg _)
    linarith only [htri, hr_prod]
  have h2 : (∫ τ in (0 : ℝ)..s, r₂ * (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|)) ≤
      r₂ * ∫ τ in (0 : ℝ)..t, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|) := by
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hr₁.le.trans hr.le)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hg_cont.mono (Icc_subset_Icc_right hs_T.2)).intervalIntegrable_of_Icc (μ := volume) hs.1)
      ((hg_cont.mono (Icc_subset_Icc hs.1 ht.2)).intervalIntegrable_of_Icc (μ := volume) hs.2)
    have hnn : 0 ≤ ∫ τ in s..t, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|) :=
      intervalIntegral.integral_nonneg hs.2 fun τ _ ↦ by positivity
    linarith only [hadj, hnn]
  linarith only [h1, h2]

/-! ### 2. Remainder-triangle, full-bounce, and boundary characteristic energy bounds -/

/-- Poynting-cone bounds on the initial remainder triangles of length `rem ≤ r₂ - r₁`. -/
theorem remainder_triangle_bounds {r₁ r₂ T : ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hvlasov : IsVlasovSolutionOn r₁ r₂ T Bext f Er Eθ B)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hnonneg : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p)
    (hsupp : ∃ Rp ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    (hbdry_f : ∀ t ∈ Icc 0 T, ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0)
    (hbdry_Eθ : ∀ t ∈ Icc 0 T, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂)
    {t rem : ℝ} (ht : t ∈ Icc 0 T) (hrem_nn : 0 ≤ rem) (hrem_t : rem ≤ t)
    (hrem_L : rem ≤ r₂ - r₁) :
    (∫ τ in (0 : ℝ)..rem, (r₁ + rem - τ) * |angularCurrent f τ (r₁ + rem - τ)|) ≤
      (∫ r' in r₁..(r₁ + rem), r' * localEnergyDensity f Er Eθ B 0 r') +
        r₂ * (∫ τ in (0 : ℝ)..rem, |Eb τ r₁| * |B τ r₁|) ∧
    (∫ τ in (0 : ℝ)..rem, (r₂ - rem + τ) * |angularCurrent f τ (r₂ - rem + τ)|) ≤
      (∫ r' in (r₂ - rem)..r₂, r' * localEnergyDensity f Er Eθ B 0 r') +
        r₂ * ∫ τ in (0 : ℝ)..rem, |Eb τ r₂| * |B τ r₂| := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hrem_T : Icc 0 rem ⊆ Icc 0 T := fun _ hτ ↦ ⟨hτ.1, hτ.2.trans (hrem_t.trans ht.2)⟩
  have hcont_eq := localEnergy_continuity_eq hr₁ hr hT hvlasov hmaxwell hsupp
  have hvl := hvlasov; rw [isVlasovSolutionOn_def] at hvl; obtain ⟨hf_c1, _⟩ := hvl
  have hmw := hmaxwell; rw [isMaxwellSolutionOn_def] at hmw
  obtain ⟨hEr_c1, hEθ_c1, hB_c1, _, _, _, _⟩ := hmw
  obtain ⟨_, _, hjθ_cont, hbnd_all⟩ := maxwell_initial_and_boundary_bounds hr hT hmaxwell
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hbdry_Eθ
  obtain ⟨hEb1, hEb2, _⟩ := hbnd_all T ⟨hT.le, le_rfl⟩
  obtain ⟨hB1, hB2⟩ := maxwell_boundary_mag_continuousOn hr hB_c1.continuousOn
  obtain ⟨Rp, hRp, hRp_supp⟩ := hsupp
  have hkin_e : ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ p : Vec2, MeasureTheory.lorentzFactor p * f q.1 q.2 p)
      (Icc 0 T ×ˢ Icc r₁ r₂) :=
    continuousOn_integral_vec2_param
      (H := fun τ r' p ↦ MeasureTheory.lorentzFactor p * f τ r' p)
      ((contDiff_lorentzFactor_vec2.continuous.comp
        continuous_snd.snd).continuousOn.fun_mul hf_c1.continuousOn) hRp
      fun τ hτ r' hr' p hp ↦ by rw [hRp_supp τ hτ r' hr' p hp, mul_zero]
  have hkin_m : ContinuousOn (fun q : ℝ × ℝ ↦ ∫ p : Vec2, p 0 * f q.1 q.2 p)
      (Icc 0 T ×ˢ Icc r₁ r₂) :=
    continuousOn_integral_vec2_param (H := fun τ r' p ↦ p 0 * f τ r' p)
      ((contDiff_coord_zero.continuous.comp
        continuous_snd.snd).continuousOn.fun_mul hf_c1.continuousOn) hRp
      fun τ hτ r' hr' p hp ↦ by rw [hRp_supp τ hτ r' hr' p hp, mul_zero]
  have he_cont : ContinuousOn (fun q : ℝ × ℝ ↦ localEnergyDensity f Er Eθ B q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) :=
    (((continuousOn_const (c := (1 / 2 : ℝ))).fun_mul
      (((hEr_c1.continuousOn.pow 2).add (hEθ_c1.continuousOn.pow 2)).add
        (hB_c1.continuousOn.pow 2))).add hkin_e).congr
      fun q _ ↦ (localEnergyDensity_apply f Er Eθ B q.1 q.2).symm
  have hm_cont : ContinuousOn (fun q : ℝ × ℝ ↦ localPoyntingFlux f Eθ B q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) :=
    (hkin_m.add (hEθ_c1.continuousOn.fun_mul hB_c1.continuousOn)).congr
      fun q _ ↦ (localPoyntingFlux_apply f Eθ B q.1 q.2).symm
  have hdt_kin : ContinuousOn
      (fun q : ℝ × ℝ ↦
        ∫ p : Vec2, MeasureTheory.lorentzFactor p * derivWithin (fun τ ↦ f τ q.2 p) (Icc 0 T) q.1)
      (Icc 0 T ×ˢ Icc r₁ r₂) :=
    continuousOn_integral_vec2_param
      (H := fun τ r' p ↦ MeasureTheory.lorentzFactor p *
        derivWithin (fun σ ↦ f σ r' p) (Icc 0 T) τ)
      ((contDiff_lorentzFactor_vec2.continuous.comp continuous_snd.snd).continuousOn.fun_mul
        (continuousOn_derivWithin_time_phase hr hT hf_c1)) hRp
      fun τ hτ r' hr' p hp ↦ by
        rw [((hasDerivWithinAt_const τ (Icc 0 T) (0 : ℝ)).congr
          (fun σ hσ ↦ hRp_supp σ hσ r' hr' p hp) (hRp_supp τ hτ r' hr' p hp)).derivWithin
          (uniqueDiffOn_Icc hT τ hτ), mul_zero]
  have hd_e : ∀ τ ∈ Icc 0 T, ∀ r' ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun σ ↦ localEnergyDensity f Er Eθ B σ r')
        (Er τ r' * derivWithin (fun σ ↦ Er σ r') (Icc 0 T) τ +
          Eθ τ r' * derivWithin (fun σ ↦ Eθ σ r') (Icc 0 T) τ +
          B τ r' * derivWithin (fun σ ↦ B σ r') (Icc 0 T) τ +
          ∫ p : Vec2, MeasureTheory.lorentzFactor p * derivWithin (fun σ ↦ f σ r' p) (Icc 0 T) τ)
        (Icc 0 T) τ := fun τ hτ r' hr' ↦ by
    have hsq : ∀ {u : ℝ → ℝ → ℝ},
        ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ u q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) →
        HasDerivWithinAt (fun σ ↦ u σ r' ^ 2)
          (2 * u τ r' * derivWithin (fun σ ↦ u σ r') (Icc 0 T) τ) (Icc 0 T) τ := fun {u} hu ↦ by
      have hd := hasDerivWithinAt_fst_of_contDiffOn_prod hT hr hu hτ hr'
      exact (hd.fun_mul hd).congr (fun σ _ ↦ sq (u σ r')) (sq (u τ r')) |>.congr_deriv (by ring)
    exact (((((hsq hEr_c1).add (hsq hEθ_c1)).add (hsq hB_c1)).const_mul (1 / 2 : ℝ)).add
      (hasDerivWithinAt_time_moment hT contDiff_lorentzFactor_vec2.continuous hf_c1 hRp hRp_supp
        hτ hr')).congr (fun σ _ ↦ localEnergyDensity_apply f Er Eθ B σ r')
      (localEnergyDensity_apply f Er Eθ B τ r') |>.congr_deriv (by ring)
  have hde_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ derivWithin (fun σ ↦ localEnergyDensity f Er Eθ B σ q.2) (Icc 0 T) q.1)
      (Icc 0 T ×ˢ Icc r₁ r₂) :=
    ((((hEr_c1.continuousOn.fun_mul
      (continuousOn_derivWithin_fst_of_contDiffOn_prod hT hr hEr_c1)).add
      (hEθ_c1.continuousOn.fun_mul
        (continuousOn_derivWithin_fst_of_contDiffOn_prod hT hr hEθ_c1))).add
      (hB_c1.continuousOn.fun_mul
        (continuousOn_derivWithin_fst_of_contDiffOn_prod hT hr hB_c1))).add hdt_kin).congr
      fun q hq ↦ (hd_e q.1 hq.1 q.2 hq.2).derivWithin (uniqueDiffOn_Icc hT q.1 hq.1)
  have he_deriv : ∀ τ ∈ Icc 0 T, ∀ r' ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun σ ↦ localEnergyDensity f Er Eθ B σ r')
        (derivWithin (fun σ ↦ localEnergyDensity f Er Eθ B σ r') (Icc 0 T) τ) (Icc 0 T) τ :=
    fun τ hτ r' hr' ↦ (hd_e τ hτ r' hr').congr_deriv
      ((hd_e τ hτ r' hr').derivWithin (uniqueDiffOn_Icc hT τ hτ)).symm
  have hrm_deriv : ∀ τ ∈ Icc 0 T, ∀ r' ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun s ↦ s * localPoyntingFlux f Eθ B τ s)
        (derivWithin (fun s ↦ s * localPoyntingFlux f Eθ B τ s) (Icc r₁ r₂) r') (Icc r₁ r₂) r' :=
    fun τ hτ r' hr' ↦ by
      have hrEθ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (fun σ s ↦ s * Eθ σ s) q.1 q.2)
          (Icc 0 T ×ˢ Icc r₁ r₂) := contDiffOn_snd.mul hEθ_c1
      have hd : HasDerivWithinAt
          (fun s ↦ s * (∫ p : Vec2, p 0 * f τ s p) + (s * Eθ τ s) * B τ s)
          (derivWithin (fun s ↦ s * (∫ p : Vec2, p 0 * f τ s p) + (s * Eθ τ s) * B τ s)
            (Icc r₁ r₂) r') (Icc r₁ r₂) r' := by
        have hd0 := ((hasDerivWithinAt_id r' (Icc r₁ r₂)).fun_mul
          (hasDerivWithinAt_radius_moment hr contDiff_coord_zero.continuous hf_c1 hRp hRp_supp hτ
            hr')).add ((hasDerivWithinAt_snd_of_contDiffOn_prod (u := fun σ s ↦ s * Eθ σ s)
            hT hr hrEθ_c1 hτ hr').fun_mul
            (hasDerivWithinAt_snd_of_contDiffOn_prod hT hr hB_c1 hτ hr'))
        exact hd0.congr_deriv (hd0.derivWithin (uniqueDiffOn_Icc hr r' hr')).symm
      have hcongr : EqOn (fun s ↦ s * localPoyntingFlux f Eθ B τ s)
          (fun s ↦ s * (∫ p : Vec2, p 0 * f τ s p) + (s * Eθ τ s) * B τ s) (Icc r₁ r₂) :=
        fun s _ ↦ by dsimp only; rw [localPoyntingFlux_apply]; ring
      have hd' := hd.congr hcongr (hcongr hr')
      exact hd'.congr_deriv (hd'.derivWithin (uniqueDiffOn_Icc hr r' hr')).symm
  have hj_dom : ∀ τ ∈ Icc 0 T, ∀ r' ∈ Icc r₁ r₂,
      |angularCurrent f τ r'| ≤
        localEnergyDensity f Er Eθ B τ r' - localPoyntingFlux f Eθ B τ r' ∧
      |angularCurrent f τ r'| ≤
        localEnergyDensity f Er Eθ B τ r' + localPoyntingFlux f Eθ B τ r' := by
    intro τ hτ r' hr'
    have hf_s : Continuous (fun p : Vec2 ↦ f τ r' p) :=
      (contDiff_momentum_slice hf_c1 hτ hr').continuous
    have hi_abs := integrable_vec2_of_norm_gt (contDiff_relVelTheta.continuous.abs.fun_mul hf_s)
      hRp fun p hp ↦ by rw [hRp_supp τ hτ r' hr' p hp, mul_zero]
    have hi_γ := integrable_vec2_of_norm_gt (contDiff_lorentzFactor_vec2.continuous.fun_mul hf_s)
      hRp fun p hp ↦ by rw [hRp_supp τ hτ r' hr' p hp, mul_zero]
    have hi_p0 := integrable_vec2_of_norm_gt (contDiff_coord_zero.continuous.fun_mul hf_s)
      hRp fun p hp ↦ by rw [hRp_supp τ hτ r' hr' p hp, mul_zero]
    have hi_sub : Integrable
        (fun p : Vec2 ↦ (MeasureTheory.lorentzFactor p - p 0) * f τ r' p) volume :=
      integrable_vec2_of_norm_gt
        ((contDiff_lorentzFactor_vec2.continuous.sub
          contDiff_coord_zero.continuous).fun_mul hf_s)
        hRp fun p hp ↦ by rw [hRp_supp τ hτ r' hr' p hp, mul_zero]
    have hi_add : Integrable
        (fun p : Vec2 ↦ (MeasureTheory.lorentzFactor p + p 0) * f τ r' p) volume :=
      integrable_vec2_of_norm_gt
        ((contDiff_lorentzFactor_vec2.continuous.add
          contDiff_coord_zero.continuous).fun_mul hf_s)
        hRp fun p hp ↦ by rw [hRp_supp τ hτ r' hr' p hp, mul_zero]
    have habs_j : |angularCurrent f τ r'| ≤ ∫ p : Vec2, |relVelTheta p| * f τ r' p := by
      rw [angularCurrent_apply, ← Real.norm_eq_abs]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
      congr 1; ext p; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnonneg τ hτ r' hr' p)]
    have h1 := habs_j.trans (MeasureTheory.integral_mono hi_abs hi_sub fun p ↦
      mul_le_mul_of_nonneg_right
        ((abs_relVelTheta_le_lorentzFactor_sub_abs_coord_zero p).trans
          (by linarith [le_abs_self (p 0)])) (hnonneg τ hτ r' hr' p))
    have h2 := habs_j.trans (MeasureTheory.integral_mono hi_abs hi_add fun p ↦
      mul_le_mul_of_nonneg_right
        ((abs_relVelTheta_le_lorentzFactor_sub_abs_coord_zero p).trans
          (by linarith [neg_le_abs (p 0)])) (hnonneg τ hτ r' hr' p))
    simp_rw [sub_mul] at h1; rw [MeasureTheory.integral_sub hi_γ hi_p0] at h1
    simp_rw [add_mul] at h2; rw [MeasureTheory.integral_add hi_γ hi_p0] at h2
    rw [localEnergyDensity_apply, localPoyntingFlux_apply]
    have hsq1 : 0 ≤ (1 / 2) * (Er τ r' ^ 2 + (Eθ τ r' - B τ r') ^ 2) := by positivity
    have hsq2 : 0 ≤ (1 / 2) * (Er τ r' ^ 2 + (Eθ τ r' + B τ r') ^ 2) := by positivity
    exact ⟨by nlinarith, by nlinarith⟩
  constructor
  · set β : ℝ → ℝ := fun τ ↦ r₁ + rem - τ
    have hβ_mem : ∀ τ ∈ Icc 0 rem, β τ ∈ Icc r₁ r₂ :=
      fun τ hτ ↦ ⟨by dsimp only [β]; linarith [hτ.2], by dsimp only [β]; linarith [hτ.1]⟩
    have hβ_cont : ContinuousOn β (Icc 0 rem) :=
      (continuousOn_const (c := r₁ + rem)).sub continuousOn_id
    have hd_Φ : ∀ τ ∈ Icc 0 rem,
        HasDerivWithinAt (fun σ ↦ ∫ r' in r₁..β σ, r' * localEnergyDensity f Er Eθ B σ r')
          (r₁ * (Eb τ r₁ * B τ r₁) - β τ * (localEnergyDensity f Er Eθ B τ (β τ) +
            localPoyntingFlux f Eθ B τ (β τ))) (Icc 0 rem) τ := fun τ hτ ↦ by
      have hm1 : localPoyntingFlux f Eθ B τ r₁ = Eb τ r₁ * B τ r₁ := by
        rw [localPoyntingFlux_apply, (hbdry_Eθ τ (hrem_T hτ)).1]
        simp [(hbdry_f τ (hrem_T hτ) · |>.1)]
      exact (hasDerivWithinAt_radial_slice_of_continuity_eq hr₁ he_cont hde_cont he_deriv
        hrm_deriv hcont_eq hrem_T hτ (fun _ _ ↦ ⟨le_rfl, hr.le⟩) hβ_mem
        (hasDerivWithinAt_const τ (Icc 0 rem) r₁)
        ((hasDerivWithinAt_id τ (Icc 0 rem)).const_sub (r₁ + rem))).congr_deriv
        (by rw [hm1]; ring)
    have hb_c : ContinuousOn (fun τ ↦ r₁ * (Eb τ r₁ * B τ r₁)) (Icc 0 rem) :=
      (continuousOn_const (c := r₁)).fun_mul ((hEb1.fun_mul hB1).mono hrem_T)
    have hmap_β : MapsTo (fun τ ↦ (τ, β τ)) (Icc 0 rem) (Icc 0 T ×ˢ Icc r₁ r₂) :=
      fun τ hτ ↦ ⟨hrem_T hτ, hβ_mem τ hτ⟩
    have hg_c : ContinuousOn
        (fun τ ↦ β τ * (localEnergyDensity f Er Eθ B τ (β τ) + localPoyntingFlux f Eθ B τ (β τ)))
        (Icc 0 rem) :=
      hβ_cont.fun_mul ((he_cont.comp (continuousOn_id.prodMk hβ_cont) hmap_β).add
        (hm_cont.comp (continuousOn_id.prodMk hβ_cont) hmap_β))
    have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc hrem_nn hd_Φ (hb_c.sub hg_c)
    have hβ_rem : β rem = r₁ := by dsimp only [β]; ring
    have hβ_0 : β 0 = r₁ + rem := by dsimp only [β]; ring
    rw [hβ_rem, hβ_0, intervalIntegral.integral_same,
      intervalIntegral.integral_sub (hb_c.intervalIntegrable_of_Icc (μ := volume) hrem_nn)
        (hg_c.intervalIntegrable_of_Icc (μ := volume) hrem_nn)] at hftc
    have hj_le : (∫ τ in (0 : ℝ)..rem, β τ * |angularCurrent f τ (β τ)|) ≤
        ∫ τ in (0 : ℝ)..rem,
          β τ * (localEnergyDensity f Er Eθ B τ (β τ) + localPoyntingFlux f Eθ B τ (β τ)) :=
      intervalIntegral.integral_mono_on hrem_nn
        ((hβ_cont.fun_mul ((hjθ_cont.comp (continuousOn_id.prodMk hβ_cont)
          hmap_β).abs)).intervalIntegrable_of_Icc (μ := volume) hrem_nn)
        (hg_c.intervalIntegrable_of_Icc (μ := volume) hrem_nn) fun τ hτ ↦
        mul_le_mul_of_nonneg_left (hj_dom τ (hrem_T hτ) (β τ) (hβ_mem τ hτ)).2
          (hr₁.le.trans (hβ_mem τ hτ).1)
    have hfl_le : (∫ τ in (0 : ℝ)..rem, r₁ * (Eb τ r₁ * B τ r₁)) ≤
        r₂ * ∫ τ in (0 : ℝ)..rem, |Eb τ r₁| * |B τ r₁| := by
      rw [← intervalIntegral.integral_const_mul]
      refine (le_abs_self _).trans ((intervalIntegral.abs_integral_le_integral_abs hrem_nn).trans
        (intervalIntegral.integral_mono_on hrem_nn
          (hb_c.abs.intervalIntegrable_of_Icc (μ := volume) hrem_nn)
          (((continuousOn_const (c := r₂)).fun_mul
            ((hEb1.abs.fun_mul hB1.abs).mono hrem_T)).intervalIntegrable_of_Icc
            (μ := volume) hrem_nn) fun τ _ ↦ ?_))
      rw [abs_mul, abs_mul, abs_of_nonneg hr₁.le]
      exact mul_le_mul_of_nonneg_right hr.le (by positivity)
    linarith only [hftc, hj_le, hfl_le]
  · set α : ℝ → ℝ := fun τ ↦ r₂ - rem + τ
    have hα_mem : ∀ τ ∈ Icc 0 rem, α τ ∈ Icc r₁ r₂ :=
      fun τ hτ ↦ ⟨by dsimp only [α]; linarith [hτ.1], by dsimp only [α]; linarith [hτ.2]⟩
    have hα_cont : ContinuousOn α (Icc 0 rem) :=
      (continuousOn_const (c := r₂ - rem)).add continuousOn_id
    have hd_Φ : ∀ τ ∈ Icc 0 rem,
        HasDerivWithinAt (fun σ ↦ ∫ r' in α σ..r₂, r' * localEnergyDensity f Er Eθ B σ r')
          (-(r₂ * (Eb τ r₂ * B τ r₂)) - α τ * (localEnergyDensity f Er Eθ B τ (α τ) -
            localPoyntingFlux f Eθ B τ (α τ))) (Icc 0 rem) τ := fun τ hτ ↦ by
      have hm2 : localPoyntingFlux f Eθ B τ r₂ = Eb τ r₂ * B τ r₂ := by
        rw [localPoyntingFlux_apply, (hbdry_Eθ τ (hrem_T hτ)).2]
        simp [(hbdry_f τ (hrem_T hτ) · |>.2)]
      exact (hasDerivWithinAt_radial_slice_of_continuity_eq hr₁ he_cont hde_cont he_deriv
        hrm_deriv hcont_eq hrem_T hτ hα_mem (fun _ _ ↦ ⟨hr.le, le_rfl⟩)
        ((hasDerivWithinAt_id τ (Icc 0 rem)).const_add (r₂ - rem))
        (hasDerivWithinAt_const τ (Icc 0 rem) r₂)).congr_deriv
        (by rw [hm2]; ring)
    have hb_c : ContinuousOn (fun τ ↦ -(r₂ * (Eb τ r₂ * B τ r₂))) (Icc 0 rem) :=
      ((continuousOn_const (c := r₂)).fun_mul ((hEb2.fun_mul hB2).mono hrem_T)).neg
    have hmap_α : MapsTo (fun τ ↦ (τ, α τ)) (Icc 0 rem) (Icc 0 T ×ˢ Icc r₁ r₂) :=
      fun τ hτ ↦ ⟨hrem_T hτ, hα_mem τ hτ⟩
    have hg_c : ContinuousOn
        (fun τ ↦ α τ * (localEnergyDensity f Er Eθ B τ (α τ) - localPoyntingFlux f Eθ B τ (α τ)))
        (Icc 0 rem) :=
      hα_cont.fun_mul ((he_cont.comp (continuousOn_id.prodMk hα_cont) hmap_α).sub
        (hm_cont.comp (continuousOn_id.prodMk hα_cont) hmap_α))
    have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc hrem_nn hd_Φ (hb_c.sub hg_c)
    have hα_rem : α rem = r₂ := by dsimp only [α]; ring
    have hα_0 : α 0 = r₂ - rem := by dsimp only [α]; ring
    rw [hα_rem, hα_0, intervalIntegral.integral_same,
      intervalIntegral.integral_sub (hb_c.intervalIntegrable_of_Icc (μ := volume) hrem_nn)
        (hg_c.intervalIntegrable_of_Icc (μ := volume) hrem_nn)] at hftc
    have hj_le : (∫ τ in (0 : ℝ)..rem, α τ * |angularCurrent f τ (α τ)|) ≤
        ∫ τ in (0 : ℝ)..rem,
          α τ * (localEnergyDensity f Er Eθ B τ (α τ) - localPoyntingFlux f Eθ B τ (α τ)) :=
      intervalIntegral.integral_mono_on hrem_nn
        ((hα_cont.fun_mul ((hjθ_cont.comp (continuousOn_id.prodMk hα_cont)
          hmap_α).abs)).intervalIntegrable_of_Icc (μ := volume) hrem_nn)
        (hg_c.intervalIntegrable_of_Icc (μ := volume) hrem_nn) fun τ hτ ↦
        mul_le_mul_of_nonneg_left (hj_dom τ (hrem_T hτ) (α τ) (hα_mem τ hτ)).1
          (hr₁.le.trans (hα_mem τ hτ).1)
    have hfl_le : (∫ τ in (0 : ℝ)..rem, -(r₂ * (Eb τ r₂ * B τ r₂))) ≤
        r₂ * ∫ τ in (0 : ℝ)..rem, |Eb τ r₂| * |B τ r₂| := by
      rw [← intervalIntegral.integral_const_mul]
      refine (le_abs_self _).trans ((intervalIntegral.abs_integral_le_integral_abs hrem_nn).trans
        (intervalIntegral.integral_mono_on hrem_nn
          (hb_c.abs.intervalIntegrable_of_Icc (μ := volume) hrem_nn)
          (((continuousOn_const (c := r₂)).fun_mul
            ((hEb2.abs.fun_mul hB2.abs).mono hrem_T)).intervalIntegrable_of_Icc
            (μ := volume) hrem_nn) fun τ _ ↦ ?_))
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hr₂.le]
    linarith only [hftc, hj_le, hfl_le]

/-- Poynting-cone bounds on full crossing intervals $[s - (r_2 - r_1), s]$. -/
theorem full_bounce_cone_bounds {r₁ r₂ T : ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hvlasov : IsVlasovSolutionOn r₁ r₂ T Bext f Er Eθ B)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hnonneg : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p)
    (hsupp : ∃ Rp ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    (hbdry_f : ∀ t ∈ Icc 0 T, ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0)
    (hbdry_Eθ : ∀ t ∈ Icc 0 T, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc (r₂ - r₁) t) :
    (∫ τ in (s - (r₂ - r₁))..s, (r₂ - s + τ) * |angularCurrent f τ (r₂ - s + τ)|) ≤
      (∫ r' in r₁..r₂, r' * localEnergyDensity f Er Eθ B 0 r') +
        2 * r₂ * (∫ τ in (0 : ℝ)..t, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|)) ∧
    (∫ τ in (s - (r₂ - r₁))..s, (r₁ + s - τ) * |angularCurrent f τ (r₁ + s - τ)|) ≤
      (∫ r' in r₁..r₂, r' * localEnergyDensity f Er Eθ B 0 r') +
        2 * r₂ * ∫ τ in (0 : ℝ)..t, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|) := by
  have hL : 0 < r₂ - r₁ := sub_pos.mpr hr
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hs_T : s ∈ Icc 0 T := ⟨hL.le.trans hs.1, hs.2.trans ht.2⟩
  have hmw := hmaxwell; rw [isMaxwellSolutionOn_def] at hmw
  obtain ⟨_, _, hB_c1, _, _, _, _⟩ := hmw
  obtain ⟨_, _, _, hbnd_all⟩ := maxwell_initial_and_boundary_bounds hr hT hmaxwell
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hbdry_Eθ
  obtain ⟨hEb1, hEb2, _⟩ := hbnd_all T ⟨hT.le, le_rfl⟩
  obtain ⟨hB1, hB2⟩ := maxwell_boundary_mag_continuousOn hr hB_c1.continuousOn
  have hg_cont : ContinuousOn (fun τ ↦ |Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|) (Icc 0 T) :=
    (hEb1.abs.fun_mul hB1.abs).add (hEb2.abs.fun_mul hB2.abs)
  have hsub_int : (∫ τ in (s - (r₂ - r₁))..s, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|)) ≤
      ∫ τ in (0 : ℝ)..t, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|) := by
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals
      ((hg_cont.mono (Icc_subset_Icc_right (by linarith [hs_T.2]))).intervalIntegrable_of_Icc
        (μ := volume) (sub_nonneg.mpr hs.1))
      ((hg_cont.mono (Icc_subset_Icc (sub_nonneg.mpr hs.1) hs_T.2)).intervalIntegrable_of_Icc
        (μ := volume) (by linarith))
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals
      ((hg_cont.mono (Icc_subset_Icc_right hs_T.2)).intervalIntegrable_of_Icc
        (μ := volume) hs_T.1)
      ((hg_cont.mono (Icc_subset_Icc hs_T.1 ht.2)).intervalIntegrable_of_Icc (μ := volume) hs.2)
    have hnn1 : 0 ≤ ∫ τ in (0 : ℝ)..(s - (r₂ - r₁)),
        (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|) :=
      intervalIntegral.integral_nonneg (sub_nonneg.mpr hs.1) fun τ _ ↦ by positivity
    have hnn2 : 0 ≤ ∫ τ in s..t, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|) :=
      intervalIntegral.integral_nonneg hs.2 fun τ _ ↦ by positivity
    linarith only [hadj1, hadj2, hnn1, hnn2]
  have he_sL := energy_slice_le_init_add_flux hr₁ hr hT hvlasov hmaxwell hsupp hbdry_f hbdry_Eθ
    ht ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
  constructor
  · have hcone := angularCurrent_cone_bound_ge hr₁ hr hT hvlasov hmaxwell hnonneg hsupp hbdry_f
      hbdry_Eθ s hs_T r₂ ⟨hr.le, le_rfl⟩ (by rw [medianRadius_apply]; linarith)
    have ht1 : charHitTimeLeft r₁ s r₂ = s - (r₂ - r₁) := by
      rw [charHitTimeLeft_apply, max_eq_right (by linarith [hs.1])]; ring
    have ht2 : charHitTimeRight r₂ s r₂ = s := by
      rw [charHitTimeRight_apply, max_eq_right (by linarith [hs_T.1])]; ring
    rw [ht1, ht2, intervalIntegral.integral_same, add_zero,
      intervalIntegral.integral_symm (s - (r₂ - r₁)) s] at hcone
    have hfl : -(∫ τ in (s - (r₂ - r₁))..s, r₂ * (Eb τ r₂ * B τ r₂)) ≤
        r₂ * ∫ τ in (0 : ℝ)..t, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|) := by
      refine (neg_le_abs _).trans ((intervalIntegral.abs_integral_le_integral_abs
        (by linarith : s - (r₂ - r₁) ≤ s)).trans ((intervalIntegral.integral_mono_on (by linarith)
          ((((continuousOn_const (c := r₂)).fun_mul (hEb2.fun_mul hB2)).mono
            (Icc_subset_Icc (sub_nonneg.mpr hs.1) hs_T.2)).abs.intervalIntegrable_of_Icc
            (μ := volume) (by linarith))
          (((continuousOn_const (c := r₂)).fun_mul
            (hg_cont.mono
              (Icc_subset_Icc (sub_nonneg.mpr hs.1) hs_T.2))).intervalIntegrable_of_Icc
            (μ := volume) (by linarith)) fun τ _ ↦ by
            rw [abs_mul, abs_mul, abs_of_nonneg hr₂.le]
            exact mul_le_mul_of_nonneg_left
              (by linarith [mul_nonneg (abs_nonneg (Eb τ r₁)) (abs_nonneg (B τ r₁))])
              hr₂.le).trans ?_))
      have hc : (∫ τ in (s - (r₂ - r₁))..s, r₂ * (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|)) =
          r₂ * ∫ τ in (s - (r₂ - r₁))..s, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|) :=
        intervalIntegral.integral_const_mul r₂ _
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsub_int hr₂.le
    linarith only [hcone, he_sL, hfl]
  · have hcone := angularCurrent_cone_bound_le hr₁ hr hT hvlasov hmaxwell hnonneg hsupp hbdry_f
      hbdry_Eθ s hs_T r₁ ⟨le_rfl, hr.le⟩ (by rw [medianRadius_apply]; linarith)
    have ht1 : charHitTimeLeft r₁ s r₁ = s := by
      rw [charHitTimeLeft_apply, max_eq_right (by linarith [hs_T.1])]; ring
    have ht2 : charHitTimeRight r₂ s r₁ = s - (r₂ - r₁) := by
      rw [charHitTimeRight_apply, max_eq_right (by linarith [hs.1])]; ring
    rw [ht1, ht2, intervalIntegral.integral_same, zero_add] at hcone
    have hfl : (∫ τ in (s - (r₂ - r₁))..s, r₁ * (Eb τ r₁ * B τ r₁)) ≤
        r₂ * ∫ τ in (0 : ℝ)..t, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|) := by
      refine (le_abs_self _).trans ((intervalIntegral.abs_integral_le_integral_abs
        (by linarith : s - (r₂ - r₁) ≤ s)).trans ((intervalIntegral.integral_mono_on (by linarith)
          ((((continuousOn_const (c := r₁)).fun_mul (hEb1.fun_mul hB1)).mono
            (Icc_subset_Icc (sub_nonneg.mpr hs.1) hs_T.2)).abs.intervalIntegrable_of_Icc
            (μ := volume) (by linarith))
          (((continuousOn_const (c := r₂)).fun_mul
            (hg_cont.mono
              (Icc_subset_Icc (sub_nonneg.mpr hs.1) hs_T.2))).intervalIntegrable_of_Icc
            (μ := volume) (by linarith)) fun τ _ ↦ by
            rw [abs_mul, abs_mul, abs_of_nonneg hr₁.le]
            exact mul_le_mul hr.le
              (by linarith [mul_nonneg (abs_nonneg (Eb τ r₂)) (abs_nonneg (B τ r₂))])
              (by positivity) hr₂.le).trans ?_))
      have hc : (∫ τ in (s - (r₂ - r₁))..s, r₂ * (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|)) =
          r₂ * ∫ τ in (s - (r₂ - r₁))..s, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|) :=
        intervalIntegral.integral_const_mul r₂ _
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsub_int hr₂.le
    linarith only [hcone, he_sL, hfl]

/-- Inductive $M$-bounce energy-flux bound `\eqref{2.23}` on $|P_+(s, r_1)|$ and $|P_+(s, r_2)|$
for $0 \le s \le t \le T$. -/
theorem abs_char_boundary_le {r₁ r₂ T : ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hvlasov : IsVlasovSolutionOn r₁ r₂ T Bext f Er Eθ B)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hEθ₀ : ∀ r ∈ Icc r₁ r₂, Eθ 0 r = Eθ₀ r) (hB₀ : ∀ r ∈ Icc r₁ r₂, B 0 r = B₀ r)
    (hbdry_Eθ : ∀ t ∈ Icc 0 T, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂)
    (hnonneg : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p)
    (hsupp : ∃ Rp ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    (hbdry_f : ∀ t ∈ Icc 0 T, ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 t) :
    let L : ℝ := r₂ - r₁
    let M : ℕ := reflectionCount r₁ r₂ s
    let rem : ℝ := s - (M : ℝ) * L
    let U : ℝ := (∫ r' in r₁..r₂, r' * localEnergyDensity f Er Eθ B 0 r') +
      2 * r₂ * ∫ τ in (0 : ℝ)..t, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|)
    let remL : ℝ := ∫ τ in (0 : ℝ)..rem, (r₁ + rem - τ) * |angularCurrent f τ (r₁ + rem - τ)|
    let remR : ℝ := ∫ τ in (0 : ℝ)..rem, (r₂ - rem + τ) * |angularCurrent f τ (r₂ - rem + τ)|
    |charPlus Eθ B s r₁| ≤
      r₂ * (supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂) +
        2 * r₂ * ((M : ℝ) + 1) * boundarySupNorm r₁ r₂ Eb t +
        (M : ℝ) * U + (if Even M then remL else remR) +
        (∫ τ in (0 : ℝ)..s, supNormIcc (fun r' ↦ B τ r') r₁ r₂) ∧
    |charPlus Eθ B s r₂| ≤
      r₂ * (supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂) +
        2 * r₂ * (M : ℝ) * boundarySupNorm r₁ r₂ Eb t +
        (M : ℝ) * U + (if Even M then remR else remL) +
        ∫ τ in (0 : ℝ)..s, supNormIcc (fun r' ↦ B τ r') r₁ r₂ := by
  dsimp only
  have hL : 0 < r₂ - r₁ := sub_pos.mpr hr
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hmw := hmaxwell; rw [isMaxwellSolutionOn_def] at hmw
  obtain ⟨_, _, hB_c1, _, _, _, _⟩ := hmw
  obtain ⟨hEθ₀_cont, hB₀_cont, hjθ_cont, hbnd_all⟩ :=
    maxwell_initial_and_boundary_bounds hr hT hmaxwell hEθ₀ hB₀ hbdry_Eθ
  obtain ⟨_, _, hbnd_le⟩ := hbnd_all t ht
  have hsupB_cont : ContinuousOn (fun τ ↦ supNormIcc (fun r' ↦ B τ r') r₁ r₂) (Icc 0 T) :=
    supNormIcc_slice_continuousOn hT.le hr.le hB_c1.continuousOn
  have hB_seg : ∀ {a b : ℝ} {ρ : ℝ → ℝ}, a ≤ b → Icc a b ⊆ Icc 0 T →
      (∀ τ ∈ Icc a b, ρ τ ∈ Icc r₁ r₂) → ContinuousOn ρ (Icc a b) →
      (∫ τ in a..b, (|B τ (ρ τ)| + ρ τ * |angularCurrent f τ (ρ τ)|)) ≤
        (∫ τ in a..b, supNormIcc (fun r' ↦ B τ r') r₁ r₂) +
          ∫ τ in a..b, ρ τ * |angularCurrent f τ (ρ τ)| := by
    intro a b ρ hab hsub hρ_m hρ_c
    have hcB : ContinuousOn (fun τ ↦ |B τ (ρ τ)|) (Icc a b) :=
      (hB_c1.continuousOn.comp (continuousOn_id.prodMk hρ_c)
        fun τ hτ ↦ ⟨hsub hτ, hρ_m τ hτ⟩).abs
    have hcj : ContinuousOn (fun τ ↦ ρ τ * |angularCurrent f τ (ρ τ)|) (Icc a b) :=
      hρ_c.fun_mul ((hjθ_cont.comp (continuousOn_id.prodMk hρ_c)
        fun τ hτ ↦ ⟨hsub hτ, hρ_m τ hτ⟩).abs)
    rw [intervalIntegral.integral_add (hcB.intervalIntegrable_of_Icc (μ := volume) hab)
      (hcj.intervalIntegrable_of_Icc (μ := volume) hab)]
    refine add_le_add (intervalIntegral.integral_mono_on hab
      (hcB.intervalIntegrable_of_Icc (μ := volume) hab)
      ((hsupB_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hab) fun τ hτ ↦ ?_) le_rfl
    exact le_supNormIcc_of_continuousOn
      (hB_c1.continuousOn.comp ((continuousOn_const (c := τ)).prodMk continuousOn_id)
        fun r' hr' ↦ ⟨hsub hτ, hr'⟩) (hρ_m τ hτ)
  generalize hM_eq : reflectionCount r₁ r₂ s = M
  induction M generalizing s with
  | zero =>
    have hs_T : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hlt : s < r₂ - r₁ := by
      have h1 := lt_succ_reflectionCount_mul hr hs.1; rw [hM_eq] at h1; simpa using h1
    simp only [Nat.cast_zero, zero_mul, sub_zero, Even.zero, ↓reduceIte, zero_add, mul_one]
    constructor
    · rw [charPlus_r1_eq_neg_charMinus (hbdry_Eθ s hs_T).1,
        charMinus_r1_of_lt hr₁ hr hT hmaxwell hs_T hlt]
      have hinit := (abs_char_initial_le hr₁ hEθ₀ hB₀ hEθ₀_cont hB₀_cont
        (s := r₁ + s) ⟨by linarith [hs.1], by linarith⟩).2
      have hline := (abs_line_integral_le (a := 0) (b := s) (ρ := fun τ ↦ r₁ + s - τ)
        hr₁ hB_c1.continuousOn hjθ_cont hs.1
        (fun _ hτ ↦ ⟨hτ.1, hτ.2.trans hs_T.2⟩)
        (fun _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
        ((continuousOn_const (c := r₁ + s)).sub continuousOn_id)).trans
        (hB_seg hs.1 (fun _ hτ ↦ ⟨hτ.1, hτ.2.trans hs_T.2⟩)
          (fun _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
          ((continuousOn_const (c := r₁ + s)).sub continuousOn_id))
      have hb1 : |2 * r₁ * Eb s r₁| ≤ 2 * r₂ * boundarySupNorm r₁ r₂ Eb t := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hr₁.le]
        exact mul_le_mul (by linarith) (hbnd_le s hs).1 (abs_nonneg _) (by positivity)
      have htri := (abs_add_le _ _).trans (add_le_add ((abs_neg _).trans_le
        ((abs_add_le _ _).trans (add_le_add hinit hline))) hb1)
      linarith only [htri]
    · rw [charPlus_r2_of_lt hr₁ hr hT hmaxwell hs_T hlt]
      have hinit := (abs_char_initial_le hr₁ hEθ₀ hB₀ hEθ₀_cont hB₀_cont
        (s := r₂ - s) ⟨by linarith, by linarith [hs.1]⟩).1
      have hline := (abs_line_integral_le (a := 0) (b := s) (ρ := fun τ ↦ r₂ - s + τ)
        hr₁ hB_c1.continuousOn hjθ_cont hs.1
        (fun _ hτ ↦ ⟨hτ.1, hτ.2.trans hs_T.2⟩)
        (fun _ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
        ((continuousOn_const (c := r₂ - s)).add continuousOn_id)).trans
        (hB_seg hs.1 (fun _ hτ ↦ ⟨hτ.1, hτ.2.trans hs_T.2⟩)
          (fun _ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
          ((continuousOn_const (c := r₂ - s)).add continuousOn_id))
      have htri := (abs_add_le _ _).trans (add_le_add hinit hline)
      linarith only [htri]
  | succ M ih =>
    have hs_T : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hge : r₂ - r₁ ≤ s := by
      have h1 := reflectionCount_mul_le hr hs.1
      rw [hM_eq] at h1
      have : (1 : ℝ) * (r₂ - r₁) ≤ ((M + 1 : ℕ) : ℝ) * (r₂ - r₁) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1 ≤ M + 1 by omega)) hL.le
      linarith
    have hs' : s - (r₂ - r₁) ∈ Icc 0 t := ⟨sub_nonneg.mpr hge, by linarith [hs.2]⟩
    have hs'_T : s - (r₂ - r₁) ∈ Icc 0 T := ⟨hs'.1, hs'.2.trans ht.2⟩
    have hM' : reflectionCount r₁ r₂ (s - (r₂ - r₁)) = M := by
      have hw := reflectionCount_sub_width hr hge; omega
    obtain ⟨ih1, ih2⟩ := ih hs' hM'
    have hrem_eq : s - (r₂ - r₁) - (M : ℝ) * (r₂ - r₁) = s - ((M + 1 : ℕ) : ℝ) * (r₂ - r₁) := by
      push_cast; ring
    have heven_iff : Even (M + 1) ↔ ¬Even M := Nat.even_add_one
    obtain ⟨hbounce_r2, hbounce_r1⟩ := full_bounce_cone_bounds hr₁ hr hT hvlasov hmaxwell
      hnonneg hsupp hbdry_f hbdry_Eθ ht ⟨hge, hs.2⟩
    have hadj_B := intervalIntegral.integral_add_adjacent_intervals
      ((hsupB_cont.mono (Icc_subset_Icc_right hs'_T.2)).intervalIntegrable_of_Icc
        (μ := volume) hs'.1)
      ((hsupB_cont.mono (Icc_subset_Icc hs'.1 hs_T.2)).intervalIntegrable_of_Icc
        (μ := volume) (by linarith))
    rw [hrem_eq] at ih1 ih2
    push_cast at ih1 ih2 ⊢
    constructor
    · rw [charPlus_r1_eq_neg_charMinus (hbdry_Eθ s hs_T).1,
        charMinus_r1_of_ge hr₁ hr hT hmaxwell hs_T hge,
        charMinus_r2_eq_neg_charPlus (hbdry_Eθ (s - (r₂ - r₁)) hs'_T).2]
      have hline := (abs_line_integral_le (a := s - (r₂ - r₁)) (b := s) (ρ := fun τ ↦ r₁ + s - τ)
        hr₁ hB_c1.continuousOn hjθ_cont (by linarith)
        (fun _ hτ ↦ ⟨hs'.1.trans hτ.1, hτ.2.trans hs_T.2⟩)
        (fun _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
        ((continuousOn_const (c := r₁ + s)).sub continuousOn_id)).trans
        (hB_seg (by linarith)
          (fun _ hτ ↦ ⟨hs'.1.trans hτ.1, hτ.2.trans hs_T.2⟩)
          (fun _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
          ((continuousOn_const (c := r₁ + s)).sub continuousOn_id))
      have hb1 : |2 * r₁ * Eb s r₁| ≤ 2 * r₂ * boundarySupNorm r₁ r₂ Eb t := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hr₁.le]
        exact mul_le_mul (by linarith) (hbnd_le s hs).1 (abs_nonneg _) (by positivity)
      have hb2 : |2 * r₂ * Eb (s - (r₂ - r₁)) r₂| ≤ 2 * r₂ * boundarySupNorm r₁ r₂ Eb t := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hr₂.le]
        exact mul_le_mul_of_nonneg_left (hbnd_le (s - (r₂ - r₁)) hs').2 (by positivity)
      have htri : |-(-charPlus Eθ B (s - (r₂ - r₁)) r₂ + 2 * r₂ * Eb (s - (r₂ - r₁)) r₂ +
            ∫ τ in (s - (r₂ - r₁))..s,
              (B τ (r₁ + s - τ) - (r₁ + s - τ) * angularCurrent f τ (r₁ + s - τ))) +
            2 * r₁ * Eb s r₁| ≤
          |charPlus Eθ B (s - (r₂ - r₁)) r₂| + |2 * r₂ * Eb (s - (r₂ - r₁)) r₂| +
            |∫ τ in (s - (r₂ - r₁))..s,
              (B τ (r₁ + s - τ) - (r₁ + s - τ) * angularCurrent f τ (r₁ + s - τ))| +
            |2 * r₁ * Eb s r₁| := by
        have h1 := abs_add_le
          (-(-charPlus Eθ B (s - (r₂ - r₁)) r₂ + 2 * r₂ * Eb (s - (r₂ - r₁)) r₂ +
            ∫ τ in (s - (r₂ - r₁))..s,
              (B τ (r₁ + s - τ) - (r₁ + s - τ) * angularCurrent f τ (r₁ + s - τ))))
          (2 * r₁ * Eb s r₁)
        rw [abs_neg] at h1
        have h2 := abs_add_le (-charPlus Eθ B (s - (r₂ - r₁)) r₂ + 2 * r₂ * Eb (s - (r₂ - r₁)) r₂)
          (∫ τ in (s - (r₂ - r₁))..s,
            (B τ (r₁ + s - τ) - (r₁ + s - τ) * angularCurrent f τ (r₁ + s - τ)))
        have h3 := abs_add_le (-charPlus Eθ B (s - (r₂ - r₁)) r₂) (2 * r₂ * Eb (s - (r₂ - r₁)) r₂)
        rw [abs_neg] at h3; linarith only [h1, h2, h3]
      have hite : (if Even (M + 1) then
          ∫ τ in (0 : ℝ)..(s - ((M : ℝ) + 1) * (r₂ - r₁)),
            (r₁ + (s - ((M : ℝ) + 1) * (r₂ - r₁)) - τ) *
              |angularCurrent f τ (r₁ + (s - ((M : ℝ) + 1) * (r₂ - r₁)) - τ)|
        else
          ∫ τ in (0 : ℝ)..(s - ((M : ℝ) + 1) * (r₂ - r₁)),
            (r₂ - (s - ((M : ℝ) + 1) * (r₂ - r₁)) + τ) *
              |angularCurrent f τ (r₂ - (s - ((M : ℝ) + 1) * (r₂ - r₁)) + τ)|) =
        (if Even M then
          ∫ τ in (0 : ℝ)..(s - ((M : ℝ) + 1) * (r₂ - r₁)),
            (r₂ - (s - ((M : ℝ) + 1) * (r₂ - r₁)) + τ) *
              |angularCurrent f τ (r₂ - (s - ((M : ℝ) + 1) * (r₂ - r₁)) + τ)|
        else
          ∫ τ in (0 : ℝ)..(s - ((M : ℝ) + 1) * (r₂ - r₁)),
            (r₁ + (s - ((M : ℝ) + 1) * (r₂ - r₁)) - τ) *
              |angularCurrent f τ (r₁ + (s - ((M : ℝ) + 1) * (r₂ - r₁)) - τ)|) := by
        by_cases hE : Even M
        · have hnE : ¬Even (M + 1) := by rwa [heven_iff, not_not]
          simp only [hE, hnE, ↓reduceIte]
        · have hE1 : Even (M + 1) := heven_iff.mpr hE
          simp only [hE, hE1, ↓reduceIte]
      rw [hite]
      linarith only [htri, ih2, hb1, hb2, hline, hbounce_r1, hadj_B]
    · rw [charPlus_r2_of_ge hr₁ hr hT hmaxwell hs_T hge]
      have hline := (abs_line_integral_le (a := s - (r₂ - r₁)) (b := s) (ρ := fun τ ↦ r₂ - s + τ)
        hr₁ hB_c1.continuousOn hjθ_cont (by linarith)
        (fun _ hτ ↦ ⟨hs'.1.trans hτ.1, hτ.2.trans hs_T.2⟩)
        (fun _ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
        ((continuousOn_const (c := r₂ - s)).add continuousOn_id)).trans
        (hB_seg (by linarith)
          (fun _ hτ ↦ ⟨hs'.1.trans hτ.1, hτ.2.trans hs_T.2⟩)
          (fun _ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
          ((continuousOn_const (c := r₂ - s)).add continuousOn_id))
      have htri := abs_add_le (charPlus Eθ B (s - (r₂ - r₁)) r₁)
        (∫ τ in (s - (r₂ - r₁))..s,
          (B τ (r₂ - s + τ) - (r₂ - s + τ) * angularCurrent f τ (r₂ - s + τ)))
      have hite : (if Even (M + 1) then
          ∫ τ in (0 : ℝ)..(s - ((M : ℝ) + 1) * (r₂ - r₁)),
            (r₂ - (s - ((M : ℝ) + 1) * (r₂ - r₁)) + τ) *
              |angularCurrent f τ (r₂ - (s - ((M : ℝ) + 1) * (r₂ - r₁)) + τ)|
        else
          ∫ τ in (0 : ℝ)..(s - ((M : ℝ) + 1) * (r₂ - r₁)),
            (r₁ + (s - ((M : ℝ) + 1) * (r₂ - r₁)) - τ) *
              |angularCurrent f τ (r₁ + (s - ((M : ℝ) + 1) * (r₂ - r₁)) - τ)|) =
        (if Even M then
          ∫ τ in (0 : ℝ)..(s - ((M : ℝ) + 1) * (r₂ - r₁)),
            (r₁ + (s - ((M : ℝ) + 1) * (r₂ - r₁)) - τ) *
              |angularCurrent f τ (r₁ + (s - ((M : ℝ) + 1) * (r₂ - r₁)) - τ)|
        else
          ∫ τ in (0 : ℝ)..(s - ((M : ℝ) + 1) * (r₂ - r₁)),
            (r₂ - (s - ((M : ℝ) + 1) * (r₂ - r₁)) + τ) *
              |angularCurrent f τ (r₂ - (s - ((M : ℝ) + 1) * (r₂ - r₁)) + τ)|) := by
        by_cases hE : Even M
        · have hnE : ¬Even (M + 1) := by rwa [heven_iff, not_not]
          simp only [hE, hnE, ↓reduceIte]
        · have hE1 : Even (M + 1) := heven_iff.mpr hE
          simp only [hE, hE1, ↓reduceIte]
      rw [hite]
      linarith only [htri, ih1, hline, hbounce_r2, hadj_B]

end Papers.arxiv_2111_04583
